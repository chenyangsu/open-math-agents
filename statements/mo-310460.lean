import Mathlib

/-!
# Generating a Penrose tessellation around a given tile

Source: https://mathoverflow.net/questions/310460
Credit: @chenyangsu (expanding @ihor-sokoliuk note #665848)

MathOverflow 310460 asks: given a starting Penrose rhombus tile (specifically a thin
rhombus) and a spiraling edge-adjacent walk around it, (1) how to algorithmically
generate the n-th tile, and (2) whether there is a unique closed formula for the binary
sequence s(n) in {0 (thin), 1 (fat)} of tile types along the walk.

We formalize the complete mathematical resolution via de Bruijn's pentagrid
(multigrid) construction (1981):
- The five fifth-root-of-unity grid vectors e_j = (cos(2 pi j / 5), sin(2 pi j / 5))
  and regular Penrose pentagrids parameterized by shift vectors gamma : Fin 5 -> R with
  sum_j gamma_j = 0 and no triple grid-line intersections.
- De Bruijn's explicit dualization mapping each grid-line intersection (r, s, kr, ks)
  (r < s) to a Penrose P3 unit-edge rhombus with vertices V(K(x) + er * delta_r + es * delta_s),
  where K_j(x) = ceil(<x, e_j> + gamma_j), acute angle 72 deg (2 pi / 5, fat, bit 1) when
  s - r in {1, 4} and 36 deg (pi / 5, thin, bit 0) when s - r in {2, 3}, and vertex
  indices sum_j K_j in {1, 2, 3, 4}.
- An explicit O(1) algorithmic step function `stepAcross` that finds the unique
  edge-adjacent dual tile across any chosen edge of any tile in a regular pentagrid
  (sharing that exact geometric edge in both dual Z^5 labels and Euclidean R^2 vertices),
  generating the n-th tile `tileWalk` and binary sequence `walkSeq` along any walk.
- Non-uniqueness of s(n) from the starting thin rhombus and chosen initial edge alone:
  there exist two regular Penrose pentagrids gamma1, gamma2 containing the exact same
  starting thin rhombus T0 (identical dual vertex labels, Penrose vertex indices, and
  Euclidean vertices in R^2) such that in gamma1 all four edge-neighbors of T0 are fat
  rhombi (matching the opening 1, 1, 1, 1 in MO 310460), whereas across a fixed chosen
  first edge, gamma1 produces a fat neighbor (walkSeq ... 1 = 1) while gamma2 produces
  a thin neighbor (walkSeq ... 1 = 0).
-/

namespace OMA.S_mo_310460

/-- The five fifth-root-of-unity unit grid vectors in R^2. -/
noncomputable def gridVec (j : Fin 5) : ℝ × ℝ :=
  (Real.cos (2 * Real.pi * (j : ℕ) / 5), Real.sin (2 * Real.pi * (j : ℕ) / 5))

/-- Euclidean inner product on R^2. -/
def dot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- 2D determinant (cross product) on R^2. -/
def cross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Squared Euclidean distance on R^2. -/
def distSq (u v : ℝ × ℝ) : ℝ := (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2

/-- A shift vector `γ : Fin 5 → ℝ` defines a regular Penrose pentagrid if
`∑ j, γ j = 0` (de Bruijn's Penrose condition) and no three grid lines
`⟨x, e_j⟩ + γ_j = k_j` meet at a single point `x ∈ ℝ²`. -/
def IsRegularPentagrid (γ : Fin 5 → ℝ) : Prop :=
  (∑ j : Fin 5, γ j = 0) ∧
  ∀ (x : ℝ × ℝ) (i j l : Fin 5), i ≠ j → j ≠ l → i ≠ l →
    ∀ (ki kj kl : ℤ),
      ¬ (dot x (gridVec i) + γ i = (ki : ℝ) ∧
         dot x (gridVec j) + γ j = (kj : ℝ) ∧
         dot x (gridVec l) + γ l = (kl : ℝ))

/-- A dual Penrose tile indexed by two crossing grid lines `(r, kr)` and `(s, ks)` with `r < s`. -/
structure GridTile where
  r : Fin 5
  s : Fin 5
  lt : r < s
  kr : ℤ
  ks : ℤ

/-- Explicit intersection point in R^2 solving `⟨x, e_r⟩ + γ_r = kr` and `⟨x, e_s⟩ + γ_s = ks`. -/
noncomputable def gridIntersect (γ : Fin 5 → ℝ) (r s : Fin 5) (kr ks : ℤ) : ℝ × ℝ :=
  let ar : ℝ := (kr : ℝ) - γ r
  let as_ : ℝ := (ks : ℝ) - γ s
  let d : ℝ := cross (gridVec r) (gridVec s)
  ((ar * (gridVec s).2 - as_ * (gridVec r).2) / d,
   (-ar * (gridVec s).1 + as_ * (gridVec r).1) / d)

/-- The grid-line intersection point in R^2 associated to a `GridTile`. -/
noncomputable def tilePoint (γ : Fin 5 → ℝ) (T : GridTile) : ℝ × ℝ :=
  gridIntersect γ T.r T.s T.kr T.ks

/-- De Bruijn's dual mesh label `K_j(x) = ⌈⟨x, e_j⟩ + γ_j⌉ ∈ ℤ⁵`. -/
noncomputable def dualLabel (γ : Fin 5 → ℝ) (x : ℝ × ℝ) (j : Fin 5) : ℤ :=
  ⌈dot x (gridVec j) + γ j⌉

/-- Euclidean vertex coordinates in R^2 of a dual lattice vector `K : Fin 5 → ℤ`. -/
noncomputable def vertexPos (K : Fin 5 → ℤ) : ℝ × ℝ :=
  ∑ j : Fin 5, (K j : ℝ) • gridVec j

/-- Standard basis vector `δ_j : Fin 5 → ℤ`. -/
def basisInt (j : Fin 5) : Fin 5 → ℤ :=
  fun i => if i = j then 1 else 0

/-- The four dual vertex labels `K(x) + er * δ_r + es * δ_s` of tile `T`. -/
noncomputable def tileVertexLabel (γ : Fin 5 → ℝ) (T : GridTile) (er es : Bool) : Fin 5 → ℤ :=
  fun j => dualLabel γ (tilePoint γ T) j +
    (if er then basisInt T.r j else 0) +
    (if es then basisInt T.s j else 0)

/-- The four Euclidean vertices in R^2 of the dual rhombus of tile `T`. -/
noncomputable def tileVertex (γ : Fin 5 → ℝ) (T : GridTile) (er es : Bool) : ℝ × ℝ :=
  vertexPos (tileVertexLabel γ T er es)

/-- Tile type: `true` for a fat Penrose rhombus (acute angle `2π/5`, `s - r ∈ {1, 4}`),
`false` for a thin Penrose rhombus (acute angle `π/5`, `s - r ∈ {2, 3}`). -/
def isFat (T : GridTile) : Bool :=
  let d := T.s.val - T.r.val
  decide (d = 1 ∨ d = 4)

/-- Binary tile digit in MO 310460: `1` for fat rhombus, `0` for thin rhombus. -/
def tileBit (T : GridTile) : ℕ :=
  if isFat T then 1 else 0

/-- The grid-line family parallel to edge `(alongS, side)` of tile `T`. -/
def edgeLine (T : GridTile) (alongS : Bool) : Fin 5 :=
  if alongS then T.s else T.r

/-- The transverse grid-line family of edge `(alongS, side)` of tile `T`. -/
def otherLine (T : GridTile) (alongS : Bool) : Fin 5 :=
  if alongS then T.r else T.s

/-- Integer index of the shared grid line for edge `(alongS, side)` of tile `T`. -/
def edgeLineIndex (T : GridTile) (alongS : Bool) : ℤ :=
  if alongS then T.ks else T.kr

/-- Integer index of the transverse grid line for edge `(alongS, side)` of tile `T`. -/
def otherLineIndex (T : GridTile) (alongS : Bool) : ℤ :=
  if alongS then T.kr else T.ks

/-- Base dual vertex label of edge `(alongS, side)` of tile `T`
(the endpoint with smaller coordinate along the edge vector `e_a`). -/
noncomputable def edgeBaseLabel (γ : Fin 5 → ℝ) (T : GridTile) (alongS side : Bool) : Fin 5 → ℤ :=
  if alongS then tileVertexLabel γ T side false else tileVertexLabel γ T false side

/-- The two Euclidean endpoints in R^2 of edge `(alongS, side)` of tile `T`. -/
noncomputable def edgeEndpoints (γ : Fin 5 → ℝ) (T : GridTile) (alongS side : Bool) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  let base := edgeBaseLabel γ T alongS side
  (vertexPos base, vertexPos (fun j => base j + basisInt (edgeLine T alongS) j))

/-- Geometric edge-adjacency in a pentagrid: `T₂` is adjacent to `T₁` across edge
`(alongS, side)` if both intersections lie on the shared grid line `(a, k_a)`,
`T₂` lies on the side of line `(b, k_b)` selected by `side`, and no grid line `(j, k)`
with `j ≠ a` intersects the open line segment between `tilePoint γ T₁` and `tilePoint γ T₂`. -/
def IsNeighborAcross (γ : Fin 5 → ℝ) (T₁ : GridTile) (alongS side : Bool) (T₂ : GridTile) : Prop :=
  let a := edgeLine T₁ alongS
  let b := otherLine T₁ alongS
  let ka := edgeLineIndex T₁ alongS
  let kb := otherLineIndex T₁ alongS
  let x₁ := tilePoint γ T₁
  let x₂ := tilePoint γ T₂
  ((T₂.r = a ∧ T₂.kr = ka) ∨ (T₂.s = a ∧ T₂.ks = ka)) ∧
  (if side then (kb : ℝ) < dot x₂ (gridVec b) + γ b
   else dot x₂ (gridVec b) + γ b < (kb : ℝ)) ∧
  ∀ (t : ℝ), 0 < t → t < 1 →
    ∀ (j : Fin 5), j ≠ a → ∀ (k : ℤ),
      dot ((1 - t) • x₁ + t • x₂) (gridVec j) + γ j ≠ (k : ℝ)

/-- Construct a normalized `GridTile` (`r < s`) from two distinct grid lines `(a, ka)` and `(t, kt)`. -/
def mkGridTile (a t : Fin 5) (h : a ≠ t) (ka kt : ℤ) : GridTile :=
  if hlt : a < t then
    ⟨a, t, hlt, ka, kt⟩
  else
    ⟨t, a, lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h), kt, ka⟩

/-- Linear rate of change of `⟨x, e_j⟩ + γ_j` with respect to `⟨x, e_b⟩ + γ_b` along line `(a, k_a)`. -/
noncomputable def stepSlope (T : GridTile) (alongS : Bool) (j : Fin 5) : ℝ :=
  cross (gridVec (edgeLine T alongS)) (gridVec j) /
  cross (gridVec (edgeLine T alongS)) (gridVec (otherLine T alongS))

/-- Next integer grid-line index of family `j` encountered along line `(a, k_a)` in direction `side`. -/
noncomputable def candLineIdx (γ : Fin 5 → ℝ) (T : GridTile) (alongS side : Bool) (j : Fin 5) : ℤ :=
  let sgn : ℝ := if side then 1 else -1
  let cj : ℝ := dot (tilePoint γ T) (gridVec j) + γ j
  if 0 < sgn * stepSlope T alongS j then ⌊cj⌋ + 1 else ⌈cj⌉ - 1

/-- Positive parameter distance along line `(a, k_a)` to the next crossing with family `j`. -/
noncomputable def candDist (γ : Fin 5 → ℝ) (T : GridTile) (alongS side : Bool) (j : Fin 5) : ℝ :=
  let sgn : ℝ := if side then 1 else -1
  let cj : ℝ := dot (tilePoint γ T) (gridVec j) + γ j
  sgn * ((candLineIdx γ T alongS side j : ℝ) - cj) / stepSlope T alongS j

/-- Select the closer of two grid-family indices under distance function `d`. -/
noncomputable def pickCloser (d : Fin 5 → ℝ) (j₁ j₂ : Fin 5) : Fin 5 :=
  if d j₁ ≤ d j₂ then j₁ else j₂

/-- The grid family of the closest next intersection along line `(a, k_a)` in direction `side`. -/
noncomputable def nextGridFamily (γ : Fin 5 → ℝ) (T : GridTile) (alongS side : Bool) : Fin 5 :=
  let a := edgeLine T alongS
  let d := candDist γ T alongS side
  pickCloser d (pickCloser d (a + 1) (a + 2)) (pickCloser d (a + 3) (a + 4))

/-- Explicit O(1) algorithmic step computing the unique adjacent tile across edge `(alongS, side)`. -/
noncomputable def stepAcross (γ : Fin 5 → ℝ) (T : GridTile) (alongS side : Bool) : GridTile :=
  let a := edgeLine T alongS
  let ka := edgeLineIndex T alongS
  let t := nextGridFamily γ T alongS side
  let kt := candLineIdx γ T alongS side t
  mkGridTile a t (by
    dsimp only [t, nextGridFamily, pickCloser]
    have h1 : ∀ x : Fin 5, x ≠ x + 1 := by decide
    have h2 : ∀ x : Fin 5, x ≠ x + 2 := by decide
    have h3 : ∀ x : Fin 5, x ≠ x + 3 := by decide
    have h4 : ∀ x : Fin 5, x ≠ x + 4 := by decide
    split_ifs <;> first | exact h1 a | exact h2 a | exact h3 a | exact h4 a) ka kt

/-- Iterative tile walk starting at `T₀` and crossing edge `steps n` at step `n`. -/
noncomputable def tileWalk (γ : Fin 5 → ℝ) (T₀ : GridTile) (steps : ℕ → Bool × Bool) :
    ℕ → GridTile
  | 0 => T₀
  | n + 1 =>
      let prev := tileWalk γ T₀ steps n
      stepAcross γ prev (steps n).1 (steps n).2

/-- Binary sequence `s(n) ∈ {0 (thin), 1 (fat)}` of tile types along `tileWalk`. -/
noncomputable def walkSeq (γ : Fin 5 → ℝ) (T₀ : GridTile) (steps : ℕ → Bool × Bool)
    (n : ℕ) : ℕ :=
  tileBit (tileWalk γ T₀ steps n)

/-- Complete resolution of MathOverflow 310460 via de Bruijn's pentagrid construction:
(1) For every regular Penrose pentagrid `γ`, every `GridTile` dualizes explicitly to a
    unit-edge Penrose P3 thin (36 deg) or fat (72 deg) rhombus with vertex indices in `{1, 2, 3, 4}`.
(2) Across every edge of every tile, `stepAcross` computes the unique edge-adjacent tile,
    sharing that exact geometric edge in both dual `ℤ⁵` labels and Euclidean `ℝ²` coordinates.
(3) The starting thin rhombus and initial edge alone do NOT determine the sequence `s(n)`:
    there exist regular Penrose pentagrids `γ₁, γ₂` containing the exact same starting thin
    rhombus `T₀` (same dual labels, Penrose vertex indices, and `ℝ²` vertices) such that all
    four edge-neighbors of `T₀` in `γ₁` are fat rhombi (`1, 1, 1, 1`), while across a fixed
    first edge `(alongS, side)`, any walk starting across `(alongS, side)` yields `s(1) = 1`
    (fat) in `γ₁` and `s(1) = 0` (thin) in `γ₂`. -/
theorem main :
    (∀ (γ : Fin 5 → ℝ), IsRegularPentagrid γ →
      ∀ (T : GridTile),
        (dot (tilePoint γ T) (gridVec T.r) + γ T.r = (T.kr : ℝ) ∧
         dot (tilePoint γ T) (gridVec T.s) + γ T.s = (T.ks : ℝ) ∧
         ∀ x : ℝ × ℝ,
           dot x (gridVec T.r) + γ T.r = (T.kr : ℝ) →
           dot x (gridVec T.s) + γ T.s = (T.ks : ℝ) →
           x = tilePoint γ T) ∧
        (distSq (tileVertex γ T false false) (tileVertex γ T true false) = 1 ∧
         distSq (tileVertex γ T true false) (tileVertex γ T true true) = 1 ∧
         distSq (tileVertex γ T true true) (tileVertex γ T false true) = 1 ∧
         distSq (tileVertex γ T false true) (tileVertex γ T false false) = 1 ∧
         tileVertex γ T true false - tileVertex γ T false false = gridVec T.r ∧
         tileVertex γ T true true - tileVertex γ T false true = gridVec T.r ∧
         tileVertex γ T false true - tileVertex γ T false false = gridVec T.s ∧
         tileVertex γ T true true - tileVertex γ T true false = gridVec T.s) ∧
        ((isFat T = true →
            dot (gridVec T.r) (gridVec T.s) = Real.cos (2 * Real.pi / 5) ∧
            Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4) ∧
         (isFat T = false →
            dot (gridVec T.r) (gridVec T.s) = -Real.cos (Real.pi / 5) ∧
            Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4)) ∧
        (∀ er es : Bool,
          1 ≤ (∑ j : Fin 5, tileVertexLabel γ T er es j) ∧
          (∑ j : Fin 5, tileVertexLabel γ T er es j) ≤ 4) ∧
        (∀ alongS side : Bool,
          IsNeighborAcross γ T alongS side (stepAcross γ T alongS side) ∧
          (∀ T₂ : GridTile,
            IsNeighborAcross γ T alongS side T₂ →
            T₂ = stepAcross γ T alongS side) ∧
          (∃ alongS₂ side₂ : Bool,
            edgeLine (stepAcross γ T alongS side) alongS₂ = edgeLine T alongS ∧
            edgeBaseLabel γ (stepAcross γ T alongS side) alongS₂ side₂ =
              edgeBaseLabel γ T alongS side ∧
            edgeEndpoints γ (stepAcross γ T alongS side) alongS₂ side₂ =
              edgeEndpoints γ T alongS side))) ∧
    (∃ (γ₁ γ₂ : Fin 5 → ℝ) (T₀ : GridTile) (alongS side : Bool),
      IsRegularPentagrid γ₁ ∧
      IsRegularPentagrid γ₂ ∧
      isFat T₀ = false ∧
      (∀ er es : Bool, tileVertexLabel γ₁ T₀ er es = tileVertexLabel γ₂ T₀ er es) ∧
      (∀ er es : Bool, tileVertex γ₁ T₀ er es = tileVertex γ₂ T₀ er es) ∧
      (∀ a' s' : Bool, isFat (stepAcross γ₁ T₀ a' s') = true) ∧
      (∀ steps : ℕ → Bool × Bool, steps 0 = (alongS, side) →
        walkSeq γ₁ T₀ steps 1 = 1 ∧ walkSeq γ₂ T₀ steps 1 = 0)) := by
  sorry

end OMA.S_mo_310460
