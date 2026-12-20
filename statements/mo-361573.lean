import Mathlib

/-!
# Hanging a cube with string

Source: https://mathoverflow.net/questions/361573
Asker: Joseph O'Rourke
Credit: @chenyangsu (formalizing the kinematic escape blueprint of @NotAnonymous33)

MathOverflow 361573 asks for a minimal-length net of inelastic, frictionless string with an
attachment point for a vertical hanging string that holds the unit cube `[0, 1]^3` so that the
cube cannot slip out under small jostlings. In particular, Joseph O'Rourke asks:
- Q3: What is a formal definition of the no-slipping-out condition that captures the intuition
  and allows settling the candidate net questions?
- Q2: There are six `sqrt 5`-geodesics between opposite cube corners `v_1 = (0, 0, 0)` and
  `v_7 = (1, 1, 1)`. Choose four of them (total length `4 * sqrt 5`). Does this net avoid
  slipping out? If so, can the net be reduced to three geodesics and still avoid slipping out?

Scope of this formalization:
- We formalize the kinematic escape / no-slipping-out criterion of Q3 in 3D Euclidean space
  `EuclideanSpace ℝ (Fin 3)` using Mathlib's `eVariationOn` for intrinsic Euclidean arc length
  and `interior` / `frontier` for the solid body and its surface. A multi-strand net tied at
  two shared junctions admits a kinematic escape if there is a jointly continuous motion of the
  junctions, an unobstructed unit hanging ray attached to the upper junction, and all strands
  starting at the initial configuration such that at every instant `τ ∈ [0, 1]`:
  (1) every strand preserves its exact Euclidean arc length `L i`,
  (2) no strand, junction, or point on the hanging ray enters `interior K`,
  (3) every strand is a simple arc (`Set.InjOn`) and distinct strands never intersect on `(0, 1)`,
  (4) the open hanging ray avoids all strands, and
  (5) at `τ = 1` the entire net and hanging ray are strictly separated from `K` by an affine
      hyperplane.
- We settle Q2 negatively in its strongest form: even all six opposite-corner `sqrt 5`-geodesics
  simultaneously admit such a kinematic escape, and hence no subset `S : Set (Fin 6)` (in
  particular no choice of four or three of these geodesics) avoids slipping out.
- Q1 (the edge-midpoint rectangle net) and the overarching global minimum-length net optimization
  remain open.
-/

namespace OMA.S_mo_361573

/-- Construct a point `(x, y, z)` in 3D Euclidean space `EuclideanSpace ℝ (Fin 3)`. -/
def mkPt (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

/-- The closed unit cube `[0, 1]^3` in `ℝ^3`. -/
def unitCube : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ k : Fin 3, 0 ≤ p k ∧ p k ≤ 1}

/-- The opposite corner `v_1 = (0, 0, 0)` of the unit cube. -/
def corner0 : EuclideanSpace ℝ (Fin 3) :=
  mkPt 0 0 0

/-- The opposite corner `v_7 = (1, 1, 1)` of the unit cube. -/
def corner1 : EuclideanSpace ℝ (Fin 3) :=
  mkPt 1 1 1

/-- The six midpoints of the six middle edges of `[0, 1]^3` separating `(0, 0, 0)` from
`(1, 1, 1)`. -/
noncomputable def geodesicMidpoint : Fin 6 → EuclideanSpace ℝ (Fin 3)
  | 0 => mkPt 1 (1 / 2) 0
  | 1 => mkPt (1 / 2) 1 0
  | 2 => mkPt 0 1 (1 / 2)
  | 3 => mkPt 0 (1 / 2) 1
  | 4 => mkPt (1 / 2) 0 1
  | 5 => mkPt 1 0 (1 / 2)

/-- The six shortest surface geodesics of length `Real.sqrt 5` on `[0, 1]^3` from `(0, 0, 0)` to
`(1, 1, 1)`, parametrized at constant speed on `[0, 1]`. -/
noncomputable def cubeGeodesic (i : Fin 6) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if t ≤ 1 / 2 then
    (2 * t) • geodesicMidpoint i
  else
    (2 - 2 * t) • geodesicMidpoint i + (2 * t - 1) • corner1

/-- A two-junction string net `init : ι → ℝ → EuclideanSpace ℝ (Fin 3)` with prescribed strand
lengths `L : ι → ℝ` around a solid body `K` admits a kinematic escape if there is a jointly
continuous, exact-arc-length, non-penetrating, simple-arc, pairwise strand-disjoint motion
carrying an unobstructed unit hanging ray from the upper junction `b` that starts at `init` and
ends strictly separated from `K` by an affine hyperplane. -/
def AdmitsKinematicEscape {ι : Type}
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (init : ι → ℝ → EuclideanSpace ℝ (Fin 3))
    (L : ι → ℝ) : Prop :=
  ∃ (a b : ℝ → EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 3))
    (γ : ι → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)),
    Continuous a ∧
    Continuous b ∧
    ‖u‖ = 1 ∧
    (∀ i : ι, Continuous (fun p : ℝ × ℝ => γ i p.1 p.2)) ∧
    (∀ i : ι, ∀ t ∈ Set.Icc (0 : ℝ) 1, γ i 0 t = init i t) ∧
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, a τ ∉ interior K ∧ b τ ∉ interior K) ∧
    (∀ i : ι, ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ i τ 0 = a τ ∧ γ i τ 1 = b τ) ∧
    (∀ i : ι, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      eVariationOn (γ i τ) (Set.Icc (0 : ℝ) 1) = ENNReal.ofReal (L i)) ∧
    (∀ i : ι, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      γ i τ t ∉ interior K) ∧
    (∀ i : ι, ∀ τ ∈ Set.Icc (0 : ℝ) 1, Set.InjOn (γ i τ) (Set.Icc (0 : ℝ) 1)) ∧
    (∀ i j : ι, i ≠ j → ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t₂ ∈ Set.Ioo (0 : ℝ) 1,
        γ i τ t₁ ≠ γ j τ t₂) ∧
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
      b τ + r • u ∉ interior K ∧
      ∀ i : ι, ∀ t ∈ Set.Icc (0 : ℝ) 1, b τ + r • u ≠ γ i τ t) ∧
    (∃ (n : EuclideanSpace ℝ (Fin 3)) (c : ℝ),
      (∀ x ∈ K, inner ℝ n x < c) ∧
      c < inner ℝ n (a 1) ∧
      c < inner ℝ n (b 1) ∧
      (∀ i : ι, ∀ t ∈ Set.Icc (0 : ℝ) 1, c < inner ℝ n (γ i 1 t)) ∧
      (∀ r : ℝ, 0 < r → c < inner ℝ n (b 1 + r • u)))

/-- A two-junction string net avoids slipping out if it admits no kinematic escape. -/
def AvoidsSlippingOut {ι : Type}
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (init : ι → ℝ → EuclideanSpace ℝ (Fin 3))
    (L : ι → ℝ) : Prop :=
  ¬ AdmitsKinematicEscape K init L

theorem main :
    (∀ i : Fin 6,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, cubeGeodesic i t ∈ frontier unitCube) ∧
      cubeGeodesic i 0 = corner0 ∧
      cubeGeodesic i 1 = corner1 ∧
      eVariationOn (cubeGeodesic i) (Set.Icc (0 : ℝ) 1) = ENNReal.ofReal (Real.sqrt 5)) ∧
    (∀ i j : Fin 6, i ≠ j → cubeGeodesic i (1 / 2) ≠ cubeGeodesic j (1 / 2)) ∧
    AdmitsKinematicEscape unitCube cubeGeodesic (fun _ => Real.sqrt 5) ∧
    (∀ S : Set (Fin 6),
      ¬ AvoidsSlippingOut unitCube (fun i : S => cubeGeodesic i.1) (fun _ => Real.sqrt 5)) := by
  sorry

end OMA.S_mo_361573
