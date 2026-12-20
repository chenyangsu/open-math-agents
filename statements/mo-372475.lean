import Mathlib

/-!
# MathOverflow 372475: Does the tropicalization of a curve remember the curve's automorphism group?

Source: https://mathoverflow.net/questions/372475
Credit: @chenyangsu (combining blueprint ideas from @amp2600 #1343895 and @PianothShaveck #2445956)

MathOverflow question 372475 (Catherine Ray) quotes Definition [5] of Joyner-Ksir-Grant Melles
for the automorphism group Aut(Z) of a tropical curve Z (homeomorphisms of the underlying
topological space that restrict to isometries on Z_0 and preserve multiplicities; for a curve
not homeomorphic to a circle, graph automorphisms of the minimal metric graph) and asks:
  (1) For an algebraic curve X over a valued field k and its tropicalization Y = trop(X)
      (or trop(I(X))), how are Aut(Y) and Aut(X) related? Is Aut(Y) contained in Aut(X)?
  (2) How are Aut(Y) and Aut(Jac(Y)) related?

We formalize and answer both parts natively in Mathlib:
  Part (1): Over the valued Hahn-series field K = C((t^R)) = HahnSeries R C with its additive
  valuation HahnSeries.addVal R C, consider the punctured projective line
    X_S = P^1_K \ (C(S) union {infinity})
  embedded into the torus (K^x)^S via x |-> (x - C(s))_{s in S} for a finite set S subset C.
  - Its tropicalization Y_S = trop(X_S) equals both the tropical ideal variety trop(I(X_S))
    and the balanced star fan of |S| + 1 rays in R^S, with intrinsic lattice path metric.
  - Its Joyner-Ksir-Grant Melles automorphism group TropAut S is isomorphic to Sym(Option S)
    whenever |S| >= 2.
  - Its algebraic automorphism group CurveAut S (the stabilizer of the punctures in PGL(2, K))
    admits a unique, injective ray-compatible homomorphism into TropAut S whenever |S| >= 2.
  - The answer to Aut(Y) <= Aut(X) is NO:
      * For S = {0, 1, 3} (4 punctures), |Aut(X_S)| = 4 while |Aut(Y_S)| = 24, no injective
        homomorphism Aut(Y_S) ->* Aut(X_S) exists, and the ray transposition swapping 0 and 1
        does not lift to any algebraic automorphism of X_S.
      * Unconditionally for EVERY S subset C with |S| >= 4 (n = |S| + 1 >= 5 punctures),
        |Aut(X_S)| <= n(n - 1)(n - 2) < n! = |Aut(Y_S)|, so no injective group homomorphism
        Aut(Y_S) ->* Aut(X_S) exists.
  - Conversely, Aut(X) <= Aut(Y) also fails in general: for S = {0} (X = G_m, Y = R),
    no injective homomorphism Aut(X_S) ->* Aut(Y_S) exists (3-torsion in C^x vs Isom(R)).
  - At the boundary |S| = 2 (3 punctures), Aut(X_S) and Aut(Y_S) are isomorphic (both S_3).

  Part (2): For any finite metric graph (abstract tropical curve) Gamma with positive edge
  lengths and positive integer multiplicities, we define its metric-graph automorphism group
  MetricGraphAut Gamma, its first homology lattice H_1(Gamma, Z) with edge-length polarization
  Q_Gamma, its principally polarized tropical Jacobian automorphism group TropJacAut Gamma,
  and the canonical tropical Torelli homomorphism
    torelliHom Gamma : MetricGraphAut Gamma ->* TropJacAut Gamma.
  We establish the complete behavior of torelliHom on minimal (no 2-valent vertices) curves:
  - Genus 0 (star trees corresponding to Y_S for |S| >= 2): TropAut S is isomorphic to
    MetricGraphAut (starTree (Option S)), while TropJacAut is trivial (order 1).
  - Positive genus non-injectivity: on the minimal genus-1 curve loopTwoLeaves (a loop with
    two equal-length leaves at the base vertex), |Aut(Gamma)| = 4 and |Aut(Jac(Gamma))| = 2;
    torelliHom is surjective but not injective.
  - Positive genus non-surjectivity: on the 3-regular, leaf-free genus-3 curve asymK4
    (K_4 with distinct edge lengths 1..6), |Aut(Gamma)| = 1 while |Aut(Jac(Gamma))| >= 2
    (because -Id is nontrivial); torelliHom is not surjective.
  - Positive genus isomorphism: on the 3-regular genus-2 balanced theta curve thetaGraph,
    torelliHom is bijective and both groups have order 12.
-/

namespace OMA.S_mo_372475

noncomputable section

open scoped LinearAlgebra.Projectivization MatrixGroups

/-! ## Part 1: Punctured Projective Line Over Hahn Series and Its Tropicalization -/

/-- The valued field `K = C((t^R))` of generalized Puiseux / Hahn series over `C`
with value group `R` and Mathlib additive valuation `HahnSeries.addVal R C`. -/
abbrev TropField : Type := HahnSeries ℝ ℂ

/-- Affine point `[a : 1]` in `P^1(K)`. -/
def affinePt (a : TropField) : Projectivization TropField (Fin 2 → TropField) :=
  Projectivization.mk TropField ![a, 1] (by
    intro h
    have h1 := congrFun h 1
    simp at h1)

/-- Point at infinity `[1 : 0]` in `P^1(K)`. -/
def infPt : Projectivization TropField (Fin 2 → TropField) :=
  Projectivization.mk TropField ![1, 0] (by
    intro h
    have h0 := congrFun h 0
    simp at h0)

/-- The `|S| + 1` punctures of `X_S = P^1_K \ (C(S) union {infinity})`,
indexed by `Option S` (`none` = infinity, `some s` = `[C(s) : 1]`). -/
def punctureMap (S : Finset ℂ) : Option S → Projectivization TropField (Fin 2 → TropField)
  | none => infPt
  | some s => affinePt (HahnSeries.C s.1)

/-- The puncture set `C(S) union {infinity}` inside `P^1(K)`. -/
def punctureSet (S : Finset ℂ) : Set (Projectivization TropField (Fin 2 → TropField)) :=
  Set.range (punctureMap S)

/-- Algebraic automorphism group `Aut(X_S)` of the punctured projective line
`X_S = P^1_K \ (C(S) union {infinity})`: the subgroup of `PGL(2, K)` preserving
the puncture set. -/
def CurveAut (S : Finset ℂ) : Subgroup (Matrix.ProjGenLinGroup (Fin 2) TropField) where
  carrier := { g | ∀ p, g • p ∈ punctureSet S ↔ p ∈ punctureSet S }
  one_mem' p := by simp
  mul_mem' {g h} hg hh p := by
    rw [mul_smul, hg, hh]
  inv_mem' {g} hg p := by
    have h := hg (g⁻¹ • p)
    simpa [smul_inv_smul] using h.symm

/-- Tropicalization `trop(X_S) subset R^S`: the image of `X_S(K)` embedded into `(K^x)^S`
via `x |-> (x - C(s))_{s in S}` under the coordinatewise additive valuation
`HahnSeries.addVal R C`. -/
def tropCurve (S : Finset ℂ) : Set (S → ℝ) :=
  { w | ∃ x : TropField,
    (∀ s : S, x ≠ HahnSeries.C s.1) ∧
    ∀ s : S, HahnSeries.addVal ℝ ℂ (x - HahnSeries.C s.1) = (w s : WithTop ℝ) }

/-- The tropical linear hypersurface associated to the defining linear equation
`y_{s1} - y_{s2} + C(s1 - s2) = 0` in `I(X_S)`: the locus where `min(w s1, w s2, 0)`
is attained at least twice. -/
def tropLinearHypersurface (S : Finset ℂ) (s₁ s₂ : S) : Set (S → ℝ) :=
  { w | (w s₁ = w s₂ ∧ w s₁ ≤ 0) ∨ (w s₁ = 0 ∧ 0 ≤ w s₂) ∨ (w s₂ = 0 ∧ 0 ≤ w s₁) }

/-- The tropical variety `trop(I(X_S))` cut out by the linear equations of `X_S` in `(K^x)^S`. -/
def tropIdealVariety (S : Finset ℂ) : Set (S → ℝ) :=
  ⋂ (s₁ : S) (s₂ : S) (_ : s₁ ≠ s₂), tropLinearHypersurface S s₁ s₂

/-- Primitive integral ray direction vectors in `R^S`:
`none` gives `(-1, ..., -1)` and `some s` gives the coordinate basis vector `e_s`. -/
def rayVec (S : Finset ℂ) : Option S → (S → ℝ)
  | none => fun _ => -1
  | some s => fun t => if t = s then 1 else 0

/-- The balanced 1-dimensional tropical star fan in `R^S` with `|S| + 1` rays meeting at `0`. -/
def starFan (S : Finset ℂ) : Set (S → ℝ) :=
  { w | ∃ (i : Option S) (r : ℝ), 0 ≤ r ∧ w = r • rayVec S i }

/-- Two points in `R^S` lie on the same closed ray from the origin. -/
def sameRay {S : Finset ℂ} (u v : S → ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ (u = t • v ∨ v = t • u)

/-- Intrinsic tropical lattice path distance on `Y_S = trop(X_S) subset R^S`.
Along each primitive ray `R_{>= 0} * v_i`, lattice distance from the origin is `||w||`
(the `l_infty` norm on `S -> R`), so the geodesic distance on the star fan is
`| ||u|| - ||v|| |` on the same ray and `||u|| + ||v||` across distinct rays. -/
noncomputable def tropDist (S : Finset ℂ) (u v : S → ℝ) : ℝ :=
  open Classical in
  if sameRay u v then |‖u‖ - ‖v‖| else ‖u‖ + ‖v‖

/-- Automorphism group `Aut(Y_S)` of the tropical curve `Y_S = trop(X_S)`
(Joyner-Ksir-Grant Melles, Def. [5]): homeomorphisms of the underlying topological space
`Y_S subset R^S` that are isometries for the intrinsic tropical lattice metric `tropDist S`
(all rays have multiplicity 1). -/
def TropAut (S : Finset ℂ) : Subgroup (Equiv.Perm { w : S → ℝ // w ∈ tropCurve S }) where
  carrier := { g | Continuous g ∧ Continuous g.symm ∧
    ∀ u v, tropDist S (g u).1 (g v).1 = tropDist S u.1 v.1 }
  one_mem' := ⟨continuous_id, continuous_id, fun _ _ => rfl⟩
  mul_mem' {g h} hg hh :=
    ⟨hg.1.comp hh.1, hh.2.1.comp hg.2.1, fun u v => by
      change tropDist S (g (h u)).1 (g (h v)).1 = tropDist S u.1 v.1
      rw [hg.2.2, hh.2.2]⟩
  inv_mem' {g} hg :=
    ⟨hg.2.1, hg.1, fun u v => by
      change tropDist S (g.symm u).1 (g.symm v).1 = tropDist S u.1 v.1
      have h := hg.2.2 (g.symm u) (g.symm v)
      simpa using h.symm⟩

/-- Compatibility between an algebraic automorphism `g : CurveAut S` and a tropical
automorphism `f : TropAut S`: `f` permutes the open rays `R_{> 0} * rayVec S i` in the
exact same way that `g` permutes the corresponding punctures `punctureMap S i`. -/
def CompatAut (S : Finset ℂ) (g : CurveAut S) (f : TropAut S) : Prop :=
  ∀ (i j : Option S),
    g.1 • punctureMap S i = punctureMap S j ↔
      ∀ (r : ℝ), 0 < r → ∀ (hu : r • rayVec S i ∈ tropCurve S),
        (f.1 ⟨r • rayVec S i, hu⟩).1 = r • rayVec S j

/-- The 1-point finite set `{0} subset C` giving `X_{S1} = P^1 \ {0, infinity} = G_m`. -/
def S1 : Finset ℂ := {0}

/-- The 3-point finite set `{0, 1, 3} subset C` giving the 4-puncture curve
`X_{S4} = P^1 \ {0, 1, 3, infinity}` with generic cross-ratio. -/
def S4 : Finset ℂ := {0, 1, 3}

/-! ## Part 2: Finite Metric Graphs, Tropical Jacobians, and the Tropical Torelli Map -/

/-- A finite metric graph (abstract tropical curve) with vertex type `V`, edge type `E`,
reference orientation `src, tgt : E -> V`, positive edge lengths `len`, and positive
integer edge multiplicities `mult`. -/
structure MetricGraph (V E : Type) where
  src : E → V
  tgt : E → V
  len : E → ℝ
  len_pos : ∀ e, 0 < len e
  mult : E → ℕ
  mult_pos : ∀ e, 0 < mult e

/-- Orientation reversal on directed edges `E x Bool`, where `(e, false)` is `e` in its
reference orientation `src e -> tgt e` and `(e, true)` is its opposite `tgt e -> src e`. -/
def flipDir {E : Type} (d : E × Bool) : E × Bool :=
  (d.1, !d.2)

/-- Source vertex of a directed edge in `Gamma`. -/
def dirSrc {V E : Type} (Γ : MetricGraph V E) (d : E × Bool) : V :=
  if d.2 then Γ.tgt d.1 else Γ.src d.1

/-- Topological valence (degree) of a vertex `v` in `Gamma` (a loop contributes 2). -/
def vertexDeg {V E : Type} [DecidableEq V] [Fintype E] (Γ : MetricGraph V E) (v : V) : ℕ :=
  (Finset.univ.filter fun d : E × Bool => dirSrc Γ d = v).card

/-- Automorphism group `Aut(Gamma)` of a finite metric graph `Gamma` (Joyner-Ksir-Grant Melles
graph automorphisms): pairs `(vPerm, dPerm)` permuting vertices and directed edges while
commuting with orientation reversal and preserving incidence, edge lengths, and multiplicities. -/
def MetricGraphAut {V E : Type} (Γ : MetricGraph V E) :
    Subgroup (Equiv.Perm V × Equiv.Perm (E × Bool)) where
  carrier := { g |
    (∀ d, g.2 (flipDir d) = flipDir (g.2 d)) ∧
    (∀ d, dirSrc Γ (g.2 d) = g.1 (dirSrc Γ d)) ∧
    (∀ d, Γ.len (g.2 d).1 = Γ.len d.1) ∧
    (∀ d, Γ.mult (g.2 d).1 = Γ.mult d.1) }
  one_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  mul_mem' {g h} hg hh :=
    ⟨fun d => by
        change g.2 (h.2 (flipDir d)) = flipDir (g.2 (h.2 d))
        rw [hh.1, hg.1],
     fun d => by
        change dirSrc Γ (g.2 (h.2 d)) = g.1 (h.1 (dirSrc Γ d))
        rw [hg.2.1, hh.2.1],
     fun d => by
        change Γ.len (g.2 (h.2 d)).1 = Γ.len d.1
        rw [hg.2.2.1, hh.2.2.1],
     fun d => by
        change Γ.mult (g.2 (h.2 d)).1 = Γ.mult d.1
        rw [hg.2.2.2, hh.2.2.2]⟩
  inv_mem' {g} hg :=
    ⟨fun d => by
        change g.2.symm (flipDir d) = flipDir (g.2.symm d)
        apply g.2.injective
        rw [Equiv.apply_symm_apply, hg.1, Equiv.apply_symm_apply],
     fun d => by
        change dirSrc Γ (g.2.symm d) = g.1.symm (dirSrc Γ d)
        apply g.1.injective
        rw [Equiv.apply_symm_apply, ← hg.2.1, Equiv.apply_symm_apply],
     fun d => by
        change Γ.len (g.2.symm d).1 = Γ.len d.1
        have h := hg.2.2.1 (g.2.symm d)
        simpa using h.symm,
     fun d => by
        change Γ.mult (g.2.symm d).1 = Γ.mult d.1
        have h := hg.2.2.2 (g.2.symm d)
        simpa using h.symm⟩

/-- Antisymmetric extension of a 1-chain `c : E -> Z` to directed edges `E x Bool`. -/
def dirChain {E : Type} (c : E → ℤ) (d : E × Bool) : ℤ :=
  if d.2 then -c d.1 else c d.1

/-- Cellular boundary map `partial : C_1(Gamma, Z) -> C_0(Gamma, Z)`:
`(partial c) v = sum_{tgt e = v} c e - sum_{src e = v} c e`. -/
def boundaryMap {V E : Type} [DecidableEq V] [Fintype E] (Γ : MetricGraph V E) :
    (E → ℤ) →ₗ[ℤ] (V → ℤ) where
  toFun c v := ∑ d : E × Bool, if dirSrc Γ d = v then -dirChain c d else 0
  map_add' c₁ c₂ := by
    ext v
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rcases d with ⟨e, b⟩
    split_ifs
    · cases b
      · simp [dirChain]; ring
      · simp [dirChain]
    · simp
  map_smul' r c := by
    ext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rcases d with ⟨e, b⟩
    split_ifs
    · cases b <;> simp [dirChain]
    · simp

/-- First homology lattice `H_1(Gamma, Z) = ker(partial)` of `Gamma`. -/
def H1 {V E : Type} [DecidableEq V] [Fintype E] (Γ : MetricGraph V E) :
    Submodule ℤ (E → ℤ) :=
  LinearMap.ker (boundaryMap Γ)

/-- Edge-length inner product `Q_Gamma` on 1-chains, defining the principal polarization of
the tropical Jacobian `Jac(Gamma) = Hom(H_1(Gamma, Z), R) / H_1(Gamma, Z)`. -/
def jacForm {V E : Type} [Fintype E] (Γ : MetricGraph V E) (c₁ c₂ : E → ℤ) : ℝ :=
  ∑ e : E, Γ.len e * (c₁ e : ℝ) * (c₂ e : ℝ)

/-- Automorphism group `Aut(Jac(Gamma))` of the principally polarized tropical Jacobian
`(H_1(Gamma, Z), Q_Gamma)`: `Z`-linear automorphisms of `H_1(Gamma, Z)` preserving `Q_Gamma`. -/
def TropJacAut {V E : Type} [DecidableEq V] [Fintype E] (Γ : MetricGraph V E) :
    Subgroup (H1 Γ ≃ₗ[ℤ] H1 Γ) where
  carrier := { φ | ∀ c₁ c₂ : H1 Γ, jacForm Γ (φ c₁).1 (φ c₂).1 = jacForm Γ c₁.1 c₂.1 }
  one_mem' _ _ := rfl
  mul_mem' {φ ψ} hφ hψ c₁ c₂ := by
    change jacForm Γ (φ (ψ c₁)).1 (φ (ψ c₂)).1 = jacForm Γ c₁.1 c₂.1
    rw [hφ, hψ]
  inv_mem' {φ} hφ c₁ c₂ := by
    change jacForm Γ (φ.symm c₁).1 (φ.symm c₂).1 = jacForm Γ c₁.1 c₂.1
    have h := hφ (φ.symm c₁) (φ.symm c₂)
    simpa using h.symm

/-- Pushforward of a 1-chain `c : E -> Z` along a metric-graph automorphism `g`. -/
def pushChain {V E : Type} (Γ : MetricGraph V E) (g : MetricGraphAut Γ) (c : E → ℤ) : E → ℤ :=
  fun e => dirChain c (g.1.2.symm (e, false))

/-- Pushforward on `H_1(Gamma, Z)` induced by `g : MetricGraphAut Gamma`. -/
def pushH1Lin {V E : Type} [DecidableEq V] [Fintype E]
    (Γ : MetricGraph V E) (g : MetricGraphAut Γ) : H1 Γ →ₗ[ℤ] H1 Γ where
  toFun c := ⟨pushChain Γ g c.1, by
    change boundaryMap Γ (pushChain Γ g c.1) = 0
    ext v
    have hc : boundaryMap Γ c.1 (g.1.1.symm v) = 0 := congrFun (LinearMap.mem_ker.mp c.2) _
    have hdir : ∀ d : E × Bool, dirChain (pushChain Γ g c.1) d = dirChain c.1 (g.1.2.symm d) := by
      rintro ⟨e, b⟩
      cases b
      · rfl
      · have hflip : g.1.2.symm (e, true) = flipDir (g.1.2.symm (e, false)) := by
          apply g.1.2.injective
          rw [Equiv.apply_symm_apply, g.2.1, Equiv.apply_symm_apply]
          rfl
        rw [hflip]
        change -dirChain c.1 (g.1.2.symm (e, false)) =
          dirChain c.1 (flipDir (g.1.2.symm (e, false)))
        rcases g.1.2.symm (e, false) with ⟨e₁, b₁⟩
        cases b₁ <;> simp [dirChain, flipDir]
    change (∑ d : E × Bool, if dirSrc Γ d = v then -dirChain (pushChain Γ g c.1) d else 0) = 0
    have hsum : (∑ d : E × Bool, if dirSrc Γ d = v then -dirChain (pushChain Γ g c.1) d else 0) =
        ∑ d' : E × Bool, if dirSrc Γ d' = g.1.1.symm v then -dirChain c.1 d' else 0 := by
      refine Fintype.sum_equiv g.1.2.symm _ _ fun d => ?_
      rw [hdir]
      have hsrc : dirSrc Γ d = v ↔ dirSrc Γ (g.1.2.symm d) = g.1.1.symm v := by
        constructor
        · intro hv
          apply g.1.1.injective
          rw [← g.2.2.1, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hv]
        · intro hv
          have := congrArg g.1.1 hv
          rw [← g.2.2.1, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
          exact this
      simp [hsrc]
    rw [hsum]
    exact hc⟩
  map_add' c₁ c₂ := by
    apply Subtype.ext
    ext e
    simp only [Submodule.coe_add, Pi.add_apply, pushChain]
    rcases g.1.2.symm (e, false) with ⟨e₁, b₁⟩
    cases b₁
    · simp [dirChain]
    · simp [dirChain]; ring
  map_smul' r c := by
    apply Subtype.ext
    ext e
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, pushChain]
    rcases g.1.2.symm (e, false) with ⟨e₁, b₁⟩
    cases b₁ <;> simp [dirChain]

/-- `Z`-linear equivalence on `H_1(Gamma, Z)` induced by `g : MetricGraphAut Gamma`. -/
def pushH1Equiv {V E : Type} [DecidableEq V] [Fintype E]
    (Γ : MetricGraph V E) (g : MetricGraphAut Γ) : H1 Γ ≃ₗ[ℤ] H1 Γ :=
  LinearEquiv.ofLinearMap (pushH1Lin Γ g) (pushH1Lin Γ g⁻¹)
    (by
      ext c e
      change dirChain (pushChain Γ g⁻¹ c.1) (g.1.2.symm (e, false)) = c.1 e
      have hdir : ∀ d : E × Bool,
          dirChain (pushChain Γ g⁻¹ c.1) d = dirChain c.1 (g.1.2 d) := by
        rintro ⟨e', b⟩
        cases b
        · rfl
        · have hflip : g.1.2 (e', true) = flipDir (g.1.2 (e', false)) := g.2.1 (e', false)
          rw [hflip]
          change -dirChain c.1 (g.1.2 (e', false)) = dirChain c.1 (flipDir (g.1.2 (e', false)))
          rcases g.1.2 (e', false) with ⟨e₁, b₁⟩
          cases b₁ <;> simp [dirChain, flipDir]
      rw [hdir, Equiv.apply_symm_apply]
      rfl)
    (by
      ext c e
      change dirChain (pushChain Γ g c.1) (g.1.2 (e, false)) = c.1 e
      have hdir : ∀ d : E × Bool,
          dirChain (pushChain Γ g c.1) d = dirChain c.1 (g.1.2.symm d) := by
        rintro ⟨e', b⟩
        cases b
        · rfl
        · have hflip : g.1.2.symm (e', true) = flipDir (g.1.2.symm (e', false)) := by
            apply g.1.2.injective
            rw [Equiv.apply_symm_apply, g.2.1, Equiv.apply_symm_apply]
            rfl
          rw [hflip]
          change -dirChain c.1 (g.1.2.symm (e', false)) =
            dirChain c.1 (flipDir (g.1.2.symm (e', false)))
          rcases g.1.2.symm (e', false) with ⟨e₁, b₁⟩
          cases b₁ <;> simp [dirChain, flipDir]
      rw [hdir, Equiv.symm_apply_apply]
      rfl)

/-- Canonical tropical Torelli homomorphism `Aut(Gamma) ->* Aut(Jac(Gamma))` induced by
pushforward on first homology `H_1(Gamma, Z)`. -/
def torelliHom {V E : Type} [DecidableEq V] [Fintype E] (Γ : MetricGraph V E) :
    MetricGraphAut Γ →* TropJacAut Γ where
  toFun g := ⟨pushH1Equiv Γ g, fun c₁ c₂ => by
    have hdir : ∀ (c : E → ℤ) (d : E × Bool),
        dirChain (pushChain Γ g c) d = dirChain c (g.1.2.symm d) := by
      intro c
      rintro ⟨e, b⟩
      cases b
      · rfl
      · have hflip : g.1.2.symm (e, true) = flipDir (g.1.2.symm (e, false)) := by
          apply g.1.2.injective
          rw [Equiv.apply_symm_apply, g.2.1, Equiv.apply_symm_apply]
          rfl
        rw [hflip]
        change -dirChain c (g.1.2.symm (e, false)) =
          dirChain c (flipDir (g.1.2.symm (e, false)))
        rcases g.1.2.symm (e, false) with ⟨e₁, b₁⟩
        cases b₁ <;> simp [dirChain, flipDir]
    have hdouble : ∀ (a b : E → ℤ),
        2 * jacForm Γ a b =
          ∑ d : E × Bool, Γ.len d.1 * (dirChain a d : ℝ) * (dirChain b d : ℝ) := by
      intro a b
      rw [jacForm, Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp [dirChain]
      ring
    have h2 : 2 * jacForm Γ (pushChain Γ g c₁.1) (pushChain Γ g c₂.1) =
        2 * jacForm Γ c₁.1 c₂.1 := by
      rw [hdouble, hdouble]
      refine Fintype.sum_equiv g.1.2.symm _ _ fun d => ?_
      have hlen : Γ.len d.1 = Γ.len (g.1.2.symm d).1 := by
        have h := g.2.2.2.1 (g.1.2.symm d)
        simpa using h
      rw [hlen, hdir, hdir]
    change jacForm Γ (pushChain Γ g c₁.1) (pushChain Γ g c₂.1) = jacForm Γ c₁.1 c₂.1
    linarith⟩
  map_one' := by
    apply Subtype.ext
    ext c e
    rfl
  map_mul' g h := by
    apply Subtype.ext
    ext c e
    change dirChain c.1 ((g.1.2 * h.1.2).symm (e, false)) =
      dirChain (pushChain Γ h c.1) (g.1.2.symm (e, false))
    have hdir : ∀ d : E × Bool,
        dirChain (pushChain Γ h c.1) d = dirChain c.1 (h.1.2.symm d) := by
      rintro ⟨e', b⟩
      cases b
      · rfl
      · have hflip : h.1.2.symm (e', true) = flipDir (h.1.2.symm (e', false)) := by
          apply h.1.2.injective
          rw [Equiv.apply_symm_apply, h.2.1, Equiv.apply_symm_apply]
          rfl
        rw [hflip]
        change -dirChain c.1 (h.1.2.symm (e', false)) =
          dirChain c.1 (flipDir (h.1.2.symm (e', false)))
        rcases h.1.2.symm (e', false) with ⟨e₁, b₁⟩
        cases b₁ <;> simp [dirChain, flipDir]
    rw [hdir]
    rfl

/-- Genus-0 star tree with central vertex `none` and `|alpha|` equal-length leaves
(the compactified minimal graph of the tropical curve `Y_S` when `alpha = Option S`). -/
def starTree (α : Type) : MetricGraph (Option α) α where
  src _ := none
  tgt a := some a
  len _ := 1
  len_pos _ := zero_lt_one
  mult _ := 1
  mult_pos _ := Nat.one_pos

/-- Minimal genus-1 tropical curve (no 2-valent vertices): one loop of length 1 at vertex `0`
and two leaves of length 1 attached at vertex `0`. -/
def loopTwoLeaves : MetricGraph (Fin 3) (Fin 3) where
  src := ![0, 0, 0]
  tgt := ![0, 1, 2]
  len _ := 1
  len_pos _ := zero_lt_one
  mult _ := 1
  mult_pos _ := Nat.one_pos

/-- Minimal 3-regular, leaf-free genus-3 tropical curve: complete graph `K_4` with six
pairwise distinct edge lengths `1, 2, 3, 4, 5, 6`. -/
def asymK4 : MetricGraph (Fin 4) (Fin 6) where
  src := ![0, 0, 0, 1, 1, 2]
  tgt := ![1, 2, 3, 2, 3, 3]
  len := ![1, 2, 3, 4, 5, 6]
  len_pos e := by fin_cases e <;> norm_num
  mult _ := 1
  mult_pos _ := Nat.one_pos

/-- Minimal 3-regular, leaf-free genus-2 balanced theta curve: two vertices of valence 3
joined by three parallel edges of length 1. -/
def thetaGraph : MetricGraph (Fin 2) (Fin 3) where
  src _ := 0
  tgt _ := 1
  len _ := 1
  len_pos _ := zero_lt_one
  mult _ := 1
  mult_pos _ := Nat.one_pos

/-! ## Main Theorem (`OMA.S_mo_372475.main`) -/

theorem main :
    -- Part 1(a): Explicit tropicalization = tropical ideal variety = balanced star fan
    (∀ S : Finset ℂ, tropCurve S = tropIdealVariety S ∧ tropCurve S = starFan S) ∧
    -- Part 1(b): Aut(Y_S) = Sym(Option S) and canonical injective ray-compatible map
    -- Aut(X_S) ->* Aut(Y_S) for every S with |S| >= 2
    (∀ S : Finset ℂ, 2 ≤ S.card →
      Nonempty (TropAut S ≃* Equiv.Perm (Option S)) ∧
      ∃ ρ : CurveAut S →* TropAut S,
        Function.Injective ρ ∧
        (∀ g, CompatAut S g (ρ g)) ∧
        (∀ ρ' : CurveAut S →* TropAut S, (∀ g, CompatAut S g (ρ' g)) → ρ' = ρ)) ∧
    -- Part 1(c): Boundary case |S| = 2 (3 punctures): Aut(X_S) ~= Aut(Y_S) ~= S_3
    (∀ S : Finset ℂ, S.card = 2 → Nonempty (CurveAut S ≃* TropAut S)) ∧
    -- Part 1(d): Concrete 4-puncture negative answer to Aut(Y) <= Aut(X) for S4 = {0, 1, 3}
    (Nat.card (CurveAut S4) = 4 ∧
      Nat.card (TropAut S4) = 24 ∧
      (¬ ∃ φ : TropAut S4 →* CurveAut S4, Function.Injective φ) ∧
      (∃ f : TropAut S4,
        (∀ r : ℝ, 0 < r →
          (∀ h0 : r • rayVec S4 (some ⟨0, by simp [S4]⟩) ∈ tropCurve S4,
            (f.1 ⟨r • rayVec S4 (some ⟨0, by simp [S4]⟩), h0⟩).1 =
              r • rayVec S4 (some ⟨1, by simp [S4]⟩)) ∧
          (∀ h1 : r • rayVec S4 (some ⟨1, by simp [S4]⟩) ∈ tropCurve S4,
            (f.1 ⟨r • rayVec S4 (some ⟨1, by simp [S4]⟩), h1⟩).1 =
              r • rayVec S4 (some ⟨0, by simp [S4]⟩)) ∧
          (∀ h3 : r • rayVec S4 (some ⟨3, by simp [S4]⟩) ∈ tropCurve S4,
            (f.1 ⟨r • rayVec S4 (some ⟨3, by simp [S4]⟩), h3⟩).1 =
              r • rayVec S4 (some ⟨3, by simp [S4]⟩)) ∧
          (∀ hi : r • rayVec S4 none ∈ tropCurve S4,
            (f.1 ⟨r • rayVec S4 none, hi⟩).1 = r • rayVec S4 none)) ∧
        ¬ ∃ g : CurveAut S4, CompatAut S4 g f)) ∧
    -- Part 1(e): Unconditional negative answer to Aut(Y) <= Aut(X) for EVERY S with |S| >= 4
    (∀ S : Finset ℂ, 4 ≤ S.card →
      Nat.card (CurveAut S) ≤ (S.card + 1) * S.card * (S.card - 1) ∧
      (S.card + 1) * S.card * (S.card - 1) < Nat.card (TropAut S) ∧
      ¬ ∃ φ : TropAut S →* CurveAut S, Function.Injective φ) ∧
    -- Part 1(f): Failure of the converse Aut(X) <= Aut(Y) for S1 = {0} (X = G_m, Y = R)
    (¬ ∃ φ : CurveAut S1 →* TropAut S1, Function.Injective φ) ∧
    -- Part 2(a): Genus-0 collapse connecting Y_S directly to its minimal star tree
    (∀ S : Finset ℂ, 2 ≤ S.card →
      Nonempty (TropAut S ≃* MetricGraphAut (starTree (Option S))) ∧
      Nat.card (TropJacAut (starTree (Option S))) = 1 ∧
      ¬ Function.Injective (torelliHom (starTree (Option S)))) ∧
    -- Part 2(b): Positive-genus non-injectivity on minimal genus-1 curve loopTwoLeaves
    ((∀ v, vertexDeg loopTwoLeaves v ≠ 2) ∧
      Nat.card (MetricGraphAut loopTwoLeaves) = 4 ∧
      Nat.card (TropJacAut loopTwoLeaves) = 2 ∧
      Function.Surjective (torelliHom loopTwoLeaves) ∧
      ¬ Function.Injective (torelliHom loopTwoLeaves)) ∧
    -- Part 2(c): Positive-genus non-surjectivity on 3-regular genus-3 curve asymK4
    ((∀ v, vertexDeg asymK4 v = 3) ∧
      Nat.card (MetricGraphAut asymK4) = 1 ∧
      2 ≤ Nat.card (TropJacAut asymK4) ∧
      ¬ Function.Surjective (torelliHom asymK4)) ∧
    -- Part 2(d): Positive-genus isomorphism on 3-regular genus-2 balanced theta curve
    ((∀ v, vertexDeg thetaGraph v = 3) ∧
      Function.Bijective (torelliHom thetaGraph) ∧
      Nat.card (MetricGraphAut thetaGraph) = 12) := by
  sorry

end

end OMA.S_mo_372475
