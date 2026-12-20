import Mathlib

/-!
# A cohomology associated to a (not necessarily integrable) distribution (Hilbert 16th problem and dynamical Lefschetz trace formula 2)

Source: https://mathoverflow.net/questions/335820/a-cohomology-associated-to-a-not-necessarily-integrable-distribution-hilbert
Credit: @chenyangsu

Let `(M, D)` be a smooth manifold `M` equipped with a (not necessarily integrable) smooth
distribution `D`. The de Rham complex `Omega^*(M)` has the subcomplex
`Omega^*(M, D) = { alpha in Omega^*(M) | alpha|_D = 0 and d(alpha)|_D = 0 }`.
Passing to the quotient complex `Omega^*(M) / Omega^*(M, D)` and replacing the coboundaries
with their smooth (`C^infty`) topology closure produces the reduced cohomology `H^*(M, D)`
of `M` along `D`.

Given a smooth flow `phi_t` of a vector field `X` on `M` preserving `D` (in particular,
transverse to a codimension-one distribution `D` with no fixed points and finitely many
primitive periodic orbits, all of whose iterates are nondegenerate), the question asks
whether the dynamical Lefschetz trace formula (as in Deninger's program for foliated flows)
remains valid for `H^*(M, D)`.

We state the affirmative validity property: for every closed smooth connected embedded
submanifold `M` in `R^(d + 1 + c)` of dimension `d + 1`, every smooth codimension-one
distribution `D` of rank `d` on `M`, and every smooth global flow `phi` of a vector field `X`
preserving `D`, everywhere transverse to `D`, with finitely many periodic orbits all of whose
iterates are nondegenerate, either:
1. in every degree `k`, the reduced cohomology `H^k(M, D)` admits a Hausdorff topological
   vector space realization on which, for every smooth compactly supported test function
   `psi` supported in `(0, infty)`, the smeared pullback operator `int psi(t) phi_t^* dt`
   acts as a compact operator (a necessary condition for trace-class / nuclear traces), or
2. both some even degree and some odd degree have infinite-dimensional reduced cohomology
   (allowing cancellation of infinite-dimensional subspaces in an alternating supertrace).

Ambient representation: for a closed smooth embedded submanifold `M` in `R^N`, every smooth
differential `k`-form on `M` extends smoothly to `R^N`, and forms vanishing on `T M` lie in
`Omega^k(M, D)`, so the quotient `Omega^k(M) / Omega^k(M, D)` and its `C^infty` quotient
topology coincide with the quotient of smooth ambient `k`-forms on `R^N` by the ambient
subcomplex `{ alpha | alpha|_D = 0 and (extDeriv alpha)|_D = 0 }` equipped with the `C^infty`
seminorms on `M`.
-/

namespace OMA.S_mo_335820

open MeasureTheory

/-- Euclidean ambient space `R^N`. -/
abbrev Eucl (N : ℕ) := Fin N → ℝ

/-- The geometric tangent set `T_p M` of a subset `M` of `R^N` at `p`, consisting of velocities
of smooth curves lying in `M` and passing through `p` at time `0`. -/
def tangentSet {N : ℕ} (M : Set (Eucl N)) (p : Eucl N) : Set (Eucl N) :=
  {v | ∃ γ : ℝ → Eucl N, ContDiff ℝ (⊤ : ℕ∞) γ ∧ (∀ t, γ t ∈ M) ∧ γ 0 = p ∧ deriv γ 0 = v}

/-- `M` is a closed (compact, boundaryless) nonempty connected smooth embedded submanifold of
`R^(m + c)` of dimension `m` and codimension `c`, given locally as a regular zero locus. -/
def IsClosedSmoothSubmanifold {m c : ℕ} (M : Set (Eucl (m + c))) : Prop :=
  IsCompact M ∧ M.Nonempty ∧ IsConnected M ∧
  ∀ p ∈ M, ∃ U : Set (Eucl (m + c)), IsOpen U ∧ p ∈ U ∧
    ∃ F : Eucl (m + c) → Eucl c, ContDiff ℝ (⊤ : ℕ∞) F ∧
      (∀ q ∈ U, q ∈ M ↔ F q = 0) ∧ Function.Surjective (fderiv ℝ F p)

/-- `D` is a smooth rank-`d` distribution on `M`: each fiber `D p` lies in `T_p M` and is
locally spanned by `d` linearly independent smooth vector fields. -/
def IsSmoothDistribution {N : ℕ} (M : Set (Eucl N))
    (D : Eucl N → Submodule ℝ (Eucl N)) (d : ℕ) : Prop :=
  (∀ p ∈ M, (D p : Set (Eucl N)) ⊆ tangentSet M p) ∧
  ∀ p ∈ M, ∃ U : Set (Eucl N), IsOpen U ∧ p ∈ U ∧
    ∃ V : Fin d → Eucl N → Eucl N,
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (V i)) ∧
      ∀ q ∈ M ∩ U,
        LinearIndependent ℝ (fun i => V i q) ∧
        Submodule.span ℝ (Set.range (fun i => V i q)) = D q

/-- An ambient differential `k`-form on `R^N`. -/
abbrev Form (N k : ℕ) := Eucl N → Eucl N [⋀^Fin k]→L[ℝ] ℝ

/-- A differential `k`-form vanishes along the distribution `D` over `M`. -/
def VanishesOn {N k : ℕ} (M : Set (Eucl N)) (D : Eucl N → Submodule ℝ (Eucl N))
    (ω : Form N k) : Prop :=
  ∀ p ∈ M, ∀ v : Fin k → Eucl N, (∀ i, v i ∈ D p) → ω p v = 0

/-- The subcomplex `Omega^k(M, D) = { alpha | alpha|_D = 0 and (d alpha)|_D = 0 }`
(on smooth ambient `k`-forms). -/
noncomputable def Subcomplex {N : ℕ} (M : Set (Eucl N)) (D : Eucl N → Submodule ℝ (Eucl N))
    (k : ℕ) : Submodule ℝ (Form N k) where
  carrier := {ω | ContDiff ℝ (⊤ : ℕ∞) ω ∧ VanishesOn M D ω ∧ VanishesOn M D (extDeriv ω)}
  zero_mem' := by
    refine ⟨contDiff_const, fun _ _ _ _ => rfl, fun p _ v _ => ?_⟩
    have h0 : extDeriv (0 : Form N k) p = 0 := by
      change ContinuousAlternatingMap.alternatizeUncurryFin
        (fderiv ℝ (fun _ : Eucl N => (0 : Eucl N [⋀^Fin k]→L[ℝ] ℝ)) p) = 0
      rw [fderiv_const_apply, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
    simp [h0]
  add_mem' := by
    intro ω₁ ω₂ h₁ h₂
    refine ⟨h₁.1.add h₂.1, fun p hp v hv => ?_, fun p hp v hv => ?_⟩
    · change ω₁ p v + ω₂ p v = 0
      rw [h₁.2.1 p hp v hv, h₂.2.1 p hp v hv, add_zero]
    · have hd₁ : DifferentiableAt ℝ ω₁ p := h₁.1.differentiable (by simp) p
      have hd₂ : DifferentiableAt ℝ ω₂ p := h₂.1.differentiable (by simp) p
      change extDeriv (ω₁ + ω₂) p v = 0
      rw [extDeriv_add hd₁ hd₂]
      change extDeriv ω₁ p v + extDeriv ω₂ p v = 0
      rw [h₁.2.2 p hp v hv, h₂.2.2 p hp v hv, add_zero]
  smul_mem' := by
    intro c ω h
    refine ⟨h.1.const_smul c, fun p hp v hv => ?_, fun p hp v hv => ?_⟩
    · change c • ω p v = 0
      rw [h.2.1 p hp v hv, smul_zero]
    · change extDeriv (c • ω) p v = 0
      rw [extDeriv_smul]
      change c • extDeriv ω p v = 0
      rw [h.2.2 p hp v hv, smul_zero]

/-- Cocycles of the quotient complex `Omega^*(M) / Omega^*(M, D)`: smooth forms `alpha` with
`(d alpha)|_D = 0` (since `d(d alpha) = 0` automatically). -/
noncomputable def Cocycles {N : ℕ} (M : Set (Eucl N)) (D : Eucl N → Submodule ℝ (Eucl N))
    (k : ℕ) : Submodule ℝ (Form N k) where
  carrier := {ω | ContDiff ℝ (⊤ : ℕ∞) ω ∧ VanishesOn M D (extDeriv ω)}
  zero_mem' := by
    refine ⟨contDiff_const, fun p _ v _ => ?_⟩
    have h0 : extDeriv (0 : Form N k) p = 0 := by
      change ContinuousAlternatingMap.alternatizeUncurryFin
        (fderiv ℝ (fun _ : Eucl N => (0 : Eucl N [⋀^Fin k]→L[ℝ] ℝ)) p) = 0
      rw [fderiv_const_apply, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
    simp [h0]
  add_mem' := by
    intro ω₁ ω₂ h₁ h₂
    refine ⟨h₁.1.add h₂.1, fun p hp v hv => ?_⟩
    have hd₁ : DifferentiableAt ℝ ω₁ p := h₁.1.differentiable (by simp) p
    have hd₂ : DifferentiableAt ℝ ω₂ p := h₂.1.differentiable (by simp) p
    change extDeriv (ω₁ + ω₂) p v = 0
    rw [extDeriv_add hd₁ hd₂]
    change extDeriv ω₁ p v + extDeriv ω₂ p v = 0
    rw [h₁.2 p hp v hv, h₂.2 p hp v hv, add_zero]
  smul_mem' := by
    intro c ω h
    refine ⟨h.1.const_smul c, fun p hp v hv => ?_⟩
    change extDeriv (c • ω) p v = 0
    rw [extDeriv_smul]
    change c • extDeriv ω p v = 0
    rw [h.2 p hp v hv, smul_zero]

/-- The `C^infty`-topology closure of coboundaries in the quotient complex
`Omega^*(M) / Omega^*(M, D)`, pulled back to smooth ambient `k`-forms. -/
noncomputable def ClosedCoboundaries {N : ℕ} (M : Set (Eucl N))
    (D : Eucl N → Submodule ℝ (Eucl N)) : (k : ℕ) → Submodule ℝ (Form N k)
  | 0 => Subcomplex M D 0
  | k + 1 =>
    { carrier := {α | ContDiff ℝ (⊤ : ℕ∞) α ∧
        ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
          ∃ η : Form N k, ContDiff ℝ (⊤ : ℕ∞) η ∧ ∃ ζ ∈ Subcomplex M D (k + 1),
            ∀ j ≤ m, ∀ p ∈ M, ‖iteratedFDeriv ℝ j (α - extDeriv η - ζ) p‖ < ε}
      zero_mem' := by
        refine ⟨contDiff_const, fun m ε hε => ?_⟩
        refine ⟨0, contDiff_const, 0, (Subcomplex M D (k + 1)).zero_mem, fun j _ p _ => ?_⟩
        have h0 : (0 : Form N (k + 1)) - extDeriv (0 : Form N k) - 0 = fun _ => 0 := by
          ext x v
          have hed0 : extDeriv (0 : Form N k) x = 0 := by
            change ContinuousAlternatingMap.alternatizeUncurryFin
              (fderiv ℝ (fun _ : Eucl N => (0 : Eucl N [⋀^Fin k]→L[ℝ] ℝ)) x) = 0
            rw [fderiv_const_apply, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
              map_zero]
          change (0 : ℝ) - extDeriv (0 : Form N k) x v - 0 = 0
          simp [hed0]
        rw [h0, iteratedFDeriv_fun_zero]
        simpa using hε
      add_mem' := by
        intro α₁ α₂ h₁ h₂
        refine ⟨h₁.1.add h₂.1, fun m ε hε => ?_⟩
        have hε2 : 0 < ε / 2 := half_pos hε
        rcases h₁.2 m (ε / 2) hε2 with ⟨η₁, hη₁, ζ₁, hζ₁, hb₁⟩
        rcases h₂.2 m (ε / 2) hε2 with ⟨η₂, hη₂, ζ₂, hζ₂, hb₂⟩
        refine ⟨η₁ + η₂, hη₁.add hη₂, ζ₁ + ζ₂, (Subcomplex M D (k + 1)).add_mem hζ₁ hζ₂,
          fun j hj p hp => ?_⟩
        have hcd_ed : ∀ (η : Form N k), ContDiff ℝ (⊤ : ℕ∞) η →
            ContDiff ℝ (⊤ : ℕ∞) (extDeriv η) := by
          intro η hη
          have h_eq : extDeriv η =
              (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl N) ℝ) ∘ fderiv ℝ η :=
            funext fun _ => (ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply _).symm
          rw [h_eq]
          exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl N) ℝ).contDiff.comp
            (hη.fderiv_right (m := (⊤ : ℕ∞)) (by
              rw [← WithTop.coe_one, ← WithTop.coe_add]
              exact WithTop.coe_le_coe.mpr le_top))
        have hcd₁ : ContDiff ℝ (⊤ : ℕ∞) (α₁ - extDeriv η₁ - ζ₁) :=
          (h₁.1.sub (hcd_ed η₁ hη₁)).sub hζ₁.1
        have hcd₂ : ContDiff ℝ (⊤ : ℕ∞) (α₂ - extDeriv η₂ - ζ₂) :=
          (h₂.1.sub (hcd_ed η₂ hη₂)).sub hζ₂.1
        have heq : (α₁ + α₂) - extDeriv (η₁ + η₂) - (ζ₁ + ζ₂) =
            (α₁ - extDeriv η₁ - ζ₁) + (α₂ - extDeriv η₂ - ζ₂) := by
          ext x v
          have hd₁ : DifferentiableAt ℝ η₁ x := hη₁.differentiable (by simp) x
          have hd₂ : DifferentiableAt ℝ η₂ x := hη₂.differentiable (by simp) x
          change (α₁ x v + α₂ x v) - extDeriv (η₁ + η₂) x v - (ζ₁ x v + ζ₂ x v) =
            (α₁ x v - extDeriv η₁ x v - ζ₁ x v) + (α₂ x v - extDeriv η₂ x v - ζ₂ x v)
          rw [extDeriv_add hd₁ hd₂]
          change (α₁ x v + α₂ x v) - (extDeriv η₁ x v + extDeriv η₂ x v) -
              (ζ₁ x v + ζ₂ x v) = _
          ring
        have hjle : ((j : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
          WithTop.coe_le_coe.mpr le_top
        rw [heq, iteratedFDeriv_add_apply (hcd₁.of_le hjle).contDiffAt
          (hcd₂.of_le hjle).contDiffAt]
        calc ‖iteratedFDeriv ℝ j (α₁ - extDeriv η₁ - ζ₁) p +
              iteratedFDeriv ℝ j (α₂ - extDeriv η₂ - ζ₂) p‖
            ≤ ‖iteratedFDeriv ℝ j (α₁ - extDeriv η₁ - ζ₁) p‖ +
              ‖iteratedFDeriv ℝ j (α₂ - extDeriv η₂ - ζ₂) p‖ := norm_add_le _ _
          _ < ε / 2 + ε / 2 := add_lt_add (hb₁ j hj p hp) (hb₂ j hj p hp)
          _ = ε := add_halves ε
      smul_mem' := by
        intro c α h
        refine ⟨h.1.const_smul c, fun m ε hε => ?_⟩
        by_cases hc : c = 0
        · subst hc
          refine ⟨0, contDiff_const, 0, (Subcomplex M D (k + 1)).zero_mem, fun j _ p _ => ?_⟩
          have h0 : ((0 : ℝ) • α) - extDeriv (0 : Form N k) - 0 = fun _ => 0 := by
            ext x v
            have hed0 : extDeriv (0 : Form N k) x = 0 := by
              change ContinuousAlternatingMap.alternatizeUncurryFin
                (fderiv ℝ (fun _ : Eucl N => (0 : Eucl N [⋀^Fin k]→L[ℝ] ℝ)) x) = 0
              rw [fderiv_const_apply, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
                map_zero]
            change (0 : ℝ) • α x v - extDeriv (0 : Form N k) x v - 0 = 0
            simp [hed0]
          rw [h0, iteratedFDeriv_fun_zero]
          simpa using hε
        · have hcpos : 0 < |c| := abs_pos.mpr hc
          rcases h.2 m (ε / |c|) (div_pos hε hcpos) with ⟨η, hη, ζ, hζ, hb⟩
          refine ⟨c • η, hη.const_smul c, c • ζ, (Subcomplex M D (k + 1)).smul_mem c hζ,
            fun j hj p hp => ?_⟩
          have hcd_ed : ContDiff ℝ (⊤ : ℕ∞) (extDeriv η) := by
            have h_eq : extDeriv η =
                (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl N) ℝ) ∘ fderiv ℝ η :=
              funext fun _ => (ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply _).symm
            rw [h_eq]
            exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl N) ℝ).contDiff.comp
              (hη.fderiv_right (m := (⊤ : ℕ∞)) (by
                rw [← WithTop.coe_one, ← WithTop.coe_add]
                exact WithTop.coe_le_coe.mpr le_top))
          have hcd : ContDiff ℝ (⊤ : ℕ∞) (α - extDeriv η - ζ) :=
            (h.1.sub hcd_ed).sub hζ.1
          have heq : (c • α) - extDeriv (c • η) - (c • ζ) =
              c • (α - extDeriv η - ζ) := by
            ext x v
            change c • α x v - extDeriv (c • η) x v - c • ζ x v =
              c • (α x v - extDeriv η x v - ζ x v)
            rw [extDeriv_smul]
            change c * α x v - c * extDeriv η x v - c * ζ x v =
              c * (α x v - extDeriv η x v - ζ x v)
            ring
          have hjle : ((j : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
            WithTop.coe_le_coe.mpr le_top
          rw [heq, iteratedFDeriv_const_smul_apply (hcd.of_le hjle).contDiffAt, norm_smul,
            Real.norm_eq_abs]
          calc |c| * ‖iteratedFDeriv ℝ j (α - extDeriv η - ζ) p‖
              < |c| * (ε / |c|) := mul_lt_mul_of_pos_left (hb j hj p hp) hcpos
            _ = ε := mul_div_cancel₀ ε (ne_of_gt hcpos) }

/-- The reduced cohomology `H^k(M, D)` of `M` along the distribution `D`, realized as the image
of cocycles in the quotient of `Form N k` by the `C^infty`-closure of coboundaries. -/
noncomputable abbrev ReducedCohomology {N : ℕ} (M : Set (Eucl N))
    (D : Eucl N → Submodule ℝ (Eucl N)) (k : ℕ) :
    Submodule ℝ (Form N k ⧸ ClosedCoboundaries M D k) :=
  Submodule.map (ClosedCoboundaries M D k).mkQ (Cocycles M D k)

/-- The cohomology class in `H^k(M, D)` represented by a cocycle `alpha`. -/
noncomputable def cohomologyClass {N : ℕ} {M : Set (Eucl N)}
    {D : Eucl N → Submodule ℝ (Eucl N)} {k : ℕ} (α : Cocycles M D k) :
    ReducedCohomology M D k :=
  ⟨(ClosedCoboundaries M D k).mkQ α.1, Submodule.mem_map_of_mem α.2⟩

/-- Pullback of a differential `k`-form on `R^N` by a map `f : R^N → R^N`. -/
noncomputable def pullbackForm {N k : ℕ} (f : Eucl N → Eucl N) (ω : Form N k) : Form N k :=
  fun p => (ω (f p)).compContinuousLinearMap (fderiv ℝ f p)

/-- `phi` is a smooth global flow on `M` generated by a smooth vector field `X` that preserves
the distribution `D` and is everywhere transverse to `D` (in particular, has no fixed points). -/
def IsTransversePreservingFlow {N : ℕ} (M : Set (Eucl N))
    (D : Eucl N → Submodule ℝ (Eucl N))
    (X : Eucl N → Eucl N) (φ : ℝ → Eucl N → Eucl N) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) X ∧
  ContDiff ℝ (⊤ : ℕ∞) (fun tx : ℝ × Eucl N => φ tx.1 tx.2) ∧
  (∀ p, φ 0 p = p) ∧
  (∀ s t p, φ (s + t) p = φ s (φ t p)) ∧
  (∀ t, ∀ p ∈ M, φ t p ∈ M) ∧
  (∀ t, ∀ p ∈ M, deriv (fun s => φ s p) t = X (φ t p)) ∧
  (∀ p ∈ M, X p ∈ tangentSet M p ∧ X p ∉ D p) ∧
  (∀ t, ∀ p ∈ M, ∀ v ∈ D p, fderiv ℝ (φ t) p v ∈ D (φ t p))

/-- The flow `phi` on `(M, D)` has only finitely many periodic orbits, and every iterate of
every periodic orbit is nondegenerate along `D` (1 is not an eigenvalue of the linearized
Poincare return map `D(phi_T)|_{D_p}`). -/
def HasFinitelyManyNondegeneratePeriodicOrbits {N : ℕ} (M : Set (Eucl N))
    (D : Eucl N → Submodule ℝ (Eucl N)) (φ : ℝ → Eucl N → Eucl N) : Prop :=
  (∃ S : Finset (Eucl N),
    (∀ q ∈ S, q ∈ M ∧ ∃ T : ℝ, 0 < T ∧ φ T q = q) ∧
    ∀ p ∈ M, (∃ T : ℝ, 0 < T ∧ φ T p = p) → ∃ q ∈ S, ∃ t : ℝ, φ t q = p) ∧
  (∀ p ∈ M, ∀ T : ℝ, 0 < T → φ T p = p →
    ∀ v ∈ D p, fderiv ℝ (φ T) p v = v → v = 0)

/-- The smeared-pullback compactness property required for the dynamical Lefschetz trace formula
in degree `k`: `H^k(M, D)` admits a Hausdorff topological vector space realization on which, for
every smooth test function `psi` compactly supported in `(0, infty)`, the smeared pullback
`int psi(t) phi_t^* dt` acts as a compact operator (agreeing with `(int psi) * id` on every
`phi`-invariant cocycle class). -/
def AdmitsCompactSmearedPullback {N : ℕ} (M : Set (Eucl N))
    (D : Eucl N → Submodule ℝ (Eucl N)) (φ : ℝ → Eucl N → Eucl N) (k : ℕ) : Prop :=
  ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : TopologicalSpace E)
    (_ : T2Space E) (_ : IsTopologicalAddGroup E) (_ : ContinuousSMul ℝ E)
    (ι : ReducedCohomology M D k →ₗ[ℝ] E),
    Function.Injective ι ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioi 0 →
      ∃ T : E →L[ℝ] E, IsCompactOperator T ∧
        ∀ α : Cocycles M D k,
          (∀ t : ℝ, ∀ p ∈ M, pullbackForm (φ t) α.1 p = α.1 p) →
          T (ι (cohomologyClass α)) = (∫ t : ℝ, ψ t) • ι (cohomologyClass α)

/-- Affirmative statement of MathOverflow 335820: for every closed smooth connected embedded
submanifold `M` with a smooth codimension-one distribution `D` and a smooth transverse
`D`-preserving flow `phi` having finitely many periodic orbits (all iterates nondegenerate),
the dynamical Lefschetz trace-class / compact smeared-pullback property holds in every degree
(or else infinite-dimensional cohomology occurs in both an even and an odd degree, permitting
supertrace cancellation). -/
theorem main :
    ∀ (d c : ℕ) (M : Set (Eucl (d + 1 + c)))
      (D : Eucl (d + 1 + c) → Submodule ℝ (Eucl (d + 1 + c)))
      (X : Eucl (d + 1 + c) → Eucl (d + 1 + c))
      (φ : ℝ → Eucl (d + 1 + c) → Eucl (d + 1 + c)),
      IsClosedSmoothSubmanifold (m := d + 1) (c := c) M →
      IsSmoothDistribution M D d →
      IsTransversePreservingFlow M D X φ →
      HasFinitelyManyNondegeneratePeriodicOrbits M D φ →
      (∀ k : ℕ, AdmitsCompactSmearedPullback M D φ k) ∨
      ((∃ k : ℕ, Even k ∧ ¬ Module.Finite ℝ (ReducedCohomology M D k)) ∧
       (∃ k : ℕ, Odd k ∧ ¬ Module.Finite ℝ (ReducedCohomology M D k))) := by
  sorry

end OMA.S_mo_335820
