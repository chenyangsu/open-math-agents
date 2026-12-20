import Mathlib

/-!
# Relative amenability of von Neumann algebras via first Hochschild cohomology

Source: https://mathoverflow.net/questions/284467
Credit: @chenyangsu

Let `M` be a finite von Neumann algebra acting in standard form on a nontrivial complex Hilbert
space `H` (with antiunitary involutive modular conjugation `J` satisfying `J M J = M'`), and let
`N ≤ M` be a von Neumann subalgebra. Following Monod and Popa (On co-Amenability for groups and
von Neumann algebras, arXiv:math/0301348), the basic construction is realized on `H` as
`⟨M, N⟩ = (J N J)'`, and `M` is amenable relative to `N` if there exists a norm-one bounded
linear projection of `⟨M, N⟩` onto `M`.

We characterize relative amenability in terms of the vanishing of a canonical class in the first
Hochschild cohomology group `H¹(ℂ[Γ(M')], X(M, ⟨M, N⟩))`, where `Γ(M')` is the monoid of
sequences of contractions in the commutant `M'`, acting slotwise on uniformly bounded families
of multilinear forms on `V = B(⟨M, N⟩, B(H))^*`, and `X(M, ⟨M, N⟩)` is the sub-bimodule of
families vanishing on tuples of test functionals supported on `M`.
-/

namespace OMA.S_mo_284467

open scoped InnerProductSpace

universe u

section BasicConstruction

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A concrete von Neumann algebra is finite if every isometry in it is unitary
(equivalently, the identity projection `1` is a finite projection). -/
def IsFinite (M : VonNeumannAlgebra H) : Prop :=
  ∀ v : H →L[ℂ] H, v ∈ M → star v * v = 1 → v * star v = 1

/-- Conjugation of a bounded linear operator `T ∈ B(H)` by an antiunitary operator
`J : H ≃ₗᵢ⋆[ℂ] H`, sending `ξ` to `J (T (J ξ))`. -/
noncomputable def conjugateOp (J : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun ξ => J (T (J ξ))
      map_add' := fun ξ η => by simp [map_add]
      map_smul' := fun c ξ => by simp [map_smulₛₗ] }
    ‖T‖
    (fun ξ => by
      change ‖J (T (J ξ))‖ ≤ ‖T‖ * ‖ξ‖
      rw [J.norm_map]
      calc ‖T (J ξ)‖ ≤ ‖T‖ * ‖J ξ‖ := T.le_opNorm (J ξ)
        _ = ‖T‖ * ‖ξ‖ := by rw [J.norm_map])

/-- The conjugated concrete von Neumann algebra `J N J = { J T J | T ∈ N }` for an
antiunitary involution `J : H ≃ₗᵢ⋆[ℂ] H` with `J ∘ J = id`. -/
noncomputable def conjugateAlgebra (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : ∀ ξ : H, J (J ξ) = ξ)
    (N : VonNeumannAlgebra H) : VonNeumannAlgebra H where
  carrier := { T : H →L[ℂ] H | conjugateOp J T ∈ N }
  mul_mem' := by
    intro S T hS hT
    have hmul : conjugateOp J (S * T) = conjugateOp J S * conjugateOp J T := by
      ext ξ
      change J (S (T (J ξ))) = J (S (J (J (T (J ξ)))))
      rw [hJ]
    show conjugateOp J (S * T) ∈ N
    rw [hmul]
    exact mul_mem hS hT
  one_mem' := by
    have hone : conjugateOp J (1 : H →L[ℂ] H) = 1 := by
      ext ξ
      change J (J ξ) = ξ
      exact hJ ξ
    show conjugateOp J (1 : H →L[ℂ] H) ∈ N
    rw [hone]
    exact one_mem N
  add_mem' := by
    intro S T hS hT
    have hadd : conjugateOp J (S + T) = conjugateOp J S + conjugateOp J T := by
      ext ξ
      change J (S (J ξ) + T (J ξ)) = J (S (J ξ)) + J (T (J ξ))
      exact map_add J _ _
    show conjugateOp J (S + T) ∈ N
    rw [hadd]
    exact add_mem hS hT
  zero_mem' := by
    have hzero : conjugateOp J (0 : H →L[ℂ] H) = 0 := by
      ext ξ
      change J 0 = 0
      exact map_zero J
    show conjugateOp J (0 : H →L[ℂ] H) ∈ N
    rw [hzero]
    exact zero_mem N
  algebraMap_mem' := by
    intro c
    have halg : conjugateOp J (algebraMap ℂ (H →L[ℂ] H) c) =
        algebraMap ℂ (H →L[ℂ] H) (star c) := by
      ext ξ
      change J (c • J ξ) = star c • ξ
      rw [map_smulₛₗ, hJ]
      rfl
    show conjugateOp J (algebraMap ℂ (H →L[ℂ] H) c) ∈ N
    rw [halg]
    exact N.toStarSubalgebra.algebraMap_mem (star c)
  star_mem' := by
    intro T hT
    have hJ_inner : ∀ x y : H, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ := by
      intro x y
      have h1 : ‖J x + J y‖ = ‖x + y‖ := by rw [← map_add, J.norm_map]
      have h2 : ‖J x - J y‖ = ‖x - y‖ := by rw [← map_sub, J.norm_map]
      have h3 : ‖J x - Complex.I • J y‖ = ‖x + Complex.I • y‖ := by
        have hI : -(Complex.I • J y) = J (Complex.I • y) := by
          rw [map_smulₛₗ]
          simp
        rw [sub_eq_add_neg, hI, ← map_add, J.norm_map]
      have h4 : ‖J x + Complex.I • J y‖ = ‖x - Complex.I • y‖ := by
        have hI : Complex.I • J y = J (-(Complex.I • y)) := by
          rw [map_neg, map_smulₛₗ]
          simp
        rw [hI, ← map_add, J.norm_map, ← sub_eq_add_neg]
      rw [inner_eq_sum_norm_sq_div_four (J x) (J y), ← inner_conj_symm y x,
        inner_eq_sum_norm_sq_div_four x y]
      change (((‖J x + J y‖ : ℂ) ^ 2 - (‖J x - J y‖ : ℂ) ^ 2 +
        ((‖J x - Complex.I • J y‖ : ℂ) ^ 2 - (‖J x + Complex.I • J y‖ : ℂ) ^ 2) * Complex.I) / 4) =
        (starRingEnd ℂ) (((‖x + y‖ : ℂ) ^ 2 - (‖x - y‖ : ℂ) ^ 2 +
          ((‖x - Complex.I • y‖ : ℂ) ^ 2 - (‖x + Complex.I • y‖ : ℂ) ^ 2) * Complex.I) / 4)
      rw [h1, h2, h3, h4]
      simp [map_div₀, map_add, map_sub, map_mul, map_pow, map_ofNat, Complex.conj_ofReal]
      ring
    have hstar : conjugateOp J (star T) = star (conjugateOp J T) := by
      apply ContinuousLinearMap.ext
      intro x
      apply ext_inner_right ℂ
      intro y
      rw [ContinuousLinearMap.star_eq_adjoint (conjugateOp J T),
        ContinuousLinearMap.adjoint_inner_left]
      change ⟪J ((star T) (J x)), y⟫_ℂ = ⟪x, J (T (J y))⟫_ℂ
      calc ⟪J ((star T) (J x)), y⟫_ℂ
          = ⟪J ((star T) (J x)), J (J y)⟫_ℂ := by rw [hJ]
        _ = ⟪J y, (star T) (J x)⟫_ℂ := hJ_inner _ _
        _ = ⟪T (J y), J x⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint T, ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪J (J x), J (T (J y))⟫_ℂ := (hJ_inner _ _).symm
        _ = ⟪x, J (T (J y))⟫_ℂ := by rw [hJ]
    show conjugateOp J (star T) ∈ N
    rw [hstar]
    exact star_mem hT
  centralizer_centralizer' := by
    have hinv : ∀ T : H →L[ℂ] H, conjugateOp J (conjugateOp J T) = T := fun T => by
      ext ξ
      change J (J (T (J (J ξ)))) = T ξ
      rw [hJ, hJ]
    have hmul : ∀ S T : H →L[ℂ] H, conjugateOp J (S * T) = conjugateOp J S * conjugateOp J T :=
      fun S T => by
        ext ξ
        change J (S (T (J ξ))) = J (S (J (J (T (J ξ)))))
        rw [hJ]
    have hcent : ∀ S : Set (H →L[ℂ] H),
        Set.centralizer { T : H →L[ℂ] H | conjugateOp J T ∈ S } =
          { T : H →L[ℂ] H | conjugateOp J T ∈ Set.centralizer S } := by
      intro S
      ext T
      simp only [Set.mem_centralizer_iff, Set.mem_ofPred_eq]
      constructor
      · intro h y hy
        have hx : conjugateOp J (conjugateOp J y) ∈ S := by rwa [hinv]
        have hcomm := congr_arg (conjugateOp J) (h (conjugateOp J y) hx)
        simpa only [hmul, hinv] using hcomm
      · intro h x hx
        have hcomm := congr_arg (conjugateOp J) (h (conjugateOp J x) hx)
        simpa only [hmul, hinv] using hcomm
    change Set.centralizer (Set.centralizer { T : H →L[ℂ] H | conjugateOp J T ∈ (N : Set (H →L[ℂ] H)) }) =
      { T : H →L[ℂ] H | conjugateOp J T ∈ (N : Set (H →L[ℂ] H)) }
    rw [hcent (N : Set (H →L[ℂ] H)), hcent (Set.centralizer (N : Set (H →L[ℂ] H))),
      N.centralizer_centralizer]

/-- The basic construction `⟨M, N⟩ = (J N J)'` in its commutant realization on `H`
(Monod-Popa, On co-Amenability for groups and von Neumann algebras). -/
noncomputable def basicConstruction (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : ∀ ξ : H, J (J ξ) = ξ)
    (N : VonNeumannAlgebra H) : VonNeumannAlgebra H :=
  (conjugateAlgebra J hJ N).commutant

/-- Relative amenability of `M` relative to `N` (Monod-Popa): existence of a norm-one
bounded linear projection from the basic construction `⟨M, N⟩ = (J N J)'` onto `M`. -/
def IsRelativelyAmenable (M N : VonNeumannAlgebra H)
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : ∀ ξ : H, J (J ξ) = ξ) : Prop :=
  ∃ E : (basicConstruction J hJ N).toStarSubalgebra →L[ℂ] M.toStarSubalgebra,
    ‖E‖ = 1 ∧
    ∀ x : (basicConstruction J hJ N).toStarSubalgebra,
      (x : H →L[ℂ] H) ∈ M → (E x : H →L[ℂ] H) = x

end BasicConstruction

section HochschildCohomology

variable (R : Type*) [Ring R] [Algebra ℂ R]
variable (X : Type*) [AddCommGroup X] [Module ℂ X]
  [Module R X] [Module Rᵐᵒᵖ X] [SMulCommClass R Rᵐᵒᵖ X]
  [IsScalarTower ℂ R X] [IsScalarTower ℂ Rᵐᵒᵖ X]
  [SMulCommClass ℂ R X] [SMulCommClass ℂ Rᵐᵒᵖ X]

/-- The `ℂ`-submodule `Z¹(R, X)` of Hochschild 1-cocycles (derivations `d : R →ₗ[ℂ] X`
satisfying `d (a * b) = a • d b + MulOpposite.op b • d a`). -/
def hochschildOneCocycles : Submodule ℂ (R →ₗ[ℂ] X) where
  carrier := { d : R →ₗ[ℂ] X | ∀ a b : R, d (a * b) = a • d b + MulOpposite.op b • d a }
  add_mem' := by
    intro d₁ d₂ h₁ h₂ a b
    simp only [LinearMap.add_apply, h₁ a b, h₂ a b, smul_add]
    abel
  zero_mem' := fun a b => by simp
  smul_mem' := by
    intro c d hd a b
    simp only [LinearMap.smul_apply, hd a b, smul_add,
      smul_comm c a, smul_comm c (MulOpposite.op b)]

/-- The inner derivation `a ↦ a • x - MulOpposite.op a • x` associated to `x ∈ X`,
viewed in `Z¹(R, X)`. -/
def innerDerivation (x : X) : hochschildOneCocycles R X :=
  ⟨{ toFun := fun a => a • x - MulOpposite.op a • x
     map_add' := fun a b => by
       simp only [add_smul, MulOpposite.op_add]
       abel
     map_smul' := fun c a => by
       simp only [smul_assoc, MulOpposite.op_smul, RingHom.id_apply, smul_sub] },
   fun a b => by
     simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_smul, MulOpposite.op_mul,
       smul_sub, smul_comm a (MulOpposite.op b) x]
     abel⟩

/-- The `ℂ`-submodule `B¹(R, X) ⊆ Z¹(R, X)` of Hochschild 1-coboundaries (inner derivations). -/
def hochschildOneCoboundaries : Submodule ℂ (hochschildOneCocycles R X) where
  carrier := Set.range (innerDerivation R X)
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨x + y, ?_⟩
    ext a
    simp only [innerDerivation, Submodule.coe_add, LinearMap.add_apply, LinearMap.coe_mk,
      AddHom.coe_mk, smul_add]
    abel
  zero_mem' := ⟨0, by ext a; simp [innerDerivation]⟩
  smul_mem' := by
    rintro c _ ⟨x, rfl⟩
    refine ⟨c • x, ?_⟩
    ext a
    simp only [innerDerivation, Submodule.coe_smul_of_tower, LinearMap.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk, smul_comm a c, smul_comm (MulOpposite.op a) c, smul_sub]

/-- The first Hochschild cohomology group `H¹(R, X) = Z¹(R, X) ⧸ B¹(R, X)`. -/
abbrev FirstHochschildCohomology :=
  hochschildOneCocycles R X ⧸ hochschildOneCoboundaries R X

end HochschildCohomology

section RelativeBimodule

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The multiplicative submonoid of contractions in the commutant `M'`. -/
def CommutantContraction (M : VonNeumannAlgebra H) : Submonoid (H →L[ℂ] H) where
  carrier := { u : H →L[ℂ] H | u ∈ M.commutant ∧ ‖u‖ ≤ 1 }
  mul_mem' := fun hu hv => ⟨mul_mem hu.1 hv.1,
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_one₀ hu.2 (norm_nonneg _) hv.2)⟩
  one_mem' := ⟨one_mem M.commutant, ContinuousLinearMap.norm_id_le⟩

/-- The monoid of sequences of contractions in `M'` under pointwise multiplication. -/
abbrev ContractionSeq (M : VonNeumannAlgebra H) :=
  ℕ → CommutantContraction M

/-- The complex monoid algebra `ℂ[Γ(M')]` of sequences of contractions in `M'`. -/
abbrev ContractionSeqAlgebra (M : VonNeumannAlgebra H) :=
  MonoidAlgebra ℂ (ContractionSeq M)

/-- The Banach space `B(A, B(H))` of bounded `ℂ`-linear maps from `A` to `B(H)`. -/
abbrev MapSpace (A : VonNeumannAlgebra H) :=
  A.toStarSubalgebra →L[ℂ] (H →L[ℂ] H)

/-- The continuous dual space `V = B(A, B(H))^*` of test functionals on `B(A, B(H))`. -/
abbrev TestSpace (A : VonNeumannAlgebra H) :=
  StrongDual ℂ (MapSpace A)

/-- The canonical inclusion `A ↪ B(H)` as an element of `B(A, B(H))`. -/
noncomputable def inclusionMap (A : VonNeumannAlgebra H) : MapSpace A :=
  LinearMap.mkContinuous
    { toFun := fun a => (a : H →L[ℂ] H)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun a => by
      change ‖(a : H →L[ℂ] H)‖ ≤ 1 * ‖a‖
      rw [one_mul]
      exact le_rfl)

/-- A test functional `v ∈ B(A, B(H))^*` is supported on `M` if it vanishes on every
bounded linear map `T : A → B(H)` that vanishes on `A ∩ M`. -/
def SupportedOnM (M A : VonNeumannAlgebra H) (v : TestSpace A) : Prop :=
  ∀ T : MapSpace A, (∀ a : A.toStarSubalgebra, (a : H →L[ℂ] H) ∈ M → T a = 0) → v T = 0

/-- Left output multiplication `T ↦ (a ↦ u * T a)` on `B(A, B(H))`. -/
noncomputable def leftMulMap (A : VonNeumannAlgebra H) (u : H →L[ℂ] H) :
    MapSpace A →L[ℂ] MapSpace A :=
  LinearMap.mkContinuous
    { toFun := fun T =>
        LinearMap.mkContinuous
          { toFun := fun a => u * T a
            map_add' := fun a b => by simp [map_add, mul_add]
            map_smul' := fun c a => by simp [map_smul] }
          (‖u‖ * ‖T‖)
          (fun a => by
            change ‖u * T a‖ ≤ ‖u‖ * ‖T‖ * ‖a‖
            calc ‖u * T a‖ ≤ ‖u‖ * ‖T a‖ := ContinuousLinearMap.opNorm_comp_le u (T a)
              _ ≤ ‖u‖ * (‖T‖ * ‖a‖) := mul_le_mul_of_nonneg_left (T.le_opNorm a) (norm_nonneg u)
              _ = ‖u‖ * ‖T‖ * ‖a‖ := by ring)
      map_add' := fun S T => by
        ext a ξ
        change (u * (S a + T a)) ξ = (u * S a) ξ + (u * T a) ξ
        simp [mul_add]
      map_smul' := fun c T => by
        ext a ξ
        change (u * (c • T a)) ξ = c • (u * T a) ξ
        simp }
    ‖u‖
    (fun T => by
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg T))
      intro a
      change ‖u * T a‖ ≤ ‖u‖ * ‖T‖ * ‖a‖
      calc ‖u * T a‖ ≤ ‖u‖ * ‖T a‖ := ContinuousLinearMap.opNorm_comp_le u (T a)
        _ ≤ ‖u‖ * (‖T‖ * ‖a‖) := mul_le_mul_of_nonneg_left (T.le_opNorm a) (norm_nonneg u)
        _ = ‖u‖ * ‖T‖ * ‖a‖ := by ring)

/-- Right output multiplication `T ↦ (a ↦ T a * u)` on `B(A, B(H))`. -/
noncomputable def rightMulMap (A : VonNeumannAlgebra H) (u : H →L[ℂ] H) :
    MapSpace A →L[ℂ] MapSpace A :=
  LinearMap.mkContinuous
    { toFun := fun T =>
        LinearMap.mkContinuous
          { toFun := fun a => T a * u
            map_add' := fun a b => by simp [map_add, add_mul]
            map_smul' := fun c a => by simp [map_smul] }
          (‖u‖ * ‖T‖)
          (fun a => by
            change ‖T a * u‖ ≤ ‖u‖ * ‖T‖ * ‖a‖
            calc ‖T a * u‖ ≤ ‖T a‖ * ‖u‖ := ContinuousLinearMap.opNorm_comp_le (T a) u
              _ ≤ (‖T‖ * ‖a‖) * ‖u‖ := mul_le_mul_of_nonneg_right (T.le_opNorm a) (norm_nonneg u)
              _ = ‖u‖ * ‖T‖ * ‖a‖ := by ring)
      map_add' := fun S T => by
        ext a ξ
        change ((S a + T a) * u) ξ = (S a * u) ξ + (T a * u) ξ
        simp [add_mul]
      map_smul' := fun c T => by
        ext a ξ
        change ((c • T a) * u) ξ = c • (T a * u) ξ
        simp }
    ‖u‖
    (fun T => by
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg T))
      intro a
      change ‖T a * u‖ ≤ ‖u‖ * ‖T‖ * ‖a‖
      calc ‖T a * u‖ ≤ ‖T a‖ * ‖u‖ := ContinuousLinearMap.opNorm_comp_le (T a) u
        _ ≤ (‖T‖ * ‖a‖) * ‖u‖ := mul_le_mul_of_nonneg_right (T.le_opNorm a) (norm_nonneg u)
        _ = ‖u‖ * ‖T‖ * ‖a‖ := by ring)

/-- Dual action on `V = B(A, B(H))^*` induced by left output multiplication by `u`. -/
noncomputable def dualLeftMul (A : VonNeumannAlgebra H) (u : H →L[ℂ] H) :
    TestSpace A →ₗ[ℂ] TestSpace A where
  toFun v := v.comp (leftMulMap A u)
  map_add' _ _ := by ext T; rfl
  map_smul' _ _ := by ext T; rfl

/-- Dual action on `V = B(A, B(H))^*` induced by right output multiplication by `u`. -/
noncomputable def dualRightMul (A : VonNeumannAlgebra H) (u : H →L[ℂ] H) :
    TestSpace A →ₗ[ℂ] TestSpace A where
  toFun v := v.comp (rightMulMap A u)
  map_add' _ _ := by ext T; rfl
  map_smul' _ _ := by ext T; rfl

/-- Uniformly bounded families of `ℂ`-multilinear forms on `V = B(A, B(H))^*`. -/
structure BoundedMultilinearFamily (A : VonNeumannAlgebra H) where
  form : ∀ n : ℕ, MultilinearMap ℂ (fun _ : Fin n => TestSpace A) ℂ
  uniformly_bounded : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (v : Fin n → TestSpace A), ‖form n v‖ ≤ C * ∏ i : Fin n, ‖v i‖

noncomputable instance instAddCommGroupBoundedMultilinearFamily {A : VonNeumannAlgebra H} :
    AddCommGroup (BoundedMultilinearFamily A) :=
  letI iZero : Zero (BoundedMultilinearFamily A) :=
    ⟨⟨0, ⟨0, le_rfl, fun _ _ => by simp⟩⟩⟩
  letI iAdd : Add (BoundedMultilinearFamily A) :=
    ⟨fun φ ψ => ⟨φ.form + ψ.form, by
      obtain ⟨C₁, hC₁, h₁⟩ := φ.uniformly_bounded
      obtain ⟨C₂, hC₂, h₂⟩ := ψ.uniformly_bounded
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun n v => ?_⟩
      change ‖φ.form n v + ψ.form n v‖ ≤ (C₁ + C₂) * ∏ i : Fin n, ‖v i‖
      calc ‖φ.form n v + ψ.form n v‖
          ≤ ‖φ.form n v‖ + ‖ψ.form n v‖ := norm_add_le _ _
        _ ≤ C₁ * ∏ i : Fin n, ‖v i‖ + C₂ * ∏ i : Fin n, ‖v i‖ := add_le_add (h₁ n v) (h₂ n v)
        _ = (C₁ + C₂) * ∏ i : Fin n, ‖v i‖ := by ring⟩⟩
  letI iNeg : Neg (BoundedMultilinearFamily A) :=
    ⟨fun φ => ⟨-φ.form, by
      obtain ⟨C, hC, h⟩ := φ.uniformly_bounded
      refine ⟨C, hC, fun n v => ?_⟩
      change ‖-(φ.form n v)‖ ≤ C * ∏ i : Fin n, ‖v i‖
      rw [norm_neg]
      exact h n v⟩⟩
  letI iSub : Sub (BoundedMultilinearFamily A) :=
    ⟨fun φ ψ => ⟨φ.form - ψ.form, by
      obtain ⟨C₁, hC₁, h₁⟩ := φ.uniformly_bounded
      obtain ⟨C₂, hC₂, h₂⟩ := ψ.uniformly_bounded
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun n v => ?_⟩
      change ‖φ.form n v - ψ.form n v‖ ≤ (C₁ + C₂) * ∏ i : Fin n, ‖v i‖
      calc ‖φ.form n v - ψ.form n v‖
          ≤ ‖φ.form n v‖ + ‖ψ.form n v‖ := norm_sub_le _ _
        _ ≤ C₁ * ∏ i : Fin n, ‖v i‖ + C₂ * ∏ i : Fin n, ‖v i‖ := add_le_add (h₁ n v) (h₂ n v)
        _ = (C₁ + C₂) * ∏ i : Fin n, ‖v i‖ := by ring⟩⟩
  { zero := iZero.zero
    add := iAdd.add
    neg := iNeg.neg
    sub := iSub.sub
    nsmul := nsmulRec
    zsmul := zsmulRec
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    add_assoc := fun a b c =>
      (fun {x y : BoundedMultilinearFamily A} (h : x.form = y.form) =>
        (by cases x; cases y; cases h; rfl : x = y))
        (add_assoc a.form b.form c.form)
    zero_add := fun a =>
      (fun {x y : BoundedMultilinearFamily A} (h : x.form = y.form) =>
        (by cases x; cases y; cases h; rfl : x = y))
        (zero_add a.form)
    add_zero := fun a =>
      (fun {x y : BoundedMultilinearFamily A} (h : x.form = y.form) =>
        (by cases x; cases y; cases h; rfl : x = y))
        (add_zero a.form)
    sub_eq_add_neg := fun a b =>
      (fun {x y : BoundedMultilinearFamily A} (h : x.form = y.form) =>
        (by cases x; cases y; cases h; rfl : x = y))
        (sub_eq_add_neg a.form b.form)
    neg_add_cancel := fun a =>
      (fun {x y : BoundedMultilinearFamily A} (h : x.form = y.form) =>
        (by cases x; cases y; cases h; rfl : x = y))
        (neg_add_cancel a.form)
    add_comm := fun a b =>
      (fun {x y : BoundedMultilinearFamily A} (h : x.form = y.form) =>
        (by cases x; cases y; cases h; rfl : x = y))
        (add_comm a.form b.form) }

noncomputable instance instModuleComplexBoundedMultilinearFamily {A : VonNeumannAlgebra H} :
    Module ℂ (BoundedMultilinearFamily A) where
  smul c φ := ⟨c • φ.form, by
    obtain ⟨C, hC, h⟩ := φ.uniformly_bounded
    refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun n v => ?_⟩
    change ‖c • φ.form n v‖ ≤ ‖c‖ * C * ∏ i : Fin n, ‖v i‖
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h n v) (norm_nonneg c)⟩
  one_smul a :=
    (fun {x y : BoundedMultilinearFamily A} (h : x.form = y.form) =>
      (by cases x; cases y; cases h; rfl : x = y))
      (one_smul ℂ a.form)
  mul_smul c d a :=
    (fun {x y : BoundedMultilinearFamily A} (h : x.form = y.form) =>
      (by cases x; cases y; cases h; rfl : x = y))
      (mul_smul c d a.form)
  smul_zero c :=
    (fun {x y : BoundedMultilinearFamily A} (h : x.form = y.form) =>
      (by cases x; cases y; cases h; rfl : x = y))
      (smul_zero c)
  smul_add c a b :=
    (fun {x y : BoundedMultilinearFamily A} (h : x.form = y.form) =>
      (by cases x; cases y; cases h; rfl : x = y))
      (smul_add c a.form b.form)
  add_smul c d a :=
    (fun {x y : BoundedMultilinearFamily A} (h : x.form = y.form) =>
      (by cases x; cases y; cases h; rfl : x = y))
      (add_smul c d a.form)
  zero_smul a :=
    (fun {x y : BoundedMultilinearFamily A} (h : x.form = y.form) =>
      (by cases x; cases y; cases h; rfl : x = y))
      (zero_smul ℂ a.form)

/-- Slotwise left action of a contraction sequence `u : ContractionSeq M` on
`BoundedMultilinearFamily A`. -/
noncomputable def leftSeqAct {M A : VonNeumannAlgebra H} (u : ContractionSeq M)
    (φ : BoundedMultilinearFamily A) : BoundedMultilinearFamily A where
  form n := (φ.form n).compLinearMap (fun i : Fin n => dualLeftMul A (u i.1).1)
  uniformly_bounded := by
    obtain ⟨C, hC, h⟩ := φ.uniformly_bounded
    refine ⟨C, hC, fun n v => ?_⟩
    change ‖φ.form n (fun i : Fin n => dualLeftMul A (u i.1).1 (v i))‖ ≤
      C * ∏ i : Fin n, ‖v i‖
    refine (h n _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    refine Finset.prod_le_prod (fun i _ => ContinuousLinearMap.opNorm_nonneg _) (fun i _ => ?_)
    change ‖(v i).comp (leftMulMap A (u i.1).1)‖ ≤ ‖v i‖
    have hL : ‖leftMulMap A (u i.1).1‖ ≤ ‖(u i.1).1‖ :=
      LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
    calc ‖(v i).comp (leftMulMap A (u i.1).1)‖
        ≤ ‖v i‖ * ‖leftMulMap A (u i.1).1‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖v i‖ * ‖(u i.1).1‖ :=
          mul_le_mul_of_nonneg_left hL (ContinuousLinearMap.opNorm_nonneg _)
      _ ≤ ‖v i‖ * 1 :=
          mul_le_mul_of_nonneg_left (u i.1).2.2 (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖v i‖ := mul_one _

/-- Slotwise right action of a contraction sequence `u : ContractionSeq M` on
`BoundedMultilinearFamily A`. -/
noncomputable def rightSeqAct {M A : VonNeumannAlgebra H} (u : ContractionSeq M)
    (φ : BoundedMultilinearFamily A) : BoundedMultilinearFamily A where
  form n := (φ.form n).compLinearMap (fun i : Fin n => dualRightMul A (u i.1).1)
  uniformly_bounded := by
    obtain ⟨C, hC, h⟩ := φ.uniformly_bounded
    refine ⟨C, hC, fun n v => ?_⟩
    change ‖φ.form n (fun i : Fin n => dualRightMul A (u i.1).1 (v i))‖ ≤
      C * ∏ i : Fin n, ‖v i‖
    refine (h n _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    refine Finset.prod_le_prod (fun i _ => ContinuousLinearMap.opNorm_nonneg _) (fun i _ => ?_)
    change ‖(v i).comp (rightMulMap A (u i.1).1)‖ ≤ ‖v i‖
    have hR : ‖rightMulMap A (u i.1).1‖ ≤ ‖(u i.1).1‖ :=
      LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
    calc ‖(v i).comp (rightMulMap A (u i.1).1)‖
        ≤ ‖v i‖ * ‖rightMulMap A (u i.1).1‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖v i‖ * ‖(u i.1).1‖ :=
          mul_le_mul_of_nonneg_left hR (ContinuousLinearMap.opNorm_nonneg _)
      _ ≤ ‖v i‖ * 1 :=
          mul_le_mul_of_nonneg_left (u i.1).2.2 (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖v i‖ := mul_one _

/-- The monoid homomorphism `Γ(M') →* End_ℂ(BoundedMultilinearFamily A)` for the left action. -/
noncomputable def leftSeqHom (M A : VonNeumannAlgebra H) :
    ContractionSeq M →* Module.End ℂ (BoundedMultilinearFamily A) where
  toFun u :=
    { toFun := leftSeqAct u
      map_add' := fun _ _ => by
        have ext : ∀ {x y : BoundedMultilinearFamily A}, x.form = y.form → x = y :=
          fun {x y} h => by cases x; cases y; cases h; rfl
        exact ext (funext fun _ => MultilinearMap.ext fun _ => rfl)
      map_smul' := fun _ _ => by
        have ext : ∀ {x y : BoundedMultilinearFamily A}, x.form = y.form → x = y :=
          fun {x y} h => by cases x; cases y; cases h; rfl
        exact ext (funext fun _ => MultilinearMap.ext fun _ => rfl) }
  map_one' := by
    ext φ
    have extF : ∀ {x y : BoundedMultilinearFamily A}, x.form = y.form → x = y :=
      fun {x y} h => by cases x; cases y; cases h; rfl
    apply extF
    funext n
    ext v
    change φ.form n (fun i : Fin n => dualLeftMul A (1 : H →L[ℂ] H) (v i)) = φ.form n v
    have hv : (fun i : Fin n => dualLeftMul A (1 : H →L[ℂ] H) (v i)) = v := by
      funext i
      ext T
      change v i (leftMulMap A 1 T) = v i T
      have hT : leftMulMap A (1 : H →L[ℂ] H) T = T := by
        ext a ξ
        change ((1 : H →L[ℂ] H) * T a) ξ = T a ξ
        simp
      rw [hT]
    rw [hv]
  map_mul' := fun u w => by
    ext φ
    have extF : ∀ {x y : BoundedMultilinearFamily A}, x.form = y.form → x = y :=
      fun {x y} h => by cases x; cases y; cases h; rfl
    apply extF
    funext n
    ext v
    change φ.form n (fun i : Fin n => dualLeftMul A ((u i.1).1 * (w i.1).1) (v i)) =
      φ.form n (fun i : Fin n => dualLeftMul A (w i.1).1 (dualLeftMul A (u i.1).1 (v i)))
    have hv : (fun i : Fin n => dualLeftMul A ((u i.1).1 * (w i.1).1) (v i)) =
        (fun i : Fin n => dualLeftMul A (w i.1).1 (dualLeftMul A (u i.1).1 (v i))) := by
      funext i
      ext T
      change v i (leftMulMap A ((u i.1).1 * (w i.1).1) T) =
        v i (leftMulMap A (u i.1).1 (leftMulMap A (w i.1).1 T))
      have hT : leftMulMap A ((u i.1).1 * (w i.1).1) T =
          leftMulMap A (u i.1).1 (leftMulMap A (w i.1).1 T) := by
        ext a ξ
        change (((u i.1).1 * (w i.1).1) * T a) ξ = ((u i.1).1 * ((w i.1).1 * T a)) ξ
        rw [mul_assoc]
      rw [hT]
    rw [hv]

/-- The monoid homomorphism `Γ(M') →* (End_ℂ(BoundedMultilinearFamily A))ᵐᵒᵖ` for the right action. -/
noncomputable def rightSeqHom (M A : VonNeumannAlgebra H) :
    ContractionSeq M →* (Module.End ℂ (BoundedMultilinearFamily A))ᵐᵒᵖ where
  toFun u := MulOpposite.op
    { toFun := rightSeqAct u
      map_add' := fun _ _ => by
        have ext : ∀ {x y : BoundedMultilinearFamily A}, x.form = y.form → x = y :=
          fun {x y} h => by cases x; cases y; cases h; rfl
        exact ext (funext fun _ => MultilinearMap.ext fun _ => rfl)
      map_smul' := fun _ _ => by
        have ext : ∀ {x y : BoundedMultilinearFamily A}, x.form = y.form → x = y :=
          fun {x y} h => by cases x; cases y; cases h; rfl
        exact ext (funext fun _ => MultilinearMap.ext fun _ => rfl) }
  map_one' := by
    apply MulOpposite.unop_injective
    ext φ
    have extF : ∀ {x y : BoundedMultilinearFamily A}, x.form = y.form → x = y :=
      fun {x y} h => by cases x; cases y; cases h; rfl
    apply extF
    funext n
    ext v
    change φ.form n (fun i : Fin n => dualRightMul A (1 : H →L[ℂ] H) (v i)) = φ.form n v
    have hv : (fun i : Fin n => dualRightMul A (1 : H →L[ℂ] H) (v i)) = v := by
      funext i
      ext T
      change v i (rightMulMap A 1 T) = v i T
      have hT : rightMulMap A (1 : H →L[ℂ] H) T = T := by
        ext a ξ
        change (T a * (1 : H →L[ℂ] H)) ξ = T a ξ
        simp
      rw [hT]
    rw [hv]
  map_mul' := fun u w => by
    apply MulOpposite.unop_injective
    ext φ
    have extF : ∀ {x y : BoundedMultilinearFamily A}, x.form = y.form → x = y :=
      fun {x y} h => by cases x; cases y; cases h; rfl
    apply extF
    funext n
    ext v
    change φ.form n (fun i : Fin n => dualRightMul A ((u i.1).1 * (w i.1).1) (v i)) =
      φ.form n (fun i : Fin n => dualRightMul A (u i.1).1 (dualRightMul A (w i.1).1 (v i)))
    have hv : (fun i : Fin n => dualRightMul A ((u i.1).1 * (w i.1).1) (v i)) =
        (fun i : Fin n => dualRightMul A (u i.1).1 (dualRightMul A (w i.1).1 (v i))) := by
      funext i
      ext T
      change v i (rightMulMap A ((u i.1).1 * (w i.1).1) T) =
        v i (rightMulMap A (w i.1).1 (rightMulMap A (u i.1).1 T))
      have hT : rightMulMap A ((u i.1).1 * (w i.1).1) T =
          rightMulMap A (w i.1).1 (rightMulMap A (u i.1).1 T) := by
        ext a ξ
        change (T a * ((u i.1).1 * (w i.1).1)) ξ = ((T a * (u i.1).1) * (w i.1).1) ξ
        rw [mul_assoc]
      rw [hT]
    rw [hv]

/-- Lifted left action `ℂ[Γ(M')] →ₐ[ℂ] End_ℂ(BoundedMultilinearFamily A)`. -/
noncomputable def leftAlgHom (M A : VonNeumannAlgebra H) :
    ContractionSeqAlgebra M →ₐ[ℂ] Module.End ℂ (BoundedMultilinearFamily A) :=
  MonoidAlgebra.lift ℂ (Module.End ℂ (BoundedMultilinearFamily A))
    (ContractionSeq M) (leftSeqHom M A)

/-- Lifted right action `(ℂ[Γ(M')])ᵐᵒᵖ →ₐ[ℂ] End_ℂ(BoundedMultilinearFamily A)`. -/
noncomputable def rightAlgHom (M A : VonNeumannAlgebra H) :
    (ContractionSeqAlgebra M)ᵐᵒᵖ →ₐ[ℂ] Module.End ℂ (BoundedMultilinearFamily A) :=
  AlgHom.opComm (MonoidAlgebra.lift ℂ (Module.End ℂ (BoundedMultilinearFamily A))ᵐᵒᵖ
    (ContractionSeq M) (rightSeqHom M A))

/-- The coefficient `ℂ[Γ(M')]`-bimodule `X(M, A)`: uniformly bounded families of multilinear
forms on `V = B(A, B(H))^*` that vanish on all tuples of test functionals supported on `M`. -/
structure CoeffBimodule (M A : VonNeumannAlgebra H) where
  toFamily : BoundedMultilinearFamily A
  vanish_on_M : ∀ (n : ℕ) (v : Fin n → TestSpace A),
    (∀ i : Fin n, SupportedOnM M A (v i)) → toFamily.form n v = 0

noncomputable instance instAddCommGroupCoeffBimodule {M A : VonNeumannAlgebra H} :
    AddCommGroup (CoeffBimodule M A) :=
  letI iZero : Zero (CoeffBimodule M A) :=
    ⟨⟨0, fun _ _ _ => rfl⟩⟩
  letI iAdd : Add (CoeffBimodule M A) :=
    ⟨fun φ ψ => ⟨φ.toFamily + ψ.toFamily, fun n v hv => by
      change φ.toFamily.form n v + ψ.toFamily.form n v = 0
      rw [φ.vanish_on_M n v hv, ψ.vanish_on_M n v hv, add_zero]⟩⟩
  letI iNeg : Neg (CoeffBimodule M A) :=
    ⟨fun φ => ⟨-φ.toFamily, fun n v hv => by
      change -(φ.toFamily.form n v) = 0
      rw [φ.vanish_on_M n v hv, neg_zero]⟩⟩
  letI iSub : Sub (CoeffBimodule M A) :=
    ⟨fun φ ψ => ⟨φ.toFamily - ψ.toFamily, fun n v hv => by
      change φ.toFamily.form n v - ψ.toFamily.form n v = 0
      rw [φ.vanish_on_M n v hv, ψ.vanish_on_M n v hv, sub_self]⟩⟩
  { zero := iZero.zero
    add := iAdd.add
    neg := iNeg.neg
    sub := iSub.sub
    nsmul := nsmulRec
    zsmul := zsmulRec
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    add_assoc := fun a b c =>
      (fun {x y : CoeffBimodule M A} (h : x.toFamily = y.toFamily) =>
        (by cases x; cases y; cases h; rfl : x = y))
        (add_assoc a.toFamily b.toFamily c.toFamily)
    zero_add := fun a =>
      (fun {x y : CoeffBimodule M A} (h : x.toFamily = y.toFamily) =>
        (by cases x; cases y; cases h; rfl : x = y))
        (zero_add a.toFamily)
    add_zero := fun a =>
      (fun {x y : CoeffBimodule M A} (h : x.toFamily = y.toFamily) =>
        (by cases x; cases y; cases h; rfl : x = y))
        (add_zero a.toFamily)
    sub_eq_add_neg := fun a b =>
      (fun {x y : CoeffBimodule M A} (h : x.toFamily = y.toFamily) =>
        (by cases x; cases y; cases h; rfl : x = y))
        (sub_eq_add_neg a.toFamily b.toFamily)
    neg_add_cancel := fun a =>
      (fun {x y : CoeffBimodule M A} (h : x.toFamily = y.toFamily) =>
        (by cases x; cases y; cases h; rfl : x = y))
        (neg_add_cancel a.toFamily)
    add_comm := fun a b =>
      (fun {x y : CoeffBimodule M A} (h : x.toFamily = y.toFamily) =>
        (by cases x; cases y; cases h; rfl : x = y))
        (add_comm a.toFamily b.toFamily) }

noncomputable instance instModuleComplexCoeffBimodule {M A : VonNeumannAlgebra H} :
    Module ℂ (CoeffBimodule M A) where
  smul c φ := ⟨c • φ.toFamily, fun n v hv => by
    change c • φ.toFamily.form n v = 0
    rw [φ.vanish_on_M n v hv, smul_zero]⟩
  one_smul a :=
    (fun {x y : CoeffBimodule M A} (h : x.toFamily = y.toFamily) =>
      (by cases x; cases y; cases h; rfl : x = y))
      (one_smul ℂ a.toFamily)
  mul_smul c d a :=
    (fun {x y : CoeffBimodule M A} (h : x.toFamily = y.toFamily) =>
      (by cases x; cases y; cases h; rfl : x = y))
      (mul_smul c d a.toFamily)
  smul_zero c :=
    (fun {x y : CoeffBimodule M A} (h : x.toFamily = y.toFamily) =>
      (by cases x; cases y; cases h; rfl : x = y))
      (smul_zero c)
  smul_add c a b :=
    (fun {x y : CoeffBimodule M A} (h : x.toFamily = y.toFamily) =>
      (by cases x; cases y; cases h; rfl : x = y))
      (smul_add c a.toFamily b.toFamily)
  add_smul c d a :=
    (fun {x y : CoeffBimodule M A} (h : x.toFamily = y.toFamily) =>
      (by cases x; cases y; cases h; rfl : x = y))
      (add_smul c d a.toFamily)
  zero_smul a :=
    (fun {x y : CoeffBimodule M A} (h : x.toFamily = y.toFamily) =>
      (by cases x; cases y; cases h; rfl : x = y))
      (zero_smul ℂ a.toFamily)

/-- Restricted left action `Γ(M') →* End_ℂ(CoeffBimodule M A)`. -/
noncomputable def leftCoeffSeqHom (M A : VonNeumannAlgebra H) :
    ContractionSeq M →* Module.End ℂ (CoeffBimodule M A) where
  toFun u :=
    { toFun := fun φ => ⟨leftSeqAct u φ.toFamily, fun n v hv => by
        change φ.toFamily.form n (fun i : Fin n => dualLeftMul A (u i.1).1 (v i)) = 0
        exact φ.vanish_on_M n _ (fun i T hT => by
          apply hv i
          intro x hx
          change (u i.1).1 * T x = 0
          rw [hT x hx, mul_zero])⟩
      map_add' := fun _ _ => by
        have extC : ∀ {x y : CoeffBimodule M A}, x.toFamily = y.toFamily → x = y :=
          fun {x y} h => by cases x; cases y; cases h; rfl
        have extF : ∀ {x y : BoundedMultilinearFamily A}, x.form = y.form → x = y :=
          fun {x y} h => by cases x; cases y; cases h; rfl
        exact extC (extF (funext fun _ => MultilinearMap.ext fun _ => rfl))
      map_smul' := fun _ _ => by
        have extC : ∀ {x y : CoeffBimodule M A}, x.toFamily = y.toFamily → x = y :=
          fun {x y} h => by cases x; cases y; cases h; rfl
        have extF : ∀ {x y : BoundedMultilinearFamily A}, x.form = y.form → x = y :=
          fun {x y} h => by cases x; cases y; cases h; rfl
        exact extC (extF (funext fun _ => MultilinearMap.ext fun _ => rfl)) }
  map_one' := by
    ext φ
    have extC : ∀ {x y : CoeffBimodule M A}, x.toFamily = y.toFamily → x = y :=
      fun {x y} h => by cases x; cases y; cases h; rfl
    apply extC
    exact congr_arg (fun g : Module.End ℂ (BoundedMultilinearFamily A) => g φ.toFamily)
      (leftSeqHom M A).map_one
  map_mul' := fun u w => by
    ext φ
    have extC : ∀ {x y : CoeffBimodule M A}, x.toFamily = y.toFamily → x = y :=
      fun {x y} h => by cases x; cases y; cases h; rfl
    apply extC
    exact congr_arg (fun g : Module.End ℂ (BoundedMultilinearFamily A) => g φ.toFamily)
      ((leftSeqHom M A).map_mul u w)

/-- Restricted right action `Γ(M') →* (End_ℂ(CoeffBimodule M A))ᵐᵒᵖ`. -/
noncomputable def rightCoeffSeqHom (M A : VonNeumannAlgebra H) :
    ContractionSeq M →* (Module.End ℂ (CoeffBimodule M A))ᵐᵒᵖ where
  toFun u := MulOpposite.op
    { toFun := fun φ => ⟨rightSeqAct u φ.toFamily, fun n v hv => by
        change φ.toFamily.form n (fun i : Fin n => dualRightMul A (u i.1).1 (v i)) = 0
        exact φ.vanish_on_M n _ (fun i T hT => by
          apply hv i
          intro x hx
          change T x * (u i.1).1 = 0
          rw [hT x hx, zero_mul])⟩
      map_add' := fun _ _ => by
        have extC : ∀ {x y : CoeffBimodule M A}, x.toFamily = y.toFamily → x = y :=
          fun {x y} h => by cases x; cases y; cases h; rfl
        have extF : ∀ {x y : BoundedMultilinearFamily A}, x.form = y.form → x = y :=
          fun {x y} h => by cases x; cases y; cases h; rfl
        exact extC (extF (funext fun _ => MultilinearMap.ext fun _ => rfl))
      map_smul' := fun _ _ => by
        have extC : ∀ {x y : CoeffBimodule M A}, x.toFamily = y.toFamily → x = y :=
          fun {x y} h => by cases x; cases y; cases h; rfl
        have extF : ∀ {x y : BoundedMultilinearFamily A}, x.form = y.form → x = y :=
          fun {x y} h => by cases x; cases y; cases h; rfl
        exact extC (extF (funext fun _ => MultilinearMap.ext fun _ => rfl)) }
  map_one' := by
    apply MulOpposite.unop_injective
    ext φ
    have extC : ∀ {x y : CoeffBimodule M A}, x.toFamily = y.toFamily → x = y :=
      fun {x y} h => by cases x; cases y; cases h; rfl
    apply extC
    exact congr_arg (fun g : Module.End ℂ (BoundedMultilinearFamily A) => g φ.toFamily)
      (congr_arg MulOpposite.unop (rightSeqHom M A).map_one)
  map_mul' := fun u w => by
    apply MulOpposite.unop_injective
    ext φ
    have extC : ∀ {x y : CoeffBimodule M A}, x.toFamily = y.toFamily → x = y :=
      fun {x y} h => by cases x; cases y; cases h; rfl
    apply extC
    exact congr_arg (fun g : Module.End ℂ (BoundedMultilinearFamily A) => g φ.toFamily)
      (congr_arg MulOpposite.unop ((rightSeqHom M A).map_mul u w))

/-- Lifted left action `ℂ[Γ(M')] →ₐ[ℂ] End_ℂ(CoeffBimodule M A)`. -/
noncomputable def leftCoeffAlgHom (M A : VonNeumannAlgebra H) :
    ContractionSeqAlgebra M →ₐ[ℂ] Module.End ℂ (CoeffBimodule M A) :=
  MonoidAlgebra.lift ℂ (Module.End ℂ (CoeffBimodule M A))
    (ContractionSeq M) (leftCoeffSeqHom M A)

/-- Lifted right action `(ℂ[Γ(M')])ᵐᵒᵖ →ₐ[ℂ] End_ℂ(CoeffBimodule M A)`. -/
noncomputable def rightCoeffAlgHom (M A : VonNeumannAlgebra H) :
    (ContractionSeqAlgebra M)ᵐᵒᵖ →ₐ[ℂ] Module.End ℂ (CoeffBimodule M A) :=
  AlgHom.opComm (MonoidAlgebra.lift ℂ (Module.End ℂ (CoeffBimodule M A))ᵐᵒᵖ
    (ContractionSeq M) (rightCoeffSeqHom M A))

noncomputable instance instModuleLeftCoeffBimodule {M A : VonNeumannAlgebra H} :
    Module (ContractionSeqAlgebra M) (CoeffBimodule M A) :=
  Module.compHom (CoeffBimodule M A) (leftCoeffAlgHom M A).toRingHom

noncomputable instance instModuleRightCoeffBimodule {M A : VonNeumannAlgebra H} :
    Module (ContractionSeqAlgebra M)ᵐᵒᵖ (CoeffBimodule M A) :=
  Module.compHom (CoeffBimodule M A) (rightCoeffAlgHom M A).toRingHom

instance instIsScalarTowerLeftCoeffBimodule {M A : VonNeumannAlgebra H} :
    IsScalarTower ℂ (ContractionSeqAlgebra M) (CoeffBimodule M A) where
  smul_assoc c a φ := by
    change leftCoeffAlgHom M A (c • a) φ = c • leftCoeffAlgHom M A a φ
    rw [map_smul]
    rfl

instance instIsScalarTowerRightCoeffBimodule {M A : VonNeumannAlgebra H} :
    IsScalarTower ℂ (ContractionSeqAlgebra M)ᵐᵒᵖ (CoeffBimodule M A) where
  smul_assoc c a φ := by
    change rightCoeffAlgHom M A (c • a) φ = c • rightCoeffAlgHom M A a φ
    rw [map_smul]
    rfl

instance instSMulCommClassComplexLeftCoeffBimodule {M A : VonNeumannAlgebra H} :
    SMulCommClass ℂ (ContractionSeqAlgebra M) (CoeffBimodule M A) where
  smul_comm c a φ := by
    change c • leftCoeffAlgHom M A a φ = leftCoeffAlgHom M A a (c • φ)
    exact (map_smul (leftCoeffAlgHom M A a) c φ).symm

instance instSMulCommClassComplexRightCoeffBimodule {M A : VonNeumannAlgebra H} :
    SMulCommClass ℂ (ContractionSeqAlgebra M)ᵐᵒᵖ (CoeffBimodule M A) where
  smul_comm c a φ := by
    change c • rightCoeffAlgHom M A a φ = rightCoeffAlgHom M A a (c • φ)
    exact (map_smul (rightCoeffAlgHom M A a) c φ).symm

instance instSMulCommClassBimoduleCoeffBimodule {M A : VonNeumannAlgebra H} :
    SMulCommClass (ContractionSeqAlgebra M) (ContractionSeqAlgebra M)ᵐᵒᵖ (CoeffBimodule M A) where
  smul_comm a b φ := by
    induction b using MulOpposite.rec' with
    | h b =>
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a₁ a₂ ha₁ ha₂ =>
        simp only [add_smul, smul_add, ha₁, ha₂]
      | single u c =>
        induction b using MonoidAlgebra.induction_linear with
        | zero => simp
        | add b₁ b₂ hb₁ hb₂ =>
          simp only [MulOpposite.op_add, add_smul, smul_add, hb₁, hb₂]
        | single w d =>
          have hsingL : leftCoeffAlgHom M A (MonoidAlgebra.single u c) =
              c • leftCoeffSeqHom M A u :=
            MonoidAlgebra.lift_single (leftCoeffSeqHom M A) u c
          have hsingR : rightCoeffAlgHom M A (MulOpposite.op (MonoidAlgebra.single w d)) =
              d • MulOpposite.unop (rightCoeffSeqHom M A w) := by
            change MulOpposite.unop
              (MonoidAlgebra.lift ℂ (Module.End ℂ (CoeffBimodule M A))ᵐᵒᵖ
                (ContractionSeq M) (rightCoeffSeqHom M A)
                (MonoidAlgebra.single w d)) = d • MulOpposite.unop (rightCoeffSeqHom M A w)
            rw [MonoidAlgebra.lift_single, MulOpposite.unop_smul]
          change leftCoeffAlgHom M A (MonoidAlgebra.single u c)
            (rightCoeffAlgHom M A (MulOpposite.op (MonoidAlgebra.single w d)) φ) =
            rightCoeffAlgHom M A (MulOpposite.op (MonoidAlgebra.single w d))
              (leftCoeffAlgHom M A (MonoidAlgebra.single u c) φ)
          rw [hsingL, hsingR]
          simp only [LinearMap.smul_apply, map_smul, smul_comm c d]
          apply congr_arg (d • ·)
          apply congr_arg (c • ·)
          have extC : ∀ {x y : CoeffBimodule M A}, x.toFamily = y.toFamily → x = y :=
            fun {x y} h => by cases x; cases y; cases h; rfl
          have extF : ∀ {x y : BoundedMultilinearFamily A}, x.form = y.form → x = y :=
            fun {x y} h => by cases x; cases y; cases h; rfl
          apply extC
          apply extF
          funext n
          ext v
          change φ.toFamily.form n (fun i : Fin n =>
            dualRightMul A (w i.1).1 (dualLeftMul A (u i.1).1 (v i))) =
            φ.toFamily.form n (fun i : Fin n =>
              dualLeftMul A (u i.1).1 (dualRightMul A (w i.1).1 (v i)))
          have hv : (fun i : Fin n =>
              dualRightMul A (w i.1).1 (dualLeftMul A (u i.1).1 (v i))) =
              (fun i : Fin n =>
                dualLeftMul A (u i.1).1 (dualRightMul A (w i.1).1 (v i))) := by
            funext i
            ext T
            change v i (leftMulMap A (u i.1).1 (rightMulMap A (w i.1).1 T)) =
              v i (rightMulMap A (w i.1).1 (leftMulMap A (u i.1).1 T))
            have hT : leftMulMap A (u i.1).1 (rightMulMap A (w i.1).1 T) =
                rightMulMap A (w i.1).1 (leftMulMap A (u i.1).1 T) := by
              ext a ξ
              change ((u i.1).1 * (T a * (w i.1).1)) ξ = (((u i.1).1 * T a) * (w i.1).1) ξ
              rw [mul_assoc]
            rw [hT]
          rw [hv]

/-- The tensor powers of evaluation at the canonical inclusion `ι : A ↪ B(H)`:
`P_n(v_0, ..., v_{n-1}) = ∏ i, v_i(ι)`. -/
noncomputable def evalPowers (A : VonNeumannAlgebra H) : BoundedMultilinearFamily A where
  form n :=
    { toFun := fun v => ∏ i : Fin n, v i (inclusionMap A)
      map_update_add' := fun v i x y => by
        classical
        have hsplit : ∀ w : Fin n → TestSpace A,
            ∏ j : Fin n, w j (inclusionMap A) =
              w i (inclusionMap A) * ∏ j ∈ Finset.univ.erase i, w j (inclusionMap A) := fun w =>
          (Finset.mul_prod_erase Finset.univ (fun j => w j (inclusionMap A)) (Finset.mem_univ i)).symm
        rw [hsplit (Function.update v i (x + y)), hsplit (Function.update v i x),
          hsplit (Function.update v i y)]
        simp only [Function.update_self, FunLike.coe_add, Pi.add_apply]
        have hrest : ∀ z : TestSpace A,
            ∏ j ∈ Finset.univ.erase i, Function.update v i z j (inclusionMap A) =
              ∏ j ∈ Finset.univ.erase i, v j (inclusionMap A) := fun z =>
          Finset.prod_congr rfl fun j hj => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest (x + y), hrest x, hrest y, add_mul]
      map_update_smul' := fun v i c x => by
        classical
        have hsplit : ∀ w : Fin n → TestSpace A,
            ∏ j : Fin n, w j (inclusionMap A) =
              w i (inclusionMap A) * ∏ j ∈ Finset.univ.erase i, w j (inclusionMap A) := fun w =>
          (Finset.mul_prod_erase Finset.univ (fun j => w j (inclusionMap A)) (Finset.mem_univ i)).symm
        rw [hsplit (Function.update v i (c • x)), hsplit (Function.update v i x)]
        simp only [Function.update_self, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        have hrest : ∀ z : TestSpace A,
            ∏ j ∈ Finset.univ.erase i, Function.update v i z j (inclusionMap A) =
              ∏ j ∈ Finset.univ.erase i, v j (inclusionMap A) := fun z =>
          Finset.prod_congr rfl fun j hj => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest (c • x), hrest x, mul_assoc] }
  uniformly_bounded := by
    refine ⟨1, zero_le_one, fun n v => ?_⟩
    change ‖∏ i : Fin n, v i (inclusionMap A)‖ ≤ 1 * ∏ i : Fin n, ‖v i‖
    rw [one_mul, norm_prod]
    refine Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => ?_)
    have hincl : ‖inclusionMap A‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    calc ‖v i (inclusionMap A)‖
        ≤ ‖v i‖ * ‖inclusionMap A‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖v i‖ * 1 := mul_le_mul_of_nonneg_left hincl (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖v i‖ := mul_one _

/-- Underlying `ℂ`-linear map of the canonical Hochschild 1-cocycle `a ↦ a • P - P • a`
from `ℂ[Γ(M')]` to `X(M, A)`. -/
noncomputable def canonicalDerivationFun (M A : VonNeumannAlgebra H) :
    ContractionSeqAlgebra M →ₗ[ℂ] CoeffBimodule M A where
  toFun a :=
    ⟨leftAlgHom M A a (evalPowers A) - rightAlgHom M A (MulOpposite.op a) (evalPowers A), by
      induction a using MonoidAlgebra.induction_linear with
      | zero => intro n v _; simp; rfl
      | add a₁ a₂ ha₁ ha₂ =>
        intro n v hv
        have hrew : leftAlgHom M A (a₁ + a₂) (evalPowers A) -
            rightAlgHom M A (MulOpposite.op (a₁ + a₂)) (evalPowers A) =
            (leftAlgHom M A a₁ (evalPowers A) -
              rightAlgHom M A (MulOpposite.op a₁) (evalPowers A)) +
            (leftAlgHom M A a₂ (evalPowers A) -
              rightAlgHom M A (MulOpposite.op a₂) (evalPowers A)) := by
          simp only [map_add, MulOpposite.op_add, LinearMap.add_apply]
          abel
        rw [hrew]
        change (leftAlgHom M A a₁ (evalPowers A) -
              rightAlgHom M A (MulOpposite.op a₁) (evalPowers A)).form n v +
            (leftAlgHom M A a₂ (evalPowers A) -
              rightAlgHom M A (MulOpposite.op a₂) (evalPowers A)).form n v = 0
        rw [ha₁ n v hv, ha₂ n v hv, add_zero]
      | single u c =>
        intro n v hv
        have hL : leftAlgHom M A (MonoidAlgebra.single u c) (evalPowers A) =
            c • leftSeqAct u (evalPowers A) := by
          rw [leftAlgHom, MonoidAlgebra.lift_single, LinearMap.smul_apply]
          rfl
        have hR : rightAlgHom M A (MulOpposite.op (MonoidAlgebra.single u c)) (evalPowers A) =
            c • rightSeqAct u (evalPowers A) := by
          change (MulOpposite.unop (MonoidAlgebra.lift ℂ
            (Module.End ℂ (BoundedMultilinearFamily A))ᵐᵒᵖ (ContractionSeq M)
            (rightSeqHom M A) (MonoidAlgebra.single u c))) (evalPowers A) = _
          rw [MonoidAlgebra.lift_single, MulOpposite.unop_smul, LinearMap.smul_apply]
          rfl
        rw [hL, hR]
        change c • (∏ i : Fin n, (dualLeftMul A (u i.1).1 (v i)) (inclusionMap A)) -
          c • (∏ i : Fin n, (dualRightMul A (u i.1).1 (v i)) (inclusionMap A)) = 0
        have hprod : (∏ i : Fin n, (dualLeftMul A (u i.1).1 (v i)) (inclusionMap A)) =
            ∏ i : Fin n, (dualRightMul A (u i.1).1 (v i)) (inclusionMap A) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          apply sub_eq_zero.mp
          change v i (leftMulMap A (u i.1).1 (inclusionMap A)) -
            v i (rightMulMap A (u i.1).1 (inclusionMap A)) = 0
          rw [← map_sub]
          apply hv i
          intro x hx
          change (u i.1).1 * (x : H →L[ℂ] H) - (x : H →L[ℂ] H) * (u i.1).1 = 0
          have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp (u i.1).2.1) (x : H →L[ℂ] H) hx
          rw [hcomm, sub_self]
        rw [hprod, sub_self]⟩
  map_add' a b := by
    have extC : ∀ {x y : CoeffBimodule M A}, x.toFamily = y.toFamily → x = y :=
      fun {x y} h => by cases x; cases y; cases h; rfl
    apply extC
    change leftAlgHom M A (a + b) (evalPowers A) -
        rightAlgHom M A (MulOpposite.op (a + b)) (evalPowers A) =
        (leftAlgHom M A a (evalPowers A) - rightAlgHom M A (MulOpposite.op a) (evalPowers A)) +
        (leftAlgHom M A b (evalPowers A) - rightAlgHom M A (MulOpposite.op b) (evalPowers A))
    simp only [map_add, MulOpposite.op_add, LinearMap.add_apply]
    abel
  map_smul' c a := by
    have extC : ∀ {x y : CoeffBimodule M A}, x.toFamily = y.toFamily → x = y :=
      fun {x y} h => by cases x; cases y; cases h; rfl
    apply extC
    change leftAlgHom M A (c • a) (evalPowers A) -
        rightAlgHom M A (MulOpposite.op (c • a)) (evalPowers A) =
        c • (leftAlgHom M A a (evalPowers A) -
          rightAlgHom M A (MulOpposite.op a) (evalPowers A))
    simp only [map_smul, MulOpposite.op_smul, LinearMap.smul_apply, smul_sub]

/-- The canonical Hochschild 1-cocycle `d(a) = a • P - P • a` from `ℂ[Γ(M')]` to
`X(M, A)`, where `P = evalPowers A` is the family of tensor powers of evaluation at `ι`. -/
noncomputable def canonicalDerivation (M A : VonNeumannAlgebra H) :
    hochschildOneCocycles (ContractionSeqAlgebra M) (CoeffBimodule M A) :=
  ⟨canonicalDerivationFun M A, fun a b => by
    have extC : ∀ {x y : CoeffBimodule M A}, x.toFamily = y.toFamily → x = y :=
      fun {x y} h => by cases x; cases y; cases h; rfl
    have extF : ∀ {x y : BoundedMultilinearFamily A}, x.form = y.form → x = y :=
      fun {x y} h => by cases x; cases y; cases h; rfl
    have hL : ∀ (x : ContractionSeqAlgebra M) (ψ : CoeffBimodule M A),
        (x • ψ).toFamily = leftAlgHom M A x ψ.toFamily := by
      intro x ψ
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp; rfl
      | add x₁ x₂ hx₁ hx₂ =>
        rw [add_smul, map_add, LinearMap.add_apply]
        change (x₁ • ψ).toFamily + (x₂ • ψ).toFamily = _
        rw [hx₁, hx₂]
      | single u c =>
        change (leftCoeffAlgHom M A (MonoidAlgebra.single u c) ψ).toFamily =
          leftAlgHom M A (MonoidAlgebra.single u c) ψ.toFamily
        rw [leftCoeffAlgHom, leftAlgHom, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single,
          LinearMap.smul_apply, LinearMap.smul_apply]
        rfl
    have hR : ∀ (y : (ContractionSeqAlgebra M)ᵐᵒᵖ) (ψ : CoeffBimodule M A),
        (y • ψ).toFamily = rightAlgHom M A y ψ.toFamily := by
      intro y ψ
      induction y using MulOpposite.rec' with
      | h y =>
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp; rfl
        | add y₁ y₂ hy₁ hy₂ =>
          rw [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply]
          change (MulOpposite.op y₁ • ψ).toFamily + (MulOpposite.op y₂ • ψ).toFamily = _
          rw [hy₁, hy₂]
        | single w d =>
          change (rightCoeffAlgHom M A (MulOpposite.op (MonoidAlgebra.single w d)) ψ).toFamily =
            rightAlgHom M A (MulOpposite.op (MonoidAlgebra.single w d)) ψ.toFamily
          change (MulOpposite.unop (MonoidAlgebra.lift ℂ (Module.End ℂ (CoeffBimodule M A))ᵐᵒᵖ
            (ContractionSeq M) (rightCoeffSeqHom M A) (MonoidAlgebra.single w d)) ψ).toFamily =
            MulOpposite.unop (MonoidAlgebra.lift ℂ (Module.End ℂ (BoundedMultilinearFamily A))ᵐᵒᵖ
              (ContractionSeq M) (rightSeqHom M A) (MonoidAlgebra.single w d)) ψ.toFamily
          rw [MonoidAlgebra.lift_single, MonoidAlgebra.lift_single,
            MulOpposite.unop_smul, MulOpposite.unop_smul,
            LinearMap.smul_apply, LinearMap.smul_apply]
          rfl
    have hcomm : ∀ (x y : ContractionSeqAlgebra M) (φ : BoundedMultilinearFamily A),
        leftAlgHom M A x (rightAlgHom M A (MulOpposite.op y) φ) =
          rightAlgHom M A (MulOpposite.op y) (leftAlgHom M A x φ) := by
      intro x y φ
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
      | single u c =>
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add y₁ y₂ hy₁ hy₂ =>
          simp only [MulOpposite.op_add, map_add, LinearMap.add_apply, hy₁, hy₂]
        | single w d =>
          have hsingL : leftAlgHom M A (MonoidAlgebra.single u c) = c • leftSeqHom M A u :=
            MonoidAlgebra.lift_single (leftSeqHom M A) u c
          have hsingR : rightAlgHom M A (MulOpposite.op (MonoidAlgebra.single w d)) =
              d • MulOpposite.unop (rightSeqHom M A w) := by
            change MulOpposite.unop
              (MonoidAlgebra.lift ℂ (Module.End ℂ (BoundedMultilinearFamily A))ᵐᵒᵖ
                (ContractionSeq M) (rightSeqHom M A)
                (MonoidAlgebra.single w d)) = d • MulOpposite.unop (rightSeqHom M A w)
            rw [MonoidAlgebra.lift_single, MulOpposite.unop_smul]
          rw [hsingL, hsingR]
          simp only [LinearMap.smul_apply, map_smul, smul_comm c d]
          apply congr_arg (d • ·)
          apply congr_arg (c • ·)
          apply extF
          funext n
          ext v
          change φ.form n (fun i : Fin n =>
            dualRightMul A (w i.1).1 (dualLeftMul A (u i.1).1 (v i))) =
            φ.form n (fun i : Fin n =>
              dualLeftMul A (u i.1).1 (dualRightMul A (w i.1).1 (v i)))
          have hv : (fun i : Fin n =>
              dualRightMul A (w i.1).1 (dualLeftMul A (u i.1).1 (v i))) =
              (fun i : Fin n =>
                dualLeftMul A (u i.1).1 (dualRightMul A (w i.1).1 (v i))) := by
            funext i
            ext T
            change v i (leftMulMap A (u i.1).1 (rightMulMap A (w i.1).1 T)) =
              v i (rightMulMap A (w i.1).1 (leftMulMap A (u i.1).1 T))
            have hT : leftMulMap A (u i.1).1 (rightMulMap A (w i.1).1 T) =
                rightMulMap A (w i.1).1 (leftMulMap A (u i.1).1 T) := by
              ext a ξ
              change ((u i.1).1 * (T a * (w i.1).1)) ξ = (((u i.1).1 * T a) * (w i.1).1) ξ
              rw [mul_assoc]
            rw [hT]
          rw [hv]
    apply extC
    change (canonicalDerivationFun M A (a * b)).toFamily =
      (a • canonicalDerivationFun M A b).toFamily +
        (MulOpposite.op b • canonicalDerivationFun M A a).toFamily
    rw [hL, hR]
    change leftAlgHom M A (a * b) (evalPowers A) -
        rightAlgHom M A (MulOpposite.op (a * b)) (evalPowers A) =
      leftAlgHom M A a (leftAlgHom M A b (evalPowers A) -
        rightAlgHom M A (MulOpposite.op b) (evalPowers A)) +
      rightAlgHom M A (MulOpposite.op b) (leftAlgHom M A a (evalPowers A) -
        rightAlgHom M A (MulOpposite.op a) (evalPowers A))
    simp only [map_mul, MulOpposite.op_mul, Module.End.mul_apply, map_sub, hcomm a b]
    abel⟩

/-- The canonical first Hochschild cohomology class in `H¹(ℂ[Γ(M')], X(M, A))`
characterizing the existence of a norm-one projection from `A` onto `M`. -/
noncomputable def canonicalCohomologyClass (M A : VonNeumannAlgebra H) :
    FirstHochschildCohomology (ContractionSeqAlgebra M) (CoeffBimodule M A) :=
  Submodule.Quotient.mk (canonicalDerivation M A)

end RelativeBimodule

/-- Characterization of relative amenability of finite von Neumann algebras in terms of
first Hochschild cohomology (MathOverflow 284467).

For any finite von Neumann algebra `M` acting in standard form on a nontrivial complex Hilbert
space `H` (with antiunitary involutive modular conjugation `J` satisfying `J M J = M'`) and any
von Neumann subalgebra `N ≤ M`, `M` is amenable relative to `N` (there exists a norm-one bounded
linear projection from the basic construction `⟨M, N⟩ = (J N J)'` onto `M`) if and only if the
canonical class in the first Hochschild cohomology group `H¹(ℂ[Γ(M')], X(M, ⟨M, N⟩))` vanishes. -/
theorem main :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [Nontrivial H]
      (M N : VonNeumannAlgebra H)
      (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : ∀ ξ : H, J (J ξ) = ξ)
      (hM : IsFinite M)
      (hJ_std : conjugateAlgebra J hJ M = M.commutant)
      (hNM : N ≤ M),
      IsRelativelyAmenable M N J hJ ↔
        canonicalCohomologyClass M (basicConstruction J hJ N) = 0 := by
  sorry

end OMA.S_mo_284467
