import OMAStatements.S_mo_361249

/-!
# Proof of mo-361249

We prove `OMA.S_mo_361249.main`, establishing the general relative enveloping C*-algebra
construction for an arbitrary nonunital complex *-algebra `A` and an arbitrary pointwise
norm-bounded family `Φ i : A →⋆ₙₐ[ℂ] B i` into nonunital C*-algebras `B i`.

Following the relative C*-envelope blueprint from @PianothShaveck:
1. We form the diagonal *-homomorphism `diagHom : A →⋆ₙₐ[ℂ] lp B ∞` into the bounded product
   `lp B ∞` and take `E` to be the topological closure of its range, which is a
   `NonUnitalCStarAlgebra` with dense canonical image `j : A →⋆ₙₐ[ℂ] E` satisfying
   `‖j a‖ = ⨆ i, ‖Φ i a‖`.
2. We prove full iff characterizations and uniqueness for extending dominated *-homomorphisms
   into arbitrary nonunital C*-algebras and dominated linear maps into arbitrary complex Banach
   spaces via `LinearMap.extendOfNorm`, and deduce uniqueness of `(E, j)` up to unique isometric
   *-isomorphism.
3. We construct the commuting isometric left and right regular actions `L : E →ₙₐ[ℂ] (E →L[ℂ] E)`
   and `R : Eᵐᵒᵖ →ₙₐ[ℂ] (E →L[ℂ] E)` on the standard `E`-`E`-bimodule `E` and verify both
   bimodule adjoint laws.
4. We prove by density that intertwining operators, closed invariant subspaces and restricted
   subrepresentations, cyclic vectors, cyclic and essential subspaces, and matrix coefficient
   functions all persist canonically between `A` and `E`.
-/

namespace OMA.P_mo_361249

open scoped ENNReal InnerProductSpace
open OMA.S_mo_361249

universe u v w z

/-! ## Section 1: Relative enveloping C*-algebra inside `lp B ∞` -/

section Envelope

variable {A : Type u} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]
variable {ι : Type v} {B : ι → Type w} [∀ i, NonUnitalCStarAlgebra (B i)]

private noncomputable def diagHom (Φ : ∀ i, A →⋆ₙₐ[ℂ] B i) (hΦ : IsPointwiseNormBounded Φ) :
    A →⋆ₙₐ[ℂ] lp B ∞ where
  toFun a := ⟨fun i => Φ i a, memℓp_infty_iff.mpr (hΦ a)⟩
  map_zero' := by
    apply lp.ext
    funext i
    exact map_zero (Φ i)
  map_add' a b := by
    apply lp.ext
    funext i
    exact map_add (Φ i) a b
  map_smul' c a := by
    apply lp.ext
    funext i
    exact map_smul (Φ i) c a
  map_mul' a b := by
    apply lp.ext
    funext i
    change Φ i (a * b) = Φ i a * Φ i b
    exact map_mul (Φ i) a b
  map_star' a := by
    apply lp.ext
    funext i
    change Φ i (star a) = star (Φ i a)
    exact map_star (Φ i) a

private lemma norm_diagHom (Φ : ∀ i, A →⋆ₙₐ[ℂ] B i) (hΦ : IsPointwiseNormBounded Φ) (a : A) :
    ‖diagHom Φ hΦ a‖ = envelopingSeminorm Φ a :=
  lp.norm_eq_ciSup (diagHom Φ hΦ a)

private noncomputable def envSubalg (Φ : ∀ i, A →⋆ₙₐ[ℂ] B i) (hΦ : IsPointwiseNormBounded Φ) :
    NonUnitalStarSubalgebra ℂ (lp B ∞) :=
  (NonUnitalStarAlgHom.range (diagHom Φ hΦ)).topologicalClosure

private lemma isClosed_envSubalg (Φ : ∀ i, A →⋆ₙₐ[ℂ] B i) (hΦ : IsPointwiseNormBounded Φ) :
    IsClosed (envSubalg Φ hΦ : Set (lp B ∞)) :=
  NonUnitalStarSubalgebra.isClosed_topologicalClosure _

private noncomputable instance instNonUnitalCStarAlgebraEnv (Φ : ∀ i, A →⋆ₙₐ[ℂ] B i)
    (hΦ : IsPointwiseNormBounded Φ) : NonUnitalCStarAlgebra (envSubalg Φ hΦ) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (envSubalg Φ hΦ)
    (h_closed := isClosed_envSubalg Φ hΦ)

private noncomputable def canonHom (Φ : ∀ i, A →⋆ₙₐ[ℂ] B i) (hΦ : IsPointwiseNormBounded Φ) :
    A →⋆ₙₐ[ℂ] envSubalg Φ hΦ :=
  NonUnitalStarAlgHom.codRestrict (diagHom Φ hΦ) (envSubalg Φ hΦ) fun a =>
    NonUnitalStarSubalgebra.le_topologicalClosure _
      (NonUnitalStarAlgHom.mem_range_self (diagHom Φ hΦ) a)

private lemma norm_canonHom (Φ : ∀ i, A →⋆ₙₐ[ℂ] B i) (hΦ : IsPointwiseNormBounded Φ) (a : A) :
    ‖canonHom Φ hΦ a‖ = envelopingSeminorm Φ a :=
  norm_diagHom Φ hΦ a

private lemma denseRange_canonHom (Φ : ∀ i, A →⋆ₙₐ[ℂ] B i) (hΦ : IsPointwiseNormBounded Φ) :
    DenseRange (canonHom Φ hΦ) := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hx : (x : lp B ∞) ∈ closure ((NonUnitalStarAlgHom.range (diagHom Φ hΦ)) : Set (lp B ∞)) :=
    x.2
  rw [Metric.mem_closure_iff] at hx
  obtain ⟨y, hy, hxy⟩ := hx ε hε
  rcases (NonUnitalStarAlgHom.mem_range (diagHom Φ hΦ)).mp hy with ⟨a, rfl⟩
  refine ⟨canonHom Φ hΦ a, ⟨a, rfl⟩, ?_⟩
  exact hxy

end Envelope

/-! ## Section 2: General dense extension lemmas for C*-algebras and Banach spaces -/

section DenseExtensions

private lemma starAlgHom_continuous {E : Type*} {C : Type*}
    [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra C] (ψ : E →⋆ₙₐ[ℂ] C) :
    Continuous ψ :=
  AddMonoidHomClass.continuous_of_bound ψ 1 fun x => by
    simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le ψ x

private lemma starAlgHom_eq_of_comp_eq
    {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]
    {E : Type*} {C : Type*} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra C]
    {j : A →⋆ₙₐ[ℂ] E} (hj : DenseRange j)
    {ψ₁ ψ₂ : E →⋆ₙₐ[ℂ] C} (h : ψ₁.comp j = ψ₂.comp j) :
    ψ₁ = ψ₂ := by
  apply DFunLike.ext
  intro x
  refine hj.induction_on x
    (isClosed_eq (starAlgHom_continuous ψ₁) (starAlgHom_continuous ψ₂)) ?_
  intro a
  exact DFunLike.congr_fun h a

private lemma clm_eq_of_comp_eq
    {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]
    {E : Type*} [NonUnitalCStarAlgebra E]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {j : A →⋆ₙₐ[ℂ] E} (hj : DenseRange j)
    {f₁ f₂ : E →L[ℂ] V} (h : ∀ a : A, f₁ (j a) = f₂ (j a)) :
    f₁ = f₂ := by
  ext x
  exact hj.induction_on x (isClosed_eq f₁.continuous f₂.continuous) h

private def starHomToLinearMap
    {R : Type*} [NonUnitalRing R] [StarRing R] [Module ℂ R]
    [SMulCommClass ℂ R R] [IsScalarTower ℂ R R] [StarModule ℂ R]
    {S : Type*} [NonUnitalRing S] [StarRing S] [Module ℂ S]
    [SMulCommClass ℂ S S] [IsScalarTower ℂ S S] [StarModule ℂ S]
    (φ : R →⋆ₙₐ[ℂ] S) : R →ₗ[ℂ] S where
  toFun := φ
  map_add' := map_add φ
  map_smul' := map_smul φ

private lemma starHomToLinearMap_apply
    {R : Type*} [NonUnitalRing R] [StarRing R] [Module ℂ R]
    [SMulCommClass ℂ R R] [IsScalarTower ℂ R R] [StarModule ℂ R]
    {S : Type*} [NonUnitalRing S] [StarRing S] [Module ℂ S]
    [SMulCommClass ℂ S S] [IsScalarTower ℂ S S] [StarModule ℂ S]
    (φ : R →⋆ₙₐ[ℂ] S) (a : R) : starHomToLinearMap φ a = φ a :=
  rfl

private noncomputable def extendStarAlgHom
    {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]
    {E : Type*} {C : Type*} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra C]
    {j : A →⋆ₙₐ[ℂ] E} (hj : DenseRange j)
    (ψ : A →⋆ₙₐ[ℂ] C) (hψ : ∀ a : A, ‖ψ a‖ ≤ ‖j a‖) :
    E →⋆ₙₐ[ℂ] C := by
  have hbound : ∃ M : ℝ,
      ∀ a : A, ‖starHomToLinearMap ψ a‖ ≤ M * ‖starHomToLinearMap j a‖ :=
    ⟨1, fun a => by simpa only [one_mul, starHomToLinearMap_apply] using hψ a⟩
  let L : E →L[ℂ] C := (starHomToLinearMap ψ).extendOfNorm (starHomToLinearMap j)
  have hL_eq : ∀ a : A, L (j a) = ψ a := fun a =>
    LinearMap.extendOfNorm_eq hj hbound a
  refine
    { toFun := L
      map_zero' := L.map_zero
      map_add' := L.map_add
      map_smul' := L.map_smul
      map_mul' := fun x y => by
        have hleft : ∀ a : A, ∀ z : E, L (j a * z) = L (j a) * L z := by
          intro a z
          refine hj.induction_on z
            (isClosed_eq (L.continuous.comp (continuous_const.mul continuous_id))
              (continuous_const.mul L.continuous)) ?_
          intro b
          rw [← map_mul j, hL_eq, hL_eq, hL_eq, map_mul ψ]
        refine hj.induction_on x
          (isClosed_eq (L.continuous.comp (continuous_id.mul continuous_const))
            (L.continuous.mul continuous_const)) ?_
        intro a
        exact hleft a y
      map_star' := fun x => by
        refine hj.induction_on x
          (isClosed_eq (L.continuous.comp continuous_star) (continuous_star.comp L.continuous)) ?_
        intro a
        rw [← map_star j, hL_eq, hL_eq, map_star ψ] }

private lemma extendStarAlgHom_comp
    {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]
    {E : Type*} {C : Type*} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra C]
    {j : A →⋆ₙₐ[ℂ] E} (hj : DenseRange j)
    (ψ : A →⋆ₙₐ[ℂ] C) (hψ : ∀ a : A, ‖ψ a‖ ≤ ‖j a‖) :
    (extendStarAlgHom hj ψ hψ).comp j = ψ := by
  have hbound : ∃ M : ℝ,
      ∀ a : A, ‖starHomToLinearMap ψ a‖ ≤ M * ‖starHomToLinearMap j a‖ :=
    ⟨1, fun a => by simpa only [one_mul, starHomToLinearMap_apply] using hψ a⟩
  apply DFunLike.ext
  intro a
  exact LinearMap.extendOfNorm_eq hj hbound a

private lemma extendLinearMap_exists
    {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]
    {E : Type*} [NonUnitalCStarAlgebra E]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {j : A →⋆ₙₐ[ℂ] E} (hj : DenseRange j)
    (f : A →ₗ[ℂ] V) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ a : A, ‖f a‖ ≤ M * ‖j a‖) :
    ∃ fE : E →L[ℂ] V, (∀ a : A, fE (j a) = f a) ∧ ‖fE‖ ≤ M := by
  refine ⟨f.extendOfNorm (starHomToLinearMap j), ?_, ?_⟩
  · intro a
    exact LinearMap.extendOfNorm_eq (e := starHomToLinearMap j) hj ⟨M, hM⟩ a
  · exact LinearMap.opNorm_extendOfNorm_le (e := starHomToLinearMap j) hj hM0 hM

private lemma unique_iso_envelope
    {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]
    {E : Type*} {E' : Type*} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra E']
    {j : A →⋆ₙₐ[ℂ] E} {j' : A →⋆ₙₐ[ℂ] E'}
    (hj : DenseRange j) (hj' : DenseRange j')
    (hnorm : ∀ a : A, ‖j' a‖ = ‖j a‖) :
    ∃ e : E ≃⋆ₐ[ℂ] E',
      e.toNonUnitalStarAlgHom.comp j = j' ∧
      (∀ x : E, ‖e x‖ = ‖x‖) ∧
      ∀ e' : E ≃⋆ₐ[ℂ] E', e'.toNonUnitalStarAlgHom.comp j = j' → e' = e := by
  let θ : E →⋆ₙₐ[ℂ] E' := extendStarAlgHom hj j' (fun a => (hnorm a).le)
  let η : E' →⋆ₙₐ[ℂ] E := extendStarAlgHom hj' j (fun a => (hnorm a).symm.le)
  have hθ : θ.comp j = j' := extendStarAlgHom_comp hj j' (fun a => (hnorm a).le)
  have hη : η.comp j' = j := extendStarAlgHom_comp hj' j (fun a => (hnorm a).symm.le)
  have hηθ : η.comp θ = NonUnitalStarAlgHom.id ℂ E := by
    refine starAlgHom_eq_of_comp_eq hj ?_
    rw [NonUnitalStarAlgHom.comp_assoc, hθ, hη, NonUnitalStarAlgHom.id_comp]
  have hθη : θ.comp η = NonUnitalStarAlgHom.id ℂ E' := by
    refine starAlgHom_eq_of_comp_eq hj' ?_
    rw [NonUnitalStarAlgHom.comp_assoc, hη, hθ, NonUnitalStarAlgHom.id_comp]
  let e : E ≃⋆ₐ[ℂ] E' :=
    { toFun := θ
      invFun := η
      left_inv := fun x => DFunLike.congr_fun hηθ x
      right_inv := fun y => DFunLike.congr_fun hθη y
      map_mul' := map_mul θ
      map_add' := map_add θ
      map_smul' := map_smul θ
      map_star' := map_star θ }
  refine ⟨e, hθ, fun x => StarAlgEquiv.norm_map e x, ?_⟩
  intro e' he'
  have hEq : e'.toNonUnitalStarAlgHom = e.toNonUnitalStarAlgHom :=
    starAlgHom_eq_of_comp_eq hj (he'.trans hθ.symm)
  apply DFunLike.ext
  intro x
  exact DFunLike.congr_fun hEq x

end DenseExtensions

/-! ## Section 3: Commuting isometric regular representations on the standard bimodule -/

section RegularActions

variable (E : Type*) [NonUnitalCStarAlgebra E]

private noncomputable def leftRegular : E →ₙₐ[ℂ] (E →L[ℂ] E) :=
  NonUnitalAlgHom.Lmul ℂ E

private noncomputable def rightRegular : Eᵐᵒᵖ →ₙₐ[ℂ] (E →L[ℂ] E) where
  toFun b := (ContinuousLinearMap.mul ℂ E).flip (MulOpposite.unop b)
  map_zero' := by
    ext x
    simp
  map_add' b₁ b₂ := by
    ext x
    simp
  map_smul' c b := by
    ext x
    simp
  map_mul' b₁ b₂ := by
    ext x
    simp [mul_assoc]

private lemma norm_leftRegular (a : E) : ‖leftRegular E a‖ = ‖a‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_mul_apply_le ℂ E a) ?_
  by_cases ha : a = 0
  · simp [ha]
  · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hmul : ‖a‖ * ‖a‖ ≤ ‖leftRegular E a‖ * ‖a‖ := by
      calc ‖a‖ * ‖a‖ = ‖a * star a‖ := (CStarRing.norm_self_mul_star (x := a)).symm
        _ = ‖leftRegular E a (star a)‖ := rfl
        _ ≤ ‖leftRegular E a‖ * ‖star a‖ := (leftRegular E a).le_opNorm (star a)
        _ = ‖leftRegular E a‖ * ‖a‖ := by rw [norm_star]
    exact le_of_mul_le_mul_right hmul hpos

private lemma norm_rightRegular (b : Eᵐᵒᵖ) : ‖rightRegular E b‖ = ‖b‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun x => ?_
    change ‖x * MulOpposite.unop b‖ ≤ ‖b‖ * ‖x‖
    calc ‖x * MulOpposite.unop b‖ ≤ ‖x‖ * ‖MulOpposite.unop b‖ := norm_mul_le x _
      _ = ‖b‖ * ‖x‖ := by rw [MulOpposite.norm_unop, mul_comm]
  · by_cases hb : MulOpposite.unop b = 0
    · have hb0 : b = 0 := MulOpposite.unop_injective hb
      simp [hb0]
    · have hpos : 0 < ‖MulOpposite.unop b‖ := norm_pos_iff.mpr hb
      have hmul : ‖MulOpposite.unop b‖ * ‖MulOpposite.unop b‖ ≤
          ‖rightRegular E b‖ * ‖MulOpposite.unop b‖ := by
        calc ‖MulOpposite.unop b‖ * ‖MulOpposite.unop b‖
            = ‖star (MulOpposite.unop b) * MulOpposite.unop b‖ :=
                (CStarRing.norm_star_mul_self (x := MulOpposite.unop b)).symm
          _ = ‖rightRegular E b (star (MulOpposite.unop b))‖ := rfl
          _ ≤ ‖rightRegular E b‖ * ‖star (MulOpposite.unop b)‖ :=
                (rightRegular E b).le_opNorm _
          _ = ‖rightRegular E b‖ * ‖MulOpposite.unop b‖ := by rw [norm_star]
      have hle := le_of_mul_le_mul_right hmul hpos
      simpa only [MulOpposite.norm_unop] using hle

private lemma regularActions_spec :
    ∃ (L : E →ₙₐ[ℂ] (E →L[ℂ] E)) (R : Eᵐᵒᵖ →ₙₐ[ℂ] (E →L[ℂ] E)),
      (∀ a x : E, L a x = a * x) ∧
      (∀ (b : Eᵐᵒᵖ) (x : E), R b x = x * MulOpposite.unop b) ∧
      (∀ (a : E) (b : Eᵐᵒᵖ), (L a).comp (R b) = (R b).comp (L a)) ∧
      (∀ a : E, ‖L a‖ = ‖a‖) ∧
      (∀ b : Eᵐᵒᵖ, ‖R b‖ = ‖b‖) ∧
      (∀ a x y : E, star (L a x) * y = star x * L (star a) y) ∧
      (∀ (b : Eᵐᵒᵖ) (x y : E), R b x * star y = x * star (R (star b) y)) := by
  refine ⟨leftRegular E, rightRegular E, ?_, ?_, ?_, norm_leftRegular E, norm_rightRegular E, ?_, ?_⟩
  · intro a x; rfl
  · intro b x; rfl
  · intro a b
    ext x
    exact (mul_assoc a x (MulOpposite.unop b)).symm
  · intro a x y
    change star (a * x) * y = star x * (star a * y)
    rw [star_mul, mul_assoc]
  · intro b x y
    change (x * MulOpposite.unop b) * star y = x * star (y * MulOpposite.unop (star b))
    rw [MulOpposite.unop_star, star_mul, star_star, mul_assoc]

end RegularActions

/-! ## Section 4: Persistence of Hilbert-space representation data by density -/

section RepPersistence

variable {A : Type u} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]
variable {E : Type*} [NonUnitalCStarAlgebra E]
variable {j : A →⋆ₙₐ[ℂ] E}

private lemma intertwiner_iff (hj : DenseRange j)
    {H : Type z} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (πE : E →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρE : E →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (T : H →L[ℂ] K) :
    IsIntertwiner πE ρE T ↔ IsIntertwiner (πE.comp j) (ρE.comp j) T := by
  constructor
  · intro h a
    exact h (j a)
  · intro h x
    have hπ : Continuous πE := starAlgHom_continuous πE
    have hρ : Continuous ρE := starAlgHom_continuous ρE
    have hc₁ : Continuous (fun y : E => T.comp (πE y)) :=
      (ContinuousLinearMap.compL ℂ H H K T).continuous.comp hπ
    have hc₂ : Continuous (fun y : E => (ρE y).comp T) :=
      ((ContinuousLinearMap.compL ℂ H K K).flip T).continuous.comp hρ
    exact hj.induction_on x (isClosed_eq hc₁ hc₂) h

private lemma invariantSubspace_iff (hj : DenseRange j)
    {H : Type z} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (πE : E →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (W : Submodule ℂ H) (hW : IsClosed (W : Set H)) :
    IsInvariantSubspace πE W ↔ IsInvariantSubspace (πE.comp j) W := by
  constructor
  · intro h a w hw
    exact h (j a) w hw
  · intro h x w hw
    have hπ : Continuous πE := starAlgHom_continuous πE
    have hcont : Continuous (fun y : E => πE y w) :=
      (ContinuousLinearMap.apply ℂ H w).continuous.comp hπ
    exact hj.induction_on x (hW.preimage hcont) (fun a => h a w hw)

private noncomputable def restrictOpToSubmodule
    {H : Type z} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (W : Submodule ℂ H) (T : H →L[ℂ] H) (hT : ∀ w ∈ W, T w ∈ W) : W →L[ℂ] W :=
  LinearMap.mkContinuous
    (LinearMap.codRestrict W (T.toLinearMap.comp W.subtype) fun w => hT w w.2)
    ‖T‖
    fun w => T.le_opNorm (w : H)

private lemma restrictOpToSubmodule_coe
    {H : Type z} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (W : Submodule ℂ H) (T : H →L[ℂ] H) (hT : ∀ w ∈ W, T w ∈ W) (w : W) :
    (restrictOpToSubmodule W T hT w : H) = T (w : H) :=
  rfl

private lemma subrepresentation_exists_unique (hj : DenseRange j)
    {H : Type z} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (πE : E →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (W : Submodule ℂ H) [CompleteSpace W]
    (hinvA : IsInvariantSubspace (πE.comp j) W) :
    ∃ πW : E →⋆ₙₐ[ℂ] (W →L[ℂ] W),
      IsIntertwiner πW πE W.subtypeL ∧
      ∀ πW' : E →⋆ₙₐ[ℂ] (W →L[ℂ] W),
        IsIntertwiner (πW'.comp j) (πE.comp j) W.subtypeL → πW' = πW := by
  have hW_closed : IsClosed (W : Set H) :=
    (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed
  have hinvE : IsInvariantSubspace πE W := (invariantSubspace_iff hj πE W hW_closed).mpr hinvA
  let πW : E →⋆ₙₐ[ℂ] (W →L[ℂ] W) :=
    { toFun := fun x => restrictOpToSubmodule W (πE x) (hinvE x)
      map_zero' := by
        ext w
        simp [restrictOpToSubmodule_coe]
      map_add' := fun x y => by
        ext w
        simp [restrictOpToSubmodule_coe]
      map_smul' := fun c x => by
        ext w
        simp [restrictOpToSubmodule_coe]
      map_mul' := fun x y => by
        ext w
        simp [restrictOpToSubmodule_coe]
      map_star' := fun x => by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
        intro w₁ w₂
        change ⟪(πE (star x) w₁ : H), (w₂ : H)⟫_ℂ = ⟪(w₁ : H), (πE x w₂ : H)⟫_ℂ
        rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left] }
  refine ⟨πW, ?_, ?_⟩
  · intro x
    ext w
    rfl
  · intro πW' h'
    have hE : IsIntertwiner πW' πE W.subtypeL :=
      (intertwiner_iff hj πW' πE W.subtypeL).mpr h'
    apply DFunLike.ext
    intro x
    ext w
    exact DFunLike.congr_fun (hE x) w

omit [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A] in
private lemma closure_cyclic_orbit_eq (hj : DenseRange j)
    {H : Type z} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (πE : E →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H) :
    closure (Set.range fun x : E => πE x ξ) =
      closure (Set.range fun a : A => πE (j a) ξ) := by
  apply le_antisymm
  · refine closure_minimal ?_ isClosed_closure
    rintro v ⟨x, rfl⟩
    let f : E → H := fun y => πE y ξ
    have hf : Continuous f := (ContinuousLinearMap.apply ℂ H ξ).continuous.comp (starAlgHom_continuous πE)
    have hx : x ∈ closure (Set.range j) := by
      rw [hj.closure_eq]
      exact Set.mem_univ x
    have hmem : f x ∈ closure (f '' Set.range j) :=
      image_closure_subset_closure_image hf ⟨x, hx, rfl⟩
    simpa only [f, ← Set.range_comp, Function.comp_def] using hmem
  · refine closure_mono ?_
    rintro v ⟨a, rfl⟩
    exact ⟨j a, rfl⟩

omit [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A] in
private lemma essential_subspace_eq (hj : DenseRange j)
    {H : Type z} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (πE : E →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    (Submodule.span ℂ {v : H | ∃ x : E, ∃ ξ : H, πE x ξ = v}).topologicalClosure =
      (Submodule.span ℂ {v : H | ∃ a : A, ∃ ξ : H, πE (j a) ξ = v}).topologicalClosure := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rw [Submodule.span_le]
    rintro v ⟨x, ξ, rfl⟩
    have hv : πE x ξ ∈ closure (Set.range fun a : A => πE (j a) ξ) := by
      rw [← closure_cyclic_orbit_eq hj πE ξ]
      exact subset_closure ⟨x, rfl⟩
    have hsub : (Set.range fun a : A => πE (j a) ξ) ⊆
        ((Submodule.span ℂ {v : H | ∃ a : A, ∃ ξ : H, πE (j a) ξ = v}).topologicalClosure : Set H) := by
      rintro w ⟨a, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, ξ, rfl⟩)
    exact closure_minimal hsub (Submodule.isClosed_topologicalClosure _) hv
  · refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
    rintro v ⟨a, ξ, rfl⟩
    exact ⟨j a, ξ, rfl⟩

private lemma matrixCoeff_spec (hj : DenseRange j)
    {H : Type z} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (πE : E →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ η : H) :
    (∃ φ : E →L[ℂ] ℂ,
      (∀ x : E, φ x = matrixCoeff πE ξ η x) ∧
      ‖φ‖ ≤ ‖ξ‖ * ‖η‖ ∧
      ∀ ψ : E →L[ℂ] ℂ,
        (∀ a : A, ψ (j a) = matrixCoeff (πE.comp j) ξ η a) → ψ = φ) ∧
    (∀ x : E, matrixCoeff πE ξ η (star x) = star (matrixCoeff πE η ξ x)) ∧
    (∀ x : E, matrixCoeff πE ξ ξ (star x * x) = ((‖πE x ξ‖ ^ 2 : ℝ) : ℂ)) := by
  let πCLM : E →L[ℂ] (H →L[ℂ] H) :=
    LinearMap.mkContinuous (starHomToLinearMap πE) 1 fun x => by
      simpa only [one_mul, starHomToLinearMap_apply] using NonUnitalStarAlgHom.norm_apply_le πE x
  let φ : E →L[ℂ] ℂ :=
    (innerSL ℂ ξ).comp ((ContinuousLinearMap.apply ℂ H η).comp πCLM)
  refine ⟨⟨φ, fun x => rfl, ?_, ?_⟩, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound φ (mul_nonneg (norm_nonneg ξ) (norm_nonneg η)) fun x => ?_
    change ‖⟪ξ, πE x η⟫_ℂ‖ ≤ ‖ξ‖ * ‖η‖ * ‖x‖
    calc ‖⟪ξ, πE x η⟫_ℂ‖ ≤ ‖ξ‖ * ‖πE x η‖ := norm_inner_le_norm ξ (πE x η)
      _ ≤ ‖ξ‖ * (‖πE x‖ * ‖η‖) := by gcongr; exact (πE x).le_opNorm η
      _ ≤ ‖ξ‖ * (‖x‖ * ‖η‖) := by gcongr; exact NonUnitalStarAlgHom.norm_apply_le πE x
      _ = ‖ξ‖ * ‖η‖ * ‖x‖ := by ring
  · intro ψ hψ
    exact clm_eq_of_comp_eq hj hψ
  · intro x
    simp only [matrixCoeff, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    exact (inner_conj_symm (𝕜 := ℂ) (πE x ξ) η).symm
  · intro x
    simp only [matrixCoeff, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
    change ⟪ξ, (πE x).adjoint (πE x ξ)⟫_ℂ = ((‖πE x ξ‖ ^ 2 : ℝ) : ℂ)
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    norm_cast

private lemma matrixCoeff_eq_iff (hj : DenseRange j)
    {H : Type z} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (πE πE' : E →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ η : H) :
    (∀ x : E, matrixCoeff πE ξ η x = matrixCoeff πE' ξ η x) ↔
      (∀ a : A, matrixCoeff (πE.comp j) ξ η a = matrixCoeff (πE'.comp j) ξ η a) := by
  constructor
  · intro h a
    exact h (j a)
  · intro h x
    have hc₁ : Continuous (fun y : E => matrixCoeff πE ξ η y) :=
      (innerSL ℂ ξ).continuous.comp
        ((ContinuousLinearMap.apply ℂ H η).continuous.comp (starAlgHom_continuous πE))
    have hc₂ : Continuous (fun y : E => matrixCoeff πE' ξ η y) :=
      (innerSL ℂ ξ).continuous.comp
        ((ContinuousLinearMap.apply ℂ H η).continuous.comp (starAlgHom_continuous πE'))
    exact hj.induction_on x (isClosed_eq hc₁ hc₂) h

end RepPersistence

end OMA.P_mo_361249

theorem OMA.solution : type_of% @OMA.S_mo_361249.main := by
  intro A _ _ _ _ _ _ ι B _ Φ hΦ
  let j := OMA.P_mo_361249.canonHom Φ hΦ
  have hj : DenseRange j := OMA.P_mo_361249.denseRange_canonHom Φ hΦ
  have hnorm : ∀ a : A, ‖j a‖ = OMA.S_mo_361249.envelopingSeminorm Φ a :=
    OMA.P_mo_361249.norm_canonHom Φ hΦ
  refine ⟨OMA.P_mo_361249.envSubalg Φ hΦ, inferInstance, j, hj, hnorm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hdom : ∀ a : A, ‖Φ i a‖ ≤ ‖j a‖ := fun a => by
      rw [hnorm a]
      exact le_ciSup (hΦ a) i
    refine ⟨OMA.P_mo_361249.extendStarAlgHom hj (Φ i) hdom,
      OMA.P_mo_361249.extendStarAlgHom_comp hj (Φ i) hdom, ?_⟩
    intro ΦE hΦE
    exact OMA.P_mo_361249.starAlgHom_eq_of_comp_eq hj
      (hΦE.trans (OMA.P_mo_361249.extendStarAlgHom_comp hj (Φ i) hdom).symm)
  · intro C _ ψ
    refine ⟨?_, ?_, fun ψE x => NonUnitalStarAlgHom.norm_apply_le ψE x⟩
    · constructor
      · rintro ⟨ψE, rfl⟩ a
        rw [← hnorm a]
        exact NonUnitalStarAlgHom.norm_apply_le ψE (j a)
      · intro hdom
        have hdom' : ∀ a : A, ‖ψ a‖ ≤ ‖j a‖ := fun a => (hdom a).trans_eq (hnorm a).symm
        exact ⟨OMA.P_mo_361249.extendStarAlgHom hj ψ hdom',
          OMA.P_mo_361249.extendStarAlgHom_comp hj ψ hdom'⟩
    · intro ψ₁ ψ₂ h₁ h₂
      exact OMA.P_mo_361249.starAlgHom_eq_of_comp_eq hj (h₁.trans h₂.symm)
  · intro V _ _ _ f
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · rintro ⟨fE, hfE⟩
        refine ⟨‖fE‖, norm_nonneg fE, fun a => ?_⟩
        rw [← hfE a, ← hnorm a]
        exact fE.le_opNorm (j a)
      · rintro ⟨M, hM0, hM⟩
        have hM' : ∀ a : A, ‖f a‖ ≤ M * ‖j a‖ := fun a => by
          simpa only [hnorm a] using hM a
        obtain ⟨fE, hfE, _⟩ := OMA.P_mo_361249.extendLinearMap_exists hj f hM0 hM'
        exact ⟨fE, hfE⟩
    · intro M hM0 hM
      have hM' : ∀ a : A, ‖f a‖ ≤ M * ‖j a‖ := fun a => by
        simpa only [hnorm a] using hM a
      exact OMA.P_mo_361249.extendLinearMap_exists hj f hM0 hM'
    · intro f₁ f₂ h₁ h₂
      exact OMA.P_mo_361249.clm_eq_of_comp_eq hj fun a => (h₁ a).trans (h₂ a).symm
  · intro E' _ j' hj' hnorm'
    exact OMA.P_mo_361249.unique_iso_envelope hj hj' fun a => (hnorm' a).trans (hnorm a).symm
  · exact OMA.P_mo_361249.regularActions_spec (OMA.P_mo_361249.envSubalg Φ hΦ)
  · intro H _ _ _ K _ _ _ πE ρE
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro T
      exact OMA.P_mo_361249.intertwiner_iff hj πE ρE T
    · intro W hW
      exact OMA.P_mo_361249.invariantSubspace_iff hj πE W hW
    · intro W _ hinvA
      exact OMA.P_mo_361249.subrepresentation_exists_unique hj πE W hinvA
    · intro ξ
      exact OMA.P_mo_361249.closure_cyclic_orbit_eq hj πE ξ
    · intro ξ
      simp only [OMA.S_mo_361249.IsCyclicVector, denseRange_iff_closure_range]
      exact (OMA.P_mo_361249.closure_cyclic_orbit_eq hj πE ξ ▸ Iff.rfl)
    · exact OMA.P_mo_361249.essential_subspace_eq hj πE
    · intro ξ η
      exact OMA.P_mo_361249.matrixCoeff_spec hj πE ξ η
    · intro πE' ξ η
      exact OMA.P_mo_361249.matrixCoeff_eq_iff hj πE πE' ξ η
