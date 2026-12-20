import OMAStatements.S_mo_448650

open scoped TensorProduct InnerProductSpace ComplexOrder NNReal ENNReal
open OMA.S_mo_448650 OMA.S_mo_448650.AlgebraicQuantumGroup

namespace OMA.P_mo_448650

universe u

section BasicAlgebra

variable {A : Type u} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [StarModule ℂ A]

private lemma algMultiplier_ext {B : Type u} [NonUnitalRing B] [Module ℂ B]
    {m₁ m₂ : AlgMultiplier B} (h₁ : m₁.fst = m₂.fst) (h₂ : m₁.snd = m₂.snd) : m₁ = m₂ := by
  cases m₁; cases m₂; simp_all

private lemma mul_assoc_mult {B : Type u} [NonUnitalRing B] [Module ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    (m₁ m₂ m₃ : AlgMultiplier B) :
    AlgMultiplier.mul (AlgMultiplier.mul m₁ m₂) m₃ =
      AlgMultiplier.mul m₁ (AlgMultiplier.mul m₂ m₃) := rfl

private lemma isNonDegenerate_tensor (Q : AlgebraicQuantumGroup A) :
    IsNonDegenerate (A ⊗[ℂ] A) := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ A
  have hleft : ∀ x : A ⊗[ℂ] A, (∀ y : A ⊗[ℂ] A, x * y = 0) → x = 0 := by
    intro x hx
    let r := (b.tensorProduct b).repr x
    have hx_eq : x = ∑ p ∈ r.support, r p • (b p.1 ⊗ₜ[ℂ] b p.2) := by
      have hlin := (b.tensorProduct b).linearCombination_repr x
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
      rw [← hlin]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Module.Basis.tensorProduct_apply']
    apply (b.tensorProduct b).ext_elem
    rintro ⟨i, j⟩
    change r (i, j) = 0
    have hsum_zero : (∑ p ∈ r.support, if p.1 = i then r p • b p.2 else 0) = 0 := by
      apply Q.nonDegenerate.1
      intro d
      apply (b.ext_elem_iff).mpr
      intro k
      have hstep : (∑ p ∈ r.support, (r p * b.coord k (b p.2 * d)) • b p.1) = 0 := by
        apply Q.nonDegenerate.1
        intro c
        have h0 := congr_arg
          (fun z => (TensorProduct.rid ℂ A) ((LinearMap.lTensor A (b.coord k)) z))
          (hx (c ⊗ₜ[ℂ] d))
        simp only [map_zero] at h0
        rw [hx_eq, Finset.sum_mul, map_sum, map_sum] at h0
        rw [Finset.sum_mul]
        convert h0 using 1
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, map_smul,
          LinearMap.lTensor_tmul, TensorProduct.rid_tmul, smul_smul]
      have hci := congr_arg (b.coord i) hstep
      simp only [map_zero, map_sum, map_smul, smul_eq_mul] at hci
      rw [Finset.sum_mul, map_sum, map_zero, Finsupp.zero_apply]
      have hrewrite :
          ∑ p ∈ r.support, b.repr ((if p.1 = i then r p • b p.2 else 0) * d) k =
            ∑ p ∈ r.support, r p * b.coord k (b p.2 * d) * b.coord i (b p.1) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.1 = i
        · subst hp
          simp [Module.Basis.coord_apply, smul_mul_assoc, smul_eq_mul]
        · simp [hp, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne (Ne.symm hp)]
      rw [Finsupp.finsetSum_apply, hrewrite, hci]
    have hcj := congr_arg (b.coord j) hsum_zero
    simp only [map_zero, map_sum] at hcj
    have hsingle : (∑ p ∈ r.support, b.coord j (if p.1 = i then r p • b p.2 else 0)) = r (i, j) := by
      by_cases hmem : (i, j) ∈ r.support
      · rw [Finset.sum_eq_single (i, j)]
        · simp [Module.Basis.coord_apply]
        · intro p _ hne
          by_cases hp1 : p.1 = i
          · have hp2 : p.2 ≠ j := fun h => hne (Prod.ext hp1 h)
            simp [hp1, Module.Basis.coord_apply, Module.Basis.repr_self,
              Finsupp.single_eq_of_ne (Ne.symm hp2)]
          · simp [hp1]
        · intro hnot; exact absurd hmem hnot
      · rw [Finsupp.notMem_support_iff.mp hmem]
        apply Finset.sum_eq_zero
        intro p hp
        by_cases hp1 : p.1 = i
        · have hp2 : p.2 ≠ j := fun h => hmem (by
            have heq : p = (i, j) := Prod.ext hp1 h
            rwa [← heq])
          simp [hp1, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne (Ne.symm hp2)]
        · simp [hp1]
    rw [← hsingle, hcj]
  refine ⟨hleft, fun x hx => ?_⟩
  have hs : star x = 0 := hleft (star x) fun y => by
    have := congr_arg star (hx (star y))
    simpa [star_mul, star_star] using this
  simpa using congr_arg star hs

private lemma cancel_lTensor_mulRight {M : Type u} [AddCommGroup M] [Module ℂ M]
    (Q : AlgebraicQuantumGroup A) {w₁ w₂ : M ⊗[ℂ] A}
    (h : ∀ d : A, (LinearMap.lTensor M (LinearMap.mulRight ℂ d)) w₁ =
      (LinearMap.lTensor M (LinearMap.mulRight ℂ d)) w₂) : w₁ = w₂ := by
  classical
  let BM := Module.Basis.ofVectorSpace ℂ M
  let BA := Module.Basis.ofVectorSpace ℂ A
  set diff := w₁ - w₂
  apply sub_eq_zero.mp
  change diff = 0
  let r := (BM.tensorProduct BA).repr diff
  have hdiff_eq : diff = ∑ p ∈ r.support, r p • (BM p.1 ⊗ₜ[ℂ] BA p.2) := by
    have hlin := (BM.tensorProduct BA).linearCombination_repr diff
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
    rw [← hlin]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Module.Basis.tensorProduct_apply']
  apply (BM.tensorProduct BA).ext_elem
  rintro ⟨i, j⟩
  change r (i, j) = 0
  have hsum_zero : (∑ p ∈ r.support, if p.1 = i then r p • BA p.2 else 0) = 0 := by
    apply Q.nonDegenerate.1
    intro d
    have hd : (LinearMap.lTensor M (LinearMap.mulRight ℂ d)) diff = 0 := by
      simp only [diff, map_sub, h d, sub_self]
    have hci := congr_arg
      (fun t => (TensorProduct.lid ℂ A) ((LinearMap.rTensor A (BM.coord i)) t)) hd
    simp only [map_zero] at hci
    rw [hdiff_eq, map_sum, map_sum, map_sum] at hci
    rw [Finset.sum_mul]
    trans (∑ p ∈ r.support,
        (TensorProduct.lid ℂ A) ((LinearMap.rTensor A (BM.coord i))
          ((LinearMap.lTensor M (LinearMap.mulRight ℂ d)) (r p • (BM p.1 ⊗ₜ[ℂ] BA p.2)))))
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p.1 = i
      · subst hp
        simp [Module.Basis.coord_apply, smul_mul_assoc]
      · simp only [hp, ↓reduceIte, zero_mul, map_smul, LinearMap.lTensor_tmul,
          LinearMap.mulRight_apply, LinearMap.rTensor_tmul, Module.Basis.coord_apply,
          Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hp), TensorProduct.zero_tmul,
          map_zero, smul_zero]
    · exact hci
  have hcj := congr_arg (BA.coord j) hsum_zero
  simp only [map_zero, map_sum] at hcj
  have hsingle : (∑ p ∈ r.support, BA.coord j (if p.1 = i then r p • BA p.2 else 0)) = r (i, j) := by
    by_cases hmem : (i, j) ∈ r.support
    · rw [Finset.sum_eq_single (i, j)]
      · simp [Module.Basis.coord_apply]
      · intro p _ hne
        by_cases hp1 : p.1 = i
        · have hp2 : p.2 ≠ j := fun h => hne (Prod.ext hp1 h)
          simp [hp1, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne (Ne.symm hp2)]
        · simp [hp1]
      · intro hnot; exact absurd hmem hnot
    · rw [Finsupp.notMem_support_iff.mp hmem]
      apply Finset.sum_eq_zero
      intro p _
      by_cases hp1 : p.1 = i
      · have hp2 : p.2 ≠ j := fun h => hmem (by
          have heq : p = (i, j) := Prod.ext hp1 h
          rwa [← heq])
        simp [hp1, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne (Ne.symm hp2)]
      · simp [hp1]
  rw [← hsingle, hcj]

private lemma cancel_lTensor_mulLeft {M : Type u} [AddCommGroup M] [Module ℂ M]
    (Q : AlgebraicQuantumGroup A) {w₁ w₂ : M ⊗[ℂ] A}
    (h : ∀ d : A, (LinearMap.lTensor M (LinearMap.mulLeft ℂ d)) w₁ =
      (LinearMap.lTensor M (LinearMap.mulLeft ℂ d)) w₂) : w₁ = w₂ := by
  classical
  let BM := Module.Basis.ofVectorSpace ℂ M
  let BA := Module.Basis.ofVectorSpace ℂ A
  set diff := w₁ - w₂
  apply sub_eq_zero.mp
  change diff = 0
  let r := (BM.tensorProduct BA).repr diff
  have hdiff_eq : diff = ∑ p ∈ r.support, r p • (BM p.1 ⊗ₜ[ℂ] BA p.2) := by
    have hlin := (BM.tensorProduct BA).linearCombination_repr diff
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
    rw [← hlin]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Module.Basis.tensorProduct_apply']
  apply (BM.tensorProduct BA).ext_elem
  rintro ⟨i, j⟩
  change r (i, j) = 0
  have hsum_zero : (∑ p ∈ r.support, if p.1 = i then r p • BA p.2 else 0) = 0 := by
    apply Q.nonDegenerate.2
    intro d
    have hd : (LinearMap.lTensor M (LinearMap.mulLeft ℂ d)) diff = 0 := by
      simp only [diff, map_sub, h d, sub_self]
    have hci := congr_arg
      (fun t => (TensorProduct.lid ℂ A) ((LinearMap.rTensor A (BM.coord i)) t)) hd
    simp only [map_zero] at hci
    rw [hdiff_eq, map_sum, map_sum, map_sum] at hci
    rw [Finset.mul_sum]
    trans (∑ p ∈ r.support,
        (TensorProduct.lid ℂ A) ((LinearMap.rTensor A (BM.coord i))
          ((LinearMap.lTensor M (LinearMap.mulLeft ℂ d)) (r p • (BM p.1 ⊗ₜ[ℂ] BA p.2)))))
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p.1 = i
      · subst hp
        simp [Module.Basis.coord_apply, mul_smul_comm]
      · simp only [hp, ↓reduceIte, mul_zero, map_smul, LinearMap.lTensor_tmul,
          LinearMap.mulLeft_apply, LinearMap.rTensor_tmul, Module.Basis.coord_apply,
          Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hp), TensorProduct.zero_tmul,
          map_zero, smul_zero]
    · exact hci
  have hcj := congr_arg (BA.coord j) hsum_zero
  simp only [map_zero, map_sum] at hcj
  have hsingle : (∑ p ∈ r.support, BA.coord j (if p.1 = i then r p • BA p.2 else 0)) = r (i, j) := by
    by_cases hmem : (i, j) ∈ r.support
    · rw [Finset.sum_eq_single (i, j)]
      · simp [Module.Basis.coord_apply]
      · intro p _ hne
        by_cases hp1 : p.1 = i
        · have hp2 : p.2 ≠ j := fun h => hne (Prod.ext hp1 h)
          simp [hp1, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne (Ne.symm hp2)]
        · simp [hp1]
      · intro hnot; exact absurd hmem hnot
    · rw [Finsupp.notMem_support_iff.mp hmem]
      apply Finset.sum_eq_zero
      intro p _
      by_cases hp1 : p.1 = i
      · have hp2 : p.2 ≠ j := fun h => hmem (by
          have heq : p = (i, j) := Prod.ext hp1 h
          rwa [← heq])
        simp [hp1, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne (Ne.symm hp2)]
      · simp [hp1]
  rw [← hsingle, hcj]

private lemma cancel_rTensor_mulLeft {M : Type u} [AddCommGroup M] [Module ℂ M]
    (Q : AlgebraicQuantumGroup A) {w₁ w₂ : A ⊗[ℂ] M}
    (h : ∀ d : A, (LinearMap.rTensor M (LinearMap.mulLeft ℂ d)) w₁ =
      (LinearMap.rTensor M (LinearMap.mulLeft ℂ d)) w₂) : w₁ = w₂ := by
  apply (TensorProduct.comm ℂ A M).injective
  apply cancel_lTensor_mulLeft Q
  intro d
  have hcomm : ∀ w : A ⊗[ℂ] M,
      (LinearMap.lTensor M (LinearMap.mulLeft ℂ d)) (TensorProduct.comm ℂ A M w) =
        TensorProduct.comm ℂ A M ((LinearMap.rTensor M (LinearMap.mulLeft ℂ d)) w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a m => simp
    | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [hcomm, hcomm, h d]

private lemma cancel_rTensor_mulRight {M : Type u} [AddCommGroup M] [Module ℂ M]
    (Q : AlgebraicQuantumGroup A) {w₁ w₂ : A ⊗[ℂ] M}
    (h : ∀ d : A, (LinearMap.rTensor M (LinearMap.mulRight ℂ d)) w₁ =
      (LinearMap.rTensor M (LinearMap.mulRight ℂ d)) w₂) : w₁ = w₂ := by
  apply (TensorProduct.comm ℂ A M).injective
  apply cancel_lTensor_mulRight Q
  intro d
  have hcomm : ∀ w : A ⊗[ℂ] M,
      (LinearMap.lTensor M (LinearMap.mulRight ℂ d)) (TensorProduct.comm ℂ A M w) =
        TensorProduct.comm ℂ A M ((LinearMap.rTensor M (LinearMap.mulRight ℂ d)) w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a m => simp
    | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [hcomm, hcomm, h d]

private lemma lTensor_equiv_apply {B C M : Type u} [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup M] [Module ℂ M]
    (e : B ≃ₗ[ℂ] C) (w : M ⊗[ℂ] B) :
    e.lTensor M w = LinearMap.lTensor M e.toLinearMap w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul m b => simp
  | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]

private lemma rTensor_equiv_apply {B C M : Type u} [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup M] [Module ℂ M]
    (e : B ≃ₗ[ℂ] C) (w : B ⊗[ℂ] M) :
    e.rTensor M w = LinearMap.rTensor M e.toLinearMap w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul b m => simp
  | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]

private lemma lTensor_equiv_symm_apply {B C M : Type u} [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup M] [Module ℂ M]
    (e : B ≃ₗ[ℂ] C) (w : M ⊗[ℂ] C) :
    (e.lTensor M).symm w = LinearMap.lTensor M e.symm.toLinearMap w := by
  apply (e.lTensor M).injective
  rw [LinearEquiv.apply_symm_apply, lTensor_equiv_apply, ← LinearMap.comp_apply,
    ← LinearMap.lTensor_comp]
  have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
    apply LinearMap.ext; intro c; simp
  rw [hcomp, LinearMap.lTensor_id, LinearMap.id_apply]

private lemma rTensor_equiv_symm_apply {B C M : Type u} [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup M] [Module ℂ M]
    (e : B ≃ₗ[ℂ] C) (w : C ⊗[ℂ] M) :
    (e.rTensor M).symm w = LinearMap.rTensor M e.symm.toLinearMap w := by
  apply (e.rTensor M).injective
  rw [LinearEquiv.apply_symm_apply, rTensor_equiv_apply, ← LinearMap.comp_apply,
    ← LinearMap.rTensor_comp]
  have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
    apply LinearMap.ext; intro c; simp
  rw [hcomp, LinearMap.rTensor_id, LinearMap.id_apply]

private lemma ofAlg_injective {B : Type u} [NonUnitalRing B] [Module ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    (hnd : IsNonDegenerate B) {x y : B}
    (h : AlgMultiplier.ofAlg x = AlgMultiplier.ofAlg y) : x = y := by
  apply sub_eq_zero.mp
  apply hnd.1
  intro z
  have hz := congr_arg (fun m : AlgMultiplier B => m.fst z) h
  change x * z = y * z at hz
  rw [sub_mul, hz, sub_self]

private lemma mul_ofAlg {B : Type u} [NonUnitalRing B] [Module ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    (hnd : IsNonDegenerate B) (m : AlgMultiplier B) (z : B) :
    AlgMultiplier.mul m (AlgMultiplier.ofAlg z) = AlgMultiplier.ofAlg (m.fst z) := by
  apply algMultiplier_ext
  · apply LinearMap.ext; intro w
    change m.fst (z * w) = m.fst z * w
    apply sub_eq_zero.mp
    apply hnd.2
    intro u
    rw [mul_sub, ← m.central u (z * w), ← mul_assoc, m.central u z, mul_assoc, sub_self]
  · apply LinearMap.ext; intro w
    change m.snd w * z = w * m.fst z
    exact m.central w z

private lemma ofAlg_mul_right {B : Type u} [NonUnitalRing B] [Module ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    (hnd : IsNonDegenerate B) (z : B) (m : AlgMultiplier B) :
    AlgMultiplier.mul (AlgMultiplier.ofAlg z) m = AlgMultiplier.ofAlg (m.snd z) := by
  apply algMultiplier_ext
  · apply LinearMap.ext; intro w
    change z * m.fst w = m.snd z * w
    exact (m.central z w).symm
  · apply LinearMap.ext; intro w
    change m.snd (w * z) = w * m.snd z
    apply sub_eq_zero.mp
    apply hnd.1
    intro v
    rw [sub_mul, m.central (w * z) v, mul_assoc, ← m.central z v, ← mul_assoc, sub_self]

private lemma ofAlg_mul {B : Type u} [NonUnitalRing B] [Module ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    (hnd : IsNonDegenerate B) (x y : B) :
    AlgMultiplier.ofAlg (x * y) =
      AlgMultiplier.mul (AlgMultiplier.ofAlg x) (AlgMultiplier.ofAlg y) :=
  (mul_ofAlg hnd (AlgMultiplier.ofAlg x) y).symm

private lemma ofAlg_star {B : Type u} [NonUnitalRing B] [Module ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarRing B] [StarModule ℂ B] (x : B) :
    AlgMultiplier.ofAlg (star x) = AlgMultiplier.star (AlgMultiplier.ofAlg x) := by
  apply algMultiplier_ext
  · apply LinearMap.ext; intro w; change star x * w = star (star w * x); rw [star_mul, star_star]
  · apply LinearMap.ext; intro w; change w * star x = star (x * star w); rw [star_mul, star_star]

private lemma star_mul_mult {B : Type u} [NonUnitalRing B] [Module ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarRing B] [StarModule ℂ B]
    (m₁ m₂ : AlgMultiplier B) :
    AlgMultiplier.star (AlgMultiplier.mul m₁ m₂) =
      AlgMultiplier.mul (AlgMultiplier.star m₂) (AlgMultiplier.star m₁) := by
  apply algMultiplier_ext
  · apply LinearMap.ext; intro w
    change star (m₂.snd (m₁.snd (star w))) = star (m₂.snd (star (star (m₁.snd (star w)))))
    rw [star_star]
  · apply LinearMap.ext; intro w
    change star (m₁.fst (m₂.fst (star w))) = star (m₁.fst (star (star (m₂.fst (star w)))))
    rw [star_star]

private lemma star_oneTensorMul (b : A) :
    AlgMultiplier.star (AlgMultiplier.oneTensorMul b) = AlgMultiplier.oneTensorMul (star b) := by
  apply algMultiplier_ext
  · apply TensorProduct.ext'; intro x y
    change star (star x ⊗ₜ[ℂ] (star y * b)) = x ⊗ₜ[ℂ] (star b * y)
    rw [TensorProduct.star_tmul, star_star, star_mul, star_star]
  · apply TensorProduct.ext'; intro x y
    change star (star x ⊗ₜ[ℂ] (b * star y)) = x ⊗ₜ[ℂ] (y * star b)
    rw [TensorProduct.star_tmul, star_star, star_mul, star_star]

private lemma star_tensorOneMul (a : A) :
    AlgMultiplier.star (AlgMultiplier.tensorOneMul a) = AlgMultiplier.tensorOneMul (star a) := by
  apply algMultiplier_ext
  · apply TensorProduct.ext'; intro x y
    change star ((star x * a) ⊗ₜ[ℂ] star y) = (star a * x) ⊗ₜ[ℂ] y
    rw [TensorProduct.star_tmul, star_star, star_mul, star_star]
  · apply TensorProduct.ext'; intro x y
    change star ((a * star x) ⊗ₜ[ℂ] star y) = (x * star a) ⊗ₜ[ℂ] y
    rw [TensorProduct.star_tmul, star_star, star_mul, star_star]

private lemma oneTensorMul_mul (b c : A) :
    AlgMultiplier.mul (AlgMultiplier.oneTensorMul b) (AlgMultiplier.oneTensorMul c) =
      AlgMultiplier.oneTensorMul (b * c) := by
  apply algMultiplier_ext
  · apply TensorProduct.ext'; intro x y
    simp [AlgMultiplier.mul, AlgMultiplier.oneTensorMul, mul_assoc]
  · apply TensorProduct.ext'; intro x y
    simp [AlgMultiplier.mul, AlgMultiplier.oneTensorMul, mul_assoc]

private lemma tensorOneMul_mul (a b : A) :
    AlgMultiplier.mul (AlgMultiplier.tensorOneMul a) (AlgMultiplier.tensorOneMul b) =
      AlgMultiplier.tensorOneMul (a * b) := by
  apply algMultiplier_ext
  · apply TensorProduct.ext'; intro x y
    simp [AlgMultiplier.mul, AlgMultiplier.tensorOneMul, mul_assoc]
  · apply TensorProduct.ext'; intro x y
    simp [AlgMultiplier.mul, AlgMultiplier.tensorOneMul, mul_assoc]

private lemma tensorOneMul_comm_oneTensorMul (a b : A) :
    AlgMultiplier.mul (AlgMultiplier.tensorOneMul a) (AlgMultiplier.oneTensorMul b) =
      AlgMultiplier.ofAlg (a ⊗ₜ[ℂ] b) := by
  apply algMultiplier_ext
  · apply TensorProduct.ext'; intro x y
    simp [AlgMultiplier.mul, AlgMultiplier.tensorOneMul, AlgMultiplier.oneTensorMul,
      AlgMultiplier.ofAlg, Algebra.TensorProduct.tmul_mul_tmul]
  · apply TensorProduct.ext'; intro x y
    simp [AlgMultiplier.mul, AlgMultiplier.tensorOneMul, AlgMultiplier.oneTensorMul,
      AlgMultiplier.ofAlg, Algebra.TensorProduct.tmul_mul_tmul]

private lemma oneTensorMul_comm_tensorOneMul (a b : A) :
    AlgMultiplier.mul (AlgMultiplier.oneTensorMul b) (AlgMultiplier.tensorOneMul a) =
      AlgMultiplier.ofAlg (a ⊗ₜ[ℂ] b) := by
  apply algMultiplier_ext
  · apply TensorProduct.ext'; intro x y
    simp [AlgMultiplier.mul, AlgMultiplier.tensorOneMul, AlgMultiplier.oneTensorMul,
      AlgMultiplier.ofAlg, Algebra.TensorProduct.tmul_mul_tmul]
  · apply TensorProduct.ext'; intro x y
    simp [AlgMultiplier.mul, AlgMultiplier.tensorOneMul, AlgMultiplier.oneTensorMul,
      AlgMultiplier.ofAlg, Algebra.TensorProduct.tmul_mul_tmul]

private lemma oneTensorMul_snd_T2_eq_tensorOneMul_fst_T1 (Q : AlgebraicQuantumGroup A)
    (x p q : A) :
    (AlgMultiplier.oneTensorMul q).snd (Q.T2 (x ⊗ₜ[ℂ] p)) =
      (AlgMultiplier.tensorOneMul x).fst (Q.T1 (p ⊗ₜ[ℂ] q)) := by
  apply ofAlg_injective (isNonDegenerate_tensor Q)
  rw [← ofAlg_mul_right (isNonDegenerate_tensor Q), ← mul_ofAlg (isNonDegenerate_tensor Q),
    Q.T2_spec, Q.T1_spec, mul_assoc_mult]

private lemma T1_mul_left (Q : AlgebraicQuantumGroup A) (z p q : A) :
    Q.T1 ((z * p) ⊗ₜ[ℂ] q) = (Q.comul z).fst (Q.T1 (p ⊗ₜ[ℂ] q)) := by
  apply ofAlg_injective (isNonDegenerate_tensor Q)
  rw [← mul_ofAlg (isNonDegenerate_tensor Q), Q.T1_spec, Q.T1_spec, Q.comul_mul, mul_assoc_mult]

private lemma T2_mul_right (Q : AlgebraicQuantumGroup A) (r s z : A) :
    Q.T2 (r ⊗ₜ[ℂ] (s * z)) = (Q.comul z).snd (Q.T2 (r ⊗ₜ[ℂ] s)) := by
  apply ofAlg_injective (isNonDegenerate_tensor Q)
  rw [← ofAlg_mul_right (isNonDegenerate_tensor Q), Q.T2_spec, Q.T2_spec, Q.comul_mul,
    mul_assoc_mult]

private lemma T1_mul_right (Q : AlgebraicQuantumGroup A) (a b c : A) :
    Q.T1 (a ⊗ₜ[ℂ] (b * c)) = (AlgMultiplier.oneTensorMul c).snd (Q.T1 (a ⊗ₜ[ℂ] b)) := by
  apply ofAlg_injective (isNonDegenerate_tensor Q)
  rw [← ofAlg_mul_right (isNonDegenerate_tensor Q), Q.T1_spec, Q.T1_spec, mul_assoc_mult,
    oneTensorMul_mul]

private lemma T2_mul_left (Q : AlgebraicQuantumGroup A) (c a b : A) :
    Q.T2 ((c * a) ⊗ₜ[ℂ] b) = (AlgMultiplier.tensorOneMul c).fst (Q.T2 (a ⊗ₜ[ℂ] b)) := by
  apply ofAlg_injective (isNonDegenerate_tensor Q)
  rw [← mul_ofAlg (isNonDegenerate_tensor Q), Q.T2_spec, Q.T2_spec, ← mul_assoc_mult,
    tensorOneMul_mul]

/-- The canonical bijection `T3(a ⊗ b) = Δ(a)(b ⊗ 1) = ( (b* ⊗ 1) Δ(a*) )*`. -/
private noncomputable def T3 (Q : AlgebraicQuantumGroup A) :
    (A ⊗[ℂ] A) ≃ₗ[ℂ] (A ⊗[ℂ] A) :=
  ((TensorProduct.comm ℂ A A).trans
    ((starLinearEquiv ℂ (A := A ⊗[ℂ] A)).trans
      (Q.T2.trans (starLinearEquiv ℂ (A := A ⊗[ℂ] A)))))

/-- The canonical bijection `T4(b ⊗ a) = (1 ⊗ b) Δ(a) = ( Δ(a*)(1 ⊗ b*) )*`. -/
private noncomputable def T4 (Q : AlgebraicQuantumGroup A) :
    (A ⊗[ℂ] A) ≃ₗ[ℂ] (A ⊗[ℂ] A) :=
  ((TensorProduct.comm ℂ A A).trans
    ((starLinearEquiv ℂ (A := A ⊗[ℂ] A)).trans
      (Q.T1.trans (starLinearEquiv ℂ (A := A ⊗[ℂ] A)))))

private lemma T3_tmul (Q : AlgebraicQuantumGroup A) (a b : A) :
    T3 Q (a ⊗ₜ[ℂ] b) = star (Q.T2 (star b ⊗ₜ[ℂ] star a)) := rfl

private lemma T4_tmul (Q : AlgebraicQuantumGroup A) (b a : A) :
    T4 Q (b ⊗ₜ[ℂ] a) = star (Q.T1 (star a ⊗ₜ[ℂ] star b)) := rfl

private lemma T3_spec (Q : AlgebraicQuantumGroup A) (a b : A) :
    AlgMultiplier.ofAlg (T3 Q (a ⊗ₜ[ℂ] b)) =
      AlgMultiplier.mul (Q.comul a) (AlgMultiplier.tensorOneMul b) := by
  rw [T3_tmul, ofAlg_star, Q.T2_spec, star_mul_mult, star_tensorOneMul, ← Q.comul_star,
    star_star, star_star]

private lemma T4_spec (Q : AlgebraicQuantumGroup A) (b a : A) :
    AlgMultiplier.ofAlg (T4 Q (b ⊗ₜ[ℂ] a)) =
      AlgMultiplier.mul (AlgMultiplier.oneTensorMul b) (Q.comul a) := by
  rw [T4_tmul, ofAlg_star, Q.T1_spec, star_mul_mult, star_oneTensorMul, ← Q.comul_star,
    star_star, star_star]

private lemma oneTensorMul_fst_T1_eq_oneTensorMul_snd_T4 (Q : AlgebraicQuantumGroup A)
    (c a d : A) :
    (AlgMultiplier.oneTensorMul c).fst (Q.T1 (a ⊗ₜ[ℂ] d)) =
      (AlgMultiplier.oneTensorMul d).snd (T4 Q (c ⊗ₜ[ℂ] a)) := by
  apply ofAlg_injective (isNonDegenerate_tensor Q)
  rw [← mul_ofAlg (isNonDegenerate_tensor Q), ← ofAlg_mul_right (isNonDegenerate_tensor Q),
    Q.T1_spec, T4_spec, mul_assoc_mult]

private lemma tensorOneMul_snd_T2_eq_tensorOneMul_fst_T3 (Q : AlgebraicQuantumGroup A)
    (c a d : A) :
    (AlgMultiplier.tensorOneMul d).snd (Q.T2 (c ⊗ₜ[ℂ] a)) =
      (AlgMultiplier.tensorOneMul c).fst (T3 Q (a ⊗ₜ[ℂ] d)) := by
  apply ofAlg_injective (isNonDegenerate_tensor Q)
  rw [← ofAlg_mul_right (isNonDegenerate_tensor Q), ← mul_ofAlg (isNonDegenerate_tensor Q),
    Q.T2_spec, T3_spec, mul_assoc_mult]

private lemma oneTensorMul_fst_T3_eq_tensorOneMul_snd_T4 (Q : AlgebraicQuantumGroup A)
    (c w a : A) :
    (AlgMultiplier.oneTensorMul c).fst (T3 Q (w ⊗ₜ[ℂ] a)) =
      (AlgMultiplier.tensorOneMul a).snd (T4 Q (c ⊗ₜ[ℂ] w)) := by
  apply ofAlg_injective (isNonDegenerate_tensor Q)
  rw [← mul_ofAlg (isNonDegenerate_tensor Q), ← ofAlg_mul_right (isNonDegenerate_tensor Q),
    T3_spec, T4_spec, mul_assoc_mult]

private lemma T1_symm_mul_left_cancel (Q : AlgebraicQuantumGroup A) (w : A ⊗[ℂ] A) (x : A) :
    (AlgMultiplier.oneTensorMul x).snd (Q.T1.symm w) =
      Q.T1.symm ((AlgMultiplier.oneTensorMul x).snd w) := by
  apply Q.T1.injective
  rw [LinearEquiv.apply_symm_apply]
  have h : ∀ u : A ⊗[ℂ] A,
      Q.T1 ((AlgMultiplier.oneTensorMul x).snd u) = (AlgMultiplier.oneTensorMul x).snd (Q.T1 u) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change Q.T1 (a ⊗ₜ[ℂ] (b * x)) = _
      exact T1_mul_right Q a b x
    | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [h, LinearEquiv.apply_symm_apply]

private lemma T2_symm_mul_left_cancel (Q : AlgebraicQuantumGroup A) (w : A ⊗[ℂ] A) (x : A) :
    (AlgMultiplier.tensorOneMul x).fst (Q.T2.symm w) =
      Q.T2.symm ((AlgMultiplier.tensorOneMul x).fst w) := by
  apply Q.T2.injective
  rw [LinearEquiv.apply_symm_apply]
  have h : ∀ u : A ⊗[ℂ] A,
      Q.T2 ((AlgMultiplier.tensorOneMul x).fst u) = (AlgMultiplier.tensorOneMul x).fst (Q.T2 u) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change Q.T2 ((x * a) ⊗ₜ[ℂ] b) = _
      exact T2_mul_left Q x a b
    | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [h, LinearEquiv.apply_symm_apply]

end BasicAlgebra

section CounitAntipode

variable {A : Type u} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [StarModule ℂ A]

private noncomputable def T2r (Q : AlgebraicQuantumGroup A) :
    ((A ⊗[ℂ] A) ⊗[ℂ] A) ≃ₗ[ℂ] ((A ⊗[ℂ] A) ⊗[ℂ] A) :=
  Q.T2.rTensor A

private noncomputable def T1l (Q : AlgebraicQuantumGroup A) :
    ((A ⊗[ℂ] A) ⊗[ℂ] A) ≃ₗ[ℂ] ((A ⊗[ℂ] A) ⊗[ℂ] A) :=
  (TensorProduct.assoc ℂ A A A).trans
    ((Q.T1.lTensor A).trans (TensorProduct.assoc ℂ A A A).symm)

private lemma coassoc_equiv (Q : AlgebraicQuantumGroup A) (w : (A ⊗[ℂ] A) ⊗[ℂ] A) :
    T2r Q (T1l Q w) = T1l Q (T2r Q w) := by
  have h : (T2r Q).toLinearMap.comp (T1l Q).toLinearMap =
      (T1l Q).toLinearMap.comp (T2r Q).toLinearMap := by
    apply TensorProduct.ext_threefold
    intro a b c
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, T2r, T1l,
      LinearEquiv.trans_apply, TensorProduct.assoc_tmul, LinearEquiv.lTensor_tmul,
      LinearEquiv.rTensor_tmul, rTensor_equiv_apply, lTensor_equiv_apply]
    exact Q.coassoc a b c
  exact LinearMap.congr_fun h w

private lemma coassoc_T1l_symm_T2r (Q : AlgebraicQuantumGroup A) (w : (A ⊗[ℂ] A) ⊗[ℂ] A) :
    (T1l Q).symm (T2r Q w) = T2r Q ((T1l Q).symm w) := by
  apply (T1l Q).injective
  rw [LinearEquiv.apply_symm_apply, ← coassoc_equiv, LinearEquiv.apply_symm_apply]

private lemma coassoc_T2r_symm_T1l (Q : AlgebraicQuantumGroup A) (w : (A ⊗[ℂ] A) ⊗[ℂ] A) :
    (T2r Q).symm (T1l Q w) = T1l Q ((T2r Q).symm w) := by
  apply (T2r Q).injective
  rw [LinearEquiv.apply_symm_apply, coassoc_equiv, LinearEquiv.apply_symm_apply]

private lemma coassoc_symm_comm (Q : AlgebraicQuantumGroup A) (w : (A ⊗[ℂ] A) ⊗[ℂ] A) :
    (T1l Q).symm ((T2r Q).symm w) = (T2r Q).symm ((T1l Q).symm w) := by
  apply (T2r Q).injective
  rw [LinearEquiv.apply_symm_apply, ← coassoc_T1l_symm_T2r, LinearEquiv.apply_symm_apply]

private noncomputable def E1 (Q : AlgebraicQuantumGroup A) : (A ⊗[ℂ] A) →ₗ[ℂ] A :=
  (LinearMap.mul' ℂ A).comp Q.T1.symm.toLinearMap

private noncomputable def E2 (Q : AlgebraicQuantumGroup A) : (A ⊗[ℂ] A) →ₗ[ℂ] A :=
  (LinearMap.mul' ℂ A).comp Q.T2.symm.toLinearMap

private lemma mul_lTensor_assoc_eq_oneTensorMul_snd (w : A ⊗[ℂ] A) (q : A) :
    (LinearMap.lTensor A (LinearMap.mul' ℂ A)) (TensorProduct.assoc ℂ A A A (w ⊗ₜ[ℂ] q)) =
      (AlgMultiplier.oneTensorMul q).snd w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [AlgMultiplier.oneTensorMul]
  | add w₁ w₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]

private lemma mul_rTensor_assoc_symm_eq_tensorOneMul_fst (p : A) (w : A ⊗[ℂ] A) :
    (LinearMap.rTensor A (LinearMap.mul' ℂ A)) ((TensorProduct.assoc ℂ A A A).symm (p ⊗ₜ[ℂ] w)) =
      (AlgMultiplier.tensorOneMul p).fst w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [AlgMultiplier.tensorOneMul]
  | add w₁ w₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]

private lemma E1_key (Q : AlgebraicQuantumGroup A) (x y z : A) :
    (LinearMap.lTensor A (E1 Q)) (TensorProduct.assoc ℂ A A A (Q.T2 (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) =
      (x * y) ⊗ₜ[ℂ] z := by
  have h := congr_arg
    (fun t => (LinearMap.lTensor A (LinearMap.mul' ℂ A)) (TensorProduct.assoc ℂ A A A t))
    (coassoc_T1l_symm_T2r Q ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z))
  have hlhs : (LinearMap.lTensor A (LinearMap.mul' ℂ A))
      (TensorProduct.assoc ℂ A A A ((T1l Q).symm (T2r Q ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)))) =
      (LinearMap.lTensor A (E1 Q)) (TensorProduct.assoc ℂ A A A (Q.T2 (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) := by
    simp only [T1l, T2r, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
      LinearEquiv.rTensor_tmul, LinearEquiv.apply_symm_apply, lTensor_equiv_symm_apply]
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    rfl
  rw [hlhs] at h
  rw [h]
  obtain ⟨n, ps, qs, hpq⟩ := TensorProduct.exists_sum_tmul_eq (Q.T1.symm (y ⊗ₜ[ℂ] z))
  have hT1l : (T1l Q).symm ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) = ∑ i : Fin n, (x ⊗ₜ[ℂ] ps i) ⊗ₜ[ℂ] qs i := by
    simp only [T1l, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
      TensorProduct.assoc_tmul]
    change (TensorProduct.assoc ℂ A A A).symm (x ⊗ₜ[ℂ] Q.T1.symm (y ⊗ₜ[ℂ] z)) = _
    rw [hpq, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => rfl
  rw [hT1l, map_sum, map_sum, map_sum]
  have hterm : ∀ i : Fin n,
      (LinearMap.lTensor A (LinearMap.mul' ℂ A))
        (TensorProduct.assoc ℂ A A A (T2r Q ((x ⊗ₜ[ℂ] ps i) ⊗ₜ[ℂ] qs i))) =
        (AlgMultiplier.tensorOneMul x).fst (Q.T1 (ps i ⊗ₜ[ℂ] qs i)) := by
    intro i
    change (LinearMap.lTensor A (LinearMap.mul' ℂ A))
      (TensorProduct.assoc ℂ A A A (Q.T2 (x ⊗ₜ[ℂ] ps i) ⊗ₜ[ℂ] qs i)) = _
    rw [mul_lTensor_assoc_eq_oneTensorMul_snd, oneTensorMul_snd_T2_eq_tensorOneMul_fst_T1]
  simp_rw [hterm]
  rw [← map_sum, ← map_sum, ← hpq, LinearEquiv.apply_symm_apply]
  simp [AlgMultiplier.tensorOneMul]

private lemma E2_key (Q : AlgebraicQuantumGroup A) (x y z : A) :
    (LinearMap.rTensor A (E2 Q)) ((TensorProduct.assoc ℂ A A A).symm (x ⊗ₜ[ℂ] Q.T1 (y ⊗ₜ[ℂ] z))) =
      x ⊗ₜ[ℂ] (y * z) := by
  have h := congr_arg (LinearMap.rTensor A (LinearMap.mul' ℂ A))
    (coassoc_T2r_symm_T1l Q ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z))
  have hlhs : (LinearMap.rTensor A (LinearMap.mul' ℂ A))
      ((T2r Q).symm (T1l Q ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z))) =
      (LinearMap.rTensor A (E2 Q))
        ((TensorProduct.assoc ℂ A A A).symm (x ⊗ₜ[ℂ] Q.T1 (y ⊗ₜ[ℂ] z))) := by
    simp only [T1l, T2r, LinearEquiv.trans_apply, TensorProduct.assoc_tmul,
      LinearEquiv.lTensor_tmul, rTensor_equiv_symm_apply]
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    rfl
  rw [hlhs] at h
  rw [h]
  obtain ⟨n, ps, qs, hpq⟩ := TensorProduct.exists_sum_tmul_eq (Q.T2.symm (x ⊗ₜ[ℂ] y))
  have hT2r : (T2r Q).symm ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) = ∑ i : Fin n, (ps i ⊗ₜ[ℂ] qs i) ⊗ₜ[ℂ] z := by
    change Q.T2.symm (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z = _
    rw [hpq, TensorProduct.sum_tmul]
  rw [hT2r, map_sum, map_sum]
  have hterm : ∀ i : Fin n,
      (LinearMap.rTensor A (LinearMap.mul' ℂ A)) (T1l Q ((ps i ⊗ₜ[ℂ] qs i) ⊗ₜ[ℂ] z)) =
        (AlgMultiplier.oneTensorMul z).snd (Q.T2 (ps i ⊗ₜ[ℂ] qs i)) := by
    intro i
    change (LinearMap.rTensor A (LinearMap.mul' ℂ A))
      ((TensorProduct.assoc ℂ A A A).symm (ps i ⊗ₜ[ℂ] Q.T1 (qs i ⊗ₜ[ℂ] z))) = _
    rw [mul_rTensor_assoc_symm_eq_tensorOneMul_fst, ← oneTensorMul_snd_T2_eq_tensorOneMul_fst_T1]
  simp_rw [hterm]
  rw [← map_sum, ← map_sum, ← hpq, LinearEquiv.apply_symm_apply]
  simp [AlgMultiplier.oneTensorMul]

private lemma exists_rightIntegral_eq_one (Q : AlgebraicQuantumGroup A) :
    ∃ u : A, Q.rightIntegral u = 1 := by
  have hne : ∃ u₀ : A, Q.rightIntegral u₀ ≠ 0 := by
    by_contra h
    exact Q.rightIntegral_ne_zero (LinearMap.ext fun u => not_not.mp fun hu => h ⟨u, hu⟩)
  obtain ⟨u₀, hu₀⟩ := hne
  exact ⟨(Q.rightIntegral u₀)⁻¹ • u₀, by simp [hu₀]⟩

private lemma exists_leftIntegral_eq_one (Q : AlgebraicQuantumGroup A) :
    ∃ u : A, Q.leftIntegral u = 1 := by
  have hne : ∃ u₀ : A, Q.leftIntegral u₀ ≠ 0 := by
    by_contra h
    exact Q.leftIntegral_ne_zero (LinearMap.ext fun u => not_not.mp fun hu => h ⟨u, hu⟩)
  obtain ⟨u₀, hu₀⟩ := hne
  exact ⟨(Q.leftIntegral u₀)⁻¹ • u₀, by simp [hu₀]⟩

/-- The counit `ε : A →ₗ[ℂ] ℂ` of the algebraic quantum group `Q`. -/
private noncomputable def counit (Q : AlgebraicQuantumGroup A) : A →ₗ[ℂ] ℂ :=
  let u₀ := (exists_rightIntegral_eq_one Q).choose
  Q.rightIntegral.comp ((E2 Q).comp (TensorProduct.mk ℂ A A u₀))

private lemma E1_eq_counit_smul (Q : AlgebraicQuantumGroup A) (a z : A) :
    E1 Q (a ⊗ₜ[ℂ] z) = counit Q a • z := by
  set u₀ := (exists_rightIntegral_eq_one Q).choose
  have hu₀ : Q.rightIntegral u₀ = 1 := (exists_rightIntegral_eq_one Q).choose_spec
  obtain ⟨n, xs, ys, hxy⟩ := TensorProduct.exists_sum_tmul_eq (Q.T2.symm (u₀ ⊗ₜ[ℂ] a))
  have hT2 : ∑ i : Fin n, Q.T2 (xs i ⊗ₜ[ℂ] ys i) = u₀ ⊗ₜ[ℂ] a := by
    rw [← map_sum, ← hxy, LinearEquiv.apply_symm_apply]
  have hsum : (LinearMap.lTensor A (E1 Q))
      (TensorProduct.assoc ℂ A A A ((u₀ ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] z)) =
      (∑ i : Fin n, xs i * ys i) ⊗ₜ[ℂ] z := by
    rw [← hT2, TensorProduct.sum_tmul, map_sum, map_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => E1_key Q (xs i) (ys i) z
  have hres := congr_arg
    (fun t => (TensorProduct.lid ℂ A) ((LinearMap.rTensor A Q.rightIntegral) t)) hsum
  have hlhs : (TensorProduct.lid ℂ A) ((LinearMap.rTensor A Q.rightIntegral)
      ((LinearMap.lTensor A (E1 Q)) (TensorProduct.assoc ℂ A A A ((u₀ ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] z)))) =
      E1 Q (a ⊗ₜ[ℂ] z) := by
    simp [hu₀]
  rw [hlhs] at hres
  rw [hres]
  have hE2 : ∑ i : Fin n, xs i * ys i = E2 Q (u₀ ⊗ₜ[ℂ] a) := by
    change _ = (LinearMap.mul' ℂ A) (Q.T2.symm (u₀ ⊗ₜ[ℂ] a))
    rw [hxy, map_sum]
    rfl
  rw [hE2]
  simp only [counit, LinearMap.comp_apply, TensorProduct.mk_apply, TensorProduct.lid_tmul,
    LinearMap.rTensor_tmul, u₀]

private lemma E2_eq_counit_smul (Q : AlgebraicQuantumGroup A) (x a : A) :
    E2 Q (x ⊗ₜ[ℂ] a) = counit Q a • x := by
  set u₀ := (exists_rightIntegral_eq_one Q).choose
  have hu₀ : Q.rightIntegral u₀ = 1 := (exists_rightIntegral_eq_one Q).choose_spec
  obtain ⟨n, ys, zs, hyz⟩ := TensorProduct.exists_sum_tmul_eq (Q.T1.symm (a ⊗ₜ[ℂ] u₀))
  have hT1 : ∑ i : Fin n, Q.T1 (ys i ⊗ₜ[ℂ] zs i) = a ⊗ₜ[ℂ] u₀ := by
    rw [← map_sum, ← hyz, LinearEquiv.apply_symm_apply]
  have hsum : (LinearMap.rTensor A (E2 Q))
      ((TensorProduct.assoc ℂ A A A).symm (x ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] u₀))) =
      x ⊗ₜ[ℂ] (∑ i : Fin n, ys i * zs i) := by
    rw [← hT1, TensorProduct.tmul_sum, map_sum, map_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => E2_key Q x (ys i) (zs i)
  have hres := congr_arg
    (fun t => (TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.rightIntegral) t)) hsum
  have hlhs : (TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.rightIntegral)
      ((LinearMap.rTensor A (E2 Q)) ((TensorProduct.assoc ℂ A A A).symm (x ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] u₀))))) =
      E2 Q (x ⊗ₜ[ℂ] a) := by
    simp [hu₀]
  rw [hlhs] at hres
  rw [hres]
  have hE1 : ∑ i : Fin n, ys i * zs i = E1 Q (a ⊗ₜ[ℂ] u₀) := by
    change _ = (LinearMap.mul' ℂ A) (Q.T1.symm (a ⊗ₜ[ℂ] u₀))
    rw [hyz, map_sum]
    rfl
  rw [hE1, E1_eq_counit_smul]
  simp [hu₀]

private lemma counit_T2 (Q : AlgebraicQuantumGroup A) (x y : A) :
    (TensorProduct.rid ℂ A) ((LinearMap.lTensor A (counit Q)) (Q.T2 (x ⊗ₜ[ℂ] y))) = x * y := by
  set u₀ := (exists_rightIntegral_eq_one Q).choose
  have hu₀ : Q.rightIntegral u₀ = 1 := (exists_rightIntegral_eq_one Q).choose_spec
  have h := E1_key Q x y u₀
  have hmap : ∀ w : A ⊗[ℂ] A,
      (LinearMap.lTensor A (E1 Q)) (TensorProduct.assoc ℂ A A A (w ⊗ₜ[ℂ] u₀)) =
        ((TensorProduct.rid ℂ A) ((LinearMap.lTensor A (counit Q)) w)) ⊗ₜ[ℂ] u₀ := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, E1_eq_counit_smul,
        TensorProduct.rid_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add w₁ w₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
  rw [hmap] at h
  have hres := congr_arg
    (fun t => (TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.rightIntegral) t)) h
  simpa [hu₀] using hres

private lemma counit_T1 (Q : AlgebraicQuantumGroup A) (y z : A) :
    (TensorProduct.lid ℂ A) ((LinearMap.rTensor A (counit Q)) (Q.T1 (y ⊗ₜ[ℂ] z))) = y * z := by
  set u₀ := (exists_rightIntegral_eq_one Q).choose
  have hu₀ : Q.rightIntegral u₀ = 1 := (exists_rightIntegral_eq_one Q).choose_spec
  have h := E2_key Q u₀ y z
  have hmap : ∀ w : A ⊗[ℂ] A,
      (LinearMap.rTensor A (E2 Q)) ((TensorProduct.assoc ℂ A A A).symm (u₀ ⊗ₜ[ℂ] w)) =
        u₀ ⊗ₜ[ℂ] ((TensorProduct.lid ℂ A) ((LinearMap.rTensor A (counit Q)) w)) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, E2_eq_counit_smul,
        TensorProduct.lid_tmul, TensorProduct.smul_tmul]
    | add w₁ w₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
  rw [hmap] at h
  have hres := congr_arg
    (fun t => (TensorProduct.lid ℂ A) ((LinearMap.rTensor A Q.rightIntegral) t)) h
  simpa [hu₀] using hres

private lemma exists_counit_eq_one (Q : AlgebraicQuantumGroup A) :
    ∃ e : A, counit Q e = 1 := by
  obtain ⟨u₀, hu₀⟩ := exists_rightIntegral_eq_one Q
  have hu0_ne : u₀ ≠ 0 := by intro h; rw [h, map_zero] at hu₀; exact zero_ne_one hu₀
  have hprod : ∃ y z : A, y * z ≠ 0 := by
    by_contra h
    have h0 : ∀ z : A, u₀ * z = 0 := fun z => not_not.mp fun hne => h ⟨u₀, z, hne⟩
    exact hu0_ne (Q.nonDegenerate.1 u₀ h0)
  obtain ⟨y, z, hyz⟩ := hprod
  have hne : counit Q ≠ 0 := by
    intro h0
    have := counit_T1 Q y z
    rw [h0, LinearMap.rTensor_zero, LinearMap.zero_apply, map_zero] at this
    exact hyz this.symm
  have he : ∃ e₀ : A, counit Q e₀ ≠ 0 := by
    by_contra h
    exact hne (LinearMap.ext fun e => not_not.mp fun he => h ⟨e, he⟩)
  obtain ⟨e₀, he₀⟩ := he
  exact ⟨(counit Q e₀)⁻¹ • e₀, by simp [he₀]⟩

private lemma exists_sum_mul_eq (Q : AlgebraicQuantumGroup A) (a : A) :
    ∃ (n : ℕ) (xs ys : Fin n → A), ∑ i : Fin n, xs i * ys i = a := by
  obtain ⟨e, he⟩ := exists_counit_eq_one Q
  obtain ⟨n, xs, ys, hxy⟩ := TensorProduct.exists_sum_tmul_eq (Q.T1.symm (e ⊗ₜ[ℂ] a))
  have hT1 : ∑ i : Fin n, Q.T1 (xs i ⊗ₜ[ℂ] ys i) = e ⊗ₜ[ℂ] a := by
    rw [← map_sum, ← hxy, LinearEquiv.apply_symm_apply]
  refine ⟨n, xs, ys, ?_⟩
  have h := congr_arg (fun t => (TensorProduct.lid ℂ A) ((LinearMap.rTensor A (counit Q)) t)) hT1
  rw [map_sum, map_sum] at h
  simp only [counit_T1] at h
  simpa [he] using h

private lemma T1_symm_mul (Q : AlgebraicQuantumGroup A) (x y c : A) :
    Q.T1.symm ((x * y) ⊗ₜ[ℂ] c) =
      (LinearMap.rTensor A (LinearMap.mul' ℂ A))
        ((TensorProduct.assoc ℂ A A A).symm
          ((LinearMap.lTensor A (Q.T1.symm.toLinearMap.comp (TensorProduct.mk ℂ A A y)))
            (Q.T1.symm (x ⊗ₜ[ℂ] c)))) := by
  apply Q.T1.injective
  rw [LinearEquiv.apply_symm_apply]
  obtain ⟨n, us, vs, huv⟩ := TensorProduct.exists_sum_tmul_eq (Q.T1.symm (x ⊗ₜ[ℂ] c))
  have hT1x : ∑ i : Fin n, Q.T1 (us i ⊗ₜ[ℂ] vs i) = x ⊗ₜ[ℂ] c := by
    rw [← map_sum, ← huv, LinearEquiv.apply_symm_apply]
  rw [huv, map_sum, map_sum, map_sum, map_sum]
  have hterm : ∀ i : Fin n,
      Q.T1 ((LinearMap.rTensor A (LinearMap.mul' ℂ A))
        ((TensorProduct.assoc ℂ A A A).symm
          (us i ⊗ₜ[ℂ] Q.T1.symm (y ⊗ₜ[ℂ] vs i)))) =
        (Q.comul (us i)).fst (y ⊗ₜ[ℂ] vs i) := by
    intro i
    obtain ⟨m, rs, ts, hrt⟩ := TensorProduct.exists_sum_tmul_eq (Q.T1.symm (y ⊗ₜ[ℂ] vs i))
    have hT1y : ∑ j : Fin m, Q.T1 (rs j ⊗ₜ[ℂ] ts j) = y ⊗ₜ[ℂ] vs i := by
      rw [← map_sum, ← hrt, LinearEquiv.apply_symm_apply]
    rw [hrt, TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
    have hsub : ∀ j : Fin m,
        Q.T1 ((LinearMap.rTensor A (LinearMap.mul' ℂ A))
          ((TensorProduct.assoc ℂ A A A).symm (us i ⊗ₜ[ℂ] (rs j ⊗ₜ[ℂ] ts j)))) =
          (Q.comul (us i)).fst (Q.T1 (rs j ⊗ₜ[ℂ] ts j)) := by
      intro j
      change Q.T1 ((us i * rs j) ⊗ₜ[ℂ] ts j) = _
      exact T1_mul_left Q (us i) (rs j) (ts j)
    simp_rw [hsub]
    rw [← map_sum, hT1y]
  have hstep : ∀ i : Fin n,
      (Q.comul (us i)).fst (y ⊗ₜ[ℂ] vs i) =
        (AlgMultiplier.tensorOneMul y).snd (Q.T1 (us i ⊗ₜ[ℂ] vs i)) := by
    intro i
    apply ofAlg_injective (isNonDegenerate_tensor Q)
    rw [← mul_ofAlg (isNonDegenerate_tensor Q), ← ofAlg_mul_right (isNonDegenerate_tensor Q),
      Q.T1_spec, ← oneTensorMul_comm_tensorOneMul, mul_assoc_mult]
  symm
  change ∑ i : Fin n,
      Q.T1 ((LinearMap.rTensor A (LinearMap.mul' ℂ A))
        ((TensorProduct.assoc ℂ A A A).symm
          (us i ⊗ₜ[ℂ] Q.T1.symm (y ⊗ₜ[ℂ] vs i)))) = (x * y) ⊗ₜ[ℂ] c
  simp_rw [hterm, hstep]
  rw [← map_sum, hT1x]
  simp [AlgMultiplier.tensorOneMul]

private lemma counit_mul (Q : AlgebraicQuantumGroup A) (x y : A) :
    counit Q (x * y) = counit Q x * counit Q y := by
  obtain ⟨u₀, hu₀⟩ := exists_rightIntegral_eq_one Q
  have h := congr_arg (LinearMap.mul' ℂ A) (T1_symm_mul Q x y u₀)
  change E1 Q ((x * y) ⊗ₜ[ℂ] u₀) = _ at h
  rw [E1_eq_counit_smul] at h
  have hrhs : ∀ w : A ⊗[ℂ] A,
      (LinearMap.mul' ℂ A) ((LinearMap.rTensor A (LinearMap.mul' ℂ A))
        ((TensorProduct.assoc ℂ A A A).symm
          ((LinearMap.lTensor A (Q.T1.symm.toLinearMap.comp (TensorProduct.mk ℂ A A y))) w))) =
        counit Q y • (LinearMap.mul' ℂ A) w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      obtain ⟨m, rs, ts, hrt⟩ := TensorProduct.exists_sum_tmul_eq (Q.T1.symm (y ⊗ₜ[ℂ] v))
      have hE1 : ∑ j : Fin m, rs j * ts j = counit Q y • v := by
        have := E1_eq_counit_smul Q y v
        change (LinearMap.mul' ℂ A) (Q.T1.symm (y ⊗ₜ[ℂ] v)) = _ at this
        rw [hrt, map_sum] at this
        exact this
      change (LinearMap.mul' ℂ A) ((LinearMap.rTensor A (LinearMap.mul' ℂ A))
        ((TensorProduct.assoc ℂ A A A).symm (u ⊗ₜ[ℂ] Q.T1.symm (y ⊗ₜ[ℂ] v)))) = _
      rw [hrt, TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
      have hterm : ∀ j : Fin m,
          (LinearMap.mul' ℂ A) ((LinearMap.rTensor A (LinearMap.mul' ℂ A))
            ((TensorProduct.assoc ℂ A A A).symm (u ⊗ₜ[ℂ] (rs j ⊗ₜ[ℂ] ts j)))) =
            u * (rs j * ts j) := fun j => by simp [mul_assoc]
      simp_rw [hterm]
      rw [← Finset.mul_sum, hE1, mul_smul_comm]
      simp
    | add w₁ w₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
  rw [hrhs] at h
  change counit Q (x * y) • u₀ = counit Q y • E1 Q (x ⊗ₜ[ℂ] u₀) at h
  rw [E1_eq_counit_smul, smul_smul, mul_comm (counit Q y)] at h
  have hres := congr_arg Q.rightIntegral h
  simpa [hu₀] using hres

private lemma counit_T4 (Q : AlgebraicQuantumGroup A) (z y : A) :
    (TensorProduct.lid ℂ A) ((LinearMap.rTensor A (counit Q)) (T4 Q (z ⊗ₜ[ℂ] y))) = z * y := by
  apply sub_eq_zero.mp
  apply Q.nonDegenerate.1
  intro w
  rw [sub_mul]
  have h1 := oneTensorMul_fst_T1_eq_oneTensorMul_snd_T4 Q z y w
  have h2 := congr_arg (fun t => (TensorProduct.lid ℂ A) ((LinearMap.rTensor A (counit Q)) t)) h1
  have hl : ∀ u : A ⊗[ℂ] A,
      (TensorProduct.lid ℂ A) ((LinearMap.rTensor A (counit Q))
        ((AlgMultiplier.oneTensorMul z).fst u)) =
        z * (TensorProduct.lid ℂ A) ((LinearMap.rTensor A (counit Q)) u) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [AlgMultiplier.oneTensorMul, mul_smul_comm]
    | add u₁ u₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
  have hr : ∀ u : A ⊗[ℂ] A,
      (TensorProduct.lid ℂ A) ((LinearMap.rTensor A (counit Q))
        ((AlgMultiplier.oneTensorMul w).snd u)) =
        ((TensorProduct.lid ℂ A) ((LinearMap.rTensor A (counit Q)) u)) * w := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [AlgMultiplier.oneTensorMul, smul_mul_assoc]
    | add u₁ u₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
  rw [hl, hr, counit_T1] at h2
  rw [← h2, mul_assoc, sub_self]

private lemma counit_star (Q : AlgebraicQuantumGroup A) (a : A) :
    counit Q (star a) = star (counit Q a) := by
  obtain ⟨u₀, hu₀⟩ := exists_rightIntegral_eq_one Q
  have hu0_ne : u₀ ≠ 0 := by intro h; rw [h, map_zero] at hu₀; exact zero_ne_one hu₀
  have hpair : ∀ w : A ⊗[ℂ] A,
      (TensorProduct.lid ℂ A) ((LinearMap.rTensor A (counit Q)) (star w)) =
        star ((TensorProduct.lid ℂ A) ((LinearMap.rTensor A (counit Q)) w)) := by
    intro w
    obtain ⟨n, ys, zs, hyz⟩ := TensorProduct.exists_sum_tmul_eq (Q.T1.symm w)
    have hw : w = ∑ i : Fin n, Q.T1 (ys i ⊗ₜ[ℂ] zs i) := by
      rw [← map_sum, ← hyz, LinearEquiv.apply_symm_apply]
    rw [hw, star_sum, map_sum, map_sum, map_sum, map_sum, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ht4 : star (Q.T1 (ys i ⊗ₜ[ℂ] zs i)) = T4 Q (star (zs i) ⊗ₜ[ℂ] star (ys i)) := by
      rw [T4_tmul, star_star, star_star]
    rw [ht4, counit_T4, counit_T1, star_mul]
  have h := hpair (a ⊗ₜ[ℂ] star u₀)
  simp only [TensorProduct.star_tmul, star_star, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    star_smul] at h
  have hres := congr_arg Q.rightIntegral h
  simpa [hu₀] using hres

/-- Left and right multiplier components of the antipode `S`. -/
private noncomputable def SL (Q : AlgebraicQuantumGroup A) : A →ₗ[ℂ] A →ₗ[ℂ] A :=
  LinearMap.mk₂ ℂ
    (fun b c => (TensorProduct.lid ℂ A) ((LinearMap.rTensor A (counit Q)) (Q.T1.symm (b ⊗ₜ[ℂ] c))))
    (fun b₁ b₂ c => by rw [TensorProduct.add_tmul, map_add, map_add, map_add])
    (fun r b c => by rw [← TensorProduct.smul_tmul', map_smul, map_smul, map_smul])
    (fun b c₁ c₂ => by rw [TensorProduct.tmul_add, map_add, map_add, map_add])
    (fun r b c => by rw [TensorProduct.tmul_smul, map_smul, map_smul, map_smul])

private noncomputable def SR (Q : AlgebraicQuantumGroup A) (b : A) : A →ₗ[ℂ] A :=
  ((TensorProduct.rid ℂ A).toLinearMap.comp (LinearMap.lTensor A (counit Q))).comp
    (Q.T2.symm.toLinearMap.comp ((TensorProduct.mk ℂ A A).flip b))

private lemma SR_central_SL (Q : AlgebraicQuantumGroup A) (a b c : A) :
    SR Q b a * c = a * SL Q b c := by
  let m3 : ((A ⊗[ℂ] A) ⊗[ℂ] A) →ₗ[ℂ] A :=
    (LinearMap.mul' ℂ A).comp (LinearMap.rTensor A (LinearMap.mul' ℂ A))
  have hm3_alt : m3 =
      ((LinearMap.mul' ℂ A).comp (LinearMap.lTensor A (LinearMap.mul' ℂ A))).comp
        (TensorProduct.assoc ℂ A A A).toLinearMap := by
    apply TensorProduct.ext_threefold; intro x y z
    simp [m3, mul_assoc]
  have h := congr_arg m3 (coassoc_symm_comm Q ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c))
  have hlhs : m3 ((T1l Q).symm ((T2r Q).symm ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c))) = SR Q b a * c := by
    rw [hm3_alt]
    obtain ⟨n, ps, qs, hpq⟩ := TensorProduct.exists_sum_tmul_eq (Q.T2.symm (a ⊗ₜ[ℂ] b))
    have hT2r : (T2r Q).symm ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c) = ∑ i : Fin n, (ps i ⊗ₜ[ℂ] qs i) ⊗ₜ[ℂ] c := by
      change Q.T2.symm (a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c = _
      rw [hpq, TensorProduct.sum_tmul]
    rw [hT2r, map_sum, map_sum]
    have hterm : ∀ i : Fin n,
        (((LinearMap.mul' ℂ A).comp (LinearMap.lTensor A (LinearMap.mul' ℂ A))).comp
          (TensorProduct.assoc ℂ A A A).toLinearMap) ((T1l Q).symm ((ps i ⊗ₜ[ℂ] qs i) ⊗ₜ[ℂ] c)) =
          (counit Q (qs i) • ps i) * c := by
      intro i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, T1l,
        LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, TensorProduct.assoc_tmul,
        LinearEquiv.apply_symm_apply, lTensor_equiv_symm_apply, LinearMap.lTensor_tmul]
      change ps i * E1 Q (qs i ⊗ₜ[ℂ] c) = _
      rw [E1_eq_counit_smul, mul_smul_comm, smul_mul_assoc]
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    congr 1
    change _ = (TensorProduct.rid ℂ A) ((LinearMap.lTensor A (counit Q)) (Q.T2.symm (a ⊗ₜ[ℂ] b)))
    rw [hpq, map_sum, map_sum]
    rfl
  have hrhs : m3 ((T2r Q).symm ((T1l Q).symm ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c))) = a * SL Q b c := by
    obtain ⟨n, rs, ss, hrs⟩ := TensorProduct.exists_sum_tmul_eq (Q.T1.symm (b ⊗ₜ[ℂ] c))
    have hT1l : (T1l Q).symm ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c) = ∑ i : Fin n, (a ⊗ₜ[ℂ] rs i) ⊗ₜ[ℂ] ss i := by
      simp only [T1l, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, TensorProduct.assoc_tmul]
      change (TensorProduct.assoc ℂ A A A).symm (a ⊗ₜ[ℂ] Q.T1.symm (b ⊗ₜ[ℂ] c)) = _
      rw [hrs, TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => rfl
    rw [hT1l, map_sum, map_sum]
    have hterm : ∀ i : Fin n,
        m3 ((T2r Q).symm ((a ⊗ₜ[ℂ] rs i) ⊗ₜ[ℂ] ss i)) = a * (counit Q (rs i) • ss i) := by
      intro i
      change (LinearMap.mul' ℂ A) ((LinearMap.rTensor A (LinearMap.mul' ℂ A))
        (Q.T2.symm (a ⊗ₜ[ℂ] rs i) ⊗ₜ[ℂ] ss i)) = _
      simp only [LinearMap.rTensor_tmul]
      change E2 Q (a ⊗ₜ[ℂ] rs i) * ss i = _
      rw [E2_eq_counit_smul, smul_mul_assoc, mul_smul_comm]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    congr 1
    change _ = (TensorProduct.lid ℂ A) ((LinearMap.rTensor A (counit Q)) (Q.T1.symm (b ⊗ₜ[ℂ] c)))
    rw [hrs, map_sum, map_sum]
    rfl
  rw [hlhs, hrhs] at h
  exact h

private lemma SL_mul (Q : AlgebraicQuantumGroup A) (x y c : A) :
    SL Q (x * y) c = SL Q y (SL Q x c) := by
  change (TensorProduct.lid ℂ A) ((LinearMap.rTensor A (counit Q)) (Q.T1.symm ((x * y) ⊗ₜ[ℂ] c))) = _
  rw [T1_symm_mul]
  have h : ∀ w : A ⊗[ℂ] A,
      (TensorProduct.lid ℂ A) ((LinearMap.rTensor A (counit Q))
        ((LinearMap.rTensor A (LinearMap.mul' ℂ A))
          ((TensorProduct.assoc ℂ A A A).symm
            ((LinearMap.lTensor A (Q.T1.symm.toLinearMap.comp (TensorProduct.mk ℂ A A y))) w)))) =
        SL Q y ((TensorProduct.lid ℂ A) ((LinearMap.rTensor A (counit Q)) w)) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      obtain ⟨m, rs, ts, hrt⟩ := TensorProduct.exists_sum_tmul_eq (Q.T1.symm (y ⊗ₜ[ℂ] v))
      change (TensorProduct.lid ℂ A) ((LinearMap.rTensor A (counit Q))
        ((LinearMap.rTensor A (LinearMap.mul' ℂ A))
          ((TensorProduct.assoc ℂ A A A).symm (u ⊗ₜ[ℂ] Q.T1.symm (y ⊗ₜ[ℂ] v))))) = _
      rw [hrt, TensorProduct.tmul_sum, map_sum, map_sum, map_sum, map_sum]
      have hterm : ∀ j : Fin m,
          (TensorProduct.lid ℂ A) ((LinearMap.rTensor A (counit Q))
            ((LinearMap.rTensor A (LinearMap.mul' ℂ A))
              ((TensorProduct.assoc ℂ A A A).symm (u ⊗ₜ[ℂ] (rs j ⊗ₜ[ℂ] ts j))))) =
            counit Q u • (counit Q (rs j) • ts j) := fun j => by
        simp [counit_mul, smul_smul]
      simp_rw [hterm]
      rw [← Finset.smul_sum]
      have hSL : ∑ j : Fin m, counit Q (rs j) • ts j = SL Q y v := by
        change _ = (TensorProduct.lid ℂ A) ((LinearMap.rTensor A (counit Q)) (Q.T1.symm (y ⊗ₜ[ℂ] v)))
        rw [hrt, map_sum, map_sum]
        rfl
      rw [hSL]
      simp [map_smul]
    | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [h]
  rfl

private lemma antipode_T2_SL (Q : AlgebraicQuantumGroup A) (x a c : A) :
    (LinearMap.mul' ℂ A) ((LinearMap.lTensor A (LinearMap.flip (SL Q) c)) (Q.T2 (x ⊗ₜ[ℂ] a))) =
      x * (counit Q a • c) := by
  let f : ((A ⊗[ℂ] A) ⊗[ℂ] A) →ₗ[ℂ] A :=
    (LinearMap.mul' ℂ A).comp
      (((TensorProduct.lid ℂ A).toLinearMap.comp (LinearMap.rTensor A (counit Q))).lTensor A
        |>.comp (TensorProduct.assoc ℂ A A A).toLinearMap)
  have hf_alt : f =
      (LinearMap.mul' ℂ A).comp
        (((TensorProduct.rid ℂ A).toLinearMap.comp (LinearMap.lTensor A (counit Q))).rTensor A) := by
    apply TensorProduct.ext_threefold; intro p q r
    simp [f, mul_smul_comm, smul_mul_assoc]
  have h := congr_arg f (coassoc_T1l_symm_T2r Q ((x ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] c))
  have hlhs : f ((T1l Q).symm (T2r Q ((x ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] c))) =
      (LinearMap.mul' ℂ A) ((LinearMap.lTensor A (LinearMap.flip (SL Q) c)) (Q.T2 (x ⊗ₜ[ℂ] a))) := by
    obtain ⟨n, ps, qs, hpq⟩ := TensorProduct.exists_sum_tmul_eq (Q.T2 (x ⊗ₜ[ℂ] a))
    have hT2r : T2r Q ((x ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] c) = ∑ i : Fin n, (ps i ⊗ₜ[ℂ] qs i) ⊗ₜ[ℂ] c := by
      change Q.T2 (x ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] c = _
      rw [hpq, TensorProduct.sum_tmul]
    rw [hT2r, hpq, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, T1l,
      LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, TensorProduct.assoc_tmul,
      LinearEquiv.apply_symm_apply, lTensor_equiv_symm_apply, LinearMap.lTensor_tmul]
    rfl
  have hrhs : f (T2r Q ((T1l Q).symm ((x ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] c))) = x * (counit Q a • c) := by
    rw [hf_alt]
    obtain ⟨n, rs, ss, hrs⟩ := TensorProduct.exists_sum_tmul_eq (Q.T1.symm (a ⊗ₜ[ℂ] c))
    have hT1l : (T1l Q).symm ((x ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] c) = ∑ i : Fin n, (x ⊗ₜ[ℂ] rs i) ⊗ₜ[ℂ] ss i := by
      simp only [T1l, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, TensorProduct.assoc_tmul]
      change (TensorProduct.assoc ℂ A A A).symm (x ⊗ₜ[ℂ] Q.T1.symm (a ⊗ₜ[ℂ] c)) = _
      rw [hrs, TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => rfl
    rw [hT1l, map_sum, map_sum]
    have hterm : ∀ i : Fin n,
        ((LinearMap.mul' ℂ A).comp
          (((TensorProduct.rid ℂ A).toLinearMap.comp (LinearMap.lTensor A (counit Q))).rTensor A))
          (T2r Q ((x ⊗ₜ[ℂ] rs i) ⊗ₜ[ℂ] ss i)) = x * (rs i * ss i) := by
      intro i
      change (LinearMap.mul' ℂ A)
        (((TensorProduct.rid ℂ A) ((LinearMap.lTensor A (counit Q)) (Q.T2 (x ⊗ₜ[ℂ] rs i)))) ⊗ₜ[ℂ] ss i) = _
      rw [counit_T2]
      simp [mul_assoc]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    congr 1
    have hE1 : ∑ i : Fin n, rs i * ss i = E1 Q (a ⊗ₜ[ℂ] c) := by
      change _ = (LinearMap.mul' ℂ A) (Q.T1.symm (a ⊗ₜ[ℂ] c))
      rw [hrs, map_sum]
      rfl
    rw [hE1, E1_eq_counit_smul]
  rw [hlhs, hrhs] at h
  exact h

private lemma antipode_T4_SL (Q : AlgebraicQuantumGroup A) (a b c : A) :
    (LinearMap.mul' ℂ A) ((LinearMap.lTensor A (LinearMap.flip (SL Q) c)) (T4 Q (b ⊗ₜ[ℂ] a))) =
      counit Q a • SL Q b c := by
  apply sub_eq_zero.mp
  apply Q.nonDegenerate.2
  intro x
  rw [mul_sub]
  have h1 := antipode_T2_SL Q x a (SL Q b c)
  have hstep : (LinearMap.mul' ℂ A) ((LinearMap.lTensor A (LinearMap.flip (SL Q) (SL Q b c))) (Q.T2 (x ⊗ₜ[ℂ] a))) =
      x * (LinearMap.mul' ℂ A) ((LinearMap.lTensor A (LinearMap.flip (SL Q) c)) (T4 Q (b ⊗ₜ[ℂ] a))) := by
    have h1' : (AlgMultiplier.oneTensorMul b).fst (Q.T2 (x ⊗ₜ[ℂ] a)) =
        (AlgMultiplier.tensorOneMul x).fst (T4 Q (b ⊗ₜ[ℂ] a)) := by
      apply ofAlg_injective (isNonDegenerate_tensor Q)
      rw [← mul_ofAlg (isNonDegenerate_tensor Q), ← mul_ofAlg (isNonDegenerate_tensor Q),
        Q.T2_spec, T4_spec, ← mul_assoc_mult, ← mul_assoc_mult,
        oneTensorMul_comm_tensorOneMul, tensorOneMul_comm_oneTensorMul]
    have hl : ∀ w : A ⊗[ℂ] A,
        (LinearMap.mul' ℂ A) ((LinearMap.lTensor A (LinearMap.flip (SL Q) (SL Q b c))) w) =
          (LinearMap.mul' ℂ A) ((LinearMap.lTensor A (LinearMap.flip (SL Q) c))
            ((AlgMultiplier.oneTensorMul b).fst w)) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        simp [AlgMultiplier.oneTensorMul, SL_mul]
      | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    have hr : ∀ w : A ⊗[ℂ] A,
        (LinearMap.mul' ℂ A) ((LinearMap.lTensor A (LinearMap.flip (SL Q) c))
          ((AlgMultiplier.tensorOneMul x).fst w)) =
          x * (LinearMap.mul' ℂ A) ((LinearMap.lTensor A (LinearMap.flip (SL Q) c)) w) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => simp [AlgMultiplier.tensorOneMul, mul_assoc]
      | add w₁ w₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
    rw [hl, h1', hr]
  rw [hstep] at h1
  rw [h1, mul_smul_comm, sub_self]

/-- The antipode `S : A →ₗ[ℂ] A` of the regular multiplier Hopf *-algebra. -/
private noncomputable def antipode (Q : AlgebraicQuantumGroup A) : A →ₗ[ℂ] A :=
  let a₀ := (exists_counit_eq_one Q).choose
  let evalSR : (A ⊗[ℂ] A) →ₗ[ℂ] A :=
    TensorProduct.lift
      (LinearMap.mk₂ ℂ (fun u v => SR Q v u)
        (fun u₁ u₂ v => by simp [map_add])
        (fun c u v => by simp [map_smul])
        (fun u v₁ v₂ => by
          change (TensorProduct.rid ℂ A) ((LinearMap.lTensor A (counit Q)) (Q.T2.symm (u ⊗ₜ[ℂ] (v₁ + v₂)))) = _
          rw [TensorProduct.tmul_add, map_add, map_add, map_add]; rfl)
        (fun c u v => by
          change (TensorProduct.rid ℂ A) ((LinearMap.lTensor A (counit Q)) (Q.T2.symm (u ⊗ₜ[ℂ] (c • v)))) = _
          rw [TensorProduct.tmul_smul, map_smul, map_smul, map_smul]; rfl))
  evalSR.comp ((T4 Q).toLinearMap.comp ((TensorProduct.mk ℂ A A).flip a₀))

private lemma antipode_mul_left (Q : AlgebraicQuantumGroup A) (b c : A) :
    antipode Q b * c = SL Q b c := by
  set a₀ := (exists_counit_eq_one Q).choose
  have ha₀ : counit Q a₀ = 1 := (exists_counit_eq_one Q).choose_spec
  have heval : ∀ w : A ⊗[ℂ] A,
      (TensorProduct.lift
        (LinearMap.mk₂ ℂ (fun u v => SR Q v u)
          (fun u₁ u₂ v => by simp [map_add])
          (fun r u v => by simp [map_smul])
          (fun u v₁ v₂ => by
            change (TensorProduct.rid ℂ A) ((LinearMap.lTensor A (counit Q)) (Q.T2.symm (u ⊗ₜ[ℂ] (v₁ + v₂)))) = _
            rw [TensorProduct.tmul_add, map_add, map_add, map_add]; rfl)
          (fun r u v => by
            change (TensorProduct.rid ℂ A) ((LinearMap.lTensor A (counit Q)) (Q.T2.symm (u ⊗ₜ[ℂ] (r • v)))) = _
            rw [TensorProduct.tmul_smul, map_smul, map_smul, map_smul]; rfl))) w * c =
        (LinearMap.mul' ℂ A) ((LinearMap.lTensor A (LinearMap.flip (SL Q) c)) w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.lTensor_tmul,
        LinearMap.flip_apply, LinearMap.mul'_apply]
      exact SR_central_SL Q u v c
    | add w₁ w₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
  change (TensorProduct.lift _) (T4 Q (b ⊗ₜ[ℂ] a₀)) * c = SL Q b c
  rw [heval, antipode_T4_SL, ha₀, one_smul]

private lemma antipode_mul_right (Q : AlgebraicQuantumGroup A) (a b : A) :
    a * antipode Q b = SR Q b a := by
  apply sub_eq_zero.mp
  apply Q.nonDegenerate.1
  intro c
  rw [sub_mul, mul_assoc, antipode_mul_left, SR_central_SL, sub_self]

private lemma antipode_mul (Q : AlgebraicQuantumGroup A) (x y : A) :
    antipode Q (x * y) = antipode Q y * antipode Q x := by
  apply sub_eq_zero.mp
  apply Q.nonDegenerate.1
  intro c
  rw [sub_mul, antipode_mul_left, SL_mul, mul_assoc, antipode_mul_left, antipode_mul_left, sub_self]

private lemma antipode_T2 (Q : AlgebraicQuantumGroup A) (x a : A) :
    (LinearMap.mul' ℂ A) ((LinearMap.lTensor A (antipode Q)) (Q.T2 (x ⊗ₜ[ℂ] a))) =
      counit Q a • x := by
  apply sub_eq_zero.mp
  apply Q.nonDegenerate.1
  intro c
  rw [sub_mul, smul_mul_assoc]
  have h := antipode_T2_SL Q x a c
  rw [mul_smul_comm] at h
  have hl : ∀ w : A ⊗[ℂ] A,
      ((LinearMap.mul' ℂ A) ((LinearMap.lTensor A (antipode Q)) w)) * c =
        (LinearMap.mul' ℂ A) ((LinearMap.lTensor A (LinearMap.flip (SL Q) c)) w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [mul_assoc, antipode_mul_left]
    | add w₁ w₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
  rw [hl, h, sub_self]

private lemma antipode_T4 (Q : AlgebraicQuantumGroup A) (b a : A) :
    (LinearMap.mul' ℂ A) ((LinearMap.lTensor A (antipode Q)) (T4 Q (b ⊗ₜ[ℂ] a))) =
      counit Q a • antipode Q b := by
  apply sub_eq_zero.mp
  apply Q.nonDegenerate.1
  intro c
  rw [sub_mul, smul_mul_assoc, antipode_mul_left]
  have hl : ∀ w : A ⊗[ℂ] A,
      ((LinearMap.mul' ℂ A) ((LinearMap.lTensor A (antipode Q)) w)) * c =
        (LinearMap.mul' ℂ A) ((LinearMap.lTensor A (LinearMap.flip (SL Q) c)) w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [mul_assoc, antipode_mul_left]
    | add w₁ w₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
  rw [hl, antipode_T4_SL, sub_self]

private lemma antipode_T1 (Q : AlgebraicQuantumGroup A) (a c : A) :
    (LinearMap.mul' ℂ A) ((LinearMap.rTensor A (antipode Q)) (Q.T1 (a ⊗ₜ[ℂ] c))) =
      counit Q a • c := by
  apply sub_eq_zero.mp
  apply Q.nonDegenerate.2
  intro x
  rw [mul_sub, mul_smul_comm]
  let f : ((A ⊗[ℂ] A) ⊗[ℂ] A) →ₗ[ℂ] A :=
    (LinearMap.mul' ℂ A).comp
      (((TensorProduct.rid ℂ A).toLinearMap.comp (LinearMap.lTensor A (counit Q))).rTensor A)
  have hf_alt : f =
      (LinearMap.mul' ℂ A).comp
        (((TensorProduct.lid ℂ A).toLinearMap.comp (LinearMap.rTensor A (counit Q))).lTensor A
          |>.comp (TensorProduct.assoc ℂ A A A).toLinearMap) := by
    apply TensorProduct.ext_threefold; intro p q r
    simp [f, mul_smul_comm, smul_mul_assoc]
  have h := congr_arg f (coassoc_T2r_symm_T1l Q ((x ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] c))
  have hlhs : f ((T2r Q).symm (T1l Q ((x ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] c))) =
      x * (LinearMap.mul' ℂ A) ((LinearMap.rTensor A (antipode Q)) (Q.T1 (a ⊗ₜ[ℂ] c))) := by
    obtain ⟨n, ps, qs, hpq⟩ := TensorProduct.exists_sum_tmul_eq (Q.T1 (a ⊗ₜ[ℂ] c))
    have hT1l : T1l Q ((x ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] c) = ∑ i : Fin n, (x ⊗ₜ[ℂ] ps i) ⊗ₜ[ℂ] qs i := by
      simp only [T1l, LinearEquiv.trans_apply, TensorProduct.assoc_tmul]
      change (TensorProduct.assoc ℂ A A A).symm (x ⊗ₜ[ℂ] Q.T1 (a ⊗ₜ[ℂ] c)) = _
      rw [hpq, TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => rfl
    rw [hT1l, hpq, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change SR Q (ps i) x * qs i = x * (antipode Q (ps i) * qs i)
    rw [← antipode_mul_right, mul_assoc]
  have hrhs : f (T1l Q ((T2r Q).symm ((x ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] c))) = counit Q a • (x * c) := by
    rw [hf_alt]
    obtain ⟨n, rs, ss, hrs⟩ := TensorProduct.exists_sum_tmul_eq (Q.T2.symm (x ⊗ₜ[ℂ] a))
    have hT2r : (T2r Q).symm ((x ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] c) = ∑ i : Fin n, (rs i ⊗ₜ[ℂ] ss i) ⊗ₜ[ℂ] c := by
      change Q.T2.symm (x ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] c = _
      rw [hrs, TensorProduct.sum_tmul]
    rw [hT2r, map_sum, map_sum]
    have hterm : ∀ i : Fin n,
        ((LinearMap.mul' ℂ A).comp
          (((TensorProduct.lid ℂ A).toLinearMap.comp (LinearMap.rTensor A (counit Q))).lTensor A
            |>.comp (TensorProduct.assoc ℂ A A A).toLinearMap))
          (T1l Q ((rs i ⊗ₜ[ℂ] ss i) ⊗ₜ[ℂ] c)) = (rs i * ss i) * c := by
      intro i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, T1l, LinearEquiv.trans_apply,
        TensorProduct.assoc_tmul, LinearEquiv.apply_symm_apply, LinearEquiv.lTensor_tmul]
      change (LinearMap.mul' ℂ A) (rs i ⊗ₜ[ℂ] ((TensorProduct.lid ℂ A)
        ((LinearMap.rTensor A (counit Q)) (Q.T1 (ss i ⊗ₜ[ℂ] c))))) = _
      rw [counit_T1]
      simp [mul_assoc]
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    have hE2 : ∑ i : Fin n, rs i * ss i = E2 Q (x ⊗ₜ[ℂ] a) := by
      change _ = (LinearMap.mul' ℂ A) (Q.T2.symm (x ⊗ₜ[ℂ] a))
      rw [hrs, map_sum]
      rfl
    rw [hE2, E2_eq_counit_smul, smul_mul_assoc]
  rw [hlhs, hrhs] at h
  rw [h, sub_self]

private lemma antipode_T3 (Q : AlgebraicQuantumGroup A) (a b : A) :
    (LinearMap.mul' ℂ A) ((LinearMap.rTensor A (antipode Q)) (T3 Q (a ⊗ₜ[ℂ] b))) =
      counit Q a • antipode Q b := by
  apply sub_eq_zero.mp
  apply Q.nonDegenerate.1
  intro c
  rw [sub_mul, smul_mul_assoc]
  have h1 := antipode_T1 Q a c
  have h2 := congr_arg (fun t => antipode Q b * t) h1
  have hl : ∀ w : A ⊗[ℂ] A,
      antipode Q b * (LinearMap.mul' ℂ A) ((LinearMap.rTensor A (antipode Q)) w) =
        (LinearMap.mul' ℂ A) ((LinearMap.rTensor A (antipode Q))
          ((AlgMultiplier.tensorOneMul b).snd w)) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [AlgMultiplier.tensorOneMul, antipode_mul, mul_assoc]
    | add w₁ w₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
  have hcomm : (AlgMultiplier.tensorOneMul b).snd (Q.T1 (a ⊗ₜ[ℂ] c)) =
      (AlgMultiplier.oneTensorMul c).snd (T3 Q (a ⊗ₜ[ℂ] b)) := by
    apply ofAlg_injective (isNonDegenerate_tensor Q)
    rw [← ofAlg_mul_right (isNonDegenerate_tensor Q), ← ofAlg_mul_right (isNonDegenerate_tensor Q),
      Q.T1_spec, T3_spec, mul_assoc_mult, mul_assoc_mult, oneTensorMul_comm_tensorOneMul,
      tensorOneMul_comm_oneTensorMul]
  have hr : ∀ w : A ⊗[ℂ] A,
      (LinearMap.mul' ℂ A) ((LinearMap.rTensor A (antipode Q))
        ((AlgMultiplier.oneTensorMul c).snd w)) =
        ((LinearMap.mul' ℂ A) ((LinearMap.rTensor A (antipode Q)) w)) * c := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [AlgMultiplier.oneTensorMul, mul_assoc]
    | add w₁ w₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
  rw [hl, hcomm, hr] at h2
  rw [h2, mul_smul_comm, sub_self]

private lemma antipode_star_involutive (Q : AlgebraicQuantumGroup A) (a : A) :
    antipode Q (star (antipode Q (star a))) = a := by
  set z : A := antipode Q (star (antipode Q (star a))) - a
  have hSz : ∀ c : A, antipode Q c * z = 0 := by
    intro c
    have hall : ∀ b x : A,
        (LinearMap.mul' ℂ A)
          ((TensorProduct.map (antipode Q)
            { toFun := fun v => antipode Q (star (antipode Q (star v))) - v
              map_add' := fun v₁ v₂ => by simp [star_add]; abel
              map_smul' := fun r v => by simp [star_smul, smul_sub] })
            (T3 Q (b ⊗ₜ[ℂ] x))) = 0 := by
      intro b x
      have h1 := antipode_T2 Q (star x) (star b)
      have h1star := congr_arg star h1
      rw [star_smul, counit_star, star_star, star_star] at h1star
      have h1S := congr_arg (antipode Q) h1star
      rw [map_smul] at h1S
      have hl1 : ∀ w : A ⊗[ℂ] A,
          antipode Q (star ((LinearMap.mul' ℂ A) ((LinearMap.lTensor A (antipode Q)) w))) =
            (LinearMap.mul' ℂ A)
              ((TensorProduct.map (antipode Q)
                { toFun := fun v => antipode Q (star (antipode Q (star v)))
                  map_add' := fun v₁ v₂ => by simp [star_add]
                  map_smul' := fun r v => by simp [star_smul] })
                (star w)) := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul p q =>
          simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply, star_mul, antipode_mul,
            TensorProduct.star_tmul, TensorProduct.map_tmul, LinearMap.coe_mk, AddHom.coe_mk,
            star_star]
        | add w₁ w₂ h₁ h₂ => simp only [map_add, star_add, h₁, h₂]
      rw [hl1] at h1S
      have hT3eq : star (Q.T2 (star x ⊗ₜ[ℂ] star b)) = T3 Q (b ⊗ₜ[ℂ] x) := (T3_tmul Q b x).symm
      rw [hT3eq] at h1S
      have h2 := antipode_T3 Q b x
      have hdiff : ∀ w : A ⊗[ℂ] A,
          (LinearMap.mul' ℂ A)
            ((TensorProduct.map (antipode Q)
              { toFun := fun v => antipode Q (star (antipode Q (star v))) - v
                map_add' := fun v₁ v₂ => by simp [star_add]; abel
                map_smul' := fun r v => by simp [star_smul, smul_sub] }) w) =
          (LinearMap.mul' ℂ A)
            ((TensorProduct.map (antipode Q)
              { toFun := fun v => antipode Q (star (antipode Q (star v)))
                map_add' := fun v₁ v₂ => by simp [star_add]
                map_smul' := fun r v => by simp [star_smul] }) w) -
          (LinearMap.mul' ℂ A) ((LinearMap.rTensor A (antipode Q)) w) := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul u v => simp [mul_sub]
        | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
      rw [hdiff, h1S, h2, sub_self]
    obtain ⟨n, bs, xs, hbx⟩ := TensorProduct.exists_sum_tmul_eq ((T3 Q).symm (c ⊗ₜ[ℂ] a))
    have hT3 : ∑ i : Fin n, T3 Q (bs i ⊗ₜ[ℂ] xs i) = c ⊗ₜ[ℂ] a := by
      rw [← map_sum, ← hbx, LinearEquiv.apply_symm_apply]
    have hsum : (LinearMap.mul' ℂ A)
        ((TensorProduct.map (antipode Q)
          { toFun := fun v => antipode Q (star (antipode Q (star v))) - v
            map_add' := fun v₁ v₂ => by simp [star_add]; abel
            map_smul' := fun r v => by simp [star_smul, smul_sub] })
          (c ⊗ₜ[ℂ] a)) = 0 := by
      rw [← hT3, map_sum, map_sum]
      exact Finset.sum_eq_zero fun i _ => hall (bs i) (xs i)
    simpa [z] using hsum
  apply sub_eq_zero.mp
  change z = 0
  apply Q.nonDegenerate.2
  intro x
  obtain ⟨e, he⟩ := exists_counit_eq_one Q
  have h := congr_arg (fun t => t * z) (antipode_T2 Q x e)
  rw [he, one_smul] at h
  rw [← h]
  have hzero : ∀ w : A ⊗[ℂ] A,
      ((LinearMap.mul' ℂ A) ((LinearMap.lTensor A (antipode Q)) w)) * z = 0 := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [mul_assoc, hSz q]
    | add w₁ w₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂, add_zero]
  exact hzero (Q.T2 (x ⊗ₜ[ℂ] e))

private lemma antipode_surjective (Q : AlgebraicQuantumGroup A) :
    Function.Surjective (antipode Q) :=
  fun a => ⟨star (antipode Q (star a)), antipode_star_involutive Q a⟩

private lemma T1_symm_antipode (Q : AlgebraicQuantumGroup A) (a c : A) :
    Q.T1.symm (a ⊗ₜ[ℂ] antipode Q c) = (LinearMap.lTensor A (antipode Q)) (T4 Q (c ⊗ₜ[ℂ] a)) := by
  apply Q.T1.injective
  rw [LinearEquiv.apply_symm_apply]
  -- Cancel `(tensorOneMul x).fst` for arbitrary `x : A`
  have hx : ∀ x : A,
      (AlgMultiplier.tensorOneMul x).fst (a ⊗ₜ[ℂ] antipode Q c) =
        (AlgMultiplier.tensorOneMul x).fst
          (Q.T1 ((LinearMap.lTensor A (antipode Q)) (T4 Q (c ⊗ₜ[ℂ] a)))) := by
    intro x
    -- First show `T2r (ass.symm (x ⊗ₜ T4 (c ⊗ₜ a))) = ass.symm ((T4 c).lTensor (Q.T2 (x ⊗ₜ a)))`
    have hcoT4 : ∀ d : A,
        (LinearMap.lTensor (A ⊗[ℂ] A) (LinearMap.mulRight ℂ d))
          (T2r Q ((TensorProduct.assoc ℂ A A A).symm (x ⊗ₜ[ℂ] T4 Q (c ⊗ₜ[ℂ] a)))) =
        (LinearMap.lTensor (A ⊗[ℂ] A) (LinearMap.mulRight ℂ d))
          ((TensorProduct.assoc ℂ A A A).symm
            ((LinearMap.lTensor A ((T4 Q).toLinearMap.comp (TensorProduct.mk ℂ A A c)))
              (Q.T2 (x ⊗ₜ[ℂ] a)))) := by
      intro d
      have h0 := congr_arg (LinearMap.lTensor (A ⊗[ℂ] A) (LinearMap.mulLeft ℂ c))
        (coassoc_equiv Q ((x ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] d))
      have hl : (LinearMap.lTensor (A ⊗[ℂ] A) (LinearMap.mulLeft ℂ c))
          (T2r Q (T1l Q ((x ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] d))) =
          (LinearMap.lTensor (A ⊗[ℂ] A) (LinearMap.mulRight ℂ d))
            (T2r Q ((TensorProduct.assoc ℂ A A A).symm (x ⊗ₜ[ℂ] T4 Q (c ⊗ₜ[ℂ] a)))) := by
        have hcomm : ∀ (f : A →ₗ[ℂ] A) (w : A ⊗[ℂ] A),
            (LinearMap.lTensor (A ⊗[ℂ] A) f) (T2r Q ((TensorProduct.assoc ℂ A A A).symm (x ⊗ₜ[ℂ] w))) =
              T2r Q ((TensorProduct.assoc ℂ A A A).symm (x ⊗ₜ[ℂ] (LinearMap.lTensor A f w))) := by
          intro f w
          induction w using TensorProduct.induction_on with
          | zero => simp
          | tmul p q => simp [T2r]
          | add w₁ w₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
        change (LinearMap.lTensor (A ⊗[ℂ] A) (LinearMap.mulLeft ℂ c))
          (T2r Q ((TensorProduct.assoc ℂ A A A).symm (x ⊗ₜ[ℂ] Q.T1 (a ⊗ₜ[ℂ] d)))) = _
        rw [hcomm, hcomm]
        congr 3
        exact oneTensorMul_fst_T1_eq_oneTensorMul_snd_T4 Q c a d
      have hr : (LinearMap.lTensor (A ⊗[ℂ] A) (LinearMap.mulLeft ℂ c))
          (T1l Q (T2r Q ((x ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] d))) =
          (LinearMap.lTensor (A ⊗[ℂ] A) (LinearMap.mulRight ℂ d))
            ((TensorProduct.assoc ℂ A A A).symm
              ((LinearMap.lTensor A ((T4 Q).toLinearMap.comp (TensorProduct.mk ℂ A A c)))
                (Q.T2 (x ⊗ₜ[ℂ] a)))) := by
        obtain ⟨n, ps, qs, hpq⟩ := TensorProduct.exists_sum_tmul_eq (Q.T2 (x ⊗ₜ[ℂ] a))
        have hT2r : T2r Q ((x ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] d) = ∑ i : Fin n, (ps i ⊗ₜ[ℂ] qs i) ⊗ₜ[ℂ] d := by
          change Q.T2 (x ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] d = _
          rw [hpq, TensorProduct.sum_tmul]
        rw [hT2r, hpq, map_sum, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hcomm2 : ∀ (f : A →ₗ[ℂ] A) (p : A) (w : A ⊗[ℂ] A),
            (LinearMap.lTensor (A ⊗[ℂ] A) f) ((TensorProduct.assoc ℂ A A A).symm (p ⊗ₜ[ℂ] w)) =
              (TensorProduct.assoc ℂ A A A).symm (p ⊗ₜ[ℂ] (LinearMap.lTensor A f w)) := by
          intro f p w
          induction w using TensorProduct.induction_on with
          | zero => simp
          | tmul u v => simp
          | add w₁ w₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
        change (LinearMap.lTensor (A ⊗[ℂ] A) (LinearMap.mulLeft ℂ c))
          ((TensorProduct.assoc ℂ A A A).symm (ps i ⊗ₜ[ℂ] Q.T1 (qs i ⊗ₜ[ℂ] d))) = _
        simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          TensorProduct.mk_apply]
        rw [hcomm2, hcomm2]
        congr 2
        exact oneTensorMul_fst_T1_eq_oneTensorMul_snd_T4 Q c (qs i) d
      rw [← hl, ← hr, h0]
    -- Cancel `lTensor (A ⊗ A) (mulRight d)` using non-degeneracy of `A`
    have hcoT4' : T2r Q ((TensorProduct.assoc ℂ A A A).symm (x ⊗ₜ[ℂ] T4 Q (c ⊗ₜ[ℂ] a))) =
        (TensorProduct.assoc ℂ A A A).symm
          ((LinearMap.lTensor A ((T4 Q).toLinearMap.comp (TensorProduct.mk ℂ A A c)))
            (Q.T2 (x ⊗ₜ[ℂ] a))) :=
      cancel_lTensor_mulRight Q hcoT4
    -- Apply `(LinearMap.lTensor A ((LinearMap.mul' ℂ A).comp (LinearMap.lTensor A (antipode Q)))) ∘ assoc`
    let g : ((A ⊗[ℂ] A) ⊗[ℂ] A) →ₗ[ℂ] (A ⊗[ℂ] A) :=
      (LinearMap.lTensor A ((LinearMap.mul' ℂ A).comp (LinearMap.lTensor A (antipode Q)))).comp
        (TensorProduct.assoc ℂ A A A).toLinearMap
    have hg := congr_arg g hcoT4'
    have hgl : g (T2r Q ((TensorProduct.assoc ℂ A A A).symm (x ⊗ₜ[ℂ] T4 Q (c ⊗ₜ[ℂ] a)))) =
        (AlgMultiplier.tensorOneMul x).fst
          (Q.T1 ((LinearMap.lTensor A (antipode Q)) (T4 Q (c ⊗ₜ[ℂ] a)))) := by
      obtain ⟨n, ws, zs, hwz⟩ := TensorProduct.exists_sum_tmul_eq (T4 Q (c ⊗ₜ[ℂ] a))
      rw [hwz, TensorProduct.tmul_sum, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hlhs_i : g (T2r Q ((TensorProduct.assoc ℂ A A A).symm (x ⊗ₜ[ℂ] (ws i ⊗ₜ[ℂ] zs i)))) =
          (LinearMap.lTensor A (LinearMap.mul' ℂ A))
            (TensorProduct.assoc ℂ A A A (Q.T2 (x ⊗ₜ[ℂ] ws i) ⊗ₜ[ℂ] antipode Q (zs i))) := by
        have hstep : ∀ u : A ⊗[ℂ] A,
            g (u ⊗ₜ[ℂ] zs i) =
              (LinearMap.lTensor A (LinearMap.mul' ℂ A))
                (TensorProduct.assoc ℂ A A A (u ⊗ₜ[ℂ] antipode Q (zs i))) := by
          intro u
          induction u using TensorProduct.induction_on with
          | zero => simp
          | tmul p q => simp [g]
          | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
        simpa [T2r] using hstep (Q.T2 (x ⊗ₜ[ℂ] ws i))
      rw [hlhs_i, mul_lTensor_assoc_eq_oneTensorMul_snd, oneTensorMul_snd_T2_eq_tensorOneMul_fst_T1]
      rfl
    have hgr : g ((TensorProduct.assoc ℂ A A A).symm
        ((LinearMap.lTensor A ((T4 Q).toLinearMap.comp (TensorProduct.mk ℂ A A c)))
          (Q.T2 (x ⊗ₜ[ℂ] a)))) =
        (AlgMultiplier.tensorOneMul x).fst (a ⊗ₜ[ℂ] antipode Q c) := by
      obtain ⟨n, ps, qs, hpq⟩ := TensorProduct.exists_sum_tmul_eq (Q.T2 (x ⊗ₜ[ℂ] a))
      rw [hpq, map_sum, map_sum, map_sum]
      have hterm : ∀ i : Fin n,
          g ((TensorProduct.assoc ℂ A A A).symm
            ((LinearMap.lTensor A ((T4 Q).toLinearMap.comp (TensorProduct.mk ℂ A A c)))
              (ps i ⊗ₜ[ℂ] qs i))) =
            (counit Q (qs i) • ps i) ⊗ₜ[ℂ] antipode Q c := by
        intro i
        simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply, LinearMap.lTensor_tmul, TensorProduct.mk_apply,
          antipode_T4, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      simp_rw [hterm]
      rw [← TensorProduct.sum_tmul]
      have hsum : ∑ i : Fin n, counit Q (qs i) • ps i = x * a := by
        have := counit_T2 Q x a
        rw [hpq, map_sum, map_sum] at this
        exact this
      rw [hsum]
      rfl
    rw [hgl, hgr] at hg
    exact hg.symm
  exact cancel_rTensor_mulLeft Q hx

private lemma T2_symm_antipode (Q : AlgebraicQuantumGroup A) (c b : A) :
    Q.T2.symm (antipode Q c ⊗ₜ[ℂ] b) = (LinearMap.rTensor A (antipode Q)) (T3 Q (b ⊗ₜ[ℂ] c)) := by
  apply Q.T2.injective
  rw [LinearEquiv.apply_symm_apply]
  have hy : ∀ y : A,
      (AlgMultiplier.oneTensorMul y).snd (antipode Q c ⊗ₜ[ℂ] b) =
        (AlgMultiplier.oneTensorMul y).snd
          (Q.T2 ((LinearMap.rTensor A (antipode Q)) (T3 Q (b ⊗ₜ[ℂ] c)))) := by
    intro y
    have hcoT3 : ∀ d : A,
        (LinearMap.rTensor (A ⊗[ℂ] A) (LinearMap.mulLeft ℂ d))
          (TensorProduct.assoc ℂ A A A (T1l Q (T3 Q (b ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] y))) =
        (LinearMap.rTensor (A ⊗[ℂ] A) (LinearMap.mulLeft ℂ d))
          (TensorProduct.assoc ℂ A A A
            ((LinearMap.rTensor A ((T3 Q).toLinearMap.comp ((TensorProduct.mk ℂ A A).flip c)))
              (Q.T1 (b ⊗ₜ[ℂ] y)))) := by
      intro d
      have h0 := congr_arg
        (fun t => (LinearMap.rTensor (A ⊗[ℂ] A) (LinearMap.mulRight ℂ c))
          (TensorProduct.assoc ℂ A A A t))
        (coassoc_equiv Q ((d ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] y))
      have hr : (LinearMap.rTensor (A ⊗[ℂ] A) (LinearMap.mulRight ℂ c))
          (TensorProduct.assoc ℂ A A A (T1l Q (T2r Q ((d ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] y)))) =
          (LinearMap.rTensor (A ⊗[ℂ] A) (LinearMap.mulLeft ℂ d))
            (TensorProduct.assoc ℂ A A A (T1l Q (T3 Q (b ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] y))) := by
        have hcomm : ∀ (f : A →ₗ[ℂ] A) (w : A ⊗[ℂ] A),
            (LinearMap.rTensor (A ⊗[ℂ] A) f)
              (TensorProduct.assoc ℂ A A A (T1l Q (w ⊗ₜ[ℂ] y))) =
              TensorProduct.assoc ℂ A A A (T1l Q ((LinearMap.rTensor A f w) ⊗ₜ[ℂ] y)) := by
          intro f w
          induction w using TensorProduct.induction_on with
          | zero => simp
          | tmul p q =>
            simp only [T1l, LinearEquiv.trans_apply, TensorProduct.assoc_tmul,
              LinearEquiv.apply_symm_apply, LinearEquiv.lTensor_tmul, LinearMap.rTensor_tmul]
          | add w₁ w₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
        change (LinearMap.rTensor (A ⊗[ℂ] A) (LinearMap.mulRight ℂ c))
          (TensorProduct.assoc ℂ A A A (T1l Q (Q.T2 (d ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] y))) = _
        rw [hcomm, hcomm]
        congr 3
        exact tensorOneMul_snd_T2_eq_tensorOneMul_fst_T3 Q d b c
      have hl : (LinearMap.rTensor (A ⊗[ℂ] A) (LinearMap.mulRight ℂ c))
          (TensorProduct.assoc ℂ A A A (T2r Q (T1l Q ((d ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] y)))) =
          (LinearMap.rTensor (A ⊗[ℂ] A) (LinearMap.mulLeft ℂ d))
            (TensorProduct.assoc ℂ A A A
              ((LinearMap.rTensor A ((T3 Q).toLinearMap.comp ((TensorProduct.mk ℂ A A).flip c)))
                (Q.T1 (b ⊗ₜ[ℂ] y)))) := by
        obtain ⟨n, ps, qs, hpq⟩ := TensorProduct.exists_sum_tmul_eq (Q.T1 (b ⊗ₜ[ℂ] y))
        have hT1l : T1l Q ((d ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] y) = ∑ i : Fin n, (d ⊗ₜ[ℂ] ps i) ⊗ₜ[ℂ] qs i := by
          simp only [T1l, LinearEquiv.trans_apply, TensorProduct.assoc_tmul, LinearEquiv.lTensor_tmul]
          rw [hpq, TensorProduct.tmul_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => rfl
        rw [hT1l, hpq, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hcomm2 : ∀ (f : A →ₗ[ℂ] A) (q : A) (w : A ⊗[ℂ] A),
            (LinearMap.rTensor (A ⊗[ℂ] A) f) (TensorProduct.assoc ℂ A A A (w ⊗ₜ[ℂ] q)) =
              TensorProduct.assoc ℂ A A A ((LinearMap.rTensor A f w) ⊗ₜ[ℂ] q) := by
          intro f q w
          induction w using TensorProduct.induction_on with
          | zero => simp
          | tmul u v => simp
          | add w₁ w₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
        change (LinearMap.rTensor (A ⊗[ℂ] A) (LinearMap.mulRight ℂ c))
          (TensorProduct.assoc ℂ A A A (Q.T2 (d ⊗ₜ[ℂ] ps i) ⊗ₜ[ℂ] qs i)) = _
        simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearMap.flip_apply, TensorProduct.mk_apply]
        rw [hcomm2, hcomm2]
        congr 2
        exact tensorOneMul_snd_T2_eq_tensorOneMul_fst_T3 Q d (ps i) c
      rw [← hl, ← hr, h0.symm]
    have hcoT3' : T1l Q (T3 Q (b ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] y) =
        (LinearMap.rTensor A ((T3 Q).toLinearMap.comp ((TensorProduct.mk ℂ A A).flip c)))
          (Q.T1 (b ⊗ₜ[ℂ] y)) :=
      (TensorProduct.assoc ℂ A A A).injective (cancel_rTensor_mulLeft Q hcoT3)
    let g : ((A ⊗[ℂ] A) ⊗[ℂ] A) →ₗ[ℂ] (A ⊗[ℂ] A) :=
      LinearMap.rTensor A ((LinearMap.mul' ℂ A).comp (LinearMap.rTensor A (antipode Q)))
    have hg := congr_arg g hcoT3'
    have hgl : g (T1l Q (T3 Q (b ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] y)) =
        (AlgMultiplier.oneTensorMul y).snd
          (Q.T2 ((LinearMap.rTensor A (antipode Q)) (T3 Q (b ⊗ₜ[ℂ] c)))) := by
      obtain ⟨n, ws, zs, hwz⟩ := TensorProduct.exists_sum_tmul_eq (T3 Q (b ⊗ₜ[ℂ] c))
      rw [hwz, TensorProduct.sum_tmul, map_sum, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hstep : ∀ u : A ⊗[ℂ] A,
          g ((TensorProduct.assoc ℂ A A A).symm (ws i ⊗ₜ[ℂ] u)) =
            (AlgMultiplier.tensorOneMul (antipode Q (ws i))).fst u := by
        intro u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | tmul p q => simp [g, AlgMultiplier.tensorOneMul]
        | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
      have hlhs_i : g (T1l Q ((ws i ⊗ₜ[ℂ] zs i) ⊗ₜ[ℂ] y)) =
          (AlgMultiplier.tensorOneMul (antipode Q (ws i))).fst (Q.T1 (zs i ⊗ₜ[ℂ] y)) := by
        simpa [T1l] using hstep (Q.T1 (zs i ⊗ₜ[ℂ] y))
      rw [hlhs_i, ← oneTensorMul_snd_T2_eq_tensorOneMul_fst_T1]
      rfl
    have hgr : g ((LinearMap.rTensor A ((T3 Q).toLinearMap.comp ((TensorProduct.mk ℂ A A).flip c)))
        (Q.T1 (b ⊗ₜ[ℂ] y))) =
        (AlgMultiplier.oneTensorMul y).snd (antipode Q c ⊗ₜ[ℂ] b) := by
      obtain ⟨n, ps, qs, hpq⟩ := TensorProduct.exists_sum_tmul_eq (Q.T1 (b ⊗ₜ[ℂ] y))
      rw [hpq, map_sum, map_sum]
      have hterm : ∀ i : Fin n,
          g ((LinearMap.rTensor A ((T3 Q).toLinearMap.comp ((TensorProduct.mk ℂ A A).flip c)))
            (ps i ⊗ₜ[ℂ] qs i)) =
            antipode Q c ⊗ₜ[ℂ] (counit Q (ps i) • qs i) := by
        intro i
        simp only [g, LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearMap.flip_apply, TensorProduct.mk_apply, antipode_T3, TensorProduct.smul_tmul]
      simp_rw [hterm]
      rw [← TensorProduct.tmul_sum]
      have hsum : ∑ i : Fin n, counit Q (ps i) • qs i = b * y := by
        have := counit_T1 Q b y
        rw [hpq, map_sum, map_sum] at this
        exact this
      rw [hsum]
      rfl
    rw [hgl, hgr] at hg
    exact hg.symm
  exact cancel_lTensor_mulRight Q hy

end CounitAntipode

section IntegralDualityAndSlicing

variable {A : Type u} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [StarModule ℂ A]

private lemma oneTensorMul_S_T1_symm (Q : AlgebraicQuantumGroup A) (a b y : A) :
    (AlgMultiplier.oneTensorMul (antipode Q b)).fst (Q.T1.symm (a ⊗ₜ[ℂ] y)) =
      (AlgMultiplier.oneTensorMul y).snd ((LinearMap.lTensor A (antipode Q)) (Q.T1 (a ⊗ₜ[ℂ] b))) := by
  obtain ⟨c, rfl⟩ := antipode_surjective Q y
  rw [T1_symm_antipode]
  have hleft : ∀ w : A ⊗[ℂ] A,
      (AlgMultiplier.oneTensorMul (antipode Q b)).fst ((LinearMap.lTensor A (antipode Q)) w) =
        (LinearMap.lTensor A (antipode Q)) ((AlgMultiplier.oneTensorMul b).snd w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [AlgMultiplier.oneTensorMul, antipode_mul]
    | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hright : ∀ w : A ⊗[ℂ] A,
      (LinearMap.lTensor A (antipode Q)) ((AlgMultiplier.oneTensorMul c).fst w) =
        (AlgMultiplier.oneTensorMul (antipode Q c)).snd ((LinearMap.lTensor A (antipode Q)) w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [AlgMultiplier.oneTensorMul, antipode_mul]
    | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [hleft, ← oneTensorMul_fst_T1_eq_oneTensorMul_snd_T4, hright]

private lemma tensorOneMul_S_T2_symm (Q : AlgebraicQuantumGroup A) (x a b : A) :
    (AlgMultiplier.tensorOneMul (antipode Q a)).snd (Q.T2.symm (x ⊗ₜ[ℂ] b)) =
      (AlgMultiplier.tensorOneMul x).fst ((LinearMap.rTensor A (antipode Q)) (Q.T2 (a ⊗ₜ[ℂ] b))) := by
  obtain ⟨c, rfl⟩ := antipode_surjective Q x
  rw [T2_symm_antipode]
  have hleft : ∀ w : A ⊗[ℂ] A,
      (AlgMultiplier.tensorOneMul (antipode Q a)).snd ((LinearMap.rTensor A (antipode Q)) w) =
        (LinearMap.rTensor A (antipode Q)) ((AlgMultiplier.tensorOneMul a).fst w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [AlgMultiplier.tensorOneMul, antipode_mul]
    | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hright : ∀ w : A ⊗[ℂ] A,
      (LinearMap.rTensor A (antipode Q)) ((AlgMultiplier.tensorOneMul c).snd w) =
        (AlgMultiplier.tensorOneMul (antipode Q c)).fst ((LinearMap.rTensor A (antipode Q)) w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [AlgMultiplier.tensorOneMul, antipode_mul]
    | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [hleft, ← tensorOneMul_snd_T2_eq_tensorOneMul_fst_T3, hright]

private lemma star_map_of_pos (Q : AlgebraicQuantumGroup A) (ω : A →ₗ[ℂ] ℂ)
    (hpos : ∀ z : A, 0 ≤ ω (star z * z)) (z : A) :
    ω (star z) = star (ω z) := by
  have hprod : ∀ x y : A, ω (star y * x) = star (ω (star x * y)) := by
    intro x y
    have hreal : ∀ u : A, (starRingEnd ℂ) (ω (star u * u)) = ω (star u * u) := fun u =>
      Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp (hpos u)).2.symm
    have h1 := hreal (x + y)
    have h2 := hreal (x + Complex.I • y)
    have hx := hreal x
    have hy := hreal y
    have hxy1 : star (x + y) * (x + y) =
        star x * x + star y * x + star x * y + star y * y := by
      rw [star_add, add_mul, mul_add, mul_add]; abel
    have hxy2 : star (x + Complex.I • y) * (x + Complex.I • y) =
        star x * x - Complex.I • (star y * x) + Complex.I • (star x * y) + star y * y := by
      rw [star_add, star_smul, Complex.star_def, Complex.conj_I, neg_smul,
        add_mul, mul_add, mul_add, neg_mul, neg_mul, smul_mul_assoc, smul_mul_assoc,
        mul_smul_comm, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
      abel
    rw [hxy1] at h1
    simp only [map_add] at h1
    rw [hxy2] at h2
    simp only [map_add, map_sub, map_smul, smul_eq_mul, map_mul, Complex.conj_I] at h2
    have hadd : (starRingEnd ℂ) (ω (star x * y)) + (starRingEnd ℂ) (ω (star y * x)) =
        ω (star x * y) + ω (star y * x) := by
      linear_combination h1 - hx - hy
    have hsubI : -Complex.I * (starRingEnd ℂ) (ω (star x * y)) +
        Complex.I * (starRingEnd ℂ) (ω (star y * x)) =
        Complex.I * ω (star x * y) - Complex.I * ω (star y * x) := by
      linear_combination h2 - hx - hy
    have hsub : (starRingEnd ℂ) (ω (star x * y)) - (starRingEnd ℂ) (ω (star y * x)) =
        -ω (star x * y) + ω (star y * x) := by
      have hmul := congr_arg (fun w => Complex.I * w) hsubI
      linear_combination hmul -
        Complex.I_mul_I * (-(starRingEnd ℂ) (ω (star x * y)) +
          (starRingEnd ℂ) (ω (star y * x)) - ω (star x * y) + ω (star y * x))
    have hfin : 2 * ω (star y * x) = 2 * (starRingEnd ℂ) (ω (star x * y)) := by
      linear_combination -(hadd + hsub)
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hfin
  obtain ⟨n, xs, ys, hxy⟩ := exists_sum_mul_eq Q z
  rw [← hxy, star_sum, map_sum, map_sum, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hprod (star (xs i)) (ys i)
  simpa [star_mul, star_star] using this

private lemma rightIntegral_star (Q : AlgebraicQuantumGroup A) (z : A) :
    Q.rightIntegral (star z) = star (Q.rightIntegral z) :=
  star_map_of_pos Q Q.rightIntegral Q.rightIntegral_pos z

private lemma leftIntegral_star (Q : AlgebraicQuantumGroup A) (z : A) :
    Q.leftIntegral (star z) = star (Q.leftIntegral z) :=
  star_map_of_pos Q Q.leftIntegral Q.leftIntegral_pos z

private lemma rightInvariant_T4 (Q : AlgebraicQuantumGroup A) (b a : A) :
    (TensorProduct.lid ℂ A) ((LinearMap.rTensor A Q.rightIntegral) (T4 Q (b ⊗ₜ[ℂ] a))) =
      Q.rightIntegral a • b := by
  have hstar : ∀ w : A ⊗[ℂ] A,
      (TensorProduct.lid ℂ A) ((LinearMap.rTensor A Q.rightIntegral) (star w)) =
        star ((TensorProduct.lid ℂ A) ((LinearMap.rTensor A Q.rightIntegral) w)) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp only [TensorProduct.star_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        rightIntegral_star, star_smul]
    | add w₁ w₂ h₁ h₂ => simp only [star_add, map_add, h₁, h₂]
  rw [T4_tmul, hstar, Q.rightInvariant, star_smul, rightIntegral_star, star_star, star_star]

private lemma leftInvariant_T3 (Q : AlgebraicQuantumGroup A) (a b : A) :
    (TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.leftIntegral) (T3 Q (a ⊗ₜ[ℂ] b))) =
      Q.leftIntegral a • b := by
  have hstar : ∀ w : A ⊗[ℂ] A,
      (TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.leftIntegral) (star w)) =
        star ((TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.leftIntegral) w)) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp only [TensorProduct.star_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
        leftIntegral_star, star_smul]
    | add w₁ w₂ h₁ h₂ => simp only [star_add, map_add, h₁, h₂]
  rw [T3_tmul, hstar, Q.leftInvariant, star_smul, leftIntegral_star, star_star, star_star]

private lemma psi_slice_T3_eq (Q : AlgebraicQuantumGroup A) (a b w : A) :
    (TensorProduct.lid ℂ A) ((LinearMap.rTensor A Q.rightIntegral)
      ((AlgMultiplier.oneTensorMul (antipode Q b)).fst (T3 Q (w ⊗ₜ[ℂ] antipode Q a)))) =
      (TensorProduct.lid ℂ A) ((LinearMap.rTensor A (Q.rightIntegral.comp (LinearMap.mulLeft ℂ w)))
        ((LinearMap.lTensor A (antipode Q)) (Q.T1 (antipode Q a ⊗ₜ[ℂ] b)))) := by
  apply sub_eq_zero.mp
  apply Q.nonDegenerate.1
  intro y
  rw [sub_mul]
  have hlhs_y : ∀ (f : A →ₗ[ℂ] ℂ) (u : A ⊗[ℂ] A),
      ((TensorProduct.lid ℂ A) ((LinearMap.rTensor A f) u)) * y =
        (TensorProduct.lid ℂ A) ((LinearMap.rTensor A f) ((AlgMultiplier.oneTensorMul y).snd u)) := by
    intro f u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [AlgMultiplier.oneTensorMul, smul_mul_assoc]
    | add u₁ u₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
  rw [hlhs_y, hlhs_y]
  obtain ⟨n, ps, qs, hpq⟩ := TensorProduct.exists_sum_tmul_eq (Q.T1.symm (antipode Q a ⊗ₜ[ℂ] y))
  have hT1 : ∑ i : Fin n, Q.T1 (ps i ⊗ₜ[ℂ] qs i) = antipode Q a ⊗ₜ[ℂ] y := by
    rw [← map_sum, ← hpq, LinearEquiv.apply_symm_apply]
  have hprod : (AlgMultiplier.oneTensorMul y).snd
      ((AlgMultiplier.oneTensorMul (antipode Q b)).fst (T3 Q (w ⊗ₜ[ℂ] antipode Q a))) =
      ∑ i : Fin n, (AlgMultiplier.oneTensorMul (qs i)).snd
        (T4 Q (antipode Q b ⊗ₜ[ℂ] (w * ps i))) := by
    have h1 : (AlgMultiplier.oneTensorMul y).snd (T3 Q (w ⊗ₜ[ℂ] antipode Q a)) =
        (Q.comul w).fst (antipode Q a ⊗ₜ[ℂ] y) := by
      apply ofAlg_injective (isNonDegenerate_tensor Q)
      rw [← ofAlg_mul_right (isNonDegenerate_tensor Q), ← mul_ofAlg (isNonDegenerate_tensor Q),
        T3_spec, mul_assoc_mult, tensorOneMul_comm_oneTensorMul]
    have h2 : (AlgMultiplier.oneTensorMul y).snd
        ((AlgMultiplier.oneTensorMul (antipode Q b)).fst (T3 Q (w ⊗ₜ[ℂ] antipode Q a))) =
        (AlgMultiplier.oneTensorMul (antipode Q b)).fst
          ((AlgMultiplier.oneTensorMul y).snd (T3 Q (w ⊗ₜ[ℂ] antipode Q a))) := by
      apply ofAlg_injective (isNonDegenerate_tensor Q)
      rw [← ofAlg_mul_right (isNonDegenerate_tensor Q), ← mul_ofAlg (isNonDegenerate_tensor Q),
        ← mul_ofAlg (isNonDegenerate_tensor Q), ← ofAlg_mul_right (isNonDegenerate_tensor Q),
        mul_assoc_mult]
    rw [h2, h1, ← hT1, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← T1_mul_left, oneTensorMul_fst_T1_eq_oneTensorMul_snd_T4]
  rw [hprod, map_sum, map_sum]
  have hterm : ∀ i : Fin n,
      (TensorProduct.lid ℂ A) ((LinearMap.rTensor A Q.rightIntegral)
        ((AlgMultiplier.oneTensorMul (qs i)).snd (T4 Q (antipode Q b ⊗ₜ[ℂ] (w * ps i))))) =
        Q.rightIntegral (w * ps i) • (antipode Q b * qs i) := by
    intro i
    have hstep : ∀ u : A ⊗[ℂ] A,
        (TensorProduct.lid ℂ A) ((LinearMap.rTensor A Q.rightIntegral)
          ((AlgMultiplier.oneTensorMul (qs i)).snd u)) =
          ((TensorProduct.lid ℂ A) ((LinearMap.rTensor A Q.rightIntegral) u)) * qs i := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp [AlgMultiplier.oneTensorMul, smul_mul_assoc]
      | add u₁ u₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
    rw [hstep, rightInvariant_T4, smul_mul_assoc]
  simp_rw [hterm]
  rw [← oneTensorMul_S_T1_symm, hpq, map_sum, map_sum, map_sum]
  have hmatch : ∀ i : Fin n,
      (TensorProduct.lid ℂ A) ((LinearMap.rTensor A (Q.rightIntegral.comp (LinearMap.mulLeft ℂ w)))
        ((AlgMultiplier.oneTensorMul (antipode Q b)).fst (ps i ⊗ₜ[ℂ] qs i))) =
        Q.rightIntegral (w * ps i) • (antipode Q b * qs i) := fun i => by
    simp [AlgMultiplier.oneTensorMul]
  simp_rw [hmatch, sub_self]

private lemma phi_slice_T4_eq (Q : AlgebraicQuantumGroup A) (a b w : A) :
    (TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.leftIntegral)
      ((AlgMultiplier.tensorOneMul (antipode Q a)).snd (T4 Q (antipode Q b ⊗ₜ[ℂ] w)))) =
      (TensorProduct.rid ℂ A) ((LinearMap.lTensor A (Q.leftIntegral.comp (LinearMap.mulRight ℂ w)))
        ((LinearMap.rTensor A (antipode Q)) (Q.T2 (a ⊗ₜ[ℂ] antipode Q b)))) := by
  apply sub_eq_zero.mp
  apply Q.nonDegenerate.2
  intro x
  rw [mul_sub]
  have hlhs_x : ∀ (f : A →ₗ[ℂ] ℂ) (u : A ⊗[ℂ] A),
      x * ((TensorProduct.rid ℂ A) ((LinearMap.lTensor A f) u)) =
        (TensorProduct.rid ℂ A) ((LinearMap.lTensor A f) ((AlgMultiplier.tensorOneMul x).fst u)) := by
    intro f u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [AlgMultiplier.tensorOneMul, mul_smul_comm]
    | add u₁ u₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
  rw [hlhs_x, hlhs_x]
  obtain ⟨n, rs, ss, hrs⟩ := TensorProduct.exists_sum_tmul_eq (Q.T2.symm (x ⊗ₜ[ℂ] antipode Q b))
  have hT2 : ∑ i : Fin n, Q.T2 (rs i ⊗ₜ[ℂ] ss i) = x ⊗ₜ[ℂ] antipode Q b := by
    rw [← map_sum, ← hrs, LinearEquiv.apply_symm_apply]
  have hprod : (AlgMultiplier.tensorOneMul x).fst
      ((AlgMultiplier.tensorOneMul (antipode Q a)).snd (T4 Q (antipode Q b ⊗ₜ[ℂ] w))) =
      ∑ i : Fin n, (AlgMultiplier.tensorOneMul (rs i)).fst
        (T3 Q ((ss i * w) ⊗ₜ[ℂ] antipode Q a)) := by
    have h1 : (AlgMultiplier.tensorOneMul x).fst (T4 Q (antipode Q b ⊗ₜ[ℂ] w)) =
        (Q.comul w).snd (x ⊗ₜ[ℂ] antipode Q b) := by
      apply ofAlg_injective (isNonDegenerate_tensor Q)
      rw [← mul_ofAlg (isNonDegenerate_tensor Q), ← ofAlg_mul_right (isNonDegenerate_tensor Q),
        T4_spec, ← mul_assoc_mult, tensorOneMul_comm_oneTensorMul]
    have h2 : (AlgMultiplier.tensorOneMul x).fst
        ((AlgMultiplier.tensorOneMul (antipode Q a)).snd (T4 Q (antipode Q b ⊗ₜ[ℂ] w))) =
        (AlgMultiplier.tensorOneMul (antipode Q a)).snd
          ((AlgMultiplier.tensorOneMul x).fst (T4 Q (antipode Q b ⊗ₜ[ℂ] w))) := by
      apply ofAlg_injective (isNonDegenerate_tensor Q)
      rw [← mul_ofAlg (isNonDegenerate_tensor Q), ← ofAlg_mul_right (isNonDegenerate_tensor Q),
        ← ofAlg_mul_right (isNonDegenerate_tensor Q), ← mul_ofAlg (isNonDegenerate_tensor Q),
        mul_assoc_mult]
    rw [h2, h1, ← hT2, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← T2_mul_right, tensorOneMul_snd_T2_eq_tensorOneMul_fst_T3]
  rw [hprod, map_sum, map_sum]
  have hterm : ∀ i : Fin n,
      (TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.leftIntegral)
        ((AlgMultiplier.tensorOneMul (rs i)).fst (T3 Q ((ss i * w) ⊗ₜ[ℂ] antipode Q a)))) =
        Q.leftIntegral (ss i * w) • (rs i * antipode Q a) := by
    intro i
    have hstep : ∀ u : A ⊗[ℂ] A,
        (TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.leftIntegral)
          ((AlgMultiplier.tensorOneMul (rs i)).fst u)) =
          rs i * ((TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.leftIntegral) u)) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp [AlgMultiplier.tensorOneMul, mul_smul_comm]
      | add u₁ u₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
    rw [hstep, leftInvariant_T3, mul_smul_comm]
  simp_rw [hterm]
  rw [← tensorOneMul_S_T2_symm, hrs, map_sum, map_sum, map_sum]
  have hmatch : ∀ i : Fin n,
      (TensorProduct.rid ℂ A) ((LinearMap.lTensor A (Q.leftIntegral.comp (LinearMap.mulRight ℂ w)))
        ((AlgMultiplier.tensorOneMul (antipode Q a)).snd (rs i ⊗ₜ[ℂ] ss i))) =
        Q.leftIntegral (ss i * w) • (rs i * antipode Q a) := fun i => by
    simp [AlgMultiplier.tensorOneMul]
  simp_rw [hmatch, sub_self]

private lemma psi_phi_duality_identity (Q : AlgebraicQuantumGroup A) (a b w : A) :
    Q.rightIntegral (w * (TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.leftIntegral)
      ((LinearMap.lTensor A (antipode Q)) (Q.T1 (antipode Q a ⊗ₜ[ℂ] b))))) =
      Q.leftIntegral ((TensorProduct.lid ℂ A) ((LinearMap.rTensor A Q.rightIntegral)
        ((LinearMap.rTensor A (antipode Q)) (Q.T2 (a ⊗ₜ[ℂ] antipode Q b)))) * w) := by
  have hcomm : ∀ (f g : A →ₗ[ℂ] ℂ) (u : A ⊗[ℂ] A),
      g ((TensorProduct.lid ℂ A) ((LinearMap.rTensor A f) u)) =
        f ((TensorProduct.rid ℂ A) ((LinearMap.lTensor A g) u)) := by
    intro f g u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [mul_comm]
    | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  have h1 := congr_arg Q.leftIntegral (psi_slice_T3_eq Q a b w)
  have h2 := congr_arg Q.rightIntegral (phi_slice_T4_eq Q a b w)
  rw [oneTensorMul_fst_T3_eq_tensorOneMul_snd_T4] at h1
  rw [hcomm Q.rightIntegral Q.leftIntegral] at h1
  rw [h2] at h1
  rw [hcomm (Q.rightIntegral.comp (LinearMap.mulLeft ℂ w)) Q.leftIntegral] at h1
  rw [← hcomm Q.rightIntegral (Q.leftIntegral.comp (LinearMap.mulRight ℂ w))] at h1
  exact h1.symm

private lemma exists_psi_right_eq_phi_left (Q : AlgebraicQuantumGroup A) (b : A) :
    ∃ b' : A, ∀ w : A, Q.rightIntegral (w * b) = Q.leftIntegral (b' * w) := by
  obtain ⟨u, hu⟩ := exists_leftIntegral_eq_one Q
  obtain ⟨u', rfl⟩ := antipode_surjective Q u
  obtain ⟨n, cs, ds, hcd⟩ := TensorProduct.exists_sum_tmul_eq (Q.T1.symm (b ⊗ₜ[ℂ] u'))
  have has : ∀ i : Fin n, ∃ a : A, antipode Q a = cs i := fun i => antipode_surjective Q (cs i)
  choose as has using has
  have hsum_b : ∑ i : Fin n,
      (TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.leftIntegral)
        ((LinearMap.lTensor A (antipode Q)) (Q.T1 (antipode Q (as i) ⊗ₜ[ℂ] ds i)))) = b := by
    simp_rw [has]
    rw [← map_sum, ← map_sum, ← map_sum, ← map_sum, ← hcd, LinearEquiv.apply_symm_apply]
    simp [hu]
  refine ⟨∑ i : Fin n, (TensorProduct.lid ℂ A) ((LinearMap.rTensor A Q.rightIntegral)
      ((LinearMap.rTensor A (antipode Q)) (Q.T2 (as i ⊗ₜ[ℂ] antipode Q (ds i))))), fun w => ?_⟩
  rw [← hsum_b, Finset.mul_sum, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => psi_phi_duality_identity Q (as i) (ds i) w

private lemma exists_phi_left_eq_psi_right (Q : AlgebraicQuantumGroup A) (p : A) :
    ∃ γ : A, ∀ w : A, Q.leftIntegral (p * w) = Q.rightIntegral (w * γ) := by
  obtain ⟨u, hu⟩ := exists_rightIntegral_eq_one Q
  obtain ⟨u', rfl⟩ := antipode_surjective Q u
  obtain ⟨n, as, cs, hac⟩ := TensorProduct.exists_sum_tmul_eq (Q.T2.symm (u' ⊗ₜ[ℂ] p))
  have hbs : ∀ i : Fin n, ∃ b : A, antipode Q b = cs i := fun i => antipode_surjective Q (cs i)
  choose bs hbs using hbs
  have hsum_p : ∑ i : Fin n,
      (TensorProduct.lid ℂ A) ((LinearMap.rTensor A Q.rightIntegral)
        ((LinearMap.rTensor A (antipode Q)) (Q.T2 (as i ⊗ₜ[ℂ] antipode Q (bs i))))) = p := by
    simp_rw [hbs]
    rw [← map_sum, ← map_sum, ← map_sum, ← map_sum, ← hac, LinearEquiv.apply_symm_apply]
    simp [hu]
  refine ⟨∑ i : Fin n, (TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.leftIntegral)
      ((LinearMap.lTensor A (antipode Q)) (Q.T1 (antipode Q (as i) ⊗ₜ[ℂ] bs i)))), fun w => ?_⟩
  rw [← hsum_p, Finset.sum_mul, Finset.mul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => (psi_phi_duality_identity Q (as i) (bs i) w).symm

private lemma Lambda_inner (Q : AlgebraicQuantumGroup A) (a b : A) :
    ⟪Q.Lambda a, Q.Lambda b⟫_ℂ = Q.rightIntegral (star a * b) := by
  change ⟪((Q.toPreL2 a : PreL2 Q) : L2 Q), ((Q.toPreL2 b : PreL2 Q) : L2 Q)⟫_ℂ = _
  rw [UniformSpace.Completion.inner_coe]
  rfl

private lemma Lambda₂_inner (Q : AlgebraicQuantumGroup A) (w₁ w₂ : A ⊗[ℂ] A) :
    ⟪Q.Lambda₂ w₁, Q.Lambda₂ w₂⟫_ℂ = Q.rightIntegral₂ (star w₁ * w₂) := by
  induction w₁ using TensorProduct.induction_on with
  | zero => simp
  | tmul x₁ y₁ =>
    induction w₂ using TensorProduct.induction_on with
    | zero => simp
    | tmul x₂ y₂ =>
      change ⟪((Q.Lambda x₁ ⊗ₜ[ℂ] Q.Lambda y₁ : L2 Q ⊗[ℂ] L2 Q) : L2Tensor Q),
        ((Q.Lambda x₂ ⊗ₜ[ℂ] Q.Lambda y₂ : L2 Q ⊗[ℂ] L2 Q) : L2Tensor Q)⟫_ℂ =
        Q.rightIntegral₂ (star (x₁ ⊗ₜ[ℂ] y₁) * (x₂ ⊗ₜ[ℂ] y₂))
      rw [UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul, Lambda_inner, Lambda_inner]
      simp [rightIntegral₂, TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    | add w₂₁ w₂₂ h₁ h₂ => simp only [map_add, inner_add_right, mul_add, h₁, h₂]
  | add w₁₁ w₁₂ h₁ h₂ => simp only [map_add, inner_add_left, star_add, add_mul, h₁, h₂]

private lemma denseRange_Lambda (Q : AlgebraicQuantumGroup A) : DenseRange Q.Lambda :=
  UniformSpace.Completion.denseRange_coe.comp Q.toPreL2.surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

private lemma denseRange_Lambda₂ (Q : AlgebraicQuantumGroup A) : DenseRange Q.Lambda₂ := by
  have h_alg : DenseRange (TensorProduct.map Q.Lambda Q.Lambda) := by
    intro w
    rw [Metric.mem_closure_range_iff]
    induction w using TensorProduct.induction_on with
    | zero => intro ε hε; exact ⟨0, by simpa using hε⟩
    | tmul x y =>
      intro ε hε
      obtain ⟨a, ha⟩ := Metric.mem_closure_range_iff.mp (denseRange_Lambda Q x)
        (ε / (2 * (‖y‖ + 1))) (by positivity)
      obtain ⟨b, hb⟩ := Metric.mem_closure_range_iff.mp (denseRange_Lambda Q y)
        (ε / (2 * (‖Q.Lambda a‖ + 1))) (by positivity)
      refine ⟨a ⊗ₜ[ℂ] b, ?_⟩
      rw [TensorProduct.map_tmul, dist_eq_norm]
      have hsplit : x ⊗ₜ[ℂ] y - Q.Lambda a ⊗ₜ[ℂ] Q.Lambda b =
          (x - Q.Lambda a) ⊗ₜ[ℂ] y + Q.Lambda a ⊗ₜ[ℂ] (y - Q.Lambda b) := by
        rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel
      rw [hsplit]
      have hda : ‖x - Q.Lambda a‖ < ε / (2 * (‖y‖ + 1)) := by simpa [dist_eq_norm] using ha
      have hdb : ‖y - Q.Lambda b‖ < ε / (2 * (‖Q.Lambda a‖ + 1)) := by simpa [dist_eq_norm] using hb
      have h1 : ‖x - Q.Lambda a‖ * ‖y‖ < ε / 2 := by
        calc ‖x - Q.Lambda a‖ * ‖y‖
            ≤ ‖x - Q.Lambda a‖ * (‖y‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
          _ < (ε / (2 * (‖y‖ + 1))) * (‖y‖ + 1) := mul_lt_mul_of_pos_right hda (by positivity)
          _ = ε / 2 := by
              have hne : ‖y‖ + 1 ≠ 0 := by positivity
              field_simp
      have h2 : ‖Q.Lambda a‖ * ‖y - Q.Lambda b‖ < ε / 2 := by
        calc ‖Q.Lambda a‖ * ‖y - Q.Lambda b‖
            ≤ (‖Q.Lambda a‖ + 1) * ‖y - Q.Lambda b‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (‖Q.Lambda a‖ + 1) * (ε / (2 * (‖Q.Lambda a‖ + 1))) :=
              mul_lt_mul_of_pos_left hdb (by positivity)
          _ = ε / 2 := by
              have hne : ‖Q.Lambda a‖ + 1 ≠ 0 := by positivity
              field_simp
      calc ‖(x - Q.Lambda a) ⊗ₜ[ℂ] y + Q.Lambda a ⊗ₜ[ℂ] (y - Q.Lambda b)‖
          ≤ ‖(x - Q.Lambda a) ⊗ₜ[ℂ] y‖ + ‖Q.Lambda a ⊗ₜ[ℂ] (y - Q.Lambda b)‖ := norm_add_le _ _
        _ = ‖x - Q.Lambda a‖ * ‖y‖ + ‖Q.Lambda a‖ * ‖y - Q.Lambda b‖ := by
            rw [TensorProduct.norm_tmul, TensorProduct.norm_tmul]
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    | add w₁ w₂ hw₁ hw₂ =>
      intro ε hε
      obtain ⟨u₁, hu₁⟩ := hw₁ (ε / 2) (by linarith)
      obtain ⟨u₂, hu₂⟩ := hw₂ (ε / 2) (by linarith)
      refine ⟨u₁ + u₂, ?_⟩
      rw [map_add, dist_eq_norm]
      have : w₁ + w₂ - (TensorProduct.map Q.Lambda Q.Lambda u₁ + TensorProduct.map Q.Lambda Q.Lambda u₂) =
          (w₁ - TensorProduct.map Q.Lambda Q.Lambda u₁) + (w₂ - TensorProduct.map Q.Lambda Q.Lambda u₂) := by abel
      rw [this]
      calc ‖(w₁ - TensorProduct.map Q.Lambda Q.Lambda u₁) + (w₂ - TensorProduct.map Q.Lambda Q.Lambda u₂)‖
          ≤ ‖w₁ - TensorProduct.map Q.Lambda Q.Lambda u₁‖ + ‖w₂ - TensorProduct.map Q.Lambda Q.Lambda u₂‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using hu₁) (by simpa [dist_eq_norm] using hu₂)
        _ = ε := add_halves ε
  exact UniformSpace.Completion.denseRange_coe.comp h_alg (UniformSpace.Completion.continuous_coe _)

private lemma multUnitary_Lambda₂ (Q : AlgebraicQuantumGroup A) (w : A ⊗[ℂ] A) :
    Q.multUnitary (Q.Lambda₂ w) = Q.Lambda₂ (Q.T1 w) := by
  have hnorm : ∀ u : A ⊗[ℂ] A, ‖Q.Lambda₂ (Q.T1 u)‖ = ‖Q.Lambda₂ u‖ := by
    intro u
    have hsq : (‖Q.Lambda₂ (Q.T1 u)‖ : ℂ) ^ 2 = (‖Q.Lambda₂ u‖ : ℂ) ^ 2 := by
      have hinner_eq : ⟪Q.Lambda₂ (Q.T1 u), Q.Lambda₂ (Q.T1 u)⟫_ℂ = ⟪Q.Lambda₂ u, Q.Lambda₂ u⟫_ℂ := by
        rw [Lambda₂_inner, Lambda₂_inner]
        have hbilin : ∀ w₁ w₂ : A ⊗[ℂ] A,
            Q.rightIntegral₂ (star (Q.T1 w₁) * Q.T1 w₂) = Q.rightIntegral₂ (star w₁ * w₂) := by
          intro w₁ w₂
          induction w₁ using TensorProduct.induction_on with
          | zero => simp
          | tmul a₁ b₁ =>
            induction w₂ using TensorProduct.induction_on with
            | zero => simp
            | tmul a₂ b₂ =>
              have hstar_mul : star (Q.T1 (a₁ ⊗ₜ[ℂ] b₁)) * Q.T1 (a₂ ⊗ₜ[ℂ] b₂) =
                  (AlgMultiplier.oneTensorMul (star b₁)).fst (Q.T1 ((star a₁ * a₂) ⊗ₜ[ℂ] b₂)) := by
                apply ofAlg_injective (isNonDegenerate_tensor Q)
                rw [ofAlg_mul (isNonDegenerate_tensor Q), ← mul_ofAlg (isNonDegenerate_tensor Q),
                  ofAlg_star, Q.T1_spec, Q.T1_spec, Q.T1_spec, star_mul_mult, star_oneTensorMul,
                  ← Q.comul_star, Q.comul_mul]
                rfl
              rw [hstar_mul]
              have hstep : ∀ v : A ⊗[ℂ] A,
                  Q.rightIntegral₂ ((AlgMultiplier.oneTensorMul (star b₁)).fst v) =
                    Q.rightIntegral (star b₁ * (TensorProduct.lid ℂ A) ((LinearMap.rTensor A Q.rightIntegral) v)) := by
                intro v
                induction v using TensorProduct.induction_on with
                | zero => simp
                | tmul x y => simp [AlgMultiplier.oneTensorMul, rightIntegral₂, mul_smul_comm]
                | add v₁ v₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
              rw [hstep, Q.rightInvariant]
              simp [rightIntegral₂, TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul,
                mul_smul_comm]
            | add w₂₁ w₂₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
          | add w₁₁ w₁₂ h₁ h₂ => simp only [map_add, star_add, add_mul, h₁, h₂]
        exact hbilin u u
      simpa [inner_self_eq_norm_sq_to_K] using hinner_eq
    have hsqR : ‖Q.Lambda₂ (Q.T1 u)‖ ^ 2 = ‖Q.Lambda₂ u‖ ^ 2 := by
      exact_mod_cast hsq
    nlinarith [norm_nonneg (Q.Lambda₂ (Q.T1 u)), norm_nonneg (Q.Lambda₂ u)]
  unfold multUnitary
  exact LinearEquiv.extendOfIsometry_eq Q.T1 Q.Lambda₂ Q.Lambda₂
    (denseRange_Lambda₂ Q) (denseRange_Lambda₂ Q) hnorm w

private lemma multUnitary_symm_Lambda₂ (Q : AlgebraicQuantumGroup A) (w : A ⊗[ℂ] A) :
    Q.multUnitary.symm (Q.Lambda₂ w) = Q.Lambda₂ (Q.T1.symm w) := by
  apply Q.multUnitary.injective
  rw [LinearIsometryEquiv.apply_symm_apply, multUnitary_Lambda₂, LinearEquiv.apply_symm_apply]

private lemma gnsRep_apply (Q : AlgebraicQuantumGroup A) (a b : A) :
    Q.gnsRep a (Q.Lambda b) = Q.Lambda (a * b) := by
  have hbdd : ∃ C : ℝ, ∀ c : A, ‖Q.Lambda (a * c)‖ ≤ C * ‖Q.Lambda c‖ := by
    obtain ⟨u, hu⟩ := exists_rightIntegral_eq_one Q
    obtain ⟨n, xs, ys, hxy⟩ := TensorProduct.exists_sum_tmul_eq (Q.T2.symm (u ⊗ₜ[ℂ] a))
    have hT2 : ∑ i : Fin n, Q.T2 (xs i ⊗ₜ[ℂ] ys i) = u ⊗ₜ[ℂ] a := by
      rw [← map_sum, ← hxy, LinearEquiv.apply_symm_apply]
    have hkey : ∀ (x y b' c : A),
        (AlgMultiplier.oneTensorMul c).snd ((AlgMultiplier.oneTensorMul (star b')).fst (Q.T2 (x ⊗ₜ[ℂ] y))) =
          star (star x ⊗ₜ[ℂ] b') * Q.T1 (y ⊗ₜ[ℂ] c) := by
      intro x y b' c
      apply ofAlg_injective (isNonDegenerate_tensor Q)
      rw [← ofAlg_mul_right (isNonDegenerate_tensor Q), ← mul_ofAlg (isNonDegenerate_tensor Q),
        ofAlg_mul (isNonDegenerate_tensor Q), Q.T2_spec, Q.T1_spec, TensorProduct.star_tmul,
        star_star, ← oneTensorMul_comm_tensorOneMul]
      rfl
    refine ⟨∑ i : Fin n, ‖Q.Lambda (star (xs i))‖ * ‖Q.Lambda (ys i)‖, fun c => ?_⟩
    set b' : A := a * c
    have hinner : ⟪Q.Lambda b', Q.Lambda b'⟫_ℂ =
        ∑ i : Fin n, ⟪Q.Lambda₂ (star (xs i) ⊗ₜ[ℂ] b'), Q.Lambda₂ (Q.T1 (ys i ⊗ₜ[ℂ] c))⟫_ℂ := by
      have hlhs : ⟪Q.Lambda b', Q.Lambda b'⟫_ℂ =
          Q.rightIntegral₂ ((AlgMultiplier.oneTensorMul c).snd
            ((AlgMultiplier.oneTensorMul (star b')).fst (u ⊗ₜ[ℂ] a))) := by
        rw [Lambda_inner]
        simp [AlgMultiplier.oneTensorMul, rightIntegral₂, hu, b', mul_assoc]
      rw [hlhs, ← hT2, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hkey, ← Lambda₂_inner]
    have hnorm_sq : ‖Q.Lambda b'‖ ^ 2 ≤
        (∑ i : Fin n, ‖Q.Lambda (star (xs i))‖ * ‖Q.Lambda (ys i)‖) * ‖Q.Lambda c‖ * ‖Q.Lambda b'‖ := by
      have h1 : ‖Q.Lambda b'‖ ^ 2 = ‖⟪Q.Lambda b', Q.Lambda b'⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K]; simp
      rw [h1, hinner]
      calc ‖∑ i : Fin n, ⟪Q.Lambda₂ (star (xs i) ⊗ₜ[ℂ] b'), Q.Lambda₂ (Q.T1 (ys i ⊗ₜ[ℂ] c))⟫_ℂ‖
          ≤ ∑ i : Fin n, ‖⟪Q.Lambda₂ (star (xs i) ⊗ₜ[ℂ] b'), Q.Lambda₂ (Q.T1 (ys i ⊗ₜ[ℂ] c))⟫_ℂ‖ :=
            norm_sum_le _ _
        _ ≤ ∑ i : Fin n, ‖Q.Lambda₂ (star (xs i) ⊗ₜ[ℂ] b')‖ * ‖Q.Lambda₂ (Q.T1 (ys i ⊗ₜ[ℂ] c))‖ :=
            Finset.sum_le_sum fun i _ => norm_inner_le_norm _ _
        _ = ∑ i : Fin n, ‖Q.Lambda₂ (star (xs i) ⊗ₜ[ℂ] b')‖ * ‖Q.Lambda₂ (ys i ⊗ₜ[ℂ] c)‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← multUnitary_Lambda₂, LinearIsometryEquiv.norm_map]
        _ = ∑ i : Fin n, (‖Q.Lambda (star (xs i))‖ * ‖Q.Lambda (ys i)‖) * ‖Q.Lambda c‖ * ‖Q.Lambda b'‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hn : ∀ p q : A, ‖Q.Lambda₂ (p ⊗ₜ[ℂ] q)‖ = ‖Q.Lambda p‖ * ‖Q.Lambda q‖ := fun p q => by
              change ‖((Q.Lambda p ⊗ₜ[ℂ] Q.Lambda q : L2 Q ⊗[ℂ] L2 Q) : L2Tensor Q)‖ = _
              rw [UniformSpace.Completion.norm_coe, TensorProduct.norm_tmul]
            rw [hn, hn]; ring
        _ = (∑ i : Fin n, ‖Q.Lambda (star (xs i))‖ * ‖Q.Lambda (ys i)‖) * ‖Q.Lambda c‖ * ‖Q.Lambda b'‖ := by
            rw [Finset.sum_mul, Finset.sum_mul]
    by_cases hb0 : ‖Q.Lambda b'‖ = 0
    · rw [hb0]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_nonneg _)
    · have hbpos : 0 < ‖Q.Lambda b'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb0)
      nlinarith
  change (Q.Lambda ∘ₗ LinearMap.mulLeft ℂ a).extendOfNorm Q.Lambda (Q.Lambda b) = Q.Lambda (a * b)
  exact LinearMap.extendOfNorm_eq (denseRange_Lambda Q) hbdd b

private lemma rTensor_completion_Lambda₂ (Q : AlgebraicQuantumGroup A)
    (x : L2 Q →L[ℂ] L2 Q) (p q : A) :
    (x.rTensor (L2 Q)).completion (Q.Lambda₂ (p ⊗ₜ[ℂ] q)) =
      ((x (Q.Lambda p) ⊗ₜ[ℂ] Q.Lambda q : L2 Q ⊗[ℂ] L2 Q) : L2Tensor Q) := by
  change (x.rTensor (L2 Q)).completion ((Q.Lambda p ⊗ₜ[ℂ] Q.Lambda q : L2 Q ⊗[ℂ] L2 Q) : L2Tensor Q) = _
  rw [ContinuousLinearMap.completion_apply_coe]
  simp

private lemma comulVN_gnsRep_Lambda₂ (Q : AlgebraicQuantumGroup A) (a : A) (w : A ⊗[ℂ] A) :
    Q.comulVN (Q.gnsRep a) (Q.Lambda₂ w) = Q.Lambda₂ ((Q.comul a).fst w) := by
  unfold comulVN
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [multUnitary_symm_Lambda₂]
  obtain ⟨n, ps, qs, hpq⟩ := TensorProduct.exists_sum_tmul_eq (Q.T1.symm w)
  have hT1 : ∑ i : Fin n, Q.T1 (ps i ⊗ₜ[ℂ] qs i) = w := by
    rw [← map_sum, ← hpq, LinearEquiv.apply_symm_apply]
  rw [hpq, map_sum, map_sum, map_sum]
  have hterm : ∀ i : Fin n,
      Q.multUnitary (((Q.gnsRep a).rTensor (L2 Q)).completion (Q.Lambda₂ (ps i ⊗ₜ[ℂ] qs i))) =
        Q.Lambda₂ ((Q.comul a).fst (Q.T1 (ps i ⊗ₜ[ℂ] qs i))) := by
    intro i
    rw [rTensor_completion_Lambda₂, gnsRep_apply]
    change Q.multUnitary (Q.Lambda₂ ((a * ps i) ⊗ₜ[ℂ] qs i)) = _
    rw [multUnitary_Lambda₂, T1_mul_left]
  simp_rw [hterm]
  rw [← map_sum, ← map_sum, hT1]

private lemma insertRight_Lambda (Q : AlgebraicQuantumGroup A) (b q : A) :
    Q.insertRight (Q.Lambda b) (Q.Lambda q) = Q.Lambda₂ (q ⊗ₜ[ℂ] b) := rfl

/-- Off-diagonal right slice `(id ⊗ ω_{ζ, ξ})(Δ̃(x)) = E_ζ* Δ̃(x) E_ξ`. -/
private noncomputable def sliceOp (Q : AlgebraicQuantumGroup A)
    (x : L2 Q →L[ℂ] L2 Q) (ζ ξ : L2 Q) : L2 Q →L[ℂ] L2 Q :=
  (Q.insertRight ζ).adjoint ∘L Q.comulVN x ∘L Q.insertRight ξ

private lemma sliceOp_one_term_exists (Q : AlgebraicQuantumGroup A) (b b' u v : A)
    (hb' : ∀ w : A, Q.rightIntegral (w * b) = Q.leftIntegral (b' * w)) :
    ∃ L : List (A × A × A), ∀ d : A,
      u * (TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.rightIntegral)
        ((AlgMultiplier.oneTensorMul b).snd (T4 Q (v ⊗ₜ[ℂ] d)))) =
        (L.map fun t => ⟪Q.Lambda t.1, Q.gnsRep d (Q.Lambda t.2.1)⟫_ℂ • t.2.2).sum := by
  obtain ⟨m, rs, ss, hrs⟩ := TensorProduct.exists_sum_tmul_eq (Q.T2.symm (u ⊗ₜ[ℂ] (b' * v)))
  have hT2 : ∑ j : Fin m, Q.T2 (rs j ⊗ₜ[ℂ] ss j) = u ⊗ₜ[ℂ] (b' * v) := by
    rw [← map_sum, ← hrs, LinearEquiv.apply_symm_apply]
  have hstep1 : ∀ d : A,
      u * (TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.rightIntegral)
        ((AlgMultiplier.oneTensorMul b).snd (T4 Q (v ⊗ₜ[ℂ] d)))) =
        ∑ j : Fin m, Q.leftIntegral (ss j * d) • rs j := by
    intro d
    have hduality : ∀ w : A ⊗[ℂ] A,
        (TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.rightIntegral)
          ((AlgMultiplier.oneTensorMul b).snd w)) =
          (TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.leftIntegral)
            ((AlgMultiplier.oneTensorMul b').fst w)) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [AlgMultiplier.oneTensorMul, hb']
      | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [hduality]
    have hmul_u : ∀ w : A ⊗[ℂ] A,
        u * (TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.leftIntegral) w) =
          (TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.leftIntegral)
            ((AlgMultiplier.tensorOneMul u).fst w)) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [AlgMultiplier.tensorOneMul, mul_smul_comm]
      | add w₁ w₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
    rw [hmul_u]
    have hprod_eq : (AlgMultiplier.tensorOneMul u).fst
        ((AlgMultiplier.oneTensorMul b').fst (T4 Q (v ⊗ₜ[ℂ] d))) =
        ∑ j : Fin m, Q.T2 (rs j ⊗ₜ[ℂ] (ss j * d)) := by
      have hlhs : (AlgMultiplier.tensorOneMul u).fst
          ((AlgMultiplier.oneTensorMul b').fst (T4 Q (v ⊗ₜ[ℂ] d))) =
          (Q.comul d).snd (u ⊗ₜ[ℂ] (b' * v)) := by
        apply ofAlg_injective (isNonDegenerate_tensor Q)
        rw [← mul_ofAlg (isNonDegenerate_tensor Q), ← mul_ofAlg (isNonDegenerate_tensor Q),
          ← ofAlg_mul_right (isNonDegenerate_tensor Q), T4_spec,
          ← mul_assoc_mult (AlgMultiplier.oneTensorMul b') (AlgMultiplier.oneTensorMul v),
          oneTensorMul_mul, ← mul_assoc_mult (AlgMultiplier.tensorOneMul u),
          tensorOneMul_comm_oneTensorMul]
      rw [hlhs, ← hT2, map_sum]
      refine Finset.sum_congr rfl fun j _ => (T2_mul_right Q (rs j) (ss j) d).symm
    rw [hprod_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => Q.leftInvariant (rs j) (ss j * d)
  have h_each : ∀ j : Fin m, ∃ L : List (A × A × A), ∀ d : A,
      Q.leftIntegral (ss j * d) • rs j =
        (L.map fun t => ⟪Q.Lambda t.1, Q.gnsRep d (Q.Lambda t.2.1)⟫_ℂ • t.2.2).sum := by
    intro j
    obtain ⟨k, αs, βs, hαβ⟩ := exists_sum_mul_eq Q (ss j)
    have hγs : ∀ l : Fin k, ∃ γ : A, ∀ w : A, Q.leftIntegral (αs l * w) = Q.rightIntegral (w * γ) :=
      fun l => exists_phi_left_eq_psi_right Q (αs l)
    choose γs hγs using hγs
    refine ⟨List.ofFn fun l : Fin k => (star (βs l), γs l, rs j), fun d => ?_⟩
    rw [List.map_ofFn, List.sum_ofFn, ← hαβ, Finset.sum_mul, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [mul_assoc, hγs l, gnsRep_apply, Lambda_inner, star_star, mul_assoc]
  choose Ls hLs using h_each
  refine ⟨(List.ofFn Ls).flatten, fun d => ?_⟩
  rw [hstep1 d, List.map_flatten, List.sum_flatten, List.map_map, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun j _ => hLs j d

private lemma rightIntegral_list_sum_gnsRep (Q : AlgebraicQuantumGroup A)
    (p q d : A) (L : List (A × A × A)) :
    Q.rightIntegral (star p * (L.map fun t => ⟪Q.Lambda t.1, Q.gnsRep d (Q.Lambda t.2.1)⟫_ℂ • t.2.2).sum * q) =
      ⟪Q.Lambda p, ((L.map fun t => ⟪Q.Lambda t.1, Q.gnsRep d (Q.Lambda t.2.1)⟫_ℂ • Q.gnsRep t.2.2).sum) (Q.Lambda q)⟫_ℂ := by
  induction L with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, add_apply, smul_apply,
      mul_add, add_mul, map_add, inner_add_right, mul_smul_comm, smul_mul_assoc,
      map_smul, inner_smul_right, ih, smul_eq_mul]
    congr 1
    rw [gnsRep_apply, Lambda_inner, mul_assoc]
    congr 1
    rw [gnsRep_apply, Lambda_inner]

private lemma rightIntegral₂_tensorOneMul_fst_snd (Q : AlgebraicQuantumGroup A)
    (x y : A) (w : A ⊗[ℂ] A) :
    Q.rightIntegral₂ ((AlgMultiplier.tensorOneMul x).fst ((AlgMultiplier.tensorOneMul y).snd w)) =
      Q.rightIntegral (x * (TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.rightIntegral) w) * y) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul r s =>
    simp [AlgMultiplier.tensorOneMul, rightIntegral₂, mul_smul_comm, smul_mul_assoc,
      mul_assoc, mul_comm]
  | add w₁ w₂ h₁ h₂ => simp only [map_add, mul_add, add_mul, h₁, h₂]

private lemma sliceOp_decomp (Q : AlgebraicQuantumGroup A) (a b c d p q : A)
    {n : ℕ} {us vs : Fin n → A} (huv : T4 Q (star c ⊗ₜ[ℂ] a) = ∑ i : Fin n, us i ⊗ₜ[ℂ] vs i) :
    star (p ⊗ₜ[ℂ] c) * (Q.comul (a * d)).fst (q ⊗ₜ[ℂ] b) =
      ∑ i : Fin n, (AlgMultiplier.tensorOneMul (star p * us i)).fst
        ((AlgMultiplier.tensorOneMul q).snd
          ((AlgMultiplier.oneTensorMul b).snd (T4 Q (vs i ⊗ₜ[ℂ] d)))) := by
  have hnd : IsNonDegenerate (A ⊗[ℂ] A) := isNonDegenerate_tensor Q
  have h1 : star (p ⊗ₜ[ℂ] c) * (Q.comul (a * d)).fst (q ⊗ₜ[ℂ] b) =
      (AlgMultiplier.tensorOneMul (star p)).fst
        ((AlgMultiplier.tensorOneMul q).snd
          ((AlgMultiplier.oneTensorMul b).snd
            ((Q.comul d).snd (T4 Q (star c ⊗ₜ[ℂ] a))))) := by
    apply ofAlg_injective hnd
    rw [ofAlg_mul hnd, ← mul_ofAlg hnd, ← mul_ofAlg hnd, ← ofAlg_mul_right hnd,
      ← ofAlg_mul_right hnd, ← ofAlg_mul_right hnd, T4_spec, Q.comul_mul, TensorProduct.star_tmul,
      ← tensorOneMul_comm_oneTensorMul (star p) (star c), ← oneTensorMul_comm_tensorOneMul q b]
    rfl
  rw [h1, huv, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply ofAlg_injective hnd
  rw [← mul_ofAlg hnd, ← mul_ofAlg hnd, ← ofAlg_mul_right hnd, ← ofAlg_mul_right hnd,
    ← ofAlg_mul_right hnd, ← ofAlg_mul_right hnd, ← ofAlg_mul_right hnd, T4_spec,
    ← tensorOneMul_mul, ← tensorOneMul_comm_oneTensorMul (us i) (vs i)]
  rfl

private lemma clm_eq_of_inner_Lambda (Q : AlgebraicQuantumGroup A)
    {T₁ T₂ : L2 Q →L[ℂ] L2 Q}
    (h : ∀ p q : A, ⟪Q.Lambda p, T₁ (Q.Lambda q)⟫_ℂ = ⟪Q.Lambda p, T₂ (Q.Lambda q)⟫_ℂ) :
    T₁ = T₂ := by
  ext z
  refine (denseRange_Lambda Q).induction ?_ (isClosed_eq T₁.continuous T₂.continuous) z
  rintro _ ⟨q, rfl⟩
  apply ext_inner_left ℂ
  intro u
  refine (denseRange_Lambda Q).induction ?_
    (isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const))
      (continuous_inner.comp (continuous_id.prodMk continuous_const))) u
  rintro _ ⟨p, rfl⟩
  exact h p q

private lemma sliceOp_gnsRep_mul_exists (Q : AlgebraicQuantumGroup A) (a b c : A) :
    ∃ L : List (A × A × A), ∀ d : A,
      sliceOp Q (Q.gnsRep a * Q.gnsRep d) (Q.Lambda c) (Q.Lambda b) =
        (L.map fun t => ⟪Q.Lambda t.1, Q.gnsRep d (Q.Lambda t.2.1)⟫_ℂ • Q.gnsRep t.2.2).sum := by
  obtain ⟨b', hb'⟩ := exists_psi_right_eq_phi_left Q b
  obtain ⟨n, us, vs, huv⟩ := TensorProduct.exists_sum_tmul_eq (T4 Q (star c ⊗ₜ[ℂ] a))
  choose L_all hL_all using fun i : Fin n => sliceOp_one_term_exists Q b b' (us i) (vs i) hb'
  refine ⟨(List.ofFn L_all).flatten, fun d => ?_⟩
  apply clm_eq_of_inner_Lambda Q
  intro p q
  have hlhs : ⟪Q.Lambda p,
      sliceOp Q (Q.gnsRep a * Q.gnsRep d) (Q.Lambda c) (Q.Lambda b) (Q.Lambda q)⟫_ℂ =
      Q.rightIntegral (star p * (∑ i : Fin n,
        us i * (TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.rightIntegral)
          ((AlgMultiplier.oneTensorMul b).snd (T4 Q (vs i ⊗ₜ[ℂ] d))))) * q) := by
    change ⟪Q.Lambda p, (Q.insertRight (Q.Lambda c)).adjoint
      (Q.comulVN (Q.gnsRep a * Q.gnsRep d) (Q.insertRight (Q.Lambda b) (Q.Lambda q)))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, insertRight_Lambda, insertRight_Lambda,
      ← map_mul Q.gnsRep a d, comulVN_gnsRep_Lambda₂, Lambda₂_inner,
      sliceOp_decomp Q a b c d p q huv, map_sum, Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rightIntegral₂_tensorOneMul_fst_snd, mul_assoc (star p) (us i)]
  rw [hlhs]
  have hsum_eq : ∑ i : Fin n,
      us i * (TensorProduct.rid ℂ A) ((LinearMap.lTensor A Q.rightIntegral)
        ((AlgMultiplier.oneTensorMul b).snd (T4 Q (vs i ⊗ₜ[ℂ] d)))) =
      ((List.ofFn L_all).flatten.map
        fun t => ⟪Q.Lambda t.1, Q.gnsRep d (Q.Lambda t.2.1)⟫_ℂ • t.2.2).sum := by
    rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => hL_all i d
  rw [hsum_eq]
  exact rightIntegral_list_sum_gnsRep Q p q d (List.ofFn L_all).flatten

end IntegralDualityAndSlicing

section DoubleCommutantAndApproximation

variable {A : Type u} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [StarModule ℂ A]

private noncomputable def diagOp (Q : AlgebraicQuantumGroup A) (n : ℕ)
    (T : L2 Q →L[ℂ] L2 Q) :
    PiLp 2 (fun _ : Fin n => L2 Q) →L[ℂ] PiLp 2 (fun _ : Fin n => L2 Q) :=
  LinearMap.mkContinuous
    { toFun := fun w => WithLp.toLp 2 (fun i => T (WithLp.ofLp w i))
      map_add' := fun w₁ w₂ => by ext i; exact map_add T _ _
      map_smul' := fun c w => by ext i; exact map_smul T c _ }
    ‖T‖ fun w => by
      have hsq : ‖WithLp.toLp 2 (fun i : Fin n => T (WithLp.ofLp w i))‖ ^ 2 ≤ (‖T‖ * ‖w‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := ContinuousLinearMap.le_opNorm T (WithLp.ofLp w i)
        have hsqi : ‖T (WithLp.ofLp w i)‖ ^ 2 ≤ (‖T‖ * ‖WithLp.ofLp w i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hi 2
        simpa [mul_pow] using hsqi
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin n => T (WithLp.ofLp w i))),
        mul_nonneg (norm_nonneg T) (norm_nonneg w)]

private lemma diagOp_apply (Q : AlgebraicQuantumGroup A) (n : ℕ)
    (T : L2 Q →L[ℂ] L2 Q) (w : PiLp 2 (fun _ : Fin n => L2 Q)) (i : Fin n) :
    WithLp.ofLp (diagOp Q n T w) i = T (WithLp.ofLp w i) := rfl

private lemma diagOp_mul (Q : AlgebraicQuantumGroup A) (n : ℕ)
    (T S : L2 Q →L[ℂ] L2 Q) (w : PiLp 2 (fun _ : Fin n => L2 Q)) :
    diagOp Q n (T * S) w = diagOp Q n T (diagOp Q n S w) := by
  ext i; rfl

private lemma diagOp_inner_adjoint (Q : AlgebraicQuantumGroup A) (n : ℕ)
    (T : L2 Q →L[ℂ] L2 Q) (w₁ w₂ : PiLp 2 (fun _ : Fin n => L2 Q)) :
    ⟪diagOp Q n T w₁, w₂⟫_ℂ = ⟪w₁, diagOp Q n (star T) w₂⟫_ℂ := by
  simp only [PiLp.inner_apply, diagOp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (ContinuousLinearMap.adjoint_inner_right T (WithLp.ofLp w₁ i) (WithLp.ofLp w₂ i)).symm

private noncomputable def projCLM (Q : AlgebraicQuantumGroup A) (n : ℕ) (i : Fin n) :
    PiLp 2 (fun _ : Fin n => L2 Q) →L[ℂ] L2 Q :=
  LinearMap.mkContinuous
    { toFun := fun w => WithLp.ofLp w i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun w => by
      change ‖WithLp.ofLp w i‖ ≤ 1 * ‖w‖
      simpa using PiLp.norm_apply_le w i

private noncomputable def singleCLM (Q : AlgebraicQuantumGroup A) (n : ℕ) (j : Fin n) :
    L2 Q →L[ℂ] PiLp 2 (fun _ : Fin n => L2 Q) :=
  LinearMap.mkContinuous
    { toFun := fun z => WithLp.toLp 2 (fun i : Fin n => if i = j then z else 0)
      map_add' := fun z₁ z₂ => by
        ext i; change (if i = j then z₁ + z₂ else 0) = (if i = j then z₁ else 0) + (if i = j then z₂ else 0)
        split_ifs <;> simp
      map_smul' := fun c z => by
        ext i; change (if i = j then c • z else 0) = c • (if i = j then z else 0)
        split_ifs <;> simp }
    1 fun z => by
      have hsq : ‖WithLp.toLp 2 (fun i : Fin n => if i = j then z else 0)‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin n => if i = j then z else 0)), norm_nonneg z]

private lemma projCLM_apply (Q : AlgebraicQuantumGroup A) (n : ℕ) (i : Fin n)
    (w : PiLp 2 (fun _ : Fin n => L2 Q)) : projCLM Q n i w = WithLp.ofLp w i := rfl

private lemma singleCLM_apply (Q : AlgebraicQuantumGroup A) (n : ℕ) (j : Fin n)
    (z : L2 Q) (i : Fin n) :
    WithLp.ofLp (singleCLM Q n j z) i = if i = j then z else 0 := rfl

private lemma sum_singleCLM_projCLM (Q : AlgebraicQuantumGroup A) (n : ℕ)
    (w : PiLp 2 (fun _ : Fin n => L2 Q)) :
    ∑ j : Fin n, singleCLM Q n j (projCLM Q n j w) = w := by
  ext i
  change WithLp.ofLp (∑ j : Fin n, singleCLM Q n j (projCLM Q n j w)) i = WithLp.ofLp w i
  rw [show WithLp.ofLp (∑ j : Fin n, singleCLM Q n j (projCLM Q n j w)) =
      ∑ j : Fin n, WithLp.ofLp (singleCLM Q n j (projCLM Q n j w)) from
        map_sum (WithLp.linearEquiv 2 ℂ (Fin n → L2 Q)) _ _, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp [singleCLM_apply, projCLM_apply]
  · intro j _ hji
    simp [singleCLM_apply, Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma diagOp_singleCLM (Q : AlgebraicQuantumGroup A) (n : ℕ)
    (T : L2 Q →L[ℂ] L2 Q) (j : Fin n) (z : L2 Q) :
    diagOp Q n T (singleCLM Q n j z) = singleCLM Q n j (T z) := by
  ext i
  rw [diagOp_apply, singleCLM_apply, singleCLM_apply]
  split_ifs <;> simp

private lemma gnsRep_eq_zero_imp_zero (Q : AlgebraicQuantumGroup A) {u : L2 Q}
    (hu : ∀ a : A, Q.gnsRep a u = 0) : u = 0 := by
  have hinner : ∀ c : A, ⟪Q.Lambda c, u⟫_ℂ = 0 := by
    intro c
    obtain ⟨n, xs, ys, hxy⟩ := exists_sum_mul_eq Q c
    rw [← hxy, map_sum, sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← gnsRep_apply, ← ContinuousLinearMap.adjoint_inner_right,
      show (Q.gnsRep (xs i)).adjoint = Q.gnsRep (star (xs i)) from (map_star Q.gnsRep (xs i)).symm,
      hu (star (xs i)), inner_zero_right]
  have hall : ∀ z : L2 Q, ⟪z, u⟫_ℂ = 0 := fun z =>
    (denseRange_Lambda Q).induction (by rintro _ ⟨c, rfl⟩; exact hinner c)
      (isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const)) continuous_const) z
  exact inner_self_eq_zero.mp (hall u)

private noncomputable def diagEval (Q : AlgebraicQuantumGroup A) {n : ℕ}
    (v : Fin n → L2 Q) : A →ₗ[ℂ] PiLp 2 (fun _ : Fin n => L2 Q) where
  toFun a := diagOp Q n (Q.gnsRep a) (WithLp.toLp 2 v)
  map_add' a₁ a₂ := by ext i; simp [diagOp_apply]
  map_smul' c a := by ext i; simp [diagOp_apply]

private lemma sot_dense_gnsRep (Q : AlgebraicQuantumGroup A)
    {x : L2 Q →L[ℂ] L2 Q} (hx : x ∈ Q.vNAlgebra)
    {n : ℕ} (v : Fin n → L2 Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : A, ∀ i : Fin n, ‖Q.gnsRep a (v i) - x (v i)‖ < ε := by
  let Hn := PiLp 2 (fun _ : Fin n => L2 Q)
  let K : Submodule ℂ Hn := (LinearMap.range (diagEval Q v)).topologicalClosure
  have hK_closed : IsClosed (K : Set Hn) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := hK_closed.completeSpace_coe
  let P : Hn →L[ℂ] Hn := K.starProjection
  have hK_inv : ∀ (a : A) {w : Hn}, w ∈ K → diagOp Q n (Q.gnsRep a) w ∈ K := by
    intro a w hw
    have hcont : Continuous (diagOp Q n (Q.gnsRep a)) := (diagOp Q n (Q.gnsRep a)).continuous
    have hsub : (diagOp Q n (Q.gnsRep a)) '' (LinearMap.range (diagEval Q v) : Set Hn) ⊆ (K : Set Hn) := by
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      exact Submodule.le_topologicalClosure _ ⟨a * b, by
        ext i; simp [diagEval, diagOp_apply, map_mul]⟩
    exact closure_minimal hsub hK_closed (image_closure_subset_closure_image hcont ⟨w, hw, rfl⟩)
  -- Show `WithLp.toLp 2 v ∈ K`
  have hv_mem : WithLp.toLp 2 v ∈ K := by
    set u : Hn := WithLp.toLp 2 v - P (WithLp.toLp 2 v)
    have hu_orth : u ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal (WithLp.toLp 2 v)
    have hAu_zero : ∀ a : A, diagOp Q n (Q.gnsRep a) u = 0 := by
      intro a
      have h1 : diagOp Q n (Q.gnsRep a) u ∈ K := by
        have hv1 : diagOp Q n (Q.gnsRep a) (WithLp.toLp 2 v) ∈ K :=
          Submodule.le_topologicalClosure _ ⟨a, rfl⟩
        have hv2 : diagOp Q n (Q.gnsRep a) (P (WithLp.toLp 2 v)) ∈ K :=
          hK_inv a (Submodule.starProjection_apply_mem K (WithLp.toLp 2 v))
        simpa [u, map_sub] using K.sub_mem hv1 hv2
      have h2 : ⟪diagOp Q n (Q.gnsRep a) u, diagOp Q n (Q.gnsRep a) u⟫_ℂ = 0 := by
        rw [diagOp_inner_adjoint, ← map_star]
        have hmem : diagOp Q n (Q.gnsRep (star a)) (diagOp Q n (Q.gnsRep a) u) ∈ K := hK_inv (star a) h1
        exact (Submodule.mem_orthogonal' K u).mp hu_orth _ hmem
      exact inner_self_eq_zero.mp h2
    have hu_zero : u = 0 := by
      ext i
      apply gnsRep_eq_zero_imp_zero Q
      intro a
      have := congr_arg (fun z : Hn => WithLp.ofLp z i) (hAu_zero a)
      simpa [diagOp_apply] using this
    have heq : WithLp.toLp 2 v = P (WithLp.toLp 2 v) := sub_eq_zero.mp hu_zero
    rw [heq]
    exact Submodule.starProjection_apply_mem K (WithLp.toLp 2 v)
  -- `P` commutes with `diagOp Q n (Q.gnsRep a)`
  have hP_comm_gns : ∀ (a : A) (w : Hn),
      P (diagOp Q n (Q.gnsRep a) w) = diagOp Q n (Q.gnsRep a) (P w) := by
    intro a w
    have hsplit : w = P w + (w - P w) := (add_sub_cancel _ _).symm
    have hK1 : diagOp Q n (Q.gnsRep a) (P w) ∈ K :=
      hK_inv a (Submodule.starProjection_apply_mem K w)
    have hK2 : diagOp Q n (Q.gnsRep a) (w - P w) ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal']
      intro z hz
      rw [diagOp_inner_adjoint, ← map_star]
      have horth : w - P w ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal w
      exact (Submodule.mem_orthogonal' K (w - P w)).mp horth _ (hK_inv (star a) hz)
    conv_lhs => rw [hsplit]
    rw [map_add, map_add, Submodule.starProjection_eq_self_iff.mpr hK1,
      (Submodule.starProjection_apply_eq_zero_iff (K := K)).mpr hK2, add_zero]
  -- Each matrix entry `P_ij` lies in `(Set.range Q.gnsRep)'`
  have hPij_comm : ∀ (i j : Fin n),
      x * (projCLM Q n i ∘L P ∘L singleCLM Q n j) = (projCLM Q n i ∘L P ∘L singleCLM Q n j) * x := by
    intro i j
    have hmem : projCLM Q n i ∘L P ∘L singleCLM Q n j ∈
        StarSubalgebra.centralizer ℂ (Set.range Q.gnsRep) := by
      rw [StarSubalgebra.mem_centralizer_iff]
      rintro _ ⟨a, rfl⟩
      constructor
      · ext z
        change Q.gnsRep a (projCLM Q n i (P (singleCLM Q n j z))) =
          projCLM Q n i (P (singleCLM Q n j (Q.gnsRep a z)))
        rw [← diagOp_singleCLM, hP_comm_gns]
        rfl
      · ext z
        change star (Q.gnsRep a) (projCLM Q n i (P (singleCLM Q n j z))) =
          projCLM Q n i (P (singleCLM Q n j (star (Q.gnsRep a) z)))
        rw [← map_star, ← diagOp_singleCLM, hP_comm_gns]
        rfl
    exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp hx _ hmem).1.symm
  -- Hence `P` commutes with `diagOp Q n x`
  have hP_comm_x : ∀ w : Hn, P (diagOp Q n x w) = diagOp Q n x (P w) := by
    intro w
    ext i
    change projCLM Q n i (P (diagOp Q n x w)) = x (projCLM Q n i (P w))
    conv_lhs => rw [← sum_singleCLM_projCLM Q n w]
    conv_rhs => rw [← sum_singleCLM_projCLM Q n w]
    simp only [map_sum, diagOp_singleCLM]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := congr_arg (fun f : L2 Q →L[ℂ] L2 Q => f (projCLM Q n j w)) (hPij_comm i j)
    exact h.symm
  -- Therefore `diagOp Q n x (WithLp.toLp 2 v) ∈ K`
  have hxv_mem : diagOp Q n x (WithLp.toLp 2 v) ∈ K := by
    rw [← Submodule.starProjection_eq_self_iff]
    change P (diagOp Q n x (WithLp.toLp 2 v)) = diagOp Q n x (WithLp.toLp 2 v)
    rw [hP_comm_x, Submodule.starProjection_eq_self_iff.mpr hv_mem]
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp hxv_mem ε hε
  refine ⟨a, fun i => ?_⟩
  calc ‖Q.gnsRep a (v i) - x (v i)‖
      = ‖WithLp.ofLp (diagEval Q v a - diagOp Q n x (WithLp.toLp 2 v)) i‖ := rfl
    _ ≤ ‖diagEval Q v a - diagOp Q n x (WithLp.toLp 2 v)‖ := PiLp.norm_apply_le _ i
    _ = dist (diagOp Q n x (WithLp.toLp 2 v)) (diagEval Q v a) := by
        rw [dist_eq_norm, norm_sub_rev]
    _ < ε := ha

private lemma sliceOp_inner_expand (Q : AlgebraicQuantumGroup A)
    (T : L2 Q →L[ℂ] L2 Q) (a b c p q : A)
    {m₁ m₂ : ℕ} {es fs : Fin m₁ → A} {gs hs : Fin m₂ → A}
    (h1 : Q.T1.symm (p ⊗ₜ[ℂ] c) = ∑ α : Fin m₁, es α ⊗ₜ[ℂ] fs α)
    (h2 : Q.T1.symm (q ⊗ₜ[ℂ] b) = ∑ β : Fin m₂, gs β ⊗ₜ[ℂ] hs β) :
    ⟪Q.Lambda p, sliceOp Q (Q.gnsRep a * T) (Q.Lambda c) (Q.Lambda b) (Q.Lambda q)⟫_ℂ =
      ∑ α : Fin m₁, ∑ β : Fin m₂,
        ⟪Q.Lambda (star a * es α), T (Q.Lambda (gs β))⟫_ℂ * ⟪Q.Lambda (fs α), Q.Lambda (hs β)⟫_ℂ := by
  simp only [sliceOp, comulVN, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, insertRight_Lambda,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [← Q.multUnitary.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
    multUnitary_symm_Lambda₂, multUnitary_symm_Lambda₂, h1, h2, map_sum, map_sum, map_sum,
    sum_inner]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [rTensor_completion_Lambda₂]
  change ⟪((Q.Lambda (es α) ⊗ₜ[ℂ] Q.Lambda (fs α) : L2 Q ⊗[ℂ] L2 Q) : L2Tensor Q),
    (((Q.gnsRep a * T) (Q.Lambda (gs β)) ⊗ₜ[ℂ] Q.Lambda (hs β) : L2 Q ⊗[ℂ] L2 Q) : L2Tensor Q)⟫_ℂ = _
  rw [UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]
  congr 1
  change ⟪Q.Lambda (es α), Q.gnsRep a (T (Q.Lambda (gs β)))⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left,
    show (Q.gnsRep a).adjoint = Q.gnsRep (star a) from (map_star Q.gnsRep a).symm, gnsRep_apply]

/-- Master Lemma: For any `x ∈ M = A''` and any `a, b, c ∈ A`, the off-diagonal slice
`(id ⊗ ω_{Λ(c), Λ(b)})(Δ̃(π(a) x))` belongs to `π(A)`. -/
private lemma sliceOp_gnsRep_mul_mem_range (Q : AlgebraicQuantumGroup A)
    {x : L2 Q →L[ℂ] L2 Q} (hx : x ∈ Q.vNAlgebra) (a b c : A) :
    sliceOp Q (Q.gnsRep a * x) (Q.Lambda c) (Q.Lambda b) ∈ Set.range Q.gnsRep := by
  obtain ⟨L, hL⟩ := sliceOp_gnsRep_mul_exists Q a b c
  let RHS : L2 Q →L[ℂ] L2 Q :=
    (L.map fun t => ⟪Q.Lambda t.1, x (Q.Lambda t.2.1)⟫_ℂ • Q.gnsRep t.2.2).sum
  have hRHS_mem : RHS ∈ Set.range Q.gnsRep := by
    refine ⟨(L.map fun t => ⟪Q.Lambda t.1, x (Q.Lambda t.2.1)⟫_ℂ • t.2.2).sum, ?_⟩
    change Q.gnsRep ((L.map fun t => ⟪Q.Lambda t.1, x (Q.Lambda t.2.1)⟫_ℂ • t.2.2).sum) = RHS
    have hmap : ∀ L' : List (A × A × A),
        Q.gnsRep ((L'.map fun t => ⟪Q.Lambda t.1, x (Q.Lambda t.2.1)⟫_ℂ • t.2.2).sum) =
          (L'.map fun t => ⟪Q.Lambda t.1, x (Q.Lambda t.2.1)⟫_ℂ • Q.gnsRep t.2.2).sum := by
      intro L'
      induction L' with
      | nil => simp
      | cons t ts ih => simp only [List.map_cons, List.sum_cons, map_add, map_smul, ih]
    exact hmap L
  -- Show `sliceOp Q (Q.gnsRep a * x) (Q.Lambda c) (Q.Lambda b) = RHS`
  suffices heq : sliceOp Q (Q.gnsRep a * x) (Q.Lambda c) (Q.Lambda b) = RHS by
    rwa [heq]
  have h_el : ∀ p q : A,
      ⟪Q.Lambda p, sliceOp Q (Q.gnsRep a * x) (Q.Lambda c) (Q.Lambda b) (Q.Lambda q)⟫_ℂ =
        ⟪Q.Lambda p, RHS (Q.Lambda q)⟫_ℂ := by
    intro p q
    obtain ⟨m₁, es, fs, h1⟩ := TensorProduct.exists_sum_tmul_eq (Q.T1.symm (p ⊗ₜ[ℂ] c))
    obtain ⟨m₂, gs, hs, h2⟩ := TensorProduct.exists_sum_tmul_eq (Q.T1.symm (q ⊗ₜ[ℂ] b))
    -- Express `⟪Λ p, (RHS(T)) (Λ q)⟫` as a Fin sum over `Fin L.length`
    have hRHS_inner : ∀ (T : L2 Q →L[ℂ] L2 Q),
        ⟪Q.Lambda p, ((L.map fun t => ⟪Q.Lambda t.1, T (Q.Lambda t.2.1)⟫_ℂ • Q.gnsRep t.2.2).sum) (Q.Lambda q)⟫_ℂ =
          ∑ k : Fin L.length,
            ⟪Q.Lambda (L.get k).1, T (Q.Lambda (L.get k).2.1)⟫_ℂ *
              ⟪Q.Lambda p, Q.gnsRep (L.get k).2.2 (Q.Lambda q)⟫_ℂ := by
      intro T
      have hsum_eq : ((L.map fun t => ⟪Q.Lambda t.1, T (Q.Lambda t.2.1)⟫_ℂ • Q.gnsRep t.2.2).sum) (Q.Lambda q) =
          ∑ k : Fin L.length,
            ⟪Q.Lambda (L.get k).1, T (Q.Lambda (L.get k).2.1)⟫_ℂ • Q.gnsRep (L.get k).2.2 (Q.Lambda q) := by
        conv_lhs => rw [← List.ofFn_get L]
        rw [List.map_ofFn, List.sum_ofFn, ContinuousLinearMap.coe_sum', Finset.sum_apply]
        rfl
      rw [hsum_eq, inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_right]
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    let C₁ : ℝ := ∑ α : Fin m₁, ∑ β : Fin m₂,
      ‖Q.Lambda (star a * es α)‖ * ‖⟪Q.Lambda (fs α), Q.Lambda (hs β)⟫_ℂ‖
    let C₂ : ℝ := ∑ k : Fin L.length,
      ‖Q.Lambda (L.get k).1‖ * ‖⟪Q.Lambda p, Q.gnsRep (L.get k).2.2 (Q.Lambda q)⟫_ℂ‖
    let C : ℝ := C₁ + C₂ + 1
    have hC_pos : 0 < C := by
      have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    let v : Fin (m₂ + L.length) → L2 Q :=
      Fin.append (fun β => Q.Lambda (gs β)) (fun k => Q.Lambda (L.get k).2.1)
    obtain ⟨d, hd⟩ := sot_dense_gnsRep Q hx v (ε / C) (div_pos hε hC_pos)
    have hd1 : ∀ β : Fin m₂, ‖Q.gnsRep d (Q.Lambda (gs β)) - x (Q.Lambda (gs β))‖ < ε / C := fun β => by
      simpa [v] using hd (Fin.castAdd L.length β)
    have hd2 : ∀ k : Fin L.length,
        ‖Q.gnsRep d (Q.Lambda (L.get k).2.1) - x (Q.Lambda (L.get k).2.1)‖ < ε / C := fun k => by
      simpa [v] using hd (Fin.natAdd m₂ k)
    have hEq_d : ⟪Q.Lambda p, sliceOp Q (Q.gnsRep a * Q.gnsRep d) (Q.Lambda c) (Q.Lambda b) (Q.Lambda q)⟫_ℂ =
        ⟪Q.Lambda p, ((L.map fun t => ⟪Q.Lambda t.1, Q.gnsRep d (Q.Lambda t.2.1)⟫_ℂ • Q.gnsRep t.2.2).sum) (Q.Lambda q)⟫_ℂ := by
      rw [hL d]
    have hdiff_split :
        ⟪Q.Lambda p, sliceOp Q (Q.gnsRep a * x) (Q.Lambda c) (Q.Lambda b) (Q.Lambda q)⟫_ℂ -
          ⟪Q.Lambda p, RHS (Q.Lambda q)⟫_ℂ =
        (⟪Q.Lambda p, sliceOp Q (Q.gnsRep a * x) (Q.Lambda c) (Q.Lambda b) (Q.Lambda q)⟫_ℂ -
          ⟪Q.Lambda p, sliceOp Q (Q.gnsRep a * Q.gnsRep d) (Q.Lambda c) (Q.Lambda b) (Q.Lambda q)⟫_ℂ) +
        (⟪Q.Lambda p, ((L.map fun t => ⟪Q.Lambda t.1, Q.gnsRep d (Q.Lambda t.2.1)⟫_ℂ • Q.gnsRep t.2.2).sum) (Q.Lambda q)⟫_ℂ -
          ⟪Q.Lambda p, RHS (Q.Lambda q)⟫_ℂ) := by
      rw [hEq_d]; ring
    rw [hdiff_split]
    have hB1 : ‖⟪Q.Lambda p, sliceOp Q (Q.gnsRep a * x) (Q.Lambda c) (Q.Lambda b) (Q.Lambda q)⟫_ℂ -
        ⟪Q.Lambda p, sliceOp Q (Q.gnsRep a * Q.gnsRep d) (Q.Lambda c) (Q.Lambda b) (Q.Lambda q)⟫_ℂ‖ ≤
        C₁ * (ε / C) := by
      rw [sliceOp_inner_expand Q x a b c p q h1 h2,
        sliceOp_inner_expand Q (Q.gnsRep d) a b c p q h1 h2, ← Finset.sum_sub_distrib]
      calc ‖∑ α : Fin m₁, (∑ β : Fin m₂, ⟪Q.Lambda (star a * es α), x (Q.Lambda (gs β))⟫_ℂ * ⟪Q.Lambda (fs α), Q.Lambda (hs β)⟫_ℂ -
              ∑ β : Fin m₂, ⟪Q.Lambda (star a * es α), Q.gnsRep d (Q.Lambda (gs β))⟫_ℂ * ⟪Q.Lambda (fs α), Q.Lambda (hs β)⟫_ℂ)‖
          ≤ ∑ α : Fin m₁, ‖∑ β : Fin m₂, (⟪Q.Lambda (star a * es α), x (Q.Lambda (gs β)) - Q.gnsRep d (Q.Lambda (gs β))⟫_ℂ *
              ⟪Q.Lambda (fs α), Q.Lambda (hs β)⟫_ℂ)‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
            rw [← Finset.sum_sub_distrib]
            refine le_of_eq (congr_arg norm (Finset.sum_congr rfl fun β _ => ?_))
            rw [← sub_mul, ← inner_sub_right]
        _ ≤ ∑ α : Fin m₁, ∑ β : Fin m₂,
              ‖Q.Lambda (star a * es α)‖ * ‖⟪Q.Lambda (fs α), Q.Lambda (hs β)⟫_ℂ‖ * (ε / C) := by
            refine Finset.sum_le_sum fun α _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
            rw [norm_mul]
            have hn : ‖⟪Q.Lambda (star a * es α), x (Q.Lambda (gs β)) - Q.gnsRep d (Q.Lambda (gs β))⟫_ℂ‖ ≤
                ‖Q.Lambda (star a * es α)‖ * (ε / C) := by
              calc _ ≤ ‖Q.Lambda (star a * es α)‖ * ‖x (Q.Lambda (gs β)) - Q.gnsRep d (Q.Lambda (gs β))‖ :=
                    norm_inner_le_norm _ _
                _ ≤ ‖Q.Lambda (star a * es α)‖ * (ε / C) := by
                    rw [norm_sub_rev]
                    exact mul_le_mul_of_nonneg_left (le_of_lt (hd1 β)) (norm_nonneg _)
            calc _ ≤ (‖Q.Lambda (star a * es α)‖ * (ε / C)) * ‖⟪Q.Lambda (fs α), Q.Lambda (hs β)⟫_ℂ‖ :=
                  mul_le_mul_of_nonneg_right hn (norm_nonneg _)
              _ = ‖Q.Lambda (star a * es α)‖ * ‖⟪Q.Lambda (fs α), Q.Lambda (hs β)⟫_ℂ‖ * (ε / C) := by ring
        _ = C₁ * (ε / C) := by
            simp only [C₁, Finset.sum_mul]
    have hB2 : ‖⟪Q.Lambda p, ((L.map fun t => ⟪Q.Lambda t.1, Q.gnsRep d (Q.Lambda t.2.1)⟫_ℂ • Q.gnsRep t.2.2).sum) (Q.Lambda q)⟫_ℂ -
        ⟪Q.Lambda p, RHS (Q.Lambda q)⟫_ℂ‖ ≤ C₂ * (ε / C) := by
      rw [hRHS_inner (Q.gnsRep d), hRHS_inner x, ← Finset.sum_sub_distrib]
      calc ‖∑ k : Fin L.length, (⟪Q.Lambda (L.get k).1, Q.gnsRep d (Q.Lambda (L.get k).2.1)⟫_ℂ *
              ⟪Q.Lambda p, Q.gnsRep (L.get k).2.2 (Q.Lambda q)⟫_ℂ -
              ⟪Q.Lambda (L.get k).1, x (Q.Lambda (L.get k).2.1)⟫_ℂ *
              ⟪Q.Lambda p, Q.gnsRep (L.get k).2.2 (Q.Lambda q)⟫_ℂ)‖
          ≤ ∑ k : Fin L.length,
              ‖⟪Q.Lambda (L.get k).1, Q.gnsRep d (Q.Lambda (L.get k).2.1) - x (Q.Lambda (L.get k).2.1)⟫_ℂ *
              ⟪Q.Lambda p, Q.gnsRep (L.get k).2.2 (Q.Lambda q)⟫_ℂ‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [← sub_mul, ← inner_sub_right]
        _ ≤ ∑ k : Fin L.length,
              ‖Q.Lambda (L.get k).1‖ * ‖⟪Q.Lambda p, Q.gnsRep (L.get k).2.2 (Q.Lambda q)⟫_ℂ‖ * (ε / C) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul]
            have hn : ‖⟪Q.Lambda (L.get k).1, Q.gnsRep d (Q.Lambda (L.get k).2.1) - x (Q.Lambda (L.get k).2.1)⟫_ℂ‖ ≤
                ‖Q.Lambda (L.get k).1‖ * (ε / C) :=
              (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (le_of_lt (hd2 k)) (norm_nonneg _))
            calc _ ≤ (‖Q.Lambda (L.get k).1‖ * (ε / C)) * ‖⟪Q.Lambda p, Q.gnsRep (L.get k).2.2 (Q.Lambda q)⟫_ℂ‖ :=
                  mul_le_mul_of_nonneg_right hn (norm_nonneg _)
              _ = _ := by ring
        _ = C₂ * (ε / C) := by simp only [C₂, Finset.sum_mul]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ C₁ * (ε / C) + C₂ * (ε / C) := add_le_add hB1 hB2
      _ = (C₁ + C₂) * (ε / C) := by ring
      _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (div_nonneg (le_of_lt hε) (le_of_lt hC_pos))
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hC_pos)
  ext z
  refine (denseRange_Lambda Q).induction ?_
    (isClosed_eq (sliceOp Q (Q.gnsRep a * x) (Q.Lambda c) (Q.Lambda b)).continuous RHS.continuous) z
  rintro _ ⟨q, rfl⟩
  apply ext_inner_left ℂ
  intro u
  refine (denseRange_Lambda Q).induction ?_
    (isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const))
      (continuous_inner.comp (continuous_id.prodMk continuous_const))) u
  rintro _ ⟨p, rfl⟩
  exact h_el p q

private lemma sot_approx_one_selfAdjoint (Q : AlgebraicQuantumGroup A)
    {n : ℕ} (v : Fin n → L2 Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : A, star h = h ∧ ∀ i : Fin n, ‖Q.gnsRep h (v i) - v i‖ < ε := by
  let Hn := PiLp 2 (fun _ : Fin n => L2 Q)
  let : InnerProductSpace ℝ Hn := InnerProductSpace.rclikeToReal ℂ Hn
  let S_sa : Submodule ℝ Hn :=
    { carrier := { z | ∃ h : A, star h = h ∧ diagEval Q v h = z }
      add_mem' := by
        rintro _ _ ⟨h₁, hh₁, rfl⟩ ⟨h₂, hh₂, rfl⟩
        exact ⟨h₁ + h₂, by simp [hh₁, hh₂], map_add (diagEval Q v) h₁ h₂⟩
      zero_mem' := ⟨0, star_zero A, map_zero (diagEval Q v)⟩
      smul_mem' := by
        rintro r _ ⟨h, hh, rfl⟩
        refine ⟨(r : ℂ) • h, by simp [star_smul, hh], ?_⟩
        ext i
        change Q.gnsRep ((r : ℂ) • h) (v i) = r • Q.gnsRep h (v i)
        rw [map_smul]
        rfl }
  let K_sa : Submodule ℝ Hn := S_sa.topologicalClosure
  have hK_closed : IsClosed (K_sa : Set Hn) := Submodule.isClosed_topologicalClosure S_sa
  have : CompleteSpace K_sa := hK_closed.completeSpace_coe
  let vLp : Hn := WithLp.toLp 2 v
  let w : Hn := vLp - K_sa.starProjection vLp
  have hw_orth : w ∈ K_saᗮ := Submodule.sub_starProjection_mem_orthogonal vLp
  have hw_sa : ∀ h : A, star h = h → RCLike.re ⟪diagEval Q v h, w⟫_ℂ = 0 := by
    intro h hh
    have hmem : diagEval Q v h ∈ K_sa := Submodule.le_topologicalClosure S_sa ⟨h, hh, rfl⟩
    have h0 := (Submodule.mem_orthogonal' K_sa w).mp hw_orth _ hmem
    rw [real_inner_comm] at h0
    exact h0
  have h_sum_zero : ∀ a : A,
      ⟪diagOp Q n (Q.gnsRep a) vLp, w⟫_ℂ + ⟪diagOp Q n (Q.gnsRep a) w, vLp⟫_ℂ = 0 := by
    intro a
    have h1 : RCLike.re ⟪diagEval Q v (a + star a), w⟫_ℂ = 0 :=
      hw_sa (a + star a) (by simp [add_comm])
    have h2 : RCLike.re ⟪diagEval Q v (Complex.I • (a - star a)), w⟫_ℂ = 0 :=
      hw_sa (Complex.I • (a - star a)) (by simp [star_smul, sub_eq_add_neg]; abel)
    set z₁ : ℂ := ⟪diagEval Q v a, w⟫_ℂ
    set z₂ : ℂ := ⟪diagEval Q v (star a), w⟫_ℂ
    have hre : z₁.re + z₂.re = 0 := by
      rw [map_add, inner_add_left, map_add] at h1
      exact h1
    have him : z₁.im - z₂.im = 0 := by
      rw [map_smul, map_sub, inner_smul_left, inner_sub_left] at h2
      simpa [Complex.conj_I, Complex.mul_re] using h2
    have hconj : z₁ + (starRingEnd ℂ) z₂ = 0 := by
      apply Complex.ext
      · simp [hre]
      · simp [sub_eq_zero.mp him]
    have hz₂ : (starRingEnd ℂ) z₂ = ⟪diagOp Q n (Q.gnsRep a) w, vLp⟫_ℂ := by
      change (starRingEnd ℂ) ⟪diagOp Q n (Q.gnsRep (star a)) vLp, w⟫_ℂ = _
      rw [inner_conj_symm, map_star, ← diagOp_inner_adjoint]
    simpa [z₁, hz₂, diagEval] using hconj
  -- Take SOT limit as `Q.gnsRep a → 1` on `(v, w)` to get `2 * Re ⟪vLp, w⟫ = 0`
  have hre_vw : RCLike.re ⟪vLp, w⟫_ℂ = 0 := by
    have hnorm_zero : ‖⟪vLp, w⟫_ℂ + ⟪w, vLp⟫_ℂ‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      apply le_of_forall_pos_le_add
      intro δ hδ
      rw [zero_add]
      let M : ℝ := ‖w‖ + ‖vLp‖ + 1
      have hM : 0 < M := by positivity
      let vw : Fin (n + n) → L2 Q := Fin.append v (WithLp.ofLp w)
      have hone_mem : (1 : L2 Q →L[ℂ] L2 Q) ∈ Q.vNAlgebra := one_mem Q.vNAlgebra
      obtain ⟨a, ha⟩ := sot_dense_gnsRep Q hone_mem vw (δ / (M * (n + 1))) (by positivity)
      have hpi_le : ∀ (u : Hn) (c : ℝ), 0 ≤ c → (∀ i : Fin n, ‖WithLp.ofLp u i‖ ≤ c) →
          ‖u‖ ≤ ((n : ℝ) + 1) * c := by
        intro u c hc hu
        have hsq : ‖u‖ ^ 2 ≤ (((n : ℝ) + 1) * c) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          calc ∑ i : Fin n, ‖WithLp.ofLp u i‖ ^ 2
              ≤ ∑ _i : Fin n, c ^ 2 :=
                Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hu i) 2
            _ = (n : ℝ) * c ^ 2 := by simp
            _ ≤ ((n : ℝ) + 1) ^ 2 * c ^ 2 := by
                have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                exact mul_le_mul_of_nonneg_right (by nlinarith : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2) (sq_nonneg c)
            _ = (((n : ℝ) + 1) * c) ^ 2 := by ring
        nlinarith [norm_nonneg u, mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity) hc]
      have ha1 : ‖diagOp Q n (Q.gnsRep a) vLp - vLp‖ ≤ ((n : ℝ) + 1) * (δ / (M * ((n : ℝ) + 1))) := by
        refine hpi_le _ _ (by positivity) fun i => ?_
        change ‖Q.gnsRep a (v i) - v i‖ ≤ _
        exact le_of_lt (by simpa [vw, Fin.append_left] using ha (Fin.castAdd n i))
      have ha2 : ‖diagOp Q n (Q.gnsRep a) w - w‖ ≤ ((n : ℝ) + 1) * (δ / (M * ((n : ℝ) + 1))) := by
        refine hpi_le _ _ (by positivity) fun i => ?_
        change ‖Q.gnsRep a (WithLp.ofLp w i) - WithLp.ofLp w i‖ ≤ _
        have h1 := ha (Fin.natAdd n i)
        have hvw : vw (Fin.natAdd n i) = WithLp.ofLp w i := Fin.append_right v (WithLp.ofLp w) i
        rw [hvw] at h1
        exact le_of_lt (by simpa using h1)
      have hdiff : ⟪vLp, w⟫_ℂ + ⟪w, vLp⟫_ℂ =
          ⟪vLp - diagOp Q n (Q.gnsRep a) vLp, w⟫_ℂ + ⟪w - diagOp Q n (Q.gnsRep a) w, vLp⟫_ℂ := by
        conv_rhs => rw [inner_sub_left, inner_sub_left]
        rw [sub_add_sub_comm, h_sum_zero a, sub_zero]
      rw [hdiff]
      calc ‖⟪vLp - diagOp Q n (Q.gnsRep a) vLp, w⟫_ℂ + ⟪w - diagOp Q n (Q.gnsRep a) w, vLp⟫_ℂ‖
          ≤ ‖⟪vLp - diagOp Q n (Q.gnsRep a) vLp, w⟫_ℂ‖ + ‖⟪w - diagOp Q n (Q.gnsRep a) w, vLp⟫_ℂ‖ :=
            norm_add_le _ _
        _ ≤ ‖vLp - diagOp Q n (Q.gnsRep a) vLp‖ * ‖w‖ + ‖w - diagOp Q n (Q.gnsRep a) w‖ * ‖vLp‖ :=
            add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
        _ ≤ (((n : ℝ) + 1) * (δ / (M * ((n : ℝ) + 1)))) * ‖w‖ +
              (((n : ℝ) + 1) * (δ / (M * ((n : ℝ) + 1)))) * ‖vLp‖ := by
            rw [norm_sub_rev vLp, norm_sub_rev w]
            exact add_le_add (mul_le_mul_of_nonneg_right ha1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right ha2 (norm_nonneg _))
        _ = (‖w‖ + ‖vLp‖) * ((n : ℝ) + 1) * (δ / (M * ((n : ℝ) + 1))) := by ring
        _ ≤ M * ((n : ℝ) + 1) * (δ / (M * ((n : ℝ) + 1))) := by
            have h1 : (‖w‖ + ‖vLp‖) * ((n : ℝ) + 1) ≤ M * ((n : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (by positivity)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = δ := by
            have hne : M * ((n : ℝ) + 1) ≠ 0 := by positivity
            field_simp
    have hsum0 : ⟪vLp, w⟫_ℂ + ⟪w, vLp⟫_ℂ = 0 := norm_eq_zero.mp hnorm_zero
    have hre0 := congr_arg Complex.re hsum0
    simp only [Complex.add_re, Complex.zero_re] at hre0
    have hsym : (⟪w, vLp⟫_ℂ).re = (⟪vLp, w⟫_ℂ).re := by
      rw [← inner_conj_symm]
      exact Complex.conj_re _
    change (⟪vLp, w⟫_ℂ).re = 0
    linarith
  have hw_zero : w = 0 := by
    have hpw : RCLike.re ⟪K_sa.starProjection vLp, w⟫_ℂ = 0 := by
      have h0 := (Submodule.mem_orthogonal' K_sa w).mp hw_orth _ (Submodule.starProjection_apply_mem K_sa vLp)
      rw [real_inner_comm] at h0
      exact h0
    have hww : RCLike.re ⟪w, w⟫_ℂ = 0 := by
      have hsplit : vLp = K_sa.starProjection vLp + w := (add_sub_cancel _ _).symm
      rw [hsplit, inner_add_left, map_add, hpw, zero_add] at hre_vw
      exact hre_vw
    have hnorm : ‖w‖ ^ 2 = 0 := by
      rwa [inner_self_eq_norm_sq] at hww
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  have hv_mem : vLp ∈ K_sa := by
    have heq : vLp = K_sa.starProjection vLp := sub_eq_zero.mp hw_zero
    rw [heq]
    exact Submodule.starProjection_apply_mem K_sa vLp
  obtain ⟨_, ⟨h, hh, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp hv_mem ε hε
  refine ⟨h, hh, fun i => ?_⟩
  calc ‖Q.gnsRep h (v i) - v i‖
      = ‖WithLp.ofLp (diagEval Q v h - vLp) i‖ := rfl
    _ ≤ ‖diagEval Q v h - vLp‖ := PiLp.norm_apply_le _ i
    _ = dist vLp (diagEval Q v h) := by rw [dist_eq_norm, norm_sub_rev]
    _ < ε := ha

private lemma sot_approx_one_contraction (Q : AlgebraicQuantumGroup A)
    {n : ℕ} (v : Fin n → L2 Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : A, ‖Q.gnsRep a‖ ≤ 1 ∧ ∀ i : Fin n, ‖Q.gnsRep a (v i) - v i‖ < ε := by
  obtain ⟨h, hh, hv⟩ := sot_approx_one_selfAdjoint Q v (ε / 4) (by linarith)
  set T : L2 Q →L[ℂ] L2 Q := Q.gnsRep h
  have hT_sa : IsSelfAdjoint T := by
    change star (Q.gnsRep h) = Q.gnsRep h
    rw [← map_star, hh]
  let f : ℝ → ℝ := fun t => 2 * t / (1 + t ^ 2)
  let g : ℝ → ℝ := fun t => -(t - 1) / (1 + t ^ 2)
  have hf_cont : Continuous f := by
    refine Continuous.div (continuous_const.mul continuous_id)
      (continuous_const.add (continuous_pow 2)) fun t => by positivity
  have hg_cont : Continuous g := by
    refine Continuous.div (continuous_id.sub continuous_const).neg
      (continuous_const.add (continuous_pow 2)) fun t => by positivity
  have hf0 : f 0 = 0 := by simp [f]
  let C : L2 Q →L[ℂ] L2 Q := cfcₙ f T
  have hC_eq : C = cfc f T := cfcₙ_eq_cfc (hf0 := hf0)
  have hC_mem : C ∈ (NonUnitalStarAlgHom.range Q.gnsRep).topologicalClosure := by
    have : IsClosed (((NonUnitalStarAlgHom.range Q.gnsRep).topologicalClosure :
        NonUnitalStarSubalgebra ℂ (L2 Q →L[ℂ] L2 Q)) : Set (L2 Q →L[ℂ] L2 Q)) :=
      NonUnitalStarSubalgebra.isClosed_topologicalClosure _
    exact cfcₙ_mem (𝕜 := ℝ) (𝕜' := ℂ) f (NonUnitalStarSubalgebra.le_topologicalClosure _ ⟨h, rfl⟩)
  have hC_norm : ‖C‖ ≤ 1 := by
    rw [hC_eq]
    refine norm_cfc_le (by norm_num) fun t _ => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2),
      div_le_one (by positivity)]
    have hsq : 0 ≤ (|t| - 1) ^ 2 := sq_nonneg _
    have habs : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [habs]
    nlinarith [sq_abs t]
  have hg_norm : ‖cfc g T‖ ≤ 2 := by
    refine norm_cfc_le (by norm_num) fun t _ => ?_
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2),
      div_le_iff₀ (by positivity)]
    have htri : |t - 1| ≤ |t| + 1 := by
      calc |t - 1| = |t + (-1)| := by ring_nf
        _ ≤ |t| + |-1| := abs_add_le _ _
        _ = |t| + 1 := by norm_num
    nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  have hC_sub_one : C - 1 = cfc g T * (T - 1) := by
    rw [hC_eq]
    have h1 : (1 : L2 Q →L[ℂ] L2 Q) = cfc (fun _ : ℝ => (1 : ℝ)) T := (cfc_const_one ℝ T).symm
    have hT : T = cfc (id : ℝ → ℝ) T := (cfc_id ℝ T).symm
    have hsub1 : cfc f T - cfc (fun _ : ℝ => (1 : ℝ)) T = cfc (fun t => f t - 1) T :=
      (cfc_sub f (fun _ => (1 : ℝ)) T hf_cont.continuousOn continuousOn_const).symm
    have hsub2 : cfc (id : ℝ → ℝ) T - cfc (fun _ : ℝ => (1 : ℝ)) T = cfc (fun t : ℝ => t - 1) T :=
      (cfc_sub (id : ℝ → ℝ) (fun _ : ℝ => (1 : ℝ)) T continuousOn_id continuousOn_const).symm
    have hmul : cfc g T * cfc (fun t : ℝ => t - 1) T = cfc (fun t : ℝ => g t * (t - 1)) T :=
      (cfc_mul g (fun t : ℝ => t - 1) T hg_cont.continuousOn
        (continuous_id.sub continuous_const).continuousOn).symm
    have hTsub : T - 1 = cfc (fun t : ℝ => t - 1) T := by
      conv_lhs => rw [hT, h1]
      exact hsub2
    conv_lhs => rw [h1, hsub1]
    rw [hTsub, hmul]
    congr 1
    ext t
    dsimp [f, g]
    have hpos : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hCv : ∀ i : Fin n, ‖C (v i) - v i‖ < ε / 2 := by
    intro i
    have heq : C (v i) - v i = cfc g T (T (v i) - v i) := by
      have := congr_arg (fun S : L2 Q →L[ℂ] L2 Q => S (v i)) hC_sub_one
      simpa using this
    rw [heq]
    calc ‖cfc g T (T (v i) - v i)‖
        ≤ ‖cfc g T‖ * ‖T (v i) - v i‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 2 * ‖T (v i) - v i‖ := mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
      _ < 2 * (ε / 4) := by linarith [hv i]
      _ = ε / 2 := by ring
  let M : ℝ := ∑ i : Fin n, ‖v i‖ + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := ε / (4 * M)
  have hδ : 0 < δ := by positivity
  obtain ⟨_, ⟨a₀, rfl⟩, ha₀⟩ := Metric.mem_closure_iff.mp hC_mem δ hδ
  have hnorm_diff : ‖Q.gnsRep a₀ - C‖ < δ := by
    change dist C (Q.gnsRep a₀) < δ at ha₀
    simpa [dist_eq_norm, norm_sub_rev] using ha₀
  have hnorm_a₀ : ‖Q.gnsRep a₀‖ ≤ 1 + δ := by
    calc ‖Q.gnsRep a₀‖ = ‖C + (Q.gnsRep a₀ - C)‖ := by abel_nf
      _ ≤ ‖C‖ + ‖Q.gnsRep a₀ - C‖ := norm_add_le _ _
      _ ≤ 1 + δ := add_le_add hC_norm (le_of_lt hnorm_diff)
  let r : ℝ := (1 + δ)⁻¹
  have hr_pos : 0 < r := by positivity
  refine ⟨(r : ℂ) • a₀, ?_, fun i => ?_⟩
  · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
    calc r * ‖Q.gnsRep a₀‖ ≤ r * (1 + δ) := mul_le_mul_of_nonneg_left hnorm_a₀ (le_of_lt hr_pos)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  · have h_a_C : ‖Q.gnsRep ((r : ℂ) • a₀) - C‖ ≤ 2 * δ := by
      have h1 : Q.gnsRep ((r : ℂ) • a₀) - C =
          ((r - 1 : ℝ) : ℂ) • Q.gnsRep a₀ + (Q.gnsRep a₀ - C) := by
        rw [map_smul, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
        abel
      rw [h1]
      have hr1 : |r - 1| = δ / (1 + δ) := by
        have h1d : (1 : ℝ) + δ ≠ 0 := by positivity
        have : r - 1 = -(δ / (1 + δ)) := by dsimp [r]; field_simp; ring
        rw [this, abs_neg, abs_of_pos (by positivity)]
      calc ‖((r - 1 : ℝ) : ℂ) • Q.gnsRep a₀ + (Q.gnsRep a₀ - C)‖
          ≤ ‖((r - 1 : ℝ) : ℂ) • Q.gnsRep a₀‖ + ‖Q.gnsRep a₀ - C‖ := norm_add_le _ _
        _ = |r - 1| * ‖Q.gnsRep a₀‖ + ‖Q.gnsRep a₀ - C‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (δ / (1 + δ)) * (1 + δ) + δ := by
            rw [hr1]
            exact add_le_add (mul_le_mul_of_nonneg_left hnorm_a₀ (by positivity)) (le_of_lt hnorm_diff)
        _ = 2 * δ := by
            have h1d : (1 : ℝ) + δ ≠ 0 := by positivity
            field_simp; ring
    have hvi_le : ‖v i‖ ≤ M := by
      have hle : ‖v i‖ ≤ ∑ j : Fin n, ‖v j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (v j)) (Finset.mem_univ i)
      dsimp [M]; linarith
    have h2δv : 2 * δ * ‖v i‖ ≤ ε / 2 := by
      calc 2 * δ * ‖v i‖ ≤ 2 * δ * M := mul_le_mul_of_nonneg_left hvi_le (by positivity)
        _ = ε / 2 := by dsimp [δ]; field_simp; ring
    calc ‖Q.gnsRep ((r : ℂ) • a₀) (v i) - v i‖
        = ‖(Q.gnsRep ((r : ℂ) • a₀) - C) (v i) + (C (v i) - v i)‖ := by
            simp only [ContinuousLinearMap.sub_apply]; abel_nf
      _ ≤ ‖(Q.gnsRep ((r : ℂ) • a₀) - C) (v i)‖ + ‖C (v i) - v i‖ := norm_add_le _ _
      _ ≤ ‖Q.gnsRep ((r : ℂ) • a₀) - C‖ * ‖v i‖ + ‖C (v i) - v i‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) le_rfl
      _ ≤ (2 * δ) * ‖v i‖ + ‖C (v i) - v i‖ :=
          add_le_add (mul_le_mul_of_nonneg_right h_a_C (norm_nonneg _)) le_rfl
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h2δv (hCv i)
      _ = ε := add_halves ε

end DoubleCommutantAndApproximation

section WeightUniqueness

variable {A : Type u} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [StarModule ℂ A]

private lemma gnsRep_mem_vNAlgebra (Q : AlgebraicQuantumGroup A) (a : A) :
    Q.gnsRep a ∈ Q.vNAlgebra := by
  rw [show Q.gnsRep a ∈ Q.vNAlgebra ↔ Q.gnsRep a ∈ StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (Set.range Q.gnsRep) : Set (L2 Q →L[ℂ] L2 Q)) from Iff.rfl]
  rw [StarSubalgebra.mem_centralizer_iff]
  intro z hz
  have hza := (StarSubalgebra.mem_centralizer_iff ℂ).mp hz (Q.gnsRep a) ⟨a, rfl⟩
  refine ⟨hza.1.symm, ?_⟩
  have hstar : star z ∈ StarSubalgebra.centralizer ℂ (Set.range Q.gnsRep) := star_mem hz
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp hstar (Q.gnsRep a) ⟨a, rfl⟩).1.symm

private lemma star_mul_self_nonneg_clm (Q : AlgebraicQuantumGroup A)
    (T : L2 Q →L[ℂ] L2 Q) : 0 ≤ star T * T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨by rw [IsSelfAdjoint, star_mul, star_star], fun z => ?_⟩
  change 0 ≤ RCLike.re ⟪(star T * T) z, z⟫_ℂ
  change 0 ≤ RCLike.re ⟪T.adjoint (T z), z⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
  positivity

private lemma mul_star_mul_le_of_norm_le_one (Q : AlgebraicQuantumGroup A)
    {a x : L2 Q →L[ℂ] L2 Q} (ha : ‖a‖ ≤ 1) :
    star (a * x) * (a * x) ≤ star x * x := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨by rw [IsSelfAdjoint, star_sub, star_mul, star_mul, star_star, star_star], fun z => ?_⟩
  change 0 ≤ RCLike.re ⟪(star x * x - star (a * x) * (a * x)) z, z⟫_ℂ
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, map_sub]
  have h1 : RCLike.re ⟪(star x * x) z, z⟫_ℂ = ‖x z‖ ^ 2 := by
    change RCLike.re ⟪x.adjoint (x z), z⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
  have h2 : RCLike.re ⟪(star (a * x) * (a * x)) z, z⟫_ℂ = ‖a (x z)‖ ^ 2 := by
    change RCLike.re ⟪(a * x).adjoint (a (x z)), z⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_left]
    change RCLike.re ⟪a (x z), a (x z)⟫_ℂ = _
    rw [inner_self_eq_norm_sq]
  rw [h1, h2]
  have hle : ‖a (x z)‖ ≤ ‖x z‖ := by
    calc ‖a (x z)‖ ≤ ‖a‖ * ‖x z‖ := ContinuousLinearMap.le_opNorm a (x z)
      _ ≤ 1 * ‖x z‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ = ‖x z‖ := one_mul _
  nlinarith [norm_nonneg (a (x z)), norm_nonneg (x z)]

private lemma nonneg_add_clm (Q : AlgebraicQuantumGroup A)
    {x y : L2 Q →L[ℂ] L2 Q} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hx hy ⊢
  exact hx.add hy

private lemma nonneg_sum_clm (Q : AlgebraicQuantumGroup A)
    {ι : Type*} (s : Finset ι) (f : ι → L2 Q →L[ℂ] L2 Q)
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact nonneg_add_clm Q (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma eta_mono (Q : AlgebraicQuantumGroup A) (η : Q.RightInvariantNSFWeight)
    {x y : L2 Q →L[ℂ] L2 Q} (hx : x ∈ Q.vNAlgebra) (hy : y ∈ Q.vNAlgebra)
    (hx0 : 0 ≤ x) (hxy : x ≤ y) : η.toFun x ≤ η.toFun y := by
  have hsub_mem : y - x ∈ Q.vNAlgebra := sub_mem hy hx
  have hsub_pos : 0 ≤ y - x := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    exact hxy
  have hsum : y = x + (y - x) := (add_sub_cancel x y).symm
  conv_rhs => rw [hsum]
  rw [η.map_add x (y - x) hx hsub_mem hx0 hsub_pos]
  exact le_self_add

private lemma eta_sum (Q : AlgebraicQuantumGroup A) (η : Q.RightInvariantNSFWeight)
    {ι : Type*} (s : Finset ι) (f : ι → L2 Q →L[ℂ] L2 Q)
    (hmem : ∀ i ∈ s, f i ∈ Q.vNAlgebra) (hpos : ∀ i ∈ s, 0 ≤ f i) :
    η.toFun (∑ i ∈ s, f i) = ∑ i ∈ s, η.toFun (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [η.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs_mem : ∑ i ∈ s, f i ∈ Q.vNAlgebra :=
      sum_mem fun i hi => hmem i (Finset.mem_insert_of_mem hi)
    have hs_pos : 0 ≤ ∑ i ∈ s, f i :=
      nonneg_sum_clm Q s f fun i hi => hpos i (Finset.mem_insert_of_mem hi)
    rw [η.map_add (f a) (∑ i ∈ s, f i) (hmem a (Finset.mem_insert_self a s)) hs_mem
      (hpos a (Finset.mem_insert_self a s)) hs_pos,
      ih (fun i hi => hmem i (Finset.mem_insert_of_mem hi))
         (fun i hi => hpos i (Finset.mem_insert_of_mem hi))]

private lemma eta_eq_on_gnsRep (Q : AlgebraicQuantumGroup A)
    (η₁ η₂ : Q.RightInvariantNSFWeight) {a : A} (ha : 0 ≤ Q.gnsRep a) :
    η₁.toFun (Q.gnsRep a) = η₂.toFun (Q.gnsRep a) := by
  obtain ⟨h1_ne, h1_eq⟩ := η₁.extendsIntegral a ha
  obtain ⟨h2_ne, h2_eq⟩ := η₂.extendsIntegral a ha
  have hreal : (η₁.toFun (Q.gnsRep a)).toReal = (η₂.toFun (Q.gnsRep a)).toReal :=
    Complex.ofReal_injective (h1_eq.trans h2_eq.symm)
  exact (ENNReal.toReal_eq_toReal_iff' h1_ne h2_ne).mp hreal

private lemma exists_unit_Lambda (Q : AlgebraicQuantumGroup A) :
    ∃ b : A, ‖Q.Lambda b‖ = 1 := by
  obtain ⟨u, hu⟩ := exists_rightIntegral_eq_one Q
  obtain ⟨n, xs, ys, hxy⟩ := exists_sum_mul_eq Q u
  have hex : ∃ i : Fin n, Q.rightIntegral (xs i * ys i) ≠ 0 := by
    by_contra hall
    push_neg at hall
    have h0 : Q.rightIntegral u = 0 := by
      rw [← hxy, map_sum]
      exact Finset.sum_eq_zero fun i _ => hall i
    rw [hu] at h0
    exact one_ne_zero h0
  obtain ⟨i, hi⟩ := hex
  have hne : Q.Lambda (ys i) ≠ 0 := by
    intro h0
    have h1 : ⟪Q.Lambda (star (xs i)), Q.Lambda (ys i)⟫_ℂ = 0 := by rw [h0, inner_zero_right]
    rw [Lambda_inner, star_star] at h1
    exact hi h1
  have hnorm_pos : 0 < ‖Q.Lambda (ys i)‖ := norm_pos_iff.mpr hne
  refine ⟨((‖Q.Lambda (ys i)‖⁻¹ : ℝ) : ℂ) • ys i, ?_⟩
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (ne_of_gt hnorm_pos)

private lemma rTensor_completion_comp (Q : AlgebraicQuantumGroup A) (x y : L2 Q →L[ℂ] L2 Q) :
    ((x * y).rTensor (L2 Q)).completion =
      (x.rTensor (L2 Q)).completion ∘L (y.rTensor (L2 Q)).completion := by
  ext w
  refine UniformSpace.Completion.induction_on w
    (isClosed_eq ((x * y).rTensor (L2 Q)).completion.continuous
      ((x.rTensor (L2 Q)).completion.comp (y.rTensor (L2 Q)).completion).continuous) fun u => ?_
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.completion_apply_coe,
      ContinuousLinearMap.rTensor_tmul]
    rfl
  | add u₁ u₂ h₁ h₂ =>
    simp only [UniformSpace.Completion.coe_add, map_add, h₁, h₂]

private lemma rTensor_completion_adjoint (Q : AlgebraicQuantumGroup A) (x : L2 Q →L[ℂ] L2 Q) :
    ((star x).rTensor (L2 Q)).completion = ((x.rTensor (L2 Q)).completion).adjoint := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun w₁ w₂ => ?_
  refine UniformSpace.Completion.induction_on w₁
    (isClosed_eq (continuous_inner.comp (((star x).rTensor (L2 Q)).completion.continuous.prodMk continuous_const))
      (continuous_inner.comp (continuous_id.prodMk continuous_const))) fun u₁ => ?_
  refine UniformSpace.Completion.induction_on w₂
    (isClosed_eq (continuous_inner.comp (continuous_const.prodMk continuous_id))
      (continuous_inner.comp (continuous_const.prodMk (x.rTensor (L2 Q)).completion.continuous))) fun u₂ => ?_
  induction u₁ using TensorProduct.induction_on with
  | zero => simp
  | tmul p₁ q₁ =>
    induction u₂ using TensorProduct.induction_on with
    | zero => simp
    | tmul p₂ q₂ =>
      simp only [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.rTensor_tmul,
        UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]
      congr 1
      exact ContinuousLinearMap.adjoint_inner_left x p₂ p₁
    | add u₂₁ u₂₂ h₁ h₂ =>
      simp only [UniformSpace.Completion.coe_add, map_add, inner_add_right, h₁, h₂]
  | add u₁₁ u₁₂ h₁ h₂ =>
    simp only [UniformSpace.Completion.coe_add, map_add, inner_add_left, h₁, h₂]

private lemma comulVN_mul (Q : AlgebraicQuantumGroup A) (x y : L2 Q →L[ℂ] L2 Q) :
    Q.comulVN (x * y) = Q.comulVN x * Q.comulVN y := by
  ext w
  simp only [comulVN, ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.symm_apply_apply]
  rw [rTensor_completion_comp]
  rfl

private lemma comulVN_star (Q : AlgebraicQuantumGroup A) (x : L2 Q →L[ℂ] L2 Q) :
    Q.comulVN (star x) = (Q.comulVN x).adjoint := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun w₁ w₂ => ?_
  simp only [comulVN, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [← Q.multUnitary.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
    rTensor_completion_adjoint, ContinuousLinearMap.adjoint_inner_left,
    ← Q.multUnitary.inner_map_map, LinearIsometryEquiv.apply_symm_apply]

private lemma rTensor_completion_insertRight (Q : AlgebraicQuantumGroup A)
    (T : L2 Q →L[ℂ] L2 Q) (ξ ζ : L2 Q) :
    (T.rTensor (L2 Q)).completion (Q.insertRight ξ ζ) = Q.insertRight ξ (T ζ) := by
  change (T.rTensor (L2 Q)).completion ((ζ ⊗ₜ[ℂ] ξ : L2 Q ⊗[ℂ] L2 Q) : L2Tensor Q) = _
  rw [ContinuousLinearMap.completion_apply_coe]
  rfl

private lemma insertRight_adjoint_rTensor (Q : AlgebraicQuantumGroup A)
    (T : L2 Q →L[ℂ] L2 Q) (ξ : L2 Q) :
    (Q.insertRight ξ).adjoint ∘L (T.rTensor (L2 Q)).completion = T ∘L (Q.insertRight ξ).adjoint := by
  ext w
  apply ext_inner_left ℂ
  intro ζ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [← ContinuousLinearMap.adjoint_inner_left, ← rTensor_completion_adjoint,
    rTensor_completion_insertRight, ← ContinuousLinearMap.adjoint_inner_right]
  exact ContinuousLinearMap.adjoint_inner_left T ((Q.insertRight ξ).adjoint w) ζ

private lemma rightSlice_star_mul_self_nonneg (Q : AlgebraicQuantumGroup A)
    (y : L2 Q →L[ℂ] L2 Q) (ξ : L2 Q) :
    0 ≤ Q.rightSlice (star y * y) ξ := by
  let S : L2 Q →L[ℂ] L2Tensor Q := Q.comulVN y ∘L Q.insertRight ξ
  have hS : Q.rightSlice (star y * y) ξ = S.adjoint ∘L S := by
    ext ζ
    simp only [rightSlice, S, ContinuousLinearMap.comp_apply, comulVN_mul,
      ContinuousLinearMap.mul_apply, comulVN_star, ContinuousLinearMap.adjoint_comp]
  rw [hS, ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨?_, fun ζ => ?_⟩
  · change (S.adjoint ∘L S).adjoint = S.adjoint ∘L S
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  · change 0 ≤ RCLike.re ⟪S.adjoint (S ζ), ζ⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
    positivity

private lemma rightSlice_mem_vNAlgebra (Q : AlgebraicQuantumGroup A)
    {x : L2 Q →L[ℂ] L2 Q} (hx : x ∈ Q.vNAlgebra) (ξ : L2 Q) :
    Q.rightSlice x ξ ∈ Q.vNAlgebra := by
  -- Helper: any `z ∈ (range gnsRep)'` satisfies `(z ⊗ 1) ∘ Δ̃(x) = Δ̃(x) ∘ (z ⊗ 1)`
  have hcomm_comul : ∀ z : L2 Q →L[ℂ] L2 Q,
      z ∈ StarSubalgebra.centralizer ℂ (Set.range Q.gnsRep) →
      (z.rTensor (L2 Q)).completion ∘L Q.comulVN x = Q.comulVN x ∘L (z.rTensor (L2 Q)).completion := by
    intro z hz
    have hcomm_gns : ∀ a : A,
        (z.rTensor (L2 Q)).completion ∘L Q.comulVN (Q.gnsRep a) =
          Q.comulVN (Q.gnsRep a) ∘L (z.rTensor (L2 Q)).completion := by
      intro a
      -- First check on `Q.insertRight (Q.Lambda s) ζ` for all `s : A, ζ : L2 Q`
      have h_on_s : ∀ (s : A) (ζ : L2 Q),
          (z.rTensor (L2 Q)).completion (Q.comulVN (Q.gnsRep a) (Q.insertRight (Q.Lambda s) ζ)) =
            Q.comulVN (Q.gnsRep a) ((z.rTensor (L2 Q)).completion (Q.insertRight (Q.Lambda s) ζ)) := by
        intro s ζ
        obtain ⟨n, us, vs, huv⟩ := TensorProduct.exists_sum_tmul_eq (Q.T1 (a ⊗ₜ[ℂ] s))
        have hact : ∀ u : L2 Q,
            Q.comulVN (Q.gnsRep a) (Q.insertRight (Q.Lambda s) u) =
              ∑ i : Fin n, Q.insertRight (Q.Lambda (vs i)) (Q.gnsRep (us i) u) := by
          intro u
          refine (denseRange_Lambda Q).induction ?_
            (isClosed_eq ((Q.comulVN (Q.gnsRep a)).continuous.comp (Q.insertRight (Q.Lambda s)).continuous)
              (continuous_finset_sum Finset.univ fun i _ =>
                (Q.insertRight (Q.Lambda (vs i))).continuous.comp (Q.gnsRep (us i)).continuous)) u
          rintro _ ⟨r, rfl⟩
          rw [insertRight_Lambda, comulVN_gnsRep_Lambda₂]
          have hfst : (Q.comul a).fst (r ⊗ₜ[ℂ] s) = ∑ i : Fin n, (us i * r) ⊗ₜ[ℂ] vs i := by
            have h1 : (Q.comul a).fst (r ⊗ₜ[ℂ] s) =
                (AlgMultiplier.tensorOneMul r).snd (Q.T1 (a ⊗ₜ[ℂ] s)) := by
              apply ofAlg_injective (isNonDegenerate_tensor Q)
              rw [← mul_ofAlg (isNonDegenerate_tensor Q), ← ofAlg_mul_right (isNonDegenerate_tensor Q),
                Q.T1_spec, ← oneTensorMul_comm_tensorOneMul r s, mul_assoc_mult]
            rw [h1, huv, map_sum]
            rfl
          rw [hfst, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [gnsRep_apply, insertRight_Lambda]
        rw [rTensor_completion_insertRight, hact ζ, hact (z ζ), map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [rTensor_completion_insertRight]
        have hza := ((StarSubalgebra.mem_centralizer_iff ℂ).mp hz (Q.gnsRep (us i)) ⟨us i, rfl⟩).1
        have := congr_arg (fun T : L2 Q →L[ℂ] L2 Q => T ζ) hza
        change Q.gnsRep (us i) (z ζ) = z (Q.gnsRep (us i) ζ) at this
        rw [this]
      ext w
      refine (denseRange_Lambda₂ Q).induction ?_
        (isClosed_eq ((z.rTensor (L2 Q)).completion.comp (Q.comulVN (Q.gnsRep a))).continuous
          ((Q.comulVN (Q.gnsRep a)).comp (z.rTensor (L2 Q)).completion).continuous) w
      rintro _ ⟨u, rfl⟩
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul r s => exact h_on_s s (Q.Lambda r)
      | add u₁ u₂ h₁ h₂ => simp only [map_add, ContinuousLinearMap.comp_apply, h₁, h₂]
    -- Conjugate by `V*`: `Z_V := V* (z ⊗ 1) V` commutes with `gnsRep a ⊗ 1`
    let V : L2Tensor Q →L[ℂ] L2Tensor Q := Q.multUnitary.toLinearIsometry.toContinuousLinearMap
    let V' : L2Tensor Q →L[ℂ] L2Tensor Q := Q.multUnitary.symm.toLinearIsometry.toContinuousLinearMap
    let ZV : L2Tensor Q →L[ℂ] L2Tensor Q := V' ∘L (z.rTensor (L2 Q)).completion ∘L V
    have hVV' : ∀ w : L2Tensor Q, V (V' w) = w := Q.multUnitary.apply_symm_apply
    have hV'V : ∀ w : L2Tensor Q, V' (V w) = w := Q.multUnitary.symm_apply_apply
    have hZV_gns : ∀ a : A,
        ZV ∘L ((Q.gnsRep a).rTensor (L2 Q)).completion =
          ((Q.gnsRep a).rTensor (L2 Q)).completion ∘L ZV := by
      intro a
      ext w
      have h := congr_arg (fun T : L2Tensor Q →L[ℂ] L2Tensor Q => V' (T (V w))) (hcomm_gns a)
      simpa only [ZV, comulVN, ContinuousLinearMap.comp_apply, V, V',
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply] using h
    -- Every slice `E_{ξ₁}* Z_V E_{ξ₂}` lies in `(range gnsRep)'`
    have hZV_x : ZV ∘L (x.rTensor (L2 Q)).completion = (x.rTensor (L2 Q)).completion ∘L ZV := by
      have hslice_mem : ∀ ξ₁ ξ₂ : L2 Q,
          (Q.insertRight ξ₁).adjoint ∘L ZV ∘L Q.insertRight ξ₂ ∈
            StarSubalgebra.centralizer ℂ (Set.range Q.gnsRep) := by
        intro ξ₁ ξ₂
        rw [StarSubalgebra.mem_centralizer_iff]
        rintro _ ⟨a, rfl⟩
        have hstep : ∀ T : L2 Q →L[ℂ] L2 Q,
            ZV ∘L (T.rTensor (L2 Q)).completion = (T.rTensor (L2 Q)).completion ∘L ZV →
            T * ((Q.insertRight ξ₁).adjoint ∘L ZV ∘L Q.insertRight ξ₂) =
              ((Q.insertRight ξ₁).adjoint ∘L ZV ∘L Q.insertRight ξ₂) * T := by
          intro T hT
          ext ζ
          change T ((Q.insertRight ξ₁).adjoint (ZV (Q.insertRight ξ₂ ζ))) =
            (Q.insertRight ξ₁).adjoint (ZV (Q.insertRight ξ₂ (T ζ)))
          rw [← rTensor_completion_insertRight]
          have h1 := congr_arg (fun f : L2Tensor Q →L[ℂ] L2Tensor Q => (Q.insertRight ξ₁).adjoint (f (Q.insertRight ξ₂ ζ))) hT
          simp only [ContinuousLinearMap.comp_apply] at h1
          rw [h1]
          have h2 := congr_arg (fun f : L2Tensor Q →L[ℂ] L2 Q => f (ZV (Q.insertRight ξ₂ ζ)))
            (insertRight_adjoint_rTensor Q T ξ₁)
          exact h2.symm
        refine ⟨hstep (Q.gnsRep a) (hZV_gns a), ?_⟩
        rw [← map_star]
        exact hstep (Q.gnsRep (star a)) (hZV_gns (star a))
      ext w
      refine UniformSpace.Completion.induction_on w
        (isClosed_eq (ZV.comp (x.rTensor (L2 Q)).completion).continuous
          ((x.rTensor (L2 Q)).completion.comp ZV).continuous) fun u => ?_
      induction u using TensorProduct.induction_on with
      | zero => simp [UniformSpace.Completion.coe_zero]
      | tmul ζ₂ ξ₂ =>
        apply ext_inner_left ℂ
        intro v
        refine UniformSpace.Completion.induction_on v
          (isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const))
            (continuous_inner.comp (continuous_id.prodMk continuous_const))) fun u₁ => ?_
        induction u₁ using TensorProduct.induction_on with
        | zero => simp [UniformSpace.Completion.coe_zero]
        | tmul ζ₁ ξ₁ =>
          have hcomm_slice := ((StarSubalgebra.mem_centralizer_iff ℂ).mp hx _ (hslice_mem ξ₁ ξ₂)).1
          have happly := congr_arg (fun f : L2 Q →L[ℂ] L2 Q => ⟪ζ₁, f ζ₂⟫_ℂ) hcomm_slice
          change ⟪ζ₁, (Q.insertRight ξ₁).adjoint (ZV (Q.insertRight ξ₂ (x ζ₂)))⟫_ℂ =
            ⟪ζ₁, x ((Q.insertRight ξ₁).adjoint (ZV (Q.insertRight ξ₂ ζ₂)))⟫_ℂ at happly
          have hlhs : ⟪((ζ₁ ⊗ₜ[ℂ] ξ₁ : L2 Q ⊗[ℂ] L2 Q) : L2Tensor Q),
              (ZV ∘L (x.rTensor (L2 Q)).completion) ((ζ₂ ⊗ₜ[ℂ] ξ₂ : L2 Q ⊗[ℂ] L2 Q) : L2Tensor Q)⟫_ℂ =
              ⟪ζ₁, (Q.insertRight ξ₁).adjoint (ZV (Q.insertRight ξ₂ (x ζ₂)))⟫_ℂ := by
            rw [ContinuousLinearMap.adjoint_inner_right]
            change ⟪Q.insertRight ξ₁ ζ₁, ZV ((x.rTensor (L2 Q)).completion (Q.insertRight ξ₂ ζ₂))⟫_ℂ = _
            rw [rTensor_completion_insertRight]
          have hrhs : ⟪((ζ₁ ⊗ₜ[ℂ] ξ₁ : L2 Q ⊗[ℂ] L2 Q) : L2Tensor Q),
              ((x.rTensor (L2 Q)).completion ∘L ZV) ((ζ₂ ⊗ₜ[ℂ] ξ₂ : L2 Q ⊗[ℂ] L2 Q) : L2Tensor Q)⟫_ℂ =
              ⟪ζ₁, x ((Q.insertRight ξ₁).adjoint (ZV (Q.insertRight ξ₂ ζ₂)))⟫_ℂ := by
            have h2 := congr_arg (fun f : L2Tensor Q →L[ℂ] L2 Q => ⟪ζ₁, f (ZV (Q.insertRight ξ₂ ζ₂))⟫_ℂ)
              (insertRight_adjoint_rTensor Q x ξ₁)
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right] at h2
            exact h2
          rw [hlhs, hrhs, happly]
        | add u₁₁ u₁₂ h₁ h₂ => simp only [UniformSpace.Completion.coe_add, inner_add_left, h₁, h₂]
      | add u₁ u₂ h₁ h₂ => simp only [UniformSpace.Completion.coe_add, map_add, h₁, h₂]
    -- Conjugate back by `V`
    ext w
    have h := congr_arg (fun T : L2Tensor Q →L[ℂ] L2Tensor Q => V (T (V' w))) hZV_x
    simpa only [ZV, comulVN, ContinuousLinearMap.comp_apply, V, V',
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply] using h
  -- Finally show `rightSlice x ξ` commutes with every `z ∈ (range gnsRep)'`
  rw [show Q.rightSlice x ξ ∈ Q.vNAlgebra ↔ Q.rightSlice x ξ ∈ StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (Set.range Q.gnsRep) : Set (L2 Q →L[ℂ] L2 Q)) from Iff.rfl]
  rw [StarSubalgebra.mem_centralizer_iff]
  intro z hz
  have hstep : ∀ z' : L2 Q →L[ℂ] L2 Q,
      z' ∈ StarSubalgebra.centralizer ℂ (Set.range Q.gnsRep) →
      z' * Q.rightSlice x ξ = Q.rightSlice x ξ * z' := by
    intro z' hz'
    ext ζ
    change z' ((Q.insertRight ξ).adjoint (Q.comulVN x (Q.insertRight ξ ζ))) =
      (Q.insertRight ξ).adjoint (Q.comulVN x (Q.insertRight ξ (z' ζ)))
    rw [← rTensor_completion_insertRight]
    have h1 := congr_arg (fun f : L2Tensor Q →L[ℂ] L2Tensor Q => (Q.insertRight ξ).adjoint (f (Q.insertRight ξ ζ)))
      (hcomm_comul z' hz')
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [← h1]
    have h2 := congr_arg (fun f : L2Tensor Q →L[ℂ] L2 Q => f (Q.comulVN x (Q.insertRight ξ ζ)))
      (insertRight_adjoint_rTensor Q z' ξ)
    exact h2.symm
  exact ⟨hstep z hz, hstep (star z) (star_mem hz)⟩

private lemma insertRight_adjoint_insertRight (Q : AlgebraicQuantumGroup A)
    (ζ ξ u : L2 Q) :
    (Q.insertRight ζ).adjoint (Q.insertRight ξ u) = ⟪ζ, ξ⟫_ℂ • u := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right]
  change ⟪((v ⊗ₜ[ℂ] ζ : L2 Q ⊗[ℂ] L2 Q) : L2Tensor Q),
    ((u ⊗ₜ[ℂ] ξ : L2 Q ⊗[ℂ] L2 Q) : L2Tensor Q)⟫_ℂ = ⟪ζ, ξ⟫_ℂ * ⟪v, u⟫_ℂ
  rw [UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul, mul_comm]

private lemma column_pythagoras (Q : AlgebraicQuantumGroup A) {d : ℕ}
    (cs : Fin d → A)
    (hortho : ∀ j k : Fin d, ⟪Q.Lambda (cs j), Q.Lambda (cs k)⟫_ℂ = if j = k then 1 else 0)
    (W : L2Tensor Q) :
    ‖W‖ ^ 2 = (∑ j : Fin d, ‖(Q.insertRight (Q.Lambda (cs j))).adjoint W‖ ^ 2) +
      ‖W - (∑ j : Fin d, Q.insertRight (Q.Lambda (cs j)) ((Q.insertRight (Q.Lambda (cs j))).adjoint W))‖ ^ 2 := by
  let E : Fin d → (L2 Q →L[ℂ] L2Tensor Q) := fun j => Q.insertRight (Q.Lambda (cs j))
  let PcolW : L2Tensor Q := ∑ j : Fin d, E j ((E j).adjoint W)
  have hPcol_inner : ⟪PcolW, W⟫_ℂ = ∑ j : Fin d, ⟪(E j).adjoint W, (E j).adjoint W⟫_ℂ := by
    simp only [PcolW, sum_inner, ContinuousLinearMap.adjoint_inner_right]
  have hPcol_self : ⟪PcolW, PcolW⟫_ℂ = ∑ j : Fin d, ⟪(E j).adjoint W, (E j).adjoint W⟫_ℂ := by
    dsimp only [PcolW]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [← ContinuousLinearMap.adjoint_inner_right]
      change ⟪(E j).adjoint W, (Q.insertRight (Q.Lambda (cs j))).adjoint
        (Q.insertRight (Q.Lambda (cs j)) ((E j).adjoint W))⟫_ℂ = _
      rw [insertRight_adjoint_insertRight, hortho j j]
      simp
    · intro k _ hkj
      rw [← ContinuousLinearMap.adjoint_inner_right]
      change ⟪(E j).adjoint W, (Q.insertRight (Q.Lambda (cs j))).adjoint
        (Q.insertRight (Q.Lambda (cs k)) ((E k).adjoint W))⟫_ℂ = 0
      rw [insertRight_adjoint_insertRight, hortho j k, if_neg (Ne.symm hkj)]
      simp
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hinner_sub : ⟪W - PcolW, W - PcolW⟫_ℂ =
      ⟪W, W⟫_ℂ - ∑ j : Fin d, ⟪(E j).adjoint W, (E j).adjoint W⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hPcol_inner, hPcol_self]
    have hconj : ⟪W, PcolW⟫_ℂ = ∑ j : Fin d, ⟪(E j).adjoint W, (E j).adjoint W⟫_ℂ := by
      rw [← inner_conj_symm, hPcol_inner, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_self_eq_norm_sq_to_K]
      simp
    rw [hconj]
    ring
  have hR := congr_arg RCLike.re hinner_sub
  simp only [map_sub, map_sum, inner_self_eq_norm_sq] at hR
  linarith

/-- Key finite-column Bessel comparison: if `‖Q.gnsRep a‖ ≤ 1`, then
`η₂((π(a) x)* (π(a) x)) ≤ η₁(x* x)`. -/
private lemma eta_le_on_gnsRep_mul (Q : AlgebraicQuantumGroup A)
    (η₁ η₂ : Q.RightInvariantNSFWeight)
    {x : L2 Q →L[ℂ] L2 Q} (hx : x ∈ Q.vNAlgebra)
    {a : A} (ha : ‖Q.gnsRep a‖ ≤ 1) :
    η₂.toFun (star (Q.gnsRep a * x) * (Q.gnsRep a * x)) ≤ η₁.toFun (star x * x) := by
  set y : L2 Q →L[ℂ] L2 Q := Q.gnsRep a * x
  have hy_mem : y ∈ Q.vNAlgebra := mul_mem (gnsRep_mem_vNAlgebra Q a) hx
  have hyy_mem : star y * y ∈ Q.vNAlgebra := mul_mem (star_mem hy_mem) hy_mem
  have hyy_pos : 0 ≤ star y * y := star_mul_self_nonneg_clm Q y
  have hxx_mem : star x * x ∈ Q.vNAlgebra := mul_mem (star_mem hx) hx
  obtain ⟨b, hb_norm⟩ := exists_unit_Lambda Q
  have hinv₂ : η₂.toFun (Q.rightSlice (star y * y) (Q.Lambda b)) = η₂.toFun (star y * y) := by
    rw [η₂.rightInvariant (star y * y) hyy_mem hyy_pos (Q.Lambda b), hb_norm]
    simp
  have hinv₁ : η₁.toFun (Q.rightSlice (star y * y) (Q.Lambda b)) = η₁.toFun (star y * y) := by
    rw [η₁.rightInvariant (star y * y) hyy_mem hyy_pos (Q.Lambda b), hb_norm]
    simp
  have hslice_mem : Q.rightSlice (star y * y) (Q.Lambda b) ∈ Q.vNAlgebra :=
    rightSlice_mem_vNAlgebra Q hyy_mem (Q.Lambda b)
  have hslice_pos : 0 ≤ Q.rightSlice (star y * y) (Q.Lambda b) :=
    rightSlice_star_mul_self_nonneg Q y (Q.Lambda b)
  rw [← hinv₂, η₂.normal _ hslice_mem hslice_pos]
  refine iSup_le fun ξ => iSup_le fun _ => iSup_le fun hξ_le => ?_
  unfold normalStateApply
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let w : ℕ → L2Tensor Q := fun n => Q.comulVN y (Q.insertRight (Q.Lambda b) (ξ n))
  have hterm_eq : ∀ n : ℕ,
      RCLike.re ⟪ξ n, Q.rightSlice (star y * y) (Q.Lambda b) (ξ n)⟫_ℂ = ‖w n‖ ^ 2 := by
    intro n
    change RCLike.re ⟪ξ n, (Q.insertRight (Q.Lambda b)).adjoint
      (Q.comulVN (star y * y) (Q.insertRight (Q.Lambda b) (ξ n)))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, comulVN_mul, ContinuousLinearMap.mul_apply,
      comulVN_star, ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (w n)
  simp_rw [hterm_eq]
  by_cases htop : η₁.toFun (star x * x) = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  let δ : ℝ := Real.sqrt ((ε : ℝ) / ((s.card : ℝ) + 1))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_sq : δ ^ 2 = (ε : ℝ) / ((s.card : ℝ) + 1) := Real.sq_sqrt (by positivity)
  have happrox : ∀ n : ℕ, ∃ u : A ⊗[ℂ] A, ‖w n - Q.Lambda₂ u‖ < δ := fun n => by
    obtain ⟨u, hu⟩ := Metric.mem_closure_range_iff.mp (denseRange_Lambda₂ Q (w n)) δ hδ_pos
    exact ⟨u, by simpa [dist_eq_norm] using hu⟩
  choose u hu using happrox
  have hexp : ∀ n : ℕ, ∃ (m : ℕ) (ps qs : Fin m → A), u n = ∑ k : Fin m, ps k ⊗ₜ[ℂ] qs k :=
    fun n => TensorProduct.exists_sum_tmul_eq (u n)
  choose m ps qs hpsqs using hexp
  classical
  let S_fin : Finset (L2 Q) := s.biUnion fun n => Finset.univ.image fun k : Fin (m n) => Q.Lambda (qs n k)
  let F : Submodule ℂ (L2 Q) := Submodule.span ℂ (S_fin : Set (L2 Q))
  have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ S_fin.finite_toSet
  have hF_le : F ≤ LinearMap.range Q.Lambda := by
    rw [Submodule.span_le]
    intro v hv
    simp only [S_fin, Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_image, Finset.coe_univ,
      Set.image_univ, Set.mem_range] at hv
    obtain ⟨n, _, k, rfl⟩ := hv
    exact ⟨qs n k, rfl⟩
  let e : OrthonormalBasis (Fin (Module.finrank ℂ F)) ℂ F := stdOrthonormalBasis ℂ F
  have hc_ex : ∀ j : Fin (Module.finrank ℂ F), ∃ c : A, Q.Lambda c = (e j : L2 Q) :=
    fun j => hF_le (e j).2
  choose cs hcs using hc_ex
  have hortho : ∀ j k : Fin (Module.finrank ℂ F),
      ⟪Q.Lambda (cs j), Q.Lambda (cs k)⟫_ℂ = if j = k then 1 else 0 := by
    intro j k
    rw [hcs j, hcs k]
    change ⟪e j, e k⟫_ℂ = _
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl]
      have h1 := @inner_self_eq_norm_sq_to_K ℂ _ _ _ _ (e j)
      rw [h1, e.orthonormal.1 j]
      simp
    · rw [if_neg hjk]
      exact e.orthonormal.2 hjk
  let E : Fin (Module.finrank ℂ F) → (L2 Q →L[ℂ] L2Tensor Q) := fun j => Q.insertRight (Q.Lambda (cs j))
  let Pcol : L2Tensor Q →L[ℂ] L2Tensor Q := ∑ j : Fin (Module.finrank ℂ F), E j ∘L (E j).adjoint
  have hPythag : ∀ W : L2Tensor Q,
      ‖W‖ ^ 2 = (∑ j : Fin (Module.finrank ℂ F), ‖(E j).adjoint W‖ ^ 2) + ‖W - Pcol W‖ ^ 2 := fun W => by
    have h := column_pythagoras Q cs hortho W
    have hP : Pcol W = ∑ j : Fin (Module.finrank ℂ F), E j ((E j).adjoint W) := by
      simp only [Pcol, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
    rwa [← hP] at h
  have hPcol_fixes : ∀ n ∈ s, Pcol (Q.Lambda₂ (u n)) = Q.Lambda₂ (u n) := by
    intro n hn
    rw [hpsqs n, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hq_mem : Q.Lambda (qs n k) ∈ F := by
      apply Submodule.subset_span
      simp only [S_fin, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨n, hn, k, rfl⟩
    let qF : F := ⟨Q.Lambda (qs n k), hq_mem⟩
    have hrepr : ∑ j : Fin (Module.finrank ℂ F), ⟪Q.Lambda (cs j), Q.Lambda (qs n k)⟫_ℂ • Q.Lambda (cs j) =
        Q.Lambda (qs n k) := by
      have h := congr_arg (Subtype.val : F → L2 Q) (e.sum_repr' qF)
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h
      convert h using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcs j]; rfl
    rw [show Pcol (Q.Lambda₂ (ps n k ⊗ₜ[ℂ] qs n k)) =
        ∑ j : Fin (Module.finrank ℂ F), Q.insertRight (Q.Lambda (cs j))
          ((Q.insertRight (Q.Lambda (cs j))).adjoint
            (Q.insertRight (Q.Lambda (qs n k)) (Q.Lambda (ps n k)))) by
      simp only [Pcol, E, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
        insertRight_Lambda]]
    have hterm : ∀ j : Fin (Module.finrank ℂ F),
        Q.insertRight (Q.Lambda (cs j)) ((Q.insertRight (Q.Lambda (cs j))).adjoint
          (Q.insertRight (Q.Lambda (qs n k)) (Q.Lambda (ps n k)))) =
        ((Q.Lambda (ps n k) ⊗ₜ[ℂ] (⟪Q.Lambda (cs j), Q.Lambda (qs n k)⟫_ℂ • Q.Lambda (cs j)) :
            L2 Q ⊗[ℂ] L2 Q) : L2Tensor Q) := by
      intro j
      rw [insertRight_adjoint_insertRight]
      change (( (⟪Q.Lambda (cs j), Q.Lambda (qs n k)⟫_ℂ • Q.Lambda (ps n k)) ⊗ₜ[ℂ] Q.Lambda (cs j) :
          L2 Q ⊗[ℂ] L2 Q) : L2Tensor Q) = _
      rw [TensorProduct.smul_tmul]
    simp_rw [hterm]
    have hcoe_sum : ∑ j : Fin (Module.finrank ℂ F),
        UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := L2 Q ⊗[ℂ] L2 Q)
          (Q.Lambda (ps n k) ⊗ₜ[ℂ] (⟪Q.Lambda (cs j), Q.Lambda (qs n k)⟫_ℂ • Q.Lambda (cs j))) =
        UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := L2 Q ⊗[ℂ] L2 Q)
          (∑ j : Fin (Module.finrank ℂ F),
            (Q.Lambda (ps n k) ⊗ₜ[ℂ] (⟪Q.Lambda (cs j), Q.Lambda (qs n k)⟫_ℂ • Q.Lambda (cs j)))) :=
      (map_sum (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := L2 Q ⊗[ℂ] L2 Q)) _ _).symm
    change ∑ j : Fin (Module.finrank ℂ F),
        UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := L2 Q ⊗[ℂ] L2 Q)
          (Q.Lambda (ps n k) ⊗ₜ[ℂ] (⟪Q.Lambda (cs j), Q.Lambda (qs n k)⟫_ℂ • Q.Lambda (cs j))) = _
    rw [hcoe_sum, ← TensorProduct.tmul_sum, hrepr]
    rfl
  let ys : Fin (Module.finrank ℂ F) → (L2 Q →L[ℂ] L2 Q) :=
    fun j => sliceOp Q y (Q.Lambda (cs j)) (Q.Lambda b)
  have hys_range : ∀ j : Fin (Module.finrank ℂ F), ys j ∈ Set.range Q.gnsRep :=
    fun j => sliceOp_gnsRep_mul_mem_range Q hx a b (cs j)
  let TF : L2 Q →L[ℂ] L2 Q := ∑ j : Fin (Module.finrank ℂ F), star (ys j) * ys j
  have hTF_mem : TF ∈ Q.vNAlgebra :=
    sum_mem fun j _ => by
      obtain ⟨r, hr⟩ := hys_range j
      rw [← hr]
      exact mul_mem (star_mem (gnsRep_mem_vNAlgebra Q r)) (gnsRep_mem_vNAlgebra Q r)
  have hTF_pos : 0 ≤ TF := nonneg_sum_clm Q Finset.univ _ fun j _ => star_mul_self_nonneg_clm Q (ys j)
  have hTF_le : TF ≤ Q.rightSlice (star y * y) (Q.Lambda b) := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    refine ⟨?_, fun ζ => ?_⟩
    · exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hslice_pos).isSelfAdjoint.sub
        ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hTF_pos).isSelfAdjoint
    · change 0 ≤ RCLike.re ⟪(Q.rightSlice (star y * y) (Q.Lambda b) - TF) ζ, ζ⟫_ℂ
      rw [sub_apply, inner_sub_left, map_sub]
      have h1 : RCLike.re ⟪Q.rightSlice (star y * y) (Q.Lambda b) ζ, ζ⟫_ℂ =
          ‖Q.comulVN y (Q.insertRight (Q.Lambda b) ζ)‖ ^ 2 := by
        change RCLike.re ⟪(Q.insertRight (Q.Lambda b)).adjoint
          (Q.comulVN (star y * y) (Q.insertRight (Q.Lambda b) ζ)), ζ⟫_ℂ = _
        rw [ContinuousLinearMap.adjoint_inner_left, comulVN_mul, ContinuousLinearMap.mul_apply,
          comulVN_star, ContinuousLinearMap.adjoint_inner_left]
        exact inner_self_eq_norm_sq _
      have h2 : RCLike.re ⟪TF ζ, ζ⟫_ℂ =
          ∑ j : Fin (Module.finrank ℂ F), ‖(E j).adjoint (Q.comulVN y (Q.insertRight (Q.Lambda b) ζ))‖ ^ 2 := by
        simp only [TF, FunLike.coe_sum, Finset.sum_apply, sum_inner, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change RCLike.re ⟪(ys j).adjoint (ys j ζ), ζ⟫_ℂ = _
        rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
        rfl
      rw [h1, h2, hPythag (Q.comulVN y (Q.insertRight (Q.Lambda b) ζ))]
      linarith [sq_nonneg ‖Q.comulVN y (Q.insertRight (Q.Lambda b) ζ) -
        Pcol (Q.comulVN y (Q.insertRight (Q.Lambda b) ζ))‖]
  have hη₂_TF : η₂.toFun TF ≤ η₁.toFun (star x * x) := by
    have hη_eq : η₂.toFun TF = η₁.toFun TF := by
      rw [eta_sum Q η₂, eta_sum Q η₁]
      · refine Finset.sum_congr rfl fun j _ => ?_
        obtain ⟨r, hr⟩ := hys_range j
        have hsr : star (ys j) * ys j = Q.gnsRep (star r * r) := by
          rw [← hr, map_mul, map_star]
        rw [hsr]
        exact eta_eq_on_gnsRep Q η₂ η₁ (hsr ▸ star_mul_self_nonneg_clm Q (ys j))
      · intro j _; obtain ⟨r, hr⟩ := hys_range j; rw [← hr]
        exact mul_mem (star_mem (gnsRep_mem_vNAlgebra Q r)) (gnsRep_mem_vNAlgebra Q r)
      · intro j _; exact star_mul_self_nonneg_clm Q (ys j)
      · intro j _; obtain ⟨r, hr⟩ := hys_range j; rw [← hr]
        exact mul_mem (star_mem (gnsRep_mem_vNAlgebra Q r)) (gnsRep_mem_vNAlgebra Q r)
      · intro j _; exact star_mul_self_nonneg_clm Q (ys j)
    calc η₂.toFun TF = η₁.toFun TF := hη_eq
      _ ≤ η₁.toFun (Q.rightSlice (star y * y) (Q.Lambda b)) :=
          eta_mono Q η₁ hTF_mem hslice_mem hTF_pos hTF_le
      _ = η₁.toFun (star y * y) := hinv₁
      _ ≤ η₁.toFun (star x * x) :=
          eta_mono Q η₁ hyy_mem hxx_mem hyy_pos (mul_star_mul_le_of_norm_le_one Q ha)
  have hterm_le : ∀ n ∈ s,
      ENNReal.ofReal (‖w n‖ ^ 2) ≤
        ENNReal.ofReal (RCLike.re ⟪ξ n, TF (ξ n)⟫_ℂ) + ENNReal.ofReal (δ ^ 2) := by
    intro n hn
    rw [← ENNReal.ofReal_add
      (((ContinuousLinearMap.nonneg_iff_isPositive _).mp hTF_pos).re_inner_nonneg_right (ξ n))
      (sq_nonneg δ)]
    apply ENNReal.ofReal_le_ofReal
    have hpyth := hPythag (w n)
    have hcol : ∑ j : Fin (Module.finrank ℂ F), ‖(E j).adjoint (w n)‖ ^ 2 =
        RCLike.re ⟪ξ n, TF (ξ n)⟫_ℂ := by
      simp only [TF, FunLike.coe_sum, Finset.sum_apply, inner_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change _ = RCLike.re ⟪ξ n, (ys j).adjoint (ys j (ξ n))⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
      rfl
    have herr : ‖w n - Pcol (w n)‖ ^ 2 ≤ δ ^ 2 := by
      have hrew : w n - Pcol (w n) = (w n - Q.Lambda₂ (u n)) - Pcol (w n - Q.Lambda₂ (u n)) := by
        rw [map_sub, hPcol_fixes n hn]; abel
      rw [hrew]
      have hle_diff : ‖(w n - Q.Lambda₂ (u n)) - Pcol (w n - Q.Lambda₂ (u n))‖ ^ 2 ≤
          ‖w n - Q.Lambda₂ (u n)‖ ^ 2 := by
        have hp := hPythag (w n - Q.Lambda₂ (u n))
        have hsum_nn : 0 ≤ ∑ j : Fin (Module.finrank ℂ F),
            ‖(E j).adjoint (w n - Q.Lambda₂ (u n))‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      exact hle_diff.trans (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt (hu n)) 2)
    linarith
  calc ∑ n ∈ s, ENNReal.ofReal (‖w n‖ ^ 2)
      ≤ ∑ n ∈ s, (ENNReal.ofReal (RCLike.re ⟪ξ n, TF (ξ n)⟫_ℂ) + ENNReal.ofReal (δ ^ 2)) :=
        Finset.sum_le_sum hterm_le
    _ = (∑ n ∈ s, ENNReal.ofReal (RCLike.re ⟪ξ n, TF (ξ n)⟫_ℂ)) + ∑ _n ∈ s, ENNReal.ofReal (δ ^ 2) :=
        Finset.sum_add_distrib
    _ ≤ Q.normalStateApply ξ TF + ENNReal.ofReal (ε : ℝ) := by
        refine add_le_add ?_ ?_
        · unfold normalStateApply
          exact ENNReal.sum_le_tsum s
        · rw [Finset.sum_const, nsmul_eq_mul, hδ_sq, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          have hpos : (0 : ℝ) < (s.card : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
          rw [mul_div_assoc', div_le_iff₀ hpos]
          nlinarith [hεR]
    _ ≤ η₂.toFun TF + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_coe_nnreal]
        exact add_le_add (hξ_le TF hTF_mem hTF_pos) le_rfl
    _ ≤ η₁.toFun (star x * x) + (ε : ℝ≥0∞) := add_le_add hη₂_TF le_rfl

/-- Strong approximation of `1` by contractions in `π(A)` upgrades the comparison to all `x ∈ M`. -/
private lemma eta_le_of_star_mul_self (Q : AlgebraicQuantumGroup A)
    (η₁ η₂ : Q.RightInvariantNSFWeight)
    {x : L2 Q →L[ℂ] L2 Q} (hx : x ∈ Q.vNAlgebra) :
    η₂.toFun (star x * x) ≤ η₁.toFun (star x * x) := by
  have hxx_mem : star x * x ∈ Q.vNAlgebra := mul_mem (star_mem hx) hx
  have hxx_pos : 0 ≤ star x * x := star_mul_self_nonneg_clm Q x
  rw [η₂.normal _ hxx_mem hxx_pos]
  refine iSup_le fun ξ => iSup_le fun _ => iSup_le fun hξ_le => ?_
  unfold normalStateApply
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hterm_eq : ∀ n : ℕ, RCLike.re ⟪ξ n, (star x * x) (ξ n)⟫_ℂ = ‖x (ξ n)‖ ^ 2 := fun n => by
    change RCLike.re ⟪ξ n, x.adjoint (x (ξ n))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
  simp_rw [hterm_eq]
  by_cases htop : η₁.toFun (star x * x) = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  let e : Fin s.card ≃ s := s.equivFin.symm
  let v : Fin s.card → L2 Q := fun i => x (ξ (e i))
  let M : ℝ := 2 * (∑ i : Fin s.card, ‖v i‖) + 1
  have hM : 0 < M := by
    have : 0 ≤ ∑ i : Fin s.card, ‖v i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  let δ : ℝ := (ε : ℝ) / M
  have hδ : 0 < δ := div_pos hεR hM
  obtain ⟨a, ha_norm, ha_approx⟩ := sot_approx_one_contraction Q v δ hδ
  have h_each : ∀ i : Fin s.card,
      ‖v i‖ ^ 2 ≤ ‖Q.gnsRep a (v i)‖ ^ 2 + 2 * ‖v i‖ * δ := by
    intro i
    have hnorm_le : ‖Q.gnsRep a (v i)‖ ≤ ‖v i‖ := by
      calc ‖Q.gnsRep a (v i)‖ ≤ ‖Q.gnsRep a‖ * ‖v i‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖v i‖ := mul_le_mul_of_nonneg_right ha_norm (norm_nonneg _)
        _ = ‖v i‖ := one_mul _
    have hdiff_le : ‖v i‖ - ‖Q.gnsRep a (v i)‖ ≤ δ := by
      have htri := norm_sub_norm_le (v i) (Q.gnsRep a (v i))
      rw [norm_sub_rev] at htri
      exact htri.trans (le_of_lt (ha_approx i))
    nlinarith [norm_nonneg (v i), norm_nonneg (Q.gnsRep a (v i))]
  have hsum_R : ∑ n ∈ s, ‖x (ξ n)‖ ^ 2 ≤
      (∑ n ∈ s, ‖(Q.gnsRep a * x) (ξ n)‖ ^ 2) + (ε : ℝ) := by
    have h1 : ∑ n ∈ s, ‖x (ξ n)‖ ^ 2 = ∑ i : Fin s.card, ‖v i‖ ^ 2 := by
      rw [← Finset.sum_attach s (fun n => ‖x (ξ n)‖ ^ 2)]
      exact (Equiv.sum_comp e (fun n : s => ‖x (ξ n)‖ ^ 2)).symm
    have h2 : ∑ n ∈ s, ‖(Q.gnsRep a * x) (ξ n)‖ ^ 2 = ∑ i : Fin s.card, ‖Q.gnsRep a (v i)‖ ^ 2 := by
      rw [← Finset.sum_attach s (fun n => ‖(Q.gnsRep a * x) (ξ n)‖ ^ 2)]
      exact (Equiv.sum_comp e (fun n : s => ‖(Q.gnsRep a * x) (ξ n)‖ ^ 2)).symm
    rw [h1, h2]
    calc ∑ i : Fin s.card, ‖v i‖ ^ 2
        ≤ ∑ i : Fin s.card, (‖Q.gnsRep a (v i)‖ ^ 2 + 2 * ‖v i‖ * δ) :=
          Finset.sum_le_sum fun i _ => h_each i
      _ = (∑ i : Fin s.card, ‖Q.gnsRep a (v i)‖ ^ 2) + (2 * ∑ i : Fin s.card, ‖v i‖) * δ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (∑ i : Fin s.card, ‖Q.gnsRep a (v i)‖ ^ 2) + M * δ := by
          gcongr
          dsimp [M]; linarith
      _ = (∑ i : Fin s.card, ‖Q.gnsRep a (v i)‖ ^ 2) + (ε : ℝ) := by
          dsimp [δ]; rw [mul_div_cancel₀ _ (ne_of_gt hM)]
  have hax_mem : star (Q.gnsRep a * x) * (Q.gnsRep a * x) ∈ Q.vNAlgebra :=
    mul_mem (star_mem (mul_mem (gnsRep_mem_vNAlgebra Q a) hx)) (mul_mem (gnsRep_mem_vNAlgebra Q a) hx)
  have hax_pos : 0 ≤ star (Q.gnsRep a * x) * (Q.gnsRep a * x) :=
    star_mul_self_nonneg_clm Q (Q.gnsRep a * x)
  calc ∑ n ∈ s, ENNReal.ofReal (‖x (ξ n)‖ ^ 2)
      = ENNReal.ofReal (∑ n ∈ s, ‖x (ξ n)‖ ^ 2) :=
        (ENNReal.ofReal_sum_of_nonneg fun n _ => sq_nonneg _).symm
    _ ≤ ENNReal.ofReal ((∑ n ∈ s, ‖(Q.gnsRep a * x) (ξ n)‖ ^ 2) + (ε : ℝ)) :=
        ENNReal.ofReal_le_ofReal hsum_R
    _ = (∑ n ∈ s, ENNReal.ofReal (‖(Q.gnsRep a * x) (ξ n)‖ ^ 2)) + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hεR),
          ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ENNReal.ofReal_coe_nnreal]
    _ ≤ Q.normalStateApply ξ (star (Q.gnsRep a * x) * (Q.gnsRep a * x)) + (ε : ℝ≥0∞) := by
        refine add_le_add ?_ le_rfl
        unfold normalStateApply
        have heq_t : ∀ n : ℕ,
            RCLike.re ⟪ξ n, (star (Q.gnsRep a * x) * (Q.gnsRep a * x)) (ξ n)⟫_ℂ =
              ‖(Q.gnsRep a * x) (ξ n)‖ ^ 2 := fun n => by
          change RCLike.re ⟪ξ n, (Q.gnsRep a * x).adjoint ((Q.gnsRep a * x) (ξ n))⟫_ℂ = _
          rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
        simp_rw [heq_t]
        exact ENNReal.sum_le_tsum s
    _ ≤ η₂.toFun (star (Q.gnsRep a * x) * (Q.gnsRep a * x)) + (ε : ℝ≥0∞) :=
        add_le_add (hξ_le _ hax_mem hax_pos) le_rfl
    _ ≤ η₁.toFun (star x * x) + (ε : ℝ≥0∞) :=
        add_le_add (eta_le_on_gnsRep_mul Q η₁ η₂ hx ha_norm) le_rfl

private lemma exists_star_mul_self_of_nonneg (Q : AlgebraicQuantumGroup A)
    {x : L2 Q →L[ℂ] L2 Q} (hx : x ∈ Q.vNAlgebra) (hx0 : 0 ≤ x) :
    ∃ s : L2 Q →L[ℂ] L2 Q, s ∈ Q.vNAlgebra ∧ star s * s = x := by
  let s : L2 Q →L[ℂ] L2 Q := cfc Real.sqrt x
  have : IsClosed (Q.vNAlgebra.toStarSubalgebra : Set (L2 Q →L[ℂ] L2 Q)) := by
    change IsClosed (StarSubalgebra.centralizer ℂ
      (StarSubalgebra.centralizer ℂ (Set.range Q.gnsRep) : Set (L2 Q →L[ℂ] L2 Q)) :
        Set (L2 Q →L[ℂ] L2 Q))
    exact Set.isClosed_centralizer _
  have hs_mem : s ∈ Q.vNAlgebra :=
    cfc_mem (𝕜 := ℝ) (𝕜' := ℂ) (s := Q.vNAlgebra.toStarSubalgebra) Real.sqrt hx
  have hs_sa : IsSelfAdjoint s := cfc_predicate Real.sqrt x
  have hmul : s * s = x := by
    have hx_sa : IsSelfAdjoint x := ((ContinuousLinearMap.nonneg_iff_isPositive x).mp hx0).isSelfAdjoint
    calc s * s = cfc (fun t : ℝ => Real.sqrt t * Real.sqrt t) x :=
          (cfc_mul Real.sqrt Real.sqrt x Real.continuous_sqrt.continuousOn
            Real.continuous_sqrt.continuousOn).symm
      _ = cfc (id : ℝ → ℝ) x := by
          refine cfc_congr fun t ht => ?_
          exact Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hx0 ht)
      _ = x := cfc_id ℝ x
  refine ⟨s, hs_mem, ?_⟩
  rw [hs_sa.star_eq, hmul]

private lemma main_proof (Q : AlgebraicQuantumGroup A)
    (η₁ η₂ : Q.RightInvariantNSFWeight) (x : L2 Q →L[ℂ] L2 Q)
    (hx : x ∈ Q.vNAlgebra) (hx0 : 0 ≤ x) :
    η₁.toFun x = η₂.toFun x := by
  obtain ⟨s, hs_mem, rfl⟩ := exists_star_mul_self_of_nonneg Q hx hx0
  exact le_antisymm (eta_le_of_star_mul_self Q η₂ η₁ hs_mem)
    (eta_le_of_star_mul_self Q η₁ η₂ hs_mem)

end WeightUniqueness

end OMA.P_mo_448650

theorem OMA.solution : type_of% @OMA.S_mo_448650.main := by
  intro A _ _ _ _ _ _ Q η₁ η₂ x hx hx0
  exact OMA.P_mo_448650.main_proof Q η₁ η₂ x hx hx0
