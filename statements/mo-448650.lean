import Mathlib

/-!
# Invariant weights associated to algebraic quantum groups

Source: https://mathoverflow.net/questions/448650
Credit: @chenyangsu
-/

namespace OMA.S_mo_448650

open scoped TensorProduct InnerProductSpace ComplexOrder NNReal ENNReal

universe u

/-- A product on `A` is non-degenerate if both left and right annihilators of `A` are trivial. -/
def IsNonDegenerate (A : Type u) [Mul A] [Zero A] : Prop :=
  (∀ a : A, (∀ b : A, a * b = 0) → a = 0) ∧
  (∀ a : A, (∀ b : A, b * a = 0) → a = 0)

/-- The algebraic multiplier algebra (double centralizers) of a possibly non-unital complex algebra. -/
structure AlgMultiplier (A : Type u) [NonUnitalRing A] [Module ℂ A] where
  fst : A →ₗ[ℂ] A
  snd : A →ₗ[ℂ] A
  central : ∀ x y : A, snd x * y = x * fst y

namespace AlgMultiplier

variable {A : Type u} [NonUnitalRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- Multiplication in the algebraic multiplier algebra. -/
def mul (m₁ m₂ : AlgMultiplier A) : AlgMultiplier A where
  fst := m₁.fst.comp m₂.fst
  snd := m₂.snd.comp m₁.snd
  central x y := by
    simp only [LinearMap.comp_apply]
    rw [m₂.central, m₁.central]

/-- Canonical embedding of `A` into `AlgMultiplier A` via left and right multiplication. -/
def ofAlg (a : A) : AlgMultiplier A where
  fst := LinearMap.mulLeft ℂ a
  snd := LinearMap.mulRight ℂ a
  central x y := mul_assoc x a y

/-- Addition in the algebraic multiplier algebra. -/
def add (m₁ m₂ : AlgMultiplier A) : AlgMultiplier A where
  fst := m₁.fst + m₂.fst
  snd := m₁.snd + m₂.snd
  central x y := by
    simp only [LinearMap.add_apply, add_mul, mul_add, m₁.central, m₂.central]

/-- Scalar multiplication in the algebraic multiplier algebra. -/
def smul (c : ℂ) (m : AlgMultiplier A) : AlgMultiplier A where
  fst := c • m.fst
  snd := c • m.snd
  central x y := by
    simp only [LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, m.central]

/-- Involution on the algebraic multiplier algebra of a *-algebra. -/
def star [StarRing A] [StarModule ℂ A] (m : AlgMultiplier A) : AlgMultiplier A where
  fst :=
    { toFun := fun a => Star.star (m.snd (Star.star a))
      map_add' := fun x y => by simp [star_add]
      map_smul' := fun c x => by simp [star_smul] }
  snd :=
    { toFun := fun a => Star.star (m.fst (Star.star a))
      map_add' := fun x y => by simp [star_add]
      map_smul' := fun c x => by simp [star_smul] }
  central x y := by
    change Star.star (m.fst (Star.star x)) * y = x * Star.star (m.snd (Star.star y))
    have h := congr_arg Star.star (m.central (Star.star y) (Star.star x))
    simpa [star_mul, star_star] using h.symm

/-- The multiplier `1 ⊗ b` in `M(A ⊗ A)`. -/
noncomputable def oneTensorMul (b : A) : AlgMultiplier (A ⊗[ℂ] A) where
  fst := LinearMap.lTensor A (LinearMap.mulLeft ℂ b)
  snd := LinearMap.lTensor A (LinearMap.mulRight ℂ b)
  central x y := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul y₁ y₂ =>
        simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [map_add, mul_add, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add, add_mul, hx₁, hx₂]

/-- The multiplier `a ⊗ 1` in `M(A ⊗ A)`. -/
noncomputable def tensorOneMul (a : A) : AlgMultiplier (A ⊗[ℂ] A) where
  fst := LinearMap.rTensor A (LinearMap.mulLeft ℂ a)
  snd := LinearMap.rTensor A (LinearMap.mulRight ℂ a)
  central x y := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul y₁ y₂ =>
        simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [map_add, mul_add, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add, add_mul, hx₁, hx₂]

end AlgMultiplier

/-- An algebraic quantum group in the sense of Van Daele: a regular multiplier Hopf *-algebra
over `ℂ` equipped with a non-zero positive left integral and a non-zero positive right integral. -/
structure AlgebraicQuantumGroup (A : Type u)
    [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [StarRing A] [StarModule ℂ A] where
  nonDegenerate : IsNonDegenerate A
  comul : A → AlgMultiplier (A ⊗[ℂ] A)
  comul_add : ∀ a b : A, comul (a + b) = AlgMultiplier.add (comul a) (comul b)
  comul_smul : ∀ (c : ℂ) (a : A), comul (c • a) = AlgMultiplier.smul c (comul a)
  comul_mul : ∀ a b : A, comul (a * b) = AlgMultiplier.mul (comul a) (comul b)
  comul_star : ∀ a : A, comul (star a) = AlgMultiplier.star (comul a)
  T1 : (A ⊗[ℂ] A) ≃ₗ[ℂ] (A ⊗[ℂ] A)
  T2 : (A ⊗[ℂ] A) ≃ₗ[ℂ] (A ⊗[ℂ] A)
  T1_spec : ∀ a b : A,
    AlgMultiplier.ofAlg (T1 (a ⊗ₜ[ℂ] b)) =
      AlgMultiplier.mul (comul a) (AlgMultiplier.oneTensorMul b)
  T2_spec : ∀ a b : A,
    AlgMultiplier.ofAlg (T2 (a ⊗ₜ[ℂ] b)) =
      AlgMultiplier.mul (AlgMultiplier.tensorOneMul a) (comul b)
  coassoc : ∀ a b c : A,
    (T2.toLinearMap.rTensor A)
      ((TensorProduct.assoc ℂ A A A).symm
        ((T1.toLinearMap.lTensor A) (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)))) =
      (TensorProduct.assoc ℂ A A A).symm
        ((T1.toLinearMap.lTensor A)
          ((TensorProduct.assoc ℂ A A A)
            ((T2.toLinearMap.rTensor A) ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c))))
  leftIntegral : A →ₗ[ℂ] ℂ
  rightIntegral : A →ₗ[ℂ] ℂ
  leftIntegral_ne_zero : leftIntegral ≠ 0
  rightIntegral_ne_zero : rightIntegral ≠ 0
  leftIntegral_pos : ∀ a : A, 0 ≤ leftIntegral (star a * a)
  rightIntegral_pos : ∀ a : A, 0 ≤ rightIntegral (star a * a)
  leftInvariant : ∀ a b : A,
    (TensorProduct.rid ℂ A) ((LinearMap.lTensor A leftIntegral) (T2 (a ⊗ₜ[ℂ] b))) =
      leftIntegral b • a
  rightInvariant : ∀ a b : A,
    (TensorProduct.lid ℂ A) ((LinearMap.rTensor A rightIntegral) (T1 (a ⊗ₜ[ℂ] b))) =
      rightIntegral a • b

namespace AlgebraicQuantumGroup

variable {A : Type u} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [StarModule ℂ A]

/-- Type synonym of `A` carrying the pre-inner product induced by the positive right integral `ψ`. -/
def PreL2 (_Q : AlgebraicQuantumGroup A) : Type u := A

instance instAddCommGroupPreL2 (Q : AlgebraicQuantumGroup A) : AddCommGroup (PreL2 Q) :=
  inferInstanceAs (AddCommGroup A)

instance instModulePreL2 (Q : AlgebraicQuantumGroup A) : Module ℂ (PreL2 Q) :=
  inferInstanceAs (Module ℂ A)

/-- Identification `A ≃ₗ[ℂ] PreL2 Q`. -/
def toPreL2 (Q : AlgebraicQuantumGroup A) : A ≃ₗ[ℂ] PreL2 Q := LinearEquiv.refl ℂ A

/-- Identification `PreL2 Q ≃ₗ[ℂ] A`. -/
def ofPreL2 (Q : AlgebraicQuantumGroup A) : PreL2 Q ≃ₗ[ℂ] A := LinearEquiv.refl ℂ A

/-- The pre-inner product space core on `PreL2 Q` given by `⟪a, b⟫ = ψ(a* b)`. -/
noncomputable abbrev preL2Core (Q : AlgebraicQuantumGroup A) :
    PreInnerProductSpace.Core ℂ (PreL2 Q) where
  inner a b := Q.rightIntegral (star (Q.ofPreL2 a) * Q.ofPreL2 b)
  conj_inner_symm a b := by
    set x : A := Q.ofPreL2 a
    set y : A := Q.ofPreL2 b
    have hreal : ∀ z : A,
        (starRingEnd ℂ) (Q.rightIntegral (star z * z)) = Q.rightIntegral (star z * z) := by
      intro z
      exact Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp (Q.rightIntegral_pos z)).2.symm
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
    have hadd :
        (starRingEnd ℂ) (Q.rightIntegral (star x * y)) +
            (starRingEnd ℂ) (Q.rightIntegral (star y * x)) =
          Q.rightIntegral (star x * y) + Q.rightIntegral (star y * x) := by
      linear_combination h1 - hx - hy
    have hsubI :
        -Complex.I * (starRingEnd ℂ) (Q.rightIntegral (star x * y)) +
            Complex.I * (starRingEnd ℂ) (Q.rightIntegral (star y * x)) =
          Complex.I * Q.rightIntegral (star x * y) -
            Complex.I * Q.rightIntegral (star y * x) := by
      linear_combination h2 - hx - hy
    have hsub :
        (starRingEnd ℂ) (Q.rightIntegral (star x * y)) -
            (starRingEnd ℂ) (Q.rightIntegral (star y * x)) =
          -Q.rightIntegral (star x * y) + Q.rightIntegral (star y * x) := by
      have hmul := congr_arg (fun w => Complex.I * w) hsubI
      linear_combination hmul -
        Complex.I_mul_I * (-(starRingEnd ℂ) (Q.rightIntegral (star x * y)) +
          (starRingEnd ℂ) (Q.rightIntegral (star y * x)) -
          Q.rightIntegral (star x * y) + Q.rightIntegral (star y * x))
    have hfin : 2 * (starRingEnd ℂ) (Q.rightIntegral (star y * x)) =
        2 * Q.rightIntegral (star x * y) := by
      linear_combination hadd - hsub
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) hfin
  re_inner_nonneg a := (Complex.nonneg_iff.mp (Q.rightIntegral_pos (Q.ofPreL2 a))).1
  add_left a b c := by
    change Q.rightIntegral (star (Q.ofPreL2 a + Q.ofPreL2 b) * Q.ofPreL2 c) =
      Q.rightIntegral (star (Q.ofPreL2 a) * Q.ofPreL2 c) +
      Q.rightIntegral (star (Q.ofPreL2 b) * Q.ofPreL2 c)
    rw [star_add, add_mul, map_add]
  smul_left a b r := by
    change Q.rightIntegral (star (r • Q.ofPreL2 a) * Q.ofPreL2 b) =
      (starRingEnd ℂ r) * Q.rightIntegral (star (Q.ofPreL2 a) * Q.ofPreL2 b)
    rw [star_smul, smul_mul_assoc, map_smul, smul_eq_mul, RCLike.star_def]

noncomputable instance instSeminormedAddCommGroupPreL2 (Q : AlgebraicQuantumGroup A) :
    SeminormedAddCommGroup (PreL2 Q) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := Q.preL2Core)

noncomputable instance instInnerProductSpacePreL2 (Q : AlgebraicQuantumGroup A) :
    InnerProductSpace ℂ (PreL2 Q) :=
  InnerProductSpace.ofCore Q.preL2Core

/-- The GNS Hilbert space `L^2(A, ψ)` associated to the positive right integral `ψ`. -/
abbrev L2 (Q : AlgebraicQuantumGroup A) : Type u :=
  UniformSpace.Completion (PreL2 Q)

/-- The canonical GNS embedding `Λ : A →ₗ[ℂ] L^2(A, ψ)`. -/
noncomputable def Lambda (Q : AlgebraicQuantumGroup A) : A →ₗ[ℂ] L2 Q :=
  (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := PreL2 Q)).toLinearMap.comp
    Q.toPreL2.toLinearMap

/-- The Hilbert space tensor product `L^2(A, ψ) ⊗̄ L^2(A, ψ)`. -/
abbrev L2Tensor (Q : AlgebraicQuantumGroup A) : Type u :=
  UniformSpace.Completion (L2 Q ⊗[ℂ] L2 Q)

/-- The canonical map `Λ ⊗ Λ : A ⊗ A →ₗ[ℂ] L^2(A, ψ) ⊗̄ L^2(A, ψ)`. -/
noncomputable def Lambda₂ (Q : AlgebraicQuantumGroup A) : (A ⊗[ℂ] A) →ₗ[ℂ] L2Tensor Q :=
  (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := L2 Q ⊗[ℂ] L2 Q)).toLinearMap.comp
    (TensorProduct.map Q.Lambda Q.Lambda)

/-- The product linear functional `ψ ⊗ ψ : A ⊗ A →ₗ[ℂ] ℂ`. -/
noncomputable def rightIntegral₂ (Q : AlgebraicQuantumGroup A) : (A ⊗[ℂ] A) →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    (LinearMap.mk₂ ℂ (fun x y => Q.rightIntegral x * Q.rightIntegral y)
      (fun x₁ x₂ y => by rw [map_add, add_mul])
      (fun c x y => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc])
      (fun x y₁ y₂ => by rw [map_add, mul_add])
      (fun c x y => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]))

/-- The multiplicative unitary `V` on `L^2(A, ψ) ⊗̄ L^2(A, ψ)` given on `A ⊗ A` by `T₁`. -/
noncomputable def multUnitary (Q : AlgebraicQuantumGroup A) :
    L2Tensor Q ≃ₗᵢ[ℂ] L2Tensor Q := by
  have h_dense_Lambda : DenseRange Q.Lambda := by
    have h1 : DenseRange ((↑) : PreL2 Q → L2 Q) := UniformSpace.Completion.denseRange_coe
    intro z
    simpa [Lambda, Set.range_comp] using h1 z
  have h_dense : DenseRange Q.Lambda₂ := by
    have h_alg : DenseRange (TensorProduct.map Q.Lambda Q.Lambda) := by
      intro w
      rw [Metric.mem_closure_range_iff]
      induction w using TensorProduct.induction_on with
      | zero =>
        intro ε hε
        exact ⟨0, by simpa using hε⟩
      | tmul x y =>
        intro ε hε
        obtain ⟨a, ha⟩ := Metric.mem_closure_range_iff.mp (h_dense_Lambda x)
          (ε / (2 * (‖y‖ + 1))) (by positivity)
        obtain ⟨b, hb⟩ := Metric.mem_closure_range_iff.mp (h_dense_Lambda y)
          (ε / (2 * (‖Q.Lambda a‖ + 1))) (by positivity)
        refine ⟨a ⊗ₜ[ℂ] b, ?_⟩
        rw [TensorProduct.map_tmul, dist_eq_norm]
        have hsplit : x ⊗ₜ[ℂ] y - Q.Lambda a ⊗ₜ[ℂ] Q.Lambda b =
            (x - Q.Lambda a) ⊗ₜ[ℂ] y + Q.Lambda a ⊗ₜ[ℂ] (y - Q.Lambda b) := by
          rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
          abel
        rw [hsplit]
        have hda : ‖x - Q.Lambda a‖ < ε / (2 * (‖y‖ + 1)) := by
          simpa [dist_eq_norm] using ha
        have hdb : ‖y - Q.Lambda b‖ < ε / (2 * (‖Q.Lambda a‖ + 1)) := by
          simpa [dist_eq_norm] using hb
        have h1 : ‖x - Q.Lambda a‖ * ‖y‖ < ε / 2 := by
          calc ‖x - Q.Lambda a‖ * ‖y‖
              ≤ ‖x - Q.Lambda a‖ * (‖y‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
            _ < (ε / (2 * (‖y‖ + 1))) * (‖y‖ + 1) :=
                mul_lt_mul_of_pos_right hda (by positivity)
            _ = ε / 2 := by
                have : ‖y‖ + 1 ≠ 0 := by positivity
                field_simp
        have h2 : ‖Q.Lambda a‖ * ‖y - Q.Lambda b‖ < ε / 2 := by
          calc ‖Q.Lambda a‖ * ‖y - Q.Lambda b‖
              ≤ (‖Q.Lambda a‖ + 1) * ‖y - Q.Lambda b‖ :=
                mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            _ < (‖Q.Lambda a‖ + 1) * (ε / (2 * (‖Q.Lambda a‖ + 1))) :=
                mul_lt_mul_of_pos_left hdb (by positivity)
            _ = ε / 2 := by
                have : ‖Q.Lambda a‖ + 1 ≠ 0 := by positivity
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
    have hcomp : DenseRange ((↑) : (L2 Q ⊗[ℂ] L2 Q) → L2Tensor Q) :=
      UniformSpace.Completion.denseRange_coe
    exact hcomp.comp h_alg (UniformSpace.Completion.continuous_coe _)
  have h_nondeg2 : IsNonDegenerate (A ⊗[ℂ] A) := by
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
  have h_ext : ∀ {m₁ m₂ : AlgMultiplier (A ⊗[ℂ] A)},
      m₁.fst = m₂.fst → m₁.snd = m₂.snd → m₁ = m₂ := by
    intro m₁ m₂ h1 h2
    cases m₁; cases m₂; simp_all
  have h_inner_eq : ∀ w₁ w₂ : A ⊗[ℂ] A,
      ⟪Q.Lambda₂ w₁, Q.Lambda₂ w₂⟫_ℂ = Q.rightIntegral₂ (star w₁ * w₂) := by
    intro w₁ w₂
    induction w₁ using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ y₁ =>
      induction w₂ using TensorProduct.induction_on with
      | zero => simp
      | tmul x₂ y₂ =>
        change ⟪((Q.Lambda x₁ ⊗ₜ[ℂ] Q.Lambda y₁ : L2 Q ⊗[ℂ] L2 Q) : L2Tensor Q),
          ((Q.Lambda x₂ ⊗ₜ[ℂ] Q.Lambda y₂ : L2 Q ⊗[ℂ] L2 Q) : L2Tensor Q)⟫_ℂ =
          Q.rightIntegral₂ (star (x₁ ⊗ₜ[ℂ] y₁) * (x₂ ⊗ₜ[ℂ] y₂))
        rw [UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]
        change ⟪((Q.toPreL2 x₁ : PreL2 Q) : L2 Q), ((Q.toPreL2 x₂ : PreL2 Q) : L2 Q)⟫_ℂ *
          ⟪((Q.toPreL2 y₁ : PreL2 Q) : L2 Q), ((Q.toPreL2 y₂ : PreL2 Q) : L2 Q)⟫_ℂ = _
        rw [UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe]
        simp [rightIntegral₂, TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul]
        rfl
      | add w₂₁ w₂₂ h₁ h₂ =>
        simp only [map_add, inner_add_right, mul_add, h₁, h₂]
    | add w₁₁ w₁₂ h₁ h₂ =>
      simp only [map_add, inner_add_left, star_add, add_mul, h₁, h₂]
  have h_ofAlg_inj : ∀ x y : A ⊗[ℂ] A,
      AlgMultiplier.ofAlg x = AlgMultiplier.ofAlg y → x = y := by
    intro x y h
    apply sub_eq_zero.mp
    apply h_nondeg2.1
    intro z
    have hz := congr_arg (fun m : AlgMultiplier (A ⊗[ℂ] A) => m.fst z) h
    change x * z = y * z at hz
    rw [sub_mul, hz, sub_self]
  have h_mul_ofAlg : ∀ (m : AlgMultiplier (A ⊗[ℂ] A)) (z : A ⊗[ℂ] A),
      AlgMultiplier.mul m (AlgMultiplier.ofAlg z) = AlgMultiplier.ofAlg (m.fst z) := by
    intro m z
    apply h_ext
    · apply LinearMap.ext; intro w
      change m.fst (z * w) = m.fst z * w
      apply sub_eq_zero.mp
      apply h_nondeg2.2
      intro u
      rw [mul_sub, ← m.central u (z * w), ← mul_assoc, m.central u z, mul_assoc, sub_self]
    · apply LinearMap.ext; intro w
      change m.snd w * z = w * m.fst z
      exact m.central w z
  have h_ofAlg_mul : ∀ x y : A ⊗[ℂ] A,
      AlgMultiplier.ofAlg (x * y) =
        AlgMultiplier.mul (AlgMultiplier.ofAlg x) (AlgMultiplier.ofAlg y) := by
    intro x y
    exact (h_mul_ofAlg (AlgMultiplier.ofAlg x) y).symm
  have h_ofAlg_star : ∀ x : A ⊗[ℂ] A,
      AlgMultiplier.ofAlg (star x) = AlgMultiplier.star (AlgMultiplier.ofAlg x) := by
    intro x
    apply h_ext
    · apply LinearMap.ext; intro w
      change star x * w = star (star w * x)
      rw [star_mul, star_star]
    · apply LinearMap.ext; intro w
      change w * star x = star (x * star w)
      rw [star_mul, star_star]
  have h_star_mul : ∀ m₁ m₂ : AlgMultiplier (A ⊗[ℂ] A),
      AlgMultiplier.star (AlgMultiplier.mul m₁ m₂) =
        AlgMultiplier.mul (AlgMultiplier.star m₂) (AlgMultiplier.star m₁) := by
    intro m₁ m₂
    apply h_ext
    · apply LinearMap.ext; intro w
      change star (m₂.snd (m₁.snd (star w))) = star (m₂.snd (star (star (m₁.snd (star w)))))
      rw [star_star]
    · apply LinearMap.ext; intro w
      change star (m₁.fst (m₂.fst (star w))) = star (m₁.fst (star (star (m₂.fst (star w)))))
      rw [star_star]
  have h_star_oneTensor : ∀ b : A,
      AlgMultiplier.star (AlgMultiplier.oneTensorMul b) = AlgMultiplier.oneTensorMul (star b) := by
    intro b
    apply h_ext
    · apply TensorProduct.ext'
      intro x y
      change star (star x ⊗ₜ[ℂ] (star y * b)) = x ⊗ₜ[ℂ] (star b * y)
      rw [TensorProduct.star_tmul, star_star, star_mul, star_star]
    · apply TensorProduct.ext'
      intro x y
      change star (star x ⊗ₜ[ℂ] (b * star y)) = x ⊗ₜ[ℂ] (y * star b)
      rw [TensorProduct.star_tmul, star_star, star_mul, star_star]
  have h_inner : ∀ u v : A ⊗[ℂ] A,
      ⟪Q.Lambda₂ (Q.T1 u), Q.Lambda₂ (Q.T1 v)⟫_ℂ = ⟪Q.Lambda₂ u, Q.Lambda₂ v⟫_ℂ := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul c d =>
        rw [h_inner_eq, h_inner_eq]
        have hprod : star (Q.T1 (a ⊗ₜ[ℂ] b)) * Q.T1 (c ⊗ₜ[ℂ] d) =
            (AlgMultiplier.oneTensorMul (star b)).fst (Q.T1 ((star a * c) ⊗ₜ[ℂ] d)) := by
          apply h_ofAlg_inj
          rw [h_ofAlg_mul, h_ofAlg_star, Q.T1_spec, Q.T1_spec, h_star_mul, h_star_oneTensor,
            ← Q.comul_star, ← h_mul_ofAlg, Q.T1_spec, Q.comul_mul]
          rfl
        rw [hprod]
        have hslice : ∀ w : A ⊗[ℂ] A,
            Q.rightIntegral₂ ((AlgMultiplier.oneTensorMul (star b)).fst w) =
              Q.rightIntegral (star b * (TensorProduct.lid ℂ A)
                ((LinearMap.rTensor A Q.rightIntegral) w)) := by
          intro w
          induction w using TensorProduct.induction_on with
          | zero => simp
          | tmul x y =>
            simp only [AlgMultiplier.oneTensorMul, LinearMap.lTensor_tmul,
              LinearMap.mulLeft_apply, rightIntegral₂, TensorProduct.lift.tmul,
              LinearMap.mk₂_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
              mul_smul_comm, map_smul, smul_eq_mul]
          | add w₁ w₂ hw₁ hw₂ =>
            simp only [map_add, mul_add, hw₁, hw₂]
        rw [hslice, Q.rightInvariant, mul_smul_comm, map_smul, smul_eq_mul]
        simp [rightIntegral₂, TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      | add v₁ v₂ hv₁ hv₂ =>
        simp only [map_add, inner_add_right, hv₁, hv₂]
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [map_add, inner_add_left, hu₁, hu₂]
  exact Q.T1.extendOfIsometry Q.Lambda₂ Q.Lambda₂ h_dense h_dense fun x => by
    have h := congr_arg RCLike.re (h_inner x x)
    simp only [inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- The GNS *-representation `π : A →⋆ₙₐ[ℂ] B(L^2(A, ψ))` by bounded left multiplication operators. -/
noncomputable def gnsRep (Q : AlgebraicQuantumGroup A) :
    A →⋆ₙₐ[ℂ] (L2 Q →L[ℂ] L2 Q) := by
  have h_dense_Lambda : DenseRange Q.Lambda := by
    have h1 : DenseRange ((↑) : PreL2 Q → L2 Q) := UniformSpace.Completion.denseRange_coe
    intro z
    simpa [Lambda, Set.range_comp] using h1 z
  have h_nondeg2 : IsNonDegenerate (A ⊗[ℂ] A) := by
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
  have h_ext : ∀ {m₁ m₂ : AlgMultiplier (A ⊗[ℂ] A)},
      m₁.fst = m₂.fst → m₁.snd = m₂.snd → m₁ = m₂ := by
    intro m₁ m₂ h1 h2
    cases m₁; cases m₂; simp_all
  have h_inner_eq : ∀ w₁ w₂ : A ⊗[ℂ] A,
      ⟪Q.Lambda₂ w₁, Q.Lambda₂ w₂⟫_ℂ = Q.rightIntegral₂ (star w₁ * w₂) := by
    intro w₁ w₂
    induction w₁ using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ y₁ =>
      induction w₂ using TensorProduct.induction_on with
      | zero => simp
      | tmul x₂ y₂ =>
        change ⟪((Q.Lambda x₁ ⊗ₜ[ℂ] Q.Lambda y₁ : L2 Q ⊗[ℂ] L2 Q) : L2Tensor Q),
          ((Q.Lambda x₂ ⊗ₜ[ℂ] Q.Lambda y₂ : L2 Q ⊗[ℂ] L2 Q) : L2Tensor Q)⟫_ℂ =
          Q.rightIntegral₂ (star (x₁ ⊗ₜ[ℂ] y₁) * (x₂ ⊗ₜ[ℂ] y₂))
        rw [UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]
        change ⟪((Q.toPreL2 x₁ : PreL2 Q) : L2 Q), ((Q.toPreL2 x₂ : PreL2 Q) : L2 Q)⟫_ℂ *
          ⟪((Q.toPreL2 y₁ : PreL2 Q) : L2 Q), ((Q.toPreL2 y₂ : PreL2 Q) : L2 Q)⟫_ℂ = _
        rw [UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe]
        simp [rightIntegral₂, TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul]
        rfl
      | add w₂₁ w₂₂ h₁ h₂ => simp only [map_add, inner_add_right, mul_add, h₁, h₂]
    | add w₁₁ w₁₂ h₁ h₂ => simp only [map_add, inner_add_left, star_add, add_mul, h₁, h₂]
  have h_bdd : ∀ a : A, ∃ C : ℝ, ∀ c : A, ‖Q.Lambda (a * c)‖ ≤ C * ‖Q.Lambda c‖ := by
    intro a
    have hne : ∃ u : A, Q.rightIntegral u ≠ 0 := by
      by_contra h
      exact Q.rightIntegral_ne_zero (LinearMap.ext fun u => not_not.mp fun hu => h ⟨u, hu⟩)
    obtain ⟨u₀, hu₀⟩ := hne
    let u : A := (Q.rightIntegral u₀)⁻¹ • u₀
    have hu : Q.rightIntegral u = 1 := by simp [u, hu₀]
    obtain ⟨n, xs, ys, hxy⟩ := TensorProduct.exists_sum_tmul_eq (Q.T2.symm (u ⊗ₜ[ℂ] a))
    have hT2 : ∑ i : Fin n, Q.T2 (xs i ⊗ₜ[ℂ] ys i) = u ⊗ₜ[ℂ] a := by
      rw [← map_sum, ← hxy, LinearEquiv.apply_symm_apply]
    have h_ofAlg_inj : ∀ x y : A ⊗[ℂ] A,
        AlgMultiplier.ofAlg x = AlgMultiplier.ofAlg y → x = y := by
      intro x y h
      apply sub_eq_zero.mp
      apply h_nondeg2.1
      intro z
      have hz := congr_arg (fun m : AlgMultiplier (A ⊗[ℂ] A) => m.fst z) h
      change x * z = y * z at hz
      rw [sub_mul, hz, sub_self]
    have h_mul_ofAlg : ∀ (m : AlgMultiplier (A ⊗[ℂ] A)) (z : A ⊗[ℂ] A),
        AlgMultiplier.mul m (AlgMultiplier.ofAlg z) = AlgMultiplier.ofAlg (m.fst z) := by
      intro m z
      apply h_ext
      · apply LinearMap.ext; intro w
        change m.fst (z * w) = m.fst z * w
        apply sub_eq_zero.mp
        apply h_nondeg2.2
        intro v
        rw [mul_sub, ← m.central v (z * w), ← mul_assoc, m.central v z, mul_assoc, sub_self]
      · apply LinearMap.ext; intro w
        change m.snd w * z = w * m.fst z
        exact m.central w z
    have h_ofAlg_mul_right : ∀ (z : A ⊗[ℂ] A) (m : AlgMultiplier (A ⊗[ℂ] A)),
        AlgMultiplier.mul (AlgMultiplier.ofAlg z) m = AlgMultiplier.ofAlg (m.snd z) := by
      intro z m
      apply h_ext
      · apply LinearMap.ext; intro w
        change z * m.fst w = m.snd z * w
        exact (m.central z w).symm
      · apply LinearMap.ext; intro w
        change m.snd (w * z) = w * m.snd z
        apply sub_eq_zero.mp
        apply h_nondeg2.1
        intro v
        rw [sub_mul, m.central (w * z) v, mul_assoc, ← m.central z v, ← mul_assoc, sub_self]
    have hkey : ∀ (x y b c : A),
        (AlgMultiplier.oneTensorMul c).snd ((AlgMultiplier.oneTensorMul (star b)).fst (Q.T2 (x ⊗ₜ[ℂ] y))) =
          star (star x ⊗ₜ[ℂ] b) * Q.T1 (y ⊗ₜ[ℂ] c) := by
      intro x y b c
      apply h_ofAlg_inj
      rw [← h_ofAlg_mul_right, ← h_mul_ofAlg, Q.T2_spec]
      have hmul : AlgMultiplier.ofAlg (star (star x ⊗ₜ[ℂ] b) * Q.T1 (y ⊗ₜ[ℂ] c)) =
          AlgMultiplier.mul (AlgMultiplier.ofAlg (star (star x ⊗ₜ[ℂ] b)))
            (AlgMultiplier.ofAlg (Q.T1 (y ⊗ₜ[ℂ] c))) :=
        (h_mul_ofAlg (AlgMultiplier.ofAlg (star (star x ⊗ₜ[ℂ] b))) (Q.T1 (y ⊗ₜ[ℂ] c))).symm
      rw [hmul, Q.T1_spec]
      have hcomm : AlgMultiplier.mul (AlgMultiplier.oneTensorMul (star b)) (AlgMultiplier.tensorOneMul x) =
          AlgMultiplier.ofAlg (star (star x ⊗ₜ[ℂ] b)) := by
        apply h_ext
        · apply TensorProduct.ext'
          intro w₁ w₂
          simp [AlgMultiplier.mul, AlgMultiplier.oneTensorMul, AlgMultiplier.tensorOneMul,
            AlgMultiplier.ofAlg, TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul]
        · apply TensorProduct.ext'
          intro w₁ w₂
          simp [AlgMultiplier.mul, AlgMultiplier.oneTensorMul, AlgMultiplier.tensorOneMul,
            AlgMultiplier.ofAlg, TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      have hassoc : ∀ m₁ m₂ m₃ : AlgMultiplier (A ⊗[ℂ] A),
          AlgMultiplier.mul (AlgMultiplier.mul m₁ m₂) m₃ =
            AlgMultiplier.mul m₁ (AlgMultiplier.mul m₂ m₃) := fun _ _ _ => rfl
      rw [← hassoc, ← hassoc, hcomm, hassoc]
    refine ⟨∑ i : Fin n, ‖Q.Lambda (star (xs i))‖ * ‖Q.Lambda (ys i)‖, fun c => ?_⟩
    set b : A := a * c
    have hinner : ⟪Q.Lambda b, Q.Lambda b⟫_ℂ =
        ∑ i : Fin n, ⟪Q.Lambda₂ (star (xs i) ⊗ₜ[ℂ] b), Q.Lambda₂ (Q.T1 (ys i ⊗ₜ[ℂ] c))⟫_ℂ := by
      have hlhs : ⟪Q.Lambda b, Q.Lambda b⟫_ℂ =
          Q.rightIntegral₂ ((AlgMultiplier.oneTensorMul c).snd
            ((AlgMultiplier.oneTensorMul (star b)).fst (u ⊗ₜ[ℂ] a))) := by
        change ⟪((Q.toPreL2 b : PreL2 Q) : L2 Q), ((Q.toPreL2 b : PreL2 Q) : L2 Q)⟫_ℂ = _
        rw [UniformSpace.Completion.inner_coe]
        simp only [AlgMultiplier.oneTensorMul, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply,
          LinearMap.mulRight_apply, rightIntegral₂, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          hu, one_mul, mul_assoc, b]
        rfl
      rw [hlhs, ← hT2, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hkey, ← h_inner_eq]
    have hnorm_sq : ‖Q.Lambda b‖ ^ 2 ≤
        (∑ i : Fin n, ‖Q.Lambda (star (xs i))‖ * ‖Q.Lambda (ys i)‖) * ‖Q.Lambda c‖ * ‖Q.Lambda b‖ := by
      have h1 : ‖Q.Lambda b‖ ^ 2 = ‖⟪Q.Lambda b, Q.Lambda b⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K]
        simp
      rw [h1, hinner]
      calc ‖∑ i : Fin n, ⟪Q.Lambda₂ (star (xs i) ⊗ₜ[ℂ] b), Q.Lambda₂ (Q.T1 (ys i ⊗ₜ[ℂ] c))⟫_ℂ‖
          ≤ ∑ i : Fin n, ‖⟪Q.Lambda₂ (star (xs i) ⊗ₜ[ℂ] b), Q.Lambda₂ (Q.T1 (ys i ⊗ₜ[ℂ] c))⟫_ℂ‖ :=
            norm_sum_le _ _
        _ ≤ ∑ i : Fin n, ‖Q.Lambda₂ (star (xs i) ⊗ₜ[ℂ] b)‖ * ‖Q.Lambda₂ (Q.T1 (ys i ⊗ₜ[ℂ] c))‖ := by
            refine Finset.sum_le_sum fun i _ => norm_inner_le_norm _ _
        _ = ∑ i : Fin n, ‖Q.Lambda₂ (star (xs i) ⊗ₜ[ℂ] b)‖ * ‖Q.Lambda₂ (ys i ⊗ₜ[ℂ] c)‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hv : Q.Lambda₂ (Q.T1 (ys i ⊗ₜ[ℂ] c)) = Q.multUnitary (Q.Lambda₂ (ys i ⊗ₜ[ℂ] c)) := by
              unfold multUnitary
              exact (LinearEquiv.extendOfIsometry_eq Q.T1 Q.Lambda₂ Q.Lambda₂ _ _ _ _).symm
            rw [hv, LinearIsometryEquiv.norm_map]
        _ = ∑ i : Fin n, (‖Q.Lambda (star (xs i))‖ * ‖Q.Lambda (ys i)‖) * ‖Q.Lambda c‖ * ‖Q.Lambda b‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hnorm2 : ∀ p q : A, ‖Q.Lambda₂ (p ⊗ₜ[ℂ] q)‖ = ‖Q.Lambda p‖ * ‖Q.Lambda q‖ := by
              intro p q
              change ‖((Q.Lambda p ⊗ₜ[ℂ] Q.Lambda q : L2 Q ⊗[ℂ] L2 Q) : L2Tensor Q)‖ = _
              rw [UniformSpace.Completion.norm_coe, TensorProduct.norm_tmul]
            rw [hnorm2, hnorm2]
            ring
        _ = (∑ i : Fin n, ‖Q.Lambda (star (xs i))‖ * ‖Q.Lambda (ys i)‖) * ‖Q.Lambda c‖ * ‖Q.Lambda b‖ := by
            rw [Finset.sum_mul, Finset.sum_mul]
    by_cases hb0 : ‖Q.Lambda b‖ = 0
    · rw [hb0]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_nonneg _)
    · have hbpos : 0 < ‖Q.Lambda b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb0)
      nlinarith
  let repFun : A → (L2 Q →L[ℂ] L2 Q) := fun a =>
    (Q.Lambda ∘ₗ LinearMap.mulLeft ℂ a).extendOfNorm Q.Lambda
  have hrep_apply : ∀ a b : A, repFun a (Q.Lambda b) = Q.Lambda (a * b) := fun a b =>
    LinearMap.extendOfNorm_eq h_dense_Lambda (h_bdd a) b
  exact
    { toFun := repFun
      map_smul' := fun c a => by
        ext z
        refine h_dense_Lambda.induction ?_
          (isClosed_eq (repFun (c • a)).continuous (c • repFun a).continuous) z
        rintro _ ⟨b, rfl⟩
        simp only [smul_apply, hrep_apply, smul_mul_assoc, map_smul, MonoidHom.id_apply]
      map_zero' := by
        ext z
        refine h_dense_Lambda.induction ?_
          (isClosed_eq (repFun 0).continuous continuous_const) z
        rintro _ ⟨b, rfl⟩
        simp [hrep_apply]
      map_add' := fun a₁ a₂ => by
        ext z
        refine h_dense_Lambda.induction ?_
          (isClosed_eq (repFun (a₁ + a₂)).continuous (repFun a₁ + repFun a₂).continuous) z
        rintro _ ⟨b, rfl⟩
        simp only [add_apply, hrep_apply, add_mul, map_add]
      map_mul' := fun a₁ a₂ => by
        ext z
        refine h_dense_Lambda.induction ?_
          (isClosed_eq (repFun (a₁ * a₂)).continuous (repFun a₁ * repFun a₂).continuous) z
        rintro _ ⟨b, rfl⟩
        change repFun (a₁ * a₂) (Q.Lambda b) = repFun a₁ (repFun a₂ (Q.Lambda b))
        rw [hrep_apply, hrep_apply, hrep_apply, mul_assoc]
      map_star' := fun a => by
        refine (ContinuousLinearMap.eq_adjoint_iff (repFun (star a)) (repFun a)).mpr ?_
        intro x y
        refine h_dense_Lambda.induction ?_
          (isClosed_eq (continuous_inner.comp ((repFun (star a)).continuous.prodMk continuous_const))
            (continuous_inner.comp (continuous_id.prodMk continuous_const))) x
        rintro _ ⟨b, rfl⟩
        refine h_dense_Lambda.induction ?_
          (isClosed_eq (continuous_inner.comp (continuous_const.prodMk continuous_id))
            (continuous_inner.comp (continuous_const.prodMk (repFun a).continuous))) y
        rintro _ ⟨c, rfl⟩
        rw [hrep_apply, hrep_apply]
        change ⟪((Q.toPreL2 (star a * b) : PreL2 Q) : L2 Q), ((Q.toPreL2 c : PreL2 Q) : L2 Q)⟫_ℂ =
          ⟪((Q.toPreL2 b : PreL2 Q) : L2 Q), ((Q.toPreL2 (a * c) : PreL2 Q) : L2 Q)⟫_ℂ
        rw [UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe]
        change Q.rightIntegral (star (star a * b) * c) = Q.rightIntegral (star b * (a * c))
        rw [star_mul, star_star, mul_assoc] }

/-- The von Neumann algebra `M = A'' ⊆ B(L^2(A, ψ))` generated by `A` in its GNS representation. -/
noncomputable def vNAlgebra (Q : AlgebraicQuantumGroup A) : VonNeumannAlgebra (L2 Q) where
  toStarSubalgebra :=
    StarSubalgebra.centralizer ℂ
      (StarSubalgebra.centralizer ℂ (Set.range Q.gnsRep) : Set (L2 Q →L[ℂ] L2 Q))
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer
      ((StarSubalgebra.centralizer ℂ
        (StarSubalgebra.centralizer ℂ (Set.range Q.gnsRep) : Set (L2 Q →L[ℂ] L2 Q)) :
          Set (L2 Q →L[ℂ] L2 Q)))) = _
    simp

/-- The extended coproduct `Δ̃(x) = V (x ⊗ 1) V*` on `B(L^2(A, ψ))`. -/
noncomputable def comulVN (Q : AlgebraicQuantumGroup A) (x : L2 Q →L[ℂ] L2 Q) :
    L2Tensor Q →L[ℂ] L2Tensor Q :=
  Q.multUnitary.toLinearIsometry.toContinuousLinearMap ∘L
    (x.rTensor (L2 Q)).completion ∘L
    Q.multUnitary.symm.toLinearIsometry.toContinuousLinearMap

/-- The bounded insertion map `E_ξ : L^2(A, ψ) →L[ℂ] L^2(A, ψ) ⊗̄ L^2(A, ψ)` given by `ζ ↦ ζ ⊗ ξ`. -/
noncomputable def insertRight (Q : AlgebraicQuantumGroup A) (ξ : L2 Q) :
    L2 Q →L[ℂ] L2Tensor Q :=
  (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := L2 Q ⊗[ℂ] L2 Q)).comp
    ((TensorProduct.mkL ℂ (L2 Q) (L2 Q)).flip ξ)

/-- The slice operator `(id ⊗ ω_ξ)(Δ̃(x)) = E_ξ* Δ̃(x) E_ξ ∈ B(L^2(A, ψ))`. -/
noncomputable def rightSlice (Q : AlgebraicQuantumGroup A)
    (x : L2 Q →L[ℂ] L2 Q) (ξ : L2 Q) : L2 Q →L[ℂ] L2 Q :=
  (Q.insertRight ξ).adjoint ∘L Q.comulVN x ∘L Q.insertRight ξ

/-- Evaluation of a normal positive linear functional `ω_ξ(x) = ∑' n, ⟪ξ n, x (ξ n)⟫` on `x ≥ 0`. -/
noncomputable def normalStateApply (Q : AlgebraicQuantumGroup A)
    (ξ : ℕ → L2 Q) (x : L2 Q →L[ℂ] L2 Q) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (RCLike.re ⟪ξ n, x (ξ n)⟫_ℂ)

/-- A right-invariant normal, semifinite, faithful (nsf) weight on `M = A''` extending the
algebraic right integral `ψ` on `A ∩ M_+`. -/
structure RightInvariantNSFWeight (Q : AlgebraicQuantumGroup A) where
  toFun : (L2 Q →L[ℂ] L2 Q) → ℝ≥0∞
  map_zero : toFun 0 = 0
  map_add : ∀ x y, x ∈ Q.vNAlgebra → y ∈ Q.vNAlgebra → 0 ≤ x → 0 ≤ y →
    toFun (x + y) = toFun x + toFun y
  map_smul : ∀ (c : ℝ≥0) x, x ∈ Q.vNAlgebra → 0 ≤ x →
    toFun ((c : ℂ) • x) = (c : ℝ≥0∞) * toFun x
  normal : ∀ x, x ∈ Q.vNAlgebra → 0 ≤ x →
    toFun x = ⨆ (ξ : ℕ → L2 Q) (_ : Summable (fun n => ‖ξ n‖ ^ 2))
      (_ : ∀ y, y ∈ Q.vNAlgebra → 0 ≤ y → Q.normalStateApply ξ y ≤ toFun y),
      Q.normalStateApply ξ x
  semifinite : ∀ x, x ∈ Q.vNAlgebra →
    ContinuousLinearMapWOT.ofCLM x ∈
      closure (ContinuousLinearMapWOT.ofCLM ''
        {y | y ∈ Q.vNAlgebra ∧ toFun (star y * y) < ⊤})
  faithful : ∀ x, x ∈ Q.vNAlgebra → 0 ≤ x → toFun x = 0 → x = 0
  rightInvariant : ∀ x, x ∈ Q.vNAlgebra → 0 ≤ x → ∀ ξ : L2 Q,
    toFun (Q.rightSlice x ξ) = ENNReal.ofReal (‖ξ‖ ^ 2) * toFun x
  extendsIntegral : ∀ a : A, 0 ≤ Q.gnsRep a →
    toFun (Q.gnsRep a) ≠ ⊤ ∧ ((toFun (Q.gnsRep a)).toReal : ℂ) = Q.rightIntegral a

end AlgebraicQuantumGroup

/-- Every right-invariant normal, semifinite, faithful weight on `M = A'' ⊆ B(L^2(A, ψ))`
extending the algebraic right integral `ψ` on `A ∩ M_+` is uniquely determined on `M_+`. -/
theorem main :
    ∀ (A : Type u) [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A]
      [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A]
      (Q : AlgebraicQuantumGroup A)
      (η₁ η₂ : Q.RightInvariantNSFWeight)
      (x : Q.L2 →L[ℂ] Q.L2),
      x ∈ Q.vNAlgebra → 0 ≤ x → η₁.toFun x = η₂.toFun x := by
  sorry

end OMA.S_mo_448650
