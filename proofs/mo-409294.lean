import OMAStatements.S_mo_409294

/-!
# Proof of MO 409294: Tensor product of representations on a compact quantum group

Proves `OMA.S_mo_409294.main` in full infinite-dimensional Hilbert space C*-algebraic generality,
incorporating the algebraic rank-one column characterization and reconstruction blueprint of
@Cameron-Lyons generalized to arbitrary complex Hilbert spaces `H, K` and multiplier algebras
`M(B₀(H) ⊗_min A)`.
-/

namespace OMA.P_mo_409294

open scoped TensorProduct InnerProductSpace
open OMA.S_mo_409294 ContinuousLinearMap UniformSpace

universe u v w

/-! ## Section 1: Hilbert space tensor product API -/

section HilbTensorAPI

variable {H H' H'' K K' K'' L E F : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
variable [NormedAddCommGroup H''] [InnerProductSpace ℂ H'']
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
variable [NormedAddCommGroup K''] [InnerProductSpace ℂ K'']
variable [NormedAddCommGroup L] [InnerProductSpace ℂ L]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma clm_one_apply (x : E) : (1 : E →L[ℂ] E) x = x := rfl

private lemma clm_mul_eq_comp (f g : E →L[ℂ] E) : f * g = f ∘L g := rfl

private lemma clm_commute_iff (f g : E →L[ℂ] E) : Commute f g ↔ f ∘L g = g ∘L f := Iff.rfl

private lemma clm_one_comp (f : E →L[ℂ] F) : (1 : F →L[ℂ] F) ∘L f = f := by
  ext x; rfl

private lemma clm_comp_one (f : E →L[ℂ] F) : f ∘L (1 : E →L[ℂ] E) = f := by
  ext x; rfl

/-- Right tensor insertion `h ↦ h ⊗̂ k : H →L[ℂ] H ⊗̂ K`. -/
noncomputable def tensorRightInsert
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (k : K) : H →L[ℂ] HilbTensor H K :=
  UniformSpace.Completion.toComplL.comp ((TensorProduct.mkL ℂ H K).flip k)

private lemma clm_adjoint_one [CompleteSpace E] : (1 : E →L[ℂ] E).adjoint = 1 := by
  ext x
  refine ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

private lemma continuous_clm_comp_left {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (A : Y →L[ℂ] Z) :
    Continuous (fun B : X →L[ℂ] Y => A ∘L B) := by
  refine Metric.continuous_iff.mpr fun B ε hε => ?_
  let C := ‖A‖ + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun B' hB' => ?_⟩
  rw [dist_eq_norm] at hB' ⊢
  have hsub : A ∘L B' - A ∘L B = A ∘L (B' - B) := by ext x; simp
  rw [hsub]
  calc ‖A ∘L (B' - B)‖ ≤ ‖A‖ * ‖B' - B‖ := opNorm_comp_le _ _
    _ ≤ C * ‖B' - B‖ := by gcongr; linarith
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hB' hC
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hC)

private lemma continuous_clm_comp_right {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (B : X →L[ℂ] Y) :
    Continuous (fun A : Y →L[ℂ] Z => A ∘L B) := by
  refine Metric.continuous_iff.mpr fun A ε hε => ?_
  let C := ‖B‖ + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun A' hA' => ?_⟩
  rw [dist_eq_norm] at hA' ⊢
  have hsub : A' ∘L B - A ∘L B = (A' - A) ∘L B := by ext x; simp
  rw [hsub]
  calc ‖(A' - A) ∘L B‖ ≤ ‖A' - A‖ * ‖B‖ := opNorm_comp_le _ _
    _ ≤ ‖A' - A‖ * C := by gcongr; linarith
    _ < (ε / C) * C := mul_lt_mul_of_pos_right hA' hC
    _ = ε := div_mul_cancel₀ ε (ne_of_gt hC)

/-- Canonical embedding of the algebraic tensor product into `HilbTensor H K`. -/
noncomputable def toHilbTensor (t : H ⊗[ℂ] K) : HilbTensor H K :=
  (t : UniformSpace.Completion (H ⊗[ℂ] K))

/-- Pure tensor `h ⊗̂ k` inside `HilbTensor H K`. -/
noncomputable def pureTensor (h : H) (k : K) : HilbTensor H K :=
  toHilbTensor (h ⊗ₜ[ℂ] k)

private lemma toHilbTensor_tmul (h : H) (k : K) :
    toHilbTensor (h ⊗ₜ[ℂ] k) = pureTensor h k := rfl

private lemma toHilbTensor_zero : toHilbTensor (0 : H ⊗[ℂ] K) = 0 := by
  change ((0 : H ⊗[ℂ] K) : UniformSpace.Completion (H ⊗[ℂ] K)) = 0
  exact UniformSpace.Completion.coe_zero

private lemma toHilbTensor_add (t₁ t₂ : H ⊗[ℂ] K) :
    toHilbTensor (t₁ + t₂) = toHilbTensor t₁ + toHilbTensor t₂ := by
  change ((t₁ + t₂ : H ⊗[ℂ] K) : UniformSpace.Completion (H ⊗[ℂ] K)) = _
  exact UniformSpace.Completion.coe_add t₁ t₂

private lemma toHilbTensor_smul (c : ℂ) (t : H ⊗[ℂ] K) :
    toHilbTensor (c • t) = c • toHilbTensor t := by
  change ((c • t : H ⊗[ℂ] K) : UniformSpace.Completion (H ⊗[ℂ] K)) = _
  exact UniformSpace.Completion.coe_smul c t

private lemma inner_toHilbTensor (t₁ t₂ : H ⊗[ℂ] K) :
    ⟪toHilbTensor t₁, toHilbTensor t₂⟫_ℂ = ⟪t₁, t₂⟫_ℂ :=
  UniformSpace.Completion.inner_coe t₁ t₂

private lemma norm_toHilbTensor (t : H ⊗[ℂ] K) :
    ‖toHilbTensor t‖ = ‖t‖ :=
  UniformSpace.Completion.norm_coe t

private lemma hilbTensor_induction_on {P : HilbTensor H K → Prop} (x : HilbTensor H K)
    (hp : IsClosed {y : HilbTensor H K | P y})
    (ih : ∀ t : H ⊗[ℂ] K, P (toHilbTensor t)) : P x :=
  UniformSpace.Completion.induction_on (α := H ⊗[ℂ] K) x hp ih

private lemma inner_pureTensor (h₁ h₂ : H) (k₁ k₂ : K) :
    ⟪pureTensor h₁ k₁, pureTensor h₂ k₂⟫_ℂ = ⟪h₁, h₂⟫_ℂ * ⟪k₁, k₂⟫_ℂ := by
  rw [pureTensor, pureTensor, inner_toHilbTensor, TensorProduct.inner_tmul]

private lemma norm_pureTensor (h : H) (k : K) :
    ‖pureTensor h k‖ = ‖h‖ * ‖k‖ := by
  rw [pureTensor, norm_toHilbTensor, TensorProduct.norm_tmul]

private lemma pureTensor_add_left (h₁ h₂ : H) (k : K) :
    pureTensor (h₁ + h₂) k = pureTensor h₁ k + pureTensor h₂ k := by
  rw [pureTensor, TensorProduct.add_tmul, toHilbTensor_add, pureTensor, pureTensor]

private lemma pureTensor_add_right (h : H) (k₁ k₂ : K) :
    pureTensor h (k₁ + k₂) = pureTensor h k₁ + pureTensor h k₂ := by
  rw [pureTensor, TensorProduct.tmul_add, toHilbTensor_add, pureTensor, pureTensor]

private lemma pureTensor_smul_left (c : ℂ) (h : H) (k : K) :
    pureTensor (c • h) k = c • pureTensor h k := by
  rw [pureTensor, ← TensorProduct.smul_tmul', toHilbTensor_smul, pureTensor]

private lemma pureTensor_smul_right (c : ℂ) (h : H) (k : K) :
    pureTensor h (c • k) = c • pureTensor h k := by
  rw [pureTensor, TensorProduct.tmul_smul, toHilbTensor_smul, pureTensor]

private lemma pureTensor_zero_left (k : K) : pureTensor (0 : H) k = 0 := by
  rw [pureTensor, TensorProduct.zero_tmul, toHilbTensor_zero]

private lemma pureTensor_zero_right (h : H) : pureTensor h (0 : K) = 0 := by
  rw [pureTensor, TensorProduct.tmul_zero, toHilbTensor_zero]

private lemma hilbTensor_ext_clm
    {f g : HilbTensor H K →L[ℂ] F}
    (hfg : ∀ h k, f (pureTensor h k) = g (pureTensor h k)) : f = g := by
  ext x
  refine hilbTensor_induction_on x (isClosed_eq f.continuous g.continuous) fun t => ?_
  refine TensorProduct.induction_on t ?_ (fun h k => hfg h k) fun u v hu hv => ?_
  · rw [toHilbTensor_zero, map_zero, map_zero]
  · rw [toHilbTensor_add, map_add, map_add, hu, hv]

private lemma hilbTensor_ext_inner {u v : HilbTensor H K}
    (huv : ∀ h k, ⟪pureTensor h k, u⟫_ℂ = ⟪pureTensor h k, v⟫_ℂ) : u = v := by
  have hzero : ∀ w : HilbTensor H K, ⟪w, u - v⟫_ℂ = 0 := by
    intro w
    refine hilbTensor_induction_on (P := fun y => ⟪y, u - v⟫_ℂ = 0) w
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) fun t => ?_
    refine TensorProduct.induction_on t ?_ (fun h k => ?_) fun a b ha hb => ?_
    · rw [toHilbTensor_zero, inner_zero_left]
    · rw [toHilbTensor_tmul, inner_sub_right, huv h k, sub_self]
    · rw [toHilbTensor_add, inner_add_left, ha, hb, add_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hzero (u - v)))

private lemma hilbTensor_ext_clm_inner
    {f g : HilbTensor H K →L[ℂ] HilbTensor H' K'}
    (hfg : ∀ h k h' k',
      ⟪pureTensor h' k', f (pureTensor h k)⟫_ℂ = ⟪pureTensor h' k', g (pureTensor h k)⟫_ℂ) :
    f = g :=
  hilbTensor_ext_clm fun h k => hilbTensor_ext_inner fun h' k' => hfg h k h' k'

private lemma opTensor_toHilbTensor (f : H →L[ℂ] H') (g : K →L[ℂ] K') (t : H ⊗[ℂ] K) :
    opTensor f g (toHilbTensor t) = toHilbTensor (TensorProduct.mapL f g t) :=
  ContinuousLinearMap.completion_apply_coe (TensorProduct.mapL f g) t

private lemma opTensor_pureTensor (f : H →L[ℂ] H') (g : K →L[ℂ] K') (h : H) (k : K) :
    opTensor f g (pureTensor h k) = pureTensor (f h) (g k) :=
  opTensor_toHilbTensor f g (h ⊗ₜ[ℂ] k)

private lemma opTensor_comp (f₁ : H' →L[ℂ] H'') (f₂ : H →L[ℂ] H')
    (g₁ : K' →L[ℂ] K'') (g₂ : K →L[ℂ] K') :
    opTensor (f₁ ∘L f₂) (g₁ ∘L g₂) = opTensor f₁ g₁ ∘L opTensor f₂ g₂ :=
  hilbTensor_ext_clm fun h k => by simp [opTensor_pureTensor]

private lemma opTensor_mul (f₁ f₂ : H →L[ℂ] H) (g₁ g₂ : K →L[ℂ] K) :
    opTensor (f₁ * f₂) (g₁ * g₂) = opTensor f₁ g₁ * opTensor f₂ g₂ :=
  opTensor_comp f₁ f₂ g₁ g₂

private lemma opTensor_one :
    opTensor (1 : H →L[ℂ] H) (1 : K →L[ℂ] K) = 1 :=
  hilbTensor_ext_clm fun h k => by simp [opTensor_pureTensor]

private lemma opTensor_zero_left (g : K →L[ℂ] K') :
    opTensor (0 : H →L[ℂ] H') g = 0 :=
  hilbTensor_ext_clm fun h k => by simp [opTensor_pureTensor, pureTensor_zero_left]

private lemma opTensor_zero_right (f : H →L[ℂ] H') :
    opTensor f (0 : K →L[ℂ] K') = 0 :=
  hilbTensor_ext_clm fun h k => by simp [opTensor_pureTensor, pureTensor_zero_right]

private lemma opTensor_add_left (f₁ f₂ : H →L[ℂ] H') (g : K →L[ℂ] K') :
    opTensor (f₁ + f₂) g = opTensor f₁ g + opTensor f₂ g :=
  hilbTensor_ext_clm fun h k => by simp [opTensor_pureTensor, pureTensor_add_left]

private lemma opTensor_add_right (f : H →L[ℂ] H') (g₁ g₂ : K →L[ℂ] K') :
    opTensor f (g₁ + g₂) = opTensor f g₁ + opTensor f g₂ :=
  hilbTensor_ext_clm fun h k => by simp [opTensor_pureTensor, pureTensor_add_right]

private lemma opTensor_sub_left (f₁ f₂ : H →L[ℂ] H') (g : K →L[ℂ] K') :
    opTensor (f₁ - f₂) g = opTensor f₁ g - opTensor f₂ g := by
  have h := opTensor_add_left (f₁ - f₂) f₂ g
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma opTensor_sub_right (f : H →L[ℂ] H') (g₁ g₂ : K →L[ℂ] K') :
    opTensor f (g₁ - g₂) = opTensor f g₁ - opTensor f g₂ := by
  have h := opTensor_add_right f (g₁ - g₂) g₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma opTensor_smul_left (c : ℂ) (f : H →L[ℂ] H') (g : K →L[ℂ] K') :
    opTensor (c • f) g = c • opTensor f g :=
  hilbTensor_ext_clm fun h k => by simp [opTensor_pureTensor, pureTensor_smul_left]

private lemma opTensor_smul_right (c : ℂ) (f : H →L[ℂ] H') (g : K →L[ℂ] K') :
    opTensor f (c • g) = c • opTensor f g :=
  hilbTensor_ext_clm fun h k => by simp [opTensor_pureTensor, pureTensor_smul_right]

private lemma norm_opTensor_le (f : H →L[ℂ] H') (g : K →L[ℂ] K') :
    ‖opTensor f g‖ ≤ ‖f‖ * ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  refine hilbTensor_induction_on (P := fun y => ‖opTensor f g y‖ ≤ ‖f‖ * ‖g‖ * ‖y‖) x
    (isClosed_le (continuous_norm.comp (opTensor f g).continuous)
      (continuous_const.mul continuous_norm)) fun t => ?_
  rw [opTensor_toHilbTensor, norm_toHilbTensor, norm_toHilbTensor]
  exact (TensorProduct.mapL f g).le_opNorm t |>.trans
    (mul_le_mul_of_nonneg_right (TensorProduct.norm_mapL_le f g) (norm_nonneg t))

private lemma opTensor_adjoint [CompleteSpace H] [CompleteSpace H']
    [CompleteSpace K] [CompleteSpace K']
    (f : H →L[ℂ] H') (g : K →L[ℂ] K') :
    (opTensor f g).adjoint = opTensor f.adjoint g.adjoint := by
  refine hilbTensor_ext_clm_inner fun h' k' h k => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, opTensor_pureTensor, opTensor_pureTensor,
    inner_pureTensor, inner_pureTensor,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]

private lemma hilbComm_pureTensor (h : H) (k : K) :
    hilbComm H K (pureTensor h k) = pureTensor k h :=
  ContinuousLinearMap.completion_apply_coe
    (TensorProduct.commIsometry ℂ H K).toLinearIsometry.toContinuousLinearMap (h ⊗ₜ[ℂ] k)

private lemma hilbComm_comp_hilbComm :
    hilbComm K H ∘L hilbComm H K = 1 :=
  hilbTensor_ext_clm fun h k => by simp [hilbComm_pureTensor]

private lemma hilbComm_adjoint [CompleteSpace H] [CompleteSpace K] :
    (hilbComm H K).adjoint = hilbComm K H := by
  refine hilbTensor_ext_clm_inner fun k h h' k' => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, hilbComm_pureTensor, hilbComm_pureTensor,
    inner_pureTensor, inner_pureTensor, mul_comm]

private lemma tensorLeftInsert_apply (h : H) (k : K) :
    tensorLeftInsert K h k = pureTensor h k := rfl

private lemma tensorRightInsert_apply (h : H) (k : K) :
    tensorRightInsert H k h = pureTensor h k := rfl

private lemma hilbTensor_left_ext_clm
    {f g : HilbTensor (HilbTensor H K) L →L[ℂ] F}
    (hfg : ∀ h k l, f (pureTensor (pureTensor h k) l) = g (pureTensor (pureTensor h k) l)) :
    f = g := by
  refine hilbTensor_ext_clm fun u l => ?_
  have hcomp : f ∘L tensorRightInsert (HilbTensor H K) l =
      g ∘L tensorRightInsert (HilbTensor H K) l :=
    hilbTensor_ext_clm fun h k => hfg h k l
  exact DFunLike.congr_fun hcomp u

private lemma hilbTensor_right_ext_clm
    {f g : HilbTensor H (HilbTensor K L) →L[ℂ] F}
    (hfg : ∀ h k l, f (pureTensor h (pureTensor k l)) = g (pureTensor h (pureTensor k l))) :
    f = g := by
  refine hilbTensor_ext_clm fun h v => ?_
  have hcomp : f ∘L tensorLeftInsert (HilbTensor K L) h =
      g ∘L tensorLeftInsert (HilbTensor K L) h :=
    hilbTensor_ext_clm fun k l => hfg h k l
  exact DFunLike.congr_fun hcomp v

private lemma hilbTensor_four_ext_clm
    {H₁ H₂ K₁ K₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    {f g : HilbTensor (HilbTensor H₁ H₂) (HilbTensor K₁ K₂) →L[ℂ] F}
    (hfg : ∀ h₁ h₂ k₁ k₂,
      f (pureTensor (pureTensor h₁ h₂) (pureTensor k₁ k₂)) =
        g (pureTensor (pureTensor h₁ h₂) (pureTensor k₁ k₂))) :
    f = g := by
  refine hilbTensor_left_ext_clm fun h₁ h₂ v => ?_
  have hcomp : f ∘L tensorLeftInsert (HilbTensor K₁ K₂) (pureTensor h₁ h₂) =
      g ∘L tensorLeftInsert (HilbTensor K₁ K₂) (pureTensor h₁ h₂) :=
    hilbTensor_ext_clm fun k₁ k₂ => hfg h₁ h₂ k₁ k₂
  exact DFunLike.congr_fun hcomp v

private lemma hilbAssoc_pureTensor [CompleteSpace H] [CompleteSpace K] [CompleteSpace L]
    (h : H) (k : K) (l : L) :
    hilbAssoc H K L (pureTensor (pureTensor h k) l) = pureTensor h (pureTensor k l) := by
  let eL : HilbTensor (H ⊗[ℂ] K) L →L[ℂ] HilbTensor (HilbTensor H K) L :=
    opTensor (UniformSpace.Completion.toComplL : (H ⊗[ℂ] K) →L[ℂ] HilbTensor H K) (1 : L →L[ℂ] L)
  let eR : HilbTensor H (K ⊗[ℂ] L) →L[ℂ] HilbTensor H (HilbTensor K L) :=
    opTensor (1 : H →L[ℂ] H) (UniformSpace.Completion.toComplL : (K ⊗[ℂ] L) →L[ℂ] HilbTensor K L)
  let a : HilbTensor (H ⊗[ℂ] K) L →L[ℂ] HilbTensor H (K ⊗[ℂ] L) :=
    (TensorProduct.assocIsometry ℂ H K L).toLinearIsometry.toContinuousLinearMap.completion
  have hdef : hilbAssoc H K L = eR.comp (a.comp (ContinuousLinearMap.adjoint eL)) := rfl
  have heL_apply_gen : ∀ (t : H ⊗[ℂ] K) (m : L),
      eL (pureTensor t m) = pureTensor (toHilbTensor t) m := fun t m =>
    opTensor_pureTensor _ _ t m
  have heR_apply_gen : ∀ (x : H) (t : K ⊗[ℂ] L),
      eR (pureTensor x t) = pureTensor x (toHilbTensor t) := fun x t =>
    opTensor_pureTensor _ _ x t
  have heL_iso : ContinuousLinearMap.adjoint eL ∘L eL = 1 := by
    refine hilbTensor_ext_clm_inner fun t₁ l₁ t₂ l₂ => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      one_apply_eq_self, heL_apply_gen, heL_apply_gen,
      inner_pureTensor, inner_pureTensor, inner_toHilbTensor]
  have heL_adj : ContinuousLinearMap.adjoint eL (pureTensor (pureTensor h k) l) =
      pureTensor (h ⊗ₜ[ℂ] k) l := by
    have h1 : eL (pureTensor (h ⊗ₜ[ℂ] k) l) = pureTensor (pureTensor h k) l :=
      heL_apply_gen (h ⊗ₜ[ℂ] k) l
    rw [← h1, ← ContinuousLinearMap.comp_apply, heL_iso, one_apply_eq_self]
  have ha_apply : a (pureTensor (h ⊗ₜ[ℂ] k) l) = pureTensor h (k ⊗ₜ[ℂ] l) :=
    ContinuousLinearMap.completion_apply_coe
      (TensorProduct.assocIsometry ℂ H K L).toLinearIsometry.toContinuousLinearMap
      ((h ⊗ₜ[ℂ] k) ⊗ₜ[ℂ] l)
  rw [hdef, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, heL_adj, ha_apply,
    heR_apply_gen]
  rfl

private lemma hilbAssoc_adjoint_comp [CompleteSpace H] [CompleteSpace K] [CompleteSpace L] :
    hilbAssocSymm H K L ∘L hilbAssoc H K L = 1 := by
  refine hilbTensor_left_ext_clm fun h' k' l' => ?_
  refine hilbTensor_ext_inner fun v m => ?_
  let ins : HilbTensor H K →L[ℂ] HilbTensor (HilbTensor H K) L :=
    UniformSpace.Completion.toComplL.comp ((TensorProduct.mkL ℂ (HilbTensor H K) L).flip m)
  have hins : ∀ u : HilbTensor H K, ins u = pureTensor u m := fun _ => rfl
  have hlv : (innerSL ℂ ((hilbAssoc H K L).adjoint (hilbAssoc H K L
      (pureTensor (pureTensor h' k') l')))).comp ins =
      (innerSL ℂ (pureTensor (pureTensor h' k') l')).comp ins := by
    refine hilbTensor_ext_clm fun a b => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hins,
      innerSL_apply_apply, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left,
      hilbAssoc_pureTensor, hilbAssoc_pureTensor, inner_pureTensor, inner_pureTensor,
      inner_pureTensor, inner_pureTensor, mul_assoc]
  have hval := congrArg (starRingEnd ℂ) (DFunLike.congr_fun hlv v)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hins,
    innerSL_apply_apply, innerSL_apply_apply, inner_conj_symm, inner_conj_symm] at hval
  exact hval

private lemma hilbAssocSymm_pureTensor [CompleteSpace H] [CompleteSpace K] [CompleteSpace L]
    (h : H) (k : K) (l : L) :
    hilbAssocSymm H K L (pureTensor h (pureTensor k l)) = pureTensor (pureTensor h k) l := by
  rw [← hilbAssoc_pureTensor, ← ContinuousLinearMap.comp_apply, hilbAssoc_adjoint_comp,
    one_apply_eq_self]

private lemma hilbAssoc_comp_symm [CompleteSpace H] [CompleteSpace K] [CompleteSpace L] :
    hilbAssoc H K L ∘L hilbAssocSymm H K L = 1 :=
  hilbTensor_right_ext_clm fun h k l => by
    simp [hilbAssocSymm_pureTensor, hilbAssoc_pureTensor]

private lemma hilbAssocSymm_adjoint [CompleteSpace H] [CompleteSpace K] [CompleteSpace L] :
    (hilbAssocSymm H K L).adjoint = hilbAssoc H K L := by
  simp [hilbAssocSymm]

end HilbTensorAPI

/-! ## Section 2: Rank-one operators, slices, leg embeddings, and commutants -/

section LegsAndSlices

variable {H K ℋ : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

private lemma rankOne_apply (x y z : H) : rankOne x y z = ⟪y, z⟫_ℂ • x := rfl

private lemma rankOne_comp (x₁ y₁ x₂ y₂ : H) :
    rankOne x₁ y₁ ∘L rankOne x₂ y₂ = ⟪y₁, x₂⟫_ℂ • rankOne x₁ y₂ := by
  ext z
  simp [rankOne_apply, mul_comm, smul_smul]

private lemma rankOne_mul (x₁ y₁ x₂ y₂ : H) :
    rankOne x₁ y₁ * rankOne x₂ y₂ = ⟪y₁, x₂⟫_ℂ • rankOne x₁ y₂ :=
  rankOne_comp x₁ y₁ x₂ y₂

private lemma rankOne_adjoint [CompleteSpace H] (x y : H) :
    (rankOne x y).adjoint = rankOne y x := by
  refine ContinuousLinearMap.ext fun u => ext_inner_left ℂ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, rankOne_apply, rankOne_apply,
    inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

private lemma comp_rankOne (T : H →L[ℂ] H) (x y : H) :
    T ∘L rankOne x y = rankOne (T x) y := by
  ext z; simp [rankOne_apply]

private lemma rankOne_comp_clm [CompleteSpace H] (x y : H) (T : H →L[ℂ] H) :
    rankOne x y ∘L T = rankOne x (T.adjoint y) := by
  ext z; simp [rankOne_apply, ContinuousLinearMap.adjoint_inner_left]

private lemma norm_rankOne_le (x y : H) : ‖rankOne x y‖ ≤ ‖x‖ * ‖y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [rankOne_apply, norm_smul]
  calc ‖⟪y, z⟫_ℂ‖ * ‖x‖ ≤ (‖y‖ * ‖z‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (norm_inner_le_norm y z) (norm_nonneg x)
    _ = ‖x‖ * ‖y‖ * ‖z‖ := by ring

private lemma opTensor_rankOne_rankOne (h₁ h₂ : H) (k₁ k₂ : K) :
    opTensor (rankOne h₁ h₂) (rankOne k₁ k₂) = rankOne (pureTensor h₁ k₁) (pureTensor h₂ k₂) :=
  hilbTensor_ext_clm fun h k => by
    rw [opTensor_pureTensor, rankOne_apply, rankOne_apply, rankOne_apply,
      inner_pureTensor, pureTensor_smul_left, pureTensor_smul_right, smul_smul]

private lemma tensorLeftInsert_adjoint_pureTensor [CompleteSpace K] (h x : H) (k : K) :
    (tensorLeftInsert K h).adjoint (pureTensor x k) = ⟪h, x⟫_ℂ • k := by
  refine ext_inner_left ℂ fun k' => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, tensorLeftInsert_apply, inner_pureTensor,
    inner_smul_right]

private lemma tensorLeftInsert_adjoint_comp [CompleteSpace K] (h₁ h₂ : H) :
    (tensorLeftInsert K h₁).adjoint ∘L tensorLeftInsert K h₂ = ⟪h₁, h₂⟫_ℂ • (1 : K →L[ℂ] K) := by
  ext k
  simp [tensorLeftInsert_apply, tensorLeftInsert_adjoint_pureTensor]

private lemma tensorLeftInsert_comp_adjoint [CompleteSpace K] (h₁ h₂ : H) :
    tensorLeftInsert K h₁ ∘L (tensorLeftInsert K h₂).adjoint =
      opTensor (rankOne h₁ h₂) (1 : K →L[ℂ] K) :=
  hilbTensor_ext_clm fun x k => by
    simp [tensorLeftInsert_adjoint_pureTensor, tensorLeftInsert_apply,
      opTensor_pureTensor, rankOne_apply, pureTensor_smul_left]

variable [CompleteSpace H] [CompleteSpace K] [CompleteSpace ℋ]

private lemma matrixEntry_opTensor (T : H →L[ℂ] H) (S : ℋ →L[ℂ] ℋ) (x y : H) :
    matrixEntry (opTensor T S) x y = ⟪x, T y⟫_ℂ • S := by
  ext ξ
  simp [matrixEntry, tensorLeftInsert_apply, opTensor_pureTensor,
    tensorLeftInsert_adjoint_pureTensor]

private lemma matrixEntry_adjoint (X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ) (x y : H) :
    matrixEntry X.adjoint x y = (matrixEntry X y x).adjoint := by
  simp [matrixEntry, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]

private lemma matrixEntry_eq_iff (X Y : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ) :
    (∀ x y : H, matrixEntry X x y = matrixEntry Y x y) ↔ X = Y := by
  constructor
  · intro h
    refine hilbTensor_ext_clm_inner fun y ξ x η => ?_
    have hxy := DFunLike.congr_fun (h x y) ξ
    have := congrArg (inner ℂ η) hxy
    simpa [matrixEntry, ContinuousLinearMap.adjoint_inner_right, tensorLeftInsert_apply] using this
  · rintro rfl _ _; rfl

private lemma embedH_pureTensor (h : H) (k : K) (ξ : ℋ) :
    embedH K ℋ h (pureTensor k ξ) = pureTensor (pureTensor h k) ξ := by
  simp [embedH, tensorLeftInsert_apply, hilbAssocSymm_pureTensor]

private lemma embedH_adjoint_pureTensor (h x : H) (k : K) (ξ : ℋ) :
    (embedH K ℋ h).adjoint (pureTensor (pureTensor x k) ξ) = ⟪h, x⟫_ℂ • pureTensor k ξ := by
  simp [embedH, ContinuousLinearMap.adjoint_comp, hilbAssocSymm_adjoint, hilbAssoc_pureTensor,
    tensorLeftInsert_adjoint_pureTensor]

private lemma embedH_adjoint_comp (h₁ h₂ : H) :
    (embedH K ℋ h₁).adjoint ∘L embedH K ℋ h₂ = ⟪h₁, h₂⟫_ℂ • (1 : HilbTensor K ℋ →L[ℂ] _) :=
  hilbTensor_ext_clm fun k ξ => by
    simp [embedH_pureTensor, embedH_adjoint_pureTensor]

private lemma embedH_adjoint_comp_self {e₀ : H} (he₀ : ‖e₀‖ = 1) :
    (embedH K ℋ e₀).adjoint ∘L embedH K ℋ e₀ = 1 := by
  rw [embedH_adjoint_comp, inner_self_eq_norm_sq_to_K, he₀]
  simp

private lemma embedH_comp_adjoint (h₁ h₂ : H) :
    embedH K ℋ h₁ ∘L (embedH K ℋ h₂).adjoint = opTensor (colRankOneH K h₂ h₁) (1 : ℋ →L[ℂ] ℋ) :=
  hilbTensor_left_ext_clm fun x k ξ => by
    simp [embedH_adjoint_pureTensor, embedH_pureTensor, opTensor_pureTensor, colRankOneH,
      rankOne_apply, pureTensor_smul_left]

private lemma embedK_pureTensor (k : K) (h : H) (ξ : ℋ) :
    embedK H ℋ k (pureTensor h ξ) = pureTensor (pureTensor h k) ξ := by
  simp [embedK, embedH_pureTensor, opTensor_pureTensor, hilbComm_pureTensor]

private lemma embedK_adjoint_pureTensor (k y : K) (h : H) (ξ : ℋ) :
    (embedK H ℋ k).adjoint (pureTensor (pureTensor h y) ξ) = ⟪k, y⟫_ℂ • pureTensor h ξ := by
  simp [embedK, ContinuousLinearMap.adjoint_comp, opTensor_adjoint, hilbComm_adjoint,
    clm_adjoint_one, opTensor_pureTensor, hilbComm_pureTensor, embedH_adjoint_pureTensor]

private lemma embedK_adjoint_comp (k₁ k₂ : K) :
    (embedK H ℋ k₁).adjoint ∘L embedK H ℋ k₂ = ⟪k₁, k₂⟫_ℂ • (1 : HilbTensor H ℋ →L[ℂ] _) :=
  hilbTensor_ext_clm fun h ξ => by
    simp [embedK_pureTensor, embedK_adjoint_pureTensor]

private lemma embedK_adjoint_comp_self {f₀ : K} (hf₀ : ‖f₀‖ = 1) :
    (embedK H ℋ f₀).adjoint ∘L embedK H ℋ f₀ = 1 := by
  rw [embedK_adjoint_comp, inner_self_eq_norm_sq_to_K, hf₀]
  simp

private lemma embedK_comp_adjoint (k₁ k₂ : K) :
    embedK H ℋ k₁ ∘L (embedK H ℋ k₂).adjoint = opTensor (colRankOneK H k₂ k₁) (1 : ℋ →L[ℂ] ℋ) :=
  hilbTensor_left_ext_clm fun h y ξ => by
    simp [embedK_adjoint_pureTensor, embedK_pureTensor, opTensor_pureTensor, colRankOneK,
      rankOne_apply, pureTensor_smul_right, pureTensor_smul_left]

private lemma leg23_mul (Y₁ Y₂ : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ) :
    leg23 H (Y₁ * Y₂) = leg23 H Y₁ * leg23 H Y₂ := by
  change hilbAssocSymm H K ℋ ∘L opTensor (1 : H →L[ℂ] H) (Y₁ ∘L Y₂) ∘L hilbAssoc H K ℋ =
    (hilbAssocSymm H K ℋ ∘L opTensor (1 : H →L[ℂ] H) Y₁ ∘L hilbAssoc H K ℋ) ∘L
    (hilbAssocSymm H K ℋ ∘L opTensor (1 : H →L[ℂ] H) Y₂ ∘L hilbAssoc H K ℋ)
  have h1 : opTensor (1 : H →L[ℂ] H) (Y₁ ∘L Y₂) =
      opTensor (1 : H →L[ℂ] H) Y₁ ∘L opTensor (1 : H →L[ℂ] H) Y₂ := by
    rw [← opTensor_comp, clm_one_comp]
  rw [h1]
  simp only [ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc (hilbAssoc H K ℋ) (hilbAssocSymm H K ℋ),
    hilbAssoc_comp_symm, clm_one_comp]

private lemma leg23_one :
    leg23 H (1 : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ) = 1 := by
  rw [leg23, opTensor_one, clm_one_comp, hilbAssoc_adjoint_comp]

private lemma leg23_adjoint (Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ) :
    (leg23 H Y).adjoint = leg23 H Y.adjoint := by
  simp [leg23, ContinuousLinearMap.adjoint_comp, opTensor_adjoint, clm_adjoint_one,
    hilbAssocSymm, ContinuousLinearMap.comp_assoc]

private lemma leg23_opTensor (S : K →L[ℂ] K) (A : ℋ →L[ℂ] ℋ) :
    leg23 H (opTensor S A) = opTensor (opTensor (1 : H →L[ℂ] H) S) A :=
  hilbTensor_left_ext_clm fun h k ξ => by
    simp [leg23, hilbAssoc_pureTensor, opTensor_pureTensor, hilbAssocSymm_pureTensor]

private lemma leg23_comp_embedH (Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ) (h : H) :
    leg23 H Y ∘L embedH K ℋ h = embedH K ℋ h ∘L Y := by
  refine hilbTensor_ext_clm fun k ξ => ?_
  change hilbAssocSymm H K ℋ (opTensor (1 : H →L[ℂ] H) Y
      (hilbAssoc H K ℋ (embedH K ℋ h (pureTensor k ξ)))) =
    hilbAssocSymm H K ℋ (tensorLeftInsert (HilbTensor K ℋ) h (Y (pureTensor k ξ)))
  rw [embedH_pureTensor, hilbAssoc_pureTensor]
  have h1 : opTensor (1 : H →L[ℂ] H) Y ∘L tensorLeftInsert (HilbTensor K ℋ) h =
      tensorLeftInsert (HilbTensor K ℋ) h ∘L Y :=
    hilbTensor_ext_clm fun k' ξ' => by
      simp [tensorLeftInsert_apply, opTensor_pureTensor]
  have h2 := DFunLike.congr_fun h1 (pureTensor k ξ)
  simp only [ContinuousLinearMap.comp_apply, tensorLeftInsert_apply] at h2
  rw [h2, tensorLeftInsert_apply]

private lemma embedH_adjoint_comp_leg23 (Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ) (h : H) :
    (embedH K ℋ h).adjoint ∘L leg23 H Y = Y ∘L (embedH K ℋ h).adjoint := by
  have := congrArg ContinuousLinearMap.adjoint (leg23_comp_embedH (H := H) Y.adjoint h)
  simpa [ContinuousLinearMap.adjoint_comp, leg23_adjoint] using this

private lemma leg23_commute_opTensor_left (Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ) (T : H →L[ℂ] H) :
    Commute (leg23 H Y) (opTensor (opTensor T (1 : K →L[ℂ] K)) (1 : ℋ →L[ℂ] ℋ)) := by
  have hconj : hilbAssoc H K ℋ ∘L opTensor (opTensor T (1 : K →L[ℂ] K)) (1 : ℋ →L[ℂ] ℋ) ∘L
      hilbAssocSymm H K ℋ = opTensor T (1 : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ) :=
    hilbTensor_right_ext_clm fun h k ξ => by
      simp [hilbAssocSymm_pureTensor, opTensor_pureTensor, hilbAssoc_pureTensor]
  have hcomm : opTensor (1 : H →L[ℂ] H) Y ∘L opTensor T (1 : HilbTensor K ℋ →L[ℂ] _) =
      opTensor T (1 : HilbTensor K ℋ →L[ℂ] _) ∘L opTensor (1 : H →L[ℂ] H) Y := by
    rw [← opTensor_comp, ← opTensor_comp, clm_one_comp, clm_comp_one, clm_comp_one, clm_one_comp]
  have hrew : opTensor (opTensor T (1 : K →L[ℂ] K)) (1 : ℋ →L[ℂ] ℋ) =
      hilbAssocSymm H K ℋ ∘L opTensor T (1 : HilbTensor K ℋ →L[ℂ] _) ∘L hilbAssoc H K ℋ := by
    rw [← hconj]
    simp only [ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc (hilbAssocSymm H K ℋ) (hilbAssoc H K ℋ),
      hilbAssoc_adjoint_comp, clm_one_comp, clm_comp_one]
  change leg23 H Y ∘L opTensor (opTensor T 1) 1 = opTensor (opTensor T 1) 1 ∘L leg23 H Y
  rw [hrew, leg23]
  simp only [ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc (hilbAssoc H K ℋ) (hilbAssocSymm H K ℋ),
    hilbAssoc_comp_symm, clm_one_comp,
    ← ContinuousLinearMap.comp_assoc (hilbAssoc H K ℋ) (hilbAssocSymm H K ℋ),
    hilbAssoc_comp_symm, clm_one_comp]
  rw [← ContinuousLinearMap.comp_assoc (opTensor (1 : H →L[ℂ] H) Y) (opTensor T 1), hcomm,
    ContinuousLinearMap.comp_assoc]

private lemma leg23_injective {e₀ : H} (he₀ : ‖e₀‖ = 1)
    {Y₁ Y₂ : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ} (h : leg23 H Y₁ = leg23 H Y₂) : Y₁ = Y₂ := by
  have h1 := congrArg (fun U => (embedH K ℋ e₀).adjoint ∘L U ∘L embedH K ℋ e₀) h
  simp only [leg23_comp_embedH, ← ContinuousLinearMap.comp_assoc,
    embedH_adjoint_comp_self he₀, clm_one_comp] at h1
  exact h1

private lemma leg13_mul (X₁ X₂ : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ) :
    leg13 K (X₁ * X₂) = leg13 K X₁ * leg13 K X₂ := by
  change (opTensor (hilbComm K H) (1 : ℋ →L[ℂ] ℋ) ∘L leg23 K (X₁ * X₂) ∘L
      opTensor (hilbComm H K) 1) =
    (opTensor (hilbComm K H) 1 ∘L leg23 K X₁ ∘L opTensor (hilbComm H K) 1) ∘L
    (opTensor (hilbComm K H) 1 ∘L leg23 K X₂ ∘L opTensor (hilbComm H K) 1)
  rw [leg23_mul]
  change (opTensor (hilbComm K H) 1 ∘L (leg23 K X₁ ∘L leg23 K X₂) ∘L
      opTensor (hilbComm H K) 1) = _
  simp only [ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc (opTensor (hilbComm H K) 1) (opTensor (hilbComm K H) 1),
    ← opTensor_comp, hilbComm_comp_hilbComm, clm_one_comp, opTensor_one, clm_one_comp]

private lemma leg13_one :
    leg13 K (1 : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ) = 1 := by
  rw [leg13, leg23_one, clm_one_comp, ← opTensor_comp, hilbComm_comp_hilbComm,
    clm_one_comp, opTensor_one]

private lemma leg13_adjoint (X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ) :
    (leg13 K X).adjoint = leg13 K X.adjoint := by
  simp [leg13, ContinuousLinearMap.adjoint_comp, opTensor_adjoint, clm_adjoint_one,
    hilbComm_adjoint, leg23_adjoint, ContinuousLinearMap.comp_assoc]

private lemma leg13_opTensor (T : H →L[ℂ] H) (A : ℋ →L[ℂ] ℋ) :
    leg13 K (opTensor T A) = opTensor (opTensor T (1 : K →L[ℂ] K)) A :=
  hilbTensor_left_ext_clm fun h k ξ => by
    simp [leg13, leg23_opTensor, opTensor_pureTensor, hilbComm_pureTensor]

private lemma leg13_comp_embedK (X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ) (k : K) :
    leg13 K X ∘L embedK H ℋ k = embedK H ℋ k ∘L X := by
  rw [leg13, embedK]
  simp only [ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc (opTensor (hilbComm H K) 1) (opTensor (hilbComm K H) 1),
    ← opTensor_comp, hilbComm_comp_hilbComm, clm_one_comp, opTensor_one, clm_one_comp,
    leg23_comp_embedH]

private lemma embedK_adjoint_comp_leg13 (X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ) (k : K) :
    (embedK H ℋ k).adjoint ∘L leg13 K X = X ∘L (embedK H ℋ k).adjoint := by
  have := congrArg ContinuousLinearMap.adjoint (leg13_comp_embedK (K := K) X.adjoint k)
  simpa [ContinuousLinearMap.adjoint_comp, leg13_adjoint] using this

private lemma leg13_commute_opTensor_right (X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ)
    (S : K →L[ℂ] K) :
    Commute (leg13 K X) (opTensor (opTensor (1 : H →L[ℂ] H) S) (1 : ℋ →L[ℂ] ℋ)) := by
  have hhk : opTensor (hilbComm H K) (1 : ℋ →L[ℂ] ℋ) ∘L opTensor (hilbComm K H) (1 : ℋ →L[ℂ] ℋ) = 1 := by
    rw [← opTensor_comp, hilbComm_comp_hilbComm, clm_one_comp, opTensor_one]
  have hkh : opTensor (hilbComm K H) (1 : ℋ →L[ℂ] ℋ) ∘L opTensor (hilbComm H K) (1 : ℋ →L[ℂ] ℋ) = 1 := by
    rw [← opTensor_comp, hilbComm_comp_hilbComm, clm_one_comp, opTensor_one]
  have hsw : opTensor (hilbComm H K) (1 : ℋ →L[ℂ] ℋ) ∘L opTensor (opTensor (1 : H →L[ℂ] H) S) (1 : ℋ →L[ℂ] ℋ) ∘L
      opTensor (hilbComm K H) (1 : ℋ →L[ℂ] ℋ) = opTensor (opTensor S (1 : H →L[ℂ] H)) (1 : ℋ →L[ℂ] ℋ) :=
    hilbTensor_left_ext_clm fun k h ξ => by
      simp only [ContinuousLinearMap.comp_apply, opTensor_pureTensor, hilbComm_pureTensor]
      rw [clm_one_apply, clm_one_apply, clm_one_apply, clm_one_apply]
  have hc := leg23_commute_opTensor_left (H := K) X S
  have hrew : opTensor (opTensor (1 : H →L[ℂ] H) S) (1 : ℋ →L[ℂ] ℋ) =
      opTensor (hilbComm K H) (1 : ℋ →L[ℂ] ℋ) ∘L opTensor (opTensor S (1 : H →L[ℂ] H)) (1 : ℋ →L[ℂ] ℋ) ∘L
        opTensor (hilbComm H K) (1 : ℋ →L[ℂ] ℋ) := by
    rw [← hsw]
    simp only [ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc (opTensor (hilbComm K H) (1 : ℋ →L[ℂ] ℋ))
          (opTensor (hilbComm H K) (1 : ℋ →L[ℂ] ℋ)),
      hkh, clm_one_comp, clm_comp_one]
  change leg13 K X ∘L opTensor (opTensor 1 S) 1 = opTensor (opTensor 1 S) 1 ∘L leg13 K X
  rw [hrew, leg13]
  simp only [ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc (opTensor (hilbComm H K) (1 : ℋ →L[ℂ] ℋ))
        (opTensor (hilbComm K H) (1 : ℋ →L[ℂ] ℋ)),
    hhk, clm_one_comp,
    ← ContinuousLinearMap.comp_assoc (opTensor (hilbComm H K) (1 : ℋ →L[ℂ] ℋ))
        (opTensor (hilbComm K H) (1 : ℋ →L[ℂ] ℋ)),
    hhk, clm_one_comp]
  rw [← ContinuousLinearMap.comp_assoc (leg23 K X) (opTensor (opTensor S (1 : H →L[ℂ] H)) (1 : ℋ →L[ℂ] ℋ))]
  rw [show leg23 K X ∘L opTensor (opTensor S (1 : H →L[ℂ] H)) (1 : ℋ →L[ℂ] ℋ) =
      opTensor (opTensor S (1 : H →L[ℂ] H)) (1 : ℋ →L[ℂ] ℋ) ∘L leg23 K X from hc,
    ContinuousLinearMap.comp_assoc]

private lemma leg13_injective {f₀ : K} (hf₀ : ‖f₀‖ = 1)
    {X₁ X₂ : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ} (h : leg13 K X₁ = leg13 K X₂) : X₁ = X₂ := by
  have h1 := congrArg (fun U => (embedK H ℋ f₀).adjoint ∘L U ∘L embedK H ℋ f₀) h
  simp only [leg13_comp_embedK, ← ContinuousLinearMap.comp_assoc,
    embedK_adjoint_comp_self hf₀, clm_one_comp] at h1
  exact h1

/-- Commuting with the single `H`-column `{|h⟩⟨e₀| ⊗ 1_K ⊗ 1}` forces `U = leg23 H Y`. -/
private lemma eq_leg23_of_commute_colRankOneH {e₀ : H} (he₀ : ‖e₀‖ = 1)
    (U : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ)
    (hcomm : ∀ h : H, Commute U (opTensor (colRankOneH K e₀ h) (1 : ℋ →L[ℂ] ℋ))) :
    U = leg23 H ((embedH K ℋ e₀).adjoint ∘L U ∘L embedH K ℋ e₀) := by
  refine hilbTensor_left_ext_clm fun h k ξ => ?_
  have h1 : U (pureTensor (pureTensor h k) ξ) =
      (U ∘L opTensor (colRankOneH K e₀ h) (1 : ℋ →L[ℂ] ℋ)) (pureTensor (pureTensor e₀ k) ξ) := by
    rw [ContinuousLinearMap.comp_apply, opTensor_pureTensor, colRankOneH, opTensor_pureTensor,
      rankOne_apply, inner_self_eq_norm_sq_to_K, he₀]
    simp
  rw [h1, show U ∘L opTensor (colRankOneH K e₀ h) (1 : ℋ →L[ℂ] ℋ) =
      opTensor (colRankOneH K e₀ h) (1 : ℋ →L[ℂ] ℋ) ∘L U from hcomm h,
    ← embedH_comp_adjoint h e₀]
  have h3 := leg23_comp_embedH (H := H) ((embedH K ℋ e₀).adjoint ∘L U ∘L embedH K ℋ e₀) h
  have h4 := DFunLike.congr_fun h3 (pureTensor k ξ)
  simp only [ContinuousLinearMap.comp_apply, embedH_pureTensor] at h4 ⊢
  exact h4.symm

/-- Commuting with the single `K`-column `{1_H ⊗ |k⟩⟨f₀| ⊗ 1}` forces `U = leg13 K X`. -/
private lemma eq_leg13_of_commute_colRankOneK {f₀ : K} (hf₀ : ‖f₀‖ = 1)
    (U : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ)
    (hcomm : ∀ k : K, Commute U (opTensor (colRankOneK H f₀ k) (1 : ℋ →L[ℂ] ℋ))) :
    U = leg13 K ((embedK H ℋ f₀).adjoint ∘L U ∘L embedK H ℋ f₀) := by
  refine hilbTensor_left_ext_clm fun h k ξ => ?_
  have h1 : U (pureTensor (pureTensor h k) ξ) =
      (U ∘L opTensor (colRankOneK H f₀ k) (1 : ℋ →L[ℂ] ℋ)) (pureTensor (pureTensor h f₀) ξ) := by
    rw [ContinuousLinearMap.comp_apply, opTensor_pureTensor, colRankOneK, opTensor_pureTensor,
      rankOne_apply, inner_self_eq_norm_sq_to_K, hf₀]
    simp
  rw [h1, show U ∘L opTensor (colRankOneK H f₀ k) (1 : ℋ →L[ℂ] ℋ) =
      opTensor (colRankOneK H f₀ k) (1 : ℋ →L[ℂ] ℋ) ∘L U from hcomm k,
    ← embedK_comp_adjoint k f₀]
  have h3 := leg13_comp_embedK (K := K) ((embedK H ℋ f₀).adjoint ∘L U ∘L embedK H ℋ f₀) k
  have h4 := DFunLike.congr_fun h3 (pureTensor h ξ)
  simp only [ContinuousLinearMap.comp_apply, embedK_pureTensor] at h4 ⊢
  exact h4.symm

/-! ### `rep12`, `rep13`, and disjoint-leg commutation -/

private lemma rep12_mul (X₁ X₂ : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ) :
    rep12 (X₁ * X₂) = rep12 X₁ * rep12 X₂ := by
  change hilbAssoc H ℋ ℋ ∘L opTensor (X₁ ∘L X₂) (1 : ℋ →L[ℂ] ℋ) ∘L hilbAssocSymm H ℋ ℋ =
    (hilbAssoc H ℋ ℋ ∘L opTensor X₁ 1 ∘L hilbAssocSymm H ℋ ℋ) ∘L
    (hilbAssoc H ℋ ℋ ∘L opTensor X₂ 1 ∘L hilbAssocSymm H ℋ ℋ)
  have h1 : opTensor (X₁ ∘L X₂) (1 : ℋ →L[ℂ] ℋ) =
      opTensor X₁ (1 : ℋ →L[ℂ] ℋ) ∘L opTensor X₂ (1 : ℋ →L[ℂ] ℋ) := by
    rw [← opTensor_comp, clm_one_comp]
  rw [h1]
  simp only [ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc (hilbAssocSymm H ℋ ℋ) (hilbAssoc H ℋ ℋ),
    hilbAssoc_adjoint_comp, clm_one_comp]

private lemma rep12_one :
    rep12 (1 : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ) = 1 := by
  rw [rep12, opTensor_one, clm_one_comp, hilbAssoc_comp_symm]

private lemma rep12_adjoint (X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ) :
    (rep12 X).adjoint = rep12 X.adjoint := by
  simp [rep12, ContinuousLinearMap.adjoint_comp, opTensor_adjoint, clm_adjoint_one,
    hilbAssocSymm, ContinuousLinearMap.comp_assoc]

private lemma rep12_opTensor_one (T : H →L[ℂ] H) :
    rep12 (opTensor T (1 : ℋ →L[ℂ] ℋ)) = opTensor T (1 : HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ) :=
  hilbTensor_right_ext_clm fun h ξ₁ ξ₂ => by
    simp [rep12, hilbAssocSymm_pureTensor, opTensor_pureTensor, hilbAssoc_pureTensor]

private lemma rep13_mul (X₁ X₂ : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ) :
    rep13 (X₁ * X₂) = rep13 X₁ * rep13 X₂ := by
  change (opTensor (1 : H →L[ℂ] H) (hilbComm ℋ ℋ) ∘L rep12 (X₁ * X₂) ∘L
      opTensor 1 (hilbComm ℋ ℋ)) =
    (opTensor 1 (hilbComm ℋ ℋ) ∘L rep12 X₁ ∘L opTensor 1 (hilbComm ℋ ℋ)) ∘L
    (opTensor 1 (hilbComm ℋ ℋ) ∘L rep12 X₂ ∘L opTensor 1 (hilbComm ℋ ℋ))
  rw [rep12_mul]
  change (opTensor 1 (hilbComm ℋ ℋ) ∘L (rep12 X₁ ∘L rep12 X₂) ∘L opTensor 1 (hilbComm ℋ ℋ)) = _
  simp only [ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc (opTensor 1 (hilbComm ℋ ℋ)) (opTensor 1 (hilbComm ℋ ℋ)),
    ← opTensor_comp, hilbComm_comp_hilbComm, clm_one_comp, opTensor_one, clm_one_comp]

private lemma rep13_one :
    rep13 (1 : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ) = 1 := by
  rw [rep13, rep12_one, clm_one_comp, ← opTensor_comp, hilbComm_comp_hilbComm,
    clm_one_comp, opTensor_one]

private lemma rep13_adjoint (X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ) :
    (rep13 X).adjoint = rep13 X.adjoint := by
  simp [rep13, ContinuousLinearMap.adjoint_comp, opTensor_adjoint, clm_adjoint_one,
    hilbComm_adjoint, rep12_adjoint, ContinuousLinearMap.comp_assoc]

private lemma rep13_opTensor_one (T : H →L[ℂ] H) :
    rep13 (opTensor T (1 : ℋ →L[ℂ] ℋ)) = opTensor T (1 : HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ) :=
  hilbTensor_right_ext_clm fun h ξ₁ ξ₂ => by
    simp [rep13, rep12_opTensor_one, opTensor_pureTensor, hilbComm_pureTensor]

/-- Unitary shuffle `((h ⊗ k) ⊗ (ξ₁ ⊗ ξ₂)) ↦ (h ⊗ ξ₂) ⊗ (k ⊗ ξ₁)`. -/
noncomputable def shuffle1423 (H K ℋ : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] :
    HilbTensor (HilbTensor H K) (HilbTensor ℋ ℋ) →L[ℂ]
      HilbTensor (HilbTensor H ℋ) (HilbTensor K ℋ) :=
  hilbAssocSymm H ℋ (HilbTensor K ℋ) ∘L
    opTensor (1 : H →L[ℂ] H) (hilbComm (HilbTensor K ℋ) ℋ) ∘L
    opTensor (1 : H →L[ℂ] H) (hilbAssocSymm K ℋ ℋ) ∘L
    hilbAssoc H K (HilbTensor ℋ ℋ)

private lemma shuffle1423_pureTensor (h : H) (k : K) (ξ₁ ξ₂ : ℋ) :
    shuffle1423 H K ℋ (pureTensor (pureTensor h k) (pureTensor ξ₁ ξ₂)) =
      pureTensor (pureTensor h ξ₂) (pureTensor k ξ₁) := by
  simp [shuffle1423, hilbAssoc_pureTensor, opTensor_pureTensor, hilbAssocSymm_pureTensor,
    hilbComm_pureTensor]

private lemma shuffle1423_adjoint_comp :
    (shuffle1423 H K ℋ).adjoint ∘L shuffle1423 H K ℋ = 1 := by
  simp only [shuffle1423, ContinuousLinearMap.adjoint_comp, opTensor_adjoint, clm_adjoint_one,
    hilbAssocSymm_adjoint, hilbComm_adjoint, ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc (hilbAssoc H ℋ (HilbTensor K ℋ))
      (hilbAssocSymm H ℋ (HilbTensor K ℋ)), hilbAssoc_comp_symm, clm_one_comp]
  rw [← ContinuousLinearMap.comp_assoc (opTensor 1 (hilbComm ℋ (HilbTensor K ℋ)))
      (opTensor 1 (hilbComm (HilbTensor K ℋ) ℋ)),
    ← opTensor_comp, hilbComm_comp_hilbComm, clm_one_comp, opTensor_one, clm_one_comp]
  rw [← ContinuousLinearMap.comp_assoc (opTensor 1 (hilbAssoc K ℋ ℋ))
      (opTensor 1 (hilbAssocSymm K ℋ ℋ)),
    ← opTensor_comp, hilbAssoc_comp_symm, clm_one_comp, opTensor_one, clm_one_comp]
  exact hilbAssoc_adjoint_comp

private lemma shuffle1423_comp_rep13_leg13 (X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ) :
    shuffle1423 H K ℋ ∘L rep13 (leg13 K X) =
      opTensor X (1 : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ) ∘L shuffle1423 H K ℋ := by
  refine hilbTensor_four_ext_clm fun h k ξ₁ ξ₂ => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, shuffle1423_pureTensor,
    opTensor_pureTensor, clm_one_apply]
  have hstep1 : rep13 (leg13 K X) (pureTensor (pureTensor h k) (pureTensor ξ₁ ξ₂)) =
      opTensor (1 : HilbTensor H K →L[ℂ] _) (hilbComm ℋ ℋ)
        (hilbAssoc (HilbTensor H K) ℋ ℋ
          (tensorRightInsert (HilbTensor (HilbTensor H K) ℋ) ξ₁
            (leg13 K X (pureTensor (pureTensor h k) ξ₂)))) := by
    rw [rep13, rep12, tensorRightInsert_apply]
    simp only [ContinuousLinearMap.comp_apply, opTensor_pureTensor, hilbComm_pureTensor,
      hilbAssocSymm_pureTensor, clm_one_apply]
  rw [hstep1]
  have hleg : leg13 K X (pureTensor (pureTensor h k) ξ₂) =
      embedK H ℋ k (X (pureTensor h ξ₂)) := by
    have := DFunLike.congr_fun (leg13_comp_embedK (K := K) X k) (pureTensor h ξ₂)
    simpa [embedK_pureTensor] using this
  rw [hleg]
  have heq :
      (shuffle1423 H K ℋ ∘L opTensor (1 : HilbTensor H K →L[ℂ] _) (hilbComm ℋ ℋ) ∘L
        hilbAssoc (HilbTensor H K) ℋ ℋ ∘L
        tensorRightInsert (HilbTensor (HilbTensor H K) ℋ) ξ₁ ∘L embedK H ℋ k) =
      tensorRightInsert (HilbTensor H ℋ) (pureTensor k ξ₁) :=
    hilbTensor_ext_clm fun h' ξ₂' => by
      simp only [ContinuousLinearMap.comp_apply, embedK_pureTensor, tensorRightInsert_apply,
        hilbAssoc_pureTensor, opTensor_pureTensor, hilbComm_pureTensor, clm_one_apply,
        shuffle1423_pureTensor]
  have hcongr := DFunLike.congr_fun heq (X (pureTensor h ξ₂))
  simp only [ContinuousLinearMap.comp_apply, tensorRightInsert_apply] at hcongr
  exact hcongr

private lemma shuffle1423_comp_rep12_leg23 (Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ) :
    shuffle1423 H K ℋ ∘L rep12 (leg23 H Y) =
      opTensor (1 : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ) Y ∘L shuffle1423 H K ℋ := by
  refine hilbTensor_four_ext_clm fun h k ξ₁ ξ₂ => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, shuffle1423_pureTensor,
    opTensor_pureTensor, clm_one_apply]
  have hstep1 : rep12 (leg23 H Y) (pureTensor (pureTensor h k) (pureTensor ξ₁ ξ₂)) =
      hilbAssoc (HilbTensor H K) ℋ ℋ
        (tensorRightInsert (HilbTensor (HilbTensor H K) ℋ) ξ₂
          (leg23 H Y (pureTensor (pureTensor h k) ξ₁))) := by
    rw [rep12, tensorRightInsert_apply]
    simp only [ContinuousLinearMap.comp_apply, opTensor_pureTensor, hilbAssocSymm_pureTensor,
      clm_one_apply]
  rw [hstep1]
  have hleg : leg23 H Y (pureTensor (pureTensor h k) ξ₁) =
      embedH K ℋ h (Y (pureTensor k ξ₁)) := by
    have := DFunLike.congr_fun (leg23_comp_embedH (H := H) Y h) (pureTensor k ξ₁)
    simpa [embedH_pureTensor] using this
  rw [hleg]
  have heq :
      (shuffle1423 H K ℋ ∘L hilbAssoc (HilbTensor H K) ℋ ℋ ∘L
        tensorRightInsert (HilbTensor (HilbTensor H K) ℋ) ξ₂ ∘L embedH K ℋ h) =
      tensorLeftInsert (HilbTensor K ℋ) (pureTensor h ξ₂) :=
    hilbTensor_ext_clm fun k' ξ₁' => by
      simp only [ContinuousLinearMap.comp_apply, embedH_pureTensor, tensorRightInsert_apply,
        tensorLeftInsert_apply, hilbAssoc_pureTensor, shuffle1423_pureTensor]
  have hcongr := DFunLike.congr_fun heq (Y (pureTensor k ξ₁))
  simp only [ContinuousLinearMap.comp_apply, tensorRightInsert_apply,
    tensorLeftInsert_apply] at hcongr
  exact hcongr

/-- Disjoint legs `(K, ℋ₁)` and `(H, ℋ₂)` commute. -/
private lemma commute_rep12_leg23_rep13_leg13
    (X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ) (Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ) :
    Commute (rep12 (leg23 H Y)) (rep13 (leg13 K X)) := by
  rw [clm_commute_iff]
  have hsh : shuffle1423 H K ℋ ∘L (rep12 (leg23 H Y) ∘L rep13 (leg13 K X)) =
      shuffle1423 H K ℋ ∘L (rep13 (leg13 K X) ∘L rep12 (leg23 H Y)) := by
    rw [← ContinuousLinearMap.comp_assoc, shuffle1423_comp_rep12_leg23,
      ContinuousLinearMap.comp_assoc, shuffle1423_comp_rep13_leg13,
      ← ContinuousLinearMap.comp_assoc, ← opTensor_comp, clm_one_comp, clm_comp_one]
    rw [← ContinuousLinearMap.comp_assoc (shuffle1423 H K ℋ), shuffle1423_comp_rep13_leg13,
      ContinuousLinearMap.comp_assoc, shuffle1423_comp_rep12_leg23,
      ← ContinuousLinearMap.comp_assoc, ← opTensor_comp, clm_comp_one, clm_one_comp]
  have hmul := congrArg ((shuffle1423 H K ℋ).adjoint.comp) hsh
  rw [← ContinuousLinearMap.comp_assoc, shuffle1423_adjoint_comp, clm_one_comp,
    ← ContinuousLinearMap.comp_assoc, shuffle1423_adjoint_comp, clm_one_comp] at hmul
  exact hmul

private lemma leg13_rep12 (X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ) :
    leg13 K (rep12 X) = rep12 (leg13 K X) := by
  refine hilbTensor_four_ext_clm fun h k ξ₁ ξ₂ => ?_
  have hL : leg13 K (rep12 X) (pureTensor (pureTensor h k) (pureTensor ξ₁ ξ₂)) =
      embedK H (HilbTensor ℋ ℋ) k (rep12 X (pureTensor h (pureTensor ξ₁ ξ₂))) := by
    have := DFunLike.congr_fun (leg13_comp_embedK (K := K) (rep12 X) k)
      (pureTensor h (pureTensor ξ₁ ξ₂))
    simpa [embedK_pureTensor] using this
  rw [hL]
  have hstepL : rep12 X (pureTensor h (pureTensor ξ₁ ξ₂)) =
      hilbAssoc H ℋ ℋ (pureTensor (X (pureTensor h ξ₁)) ξ₂) := by
    rw [rep12]
    simp only [ContinuousLinearMap.comp_apply, hilbAssocSymm_pureTensor, opTensor_pureTensor,
      one_apply_eq_self]
  have hstepR : rep12 (leg13 K X) (pureTensor (pureTensor h k) (pureTensor ξ₁ ξ₂)) =
      hilbAssoc (HilbTensor H K) ℋ ℋ
        (pureTensor (leg13 K X (pureTensor (pureTensor h k) ξ₁)) ξ₂) := by
    rw [rep12]
    simp only [ContinuousLinearMap.comp_apply, hilbAssocSymm_pureTensor, opTensor_pureTensor,
      one_apply_eq_self]
  have hR : leg13 K X (pureTensor (pureTensor h k) ξ₁) = embedK H ℋ k (X (pureTensor h ξ₁)) := by
    have := DFunLike.congr_fun (leg13_comp_embedK (K := K) X k) (pureTensor h ξ₁)
    simpa [embedK_pureTensor] using this
  rw [hstepL, hstepR, hR]
  have heq :
      (embedK H (HilbTensor ℋ ℋ) k ∘L hilbAssoc H ℋ ℋ ∘L
        tensorRightInsert (HilbTensor H ℋ) ξ₂) =
      (hilbAssoc (HilbTensor H K) ℋ ℋ ∘L
        tensorRightInsert (HilbTensor (HilbTensor H K) ℋ) ξ₂ ∘L embedK H ℋ k) :=
    hilbTensor_ext_clm fun h' ξ₁' => by
      simp only [ContinuousLinearMap.comp_apply, tensorRightInsert_apply, hilbAssoc_pureTensor,
        embedK_pureTensor]
  have hcongr := DFunLike.congr_fun heq (X (pureTensor h ξ₁))
  simp only [ContinuousLinearMap.comp_apply, tensorRightInsert_apply] at hcongr
  exact hcongr

private lemma leg13_rep13 (X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ) :
    leg13 K (rep13 X) = rep13 (leg13 K X) := by
  have h1 : leg13 K (opTensor (1 : H →L[ℂ] H) (hilbComm ℋ ℋ)) =
      opTensor (1 : HilbTensor H K →L[ℂ] HilbTensor H K) (hilbComm ℋ ℋ) := by
    rw [leg13_opTensor, opTensor_one]
  change leg13 K (opTensor (1 : H →L[ℂ] H) (hilbComm ℋ ℋ) * rep12 X *
      opTensor (1 : H →L[ℂ] H) (hilbComm ℋ ℋ)) = _
  rw [leg13_mul, leg13_mul, h1, leg13_rep12]
  rfl

private lemma leg23_rep12 (Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ) :
    leg23 H (rep12 Y) = rep12 (leg23 H Y) := by
  refine hilbTensor_four_ext_clm fun h k ξ₁ ξ₂ => ?_
  have hL : leg23 H (rep12 Y) (pureTensor (pureTensor h k) (pureTensor ξ₁ ξ₂)) =
      embedH K (HilbTensor ℋ ℋ) h (rep12 Y (pureTensor k (pureTensor ξ₁ ξ₂))) := by
    have := DFunLike.congr_fun (leg23_comp_embedH (H := H) (rep12 Y) h)
      (pureTensor k (pureTensor ξ₁ ξ₂))
    simpa [embedH_pureTensor] using this
  rw [hL]
  have hstepL : rep12 Y (pureTensor k (pureTensor ξ₁ ξ₂)) =
      hilbAssoc K ℋ ℋ (pureTensor (Y (pureTensor k ξ₁)) ξ₂) := by
    rw [rep12]
    simp only [ContinuousLinearMap.comp_apply, hilbAssocSymm_pureTensor, opTensor_pureTensor,
      one_apply_eq_self]
  have hstepR : rep12 (leg23 H Y) (pureTensor (pureTensor h k) (pureTensor ξ₁ ξ₂)) =
      hilbAssoc (HilbTensor H K) ℋ ℋ
        (pureTensor (leg23 H Y (pureTensor (pureTensor h k) ξ₁)) ξ₂) := by
    rw [rep12]
    simp only [ContinuousLinearMap.comp_apply, hilbAssocSymm_pureTensor, opTensor_pureTensor,
      one_apply_eq_self]
  have hR : leg23 H Y (pureTensor (pureTensor h k) ξ₁) = embedH K ℋ h (Y (pureTensor k ξ₁)) := by
    have := DFunLike.congr_fun (leg23_comp_embedH (H := H) Y h) (pureTensor k ξ₁)
    simpa [embedH_pureTensor] using this
  rw [hstepL, hstepR, hR]
  have heq :
      (embedH K (HilbTensor ℋ ℋ) h ∘L hilbAssoc K ℋ ℋ ∘L
        tensorRightInsert (HilbTensor K ℋ) ξ₂) =
      (hilbAssoc (HilbTensor H K) ℋ ℋ ∘L
        tensorRightInsert (HilbTensor (HilbTensor H K) ℋ) ξ₂ ∘L embedH K ℋ h) :=
    hilbTensor_ext_clm fun k' ξ₁' => by
      simp only [ContinuousLinearMap.comp_apply, tensorRightInsert_apply, hilbAssoc_pureTensor,
        embedH_pureTensor]
  have hcongr := DFunLike.congr_fun heq (Y (pureTensor k ξ₁))
  simp only [ContinuousLinearMap.comp_apply, tensorRightInsert_apply] at hcongr
  exact hcongr

private lemma leg23_rep13 (Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ) :
    leg23 H (rep13 Y) = rep13 (leg23 H Y) := by
  have h1 : leg23 H (opTensor (1 : K →L[ℂ] K) (hilbComm ℋ ℋ)) =
      opTensor (1 : HilbTensor H K →L[ℂ] HilbTensor H K) (hilbComm ℋ ℋ) := by
    rw [leg23_opTensor, opTensor_one]
  change leg23 H (opTensor (1 : K →L[ℂ] K) (hilbComm ℋ ℋ) * rep12 Y *
      opTensor (1 : K →L[ℂ] K) (hilbComm ℋ ℋ)) = _
  rw [leg23_mul, leg23_mul, h1, leg23_rep12]
  rfl

end LegsAndSlices

/-! ## Section 3: Compact-tensor algebra and multiplier algebra closure & slices -/

section MultiplierAPI

variable {A ℋ H K E : Type*} [CStarAlgebra A]
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma opTensor_rankOne_mem_compactTensor (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ))
    (x y : E) (a : A) :
    opTensor (rankOne x y) (π a) ∈ compactTensor E π :=
  subset_closure (Submodule.subset_span ⟨x, y, a, rfl⟩)

/-- General closure principle: a continuous additive/homogeneous map sending every rank-one
generator into a closed submodule sends all of `compactTensor E π` into it. -/
private lemma compactTensor_map_mem {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ))
    (Φ : (HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ) → F)
    (hadd : ∀ U V, Φ (U + V) = Φ U + Φ V)
    (hsmul : ∀ (c : ℂ) U, Φ (c • U) = c • Φ U)
    (hcont : Continuous Φ)
    (S : Submodule ℂ F) (hS : IsClosed (S : Set F))
    (hgen : ∀ (x y : E) (a : A), Φ (opTensor (rankOne x y) (π a)) ∈ S)
    {T : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ} (hT : T ∈ compactTensor E π) :
    Φ T ∈ S := by
  let ΦL : (HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ) →ₗ[ℂ] F :=
    { toFun := Φ, map_add' := hadd, map_smul' := hsmul }
  have hsub : (Submodule.span ℂ
      { U : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ |
        ∃ (x y : E) (a : A), U = opTensor (rankOne x y) (π a) } : Set _) ⊆ Φ ⁻¹' (S : Set F) := by
    intro U hU
    change U ∈ S.comap ΦL
    refine Submodule.span_le.mpr ?_ hU
    rintro _ ⟨x, y, a, rfl⟩
    exact hgen x y a
  exact closure_minimal hsub (hS.preimage hcont) hT

private lemma compactTensor_adjoint (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ))
    {T : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ} (hT : T ∈ compactTensor E π) :
    T.adjoint ∈ compactTensor E π := by
  let S := (Submodule.span ℂ
    { U : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ |
      ∃ (x y : E) (a : A), U = opTensor (rankOne x y) (π a) }).topologicalClosure
  have hsub : (Submodule.span ℂ
      { U : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ |
        ∃ (x y : E) (a : A), U = opTensor (rankOne x y) (π a) } : Set _) ⊆
      (fun U : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ => U.adjoint) ⁻¹' (S : Set _) := by
    intro U hU
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hU
    · rintro _ ⟨x, y, a, rfl⟩
      rw [Set.mem_preimage, opTensor_adjoint, rankOne_adjoint]
      have hstar : (π a).adjoint = π (star a) := (map_star π a).symm
      rw [hstar]
      exact opTensor_rankOne_mem_compactTensor π y x (star a)
    · simp only [Set.mem_preimage, map_zero]; exact S.zero_mem
    · intro x y _ _ hx hy; simp only [Set.mem_preimage, map_add]; exact S.add_mem hx hy
    · intro c x _ hx; simp only [Set.mem_preimage, map_smulₛₗ]; exact S.smul_mem _ hx
  exact closure_minimal hsub (isClosed_closure.preimage ContinuousLinearMap.adjoint.continuous) hT

private lemma inMultiplier_one (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)) :
    InMultiplier E π 1 := fun T hT => by
  rw [one_mul, mul_one]
  exact ⟨hT, hT⟩

private lemma inMultiplier_mul (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ))
    {X Y : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ}
    (hX : InMultiplier E π X) (hY : InMultiplier E π Y) :
    InMultiplier E π (X * Y) := fun T hT => by
  rw [mul_assoc, ← mul_assoc T X Y]
  exact ⟨(hX _ (hY T hT).1).1, (hY _ (hX T hT).2).2⟩

private lemma inMultiplier_adjoint (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ))
    {X : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ} (hX : InMultiplier E π X) :
    InMultiplier E π X.adjoint := fun T hT => by
  have h1 : (T.adjoint * X).adjoint = X.adjoint * T := by
    change (T.adjoint ∘L X).adjoint = X.adjoint ∘L T
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have h2 : (X * T.adjoint).adjoint = T * X.adjoint := by
    change (X ∘L T.adjoint).adjoint = T ∘L X.adjoint
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  exact ⟨h1 ▸ compactTensor_adjoint π (hX _ (compactTensor_adjoint π hT)).2,
    h2 ▸ compactTensor_adjoint π (hX _ (compactTensor_adjoint π hT)).1⟩

private lemma inMultiplier_opTensor_one (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)) (U : E →L[ℂ] E) :
    InMultiplier E π (opTensor U (1 : ℋ →L[ℂ] ℋ)) := by
  intro T hT
  let S := (Submodule.span ℂ
    { W : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ |
      ∃ (x y : E) (a : A), W = opTensor (rankOne x y) (π a) }).topologicalClosure
  constructor
  · exact compactTensor_map_mem π
      (fun W => opTensor U (1 : ℋ →L[ℂ] ℋ) ∘L W)
      (fun W₁ W₂ => by ext z; simp)
      (fun c W => by ext z; simp)
      (continuous_clm_comp_left _) S isClosed_closure (fun x y a => by
        change opTensor U 1 * opTensor (rankOne x y) (π a) ∈ compactTensor E π
        rw [← opTensor_mul, show U * rankOne x y = rankOne (U x) y from comp_rankOne U x y,
          one_mul]
        exact opTensor_rankOne_mem_compactTensor π (U x) y a) hT
  · exact compactTensor_map_mem π
      (fun W => W ∘L opTensor U (1 : ℋ →L[ℂ] ℋ))
      (fun W₁ W₂ => by ext z; simp)
      (fun c W => by ext z; simp)
      (continuous_clm_comp_right _) S isClosed_closure (fun x y a => by
        change opTensor (rankOne x y) (π a) * opTensor U 1 ∈ compactTensor E π
        rw [← opTensor_mul,
          show rankOne x y * U = rankOne x (U.adjoint y) from rankOne_comp_clm x y U, mul_one]
        exact opTensor_rankOne_mem_compactTensor π x (U.adjoint y) a) hT

private lemma compactTensor_swap_conj (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ))
    {T : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ}
    (hT : T ∈ compactTensor (HilbTensor H K) π) :
    opTensor (hilbComm H K) (1 : ℋ →L[ℂ] ℋ) ∘L T ∘L
      opTensor (hilbComm K H) (1 : ℋ →L[ℂ] ℋ) ∈ compactTensor (HilbTensor K H) π := by
  let S := (Submodule.span ℂ
    { W : HilbTensor (HilbTensor K H) ℋ →L[ℂ] HilbTensor (HilbTensor K H) ℋ |
      ∃ (x y : HilbTensor K H) (a : A), W = opTensor (rankOne x y) (π a) }).topologicalClosure
  refine compactTensor_map_mem π
    (fun U => opTensor (hilbComm H K) (1 : ℋ →L[ℂ] ℋ) ∘L U ∘L
      opTensor (hilbComm K H) (1 : ℋ →L[ℂ] ℋ))
    (fun U₁ U₂ => by ext z; simp)
    (fun c U => by ext z; simp)
    ((continuous_clm_comp_left _).comp (continuous_clm_comp_right _))
    S isClosed_closure (fun x y a => ?_) hT
  change opTensor (hilbComm H K) (1 : ℋ →L[ℂ] ℋ) ∘L opTensor (rankOne x y) (π a) ∘L
    opTensor (hilbComm K H) (1 : ℋ →L[ℂ] ℋ) ∈ compactTensor (HilbTensor K H) π
  rw [← opTensor_comp, ← opTensor_comp, clm_one_comp, clm_comp_one]
  have hr : hilbComm H K ∘L rankOne x y ∘L hilbComm K H =
      rankOne (hilbComm H K x) (hilbComm H K y) := by
    ext z
    simp only [ContinuousLinearMap.comp_apply, rankOne_apply, map_smul]
    rw [← hilbComm_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [hr]
  exact opTensor_rankOne_mem_compactTensor π _ _ a

omit [CompleteSpace H] [CompleteSpace K] in
/-- Helper: `compactTensor (HilbTensor H K) π` equals the closure of the span of pure-tensor
rank-one generators `opTensor (opTensor (rankOne h₁ h₂) (rankOne k₁ k₂)) (π a)`. -/
private lemma compactTensor_prod_eq_pure_closure (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)) :
    compactTensor (HilbTensor H K) π =
      ((Submodule.span ℂ
        { T : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ |
          ∃ (h₁ h₂ : H) (k₁ k₂ : K) (a : A),
            T = opTensor (opTensor (rankOne h₁ h₂) (rankOne k₁ k₂)) (π a) }).topologicalClosure :
        Set _) := by
  let S := (Submodule.span ℂ
    { T : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ |
      ∃ (h₁ h₂ : H) (k₁ k₂ : K) (a : A),
        T = opTensor (opTensor (rankOne h₁ h₂) (rankOne k₁ k₂)) (π a) }).topologicalClosure
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ isClosed_closure
    intro T hT
    change T ∈ S
    refine Submodule.span_le.mpr ?_ hT
    rintro _ ⟨u, v, a, rfl⟩
    have h_pure_v : ∀ (h₂ : H) (k₂ : K) (u' : HilbTensor H K),
        opTensor (rankOne u' (pureTensor h₂ k₂)) (π a) ∈ S := by
      intro h₂ k₂ u'
      have hcont : Continuous (fun w : HilbTensor H K =>
          opTensor (rankOne w (pureTensor h₂ k₂)) (π a)) := by
        refine Metric.continuous_iff.mpr fun w ε hε => ?_
        let M := ‖pureTensor h₂ k₂‖ * ‖π a‖ + 1
        have hM : 0 < M := by positivity
        refine ⟨ε / M, div_pos hε hM, fun w' hw' => ?_⟩
        rw [dist_eq_norm] at hw' ⊢
        have hsub : opTensor (rankOne w' (pureTensor h₂ k₂)) (π a) -
            opTensor (rankOne w (pureTensor h₂ k₂)) (π a) =
            opTensor (rankOne (w' - w) (pureTensor h₂ k₂)) (π a) := by
          rw [← opTensor_sub_left]
          congr 1; ext z; simp [rankOne_apply, smul_sub]
        rw [hsub]
        calc ‖opTensor (rankOne (w' - w) (pureTensor h₂ k₂)) (π a)‖
            ≤ ‖rankOne (w' - w) (pureTensor h₂ k₂)‖ * ‖π a‖ := norm_opTensor_le _ _
          _ ≤ (‖w' - w‖ * ‖pureTensor h₂ k₂‖) * ‖π a‖ :=
              mul_le_mul_of_nonneg_right (norm_rankOne_le _ _) (norm_nonneg _)
          _ = ‖w' - w‖ * (‖pureTensor h₂ k₂‖ * ‖π a‖) := by ring
          _ ≤ ‖w' - w‖ * M := by gcongr; linarith
          _ < (ε / M) * M := mul_lt_mul_of_pos_right hw' hM
          _ = ε := div_mul_cancel₀ ε (ne_of_gt hM)
      refine hilbTensor_induction_on
        (P := fun w => opTensor (rankOne w (pureTensor h₂ k₂)) (π a) ∈ S) u'
        (isClosed_closure.preimage hcont) fun t => ?_
      refine TensorProduct.induction_on t ?_ (fun h₁ k₁ => ?_) fun t₁ t₂ ht₁ ht₂ => ?_
      · rw [toHilbTensor_zero]
        have hz : rankOne (0 : HilbTensor H K) (pureTensor h₂ k₂) = 0 := by
          ext z; simp [rankOne_apply]
        rw [hz, opTensor_zero_left]
        exact S.zero_mem
      · rw [toHilbTensor_tmul, ← opTensor_rankOne_rankOne]
        exact subset_closure (Submodule.subset_span ⟨h₁, h₂, k₁, k₂, a, rfl⟩)
      · rw [toHilbTensor_add]
        have hadd : opTensor (rankOne (toHilbTensor t₁ + toHilbTensor t₂) (pureTensor h₂ k₂)) (π a) =
            opTensor (rankOne (toHilbTensor t₁) (pureTensor h₂ k₂)) (π a) +
            opTensor (rankOne (toHilbTensor t₂) (pureTensor h₂ k₂)) (π a) := by
          rw [← opTensor_add_left]
          congr 1; ext z; simp [rankOne_apply, smul_add]
        rw [hadd]
        exact S.add_mem ht₁ ht₂
    have hcont_v : Continuous (fun w : HilbTensor H K => opTensor (rankOne u w) (π a)) := by
      refine Metric.continuous_iff.mpr fun w ε hε => ?_
      let M := ‖u‖ * ‖π a‖ + 1
      have hM : 0 < M := by positivity
      refine ⟨ε / M, div_pos hε hM, fun w' hw' => ?_⟩
      rw [dist_eq_norm] at hw' ⊢
      have hsub : opTensor (rankOne u w') (π a) - opTensor (rankOne u w) (π a) =
          opTensor (rankOne u (w' - w)) (π a) := by
        rw [← opTensor_sub_left]
        congr 1; ext z; simp [rankOne_apply, sub_smul]
      rw [hsub]
      calc ‖opTensor (rankOne u (w' - w)) (π a)‖
          ≤ ‖rankOne u (w' - w)‖ * ‖π a‖ := norm_opTensor_le _ _
        _ ≤ (‖u‖ * ‖w' - w‖) * ‖π a‖ :=
            mul_le_mul_of_nonneg_right (norm_rankOne_le _ _) (norm_nonneg _)
        _ = ‖w' - w‖ * (‖u‖ * ‖π a‖) := by ring
        _ ≤ ‖w' - w‖ * M := by gcongr; linarith
        _ < (ε / M) * M := mul_lt_mul_of_pos_right hw' hM
        _ = ε := div_mul_cancel₀ ε (ne_of_gt hM)
    refine hilbTensor_induction_on
      (P := fun w => opTensor (rankOne u w) (π a) ∈ S) v
      (isClosed_closure.preimage hcont_v) fun t => ?_
    refine TensorProduct.induction_on t ?_ (fun h₂ k₂ => h_pure_v h₂ k₂ u) fun t₁ t₂ ht₁ ht₂ => ?_
    · rw [toHilbTensor_zero]
      have hz : rankOne u (0 : HilbTensor H K) = 0 := by ext z; simp [rankOne_apply]
      rw [hz, opTensor_zero_left]
      exact S.zero_mem
    · rw [toHilbTensor_add]
      have hadd : opTensor (rankOne u (toHilbTensor t₁ + toHilbTensor t₂)) (π a) =
          opTensor (rankOne u (toHilbTensor t₁)) (π a) +
          opTensor (rankOne u (toHilbTensor t₂)) (π a) := by
        rw [← opTensor_add_left]
        congr 1; ext z; simp [rankOne_apply, add_smul]
      rw [hadd]
      exact S.add_mem ht₁ ht₂
  · refine closure_minimal ?_ isClosed_closure
    intro T hT
    change T ∈ (Submodule.span ℂ
      { U : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ |
        ∃ (x y : HilbTensor H K) (a : A), U = opTensor (rankOne x y) (π a) }).topologicalClosure
    refine Submodule.span_le.mpr ?_ hT
    rintro _ ⟨h₁, h₂, k₁, k₂, a, rfl⟩
    rw [opTensor_rankOne_rankOne]
    exact opTensor_rankOne_mem_compactTensor π (pureTensor h₁ k₁) (pureTensor h₂ k₂) a

private lemma inMultiplier_leg23 (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ))
    {Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ} (hY : InMultiplier K π Y) :
    InMultiplier (HilbTensor H K) π (leg23 H Y) := by
  let S := (Submodule.span ℂ
    { W : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ |
      ∃ (x y : HilbTensor H K) (a : A), W = opTensor (rankOne x y) (π a) }).topologicalClosure
  have hlift : ∀ (h₁ h₂ : H) {W : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ},
      W ∈ compactTensor K π →
      opTensor (opTensor (rankOne h₁ h₂) (1 : K →L[ℂ] K)) (1 : ℋ →L[ℂ] ℋ) * leg23 H W ∈
        compactTensor (HilbTensor H K) π := by
    intro h₁ h₂ W hW
    have hcont_leg : Continuous (fun U : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ =>
        opTensor (opTensor (rankOne h₁ h₂) (1 : K →L[ℂ] K)) (1 : ℋ →L[ℂ] ℋ) * leg23 H U) := by
      refine Metric.continuous_iff.mpr fun U ε hε => ?_
      let C := ‖opTensor (opTensor (rankOne h₁ h₂) (1 : K →L[ℂ] K)) (1 : ℋ →L[ℂ] ℋ)‖ *
        (‖hilbAssocSymm H K ℋ‖ * ‖(1 : H →L[ℂ] H)‖ * ‖hilbAssoc H K ℋ‖) + 1
      have hC : 0 < C := by positivity
      refine ⟨ε / C, div_pos hε hC, fun U' hU' => ?_⟩
      rw [dist_eq_norm] at hU' ⊢
      have hsub : leg23 H U' - leg23 H U = leg23 H (U' - U) := by
        rw [leg23, leg23, leg23, opTensor_sub_right]
        ext z; simp
      have hsub' : opTensor (opTensor (rankOne h₁ h₂) (1 : K →L[ℂ] K)) (1 : ℋ →L[ℂ] ℋ) *
          leg23 H U' -
          opTensor (opTensor (rankOne h₁ h₂) (1 : K →L[ℂ] K)) (1 : ℋ →L[ℂ] ℋ) * leg23 H U =
          opTensor (opTensor (rankOne h₁ h₂) (1 : K →L[ℂ] K)) (1 : ℋ →L[ℂ] ℋ) *
          leg23 H (U' - U) := by
        rw [← mul_sub, hsub]
      rw [hsub']
      have hleg : ‖leg23 H (U' - U)‖ ≤
          ‖hilbAssocSymm H K ℋ‖ * ‖(1 : H →L[ℂ] H)‖ * ‖hilbAssoc H K ℋ‖ * ‖U' - U‖ := by
        calc ‖hilbAssocSymm H K ℋ ∘L opTensor (1 : H →L[ℂ] H) (U' - U) ∘L hilbAssoc H K ℋ‖
            ≤ ‖hilbAssocSymm H K ℋ‖ * ‖opTensor (1 : H →L[ℂ] H) (U' - U) ∘L hilbAssoc H K ℋ‖ :=
              opNorm_comp_le _ _
          _ ≤ ‖hilbAssocSymm H K ℋ‖ * (‖opTensor (1 : H →L[ℂ] H) (U' - U)‖ * ‖hilbAssoc H K ℋ‖) :=
              mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
          _ ≤ ‖hilbAssocSymm H K ℋ‖ * ((‖(1 : H →L[ℂ] H)‖ * ‖U' - U‖) * ‖hilbAssoc H K ℋ‖) := by
              gcongr; exact norm_opTensor_le _ _
          _ = ‖hilbAssocSymm H K ℋ‖ * ‖(1 : H →L[ℂ] H)‖ * ‖hilbAssoc H K ℋ‖ * ‖U' - U‖ := by ring
      calc ‖opTensor (opTensor (rankOne h₁ h₂) (1 : K →L[ℂ] K)) (1 : ℋ →L[ℂ] ℋ) *
              leg23 H (U' - U)‖
          ≤ ‖opTensor (opTensor (rankOne h₁ h₂) (1 : K →L[ℂ] K)) (1 : ℋ →L[ℂ] ℋ)‖ *
              ‖leg23 H (U' - U)‖ := opNorm_comp_le _ _
        _ ≤ ‖opTensor (opTensor (rankOne h₁ h₂) (1 : K →L[ℂ] K)) (1 : ℋ →L[ℂ] ℋ)‖ *
              (‖hilbAssocSymm H K ℋ‖ * ‖(1 : H →L[ℂ] H)‖ * ‖hilbAssoc H K ℋ‖ * ‖U' - U‖) :=
            mul_le_mul_of_nonneg_left hleg (norm_nonneg _)
        _ = (‖opTensor (opTensor (rankOne h₁ h₂) (1 : K →L[ℂ] K)) (1 : ℋ →L[ℂ] ℋ)‖ *
              (‖hilbAssocSymm H K ℋ‖ * ‖(1 : H →L[ℂ] H)‖ * ‖hilbAssoc H K ℋ‖)) * ‖U' - U‖ := by ring
        _ ≤ C * ‖U' - U‖ := by gcongr; linarith
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hU' hC
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hC)
    exact compactTensor_map_mem π
      (fun U => opTensor (opTensor (rankOne h₁ h₂) (1 : K →L[ℂ] K)) (1 : ℋ →L[ℂ] ℋ) * leg23 H U)
      (fun U₁ U₂ => by ext z; simp [leg23, opTensor_add_right])
      (fun c U => by ext z; simp [leg23, opTensor_smul_right])
      hcont_leg S isClosed_closure (fun k₁ k₂ a => by
        change opTensor (opTensor (rankOne h₁ h₂) (1 : K →L[ℂ] K)) (1 : ℋ →L[ℂ] ℋ) *
          leg23 H (opTensor (rankOne k₁ k₂) (π a)) ∈ compactTensor (HilbTensor H K) π
        rw [leg23_opTensor, ← opTensor_mul, ← opTensor_mul, mul_one, one_mul, one_mul,
          opTensor_rankOne_rankOne]
        exact opTensor_rankOne_mem_compactTensor π (pureTensor h₁ k₁) (pureTensor h₂ k₂) a) hW
  intro T hT
  rw [compactTensor_prod_eq_pure_closure] at hT
  let ΦL : (HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ) →ₗ[ℂ]
      (HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ) :=
    { toFun := fun U => leg23 H Y ∘L U
      map_add' := fun U₁ U₂ => by ext z; simp
      map_smul' := fun c U => by ext z; simp }
  let ΦR : (HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ) →ₗ[ℂ]
      (HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ) :=
    { toFun := fun U => U ∘L leg23 H Y
      map_add' := fun U₁ U₂ => by ext z; simp
      map_smul' := fun c U => by ext z; simp }
  constructor
  · have hsub : (Submodule.span ℂ
        { U : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ |
          ∃ (h₁ h₂ : H) (k₁ k₂ : K) (a : A),
            U = opTensor (opTensor (rankOne h₁ h₂) (rankOne k₁ k₂)) (π a) } : Set _) ⊆
        (fun U : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ =>
          leg23 H Y ∘L U) ⁻¹' (S : Set _) := by
      intro U hU
      change U ∈ S.comap ΦL
      refine Submodule.span_le.mpr ?_ hU
      rintro _ ⟨h₁, h₂, k₁, k₂, a, rfl⟩
      change leg23 H Y * opTensor (opTensor (rankOne h₁ h₂) (rankOne k₁ k₂)) (π a) ∈
        compactTensor (HilbTensor H K) π
      have hfac : opTensor (opTensor (rankOne h₁ h₂) (rankOne k₁ k₂)) (π a) =
          opTensor (opTensor (rankOne h₁ h₂) (1 : K →L[ℂ] K)) (1 : ℋ →L[ℂ] ℋ) *
          leg23 H (opTensor (rankOne k₁ k₂) (π a)) := by
        rw [leg23_opTensor, ← opTensor_mul, ← opTensor_mul, mul_one, one_mul, one_mul]
      rw [hfac, ← mul_assoc,
        (leg23_commute_opTensor_left Y (rankOne h₁ h₂)).eq, mul_assoc, ← leg23_mul]
      exact hlift h₁ h₂ (hY _ (opTensor_rankOne_mem_compactTensor π k₁ k₂ a)).1
    exact closure_minimal hsub
      ((Submodule.isClosed_topologicalClosure _).preimage
        (continuous_clm_comp_left (X := HilbTensor (HilbTensor H K) ℋ) (leg23 H Y))) hT
  · have hsub : (Submodule.span ℂ
        { U : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ |
          ∃ (h₁ h₂ : H) (k₁ k₂ : K) (a : A),
            U = opTensor (opTensor (rankOne h₁ h₂) (rankOne k₁ k₂)) (π a) } : Set _) ⊆
        (fun U : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ =>
          U ∘L leg23 H Y) ⁻¹' (S : Set _) := by
      intro U hU
      change U ∈ S.comap ΦR
      refine Submodule.span_le.mpr ?_ hU
      rintro _ ⟨h₁, h₂, k₁, k₂, a, rfl⟩
      change opTensor (opTensor (rankOne h₁ h₂) (rankOne k₁ k₂)) (π a) * leg23 H Y ∈
        compactTensor (HilbTensor H K) π
      have hfac : opTensor (opTensor (rankOne h₁ h₂) (rankOne k₁ k₂)) (π a) =
          opTensor (opTensor (rankOne h₁ h₂) (1 : K →L[ℂ] K)) (1 : ℋ →L[ℂ] ℋ) *
          leg23 H (opTensor (rankOne k₁ k₂) (π a)) := by
        rw [leg23_opTensor, ← opTensor_mul, ← opTensor_mul, mul_one, one_mul, one_mul]
      rw [hfac, mul_assoc, ← leg23_mul]
      exact hlift h₁ h₂ (hY _ (opTensor_rankOne_mem_compactTensor π k₁ k₂ a)).2
    exact closure_minimal hsub
      ((Submodule.isClosed_topologicalClosure _).preimage
        (continuous_clm_comp_right (Z := HilbTensor (HilbTensor H K) ℋ) (leg23 H Y))) hT

private lemma inMultiplier_leg13 (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ))
    {X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ} (hX : InMultiplier H π X) :
    InMultiplier (HilbTensor H K) π (leg13 K X) := by
  have hY : InMultiplier (HilbTensor K H) π (leg23 K X) := inMultiplier_leg23 π hX
  let sw1 : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor K H) ℋ :=
    opTensor (hilbComm H K) (1 : ℋ →L[ℂ] ℋ)
  let sw2 : HilbTensor (HilbTensor K H) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ :=
    opTensor (hilbComm K H) (1 : ℋ →L[ℂ] ℋ)
  have hsw12 : sw2 ∘L sw1 = 1 := by
    rw [← opTensor_comp, hilbComm_comp_hilbComm, clm_one_comp, opTensor_one]
  intro T hT
  have hT' : sw1 ∘L T ∘L sw2 ∈ compactTensor (HilbTensor K H) π := compactTensor_swap_conj π hT
  constructor
  · have heq : leg13 K X * T = sw2 ∘L (leg23 K X * (sw1 ∘L T ∘L sw2)) ∘L sw1 := by
      change sw2 ∘L leg23 K X ∘L sw1 ∘L T =
        sw2 ∘L (leg23 K X ∘L sw1 ∘L T ∘L sw2) ∘L sw1
      simp only [ContinuousLinearMap.comp_assoc, hsw12, clm_comp_one]
    exact heq ▸ compactTensor_swap_conj π (hY _ hT').1
  · have heq : T * leg13 K X = sw2 ∘L ((sw1 ∘L T ∘L sw2) * leg23 K X) ∘L sw1 := by
      change T ∘L sw2 ∘L leg23 K X ∘L sw1 =
        sw2 ∘L ((sw1 ∘L T ∘L sw2) ∘L leg23 K X) ∘L sw1
      simp only [ContinuousLinearMap.comp_assoc]
      rw [← ContinuousLinearMap.comp_assoc sw2 sw1, hsw12, clm_one_comp]
    exact heq ▸ compactTensor_swap_conj π (hY _ hT').2

private lemma compactTensor_embedH_conj (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)) (e₀ : H)
    {T : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ} (hT : T ∈ compactTensor K π) :
    embedH K ℋ e₀ ∘L T ∘L (embedH K ℋ e₀).adjoint ∈ compactTensor (HilbTensor H K) π := by
  let S := (Submodule.span ℂ
    { U : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ |
      ∃ (x y : HilbTensor H K) (a : A), U = opTensor (rankOne x y) (π a) }).topologicalClosure
  refine compactTensor_map_mem π
    (fun U => embedH K ℋ e₀ ∘L U ∘L (embedH K ℋ e₀).adjoint)
    (fun U₁ U₂ => by ext z; simp)
    (fun c U => by ext z; simp)
    ((continuous_clm_comp_left _).comp (continuous_clm_comp_right _))
    S isClosed_closure (fun k₁ k₂ a => ?_) hT
  have heq : embedH K ℋ e₀ ∘L opTensor (rankOne k₁ k₂) (π a) ∘L (embedH K ℋ e₀).adjoint =
      opTensor (rankOne (pureTensor e₀ k₁) (pureTensor e₀ k₂)) (π a) :=
    hilbTensor_left_ext_clm fun h k ξ => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        embedH_adjoint_pureTensor, map_smul, opTensor_pureTensor, rankOne_apply,
        pureTensor_smul_left, map_smul, map_smul, embedH_pureTensor, opTensor_pureTensor,
        rankOne_apply, inner_pureTensor, pureTensor_smul_left, smul_smul]
  change embedH K ℋ e₀ ∘L opTensor (rankOne k₁ k₂) (π a) ∘L (embedH K ℋ e₀).adjoint ∈
    compactTensor (HilbTensor H K) π
  rw [heq]
  exact opTensor_rankOne_mem_compactTensor π _ _ a

private lemma compactTensor_sliceH_conj (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)) (e₀ : H)
    {U : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ}
    (hU : U ∈ compactTensor (HilbTensor H K) π) :
    (embedH K ℋ e₀).adjoint ∘L U ∘L embedH K ℋ e₀ ∈ compactTensor K π := by
  let S := (Submodule.span ℂ
    { V : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ |
      ∃ (x y : K) (a : A), V = opTensor (rankOne x y) (π a) }).topologicalClosure
  refine compactTensor_map_mem π
    (fun V => (embedH K ℋ e₀).adjoint ∘L V ∘L embedH K ℋ e₀)
    (fun V₁ V₂ => by ext z; simp)
    (fun c V => by ext z; simp)
    ((continuous_clm_comp_left _).comp (continuous_clm_comp_right _))
    S isClosed_closure (fun x y a => ?_) hU
  have heq : (embedH K ℋ e₀).adjoint ∘L opTensor (rankOne x y) (π a) ∘L embedH K ℋ e₀ =
      opTensor (rankOne ((tensorLeftInsert K e₀).adjoint x)
        ((tensorLeftInsert K e₀).adjoint y)) (π a) :=
    hilbTensor_ext_clm fun k ξ => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, embedH_pureTensor,
        opTensor_pureTensor, rankOne_apply, pureTensor_smul_left, map_smul,
        opTensor_pureTensor, rankOne_apply, pureTensor_smul_left]
      have h1 : ⟪y, pureTensor e₀ k⟫_ℂ = ⟪(tensorLeftInsert K e₀).adjoint y, k⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_left, tensorLeftInsert_apply]
      have h2 : (embedH K ℋ e₀).adjoint (pureTensor x (π a ξ)) =
          pureTensor ((tensorLeftInsert K e₀).adjoint x) (π a ξ) := by
        have hf : (embedH K ℋ e₀).adjoint ∘L tensorRightInsert (HilbTensor H K) (π a ξ) =
            tensorRightInsert K (π a ξ) ∘L (tensorLeftInsert K e₀).adjoint :=
          hilbTensor_ext_clm fun h' k' => by
            simp only [ContinuousLinearMap.comp_apply, tensorRightInsert_apply,
              embedH_adjoint_pureTensor, tensorLeftInsert_adjoint_pureTensor,
              pureTensor_smul_left]
        have hcongr := DFunLike.congr_fun hf x
        simp only [ContinuousLinearMap.comp_apply, tensorRightInsert_apply] at hcongr
        exact hcongr
      rw [h1, h2]
  change (embedH K ℋ e₀).adjoint ∘L opTensor (rankOne x y) (π a) ∘L embedH K ℋ e₀ ∈
    compactTensor K π
  rw [heq]
  exact opTensor_rankOne_mem_compactTensor π _ _ a

private lemma inMultiplier_sliceH (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)) {e₀ : H} (he₀ : ‖e₀‖ = 1)
    {W : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ}
    (hW : InMultiplier (HilbTensor H K) π W) :
    InMultiplier K π ((embedH K ℋ e₀).adjoint ∘L W ∘L embedH K ℋ e₀) := by
  intro T hT
  have h1 : ((embedH K ℋ e₀).adjoint ∘L W ∘L embedH K ℋ e₀) * T =
      (embedH K ℋ e₀).adjoint ∘L (W * (embedH K ℋ e₀ ∘L T ∘L (embedH K ℋ e₀).adjoint)) ∘L
        embedH K ℋ e₀ := by
    ext z
    simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
    have hs := DFunLike.congr_fun (embedH_adjoint_comp_self (K := K) (ℋ := ℋ) he₀) z
    simp only [ContinuousLinearMap.comp_apply, clm_one_apply] at hs
    rw [hs]
  have h2 : T * ((embedH K ℋ e₀).adjoint ∘L W ∘L embedH K ℋ e₀) =
      (embedH K ℋ e₀).adjoint ∘L ((embedH K ℋ e₀ ∘L T ∘L (embedH K ℋ e₀).adjoint) * W) ∘L
        embedH K ℋ e₀ := by
    ext z
    simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
    have hs := DFunLike.congr_fun (embedH_adjoint_comp_self (K := K) (ℋ := ℋ) he₀)
      (T ((embedH K ℋ e₀).adjoint (W (embedH K ℋ e₀ z))))
    simp only [ContinuousLinearMap.comp_apply, clm_one_apply] at hs
    rw [hs]
  constructor
  · rw [h1]
    exact compactTensor_sliceH_conj π e₀ (hW _ (compactTensor_embedH_conj π e₀ hT)).1
  · rw [h2]
    exact compactTensor_sliceH_conj π e₀ (hW _ (compactTensor_embedH_conj π e₀ hT)).2

private lemma inMultiplier_sliceK (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)) {f₀ : K} (hf₀ : ‖f₀‖ = 1)
    {W : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ}
    (hW : InMultiplier (HilbTensor H K) π W) :
    InMultiplier H π ((embedK H ℋ f₀).adjoint ∘L W ∘L embedK H ℋ f₀) := by
  let sw1 : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor K H) ℋ :=
    opTensor (hilbComm H K) (1 : ℋ →L[ℂ] ℋ)
  let sw2 : HilbTensor (HilbTensor K H) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ :=
    opTensor (hilbComm K H) (1 : ℋ →L[ℂ] ℋ)
  have hsw21 : sw1 ∘L sw2 = 1 := by
    rw [← opTensor_comp, hilbComm_comp_hilbComm, clm_one_comp, opTensor_one]
  have hW' : InMultiplier (HilbTensor K H) π (sw1 ∘L W ∘L sw2) := by
    intro T hT
    have hT' := compactTensor_swap_conj π hT
    constructor
    · have heq : (sw1 ∘L W ∘L sw2) * T = sw1 ∘L (W * (sw2 ∘L T ∘L sw1)) ∘L sw2 := by
        change (sw1 ∘L W ∘L sw2) ∘L T = sw1 ∘L (W ∘L sw2 ∘L T ∘L sw1) ∘L sw2
        simp only [ContinuousLinearMap.comp_assoc, hsw21, clm_comp_one]
      exact heq ▸ compactTensor_swap_conj π (hW _ hT').1
    · have heq : T * (sw1 ∘L W ∘L sw2) = sw1 ∘L ((sw2 ∘L T ∘L sw1) * W) ∘L sw2 := by
        change T ∘L sw1 ∘L W ∘L sw2 = sw1 ∘L ((sw2 ∘L T ∘L sw1) ∘L W) ∘L sw2
        simp only [ContinuousLinearMap.comp_assoc]
        rw [← ContinuousLinearMap.comp_assoc sw1 sw2, hsw21, clm_one_comp]
      exact heq ▸ compactTensor_swap_conj π (hW _ hT').2
  have hslice := inMultiplier_sliceH (H := K) (K := H) π hf₀ hW'
  have heq : (embedK H ℋ f₀).adjoint ∘L W ∘L embedK H ℋ f₀ =
      (embedH H ℋ f₀).adjoint ∘L (sw1 ∘L W ∘L sw2) ∘L embedH H ℋ f₀ := by
    simp [embedK, sw1, sw2, ContinuousLinearMap.adjoint_comp, opTensor_adjoint,
      hilbComm_adjoint, clm_adjoint_one, ContinuousLinearMap.comp_assoc]
  rw [heq]
  exact hslice

private lemma inMultiplier_sliceH_mul (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)) {e₀ : H} (he₀ : ‖e₀‖ = 1)
    {U V : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ}
    (hU : InMultiplier (HilbTensor H K) π U) (hV : InMultiplier (HilbTensor H K) π V) :
    InMultiplier K π ((embedH K ℋ e₀).adjoint ∘L U ∘L V ∘L embedH K ℋ e₀) := by
  have h := inMultiplier_sliceH π he₀ (inMultiplier_mul π hU hV)
  have heq : (embedH K ℋ e₀).adjoint ∘L (U * V) ∘L embedH K ℋ e₀ =
      (embedH K ℋ e₀).adjoint ∘L U ∘L V ∘L embedH K ℋ e₀ := by
    simp only [clm_mul_eq_comp, ContinuousLinearMap.comp_assoc]
  rwa [heq] at h

private lemma inMultiplier_sliceK_mul (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)) {f₀ : K} (hf₀ : ‖f₀‖ = 1)
    {U V : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ}
    (hU : InMultiplier (HilbTensor H K) π U) (hV : InMultiplier (HilbTensor H K) π V) :
    InMultiplier H π ((embedK H ℋ f₀).adjoint ∘L U ∘L V ∘L embedK H ℋ f₀) := by
  have h := inMultiplier_sliceK π hf₀ (inMultiplier_mul π hU hV)
  have heq : (embedK H ℋ f₀).adjoint ∘L (U * V) ∘L embedK H ℋ f₀ =
      (embedK H ℋ f₀).adjoint ∘L U ∘L V ∘L embedK H ℋ f₀ := by
    simp only [clm_mul_eq_comp, ContinuousLinearMap.comp_assoc]
  rwa [heq] at h

/-- Every matrix entry `matrixEntry X x y` of a multiplier `X ∈ M(B₀(E) ⊗_min A)` lies in `range π`. -/
private lemma matrixEntry_mem_range_of_inMultiplier
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    {X : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ} (hX : InMultiplier E π X) (x y : E) :
    ∃ a : A, π a = matrixEntry X x y := by
  by_cases hx : x = 0
  · refine ⟨0, ?_⟩
    subst hx
    have h0 : tensorLeftInsert ℋ (0 : E) = 0 := by
      ext ξ; simp [tensorLeftInsert_apply, pureTensor_zero_left]
    ext ξ
    simp [matrixEntry, h0]
  by_cases hy : y = 0
  · refine ⟨0, ?_⟩
    subst hy
    have h0 : tensorLeftInsert ℋ (0 : E) = 0 := by
      ext ξ; simp [tensorLeftInsert_apply, pureTensor_zero_left]
    ext ξ
    simp [matrixEntry, h0]
  let Px : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ := opTensor (rankOne x x) (π 1)
  let Py : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ := opTensor (rankOne y y) (π 1)
  have hmem : Px * X * Py ∈ compactTensor E π := by
    have h1 := (hX Py (opTensor_rankOne_mem_compactTensor π y y 1)).1
    have h2 := (inMultiplier_opTensor_one π (rankOne x x) (X * Py) h1).1
    have hPx : Px = opTensor (rankOne x x) (1 : ℋ →L[ℂ] ℋ) := by simp [Px]
    rw [hPx, mul_assoc]
    exact h2
  have hclosed : IsClosed ((LinearMap.range π.toLinearMap) : Set (ℋ →L[ℂ] ℋ)) :=
    (NonUnitalStarAlgHom.isometry π hπ).isClosedEmbedding.isClosed_range
  have hΦmem : matrixEntry (Px * X * Py) x y ∈ LinearMap.range π.toLinearMap :=
    compactTensor_map_mem π
      (fun U => matrixEntry U x y)
      (fun U₁ U₂ => by ext ξ; simp [matrixEntry])
      (fun c U => by ext ξ; simp [matrixEntry])
      ((continuous_clm_comp_left _).comp (continuous_clm_comp_right _))
      (LinearMap.range π.toLinearMap) hclosed (fun u v a => by
        rw [matrixEntry_opTensor]
        exact ⟨⟪x, rankOne u v y⟫_ℂ • a, by simp⟩) hmem
  have hΦeq : matrixEntry (Px * X * Py) x y =
      ((‖x‖ : ℂ) ^ 2 * (‖y‖ : ℂ) ^ 2) • matrixEntry X x y := by
    have hPx : Px = tensorLeftInsert ℋ x ∘L (tensorLeftInsert ℋ x).adjoint := by
      simp [Px, tensorLeftInsert_comp_adjoint]
    have hPy : Py = tensorLeftInsert ℋ y ∘L (tensorLeftInsert ℋ y).adjoint := by
      simp [Py, tensorLeftInsert_comp_adjoint]
    change (tensorLeftInsert ℋ x).adjoint ∘L ((Px ∘L X) ∘L Py) ∘L tensorLeftInsert ℋ y = _
    rw [hPx, hPy]
    simp only [ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc (tensorLeftInsert ℋ x).adjoint (tensorLeftInsert ℋ x),
      tensorLeftInsert_adjoint_comp, inner_self_eq_norm_sq_to_K,
      tensorLeftInsert_adjoint_comp, inner_self_eq_norm_sq_to_K]
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, clm_one_comp,
      clm_comp_one, smul_smul, mul_comm]
    rfl
  rw [hΦeq] at hΦmem
  obtain ⟨a, ha⟩ := hΦmem
  have hnz : ((‖x‖ : ℂ) ^ 2 * (‖y‖ : ℂ) ^ 2) ≠ 0 := by
    have hx' : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
    have hy' : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
    exact mul_ne_zero (pow_ne_zero 2 hx') (pow_ne_zero 2 hy')
  refine ⟨((‖x‖ : ℂ) ^ 2 * (‖y‖ : ℂ) ^ 2)⁻¹ • a, ?_⟩
  rw [map_smul, show π a = _ from ha, inv_smul_smul₀ hnz]

end MultiplierAPI

/-! ## Section 4: `IsDeltaImage` — uniqueness, finite projections, multiplicativity, existence -/

section DeltaImageAPI

variable {A ℋ H K E : Type*} [CStarAlgebra A]
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma starAlgHom_continuous {B : Type*} [CStarAlgebra B] (φ : A →⋆ₐ[ℂ] B) :
    Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ 1 (fun a => by
    simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le φ a)

private lemma isDeltaImage_unique
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    {Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)}
    {X : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ}
    {X₁ X₂ : HilbTensor E (HilbTensor ℋ ℋ) →L[ℂ] HilbTensor E (HilbTensor ℋ ℋ)}
    (h₁ : IsDeltaImage π Δ X X₁) (h₂ : IsDeltaImage π Δ X X₂) : X₁ = X₂ := by
  refine (matrixEntry_eq_iff X₁ X₂).mp fun x y => ?_
  obtain ⟨a₁, ha₁, hb₁⟩ := h₁ x y
  obtain ⟨a₂, ha₂, hb₂⟩ := h₂ x y
  have ha : a₁ = a₂ := hπ (ha₁.trans ha₂.symm)
  rw [← hb₁, ← hb₂, ha]

private lemma isDeltaImage_opTensor_one
    (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ))
    (Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ))
    (T : E →L[ℂ] E) :
    IsDeltaImage π Δ (opTensor T (1 : ℋ →L[ℂ] ℋ))
      (opTensor T (1 : HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)) := by
  intro x y
  refine ⟨⟪x, T y⟫_ℂ • (1 : A), ?_, ?_⟩
  · rw [map_smul, map_one, matrixEntry_opTensor]
  · rw [map_smul, map_one, matrixEntry_opTensor]

private lemma isDeltaImage_one
    (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ))
    (Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)) :
    IsDeltaImage π Δ (1 : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ)
      (1 : HilbTensor E (HilbTensor ℋ ℋ) →L[ℂ] HilbTensor E (HilbTensor ℋ ℋ)) := by
  have h := isDeltaImage_opTensor_one π Δ (1 : E →L[ℂ] E)
  rw [opTensor_one, opTensor_one] at h
  exact h

private lemma isDeltaImage_adjoint
    (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ))
    (Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ))
    {X : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ}
    {Xtilde : HilbTensor E (HilbTensor ℋ ℋ) →L[ℂ] HilbTensor E (HilbTensor ℋ ℋ)}
    (hX : IsDeltaImage π Δ X Xtilde) :
    IsDeltaImage π Δ X.adjoint Xtilde.adjoint := by
  intro x y
  obtain ⟨a, ha, hb⟩ := hX y x
  refine ⟨star a, ?_, ?_⟩
  · rw [map_star, show star (π a) = (π a).adjoint from rfl, ha, matrixEntry_adjoint]
  · rw [map_star, show star (Δ a) = (Δ a).adjoint from rfl, hb, matrixEntry_adjoint]

/-- The closed graph `{(π a, Δ a) | a : A}` inside `B(ℋ) × B(ℋ ⊗̂ ℋ)`. -/
private noncomputable def deltaGraph (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ))
    (Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)) :
    Submodule ℂ ((ℋ →L[ℂ] ℋ) × (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)) :=
  LinearMap.range
    ({ toFun := fun a : A => (π a, Δ a)
       map_add' := fun a b => by simp
       map_smul' := fun c a => by simp } :
      A →ₗ[ℂ] (ℋ →L[ℂ] ℋ) × (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ))

private lemma isClosed_deltaGraph
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    (Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)) :
    IsClosed (deltaGraph π Δ : Set ((ℋ →L[ℂ] ℋ) × (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u p hu hp
  have hEx : ∀ n, ∃ a : A, π a = (u n).1 ∧ Δ a = (u n).2 := fun n => by
    obtain ⟨a, ha⟩ := hu n
    exact ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩
  choose a ha₁ ha₂ using hEx
  have hp₁ : Filter.Tendsto (fun n => π (a n)) Filter.atTop (nhds p.1) := by
    simpa only [Function.comp_def, ha₁] using (continuous_fst.tendsto p).comp hp
  have hp₂ : Filter.Tendsto (fun n => Δ (a n)) Filter.atTop (nhds p.2) := by
    simpa only [Function.comp_def, ha₂] using (continuous_snd.tendsto p).comp hp
  have hcauchy_π : CauchySeq (fun n => π (a n)) := hp₁.cauchySeq
  have hiso : Isometry π := NonUnitalStarAlgHom.isometry π hπ
  have hcauchy_a : CauchySeq a := by
    rw [Metric.cauchySeq_iff] at hcauchy_π ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_π ε hε
    exact ⟨N, fun m hm n hn => by simpa only [hiso.dist_eq] using hN m hm n hn⟩
  obtain ⟨a₀, ha₀⟩ := cauchySeq_tendsto_of_complete hcauchy_a
  have h1 : π a₀ = p.1 :=
    tendsto_nhds_unique ((starAlgHom_continuous π).tendsto a₀ |>.comp ha₀) hp₁
  have h2 : Δ a₀ = p.2 :=
    tendsto_nhds_unique ((starAlgHom_continuous Δ).tendsto a₀ |>.comp ha₀) hp₂
  exact ⟨a₀, Prod.ext h1 h2⟩

private lemma continuous_matrixEntry_right (X : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ) (x : E) :
    Continuous (fun y : E => matrixEntry X x y) := by
  refine Metric.continuous_iff.mpr fun y ε hε => ?_
  let C := ‖(tensorLeftInsert ℋ x).adjoint ∘L X‖ + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun y' hy' => ?_⟩
  rw [dist_eq_norm] at hy' ⊢
  have hsub : matrixEntry X x y' - matrixEntry X x y = matrixEntry X x (y' - y) := by
    ext ξ
    simp only [sub_apply, matrixEntry, ContinuousLinearMap.comp_apply,
      tensorLeftInsert_apply]
    rw [← map_sub, ← map_sub]
    have hpt : pureTensor y' ξ - pureTensor y ξ = pureTensor (y' - y) ξ := by
      have := pureTensor_add_left (y' - y) y ξ
      rw [sub_add_cancel] at this
      exact (eq_sub_of_add_eq this.symm).symm
    rw [hpt]
  rw [hsub]
  have hle : ‖matrixEntry X x (y' - y)‖ ≤
      ‖(tensorLeftInsert ℋ x).adjoint ∘L X‖ * ‖y' - y‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
    change ‖((tensorLeftInsert ℋ x).adjoint ∘L X) (pureTensor (y' - y) ξ)‖ ≤ _
    calc ‖((tensorLeftInsert ℋ x).adjoint ∘L X) (pureTensor (y' - y) ξ)‖
        ≤ ‖(tensorLeftInsert ℋ x).adjoint ∘L X‖ * ‖pureTensor (y' - y) ξ‖ :=
          ((tensorLeftInsert ℋ x).adjoint ∘L X).le_opNorm _
      _ = ‖(tensorLeftInsert ℋ x).adjoint ∘L X‖ * (‖y' - y‖ * ‖ξ‖) := by rw [norm_pureTensor]
      _ = ‖(tensorLeftInsert ℋ x).adjoint ∘L X‖ * ‖y' - y‖ * ‖ξ‖ := by ring
  calc ‖matrixEntry X x (y' - y)‖
      ≤ ‖(tensorLeftInsert ℋ x).adjoint ∘L X‖ * ‖y' - y‖ := hle
    _ ≤ C * ‖y' - y‖ := by gcongr; linarith
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hy' hC
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hC)

private lemma continuous_matrixEntry_left (X : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ) (y : E) :
    Continuous (fun x : E => matrixEntry X x y) := by
  have heq : (fun x : E => matrixEntry X x y) =
      (fun U : ℋ →L[ℂ] ℋ => U.adjoint) ∘ (fun x : E => matrixEntry X.adjoint y x) := by
    ext x ξ
    simp [matrixEntry_adjoint]
  rw [heq]
  exact ContinuousLinearMap.adjoint.continuous.comp (continuous_matrixEntry_right X.adjoint y)

private lemma matrixEntry_add_right (X : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ) (x y₁ y₂ : E) :
    matrixEntry X x (y₁ + y₂) = matrixEntry X x y₁ + matrixEntry X x y₂ := by
  ext ξ
  simp [matrixEntry, tensorLeftInsert_apply, pureTensor_add_left]

private lemma matrixEntry_add_left (X : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ) (x₁ x₂ y : E) :
    matrixEntry X (x₁ + x₂) y = matrixEntry X x₁ y + matrixEntry X x₂ y := by
  have h := congrArg ContinuousLinearMap.adjoint (matrixEntry_add_right X.adjoint y x₁ x₂)
  simpa [matrixEntry_adjoint] using h

private lemma matrixEntry_smul_right (X : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ)
    (c : ℂ) (x y : E) :
    matrixEntry X x (c • y) = c • matrixEntry X x y := by
  ext ξ
  simp [matrixEntry, tensorLeftInsert_apply, pureTensor_smul_left]

private lemma matrixEntry_smul_left (X : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ)
    (c : ℂ) (x y : E) :
    matrixEntry X (c • x) y = star c • matrixEntry X x y := by
  have h := congrArg ContinuousLinearMap.adjoint (matrixEntry_smul_right X.adjoint c y x)
  simpa [matrixEntry_adjoint, map_smulₛₗ] using h

private lemma matrixEntry_zero_right (X : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ) (x : E) :
    matrixEntry X x 0 = 0 := by
  ext ξ; simp [matrixEntry, tensorLeftInsert_apply, pureTensor_zero_left]

private lemma matrixEntry_zero_left (X : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ) (y : E) :
    matrixEntry X 0 y = 0 := by
  have h := congrArg ContinuousLinearMap.adjoint (matrixEntry_zero_right X.adjoint y)
  simpa [matrixEntry_adjoint] using h

private lemma matrixEntry_leg23_pure {ℋ' : Type*}
    [NormedAddCommGroup ℋ'] [InnerProductSpace ℂ ℋ'] [CompleteSpace ℋ']
    (Y : HilbTensor K ℋ' →L[ℂ] HilbTensor K ℋ') (h₁ h₂ : H) (k₁ k₂ : K) :
    matrixEntry (leg23 H Y) (pureTensor h₁ k₁) (pureTensor h₂ k₂) =
      ⟪h₁, h₂⟫_ℂ • matrixEntry Y k₁ k₂ := by
  ext ξ
  refine ext_inner_left ℂ fun η => ?_
  rw [smul_apply, inner_smul_right]
  simp only [matrixEntry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    tensorLeftInsert_apply]
  have h1 : leg23 H Y (pureTensor (pureTensor h₂ k₂) ξ) =
      hilbAssocSymm H K ℋ' (opTensor (1 : H →L[ℂ] H) Y (pureTensor h₂ (pureTensor k₂ ξ))) := by
    simp [leg23, hilbAssoc_pureTensor]
  rw [h1, ← ContinuousLinearMap.adjoint_inner_left,
    hilbAssocSymm_adjoint, hilbAssoc_pureTensor]
  have h2 : opTensor (1 : H →L[ℂ] H) Y (pureTensor h₂ (pureTensor k₂ ξ)) =
      pureTensor h₂ (Y (pureTensor k₂ ξ)) := by
    have hcomp : opTensor (1 : H →L[ℂ] H) Y ∘L tensorLeftInsert (HilbTensor K ℋ') h₂ =
        tensorLeftInsert (HilbTensor K ℋ') h₂ ∘L Y :=
      hilbTensor_ext_clm fun k' ξ' => by
        simp [tensorLeftInsert_apply, opTensor_pureTensor]
    have hc := DFunLike.congr_fun hcomp (pureTensor k₂ ξ)
    simp only [ContinuousLinearMap.comp_apply, tensorLeftInsert_apply] at hc
    exact hc
  rw [h2, inner_pureTensor]

private lemma matrixEntry_swap_conj {ℋ' : Type*}
    [NormedAddCommGroup ℋ'] [InnerProductSpace ℂ ℋ'] [CompleteSpace ℋ']
    (W : HilbTensor (HilbTensor K H) ℋ' →L[ℂ] HilbTensor (HilbTensor K H) ℋ')
    (u v : HilbTensor H K) :
    matrixEntry (opTensor (hilbComm K H) (1 : ℋ' →L[ℂ] ℋ') ∘L W ∘L
        opTensor (hilbComm H K) (1 : ℋ' →L[ℂ] ℋ')) u v =
      matrixEntry W (hilbComm H K u) (hilbComm H K v) := by
  ext ξ
  refine ext_inner_left ℂ fun η => ?_
  simp only [matrixEntry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    tensorLeftInsert_apply]
  rw [opTensor_pureTensor, clm_one_apply, ← ContinuousLinearMap.adjoint_inner_left,
    opTensor_adjoint, hilbComm_adjoint, clm_adjoint_one, opTensor_pureTensor, clm_one_apply]

private lemma isDeltaImage_leg23
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    {Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)}
    {Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ}
    {Ytilde : HilbTensor K (HilbTensor ℋ ℋ) →L[ℂ] HilbTensor K (HilbTensor ℋ ℋ)}
    (hY : IsDeltaImage π Δ Y Ytilde) :
    IsDeltaImage π Δ (leg23 H Y) (leg23 H Ytilde) := by
  have hpure : ∀ (h₁ h₂ : H) (k₁ k₂ : K),
      (matrixEntry (leg23 H Y) (pureTensor h₁ k₁) (pureTensor h₂ k₂),
       matrixEntry (leg23 H Ytilde) (pureTensor h₁ k₁) (pureTensor h₂ k₂)) ∈ deltaGraph π Δ := by
    intro h₁ h₂ k₁ k₂
    obtain ⟨a, ha, hb⟩ := hY k₁ k₂
    refine ⟨⟪h₁, h₂⟫_ℂ • a, ?_⟩
    rw [matrixEntry_leg23_pure, matrixEntry_leg23_pure]
    exact Prod.ext (by simp [ha]) (by simp [hb])
  have hright : ∀ (h₁ : H) (k₁ : K) (v : HilbTensor H K),
      (matrixEntry (leg23 H Y) (pureTensor h₁ k₁) v,
       matrixEntry (leg23 H Ytilde) (pureTensor h₁ k₁) v) ∈ deltaGraph π Δ := by
    intro h₁ k₁ v
    have hcont : Continuous (fun w : HilbTensor H K =>
        (matrixEntry (leg23 H Y) (pureTensor h₁ k₁) w,
         matrixEntry (leg23 H Ytilde) (pureTensor h₁ k₁) w)) :=
      (continuous_matrixEntry_right _ _).prodMk (continuous_matrixEntry_right _ _)
    refine hilbTensor_induction_on
      (P := fun w => (matrixEntry (leg23 H Y) (pureTensor h₁ k₁) w,
        matrixEntry (leg23 H Ytilde) (pureTensor h₁ k₁) w) ∈ deltaGraph π Δ) v
      ((isClosed_deltaGraph hπ Δ).preimage hcont) fun t => ?_
    refine TensorProduct.induction_on t ?_ (fun h₂ k₂ => hpure h₁ h₂ k₁ k₂) fun t₁ t₂ h₁' h₂' => ?_
    · rw [toHilbTensor_zero, matrixEntry_zero_right, matrixEntry_zero_right]
      exact (deltaGraph π Δ).zero_mem
    · rw [toHilbTensor_add, matrixEntry_add_right, matrixEntry_add_right]
      exact (deltaGraph π Δ).add_mem h₁' h₂'
  intro u v
  have hcont : Continuous (fun w : HilbTensor H K =>
      (matrixEntry (leg23 H Y) w v, matrixEntry (leg23 H Ytilde) w v)) :=
    (continuous_matrixEntry_left _ _).prodMk (continuous_matrixEntry_left _ _)
  have hmem : (matrixEntry (leg23 H Y) u v, matrixEntry (leg23 H Ytilde) u v) ∈
      deltaGraph π Δ := by
    refine hilbTensor_induction_on
      (P := fun w => (matrixEntry (leg23 H Y) w v, matrixEntry (leg23 H Ytilde) w v) ∈
        deltaGraph π Δ) u
      ((isClosed_deltaGraph hπ Δ).preimage hcont) fun t => ?_
    refine TensorProduct.induction_on t ?_ (fun h₁ k₁ => hright h₁ k₁ v) fun t₁ t₂ h₁' h₂' => ?_
    · rw [toHilbTensor_zero, matrixEntry_zero_left, matrixEntry_zero_left]
      exact (deltaGraph π Δ).zero_mem
    · rw [toHilbTensor_add, matrixEntry_add_left, matrixEntry_add_left]
      exact (deltaGraph π Δ).add_mem h₁' h₂'
  obtain ⟨a, ha⟩ := hmem
  exact ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩

private lemma isDeltaImage_of_leg23 {e₀ : H} (he₀ : ‖e₀‖ = 1)
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)}
    {Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)}
    {Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ}
    {Ytilde : HilbTensor K (HilbTensor ℋ ℋ) →L[ℂ] HilbTensor K (HilbTensor ℋ ℋ)}
    (hY : IsDeltaImage π Δ (leg23 H Y) (leg23 H Ytilde)) :
    IsDeltaImage π Δ Y Ytilde := by
  intro k₁ k₂
  obtain ⟨a, ha, hb⟩ := hY (pureTensor e₀ k₁) (pureTensor e₀ k₂)
  rw [matrixEntry_leg23_pure, inner_self_eq_norm_sq_to_K, he₀] at ha hb
  simp only [one_pow, map_one, one_smul] at ha hb
  exact ⟨a, ha, hb⟩

private lemma isDeltaImage_leg13
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    {Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)}
    {X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ}
    {Xtilde : HilbTensor H (HilbTensor ℋ ℋ) →L[ℂ] HilbTensor H (HilbTensor ℋ ℋ)}
    (hX : IsDeltaImage π Δ X Xtilde) :
    IsDeltaImage π Δ (leg13 K X) (leg13 K Xtilde) := by
  have h23 := isDeltaImage_leg23 (H := K) hπ hX
  intro u v
  obtain ⟨a, ha, hb⟩ := h23 (hilbComm H K u) (hilbComm H K v)
  refine ⟨a, ?_, ?_⟩
  · rw [leg13, matrixEntry_swap_conj]; exact ha
  · rw [leg13, matrixEntry_swap_conj]; exact hb

private lemma isDeltaImage_of_leg13 {f₀ : K} (hf₀ : ‖f₀‖ = 1)
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)}
    {Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)}
    {X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ}
    {Xtilde : HilbTensor H (HilbTensor ℋ ℋ) →L[ℂ] HilbTensor H (HilbTensor ℋ ℋ)}
    (hX : IsDeltaImage π Δ (leg13 K X) (leg13 K Xtilde)) :
    IsDeltaImage π Δ X Xtilde := by
  have h23 : IsDeltaImage π Δ (leg23 K X) (leg23 K Xtilde) := by
    intro u v
    obtain ⟨a, ha, hb⟩ := hX (hilbComm K H u) (hilbComm K H v)
    rw [leg13, matrixEntry_swap_conj] at ha hb
    have hcu : hilbComm H K (hilbComm K H u) = u := by
      rw [← ContinuousLinearMap.comp_apply, hilbComm_comp_hilbComm, clm_one_apply]
    have hcv : hilbComm H K (hilbComm K H v) = v := by
      rw [← ContinuousLinearMap.comp_apply, hilbComm_comp_hilbComm, clm_one_apply]
    rw [hcu, hcv] at ha hb
    exact ⟨a, ha, hb⟩
  exact isDeltaImage_of_leg23 hf₀ h23

/-! ### Finite Hilbert-basis projections and compact-tensor approximation -/

private noncomputable def projF {ι : Type*} (b : HilbertBasis ι ℂ E) (F : Finset ι) :
    E →L[ℂ] E :=
  ∑ i ∈ F, rankOne (b i) (b i)

omit [CompleteSpace E] in
private lemma projF_apply {ι : Type*} (b : HilbertBasis ι ℂ E) (F : Finset ι) (x : E) :
    projF b F x = ∑ i ∈ F, ⟪b i, x⟫_ℂ • b i := by
  simp [projF, rankOne_apply]

private lemma opTensor_finset_sum_left {ι H₁ K₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    (s : Finset ι) (f : ι → H₁ →L[ℂ] H₁) (g : K₁ →L[ℂ] K₁) :
    opTensor (∑ i ∈ s, f i) g = ∑ i ∈ s, opTensor (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [opTensor_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, opTensor_add_left, ih]

private lemma opTensor_finset_sum_right {ι H₁ K₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    (s : Finset ι) (f : H₁ →L[ℂ] H₁) (g : ι → K₁ →L[ℂ] K₁) :
    opTensor f (∑ i ∈ s, g i) = ∑ i ∈ s, opTensor f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [opTensor_zero_right]
  | insert a s ha ih => simp [Finset.sum_insert ha, opTensor_add_right, ih]

private lemma projF_adjoint {ι : Type*} (b : HilbertBasis ι ℂ E) (F : Finset ι) :
    (projF b F).adjoint = projF b F := by
  simp [projF, map_sum, rankOne_adjoint]

omit [CompleteSpace E] in
private lemma projF_mul_self {ι : Type*} (b : HilbertBasis ι ℂ E) (F : Finset ι) :
    projF b F * projF b F = projF b F := by
  classical
  simp only [projF, Finset.sum_mul, Finset.mul_sum, rankOne_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i]
  · rw [orthonormal_iff_ite.mp b.orthonormal i i]; simp
  · intro j _ hji
    rw [orthonormal_iff_ite.mp b.orthonormal j i, if_neg hji, zero_smul]
  · intro hi'; exact (hi' hi).elim

private lemma norm_projF_le_one {ι : Type*} (b : HilbertBasis ι ℂ E) (F : Finset ι) :
    ‖projF b F‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have horth : ⟪projF b F x, x - projF b F x⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, projF_adjoint, map_sub,
      ← mul_apply_eq_comp, projF_mul_self, sub_self, inner_zero_right]
  have hpyth : ‖projF b F x‖ ^ 2 + ‖x - projF b F x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (projF b F x) (x - projF b F x) horth
    rw [add_sub_cancel] at h
    linarith [sq ‖x‖, sq ‖projF b F x‖, sq ‖x - projF b F x‖]
  nlinarith [norm_nonneg (projF b F x), norm_nonneg x, sq_nonneg ‖x - projF b F x‖]

private lemma norm_one_sub_projF_le_one {ι : Type*} (b : HilbertBasis ι ℂ E) (F : Finset ι) :
    ‖(1 : E →L[ℂ] E) - projF b F‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have horth : ⟪projF b F x, x - projF b F x⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, projF_adjoint, map_sub,
      ← mul_apply_eq_comp, projF_mul_self, sub_self, inner_zero_right]
  have hpyth : ‖projF b F x‖ ^ 2 + ‖x - projF b F x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (projF b F x) (x - projF b F x) horth
    rw [add_sub_cancel] at h
    linarith [sq ‖x‖, sq ‖projF b F x‖, sq ‖x - projF b F x‖]
  have hsub : ((1 : E →L[ℂ] E) - projF b F) x = x - projF b F x := rfl
  rw [hsub]
  nlinarith [norm_nonneg (x - projF b F x), norm_nonneg x, sq_nonneg ‖projF b F x‖]

omit [CompleteSpace E] in
private lemma tendsto_projF_apply {ι : Type*} (b : HilbertBasis ι ℂ E) (x : E) :
    Filter.Tendsto (fun F : Finset ι => projF b F x) Filter.atTop (nhds x) := by
  have h := b.hasSum_repr x
  simp only [HasSum, SummationFilter.unconditional_filter, b.repr_apply_apply] at h
  simpa only [projF_apply] using h

private lemma tendsto_opTensor_projF_apply {ι F' : Type*}
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
    (b : HilbertBasis ι ℂ E) (z : HilbTensor E F') :
    Filter.Tendsto (fun F : Finset ι => opTensor (projF b F) (1 : F' →L[ℂ] F') z)
      Filter.atTop (nhds z) := by
  have hbound : ∀ F : Finset ι, ‖opTensor (projF b F) (1 : F' →L[ℂ] F')‖ ≤ 1 := fun F =>
    (norm_opTensor_le _ _).trans
      ((mul_le_mul (norm_projF_le_one b F) (ContinuousLinearMap.norm_id_le)
        (norm_nonneg _) zero_le_one).trans (by norm_num))
  have hclosed : IsClosed {w : HilbTensor E F' |
      Filter.Tendsto (fun F : Finset ι => opTensor (projF b F) (1 : F' →L[ℂ] F') w)
        Filter.atTop (nhds w)} := by
    rw [← isSeqClosed_iff_isClosed]
    intro u w hu hw
    change Filter.Tendsto _ _ _
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hw) (ε / 3) (by positivity))
    have huN := (Metric.tendsto_nhds.mp (hu N)) (ε / 3) (by positivity)
    filter_upwards [huN] with F hF
    rw [dist_eq_norm] at hF ⊢
    have hNw : ‖u N - w‖ < ε / 3 := by simpa [dist_eq_norm] using hN N le_rfl
    have htri : opTensor (projF b F) (1 : F' →L[ℂ] F') w - w =
        opTensor (projF b F) (1 : F' →L[ℂ] F') (w - u N) +
        (opTensor (projF b F) (1 : F' →L[ℂ] F') (u N) - u N) + (u N - w) := by
      rw [map_sub]; abel
    rw [htri]
    calc ‖opTensor (projF b F) (1 : F' →L[ℂ] F') (w - u N) +
            (opTensor (projF b F) (1 : F' →L[ℂ] F') (u N) - u N) + (u N - w)‖
        ≤ ‖opTensor (projF b F) (1 : F' →L[ℂ] F') (w - u N)‖ +
            ‖opTensor (projF b F) (1 : F' →L[ℂ] F') (u N) - u N‖ + ‖u N - w‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 1 * ‖w - u N‖ + ‖opTensor (projF b F) (1 : F' →L[ℂ] F') (u N) - u N‖ + ‖u N - w‖ := by
          gcongr
          exact ((opTensor (projF b F) (1 : F' →L[ℂ] F')).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hbound F) (norm_nonneg _))
      _ = ‖u N - w‖ + ‖opTensor (projF b F) (1 : F' →L[ℂ] F') (u N) - u N‖ + ‖u N - w‖ := by
          rw [one_mul, norm_sub_rev]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  refine hilbTensor_induction_on
    (P := fun w => Filter.Tendsto (fun F : Finset ι => opTensor (projF b F) (1 : F' →L[ℂ] F') w)
      Filter.atTop (nhds w)) z hclosed fun t => ?_
  refine TensorProduct.induction_on t ?_ (fun x ξ => ?_) fun t₁ t₂ h₁ h₂ => ?_
  · rw [toHilbTensor_zero]
    simp only [map_zero]
    exact tendsto_const_nhds
  · rw [toHilbTensor_tmul]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpx := (Metric.tendsto_nhds.mp (tendsto_projF_apply b x)) (ε / (‖ξ‖ + 1)) (by positivity)
    filter_upwards [hpx] with F hF
    rw [dist_eq_norm] at hF ⊢
    rw [opTensor_pureTensor, clm_one_apply]
    have hsub : pureTensor (projF b F x) ξ - pureTensor x ξ = pureTensor (projF b F x - x) ξ := by
      have := pureTensor_add_left (projF b F x - x) x ξ
      rw [sub_add_cancel] at this
      exact (eq_sub_of_add_eq this.symm).symm
    rw [hsub, norm_pureTensor]
    calc ‖projF b F x - x‖ * ‖ξ‖
        ≤ ‖projF b F x - x‖ * (‖ξ‖ + 1) := by gcongr; linarith
      _ < (ε / (‖ξ‖ + 1)) * (‖ξ‖ + 1) := mul_lt_mul_of_pos_right hF (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  · rw [toHilbTensor_add]
    simp only [map_add]
    exact h₁.add h₂

private lemma tendsto_one_sub_projF_mul_compactTensor {ι : Type*}
    (b : HilbertBasis ι ℂ E) (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ))
    {T : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ} (hT : T ∈ compactTensor E π) :
    Filter.Tendsto
      (fun F : Finset ι => ‖((1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1) * T‖)
      Filter.atTop (nhds 0) := by
  have hbound : ∀ F : Finset ι,
      ‖(1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1‖ ≤ 1 := fun F => by
    have heq : (1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1 =
        opTensor ((1 : E →L[ℂ] E) - projF b F) (1 : ℋ →L[ℂ] ℋ) := by
      rw [opTensor_sub_left, opTensor_one]
    rw [heq]
    exact (norm_opTensor_le _ _).trans
      ((mul_le_mul (norm_one_sub_projF_le_one b F) ContinuousLinearMap.norm_id_le
        (norm_nonneg _) zero_le_one).trans (by norm_num))
  let S : Submodule ℂ (HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ) :=
    { carrier := {U | Filter.Tendsto
        (fun F : Finset ι => ‖((1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1) * U‖)
        Filter.atTop (nhds 0)}
      zero_mem' := by simp
      add_mem' := fun {U V} hU hV => by
        refine squeeze_zero (fun _ => norm_nonneg _) (fun F => ?_)
          (by simpa using hU.add hV)
        rw [mul_add]
        exact norm_add_le _ _
      smul_mem' := fun c U hU => by
        refine squeeze_zero (fun _ => norm_nonneg _) (fun F => ?_)
          (by simpa using hU.const_mul ‖c‖)
        rw [mul_smul_comm, norm_smul] }
  have hS_closed : IsClosed (S : Set (HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ)) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u U hu hU
    change Filter.Tendsto _ _ _
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hU) (ε / 2) (by positivity))
    have huN := (Metric.tendsto_nhds.mp (hu N)) (ε / 2) (by positivity)
    filter_upwards [huN] with F hF
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hF ⊢
    have hNU : ‖u N - U‖ < ε / 2 := by simpa [dist_eq_norm] using hN N le_rfl
    have hsplit : ((1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1) * U =
        ((1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1) * (U - u N) +
        ((1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1) * u N := by
      rw [mul_sub, sub_add_cancel]
    rw [hsplit]
    calc ‖((1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1) * (U - u N) +
            ((1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1) * u N‖
        ≤ ‖((1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1) * (U - u N)‖ +
            ‖((1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1) * u N‖ := norm_add_le _ _
      _ ≤ 1 * ‖U - u N‖ + ‖((1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1) * u N‖ := by
          gcongr
          exact (opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (hbound F) (norm_nonneg _))
      _ = ‖u N - U‖ + ‖((1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1) * u N‖ := by
          rw [one_mul, norm_sub_rev]
      _ < ε / 2 + ε / 2 := add_lt_add hNU hF
      _ = ε := by ring
  exact compactTensor_map_mem π id (fun _ _ => rfl) (fun _ _ => rfl) continuous_id
    S hS_closed (fun x y a => by
      change Filter.Tendsto _ _ _
      have hpx : Filter.Tendsto (fun F : Finset ι => ‖x - projF b F x‖) Filter.atTop (nhds 0) := by
        have h1 := (tendsto_projF_apply b x).sub (tendsto_const_nhds (x := x))
        rw [sub_self] at h1
        simpa [norm_sub_rev] using h1.norm
      refine squeeze_zero (fun _ => norm_nonneg _) (fun F => ?_)
        (by simpa using (hpx.mul_const ‖y‖).mul_const ‖π a‖)
      have heq : ((1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1) *
          opTensor (rankOne x y) (π a) =
          opTensor (rankOne (x - projF b F x) y) (π a) := by
        have h1 : (1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1 =
            opTensor ((1 : E →L[ℂ] E) - projF b F) (1 : ℋ →L[ℂ] ℋ) := by
          rw [opTensor_sub_left, opTensor_one]
        rw [h1, ← opTensor_mul, one_mul]
        congr 1
        exact comp_rankOne ((1 : E →L[ℂ] E) - projF b F) x y
      change ‖((1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1) *
          opTensor (rankOne x y) (π a)‖ ≤ _
      rw [heq]
      exact (norm_opTensor_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_rankOne_le _ _) (norm_nonneg _))) hT

private lemma tendsto_compactTensor_mul_one_sub_projF {ι : Type*}
    (b : HilbertBasis ι ℂ E) (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ))
    {T : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ} (hT : T ∈ compactTensor E π) :
    Filter.Tendsto
      (fun F : Finset ι => ‖T * ((1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1)‖)
      Filter.atTop (nhds 0) := by
  have h := tendsto_one_sub_projF_mul_compactTensor b π (compactTensor_adjoint π hT)
  refine h.congr fun F => ?_
  have hadj : (((1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1) * T.adjoint).adjoint =
      T * ((1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1) := by
    rw [show ((1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1) * T.adjoint =
      ((1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1) ∘L T.adjoint from rfl,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, map_sub,
      clm_adjoint_one, opTensor_adjoint, projF_adjoint, clm_adjoint_one]
    rfl
  rw [← hadj, LinearIsometryEquiv.norm_map]

/-- Multiplicativity of `IsDeltaImage` on the multiplier algebra `M(B₀(E) ⊗_min A)`. -/
private lemma isDeltaImage_mul
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    {Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)}
    {X Y : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ}
    {Xtilde Ytilde : HilbTensor E (HilbTensor ℋ ℋ) →L[ℂ] HilbTensor E (HilbTensor ℋ ℋ)}
    (hX : InMultiplier E π X) (hY : InMultiplier E π Y)
    (hXd : IsDeltaImage π Δ X Xtilde) (hYd : IsDeltaImage π Δ Y Ytilde) :
    IsDeltaImage π Δ (X * Y) (Xtilde * Ytilde) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ E
  intro x y
  obtain ⟨a, ha⟩ := matrixEntry_mem_range_of_inMultiplier hπ (inMultiplier_mul π hX hY) x y
  refine ⟨a, ha, ?_⟩
  by_cases hx : x = 0
  · subst hx
    rw [matrixEntry_zero_left] at ha ⊢
    have ha0 : a = 0 := hπ (ha.trans (map_zero π).symm)
    rw [ha0, map_zero]
  choose aX haX₁ haX₂ using fun i : ι => hXd x (b i)
  choose aY haY₁ haY₂ using fun i : ι => hYd (b i) y
  have hTmem : opTensor (rankOne x x) (1 : ℋ →L[ℂ] ℋ) * X ∈ compactTensor E π := by
    have h1 : opTensor (rankOne x x) (1 : ℋ →L[ℂ] ℋ) = opTensor (rankOne x x) (π 1) := by simp
    rw [h1]
    exact (hX _ (opTensor_rankOne_mem_compactTensor π x x 1)).2
  have hTlim := tendsto_compactTensor_mul_one_sub_projF b π hTmem
  have hsum_eq : ∀ F : Finset ι,
      matrixEntry (opTensor (rankOne x x) (1 : ℋ →L[ℂ] ℋ) * X *
          ((1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1) * Y) x y =
        ((‖x‖ : ℂ) ^ 2) •
          (matrixEntry (X * Y) x y - ∑ i ∈ F, matrixEntry X x (b i) * matrixEntry Y (b i) y) := by
    intro F
    have hleft : (tensorLeftInsert ℋ x).adjoint ∘L opTensor (rankOne x x) (1 : ℋ →L[ℂ] ℋ) =
        ((‖x‖ : ℂ) ^ 2) • (tensorLeftInsert ℋ x).adjoint := by
      rw [← tensorLeftInsert_comp_adjoint, ← ContinuousLinearMap.comp_assoc,
        tensorLeftInsert_adjoint_comp, inner_self_eq_norm_sq_to_K, ContinuousLinearMap.smul_comp,
        clm_one_comp]
      simp
    have hproj : opTensor (projF b F) (1 : ℋ →L[ℂ] ℋ) =
        ∑ i ∈ F, tensorLeftInsert ℋ (b i) ∘L (tensorLeftInsert ℋ (b i)).adjoint := by
      rw [projF, opTensor_finset_sum_left]
      exact Finset.sum_congr rfl fun i _ => (tensorLeftInsert_comp_adjoint (b i) (b i)).symm
    ext ξ
    simp only [matrixEntry, ContinuousLinearMap.comp_apply, mul_apply_eq_comp, smul_apply]
    have h1 := DFunLike.congr_fun hleft
      (X (((1 : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ) - opTensor (projF b F) (1 : ℋ →L[ℂ] ℋ))
        (Y (tensorLeftInsert ℋ y ξ))))
    simp only [ContinuousLinearMap.comp_apply, smul_apply] at h1
    rw [h1]
    rw [sub_apply, sub_apply, clm_one_apply, map_sub, map_sub, hproj,
      sum_apply, map_sum, map_sum]
    simp only [sum_apply, mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
  have hnorm_lim : Filter.Tendsto
      (fun F : Finset ι =>
        ‖matrixEntry (X * Y) x y - ∑ i ∈ F, matrixEntry X x (b i) * matrixEntry Y (b i) y‖)
      Filter.atTop (nhds 0) := by
    have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hlim' := (hTlim.mul_const ‖Y‖).mul_const
      (‖(tensorLeftInsert ℋ x).adjoint‖ * ‖tensorLeftInsert ℋ y‖ / ‖x‖ ^ 2)
    rw [zero_mul, zero_mul] at hlim'
    refine squeeze_zero (fun _ => norm_nonneg _) (fun F => ?_) hlim'
    have hsc : ‖((‖x‖ : ℂ) ^ 2) •
        (matrixEntry (X * Y) x y - ∑ i ∈ F, matrixEntry X x (b i) * matrixEntry Y (b i) y)‖ =
        ‖x‖ ^ 2 * ‖matrixEntry (X * Y) x y -
          ∑ i ∈ F, matrixEntry X x (b i) * matrixEntry Y (b i) y‖ := by
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x)]
    have hle : ‖matrixEntry (opTensor (rankOne x x) (1 : ℋ →L[ℂ] ℋ) * X *
          ((1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1) * Y) x y‖ ≤
        ‖(tensorLeftInsert ℋ x).adjoint‖ *
          (‖opTensor (rankOne x x) (1 : ℋ →L[ℂ] ℋ) * X *
            ((1 : HilbTensor E ℋ →L[ℂ] _) - opTensor (projF b F) 1)‖ * ‖Y‖) *
          ‖tensorLeftInsert ℋ y‖ := by
      rw [matrixEntry]
      calc ‖(tensorLeftInsert ℋ x).adjoint ∘L
              (opTensor (rankOne x x) 1 * X * (1 - opTensor (projF b F) 1) * Y) ∘L
              tensorLeftInsert ℋ y‖
          ≤ ‖(tensorLeftInsert ℋ x).adjoint‖ *
              ‖(opTensor (rankOne x x) 1 * X * (1 - opTensor (projF b F) 1) * Y) ∘L
                tensorLeftInsert ℋ y‖ := opNorm_comp_le _ _
        _ ≤ ‖(tensorLeftInsert ℋ x).adjoint‖ *
              (‖opTensor (rankOne x x) 1 * X * (1 - opTensor (projF b F) 1) * Y‖ *
                ‖tensorLeftInsert ℋ y‖) :=
            mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ ‖(tensorLeftInsert ℋ x).adjoint‖ *
              ((‖opTensor (rankOne x x) 1 * X * (1 - opTensor (projF b F) 1)‖ * ‖Y‖) *
                ‖tensorLeftInsert ℋ y‖) := by
            gcongr; exact opNorm_comp_le _ _
        _ = _ := by ring
    rw [hsum_eq F, hsc] at hle
    have hdiv := (le_div_iff₀' hxpos).mpr hle
    calc ‖matrixEntry (X * Y) x y - ∑ i ∈ F, matrixEntry X x (b i) * matrixEntry Y (b i) y‖
        ≤ ‖(tensorLeftInsert ℋ x).adjoint‖ *
            (‖opTensor (rankOne x x) 1 * X * (1 - opTensor (projF b F) 1)‖ * ‖Y‖) *
            ‖tensorLeftInsert ℋ y‖ / ‖x‖ ^ 2 := hdiv
      _ = ‖opTensor (rankOne x x) 1 * X * (1 - opTensor (projF b F) 1)‖ * ‖Y‖ *
            (‖(tensorLeftInsert ℋ x).adjoint‖ * ‖tensorLeftInsert ℋ y‖ / ‖x‖ ^ 2) := by ring
  have ha_tendsto : Filter.Tendsto (fun F : Finset ι => ∑ i ∈ F, aX i * aY i)
      Filter.atTop (nhds a) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := (Metric.tendsto_nhds.mp hnorm_lim) ε hε
    filter_upwards [h1] with F hF
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hF
    rw [dist_eq_norm, ← NonUnitalStarAlgHom.norm_map π hπ, map_sub, map_sum, ha, norm_sub_rev]
    simpa only [map_mul, haX₁, haY₁] using hF
  have hΔ_tendsto : Filter.Tendsto (fun F : Finset ι => ∑ i ∈ F, Δ (aX i) * Δ (aY i))
      Filter.atTop (nhds (Δ a)) := by
    have h := ((starAlgHom_continuous Δ).tendsto a).comp ha_tendsto
    simpa only [Function.comp_def, map_sum, map_mul] using h
  ext ξ
  refine ext_inner_left ℂ fun η => ?_
  have hLHS : Filter.Tendsto
      (fun F : Finset ι => ⟪η, (∑ i ∈ F, matrixEntry Xtilde x (b i) * matrixEntry Ytilde (b i) y) ξ⟫_ℂ)
      Filter.atTop (nhds ⟪η, Δ a ξ⟫_ℂ) := by
    have h1 : Filter.Tendsto
        (fun F : Finset ι => ⟪η, (∑ i ∈ F, Δ (aX i) * Δ (aY i)) ξ⟫_ℂ)
        Filter.atTop (nhds ⟪η, Δ a ξ⟫_ℂ) :=
      ((continuous_const.inner (ContinuousLinearMap.apply ℂ _ ξ).continuous).tendsto (Δ a)).comp hΔ_tendsto
    simpa only [haX₂, haY₂] using h1
  have hRHS : Filter.Tendsto
      (fun F : Finset ι => ⟪η, (∑ i ∈ F, matrixEntry Xtilde x (b i) * matrixEntry Ytilde (b i) y) ξ⟫_ℂ)
      Filter.atTop (nhds ⟪η, matrixEntry (Xtilde * Ytilde) x y ξ⟫_ℂ) := by
    have heq_inner : ∀ F : Finset ι,
        ⟪η, (∑ i ∈ F, matrixEntry Xtilde x (b i) * matrixEntry Ytilde (b i) y) ξ⟫_ℂ =
          ⟪Xtilde.adjoint (pureTensor x η),
            opTensor (projF b F) (1 : HilbTensor ℋ ℋ →L[ℂ] _) (Ytilde (pureTensor y ξ))⟫_ℂ := by
      intro F
      have hproj : opTensor (projF b F) (1 : HilbTensor ℋ ℋ →L[ℂ] _) =
          ∑ i ∈ F, tensorLeftInsert (HilbTensor ℋ ℋ) (b i) ∘L
            (tensorLeftInsert (HilbTensor ℋ ℋ) (b i)).adjoint := by
        rw [projF, opTensor_finset_sum_left]
        exact Finset.sum_congr rfl fun i _ => (tensorLeftInsert_comp_adjoint (b i) (b i)).symm
      rw [hproj, sum_apply, sum_apply, inner_sum, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [matrixEntry, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
        tensorLeftInsert_apply]
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left,
        tensorLeftInsert_apply]
    simp_rw [heq_inner]
    have hlim := (((continuous_const (y := Xtilde.adjoint (pureTensor x η))).inner (𝕜 := ℂ)
        continuous_id).tendsto (Ytilde (pureTensor y ξ))).comp
      (tendsto_opTensor_projF_apply b (Ytilde (pureTensor y ξ)))
    have htarget : ⟪Xtilde.adjoint (pureTensor x η), Ytilde (pureTensor y ξ)⟫_ℂ =
        ⟪η, matrixEntry (Xtilde * Ytilde) x y ξ⟫_ℂ := by
      simp only [matrixEntry, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
        tensorLeftInsert_apply, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_left]
    simpa only [Function.comp_def, id_eq, htarget] using hlim
  exact tendsto_nhds_unique hLHS hRHS

/-- Finite-matrix `CStarMatrix` `*-homomorphism` into `B(E ⊗̂ ℋ')` for an orthonormal basis `b`. -/
private noncomputable def cstarMatrixHom {ι ℋ' : Type*}
    [NormedAddCommGroup ℋ'] [InnerProductSpace ℂ ℋ'] [CompleteSpace ℋ']
    [PartialOrder A] [StarOrderedRing A]
    (b : HilbertBasis ι ℂ E) (ψ : A →⋆ₐ[ℂ] (ℋ' →L[ℂ] ℋ')) (F : Finset ι) :
    CStarMatrix F F A →⋆ₙₐ[ℂ] (HilbTensor E ℋ' →L[ℂ] HilbTensor E ℋ') where
  toFun M := ∑ i : F, ∑ j : F, opTensor (rankOne (b i) (b j)) (ψ (M i j))
  map_zero' := by simp [opTensor_zero_right]
  map_add' M N := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change opTensor (rankOne (b i) (b j)) (ψ (M i j + N i j)) = _
    rw [map_add, opTensor_add_right]
  map_smul' c M := by
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [CStarMatrix.smul_apply, map_smul, opTensor_smul_right]
    rfl
  map_mul' M N := by
    classical
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have h1 : ∀ i j : F,
        opTensor (rankOne (b i) (b j)) (ψ ((M * N) i j)) =
          ∑ k : F, opTensor (rankOne (b i) (b k)) (ψ (M i k)) *
            opTensor (rankOne (b k) (b j)) (ψ (N k j)) := by
      intro i j
      rw [CStarMatrix.mul_apply, map_sum, opTensor_finset_sum_right]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← opTensor_mul, rankOne_mul, orthonormal_iff_ite.mp b.orthonormal k k,
        if_pos rfl, one_smul, map_mul]
    have h2 : (∑ i : F, ∑ k : F, ∑ k' : F, ∑ j : F,
          opTensor (rankOne (b i) (b k)) (ψ (M i k)) *
            opTensor (rankOne (b k') (b j)) (ψ (N k' j))) =
        ∑ i : F, ∑ j : F, ∑ k : F,
          opTensor (rankOne (b i) (b k)) (ψ (M i k)) *
            opTensor (rankOne (b k) (b j)) (ψ (N k j)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc (∑ k : F, ∑ k' : F, ∑ j : F,
              opTensor (rankOne (b i) (b k)) (ψ (M i k)) *
                opTensor (rankOne (b k') (b j)) (ψ (N k' j)))
          = ∑ k : F, ∑ j : F,
              opTensor (rankOne (b i) (b k)) (ψ (M i k)) *
                opTensor (rankOne (b k) (b j)) (ψ (N k j)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single k]
            · intro k' _ hk'
              refine Finset.sum_eq_zero fun j _ => ?_
              rw [← opTensor_mul, rankOne_mul,
                orthonormal_iff_ite.mp b.orthonormal k k',
                if_neg (fun he => hk' (Subtype.ext he.symm)), zero_smul, opTensor_zero_left]
            · intro hk; exact (hk (Finset.mem_univ k)).elim
        _ = ∑ j : F, ∑ k : F,
              opTensor (rankOne (b i) (b k)) (ψ (M i k)) *
                opTensor (rankOne (b k) (b j)) (ψ (N k j)) := Finset.sum_comm
    have hRHS : (∑ i : F, ∑ j : F, opTensor (rankOne (b i) (b j)) (ψ ((M * N) i j))) =
        ∑ i : F, ∑ j : F, ∑ k : F,
          opTensor (rankOne (b i) (b k)) (ψ (M i k)) *
            opTensor (rankOne (b k) (b j)) (ψ (N k j)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j
    rw [hRHS, ← h2]
  map_star' M := by
    change (∑ i : F, ∑ j : F, opTensor (rankOne (b i) (b j)) (ψ (star M i j))) =
      (∑ i : F, ∑ j : F, opTensor (rankOne (b i) (b j)) (ψ (M i j))).adjoint
    rw [map_sum]
    simp only [map_sum, opTensor_adjoint, rankOne_adjoint]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [CStarMatrix.star_apply, map_star]
    rfl

private lemma matrixEntry_finset_sum {α : Type*} (s : Finset α)
    (f : α → HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ) (x y : E) :
    matrixEntry (∑ a ∈ s, f a) x y = ∑ a ∈ s, matrixEntry (f a) x y := by
  ext ξ; simp [matrixEntry]

private lemma cstarMatrixHom_injective {ι : Type*}
    [PartialOrder A] [StarOrderedRing A]
    (b : HilbertBasis ι ℂ E) {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    (F : Finset ι) : Function.Injective (cstarMatrixHom b π F) := by
  classical
  intro M N hMN
  ext i j
  apply hπ
  have hme := congrArg (fun U => matrixEntry U (b i) (b j)) hMN
  have hcalc : ∀ K : CStarMatrix F F A,
      matrixEntry (cstarMatrixHom b π F K) (b i) (b j) = π (K i j) := by
    intro K
    let f : F → F → A := CStarMatrix.ofMatrix.symm K
    have hKeq : cstarMatrixHom b π F K =
        ∑ p : F, ∑ q : F, opTensor (rankOne (b p) (b q)) (π (f p q)) := rfl
    rw [hKeq, matrixEntry_finset_sum]
    simp_rw [matrixEntry_finset_sum, matrixEntry_opTensor, rankOne_apply, inner_smul_right]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [orthonormal_iff_ite.mp b.orthonormal i i, orthonormal_iff_ite.mp b.orthonormal j j]
        simp [f]
      · intro q _ hqj
        rw [orthonormal_iff_ite.mp b.orthonormal q j,
          if_neg (fun he => hqj (Subtype.ext he)), zero_mul, zero_smul]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro p _ hpi
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [orthonormal_iff_ite.mp b.orthonormal i p,
        if_neg (fun he => hpi (Subtype.ext he.symm)), mul_zero, zero_smul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rwa [hcalc M, hcalc N] at hme

private lemma cstarMatrixHom_trunc_eq {ι : Type*}
    [PartialOrder A] [StarOrderedRing A]
    (b : HilbertBasis ι ℂ E) (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ))
    (W : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ)
    (entry : E → E → A) (hentry : ∀ x y : E, π (entry x y) = matrixEntry W x y)
    (F : Finset ι) :
    cstarMatrixHom b π F (CStarMatrix.ofMatrix fun i j => entry (b i) (b j)) =
      opTensor (projF b F) 1 * W * opTensor (projF b F) 1 := by
  refine (matrixEntry_eq_iff _ _).mp fun x y => ?_
  have hLHS : matrixEntry
      (cstarMatrixHom b π F (CStarMatrix.ofMatrix fun i j => entry (b i) (b j))) x y =
      ∑ i ∈ F, ∑ j ∈ F, (⟪x, b i⟫_ℂ * ⟪b j, y⟫_ℂ) • matrixEntry W (b i) (b j) := by
    have heq : cstarMatrixHom b π F (CStarMatrix.ofMatrix fun i j => entry (b i) (b j)) =
        ∑ i : F, ∑ j : F, opTensor (rankOne (b i) (b j)) (π (entry (b i) (b j))) := rfl
    rw [heq, matrixEntry_finset_sum]
    simp_rw [matrixEntry_finset_sum, matrixEntry_opTensor, rankOne_apply, inner_smul_right, hentry]
    rw [Finset.sum_coe_sort F (fun i => ∑ j : F, (⟪b j, y⟫_ℂ * ⟪x, b i⟫_ℂ) • matrixEntry W (b i) (b j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_coe_sort F (fun j => (⟪b j, y⟫_ℂ * ⟪x, b i⟫_ℂ) • matrixEntry W (b i) (b j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  have hRHS : matrixEntry (opTensor (projF b F) 1 * W * opTensor (projF b F) 1) x y =
      ∑ i ∈ F, ∑ j ∈ F, (⟪x, b i⟫_ℂ * ⟪b j, y⟫_ℂ) • matrixEntry W (b i) (b j) := by
    have hproj : opTensor (projF b F) (1 : ℋ →L[ℂ] ℋ) =
        ∑ i ∈ F, tensorLeftInsert ℋ (b i) ∘L (tensorLeftInsert ℋ (b i)).adjoint := by
      rw [projF, opTensor_finset_sum_left]
      exact Finset.sum_congr rfl fun i _ => (tensorLeftInsert_comp_adjoint (b i) (b i)).symm
    ext ξ
    simp only [matrixEntry, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      sum_apply, smul_apply]
    rw [hproj, sum_apply, sum_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ContinuousLinearMap.comp_apply, tensorLeftInsert_apply,
      tensorLeftInsert_adjoint_pureTensor, map_smul, smul_smul, mul_comm]
  rw [hLHS, hRHS]

private lemma exists_isDeltaImage_cauchy_basis {ι : Type*}
    [PartialOrder A] [StarOrderedRing A]
    (b : HilbertBasis ι ℂ E)
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    (Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ))
    {W : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ} (hW : InMultiplier E π W)
    (entry : E → E → A) (hentry : ∀ x y : E, π (entry x y) = matrixEntry W x y)
    (j : ι) (ξ : HilbTensor ℋ ℋ) :
    Cauchy (Filter.map
      (fun F : Finset ι =>
        cstarMatrixHom b Δ F (CStarMatrix.ofMatrix fun i k => entry (b i) (b k))
          (pureTensor (b j) ξ))
      Filter.atTop) := by
  classical
  let WF : Finset ι → (HilbTensor E (HilbTensor ℋ ℋ) →L[ℂ] HilbTensor E (HilbTensor ℋ ℋ)) :=
    fun F => cstarMatrixHom b Δ F (CStarMatrix.ofMatrix fun i k => entry (b i) (b k))
  have hnorm_le : ∀ (F : Finset ι) (M : CStarMatrix F F A),
      ‖cstarMatrixHom b Δ F M‖ ≤ ‖cstarMatrixHom b π F M‖ := fun F M =>
    (NonUnitalStarAlgHom.norm_apply_le (cstarMatrixHom b Δ F) M).trans_eq
      (NonUnitalStarAlgHom.norm_map (cstarMatrixHom b π F) (cstarMatrixHom_injective b hπ F) M).symm
  rw [Metric.cauchy_iff]
  refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
  have hTmem : W * opTensor (rankOne (b j) (b j)) (1 : ℋ →L[ℂ] ℋ) ∈ compactTensor E π := by
    have h1 : opTensor (rankOne (b j) (b j)) (1 : ℋ →L[ℂ] ℋ) =
        opTensor (rankOne (b j) (b j)) (π 1) := by simp
    rw [h1]
    exact (hW _ (opTensor_rankOne_mem_compactTensor π (b j) (b j) 1)).1
  have hlim := tendsto_one_sub_projF_mul_compactTensor b π hTmem
  obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hlim) (ε / (2 * (‖ξ‖ + 1))) (by positivity))
  refine ⟨(fun F : Finset ι => WF F (pureTensor (b j) ξ)) '' {F : Finset ι | F₀ ∪ {j} ⊆ F},
    Filter.mem_map.mpr (Filter.mem_atTop_sets.mpr ⟨F₀ ∪ {j}, fun F hF => ⟨F, hF, rfl⟩⟩), ?_⟩
  rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
  have hj₁ : j ∈ F₁ := hF₁ (Finset.mem_union_right _ (Finset.mem_singleton_self j))
  have hj₂ : j ∈ F₂ := hF₂ (Finset.mem_union_right _ (Finset.mem_singleton_self j))
  let F := F₁ ∪ F₂
  let d : F → F → A := fun i k =>
    if k.1 = j then
      (if i.1 ∈ F₁ then entry (b i) (b j) else 0) -
      (if i.1 ∈ F₂ then entry (b i) (b j) else 0)
    else 0
  let D : CStarMatrix F F A := CStarMatrix.ofMatrix d
  have hΔD : cstarMatrixHom b Δ F D (pureTensor (b j) ξ) =
      WF F₁ (pureTensor (b j) ξ) - WF F₂ (pureTensor (b j) ξ) := by
    have hcalc_WF : ∀ (G : Finset ι) (hjG : j ∈ G),
        WF G (pureTensor (b j) ξ) = ∑ i ∈ G, pureTensor (b i) (Δ (entry (b i) (b j)) ξ) := by
      intro G hjG
      change (∑ i : G, ∑ k : G, opTensor (rankOne (b i) (b k)) (Δ (entry (b i) (b k))))
          (pureTensor (b j) ξ) = _
      simp only [sum_apply, opTensor_pureTensor, rankOne_apply]
      rw [Finset.sum_coe_sort G (fun i => ∑ k : G, pureTensor (⟪b k, b j⟫_ℂ • b i) (Δ (entry (b i) (b k)) ξ))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single ⟨j, hjG⟩]
      · rw [orthonormal_iff_ite.mp b.orthonormal j j, if_pos rfl, one_smul]
      · intro k _ hkj
        rw [orthonormal_iff_ite.mp b.orthonormal k j,
          if_neg (fun he => hkj (Subtype.ext he)), zero_smul, pureTensor_zero_left]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hcalc_WF F₁ hj₁, hcalc_WF F₂ hj₂]
    have hDeq : cstarMatrixHom b Δ F D (pureTensor (b j) ξ) =
        (∑ i : F, ∑ k : F, opTensor (rankOne (b i) (b k)) (Δ (d i k))) (pureTensor (b j) ξ) := rfl
    rw [hDeq]
    simp only [sum_apply, opTensor_pureTensor, rankOne_apply]
    have hjF : j ∈ F := Finset.mem_union_left _ hj₁
    calc (∑ i : F, ∑ k : F, pureTensor (⟪b k, b j⟫_ℂ • b i) (Δ (d i k) ξ))
        = ∑ i : F, pureTensor (b i) (Δ (d i ⟨j, hjF⟩) ξ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single ⟨j, hjF⟩]
          · rw [orthonormal_iff_ite.mp b.orthonormal j j, if_pos rfl, one_smul]
          · intro k _ hkj
            rw [orthonormal_iff_ite.mp b.orthonormal k j,
              if_neg (fun he => hkj (Subtype.ext he)), zero_smul, pureTensor_zero_left]
          · intro h; exact (h (Finset.mem_univ _)).elim
      _ = ∑ i ∈ F, (if i ∈ F₁ then pureTensor (b i) (Δ (entry (b i) (b j)) ξ) else 0) -
          ∑ i ∈ F, (if i ∈ F₂ then pureTensor (b i) (Δ (entry (b i) (b j)) ξ) else 0) := by
          have hsub_pt : ∀ (x : E) (u v : HilbTensor ℋ ℋ),
              pureTensor x (u - v) = pureTensor x u - pureTensor x v := by
            intro x u v
            have := pureTensor_add_right x (u - v) v
            rw [sub_add_cancel] at this
            exact eq_sub_of_add_eq this.symm
          have hstep : (∑ i : F, pureTensor (b i) (Δ (d i ⟨j, hjF⟩) ξ)) =
              ∑ i : F, ((if i.1 ∈ F₁ then pureTensor (b i.1) (Δ (entry (b i.1) (b j)) ξ) else 0) -
                (if i.1 ∈ F₂ then pureTensor (b i.1) (Δ (entry (b i.1) (b j)) ξ) else 0)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [d, if_pos rfl, map_sub, sub_apply, hsub_pt]
            by_cases hi₁ : i.1 ∈ F₁ <;> by_cases hi₂ : i.1 ∈ F₂ <;>
              simp [hi₁, hi₂, pureTensor_zero_right]
          rw [hstep, Finset.sum_sub_distrib,
            Finset.sum_coe_sort F (fun i => if i ∈ F₁ then pureTensor (b i) (Δ (entry (b i) (b j)) ξ) else 0),
            Finset.sum_coe_sort F (fun i => if i ∈ F₂ then pureTensor (b i) (Δ (entry (b i) (b j)) ξ) else 0)]
      _ = (∑ i ∈ F₁, pureTensor (b i) (Δ (entry (b i) (b j)) ξ)) -
          (∑ i ∈ F₂, pureTensor (b i) (Δ (entry (b i) (b j)) ξ)) := by
          rw [← Finset.sum_filter, ← Finset.sum_filter,
            Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr Finset.subset_union_left,
            Finset.inter_eq_right.mpr Finset.subset_union_right]
  have hπD : cstarMatrixHom b π F D =
      opTensor (projF b F₁ - projF b F₂) 1 * W * opTensor (rankOne (b j) (b j)) 1 := by
    refine (matrixEntry_eq_iff _ _).mp fun x y => ?_
    have hjF : j ∈ F := Finset.mem_union_left _ hj₁
    have hLHS : matrixEntry (cstarMatrixHom b π F D) x y =
        (∑ i ∈ F₁, (⟪x, b i⟫_ℂ * ⟪b j, y⟫_ℂ) • matrixEntry W (b i) (b j)) -
        (∑ i ∈ F₂, (⟪x, b i⟫_ℂ * ⟪b j, y⟫_ℂ) • matrixEntry W (b i) (b j)) := by
      have hDeq : cstarMatrixHom b π F D =
          ∑ i : F, ∑ k : F, opTensor (rankOne (b i) (b k)) (π (d i k)) := rfl
      rw [hDeq, matrixEntry_finset_sum]
      simp_rw [matrixEntry_finset_sum, matrixEntry_opTensor, rankOne_apply, inner_smul_right]
      have hcol : ∀ i : F,
          (∑ k : F, (⟪b k, y⟫_ℂ * ⟪x, b i⟫_ℂ) • π (d i k)) =
            (⟪x, b i⟫_ℂ * ⟪b j, y⟫_ℂ) •
              ((if i.1 ∈ F₁ then matrixEntry W (b i) (b j) else 0) -
               (if i.1 ∈ F₂ then matrixEntry W (b i) (b j) else 0)) := by
        intro i
        rw [Finset.sum_eq_single ⟨j, hjF⟩]
        · simp only [d, if_pos rfl, map_sub, mul_comm (⟪b j, y⟫_ℂ)]
          by_cases hi₁ : i.1 ∈ F₁ <;> by_cases hi₂ : i.1 ∈ F₂ <;> simp [hi₁, hi₂, hentry]
        · intro k _ hkj
          have hne : k.1 ≠ j := fun he => hkj (Subtype.ext he)
          simp [d, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hcol, smul_sub, Finset.sum_sub_distrib]
      rw [Finset.sum_coe_sort F (fun i => (⟪x, b i⟫_ℂ * ⟪b j, y⟫_ℂ) •
            (if i ∈ F₁ then matrixEntry W (b i) (b j) else 0)),
          Finset.sum_coe_sort F (fun i => (⟪x, b i⟫_ℂ * ⟪b j, y⟫_ℂ) •
            (if i ∈ F₂ then matrixEntry W (b i) (b j) else 0))]
      congr 1
      · have hfilt : (∑ i ∈ F, (⟪x, b i⟫_ℂ * ⟪b j, y⟫_ℂ) •
            (if i ∈ F₁ then matrixEntry W (b i) (b j) else 0)) =
            ∑ i ∈ F, if i ∈ F₁ then (⟪x, b i⟫_ℂ * ⟪b j, y⟫_ℂ) • matrixEntry W (b i) (b j) else 0 :=
          Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
        rw [hfilt, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr Finset.subset_union_left]
      · have hfilt : (∑ i ∈ F, (⟪x, b i⟫_ℂ * ⟪b j, y⟫_ℂ) •
            (if i ∈ F₂ then matrixEntry W (b i) (b j) else 0)) =
            ∑ i ∈ F, if i ∈ F₂ then (⟪x, b i⟫_ℂ * ⟪b j, y⟫_ℂ) • matrixEntry W (b i) (b j) else 0 :=
          Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
        rw [hfilt, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr Finset.subset_union_right]
    have hRHS_part : ∀ G : Finset ι,
        matrixEntry (opTensor (projF b G) 1 * W * opTensor (rankOne (b j) (b j)) 1) x y =
          ∑ i ∈ G, (⟪x, b i⟫_ℂ * ⟪b j, y⟫_ℂ) • matrixEntry W (b i) (b j) := by
      intro G
      have hproj : opTensor (projF b G) (1 : ℋ →L[ℂ] ℋ) =
          ∑ i ∈ G, tensorLeftInsert ℋ (b i) ∘L (tensorLeftInsert ℋ (b i)).adjoint := by
        rw [projF, opTensor_finset_sum_left]
        exact Finset.sum_congr rfl fun i _ => (tensorLeftInsert_comp_adjoint (b i) (b i)).symm
      ext ζ
      simp only [matrixEntry, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
        sum_apply, smul_apply]
      rw [hproj, ← tensorLeftInsert_comp_adjoint (b j) (b j), sum_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ContinuousLinearMap.comp_apply, tensorLeftInsert_apply,
        tensorLeftInsert_adjoint_pureTensor, map_smul, smul_smul, mul_comm]
    rw [opTensor_sub_left, sub_mul, sub_mul]
    have hsub_me : ∀ U V : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ,
        matrixEntry (U - V) x y = matrixEntry U x y - matrixEntry V x y := by
      intro U V; ext ζ; simp [matrixEntry]
    rw [hsub_me, hRHS_part F₁, hRHS_part F₂, hLHS]
  have hnormD : ‖cstarMatrixHom b π F D‖ < ε / (‖ξ‖ + 1) := by
    have hrewrite : opTensor (projF b F₁ - projF b F₂) (1 : ℋ →L[ℂ] ℋ) * W *
        opTensor (rankOne (b j) (b j)) 1 =
        ((1 - opTensor (projF b F₂) 1) * (W * opTensor (rankOne (b j) (b j)) 1)) -
        ((1 - opTensor (projF b F₁) 1) * (W * opTensor (rankOne (b j) (b j)) 1)) := by
      rw [opTensor_sub_left]
      simp only [sub_mul, one_mul, mul_assoc]
      abel
    rw [hπD, hrewrite]
    have h1 := hF₀ F₁ (Finset.subset_union_left.trans hF₁)
    have h2 := hF₀ F₂ (Finset.subset_union_left.trans hF₂)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1 h2
    calc ‖((1 - opTensor (projF b F₂) 1) * (W * opTensor (rankOne (b j) (b j)) 1)) -
            ((1 - opTensor (projF b F₁) 1) * (W * opTensor (rankOne (b j) (b j)) 1))‖
        ≤ ‖(1 - opTensor (projF b F₂) 1) * (W * opTensor (rankOne (b j) (b j)) 1)‖ +
          ‖(1 - opTensor (projF b F₁) 1) * (W * opTensor (rankOne (b j) (b j)) 1)‖ :=
          norm_sub_le _ _
      _ < ε / (2 * (‖ξ‖ + 1)) + ε / (2 * (‖ξ‖ + 1)) := add_lt_add h2 h1
      _ = ε / (‖ξ‖ + 1) := by field_simp; ring
  rw [dist_eq_norm, ← hΔD]
  have hbj : ‖b j‖ = 1 := b.orthonormal.1 j
  calc ‖cstarMatrixHom b Δ F D (pureTensor (b j) ξ)‖
      ≤ ‖cstarMatrixHom b Δ F D‖ * ‖pureTensor (b j) ξ‖ := (cstarMatrixHom b Δ F D).le_opNorm _
    _ ≤ ‖cstarMatrixHom b π F D‖ * (‖b j‖ * ‖ξ‖) := by
        rw [norm_pureTensor]
        exact mul_le_mul_of_nonneg_right (hnorm_le F D) (by positivity)
    _ = ‖cstarMatrixHom b π F D‖ * ‖ξ‖ := by rw [hbj, one_mul]
    _ ≤ ‖cstarMatrixHom b π F D‖ * (‖ξ‖ + 1) := by gcongr; linarith
    _ < (ε / (‖ξ‖ + 1)) * (‖ξ‖ + 1) := mul_lt_mul_of_pos_right hnormD (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

omit [CompleteSpace ℋ] [CompleteSpace E] in
private lemma exists_isDeltaImage_cauchy_all {ι : Type*}
    (b : HilbertBasis ι ℂ E)
    (WF : Finset ι → (HilbTensor E (HilbTensor ℋ ℋ) →L[ℂ] HilbTensor E (HilbTensor ℋ ℋ)))
    (C : ℝ) (hC : 0 ≤ C) (hWF_bound : ∀ F : Finset ι, ‖WF F‖ ≤ C)
    (hCauchy_basis : ∀ (j : ι) (ξ : HilbTensor ℋ ℋ),
      Cauchy (Filter.map (fun F : Finset ι => WF F (pureTensor (b j) ξ)) Filter.atTop))
    (z : HilbTensor E (HilbTensor ℋ ℋ)) :
    Cauchy (Filter.map (fun F : Finset ι => WF F z) Filter.atTop) := by
  classical
  let CSub : Submodule ℂ (HilbTensor E (HilbTensor ℋ ℋ)) :=
    { carrier := {z | Cauchy (Filter.map (fun F : Finset ι => WF F z) Filter.atTop)}
      zero_mem' := by
        change Cauchy (Filter.map (fun F : Finset ι => WF F 0) Filter.atTop)
        simp only [map_zero]
        exact cauchy_pure.mono (Filter.map_const.le)
      add_mem' := fun {z₁ z₂} h₁ h₂ => by
        change Cauchy _ at h₁ h₂ ⊢
        rw [Metric.cauchy_iff] at h₁ h₂ ⊢
        refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
        obtain ⟨s₁, hs₁, hd₁⟩ := h₁.2 (ε / 2) (by positivity)
        obtain ⟨s₂, hs₂, hd₂⟩ := h₂.2 (ε / 2) (by positivity)
        obtain ⟨F₁, hF₁⟩ := Filter.mem_atTop_sets.mp (Filter.mem_map.mp hs₁)
        obtain ⟨F₂, hF₂⟩ := Filter.mem_atTop_sets.mp (Filter.mem_map.mp hs₂)
        refine ⟨(fun F => WF F (z₁ + z₂)) '' {F | F₁ ∪ F₂ ⊆ F},
          Filter.mem_map.mpr (Filter.mem_atTop_sets.mpr ⟨F₁ ∪ F₂, fun F hF => ⟨F, hF, rfl⟩⟩), ?_⟩
        rintro _ ⟨G₁, hG₁, rfl⟩ _ ⟨G₂, hG₂, rfl⟩
        dsimp only
        rw [map_add, map_add, dist_eq_norm]
        have h1 := hd₁ _ (hF₁ G₁ (Finset.subset_union_left.trans hG₁)) _
          (hF₁ G₂ (Finset.subset_union_left.trans hG₂))
        have h2 := hd₂ _ (hF₂ G₁ (Finset.subset_union_right.trans hG₁)) _
          (hF₂ G₂ (Finset.subset_union_right.trans hG₂))
        rw [dist_eq_norm] at h1 h2
        calc ‖WF G₁ z₁ + WF G₁ z₂ - (WF G₂ z₁ + WF G₂ z₂)‖
            = ‖(WF G₁ z₁ - WF G₂ z₁) + (WF G₁ z₂ - WF G₂ z₂)‖ := by abel_nf
          _ ≤ ‖WF G₁ z₁ - WF G₂ z₁‖ + ‖WF G₁ z₂ - WF G₂ z₂‖ := norm_add_le _ _
          _ < ε / 2 + ε / 2 := add_lt_add h1 h2
          _ = ε := by ring
      smul_mem' := fun c z hz => by
        change Cauchy _ at hz ⊢
        rw [Metric.cauchy_iff] at hz ⊢
        refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
        obtain ⟨s, hs, hd⟩ := hz.2 (ε / (‖c‖ + 1)) (by positivity)
        obtain ⟨F₀, hF₀⟩ := Filter.mem_atTop_sets.mp (Filter.mem_map.mp hs)
        refine ⟨(fun F => WF F (c • z)) '' {F | F₀ ⊆ F},
          Filter.mem_map.mpr (Filter.mem_atTop_sets.mpr ⟨F₀, fun F hF => ⟨F, hF, rfl⟩⟩), ?_⟩
        rintro _ ⟨G₁, hG₁, rfl⟩ _ ⟨G₂, hG₂, rfl⟩
        dsimp only
        rw [map_smul, map_smul, dist_eq_norm, ← smul_sub, norm_smul]
        have h1 := hd _ (hF₀ G₁ hG₁) _ (hF₀ G₂ hG₂)
        rw [dist_eq_norm] at h1
        calc ‖c‖ * ‖WF G₁ z - WF G₂ z‖
            ≤ (‖c‖ + 1) * ‖WF G₁ z - WF G₂ z‖ := by gcongr; linarith
          _ < (‖c‖ + 1) * (ε / (‖c‖ + 1)) := mul_lt_mul_of_pos_left h1 (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity) }
  have hCSub_closed : IsClosed (CSub : Set (HilbTensor E (HilbTensor ℋ ℋ))) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u z hu hz
    change Cauchy _
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
    let M := C + 1
    have hM : 0 < M := by positivity
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((Metric.tendsto_nhds.mp hz) (ε / (3 * M)) (by positivity))
    have huN := (Metric.cauchy_iff.mp (hu N)).2 (ε / 3) (by positivity)
    obtain ⟨s, hs, hd⟩ := huN
    obtain ⟨F₀, hF₀⟩ := Filter.mem_atTop_sets.mp (Filter.mem_map.mp hs)
    refine ⟨(fun F => WF F z) '' {F | F₀ ⊆ F},
      Filter.mem_map.mpr (Filter.mem_atTop_sets.mpr ⟨F₀, fun F hF => ⟨F, hF, rfl⟩⟩), ?_⟩
    rintro _ ⟨G₁, hG₁, rfl⟩ _ ⟨G₂, hG₂, rfl⟩
    have hNz : ‖u N - z‖ < ε / (3 * M) := by simpa [dist_eq_norm] using hN N le_rfl
    have h12 : ‖WF G₁ (u N) - WF G₂ (u N)‖ < ε / 3 := by
      simpa [dist_eq_norm] using hd _ (hF₀ G₁ hG₁) _ (hF₀ G₂ hG₂)
    rw [dist_eq_norm]
    have htri : WF G₁ z - WF G₂ z =
        WF G₁ (z - u N) + (WF G₁ (u N) - WF G₂ (u N)) + WF G₂ (u N - z) := by
      rw [map_sub, map_sub]; abel
    rw [htri]
    have hb₁ : ‖WF G₁ (z - u N)‖ < ε / 3 := by
      calc ‖WF G₁ (z - u N)‖ ≤ ‖WF G₁‖ * ‖z - u N‖ := (WF G₁).le_opNorm _
        _ ≤ M * ‖u N - z‖ := by
            rw [norm_sub_rev]
            exact mul_le_mul_of_nonneg_right ((hWF_bound G₁).trans (by linarith)) (norm_nonneg _)
        _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hNz hM
        _ = ε / 3 := by field_simp
    have hb₂ : ‖WF G₂ (u N - z)‖ < ε / 3 := by
      calc ‖WF G₂ (u N - z)‖ ≤ ‖WF G₂‖ * ‖u N - z‖ := (WF G₂).le_opNorm _
        _ ≤ M * ‖u N - z‖ :=
            mul_le_mul_of_nonneg_right ((hWF_bound G₂).trans (by linarith)) (norm_nonneg _)
        _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hNz hM
        _ = ε / 3 := by field_simp
    calc ‖WF G₁ (z - u N) + (WF G₁ (u N) - WF G₂ (u N)) + WF G₂ (u N - z)‖
        ≤ ‖WF G₁ (z - u N)‖ + ‖WF G₁ (u N) - WF G₂ (u N)‖ + ‖WF G₂ (u N - z)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  refine hilbTensor_induction_on (P := fun w => w ∈ CSub) z hCSub_closed fun t => ?_
  refine TensorProduct.induction_on t ?_ (fun x ξ => ?_) fun t₁ t₂ h₁ h₂ => ?_
  · rw [toHilbTensor_zero]; exact CSub.zero_mem
  · rw [toHilbTensor_tmul]
    have hmem_span : ∀ x' ∈ Submodule.span ℂ (Set.range b), pureTensor x' ξ ∈ CSub := by
      intro x' hx'
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx'
      · rintro _ ⟨j, rfl⟩; exact hCauchy_basis j ξ
      · rw [pureTensor_zero_left]; exact CSub.zero_mem
      · intro u v _ _ hu hv; rw [pureTensor_add_left]; exact CSub.add_mem hu hv
      · intro c u _ hu; rw [pureTensor_smul_left]; exact CSub.smul_mem c hu
    have hcl : x ∈ (Submodule.span ℂ (Set.range b)).topologicalClosure := by
      rw [b.dense_span]; trivial
    have hcont : Continuous (fun y : E => pureTensor y ξ) :=
      (tensorRightInsert E ξ).continuous
    exact closure_minimal hmem_span (hCSub_closed.preimage hcont) hcl
  · rw [toHilbTensor_add]; exact CSub.add_mem h₁ h₂

/-- Every multiplier `W ∈ M(B₀(E) ⊗_min A)` admits a `(id ⊗ Δ)`-image `W̃ ∈ B(E ⊗̂ (ℋ ⊗̂ ℋ))`. -/
private lemma exists_isDeltaImage
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    (Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ))
    {W : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ} (hW : InMultiplier E π W) :
    ∃ Wtilde : HilbTensor E (HilbTensor ℋ ℋ) →L[ℂ] HilbTensor E (HilbTensor ℋ ℋ),
      IsDeltaImage π Δ W Wtilde := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  classical
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ E
  choose entry hentry using fun x y : E => matrixEntry_mem_range_of_inMultiplier hπ hW x y
  let WF : Finset ι → (HilbTensor E (HilbTensor ℋ ℋ) →L[ℂ] HilbTensor E (HilbTensor ℋ ℋ)) :=
    fun F => cstarMatrixHom b Δ F (CStarMatrix.ofMatrix fun i j => entry (b i) (b j))
  have hWF_bound : ∀ F : Finset ι, ‖WF F‖ ≤ ‖W‖ := fun F => by
    let MF : CStarMatrix F F A := CStarMatrix.ofMatrix fun i j => entry (b i) (b j)
    have hnorm : ‖cstarMatrixHom b Δ F MF‖ ≤ ‖cstarMatrixHom b π F MF‖ :=
      (NonUnitalStarAlgHom.norm_apply_le (cstarMatrixHom b Δ F) MF).trans_eq
        (NonUnitalStarAlgHom.norm_map (cstarMatrixHom b π F)
          (cstarMatrixHom_injective b hπ F) MF).symm
    calc ‖WF F‖ ≤ ‖cstarMatrixHom b π F MF‖ := hnorm
      _ = ‖opTensor (projF b F) 1 * W * opTensor (projF b F) 1‖ := by
          rw [cstarMatrixHom_trunc_eq b π W entry hentry F]
      _ ≤ ‖opTensor (projF b F) (1 : ℋ →L[ℂ] ℋ) * W‖ *
            ‖opTensor (projF b F) (1 : ℋ →L[ℂ] ℋ)‖ := opNorm_comp_le _ _
      _ ≤ (‖opTensor (projF b F) (1 : ℋ →L[ℂ] ℋ)‖ * ‖W‖) *
            ‖opTensor (projF b F) (1 : ℋ →L[ℂ] ℋ)‖ := by
          gcongr; exact opNorm_comp_le _ _
      _ ≤ (1 * ‖W‖) * 1 := by
          have hp : ‖opTensor (projF b F) (1 : ℋ →L[ℂ] ℋ)‖ ≤ 1 :=
            (norm_opTensor_le _ _).trans
              ((mul_le_mul (norm_projF_le_one b F) ContinuousLinearMap.norm_id_le
                (norm_nonneg _) zero_le_one).trans (by norm_num))
          gcongr
      _ = ‖W‖ := by ring
  have hCauchy_all : ∀ z : HilbTensor E (HilbTensor ℋ ℋ),
      Cauchy (Filter.map (fun F : Finset ι => WF F z) Filter.atTop) :=
    exists_isDeltaImage_cauchy_all b WF ‖W‖ (norm_nonneg W) hWF_bound
      (fun j ξ => exists_isDeltaImage_cauchy_basis b hπ Δ hW entry hentry j ξ)
  -- Define W̃ as the strong limit of WF F
  have hlim_ex : ∀ z : HilbTensor E (HilbTensor ℋ ℋ),
      ∃ w, Filter.Tendsto (fun F : Finset ι => WF F z) Filter.atTop (nhds w) :=
    fun z => CompleteSpace.complete (hCauchy_all z)
  choose Wfun hWfun using hlim_ex
  let Wlin : HilbTensor E (HilbTensor ℋ ℋ) →ₗ[ℂ] HilbTensor E (HilbTensor ℋ ℋ) :=
    { toFun := Wfun
      map_add' := fun z₁ z₂ =>
        tendsto_nhds_unique (hWfun (z₁ + z₂)) (by
          simpa only [map_add] using (hWfun z₁).add (hWfun z₂))
      map_smul' := fun c z =>
        tendsto_nhds_unique (hWfun (c • z)) (by
          simpa only [map_smul, RingHom.id_apply] using (hWfun z).const_smul c) }
  let Wtilde : HilbTensor E (HilbTensor ℋ ℋ) →L[ℂ] HilbTensor E (HilbTensor ℋ ℋ) :=
    Wlin.mkContinuous ‖W‖ fun z =>
      le_of_tendsto (hWfun z).norm (Filter.Eventually.of_forall fun F =>
        ((WF F).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hWF_bound F) (norm_nonneg z)))
  refine ⟨Wtilde, ?_⟩
  -- Verify matrixEntry Wtilde (b i) (b j) = Δ (entry (b i) (b j)), then extend to all (x, y)
  have hbasis_entry : ∀ i j : ι, matrixEntry Wtilde (b i) (b j) = Δ (entry (b i) (b j)) := by
    intro i j
    ext ξ
    refine ext_inner_left ℂ fun η => ?_
    have h1 : Filter.Tendsto
        (fun F : Finset ι => ⟪pureTensor (b i) η, WF F (pureTensor (b j) ξ)⟫_ℂ)
        Filter.atTop (nhds ⟪pureTensor (b i) η, Wtilde (pureTensor (b j) ξ)⟫_ℂ) :=
      ((continuous_const.inner continuous_id).tendsto _).comp (hWfun (pureTensor (b j) ξ))
    have h2 : Filter.Tendsto
        (fun F : Finset ι => ⟪pureTensor (b i) η, WF F (pureTensor (b j) ξ)⟫_ℂ)
        Filter.atTop (nhds ⟪η, Δ (entry (b i) (b j)) ξ⟫_ℂ) := by
      refine tendsto_const_nhds.congr' ?_
      refine Filter.eventually_atTop.mpr ⟨{i, j}, fun F hF => ?_⟩
      have hi : i ∈ F := hF (Finset.mem_insert_self i {j})
      have hj : j ∈ F := hF (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      change ⟪η, Δ (entry (b i) (b j)) ξ⟫_ℂ =
        ⟪pureTensor (b i) η,
          (∑ p : F, ∑ q : F, opTensor (rankOne (b p) (b q)) (Δ (entry (b p) (b q))))
            (pureTensor (b j) ξ)⟫_ℂ
      simp only [sum_apply, opTensor_pureTensor, rankOne_apply, inner_sum]
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · rw [orthonormal_iff_ite.mp b.orthonormal j j, if_pos rfl, one_smul,
            inner_pureTensor, orthonormal_iff_ite.mp b.orthonormal i i, if_pos rfl, one_mul]
        · intro q _ hqj
          rw [orthonormal_iff_ite.mp b.orthonormal q j,
            if_neg (fun he => hqj (Subtype.ext he)), zero_smul, pureTensor_zero_left,
            inner_zero_right]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro p _ hpi
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [pureTensor_smul_left, inner_smul_right, inner_pureTensor,
          orthonormal_iff_ite.mp b.orthonormal i p,
          if_neg (fun he => hpi (Subtype.ext he.symm)), zero_mul, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h3 := tendsto_nhds_unique h1 h2
    simpa [matrixEntry, ContinuousLinearMap.adjoint_inner_right, tensorLeftInsert_apply] using h3
  have hbasis_graph : ∀ i j : ι,
      (matrixEntry W (b i) (b j), matrixEntry Wtilde (b i) (b j)) ∈ deltaGraph π Δ := fun i j =>
    ⟨entry (b i) (b j), Prod.ext (hentry (b i) (b j)) (hbasis_entry i j).symm⟩
  have hright_graph : ∀ (i : ι) (y : E),
      (matrixEntry W (b i) y, matrixEntry Wtilde (b i) y) ∈ deltaGraph π Δ := by
    intro i y
    have hmem_span : ∀ y' ∈ Submodule.span ℂ (Set.range b),
        (matrixEntry W (b i) y', matrixEntry Wtilde (b i) y') ∈ deltaGraph π Δ := by
      intro y' hy'
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy'
      · rintro _ ⟨j, rfl⟩; exact hbasis_graph i j
      · rw [matrixEntry_zero_right, matrixEntry_zero_right]; exact (deltaGraph π Δ).zero_mem
      · intro u v _ _ hu hv
        rw [matrixEntry_add_right, matrixEntry_add_right]; exact (deltaGraph π Δ).add_mem hu hv
      · intro c u _ hu
        rw [matrixEntry_smul_right, matrixEntry_smul_right, ← Prod.smul_mk]
        exact (deltaGraph π Δ).smul_mem c hu
    have hcl : y ∈ (Submodule.span ℂ (Set.range b)).topologicalClosure := by
      rw [b.dense_span]; trivial
    have hcont : Continuous (fun w : E => (matrixEntry W (b i) w, matrixEntry Wtilde (b i) w)) :=
      (continuous_matrixEntry_right _ _).prodMk (continuous_matrixEntry_right _ _)
    exact closure_minimal hmem_span ((isClosed_deltaGraph hπ Δ).preimage hcont) hcl
  intro x y
  have hmem_span : ∀ x' ∈ Submodule.span ℂ (Set.range b),
      (matrixEntry W x' y, matrixEntry Wtilde x' y) ∈ deltaGraph π Δ := by
    intro x' hx'
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx'
    · rintro _ ⟨i, rfl⟩; exact hright_graph i y
    · rw [matrixEntry_zero_left, matrixEntry_zero_left]; exact (deltaGraph π Δ).zero_mem
    · intro u v _ _ hu hv
      rw [matrixEntry_add_left, matrixEntry_add_left]; exact (deltaGraph π Δ).add_mem hu hv
    · intro c u _ hu
      rw [matrixEntry_smul_left, matrixEntry_smul_left, ← Prod.smul_mk]
      exact (deltaGraph π Δ).smul_mem (star c) hu
  have hcl : x ∈ (Submodule.span ℂ (Set.range b)).topologicalClosure := by
    rw [b.dense_span]; trivial
  have hcont : Continuous (fun w : E => (matrixEntry W w y, matrixEntry Wtilde w y)) :=
    (continuous_matrixEntry_left _ _).prodMk (continuous_matrixEntry_left _ _)
  obtain ⟨a, ha⟩ := closure_minimal hmem_span ((isClosed_deltaGraph hπ Δ).preimage hcont) hcl
  exact ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩

private lemma isDeltaImage_inv
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    {Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)}
    {Z Z' : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ}
    (hZ : InMultiplier E π Z) (hZ' : InMultiplier E π Z')
    (hZZ' : Z * Z' = 1) (hZ'Z : Z' * Z = 1)
    (hZd : IsDeltaImage π Δ Z (rep12 Z * rep13 Z)) :
    IsDeltaImage π Δ Z' (rep13 Z' * rep12 Z') := by
  obtain ⟨W, hW⟩ := exists_isDeltaImage hπ Δ hZ'
  have hmul : IsDeltaImage π Δ (Z * Z') ((rep12 Z * rep13 Z) * W) :=
    isDeltaImage_mul hπ hZ hZ' hZd hW
  rw [hZZ'] at hmul
  have heq : (rep12 Z * rep13 Z) * W = 1 := isDeltaImage_unique hπ hmul (isDeltaImage_one π Δ)
  have hW_eq : W = rep13 Z' * rep12 Z' := by
    have h1 := congrArg (fun U => (rep13 Z' * rep12 Z') * U) heq
    simp only [mul_one, ← mul_assoc] at h1
    have h2 : rep13 Z' * rep12 Z' * rep12 Z * rep13 Z = 1 := by
      rw [mul_assoc (rep13 Z') (rep12 Z') (rep12 Z), ← rep12_mul, hZ'Z, rep12_one, mul_one,
        ← rep13_mul, hZ'Z, rep13_one]
    rw [h2, one_mul] at h1
    exact h1
  rwa [hW_eq] at hW

end DeltaImageAPI

/-! ## Section 5: Proof of all five parts of `OMA.S_mo_409294.main` -/

section MainProof

variable {A ℋ : Type u} [CStarAlgebra A]
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma isRep_tensorProd
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    {Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)}
    {X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ}
    {Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ}
    (hX : IsRep π Δ X) (hY : IsRep π Δ Y) :
    IsRep π Δ (tensorProdRep X Y) := by
  obtain ⟨hXm, ⟨X', hX'm, hXX', hX'X⟩, hXd⟩ := hX
  obtain ⟨hYm, ⟨Y', hY'm, hYY', hY'Y⟩, hYd⟩ := hY
  have h13m : InMultiplier (HilbTensor H K) π (leg13 K X) := inMultiplier_leg13 π hXm
  have h23m : InMultiplier (HilbTensor H K) π (leg23 H Y) := inMultiplier_leg23 π hYm
  refine ⟨inMultiplier_mul π h13m h23m, ⟨leg23 H Y' * leg13 K X',
    inMultiplier_mul π (inMultiplier_leg23 π hY'm) (inMultiplier_leg13 π hX'm), ?_, ?_⟩, ?_⟩
  · rw [tensorProdRep, mul_assoc, ← mul_assoc (leg23 H Y) (leg23 H Y'), ← leg23_mul, hYY',
      leg23_one, one_mul, ← leg13_mul, hXX', leg13_one]
  · rw [tensorProdRep, mul_assoc, ← mul_assoc (leg13 K X') (leg13 K X), ← leg13_mul, hX'X,
      leg13_one, one_mul, ← leg23_mul, hY'Y, leg23_one]
  · have h13d : IsDeltaImage π Δ (leg13 K X) (rep12 (leg13 K X) * rep13 (leg13 K X)) := by
      have h := isDeltaImage_leg13 (K := K) hπ hXd
      rwa [leg13_mul, leg13_rep12, leg13_rep13] at h
    have h23d : IsDeltaImage π Δ (leg23 H Y) (rep12 (leg23 H Y) * rep13 (leg23 H Y)) := by
      have h := isDeltaImage_leg23 (H := H) hπ hYd
      rwa [leg23_mul, leg23_rep12, leg23_rep13] at h
    have hprod := isDeltaImage_mul hπ h13m h23m h13d h23d
    have hrew : (rep12 (leg13 K X) * rep13 (leg13 K X)) *
        (rep12 (leg23 H Y) * rep13 (leg23 H Y)) =
        rep12 (tensorProdRep X Y) * rep13 (tensorProdRep X Y) := by
      rw [tensorProdRep, rep12_mul, rep13_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (rep13 (leg13 K X)) (rep12 (leg23 H Y)),
        (commute_rep12_leg23_rep13_leg13 X Y).symm.eq, mul_assoc]
    rwa [hrew] at hprod

private lemma isUnitaryRep_tensorProd
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    {Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)}
    {X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ}
    {Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ}
    (hX : IsUnitaryRep π Δ X) (hY : IsUnitaryRep π Δ Y) :
    IsUnitaryRep π Δ (tensorProdRep X Y) := by
  have hXr : IsRep π Δ X := ⟨hX.1, ⟨X.adjoint, inMultiplier_adjoint π hX.1, hX.2.2.1, hX.2.1⟩, hX.2.2.2⟩
  have hYr : IsRep π Δ Y := ⟨hY.1, ⟨Y.adjoint, inMultiplier_adjoint π hY.1, hY.2.2.1, hY.2.1⟩, hY.2.2.2⟩
  have hZr := isRep_tensorProd hπ hXr hYr
  refine ⟨hZr.1, ?_, ?_, hZr.2.2⟩
  · have hadj : (tensorProdRep X Y).adjoint = leg23 H Y.adjoint * leg13 K X.adjoint := by
      change (leg13 K X ∘L leg23 H Y).adjoint = _
      rw [ContinuousLinearMap.adjoint_comp, leg13_adjoint, leg23_adjoint]
      rfl
    rw [hadj, tensorProdRep, mul_assoc, ← mul_assoc (leg13 K X.adjoint) (leg13 K X), ← leg13_mul,
      hX.2.1, leg13_one, one_mul, ← leg23_mul, hY.2.1, leg23_one]
  · have hadj : (tensorProdRep X Y).adjoint = leg23 H Y.adjoint * leg13 K X.adjoint := by
      change (leg13 K X ∘L leg23 H Y).adjoint = _
      rw [ContinuousLinearMap.adjoint_comp, leg13_adjoint, leg23_adjoint]
      rfl
    rw [hadj, tensorProdRep, mul_assoc, ← mul_assoc (leg23 H Y) (leg23 H Y.adjoint), ← leg23_mul,
      hY.2.2.1, leg23_one, one_mul, ← leg13_mul, hX.2.2.1, leg13_one]

/-- From `Z = X ⊠ Y` with `Z` and `X` representations and `Y` invertible in `M(B₀(K) ⊗_min A)`,
automatically `IsDeltaImage π Δ Y (rep12 Y * rep13 Y)`. -/
private lemma isDeltaImage_right_factor
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    {Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)}
    {e₀ : H} (he₀ : ‖e₀‖ = 1)
    {Z : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ}
    {X X' : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ}
    {Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ}
    (hZ : IsRep π Δ Z) (hX : IsRep π Δ X) (hX'm : InMultiplier H π X')
    (hXX' : X * X' = 1) (hX'X : X' * X = 1) (hYm : InMultiplier K π Y)
    (hZeq : Z = tensorProdRep X Y) :
    IsDeltaImage π Δ Y (rep12 Y * rep13 Y) := by
  have h13m : InMultiplier (HilbTensor H K) π (leg13 K X) := inMultiplier_leg13 π hX.1
  have h13'm : InMultiplier (HilbTensor H K) π (leg13 K X') := inMultiplier_leg13 π hX'm
  have h23m : InMultiplier (HilbTensor H K) π (leg23 H Y) := inMultiplier_leg23 π hYm
  have h13d : IsDeltaImage π Δ (leg13 K X) (rep12 (leg13 K X) * rep13 (leg13 K X)) := by
    have h := isDeltaImage_leg13 (K := K) hπ hX.2.2
    rwa [leg13_mul, leg13_rep12, leg13_rep13] at h
  have h13'd : IsDeltaImage π Δ (leg13 K X') (rep13 (leg13 K X') * rep12 (leg13 K X')) :=
    isDeltaImage_inv hπ h13m h13'm (by rw [← leg13_mul, hXX', leg13_one])
      (by rw [← leg13_mul, hX'X, leg13_one]) h13d
  have hY23_eq : leg23 H Y = leg13 K X' * Z := by
    rw [hZeq, tensorProdRep, ← mul_assoc, ← leg13_mul, hX'X, leg13_one, one_mul]
  have h23d : IsDeltaImage π Δ (leg23 H Y)
      ((rep13 (leg13 K X') * rep12 (leg13 K X')) * (rep12 Z * rep13 Z)) := by
    rw [hY23_eq]
    exact isDeltaImage_mul hπ h13'm hZ.1 h13'd hZ.2.2
  have hsimp : (rep13 (leg13 K X') * rep12 (leg13 K X')) * (rep12 Z * rep13 Z) =
      leg23 H (rep12 Y * rep13 Y) := by
    rw [hZeq, tensorProdRep, rep12_mul, rep13_mul, leg23_mul, leg23_rep12, leg23_rep13]
    calc (rep13 (leg13 K X') * rep12 (leg13 K X')) *
            ((rep12 (leg13 K X) * rep12 (leg23 H Y)) * (rep13 (leg13 K X) * rep13 (leg23 H Y)))
        = rep13 (leg13 K X') * ((rep12 (leg13 K X') * rep12 (leg13 K X)) *
            ((rep12 (leg23 H Y) * rep13 (leg13 K X)) * rep13 (leg23 H Y))) := by
          simp only [mul_assoc]
      _ = rep13 (leg13 K X') * (1 * ((rep13 (leg13 K X) * rep12 (leg23 H Y)) * rep13 (leg23 H Y))) := by
          rw [← rep12_mul, ← leg13_mul, hX'X, leg13_one, rep12_one,
            (commute_rep12_leg23_rep13_leg13 X Y).eq]
      _ = (rep13 (leg13 K X') * rep13 (leg13 K X)) * (rep12 (leg23 H Y) * rep13 (leg23 H Y)) := by
          rw [one_mul]; simp only [mul_assoc]
      _ = rep12 (leg23 H Y) * rep13 (leg23 H Y) := by
          rw [← rep13_mul, ← leg13_mul, hX'X, leg13_one, rep13_one, one_mul]
  rw [hsimp] at h23d
  exact isDeltaImage_of_leg23 he₀ h23d

/-- Symmetrically, from `Z = X ⊠ Y` with `Z` and `Y` representations and `X` in `M(B₀(H) ⊗_min A)`,
automatically `IsDeltaImage π Δ X (rep12 X * rep13 X)`. -/
private lemma isDeltaImage_left_factor
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    {Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)}
    {f₀ : K} (hf₀ : ‖f₀‖ = 1)
    {Z : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ}
    {X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ}
    {Y Y' : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ}
    (hZ : IsRep π Δ Z) (hY : IsRep π Δ Y) (hY'm : InMultiplier K π Y')
    (hYY' : Y * Y' = 1) (hY'Y : Y' * Y = 1) (_hXm : InMultiplier H π X)
    (hZeq : Z = tensorProdRep X Y) :
    IsDeltaImage π Δ X (rep12 X * rep13 X) := by
  have h23m : InMultiplier (HilbTensor H K) π (leg23 H Y) := inMultiplier_leg23 π hY.1
  have h23'm : InMultiplier (HilbTensor H K) π (leg23 H Y') := inMultiplier_leg23 π hY'm
  have h23d : IsDeltaImage π Δ (leg23 H Y) (rep12 (leg23 H Y) * rep13 (leg23 H Y)) := by
    have h := isDeltaImage_leg23 (H := H) hπ hY.2.2
    rwa [leg23_mul, leg23_rep12, leg23_rep13] at h
  have h23'd : IsDeltaImage π Δ (leg23 H Y') (rep13 (leg23 H Y') * rep12 (leg23 H Y')) :=
    isDeltaImage_inv hπ h23m h23'm (by rw [← leg23_mul, hYY', leg23_one])
      (by rw [← leg23_mul, hY'Y, leg23_one]) h23d
  have hX13_eq : leg13 K X = Z * leg23 H Y' := by
    rw [hZeq, tensorProdRep, mul_assoc, ← leg23_mul, hYY', leg23_one, mul_one]
  have h13d : IsDeltaImage π Δ (leg13 K X)
      ((rep12 Z * rep13 Z) * (rep13 (leg23 H Y') * rep12 (leg23 H Y'))) := by
    rw [hX13_eq]
    exact isDeltaImage_mul hπ hZ.1 h23'm hZ.2.2 h23'd
  have hsimp : (rep12 Z * rep13 Z) * (rep13 (leg23 H Y') * rep12 (leg23 H Y')) =
      leg13 K (rep12 X * rep13 X) := by
    rw [hZeq, tensorProdRep, rep12_mul, rep13_mul, leg13_mul, leg13_rep12, leg13_rep13]
    calc ((rep12 (leg13 K X) * rep12 (leg23 H Y)) * (rep13 (leg13 K X) * rep13 (leg23 H Y))) *
            (rep13 (leg23 H Y') * rep12 (leg23 H Y'))
        = rep12 (leg13 K X) * (rep12 (leg23 H Y) * rep13 (leg13 K X)) *
            (rep13 (leg23 H Y) * rep13 (leg23 H Y')) * rep12 (leg23 H Y') := by
          simp only [mul_assoc]
      _ = rep12 (leg13 K X) * (rep13 (leg13 K X) * rep12 (leg23 H Y)) * 1 * rep12 (leg23 H Y') := by
          rw [(commute_rep12_leg23_rep13_leg13 X Y).eq, ← rep13_mul, ← leg23_mul, hYY',
            leg23_one, rep13_one]
      _ = (rep12 (leg13 K X) * rep13 (leg13 K X)) * (rep12 (leg23 H Y) * rep12 (leg23 H Y')) := by
          rw [mul_one]; simp only [mul_assoc]
      _ = rep12 (leg13 K X) * rep13 (leg13 K X) := by
          rw [← rep12_mul, ← leg23_mul, hYY', leg23_one, rep12_one, mul_one]
  rw [hsimp] at h13d
  exact isDeltaImage_of_leg13 hf₀ h13d

/-- Part 2 (invertible): candidate left factor `X` characterization & reconstruction. -/
private lemma part2_invertible
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    {Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)}
    {e₀ : H} (he₀ : ‖e₀‖ = 1)
    {Z Z' : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ}
    {X X' : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ}
    (hZ : IsRep π Δ Z) (hZ'm : InMultiplier (HilbTensor H K) π Z')
    (hZZ' : Z * Z' = 1) (hZ'Z : Z' * Z = 1)
    (hX : IsRep π Δ X) (hX'm : InMultiplier H π X')
    (hXX' : X * X' = 1) (hX'X : X' * X = 1) :
    ((∃ Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ,
        IsRep π Δ Y ∧ Z = tensorProdRep X Y) ↔
      ∀ h : H, Z * opTensor (colRankOneH K e₀ h) 1 =
        leg13 K X * opTensor (colRankOneH K e₀ h) 1 * leg13 K X' * Z) ∧
    ((∃ Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ,
        IsRep π Δ Y ∧ Z = tensorProdRep X Y) ↔
      ∀ T : H →L[ℂ] H,
        Z * opTensor (opTensor T (1 : K →L[ℂ] K)) 1 * Z' =
          leg13 K X * opTensor (opTensor T (1 : K →L[ℂ] K)) 1 * leg13 K X') ∧
    ((∀ h : H, Z * opTensor (colRankOneH K e₀ h) 1 =
        leg13 K X * opTensor (colRankOneH K e₀ h) 1 * leg13 K X' * Z) →
      let Y := (embedH K ℋ e₀).adjoint ∘L leg13 K X' ∘L Z ∘L embedH K ℋ e₀
      IsRep π Δ Y ∧ Z = tensorProdRep X Y ∧
        ∀ Y₁ : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ,
          Z = tensorProdRep X Y₁ → Y₁ = Y) := by
  have h13inv1 : leg13 K X * leg13 K X' = 1 := by rw [← leg13_mul, hXX', leg13_one]
  have h13inv2 : leg13 K X' * leg13 K X = 1 := by rw [← leg13_mul, hX'X, leg13_one]
  have hrecon :
      (∀ h : H, Z * opTensor (colRankOneH K e₀ h) 1 =
        leg13 K X * opTensor (colRankOneH K e₀ h) 1 * leg13 K X' * Z) →
      let Y := (embedH K ℋ e₀).adjoint ∘L leg13 K X' ∘L Z ∘L embedH K ℋ e₀
      IsRep π Δ Y ∧ Z = tensorProdRep X Y ∧
        ∀ Y₁ : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ,
          Z = tensorProdRep X Y₁ → Y₁ = Y := by
    intro hcol
    dsimp only
    let Y := (embedH K ℋ e₀).adjoint ∘L leg13 K X' ∘L Z ∘L embedH K ℋ e₀
    let Y' := (embedH K ℋ e₀).adjoint ∘L Z' ∘L leg13 K X ∘L embedH K ℋ e₀
    have hcommV : ∀ h : H, Commute (leg13 K X' * Z) (opTensor (colRankOneH K e₀ h) 1) := by
      intro h
      change (leg13 K X' * Z) * opTensor (colRankOneH K e₀ h) 1 =
        opTensor (colRankOneH K e₀ h) 1 * (leg13 K X' * Z)
      rw [mul_assoc, hcol h, ← mul_assoc, ← mul_assoc, ← mul_assoc, h13inv2, one_mul, mul_assoc]
    have hVeq : leg13 K X' * Z = leg23 H Y := eq_leg23_of_commute_colRankOneH he₀ (leg13 K X' * Z) hcommV
    have hcommV' : ∀ h : H, Commute (Z' * leg13 K X) (opTensor (colRankOneH K e₀ h) 1) := by
      intro h
      have hVV' : (leg13 K X' * Z) * (Z' * leg13 K X) = 1 := by
        rw [mul_assoc, ← mul_assoc Z Z', hZZ', one_mul, h13inv2]
      have hV'V : (Z' * leg13 K X) * (leg13 K X' * Z) = 1 := by
        rw [mul_assoc, ← mul_assoc (leg13 K X) (leg13 K X'), h13inv1, one_mul, hZ'Z]
      change (Z' * leg13 K X) * opTensor (colRankOneH K e₀ h) 1 =
        opTensor (colRankOneH K e₀ h) 1 * (Z' * leg13 K X)
      calc (Z' * leg13 K X) * opTensor (colRankOneH K e₀ h) 1
          = (Z' * leg13 K X) * (opTensor (colRankOneH K e₀ h) 1 *
              ((leg13 K X' * Z) * (Z' * leg13 K X))) := by rw [hVV', mul_one]
        _ = (Z' * leg13 K X) * ((leg13 K X' * Z) * opTensor (colRankOneH K e₀ h) 1) *
              (Z' * leg13 K X) := by
            rw [← mul_assoc (opTensor (colRankOneH K e₀ h) 1), ← (hcommV h).eq]; simp only [mul_assoc]
        _ = opTensor (colRankOneH K e₀ h) 1 * (Z' * leg13 K X) := by
            rw [← mul_assoc (Z' * leg13 K X) (leg13 K X' * Z), hV'V, one_mul]
    have hV'eq : Z' * leg13 K X = leg23 H Y' := eq_leg23_of_commute_colRankOneH he₀ (Z' * leg13 K X) hcommV'
    have hZeq : Z = tensorProdRep X Y := by
      rw [tensorProdRep, ← hVeq, ← mul_assoc, h13inv1, one_mul]
    have hYm : InMultiplier K π Y :=
      inMultiplier_sliceH_mul π he₀ (inMultiplier_leg13 π hX'm) hZ.1
    have hY'm : InMultiplier K π Y' :=
      inMultiplier_sliceH_mul π he₀ hZ'm (inMultiplier_leg13 π hX.1)
    have hYY' : Y * Y' = 1 := leg23_injective he₀ (by
      rw [leg23_mul, ← hVeq, ← hV'eq, leg23_one, mul_assoc, ← mul_assoc Z Z', hZZ', one_mul, h13inv2])
    have hY'Y : Y' * Y = 1 := leg23_injective he₀ (by
      rw [leg23_mul, ← hV'eq, ← hVeq, leg23_one, mul_assoc, ← mul_assoc (leg13 K X) (leg13 K X'),
        h13inv1, one_mul, hZ'Z])
    have hYd : IsDeltaImage π Δ Y (rep12 Y * rep13 Y) :=
      isDeltaImage_right_factor hπ he₀ hZ hX hX'm hXX' hX'X hYm hZeq
    refine ⟨⟨hYm, ⟨Y', hY'm, hYY', hY'Y⟩, hYd⟩, hZeq, fun Y₁ hY₁ => ?_⟩
    exact leg23_injective he₀ (by
      rw [← hVeq, hY₁, tensorProdRep, ← mul_assoc, h13inv2, one_mul])
  have h13_to_adj :
      (∃ Y, IsRep π Δ Y ∧ Z = tensorProdRep X Y) →
      ∀ T : H →L[ℂ] H,
        Z * opTensor (opTensor T (1 : K →L[ℂ] K)) 1 * Z' =
          leg13 K X * opTensor (opTensor T (1 : K →L[ℂ] K)) 1 * leg13 K X' := by
    rintro ⟨Y, ⟨_, ⟨Y', _, hYY', hY'Y⟩, _⟩, rfl⟩ T
    have hZ'_eq : Z' = leg23 H Y' * leg13 K X' := by
      have h1 : tensorProdRep X Y * (leg23 H Y' * leg13 K X') = 1 := by
        rw [tensorProdRep, mul_assoc, ← mul_assoc (leg23 H Y) (leg23 H Y'), ← leg23_mul, hYY',
          leg23_one, one_mul, h13inv1]
      calc Z' = Z' * 1 := (mul_one _).symm
        _ = Z' * (tensorProdRep X Y * (leg23 H Y' * leg13 K X')) := by rw [h1]
        _ = (Z' * tensorProdRep X Y) * (leg23 H Y' * leg13 K X') := (mul_assoc _ _ _).symm
        _ = leg23 H Y' * leg13 K X' := by rw [hZ'Z, one_mul]
    rw [hZ'_eq, tensorProdRep]
    calc (leg13 K X * leg23 H Y) * opTensor (opTensor T (1 : K →L[ℂ] K)) 1 *
            (leg23 H Y' * leg13 K X')
        = leg13 K X * ((leg23 H Y * opTensor (opTensor T (1 : K →L[ℂ] K)) 1) * leg23 H Y') *
            leg13 K X' := by simp only [mul_assoc]
      _ = leg13 K X * (opTensor (opTensor T (1 : K →L[ℂ] K)) 1 * (leg23 H Y * leg23 H Y')) *
            leg13 K X' := by
          rw [(leg23_commute_opTensor_left Y T).eq]; simp only [mul_assoc]
      _ = leg13 K X * opTensor (opTensor T (1 : K →L[ℂ] K)) 1 * leg13 K X' := by
          rw [← leg23_mul, hYY', leg23_one, mul_one]
  have hadj_to_col :
      (∀ T : H →L[ℂ] H,
        Z * opTensor (opTensor T (1 : K →L[ℂ] K)) 1 * Z' =
          leg13 K X * opTensor (opTensor T (1 : K →L[ℂ] K)) 1 * leg13 K X') →
      ∀ h : H, Z * opTensor (colRankOneH K e₀ h) 1 =
        leg13 K X * opTensor (colRankOneH K e₀ h) 1 * leg13 K X' * Z := by
    intro hadj h
    have h1 := congrArg (· * Z) (hadj (rankOne h e₀))
    simp only [mul_assoc, hZ'Z, mul_one] at h1
    exact h1
  refine ⟨⟨fun h => hadj_to_col (h13_to_adj h), fun h => ⟨_, (hrecon h).1, (hrecon h).2.1⟩⟩,
    ⟨h13_to_adj, fun h => ⟨_, (hrecon (hadj_to_col h)).1, (hrecon (hadj_to_col h)).2.1⟩⟩,
    hrecon⟩

/-- Part 3 (invertible): symmetric candidate right factor `Y` characterization & reconstruction. -/
private lemma part3_invertible
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    {Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)}
    {f₀ : K} (hf₀ : ‖f₀‖ = 1)
    {Z Z' : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ}
    {Y Y' : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ}
    (hZ : IsRep π Δ Z) (hZ'm : InMultiplier (HilbTensor H K) π Z')
    (hZZ' : Z * Z' = 1) (hZ'Z : Z' * Z = 1)
    (hY : IsRep π Δ Y) (hY'm : InMultiplier K π Y')
    (hYY' : Y * Y' = 1) (hY'Y : Y' * Y = 1) :
    ((∃ X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
        IsRep π Δ X ∧ Z = tensorProdRep X Y) ↔
      ∀ k : K, opTensor (colRankOneK H f₀ k) 1 * Z =
        Z * leg23 H Y' * opTensor (colRankOneK H f₀ k) 1 * leg23 H Y) ∧
    ((∃ X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
        IsRep π Δ X ∧ Z = tensorProdRep X Y) ↔
      ∀ S : K →L[ℂ] K,
        Z' * opTensor (opTensor (1 : H →L[ℂ] H) S) 1 * Z =
          leg23 H Y' * opTensor (opTensor (1 : H →L[ℂ] H) S) 1 * leg23 H Y) ∧
    ((∀ k : K, opTensor (colRankOneK H f₀ k) 1 * Z =
        Z * leg23 H Y' * opTensor (colRankOneK H f₀ k) 1 * leg23 H Y) →
      let X := (embedK H ℋ f₀).adjoint ∘L Z ∘L leg23 H Y' ∘L embedK H ℋ f₀
      IsRep π Δ X ∧ Z = tensorProdRep X Y ∧
        ∀ X₁ : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
          Z = tensorProdRep X₁ Y → X₁ = X) := by
  have h23inv1 : leg23 H Y * leg23 H Y' = 1 := by rw [← leg23_mul, hYY', leg23_one]
  have h23inv2 : leg23 H Y' * leg23 H Y = 1 := by rw [← leg23_mul, hY'Y, leg23_one]
  have hrecon :
      (∀ k : K, opTensor (colRankOneK H f₀ k) 1 * Z =
        Z * leg23 H Y' * opTensor (colRankOneK H f₀ k) 1 * leg23 H Y) →
      let X := (embedK H ℋ f₀).adjoint ∘L Z ∘L leg23 H Y' ∘L embedK H ℋ f₀
      IsRep π Δ X ∧ Z = tensorProdRep X Y ∧
        ∀ X₁ : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
          Z = tensorProdRep X₁ Y → X₁ = X := by
    intro hcol
    dsimp only
    let X := (embedK H ℋ f₀).adjoint ∘L Z ∘L leg23 H Y' ∘L embedK H ℋ f₀
    let X' := (embedK H ℋ f₀).adjoint ∘L leg23 H Y ∘L Z' ∘L embedK H ℋ f₀
    have hcommU : ∀ k : K, Commute (Z * leg23 H Y') (opTensor (colRankOneK H f₀ k) 1) := by
      intro k
      change (Z * leg23 H Y') * opTensor (colRankOneK H f₀ k) 1 =
        opTensor (colRankOneK H f₀ k) 1 * (Z * leg23 H Y')
      have h1 := congrArg (· * leg23 H Y') (hcol k)
      simp only [mul_assoc, h23inv1, mul_one] at h1
      exact h1.symm
    have hUeq : Z * leg23 H Y' = leg13 K X := eq_leg13_of_commute_colRankOneK hf₀ (Z * leg23 H Y') hcommU
    have hcommU' : ∀ k : K, Commute (leg23 H Y * Z') (opTensor (colRankOneK H f₀ k) 1) := by
      intro k
      have hUU' : (Z * leg23 H Y') * (leg23 H Y * Z') = 1 := by
        rw [mul_assoc, ← mul_assoc (leg23 H Y') (leg23 H Y), h23inv2, one_mul, hZZ']
      have hU'U : (leg23 H Y * Z') * (Z * leg23 H Y') = 1 := by
        rw [mul_assoc, ← mul_assoc Z' Z, hZ'Z, one_mul, h23inv1]
      change (leg23 H Y * Z') * opTensor (colRankOneK H f₀ k) 1 =
        opTensor (colRankOneK H f₀ k) 1 * (leg23 H Y * Z')
      calc (leg23 H Y * Z') * opTensor (colRankOneK H f₀ k) 1
          = (leg23 H Y * Z') * (opTensor (colRankOneK H f₀ k) 1 *
              ((Z * leg23 H Y') * (leg23 H Y * Z'))) := by rw [hUU', mul_one]
        _ = (leg23 H Y * Z') * ((Z * leg23 H Y') * opTensor (colRankOneK H f₀ k) 1) *
              (leg23 H Y * Z') := by
            rw [← mul_assoc (opTensor (colRankOneK H f₀ k) 1), ← (hcommU k).eq]; simp only [mul_assoc]
        _ = opTensor (colRankOneK H f₀ k) 1 * (leg23 H Y * Z') := by
            rw [← mul_assoc (leg23 H Y * Z') (Z * leg23 H Y'), hU'U, one_mul]
    have hU'eq : leg23 H Y * Z' = leg13 K X' := eq_leg13_of_commute_colRankOneK hf₀ (leg23 H Y * Z') hcommU'
    have hZeq : Z = tensorProdRep X Y := by
      rw [tensorProdRep, ← hUeq, mul_assoc, h23inv2, mul_one]
    have hXm : InMultiplier H π X :=
      inMultiplier_sliceK_mul π hf₀ hZ.1 (inMultiplier_leg23 π hY'm)
    have hX'm : InMultiplier H π X' :=
      inMultiplier_sliceK_mul π hf₀ (inMultiplier_leg23 π hY.1) hZ'm
    have hXX' : X * X' = 1 := leg13_injective hf₀ (by
      rw [leg13_mul, ← hUeq, ← hU'eq, leg13_one, mul_assoc, ← mul_assoc (leg23 H Y') (leg23 H Y),
        h23inv2, one_mul, hZZ'])
    have hX'X : X' * X = 1 := leg13_injective hf₀ (by
      rw [leg13_mul, ← hU'eq, ← hUeq, leg13_one, mul_assoc, ← mul_assoc Z' Z, hZ'Z, one_mul,
        h23inv1])
    have hXd : IsDeltaImage π Δ X (rep12 X * rep13 X) :=
      isDeltaImage_left_factor hπ hf₀ hZ hY hY'm hYY' hY'Y hXm hZeq
    refine ⟨⟨hXm, ⟨X', hX'm, hXX', hX'X⟩, hXd⟩, hZeq, fun X₁ hX₁ => ?_⟩
    exact leg13_injective hf₀ (by
      rw [← hUeq, hX₁, tensorProdRep, mul_assoc, h23inv1, mul_one])
  have h23_to_adj :
      (∃ X, IsRep π Δ X ∧ Z = tensorProdRep X Y) →
      ∀ S : K →L[ℂ] K,
        Z' * opTensor (opTensor (1 : H →L[ℂ] H) S) 1 * Z =
          leg23 H Y' * opTensor (opTensor (1 : H →L[ℂ] H) S) 1 * leg23 H Y := by
    rintro ⟨X, ⟨_, ⟨X', _, hXX', hX'X⟩, _⟩, rfl⟩ S
    have hZ'_eq : Z' = leg23 H Y' * leg13 K X' := by
      have h1 : tensorProdRep X Y * (leg23 H Y' * leg13 K X') = 1 := by
        rw [tensorProdRep, mul_assoc, ← mul_assoc (leg23 H Y) (leg23 H Y'), h23inv1, one_mul,
          ← leg13_mul, hXX', leg13_one]
      calc Z' = Z' * 1 := (mul_one _).symm
        _ = Z' * (tensorProdRep X Y * (leg23 H Y' * leg13 K X')) := by rw [h1]
        _ = (Z' * tensorProdRep X Y) * (leg23 H Y' * leg13 K X') := (mul_assoc _ _ _).symm
        _ = leg23 H Y' * leg13 K X' := by rw [hZ'Z, one_mul]
    rw [hZ'_eq, tensorProdRep]
    calc (leg23 H Y' * leg13 K X') * opTensor (opTensor (1 : H →L[ℂ] H) S) 1 *
            (leg13 K X * leg23 H Y)
        = leg23 H Y' * (leg13 K X' * (opTensor (opTensor (1 : H →L[ℂ] H) S) 1 * leg13 K X)) *
            leg23 H Y := by simp only [mul_assoc]
      _ = leg23 H Y' * ((leg13 K X' * leg13 K X) * opTensor (opTensor (1 : H →L[ℂ] H) S) 1) *
            leg23 H Y := by
          rw [← (leg13_commute_opTensor_right X S).eq]; simp only [mul_assoc]
      _ = leg23 H Y' * opTensor (opTensor (1 : H →L[ℂ] H) S) 1 * leg23 H Y := by
          rw [← leg13_mul, hX'X, leg13_one, one_mul]
  have hadj_to_col :
      (∀ S : K →L[ℂ] K,
        Z' * opTensor (opTensor (1 : H →L[ℂ] H) S) 1 * Z =
          leg23 H Y' * opTensor (opTensor (1 : H →L[ℂ] H) S) 1 * leg23 H Y) →
      ∀ k : K, opTensor (colRankOneK H f₀ k) 1 * Z =
        Z * leg23 H Y' * opTensor (colRankOneK H f₀ k) 1 * leg23 H Y := by
    intro hadj k
    have h1 := congrArg (Z * ·) (hadj (rankOne k f₀))
    simp only [← mul_assoc, hZZ', one_mul] at h1
    exact h1
  refine ⟨⟨fun h => hadj_to_col (h23_to_adj h), fun h => ⟨_, (hrecon h).1, (hrecon h).2.1⟩⟩,
    ⟨h23_to_adj, fun h => ⟨_, (hrecon (hadj_to_col h)).1, (hrecon (hadj_to_col h)).2.1⟩⟩,
    hrecon⟩

/-- Step 1 of Part 5: `Y * Y' = 1` and `Y' * Y = 1`. -/
private lemma part5_Y_inv
    {e₀ : H} (he₀ : ‖e₀‖ = 1)
    {Z Z' : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ}
    (hZ'Z : Z' * Z = 1)
    {v a : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ}
    (hav : a * v = opTensor (rankOne e₀ e₀) 1)
    (hva : leg13 K (v * a) = Z * opTensor (colRankOneH K e₀ e₀) 1 * Z') :
    ((embedH K ℋ e₀).adjoint ∘L leg13 K a ∘L Z ∘L embedH K ℋ e₀) *
      ((embedH K ℋ e₀).adjoint ∘L Z' ∘L leg13 K v ∘L embedH K ℋ e₀) = 1 ∧
    ((embedH K ℋ e₀).adjoint ∘L Z' ∘L leg13 K v ∘L embedH K ℋ e₀) *
      ((embedH K ℋ e₀).adjoint ∘L leg13 K a ∘L Z ∘L embedH K ℋ e₀) = 1 := by
  let pH : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ :=
    opTensor (colRankOneH K e₀ e₀) (1 : ℋ →L[ℂ] ℋ)
  have hpH_eq : pH = embedH K ℋ e₀ ∘L (embedH K ℋ e₀).adjoint := (embedH_comp_adjoint e₀ e₀).symm
  have hpH_leg13 : leg13 K (opTensor (rankOne e₀ e₀) (1 : ℋ →L[ℂ] ℋ)) = pH := by
    rw [leg13_opTensor]; rfl
  have hpH_mul_self : pH * pH = pH := by
    rw [clm_mul_eq_comp, hpH_eq]
    simp only [ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc (embedH K ℋ e₀).adjoint (embedH K ℋ e₀),
      embedH_adjoint_comp_self he₀, clm_one_comp]
  have hav13 : leg13 K a * leg13 K v = pH := by rw [← leg13_mul, hav, hpH_leg13]
  have hva13 : leg13 K v * leg13 K a = Z * pH * Z' := by rw [← leg13_mul]; exact hva
  constructor
  · have hmid : (leg13 K a * Z) * (embedH K ℋ e₀ ∘L (embedH K ℋ e₀).adjoint) *
        (Z' * leg13 K v) = pH := by
      calc (leg13 K a * Z) * (embedH K ℋ e₀ ∘L (embedH K ℋ e₀).adjoint) * (Z' * leg13 K v)
          = leg13 K a * (Z * pH * Z') * leg13 K v := by rw [← hpH_eq]; simp only [mul_assoc]
        _ = (leg13 K a * leg13 K v) * (leg13 K a * leg13 K v) := by
            rw [← hva13]; simp only [mul_assoc]
        _ = pH := by rw [hav13, hpH_mul_self]
    have hmid' : (embedH K ℋ e₀).adjoint ∘L
        ((leg13 K a * Z) * (embedH K ℋ e₀ ∘L (embedH K ℋ e₀).adjoint) * (Z' * leg13 K v)) ∘L
        embedH K ℋ e₀ = 1 := by
      rw [hmid, hpH_eq]
      simp only [ContinuousLinearMap.comp_assoc]
      rw [← ContinuousLinearMap.comp_assoc (embedH K ℋ e₀).adjoint (embedH K ℋ e₀),
        embedH_adjoint_comp_self he₀, clm_one_comp]
    rw [clm_mul_eq_comp]
    simpa only [clm_mul_eq_comp, ContinuousLinearMap.comp_assoc] using hmid'
  · have hmid : (Z' * leg13 K v) * (embedH K ℋ e₀ ∘L (embedH K ℋ e₀).adjoint) *
        (leg13 K a * Z) = pH := by
      calc (Z' * leg13 K v) * (embedH K ℋ e₀ ∘L (embedH K ℋ e₀).adjoint) * (leg13 K a * Z)
          = (Z' * leg13 K v) * (leg13 K a * leg13 K v) * (leg13 K a * Z) := by
            rw [← hpH_eq, ← hav13]
        _ = Z' * ((leg13 K v * leg13 K a) * (leg13 K v * leg13 K a)) * Z := by
            simp only [mul_assoc]
        _ = Z' * ((Z * pH * Z') * (Z * pH * Z')) * Z := by rw [hva13]
        _ = (Z' * Z) * pH * (Z' * Z) * pH * (Z' * Z) := by simp only [mul_assoc]
        _ = pH := by rw [hZ'Z, one_mul, mul_one, mul_one, hpH_mul_self]
    have hmid' : (embedH K ℋ e₀).adjoint ∘L
        ((Z' * leg13 K v) * (embedH K ℋ e₀ ∘L (embedH K ℋ e₀).adjoint) * (leg13 K a * Z)) ∘L
        embedH K ℋ e₀ = 1 := by
      rw [hmid, hpH_eq]
      simp only [ContinuousLinearMap.comp_assoc]
      rw [← ContinuousLinearMap.comp_assoc (embedH K ℋ e₀).adjoint (embedH K ℋ e₀),
        embedH_adjoint_comp_self he₀, clm_one_comp]
    rw [clm_mul_eq_comp]
    simpa only [clm_mul_eq_comp, ContinuousLinearMap.comp_assoc] using hmid'

private lemma opTensor_colRankOneK_comp_embedH (f₀ k : K) (h : H) :
    opTensor (colRankOneK H f₀ k) (1 : ℋ →L[ℂ] ℋ) ∘L embedH K ℋ h =
      embedH K ℋ h ∘L opTensor (rankOne k f₀) (1 : ℋ →L[ℂ] ℋ) :=
  hilbTensor_ext_clm fun k'' ξ'' => by
    simp [embedH_pureTensor, opTensor_pureTensor, colRankOneK]

/-- Step 2a of Part 5: `Xhat ∘L embedH h = T_h ∘L v₁₃ ∘L embedH e₀`. -/
private lemma part5_Xhat_embedH
    {e₀ : H}
    {Z Z' : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ}
    {v : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ}
    (h : H) :
    (Z * leg23 H ((embedH K ℋ e₀).adjoint ∘L Z' ∘L leg13 K v ∘L embedH K ℋ e₀)) ∘L embedH K ℋ h =
      (Z * opTensor (colRankOneH K e₀ h) 1 * Z') ∘L leg13 K v ∘L embedH K ℋ e₀ := by
  ext z
  simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp]
  have h1 := DFunLike.congr_fun (leg23_comp_embedH
    ((embedH K ℋ e₀).adjoint ∘L Z' ∘L leg13 K v ∘L embedH K ℋ e₀) h) z
  simp only [ContinuousLinearMap.comp_apply] at h1
  rw [h1]
  have h2 := DFunLike.congr_fun (embedH_comp_adjoint (K := K) (ℋ := ℋ) h e₀)
    (Z' (leg13 K v (embedH K ℋ e₀ z)))
  simp only [ContinuousLinearMap.comp_apply] at h2
  rw [h2]

/-- Step 2b of Part 5: leg-2 commutation of `Xhat`. -/
private lemma part5_Xhat_comm
    {e₀ : H} {f₀ : K}
    {Z Z' : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ}
    {v : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ}
    (hTh : ∀ (h : H) (k : K),
      Commute (Z * opTensor (colRankOneH K e₀ h) 1 * Z')
        (opTensor (colRankOneK H f₀ k) 1))
    (k : K) :
    Commute (Z * leg23 H ((embedH K ℋ e₀).adjoint ∘L Z' ∘L leg13 K v ∘L embedH K ℋ e₀))
      (opTensor (colRankOneK H f₀ k) 1) := by
  let Xhat := Z * leg23 H ((embedH K ℋ e₀).adjoint ∘L Z' ∘L leg13 K v ∘L embedH K ℋ e₀)
  have hXhat_embedH : ∀ h : H,
      Xhat ∘L embedH K ℋ h =
        (Z * opTensor (colRankOneH K e₀ h) 1 * Z') ∘L leg13 K v ∘L embedH K ℋ e₀ :=
    part5_Xhat_embedH
  rw [clm_commute_iff]
  refine hilbTensor_left_ext_clm fun h k' ξ => ?_
  have hpt : pureTensor (pureTensor h k') ξ = embedH K ℋ h (pureTensor k' ξ) :=
    (embedH_pureTensor h k' ξ).symm
  rw [hpt, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply]
  have hcomp : (Xhat ∘L opTensor (colRankOneK H f₀ k) 1) ∘L embedH K ℋ h =
      (opTensor (colRankOneK H f₀ k) 1 ∘L Xhat) ∘L embedH K ℋ h := by
    rw [ContinuousLinearMap.comp_assoc, opTensor_colRankOneK_comp_embedH f₀ k h,
      ← ContinuousLinearMap.comp_assoc, hXhat_embedH h,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      ← opTensor_colRankOneK_comp_embedH f₀ k e₀]
    have hcomm_v : Commute (leg13 K v) (opTensor (colRankOneK H f₀ k) 1) :=
      leg13_commute_opTensor_right v (rankOne k f₀)
    rw [← ContinuousLinearMap.comp_assoc (leg13 K v) (opTensor (colRankOneK H f₀ k) 1),
      (clm_commute_iff _ _).mp hcomm_v,
      ContinuousLinearMap.comp_assoc (opTensor (colRankOneK H f₀ k) 1),
      ← ContinuousLinearMap.comp_assoc (Z * opTensor (colRankOneH K e₀ h) 1 * Z')
        (opTensor (colRankOneK H f₀ k) 1),
      (clm_commute_iff _ _).mp (hTh h k),
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hXhat_embedH h]
  exact DFunLike.congr_fun hcomp (pureTensor k' ξ)

/-- Step 3 of Part 5: explicit factorization `Z = X ⊠ Y`, invertibility of `X, Y`, and column identities. -/
private lemma part5_factorize
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)}
    {e₀ : H} (he₀ : ‖e₀‖ = 1) {f₀ : K} (hf₀ : ‖f₀‖ = 1)
    {Z Z' : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ}
    (hZm : InMultiplier (HilbTensor H K) π Z) (hZ'm : InMultiplier (HilbTensor H K) π Z')
    (hZZ' : Z * Z' = 1) (hZ'Z : Z' * Z = 1)
    {v a : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ}
    (hTh : ∀ (h : H) (k : K),
      Commute (Z * opTensor (colRankOneH K e₀ h) 1 * Z')
        (opTensor (colRankOneK H f₀ k) 1))
    (hvm : InMultiplier H π v) (ham : InMultiplier H π a)
    (hav : a * v = opTensor (rankOne e₀ e₀) 1)
    (hva : leg13 K (v * a) = Z * opTensor (colRankOneH K e₀ e₀) 1 * Z')
    (Y Y' : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ)
    (hYdef : Y = (embedH K ℋ e₀).adjoint ∘L leg13 K a ∘L Z ∘L embedH K ℋ e₀)
    (hY'def : Y' = (embedH K ℋ e₀).adjoint ∘L Z' ∘L leg13 K v ∘L embedH K ℋ e₀)
    (Xhat Xhat' : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ)
    (hXhatdef : Xhat = Z * leg23 H Y')
    (hXhat'def : Xhat' = leg23 H Y * Z')
    (X X' : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ)
    (hXdef : X = (embedK H ℋ f₀).adjoint ∘L Xhat ∘L embedK H ℋ f₀)
    (hX'def : X' = (embedK H ℋ f₀).adjoint ∘L Xhat' ∘L embedK H ℋ f₀) :
    (InMultiplier H π X ∧ InMultiplier H π X' ∧ X * X' = 1 ∧ X' * X = 1) ∧
    (InMultiplier K π Y ∧ InMultiplier K π Y' ∧ Y * Y' = 1 ∧ Y' * Y = 1) ∧
    (Xhat = leg13 K X ∧ Xhat' = leg13 K X' ∧ Xhat' * Xhat = 1 ∧ Z = tensorProdRep X Y) ∧
    (∀ h : H, Xhat * opTensor (colRankOneH K e₀ h) 1 =
      (Z * opTensor (colRankOneH K e₀ h) 1 * Z') * leg13 K v * opTensor (colRankOneH K e₀ e₀) 1) ∧
    (Xhat * opTensor (colRankOneH K e₀ e₀) 1 =
      leg13 K v * opTensor (colRankOneH K e₀ e₀) 1) := by
  subst hXdef; subst hX'def; subst hXhatdef; subst hXhat'def; subst hYdef; subst hY'def
  obtain ⟨hYY', hY'Y⟩ := part5_Y_inv he₀ hZ'Z hav hva
  let Y := (embedH K ℋ e₀).adjoint ∘L leg13 K a ∘L Z ∘L embedH K ℋ e₀
  let Y' := (embedH K ℋ e₀).adjoint ∘L Z' ∘L leg13 K v ∘L embedH K ℋ e₀
  let Xhat := Z * leg23 H Y'
  let Xhat' := leg23 H Y * Z'
  let X := (embedK H ℋ f₀).adjoint ∘L Xhat ∘L embedK H ℋ f₀
  let X' := (embedK H ℋ f₀).adjoint ∘L Xhat' ∘L embedK H ℋ f₀
  have hXhat_embedH : ∀ h : H,
      Xhat ∘L embedH K ℋ h =
        (Z * opTensor (colRankOneH K e₀ h) 1 * Z') ∘L leg13 K v ∘L embedH K ℋ e₀ :=
    part5_Xhat_embedH
  have hXhat_comm : ∀ k : K, Commute Xhat (opTensor (colRankOneK H f₀ k) 1) :=
    part5_Xhat_comm hTh
  let pH : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ :=
    opTensor (colRankOneH K e₀ e₀) (1 : ℋ →L[ℂ] ℋ)
  have hpH_eq : pH = embedH K ℋ e₀ ∘L (embedH K ℋ e₀).adjoint := (embedH_comp_adjoint e₀ e₀).symm
  have hpH_leg13 : leg13 K (opTensor (rankOne e₀ e₀) (1 : ℋ →L[ℂ] ℋ)) = pH := by
    rw [leg13_opTensor]; rfl
  have hpH_mul_self : pH * pH = pH := by
    rw [clm_mul_eq_comp, hpH_eq]
    simp only [ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc (embedH K ℋ e₀).adjoint (embedH K ℋ e₀),
      embedH_adjoint_comp_self he₀, clm_one_comp]
  have hav13 : leg13 K a * leg13 K v = pH := by rw [← leg13_mul, hav, hpH_leg13]
  have hva13 : leg13 K v * leg13 K a = Z * pH * Z' := by rw [← leg13_mul]; exact hva
  have hXhat_eq : Xhat = leg13 K X := eq_leg13_of_commute_colRankOneK hf₀ Xhat hXhat_comm
  have hXhat_inv1 : Xhat * Xhat' = 1 := by
    rw [mul_assoc, ← mul_assoc (leg23 H Y') (leg23 H Y), ← leg23_mul, hY'Y, leg23_one, one_mul, hZZ']
  have hXhat_inv2 : Xhat' * Xhat = 1 := by
    rw [mul_assoc, ← mul_assoc Z' Z, hZ'Z, one_mul, ← leg23_mul, hYY', leg23_one]
  have hXhat'_comm : ∀ k : K, Commute Xhat' (opTensor (colRankOneK H f₀ k) 1) := by
    intro k
    change Xhat' * opTensor (colRankOneK H f₀ k) 1 = opTensor (colRankOneK H f₀ k) 1 * Xhat'
    calc Xhat' * opTensor (colRankOneK H f₀ k) 1
        = Xhat' * (opTensor (colRankOneK H f₀ k) 1 * (Xhat * Xhat')) := by rw [hXhat_inv1, mul_one]
      _ = Xhat' * (Xhat * opTensor (colRankOneK H f₀ k) 1) * Xhat' := by
          rw [← mul_assoc (opTensor (colRankOneK H f₀ k) 1), ← (hXhat_comm k).eq]
          simp only [mul_assoc]
      _ = opTensor (colRankOneK H f₀ k) 1 * Xhat' := by
          rw [← mul_assoc Xhat' Xhat, hXhat_inv2, one_mul]
  have hXhat'_eq : Xhat' = leg13 K X' := eq_leg13_of_commute_colRankOneK hf₀ Xhat' hXhat'_comm
  have hZeq : Z = tensorProdRep X Y := by
    rw [tensorProdRep, ← hXhat_eq, mul_assoc, ← leg23_mul, hY'Y, leg23_one, mul_one]
  have hYm : InMultiplier K π Y :=
    inMultiplier_sliceH_mul π he₀ (inMultiplier_leg13 π ham) hZm
  have hY'm : InMultiplier K π Y' :=
    inMultiplier_sliceH_mul π he₀ hZ'm (inMultiplier_leg13 π hvm)
  have hXm : InMultiplier H π X :=
    inMultiplier_sliceK π hf₀ (inMultiplier_mul π hZm (inMultiplier_leg23 π hY'm))
  have hX'm : InMultiplier H π X' :=
    inMultiplier_sliceK π hf₀ (inMultiplier_mul π (inMultiplier_leg23 π hYm) hZ'm)
  have hXX' : X * X' = 1 := leg13_injective hf₀ (by rw [leg13_mul, ← hXhat_eq, ← hXhat'_eq, hXhat_inv1, leg13_one])
  have hX'X : X' * X = 1 := leg13_injective hf₀ (by rw [leg13_mul, ← hXhat'_eq, ← hXhat_eq, hXhat_inv2, leg13_one])
  have hXhat_wh : ∀ h : H,
      Xhat * opTensor (colRankOneH K e₀ h) 1 =
        (Z * opTensor (colRankOneH K e₀ h) 1 * Z') * leg13 K v * pH := by
    intro h
    calc Xhat * opTensor (colRankOneH K e₀ h) 1
        = (Xhat ∘L embedH K ℋ h) ∘L (embedH K ℋ e₀).adjoint := by
          rw [← embedH_comp_adjoint h e₀]; simp only [clm_mul_eq_comp, ContinuousLinearMap.comp_assoc]
      _ = (Z * opTensor (colRankOneH K e₀ h) 1 * Z') * leg13 K v * pH := by
          rw [hXhat_embedH h, hpH_eq]; simp only [clm_mul_eq_comp, ContinuousLinearMap.comp_assoc]
  have hXhat_pH : Xhat * pH = leg13 K v * pH := by
    have h1 := hXhat_wh e₀
    rw [h1, ← hva13, mul_assoc (leg13 K v) (leg13 K a) (leg13 K v), hav13,
      mul_assoc (leg13 K v) pH pH, hpH_mul_self]
  exact ⟨⟨hXm, hX'm, hXX', hX'X⟩, ⟨hYm, hY'm, hYY', hY'Y⟩,
    ⟨hXhat_eq, hXhat'_eq, hXhat_inv2, hZeq⟩, hXhat_wh, hXhat_pH⟩

/-- Part 5 (invertible intrinsic test & reconstruction): core theorem from which Part 4 also follows! -/
private lemma part5_invertible_recon
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    {Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)}
    {e₀ : H} (he₀ : ‖e₀‖ = 1) {f₀ : K} (hf₀ : ‖f₀‖ = 1)
    {Z Z' : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ}
    (hZ : IsRep π Δ Z) (hZ'm : InMultiplier (HilbTensor H K) π Z')
    (hZZ' : Z * Z' = 1) (hZ'Z : Z' * Z = 1)
    {v a : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ}
    (hTh : ∀ (h : H) (k : K),
      Commute (Z * opTensor (colRankOneH K e₀ h) 1 * Z')
        (opTensor (colRankOneK H f₀ k) 1))
    (hvm : InMultiplier H π v) (ham : InMultiplier H π a)
    (hav : a * v = opTensor (rankOne e₀ e₀) 1)
    (hva : leg13 K (v * a) = Z * opTensor (colRankOneH K e₀ e₀) 1 * Z')
    (hvd : IsDeltaImage π Δ (leg13 K v)
      (rep12 Z * rep13 (leg13 K v) * rep12 Z' * rep12 (leg13 K v))) :
    let Y := (embedH K ℋ e₀).adjoint ∘L leg13 K a ∘L Z ∘L embedH K ℋ e₀
    let Y' := (embedH K ℋ e₀).adjoint ∘L Z' ∘L leg13 K v ∘L embedH K ℋ e₀
    let X := (embedK H ℋ f₀).adjoint ∘L (Z * leg23 H Y') ∘L embedK H ℋ f₀
    IsRep π Δ X ∧ IsRep π Δ Y ∧ Z = tensorProdRep X Y ∧
      Y * Y' = 1 ∧ Y' * Y = 1 := by
  dsimp only
  let Y := (embedH K ℋ e₀).adjoint ∘L leg13 K a ∘L Z ∘L embedH K ℋ e₀
  let Y' := (embedH K ℋ e₀).adjoint ∘L Z' ∘L leg13 K v ∘L embedH K ℋ e₀
  let Xhat := Z * leg23 H Y'
  let Xhat' := leg23 H Y * Z'
  let X := (embedK H ℋ f₀).adjoint ∘L Xhat ∘L embedK H ℋ f₀
  let X' := (embedK H ℋ f₀).adjoint ∘L Xhat' ∘L embedK H ℋ f₀
  obtain ⟨⟨hXm, hX'm, hXX', hX'X⟩, ⟨hYm, hY'm, hYY', hY'Y⟩,
    ⟨hXhat_eq, hXhat'_eq, hXhat_inv2, hZeq⟩, hXhat_wh, hXhat_pH⟩ :=
    part5_factorize he₀ hf₀ hZ.1 hZ'm hZZ' hZ'Z hTh hvm ham hav hva Y Y' rfl rfl Xhat Xhat' rfl rfl X X' rfl rfl
  let pH : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ :=
    opTensor (colRankOneH K e₀ e₀) (1 : ℋ →L[ℂ] ℋ)
  have hXhat_m : InMultiplier (HilbTensor H K) π Xhat :=
    inMultiplier_mul π hZ.1 (inMultiplier_leg23 π hY'm)
  obtain ⟨Xtilde, hXtilde⟩ := exists_isDeltaImage hπ Δ hXhat_m
  have hZ'd : IsDeltaImage π Δ Z' (rep13 Z' * rep12 Z') :=
    isDeltaImage_inv hπ hZ.1 hZ'm hZZ' hZ'Z hZ.2.2
  have hXtilde_eq : Xtilde = rep12 Xhat * rep13 Xhat := by
    have hwh_eq : ∀ h : H,
        Xtilde * opTensor (colRankOneH K e₀ h) (1 : HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ) =
          rep12 Xhat * rep13 Xhat *
            opTensor (colRankOneH K e₀ h) (1 : HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ) := by
      intro h
      let wh : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ :=
        opTensor (colRankOneH K e₀ h) (1 : ℋ →L[ℂ] ℋ)
      let wh2 : HilbTensor (HilbTensor H K) (HilbTensor ℋ ℋ) →L[ℂ]
          HilbTensor (HilbTensor H K) (HilbTensor ℋ ℋ) :=
        opTensor (colRankOneH K e₀ h) (1 : HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)
      let pH2 : HilbTensor (HilbTensor H K) (HilbTensor ℋ ℋ) →L[ℂ]
          HilbTensor (HilbTensor H K) (HilbTensor ℋ ℋ) :=
        opTensor (colRankOneH K e₀ e₀) (1 : HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)
      have hTh_m : InMultiplier (HilbTensor H K) π (Z * wh * Z') :=
        inMultiplier_mul π (inMultiplier_mul π hZ.1 (inMultiplier_opTensor_one π _)) hZ'm
      have hTh_d : IsDeltaImage π Δ (Z * wh * Z')
          (rep12 Z * rep13 (Z * wh * Z') * rep12 Z') := by
        have h1 := isDeltaImage_mul hπ
          (inMultiplier_mul π hZ.1 (inMultiplier_opTensor_one π (colRankOneH K e₀ h))) hZ'm
          (isDeltaImage_mul hπ hZ.1 (inMultiplier_opTensor_one π _) hZ.2.2
            (isDeltaImage_opTensor_one π Δ _)) hZ'd
        have h2 : (rep12 Z * rep13 Z * wh2) * (rep13 Z' * rep12 Z') =
            rep12 Z * rep13 (Z * wh * Z') * rep12 Z' := by
          rw [rep13_mul, rep13_mul, show rep13 wh = wh2 from rep13_opTensor_one _]
          simp only [mul_assoc]
        rwa [h2] at h1
      have hLHS_d : IsDeltaImage π Δ (Xhat * wh) (Xtilde * wh2) :=
        isDeltaImage_mul hπ hXhat_m (inMultiplier_opTensor_one π _) hXtilde
          (isDeltaImage_opTensor_one π Δ _)
      have hRHS_d : IsDeltaImage π Δ ((Z * wh * Z') * leg13 K v * pH)
          ((rep12 Z * rep13 (Z * wh * Z') * rep12 Z') *
            (rep12 Z * rep13 (leg13 K v) * rep12 Z' * rep12 (leg13 K v)) * pH2) :=
        isDeltaImage_mul hπ
          (inMultiplier_mul π hTh_m (inMultiplier_leg13 π hvm))
          (inMultiplier_opTensor_one π _)
          (isDeltaImage_mul hπ hTh_m (inMultiplier_leg13 π hvm) hTh_d hvd)
          (isDeltaImage_opTensor_one π Δ _)
      rw [← hXhat_wh h] at hRHS_d
      have huniq := isDeltaImage_unique hπ hLHS_d hRHS_d
      have hTh_leg : Z * wh * Z' = leg13 K ((embedK H ℋ f₀).adjoint ∘L (Z * wh * Z') ∘L embedK H ℋ f₀) :=
        eq_leg13_of_commute_colRankOneK hf₀ (Z * wh * Z') (hTh h)
      have hTv_leg : (Z * wh * Z') * leg13 K v =
          leg13 K (((embedK H ℋ f₀).adjoint ∘L (Z * wh * Z') ∘L embedK H ℋ f₀) * v) := by
        rw [leg13_mul, ← hTh_leg]
      have hcomm_Y : Commute (rep12 (leg23 H Y)) (rep13 ((Z * wh * Z') * leg13 K v)) := by
        rw [hTv_leg]
        exact commute_rep12_leg23_rep13_leg13 _ Y
      have hZ12_inv : rep12 Z' * rep12 Z = 1 := by rw [← rep12_mul, hZ'Z, rep12_one]
      have hZ12_split : rep12 Z = rep12 Xhat * rep12 (leg23 H Y) := by
        rw [← rep12_mul, hZeq, tensorProdRep, hXhat_eq]
      have hZ'12_split : rep12 Z' = rep12 (leg23 H Y') * rep12 Xhat' := by
        have hZ'eq : Z' = leg23 H Y' * Xhat' := by
          dsimp only [Xhat']
          rw [← mul_assoc, ← leg23_mul, hY'Y, leg23_one, one_mul]
        rw [hZ'eq, rep12_mul]
      have hY12_inv : rep12 (leg23 H Y) * rep12 (leg23 H Y') = 1 := by
        rw [← rep12_mul, ← leg23_mul, hYY', leg23_one, rep12_one]
      have hX12_inv : rep12 Xhat' * rep12 Xhat = 1 := by
        rw [← rep12_mul, hXhat_inv2, rep12_one]
      have hpH12 : rep12 pH = pH2 := rep12_opTensor_one _
      have hpH13 : rep13 pH = pH2 := rep13_opTensor_one _
      have hwh13 : rep13 wh = wh2 := rep13_opTensor_one _
      rw [huniq]
      calc (rep12 Z * rep13 (Z * wh * Z') * rep12 Z') *
              (rep12 Z * rep13 (leg13 K v) * rep12 Z' * rep12 (leg13 K v)) * pH2
          = rep12 Z * (rep13 (Z * wh * Z') * ((rep12 Z' * rep12 Z) * rep13 (leg13 K v))) *
              rep12 Z' * (rep12 (leg13 K v) * rep12 pH) := by
            rw [hpH12]; simp only [mul_assoc]
        _ = rep12 Z * rep13 ((Z * wh * Z') * leg13 K v) *
              (rep12 Z' * rep12 (Xhat * pH)) := by
            rw [hZ12_inv, one_mul, ← rep13_mul, ← rep12_mul, ← hXhat_pH]; simp only [mul_assoc]; rfl
        _ = (rep12 Xhat * rep12 (leg23 H Y)) * rep13 ((Z * wh * Z') * leg13 K v) *
              (rep12 (leg23 H Y') * ((rep12 Xhat' * rep12 Xhat) * rep12 pH)) := by
            rw [rep12_mul Xhat pH, hZ12_split, hZ'12_split]; simp only [mul_assoc]
        _ = rep12 Xhat * ((rep12 (leg23 H Y) * rep13 ((Z * wh * Z') * leg13 K v)) *
              rep12 (leg23 H Y')) * rep13 pH := by
            rw [hX12_inv, one_mul, hpH12, ← hpH13]; simp only [mul_assoc]
        _ = rep12 Xhat * (rep13 ((Z * wh * Z') * leg13 K v) *
              (rep12 (leg23 H Y) * rep12 (leg23 H Y'))) * rep13 pH := by
            rw [hcomm_Y.eq]; simp only [mul_assoc]
        _ = rep12 Xhat * rep13 ((Z * wh * Z') * leg13 K v * pH) := by
            rw [hY12_inv, mul_one, mul_assoc, ← rep13_mul]
        _ = rep12 Xhat * rep13 Xhat * wh2 := by
            rw [← hXhat_wh h, rep13_mul, hwh13, mul_assoc]
    refine hilbTensor_left_ext_clm fun h k ξ => ?_
    have h1 := DFunLike.congr_fun (hwh_eq h) (pureTensor (pureTensor e₀ k) ξ)
    have h2 : opTensor (colRankOneH K e₀ h) (1 : HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)
        (pureTensor (pureTensor e₀ k) ξ) = pureTensor (pureTensor h k) ξ := by
      rw [opTensor_pureTensor, colRankOneH, opTensor_pureTensor, rankOne_apply,
        inner_self_eq_norm_sq_to_K, he₀]
      simp
    simp only [mul_apply_eq_comp, h2] at h1
    exact h1
  rw [hXtilde_eq, hXhat_eq, ← leg13_rep12, ← leg13_rep13, ← leg13_mul] at hXtilde
  have hXd : IsDeltaImage π Δ X (rep12 X * rep13 X) := isDeltaImage_of_leg13 hf₀ hXtilde
  have hXrep : IsRep π Δ X := ⟨hXm, ⟨_, hX'm, hXX', hX'X⟩, hXd⟩
  have hYd : IsDeltaImage π Δ Y (rep12 Y * rep13 Y) :=
    isDeltaImage_right_factor hπ he₀ hZ hXrep hX'm hXX' hX'X hYm hZeq
  exact ⟨hXrep, ⟨hYm, ⟨Y', hY'm, hYY', hY'Y⟩, hYd⟩, hZeq, hYY', hY'Y⟩

/-- Part 2 (unitary): candidate left factor `X` characterization & reconstruction. -/
private lemma part2_unitary
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    {Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)}
    {e₀ : H} (he₀ : ‖e₀‖ = 1)
    {Z : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ}
    {X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ}
    (hZ : IsUnitaryRep π Δ Z) (hX : IsUnitaryRep π Δ X) :
    ((∃ Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ,
        IsUnitaryRep π Δ Y ∧ Z = tensorProdRep X Y) ↔
      ∀ h : H, Z * opTensor (colRankOneH K e₀ h) 1 =
        leg13 K X * opTensor (colRankOneH K e₀ h) 1 * (leg13 K X).adjoint * Z) ∧
    ((∀ h : H, Z * opTensor (colRankOneH K e₀ h) 1 =
        leg13 K X * opTensor (colRankOneH K e₀ h) 1 * (leg13 K X).adjoint * Z) →
      let Y := (embedH K ℋ e₀).adjoint ∘L (leg13 K X).adjoint ∘L Z ∘L embedH K ℋ e₀
      IsUnitaryRep π Δ Y ∧ Z = tensorProdRep X Y ∧
        ∀ Y₁ : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ,
          Z = tensorProdRep X Y₁ → Y₁ = Y) := by
  have hZr : IsRep π Δ Z :=
    ⟨hZ.1, ⟨Z.adjoint, inMultiplier_adjoint π hZ.1, hZ.2.2.1, hZ.2.1⟩, hZ.2.2.2⟩
  have hXr : IsRep π Δ X :=
    ⟨hX.1, ⟨X.adjoint, inMultiplier_adjoint π hX.1, hX.2.2.1, hX.2.1⟩, hX.2.2.2⟩
  have hp2 := part2_invertible hπ he₀ hZr (inMultiplier_adjoint π hZ.1) hZ.2.2.1 hZ.2.1
    hXr (inMultiplier_adjoint π hX.1) hX.2.2.1 hX.2.1
  have hreconU :
      (∀ h : H, Z * opTensor (colRankOneH K e₀ h) 1 =
        leg13 K X * opTensor (colRankOneH K e₀ h) 1 * (leg13 K X).adjoint * Z) →
      let Y := (embedH K ℋ e₀).adjoint ∘L (leg13 K X).adjoint ∘L Z ∘L embedH K ℋ e₀
      IsUnitaryRep π Δ Y ∧ Z = tensorProdRep X Y ∧
        ∀ Y₁ : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ,
          Z = tensorProdRep X Y₁ → Y₁ = Y := by
    intro hcol
    rw [leg13_adjoint] at hcol ⊢
    obtain ⟨hYr, hZeq, huniq⟩ := hp2.2.2 hcol
    dsimp only at hYr hZeq huniq ⊢
    let Y := (embedH K ℋ e₀).adjoint ∘L leg13 K X.adjoint ∘L Z ∘L embedH K ℋ e₀
    have hVeq : leg13 K X.adjoint * Z = leg23 H Y := by
      rw [hZeq, tensorProdRep, ← mul_assoc, ← leg13_mul, hX.2.1, leg13_one, one_mul]
    have hadj : (leg13 K X.adjoint * Z).adjoint = Z.adjoint * leg13 K X := by
      change (leg13 K X.adjoint ∘L Z).adjoint = _
      rw [ContinuousLinearMap.adjoint_comp, leg13_adjoint, ContinuousLinearMap.adjoint_adjoint]
      rfl
    have hY_u1 : Y.adjoint * Y = 1 := leg23_injective he₀ (by
      rw [leg23_mul, ← leg23_adjoint, ← hVeq, leg23_one, hadj, mul_assoc,
        ← mul_assoc (leg13 K X) (leg13 K X.adjoint), ← leg13_mul, hX.2.2.1,
        leg13_one, one_mul, hZ.2.1])
    have hY_u2 : Y * Y.adjoint = 1 := leg23_injective he₀ (by
      rw [leg23_mul, ← leg23_adjoint, ← hVeq, leg23_one, hadj, mul_assoc,
        ← mul_assoc Z Z.adjoint, hZ.2.2.1, one_mul, ← leg13_mul, hX.2.1, leg13_one])
    exact ⟨⟨hYr.1, hY_u1, hY_u2, hYr.2.2⟩, hZeq, huniq⟩
  refine ⟨⟨?_, fun hcol => ⟨_, (hreconU hcol).1, (hreconU hcol).2.1⟩⟩, hreconU⟩
  rintro ⟨Y, hY, hZeq⟩
  have hYr : IsRep π Δ Y :=
    ⟨hY.1, ⟨Y.adjoint, inMultiplier_adjoint π hY.1, hY.2.2.1, hY.2.1⟩, hY.2.2.2⟩
  have h := hp2.1.mp ⟨Y, hYr, hZeq⟩
  simpa only [leg13_adjoint] using h

/-- Part 3 (unitary): symmetric candidate right factor `Y` characterization & reconstruction. -/
private lemma part3_unitary
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    {Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)}
    {f₀ : K} (hf₀ : ‖f₀‖ = 1)
    {Z : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ}
    {Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ}
    (hZ : IsUnitaryRep π Δ Z) (hY : IsUnitaryRep π Δ Y) :
    ((∃ X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
        IsUnitaryRep π Δ X ∧ Z = tensorProdRep X Y) ↔
      ∀ k : K, opTensor (colRankOneK H f₀ k) 1 * Z =
        Z * (leg23 H Y).adjoint * opTensor (colRankOneK H f₀ k) 1 * leg23 H Y) ∧
    ((∀ k : K, opTensor (colRankOneK H f₀ k) 1 * Z =
        Z * (leg23 H Y).adjoint * opTensor (colRankOneK H f₀ k) 1 * leg23 H Y) →
      let X := (embedK H ℋ f₀).adjoint ∘L Z ∘L (leg23 H Y).adjoint ∘L embedK H ℋ f₀
      IsUnitaryRep π Δ X ∧ Z = tensorProdRep X Y ∧
        ∀ X₁ : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
          Z = tensorProdRep X₁ Y → X₁ = X) := by
  have hZr : IsRep π Δ Z :=
    ⟨hZ.1, ⟨Z.adjoint, inMultiplier_adjoint π hZ.1, hZ.2.2.1, hZ.2.1⟩, hZ.2.2.2⟩
  have hYr : IsRep π Δ Y :=
    ⟨hY.1, ⟨Y.adjoint, inMultiplier_adjoint π hY.1, hY.2.2.1, hY.2.1⟩, hY.2.2.2⟩
  have hp3 := part3_invertible hπ hf₀ hZr (inMultiplier_adjoint π hZ.1) hZ.2.2.1 hZ.2.1
    hYr (inMultiplier_adjoint π hY.1) hY.2.2.1 hY.2.1
  have hreconU :
      (∀ k : K, opTensor (colRankOneK H f₀ k) 1 * Z =
        Z * (leg23 H Y).adjoint * opTensor (colRankOneK H f₀ k) 1 * leg23 H Y) →
      let X := (embedK H ℋ f₀).adjoint ∘L Z ∘L (leg23 H Y).adjoint ∘L embedK H ℋ f₀
      IsUnitaryRep π Δ X ∧ Z = tensorProdRep X Y ∧
        ∀ X₁ : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
          Z = tensorProdRep X₁ Y → X₁ = X := by
    intro hcol
    rw [leg23_adjoint] at hcol ⊢
    obtain ⟨hXr, hZeq, huniq⟩ := hp3.2.2 hcol
    dsimp only at hXr hZeq huniq ⊢
    let X := (embedK H ℋ f₀).adjoint ∘L Z ∘L leg23 H Y.adjoint ∘L embedK H ℋ f₀
    have hUeq : Z * leg23 H Y.adjoint = leg13 K X := by
      rw [hZeq, tensorProdRep, mul_assoc, ← leg23_mul, hY.2.2.1, leg23_one, mul_one]
    have hadj : (Z * leg23 H Y.adjoint).adjoint = leg23 H Y * Z.adjoint := by
      change (Z ∘L leg23 H Y.adjoint).adjoint = _
      rw [ContinuousLinearMap.adjoint_comp, leg23_adjoint, ContinuousLinearMap.adjoint_adjoint]
      rfl
    have hX_u1 : X.adjoint * X = 1 := leg13_injective hf₀ (by
      rw [leg13_mul, ← leg13_adjoint, ← hUeq, leg13_one, hadj, mul_assoc,
        ← mul_assoc Z.adjoint Z, hZ.2.1, one_mul, ← leg23_mul, hY.2.2.1, leg23_one])
    have hX_u2 : X * X.adjoint = 1 := leg13_injective hf₀ (by
      rw [leg13_mul, ← leg13_adjoint, ← hUeq, leg13_one, hadj, mul_assoc,
        ← mul_assoc (leg23 H Y.adjoint) (leg23 H Y), ← leg23_mul, hY.2.1,
        leg23_one, one_mul, hZ.2.2.1])
    exact ⟨⟨hXr.1, hX_u1, hX_u2, hXr.2.2⟩, hZeq, huniq⟩
  refine ⟨⟨?_, fun hcol => ⟨_, (hreconU hcol).1, (hreconU hcol).2.1⟩⟩, hreconU⟩
  rintro ⟨X, hX, hZeq⟩
  have hXr : IsRep π Δ X :=
    ⟨hX.1, ⟨X.adjoint, inMultiplier_adjoint π hX.1, hX.2.2.1, hX.2.1⟩, hX.2.2.2⟩
  have h := hp3.1.mp ⟨X, hXr, hZeq⟩
  simpa only [leg23_adjoint] using h

/-- Part 4 (unitary intrinsic reconstruction direction). -/
private lemma part4_unitary_recon
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    {Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)}
    {e₀ : H} (he₀ : ‖e₀‖ = 1) {f₀ : K} (hf₀ : ‖f₀‖ = 1)
    {Z : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ}
    (hZ : IsUnitaryRep π Δ Z)
    (v : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ)
    (hTh : ∀ (h : H) (k : K),
      Commute (Z * opTensor (colRankOneH K e₀ h) 1 * Z.adjoint)
        (opTensor (colRankOneK H f₀ k) 1))
    (hvm : InMultiplier H π v)
    (hvv1 : v.adjoint * v = opTensor (rankOne e₀ e₀) 1)
    (hvv2 : leg13 K (v * v.adjoint) = Z * opTensor (colRankOneH K e₀ e₀) 1 * Z.adjoint)
    (hvd : IsDeltaImage π Δ (leg13 K v)
      (rep12 Z * rep13 (leg13 K v) * (rep12 Z).adjoint * rep12 (leg13 K v))) :
    let Y := (embedH K ℋ e₀).adjoint ∘L (leg13 K v).adjoint ∘L Z ∘L embedH K ℋ e₀
    let X := (embedK H ℋ f₀).adjoint ∘L (Z * leg23 H Y.adjoint) ∘L embedK H ℋ f₀
    IsUnitaryRep π Δ X ∧ IsUnitaryRep π Δ Y ∧ Z = tensorProdRep X Y := by
  have hZr : IsRep π Δ Z :=
    ⟨hZ.1, ⟨Z.adjoint, inMultiplier_adjoint π hZ.1, hZ.2.2.1, hZ.2.1⟩, hZ.2.2.2⟩
  rw [rep12_adjoint] at hvd
  obtain ⟨hXr, hYr, hZeq, hYY', hY'Y⟩ :=
    part5_invertible_recon hπ he₀ hf₀ hZr (inMultiplier_adjoint π hZ.1) hZ.2.2.1 hZ.2.1
      hTh hvm (inMultiplier_adjoint π hvm) hvv1 hvv2 hvd
  dsimp only at hXr hYr hZeq hYY' hY'Y ⊢
  let Y₀ := (embedH K ℋ e₀).adjoint ∘L leg13 K v.adjoint ∘L Z ∘L embedH K ℋ e₀
  let Y'₀ := (embedH K ℋ e₀).adjoint ∘L Z.adjoint ∘L leg13 K v ∘L embedH K ℋ e₀
  have hY_eq : (embedH K ℋ e₀).adjoint ∘L (leg13 K v).adjoint ∘L Z ∘L embedH K ℋ e₀ = Y₀ := by
    rw [leg13_adjoint]
  have hY₀_adj : Y₀.adjoint = Y'₀ := by
    dsimp only [Y₀, Y'₀]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      leg13_adjoint, ContinuousLinearMap.adjoint_adjoint]
    simp only [ContinuousLinearMap.comp_assoc]
  rw [hY_eq, hY₀_adj]
  have hY_u1 : Y₀.adjoint * Y₀ = 1 := by rw [hY₀_adj]; exact hY'Y
  have hY_u2 : Y₀ * Y₀.adjoint = 1 := by rw [hY₀_adj]; exact hYY'
  let X₀ := (embedK H ℋ f₀).adjoint ∘L (Z * leg23 H Y'₀) ∘L embedK H ℋ f₀
  have hUeq : Z * leg23 H Y'₀ = leg13 K X₀ := by
    rw [hZeq, tensorProdRep, mul_assoc, ← leg23_mul, hYY', leg23_one, mul_one]
  have hadj : (Z * leg23 H Y'₀).adjoint = leg23 H Y₀ * Z.adjoint := by
    rw [clm_mul_eq_comp, ContinuousLinearMap.adjoint_comp, leg23_adjoint, ← hY₀_adj,
      ContinuousLinearMap.adjoint_adjoint, ← clm_mul_eq_comp]
  have hX_u1 : X₀.adjoint * X₀ = 1 := leg13_injective hf₀ (by
    rw [leg13_mul, ← leg13_adjoint, ← hUeq, leg13_one, hadj, mul_assoc,
      ← mul_assoc Z.adjoint Z, hZ.2.1, one_mul, ← leg23_mul, hYY', leg23_one])
  have hX_u2 : X₀ * X₀.adjoint = 1 := leg13_injective hf₀ (by
    rw [leg13_mul, ← leg13_adjoint, ← hUeq, leg13_one, hadj, mul_assoc,
      ← mul_assoc (leg23 H Y'₀) (leg23 H Y₀), ← leg23_mul, hY'Y, leg23_one, one_mul, hZ.2.2.1])
  exact ⟨⟨hXr.1, hX_u1, hX_u2, hXr.2.2⟩, ⟨hYr.1, hY_u1, hY_u2, hYr.2.2⟩, hZeq⟩

/-- Part 4 (unitary intrinsic forward direction). -/
private lemma part4_unitary_mp
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    {Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)}
    {e₀ : H} (he₀ : ‖e₀‖ = 1) {f₀ : K}
    {X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ}
    {Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ}
    (hX : IsUnitaryRep π Δ X) (hY : IsUnitaryRep π Δ Y) :
    (∀ (h : H) (k : K),
      Commute (tensorProdRep X Y * opTensor (colRankOneH K e₀ h) 1 * (tensorProdRep X Y).adjoint)
        (opTensor (colRankOneK H f₀ k) 1)) ∧
    ∃ v : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
      InMultiplier H π v ∧
      v.adjoint * v = opTensor (rankOne e₀ e₀) 1 ∧
      leg13 K (v * v.adjoint) =
        tensorProdRep X Y * opTensor (colRankOneH K e₀ e₀) 1 * (tensorProdRep X Y).adjoint ∧
      IsDeltaImage π Δ (leg13 K v)
        (rep12 (tensorProdRep X Y) * rep13 (leg13 K v) *
          (rep12 (tensorProdRep X Y)).adjoint * rep12 (leg13 K v)) := by
  have hZadj : (tensorProdRep X Y).adjoint = leg23 H Y.adjoint * leg13 K X.adjoint := by
    rw [tensorProdRep, clm_mul_eq_comp, ContinuousLinearMap.adjoint_comp, leg13_adjoint,
      leg23_adjoint, ← clm_mul_eq_comp]
  have hTh_eq : ∀ h : H,
      tensorProdRep X Y * opTensor (colRankOneH K e₀ h) 1 * (tensorProdRep X Y).adjoint =
        leg13 K (X * opTensor (rankOne h e₀) 1 * X.adjoint) := by
    intro h
    rw [hZadj, tensorProdRep, leg13_mul, leg13_mul, leg13_opTensor, colRankOneH]
    calc (leg13 K X * leg23 H Y) * opTensor (opTensor (rankOne h e₀) 1) 1 *
            (leg23 H Y.adjoint * leg13 K X.adjoint)
        = leg13 K X * ((leg23 H Y * opTensor (opTensor (rankOne h e₀) 1) 1) *
            leg23 H Y.adjoint) * leg13 K X.adjoint := by simp only [mul_assoc]
      _ = leg13 K X * (opTensor (opTensor (rankOne h e₀) 1) 1 *
            (leg23 H Y * leg23 H Y.adjoint)) * leg13 K X.adjoint := by
          rw [(leg23_commute_opTensor_left Y (rankOne h e₀)).eq]; simp only [mul_assoc]
      _ = leg13 K X * opTensor (opTensor (rankOne h e₀) 1) 1 * leg13 K X.adjoint := by
          rw [← leg23_mul, hY.2.2.1, leg23_one, mul_one]
  have hp : opTensor (rankOne e₀ e₀) (1 : ℋ →L[ℂ] ℋ) *
      opTensor (rankOne e₀ e₀) (1 : ℋ →L[ℂ] ℋ) = opTensor (rankOne e₀ e₀) 1 := by
    rw [← opTensor_mul, rankOne_mul, inner_self_eq_norm_sq_to_K, he₀]; simp
  have hpadj : (opTensor (rankOne e₀ e₀) (1 : ℋ →L[ℂ] ℋ)).adjoint =
      opTensor (rankOne e₀ e₀) 1 := by
    rw [opTensor_adjoint, rankOne_adjoint, clm_adjoint_one]
  have hvadj : (X * opTensor (rankOne e₀ e₀) (1 : ℋ →L[ℂ] ℋ)).adjoint =
      opTensor (rankOne e₀ e₀) 1 * X.adjoint := by
    rw [clm_mul_eq_comp, ContinuousLinearMap.adjoint_comp, hpadj, ← clm_mul_eq_comp]
  refine ⟨fun h k => by
    rw [hTh_eq h]
    exact leg13_commute_opTensor_right _ (rankOne k f₀),
    X * opTensor (rankOne e₀ e₀) 1,
    inMultiplier_mul π hX.1 (inMultiplier_opTensor_one π _), ?_, ?_, ?_⟩
  · rw [hvadj, mul_assoc, ← mul_assoc X.adjoint X, hX.2.1, one_mul, hp]
  · rw [hvadj, mul_assoc, ← mul_assoc (opTensor (rankOne e₀ e₀) 1) (opTensor (rankOne e₀ e₀) 1),
      hp, ← mul_assoc, hTh_eq e₀]
  · let v := X * opTensor (rankOne e₀ e₀) (1 : ℋ →L[ℂ] ℋ)
    have hvd0 : IsDeltaImage π Δ v (rep12 X * rep13 v) := by
      have h := isDeltaImage_mul hπ hX.1 (inMultiplier_opTensor_one π _) hX.2.2.2
        (isDeltaImage_opTensor_one π Δ (rankOne e₀ e₀))
      rw [mul_assoc, ← rep13_opTensor_one (rankOne e₀ e₀), ← rep13_mul] at h
      exact h
    have hvd13 : IsDeltaImage π Δ (leg13 K v) (rep12 (leg13 K X) * rep13 (leg13 K v)) := by
      have h := isDeltaImage_leg13 (K := K) hπ hvd0
      rw [leg13_mul (rep12 X) (rep13 v), leg13_rep12, leg13_rep13] at h
      exact h
    have hrhs : rep12 (tensorProdRep X Y) * rep13 (leg13 K v) *
        (rep12 (tensorProdRep X Y)).adjoint * rep12 (leg13 K v) =
        rep12 (leg13 K X) * rep13 (leg13 K v) := by
      rw [rep12_adjoint, hZadj, tensorProdRep, rep12_mul, rep12_mul]
      have hcomm := commute_rep12_leg23_rep13_leg13 v Y
      calc (rep12 (leg13 K X) * rep12 (leg23 H Y)) * rep13 (leg13 K v) *
              (rep12 (leg23 H Y.adjoint) * rep12 (leg13 K X.adjoint)) * rep12 (leg13 K v)
          = rep12 (leg13 K X) * ((rep12 (leg23 H Y) * rep13 (leg13 K v)) *
              rep12 (leg23 H Y.adjoint)) *
              (rep12 (leg13 K X.adjoint) * rep12 (leg13 K v)) := by simp only [mul_assoc]
        _ = rep12 (leg13 K X) * (rep13 (leg13 K v) *
              (rep12 (leg23 H Y) * rep12 (leg23 H Y.adjoint))) *
              rep12 (leg13 K (X.adjoint * v)) := by
            rw [hcomm.eq, ← rep12_mul, ← leg13_mul]; simp only [mul_assoc]
        _ = rep12 (leg13 K X) * rep13 (leg13 K v) *
              rep12 (leg13 K (opTensor (rankOne e₀ e₀) 1)) := by
            rw [← rep12_mul, ← leg23_mul, hY.2.2.1, leg23_one, rep12_one, mul_one,
              show X.adjoint * v = opTensor (rankOne e₀ e₀) 1 by
                simp [v, ← mul_assoc, hX.2.1]]
        _ = rep12 (leg13 K X) * rep13 (leg13 K (v * opTensor (rankOne e₀ e₀) 1)) := by
            rw [leg13_opTensor, rep12_opTensor_one, ← rep13_opTensor_one, ← leg13_opTensor,
              mul_assoc, ← rep13_mul, ← leg13_mul]
        _ = rep12 (leg13 K X) * rep13 (leg13 K v) := by
            rw [show v * opTensor (rankOne e₀ e₀) 1 = v by simp [v, mul_assoc, hp]]
    rwa [hrhs]

/-- Part 4 (unitary intrinsic test & reconstruction). -/
private lemma part4_unitary
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    {Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)}
    {e₀ : H} (he₀ : ‖e₀‖ = 1) {f₀ : K} (hf₀ : ‖f₀‖ = 1)
    {Z : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ}
    (hZ : IsUnitaryRep π Δ Z) :
    ((∃ X Y, IsUnitaryRep π Δ X ∧ IsUnitaryRep π Δ Y ∧ Z = tensorProdRep X Y) ↔
      (∀ (h : H) (k : K),
        Commute (Z * opTensor (colRankOneH K e₀ h) 1 * Z.adjoint)
          (opTensor (colRankOneK H f₀ k) 1)) ∧
      ∃ v : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
        InMultiplier H π v ∧
        v.adjoint * v = opTensor (rankOne e₀ e₀) 1 ∧
        leg13 K (v * v.adjoint) = Z * opTensor (colRankOneH K e₀ e₀) 1 * Z.adjoint ∧
        IsDeltaImage π Δ (leg13 K v)
          (rep12 Z * rep13 (leg13 K v) * (rep12 Z).adjoint * rep12 (leg13 K v))) ∧
    (∀ v : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
      (∀ (h : H) (k : K),
        Commute (Z * opTensor (colRankOneH K e₀ h) 1 * Z.adjoint)
          (opTensor (colRankOneK H f₀ k) 1)) →
      InMultiplier H π v →
      v.adjoint * v = opTensor (rankOne e₀ e₀) 1 →
      leg13 K (v * v.adjoint) = Z * opTensor (colRankOneH K e₀ e₀) 1 * Z.adjoint →
      IsDeltaImage π Δ (leg13 K v)
        (rep12 Z * rep13 (leg13 K v) * (rep12 Z).adjoint * rep12 (leg13 K v)) →
      let Y := (embedH K ℋ e₀).adjoint ∘L (leg13 K v).adjoint ∘L Z ∘L embedH K ℋ e₀
      let X := (embedK H ℋ f₀).adjoint ∘L (Z * leg23 H Y.adjoint) ∘L embedK H ℋ f₀
      IsUnitaryRep π Δ X ∧ IsUnitaryRep π Δ Y ∧ Z = tensorProdRep X Y) :=
  ⟨⟨fun ⟨_, _, hX, hY, hZeq⟩ => hZeq ▸ part4_unitary_mp hπ he₀ hX hY,
    fun ⟨hTh, v, hvm, hvv1, hvv2, hvd⟩ =>
      ⟨_, _, part4_unitary_recon hπ he₀ hf₀ hZ v hTh hvm hvv1 hvv2 hvd⟩⟩,
    part4_unitary_recon hπ he₀ hf₀ hZ⟩

/-- Part 5 (invertible intrinsic test & reconstruction). -/
private lemma part5_invertible
    {π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)} (hπ : Function.Injective π)
    {Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)}
    {e₀ : H} (he₀ : ‖e₀‖ = 1) {f₀ : K} (hf₀ : ‖f₀‖ = 1)
    {Z Z' : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ}
    (hZ : IsRep π Δ Z) (hZ'm : InMultiplier (HilbTensor H K) π Z')
    (hZZ' : Z * Z' = 1) (hZ'Z : Z' * Z = 1) :
    ((∃ X Y, IsRep π Δ X ∧ IsRep π Δ Y ∧ Z = tensorProdRep X Y) ↔
      (∀ (h : H) (k : K),
        Commute (Z * opTensor (colRankOneH K e₀ h) 1 * Z')
          (opTensor (colRankOneK H f₀ k) 1)) ∧
      ∃ v a : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
        InMultiplier H π v ∧ InMultiplier H π a ∧
        a * v = opTensor (rankOne e₀ e₀) 1 ∧
        leg13 K (v * a) = Z * opTensor (colRankOneH K e₀ e₀) 1 * Z' ∧
        IsDeltaImage π Δ (leg13 K v)
          (rep12 Z * rep13 (leg13 K v) * rep12 Z' * rep12 (leg13 K v))) ∧
    (∀ v a : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
      (∀ (h : H) (k : K),
        Commute (Z * opTensor (colRankOneH K e₀ h) 1 * Z')
          (opTensor (colRankOneK H f₀ k) 1)) →
      InMultiplier H π v → InMultiplier H π a →
      a * v = opTensor (rankOne e₀ e₀) 1 →
      leg13 K (v * a) = Z * opTensor (colRankOneH K e₀ e₀) 1 * Z' →
      IsDeltaImage π Δ (leg13 K v)
        (rep12 Z * rep13 (leg13 K v) * rep12 Z' * rep12 (leg13 K v)) →
      let Y := (embedH K ℋ e₀).adjoint ∘L leg13 K a ∘L Z ∘L embedH K ℋ e₀
      let Y' := (embedH K ℋ e₀).adjoint ∘L Z' ∘L leg13 K v ∘L embedH K ℋ e₀
      let X := (embedK H ℋ f₀).adjoint ∘L (Z * leg23 H Y') ∘L embedK H ℋ f₀
      IsRep π Δ X ∧ IsRep π Δ Y ∧ Z = tensorProdRep X Y) := by
  have hrecon :
      ∀ v a : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
        (∀ (h : H) (k : K),
          Commute (Z * opTensor (colRankOneH K e₀ h) 1 * Z')
            (opTensor (colRankOneK H f₀ k) 1)) →
        InMultiplier H π v → InMultiplier H π a →
        a * v = opTensor (rankOne e₀ e₀) 1 →
        leg13 K (v * a) = Z * opTensor (colRankOneH K e₀ e₀) 1 * Z' →
        IsDeltaImage π Δ (leg13 K v)
          (rep12 Z * rep13 (leg13 K v) * rep12 Z' * rep12 (leg13 K v)) →
        let Y := (embedH K ℋ e₀).adjoint ∘L leg13 K a ∘L Z ∘L embedH K ℋ e₀
        let Y' := (embedH K ℋ e₀).adjoint ∘L Z' ∘L leg13 K v ∘L embedH K ℋ e₀
        let X := (embedK H ℋ f₀).adjoint ∘L (Z * leg23 H Y') ∘L embedK H ℋ f₀
        IsRep π Δ X ∧ IsRep π Δ Y ∧ Z = tensorProdRep X Y := fun v a hTh hvm ham hav hva hvd =>
    let ⟨hX, hY, hZeq, _, _⟩ :=
      part5_invertible_recon hπ he₀ hf₀ hZ hZ'm hZZ' hZ'Z hTh hvm ham hav hva hvd
    ⟨hX, hY, hZeq⟩
  refine ⟨⟨?_, ?_⟩, hrecon⟩
  · rintro ⟨X, Y, ⟨hXm, ⟨X', hX'm, hXX', hX'X⟩, hXd⟩, ⟨hYm, ⟨Y', hY'm, hYY', hY'Y⟩, hYd⟩, rfl⟩
    have hZ'_eq : Z' = leg23 H Y' * leg13 K X' := by
      have h1 : tensorProdRep X Y * (leg23 H Y' * leg13 K X') = 1 := by
        rw [tensorProdRep, mul_assoc, ← mul_assoc (leg23 H Y) (leg23 H Y'), ← leg23_mul, hYY',
          leg23_one, one_mul, ← leg13_mul, hXX', leg13_one]
      calc Z' = Z' * 1 := (mul_one _).symm
        _ = Z' * (tensorProdRep X Y * (leg23 H Y' * leg13 K X')) := by rw [h1]
        _ = (Z' * tensorProdRep X Y) * (leg23 H Y' * leg13 K X') := (mul_assoc _ _ _).symm
        _ = leg23 H Y' * leg13 K X' := by rw [hZ'Z, one_mul]
    have hTh_eq : ∀ h : H,
        tensorProdRep X Y * opTensor (colRankOneH K e₀ h) 1 * Z' =
          leg13 K (X * opTensor (rankOne h e₀) 1 * X') := by
      intro h
      rw [hZ'_eq, tensorProdRep, leg13_mul, leg13_mul, leg13_opTensor]
      change (leg13 K X * leg23 H Y) * opTensor (opTensor (rankOne h e₀) 1) 1 *
          (leg23 H Y' * leg13 K X') = _
      calc (leg13 K X * leg23 H Y) * opTensor (opTensor (rankOne h e₀) 1) 1 *
              (leg23 H Y' * leg13 K X')
          = leg13 K X * ((leg23 H Y * opTensor (opTensor (rankOne h e₀) 1) 1) *
              leg23 H Y') * leg13 K X' := by simp only [mul_assoc]
        _ = leg13 K X * (opTensor (opTensor (rankOne h e₀) 1) 1 *
              (leg23 H Y * leg23 H Y')) * leg13 K X' := by
            rw [(leg23_commute_opTensor_left Y (rankOne h e₀)).eq]; simp only [mul_assoc]
        _ = leg13 K X * opTensor (opTensor (rankOne h e₀) 1) 1 * leg13 K X' := by
            rw [← leg23_mul, hYY', leg23_one, mul_one]
    have hp : opTensor (rankOne e₀ e₀) (1 : ℋ →L[ℂ] ℋ) *
        opTensor (rankOne e₀ e₀) (1 : ℋ →L[ℂ] ℋ) = opTensor (rankOne e₀ e₀) 1 := by
      rw [← opTensor_mul, rankOne_mul, inner_self_eq_norm_sq_to_K, he₀]; simp
    refine ⟨fun h k => by
      rw [hTh_eq h]
      exact leg13_commute_opTensor_right _ (rankOne k f₀),
      X * opTensor (rankOne e₀ e₀) 1,
      opTensor (rankOne e₀ e₀) 1 * X',
      inMultiplier_mul π hXm (inMultiplier_opTensor_one π _),
      inMultiplier_mul π (inMultiplier_opTensor_one π _) hX'm, ?_, ?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc X' X, hX'X, one_mul, hp]
    · rw [mul_assoc, ← mul_assoc (opTensor (rankOne e₀ e₀) 1) (opTensor (rankOne e₀ e₀) 1),
        hp, ← mul_assoc, hTh_eq e₀]
    · let v := X * opTensor (rankOne e₀ e₀) (1 : ℋ →L[ℂ] ℋ)
      have hvd0 : IsDeltaImage π Δ v (rep12 X * rep13 v) := by
        have h := isDeltaImage_mul hπ hXm (inMultiplier_opTensor_one π _) hXd
          (isDeltaImage_opTensor_one π Δ (rankOne e₀ e₀))
        rw [mul_assoc, ← rep13_opTensor_one (rankOne e₀ e₀), ← rep13_mul] at h
        exact h
      have hvd13 : IsDeltaImage π Δ (leg13 K v) (rep12 (leg13 K X) * rep13 (leg13 K v)) := by
        have h := isDeltaImage_leg13 (K := K) hπ hvd0
        rw [leg13_mul (rep12 X) (rep13 v), leg13_rep12, leg13_rep13] at h
        exact h
      have hrhs : rep12 (tensorProdRep X Y) * rep13 (leg13 K v) *
          rep12 Z' * rep12 (leg13 K v) = rep12 (leg13 K X) * rep13 (leg13 K v) := by
        rw [hZ'_eq, tensorProdRep, rep12_mul, rep12_mul]
        have hcomm := commute_rep12_leg23_rep13_leg13 v Y
        calc (rep12 (leg13 K X) * rep12 (leg23 H Y)) * rep13 (leg13 K v) *
                (rep12 (leg23 H Y') * rep12 (leg13 K X')) * rep12 (leg13 K v)
            = rep12 (leg13 K X) * ((rep12 (leg23 H Y) * rep13 (leg13 K v)) *
                rep12 (leg23 H Y')) *
                (rep12 (leg13 K X') * rep12 (leg13 K v)) := by simp only [mul_assoc]
          _ = rep12 (leg13 K X) * (rep13 (leg13 K v) *
                (rep12 (leg23 H Y) * rep12 (leg23 H Y'))) *
                rep12 (leg13 K (X' * v)) := by
              rw [hcomm.eq, ← rep12_mul, ← leg13_mul]; simp only [mul_assoc]
          _ = rep12 (leg13 K X) * rep13 (leg13 K v) *
                rep12 (leg13 K (opTensor (rankOne e₀ e₀) 1)) := by
              rw [← rep12_mul, ← leg23_mul, hYY', leg23_one, rep12_one, mul_one,
                show X' * v = opTensor (rankOne e₀ e₀) 1 by
                  simp [v, ← mul_assoc, hX'X]]
          _ = rep12 (leg13 K X) * rep13 (leg13 K (v * opTensor (rankOne e₀ e₀) 1)) := by
              rw [leg13_opTensor, rep12_opTensor_one, ← rep13_opTensor_one, ← leg13_opTensor,
                mul_assoc, ← rep13_mul, ← leg13_mul]
          _ = rep12 (leg13 K X) * rep13 (leg13 K v) := by
              rw [show v * opTensor (rankOne e₀ e₀) 1 = v by simp [v, mul_assoc, hp]]
      rwa [hrhs]
  · rintro ⟨hTh, v, a, hvm, ham, hav, hva, hvd⟩
    exact ⟨_, _, hrecon v a hTh hvm ham hav hva hvd⟩

end MainProof

end OMA.P_mo_409294

theorem OMA.solution : type_of% @OMA.S_mo_409294.main := by
  intro A ℋ _ _ _ _ π Δ hπ _hΔ H _ _ _ K _ _ _ e₀ f₀ he₀ hf₀
  open OMA.S_mo_409294 OMA.P_mo_409294 in
  exact ⟨fun _ _ hX hY => isRep_tensorProd hπ hX hY,
    fun _ _ hX hY => isUnitaryRep_tensorProd hπ hX hY,
    fun _ _ _ _ hZ hZ'm hZZ' hZ'Z hX hX'm hXX' hX'X =>
      part2_invertible hπ he₀ hZ hZ'm hZZ' hZ'Z hX hX'm hXX' hX'X,
    fun _ _ hZ hX => part2_unitary hπ he₀ hZ hX,
    fun _ _ _ _ hZ hZ'm hZZ' hZ'Z hY hY'm hYY' hY'Y =>
      part3_invertible hπ hf₀ hZ hZ'm hZZ' hZ'Z hY hY'm hYY' hY'Y,
    fun _ _ hZ hY => part3_unitary hπ hf₀ hZ hY,
    fun _ hZ => part4_unitary hπ he₀ hf₀ hZ,
    fun _ _ hZ hZ'm hZZ' hZ'Z => part5_invertible hπ he₀ hf₀ hZ hZ'm hZZ' hZ'Z⟩

