import OMAStatements.S_mo_270723

open MeasureTheory Filter Topology
open scoped ENNReal NNReal Pointwise ComplexConjugate

namespace MO270723Proof

open OMA.S_mo_270723

section Section1_PadicMatricesAndTree

variable {p : ℕ} [Fact p.Prime]

private lemma p_pos_real : (0 : ℝ) < (p : ℝ) :=
  Nat.cast_pos.mpr (Fact.out : p.Prime).pos

private lemma one_lt_p_real : (1 : ℝ) < (p : ℝ) :=
  Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt

private lemma p_ne_zero_padic : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private lemma p_ne_zero_padicInt : (p : ℤ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private lemma norm_le_one_iff_lt_p (x : ℚ_[p]) : ‖x‖ ≤ 1 ↔ ‖x‖ < (p : ℝ) := by
  constructor
  · intro h
    exact lt_of_le_of_lt h one_lt_p_real
  · intro h
    by_cases hx : x = 0
    · simp [hx]
    · rw [Padic.norm_eq_zpow_neg_valuation hx] at h ⊢
      have hp1 : (1 : ℝ) < (p : ℝ) := one_lt_p_real
      have hv : -x.valuation < (1 : ℤ) := by
        have h1 : (p : ℝ) ^ (-x.valuation) < (p : ℝ) ^ (1 : ℤ) := by
          rwa [zpow_one]
        exact (zpow_lt_zpow_iff_right₀ hp1).mp h1
      have hle : -x.valuation ≤ (0 : ℤ) := by omega
      calc
        (p : ℝ) ^ (-x.valuation) ≤ (p : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ hp1.le hle
        _ = 1 := zpow_zero _

private lemma norm_eq_one_iff_Ioo (x : ℚ_[p]) :
    ‖x‖ = 1 ↔ (p : ℝ)⁻¹ < ‖x‖ ∧ ‖x‖ < (p : ℝ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := one_lt_p_real
  constructor
  · intro h
    rw [h]
    exact ⟨inv_lt_one_of_one_lt₀ hp1, hp1⟩
  · rintro ⟨h1, h2⟩
    have hx : x ≠ 0 := by
      intro hx0
      rw [hx0, norm_zero] at h1
      exact not_lt_of_ge (inv_nonneg.mpr p_pos_real.le) h1
    rw [Padic.norm_eq_zpow_neg_valuation hx] at h1 h2 ⊢
    have hv1 : (-1 : ℤ) < -x.valuation := by
      have : (p : ℝ) ^ (-1 : ℤ) < (p : ℝ) ^ (-x.valuation) := by simpa using h1
      exact (zpow_lt_zpow_iff_right₀ hp1).mp this
    have hv2 : -x.valuation < (1 : ℤ) := by
      have : (p : ℝ) ^ (-x.valuation) < (p : ℝ) ^ (1 : ℤ) := by simpa using h2
      exact (zpow_lt_zpow_iff_right₀ hp1).mp this
    have hv0 : -x.valuation = 0 := by omega
    rw [hv0, zpow_zero]

private lemma isOpen_norm_le_one : IsOpen {x : ℚ_[p] | ‖x‖ ≤ 1} := by
  have : {x : ℚ_[p] | ‖x‖ ≤ 1} = {x : ℚ_[p] | ‖x‖ < (p : ℝ)} := by
    ext x; exact norm_le_one_iff_lt_p x
  rw [this]
  exact isOpen_lt continuous_norm continuous_const

private lemma isOpen_norm_eq_one : IsOpen {x : ℚ_[p] | ‖x‖ = 1} := by
  have : {x : ℚ_[p] | ‖x‖ = 1} = {x : ℚ_[p] | (p : ℝ)⁻¹ < ‖x‖} ∩ {x : ℚ_[p] | ‖x‖ < (p : ℝ)} := by
    ext x; exact norm_eq_one_iff_Ioo x
  rw [this]
  exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private lemma padic_add_norm_le (x y : ℚ_[p]) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  IsUltrametricDist.norm_add_le_max x y

private lemma mk_pgl_eq_iff (A B : GL2 p) :
    QuotientGroup.mk' (Subgroup.center (GL2 p)) A =
      QuotientGroup.mk' (Subgroup.center (GL2 p)) B ↔
      ∃ u : ℚ_[p]ˣ, A * Matrix.GeneralLinearGroup.scalar (Fin 2) u = B := by
  rw [QuotientGroup.mk'_eq_mk']
  simp [Matrix.GeneralLinearGroup.center_eq_range_scalar]

private lemma mem_center_gl2_iff (M : GL2 p) :
    M ∈ Subgroup.center (GL2 p) ↔
      M.1 0 1 = 0 ∧ M.1 1 0 = 0 ∧ M.1 0 0 = M.1 1 1 := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
  constructor
  · rintro ⟨u, rfl⟩
    simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  · rintro ⟨h01, h10, hdiag⟩
    have ha : M.1 0 0 ≠ 0 := by
      intro h0
      have hdet : M.1.det = 0 := by
        rw [Matrix.det_fin_two, h0, h01, h10]; ring
      exact M.det.ne_zero (by simpa [Matrix.GeneralLinearGroup.val_det_apply] using hdet)
    refine ⟨Units.mk0 (M.1 0 0) ha, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, h01, h10, hdiag]

private lemma isClosed_center_gl2 : IsClosed (Subgroup.center (GL2 p) : Set (GL2 p)) := by
  have hEq : (Subgroup.center (GL2 p) : Set (GL2 p)) =
      {M : GL2 p | M.1 0 1 = 0} ∩ {M : GL2 p | M.1 1 0 = 0} ∩
        {M : GL2 p | M.1 0 0 = M.1 1 1} := by
    ext M; simp [mem_center_gl2_iff, and_assoc]
  rw [hEq]
  have hc : ∀ i j : Fin 2, Continuous (fun M : GL2 p => M.1 i j) := fun i j =>
    (continuous_apply j).comp (Matrix.GeneralLinearGroup.continuous_apply id continuous_id i)
  exact ((isClosed_eq (hc 0 1) continuous_const).inter
    (isClosed_eq (hc 1 0) continuous_const)).inter (isClosed_eq (hc 0 0) (hc 1 1))

private instance instT2SpacePGL2 : T2Space (PGL2 p) := by
  have : IsClosed (Subgroup.center (GL2 p) : Set (GL2 p)) := isClosed_center_gl2
  exact QuotientGroup.instT2Space

private abbrev GL2Int (p : ℕ) [Fact p.Prime] :=
  Matrix.GeneralLinearGroup (Fin 2) ℤ_[p]

private noncomputable def gl2IntToGL2 : GL2Int p →* GL2 p :=
  Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := p))

private noncomputable def gl2IntToPGL2 : GL2Int p →* PGL2 p :=
  (QuotientGroup.mk' (Subgroup.center (GL2 p))).comp gl2IntToGL2

private lemma gl2IntToGL2_apply_entry (A : GL2Int p) (i j : Fin 2) :
    (gl2IntToGL2 A).1 i j = (A.1 i j : ℚ_[p]) := rfl

private lemma mem_PGL2Int_iff (g : PGL2 p) :
    g ∈ PGL2Int p ↔ ∃ A : GL2Int p, gl2IntToPGL2 A = g := by
  simp [PGL2Int, gl2IntToPGL2, gl2IntToGL2]

private lemma mem_range_gl2IntToGL2_iff (M : GL2 p) :
    M ∈ Set.range (gl2IntToGL2 (p := p)) ↔
      (∀ i j : Fin 2, ‖M.1 i j‖ ≤ 1) ∧ ‖(M.det : ℚ_[p])‖ = 1 := by
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨fun i j => PadicInt.norm_le_one (A.1 i j), ?_⟩
    have hdet : ((gl2IntToGL2 A).det : ℚ_[p]) = ((A.det : ℤ_[p]) : ℚ_[p]) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply,
        Matrix.det_fin_two, Matrix.det_fin_two]
      rfl
    rw [hdet, ← PadicInt.norm_def, ← PadicInt.isUnit_iff]
    exact A.det.isUnit
  · rintro ⟨hent, hdet⟩
    let Amat : Matrix (Fin 2) (Fin 2) ℤ_[p] := fun i j => ⟨M.1 i j, hent i j⟩
    have hdet_coe : (Amat.det : ℚ_[p]) = M.1.det := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      rfl
    have hdet_unit : IsUnit Amat.det := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_def, hdet_coe]
      simpa [Matrix.GeneralLinearGroup.val_det_apply] using hdet
    let A : GL2Int p := Matrix.GeneralLinearGroup.mk'' Amat hdet_unit
    refine ⟨A, ?_⟩
    ext i j
    rfl

private lemma isOpen_range_gl2IntToGL2 :
    IsOpen (Set.range (gl2IntToGL2 (p := p))) := by
  have hEq : Set.range (gl2IntToGL2 (p := p)) =
      (⋂ i : Fin 2, ⋂ j : Fin 2, {M : GL2 p | ‖M.1 i j‖ ≤ 1}) ∩
        {M : GL2 p | ‖(M.det : ℚ_[p])‖ = 1} := by
    ext M
    rw [mem_range_gl2IntToGL2_iff]
    simp
  rw [hEq]
  have hc : ∀ i j : Fin 2, Continuous (fun M : GL2 p => M.1 i j) := fun i j =>
    (continuous_apply j).comp (Matrix.GeneralLinearGroup.continuous_apply id continuous_id i)
  have hcdet : Continuous (fun M : GL2 p => (M.det : ℚ_[p])) :=
    Units.continuous_val.comp Matrix.GeneralLinearGroup.continuous_det
  refine (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_).inter ?_
  · exact isOpen_norm_le_one.preimage (hc i j)
  · exact isOpen_norm_eq_one.preimage hcdet

private lemma isOpen_PGL2Int : IsOpen (PGL2Int p : Set (PGL2 p)) := by
  rw [← QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage]
  have hpre : (QuotientGroup.mk : GL2 p → PGL2 p) ⁻¹' (PGL2Int p : Set (PGL2 p)) =
      ⋃ z : Subgroup.center (GL2 p), (fun M => z.1 * M) '' Set.range (gl2IntToGL2 (p := p)) := by
    ext M
    simp only [Set.mem_preimage, SetLike.mem_coe, mem_PGL2Int_iff, Set.mem_iUnion, Set.mem_image,
      Set.mem_range]
    constructor
    · rintro ⟨A, hA⟩
      have hmk : QuotientGroup.mk' (Subgroup.center (GL2 p)) (gl2IntToGL2 A) =
          QuotientGroup.mk' (Subgroup.center (GL2 p)) M := hA
      rw [QuotientGroup.mk'_eq_mk'] at hmk
      rcases hmk with ⟨z, hz, hmul⟩
      refine ⟨⟨z, hz⟩, gl2IntToGL2 A, ⟨A, rfl⟩, ?_⟩
      rw [← hmul, Subgroup.mem_center_iff.mp hz]
    · rintro ⟨⟨z, hz⟩, _, ⟨A, rfl⟩, rfl⟩
      refine ⟨A, ?_⟩
      show QuotientGroup.mk' (Subgroup.center (GL2 p)) (gl2IntToGL2 A) =
        QuotientGroup.mk' (Subgroup.center (GL2 p)) (z * gl2IntToGL2 A)
      rw [QuotientGroup.mk'_eq_mk']
      exact ⟨z, hz, Subgroup.mem_center_iff.mp hz (gl2IntToGL2 A)⟩
  rw [hpre]
  exact isOpen_iUnion fun z => (Homeomorph.mulLeft z.1).isOpenMap _ isOpen_range_gl2IntToGL2

private instance instCompactSpaceGL2Int : CompactSpace (GL2Int p) := by
  have : CompactSpace (Matrix (Fin 2) (Fin 2) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[p]))
  have : CompactSpace (Matrix (Fin 2) (Fin 2) ℤ_[p])ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.compactSpace
  let f : GL2Int p → Matrix (Fin 2) (Fin 2) ℤ_[p] × (Matrix (Fin 2) (Fin 2) ℤ_[p])ᵐᵒᵖ :=
    Units.embedProduct _
  have hf_emb : Topology.IsClosedEmbedding f := by
    refine ⟨Units.isEmbedding_embedProduct, ?_⟩
    have hrange : Set.range f =
        {q | q.1 * q.2.unop = 1} ∩ {q | q.2.unop * q.1 = 1} := by
      ext ⟨A, B⟩
      simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨U, hU⟩
        have h1 : U.1 = A := congrArg Prod.fst hU
        have h2 : MulOpposite.op U.2 = B := congrArg Prod.snd hU
        rw [← h1, ← h2]
        exact ⟨U.val_inv, U.inv_val⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨A, B.unop, h1, h2⟩, Prod.ext rfl (MulOpposite.op_unop B)⟩
    rw [hrange]
    have hc1 : Continuous (fun q : Matrix (Fin 2) (Fin 2) ℤ_[p] ×
        (Matrix (Fin 2) (Fin 2) ℤ_[p])ᵐᵒᵖ => q.1) := continuous_fst
    have hc2 : Continuous (fun q : Matrix (Fin 2) (Fin 2) ℤ_[p] ×
        (Matrix (Fin 2) (Fin 2) ℤ_[p])ᵐᵒᵖ => q.2.unop) :=
      MulOpposite.continuous_unop.comp continuous_snd
    exact (isClosed_eq (hc1.mul hc2) continuous_const).inter
      (isClosed_eq (hc2.mul hc1) continuous_const)
  exact hf_emb.compactSpace

private lemma isCompact_PGL2Int : IsCompact (PGL2Int p : Set (PGL2 p)) := by
  have hcont : Continuous (gl2IntToPGL2 (p := p)) := by
    have hc1 : Continuous (PadicInt.Coe.ringHom (p := p)) := continuous_subtype_val
    exact QuotientGroup.continuous_mk.comp hc1.generalLinearGroup_map
  have hrange : (PGL2Int p : Set (PGL2 p)) = Set.range (gl2IntToPGL2 (p := p)) := by
    ext g; simp [mem_PGL2Int_iff]
  rw [hrange]
  exact isCompact_range hcont

private instance instLocallyCompactSpacePGL2 : LocallyCompactSpace (PGL2 p) :=
  isCompact_PGL2Int.locallyCompactSpace_of_mem_nhds_of_group
    (isOpen_PGL2Int.mem_nhds (PGL2Int p).one_mem)

private instance instSecondCountableTopologyPGL2 : SecondCountableTopology (PGL2 p) := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℚ_[p]))
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℚ_[p])ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  have : SecondCountableTopology (GL2 p) :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  exact QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.secondCountableTopology
    QuotientGroup.isOpenQuotientMap_mk.isOpenMap

-- Maximum entry norm and Cartan / Smith normal form for GL(2, Q_p)
private noncomputable def maxNorm (M : GL2 p) : ℝ :=
  max (max ‖M.1 0 0‖ ‖M.1 0 1‖) (max ‖M.1 1 0‖ ‖M.1 1 1‖)

private lemma norm_entry_le_maxNorm (M : GL2 p) (i j : Fin 2) :
    ‖M.1 i j‖ ≤ maxNorm M := by
  fin_cases i <;> fin_cases j <;> simp [maxNorm]

private lemma exists_entry_eq_maxNorm (M : GL2 p) :
    ∃ i j : Fin 2, ‖M.1 i j‖ = maxNorm M := by
  unfold maxNorm
  rcases max_choice (max ‖M.1 0 0‖ ‖M.1 0 1‖) (max ‖M.1 1 0‖ ‖M.1 1 1‖) with h | h
  · rw [h]
    rcases max_choice ‖M.1 0 0‖ ‖M.1 0 1‖ with h1 | h1
    · exact ⟨0, 0, h1.symm⟩
    · exact ⟨0, 1, h1.symm⟩
  · rw [h]
    rcases max_choice ‖M.1 1 0‖ ‖M.1 1 1‖ with h1 | h1
    · exact ⟨1, 0, h1.symm⟩
    · exact ⟨1, 1, h1.symm⟩

private lemma maxNorm_pos (M : GL2 p) : 0 < maxNorm M := by
  by_contra hle
  push Not at hle
  have hz : ∀ i j, M.1 i j = 0 := fun i j =>
    norm_eq_zero.mp (le_antisymm ((norm_entry_le_maxNorm M i j).trans hle) (norm_nonneg _))
  have hdet : M.1.det = 0 := by rw [Matrix.det_fin_two, hz 0 0, hz 0 1]; ring
  exact M.det.ne_zero (by simpa [Matrix.GeneralLinearGroup.val_det_apply] using hdet)

private lemma maxNorm_scalar_mul (u : ℚ_[p]ˣ) (M : GL2 p) :
    maxNorm (Matrix.GeneralLinearGroup.scalar (Fin 2) u * M) = ‖(u : ℚ_[p])‖ * maxNorm M := by
  have hu : 0 ≤ ‖(u : ℚ_[p])‖ := norm_nonneg _
  have hent : ∀ i j : Fin 2,
      ‖(Matrix.GeneralLinearGroup.scalar (Fin 2) u * M).1 i j‖ = ‖(u : ℚ_[p])‖ * ‖M.1 i j‖ := by
    intro i j
    have hmul : (Matrix.GeneralLinearGroup.scalar (Fin 2) u * M).1 i j = (u : ℚ_[p]) * M.1 i j := by
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
          Matrix.scalar_apply]
    rw [hmul, norm_mul]
  simp only [maxNorm, hent, ← mul_max_of_nonneg _ _ hu]

private lemma maxNorm_mul_le_of_int_left (A : GL2Int p) (M : GL2 p) :
    maxNorm (gl2IntToGL2 A * M) ≤ maxNorm M := by
  have hEntry : ∀ i j : Fin 2, ‖(gl2IntToGL2 A * M).1 i j‖ ≤ maxNorm M := by
    intro i j
    have hmul : (gl2IntToGL2 A * M).1 i j =
        (A.1 i 0 : ℚ_[p]) * M.1 0 j + (A.1 i 1 : ℚ_[p]) * M.1 1 j := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, gl2IntToGL2_apply_entry]
    rw [hmul]
    refine (padic_add_norm_le _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans
        (norm_entry_le_maxNorm M 0 j)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans
        (norm_entry_le_maxNorm M 1 j)
  unfold maxNorm
  exact max_le (max_le (hEntry 0 0) (hEntry 0 1)) (max_le (hEntry 1 0) (hEntry 1 1))

private lemma maxNorm_mul_le_of_int_right (M : GL2 p) (A : GL2Int p) :
    maxNorm (M * gl2IntToGL2 A) ≤ maxNorm M := by
  have hEntry : ∀ i j : Fin 2, ‖(M * gl2IntToGL2 A).1 i j‖ ≤ maxNorm M := by
    intro i j
    have hmul : (M * gl2IntToGL2 A).1 i j =
        M.1 i 0 * (A.1 0 j : ℚ_[p]) + M.1 i 1 * (A.1 1 j : ℚ_[p]) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, gl2IntToGL2_apply_entry]
    rw [hmul]
    refine (padic_add_norm_le _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans
        (norm_entry_le_maxNorm M i 0)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans
        (norm_entry_le_maxNorm M i 1)
  unfold maxNorm
  exact max_le (max_le (hEntry 0 0) (hEntry 0 1)) (max_le (hEntry 1 0) (hEntry 1 1))

private lemma maxNorm_int_mul (A : GL2Int p) (M : GL2 p) :
    maxNorm (gl2IntToGL2 A * M) = maxNorm M := by
  refine le_antisymm (maxNorm_mul_le_of_int_left A M) ?_
  have h := maxNorm_mul_le_of_int_left A⁻¹ (gl2IntToGL2 A * M)
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at h

private lemma maxNorm_mul_int (M : GL2 p) (A : GL2Int p) :
    maxNorm (M * gl2IntToGL2 A) = maxNorm M := by
  refine le_antisymm (maxNorm_mul_le_of_int_right M A) ?_
  have h := maxNorm_mul_le_of_int_right (M * gl2IntToGL2 A) A⁻¹
  rwa [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at h

private noncomputable def normRatio (M : GL2 p) : ℝ :=
  ‖(M.det : ℚ_[p])‖ / (maxNorm M) ^ 2

private lemma normRatio_scalar_mul (u : ℚ_[p]ˣ) (M : GL2 p) :
    normRatio (Matrix.GeneralLinearGroup.scalar (Fin 2) u * M) = normRatio M := by
  unfold normRatio
  have hdet : ((Matrix.GeneralLinearGroup.scalar (Fin 2) u * M).det : ℚ_[p]) =
      (u : ℚ_[p]) ^ 2 * (M.det : ℚ_[p]) := by
    simp [map_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
  rw [hdet, norm_mul, norm_pow, maxNorm_scalar_mul, mul_pow]
  have hu : ‖(u : ℚ_[p])‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr u.ne_zero)
  field_simp [hu]

private lemma normRatio_int_mul (A : GL2Int p) (M : GL2 p) :
    normRatio (gl2IntToGL2 A * M) = normRatio M := by
  unfold normRatio
  have hdetA : ‖((gl2IntToGL2 A).det : ℚ_[p])‖ = 1 :=
    (mem_range_gl2IntToGL2_iff (gl2IntToGL2 A)).mp ⟨A, rfl⟩ |>.2
  rw [map_mul, Units.val_mul, norm_mul, hdetA, one_mul, maxNorm_int_mul]

private lemma normRatio_mul_int (M : GL2 p) (A : GL2Int p) :
    normRatio (M * gl2IntToGL2 A) = normRatio M := by
  unfold normRatio
  have hdetA : ‖((gl2IntToGL2 A).det : ℚ_[p])‖ = 1 :=
    (mem_range_gl2IntToGL2_iff (gl2IntToGL2 A)).mp ⟨A, rfl⟩ |>.2
  rw [map_mul, Units.val_mul, norm_mul, hdetA, mul_one, maxNorm_mul_int]

private noncomputable def diagMat (p : ℕ) [Fact p.Prime] (m : ℕ) : GL2 p :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℚ_[p]), 0; 0, (p : ℚ_[p]) ^ m] (by
    simp [Matrix.det_fin_two, pow_ne_zero m p_ne_zero_padic])

private lemma diagMat_val (m : ℕ) :
    (diagMat p m).1 = !![(1 : ℚ_[p]), 0; 0, (p : ℚ_[p]) ^ m] := rfl

private noncomputable def diagPGL (p : ℕ) [Fact p.Prime] (m : ℕ) : PGL2 p :=
  QuotientGroup.mk' (Subgroup.center (GL2 p)) (diagMat p m)

private lemma normRatio_diagMat (m : ℕ) :
    normRatio (diagMat p m) = (p : ℝ) ^ (-m : ℤ) := by
  unfold normRatio maxNorm
  have hp1 : ((p : ℝ) ^ m)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ one_lt_p_real.le)
  have hmax : max (max ‖(diagMat p m).1 0 0‖ ‖(diagMat p m).1 0 1‖)
      (max ‖(diagMat p m).1 1 0‖ ‖(diagMat p m).1 1 1‖) = 1 := by
    rw [diagMat_val]
    simp [hp1]
  have hdet : ‖((diagMat p m).det : ℚ_[p])‖ = (p : ℝ) ^ (-m : ℤ) := by
    have : ((diagMat p m).det : ℚ_[p]) = (p : ℚ_[p]) ^ m := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, diagMat_val, Matrix.det_fin_two]
      simp
    rw [this, Padic.norm_p_pow]
  rw [hmax, hdet]
  simp

private noncomputable def swapInt : GL2Int p :=
  Matrix.GeneralLinearGroup.mk'' !![(0 : ℤ_[p]), 1; 1, 0] (by
    simp [Matrix.det_fin_two])

private lemma swapInt_val : (swapInt (p := p)).1 = !![(0 : ℤ_[p]), 1; 1, 0] := rfl

private noncomputable def lowerInt (c : ℤ_[p]) : GL2Int p :=
  Matrix.GeneralLinearGroup.mk'' !![(1 : ℤ_[p]), 0; c, 1] (by
    simp [Matrix.det_fin_two])

private lemma lowerInt_val (c : ℤ_[p]) : (lowerInt c).1 = !![(1 : ℤ_[p]), 0; c, 1] := rfl

private noncomputable def upperInt (b : ℤ_[p]) : GL2Int p :=
  Matrix.GeneralLinearGroup.mk'' !![(1 : ℤ_[p]), b; 0, 1] (by
    simp [Matrix.det_fin_two])

private lemma upperInt_val (b : ℤ_[p]) : (upperInt b).1 = !![(1 : ℤ_[p]), b; 0, 1] := rfl

private noncomputable def diagUnitInt (u v : ℤ_[p]ˣ) : GL2Int p :=
  Matrix.GeneralLinearGroup.mk'' !![(u : ℤ_[p]), 0; 0, (v : ℤ_[p])] (by
    simp [Matrix.det_fin_two, u.isUnit.mul v.isUnit])

private lemma diagUnitInt_val (u v : ℤ_[p]ˣ) :
    (diagUnitInt u v).1 = !![(u : ℤ_[p]), 0; 0, (v : ℤ_[p])] := rfl

private lemma cartan_decomp (g : PGL2 p) :
    ∃ k₁ ∈ PGL2Int p, ∃ k₂ ∈ PGL2Int p, ∃ m : ℕ,
      g = k₁ * diagPGL p m * k₂ := by
  induction g using QuotientGroup.induction_on with
  | H M =>
    obtain ⟨i₀, j₀, hij⟩ := exists_entry_eq_maxNorm M
    have hu_ne : M.1 i₀ j₀ ≠ 0 := norm_ne_zero_iff.mp (hij.trans_ne (maxNorm_pos M).ne')
    let u : ℚ_[p]ˣ := Units.mk0 (M.1 i₀ j₀) hu_ne
    let N : GL2 p := Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹ * M
    have hN_mul : ∀ i j : Fin 2, N.1 i j = (M.1 i₀ j₀)⁻¹ * M.1 i j := by
      intro i j
      have hsc : (Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹).1 =
          Matrix.scalar (Fin 2) ((u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) := rfl
      have huinv : ((u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) = (M.1 i₀ j₀)⁻¹ := by
        simp [u]
      change ((Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹).1 * M.1) i j = _
      rw [hsc, huinv]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]
    have hN_ent : ∀ i j : Fin 2, ‖N.1 i j‖ ≤ 1 := by
      intro i j
      rw [hN_mul i j, norm_mul, norm_inv, hij]
      exact inv_mul_le_one_of_le₀ (norm_entry_le_maxNorm M i j) (maxNorm_pos M).le
    have hN_i₀j₀ : ‖N.1 i₀ j₀‖ = 1 := by
      rw [hN_mul i₀ j₀, inv_mul_cancel₀ hu_ne, norm_one]
    let A : Matrix (Fin 2) (Fin 2) ℤ_[p] := fun i j => ⟨N.1 i j, hN_ent i j⟩
    have hA_unit : IsUnit (A i₀ j₀) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_def]; exact hN_i₀j₀
    let L₁ : GL2Int p := if i₀ = 0 then 1 else swapInt
    let R₁ : GL2Int p := if j₀ = 0 then 1 else swapInt
    let A₁ : Matrix (Fin 2) (Fin 2) ℤ_[p] := L₁.1 * A * R₁.1
    have hA₁_00 : IsUnit (A₁ 0 0) := by
      have hEq : A₁ 0 0 = A i₀ j₀ := by
        fin_cases i₀ <;> fin_cases j₀ <;>
          simp [A₁, L₁, R₁, swapInt_val, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      rw [hEq]; exact hA_unit
    let u₀ : ℤ_[p]ˣ := hA₁_00.unit
    have hu₀ : (u₀ : ℤ_[p]) = A₁ 0 0 := hA₁_00.unit_spec
    let L₂ : GL2Int p := lowerInt (-(A₁ 1 0 * (u₀⁻¹ : ℤ_[p]ˣ)))
    let R₂ : GL2Int p := upperInt (-((u₀⁻¹ : ℤ_[p]ˣ) * A₁ 0 1))
    let A₂ : Matrix (Fin 2) (Fin 2) ℤ_[p] := L₂.1 * A₁ * R₂.1
    have hA₂_00 : A₂ 0 0 = (u₀ : ℤ_[p]) := by
      simp only [A₂, L₂, R₂, lowerInt_val, upperInt_val, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_zero, add_zero, one_mul, zero_mul, hu₀]
    have hA₂_10 : A₂ 1 0 = 0 := by
      simp only [A₂, L₂, R₂, lowerInt_val, upperInt_val, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_zero, add_zero, one_mul]
      rw [← hu₀, neg_mul, mul_assoc, Units.inv_mul, mul_one, neg_add_cancel]
    have hA₂_01 : A₂ 0 1 = 0 := by
      simp only [A₂, L₂, R₂, lowerInt_val, upperInt_val, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, add_zero, one_mul, zero_mul]
      rw [← hu₀, mul_neg, ← mul_assoc, Units.mul_inv, one_mul, neg_add_cancel]
    have hA₂_det_ne : A₂.det ≠ 0 := by
      have hA_det_ne : A.det ≠ 0 := by
        intro h0
        have : N.1.det = 0 := by
          have : (A.det : ℚ_[p]) = N.1.det := by
            rw [Matrix.det_fin_two, Matrix.det_fin_two]; rfl
          rw [← this, h0, PadicInt.coe_zero]
        exact N.det.ne_zero (by simpa [Matrix.GeneralLinearGroup.val_det_apply] using this)
      have hA₁_det_ne : A₁.det ≠ 0 := by
        simp only [A₁, Matrix.det_mul]
        exact mul_ne_zero (mul_ne_zero L₁.det.ne_zero hA_det_ne) R₁.det.ne_zero
      simp only [A₂, Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero L₂.det.ne_zero hA₁_det_ne) R₂.det.ne_zero
    have hA₂_11_ne : A₂ 1 1 ≠ 0 := by
      intro h0
      apply hA₂_det_ne
      rw [Matrix.det_fin_two, h0, hA₂_01]; ring
    let v₁ : ℤ_[p]ˣ := PadicInt.unitCoeff hA₂_11_ne
    let m : ℕ := (A₂ 1 1).valuation
    have hA₂_11_eq : A₂ 1 1 = (v₁ : ℤ_[p]) * (p : ℤ_[p]) ^ m :=
      PadicInt.unitCoeff_spec hA₂_11_ne
    let L₃ : GL2Int p := diagUnitInt u₀⁻¹ v₁⁻¹
    have hL₃A₂ : L₃.1 * A₂ = !![(1 : ℤ_[p]), 0; 0, (p : ℤ_[p]) ^ m] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [L₃, diagUnitInt_val, Matrix.mul_apply, Fin.sum_univ_two, hA₂_00, hA₂_10, hA₂_01,
          hA₂_11_eq, ← mul_assoc]
    let L : GL2Int p := L₃ * L₂ * L₁
    let R : GL2Int p := R₁ * R₂
    have hGL : gl2IntToGL2 L * N * gl2IntToGL2 R = diagMat p m := by
      apply Units.ext
      ext i j
      have hMat : L.1 * A * R.1 = L₃.1 * A₂ := by
        simp only [L, R, A₂, A₁, Units.val_mul, Matrix.mul_assoc]
      have hLHS : (gl2IntToGL2 L * N * gl2IntToGL2 R).1 i j =
          ((L.1 * A * R.1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) i j : ℚ_[p]) := by
        simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, gl2IntToGL2_apply_entry]
        rfl
      rw [hLHS, hMat, hL₃A₂, diagMat_val]
      fin_cases i <;> fin_cases j <;> simp
    refine ⟨gl2IntToPGL2 L⁻¹, (mem_PGL2Int_iff _).mpr ⟨L⁻¹, rfl⟩,
      gl2IntToPGL2 R⁻¹, (mem_PGL2Int_iff _).mpr ⟨R⁻¹, rfl⟩, m, ?_⟩
    have hN_mk : QuotientGroup.mk' (Subgroup.center (GL2 p)) N =
        QuotientGroup.mk' (Subgroup.center (GL2 p)) M := by
      rw [mk_pgl_eq_iff]
      refine ⟨u, ?_⟩
      simp only [N, mul_assoc]
      have hu_center : Matrix.GeneralLinearGroup.scalar (Fin 2) u ∈ Subgroup.center (GL2 p) := by
        rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
        exact ⟨u, rfl⟩
      have hcomm := Subgroup.mem_center_iff.mp hu_center
      rw [hcomm M, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    have hPGL : gl2IntToPGL2 L * QuotientGroup.mk' (Subgroup.center (GL2 p)) M * gl2IntToPGL2 R =
        diagPGL p m := by
      rw [← hN_mk]
      exact congrArg (QuotientGroup.mk' (Subgroup.center (GL2 p))) hGL
    calc
      (QuotientGroup.mk M : PGL2 p) =
          QuotientGroup.mk' (Subgroup.center (GL2 p)) M := rfl
      _ = (gl2IntToPGL2 L)⁻¹ * (gl2IntToPGL2 L * QuotientGroup.mk' (Subgroup.center (GL2 p)) M *
          gl2IntToPGL2 R) * (gl2IntToPGL2 R)⁻¹ := by
          simp [mul_assoc]
      _ = gl2IntToPGL2 L⁻¹ * diagPGL p m * gl2IntToPGL2 R⁻¹ := by
          rw [hPGL, map_inv, map_inv]

-- Section 1b: Distance function btDist0, Iwahori subgroup, and Bruhat-Tits Tree structure

private lemma omegaPGL_mul_self : omegaPGL p * omegaPGL p = 1 := by
  show QuotientGroup.mk' (Subgroup.center (GL2 p)) (omegaMat p * omegaMat p) = 1
  rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk',
    Matrix.GeneralLinearGroup.center_eq_range_scalar]
  refine ⟨Units.mk0 (p : ℚ_[p]) p_ne_zero_padic, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [omegaMat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.natCast_apply]

private lemma omegaPGL_inv : (omegaPGL p)⁻¹ = omegaPGL p :=
  inv_eq_iff_mul_eq_one.mpr omegaPGL_mul_self

private lemma omegaPGL_eq_diag_mul_swap :
    omegaPGL p = diagPGL p 1 * gl2IntToPGL2 swapInt := by
  show QuotientGroup.mk' (Subgroup.center (GL2 p)) (omegaMat p) =
    QuotientGroup.mk' (Subgroup.center (GL2 p)) (diagMat p 1 * gl2IntToGL2 swapInt)
  congr 1
  apply Units.ext
  ext i j
  have h1 : (omegaMat p).1 = !![(0 : ℚ_[p]), 1; (p : ℚ_[p]), 0] := rfl
  have h2 : (gl2IntToGL2 (swapInt (p := p))).1 = !![(0 : ℚ_[p]), 1; 1, 0] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [gl2IntToGL2_apply_entry, swapInt_val]
  rw [Units.val_mul, h1, diagMat_val, h2]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def normRatioPGL (g : PGL2 p) : ℝ :=
  Quotient.liftOn' g normRatio (by
    intro A B hAB
    rw [QuotientGroup.leftRel_apply, Matrix.GeneralLinearGroup.center_eq_range_scalar] at hAB
    rcases hAB with ⟨u, hu⟩
    have hB : B = Matrix.GeneralLinearGroup.scalar (Fin 2) u * A := by
      have hcomm := Subgroup.mem_center_iff.mp (show Matrix.GeneralLinearGroup.scalar (Fin 2) u ∈
        Subgroup.center (GL2 p) by
          rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨u, rfl⟩) A
      calc
        B = A * (A⁻¹ * B) := by simp
        _ = A * Matrix.GeneralLinearGroup.scalar (Fin 2) u := by rw [← hu]
        _ = Matrix.GeneralLinearGroup.scalar (Fin 2) u * A := hcomm
    rw [hB, normRatio_scalar_mul])

private lemma normRatioPGL_mk (M : GL2 p) :
    normRatioPGL (QuotientGroup.mk' (Subgroup.center (GL2 p)) M) = normRatio M := rfl

private lemma normRatioPGL_K_mul (k : PGL2 p) (hk : k ∈ PGL2Int p) (g : PGL2 p) :
    normRatioPGL (k * g) = normRatioPGL g := by
  rcases (mem_PGL2Int_iff k).mp hk with ⟨A, rfl⟩
  induction g using QuotientGroup.induction_on with
  | H M =>
    change normRatioPGL (QuotientGroup.mk' _ (gl2IntToGL2 A * M)) =
      normRatioPGL (QuotientGroup.mk' _ M)
    rw [normRatioPGL_mk, normRatioPGL_mk, normRatio_int_mul]

private lemma normRatioPGL_mul_K (g : PGL2 p) (k : PGL2 p) (hk : k ∈ PGL2Int p) :
    normRatioPGL (g * k) = normRatioPGL g := by
  rcases (mem_PGL2Int_iff k).mp hk with ⟨A, rfl⟩
  induction g using QuotientGroup.induction_on with
  | H M =>
    change normRatioPGL (QuotientGroup.mk' _ (M * gl2IntToGL2 A)) =
      normRatioPGL (QuotientGroup.mk' _ M)
    rw [normRatioPGL_mk, normRatioPGL_mk, normRatio_mul_int]

private lemma normRatioPGL_diagPGL (m : ℕ) :
    normRatioPGL (diagPGL p m) = (p : ℝ) ^ (-m : ℤ) :=
  normRatio_diagMat m

private lemma cartan_m_unique {k₁ k₂ k₃ k₄ : PGL2 p} {m₁ m₂ : ℕ}
    (hk₁ : k₁ ∈ PGL2Int p) (hk₂ : k₂ ∈ PGL2Int p)
    (hk₃ : k₃ ∈ PGL2Int p) (hk₄ : k₄ ∈ PGL2Int p)
    (h : k₁ * diagPGL p m₁ * k₂ = k₃ * diagPGL p m₂ * k₄) : m₁ = m₂ := by
  have hr := congrArg (normRatioPGL (p := p)) h
  rw [normRatioPGL_mul_K _ _ hk₂, normRatioPGL_K_mul _ hk₁, normRatioPGL_diagPGL,
    normRatioPGL_mul_K _ _ hk₄, normRatioPGL_K_mul _ hk₃, normRatioPGL_diagPGL] at hr
  have hneg : (-m₁ : ℤ) = (-m₂ : ℤ) := (zpow_right_injective₀ p_pos_real one_lt_p_real.ne') hr
  omega

private noncomputable def btDist0PGL (g : PGL2 p) : ℕ :=
  (cartan_decomp g).choose_spec.2.choose_spec.2.choose

private lemma btDist0PGL_spec (g : PGL2 p) :
    ∃ k₁ ∈ PGL2Int p, ∃ k₂ ∈ PGL2Int p, g = k₁ * diagPGL p (btDist0PGL g) * k₂ := by
  let h := cartan_decomp g
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1,
    h.choose_spec.2.choose_spec.2.choose_spec⟩

private lemma btDist0PGL_eq_of_decomp {g k₁ k₂ : PGL2 p} {m : ℕ}
    (hk₁ : k₁ ∈ PGL2Int p) (hk₂ : k₂ ∈ PGL2Int p) (h : g = k₁ * diagPGL p m * k₂) :
    btDist0PGL g = m := by
  obtain ⟨k₃, hk₃, k₄, hk₄, h'⟩ := btDist0PGL_spec g
  exact cartan_m_unique hk₃ hk₄ hk₁ hk₂ (h'.symm.trans h)

private lemma normRatioPGL_eq_zpow_btDist0PGL (g : PGL2 p) :
    normRatioPGL g = (p : ℝ) ^ (-(btDist0PGL g : ℤ)) := by
  obtain ⟨k₁, hk₁, k₂, hk₂, h⟩ := btDist0PGL_spec g
  conv_lhs => rw [h]
  rw [normRatioPGL_mul_K _ _ hk₂, normRatioPGL_K_mul _ hk₁, normRatioPGL_diagPGL]

private lemma btDist0PGL_eq_of_normRatioPGL {g : PGL2 p} {m : ℕ}
    (h : normRatioPGL g = (p : ℝ) ^ (-m : ℤ)) : btDist0PGL g = m := by
  rw [normRatioPGL_eq_zpow_btDist0PGL] at h
  have hneg : (-(btDist0PGL g : ℤ)) = (-m : ℤ) :=
    (zpow_right_injective₀ p_pos_real one_lt_p_real.ne') h
  omega

private lemma btDist0PGL_mul_K (g : PGL2 p) (k : PGL2 p) (hk : k ∈ PGL2Int p) :
    btDist0PGL (g * k) = btDist0PGL g := by
  apply btDist0PGL_eq_of_normRatioPGL
  rw [normRatioPGL_mul_K _ _ hk, normRatioPGL_eq_zpow_btDist0PGL]

private lemma btDist0PGL_K_mul (k : PGL2 p) (hk : k ∈ PGL2Int p) (g : PGL2 p) :
    btDist0PGL (k * g) = btDist0PGL g := by
  apply btDist0PGL_eq_of_normRatioPGL
  rw [normRatioPGL_K_mul _ hk, normRatioPGL_eq_zpow_btDist0PGL]

private noncomputable def btDist0 (x : BTVertex p) : ℕ :=
  Quotient.liftOn' x btDist0PGL (by
    intro g₁ g₂ h
    rw [QuotientGroup.leftRel_apply] at h
    have : g₂ = g₁ * (g₁⁻¹ * g₂) := by simp
    rw [this, btDist0PGL_mul_K _ _ h])

private lemma btDist0_mk (g : PGL2 p) : btDist0 (g : BTVertex p) = btDist0PGL g := rfl

private lemma btDist0_smul_K {k : PGL2 p} (hk : k ∈ PGL2Int p) (x : BTVertex p) :
    btDist0 (k • x) = btDist0 x := by
  induction x using QuotientGroup.induction_on with
  | H g => exact btDist0PGL_K_mul k hk g

private lemma btDist0_diagPGL (m : ℕ) :
    btDist0 ((diagPGL p m : PGL2 p) : BTVertex p) = m :=
  btDist0PGL_eq_of_decomp (PGL2Int p).one_mem (PGL2Int p).one_mem (by simp)

private noncomputable def v₀ (p : ℕ) [Fact p.Prime] : BTVertex p := ((1 : PGL2 p) : BTVertex p)
private noncomputable def v₁ (p : ℕ) [Fact p.Prime] : BTVertex p := ((omegaPGL p : PGL2 p) : BTVertex p)

private lemma btDist0_v₀ : btDist0 (v₀ p) = 0 := by
  change btDist0PGL (1 : PGL2 p) = 0
  have h1 : diagPGL p 0 = 1 := by
    show QuotientGroup.mk' (Subgroup.center (GL2 p)) (diagMat p 0) = 1
    have : diagMat p 0 = 1 := by
      apply Units.ext; ext i j
      rw [diagMat_val]; fin_cases i <;> fin_cases j <;> simp
    rw [this, map_one]
  exact btDist0PGL_eq_of_decomp (PGL2Int p).one_mem (PGL2Int p).one_mem (by simp [h1])

private lemma btDist0_eq_zero_iff (x : BTVertex p) : btDist0 x = 0 ↔ x = v₀ p := by
  constructor
  · induction x using QuotientGroup.induction_on with
    | H g =>
      intro h0
      obtain ⟨k₁, hk₁, k₂, hk₂, hdec⟩ := btDist0PGL_spec g
      rw [btDist0_mk] at h0
      rw [h0] at hdec
      have hd0 : diagPGL p 0 = 1 := by
        show QuotientGroup.mk' (Subgroup.center (GL2 p)) (diagMat p 0) = 1
        have : diagMat p 0 = 1 := by
          apply Units.ext; ext i j
          rw [diagMat_val]; fin_cases i <;> fin_cases j <;> simp
        rw [this, map_one]
      rw [hd0, mul_one] at hdec
      change (g : BTVertex p) = ((1 : PGL2 p) : BTVertex p)
      rw [QuotientGroup.eq, mul_one, inv_mem_iff, hdec]
      exact (PGL2Int p).mul_mem hk₁ hk₂
  · rintro rfl; exact btDist0_v₀

private lemma btAdj_smul_iff (g : PGL2 p) (x y : BTVertex p) :
    btAdj p (g • x) (g • y) ↔ btAdj p x y := by
  constructor
  · rintro ⟨g₁, g₂, h₁, h₂, k₁, hk₁, k₂, hk₂, hmul⟩
    refine ⟨g⁻¹ * g₁, g⁻¹ * g₂, ?_, ?_, k₁, hk₁, k₂, hk₂, ?_⟩
    · change g⁻¹ • (g₁ : BTVertex p) = x; rw [h₁, inv_smul_smul]
    · change g⁻¹ • (g₂ : BTVertex p) = y; rw [h₂, inv_smul_smul]
    · rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc g, mul_inv_cancel, one_mul]; exact hmul
  · rintro ⟨g₁, g₂, h₁, h₂, k₁, hk₁, k₂, hk₂, hmul⟩
    refine ⟨g * g₁, g * g₂, ?_, ?_, k₁, hk₁, k₂, hk₂, ?_⟩
    · change g • (g₁ : BTVertex p) = g • x; rw [h₁]
    · change g • (g₂ : BTVertex p) = g • y; rw [h₂]
    · rw [mul_inv_rev, mul_assoc, ← mul_assoc g⁻¹, inv_mul_cancel, one_mul]; exact hmul

private lemma btAdj_v₀_iff (x : BTVertex p) : btAdj p (v₀ p) x ↔ btDist0 x = 1 := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    constructor
    · rintro ⟨g₁, g₂, h₁, h₂, k₁, hk₁, k₂, hk₂, hmul⟩
      have hg₁ : g₁ ∈ PGL2Int p := by
        have : ((1 : PGL2 p) : BTVertex p) = (g₁ : BTVertex p) := h₁.symm
        rw [QuotientGroup.eq, inv_one, one_mul] at this; exact this
      have hg₂ : g⁻¹ * g₂ ∈ PGL2Int p := by
        have : (g : BTVertex p) = (g₂ : BTVertex p) := h₂.symm
        rw [QuotientGroup.eq] at this; exact this
      have hg : g = (g₁ * k₁) * diagPGL p 1 * (gl2IntToPGL2 swapInt * k₂ * (g⁻¹ * g₂)⁻¹) := by
        have h1 : g₂ = g₁ * (k₁ * omegaPGL p * k₂) := by
          rw [← hmul]; simp
        calc
          g = g₂ * (g⁻¹ * g₂)⁻¹ := by simp
          _ = g₁ * (k₁ * omegaPGL p * k₂) * (g⁻¹ * g₂)⁻¹ := by rw [h1]
          _ = g₁ * (k₁ * (diagPGL p 1 * gl2IntToPGL2 swapInt) * k₂) * (g⁻¹ * g₂)⁻¹ := by
              rw [omegaPGL_eq_diag_mul_swap]
          _ = (g₁ * k₁) * diagPGL p 1 * (gl2IntToPGL2 swapInt * k₂ * (g⁻¹ * g₂)⁻¹) := by
              simp [mul_assoc]
      have hL : g₁ * k₁ ∈ PGL2Int p := (PGL2Int p).mul_mem hg₁ hk₁
      have hR : gl2IntToPGL2 swapInt * k₂ * (g⁻¹ * g₂)⁻¹ ∈ PGL2Int p :=
        (PGL2Int p).mul_mem ((PGL2Int p).mul_mem ((mem_PGL2Int_iff _).mpr ⟨swapInt, rfl⟩) hk₂)
          ((PGL2Int p).inv_mem hg₂)
      exact btDist0PGL_eq_of_decomp hL hR hg
    · intro h1
      obtain ⟨k₁, hk₁, k₂, hk₂, hg⟩ := btDist0PGL_spec g
      rw [btDist0_mk] at h1
      rw [h1] at hg
      refine ⟨1, g, rfl, rfl, k₁, hk₁, gl2IntToPGL2 swapInt * k₂,
        (PGL2Int p).mul_mem ((mem_PGL2Int_iff _).mpr ⟨swapInt, rfl⟩) hk₂, ?_⟩
      have hswap2 : gl2IntToPGL2 (swapInt (p := p)) * gl2IntToPGL2 swapInt = 1 := by
        rw [← map_mul]
        have : swapInt (p := p) * swapInt = 1 := by
          apply Units.ext; ext i j
          rw [Units.val_mul, swapInt_val]
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [this, map_one]
      rw [inv_one, one_mul, hg, omegaPGL_eq_diag_mul_swap]
      calc
        k₁ * diagPGL p 1 * k₂ = k₁ * diagPGL p 1 * (1 * k₂) := by simp
        _ = k₁ * diagPGL p 1 * (gl2IntToPGL2 swapInt * gl2IntToPGL2 swapInt * k₂) := by
            rw [hswap2]
        _ = k₁ * (diagPGL p 1 * gl2IntToPGL2 swapInt) * (gl2IntToPGL2 swapInt * k₂) := by
            simp [mul_assoc]

private lemma btAdj_v₀_v₁ : btAdj p (v₀ p) (v₁ p) :=
  ⟨1, omegaPGL p, rfl, rfl, 1, (PGL2Int p).one_mem, 1, (PGL2Int p).one_mem, by simp⟩

private lemma btAdj_irrefl (x : BTVertex p) : ¬ btAdj p x x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    intro h
    have h0 : btAdj p (v₀ p) (v₀ p) := by
      have := (btAdj_smul_iff g⁻¹ (g : BTVertex p) (g : BTVertex p)).mpr h
      simpa [v₀] using this
    rw [btAdj_v₀_iff, btDist0_v₀] at h0
    omega

private lemma btAdj_symm {x y : BTVertex p} (h : btAdj p x y) : btAdj p y x :=
  (BTOrientedEdge.rev p ⟨(x, y), h⟩).2

private def btGraph (p : ℕ) [Fact p.Prime] : SimpleGraph (BTVertex p) where
  Adj := btAdj p
  symm := ⟨fun _ _ h => btAdj_symm (p := p) h⟩
  loopless := ⟨fun x => btAdj_irrefl (p := p) x⟩

-- Iwahori subgroup and its index p + 1 in K = PGL2Int p
private noncomputable def Iwahori (p : ℕ) [Fact p.Prime] : Subgroup (PGL2 p) :=
  PGL2Int p ⊓ (PGL2Int p).map (MulAut.conj (omegaPGL p)).toMonoidHom

private lemma mem_Iwahori_iff (g : PGL2 p) :
    g ∈ Iwahori p ↔ g ∈ PGL2Int p ∧ omegaPGL p * g * omegaPGL p ∈ PGL2Int p := by
  simp only [Iwahori, Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, omegaPGL_inv]
  constructor
  · rintro ⟨hg, k, hk, hEq⟩
    refine ⟨hg, ?_⟩
    have : omegaPGL p * g * omegaPGL p = k := by
      calc
        omegaPGL p * g * omegaPGL p = omegaPGL p * (omegaPGL p * k * omegaPGL p) * omegaPGL p := by
          rw [← hEq]
        _ = (omegaPGL p * omegaPGL p) * k * (omegaPGL p * omegaPGL p) := by simp [mul_assoc]
        _ = k := by simp [omegaPGL_mul_self]
    rwa [this]
  · rintro ⟨hg, hconj⟩
    refine ⟨hg, omegaPGL p * g * omegaPGL p, hconj, ?_⟩
    calc
      omegaPGL p * (omegaPGL p * g * omegaPGL p) * omegaPGL p =
          (omegaPGL p * omegaPGL p) * g * (omegaPGL p * omegaPGL p) := by simp [mul_assoc]
      _ = g := by simp [omegaPGL_mul_self]

private lemma mem_Iwahori_iff_fix_e₀ (g : PGL2 p) :
    g ∈ Iwahori p ↔ g • v₀ p = v₀ p ∧ g • v₁ p = v₁ p := by
  rw [mem_Iwahori_iff]
  have h1 : g • v₀ p = v₀ p ↔ g ∈ PGL2Int p := by
    change ((g * 1 : PGL2 p) : BTVertex p) = ((1 : PGL2 p) : BTVertex p) ↔ _
    rw [QuotientGroup.eq]
    simp [inv_mem_iff]
  have h2 : g • v₁ p = v₁ p ↔ omegaPGL p * g * omegaPGL p ∈ PGL2Int p := by
    change ((g * omegaPGL p : PGL2 p) : BTVertex p) = ((omegaPGL p : PGL2 p) : BTVertex p) ↔ _
    rw [QuotientGroup.eq]
    have : (g * omegaPGL p)⁻¹ * omegaPGL p = (omegaPGL p * g * omegaPGL p)⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, omegaPGL_inv, mul_assoc]
    rw [this, inv_mem_iff]
  rw [h1, h2]

private lemma isOpen_Iwahori : IsOpen (Iwahori p : Set (PGL2 p)) := by
  have hEq : (Iwahori p : Set (PGL2 p)) =
      (PGL2Int p : Set (PGL2 p)) ∩
        (fun g => omegaPGL p * g * omegaPGL p) ⁻¹' (PGL2Int p : Set (PGL2 p)) := by
    ext g; exact mem_Iwahori_iff g
  rw [hEq]
  exact isOpen_PGL2Int.inter (isOpen_PGL2Int.preimage
    ((continuous_const.mul continuous_id).mul continuous_const))

private lemma isCompact_Iwahori : IsCompact (Iwahori p : Set (PGL2 p)) := by
  have hClosed : IsClosed (Iwahori p : Set (PGL2 p)) :=
    (Iwahori p).isClosed_of_isOpen isOpen_Iwahori
  exact isCompact_PGL2Int.of_isClosed_subset hClosed (fun g hg => (mem_Iwahori_iff g).mp hg |>.1)

private lemma gl2IntToPGL2_mem_Iwahori_iff (A : GL2Int p) :
    gl2IntToPGL2 A ∈ Iwahori p ↔ ‖(A.1 1 0 : ℚ_[p])‖ < 1 := by
  rw [mem_Iwahori_iff]
  have hA_in : gl2IntToPGL2 A ∈ PGL2Int p := (mem_PGL2Int_iff _).mpr ⟨A, rfl⟩
  simp only [hA_in, true_and]
  -- Compute M = scalar p⁻¹ * omegaMat * gl2IntToGL2 A * omegaMat
  let pinv : ℚ_[p]ˣ := (Units.mk0 (p : ℚ_[p]) p_ne_zero_padic)⁻¹
  let M : GL2 p := Matrix.GeneralLinearGroup.scalar (Fin 2) pinv *
    (omegaMat p * gl2IntToGL2 A * omegaMat p)
  have hM_mk : QuotientGroup.mk' (Subgroup.center (GL2 p)) M =
      omegaPGL p * gl2IntToPGL2 A * omegaPGL p := by
    rw [show omegaPGL p * gl2IntToPGL2 A * omegaPGL p =
      QuotientGroup.mk' (Subgroup.center (GL2 p)) (omegaMat p * gl2IntToGL2 A * omegaMat p) by rfl]
    rw [mk_pgl_eq_iff]
    refine ⟨Units.mk0 (p : ℚ_[p]) p_ne_zero_padic, ?_⟩
    have hu_center : Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.mk0 (p : ℚ_[p]) p_ne_zero_padic) ∈ Subgroup.center (GL2 p) := by
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨_, rfl⟩
    calc
      M * Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (p : ℚ_[p]) p_ne_zero_padic) =
          Matrix.GeneralLinearGroup.scalar (Fin 2) pinv *
            ((omegaMat p * gl2IntToGL2 A * omegaMat p) *
              Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (p : ℚ_[p]) p_ne_zero_padic)) := by
            simp only [M, mul_assoc]
      _ = Matrix.GeneralLinearGroup.scalar (Fin 2) pinv *
            (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (p : ℚ_[p]) p_ne_zero_padic) *
              (omegaMat p * gl2IntToGL2 A * omegaMat p)) := by
            rw [Subgroup.mem_center_iff.mp hu_center]
      _ = omegaMat p * gl2IntToGL2 A * omegaMat p := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hM_entries :
      M.1 0 0 = (A.1 1 1 : ℚ_[p]) ∧
      M.1 0 1 = (p : ℚ_[p])⁻¹ * (A.1 1 0 : ℚ_[p]) ∧
      M.1 1 0 = (p : ℚ_[p]) * (A.1 0 1 : ℚ_[p]) ∧
      M.1 1 1 = (A.1 0 0 : ℚ_[p]) := by
    have hsc : (Matrix.GeneralLinearGroup.scalar (Fin 2) pinv).1 =
        Matrix.scalar (Fin 2) ((p : ℚ_[p])⁻¹) := by
      have hpinv_val : (pinv : ℚ_[p]) = (p : ℚ_[p])⁻¹ := by simp [pinv]
      change Matrix.scalar (Fin 2) (pinv : ℚ_[p]) = _
      rw [hpinv_val]
    have hom : (omegaMat p).1 = !![(0 : ℚ_[p]), 1; (p : ℚ_[p]), 0] := rfl
    have hmul : ∀ i j : Fin 2, M.1 i j =
        (Matrix.scalar (Fin 2) ((p : ℚ_[p])⁻¹) *
          (!![(0 : ℚ_[p]), 1; (p : ℚ_[p]), 0] * (gl2IntToGL2 A).1 *
            !![(0 : ℚ_[p]), 1; (p : ℚ_[p]), 0])) i j := by
      intro i j
      simp only [M, Units.val_mul, hsc, hom]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmul 0 0]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, gl2IntToGL2_apply_entry, Matrix.diagonal_apply,
        ↓reduceIte, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add, one_mul]
      rw [mul_comm _ (p : ℚ_[p])]
      exact inv_mul_cancel_left₀ (p_ne_zero_padic (p := p)) _
    · rw [hmul 0 1]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, gl2IntToGL2_apply_entry, Matrix.diagonal_apply,
        ↓reduceIte, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
    · rw [hmul 1 0]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, gl2IntToGL2_apply_entry, Matrix.diagonal_apply,
        ↓reduceIte, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add, one_mul]
      have hp := p_ne_zero_padic (p := p)
      field_simp [hp]
    · rw [hmul 1 1]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, gl2IntToGL2_apply_entry, Matrix.diagonal_apply,
        ↓reduceIte, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
      exact inv_mul_cancel_left₀ (p_ne_zero_padic (p := p)) _
  have hM_det : ‖(M.det : ℚ_[p])‖ = 1 := by
    have hd : (M.det : ℚ_[p]) = ((A.det : ℤ_[p]) : ℚ_[p]) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply,
        Matrix.det_fin_two, Matrix.det_fin_two, hM_entries.1, hM_entries.2.1,
        hM_entries.2.2.1, hM_entries.2.2.2]
      have hp := p_ne_zero_padic (p := p)
      push_cast
      field_simp [hp]
    rw [hd, ← PadicInt.norm_def, ← PadicInt.isUnit_iff]
    exact A.det.isUnit
  rw [← hM_mk, mem_PGL2Int_iff]
  constructor
  · rintro ⟨B, hB⟩
    rw [show gl2IntToPGL2 B = QuotientGroup.mk' _ (gl2IntToGL2 B) from rfl, mk_pgl_eq_iff] at hB
    rcases hB with ⟨u, hu⟩
    have hu_norm : ‖(u : ℚ_[p])‖ = 1 := by
      have hd := congrArg (fun X : GL2 p => ‖(X.det : ℚ_[p])‖) hu
      simp only [map_mul, Units.val_mul, norm_mul, Matrix.GeneralLinearGroup.det_scalar,
        Fintype.card_fin, Units.val_pow_eq_pow_val, norm_pow, hM_det] at hd
      have hBdet : ‖((gl2IntToGL2 B).det : ℚ_[p])‖ = 1 :=
        (mem_range_gl2IntToGL2_iff (gl2IntToGL2 B)).mp ⟨B, rfl⟩ |>.2
      rw [hBdet, one_mul] at hd
      nlinarith [norm_nonneg (u : ℚ_[p])]
    have h01 : ‖M.1 0 1‖ ≤ 1 := by
      have hEq : M.1 0 1 = (B.1 0 1 : ℚ_[p]) * (u : ℚ_[p]) := by
        rw [← hu]
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
          Matrix.scalar_apply, gl2IntToGL2_apply_entry]
      rw [hEq, norm_mul, hu_norm, mul_one]
      exact PadicInt.norm_le_one _
    rw [hM_entries.2.1, norm_mul, norm_inv, Padic.norm_p, inv_inv] at h01
    have hp1 : (1 : ℝ) < (p : ℝ) := one_lt_p_real
    have hle : ‖(A.1 1 0 : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
      have hppos : (0 : ℝ) < (p : ℝ) := p_pos_real (p := p)
      have := mul_le_mul_of_nonneg_left h01 (inv_nonneg.mpr hppos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hppos.ne', one_mul, mul_one] at this
    exact lt_of_le_of_lt hle (inv_lt_one_of_one_lt₀ hp1)
  · intro hlt
    have hle_pinv : ‖(A.1 1 0 : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
      by_cases h0 : (A.1 1 0 : ℚ_[p]) = 0
      · simp [h0]
      · rw [Padic.norm_eq_zpow_neg_valuation h0] at hlt ⊢
        have hv : -(A.1 1 0 : ℚ_[p]).valuation < (0 : ℤ) := by
          have : (p : ℝ) ^ (-(A.1 1 0 : ℚ_[p]).valuation) < (p : ℝ) ^ (0 : ℤ) := by
            simpa using hlt
          exact (zpow_lt_zpow_iff_right₀ one_lt_p_real).mp this
        have hle1 : -(A.1 1 0 : ℚ_[p]).valuation ≤ (-1 : ℤ) := by omega
        calc
          (p : ℝ) ^ (-(A.1 1 0 : ℚ_[p]).valuation) ≤ (p : ℝ) ^ (-1 : ℤ) :=
            zpow_le_zpow_right₀ one_lt_p_real.le hle1
          _ = (p : ℝ)⁻¹ := zpow_neg_one _
    have hM_in : M ∈ Set.range (gl2IntToGL2 (p := p)) := by
      rw [mem_range_gl2IntToGL2_iff]
      refine ⟨fun i j => ?_, hM_det⟩
      fin_cases i <;> fin_cases j
      · change ‖M.1 0 0‖ ≤ 1; rw [hM_entries.1]; exact PadicInt.norm_le_one _
      · change ‖M.1 0 1‖ ≤ 1; rw [hM_entries.2.1, norm_mul, norm_inv, Padic.norm_p, inv_inv]
        have hppos : (0 : ℝ) < (p : ℝ) := p_pos_real (p := p)
        have := mul_le_mul_of_nonneg_left hle_pinv hppos.le
        rwa [mul_inv_cancel₀ hppos.ne'] at this
      · change ‖M.1 1 0‖ ≤ 1; rw [hM_entries.2.2.1, norm_mul, Padic.norm_p]
        exact mul_le_one₀ (inv_le_one_of_one_le₀ one_lt_p_real.le) (norm_nonneg _)
          (PadicInt.norm_le_one _)
      · change ‖M.1 1 1‖ ≤ 1; rw [hM_entries.2.2.2]; exact PadicInt.norm_le_one _
    rcases hM_in with ⟨B, hB⟩
    exact ⟨B, by rw [show gl2IntToPGL2 B = QuotientGroup.mk' _ (gl2IntToGL2 B) from rfl, hB]⟩

private noncomputable def iwahoriCosetRep : Option (Fin p) → GL2Int p
  | none => swapInt
  | some r => lowerInt (r.1 : ℤ_[p])

private lemma iwahoriCosetRep_unique_exists (A : GL2Int p) :
    ∃! t : Option (Fin p),
      (gl2IntToPGL2 (iwahoriCosetRep t))⁻¹ * gl2IntToPGL2 A ∈ Iwahori p := by
  have hnorm_of_mem : ∀ t : Option (Fin p),
      (gl2IntToPGL2 (iwahoriCosetRep t))⁻¹ * gl2IntToPGL2 A ∈ Iwahori p ↔
      match t with
      | none => ‖(A.1 0 0 : ℚ_[p])‖ < 1
      | some r => ‖(A.1 1 0 : ℚ_[p]) - (r.1 : ℚ_[p]) * (A.1 0 0 : ℚ_[p])‖ < 1 := by
    intro t
    rw [← map_inv, ← map_mul, gl2IntToPGL2_mem_Iwahori_iff]
    cases t with
    | none =>
      have hinv : (swapInt (p := p))⁻¹ = swapInt := by
        rw [inv_eq_iff_mul_eq_one]
        apply Units.ext; ext i j
        rw [Units.val_mul, swapInt_val]
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [iwahoriCosetRep, hinv]
      have hent : ((swapInt * A).1 1 0 : ℚ_[p]) = (A.1 0 0 : ℚ_[p]) := by
        rw [Units.val_mul, swapInt_val]; simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hent]
    | some r =>
      have hinv : (lowerInt (r.1 : ℤ_[p]))⁻¹ = lowerInt (-(r.1 : ℤ_[p])) := by
        rw [inv_eq_iff_mul_eq_one]
        apply Units.ext; ext i j
        rw [Units.val_mul, lowerInt_val, lowerInt_val]
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [iwahoriCosetRep, hinv]
      have hent : ((lowerInt (-(r.1 : ℤ_[p])) * A).1 1 0 : ℚ_[p]) =
          (A.1 1 0 : ℚ_[p]) - (r.1 : ℚ_[p]) * (A.1 0 0 : ℚ_[p]) := by
        rw [Units.val_mul, lowerInt_val]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_mul, neg_mul]
        push_cast
        ring
      rw [hent]
  simp only [hnorm_of_mem]
  by_cases h00 : ‖(A.1 0 0 : ℚ_[p])‖ < 1
  · refine ⟨none, h00, ?_⟩
    intro t ht
    cases t with
    | none => rfl
    | some r =>
      exfalso
      have h10 : ‖(A.1 1 0 : ℚ_[p])‖ = 1 := by
        have hdet : ‖((A.det : ℤ_[p]) : ℚ_[p])‖ = 1 := by
          rw [← PadicInt.norm_def, ← PadicInt.isUnit_iff]; exact A.det.isUnit
        by_contra hne
        have h10lt : ‖(A.1 1 0 : ℚ_[p])‖ < 1 :=
          lt_of_le_of_ne (PadicInt.norm_le_one _) hne
        have hdet_lt : ‖((A.det : ℤ_[p]) : ℚ_[p])‖ < 1 := by
          have : ((A.det : ℤ_[p]) : ℚ_[p]) =
              (A.1 0 0 : ℚ_[p]) * (A.1 1 1 : ℚ_[p]) +
                (-((A.1 0 1 : ℚ_[p]) * (A.1 1 0 : ℚ_[p]))) := by
            rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
            push_cast; ring
          rw [this]
          refine lt_of_le_of_lt (padic_add_norm_le _ _) (max_lt ?_ ?_)
          · rw [norm_mul]
            exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h00 (PadicInt.norm_le_one _)
          · rw [norm_neg, norm_mul]
            exact mul_lt_one_of_nonneg_of_lt_one_right (PadicInt.norm_le_one _) (norm_nonneg _) h10lt
        linarith
      have hr : ‖(r.1 : ℚ_[p]) * (A.1 0 0 : ℚ_[p])‖ < 1 := by
        rw [norm_mul]
        have hr1 : ‖(r.1 : ℚ_[p])‖ ≤ 1 := by
          have := PadicInt.norm_le_one (r.1 : ℤ_[p])
          rw [PadicInt.norm_def] at this
          simpa using this
        exact mul_lt_one_of_nonneg_of_lt_one_right hr1 (norm_nonneg _) h00
      have heq : ‖(A.1 1 0 : ℚ_[p]) - (r.1 : ℚ_[p]) * (A.1 0 0 : ℚ_[p])‖ = 1 := by
        have hlt' : ‖-((r.1 : ℚ_[p]) * (A.1 0 0 : ℚ_[p]))‖ < ‖(A.1 1 0 : ℚ_[p])‖ := by
          rw [norm_neg, h10]; exact hr
        rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt'.ne',
          max_eq_left hlt'.le, h10]
      linarith
  · have h00_eq : ‖(A.1 0 0 : ℚ_[p])‖ = 1 :=
      le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt h00)
    have h00_unit : IsUnit (A.1 0 0) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_def]; exact h00_eq
    let u₀ : ℤ_[p]ˣ := h00_unit.unit
    have hu₀ : (u₀ : ℤ_[p]) = A.1 0 0 := h00_unit.unit_spec
    let q : ℤ_[p] := A.1 1 0 * (u₀⁻¹ : ℤ_[p]ˣ)
    let r₀ : Fin p := ⟨q.appr 1, by simpa using q.appr_lt 1⟩
    have hr₀_lt : ‖(q : ℚ_[p]) - (r₀.1 : ℚ_[p])‖ < 1 := by
      have hspec : ‖q - (r₀.1 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℕ) : ℤ) :=
        (PadicInt.norm_le_pow_iff_mem_span_pow (q - (r₀.1 : ℤ_[p])) 1).mpr (q.appr_spec 1)
      have hcoe : ‖(q : ℚ_[p]) - (r₀.1 : ℚ_[p])‖ = ‖q - (r₀.1 : ℤ_[p])‖ := by
        rw [PadicInt.norm_def]; simp
      rw [hcoe]
      refine lt_of_le_of_lt hspec ?_
      simpa using inv_lt_one_of_one_lt₀ (one_lt_p_real (p := p))
    have hdiff : ∀ r : Fin p,
        (A.1 1 0 : ℚ_[p]) - (r.1 : ℚ_[p]) * (A.1 0 0 : ℚ_[p]) =
          ((q : ℚ_[p]) - (r.1 : ℚ_[p])) * (A.1 0 0 : ℚ_[p]) := by
      intro r
      have hq : (q : ℚ_[p]) * (A.1 0 0 : ℚ_[p]) = (A.1 1 0 : ℚ_[p]) := by
        have : q * A.1 0 0 = A.1 1 0 := by
          simp [q, ← hu₀, mul_assoc]
        have h2 := congrArg (PadicInt.Coe.ringHom (p := p)) this
        rw [map_mul] at h2
        exact h2
      rw [sub_mul, hq]
    refine ⟨some r₀, ?_, ?_⟩
    · dsimp only
      rw [hdiff r₀, norm_mul, h00_eq, mul_one]; exact hr₀_lt
    · intro t ht
      cases t with
      | none => exact absurd ht h00
      | some r =>
        congr 1
        by_contra hne
        dsimp only at ht
        rw [hdiff r, norm_mul, h00_eq, mul_one] at ht
        have hsub : ‖(r₀.1 : ℚ_[p]) - (r.1 : ℚ_[p])‖ < 1 := by
          have : (r₀.1 : ℚ_[p]) - (r.1 : ℚ_[p]) =
              ((q : ℚ_[p]) - (r.1 : ℚ_[p])) + (-((q : ℚ_[p]) - (r₀.1 : ℚ_[p]))) := by ring
          rw [this]
          refine lt_of_le_of_lt (padic_add_norm_le _ _) (max_lt ht ?_)
          rwa [norm_neg]
        -- Since r₀ ≠ r in Fin p, their difference is a nonzero integer with |d| < p, so norm = 1
        have hne_val : (r₀.1 : ℤ) - (r.1 : ℤ) ≠ 0 := by
          intro hz
          apply hne
          exact Fin.ext (by omega)
        have hnotdvd : ¬ ((p : ℤ) ∣ (r₀.1 : ℤ) - (r.1 : ℤ)) := by
          intro hdvd
          have h1 : ((r₀.1 : ℤ) - (r.1 : ℤ)).natAbs < p := by omega
          have h2 : p ∣ ((r₀.1 : ℤ) - (r.1 : ℤ)).natAbs := Int.natCast_dvd.mp hdvd
          have hpos : 0 < ((r₀.1 : ℤ) - (r.1 : ℤ)).natAbs := Int.natAbs_pos.mpr hne_val
          exact absurd (Nat.le_of_dvd hpos h2) (not_le_of_gt h1)
        have hnorm1 : ‖(((r₀.1 : ℤ) - (r.1 : ℤ) : ℤ) : ℚ_[p])‖ = 1 := by
          have hne_q : ((((r₀.1 : ℤ) - (r.1 : ℤ) : ℤ) : ℚ_[p])) ≠ 0 :=
            Int.cast_ne_zero.mpr hne_val
          rw [Padic.norm_eq_zpow_neg_valuation hne_q]
          have hval : ((((r₀.1 : ℤ) - (r.1 : ℤ) : ℤ) : ℚ_[p])).valuation = 0 := by
            rw [Padic.valuation_intCast]
            exact_mod_cast padicValInt.eq_zero_of_not_dvd hnotdvd
          rw [hval]; simp
        have hcast : (((r₀.1 : ℤ) - (r.1 : ℤ) : ℤ) : ℚ_[p]) = (r₀.1 : ℚ_[p]) - (r.1 : ℚ_[p]) := by
          push_cast; ring
        rw [hcast] at hnorm1
        linarith

private noncomputable def neighborOfV₀Equiv :
    Option (Fin p) ≃ { w : BTVertex p // btAdj p (v₀ p) w } :=
  Equiv.ofBijective
    (fun t => ⟨((gl2IntToPGL2 (iwahoriCosetRep t) * omegaPGL p : PGL2 p) : BTVertex p),
      ⟨1, gl2IntToPGL2 (iwahoriCosetRep t) * omegaPGL p, rfl, rfl,
        gl2IntToPGL2 (iwahoriCosetRep t), (mem_PGL2Int_iff _).mpr ⟨_, rfl⟩,
        1, (PGL2Int p).one_mem, by simp⟩⟩)
    (by
      constructor
      · intro t₁ t₂ h
        have hEq : ((gl2IntToPGL2 (iwahoriCosetRep t₁) * omegaPGL p : PGL2 p) : BTVertex p) =
            ((gl2IntToPGL2 (iwahoriCosetRep t₂) * omegaPGL p : PGL2 p) : BTVertex p) :=
          congrArg Subtype.val h
        rw [QuotientGroup.eq] at hEq
        have hmem : (gl2IntToPGL2 (iwahoriCosetRep t₁))⁻¹ * gl2IntToPGL2 (iwahoriCosetRep t₂) ∈
            Iwahori p := by
          rw [mem_Iwahori_iff]
          refine ⟨(PGL2Int p).mul_mem
            ((PGL2Int p).inv_mem ((mem_PGL2Int_iff _).mpr ⟨_, rfl⟩))
            ((mem_PGL2Int_iff _).mpr ⟨_, rfl⟩), ?_⟩
          have hcalc : omegaPGL p *
              ((gl2IntToPGL2 (iwahoriCosetRep t₁))⁻¹ * gl2IntToPGL2 (iwahoriCosetRep t₂)) *
              omegaPGL p =
              (gl2IntToPGL2 (iwahoriCosetRep t₁) * omegaPGL p)⁻¹ *
                (gl2IntToPGL2 (iwahoriCosetRep t₂) * omegaPGL p) := by
            rw [mul_inv_rev, omegaPGL_inv]; simp [mul_assoc]
          rwa [hcalc]
        have hu := iwahoriCosetRep_unique_exists (iwahoriCosetRep t₂)
        have hself : (gl2IntToPGL2 (iwahoriCosetRep t₂))⁻¹ * gl2IntToPGL2 (iwahoriCosetRep t₂) ∈
            Iwahori p := by simp
        exact (hu.unique hmem hself)
      · rintro ⟨w, hw⟩
        rcases hw with ⟨g₁, g₂, h₁, h₂, k₁, hk₁, k₂, hk₂, hmul⟩
        have hg₁ : g₁ ∈ PGL2Int p := by
          have : ((1 : PGL2 p) : BTVertex p) = (g₁ : BTVertex p) := h₁.symm
          rw [QuotientGroup.eq, inv_one, one_mul] at this; exact this
        have hgk : g₁ * k₁ ∈ PGL2Int p := (PGL2Int p).mul_mem hg₁ hk₁
        rcases (mem_PGL2Int_iff (g₁ * k₁)).mp hgk with ⟨A, hA⟩
        obtain ⟨t, ht, _⟩ := iwahoriCosetRep_unique_exists A
        refine ⟨t, Subtype.ext ?_⟩
        dsimp only
        rw [← h₂]
        have hg₂ : g₂ = gl2IntToPGL2 A * omegaPGL p * k₂ := by
          have : g₂ = g₁ * (k₁ * omegaPGL p * k₂) := by rw [← hmul]; simp
          rw [this, ← mul_assoc, ← mul_assoc, ← hA]
        rw [hg₂, QuotientGroup.eq]
        have hconj : omegaPGL p * ((gl2IntToPGL2 (iwahoriCosetRep t))⁻¹ * gl2IntToPGL2 A) *
            omegaPGL p ∈ PGL2Int p := (mem_Iwahori_iff _).mp ht |>.2
        have hcalc : (gl2IntToPGL2 (iwahoriCosetRep t) * omegaPGL p)⁻¹ *
            (gl2IntToPGL2 A * omegaPGL p * k₂) =
            (omegaPGL p * ((gl2IntToPGL2 (iwahoriCosetRep t))⁻¹ * gl2IntToPGL2 A) *
              omegaPGL p) * k₂ := by
          rw [mul_inv_rev, omegaPGL_inv]; simp [mul_assoc]
        rw [hcalc]
        exact (PGL2Int p).mul_mem hconj hk₂)

private noncomputable def neighborEquiv (v : BTVertex p) :
    Option (Fin p) ≃ { w : BTVertex p // btAdj p v w } :=
  let g : PGL2 p := Quotient.out v
  let hg : (g : BTVertex p) = v := Quotient.out_eq v
  (neighborOfV₀Equiv (p := p)).trans
    { toFun := fun w => ⟨g • w.1, by
        have := (btAdj_smul_iff g (v₀ p) w.1).mpr w.2
        rwa [show g • v₀ p = v by simpa [v₀] using hg] at this⟩
      invFun := fun w => ⟨g⁻¹ • w.1, by
        have := (btAdj_smul_iff g⁻¹ v w.1).mpr w.2
        rwa [show g⁻¹ • v = v₀ p by rw [← hg]; change ((g⁻¹ * g : PGL2 p) : BTVertex p) = _; simp [v₀]] at this⟩
      left_inv := fun w => Subtype.ext (by simp)
      right_inv := fun w => Subtype.ext (by simp) }

private lemma card_neighbors (v : BTVertex p) :
    Nat.card { w : BTVertex p // btAdj p v w } = p + 1 := by
  rw [← Nat.card_congr (neighborEquiv v), Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_fin]

private lemma finite_neighbors (v : BTVertex p) :
    Finite { w : BTVertex p // btAdj p v w } :=
  Finite.of_equiv (Option (Fin p)) (neighborEquiv v)

-- 1-Parent / p-Children Lemma for every vertex x with btDist0 x = m >= 1
private lemma dist_neighbors_diagPGL (m : ℕ) (hm : 1 ≤ m) (t : Option (Fin p)) :
    btDist0 ((diagPGL p m * gl2IntToPGL2 (iwahoriCosetRep t) * omegaPGL p : PGL2 p) : BTVertex p) =
      match t with
      | none => m - 1
      | some _ => m + 1 := by
  cases t with
  | none =>
    have hMat : diagMat p m * gl2IntToGL2 (swapInt (p := p)) * omegaMat p =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (p : ℚ_[p]) p_ne_zero_padic) *
          diagMat p (m - 1) := by
      apply Units.ext; ext i j
      have hsw : (gl2IntToGL2 (swapInt (p := p))).1 = !![(0 : ℚ_[p]), 1; 1, 0] := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [gl2IntToGL2_apply_entry, swapInt_val]
      have hom : (omegaMat p).1 = !![(0 : ℚ_[p]), 1; (p : ℚ_[p]), 0] := rfl
      have hsc : (Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.mk0 (p : ℚ_[p]) p_ne_zero_padic)).1 = Matrix.scalar (Fin 2) (p : ℚ_[p]) := rfl
      rw [Units.val_mul, Units.val_mul, Units.val_mul, diagMat_val, diagMat_val, hsw, hom, hsc]
      have hpow : (p : ℚ_[p]) * (p : ℚ_[p]) ^ (m - 1) = (p : ℚ_[p]) ^ m := by
        rw [← pow_succ', Nat.sub_add_cancel hm]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.natCast_apply, hpow]
    have hPGL : diagPGL p m * gl2IntToPGL2 (iwahoriCosetRep none) * omegaPGL p =
        diagPGL p (m - 1) := by
      show QuotientGroup.mk' (Subgroup.center (GL2 p))
        (diagMat p m * gl2IntToGL2 swapInt * omegaMat p) =
        QuotientGroup.mk' (Subgroup.center (GL2 p)) (diagMat p (m - 1))
      rw [hMat, map_mul]
      have hsc1 : QuotientGroup.mk' (Subgroup.center (GL2 p))
          (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (p : ℚ_[p]) p_ne_zero_padic)) = 1 := by
        rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk',
          Matrix.GeneralLinearGroup.center_eq_range_scalar]
        exact ⟨_, rfl⟩
      rw [hsc1, one_mul]
    rw [hPGL, btDist0_diagPGL]
  | some r =>
    rw [btDist0_mk]
    apply btDist0PGL_eq_of_normRatioPGL
    let M : GL2 p := diagMat p m * gl2IntToGL2 (lowerInt (r.1 : ℤ_[p])) * omegaMat p
    have hEqM : diagPGL p m * gl2IntToPGL2 (iwahoriCosetRep (some r)) * omegaPGL p =
        QuotientGroup.mk' (Subgroup.center (GL2 p)) M := rfl
    rw [hEqM, normRatioPGL_mk]
    have hM : M.1 = !![(0 : ℚ_[p]), 1; (p : ℚ_[p]) ^ (m + 1), (p : ℚ_[p]) ^ m * (r.1 : ℚ_[p])] := by
      ext i j
      have hlo : (gl2IntToGL2 (lowerInt (r.1 : ℤ_[p]))).1 = !![(1 : ℚ_[p]), 0; (r.1 : ℚ_[p]), 1] := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [gl2IntToGL2_apply_entry, lowerInt_val]
      have hom : (omegaMat p).1 = !![(0 : ℚ_[p]), 1; (p : ℚ_[p]), 0] := rfl
      simp only [M, Units.val_mul, diagMat_val, hlo, hom]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    have hmax : maxNorm M = 1 := by
      unfold maxNorm
      rw [hM]
      have h1 : ‖(p : ℚ_[p]) ^ (m + 1)‖ ≤ 1 := by
        rw [Padic.norm_p_pow]; exact zpow_le_one_of_nonpos₀ one_lt_p_real.le (by omega)
      have h2 : ‖(p : ℚ_[p]) ^ m * (r.1 : ℚ_[p])‖ ≤ 1 := by
        rw [norm_mul, Padic.norm_p_pow]
        have hr1 : ‖(r.1 : ℚ_[p])‖ ≤ 1 := by
          have := PadicInt.norm_le_one (r.1 : ℤ_[p])
          rw [PadicInt.norm_def] at this
          simpa using this
        exact mul_le_one₀ (zpow_le_one_of_nonpos₀ one_lt_p_real.le (by omega))
          (norm_nonneg _) hr1
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, norm_one]
      rw [max_eq_right zero_le_one, max_eq_left (max_le h1 h2)]
    have hdet : ‖(M.det : ℚ_[p])‖ = (p : ℝ) ^ (-(m + 1 : ℕ) : ℤ) := by
      have : (M.det : ℚ_[p]) = -((p : ℚ_[p]) ^ (m + 1)) := by
        rw [Matrix.GeneralLinearGroup.val_det_apply, hM, Matrix.det_fin_two]; simp
      rw [this, norm_neg, Padic.norm_p_pow]
    change ‖(M.det : ℚ_[p])‖ / (maxNorm M) ^ 2 = _
    rw [hmax, hdet, one_pow, div_one]

private lemma btDist0_neighbors (x : BTVertex p) (hx : 1 ≤ btDist0 x) :
    (∀ w : BTVertex p, btAdj p x w → btDist0 w = btDist0 x - 1 ∨ btDist0 w = btDist0 x + 1) ∧
    (∃! w : BTVertex p, btAdj p x w ∧ btDist0 w = btDist0 x - 1) := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨k₁, hk₁, k₂, hk₂, hg⟩ := btDist0PGL_spec g
    set m := btDist0PGL g
    have hm : 1 ≤ m := hx
    have hgx : (g : BTVertex p) = k₁ • ((diagPGL p m : PGL2 p) : BTVertex p) := by
      rw [hg]
      change ((k₁ * diagPGL p m * k₂ : PGL2 p) : BTVertex p) =
        ((k₁ * diagPGL p m : PGL2 p) : BTVertex p)
      rw [QuotientGroup.eq]
      have : (k₁ * diagPGL p m * k₂)⁻¹ * (k₁ * diagPGL p m) = k₂⁻¹ := by
        simp [mul_assoc]
      rw [this]
      exact (PGL2Int p).inv_mem hk₂
    -- Reduce to diagPGL p m using k₁⁻¹
    have hred : ∀ w : BTVertex p, btAdj p ((diagPGL p m : PGL2 p) : BTVertex p) w →
        ∃! t : Option (Fin p),
          w = ((diagPGL p m * gl2IntToPGL2 (iwahoriCosetRep t) * omegaPGL p : PGL2 p) : BTVertex p) := by
      intro w hw
      have hw0 : btAdj p (v₀ p) ((diagPGL p m)⁻¹ • w) := by
        have := (btAdj_smul_iff (diagPGL p m)⁻¹ ((diagPGL p m : PGL2 p) : BTVertex p) w).mpr hw
        simpa [v₀] using this
      let t := (neighborOfV₀Equiv (p := p)).symm ⟨(diagPGL p m)⁻¹ • w, hw0⟩
      refine ⟨t, ?_, ?_⟩
      · have h1 := (neighborOfV₀Equiv (p := p)).apply_symm_apply ⟨(diagPGL p m)⁻¹ • w, hw0⟩
        have h2 : ((gl2IntToPGL2 (iwahoriCosetRep t) * omegaPGL p : PGL2 p) : BTVertex p) =
            (diagPGL p m)⁻¹ • w := congrArg Subtype.val h1
        have h3 := congrArg (diagPGL p m • ·) h2
        simpa [smul_smul, mul_assoc] using h3.symm
      · intro t' ht'
        have h1 : (neighborOfV₀Equiv (p := p)) t' = ⟨(diagPGL p m)⁻¹ • w, hw0⟩ := by
          apply Subtype.ext
          dsimp only
          rw [ht']
          change ((gl2IntToPGL2 (iwahoriCosetRep t') * omegaPGL p : PGL2 p) : BTVertex p) =
            ((diagPGL p m)⁻¹ * (diagPGL p m * gl2IntToPGL2 (iwahoriCosetRep t') * omegaPGL p) : PGL2 p)
          simp [mul_assoc]
        exact (neighborOfV₀Equiv (p := p)).injective
          (h1.trans ((neighborOfV₀Equiv (p := p)).apply_symm_apply _).symm)
    constructor
    · intro w hw
      have hw' : btAdj p ((diagPGL p m : PGL2 p) : BTVertex p) (k₁⁻¹ • w) := by
        rw [hgx] at hw
        have := (btAdj_smul_iff k₁⁻¹ _ w).mpr hw
        simpa using this
      obtain ⟨t, ht, _⟩ := hred (k₁⁻¹ • w) hw'
      have hdw : btDist0 w = btDist0 (k₁⁻¹ • w) :=
        (btDist0_smul_K ((PGL2Int p).inv_mem hk₁) w).symm
      rw [hdw, ht, dist_neighbors_diagPGL m hm t]
      cases t with
      | none => exact Or.inl rfl
      | some _ => exact Or.inr rfl
    · refine ⟨k₁ • ((diagPGL p m * gl2IntToPGL2 (iwahoriCosetRep none) * omegaPGL p : PGL2 p) : BTVertex p),
        ⟨?_, ?_⟩, ?_⟩
      · rw [hgx, btAdj_smul_iff]
        have := (btAdj_smul_iff (diagPGL p m) (v₀ p)
          ((gl2IntToPGL2 (iwahoriCosetRep none) * omegaPGL p : PGL2 p) : BTVertex p)).mpr
          ((neighborOfV₀Equiv (p := p)) none).2
        simpa [v₀, mul_assoc] using this
      · rw [btDist0_smul_K hk₁, dist_neighbors_diagPGL m hm none]; rfl
      · rintro w ⟨hw, hdw⟩
        have hw' : btAdj p ((diagPGL p m : PGL2 p) : BTVertex p) (k₁⁻¹ • w) := by
          rw [hgx] at hw
          have := (btAdj_smul_iff k₁⁻¹ _ w).mpr hw
          simpa using this
        obtain ⟨t, ht, _⟩ := hred (k₁⁻¹ • w) hw'
        have hd' : btDist0 (k₁⁻¹ • w) = m - 1 := by
          rw [btDist0_smul_K ((PGL2Int p).inv_mem hk₁)]; exact hdw
        rw [ht, dist_neighbors_diagPGL m hm t] at hd'
        cases t with
        | none =>
          have h2 := congrArg (k₁ • ·) ht
          simpa using h2
        | some r =>
          simp at hd'
          omega

-- Connectedness and Acyclicity (IsTree) of btGraph p
private lemma btGraph_connected : (btGraph p).Connected := by
  refine SimpleGraph.Connected.mk ?_
  have hreach_v₀ : ∀ v : BTVertex p, (btGraph p).Reachable v (v₀ p) := by
    intro v
    suffices ∀ n : ℕ, ∀ x : BTVertex p, btDist0 x = n → (btGraph p).Reachable x (v₀ p) from
      this (btDist0 v) v rfl
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [(btDist0_eq_zero_iff x).mp hx]
    | succ k ih =>
      intro x hx
      obtain ⟨w, ⟨hxw, hdw⟩, _⟩ := (btDist0_neighbors x (by omega)).2
      rw [hx] at hdw
      exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hxw) (ih w hdw)
  intro u v
  exact (hreach_v₀ u).trans (hreach_v₀ v).symm

private lemma btGraph_isTree : (btGraph p).IsTree := by
  refine ⟨btGraph_connected, ?_⟩
  intro u c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  let supp : Finset (Fin c.length) := Finset.univ
  have hne : supp.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  -- Index vertices 1..c.length via i ↦ c.getVert (i.1 + 1), which is literally c.support.tail[i.1]
  obtain ⟨k, _, hkmax⟩ := supp.exists_max_image (fun i : Fin c.length => btDist0 (c.getVert (i.1 + 1))) hne
  let v := c.getVert (k.1 + 1)
  let prevIdx : Fin c.length := ⟨(k.1 + c.length - 1) % c.length, Nat.mod_lt _ (by omega)⟩
  let nextIdx : Fin c.length := ⟨(k.1 + 1) % c.length, Nat.mod_lt _ (by omega)⟩
  have hget_wrap : c.getVert c.length = c.getVert 0 := by
    rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
  have hadj_prev : btAdj p v (c.getVert (prevIdx.1 + 1)) := by
    by_cases hk0 : k.1 = 0
    · have hp : prevIdx.1 + 1 = c.length := by
        have h1 : (0 + c.length - 1) % c.length = c.length - 1 := by
          rw [zero_add, Nat.mod_eq_of_lt (by omega)]
        change (k.1 + c.length - 1) % c.length + 1 = c.length
        rw [hk0, h1]; omega
      rw [hp, hget_wrap]
      have hv1 : v = c.getVert 1 := by simp [v, hk0]
      rw [hv1]
      exact btAdj_symm (c.adj_getVert_succ (i := 0) (by omega))
    · have hklt := k.2
      have hp : prevIdx.1 + 1 = k.1 := by
        have hcalc : k.1 + c.length - 1 = (k.1 - 1) + c.length := by omega
        change (k.1 + c.length - 1) % c.length + 1 = k.1
        rw [hcalc, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hp]
      exact btAdj_symm (c.adj_getVert_succ k.2)
  have hadj_next : btAdj p v (c.getVert (nextIdx.1 + 1)) := by
    have hklt := k.2
    by_cases hkl : k.1 + 1 < c.length
    · have hn : nextIdx.1 + 1 = k.1 + 2 := by
        change (k.1 + 1) % c.length + 1 = k.1 + 2
        rw [Nat.mod_eq_of_lt hkl]
      rw [hn]
      exact c.adj_getVert_succ (i := k.1 + 1) hkl
    · have hkeq : k.1 + 1 = c.length := by omega
      have hn : nextIdx.1 + 1 = 1 := by
        change (k.1 + 1) % c.length + 1 = 1
        rw [hkeq, Nat.mod_self]
      rw [hn]
      have hv0 : v = c.getVert 0 := by rw [show v = c.getVert c.length by simp [v, hkeq], hget_wrap]
      rw [hv0]
      exact c.adj_getVert_succ (i := 0) (by omega)
  have hdv_pos : 1 ≤ btDist0 v := by
    by_contra h0
    have hv0 : btDist0 v = 0 := by omega
    have hv : v = v₀ p := (btDist0_eq_zero_iff v).mp hv0
    have hnext1 : btDist0 (c.getVert (nextIdx.1 + 1)) = 1 := by
      rw [← btAdj_v₀_iff, ← hv]; exact hadj_next
    have hle : btDist0 (c.getVert (nextIdx.1 + 1)) ≤ btDist0 v := hkmax nextIdx (Finset.mem_univ _)
    omega
  have hle_prev : btDist0 (c.getVert (prevIdx.1 + 1)) ≤ btDist0 v := hkmax prevIdx (Finset.mem_univ _)
  have hle_next : btDist0 (c.getVert (nextIdx.1 + 1)) ≤ btDist0 v := hkmax nextIdx (Finset.mem_univ _)
  obtain ⟨hdich, huniq⟩ := btDist0_neighbors v hdv_pos
  have hprev_eq : btDist0 (c.getVert (prevIdx.1 + 1)) = btDist0 v - 1 := by
    rcases hdich _ hadj_prev with h | h
    · exact h
    · omega
  have hnext_eq : btDist0 (c.getVert (nextIdx.1 + 1)) = btDist0 v - 1 := by
    rcases hdich _ hadj_next with h | h
    · exact h
    · omega
  have hsame : c.getVert (prevIdx.1 + 1) = c.getVert (nextIdx.1 + 1) :=
    huniq.unique ⟨hadj_prev, hprev_eq⟩ ⟨hadj_next, hnext_eq⟩
  have hne_idx : prevIdx.1 ≠ nextIdx.1 := by
    have hklt : k.1 < c.length := k.2
    intro heq
    have h1 : (k.1 + c.length - 1) % c.length = (k.1 + 1) % c.length := heq
    by_cases hk0 : k.1 = 0
    · simp only [hk0, zero_add] at h1
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      omega
    · have hc1 : k.1 + c.length - 1 = (k.1 - 1) + c.length := by omega
      rw [hc1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1
      by_cases hkl : k.1 + 1 < c.length
      · rw [Nat.mod_eq_of_lt hkl] at h1; omega
      · have hkeq : k.1 + 1 = c.length := by omega
        rw [hkeq, Nat.mod_self] at h1; omega
  have htail_len : c.support.tail.length = c.length := by
    simp [SimpleGraph.Walk.length_support]
  have hget_tail : ∀ i : Fin c.length,
      c.support.tail[i.1]'(by rw [htail_len]; exact i.2) = c.getVert (i.1 + 1) := by
    intro i
    rw [List.getElem_tail, ← SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)]
  have hnd := List.nodup_iff_injective_getElem.mp hc.support_nodup
  have hfin : (⟨prevIdx.1, by rw [htail_len]; exact prevIdx.2⟩ : Fin c.support.tail.length) =
      ⟨nextIdx.1, by rw [htail_len]; exact nextIdx.2⟩ :=
    hnd (by dsimp only; rw [hget_tail prevIdx, hget_tail nextIdx]; exact hsame)
  exact hne_idx (congrArg (fun x : Fin c.support.tail.length => x.1) hfin)

-- Transitivity of PGL2 p on BTOrientedEdge p with stabilizer Iwahori p
private noncomputable def e₀ (p : ℕ) [Fact p.Prime] : BTOrientedEdge p :=
  ⟨(v₀ p, v₁ p), btAdj_v₀_v₁⟩

private lemma btOrientedEdge_act_trans (e : BTOrientedEdge p) :
    ∃ g : PGL2 p, BTOrientedEdge.actEquiv p g (e₀ p) = e := by
  rcases e with ⟨⟨x, y⟩, hxy⟩
  induction x using QuotientGroup.induction_on with
  | H g₁ =>
    have hy0 : btAdj p (v₀ p) (g₁⁻¹ • y) := by
      have := (btAdj_smul_iff g₁⁻¹ (g₁ : BTVertex p) y).mpr hxy
      simpa [v₀] using this
    let t := (neighborOfV₀Equiv (p := p)).symm ⟨g₁⁻¹ • y, hy0⟩
    have ht : ((gl2IntToPGL2 (iwahoriCosetRep t) * omegaPGL p : PGL2 p) : BTVertex p) =
        g₁⁻¹ • y :=
      congrArg Subtype.val ((neighborOfV₀Equiv (p := p)).apply_symm_apply _)
    refine ⟨g₁ * gl2IntToPGL2 (iwahoriCosetRep t), Subtype.ext (Prod.ext ?_ ?_)⟩
    · change ((g₁ * gl2IntToPGL2 (iwahoriCosetRep t) * 1 : PGL2 p) : BTVertex p) = (g₁ : BTVertex p)
      rw [mul_one, QuotientGroup.eq]
      have : (g₁ * gl2IntToPGL2 (iwahoriCosetRep t))⁻¹ * g₁ =
          (gl2IntToPGL2 (iwahoriCosetRep t))⁻¹ := by simp [mul_assoc]
      rw [this]
      exact (PGL2Int p).inv_mem ((mem_PGL2Int_iff _).mpr ⟨_, rfl⟩)
    · change (g₁ * gl2IntToPGL2 (iwahoriCosetRep t)) • (v₁ p) = y
      have : (g₁ * gl2IntToPGL2 (iwahoriCosetRep t)) • (v₁ p) =
          g₁ • ((gl2IntToPGL2 (iwahoriCosetRep t) * omegaPGL p : PGL2 p) : BTVertex p) := by
        simp [v₁, mul_smul]
      rw [this, ht, smul_inv_smul]

private noncomputable def pglQuotIwahoriEquivEdge :
    (PGL2 p ⧸ Iwahori p) ≃ BTOrientedEdge p :=
  Equiv.ofBijective
    (fun q => Quotient.liftOn' q (fun g => BTOrientedEdge.actEquiv p g (e₀ p)) (by
      intro g₁ g₂ h
      rw [QuotientGroup.leftRel_apply, mem_Iwahori_iff_fix_e₀] at h
      apply Subtype.ext
      apply Prod.ext
      · change g₁ • v₀ p = g₂ • v₀ p
        have := congrArg (g₁ • ·) h.1
        simpa [smul_smul] using this.symm
      · change g₁ • v₁ p = g₂ • v₁ p
        have := congrArg (g₁ • ·) h.2
        simpa [smul_smul] using this.symm))
    (by
      constructor
      · intro q₁ q₂ h
        induction q₁ using QuotientGroup.induction_on with
        | H g₁ =>
          induction q₂ using QuotientGroup.induction_on with
          | H g₂ =>
            rw [QuotientGroup.eq, mem_Iwahori_iff_fix_e₀]
            have h1 : g₁ • v₀ p = g₂ • v₀ p := congrArg (fun e : BTOrientedEdge p => e.1.1) h
            have h2 : g₁ • v₁ p = g₂ • v₁ p := congrArg (fun e : BTOrientedEdge p => e.1.2) h
            exact ⟨by rw [mul_smul, ← h1, inv_smul_smul], by rw [mul_smul, ← h2, inv_smul_smul]⟩
      · intro e
        obtain ⟨g, hg⟩ := btOrientedEdge_act_trans e
        exact ⟨g, hg⟩)

private instance instCountableBTVertex : Countable (BTVertex p) := by
  have h1 : ∀ n : ℕ, Finite { x : BTVertex p // btDist0 x = n } := by
    intro n
    induction n with
    | zero =>
      exact Finite.of_injective (fun _ : { x : BTVertex p // btDist0 x = 0 } => ()) (fun a b _ => by
        apply Subtype.ext
        rw [(btDist0_eq_zero_iff a.1).mp a.2, (btDist0_eq_zero_iff b.1).mp b.2])
    | succ k ih =>
      have : Finite { x : BTVertex p // btDist0 x = k } := ih
      have : ∀ x : { x : BTVertex p // btDist0 x = k },
          Finite { w : BTVertex p // btAdj p x.1 w } := fun x => finite_neighbors x.1
      let f : { x : BTVertex p // btDist0 x = k + 1 } →
          Σ x : { x : BTVertex p // btDist0 x = k }, { w : BTVertex p // btAdj p x.1 w } :=
        fun y =>
          let hpar := (btDist0_neighbors y.1 (by omega)).2
          ⟨⟨hpar.choose, hpar.choose_spec.1.2.trans (by rw [y.2]; simp)⟩,
            ⟨y.1, btAdj_symm hpar.choose_spec.1.1⟩⟩
      exact Finite.of_injective f (fun a b hab => by
        have h2 : (f a).2.1 = (f b).2.1 := congrArg (fun s => s.2.1) hab
        exact Subtype.ext h2)
  have : ∀ n : ℕ, Countable { x : BTVertex p // btDist0 x = n } := fun n =>
    have := h1 n; inferInstance
  exact Function.Surjective.countable (f := fun s : Σ n : ℕ, { x : BTVertex p // btDist0 x = n } => s.2.1)
    (fun x => ⟨⟨btDist0 x, ⟨x, rfl⟩⟩, rfl⟩)

private instance instCountableBTOrientedEdge : Countable (BTOrientedEdge p) :=
  Subtype.countable

end Section1_PadicMatricesAndTree

section Section2_HaarMeasure

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]

private noncomputable def pgl2IntPositiveCompact (p : ℕ) [Fact p.Prime] :
    TopologicalSpace.PositiveCompacts (PGL2 p) where
  carrier := (PGL2Int p : Set (PGL2 p))
  isCompact' := isCompact_PGL2Int
  interior_nonempty' := ⟨1, by rw [isOpen_PGL2Int.interior_eq]; exact (PGL2Int p).one_mem⟩

private lemma haar_exists_with_K_vol (c : ℝ) (hc : 0 < c) :
    ∃ μ : Measure (PGL2 p), μ.IsHaarMeasure ∧
      μ (PGL2Int p : Set (PGL2 p)) = ENNReal.ofReal c := by
  let μ₀ := Measure.haarMeasure (pgl2IntPositiveCompact p)
  have hc0 : ENNReal.ofReal c ≠ 0 := by simp [hc]
  have hctop : ENNReal.ofReal c ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨ENNReal.ofReal c • μ₀, Measure.IsHaarMeasure.smul μ₀ hc0 hctop, ?_⟩
  simp only [Measure.smul_apply, smul_eq_mul]
  have h1 : μ₀ (PGL2Int p : Set (PGL2 p)) = 1 :=
    Measure.haarMeasure_self (K₀ := pgl2IntPositiveCompact p)
  rw [h1, mul_one]

omit [BorelSpace (PGL2 p)] in
private lemma haar_K_pos (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] :
    0 < μ (PGL2Int p : Set (PGL2 p)) :=
  isOpen_PGL2Int.measure_pos μ ⟨1, (PGL2Int p).one_mem⟩

omit [BorelSpace (PGL2 p)] in
private lemma haar_K_lt_top (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] :
    μ (PGL2Int p : Set (PGL2 p)) < ∞ :=
  isCompact_PGL2Int.measure_lt_top

omit [BorelSpace (PGL2 p)] in
private lemma haar_K_toReal_pos (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] :
    0 < (μ (PGL2Int p : Set (PGL2 p))).toReal :=
  ENNReal.toReal_pos (haar_K_pos μ).ne' (haar_K_lt_top μ).ne

private lemma haar_Iwahori_eq (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] :
    μ (Iwahori p : Set (PGL2 p)) = μ (PGL2Int p : Set (PGL2 p)) / ((p + 1 : ℕ) : ℝ≥0∞) := by
  let S : Option (Fin p) → Set (PGL2 p) := fun t =>
    (gl2IntToPGL2 (iwahoriCosetRep t) * ·) '' (Iwahori p : Set (PGL2 p))
  have hcover : (PGL2Int p : Set (PGL2 p)) = ⋃ t : Option (Fin p), S t := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iUnion, Set.mem_image, S, mem_PGL2Int_iff]
    constructor
    · rintro ⟨A, rfl⟩
      obtain ⟨t, ht, _⟩ := iwahoriCosetRep_unique_exists A
      refine ⟨t, (gl2IntToPGL2 (iwahoriCosetRep t))⁻¹ * gl2IntToPGL2 A, ht, ?_⟩
      simp
    · rintro ⟨t, i, hi, rfl⟩
      have hmem : gl2IntToPGL2 (iwahoriCosetRep t) * i ∈ PGL2Int p :=
        (PGL2Int p).mul_mem ((mem_PGL2Int_iff _).mpr ⟨_, rfl⟩) ((mem_Iwahori_iff i).mp hi).1
      exact (mem_PGL2Int_iff _).mp hmem
  have hdisj : Pairwise fun t₁ t₂ => Disjoint (S t₁) (S t₂) := by
    intro t₁ t₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨i₁, hi₁, rfl⟩ ⟨i₂, hi₂, hEq⟩
    dsimp only at hEq
    apply hne
    have hmul : (gl2IntToPGL2 (iwahoriCosetRep t₂))⁻¹ * gl2IntToPGL2 (iwahoriCosetRep t₁) ∈
        Iwahori p := by
      have : (gl2IntToPGL2 (iwahoriCosetRep t₂))⁻¹ * gl2IntToPGL2 (iwahoriCosetRep t₁) =
          i₂ * i₁⁻¹ := by
        calc
          (gl2IntToPGL2 (iwahoriCosetRep t₂))⁻¹ * gl2IntToPGL2 (iwahoriCosetRep t₁) =
              (gl2IntToPGL2 (iwahoriCosetRep t₂))⁻¹ *
                (gl2IntToPGL2 (iwahoriCosetRep t₁) * i₁) * i₁⁻¹ := by simp [mul_assoc]
          _ = (gl2IntToPGL2 (iwahoriCosetRep t₂))⁻¹ *
                (gl2IntToPGL2 (iwahoriCosetRep t₂) * i₂) * i₁⁻¹ := by rw [← hEq]
          _ = i₂ * i₁⁻¹ := by simp
      rw [this]
      exact (Iwahori p).mul_mem hi₂ ((Iwahori p).inv_mem hi₁)
    have hu := iwahoriCosetRep_unique_exists (iwahoriCosetRep t₁)
    have hself : (gl2IntToPGL2 (iwahoriCosetRep t₁))⁻¹ * gl2IntToPGL2 (iwahoriCosetRep t₁) ∈
        Iwahori p := by simp
    exact (hu.unique hmul hself).symm
  have hmeas : ∀ t : Option (Fin p), MeasurableSet (S t) := fun t =>
    ((Homeomorph.mulLeft (gl2IntToPGL2 (iwahoriCosetRep t))).isOpenMap _ isOpen_Iwahori).measurableSet
  have hval : μ (PGL2Int p : Set (PGL2 p)) = ((p + 1 : ℕ) : ℝ≥0∞) * μ (Iwahori p : Set (PGL2 p)) := by
    rw [hcover, measure_iUnion hdisj hmeas]
    have hconst : ∀ t : Option (Fin p), μ (S t) = μ (Iwahori p : Set (PGL2 p)) := fun t => by
      simp [S, Set.image_mul_left,
        MeasureTheory.measure_preimage_mul μ (gl2IntToPGL2 (iwahoriCosetRep t))⁻¹
          (Iwahori p : Set (PGL2 p))]
    simp_rw [hconst, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hval, mul_comm, ENNReal.mul_div_cancel_right (by simp) (by simp)]

private lemma haar_eq_smul_K (μ ν : Measure (PGL2 p)) [μ.IsHaarMeasure] [ν.IsHaarMeasure] :
    ν = (ν (PGL2Int p : Set (PGL2 p)) / μ (PGL2Int p : Set (PGL2 p))) • μ := by
  have h := Measure.isMulLeftInvariant_eq_smul ν μ
  have hK := congrArg (fun m : Measure (PGL2 p) => m (PGL2Int p : Set (PGL2 p))) h
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hK
  have hfac : (Measure.haarScalarFactor ν μ : ℝ≥0∞) =
      ν (PGL2Int p : Set (PGL2 p)) / μ (PGL2Int p : Set (PGL2 p)) := by
    rw [hK, ENNReal.mul_div_cancel_right (haar_K_pos μ).ne' (haar_K_lt_top μ).ne]
  rw [← hfac]
  exact h

omit [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)] in
private lemma diagPGL_pow (m : ℕ) : diagPGL p m = (diagPGL p 1) ^ m := by
  induction m with
  | zero =>
    show QuotientGroup.mk' (Subgroup.center (GL2 p)) (diagMat p 0) = 1
    have : diagMat p 0 = 1 := by
      apply Units.ext; ext i j; rw [diagMat_val]; fin_cases i <;> fin_cases j <;> simp
    rw [this, map_one]
  | succ k ih =>
    rw [pow_succ, ← ih]
    show QuotientGroup.mk' (Subgroup.center (GL2 p)) (diagMat p (k + 1)) =
      QuotientGroup.mk' (Subgroup.center (GL2 p)) (diagMat p k * diagMat p 1)
    congr 1
    apply Units.ext; ext i j
    rw [Units.val_mul, diagMat_val, diagMat_val, diagMat_val]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

omit [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)] in
private lemma omegaPGL_conj_diagPGL_one :
    omegaPGL p * diagPGL p 1 * omegaPGL p = (diagPGL p 1)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  show QuotientGroup.mk' (Subgroup.center (GL2 p))
    (omegaMat p * diagMat p 1 * omegaMat p * diagMat p 1) = 1
  rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk',
    Matrix.GeneralLinearGroup.center_eq_range_scalar]
  refine ⟨Units.mk0 ((p : ℚ_[p]) ^ 2) (pow_ne_zero 2 p_ne_zero_padic), ?_⟩
  apply Units.ext; ext i j
  have hom : (omegaMat p).1 = !![(0 : ℚ_[p]), 1; (p : ℚ_[p]), 0] := rfl
  have hsc : (Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.mk0 ((p : ℚ_[p]) ^ 2) (pow_ne_zero 2 p_ne_zero_padic))).1 =
      Matrix.scalar (Fin 2) ((p : ℚ_[p]) ^ 2) := rfl
  rw [Units.val_mul, Units.val_mul, Units.val_mul, hom, diagMat_val, hsc]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, sq]

private lemma modularCharacter_pgl2_eq_one (g : PGL2 p) :
    Measure.modularCharacter g = 1 := by
  have hK : ∀ k ∈ PGL2Int p, Measure.modularCharacter k = 1 := by
    intro k hk
    let μ := Measure.haarMeasure (pgl2IntPositiveCompact p)
    have hmap := Measure.map_right_mul_eq_modularCharacterFun_smul μ k
    have hval := congrArg (fun m : Measure (PGL2 p) => m (PGL2Int p : Set (PGL2 p))) hmap
    rw [Measure.map_apply (measurable_mul_const k) isOpen_PGL2Int.measurableSet] at hval
    have hpre : (· * k) ⁻¹' (PGL2Int p : Set (PGL2 p)) = (PGL2Int p : Set (PGL2 p)) := by
      ext x; simp [mul_mem_cancel_right hk]
    rw [hpre] at hval
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hval
    have h1 : μ (PGL2Int p : Set (PGL2 p)) = 1 :=
      Measure.haarMeasure_self (K₀ := pgl2IntPositiveCompact p)
    rw [h1, mul_one] at hval
    exact ENNReal.coe_inj.mp hval.symm
  have ha : Measure.modularCharacter (diagPGL p 1) = 1 := by
    have hconj := congrArg (Measure.modularCharacter (G := PGL2 p))
      (omegaPGL_conj_diagPGL_one (p := p))
    simp only [map_mul] at hconj
    have hom2 : Measure.modularCharacter (omegaPGL p) * Measure.modularCharacter (omegaPGL p) = 1 := by
      rw [← map_mul, omegaPGL_mul_self, map_one]
    have hmul : Measure.modularCharacter (diagPGL p 1) * Measure.modularCharacter (diagPGL p 1)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    have h1 : Measure.modularCharacter (diagPGL p 1) =
        Measure.modularCharacter (diagPGL p 1)⁻¹ := by
      calc
        Measure.modularCharacter (diagPGL p 1) =
            (Measure.modularCharacter (omegaPGL p) * Measure.modularCharacter (omegaPGL p)) *
              Measure.modularCharacter (diagPGL p 1) := by rw [hom2, one_mul]
        _ = Measure.modularCharacter (omegaPGL p) * Measure.modularCharacter (diagPGL p 1) *
              Measure.modularCharacter (omegaPGL p) := by ring
        _ = Measure.modularCharacter (diagPGL p 1)⁻¹ := hconj
    have hsq : Measure.modularCharacter (diagPGL p 1) ^ 2 = 1 := by
      rw [← h1] at hmul; rw [sq]; exact hmul
    exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp hsq
  obtain ⟨k₁, hk₁, k₂, hk₂, m, rfl⟩ := cartan_decomp g
  rw [map_mul, map_mul, hK k₁ hk₁, hK k₂ hk₂, diagPGL_pow, map_pow, ha, one_pow, one_mul, mul_one]

private lemma isMulRightInvariant_pgl2 (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  constructor
  intro g
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul μ g]
  change (Measure.modularCharacter g) • μ = μ
  rw [modularCharacter_pgl2_eq_one g, one_smul]

private lemma isInvInvariant_pgl2 (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] :
    μ.IsInvInvariant := by
  have : μ.IsMulRightInvariant := isMulRightInvariant_pgl2 μ
  have : μ.inv.IsMulLeftInvariant := by
    constructor
    intro g
    rw [Measure.inv_def, Measure.map_map (measurable_const_mul g) measurable_inv]
    have hcomp : (fun x : PGL2 p => g * x) ∘ Inv.inv = Inv.inv ∘ (fun x : PGL2 p => x * g⁻¹) := by
      ext x; simp [mul_inv_rev]
    rw [hcomp, ← Measure.map_map measurable_inv (measurable_mul_const g⁻¹),
      MeasureTheory.map_mul_right_eq_self μ g⁻¹]
  have : IsFiniteMeasureOnCompacts μ.inv := by
    constructor
    intro K hK
    rw [Measure.inv_def, Measure.map_apply measurable_inv hK.measurableSet]
    exact ((Homeomorph.inv (PGL2 p)).isClosedEmbedding.isCompact_preimage hK).measure_lt_top
  have heq := Measure.isMulLeftInvariant_eq_smul μ.inv μ
  have hK := congrArg (fun m : Measure (PGL2 p) => m (PGL2Int p : Set (PGL2 p))) heq
  have hinvK : μ.inv (PGL2Int p : Set (PGL2 p)) = μ (PGL2Int p : Set (PGL2 p)) := by
    rw [Measure.inv_def, Measure.map_apply measurable_inv isOpen_PGL2Int.measurableSet]
    have : Inv.inv ⁻¹' (PGL2Int p : Set (PGL2 p)) = (PGL2Int p : Set (PGL2 p)) := by
      ext x; simp
    rw [this]
  rw [hinvK] at hK
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hK
  have hc : (Measure.haarScalarFactor μ.inv μ : ℝ≥0∞) = 1 := by
    have hmul : (Measure.haarScalarFactor μ.inv μ : ℝ≥0∞) * μ (PGL2Int p : Set (PGL2 p)) =
        1 * μ (PGL2Int p : Set (PGL2 p)) := by rw [one_mul]; exact hK.symm
    exact (ENNReal.mul_left_inj (haar_K_pos μ).ne' (haar_K_lt_top μ).ne).mp hmul
  constructor
  rw [heq]
  have hc1 : Measure.haarScalarFactor μ.inv μ = 1 := ENNReal.coe_inj.mp hc
  rw [hc1, one_smul]

private lemma lintegral_comp_actEdge (μ : Measure (PGL2 p)) [μ.IsHaarMeasure]
    (F : BTOrientedEdge p → ℝ≥0∞) :
    ∫⁻ g, F (BTOrientedEdge.actEquiv p g (e₀ p)) ∂μ =
      μ (Iwahori p : Set (PGL2 p)) * ∑' e : BTOrientedEdge p, F e := by
  let rep : BTOrientedEdge p → PGL2 p := fun e =>
    Quotient.out (pglQuotIwahoriEquivEdge.symm e)
  have hrep : ∀ e : BTOrientedEdge p, BTOrientedEdge.actEquiv p (rep e) (e₀ p) = e := by
    intro e
    have h1 := pglQuotIwahoriEquivEdge.apply_symm_apply e
    have h2 : (rep e : PGL2 p ⧸ Iwahori p) = pglQuotIwahoriEquivEdge.symm e :=
      Quotient.out_eq _
    rw [← h2] at h1
    exact h1
  let S : BTOrientedEdge p → Set (PGL2 p) := fun e =>
    (rep e * ·) '' (Iwahori p : Set (PGL2 p))
  have hcover : (Set.univ : Set (PGL2 p)) = ⋃ e : BTOrientedEdge p, S e := by
    ext g
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_image, S, true_iff]
    let e := BTOrientedEdge.actEquiv p g (e₀ p)
    have hq : ((rep e : PGL2 p) : PGL2 p ⧸ Iwahori p) = (g : PGL2 p ⧸ Iwahori p) :=
      pglQuotIwahoriEquivEdge.injective (hrep e)
    rw [QuotientGroup.eq] at hq
    exact ⟨e, (rep e)⁻¹ * g, hq, by simp⟩
  have hdisj : Pairwise fun e₁ e₂ => Disjoint (S e₁) (S e₂) := by
    intro e₁ e₂ hne
    rw [Set.disjoint_left]
    rintro g ⟨i₁, hi₁, rfl⟩ ⟨i₂, hi₂, hEq⟩
    dsimp only at hEq
    apply hne
    have hact : ∀ (e : BTOrientedEdge p) (i : PGL2 p), i ∈ Iwahori p →
        BTOrientedEdge.actEquiv p (rep e * i) (e₀ p) = e := by
      intro e i hi
      have h1 : BTOrientedEdge.actEquiv p i (e₀ p) = e₀ p :=
        Subtype.ext (Prod.ext ((mem_Iwahori_iff_fix_e₀ i).mp hi).1
          ((mem_Iwahori_iff_fix_e₀ i).mp hi).2)
      calc
        BTOrientedEdge.actEquiv p (rep e * i) (e₀ p) =
            BTOrientedEdge.actEquiv p (rep e) (BTOrientedEdge.actEquiv p i (e₀ p)) := by
              apply Subtype.ext; apply Prod.ext <;> simp [BTOrientedEdge.actEquiv, mul_smul]
        _ = BTOrientedEdge.actEquiv p (rep e) (e₀ p) := by rw [h1]
        _ = e := hrep e
    have h1 := hact e₁ i₁ hi₁
    have h2 := hact e₂ i₂ hi₂
    rw [hEq] at h2
    exact h1.symm.trans h2
  have hmeas : ∀ e : BTOrientedEdge p, MeasurableSet (S e) := fun e =>
    ((Homeomorph.mulLeft (rep e)).isOpenMap _ isOpen_Iwahori).measurableSet
  rw [← setLIntegral_univ, hcover, lintegral_iUnion hmeas hdisj]
  have hterm : ∀ e : BTOrientedEdge p,
      ∫⁻ g in S e, F (BTOrientedEdge.actEquiv p g (e₀ p)) ∂μ =
        μ (Iwahori p : Set (PGL2 p)) * F e := by
    intro e
    have hconst : Set.EqOn (fun g => F (BTOrientedEdge.actEquiv p g (e₀ p))) (fun _ => F e) (S e) := by
      rintro g ⟨i, hi, rfl⟩
      dsimp only
      congr 1
      have h1 : BTOrientedEdge.actEquiv p i (e₀ p) = e₀ p :=
        Subtype.ext (Prod.ext ((mem_Iwahori_iff_fix_e₀ i).mp hi).1
          ((mem_Iwahori_iff_fix_e₀ i).mp hi).2)
      calc
        BTOrientedEdge.actEquiv p (rep e * i) (e₀ p) =
            BTOrientedEdge.actEquiv p (rep e) (BTOrientedEdge.actEquiv p i (e₀ p)) := by
              apply Subtype.ext; apply Prod.ext <;> simp [BTOrientedEdge.actEquiv, mul_smul]
        _ = BTOrientedEdge.actEquiv p (rep e) (e₀ p) := by rw [h1]
        _ = e := hrep e
    rw [setLIntegral_congr_fun (hmeas e) hconst, setLIntegral_const, mul_comm]
    congr 1
    simp [S, Set.image_mul_left,
      MeasureTheory.measure_preimage_mul μ (rep e)⁻¹ (Iwahori p : Set (PGL2 p))]
  simp_rw [hterm, ENNReal.tsum_mul_left]

end Section2_HaarMeasure

section Section3_SteinbergRepresentation

open scoped Classical

variable {p : ℕ} [Fact p.Prime]

-- 3.1: SteinbergSubmodule p is closed, so SteinbergSpace p = SteinbergSubmodule p
private lemma isClosed_SteinbergSubmodule :
    IsClosed (SteinbergSubmodule p : Set (BTL2 p)) := by
  have hEq : (SteinbergSubmodule p : Set (BTL2 p)) =
      (⋂ e : BTOrientedEdge p,
        { f : BTL2 p | (f : BTOrientedEdge p → ℂ) (BTOrientedEdge.rev p e) = -(f : BTOrientedEdge p → ℂ) e }) ∩
      (⋂ v : BTVertex p,
        { f : BTL2 p |
          HasSum (fun w : { w : BTVertex p // btAdj p v w } =>
            (f : BTOrientedEdge p → ℂ) ⟨(v, w.1), w.2⟩) 0 }) := by
    ext f
    simp [SteinbergSubmodule]
  rw [hEq]
  refine (isClosed_iInter fun e => ?_).inter (isClosed_iInter fun v => ?_)
  · have hc1 : Continuous (fun f : BTL2 p => (f : BTOrientedEdge p → ℂ) (BTOrientedEdge.rev p e)) :=
      (lp.evalCLM ℂ (fun _ : BTOrientedEdge p => ℂ) 2 (BTOrientedEdge.rev p e)).continuous
    have hc2 : Continuous (fun f : BTL2 p => -((f : BTOrientedEdge p → ℂ) e)) :=
      (lp.evalCLM ℂ (fun _ : BTOrientedEdge p => ℂ) 2 e).continuous.neg
    exact isClosed_eq hc1 hc2
  · have hfin : Finite { w : BTVertex p // btAdj p v w } := finite_neighbors v
    let : Fintype { w : BTVertex p // btAdj p v w } := Fintype.ofFinite _
    have hsum_eq : { f : BTL2 p |
        HasSum (fun w : { w : BTVertex p // btAdj p v w } =>
          (f : BTOrientedEdge p → ℂ) ⟨(v, w.1), w.2⟩) 0 } =
        { f : BTL2 p |
          (∑ w : { w : BTVertex p // btAdj p v w },
            (f : BTOrientedEdge p → ℂ) ⟨(v, w.1), w.2⟩) = 0 } := by
      ext f
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun h => (hasSum_fintype _).unique h, fun h => h ▸ hasSum_fintype _⟩
    rw [hsum_eq]
    have hcsum : Continuous (fun f : BTL2 p =>
        ∑ w : { w : BTVertex p // btAdj p v w }, (f : BTOrientedEdge p → ℂ) ⟨(v, w.1), w.2⟩) :=
      continuous_finsetSum _ fun w _ =>
        (lp.evalCLM ℂ (fun _ : BTOrientedEdge p => ℂ) 2 ⟨(v, w.1), w.2⟩).continuous
    exact isClosed_eq hcsum continuous_const

private lemma steinbergSpace_mem_submodule (f : SteinbergSpace p) :
    f.1 ∈ SteinbergSubmodule p := by
  have h : f.1 ∈ (SteinbergSpace p : Set (BTL2 p)) := f.2
  rw [Submodule.topologicalClosure_coe, isClosed_SteinbergSubmodule.closure_eq] at h
  exact h

private lemma steinberg_alt (f : SteinbergSpace p) (e : BTOrientedEdge p) :
    (f.1 : BTOrientedEdge p → ℂ) (BTOrientedEdge.rev p e) = -(f.1 : BTOrientedEdge p → ℂ) e :=
  (steinbergSpace_mem_submodule f).1 e

private lemma steinberg_harm_finset (f : SteinbergSpace p) (v : BTVertex p)
    [Fintype { w : BTVertex p // btAdj p v w }] :
    (∑ w : { w : BTVertex p // btAdj p v w }, (f.1 : BTOrientedEdge p → ℂ) ⟨(v, w.1), w.2⟩) = 0 :=
  (hasSum_fintype _).unique ((steinbergSpace_mem_submodule f).2 v)

private lemma steinbergRep_apply_edge (g : PGL2 p) (f : SteinbergSpace p) (e : BTOrientedEdge p) :
    (((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) f).1 : BTOrientedEdge p → ℂ) e =
      (f.1 : BTOrientedEdge p → ℂ) (BTOrientedEdge.actEquiv p g⁻¹ e) := rfl

private lemma steinbergRep_mul (g₁ g₂ : PGL2 p) (f : SteinbergSpace p) :
    (SteinbergRep p (g₁ * g₂) : SteinbergSpace p →L[ℂ] SteinbergSpace p) f =
      (SteinbergRep p g₁ : SteinbergSpace p →L[ℂ] SteinbergSpace p)
        ((SteinbergRep p g₂ : SteinbergSpace p →L[ℂ] SteinbergSpace p) f) :=
  congrArg (fun u : unitary (SteinbergSpace p →L[ℂ] SteinbergSpace p) =>
    (u : SteinbergSpace p →L[ℂ] SteinbergSpace p) f) ((SteinbergRep p).map_mul g₁ g₂)

private lemma steinbergRep_one (f : SteinbergSpace p) :
    (SteinbergRep p 1 : SteinbergSpace p →L[ℂ] SteinbergSpace p) f = f :=
  congrArg (fun u : unitary (SteinbergSpace p →L[ℂ] SteinbergSpace p) =>
    (u : SteinbergSpace p →L[ℂ] SteinbergSpace p) f) ((SteinbergRep p).map_one)

-- 3.2: Distance to v₁, bipartition into C₀ and C₁, and radial shells
private noncomputable def btDist1 (x : BTVertex p) : ℕ :=
  btDist0 (omegaPGL p • x)

private lemma btDist1_v₀ : btDist1 (v₀ p) = 1 := by
  have h1 : omegaPGL p • v₀ p = v₁ p := by
    change ((omegaPGL p * 1 : PGL2 p) : BTVertex p) = v₁ p; simp [v₁]
  rw [btDist1, h1, ← btAdj_v₀_iff]
  exact btAdj_v₀_v₁

private lemma btDist1_v₁ : btDist1 (v₁ p) = 0 := by
  have h1 : omegaPGL p • v₁ p = v₀ p := by
    change ((omegaPGL p * omegaPGL p : PGL2 p) : BTVertex p) = v₀ p
    rw [omegaPGL_mul_self]; rfl
  rw [btDist1, h1, btDist0_v₀]

private lemma btDist0_v₁ : btDist0 (v₁ p) = 1 :=
  (btAdj_v₀_iff (v₁ p)).mp btAdj_v₀_v₁

private lemma btDist1_eq_zero_iff (x : BTVertex p) : btDist1 x = 0 ↔ x = v₁ p := by
  rw [btDist1, btDist0_eq_zero_iff]
  constructor
  · intro h
    have := congrArg (omegaPGL p • ·) h
    have h1 : omegaPGL p • (omegaPGL p • x) = x := by
      rw [smul_smul, omegaPGL_mul_self, one_smul]
    rw [h1] at this
    simpa [v₀, v₁] using this
  · rintro rfl
    change ((omegaPGL p * omegaPGL p : PGL2 p) : BTVertex p) = v₀ p
    rw [omegaPGL_mul_self]; rfl

private lemma btAdj_v₁_iff (x : BTVertex p) : btAdj p (v₁ p) x ↔ btDist1 x = 1 := by
  have h1 : btAdj p (v₁ p) x ↔ btAdj p (omegaPGL p • v₁ p) (omegaPGL p • x) :=
    (btAdj_smul_iff (omegaPGL p) (v₁ p) x).symm
  have h2 : omegaPGL p • v₁ p = v₀ p := by
    change ((omegaPGL p * omegaPGL p : PGL2 p) : BTVertex p) = v₀ p
    rw [omegaPGL_mul_self]; rfl
  rw [h1, h2, btAdj_v₀_iff, btDist1]

private lemma btDist1_neighbors (x : BTVertex p) (hx : 1 ≤ btDist1 x) :
    (∀ w : BTVertex p, btAdj p x w → btDist1 w = btDist1 x - 1 ∨ btDist1 w = btDist1 x + 1) ∧
    (∃! w : BTVertex p, btAdj p x w ∧ btDist1 w = btDist1 x - 1) := by
  obtain ⟨hd, hu⟩ := btDist0_neighbors (omegaPGL p • x) hx
  constructor
  · intro w hw
    exact hd (omegaPGL p • w) ((btAdj_smul_iff (omegaPGL p) x w).mpr hw)
  · obtain ⟨u, ⟨hxu, hdu⟩, huniq⟩ := hu
    refine ⟨omegaPGL p • u, ⟨?_, ?_⟩, ?_⟩
    · have := (btAdj_smul_iff (omegaPGL p) (omegaPGL p • x) u).mpr hxu
      rwa [smul_smul, omegaPGL_mul_self, one_smul] at this
    · rw [btDist1, smul_smul, omegaPGL_mul_self, one_smul]; exact hdu
    · rintro w ⟨hw, hdw⟩
      have h1 : omegaPGL p • w = u := huniq (omegaPGL p • w)
        ⟨(btAdj_smul_iff (omegaPGL p) x w).mpr hw, hdw⟩
      have h2 := congrArg (omegaPGL p • ·) h1
      rwa [smul_smul, omegaPGL_mul_self, one_smul] at h2

private lemma btDist0_btDist1_dichotomy :
    ∀ n : ℕ, ∀ x : BTVertex p, btDist0 x = n →
      btDist1 x = n + 1 ∨ n = btDist1 x + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    rcases n with _ | _ | m
    · -- n = 0
      rw [(btDist0_eq_zero_iff x).mp hx, btDist1_v₀]; exact Or.inl rfl
    · -- n = 1
      by_cases hv : x = v₁ p
      · rw [hv, btDist1_v₁]; exact Or.inr rfl
      · left
        have hadj : btAdj p (v₁ p) (omegaPGL p • x) := by
          have h1 : btAdj p (v₀ p) x := (btAdj_v₀_iff x).mpr hx
          have h2 := (btAdj_smul_iff (omegaPGL p) (v₀ p) x).mpr h1
          have hv01 : omegaPGL p • v₀ p = v₁ p := by
            change ((omegaPGL p * 1 : PGL2 p) : BTVertex p) = v₁ p; simp [v₁]
          rwa [hv01] at h2
        have h1 : btDist0 (v₁ p) = 1 := btDist0_v₁
        obtain ⟨hd, _⟩ := btDist0_neighbors (v₁ p) (by omega)
        rcases hd (omegaPGL p • x) hadj with h0 | h2
        · rw [h1] at h0
          have : omegaPGL p • x = v₀ p := (btDist0_eq_zero_iff _).mp h0
          exact absurd ((btDist1_eq_zero_iff x).mp (by rw [btDist1, this, btDist0_v₀])) hv
        · rw [h1] at h2; exact h2
    · -- n = m + 2
      obtain ⟨w, ⟨hxw, hdw⟩, _⟩ := (btDist0_neighbors x (by omega)).2
      rw [hx] at hdw
      have hdw' : btDist0 w = m + 1 := hdw
      obtain ⟨w', ⟨hww', hdw''_raw⟩, _⟩ := (btDist0_neighbors w (by omega)).2
      rw [hdw'] at hdw''_raw
      have hdw'' : btDist0 w' = m := hdw''_raw
      have hxne : x ≠ w' := by
        intro heq; rw [heq] at hx; omega
      rcases ih (m + 1) (by omega) w hdw' with hC0 | hC1
      · -- w is in C₀: btDist1 w = m + 2 >= 2
        left
        obtain ⟨hd1, hu1⟩ := btDist1_neighbors w (by omega)
        have hw'_d1 : btDist1 w' = m + 1 := by
          rcases hd1 w' hww' with h | h
          · rw [hC0] at h; exact h
          · exfalso
            rw [hC0] at h
            rcases ih m (by omega) w' hdw'' with h' | h' <;> omega
        rcases hd1 x (btAdj_symm hxw) with hx1 | hx1
        · exfalso
          rw [hC0] at hx1
          have : x = w' := hu1.unique ⟨btAdj_symm hxw, by rw [hC0]; exact hx1⟩
            ⟨hww', by rw [hC0]; exact hw'_d1⟩
          exact hxne this
        · rw [hC0] at hx1; exact hx1
      · -- w is in C₁: m + 1 = btDist1 w + 1, so btDist1 w = m
        right
        rcases m with _ | m'
        · -- m = 0, so btDist1 w = 0, w = v₁ p
          have hwv1 : w = v₁ p := (btDist1_eq_zero_iff w).mp (by omega)
          have hx1 : btDist1 x = 1 := (btAdj_v₁_iff x).mp (hwv1 ▸ btAdj_symm hxw)
          omega
        · -- m = m' + 1, so btDist1 w = m' + 1 >= 1
          obtain ⟨hd1, hu1⟩ := btDist1_neighbors w (by omega)
          have hw'_d1 : btDist1 w' = m' := by
            rcases hd1 w' hww' with h | h
            · omega
            · exfalso
              -- If btDist1 w' = m' + 2 = btDist0 w' + 1, then w' is in C₀.
              -- Wait: if w' has btDist0 = m' + 1 >= 1 and btDist1 = m' + 2, then its btDist0-parent w'' has btDist1 = m' + 1,
              -- forcing w = w'' (impossible since btDist0 w = m' + 2 != m')!
              obtain ⟨w'', ⟨hw'w'', hdw''2⟩, _⟩ := (btDist0_neighbors w' (by omega)).2
              rw [hdw''] at hdw''2
              obtain ⟨hd1', hu1'⟩ := btDist1_neighbors w' (by omega)
              have hw''_d1 : btDist1 w'' = m' + 1 := by
                rcases hd1' w'' hw'w'' with h1 | h1
                · omega
                · exfalso
                  rcases ih m' (by omega) w'' hdw''2 with h2 | h2 <;> omega
              have hww'' : w = w'' := hu1'.unique ⟨btAdj_symm hww', by omega⟩
                ⟨hw'w'', by omega⟩
              rw [hww''] at hdw'; omega
          rcases hd1 x (btAdj_symm hxw) with hx1 | hx1
          · exfalso
            have : x = w' := hu1.unique ⟨btAdj_symm hxw, hx1⟩ ⟨hww', by omega⟩
            exact hxne this
          · omega

private def inC1 (x : BTVertex p) : Prop := btDist1 x < btDist0 x

private noncomputable def rVert (x : BTVertex p) : ℕ := min (btDist0 x) (btDist1 x)

private lemma btDist_of_inC1 {x : BTVertex p} (h : inC1 x) :
    btDist0 x = btDist1 x + 1 ∧ rVert x = btDist1 x := by
  have hd := btDist0_btDist1_dichotomy (btDist0 x) x rfl
  unfold inC1 at h
  unfold rVert
  constructor <;> omega

private lemma btDist_of_not_inC1 {x : BTVertex p} (h : ¬ inC1 x) :
    btDist1 x = btDist0 x + 1 ∧ rVert x = btDist0 x := by
  have hd := btDist0_btDist1_dichotomy (btDist0 x) x rfl
  unfold inC1 at h
  unfold rVert
  constructor <;> omega

private lemma inC1_omega_iff (x : BTVertex p) :
    inC1 (omegaPGL p • x) ↔ ¬ inC1 x := by
  have h1 : btDist0 (omegaPGL p • x) = btDist1 x := rfl
  have h2 : btDist1 (omegaPGL p • x) = btDist0 x := by
    rw [btDist1, smul_smul, omegaPGL_mul_self, one_smul]
  have hd := btDist0_btDist1_dichotomy (btDist0 x) x rfl
  unfold inC1
  rw [h1, h2]
  omega

private lemma rVert_omega (x : BTVertex p) : rVert (omegaPGL p • x) = rVert x := by
  have h1 : btDist0 (omegaPGL p • x) = btDist1 x := rfl
  have h2 : btDist1 (omegaPGL p • x) = btDist0 x := by
    rw [btDist1, smul_smul, omegaPGL_mul_self, one_smul]
  unfold rVert
  rw [h1, h2, min_comm]

private lemma inC1_v₁ : inC1 (v₁ p) := by
  unfold inC1; rw [btDist1_v₁, btDist0_v₁]; omega

private lemma not_inC1_v₀ : ¬ inC1 (v₀ p) := by
  unfold inC1; rw [btDist1_v₀, btDist0_v₀]; omega

private lemma rVert_eq_zero_iff (x : BTVertex p) : rVert x = 0 ↔ x = v₀ p ∨ x = v₁ p := by
  unfold rVert
  rw [min_eq_iff]
  constructor
  · rintro (⟨h0, _⟩ | ⟨h1, _⟩)
    · exact Or.inl ((btDist0_eq_zero_iff x).mp h0)
    · exact Or.inr ((btDist1_eq_zero_iff x).mp h1)
  · rintro (rfl | rfl)
    · left; rw [btDist0_v₀, btDist1_v₀]; omega
    · right; rw [btDist0_v₁, btDist1_v₁]; omega

-- Across any edge not equal to e₀ / e₀.rev, inC1 is preserved and rVert changes by ±1
private lemma adj_inC1_and_rVert {x y : BTVertex p} (hxy : btAdj p x y) :
    (x = v₀ p ∧ y = v₁ p) ∨ (x = v₁ p ∧ y = v₀ p) ∨
    ((inC1 x ↔ inC1 y) ∧ (rVert y = rVert x + 1 ∨ rVert x = rVert y + 1)) := by
  by_cases hx0 : x = v₀ p
  · subst hx0
    by_cases hy1 : y = v₁ p
    · exact Or.inl ⟨rfl, hy1⟩
    · right; right
      have hy_d0 : btDist0 y = 1 := (btAdj_v₀_iff y).mp hxy
      have hy_d1 : btDist1 y = 2 := by
        rcases btDist0_btDist1_dichotomy 1 y hy_d0 with h | h
        · exact h
        · exfalso; exact hy1 ((btDist1_eq_zero_iff y).mp (by omega))
      have hy_not : ¬ inC1 y := by unfold inC1; omega
      refine ⟨⟨fun h => absurd h not_inC1_v₀, fun h => absurd h hy_not⟩, ?_⟩
      left; rw [(btDist_of_not_inC1 not_inC1_v₀).2, (btDist_of_not_inC1 hy_not).2, btDist0_v₀, hy_d0]
  · by_cases hx1 : x = v₁ p
    · subst hx1
      by_cases hy0 : y = v₀ p
      · exact Or.inr (Or.inl ⟨rfl, hy0⟩)
      · right; right
        have hy_d1 : btDist1 y = 1 := (btAdj_v₁_iff y).mp hxy
        have hy_d0 : btDist0 y = 2 := by
          rcases btDist0_btDist1_dichotomy (btDist0 y) y rfl with h | h
          · exfalso; exact hy0 ((btDist0_eq_zero_iff y).mp (by omega))
          · omega
        have hy_in : inC1 y := by unfold inC1; omega
        refine ⟨⟨fun _ => hy_in, fun _ => inC1_v₁⟩, ?_⟩
        left; rw [(btDist_of_inC1 inC1_v₁).2, (btDist_of_inC1 hy_in).2, btDist1_v₁, hy_d1]
    · right; right
      have hdx0 : 1 ≤ btDist0 x := by
        by_contra h; exact hx0 ((btDist0_eq_zero_iff x).mp (by omega))
      have hdx1 : 1 ≤ btDist1 x := by
        by_contra h; exact hx1 ((btDist1_eq_zero_iff x).mp (by omega))
      have hd0 := (btDist0_neighbors x hdx0).1 y hxy
      have hd1 := (btDist1_neighbors x hdx1).1 y hxy
      have hdy := btDist0_btDist1_dichotomy (btDist0 y) y rfl
      by_cases hcx : inC1 x
      · obtain ⟨hxd, hxr⟩ := btDist_of_inC1 hcx
        obtain ⟨w, ⟨hxw, hdw1⟩, _⟩ := (btDist1_neighbors x hdx1).2
        have hdw0_c := (btDist0_neighbors x hdx0).1 w hxw
        have hdw_dich := btDist0_btDist1_dichotomy (btDist0 w) w rfl
        have hdw0 : btDist0 w = btDist0 x - 1 := by omega
        have hcy : inC1 y := by
          by_cases hyw : y = w
          · subst hyw; unfold inC1; omega
          · have hy0 : btDist0 y = btDist0 x + 1 := by
              rcases hd0 with h | h
              · exfalso
                exact hyw ((btDist0_neighbors x hdx0).2.unique ⟨hxy, h⟩ ⟨hxw, hdw0⟩)
              · exact h
            unfold inC1; omega
        obtain ⟨hyd, hyr⟩ := btDist_of_inC1 hcy
        exact ⟨⟨fun _ => hcy, fun _ => hcx⟩, by omega⟩
      · obtain ⟨hxd, hxr⟩ := btDist_of_not_inC1 hcx
        obtain ⟨w, ⟨hxw, hdw0⟩, _⟩ := (btDist0_neighbors x hdx0).2
        have hdw1_c := (btDist1_neighbors x hdx1).1 w hxw
        have hdw_dich := btDist0_btDist1_dichotomy (btDist0 w) w rfl
        have hdw1 : btDist1 w = btDist1 x - 1 := by omega
        have hcy : ¬ inC1 y := by
          by_cases hyw : y = w
          · subst hyw; unfold inC1; omega
          · have hy1 : btDist1 y = btDist1 x + 1 := by
              rcases hd1 with h | h
              · exfalso
                exact hyw ((btDist1_neighbors x hdx1).2.unique ⟨hxy, h⟩ ⟨hxw, hdw1⟩)
              · exact h
            unfold inC1; omega
        obtain ⟨hyd, hyr⟩ := btDist_of_not_inC1 hcy
        exact ⟨⟨fun h => absurd h hcx, fun h => absurd h hcy⟩, by omega⟩

-- 3.3: Potential function phi and Iwahori-invariant harmonic cochain f₀
private noncomputable def phi (x : BTVertex p) : ℝ :=
  if inC1 x then
    (1 / 2 : ℝ) + ∑ j ∈ Finset.Icc 1 (rVert x), (p : ℝ)⁻¹ ^ j
  else
    -((1 / 2 : ℝ) + ∑ j ∈ Finset.Icc 1 (rVert x), (p : ℝ)⁻¹ ^ j)

private noncomputable def f₀Fun (e : BTOrientedEdge p) : ℂ :=
  ((phi e.1.2 - phi e.1.1 : ℝ) : ℂ)

private lemma phi_v₀ : phi (v₀ p) = -(1 / 2 : ℝ) := by
  have hr : rVert (v₀ p) = 0 := by rw [(btDist_of_not_inC1 not_inC1_v₀).2, btDist0_v₀]
  simp [phi, not_inC1_v₀, hr]

private lemma phi_v₁ : phi (v₁ p) = (1 / 2 : ℝ) := by
  have hr : rVert (v₁ p) = 0 := by rw [(btDist_of_inC1 inC1_v₁).2, btDist1_v₁]
  simp [phi, inC1_v₁, hr]

private lemma f₀Fun_e₀ : f₀Fun (e₀ p) = 1 := by
  simp only [f₀Fun, e₀, phi_v₁, phi_v₀]
  norm_num

private lemma f₀Fun_alt (e : BTOrientedEdge p) :
    f₀Fun (BTOrientedEdge.rev p e) = -f₀Fun e := by
  simp only [f₀Fun, BTOrientedEdge.rev]
  push_cast
  ring

private lemma f₀Fun_edge_val (e : BTOrientedEdge p) :
    (e = e₀ p → f₀Fun e = 1) ∧
    (e = BTOrientedEdge.rev p (e₀ p) → f₀Fun e = -1) ∧
    (inC1 e.1.1 → inC1 e.1.2 → rVert e.1.2 = rVert e.1.1 + 1 →
      f₀Fun e = (((p : ℝ)⁻¹ ^ (rVert e.1.2) : ℝ) : ℂ)) ∧
    (inC1 e.1.1 → inC1 e.1.2 → rVert e.1.1 = rVert e.1.2 + 1 →
      f₀Fun e = -(((p : ℝ)⁻¹ ^ (rVert e.1.1) : ℝ) : ℂ)) ∧
    (¬ inC1 e.1.1 → ¬ inC1 e.1.2 → rVert e.1.2 = rVert e.1.1 + 1 →
      f₀Fun e = -(((p : ℝ)⁻¹ ^ (rVert e.1.2) : ℝ) : ℂ)) ∧
    (¬ inC1 e.1.1 → ¬ inC1 e.1.2 → rVert e.1.1 = rVert e.1.2 + 1 →
      f₀Fun e = (((p : ℝ)⁻¹ ^ (rVert e.1.1) : ℝ) : ℂ)) := by
  have hsum_step : ∀ k : ℕ,
      (∑ j ∈ Finset.Icc 1 (k + 1), (p : ℝ)⁻¹ ^ j) - (∑ j ∈ Finset.Icc 1 k, (p : ℝ)⁻¹ ^ j) =
        (p : ℝ)⁻¹ ^ (k + 1) := by
    intro k
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact f₀Fun_e₀
  · rintro rfl; rw [f₀Fun_alt, f₀Fun_e₀]
  · intro h1 h2 hr
    simp only [f₀Fun, phi, h1, h2, ↓reduceIte, hr]
    congr 1; linarith [hsum_step (rVert e.1.1)]
  · intro h1 h2 hr
    simp only [f₀Fun, phi, h1, h2, ↓reduceIte, hr]
    rw [← Complex.ofReal_neg]; congr 1; linarith [hsum_step (rVert e.1.2)]
  · intro h1 h2 hr
    simp only [f₀Fun, phi, h1, h2, ↓reduceIte, hr]
    rw [← Complex.ofReal_neg]; congr 1; linarith [hsum_step (rVert e.1.1)]
  · intro h1 h2 hr
    simp only [f₀Fun, phi, h1, h2, ↓reduceIte, hr]
    congr 1; linarith [hsum_step (rVert e.1.2)]

-- Every vertex x has a unique parent-edge (for rVert >= 1, or the edge to v₀/v₁ for rVert = 0)
-- and p child-edges; hence f₀Fun is harmonic at every vertex!
private lemma f₀Fun_harm (v : BTVertex p) :
    HasSum (fun w : { w : BTVertex p // btAdj p v w } => f₀Fun ⟨(v, w.1), w.2⟩) 0 := by
  have hfin : Finite { w : BTVertex p // btAdj p v w } := finite_neighbors v
  let : Fintype { w : BTVertex p // btAdj p v w } := Fintype.ofFinite _
  have hcard : Fintype.card { w : BTVertex p // btAdj p v w } = p + 1 := by
    rw [← Nat.card_eq_fintype_card]; exact card_neighbors v
  suffices hsum : (∑ w : { w : BTVertex p // btAdj p v w }, f₀Fun ⟨(v, w.1), w.2⟩) = 0 by
    exact hsum ▸ hasSum_fintype _
  by_cases hv0 : v = v₀ p
  · subst hv0
    let w₁ : { w : BTVertex p // btAdj p (v₀ p) w } := ⟨v₁ p, btAdj_v₀_v₁⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₁)]
    have hw1_val : f₀Fun ⟨(v₀ p, w₁.1), w₁.2⟩ = 1 := f₀Fun_e₀
    have hother : ∀ w ∈ Finset.univ.erase w₁,
        f₀Fun ⟨(v₀ p, w.1), w.2⟩ = -(((p : ℝ)⁻¹ : ℝ) : ℂ) := by
      intro w hw
      have hne : w.1 ≠ v₁ p := fun heq => (Finset.mem_erase.mp hw).1 (Subtype.ext heq)
      rcases adj_inC1_and_rVert w.2 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨hc, hr⟩
      · exact absurd h hne
      · exact absurd h (by intro heq; have := btDist0_v₀ (p := p); rw [heq, btDist0_v₁] at this; omega)
      · have hnot : ¬ inC1 w.1 := fun h => not_inC1_v₀ (hc.mpr h)
        have hr0 : rVert (v₀ p) = 0 := by rw [(btDist_of_not_inC1 not_inC1_v₀).2, btDist0_v₀]
        have hr1 : rVert w.1 = 1 := by omega
        have hv := (f₀Fun_edge_val ⟨(v₀ p, w.1), w.2⟩).2.2.2.2.1 not_inC1_v₀ hnot
          (by dsimp only; omega)
        simpa [hr1] using hv
    rw [hw1_val, Finset.sum_congr rfl hother, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ w₁), Finset.card_univ, hcard, Nat.add_sub_cancel]
    simp only [nsmul_eq_mul, mul_neg]
    have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    push_cast
    rw [mul_inv_cancel₀ hp, add_neg_cancel]
  · by_cases hv1 : v = v₁ p
    · subst hv1
      let w₀ : { w : BTVertex p // btAdj p (v₁ p) w } := ⟨v₀ p, btAdj_symm btAdj_v₀_v₁⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₀)]
      have hw0_val : f₀Fun ⟨(v₁ p, w₀.1), w₀.2⟩ = -1 := by
        exact (f₀Fun_edge_val ⟨(v₁ p, v₀ p), btAdj_symm btAdj_v₀_v₁⟩).2.1 rfl
      have hother : ∀ w ∈ Finset.univ.erase w₀,
          f₀Fun ⟨(v₁ p, w.1), w.2⟩ = (((p : ℝ)⁻¹ : ℝ) : ℂ) := by
        intro w hw
        have hne : w.1 ≠ v₀ p := fun heq => (Finset.mem_erase.mp hw).1 (Subtype.ext heq)
        rcases adj_inC1_and_rVert w.2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨hc, hr⟩
        · exact absurd h (by intro heq; have := btDist0_v₁ (p := p); rw [heq, btDist0_v₀] at this; omega)
        · exact absurd h hne
        · have hin : inC1 w.1 := hc.mp inC1_v₁
          have hr0 : rVert (v₁ p) = 0 := by rw [(btDist_of_inC1 inC1_v₁).2, btDist1_v₁]
          have hr1 : rVert w.1 = 1 := by omega
          have hv := (f₀Fun_edge_val ⟨(v₁ p, w.1), w.2⟩).2.2.1 inC1_v₁ hin
            (by dsimp only; omega)
          simpa [hr1] using hv
      rw [hw0_val, Finset.sum_congr rfl hother, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ, hcard, Nat.add_sub_cancel]
      simp only [nsmul_eq_mul]
      have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      push_cast
      rw [mul_inv_cancel₀ hp, neg_add_cancel]
    · -- General vertex with rVert v >= 1
      have hrv_pos : 1 ≤ rVert v := by
        by_contra h0
        rcases (rVert_eq_zero_iff v).mp (by omega) with h | h
        · exact hv0 h
        · exact hv1 h
      by_cases hcv : inC1 v
      · obtain ⟨hdv, hrv⟩ := btDist_of_inC1 hcv
        obtain ⟨par, ⟨hpar_adj, hpar_d1⟩, hpar_uniq⟩ := (btDist1_neighbors v (by omega)).2
        let wpar : { w : BTVertex p // btAdj p v w } := ⟨par, hpar_adj⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ wpar)]
        have hpar_inC1 : inC1 par := by
          rcases adj_inC1_and_rVert hpar_adj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hc, _⟩
          · exact absurd h hv0
          · exact absurd h hv1
          · exact hc.mp hcv
        have hpar_r : rVert par = rVert v - 1 := by
          rw [(btDist_of_inC1 hpar_inC1).2, hpar_d1, hrv]
        have hpar_val : f₀Fun ⟨(v, wpar.1), wpar.2⟩ = -(((p : ℝ)⁻¹ ^ (rVert v) : ℝ) : ℂ) :=
          (f₀Fun_edge_val ⟨(v, par), hpar_adj⟩).2.2.2.1 hcv hpar_inC1 (by dsimp only; omega)
        have hother : ∀ w ∈ Finset.univ.erase wpar,
            f₀Fun ⟨(v, w.1), w.2⟩ = (((p : ℝ)⁻¹ ^ (rVert v + 1) : ℝ) : ℂ) := by
          intro w hw
          have hne : w.1 ≠ par := fun heq => (Finset.mem_erase.mp hw).1 (Subtype.ext heq)
          rcases adj_inC1_and_rVert w.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hc, hr⟩
          · exact absurd h hv0
          · exact absurd h hv1
          · have hwin : inC1 w.1 := hc.mp hcv
            have hrw : rVert w.1 = rVert v + 1 := by
              rcases hr with h | h
              · exact h
              · exfalso
                have hd1w : btDist1 w.1 = btDist1 v - 1 := by
                  rw [← (btDist_of_inC1 hwin).2, ← hrv]; omega
                exact hne (hpar_uniq w.1 ⟨w.2, hd1w⟩)
            simpa [hrw] using (f₀Fun_edge_val ⟨(v, w.1), w.2⟩).2.2.1 hcv hwin hrw
        rw [hpar_val, Finset.sum_congr rfl hother, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ wpar), Finset.card_univ, hcard, Nat.add_sub_cancel]
        simp only [nsmul_eq_mul]
        have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
        push_cast
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hp, one_mul, neg_add_cancel]
      · obtain ⟨hdv, hrv⟩ := btDist_of_not_inC1 hcv
        obtain ⟨par, ⟨hpar_adj, hpar_d0⟩, hpar_uniq⟩ := (btDist0_neighbors v (by omega)).2
        let wpar : { w : BTVertex p // btAdj p v w } := ⟨par, hpar_adj⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ wpar)]
        have hpar_notC1 : ¬ inC1 par := by
          rcases adj_inC1_and_rVert hpar_adj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hc, _⟩
          · exact absurd h hv0
          · exact absurd h hv1
          · exact fun h => hcv (hc.mpr h)
        have hpar_r : rVert par = rVert v - 1 := by
          rw [(btDist_of_not_inC1 hpar_notC1).2, hpar_d0, hrv]
        have hpar_val : f₀Fun ⟨(v, wpar.1), wpar.2⟩ = (((p : ℝ)⁻¹ ^ (rVert v) : ℝ) : ℂ) :=
          (f₀Fun_edge_val ⟨(v, par), hpar_adj⟩).2.2.2.2.2 hcv hpar_notC1 (by dsimp only; omega)
        have hother : ∀ w ∈ Finset.univ.erase wpar,
            f₀Fun ⟨(v, w.1), w.2⟩ = -(((p : ℝ)⁻¹ ^ (rVert v + 1) : ℝ) : ℂ) := by
          intro w hw
          have hne : w.1 ≠ par := fun heq => (Finset.mem_erase.mp hw).1 (Subtype.ext heq)
          rcases adj_inC1_and_rVert w.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hc, hr⟩
          · exact absurd h hv0
          · exact absurd h hv1
          · have hwnot : ¬ inC1 w.1 := fun h => hcv (hc.mpr h)
            have hrw : rVert w.1 = rVert v + 1 := by
              rcases hr with h | h
              · exact h
              · exfalso
                have hd0w : btDist0 w.1 = btDist0 v - 1 := by
                  rw [← (btDist_of_not_inC1 hwnot).2, ← hrv]; omega
                exact hne (hpar_uniq w.1 ⟨w.2, hd0w⟩)
            simpa [hrw] using (f₀Fun_edge_val ⟨(v, w.1), w.2⟩).2.2.2.2.1 hcv hwnot hrw
        rw [hpar_val, Finset.sum_congr rfl hother, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ wpar), Finset.card_univ, hcard, Nat.add_sub_cancel]
        simp only [nsmul_eq_mul, mul_neg]
        have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
        push_cast
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hp, one_mul, add_neg_cancel]

-- Finite vertex shells V_C1 k and V_C0 k of exact cardinality p ^ k
private noncomputable def shellC1 (p : ℕ) [Fact p.Prime] (k : ℕ) : Finset (BTVertex p) :=
  have hfin : Finite { x : BTVertex p // inC1 x ∧ rVert x = k } := by
    have hsub : ∀ n : ℕ, Finite { x : BTVertex p // btDist0 x = n } := by
      intro n
      induction n with
      | zero =>
        exact Finite.of_injective (fun _ : { x : BTVertex p // btDist0 x = 0 } => ()) (fun a b _ =>
          Subtype.ext ((btDist0_eq_zero_iff a.1).mp a.2 |>.trans ((btDist0_eq_zero_iff b.1).mp b.2).symm))
      | succ m ih =>
        have : Finite { x : BTVertex p // btDist0 x = m } := ih
        have : ∀ x : { x : BTVertex p // btDist0 x = m },
            Finite { w : BTVertex p // btAdj p x.1 w } := fun x => finite_neighbors x.1
        let f : { x : BTVertex p // btDist0 x = m + 1 } →
            Σ x : { x : BTVertex p // btDist0 x = m }, { w : BTVertex p // btAdj p x.1 w } :=
          fun y =>
            let hpar := (btDist0_neighbors y.1 (by omega)).2
            ⟨⟨hpar.choose, hpar.choose_spec.1.2.trans (by rw [y.2]; simp)⟩,
              ⟨y.1, btAdj_symm hpar.choose_spec.1.1⟩⟩
        exact Finite.of_injective f (fun a b hab => Subtype.ext (congrArg (fun s => s.2.1) hab))
    have : Finite { x : BTVertex p // btDist0 x = k + 1 } := hsub (k + 1)
    exact Finite.of_injective
      (fun x : { x : BTVertex p // inC1 x ∧ rVert x = k } =>
        (⟨x.1, by have := btDist_of_inC1 x.2.1; omega⟩ : { x : BTVertex p // btDist0 x = k + 1 }))
      (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
  Set.Finite.toFinset (Set.finite_coe_iff.mp hfin)

private lemma mem_shellC1 {k : ℕ} {x : BTVertex p} :
    x ∈ shellC1 p k ↔ inC1 x ∧ rVert x = k := by
  unfold shellC1
  exact Set.Finite.mem_toFinset _

private noncomputable def shellC0 (p : ℕ) [Fact p.Prime] (k : ℕ) : Finset (BTVertex p) :=
  (shellC1 p k).image (omegaPGL p • ·)

private lemma mem_shellC0 {k : ℕ} {x : BTVertex p} :
    x ∈ shellC0 p k ↔ ¬ inC1 x ∧ rVert x = k := by
  simp only [shellC0, Finset.mem_image, mem_shellC1]
  constructor
  · rintro ⟨y, ⟨hy1, hyr⟩, rfl⟩
    exact ⟨(inC1_omega_iff y).mp.mt (not_not.mpr hy1) |> fun _ => by
      intro h; exact absurd ((inC1_omega_iff y).mp h) (not_not.mpr hy1), by rwa [rVert_omega]⟩
  · rintro ⟨hx0, hxr⟩
    refine ⟨omegaPGL p • x, ⟨(inC1_omega_iff x).mpr hx0, by rwa [rVert_omega]⟩, ?_⟩
    rw [smul_smul, omegaPGL_mul_self, one_smul]

private lemma shellC1_zero : shellC1 p 0 = {v₁ p} := by
  ext x
  rw [mem_shellC1, Finset.mem_singleton]
  constructor
  · rintro ⟨hc, hr⟩
    rcases (rVert_eq_zero_iff x).mp hr with rfl | rfl
    · exact absurd hc not_inC1_v₀
    · rfl
  · rintro rfl
    exact ⟨inC1_v₁, by rw [(btDist_of_inC1 inC1_v₁).2, btDist1_v₁]⟩

private lemma shellC0_zero : shellC0 p 0 = {v₀ p} := by
  ext x
  rw [mem_shellC0, Finset.mem_singleton]
  constructor
  · rintro ⟨hc, hr⟩
    rcases (rVert_eq_zero_iff x).mp hr with rfl | rfl
    · rfl
    · exact absurd inC1_v₁ hc
  · rintro rfl
    exact ⟨not_inC1_v₀, by rw [(btDist_of_not_inC1 not_inC1_v₀).2, btDist0_v₀]⟩

-- Unique parent of any vertex x in shellC1 p (k + 1) lies in shellC1 p k
private noncomputable def parentC1 {k : ℕ} (x : BTVertex p) (hx : x ∈ shellC1 p (k + 1)) :
    BTVertex p :=
  have h1 : 1 ≤ btDist1 x := by
    have := btDist_of_inC1 (mem_shellC1.mp hx).1
    have := (mem_shellC1.mp hx).2
    omega
  (btDist1_neighbors x h1).2.choose

private lemma parentC1_spec {k : ℕ} {x : BTVertex p} (hx : x ∈ shellC1 p (k + 1)) :
    btAdj p (parentC1 x hx) x ∧ parentC1 x hx ∈ shellC1 p k := by
  have hmem := mem_shellC1.mp hx
  have hd := btDist_of_inC1 hmem.1
  have h1 : 1 ≤ btDist1 x := by omega
  have hspec := (btDist1_neighbors x h1).2.choose_spec.1
  have hadj : btAdj p x (parentC1 x hx) := hspec.1
  have hd1 : btDist1 (parentC1 x hx) = btDist1 x - 1 := hspec.2
  have hxne0 : x ≠ v₀ p := fun h => not_inC1_v₀ (h ▸ hmem.1)
  have hxne1 : x ≠ v₁ p := fun h => by
    have := hmem.2; rw [h, (btDist_of_inC1 inC1_v₁).2, btDist1_v₁] at this; omega
  have hparC1 : inC1 (parentC1 x hx) := by
    rcases adj_inC1_and_rVert hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hc, _⟩
    · exact absurd h hxne0
    · exact absurd h hxne1
    · exact hc.mp hmem.1
  refine ⟨btAdj_symm hadj, mem_shellC1.mpr ⟨hparC1, ?_⟩⟩
  rw [(btDist_of_inC1 hparC1).2, hd1]; omega

private lemma parentC1_unique {k : ℕ} {x w : BTVertex p} (hx : x ∈ shellC1 p (k + 1))
    (hw : w ∈ shellC1 p k) (hadj : btAdj p w x) : w = parentC1 x hx := by
  have hmem := mem_shellC1.mp hx
  have hmemw := mem_shellC1.mp hw
  have hd := btDist_of_inC1 hmem.1
  have hdw := btDist_of_inC1 hmemw.1
  have h1 : 1 ≤ btDist1 x := by omega
  exact (btDist1_neighbors x h1).2.choose_spec.2 w ⟨btAdj_symm hadj, by omega⟩

private lemma card_children_C1 (k : ℕ) (w : BTVertex p) (hw : w ∈ shellC1 p k) :
    ((shellC1 p (k + 1)).filter (fun x => btAdj p w x)).card = p := by
  have hfin : Finite { y : BTVertex p // btAdj p w y } := finite_neighbors w
  let : Fintype { y : BTVertex p // btAdj p w y } := Fintype.ofFinite _
  have hcard : Fintype.card { y : BTVertex p // btAdj p w y } = p + 1 := by
    rw [← Nat.card_eq_fintype_card]; exact card_neighbors w
  have hmemw := mem_shellC1.mp hw
  have hdw := btDist_of_inC1 hmemw.1
  -- Exactly 1 neighbor of w is NOT in shellC1 p (k + 1) (either v₀ if k = 0, or parentC1 if k >= 1)
  have hex_uniq : ∃! y : { y : BTVertex p // btAdj p w y }, y.1 ∉ shellC1 p (k + 1) := by
    rcases k with _ | k'
    · have hw1 : w = v₁ p := Finset.mem_singleton.mp (shellC1_zero (p := p) ▸ hw)
      subst hw1
      refine ⟨⟨v₀ p, btAdj_symm btAdj_v₀_v₁⟩, fun h => not_inC1_v₀ (mem_shellC1.mp h).1, ?_⟩
      rintro ⟨y, hy⟩ hnot
      apply Subtype.ext
      by_contra hne
      apply hnot
      rcases adj_inC1_and_rVert hy with ⟨h, _⟩ | ⟨_, h⟩ | ⟨hc, hr⟩
      · exfalso; have := btDist0_v₁ (p := p); rw [h, btDist0_v₀] at this; omega
      · exact absurd h hne
      · have hr0 : rVert (v₁ p) = 0 := by rw [(btDist_of_inC1 inC1_v₁).2, btDist1_v₁]
        rw [hr0] at hr
        exact mem_shellC1.mpr ⟨hc.mp inC1_v₁, by dsimp only; omega⟩
    · let par := parentC1 w hw
      have hps := parentC1_spec hw
      refine ⟨⟨par, btAdj_symm hps.1⟩, fun h => by
        have h1 : rVert par = k' := (mem_shellC1.mp hps.2).2
        have h2 : rVert par = k' + 2 := (mem_shellC1.mp h).2
        omega, ?_⟩
      rintro ⟨y, hy⟩ hnot
      apply Subtype.ext
      by_contra hne
      apply hnot
      have hwne0 : w ≠ v₀ p := fun h => not_inC1_v₀ (h ▸ hmemw.1)
      have hwne1 : w ≠ v₁ p := fun h => by
        have := hmemw.2; rw [h, (btDist_of_inC1 inC1_v₁).2, btDist1_v₁] at this; omega
      rcases adj_inC1_and_rVert hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hc, hr⟩
      · exact absurd h hwne0
      · exact absurd h hwne1
      · have hyC1 : inC1 y := hc.mp hmemw.1
        rcases hr with hr' | hr'
        · exact mem_shellC1.mpr ⟨hyC1, by dsimp only; omega⟩
        · exfalso
          have hyk' : y ∈ shellC1 p k' := mem_shellC1.mpr ⟨hyC1, by omega⟩
          exact hne (parentC1_unique hw hyk' (btAdj_symm hy))
  obtain ⟨y₀, hy₀_not, hy₀_uniq⟩ := hex_uniq
  let S_nb : Finset { y : BTVertex p // btAdj p w y } := Finset.univ.erase y₀
  have hbij : (shellC1 p (k + 1)).filter (fun x => btAdj p w x) = S_nb.image Subtype.val := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, S_nb, Finset.mem_erase, Finset.mem_univ,
      and_true, Subtype.exists]
    constructor
    · rintro ⟨hx1, hxadj⟩
      refine ⟨x, hxadj, ?_, rfl⟩
      intro heq
      have : x = y₀.1 := congrArg Subtype.val heq
      exact hy₀_not (this ▸ hx1)
    · rintro ⟨y, hyadj, hyne, rfl⟩
      refine ⟨?_, hyadj⟩
      by_contra hnot
      exact hyne (hy₀_uniq ⟨y, hyadj⟩ hnot)
  rw [hbij, Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_erase_of_mem (Finset.mem_univ y₀), Finset.card_univ, hcard, Nat.add_sub_cancel]

private lemma card_shellC1 (k : ℕ) : (shellC1 p k).card = p ^ k := by
  induction k with
  | zero => rw [shellC1_zero, Finset.card_singleton, pow_zero]
  | succ k ih =>
    have hbi : (shellC1 p (k + 1)).card =
        ∑ w ∈ shellC1 p k, ((shellC1 p (k + 1)).filter (fun x => btAdj p w x)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hx
          exact ⟨parentC1 x hx, (parentC1_spec hx).2, hx, (parentC1_spec hx).1⟩
        · rintro ⟨_, _, hx, _⟩; exact hx
      · intro w₁ hw₁ w₂ hw₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter] at hx1 hx2
        have h1 := parentC1_unique hx1.1 hw₁ hx1.2
        have h2 := parentC1_unique hx2.1 hw₂ hx2.2
        exact hne (h1.trans h2.symm)
    rw [hbi]
    have hconst : ∀ w ∈ shellC1 p k, ((shellC1 p (k + 1)).filter (fun x => btAdj p w x)).card = p :=
      fun w hw => card_children_C1 k w hw
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, ih, pow_succ]

private lemma card_shellC0 (k : ℕ) : (shellC0 p k).card = p ^ k := by
  unfold shellC0
  rw [Finset.card_image_of_injective _ (MulAction.injective (omegaPGL p)), card_shellC1]

-- Edge shell partition: every oriented edge e has a unique level rEdge e := max (rVert e.1.1) (rVert e.1.2)
private noncomputable def rEdge (e : BTOrientedEdge p) : ℕ :=
  max (rVert e.1.1) (rVert e.1.2)

private lemma rEdge_rev (e : BTOrientedEdge p) :
    rEdge (BTOrientedEdge.rev p e) = rEdge e := by
  simp [rEdge, BTOrientedEdge.rev, max_comm]

-- For k >= 1, edges at level k split cleanly into 4 disjoint families each indexed by shellC1 p k or shellC0 p k!
private noncomputable def outEdgeC1 {k : ℕ} (x : BTVertex p) (hx : x ∈ shellC1 p (k + 1)) :
    BTOrientedEdge p :=
  ⟨(parentC1 x hx, x), (parentC1_spec hx).1⟩

private noncomputable def outEdgeC0 {k : ℕ} (x : BTVertex p) (hx : x ∈ shellC0 p (k + 1)) :
    BTOrientedEdge p :=
  BTOrientedEdge.actEquiv p (omegaPGL p)
    (outEdgeC1 (omegaPGL p • x) (by
      rw [mem_shellC1]
      have hm := mem_shellC0.mp hx
      exact ⟨(inC1_omega_iff x).mpr hm.1, by rw [rVert_omega]; exact hm.2⟩))

private lemma outEdgeC0_target {k : ℕ} {x : BTVertex p} (hx : x ∈ shellC0 p (k + 1)) :
    (outEdgeC0 x hx).1.2 = x := by
  simp [outEdgeC0, outEdgeC1, BTOrientedEdge.actEquiv, smul_smul, omegaPGL_mul_self]

private lemma f₀Fun_outEdgeC1 {k : ℕ} {x : BTVertex p} (hx : x ∈ shellC1 p (k + 1)) :
    f₀Fun (outEdgeC1 x hx) = (((p : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) := by
  have h1 := mem_shellC1.mp (parentC1_spec hx).2
  have h2 := mem_shellC1.mp hx
  have hv := (f₀Fun_edge_val (outEdgeC1 x hx)).2.2.1 h1.1 h2.1 (by dsimp [outEdgeC1]; omega)
  simpa [outEdgeC1, h2.2] using hv

private lemma f₀Fun_outEdgeC0 {k : ℕ} {x : BTVertex p} (hx : x ∈ shellC0 p (k + 1)) :
    f₀Fun (outEdgeC0 x hx) = -(((p : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) := by
  have hx' : omegaPGL p • x ∈ shellC1 p (k + 1) := by
    rw [mem_shellC1]
    have hm := mem_shellC0.mp hx
    exact ⟨(inC1_omega_iff x).mpr hm.1, by rw [rVert_omega]; exact hm.2⟩
  have hpar' := mem_shellC1.mp (parentC1_spec hx').2
  have h1 : ¬ inC1 (outEdgeC0 x hx).1.1 := by
    change ¬ inC1 (omegaPGL p • parentC1 (omegaPGL p • x) hx')
    rw [inC1_omega_iff]; exact not_not.mpr hpar'.1
  have h2 : ¬ inC1 (outEdgeC0 x hx).1.2 := by
    rw [outEdgeC0_target]; exact (mem_shellC0.mp hx).1
  have hr1 : rVert (outEdgeC0 x hx).1.1 = k := by
    change rVert (omegaPGL p • parentC1 (omegaPGL p • x) hx') = k
    rw [rVert_omega]; exact hpar'.2
  have hr2 : rVert (outEdgeC0 x hx).1.2 = k + 1 := by
    rw [outEdgeC0_target]; exact (mem_shellC0.mp hx).2
  have hv := (f₀Fun_edge_val (outEdgeC0 x hx)).2.2.2.2.1 h1 h2 (by omega)
  simpa [hr2] using hv

-- Exact harmonic flux identity: for every f in SteinbergSpace p and every k >= 1:
-- ∑ x ∈ shellC1 p k, f (outEdgeC1 x) = f e₀  and  ∑ x ∈ shellC0 p k, f (outEdgeC0 x) = -f e₀
private lemma steinberg_flux_C1 (f : SteinbergSpace p) :
    ∀ k : ℕ, (∑ x : { x : BTVertex p // x ∈ shellC1 p (k + 1) },
      (f.1 : BTOrientedEdge p → ℂ) (outEdgeC1 x.1 x.2)) = (f.1 : BTOrientedEdge p → ℂ) (e₀ p) := by
  intro k
  induction k with
  | zero =>
    have hfin : Finite { y : BTVertex p // btAdj p (v₁ p) y } := finite_neighbors (v₁ p)
    let : Fintype { y : BTVertex p // btAdj p (v₁ p) y } := Fintype.ofFinite _
    have hharm := steinberg_harm_finset f (v₁ p)
    let w₀ : { y : BTVertex p // btAdj p (v₁ p) y } := ⟨v₀ p, btAdj_symm btAdj_v₀_v₁⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₀)] at hharm
    have hw0 : (f.1 : BTOrientedEdge p → ℂ) ⟨(v₁ p, w₀.1), w₀.2⟩ =
        -(f.1 : BTOrientedEdge p → ℂ) (e₀ p) := steinberg_alt f (e₀ p)
    have hsum_eq : (∑ w ∈ Finset.univ.erase w₀, (f.1 : BTOrientedEdge p → ℂ) ⟨(v₁ p, w.1), w.2⟩) =
        ∑ x : { x : BTVertex p // x ∈ shellC1 p 1 }, (f.1 : BTOrientedEdge p → ℂ) (outEdgeC1 x.1 x.2) := by
      refine Finset.sum_bij
        (fun w hw => ⟨w.1, by
          have hne : w.1 ≠ v₀ p := fun heq => (Finset.mem_erase.mp hw).1 (Subtype.ext heq)
          rcases adj_inC1_and_rVert w.2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨hc, hr⟩
          · exfalso; have := btDist0_v₁ (p := p); rw [h, btDist0_v₀] at this; omega
          · exact absurd h hne
          · have hr0 : rVert (v₁ p) = 0 := by rw [(btDist_of_inC1 inC1_v₁).2, btDist1_v₁]
            exact mem_shellC1.mpr ⟨hc.mp inC1_v₁, by omega⟩⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun w₁ _ w₂ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
        (fun x _ => by
          have hpar1 : parentC1 x.1 x.2 = v₁ p :=
            Finset.mem_singleton.mp (shellC1_zero (p := p) ▸ (parentC1_spec x.2).2)
          have hadj : btAdj p (v₁ p) x.1 := hpar1 ▸ (parentC1_spec x.2).1
          refine ⟨⟨x.1, hadj⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, Subtype.ext rfl⟩
          intro heq
          have hx0 : x.1 = v₀ p := congrArg Subtype.val heq
          exact not_inC1_v₀ (hx0 ▸ (mem_shellC1.mp x.2).1))
        (fun w hw => by
          refine congrArg (f.1 : BTOrientedEdge p → ℂ) (Subtype.ext (Prod.ext ?_ rfl))
          dsimp only [outEdgeC1]
          exact (Finset.mem_singleton.mp (shellC1_zero (p := p) ▸ (parentC1_spec _).2)).symm)
    rw [hw0, hsum_eq] at hharm
    linear_combination hharm
  | succ k ih =>
    -- Group children x ∈ shellC1 p (k + 2) by their unique parent w ∈ shellC1 p (k + 1)
    have hsplit : (∑ x : { x : BTVertex p // x ∈ shellC1 p (k + 2) },
        (f.1 : BTOrientedEdge p → ℂ) (outEdgeC1 x.1 x.2)) =
        ∑ w : { w : BTVertex p // w ∈ shellC1 p (k + 1) },
          (f.1 : BTOrientedEdge p → ℂ) (outEdgeC1 w.1 w.2) := by
      -- For each w ∈ shellC1 p (k + 1), harmonicity at w says sum of outgoing child edges = f (outEdgeC1 w)
      have hloc : ∀ w : { w : BTVertex p // w ∈ shellC1 p (k + 1) },
          (∑ x ∈ Finset.univ.filter (fun x : { x : BTVertex p // x ∈ shellC1 p (k + 2) } =>
            parentC1 x.1 x.2 = w.1), (f.1 : BTOrientedEdge p → ℂ) (outEdgeC1 x.1 x.2)) =
            (f.1 : BTOrientedEdge p → ℂ) (outEdgeC1 w.1 w.2) := by
        intro w
        have hfin : Finite { y : BTVertex p // btAdj p w.1 y } := finite_neighbors w.1
        let : Fintype { y : BTVertex p // btAdj p w.1 y } := Fintype.ofFinite _
        have hharm := steinberg_harm_finset f w.1
        let wpar : { y : BTVertex p // btAdj p w.1 y } :=
          ⟨parentC1 w.1 w.2, btAdj_symm (parentC1_spec w.2).1⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ wpar)] at hharm
        have hpar_val : (f.1 : BTOrientedEdge p → ℂ) ⟨(w.1, wpar.1), wpar.2⟩ =
            -(f.1 : BTOrientedEdge p → ℂ) (outEdgeC1 w.1 w.2) :=
          steinberg_alt f (outEdgeC1 w.1 w.2)
        have hch : (∑ y ∈ Finset.univ.erase wpar, (f.1 : BTOrientedEdge p → ℂ) ⟨(w.1, y.1), y.2⟩) =
            ∑ x ∈ Finset.univ.filter (fun x : { x : BTVertex p // x ∈ shellC1 p (k + 2) } =>
              parentC1 x.1 x.2 = w.1), (f.1 : BTOrientedEdge p → ℂ) (outEdgeC1 x.1 x.2) := by
          have hmw := mem_shellC1.mp w.2
          have hwne0 : w.1 ≠ v₀ p := fun h => not_inC1_v₀ (h ▸ hmw.1)
          have hwne1 : w.1 ≠ v₁ p := fun h => by
            have := hmw.2; rw [h, (btDist_of_inC1 inC1_v₁).2, btDist1_v₁] at this; omega
          refine Finset.sum_bij
            (fun y hy => ⟨y.1, by
              have hne : y.1 ≠ parentC1 w.1 w.2 := fun heq => (Finset.mem_erase.mp hy).1 (Subtype.ext heq)
              rcases adj_inC1_and_rVert y.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hc, hr⟩
              · exact absurd h hwne0
              · exact absurd h hwne1
              · have hyC1 : inC1 y.1 := hc.mp hmw.1
                rcases hr with hr' | hr'
                · exact mem_shellC1.mpr ⟨hyC1, by omega⟩
                · exfalso
                  have hyk : y.1 ∈ shellC1 p k := mem_shellC1.mpr ⟨hyC1, by omega⟩
                  exact hne (parentC1_unique w.2 hyk (btAdj_symm y.2))⟩)
            (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (parentC1_unique _ w.2 y.2).symm⟩)
            (fun y₁ _ y₂ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
            (fun x hx => by
              have hpx : parentC1 x.1 x.2 = w.1 := (Finset.mem_filter.mp hx).2
              have hadj : btAdj p w.1 x.1 := hpx ▸ (parentC1_spec x.2).1
              refine ⟨⟨x.1, hadj⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, Subtype.ext rfl⟩
              intro heq
              have hxpar : x.1 = parentC1 w.1 w.2 := congrArg Subtype.val heq
              have h1 := (mem_shellC1.mp x.2).2
              have h2 := (mem_shellC1.mp (parentC1_spec w.2).2).2
              rw [hxpar] at h1; omega)
            (fun y hy => by
              refine congrArg (f.1 : BTOrientedEdge p → ℂ) (Subtype.ext (Prod.ext ?_ rfl))
              dsimp only [outEdgeC1]
              exact parentC1_unique _ w.2 y.2)
        rw [hpar_val, hch] at hharm
        linear_combination hharm
      rw [← Finset.sum_congr rfl (fun w _ => hloc w)]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : { x : BTVertex p // x ∈ shellC1 p (k + 2) } =>
        (⟨parentC1 x.1 x.2, (parentC1_spec x.2).2⟩ : { w : BTVertex p // w ∈ shellC1 p (k + 1) }))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp [Subtype.ext_iff]
    rw [hsplit, ih]

private lemma steinberg_flux_C0 (f : SteinbergSpace p) (k : ℕ) :
    (∑ x : { x : BTVertex p // x ∈ shellC0 p (k + 1) },
      (f.1 : BTOrientedEdge p → ℂ) (outEdgeC0 x.1 x.2)) = -(f.1 : BTOrientedEdge p → ℂ) (e₀ p) := by
  -- Apply steinberg_flux_C1 to SteinbergRep p (omegaPGL p) f!
  let f' : SteinbergSpace p := (SteinbergRep p (omegaPGL p) : SteinbergSpace p →L[ℂ] SteinbergSpace p) f
  have h1 := steinberg_flux_C1 f' k
  have hf'_e0 : (f'.1 : BTOrientedEdge p → ℂ) (e₀ p) = -(f.1 : BTOrientedEdge p → ℂ) (e₀ p) := by
    rw [steinbergRep_apply_edge, omegaPGL_inv]
    have hact : BTOrientedEdge.actEquiv p (omegaPGL p) (e₀ p) = BTOrientedEdge.rev p (e₀ p) := by
      apply Subtype.ext; apply Prod.ext
      · change omegaPGL p • v₀ p = v₁ p
        change ((omegaPGL p * 1 : PGL2 p) : BTVertex p) = v₁ p; simp [v₁]
      · change omegaPGL p • v₁ p = v₀ p
        change ((omegaPGL p * omegaPGL p : PGL2 p) : BTVertex p) = v₀ p
        rw [omegaPGL_mul_self]; rfl
    rw [hact, steinberg_alt]
  rw [hf'_e0] at h1
  rw [← h1]
  refine Finset.sum_bij
    (fun x _ => ⟨omegaPGL p • x.1, by
      rw [mem_shellC1]
      have hm := mem_shellC0.mp x.2
      exact ⟨(inC1_omega_iff x.1).mpr hm.1, by rw [rVert_omega]; exact hm.2⟩⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun x₁ _ x₂ _ h => Subtype.ext (MulAction.injective (omegaPGL p) (congrArg Subtype.val h)))
    (fun y _ => ⟨⟨omegaPGL p • y.1, by
      rw [mem_shellC0]
      have hm := mem_shellC1.mp y.2
      exact ⟨fun h => absurd ((inC1_omega_iff y.1).mp h) (not_not.mpr hm.1), by rw [rVert_omega]; exact hm.2⟩⟩,
      Finset.mem_univ _, Subtype.ext (by simp [smul_smul, omegaPGL_mul_self])⟩)
    (fun x _ => by
      rw [steinbergRep_apply_edge, omegaPGL_inv]
      rfl)

-- Decomposition of ALL oriented edges BTOrientedEdge p by level rEdge e
private noncomputable def edgeShell (p : ℕ) [Fact p.Prime] : ℕ → Finset (BTOrientedEdge p)
  | 0 => {e₀ p, BTOrientedEdge.rev p (e₀ p)}
  | k + 1 =>
      (Finset.univ.image (fun x : { x : BTVertex p // x ∈ shellC1 p (k + 1) } => outEdgeC1 x.1 x.2)) ∪
      (Finset.univ.image (fun x : { x : BTVertex p // x ∈ shellC1 p (k + 1) } =>
        BTOrientedEdge.rev p (outEdgeC1 x.1 x.2))) ∪
      (Finset.univ.image (fun x : { x : BTVertex p // x ∈ shellC0 p (k + 1) } => outEdgeC0 x.1 x.2)) ∪
      (Finset.univ.image (fun x : { x : BTVertex p // x ∈ shellC0 p (k + 1) } =>
        BTOrientedEdge.rev p (outEdgeC0 x.1 x.2)))

private lemma mem_edgeShell_iff (k : ℕ) (e : BTOrientedEdge p) :
    e ∈ edgeShell p k ↔ rEdge e = k := by
  cases k with
  | zero =>
    simp only [edgeShell, Finset.mem_insert, Finset.mem_singleton, rEdge]
    constructor
    · rintro (rfl | rfl)
      · simp only [e₀]
        rw [(btDist_of_not_inC1 not_inC1_v₀).2, btDist0_v₀, (btDist_of_inC1 inC1_v₁).2, btDist1_v₁]
        simp
      · simp only [e₀, BTOrientedEdge.rev]
        rw [(btDist_of_inC1 inC1_v₁).2, btDist1_v₁, (btDist_of_not_inC1 not_inC1_v₀).2, btDist0_v₀]
        simp
    · intro hmax
      have h1 : rVert e.1.1 = 0 := by omega
      have h2 : rVert e.1.2 = 0 := by omega
      rcases (rVert_eq_zero_iff e.1.1).mp h1 with hx | hx <;>
      rcases (rVert_eq_zero_iff e.1.2).mp h2 with hy | hy
      · exfalso; have hadj := e.2; rw [hx, hy] at hadj; exact btAdj_irrefl (v₀ p) hadj
      · left; exact Subtype.ext (Prod.ext hx hy)
      · right; exact Subtype.ext (Prod.ext hx hy)
      · exfalso; have hadj := e.2; rw [hx, hy] at hadj; exact btAdj_irrefl (v₁ p) hadj
  | succ k =>
    simp only [edgeShell, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩)
      · have h1 := (mem_shellC1.mp (parentC1_spec x.2).2).2
        have h2 := (mem_shellC1.mp x.2).2
        simp [rEdge, outEdgeC1, h1, h2]
      · rw [rEdge_rev]
        have h1 := (mem_shellC1.mp (parentC1_spec x.2).2).2
        have h2 := (mem_shellC1.mp x.2).2
        simp [rEdge, outEdgeC1, h1, h2]
      · have hx' : omegaPGL p • x.1 ∈ shellC1 p (k + 1) :=
          mem_shellC1.mpr ⟨(inC1_omega_iff x.1).mpr (mem_shellC0.mp x.2).1,
            by rw [rVert_omega]; exact (mem_shellC0.mp x.2).2⟩
        have h1 : rVert (outEdgeC0 x.1 x.2).1.1 = k := by
          change rVert (omegaPGL p • parentC1 (omegaPGL p • x.1) hx') = k
          rw [rVert_omega]; exact (mem_shellC1.mp (parentC1_spec hx').2).2
        have h2 : rVert (outEdgeC0 x.1 x.2).1.2 = k + 1 := by
          rw [outEdgeC0_target]; exact (mem_shellC0.mp x.2).2
        simp [rEdge, h1, h2]
      · rw [rEdge_rev]
        have hx' : omegaPGL p • x.1 ∈ shellC1 p (k + 1) :=
          mem_shellC1.mpr ⟨(inC1_omega_iff x.1).mpr (mem_shellC0.mp x.2).1,
            by rw [rVert_omega]; exact (mem_shellC0.mp x.2).2⟩
        have h1 : rVert (outEdgeC0 x.1 x.2).1.1 = k := by
          change rVert (omegaPGL p • parentC1 (omegaPGL p • x.1) hx') = k
          rw [rVert_omega]; exact (mem_shellC1.mp (parentC1_spec hx').2).2
        have h2 : rVert (outEdgeC0 x.1 x.2).1.2 = k + 1 := by
          rw [outEdgeC0_target]; exact (mem_shellC0.mp x.2).2
        simp [rEdge, h1, h2]
    · intro hre
      rcases adj_inC1_and_rVert e.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hc, hr⟩
      · exfalso
        have : rEdge e = 0 := by
          simp [rEdge, h1, h2, (btDist_of_not_inC1 not_inC1_v₀).2,
            (btDist_of_inC1 inC1_v₁).2, btDist0_v₀, btDist1_v₁]
        omega
      · exfalso
        have : rEdge e = 0 := by
          simp [rEdge, h1, h2, (btDist_of_not_inC1 not_inC1_v₀).2,
            (btDist_of_inC1 inC1_v₁).2, btDist0_v₀, btDist1_v₁]
        omega
      · unfold rEdge at hre
        by_cases h1 : inC1 e.1.1
        · have h2 : inC1 e.1.2 := hc.mp h1
          rcases hr with hr' | hr'
          · left; left; left
            have hx : e.1.2 ∈ shellC1 p (k + 1) := mem_shellC1.mpr ⟨h2, by omega⟩
            have hw : e.1.1 ∈ shellC1 p k := mem_shellC1.mpr ⟨h1, by omega⟩
            refine ⟨⟨e.1.2, hx⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
            exact (parentC1_unique hx hw e.2).symm
          · left; left; right
            have hx : e.1.1 ∈ shellC1 p (k + 1) := mem_shellC1.mpr ⟨h1, by omega⟩
            have hw : e.1.2 ∈ shellC1 p k := mem_shellC1.mpr ⟨h2, by omega⟩
            refine ⟨⟨e.1.1, hx⟩, Subtype.ext (Prod.ext rfl ?_)⟩
            exact (parentC1_unique hx hw (btAdj_symm e.2)).symm
        · have h2 : ¬ inC1 e.1.2 := fun h => h1 (hc.mpr h)
          rcases hr with hr' | hr'
          · left; right
            have hx : e.1.2 ∈ shellC0 p (k + 1) := mem_shellC0.mpr ⟨h2, by omega⟩
            have hx' : omegaPGL p • e.1.2 ∈ shellC1 p (k + 1) :=
              mem_shellC1.mpr ⟨(inC1_omega_iff _).mpr h2, by rw [rVert_omega]; omega⟩
            have hw' : omegaPGL p • e.1.1 ∈ shellC1 p k :=
              mem_shellC1.mpr ⟨(inC1_omega_iff _).mpr h1, by rw [rVert_omega]; omega⟩
            refine ⟨⟨e.1.2, hx⟩, Subtype.ext (Prod.ext ?_ (outEdgeC0_target hx))⟩
            change omegaPGL p • parentC1 (omegaPGL p • e.1.2) hx' = e.1.1
            have hpu := parentC1_unique hx' hw' ((btAdj_smul_iff (omegaPGL p) e.1.1 e.1.2).mpr e.2)
            rw [← hpu, smul_smul, omegaPGL_mul_self, one_smul]
          · right
            have hx : e.1.1 ∈ shellC0 p (k + 1) := mem_shellC0.mpr ⟨h1, by omega⟩
            have hx' : omegaPGL p • e.1.1 ∈ shellC1 p (k + 1) :=
              mem_shellC1.mpr ⟨(inC1_omega_iff _).mpr h1, by rw [rVert_omega]; omega⟩
            have hw' : omegaPGL p • e.1.2 ∈ shellC1 p k :=
              mem_shellC1.mpr ⟨(inC1_omega_iff _).mpr h2, by rw [rVert_omega]; omega⟩
            refine ⟨⟨e.1.1, hx⟩, Subtype.ext (Prod.ext (outEdgeC0_target hx) ?_)⟩
            change omegaPGL p • parentC1 (omegaPGL p • e.1.1) hx' = e.1.2
            have hpu := parentC1_unique hx' hw'
              ((btAdj_smul_iff (omegaPGL p) e.1.2 e.1.1).mpr (btAdj_symm e.2))
            rw [← hpu, smul_smul, omegaPGL_mul_self, one_smul]

-- Helper: sum of a function over edgeShell p (k + 1) splits into 4 disjoint sums
private lemma sum_edgeShell_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (F : BTOrientedEdge p → M) :
    ∑ e ∈ edgeShell p (k + 1), F e =
      (∑ x : { x : BTVertex p // x ∈ shellC1 p (k + 1) }, F (outEdgeC1 x.1 x.2)) +
      (∑ x : { x : BTVertex p // x ∈ shellC1 p (k + 1) }, F (BTOrientedEdge.rev p (outEdgeC1 x.1 x.2))) +
      (∑ x : { x : BTVertex p // x ∈ shellC0 p (k + 1) }, F (outEdgeC0 x.1 x.2)) +
      (∑ x : { x : BTVertex p // x ∈ shellC0 p (k + 1) }, F (BTOrientedEdge.rev p (outEdgeC0 x.1 x.2))) := by
  let S1 := Finset.univ.image (fun x : { x : BTVertex p // x ∈ shellC1 p (k + 1) } => outEdgeC1 x.1 x.2)
  let S2 := Finset.univ.image (fun x : { x : BTVertex p // x ∈ shellC1 p (k + 1) } =>
    BTOrientedEdge.rev p (outEdgeC1 x.1 x.2))
  let S3 := Finset.univ.image (fun x : { x : BTVertex p // x ∈ shellC0 p (k + 1) } => outEdgeC0 x.1 x.2)
  let S4 := Finset.univ.image (fun x : { x : BTVertex p // x ∈ shellC0 p (k + 1) } =>
    BTOrientedEdge.rev p (outEdgeC0 x.1 x.2))
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    rintro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨y, _, heq⟩
    have h1r : rVert (outEdgeC1 x.1 x.2).1.2 = k + 1 := (mem_shellC1.mp x.2).2
    have h2r : rVert (BTOrientedEdge.rev p (outEdgeC1 y.1 y.2)).1.2 = k :=
      (mem_shellC1.mp (parentC1_spec y.2).2).2
    rw [← heq] at h1r; omega
  have hd12_3 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]
    rintro e h12 h3
    rcases Finset.mem_image.mp h3 with ⟨y, _, rfl⟩
    have hnot : ¬ inC1 (outEdgeC0 y.1 y.2).1.2 := by
      rw [outEdgeC0_target]; exact (mem_shellC0.mp y.2).1
    rcases Finset.mem_union.mp h12 with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨x, _, heq⟩
      exact hnot (heq ▸ (mem_shellC1.mp x.2).1)
    · rcases Finset.mem_image.mp h2 with ⟨x, _, heq⟩
      exact hnot (heq ▸ (mem_shellC1.mp (parentC1_spec x.2).2).1)
  have hd123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := by
    rw [Finset.disjoint_left]
    rintro e h123 h4
    rcases Finset.mem_image.mp h4 with ⟨y, _, rfl⟩
    have hnot : ¬ inC1 (BTOrientedEdge.rev p (outEdgeC0 y.1 y.2)).1.1 := by
      change ¬ inC1 (outEdgeC0 y.1 y.2).1.2
      rw [outEdgeC0_target]; exact (mem_shellC0.mp y.2).1
    have hr1 : rVert (BTOrientedEdge.rev p (outEdgeC0 y.1 y.2)).1.1 = k + 1 := by
      change rVert (outEdgeC0 y.1 y.2).1.2 = k + 1
      rw [outEdgeC0_target]; exact (mem_shellC0.mp y.2).2
    rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨x, _, heq⟩
        exact hnot (heq ▸ (mem_shellC1.mp (parentC1_spec x.2).2).1)
      · rcases Finset.mem_image.mp h2 with ⟨x, _, heq⟩
        exact hnot (heq ▸ (mem_shellC1.mp x.2).1)
    · rcases Finset.mem_image.mp h3 with ⟨x, _, heq⟩
      have hx' : omegaPGL p • x.1 ∈ shellC1 p (k + 1) :=
        mem_shellC1.mpr ⟨(inC1_omega_iff _).mpr (mem_shellC0.mp x.2).1,
          by rw [rVert_omega]; exact (mem_shellC0.mp x.2).2⟩
      have h3r : rVert (outEdgeC0 x.1 x.2).1.1 = k := by
        change rVert (omegaPGL p • parentC1 (omegaPGL p • x.1) hx') = k
        rw [rVert_omega]; exact (mem_shellC1.mp (parentC1_spec hx').2).2
      rw [heq] at h3r; omega
  change ∑ e ∈ S1 ∪ S2 ∪ S3 ∪ S4, F e = _
  rw [Finset.sum_union hd123_4, Finset.sum_union hd12_3, Finset.sum_union hd12]
  have hinj1 : Function.Injective (fun x : { x : BTVertex p // x ∈ shellC1 p (k + 1) } => outEdgeC1 x.1 x.2) :=
    fun a b h => Subtype.ext (congrArg (fun e : BTOrientedEdge p => e.1.2) h)
  have hinj2 : Function.Injective (fun x : { x : BTVertex p // x ∈ shellC1 p (k + 1) } =>
      BTOrientedEdge.rev p (outEdgeC1 x.1 x.2)) :=
    fun a b h => Subtype.ext (congrArg (fun e : BTOrientedEdge p => e.1.1) h)
  have hinj3 : Function.Injective (fun x : { x : BTVertex p // x ∈ shellC0 p (k + 1) } => outEdgeC0 x.1 x.2) :=
    fun a b h => Subtype.ext (by
      have := congrArg (fun e : BTOrientedEdge p => e.1.2) h
      rwa [outEdgeC0_target, outEdgeC0_target] at this)
  have hinj4 : Function.Injective (fun x : { x : BTVertex p // x ∈ shellC0 p (k + 1) } =>
      BTOrientedEdge.rev p (outEdgeC0 x.1 x.2)) :=
    fun a b h => Subtype.ext (by
      have := congrArg (fun e : BTOrientedEdge p => e.1.1) h
      change (outEdgeC0 a.1 a.2).1.2 = (outEdgeC0 b.1 b.2).1.2 at this
      rwa [outEdgeC0_target, outEdgeC0_target] at this)
  rw [Finset.sum_image (fun a _ b _ h => hinj1 h),
      Finset.sum_image (fun a _ b _ h => hinj2 h),
      Finset.sum_image (fun a _ b _ h => hinj3 h),
      Finset.sum_image (fun a _ b _ h => hinj4 h)]

private lemma sum_edgeShell_zero {M : Type*} [AddCommMonoid M] (F : BTOrientedEdge p → M) :
    ∑ e ∈ edgeShell p 0, F e = F (e₀ p) + F (BTOrientedEdge.rev p (e₀ p)) := by
  have hne : e₀ p ≠ BTOrientedEdge.rev p (e₀ p) := by
    intro h
    have h1 : v₀ p = v₁ p := congrArg (fun e : BTOrientedEdge p => e.1.1) h
    have := btDist0_v₀ (p := p); rw [h1, btDist0_v₁] at this; omega
  simp [edgeShell, Finset.sum_pair hne]

-- Sum of ‖f₀Fun e‖ ^ 2 over edgeShell p k, Memℓp f₀Fun 2, and exact ‖f₀‖^2 = 2(p+1)/(p-1)
private lemma sum_f₀_norm_sq_shell (k : ℕ) :
    (∑ e ∈ edgeShell p k, ‖f₀Fun e‖ ^ (2 : ℕ)) =
      if k = 0 then 2 else 4 * (p : ℝ)⁻¹ ^ k := by
  cases k with
  | zero =>
    rw [sum_edgeShell_zero, f₀Fun_alt, f₀Fun_e₀]
    norm_num
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [sum_edgeShell_succ]
    have h1 : ∀ x : { x : BTVertex p // x ∈ shellC1 p (k + 1) },
        ‖f₀Fun (outEdgeC1 x.1 x.2)‖ ^ (2 : ℕ) = ((p : ℝ)⁻¹ ^ (k + 1)) ^ 2 := by
      intro x; rw [f₀Fun_outEdgeC1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2 : ∀ x : { x : BTVertex p // x ∈ shellC1 p (k + 1) },
        ‖f₀Fun (BTOrientedEdge.rev p (outEdgeC1 x.1 x.2))‖ ^ (2 : ℕ) = ((p : ℝ)⁻¹ ^ (k + 1)) ^ 2 := by
      intro x; rw [f₀Fun_alt, norm_neg]; exact h1 x
    have h3 : ∀ x : { x : BTVertex p // x ∈ shellC0 p (k + 1) },
        ‖f₀Fun (outEdgeC0 x.1 x.2)‖ ^ (2 : ℕ) = ((p : ℝ)⁻¹ ^ (k + 1)) ^ 2 := by
      intro x; rw [f₀Fun_outEdgeC0, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h4 : ∀ x : { x : BTVertex p // x ∈ shellC0 p (k + 1) },
        ‖f₀Fun (BTOrientedEdge.rev p (outEdgeC0 x.1 x.2))‖ ^ (2 : ℕ) = ((p : ℝ)⁻¹ ^ (k + 1)) ^ 2 := by
      intro x; rw [f₀Fun_alt, norm_neg]; exact h3 x
    simp_rw [h1, h2, h3, h4, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      card_shellC1, card_shellC0, nsmul_eq_mul]
    have hp : (p : ℝ) ≠ 0 := p_pos_real.ne'
    have hpow : (p : ℝ) ^ (k + 1) * ((p : ℝ)⁻¹ ^ (k + 1)) ^ 2 = (p : ℝ)⁻¹ ^ (k + 1) := by
      rw [sq, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp, one_pow, one_mul]
    push_cast
    linarith [hpow]

private lemma tsum_geometric_shell :
    HasSum (fun k : ℕ => if k = 0 then (2 : ℝ) else 4 * (p : ℝ)⁻¹ ^ k)
      (2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)) := by
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_p_real
  have hnonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr p_pos_real.le
  have hgeo := hasSum_geometric_of_lt_one hnonneg hlt
  have hshift : HasSum (fun k : ℕ => 4 * (p : ℝ)⁻¹ ^ (k + 1)) (4 * (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹) := by
    have h1 := (hgeo.mul_left ((p : ℝ)⁻¹)).mul_left 4
    have hfun : (fun k : ℕ => 4 * ((p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ k)) =
        (fun k : ℕ => 4 * (p : ℝ)⁻¹ ^ (k + 1)) := by
      ext k; rw [pow_succ']
    rw [hfun, ← mul_assoc] at h1
    exact h1
  have hfull : HasSum (fun k : ℕ => if k = 0 then (2 : ℝ) else 4 * (p : ℝ)⁻¹ ^ k)
      (2 + 4 * (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      add_sub_cancel_left]
    convert hshift using 1
  have hval : 2 + 4 * (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ = 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
    have hp : (p : ℝ) ≠ 0 := p_pos_real.ne'
    have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr one_lt_p_real.ne'
    have h1p : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by field_simp [hp]
    rw [h1p, inv_div]
    field_simp [hp, hp1]
    ring
  rwa [hval] at hfull

private lemma hasSum_f₀_norm_sq :
    HasSum (fun e : BTOrientedEdge p => ‖f₀Fun e‖ ^ (2 : ℕ))
      (2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)) := by
  let equivSig : (Σ k : ℕ, { e : BTOrientedEdge p // e ∈ edgeShell p k }) ≃ BTOrientedEdge p :=
    { toFun := fun s => s.2.1
      invFun := fun e => ⟨rEdge e, ⟨e, (mem_edgeShell_iff (rEdge e) e).mpr rfl⟩⟩
      left_inv := fun ⟨k, ⟨e, he⟩⟩ => by
        have hk : rEdge e = k := (mem_edgeShell_iff k e).mp he
        subst hk; rfl
      right_inv := fun _ => rfl }
  rw [← equivSig.hasSum_iff]
  have hfiber : ∀ k : ℕ,
      HasSum (fun e : { e : BTOrientedEdge p // e ∈ edgeShell p k } => ‖f₀Fun e.1‖ ^ (2 : ℕ))
        (if k = 0 then (2 : ℝ) else 4 * (p : ℝ)⁻¹ ^ k) := by
    intro k
    rw [← sum_f₀_norm_sq_shell k]
    have hsum : (∑ e : { e : BTOrientedEdge p // e ∈ edgeShell p k }, ‖f₀Fun e.1‖ ^ (2 : ℕ)) =
        ∑ e ∈ edgeShell p k, ‖f₀Fun e‖ ^ (2 : ℕ) :=
      Finset.sum_coe_sort (edgeShell p k) (fun e => ‖f₀Fun e‖ ^ (2 : ℕ))
    exact hsum ▸ hasSum_fintype _
  have hnonneg : ∀ s : Σ k : ℕ, { e : BTOrientedEdge p // e ∈ edgeShell p k },
      0 ≤ ‖f₀Fun s.2.1‖ ^ (2 : ℕ) := fun _ => sq_nonneg _
  have hsumm_sig : Summable (fun s : Σ k : ℕ, { e : BTOrientedEdge p // e ∈ edgeShell p k } =>
      ‖f₀Fun s.2.1‖ ^ (2 : ℕ)) :=
    (summable_sigma_of_nonneg hnonneg).mpr
      ⟨fun k => (hfiber k).summable, by
        simp_rw [fun k => (hfiber k).tsum_eq]
        exact tsum_geometric_shell.summable⟩
  exact tsum_geometric_shell.sigma_of_hasSum hfiber hsumm_sig

private noncomputable def f₀L2 (p : ℕ) [Fact p.Prime] : BTL2 p :=
  ⟨f₀Fun, by
    change Memℓp f₀Fun 2
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [memℓp_gen_iff h2]
    have h := hasSum_f₀_norm_sq (p := p)
    simpa using h.summable⟩

private noncomputable def f₀ (p : ℕ) [Fact p.Prime] : SteinbergSpace p :=
  ⟨f₀L2 p, Submodule.le_topologicalClosure _ ⟨f₀Fun_alt, f₀Fun_harm⟩⟩

private lemma f₀_norm_sq :
    ‖f₀ p‖ ^ 2 = 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
  have h1 : ‖f₀ p‖ ^ 2 = ‖f₀L2 p‖ ^ 2 := rfl
  rw [h1]
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hnr := lp.norm_rpow_eq_tsum h2 (f₀L2 p)
  have hcast : ‖f₀L2 p‖ ^ (2 : ℕ) = ∑' e : BTOrientedEdge p, ‖f₀Fun e‖ ^ (2 : ℕ) := by
    simpa [f₀L2] using hnr
  rw [hcast, hasSum_f₀_norm_sq.tsum_eq]

private lemma f₀_norm_sq_pos : 0 < ‖f₀ p‖ ^ 2 := by
  rw [f₀_norm_sq]
  have hp1 : (1 : ℝ) < (p : ℝ) := one_lt_p_real
  positivity

private lemma f₀_ne_zero : f₀ p ≠ 0 := by
  intro h
  have := f₀_norm_sq_pos (p := p)
  rw [h, norm_zero] at this
  norm_num at this

-- Reproducing kernel property: ⟪f₀ p, f⟫_ℂ = (‖f₀ p‖^2 : ℂ) * f e₀ for EVERY f in SteinbergSpace p!
private lemma inner_f₀_eq (f : SteinbergSpace p) :
    @inner ℂ (SteinbergSpace p) _ (f₀ p) f =
      ((‖f₀ p‖ ^ 2 : ℝ) : ℂ) * (f.1 : BTOrientedEdge p → ℂ) (e₀ p) := by
  change @inner ℂ (BTL2 p) _ (f₀L2 p) f.1 = _
  rw [lp.inner_eq_tsum]
  have hsumm : Summable (fun e : BTOrientedEdge p => @inner ℂ ℂ _ (f₀Fun e) ((f.1 : BTOrientedEdge p → ℂ) e)) :=
    lp.summable_inner (f₀L2 p) f.1
  let equivSig : (Σ k : ℕ, { e : BTOrientedEdge p // e ∈ edgeShell p k }) ≃ BTOrientedEdge p :=
    { toFun := fun s => s.2.1
      invFun := fun e => ⟨rEdge e, ⟨e, (mem_edgeShell_iff (rEdge e) e).mpr rfl⟩⟩
      left_inv := fun ⟨k, ⟨e, he⟩⟩ => by
        have hk : rEdge e = k := (mem_edgeShell_iff k e).mp he
        subst hk; rfl
      right_inv := fun _ => rfl }
  rw [← equivSig.tsum_eq]
  have hsumm_sig : Summable (fun s : Σ k : ℕ, { e : BTOrientedEdge p // e ∈ edgeShell p k } =>
      @inner ℂ ℂ _ (f₀Fun s.2.1) ((f.1 : BTOrientedEdge p → ℂ) s.2.1)) :=
    equivSig.summable_iff.mpr hsumm
  change (∑' s : Σ k : ℕ, { e : BTOrientedEdge p // e ∈ edgeShell p k },
      @inner ℂ ℂ _ (f₀Fun s.2.1) ((f.1 : BTOrientedEdge p → ℂ) s.2.1)) = _
  rw [hsumm_sig.tsum_sigma' (fun k => (hasSum_fintype _).summable)]
  have hterm : ∀ k : ℕ,
      (∑' e : { e : BTOrientedEdge p // e ∈ edgeShell p k },
        @inner ℂ ℂ _ (f₀Fun e.1) ((f.1 : BTOrientedEdge p → ℂ) e.1)) =
        (((if k = 0 then (2 : ℝ) else 4 * (p : ℝ)⁻¹ ^ k) : ℝ) : ℂ) *
          (f.1 : BTOrientedEdge p → ℂ) (e₀ p) := by
    intro k
    rw [tsum_fintype, Finset.sum_coe_sort (edgeShell p k)
      (fun e => @inner ℂ ℂ _ (f₀Fun e) ((f.1 : BTOrientedEdge p → ℂ) e))]
    cases k with
    | zero =>
      rw [sum_edgeShell_zero, f₀Fun_alt, f₀Fun_e₀, steinberg_alt f (e₀ p)]
      simp only [↓reduceIte, RCLike.inner_apply, map_one, map_neg, mul_one, mul_neg,
        neg_neg, Complex.ofReal_ofNat]
      ring
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [sum_edgeShell_succ]
      have h1 : ∀ x : { x : BTVertex p // x ∈ shellC1 p (k + 1) },
          @inner ℂ ℂ _ (f₀Fun (outEdgeC1 x.1 x.2)) ((f.1 : BTOrientedEdge p → ℂ) (outEdgeC1 x.1 x.2)) =
            (((p : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) * (f.1 : BTOrientedEdge p → ℂ) (outEdgeC1 x.1 x.2) := by
        intro x
        rw [f₀Fun_outEdgeC1, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
      have h2 : ∀ x : { x : BTVertex p // x ∈ shellC1 p (k + 1) },
          @inner ℂ ℂ _ (f₀Fun (BTOrientedEdge.rev p (outEdgeC1 x.1 x.2)))
            ((f.1 : BTOrientedEdge p → ℂ) (BTOrientedEdge.rev p (outEdgeC1 x.1 x.2))) =
            (((p : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) * (f.1 : BTOrientedEdge p → ℂ) (outEdgeC1 x.1 x.2) := by
        intro x
        rw [f₀Fun_alt, steinberg_alt, inner_neg_left, inner_neg_right, neg_neg]
        exact h1 x
      have h3 : ∀ x : { x : BTVertex p // x ∈ shellC0 p (k + 1) },
          @inner ℂ ℂ _ (f₀Fun (outEdgeC0 x.1 x.2)) ((f.1 : BTOrientedEdge p → ℂ) (outEdgeC0 x.1 x.2)) =
            -((((p : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) * (f.1 : BTOrientedEdge p → ℂ) (outEdgeC0 x.1 x.2)) := by
        intro x
        rw [f₀Fun_outEdgeC0, inner_neg_left, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
      have h4 : ∀ x : { x : BTVertex p // x ∈ shellC0 p (k + 1) },
          @inner ℂ ℂ _ (f₀Fun (BTOrientedEdge.rev p (outEdgeC0 x.1 x.2)))
            ((f.1 : BTOrientedEdge p → ℂ) (BTOrientedEdge.rev p (outEdgeC0 x.1 x.2))) =
            -((((p : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) * (f.1 : BTOrientedEdge p → ℂ) (outEdgeC0 x.1 x.2)) := by
        intro x
        rw [f₀Fun_alt, steinberg_alt, inner_neg_left, inner_neg_right, neg_neg]
        exact h3 x
      simp_rw [h1, h2, h3, h4, Finset.sum_neg_distrib, ← Finset.mul_sum,
        steinberg_flux_C1 f k, steinberg_flux_C0 f k]
      push_cast
      ring
  simp_rw [hterm, tsum_mul_right]
  have hsum_c : (∑' k : ℕ, ((if k = 0 then (2 : ℝ) else 4 * (p : ℝ)⁻¹ ^ k : ℝ) : ℂ)) =
      ((2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) : ℝ) : ℂ) := by
    have h := (Complex.ofRealCLM.hasSum (tsum_geometric_shell (p := p)))
    exact h.tsum_eq
  rw [hsum_c, f₀_norm_sq]

-- Iwahori invariance of f₀ and transitivity of Iwahori on shells
private lemma steinbergRep_iwahori_f₀ {g : PGL2 p} (hg : g ∈ Iwahori p) :
    (SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p) = f₀ p := by
  have hgK : g⁻¹ ∈ PGL2Int p := (PGL2Int p).inv_mem ((mem_Iwahori_iff g).mp hg).1
  have hg1 : omegaPGL p * g⁻¹ * omegaPGL p ∈ PGL2Int p :=
    (mem_Iwahori_iff g⁻¹).mp ((Iwahori p).inv_mem hg) |>.2
  have hd0 : ∀ x : BTVertex p, btDist0 (g⁻¹ • x) = btDist0 x := fun x => btDist0_smul_K hgK x
  have hd1 : ∀ x : BTVertex p, btDist1 (g⁻¹ • x) = btDist1 x := by
    intro x
    unfold btDist1
    have hcalc : omegaPGL p • (g⁻¹ • x) = (omegaPGL p * g⁻¹ * omegaPGL p) • (omegaPGL p • x) := by
      simp [smul_smul, mul_assoc, omegaPGL_mul_self]
    rw [hcalc, btDist0_smul_K hg1]
  have hphi : ∀ x : BTVertex p, phi (g⁻¹ • x) = phi x := by
    intro x
    have hinc : inC1 (g⁻¹ • x) ↔ inC1 x := by unfold inC1; rw [hd0, hd1]
    have hrv : rVert (g⁻¹ • x) = rVert x := by unfold rVert; rw [hd0, hd1]
    by_cases hx : inC1 x
    · simp only [phi, if_pos (hinc.mpr hx), if_pos hx, hrv]
    · simp only [phi, if_neg (mt hinc.mp hx), if_neg hx, hrv]
  apply Subtype.ext; ext e
  rw [steinbergRep_apply_edge]
  change ((phi (g⁻¹ • e.1.2) - phi (g⁻¹ • e.1.1) : ℝ) : ℂ) = ((phi e.1.2 - phi e.1.1 : ℝ) : ℂ)
  rw [hphi, hphi]

private lemma iwahori_trans_shellC1 (k : ℕ) (x : BTVertex p) (hx : x ∈ shellC1 p k) :
    ∃ s : ℤ_[p], x = gl2IntToPGL2 (lowerInt ((p : ℤ_[p]) * s)) •
      ((diagPGL p (k + 1) : PGL2 p) : BTVertex p) := by
  induction k generalizing x with
  | zero =>
    have hx1 : x = v₁ p := Finset.mem_singleton.mp (shellC1_zero (p := p) ▸ hx)
    refine ⟨0, ?_⟩
    rw [hx1, mul_zero]
    have hl0 : lowerInt (0 : ℤ_[p]) = 1 := by
      apply Units.ext; ext i j; rw [lowerInt_val]; fin_cases i <;> fin_cases j <;> simp
    rw [hl0, map_one, one_smul]
    change (omegaPGL p : BTVertex p) = (diagPGL p 1 : BTVertex p)
    rw [omegaPGL_eq_diag_mul_swap, QuotientGroup.eq]
    have : (diagPGL p 1 * gl2IntToPGL2 swapInt)⁻¹ * diagPGL p 1 =
        (gl2IntToPGL2 (swapInt (p := p)))⁻¹ := by simp [mul_assoc]
    rw [this]
    exact (PGL2Int p).inv_mem ((mem_PGL2Int_iff _).mpr ⟨swapInt, rfl⟩)
  | succ k ih =>
    let w := parentC1 x hx
    have hps := parentC1_spec hx
    obtain ⟨s, hs⟩ := ih w hps.2
    let g_s : PGL2 p := gl2IntToPGL2 (lowerInt ((p : ℤ_[p]) * s))
    have hg_s_K : g_s ∈ PGL2Int p := (mem_PGL2Int_iff _).mpr ⟨_, rfl⟩
    let x' : BTVertex p := g_s⁻¹ • x
    have hadj' : btAdj p ((diagPGL p (k + 1) : PGL2 p) : BTVertex p) x' := by
      have h1 := (btAdj_smul_iff g_s⁻¹ w x).mpr hps.1
      rwa [hs, inv_smul_smul] at h1
    have hdx' : btDist0 x' = k + 2 := by
      rw [btDist0_smul_K ((PGL2Int p).inv_mem hg_s_K)]
      have hm := mem_shellC1.mp hx
      have hd := btDist_of_inC1 hm.1
      omega
    have hw0 : btAdj p (v₀ p) ((diagPGL p (k + 1))⁻¹ • x') := by
      have := (btAdj_smul_iff (diagPGL p (k + 1))⁻¹ _ x').mpr hadj'
      simpa [v₀] using this
    let t := (neighborOfV₀Equiv (p := p)).symm ⟨(diagPGL p (k + 1))⁻¹ • x', hw0⟩
    have hx'_eq : x' = ((diagPGL p (k + 1) * gl2IntToPGL2 (iwahoriCosetRep t) * omegaPGL p : PGL2 p) :
        BTVertex p) := by
      have h1 : ((gl2IntToPGL2 (iwahoriCosetRep t) * omegaPGL p : PGL2 p) : BTVertex p) =
          (diagPGL p (k + 1))⁻¹ • x' :=
        congrArg Subtype.val ((neighborOfV₀Equiv (p := p)).apply_symm_apply _)
      have h2 := congrArg (diagPGL p (k + 1) • ·) h1
      simpa [smul_smul, mul_assoc] using h2.symm
    cases ht : t with
    | none =>
      rw [ht] at hx'_eq
      rw [hx'_eq, dist_neighbors_diagPGL (k + 1) (by omega) none] at hdx'
      dsimp only at hdx'
      omega
    | some r =>
      rw [ht] at hx'_eq
      -- Matrix identity: diagMat (k+1) * lowerInt r * omegaMat = lowerInt (p^(k+1) * r) * diagMat (k+2) * swapInt
      have hMat : diagMat p (k + 1) * gl2IntToGL2 (lowerInt (r.1 : ℤ_[p])) * omegaMat p =
          gl2IntToGL2 (lowerInt ((p : ℤ_[p]) ^ (k + 1) * (r.1 : ℤ_[p]))) *
            diagMat p (k + 2) * gl2IntToGL2 swapInt := by
        apply Units.ext; ext i j
        have hlo1 : (gl2IntToGL2 (lowerInt (r.1 : ℤ_[p]))).1 = !![(1 : ℚ_[p]), 0; (r.1 : ℚ_[p]), 1] := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [gl2IntToGL2_apply_entry, lowerInt_val]
        have hlo2 : (gl2IntToGL2 (lowerInt ((p : ℤ_[p]) ^ (k + 1) * (r.1 : ℤ_[p])))).1 =
            !![(1 : ℚ_[p]), 0; (p : ℚ_[p]) ^ (k + 1) * (r.1 : ℚ_[p]), 1] := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [gl2IntToGL2_apply_entry, lowerInt_val]
        have hsw : (gl2IntToGL2 (swapInt (p := p))).1 = !![(0 : ℚ_[p]), 1; 1, 0] := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [gl2IntToGL2_apply_entry, swapInt_val]
        have hom : (omegaMat p).1 = !![(0 : ℚ_[p]), 1; (p : ℚ_[p]), 0] := rfl
        rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul,
          diagMat_val, diagMat_val, hlo1, hlo2, hsw, hom]
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
      have hPGL : diagPGL p (k + 1) * gl2IntToPGL2 (iwahoriCosetRep (some r)) * omegaPGL p =
          gl2IntToPGL2 (lowerInt ((p : ℤ_[p]) ^ (k + 1) * (r.1 : ℤ_[p]))) *
            diagPGL p (k + 2) * gl2IntToPGL2 swapInt :=
        congrArg (QuotientGroup.mk' (Subgroup.center (GL2 p))) hMat
      have hx'_eq2 : x' = gl2IntToPGL2 (lowerInt ((p : ℤ_[p]) ^ (k + 1) * (r.1 : ℤ_[p]))) •
          ((diagPGL p (k + 2) : PGL2 p) : BTVertex p) := by
        rw [hx'_eq, hPGL]
        change ((gl2IntToPGL2 (lowerInt ((p : ℤ_[p]) ^ (k + 1) * (r.1 : ℤ_[p]))) *
            diagPGL p (k + 2) * gl2IntToPGL2 swapInt : PGL2 p) : BTVertex p) =
          ((gl2IntToPGL2 (lowerInt ((p : ℤ_[p]) ^ (k + 1) * (r.1 : ℤ_[p]))) *
            diagPGL p (k + 2) : PGL2 p) : BTVertex p)
        rw [QuotientGroup.eq]
        have : (gl2IntToPGL2 (lowerInt ((p : ℤ_[p]) ^ (k + 1) * (r.1 : ℤ_[p]))) *
            diagPGL p (k + 2) * gl2IntToPGL2 swapInt)⁻¹ *
            (gl2IntToPGL2 (lowerInt ((p : ℤ_[p]) ^ (k + 1) * (r.1 : ℤ_[p]))) * diagPGL p (k + 2)) =
            (gl2IntToPGL2 (swapInt (p := p)))⁻¹ := by simp [mul_assoc]
        rw [this]
        exact (PGL2Int p).inv_mem ((mem_PGL2Int_iff _).mpr ⟨swapInt, rfl⟩)
      refine ⟨s + (p : ℤ_[p]) ^ k * (r.1 : ℤ_[p]), ?_⟩
      have hadd : lowerInt ((p : ℤ_[p]) * s) * lowerInt ((p : ℤ_[p]) ^ (k + 1) * (r.1 : ℤ_[p])) =
          lowerInt ((p : ℤ_[p]) * (s + (p : ℤ_[p]) ^ k * (r.1 : ℤ_[p]))) := by
        apply Units.ext; ext i j
        rw [Units.val_mul, lowerInt_val, lowerInt_val, lowerInt_val]
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ', mul_add, mul_assoc]
      calc
        x = g_s • x' := (smul_inv_smul g_s x).symm
        _ = (g_s * gl2IntToPGL2 (lowerInt ((p : ℤ_[p]) ^ (k + 1) * (r.1 : ℤ_[p])))) •
              ((diagPGL p (k + 2) : PGL2 p) : BTVertex p) := by rw [hx'_eq2, smul_smul]
        _ = gl2IntToPGL2 (lowerInt ((p : ℤ_[p]) * (s + (p : ℤ_[p]) ^ k * (r.1 : ℤ_[p])))) •
              ((diagPGL p (k + 2) : PGL2 p) : BTVertex p) := by
            rw [show g_s = gl2IntToPGL2 (lowerInt ((p : ℤ_[p]) * s)) from rfl, ← map_mul, hadd]

private lemma lowerInt_p_mul_mem_Iwahori (s : ℤ_[p]) :
    gl2IntToPGL2 (lowerInt ((p : ℤ_[p]) * s)) ∈ Iwahori p := by
  rw [gl2IntToPGL2_mem_Iwahori_iff]
  change ‖((p : ℤ_[p]) * s : ℚ_[p])‖ < 1
  push_cast
  rw [norm_mul, Padic.norm_p]
  exact mul_lt_one_of_nonneg_of_lt_one_left (inv_nonneg.mpr p_pos_real.le)
    (inv_lt_one_of_one_lt₀ one_lt_p_real) (PadicInt.norm_le_one s)

-- Any Iwahori-invariant vector in SteinbergSpace p is a scalar multiple of f₀ p!
private lemma iwahori_invariant_eq_smul_f₀ (f : SteinbergSpace p)
    (hinv : ∀ g ∈ Iwahori p, (SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) f = f) :
    f = ((f.1 : BTOrientedEdge p → ℂ) (e₀ p)) • f₀ p := by
  -- First show f is constant on outEdgeC1 x for x ∈ shellC1 p (k + 1)
  have hconstC1 : ∀ k : ℕ, ∀ x₁ x₂ : { x : BTVertex p // x ∈ shellC1 p (k + 1) },
      (f.1 : BTOrientedEdge p → ℂ) (outEdgeC1 x₁.1 x₁.2) =
        (f.1 : BTOrientedEdge p → ℂ) (outEdgeC1 x₂.1 x₂.2) := by
    intro k x₁ x₂
    obtain ⟨s₁, hs₁⟩ := iwahori_trans_shellC1 (k + 1) x₁.1 x₁.2
    obtain ⟨s₂, hs₂⟩ := iwahori_trans_shellC1 (k + 1) x₂.1 x₂.2
    let g : PGL2 p := gl2IntToPGL2 (lowerInt ((p : ℤ_[p]) * s₂)) *
      (gl2IntToPGL2 (lowerInt ((p : ℤ_[p]) * s₁)))⁻¹
    have hg : g ∈ Iwahori p :=
      (Iwahori p).mul_mem (lowerInt_p_mul_mem_Iwahori s₂)
        ((Iwahori p).inv_mem (lowerInt_p_mul_mem_Iwahori s₁))
    have hgx : g • x₁.1 = x₂.1 := by
      rw [hs₁, hs₂, smul_smul]; simp [g, mul_assoc]
    have hg_par : g • parentC1 x₁.1 x₁.2 = parentC1 x₂.1 x₂.2 := by
      have hgK : g ∈ PGL2Int p := ((mem_Iwahori_iff g).mp hg).1
      have hg1 : omegaPGL p * g * omegaPGL p ∈ PGL2Int p := ((mem_Iwahori_iff g).mp hg).2
      have hd0 : ∀ v : BTVertex p, btDist0 (g • v) = btDist0 v := fun v => btDist0_smul_K hgK v
      have hd1 : ∀ v : BTVertex p, btDist1 (g • v) = btDist1 v := by
        intro v; unfold btDist1
        have : omegaPGL p • (g • v) = (omegaPGL p * g * omegaPGL p) • (omegaPGL p • v) := by
          simp [smul_smul, mul_assoc, omegaPGL_mul_self]
        rw [this, btDist0_smul_K hg1]
      have hw_mem : g • parentC1 x₁.1 x₁.2 ∈ shellC1 p k := by
        rw [mem_shellC1]
        have hp1 := mem_shellC1.mp (parentC1_spec x₁.2).2
        exact ⟨by unfold inC1; rw [hd0, hd1]; exact hp1.1, by unfold rVert; rw [hd0, hd1]; exact hp1.2⟩
      have hadj : btAdj p (g • parentC1 x₁.1 x₁.2) x₂.1 := by
        rw [← hgx, btAdj_smul_iff]; exact (parentC1_spec x₁.2).1
      exact parentC1_unique x₂.2 hw_mem hadj
    have hact : BTOrientedEdge.actEquiv p g (outEdgeC1 x₁.1 x₁.2) = outEdgeC1 x₂.1 x₂.2 :=
      Subtype.ext (Prod.ext hg_par hgx)
    have hfeq := congrArg (fun h : SteinbergSpace p => (h.1 : BTOrientedEdge p → ℂ) (outEdgeC1 x₂.1 x₂.2))
      (hinv g hg)
    rw [steinbergRep_apply_edge] at hfeq
    have hact_inv : BTOrientedEdge.actEquiv p g⁻¹ (outEdgeC1 x₂.1 x₂.2) = outEdgeC1 x₁.1 x₁.2 := by
      rw [← hact]
      apply Subtype.ext; apply Prod.ext
      · change g⁻¹ • (g • _) = _; simp
      · change g⁻¹ • (g • _) = _; simp
    rwa [hact_inv] at hfeq
  -- From steinberg_flux_C1 and card_shellC1 = p^(k+1), each outEdgeC1 x has value (f e₀) * p^(-(k+1))!
  have hvalC1 : ∀ k : ℕ, ∀ x : { x : BTVertex p // x ∈ shellC1 p (k + 1) },
      (f.1 : BTOrientedEdge p → ℂ) (outEdgeC1 x.1 x.2) =
        (f.1 : BTOrientedEdge p → ℂ) (e₀ p) * (((p : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) := by
    intro k x
    have hflux := steinberg_flux_C1 f k
    have hsum : (∑ y : { y : BTVertex p // y ∈ shellC1 p (k + 1) },
        (f.1 : BTOrientedEdge p → ℂ) (outEdgeC1 y.1 y.2)) =
        ((p : ℂ) ^ (k + 1)) * (f.1 : BTOrientedEdge p → ℂ) (outEdgeC1 x.1 x.2) := by
      rw [Finset.sum_congr rfl (fun y _ => hconstC1 k y x), Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, card_shellC1, nsmul_eq_mul]
      push_cast; rfl
    rw [hsum] at hflux
    have hp : (p : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hinv_cast : (((p : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) = ((p : ℂ) ^ (k + 1))⁻¹ := by
      push_cast; rw [inv_pow]
    rw [hinv_cast, ← hflux, mul_comm, inv_mul_cancel_left₀ hp]
  -- Symmetrically for outEdgeC0 using f' = SteinbergRep p (omegaPGL p) f (also Iwahori-invariant!)
  have hvalC0 : ∀ k : ℕ, ∀ x : { x : BTVertex p // x ∈ shellC0 p (k + 1) },
      (f.1 : BTOrientedEdge p → ℂ) (outEdgeC0 x.1 x.2) =
        -((f.1 : BTOrientedEdge p → ℂ) (e₀ p) * (((p : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ)) := by
    intro k x
    let f' : SteinbergSpace p := (SteinbergRep p (omegaPGL p) : SteinbergSpace p →L[ℂ] SteinbergSpace p) f
    have hf'_inv : ∀ g ∈ Iwahori p,
        (SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) f' = f' := by
      intro g hg
      have hconj : omegaPGL p * g * omegaPGL p ∈ Iwahori p := by
        rw [mem_Iwahori_iff] at hg ⊢
        refine ⟨hg.2, ?_⟩
        have hcalc : omegaPGL p * (omegaPGL p * g * omegaPGL p) * omegaPGL p = g := by
          calc
            omegaPGL p * (omegaPGL p * g * omegaPGL p) * omegaPGL p =
                (omegaPGL p * omegaPGL p) * g * (omegaPGL p * omegaPGL p) := by simp [mul_assoc]
            _ = g := by simp [omegaPGL_mul_self]
        rw [hcalc]
        exact hg.1
      change ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p)
        ((SteinbergRep p (omegaPGL p) : SteinbergSpace p →L[ℂ] SteinbergSpace p) f)) = _
      have hmul : (SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p)
          ((SteinbergRep p (omegaPGL p) : SteinbergSpace p →L[ℂ] SteinbergSpace p) f) =
          (SteinbergRep p (omegaPGL p) : SteinbergSpace p →L[ℂ] SteinbergSpace p)
            ((SteinbergRep p (omegaPGL p * g * omegaPGL p) : SteinbergSpace p →L[ℂ] SteinbergSpace p) f) := by
        have h1 : g * omegaPGL p = omegaPGL p * (omegaPGL p * g * omegaPGL p) := by
          simp [← mul_assoc, omegaPGL_mul_self]
        rw [← steinbergRep_mul, h1, steinbergRep_mul]
      rw [hmul, hinv _ hconj]
    have hf'_e0 : (f'.1 : BTOrientedEdge p → ℂ) (e₀ p) = -(f.1 : BTOrientedEdge p → ℂ) (e₀ p) := by
      rw [steinbergRep_apply_edge, omegaPGL_inv]
      have hact : BTOrientedEdge.actEquiv p (omegaPGL p) (e₀ p) = BTOrientedEdge.rev p (e₀ p) := by
        apply Subtype.ext; apply Prod.ext
        · change ((omegaPGL p * 1 : PGL2 p) : BTVertex p) = v₁ p; simp [v₁]
        · change ((omegaPGL p * omegaPGL p : PGL2 p) : BTVertex p) = v₀ p; rw [omegaPGL_mul_self]; rfl
      rw [hact, steinberg_alt]
    have hx' : omegaPGL p • x.1 ∈ shellC1 p (k + 1) :=
      mem_shellC1.mpr ⟨(inC1_omega_iff x.1).mpr (mem_shellC0.mp x.2).1,
        by rw [rVert_omega]; exact (mem_shellC0.mp x.2).2⟩
    -- Apply hvalC1 to f'
    have hconstC1' : ∀ y₁ y₂ : { y : BTVertex p // y ∈ shellC1 p (k + 1) },
        (f'.1 : BTOrientedEdge p → ℂ) (outEdgeC1 y₁.1 y₁.2) =
          (f'.1 : BTOrientedEdge p → ℂ) (outEdgeC1 y₂.1 y₂.2) := by
      intro y₁ y₂
      obtain ⟨s₁, hs₁⟩ := iwahori_trans_shellC1 (k + 1) y₁.1 y₁.2
      obtain ⟨s₂, hs₂⟩ := iwahori_trans_shellC1 (k + 1) y₂.1 y₂.2
      let g : PGL2 p := gl2IntToPGL2 (lowerInt ((p : ℤ_[p]) * s₂)) *
        (gl2IntToPGL2 (lowerInt ((p : ℤ_[p]) * s₁)))⁻¹
      have hg : g ∈ Iwahori p :=
        (Iwahori p).mul_mem (lowerInt_p_mul_mem_Iwahori s₂)
          ((Iwahori p).inv_mem (lowerInt_p_mul_mem_Iwahori s₁))
      have hgy : g • y₁.1 = y₂.1 := by rw [hs₁, hs₂, smul_smul]; simp [g, mul_assoc]
      have hg_par : g • parentC1 y₁.1 y₁.2 = parentC1 y₂.1 y₂.2 := by
        have hgK : g ∈ PGL2Int p := ((mem_Iwahori_iff g).mp hg).1
        have hg1 : omegaPGL p * g * omegaPGL p ∈ PGL2Int p := ((mem_Iwahori_iff g).mp hg).2
        have hd0 : ∀ v : BTVertex p, btDist0 (g • v) = btDist0 v := fun v => btDist0_smul_K hgK v
        have hd1 : ∀ v : BTVertex p, btDist1 (g • v) = btDist1 v := by
          intro v; unfold btDist1
          have : omegaPGL p • (g • v) = (omegaPGL p * g * omegaPGL p) • (omegaPGL p • v) := by
            simp [smul_smul, mul_assoc, omegaPGL_mul_self]
          rw [this, btDist0_smul_K hg1]
        have hw_mem : g • parentC1 y₁.1 y₁.2 ∈ shellC1 p k := by
          rw [mem_shellC1]
          have hp1 := mem_shellC1.mp (parentC1_spec y₁.2).2
          exact ⟨by unfold inC1; rw [hd0, hd1]; exact hp1.1, by unfold rVert; rw [hd0, hd1]; exact hp1.2⟩
        have hadj : btAdj p (g • parentC1 y₁.1 y₁.2) y₂.1 := by
          rw [← hgy, btAdj_smul_iff]; exact (parentC1_spec y₁.2).1
        exact parentC1_unique y₂.2 hw_mem hadj
      have hact : BTOrientedEdge.actEquiv p g (outEdgeC1 y₁.1 y₁.2) = outEdgeC1 y₂.1 y₂.2 :=
        Subtype.ext (Prod.ext hg_par hgy)
      have hfeq := congrArg (fun h : SteinbergSpace p => (h.1 : BTOrientedEdge p → ℂ) (outEdgeC1 y₂.1 y₂.2))
        (hf'_inv g hg)
      rw [steinbergRep_apply_edge] at hfeq
      have hact_inv : BTOrientedEdge.actEquiv p g⁻¹ (outEdgeC1 y₂.1 y₂.2) = outEdgeC1 y₁.1 y₁.2 := by
        rw [← hact]
        apply Subtype.ext; apply Prod.ext
        · change g⁻¹ • (g • _) = _; simp
        · change g⁻¹ • (g • _) = _; simp
      rwa [hact_inv] at hfeq
    have hflux := steinberg_flux_C1 f' k
    have hsum : (∑ y : { y : BTVertex p // y ∈ shellC1 p (k + 1) },
        (f'.1 : BTOrientedEdge p → ℂ) (outEdgeC1 y.1 y.2)) =
        ((p : ℂ) ^ (k + 1)) * (f'.1 : BTOrientedEdge p → ℂ) (outEdgeC1 (omegaPGL p • x.1) hx') := by
      rw [Finset.sum_congr rfl (fun y _ => hconstC1' y ⟨omegaPGL p • x.1, hx'⟩),
        Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_shellC1, nsmul_eq_mul]
      push_cast; rfl
    rw [hsum, hf'_e0] at hflux
    have hp : (p : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hinv_cast : (((p : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) = ((p : ℂ) ^ (k + 1))⁻¹ := by
      push_cast; rw [inv_pow]
    have hf'_val : (f'.1 : BTOrientedEdge p → ℂ) (outEdgeC1 (omegaPGL p • x.1) hx') =
        (f.1 : BTOrientedEdge p → ℂ) (outEdgeC0 x.1 x.2) := by
      rw [steinbergRep_apply_edge, omegaPGL_inv]; rfl
    rw [← hf'_val, hinv_cast]
    have hcalc : -((f.1 : BTOrientedEdge p → ℂ) (e₀ p) * ((p : ℂ) ^ (k + 1))⁻¹) =
        ((p : ℂ) ^ (k + 1))⁻¹ * (-(f.1 : BTOrientedEdge p → ℂ) (e₀ p)) := by ring
    rw [hcalc, ← hflux, inv_mul_cancel_left₀ hp]
  -- Now verify pointwise equality on every oriented edge e ∈ edgeShell p (rEdge e)!
  apply Subtype.ext; ext e
  have he : e ∈ edgeShell p (rEdge e) := (mem_edgeShell_iff (rEdge e) e).mpr rfl
  cases hk : rEdge e with
  | zero =>
    rw [hk] at he
    simp only [edgeShell, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · change (f.1 : BTOrientedEdge p → ℂ) (e₀ p) = (f.1 : BTOrientedEdge p → ℂ) (e₀ p) * f₀Fun (e₀ p)
      rw [f₀Fun_e₀, mul_one]
    · change (f.1 : BTOrientedEdge p → ℂ) (BTOrientedEdge.rev p (e₀ p)) =
        (f.1 : BTOrientedEdge p → ℂ) (e₀ p) * f₀Fun (BTOrientedEdge.rev p (e₀ p))
      rw [steinberg_alt, f₀Fun_alt, f₀Fun_e₀]; ring
  | succ k =>
    rw [hk] at he
    simp only [edgeShell, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with (((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩)
    · change (f.1 : BTOrientedEdge p → ℂ) (outEdgeC1 x.1 x.2) =
        (f.1 : BTOrientedEdge p → ℂ) (e₀ p) * f₀Fun (outEdgeC1 x.1 x.2)
      rw [hvalC1 k x, f₀Fun_outEdgeC1]
    · change (f.1 : BTOrientedEdge p → ℂ) (BTOrientedEdge.rev p (outEdgeC1 x.1 x.2)) =
        (f.1 : BTOrientedEdge p → ℂ) (e₀ p) * f₀Fun (BTOrientedEdge.rev p (outEdgeC1 x.1 x.2))
      rw [steinberg_alt, f₀Fun_alt, hvalC1 k x, f₀Fun_outEdgeC1]; ring
    · change (f.1 : BTOrientedEdge p → ℂ) (outEdgeC0 x.1 x.2) =
        (f.1 : BTOrientedEdge p → ℂ) (e₀ p) * f₀Fun (outEdgeC0 x.1 x.2)
      rw [hvalC0 k x, f₀Fun_outEdgeC0]; ring
    · change (f.1 : BTOrientedEdge p → ℂ) (BTOrientedEdge.rev p (outEdgeC0 x.1 x.2)) =
        (f.1 : BTOrientedEdge p → ℂ) (e₀ p) * f₀Fun (BTOrientedEdge.rev p (outEdgeC0 x.1 x.2))
      rw [steinberg_alt, f₀Fun_alt, hvalC0 k x, f₀Fun_outEdgeC0]; ring

-- 3.4: Unitarity helpers, dense cyclic span, strong continuity, Schur lemma, irreducibility
private lemma steinbergRep_norm (g : PGL2 p) (v : SteinbergSpace p) :
    ‖(SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v‖ = ‖v‖ :=
  (btL2Equiv p g).norm_map v.1

private lemma steinbergRep_inner (g : PGL2 p) (v w : SteinbergSpace p) :
    @inner ℂ (SteinbergSpace p) _
      ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v)
      ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) w) =
    @inner ℂ (SteinbergSpace p) _ v w :=
  (btL2Equiv p g).inner_map_map v.1 w.1

private lemma steinbergRep_inner_left (g : PGL2 p) (v w : SteinbergSpace p) :
    @inner ℂ (SteinbergSpace p) _
      ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) w =
    @inner ℂ (SteinbergSpace p) _ v
      ((SteinbergRep p g⁻¹ : SteinbergSpace p →L[ℂ] SteinbergSpace p) w) := by
  conv_lhs =>
    rw [show w = (SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p)
      ((SteinbergRep p g⁻¹ : SteinbergSpace p →L[ℂ] SteinbergSpace p) w) by
        rw [← steinbergRep_mul, mul_inv_cancel, steinbergRep_one]]
  exact steinbergRep_inner g v _

private lemma steinbergRep_inner_right (g : PGL2 p) (v w : SteinbergSpace p) :
    @inner ℂ (SteinbergSpace p) _ v
      ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) w) =
    @inner ℂ (SteinbergSpace p) _
      ((SteinbergRep p g⁻¹ : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) w := by
  have h := steinbergRep_inner_left g⁻¹ v w
  rw [inv_inv] at h
  exact h.symm

private lemma st_norm_inner_symm (x y : SteinbergSpace p) :
    ‖@inner ℂ (SteinbergSpace p) _ x y‖ = ‖@inner ℂ (SteinbergSpace p) _ y x‖ :=
  norm_inner_symm x y

private lemma st_inner_smul_left (x y : SteinbergSpace p) (r : ℂ) :
    @inner ℂ (SteinbergSpace p) _ (r • x) y = starRingEnd ℂ r * @inner ℂ (SteinbergSpace p) _ x y :=
  inner_smul_left x y r

private lemma st_inner_smul_right (x y : SteinbergSpace p) (r : ℂ) :
    @inner ℂ (SteinbergSpace p) _ x (r • y) = r * @inner ℂ (SteinbergSpace p) _ x y :=
  inner_smul_right x y r

private lemma st_inner_add_left (x y z : SteinbergSpace p) :
    @inner ℂ (SteinbergSpace p) _ (x + y) z =
      @inner ℂ (SteinbergSpace p) _ x z + @inner ℂ (SteinbergSpace p) _ y z :=
  inner_add_left x y z

private lemma st_inner_add_right (x y z : SteinbergSpace p) :
    @inner ℂ (SteinbergSpace p) _ x (y + z) =
      @inner ℂ (SteinbergSpace p) _ x y + @inner ℂ (SteinbergSpace p) _ x z :=
  inner_add_right x y z

private lemma st_inner_sub_left (x y z : SteinbergSpace p) :
    @inner ℂ (SteinbergSpace p) _ (x - y) z =
      @inner ℂ (SteinbergSpace p) _ x z - @inner ℂ (SteinbergSpace p) _ y z :=
  inner_sub_left x y z

private lemma st_inner_sub_right (x y z : SteinbergSpace p) :
    @inner ℂ (SteinbergSpace p) _ x (y - z) =
      @inner ℂ (SteinbergSpace p) _ x y - @inner ℂ (SteinbergSpace p) _ x z :=
  inner_sub_right x y z

private lemma st_inner_self (x : SteinbergSpace p) :
    @inner ℂ (SteinbergSpace p) _ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  simp [sq, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x]

private lemma st_ext_inner_right {x y : SteinbergSpace p}
    (h : ∀ z : SteinbergSpace p, @inner ℂ (SteinbergSpace p) _ x z = @inner ℂ (SteinbergSpace p) _ y z) :
    x = y :=
  ext_inner_right ℂ h

private noncomputable def steinbergCyclicSubmodule (p : ℕ) [Fact p.Prime] :
    Submodule ℂ (SteinbergSpace p) :=
  Submodule.span ℂ (Set.range fun h : PGL2 p =>
    (SteinbergRep p h : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p))

private lemma steinberg_cyclic_dense :
    (steinbergCyclicSubmodule p).topologicalClosure = ⊤ := by
  let W : Submodule ℂ (SteinbergSpace p) := (steinbergCyclicSubmodule p).topologicalClosure
  have hW_closed : IsClosed (W : Set (SteinbergSpace p)) := isClosed_closure
  have : CompleteSpace W := hW_closed.completeSpace_coe
  have horth : ∀ y : SteinbergSpace p, y ∈ Wᗮ → y = 0 := by
    intro y hy
    apply Subtype.ext; ext e
    obtain ⟨q, hq⟩ := (pglQuotIwahoriEquivEdge (p := p)).surjective e
    obtain ⟨h, rfl⟩ := Quotient.exists_rep q
    have he_eq : e = BTOrientedEdge.actEquiv p h (e₀ p) := by
      rw [← hq]; rfl
    have hmem : (SteinbergRep p h : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p) ∈ W :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨h, rfl⟩)
    have h0 : @inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p h : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p)) y = 0 :=
      (Submodule.mem_orthogonal W y).mp hy _ hmem
    rw [steinbergRep_inner_left, inner_f₀_eq, steinbergRep_apply_edge, inv_inv] at h0
    have hnorm_ne : ((‖f₀ p‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (f₀_norm_sq_pos (p := p)).ne'
    have hye : (y.1 : BTOrientedEdge p → ℂ) (BTOrientedEdge.actEquiv p h (e₀ p)) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hnorm_ne
    rw [he_eq]
    exact hye
  rw [eq_top_iff]
  intro x _
  have hsub : x - W.starProjection x = 0 := horth _ (W.sub_starProjection_mem_orthogonal x)
  have hxeq : x = W.starProjection x := sub_eq_zero.mp hsub
  rw [hxeq]
  exact Submodule.starProjection_apply_mem W x

private lemma steinberg_isStronglyContinuous :
    IsStronglyContinuous (SteinbergRep p) := by
  let S : Submodule ℂ (SteinbergSpace p) :=
    { carrier := { v : SteinbergSpace p |
        Continuous (fun g : PGL2 p => (SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) }
      zero_mem' := by
        show Continuous (fun g : PGL2 p => (SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) 0)
        simp only [map_zero]
        exact continuous_const
      add_mem' := fun {a b} ha hb => by
        show Continuous (fun g : PGL2 p => (SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) (a + b))
        simp only [map_add]
        exact ha.add hb
      smul_mem' := fun c {a} ha => by
        show Continuous (fun g : PGL2 p => (SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) (c • a))
        simp only [map_smul]
        exact (continuous_const : Continuous (fun _ : PGL2 p => c)).smul ha }
  have hS_closed : IsClosed (S : Set (SteinbergSpace p)) := by
    rw [← closure_subset_iff_isClosed]
    intro v hv
    show Continuous (fun g : PGL2 p => (SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v)
    rw [continuous_iff_continuousAt]
    intro g₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨u, huS, hvu⟩ := Metric.mem_closure_iff.mp hv (ε / 3) (by linarith)
    have hu_cont : ContinuousAt
        (fun g : PGL2 p => (SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u) g₀ :=
      huS.continuousAt
    rw [ContinuousAt, Metric.tendsto_nhds] at hu_cont
    filter_upwards [hu_cont (ε / 3) (by linarith)] with g hg
    rw [dist_eq_norm] at hg hvu ⊢
    let pv := (SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v
    let pu := (SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u
    let p0v := (SteinbergRep p g₀ : SteinbergSpace p →L[ℂ] SteinbergSpace p) v
    let p0u := (SteinbergRep p g₀ : SteinbergSpace p →L[ℂ] SteinbergSpace p) u
    have hsplit : pv - p0v = ((pv - pu) + (pu - p0u)) + (p0u - p0v) := by abel
    have h1 : ‖pv - pu‖ = ‖v - u‖ := by
      dsimp only [pv, pu]; rw [← map_sub, steinbergRep_norm]
    have h2 : ‖p0u - p0v‖ = ‖v - u‖ := by
      dsimp only [p0u, p0v]; rw [← map_sub, steinbergRep_norm, norm_sub_rev]
    have hle1 : ‖pv - p0v‖ ≤ ‖(pv - pu) + (pu - p0u)‖ + ‖p0u - p0v‖ := by
      rw [hsplit]; exact norm_add_le _ _
    have hle2 : ‖(pv - pu) + (pu - p0u)‖ ≤ ‖pv - pu‖ + ‖pu - p0u‖ := norm_add_le _ _
    have hpu_lt : ‖pu - p0u‖ < ε / 3 := hg
    linarith
  have hgen : ∀ h : PGL2 p,
      (SteinbergRep p h : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p) ∈ S := by
    intro h
    show Continuous (fun g : PGL2 p =>
      (SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p)
        ((SteinbergRep p h : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p)))
    rw [continuous_iff_continuousAt]
    intro g₀
    let U : Set (PGL2 p) := { g : PGL2 p | h⁻¹ * (g₀⁻¹ * g) * h ∈ Iwahori p }
    have hU_open : IsOpen U :=
      isOpen_Iwahori.preimage (by fun_prop)
    have hg₀U : g₀ ∈ U := by
      show h⁻¹ * (g₀⁻¹ * g₀) * h ∈ Iwahori p
      simp [(Iwahori p).one_mem]
    have heq : Filter.EventuallyEq (nhds g₀)
        (fun g : PGL2 p => (SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p)
          ((SteinbergRep p h : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p)))
        (fun _ => (SteinbergRep p g₀ : SteinbergSpace p →L[ℂ] SteinbergSpace p)
          ((SteinbergRep p h : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p))) := by
      filter_upwards [hU_open.mem_nhds hg₀U] with g hg
      have hmul : g * h = (g₀ * h) * (h⁻¹ * (g₀⁻¹ * g) * h) := by group
      rw [← steinbergRep_mul, ← steinbergRep_mul, hmul, steinbergRep_mul,
        steinbergRep_iwahori_f₀ hg]
    exact continuousAt_const.congr heq.symm
  have hle : steinbergCyclicSubmodule p ≤ S := by
    rw [steinbergCyclicSubmodule, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    exact hgen h
  have htop : (⊤ : Submodule ℂ (SteinbergSpace p)) ≤ S := by
    rw [← steinberg_cyclic_dense]
    exact hS_closed.closure_subset_iff.mpr hle
  intro v
  exact htop (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ (SteinbergSpace p)))

private lemma steinberg_intertwiner_eq_smul
    (A : SteinbergSpace p →L[ℂ] SteinbergSpace p)
    (hA : ∀ g : PGL2 p, ∀ v : SteinbergSpace p,
      A ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) =
        (SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) (A v)) :
    ∃ c : ℂ, ∀ v : SteinbergSpace p, A v = c • v := by
  have hinv : ∀ g ∈ Iwahori p,
      (SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) (A (f₀ p)) = A (f₀ p) := by
    intro g hg
    rw [← hA g (f₀ p), steinbergRep_iwahori_f₀ hg]
  have hAf₀ : A (f₀ p) = (((A (f₀ p)).1 : BTOrientedEdge p → ℂ) (e₀ p)) • f₀ p :=
    iwahori_invariant_eq_smul_f₀ (A (f₀ p)) hinv
  let c : ℂ := ((A (f₀ p)).1 : BTOrientedEdge p → ℂ) (e₀ p)
  refine ⟨c, ?_⟩
  let K : Submodule ℂ (SteinbergSpace p) :=
    LinearMap.ker ((A - c • ContinuousLinearMap.id ℂ (SteinbergSpace p)).toLinearMap)
  have hK_closed : IsClosed (K : Set (SteinbergSpace p)) :=
    isClosed_singleton.preimage (A - c • ContinuousLinearMap.id ℂ (SteinbergSpace p)).continuous
  have hle : steinbergCyclicSubmodule p ≤ K := by
    rw [steinbergCyclicSubmodule, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    show (A - c • ContinuousLinearMap.id ℂ (SteinbergSpace p))
      ((SteinbergRep p h : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p)) = 0
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
      Pi.smul_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    rw [hA h (f₀ p), hAf₀, map_smul]
  have htop : (⊤ : Submodule ℂ (SteinbergSpace p)) ≤ K := by
    rw [← steinberg_cyclic_dense]
    exact hK_closed.closure_subset_iff.mpr hle
  intro v
  have hv : (A - c • ContinuousLinearMap.id ℂ (SteinbergSpace p)) v = 0 :=
    htop (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ (SteinbergSpace p)))
  simpa [sub_eq_zero] using hv

private lemma steinberg_isTopIrreducible :
    IsTopIrreducible (SteinbergRep p) := by
  refine ⟨⟨f₀ p, 0, f₀_ne_zero⟩, ?_⟩
  intro W hW_closed hW_inv
  have : CompleteSpace W := hW_closed.completeSpace_coe
  let P : SteinbergSpace p →L[ℂ] SteinbergSpace p := W.starProjection
  have hP_comm : ∀ g : PGL2 p, ∀ v : SteinbergSpace p,
      P ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) =
        (SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) (P v) := by
    intro g v
    apply W.eq_starProjection_of_mem_of_inner_eq_zero
    · exact hW_inv g (P v) (Submodule.starProjection_apply_mem W v)
    · intro w hw
      have hsub : (SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v -
          (SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) (P v) =
          (SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) (v - P v) := by
        rw [map_sub]
      rw [hsub, steinbergRep_inner_left]
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal W (v - P v)).mp
        (W.sub_starProjection_mem_orthogonal v) _ (hW_inv g⁻¹ w hw))
  obtain ⟨c, hc⟩ := steinberg_intertwiner_eq_smul P hP_comm
  have hidem : P (P (f₀ p)) = P (f₀ p) :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem W (f₀ p))
  rw [hc, hc, smul_smul] at hidem
  have hc_sq : (c * c - c) • f₀ p = 0 := by rw [sub_smul, hidem, sub_self]
  have hc01 : c = 0 ∨ c = 1 := by
    have hmul0 : c * c - c = 0 := (smul_eq_zero.mp hc_sq).resolve_right f₀_ne_zero
    have hfac : c * (c - 1) = 0 := by linear_combination hmul0
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hc01 with rfl | rfl
  · left
    rw [eq_bot_iff]
    intro w hw
    have hPw : P w = w := Submodule.starProjection_eq_self_iff.mpr hw
    rw [hc w, zero_smul] at hPw
    exact hPw.symm
  · right
    rw [eq_top_iff]
    intro v _
    have hPv : P v = v := by rw [hc v, one_smul]
    exact Submodule.starProjection_eq_self_iff.mp hPv

-- 3.5: Schur orthogonality and exact formal degree of SteinbergRep p
private lemma steinberg_lintegral_f₀ [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] (v : SteinbergSpace p) :
    ∫⁻ g, ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) (f₀ p)‖ ^ 2) ∂μ =
      ENNReal.ofReal ((2 * (μ (PGL2Int p : Set (PGL2 p))).toReal / ((p : ℝ) - 1)) *
        ‖v‖ ^ 2 * ‖f₀ p‖ ^ 2) := by
  have hstep : ∀ g : PGL2 p,
      ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) (f₀ p)‖ ^ 2) =
      ENNReal.ofReal ((‖f₀ p‖ ^ 2) ^ 2) *
        ENNReal.ofReal (‖(v.1 : BTOrientedEdge p → ℂ) (BTOrientedEdge.actEquiv p g⁻¹ (e₀ p))‖ ^ 2) := by
    intro g
    rw [st_norm_inner_symm, inner_f₀_eq, steinbergRep_apply_edge, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [hstep]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have : μ.IsInvInvariant := isInvInvariant_pgl2 μ
  have hinv_eq : (∫⁻ g, ENNReal.ofReal (‖(v.1 : BTOrientedEdge p → ℂ)
        (BTOrientedEdge.actEquiv p g⁻¹ (e₀ p))‖ ^ 2) ∂μ) =
      ∫⁻ g, ENNReal.ofReal (‖(v.1 : BTOrientedEdge p → ℂ)
        (BTOrientedEdge.actEquiv p g (e₀ p))‖ ^ 2) ∂μ :=
    lintegral_inv_eq_self (μ := μ) (fun g => ENNReal.ofReal
      (‖(v.1 : BTOrientedEdge p → ℂ) (BTOrientedEdge.actEquiv p g (e₀ p))‖ ^ 2))
  rw [hinv_eq, lintegral_comp_actEdge μ (fun e => ENNReal.ofReal (‖(v.1 : BTOrientedEdge p → ℂ) e‖ ^ 2))]
  have htsum_v : (∑' e : BTOrientedEdge p, ENNReal.ofReal (‖(v.1 : BTOrientedEdge p → ℂ) e‖ ^ 2)) =
      ENNReal.ofReal (‖v‖ ^ 2) := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hsumm : Summable (fun e : BTOrientedEdge p => ‖(v.1 : BTOrientedEdge p → ℂ) e‖ ^ (2 : ℕ)) := by
      have hm := (memℓp_gen_iff h2).mp (lp.memℓp v.1)
      simpa using hm
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsumm]
    congr 1
    have hnr := lp.norm_rpow_eq_tsum h2 v.1
    simpa using hnr.symm
  rw [htsum_v, haar_Iwahori_eq μ]
  have hK_eq : μ (PGL2Int p : Set (PGL2 p)) = ENNReal.ofReal (μ (PGL2Int p : Set (PGL2 p))).toReal :=
    (ENNReal.ofReal_toReal (haar_K_lt_top μ).ne).symm
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith [p_pos_real (p := p)]
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr one_lt_p_real
  have hdiv_eq : μ (PGL2Int p : Set (PGL2 p)) / ((p + 1 : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal ((μ (PGL2Int p : Set (PGL2 p))).toReal / ((p : ℝ) + 1)) := by
    rw [hK_eq, ENNReal.ofReal_div_of_pos hp1_pos,
      ENNReal.ofReal_add (p_pos_real (p := p)).le zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one, Nat.cast_add, Nat.cast_one,
      ENNReal.toReal_ofReal (haar_K_toReal_pos μ).le]
  rw [hdiv_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  have hfn : ‖f₀ p‖ ^ 2 = 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) := f₀_norm_sq
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := hp1_pos.ne'
  have hpm1_ne : (p : ℝ) - 1 ≠ 0 := hpm1_pos.ne'
  rw [hfn]
  field_simp [hp1_ne, hpm1_ne]

private lemma steinberg_lintegral_shift_f₀ [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] (k : PGL2 p) (w : SteinbergSpace p) :
    ∫⁻ g, ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p)
          ((SteinbergRep p k : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p))) w‖ ^ 2) ∂μ =
      ENNReal.ofReal ((2 * (μ (PGL2Int p : Set (PGL2 p))).toReal / ((p : ℝ) - 1)) *
        ‖f₀ p‖ ^ 2 * ‖w‖ ^ 2) := by
  have : μ.IsMulRightInvariant := isMulRightInvariant_pgl2 μ
  have : μ.IsInvInvariant := isInvInvariant_pgl2 μ
  have h1 : (∫⁻ g, ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p)
          ((SteinbergRep p k : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p))) w‖ ^ 2) ∂μ) =
      ∫⁻ g, ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p (g * k) : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p)) w‖ ^ 2) ∂μ := by
    simp_rw [steinbergRep_mul]
  rw [h1, lintegral_mul_right_eq_self (μ := μ)
    (fun g => ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
      ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p)) w‖ ^ 2)) k]
  have h2 : ∀ g : PGL2 p,
      ‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p)) w‖ ^ 2 =
      ‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g⁻¹ : SteinbergSpace p →L[ℂ] SteinbergSpace p) w) (f₀ p)‖ ^ 2 := by
    intro g
    rw [steinbergRep_inner_left, st_norm_inner_symm]
  simp_rw [h2]
  rw [lintegral_inv_eq_self (μ := μ)
    (fun g => ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
      ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) w) (f₀ p)‖ ^ 2)),
    steinberg_lintegral_f₀ μ w]
  congr 1; ring

private lemma steinberg_matrixCoeff_continuous (v w : SteinbergSpace p) :
    Continuous (fun g : PGL2 p =>
      @inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) w) :=
  (steinberg_isStronglyContinuous v).inner continuous_const

private lemma steinberg_integrable_prod_of_lintegral [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p))
    {v₁ v₂ w₁ w₂ : SteinbergSpace p}
    (h₁ : ∫⁻ g, ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v₁) w₁‖ ^ 2) ∂μ ≠ ⊤)
    (h₂ : ∫⁻ g, ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v₂) w₂‖ ^ 2) ∂μ ≠ ⊤) :
    Integrable (fun g : PGL2 p =>
      @inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v₁) w₁ *
      starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v₂) w₂)) μ := by
  have hcont : Continuous (fun g : PGL2 p =>
      @inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v₁) w₁ *
      starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v₂) w₂)) :=
    (steinberg_matrixCoeff_continuous v₁ w₁).mul
      (Complex.continuous_conj.comp (steinberg_matrixCoeff_continuous v₂ w₂))
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∀ g : PGL2 p,
      ‖@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v₁) w₁ *
        starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v₂) w₂)‖ₑ ≤
      ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v₁) w₁‖ ^ 2) +
      ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v₂) w₂‖ ^ 2) := by
    intro g
    rw [← ofReal_norm, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v₁) w₁‖ -
      ‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v₂) w₂‖)]
  have hmeas₁ : Measurable (fun g : PGL2 p => ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
      ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v₁) w₁‖ ^ 2)) :=
    (((steinberg_matrixCoeff_continuous v₁ w₁).norm.pow 2).measurable).ennreal_ofReal
  calc
    (∫⁻ g, ‖@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v₁) w₁ *
        starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v₂) w₂)‖ₑ ∂μ)
        ≤ ∫⁻ g, (ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
            ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v₁) w₁‖ ^ 2) +
          ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
            ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v₂) w₂‖ ^ 2)) ∂μ :=
          lintegral_mono hle
    _ = (∫⁻ g, ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
            ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v₁) w₁‖ ^ 2) ∂μ) +
        (∫⁻ g, ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
            ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v₂) w₂‖ ^ 2) ∂μ) :=
          lintegral_add_left hmeas₁ _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr h₁, lt_top_iff_ne_top.mpr h₂⟩

private lemma steinberg_integral_f₀_polar [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] (v₁ v₂ : SteinbergSpace p) :
    ∫ g, @inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v₁) (f₀ p) *
      starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v₂) (f₀ p)) ∂μ =
      (((2 * (μ (PGL2Int p : Set (PGL2 p))).toReal / ((p : ℝ) - 1)) * ‖f₀ p‖ ^ 2 : ℝ) : ℂ) *
        @inner ℂ (SteinbergSpace p) _ v₁ v₂ := by
  let c : ℝ := 2 * (μ (PGL2Int p : Set (PGL2 p))).toReal / ((p : ℝ) - 1)
  have hc_nonneg : 0 ≤ c := by
    have : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr one_lt_p_real
    positivity
  have hdiag : ∀ v : SteinbergSpace p,
      ∫ g, @inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) (f₀ p) *
        starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) (f₀ p)) ∂μ =
        ((c * ‖f₀ p‖ ^ 2 : ℝ) : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    have hfun : ∀ g : PGL2 p,
        @inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) (f₀ p) *
        starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) (f₀ p)) =
        Complex.ofRealCLM (‖@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) (f₀ p)‖ ^ 2) := by
      intro g
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl
    have hlint := steinberg_lintegral_f₀ μ v
    have hmeas : AEStronglyMeasurable (fun g : PGL2 p =>
        ‖@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) (f₀ p)‖ ^ 2) μ :=
      ((steinberg_matrixCoeff_continuous v (f₀ p)).norm.pow 2).aestronglyMeasurable
    have hint_real : Integrable (fun g : PGL2 p =>
        ‖@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) (f₀ p)‖ ^ 2) μ :=
      ⟨hmeas, by
        rw [HasFiniteIntegral]
        simp_rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
        rw [hlint]; exact ENNReal.ofReal_lt_top⟩
    simp_rw [hfun]
    rw [Complex.ofRealCLM.integral_comp_comm hint_real]
    change (((∫ g, ‖@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) (f₀ p)‖ ^ 2 ∂μ) : ℝ) : ℂ) = _
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _) hmeas,
      hlint, ENNReal.toReal_ofReal (by positivity)]
    dsimp only [c]; push_cast; ring
  let F : SteinbergSpace p → SteinbergSpace p → PGL2 p → ℂ := fun u₁ u₂ g =>
    @inner ℂ (SteinbergSpace p) _
      ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₁) (f₀ p) *
    starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
      ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₂) (f₀ p))
  have hint : ∀ u₁ u₂ : SteinbergSpace p, Integrable (F u₁ u₂) μ := fun u₁ u₂ =>
    steinberg_integrable_prod_of_lintegral μ
      (by rw [steinberg_lintegral_f₀]; exact ENNReal.ofReal_ne_top)
      (by rw [steinberg_lintegral_f₀]; exact ENNReal.ofReal_ne_top)
  -- Complex polarization identity: 4 * conj(a) * b = |a+b|^2 - |a-b|^2 - I*|a+Ib|^2 + I*|a-Ib|^2
  have hpol_pt : ∀ g : PGL2 p,
      (4 : ℂ) * F v₁ v₂ g =
      (F (v₁ + v₂) (v₁ + v₂) g - F (v₁ - v₂) (v₁ - v₂) g) -
      Complex.I * (F (v₁ + Complex.I • v₂) (v₁ + Complex.I • v₂) g -
        F (v₁ - Complex.I • v₂) (v₁ - Complex.I • v₂) g) := by
    intro g
    dsimp only [F]
    simp only [map_add, map_sub, map_smul, st_inner_add_left, st_inner_sub_left, st_inner_smul_left,
      map_mul, map_neg, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have h4 : (4 : ℂ) * (∫ g, F v₁ v₂ g ∂μ) =
      (4 : ℂ) * (((c * ‖f₀ p‖ ^ 2 : ℝ) : ℂ) * @inner ℂ (SteinbergSpace p) _ v₁ v₂) := by
    rw [← integral_const_mul]
    simp_rw [hpol_pt]
    have hsub1 : Integrable (fun g => F (v₁ + v₂) (v₁ + v₂) g - F (v₁ - v₂) (v₁ - v₂) g) μ :=
      (hint _ _).sub (hint _ _)
    have hsub2 : Integrable (fun g => F (v₁ + Complex.I • v₂) (v₁ + Complex.I • v₂) g -
        F (v₁ - Complex.I • v₂) (v₁ - Complex.I • v₂) g) μ :=
      (hint _ _).sub (hint _ _)
    rw [integral_sub hsub1 (hsub2.const_mul Complex.I),
      integral_sub (hint _ _) (hint _ _), integral_const_mul,
      integral_sub (hint _ _) (hint _ _),
      hdiag (v₁ + v₂), hdiag (v₁ - v₂), hdiag (v₁ + Complex.I • v₂), hdiag (v₁ - Complex.I • v₂)]
    have hinner_pol : (4 : ℂ) * @inner ℂ (SteinbergSpace p) _ v₁ v₂ =
        (((‖v₁ + v₂‖ ^ 2 : ℝ) : ℂ) - ((‖v₁ - v₂‖ ^ 2 : ℝ) : ℂ)) -
          Complex.I * (((‖v₁ + Complex.I • v₂‖ ^ 2 : ℝ) : ℂ) - ((‖v₁ - Complex.I • v₂‖ ^ 2 : ℝ) : ℂ)) := by
      rw [← st_inner_self, ← st_inner_self, ← st_inner_self, ← st_inner_self]
      simp only [st_inner_add_left, st_inner_add_right, st_inner_sub_left, st_inner_sub_right,
        st_inner_smul_left, st_inner_smul_right, Complex.conj_I]
      ring_nf
      simp only [Complex.I_sq]
      ring
    calc
      ((c * ‖f₀ p‖ ^ 2 : ℝ) : ℂ) * ((‖v₁ + v₂‖ ^ 2 : ℝ) : ℂ) -
          ((c * ‖f₀ p‖ ^ 2 : ℝ) : ℂ) * ((‖v₁ - v₂‖ ^ 2 : ℝ) : ℂ) -
        Complex.I *
          (((c * ‖f₀ p‖ ^ 2 : ℝ) : ℂ) * ((‖v₁ + Complex.I • v₂‖ ^ 2 : ℝ) : ℂ) -
           ((c * ‖f₀ p‖ ^ 2 : ℝ) : ℂ) * ((‖v₁ - Complex.I • v₂‖ ^ 2 : ℝ) : ℂ))
          = ((c * ‖f₀ p‖ ^ 2 : ℝ) : ℂ) *
              ((((‖v₁ + v₂‖ ^ 2 : ℝ) : ℂ) - ((‖v₁ - v₂‖ ^ 2 : ℝ) : ℂ)) -
                Complex.I * (((‖v₁ + Complex.I • v₂‖ ^ 2 : ℝ) : ℂ) -
                  ((‖v₁ - Complex.I • v₂‖ ^ 2 : ℝ) : ℂ))) := by ring
      _ = ((c * ‖f₀ p‖ ^ 2 : ℝ) : ℂ) * ((4 : ℂ) * @inner ℂ (SteinbergSpace p) _ v₁ v₂) := by
            rw [← hinner_pol]
      _ = (4 : ℂ) * (((c * ‖f₀ p‖ ^ 2 : ℝ) : ℂ) * @inner ℂ (SteinbergSpace p) _ v₁ v₂) := by ring
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4

private lemma steinberg_schur_bound [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure]
    (k₁ k₂ : PGL2 p) (x₁ x₂ : SteinbergSpace p) :
    ‖∫ g, @inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p)
            ((SteinbergRep p k₁ : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p))) x₁ *
        starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p)
            ((SteinbergRep p k₂ : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p))) x₂) ∂μ‖ ≤
      ((2 * (μ (PGL2Int p : Set (PGL2 p))).toReal / ((p : ℝ) - 1)) * ‖f₀ p‖ ^ 2) *
        ((‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) / 2) := by
  let u₁ : SteinbergSpace p := (SteinbergRep p k₁ : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p)
  let u₂ : SteinbergSpace p := (SteinbergRep p k₂ : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p)
  let c : ℝ := 2 * (μ (PGL2Int p : Set (PGL2 p))).toReal / ((p : ℝ) - 1)
  have hc_nonneg : 0 ≤ c := by
    have : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr one_lt_p_real
    positivity
  have hlint₁ := steinberg_lintegral_shift_f₀ μ k₁ x₁
  have hlint₂ := steinberg_lintegral_shift_f₀ μ k₂ x₂
  have hint := steinberg_integrable_prod_of_lintegral μ
    (by rw [hlint₁]; exact ENNReal.ofReal_ne_top)
    (by rw [hlint₂]; exact ENNReal.ofReal_ne_top)
  have hint1 : Integrable (fun g : PGL2 p =>
      ‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₁) x₁‖ ^ 2) μ :=
    ⟨((steinberg_matrixCoeff_continuous u₁ x₁).norm.pow 2).aestronglyMeasurable, by
      rw [HasFiniteIntegral]; simp_rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
      rw [hlint₁]; exact ENNReal.ofReal_lt_top⟩
  have hint2 : Integrable (fun g : PGL2 p =>
      ‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₂) x₂‖ ^ 2) μ :=
    ⟨((steinberg_matrixCoeff_continuous u₂ x₂).norm.pow 2).aestronglyMeasurable, by
      rw [HasFiniteIntegral]; simp_rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
      rw [hlint₂]; exact ENNReal.ofReal_lt_top⟩
  have hsq1 : ∫ g, ‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₁) x₁‖ ^ 2 ∂μ =
      c * ‖f₀ p‖ ^ 2 * ‖x₁‖ ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((steinberg_matrixCoeff_continuous u₁ x₁).norm.pow 2).aestronglyMeasurable,
      hlint₁, ENNReal.toReal_ofReal (by positivity)]
  have hsq2 : ∫ g, ‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₂) x₂‖ ^ 2 ∂μ =
      c * ‖f₀ p‖ ^ 2 * ‖x₂‖ ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((steinberg_matrixCoeff_continuous u₂ x₂).norm.pow 2).aestronglyMeasurable,
      hlint₂, ENNReal.toReal_ofReal (by positivity)]
  have hnorm_le : ‖∫ g, @inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₁) x₁ *
        starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₂) x₂) ∂μ‖ ≤
      ∫ g, (‖@inner ℂ (SteinbergSpace p) _
            ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₁) x₁‖ ^ 2 +
          ‖@inner ℂ (SteinbergSpace p) _
            ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₂) x₂‖ ^ 2) / 2 ∂μ := by
    calc
      ‖∫ g, @inner ℂ (SteinbergSpace p) _
            ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₁) x₁ *
          starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
            ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₂) x₂) ∂μ‖
          ≤ ∫ g, ‖@inner ℂ (SteinbergSpace p) _
              ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₁) x₁ *
            starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
              ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₂) x₂)‖ ∂μ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ g, (‖@inner ℂ (SteinbergSpace p) _
              ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₁) x₁‖ ^ 2 +
            ‖@inner ℂ (SteinbergSpace p) _
              ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₂) x₂‖ ^ 2) / 2 ∂μ := by
            refine integral_mono hint.norm ((hint1.add hint2).div_const 2) fun g => ?_
            rw [norm_mul, Complex.norm_conj]
            nlinarith [sq_nonneg (‖@inner ℂ (SteinbergSpace p) _
                ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₁) x₁‖ -
              ‖@inner ℂ (SteinbergSpace p) _
                ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₂) x₂‖)]
  rw [integral_div, integral_add hint1 hint2, hsq1, hsq2] at hnorm_le
  dsimp only [c] at hnorm_le
  linarith

-- Abstract Hilbert-space Riesz operator for a bounded sesquilinear form (avoids unfolding lp/Submodule)
private lemma riesz_of_bounded_sesquilinear
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H → H → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hadd_l : ∀ x₁ y₁ x₂, B (x₁ + y₁) x₂ = B x₁ x₂ + B y₁ x₂)
    (hsmul_l : ∀ (α : ℂ) x₁ x₂, B (α • x₁) x₂ = α * B x₁ x₂)
    (hadd_r : ∀ x₁ x₂ y₂, B x₁ (x₂ + y₂) = B x₁ x₂ + B x₁ y₂)
    (hsmul_r : ∀ (α : ℂ) x₁ x₂, B x₁ (α • x₂) = starRingEnd ℂ α * B x₁ x₂)
    (hbound : ∀ x₁ x₂, ‖B x₁ x₂‖ ≤ C * ‖x₁‖ * ‖x₂‖) :
    ∃ A : H →L[ℂ] H, ∀ x₁ x₂, @inner ℂ H _ (A x₂) x₁ = B x₁ x₂ := by
  let L : H → (H →L[ℂ] ℂ) := fun x₂ =>
    LinearMap.mkContinuous
      { toFun := fun x₁ => B x₁ x₂
        map_add' := fun a b => hadd_l a b x₂
        map_smul' := fun α a => hsmul_l α a x₂ }
      (C * ‖x₂‖)
      (fun x₁ => by have := hbound x₁ x₂; change ‖B x₁ x₂‖ ≤ C * ‖x₂‖ * ‖x₁‖; linarith)
  let Afun : H → H := fun x₂ => (InnerProductSpace.toDual ℂ H).symm (L x₂)
  have hA_spec : ∀ x₁ x₂ : H, @inner ℂ H _ (Afun x₂) x₁ = B x₁ x₂ := by
    intro x₁ x₂
    change @inner ℂ H _ ((InnerProductSpace.toDual ℂ H).symm (L x₂)) x₁ = B x₁ x₂
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  refine ⟨LinearMap.mkContinuous
    { toFun := Afun
      map_add' := fun x₂ y₂ => by
        apply ext_inner_right ℂ; intro x₁
        rw [inner_add_left, hA_spec, hA_spec, hA_spec, hadd_r]
      map_smul' := fun α x₂ => by
        apply ext_inner_right ℂ; intro x₁
        rw [inner_smul_left, hA_spec, hA_spec, hsmul_r]; rfl }
    C
    (fun x₂ => by
      show ‖Afun x₂‖ ≤ C * ‖x₂‖
      by_cases h0 : Afun x₂ = 0
      · rw [h0, norm_zero]; exact mul_nonneg hC (norm_nonneg _)
      · have hpos : 0 < ‖Afun x₂‖ := norm_pos_iff.mpr h0
        have hsq : ‖Afun x₂‖ ^ 2 ≤ C * ‖Afun x₂‖ * ‖x₂‖ := by
          have h1 : ‖@inner ℂ H _ (Afun x₂) (Afun x₂)‖ = ‖Afun x₂‖ ^ 2 := by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_pow, RCLike.norm_ofReal, abs_norm]
          rw [← h1, hA_spec]
          exact hbound (Afun x₂) x₂
        nlinarith),
    fun x₁ x₂ => hA_spec x₁ x₂⟩

-- Abstract Hilbert-space bilinear span extension for Schur orthogonality
private lemma span_bilin_schur
    {G H : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) (π : G →* unitary (H →L[ℂ] H))
    (S : Set H) (c : ℝ) (w : H)
    (hbase : ∀ u₁ ∈ S, ∀ u₂ ∈ S,
      Integrable (fun g : G =>
        @inner ℂ H _ ((π g : H →L[ℂ] H) u₁) w *
        starRingEnd ℂ (@inner ℂ H _ ((π g : H →L[ℂ] H) u₂) w)) μ ∧
      ∫ g, @inner ℂ H _ ((π g : H →L[ℂ] H) u₁) w *
        starRingEnd ℂ (@inner ℂ H _ ((π g : H →L[ℂ] H) u₂) w) ∂μ =
        (c : ℂ) * @inner ℂ H _ u₁ u₂ * ((‖w‖ ^ 2 : ℝ) : ℂ)) :
    ∀ v₁ ∈ Submodule.span ℂ S, ∀ v₂ ∈ Submodule.span ℂ S,
      Integrable (fun g : G =>
        @inner ℂ H _ ((π g : H →L[ℂ] H) v₁) w *
        starRingEnd ℂ (@inner ℂ H _ ((π g : H →L[ℂ] H) v₂) w)) μ ∧
      ∫ g, @inner ℂ H _ ((π g : H →L[ℂ] H) v₁) w *
        starRingEnd ℂ (@inner ℂ H _ ((π g : H →L[ℂ] H) v₂) w) ∂μ =
        (c : ℂ) * @inner ℂ H _ v₁ v₂ * ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  intro v₁ hv₁
  refine Submodule.span_induction (p := fun u₁ _ =>
    ∀ v₂ ∈ Submodule.span ℂ S,
      Integrable (fun g : G =>
        @inner ℂ H _ ((π g : H →L[ℂ] H) u₁) w *
        starRingEnd ℂ (@inner ℂ H _ ((π g : H →L[ℂ] H) v₂) w)) μ ∧
      ∫ g, @inner ℂ H _ ((π g : H →L[ℂ] H) u₁) w *
        starRingEnd ℂ (@inner ℂ H _ ((π g : H →L[ℂ] H) v₂) w) ∂μ =
        (c : ℂ) * @inner ℂ H _ u₁ v₂ * ((‖w‖ ^ 2 : ℝ) : ℂ))
    ?_ ?_ ?_ ?_ hv₁
  · intro u₁ hu₁ v₂ hv₂
    refine Submodule.span_induction (p := fun u₂ _ =>
      Integrable (fun g : G =>
        @inner ℂ H _ ((π g : H →L[ℂ] H) u₁) w *
        starRingEnd ℂ (@inner ℂ H _ ((π g : H →L[ℂ] H) u₂) w)) μ ∧
      ∫ g, @inner ℂ H _ ((π g : H →L[ℂ] H) u₁) w *
        starRingEnd ℂ (@inner ℂ H _ ((π g : H →L[ℂ] H) u₂) w) ∂μ =
        (c : ℂ) * @inner ℂ H _ u₁ u₂ * ((‖w‖ ^ 2 : ℝ) : ℂ))
      ?_ ?_ ?_ ?_ hv₂
    · intro u₂ hu₂; exact hbase u₁ hu₁ u₂ hu₂
    · simp
    · intro x y _ _ hx hy
      have hadd : ∀ g : G,
          @inner ℂ H _ ((π g : H →L[ℂ] H) u₁) w *
            starRingEnd ℂ (@inner ℂ H _ ((π g : H →L[ℂ] H) (x + y)) w) =
          @inner ℂ H _ ((π g : H →L[ℂ] H) u₁) w *
            starRingEnd ℂ (@inner ℂ H _ ((π g : H →L[ℂ] H) x) w) +
          @inner ℂ H _ ((π g : H →L[ℂ] H) u₁) w *
            starRingEnd ℂ (@inner ℂ H _ ((π g : H →L[ℂ] H) y) w) := by
        intro g; rw [map_add, inner_add_left, map_add, mul_add]
      simp_rw [hadd]
      rw [inner_add_right]
      exact ⟨hx.1.add hy.1, by rw [integral_add hx.1 hy.1, hx.2, hy.2]; ring⟩
    · intro α x _ hx
      have hsmul : ∀ g : G,
          @inner ℂ H _ ((π g : H →L[ℂ] H) u₁) w *
            starRingEnd ℂ (@inner ℂ H _ ((π g : H →L[ℂ] H) (α • x)) w) =
          α * (@inner ℂ H _ ((π g : H →L[ℂ] H) u₁) w *
            starRingEnd ℂ (@inner ℂ H _ ((π g : H →L[ℂ] H) x) w)) := by
        intro g; rw [map_smul, inner_smul_left, map_mul, Complex.conj_conj]; ring
      simp_rw [hsmul]
      rw [inner_smul_right]
      exact ⟨hx.1.const_mul α, by rw [integral_const_mul, hx.2]; ring⟩
  · intro v₂ _; simp
  · intro x y _ _ hx hy v₂ hv₂
    have hadd : ∀ g : G,
        @inner ℂ H _ ((π g : H →L[ℂ] H) (x + y)) w *
          starRingEnd ℂ (@inner ℂ H _ ((π g : H →L[ℂ] H) v₂) w) =
        @inner ℂ H _ ((π g : H →L[ℂ] H) x) w *
          starRingEnd ℂ (@inner ℂ H _ ((π g : H →L[ℂ] H) v₂) w) +
        @inner ℂ H _ ((π g : H →L[ℂ] H) y) w *
          starRingEnd ℂ (@inner ℂ H _ ((π g : H →L[ℂ] H) v₂) w) := by
      intro g; rw [map_add, inner_add_left, add_mul]
    simp_rw [hadd]
    rw [inner_add_left]
    exact ⟨(hx v₂ hv₂).1.add (hy v₂ hv₂).1,
      by rw [integral_add (hx v₂ hv₂).1 (hy v₂ hv₂).1, (hx v₂ hv₂).2, (hy v₂ hv₂).2]; ring⟩
  · intro α x _ hx v₂ hv₂
    have hsmul : ∀ g : G,
        @inner ℂ H _ ((π g : H →L[ℂ] H) (α • x)) w *
          starRingEnd ℂ (@inner ℂ H _ ((π g : H →L[ℂ] H) v₂) w) =
        starRingEnd ℂ α * (@inner ℂ H _ ((π g : H →L[ℂ] H) x) w *
          starRingEnd ℂ (@inner ℂ H _ ((π g : H →L[ℂ] H) v₂) w)) := by
      intro g; rw [map_smul, inner_smul_left, mul_assoc]
    simp_rw [hsmul]
    rw [inner_smul_left]
    exact ⟨(hx v₂ hv₂).1.const_mul (starRingEnd ℂ α),
      by rw [integral_const_mul, (hx v₂ hv₂).2]; ring⟩

-- Abstract bound amplification: if a sesquilinear form satisfies ‖B x₁ x₂‖ ≤ C * (‖x₁‖^2 + ‖x₂‖^2)/2,
-- then ‖B x₁ x₂‖ ≤ C * ‖x₁‖ * ‖x₂‖!
private lemma sesquilinear_bound_mul_of_sum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H → H → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hsmul_l : ∀ (α : ℂ) x₁ x₂, B (α • x₁) x₂ = α * B x₁ x₂)
    (hsmul_r : ∀ (α : ℂ) x₁ x₂, B x₁ (α • x₂) = starRingEnd ℂ α * B x₁ x₂)
    (hsum : ∀ x₁ x₂, ‖B x₁ x₂‖ ≤ C * ((‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) / 2)) :
    ∀ x₁ x₂, ‖B x₁ x₂‖ ≤ C * ‖x₁‖ * ‖x₂‖ := by
  intro x₁ x₂
  by_cases h1 : x₁ = 0
  · subst h1
    have h0 : B 0 x₂ = 0 := by
      have := hsmul_l 0 0 x₂; simp at this; exact this
    rw [h0, norm_zero]; positivity
  · by_cases h2 : x₂ = 0
    · subst h2
      have h0 : B x₁ 0 = 0 := by
        have := hsmul_r 0 x₁ 0; simp at this; exact this
      rw [h0, norm_zero]; positivity
    · have hn1 : 0 < ‖x₁‖ := norm_pos_iff.mpr h1
      have hn2 : 0 < ‖x₂‖ := norm_pos_iff.mpr h2
      have hunit := hsum (((‖x₁‖⁻¹ : ℝ) : ℂ) • x₁) (((‖x₂‖⁻¹ : ℝ) : ℂ) • x₂)
      rw [hsmul_l, hsmul_r, Complex.conj_ofReal, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn1.le),
        Real.norm_of_nonneg (inv_nonneg.mpr hn2.le),
        norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hn1.le), Real.norm_of_nonneg (inv_nonneg.mpr hn2.le),
        inv_mul_cancel₀ hn1.ne', inv_mul_cancel₀ hn2.ne'] at hunit
      have hunit' : ‖x₁‖⁻¹ * (‖x₂‖⁻¹ * ‖B x₁ x₂‖) ≤ C := by linarith
      have hmul := mul_le_mul_of_nonneg_left hunit' (mul_nonneg hn1.le hn2.le)
      calc
        ‖B x₁ x₂‖ = (‖x₁‖ * ‖x₂‖) * (‖x₁‖⁻¹ * (‖x₂‖⁻¹ * ‖B x₁ x₂‖)) := by
          field_simp [hn1.ne', hn2.ne']
        _ ≤ (‖x₁‖ * ‖x₂‖) * C := hmul
        _ = C * ‖x₁‖ * ‖x₂‖ := by ring

private lemma steinberg_schur_shift [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure]
    (u₁ u₂ x₁ x₂ : SteinbergSpace p) (h : PGL2 p) :
    ∫ g, @inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₁) x₁ *
      starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₂)
        ((SteinbergRep p h : SteinbergSpace p →L[ℂ] SteinbergSpace p) x₂)) ∂μ =
    ∫ g, @inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₁)
        ((SteinbergRep p h⁻¹ : SteinbergSpace p →L[ℂ] SteinbergSpace p) x₁) *
      starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₂) x₂) ∂μ := by
  have hshift : ∀ g : PGL2 p,
      @inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₁) x₁ *
      starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₂)
        ((SteinbergRep p h : SteinbergSpace p →L[ℂ] SteinbergSpace p) x₂)) =
      @inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p (h⁻¹ * g) : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₁)
        ((SteinbergRep p h⁻¹ : SteinbergSpace p →L[ℂ] SteinbergSpace p) x₁) *
      starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p (h⁻¹ * g) : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₂) x₂) := by
    intro g
    congr 1
    · rw [steinbergRep_mul, steinbergRep_inner]
    · congr 1
      rw [steinbergRep_mul, steinbergRep_inner_right]
  let φ : PGL2 p → ℂ := fun g =>
    @inner ℂ (SteinbergSpace p) _
      ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₁)
      ((SteinbergRep p h⁻¹ : SteinbergSpace p →L[ℂ] SteinbergSpace p) x₁) *
    starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
      ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₂) x₂)
  exact (congrArg (fun f => ∫ g, f g ∂μ) (funext hshift)).trans
    (integral_mul_left_eq_self (μ := μ) φ h⁻¹)

private noncomputable def steinbergSchurForm [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) (u₁ u₂ x₁ x₂ : SteinbergSpace p) : ℂ :=
  ∫ g, @inner ℂ (SteinbergSpace p) _
      ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₁) x₁ *
    starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
      ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₂) x₂) ∂μ

private lemma steinbergSchurForm_exists_op [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] (k₁ k₂ : PGL2 p) :
    ∃ A : SteinbergSpace p →L[ℂ] SteinbergSpace p,
      ∀ x₁ x₂ : SteinbergSpace p,
        @inner ℂ (SteinbergSpace p) _ (A x₂) x₁ =
          steinbergSchurForm μ
            ((SteinbergRep p k₁ : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p))
            ((SteinbergRep p k₂ : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p))
            x₁ x₂ := by
  let u₁ : SteinbergSpace p := (SteinbergRep p k₁ : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p)
  let u₂ : SteinbergSpace p := (SteinbergRep p k₂ : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p)
  let c : ℝ := 2 * (μ (PGL2Int p : Set (PGL2 p))).toReal / ((p : ℝ) - 1)
  have hc_nonneg : 0 ≤ c := by
    have : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr one_lt_p_real
    positivity
  have hint : ∀ x₁ x₂ : SteinbergSpace p,
      Integrable (fun g : PGL2 p =>
        @inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₁) x₁ *
        starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₂) x₂)) μ := fun x₁ x₂ =>
    steinberg_integrable_prod_of_lintegral μ
      (by rw [steinberg_lintegral_shift_f₀]; exact ENNReal.ofReal_ne_top)
      (by rw [steinberg_lintegral_shift_f₀]; exact ENNReal.ofReal_ne_top)
  have hB_add_left : ∀ x₁ y₁ x₂ : SteinbergSpace p,
      steinbergSchurForm μ u₁ u₂ (x₁ + y₁) x₂ =
        steinbergSchurForm μ u₁ u₂ x₁ x₂ + steinbergSchurForm μ u₁ u₂ y₁ x₂ := by
    intro x₁ y₁ x₂
    simp only [steinbergSchurForm, st_inner_add_right, add_mul]
    exact integral_add (hint x₁ x₂) (hint y₁ x₂)
  have hB_smul_left : ∀ (α : ℂ) (x₁ x₂ : SteinbergSpace p),
      steinbergSchurForm μ u₁ u₂ (α • x₁) x₂ = α * steinbergSchurForm μ u₁ u₂ x₁ x₂ := by
    intro α x₁ x₂
    simp only [steinbergSchurForm, st_inner_smul_right, mul_assoc]
    exact integral_const_mul α _
  have hB_add_right : ∀ x₁ x₂ y₂ : SteinbergSpace p,
      steinbergSchurForm μ u₁ u₂ x₁ (x₂ + y₂) =
        steinbergSchurForm μ u₁ u₂ x₁ x₂ + steinbergSchurForm μ u₁ u₂ x₁ y₂ := by
    intro x₁ x₂ y₂
    simp only [steinbergSchurForm, st_inner_add_right, map_add, mul_add]
    exact integral_add (hint x₁ x₂) (hint x₁ y₂)
  have hB_smul_right : ∀ (α : ℂ) (x₁ x₂ : SteinbergSpace p),
      steinbergSchurForm μ u₁ u₂ x₁ (α • x₂) =
        starRingEnd ℂ α * steinbergSchurForm μ u₁ u₂ x₁ x₂ := by
    intro α x₁ x₂
    simp only [steinbergSchurForm, st_inner_smul_right, map_mul]
    have hcomm : ∀ g : PGL2 p,
        @inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₁) x₁ *
        (starRingEnd ℂ α * starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₂) x₂)) =
        starRingEnd ℂ α * (@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₁) x₁ *
        starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u₂) x₂)) := fun _ => by ring
    exact (congrArg (fun f => ∫ g, f g ∂μ) (funext hcomm)).trans
      (integral_const_mul (starRingEnd ℂ α) _)
  have hB_bound : ∀ x₁ x₂ : SteinbergSpace p,
      ‖steinbergSchurForm μ u₁ u₂ x₁ x₂‖ ≤ (c * ‖f₀ p‖ ^ 2) * ‖x₁‖ * ‖x₂‖ :=
    sesquilinear_bound_mul_of_sum (steinbergSchurForm μ u₁ u₂) (c * ‖f₀ p‖ ^ 2)
      (mul_nonneg hc_nonneg (sq_nonneg _)) hB_smul_left hB_smul_right
      (fun x₁ x₂ => steinberg_schur_bound μ k₁ k₂ x₁ x₂)
  exact riesz_of_bounded_sesquilinear (steinbergSchurForm μ u₁ u₂)
    (c * ‖f₀ p‖ ^ 2) (mul_nonneg hc_nonneg (sq_nonneg _))
    hB_add_left hB_smul_left hB_add_right hB_smul_right hB_bound

private lemma steinberg_schur_generators [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure]
    (k₁ k₂ : PGL2 p) (w₁ w₂ : SteinbergSpace p) :
    ∫ g, @inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p)
          ((SteinbergRep p k₁ : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p))) w₁ *
      starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p)
          ((SteinbergRep p k₂ : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p))) w₂) ∂μ =
      ((2 * (μ (PGL2Int p : Set (PGL2 p))).toReal / ((p : ℝ) - 1) : ℝ) : ℂ) *
        @inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p k₁ : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p))
          ((SteinbergRep p k₂ : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p)) *
        @inner ℂ (SteinbergSpace p) _ w₂ w₁ := by
  let u₁ : SteinbergSpace p := (SteinbergRep p k₁ : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p)
  let u₂ : SteinbergSpace p := (SteinbergRep p k₂ : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p)
  let c : ℝ := 2 * (μ (PGL2Int p : Set (PGL2 p))).toReal / ((p : ℝ) - 1)
  refine (steinbergSchurForm_exists_op μ k₁ k₂).elim fun A hA_spec => ?_
  have hA_comm : ∀ h : PGL2 p, ∀ x₂ : SteinbergSpace p,
      A ((SteinbergRep p h : SteinbergSpace p →L[ℂ] SteinbergSpace p) x₂) =
        (SteinbergRep p h : SteinbergSpace p →L[ℂ] SteinbergSpace p) (A x₂) := by
    intro h x₂
    apply st_ext_inner_right
    intro x₁
    exact (hA_spec x₁ _).trans
      ((steinberg_schur_shift μ u₁ u₂ x₁ x₂ h).trans
        ((hA_spec _ x₂).symm.trans (steinbergRep_inner_left h (A x₂) x₁).symm))
  refine (steinberg_intertwiner_eq_smul A hA_comm).elim fun lam hlam => ?_
  have hB_lam : ∀ x₁ x₂ : SteinbergSpace p,
      steinbergSchurForm μ u₁ u₂ x₁ x₂ =
        starRingEnd ℂ lam * @inner ℂ (SteinbergSpace p) _ x₂ x₁ := fun x₁ x₂ =>
    (hA_spec x₁ x₂).symm.trans
      ((congrArg (fun z => @inner ℂ (SteinbergSpace p) _ z x₁) (hlam x₂)).trans
        (st_inner_smul_left x₂ x₁ lam))
  -- Evaluate at x₁ = x₂ = f₀ p to identify starRingEnd ℂ lam = c * ⟪u₁, u₂⟫
  have hEval : starRingEnd ℂ lam * ((‖f₀ p‖ ^ 2 : ℝ) : ℂ) =
      ((c * ‖f₀ p‖ ^ 2 : ℝ) : ℂ) * @inner ℂ (SteinbergSpace p) _ u₁ u₂ :=
    ((congrArg (starRingEnd ℂ lam * ·) (st_inner_self (f₀ p))).symm.trans
      (hB_lam (f₀ p) (f₀ p)).symm).trans (steinberg_integral_f₀_polar μ u₁ u₂)
  have hlam_val : starRingEnd ℂ lam = (c : ℂ) * @inner ℂ (SteinbergSpace p) _ u₁ u₂ := by
    have hfn_ne : ((‖f₀ p‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (f₀_norm_sq_pos (p := p)).ne'
    apply mul_right_cancel₀ hfn_ne
    rw [hEval]
    push_cast; ring
  exact (hB_lam w₁ w₂).trans (congrArg (· * @inner ℂ (SteinbergSpace p) _ w₂ w₁) hlam_val)

-- Split steinberg_hasFormalDegree into 3 short helper lemmas (span, Fatou upper bound, lower bound)
private lemma steinberg_lintegral_span [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure]
    (u : SteinbergSpace p) (hu : u ∈ steinbergCyclicSubmodule p) (w : SteinbergSpace p) :
    ∫⁻ g, ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u) w‖ ^ 2) ∂μ =
      ENNReal.ofReal ((2 * (μ (PGL2Int p : Set (PGL2 p))).toReal / ((p : ℝ) - 1)) *
        ‖u‖ ^ 2 * ‖w‖ ^ 2) := by
  let c : ℝ := 2 * (μ (PGL2Int p : Set (PGL2 p))).toReal / ((p : ℝ) - 1)
  have hspan_bilin := span_bilin_schur μ (SteinbergRep p)
    (Set.range fun h : PGL2 p => (SteinbergRep p h : SteinbergSpace p →L[ℂ] SteinbergSpace p) (f₀ p))
    c w (by
      rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩
      refine ⟨steinberg_integrable_prod_of_lintegral μ
          (by rw [steinberg_lintegral_shift_f₀]; exact ENNReal.ofReal_ne_top)
          (by rw [steinberg_lintegral_shift_f₀]; exact ENNReal.ofReal_ne_top), ?_⟩
      rw [steinberg_schur_generators μ k₁ k₂ w w, st_inner_self])
  obtain ⟨hint_u, heq_u⟩ := hspan_bilin u hu u hu
  have hfun : ∀ g : PGL2 p,
      @inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u) w *
      starRingEnd ℂ (@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u) w) =
      Complex.ofRealCLM (‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u) w‖ ^ 2) := by
    intro g; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl
  simp_rw [hfun] at hint_u heq_u
  have hint_real : Integrable (fun g : PGL2 p =>
      ‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u) w‖ ^ 2) μ := by
    have hre := hint_u.re
    simpa only [Complex.ofRealCLM_apply, RCLike.re_to_complex, Complex.ofReal_re] using hre
  rw [Complex.ofRealCLM.integral_comp_comm hint_real, st_inner_self] at heq_u
  have hreal : ∫ g, ‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u) w‖ ^ 2 ∂μ =
      c * ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
    have hre := congrArg Complex.re heq_u
    simp only [Complex.ofRealCLM_apply, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    exact hre
  rw [← ofReal_integral_eq_lintegral_ofReal hint_real (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    hreal]

private lemma steinberg_lintegral_upper [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] (u w : SteinbergSpace p) :
    ∫⁻ g, ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u) w‖ ^ 2) ∂μ ≤
      ENNReal.ofReal ((2 * (μ (PGL2Int p : Set (PGL2 p))).toReal / ((p : ℝ) - 1)) *
        ‖u‖ ^ 2 * ‖w‖ ^ 2) := by
  let c : ℝ := 2 * (μ (PGL2Int p : Set (PGL2 p))).toReal / ((p : ℝ) - 1)
  have hu_cl : u ∈ closure (steinbergCyclicSubmodule p : Set (SteinbergSpace p)) := by
    have : u ∈ (steinbergCyclicSubmodule p).topologicalClosure := by
      rw [steinberg_cyclic_dense]; trivial
    exact this
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hu_cl
  have hpt : ∀ g : PGL2 p,
      Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) (seq n)) w‖ ^ 2))
        Filter.atTop
        (nhds (ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u) w‖ ^ 2))) := by
    intro g
    have hc1 : Continuous (fun x : SteinbergSpace p =>
        ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) x) w‖ ^ 2)) :=
      ENNReal.continuous_ofReal.comp
        ((((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p).continuous.inner
          continuous_const).norm).pow 2)
    exact (hc1.tendsto u).comp hseq_tend
  have hliminf_pt : ∀ g : PGL2 p,
      ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u) w‖ ^ 2) =
      Filter.liminf (fun n : ℕ => ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) (seq n)) w‖ ^ 2))
        Filter.atTop := fun g => (hpt g).liminf_eq.symm
  have hmeas : ∀ n : ℕ, Measurable (fun g : PGL2 p =>
      ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) (seq n)) w‖ ^ 2)) := fun n =>
    (((steinberg_matrixCoeff_continuous (seq n) w).norm.pow 2).measurable).ennreal_ofReal
  have hnorm_tend : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (c * ‖seq n‖ ^ 2 * ‖w‖ ^ 2))
      Filter.atTop (nhds (ENNReal.ofReal (c * ‖u‖ ^ 2 * ‖w‖ ^ 2))) := by
    have hc2 : Continuous (fun x : SteinbergSpace p => ENNReal.ofReal (c * ‖x‖ ^ 2 * ‖w‖ ^ 2)) :=
      ENNReal.continuous_ofReal.comp
        ((continuous_const.mul (continuous_norm.pow 2)).mul continuous_const)
    exact (hc2.tendsto u).comp hseq_tend
  calc
    (∫⁻ g, ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u) w‖ ^ 2) ∂μ)
        = ∫⁻ g, Filter.liminf (fun n : ℕ => ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
            ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) (seq n)) w‖ ^ 2))
            Filter.atTop ∂μ := by simp_rw [hliminf_pt]
    _ ≤ Filter.liminf (fun n : ℕ => ∫⁻ g, ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
            ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) (seq n)) w‖ ^ 2) ∂μ)
            Filter.atTop := lintegral_liminf_le hmeas
    _ = Filter.liminf (fun n : ℕ => ENNReal.ofReal (c * ‖seq n‖ ^ 2 * ‖w‖ ^ 2)) Filter.atTop := by
          simp_rw [fun n => steinberg_lintegral_span μ (seq n) (hseq_mem n) w]; rfl
    _ = ENNReal.ofReal (c * ‖u‖ ^ 2 * ‖w‖ ^ 2) := hnorm_tend.liminf_eq

private lemma norm_add_sq_le_young (a b : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ‖a + b‖ ^ 2 ≤ (1 + δ) * ‖a‖ ^ 2 + (1 + δ⁻¹) * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hsq_tri : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h2ab : 2 * ‖a‖ * ‖b‖ ≤ δ * ‖a‖ ^ 2 + δ⁻¹ * ‖b‖ ^ 2 := by
    have h0 : 0 ≤ (Real.sqrt δ * ‖a‖ - (Real.sqrt δ)⁻¹ * ‖b‖) ^ 2 := sq_nonneg _
    have hs1 : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
    have hs2 : ((Real.sqrt δ)⁻¹) ^ 2 = δ⁻¹ := by rw [inv_pow, hs1]
    have hs3 : Real.sqrt δ * (Real.sqrt δ)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hδ).ne'
    nlinarith [h0, hs1, hs2, hs3]
  nlinarith [hsq_tri, h2ab]

private lemma steinberg_lintegral_young [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure]
    (u v w : SteinbergSpace p) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ g, ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u) w‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (1 + δ) *
        (∫⁻ g, ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) w‖ ^ 2) ∂μ) +
      ENNReal.ofReal (1 + δ⁻¹) *
        ENNReal.ofReal ((2 * (μ (PGL2Int p : Set (PGL2 p))).toReal / ((p : ℝ) - 1)) *
          ‖u - v‖ ^ 2 * ‖w‖ ^ 2) := by
  have h1d : 0 ≤ 1 + δ := by linarith
  have h1di : 0 ≤ 1 + δ⁻¹ := by positivity
  have hpt : ∀ g : PGL2 p,
      ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u) w‖ ^ 2) ≤
      ENNReal.ofReal (1 + δ) *
        ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) w‖ ^ 2) +
      ENNReal.ofReal (1 + δ⁻¹) *
        ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) (u - v)) w‖ ^ 2) := by
    intro g
    rw [← ENNReal.ofReal_mul h1d, ← ENNReal.ofReal_mul h1di,
      ← ENNReal.ofReal_add (mul_nonneg h1d (sq_nonneg _)) (mul_nonneg h1di (sq_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    let a := @inner ℂ (SteinbergSpace p) _
      ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) w
    let b := @inner ℂ (SteinbergSpace p) _
      ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) (u - v)) w
    have hsum_ab : @inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u) w = a + b := by
      dsimp only [a, b]
      rw [← st_inner_add_left, ← ContinuousLinearMap.map_add, add_sub_cancel]
    rw [hsum_ab]
    exact norm_add_sq_le_young a b hδ
  have hmeas_v : Measurable (fun g : PGL2 p => ENNReal.ofReal (1 + δ) *
      ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) w‖ ^ 2)) :=
    measurable_const.mul
      ((((steinberg_matrixCoeff_continuous v w).norm.pow 2).measurable).ennreal_ofReal)
  calc
    (∫⁻ g, ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
          ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) u) w‖ ^ 2) ∂μ)
        ≤ ∫⁻ g, (ENNReal.ofReal (1 + δ) *
            ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
              ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) w‖ ^ 2) +
          ENNReal.ofReal (1 + δ⁻¹) *
            ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
              ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) (u - v)) w‖ ^ 2)) ∂μ :=
          lintegral_mono hpt
    _ = ENNReal.ofReal (1 + δ) *
          (∫⁻ g, ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
            ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) w‖ ^ 2) ∂μ) +
        ENNReal.ofReal (1 + δ⁻¹) *
          (∫⁻ g, ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
            ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) (u - v)) w‖ ^ 2) ∂μ) := by
          rw [lintegral_add_left hmeas_v]
          congr 1
          · exact lintegral_const_mul' (ENNReal.ofReal (1 + δ)) _ ENNReal.ofReal_ne_top
          · exact lintegral_const_mul' (ENNReal.ofReal (1 + δ⁻¹)) _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (1 + δ) *
          (∫⁻ g, ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
            ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) w‖ ^ 2) ∂μ) +
        ENNReal.ofReal (1 + δ⁻¹) *
          ENNReal.ofReal ((2 * (μ (PGL2Int p : Set (PGL2 p))).toReal / ((p : ℝ) - 1)) *
            ‖u - v‖ ^ 2 * ‖w‖ ^ 2) := by
          gcongr
          exact steinberg_lintegral_upper μ (u - v) w

private lemma steinberg_hasFormalDegree [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] :
    HasFormalDegree μ (SteinbergRep p)
      (((p : ℝ) - 1) / (2 * (μ (PGL2Int p : Set (PGL2 p))).toReal)) := by
  let c : ℝ := 2 * (μ (PGL2Int p : Set (PGL2 p))).toReal / ((p : ℝ) - 1)
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr one_lt_p_real
  have hKpos : (0 : ℝ) < (μ (PGL2Int p : Set (PGL2 p))).toReal := haar_K_toReal_pos μ
  have hc_pos : 0 < c := by positivity
  have hd_pos : 0 < ((p : ℝ) - 1) / (2 * (μ (PGL2Int p : Set (PGL2 p))).toReal) := by positivity
  refine ⟨hd_pos, ?_⟩
  intro v w
  have hrhs : ‖v‖ ^ 2 * ‖w‖ ^ 2 / (((p : ℝ) - 1) / (2 * (μ (PGL2Int p : Set (PGL2 p))).toReal)) =
      c * ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
    dsimp only [c]; field_simp [hpm1.ne', hKpos.ne']
  rw [hrhs]
  have hlower : ENNReal.ofReal (c * ‖v‖ ^ 2 * ‖w‖ ^ 2) ≤
      ∫⁻ g, ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
        ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) w‖ ^ 2) ∂μ := by
    have hv_cl : v ∈ closure (steinbergCyclicSubmodule p : Set (SteinbergSpace p)) := by
      have : v ∈ (steinbergCyclicSubmodule p).topologicalClosure := by
        rw [steinberg_cyclic_dense]; trivial
      exact this
    obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hv_cl
    let I_v : ℝ≥0∞ := ∫⁻ g, ENNReal.ofReal (‖@inner ℂ (SteinbergSpace p) _
      ((SteinbergRep p g : SteinbergSpace p →L[ℂ] SteinbergSpace p) v) w‖ ^ 2) ∂μ
    have hIv_lt_top : I_v < ⊤ := lt_of_le_of_lt (steinberg_lintegral_upper μ v w) ENNReal.ofReal_lt_top
    have hle_delta : ∀ δ : ℝ, 0 < δ →
        c * ‖v‖ ^ 2 * ‖w‖ ^ 2 ≤ (1 + δ) * I_v.toReal := by
      intro δ hδ
      have h1d : 0 ≤ 1 + δ := by linarith
      have h1di : 0 ≤ 1 + δ⁻¹ := by positivity
      have hseq_ineq : ∀ n : ℕ,
          c * ‖seq n‖ ^ 2 * ‖w‖ ^ 2 ≤
            (1 + δ) * I_v.toReal + (1 + δ⁻¹) * (c * ‖seq n - v‖ ^ 2 * ‖w‖ ^ 2) := by
        intro n
        have h1 : ENNReal.ofReal (c * ‖seq n‖ ^ 2 * ‖w‖ ^ 2) ≤
            ENNReal.ofReal (1 + δ) * I_v +
              ENNReal.ofReal (1 + δ⁻¹) * ENNReal.ofReal (c * ‖seq n - v‖ ^ 2 * ‖w‖ ^ 2) := by
          rw [← steinberg_lintegral_span μ (seq n) (hseq_mem n) w]
          exact steinberg_lintegral_young μ (seq n) v w hδ
        rw [← ENNReal.ofReal_toReal hIv_lt_top.ne, ← ENNReal.ofReal_mul h1d,
          ← ENNReal.ofReal_mul h1di, ← ENNReal.ofReal_add (by positivity) (by positivity)] at h1
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
      have hL_tend : Filter.Tendsto (fun n : ℕ => c * ‖seq n‖ ^ 2 * ‖w‖ ^ 2) Filter.atTop
          (nhds (c * ‖v‖ ^ 2 * ‖w‖ ^ 2)) :=
        (((continuous_const.mul (continuous_norm.pow 2)).mul continuous_const).tendsto v).comp hseq_tend
      have hR_tend : Filter.Tendsto
          (fun n : ℕ => (1 + δ) * I_v.toReal + (1 + δ⁻¹) * (c * ‖seq n - v‖ ^ 2 * ‖w‖ ^ 2))
          Filter.atTop (nhds ((1 + δ) * I_v.toReal)) := by
        have hsub : Filter.Tendsto (fun n : ℕ => seq n - v) Filter.atTop (nhds (0 : SteinbergSpace p)) := by
          simpa using hseq_tend.sub (tendsto_const_nhds (x := v))
        have h0 : Filter.Tendsto
            (fun n : ℕ => (1 + δ) * I_v.toReal + (1 + δ⁻¹) * (c * ‖seq n - v‖ ^ 2 * ‖w‖ ^ 2))
            Filter.atTop
            (nhds ((1 + δ) * I_v.toReal + (1 + δ⁻¹) * (c * ‖(0 : SteinbergSpace p)‖ ^ 2 * ‖w‖ ^ 2))) :=
          ((continuous_const.add (continuous_const.mul
            ((continuous_const.mul (continuous_norm.pow 2)).mul continuous_const))).tendsto 0).comp hsub
        simpa using h0
      exact le_of_tendsto_of_tendsto hL_tend hR_tend (Filter.Eventually.of_forall hseq_ineq)
    have hreal_le : c * ‖v‖ ^ 2 * ‖w‖ ^ 2 ≤ I_v.toReal := by
      by_contra hlt
      push Not at hlt
      have hgap : 0 < c * ‖v‖ ^ 2 * ‖w‖ ^ 2 - I_v.toReal := sub_pos.mpr hlt
      by_cases hIv0 : I_v.toReal = 0
      · have := hle_delta 1 zero_lt_one; rw [hIv0] at this; linarith
      · have hIv_pos : 0 < I_v.toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hIv0)
        let δ := (c * ‖v‖ ^ 2 * ‖w‖ ^ 2 - I_v.toReal) / (2 * I_v.toReal)
        have hδ : 0 < δ := by positivity
        have h1 := hle_delta δ hδ
        have h2 : (1 + δ) * I_v.toReal = I_v.toReal + (c * ‖v‖ ^ 2 * ‖w‖ ^ 2 - I_v.toReal) / 2 := by
          dsimp only [δ]; field_simp [hIv_pos.ne']
        linarith
    calc
      ENNReal.ofReal (c * ‖v‖ ^ 2 * ‖w‖ ^ 2) ≤ ENNReal.ofReal I_v.toReal :=
        ENNReal.ofReal_le_ofReal hreal_le
      _ = I_v := ENNReal.ofReal_toReal hIv_lt_top.ne
  exact le_antisymm (steinberg_lintegral_upper μ v w) hlower

private lemma hasFormalDegree_unique {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) (π : PGL2 p →* unitary (H →L[ℂ] H)) {d₁ d₂ : ℝ}
    (h₁ : HasFormalDegree μ π d₁) (h₂ : HasFormalDegree μ π d₂) :
    d₁ = d₂ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hnv : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have heq : ENNReal.ofReal (‖v‖ ^ 2 * ‖v‖ ^ 2 / d₁) = ENNReal.ofReal (‖v‖ ^ 2 * ‖v‖ ^ 2 / d₂) :=
    (h₁.2 v v).symm.trans (h₂.2 v v)
  have hdiv : ‖v‖ ^ 2 * ‖v‖ ^ 2 / d₁ = ‖v‖ ^ 2 * ‖v‖ ^ 2 / d₂ :=
    (ENNReal.ofReal_eq_ofReal_iff (div_nonneg (mul_nonneg hnv.le hnv.le) h₁.1.le)
      (div_nonneg (mul_nonneg hnv.le hnv.le) h₂.1.le)).mp heq
  have hnum : ‖v‖ ^ 2 * ‖v‖ ^ 2 ≠ 0 := (mul_pos hnv hnv).ne'
  have hinv : d₁⁻¹ = d₂⁻¹ := by
    apply mul_left_cancel₀ hnum
    simpa [div_eq_mul_inv] using hdiv
  exact inv_injective hinv

private lemma steinberg_hasFormalDegree_one_iff [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] :
    HasFormalDegree μ (SteinbergRep p) 1 ↔
      μ (PGL2Int p : Set (PGL2 p)) = ENNReal.ofReal (((p : ℝ) - 1) / 2) := by
  have : Nontrivial (SteinbergSpace p) := ⟨f₀ p, 0, f₀_ne_zero⟩
  have hfd := steinberg_hasFormalDegree μ
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr one_lt_p_real
  have hKpos : (0 : ℝ) < (μ (PGL2Int p : Set (PGL2 p))).toReal := haar_K_toReal_pos μ
  constructor
  · intro h1
    have hd : ((p : ℝ) - 1) / (2 * (μ (PGL2Int p : Set (PGL2 p))).toReal) = 1 :=
      hasFormalDegree_unique μ (SteinbergRep p) hfd h1
    have htoReal : (μ (PGL2Int p : Set (PGL2 p))).toReal = ((p : ℝ) - 1) / 2 := by
      have : (p : ℝ) - 1 = 2 * (μ (PGL2Int p : Set (PGL2 p))).toReal := by
        rwa [div_eq_one_iff_eq (by positivity)] at hd
      linarith
    rw [← ENNReal.ofReal_toReal (haar_K_lt_top μ).ne, htoReal]
  · intro hK
    have htoReal : (μ (PGL2Int p : Set (PGL2 p))).toReal = ((p : ℝ) - 1) / 2 := by
      rw [hK, ENNReal.toReal_ofReal (by positivity)]
    have hd : ((p : ℝ) - 1) / (2 * (μ (PGL2Int p : Set (PGL2 p))).toReal) = 1 := by
      rw [htoReal]; field_simp [hpm1.ne']
    rwa [hd] at hfd

end Section3_SteinbergRepresentation

section Section4_LatticeIharaCovolume

open scoped Classical

variable {p : ℕ} [Fact p.Prime]

-- 4.1: Free action of a torsion-free discrete cocompact lattice on BTVertex p,
-- finiteness of DoubleCosets p Γ, and exact covolume formula
private lemma lattice_isClosed {Γ : Subgroup (PGL2 p)} (hΓ : IsTorsionFreeLattice p Γ) :
    IsClosed (Γ : Set (PGL2 p)) := by
  have : DiscreteTopology Γ := hΓ.1
  exact Subgroup.isClosed_of_discrete

private lemma lattice_inter_compact_subgroup_eq_one {Γ H : Subgroup (PGL2 p)}
    (hΓ : IsTorsionFreeLattice p Γ) (hH : IsCompact (H : Set (PGL2 p)))
    {γ : PGL2 p} (hγΓ : γ ∈ Γ) (hγH : γ ∈ H) : γ = 1 := by
  have hcl : IsClosed (Γ : Set (PGL2 p)) := lattice_isClosed hΓ
  have hcomp : IsCompact ((Γ : Set (PGL2 p)) ∩ (H : Set (PGL2 p))) := hH.inter_left hcl
  -- Each point x ∈ Γ has an open neighborhood U x in PGL2 p with U x ∩ Γ = {x}
  have hdisc : DiscreteTopology Γ := hΓ.1
  have hex_open : ∀ x : Γ, ∃ U : Set (PGL2 p), IsOpen U ∧
      ((Subtype.val : Γ → PGL2 p) ⁻¹' U) = ({x} : Set Γ) := by
    intro x
    have hopen : IsOpen ({x} : Set Γ) := isOpen_discrete {x}
    rwa [isOpen_induced_iff] at hopen
  choose U hU_open hU_pre using hex_open
  have hcov : ((Γ : Set (PGL2 p)) ∩ (H : Set (PGL2 p))) ⊆ ⋃ x : Γ, U x := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨y, hy.1⟩, ?_⟩
    have : (⟨y, hy.1⟩ : Γ) ∈ (Subtype.val : Γ → PGL2 p) ⁻¹' U ⟨y, hy.1⟩ := by
      rw [hU_pre]; rfl
    exact this
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover U hU_open hcov
  have hsub_fin : ((Γ : Set (PGL2 p)) ∩ (H : Set (PGL2 p))) ⊆
      ((s.image (Subtype.val : Γ → PGL2 p)) : Set (PGL2 p)) := by
    intro y hy
    have hyU := hs hy
    simp only [Set.mem_iUnion] at hyU
    obtain ⟨x, hx, hyUx⟩ := hyU
    have hxeq : (⟨y, hy.1⟩ : Γ) = x := by
      have : (⟨y, hy.1⟩ : Γ) ∈ (Subtype.val : Γ → PGL2 p) ⁻¹' U x := hyUx
      rw [hU_pre x] at this
      exact this
    have hyx : y = x.1 := congrArg Subtype.val hxeq
    rw [Finset.coe_image]
    exact ⟨x, hx, hyx.symm⟩
  let IHSet : Set (PGL2 p) := (Γ : Set (PGL2 p)) ∩ (H : Set (PGL2 p))
  have hfin : Set.Finite IHSet := (Finset.finite_toSet _).subset hsub_fin
  have : Finite IHSet := hfin.to_subtype
  let f : ℕ → IHSet :=
    fun n => ⟨γ ^ n, ⟨Γ.pow_mem hγΓ n, H.pow_mem hγH n⟩⟩
  obtain ⟨a, b, hab, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hpow : γ ^ a = γ ^ b := congrArg Subtype.val hfeq
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hfeq.symm hpow.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  have hpos : 0 < b - a := Nat.sub_pos_of_lt hlt
  have hone : γ ^ (b - a) = 1 := by
    have hba : a + (b - a) = b := Nat.add_sub_of_le hlt.le
    have hmul : γ ^ a * γ ^ (b - a) = γ ^ a * 1 := by
      rw [← pow_add, hba, mul_one, hpow]
    exact mul_left_cancel hmul
  exact hΓ.2.2 γ hγΓ (b - a) hpos hone

private lemma lattice_free_on_vertices {Γ : Subgroup (PGL2 p)} (hΓ : IsTorsionFreeLattice p Γ)
    {γ : PGL2 p} (hγ : γ ∈ Γ) {v : BTVertex p} (hv : γ • v = v) : γ = 1 := by
  obtain ⟨g, rfl⟩ := Quotient.exists_rep v
  have hmem : g⁻¹ * γ * g ∈ PGL2Int p := by
    have hq : ((γ * g : PGL2 p) : BTVertex p) = (g : BTVertex p) := hv
    rw [QuotientGroup.eq] at hq
    have : g⁻¹ * γ * g = ((γ * g)⁻¹ * g)⁻¹ := by group
    rw [this]
    exact (PGL2Int p).inv_mem hq
  let H : Subgroup (PGL2 p) := Subgroup.map (MulAut.conj g).toMonoidHom (PGL2Int p)
  have hH_comp : IsCompact (H : Set (PGL2 p)) := by
    have hset : (H : Set (PGL2 p)) = (fun x : PGL2 p => g * x * g⁻¹) '' (PGL2Int p : Set (PGL2 p)) := by
      ext y; simp [H, MulAut.conj_apply]
    rw [hset]
    exact isCompact_PGL2Int.image (by fun_prop)
  have hγH : γ ∈ H := by
    refine ⟨g⁻¹ * γ * g, hmem, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]
  exact lattice_inter_compact_subgroup_eq_one hΓ hH_comp hγ hγH

private lemma lattice_no_edge_inversion {Γ : Subgroup (PGL2 p)} (hΓ : IsTorsionFreeLattice p Γ)
    {γ : PGL2 p} (hγ : γ ∈ Γ) {u v : BTVertex p} (hadj : btAdj p u v)
    (h1 : γ • u = v) (h2 : γ • v = u) : False := by
  have hsq_fix : (γ ^ 2) • u = u := by
    rw [pow_two, mul_smul, h1, h2]
  have hsq_one : γ ^ 2 = 1 := lattice_free_on_vertices hΓ (Γ.pow_mem hγ 2) hsq_fix
  have hγ1 : γ = 1 := hΓ.2.2 γ hγ 2 (by norm_num) hsq_one
  rw [hγ1, one_smul] at h1
  rw [h1] at hadj
  exact btAdj_irrefl v hadj

private lemma lattice_countable {Γ : Subgroup (PGL2 p)} (hΓ : IsTorsionFreeLattice p Γ) :
    Countable Γ := by
  have hinj : Function.Injective (fun γ : Γ => (γ : PGL2 p) • v₀ p) := by
    intro γ₁ γ₂ h
    apply Subtype.ext
    have hfix : ((γ₂⁻¹ * γ₁ : Γ) : PGL2 p) • v₀ p = v₀ p := by
      show ((γ₂ : PGL2 p)⁻¹ * (γ₁ : PGL2 p)) • v₀ p = v₀ p
      dsimp only at h
      rw [mul_smul, h, inv_smul_smul]
    have h1 : (γ₂ : PGL2 p)⁻¹ * (γ₁ : PGL2 p) = 1 :=
      lattice_free_on_vertices hΓ (Γ.mul_mem (Γ.inv_mem γ₂.2) γ₁.2) hfix
    exact inv_mul_eq_one.mp h1 |>.symm
  exact hinj.countable

private lemma finite_doubleCosets {Γ : Subgroup (PGL2 p)} (hΓ : IsTorsionFreeLattice p Γ) :
    Finite (DoubleCosets p Γ) := by
  have : CompactSpace (MulAction.orbitRel.Quotient Γ (PGL2 p)) := hΓ.2.1
  let π : MulAction.orbitRel.Quotient Γ (PGL2 p) → DoubleCosets p Γ :=
    Quotient.lift (fun g : PGL2 p => Quotient.mk (MulAction.orbitRel Γ (BTVertex p)) (g : BTVertex p))
      (by
        intro g₁ g₂ h
        rcases h with ⟨γ, rfl⟩
        exact Quotient.sound ⟨γ, rfl⟩)
  have hπ_surj : Function.Surjective π := by
    intro x
    obtain ⟨v, rfl⟩ := Quotient.exists_rep x
    obtain ⟨g, rfl⟩ := Quotient.exists_rep v
    exact ⟨Quotient.mk (MulAction.orbitRel Γ (PGL2 p)) g, rfl⟩
  let U : DoubleCosets p Γ → Set (MulAction.orbitRel.Quotient Γ (PGL2 p)) :=
    fun x => π ⁻¹' {x}
  have hU_open : ∀ x : DoubleCosets p Γ, IsOpen (U x) := by
    intro x
    rw [isOpen_coinduced]
    obtain ⟨v, rfl⟩ := Quotient.exists_rep x
    obtain ⟨g₀, rfl⟩ := Quotient.exists_rep v
    have hpre : (Quotient.mk (MulAction.orbitRel Γ (PGL2 p))) ⁻¹'
        (U (Quotient.mk (MulAction.orbitRel Γ (BTVertex p)) (g₀ : BTVertex p))) =
        ⋃ γ : Γ, (fun k : PGL2 p => (γ : PGL2 p) * g₀ * k) '' (PGL2Int p : Set (PGL2 p)) := by
      ext g
      simp only [Set.mem_preimage, U, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_image]
      constructor
      · intro h
        have hrel : (MulAction.orbitRel Γ (BTVertex p)).r (g : BTVertex p) (g₀ : BTVertex p) :=
          Quotient.exact h
        rcases hrel with ⟨γ, hγ⟩
        have hq : (((γ : PGL2 p) * g₀ : PGL2 p) : BTVertex p) = (g : BTVertex p) := hγ
        have hmem : ((γ : PGL2 p) * g₀)⁻¹ * g ∈ PGL2Int p := by
          rw [← QuotientGroup.eq]; exact hq
        refine ⟨γ, ((γ : PGL2 p) * g₀)⁻¹ * g, hmem, ?_⟩
        group
      · rintro ⟨γ, k, hk, rfl⟩
        apply Quotient.sound
        refine ⟨γ, ?_⟩
        change (((γ : PGL2 p) * g₀ : PGL2 p) : BTVertex p) = (((γ : PGL2 p) * g₀ * k : PGL2 p) : BTVertex p)
        rw [QuotientGroup.eq]
        simpa [mul_assoc] using hk
    change IsOpen ((Quotient.mk (MulAction.orbitRel Γ (PGL2 p))) ⁻¹'
        (U (Quotient.mk (MulAction.orbitRel Γ (BTVertex p)) (g₀ : BTVertex p))))
    rw [hpre]
    refine isOpen_iUnion fun γ => ?_
    have hmul : (fun k : PGL2 p => (γ : PGL2 p) * g₀ * k) =
        ⇑(Homeomorph.mulLeft ((γ : PGL2 p) * g₀)) := rfl
    rw [hmul]
    exact (Homeomorph.mulLeft ((γ : PGL2 p) * g₀)).isOpenMap _ isOpen_PGL2Int
  have hcov : (Set.univ : Set (MulAction.orbitRel.Quotient Γ (PGL2 p))) ⊆ ⋃ x, U x := by
    intro q _; exact Set.mem_iUnion.mpr ⟨π q, rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hcov
  have hall : ∀ x : DoubleCosets p Γ, x ∈ s := by
    intro x
    obtain ⟨q, hq⟩ := hπ_surj x
    have hqu : q ∈ ⋃ i ∈ s, U i := hs (Set.mem_univ q)
    simp only [Set.mem_iUnion, U, Set.mem_preimage, Set.mem_singleton_iff] at hqu
    obtain ⟨i, his, hqi⟩ := hqu
    rw [← hq, hqi]; exact his
  exact @Finite.of_fintype _ ⟨s, hall⟩

private lemma card_doubleCosets_pos {Γ : Subgroup (PGL2 p)} (hΓ : IsTorsionFreeLattice p Γ) :
    0 < Nat.card (DoubleCosets p Γ) := by
  have : Finite (DoubleCosets p Γ) := finite_doubleCosets hΓ
  have : Nonempty (DoubleCosets p Γ) :=
    ⟨Quotient.mk (MulAction.orbitRel Γ (BTVertex p)) (v₀ p)⟩
  exact Nat.card_pos

private lemma covolume_eq_card_mul_K [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    {Γ : Subgroup (PGL2 p)} (hΓ : IsTorsionFreeLattice p Γ)
    (ν : Measure (PGL2 p)) [ν.IsHaarMeasure] :
    MeasureTheory.covolume Γ (PGL2 p) ν =
      (Nat.card (DoubleCosets p Γ) : ℝ≥0∞) * ν (PGL2Int p : Set (PGL2 p)) := by
  have hfin : Finite (DoubleCosets p Γ) := finite_doubleCosets hΓ
  let : Fintype (DoubleCosets p Γ) := Fintype.ofFinite _
  have : Countable Γ := lattice_countable hΓ
  have : MeasurableConstSMul Γ (PGL2 p) :=
    ⟨fun γ => (continuous_const.mul continuous_id : Continuous (fun g : PGL2 p => (γ : PGL2 p) * g)).measurable⟩
  have : SMulInvariantMeasure Γ (PGL2 p) ν :=
    ⟨fun γ s _ => MeasureTheory.measure_preimage_mul ν (γ : PGL2 p) s⟩
  -- Pick a representative rep x ∈ PGL2 p for each double coset x ∈ DoubleCosets p Γ
  have hrep_ex : ∀ x : DoubleCosets p Γ, ∃ g : PGL2 p,
      Quotient.mk (MulAction.orbitRel Γ (BTVertex p)) (g : BTVertex p) = x := by
    intro x
    obtain ⟨v, rfl⟩ := Quotient.exists_rep x
    obtain ⟨g, rfl⟩ := Quotient.exists_rep v
    exact ⟨g, rfl⟩
  choose rep hrep using hrep_ex
  let cell : DoubleCosets p Γ → Set (PGL2 p) :=
    fun x => (fun k : PGL2 p => rep x * k) '' (PGL2Int p : Set (PGL2 p))
  let 𝓕 : Set (PGL2 p) := ⋃ x : DoubleCosets p Γ, cell x
  have hcell_open : ∀ x, IsOpen (cell x) := fun x =>
    (Homeomorph.mulLeft (rep x)).isOpenMap _ isOpen_PGL2Int
  have h𝓕_meas : NullMeasurableSet 𝓕 ν :=
    (isOpen_iUnion hcell_open).measurableSet.nullMeasurableSet
  have hfund : MeasureTheory.IsFundamentalDomain Γ 𝓕 ν := by
    refine MeasureTheory.IsFundamentalDomain.mk' h𝓕_meas ?_
    intro g
    let x : DoubleCosets p Γ := Quotient.mk (MulAction.orbitRel Γ (BTVertex p)) (g : BTVertex p)
    have hrel : (MulAction.orbitRel Γ (BTVertex p)).r (g : BTVertex p) (rep x : BTVertex p) :=
      Quotient.exact (hrep x).symm
    rcases hrel with ⟨γ, hγ⟩
    have hγ_inv : ((γ⁻¹ : Γ) : PGL2 p) • (g : BTVertex p) = (rep x : BTVertex p) := by
      have h1 : (γ : PGL2 p) • (rep x : BTVertex p) = (g : BTVertex p) := hγ
      show (γ : PGL2 p)⁻¹ • (g : BTVertex p) = (rep x : BTVertex p)
      rw [← h1, inv_smul_smul]
    refine ⟨γ⁻¹, ?_, ?_⟩
    · refine Set.mem_iUnion.mpr ⟨x, ?_⟩
      have hmem : (rep x)⁻¹ * (((γ⁻¹ : Γ) : PGL2 p) * g) ∈ PGL2Int p := by
        have hq : ((rep x : PGL2 p) : BTVertex p) = ((((γ⁻¹ : Γ) : PGL2 p) * g : PGL2 p) : BTVertex p) :=
          hγ_inv.symm
        rwa [QuotientGroup.eq] at hq
      exact ⟨(rep x)⁻¹ * (((γ⁻¹ : Γ) : PGL2 p) * g), hmem, by
        show rep x * ((rep x)⁻¹ * (((γ⁻¹ : Γ) : PGL2 p) * g)) = ((γ⁻¹ : Γ) : PGL2 p) * g
        group⟩
    · intro γ' hγ'
      simp only [𝓕, Set.mem_iUnion, cell, Set.mem_image] at hγ'
      obtain ⟨x', k, hk, hmul⟩ := hγ'
      have hmul' : rep x' * k = (γ' : PGL2 p) * g := hmul
      have hv1 : (((γ' : PGL2 p) * g : PGL2 p) : BTVertex p) = (rep x' : BTVertex p) := by
        rw [← hmul', QuotientGroup.eq]
        simpa [mul_assoc] using (PGL2Int p).inv_mem hk
      have hx' : x' = x := by
        rw [← hrep x']
        exact Quotient.sound ⟨γ', hv1⟩
      subst hx'
      have hsame : (γ' : PGL2 p) • (g : BTVertex p) = ((γ⁻¹ : Γ) : PGL2 p) • (g : BTVertex p) :=
        hv1.trans hγ_inv.symm
      apply Subtype.ext
      have hfix : ((((γ⁻¹ : Γ) : PGL2 p))⁻¹ * (γ' : PGL2 p)) • (g : BTVertex p) = (g : BTVertex p) := by
        rw [mul_smul, hsame, inv_smul_smul]
      have hone : (((γ⁻¹ : Γ) : PGL2 p))⁻¹ * (γ' : PGL2 p) = 1 :=
        lattice_free_on_vertices hΓ (Γ.mul_mem (Γ.inv_mem (Γ.inv_mem γ.2)) γ'.2) hfix
      exact (inv_mul_eq_one.mp hone).symm
  rw [hfund.covolume_eq_volume ν]
  have hdisj : Pairwise (Function.onFun Disjoint cell) := by
    intro x₁ x₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro g ⟨k₁, hk₁, h1⟩ ⟨k₂, hk₂, h2⟩
    have hv : (rep x₁ : BTVertex p) = (rep x₂ : BTVertex p) := by
      have ha : (rep x₁ : BTVertex p) = (g : BTVertex p) := by
        rw [← h1, QuotientGroup.eq]; simpa [mul_assoc] using hk₁
      have hb : (rep x₂ : BTVertex p) = (g : BTVertex p) := by
        rw [← h2, QuotientGroup.eq]; simpa [mul_assoc] using hk₂
      exact ha.trans hb.symm
    have hx : x₁ = x₂ := by
      rw [← hrep x₁, ← hrep x₂, hv]
    exact hne hx
  have hcell_vol : ∀ x : DoubleCosets p Γ, ν (cell x) = ν (PGL2Int p : Set (PGL2 p)) := by
    intro x
    have hpre : cell x = (fun y : PGL2 p => (rep x)⁻¹ * y) ⁻¹' (PGL2Int p : Set (PGL2 p)) := by
      ext y
      simp only [cell, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨k, hk, rfl⟩; simpa [mul_assoc] using hk
      · intro hy; exact ⟨(rep x)⁻¹ * y, hy, by group⟩
    rw [hpre]
    exact MeasureTheory.measure_preimage_mul ν (rep x)⁻¹ (PGL2Int p : Set (PGL2 p))
  rw [MeasureTheory.measure_iUnion hdisj (fun x => (hcell_open x).measurableSet), tsum_fintype]
  simp_rw [hcell_vol]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

-- 4.2: Ihara's theorem: Γ ≃* FreeGroup (Fin n) with n = (p - 1) / 2 * h + 1
-- Graph automorphism of btGraph p given by left multiplication by g : PGL2 p
private noncomputable def btGraphIso (g : PGL2 p) : btGraph p ≃g btGraph p where
  toFun := (g • ·)
  invFun := (g⁻¹ • ·)
  left_inv := inv_smul_smul g
  right_inv := smul_inv_smul g
  map_rel_iff' := by
    intro u v
    exact btAdj_smul_iff g u v

private noncomputable def btTreePath (u v : BTVertex p) : (btGraph p).Walk u v :=
  (btGraph_isTree (p := p)).existsUnique_path u v |>.choose

private lemma btTreePath_isPath (u v : BTVertex p) : (btTreePath u v).IsPath :=
  (btGraph_isTree (p := p)).existsUnique_path u v |>.choose_spec.1

private lemma btTreePath_unique {u v : BTVertex p} {w : (btGraph p).Walk u v} (hw : w.IsPath) :
    w = btTreePath u v :=
  (btGraph_isTree (p := p)).existsUnique_path u v |>.choose_spec.2 w hw

private lemma btTreePath_smul (g : PGL2 p) (u v : BTVertex p) :
    btTreePath (g • u) (g • v) = (btTreePath u v).map (btGraphIso g).toHom := by
  symm
  apply btTreePath_unique
  exact (btTreePath_isPath u v).map (btGraphIso g).injective

private lemma mem_support_btTreePath_smul (g : PGL2 p) (u v x : BTVertex p) :
    (g • x) ∈ (btTreePath (g • u) (g • v)).support ↔ x ∈ (btTreePath u v).support := by
  have hsupp : (btTreePath (g • u) (g • v)).support =
      (btTreePath u v).support.map (g • ·) := by
    have h1 := congrArg SimpleGraph.Walk.support (btTreePath_smul g u v)
    exact h1.trans (SimpleGraph.Walk.support_map (btGraphIso g).toHom (btTreePath u v))
  rw [hsupp, List.mem_map]
  constructor
  · rintro ⟨y, hy, hgy⟩
    have : y = x := MulAction.injective g hgy
    rwa [← this]
  · intro hx
    exact ⟨x, hx, rfl⟩

-- Good connected injective subtree of btGraph p
private def IsGoodSubtree (Γ : Subgroup (PGL2 p)) (S : Finset (BTVertex p)) : Prop :=
  S.Nonempty ∧
  ((btGraph p).induce (S : Set (BTVertex p))).Connected ∧
  Set.InjOn (Quotient.mk (MulAction.orbitRel Γ (BTVertex p))) (S : Set (BTVertex p))

private lemma exists_maximal_goodSubtree {Γ : Subgroup (PGL2 p)} (hΓ : IsTorsionFreeLattice p Γ) :
    ∃ S : Finset (BTVertex p),
      IsGoodSubtree Γ S ∧
      S.card = Nat.card (DoubleCosets p Γ) ∧
      ∀ x : DoubleCosets p Γ, ∃ s ∈ S,
        Quotient.mk (MulAction.orbitRel Γ (BTVertex p)) s = x := by
  have hfin : Finite (DoubleCosets p Γ) := finite_doubleCosets hΓ
  let : Fintype (DoubleCosets p Γ) := Fintype.ofFinite _
  let q : BTVertex p → DoubleCosets p Γ := Quotient.mk (MulAction.orbitRel Γ (BTVertex p))
  let h : ℕ := Nat.card (DoubleCosets p Γ)
  have hgood_bound : ∀ S : Finset (BTVertex p), IsGoodSubtree Γ S → S.card ≤ h := by
    intro S hS
    have h1 : S.card ≤ (Finset.univ : Finset (DoubleCosets p Γ)).card :=
      Finset.card_le_card_of_injOn q (fun _ _ => Finset.mem_univ _) hS.2.2
    simpa [h, Nat.card_eq_fintype_card] using h1
  have hex_good : ∃ S : Finset (BTVertex p), IsGoodSubtree Γ S := by
    refine ⟨{v₀ p}, Finset.singleton_nonempty _, ?_, ?_⟩
    · have : Nonempty (({v₀ p} : Finset (BTVertex p)) : Set (BTVertex p)) :=
        ⟨⟨v₀ p, Finset.mem_coe.mpr (Finset.mem_singleton_self _)⟩⟩
      refine SimpleGraph.Connected.mk ?_
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      have hab : a = b := by
        rw [Finset.mem_coe, Finset.mem_singleton] at ha hb; rw [ha, hb]
      subst hab
      exact SimpleGraph.Reachable.refl _
    · intro a ha b hb _
      rw [Finset.mem_coe, Finset.mem_singleton] at ha hb; rw [ha, hb]
  -- Pick maximum cardinality k ≤ h among good subtrees
  let P : ℕ → Prop := fun k => ∃ S : Finset (BTVertex p), IsGoodSubtree Γ S ∧ S.card = k
  let k_max : ℕ := Nat.findGreatest P h
  have hk_ex : P k_max := by
    obtain ⟨S₀, hS₀⟩ := hex_good
    have hle : S₀.card ≤ h := hgood_bound S₀ hS₀
    have hpos : 0 < S₀.card := hS₀.1.card_pos
    have hspec := Nat.findGreatest_spec (P := P) (m := S₀.card) (n := h) hle ⟨S₀, hS₀, rfl⟩
    exact hspec
  obtain ⟨S, hS_good, hS_card⟩ := hk_ex
  have hS_max : ∀ S' : Finset (BTVertex p), IsGoodSubtree Γ S' → S'.card ≤ S.card := by
    intro S' hS'
    rw [hS_card]
    exact Nat.le_findGreatest (hgood_bound S' hS') ⟨S', hS', rfl⟩
  -- Prove q is surjective from S onto DoubleCosets p Γ
  have hsurj : ∀ x : DoubleCosets p Γ, ∃ s ∈ S, q s = x := by
    intro x
    by_contra hnot
    push Not at hnot
    obtain ⟨v, rfl⟩ := Quotient.exists_rep x
    obtain ⟨s₀, hs₀⟩ := hS_good.1
    obtain ⟨w⟩ := btGraph_connected (p := p) s₀ v
    -- Walk induction: find adjacent x₁, y₁ along w with q x₁ ∈ q '' S and q y₁ ∉ q '' S
    have hex_edge : ∀ {a b : BTVertex p}, (btGraph p).Walk a b →
        (∃ s ∈ S, q s = q a) → (∀ s ∈ S, q s ≠ q b) →
        ∃ u₁ u₂ : BTVertex p, btAdj p u₁ u₂ ∧ (∃ s ∈ S, q s = q u₁) ∧ (∀ s ∈ S, q s ≠ q u₂) := by
      intro a b w_ab
      induction w_ab with
      | nil =>
        intro ha hb
        obtain ⟨s, hs, hqs⟩ := ha
        exact absurd hqs (hb s hs)
      | @cons a₁ a₂ b₁ hadj w_rest ih =>
        intro ha₁ hb₁
        by_cases ha₂ : ∃ s ∈ S, q s = q a₂
        · exact ih ha₂ hb₁
        · push Not at ha₂
          exact ⟨a₁, a₂, hadj, ha₁, ha₂⟩
    obtain ⟨u₁, u₂, hadj, ⟨s, hsS, hqs⟩, hu₂_not⟩ :=
      hex_edge w ⟨s₀, hs₀, rfl⟩ hnot
    have hrel : (MulAction.orbitRel Γ (BTVertex p)).r u₁ s := Quotient.exact hqs.symm
    rcases hrel with ⟨γ, hγ⟩
    have hγs : (γ : PGL2 p) • s = u₁ := hγ
    let y' : BTVertex p := ((γ⁻¹ : Γ) : PGL2 p) • u₂
    have hadj_sy' : btAdj p s y' := by
      have h1 := (btAdj_smul_iff ((γ⁻¹ : Γ) : PGL2 p) u₁ u₂).mpr hadj
      have h2 : ((γ⁻¹ : Γ) : PGL2 p) • u₁ = s := by
        show (γ : PGL2 p)⁻¹ • u₁ = s
        rw [← hγs, inv_smul_smul]
      rwa [h2] at h1
    have hqy'_not : ∀ t ∈ S, q t ≠ q y' := by
      intro t ht heq
      have hqy' : q y' = q u₂ := Quotient.sound ⟨γ⁻¹, rfl⟩
      exact hu₂_not t ht (heq.trans hqy')
    have hy'_notS : y' ∉ S := fun hy'S => hqy'_not y' hy'S rfl
    let S' : Finset (BTVertex p) := insert y' S
    have hS'_good : IsGoodSubtree Γ S' := by
      refine ⟨⟨y', Finset.mem_insert_self _ _⟩, ?_, ?_⟩
      · refine SimpleGraph.Connected.mk ?_
        have hreach_s : ∀ a : (S' : Set (BTVertex p)),
            ((btGraph p).induce (S' : Set (BTVertex p))).Reachable a
              ⟨s, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hsS)⟩ := by
          rintro ⟨a, ha⟩
          rw [Finset.mem_coe, Finset.mem_insert] at ha
          rcases ha with rfl | haS
          · exact SimpleGraph.Adj.reachable (show btAdj p y' s from btAdj_symm hadj_sy')
          · obtain ⟨w_as⟩ := hS_good.2.1 ⟨a, Finset.mem_coe.mpr haS⟩ ⟨s, Finset.mem_coe.mpr hsS⟩
            let incl : ((btGraph p).induce (S : Set (BTVertex p))) →g
                ((btGraph p).induce (S' : Set (BTVertex p))) :=
              ⟨fun z => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp z.2))⟩,
               fun h => h⟩
            exact ⟨w_as.map incl⟩
        intro a b
        exact (hreach_s a).trans (hreach_s b).symm
      · intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_insert] at ha hb
        rcases ha with rfl | haS <;> rcases hb with rfl | hbS
        · rfl
        · exact absurd hab.symm (hqy'_not b hbS)
        · exact absurd hab (hqy'_not a haS)
        · exact hS_good.2.2 haS hbS hab
    have hle := hS_max S' hS'_good
    rw [Finset.card_insert_of_notMem hy'_notS] at hle
    omega
  have hcard_eq : S.card = h := by
    apply le_antisymm (hgood_bound S hS_good)
    have hle : (Finset.univ : Finset (DoubleCosets p Γ)).card ≤ S.card := by
      rw [← Finset.card_image_of_injOn hS_good.2.2]
      refine Finset.card_le_card ?_
      intro x _
      obtain ⟨s, hs, hqs⟩ := hsurj x
      exact Finset.mem_image.mpr ⟨s, hs, hqs⟩
    simpa [h, Nat.card_eq_fintype_card] using hle
  exact ⟨S, hS_good, hcard_eq, hsurj⟩

-- Counting boundary directed edges of a finite connected subtree S of btGraph p
private lemma card_boundaryEdges (S : Finset (BTVertex p))
    (hconn : ((btGraph p).induce (S : Set (BTVertex p))).Connected) :
    let B := { e : BTOrientedEdge p // e.1.1 ∈ S ∧ e.1.2 ∉ S }
    Finite B ∧ Nat.card B = (p - 1) * S.card + 2 := by
  let T_S := (btGraph p).induce (S : Set (BTVertex p))
  have htree : T_S.IsTree := ⟨hconn, (btGraph_isTree (p := p)).isAcyclic.induce _⟩
  let : Fintype (S : Set (BTVertex p)) := Finset.fintypeCoeSort S
  have hS_pos : 1 ≤ S.card := by
    have : Nonempty (S : Set (BTVertex p)) := hconn.nonempty
    obtain ⟨⟨s, hs⟩⟩ := this
    exact Finset.card_pos.mpr ⟨s, hs⟩
  have htree_edges : T_S.edgeFinset.card + 1 = S.card := by
    have h1 := htree.card_edgeFinset
    simpa [Fintype.card_coe] using h1
  have hdeg_sum : (∑ v : (S : Set (BTVertex p)), T_S.degree v) = 2 * T_S.edgeFinset.card :=
    T_S.sum_degrees_eq_twice_card_edges
  -- For each v ∈ S, total neighbors in btGraph p is p + 1, split into inside S (degree in T_S) and outside S
  have hfin_out : ∀ v : (S : Set (BTVertex p)),
      Finite { w : BTVertex p // btAdj p v.1 w ∧ w ∉ S } := fun v => by
    have : Finite { w : BTVertex p // btAdj p v.1 w } := finite_neighbors v.1
    exact Finite.of_injective
      (fun w : { w : BTVertex p // btAdj p v.1 w ∧ w ∉ S } =>
        (⟨w.1, w.2.1⟩ : { w : BTVertex p // btAdj p v.1 w }))
      (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
  have hcard_split : ∀ v : (S : Set (BTVertex p)),
      T_S.degree v + Nat.card { w : BTVertex p // btAdj p v.1 w ∧ w ∉ S } = p + 1 := by
    intro v
    have hfin_nb : Finite { w : BTVertex p // btAdj p v.1 w } := finite_neighbors v.1
    let : Fintype { w : BTVertex p // btAdj p v.1 w } := Fintype.ofFinite _
    have hnb_card : Fintype.card { w : BTVertex p // btAdj p v.1 w } = p + 1 := by
      rw [← Nat.card_eq_fintype_card]; exact card_neighbors v.1
    have hfin_o : Finite { w : BTVertex p // btAdj p v.1 w ∧ w ∉ S } := hfin_out v
    let : Fintype { w : BTVertex p // btAdj p v.1 w ∧ w ∉ S } := Fintype.ofFinite _
    let equivSplit : { w : BTVertex p // btAdj p v.1 w } ≃
        { u : (S : Set (BTVertex p)) // T_S.Adj v u } ⊕
        { w : BTVertex p // btAdj p v.1 w ∧ w ∉ S } :=
      { toFun := fun w =>
          if hw : w.1 ∈ S then Sum.inl ⟨⟨w.1, hw⟩, w.2⟩
          else Sum.inr ⟨w.1, w.2, hw⟩
        invFun := fun s => match s with
          | Sum.inl u => ⟨u.1.1, u.2⟩
          | Sum.inr w => ⟨w.1, w.2.1⟩
        left_inv := fun w => by by_cases hw : w.1 ∈ S <;> simp [hw]
        right_inv := fun s => by
          cases s with
          | inl u =>
            have hu : u.1.1 ∈ S := u.1.2
            simp [hu]
          | inr w =>
            have hw : w.1 ∉ S := w.2.2
            simp [hw] }
    have hsum_card : Fintype.card { w : BTVertex p // btAdj p v.1 w } =
        Fintype.card { u : (S : Set (BTVertex p)) // T_S.Adj v u } +
        Fintype.card { w : BTVertex p // btAdj p v.1 w ∧ w ∉ S } := by
      rw [Fintype.card_congr equivSplit, Fintype.card_sum]
    have hdeg_eq : T_S.degree v = Fintype.card { u : (S : Set (BTVertex p)) // T_S.Adj v u } := by
      rw [← SimpleGraph.card_neighborSet_eq_degree]
      rfl
    rw [hdeg_eq, Nat.card_eq_fintype_card, ← hsum_card, hnb_card]
  -- Bijection between B and Σ v : S, { w // btAdj p v.1 w ∧ w ∉ S }
  let equivB : { e : BTOrientedEdge p // e.1.1 ∈ S ∧ e.1.2 ∉ S } ≃
      Σ v : (S : Set (BTVertex p)), { w : BTVertex p // btAdj p v.1 w ∧ w ∉ S } :=
    { toFun := fun e => ⟨⟨e.1.1.1, e.2.1⟩, ⟨e.1.1.2, e.1.2, e.2.2⟩⟩
      invFun := fun s => ⟨⟨(s.1.1, s.2.1), s.2.2.1⟩, ⟨s.1.2, s.2.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfin_sig : Finite (Σ v : (S : Set (BTVertex p)),
      { w : BTVertex p // btAdj p v.1 w ∧ w ∉ S }) :=
    @Finite.instSigma _ _ _ hfin_out
  have hfin_B : Finite { e : BTOrientedEdge p // e.1.1 ∈ S ∧ e.1.2 ∉ S } :=
    Finite.of_equiv _ equivB.symm
  refine ⟨hfin_B, ?_⟩
  let : ∀ v : (S : Set (BTVertex p)), Fintype { w : BTVertex p // btAdj p v.1 w ∧ w ∉ S } :=
    fun v => @Fintype.ofFinite _ (hfin_out v)
  have hcardB : Nat.card { e : BTOrientedEdge p // e.1.1 ∈ S ∧ e.1.2 ∉ S } =
      ∑ v : (S : Set (BTVertex p)), Nat.card { w : BTVertex p // btAdj p v.1 w ∧ w ∉ S } := by
    rw [Nat.card_congr equivB, Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun v _ => (Nat.card_eq_fintype_card).symm
  have htotal : (∑ v : (S : Set (BTVertex p)), T_S.degree v) +
      (∑ v : (S : Set (BTVertex p)), Nat.card { w : BTVertex p // btAdj p v.1 w ∧ w ∉ S }) =
      (p + 1) * S.card := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hcard_split]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    congr 1
    exact Fintype.card_coe S
  rw [hdeg_sum, ← hcardB] at htotal
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  zify [hp1, hS_pos] at htotal htree_edges ⊢
  linarith

-- Ping-pong and full Ihara isomorphism: Γ ≃* FreeGroup (Fin n)
private lemma ihara_free_group (hp2 : p ≠ 2) {Γ : Subgroup (PGL2 p)}
    (hΓ : IsTorsionFreeLattice p Γ) :
    let h := Nat.card (DoubleCosets p Γ)
    let n := (p - 1) / 2 * h + 1
    2 * (n - 1) = (p - 1) * h ∧ Nonempty (Γ ≃* FreeGroup (Fin n)) := by
  let h : ℕ := Nat.card (DoubleCosets p Γ)
  let n : ℕ := (p - 1) / 2 * h + 1
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have h2dvd : 2 ∣ p - 1 := by
    rcases hp_odd with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  have h2n : 2 * (n - 1) = (p - 1) * h := by
    dsimp only [n]
    rw [Nat.add_sub_cancel, ← mul_assoc, Nat.mul_div_cancel' h2dvd]
  refine ⟨h2n, ?_⟩
  obtain ⟨S, hS_good, hS_card, hS_surj⟩ := exists_maximal_goodSubtree hΓ
  let q : BTVertex p → DoubleCosets p Γ := Quotient.mk (MulAction.orbitRel Γ (BTVertex p))
  -- Every vertex v has a unique representation v = γ • s with γ ∈ Γ and s ∈ S
  have hrep_uniq : ∀ v : BTVertex p, ∃! p_v : Γ × (S : Set (BTVertex p)),
      (p_v.1 : PGL2 p) • p_v.2.1 = v := by
    intro v
    obtain ⟨s, hsS, hqs⟩ := hS_surj (q v)
    have hrel : (MulAction.orbitRel Γ (BTVertex p)).r v s := Quotient.exact hqs.symm
    rcases hrel with ⟨γ, hγ⟩
    have hγs : (γ : PGL2 p) • s = v := hγ
    refine ⟨⟨γ, ⟨s, hsS⟩⟩, hγs, ?_⟩
    rintro ⟨γ', ⟨s', hs'S⟩⟩ hγ'
    dsimp only at hγ'
    have hqeq : q s' = q s := by
      have h1 : q v = q s' := Quotient.sound ⟨γ', hγ'⟩
      exact h1.symm.trans hqs.symm
    have hss' : s' = s := hS_good.2.2 hs'S hsS hqeq
    subst hss'
    have hfix : ((γ : PGL2 p)⁻¹ * (γ' : PGL2 p)) • s' = s' := by
      rw [mul_smul, hγ', ← hγs, inv_smul_smul]
    have h1 : (γ : PGL2 p)⁻¹ * (γ' : PGL2 p) = 1 :=
      lattice_free_on_vertices hΓ (Γ.mul_mem (Γ.inv_mem γ.2) γ'.2) hfix
    have hγγ' : γ' = γ := Subtype.ext (inv_mul_eq_one.mp h1).symm
    subst hγγ'
    rfl
  let repGam : BTVertex p → Γ := fun v => (hrep_uniq v).choose.1
  let repVert : BTVertex p → (S : Set (BTVertex p)) := fun v => (hrep_uniq v).choose.2
  have hrep_spec : ∀ v : BTVertex p, (repGam v : PGL2 p) • (repVert v).1 = v :=
    fun v => (hrep_uniq v).choose_spec.1
  have hrep_eq : ∀ {v : BTVertex p} {γ : Γ} {s : (S : Set (BTVertex p))},
      (γ : PGL2 p) • s.1 = v → repGam v = γ ∧ repVert v = s := by
    intro v γ s hγs
    have hpair : (⟨γ, s⟩ : Γ × (S : Set (BTVertex p))) = (hrep_uniq v).choose :=
      (hrep_uniq v).choose_spec.2 ⟨γ, s⟩ hγs
    exact ⟨(congrArg Prod.fst hpair).symm, (congrArg Prod.snd hpair).symm⟩
  have hrep_memS : ∀ {s : BTVertex p} (hs : s ∈ S), repGam s = 1 ∧ (repVert s).1 = s := by
    intro s hs
    have := hrep_eq (v := s) (γ := 1) (s := ⟨s, hs⟩) (one_smul _ s)
    exact ⟨this.1, congrArg Subtype.val this.2⟩
  have hrepGam_ne_one : ∀ {v : BTVertex p}, v ∉ S → repGam v ≠ 1 := by
    intro v hv h1
    have := hrep_spec v
    rw [h1, Subgroup.coe_one, one_smul] at this
    exact hv (this ▸ (repVert v).2)
  -- Boundary directed edge type B
  let B := { e : BTOrientedEdge p // e.1.1 ∈ S ∧ e.1.2 ∉ S }
  obtain ⟨hfin_B, hcard_B⟩ := card_boundaryEdges S hS_good.2.1
  let : Fintype B := @Fintype.ofFinite B hfin_B
  -- Pairing involution ι : B → B with repGam (ι e).1.2 = (repGam e.1.2)⁻¹
  let gB : B → Γ := fun e => repGam e.1.1.2
  let tB : B → (S : Set (BTVertex p)) := fun e => repVert e.1.1.2
  have hgB_ne : ∀ e : B, gB e ≠ 1 := fun e => hrepGam_ne_one e.2.2
  have hι_mem : ∀ e : B,
      btAdj p (tB e).1 ((((gB e)⁻¹ : Γ) : PGL2 p) • e.1.1.1) ∧
      (tB e).1 ∈ S ∧
      ((((gB e)⁻¹ : Γ) : PGL2 p) • e.1.1.1) ∉ S := by
    intro e
    have hadj : btAdj p (tB e).1 ((((gB e)⁻¹ : Γ) : PGL2 p) • e.1.1.1) := by
      have h1 : btAdj p e.1.1.2 e.1.1.1 := btAdj_symm e.1.2
      have h2 := (btAdj_smul_iff (((gB e)⁻¹ : Γ) : PGL2 p) e.1.1.2 e.1.1.1).mpr h1
      have h3 : (((gB e)⁻¹ : Γ) : PGL2 p) • e.1.1.2 = (tB e).1 := by
        show (gB e : PGL2 p)⁻¹ • e.1.1.2 = (tB e).1
        rw [← hrep_spec e.1.1.2, inv_smul_smul]
      rwa [h3] at h2
    have hnotS : (((gB e)⁻¹ : Γ) : PGL2 p) • e.1.1.1 ∉ S := by
      intro hmem
      have h1 := hrep_eq (v := (((gB e)⁻¹ : Γ) : PGL2 p) • e.1.1.1)
        (γ := (gB e)⁻¹) (s := ⟨e.1.1.1, e.2.1⟩) rfl
      have h2 := (hrep_memS hmem).1
      rw [h2] at h1
      exact hgB_ne e (inv_eq_one.mp h1.1.symm)
    exact ⟨hadj, (tB e).2, hnotS⟩
  let ι : B → B := fun e =>
    ⟨⟨((tB e).1, (((gB e)⁻¹ : Γ) : PGL2 p) • e.1.1.1), (hι_mem e).1⟩,
     ⟨(hι_mem e).2.1, (hι_mem e).2.2⟩⟩
  have hgB_ι : ∀ e : B, gB (ι e) = (gB e)⁻¹ ∧ tB (ι e) = ⟨e.1.1.1, e.2.1⟩ := by
    intro e
    exact hrep_eq (v := (ι e).1.1.2) (γ := (gB e)⁻¹) (s := ⟨e.1.1.1, e.2.1⟩) rfl
  have hι_invol : ∀ e : B, ι (ι e) = e := by
    intro e
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · change (tB (ι e)).1 = e.1.1.1
      rw [(hgB_ι e).2]
    · change (((gB (ι e))⁻¹ : Γ) : PGL2 p) • (ι e).1.1.1 = e.1.1.2
      rw [(hgB_ι e).1, inv_inv]
      exact hrep_spec e.1.1.2
  have hι_ne : ∀ e : B, ι e ≠ e := by
    intro e heq
    have h1 : (tB e).1 = e.1.1.1 := congrArg (fun x : B => x.1.1.1) heq
    have h2 : (((gB e)⁻¹ : Γ) : PGL2 p) • e.1.1.1 = e.1.1.2 :=
      congrArg (fun x : B => x.1.1.2) heq
    have hact1 : (gB e : PGL2 p) • e.1.1.1 = e.1.1.2 := by
      rw [← h1]; exact hrep_spec e.1.1.2
    have hact2 : (gB e : PGL2 p) • e.1.1.2 = e.1.1.1 := by
      rw [← h2]; show (gB e : PGL2 p) • ((gB e : PGL2 p)⁻¹ • e.1.1.1) = e.1.1.1; simp
    exact lattice_no_edge_inversion hΓ (gB e).2 e.1.2 hact1 hact2
  -- Orient B into half-set B⁺ of cardinality n
  let equivB : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  let Bplus : Finset B := Finset.univ.filter (fun e => equivB e < equivB (ι e))
  have hBplus_mem_iff : ∀ e : B, e ∈ Bplus ↔ ι e ∉ Bplus := by
    intro e
    simp only [Bplus, Finset.mem_filter, Finset.mem_univ, true_and, hι_invol]
    have hne : equivB e ≠ equivB (ι e) := fun h => hι_ne e (equivB.injective h).symm
    exact ⟨fun hlt hgt => lt_asymm hlt hgt, fun hnot => lt_of_le_of_ne (not_lt.mp hnot) hne⟩
  have hBplus_card : Bplus.card = n := by
    have hdisj : Disjoint Bplus (Bplus.image ι) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he2 with ⟨e', he', rfl⟩
      rw [hBplus_mem_iff e'] at he'
      exact he' he1
    have hunion : Bplus ∪ Bplus.image ι = Finset.univ := by
      ext e
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
      by_cases hmem : e ∈ Bplus
      · exact Or.inl hmem
      · right
        exact ⟨ι e, (hBplus_mem_iff (ι e)).mpr (by rwa [hι_invol]), hι_invol e⟩
    have hι_inj : Function.Injective ι := Function.Involutive.injective hι_invol
    have h2card : 2 * Bplus.card = Fintype.card B := by
      calc
        2 * Bplus.card = Bplus.card + Bplus.card := two_mul _
        _ = Bplus.card + (Bplus.image ι).card := by rw [Finset.card_image_of_injective _ hι_inj]
        _ = (Bplus ∪ Bplus.image ι).card := (Finset.card_union_of_disjoint hdisj).symm
        _ = Fintype.card B := by rw [hunion, Finset.card_univ]
    have hcardB_eq : Fintype.card B = (p - 1) * h + 2 := by
      rw [← Nat.card_eq_fintype_card, hcard_B, hS_card]
    rw [hcardB_eq] at h2card
    omega
  -- Half-trees U e := { v | e.1.1 ∉ (btTreePath e.1.2 v).support } and the 4 ping-pong lemmas
  let U : B → Set (BTVertex p) := fun e => { v : BTVertex p | e.1.1.1 ∉ (btTreePath e.1.1.2 v).support }
  -- Helper: any two vertices in S are joined by a path whose support stays inside S
  have hpath_in_S : ∀ {a b : BTVertex p} (_ : a ∈ S) (_ : b ∈ S),
      ∀ z ∈ (btTreePath a b).support, z ∈ S := by
    intro a b ha hb z hz
    obtain ⟨w_ab⟩ := hS_good.2.1 ⟨a, ha⟩ ⟨b, hb⟩
    let p_S := w_ab.toPath
    let incl : ((btGraph p).induce (S : Set (BTVertex p))) →g btGraph p := ⟨Subtype.val, fun h => h⟩
    have hp_path : (p_S.1.map incl).IsPath := p_S.2.map Subtype.val_injective
    have heq : btTreePath a b = p_S.1.map incl := (btTreePath_unique hp_path).symm
    rw [heq, SimpleGraph.Walk.support_map] at hz
    rcases List.mem_map.mp hz with ⟨u, _, rfl⟩
    exact u.2
  -- Ping-pong 1: S is disjoint from every U e
  have hS_disj_U : ∀ (e : B) (s : BTVertex p), s ∈ S → s ∉ U e := by
    intro e s hs hmem
    have hnot_e2 : e.1.1.2 ∉ (btTreePath e.1.1.1 s).support := fun h =>
      e.2.2 (hpath_in_S e.2.1 hs e.1.1.2 h)
    let w : (btGraph p).Walk e.1.1.2 s :=
      SimpleGraph.Walk.cons (btAdj_symm e.1.2) (btTreePath e.1.1.1 s)
    have hw_path : w.IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨btTreePath_isPath _ _, hnot_e2⟩
    have hw_eq : btTreePath e.1.1.2 s = w := (btTreePath_unique hw_path).symm
    apply hmem
    rw [hw_eq]
    exact List.mem_cons_of_mem _ (btTreePath e.1.1.1 s).start_mem_support
  -- Ping-pong 2: gB e • s ∈ U e for every e ∈ B and s ∈ S
  have hS_maps_U : ∀ (e : B) (s : BTVertex p), s ∈ S → (gB e : PGL2 p) • s ∈ U e := by
    intro e s hs hmem
    have he12 : e.1.1.2 = (gB e : PGL2 p) • (tB e).1 := (hrep_spec e.1.1.2).symm
    have hmem' : (((gB e)⁻¹ : Γ) : PGL2 p) • e.1.1.1 ∈ (btTreePath (tB e).1 s).support := by
      have h1 : e.1.1.1 = (gB e : PGL2 p) • ((((gB e)⁻¹ : Γ) : PGL2 p) • e.1.1.1) := by
        show e.1.1.1 = (gB e : PGL2 p) • ((gB e : PGL2 p)⁻¹ • e.1.1.1); simp
      rw [he12, h1, mem_support_btTreePath_smul] at hmem
      exact hmem
    have hzS : (((gB e)⁻¹ : Γ) : PGL2 p) • e.1.1.1 ∈ S :=
      hpath_in_S (tB e).2 hs _ hmem'
    exact (hι_mem e).2.2 hzS
  -- Ping-pong 3: for e₁ ≠ e₂ in B and v ∈ U e₂, e₁.1.2 ∉ (btTreePath e₁.1.1 v).support
  have hsep : ∀ {e₁ e₂ : B}, e₁ ≠ e₂ → ∀ v ∈ U e₂,
      e₁.1.1.2 ∉ (btTreePath e₁.1.1.1 v).support := by
    intro e₁ e₂ hne v hv
    -- First show (btTreePath e₂.1.2 v).support is completely disjoint from S
    have hp2_disj_S : ∀ z ∈ (btTreePath e₂.1.1.2 v).support, z ∉ S := by
      intro z hz hzS
      let p_z := (btTreePath e₂.1.1.2 v).takeUntil z hz
      have hpz_path : p_z.IsPath := (btTreePath_isPath e₂.1.1.2 v).takeUntil hz
      have hpz_eq : p_z = btTreePath e₂.1.1.2 z := btTreePath_unique hpz_path
      have he21 : e₂.1.1.1 ∈ p_z.support := by
        rw [hpz_eq]
        by_contra hnot
        exact hS_disj_U e₂ z hzS hnot
      exact hv ((btTreePath e₂.1.1.2 v).support_takeUntil_subset_support hz he21)
    -- Concatenate btTreePath e₁.1.1 e₂.1.1 (in S) with cons e₂.2 (btTreePath e₂.1.2 v) (outside S)
    let pS := btTreePath e₁.1.1.1 e₂.1.1.1
    let p2 := btTreePath e₂.1.1.2 v
    have he₂_adj : (btGraph p).Adj e₂.1.1.1 e₂.1.1.2 := e₂.1.2
    let q_walk : (btGraph p).Walk e₁.1.1.1 v := pS.append (SimpleGraph.Walk.cons he₂_adj p2)
    have hq_supp : q_walk.support = pS.support ++ p2.support := by
      dsimp only [q_walk]
      rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons]
    have hq_path : q_walk.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, hq_supp, List.nodup_append]
      refine ⟨(btTreePath_isPath _ _).support_nodup, (btTreePath_isPath _ _).support_nodup, ?_⟩
      intro a ha b hb hab
      subst hab
      exact hp2_disj_S a hb (hpath_in_S e₁.2.1 e₂.2.1 a ha)
    have hq_eq : btTreePath e₁.1.1.1 v = q_walk := (btTreePath_unique hq_path).symm
    intro hmem
    rw [hq_eq, hq_supp, List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact e₁.2.2 (hpath_in_S e₁.2.1 e₂.2.1 _ h1)
    · -- e₁.1.2 ∈ p2.support! Then pS ++ cons e₂.2 (p2.takeUntil e₁.1.2) is a path e₁.1.1 → e₁.1.2!
      let p2_cut := p2.takeUntil e₁.1.1.2 h2
      let r_walk : (btGraph p).Walk e₁.1.1.1 e₁.1.1.2 :=
        pS.append (SimpleGraph.Walk.cons he₂_adj p2_cut)
      have hr_supp : r_walk.support = pS.support ++ p2_cut.support := by
        dsimp only [r_walk]
        rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons]
      have hr_path : r_walk.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, hr_supp, List.nodup_append]
        refine ⟨(btTreePath_isPath _ _).support_nodup,
          ((btTreePath_isPath _ _).takeUntil h2).support_nodup, ?_⟩
        intro a ha b hb hab
        subst hab
        exact hp2_disj_S a (p2.support_takeUntil_subset_support h2 hb) (hpath_in_S e₁.2.1 e₂.2.1 a ha)
      have he₁_adj : (btGraph p).Adj e₁.1.1.1 e₁.1.1.2 := e₁.1.2
      have he1_path : (SimpleGraph.Walk.cons he₁_adj SimpleGraph.Walk.nil).IsPath := by
        rw [SimpleGraph.Walk.cons_isPath_iff]
        exact ⟨SimpleGraph.Walk.IsPath.nil, by simp [he₁_adj.ne]⟩
      have hr_eq : r_walk = SimpleGraph.Walk.cons he₁_adj SimpleGraph.Walk.nil :=
        (btTreePath_unique hr_path).trans (btTreePath_unique he1_path).symm
      have hlen : r_walk.length = 1 := by rw [hr_eq]; rfl
      have hlen_split : r_walk.length = pS.length + (1 + p2_cut.length) := by
        simp only [r_walk, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
        omega
      have hpS_zero : pS.length = 0 := by omega
      have hp2_zero : p2_cut.length = 0 := by omega
      have hv1_eq : e₁.1.1.1 = e₂.1.1.1 := SimpleGraph.Walk.eq_of_length_eq_zero hpS_zero
      have hv2_eq : e₂.1.1.2 = e₁.1.1.2 := SimpleGraph.Walk.eq_of_length_eq_zero hp2_zero
      exact hne (Subtype.ext (Subtype.ext (Prod.ext hv1_eq hv2_eq.symm)))
  -- Ping-pong 4: if e' ≠ ι e and v ∈ U e', then gB e • v ∈ U e
  have hU_maps_U : ∀ {e e' : B}, e' ≠ ι e → ∀ v ∈ U e', (gB e : PGL2 p) • v ∈ U e := by
    intro e e' hne v hv hmem
    have hmem' : (((gB e)⁻¹ : Γ) : PGL2 p) • e.1.1.1 ∈
        (btTreePath ((((gB e)⁻¹ : Γ) : PGL2 p) • e.1.1.2)
          ((((gB e)⁻¹ : Γ) : PGL2 p) • ((gB e : PGL2 p) • v))).support :=
      (mem_support_btTreePath_smul (((gB e)⁻¹ : Γ) : PGL2 p) e.1.1.2 ((gB e : PGL2 p) • v) e.1.1.1).mpr hmem
    have h1 : (((gB e)⁻¹ : Γ) : PGL2 p) • e.1.1.2 = (ι e).1.1.1 := by
      show (gB e : PGL2 p)⁻¹ • e.1.1.2 = (tB e).1
      rw [← hrep_spec e.1.1.2, inv_smul_smul]
    have h2 : (((gB e)⁻¹ : Γ) : PGL2 p) • ((gB e : PGL2 p) • v) = v := by
      show (gB e : PGL2 p)⁻¹ • ((gB e : PGL2 p) • v) = v
      exact inv_smul_smul _ _
    rw [h1, h2] at hmem'
    exact hsep hne.symm v hv hmem'
  -- Define homomorphism Φ : FreeGroup Bplus →* Γ
  let Φ : FreeGroup Bplus →* Γ := FreeGroup.lift (fun b : Bplus => gB b.1)
  let edgeOfLetter : Bplus × Bool → B := fun l => if l.2 then l.1.1 else ι l.1.1
  have hΦ_letter : ∀ l : Bplus × Bool, Φ (FreeGroup.mk [l]) = gB (edgeOfLetter l) := by
    rintro ⟨b, sign⟩
    cases sign
    · change Φ (FreeGroup.of b)⁻¹ = gB (ι b.1)
      rw [map_inv, FreeGroup.lift_apply_of, (hgB_ι b.1).1]
    · change Φ (FreeGroup.of b) = gB b.1
      rw [FreeGroup.lift_apply_of]
  have hletter_ne_ι : ∀ {l₁ l₂ : Bplus × Bool},
      (l₁.1 = l₂.1 → l₁.2 = l₂.2) → edgeOfLetter l₂ ≠ ι (edgeOfLetter l₁) := by
    rintro ⟨b₁, s₁⟩ ⟨b₂, s₂⟩ hred heq
    cases s₁ <;> cases s₂
    · -- false, false: ι b₂ = ι (ι b₁) = b₁, impossible since b₁ ∈ Bplus and ι b₂ ∉ Bplus
      simp only [edgeOfLetter, Bool.false_eq_true, ↓reduceIte] at heq
      rw [hι_invol] at heq
      exact (hBplus_mem_iff b₂.1).mp b₂.2 (heq.symm ▸ b₁.2)
    · -- false, true: b₂ = ι (ι b₁) = b₁, so b₁ = b₂, contradicting hred
      simp only [edgeOfLetter, Bool.false_eq_true, ↓reduceIte] at heq
      rw [hι_invol] at heq
      have hb : b₁ = b₂ := Subtype.ext heq.symm
      have := hred hb; simp at this
    · -- true, false: ι b₂ = ι b₁, so b₁ = b₂, contradicting hred
      simp only [edgeOfLetter, Bool.false_eq_true, ↓reduceIte] at heq
      have hb : b₁ = b₂ := Subtype.ext (Function.Involutive.injective hι_invol heq.symm)
      have := hred hb; simp at this
    · -- true, true: b₂ = ι b₁, impossible since b₂ ∈ Bplus and ι b₁ ∉ Bplus
      simp only [edgeOfLetter, ↓reduceIte] at heq
      exact (hBplus_mem_iff b₁.1).mp b₁.2 (heq ▸ b₂.2)
  -- Ping-pong on nonempty reduced words ⇒ Φ is injective!
  have hpingpong : ∀ (L : List (Bplus × Bool)) (l : Bplus × Bool),
      FreeGroup.IsReduced (l :: L) → ∀ s ∈ S,
        (Φ (FreeGroup.mk (l :: L)) : PGL2 p) • s ∈ U (edgeOfLetter l) := by
    intro L
    induction L with
    | nil =>
      intro l _ s hs
      rw [hΦ_letter l]
      exact hS_maps_U (edgeOfLetter l) s hs
    | cons l' L' ih =>
      intro l hred s hs
      have hchain := List.isChain_cons_cons.mp hred
      have hne : edgeOfLetter l' ≠ ι (edgeOfLetter l) := hletter_ne_ι hchain.1
      have hv : (Φ (FreeGroup.mk (l' :: L')) : PGL2 p) • s ∈ U (edgeOfLetter l') :=
        ih l' hchain.2 s hs
      have hmul : FreeGroup.mk (l :: l' :: L') = FreeGroup.mk [l] * FreeGroup.mk (l' :: L') := rfl
      rw [hmul, map_mul, hΦ_letter l, Subgroup.coe_mul, mul_smul]
      exact hU_maps_U hne _ hv
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    cases hw : x.toWord with
    | nil => exact FreeGroup.toWord_eq_nil_iff.mp hw
    | cons l L' =>
      exfalso
      obtain ⟨s₀, hs₀⟩ := hS_good.1
      have hred : FreeGroup.IsReduced (l :: L') := hw ▸ FreeGroup.isReduced_toWord
      have hxmk : FreeGroup.mk (l :: L') = x := hw ▸ FreeGroup.mk_toWord
      have hmem := hpingpong L' l hred s₀ hs₀
      rw [hxmk, hx, Subgroup.coe_one, one_smul] at hmem
      exact hS_disj_U (edgeOfLetter l) s₀ hs₀ hmem
  -- Surjectivity of Φ: edge step lemma + walk induction in btGraph p
  have hedge_range : ∀ {u v : BTVertex p}, btAdj p u v → (repGam u)⁻¹ * repGam v ∈ Φ.range := by
    intro u v hadj
    let γ_step : Γ := (repGam u)⁻¹ * repGam v
    let w : BTVertex p := (γ_step : PGL2 p) • (repVert v).1
    have hadj_w : btAdj p (repVert u).1 w := by
      have h1 := (btAdj_smul_iff (((repGam u)⁻¹ : Γ) : PGL2 p) u v).mpr hadj
      have hu' : (((repGam u)⁻¹ : Γ) : PGL2 p) • u = (repVert u).1 := by
        show (repGam u : PGL2 p)⁻¹ • u = (repVert u).1
        conv_lhs => arg 2; rw [← hrep_spec u]
        exact inv_smul_smul _ _
      have hv' : (((repGam u)⁻¹ : Γ) : PGL2 p) • v = w := by
        show (repGam u : PGL2 p)⁻¹ • v = ((repGam u : PGL2 p)⁻¹ * (repGam v : PGL2 p)) • (repVert v).1
        rw [mul_smul, hrep_spec v]
      rwa [hu', hv'] at h1
    change γ_step ∈ Φ.range
    by_cases hwS : w ∈ S
    · have h1 := hrep_eq (v := w) (γ := γ_step) (s := repVert v) rfl
      have h2 := (hrep_memS hwS).1
      rw [h2] at h1
      rw [← h1.1]
      exact Φ.range.one_mem
    · let e : B := ⟨⟨((repVert u).1, w), hadj_w⟩, ⟨(repVert u).2, hwS⟩⟩
      have hge : gB e = γ_step := (hrep_eq (v := w) (γ := γ_step) (s := repVert v) rfl).1
      rw [← hge]
      by_cases heP : e ∈ Bplus
      · exact ⟨FreeGroup.of ⟨e, heP⟩, FreeGroup.lift_apply_of⟩
      · have hιP : ι e ∈ Bplus := (hBplus_mem_iff (ι e)).mpr (by rwa [hι_invol])
        refine ⟨(FreeGroup.of ⟨ι e, hιP⟩)⁻¹, ?_⟩
        rw [map_inv, FreeGroup.lift_apply_of, (hgB_ι e).1, inv_inv]
  have hwalk_range : ∀ {u v : BTVertex p}, (btGraph p).Walk u v →
      (repGam u)⁻¹ * repGam v ∈ Φ.range := by
    intro u v w
    induction w with
    | nil => rw [inv_mul_cancel]; exact Φ.range.one_mem
    | @cons a b c hadj w_rest ih =>
      have hmul : (repGam a)⁻¹ * repGam c = ((repGam a)⁻¹ * repGam b) * ((repGam b)⁻¹ * repGam c) := by
        group
      rw [hmul]
      exact Φ.range.mul_mem (hedge_range hadj) ih
  have hΦ_surj : Function.Surjective Φ := by
    intro γ
    obtain ⟨s₀, hs₀⟩ := hS_good.1
    obtain ⟨w⟩ := btGraph_connected (p := p) s₀ ((γ : PGL2 p) • s₀)
    have hmem := hwalk_range w
    have h1 : repGam s₀ = 1 := (hrep_memS hs₀).1
    have h2 : repGam ((γ : PGL2 p) • s₀) = γ := (hrep_eq (v := (γ : PGL2 p) • s₀) (γ := γ) (s := ⟨s₀, hs₀⟩) rfl).1
    rw [h1, inv_one, one_mul, h2] at hmem
    exact hmem
  -- Assemble Γ ≃* FreeGroup (Fin n)
  let iso1 : FreeGroup Bplus ≃* Γ := MulEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  let equivFin : Bplus ≃ Fin n := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hBplus_card])
  exact ⟨iso1.symm.trans (FreeGroup.freeGroupCongr equivFin)⟩

-- 4.3: Scale-invariant formal degree ratio for general discrete series representations
private lemma formalDegree_ratio [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (π : PGL2 p →* unitary (H →L[ℂ] H))
    (μ₁ μ₂ : Measure (PGL2 p)) [μ₁.IsHaarMeasure] [μ₂.IsHaarMeasure]
    {d₁ d₂ : ℝ} (h₁ : HasFormalDegree μ₁ π d₁) (h₂ : HasFormalDegree μ₂ π d₂) :
    d₂ * (μ₂ (PGL2Int p : Set (PGL2 p))).toReal =
      d₁ * (μ₁ (PGL2Int p : Set (PGL2 p))).toReal := by
  have hK1_pos : 0 < (μ₁ (PGL2Int p : Set (PGL2 p))).toReal := haar_K_toReal_pos μ₁
  have hK2_pos : 0 < (μ₂ (PGL2Int p : Set (PGL2 p))).toReal := haar_K_toReal_pos μ₂
  have hscale := haar_eq_smul_K μ₁ μ₂
  let r : ℝ := (μ₂ (PGL2Int p : Set (PGL2 p))).toReal / (μ₁ (PGL2Int p : Set (PGL2 p))).toReal
  have hr_pos : 0 < r := by positivity
  have hdiv_eq : μ₂ (PGL2Int p : Set (PGL2 p)) / μ₁ (PGL2Int p : Set (PGL2 p)) = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal (haar_K_lt_top μ₂).ne,
      ← ENNReal.ofReal_toReal (haar_K_lt_top μ₁).ne,
      ENNReal.ofReal_div_of_pos hK1_pos]
  rw [hdiv_eq] at hscale
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hnv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hlint2 : ENNReal.ofReal (‖v‖ ^ 2 * ‖v‖ ^ 2 / d₂) =
      ENNReal.ofReal (r * (‖v‖ ^ 2 * ‖v‖ ^ 2 / d₁)) := by
    calc
      ENNReal.ofReal (‖v‖ ^ 2 * ‖v‖ ^ 2 / d₂)
          = ∫⁻ g, ENNReal.ofReal (‖@inner ℂ H _ ((π g : H →L[ℂ] H) v) v‖ ^ 2) ∂μ₂ := (h₂.2 v v).symm
      _ = ENNReal.ofReal r *
            (∫⁻ g, ENNReal.ofReal (‖@inner ℂ H _ ((π g : H →L[ℂ] H) v) v‖ ^ 2) ∂μ₁) := by
            rw [hscale, MeasureTheory.lintegral_smul_measure]; rfl
      _ = ENNReal.ofReal r * ENNReal.ofReal (‖v‖ ^ 2 * ‖v‖ ^ 2 / d₁) := by rw [h₁.2 v v]
      _ = ENNReal.ofReal (r * (‖v‖ ^ 2 * ‖v‖ ^ 2 / d₁)) :=
            (ENNReal.ofReal_mul hr_pos.le).symm
  have hreal : ‖v‖ ^ 2 * ‖v‖ ^ 2 / d₂ = r * (‖v‖ ^ 2 * ‖v‖ ^ 2 / d₁) :=
    (ENNReal.ofReal_eq_ofReal_iff (div_nonneg (mul_nonneg hnv_pos.le hnv_pos.le) h₂.1.le)
      (mul_nonneg hr_pos.le (div_nonneg (mul_nonneg hnv_pos.le hnv_pos.le) h₁.1.le))).mp hlint2
  have hnv4_ne : ‖v‖ ^ 2 * ‖v‖ ^ 2 ≠ 0 := (mul_pos hnv_pos hnv_pos).ne'
  have hd1_ne : d₁ ≠ 0 := h₁.1.ne'
  have hd2_ne : d₂ ≠ 0 := h₂.1.ne'
  have hdiv_r : d₂⁻¹ = r * d₁⁻¹ := by
    apply mul_left_cancel₀ hnv4_ne
    calc
      ‖v‖ ^ 2 * ‖v‖ ^ 2 * d₂⁻¹ = ‖v‖ ^ 2 * ‖v‖ ^ 2 / d₂ := (div_eq_mul_inv _ _).symm
      _ = r * (‖v‖ ^ 2 * ‖v‖ ^ 2 / d₁) := hreal
      _ = ‖v‖ ^ 2 * ‖v‖ ^ 2 * (r * d₁⁻¹) := by rw [div_eq_mul_inv]; ring
  dsimp only [r] at hdiv_r
  have hK1_ne : (μ₁ (PGL2Int p : Set (PGL2 p))).toReal ≠ 0 := hK1_pos.ne'
  have hmul := congrArg (fun x => x * (d₂ * d₁ * (μ₁ (PGL2Int p : Set (PGL2 p))).toReal)) hdiv_r
  have hL : d₂⁻¹ * (d₂ * d₁ * (μ₁ (PGL2Int p : Set (PGL2 p))).toReal) =
      d₁ * (μ₁ (PGL2Int p : Set (PGL2 p))).toReal := by field_simp [hd2_ne]
  have hR : (μ₂ (PGL2Int p : Set (PGL2 p))).toReal / (μ₁ (PGL2Int p : Set (PGL2 p))).toReal *
      d₁⁻¹ * (d₂ * d₁ * (μ₁ (PGL2Int p : Set (PGL2 p))).toReal) =
      d₂ * (μ₂ (PGL2Int p : Set (PGL2 p))).toReal := by field_simp [hd1_ne, hK1_ne]
  rw [hL, hR] at hmul
  exact hmul.symm

end Section4_LatticeIharaCovolume

end MO270723Proof

theorem OMA.solution : type_of% @OMA.S_mo_270723.main := by
  intro p hp hp2 _ _
  have hp1_real : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1_real
  constructor
  · -- Part 1: Haar measure existence, Steinberg strong continuity, irreducibility, formal degree
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      exact MO270723Proof.haar_exists_with_K_vol c hc
    · exact MO270723Proof.steinberg_isStronglyContinuous
    · exact MO270723Proof.steinberg_isTopIrreducible
    · intro μ hμ
      exact ⟨MO270723Proof.steinberg_hasFormalDegree μ,
             MO270723Proof.steinberg_hasFormalDegree_one_iff μ⟩
  · -- Part 2: Ihara's theorem, covolume, and scale-invariant product
    intro Γ hΓ
    have hfin : Finite (OMA.S_mo_270723.DoubleCosets p Γ) :=
      MO270723Proof.finite_doubleCosets hΓ
    refine ⟨hfin, ?_⟩
    dsimp only
    let h := Nat.card (OMA.S_mo_270723.DoubleCosets p Γ)
    let n := (p - 1) / 2 * h + 1
    have hh_pos : 0 < h := MO270723Proof.card_doubleCosets_pos hΓ
    obtain ⟨h2n, hiso⟩ := MO270723Proof.ihara_free_group hp2 hΓ
    have hn_ge1 : 1 ≤ n := Nat.le_add_left 1 _
    have h2n_real : 2 * ((n : ℝ) - 1) = ((p : ℝ) - 1) * (h : ℝ) := by
      have hp_ge1 : 1 ≤ p := (Fact.out : p.Prime).one_le
      have hcast := congrArg (fun k : ℕ => (k : ℝ)) h2n
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn_ge1, Nat.cast_sub hp_ge1] at hcast
      simpa using hcast
    refine ⟨hh_pos, h2n, hiso, ?_⟩
    intro ν hν
    have hcov : MeasureTheory.covolume Γ (OMA.S_mo_270723.PGL2 p) ν =
        (h : ℝ≥0∞) * ν (OMA.S_mo_270723.PGL2Int p : Set (OMA.S_mo_270723.PGL2 p)) :=
      MO270723Proof.covolume_eq_card_mul_K hΓ ν
    have hK_lt_top : ν (OMA.S_mo_270723.PGL2Int p : Set (OMA.S_mo_270723.PGL2 p)) < ⊤ :=
      MO270723Proof.haar_K_lt_top ν
    have hK_toReal_pos : 0 < (ν (OMA.S_mo_270723.PGL2Int p : Set (OMA.S_mo_270723.PGL2 p))).toReal :=
      MO270723Proof.haar_K_toReal_pos ν
    have hcov_toReal : (MeasureTheory.covolume Γ (OMA.S_mo_270723.PGL2 p) ν).toReal =
        (h : ℝ) * (ν (OMA.S_mo_270723.PGL2Int p : Set (OMA.S_mo_270723.PGL2 p))).toReal := by
      rw [hcov, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    refine ⟨hcov, ?_, ?_, ?_, ?_⟩
    · intro hν1
      rw [hcov_toReal, hν1, ENNReal.toReal_one, mul_one]
      have hp_ne : (p : ℝ) - 1 ≠ 0 := hpm1_pos.ne'
      field_simp [hp_ne]
      linarith [h2n_real]
    · intro hνcms
      rw [hcov_toReal, hνcms, ENNReal.toReal_ofReal (by positivity)]
      linarith [h2n_real]
    · rw [hcov_toReal]
      have hKne : (ν (OMA.S_mo_270723.PGL2Int p : Set (OMA.S_mo_270723.PGL2 p))).toReal ≠ 0 :=
        hK_toReal_pos.ne'
      field_simp [hKne]
      linarith [h2n_real]
    · intro H _ _ _ _ π μ_cms hμ_cms m d_ν hSt1 hm hdν
      have hcms_K : μ_cms (OMA.S_mo_270723.PGL2Int p : Set (OMA.S_mo_270723.PGL2 p)) =
          ENNReal.ofReal (((p : ℝ) - 1) / 2) :=
        (MO270723Proof.steinberg_hasFormalDegree_one_iff μ_cms).mp hSt1
      have hcms_toReal :
          (μ_cms (OMA.S_mo_270723.PGL2Int p : Set (OMA.S_mo_270723.PGL2 p))).toReal =
            ((p : ℝ) - 1) / 2 := by
        rw [hcms_K, ENNReal.toReal_ofReal (by positivity)]
      have hratio := MO270723Proof.formalDegree_ratio π μ_cms ν hm hdν
      rw [hcms_toReal] at hratio
      rw [hcov_toReal]
      calc
        d_ν * ((h : ℝ) * (ν (OMA.S_mo_270723.PGL2Int p : Set (OMA.S_mo_270723.PGL2 p))).toReal)
            = (h : ℝ) * (d_ν * (ν (OMA.S_mo_270723.PGL2Int p : Set (OMA.S_mo_270723.PGL2 p))).toReal) := by ring
        _ = (h : ℝ) * (m * (((p : ℝ) - 1) / 2)) := by rw [hratio]
        _ = m * (((p : ℝ) - 1) * (h : ℝ) / 2) := by ring
        _ = m * ((n : ℝ) - 1) := by rw [← h2n_real]; ring
