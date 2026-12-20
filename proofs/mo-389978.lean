import OMAStatements.S_mo_389978

/-!
# Proof of mo-389978: Maximum value of newform from Galois representation

Proves `OMA.S_mo_389978.main` without any additional axioms.
-/

open Complex MeasureTheory Filter Topology UpperHalfPlane ModularForm
open scoped MatrixGroups Real ComplexConjugate Manifold

namespace OMA.P_mo_389978

open OMA.S_mo_389978

section BasicGamma0

private lemma mapGL_apply (g : SL(2, ℤ)) (i j : Fin 2) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ g : Matrix.GeneralLinearGroup (Fin 2) ℝ).val) i j =
      (g i j : ℝ) := by
  simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]

private lemma mapGL_inv_eq (g : SL(2, ℤ)) :
    (Matrix.SpecialLinearGroup.mapGL ℝ g)⁻¹ = Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹ :=
  (map_inv (Matrix.SpecialLinearGroup.mapGL ℝ) g).symm

private lemma upperRightHom_inv (x : ℝ) :
    (Matrix.GeneralLinearGroup.upperRightHom x)⁻¹ =
      Matrix.GeneralLinearGroup.upperRightHom (-x) :=
  (AddChar.map_neg_eq_inv Matrix.GeneralLinearGroup.upperRightHom x).symm

private lemma T_mem_Gamma0 (N : ℕ) : ModularGroup.T ∈ CongruenceSubgroup.Gamma0 N := by
  rw [CongruenceSubgroup.Gamma0_mem]
  simp [ModularGroup.T]

private lemma one_mem_strictPeriods_Gamma0 (N : ℕ) :
    (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem (T_mem_Gamma0 N)]
  exact AddSubgroup.mem_zmultiples 1

private lemma norm_petersson_two_self (f : UpperHalfPlane → ℂ) (τ : UpperHalfPlane) :
    ‖UpperHalfPlane.petersson 2 f f τ‖ = (τ.im * ‖f τ‖) ^ 2 := by
  rw [UpperHalfPlane.petersson, norm_mul, norm_mul, Complex.norm_conj,
    norm_zpow, Complex.norm_real, Real.norm_of_nonneg τ.im_pos.le, zpow_two]
  ring

private lemma weighted_norm_gamma0_inv {N : ℕ}
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2)
    {γ : Matrix.GeneralLinearGroup (Fin 2) ℝ}
    (hγ : γ ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)))
    (τ : UpperHalfPlane) :
    (γ • τ).im * ‖f (γ • τ)‖ = τ.im * ‖f τ‖ := by
  have h := SlashInvariantFormClass.norm_petersson_smul (f := f) (f' := f) (τ := τ) hγ
  rw [norm_petersson_two_self, norm_petersson_two_self] at h
  have h1 : 0 ≤ (γ • τ).im * ‖f (γ • τ)‖ := mul_nonneg (γ • τ).im_pos.le (norm_nonneg _)
  have h2 : 0 ≤ τ.im * ‖f τ‖ := mul_nonneg τ.im_pos.le (norm_nonneg _)
  nlinarith [sq_nonneg ((γ • τ).im * ‖f (γ • τ)‖ - τ.im * ‖f τ‖)]

private lemma weighted_norm_gamma0_SL_inv {N : ℕ}
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) (τ : UpperHalfPlane) :
    (γ • τ).im * ‖f (γ • τ)‖ = τ.im * ‖f τ‖ :=
  weighted_norm_gamma0_inv f (Subgroup.mem_map_of_mem _ hγ) τ

end BasicGamma0

section UnboundedRawModulus

private lemma unbounded_norm_of_ne_zero {N : ℕ} [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) (hf : f ≠ 0) :
    ¬ BddAbove (Set.range fun τ : UpperHalfPlane => ‖f τ‖) := by
  have hex : ∃ τ₀ : UpperHalfPlane, f τ₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (CuspForm.ext h)
  obtain ⟨τ₀, hτ₀⟩ := hex
  intro ⟨B, hB⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hfpos : 0 < ‖f τ₀‖ := norm_pos_iff.mpr hτ₀
  have hstep : 0 < (N : ℝ) * τ₀.im := mul_pos hNpos τ₀.im_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 B / (((N : ℝ) * τ₀.im) ^ 2 * ‖f τ₀‖) + 1)
  let γ : SL(2, ℤ) :=
    ⟨!![(1 : ℤ), 0; ((m * N : ℕ) : ℤ), 1], by simp [Matrix.det_fin_two]⟩
  have hγ : γ ∈ CongruenceSubgroup.Gamma0 N := by
    rw [CongruenceSubgroup.Gamma0_mem]
    simp [γ]
  have hslash := SlashInvariantForm.slash_action_eqn'' f (Subgroup.mem_map_of_mem _ hγ) τ₀
  have hdenom_im : (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀).im =
      (m : ℝ) * ((N : ℝ) * τ₀.im) := by
    have h10 : ((Matrix.SpecialLinearGroup.mapGL ℝ γ : Matrix.GeneralLinearGroup (Fin 2) ℝ).val) 1 0 =
        (m : ℝ) * (N : ℝ) := by
      rw [mapGL_apply]
      simp [γ]
    simp only [UpperHalfPlane.denom, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, UpperHalfPlane.coe_im]
    change ((Matrix.SpecialLinearGroup.mapGL ℝ γ : Matrix.GeneralLinearGroup (Fin 2) ℝ).val) 1 0 *
        τ₀.im = (m : ℝ) * ((N : ℝ) * τ₀.im)
    rw [h10]
    ring
  have hdenom_ge : (m : ℝ) * ((N : ℝ) * τ₀.im) ≤
      ‖UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀‖ := by
    rw [← hdenom_im]
    exact Complex.im_le_norm _
  have hnorm_eq : ‖f (γ • τ₀)‖ =
      ‖UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀‖ ^ 2 * ‖f τ₀‖ := by
    change ‖f ((Matrix.SpecialLinearGroup.mapGL ℝ γ) • τ₀)‖ = _
    rw [hslash, norm_mul, norm_zpow, zpow_two, sq]
  have hbound : ‖f (γ • τ₀)‖ ≤ B := hB ⟨γ • τ₀, rfl⟩
  have hm_ge1 : (1 : ℝ) ≤ m := by
    have hnonneg : 0 ≤ max 0 B / (((N : ℝ) * τ₀.im) ^ 2 * ‖f τ₀‖) :=
      div_nonneg (le_max_left _ _) (by positivity)
    linarith
  have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have h1 : ((m : ℝ) * ((N : ℝ) * τ₀.im)) ^ 2 * ‖f τ₀‖ ≤ ‖f (γ • τ₀)‖ := by
    rw [hnorm_eq]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact pow_le_pow_left₀ (by positivity) hdenom_ge 2
  have h2 : max 0 B < (m : ℝ) * (((N : ℝ) * τ₀.im) ^ 2 * ‖f τ₀‖) := by
    have hpos : 0 < ((N : ℝ) * τ₀.im) ^ 2 * ‖f τ₀‖ := by positivity
    have hlt : max 0 B / (((N : ℝ) * τ₀.im) ^ 2 * ‖f τ₀‖) < m := by linarith
    exact (div_lt_iff₀ hpos).mp hlt
  have h3 : (m : ℝ) * (((N : ℝ) * τ₀.im) ^ 2 * ‖f τ₀‖) ≤
      ((m : ℝ) * ((N : ℝ) * τ₀.im)) ^ 2 * ‖f τ₀‖ := by
    have : ((m : ℝ) * ((N : ℝ) * τ₀.im)) ^ 2 * ‖f τ₀‖ =
        (m : ℝ) ^ 2 * (((N : ℝ) * τ₀.im) ^ 2 * ‖f τ₀‖) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hm_le_sq (by positivity)
  linarith [le_max_right (0 : ℝ) B]

end UnboundedRawModulus

section InvariantSupAndMax

private lemma bddAbove_weighted_norm {N : ℕ} [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) :
    BddAbove (Set.range fun τ : UpperHalfPlane => τ.im * ‖f τ‖) := by
  obtain ⟨C, hC⟩ := CuspFormClass.petersson_bounded_left 2
    (CongruenceSubgroup.Gamma0 N : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) f f
  refine ⟨Real.sqrt (max C 0), ?_⟩
  rintro _ ⟨τ, rfl⟩
  dsimp only
  have hτ : (τ.im * ‖f τ‖) ^ 2 ≤ max C 0 := by
    rw [← norm_petersson_two_self]
    exact (hC τ).trans (le_max_left _ _)
  rw [← Real.sqrt_sq (mul_nonneg τ.im_pos.le (norm_nonneg _))]
  exact Real.sqrt_le_sqrt hτ

private lemma le_invariantSupNorm {N : ℕ} [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) (τ : UpperHalfPlane) :
    τ.im * ‖f τ‖ ≤ invariantSupNorm (f : UpperHalfPlane → ℂ) :=
  le_csSup (bddAbove_weighted_norm f) ⟨τ, rfl⟩

open scoped Pointwise in
private lemma invariantSupNorm_smul (c : ℂ) (f : UpperHalfPlane → ℂ) :
    invariantSupNorm (c • f) = ‖c‖ * invariantSupNorm f := by
  unfold invariantSupNorm
  have hset :
      (Set.range fun τ : UpperHalfPlane => τ.im * ‖(c • f) τ‖) =
        ‖c‖ • (Set.range fun τ : UpperHalfPlane => τ.im * ‖f τ‖) := by
    ext x
    simp only [Set.mem_range, Set.mem_smul_set, smul_eq_mul, Pi.smul_apply, norm_mul]
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨τ.im * ‖f τ‖, ⟨τ, rfl⟩, by ring⟩
    · rintro ⟨y, ⟨τ, rfl⟩, rfl⟩
      exact ⟨τ, by ring⟩
  rw [hset, Real.sSup_smul_of_nonneg (norm_nonneg c), smul_eq_mul]

private lemma invariantSupNorm_pos_of_ne_zero {N : ℕ} [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) (hf : f ≠ 0) :
    0 < invariantSupNorm (f : UpperHalfPlane → ℂ) := by
  have hex : ∃ τ₀ : UpperHalfPlane, f τ₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (CuspForm.ext h)
  obtain ⟨τ₀, hτ₀⟩ := hex
  exact lt_of_lt_of_le (mul_pos τ₀.im_pos (norm_pos_iff.mpr hτ₀)) (le_invariantSupNorm f τ₀)

open ConjAct Pointwise in
private lemma tendsto_weighted_norm_translate_zero {N : ℕ} [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) (g : SL(2, ℤ)) :
    Tendsto (fun τ : UpperHalfPlane => (g • τ).im * ‖f (g • τ)‖)
      UpperHalfPlane.atImInfty (nhds 0) := by
  have :
      ((toConjAct (g : Matrix.GeneralLinearGroup (Fin 2) ℝ)⁻¹) •
        (CongruenceSubgroup.Gamma0 N : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ))).IsArithmetic := by
    simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv,
      Matrix.SpecialLinearGroup.map_mapGL] using!
      Subgroup.IsArithmetic.conj
        (CongruenceSubgroup.Gamma0 N : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ))
        (Matrix.SpecialLinearGroup.mapGL ℚ g)⁻¹
  have hzero : UpperHalfPlane.IsZeroAtImInfty
      (UpperHalfPlane.petersson 2 (CuspForm.translate f (g : Matrix.GeneralLinearGroup (Fin 2) ℝ))
        (CuspForm.translate f (g : Matrix.GeneralLinearGroup (Fin 2) ℝ))) :=
    (CuspFormClass.zero_at_infty (CuspForm.translate f (g : Matrix.GeneralLinearGroup (Fin 2) ℝ))).petersson_isZeroAtImInfty_left
      2 _ (CuspForm.translate f (g : Matrix.GeneralLinearGroup (Fin 2) ℝ))
  have hnorm0 : Tendsto (fun τ : UpperHalfPlane =>
      ‖UpperHalfPlane.petersson 2 (f : UpperHalfPlane → ℂ) (f : UpperHalfPlane → ℂ) (g • τ)‖)
      UpperHalfPlane.atImInfty (nhds 0) := by
    rw [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter,
      tendsto_zero_iff_norm_tendsto_zero] at hzero
    refine hzero.congr fun τ => ?_
    change ‖UpperHalfPlane.petersson 2 (⇑f ∣[(2 : ℤ)] g) (⇑f ∣[(2 : ℤ)] g) τ‖ = _
    rw [UpperHalfPlane.petersson_slash_SL]
  have hsqrt : Tendsto (fun τ : UpperHalfPlane =>
      Real.sqrt ‖UpperHalfPlane.petersson 2 (f : UpperHalfPlane → ℂ) (f : UpperHalfPlane → ℂ) (g • τ)‖)
      UpperHalfPlane.atImInfty (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hnorm0
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun τ => ?_
  rw [norm_petersson_two_self, Real.sqrt_sq (mul_nonneg (g • τ).im_pos.le (norm_nonneg _))]

private lemma exists_max_weighted_norm {N : ℕ} [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) :
    ∃ τ₀ : UpperHalfPlane, τ₀.im * ‖f τ₀‖ = invariantSupNorm (f : UpperHalfPlane → ℂ) := by
  by_cases hf : f = 0
  · subst hf
    refine ⟨UpperHalfPlane.I, ?_⟩
    simp [invariantSupNorm]
  · set M := invariantSupNorm (f : UpperHalfPlane → ℂ)
    have hMpos : 0 < M := invariantSupNorm_pos_of_ne_zero f hf
    let : Fintype (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) :=
      Subgroup.fintypeQuotientOfFiniteIndex
    have hY_each : ∀ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N,
        ∃ Y : ℝ, ∀ τ : UpperHalfPlane, Y ≤ τ.im →
          ((Quotient.out q)⁻¹ • τ).im * ‖f ((Quotient.out q)⁻¹ • τ)‖ ≤ M / 2 := by
      intro q
      have ht := tendsto_weighted_norm_translate_zero f (Quotient.out q)⁻¹
      have hev := (ht.eventually (Iic_mem_nhds (show (0 : ℝ) < M / 2 by linarith)))
      rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hev
      obtain ⟨Y, hY⟩ := hev
      exact ⟨Y, fun τ hτ => hY τ.im hτ τ rfl⟩
    choose Yf hYf using hY_each
    let Y : ℝ := max 1 (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N, max (Yf q) 0)
    have hY1 : 1 ≤ Y := le_max_left _ _
    have hYq : ∀ q, Yf q ≤ Y := fun q =>
      le_trans (le_max_left _ _) <|
        le_trans (Finset.single_le_sum (f := fun r => max (Yf r) 0)
          (fun _ _ => le_max_right _ _) (Finset.mem_univ q)) (le_max_right _ _)
    let K : Set UpperHalfPlane :=
      ⋃ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N,
        (fun τ : UpperHalfPlane => (Quotient.out q)⁻¹ • τ) ''
          ModularGroup.truncatedFundamentalDomain Y
    have hK_compact : IsCompact K := by
      refine isCompact_iUnion fun q => ?_
      refine (ModularGroup.isCompact_truncatedFundamentalDomain Y).image ?_
      have hcont_smul : Continuous (fun τ : UpperHalfPlane =>
          (Matrix.SpecialLinearGroup.mapGL ℝ (Quotient.out q)⁻¹) • τ) :=
        continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ (Quotient.out q)⁻¹)
      exact hcont_smul
    have hI_mem : UpperHalfPlane.I ∈ ModularGroup.truncatedFundamentalDomain Y := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp
      · simp
      · simpa using hY1
    have hK_nonempty : K.Nonempty := by
      refine ⟨(Quotient.out (QuotientGroup.mk (1 : SL(2, ℤ)) :
        SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N))⁻¹ • UpperHalfPlane.I, ?_⟩
      exact Set.mem_iUnion.mpr ⟨_, ⟨UpperHalfPlane.I, hI_mem, rfl⟩⟩
    have hcont : Continuous (fun τ : UpperHalfPlane => τ.im * ‖f τ‖) := by
      exact UpperHalfPlane.continuous_im.mul (ModularFormClass.continuous f).norm
    obtain ⟨τ₀, _, hτ₀_max⟩ := hK_compact.exists_isMaxOn hK_nonempty hcont.continuousOn
    refine ⟨τ₀, le_antisymm (le_invariantSupNorm f τ₀) ?_⟩
    have hle_max : M ≤ max (τ₀.im * ‖f τ₀‖) (M / 2) := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨τ, rfl⟩
      obtain ⟨s, hs⟩ := ModularGroup.exists_smul_mem_fd τ
      let q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N := QuotientGroup.mk s
      have hrel : (Quotient.out q)⁻¹ * s ∈ CongruenceSubgroup.Gamma0 N := by
        have hq : (QuotientGroup.mk (Quotient.out q) : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) =
            QuotientGroup.mk s := Quotient.out_eq q
        rwa [QuotientGroup.eq] at hq
      have hτ_eq : τ = (((Quotient.out q)⁻¹ * s)⁻¹ : SL(2, ℤ)) •
          ((Quotient.out q)⁻¹ • (s • τ)) := by
        rw [← mul_smul, ← mul_smul]
        have hmul : ((Quotient.out q)⁻¹ * s)⁻¹ * (Quotient.out q)⁻¹ * s = 1 := by group
        rw [hmul, one_smul]
      have hinv : τ.im * ‖f τ‖ =
          ((Quotient.out q)⁻¹ • (s • τ)).im * ‖f ((Quotient.out q)⁻¹ • (s • τ))‖ := by
        conv_lhs => rw [hτ_eq]
        exact weighted_norm_gamma0_SL_inv f (inv_mem hrel) ((Quotient.out q)⁻¹ • (s • τ))
      dsimp only
      rw [hinv]
      rcases le_total (s • τ).im Y with hle | hge
      · refine le_trans ?_ (le_max_left _ _)
        exact hτ₀_max (Set.mem_iUnion.mpr ⟨q, ⟨s • τ, ⟨hs, hle⟩, rfl⟩⟩)
      · refine le_trans ?_ (le_max_right _ _)
        exact hYf q (s • τ) ((hYq q).trans hge)
    rcases le_total (τ₀.im * ‖f τ₀‖) (M / 2) with h | h
    · rw [max_eq_right h] at hle_max
      linarith
    · rwa [max_eq_left h] at hle_max

end InvariantSupAndMax

section PeterssonNorm

private lemma volume_fd_lt_top : (volume (ModularGroup.fd : Set UpperHalfPlane)) < ⊤ := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  let S : Set ℂ := Complex.measurableEquivRealProd ⁻¹'
    (Set.Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Set.Ioi (1 / 4 : ℝ))
  have hsub : (UpperHalfPlane.coe '' ModularGroup.fd : Set ℂ) ⊆ S := by
    rintro _ ⟨τ, hτ, rfl⟩
    have him : 1 / 4 < τ.im := by
      have h34 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
      have hpos := τ.im_pos
      nlinarith
    exact ⟨abs_le.mp hτ.2, him⟩
  refine lt_of_le_of_lt (lintegral_mono_set hsub) ?_
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hchange :
      ∫⁻ z : ℂ in S, (↑((1 / ‖z.im‖₊) ^ 2 : NNReal) : ENNReal) =
        ∫⁻ p : ℝ × ℝ in Set.Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Set.Ioi (1 / 4 : ℝ),
          (↑((1 / ‖p.2‖₊) ^ 2 : NNReal) : ENNReal) := by
    have := hmp.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ => (↑((1 / ‖p.2‖₊) ^ 2 : NNReal) : ENNReal))
      (Set.Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Set.Ioi (1 / 4 : ℝ))
    simpa [S, Complex.measurableEquivRealProd_apply] using this
  rw [hchange, Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
  have hinner : ∫⁻ y : ℝ in Set.Ioi (1 / 4 : ℝ), (↑((1 / ‖y‖₊) ^ 2 : NNReal) : ENNReal) < ⊤ := by
    have hint : IntegrableOn (fun y : ℝ => y ^ (-2 : ℝ)) (Set.Ioi (1 / 4 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    have hfin : ∫⁻ y : ℝ in Set.Ioi (1 / 4 : ℝ), ‖y ^ (-2 : ℝ)‖ₑ < ⊤ := hint.2
    refine lt_of_le_of_lt ?_ hfin
    refine setLIntegral_mono_ae (by fun_prop) ?_
    filter_upwards with y hy
    have hypos : (0 : ℝ) < y := lt_trans (by norm_num) hy
    rw [Real.enorm_of_nonneg (Real.rpow_nonneg hypos.le _),
      Real.rpow_neg hypos.le, Real.rpow_two, ← one_div]
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    refine le_of_eq ?_
    congr 1
    ext
    simp [Real.norm_of_nonneg hypos.le]
  calc
    ∫⁻ _x : ℝ in Set.Icc (-(1 / 2) : ℝ) (1 / 2),
        ∫⁻ y : ℝ in Set.Ioi (1 / 4 : ℝ), (↑((1 / ‖y‖₊) ^ 2 : NNReal) : ENNReal)
      = (∫⁻ y : ℝ in Set.Ioi (1 / 4 : ℝ), (↑((1 / ‖y‖₊) ^ 2 : NNReal) : ENNReal)) *
          volume (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top hinner (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

private lemma volume_open_nonempty_pos {U : Set UpperHalfPlane}
    (hU : IsOpen U) (hne : U.Nonempty) :
    0 < (volume U) := by
  obtain ⟨τ, hτ⟩ := hne
  have hUcoe : IsOpen (UpperHalfPlane.coe '' U) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hUcoe (τ : ℂ) ⟨τ, hτ, rfl⟩
  let δ : ℝ := min (r / 2) (τ.im / 2)
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith [τ.im_pos])
  have hball_sub : Metric.ball (τ : ℂ) δ ⊆ UpperHalfPlane.coe '' U :=
    (Metric.ball_subset_ball (le_trans (min_le_left _ _) (by linarith))).trans hrsub
  rw [UpperHalfPlane.volume_eq_lintegral]
  refine lt_of_lt_of_le ?_ (lintegral_mono_set hball_sub)
  have hMpos : (0 : ℝ) < τ.im + δ := by linarith [τ.im_pos]
  let c : NNReal := ⟨(1 / (τ.im + δ)) ^ 2, by positivity⟩
  have hcpos : (0 : ENNReal) < (c : ENNReal) := by
    exact_mod_cast (show (0 : ℝ) < (1 / (τ.im + δ)) ^ 2 by positivity)
  have hbound : ∀ z ∈ Metric.ball (τ : ℂ) δ,
      (c : ENNReal) ≤ (↑((1 / ‖z.im‖₊) ^ 2 : NNReal) : ENNReal) := by
    intro z hz
    have hdist : ‖z - (τ : ℂ)‖ < δ := by simpa [dist_eq_norm] using hz
    have him_diff : |z.im - τ.im| < δ := by
      have : |z.im - τ.im| = |(z - (τ : ℂ)).im| := by simp
      rw [this]
      exact lt_of_le_of_lt (Complex.abs_im_le_norm _) hdist
    have hzim_pos : 0 < z.im := by
      have h1 := (abs_lt.mp him_diff).1
      have h2 : δ ≤ τ.im / 2 := min_le_right _ _
      linarith [τ.im_pos]
    have hzim_le : z.im ≤ τ.im + δ := by linarith [(abs_lt.mp him_diff).2]
    exact_mod_cast (show (1 / (τ.im + δ)) ^ 2 ≤ (1 / ‖z.im‖) ^ 2 by
      rw [Real.norm_of_nonneg hzim_pos.le]
      exact pow_le_pow_left₀ (by positivity)
        (one_div_le_one_div_of_le hzim_pos hzim_le) 2)
  have hvol_ball : 0 < volume (Metric.ball (τ : ℂ) δ) := by
    rw [Complex.volume_ball]
    exact ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hδpos).ne')
      (ENNReal.coe_ne_zero.mpr NNReal.pi_ne_zero)
  calc
    (0 : ENNReal) < (c : ENNReal) * volume (Metric.ball (τ : ℂ) δ) :=
      ENNReal.mul_pos hcpos.ne' hvol_ball.ne'
    _ = ∫⁻ _z : ℂ in Metric.ball (τ : ℂ) δ, (c : ENNReal) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ z : ℂ in Metric.ball (τ : ℂ) δ, (↑((1 / ‖z.im‖₊) ^ 2 : NNReal) : ENNReal) :=
      setLIntegral_mono' measurableSet_ball hbound

private lemma integrableOn_petersson_fd {N : ℕ} [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) (g : SL(2, ℤ)) :
    IntegrableOn (fun τ : UpperHalfPlane =>
      ‖UpperHalfPlane.petersson 2 (f : UpperHalfPlane → ℂ) (f : UpperHalfPlane → ℂ) (g • τ)‖)
      ModularGroup.fd volume := by
  obtain ⟨C, hC⟩ := CuspFormClass.petersson_bounded_left 2
    (CongruenceSubgroup.Gamma0 N : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) f f
  have hcont : Continuous (fun τ : UpperHalfPlane =>
      ‖UpperHalfPlane.petersson 2 (f : UpperHalfPlane → ℂ) (f : UpperHalfPlane → ℂ) (g • τ)‖) := by
    have h1 : Continuous (UpperHalfPlane.petersson 2 (f : UpperHalfPlane → ℂ) (f : UpperHalfPlane → ℂ)) :=
      UpperHalfPlane.petersson_continuous 2 (ModularFormClass.continuous f) (ModularFormClass.continuous f)
    exact (h1.comp (continuous_const_smul (g : Matrix.GeneralLinearGroup (Fin 2) ℝ))).norm
  have hmeas : AEStronglyMeasurable (fun τ : UpperHalfPlane =>
      ‖UpperHalfPlane.petersson 2 (f : UpperHalfPlane → ℂ) (f : UpperHalfPlane → ℂ) (g • τ)‖)
      (volume.restrict ModularGroup.fd) :=
    hcont.aestronglyMeasurable
  have hfin : volume.restrict ModularGroup.fd Set.univ < ⊤ := by
    simpa [Measure.restrict_apply_univ] using volume_fd_lt_top
  have : IsFiniteMeasure (volume.restrict (ModularGroup.fd : Set UpperHalfPlane)) := ⟨hfin⟩
  exact Integrable.of_bound hmeas (max C 0) (Eventually.of_forall fun τ => by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (hC (g • τ)).trans (le_max_left _ _))

private lemma peterssonNormSq_congr_reps {N : ℕ} [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2)
    (s : (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) → SL(2, ℤ))
    (hs : ∀ γ, (QuotientGroup.mk (s γ) : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) = γ) :
    peterssonNormSq N (f : UpperHalfPlane → ℂ) =
      letI : Fintype (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) :=
        Subgroup.fintypeQuotientOfFiniteIndex
      ∑ γ : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N,
        ∫ τ in ModularGroup.fd,
          ‖UpperHalfPlane.petersson 2 (f : UpperHalfPlane → ℂ) (f : UpperHalfPlane → ℂ)
            ((s γ)⁻¹ • τ)‖ := by
  unfold peterssonNormSq
  refine Finset.sum_congr rfl fun γ _ => ?_
  refine MeasureTheory.setIntegral_congr_fun ModularGroup.isClosed_fd.measurableSet fun τ _ => ?_
  have hrel : (Quotient.out γ)⁻¹ * s γ ∈ CongruenceSubgroup.Gamma0 N := by
    have hq : (QuotientGroup.mk (Quotient.out γ) : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) =
        QuotientGroup.mk (s γ) := (Quotient.out_eq γ).trans (hs γ).symm
    rwa [QuotientGroup.eq] at hq
  have heq : (s γ)⁻¹ • τ = (((Quotient.out γ)⁻¹ * s γ)⁻¹ : SL(2, ℤ)) •
      ((Quotient.out γ)⁻¹ • τ) := by
    rw [← mul_smul]
    have hmul : ((Quotient.out γ)⁻¹ * s γ)⁻¹ * (Quotient.out γ)⁻¹ = (s γ)⁻¹ := by group
    rw [hmul]
  rw [heq]
  exact (SlashInvariantFormClass.norm_petersson_smul (f := f) (f' := f)
    (Subgroup.mem_map_of_mem _ (inv_mem hrel))).symm

private lemma peterssonNormSq_nonneg {N : ℕ} [NeZero N] (f : UpperHalfPlane → ℂ) :
    0 ≤ peterssonNormSq N f := by
  unfold peterssonNormSq
  exact Finset.sum_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _

private lemma peterssonNormSq_pos_of_ne_zero {N : ℕ} [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) (hf : f ≠ 0) :
    0 < peterssonNormSq N (f : UpperHalfPlane → ℂ) := by
  have hex : ∃ τ₀ : UpperHalfPlane, f τ₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (CuspForm.ext h)
  obtain ⟨τ₀, hτ₀⟩ := hex
  obtain ⟨s, hs⟩ := ModularGroup.exists_smul_mem_fd τ₀
  let q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N := QuotientGroup.mk s
  let g : SL(2, ℤ) := (Quotient.out q)⁻¹
  let φ : UpperHalfPlane → ℝ := fun τ =>
    ‖UpperHalfPlane.petersson 2 (f : UpperHalfPlane → ℂ) (f : UpperHalfPlane → ℂ) (g • τ)‖
  have hrel : (Quotient.out q)⁻¹ * s ∈ CongruenceSubgroup.Gamma0 N := by
    have hq : (QuotientGroup.mk (Quotient.out q) : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) =
        QuotientGroup.mk s := Quotient.out_eq q
    rwa [QuotientGroup.eq] at hq
  have hval_pos : 0 < φ (s • τ₀) := by
    have heq : g • (s • τ₀) = ((Quotient.out q)⁻¹ * s) • τ₀ := by simp [g, mul_smul]
    have hinv : φ (s • τ₀) =
        ‖UpperHalfPlane.petersson 2 (f : UpperHalfPlane → ℂ) (f : UpperHalfPlane → ℂ) τ₀‖ := by
      simp only [φ, heq]
      exact SlashInvariantFormClass.norm_petersson_smul (f := f) (f' := f)
        (Subgroup.mem_map_of_mem _ hrel)
    rw [hinv, norm_petersson_two_self]
    exact sq_pos_of_pos (mul_pos τ₀.im_pos (norm_pos_iff.mpr hτ₀))
  have hφ_cont : Continuous φ := by
    have h1 := UpperHalfPlane.petersson_continuous 2
      (ModularFormClass.continuous f) (ModularFormClass.continuous f)
    exact (h1.comp (continuous_const_smul (g : Matrix.GeneralLinearGroup (Fin 2) ℝ))).norm
  let U : Set UpperHalfPlane := {τ | φ (s • τ₀) / 2 < φ τ}
  have hU_open : IsOpen U := isOpen_lt continuous_const hφ_cont
  have hU_mem : s • τ₀ ∈ U := by change φ (s • τ₀) / 2 < φ (s • τ₀); linarith
  have hs_clos : s • τ₀ ∈ closure ModularGroup.fdo := by
    rwa [← ModularGroup.fd_eq_closure_fdo]
  have hne : (U ∩ ModularGroup.fdo).Nonempty :=
    mem_closure_iff.mp hs_clos U hU_open hU_mem
  have hV_open : IsOpen (U ∩ ModularGroup.fdo) := hU_open.inter ModularGroup.isOpen_fdo
  have hV_sub : U ∩ ModularGroup.fdo ⊆ ModularGroup.fd :=
    Set.inter_subset_right.trans ModularGroup.fdo_subset_fd
  have hvol_pos : 0 < volume (U ∩ ModularGroup.fdo) := volume_open_nonempty_pos hV_open hne
  have hvol_lt : volume (U ∩ ModularGroup.fdo) < ⊤ :=
    lt_of_le_of_lt (measure_mono hV_sub) volume_fd_lt_top
  have hvol_real_pos : 0 < (volume (U ∩ ModularGroup.fdo)).toReal :=
    ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
  have hint_fd : IntegrableOn φ ModularGroup.fd volume := integrableOn_petersson_fd f g
  have hint_V : IntegrableOn φ (U ∩ ModularGroup.fdo) volume := hint_fd.mono_set hV_sub
  have hint_const : IntegrableOn (fun _ : UpperHalfPlane => φ (s • τ₀) / 2)
      (U ∩ ModularGroup.fdo) volume :=
    integrableOn_const hvol_lt.ne
  have hterm_pos : 0 < ∫ τ in ModularGroup.fd, φ τ := by
    have h1 : 0 < (φ (s • τ₀) / 2) * (volume (U ∩ ModularGroup.fdo)).toReal :=
      mul_pos (by linarith) hvol_real_pos
    have h2 : (φ (s • τ₀) / 2) * (volume (U ∩ ModularGroup.fdo)).toReal =
        ∫ _τ in U ∩ ModularGroup.fdo, (φ (s • τ₀) / 2) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    have h3 : (∫ _τ in U ∩ ModularGroup.fdo, (φ (s • τ₀) / 2)) ≤
        ∫ τ in U ∩ ModularGroup.fdo, φ τ := by
      refine MeasureTheory.setIntegral_mono_on hint_const hint_V hV_open.measurableSet ?_
      intro τ hτ
      exact le_of_lt hτ.1
    have h4 : (∫ τ in U ∩ ModularGroup.fdo, φ τ) ≤ ∫ τ in ModularGroup.fd, φ τ :=
      MeasureTheory.setIntegral_mono_set hint_fd
        (Eventually.of_forall fun τ => norm_nonneg _)
        (Eventually.of_forall hV_sub)
    linarith
  unfold peterssonNormSq
  let : Fintype (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) :=
    Subgroup.fintypeQuotientOfFiniteIndex
  have hle :
      (∫ τ in ModularGroup.fd, φ τ) ≤
        ∑ γ : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N,
          ∫ τ in ModularGroup.fd,
            ‖UpperHalfPlane.petersson 2 (f : UpperHalfPlane → ℂ) (f : UpperHalfPlane → ℂ)
              ((Quotient.out γ)⁻¹ • τ)‖ :=
    Finset.single_le_sum
      (f := fun γ : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N =>
        ∫ τ in ModularGroup.fd,
          ‖UpperHalfPlane.petersson 2 (f : UpperHalfPlane → ℂ) (f : UpperHalfPlane → ℂ)
            ((Quotient.out γ)⁻¹ • τ)‖)
      (fun _ _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
      (Finset.mem_univ q)
  exact lt_of_lt_of_le hterm_pos hle

private lemma peterssonNormSq_smul {N : ℕ} [NeZero N] (c : ℂ) (f : UpperHalfPlane → ℂ) :
    peterssonNormSq N (c • f) = ‖c‖ ^ 2 * peterssonNormSq N f := by
  unfold peterssonNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  ext τ
  simp only [UpperHalfPlane.petersson, Pi.smul_apply, smul_eq_mul, map_mul,
    norm_mul, Complex.norm_conj]
  ring

private lemma peterssonNorm_smul {N : ℕ} [NeZero N] (c : ℂ) (f : UpperHalfPlane → ℂ) :
    peterssonNorm N (c • f) = ‖c‖ * peterssonNorm N f := by
  unfold peterssonNorm
  rw [peterssonNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

end PeterssonNorm

section FourierLowerBound

private lemma qExpansion_coeff_div_le_invariantSupNorm {N : ℕ} [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) (n : ℕ) (hn : 1 ≤ n) :
    ‖(UpperHalfPlane.qExpansion 1 f).coeff n‖ / (2 * Real.pi * Real.exp 1 * (n : ℝ)) ≤
      invariantSupNorm (f : UpperHalfPlane → ℂ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have ht_pos : 0 < 1 / (2 * Real.pi * (n : ℝ)) := by positivity
  set t : ℝ := 1 / (2 * Real.pi * (n : ℝ))
  have hper : (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N :
      Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)).strictPeriods :=
    one_mem_strictPeriods_Gamma0 N
  have hint := ModularFormClass.qExpansion_coeff_eq_intervalIntegral f zero_lt_one hper n ht_pos
  simp only [Complex.ofReal_one, div_one, one_mul] at hint
  have hnorm_le :
      ‖(UpperHalfPlane.qExpansion 1 f).coeff n‖ ≤
        ∫ u in (0 : ℝ)..1,
          ‖1 / Function.Periodic.qParam 1 ((u : ℂ) + (t : ℂ) * Complex.I) ^ n *
            f ⟨(u : ℂ) + (t : ℂ) * Complex.I, by simpa using ht_pos⟩‖ := by
    rw [hint]
    exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hpoint : ∀ u : ℝ,
      ‖1 / Function.Periodic.qParam 1 ((u : ℂ) + (t : ℂ) * Complex.I) ^ n *
        f ⟨(u : ℂ) + (t : ℂ) * Complex.I, by simpa using ht_pos⟩‖ ≤
        2 * Real.pi * Real.exp 1 * (n : ℝ) * invariantSupNorm (f : UpperHalfPlane → ℂ) := by
    intro u
    let τ : UpperHalfPlane := ⟨(u : ℂ) + (t : ℂ) * Complex.I, by simpa using ht_pos⟩
    have hτim : τ.im = t := by simp [τ]
    have hqnorm : ‖Function.Periodic.qParam 1 ((u : ℂ) + (t : ℂ) * Complex.I) ^ n‖ =
        Real.exp (-1) := by
      rw [norm_pow, Function.Periodic.norm_qParam, ← Real.exp_nat_mul]
      congr 1
      simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, div_one, t]
      field_simp [Real.pi_ne_zero, hn_pos.ne']
    have hinvq : ‖(1 : ℂ) / Function.Periodic.qParam 1 ((u : ℂ) + (t : ℂ) * Complex.I) ^ n‖ =
        Real.exp 1 := by
      rw [norm_div, norm_one, hqnorm, one_div, Real.exp_neg, inv_inv]
    have hfτ : ‖f τ‖ ≤ invariantSupNorm (f : UpperHalfPlane → ℂ) / t := by
      rw [le_div_iff₀ ht_pos, mul_comm, ← hτim]
      exact le_invariantSupNorm f τ
    rw [norm_mul, hinvq]
    calc
      Real.exp 1 * ‖f τ‖ ≤ Real.exp 1 * (invariantSupNorm (f : UpperHalfPlane → ℂ) / t) :=
        mul_le_mul_of_nonneg_left hfτ (Real.exp_pos 1).le
      _ = 2 * Real.pi * Real.exp 1 * (n : ℝ) * invariantSupNorm (f : UpperHalfPlane → ℂ) := by
        simp only [t, one_div, div_inv_eq_mul]
        ring
  have hcont_int : Continuous (fun u : ℝ =>
      ‖1 / Function.Periodic.qParam 1 ((u : ℂ) + (t : ℂ) * Complex.I) ^ n *
        f ⟨(u : ℂ) + (t : ℂ) * Complex.I, by simpa using ht_pos⟩‖) := by
    have h1 : Continuous (fun u : ℝ =>
        (1 : ℂ) / Function.Periodic.qParam 1 ((u : ℂ) + (t : ℂ) * Complex.I) ^ n) := by
      fun_prop (disch := simp [Function.Periodic.qParam_ne_zero])
    have h2 : Continuous (fun u : ℝ =>
        (⟨(u : ℂ) + (t : ℂ) * Complex.I, by simpa using ht_pos⟩ : UpperHalfPlane)) := by
      rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
      fun_prop
    exact (h1.mul ((ModularFormClass.continuous f).comp h2)).norm
  have hint_le :
      (∫ u in (0 : ℝ)..1,
        ‖1 / Function.Periodic.qParam 1 ((u : ℂ) + (t : ℂ) * Complex.I) ^ n *
          f ⟨(u : ℂ) + (t : ℂ) * Complex.I, by simpa using ht_pos⟩‖) ≤
        2 * Real.pi * Real.exp 1 * (n : ℝ) * invariantSupNorm (f : UpperHalfPlane → ℂ) := by
    calc
      (∫ u in (0 : ℝ)..1, _) ≤
          ∫ _u in (0 : ℝ)..1,
            2 * Real.pi * Real.exp 1 * (n : ℝ) * invariantSupNorm (f : UpperHalfPlane → ℂ) :=
        intervalIntegral.integral_mono zero_le_one
          (hcont_int.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hpoint
      _ = 2 * Real.pi * Real.exp 1 * (n : ℝ) * invariantSupNorm (f : UpperHalfPlane → ℂ) := by
        simp [intervalIntegral.integral_const]
  rw [div_le_iff₀ (by positivity)]
  linarith

end FourierLowerBound

section StrongMultiplicityOne

private lemma upperRightHom_det (x : ℝ) :
    (Matrix.GeneralLinearGroup.upperRightHom x).det.val = 1 := by
  simp [Matrix.GeneralLinearGroup.upperRightHom, Matrix.det_fin_two]

private lemma upperRightHom_smul_coe (x : ℝ) (τ : UpperHalfPlane) :
    ((Matrix.GeneralLinearGroup.upperRightHom x • τ : UpperHalfPlane) : ℂ) = (τ : ℂ) + (x : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [upperRightHom_det]; exact zero_lt_one)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, Matrix.GeneralLinearGroup.upperRightHom]

private lemma slash_upperRightHom (f : UpperHalfPlane → ℂ) (k : ℤ) (x : ℝ) (τ : UpperHalfPlane) :
    (f ∣[k] Matrix.GeneralLinearGroup.upperRightHom x) τ =
      f (Matrix.GeneralLinearGroup.upperRightHom x • τ) := by
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos (by rw [upperRightHom_det]; exact zero_lt_one)]
  simp [UpperHalfPlane.denom, Matrix.GeneralLinearGroup.upperRightHom]

private lemma cuspForm_eq_zero_of_periodic_div {N ℓ : ℕ} [NeZero N]
    (hℓ : 2 ≤ ℓ) (hcop : Nat.Coprime ℓ N)
    (h : CuspForm (CongruenceSubgroup.Gamma0 N) 2)
    (hvanish : ∀ n : ℕ, ¬ ℓ ∣ n → (UpperHalfPlane.qExpansion 1 h).coeff n = 0) :
    h = 0 := by
  have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have hℓne : (ℓ : ℝ) ≠ 0 := hℓpos.ne'
  let t : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.upperRightHom ((1 : ℝ) / (ℓ : ℝ))
  have ht_slash : (h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] t = (h : UpperHalfPlane → ℂ) := by
    ext τ
    rw [slash_upperRightHom]
    have hper := one_mem_strictPeriods_Gamma0 N
    have hsum1 := ModularForm.hasSum_qExpansion h zero_lt_one hper (t • τ)
    have hsum2 := ModularForm.hasSum_qExpansion h zero_lt_one hper τ
    refine hsum1.unique ?_
    refine hsum2.congr_fun fun m => ?_
    by_cases hm : ℓ ∣ m
    · obtain ⟨k, rfl⟩ := hm
      congr 1
      have hcoe := upperRightHom_smul_coe ((1 : ℝ) / (ℓ : ℝ)) τ
      simp only [Function.Periodic.qParam, ofReal_one, div_one, ← Complex.exp_nat_mul]
      rw [show (t • τ : UpperHalfPlane).1 = (τ : ℂ) + ((1 / (ℓ : ℝ) : ℝ) : ℂ) from hcoe]
      have hexp :
          (↑(ℓ * k) : ℂ) * (2 * ↑Real.pi * Complex.I * ((τ : ℂ) + ↑(1 / (ℓ : ℝ)))) =
            (↑(ℓ * k) : ℂ) * (2 * ↑Real.pi * Complex.I * (τ : ℂ)) +
              (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast
        have hℓc : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hℓc]
      rw [hexp, Complex.exp_add, Complex.exp_nat_mul (2 * ↑Real.pi * Complex.I) k,
        Complex.exp_two_pi_mul_I, one_pow, mul_one]
    · rw [hvanish m hm, zero_mul, zero_mul]
  let γ₁ : SL(2, ℤ) := ⟨!![(1 : ℤ), 0; (N : ℤ), 1], by simp [Matrix.det_fin_two]⟩
  have hγ₁ : γ₁ ∈ CongruenceSubgroup.Gamma0 N := by
    rw [CongruenceSubgroup.Gamma0_mem]
    simp [γ₁]
  have hcop_sum : Nat.Coprime (ℓ + N) (ℓ * N) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · exact Nat.coprime_self_add_left.mpr hcop.symm
    · rw [add_comm]
      exact Nat.coprime_self_add_left.mpr hcop
  have hiscop : IsCoprime ((ℓ + N : ℕ) : ℤ) ((ℓ * N : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hcop_sum
  obtain ⟨d, b', hbez⟩ := hiscop
  let b : ℤ := -b'
  have hdet₂ : ((ℓ + N : ℕ) : ℤ) * d - b * ((ℓ * N : ℕ) : ℤ) = 1 := by
    have : d * ((ℓ + N : ℕ) : ℤ) + b' * ((ℓ * N : ℕ) : ℤ) = 1 := hbez
    linarith [show b = -b' from rfl]
  let γ₂ : SL(2, ℤ) :=
    ⟨!![((ℓ + N : ℕ) : ℤ), b; ((ℓ * N : ℕ) : ℤ), d], by
      simpa [Matrix.det_fin_two] using hdet₂⟩
  have hγ₂ : γ₂ ∈ CongruenceSubgroup.Gamma0 N := by
    rw [CongruenceSubgroup.Gamma0_mem]
    simp [γ₂]
  have hγ₂inv_val : ((Matrix.SpecialLinearGroup.mapGL ℝ γ₂)⁻¹).val =
      !![(d : ℝ), -(b : ℝ); -(((ℓ * N : ℕ) : ℤ) : ℝ), (((ℓ + N : ℕ) : ℤ) : ℝ)] := by
    rw [mapGL_inv_eq]
    ext i j
    rw [mapGL_apply, Matrix.SpecialLinearGroup.SL2_inv_expl γ₂]
    fin_cases i <;> fin_cases j <;> simp [γ₂]
  have hγ₁_val : (Matrix.SpecialLinearGroup.mapGL ℝ γ₁).val = !![(1 : ℝ), 0; (N : ℝ), 1] := by
    ext i j
    rw [mapGL_apply]
    fin_cases i <;> fin_cases j <;> simp [γ₁]
  let M : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
    (Matrix.SpecialLinearGroup.mapGL ℝ γ₂)⁻¹ * t * Matrix.SpecialLinearGroup.mapGL ℝ γ₁
  have hM_det : M.det.val = 1 := by
    simp [M, t]
  have hM_val : M.val =
      !![(d : ℝ), -(b : ℝ); -(((ℓ * N : ℕ) : ℤ) : ℝ), (((ℓ + N : ℕ) : ℤ) : ℝ)] *
        !![(1 : ℝ), 1 / (ℓ : ℝ); 0, 1] *
        !![(1 : ℝ), 0; (N : ℝ), 1] := by
    simp only [M, Units.val_mul, hγ₂inv_val, hγ₁_val, t, Matrix.GeneralLinearGroup.upperRightHom_apply]
  have hM_10 : M.val 1 0 = 0 := by
    rw [hM_val]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    field_simp [hℓne]
    ring
  have hM_11 : M.val 1 1 = (ℓ : ℝ) := by
    rw [hM_val]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    field_simp [hℓne]
    ring
  have hM_00 : M.val 0 0 = 1 / (ℓ : ℝ) := by
    have hdetR : (((ℓ : ℝ) + (N : ℝ)) * (d : ℝ) - (b : ℝ) * ((ℓ : ℝ) * (N : ℝ))) = 1 := by
      exact_mod_cast hdet₂
    rw [hM_val]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    field_simp [hℓne]
    linear_combination hdetR
  have hMinv_det : (M⁻¹).det.val = 1 := by
    simp [hM_det]
  have hMinv_10 : (M⁻¹).val 1 0 = 0 := by
    have hmul : (M⁻¹).val * M.val = 1 := by
      simp
    have h10 := congr_fun₂ hmul 1 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hM_00, hM_10, mul_zero, add_zero,
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at h10
    exact (mul_eq_zero.mp h10).resolve_right (one_div_ne_zero hℓne)
  have hMinv_11 : (M⁻¹).val 1 1 = 1 / (ℓ : ℝ) := by
    have hmul : (M⁻¹).val * M.val = 1 := by
      simp
    have h11 := congr_fun₂ hmul 1 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hMinv_10, zero_mul, zero_add, hM_11,
      Matrix.one_apply_eq] at h11
    exact eq_one_div_of_mul_eq_one_left h11
  have hM_slash : (h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] M = (h : UpperHalfPlane → ℂ) := by
    simp only [M, SlashAction.slash_mul]
    have h1 : (h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ γ₂)⁻¹ =
        (h : UpperHalfPlane → ℂ) :=
      SlashInvariantFormClass.slash_action_eq h _ (inv_mem (Subgroup.mem_map_of_mem _ hγ₂))
    have h2 : (h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ₁ =
        (h : UpperHalfPlane → ℂ) :=
      SlashInvariantFormClass.slash_action_eq h _ (Subgroup.mem_map_of_mem _ hγ₁)
    rw [h1, ht_slash, h2]
  have hMinv_slash : (h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] M⁻¹ = (h : UpperHalfPlane → ℂ) := by
    calc
      (h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] M⁻¹ =
          ((h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] M) ∣[(2 : ℤ)] M⁻¹ := by rw [hM_slash]
      _ = (h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (M * M⁻¹) := (SlashAction.slash_mul 2 M M⁻¹ _).symm
      _ = (h : UpperHalfPlane → ℂ) := by simp
  have hpow_slash : ∀ k : ℕ, (h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (M⁻¹ ^ k) = (h : UpperHalfPlane → ℂ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, SlashAction.slash_mul, ih, hMinv_slash]
  have him_step : ∀ τ : UpperHalfPlane, (M⁻¹ • τ).im = (ℓ : ℝ) ^ 2 * τ.im := by
    intro τ
    rw [UpperHalfPlane.im_smul_eq_div_normSq, hMinv_det, abs_one, one_mul]
    have hden : UpperHalfPlane.denom M⁻¹ τ = ((1 / (ℓ : ℝ) : ℝ) : ℂ) := by
      simp [UpperHalfPlane.denom, hMinv_10, hMinv_11]
    rw [hden, Complex.normSq_ofReal]
    field_simp [hℓne]
  have him_pow : ∀ k : ℕ, ∀ τ : UpperHalfPlane, ((M⁻¹ ^ k) • τ).im = (ℓ : ℝ) ^ (2 * k) * τ.im := by
    intro k
    induction k with
    | zero => intro τ; simp
    | succ k ih =>
      intro τ
      rw [pow_succ', mul_smul, him_step, ih]
      ring
  have hpetersson_pow : ∀ k : ℕ, ∀ τ : UpperHalfPlane,
      UpperHalfPlane.petersson 2 (h : UpperHalfPlane → ℂ) (h : UpperHalfPlane → ℂ) ((M⁻¹ ^ k) • τ) =
        UpperHalfPlane.petersson 2 (h : UpperHalfPlane → ℂ) (h : UpperHalfPlane → ℂ) τ := by
    intro k τ
    have hp := UpperHalfPlane.petersson_slash 2 (h : UpperHalfPlane → ℂ) (h : UpperHalfPlane → ℂ) (M⁻¹ ^ k) τ
    rw [hpow_slash k] at hp
    have hdetk : (M⁻¹ ^ k).det.val = 1 := by
      rw [map_pow, Units.val_pow_eq_pow_val, hMinv_det, one_pow]
    rw [hdetk, abs_one, Complex.ofReal_one, one_zpow, one_mul, UpperHalfPlane.σ,
      if_pos (by rw [hdetk]; exact zero_lt_one)] at hp
    exact hp.symm
  ext τ
  have htend_im : Tendsto (fun k : ℕ => ((M⁻¹ ^ k) • τ).im) atTop atTop := by
    simp_rw [him_pow]
    have hgt1 : (1 : ℝ) < (ℓ : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      nlinarith
    have hp2 : Tendsto (fun k : ℕ => ((ℓ : ℝ) ^ 2) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hgt1
    have hmul := hp2.atTop_mul_const τ.im_pos
    refine hmul.congr fun k => ?_
    rw [← pow_mul]
  have htend_atIm : Tendsto (fun k : ℕ => (M⁻¹ ^ k) • τ) atTop UpperHalfPlane.atImInfty :=
    tendsto_comap_iff.mpr htend_im
  have hzero : UpperHalfPlane.IsZeroAtImInfty
      (UpperHalfPlane.petersson 2 (h : UpperHalfPlane → ℂ) (h : UpperHalfPlane → ℂ)) :=
    (CuspFormClass.zero_at_infty h).petersson_isZeroAtImInfty_left 2 _ h
  have htend0 : Tendsto (fun k : ℕ =>
      UpperHalfPlane.petersson 2 (h : UpperHalfPlane → ℂ) (h : UpperHalfPlane → ℂ) ((M⁻¹ ^ k) • τ))
      atTop (nhds 0) :=
    hzero.comp htend_atIm
  have hconst : Tendsto (fun _k : ℕ =>
      UpperHalfPlane.petersson 2 (h : UpperHalfPlane → ℂ) (h : UpperHalfPlane → ℂ) τ)
      atTop (nhds 0) :=
    htend0.congr (fun k => hpetersson_pow k τ)
  have hpeq0 : UpperHalfPlane.petersson 2 (h : UpperHalfPlane → ℂ) (h : UpperHalfPlane → ℂ) τ = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hconst
  have hnorm0 : ‖UpperHalfPlane.petersson 2 (h : UpperHalfPlane → ℂ) (h : UpperHalfPlane → ℂ) τ‖ = 0 := by
    rw [hpeq0, norm_zero]
  rw [norm_petersson_two_self, sq_eq_zero_iff, mul_eq_zero] at hnorm0
  exact norm_eq_zero.mp (hnorm0.resolve_left τ.im_pos.ne')

private lemma isCusp_upperRightHom_rat_smul {N : ℕ} [NeZero N] (q : ℚ) {c : OnePoint ℝ}
    (hc : IsCusp c 𝒮ℒ) :
    IsCusp (Matrix.GeneralLinearGroup.upperRightHom (q : ℝ) • c)
      (CongruenceSubgroup.Gamma0 N : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
  obtain ⟨r, rfl⟩ := hc
  refine ⟨Matrix.GeneralLinearGroup.upperRightHom q • r, ?_⟩
  have hmap : Matrix.GeneralLinearGroup.upperRightHom (q : ℝ) =
      (Matrix.GeneralLinearGroup.upperRightHom q).map (Rat.castHom ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.upperRightHom]
  rw [hmap]
  exact OnePoint.map_smul (Rat.castHom ℝ) (Matrix.GeneralLinearGroup.upperRightHom q) r

private noncomputable def sieveCuspForm {N p : ℕ} [NeZero N] (hp : p.Prime)
    (h : CuspForm (CongruenceSubgroup.Gamma0 N) 2) :
    CuspForm (CongruenceSubgroup.Gamma0 (p ^ 2 * N)) 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2 * N) := ⟨mul_ne_zero (pow_ne_zero 2 hp.ne_zero) (NeZero.ne N)⟩
  let tj : ZMod p → Matrix.GeneralLinearGroup (Fin 2) ℝ :=
    fun j => Matrix.GeneralLinearGroup.upperRightHom ((j.val : ℝ) / (p : ℝ))
  let avgFn : UpperHalfPlane → ℂ :=
    fun τ => ((p : ℂ)⁻¹) * ∑ j : ZMod p, ((h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] tj j) τ
  refine
    { toFun := fun τ => h τ - avgFn τ
      slash_action_eq' := ?_
      holo' := ?_
      zero_at_cusps' := ?_ }
  · intro γ hγ
    rcases hγ with ⟨γ₀, hγ₀, rfl⟩
    have hγ₀_mem : γ₀ ∈ CongruenceSubgroup.Gamma0 (p ^ 2 * N) := hγ₀
    have hγ₀_N : γ₀ ∈ CongruenceSubgroup.Gamma0 N := by
      rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ₀_mem ⊢
      exact dvd_trans (by exact_mod_cast dvd_mul_left N (p ^ 2)) hγ₀_mem
    have hfirst : (h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ₀ =
        (h : UpperHalfPlane → ℂ) :=
      SlashInvariantFormClass.slash_action_eq h _ (Subgroup.mem_map_of_mem _ hγ₀_N)
    have havg_slash : avgFn ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ₀ = avgFn := by
      have hsub_eq : avgFn = ((p : ℂ)⁻¹) • ∑ j : ZMod p,
          ((h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] tj j) := by
        ext τ; simp [avgFn, Finset.sum_apply]
      rw [hsub_eq, ModularForm.smul_slash, UpperHalfPlane.σ,
        if_pos (by simp), ContinuousAlgEquiv.refl_apply, SlashAction.sum_slash]
      congr 1
      have hc_dvd : ((p ^ 2 * N : ℕ) : ℤ) ∣ γ₀ 1 0 := by
        rwa [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ₀_mem
      obtain ⟨c₀, hc₀⟩ := hc_dvd
      have hdet0 : γ₀ 0 0 * γ₀ 1 1 - γ₀ 0 1 * γ₀ 1 0 = 1 := by
        rw [← Matrix.det_fin_two]
        exact γ₀.det_coe
      have had : (γ₀ 0 0 : ZMod p) * (γ₀ 1 1 : ZMod p) = 1 := by
        have hmod := congr_arg (Int.cast : ℤ → ZMod p) hdet0
        have hc0p : (γ₀ 1 0 : ZMod p) = 0 := by
          rw [hc₀]
          push_cast
          simp [pow_two]
        simpa [hc0p] using hmod
      let e : ZMod p ≃ ZMod p :=
        { toFun := fun j => j * (γ₀ 1 1 : ZMod p) ^ 2
          invFun := fun k => k * (γ₀ 0 0 : ZMod p) ^ 2
          left_inv := fun j => by
            calc
              j * (γ₀ 1 1 : ZMod p) ^ 2 * (γ₀ 0 0 : ZMod p) ^ 2 =
                  j * ((γ₀ 0 0 : ZMod p) * (γ₀ 1 1 : ZMod p)) ^ 2 := by ring
              _ = j := by rw [had, one_pow, mul_one]
          right_inv := fun k => by
            calc
              k * (γ₀ 0 0 : ZMod p) ^ 2 * (γ₀ 1 1 : ZMod p) ^ 2 =
                  k * ((γ₀ 0 0 : ZMod p) * (γ₀ 1 1 : ZMod p)) ^ 2 := by ring
              _ = k := by rw [had, one_pow, mul_one] }
      have hγ₀_val : (Matrix.SpecialLinearGroup.mapGL ℝ γ₀).val =
          !![(γ₀ 0 0 : ℝ), (γ₀ 0 1 : ℝ); (γ₀ 1 0 : ℝ), (γ₀ 1 1 : ℝ)] := by
        ext r s
        rw [mapGL_apply]
        fin_cases r <;> fin_cases s <;> rfl
      have hperm : ∀ j : ZMod p,
          ((h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] tj j) ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ₀ =
            (h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] tj (e j) := by
        intro j
        set k : ZMod p := e j
        have hdiv : (p : ℤ) ∣ ((j.val : ℤ) * γ₀ 1 1 - (k.val : ℤ) * γ₀ 0 0) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          simp only [ZMod.natCast_zmod_val, k, e, Equiv.coe_fn_mk]
          calc
            j * (γ₀ 1 1 : ZMod p) - j * (γ₀ 1 1 : ZMod p) ^ 2 * (γ₀ 0 0 : ZMod p) =
                j * (γ₀ 1 1 : ZMod p) * (1 - (γ₀ 0 0 : ZMod p) * (γ₀ 1 1 : ZMod p)) := by ring
            _ = 0 := by rw [had, sub_self, mul_zero]
        obtain ⟨q, hq⟩ := hdiv
        let M₀ : Matrix (Fin 2) (Fin 2) ℤ :=
          !![γ₀ 0 0 + (j.val : ℤ) * (p : ℤ) * (N : ℤ) * c₀,
             γ₀ 0 1 - (j.val : ℤ) * (k.val : ℤ) * (N : ℤ) * c₀ + q;
             (p : ℤ) ^ 2 * (N : ℤ) * c₀,
             γ₀ 1 1 - (k.val : ℤ) * (p : ℤ) * (N : ℤ) * c₀]
        have hM_real :
            M₀.map (Int.cast : ℤ → ℝ) =
              (tj j * Matrix.SpecialLinearGroup.mapGL ℝ γ₀ * (tj k)⁻¹).val := by
          have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          have hcR : (γ₀ 1 0 : ℝ) = (p : ℝ) ^ 2 * (N : ℝ) * (c₀ : ℝ) := by
            have : (γ₀ 1 0 : ℤ) = (p : ℤ) ^ 2 * (N : ℤ) * c₀ := by
              simpa [Nat.cast_mul, Nat.cast_pow] using hc₀
            exact_mod_cast this
          have hqR : (q : ℝ) = ((j.val : ℝ) * (γ₀ 1 1 : ℝ) - (k.val : ℝ) * (γ₀ 0 0 : ℝ)) / (p : ℝ) := by
            have hq' : (p : ℝ) * (q : ℝ) = (j.val : ℝ) * (γ₀ 1 1 : ℝ) - (k.val : ℝ) * (γ₀ 0 0 : ℝ) := by
              exact_mod_cast hq.symm
            field_simp [hpne]
            linarith
          have htk_inv : (tj k)⁻¹ =
              Matrix.GeneralLinearGroup.upperRightHom (-((k.val : ℝ) / (p : ℝ))) :=
            upperRightHom_inv ((k.val : ℝ) / (p : ℝ))
          rw [Units.val_mul, Units.val_mul, hγ₀_val, htk_inv]
          ext r s
          fin_cases r <;> fin_cases s <;>
            simp only [M₀, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
              Matrix.mul_apply, Fin.sum_univ_two, tj,
              Matrix.GeneralLinearGroup.upperRightHom_apply]
          · push_cast; rw [hcR]; field_simp [hpne]; ring
          · push_cast; rw [hcR, hqR]; field_simp [hpne]; ring
          · push_cast; rw [hcR]; ring
          · push_cast; rw [hcR]; field_simp [hpne]; ring
        have hM_det : M₀.det = 1 := by
          have hdetR : (M₀.det : ℝ) = 1 := by
            have h1 : (M₀.map (Int.cast : ℤ → ℝ)).det = (M₀.det : ℝ) := by
              simpa using (RingHom.map_det (Int.castRingHom ℝ) M₀).symm
            rw [← h1, hM_real]
            have hdet_prod : (tj j * Matrix.SpecialLinearGroup.mapGL ℝ γ₀ * (tj k)⁻¹).det.val = 1 := by
              simp [tj]
            exact hdet_prod
          exact_mod_cast hdetR
        let m : SL(2, ℤ) := ⟨M₀, hM_det⟩
        have hm : m ∈ CongruenceSubgroup.Gamma0 N := by
          rw [CongruenceSubgroup.Gamma0_mem]
          simp [m, M₀]
        have hmeq : Matrix.SpecialLinearGroup.mapGL ℝ m =
            tj j * Matrix.SpecialLinearGroup.mapGL ℝ γ₀ * (tj k)⁻¹ := by
          apply Units.ext
          ext r s
          rw [mapGL_apply]
          exact congr_fun₂ hM_real r s
        rw [← SlashAction.slash_mul]
        have hfactor : tj j * Matrix.SpecialLinearGroup.mapGL ℝ γ₀ =
            Matrix.SpecialLinearGroup.mapGL ℝ m * tj k := by
          rw [hmeq, inv_mul_cancel_right]
        rw [hfactor, SlashAction.slash_mul,
          SlashInvariantFormClass.slash_action_eq h _ (Subgroup.mem_map_of_mem _ hm)]
      simp_rw [hperm]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    have hdiff : (fun τ => h τ - avgFn τ) = (h : UpperHalfPlane → ℂ) + (-avgFn) := by
      ext τ; simp [sub_eq_add_neg]
    rw [hdiff, SlashAction.add_slash, SlashAction.neg_slash, hfirst, havg_slash]
  · have hholo_avg : MDiff avgFn := by
      have h1 : MDiff (fun τ : UpperHalfPlane =>
          ∑ j : ZMod p, ((h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] tj j) τ) := by
        have hsum : (fun τ : UpperHalfPlane =>
            ∑ j : ZMod p, ((h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] tj j) τ) =
            ∑ j : ZMod p, ((h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] tj j) := by
          ext τ; simp [Finset.sum_apply]
        rw [hsum]
        refine Finset.sum_induction _ (fun g : UpperHalfPlane → ℂ => MDiff g)
          (fun _ _ ha hb => ha.add hb) (fun _ => mdifferentiableAt_const) ?_
        intro j _
        exact (ModularFormClass.holo h).slash 2 (tj j)
      exact h1.const_smul ((p : ℂ)⁻¹)
    exact (ModularFormClass.holo h).sub hholo_avg
  · intro c hc
    have hc_SL : IsCusp c 𝒮ℒ := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    have hc_N : IsCusp c
        (CongruenceSubgroup.Gamma0 N : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr hc_SL
    have hzero_h : OnePoint.IsZeroAt c (h : UpperHalfPlane → ℂ) 2 := h.zero_at_cusps' hc_N
    have hzero_term : ∀ j : ZMod p,
        OnePoint.IsZeroAt c ((h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] tj j) 2 := by
      intro j
      rw [← OnePoint.IsZeroAt.smul_iff]
      have htj_eq : tj j = Matrix.GeneralLinearGroup.upperRightHom (((j.val : ℚ) / (p : ℚ) : ℚ) : ℝ) := by
        dsimp only [tj]
        congr 1
        push_cast
        rfl
      rw [htj_eq]
      exact h.zero_at_cusps' (isCusp_upperRightHom_rat_smul ((j.val : ℚ) / (p : ℚ)) hc_SL)
    have hzero_sum : OnePoint.IsZeroAt c
        (∑ j : ZMod p, ((h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] tj j)) 2 := by
      refine Finset.sum_induction _ (fun g => OnePoint.IsZeroAt c g 2)
        (fun _ _ ha hb => ha.add hb) ?_ (fun j _ => hzero_term j)
      intro g _
      rw [SlashAction.zero_slash]
      exact tendsto_const_nhds
    have hzero_avg : OnePoint.IsZeroAt c avgFn 2 := by
      intro g hg
      have hsub_eq : avgFn = ((p : ℂ)⁻¹) • ∑ j : ZMod p,
          ((h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] tj j) := by
        ext τ; simp [avgFn, Finset.sum_apply]
      rw [hsub_eq, ModularForm.smul_slash]
      have hz := hzero_sum g hg
      rw [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter] at hz ⊢
      have hsm := hz.const_smul (UpperHalfPlane.σ g ((p : ℂ)⁻¹))
      rw [smul_zero] at hsm
      exact hsm
    intro g hg
    have hdiff : (fun τ => h τ - avgFn τ) = (h : UpperHalfPlane → ℂ) + (-avgFn) := by
      ext τ; simp [sub_eq_add_neg]
    rw [hdiff, SlashAction.add_slash, SlashAction.neg_slash]
    have hz1 := hzero_h g hg
    have hz2 := hzero_avg g hg
    rw [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter] at hz1 hz2 ⊢
    have hadd := hz1.add hz2.neg
    rw [neg_zero, add_zero] at hadd
    exact hadd

private lemma root_of_unity_sum {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (∑ j ∈ Finset.range p,
        Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (p : ℂ))) =
      if p ∣ m then (p : ℂ) else 0 := by
  have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) / (p : ℂ))
  have hterm : ∀ j : ℕ,
      Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (p : ℂ)) = ζ ^ j := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  split_ifs with hdiv
  · obtain ⟨k, rfl⟩ := hdiv
    have hζ : ζ = 1 := by
      simp only [ζ]
      have hexp : 2 * ↑Real.pi * Complex.I * ((p * k : ℕ) : ℂ) / (p : ℂ) =
          (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast
        field_simp [hpne]
      rw [hexp, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    simp [hζ]
  · have hζ_ne : ζ ≠ 1 := by
      intro hζ
      rw [Complex.exp_eq_one_iff] at hζ
      obtain ⟨k, hk⟩ := hζ
      have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hmk : (m : ℂ) = (k : ℂ) * (p : ℂ) := by
        have h1 : (2 * ↑Real.pi * Complex.I) * ((m : ℂ) / (p : ℂ)) =
            (2 * ↑Real.pi * Complex.I) * (k : ℂ) := by
          calc
            (2 * ↑Real.pi * Complex.I) * ((m : ℂ) / (p : ℂ)) =
                2 * ↑Real.pi * Complex.I * (m : ℂ) / (p : ℂ) := by ring
            _ = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := hk
            _ = (2 * ↑Real.pi * Complex.I) * (k : ℂ) := by ring
        have h2 := mul_left_cancel₀ h2pi h1
        exact (div_eq_iff hpne).mp h2
      have hmkZ : (m : ℤ) = k * (p : ℤ) := by exact_mod_cast hmk
      have hdvdZ : (p : ℤ) ∣ (m : ℤ) := ⟨k, by linarith⟩
      exact hdiv (Int.ofNat_dvd.mp hdvdZ)
    have hζp : ζ ^ p = 1 := by
      rw [← Complex.exp_nat_mul]
      have hexp : (p : ℂ) * (2 * ↑Real.pi * Complex.I * (m : ℂ) / (p : ℂ)) =
          (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        field_simp [hpne]
      rw [hexp, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [geom_sum_eq hζ_ne, hζp, sub_self, zero_div]

private lemma sieveCuspForm_qExpansion_coeff {N p : ℕ} [NeZero N] (hp : p.Prime)
    (h : CuspForm (CongruenceSubgroup.Gamma0 N) 2) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (sieveCuspForm hp h)).coeff m =
      if p ∣ m then 0 else (UpperHalfPlane.qExpansion 1 h).coeff m := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2 * N) := ⟨mul_ne_zero (pow_ne_zero 2 hp.ne_zero) (NeZero.ne N)⟩
  let c : ℕ → ℂ := fun n => if p ∣ n then 0 else (UpperHalfPlane.qExpansion 1 h).coeff n
  suffices hsum : ∀ τ : UpperHalfPlane,
      HasSum (fun n : ℕ => c n • Function.Periodic.qParam 1 τ ^ n) (sieveCuspForm hp h τ) by
    exact (ModularFormClass.qExpansion_coeff_unique zero_lt_one
      (one_mem_strictPeriods_Gamma0 (p ^ 2 * N)) hsum m).symm
  intro τ
  have hper := one_mem_strictPeriods_Gamma0 N
  have hsum_h : HasSum (fun n : ℕ => (UpperHalfPlane.qExpansion 1 h).coeff n *
      Function.Periodic.qParam 1 τ ^ n) (h τ) :=
    ModularForm.hasSum_qExpansion h zero_lt_one hper τ
  have hsum_j : ∀ j : ZMod p,
      HasSum (fun n : ℕ =>
        (UpperHalfPlane.qExpansion 1 h).coeff n *
          Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (j.val : ℂ) / (p : ℂ)) *
          Function.Periodic.qParam 1 τ ^ n)
        (((h : UpperHalfPlane → ℂ) ∣[(2 : ℤ)]
          Matrix.GeneralLinearGroup.upperRightHom ((j.val : ℝ) / (p : ℝ))) τ) := by
    intro j
    rw [slash_upperRightHom]
    have hs := ModularForm.hasSum_qExpansion h zero_lt_one hper
      (Matrix.GeneralLinearGroup.upperRightHom ((j.val : ℝ) / (p : ℝ)) • τ)
    refine hs.congr_fun fun n => ?_
    have hcoe := upperRightHom_smul_coe ((j.val : ℝ) / (p : ℝ)) τ
    simp only [Function.Periodic.qParam, ofReal_one, div_one, ← Complex.exp_nat_mul]
    rw [hcoe]
    have hexp :
        (n : ℂ) * (2 * ↑Real.pi * Complex.I * ((τ : ℂ) + ↑((j.val : ℝ) / (p : ℝ)))) =
          2 * ↑Real.pi * Complex.I * (n : ℂ) * (j.val : ℂ) / (p : ℂ) +
            (n : ℂ) * (2 * ↑Real.pi * Complex.I * (τ : ℂ)) := by
      push_cast
      ring
    rw [hexp, Complex.exp_add]
    ring
  have hsum_fin := hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (ZMod p))) => hsum_j j
  have hsum_scaled := hsum_fin.mul_left ((p : ℂ)⁻¹)
  have hsum_sub := hsum_h.sub hsum_scaled
  refine hsum_sub.congr_fun fun n => ?_
  have hsum_zmod :
      (∑ j : ZMod p,
        Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (j.val : ℂ) / (p : ℂ))) =
        ∑ j ∈ Finset.range p,
          Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (j : ℂ) / (p : ℂ)) := by
    refine Finset.sum_bij (fun (j : ZMod p) _ => j.val)
      (fun j _ => Finset.mem_range.mpr (ZMod.val_lt j))
      (fun _ _ _ _ hval => ZMod.val_injective p hval)
      (fun b hb => ⟨(b : ZMod p), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩)
      (fun _ _ => rfl)
  have hfactor :
      (UpperHalfPlane.qExpansion 1 h).coeff n * Function.Periodic.qParam 1 τ ^ n -
        (p : ℂ)⁻¹ * ∑ j : ZMod p,
          (UpperHalfPlane.qExpansion 1 h).coeff n *
            Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (j.val : ℂ) / (p : ℂ)) *
            Function.Periodic.qParam 1 τ ^ n =
        (UpperHalfPlane.qExpansion 1 h).coeff n *
          (1 - (p : ℂ)⁻¹ * ∑ j : ZMod p,
            Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (j.val : ℂ) / (p : ℂ))) *
          Function.Periodic.qParam 1 τ ^ n := by
    have hpull :
        (∑ j : ZMod p,
          (UpperHalfPlane.qExpansion 1 h).coeff n *
            Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (j.val : ℂ) / (p : ℂ)) *
            Function.Periodic.qParam 1 τ ^ n) =
          (UpperHalfPlane.qExpansion 1 h).coeff n *
            (∑ j : ZMod p,
              Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (j.val : ℂ) / (p : ℂ))) *
            Function.Periodic.qParam 1 τ ^ n := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hpull]
    ring
  rw [hfactor, hsum_zmod, root_of_unity_sum hp n]
  have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  simp only [c, smul_eq_mul]
  split_ifs <;> simp [hpne]

private lemma cuspForm_eq_zero_of_coeff_vanish_away :
    ∀ (S : Finset ℕ) (N : ℕ) [NeZero N],
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ N) →
      ∀ h : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        (∀ n : ℕ, (∀ p ∈ S, ¬ p ∣ n) → (UpperHalfPlane.qExpansion 1 h).coeff n = 0) →
        h = 0 := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro N _ _ h hvanish
    have hq0 : UpperHalfPlane.qExpansion 1 (h : ModularForm (CongruenceSubgroup.Gamma0 N) 2) = 0 := by
      ext n
      simpa using hvanish n (fun p hp => False.elim (Finset.notMem_empty p hp))
    have hm0 := (ModularForm.qExpansion_eq_zero_iff zero_lt_one (one_mem_strictPeriods_Gamma0 N)
      (h : ModularForm (CongruenceSubgroup.Gamma0 N) 2)).mp hq0
    ext τ
    exact congr_fun (congr_arg DFunLike.coe hm0) τ
  | insert p S' hpS' ih =>
    intro N _ hS h hvanish
    have hp : p.Prime := (hS p (Finset.mem_insert_self p S')).1
    have hpN : ¬ p ∣ N := (hS p (Finset.mem_insert_self p S')).2
    have : NeZero (p ^ 2 * N) := ⟨mul_ne_zero (pow_ne_zero 2 hp.ne_zero) (NeZero.ne N)⟩
    have hS' : ∀ q ∈ S', q.Prime ∧ ¬ q ∣ p ^ 2 * N := by
      intro q hq
      have hq' := hS q (Finset.mem_insert_of_mem hq)
      refine ⟨hq'.1, fun hdvd => ?_⟩
      rcases hq'.1.dvd_mul.mp hdvd with hqp2 | hqN
      · have hqp : q ∣ p := hq'.1.dvd_of_dvd_pow hqp2
        have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq'.1 hp).mp hqp
        exact hpS' (hqeq ▸ hq)
      · exact hq'.2 hqN
    have h1_zero : sieveCuspForm hp h = 0 := by
      refine ih (p ^ 2 * N) hS' (sieveCuspForm hp h) ?_
      intro n hn
      rw [sieveCuspForm_qExpansion_coeff hp h n]
      split_ifs with hpn
      · rfl
      · refine hvanish n ?_
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact hpn
        · exact hn q hq'
    have hvan_p : ∀ n : ℕ, ¬ p ∣ n → (UpperHalfPlane.qExpansion 1 h).coeff n = 0 := by
      intro n hpn
      have h0 : (UpperHalfPlane.qExpansion 1 (sieveCuspForm hp h)).coeff n = 0 := by
        rw [h1_zero]
        change (UpperHalfPlane.qExpansion 1 (0 : UpperHalfPlane → ℂ)).coeff n = 0
        rw [UpperHalfPlane.qExpansion_zero]
        rfl
      rwa [sieveCuspForm_qExpansion_coeff hp h n, if_neg hpn] at h0
    exact cuspForm_eq_zero_of_periodic_div hp.two_le (hp.coprime_iff_not_dvd.mpr hpN) h hvan_p

end StrongMultiplicityOne

section HeckeReconstruction

private lemma primePowerHecke_eq_coeff {N : ℕ} [NeZero N]
    {f : CuspForm (CongruenceSubgroup.Gamma0 N) 2} (hf : IsWeight2HeckeEigenform N f)
    {p : ℕ} (hp : p.Prime) {t : ℂ} (ht : t = (UpperHalfPlane.qExpansion 1 f).coeff p) :
    ∀ k : ℕ, primePowerHecke N p t k = (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) := by
  obtain ⟨ha1, _, hgood, hbad⟩ := hf
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simpa [primePowerHecke] using ha1.symm
    | 1 => simpa [primePowerHecke] using ht
    | m + 2 =>
      simp only [primePowerHecke]
      have ihm1 : primePowerHecke N p t (m + 1) = (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (m + 1)) :=
        ih (m + 1) (by omega)
      have ihm : primePowerHecke N p t m = (UpperHalfPlane.qExpansion 1 f).coeff (p ^ m) :=
        ih m (by omega)
      split_ifs with hpN
      · rw [ihm1, ht, ← hbad p hp hpN (m + 1)]
      · rw [ihm1, ihm, ht, ← hgood p hp hpN m]

private lemma heckeCoeff_eq_coeff_away {N : ℕ} [NeZero N]
    {f : CuspForm (CongruenceSubgroup.Gamma0 N) 2} (hf : IsWeight2HeckeEigenform N f)
    {S : Finset ℕ} {ap : ℕ → ℂ}
    (hap : ∀ p : ℕ, p.Prime → p ∉ S → ap p = (UpperHalfPlane.qExpansion 1 f).coeff p) :
    ∀ n : ℕ, (∀ p ∈ S, ¬ p ∣ n) →
      heckeCoeff N ap n = (UpperHalfPlane.qExpansion 1 f).coeff n := by
  intro n hn
  by_cases hn0 : n = 0
  · subst hn0
    rw [heckeCoeff, if_pos rfl]
    exact (CuspFormClass.qExpansion_coeff_zero f zero_lt_one (one_mem_strictPeriods_Gamma0 N)).symm
  · rw [heckeCoeff, if_neg hn0]
    have hprod_eq :
        ∏ p ∈ n.primeFactors, primePowerHecke N p (ap p) (n.factorization p) =
          ∏ p ∈ n.primeFactors, (UpperHalfPlane.qExpansion 1 f).coeff (p ^ n.factorization p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hpS : p ∉ S := fun hmem => hn p hmem hpdvd
      exact primePowerHecke_eq_coeff hf hprime (hap p hprime hpS) (n.factorization p)
    rw [hprod_eq]
    have hmult := hf.2.1
    have ha1 := hf.1
    have hprod_mul : ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime) →
        (∏ p ∈ T, (UpperHalfPlane.qExpansion 1 f).coeff (p ^ n.factorization p)) =
          (UpperHalfPlane.qExpansion 1 f).coeff (∏ p ∈ T, p ^ n.factorization p) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simpa using ha1.symm
      | insert p T' hpT' ihT =>
        intro hT
        rw [Finset.prod_insert hpT', Finset.prod_insert hpT', ihT (fun q hq => hT q (Finset.mem_insert_of_mem hq))]
        have hcop : Nat.Coprime (p ^ n.factorization p) (∏ q ∈ T', q ^ n.factorization q) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          refine Nat.Coprime.pow _ _ ?_
          have hp' := hT p (Finset.mem_insert_self p T')
          have hq' := hT q (Finset.mem_insert_of_mem hq)
          exact (Nat.coprime_primes hp' hq').mpr (fun heq => hpT' (heq ▸ hq))
        exact (hmult _ _ hcop).symm
    rw [hprod_mul n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)]
    have hfac : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self hn0
    rw [hfac]

private lemma heckeEigenform_eq_of_eq_away {N : ℕ} [NeZero N]
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ N)
    {f₁ f₂ : CuspForm (CongruenceSubgroup.Gamma0 N) 2}
    (hf₁ : IsWeight2HeckeEigenform N f₁) (hf₂ : IsWeight2HeckeEigenform N f₂)
    (heq : ∀ p : ℕ, p.Prime → p ∉ S →
      (UpperHalfPlane.qExpansion 1 f₁).coeff p = (UpperHalfPlane.qExpansion 1 f₂).coeff p) :
    f₁ = f₂ := by
  have hsub : f₁ - f₂ = 0 := by
    refine cuspForm_eq_zero_of_coeff_vanish_away S N hS (f₁ - f₂) ?_
    intro n hn
    have hcoe : (⇑(f₁ - f₂) : UpperHalfPlane → ℂ) = ⇑f₁ - ⇑f₂ := rfl
    have hcoeff_sub :
        (UpperHalfPlane.qExpansion 1 (⇑f₁ - ⇑f₂)).coeff n =
          (UpperHalfPlane.qExpansion 1 f₁).coeff n - (UpperHalfPlane.qExpansion 1 f₂).coeff n := by
      have hq := ModularForm.qExpansion_sub zero_lt_one (one_mem_strictPeriods_Gamma0 N) f₁ f₂
      exact congr_arg (PowerSeries.coeff n) hq
    rw [hcoe, hcoeff_sub]
    have h1 := heckeCoeff_eq_coeff_away hf₁ (S := S)
      (ap := fun p => (UpperHalfPlane.qExpansion 1 f₁).coeff p) (fun _ _ _ => rfl) n hn
    have h2 := heckeCoeff_eq_coeff_away hf₂ (S := S)
      (ap := fun p => (UpperHalfPlane.qExpansion 1 f₁).coeff p) (fun p hp hpS => heq p hp hpS) n hn
    rw [← h1, ← h2, sub_self]
  exact sub_eq_zero.mp hsub

end HeckeReconstruction

section GaloisExtraction

private lemma frobeniusInertiaTrace_unramified {E : Type} [Field E]
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) E)
    (ι : E →+* ℂ)
    (I : Subgroup (Field.absoluteGaloisGroup ℚ))
    (frob : Field.absoluteGaloisGroup ℚ)
    (hunram : ∀ σ ∈ I, ρ σ = 1) :
    frobeniusInertiaTrace ρ ι I frob =
      ι (Matrix.trace ((ρ frob : Matrix.GeneralLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E)) := by
  unfold frobeniusInertiaTrace
  set A : Matrix (Fin 2) (Fin 2) E := (ρ frob : Matrix.GeneralLinearGroup (Fin 2) E).val
  set V := inertiaFixedSubmodule ρ I
  have hVtop : V = ⊤ := by
    ext v
    simp only [V, inertiaFixedSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_top, iff_true]
    intro σ hσ
    rw [hunram σ hσ]
    simp
  have hstab : ∀ v ∈ V, Matrix.toLin' A v ∈ V := fun _ _ => by simp [hVtop]
  rw [dif_pos hstab]
  congr 1
  let e : V ≃ₗ[E] (Fin 2 → E) := (LinearEquiv.ofEq V ⊤ hVtop).trans Submodule.topEquiv
  have hconj : e.conj ((Matrix.toLin' A).restrict hstab) = Matrix.toLin' A := by
    ext v
    simp [e, LinearEquiv.conj_apply]
  have htr := LinearMap.trace_conj' ((Matrix.toLin' A).restrict hstab) e
  rw [hconj, Matrix.trace_toLin'_eq] at htr
  exact htr.symm

private lemma heckeQSeries_eq_of_eigenform {N : ℕ} [NeZero N]
    {f : CuspForm (CongruenceSubgroup.Gamma0 N) 2} (hf : IsWeight2HeckeEigenform N f)
    (τ : UpperHalfPlane) :
    heckeQSeries N (fun p => (UpperHalfPlane.qExpansion 1 f).coeff p) τ = f τ := by
  have hcoeff : ∀ n : ℕ,
      heckeCoeff N (fun p => (UpperHalfPlane.qExpansion 1 f).coeff p) n =
        (UpperHalfPlane.qExpansion 1 f).coeff n := fun n =>
    heckeCoeff_eq_coeff_away hf (S := ∅) (fun _ _ _ => rfl) n
      (fun _ hp => False.elim (Finset.notMem_empty _ hp))
  unfold heckeQSeries
  simp_rw [hcoeff]
  exact (ModularForm.hasSum_qExpansion f zero_lt_one (one_mem_strictPeriods_Gamma0 N) τ).tsum_eq

end GaloisExtraction

end OMA.P_mo_389978

theorem OMA.solution : type_of% @OMA.S_mo_389978.main := by
  intro N _
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro f
    refine ⟨OMA.P_mo_389978.unbounded_norm_of_ne_zero f,
      fun γ hγ τ => OMA.P_mo_389978.weighted_norm_gamma0_inv f hγ τ,
      OMA.P_mo_389978.bddAbove_weighted_norm f,
      OMA.P_mo_389978.le_invariantSupNorm f,
      OMA.P_mo_389978.exists_max_weighted_norm f,
      OMA.P_mo_389978.peterssonNormSq_congr_reps f,
      OMA.P_mo_389978.peterssonNormSq_nonneg (f : UpperHalfPlane → ℂ),
      fun hf => ⟨Real.sqrt_pos.mpr (OMA.P_mo_389978.peterssonNormSq_pos_of_ne_zero f hf),
        OMA.P_mo_389978.invariantSupNorm_pos_of_ne_zero f hf⟩,
      fun c => ⟨OMA.P_mo_389978.invariantSupNorm_smul c (f : UpperHalfPlane → ℂ),
        OMA.P_mo_389978.peterssonNorm_smul c (f : UpperHalfPlane → ℂ)⟩,
      ?_⟩
    intro hf
    set r : ℝ := OMA.S_mo_389978.peterssonNorm N (f : UpperHalfPlane → ℂ)
    have hrpos : 0 < r := Real.sqrt_pos.mpr (OMA.P_mo_389978.peterssonNormSq_pos_of_ne_zero f hf)
    have hrc : ‖((r : ℂ)⁻¹)‖ = r⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hrpos.le]
    have hcoe : (((((r : ℂ)⁻¹) • f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) :
        UpperHalfPlane → ℂ)) = ((r : ℂ)⁻¹) • (f : UpperHalfPlane → ℂ) := rfl
    refine ⟨?_, ?_⟩
    · rw [hcoe, OMA.P_mo_389978.peterssonNorm_smul, hrc, inv_mul_cancel₀ hrpos.ne']
    · rw [hcoe, OMA.P_mo_389978.invariantSupNorm_smul, hrc, inv_mul_eq_div]
  · -- Part 2
    intro f n hn
    exact OMA.P_mo_389978.qExpansion_coeff_div_le_invariantSupNorm f n hn
  · -- Part 3
    intro S hS
    exact ⟨OMA.P_mo_389978.cuspForm_eq_zero_of_coeff_vanish_away S N hS,
      fun f₁ f₂ hf₁ hf₂ heq => OMA.P_mo_389978.heckeEigenform_eq_of_eq_away hS hf₁ hf₂ heq⟩
  · -- Part 4
    intro E _ ρ ι I frob
    refine ⟨fun p hunram => OMA.P_mo_389978.frobeniusInertiaTrace_unramified ρ ι (I p) (frob p) hunram, ?_⟩
    intro S hS f hf hmatch
    set apAll : ℕ → ℂ := fun p => (UpperHalfPlane.qExpansion 1 f).coeff p
    set apGal : ℕ → ℂ := fun p => OMA.S_mo_389978.frobeniusInertiaTrace ρ ι (I p) (frob p)
    have hall_coeff : ∀ n : ℕ,
        OMA.S_mo_389978.heckeCoeff N apAll n = (UpperHalfPlane.qExpansion 1 f).coeff n := fun n =>
      OMA.P_mo_389978.heckeCoeff_eq_coeff_away hf (S := ∅) (fun _ _ _ => rfl) n
        (fun _ hp => False.elim (Finset.notMem_empty _ hp))
    have hall_series : ∀ τ : UpperHalfPlane,
        OMA.S_mo_389978.heckeQSeries N apAll τ = f τ :=
      OMA.P_mo_389978.heckeQSeries_eq_of_eigenform hf
    have hall_fun : OMA.S_mo_389978.heckeQSeries N apAll = (f : UpperHalfPlane → ℂ) :=
      funext hall_series
    have hall_norm : OMA.S_mo_389978.normalizedMaxFromAllTraces N apAll =
        OMA.S_mo_389978.invariantSupNorm (f : UpperHalfPlane → ℂ) /
          OMA.S_mo_389978.peterssonNorm N (f : UpperHalfPlane → ℂ) := by
      unfold OMA.S_mo_389978.normalizedMaxFromAllTraces
      rw [hall_fun]
    have hgal_coeff : ∀ n : ℕ, (∀ p ∈ S, ¬ p ∣ n) →
        OMA.S_mo_389978.heckeCoeff N apGal n = (UpperHalfPlane.qExpansion 1 f).coeff n :=
      OMA.P_mo_389978.heckeCoeff_eq_coeff_away hf hmatch
    refine ⟨hall_coeff, hall_series, hall_norm, hgal_coeff, ?_, ?_⟩
    · intro n hn hncop
      rw [hgal_coeff n hncop]
      exact OMA.P_mo_389978.qExpansion_coeff_div_le_invariantSupNorm f n hn
    · intro g ⟨c, hgc⟩ hg1
      have hex : ∃ f' : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
          OMA.S_mo_389978.IsWeight2HeckeEigenform N f' ∧
          (∀ p : ℕ, p.Prime → p ∉ S → (UpperHalfPlane.qExpansion 1 f').coeff p = apGal p) :=
        ⟨f, hf, fun p hp hpS => (hmatch p hp hpS).symm⟩
      have hextract : OMA.S_mo_389978.extractNormalizedMax N S apGal =
          OMA.S_mo_389978.invariantSupNorm (f : UpperHalfPlane → ℂ) /
            OMA.S_mo_389978.peterssonNorm N (f : UpperHalfPlane → ℂ) := by
        unfold OMA.S_mo_389978.extractNormalizedMax
        rw [dif_pos hex]
        have huniq : hex.choose = f :=
          OMA.P_mo_389978.heckeEigenform_eq_of_eq_away hS hex.choose_spec.1 hf
            (fun p hp hpS => (hex.choose_spec.2 p hp hpS).trans (hmatch p hp hpS))
        rw [huniq]
      have hcoe_g : (g : UpperHalfPlane → ℂ) = c • (f : UpperHalfPlane → ℂ) := by
        rw [hgc]; rfl
      have hc_norm : ‖c‖ = (OMA.S_mo_389978.peterssonNorm N (f : UpperHalfPlane → ℂ))⁻¹ := by
        have h1 : ‖c‖ * OMA.S_mo_389978.peterssonNorm N (f : UpperHalfPlane → ℂ) = 1 := by
          simpa [hcoe_g, OMA.P_mo_389978.peterssonNorm_smul] using hg1
        exact eq_inv_of_mul_eq_one_left h1
      have hg_sup : OMA.S_mo_389978.invariantSupNorm (g : UpperHalfPlane → ℂ) =
          OMA.S_mo_389978.invariantSupNorm (f : UpperHalfPlane → ℂ) /
            OMA.S_mo_389978.peterssonNorm N (f : UpperHalfPlane → ℂ) := by
        rw [hcoe_g, OMA.P_mo_389978.invariantSupNorm_smul, hc_norm, inv_mul_eq_div]
      refine ⟨hextract.trans hg_sup.symm, hextract.trans hall_norm.symm, ?_⟩
      obtain ⟨τ₀, hτ₀⟩ := OMA.P_mo_389978.exists_max_weighted_norm g
      exact ⟨τ₀, hτ₀.trans (hg_sup.trans hextract.symm)⟩
