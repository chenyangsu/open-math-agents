import OMAStatements.S_mo_495194

/-!
# Proof of OMA.S_mo_495194.main (Negative resolution of MathOverflow 495194)

Credit: @chenyangsu (following @ihor-sokoliuk, note #701654)
-/

namespace Mo495194Proof

open OMA.S_mo_495194 WeierstrassCurve

noncomputable section

/-! ## Part 1: Base DVR C[[t]], Fraction Field C((t)), and Quadratic Extension C[[u]] / C((u)) -/

private lemma embedR_apply (f : BaseDVR) :
    embedR f = PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries ℂ) f :=
  congrFun (PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X_pow (R := ℂ) two_ne_zero)) f

private lemma coeff_embedR_even (f : BaseDVR) (m : ℕ) :
    PowerSeries.coeff (2 * m) (embedR f) = PowerSeries.coeff m f := by
  rw [embedR_apply]
  change MvPowerSeries.coeff (Finsupp.single () (2 * m))
    (PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries ℂ) f) = PowerSeries.coeff m f
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.X_pow (R := ℂ) two_ne_zero)]
  rw [finsum_eq_single _ m]
  · have hpow : (PowerSeries.X ^ 2 : PowerSeries ℂ) ^ m = PowerSeries.X ^ (2 * m) := by
      rw [← pow_mul]
    rw [hpow]
    change PowerSeries.coeff m f * PowerSeries.coeff (2 * m) (PowerSeries.X ^ (2 * m)) = _
    rw [PowerSeries.coeff_X_pow]
    simp
  · intro d hd
    have hpow : (PowerSeries.X ^ 2 : PowerSeries ℂ) ^ d = PowerSeries.X ^ (2 * d) := by
      rw [← pow_mul]
    rw [hpow]
    change PowerSeries.coeff d f * PowerSeries.coeff (2 * m) (PowerSeries.X ^ (2 * d)) = 0
    rw [PowerSeries.coeff_X_pow]
    have hne : 2 * m ≠ 2 * d := by omega
    simp [hne]

private lemma coeff_embedR_odd (f : BaseDVR) (m : ℕ) :
    PowerSeries.coeff (2 * m + 1) (embedR f) = 0 := by
  rw [embedR_apply]
  change MvPowerSeries.coeff (Finsupp.single () (2 * m + 1))
    (PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries ℂ) f) = 0
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.X_pow (R := ℂ) two_ne_zero)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  have hpow : (PowerSeries.X ^ 2 : PowerSeries ℂ) ^ d = PowerSeries.X ^ (2 * d) := by
    rw [← pow_mul]
  rw [hpow]
  change PowerSeries.coeff d f * PowerSeries.coeff (2 * m + 1) (PowerSeries.X ^ (2 * d)) = 0
  rw [PowerSeries.coeff_X_pow]
  have hne : 2 * m + 1 ≠ 2 * d := by omega
  simp [hne]

private lemma embedR_injective : Function.Injective embedR := by
  intro f g hfg
  ext m
  have h := congrArg (PowerSeries.coeff (2 * m)) hfg
  rwa [coeff_embedR_even, coeff_embedR_even] at h

private lemma embedK_coeff_even (x : BaseField) (m : ℤ) :
    (embedK x).coeff (2 * m) = x.coeff m := by
  change (HahnSeries.embDomain
    ⟨⟨mulTwoAddHom, fun a b h => by simp [mulTwoAddHom] at h; omega⟩,
      fun {a b} => by simp [mulTwoAddHom]⟩ x).coeff (2 * m) = x.coeff m
  have h := HahnSeries.embDomain_coeff (f := ⟨⟨mulTwoAddHom,
    fun a b h => by simp [mulTwoAddHom] at h; omega⟩,
    fun {a b} => by simp [mulTwoAddHom]⟩) (x := x) (a := m)
  simpa [mulTwoAddHom] using h

private lemma embedK_coeff_odd (x : BaseField) (m : ℤ) :
    (embedK x).coeff (2 * m + 1) = 0 := by
  change (HahnSeries.embDomain
    ⟨⟨mulTwoAddHom, fun a b h => by simp [mulTwoAddHom] at h; omega⟩,
      fun {a b} => by simp [mulTwoAddHom]⟩ x).coeff (2 * m + 1) = 0
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨k, hk⟩
  simp [mulTwoAddHom] at hk
  omega

private lemma embedK_injective : Function.Injective embedK := by
  intro x y hxy
  ext m
  have h := congrArg (fun z : BaseField => z.coeff (2 * m)) hxy
  rwa [embedK_coeff_even, embedK_coeff_even] at h

private lemma ofPowerSeries_coeff_of_lt_zero (f : BaseDVR) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ ℂ f).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨k, hk⟩
  change (k : ℤ) = n at hk
  omega

private lemma ofPowerSeries_embedR (f : BaseDVR) :
    HahnSeries.ofPowerSeries ℤ ℂ (embedR f) = embedK (HahnSeries.ofPowerSeries ℤ ℂ f) := by
  ext n
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega, embedK_coeff_even]
    rcases lt_or_ge m 0 with hlt | hge
    · rw [ofPowerSeries_coeff_of_lt_zero _ (by omega), ofPowerSeries_coeff_of_lt_zero _ hlt]
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hge
      rw [show (2 : ℤ) * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring]
      rw [LaurentSeries.coeff_coe_powerSeries, coeff_embedR_even]
      exact (LaurentSeries.coeff_coe_powerSeries f k).symm
  · rw [embedK_coeff_odd]
    rcases lt_or_ge (2 * m + 1) 0 with hlt | hge
    · exact ofPowerSeries_coeff_of_lt_zero _ hlt
    · have hm : 0 ≤ m := by omega
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [show (2 : ℤ) * (k : ℤ) + 1 = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring]
      rw [LaurentSeries.coeff_coe_powerSeries, coeff_embedR_odd]

private lemma ofPowerSeries_sigmaR (f : BaseDVR) :
    HahnSeries.ofPowerSeries ℤ ℂ (sigmaR f) = sigmaL (HahnSeries.ofPowerSeries ℤ ℂ f) := by
  ext n
  rcases lt_or_ge n 0 with hlt | hge
  · change (HahnSeries.ofPowerSeries ℤ ℂ (sigmaR f)).coeff n =
      (-1 : ℂ) ^ n * (HahnSeries.ofPowerSeries ℤ ℂ f).coeff n
    rw [ofPowerSeries_coeff_of_lt_zero _ hlt, ofPowerSeries_coeff_of_lt_zero _ hlt, mul_zero]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hge
    change (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale (-1 : ℂ) f)).coeff (k : ℤ) =
      (-1 : ℂ) ^ (k : ℤ) * (HahnSeries.ofPowerSeries ℤ ℂ f).coeff (k : ℤ)
    rw [LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
        PowerSeries.coeff_rescale, zpow_natCast]

private lemma sigmaR_fixed_iff (f : BaseDVR) : sigmaR f = f ↔ f ∈ Set.range embedR := by
  constructor
  · intro hf
    refine ⟨PowerSeries.mk (fun k => PowerSeries.coeff (2 * k) f), ?_⟩
    ext n
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega, coeff_embedR_even, PowerSeries.coeff_mk]
    · rw [coeff_embedR_odd]
      have h := congrArg (PowerSeries.coeff (2 * m + 1)) hf
      change PowerSeries.coeff (2 * m + 1) (PowerSeries.rescale (-1 : ℂ) f) = _ at h
      rw [PowerSeries.coeff_rescale, Odd.neg_one_pow ⟨m, rfl⟩] at h
      linear_combination h / 2
  · rintro ⟨g, rfl⟩
    ext n
    change PowerSeries.coeff n (PowerSeries.rescale (-1 : ℂ) (embedR g)) = _
    rw [PowerSeries.coeff_rescale]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega, Even.neg_one_pow ⟨m, by omega⟩, one_mul]
    · rw [coeff_embedR_odd, mul_zero]

private lemma sigmaL_fixed_iff (x : BaseField) : sigmaL x = x ↔ x ∈ Set.range embedK := by
  constructor
  · intro hx
    let y : BaseField :=
      { coeff := fun k => x.coeff (2 * k)
        isPWO_support' := by
          rw [Set.isPWO_iff_exists_monotone_subseq]
          intro f hf
          have hf' : ∀ n, 2 * f n ∈ x.support := fun n => hf n
          obtain ⟨φ, hmono⟩ := Set.isPWO_iff_exists_monotone_subseq.mp x.isPWO_support' (fun n => 2 * f n) hf'
          refine ⟨φ, fun a b hab => ?_⟩
          have h2 : 2 * f (φ a) ≤ 2 * f (φ b) := hmono hab
          dsimp
          omega }
    refine ⟨y, ?_⟩
    ext n
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega, embedK_coeff_even]
    · rw [embedK_coeff_odd]
      have h := congrArg (fun z : BaseField => z.coeff (2 * m + 1)) hx
      change (-1 : ℂ) ^ (2 * m + 1) * x.coeff (2 * m + 1) = x.coeff (2 * m + 1) at h
      have hneg : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
        rw [zpow_add₀ (by norm_num), zpow_one, zpow_mul]
        norm_num
      rw [hneg] at h
      linear_combination h / 2
  · rintro ⟨y, rfl⟩
    ext n
    change (-1 : ℂ) ^ n * (embedK y).coeff n = (embedK y).coeff n
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega, zpow_mul]
      norm_num
    · rw [embedK_coeff_odd, mul_zero]

private lemma sigmaDual_fst (z : DualNumber ℂ) : (sigmaDual z).fst = z.fst := by
  simp [sigmaDual]

private lemma sigmaDual_snd (z : DualNumber ℂ) : (sigmaDual z).snd = -z.snd := by
  simp [sigmaDual]

private lemma modU2_fst (f : BaseDVR) : (modU2 f).fst = PowerSeries.coeff 0 f := by
  change (TrivSqZeroExt.inl (PowerSeries.coeff 0 f) +
    TrivSqZeroExt.inr (PowerSeries.coeff 1 f)).fst = PowerSeries.coeff 0 f
  simp

private lemma modU2_snd (f : BaseDVR) : (modU2 f).snd = PowerSeries.coeff 1 f := by
  change (TrivSqZeroExt.inl (PowerSeries.coeff 0 f) +
    TrivSqZeroExt.inr (PowerSeries.coeff 1 f)).snd = PowerSeries.coeff 1 f
  simp

lemma part1 :
    IsDiscreteValuationRing BaseDVR ∧
    IsFractionRing BaseDVR BaseField ∧
    RingHom.ker (PowerSeries.constantCoeff (R := ℂ)) = IsLocalRing.maximalIdeal BaseDVR ∧
    Function.Surjective (PowerSeries.constantCoeff (R := ℂ)) ∧
    Function.Injective embedR ∧
    Function.Injective embedK ∧
    embedR PowerSeries.X = PowerSeries.X ^ 2 ∧
    (∀ f : BaseDVR,
      HahnSeries.ofPowerSeries ℤ ℂ (embedR f) = embedK (HahnSeries.ofPowerSeries ℤ ℂ f)) ∧
    (∀ f : BaseDVR, sigmaR (sigmaR f) = f) ∧
    sigmaR ≠ RingEquiv.refl BaseDVR ∧
    (∀ x : BaseField, sigmaL (sigmaL x) = x) ∧
    sigmaL ≠ RingEquiv.refl BaseField ∧
    (∀ f : BaseDVR,
      HahnSeries.ofPowerSeries ℤ ℂ (sigmaR f) = sigmaL (HahnSeries.ofPowerSeries ℤ ℂ f)) ∧
    (∀ f : BaseDVR, sigmaR f = f ↔ f ∈ Set.range embedR) ∧
    (∀ x : BaseField, sigmaL x = x ↔ x ∈ Set.range embedK) ∧
    Function.Surjective modU2 ∧
    RingHom.ker modU2 = Ideal.span {embedR PowerSeries.X} ∧
    (∀ f : BaseDVR, modU2 (sigmaR f) = sigmaDual (modU2 f)) := by
  have hembedX : embedR PowerSeries.X = PowerSeries.X ^ 2 := by
    rw [embedR_apply]
    exact PowerSeries.subst_X (PowerSeries.HasSubst.X_pow (R := ℂ) two_ne_zero)
  refine ⟨inferInstance, inferInstance, ?_, ?_, embedR_injective, embedK_injective, hembedX,
    ofPowerSeries_embedR, sigmaR.left_inv, ?_, sigmaL.left_inv, ?_, ofPowerSeries_sigmaR,
    sigmaR_fixed_iff, sigmaL_fixed_iff, ?_, ?_, ?_⟩
  · ext f
    rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]
  · intro c
    exact ⟨PowerSeries.C c, PowerSeries.constantCoeff_C c⟩
  · intro h
    have hX := congrArg (fun e : BaseDVR ≃+* BaseDVR => PowerSeries.coeff 1 (e PowerSeries.X)) h
    change PowerSeries.coeff 1 (PowerSeries.rescale (-1 : ℂ) PowerSeries.X) =
      PowerSeries.coeff 1 PowerSeries.X at hX
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_one_X] at hX
    norm_num at hX
  · intro h
    have hX := congrArg (fun e : BaseField ≃+* BaseField => (e (HahnSeries.single 1 1)).coeff 1) h
    change (-1 : ℂ) ^ (1 : ℤ) * (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff 1 =
      (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff 1 at hX
    simp at hX
    norm_num at hX
  · intro z
    refine ⟨PowerSeries.C z.fst + PowerSeries.C z.snd * PowerSeries.X, ?_⟩
    ext
    · simp [modU2, PowerSeries.coeff_zero_eq_constantCoeff]
    · simp [modU2, PowerSeries.coeff_C, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
  · rw [hembedX]
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    constructor
    · intro hf m hm
      have h0 : PowerSeries.coeff 0 f = 0 := by
        have := congrArg TrivSqZeroExt.fst hf
        simpa [modU2] using this
      have h1 : PowerSeries.coeff 1 f = 0 := by
        have := congrArg TrivSqZeroExt.snd hf
        simpa [modU2] using this
      interval_cases m <;> assumption
    · intro hf
      ext
      · rw [modU2_fst, TrivSqZeroExt.fst_zero]
        exact hf 0 (by omega)
      · rw [modU2_snd, TrivSqZeroExt.snd_zero]
        exact hf 1 (by omega)
  · intro f
    ext
    · rw [modU2_fst, sigmaDual_fst, modU2_fst]
      change PowerSeries.coeff 0 (PowerSeries.rescale (-1 : ℂ) f) = PowerSeries.coeff 0 f
      rw [PowerSeries.coeff_rescale]; simp
    · rw [modU2_snd, sigmaDual_snd, modU2_snd]
      change PowerSeries.coeff 1 (PowerSeries.rescale (-1 : ℂ) f) = -(PowerSeries.coeff 1 f)
      rw [PowerSeries.coeff_rescale]; simp

/-! ## Part 2: Good Reduction over R', Distinct j-Invariants, Non-Isomorphism, and Aut Orders -/

private lemma hasGoodReduction_shortCurve {a₂ a₄ : ℤ}
    (hΔ_unit : IsUnit (shortCurve a₂ a₄ BaseDVR).Δ) :
    (shortCurve a₂ a₄ BaseField).HasGoodReduction BaseDVR := by
  have hbc : (shortCurve a₂ a₄ BaseDVR)⁄BaseField = shortCurve a₂ a₄ BaseField := by
    ext <;> simp [shortCurve, WeierstrassCurve.baseChange, map_intCast]
  have hint : (shortCurve a₂ a₄ BaseField).IsIntegral BaseDVR :=
    ⟨⟨shortCurve a₂ a₄ BaseDVR, hbc.symm⟩⟩
  have hΔ : (shortCurve a₂ a₄ BaseField).Δ =
      algebraMap BaseDVR BaseField (shortCurve a₂ a₄ BaseDVR).Δ := by
    rw [← hbc, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hval : IsDedekindDomain.HeightOneSpectrum.valuation BaseField
      (IsDiscreteValuationRing.maximalIdeal BaseDVR) (shortCurve a₂ a₄ BaseField).Δ = 1 := by
    rw [hΔ]
    have hle := IsDedekindDomain.HeightOneSpectrum.valuation_le_one
      (K := BaseField) (IsDiscreteValuationRing.maximalIdeal BaseDVR) (shortCurve a₂ a₄ BaseDVR).Δ
    have hnotlt : ¬ (IsDedekindDomain.HeightOneSpectrum.valuation BaseField
        (IsDiscreteValuationRing.maximalIdeal BaseDVR)
        (algebraMap BaseDVR BaseField (shortCurve a₂ a₄ BaseDVR).Δ) < 1) := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
      intro hmem
      exact (IsLocalRing.maximalIdeal.isMaximal BaseDVR).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hmem hΔ_unit)
    exact le_antisymm hle (not_lt.mp hnotlt)
  have hmin : (shortCurve a₂ a₄ BaseField).IsMinimal BaseDVR := by
    refine ⟨⟨by simpa only [one_smul] using hint, fun C hC _ => ?_⟩⟩
    simp only [WeierstrassCurve.valuation_Δ_aux]
    have hint1 : ((1 : VariableChange BaseField) • shortCurve a₂ a₄ BaseField).IsIntegral BaseDVR := by
      simpa only [one_smul] using hint
    rw [dif_pos hC, dif_pos hint1]
    change IsDedekindDomain.HeightOneSpectrum.valuation BaseField
      (IsDiscreteValuationRing.maximalIdeal BaseDVR) (C • shortCurve a₂ a₄ BaseField).Δ ≤
      IsDedekindDomain.HeightOneSpectrum.valuation BaseField
      (IsDiscreteValuationRing.maximalIdeal BaseDVR) ((1 : VariableChange BaseField) • shortCurve a₂ a₄ BaseField).Δ
    rw [one_smul, hval]
    obtain ⟨r, hr⟩ := WeierstrassCurve.Δ_integral_of_isIntegral BaseDVR (C • shortCurve a₂ a₄ BaseField)
    rw [← hr]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ r
  exact ⟨hval⟩

private lemma curveE_j : (curveE ℂ).j = 1728 := by
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
  have hΔ : (curveE ℂ).Δ = 64 := by
    simp [curveE, shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  have hc4 : (curveE ℂ).c₄ = 48 := by
    simp [curveE, shortCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    norm_num
  rw [hΔ, hc4]; norm_num

private lemma curveE'_j : (curveE' ℂ).j = 287496 := by
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
  have hΔ : (curveE' ℂ).Δ = 512 := by
    simp [curveE', shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  have hc4 : (curveE' ℂ).c₄ = 528 := by
    simp [curveE', shortCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    norm_num
  rw [hΔ, hc4]; norm_num

private lemma aut_card_curveE :
    Nat.card { C : WeierstrassCurve.VariableChange ℂ // C • curveE ℂ = curveE ℂ } = 4 := by
  open scoped Classical in
  let uI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  let S : Finset (WeierstrassCurve.VariableChange ℂ) :=
    {⟨1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨uI, -2, 0, 0⟩, ⟨-uI, -2, 0, 0⟩}
  have hmem : ∀ C : WeierstrassCurve.VariableChange ℂ, C • curveE ℂ = curveE ℂ ↔ C ∈ S := by
    intro C
    constructor
    · intro hC
      have ha1 := congrArg WeierstrassCurve.a₁ hC
      have ha2 := congrArg WeierstrassCurve.a₂ hC
      have ha3 := congrArg WeierstrassCurve.a₃ hC
      have ha4 := congrArg WeierstrassCurve.a₄ hC
      simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
        curveE, shortCurve, Int.cast_ofNat, zero_add, add_zero, mul_zero, sub_zero] at ha1 ha2 ha3 ha4
      have hu : (C.u : ℂ) ≠ 0 := C.u.ne_zero
      have hui : ((C.u⁻¹ : ℂˣ) : ℂ) = (C.u : ℂ)⁻¹ := Units.val_inv_eq_inv_val C.u
      rw [hui] at ha1 ha2 ha3 ha4
      have hs : C.s = 0 := by
        have : (C.u : ℂ)⁻¹ * (2 * C.s) = 0 := ha1
        have h2s : 2 * C.s = 0 := (mul_eq_zero.mp this).resolve_left (inv_ne_zero hu)
        linear_combination h2s / 2
      have ht : C.t = 0 := by
        have : (C.u : ℂ)⁻¹ ^ 3 * (2 * C.t) = 0 := ha3
        have h2t : 2 * C.t = 0 := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 (inv_ne_zero hu))
        linear_combination h2t / 2
      rw [hs] at ha2
      rw [hs, ht] at ha4
      simp only [zero_pow two_ne_zero, sub_zero, mul_zero] at ha2 ha4
      have hr : C.r = (C.u : ℂ) ^ 2 - 1 := by
        field_simp [hu] at ha2
        linear_combination ha2
      have hu4 : (C.u : ℂ) ^ 4 = 1 := by
        have h4 : 2 + 6 * C.r + 3 * C.r ^ 2 = 2 * (C.u : ℂ) ^ 4 := by
          field_simp [hu] at ha4; linear_combination ha4
        rw [hr] at h4
        linear_combination h4
      have hfac : ((C.u : ℂ) - 1) * ((C.u : ℂ) + 1) * ((C.u : ℂ) - Complex.I) *
          ((C.u : ℂ) + Complex.I) = 0 := by
        linear_combination hu4 + (1 - (C.u : ℂ) ^ 2) * Complex.I_sq
      simp only [mul_eq_zero] at hfac
      rcases hfac with (((h1 | h1) | h1) | h1)
      · have hcu : C.u = 1 := Units.ext (sub_eq_zero.mp h1)
        have hcr : C.r = 0 := by rw [hr, hcu]; norm_num
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        left; ext <;> simp [hcu, hcr, hs, ht]
      · have hcu : C.u = -1 := Units.ext (eq_neg_of_add_eq_zero_left h1)
        have hcr : C.r = 0 := by rw [hr, hcu]; norm_num
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        right; left; ext <;> simp [hcu, hcr, hs, ht]
      · have hcu : C.u = uI := Units.ext (sub_eq_zero.mp h1)
        have hcr : C.r = -2 := by rw [hr, hcu]; simp [uI, Complex.I_sq]; norm_num
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        right; right; left; ext <;> simp [hcu, hcr, hs, ht]
      · have hcu : C.u = -uI := Units.ext (eq_neg_of_add_eq_zero_left h1)
        have hcr : C.r = -2 := by rw [hr, hcu]; simp [uI, Complex.I_sq]; norm_num
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        right; right; right; ext <;> simp [hcu, hcr, hs, ht]
    · intro hC
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl | rfl
      · exact one_smul _ _
      · ext <;> (simp [variableChange_def, curveE, shortCurve]; try norm_num)
      · ext <;> simp [variableChange_def, curveE, shortCurve, uI, Units.val_inv_eq_inv_val] <;> (ring_nf; try norm_num [Complex.I_sq])
      · ext <;> simp [variableChange_def, curveE, shortCurve, uI, Units.val_inv_eq_inv_val] <;> ring_nf
  have heq : { C : WeierstrassCurve.VariableChange ℂ | C • curveE ℂ = curveE ℂ } = (S : Set _) := by
    ext C; exact hmem C
  change Nat.card { C : WeierstrassCurve.VariableChange ℂ | C • curveE ℂ = curveE ℂ } = 4
  rw [heq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have h12 : (⟨1, 0, 0, 0⟩ : VariableChange ℂ) ≠ ⟨-1, 0, 0, 0⟩ := by
    intro h; have := congrArg (fun C : VariableChange ℂ => (C.u : ℂ)) h; simp at this; norm_num at this
  have h13 : (⟨1, 0, 0, 0⟩ : VariableChange ℂ) ≠ ⟨uI, -2, 0, 0⟩ := by
    intro h; have := congrArg VariableChange.r h; norm_num at this
  have h14 : (⟨1, 0, 0, 0⟩ : VariableChange ℂ) ≠ ⟨-uI, -2, 0, 0⟩ := by
    intro h; have := congrArg VariableChange.r h; norm_num at this
  have h23 : (⟨-1, 0, 0, 0⟩ : VariableChange ℂ) ≠ ⟨uI, -2, 0, 0⟩ := by
    intro h; have := congrArg VariableChange.r h; norm_num at this
  have h24 : (⟨-1, 0, 0, 0⟩ : VariableChange ℂ) ≠ ⟨-uI, -2, 0, 0⟩ := by
    intro h; have := congrArg VariableChange.r h; norm_num at this
  have h34 : (⟨uI, -2, 0, 0⟩ : VariableChange ℂ) ≠ ⟨-uI, -2, 0, 0⟩ := by
    intro h; have := congrArg (fun C : VariableChange ℂ => (C.u : ℂ)) h
    simp [uI] at this; exact Complex.I_ne_zero (by linear_combination this / 2)
  simp [S, h12, h13, h14, h23, h24, h34]

private lemma aut_card_curveE' :
    Nat.card { C : WeierstrassCurve.VariableChange ℂ // C • curveE' ℂ = curveE' ℂ } = 2 := by
  open scoped Classical in
  let S : Finset (WeierstrassCurve.VariableChange ℂ) := {⟨1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩}
  have hmem : ∀ C : WeierstrassCurve.VariableChange ℂ, C • curveE' ℂ = curveE' ℂ ↔ C ∈ S := by
    intro C
    constructor
    · intro hC
      have ha1 := congrArg WeierstrassCurve.a₁ hC
      have ha2 := congrArg WeierstrassCurve.a₂ hC
      have ha3 := congrArg WeierstrassCurve.a₃ hC
      have ha4 := congrArg WeierstrassCurve.a₄ hC
      have ha6 := congrArg WeierstrassCurve.a₆ hC
      simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
        variableChange_a₆, curveE', shortCurve, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
        zero_add, add_zero, mul_zero, sub_zero] at ha1 ha2 ha3 ha4 ha6
      have hu : (C.u : ℂ) ≠ 0 := C.u.ne_zero
      have hui : ((C.u⁻¹ : ℂˣ) : ℂ) = (C.u : ℂ)⁻¹ := Units.val_inv_eq_inv_val C.u
      rw [hui] at ha1 ha2 ha3 ha4 ha6
      have hs : C.s = 0 := by
        have h2s : 2 * C.s = 0 := (mul_eq_zero.mp ha1).resolve_left (inv_ne_zero hu)
        linear_combination h2s / 2
      have ht : C.t = 0 := by
        have h2t : 2 * C.t = 0 := (mul_eq_zero.mp ha3).resolve_left (pow_ne_zero 3 (inv_ne_zero hu))
        linear_combination h2t / 2
      rw [hs] at ha2
      rw [hs, ht] at ha4
      rw [ht] at ha6
      simp only [zero_pow two_ne_zero, sub_zero, mul_zero] at ha2 ha4 ha6
      have hr : C.r = 2 - 2 * (C.u : ℂ) ^ 2 := by
        have h2 : -6 + 3 * C.r = -6 * (C.u : ℂ) ^ 2 := by
          field_simp [hu] at ha2; linear_combination ha2
        linear_combination h2 / 3
      have hu4 : (C.u : ℂ) ^ 4 = 1 := by
        have h4 : 1 - 12 * C.r + 3 * C.r ^ 2 = (C.u : ℂ) ^ 4 := by
          field_simp [hu] at ha4; linear_combination ha4
        rw [hr] at h4
        linear_combination h4 / 11
      have h6 : C.r - 6 * C.r ^ 2 + C.r ^ 3 = 0 := by
        have := (mul_eq_zero.mp ha6).resolve_left (pow_ne_zero 6 (inv_ne_zero hu))
        linear_combination this
      have hu2 : (C.u : ℂ) ^ 2 = 1 := by
        rw [hr] at h6
        have hsq : ((C.u : ℂ) ^ 2 - 1) * ((C.u : ℂ) ^ 2 + 1) = 0 := by linear_combination hu4
        rcases mul_eq_zero.mp hsq with h | h
        · exact sub_eq_zero.mp h
        · have hu2neg : (C.u : ℂ) ^ 2 = -1 := eq_neg_of_add_eq_zero_left h
          rw [hu2neg] at h6
          norm_num at h6
      have hcr : C.r = 0 := by rw [hr, hu2]; norm_num
      have hfac : ((C.u : ℂ) - 1) * ((C.u : ℂ) + 1) = 0 := by linear_combination hu2
      rcases mul_eq_zero.mp hfac with h | h
      · have hcu : C.u = 1 := Units.ext (sub_eq_zero.mp h)
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        left; ext <;> simp [hcu, hcr, hs, ht]
      · have hcu : C.u = -1 := Units.ext (eq_neg_of_add_eq_zero_left h)
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        right; ext <;> simp [hcu, hcr, hs, ht]
    · intro hC
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · exact one_smul _ _
      · ext <;> (simp [variableChange_def, curveE', shortCurve]; try norm_num)
  have heq : { C : WeierstrassCurve.VariableChange ℂ | C • curveE' ℂ = curveE' ℂ } = (S : Set _) := by
    ext C; exact hmem C
  change Nat.card { C : WeierstrassCurve.VariableChange ℂ | C • curveE' ℂ = curveE' ℂ } = 2
  rw [heq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have h12 : (⟨1, 0, 0, 0⟩ : VariableChange ℂ) ≠ ⟨-1, 0, 0, 0⟩ := by
    intro h; have := congrArg (fun C : VariableChange ℂ => (C.u : ℂ)) h; simp at this; norm_num at this
  simp [S, h12]

lemma part2 :
    (curveE BaseField).HasGoodReduction BaseDVR ∧
    (curveE' BaseField).HasGoodReduction BaseDVR ∧
    (curveE ℂ).j = 1728 ∧
    (curveE' ℂ).j = 287496 ∧
    (curveE ℂ).j ≠ (curveE' ℂ).j ∧
    (¬ ∃ C : WeierstrassCurve.VariableChange ℂ, C • curveE ℂ = curveE' ℂ) ∧
    Nat.card { C : WeierstrassCurve.VariableChange ℂ // C • curveE ℂ = curveE ℂ } = 4 ∧
    Nat.card { C : WeierstrassCurve.VariableChange ℂ // C • curveE' ℂ = curveE' ℂ } = 2 := by
  have hΔE : IsUnit (curveE BaseDVR).Δ := by
    have h : (curveE BaseDVR).Δ = PowerSeries.C (64 : ℂ) := by
      have h1 : (curveE BaseDVR).Δ = (64 : BaseDVR) := by
        simp [curveE, shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
      rw [h1]; exact (map_ofNat (PowerSeries.C (R := ℂ)) 64).symm
    rw [h]
    exact (IsUnit.mk0 (64 : ℂ) (by norm_num)).map (PowerSeries.C (R := ℂ))
  have hΔE' : IsUnit (curveE' BaseDVR).Δ := by
    have h : (curveE' BaseDVR).Δ = PowerSeries.C (512 : ℂ) := by
      have h1 : (curveE' BaseDVR).Δ = (512 : BaseDVR) := by
        simp [curveE', shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
      rw [h1]; exact (map_ofNat (PowerSeries.C (R := ℂ)) 512).symm
    rw [h]
    exact (IsUnit.mk0 (512 : ℂ) (by norm_num)).map (PowerSeries.C (R := ℂ))
  have hjne : (curveE ℂ).j ≠ (curveE' ℂ).j := by rw [curveE_j, curveE'_j]; norm_num
  refine ⟨hasGoodReduction_shortCurve hΔE, hasGoodReduction_shortCurve hΔE', curveE_j, curveE'_j,
    hjne, ?_, aut_card_curveE, aut_card_curveE'⟩
  rintro ⟨C, hC⟩
  have hjeq : (C • curveE ℂ).j = (curveE' ℂ).j := by
    congr 1
  rw [WeierstrassCurve.variableChange_j] at hjeq
  exact hjne hjeq

/-! ## Part 3: Dual 2-Isogenies f : E -> E' and g : E' -> E and Pic^0 Duality -/

private lemma shortCurve_equation_iff {a₂ a₄ : ℤ} {F : Type*} [Field F] {x y : F} :
    (shortCurve a₂ a₄ F).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + (a₂ : F) * x ^ 2 + (a₄ : F) * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [shortCurve]

private lemma shortCurve_negY {a₂ a₄ : ℤ} {F : Type*} [Field F] (x y : F) :
    (shortCurve a₂ a₄ F).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, shortCurve]

private lemma shortCurve_neg_some {a₂ a₄ : ℤ} {F : Type*} [Field F] {x y : F}
    {h : (shortCurve a₂ a₄ F).toAffine.Nonsingular x y} :
    -(WeierstrassCurve.Affine.Point.some x y h) =
      WeierstrassCurve.Affine.Point.some x (-y) (by
        have hn := (WeierstrassCurve.Affine.nonsingular_neg (W' := (shortCurve a₂ a₄ F).toAffine) x y).mpr h
        rwa [shortCurve_negY] at hn) := by
  rw [WeierstrassCurve.Affine.Point.neg_some]
  congr 1
  exact shortCurve_negY x y

private lemma shortCurve_slope_ne {a₂ a₄ : ℤ} {F : Type*} [Field F] [DecidableEq F]
    {x₁ y₁ x₂ y₂ : F} (hne : x₁ ≠ x₂) :
    (shortCurve a₂ a₄ F).toAffine.slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne hne]

private lemma shortCurve_slope_eq {a₂ a₄ : ℤ} {F : Type*} [Field F] [DecidableEq F]
    {x y : F} (hy : y ≠ -y) :
    (shortCurve a₂ a₄ F).toAffine.slope x x y y =
      (3 * x ^ 2 + 2 * (a₂ : F) * x + (a₄ : F)) / (2 * y) := by
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by rwa [shortCurve_negY])]
  rw [shortCurve_negY]
  simp only [shortCurve, zero_mul, sub_zero]
  ring

private lemma shortCurve_addX {a₂ a₄ : ℤ} {F : Type*} [Field F] (x₁ x₂ l : F) :
    (shortCurve a₂ a₄ F).toAffine.addX x₁ x₂ l = l ^ 2 - (a₂ : F) - x₁ - x₂ := by
  simp [WeierstrassCurve.Affine.addX, shortCurve]

private lemma shortCurve_addY {a₂ a₄ : ℤ} {F : Type*} [Field F] (x₁ x₂ y₁ l : F) :
    (shortCurve a₂ a₄ F).toAffine.addY x₁ x₂ y₁ l = -(l * (l ^ 2 - (a₂ : F) - x₁ - x₂ - x₁) + y₁) := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, shortCurve]
  ring

private lemma mapShortPoint_add {a₂ a₄ : ℤ} {F K : Type*} [Field F] [Field K]
    [DecidableEq F] [DecidableEq K] [(shortCurve a₂ a₄ K).IsElliptic] (φ : F →+* K)
    (P Q : (shortCurve a₂ a₄ F).toAffine.Point) :
    mapShortPoint a₂ a₄ φ (P + Q) = mapShortPoint a₂ a₄ φ P + mapShortPoint a₂ a₄ φ Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change mapShortPoint a₂ a₄ φ (0 + Q) = 0 + mapShortPoint a₂ a₄ φ Q; simp
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · change mapShortPoint a₂ a₄ φ (.some x₁ y₁ h₁ + 0) = mapShortPoint a₂ a₄ φ (.some x₁ y₁ h₁) + 0; simp
  by_cases hxy : x₁ = x₂ ∧ y₁ = (shortCurve a₂ a₄ F).toAffine.negY x₂ y₂
  · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    simp only [mapShortPoint]
    rw [WeierstrassCurve.Affine.Point.add_of_Y_eq (congrArg φ hxy.1)]
    rw [shortCurve_negY] at hxy ⊢
    rw [hxy.2, map_neg]
  · rw [WeierstrassCurve.Affine.Point.add_some hxy]
    have hxy' : ¬(φ x₁ = φ x₂ ∧ φ y₁ = (shortCurve a₂ a₄ K).toAffine.negY (φ x₂) (φ y₂)) := by
      rintro ⟨hx, hy⟩
      apply hxy
      refine ⟨φ.injective hx, ?_⟩
      rw [shortCurve_negY] at hy ⊢
      exact φ.injective (by simpa [map_neg] using hy)
    simp only [mapShortPoint, WeierstrassCurve.Affine.Point.add_some hxy',
      WeierstrassCurve.Affine.Point.some.injEq]
    have hsl : φ ((shortCurve a₂ a₄ F).toAffine.slope x₁ x₂ y₁ y₂) =
        (shortCurve a₂ a₄ K).toAffine.slope (φ x₁) (φ x₂) (φ y₁) (φ y₂) := by
      by_cases hx : x₁ = x₂
      · subst hx
        have hy : y₁ ≠ (shortCurve a₂ a₄ F).toAffine.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
        have hy12 : y₁ = y₂ := by
          have heq1 := shortCurve_equation_iff.mp h₁.1
          have heq2 := shortCurve_equation_iff.mp h₂.1
          have hsq : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination heq1 - heq2
          rcases mul_eq_zero.mp hsq with h | h
          · exact sub_eq_zero.mp h
          · exfalso; apply hy; rw [shortCurve_negY]; exact eq_neg_of_add_eq_zero_left h
        subst hy12
        rw [shortCurve_negY] at hy
        have hy' : φ y₁ ≠ -φ y₁ := fun h => hy (φ.injective (by simpa [map_neg] using h))
        rw [shortCurve_slope_eq hy, shortCurve_slope_eq hy']
        simp [map_div₀, map_add, map_mul, map_pow, map_intCast, map_ofNat]
      · have hx' : φ x₁ ≠ φ x₂ := fun h => hx (φ.injective h)
        rw [shortCurve_slope_ne hx, shortCurve_slope_ne hx']
        simp [map_div₀, map_sub]
    constructor
    · simp only [shortCurve_addX, map_sub, map_pow, map_intCast, hsl]
    · simp only [shortCurve_addY, map_neg, map_add, map_mul, map_sub, map_pow, map_intCast, hsl]

private lemma isoFFun_neg {F : Type*} [Field F] [CharZero F] (P : EPoint F) :
    isoFFun (-P) = -isoFFun P := by
  rcases P with _ | ⟨x, y, h⟩
  · change isoFFun (-0) = -isoFFun 0; simp [isoFFun]
  · rw [shortCurve_neg_some]
    by_cases hx : x = 0
    · simp [isoFFun, hx]
    · simp only [isoFFun, dif_neg hx, shortCurve_neg_some, neg_mul]

private lemma isoGFun_neg {F : Type*} [Field F] [CharZero F] (Q : E'Point F) :
    isoGFun (-Q) = -isoGFun Q := by
  rcases Q with _ | ⟨X, Y, h⟩
  · change isoGFun (-0) = -isoGFun 0; simp [isoGFun]
  · rw [shortCurve_neg_some]
    by_cases hX : X = 0
    · simp [isoGFun, hX]
    · simp only [isoGFun, dif_neg hX, shortCurve_neg_some, neg_mul, neg_div]

private lemma isoFFun_ker {F : Type*} [Field F] [CharZero F] (P : EPoint F) :
    isoFFun P = 0 ↔ P = 0 ∨ P = kerPtE F := by
  rcases P with _ | ⟨x, y, h⟩
  · change isoFFun 0 = 0 ↔ (0 : EPoint F) = 0 ∨ (0 : EPoint F) = kerPtE F; simp [isoFFun]
  · constructor
    · intro hP
      by_cases hx : x = 0
      · right
        have hy : y = 0 := by
          have heq := shortCurve_equation_iff.mp h.1
          rw [hx] at heq; simp at heq; exact heq
        simp only [kerPtE, WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hx, hy⟩
      · simp [isoFFun, hx] at hP
    · rintro (h0 | hk)
      · exact absurd h0 (WeierstrassCurve.Affine.Point.some_ne_zero _)
      · simp only [kerPtE, WeierstrassCurve.Affine.Point.some.injEq] at hk
        simp [isoFFun, hk.1]

private lemma isoGFun_ker {F : Type*} [Field F] [CharZero F] (Q : E'Point F) :
    isoGFun Q = 0 ↔ Q = 0 ∨ Q = kerPtE' F := by
  rcases Q with _ | ⟨X, Y, h⟩
  · change isoGFun 0 = 0 ↔ (0 : E'Point F) = 0 ∨ (0 : E'Point F) = kerPtE' F; simp [isoGFun]
  · constructor
    · intro hQ
      by_cases hX : X = 0
      · right
        have hY : Y = 0 := by
          have heq := shortCurve_equation_iff.mp h.1
          rw [hX] at heq; simp at heq; exact heq
        simp only [kerPtE', WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hX, hY⟩
      · simp [isoGFun, hX] at hQ
    · rintro (h0 | hk)
      · exact absurd h0 (WeierstrassCurve.Affine.Point.some_ne_zero _)
      · simp only [kerPtE', WeierstrassCurve.Affine.Point.some.injEq] at hk
        simp [isoGFun, hk.1]

private lemma kerPtE_add_self {F : Type*} [Field F] [CharZero F] [DecidableEq F] :
    kerPtE F + kerPtE F = 0 := by
  unfold kerPtE
  exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [shortCurve_negY]; ring)

private lemma kerPtE'_add_self {F : Type*} [Field F] [CharZero F] [DecidableEq F] :
    kerPtE' F + kerPtE' F = 0 := by
  unfold kerPtE'
  exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [shortCurve_negY]; ring)

private lemma kerPtE_add_some {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    {x y : F} {h : (curveE F).toAffine.Nonsingular x y} (hx : x ≠ 0) :
    ∃ h', kerPtE F + WeierstrassCurve.Affine.Point.some x y h =
      WeierstrassCurve.Affine.Point.some (2 / x) (-2 * y / x ^ 2) h' := by
  have hne : (0 : F) ≠ x := hx.symm
  rw [kerPtE, WeierstrassCurve.Affine.Point.add_of_X_ne hne]
  have heq := shortCurve_equation_iff.mp h.1
  simp only [Int.cast_ofNat] at heq
  have hx_eq : (curveE F).toAffine.addX 0 x ((curveE F).toAffine.slope 0 x 0 y) = 2 / x := by
    rw [shortCurve_slope_ne hne, shortCurve_addX]
    simp only [Int.cast_ofNat, zero_sub, div_neg, neg_div, neg_neg, sub_zero]
    field_simp [hx]
    linear_combination heq
  have hy_eq : (curveE F).toAffine.addY 0 x 0 ((curveE F).toAffine.slope 0 x 0 y) =
      -2 * y / x ^ 2 := by
    rw [shortCurve_slope_ne hne, shortCurve_addY]
    simp only [Int.cast_ofNat, zero_sub, div_neg, neg_div, neg_neg, sub_zero, add_zero]
    have hx' : (y / x) ^ 2 - 3 - x = 2 / x := by
      field_simp [hx]; linear_combination heq
    rw [hx']; field_simp [hx]
  have hns : (curveE F).toAffine.Nonsingular (2 / x) (-2 * y / x ^ 2) := by
    rw [← hx_eq, ← hy_eq]
    exact WeierstrassCurve.Affine.nonsingular_add
      (by rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, shortCurve_equation_iff]; simp)
      h (fun hxy => hne hxy.1)
  refine ⟨hns, ?_⟩
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx_eq, hy_eq⟩

private lemma kerPtE'_add_some {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    {X Y : F} {h : (curveE' F).toAffine.Nonsingular X Y} (hX : X ≠ 0) :
    ∃ h', kerPtE' F + WeierstrassCurve.Affine.Point.some X Y h =
      WeierstrassCurve.Affine.Point.some (1 / X) (-Y / X ^ 2) h' := by
  have hne : (0 : F) ≠ X := hX.symm
  rw [kerPtE', WeierstrassCurve.Affine.Point.add_of_X_ne hne]
  have heq := shortCurve_equation_iff.mp h.1
  simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, one_mul] at heq
  have hX_eq : (curveE' F).toAffine.addX 0 X ((curveE' F).toAffine.slope 0 X 0 Y) = 1 / X := by
    rw [shortCurve_slope_ne hne, shortCurve_addX]
    simp only [Int.cast_neg, Int.cast_ofNat, zero_sub, div_neg, neg_div, neg_neg, sub_zero]
    field_simp [hX]
    linear_combination heq
  have hY_eq : (curveE' F).toAffine.addY 0 X 0 ((curveE' F).toAffine.slope 0 X 0 Y) =
      -Y / X ^ 2 := by
    rw [shortCurve_slope_ne hne, shortCurve_addY]
    simp only [Int.cast_neg, Int.cast_ofNat, zero_sub, div_neg, neg_div, neg_neg, sub_zero, add_zero]
    have hX' : (Y / X) ^ 2 - -6 - X = 1 / X := by
      field_simp [hX]; linear_combination heq
    rw [hX']; field_simp [hX]
  have hns : (curveE' F).toAffine.Nonsingular (1 / X) (-Y / X ^ 2) := by
    rw [← hX_eq, ← hY_eq]
    exact WeierstrassCurve.Affine.nonsingular_add
      (by rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, shortCurve_equation_iff]; simp)
      h (fun hxy => hne hxy.1)
  refine ⟨hns, ?_⟩
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hX_eq, hY_eq⟩

private lemma isoFFun_add_kerPtE {F : Type*} [Field F] [CharZero F] [DecidableEq F] (P : EPoint F) :
    isoFFun (P + kerPtE F) = isoFFun P := by
  rw [add_comm]
  rcases P with _ | ⟨x, y, h⟩
  · change isoFFun (kerPtE F + 0) = isoFFun 0
    rw [add_zero]; exact (isoFFun_ker (kerPtE F)).mpr (Or.inr rfl)
  · by_cases hx : x = 0
    · have hP : WeierstrassCurve.Affine.Point.some x y h = kerPtE F := by
        have hy : y = 0 := by
          have heq := shortCurve_equation_iff.mp h.1; rw [hx] at heq; simp at heq; exact heq
        simp only [kerPtE, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx, hy⟩
      rw [hP, kerPtE_add_self]
      exact ((isoFFun_ker (kerPtE F)).mpr (Or.inr rfl)).symm
    · obtain ⟨h', hadd⟩ := kerPtE_add_some (h := h) hx
      rw [hadd]
      have h2x : (2 : F) / x ≠ 0 := div_ne_zero two_ne_zero hx
      simp only [isoFFun, dif_neg hx, dif_neg h2x, WeierstrassCurve.Affine.Point.some.injEq]
      constructor
      · field_simp [hx]; ring
      · field_simp [hx]; ring

private lemma isoGFun_add_kerPtE' {F : Type*} [Field F] [CharZero F] [DecidableEq F] (Q : E'Point F) :
    isoGFun (Q + kerPtE' F) = isoGFun Q := by
  rw [add_comm]
  rcases Q with _ | ⟨X, Y, h⟩
  · change isoGFun (kerPtE' F + 0) = isoGFun 0
    rw [add_zero]; exact (isoGFun_ker (kerPtE' F)).mpr (Or.inr rfl)
  · by_cases hX : X = 0
    · have hQ : WeierstrassCurve.Affine.Point.some X Y h = kerPtE' F := by
        have hY : Y = 0 := by
          have heq := shortCurve_equation_iff.mp h.1; rw [hX] at heq; simp at heq; exact heq
        simp only [kerPtE', WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hX, hY⟩
      rw [hQ, kerPtE'_add_self]
      exact ((isoGFun_ker (kerPtE' F)).mpr (Or.inr rfl)).symm
    · obtain ⟨h', hadd⟩ := kerPtE'_add_some (h := h) hX
      rw [hadd]
      have h1X : (1 : F) / X ≠ 0 := div_ne_zero one_ne_zero hX
      simp only [isoGFun, dif_neg hX, dif_neg h1X, WeierstrassCurve.Affine.Point.some.injEq]
      constructor
      · field_simp [hX]; ring
      · field_simp [hX]; ring

private lemma f_line_identity {F : Type*} [Field F] [CharZero F] {x y l m : F}
    (heq : y ^ 2 = x ^ 3 + 3 * x ^ 2 + 2 * x)
    (hline : y = l * x + m) (hx : x ≠ 0) (hm : m ≠ 0) :
    y * (1 - 2 / x ^ 2) =
      (l - 2 / m) * (x + 3 + 2 / x) + (m - 3 * l + 2 * l ^ 2 / m) := by
  subst hline; field_simp [hx, hm]; linear_combination -2 * heq

private lemma g_line_identity {F : Type*} [Field F] [CharZero F] {X Y L M : F}
    (heq : Y ^ 2 = X ^ 3 - 6 * X ^ 2 + X)
    (hline : Y = L * X + M) (hX : X ≠ 0) (hM : M ≠ 0) :
    Y * (1 - 1 / X ^ 2) / 8 =
      (L / 2 - 1 / (2 * M)) * ((X - 6 + 1 / X) / 4) + (6 * L + M + L ^ 2 / M) / 8 := by
  subst hline; field_simp [hX, hM]; linear_combination -8 * heq

private lemma isoFFun_double {F : Type*} [Field F] [CharZero F] [DecidableEq F] (P : EPoint F) :
    isoFFun (P + P) = isoFFun P + isoFFun P := by
  rcases P with _ | ⟨x, y, h⟩
  · change isoFFun (0 + 0) = isoFFun 0 + isoFFun 0; simp [isoFFun]
  by_cases hx : x = 0
  · have hP : WeierstrassCurve.Affine.Point.some x y h = kerPtE F := by
      have hy : y = 0 := by
        have heq := shortCurve_equation_iff.mp h.1; rw [hx] at heq; simp at heq; exact heq
      simp only [kerPtE, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx, hy⟩
    rw [hP, kerPtE_add_self, (isoFFun_ker (kerPtE F)).mpr (Or.inr rfl), add_zero]; rfl
  have heq := shortCurve_equation_iff.mp h.1
  simp only [Int.cast_ofNat] at heq
  by_cases hy : y = 0
  · have hPP : WeierstrassCurve.Affine.Point.some x y h + WeierstrassCurve.Affine.Point.some x y h = 0 :=
      WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [shortCurve_negY, hy, neg_zero])
    rw [hPP]
    simp only [isoFFun, dif_neg hx]
    rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [shortCurve_negY, hy]; ring)]
  have hy_ne : y ≠ -y := fun hneg => hy (by linear_combination hneg / 2)
  have hxy_ne : ¬(x = x ∧ y = (curveE F).toAffine.negY x y) := by
    rw [shortCurve_negY]; exact fun h' => hy_ne h'.2
  set l := (3 * x ^ 2 + 6 * x + 2) / (2 * y)
  have hsl : (curveE F).toAffine.slope x x y y = l := by
    rw [shortCurve_slope_eq hy_ne]; simp [l]; ring
  set x₃ := l ^ 2 - 3 - x - x
  have hx3_formula : x₃ = (x ^ 2 - 2) ^ 2 / (4 * y ^ 2) := by
    simp only [x₃, l]; field_simp [hy]; grind
  by_cases hx2 : x ^ 2 = 2
  · have hx30 : x₃ = 0 := by rw [hx3_formula, hx2]; simp
    have hPP : WeierstrassCurve.Affine.Point.some x y h + WeierstrassCurve.Affine.Point.some x y h =
        WeierstrassCurve.Affine.Point.some _ _ (WeierstrassCurve.Affine.nonsingular_add h h hxy_ne) :=
      WeierstrassCurve.Affine.Point.add_some hxy_ne
    rw [hPP]
    have haddx : (curveE F).toAffine.addX x x ((curveE F).toAffine.slope x x y y) = 0 := by
      rw [hsl, shortCurve_addX]; simpa only [Int.cast_ofNat] using hx30
    simp only [isoFFun, dif_neg hx, dif_pos haddx]
    rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl]
    rw [shortCurve_negY, hx2]; field_simp; ring
  · have hx2' : x ^ 2 - 2 ≠ 0 := sub_ne_zero.mpr hx2
    have hx3_ne : x₃ ≠ 0 := by
      rw [hx3_formula]; exact div_ne_zero (pow_ne_zero 2 hx2') (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy))
    set m := y - l * x
    have hm_eq : m = -(x ^ 3 - 2 * x) / (2 * y) := by
      simp only [m, l]; field_simp [hy]; linear_combination 2 * heq
    have hnum : x ^ 3 - 2 * x ≠ 0 := by
      rw [show x ^ 3 - 2 * x = x * (x ^ 2 - 2) by ring]; exact mul_ne_zero hx hx2'
    have hm : m ≠ 0 := by rw [hm_eq]; exact div_ne_zero (neg_ne_zero.mpr hnum) (mul_ne_zero two_ne_zero hy)
    set X₁ := x + 3 + 2 / x
    set Y₁ := y * (1 - 2 / x ^ 2)
    have hY₁ : Y₁ ≠ 0 := by
      have : 1 - 2 / x ^ 2 = (x ^ 2 - 2) / x ^ 2 := by field_simp [hx]
      simp only [Y₁, this]; exact mul_ne_zero hy (div_ne_zero hx2' (pow_ne_zero 2 hx))
    have hY₁_ne : Y₁ ≠ -Y₁ := fun hneg => hY₁ (by linear_combination hneg / 2)
    have hXY_ne : ¬(X₁ = X₁ ∧ Y₁ = (curveE' F).toAffine.negY X₁ Y₁) := by
      rw [shortCurve_negY]; exact fun h' => hY₁_ne h'.2
    have hL_eq : (curveE' F).toAffine.slope X₁ X₁ Y₁ Y₁ = l - 2 / m := by
      rw [shortCurve_slope_eq hY₁_ne, hm_eq]
      simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, X₁, Y₁, l]
      field_simp [hx, hy, hnum, hx2']; grind
    have hv1 : x + x + x₃ = l ^ 2 - 3 := by simp only [x₃]; ring
    have hv2 : x * x + x * x₃ + x₃ * x = 2 - 2 * l * m := by
      simp only [x₃, m, l]; field_simp [hy]; grind
    have hv3 : x * x * x₃ = m ^ 2 := by
      rw [hx3_formula, hm_eq]; field_simp [hy]; ring
    have hPP := WeierstrassCurve.Affine.Point.add_some (h₁ := h) (h₂ := h) hxy_ne
    rw [hPP]
    have haddx : (curveE F).toAffine.addX x x ((curveE F).toAffine.slope x x y y) = x₃ := by
      rw [hsl, shortCurve_addX]; simp only [Int.cast_ofNat, x₃]
    have haddy : (curveE F).toAffine.addY x x y ((curveE F).toAffine.slope x x y y) = -(l * x₃ + m) := by
      rw [hsl, shortCurve_addY]; simp only [Int.cast_ofNat, x₃, m]; ring
    simp only [isoFFun, dif_neg hx]
    rw [dif_neg (by rwa [haddx]), WeierstrassCurve.Affine.Point.add_some hXY_ne]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    have hX3 : x₃ + 3 + 2 / x₃ = (l - 2 / m) ^ 2 + 6 - X₁ - X₁ := by
      have : (x₃ + 3 + 2 / x₃) + X₁ + X₁ = (x + x + x₃) + 9 + 2 * (x * x + x * x₃ + x₃ * x) / (x * x * x₃) := by
        simp only [X₁]; field_simp [hx, hx3_ne]; ring
      rw [hv1, hv2, hv3] at this
      have h2 : (l ^ 2 - 3) + 9 + 2 * (2 - 2 * l * m) / m ^ 2 = (l - 2 / m) ^ 2 + 6 := by
        field_simp [hm]; ring
      rw [h2] at this
      linear_combination this
    constructor
    · rw [haddx, shortCurve_addX, hL_eq]
      simp only [Int.cast_neg, Int.cast_ofNat]
      linear_combination hX3
    · rw [haddx, haddy, shortCurve_addY, hL_eq]
      simp only [Int.cast_neg, Int.cast_ofNat]
      have hneg_line := f_line_identity (x := x₃) (y := l * x₃ + m) (l := l) (m := m)
        (by
          have hns := (WeierstrassCurve.Affine.nonsingular_add h h hxy_ne).1
          rw [haddx, haddy] at hns
          have h1 := shortCurve_equation_iff.mp hns
          simp only [Int.cast_ofNat] at h1
          linear_combination h1)
        rfl hx3_ne hm
      have hpos_line := f_line_identity (x := x) (y := y) (l := l) (m := m) heq (by simp [m]) hx hm
      have hX3' : (l - 2 / m) ^ 2 - -6 - X₁ - X₁ = x₃ + 3 + 2 / x₃ := by linear_combination -hX3
      rw [hX3']
      linear_combination -hneg_line + hpos_line

private lemma isoGFun_double {F : Type*} [Field F] [CharZero F] [DecidableEq F] (Q : E'Point F) :
    isoGFun (Q + Q) = isoGFun Q + isoGFun Q := by
  rcases Q with _ | ⟨X, Y, h⟩
  · change isoGFun (0 + 0) = isoGFun 0 + isoGFun 0; simp [isoGFun]
  by_cases hX : X = 0
  · have hQ : WeierstrassCurve.Affine.Point.some X Y h = kerPtE' F := by
      have hY : Y = 0 := by
        have heq := shortCurve_equation_iff.mp h.1; rw [hX] at heq; simp at heq; exact heq
      simp only [kerPtE', WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hX, hY⟩
    rw [hQ, kerPtE'_add_self, (isoGFun_ker (kerPtE' F)).mpr (Or.inr rfl), add_zero]; rfl
  have heq := shortCurve_equation_iff.mp h.1
  simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, one_mul] at heq
  by_cases hY : Y = 0
  · have hQQ : WeierstrassCurve.Affine.Point.some X Y h + WeierstrassCurve.Affine.Point.some X Y h = 0 :=
      WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [shortCurve_negY, hY, neg_zero])
    rw [hQQ]
    simp only [isoGFun, dif_neg hX]
    rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [shortCurve_negY, hY]; ring)]
  have hY_ne : Y ≠ -Y := fun hneg => hY (by linear_combination hneg / 2)
  have hXY_ne : ¬(X = X ∧ Y = (curveE' F).toAffine.negY X Y) := by
    rw [shortCurve_negY]; exact fun h' => hY_ne h'.2
  set L := (3 * X ^ 2 - 12 * X + 1) / (2 * Y)
  have hsL : (curveE' F).toAffine.slope X X Y Y = L := by
    rw [shortCurve_slope_eq hY_ne]; simp [L]; ring
  set X₃ := L ^ 2 + 6 - X - X
  have hX3_formula : X₃ = (X ^ 2 - 1) ^ 2 / (4 * Y ^ 2) := by
    simp only [X₃, L]; field_simp [hY]; grind
  by_cases hX2 : X ^ 2 = 1
  · have hX30 : X₃ = 0 := by rw [hX3_formula, hX2]; simp
    have hQQ := WeierstrassCurve.Affine.Point.add_some (h₁ := h) (h₂ := h) hXY_ne
    rw [hQQ]
    have haddX : (curveE' F).toAffine.addX X X ((curveE' F).toAffine.slope X X Y Y) = 0 := by
      rw [hsL, shortCurve_addX]; simp only [Int.cast_neg, Int.cast_ofNat]; linear_combination hX30
    simp only [isoGFun, dif_neg hX, dif_pos haddX]
    rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl]
    rw [shortCurve_negY, hX2]; field_simp; ring
  · have hX2' : X ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hX2
    have hX3_ne : X₃ ≠ 0 := by
      rw [hX3_formula]; exact div_ne_zero (pow_ne_zero 2 hX2') (mul_ne_zero (by norm_num) (pow_ne_zero 2 hY))
    set M := Y - L * X
    have hM_eq : M = -(X ^ 3 - X) / (2 * Y) := by
      simp only [M, L]; field_simp [hY]; linear_combination 2 * heq
    have hnum : X ^ 3 - X ≠ 0 := by
      rw [show X ^ 3 - X = X * (X ^ 2 - 1) by ring]; exact mul_ne_zero hX hX2'
    have hM : M ≠ 0 := by rw [hM_eq]; exact div_ne_zero (neg_ne_zero.mpr hnum) (mul_ne_zero two_ne_zero hY)
    set x₁ := (X - 6 + 1 / X) / 4
    set y₁ := Y * (1 - 1 / X ^ 2) / 8
    have hy₁ : y₁ ≠ 0 := by
      have : 1 - 1 / X ^ 2 = (X ^ 2 - 1) / X ^ 2 := by field_simp [hX]
      simp only [y₁, this]; exact div_ne_zero (mul_ne_zero hY (div_ne_zero hX2' (pow_ne_zero 2 hX))) (by norm_num)
    have hy₁_ne : y₁ ≠ -y₁ := fun hneg => hy₁ (by linear_combination hneg / 2)
    have hxy_ne : ¬(x₁ = x₁ ∧ y₁ = (curveE F).toAffine.negY x₁ y₁) := by
      rw [shortCurve_negY]; exact fun h' => hy₁_ne h'.2
    have hl_eq : (curveE F).toAffine.slope x₁ x₁ y₁ y₁ = L / 2 - 1 / (2 * M) := by
      rw [shortCurve_slope_eq hy₁_ne, hM_eq]
      simp only [Int.cast_ofNat, x₁, y₁, L]
      field_simp [hX, hY, hnum, hX2']; grind
    have hv1 : X + X + X₃ = L ^ 2 + 6 := by simp only [X₃]; ring
    have hv2 : X * X + X * X₃ + X₃ * X = 1 - 2 * L * M := by
      simp only [X₃, M, L]; field_simp [hY]; grind
    have hv3 : X * X * X₃ = M ^ 2 := by
      rw [hX3_formula, hM_eq]; field_simp [hY]; ring
    have hQQ := WeierstrassCurve.Affine.Point.add_some (h₁ := h) (h₂ := h) hXY_ne
    rw [hQQ]
    have haddX : (curveE' F).toAffine.addX X X ((curveE' F).toAffine.slope X X Y Y) = X₃ := by
      rw [hsL, shortCurve_addX]; simp only [Int.cast_neg, Int.cast_ofNat, X₃]; ring
    have haddY : (curveE' F).toAffine.addY X X Y ((curveE' F).toAffine.slope X X Y Y) = -(L * X₃ + M) := by
      rw [hsL, shortCurve_addY]; simp only [Int.cast_neg, Int.cast_ofNat, X₃, M]; ring
    simp only [isoGFun, dif_neg hX]
    rw [dif_neg (by rwa [haddX]), WeierstrassCurve.Affine.Point.add_some hxy_ne]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    have hx3 : (X₃ - 6 + 1 / X₃) / 4 = (L / 2 - 1 / (2 * M)) ^ 2 - 3 - x₁ - x₁ := by
      have : (X₃ - 6 + 1 / X₃) / 4 + x₁ + x₁ =
          ((X + X + X₃) - 18 + (X * X + X * X₃ + X₃ * X) / (X * X * X₃)) / 4 := by
        simp only [x₁]; field_simp [hX, hX3_ne]; ring
      rw [hv1, hv2, hv3] at this
      have h2 : ((L ^ 2 + 6) - 18 + (1 - 2 * L * M) / M ^ 2) / 4 = (L / 2 - 1 / (2 * M)) ^ 2 - 3 := by
        field_simp [hM]; ring
      rw [h2] at this
      linear_combination this
    constructor
    · rw [haddX, shortCurve_addX, hl_eq]
      simp only [Int.cast_ofNat]
      exact hx3
    · rw [haddX, haddY, shortCurve_addY, hl_eq]
      simp only [Int.cast_ofNat]
      have hneg_line := g_line_identity (X := X₃) (Y := L * X₃ + M) (L := L) (M := M)
        (by
          have hns := (WeierstrassCurve.Affine.nonsingular_add h h hXY_ne).1
          rw [haddX, haddY] at hns
          have := shortCurve_equation_iff.mp hns
          simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, one_mul] at this
          linear_combination this)
        rfl hX3_ne hM
      have hpos_line := g_line_identity (X := X) (Y := Y) (L := L) (M := M)
        (by linear_combination heq) (by simp [M]) hX hM
      rw [← hx3]
      linear_combination -hneg_line + hpos_line

private lemma isoFFun_add {F : Type*} [Field F] [CharZero F] [DecidableEq F] (P Q : EPoint F) :
    isoFFun (P + Q) = isoFFun P + isoFFun Q := by
  by_cases hP0 : P = 0
  · subst hP0; simp [isoFFun]
  by_cases hQ0 : Q = 0
  · subst hQ0; simp [isoFFun]
  by_cases hPk : P = kerPtE F
  · subst hPk; rw [add_comm, isoFFun_add_kerPtE, (isoFFun_ker (kerPtE F)).mpr (Or.inr rfl), zero_add]
  by_cases hQk : Q = kerPtE F
  · subst hQk; rw [isoFFun_add_kerPtE, (isoFFun_ker (kerPtE F)).mpr (Or.inr rfl), add_zero]
  by_cases hPQ0 : P + Q = 0
  · have hQeq : Q = -P := eq_neg_of_add_eq_zero_right hPQ0
    subst hQeq; rw [hPQ0, isoFFun_neg, add_neg_cancel]; rfl
  by_cases hPQk : P + Q = kerPtE F
  · have hQeq : Q = -P + kerPtE F := by
      have : Q = (P + Q) - P := by abel
      rw [this, hPQk]; abel
    rw [hPQk, hQeq, isoFFun_add_kerPtE, isoFFun_neg, add_neg_cancel]
    exact (isoFFun_ker (kerPtE F)).mpr (Or.inr rfl)
  by_cases hPQeq : P = Q
  · subst hPQeq; exact isoFFun_double P
  by_cases hPQk2 : Q = P + kerPtE F
  · rw [hPQk2, ← add_assoc, isoFFun_add_kerPtE, isoFFun_double, isoFFun_add_kerPtE]
  -- Generic case: P = some x₁ y₁, Q = some x₂ y₂, x₁ ≠ 0, x₂ ≠ 0, x₁ ≠ x₂, x₁ * x₂ ≠ 2, x₃ ≠ 0
  rcases P with _ | ⟨x₁, y₁, h₁⟩; · exact absurd rfl hP0
  rcases Q with _ | ⟨x₂, y₂, h₂⟩; · exact absurd rfl hQ0
  have hx₁ : x₁ ≠ 0 := fun h0 => hPk (by
    have hy : y₁ = 0 := by have := shortCurve_equation_iff.mp h₁.1; rw [h0] at this; simp at this; exact this
    simp [kerPtE, h0, hy])
  have hx₂ : x₂ ≠ 0 := fun h0 => hQk (by
    have hy : y₂ = 0 := by have := shortCurve_equation_iff.mp h₂.1; rw [h0] at this; simp at this; exact this
    simp [kerPtE, h0, hy])
  have hxne : x₁ ≠ x₂ := by
    intro hxe
    rcases WeierstrassCurve.Affine.Point.X_eq_iff.mp hxe with h | h
    · exact hPQeq h
    · exact hPQ0 (by rw [h]; abel)
  have hprod : x₁ * x₂ ≠ 2 := by
    intro hp
    obtain ⟨h', hadd⟩ := kerPtE_add_some (h := h₁) hx₁
    have hx2_eq : x₂ = 2 / x₁ := by field_simp [hx₁]; linear_combination hp
    have hXeq : (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
        WeierstrassCurve.Affine.Point.some (2 / x₁) (-2 * y₁ / x₁ ^ 2) h' ∨
        (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
        -(WeierstrassCurve.Affine.Point.some (2 / x₁) (-2 * y₁ / x₁ ^ 2) h') :=
      WeierstrassCurve.Affine.Point.X_eq_iff.mp hx2_eq
    rw [← hadd] at hXeq
    rcases hXeq with h | h
    · exact hPQk2 (by rw [h, add_comm])
    · exact hPQk (by
        have h1 : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
            WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ = -(kerPtE F) := by
          rw [h]; abel
        rw [h1, ← zero_sub, ← kerPtE_add_self]; abel)
  have h₁eq := shortCurve_equation_iff.mp h₁.1
  have h₂eq := shortCurve_equation_iff.mp h₂.1
  simp only [Int.cast_ofNat] at h₁eq h₂eq
  set l := (y₁ - y₂) / (x₁ - x₂)
  set m := y₁ - l * x₁
  set x₃ := l ^ 2 - 3 - x₁ - x₂
  have h12 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hxne
  have hy2_line : y₂ = l * x₂ + m := by simp only [m, l]; field_simp [h12]; ring
  have hy1_line : y₁ = l * x₁ + m := by simp only [m]; ring
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := h₁) (h₂ := h₂) hxne
  have haddx : (curveE F).toAffine.addX x₁ x₂ ((curveE F).toAffine.slope x₁ x₂ y₁ y₂) = x₃ := by
    rw [shortCurve_slope_ne hxne, shortCurve_addX]; simp [Int.cast_ofNat, x₃, l]
  have haddy : (curveE F).toAffine.addY x₁ x₂ y₁ ((curveE F).toAffine.slope x₁ x₂ y₁ y₂) = -(l * x₃ + m) := by
    rw [shortCurve_slope_ne hxne, shortCurve_addY]; simp only [Int.cast_ofNat, x₃, m, l]; ring
  have hx₃ : x₃ ≠ 0 := by
    intro hx30
    apply hPQk
    rw [hadd]
    have hns := (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun hxy => hxne hxy.1)).1
    rw [haddx, haddy, hx30] at hns
    have hy30 := shortCurve_equation_iff.mp hns
    simp at hy30
    simp only [kerPtE, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨by rw [haddx, hx30], by rw [haddy, hx30]; simpa using hy30⟩
  -- Vieta identities for secant line
  have hv1 : x₁ + x₂ + x₃ = l ^ 2 - 3 := by simp only [x₃]; ring
  have hv2 : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = 2 - 2 * l * m := by
    apply mul_left_cancel₀ h12
    have hlin1 : (l * x₁ + m) ^ 2 = x₁ ^ 3 + 3 * x₁ ^ 2 + 2 * x₁ := by rw [← hy1_line]; exact h₁eq
    have hlin2 : (l * x₂ + m) ^ 2 = x₂ ^ 3 + 3 * x₂ ^ 2 + 2 * x₂ := by rw [← hy2_line]; exact h₂eq
    linear_combination (hlin1 - hlin2) + (x₁ - x₂) * (x₁ + x₂) * hv1
  have hv3 : x₁ * x₂ * x₃ = m ^ 2 := by
    have hlin1 : (l * x₁ + m) ^ 2 = x₁ ^ 3 + 3 * x₁ ^ 2 + 2 * x₁ := by rw [← hy1_line]; exact h₁eq
    linear_combination -hlin1 - x₁ ^ 2 * hv1 + x₁ * hv2
  have hm : m ≠ 0 := by
    intro hm0
    rw [hm0, zero_pow two_ne_zero] at hv3
    exact mul_ne_zero (mul_ne_zero hx₁ hx₂) hx₃ hv3
  set X₁ := x₁ + 3 + 2 / x₁
  set Y₁ := y₁ * (1 - 2 / x₁ ^ 2)
  set X₂ := x₂ + 3 + 2 / x₂
  set Y₂ := y₂ * (1 - 2 / x₂ ^ 2)
  have hXne : X₁ ≠ X₂ := by
    intro hXeq
    have : (x₁ - x₂) * (x₁ * x₂ - 2) = 0 := by
      have h0 : x₁ + 3 + 2 / x₁ - (x₂ + 3 + 2 / x₂) = 0 := sub_eq_zero.mpr hXeq
      field_simp [hx₁, hx₂] at h0; linear_combination h0
    rcases mul_eq_zero.mp this with h | h
    · exact h12 h
    · exact sub_ne_zero.mpr hprod h
  have hline1 := f_line_identity h₁eq hy1_line hx₁ hm
  have hline2 := f_line_identity h₂eq hy2_line hx₂ hm
  have hL_eq : (curveE' F).toAffine.slope X₁ X₂ Y₁ Y₂ = l - 2 / m := by
    rw [shortCurve_slope_ne hXne]
    have hXsub : X₁ - X₂ ≠ 0 := sub_ne_zero.mpr hXne
    have hYsub : Y₁ - Y₂ = (l - 2 / m) * (X₁ - X₂) := by
      simp only [Y₁, Y₂, X₁, X₂]; linear_combination hline1 - hline2
    rw [hYsub, mul_div_cancel_right₀ _ hXsub]
  have hX3 : x₃ + 3 + 2 / x₃ = (l - 2 / m) ^ 2 + 6 - X₁ - X₂ := by
    have : (x₃ + 3 + 2 / x₃) + X₁ + X₂ =
        (x₁ + x₂ + x₃) + 9 + 2 * (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) / (x₁ * x₂ * x₃) := by
      simp only [X₁, X₂]; field_simp [hx₁, hx₂, hx₃]; ring
    rw [hv1, hv2, hv3] at this
    have h2 : (l ^ 2 - 3) + 9 + 2 * (2 - 2 * l * m) / m ^ 2 = (l - 2 / m) ^ 2 + 6 := by
      field_simp [hm]; ring
    rw [h2] at this
    linear_combination this
  rw [hadd]
  simp only [isoFFun, dif_neg hx₁, dif_neg hx₂]
  rw [dif_neg (by rwa [haddx]), WeierstrassCurve.Affine.Point.add_of_X_ne hXne]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  constructor
  · rw [haddx, shortCurve_addX, hL_eq]
    simp only [Int.cast_neg, Int.cast_ofNat]
    linear_combination hX3
  · rw [haddx, haddy, shortCurve_addY, hL_eq]
    simp only [Int.cast_neg, Int.cast_ofNat]
    have hneg_line := f_line_identity (x := x₃) (y := l * x₃ + m) (l := l) (m := m)
      (by
        have hns := (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun hxy => hxne hxy.1)).1
        rw [haddx, haddy] at hns
        have h1 := shortCurve_equation_iff.mp hns
        simp only [Int.cast_ofNat] at h1
        linear_combination h1)
      rfl hx₃ hm
    have hX3' : (l - 2 / m) ^ 2 - -6 - X₁ - X₂ = x₃ + 3 + 2 / x₃ := by linear_combination -hX3
    rw [hX3']
    linear_combination -hneg_line + hline1

private lemma isoGFun_add {F : Type*} [Field F] [CharZero F] [DecidableEq F] (P Q : E'Point F) :
    isoGFun (P + Q) = isoGFun P + isoGFun Q := by
  by_cases hP0 : P = 0
  · subst hP0; simp [isoGFun]
  by_cases hQ0 : Q = 0
  · subst hQ0; simp [isoGFun]
  by_cases hPk : P = kerPtE' F
  · subst hPk; rw [add_comm, isoGFun_add_kerPtE', (isoGFun_ker (kerPtE' F)).mpr (Or.inr rfl), zero_add]
  by_cases hQk : Q = kerPtE' F
  · subst hQk; rw [isoGFun_add_kerPtE', (isoGFun_ker (kerPtE' F)).mpr (Or.inr rfl), add_zero]
  by_cases hPQ0 : P + Q = 0
  · have hQeq : Q = -P := eq_neg_of_add_eq_zero_right hPQ0
    subst hQeq; rw [hPQ0, isoGFun_neg, add_neg_cancel]; rfl
  by_cases hPQk : P + Q = kerPtE' F
  · have hQeq : Q = -P + kerPtE' F := by
      have : Q = (P + Q) - P := by abel
      rw [this, hPQk]; abel
    rw [hPQk, hQeq, isoGFun_add_kerPtE', isoGFun_neg, add_neg_cancel]
    exact (isoGFun_ker (kerPtE' F)).mpr (Or.inr rfl)
  by_cases hPQeq : P = Q
  · subst hPQeq; exact isoGFun_double P
  by_cases hPQk2 : Q = P + kerPtE' F
  · rw [hPQk2, ← add_assoc, isoGFun_add_kerPtE', isoGFun_double, isoGFun_add_kerPtE']
  rcases P with _ | ⟨X₁, Y₁, h₁⟩; · exact absurd rfl hP0
  rcases Q with _ | ⟨X₂, Y₂, h₂⟩; · exact absurd rfl hQ0
  have hX₁ : X₁ ≠ 0 := fun h0 => hPk (by
    have hY : Y₁ = 0 := by have := shortCurve_equation_iff.mp h₁.1; rw [h0] at this; simp at this; exact this
    simp [kerPtE', h0, hY])
  have hX₂ : X₂ ≠ 0 := fun h0 => hQk (by
    have hY : Y₂ = 0 := by have := shortCurve_equation_iff.mp h₂.1; rw [h0] at this; simp at this; exact this
    simp [kerPtE', h0, hY])
  have hXne : X₁ ≠ X₂ := by
    intro hXe
    rcases WeierstrassCurve.Affine.Point.X_eq_iff.mp hXe with h | h
    · exact hPQeq h
    · exact hPQ0 (by rw [h]; abel)
  have hprod : X₁ * X₂ ≠ 1 := by
    intro hp
    obtain ⟨h', hadd⟩ := kerPtE'_add_some (h := h₁) hX₁
    have hX2_eq : X₂ = 1 / X₁ := by field_simp [hX₁]; linear_combination hp
    have hXeq : (WeierstrassCurve.Affine.Point.some X₂ Y₂ h₂) =
        WeierstrassCurve.Affine.Point.some (1 / X₁) (-Y₁ / X₁ ^ 2) h' ∨
        (WeierstrassCurve.Affine.Point.some X₂ Y₂ h₂) =
        -(WeierstrassCurve.Affine.Point.some (1 / X₁) (-Y₁ / X₁ ^ 2) h') :=
      WeierstrassCurve.Affine.Point.X_eq_iff.mp hX2_eq
    rw [← hadd] at hXeq
    rcases hXeq with h | h
    · exact hPQk2 (by rw [h, add_comm])
    · exact hPQk (by
        have h1 : WeierstrassCurve.Affine.Point.some X₁ Y₁ h₁ +
            WeierstrassCurve.Affine.Point.some X₂ Y₂ h₂ = -(kerPtE' F) := by
          rw [h]; abel
        rw [h1, ← zero_sub, ← kerPtE'_add_self]; abel)
  have h₁eq := shortCurve_equation_iff.mp h₁.1
  have h₂eq := shortCurve_equation_iff.mp h₂.1
  simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, one_mul] at h₁eq h₂eq
  set L := (Y₁ - Y₂) / (X₁ - X₂)
  set M := Y₁ - L * X₁
  set X₃ := L ^ 2 + 6 - X₁ - X₂
  have h12 : X₁ - X₂ ≠ 0 := sub_ne_zero.mpr hXne
  have hY2_line : Y₂ = L * X₂ + M := by simp only [M, L]; field_simp [h12]; ring
  have hY1_line : Y₁ = L * X₁ + M := by simp only [M]; ring
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := h₁) (h₂ := h₂) hXne
  have haddX : (curveE' F).toAffine.addX X₁ X₂ ((curveE' F).toAffine.slope X₁ X₂ Y₁ Y₂) = X₃ := by
    rw [shortCurve_slope_ne hXne, shortCurve_addX]
    simp only [Int.cast_neg, Int.cast_ofNat, X₃, L]; ring
  have haddY : (curveE' F).toAffine.addY X₁ X₂ Y₁ ((curveE' F).toAffine.slope X₁ X₂ Y₁ Y₂) = -(L * X₃ + M) := by
    rw [shortCurve_slope_ne hXne, shortCurve_addY]; simp only [Int.cast_neg, Int.cast_ofNat, X₃, M, L]; ring
  have hX₃ : X₃ ≠ 0 := by
    intro hX30
    apply hPQk
    rw [hadd]
    have hns := (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun hxy => hXne hxy.1)).1
    rw [haddX, haddY, hX30] at hns
    have hY30 := shortCurve_equation_iff.mp hns
    simp at hY30
    simp only [kerPtE', WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨by rw [haddX, hX30], by rw [haddY, hX30]; simpa using hY30⟩
  have hv1 : X₁ + X₂ + X₃ = L ^ 2 + 6 := by simp only [X₃]; ring
  have hv2 : X₁ * X₂ + X₂ * X₃ + X₃ * X₁ = 1 - 2 * L * M := by
    apply mul_left_cancel₀ h12
    have hlin1 : (L * X₁ + M) ^ 2 = X₁ ^ 3 - 6 * X₁ ^ 2 + X₁ := by
      rw [← hY1_line]; linear_combination h₁eq
    have hlin2 : (L * X₂ + M) ^ 2 = X₂ ^ 3 - 6 * X₂ ^ 2 + X₂ := by
      rw [← hY2_line]; linear_combination h₂eq
    linear_combination (hlin1 - hlin2) + (X₁ - X₂) * (X₁ + X₂) * hv1
  have hv3 : X₁ * X₂ * X₃ = M ^ 2 := by
    have hlin1 : (L * X₁ + M) ^ 2 = X₁ ^ 3 - 6 * X₁ ^ 2 + X₁ := by
      rw [← hY1_line]; linear_combination h₁eq
    linear_combination -hlin1 - X₁ ^ 2 * hv1 + X₁ * hv2
  have hM : M ≠ 0 := by
    intro hM0
    rw [hM0, zero_pow two_ne_zero] at hv3
    exact mul_ne_zero (mul_ne_zero hX₁ hX₂) hX₃ hv3
  set x₁ := (X₁ - 6 + 1 / X₁) / 4
  set y₁ := Y₁ * (1 - 1 / X₁ ^ 2) / 8
  set x₂ := (X₂ - 6 + 1 / X₂) / 4
  set y₂ := Y₂ * (1 - 1 / X₂ ^ 2) / 8
  have hxne : x₁ ≠ x₂ := by
    intro hxeq
    have : (X₁ - X₂) * (X₁ * X₂ - 1) = 0 := by
      have h0 : (X₁ - 6 + 1 / X₁) / 4 - (X₂ - 6 + 1 / X₂) / 4 = 0 := sub_eq_zero.mpr hxeq
      field_simp [hX₁, hX₂] at h0; linear_combination h0
    rcases mul_eq_zero.mp this with h | h
    · exact h12 h
    · exact sub_ne_zero.mpr hprod h
  have hline1 := g_line_identity (by linear_combination h₁eq) hY1_line hX₁ hM
  have hline2 := g_line_identity (by linear_combination h₂eq) hY2_line hX₂ hM
  have hl_eq : (curveE F).toAffine.slope x₁ x₂ y₁ y₂ = L / 2 - 1 / (2 * M) := by
    rw [shortCurve_slope_ne hxne]
    have hxsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hxne
    have hysub : y₁ - y₂ = (L / 2 - 1 / (2 * M)) * (x₁ - x₂) := by
      simp only [y₁, y₂, x₁, x₂]; linear_combination hline1 - hline2
    rw [hysub, mul_div_cancel_right₀ _ hxsub]
  have hx3 : (X₃ - 6 + 1 / X₃) / 4 = (L / 2 - 1 / (2 * M)) ^ 2 - 3 - x₁ - x₂ := by
    have : (X₃ - 6 + 1 / X₃) / 4 + x₁ + x₂ =
        ((X₁ + X₂ + X₃) - 18 + (X₁ * X₂ + X₂ * X₃ + X₃ * X₁) / (X₁ * X₂ * X₃)) / 4 := by
      simp only [x₁, x₂]; field_simp [hX₁, hX₂, hX₃]; ring
    rw [hv1, hv2, hv3] at this
    have h2 : ((L ^ 2 + 6) - 18 + (1 - 2 * L * M) / M ^ 2) / 4 = (L / 2 - 1 / (2 * M)) ^ 2 - 3 := by
      field_simp [hM]; ring
    rw [h2] at this
    linear_combination this
  rw [hadd]
  simp only [isoGFun, dif_neg hX₁, dif_neg hX₂]
  rw [dif_neg (by rwa [haddX]), WeierstrassCurve.Affine.Point.add_of_X_ne hxne]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  constructor
  · rw [haddX, shortCurve_addX, hl_eq]; simp only [Int.cast_ofNat]; exact hx3
  · rw [haddX, haddY, shortCurve_addY, hl_eq]
    simp only [Int.cast_ofNat]
    have hneg_line := g_line_identity (X := X₃) (Y := L * X₃ + M) (L := L) (M := M)
      (by
        have hns := (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun hxy => hXne hxy.1)).1
        rw [haddX, haddY] at hns
        have := shortCurve_equation_iff.mp hns
        simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, one_mul] at this
        linear_combination this)
      rfl hX₃ hM
    rw [← hx3]
    linear_combination -hneg_line + hline1

private lemma isoGFun_isoFFun {F : Type*} [Field F] [CharZero F] [DecidableEq F] (P : EPoint F) :
    isoGFun (isoFFun P) = 2 • P := by
  rw [two_nsmul]
  rcases P with _ | ⟨x, y, h⟩
  · change isoGFun (isoFFun 0) = 0 + 0; simp [isoFFun, isoGFun]
  by_cases hx : x = 0
  · have hP : WeierstrassCurve.Affine.Point.some x y h = kerPtE F := by
      have hy : y = 0 := by have := shortCurve_equation_iff.mp h.1; rw [hx] at this; simp at this; exact this
      simp [kerPtE, hx, hy]
    rw [hP, kerPtE_add_self, (isoFFun_ker (kerPtE F)).mpr (Or.inr rfl)]; rfl
  have heq := shortCurve_equation_iff.mp h.1
  simp only [Int.cast_ofNat] at heq
  have hX_eq : x + 3 + 2 / x = y ^ 2 / x ^ 2 := by
    field_simp [hx]; linear_combination -heq
  by_cases hy : y = 0
  · have hX0 : x + 3 + 2 / x = 0 := by rw [hX_eq, hy]; simp
    have hPP : WeierstrassCurve.Affine.Point.some x y h + WeierstrassCurve.Affine.Point.some x y h = 0 :=
      WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [shortCurve_negY, hy, neg_zero])
    rw [hPP]; simp [isoFFun, isoGFun, hx, hX0]
  · have hXne : x + 3 + 2 / x ≠ 0 := by
      rw [hX_eq]; exact div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
    have hy_ne : y ≠ -y := fun hneg => hy (by linear_combination hneg / 2)
    have hxy_ne : ¬(x = x ∧ y = (curveE F).toAffine.negY x y) := by
      rw [shortCurve_negY]; exact fun h' => hy_ne h'.2
    rw [WeierstrassCurve.Affine.Point.add_some hxy_ne]
    simp only [isoFFun, dif_neg hx, isoGFun, dif_neg hXne, WeierstrassCurve.Affine.Point.some.injEq]
    rw [shortCurve_addX, shortCurve_addY, shortCurve_slope_eq hy_ne]
    simp only [Int.cast_ofNat]
    constructor
    · rw [hX_eq]; field_simp [hx, hy]; grind
    · rw [hX_eq]; field_simp [hx, hy]; grind

private lemma isoFFun_isoGFun {F : Type*} [Field F] [CharZero F] [DecidableEq F] (Q : E'Point F) :
    isoFFun (isoGFun Q) = 2 • Q := by
  rw [two_nsmul]
  rcases Q with _ | ⟨X, Y, h⟩
  · change isoFFun (isoGFun 0) = 0 + 0; simp [isoFFun, isoGFun]
  by_cases hX : X = 0
  · have hQ : WeierstrassCurve.Affine.Point.some X Y h = kerPtE' F := by
      have hY : Y = 0 := by have := shortCurve_equation_iff.mp h.1; rw [hX] at this; simp at this; exact this
      simp [kerPtE', hX, hY]
    rw [hQ, kerPtE'_add_self, (isoGFun_ker (kerPtE' F)).mpr (Or.inr rfl)]; rfl
  have heq := shortCurve_equation_iff.mp h.1
  simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, one_mul] at heq
  have hx'_eq : (X - 6 + 1 / X) / 4 = Y ^ 2 / (4 * X ^ 2) := by
    field_simp [hX]; linear_combination -heq
  by_cases hY : Y = 0
  · have hx'0 : (X - 6 + 1 / X) / 4 = 0 := by rw [hx'_eq, hY]; simp
    have hQQ : WeierstrassCurve.Affine.Point.some X Y h + WeierstrassCurve.Affine.Point.some X Y h = 0 :=
      WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [shortCurve_negY, hY, neg_zero])
    rw [hQQ]; simp only [isoGFun, dif_neg hX, isoFFun, dif_pos hx'0]
  · have hx'ne : (X - 6 + 1 / X) / 4 ≠ 0 := by
      rw [hx'_eq]; exact div_ne_zero (pow_ne_zero 2 hY) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hX))
    have hY_ne : Y ≠ -Y := fun hneg => hY (by linear_combination hneg / 2)
    have hXY_ne : ¬(X = X ∧ Y = (curveE' F).toAffine.negY X Y) := by
      rw [shortCurve_negY]; exact fun h' => hY_ne h'.2
    rw [WeierstrassCurve.Affine.Point.add_some hXY_ne]
    simp only [isoGFun, dif_neg hX, isoFFun, dif_neg hx'ne, WeierstrassCurve.Affine.Point.some.injEq]
    rw [shortCurve_addX, shortCurve_addY, shortCurve_slope_eq hY_ne]
    simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one]
    constructor
    · rw [hx'_eq]; field_simp [hX, hY]; grind
    · rw [hx'_eq]; field_simp [hX, hY]; grind

private lemma mapShortPoint_isoFFun {F K : Type*} [Field F] [CharZero F] [Field K] [CharZero K]
    (φ : F →+* K) (P : EPoint F) :
    mapShortPoint (-6) 1 φ (isoFFun P) = isoFFun (mapShortPoint 3 2 φ P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · by_cases hx : x = 0
    · simp [isoFFun, mapShortPoint, hx]
    · have hφx : φ x ≠ 0 := fun h0 => hx (φ.injective (by simpa using h0))
      simp only [isoFFun, mapShortPoint, dif_neg hx, dif_neg hφx, WeierstrassCurve.Affine.Point.some.injEq]
      simp [map_add, map_sub, map_mul, map_div₀, map_pow, map_ofNat]

private lemma mapShortPoint_isoGFun {F K : Type*} [Field F] [CharZero F] [Field K] [CharZero K]
    (φ : F →+* K) (Q : E'Point F) :
    mapShortPoint 3 2 φ (isoGFun Q) = isoGFun (mapShortPoint (-6) 1 φ Q) := by
  rcases Q with _ | ⟨X, Y, h⟩
  · rfl
  · by_cases hX : X = 0
    · simp [isoGFun, mapShortPoint, hX]
    · have hφX : φ X ≠ 0 := fun h0 => hX (φ.injective (by simpa using h0))
      simp only [isoGFun, mapShortPoint, dif_neg hX, dif_neg hφX, WeierstrassCurve.Affine.Point.some.injEq]
      simp [map_add, map_sub, map_mul, map_div₀, map_pow, map_ofNat]

private lemma isoFFun_surjective_complex (Q : E'Point ℂ) : ∃ P : EPoint ℂ, isoFFun P = Q := by
  rcases Q with _ | ⟨X, Y, hQ⟩
  · exact ⟨0, rfl⟩
  have heqQ := shortCurve_equation_iff.mp hQ.1
  simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, one_mul] at heqQ
  let poly : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C (3 - X) * Polynomial.X + Polynomial.C 2
  have hdeg : poly.degree ≠ 0 := by
    have hmon : poly.Monic := by
      have : poly = Polynomial.X ^ 2 + (Polynomial.C (3 - X) * Polynomial.X + Polynomial.C 2) := by ring
      rw [this]
      refine Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2) ?_
      exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt
        (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by norm_num))
        (lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)))
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero]
    have hnat : poly.natDegree = 2 := by
      have : poly = Polynomial.X ^ 2 + (Polynomial.C (3 - X) * Polynomial.X + Polynomial.C 2) := by ring
      rw [this, Polynomial.natDegree_add_eq_left_of_degree_lt]
      · exact Polynomial.natDegree_X_pow 2
      · exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt
          (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by norm_num))
          (lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)))
    rw [hnat]; norm_num
  obtain ⟨x, hxroot⟩ := IsAlgClosed.exists_root poly hdeg
  have hxpoly : x ^ 2 + (3 - X) * x + 2 = 0 := by simpa [poly] using hxroot
  have hx0 : x ≠ 0 := by intro h0; rw [h0] at hxpoly; norm_num at hxpoly
  have hXeq : x + 3 + 2 / x = X := by field_simp [hx0]; linear_combination hxpoly
  by_cases hx2 : x ^ 2 = 2
  · have hY0 : Y = 0 := by
      have : Y ^ 2 = 0 := by
        rw [heqQ, ← hXeq]
        field_simp [hx0]
        linear_combination (x ^ 2 + 3 * x + 2) * (x ^ 2 - 2) * hx2
      exact sq_eq_zero_iff.mp this
    let py : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C (x ^ 3 + 3 * x ^ 2 + 2 * x)
    have hpy : py.degree ≠ 0 := by
      have hdeg2 : py.degree = 2 := Polynomial.degree_X_pow_sub_C (by norm_num) _
      rw [hdeg2]; norm_num
    obtain ⟨y, hyroot⟩ := IsAlgClosed.exists_root py hpy
    have hyeq : y ^ 2 = x ^ 3 + 3 * x ^ 2 + 2 * x := sub_eq_zero.mp (by simpa [py] using hyroot)
    have hns : (curveE ℂ).toAffine.Nonsingular x y :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular).mp (shortCurve_equation_iff.mpr (by simpa using hyeq))
    refine ⟨.some x y hns, ?_⟩
    simp only [isoFFun, dif_neg hx0, WeierstrassCurve.Affine.Point.some.injEq]
    refine ⟨hXeq, ?_⟩
    rw [hx2, hY0]; field_simp; ring
  · have hd : 1 - 2 / x ^ 2 ≠ 0 := by
      intro h0; apply hx2; field_simp [hx0] at h0; linear_combination h0
    let y : ℂ := Y / (1 - 2 / x ^ 2)
    have hyeq : y ^ 2 = x ^ 3 + 3 * x ^ 2 + 2 * x := by
      have hY2 : Y ^ 2 = (x ^ 3 + 3 * x ^ 2 + 2 * x) * (1 - 2 / x ^ 2) ^ 2 := by
        rw [heqQ, ← hXeq]; field_simp [hx0]; ring
      simp only [y, div_pow, hY2, mul_div_cancel_right₀ _ (pow_ne_zero 2 hd)]
    have hns : (curveE ℂ).toAffine.Nonsingular x y :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular).mp (shortCurve_equation_iff.mpr (by simpa using hyeq))
    refine ⟨.some x y hns, ?_⟩
    simp only [isoFFun, dif_neg hx0, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hXeq, div_mul_cancel₀ Y hd⟩

private lemma isoGFun_surjective_complex (P : EPoint ℂ) : ∃ Q : E'Point ℂ, isoGFun Q = P := by
  rcases P with _ | ⟨x, y, hP⟩
  · exact ⟨0, rfl⟩
  have heqP := shortCurve_equation_iff.mp hP.1
  simp only [Int.cast_ofNat] at heqP
  let poly : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C (-6 - 4 * x) * Polynomial.X + Polynomial.C 1
  have hdeg : poly.degree ≠ 0 := by
    have hnat : poly.natDegree = 2 := by
      have : poly = Polynomial.X ^ 2 + (Polynomial.C (-6 - 4 * x) * Polynomial.X + Polynomial.C 1) := by ring
      rw [this, Polynomial.natDegree_add_eq_left_of_degree_lt]
      · exact Polynomial.natDegree_X_pow 2
      · exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt
          (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by norm_num))
          (lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)))
    have hne : poly ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hnat; norm_num at hnat
    rw [Polynomial.degree_eq_natDegree hne, hnat]; norm_num
  obtain ⟨X, hXroot⟩ := IsAlgClosed.exists_root poly hdeg
  have hXpoly : X ^ 2 + (-6 - 4 * x) * X + 1 = 0 := by simpa [poly] using hXroot
  have hX0 : X ≠ 0 := by intro h0; rw [h0] at hXpoly; norm_num at hXpoly
  have hxeq : (X - 6 + 1 / X) / 4 = x := by field_simp [hX0]; linear_combination hXpoly
  by_cases hX2 : X ^ 2 = 1
  · have hy0 : y = 0 := by
      have : y ^ 2 = 0 := by
        rw [heqP, ← hxeq]
        field_simp [hX0]
        linear_combination (X ^ 2 - 6 * X + 1) * (X ^ 2 - 1) * hX2
      exact sq_eq_zero_iff.mp this
    let pY : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C (X ^ 3 - 6 * X ^ 2 + X)
    have hpY : pY.degree ≠ 0 := by
      have hdeg2 : pY.degree = 2 := Polynomial.degree_X_pow_sub_C (by norm_num) _
      rw [hdeg2]; norm_num
    obtain ⟨Y, hYroot⟩ := IsAlgClosed.exists_root pY hpY
    have hYeq : Y ^ 2 = X ^ 3 - 6 * X ^ 2 + X := sub_eq_zero.mp (by simpa [pY] using hYroot)
    have hns : (curveE' ℂ).toAffine.Nonsingular X Y :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular).mp (shortCurve_equation_iff.mpr (by
        simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, one_mul]; linear_combination hYeq))
    refine ⟨.some X Y hns, ?_⟩
    simp only [isoGFun, dif_neg hX0, WeierstrassCurve.Affine.Point.some.injEq]
    refine ⟨hxeq, ?_⟩
    rw [hX2, hy0]; field_simp; ring
  · have hd : 1 - 1 / X ^ 2 ≠ 0 := by
      intro h0; apply hX2; field_simp [hX0] at h0; linear_combination h0
    let Y : ℂ := 8 * y / (1 - 1 / X ^ 2)
    have hYeq : Y ^ 2 = X ^ 3 - 6 * X ^ 2 + X := by
      have hy2 : (8 * y) ^ 2 = (X ^ 3 - 6 * X ^ 2 + X) * (1 - 1 / X ^ 2) ^ 2 := by
        rw [show (8 * y) ^ 2 = 64 * y ^ 2 by ring, heqP, ← hxeq]; field_simp [hX0]; ring
      simp only [Y, div_pow, hy2, mul_div_cancel_right₀ _ (pow_ne_zero 2 hd)]
    have hns : (curveE' ℂ).toAffine.Nonsingular X Y :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular).mp (shortCurve_equation_iff.mpr (by
        simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, one_mul]; linear_combination hYeq))
    refine ⟨.some X Y hns, ?_⟩
    simp only [isoGFun, dif_neg hX0, WeierstrassCurve.Affine.Point.some.injEq]
    refine ⟨hxeq, ?_⟩
    simp only [Y]; field_simp [hd]

lemma part3 :
    (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F],
      isoFFun (0 : EPoint F) = 0 ∧
      (∀ P Q : EPoint F, isoFFun (P + Q) = isoFFun P + isoFFun Q) ∧
      isoGFun (0 : E'Point F) = 0 ∧
      (∀ P Q : E'Point F, isoGFun (P + Q) = isoGFun P + isoGFun Q) ∧
      (∀ P : EPoint F, isoGFun (isoFFun P) = 2 • P) ∧
      (∀ Q : E'Point F, isoFFun (isoGFun Q) = 2 • Q) ∧
      (∀ P : EPoint F, isoFFun P = 0 ↔ P = 0 ∨ P = kerPtE F) ∧
      kerPtE F ≠ 0 ∧
      (∀ Q : E'Point F, isoGFun Q = 0 ↔ Q = 0 ∨ Q = kerPtE' F) ∧
      kerPtE' F ≠ 0) ∧
    (∀ (F K : Type) [Field F] [CharZero F] [Field K] [CharZero K] (φ : F →+* K),
      (∀ P : EPoint F, mapShortPoint (-6) 1 φ (isoFFun P) = isoFFun (mapShortPoint 3 2 φ P)) ∧
      (∀ Q : E'Point F, mapShortPoint 3 2 φ (isoGFun Q) = isoGFun (mapShortPoint (-6) 1 φ Q))) ∧
    (∀ Q : E'Point ℂ, ∃ P₁ P₂ : EPoint ℂ,
      P₁ ≠ P₂ ∧ (∀ P : EPoint ℂ, isoFFun P = Q ↔ P = P₁ ∨ P = P₂) ∧
      (P₁ + P₂) - (0 + kerPtE ℂ) = isoGFun Q) ∧
    (∀ P : EPoint ℂ, ∃ Q₁ Q₂ : E'Point ℂ,
      Q₁ ≠ Q₂ ∧ (∀ Q : E'Point ℂ, isoGFun Q = P ↔ Q = Q₁ ∨ Q = Q₂) ∧
      (Q₁ + Q₂) - (0 + kerPtE' ℂ) = isoFFun P) := by
  open scoped Classical in
  refine ⟨fun F _ _ _ => ⟨rfl, isoFFun_add, rfl, isoGFun_add, isoGFun_isoFFun, isoFFun_isoGFun,
    isoFFun_ker, WeierstrassCurve.Affine.Point.some_ne_zero _, isoGFun_ker,
    WeierstrassCurve.Affine.Point.some_ne_zero _⟩,
    fun F K _ _ _ _ φ => ⟨mapShortPoint_isoFFun φ, mapShortPoint_isoGFun φ⟩, ?_, ?_⟩
  · intro Q
    obtain ⟨P₁, hP₁⟩ := isoFFun_surjective_complex Q
    refine ⟨P₁, P₁ + kerPtE ℂ, ?_, ?_, ?_⟩
    · intro h
      have : kerPtE ℂ = 0 := by
        have := congrArg (fun x => x - P₁) h; simpa using this.symm
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ this
    · intro P
      constructor
      · intro hP
        have h0 : isoFFun (P - P₁) = 0 := by
          rw [sub_eq_add_neg, isoFFun_add, isoFFun_neg, hP, hP₁, add_neg_cancel]
        rcases (isoFFun_ker _).mp h0 with h | h
        · left; exact sub_eq_zero.mp h
        · right; rw [← h]; abel
      · rintro (rfl | rfl)
        · exact hP₁
        · rw [isoFFun_add_kerPtE, hP₁]
    · rw [← hP₁, isoGFun_isoFFun, two_nsmul]; abel
  · intro P
    obtain ⟨Q₁, hQ₁⟩ := isoGFun_surjective_complex P
    refine ⟨Q₁, Q₁ + kerPtE' ℂ, ?_, ?_, ?_⟩
    · intro h
      have : kerPtE' ℂ = 0 := by
        have := congrArg (fun x => x - Q₁) h; simpa using this.symm
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ this
    · intro Q
      constructor
      · intro hQ
        have h0 : isoGFun (Q - Q₁) = 0 := by
          rw [sub_eq_add_neg, isoGFun_add, isoGFun_neg, hQ, hQ₁, add_neg_cancel]
        rcases (isoGFun_ker _).mp h0 with h | h
        · left; exact sub_eq_zero.mp h
        · right; rw [← h]; abel
      · rintro (rfl | rfl)
        · exact hQ₁
        · rw [isoGFun_add_kerPtE', hQ₁]
    · rw [← hQ₁, isoFFun_isoGFun, two_nsmul]; abel

/-! ## Part 4: Twisting Involutions, Galois Actions, and K-Polarization lambda -/

private lemma mapShortPoint_comp {a₂ a₄ : ℤ} {F K M : Type*} [Field F] [Field K] [Field M]
    [(shortCurve a₂ a₄ K).IsElliptic] [(shortCurve a₂ a₄ M).IsElliptic]
    (ψ : K →+* M) (φ : F →+* K) (P : (shortCurve a₂ a₄ F).toAffine.Point) :
    mapShortPoint a₂ a₄ ψ (mapShortPoint a₂ a₄ φ P) = mapShortPoint a₂ a₄ (ψ.comp φ) P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

private lemma mapShortPoint_id {a₂ a₄ : ℤ} {F : Type*} [Field F] [(shortCurve a₂ a₄ F).IsElliptic]
    (P : (shortCurve a₂ a₄ F).toAffine.Point) :
    mapShortPoint a₂ a₄ (RingHom.id F) P = P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

private lemma mapShortPoint_neg {a₂ a₄ : ℤ} {F K : Type*} [Field F] [Field K]
    [(shortCurve a₂ a₄ K).IsElliptic] (φ : F →+* K) (P : (shortCurve a₂ a₄ F).toAffine.Point) :
    mapShortPoint a₂ a₄ φ (-P) = -mapShortPoint a₂ a₄ φ P := by
  rcases P with _ | ⟨x, y, h⟩
  · change mapShortPoint a₂ a₄ φ (-0) = -mapShortPoint a₂ a₄ φ 0; simp [mapShortPoint]
  · rw [shortCurve_neg_some]
    simp only [mapShortPoint]
    rw [shortCurve_neg_some]
    simp

private lemma sigmaL_comp_sigmaL : sigmaL.toRingHom.comp sigmaL.toRingHom = RingHom.id BaseField :=
  RingHom.ext fun x => sigmaL.left_inv x

open scoped Classical in
lemma part4 :
    (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F],
      tauFun (0 : EPoint F × E'Point F) = 0 ∧
      (∀ p q : EPoint F × E'Point F, tauFun (p + q) = tauFun p + tauFun q) ∧
      (∀ p : EPoint F × E'Point F, tauFun (tauFun p) = p) ∧
      tauDualFun (0 : EPoint F × E'Point F) = 0 ∧
      (∀ p q : EPoint F × E'Point F, tauDualFun (p + q) = tauDualFun p + tauDualFun q) ∧
      (∀ p : EPoint F × E'Point F, tauDualFun (tauDualFun p) = p) ∧
      lambdaFun (0 : EPoint F × E'Point F) = 0 ∧
      (∀ p q : EPoint F × E'Point F, lambdaFun (p + q) = lambdaFun p + lambdaFun q) ∧
      (∀ p : EPoint F × E'Point F, lambdaFun (tauFun p) = tauDualFun (lambdaFun p)) ∧
      (∀ p : EPoint F × E'Point F, muFun (lambdaFun p) = 6 • p) ∧
      (∀ p : EPoint F × E'Point F, lambdaFun (muFun p) = 6 • p)) ∧
    galActA 0 = 0 ∧
    (∀ p q, galActA (p + q) = galActA p + galActA q) ∧
    (∀ p, galActA (galActA p) = p) ∧
    galActADual 0 = 0 ∧
    (∀ p q, galActADual (p + q) = galActADual p + galActADual q) ∧
    (∀ p, galActADual (galActADual p) = p) ∧
    (∀ p ∈ AKPoints, lambdaFun p ∈ ADualKPoints) := by
  have hF : ∀ (F : Type) [Field F] [CharZero F] [DecidableEq F],
      tauFun (0 : EPoint F × E'Point F) = 0 ∧
      (∀ p q : EPoint F × E'Point F, tauFun (p + q) = tauFun p + tauFun q) ∧
      (∀ p : EPoint F × E'Point F, tauFun (tauFun p) = p) ∧
      tauDualFun (0 : EPoint F × E'Point F) = 0 ∧
      (∀ p q : EPoint F × E'Point F, tauDualFun (p + q) = tauDualFun p + tauDualFun q) ∧
      (∀ p : EPoint F × E'Point F, tauDualFun (tauDualFun p) = p) ∧
      lambdaFun (0 : EPoint F × E'Point F) = 0 ∧
      (∀ p q : EPoint F × E'Point F, lambdaFun (p + q) = lambdaFun p + lambdaFun q) ∧
      (∀ p : EPoint F × E'Point F, lambdaFun (tauFun p) = tauDualFun (lambdaFun p)) ∧
      (∀ p : EPoint F × E'Point F, muFun (lambdaFun p) = 6 • p) ∧
      (∀ p : EPoint F × E'Point F, lambdaFun (muFun p) = 6 • p) := by
    intro F _ _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext <;> simp [tauFun, isoGFun]
    · intro p q; ext <;> (simp [tauFun, isoGFun_add]; try abel)
    · intro p; ext <;> (simp [tauFun]; try abel)
    · ext <;> simp [tauDualFun, isoFFun]
    · intro p q; ext <;> (simp [tauDualFun, isoFFun_add]; try abel)
    · intro p; ext <;> (simp [tauDualFun, isoFFun_neg]; try abel)
    · ext <;> simp [lambdaFun, isoFFun, isoGFun]
    · intro p q; ext <;> (simp [lambdaFun, isoFFun_add, isoGFun_add, smul_add]; try abel)
    · intro p
      ext
      · simp [lambdaFun, tauFun, tauDualFun, smul_add, smul_neg]; abel
      · have h2f : isoFFun (2 • p.1) = 2 • isoFFun p.1 := by
          rw [two_nsmul, two_nsmul, isoFFun_add]
        simp [lambdaFun, tauFun, tauDualFun, sub_eq_add_neg, isoFFun_add, isoFFun_neg,
          isoFFun_isoGFun, h2f]; abel
    · intro p
      ext
      · simp [muFun, lambdaFun, sub_eq_add_neg, isoGFun_add, isoGFun_neg, isoGFun_isoFFun,
          smul_add, smul_neg]
        have h4g : isoGFun (4 • p.2) = 4 • isoGFun p.2 := by
          simp [show (4 : ℕ) • p.2 = p.2 + (p.2 + (p.2 + p.2)) by abel, isoGFun_add]; abel
        rw [h4g]; abel
      · have h2f : isoFFun (2 • p.1) = 2 • isoFFun p.1 := by
          rw [two_nsmul, two_nsmul, isoFFun_add]
        simp [muFun, lambdaFun, sub_eq_add_neg, isoFFun_add, isoFFun_neg, isoFFun_isoGFun,
          smul_add, smul_neg, h2f]; abel
    · intro p
      ext
      · simp [muFun, lambdaFun, isoGFun_add, isoGFun_isoFFun, smul_add]
        have h2g : isoGFun (2 • p.2) = 2 • isoGFun p.2 := by
          rw [two_nsmul, two_nsmul, isoGFun_add]
        rw [h2g]; abel
      · simp [muFun, lambdaFun, isoFFun_add, isoFFun_isoGFun, smul_add]
        have h4f : isoFFun (4 • p.1) = 4 • isoFFun p.1 := by
          simp [show (4 : ℕ) • p.1 = p.1 + (p.1 + (p.1 + p.1)) by abel, isoFFun_add]; abel
        rw [h4f]; abel
  refine ⟨hF, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [galActA, tauFun, mapShortPoint, isoGFun]
  · intro p q
    simp only [galActA, Prod.fst_add, Prod.snd_add, mapShortPoint_add]
    exact (hF BaseField).2.1
      (mapShortPoint 3 2 sigmaL.toRingHom p.1, mapShortPoint (-6) 1 sigmaL.toRingHom p.2)
      (mapShortPoint 3 2 sigmaL.toRingHom q.1, mapShortPoint (-6) 1 sigmaL.toRingHom q.2)
  · intro p
    simp only [galActA, tauFun, mapShortPoint_add, mapShortPoint_neg, mapShortPoint_isoGFun,
      mapShortPoint_comp, sigmaL_comp_sigmaL, mapShortPoint_id]
    ext
    · simp
    · rfl
  · ext <;> simp [galActADual, tauDualFun, mapShortPoint, isoFFun]
  · intro p q
    simp only [galActADual, Prod.fst_add, Prod.snd_add, mapShortPoint_add]
    exact (hF BaseField).2.2.2.2.1
      (mapShortPoint 3 2 sigmaL.toRingHom p.1, mapShortPoint (-6) 1 sigmaL.toRingHom p.2)
      (mapShortPoint 3 2 sigmaL.toRingHom q.1, mapShortPoint (-6) 1 sigmaL.toRingHom q.2)
  · intro p
    simp only [galActADual, tauDualFun, mapShortPoint_add, mapShortPoint_neg, mapShortPoint_isoFFun,
      mapShortPoint_comp, sigmaL_comp_sigmaL, mapShortPoint_id]
    ext
    · simp
    · simp [isoFFun_neg]
  · intro p hp
    change galActADual (lambdaFun p) = lambdaFun p
    have hcomm : galActADual (lambdaFun p) = lambdaFun (galActA p) := by
      have hlam_sig : (mapShortPoint 3 2 sigmaL.toRingHom (lambdaFun p).1,
          mapShortPoint (-6) 1 sigmaL.toRingHom (lambdaFun p).2) =
          lambdaFun (mapShortPoint 3 2 sigmaL.toRingHom p.1,
            mapShortPoint (-6) 1 sigmaL.toRingHom p.2) := by
        ext
        · simp only [lambdaFun, sub_eq_add_neg, two_nsmul, mapShortPoint_add, mapShortPoint_neg,
            mapShortPoint_isoGFun]
        · simp only [lambdaFun, show (4 : ℕ) • p.2 = p.2 + (p.2 + (p.2 + p.2)) by abel,
            show (4 : ℕ) • mapShortPoint (-6) 1 sigmaL.toRingHom p.2 =
              mapShortPoint (-6) 1 sigmaL.toRingHom p.2 +
              (mapShortPoint (-6) 1 sigmaL.toRingHom p.2 +
              (mapShortPoint (-6) 1 sigmaL.toRingHom p.2 +
              mapShortPoint (-6) 1 sigmaL.toRingHom p.2)) by abel,
            mapShortPoint_add, mapShortPoint_neg, mapShortPoint_isoFFun]
      simp only [galActADual, galActA, hlam_sig]
      exact ((hF BaseField).2.2.2.2.2.2.2.2.1 _).symm
    rw [hcomm, hp]

/-! ## Part 5: Valuation Helpers, Projective R'-Lifts, DualNumber Bijection, and Greenberg red2 -/

private lemma dual_snd_mul (x y : DualNumber ℂ) : (x * y).snd = x.fst * y.snd + y.fst * x.snd := by
  rw [TrivSqZeroExt.snd_mul]; simp [smul_eq_mul]; ring

private lemma vec3_val0 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_val1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_val2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma coeff_one_zero : ((1 : BaseField).coeff 0) = 1 := by
  rw [HahnSeries.coeff_one]; simp

private lemma coeff_one_one : ((1 : BaseField).coeff 1) = 0 := by
  rw [HahnSeries.coeff_one]; norm_num

private lemma coeff_intCast_zero (a : ℤ) : ((a : BaseField).coeff 0) = (a : ℂ) := by
  have : (a : BaseField) = HahnSeries.ofPowerSeries ℤ ℂ (a : BaseDVR) := by simp
  rw [this, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, LaurentSeries.coeff_coe_powerSeries]; simp

private lemma coeff_intCast_one (a : ℤ) : ((a : BaseField).coeff 1) = 0 := by
  have : (a : BaseField) = HahnSeries.ofPowerSeries ℤ ℂ (a : BaseDVR) := by simp
  rw [this, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, LaurentSeries.coeff_coe_powerSeries]
  rw [show (a : BaseDVR) = PowerSeries.C (a : ℂ) by simp, PowerSeries.coeff_C]; simp

private lemma coeff_natCast_zero (n : ℕ) : ((n : BaseField).coeff 0) = (n : ℂ) := by
  exact_mod_cast coeff_intCast_zero n

private lemma coeff_natCast_one (n : ℕ) : ((n : BaseField).coeff 1) = 0 := by
  exact_mod_cast coeff_intCast_one n

private lemma coeff_ofNat_zero (n : ℕ) [n.AtLeastTwo] :
    ((OfNat.ofNat n : BaseField).coeff 0) = (OfNat.ofNat n : ℂ) := by
  rw [← (Nat.cast_ofNat : (n : BaseField) = OfNat.ofNat n),
      ← (Nat.cast_ofNat : (n : ℂ) = OfNat.ofNat n)]
  exact coeff_natCast_zero n

private lemma coeff_ofNat_one (n : ℕ) [n.AtLeastTwo] :
    ((OfNat.ofNat n : BaseField).coeff 1) = 0 := by
  rw [← (Nat.cast_ofNat : (n : BaseField) = OfNat.ofNat n)]
  exact coeff_natCast_one n

private lemma shortCurve_f'_ne_of_y_zero {a₂ a₄ : ℤ} {x : ℂ}
    (h : (shortCurve a₂ a₄ ℂ).toAffine.Nonsingular x 0) :
    3 * x ^ 2 + 2 * (a₂ : ℂ) * x + (a₄ : ℂ) ≠ 0 := by
  have hns := (WeierstrassCurve.Affine.nonsingular_iff x 0).mp h
  rcases hns.2 with hx' | hy'
  · simp only [shortCurve, mul_zero] at hx'
    exact hx'.symm
  · exfalso; apply hy'; simp [shortCurve]

private lemma dual_snd_sq (x : DualNumber ℂ) : (x ^ 2).snd = 2 * x.fst * x.snd := by
  rw [sq, dual_snd_mul]; ring

private lemma dual_snd_cube (x : DualNumber ℂ) : (x ^ 3).snd = 3 * x.fst ^ 2 * x.snd := by
  rw [pow_succ, sq, dual_snd_mul, dual_snd_mul, TrivSqZeroExt.fst_mul]; ring

private lemma dual_snd_intCast_mul (n : ℤ) (x : DualNumber ℂ) :
    ((n : DualNumber ℂ) * x).snd = (n : ℂ) * x.snd := by
  rw [dual_snd_mul, TrivSqZeroExt.fst_intCast, TrivSqZeroExt.snd_intCast, mul_zero, add_zero]

private lemma coeff_order_ne_zero {x : BaseField} (hx : x ≠ 0) : x.coeff x.order ≠ 0 :=
  mt HahnSeries.coeff_order_eq_zero.mp hx

private lemma orderTop_eq_coe_order {x : BaseField} (hx : x ≠ 0) :
    x.orderTop = (x.order : WithTop ℤ) :=
  (HahnSeries.order_eq_orderTop_of_ne_zero hx).symm

private lemma ofPowerSeries_toPowerSeries {x : BaseField} (hx : (0 : WithTop ℤ) ≤ x.orderTop) :
    HahnSeries.ofPowerSeries ℤ ℂ (toPowerSeries x) = x := by
  ext n
  rcases lt_or_ge n 0 with hlt | hge
  · rw [ofPowerSeries_coeff_of_lt_zero (toPowerSeries x) hlt]
    exact (HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlt) hx)).symm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hge
    rw [LaurentSeries.coeff_coe_powerSeries, toPowerSeries, PowerSeries.coeff_mk]

private lemma orderTop_ofPowerSeries_ge_zero (f : BaseDVR) :
    (0 : WithTop ℤ) ≤ (HahnSeries.ofPowerSeries ℤ ℂ f).orderTop := by
  by_cases hf : HahnSeries.ofPowerSeries ℤ ℂ f = 0
  · rw [hf, HahnSeries.orderTop_zero]; exact le_top
  · rw [orderTop_eq_coe_order hf]
    apply WithTop.coe_le_coe.mpr
    by_contra hlt
    push Not at hlt
    have hmem := coeff_order_ne_zero hf
    have h0 := ofPowerSeries_coeff_of_lt_zero (f := f) hlt
    exact hmem h0

private lemma orderTop_intCast_ge_zero (a : ℤ) : (0 : WithTop ℤ) ≤ ((a : BaseField).orderTop) := by
  have : (a : BaseField) = HahnSeries.ofPowerSeries ℤ ℂ (a : BaseDVR) := by simp
  rw [this]; exact orderTop_ofPowerSeries_ge_zero _

private lemma orderTop_natCast_ge_zero (n : ℕ) : (0 : WithTop ℤ) ≤ ((n : BaseField).orderTop) := by
  exact_mod_cast orderTop_intCast_ge_zero n

private lemma orderTop_ofNat_ge_zero (n : ℕ) [n.AtLeastTwo] :
    (0 : WithTop ℤ) ≤ ((OfNat.ofNat n : BaseField).orderTop) := by
  rw [← (Nat.cast_ofNat : (n : BaseField) = OfNat.ofNat n)]
  exact orderTop_natCast_ge_zero n

private lemma orderTop_add_ge_zero {x y : BaseField}
    (hx : (0 : WithTop ℤ) ≤ x.orderTop) (hy : (0 : WithTop ℤ) ≤ y.orderTop) :
    (0 : WithTop ℤ) ≤ (x + y).orderTop :=
  le_trans (le_min hx hy) HahnSeries.min_orderTop_le_orderTop_add

private lemma orderTop_sub_ge_zero {x y : BaseField}
    (hx : (0 : WithTop ℤ) ≤ x.orderTop) (hy : (0 : WithTop ℤ) ≤ y.orderTop) :
    (0 : WithTop ℤ) ≤ (x - y).orderTop := by
  rw [sub_eq_add_neg]
  exact orderTop_add_ge_zero hx (by simpa [HahnSeries.orderTop_neg] using hy)

private lemma orderTop_mul_ge_zero {x y : BaseField}
    (hx : (0 : WithTop ℤ) ≤ x.orderTop) (hy : (0 : WithTop ℤ) ≤ y.orderTop) :
    (0 : WithTop ℤ) ≤ (x * y).orderTop := by
  rw [HahnSeries.orderTop_mul]
  exact add_nonneg hx hy

private lemma orderTop_pow_ge_zero {x : BaseField} (hx : (0 : WithTop ℤ) ≤ x.orderTop) (n : ℕ) :
    (0 : WithTop ℤ) ≤ (x ^ n).orderTop := by
  induction n with
  | zero => simp [HahnSeries.orderTop_one]
  | succ k ih => rw [pow_succ]; exact orderTop_mul_ge_zero ih hx

private lemma orderTop_div {x y : BaseField} (hy : y ≠ 0) :
    (x / y).orderTop + y.orderTop = x.orderTop := by
  rw [← HahnSeries.orderTop_mul, div_mul_cancel₀ _ hy]

private lemma orderTop_inv {y : BaseField} (hy : y ≠ 0) :
    y⁻¹.orderTop + y.orderTop = 0 := by
  rw [← HahnSeries.orderTop_mul, inv_mul_cancel₀ hy, HahnSeries.orderTop_one]

private lemma orderTop_ge_of_forall_lt {x : BaseField} {k : ℤ}
    (h : ∀ m : ℤ, m < k → x.coeff m = 0) : (k : WithTop ℤ) ≤ x.orderTop := by
  by_cases hx : x = 0
  · rw [hx, HahnSeries.orderTop_zero]; exact le_top
  · rw [orderTop_eq_coe_order hx]
    apply WithTop.coe_le_coe.mpr
    by_contra hlt; push Not at hlt
    exact coeff_order_ne_zero hx (h _ hlt)

private lemma orderTop_eq_zero_of_coeff_zero {x : BaseField}
    (hx : (0 : WithTop ℤ) ≤ x.orderTop) (h0 : x.coeff 0 ≠ 0) : x.orderTop = 0 := by
  have hx0 : x ≠ 0 := fun h => h0 (by simp [h])
  apply le_antisymm _ hx
  rw [orderTop_eq_coe_order hx0]
  exact WithTop.coe_le_coe.mpr (HahnSeries.order_le_of_coeff_ne_zero h0)

private lemma orderTop_ge_one_of_coeff_zero {x : BaseField}
    (hx : (0 : WithTop ℤ) ≤ x.orderTop) (h0 : x.coeff 0 = 0) : (1 : WithTop ℤ) ≤ x.orderTop := by
  apply orderTop_ge_of_forall_lt
  intro m hm
  rcases lt_or_eq_of_le (Int.le_sub_one_of_lt hm) with hlt | rfl
  · exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hx)
  · simpa using h0

private lemma orderTop_div_ge_zero {x y : BaseField}
    (hx : (0 : WithTop ℤ) ≤ x.orderTop) (hy : (0 : WithTop ℤ) ≤ y.orderTop) (hy0 : y.coeff 0 ≠ 0) :
    (0 : WithTop ℤ) ≤ (x / y).orderTop := by
  have hyne : y ≠ 0 := fun h => hy0 (by simp [h])
  have hyord : y.orderTop = 0 := orderTop_eq_zero_of_coeff_zero hy hy0
  have hd := orderTop_div (x := x) hyne
  rw [hyord, add_zero] at hd
  rw [hd]; exact hx

private lemma toPowerSeries_add {x y : BaseField} :
    toPowerSeries (x + y) = toPowerSeries x + toPowerSeries y := by
  ext n; simp [toPowerSeries]

private lemma toPowerSeries_sub {x y : BaseField} :
    toPowerSeries (x - y) = toPowerSeries x - toPowerSeries y := by
  ext n; simp [toPowerSeries]

private lemma toPowerSeries_neg {x : BaseField} :
    toPowerSeries (-x) = -toPowerSeries x := by
  ext n; simp [toPowerSeries]

private lemma toPowerSeries_mul {x y : BaseField}
    (hx : (0 : WithTop ℤ) ≤ x.orderTop) (hy : (0 : WithTop ℤ) ≤ y.orderTop) :
    toPowerSeries (x * y) = toPowerSeries x * toPowerSeries y := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
  rw [map_mul, ofPowerSeries_toPowerSeries hx, ofPowerSeries_toPowerSeries hy,
      ofPowerSeries_toPowerSeries (orderTop_mul_ge_zero hx hy)]

private lemma toPowerSeries_pow {x : BaseField} (hx : (0 : WithTop ℤ) ≤ x.orderTop) (n : ℕ) :
    toPowerSeries (x ^ n) = toPowerSeries x ^ n := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
  rw [map_pow, ofPowerSeries_toPowerSeries hx,
      ofPowerSeries_toPowerSeries (orderTop_pow_ge_zero hx n)]

private lemma toPowerSeries_intCast (a : ℤ) : toPowerSeries (a : BaseField) = (a : BaseDVR) := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
  rw [ofPowerSeries_toPowerSeries (orderTop_intCast_ge_zero a), map_intCast]

private lemma coeff_zero_mul_nonneg {x y : BaseField}
    (hx : (0 : WithTop ℤ) ≤ x.orderTop) (hy : (0 : WithTop ℤ) ≤ y.orderTop) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  have h := congrArg (fun f => TrivSqZeroExt.fst (modU2 f)) (toPowerSeries_mul hx hy)
  simp only [map_mul, TrivSqZeroExt.fst_mul, modU2_fst, toPowerSeries, PowerSeries.coeff_mk,
    Nat.cast_zero] at h
  exact h

private lemma coeff_one_mul_nonneg {x y : BaseField}
    (hx : (0 : WithTop ℤ) ≤ x.orderTop) (hy : (0 : WithTop ℤ) ≤ y.orderTop) :
    (x * y).coeff 1 = x.coeff 0 * y.coeff 1 + x.coeff 1 * y.coeff 0 := by
  have h := congrArg (fun f => TrivSqZeroExt.snd (modU2 f)) (toPowerSeries_mul hx hy)
  simp only [map_mul, dual_snd_mul, modU2_fst, modU2_snd, toPowerSeries,
    PowerSeries.coeff_mk, Nat.cast_zero, Nat.cast_one] at h
  linear_combination h

private lemma coeff_zero_div_nonneg {x y : BaseField}
    (hx : (0 : WithTop ℤ) ≤ x.orderTop) (hy : (0 : WithTop ℤ) ≤ y.orderTop) (hy0 : y.coeff 0 ≠ 0) :
    (x / y).coeff 0 = x.coeff 0 / y.coeff 0 := by
  have hyne : y ≠ 0 := fun h => hy0 (by simp [h])
  have hq := orderTop_div_ge_zero hx hy hy0
  have h := coeff_zero_mul_nonneg hq hy
  rw [div_mul_cancel₀ _ hyne] at h
  field_simp [hy0]; linear_combination -h

private lemma coeff_one_div_nonneg {x y : BaseField}
    (hx : (0 : WithTop ℤ) ≤ x.orderTop) (hy : (0 : WithTop ℤ) ≤ y.orderTop) (hy0 : y.coeff 0 ≠ 0) :
    (x / y).coeff 1 = (x.coeff 1 * y.coeff 0 - x.coeff 0 * y.coeff 1) / y.coeff 0 ^ 2 := by
  have hyne : y ≠ 0 := fun h => hy0 (by simp [h])
  have hq := orderTop_div_ge_zero hx hy hy0
  have h0 := coeff_zero_div_nonneg hx hy hy0
  have h1 := coeff_one_mul_nonneg hq hy
  rw [div_mul_cancel₀ _ hyne, h0] at h1
  have h1' : x.coeff 1 * y.coeff 0 = x.coeff 0 * y.coeff 1 + (x / y).coeff 1 * y.coeff 0 ^ 2 := by
    rw [h1]; field_simp [hy0]
  field_simp [hy0]; linear_combination -h1'

private lemma modU2_toPowerSeries_div {x y : BaseField}
    (hx : (0 : WithTop ℤ) ≤ x.orderTop) (hy : (0 : WithTop ℤ) ≤ y.orderTop) (hy0 : y.coeff 0 ≠ 0) :
    modU2 (toPowerSeries (x / y)) * modU2 (toPowerSeries y) = modU2 (toPowerSeries x) := by
  have hyne : y ≠ 0 := fun h => hy0 (by simp [h])
  rw [← map_mul, ← toPowerSeries_mul (orderTop_div_ge_zero hx hy hy0) hy, div_mul_cancel₀ _ hyne]

private lemma finite_point_data {a₂ a₄ : ℤ} [(shortCurve a₂ a₄ ℂ).IsElliptic]
    {x y : BaseField} (h : (shortCurve a₂ a₄ BaseField).toAffine.Nonsingular x y)
    (hx : (0 : WithTop ℤ) ≤ x.orderTop) :
    (0 : WithTop ℤ) ≤ y.orderTop ∧
    (shortCurve a₂ a₄ ℂ).toAffine.Nonsingular (x.coeff 0) (y.coeff 0) ∧
    (let v := (red2Fun a₂ a₄ (.some x y h)).2
     x.coeff 1 = 2 * y.coeff 0 * v ∧
     y.coeff 1 = (3 * x.coeff 0 ^ 2 + 2 * (a₂ : ℂ) * x.coeff 0 + (a₄ : ℂ)) * v) := by
  have heq := shortCurve_equation_iff.mp h.1
  have hrhs : (0 : WithTop ℤ) ≤ (x ^ 3 + (a₂ : BaseField) * x ^ 2 + (a₄ : BaseField) * x).orderTop :=
    orderTop_add_ge_zero (orderTop_add_ge_zero (orderTop_pow_ge_zero hx 3)
      (orderTop_mul_ge_zero (orderTop_intCast_ge_zero a₂) (orderTop_pow_ge_zero hx 2)))
      (orderTop_mul_ge_zero (orderTop_intCast_ge_zero a₄) hx)
  have hy : (0 : WithTop ℤ) ≤ y.orderTop := by
    by_cases hy0 : y = 0
    · rw [hy0, HahnSeries.orderTop_zero]; exact le_top
    · rw [← heq, sq, HahnSeries.orderTop_mul, orderTop_eq_coe_order hy0, ← WithTop.coe_add] at hrhs
      have hk : (0 : ℤ) ≤ y.order + y.order := WithTop.coe_le_coe.mp hrhs
      rw [orderTop_eq_coe_order hy0]
      exact WithTop.coe_le_coe.mpr (by omega)
  have hps : toPowerSeries y ^ 2 = toPowerSeries x ^ 3 + (a₂ : BaseDVR) * toPowerSeries x ^ 2 +
      (a₄ : BaseDVR) * toPowerSeries x := by
    rw [← toPowerSeries_pow hy 2, ← toPowerSeries_pow hx 3, ← toPowerSeries_pow hx 2,
        ← toPowerSeries_intCast a₂, ← toPowerSeries_intCast a₄,
        ← toPowerSeries_mul (orderTop_intCast_ge_zero a₂) (orderTop_pow_ge_zero hx 2),
        ← toPowerSeries_mul (orderTop_intCast_ge_zero a₄) hx,
        ← toPowerSeries_add, ← toPowerSeries_add, heq]
  have hdual := congrArg modU2 hps
  simp only [map_pow, map_add, map_mul, map_intCast] at hdual
  have hfst := congrArg TrivSqZeroExt.fst hdual
  have hsnd := congrArg TrivSqZeroExt.snd hdual
  simp only [TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.fst_intCast, modU2_fst, toPowerSeries, PowerSeries.coeff_mk,
    Nat.cast_zero] at hfst
  have h0 : (shortCurve a₂ a₄ ℂ).toAffine.Nonsingular (x.coeff 0) (y.coeff 0) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp (shortCurve_equation_iff.mpr hfst)
  -- Tangent equation: 2 * y₀ * y₁ = (3 * x₀^2 + 2 * a₂ * x₀ + a₄) * x₁
  have htan : 2 * y.coeff 0 * y.coeff 1 =
      (3 * x.coeff 0 ^ 2 + 2 * (a₂ : ℂ) * x.coeff 0 + (a₄ : ℂ)) * x.coeff 1 := by
    simp only [TrivSqZeroExt.snd_add, dual_snd_sq, dual_snd_cube, dual_snd_intCast_mul,
      modU2_fst, modU2_snd, toPowerSeries, PowerSeries.coeff_mk, Nat.cast_zero,
      Nat.cast_one] at hsnd
    linear_combination hsnd
  refine ⟨hy, h0, ?_⟩
  simp only [red2Fun, if_pos hx, dif_pos h0]
  by_cases hy0 : y.coeff 0 = 0
  · simp only [if_neg (not_not.mpr hy0)]
    have hf'_ne : 3 * x.coeff 0 ^ 2 + 2 * (a₂ : ℂ) * x.coeff 0 + (a₄ : ℂ) ≠ 0 :=
      shortCurve_f'_ne_of_y_zero (hy0 ▸ h0)
    have hx10 : x.coeff 1 = 0 := by
      rw [hy0, mul_zero, zero_mul] at htan
      exact (mul_eq_zero.mp htan.symm).resolve_left hf'_ne
    exact ⟨by rw [hy0, hx10]; ring, (mul_div_cancel₀ _ hf'_ne).symm⟩
  · simp only [if_pos hy0]
    have h2y0 : 2 * y.coeff 0 ≠ 0 := mul_ne_zero two_ne_zero hy0
    refine ⟨(mul_div_cancel₀ _ h2y0).symm, ?_⟩
    field_simp [hy0]; linear_combination htan

private lemma infinite_point_data {a₂ a₄ : ℤ}
    {x y : BaseField} (h : (shortCurve a₂ a₄ BaseField).toAffine.Nonsingular x y)
    (hx : ¬((0 : WithTop ℤ) ≤ x.orderTop)) :
    x ≠ 0 ∧ y ≠ 0 ∧
    (∃ m : ℤ, 1 ≤ m ∧ x.orderTop = (-2 * m : ℤ) ∧ y.orderTop = (-3 * m : ℤ)) ∧
    (1 : WithTop ℤ) ≤ (-x / y).orderTop ∧
    (3 : WithTop ℤ) ≤ (-1 / y).orderTop ∧
    (-x / y).coeff 0 = 0 ∧ (-1 / y).coeff 0 = 0 ∧ (-1 / y).coeff 1 = 0 := by
  have hxlt : x.orderTop < 0 := lt_of_not_ge hx
  have hxne : x ≠ 0 := fun h0 => by rw [h0, HahnSeries.orderTop_zero] at hxlt; exact not_lt_of_ge le_top hxlt
  have heq := shortCurve_equation_iff.mp h.1
  obtain ⟨kx, hkx⟩ : ∃ kx : ℤ, x.orderTop = kx := ⟨x.order, orderTop_eq_coe_order hxne⟩
  have hkx_neg : kx < 0 := WithTop.coe_lt_coe.mp (hkx ▸ hxlt)
  have h3_ord : (x ^ 3).orderTop = ((3 * kx : ℤ) : WithTop ℤ) := by
    rw [pow_succ, sq, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hkx,
      ← WithTop.coe_add, ← WithTop.coe_add]
    exact congrArg WithTop.some (by omega)
  have hlt1 : (x ^ 3).orderTop < ((a₂ : BaseField) * x ^ 2 + (a₄ : BaseField) * x).orderTop := by
    have h2 : ((2 * kx : ℤ) : WithTop ℤ) ≤ ((a₂ : BaseField) * x ^ 2).orderTop := by
      rw [HahnSeries.orderTop_mul, sq, HahnSeries.orderTop_mul, hkx]
      calc ((2 * kx : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) + ((kx : WithTop ℤ) + (kx : WithTop ℤ)) := by
            rw [← WithTop.coe_add, ← WithTop.coe_add]; exact congrArg WithTop.some (by omega)
        _ ≤ (a₂ : BaseField).orderTop + ((kx : WithTop ℤ) + (kx : WithTop ℤ)) :=
            add_le_add (orderTop_intCast_ge_zero a₂) le_rfl
    have h1 : ((2 * kx : ℤ) : WithTop ℤ) ≤ ((a₄ : BaseField) * x).orderTop := by
      rw [HahnSeries.orderTop_mul, hkx]
      have hkx2 : ((2 * kx : ℤ) : WithTop ℤ) ≤ (kx : WithTop ℤ) := WithTop.coe_le_coe.mpr (by omega)
      calc ((2 * kx : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) + ((2 * kx : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add]; exact congrArg WithTop.some (by omega)
        _ ≤ (a₄ : BaseField).orderTop + (kx : WithTop ℤ) := add_le_add (orderTop_intCast_ge_zero a₄) hkx2
    have h21 := le_trans (le_min h2 h1) HahnSeries.min_orderTop_le_orderTop_add
    exact lt_of_lt_of_le (h3_ord ▸ WithTop.coe_lt_coe.mpr (by omega)) h21
  have hy2ord : (y ^ 2).orderTop = ((3 * kx : ℤ) : WithTop ℤ) := by
    have hr : x ^ 3 + (a₂ : BaseField) * x ^ 2 + (a₄ : BaseField) * x =
        x ^ 3 + ((a₂ : BaseField) * x ^ 2 + (a₄ : BaseField) * x) := by ring
    rw [heq, hr, ← h3_ord]
    exact HahnSeries.orderTop_add_eq_left hlt1
  have hyne : y ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero, HahnSeries.orderTop_zero] at hy2ord
    exact WithTop.top_ne_coe hy2ord
  obtain ⟨ky, hky⟩ : ∃ ky : ℤ, y.orderTop = ky := ⟨y.order, orderTop_eq_coe_order hyne⟩
  have h23 : 2 * ky = 3 * kx := by
    rw [sq, HahnSeries.orderTop_mul, hky, ← WithTop.coe_add] at hy2ord
    have := WithTop.coe_injective hy2ord
    omega
  set m : ℤ := kx - ky
  have hm1 : 1 ≤ m := by omega
  have hkx_m : kx = -2 * m := by omega
  have hky_m : ky = -3 * m := by omega
  have hz_ord : (-x / y).orderTop = (m : WithTop ℤ) := by
    have hzne : -x / y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hxne) hyne
    have hd := orderTop_div (x := -x) hyne
    rw [HahnSeries.orderTop_neg, hkx, hky, hkx_m, hky_m, orderTop_eq_coe_order hzne,
        ← WithTop.coe_add] at hd
    have : (-x / y).order + -3 * m = -2 * m := WithTop.coe_injective hd
    rw [orderTop_eq_coe_order hzne]
    exact congrArg WithTop.some (by omega)
  have hw_ord : (-1 / y).orderTop = ((3 * m : ℤ) : WithTop ℤ) := by
    have hwne : (-1 : BaseField) / y ≠ 0 := div_ne_zero (by norm_num) hyne
    have hd := orderTop_div (x := (-1 : BaseField)) hyne
    rw [HahnSeries.orderTop_neg, HahnSeries.orderTop_one, hky, hky_m, orderTop_eq_coe_order hwne,
        ← WithTop.coe_add] at hd
    have : (-1 / y).order + -3 * m = 0 := WithTop.coe_injective hd
    rw [orderTop_eq_coe_order hwne]
    exact congrArg WithTop.some (by omega)
  have hz_ge1 : (1 : WithTop ℤ) ≤ (-x / y).orderTop := by
    rw [hz_ord]; exact WithTop.coe_le_coe.mpr hm1
  have hw_ge3 : ((3 : ℤ) : WithTop ℤ) ≤ (-1 / y).orderTop := by
    rw [hw_ord]; exact WithTop.coe_le_coe.mpr (by omega)
  refine ⟨hxne, hyne, ⟨m, hm1, hkx_m ▸ hkx, hky_m ▸ hky⟩, hz_ge1, by exact_mod_cast hw_ge3, ?_, ?_, ?_⟩
  · exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)) hz_ge1)
  · exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 3)) hw_ge3)
  · exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (1 : ℤ) < 3)) hw_ge3)

private lemma projLift_properties (a₂ a₄ : ℤ) [(shortCurve a₂ a₄ ℂ).IsElliptic]
    (P : (shortCurve a₂ a₄ BaseField).toAffine.Point) :
    (shortCurve a₂ a₄ BaseDVR).toProjective.Equation (projLift a₂ a₄ P) ∧
    IsPrimitiveTriple (PowerSeries.constantCoeff (R := ℂ)) (projLift a₂ a₄ P) ∧
    (⟦HahnSeries.ofPowerSeries ℤ ℂ ∘ projLift a₂ a₄ P⟧ :
      WeierstrassCurve.Projective.PointClass BaseField) = P.toProjective.point ∧
    modU2 ∘ projLift a₂ a₄ P = dualProj a₂ a₄ (red2Fun a₂ a₄ P) := by
  open scoped Classical in
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [WeierstrassCurve.Projective.equation_iff]; simp [projLift, shortCurve]
    · right; left; simp [projLift]
    · change (⟦HahnSeries.ofPowerSeries ℤ ℂ ∘ ![0, -1, 0]⟧ :
        WeierstrassCurve.Projective.PointClass BaseField) = ⟦![0, 1, 0]⟧
      apply Quotient.sound
      refine ⟨-1, ?_⟩
      funext i; fin_cases i <;> simp [Units.smul_def]
    · funext i; fin_cases i <;> apply TrivSqZeroExt.ext <;> simp [projLift, red2Fun, dualProj]
  · by_cases hx : (0 : WithTop ℤ) ≤ x.orderTop
    · obtain ⟨hy, h0, htan⟩ := finite_point_data h hx
      have heq := shortCurve_equation_iff.mp h.1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [WeierstrassCurve.Projective.equation_iff]
        simp only [projLift, if_pos hx, shortCurve, vec3_val0, vec3_val1, vec3_val2,
          zero_mul, add_zero, one_pow, mul_one]
        apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
        simp only [map_sub, map_add, map_mul, map_pow, map_intCast, map_zero,
          ofPowerSeries_toPowerSeries hx, ofPowerSeries_toPowerSeries hy]
        linear_combination heq
      · right; right; simp [projLift, if_pos hx]
      · change (⟦HahnSeries.ofPowerSeries ℤ ℂ ∘ projLift a₂ a₄ (.some x y h)⟧ :
          WeierstrassCurve.Projective.PointClass BaseField) = ⟦![x, y, 1]⟧
        congr 1; funext i; fin_cases i <;>
          simp [projLift, if_pos hx, ofPowerSeries_toPowerSeries hx, ofPowerSeries_toPowerSeries hy]
      · set v := (red2Fun a₂ a₄ (.some x y h)).2
        have hred : red2Fun a₂ a₄ (.some x y h) = (.some (x.coeff 0) (y.coeff 0) h0, v) := by
          simp only [v, red2Fun, if_pos hx, dif_pos h0]
        rw [hred]
        funext i
        fin_cases i
        · change modU2 (projLift a₂ a₄ (.some x y h) 0) = dualProj a₂ a₄ (.some (x.coeff 0) (y.coeff 0) h0, v) 0
          simp only [projLift, if_pos hx, vec3_val0, dualProj]
          apply TrivSqZeroExt.ext
          · rw [modU2_fst]; simp [toPowerSeries]
          · rw [modU2_snd]; simpa [toPowerSeries] using htan.1
        · change modU2 (projLift a₂ a₄ (.some x y h) 1) = dualProj a₂ a₄ (.some (x.coeff 0) (y.coeff 0) h0, v) 1
          simp only [projLift, if_pos hx, vec3_val1, dualProj]
          apply TrivSqZeroExt.ext
          · rw [modU2_fst]; simp [toPowerSeries]
          · rw [modU2_snd]; simpa [toPowerSeries] using htan.2
        · change modU2 (projLift a₂ a₄ (.some x y h) 2) = dualProj a₂ a₄ (.some (x.coeff 0) (y.coeff 0) h0, v) 2
          simp [projLift, if_pos hx, dualProj]
    · obtain ⟨_, hyne, _, hz_ge1, hw_ge3, hz0, hw0, hw1⟩ := infinite_point_data h hx
      have hz_ge0 : (0 : WithTop ℤ) ≤ (-x / y).orderTop := le_trans (WithTop.coe_le_coe.mpr (by omega)) hz_ge1
      have hw_ge0 : (0 : WithTop ℤ) ≤ (-1 / y).orderTop := by
        have hw3' : ((3 : ℤ) : WithTop ℤ) ≤ (-1 / y).orderTop := by exact_mod_cast hw_ge3
        exact le_trans (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 3)) hw3'
      have heq := shortCurve_equation_iff.mp h.1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [WeierstrassCurve.Projective.equation_iff]
        simp only [projLift, if_neg hx, shortCurve, vec3_val0, vec3_val1, vec3_val2,
          zero_mul, add_zero, neg_sq]
        apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
        simp only [map_sub, map_add, map_mul, map_pow, map_intCast, map_zero, map_one,
          ofPowerSeries_toPowerSeries hz_ge0, ofPowerSeries_toPowerSeries hw_ge0]
        field_simp [hyne]; linear_combination -heq
      · right; left; simp [projLift, if_neg hx]
      · change (⟦HahnSeries.ofPowerSeries ℤ ℂ ∘ projLift a₂ a₄ (.some x y h)⟧ :
          WeierstrassCurve.Projective.PointClass BaseField) = ⟦![x, y, 1]⟧
        apply Quotient.sound
        refine ⟨Units.mk0 (-1 / y) (div_ne_zero (by norm_num) hyne), ?_⟩
        funext i; fin_cases i
        · simp [projLift, if_neg hx, ofPowerSeries_toPowerSeries hz_ge0]; ring
        · simp [projLift, if_neg hx, div_mul_cancel₀ _ hyne]
        · simp [projLift, if_neg hx, ofPowerSeries_toPowerSeries hw_ge0]
      · funext i; fin_cases i
        · change modU2 (projLift a₂ a₄ (.some x y h) 0) = dualProj a₂ a₄ (red2Fun a₂ a₄ (.some x y h)) 0
          simp only [projLift, if_neg hx, vec3_val0, red2Fun, dualProj]
          apply TrivSqZeroExt.ext
          · rw [modU2_fst]; simp [toPowerSeries, hz0]
          · rw [modU2_snd]; simp [toPowerSeries]
        · change modU2 (projLift a₂ a₄ (.some x y h) 1) = dualProj a₂ a₄ (red2Fun a₂ a₄ (.some x y h)) 1
          simp [projLift, if_neg hx, red2Fun, dualProj]
        · change modU2 (projLift a₂ a₄ (.some x y h) 2) = dualProj a₂ a₄ (red2Fun a₂ a₄ (.some x y h)) 2
          simp only [projLift, if_neg hx, vec3_val2, red2Fun, dualProj]
          apply TrivSqZeroExt.ext
          · rw [modU2_fst]; simp [toPowerSeries, hw0]
          · rw [modU2_snd]; simp [toPowerSeries, hw1]

private lemma dualNumber_isUnit_of_fst_ne_zero {z : DualNumber ℂ} (hz : z.fst ≠ 0) : IsUnit z := by
  refine isUnit_iff_exists_inv.mpr ⟨TrivSqZeroExt.inl z.fst⁻¹ + TrivSqZeroExt.inr (-z.snd / z.fst ^ 2), ?_⟩
  ext
  · simp [mul_inv_cancel₀ hz]
  · simp; field_simp [hz]; ring

private lemma dualProj_eq_and_prim (a₂ a₄ : ℤ) (x : (shortCurve a₂ a₄ ℂ).toAffine.Point × ℂ) :
    (shortCurve a₂ a₄ (DualNumber ℂ)).toProjective.Equation (dualProj a₂ a₄ x) ∧
    IsPrimitiveTriple (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom (dualProj a₂ a₄ x) := by
  rcases x with ⟨_ | ⟨x₀, y₀, h₀⟩, v⟩
  · constructor
    · rw [WeierstrassCurve.Projective.equation_iff]
      simp only [dualProj, shortCurve, vec3_val0, vec3_val1, vec3_val2, zero_mul, add_zero]
      ext <;> simp [pow_succ]
    · right; left; simp [dualProj]
  · have heq := shortCurve_equation_iff.mp h₀.1
    constructor
    · rw [WeierstrassCurve.Projective.equation_iff]
      simp only [dualProj, shortCurve, vec3_val0, vec3_val1, vec3_val2,
        zero_mul, add_zero, one_pow, mul_one]
      ext
      · simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
          TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_intCast, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_zero]
        linear_combination heq
      · simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add, dual_snd_sq, dual_snd_cube,
          dual_snd_intCast_mul, TrivSqZeroExt.fst_add,
          TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero]
        ring
    · right; right; simp [dualProj]

private lemma dualProj_bijection (a₂ a₄ : ℤ) [(shortCurve a₂ a₄ ℂ).IsElliptic]
    (P : Fin 3 → DualNumber ℂ)
    (hEq : (shortCurve a₂ a₄ (DualNumber ℂ)).toProjective.Equation P)
    (hPrim : IsPrimitiveTriple (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom P) :
    ∃! x : (shortCurve a₂ a₄ ℂ).toAffine.Point × ℂ,
      (⟦P⟧ : WeierstrassCurve.Projective.PointClass (DualNumber ℂ)) = ⟦dualProj a₂ a₄ x⟧ := by
  have huniq : ∀ x y : (shortCurve a₂ a₄ ℂ).toAffine.Point × ℂ,
      (⟦dualProj a₂ a₄ x⟧ : WeierstrassCurve.Projective.PointClass (DualNumber ℂ)) =
        ⟦dualProj a₂ a₄ y⟧ → x = y := by
    rintro ⟨p₁, v₁⟩ ⟨p₂, v₂⟩ heqv
    obtain ⟨u, hu⟩ := Quotient.exact heqv
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    have h2 := congrFun hu 2
    rcases p₁ with _ | ⟨x₁, y₁, hp₁⟩ <;> rcases p₂ with _ | ⟨x₂, y₂, hp₂⟩
    · simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, dualProj,
        vec3_val0, vec3_val1, mul_neg, mul_one] at h0 h1
      have hu1 : (u : DualNumber ℂ) = 1 := by linear_combination -h1
      rw [hu1, one_mul] at h0
      have hv : v₂ = v₁ := by simpa using congrArg TrivSqZeroExt.snd h0
      rw [hv]
    · simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, dualProj,
        vec3_val2, mul_one] at h2
      have hinv : (u : DualNumber ℂ) * ((u⁻¹ : (DualNumber ℂ)ˣ) : DualNumber ℂ) = 1 := u.mul_inv
      rw [h2, zero_mul] at hinv
      exact absurd hinv zero_ne_one
    · simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, dualProj,
        vec3_val2, mul_zero] at h2
      exact absurd (congrArg TrivSqZeroExt.fst h2) (by simp)
    · simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, dualProj,
        vec3_val0, vec3_val1, vec3_val2, mul_one] at h0 h1 h2
      rw [h2, one_mul] at h0 h1
      have hx : x₂ = x₁ := by simpa using congrArg TrivSqZeroExt.fst h0
      have hy : y₂ = y₁ := by simpa using congrArg TrivSqZeroExt.fst h1
      subst hx; subst hy
      have h0s : 2 * y₂ * v₂ = 2 * y₂ * v₁ := by simpa using congrArg TrivSqZeroExt.snd h0
      have h1s : (3 * x₂ ^ 2 + 2 * (a₂ : ℂ) * x₂ + (a₄ : ℂ)) * v₂ =
          (3 * x₂ ^ 2 + 2 * (a₂ : ℂ) * x₂ + (a₄ : ℂ)) * v₁ := by
        simpa using congrArg TrivSqZeroExt.snd h1
      have hv : v₂ = v₁ := by
        by_cases hy0 : y₂ = 0
        · have hf'_ne : 3 * x₂ ^ 2 + 2 * (a₂ : ℂ) * x₂ + (a₄ : ℂ) ≠ 0 :=
            shortCurve_f'_ne_of_y_zero (hy0 ▸ hp₂)
          exact mul_left_cancel₀ hf'_ne h1s
        · exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hy0) h0s
      simp [hv]
  -- Existence
  have hex : ∃ x : (shortCurve a₂ a₄ ℂ).toAffine.Point × ℂ,
      (⟦P⟧ : WeierstrassCurve.Projective.PointClass (DualNumber ℂ)) = ⟦dualProj a₂ a₄ x⟧ := by
    by_cases hp2 : (P 2).fst ≠ 0
    · obtain ⟨u, hu⟩ := dualNumber_isUnit_of_fst_ne_zero hp2
      let Q : Fin 3 → DualNumber ℂ := (u⁻¹ : (DualNumber ℂ)ˣ) • P
      have hPQ : (⟦P⟧ : WeierstrassCurve.Projective.PointClass (DualNumber ℂ)) = ⟦Q⟧ := by
        symm; exact Quotient.sound ⟨u⁻¹, rfl⟩
      have hQ2 : Q 2 = 1 := by
        simp only [Q, Pi.smul_apply, Units.smul_def, smul_eq_mul, ← hu]; exact u.inv_mul
      have hQeq : (shortCurve a₂ a₄ (DualNumber ℂ)).toProjective.Equation Q :=
        (WeierstrassCurve.Projective.equation_smul P u⁻¹.isUnit).mpr hEq
      rw [WeierstrassCurve.Projective.equation_iff] at hQeq
      simp only [shortCurve, hQ2, zero_mul, add_zero, one_pow, mul_one] at hQeq
      have hfst := congrArg TrivSqZeroExt.fst hQeq
      have hsnd := congrArg TrivSqZeroExt.snd hQeq
      simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
        TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_intCast, TrivSqZeroExt.fst_zero] at hfst
      have h0 : (shortCurve a₂ a₄ ℂ).toAffine.Nonsingular (Q 0).fst (Q 1).fst :=
        (WeierstrassCurve.Affine.equation_iff_nonsingular).mp
          (shortCurve_equation_iff.mpr (sub_eq_zero.mp hfst))
      simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add, dual_snd_sq, dual_snd_cube,
        dual_snd_intCast_mul, TrivSqZeroExt.snd_zero] at hsnd
      have htan : 2 * (Q 1).fst * (Q 1).snd =
          (3 * (Q 0).fst ^ 2 + 2 * (a₂ : ℂ) * (Q 0).fst + (a₄ : ℂ)) * (Q 0).snd := by
        linear_combination hsnd
      by_cases hy0 : (Q 1).fst = 0
      · have hf'_ne : 3 * (Q 0).fst ^ 2 + 2 * (a₂ : ℂ) * (Q 0).fst + (a₄ : ℂ) ≠ 0 :=
          shortCurve_f'_ne_of_y_zero (hy0 ▸ h0)
        have hq0s : (Q 0).snd = 0 := by
          rw [hy0, mul_zero, zero_mul] at htan
          exact (mul_eq_zero.mp htan.symm).resolve_left hf'_ne
        let v := (Q 1).snd / (3 * (Q 0).fst ^ 2 + 2 * (a₂ : ℂ) * (Q 0).fst + (a₄ : ℂ))
        refine ⟨(.some (Q 0).fst (Q 1).fst h0, v), ?_⟩
        rw [hPQ]; congr 1; funext i; fin_cases i
        · apply TrivSqZeroExt.ext <;> simp [dualProj, hy0, hq0s]
        · apply TrivSqZeroExt.ext
          · simp [dualProj]
          · simp [dualProj, v, mul_div_cancel₀ _ hf'_ne]
        · exact hQ2
      · let v := (Q 0).snd / (2 * (Q 1).fst)
        have h2y : 2 * (Q 1).fst ≠ 0 := mul_ne_zero two_ne_zero hy0
        refine ⟨(.some (Q 0).fst (Q 1).fst h0, v), ?_⟩
        rw [hPQ]; congr 1; funext i; fin_cases i
        · apply TrivSqZeroExt.ext
          · simp [dualProj]
          · simp [dualProj, v, mul_div_cancel₀ _ h2y]
        · apply TrivSqZeroExt.ext
          · simp [dualProj]
          · change (Q 1).snd = (dualProj a₂ a₄ (.some (Q 0).fst (Q 1).fst h0, v) 1).snd
            simp only [dualProj, vec3_val1, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
              TrivSqZeroExt.snd_inr, zero_add, v]
            field_simp [hy0]; linear_combination htan
        · exact hQ2
    · push Not at hp2
      have hEq' := (WeierstrassCurve.Projective.equation_iff P).mp hEq
      have hfst := congrArg TrivSqZeroExt.fst hEq'
      simp only [shortCurve, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
        TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_intCast, TrivSqZeroExt.fst_zero, hp2,
        mul_zero, zero_mul, zero_pow two_ne_zero, add_zero, zero_sub, neg_eq_zero] at hfst
      have hp0 : (P 0).fst = 0 := eq_zero_of_pow_eq_zero hfst
      have hp1 : (P 1).fst ≠ 0 := by
        rcases hPrim with h | h | h
        · exact absurd hp0 h
        · exact h
        · exact absurd hp2 h
      obtain ⟨u, hu⟩ := dualNumber_isUnit_of_fst_ne_zero hp1
      let Q : Fin 3 → DualNumber ℂ := (-(u⁻¹) : (DualNumber ℂ)ˣ) • P
      have hPQ : (⟦P⟧ : WeierstrassCurve.Projective.PointClass (DualNumber ℂ)) = ⟦Q⟧ := by
        symm; exact Quotient.sound ⟨-(u⁻¹), rfl⟩
      have hQ1 : Q 1 = -1 := by
        simp only [Q, Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.val_neg, neg_mul, ← hu, u.inv_mul]
      have hQ0f : (Q 0).fst = 0 := by
        simp [Q, Units.smul_def, hp0]
      have hQ2f : (Q 2).fst = 0 := by
        simp [Q, Units.smul_def, hp2]
      have hQeq : (shortCurve a₂ a₄ (DualNumber ℂ)).toProjective.Equation Q :=
        (WeierstrassCurve.Projective.equation_smul P (-(u⁻¹)).isUnit).mpr hEq
      rw [WeierstrassCurve.Projective.equation_iff] at hQeq
      simp only [shortCurve, hQ1, zero_mul, add_zero, neg_sq] at hQeq
      have hQ2s : (Q 2).snd = 0 := by
        have hsnd := congrArg TrivSqZeroExt.snd hQeq
        simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add, dual_snd_mul, dual_snd_sq,
          dual_snd_cube, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow,
          TrivSqZeroExt.fst_intCast, hQ0f, hQ2f, mul_zero, zero_mul, zero_pow two_ne_zero,
          one_pow, one_mul, add_zero, sub_zero, TrivSqZeroExt.snd_zero] at hsnd
        exact hsnd
      refine ⟨(0, (Q 0).snd), ?_⟩
      rw [hPQ]; congr 1; funext i; fin_cases i
      · apply TrivSqZeroExt.ext <;> simp [dualProj, hQ0f]
      · exact hQ1
      · apply TrivSqZeroExt.ext <;> simp [dualProj, hQ2f, hQ2s]
  obtain ⟨x, hx⟩ := hex
  exact ⟨x, hx, fun y hy => huniq y x (hy.symm.trans hx)⟩

-- Now prove red2Fun is a group homomorphism on shortCurve a₂ a₄!
open scoped Classical in
private lemma red2Fun_neg (a₂ a₄ : ℤ) [(shortCurve a₂ a₄ ℂ).IsElliptic]
    (P : (shortCurve a₂ a₄ BaseField).toAffine.Point) :
    red2Fun a₂ a₄ (-P) = -(red2Fun a₂ a₄ P) := by
  rcases P with _ | ⟨x, y, h⟩
  · change red2Fun a₂ a₄ (-0) = -(red2Fun a₂ a₄ 0); simp [red2Fun]
  · rw [shortCurve_neg_some]
    by_cases hx : (0 : WithTop ℤ) ≤ x.orderTop
    · obtain ⟨_, h0, _⟩ := finite_point_data h hx
      have h0neg : (shortCurve a₂ a₄ ℂ).toAffine.Nonsingular (x.coeff 0) (-y.coeff 0) := by
        rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, shortCurve_equation_iff, neg_sq]
        exact shortCurve_equation_iff.mp h0.1
      have h0neg' : (shortCurve a₂ a₄ ℂ).toAffine.Nonsingular (x.coeff 0) ((-y).coeff 0) := by
        rw [HahnSeries.coeff_neg]; exact h0neg
      simp only [red2Fun, if_pos hx]
      rw [dif_pos h0neg', dif_pos h0]
      simp only [HahnSeries.coeff_neg, Prod.neg_mk, shortCurve_neg_some]
      ext
      · rfl
      · by_cases hy0 : y.coeff 0 = 0
        · simp [hy0, neg_div]
        · simp [hy0, mul_neg, div_neg]
    · simp only [red2Fun, if_neg hx, Prod.neg_mk, neg_zero]
      ext
      · rfl
      · change (-x / -y).coeff 1 = -(-x / y).coeff 1
        rw [show -x / -y = -(-x / y) by ring, HahnSeries.coeff_neg]

open scoped Classical in
private lemma red2Fun_add_finite_A1 {a₂ a₄ : ℤ} [(shortCurve a₂ a₄ ℂ).IsElliptic]
    {x₁ y₁ x₂ y₂ : BaseField}
    {h₁ : (shortCurve a₂ a₄ BaseField).toAffine.Nonsingular x₁ y₁}
    {h₂ : (shortCurve a₂ a₄ BaseField).toAffine.Nonsingular x₂ y₂}
    (hx₁ : (0 : WithTop ℤ) ≤ x₁.orderTop) (hx₂ : (0 : WithTop ℤ) ≤ x₂.orderTop)
    (hne0 : x₁.coeff 0 ≠ x₂.coeff 0) :
    red2Fun a₂ a₄ (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
      red2Fun a₂ a₄ (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) +
        red2Fun a₂ a₄ (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
  obtain ⟨hy₁, h0₁, htan₁⟩ := finite_point_data h₁ hx₁
  obtain ⟨hy₂, h0₂, htan₂⟩ := finite_point_data h₂ hx₂
  set v := (red2Fun a₂ a₄ (.some x₁ y₁ h₁)).2
  set w := (red2Fun a₂ a₄ (.some x₂ y₂ h₂)).2
  have hxne : x₁ ≠ x₂ := fun h => hne0 (by rw [h])
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxne]
  set l := (y₁ - y₂) / (x₁ - x₂)
  have hsl : (shortCurve a₂ a₄ BaseField).toAffine.slope x₁ x₂ y₁ y₂ = l := shortCurve_slope_ne hxne
  have h12_ge : (0 : WithTop ℤ) ≤ (x₁ - x₂).orderTop := orderTop_sub_ge_zero hx₁ hx₂
  have h12_c0 : (x₁ - x₂).coeff 0 ≠ 0 := by
    rw [HahnSeries.coeff_sub]; exact sub_ne_zero.mpr hne0
  have hl_ge : (0 : WithTop ℤ) ≤ l.orderTop :=
    orderTop_div_ge_zero (orderTop_sub_ge_zero hy₁ hy₂) h12_ge h12_c0
  set x₃ := (shortCurve a₂ a₄ BaseField).toAffine.addX x₁ x₂ ((shortCurve a₂ a₄ BaseField).toAffine.slope x₁ x₂ y₁ y₂)
  set y₃ := (shortCurve a₂ a₄ BaseField).toAffine.addY x₁ x₂ y₁ ((shortCurve a₂ a₄ BaseField).toAffine.slope x₁ x₂ y₁ y₂)
  have hx3_eq : x₃ = l ^ 2 - (a₂ : BaseField) - x₁ - x₂ := by rw [← hsl]; exact shortCurve_addX _ _ _
  have hy3_eq : y₃ = -(l * (x₃ - x₁) + y₁) := by
    simp only [y₃, x₃, hsl, shortCurve_addY, shortCurve_addX]
  have hx₃_ge : (0 : WithTop ℤ) ≤ x₃.orderTop := by
    rw [hx3_eq]
    exact orderTop_sub_ge_zero (orderTop_sub_ge_zero
      (orderTop_sub_ge_zero (orderTop_pow_ge_zero hl_ge 2) (orderTop_intCast_ge_zero a₂)) hx₁) hx₂
  obtain ⟨hy₃_ge, h0₃, htan₃⟩ := finite_point_data (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun hxy => hxne hxy.1)) hx₃_ge
  have hl0 : l.coeff 0 = (y₁.coeff 0 - y₂.coeff 0) / (x₁.coeff 0 - x₂.coeff 0) := by
    rw [coeff_zero_div_nonneg (orderTop_sub_ge_zero hy₁ hy₂) h12_ge h12_c0]
    simp [HahnSeries.coeff_sub]
  have hl1 : l.coeff 1 = ((y₁.coeff 1 - y₂.coeff 1) * (x₁.coeff 0 - x₂.coeff 0) -
      (y₁.coeff 0 - y₂.coeff 0) * (x₁.coeff 1 - x₂.coeff 1)) / (x₁.coeff 0 - x₂.coeff 0) ^ 2 := by
    rw [coeff_one_div_nonneg (orderTop_sub_ge_zero hy₁ hy₂) h12_ge h12_c0]
    simp [HahnSeries.coeff_sub]
  have hx30 : x₃.coeff 0 = l.coeff 0 ^ 2 - (a₂ : ℂ) - x₁.coeff 0 - x₂.coeff 0 := by
    rw [hx3_eq]; simp only [HahnSeries.coeff_sub, sq, coeff_zero_mul_nonneg hl_ge hl_ge]
    have ha : ((a₂ : BaseField).coeff 0) = (a₂ : ℂ) := by
      have : (a₂ : BaseField) = HahnSeries.ofPowerSeries ℤ ℂ (a₂ : BaseDVR) := by simp
      rw [this, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, LaurentSeries.coeff_coe_powerSeries]; simp
    rw [ha]
  have hy30 : y₃.coeff 0 = -(l.coeff 0 * (x₃.coeff 0 - x₁.coeff 0) + y₁.coeff 0) := by
    rw [hy3_eq]
    simp only [HahnSeries.coeff_neg, HahnSeries.coeff_add,
      coeff_zero_mul_nonneg hl_ge (orderTop_sub_ge_zero hx₃_ge hx₁), HahnSeries.coeff_sub]
  have hx31 : x₃.coeff 1 = 2 * l.coeff 0 * l.coeff 1 - x₁.coeff 1 - x₂.coeff 1 := by
    rw [hx3_eq]; simp only [HahnSeries.coeff_sub, sq, coeff_one_mul_nonneg hl_ge hl_ge]
    have ha : ((a₂ : BaseField).coeff 1) = 0 := by
      have : (a₂ : BaseField) = HahnSeries.ofPowerSeries ℤ ℂ (a₂ : BaseDVR) := by simp
      rw [this, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, LaurentSeries.coeff_coe_powerSeries]
      rw [show (a₂ : BaseDVR) = PowerSeries.C (a₂ : ℂ) by simp, PowerSeries.coeff_C]; simp
    rw [ha]; ring
  have hy31 : y₃.coeff 1 = -(l.coeff 0 * (x₃.coeff 1 - x₁.coeff 1) + l.coeff 1 * (x₃.coeff 0 - x₁.coeff 0) + y₁.coeff 1) := by
    rw [hy3_eq]
    simp only [HahnSeries.coeff_neg, HahnSeries.coeff_add,
      coeff_one_mul_nonneg hl_ge (orderTop_sub_ge_zero hx₃_ge hx₁), HahnSeries.coeff_sub]
  have heq1 := shortCurve_equation_iff.mp h0₁.1
  have heq2 := shortCurve_equation_iff.mp h0₂.1
  have h12 : x₁.coeff 0 - x₂.coeff 0 ≠ 0 := sub_ne_zero.mpr hne0
  have hl0sq : l.coeff 0 ^ 2 = x₁.coeff 0 + x₂.coeff 0 + x₃.coeff 0 + (a₂ : ℂ) := by
    linear_combination -hx30
  have h2ly1 : 2 * l.coeff 0 * y₁.coeff 0 =
      (x₁.coeff 0 ^ 2 + x₁.coeff 0 * x₂.coeff 0 + x₂.coeff 0 ^ 2 +
        (a₂ : ℂ) * (x₁.coeff 0 + x₂.coeff 0) + (a₄ : ℂ)) +
      l.coeff 0 ^ 2 * (x₁.coeff 0 - x₂.coeff 0) := by
    rw [hl0]; field_simp [h12]; linear_combination heq1 - heq2
  have hdl : l.coeff 1 = (x₁.coeff 0 - x₃.coeff 0) * v + (x₂.coeff 0 - x₃.coeff 0) * w := by
    rw [hl1, hx30, hl0, htan₁.1, htan₁.2, htan₂.1, htan₂.2]
    field_simp [h12]
    linear_combination (w - v) * (heq1 - heq2)
  have hdx_alg : x₃.coeff 1 = 2 * y₃.coeff 0 * (v + w) := by
    have hly : y₂.coeff 0 = y₁.coeff 0 - l.coeff 0 * (x₁.coeff 0 - x₂.coeff 0) := by
      rw [hl0]; field_simp [h12]; ring
    rw [hx31, hy30, hdl, htan₁.1, htan₂.1, hly]; ring
  have hdy_alg : y₃.coeff 1 = (3 * x₃.coeff 0 ^ 2 + 2 * (a₂ : ℂ) * x₃.coeff 0 + (a₄ : ℂ)) * (v + w) := by
    rw [hy31, hdx_alg, hdl, htan₁.1, htan₁.2, hy30]
    linear_combination (2 * v + w) * h2ly1 +
      (2 * v * (x₃.coeff 0 - x₂.coeff 0) + w * (2 * x₃.coeff 0 - x₁.coeff 0 - x₂.coeff 0)) * hl0sq
  ext
  · change (red2Fun a₂ a₄ (.some x₃ y₃ _)).1 = _
    have h0₃' : (shortCurve a₂ a₄ ℂ).toAffine.Nonsingular (x₃.coeff 0) (y₃.coeff 0) := h0₃
    simp only [red2Fun, if_pos hx₃_ge, dif_pos h0₃', if_pos hx₁, dif_pos h0₁, if_pos hx₂, dif_pos h0₂,
      Prod.fst_add, WeierstrassCurve.Affine.Point.add_of_X_ne hne0, WeierstrassCurve.Affine.Point.some.injEq]
    rw [shortCurve_addX, shortCurve_addY, shortCurve_slope_ne hne0]
    exact ⟨by rw [hx30, hl0], by rw [hy30, hx30, hl0]⟩
  · change (red2Fun a₂ a₄ (.some x₃ y₃ _)).2 = v + w
    by_cases hy30_eq : y₃.coeff 0 = 0
    · have hf'_ne : 3 * x₃.coeff 0 ^ 2 + 2 * (a₂ : ℂ) * x₃.coeff 0 + (a₄ : ℂ) ≠ 0 :=
        shortCurve_f'_ne_of_y_zero (hy30_eq ▸ h0₃)
      exact mul_left_cancel₀ hf'_ne (htan₃.2.symm.trans hdy_alg)
    · exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hy30_eq) (htan₃.1.symm.trans hdx_alg)

open scoped Classical in
private lemma red2Fun_add_finite_A2 {a₂ a₄ : ℤ} [(shortCurve a₂ a₄ ℂ).IsElliptic]
    {x₁ y₁ x₂ y₂ : BaseField}
    {h₁ : (shortCurve a₂ a₄ BaseField).toAffine.Nonsingular x₁ y₁}
    {h₂ : (shortCurve a₂ a₄ BaseField).toAffine.Nonsingular x₂ y₂}
    (hx₁ : (0 : WithTop ℤ) ≤ x₁.orderTop) (hx₂ : (0 : WithTop ℤ) ≤ x₂.orderTop)
    (hx0eq : x₁.coeff 0 = x₂.coeff 0) (hy0eq : y₁.coeff 0 = y₂.coeff 0) (hy0ne : y₁.coeff 0 ≠ 0) :
    red2Fun a₂ a₄ (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
      red2Fun a₂ a₄ (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) +
        red2Fun a₂ a₄ (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
  obtain ⟨hy₁, h0₁, htan₁⟩ := finite_point_data h₁ hx₁
  obtain ⟨hy₂, h0₂, htan₂⟩ := finite_point_data h₂ hx₂
  set v := (red2Fun a₂ a₄ (.some x₁ y₁ h₁)).2
  set w := (red2Fun a₂ a₄ (.some x₂ y₂ h₂)).2
  have hy_sum_c0 : (y₁ + y₂).coeff 0 ≠ 0 := by
    rw [HahnSeries.coeff_add, ← hy0eq]
    have h2y : 2 * y₁.coeff 0 ≠ 0 := mul_ne_zero two_ne_zero hy0ne
    simpa [two_mul] using h2y
  have hy_sum_ne : y₁ + y₂ ≠ 0 := fun h0 => hy_sum_c0 (by simp [h0])
  have hxy_ne : ¬(x₁ = x₂ ∧ y₁ = (shortCurve a₂ a₄ BaseField).toAffine.negY x₂ y₂) := by
    rintro ⟨_, hy⟩
    rw [shortCurve_negY] at hy
    exact hy_sum_ne (by linear_combination hy)
  rw [WeierstrassCurve.Affine.Point.add_some hxy_ne]
  set l := (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (a₂ : BaseField) * (x₁ + x₂) + (a₄ : BaseField)) / (y₁ + y₂)
  have hsl : (shortCurve a₂ a₄ BaseField).toAffine.slope x₁ x₂ y₁ y₂ = l := by
    have heq1 := shortCurve_equation_iff.mp h₁.1
    have heq2 := shortCurve_equation_iff.mp h₂.1
    by_cases hx : x₁ = x₂
    · subst hx
      have hy12 : y₁ = y₂ := by
        have hsq : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination heq1 - heq2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hy_sum_ne)
      subst hy12
      have hyne : y₁ ≠ -y₁ := fun h => hy_sum_ne (by linear_combination h)
      rw [shortCurve_slope_eq hyne]
      simp only [l]; field_simp [hy_sum_ne, (by intro h; exact hy_sum_ne (by simp [h]) : y₁ ≠ 0)]; ring
    · rw [shortCurve_slope_ne hx]
      simp only [l]
      field_simp [sub_ne_zero.mpr hx, hy_sum_ne]
      linear_combination heq1 - heq2
  have hnum_ge : (0 : WithTop ℤ) ≤
      (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (a₂ : BaseField) * (x₁ + x₂) + (a₄ : BaseField)).orderTop :=
    orderTop_add_ge_zero (orderTop_add_ge_zero (orderTop_add_ge_zero (orderTop_add_ge_zero
      (orderTop_pow_ge_zero hx₁ 2) (orderTop_mul_ge_zero hx₁ hx₂))
      (orderTop_pow_ge_zero hx₂ 2))
      (orderTop_mul_ge_zero (orderTop_intCast_ge_zero a₂) (orderTop_add_ge_zero hx₁ hx₂)))
      (orderTop_intCast_ge_zero a₄)
  have hl_ge : (0 : WithTop ℤ) ≤ l.orderTop :=
    orderTop_div_ge_zero hnum_ge (orderTop_add_ge_zero hy₁ hy₂) hy_sum_c0
  set x₃ := (shortCurve a₂ a₄ BaseField).toAffine.addX x₁ x₂ ((shortCurve a₂ a₄ BaseField).toAffine.slope x₁ x₂ y₁ y₂)
  set y₃ := (shortCurve a₂ a₄ BaseField).toAffine.addY x₁ x₂ y₁ ((shortCurve a₂ a₄ BaseField).toAffine.slope x₁ x₂ y₁ y₂)
  have hx3_eq : x₃ = l ^ 2 - (a₂ : BaseField) - x₁ - x₂ := by rw [← hsl]; exact shortCurve_addX _ _ _
  have hy3_eq : y₃ = -(l * (x₃ - x₁) + y₁) := by
    simp only [y₃, x₃, hsl, shortCurve_addY, shortCurve_addX]
  have hx₃_ge : (0 : WithTop ℤ) ≤ x₃.orderTop := by
    rw [hx3_eq]
    exact orderTop_sub_ge_zero (orderTop_sub_ge_zero
      (orderTop_sub_ge_zero (orderTop_pow_ge_zero hl_ge 2) (orderTop_intCast_ge_zero a₂)) hx₁) hx₂
  obtain ⟨hy₃_ge, h0₃, htan₃⟩ := finite_point_data (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy_ne) hx₃_ge
  have ha0 : ∀ a : ℤ, ((a : BaseField).coeff 0) = (a : ℂ) := fun a => by
    have : (a : BaseField) = HahnSeries.ofPowerSeries ℤ ℂ (a : BaseDVR) := by simp
    rw [this, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, LaurentSeries.coeff_coe_powerSeries]; simp
  have ha1 : ∀ a : ℤ, ((a : BaseField).coeff 1) = 0 := fun a => by
    have : (a : BaseField) = HahnSeries.ofPowerSeries ℤ ℂ (a : BaseDVR) := by simp
    rw [this, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, LaurentSeries.coeff_coe_powerSeries]
    rw [show (a : BaseDVR) = PowerSeries.C (a : ℂ) by simp, PowerSeries.coeff_C]; simp
  have hl0 : l.coeff 0 = (3 * x₁.coeff 0 ^ 2 + 2 * (a₂ : ℂ) * x₁.coeff 0 + (a₄ : ℂ)) / (2 * y₁.coeff 0) := by
    rw [coeff_zero_div_nonneg hnum_ge (orderTop_add_ge_zero hy₁ hy₂) hy_sum_c0]
    simp only [HahnSeries.coeff_add, sq, coeff_zero_mul_nonneg hx₁ hx₁, coeff_zero_mul_nonneg hx₁ hx₂,
      coeff_zero_mul_nonneg hx₂ hx₂,
      coeff_zero_mul_nonneg (orderTop_intCast_ge_zero a₂) (orderTop_add_ge_zero hx₁ hx₂),
      ha0, ← hx0eq, ← hy0eq]
    ring
  have hl1 : l.coeff 1 =
      (((3 * x₁.coeff 0 + (a₂ : ℂ)) * (x₁.coeff 1 + x₂.coeff 1)) * (2 * y₁.coeff 0) -
        (3 * x₁.coeff 0 ^ 2 + 2 * (a₂ : ℂ) * x₁.coeff 0 + (a₄ : ℂ)) * (y₁.coeff 1 + y₂.coeff 1)) /
      (2 * y₁.coeff 0) ^ 2 := by
    rw [coeff_one_div_nonneg hnum_ge (orderTop_add_ge_zero hy₁ hy₂) hy_sum_c0]
    simp only [HahnSeries.coeff_add, sq, coeff_zero_mul_nonneg hx₁ hx₁, coeff_zero_mul_nonneg hx₁ hx₂,
      coeff_zero_mul_nonneg hx₂ hx₂, coeff_one_mul_nonneg hx₁ hx₁, coeff_one_mul_nonneg hx₁ hx₂,
      coeff_one_mul_nonneg hx₂ hx₂,
      coeff_zero_mul_nonneg (orderTop_intCast_ge_zero a₂) (orderTop_add_ge_zero hx₁ hx₂),
      coeff_one_mul_nonneg (orderTop_intCast_ge_zero a₂) (orderTop_add_ge_zero hx₁ hx₂),
      ha0, ha1, ← hx0eq, ← hy0eq]
    ring
  have hx30 : x₃.coeff 0 = l.coeff 0 ^ 2 - (a₂ : ℂ) - x₁.coeff 0 - x₁.coeff 0 := by
    rw [hx3_eq]; simp only [HahnSeries.coeff_sub, sq, coeff_zero_mul_nonneg hl_ge hl_ge, ha0, ← hx0eq]
  have hy30 : y₃.coeff 0 = -(l.coeff 0 * (x₃.coeff 0 - x₁.coeff 0) + y₁.coeff 0) := by
    rw [hy3_eq]
    simp only [HahnSeries.coeff_neg, HahnSeries.coeff_add,
      coeff_zero_mul_nonneg hl_ge (orderTop_sub_ge_zero hx₃_ge hx₁), HahnSeries.coeff_sub]
  have hx31 : x₃.coeff 1 = 2 * l.coeff 0 * l.coeff 1 - x₁.coeff 1 - x₂.coeff 1 := by
    rw [hx3_eq]; simp only [HahnSeries.coeff_sub, sq, coeff_one_mul_nonneg hl_ge hl_ge, ha1]; ring
  have hy31 : y₃.coeff 1 = -(l.coeff 0 * (x₃.coeff 1 - x₁.coeff 1) + l.coeff 1 * (x₃.coeff 0 - x₁.coeff 0) + y₁.coeff 1) := by
    rw [hy3_eq]
    simp only [HahnSeries.coeff_neg, HahnSeries.coeff_add,
      coeff_one_mul_nonneg hl_ge (orderTop_sub_ge_zero hx₃_ge hx₁), HahnSeries.coeff_sub]
  have hdx_alg : x₃.coeff 1 = 2 * y₃.coeff 0 * (v + w) := by
    rw [hx31, hy30, hx30, hl1, hl0, htan₁.1, htan₁.2, htan₂.1, htan₂.2, ← hx0eq, ← hy0eq]
    field_simp [hy0ne]; ring
  have hdy_alg : y₃.coeff 1 = (3 * x₃.coeff 0 ^ 2 + 2 * (a₂ : ℂ) * x₃.coeff 0 + (a₄ : ℂ)) * (v + w) := by
    rw [hy31, hx31, hx30, hl1, hl0, htan₁.1, htan₁.2, htan₂.1, htan₂.2, ← hx0eq, ← hy0eq]
    field_simp [hy0ne]; grind
  have hxy0_ne : ¬(x₁.coeff 0 = x₂.coeff 0 ∧ y₁.coeff 0 = (shortCurve a₂ a₄ ℂ).toAffine.negY (x₂.coeff 0) (y₂.coeff 0)) := by
    rintro ⟨_, h⟩; rw [shortCurve_negY, ← hy0eq] at h; exact hy0ne (by linear_combination h / 2)
  ext
  · change (red2Fun a₂ a₄ (.some x₃ y₃ _)).1 = _
    have h0₃' : (shortCurve a₂ a₄ ℂ).toAffine.Nonsingular (x₃.coeff 0) (y₃.coeff 0) := h0₃
    simp only [red2Fun, if_pos hx₃_ge, dif_pos h0₃', if_pos hx₁, dif_pos h0₁, if_pos hx₂, dif_pos h0₂,
      Prod.fst_add, WeierstrassCurve.Affine.Point.add_some hxy0_ne, WeierstrassCurve.Affine.Point.some.injEq]
    have hy0_ne' : y₁.coeff 0 ≠ -y₁.coeff 0 := fun h => hy0ne (by linear_combination h / 2)
    have hsl0 : (shortCurve a₂ a₄ ℂ).toAffine.slope (x₁.coeff 0) (x₂.coeff 0) (y₁.coeff 0) (y₂.coeff 0) = l.coeff 0 := by
      rw [← hx0eq, ← hy0eq, shortCurve_slope_eq hy0_ne', hl0]
    rw [shortCurve_addX, shortCurve_addY, hsl0, ← hx0eq]
    exact ⟨hx30, by rw [← hx30]; exact hy30⟩
  · change (red2Fun a₂ a₄ (.some x₃ y₃ _)).2 = v + w
    by_cases hy30_eq : y₃.coeff 0 = 0
    · have hf'_ne : 3 * x₃.coeff 0 ^ 2 + 2 * (a₂ : ℂ) * x₃.coeff 0 + (a₄ : ℂ) ≠ 0 :=
        shortCurve_f'_ne_of_y_zero (hy30_eq ▸ h0₃)
      exact mul_left_cancel₀ hf'_ne (htan₃.2.symm.trans hdy_alg)
    · exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hy30_eq) (htan₃.1.symm.trans hdx_alg)

private lemma formal_vieta_helper {R : Type*} [CommRing R]
    {a₂ a₄ α β z₁ z₂ z₃' w₁ w₂ w₃' : R}
    (hw1l : w₁ = α * z₁ + β) (hw2l : w₂ = α * z₂ + β) (hw3l : w₃' = α * z₃' + β)
    (hw1_eq : w₁ = z₁ ^ 3 + a₂ * z₁ ^ 2 * w₁ + a₄ * z₁ * w₁ ^ 2)
    (hαden : α * (1 - a₂ * z₂ ^ 2 - a₄ * z₂ * (w₁ + w₂)) =
      z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + a₂ * (z₁ + z₂) * w₁ + a₄ * w₁ ^ 2)
    (hs1 : (1 + a₂ * α + a₄ * α ^ 2) * (z₁ + z₂ + z₃') = -(a₂ * β + 2 * a₄ * α * β)) :
    (1 + a₂ * α + a₄ * α ^ 2) * (w₁ * w₂ * w₃') = β ^ 3 ∧
    (1 + a₂ * α + a₄ * α ^ 2) * (z₁ * w₂ * w₃' + z₂ * w₁ * w₃' + z₃' * w₁ * w₂) =
      α ^ 2 * β - a₂ * β ^ 3 := by
  set c3 := 1 + a₂ * α + a₄ * α ^ 2
  set c2 := a₂ * β + 2 * a₄ * α * β
  set c1 := a₄ * β ^ 2 - α
  have hP1 : c3 * z₁ ^ 3 + c2 * z₁ ^ 2 + c1 * z₁ - β = 0 := by
    simp only [c3, c2, c1]
    linear_combination -hw1_eq + (1 - a₂ * z₁ ^ 2 - a₄ * z₁ * (w₁ + α * z₁ + β)) * hw1l
  have hdiff : c3 * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2) + c2 * (z₁ + z₂) + c1 = 0 := by
    simp only [c3, c2, c1]
    linear_combination -hαden - (a₂ * (z₁ + z₂) + a₄ * (w₁ + α * z₁ + β + α * z₂)) * hw1l -
      a₄ * α * z₂ * hw2l
  have hs2 : c3 * (z₁ * z₂ + z₂ * z₃' + z₃' * z₁) = c1 := by
    linear_combination (z₁ + z₂) * hs1 - hdiff
  have hs3 : c3 * (z₁ * z₂ * z₃') = β := by
    linear_combination hP1 - z₁ ^ 2 * hs1 + z₁ * hs2
  have hc3_def : c3 = 1 + a₂ * α + a₄ * α ^ 2 := rfl
  have hc2_def : c2 = a₂ * β + 2 * a₄ * α * β := rfl
  have hc1_def : c1 = a₄ * β ^ 2 - α := rfl
  constructor
  · rw [hw1l, hw2l, hw3l]
    linear_combination α ^ 3 * hs3 + α ^ 2 * β * hs2 + α * β ^ 2 * hs1 +
      β ^ 3 * hc3_def - α * β ^ 2 * hc2_def + α ^ 2 * β * hc1_def
  · rw [hw1l, hw2l, hw3l]
    linear_combination 3 * α ^ 2 * hs3 + 2 * α * β * hs2 + β ^ 2 * hs1 -
      β ^ 2 * hc2_def + 2 * α * β * hc1_def

private lemma formal_s1_helper {F : Type*} [Field F] {c3 z1 z2 a2 a4 α β : F} (hc3 : c3 ≠ 0) :
    c3 * (z1 + z2 + -(z1 + z2 + (a2 * β + 2 * a4 * α * β) / c3)) = -(a2 * β + 2 * a4 * α * β) := by
  field_simp [hc3]; ring

private lemma formal_lin_helper {F : Type*} [Field F] {a2 α β z1 z2 z3' w1 w2 w3' c3 : F}
    (hβ : β ≠ 0) (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0)
    (hprod : c3 * (w1 * w2 * w3') = β ^ 3)
    (hsum : c3 * (z1 * w2 * w3' + z2 * w1 * w3' + z3' * w1 * w2) = α ^ 2 * β - a2 * β ^ 3) :
    (((α / β) ^ 2 - a2 - z1 / w1 - z2 / w2) * w3' - z3') * (β ^ 2 * w1 * w2 * c3) = 0 := by
  field_simp [hβ, hw1, hw2]
  linear_combination (α ^ 2 - a2 * β ^ 2) * hprod - β ^ 2 * hsum

private lemma formal_y3w_helper {F : Type*} [Field F] {α β x3 y3 z3' w3' : F}
    (hβ : β ≠ 0) (hy3 : y3 = -((α / β) * x3 - 1 / β))
    (hxw : x3 * w3' = z3') (hw3 : w3' = α * z3' + β) : y3 * w3' = 1 := by
  rw [hy3]
  have h1 : -((α / β) * x3 - 1 / β) * w3' = -((α / β) * (x3 * w3') - (1 / β) * w3') := by ring
  rw [h1, hxw, hw3]
  field_simp [hβ]; ring

open scoped Classical in
private lemma formal_B_line {a₂ a₄ : ℤ}
    {x₁ y₁ x₂ y₂ : BaseField}
    {h₁ : (shortCurve a₂ a₄ BaseField).toAffine.Nonsingular x₁ y₁}
    {h₂ : (shortCurve a₂ a₄ BaseField).toAffine.Nonsingular x₂ y₂}
    (hx₁ : ¬((0 : WithTop ℤ) ≤ x₁.orderTop)) (hx₂ : ¬((0 : WithTop ℤ) ≤ x₂.orderTop))
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (shortCurve a₂ a₄ BaseField).toAffine.negY x₂ y₂)) :
    ∃ α β : BaseField,
      ((2 : ℤ) : WithTop ℤ) ≤ α.orderTop ∧
      ((3 : ℤ) : WithTop ℤ) ≤ β.orderTop ∧
      β ≠ 0 ∧
      (-1 / y₁) = α * (-x₁ / y₁) + β ∧
      (-1 / y₂) = α * (-x₂ / y₂) + β ∧
      α * (1 - (a₂ : BaseField) * (-x₂ / y₂) ^ 2 - (a₄ : BaseField) * (-x₂ / y₂) * (-1 / y₁ + -1 / y₂)) =
        (-x₁ / y₁) ^ 2 + (-x₁ / y₁) * (-x₂ / y₂) + (-x₂ / y₂) ^ 2 +
          (a₂ : BaseField) * (-x₁ / y₁ + -x₂ / y₂) * (-1 / y₁) + (a₄ : BaseField) * (-1 / y₁) ^ 2 ∧
      (shortCurve a₂ a₄ BaseField).toAffine.slope x₁ x₂ y₁ y₂ = α / β := by
  obtain ⟨hx1ne, hy1ne, _, hz1_ge1, hw1_ge3, _, _, _⟩ := infinite_point_data h₁ hx₁
  obtain ⟨hx2ne, hy2ne, _, hz2_ge1, hw2_ge3, _, _, _⟩ := infinite_point_data h₂ hx₂
  set z₁ := -x₁ / y₁; set w₁ := -1 / y₁
  set z₂ := -x₂ / y₂; set w₂ := -1 / y₂
  have hz1_ge0 : (0 : WithTop ℤ) ≤ z₁.orderTop := le_trans (WithTop.coe_le_coe.mpr (by omega)) hz1_ge1
  have hz2_ge0 : (0 : WithTop ℤ) ≤ z₂.orderTop := le_trans (WithTop.coe_le_coe.mpr (by omega)) hz2_ge1
  have hw1_ge3' : ((3 : ℤ) : WithTop ℤ) ≤ w₁.orderTop := by exact_mod_cast hw1_ge3
  have hw2_ge3' : ((3 : ℤ) : WithTop ℤ) ≤ w₂.orderTop := by exact_mod_cast hw2_ge3
  have hw1_ge0 : (0 : WithTop ℤ) ≤ w₁.orderTop := le_trans (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 3)) hw1_ge3'
  have hw2_ge0 : (0 : WithTop ℤ) ≤ w₂.orderTop := le_trans (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 3)) hw2_ge3'
  have hw1_eq : w₁ = z₁ ^ 3 + (a₂ : BaseField) * z₁ ^ 2 * w₁ + (a₄ : BaseField) * z₁ * w₁ ^ 2 := by
    have heq1 := shortCurve_equation_iff.mp h₁.1
    simp only [z₁, w₁]; field_simp [hy1ne]; linear_combination -heq1
  have hw2_eq : w₂ = z₂ ^ 3 + (a₂ : BaseField) * z₂ ^ 2 * w₂ + (a₄ : BaseField) * z₂ * w₂ ^ 2 := by
    have heq2 := shortCurve_equation_iff.mp h₂.1
    simp only [z₂, w₂]; field_simp [hy2ne]; linear_combination -heq2
  set num := z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + (a₂ : BaseField) * (z₁ + z₂) * w₁ + (a₄ : BaseField) * w₁ ^ 2
  set den := 1 - (a₂ : BaseField) * z₂ ^ 2 - (a₄ : BaseField) * z₂ * (w₁ + w₂)
  have hden_ge : (0 : WithTop ℤ) ≤ den.orderTop := by
    refine orderTop_sub_ge_zero (orderTop_sub_ge_zero (by simp [HahnSeries.orderTop_one]) ?_) ?_
    · exact orderTop_mul_ge_zero (orderTop_intCast_ge_zero a₂) (orderTop_pow_ge_zero hz2_ge0 2)
    · exact orderTop_mul_ge_zero (orderTop_mul_ge_zero (orderTop_intCast_ge_zero a₄) hz2_ge0)
        (orderTop_add_ge_zero hw1_ge0 hw2_ge0)
  have hden_c0 : den.coeff 0 = 1 := by
    have hge1_a : ((1 : ℤ) : WithTop ℤ) ≤ ((a₂ : BaseField) * z₂ ^ 2).orderTop := by
      rw [HahnSeries.orderTop_mul, sq, HahnSeries.orderTop_mul]
      calc ((1 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) + (((1 : ℤ) : WithTop ℤ) + ((1 : ℤ) : WithTop ℤ)) := by
            simp only [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
        _ ≤ _ := add_le_add (orderTop_intCast_ge_zero a₂) (add_le_add hz2_ge1 hz2_ge1)
    have hge1_b : ((1 : ℤ) : WithTop ℤ) ≤ ((a₄ : BaseField) * z₂ * (w₁ + w₂)).orderTop := by
      rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul]
      calc ((1 : ℤ) : WithTop ℤ) ≤ (((0 : ℤ) : WithTop ℤ) + ((1 : ℤ) : WithTop ℤ)) + ((0 : ℤ) : WithTop ℤ) := by
            simp only [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
        _ ≤ _ := add_le_add (add_le_add (orderTop_intCast_ge_zero a₄) hz2_ge1)
            (orderTop_add_ge_zero hw1_ge0 hw2_ge0)
    simp only [den, HahnSeries.coeff_sub, coeff_one_zero,
      HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)) hge1_a),
      HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)) hge1_b),
      sub_zero]
  have hden_ne : den ≠ 0 := fun h0 => by rw [h0] at hden_c0; simp at hden_c0
  set α := num / den
  set β := w₁ - α * z₁
  have hnum_ge2 : ((2 : ℤ) : WithTop ℤ) ≤ num.orderTop := by
    have hz11 : ((2 : ℤ) : WithTop ℤ) ≤ (z₁ ^ 2).orderTop := by
      rw [sq, HahnSeries.orderTop_mul]
      calc ((2 : ℤ) : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) + ((1 : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add]; rfl
        _ ≤ _ := add_le_add hz1_ge1 hz1_ge1
    have hz12 : ((2 : ℤ) : WithTop ℤ) ≤ (z₁ * z₂).orderTop := by
      rw [HahnSeries.orderTop_mul]
      calc ((2 : ℤ) : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) + ((1 : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add]; rfl
        _ ≤ _ := add_le_add hz1_ge1 hz2_ge1
    have hz22 : ((2 : ℤ) : WithTop ℤ) ≤ (z₂ ^ 2).orderTop := by
      rw [sq, HahnSeries.orderTop_mul]
      calc ((2 : ℤ) : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) + ((1 : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add]; rfl
        _ ≤ _ := add_le_add hz2_ge1 hz2_ge1
    have hterm4 : ((2 : ℤ) : WithTop ℤ) ≤ ((a₂ : BaseField) * (z₁ + z₂) * w₁).orderTop := by
      rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul]
      calc ((2 : ℤ) : WithTop ℤ) ≤ (((0 : ℤ) : WithTop ℤ) + ((0 : ℤ) : WithTop ℤ)) + ((3 : ℤ) : WithTop ℤ) := by
            simp only [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
        _ ≤ _ := add_le_add (add_le_add (orderTop_intCast_ge_zero a₂) (orderTop_add_ge_zero hz1_ge0 hz2_ge0)) hw1_ge3'
    have hterm5 : ((2 : ℤ) : WithTop ℤ) ≤ ((a₄ : BaseField) * w₁ ^ 2).orderTop := by
      rw [HahnSeries.orderTop_mul, sq, HahnSeries.orderTop_mul]
      calc ((2 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) + (((3 : ℤ) : WithTop ℤ) + ((3 : ℤ) : WithTop ℤ)) := by
            simp only [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
        _ ≤ _ := add_le_add (orderTop_intCast_ge_zero a₄) (add_le_add hw1_ge3' hw1_ge3')
    exact le_trans (le_min (le_trans (le_min (le_trans (le_min (le_trans (le_min hz11 hz12)
      HahnSeries.min_orderTop_le_orderTop_add) hz22) HahnSeries.min_orderTop_le_orderTop_add) hterm4)
      HahnSeries.min_orderTop_le_orderTop_add) hterm5) HahnSeries.min_orderTop_le_orderTop_add
  have hα_ge2 : ((2 : ℤ) : WithTop ℤ) ≤ α.orderTop := by
    have hd := orderTop_div (x := num) hden_ne
    rw [orderTop_eq_zero_of_coeff_zero hden_ge (by rw [hden_c0]; norm_num), add_zero] at hd
    rw [hd]; exact hnum_ge2
  have hβ_ge3 : ((3 : ℤ) : WithTop ℤ) ≤ β.orderTop := by
    have hαz : ((3 : ℤ) : WithTop ℤ) ≤ (α * z₁).orderTop := by
      rw [HahnSeries.orderTop_mul]
      calc ((3 : ℤ) : WithTop ℤ) = ((2 : ℤ) : WithTop ℤ) + ((1 : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add]; rfl
        _ ≤ _ := add_le_add hα_ge2 hz1_ge1
    rw [show β = w₁ + -(α * z₁) by ring]
    exact le_trans (le_min hw1_ge3' (by simpa [HahnSeries.orderTop_neg] using hαz))
      HahnSeries.min_orderTop_le_orderTop_add
  have hα_sec : w₂ - w₁ = α * (z₂ - z₁) := by
    have hrel : (w₂ - w₁) * den = num * (z₂ - z₁) := by
      simp only [den, num]; linear_combination hw2_eq - hw1_eq
    simp only [α]; field_simp [hden_ne]; linear_combination hrel
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    have hw1α : w₁ = α * z₁ := sub_eq_zero.mp hβ0
    have hw2α : w₂ = α * z₂ := by linear_combination hα_sec + hw1α
    have hαne : α ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hw1α
      exact div_ne_zero (by norm_num) hy1ne hw1α
    have hz1ne : z₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx1ne) hy1ne
    have hz2ne : z₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx2ne) hy2ne
    have hx12 : x₁ = x₂ := by
      have h1' : x₁ * α = 1 := by
        have : z₁ / w₁ = x₁ := by simp only [z₁, w₁]; field_simp [hy1ne]
        rw [← this, hw1α]; field_simp [hαne, hz1ne]
      have h2' : x₂ * α = 1 := by
        have : z₂ / w₂ = x₂ := by simp only [z₂, w₂]; field_simp [hy2ne]
        rw [← this, hw2α]; field_simp [hαne, hz2ne]
      exact mul_right_cancel₀ hαne (h1'.trans h2'.symm)
    have heq1 := shortCurve_equation_iff.mp h₁.1
    have heq2 := shortCurve_equation_iff.mp h₂.1
    have hy12 : y₁ = y₂ := by
      have hsq : (y₁ - y₂) * (y₁ + y₂) = 0 := by rw [hx12] at heq1; linear_combination heq1 - heq2
      rcases mul_eq_zero.mp hsq with h | h
      · exact sub_eq_zero.mp h
      · exfalso; apply hxy; refine ⟨hx12, ?_⟩; rw [shortCurve_negY]; exact eq_neg_of_add_eq_zero_left h
    have hz12 : z₁ = z₂ := by simp [z₁, z₂, hx12, hy12]
    have hw12 : w₁ = w₂ := by simp [w₁, w₂, hy12]
    have hwd : w₁ * den = num * z₁ := by
      have := congrArg (· * den) hw1α; simp only [α] at this; field_simp [hden_ne] at this; linear_combination this
    simp only [den, num, hz12, hw12] at hwd
    have h2w : 2 * w₂ = 0 := by linear_combination 3 * hw2_eq - hwd
    exact mul_ne_zero two_ne_zero (div_ne_zero (by norm_num) hy2ne) h2w
  have hw1l : w₁ = α * z₁ + β := by simp [β]
  have hw2l : w₂ = α * z₂ + β := by linear_combination hα_sec + hw1l
  have hαden : α * den = num := div_mul_cancel₀ _ hden_ne
  have hsl : (shortCurve a₂ a₄ BaseField).toAffine.slope x₁ x₂ y₁ y₂ = α / β := by
    have hl1 : y₁ = (α / β) * x₁ - 1 / β := by
      have h := hw1l; simp only [z₁, w₁] at h; field_simp [hy1ne, hβ_ne] at h ⊢; linear_combination -h
    have hl2 : y₂ = (α / β) * x₂ - 1 / β := by
      have h := hw2l; simp only [z₂, w₂] at h; field_simp [hy2ne, hβ_ne] at h ⊢; linear_combination -h
    by_cases hx : x₁ = x₂
    · subst hx
      have heq1 := shortCurve_equation_iff.mp h₁.1
      have heq2 := shortCurve_equation_iff.mp h₂.1
      have hy12 : y₁ = y₂ := by
        have hsq : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination heq1 - heq2
        rcases mul_eq_zero.mp hsq with h | h
        · exact sub_eq_zero.mp h
        · exfalso; apply hxy; refine ⟨rfl, ?_⟩; rw [shortCurve_negY]; exact eq_neg_of_add_eq_zero_left h
      subst hy12
      have hyne : y₁ ≠ -y₁ := fun h => hy1ne (by linear_combination h / 2)
      rw [shortCurve_slope_eq hyne]
      have hden_eq : den = 1 - (a₂ : BaseField) * z₁ ^ 2 - 2 * (a₄ : BaseField) * z₁ * w₁ := by
        simp only [den]; ring
      have hnum_eq : num = 3 * z₁ ^ 2 + 2 * (a₂ : BaseField) * z₁ * w₁ + (a₄ : BaseField) * w₁ ^ 2 := by
        simp only [num]; ring
      have hβ_simp : β * den = 2 / y₁ := by
        have hβ_val : β * den = w₁ * den - num * z₁ := by
          simp only [β, α]; field_simp [hden_ne]
        rw [hβ_val, hden_eq, hnum_eq]; simp only [z₁, w₁]; field_simp [hy1ne]; linear_combination -3 * heq1
      have hα_simp : α * den = (3 * x₁ ^ 2 + 2 * (a₂ : BaseField) * x₁ + (a₄ : BaseField)) / y₁ ^ 2 := by
        rw [hαden, hnum_eq]; simp only [z₁, w₁]; field_simp [hy1ne]
      field_simp [hy1ne, hβ_ne]
      apply mul_right_cancel₀ hden_ne
      rw [mul_assoc, hβ_simp, mul_assoc, hα_simp]
      field_simp [hy1ne]
    · rw [shortCurve_slope_ne hx, hl1, hl2]
      field_simp [sub_ne_zero.mpr hx, hβ_ne]; ring
  exact ⟨α, β, hα_ge2, hβ_ge3, hβ_ne, hw1l, hw2l, hαden, hsl⟩

open scoped Classical in
private lemma red2Fun_add_formal_B {a₂ a₄ : ℤ} [(shortCurve a₂ a₄ ℂ).IsElliptic]
    {x₁ y₁ x₂ y₂ : BaseField}
    {h₁ : (shortCurve a₂ a₄ BaseField).toAffine.Nonsingular x₁ y₁}
    {h₂ : (shortCurve a₂ a₄ BaseField).toAffine.Nonsingular x₂ y₂}
    (hx₁ : ¬((0 : WithTop ℤ) ≤ x₁.orderTop)) (hx₂ : ¬((0 : WithTop ℤ) ≤ x₂.orderTop))
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (shortCurve a₂ a₄ BaseField).toAffine.negY x₂ y₂)) :
    red2Fun a₂ a₄ (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
      red2Fun a₂ a₄ (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) +
        red2Fun a₂ a₄ (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
  obtain ⟨_, hy1ne, _, hz1_ge1, _, _, _, _⟩ := infinite_point_data h₁ hx₁
  obtain ⟨_, hy2ne, _, hz2_ge1, _, _, _, _⟩ := infinite_point_data h₂ hx₂
  obtain ⟨α, β, hα_ge2, hβ_ge3, hβ_ne, hw1l, hw2l, hαden, hsl⟩ :=
    formal_B_line (h₁ := h₁) (h₂ := h₂) hx₁ hx₂ hxy
  set z₁ := -x₁ / y₁; set w₁ := -1 / y₁
  set z₂ := -x₂ / y₂; set w₂ := -1 / y₂
  have hw1_eq : w₁ = z₁ ^ 3 + (a₂ : BaseField) * z₁ ^ 2 * w₁ + (a₄ : BaseField) * z₁ * w₁ ^ 2 := by
    have heq1 := shortCurve_equation_iff.mp h₁.1
    simp only [z₁, w₁]; field_simp [hy1ne]; linear_combination -heq1
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  set x₃ := (shortCurve a₂ a₄ BaseField).toAffine.addX x₁ x₂ ((shortCurve a₂ a₄ BaseField).toAffine.slope x₁ x₂ y₁ y₂)
  set y₃ := (shortCurve a₂ a₄ BaseField).toAffine.addY x₁ x₂ y₁ ((shortCurve a₂ a₄ BaseField).toAffine.slope x₁ x₂ y₁ y₂)
  have hx3_eq : x₃ = (α / β) ^ 2 - (a₂ : BaseField) - x₁ - x₂ := by rw [← hsl]; exact shortCurve_addX _ _ _
  have hy3_eq : y₃ = -((α / β) * x₃ - 1 / β) := by
    have hl1 : y₁ = (α / β) * x₁ - 1 / β := by
      have h := hw1l; simp only [z₁, w₁] at h; field_simp [hy1ne, hβ_ne] at h ⊢; linear_combination -h
    have hy3' : y₃ = -((α / β) * (x₃ - x₁) + y₁) := by
      simp only [y₃, x₃, hsl, shortCurve_addY, shortCurve_addX]
    rw [hy3', hl1]; ring
  set c3 := 1 + (a₂ : BaseField) * α + (a₄ : BaseField) * α ^ 2
  have hc3_ge : (0 : WithTop ℤ) ≤ c3.orderTop := by
    refine orderTop_add_ge_zero (orderTop_add_ge_zero (by simp [HahnSeries.orderTop_one]) ?_) ?_
    · exact orderTop_mul_ge_zero (orderTop_intCast_ge_zero a₂) (le_trans (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 2)) hα_ge2)
    · exact orderTop_mul_ge_zero (orderTop_intCast_ge_zero a₄)
        (orderTop_pow_ge_zero (le_trans (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 2)) hα_ge2) 2)
  have hc3_c0 : c3.coeff 0 = 1 := by
    have h1a : ((1 : ℤ) : WithTop ℤ) ≤ ((a₂ : BaseField) * α).orderTop := by
      rw [HahnSeries.orderTop_mul]
      calc ((1 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) + ((2 : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
        _ ≤ _ := add_le_add (orderTop_intCast_ge_zero a₂) hα_ge2
    have h1b : ((1 : ℤ) : WithTop ℤ) ≤ ((a₄ : BaseField) * α ^ 2).orderTop := by
      rw [HahnSeries.orderTop_mul, sq, HahnSeries.orderTop_mul]
      calc ((1 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) + (((2 : ℤ) : WithTop ℤ) + ((2 : ℤ) : WithTop ℤ)) := by
            simp only [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
        _ ≤ _ := add_le_add (orderTop_intCast_ge_zero a₄) (add_le_add hα_ge2 hα_ge2)
    simp only [c3, HahnSeries.coeff_add, coeff_one_zero,
      HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)) h1a),
      HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)) h1b),
      add_zero]
  have hc3_ne : c3 ≠ 0 := fun h0 => by rw [h0] at hc3_c0; simp at hc3_c0
  set z₃' := -(z₁ + z₂ + ((a₂ : BaseField) * β + 2 * (a₄ : BaseField) * α * β) / c3)
  set w₃' := α * z₃' + β
  have hcorr_ge3 : ((3 : ℤ) : WithTop ℤ) ≤ (((a₂ : BaseField) * β + 2 * (a₄ : BaseField) * α * β) / c3).orderTop := by
    have hd := orderTop_div (x := (a₂ : BaseField) * β + 2 * (a₄ : BaseField) * α * β) hc3_ne
    rw [orderTop_eq_zero_of_coeff_zero hc3_ge (by rw [hc3_c0]; norm_num), add_zero] at hd
    rw [hd]
    have haβ : ((3 : ℤ) : WithTop ℤ) ≤ ((a₂ : BaseField) * β).orderTop := by
      rw [HahnSeries.orderTop_mul]
      calc ((3 : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) + ((3 : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add]; simp
        _ ≤ _ := add_le_add (orderTop_intCast_ge_zero a₂) hβ_ge3
    have hbβ : ((3 : ℤ) : WithTop ℤ) ≤ (2 * (a₄ : BaseField) * α * β).orderTop := by
      rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul]
      calc ((3 : ℤ) : WithTop ℤ) ≤ ((((0 : ℤ) : WithTop ℤ) + ((0 : ℤ) : WithTop ℤ)) + ((2 : ℤ) : WithTop ℤ)) + ((3 : ℤ) : WithTop ℤ) := by
            simp only [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
        _ ≤ _ := add_le_add (add_le_add (add_le_add (orderTop_ofNat_ge_zero 2)
            (orderTop_intCast_ge_zero a₄)) hα_ge2) hβ_ge3
    exact le_trans (le_min haβ hbβ) HahnSeries.min_orderTop_le_orderTop_add
  have hz3'_ge1 : ((1 : ℤ) : WithTop ℤ) ≤ z₃'.orderTop := by
    rw [show z₃' = -(z₁ + z₂ + ((a₂ : BaseField) * β + 2 * (a₄ : BaseField) * α * β) / c3) by rfl,
        HahnSeries.orderTop_neg]
    exact le_trans (le_min (le_trans (le_min hz1_ge1 hz2_ge1) HahnSeries.min_orderTop_le_orderTop_add)
      (le_trans (WithTop.coe_le_coe.mpr (by omega : (1 : ℤ) ≤ 3)) hcorr_ge3)) HahnSeries.min_orderTop_le_orderTop_add
  have hvieta_w : x₃ * w₃' = z₃' := by
    have hx1w : x₁ * w₁ = z₁ := by simp only [z₁, w₁]; field_simp [hy1ne]
    have hx2w : x₂ * w₂ = z₂ := by simp only [z₂, w₂]; field_simp [hy2ne]
    have hw1ne : w₁ ≠ 0 := div_ne_zero (by norm_num) hy1ne
    have hw2ne : w₂ ≠ 0 := div_ne_zero (by norm_num) hy2ne
    have hzw1 : x₁ = z₁ / w₁ := by rw [← hx1w, mul_div_cancel_right₀ _ hw1ne]
    have hzw2 : x₂ = z₂ / w₂ := by rw [← hx2w, mul_div_cancel_right₀ _ hw2ne]
    have hs1 : c3 * (z₁ + z₂ + z₃') = -((a₂ : BaseField) * β + 2 * (a₄ : BaseField) * α * β) :=
      formal_s1_helper hc3_ne
    obtain ⟨hprod_w, hsum_z⟩ := formal_vieta_helper hw1l hw2l rfl hw1_eq hαden hs1
    have hlin : (x₃ * w₃' - z₃') * (β ^ 2 * w₁ * w₂ * c3) = 0 := by
      rw [hx3_eq, hzw1, hzw2]
      exact formal_lin_helper hβ_ne hw1ne hw2ne hprod_w hsum_z
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hβ_ne) hw1ne) hw2ne) hc3_ne))
  have hy3w : y₃ * w₃' = 1 := formal_y3w_helper hβ_ne hy3_eq hvieta_w rfl
  have hy3ne : y₃ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hy3w; exact zero_ne_one hy3w
  have hw3'ne : w₃' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hy3w; exact zero_ne_one hy3w
  have hz3_eq : -x₃ / y₃ = -z₃' := by
    field_simp [hy3ne]
    apply mul_right_cancel₀ hw3'ne
    linear_combination -hvieta_w + z₃' * hy3w
  have hw3'_ge3 : ((3 : ℤ) : WithTop ℤ) ≤ w₃'.orderTop := by
    have hαz : ((3 : ℤ) : WithTop ℤ) ≤ (α * z₃').orderTop := by
      rw [HahnSeries.orderTop_mul]
      calc ((3 : ℤ) : WithTop ℤ) = ((2 : ℤ) : WithTop ℤ) + ((1 : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add]; rfl
        _ ≤ _ := add_le_add hα_ge2 hz3'_ge1
    exact le_trans (le_min hαz hβ_ge3) HahnSeries.min_orderTop_le_orderTop_add
  have hx3_neg : ¬((0 : WithTop ℤ) ≤ x₃.orderTop) := by
    intro hx3_ge
    obtain ⟨hy3_ge, _, _⟩ := finite_point_data (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy) hx3_ge
    have h1 := congrArg HahnSeries.orderTop hy3w
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_one] at h1
    have hge3 : ((3 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) := by
      calc ((3 : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) + ((3 : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add]; simp
        _ ≤ y₃.orderTop + w₃'.orderTop := add_le_add hy3_ge hw3'_ge3
        _ = 0 := h1
    exact absurd (WithTop.coe_le_coe.mp hge3) (by omega)
  change red2Fun a₂ a₄ (.some x₃ y₃ _) = _
  simp only [red2Fun, if_neg hx₁, if_neg hx₂, if_neg hx3_neg, Prod.mk_add_mk, zero_add]
  congr 1
  rw [hz3_eq]
  simp only [z₃', neg_neg, HahnSeries.coeff_add]
  rw [HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (1 : ℤ) < 3)) hcorr_ge3),
      add_zero]

open scoped Classical in
private lemma red2Fun_add_mixed_C {a₂ a₄ : ℤ} [(shortCurve a₂ a₄ ℂ).IsElliptic]
    {x₁ y₁ x₂ y₂ : BaseField}
    {h₁ : (shortCurve a₂ a₄ BaseField).toAffine.Nonsingular x₁ y₁}
    {h₂ : (shortCurve a₂ a₄ BaseField).toAffine.Nonsingular x₂ y₂}
    (hx₁ : (0 : WithTop ℤ) ≤ x₁.orderTop) (hx₂ : ¬((0 : WithTop ℤ) ≤ x₂.orderTop)) :
    red2Fun a₂ a₄ (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
      red2Fun a₂ a₄ (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) +
        red2Fun a₂ a₄ (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
  obtain ⟨hy₁, h0₁, htan₁⟩ := finite_point_data h₁ hx₁
  obtain ⟨hx2ne, hy2ne, ⟨m, hm1, hkx2, hky2⟩, ht_ge1, hw_ge3, ht0, _, _⟩ := infinite_point_data h₂ hx₂
  have hxne : x₁ ≠ x₂ := fun h => hx₂ (h ▸ hx₁)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxne]
  set t := -x₂ / y₂
  set s := (1 : BaseField) / x₂
  have htne : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx2ne) hy2ne
  have hsne : s ≠ 0 := div_ne_zero one_ne_zero hx2ne
  have hs_ord : s.orderTop = ((2 * m : ℤ) : WithTop ℤ) := by
    have hd := orderTop_div (x := (1 : BaseField)) hx2ne
    rw [HahnSeries.orderTop_one, hkx2] at hd
    change s.orderTop + _ = _ at hd
    rw [orderTop_eq_coe_order hsne, ← WithTop.coe_add] at hd
    have : s.order + -2 * m = 0 := WithTop.coe_injective hd
    rw [orderTop_eq_coe_order hsne]; exact congrArg WithTop.some (by omega)
  have hs_ge2 : ((2 : ℤ) : WithTop ℤ) ≤ s.orderTop := by rw [hs_ord]; exact WithTop.coe_le_coe.mpr (by omega)
  have hs_ge0 : (0 : WithTop ℤ) ≤ s.orderTop := le_trans (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 2)) hs_ge2
  have ht_ge0 : (0 : WithTop ℤ) ≤ t.orderTop := le_trans (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 1)) ht_ge1
  have hs_rel : s = t ^ 2 * (1 + (a₂ : BaseField) * s + (a₄ : BaseField) * s ^ 2) := by
    have heq2 := shortCurve_equation_iff.mp h₂.1
    simp only [s, t]; field_simp [hx2ne, hy2ne]; linear_combination heq2
  set q := 1 + (a₂ : BaseField) * s + (a₄ : BaseField) * s ^ 2
  have hq_ge : (0 : WithTop ℤ) ≤ q.orderTop :=
    orderTop_add_ge_zero (orderTop_add_ge_zero (by simp [HahnSeries.orderTop_one])
      (orderTop_mul_ge_zero (orderTop_intCast_ge_zero a₂) hs_ge0))
      (orderTop_mul_ge_zero (orderTop_intCast_ge_zero a₄) (orderTop_pow_ge_zero hs_ge0 2))
  have hs_q : s = t ^ 2 * q := hs_rel
  have hden_ge : (0 : WithTop ℤ) ≤ (1 - s * x₁).orderTop :=
    orderTop_sub_ge_zero (by simp [HahnSeries.orderTop_one]) (orderTop_mul_ge_zero hs_ge0 hx₁)
  have hsx1_ge2 : ((2 : ℤ) : WithTop ℤ) ≤ (s * x₁).orderTop := by
    rw [HahnSeries.orderTop_mul]
    calc ((2 : ℤ) : WithTop ℤ) = ((2 : ℤ) : WithTop ℤ) + ((0 : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_add]; simp
      _ ≤ s.orderTop + x₁.orderTop := add_le_add hs_ge2 hx₁
  have hden_c0 : (1 - s * x₁).coeff 0 = 1 := by
    rw [HahnSeries.coeff_sub, coeff_one_zero,
      HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2)) hsx1_ge2),
      sub_zero]
  have hden_ne : 1 - s * x₁ ≠ 0 := fun h0 => by rw [h0] at hden_c0; simp at hden_c0
  set x₃ := (shortCurve a₂ a₄ BaseField).toAffine.addX x₁ x₂ ((shortCurve a₂ a₄ BaseField).toAffine.slope x₁ x₂ y₁ y₂)
  set y₃ := (shortCurve a₂ a₄ BaseField).toAffine.addY x₁ x₂ y₁ ((shortCurve a₂ a₄ BaseField).toAffine.slope x₁ x₂ y₁ y₂)
  have hx2_s : x₂ = 1 / s := by simp [s]
  have hy2_ts : y₂ = -1 / (t * s) := by simp only [t, s]; field_simp [hx2ne, hy2ne]
  have hl_ts : (shortCurve a₂ a₄ BaseField).toAffine.slope x₁ x₂ y₁ y₂ = -(1 + t * s * y₁) / (t * (1 - s * x₁)) := by
    have hx1s : x₁ - 1 / s ≠ 0 := by rw [← hx2_s]; exact sub_ne_zero.mpr hxne
    rw [shortCurve_slope_ne hxne, hx2_s, hy2_ts, div_eq_div_iff hx1s (mul_ne_zero htne hden_ne)]
    field_simp [hsne, htne]
    ring
  set U := q * (2 * y₁ + t * (3 * x₁ ^ 2 + 2 * (a₂ : BaseField) * x₁ + (a₄ : BaseField) +
      t ^ 2 * q * y₁ ^ 2 - s * (2 * x₁ ^ 3 + (a₂ : BaseField) * x₁ ^ 2)))
  have hx3_diff : x₃ - x₁ = t * U / (1 - s * x₁) ^ 2 := by
    have hx3_eq : x₃ = (shortCurve a₂ a₄ BaseField).toAffine.slope x₁ x₂ y₁ y₂ ^ 2 -
        (a₂ : BaseField) - x₁ - x₂ := shortCurve_addX _ _ _
    have h1s : 1 / s = 1 / t ^ 2 - (a₂ : BaseField) - (a₄ : BaseField) * s := by
      field_simp [hsne, htne]; linear_combination -hs_rel
    have hU_s : t ^ 3 * U = t * s * (2 * y₁ + t * (3 * x₁ ^ 2 + 2 * (a₂ : BaseField) * x₁ +
        (a₄ : BaseField) + s * y₁ ^ 2 - s * (2 * x₁ ^ 3 + (a₂ : BaseField) * x₁ ^ 2))) := by
      simp only [U]
      rw [show t ^ 3 * (q * (2 * y₁ + t * (3 * x₁ ^ 2 + 2 * (a₂ : BaseField) * x₁ +
          (a₄ : BaseField) + t ^ 2 * q * y₁ ^ 2 - s * (2 * x₁ ^ 3 + (a₂ : BaseField) * x₁ ^ 2)))) =
          t * (t ^ 2 * q) * (2 * y₁ + t * (3 * x₁ ^ 2 + 2 * (a₂ : BaseField) * x₁ +
          (a₄ : BaseField) + (t ^ 2 * q) * y₁ ^ 2 - s * (2 * x₁ ^ 3 + (a₂ : BaseField) * x₁ ^ 2))) by ring,
          ← hs_q]
    rw [hx3_eq, hl_ts, hx2_s, h1s]
    field_simp [htne, hden_ne]
    rw [hU_s]
    linear_combination (2 * x₁ - s * x₁ ^ 2) * hs_rel
  have hy3_eq : y₃ = (1 + t * s * y₁) * U / (1 - s * x₁) ^ 3 - y₁ := by
    have hy3' : y₃ = -((shortCurve a₂ a₄ BaseField).toAffine.slope x₁ x₂ y₁ y₂ * (x₃ - x₁) + y₁) := by
      simp only [y₃, x₃, shortCurve_addY, shortCurve_addX]
    rw [hy3', hl_ts, hx3_diff]
    field_simp [htne, hden_ne]; ring
  have hU_ge : (0 : WithTop ℤ) ≤ U.orderTop := by
    refine orderTop_mul_ge_zero hq_ge (orderTop_add_ge_zero (orderTop_mul_ge_zero (by exact_mod_cast orderTop_intCast_ge_zero 2) hy₁) ?_)
    refine orderTop_mul_ge_zero ht_ge0 (orderTop_sub_ge_zero ?_ ?_)
    · refine orderTop_add_ge_zero (orderTop_add_ge_zero (orderTop_add_ge_zero
        (orderTop_mul_ge_zero (by exact_mod_cast orderTop_intCast_ge_zero 3) (orderTop_pow_ge_zero hx₁ 2))
        (orderTop_mul_ge_zero (orderTop_mul_ge_zero (by exact_mod_cast orderTop_intCast_ge_zero 2) (orderTop_intCast_ge_zero a₂)) hx₁))
        (orderTop_intCast_ge_zero a₄)) ?_
      exact orderTop_mul_ge_zero (orderTop_mul_ge_zero (orderTop_pow_ge_zero ht_ge0 2) hq_ge)
        (orderTop_pow_ge_zero hy₁ 2)
    · exact orderTop_mul_ge_zero hs_ge0 (orderTop_add_ge_zero
        (orderTop_mul_ge_zero (by exact_mod_cast orderTop_intCast_ge_zero 2) (orderTop_pow_ge_zero hx₁ 3))
        (orderTop_mul_ge_zero (orderTop_intCast_ge_zero a₂) (orderTop_pow_ge_zero hx₁ 2)))
  have hden2_ge : (0 : WithTop ℤ) ≤ ((1 - s * x₁) ^ 2).orderTop := orderTop_pow_ge_zero hden_ge 2
  have hden3_ge : (0 : WithTop ℤ) ≤ ((1 - s * x₁) ^ 3).orderTop := orderTop_pow_ge_zero hden_ge 3
  have hden_c1 : (1 - s * x₁).coeff 1 = 0 := by
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_one, if_neg (by norm_num),
      HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (1 : ℤ) < 2)) hsx1_ge2),
      sub_zero]
  have hden2_c0 : ((1 - s * x₁) ^ 2).coeff 0 = 1 := by
    rw [sq, coeff_zero_mul_nonneg hden_ge hden_ge, hden_c0, one_mul]
  have hden2_c1 : ((1 - s * x₁) ^ 2).coeff 1 = 0 := by
    rw [sq, coeff_one_mul_nonneg hden_ge hden_ge, hden_c0, hden_c1]; ring
  have hden3_c0 : ((1 - s * x₁) ^ 3).coeff 0 = 1 := by
    rw [pow_succ, coeff_zero_mul_nonneg hden2_ge hden_ge, hden2_c0, hden_c0, one_mul]
  have hden3_c1 : ((1 - s * x₁) ^ 3).coeff 1 = 0 := by
    rw [pow_succ, coeff_one_mul_nonneg hden2_ge hden_ge, hden2_c0, hden2_c1, hden_c0, hden_c1]; ring
  have hq_c0 : q.coeff 0 = 1 := by
    have h1 : ((2 : ℤ) : WithTop ℤ) ≤ ((a₂ : BaseField) * s).orderTop := by
      rw [HahnSeries.orderTop_mul]
      calc ((2 : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) + ((2 : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add]; simp
        _ ≤ _ := add_le_add (orderTop_intCast_ge_zero a₂) hs_ge2
    have h2 : ((2 : ℤ) : WithTop ℤ) ≤ ((a₄ : BaseField) * s ^ 2).orderTop := by
      rw [HahnSeries.orderTop_mul, sq, HahnSeries.orderTop_mul]
      calc ((2 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) + (((2 : ℤ) : WithTop ℤ) + ((2 : ℤ) : WithTop ℤ)) := by
            simp only [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
        _ ≤ _ := add_le_add (orderTop_intCast_ge_zero a₄) (add_le_add hs_ge2 hs_ge2)
    simp only [q, HahnSeries.coeff_add, coeff_one_zero,
      HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2)) h1),
      HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2)) h2),
      add_zero]
  have hq_c1 : q.coeff 1 = 0 := by
    have h1 : ((2 : ℤ) : WithTop ℤ) ≤ ((a₂ : BaseField) * s).orderTop := by
      rw [HahnSeries.orderTop_mul]
      calc ((2 : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) + ((2 : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add]; simp
        _ ≤ _ := add_le_add (orderTop_intCast_ge_zero a₂) hs_ge2
    have h2 : ((2 : ℤ) : WithTop ℤ) ≤ ((a₄ : BaseField) * s ^ 2).orderTop := by
      rw [HahnSeries.orderTop_mul, sq, HahnSeries.orderTop_mul]
      calc ((2 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) + (((2 : ℤ) : WithTop ℤ) + ((2 : ℤ) : WithTop ℤ)) := by
            simp only [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
        _ ≤ _ := add_le_add (orderTop_intCast_ge_zero a₄) (add_le_add hs_ge2 hs_ge2)
    simp only [q, HahnSeries.coeff_add, coeff_one_one,
      HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (1 : ℤ) < 2)) h1),
      HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (1 : ℤ) < 2)) h2),
      add_zero]
  have hx3_ge : (0 : WithTop ℤ) ≤ x₃.orderTop := by
    have hdiff_ge : (0 : WithTop ℤ) ≤ (x₃ - x₁).orderTop := by
      rw [hx3_diff]
      exact orderTop_div_ge_zero (orderTop_mul_ge_zero ht_ge0 hU_ge) hden2_ge (by rw [hden2_c0]; norm_num)
    rw [show x₃ = (x₃ - x₁) + x₁ by ring]
    exact orderTop_add_ge_zero hdiff_ge hx₁
  obtain ⟨hy3_ge, h0₃, htan₃⟩ := finite_point_data (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun hxy => hxne hxy.1)) hx3_ge
  have h2_ge : (0 : WithTop ℤ) ≤ ((2 : BaseField).orderTop) := by exact_mod_cast orderTop_intCast_ge_zero 2
  have h3_ge : (0 : WithTop ℤ) ≤ ((3 : BaseField).orderTop) := by exact_mod_cast orderTop_intCast_ge_zero 3
  have h2_c0 : ((2 : BaseField).coeff 0) = 2 := by exact_mod_cast coeff_intCast_zero 2
  have h3_c0 : ((3 : BaseField).coeff 0) = 3 := by exact_mod_cast coeff_intCast_zero 3
  have h2_c1 : ((2 : BaseField).coeff 1) = 0 := by exact_mod_cast coeff_intCast_one 2
  have hs_c0 : s.coeff 0 = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2)) hs_ge2)
  have hU_c0 : U.coeff 0 = 2 * y₁.coeff 0 := by
    set B := 3 * x₁ ^ 2 + 2 * (a₂ : BaseField) * x₁ + (a₄ : BaseField) +
      t ^ 2 * q * y₁ ^ 2 - s * (2 * x₁ ^ 3 + (a₂ : BaseField) * x₁ ^ 2)
    have hB_ge : (0 : WithTop ℤ) ≤ B.orderTop := by
      refine orderTop_sub_ge_zero (orderTop_add_ge_zero (orderTop_add_ge_zero (orderTop_add_ge_zero
        (orderTop_mul_ge_zero h3_ge (orderTop_pow_ge_zero hx₁ 2))
        (orderTop_mul_ge_zero (orderTop_mul_ge_zero h2_ge (orderTop_intCast_ge_zero a₂)) hx₁))
        (orderTop_intCast_ge_zero a₄))
        (orderTop_mul_ge_zero (orderTop_mul_ge_zero (orderTop_pow_ge_zero ht_ge0 2) hq_ge) (orderTop_pow_ge_zero hy₁ 2)))
        (orderTop_mul_ge_zero hs_ge0 (orderTop_add_ge_zero
          (orderTop_mul_ge_zero h2_ge (orderTop_pow_ge_zero hx₁ 3))
          (orderTop_mul_ge_zero (orderTop_intCast_ge_zero a₂) (orderTop_pow_ge_zero hx₁ 2))))
    change (q * (2 * y₁ + t * B)).coeff 0 = 2 * y₁.coeff 0
    rw [coeff_zero_mul_nonneg hq_ge (orderTop_add_ge_zero (orderTop_mul_ge_zero h2_ge hy₁)
      (orderTop_mul_ge_zero ht_ge0 hB_ge)), hq_c0, one_mul, HahnSeries.coeff_add,
      coeff_zero_mul_nonneg h2_ge hy₁, h2_c0,
      coeff_zero_mul_nonneg ht_ge0 hB_ge, ht0, zero_mul, add_zero]
  have hU_c1 : U.coeff 1 = 2 * y₁.coeff 1 +
      (3 * x₁.coeff 0 ^ 2 + 2 * (a₂ : ℂ) * x₁.coeff 0 + (a₄ : ℂ)) * t.coeff 1 := by
    set B := 3 * x₁ ^ 2 + 2 * (a₂ : BaseField) * x₁ + (a₄ : BaseField) +
      t ^ 2 * q * y₁ ^ 2 - s * (2 * x₁ ^ 3 + (a₂ : BaseField) * x₁ ^ 2)
    have hB_ge : (0 : WithTop ℤ) ≤ B.orderTop := by
      refine orderTop_sub_ge_zero (orderTop_add_ge_zero (orderTop_add_ge_zero (orderTop_add_ge_zero
        (orderTop_mul_ge_zero h3_ge (orderTop_pow_ge_zero hx₁ 2))
        (orderTop_mul_ge_zero (orderTop_mul_ge_zero h2_ge (orderTop_intCast_ge_zero a₂)) hx₁))
        (orderTop_intCast_ge_zero a₄))
        (orderTop_mul_ge_zero (orderTop_mul_ge_zero (orderTop_pow_ge_zero ht_ge0 2) hq_ge) (orderTop_pow_ge_zero hy₁ 2)))
        (orderTop_mul_ge_zero hs_ge0 (orderTop_add_ge_zero
          (orderTop_mul_ge_zero h2_ge (orderTop_pow_ge_zero hx₁ 3))
          (orderTop_mul_ge_zero (orderTop_intCast_ge_zero a₂) (orderTop_pow_ge_zero hx₁ 2))))
    have hB_c0 : B.coeff 0 = 3 * x₁.coeff 0 ^ 2 + 2 * (a₂ : ℂ) * x₁.coeff 0 + (a₄ : ℂ) := by
      have hx1_sq0 : (x₁ ^ 2).coeff 0 = x₁.coeff 0 ^ 2 := by rw [sq, coeff_zero_mul_nonneg hx₁ hx₁, sq]
      have ht_sq0 : (t ^ 2).coeff 0 = 0 := by rw [sq, coeff_zero_mul_nonneg ht_ge0 ht_ge0, ht0, mul_zero]
      simp only [B, HahnSeries.coeff_sub, HahnSeries.coeff_add]
      rw [coeff_zero_mul_nonneg h3_ge (orderTop_pow_ge_zero hx₁ 2), hx1_sq0, h3_c0,
          coeff_zero_mul_nonneg (orderTop_mul_ge_zero h2_ge (orderTop_intCast_ge_zero a₂)) hx₁,
          coeff_zero_mul_nonneg h2_ge (orderTop_intCast_ge_zero a₂), h2_c0, coeff_intCast_zero,
          coeff_intCast_zero,
          coeff_zero_mul_nonneg (orderTop_mul_ge_zero (orderTop_pow_ge_zero ht_ge0 2) hq_ge) (orderTop_pow_ge_zero hy₁ 2),
          coeff_zero_mul_nonneg (orderTop_pow_ge_zero ht_ge0 2) hq_ge, ht_sq0,
          coeff_zero_mul_nonneg hs_ge0 (orderTop_add_ge_zero
            (orderTop_mul_ge_zero h2_ge (orderTop_pow_ge_zero hx₁ 3))
            (orderTop_mul_ge_zero (orderTop_intCast_ge_zero a₂) (orderTop_pow_ge_zero hx₁ 2))),
          hs_c0]
      ring
    change (q * (2 * y₁ + t * B)).coeff 1 = _
    rw [coeff_one_mul_nonneg hq_ge (orderTop_add_ge_zero (orderTop_mul_ge_zero h2_ge hy₁)
      (orderTop_mul_ge_zero ht_ge0 hB_ge)), hq_c0, hq_c1, one_mul, zero_mul, add_zero,
      HahnSeries.coeff_add, coeff_one_mul_nonneg h2_ge hy₁, h2_c0, h2_c1,
      coeff_one_mul_nonneg ht_ge0 hB_ge, ht0, hB_c0]
    ring
  have hx3_c0 : x₃.coeff 0 = x₁.coeff 0 := by
    have hdiff0 : (x₃ - x₁).coeff 0 = 0 := by
      rw [hx3_diff, coeff_zero_div_nonneg (orderTop_mul_ge_zero ht_ge0 hU_ge) hden2_ge (by rw [hden2_c0]; norm_num),
          coeff_zero_mul_nonneg ht_ge0 hU_ge, ht0, zero_mul, zero_div]
    rw [HahnSeries.coeff_sub] at hdiff0; exact sub_eq_zero.mp hdiff0
  have hx3_c1 : x₃.coeff 1 = x₁.coeff 1 + 2 * y₁.coeff 0 * t.coeff 1 := by
    have hdiff1 : (x₃ - x₁).coeff 1 = 2 * y₁.coeff 0 * t.coeff 1 := by
      rw [hx3_diff, coeff_one_div_nonneg (orderTop_mul_ge_zero ht_ge0 hU_ge) hden2_ge (by rw [hden2_c0]; norm_num),
          coeff_one_mul_nonneg ht_ge0 hU_ge, ht0, hU_c0, hden2_c0, hden2_c1]
      ring
    rw [HahnSeries.coeff_sub] at hdiff1; linear_combination hdiff1
  have h1tsy_ge : (0 : WithTop ℤ) ≤ (1 + t * s * y₁).orderTop :=
    orderTop_add_ge_zero (by simp [HahnSeries.orderTop_one])
      (orderTop_mul_ge_zero (orderTop_mul_ge_zero ht_ge0 hs_ge0) hy₁)
  have htsy_ge2 : ((2 : ℤ) : WithTop ℤ) ≤ (t * s * y₁).orderTop := by
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul]
    calc ((2 : ℤ) : WithTop ℤ) ≤ (((1 : ℤ) : WithTop ℤ) + ((2 : ℤ) : WithTop ℤ)) + ((0 : ℤ) : WithTop ℤ) := by
          simp only [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
      _ ≤ _ := add_le_add (add_le_add ht_ge1 hs_ge2) hy₁
  have h1tsy_c0 : (1 + t * s * y₁).coeff 0 = 1 := by
    rw [HahnSeries.coeff_add, coeff_one_zero,
      HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2)) htsy_ge2), add_zero]
  have h1tsy_c1 : (1 + t * s * y₁).coeff 1 = 0 := by
    rw [HahnSeries.coeff_add, HahnSeries.coeff_one, if_neg (by norm_num),
      HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (1 : ℤ) < 2)) htsy_ge2), add_zero]
  have hy3_c0 : y₃.coeff 0 = y₁.coeff 0 := by
    rw [hy3_eq, HahnSeries.coeff_sub,
        coeff_zero_div_nonneg (orderTop_mul_ge_zero h1tsy_ge hU_ge) hden3_ge (by rw [hden3_c0]; norm_num),
        coeff_zero_mul_nonneg h1tsy_ge hU_ge, h1tsy_c0, hU_c0, hden3_c0]
    ring
  have hy3_c1 : y₃.coeff 1 = y₁.coeff 1 +
      (3 * x₁.coeff 0 ^ 2 + 2 * (a₂ : ℂ) * x₁.coeff 0 + (a₄ : ℂ)) * t.coeff 1 := by
    rw [hy3_eq, HahnSeries.coeff_sub,
        coeff_one_div_nonneg (orderTop_mul_ge_zero h1tsy_ge hU_ge) hden3_ge (by rw [hden3_c0]; norm_num),
        coeff_one_mul_nonneg h1tsy_ge hU_ge, h1tsy_c0, h1tsy_c1, hU_c1, hden3_c0, hden3_c1]
    ring
  set v := (red2Fun a₂ a₄ (.some x₁ y₁ h₁)).2
  ext
  · change (red2Fun a₂ a₄ (.some x₃ y₃ _)).1 = _
    have h0₃' : (shortCurve a₂ a₄ ℂ).toAffine.Nonsingular (x₃.coeff 0) (y₃.coeff 0) := h0₃
    simp only [red2Fun, if_pos hx3_ge, dif_pos h0₃', if_pos hx₁, dif_pos h0₁, if_neg hx₂,
      Prod.fst_add, add_zero, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx3_c0, hy3_c0⟩
  · change (red2Fun a₂ a₄ (.some x₃ y₃ _)).2 =
      (red2Fun a₂ a₄ (.some x₁ y₁ h₁)).2 + (red2Fun a₂ a₄ (.some x₂ y₂ h₂)).2
    have h2_snd : (red2Fun a₂ a₄ (.some x₂ y₂ h₂)).2 = t.coeff 1 := by
      simp only [red2Fun, if_neg hx₂, t]
    rw [h2_snd]
    have h₃ : (shortCurve a₂ a₄ BaseField).toAffine.Nonsingular x₃ y₃ :=
      WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun ⟨hx, _⟩ => hxne hx)
    change (red2Fun a₂ a₄ (.some x₃ y₃ h₃)).2 = v + t.coeff 1
    by_cases hy0 : y₁.coeff 0 = 0
    · have hf'_ne : 3 * x₁.coeff 0 ^ 2 + 2 * (a₂ : ℂ) * x₁.coeff 0 + (a₄ : ℂ) ≠ 0 :=
        shortCurve_f'_ne_of_y_zero (hy0 ▸ h0₁)
      have h1 : (3 * x₁.coeff 0 ^ 2 + 2 * (a₂ : ℂ) * x₁.coeff 0 + (a₄ : ℂ)) * (red2Fun a₂ a₄ (.some x₃ y₃ h₃)).2 =
          (3 * x₁.coeff 0 ^ 2 + 2 * (a₂ : ℂ) * x₁.coeff 0 + (a₄ : ℂ)) * (v + t.coeff 1) := by
        rw [← hx3_c0, ← htan₃.2, hx3_c0, hy3_c1, htan₁.2]; ring
      exact mul_left_cancel₀ hf'_ne h1
    · have h1 : (2 * y₁.coeff 0) * (red2Fun a₂ a₄ (.some x₃ y₃ h₃)).2 =
          (2 * y₁.coeff 0) * (v + t.coeff 1) := by
        rw [← hy3_c0, ← htan₃.1, hy3_c0, hx3_c1, htan₁.1]; ring
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hy0) h1

open scoped Classical in
private lemma red2Fun_add (a₂ a₄ : ℤ) [(shortCurve a₂ a₄ ℂ).IsElliptic]
    (P Q : (shortCurve a₂ a₄ BaseField).toAffine.Point) :
    red2Fun a₂ a₄ (P + Q) = red2Fun a₂ a₄ P + red2Fun a₂ a₄ Q := by
  by_cases hP0 : P = 0
  · subst hP0
    have h0Q : (0 : (shortCurve a₂ a₄ BaseField).toAffine.Point) + Q = Q := by
      rcases Q with _ | ⟨_, _, _⟩ <;> rfl
    rw [h0Q]
    change red2Fun a₂ a₄ Q = (0, 0) + red2Fun a₂ a₄ Q
    rcases hq : red2Fun a₂ a₄ Q with ⟨p, v⟩
    ext
    · change p = 0 + p; rcases p with _ | ⟨_, _, _⟩ <;> rfl
    · simp
  by_cases hQ0 : Q = 0
  · subst hQ0
    have hP0' : P + (0 : (shortCurve a₂ a₄ BaseField).toAffine.Point) = P := by
      rcases P with _ | ⟨_, _, _⟩ <;> rfl
    rw [hP0']
    change red2Fun a₂ a₄ P = red2Fun a₂ a₄ P + (0, 0)
    rcases hp : red2Fun a₂ a₄ P with ⟨p, v⟩
    ext
    · change p = p + 0; rcases p with _ | ⟨_, _, _⟩ <;> rfl
    · simp
  by_cases hPQ0 : P + Q = 0
  · have hQ : Q = -P := by
      have h1 : Q = -P + (P + Q) := by abel
      rw [h1, hPQ0]
      rcases (-P) with _ | ⟨_, _, _⟩ <;> rfl
    rw [hPQ0, hQ, red2Fun_neg, add_neg_cancel]; rfl
  rcases P with _ | ⟨x₁, y₁, h₁⟩; · exact absurd rfl hP0
  rcases Q with _ | ⟨x₂, y₂, h₂⟩; · exact absurd rfl hQ0
  have hxy : ¬(x₁ = x₂ ∧ y₁ = (shortCurve a₂ a₄ BaseField).toAffine.negY x₂ y₂) := by
    intro h; exact hPQ0 (WeierstrassCurve.Affine.Point.add_of_Y_eq h.1 h.2)
  by_cases hx₁ : (0 : WithTop ℤ) ≤ x₁.orderTop
  · by_cases hx₂ : (0 : WithTop ℤ) ≤ x₂.orderTop
    · by_cases hne0 : x₁.coeff 0 ≠ x₂.coeff 0
      · exact red2Fun_add_finite_A1 hx₁ hx₂ hne0
      · push Not at hne0
        obtain ⟨hy₁, h0₁, _⟩ := finite_point_data h₁ hx₁
        obtain ⟨hy₂, h0₂, _⟩ := finite_point_data h₂ hx₂
        have heq1 := shortCurve_equation_iff.mp h0₁.1
        have heq2 := shortCurve_equation_iff.mp h0₂.1
        have hsq : (y₁.coeff 0 - y₂.coeff 0) * (y₁.coeff 0 + y₂.coeff 0) = 0 := by
          rw [hne0] at heq1; linear_combination heq1 - heq2
        by_cases hy0ne : y₁.coeff 0 ≠ -y₂.coeff 0
        · have hy0eq : y₁.coeff 0 = y₂.coeff 0 := by
            rcases mul_eq_zero.mp hsq with h | h
            · exact sub_eq_zero.mp h
            · exact absurd (eq_neg_of_add_eq_zero_left h) hy0ne
          have hy1ne0 : y₁.coeff 0 ≠ 0 := by
            intro h0; apply hy0ne; rw [← hy0eq, h0, neg_zero]
          exact red2Fun_add_finite_A2 hx₁ hx₂ hne0 hy0eq hy1ne0
        · push Not at hy0ne
          set R := WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
              WeierstrassCurve.Affine.Point.some x₂ y₂ h₂
          have hR_some : ∃ x₃ y₃ h₃, R = .some x₃ y₃ h₃ ∧ ¬((0 : WithTop ℤ) ≤ x₃.orderTop) := by
            refine ⟨_, _, WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy,
              WeierstrassCurve.Affine.Point.add_some hxy, ?_⟩
            set l := (shortCurve a₂ a₄ BaseField).toAffine.slope x₁ x₂ y₁ y₂
            have hl_lt : l.orderTop < 0 := by
              by_cases hy10 : y₁.coeff 0 = 0
              · have hy20 : y₂.coeff 0 = 0 := by rw [hy10] at hy0ne; linear_combination hy0ne
                have hf'_ne : 3 * x₁.coeff 0 ^ 2 + 2 * (a₂ : ℂ) * x₁.coeff 0 + (a₄ : ℂ) ≠ 0 :=
                  shortCurve_f'_ne_of_y_zero (hy10 ▸ h0₁)
                have hnum_c0 : (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (a₂ : BaseField) * (x₁ + x₂) + (a₄ : BaseField)).coeff 0 =
                    3 * x₁.coeff 0 ^ 2 + 2 * (a₂ : ℂ) * x₁.coeff 0 + (a₄ : ℂ) := by
                  simp only [HahnSeries.coeff_add, sq, coeff_zero_mul_nonneg hx₁ hx₁, coeff_zero_mul_nonneg hx₁ hx₂,
                    coeff_zero_mul_nonneg hx₂ hx₂,
                    coeff_zero_mul_nonneg (orderTop_intCast_ge_zero a₂) (orderTop_add_ge_zero hx₁ hx₂),
                    coeff_intCast_zero, ← hne0]
                  ring
                have hnum_ge : (0 : WithTop ℤ) ≤
                    (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (a₂ : BaseField) * (x₁ + x₂) + (a₄ : BaseField)).orderTop :=
                  orderTop_add_ge_zero (orderTop_add_ge_zero (orderTop_add_ge_zero (orderTop_add_ge_zero
                    (orderTop_pow_ge_zero hx₁ 2) (orderTop_mul_ge_zero hx₁ hx₂))
                    (orderTop_pow_ge_zero hx₂ 2))
                    (orderTop_mul_ge_zero (orderTop_intCast_ge_zero a₂) (orderTop_add_ge_zero hx₁ hx₂)))
                    (orderTop_intCast_ge_zero a₄)
                have hnum_ord : (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (a₂ : BaseField) * (x₁ + x₂) + (a₄ : BaseField)).orderTop = 0 :=
                  orderTop_eq_zero_of_coeff_zero hnum_ge (hnum_c0 ▸ hf'_ne)
                have hysum_ne : y₁ + y₂ ≠ 0 := by
                  intro hys
                  have he1 := shortCurve_equation_iff.mp h₁.1
                  have he2 := shortCurve_equation_iff.mp h₂.1
                  have hnum_zero : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (a₂ : BaseField) * (x₁ + x₂) + (a₄ : BaseField)) = 0 := by
                    linear_combination (y₁ - y₂) * hys - he1 + he2
                  rcases mul_eq_zero.mp hnum_zero with h | h
                  · exact hxy ⟨sub_eq_zero.mp h, by rw [shortCurve_negY]; exact eq_neg_of_add_eq_zero_left hys⟩
                  · rw [h, HahnSeries.orderTop_zero] at hnum_ord; exact WithTop.top_ne_zero hnum_ord
                have hl_sec : l = (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (a₂ : BaseField) * (x₁ + x₂) + (a₄ : BaseField)) / (y₁ + y₂) := by
                  have he1 := shortCurve_equation_iff.mp h₁.1
                  have he2 := shortCurve_equation_iff.mp h₂.1
                  by_cases hx : x₁ = x₂
                  · subst hx
                    have hy12 : y₁ = y₂ := by
                      have : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination he1 - he2
                      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hysum_ne)
                    subst hy12
                    have hyne : y₁ ≠ -y₁ := fun h => hysum_ne (by linear_combination h)
                    simp only [l, shortCurve_slope_eq hyne]
                    field_simp [hysum_ne, (by intro h; exact hysum_ne (by simp [h]) : y₁ ≠ 0)]; ring
                  · simp only [l, shortCurve_slope_ne hx]
                    field_simp [sub_ne_zero.mpr hx, hysum_ne]; linear_combination he1 - he2
                have hys_ge1 : (1 : WithTop ℤ) ≤ (y₁ + y₂).orderTop :=
                  orderTop_ge_one_of_coeff_zero (orderTop_add_ge_zero hy₁ hy₂) (by rw [HahnSeries.coeff_add, hy10, hy20, add_zero])
                have hd := orderTop_div (x := x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (a₂ : BaseField) * (x₁ + x₂) + (a₄ : BaseField)) hysum_ne
                rw [← hl_sec, hnum_ord] at hd
                have hlne : l ≠ 0 := fun h0 => by rw [h0, HahnSeries.orderTop_zero, top_add] at hd; exact WithTop.top_ne_zero hd
                rw [orderTop_eq_coe_order hlne, orderTop_eq_coe_order hysum_ne, ← WithTop.coe_add] at hd
                rw [orderTop_eq_coe_order hysum_ne] at hys_ge1
                have hky1 : 1 ≤ (y₁ + y₂).order := WithTop.coe_le_coe.mp hys_ge1
                have hsum : l.order + (y₁ + y₂).order = 0 := WithTop.coe_injective hd
                rw [orderTop_eq_coe_order hlne]
                exact WithTop.coe_lt_coe.mpr (by omega)
              · have hxne : x₁ ≠ x₂ := by
                  intro h; subst h
                  have he1 := shortCurve_equation_iff.mp h₁.1
                  have he2 := shortCurve_equation_iff.mp h₂.1
                  have hsq' : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination he1 - he2
                  rcases mul_eq_zero.mp hsq' with h | h
                  · have : y₁ = y₂ := sub_eq_zero.mp h
                    rw [this] at hy0ne; exact hy10 (by rw [this]; linear_combination hy0ne / 2)
                  · exact hxy ⟨rfl, by rw [shortCurve_negY]; exact eq_neg_of_add_eq_zero_left h⟩
                have hl_sec : l = (y₁ - y₂) / (x₁ - x₂) := shortCurve_slope_ne hxne
                have hy_ord : (y₁ - y₂).orderTop = 0 := by
                  apply orderTop_eq_zero_of_coeff_zero (orderTop_sub_ge_zero hy₁ hy₂)
                  rw [HahnSeries.coeff_sub, hy0ne]; intro h; exact hy10 (by rw [hy0ne]; linear_combination h / 2)
                have hx_ge1 : (1 : WithTop ℤ) ≤ (x₁ - x₂).orderTop :=
                  orderTop_ge_one_of_coeff_zero (orderTop_sub_ge_zero hx₁ hx₂) (by rw [HahnSeries.coeff_sub, hne0, sub_self])
                have hxdne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hxne
                have hd := orderTop_div (x := y₁ - y₂) hxdne
                rw [← hl_sec, hy_ord] at hd
                have hlne : l ≠ 0 := fun h0 => by rw [h0, HahnSeries.orderTop_zero, top_add] at hd; exact WithTop.top_ne_zero hd
                rw [orderTop_eq_coe_order hlne, orderTop_eq_coe_order hxdne, ← WithTop.coe_add] at hd
                rw [orderTop_eq_coe_order hxdne] at hx_ge1
                have hkx1 : 1 ≤ (x₁ - x₂).order := WithTop.coe_le_coe.mp hx_ge1
                have hsum : l.order + (x₁ - x₂).order = 0 := WithTop.coe_injective hd
                rw [orderTop_eq_coe_order hlne]
                exact WithTop.coe_lt_coe.mpr (by omega)
            rw [shortCurve_addX]
            have hlne : l ≠ 0 := fun h0 => by rw [h0, HahnSeries.orderTop_zero] at hl_lt; exact not_lt_of_ge le_top hl_lt
            obtain ⟨kl, hkl⟩ : ∃ kl : ℤ, l.orderTop = kl := ⟨l.order, orderTop_eq_coe_order hlne⟩
            have hkl_neg : kl < 0 := WithTop.coe_lt_coe.mp (hkl ▸ hl_lt)
            have hl2_ord : (l ^ 2).orderTop = ((2 * kl : ℤ) : WithTop ℤ) := by
              rw [sq, HahnSeries.orderTop_mul, hkl, ← WithTop.coe_add]; exact congrArg WithTop.some (by omega)
            have hrest_ge : (0 : WithTop ℤ) ≤ (-(a₂ : BaseField) - x₁ - x₂).orderTop :=
              orderTop_sub_ge_zero (orderTop_sub_ge_zero (by simpa [HahnSeries.orderTop_neg] using orderTop_intCast_ge_zero a₂) hx₁) hx₂
            have hlt : (l ^ 2).orderTop < (-(a₂ : BaseField) - x₁ - x₂).orderTop :=
              lt_of_lt_of_le (hl2_ord ▸ WithTop.coe_lt_coe.mpr (by omega)) hrest_ge
            have hsum : (l ^ 2 - (a₂ : BaseField) - x₁ - x₂).orderTop = (l ^ 2).orderTop := by
              rw [show l ^ 2 - (a₂ : BaseField) - x₁ - x₂ = l ^ 2 + (-(a₂ : BaseField) - x₁ - x₂) by ring]
              exact HahnSeries.orderTop_add_eq_left hlt
            rw [hsum, hl2_ord]
            intro hge; exact absurd (WithTop.coe_le_coe.mp hge) (by omega)
          obtain ⟨x₃, y₃, h₃, hReq, hx3neg⟩ := hR_some
          have hQ_eq : WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
              -(WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) + R := by
            simp only [R]; abel
          have hstep : red2Fun a₂ a₄ (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
              red2Fun a₂ a₄ (-(WeierstrassCurve.Affine.Point.some x₁ y₁ h₁)) + red2Fun a₂ a₄ R := by
            rw [hQ_eq, hReq, shortCurve_neg_some]
            exact red2Fun_add_mixed_C hx₁ hx3neg
          rw [red2Fun_neg] at hstep
          change red2Fun a₂ a₄ R = _
          rw [← eq_add_of_neg_add_eq hstep.symm]
    · exact red2Fun_add_mixed_C hx₁ hx₂
  · by_cases hx₂ : (0 : WithTop ℤ) ≤ x₂.orderTop
    · rw [add_comm (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁),
          red2Fun_add_mixed_C (h₁ := h₂) (h₂ := h₁) hx₂ hx₁, add_comm]
    · exact red2Fun_add_formal_B hx₁ hx₂ hxy

private lemma sigmaL_orderTop (x : BaseField) : (sigmaL x).orderTop = x.orderTop := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  · have hsx : sigmaL x ≠ 0 := fun h => hx (sigmaL.injective (by simpa using h))
    rw [orderTop_eq_coe_order hx, orderTop_eq_coe_order hsx]
    congr 1
    apply le_antisymm
    · apply HahnSeries.order_le_of_coeff_ne_zero
      change (-1 : ℂ) ^ x.order * x.coeff x.order ≠ 0
      exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (coeff_order_ne_zero hx)
    · apply HahnSeries.order_le_of_coeff_ne_zero
      have h := coeff_order_ne_zero hsx
      change (-1 : ℂ) ^ (sigmaL x).order * x.coeff (sigmaL x).order ≠ 0 at h
      exact (mul_ne_zero_iff.mp h).2

open scoped Classical in
private lemma red2Fun_sigmaL (a₂ a₄ : ℤ) [(shortCurve a₂ a₄ ℂ).IsElliptic]
    [(shortCurve a₂ a₄ BaseField).IsElliptic]
    (P : (shortCurve a₂ a₄ BaseField).toAffine.Point) :
    red2Fun a₂ a₄ (mapShortPoint a₂ a₄ sigmaL.toRingHom P) =
      ((red2Fun a₂ a₄ P).1, -(red2Fun a₂ a₄ P).2) := by
  rcases P with _ | ⟨x, y, h⟩
  · change red2Fun a₂ a₄ (mapShortPoint a₂ a₄ sigmaL.toRingHom 0) = ((red2Fun a₂ a₄ 0).1, -(red2Fun a₂ a₄ 0).2)
    simp [mapShortPoint, red2Fun]
  · have hord : (sigmaL.toRingHom x).orderTop = x.orderTop := sigmaL_orderTop x
    have hc0 : ∀ z : BaseField, (sigmaL.toRingHom z).coeff 0 = z.coeff 0 := fun z => by
      change (-1 : ℂ) ^ (0 : ℤ) * z.coeff 0 = z.coeff 0; simp
    have hc1 : ∀ z : BaseField, (sigmaL.toRingHom z).coeff 1 = -(z.coeff 1) := fun z => by
      change (-1 : ℂ) ^ (1 : ℤ) * z.coeff 1 = -(z.coeff 1); simp
    by_cases hx : (0 : WithTop ℤ) ≤ x.orderTop
    · have hx' : (0 : WithTop ℤ) ≤ (sigmaL.toRingHom x).orderTop := hord ▸ hx
      obtain ⟨_, h0, _⟩ := finite_point_data h hx
      have h0' : (shortCurve a₂ a₄ ℂ).toAffine.Nonsingular ((sigmaL.toRingHom x).coeff 0)
          ((sigmaL.toRingHom y).coeff 0) := by rwa [hc0, hc0]
      simp only [mapShortPoint, red2Fun, if_pos hx, if_pos hx', dif_pos h0, hc0, hc1]
      ext
      · rfl
      · by_cases hy0 : y.coeff 0 = 0
        · simp [hy0, neg_div]
        · simp [hy0, neg_div]
    · have hx' : ¬((0 : WithTop ℤ) ≤ (sigmaL.toRingHom x).orderTop) := hord ▸ hx
      simp only [mapShortPoint, red2Fun, if_neg hx, if_neg hx']
      have hdiv : -(sigmaL.toRingHom x) / (sigmaL.toRingHom y) = sigmaL.toRingHom (-x / y) := by
        simp [map_div₀, map_neg]
      rw [hdiv, hc1]

private lemma red2Fun_isoFFun (P : EPoint BaseField) :
    red2Fun (-6) 1 (isoFFun P) = (isoFFun (red2Fun 3 2 P).1, (red2Fun 3 2 P).2) := by
  open scoped Classical in
  rcases P with _ | ⟨x, y, h⟩
  · change red2Fun (-6) 1 (isoFFun 0) = (isoFFun (red2Fun 3 2 0).1, (red2Fun 3 2 0).2)
    simp [isoFFun, red2Fun]
  by_cases hx0 : x = 0
  · have hy0 : y = 0 := by have := shortCurve_equation_iff.mp h.1; rw [hx0] at this; simp at this; exact this
    have hxge : (0 : WithTop ℤ) ≤ x.orderTop := by rw [hx0, HahnSeries.orderTop_zero]; exact le_top
    obtain ⟨_, h0, _⟩ := finite_point_data h hxge
    have h00 : (shortCurve 3 2 ℂ).toAffine.Nonsingular 0 0 := by simpa [hx0, hy0] using h0
    simp only [isoFFun, red2Fun, hx0, hy0, HahnSeries.coeff_zero, dif_pos h00]
    simp
  by_cases hx : (0 : WithTop ℤ) ≤ x.orderTop
  · obtain ⟨hy, h0, htan⟩ := finite_point_data h hx
    have heq := shortCurve_equation_iff.mp h.1
    simp only [Int.cast_ofNat] at heq
    by_cases hxc0 : x.coeff 0 = 0
    · have hyc0 : y.coeff 0 = 0 := by
        have h0eq := shortCurve_equation_iff.mp h0.1
        rw [hxc0] at h0eq; simp at h0eq; exact h0eq
      have hx_ge1 : (1 : WithTop ℤ) ≤ x.orderTop := orderTop_ge_one_of_coeff_zero hx hxc0
      have hX_neg : ¬((0 : WithTop ℤ) ≤ (x + 3 + 2 / x).orderTop) := by
        have h2x_lt : (2 / x).orderTop < 0 := by
          have hd := orderTop_div (x := (2 : BaseField)) hx0
          have h2o : ((2 : BaseField).orderTop) = 0 :=
            orderTop_eq_zero_of_coeff_zero (orderTop_ofNat_ge_zero 2) (by rw [coeff_ofNat_zero]; norm_num)
          rw [h2o] at hd
          have h2xne : (2 : BaseField) / x ≠ 0 := div_ne_zero two_ne_zero hx0
          rw [orderTop_eq_coe_order h2xne, orderTop_eq_coe_order hx0, ← WithTop.coe_add] at hd
          rw [orderTop_eq_coe_order hx0] at hx_ge1
          have hkx1 : 1 ≤ x.order := WithTop.coe_le_coe.mp hx_ge1
          have hsum : (2 / x).order + x.order = 0 := WithTop.coe_injective hd
          rw [orderTop_eq_coe_order h2xne]
          exact WithTop.coe_lt_coe.mpr (by omega)
        have hx3_ge : (0 : WithTop ℤ) ≤ (x + 3).orderTop :=
          orderTop_add_ge_zero hx (orderTop_ofNat_ge_zero 3)
        rw [add_comm (x + 3), HahnSeries.orderTop_add_eq_left (lt_of_lt_of_le h2x_lt hx3_ge)]
        exact not_le_of_gt h2x_lt
      have hZ_eq : -(x + 3 + 2 / x) / (y * (1 - 2 / x ^ 2)) = -y / (x ^ 2 - 2) := by
        have hyne : y ≠ 0 := by
          intro hy_eq0
          rw [hy_eq0, zero_pow two_ne_zero] at heq
          have h0' : x ^ 2 + 3 * x + 2 = 0 := by
            have : x * (x ^ 2 + 3 * x + 2) = 0 := by linear_combination -heq
            exact (mul_eq_zero.mp this).resolve_left hx0
          have hc := congrArg (fun z : BaseField => z.coeff 0) h0'
          rw [HahnSeries.coeff_add, HahnSeries.coeff_add, sq, coeff_zero_mul_nonneg hx hx,
              coeff_zero_mul_nonneg (orderTop_ofNat_ge_zero 3) hx, coeff_ofNat_zero,
              coeff_ofNat_zero, hxc0, HahnSeries.coeff_zero] at hc
          norm_num at hc
        have hx2ne : x ^ 2 - 2 ≠ 0 := by
          intro h0'
          have hc := congrArg (fun z : BaseField => z.coeff 0) h0'
          rw [HahnSeries.coeff_sub, sq, coeff_zero_mul_nonneg hx hx, coeff_ofNat_zero, hxc0,
              HahnSeries.coeff_zero] at hc
          norm_num at hc
        field_simp [hx0, hyne, hx2ne]
        linear_combination heq
      have hden_ge : (0 : WithTop ℤ) ≤ (x ^ 2 - 2).orderTop :=
        orderTop_sub_ge_zero (orderTop_pow_ge_zero hx 2) (orderTop_ofNat_ge_zero 2)
      have hden_c0 : (x ^ 2 - 2).coeff 0 = -2 := by
        rw [HahnSeries.coeff_sub, sq, coeff_zero_mul_nonneg hx hx, hxc0, coeff_ofNat_zero]; norm_num
      have hZ_c1 : (-y / (x ^ 2 - 2)).coeff 1 = y.coeff 1 / 2 := by
        rw [coeff_one_div_nonneg (by simpa [HahnSeries.orderTop_neg] using hy) hden_ge (by rw [hden_c0]; norm_num),
            HahnSeries.coeff_neg, HahnSeries.coeff_neg, hyc0, hden_c0]
        ring
      simp only [isoFFun, dif_neg hx0, red2Fun, if_neg hX_neg, if_pos hx, dif_pos h0,
        if_neg (not_not.mpr hyc0)]
      ext
      · simp [hxc0]
      · simp only [hxc0, hZ_eq, hZ_c1]; norm_num
    · have hX_ge : (0 : WithTop ℤ) ≤ (x + 3 + 2 / x).orderTop :=
        orderTop_add_ge_zero (orderTop_add_ge_zero hx (orderTop_ofNat_ge_zero 3))
          (orderTop_div_ge_zero (orderTop_ofNat_ge_zero 2) hx hxc0)
      have hX_c0 : (x + 3 + 2 / x).coeff 0 = x.coeff 0 + 3 + 2 / x.coeff 0 := by
        rw [HahnSeries.coeff_add, HahnSeries.coeff_add, coeff_ofNat_zero,
            coeff_zero_div_nonneg (orderTop_ofNat_ge_zero 2) hx hxc0, coeff_ofNat_zero]
      have hx2_c0 : (x ^ 2).coeff 0 = x.coeff 0 ^ 2 := by rw [sq, coeff_zero_mul_nonneg hx hx, sq]
      have hx2_c1 : (x ^ 2).coeff 1 = 2 * x.coeff 0 * x.coeff 1 := by
        rw [sq, coeff_one_mul_nonneg hx hx]; ring
      have hY_c0 : (y * (1 - 2 / x ^ 2)).coeff 0 = y.coeff 0 * (1 - 2 / x.coeff 0 ^ 2) := by
        have h12_ge : (0 : WithTop ℤ) ≤ (1 - 2 / x ^ 2).orderTop :=
          orderTop_sub_ge_zero (by simp [HahnSeries.orderTop_one])
            (orderTop_div_ge_zero (orderTop_ofNat_ge_zero 2) (orderTop_pow_ge_zero hx 2) (by rw [hx2_c0]; exact pow_ne_zero 2 hxc0))
        rw [coeff_zero_mul_nonneg hy h12_ge, HahnSeries.coeff_sub, coeff_one_zero,
            coeff_zero_div_nonneg (orderTop_ofNat_ge_zero 2) (orderTop_pow_ge_zero hx 2) (by rw [hx2_c0]; exact pow_ne_zero 2 hxc0),
            coeff_ofNat_zero, hx2_c0]
      have hX_c1 : (x + 3 + 2 / x).coeff 1 = x.coeff 1 * (1 - 2 / x.coeff 0 ^ 2) := by
        rw [HahnSeries.coeff_add, HahnSeries.coeff_add, coeff_ofNat_one,
            coeff_one_div_nonneg (orderTop_ofNat_ge_zero 2) hx hxc0, coeff_ofNat_zero, coeff_ofNat_one]
        field_simp [hxc0]; ring
      have hY_c1 : (y * (1 - 2 / x ^ 2)).coeff 1 =
          y.coeff 1 * (1 - 2 / x.coeff 0 ^ 2) + y.coeff 0 * (4 * x.coeff 1 / x.coeff 0 ^ 3) := by
        have h12_ge : (0 : WithTop ℤ) ≤ (1 - 2 / x ^ 2).orderTop :=
          orderTop_sub_ge_zero (by simp [HahnSeries.orderTop_one])
            (orderTop_div_ge_zero (orderTop_ofNat_ge_zero 2) (orderTop_pow_ge_zero hx 2) (by rw [hx2_c0]; exact pow_ne_zero 2 hxc0))
        rw [coeff_one_mul_nonneg hy h12_ge, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
            coeff_one_zero, coeff_one_one,
            coeff_zero_div_nonneg (orderTop_ofNat_ge_zero 2) (orderTop_pow_ge_zero hx 2) (by rw [hx2_c0]; exact pow_ne_zero 2 hxc0),
            coeff_one_div_nonneg (orderTop_ofNat_ge_zero 2) (orderTop_pow_ge_zero hx 2) (by rw [hx2_c0]; exact pow_ne_zero 2 hxc0),
            coeff_ofNat_zero, coeff_ofNat_one, hx2_c0, hx2_c1]
        field_simp [hxc0]; ring
      have hnsF : (curveE' BaseField).toAffine.Nonsingular (x + 3 + 2 / x) (y * (1 - 2 / x ^ 2)) := by
        rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, shortCurve_equation_iff]
        simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, one_mul]
        field_simp [hx0]; linear_combination (x ^ 2 - 2) ^ 2 * heq
      obtain ⟨_, h0F, htanF⟩ := finite_point_data hnsF hX_ge
      set v := (red2Fun 3 2 (.some x y h)).2
      simp only [isoFFun, dif_neg hx0]
      ext
      · simp only [red2Fun, if_pos hX_ge, dif_pos h0F, if_pos hx, dif_pos h0,
          dif_neg hxc0, WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hX_c0, hY_c0⟩
      · change (red2Fun (-6) 1 (.some (x + 3 + 2 / x) (y * (1 - 2 / x ^ 2)) _)).2 = v
        have h0eq := shortCurve_equation_iff.mp h0.1
        simp only [Int.cast_ofNat] at h0eq
        have hX1_eq : (x + 3 + 2 / x).coeff 1 = 2 * (y * (1 - 2 / x ^ 2)).coeff 0 * v := by
          rw [hX_c1, hY_c0, htan.1]; ring
        have hY1_eq : (y * (1 - 2 / x ^ 2)).coeff 1 =
            (3 * (x + 3 + 2 / x).coeff 0 ^ 2 + 2 * ((-6 : ℤ) : ℂ) * (x + 3 + 2 / x).coeff 0 + ((1 : ℤ) : ℂ)) * v := by
          rw [hY_c1, hX_c0, htan.1, htan.2]
          simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one]
          field_simp [hxc0]; linear_combination 8 * v * h0eq
        by_cases hY0 : (y * (1 - 2 / x ^ 2)).coeff 0 = 0
        · have hf'_ne : 3 * (x + 3 + 2 / x).coeff 0 ^ 2 + 2 * ((-6 : ℤ) : ℂ) * (x + 3 + 2 / x).coeff 0 + ((1 : ℤ) : ℂ) ≠ 0 :=
            shortCurve_f'_ne_of_y_zero (hY0 ▸ h0F)
          exact mul_left_cancel₀ hf'_ne (htanF.2.symm.trans hY1_eq)
        · exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hY0) (htanF.1.symm.trans hX1_eq)
  · obtain ⟨_, hyne, ⟨m, hm1, hkx, hky⟩, hz_ge1, _, _, _, _⟩ := infinite_point_data h hx
    set s := (1 : BaseField) / x
    have hsne : s ≠ 0 := div_ne_zero one_ne_zero hx0
    have hs_ge2 : ((2 : ℤ) : WithTop ℤ) ≤ s.orderTop := by
      have hd := orderTop_div (x := (1 : BaseField)) hx0
      rw [HahnSeries.orderTop_one, hkx] at hd
      change s.orderTop + _ = _ at hd
      rw [orderTop_eq_coe_order hsne, ← WithTop.coe_add] at hd
      have : s.order + -2 * m = 0 := WithTop.coe_injective hd
      rw [orderTop_eq_coe_order hsne]; exact WithTop.coe_le_coe.mpr (by omega)
    have hs_ge0 : (0 : WithTop ℤ) ≤ s.orderTop := le_trans (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 2)) hs_ge2
    have hX_neg : ¬((0 : WithTop ℤ) ≤ (x + 3 + 2 / x).orderTop) := by
      have h32_ge : (0 : WithTop ℤ) ≤ (3 + 2 / x).orderTop :=
        orderTop_add_ge_zero (orderTop_ofNat_ge_zero 3)
          (by rw [show (2 : BaseField) / x = 2 * s by simp [s]; ring]
              exact orderTop_mul_ge_zero (orderTop_ofNat_ge_zero 2) hs_ge0)
      rw [show x + 3 + 2 / x = x + (3 + 2 / x) by ring,
          HahnSeries.orderTop_add_eq_left (lt_of_lt_of_le (lt_of_not_ge hx) h32_ge)]
      exact hx
    have h1s_ge : (0 : WithTop ℤ) ≤ (1 + 3 * s + 2 * s ^ 2).orderTop :=
      orderTop_add_ge_zero (orderTop_add_ge_zero (by simp [HahnSeries.orderTop_one])
        (orderTop_mul_ge_zero (orderTop_ofNat_ge_zero 3) hs_ge0))
        (orderTop_mul_ge_zero (orderTop_ofNat_ge_zero 2) (orderTop_pow_ge_zero hs_ge0 2))
    have h2s_ge : (0 : WithTop ℤ) ≤ (1 - 2 * s ^ 2).orderTop :=
      orderTop_sub_ge_zero (by simp [HahnSeries.orderTop_one])
        (orderTop_mul_ge_zero (orderTop_ofNat_ge_zero 2) (orderTop_pow_ge_zero hs_ge0 2))
    have h1s_c0 : (1 + 3 * s + 2 * s ^ 2).coeff 0 = 1 := by
      have ha : ((2 : ℤ) : WithTop ℤ) ≤ (3 * s).orderTop := by
        rw [HahnSeries.orderTop_mul]
        calc ((2 : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) + ((2 : ℤ) : WithTop ℤ) := by
              rw [← WithTop.coe_add]; simp
          _ ≤ _ := add_le_add (orderTop_ofNat_ge_zero 3) hs_ge2
      have hb : ((2 : ℤ) : WithTop ℤ) ≤ (2 * s ^ 2).orderTop := by
        rw [HahnSeries.orderTop_mul, sq, HahnSeries.orderTop_mul]
        calc ((2 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) + (((2 : ℤ) : WithTop ℤ) + ((2 : ℤ) : WithTop ℤ)) := by
              simp only [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
          _ ≤ _ := add_le_add (orderTop_ofNat_ge_zero 2) (add_le_add hs_ge2 hs_ge2)
      simp only [HahnSeries.coeff_add, coeff_one_zero,
        HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2)) ha),
        HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2)) hb),
        add_zero]
    have h2s_c0 : (1 - 2 * s ^ 2).coeff 0 = 1 := by
      have hb : ((2 : ℤ) : WithTop ℤ) ≤ (2 * s ^ 2).orderTop := by
        rw [HahnSeries.orderTop_mul, sq, HahnSeries.orderTop_mul]
        calc ((2 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) + (((2 : ℤ) : WithTop ℤ) + ((2 : ℤ) : WithTop ℤ)) := by
              simp only [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
          _ ≤ _ := add_le_add (orderTop_ofNat_ge_zero 2) (add_le_add hs_ge2 hs_ge2)
      simp only [HahnSeries.coeff_sub, coeff_one_zero,
        HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2)) hb),
        sub_zero]
    have h2s_ne : 1 - 2 * s ^ 2 ≠ 0 := fun h0 => by rw [h0] at h2s_c0; simp at h2s_c0
    have hZ_eq : -(x + 3 + 2 / x) / (y * (1 - 2 / x ^ 2)) =
        (-x / y) * ((1 + 3 * s + 2 * s ^ 2) / (1 - 2 * s ^ 2)) := by
      have h2s_ne' : 1 - 2 * (1 / x) ^ 2 ≠ 0 := h2s_ne
      simp only [s]; field_simp [hx0, hyne, h2s_ne']
    have hz_ge0 : (0 : WithTop ℤ) ≤ (-x / y).orderTop := le_trans (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 1)) hz_ge1
    have hz_c0 : (-x / y).coeff 0 = 0 := (infinite_point_data h hx).2.2.2.2.2.1
    simp only [isoFFun, dif_neg hx0, red2Fun, if_neg hX_neg, if_neg hx]
    congr 1
    rw [hZ_eq, coeff_one_mul_nonneg hz_ge0 (orderTop_div_ge_zero h1s_ge h2s_ge (by rw [h2s_c0]; norm_num)),
        hz_c0, coeff_zero_div_nonneg h1s_ge h2s_ge (by rw [h2s_c0]; norm_num), h1s_c0, h2s_c0]
    ring

private lemma red2Fun_isoGFun (Q : E'Point BaseField) :
    red2Fun 3 2 (isoGFun Q) = (isoGFun (red2Fun (-6) 1 Q).1, 2 * (red2Fun (-6) 1 Q).2) := by
  open scoped Classical in
  rcases Q with _ | ⟨X, Y, h⟩
  · change red2Fun 3 2 (isoGFun 0) = (isoGFun (red2Fun (-6) 1 0).1, 2 * (red2Fun (-6) 1 0).2)
    simp [isoGFun, red2Fun]
  by_cases hX0 : X = 0
  · have hY0 : Y = 0 := by have := shortCurve_equation_iff.mp h.1; rw [hX0] at this; simp at this; exact this
    have hXge : (0 : WithTop ℤ) ≤ X.orderTop := by rw [hX0, HahnSeries.orderTop_zero]; exact le_top
    obtain ⟨_, h0, _⟩ := finite_point_data h hXge
    have h00 : (shortCurve (-6) 1 ℂ).toAffine.Nonsingular 0 0 := by simpa [hX0, hY0] using h0
    simp only [isoGFun, red2Fun, hX0, hY0, HahnSeries.coeff_zero, dif_pos h00]
    simp
  by_cases hX : (0 : WithTop ℤ) ≤ X.orderTop
  · obtain ⟨hY, h0, htan⟩ := finite_point_data h hX
    have heq := shortCurve_equation_iff.mp h.1
    simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, one_mul] at heq
    by_cases hXc0 : X.coeff 0 = 0
    · have hYc0 : Y.coeff 0 = 0 := by
        have h0eq := shortCurve_equation_iff.mp h0.1
        rw [hXc0] at h0eq; simp at h0eq; exact h0eq
      have hX_ge1 : (1 : WithTop ℤ) ≤ X.orderTop := orderTop_ge_one_of_coeff_zero hX hXc0
      have hx_neg : ¬((0 : WithTop ℤ) ≤ ((X - 6 + 1 / X) / 4).orderTop) := by
        have h1X_lt : (1 / X).orderTop < 0 := by
          have hd := orderTop_div (x := (1 : BaseField)) hX0
          rw [HahnSeries.orderTop_one] at hd
          have h1Xne : (1 : BaseField) / X ≠ 0 := div_ne_zero one_ne_zero hX0
          rw [orderTop_eq_coe_order h1Xne, orderTop_eq_coe_order hX0, ← WithTop.coe_add] at hd
          rw [orderTop_eq_coe_order hX0] at hX_ge1
          have hkX1 : 1 ≤ X.order := WithTop.coe_le_coe.mp hX_ge1
          have hsum : (1 / X).order + X.order = 0 := WithTop.coe_injective hd
          rw [orderTop_eq_coe_order h1Xne]
          exact WithTop.coe_lt_coe.mpr (by omega)
        have hX6_ge : (0 : WithTop ℤ) ≤ (X - 6).orderTop :=
          orderTop_sub_ge_zero hX (orderTop_ofNat_ge_zero 6)
        have hnum_lt : (X - 6 + 1 / X).orderTop < 0 := by
          rw [add_comm (X - 6), HahnSeries.orderTop_add_eq_left (lt_of_lt_of_le h1X_lt hX6_ge)]
          exact h1X_lt
        have h4o : ((4 : BaseField).orderTop) = 0 :=
          orderTop_eq_zero_of_coeff_zero (orderTop_ofNat_ge_zero 4) (by rw [coeff_ofNat_zero]; norm_num)
        have hd := orderTop_div (x := X - 6 + 1 / X) (by norm_num : (4 : BaseField) ≠ 0)
        rw [h4o, add_zero] at hd
        rw [hd]; exact not_le_of_gt hnum_lt
      have hZ_eq : -((X - 6 + 1 / X) / 4) / (Y * (1 - 1 / X ^ 2) / 8) = -2 * Y / (X ^ 2 - 1) := by
        have hYne : Y ≠ 0 := by
          intro hY_eq0
          rw [hY_eq0, zero_pow two_ne_zero] at heq
          have h0' : X ^ 2 - 6 * X + 1 = 0 := by
            have : X * (X ^ 2 - 6 * X + 1) = 0 := by linear_combination -heq
            exact (mul_eq_zero.mp this).resolve_left hX0
          have hc := congrArg (fun z : BaseField => z.coeff 0) h0'
          rw [HahnSeries.coeff_add, HahnSeries.coeff_sub, sq, coeff_zero_mul_nonneg hX hX,
              coeff_zero_mul_nonneg (orderTop_ofNat_ge_zero 6) hX, coeff_ofNat_zero,
              coeff_one_zero, hXc0, HahnSeries.coeff_zero] at hc
          norm_num at hc
        have hX2ne : X ^ 2 - 1 ≠ 0 := by
          intro h0'
          have hc := congrArg (fun z : BaseField => z.coeff 0) h0'
          rw [HahnSeries.coeff_sub, sq, coeff_zero_mul_nonneg hX hX, coeff_one_zero,
              hXc0, HahnSeries.coeff_zero] at hc
          norm_num at hc
        field_simp [hX0, hYne, hX2ne]
        linear_combination 8 * heq
      have hden_ge : (0 : WithTop ℤ) ≤ (X ^ 2 - 1).orderTop :=
        orderTop_sub_ge_zero (orderTop_pow_ge_zero hX 2) (by simp [HahnSeries.orderTop_one])
      have hden_c0 : (X ^ 2 - 1).coeff 0 = -1 := by
        rw [HahnSeries.coeff_sub, sq, coeff_zero_mul_nonneg hX hX, hXc0, coeff_one_zero]; norm_num
      have hZ_c1 : (-2 * Y / (X ^ 2 - 1)).coeff 1 = 2 * Y.coeff 1 := by
        have hm2_ge : (0 : WithTop ℤ) ≤ ((-2 : BaseField).orderTop) := by
          simpa [HahnSeries.orderTop_neg] using orderTop_ofNat_ge_zero 2
        have h2Y_ge : (0 : WithTop ℤ) ≤ (-2 * Y).orderTop := orderTop_mul_ge_zero hm2_ge hY
        have hm2_c0 : ((-2 : BaseField).coeff 0) = -2 := by
          rw [HahnSeries.coeff_neg, coeff_ofNat_zero]
        have hm2_c1 : ((-2 : BaseField).coeff 1) = 0 := by
          rw [HahnSeries.coeff_neg, coeff_ofNat_one 2, neg_zero]
        rw [coeff_one_div_nonneg h2Y_ge hden_ge (by rw [hden_c0]; norm_num),
            coeff_zero_mul_nonneg hm2_ge hY, coeff_one_mul_nonneg hm2_ge hY,
            hm2_c0, hm2_c1, hYc0, hden_c0]
        ring
      simp only [isoGFun, dif_neg hX0, red2Fun, if_neg hx_neg, if_pos hX, dif_pos h0,
        if_neg (not_not.mpr hYc0)]
      ext
      · simp [hXc0]
      · simp only [hXc0, hZ_eq, hZ_c1]; norm_num
    · have hx'_ge : (0 : WithTop ℤ) ≤ ((X - 6 + 1 / X) / 4).orderTop :=
        orderTop_div_ge_zero (orderTop_add_ge_zero (orderTop_sub_ge_zero hX (orderTop_ofNat_ge_zero 6))
          (orderTop_div_ge_zero (by simp [HahnSeries.orderTop_one]) hX hXc0))
          (orderTop_ofNat_ge_zero 4) (by rw [coeff_ofNat_zero]; norm_num)
      have hx'_c0 : ((X - 6 + 1 / X) / 4).coeff 0 = (X.coeff 0 - 6 + 1 / X.coeff 0) / 4 := by
        rw [coeff_zero_div_nonneg (orderTop_add_ge_zero (orderTop_sub_ge_zero hX (orderTop_ofNat_ge_zero 6))
          (orderTop_div_ge_zero (by simp [HahnSeries.orderTop_one]) hX hXc0))
          (orderTop_ofNat_ge_zero 4) (by rw [coeff_ofNat_zero]; norm_num)]
        rw [HahnSeries.coeff_add, HahnSeries.coeff_sub, coeff_ofNat_zero, coeff_ofNat_zero,
            coeff_zero_div_nonneg (by simp [HahnSeries.orderTop_one]) hX hXc0, coeff_one_zero]
      have hX2_c0 : (X ^ 2).coeff 0 = X.coeff 0 ^ 2 := by rw [sq, coeff_zero_mul_nonneg hX hX, sq]
      have hX2_c1 : (X ^ 2).coeff 1 = 2 * X.coeff 0 * X.coeff 1 := by
        rw [sq, coeff_one_mul_nonneg hX hX]; ring
      have h1X2_ge : (0 : WithTop ℤ) ≤ (1 - 1 / X ^ 2).orderTop :=
        orderTop_sub_ge_zero (by simp [HahnSeries.orderTop_one])
          (orderTop_div_ge_zero (by simp [HahnSeries.orderTop_one]) (orderTop_pow_ge_zero hX 2) (by rw [hX2_c0]; exact pow_ne_zero 2 hXc0))
      have hy'_c0 : (Y * (1 - 1 / X ^ 2) / 8).coeff 0 = Y.coeff 0 * (1 - 1 / X.coeff 0 ^ 2) / 8 := by
        rw [coeff_zero_div_nonneg (orderTop_mul_ge_zero hY h1X2_ge) (orderTop_ofNat_ge_zero 8) (by rw [coeff_ofNat_zero]; norm_num),
            coeff_zero_mul_nonneg hY h1X2_ge, HahnSeries.coeff_sub, coeff_one_zero,
            coeff_zero_div_nonneg (by simp [HahnSeries.orderTop_one]) (orderTop_pow_ge_zero hX 2) (by rw [hX2_c0]; exact pow_ne_zero 2 hXc0),
            coeff_one_zero, hX2_c0, coeff_ofNat_zero]
      have hx'_c1 : ((X - 6 + 1 / X) / 4).coeff 1 = X.coeff 1 * (1 - 1 / X.coeff 0 ^ 2) / 4 := by
        rw [coeff_one_div_nonneg (orderTop_add_ge_zero (orderTop_sub_ge_zero hX (orderTop_ofNat_ge_zero 6))
          (orderTop_div_ge_zero (by simp [HahnSeries.orderTop_one]) hX hXc0))
          (orderTop_ofNat_ge_zero 4) (by rw [coeff_ofNat_zero]; norm_num)]
        rw [HahnSeries.coeff_add, HahnSeries.coeff_sub, coeff_ofNat_zero, coeff_ofNat_one,
            coeff_ofNat_one, coeff_one_div_nonneg (by simp [HahnSeries.orderTop_one]) hX hXc0,
            coeff_one_zero, coeff_one_one]
        field_simp [hXc0]; ring
      have hy'_c1 : (Y * (1 - 1 / X ^ 2) / 8).coeff 1 =
          (Y.coeff 1 * (1 - 1 / X.coeff 0 ^ 2) + Y.coeff 0 * (2 * X.coeff 1 / X.coeff 0 ^ 3)) / 8 := by
        rw [coeff_one_div_nonneg (orderTop_mul_ge_zero hY h1X2_ge) (orderTop_ofNat_ge_zero 8) (by rw [coeff_ofNat_zero]; norm_num),
            coeff_one_mul_nonneg hY h1X2_ge, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
            coeff_one_zero, coeff_one_one,
            coeff_zero_div_nonneg (by simp [HahnSeries.orderTop_one]) (orderTop_pow_ge_zero hX 2) (by rw [hX2_c0]; exact pow_ne_zero 2 hXc0),
            coeff_one_div_nonneg (by simp [HahnSeries.orderTop_one]) (orderTop_pow_ge_zero hX 2) (by rw [hX2_c0]; exact pow_ne_zero 2 hXc0),
            coeff_one_zero, coeff_one_one, coeff_ofNat_zero, coeff_ofNat_one, hX2_c0, hX2_c1]
        field_simp [hXc0]; ring
      have hnsG : (curveE BaseField).toAffine.Nonsingular ((X - 6 + 1 / X) / 4) (Y * (1 - 1 / X ^ 2) / 8) := by
        rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, shortCurve_equation_iff]
        simp only [Int.cast_ofNat]
        field_simp [hX0]; linear_combination 64 * (X ^ 2 - 1) ^ 2 * heq
      obtain ⟨_, h0G, htanG⟩ := finite_point_data hnsG hx'_ge
      set w := (red2Fun (-6) 1 (.some X Y h)).2
      simp only [isoGFun, dif_neg hX0]
      ext
      · simp only [red2Fun, if_pos hx'_ge, dif_pos h0G, if_pos hX, dif_pos h0,
          dif_neg hXc0, WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hx'_c0, hy'_c0⟩
      · change (red2Fun 3 2 (.some ((X - 6 + 1 / X) / 4) (Y * (1 - 1 / X ^ 2) / 8) _)).2 = 2 * w
        have h0eq := shortCurve_equation_iff.mp h0.1
        simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, one_mul] at h0eq
        have hx1_eq : ((X - 6 + 1 / X) / 4).coeff 1 = 2 * (Y * (1 - 1 / X ^ 2) / 8).coeff 0 * (2 * w) := by
          rw [hx'_c1, hy'_c0, htan.1]; ring
        have hy1_eq : (Y * (1 - 1 / X ^ 2) / 8).coeff 1 =
            (3 * ((X - 6 + 1 / X) / 4).coeff 0 ^ 2 + 2 * ((3 : ℤ) : ℂ) * ((X - 6 + 1 / X) / 4).coeff 0 + ((2 : ℤ) : ℂ)) * (2 * w) := by
          rw [hy'_c1, hx'_c0, htan.1, htan.2]
          simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one]
          field_simp [hXc0]; linear_combination 64 * w * h0eq
        by_cases hy0 : (Y * (1 - 1 / X ^ 2) / 8).coeff 0 = 0
        · have hf'_ne : 3 * ((X - 6 + 1 / X) / 4).coeff 0 ^ 2 + 2 * ((3 : ℤ) : ℂ) * ((X - 6 + 1 / X) / 4).coeff 0 + ((2 : ℤ) : ℂ) ≠ 0 :=
            shortCurve_f'_ne_of_y_zero (hy0 ▸ h0G)
          exact mul_left_cancel₀ hf'_ne (htanG.2.symm.trans hy1_eq)
        · exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hy0) (htanG.1.symm.trans hx1_eq)
  · obtain ⟨_, hYne, ⟨m, hm1, hkX, hkY⟩, hz_ge1, _, _, _, _⟩ := infinite_point_data h hX
    set s := (1 : BaseField) / X
    have hsne : s ≠ 0 := div_ne_zero one_ne_zero hX0
    have hs_ge2 : ((2 : ℤ) : WithTop ℤ) ≤ s.orderTop := by
      have hd := orderTop_div (x := (1 : BaseField)) hX0
      rw [HahnSeries.orderTop_one, hkX] at hd
      change s.orderTop + _ = _ at hd
      rw [orderTop_eq_coe_order hsne, ← WithTop.coe_add] at hd
      have : s.order + -2 * m = 0 := WithTop.coe_injective hd
      rw [orderTop_eq_coe_order hsne]; exact WithTop.coe_le_coe.mpr (by omega)
    have hs_ge0 : (0 : WithTop ℤ) ≤ s.orderTop := le_trans (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 2)) hs_ge2
    have hx'_neg : ¬((0 : WithTop ℤ) ≤ ((X - 6 + 1 / X) / 4).orderTop) := by
      have h61_ge : (0 : WithTop ℤ) ≤ (-6 + s).orderTop :=
        orderTop_add_ge_zero (by simpa [HahnSeries.orderTop_neg] using orderTop_ofNat_ge_zero 6) hs_ge0
      have hnum_lt : (X - 6 + 1 / X).orderTop < 0 := by
        rw [show X - 6 + 1 / X = X + (-6 + s) by simp [s]; ring,
            HahnSeries.orderTop_add_eq_left (lt_of_lt_of_le (lt_of_not_ge hX) h61_ge)]
        exact lt_of_not_ge hX
      have h4o : ((4 : BaseField).orderTop) = 0 :=
        orderTop_eq_zero_of_coeff_zero (orderTop_ofNat_ge_zero 4) (by rw [coeff_ofNat_zero]; norm_num)
      have hd := orderTop_div (x := X - 6 + 1 / X) (by norm_num : (4 : BaseField) ≠ 0)
      rw [h4o, add_zero] at hd
      rw [hd]; exact not_le_of_gt hnum_lt
    have h1s_ge : (0 : WithTop ℤ) ≤ (1 - 6 * s + s ^ 2).orderTop :=
      orderTop_add_ge_zero (orderTop_sub_ge_zero (by simp [HahnSeries.orderTop_one])
        (orderTop_mul_ge_zero (orderTop_ofNat_ge_zero 6) hs_ge0))
        (orderTop_pow_ge_zero hs_ge0 2)
    have h2s_ge : (0 : WithTop ℤ) ≤ (1 - s ^ 2).orderTop :=
      orderTop_sub_ge_zero (by simp [HahnSeries.orderTop_one]) (orderTop_pow_ge_zero hs_ge0 2)
    have h1s_c0 : (1 - 6 * s + s ^ 2).coeff 0 = 1 := by
      have ha : ((2 : ℤ) : WithTop ℤ) ≤ (6 * s).orderTop := by
        rw [HahnSeries.orderTop_mul]
        calc ((2 : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) + ((2 : ℤ) : WithTop ℤ) := by
              rw [← WithTop.coe_add]; simp
          _ ≤ _ := add_le_add (orderTop_ofNat_ge_zero 6) hs_ge2
      have hb : ((2 : ℤ) : WithTop ℤ) ≤ (s ^ 2).orderTop := by
        rw [sq, HahnSeries.orderTop_mul]
        calc ((2 : ℤ) : WithTop ℤ) ≤ ((2 : ℤ) : WithTop ℤ) + ((2 : ℤ) : WithTop ℤ) := by
              rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
          _ ≤ _ := add_le_add hs_ge2 hs_ge2
      simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub, coeff_one_zero,
        HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2)) ha),
        HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2)) hb),
        sub_zero, add_zero]
    have h2s_c0 : (1 - s ^ 2).coeff 0 = 1 := by
      have hb : ((2 : ℤ) : WithTop ℤ) ≤ (s ^ 2).orderTop := by
        rw [sq, HahnSeries.orderTop_mul]
        calc ((2 : ℤ) : WithTop ℤ) ≤ ((2 : ℤ) : WithTop ℤ) + ((2 : ℤ) : WithTop ℤ) := by
              rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
          _ ≤ _ := add_le_add hs_ge2 hs_ge2
      simp only [HahnSeries.coeff_sub, coeff_one_zero,
        HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2)) hb),
        sub_zero]
    have h2s_ne : 1 - s ^ 2 ≠ 0 := fun h0 => by rw [h0] at h2s_c0; simp at h2s_c0
    have hZ_eq : -((X - 6 + 1 / X) / 4) / (Y * (1 - 1 / X ^ 2) / 8) =
        2 * ((-X / Y) * ((1 - 6 * s + s ^ 2) / (1 - s ^ 2))) := by
      have h2s_ne' : 1 - (1 / X) ^ 2 ≠ 0 := h2s_ne
      simp only [s]; field_simp [hX0, hYne, h2s_ne']; ring
    have hz_ge0 : (0 : WithTop ℤ) ≤ (-X / Y).orderTop := le_trans (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 1)) hz_ge1
    have hz_c0 : (-X / Y).coeff 0 = 0 := (infinite_point_data h hX).2.2.2.2.2.1
    simp only [isoGFun, dif_neg hX0, red2Fun, if_neg hx'_neg, if_neg hX]
    congr 1
    rw [hZ_eq]
    have h2c : ∀ z : BaseField, (2 * z).coeff 1 = 2 * z.coeff 1 := fun z => by
      rw [two_mul, HahnSeries.coeff_add, two_mul]
    rw [h2c, coeff_one_mul_nonneg hz_ge0 (orderTop_div_ge_zero h1s_ge h2s_ge (by rw [h2s_c0]; norm_num)),
        hz_c0, coeff_zero_div_nonneg h1s_ge h2s_ge (by rw [h2s_c0]; norm_num), h1s_c0, h2s_c0]
    ring

open scoped Classical in
lemma part5 :
    (∀ (P : EPoint BaseField),
      (curveE BaseDVR).toProjective.Equation (projLift 3 2 P) ∧
      IsPrimitiveTriple (PowerSeries.constantCoeff (R := ℂ)) (projLift 3 2 P) ∧
      (⟦HahnSeries.ofPowerSeries ℤ ℂ ∘ projLift 3 2 P⟧ :
        WeierstrassCurve.Projective.PointClass BaseField) = P.toProjective.point ∧
      modU2 ∘ projLift 3 2 P = dualProj 3 2 (red2Fun 3 2 P)) ∧
    (∀ (Q : E'Point BaseField),
      (curveE' BaseDVR).toProjective.Equation (projLift (-6) 1 Q) ∧
      IsPrimitiveTriple (PowerSeries.constantCoeff (R := ℂ)) (projLift (-6) 1 Q) ∧
      (⟦HahnSeries.ofPowerSeries ℤ ℂ ∘ projLift (-6) 1 Q⟧ :
        WeierstrassCurve.Projective.PointClass BaseField) = Q.toProjective.point ∧
      modU2 ∘ projLift (-6) 1 Q = dualProj (-6) 1 (red2Fun (-6) 1 Q)) ∧
    (∀ (x : EPoint ℂ × ℂ),
      (curveE (DualNumber ℂ)).toProjective.Equation (dualProj 3 2 x) ∧
      IsPrimitiveTriple (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom (dualProj 3 2 x)) ∧
    (∀ (P : Fin 3 → DualNumber ℂ),
      (curveE (DualNumber ℂ)).toProjective.Equation P →
      IsPrimitiveTriple (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom P →
      ∃! x : EPoint ℂ × ℂ,
        (⟦P⟧ : WeierstrassCurve.Projective.PointClass (DualNumber ℂ)) = ⟦dualProj 3 2 x⟧) ∧
    (∀ (x : E'Point ℂ × ℂ),
      (curveE' (DualNumber ℂ)).toProjective.Equation (dualProj (-6) 1 x) ∧
      IsPrimitiveTriple (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom (dualProj (-6) 1 x)) ∧
    (∀ (P : Fin 3 → DualNumber ℂ),
      (curveE' (DualNumber ℂ)).toProjective.Equation P →
      IsPrimitiveTriple (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom P →
      ∃! x : E'Point ℂ × ℂ,
        (⟦P⟧ : WeierstrassCurve.Projective.PointClass (DualNumber ℂ)) = ⟦dualProj (-6) 1 x⟧) ∧
    red2Fun 3 2 0 = 0 ∧
    (∀ P Q : EPoint BaseField, red2Fun 3 2 (P + Q) = red2Fun 3 2 P + red2Fun 3 2 Q) ∧
    red2Fun (-6) 1 0 = 0 ∧
    (∀ P Q : E'Point BaseField, red2Fun (-6) 1 (P + Q) = red2Fun (-6) 1 P + red2Fun (-6) 1 Q) ∧
    (∀ P : EPoint BaseField,
      red2Fun 3 2 (mapShortPoint 3 2 sigmaL.toRingHom P) =
        ((red2Fun 3 2 P).1, -(red2Fun 3 2 P).2)) ∧
    (∀ Q : E'Point BaseField,
      red2Fun (-6) 1 (mapShortPoint (-6) 1 sigmaL.toRingHom Q) =
        ((red2Fun (-6) 1 Q).1, -(red2Fun (-6) 1 Q).2)) ∧
    (∀ P : EPoint BaseField,
      red2Fun (-6) 1 (isoFFun P) = (isoFFun (red2Fun 3 2 P).1, (red2Fun 3 2 P).2)) ∧
    (∀ Q : E'Point BaseField,
      red2Fun 3 2 (isoGFun Q) = (isoGFun (red2Fun (-6) 1 Q).1, 2 * (red2Fun (-6) 1 Q).2)) :=
  ⟨projLift_properties 3 2, projLift_properties (-6) 1, dualProj_eq_and_prim 3 2,
   dualProj_bijection 3 2, dualProj_eq_and_prim (-6) 1, dualProj_bijection (-6) 1,
   rfl, red2Fun_add 3 2, rfl, red2Fun_add (-6) 1, red2Fun_sigmaL 3 2, red2Fun_sigmaL (-6) 1,
   red2Fun_isoFFun, red2Fun_isoGFun⟩

/-! ## Part 6: Surjectivity of Neron Special-Fiber Reduction A(K) ->> A_cal_s(C) and A^t(K) ->> (A_cal^t)_s(C) -/

/-- Recursive square-root coefficients of a power series `f` with `coeff 0 f = 1`. -/
private def psSqrtCoeff (f : BaseDVR) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
    (PowerSeries.coeff (n + 1) f -
      ∑ k : Fin n, psSqrtCoeff f (k.1 + 1) * psSqrtCoeff f (n - k.1)) / 2
termination_by n => n

private lemma psSqrt_sq (f : BaseDVR) (hf : PowerSeries.coeff 0 f = 1) :
    PowerSeries.mk (psSqrtCoeff f) ^ 2 = f ∧ PowerSeries.coeff 0 (PowerSeries.mk (psSqrtCoeff f)) = 1 := by
  refine ⟨?_, by rw [PowerSeries.coeff_mk, psSqrtCoeff]⟩
  ext n
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_mk, psSqrtCoeff, hf]
  | succ m =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, Nat.sub_zero, PowerSeries.coeff_mk]
    have hsum : ∑ k ∈ Finset.range m, psSqrtCoeff f (k + 1) * psSqrtCoeff f (m + 1 - (k + 1)) =
        ∑ k : Fin m, psSqrtCoeff f (k.1 + 1) * psSqrtCoeff f (m - k.1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => psSqrtCoeff f (k + 1) * psSqrtCoeff f (m - k))]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Nat.succ_sub_succ_eq_sub]
    rw [hsum]
    conv_lhs => rw [psSqrtCoeff]
    conv_lhs => arg 1; arg 2; rw [psSqrtCoeff]
    conv_lhs => arg 2; arg 1; rw [psSqrtCoeff]
    ring

/-- Construct an odd formal-group point on `shortCurve a2 a4 BaseField` with given tangent `v : C`. -/
private lemma exists_odd_formal_point (a₂ a₄ : ℤ) [(shortCurve a₂ a₄ ℂ).IsElliptic]
    [(shortCurve a₂ a₄ BaseField).IsElliptic] (v : ℂ) :
    ∃ P : (shortCurve a₂ a₄ BaseField).toAffine.Point,
      mapShortPoint a₂ a₄ sigmaL.toRingHom P = -P ∧
      red2Fun a₂ a₄ P = (0, v) := by
  open scoped Classical in
  by_cases hv : v = 0
  · refine ⟨0, by simp [mapShortPoint], by simp [red2Fun, hv]⟩
  let f : BaseDVR := 1 + PowerSeries.C ((a₂ : ℂ) * v ^ 2) * PowerSeries.X +
      PowerSeries.C ((a₄ : ℂ) * v ^ 4) * PowerSeries.X ^ 2
  have hf0 : PowerSeries.coeff 0 f = 1 := by
    simp [f, PowerSeries.coeff_zero_eq_constantCoeff]
  obtain ⟨hsq, hs0⟩ := psSqrt_sq f hf0
  let s : BaseDVR := embedR (PowerSeries.mk (psSqrtCoeff f))
  have hs_sq : s ^ 2 = embedR f := by rw [← map_pow, hsq]
  have hs_even : sigmaR s = s := (sigmaR_fixed_iff s).mpr ⟨_, rfl⟩
  have hs_c0 : PowerSeries.coeff 0 s = 1 := by
    simpa [s] using (coeff_embedR_even (PowerSeries.mk (psSqrtCoeff f)) 0).trans hs0
  let sL : BaseField := HahnSeries.ofPowerSeries ℤ ℂ s
  have hsL_even : sigmaL sL = sL := by rw [← ofPowerSeries_sigmaR, hs_even]
  have hsL_c0 : sL.coeff 0 = 1 := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, LaurentSeries.coeff_coe_powerSeries, hs_c0]
  have hsL_ge : (0 : WithTop ℤ) ≤ sL.orderTop := orderTop_ofPowerSeries_ge_zero s
  have hsL_ne : sL ≠ 0 := fun h0 => by rw [h0] at hsL_c0; simp at hsL_c0
  let x : BaseField := HahnSeries.single (-2) (v⁻¹ ^ 2)
  let y : BaseField := HahnSeries.single (-3) (-(v⁻¹ ^ 3)) * sL
  have hx_even : sigmaL x = x := by
    ext n
    change (-1 : ℂ) ^ n * (HahnSeries.single (-2 : ℤ) (v⁻¹ ^ 2)).coeff n = x.coeff n
    by_cases hn : n = -2
    · subst hn; simp [x]
    · simp [x, hn]
  have hy_odd : sigmaL y = -y := by
    have hsing : sigmaL (HahnSeries.single (-3 : ℤ) (-(v⁻¹ ^ 3))) =
        -(HahnSeries.single (-3 : ℤ) (-(v⁻¹ ^ 3))) := by
      ext n
      change (-1 : ℂ) ^ n * (HahnSeries.single (-3 : ℤ) (-(v⁻¹ ^ 3))).coeff n =
        (-(HahnSeries.single (-3 : ℤ) (-(v⁻¹ ^ 3)))).coeff n
      by_cases hn : n = -3
      · subst hn; simp; norm_num
      · simp [hn]
    change sigmaL (HahnSeries.single (-3 : ℤ) (-(v⁻¹ ^ 3)) * sL) = -y
    rw [map_mul, hsing, hsL_even]; simp only [y]; ring
  have hf_emb : HahnSeries.ofPowerSeries ℤ ℂ (embedR f) =
      1 + HahnSeries.single 2 ((a₂ : ℂ) * v ^ 2) + HahnSeries.single 4 ((a₄ : ℂ) * v ^ 4) := by
    have hemX : embedR PowerSeries.X = PowerSeries.X ^ 2 := by
      rw [embedR_apply]
      exact PowerSeries.subst_X (PowerSeries.HasSubst.X_pow (R := ℂ) two_ne_zero)
    have hX2 : HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.X ^ 2 : BaseDVR) = HahnSeries.single 2 1 := by
      ext n; rcases lt_or_ge n 0 with hlt | hge
      · rw [ofPowerSeries_coeff_of_lt_zero _ hlt, HahnSeries.coeff_single_of_ne (by omega)]
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hge
        rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_X_pow]
        by_cases hk : k = 2
        · subst hk; simp [HahnSeries.coeff_single_same]
        · rw [if_neg hk, HahnSeries.coeff_single_of_ne (by omega)]
    have hX4 : HahnSeries.ofPowerSeries ℤ ℂ ((PowerSeries.X ^ 2 : BaseDVR) ^ 2) = HahnSeries.single 4 1 := by
      rw [map_pow, hX2, sq, HahnSeries.single_mul_single]; norm_num
    have hCc : ∀ c : ℂ, embedR (PowerSeries.C c) = PowerSeries.C c := fun c =>
      (PowerSeries.substAlgHom (PowerSeries.HasSubst.X_pow (R := ℂ) two_ne_zero)).commutes c
    have hC0 : ∀ c : ℂ, HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c) = HahnSeries.single 0 c := fun c => by
      ext n
      rcases lt_or_ge n 0 with hlt | hge
      · rw [ofPowerSeries_coeff_of_lt_zero _ hlt, HahnSeries.coeff_single_of_ne (by omega)]
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hge
        rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_C, HahnSeries.coeff_single]
        by_cases hk : k = 0 <;> simp [hk]
    have h1 : embedR f = 1 + PowerSeries.C ((a₂ : ℂ) * v ^ 2) * PowerSeries.X ^ 2 +
        PowerSeries.C ((a₄ : ℂ) * v ^ 4) * (PowerSeries.X ^ 2) ^ 2 := by
      dsimp only [f]
      rw [embedR.map_add, embedR.map_add, embedR.map_one, embedR.map_mul, embedR.map_mul,
          embedR.map_pow, hemX, hCc, hCc]
    rw [h1, (HahnSeries.ofPowerSeries ℤ ℂ).map_add, (HahnSeries.ofPowerSeries ℤ ℂ).map_add,
        (HahnSeries.ofPowerSeries ℤ ℂ).map_one, (HahnSeries.ofPowerSeries ℤ ℂ).map_mul,
        (HahnSeries.ofPowerSeries ℤ ℂ).map_mul, hC0, hC0, hX2, hX4,
        HahnSeries.single_mul_single, HahnSeries.single_mul_single]
    simp
  have heq : y ^ 2 = x ^ 3 + (a₂ : BaseField) * x ^ 2 + (a₄ : BaseField) * x := by
    have hsL_sq : sL ^ 2 = HahnSeries.ofPowerSeries ℤ ℂ (embedR f) := by
      simp only [sL, ← map_pow, hs_sq]
    have hy2 : y ^ 2 = HahnSeries.single (-6) (v⁻¹ ^ 6) * sL ^ 2 := by
      have h1 : y ^ 2 = (HahnSeries.single (-3 : ℤ) (-(v⁻¹ ^ 3)) * HahnSeries.single (-3 : ℤ) (-(v⁻¹ ^ 3))) * sL ^ 2 := by
        simp only [y]; ring
      rw [h1, HahnSeries.single_mul_single]
      congr 1; congr 1; · norm_num; · ring
    have hx3 : x ^ 3 = HahnSeries.single (-6) (v⁻¹ ^ 6) := by
      have h1 : x ^ 3 = (HahnSeries.single (-2 : ℤ) (v⁻¹ ^ 2) * HahnSeries.single (-2 : ℤ) (v⁻¹ ^ 2)) *
          HahnSeries.single (-2 : ℤ) (v⁻¹ ^ 2) := by simp only [x]; ring
      rw [h1, HahnSeries.single_mul_single, HahnSeries.single_mul_single]
      congr 1; · norm_num; · ring
    have hint : ∀ a : ℤ, (a : BaseField) = HahnSeries.single 0 (a : ℂ) := fun a => by
      have h1 : (a : BaseField) = HahnSeries.C (a : ℂ) := by simp
      rw [h1, HahnSeries.C_apply]
    have hx2 : (a₂ : BaseField) * x ^ 2 = HahnSeries.single (-4) ((a₂ : ℂ) * v⁻¹ ^ 4) := by
      have h1 : (a₂ : BaseField) * x ^ 2 = HahnSeries.single 0 (a₂ : ℂ) *
          (HahnSeries.single (-2 : ℤ) (v⁻¹ ^ 2) * HahnSeries.single (-2 : ℤ) (v⁻¹ ^ 2)) := by
        rw [← hint]; simp only [x]; ring
      rw [h1, HahnSeries.single_mul_single, HahnSeries.single_mul_single]
      have h_idx : (0 : ℤ) + (-2 + -2) = -4 := by norm_num
      have h_val : (a₂ : ℂ) * (v⁻¹ ^ 2 * v⁻¹ ^ 2) = (a₂ : ℂ) * v⁻¹ ^ 4 := by ring
      rw [h_idx, h_val]
    have hx1 : (a₄ : BaseField) * x = HahnSeries.single (-2) ((a₄ : ℂ) * v⁻¹ ^ 2) := by
      rw [hint a₄]; simp only [x, HahnSeries.single_mul_single, zero_add]
    rw [hy2, hsL_sq, hf_emb, mul_add, mul_add, mul_one, HahnSeries.single_mul_single,
        HahnSeries.single_mul_single, hx3, hx2, hx1]
    congr 1
    · congr 1
      congr 1; · norm_num; · field_simp [hv]
    · congr 1; · norm_num; · field_simp [hv]
  have hns : (shortCurve a₂ a₄ BaseField).toAffine.Nonsingular x y :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp (shortCurve_equation_iff.mpr heq)
  refine ⟨.some x y hns, ?_, ?_⟩
  · simp only [mapShortPoint, shortCurve_neg_some, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx_even, hy_odd⟩
  · have hx_neg : ¬((0 : WithTop ℤ) ≤ x.orderTop) := by
      have hord : x.orderTop = ((-2 : ℤ) : WithTop ℤ) :=
        HahnSeries.orderTop_single (pow_ne_zero 2 (inv_ne_zero hv))
      rw [hord]; intro hge; exact absurd (WithTop.coe_le_coe.mp hge) (by omega)
    simp only [red2Fun, if_neg hx_neg]
    congr 1
    have hdiv : -x / y = HahnSeries.single (1 : ℤ) v / sL := by
      have hmul : HahnSeries.single (-3 : ℤ) (-(v⁻¹ ^ 3)) * HahnSeries.single (1 : ℤ) v = -x := by
        rw [HahnSeries.single_mul_single]
        have hneg : -x = HahnSeries.single (-2 : ℤ) (-(v⁻¹ ^ 2)) := by
          simp [x, ← HahnSeries.single_neg]
        rw [hneg]; congr 1; · norm_num; · field_simp [hv]
      have hsing_ne : HahnSeries.single (-3 : ℤ) (-(v⁻¹ ^ 3)) ≠ 0 := by
        intro h0
        have := congrArg (fun z : BaseField => z.coeff (-3)) h0
        simp [HahnSeries.coeff_single_same] at this
        exact hv this
      have hyne : y ≠ 0 := mul_ne_zero hsing_ne hsL_ne
      field_simp [hyne, hsL_ne]
      calc -(x * sL) = (-x) * sL := by ring
        _ = (HahnSeries.single (-3 : ℤ) (-(v⁻¹ ^ 3)) * HahnSeries.single (1 : ℤ) v) * sL := by rw [hmul]
        _ = (HahnSeries.single (-3 : ℤ) (-(v⁻¹ ^ 3)) * sL) * HahnSeries.single (1 : ℤ) v := by ring
        _ = y * HahnSeries.single (1 : ℤ) v := rfl
    rw [hdiv]
    have hsing_ge : (0 : WithTop ℤ) ≤ (HahnSeries.single (1 : ℤ) v).orderTop := by
      rw [HahnSeries.orderTop_single hv]; exact WithTop.coe_le_coe.mpr (by omega)
    rw [coeff_one_div_nonneg hsing_ge hsL_ge (by rw [hsL_c0]; norm_num),
        HahnSeries.coeff_single_same, HahnSeries.coeff_single_of_ne (by norm_num : (0 : ℤ) ≠ 1),
        hsL_c0]
    ring

private lemma red2Fun_const (a₂ a₄ : ℤ) [(shortCurve a₂ a₄ ℂ).IsElliptic]
    [(shortCurve a₂ a₄ BaseField).IsElliptic] (P₀ : (shortCurve a₂ a₄ ℂ).toAffine.Point) :
    red2Fun a₂ a₄ (mapShortPoint a₂ a₄ (algebraMap ℂ BaseField) P₀) = (P₀, 0) ∧
    mapShortPoint a₂ a₄ sigmaL.toRingHom (mapShortPoint a₂ a₄ (algebraMap ℂ BaseField) P₀) =
      mapShortPoint a₂ a₄ (algebraMap ℂ BaseField) P₀ := by
  open scoped Classical in
  rcases P₀ with _ | ⟨x₀, y₀, h₀⟩
  · exact ⟨rfl, rfl⟩
  · have hC : ∀ c : ℂ, algebraMap ℂ BaseField c = HahnSeries.single 0 c := fun c => by
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    have hge : (0 : WithTop ℤ) ≤ (algebraMap ℂ BaseField x₀).orderTop := by
      rw [hC]; exact orderTop_ge_of_forall_lt (fun m hm => by rw [HahnSeries.coeff_single_of_ne (by omega)])
    have hc0 : ∀ c : ℂ, (algebraMap ℂ BaseField c).coeff 0 = c := fun c => by
      rw [hC, HahnSeries.coeff_single_same]
    have hc1 : ∀ c : ℂ, (algebraMap ℂ BaseField c).coeff 1 = 0 := fun c => by
      rw [hC, HahnSeries.coeff_single_of_ne (by norm_num)]
    have hsig : ∀ c : ℂ, sigmaL.toRingHom (algebraMap ℂ BaseField c) = algebraMap ℂ BaseField c := fun c => by
      ext n
      rw [hC]
      change (-1 : ℂ) ^ n * (HahnSeries.single (0 : ℤ) c).coeff n = (HahnSeries.single (0 : ℤ) c).coeff n
      by_cases hn : n = 0
      · subst hn; simp
      · simp [HahnSeries.coeff_single_of_ne hn]
    constructor
    · simp only [mapShortPoint, red2Fun, if_pos hge, hc0, dif_pos h₀, hc1]
      ext
      · rfl
      · by_cases hy : y₀ = 0 <;> simp [hy]
    · simp only [mapShortPoint, hsig]

lemma part6 :
    (∀ p, red2Prod (galActA p) = galActSpecialA (red2Prod p)) ∧
    (∀ p, red2Prod (galActADual p) = galActSpecialADual (red2Prod p)) ∧
    red2Prod '' AKPoints = SpecialFiberA ∧
    red2Prod '' ADualKPoints = SpecialFiberADual := by
  open scoped Classical in
  have hEqA : ∀ p, red2Prod (galActA p) = galActSpecialA (red2Prod p) := by
    intro ⟨P, Q⟩
    simp only [galActA, tauFun, red2Prod, galActSpecialA, dTau, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.neg_mk, red2Fun_add, red2Fun_neg, red2Fun_sigmaL, red2Fun_isoGFun]
    ext <;> simp
    ring
  have hEqAD : ∀ p, red2Prod (galActADual p) = galActSpecialADual (red2Prod p) := by
    intro ⟨P, Q⟩
    simp only [galActADual, tauDualFun, red2Prod, galActSpecialADual, dTauDual, LinearMap.coe_mk,
      AddHom.coe_mk, Prod.neg_mk, red2Fun_add, red2Fun_neg, red2Fun_sigmaL, red2Fun_isoFFun]
    ext <;> simp
    ring
  refine ⟨hEqA, hEqAD, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      change galActSpecialA (red2Prod p) = red2Prod p
      rw [← hEqA, hp]
    · intro hx
      rcases x with ⟨⟨P₀, Q₀⟩, ⟨v, w⟩⟩
      change (tauFun (P₀, Q₀), -dTau (v, w)) = ((P₀, Q₀), (v, w)) at hx
      have hp_fix : tauFun (P₀, Q₀) = (P₀, Q₀) := congrArg Prod.fst hx
      have ht_fix : -dTau (v, w) = (v, w) := congrArg Prod.snd hx
      have hw0 : w = 0 := by
        have := congrArg Prod.snd ht_fix
        simp [dTau] at this; linear_combination -this / 2
      subst hw0
      obtain ⟨P_odd, hP_odd_sig, hP_odd_red⟩ := exists_odd_formal_point 3 2 v
      let cP := mapShortPoint 3 2 (algebraMap ℂ BaseField) P₀
      let cQ := mapShortPoint (-6) 1 (algebraMap ℂ BaseField) Q₀
      have hcP : red2Fun 3 2 cP = (P₀, 0) ∧ mapShortPoint 3 2 sigmaL.toRingHom cP = cP :=
        red2Fun_const 3 2 P₀
      have hcQ : red2Fun (-6) 1 cQ = (Q₀, 0) ∧ mapShortPoint (-6) 1 sigmaL.toRingHom cQ = cQ :=
        red2Fun_const (-6) 1 Q₀
      refine ⟨(cP + P_odd, cQ), ?_, ?_⟩
      · change galActA (cP + P_odd, cQ) = (cP + P_odd, cQ)
        have hP0_eq : -P₀ + isoGFun Q₀ = P₀ := congrArg Prod.fst hp_fix
        have hc_tau : -cP + isoGFun cQ = cP := by
          have := congrArg (mapShortPoint 3 2 (algebraMap ℂ BaseField)) hP0_eq
          rwa [mapShortPoint_add, mapShortPoint_neg, mapShortPoint_isoGFun] at this
        simp only [galActA, tauFun, mapShortPoint_add, hcP.2, hP_odd_sig, hcQ.2]
        ext
        · change -(cP + -P_odd) + isoGFun cQ = cP + P_odd
          have : -(cP + -P_odd) + isoGFun cQ = (-cP + isoGFun cQ) + P_odd := by abel
          rw [this, hc_tau]
        · rfl
      · simp only [red2Prod, red2Fun_add, hcP.1, hP_odd_red, hcQ.1, Prod.mk_add_mk, add_zero, zero_add]
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      change galActSpecialADual (red2Prod p) = red2Prod p
      rw [← hEqAD, hp]
    · intro hx
      rcases x with ⟨⟨P₀, Q₀⟩, ⟨v, w⟩⟩
      change (tauDualFun (P₀, Q₀), -dTauDual (v, w)) = ((P₀, Q₀), (v, w)) at hx
      have hp_fix : tauDualFun (P₀, Q₀) = (P₀, Q₀) := congrArg Prod.fst hx
      have ht_fix : -dTauDual (v, w) = (v, w) := congrArg Prod.snd hx
      have hv_eq : v = -2 * w := by
        have := congrArg Prod.snd ht_fix
        simp [dTauDual] at this; linear_combination -this
      subst hv_eq
      have hP0_neg : -P₀ = P₀ := congrArg Prod.fst hp_fix
      have hP0_ker : isoFFun P₀ = 0 := by
        have h2 : isoFFun P₀ + Q₀ = Q₀ := congrArg Prod.snd hp_fix
        have := congrArg (fun z => z - Q₀) h2; simpa using this
      obtain ⟨Q_odd, hQ_odd_sig, hQ_odd_red⟩ := exists_odd_formal_point (-6) 1 w
      let cP := mapShortPoint 3 2 (algebraMap ℂ BaseField) P₀
      let cQ := mapShortPoint (-6) 1 (algebraMap ℂ BaseField) Q₀
      have hcP : red2Fun 3 2 cP = (P₀, 0) ∧ mapShortPoint 3 2 sigmaL.toRingHom cP = cP :=
        red2Fun_const 3 2 P₀
      have hcQ : red2Fun (-6) 1 cQ = (Q₀, 0) ∧ mapShortPoint (-6) 1 sigmaL.toRingHom cQ = cQ :=
        red2Fun_const (-6) 1 Q₀
      refine ⟨(cP - isoGFun Q_odd, cQ + Q_odd), ?_, ?_⟩
      · change galActADual (cP - isoGFun Q_odd, cQ + Q_odd) = (cP - isoGFun Q_odd, cQ + Q_odd)
        have hcP_neg : -cP = cP := by
          have := congrArg (mapShortPoint 3 2 (algebraMap ℂ BaseField)) hP0_neg
          rwa [mapShortPoint_neg] at this
        have hcP_ker : isoFFun cP = 0 := by
          have := congrArg (mapShortPoint (-6) 1 (algebraMap ℂ BaseField)) hP0_ker
          rw [mapShortPoint_isoFFun] at this; exact this
        simp only [galActADual, tauDualFun, sub_eq_add_neg, mapShortPoint_add, mapShortPoint_neg,
          mapShortPoint_isoGFun, hcP.2, hcQ.2, hQ_odd_sig, isoGFun_neg, neg_neg]
        ext
        · change -(cP + isoGFun Q_odd) = cP + -isoGFun Q_odd
          rw [neg_add, hcP_neg]
        · change isoFFun (cP + isoGFun Q_odd) + (cQ + -Q_odd) = cQ + Q_odd
          rw [isoFFun_add, hcP_ker, zero_add, isoFFun_isoGFun, two_nsmul]; abel
      · have hg0 : isoGFun (0 : E'Point ℂ) = 0 := rfl
        simp only [red2Prod, sub_eq_add_neg, red2Fun_add, red2Fun_neg, red2Fun_isoGFun,
          hcP.1, hcQ.1, hQ_odd_red, hg0, Prod.mk_add_mk, Prod.neg_mk, neg_zero, add_zero, zero_add]
        ext
        · rfl
        · rfl
        · simp
        · rfl

/-! ## Part 7: Unipotent Ranks, Component Groups ZMod 2, Chevalley Sequences, and Polarization Action -/

private lemma finrank_unipA : Module.finrank ℂ unipA = 1 := by
  let e : ℂ ≃ₗ[ℂ] unipA :=
    { toFun := fun v => ⟨(v, 0), by
        change (dTau + LinearMap.id : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) (v, 0) = 0
        ext <;> simp [dTau]⟩
      invFun := fun t => t.1.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨v, w⟩, h⟩ => by
        change (dTau + LinearMap.id : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) (v, w) = 0 at h
        have hw : w = 0 := by
          have := congrArg Prod.snd h; simp [dTau] at this; exact this
        ext <;> simp [hw]
      map_add' := fun _ _ => by ext <;> simp
      map_smul' := fun _ _ => by ext <;> simp }
  rw [← e.finrank_eq, Module.finrank_self]

private lemma finrank_unipADual : Module.finrank ℂ unipADual = 1 := by
  let e : ℂ ≃ₗ[ℂ] unipADual :=
    { toFun := fun w => ⟨(-2 * w, w), by
        change (dTauDual + LinearMap.id : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) (-2 * w, w) = 0
        ext
        · simp [dTauDual]
        · simp [dTauDual]; ring⟩
      invFun := fun t => t.1.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨v, w⟩, h⟩ => by
        change (dTauDual + LinearMap.id : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) (v, w) = 0 at h
        have hv : v = -2 * w := by
          have := congrArg Prod.snd h; simp [dTauDual] at this; linear_combination this
        ext <;> simp [hv]
      map_add' := fun _ _ => by
        apply Subtype.ext; ext
        · simp; ring
        · simp
      map_smul' := fun _ _ => by
        apply Subtype.ext; ext
        · simp; ring
        · simp }
  rw [← e.finrank_eq, Module.finrank_self]

private lemma two_divisible_EPoint_complex (P : EPoint ℂ) : ∃ R : EPoint ℂ, 2 • R = P := by
  open scoped Classical in
  obtain ⟨Q, hQ⟩ := isoGFun_surjective_complex P
  obtain ⟨R, hR⟩ := isoFFun_surjective_complex Q
  exact ⟨R, by rw [← isoGFun_isoFFun, hR, hQ]⟩

private lemma two_divisible_E'Point_complex (Q : E'Point ℂ) : ∃ R : E'Point ℂ, 2 • R = Q := by
  open scoped Classical in
  obtain ⟨P, hP⟩ := isoFFun_surjective_complex Q
  obtain ⟨R, hR⟩ := isoGFun_surjective_complex P
  exact ⟨R, by rw [← isoFFun_isoGFun, hR, hP]⟩

private lemma two_pow_divisible_EPoint_complex (k : ℕ) (P : EPoint ℂ) :
    ∃ R : EPoint ℂ, (2 ^ k) • R = P := by
  open scoped Classical in
  induction k generalizing P with
  | zero => exact ⟨P, by simp⟩
  | succ k ih =>
    obtain ⟨P', hP'⟩ := two_divisible_EPoint_complex P
    obtain ⟨R, hR⟩ := ih P'
    exact ⟨R, by rw [pow_succ, mul_nsmul, hR, hP']⟩

private lemma two_pow_divisible_E'Point_complex (k : ℕ) (Q : E'Point ℂ) :
    ∃ R : E'Point ℂ, (2 ^ k) • R = Q := by
  open scoped Classical in
  induction k generalizing Q with
  | zero => exact ⟨Q, by simp⟩
  | succ k ih =>
    obtain ⟨Q', hQ'⟩ := two_divisible_E'Point_complex Q
    obtain ⟨R, hR⟩ := ih Q'
    exact ⟨R, by rw [pow_succ, mul_nsmul, hR, hQ']⟩

private lemma mem_SpecialFiberA_iff (x : (EPoint ℂ × E'Point ℂ) × (ℂ × ℂ)) :
    x ∈ SpecialFiberA ↔
      ∃ (P : EPoint ℂ) (v : ℂ),
        x = ((P, isoFFun P), (v, 0)) ∨ x = ((P, isoFFun P + kerPtE' ℂ), (v, 0)) := by
  open scoped Classical in
  rcases x with ⟨⟨P, Q⟩, ⟨v, w⟩⟩
  constructor
  · intro hx
    change (tauFun (P, Q), -dTau (v, w)) = ((P, Q), (v, w)) at hx
    have hp := congrArg Prod.fst hx
    have ht := congrArg Prod.snd hx
    have hw : w = 0 := by
      have := congrArg Prod.snd ht; simp [dTau] at this; linear_combination -this / 2
    subst hw
    have h2P : isoGFun Q = 2 • P := by
      have h1 : -P + isoGFun Q = P := congrArg Prod.fst hp
      rw [two_nsmul]; have := congrArg (fun z => z + P) h1; simpa using this
    have hQdiff : isoGFun (Q - isoFFun P) = 0 := by
      rw [sub_eq_add_neg, isoGFun_add, isoGFun_neg, h2P, isoGFun_isoFFun, add_neg_cancel]
    refine ⟨P, v, ?_⟩
    rcases (isoGFun_ker _).mp hQdiff with h | h
    · left; have hQ : Q = isoFFun P := sub_eq_zero.mp h; subst hQ; rfl
    · right; have hQ : Q = isoFFun P + kerPtE' ℂ := by rw [← h]; abel
      subst hQ; rfl
  · rintro ⟨P', v', h | h⟩
    · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      change (tauFun (P, isoFFun P), -dTau (v, 0)) = ((P, isoFFun P), (v, 0))
      ext
      · simp [tauFun, isoGFun_isoFFun, two_nsmul]
      · rfl
      · simp [dTau]
      · simp [dTau]
    · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      change (tauFun (P, isoFFun P + kerPtE' ℂ), -dTau (v, 0)) = ((P, isoFFun P + kerPtE' ℂ), (v, 0))
      ext
      · simp [tauFun, isoGFun_add_kerPtE', isoGFun_isoFFun, two_nsmul]
      · rfl
      · simp [dTau]
      · simp [dTau]

private lemma mem_SpecialFiberADual_iff (x : (EPoint ℂ × E'Point ℂ) × (ℂ × ℂ)) :
    x ∈ SpecialFiberADual ↔
      ∃ (Q : E'Point ℂ) (w : ℂ),
        x = ((0, Q), (-2 * w, w)) ∨ x = ((kerPtE ℂ, Q), (-2 * w, w)) := by
  open scoped Classical in
  rcases x with ⟨⟨P, Q⟩, ⟨v, w⟩⟩
  constructor
  · intro hx
    change (tauDualFun (P, Q), -dTauDual (v, w)) = ((P, Q), (v, w)) at hx
    have hp := congrArg Prod.fst hx
    have ht := congrArg Prod.snd hx
    have hv : v = -2 * w := by
      have := congrArg Prod.snd ht; simp [dTauDual] at this; linear_combination -this
    subst hv
    have hfP : isoFFun P = 0 := by
      have h2 : isoFFun P + Q = Q := congrArg Prod.snd hp
      have := congrArg (fun z => z - Q) h2; simpa using this
    refine ⟨Q, w, ?_⟩
    rcases (isoFFun_ker _).mp hfP with rfl | rfl
    · left; rfl
    · right; rfl
  · rintro ⟨Q', w', h | h⟩
    · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      change (tauDualFun (0, Q), -dTauDual (-2 * w, w)) = ((0, Q), (-2 * w, w))
      ext
      · simp [tauDualFun]
      · simp [tauDualFun, isoFFun]
      · simp [dTauDual]
      · simp [dTauDual]; ring
    · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      change (tauDualFun (kerPtE ℂ, Q), -dTauDual (-2 * w, w)) = ((kerPtE ℂ, Q), (-2 * w, w))
      ext
      · change -(kerPtE ℂ) = kerPtE ℂ
        rw [← zero_sub, ← kerPtE_add_self]; abel
      · simp [tauDualFun, (isoFFun_ker (kerPtE ℂ)).mpr (Or.inr rfl)]
      · simp [dTauDual]
      · simp [dTauDual]; ring

lemma part7 :
    Module.finrank ℂ unipA = 1 ∧
    Module.finrank ℂ unipADual = 1 ∧
    IdentityCompA = { x | ∃ (P : EPoint ℂ) (v : ℂ), x = ((P, isoFFun P), (v, 0)) } ∧
    IdentityCompADual = { x | ∃ (Q : E'Point ℂ) (w : ℂ), x = ((0, Q), (-2 * w, w)) } ∧
    (∃ (G G₀ : AddSubgroup ((EPoint ℂ × E'Point ℂ) × (ℂ × ℂ)))
        (ι : ℂ →+ G₀) (π : G₀ →+ EPoint ℂ),
      (G : Set _) = SpecialFiberA ∧
      (G₀ : Set _) = IdentityCompA ∧
      G₀ ≤ G ∧
      Nonempty ((G ⧸ G₀.addSubgroupOf G) ≃+ ZMod 2) ∧
      Function.Injective ι ∧
      Function.Surjective π ∧
      ι.range = π.ker) ∧
    (∃ (G' G₀' : AddSubgroup ((EPoint ℂ × E'Point ℂ) × (ℂ × ℂ)))
        (ι' : ℂ →+ G₀') (π' : G₀' →+ E'Point ℂ),
      (G' : Set _) = SpecialFiberADual ∧
      (G₀' : Set _) = IdentityCompADual ∧
      G₀' ≤ G' ∧
      Nonempty ((G' ⧸ G₀'.addSubgroupOf G') ≃+ ZMod 2) ∧
      Function.Injective ι' ∧
      Function.Surjective π' ∧
      ι'.range = π'.ker) ∧
    (∀ P : EPoint ℂ, lambdaFun (P, isoFFun P) = (0, 3 • isoFFun P)) := by
  open scoped Classical in
  have hIdA : IdentityCompA = { x | ∃ (P : EPoint ℂ) (v : ℂ), x = ((P, isoFFun P), (v, 0)) } := by
    ext x
    constructor
    · intro ⟨_, hdiv⟩
      obtain ⟨y, hy, hy2⟩ := hdiv 1
      rw [pow_one] at hy2
      obtain ⟨P, v, rfl | rfl⟩ := (mem_SpecialFiberA_iff y).mp hy
      · refine ⟨2 • P, 2 * v, ?_⟩
        rw [← hy2, two_nsmul]
        ext <;> simp [isoFFun_add, two_nsmul]; ring
      · refine ⟨2 • P, 2 * v, ?_⟩
        rw [← hy2, two_nsmul]
        ext
        · simp [two_nsmul]
        · change (isoFFun P + kerPtE' ℂ) + (isoFFun P + kerPtE' ℂ) = isoFFun (2 • P)
          have hadd : (isoFFun P + kerPtE' ℂ) + (isoFFun P + kerPtE' ℂ) =
              (isoFFun P + isoFFun P) + (kerPtE' ℂ + kerPtE' ℂ) := by abel
          rw [hadd, kerPtE'_add_self, add_zero, ← isoFFun_add, two_nsmul]
        · simp; ring
        · simp
    · rintro ⟨P, v, rfl⟩
      refine ⟨(mem_SpecialFiberA_iff _).mpr ⟨P, v, Or.inl rfl⟩, fun k => ?_⟩
      obtain ⟨R, hR⟩ := two_pow_divisible_EPoint_complex k P
      refine ⟨((R, isoFFun R), (v / (2 : ℂ) ^ k, 0)),
        (mem_SpecialFiberA_iff _).mpr ⟨R, v / (2 : ℂ) ^ k, Or.inl rfl⟩, ?_⟩
      have hfpow : ∀ (n : ℕ) (S : EPoint ℂ), n • isoFFun S = isoFFun (n • S) := fun n S => by
        induction n with
        | zero => simp [isoFFun]
        | succ n ih => rw [succ_nsmul, succ_nsmul, ih, isoFFun_add]
      ext
      · exact hR
      · change (2 ^ k) • isoFFun R = isoFFun P
        rw [hfpow, hR]
      · change (2 ^ k : ℕ) • (v / (2 : ℂ) ^ k) = v
        rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (pow_ne_zero k two_ne_zero)]
      · simp
  have hIdAD : IdentityCompADual = { x | ∃ (Q : E'Point ℂ) (w : ℂ), x = ((0, Q), (-2 * w, w)) } := by
    ext x
    constructor
    · intro ⟨_, hdiv⟩
      obtain ⟨y, hy, hy2⟩ := hdiv 1
      rw [pow_one] at hy2
      obtain ⟨Q, w, rfl | rfl⟩ := (mem_SpecialFiberADual_iff y).mp hy
      · refine ⟨2 • Q, 2 * w, ?_⟩
        rw [← hy2, two_nsmul]
        ext <;> simp [two_nsmul]; ring; ring
      · refine ⟨2 • Q, 2 * w, ?_⟩
        rw [← hy2, two_nsmul]
        ext
        · exact kerPtE_add_self
        · simp [two_nsmul]
        · simp; ring
        · simp; ring
    · rintro ⟨Q, w, rfl⟩
      refine ⟨(mem_SpecialFiberADual_iff _).mpr ⟨Q, w, Or.inl rfl⟩, fun k => ?_⟩
      obtain ⟨R, hR⟩ := two_pow_divisible_E'Point_complex k Q
      refine ⟨((0, R), (-2 * (w / (2 : ℂ) ^ k), w / (2 : ℂ) ^ k)),
        (mem_SpecialFiberADual_iff _).mpr ⟨R, w / (2 : ℂ) ^ k, Or.inl rfl⟩, ?_⟩
      ext
      · simp
      · exact hR
      · change (2 ^ k : ℕ) • (-2 * (w / (2 : ℂ) ^ k)) = -2 * w
        rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp [pow_ne_zero k (two_ne_zero : (2 : ℂ) ≠ 0)]
      · change (2 ^ k : ℕ) • (w / (2 : ℂ) ^ k) = w
        rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (pow_ne_zero k two_ne_zero)]
  -- Build AddSubgroups G, G₀ for A
  let G : AddSubgroup ((EPoint ℂ × E'Point ℂ) × (ℂ × ℂ)) :=
    { carrier := SpecialFiberA
      zero_mem' := (mem_SpecialFiberA_iff 0).mpr ⟨0, 0, Or.inl (by ext <;> simp [isoFFun])⟩
      add_mem' := fun {a b} ha hb => by
        change galActSpecialA (a + b) = a + b
        have hadd : galActSpecialA (a + b) = galActSpecialA a + galActSpecialA b := by
          simp only [galActSpecialA, Prod.fst_add, Prod.snd_add, (part4.1 ℂ).2.1, map_add, neg_add]
          rfl
        rw [hadd, ha, hb]
      neg_mem' := fun {a} ha => by
        change galActSpecialA (-a) = -a
        have hneg : galActSpecialA (-a) = -galActSpecialA a := by
          have hadd := (part4.1 ℂ).2.1 (-a.1) a.1
          rw [neg_add_cancel, (part4.1 ℂ).1] at hadd
          have ht : tauFun (-a.1) = -tauFun a.1 := eq_neg_of_add_eq_zero_left hadd.symm
          simp only [galActSpecialA, Prod.fst_neg, Prod.snd_neg, ht, map_neg, neg_neg]
          ext <;> simp
        rw [hneg, ha] }
  let G₀ : AddSubgroup ((EPoint ℂ × E'Point ℂ) × (ℂ × ℂ)) :=
    { carrier := IdentityCompA
      zero_mem' := by rw [hIdA]; exact ⟨0, 0, by ext <;> simp [isoFFun]⟩
      add_mem' := fun {a b} ha hb => by
        rw [hIdA] at ha hb ⊢
        obtain ⟨P₁, v₁, rfl⟩ := ha; obtain ⟨P₂, v₂, rfl⟩ := hb
        exact ⟨P₁ + P₂, v₁ + v₂, by ext <;> simp [isoFFun_add]⟩
      neg_mem' := fun {a} ha => by
        rw [hIdA] at ha ⊢
        obtain ⟨P, v, rfl⟩ := ha
        exact ⟨-P, -v, by ext <;> simp [isoFFun_neg]⟩ }
  have h0A : (0 : (EPoint ℂ × E'Point ℂ) × (ℂ × ℂ)) ∈ IdentityCompA := G₀.zero_mem'
  have hkerE'_ne : kerPtE' ℂ ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  have hkerE_ne : kerPtE ℂ ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  let phiA : G →+ ZMod 2 :=
    { toFun := fun x => if x.1 ∈ IdentityCompA then 0 else 1
      map_zero' := by simp [h0A]
      map_add' := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
        obtain ⟨Pa, va, ha' | ha'⟩ := (mem_SpecialFiberA_iff a).mp ha <;>
        obtain ⟨Pb, vb, hb' | hb'⟩ := (mem_SpecialFiberA_iff b).mp hb
        · have ha0 : a ∈ IdentityCompA := by rw [hIdA]; exact ⟨Pa, va, ha'⟩
          have hb0 : b ∈ IdentityCompA := by rw [hIdA]; exact ⟨Pb, vb, hb'⟩
          have hab : a + b ∈ IdentityCompA := G₀.add_mem' ha0 hb0
          simp [ha0, hb0, hab]
        · have ha0 : a ∈ IdentityCompA := by rw [hIdA]; exact ⟨Pa, va, ha'⟩
          have hb1 : b ∉ IdentityCompA := by
            rw [hIdA]; rintro ⟨P', v', heq⟩
            rw [hb'] at heq
            have h1 : Pb = P' := congrArg (fun z => z.1.1) heq
            have h2 : isoFFun Pb + kerPtE' ℂ = isoFFun P' := congrArg (fun z => z.1.2) heq
            rw [← h1] at h2
            exact hkerE'_ne (by have := congrArg (fun z => z - isoFFun Pb) h2; simpa using this)
          have hab : a + b ∉ IdentityCompA := by
            intro h; exact hb1 (by
              have : b = (a + b) - a := by abel
              rw [this]; exact G₀.sub_mem h ha0)
          simp [ha0, hb1, hab]
        · have ha1 : a ∉ IdentityCompA := by
            rw [hIdA]; rintro ⟨P', v', heq⟩
            rw [ha'] at heq
            have h1 : Pa = P' := congrArg (fun z => z.1.1) heq
            have h2 : isoFFun Pa + kerPtE' ℂ = isoFFun P' := congrArg (fun z => z.1.2) heq
            rw [← h1] at h2
            exact hkerE'_ne (by have := congrArg (fun z => z - isoFFun Pa) h2; simpa using this)
          have hb0 : b ∈ IdentityCompA := by rw [hIdA]; exact ⟨Pb, vb, hb'⟩
          have hab : a + b ∉ IdentityCompA := by
            intro h; exact ha1 (by
              have : a = (a + b) - b := by abel
              rw [this]; exact G₀.sub_mem h hb0)
          simp [ha1, hb0, hab]
        · have ha1 : a ∉ IdentityCompA := by
            rw [hIdA]; rintro ⟨P', v', heq⟩
            rw [ha'] at heq
            have h1 : Pa = P' := congrArg (fun z => z.1.1) heq
            have h2 : isoFFun Pa + kerPtE' ℂ = isoFFun P' := congrArg (fun z => z.1.2) heq
            rw [← h1] at h2
            exact hkerE'_ne (by have := congrArg (fun z => z - isoFFun Pa) h2; simpa using this)
          have hb1 : b ∉ IdentityCompA := by
            rw [hIdA]; rintro ⟨P', v', heq⟩
            rw [hb'] at heq
            have h1 : Pb = P' := congrArg (fun z => z.1.1) heq
            have h2 : isoFFun Pb + kerPtE' ℂ = isoFFun P' := congrArg (fun z => z.1.2) heq
            rw [← h1] at h2
            exact hkerE'_ne (by have := congrArg (fun z => z - isoFFun Pb) h2; simpa using this)
          have hab : a + b ∈ IdentityCompA := by
            rw [hIdA]; refine ⟨Pa + Pb, va + vb, ?_⟩
            rw [ha', hb']; ext
            · rfl
            · change (isoFFun Pa + kerPtE' ℂ) + (isoFFun Pb + kerPtE' ℂ) = isoFFun (Pa + Pb)
              have h1 : (isoFFun Pa + kerPtE' ℂ) + (isoFFun Pb + kerPtE' ℂ) =
                  (isoFFun Pa + isoFFun Pb) + (kerPtE' ℂ + kerPtE' ℂ) := by abel
              rw [h1, kerPtE'_add_self, add_zero, isoFFun_add]
            · rfl
            · simp
          simp only [AddSubgroup.coe_add, ha1, hb1, hab, ite_true, ite_false]
          decide }
  have hphiA_surj : Function.Surjective phiA := by
    intro c
    fin_cases c
    · exact ⟨0, map_zero phiA⟩
    · refine ⟨⟨((0, kerPtE' ℂ), (0, 0)),
        (mem_SpecialFiberA_iff _).mpr ⟨0, 0, Or.inr (by simp [isoFFun])⟩⟩, ?_⟩
      have hnot : ((0, kerPtE' ℂ), (0, 0)) ∉ IdentityCompA := by
        rw [hIdA]; rintro ⟨P', v', heq⟩
        have h1 : (0 : EPoint ℂ) = P' := congrArg (fun z => z.1.1) heq
        have h2 : kerPtE' ℂ = isoFFun P' := congrArg (fun z => z.1.2) heq
        rw [← h1] at h2
        exact hkerE'_ne h2
      simp [phiA, hnot]; rfl
  have hphiA_ker : phiA.ker = G₀.addSubgroupOf G := by
    ext ⟨x, hx⟩
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, phiA, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    change (if x ∈ IdentityCompA then (0 : ZMod 2) else 1) = 0 ↔ x ∈ IdentityCompA
    by_cases h : x ∈ IdentityCompA <;> simp [h]
  -- Chevalley maps ι, π for G₀
  let ι : ℂ →+ G₀ :=
    { toFun := fun v => ⟨((0, 0), (v, 0)), by show ((0, 0), (v, 0)) ∈ IdentityCompA; rw [hIdA]; exact ⟨0, v, by simp [isoFFun]⟩⟩
      map_zero' := by ext <;> simp
      map_add' := fun _ _ => by ext <;> simp }
  let π : G₀ →+ EPoint ℂ :=
    { toFun := fun x => x.1.1.1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  -- Build AddSubgroups G', G₀' for A^t
  let G' : AddSubgroup ((EPoint ℂ × E'Point ℂ) × (ℂ × ℂ)) :=
    { carrier := SpecialFiberADual
      zero_mem' := (mem_SpecialFiberADual_iff 0).mpr ⟨0, 0, Or.inl (by ext <;> simp)⟩
      add_mem' := fun {a b} ha hb => by
        change galActSpecialADual (a + b) = a + b
        have hadd : galActSpecialADual (a + b) = galActSpecialADual a + galActSpecialADual b := by
          simp only [galActSpecialADual, Prod.fst_add, Prod.snd_add, (part4.1 ℂ).2.2.2.2.1, map_add, neg_add]
          rfl
        rw [hadd, ha, hb]
      neg_mem' := fun {a} ha => by
        change galActSpecialADual (-a) = -a
        have hneg : galActSpecialADual (-a) = -galActSpecialADual a := by
          have hadd := (part4.1 ℂ).2.2.2.2.1 (-a.1) a.1
          rw [neg_add_cancel, (part4.1 ℂ).2.2.2.1] at hadd
          have ht : tauDualFun (-a.1) = -tauDualFun a.1 := eq_neg_of_add_eq_zero_left hadd.symm
          simp only [galActSpecialADual, Prod.fst_neg, Prod.snd_neg, ht, map_neg, neg_neg]
          ext <;> simp
        rw [hneg, ha] }
  let G₀' : AddSubgroup ((EPoint ℂ × E'Point ℂ) × (ℂ × ℂ)) :=
    { carrier := IdentityCompADual
      zero_mem' := by rw [hIdAD]; exact ⟨0, 0, by ext <;> simp⟩
      add_mem' := fun {a b} ha hb => by
        rw [hIdAD] at ha hb ⊢
        obtain ⟨Q₁, w₁, rfl⟩ := ha; obtain ⟨Q₂, w₂, rfl⟩ := hb
        refine ⟨Q₁ + Q₂, w₁ + w₂, ?_⟩
        ext
        · simp
        · rfl
        · simp; ring
        · rfl
      neg_mem' := fun {a} ha => by
        rw [hIdAD] at ha ⊢
        obtain ⟨Q, w, rfl⟩ := ha
        refine ⟨-Q, -w, ?_⟩
        ext
        · simp
        · rfl
        · simp
        · rfl }
  have h0AD : (0 : (EPoint ℂ × E'Point ℂ) × (ℂ × ℂ)) ∈ IdentityCompADual := G₀'.zero_mem'
  let phiAD : G' →+ ZMod 2 :=
    { toFun := fun x => if x.1 ∈ IdentityCompADual then 0 else 1
      map_zero' := by simp [h0AD]
      map_add' := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
        obtain ⟨Qa, wa, ha' | ha'⟩ := (mem_SpecialFiberADual_iff a).mp ha <;>
        obtain ⟨Qb, wb, hb' | hb'⟩ := (mem_SpecialFiberADual_iff b).mp hb
        · have ha0 : a ∈ IdentityCompADual := by rw [hIdAD]; exact ⟨Qa, wa, ha'⟩
          have hb0 : b ∈ IdentityCompADual := by rw [hIdAD]; exact ⟨Qb, wb, hb'⟩
          have hab : a + b ∈ IdentityCompADual := G₀'.add_mem' ha0 hb0
          simp [ha0, hb0, hab]
        · have ha0 : a ∈ IdentityCompADual := by rw [hIdAD]; exact ⟨Qa, wa, ha'⟩
          have hb1 : b ∉ IdentityCompADual := by
            rw [hIdAD]; rintro ⟨Q', w', heq⟩
            rw [hb'] at heq
            exact hkerE_ne (congrArg (fun z => z.1.1) heq)
          have hab : a + b ∉ IdentityCompADual := by
            intro h
            have hsub : b = (a + b) - a := by abel
            exact hb1 (hsub ▸ G₀'.sub_mem h ha0)
          simp [ha0, hb1, hab]
        · have ha1 : a ∉ IdentityCompADual := by
            rw [hIdAD]; rintro ⟨Q', w', heq⟩
            rw [ha'] at heq
            exact hkerE_ne (congrArg (fun z => z.1.1) heq)
          have hb0 : b ∈ IdentityCompADual := by rw [hIdAD]; exact ⟨Qb, wb, hb'⟩
          have hab : a + b ∉ IdentityCompADual := by
            intro h
            have hsub : a = (a + b) - b := by abel
            exact ha1 (hsub ▸ G₀'.sub_mem h hb0)
          simp [ha1, hb0, hab]
        · have ha1 : a ∉ IdentityCompADual := by
            rw [hIdAD]; rintro ⟨Q', w', heq⟩
            rw [ha'] at heq
            exact hkerE_ne (congrArg (fun z => z.1.1) heq)
          have hb1 : b ∉ IdentityCompADual := by
            rw [hIdAD]; rintro ⟨Q', w', heq⟩
            rw [hb'] at heq
            exact hkerE_ne (congrArg (fun z => z.1.1) heq)
          have hab : a + b ∈ IdentityCompADual := by
            rw [hIdAD]; refine ⟨Qa + Qb, wa + wb, ?_⟩
            rw [ha', hb']; ext
            · exact kerPtE_add_self
            · rfl
            · simp; ring
            · rfl
          simp only [AddSubgroup.coe_add, ha1, hb1, hab, ite_true, ite_false]
          decide }
  have hphiAD_surj : Function.Surjective phiAD := by
    intro c
    fin_cases c
    · exact ⟨0, map_zero phiAD⟩
    · refine ⟨⟨((kerPtE ℂ, 0), (0, 0)),
        (mem_SpecialFiberADual_iff _).mpr ⟨0, 0, Or.inr (by simp)⟩⟩, ?_⟩
      have hnot : ((kerPtE ℂ, 0), (0, 0)) ∉ IdentityCompADual := by
        rw [hIdAD]; rintro ⟨Q', w', heq⟩
        exact hkerE_ne (congrArg (fun z => z.1.1) heq)
      simp [phiAD, hnot]; rfl
  have hphiAD_ker : phiAD.ker = G₀'.addSubgroupOf G' := by
    ext ⟨x, hx⟩
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, phiAD, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    change (if x ∈ IdentityCompADual then (0 : ZMod 2) else 1) = 0 ↔ x ∈ IdentityCompADual
    by_cases h : x ∈ IdentityCompADual <;> simp [h]
  let ι' : ℂ →+ G₀' :=
    { toFun := fun w => ⟨((0, 0), (-2 * w, w)), by show ((0, 0), (-2 * w, w)) ∈ IdentityCompADual; rw [hIdAD]; exact ⟨0, w, rfl⟩⟩
      map_zero' := by ext <;> simp
      map_add' := fun _ _ => by
        apply Subtype.ext; ext
        · simp
        · simp
        · simp; ring
        · simp }
  let π' : G₀' →+ E'Point ℂ :=
    { toFun := fun x => x.1.1.2
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨finrank_unipA, finrank_unipADual, hIdA, hIdAD, ?_, ?_, ?_⟩
  · refine ⟨G, G₀, ι, π, rfl, rfl, fun x hx => hx.1, ?_, ?_, ?_, ?_⟩
    · exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hphiA_ker.symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective phiA hphiA_surj)⟩
    · intro v₁ v₂ h; exact congrArg (fun z : G₀ => z.1.2.1) h
    · intro P
      exact ⟨⟨((P, isoFFun P), (0, 0)), by show ((P, isoFFun P), (0, 0)) ∈ IdentityCompA; rw [hIdA]; exact ⟨P, 0, rfl⟩⟩, rfl⟩
    · ext ⟨x, hx⟩
      have hx' : x ∈ IdentityCompA := hx
      rw [hIdA] at hx'
      obtain ⟨P, v, rfl⟩ := hx'
      constructor
      · rintro ⟨w, hw⟩
        have hP : P = 0 := (congrArg (fun z : G₀ => z.1.1.1) hw).symm
        exact hP
      · intro hP
        change P = 0 at hP
        refine ⟨v, ?_⟩
        ext <;> simp [ι, hP, isoFFun]
  · refine ⟨G', G₀', ι', π', rfl, rfl, fun x hx => hx.1, ?_, ?_, ?_, ?_⟩
    · exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hphiAD_ker.symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective phiAD hphiAD_surj)⟩
    · intro w₁ w₂ h; exact congrArg (fun z : G₀' => z.1.2.2) h
    · intro Q
      exact ⟨⟨((0, Q), (0, 0)), by show ((0, Q), (0, 0)) ∈ IdentityCompADual; rw [hIdAD]; exact ⟨Q, 0, by simp⟩⟩, rfl⟩
    · ext ⟨x, hx⟩
      have hx' : x ∈ IdentityCompADual := hx
      rw [hIdAD] at hx'
      obtain ⟨Q, w, rfl⟩ := hx'
      constructor
      · rintro ⟨u, hu⟩
        exact (congrArg (fun z : G₀' => z.1.1.2) hu).symm
      · intro hQ
        change Q = 0 at hQ
        refine ⟨w, ?_⟩
        ext <;> simp [ι', hQ]
  · intro P
    ext
    · simp [lambdaFun, isoGFun_isoFFun]
    · simp only [lambdaFun]
      rw [show (4 : ℕ) • isoFFun P = isoFFun P + 3 • isoFFun P by abel]
      abel

end

end Mo495194Proof

theorem OMA.solution : type_of% @OMA.S_mo_495194.main :=
  ⟨Mo495194Proof.part1, Mo495194Proof.part2, Mo495194Proof.part3, Mo495194Proof.part4,
   Mo495194Proof.part5, Mo495194Proof.part6, Mo495194Proof.part7⟩

