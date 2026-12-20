import OMAStatements.S_mo_499743

/-!
# Proof of mo-499743: Elementary complex power systems and root-limit obstruction

Credit: @chenyangsu, building on @ihor-sokoliuk (note #646363)
-/

namespace OMA.Mo499743Proof

private lemma exp_mul_unique {c₁ c₂ : ℂ}
    (h : ∀ t : ℝ, 0 ≤ t → Complex.exp (c₁ * (t : ℂ)) = Complex.exp (c₂ * (t : ℂ))) :
    c₁ = c₂ := by
  set t : ℝ := (|(c₁ - c₂).im| + 1)⁻¹
  have htpos : 0 < t := inv_pos.mpr (by positivity)
  have heq : Complex.exp (c₁ * (t : ℂ)) = Complex.exp (c₂ * (t : ℂ)) := h t htpos.le
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hsub : (c₁ - c₂) * (t : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    linear_combination hk
  have him : (c₁ - c₂).im * t = (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hsub
    simpa [Complex.mul_im] using this
  have hpi : 0 < 2 * Real.pi := by positivity
  have hlt1 : |(c₁ - c₂).im * t| < 1 := by
    rw [abs_mul, abs_of_pos htpos]
    dsimp [t]
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  have hk_abs : |(k : ℝ)| < 1 := by
    have h1 : |(k : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
      calc
        |(k : ℝ)| * (2 * Real.pi) = |(k : ℝ) * (2 * Real.pi)| := by
          rw [abs_mul, abs_of_pos hpi]
        _ = |(c₁ - c₂).im * t| := by rw [him]
        _ < 1 := hlt1
        _ < 1 * (2 * Real.pi) := by linarith [Real.pi_gt_three]
    exact lt_of_mul_lt_mul_right h1 hpi.le
  have hk0 : k = 0 := by
    have hlt_k : (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < (1 : ℝ) := abs_lt.mp hk_abs
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hlt_k.1
    have h2 : k < (1 : ℤ) := by exact_mod_cast hlt_k.2
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hsub
  have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right htne)

private lemma isPowerSystem_of_zero {X : ℝ → ℂ} (h : ∀ t : ℝ, 0 ≤ t → X t = 0) :
    OMA.S_mo_499743.IsPowerSystem X := by
  refine ⟨(continuousOn_const (c := (0 : ℂ))).congr (fun t ht => h t ht), ?_⟩
  intro t ht n hn
  rw [h (t * (n : ℝ)) (mul_nonneg ht (Nat.cast_nonneg n)), h t ht, zero_pow (by omega)]

private lemma fullPowerSystem_of_exp {X : ℝ → ℂ} {c : ℂ}
    (h : ∀ t : ℝ, 0 ≤ t → X t = Complex.exp (c * (t : ℂ))) :
    ContinuousOn X (Set.Ici (0 : ℝ)) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ n : ℕ, X (t * (n : ℝ)) = (X t) ^ n := by
  refine ⟨(Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn.congr (fun t ht => h t ht), ?_⟩
  intro t ht n
  rw [h (t * (n : ℝ)) (mul_nonneg ht (Nat.cast_nonneg n)), h t ht, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma zero_of_isPowerSystem_zero_at_zero {X : ℝ → ℂ}
    (hX : OMA.S_mo_499743.IsPowerSystem X) (h0 : X 0 = 0) :
    ∀ t : ℝ, 0 ≤ t → X t = 0 := by
  rcases hX with ⟨hcont, hpow⟩
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | htpos
  · exact h0
  by_contra hXt
  have hnorm_pos : 0 < ‖X t‖ := norm_pos_iff.mpr hXt
  let u : ℕ → ℝ := fun n => t / ((n : ℝ) + 1)
  have hu_nonneg : ∀ n : ℕ, 0 ≤ u n := fun n => by dsimp [u]; positivity
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have hdenom : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hdenom
  have hu_within : Filter.Tendsto u Filter.atTop (nhdsWithin 0 (Set.Ici (0 : ℝ))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
      (Filter.Eventually.of_forall hu_nonneg)
  have hXu_tendsto : Filter.Tendsto (fun n => ‖X (u n)‖) Filter.atTop (nhds 0) := by
    have := (hcont 0 (by simp : (0 : ℝ) ∈ Set.Ici (0 : ℝ))).tendsto.comp hu_within
    simpa [h0] using this.norm
  have hhalf : ∀ᶠ n : ℕ in Filter.atTop, ‖X (u n)‖ < (1 / 2 : ℝ) :=
    hXu_tendsto.eventually (gt_mem_nhds (by norm_num))
  have hpow_tendsto : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) Filter.atTop (nhds 0) := by
    have h0' : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact h0'.comp (Filter.tendsto_add_atTop_nat 1)
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop, (1 / 2 : ℝ) ^ (n + 1) < ‖X t‖ :=
    hpow_tendsto.eventually (gt_mem_nhds hnorm_pos)
  obtain ⟨N, hN1, hN2⟩ := (hhalf.and hsmall).exists
  have hmul : u N * ((N + 1 : ℕ) : ℝ) = t := by
    dsimp [u]
    push_cast
    field_simp
  have hXN : X t = (X (u N)) ^ (N + 1) := by
    have := hpow (u N) (hu_nonneg N) (N + 1) (by omega)
    rw [hmul] at this
    exact this
  have hle : ‖X t‖ ≤ (1 / 2 : ℝ) ^ (N + 1) := by
    rw [hXN, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hN1.le (N + 1)
  linarith

private lemma exp_of_isPowerSystem_one_at_zero {X : ℝ → ℂ}
    (hX : OMA.S_mo_499743.IsPowerSystem X) (h0 : X 0 = 1) :
    ∃! c : ℂ, ∀ t : ℝ, 0 ≤ t → X t = Complex.exp (c * (t : ℂ)) := by
  rcases hX with ⟨hcont, hpow⟩
  have hre_cont : ContinuousWithinAt (fun t : ℝ => (X t).re) (Set.Ici (0 : ℝ)) 0 :=
    Complex.continuous_re.continuousAt.comp_continuousWithinAt
      (hcont 0 (by simp : (0 : ℝ) ∈ Set.Ici (0 : ℝ)))
  obtain ⟨δ', hδ'pos, hδ'⟩ := Metric.continuousWithinAt_iff.mp hre_cont (1 / 2) (by norm_num)
  set δ : ℝ := δ' / 2 with hδ_def
  have hδpos : 0 < δ := by positivity
  have hre_pos : ∀ t ∈ Set.Icc (0 : ℝ) δ, 0 < (X t).re := by
    intro t ht
    have hdist : dist t 0 < δ' := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2, hδ_def]
    have hlt := hδ' ht.1 hdist
    rw [h0, Complex.one_re, Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).1]
  have hslit : ∀ t ∈ Set.Icc (0 : ℝ) δ, X t ∈ Complex.slitPlane := fun t ht =>
    Or.inl (hre_pos t ht)
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) δ, X t ≠ 0 := by
    intro t ht hzero
    have := hre_pos t ht
    rw [hzero, Complex.zero_re] at this
    exact lt_irrefl 0 this
  let f : ℝ → ℂ := fun t => Complex.log (X t)
  have hexp_f : ∀ t ∈ Set.Icc (0 : ℝ) δ, Complex.exp (f t) = X t := fun t ht =>
    Complex.exp_log (hne t ht)
  have him_f : ∀ t ∈ Set.Icc (0 : ℝ) δ, |(f t).im| < Real.pi / 2 := by
    intro t ht
    dsimp [f]
    rw [Complex.log_im]
    exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hre_pos t ht))
  have hcont_f : ContinuousOn f (Set.Icc (0 : ℝ) δ) := by
    intro t ht
    exact (continuousAt_clog (hslit t ht)).comp_continuousWithinAt
      ((hcont.mono Set.Icc_subset_Ici_self) t ht)
  have hf_nat : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t → t * (n : ℝ) ≤ δ →
      f (t * (n : ℝ)) = (n : ℂ) * f t := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ m ih =>
      intro _ t ht htm
      by_cases hm : m = 0
      · subst hm
        simp
      have hm1 : 1 ≤ m := by omega
      have ht_le : t ≤ δ := by
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
        nlinarith
      have htm_le : t * (m : ℝ) ≤ δ := by
        have h1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ m)
        nlinarith
      have ht_mem : t ∈ Set.Icc (0 : ℝ) δ := ⟨ht, ht_le⟩
      have htm_mem : t * (m : ℝ) ∈ Set.Icc (0 : ℝ) δ := ⟨by positivity, htm_le⟩
      have htm1_mem : t * ((m + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) δ := ⟨by positivity, htm⟩
      have hexp_eq : Complex.exp (f (t * ((m + 1 : ℕ) : ℝ))) =
          Complex.exp (f (t * (m : ℝ)) + f t) := by
        rw [hexp_f _ htm1_mem, Complex.exp_add, hexp_f _ htm_mem, hexp_f _ ht_mem,
          hpow t ht (m + 1) (by omega), pow_succ, hpow t ht m hm1]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
      have him_eq : (k : ℝ) * (2 * Real.pi) =
          (f (t * ((m + 1 : ℕ) : ℝ))).im - (f (t * (m : ℝ))).im - (f t).im := by
        have h1 : (k : ℂ) * (2 * Real.pi * Complex.I) =
            f (t * ((m + 1 : ℕ) : ℝ)) - f (t * (m : ℝ)) - f t := by
          linear_combination -hk
        have h2 := congrArg Complex.im h1
        simpa [Complex.mul_im] using h2
      have hpi : 0 < 2 * Real.pi := by positivity
      have hk_abs : |(k : ℝ)| < 1 := by
        have h1 : |(k : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
          calc
            |(k : ℝ)| * (2 * Real.pi) = |(k : ℝ) * (2 * Real.pi)| := by
              rw [abs_mul, abs_of_pos hpi]
            _ = |(f (t * ((m + 1 : ℕ) : ℝ))).im - (f (t * (m : ℝ))).im - (f t).im| := by
              rw [him_eq]
            _ ≤ |(f (t * ((m + 1 : ℕ) : ℝ))).im - (f (t * (m : ℝ))).im| + |(f t).im| :=
              abs_sub _ _
            _ ≤ |(f (t * ((m + 1 : ℕ) : ℝ))).im| + |(f (t * (m : ℝ))).im| + |(f t).im| := by
              linarith [abs_sub (f (t * ((m + 1 : ℕ) : ℝ))).im (f (t * (m : ℝ))).im]
            _ < Real.pi / 2 + Real.pi / 2 + Real.pi / 2 := by
              linarith [him_f _ htm1_mem, him_f _ htm_mem, him_f _ ht_mem]
            _ < 1 * (2 * Real.pi) := by linarith [Real.pi_pos]
        exact lt_of_mul_lt_mul_right h1 hpi.le
      have hk0 : k = 0 := by
        have hlt_k : (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < (1 : ℝ) := abs_lt.mp hk_abs
        have h1 : (-1 : ℤ) < k := by exact_mod_cast hlt_k.1
        have h2 : k < (1 : ℤ) := by exact_mod_cast hlt_k.2
        omega
      rw [hk0, Int.cast_zero, zero_mul, add_zero, ih hm1 t ht htm_le] at hk
      rw [hk]
      push_cast
      ring
  set c : ℂ := f δ / (δ : ℂ)
  have hf_rat : ∀ p q : ℕ, 1 ≤ p → p ≤ q →
      f ((δ / (q : ℝ)) * (p : ℝ)) = c * ((((δ / (q : ℝ)) * (p : ℝ)) : ℝ) : ℂ) := by
    intro p q hp hpq
    have hq1 : 1 ≤ q := le_trans hp hpq
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hδne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδpos.ne'
    have hdiv_le : (δ / (q : ℝ)) * (q : ℝ) ≤ δ := by
      rw [div_mul_cancel₀ _ hqpos.ne']
    have hfq := hf_nat q hq1 (δ / (q : ℝ)) (by positivity) hdiv_le
    rw [div_mul_cancel₀ _ hqpos.ne'] at hfq
    have hf_div : f (δ / (q : ℝ)) = f δ / (q : ℂ) := by
      rw [hfq, mul_div_cancel_left₀ _ hqne]
    have hp_le : (δ / (q : ℝ)) * (p : ℝ) ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hqpos]
      have hpq' : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
      nlinarith
    rw [hf_nat p hp (δ / (q : ℝ)) (by positivity) hp_le, hf_div]
    dsimp [c]
    push_cast
    field_simp [hqne, hδne]
  have hf_Icc : ∀ t ∈ Set.Icc (0 : ℝ) δ, f t = c * (t : ℂ) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · dsimp [f]
      simp [h0]
    let s : ℕ → ℝ := fun q =>
      (δ / ((q + 1 : ℕ) : ℝ)) * ((Nat.floor (t / δ * ((q + 1 : ℕ) : ℝ)) : ℕ) : ℝ)
    have hs_le : ∀ q : ℕ, s q ≤ t := by
      intro q
      dsimp [s]
      have hqpos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
      have hfl : ((Nat.floor (t / δ * ((q + 1 : ℕ) : ℝ)) : ℕ) : ℝ) ≤
          t / δ * ((q + 1 : ℕ) : ℝ) := Nat.floor_le (by positivity)
      calc
        (δ / ((q + 1 : ℕ) : ℝ)) * ((Nat.floor (t / δ * ((q + 1 : ℕ) : ℝ)) : ℕ) : ℝ)
            ≤ (δ / ((q + 1 : ℕ) : ℝ)) * (t / δ * ((q + 1 : ℕ) : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hfl (by positivity)
        _ = t := by field_simp [hδpos.ne', hqpos.ne']
    have hs_mem : ∀ q : ℕ, s q ∈ Set.Icc (0 : ℝ) δ := fun q =>
      ⟨by dsimp [s]; positivity, le_trans (hs_le q) ht.2⟩
    have hs_tendsto : Filter.Tendsto s Filter.atTop (nhds t) := by
      have hlow : Filter.Tendsto (fun q : ℕ => t - δ / ((q + 1 : ℕ) : ℝ))
          Filter.atTop (nhds (t - 0)) := by
        have hdenom : Filter.Tendsto (fun q : ℕ => ((q + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
          simpa [Nat.cast_add, Nat.cast_one] using
            (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
        exact tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hdenom)
      rw [sub_zero] at hlow
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ hs_le
      intro q
      dsimp [s]
      have hqpos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
      have hlt := Nat.lt_floor_add_one (t / δ * ((q + 1 : ℕ) : ℝ))
      have hmul : t < (δ / ((q + 1 : ℕ) : ℝ)) *
          (((Nat.floor (t / δ * ((q + 1 : ℕ) : ℝ)) : ℕ) : ℝ) + 1) := by
        have h1 := mul_lt_mul_of_pos_left hlt (div_pos hδpos hqpos)
        have h2 : (δ / ((q + 1 : ℕ) : ℝ)) * (t / δ * ((q + 1 : ℕ) : ℝ)) = t := by
          field_simp [hδpos.ne', hqpos.ne']
        rwa [h2] at h1
      linarith
    have hs_within : Filter.Tendsto s Filter.atTop (nhdsWithin t (Set.Icc (0 : ℝ) δ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_tendsto
        (Filter.Eventually.of_forall hs_mem)
    have hfs_eq : ∀ᶠ q : ℕ in Filter.atTop, f (s q) = c * ((s q : ℝ) : ℂ) := by
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (δ / t))] with q hq
      have hq_real : δ / t ≤ ((q + 1 : ℕ) : ℝ) := by
        have h1 : δ / t ≤ (Nat.ceil (δ / t) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (δ / t) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        push_cast
        linarith
      have hge1 : (1 : ℝ) ≤ t / δ * ((q + 1 : ℕ) : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hq_real (div_nonneg htpos.le hδpos.le)
        have h2 : t / δ * (δ / t) = 1 := by field_simp [hδpos.ne', htpos.ne']
        rwa [h2] at h1
      have hp1 : 1 ≤ Nat.floor (t / δ * ((q + 1 : ℕ) : ℝ)) :=
        Nat.le_floor (by simpa using hge1)
      have hpq : Nat.floor (t / δ * ((q + 1 : ℕ) : ℝ)) ≤ q + 1 := by
        refine Nat.floor_le_of_le ?_
        have h1 : t / δ ≤ 1 := (div_le_one hδpos).mpr ht.2
        have h2 : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      exact hf_rat _ (q + 1) hp1 hpq
    have hlim1 : Filter.Tendsto (fun q => f (s q)) Filter.atTop (nhds (f t)) :=
      (hcont_f t ht).tendsto.comp hs_within
    have hlim2 : Filter.Tendsto (fun q => c * ((s q : ℝ) : ℂ)) Filter.atTop (nhds (c * (t : ℂ))) :=
      (continuous_const.mul Complex.continuous_ofReal).continuousAt.tendsto.comp hs_tendsto
    exact tendsto_nhds_unique hlim1 (hlim2.congr' (hfs_eq.mono fun _ h => h.symm))
  have hc : ∀ s : ℝ, 0 ≤ s → X s = Complex.exp (c * (s : ℂ)) := by
    intro s hs
    set n : ℕ := Nat.ceil (s / δ) + 1
    have hn1 : 1 ≤ n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hdiv_le : s / (n : ℝ) ≤ δ := by
      rw [div_le_iff₀ hnpos]
      have h1 : s / δ ≤ (n : ℝ) := by
        dsimp [n]
        push_cast
        linarith [Nat.le_ceil (s / δ)]
      have h2 : s ≤ (n : ℝ) * δ := (div_le_iff₀ hδpos).mp h1
      linarith
    have hmem : s / (n : ℝ) ∈ Set.Icc (0 : ℝ) δ := ⟨by positivity, hdiv_le⟩
    have hXn : X (s / (n : ℝ)) = Complex.exp (c * (((s / (n : ℝ)) : ℝ) : ℂ)) := by
      rw [← hexp_f _ hmem, hf_Icc _ hmem]
    have hmul : (s / (n : ℝ)) * (n : ℝ) = s := div_mul_cancel₀ _ hnpos.ne'
    have := hpow (s / (n : ℝ)) hmem.1 n hn1
    rw [hmul, hXn, ← Complex.exp_nat_mul] at this
    rw [this]
    congr 1
    have hne_n : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hne_n]
  exact ⟨c, hc, fun c' hc' => exp_mul_unique (fun t ht => by rw [← hc' t ht, hc t ht])⟩

private lemma classify_isPowerSystem (X : ℝ → ℂ) :
    OMA.S_mo_499743.IsPowerSystem X ↔
      (∀ t : ℝ, 0 ≤ t → X t = 0) ∨
        ∃! c : ℂ, ∀ t : ℝ, 0 ≤ t → X t = Complex.exp (c * (t : ℂ)) := by
  constructor
  · intro hX
    have h0 : X 0 = (X 0) ^ 2 := by
      have := hX.2 0 le_rfl 2 (by omega)
      simpa using this
    have h0' : X 0 * (X 0 - 1) = 0 := by linear_combination -h0
    rcases mul_eq_zero.mp h0' with hzero | hone
    · exact Or.inl (zero_of_isPowerSystem_zero_at_zero hX hzero)
    · exact Or.inr (exp_of_isPowerSystem_one_at_zero hX (sub_eq_zero.mp hone))
  · rintro (hzero | ⟨c, hc, _⟩)
    · exact isPowerSystem_of_zero hzero
    · have hfull := fullPowerSystem_of_exp hc
      exact ⟨hfull.1, fun t ht n _ => hfull.2 t ht n⟩

private lemma classify_fullPowerSystem (X : ℝ → ℂ) :
    (ContinuousOn X (Set.Ici (0 : ℝ)) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ n : ℕ, X (t * (n : ℝ)) = (X t) ^ n) ↔
      ∃! c : ℂ, ∀ t : ℝ, 0 ≤ t → X t = Complex.exp (c * (t : ℂ)) := by
  constructor
  · intro hX
    have hps : OMA.S_mo_499743.IsPowerSystem X := ⟨hX.1, fun t ht n _ => hX.2 t ht n⟩
    have h0 : X 0 = 1 := by
      have := hX.2 0 le_rfl 0
      simpa using this
    exact exp_of_isPowerSystem_one_at_zero hps h0
  · rintro ⟨c, hc, _⟩
    exact fullPowerSystem_of_exp hc

private lemma tendsto_const_rpow_inv {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun q : ℝ => a ^ (q⁻¹ : ℝ)) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun q : ℝ => a ^ (q⁻¹ : ℝ)) Filter.atTop (nhds (a ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow ha.ne').tendsto.comp tendsto_inv_atTop_zero
  simpa using h1

private lemma tendsto_rpow_add_rpow_inv {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Filter.Tendsto (fun q : ℝ => (x ^ q + y ^ q) ^ (q⁻¹ : ℝ))
      Filter.atTop (nhds (max x y)) := by
  set m : ℝ := max x y
  have hm_nonneg : 0 ≤ m := le_trans hx (le_max_left x y)
  rcases eq_or_lt_of_le hm_nonneg with hm0 | hmpos
  · have hx0 : x = 0 := le_antisymm (le_trans (le_max_left x y) hm0.symm.le) hx
    have hy0 : y = 0 := le_antisymm (le_trans (le_max_right x y) hm0.symm.le) hy
    rw [← hm0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with q hq
    rw [hx0, hy0, Real.zero_rpow hq.ne', add_zero, Real.zero_rpow (inv_ne_zero hq.ne')]
  · have hlow : ∀ᶠ q : ℝ in Filter.atTop, m ≤ (x ^ q + y ^ q) ^ (q⁻¹ : ℝ) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with q hq
      have hmq : m ^ q ≤ x ^ q + y ^ q := by
        rcases le_total x y with hxy | hyx
        · have : m = y := max_eq_right hxy
          rw [this]
          linarith [Real.rpow_nonneg hx q]
        · have : m = x := max_eq_left hyx
          rw [this]
          linarith [Real.rpow_nonneg hy q]
      calc
        m = (m ^ q) ^ (q⁻¹ : ℝ) := (Real.rpow_rpow_inv hm_nonneg hq.ne').symm
        _ ≤ (x ^ q + y ^ q) ^ (q⁻¹ : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hm_nonneg q) hmq (inv_nonneg.mpr hq.le)
    have hhigh : ∀ᶠ q : ℝ in Filter.atTop,
        (x ^ q + y ^ q) ^ (q⁻¹ : ℝ) ≤ (2 : ℝ) ^ (q⁻¹ : ℝ) * m := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with q hq
      have hxq : x ^ q ≤ m ^ q := Real.rpow_le_rpow hx (le_max_left x y) hq.le
      have hyq : y ^ q ≤ m ^ q := Real.rpow_le_rpow hy (le_max_right x y) hq.le
      have hsum : x ^ q + y ^ q ≤ 2 * m ^ q := by linarith
      calc
        (x ^ q + y ^ q) ^ (q⁻¹ : ℝ) ≤ (2 * m ^ q) ^ (q⁻¹ : ℝ) :=
          Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg hx q) (Real.rpow_nonneg hy q))
            hsum (inv_nonneg.mpr hq.le)
        _ = (2 : ℝ) ^ (q⁻¹ : ℝ) * (m ^ q) ^ (q⁻¹ : ℝ) :=
          Real.mul_rpow (by norm_num) (Real.rpow_nonneg hm_nonneg q)
        _ = (2 : ℝ) ^ (q⁻¹ : ℝ) * m := by rw [Real.rpow_rpow_inv hm_nonneg hq.ne']
    have hupper : Filter.Tendsto (fun q : ℝ => (2 : ℝ) ^ (q⁻¹ : ℝ) * m) Filter.atTop (nhds m) := by
      simpa using (tendsto_const_rpow_inv (by norm_num : (0 : ℝ) < 2)).mul
        (tendsto_const_nhds (x := m))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper hlow hhigh

private lemma exp_I_pi_odd (k : ℕ) :
    Complex.exp (Complex.I * (Real.pi : ℂ) * ((2 * k + 1 : ℕ) : ℂ)) = -1 := by
  have harg : Complex.I * (Real.pi : ℂ) * ((2 * k + 1 : ℕ) : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
    one_pow, one_mul, Complex.exp_pi_mul_I]

private lemma exp_I_pi_even (k : ℕ) :
    Complex.exp (Complex.I * (Real.pi : ℂ) * ((2 * (k + 1) : ℕ) : ℂ)) = 1 := by
  have harg : Complex.I * (Real.pi : ℂ) * ((2 * (k + 1) : ℕ) : ℂ) =
      ((k + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private lemma concrete_counterexample_discrete :
    ∀ z : ℕ → ℂ,
      (∀ n : ℕ, 1 ≤ n →
        (z n) ^ n = (1 : ℂ) + Complex.exp (Complex.I * (Real.pi : ℂ) * ((n : ℝ) : ℂ))) →
      ¬ ∃ L : ℂ, Filter.Tendsto z Filter.atTop (nhds L) := by
  intro z hz ⟨L, hlim⟩
  have hodd_top : Filter.Tendsto (fun k : ℕ => 2 * k + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k => by dsimp; omega) Filter.tendsto_id
  have hodd_zero : ∀ k : ℕ, z (2 * k + 1) = 0 := by
    intro k
    have hpow := hz (2 * k + 1) (by omega)
    have hcast : (((2 * k + 1 : ℕ) : ℝ) : ℂ) = ((2 * k + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [hcast, exp_I_pi_odd k, add_neg_cancel] at hpow
    exact eq_zero_of_pow_eq_zero hpow
  have hL0 : L = 0 :=
    tendsto_nhds_unique (hlim.comp hodd_top) (tendsto_const_nhds.congr (fun k => (hodd_zero k).symm))
  have heven_top : Filter.Tendsto (fun k : ℕ => 2 * (k + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k => by dsimp; omega) Filter.tendsto_id
  have heven_ge : ∀ k : ℕ, (1 : ℝ) ≤ ‖z (2 * (k + 1))‖ := by
    intro k
    have hpow := hz (2 * (k + 1)) (by omega)
    have hcast : (((2 * (k + 1) : ℕ) : ℝ) : ℂ) = ((2 * (k + 1) : ℕ) : ℂ) := by push_cast; rfl
    rw [hcast, exp_I_pi_even k] at hpow
    have hnorm : ‖z (2 * (k + 1))‖ ^ (2 * (k + 1)) = (2 : ℝ) := by
      have := congrArg norm hpow
      rw [norm_pow] at this
      have h2 : ‖(1 : ℂ) + 1‖ = (2 : ℝ) := by
        rw [show (1 : ℂ) + 1 = (2 : ℂ) by norm_num]
        simp
      linarith
    by_contra hlt
    have hlt' : ‖z (2 * (k + 1))‖ < 1 := not_le.mp hlt
    have hle1 : ‖z (2 * (k + 1))‖ ^ (2 * (k + 1)) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) hlt'.le
    linarith
  have heven_norm_lim : Filter.Tendsto (fun k : ℕ => ‖z (2 * (k + 1))‖) Filter.atTop (nhds 0) := by
    simpa [hL0] using (hlim.comp heven_top).norm
  have h1le0 : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto heven_norm_lim (Filter.Eventually.of_forall heven_ge)
  linarith

private lemma equal_re_oscillation (c₁ c₂ : ℂ) (hre : c₁.re = c₂.re) (him : c₁.im ≠ c₂.im) :
    ¬ ∃ L : ℝ,
      Filter.Tendsto
        (fun t : ℝ => ‖Complex.exp (c₁ * (t : ℂ)) + Complex.exp (c₂ * (t : ℂ))‖ ^ (t⁻¹ : ℝ))
        Filter.atTop (nhds L) := by
  rintro ⟨L, hlim⟩
  set d : ℝ := c₁.im - c₂.im
  have hd : d ≠ 0 := sub_ne_zero.mpr him
  have habs : 0 < |d| := abs_pos.mpr hd
  have hcdiff : c₁ - c₂ = (d : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hre]
    · simp [d]
  have hfactor : ∀ t : ℝ,
      Complex.exp (c₁ * (t : ℂ)) + Complex.exp (c₂ * (t : ℂ)) =
        Complex.exp (c₂ * (t : ℂ)) * (Complex.exp (((d * t : ℝ) : ℂ) * Complex.I) + 1) := by
    intro t
    rw [mul_add, mul_one, ← Complex.exp_add]
    congr 1
    congr 1
    have h1 : ((d * t : ℝ) : ℂ) * Complex.I = (c₁ - c₂) * (t : ℂ) := by
      rw [hcdiff]
      push_cast
      ring
    rw [h1]
    ring
  let lam : ℕ → ℝ := fun k => ((2 * (k : ℝ) + 1) * Real.pi) / |d|
  have hlam_pos : ∀ k : ℕ, 0 < lam k := fun k => by dsimp [lam]; positivity
  have hlam_top : Filter.Tendsto lam Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun k : ℕ => 2 * (k : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 1
        (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
    have h2 : Filter.Tendsto (fun k : ℕ => (2 * (k : ℝ) + 1) * Real.pi) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const Real.pi_pos h1
    exact Filter.Tendsto.atTop_div_const habs h2
  have hlam_zero : ∀ k : ℕ,
      ‖Complex.exp (c₁ * (lam k : ℂ)) + Complex.exp (c₂ * (lam k : ℂ))‖ ^ ((lam k)⁻¹ : ℝ) = 0 := by
    intro k
    rw [hfactor (lam k)]
    have hexp_neg : Complex.exp (((d * lam k : ℝ) : ℂ) * Complex.I) = -1 := by
      rcases lt_or_gt_of_ne hd with hdneg | hdpos
      · have hprod : d * lam k = -((2 * (k : ℝ) + 1) * Real.pi) := by
          dsimp [lam]
          rw [abs_of_neg hdneg]
          field_simp [hdneg.ne]
        rw [hprod]
        have harg : ((-( (2 * (k : ℝ) + 1) * Real.pi) : ℝ) : ℂ) * Complex.I =
            -(Complex.I * (Real.pi : ℂ) * ((2 * k + 1 : ℕ) : ℂ)) := by
          push_cast
          ring
        rw [harg, Complex.exp_neg, exp_I_pi_odd k]
        norm_num
      · have hprod : d * lam k = (2 * (k : ℝ) + 1) * Real.pi := by
          dsimp [lam]
          rw [abs_of_pos hdpos]
          field_simp [hdpos.ne']
        rw [hprod]
        have harg : (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I =
            Complex.I * (Real.pi : ℂ) * ((2 * k + 1 : ℕ) : ℂ) := by
          push_cast
          ring
        rw [harg, exp_I_pi_odd k]
    rw [hexp_neg, neg_add_cancel, mul_zero, norm_zero, Real.zero_rpow (inv_ne_zero (hlam_pos k).ne')]
  have hL0 : L = 0 :=
    tendsto_nhds_unique (hlim.comp hlam_top)
      (tendsto_const_nhds.congr (fun k => (hlam_zero k).symm))
  let mu : ℕ → ℝ := fun k => (2 * ((k + 1 : ℕ) : ℝ) * Real.pi) / |d|
  have hmu_pos : ∀ k : ℕ, 0 < mu k := fun k => by dsimp [mu]; positivity
  have hmu_top : Filter.Tendsto mu Filter.atTop Filter.atTop := by
    have h0 : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have h1 : Filter.Tendsto (fun k : ℕ => 2 * ((k + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) h0
    have h2 : Filter.Tendsto (fun k : ℕ => 2 * ((k + 1 : ℕ) : ℝ) * Real.pi)
        Filter.atTop Filter.atTop := Filter.Tendsto.atTop_mul_const Real.pi_pos h1
    exact Filter.Tendsto.atTop_div_const habs h2
  have hmu_ge : ∀ k : ℕ,
      Real.exp c₂.re ≤
        ‖Complex.exp (c₁ * (mu k : ℂ)) + Complex.exp (c₂ * (mu k : ℂ))‖ ^ ((mu k)⁻¹ : ℝ) := by
    intro k
    rw [hfactor (mu k)]
    have hexp_one : Complex.exp (((d * mu k : ℝ) : ℂ) * Complex.I) = 1 := by
      rcases lt_or_gt_of_ne hd with hdneg | hdpos
      · have hprod : d * mu k = -(2 * ((k + 1 : ℕ) : ℝ) * Real.pi) := by
          dsimp [mu]
          rw [abs_of_neg hdneg]
          field_simp [hdneg.ne]
        rw [hprod]
        have harg : ((-(2 * ((k + 1 : ℕ) : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I =
            -(Complex.I * (Real.pi : ℂ) * ((2 * (k + 1) : ℕ) : ℂ)) := by
          push_cast
          ring
        rw [harg, Complex.exp_neg, exp_I_pi_even k]
        norm_num
      · have hprod : d * mu k = 2 * ((k + 1 : ℕ) : ℝ) * Real.pi := by
          dsimp [mu]
          rw [abs_of_pos hdpos]
          field_simp [hdpos.ne']
        rw [hprod]
        have harg : (((2 * ((k + 1 : ℕ) : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I =
            Complex.I * (Real.pi : ℂ) * ((2 * (k + 1) : ℕ) : ℂ) := by
          push_cast
          ring
        rw [harg, exp_I_pi_even k]
    rw [hexp_one, norm_mul, Complex.norm_exp]
    have hre_mul : (c₂ * (mu k : ℂ)).re = c₂.re * mu k := by
      simp [Complex.mul_re]
    have hnorm2 : ‖(1 : ℂ) + 1‖ = (2 : ℝ) := by
      rw [show (1 : ℂ) + 1 = (2 : ℂ) by norm_num]
      simp
    rw [hre_mul, hnorm2, Real.mul_rpow (Real.exp_pos _).le (by norm_num), ← Real.exp_mul,
      mul_assoc, mul_inv_cancel₀ (hmu_pos k).ne', mul_one]
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((mu k)⁻¹ : ℝ) :=
      Real.one_le_rpow (by norm_num) (inv_nonneg.mpr (hmu_pos k).le)
    nlinarith [Real.exp_pos c₂.re]
  have hge0 : Real.exp c₂.re ≤ L :=
    ge_of_tendsto (hlim.comp hmu_top) (Filter.Eventually.of_forall hmu_ge)
  linarith [Real.exp_pos c₂.re, hL0]

private lemma tendsto_norm_exp_add_exp_of_lt {c₁ c₂ : ℂ} (hlt : c₂.re < c₁.re) :
    Filter.Tendsto
      (fun t : ℝ => ‖Complex.exp (c₁ * (t : ℂ)) + Complex.exp (c₂ * (t : ℂ))‖ ^ (t⁻¹ : ℝ))
      Filter.atTop (nhds (Real.exp c₁.re)) := by
  have hneg : c₂.re - c₁.re < 0 := sub_neg.mpr hlt
  have hdecay : Filter.Tendsto (fun t : ℝ => ‖Complex.exp ((c₂ - c₁) * (t : ℂ))‖)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ => (c₂.re - c₁.re) * t) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg hneg Filter.tendsto_id
    have h2 : Filter.Tendsto (fun t : ℝ => Real.exp ((c₂.re - c₁.re) * t))
        Filter.atTop (nhds 0) := Real.tendsto_exp_atBot.comp h1
    refine h2.congr fun t => ?_
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hsmall : ∀ᶠ t : ℝ in Filter.atTop, ‖Complex.exp ((c₂ - c₁) * (t : ℂ))‖ ≤ (1 / 2 : ℝ) :=
    hdecay.eventually (ge_mem_nhds (by norm_num))
  have hfactor : ∀ t : ℝ,
      ‖Complex.exp (c₁ * (t : ℂ)) + Complex.exp (c₂ * (t : ℂ))‖ =
        Real.exp (c₁.re * t) * ‖(1 : ℂ) + Complex.exp ((c₂ - c₁) * (t : ℂ))‖ := by
    intro t
    have h1 : Complex.exp (c₁ * (t : ℂ)) + Complex.exp (c₂ * (t : ℂ)) =
        Complex.exp (c₁ * (t : ℂ)) * ((1 : ℂ) + Complex.exp ((c₂ - c₁) * (t : ℂ))) := by
      rw [mul_add, mul_one, ← Complex.exp_add]
      congr 1
      congr 1
      ring
    rw [h1, norm_mul, Complex.norm_exp]
    simp [Complex.mul_re]
  have hlow : ∀ᶠ t : ℝ in Filter.atTop,
      Real.exp c₁.re * (1 / 2 : ℝ) ^ (t⁻¹ : ℝ) ≤
        ‖Complex.exp (c₁ * (t : ℂ)) + Complex.exp (c₂ * (t : ℂ))‖ ^ (t⁻¹ : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hsmall] with t ht hw
    rw [hfactor t, Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul,
      mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]
    have hnorm_ge : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + Complex.exp ((c₂ - c₁) * (t : ℂ))‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-Complex.exp ((c₂ - c₁) * (t : ℂ)))
      rw [sub_neg_eq_add, norm_neg, norm_one] at htri
      linarith
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) hnorm_ge (inv_nonneg.mpr ht.le)) (Real.exp_pos _).le
  have hhigh : ∀ᶠ t : ℝ in Filter.atTop,
      ‖Complex.exp (c₁ * (t : ℂ)) + Complex.exp (c₂ * (t : ℂ))‖ ^ (t⁻¹ : ℝ) ≤
        Real.exp c₁.re * (3 / 2 : ℝ) ^ (t⁻¹ : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hsmall] with t ht hw
    rw [hfactor t, Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul,
      mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]
    have hnorm_le : ‖(1 : ℂ) + Complex.exp ((c₂ - c₁) * (t : ℂ))‖ ≤ (3 / 2 : ℝ) := by
      have htri := norm_add_le (1 : ℂ) (Complex.exp ((c₂ - c₁) * (t : ℂ)))
      rw [norm_one] at htri
      linarith
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hnorm_le (inv_nonneg.mpr ht.le)) (Real.exp_pos _).le
  have hlim_low : Filter.Tendsto (fun t : ℝ => Real.exp c₁.re * (1 / 2 : ℝ) ^ (t⁻¹ : ℝ))
      Filter.atTop (nhds (Real.exp c₁.re)) := by
    simpa using (tendsto_const_nhds (x := Real.exp c₁.re)).mul
      (tendsto_const_rpow_inv (by norm_num : (0 : ℝ) < 1 / 2))
  have hlim_high : Filter.Tendsto (fun t : ℝ => Real.exp c₁.re * (3 / 2 : ℝ) ^ (t⁻¹ : ℝ))
      Filter.atTop (nhds (Real.exp c₁.re)) := by
    simpa using (tendsto_const_nhds (x := Real.exp c₁.re)).mul
      (tendsto_const_rpow_inv (by norm_num : (0 : ℝ) < 3 / 2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low hlim_high hlow hhigh

private lemma tropical_dichotomy_positive (c₁ c₂ : ℂ) (h : c₁.re ≠ c₂.re ∨ c₁.im = c₂.im) :
    Filter.Tendsto
      (fun t : ℝ => ‖Complex.exp (c₁ * (t : ℂ)) + Complex.exp (c₂ * (t : ℂ))‖ ^ (t⁻¹ : ℝ))
      Filter.atTop (nhds (max (Real.exp c₁.re) (Real.exp c₂.re))) := by
  rcases lt_trichotomy c₁.re c₂.re with hlt | heq | hgt
  · rw [max_eq_right (Real.exp_le_exp.mpr hlt.le)]
    simpa [add_comm] using tendsto_norm_exp_add_exp_of_lt hlt
  · have him : c₁.im = c₂.im := h.resolve_left (not_not.mpr heq)
    have hc : c₁ = c₂ := Complex.ext heq him
    subst hc
    rw [max_self]
    have hlim : Filter.Tendsto (fun t : ℝ => (2 : ℝ) ^ (t⁻¹ : ℝ) * Real.exp c₁.re)
        Filter.atTop (nhds (Real.exp c₁.re)) := by
      simpa using (tendsto_const_rpow_inv (by norm_num : (0 : ℝ) < 2)).mul
        (tendsto_const_nhds (x := Real.exp c₁.re))
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hsum : Complex.exp (c₁ * (t : ℂ)) + Complex.exp (c₁ * (t : ℂ)) =
        (2 : ℂ) * Complex.exp (c₁ * (t : ℂ)) := by ring
    rw [hsum, norm_mul, Complex.norm_exp]
    have hnorm2 : ‖(2 : ℂ)‖ = (2 : ℝ) := by simp
    have hre_mul : (c₁ * (t : ℂ)).re = c₁.re * t := by simp [Complex.mul_re]
    rw [hnorm2, hre_mul, Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul,
      mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]
  · rw [max_eq_left (Real.exp_le_exp.mpr hgt.le)]
    exact tendsto_norm_exp_add_exp_of_lt hgt

end OMA.Mo499743Proof

theorem OMA.solution : type_of% @OMA.S_mo_499743.main := by
  refine ⟨OMA.Mo499743Proof.classify_isPowerSystem,
    OMA.Mo499743Proof.classify_fullPowerSystem,
    fun x y hx hy => OMA.Mo499743Proof.tendsto_rpow_add_rpow_inv hx hy, ?_, ?_,
    OMA.Mo499743Proof.tropical_dichotomy_positive⟩
  · refine ⟨?_, ?_, OMA.Mo499743Proof.concrete_counterexample_discrete, ?_⟩
    · exact OMA.Mo499743Proof.fullPowerSystem_of_exp (c := 0) (fun t _ => by simp)
    · exact OMA.Mo499743Proof.fullPowerSystem_of_exp (c := Complex.I * (Real.pi : ℂ))
        (fun t _ => rfl)
    · intro r hr ⟨L, hlim⟩
      exact OMA.Mo499743Proof.concrete_counterexample_discrete (fun n => r (n : ℝ)) hr
        ⟨L, hlim.comp tendsto_natCast_atTop_atTop⟩
  · intro c₁ c₂ hre him
    refine ⟨OMA.Mo499743Proof.equal_re_oscillation c₁ c₂ hre him, ?_⟩
    intro r hr ⟨L, hlim⟩
    apply OMA.Mo499743Proof.equal_re_oscillation c₁ c₂ hre him
    refine ⟨‖L‖, hlim.norm.congr' ?_⟩
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hr] with t ht hrt
    rw [← hrt, Real.rpow_rpow_inv (norm_nonneg (r t)) ht.ne']
