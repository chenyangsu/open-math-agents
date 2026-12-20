import OMAStatements.S_mo_401032

namespace OMA.P_mo_401032

open OMA.S_mo_401032
open Filter MeasureTheory Topology
open scoped BigOperators

/-! ## Section 0: Cesaro and Abel summation helpers -/

section CesaroHelpers

private lemma tendsto_cesaro_Icc {a : ℕ → ℝ} {L : ℝ}
    (ha : Tendsto a atTop (nhds L)) :
    Tendsto (fun X : ℕ => (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, a n) atTop (nhds L) := by
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := ha (ε / 2) (half_pos hε)
  set M : ℝ := ∑ n ∈ Finset.Icc 1 N₀, |a n - L|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * M / ε)
  refine ⟨max (max N₀ N₁) 1, fun X hX => ?_⟩
  have hXN₀ : N₀ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXN₁ : N₁ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  rw [Real.dist_eq]
  have hcard : ((Finset.Icc 1 X).card : ℝ) = (X : ℝ) := by
    simp [Nat.card_Icc]
  have hrew : (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, a n - L =
      (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, (a n - L) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, mul_sub,
      inv_mul_cancel_left₀ hXpos.ne']
  rw [hrew, abs_mul, abs_inv, abs_of_pos hXpos]
  have hsplit : Finset.Icc 1 X = Finset.Icc 1 N₀ ∪ Finset.Ioc N₀ X := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 N₀) (Finset.Ioc N₀ X) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hsum_le : |∑ n ∈ Finset.Icc 1 X, (a n - L)| ≤ M + (X : ℝ) * (ε / 2) := by
    calc |∑ n ∈ Finset.Icc 1 X, (a n - L)|
        ≤ ∑ n ∈ Finset.Icc 1 X, |a n - L| := Finset.abs_sum_le_sum_abs _ _
      _ = M + ∑ n ∈ Finset.Ioc N₀ X, |a n - L| := by
          rw [hsplit, Finset.sum_union hdisj]
      _ ≤ M + ∑ _n ∈ Finset.Ioc N₀ X, (ε / 2) := by
          gcongr with n hn
          rw [Finset.mem_Ioc] at hn
          have h := hN₀ n (le_of_lt hn.1)
          rw [Real.dist_eq] at h
          exact h.le
      _ = M + ((Finset.Ioc N₀ X).card : ℝ) * (ε / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M + (X : ℝ) * (ε / 2) := by
          have hc : (Finset.Ioc N₀ X).card ≤ X := by
            rw [Nat.card_Ioc]
            omega
          gcongr
  have hMlt : (X : ℝ)⁻¹ * M < ε / 2 := by
    have hXgt : 2 * M / ε < (X : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hXN₁)
    rw [div_lt_iff₀ hε] at hXgt
    rw [inv_mul_lt_iff₀ hXpos]
    linarith
  calc (X : ℝ)⁻¹ * |∑ n ∈ Finset.Icc 1 X, (a n - L)|
      ≤ (X : ℝ)⁻¹ * (M + (X : ℝ) * (ε / 2)) := by
        exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hXpos.le)
    _ = (X : ℝ)⁻¹ * M + ε / 2 := by
        rw [mul_add, inv_mul_cancel_left₀ hXpos.ne']
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

private lemma sum_sq_abel (c : ℕ → ℝ) (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, (n : ℝ) ^ 2 * c n =
      (X : ℝ) ^ 2 * (∑ n ∈ Finset.Icc 1 X, c n) -
      ∑ k ∈ Finset.range X, (2 * (k : ℝ) + 1) * (∑ n ∈ Finset.Icc 1 k, c n) := by
  induction X with
  | zero => simp
  | succ X ih =>
    have hIcc : Finset.Icc 1 (X + 1) = insert (X + 1) (Finset.Icc 1 X) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : X + 1 ∉ Finset.Icc 1 X := by
      simp
    rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_two_sq_add (X : ℕ) :
    6 * ∑ k ∈ Finset.range X, (2 * (k : ℝ) ^ 2 + (k : ℝ)) =
      (X : ℝ) * ((X : ℝ) - 1) * (4 * (X : ℝ) + 1) := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma tendsto_weighted_sq_of_cesaro {c : ℕ → ℝ} {L : ℝ}
    (hc : Tendsto (fun X : ℕ => (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, c n) atTop (nhds L)) :
    Tendsto (fun X : ℕ => ((X : ℝ) ^ 3)⁻¹ * ∑ n ∈ Finset.Icc 1 X, (n : ℝ) ^ 2 * c n)
      atTop (nhds (L / 3)) := by
  let S : ℕ → ℝ := fun k => ∑ n ∈ Finset.Icc 1 k, c n
  let M : ℕ → ℝ := fun k => (k : ℝ)⁻¹ * S k
  have hrew : ∀ X : ℕ, 1 ≤ X →
      ((X : ℝ) ^ 3)⁻¹ * ∑ n ∈ Finset.Icc 1 X, (n : ℝ) ^ 2 * c n =
        M X - ((X : ℝ) ^ 3)⁻¹ * ∑ k ∈ Finset.range X, (2 * (k : ℝ) ^ 2 + (k : ℝ)) * M k := by
    intro X hX
    have hXne : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [sum_sq_abel c X, mul_sub]
    congr 1
    · simp only [M, S]
      field_simp [hXne]
    · congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases hk : k = 0
      · subst hk; simp [S, M]
      · have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
        simp only [M, S]
        field_simp [hkne]
  have hmain : Tendsto
      (fun X : ℕ => ((X : ℝ) ^ 3)⁻¹ * ∑ k ∈ Finset.range X, (2 * (k : ℝ) ^ 2 + (k : ℝ)) * L)
      atTop (nhds (2 * L / 3)) := by
    have h1 : ∀ X : ℕ, 1 ≤ X →
        ((X : ℝ) ^ 3)⁻¹ * ∑ k ∈ Finset.range X, (2 * (k : ℝ) ^ 2 + (k : ℝ)) * L =
          (1 - (X : ℝ)⁻¹) * (4 + (X : ℝ)⁻¹) / 6 * L := by
      intro X hX
      have hXne : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← Finset.sum_mul]
      have hsum := sum_two_sq_add X
      have hsum' : ∑ k ∈ Finset.range X, (2 * (k : ℝ) ^ 2 + (k : ℝ)) =
          (X : ℝ) * ((X : ℝ) - 1) * (4 * (X : ℝ) + 1) / 6 := by linarith
      rw [hsum']
      field_simp [hXne]
    have hinv : Tendsto (fun X : ℕ => (X : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun X : ℕ => (1 - (X : ℝ)⁻¹) * (4 + (X : ℝ)⁻¹) / 6 * L)
        atTop (nhds ((1 - 0) * (4 + 0) / 6 * L)) :=
      ((((tendsto_const_nhds.sub hinv).mul (tendsto_const_nhds.add hinv)).div_const 6).mul_const L)
    have hval : (1 - (0 : ℝ)) * (4 + 0) / 6 * L = 2 * L / 3 := by ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX using (h1 X hX).symm
  have herr : Tendsto
      (fun X : ℕ => ((X : ℝ) ^ 3)⁻¹ * ∑ k ∈ Finset.range X, (2 * (k : ℝ) ^ 2 + (k : ℝ)) * (M k - L))
      atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hc' := Metric.tendsto_atTop.mp hc (ε / 2) (half_pos hε)
    obtain ⟨K, hK⟩ := hc'
    set B : ℝ := ∑ k ∈ Finset.range K, (2 * (k : ℝ) ^ 2 + (k : ℝ)) * |M k - L|
    have hB : 0 ≤ B := Finset.sum_nonneg (fun k _ => by positivity)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * B / ε)
    refine ⟨max (max K N₁) 1, fun X hX => ?_⟩
    have hXK : K ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hXN₁ : N₁ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
    have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos (pow_pos hXpos 3)]
    have hsplit : Finset.range X = Finset.range K ∪ Finset.Ico K X := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range K) (Finset.Ico K X) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
      omega
    have hbound_tail : ∑ k ∈ Finset.Ico K X, (2 * (k : ℝ) ^ 2 + (k : ℝ)) * |M k - L| ≤
        (ε / 2) * (X : ℝ) ^ 3 := by
      calc ∑ k ∈ Finset.Ico K X, (2 * (k : ℝ) ^ 2 + (k : ℝ)) * |M k - L|
          ≤ ∑ k ∈ Finset.Ico K X, (2 * (k : ℝ) ^ 2 + (k : ℝ)) * (ε / 2) := by
            gcongr with k hk
            rw [Finset.mem_Ico] at hk
            have := hK k hk.1
            rw [Real.dist_eq] at this
            exact this.le
        _ ≤ ∑ k ∈ Finset.range X, (2 * (k : ℝ) ^ 2 + (k : ℝ)) * (ε / 2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => by positivity)
            intro k hk
            simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
            exact hk.2
        _ = (∑ k ∈ Finset.range X, (2 * (k : ℝ) ^ 2 + (k : ℝ))) * (ε / 2) := by
            rw [Finset.sum_mul]
        _ ≤ (X : ℝ) ^ 3 * (ε / 2) := by
            have hsum := sum_two_sq_add X
            have hle : ∑ k ∈ Finset.range X, (2 * (k : ℝ) ^ 2 + (k : ℝ)) ≤ (X : ℝ) ^ 3 := by
              have hXge : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX1
              have hpoly : (X : ℝ) * ((X : ℝ) - 1) * (4 * (X : ℝ) + 1) ≤ 6 * (X : ℝ) ^ 3 := by
                nlinarith [sq_nonneg (X : ℝ)]
              linarith
            exact mul_le_mul_of_nonneg_right hle (half_pos hε).le
        _ = (ε / 2) * (X : ℝ) ^ 3 := mul_comm _ _
    have hsum_abs : |∑ k ∈ Finset.range X, (2 * (k : ℝ) ^ 2 + (k : ℝ)) * (M k - L)| ≤
        B + (ε / 2) * (X : ℝ) ^ 3 := by
      calc |∑ k ∈ Finset.range X, (2 * (k : ℝ) ^ 2 + (k : ℝ)) * (M k - L)|
          ≤ ∑ k ∈ Finset.range X, |(2 * (k : ℝ) ^ 2 + (k : ℝ)) * (M k - L)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range X, (2 * (k : ℝ) ^ 2 + (k : ℝ)) * |M k - L| := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [abs_mul, abs_of_nonneg (by positivity)]
        _ = B + ∑ k ∈ Finset.Ico K X, (2 * (k : ℝ) ^ 2 + (k : ℝ)) * |M k - L| := by
            rw [hsplit, Finset.sum_union hdisj]
        _ ≤ B + (ε / 2) * (X : ℝ) ^ 3 := by linarith
    have hBlt : ((X : ℝ) ^ 3)⁻¹ * B < ε / 2 := by
      have hXge1 : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX1
      have hXsq : (1 : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
      have hXleX3 : (X : ℝ) ≤ (X : ℝ) ^ 3 := by nlinarith
      have hXgt : 2 * B / ε < (X : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hXN₁)
      rw [div_lt_iff₀ hε] at hXgt
      rw [inv_mul_lt_iff₀ (pow_pos hXpos 3)]
      nlinarith
    calc ((X : ℝ) ^ 3)⁻¹ * |∑ k ∈ Finset.range X, (2 * (k : ℝ) ^ 2 + (k : ℝ)) * (M k - L)|
        ≤ ((X : ℝ) ^ 3)⁻¹ * (B + (ε / 2) * (X : ℝ) ^ 3) := by
          exact mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr (pow_pos hXpos 3).le)
      _ = ((X : ℝ) ^ 3)⁻¹ * B + ε / 2 := by
          rw [mul_add, ← mul_assoc, mul_comm (((X : ℝ) ^ 3)⁻¹) (ε / 2), mul_assoc,
            inv_mul_cancel₀ (pow_pos hXpos 3).ne', mul_one]
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  have hsecond : Tendsto
      (fun X : ℕ => ((X : ℝ) ^ 3)⁻¹ * ∑ k ∈ Finset.range X, (2 * (k : ℝ) ^ 2 + (k : ℝ)) * M k)
      atTop (nhds (2 * L / 3)) := by
    have hadd := hmain.add herr
    rw [add_zero] at hadd
    refine hadd.congr (fun X => ?_)
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have hdiff := hc.sub hsecond
  have hval : L - 2 * L / 3 = L / 3 := by ring
  rw [hval] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X hX using (hrew X hX).symm

end CesaroHelpers

/-! ## Section 1: Family-averaged joint mean over independent slopes in `[1, 2]` -/

section FamilyAveraged

private lemma ae_eq_const_natFloor_of_le_one (f : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    (fun t : ℝ => f ⌊t⌋₊) =ᵐ[volume.restrict (Set.uIoc a b)] fun _ => f 0 := by
  have hIoo : (Set.Ioo a b : Set ℝ) =ᵐ[volume] Set.Ioc a b := MeasureTheory.Ioo_ae_eq_Ioc
  rw [Set.uIoc_of_le hab, ← Measure.restrict_congr_set hIoo]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht1 : t < 1 := lt_of_lt_of_le ht.2 hb
  have hfl : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr ht1
  simp [hfl]

private lemma ae_eq_const_natFloor_on_unit (f : ℕ → ℝ) (k : ℕ) {a b : ℝ}
    (h1 : (k : ℝ) ≤ a) (hab : a ≤ b) (h2 : b ≤ (k : ℝ) + 1) :
    (fun t : ℝ => f ⌊t⌋₊) =ᵐ[volume.restrict (Set.uIoc a b)] fun _ => f k := by
  have hIoo : (Set.Ioo a b : Set ℝ) =ᵐ[volume] Set.Ioc a b := MeasureTheory.Ioo_ae_eq_Ioc
  rw [Set.uIoc_of_le hab, ← Measure.restrict_congr_set hIoo]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hk1 : (k : ℝ) ≤ t := le_trans h1 ht.1.le
  have hk2 : t < (k : ℝ) + 1 := lt_of_lt_of_le ht.2 h2
  have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hk1)).mpr ⟨hk1, hk2⟩
  simp [hfl]

private lemma intervalIntegrable_comp_natFloor_aux (f : ℕ → ℝ) :
    ∀ M : ℕ, ∀ a b : ℝ, a ≤ b → b ≤ (M : ℝ) →
      IntervalIntegrable (fun t : ℝ => f ⌊t⌋₊) volume a b := by
  intro M
  induction M with
  | zero =>
    intro a b hab hb
    have h1 : b ≤ 1 := le_trans hb (by norm_num)
    exact (intervalIntegrable_const (c := f 0)).congr_ae
      (ae_eq_const_natFloor_of_le_one f hab h1).symm
  | succ M ih =>
    intro a b hab hb
    by_cases hle : b ≤ (M : ℝ)
    · exact ih a b hab hle
    · push Not at hle
      by_cases ha : (M : ℝ) ≤ a
      · exact (intervalIntegrable_const (c := f M)).congr_ae
          (ae_eq_const_natFloor_on_unit f M ha hab (by simpa using hb)).symm
      · push Not at ha
        exact (ih a M ha.le le_rfl).trans
          ((intervalIntegrable_const (c := f M)).congr_ae
            (ae_eq_const_natFloor_on_unit f M le_rfl hle.le (by simpa using hb)).symm)

private lemma intervalIntegrable_comp_natFloor (f : ℕ → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => f ⌊t⌋₊) volume a b := by
  rcases le_total a b with hab | hba
  · exact intervalIntegrable_comp_natFloor_aux f ⌈b⌉₊ a b hab (Nat.le_ceil b)
  · exact (intervalIntegrable_comp_natFloor_aux f ⌈a⌉₊ b a hba (Nat.le_ceil a)).symm

private lemma intervalIntegrable_comp_natFloor_affine (f : ℕ → ℝ) (β : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    IntervalIntegrable (fun a : ℝ => f ⌊a * (n : ℝ) + β⌋₊) volume 1 2 := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : IntervalIntegrable (fun t : ℝ => f ⌊t + β⌋₊) volume (1 * (n : ℝ)) (2 * (n : ℝ)) := by
    have hbase := (intervalIntegrable_comp_natFloor f (1 * (n : ℝ) + β) (2 * (n : ℝ) + β)).comp_add_right β
    simpa only [add_sub_cancel_right] using hbase
  have h2 := h1.comp_mul_right (c := (n : ℝ))
  have hdiv1 : (1 * (n : ℝ)) / (n : ℝ) = 1 := mul_div_cancel_right₀ 1 hnpos.ne'
  have hdiv2 : (2 * (n : ℝ)) / (n : ℝ) = 2 := mul_div_cancel_right₀ 2 hnpos.ne'
  rw [hdiv1, hdiv2] at h2
  exact h2

private lemma intervalIntegral_comp_natFloor_on_unit (f : ℕ → ℝ) (k : ℕ) {a b : ℝ}
    (h1 : (k : ℝ) ≤ a) (hab : a ≤ b) (h2 : b ≤ (k : ℝ) + 1) :
    ∫ t in a..b, f ⌊t⌋₊ = (b - a) * f k := by
  have hcongr := intervalIntegral.integral_congr_ae_restrict
    (ae_eq_const_natFloor_on_unit f k h1 hab h2)
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]

private lemma intervalIntegral_comp_natFloor_nat (f : ℕ → ℝ) (N n : ℕ) :
    ∫ t in (N : ℝ)..((N + n : ℕ) : ℝ), f ⌊t⌋₊ = ∑ k ∈ Finset.Ico N (N + n), f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_comp_natFloor f (N : ℝ) ((N + n : ℕ) : ℝ))
      (intervalIntegrable_comp_natFloor f ((N + n : ℕ) : ℝ) ((N + (n + 1) : ℕ) : ℝ))
    rw [← hsplit, ih]
    have hcast : ((N + (n + 1) : ℕ) : ℝ) = ((N + n : ℕ) : ℝ) + 1 := by
      push_cast; ring
    rw [hcast, intervalIntegral_comp_natFloor_on_unit f (N + n) le_rfl (by linarith) le_rfl]
    have hsub : ((N + n : ℕ) : ℝ) + 1 - ((N + n : ℕ) : ℝ) = 1 := by ring
    rw [hsub, one_mul, ← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right N n)]

private lemma intervalIntegral_comp_natFloor_affine_eval (f : ℕ → ℝ) (β : ℝ) {n : ℕ}
    (hn : 1 ≤ n) (hβ : 1 ≤ (n : ℤ) + ⌊β⌋) :
    let N₁ : ℕ := ((n : ℤ) + ⌊β⌋).toNat
    ∫ a in (1 : ℝ)..2, f ⌊a * (n : ℝ) + β⌋₊ =
      (n : ℝ)⁻¹ * ((∑ k ∈ Finset.Ico N₁ (N₁ + n), f k) +
        Int.fract β * f (N₁ + n) - Int.fract β * f N₁) := by
  intro N₁
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcomp : ∫ a in (1 : ℝ)..2, f ⌊a * (n : ℝ) + β⌋₊ =
      (n : ℝ)⁻¹ * ∫ t in ((n : ℝ) + β)..(2 * (n : ℝ) + β), f ⌊t⌋₊ := by
    have h := intervalIntegral.integral_comp_mul_add (fun t : ℝ => f ⌊t⌋₊) hnpos.ne' β (a := 1) (b := 2)
    have h1 : (n : ℝ) * 1 + β = (n : ℝ) + β := by ring
    have h2 : (n : ℝ) * 2 + β = 2 * (n : ℝ) + β := by ring
    have h3 : (fun a : ℝ => f ⌊a * (n : ℝ) + β⌋₊) = (fun a : ℝ => f ⌊(n : ℝ) * a + β⌋₊) := by
      ext a; rw [mul_comm]
    rw [h3, h, h1, h2, smul_eq_mul]
  rw [hcomp]
  congr 1
  have hN₁_int : (N₁ : ℤ) = (n : ℤ) + ⌊β⌋ := Int.toNat_of_nonneg (by omega)
  have hN₁_real : (N₁ : ℝ) = (n : ℝ) + (⌊β⌋ : ℝ) := by exact_mod_cast hN₁_int
  have hβ_eq : β = (⌊β⌋ : ℝ) + Int.fract β := (Int.floor_add_fract β).symm
  have ha_eq : (n : ℝ) + β = (N₁ : ℝ) + Int.fract β := by linarith
  have hb_eq : 2 * (n : ℝ) + β = ((N₁ + n : ℕ) : ℝ) + Int.fract β := by
    push_cast; linarith
  rw [ha_eq, hb_eq]
  have hr0 : 0 ≤ Int.fract β := Int.fract_nonneg β
  have hr1 : Int.fract β ≤ 1 := (Int.fract_lt_one β).le
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_comp_natFloor f (N₁ : ℝ) ((N₁ : ℝ) + Int.fract β))
    (intervalIntegrable_comp_natFloor f ((N₁ : ℝ) + Int.fract β) (((N₁ + n : ℕ) : ℝ) + Int.fract β))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_comp_natFloor f (N₁ : ℝ) ((N₁ + n : ℕ) : ℝ))
    (intervalIntegrable_comp_natFloor f ((N₁ + n : ℕ) : ℝ) (((N₁ + n : ℕ) : ℝ) + Int.fract β))
  have hl1 : ∫ t in (N₁ : ℝ)..((N₁ : ℝ) + Int.fract β), f ⌊t⌋₊ = Int.fract β * f N₁ := by
    rw [intervalIntegral_comp_natFloor_on_unit f N₁ le_rfl (by linarith) (by linarith)]
    ring
  have hl2 : ∫ t in ((N₁ + n : ℕ) : ℝ)..(((N₁ + n : ℕ) : ℝ) + Int.fract β), f ⌊t⌋₊ =
      Int.fract β * f (N₁ + n) := by
    rw [intervalIntegral_comp_natFloor_on_unit f (N₁ + n) le_rfl (by linarith) (by linarith)]
    ring
  have hmid := intervalIntegral_comp_natFloor_nat f N₁ n
  linarith

private lemma tendsto_div_of_tendsto_cesaro {f : ℕ → ℝ} {u : ℝ}
    (hf : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, f k) atTop (nhds u)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * f N) atTop (nhds 0) := by
  have hshift : Tendsto (fun N : ℕ => ((N - 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (N - 1), f k)
      atTop (nhds u) :=
    hf.comp (tendsto_sub_atTop_nat 1)
  have hratio : Tendsto (fun N : ℕ => ((N - 1 : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 1) := by
    have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun N : ℕ => 1 - (N : ℝ)⁻¹) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hN, Nat.cast_one]
    field_simp [hNne]
  have hsub := hf.sub (hratio.mul hshift)
  rw [one_mul, sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1ne : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hIcc : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : N ∉ Finset.Icc 1 (N - 1) := by simp; omega
  rw [hIcc, Finset.sum_insert hnotmem]
  field_simp [hNne, hN1ne]
  ring

private lemma tendsto_dyadic_integral {f : ℕ → ℝ} {u : ℝ} (β : ℝ)
    (hf : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, f k) atTop (nhds u)) :
    Tendsto (fun n : ℕ => ∫ a in (1 : ℝ)..2, f ⌊a * (n : ℝ) + β⌋₊) atTop (nhds u) := by
  let M : ℕ → ℝ := fun N => (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, f k
  have hdiv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * f N) atTop (nhds 0) :=
    tendsto_div_of_tendsto_cesaro hf
  let N₁ : ℕ → ℕ := fun n => ((n : ℤ) + ⌊β⌋).toNat
  have hN₁_top : Tendsto N₁ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨(max 0 ((b : ℤ) - ⌊β⌋)).toNat, fun n hn => ?_⟩
    have h1 : (b : ℤ) ≤ (n : ℤ) + ⌊β⌋ := by omega
    exact (Int.le_toNat (by omega)).mpr h1
  have hN₁m1_top : Tendsto (fun n => N₁ n - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp hN₁_top
  have hN₂_top : Tendsto (fun n => N₁ n + n) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun n hn => by omega⟩
  have hN₂m1_top : Tendsto (fun n => N₁ n + n - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp hN₂_top
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlin_ratio : ∀ c : ℝ, Tendsto (fun n : ℕ => (c : ℝ) * (n : ℝ)⁻¹) atTop (nhds 0) := by
    intro c
    simpa using hinv.const_mul c
  have hr2m1 : Tendsto (fun n : ℕ => ((N₁ n + n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 2) := by
    have hlim : Tendsto (fun n : ℕ => 2 + ((⌊β⌋ : ℝ) - 1) * (n : ℝ)⁻¹) atTop (nhds (2 + 0)) :=
      tendsto_const_nhds.add (hlin_ratio _)
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 (2 - ⌊β⌋).toNat)] with n hn
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hβ2 : 2 ≤ (n : ℤ) + ⌊β⌋ := by
      have : (2 - ⌊β⌋).toNat ≤ n := le_trans (le_max_right _ _) hn
      omega
    have hN₁_eq : (N₁ n : ℝ) = (n : ℝ) + (⌊β⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ (n : ℤ) + ⌊β⌋)
    have hge1 : 1 ≤ N₁ n + n := by
      have : 2 ≤ N₁ n := (Int.le_toNat (by omega)).mpr hβ2
      omega
    have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hge1, Nat.cast_add, Nat.cast_one, hN₁_eq]
    field_simp [hnne]
    ring
  have hr1m1 : Tendsto (fun n : ℕ => ((N₁ n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    have hlim : Tendsto (fun n : ℕ => 1 + ((⌊β⌋ : ℝ) - 1) * (n : ℝ)⁻¹) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (hlin_ratio _)
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 (2 - ⌊β⌋).toNat)] with n hn
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hβ2 : 2 ≤ (n : ℤ) + ⌊β⌋ := by
      have : (2 - ⌊β⌋).toNat ≤ n := le_trans (le_max_right _ _) hn
      omega
    have hN₁_eq : (N₁ n : ℝ) = (n : ℝ) + (⌊β⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ (n : ℤ) + ⌊β⌋)
    have hge1 : 1 ≤ N₁ n := by
      have : 2 ≤ N₁ n := (Int.le_toNat (by omega)).mpr hβ2
      omega
    have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hge1, Nat.cast_one, hN₁_eq]
    field_simp [hnne]
    ring
  have hr2 : Tendsto (fun n : ℕ => ((N₁ n + n : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 2) := by
    have hlim : Tendsto (fun n : ℕ => 2 + (⌊β⌋ : ℝ) * (n : ℝ)⁻¹) atTop (nhds (2 + 0)) :=
      tendsto_const_nhds.add (hlin_ratio _)
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 (2 - ⌊β⌋).toNat)] with n hn
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hβ2 : 2 ≤ (n : ℤ) + ⌊β⌋ := by
      have : (2 - ⌊β⌋).toNat ≤ n := le_trans (le_max_right _ _) hn
      omega
    have hN₁_eq : (N₁ n : ℝ) = (n : ℝ) + (⌊β⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ (n : ℤ) + ⌊β⌋)
    have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_add, hN₁_eq]
    field_simp [hnne]
    ring
  have hr1 : Tendsto (fun n : ℕ => (N₁ n : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    have hlim : Tendsto (fun n : ℕ => 1 + (⌊β⌋ : ℝ) * (n : ℝ)⁻¹) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (hlin_ratio _)
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 (2 - ⌊β⌋).toNat)] with n hn
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hβ2 : 2 ≤ (n : ℤ) + ⌊β⌋ := by
      have : (2 - ⌊β⌋).toNat ≤ n := le_trans (le_max_right _ _) hn
      omega
    have hN₁_eq : (N₁ n : ℝ) = (n : ℝ) + (⌊β⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ (n : ℤ) + ⌊β⌋)
    have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hN₁_eq]
    field_simp [hnne]
  have hcomb : Tendsto
      (fun n : ℕ =>
        (((N₁ n + n - 1 : ℕ) : ℝ) / (n : ℝ)) * M (N₁ n + n - 1) -
        (((N₁ n - 1 : ℕ) : ℝ) / (n : ℝ)) * M (N₁ n - 1) +
        Int.fract β * ((((N₁ n + n : ℕ) : ℝ) / (n : ℝ)) * (((N₁ n + n : ℕ) : ℝ)⁻¹ * f (N₁ n + n))) -
        Int.fract β * (((N₁ n : ℝ) / (n : ℝ)) * ((N₁ n : ℝ)⁻¹ * f (N₁ n))))
      atTop (nhds (2 * u - 1 * u + Int.fract β * (2 * 0) - Int.fract β * (1 * 0))) := by
    exact (((hr2m1.mul (hf.comp hN₂m1_top)).sub (hr1m1.mul (hf.comp hN₁m1_top))).add
      ((hr2.mul (hdiv.comp hN₂_top)).const_mul (Int.fract β))).sub
      ((hr1.mul (hdiv.comp hN₁_top)).const_mul (Int.fract β))
  have hval : 2 * u - 1 * u + Int.fract β * (2 * 0) - Int.fract β * (1 * 0) = u := by ring
  rw [hval] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 (2 - ⌊β⌋).toNat)] with n hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hβ2 : 2 ≤ (n : ℤ) + ⌊β⌋ := by
    have : (2 - ⌊β⌋).toNat ≤ n := le_trans (le_max_right _ _) hn
    omega
  have hN₁_ge2 : 2 ≤ N₁ n := (Int.le_toNat (by omega)).mpr hβ2
  have heval := intervalIntegral_comp_natFloor_affine_eval f β (n := n) (by omega) (by omega)
  dsimp only at heval
  rw [heval]
  have hIco : ∑ k ∈ Finset.Ico (N₁ n) (N₁ n + n), f k =
      (∑ k ∈ Finset.Icc 1 (N₁ n + n - 1), f k) - (∑ k ∈ Finset.Icc 1 (N₁ n - 1), f k) := by
    have hunion : Finset.Icc 1 (N₁ n + n - 1) =
        Finset.Icc 1 (N₁ n - 1) ∪ Finset.Ico (N₁ n) (N₁ n + n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Icc 1 (N₁ n - 1)) (Finset.Ico (N₁ n) (N₁ n + n)) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2
      omega
    rw [hunion, Finset.sum_union hdisj]
    ring
  rw [hIco]
  have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1ne : (N₁ n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1m1ne : ((N₁ n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2ne : ((N₁ n + n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2m1ne : ((N₁ n + n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [M]
  field_simp [hnne, h1ne, h1m1ne, h2ne, h2m1ne]
  ring

private lemma part1_family_averaged (f g : ℕ → ℝ) (u v β₁ β₂ : ℝ)
    (hf : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, f k) atTop (nhds u))
    (hg : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, g k) atTop (nhds v)) :
    Tendsto
      (fun X : ℕ =>
        ∫ a₁ in (1 : ℝ)..2, ∫ a₂ in (1 : ℝ)..2,
          (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
            f ⌊a₁ * (n : ℝ) + β₁⌋₊ * g ⌊a₂ * (n : ℝ) + β₂⌋₊)
      atTop (nhds (u * v)) := by
  have hA := tendsto_dyadic_integral β₁ hf
  have hB := tendsto_dyadic_integral β₂ hg
  have hces := tendsto_cesaro_Icc (hA.mul hB)
  refine hces.congr (fun X => ?_)
  have hinner : ∀ a₁ : ℝ,
      ∫ a₂ in (1 : ℝ)..2,
        (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
          f ⌊a₁ * (n : ℝ) + β₁⌋₊ * g ⌊a₂ * (n : ℝ) + β₂⌋₊ =
      (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
        f ⌊a₁ * (n : ℝ) + β₁⌋₊ * (∫ a₂ in (1 : ℝ)..2, g ⌊a₂ * (n : ℝ) + β₂⌋₊) := by
    intro a₁
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [intervalIntegral.integral_const_mul]
    · intro n hn
      rw [Finset.mem_Icc] at hn
      exact (intervalIntegrable_comp_natFloor_affine g β₂ hn.1).const_mul _
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [intervalIntegral.integral_mul_const]
  · intro n hn
    rw [Finset.mem_Icc] at hn
    exact (intervalIntegrable_comp_natFloor_affine f β₁ hn.1).mul_const _

end FamilyAveraged

/-! ## Section 2: Dependent-slope obstruction for the motivating von Mangoldt sum -/

section VonMangoldtObstruction

private lemma irrational_four_sub_sqrt_two : Irrational (4 - Real.sqrt 2) := by
  intro ⟨q, hq⟩
  apply irrational_sqrt_two
  refine ⟨4 - q, ?_⟩
  push_cast
  linarith

private lemma sqrt_two_ne_four_sub_sqrt_two : Real.sqrt 2 ≠ 4 - Real.sqrt 2 := by
  intro h
  have h1 : Real.sqrt 2 = 2 := by linarith
  have h2 : (Real.sqrt 2) ^ 2 = 4 := by rw [h1]; norm_num
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
  norm_num at h2

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  have : Real.sqrt 1 < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  simpa using this

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  have : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

private lemma floor_sqrt_two_add_floor_four_sub (n : ℕ) (hn : 1 ≤ n) :
    ⌊Real.sqrt 2 * (n : ℝ)⌋₊ + ⌊(4 - Real.sqrt 2) * (n : ℝ)⌋₊ = 4 * n - 1 := by
  set a : ℕ := ⌊Real.sqrt 2 * (n : ℝ)⌋₊
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ha_le : (a : ℝ) ≤ Real.sqrt 2 * (n : ℝ) :=
    Nat.floor_le (mul_nonneg (Real.sqrt_nonneg 2) (Nat.cast_nonneg n))
  have ha_ne : (a : ℝ) ≠ Real.sqrt 2 * (n : ℝ) := by
    intro h
    apply irrational_sqrt_two
    refine ⟨(a : ℚ) / (n : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff hn_pos.ne']
    exact h
  have ha_lt : (a : ℝ) < Real.sqrt 2 * (n : ℝ) := lt_of_le_of_ne ha_le ha_ne
  have ha_ub : Real.sqrt 2 * (n : ℝ) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  have ha_lt_2n : a < 2 * n := by
    have h2n : Real.sqrt 2 * (n : ℝ) < (2 * n : ℕ) := by
      push_cast; nlinarith [sqrt_two_lt_two]
    exact_mod_cast lt_trans ha_lt h2n
  have hle4n : a + 1 ≤ 4 * n := by omega
  have hb_eq : ⌊(4 - Real.sqrt 2) * (n : ℝ)⌋₊ = 4 * n - 1 - a := by
    rw [Nat.floor_eq_iff]
    · have hcast : ((4 * n - 1 - a : ℕ) : ℝ) = 4 * (n : ℝ) - 1 - (a : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
      rw [hcast]
      constructor <;> linarith
    · nlinarith [sqrt_two_lt_two]
  rw [hb_eq]
  omega

private lemma vonMangoldt_le_log (m : ℕ) :
    ArithmeticFunction.vonMangoldt m ≤ Real.log (m : ℝ) := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ArithmeticFunction.vonMangoldt_apply]
    split_ifs with hpp
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.minFac_pos m))
        (Nat.cast_le.mpr (Nat.minFac_le (Nat.pos_of_ne_zero hm)))
    · exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm))

private lemma even_isPrimePow_eq_two_pow {m : ℕ} (heven : 2 ∣ m)
    (hΛ : ArithmeticFunction.vonMangoldt m ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ m = 2 ^ k := by
  have hpp : IsPrimePow m := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, k, hp, hk, rfl⟩ := hpp
  have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow heven
  have hp2 : p = 2 := ((Nat.dvd_prime hp).mp h2p).resolve_left (by norm_num) |>.symm
  subst hp2
  exact ⟨k, hk, rfl⟩

private lemma strictMono_floor_mul {α : ℝ} (hα : 1 < α) :
    StrictMono (fun n : ℕ => ⌊α * (n : ℝ)⌋₊) := by
  intro m n hmn
  have hmn1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
  have h1 : α * (m : ℝ) + 1 < α * (n : ℝ) := by nlinarith
  have h2 : ⌊α * (m : ℝ)⌋₊ + 1 = ⌊α * (m : ℝ) + 1⌋₊ := by
    rw [Nat.floor_add_one (mul_nonneg (by linarith) (Nat.cast_nonneg m))]
  have h3 : ⌊α * (m : ℝ) + 1⌋₊ ≤ ⌊α * (n : ℝ)⌋₊ := Nat.floor_mono h1.le
  dsimp only
  omega

open Classical in
private lemma card_filter_floor_two_pow_le {α : ℝ} (hα1 : 1 < α) (hα4 : α ≤ 4) (X : ℕ) :
    ((Finset.Icc 1 X).filter (fun n : ℕ => ∃ k : ℕ, 1 ≤ k ∧ ⌊α * (n : ℝ)⌋₊ = 2 ^ k)).card ≤
      Nat.log 2 (4 * X) := by
  let S := (Finset.Icc 1 X).filter (fun n : ℕ => ∃ k : ℕ, 1 ≤ k ∧ ⌊α * (n : ℝ)⌋₊ = 2 ^ k)
  let T := (Finset.Icc 1 (Nat.log 2 (4 * X))).image (fun k => 2 ^ k)
  have hsub : S.image (fun n : ℕ => ⌊α * (n : ℝ)⌋₊) ⊆ T := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨n, hn, rfl⟩ := hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnX⟩, k, hk1, hpow⟩ := hn
    rw [Finset.mem_image]
    refine ⟨k, ?_, hpow.symm⟩
    rw [Finset.mem_Icc]
    refine ⟨hk1, Nat.le_log_of_pow_le (by norm_num) ?_⟩
    rw [← hpow]
    have hle : α * (n : ℝ) ≤ (4 * X : ℕ) := by
      push_cast
      have : (n : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hnX
      nlinarith
    exact Nat.floor_le_of_le hle
  have hinj : Function.Injective (fun n : ℕ => ⌊α * (n : ℝ)⌋₊) :=
    (strictMono_floor_mul hα1).injective
  calc S.card = (S.image (fun n : ℕ => ⌊α * (n : ℝ)⌋₊)).card :=
        (Finset.card_image_of_injective S hinj).symm
    _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (Nat.log 2 (4 * X))).card := Finset.card_image_le
    _ = Nat.log 2 (4 * X) := by simp [Nat.card_Icc]

open Classical in
private lemma part3_vonMangoldt_obstruction :
    Irrational (Real.sqrt 2) ∧ Irrational (4 - Real.sqrt 2) ∧
      Real.sqrt 2 ≠ 4 - Real.sqrt 2 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
        ∑ n ∈ Finset.Icc 1 X,
          ArithmeticFunction.vonMangoldt ⌊Real.sqrt 2 * (n : ℝ)⌋₊ *
          ArithmeticFunction.vonMangoldt ⌊(4 - Real.sqrt 2) * (n : ℝ)⌋₊
          ≤ C * (Real.log (X : ℝ)) ^ 2 := by
  refine ⟨irrational_sqrt_two, irrational_four_sub_sqrt_two, sqrt_two_ne_four_sub_sqrt_two,
    18, by norm_num, fun X hX => ?_⟩
  let a : ℕ → ℕ := fun n => ⌊Real.sqrt 2 * (n : ℝ)⌋₊
  let b : ℕ → ℕ := fun n => ⌊(4 - Real.sqrt 2) * (n : ℝ)⌋₊
  let S₁ := (Finset.Icc 1 X).filter (fun n : ℕ => ∃ k : ℕ, 1 ≤ k ∧ a n = 2 ^ k)
  let S₂ := (Finset.Icc 1 X).filter (fun n : ℕ => ∃ k : ℕ, 1 ≤ k ∧ b n = 2 ^ k)
  have hsupp : ∀ n ∈ Finset.Icc 1 X,
      ArithmeticFunction.vonMangoldt (a n) * ArithmeticFunction.vonMangoldt (b n) ≠ 0 →
      n ∈ S₁ ∪ S₂ := by
    intro n hn hne
    rw [Finset.mem_Icc] at hn
    have hΛa : ArithmeticFunction.vonMangoldt (a n) ≠ 0 := left_ne_zero_of_mul hne
    have hΛb : ArithmeticFunction.vonMangoldt (b n) ≠ 0 := right_ne_zero_of_mul hne
    have hsum : a n + b n = 4 * n - 1 := floor_sqrt_two_add_floor_four_sub n hn.1
    have hpar : 2 ∣ a n ∨ 2 ∣ b n := by omega
    rw [Finset.mem_union]
    rcases hpar with ha2 | hb2
    · left
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨hn, even_isPrimePow_eq_two_pow ha2 hΛa⟩
    · right
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨hn, even_isPrimePow_eq_two_pow hb2 hΛb⟩
  have hterm : ∀ n ∈ S₁ ∪ S₂,
      ArithmeticFunction.vonMangoldt (a n) * ArithmeticFunction.vonMangoldt (b n) ≤
        Real.log 2 * Real.log (4 * (X : ℝ)) := by
    intro n hn
    have h4X_pos : (0 : ℝ) < 4 * (X : ℝ) := by positivity
    have hlog4X_nonneg : 0 ≤ Real.log (4 * (X : ℝ)) :=
      Real.log_nonneg (by have : (2 : ℝ) ≤ X := Nat.cast_le.mpr hX; linarith)
    have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have ha_le : (a n : ℝ) ≤ 4 * (X : ℝ) := by
      have hnX : n ≤ X := by
        rw [Finset.mem_union] at hn
        rcases hn with h | h <;> exact ((Finset.mem_filter.mp h).1 |> Finset.mem_Icc.mp).2
      have h1 : (a n : ℝ) ≤ Real.sqrt 2 * (n : ℝ) :=
        Nat.floor_le (mul_nonneg (Real.sqrt_nonneg 2) (Nat.cast_nonneg n))
      have h2 : (n : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hnX
      nlinarith [sqrt_two_lt_two]
    have hb_le : (b n : ℝ) ≤ 4 * (X : ℝ) := by
      have hnX : n ≤ X := by
        rw [Finset.mem_union] at hn
        rcases hn with h | h <;> exact ((Finset.mem_filter.mp h).1 |> Finset.mem_Icc.mp).2
      have h1 : (b n : ℝ) ≤ (4 - Real.sqrt 2) * (n : ℝ) :=
        Nat.floor_le (mul_nonneg (by linarith [sqrt_two_lt_two]) (Nat.cast_nonneg n))
      have h2 : (n : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hnX
      nlinarith [one_lt_sqrt_two]
    have hΛ_le : ∀ m : ℕ, (m : ℝ) ≤ 4 * (X : ℝ) →
        ArithmeticFunction.vonMangoldt m ≤ Real.log (4 * (X : ℝ)) := by
      intro m hm
      by_cases hm0 : m = 0
      · subst hm0; simpa using hlog4X_nonneg
      · exact (vonMangoldt_le_log m).trans
          (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)) hm)
    rw [Finset.mem_union] at hn
    rcases hn with h1 | h2
    · obtain ⟨_, k, hk, hak⟩ := Finset.mem_filter.mp h1
      have hΛa : ArithmeticFunction.vonMangoldt (a n) = Real.log 2 := by
        rw [hak, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
        norm_num
      rw [hΛa]
      exact mul_le_mul_of_nonneg_left (hΛ_le (b n) hb_le) hlog2_nonneg
    · obtain ⟨_, k, hk, hbk⟩ := Finset.mem_filter.mp h2
      have hΛb : ArithmeticFunction.vonMangoldt (b n) = Real.log 2 := by
        rw [hbk, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
        norm_num
      rw [hΛb, mul_comm]
      exact mul_le_mul_of_nonneg_left (hΛ_le (a n) ha_le) hlog2_nonneg
  have hsub_union : S₁ ∪ S₂ ⊆ Finset.Icc 1 X :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_eq :
      ∑ n ∈ Finset.Icc 1 X,
        ArithmeticFunction.vonMangoldt (a n) * ArithmeticFunction.vonMangoldt (b n) =
      ∑ n ∈ S₁ ∪ S₂,
        ArithmeticFunction.vonMangoldt (a n) * ArithmeticFunction.vonMangoldt (b n) := by
    symm
    refine Finset.sum_subset hsub_union (fun n hn hnot => ?_)
    by_contra hne
    exact hnot (hsupp n hn hne)
  have hcard1 : S₁.card ≤ Nat.log 2 (4 * X) :=
    card_filter_floor_two_pow_le one_lt_sqrt_two (by linarith [sqrt_two_lt_two]) X
  have hcard2 : S₂.card ≤ Nat.log 2 (4 * X) :=
    card_filter_floor_two_pow_le (by linarith [sqrt_two_lt_two]) (by linarith [one_lt_sqrt_two]) X
  have hcard_union : ((S₁ ∪ S₂).card : ℝ) ≤ 2 * (Nat.log 2 (4 * X) : ℝ) := by
    have h1 : (S₁ ∪ S₂).card ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    have h2 : S₁.card + S₂.card ≤ 2 * Nat.log 2 (4 * X) := by omega
    exact_mod_cast le_trans h1 h2
  have hnatlog_le : (Nat.log 2 (4 * X) : ℝ) * Real.log 2 ≤ Real.log (4 * (X : ℝ)) := by
    have hpow : (2 : ℕ) ^ Nat.log 2 (4 * X) ≤ 4 * X := Nat.pow_log_le_self 2 (by omega)
    have hpowR : ((2 : ℝ) ^ Nat.log 2 (4 * X)) ≤ 4 * (X : ℝ) := by exact_mod_cast hpow
    have hlog := Real.log_le_log (by positivity) hpowR
    rwa [Real.log_pow] at hlog
  have hlog4X_le : Real.log (4 * (X : ℝ)) ≤ 3 * Real.log (X : ℝ) := by
    have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
    have hlog2_le : Real.log 2 ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hX)
    rw [Real.log_mul (by norm_num) hXpos.ne']
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    linarith
  have hlogX_nonneg : 0 ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hlog4X_nonneg : 0 ≤ Real.log (4 * (X : ℝ)) :=
    Real.log_nonneg (by have : (2 : ℝ) ≤ X := Nat.cast_le.mpr hX; linarith)
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc ∑ n ∈ Finset.Icc 1 X,
        ArithmeticFunction.vonMangoldt (a n) * ArithmeticFunction.vonMangoldt (b n)
      = ∑ n ∈ S₁ ∪ S₂,
        ArithmeticFunction.vonMangoldt (a n) * ArithmeticFunction.vonMangoldt (b n) := hsum_eq
    _ ≤ ∑ _n ∈ S₁ ∪ S₂, (Real.log 2 * Real.log (4 * (X : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = ((S₁ ∪ S₂).card : ℝ) * (Real.log 2 * Real.log (4 * (X : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (Nat.log 2 (4 * X) : ℝ)) * (Real.log 2 * Real.log (4 * (X : ℝ))) := by
        exact mul_le_mul_of_nonneg_right hcard_union (mul_nonneg hlog2_nonneg hlog4X_nonneg)
    _ = 2 * ((Nat.log 2 (4 * X) : ℝ) * Real.log 2) * Real.log (4 * (X : ℝ)) := by ring
    _ ≤ 2 * Real.log (4 * (X : ℝ)) * Real.log (4 * (X : ℝ)) := by
        nlinarith [hnatlog_le, hlog4X_nonneg]
    _ ≤ 18 * (Real.log (X : ℝ)) ^ 2 := by
        nlinarith [hlog4X_le, hlogX_nonneg, hlog4X_nonneg]

end VonMangoldtObstruction

/-! ## Section 3: Fixed rationally-independent slopes — joint Euler totient asymptotics -/

section JointTotient

/-! ### Step 3.1: 2D Weyl equidistribution on `UnitAddCircle` -/

private lemma linIndep_int_of_rat {α₁ α₂ : ℝ}
    (hlin : LinearIndependent ℚ ![(1 : ℝ), α₁, α₂])
    {c₀ c₁ c₂ : ℤ} (h : (c₀ : ℝ) + (c₁ : ℝ) * α₁ + (c₂ : ℝ) * α₂ = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have hsum : ∑ i : Fin 3, (![(c₀ : ℚ), (c₁ : ℚ), (c₂ : ℚ)] i) • (![(1 : ℝ), α₁, α₂] i) = 0 := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Rat.smul_def, Rat.cast_intCast, mul_one]
    exact h
  have hall := Fintype.linearIndependent_iff.mp hlin ![(c₀ : ℚ), (c₁ : ℚ), (c₂ : ℚ)] hsum
  have h0 : (c₀ : ℚ) = 0 := hall 0
  have h1 : (c₁ : ℚ) = 0 := hall 1
  have h2 : (c₂ : ℚ) = 0 := hall 2
  exact ⟨Int.cast_eq_zero.mp h0, Int.cast_eq_zero.mp h1, Int.cast_eq_zero.mp h2⟩

private lemma scaled_not_int {α₁ α₂ : ℝ}
    (hlin : LinearIndependent ℚ ![(1 : ℝ), α₁, α₂])
    {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {k₁ k₂ : ℤ} (hk : k₁ ≠ 0 ∨ k₂ ≠ 0) :
    ∀ m : ℤ, (k₁ : ℝ) * (α₁ / (d₁ : ℝ)) + (k₂ : ℝ) * (α₂ / (d₂ : ℝ)) ≠ (m : ℝ) := by
  intro m hm
  have hd1 : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2 : (d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0 : (((-m * (d₁ : ℤ) * (d₂ : ℤ)) : ℤ) : ℝ) +
      (((k₁ * (d₂ : ℤ)) : ℤ) : ℝ) * α₁ +
      (((k₂ * (d₁ : ℤ)) : ℤ) : ℝ) * α₂ = 0 := by
    have hmul := congrArg (fun x : ℝ => x * ((d₁ : ℝ) * (d₂ : ℝ))) hm
    push_cast
    field_simp [hd1, hd2] at hmul
    linarith
  obtain ⟨_, h1, h2⟩ := linIndep_int_of_rat hlin h0
  rcases hk with hk1 | hk2
  · exact hk1 ((mul_eq_zero.mp h1).resolve_right (by omega))
  · exact hk2 ((mul_eq_zero.mp h2).resolve_right (by omega))

private lemma tendsto_avg_fourier_prod {θ₁ θ₂ γ₁ γ₂ : ℝ} {k₁ k₂ : ℤ}
    (hne : ∀ m : ℤ, (k₁ : ℝ) * θ₁ + (k₂ : ℝ) * θ₂ ≠ (m : ℝ)) :
    Tendsto
      (fun X : ℕ =>
        ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
          fourier (T := (1 : ℝ)) k₁ ((θ₁ * (n : ℝ) + γ₁ : ℝ) : UnitAddCircle) *
          fourier (T := (1 : ℝ)) k₂ ((θ₂ * (n : ℝ) + γ₂ : ℝ) : UnitAddCircle))
      atTop (nhds 0) := by
  let φ : ℝ := (k₁ : ℝ) * θ₁ + (k₂ : ℝ) * θ₂
  let ψ : ℝ := (k₁ : ℝ) * γ₁ + (k₂ : ℝ) * γ₂
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * φ)
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * ψ)
  have hz_ne : z ≠ 1 := by
    intro hz1
    rw [Complex.exp_eq_one_iff] at hz1
    obtain ⟨m, hm⟩ := hz1
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hEqC : (φ : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ h2piI
      calc 2 * (Real.pi : ℂ) * Complex.I * (φ : ℂ)
          = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
        _ = 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) := mul_comm _ _
    have hEqR : φ = (m : ℝ) := by exact_mod_cast hEqC
    exact hne m hEqR
  have hz_norm : ‖z‖ = 1 := by
    have : 2 * (Real.pi : ℂ) * Complex.I * (φ : ℂ) = ((2 * Real.pi * φ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show z = Complex.exp (((2 * Real.pi * φ : ℝ) : ℂ) * Complex.I) by exact congrArg Complex.exp this]
    exact Complex.norm_exp_ofReal_mul_I _
  have hw_norm : ‖w‖ = 1 := by
    have : 2 * (Real.pi : ℂ) * Complex.I * (ψ : ℂ) = ((2 * Real.pi * ψ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show w = Complex.exp (((2 * Real.pi * ψ : ℝ) : ℂ) * Complex.I) by exact congrArg Complex.exp this]
    exact Complex.norm_exp_ofReal_mul_I _
  have hterm : ∀ n : ℕ,
      fourier (T := (1 : ℝ)) k₁ ((θ₁ * (n : ℝ) + γ₁ : ℝ) : UnitAddCircle) *
      fourier (T := (1 : ℝ)) k₂ ((θ₂ * (n : ℝ) + γ₂ : ℝ) : UnitAddCircle) = w * z ^ n := by
    intro n
    rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    simp only [φ, ψ, Complex.ofReal_one, div_one]
    push_cast
    ring
  have hbound : ∀ X : ℕ, ‖((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
      fourier (T := (1 : ℝ)) k₁ ((θ₁ * (n : ℝ) + γ₁ : ℝ) : UnitAddCircle) *
      fourier (T := (1 : ℝ)) k₂ ((θ₂ * (n : ℝ) + γ₂ : ℝ) : UnitAddCircle)‖ ≤
      (X : ℝ)⁻¹ * (2 / ‖z - 1‖) := by
    intro X
    simp_rw [hterm]
    have hsum_eq : ∑ n ∈ Finset.Icc 1 X, w * z ^ n = w * z * ∑ j ∈ Finset.range X, z ^ j := by
      rw [← Finset.mul_sum]
      have hbij : ∑ n ∈ Finset.Icc 1 X, z ^ n = z * ∑ j ∈ Finset.range X, z ^ j := by
        induction X with
        | zero => simp
        | succ X ih =>
          have hIcc : Finset.Icc 1 (X + 1) = insert (X + 1) (Finset.Icc 1 X) := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnm : X + 1 ∉ Finset.Icc 1 X := by simp
          rw [hIcc, Finset.sum_insert hnm, ih, Finset.sum_range_succ, mul_add, pow_succ']
          ring
      rw [hbij, mul_assoc]
    rw [hsum_eq, geom_sum_eq hz_ne, norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_mul,
      hw_norm, hz_norm, one_mul, one_mul, norm_div]
    gcongr
    calc ‖z ^ X - 1‖ ≤ ‖z ^ X‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ X + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hz_norm, one_pow]; norm_num
  have hlim0 : Tendsto (fun X : ℕ => (X : ℝ)⁻¹ * (2 / ‖z - 1‖)) atTop (nhds 0) := by
    have hinv : Tendsto (fun X : ℕ => (X : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using hinv.mul_const (2 / ‖z - 1‖)
  exact squeeze_zero_norm hbound hlim0

private lemma integral_fourier_unit (k : ℤ) :
    ∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) k x = if k = 0 then (1 : ℂ) else 0 := by
  have hfc := fourierCoeff_fourier (T := (1 : ℝ)) k
  have h0 := congrFun hfc 0
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, Pi.single_apply,
    AddCircle.integral_haarAddCircle, inv_one, one_smul] at h0
  rw [eq_comm] at h0
  simpa [eq_comm] using h0

private lemma exists_fourier_poly_approx (f : C(UnitAddCircle, ℂ)) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℤ →₀ ℂ,
      ∀ x : UnitAddCircle,
        ‖f x - ∑ k ∈ c.support, c k * fourier (T := (1 : ℝ)) k x‖ < η := by
  have hmem : f ∈ (Submodule.span ℂ (Set.range (@fourier 1))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]
    trivial
  change f ∈ closure (Submodule.span ℂ (Set.range (@fourier 1)) : Set C(UnitAddCircle, ℂ)) at hmem
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨g, hg, hdist⟩ := hmem η hη
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hg
  obtain ⟨c, rfl⟩ := hg
  refine ⟨c, fun x => ?_⟩
  have hpt : dist (f x) ((c.sum fun k a => a • fourier (T := (1 : ℝ)) k) x) ≤
      dist f (c.sum fun k a => a • fourier (T := (1 : ℝ)) k) :=
    ContinuousMap.dist_apply_le_dist x
  have hlt : dist (f x) ((c.sum fun k a => a • fourier (T := (1 : ℝ)) k) x) < η :=
    lt_of_le_of_lt hpt hdist
  rw [dist_eq_norm] at hlt
  simpa [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul] using hlt

private lemma tendsto_avg_poly_prod {θ₁ θ₂ γ₁ γ₂ : ℝ}
    (hind : ∀ k₁ k₂ : ℤ, k₁ ≠ 0 ∨ k₂ ≠ 0 →
      ∀ m : ℤ, (k₁ : ℝ) * θ₁ + (k₂ : ℝ) * θ₂ ≠ (m : ℝ))
    (c₁ c₂ : ℤ →₀ ℂ) :
    Tendsto
      (fun X : ℕ =>
        ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
          (∑ k₁ ∈ c₁.support, c₁ k₁ * fourier (T := (1 : ℝ)) k₁ ((θ₁ * (n : ℝ) + γ₁ : ℝ) : UnitAddCircle)) *
          (∑ k₂ ∈ c₂.support, c₂ k₂ * fourier (T := (1 : ℝ)) k₂ ((θ₂ * (n : ℝ) + γ₂ : ℝ) : UnitAddCircle)))
      atTop (nhds (c₁ 0 * c₂ 0)) := by
  have hrew : ∀ X : ℕ,
      ((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
        (∑ k₁ ∈ c₁.support, c₁ k₁ * fourier (T := (1 : ℝ)) k₁ ((θ₁ * (n : ℝ) + γ₁ : ℝ) : UnitAddCircle)) *
        (∑ k₂ ∈ c₂.support, c₂ k₂ * fourier (T := (1 : ℝ)) k₂ ((θ₂ * (n : ℝ) + γ₂ : ℝ) : UnitAddCircle)) =
      ∑ p ∈ c₁.support ×ˢ c₂.support,
        (c₁ p.1 * c₂ p.2) *
          (((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
            fourier (T := (1 : ℝ)) p.1 ((θ₁ * (n : ℝ) + γ₁ : ℝ) : UnitAddCircle) *
            fourier (T := (1 : ℝ)) p.2 ((θ₂ * (n : ℝ) + γ₂ : ℝ) : UnitAddCircle)) := by
    intro X
    rw [Finset.sum_product]
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k₁ _ => ?_)
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k₂ _ => ?_)
    have hmul : ∀ n : ℕ,
        c₁ k₁ * fourier (T := (1 : ℝ)) k₁ ((θ₁ * (n : ℝ) + γ₁ : ℝ) : UnitAddCircle) *
          (c₂ k₂ * fourier (T := (1 : ℝ)) k₂ ((θ₂ * (n : ℝ) + γ₂ : ℝ) : UnitAddCircle)) =
        (c₁ k₁ * c₂ k₂) *
          (fourier (T := (1 : ℝ)) k₁ ((θ₁ * (n : ℝ) + γ₁ : ℝ) : UnitAddCircle) *
            fourier (T := (1 : ℝ)) k₂ ((θ₂ * (n : ℝ) + γ₂ : ℝ) : UnitAddCircle)) := fun _ => by ring
    simp_rw [hmul]
    rw [← Finset.mul_sum]
    ring
  have hlim : Tendsto
      (fun X : ℕ =>
        ∑ p ∈ c₁.support ×ˢ c₂.support,
          (c₁ p.1 * c₂ p.2) *
            (((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
              fourier (T := (1 : ℝ)) p.1 ((θ₁ * (n : ℝ) + γ₁ : ℝ) : UnitAddCircle) *
              fourier (T := (1 : ℝ)) p.2 ((θ₂ * (n : ℝ) + γ₂ : ℝ) : UnitAddCircle)))
      atTop
      (nhds (∑ p ∈ c₁.support ×ˢ c₂.support,
        if p = (0, 0) then c₁ 0 * c₂ 0 else 0)) := by
    refine tendsto_finsetSum _ (fun p _ => ?_)
    by_cases hp : p = (0, 0)
    · subst hp
      simp only [↓reduceIte, fourier_zero, mul_one, Finset.sum_const, Nat.card_Icc,
        add_tsub_cancel_right, nsmul_eq_mul]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with X hX
      have hXne : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hXne]
    · simp only [hp, ↓reduceIte]
      have hne : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
        by_contra h
        push Not at h
        exact hp (Prod.ext h.1 h.2)
      simpa using (tendsto_avg_fourier_prod (hind p.1 p.2 hne)).const_mul (c₁ p.1 * c₂ p.2)
  have hsum_val : (∑ p ∈ c₁.support ×ˢ c₂.support,
      if p = (0, 0) then c₁ 0 * c₂ 0 else 0) = c₁ 0 * c₂ 0 := by
    rw [Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [Finset.mem_product] at hmem
      by_cases h1 : 0 ∈ c₁.support
      · have h2 : 0 ∉ c₂.support := fun h2 => hmem ⟨h1, h2⟩
        simp [Finsupp.notMem_support_iff.mp h2]
      · simp [Finsupp.notMem_support_iff.mp h1]
  rw [hsum_val] at hlim
  exact hlim.congr (fun X => (hrew X).symm)

private lemma integral_poly_eq_zero_coeff (c : ℤ →₀ ℂ) :
    ∫ x : UnitAddCircle, (∑ k ∈ c.support, c k * fourier (T := (1 : ℝ)) k x) = c 0 := by
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_fourier_unit, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (Finsupp.notMem_support_iff.mp h).symm
  · intro k _
    exact (Continuous.const_mul (fourier (T := (1 : ℝ)) k).continuous (c k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private lemma dist_unitAddCircle_eval {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hc0 : 0 < c) (hc4 : c ≤ 1 / 4) :
    dist (t : UnitAddCircle) (c : UnitAddCircle) =
      if t ≤ c + 1 / 2 then |t - c| else 1 - t + c := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  split_ifs with hle
  · have habs : |t - c| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_one, abs_le]
      constructor <;> linarith
    exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs
  · push Not at hle
    have hcoe : ((t - c : ℝ) : UnitAddCircle) = ((t - c - 1 : ℝ) : UnitAddCircle) := by
      rw [QuotientAddGroup.eq]
      have : -(t - c) + (t - c - 1) = (-1 : ℤ) • (1 : ℝ) := by norm_num; ring
      rw [this]
      exact AddSubgroup.zsmul_mem_zmultiples _ _
    rw [hcoe]
    have habs : |t - c - 1| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_one, abs_le]
      constructor <;> linarith
    rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs,
      abs_of_neg (by linarith)]
    ring

private lemma exists_bump_functions (d : ℕ) (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ (fL fU : C(UnitAddCircle, ℝ)),
      (∀ x : UnitAddCircle, 0 ≤ fL x ∧ fL x ≤ 1) ∧
      (∀ x : UnitAddCircle, 0 ≤ fU x ∧ fU x ≤ 1) ∧
      (∀ y : ℝ, fL (y : UnitAddCircle) ≤ (if Int.fract y < (d : ℝ)⁻¹ then 1 else 0)) ∧
      (∀ y : ℝ, (if Int.fract y < (d : ℝ)⁻¹ then 1 else 0) ≤ fU (y : UnitAddCircle)) ∧
      ((d : ℝ)⁻¹ - η ≤ ∫ x : UnitAddCircle, fL x) ∧
      (∫ x : UnitAddCircle, fU x ≤ (d : ℝ)⁻¹ + η) := by
  by_cases hd1 : d = 1
  · subst hd1
    refine ⟨ContinuousMap.const _ 1, ContinuousMap.const _ 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _; norm_num
    · intro _; norm_num
    · intro y
      simp only [ContinuousMap.const_apply, Nat.cast_one, inv_one, Int.fract_lt_one, ↓reduceIte,
        le_refl]
    · intro y
      simp only [ContinuousMap.const_apply, Nat.cast_one, inv_one, Int.fract_lt_one, ↓reduceIte,
        le_refl]
    · rw [← UnitAddCircle.intervalIntegral_preimage 0]
      simp only [zero_add, ContinuousMap.const_apply, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, mul_one, Nat.cast_one, inv_one]
      linarith
    · rw [← UnitAddCircle.intervalIntegral_preimage 0]
      simp only [zero_add, ContinuousMap.const_apply, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, mul_one, Nat.cast_one, inv_one]
      linarith
  · have hd2 : 2 ≤ d := by omega
    set δ : ℝ := (d : ℝ)⁻¹
    have hδ0 : 0 < δ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hδ2 : δ ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd2
      rw [one_div]
      exact inv_anti₀ (by norm_num) this
    set c : ℝ := δ / 2
    have hc_def : c = δ / 2 := rfl
    have hc0 : 0 < c := half_pos hδ0
    have hc4 : c ≤ 1 / 4 := by linarith
    set ε : ℝ := min (η / 2) (δ / 4)
    have hε0 : 0 < ε := lt_min (half_pos hη) (by linarith)
    have hεη : 2 * ε ≤ η := by
      have : ε ≤ η / 2 := min_le_left _ _
      linarith
    have hεδ : ε ≤ δ / 4 := min_le_right _ _
    let fL : C(UnitAddCircle, ℝ) :=
      ⟨fun x => max 0 (min 1 ((c - dist x (c : UnitAddCircle)) / ε)),
       continuous_const.max (continuous_const.min
         ((continuous_const.sub (continuous_id.dist continuous_const)).div_const ε))⟩
    let fU : C(UnitAddCircle, ℝ) :=
      ⟨fun x => max 0 (min 1 ((c + ε - dist x (c : UnitAddCircle)) / ε)),
       continuous_const.max (continuous_const.min
         ((continuous_const.sub (continuous_id.dist continuous_const)).div_const ε))⟩
    have hfL_bnd : ∀ x, 0 ≤ fL x ∧ fL x ≤ 1 := fun x =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hfU_bnd : ∀ x, 0 ≤ fU x ∧ fU x ≤ 1 := fun x =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hfract_coe : ∀ y : ℝ, (y : UnitAddCircle) = ((Int.fract y : ℝ) : UnitAddCircle) := by
      intro y
      rw [QuotientAddGroup.eq]
      have : -y + Int.fract y = (-⌊y⌋ : ℤ) • (1 : ℝ) := by
        rw [Int.fract, zsmul_eq_mul, Int.cast_neg, mul_one]; ring
      rw [this]
      exact AddSubgroup.zsmul_mem_zmultiples _ _
    refine ⟨fL, fU, hfL_bnd, hfU_bnd, ?_, ?_, ?_, ?_⟩
    · intro y
      rw [hfract_coe y]
      set t : ℝ := Int.fract y
      have ht0 : 0 ≤ t := Int.fract_nonneg y
      have ht1 : t < 1 := Int.fract_lt_one y
      split_ifs with htd
      · exact (hfL_bnd _).2
      · push Not at htd
        have hdist : c ≤ dist (t : UnitAddCircle) (c : UnitAddCircle) := by
          rw [dist_unitAddCircle_eval ht0 ht1 hc0 hc4]
          split_ifs with hle
          · rw [abs_of_nonneg (by linarith)]; linarith
          · linarith
        have hquot : (c - dist (t : UnitAddCircle) (c : UnitAddCircle)) / ε ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hε0.le
        have hmin : min 1 ((c - dist (t : UnitAddCircle) (c : UnitAddCircle)) / ε) ≤ 0 :=
          le_trans (min_le_right _ _) hquot
        exact max_le le_rfl hmin
    · intro y
      rw [hfract_coe y]
      set t : ℝ := Int.fract y
      have ht0 : 0 ≤ t := Int.fract_nonneg y
      have ht1 : t < 1 := Int.fract_lt_one y
      split_ifs with htd
      · have hdist : dist (t : UnitAddCircle) (c : UnitAddCircle) ≤ c := by
          rw [dist_unitAddCircle_eval ht0 ht1 hc0 hc4, if_pos (by linarith)]
          rw [abs_le]
          constructor <;> linarith
        have hquot : 1 ≤ (c + ε - dist (t : UnitAddCircle) (c : UnitAddCircle)) / ε := by
          rw [le_div_iff₀ hε0]
          linarith
        change 1 ≤ max 0 (min 1 ((c + ε - dist (t : UnitAddCircle) (c : UnitAddCircle)) / ε))
        exact le_trans (le_min le_rfl hquot) (le_max_right _ _)
      · exact (hfU_bnd _).1
    · rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
      have hcont : Continuous (fun t : ℝ => fL (t : UnitAddCircle)) :=
        fL.continuous.comp (QuotientAddGroup.continuous_mk)
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) 0 ε)
        (hcont.intervalIntegrable (μ := volume) ε (δ - ε))
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) 0 (δ - ε))
        (hcont.intervalIntegrable (μ := volume) (δ - ε) 1)
      have hnonneg1 : 0 ≤ ∫ t in (0 : ℝ)..ε, fL (t : UnitAddCircle) :=
        intervalIntegral.integral_nonneg hε0.le (fun t _ => (hfL_bnd _).1)
      have hnonneg2 : 0 ≤ ∫ t in (δ - ε)..1, fL (t : UnitAddCircle) :=
        intervalIntegral.integral_nonneg (by linarith) (fun t _ => (hfL_bnd _).1)
      have hmid : ∫ t in ε..(δ - ε), fL (t : UnitAddCircle) = δ - 2 * ε := by
        have hcongr : ∀ t ∈ Set.uIcc ε (δ - ε), fL (t : UnitAddCircle) = 1 := by
          intro t ht
          rw [Set.uIcc_of_le (by linarith)] at ht
          have hdist : dist (t : UnitAddCircle) (c : UnitAddCircle) ≤ c - ε := by
            rw [dist_unitAddCircle_eval (by linarith [ht.1]) (by linarith [ht.2]) hc0 hc4,
              if_pos (by linarith [ht.2])]
            rw [abs_le]
            constructor <;> linarith [ht.1, ht.2]
          have hquot : 1 ≤ (c - dist (t : UnitAddCircle) (c : UnitAddCircle)) / ε := by
            rw [le_div_iff₀ hε0]; linarith
          change max 0 (min 1 ((c - dist (t : UnitAddCircle) (c : UnitAddCircle)) / ε)) = 1
          rw [min_eq_left hquot, max_eq_right zero_le_one]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
        ring
      linarith
    · rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
      have hcont : Continuous (fun t : ℝ => fU (t : UnitAddCircle)) :=
        fU.continuous.comp (QuotientAddGroup.continuous_mk)
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) 0 (δ + ε))
        (hcont.intervalIntegrable (μ := volume) (δ + ε) (1 - ε))
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) 0 (1 - ε))
        (hcont.intervalIntegrable (μ := volume) (1 - ε) 1)
      have hpiece1 : ∫ t in (0 : ℝ)..(δ + ε), fU (t : UnitAddCircle) ≤ δ + ε := by
        calc ∫ t in (0 : ℝ)..(δ + ε), fU (t : UnitAddCircle)
            ≤ ∫ _t in (0 : ℝ)..(δ + ε), (1 : ℝ) :=
              intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
                intervalIntegrable_const (fun t _ => (hfU_bnd _).2)
          _ = δ + ε := by simp
      have hpiece3 : ∫ t in (1 - ε)..1, fU (t : UnitAddCircle) ≤ ε := by
        calc ∫ t in (1 - ε)..1, fU (t : UnitAddCircle)
            ≤ ∫ _t in (1 - ε)..1, (1 : ℝ) :=
              intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
                intervalIntegrable_const (fun t _ => (hfU_bnd _).2)
          _ = ε := by simp
      have hpiece2 : ∫ t in (δ + ε)..(1 - ε), fU (t : UnitAddCircle) = 0 := by
        have hcongr : ∀ t ∈ Set.uIcc (δ + ε) (1 - ε), fU (t : UnitAddCircle) = 0 := by
          intro t ht
          rw [Set.uIcc_of_le (by linarith)] at ht
          have hdist : c + ε ≤ dist (t : UnitAddCircle) (c : UnitAddCircle) := by
            rw [dist_unitAddCircle_eval (by linarith [ht.1]) (by linarith [ht.2]) hc0 hc4]
            split_ifs with hle
            · rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
            · linarith [ht.2]
          have hquot : (c + ε - dist (t : UnitAddCircle) (c : UnitAddCircle)) / ε ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) hε0.le
          change max 0 (min 1 ((c + ε - dist (t : UnitAddCircle) (c : UnitAddCircle)) / ε)) = 0
          rw [max_eq_left (le_trans (min_le_right _ _) hquot)]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      linarith

private lemma dvd_floor_iff_fract_lt {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 1 ≤ d) :
    d ∣ ⌊x⌋₊ ↔ Int.fract (x / (d : ℝ)) < (d : ℝ)⁻¹ := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  constructor
  · rintro ⟨k, hk⟩
    have h1 : (d * k : ℕ) ≤ x := hk ▸ Nat.floor_le hx
    have h2 : x < (d * k : ℕ) + 1 := hk ▸ Nat.lt_floor_add_one x
    push_cast at h1 h2
    have hdiv1 : (k : ℝ) ≤ x / (d : ℝ) := by
      rw [le_div_iff₀ hdpos]; linarith
    have hdiv2 : x / (d : ℝ) < (k : ℝ) + (d : ℝ)⁻¹ := by
      rw [div_lt_iff₀ hdpos]
      have : ((k : ℝ) + (d : ℝ)⁻¹) * (d : ℝ) = (d : ℝ) * (k : ℝ) + 1 := by
        field_simp [hdpos.ne']
      linarith
    have hfl : ⌊x / (d : ℝ)⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      have hdinv : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hd)
      exact ⟨by exact_mod_cast hdiv1, by push_cast; linarith⟩
    rw [Int.fract, hfl]
    push_cast
    linarith
  · intro hfr
    have hdiv_nn : 0 ≤ x / (d : ℝ) := div_nonneg hx hdpos.le
    set k : ℕ := ⌊x / (d : ℝ)⌋₊
    have hk_int : ⌊x / (d : ℝ)⌋ = (k : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hdiv_nn,
        by push_cast; exact Nat.lt_floor_add_one _⟩
    rw [Int.fract, hk_int] at hfr
    push_cast at hfr
    have h1 : (k : ℝ) ≤ x / (d : ℝ) := Nat.floor_le hdiv_nn
    have h2 : x / (d : ℝ) < (k : ℝ) + (d : ℝ)⁻¹ := by linarith
    have hx1 : ((d * k : ℕ) : ℝ) ≤ x := by
      push_cast; rw [le_div_iff₀ hdpos] at h1; linarith
    have hx2 : x < ((d * k : ℕ) : ℝ) + 1 := by
      push_cast
      rw [div_lt_iff₀ hdpos] at h2
      have : ((k : ℝ) + (d : ℝ)⁻¹) * (d : ℝ) = (d : ℝ) * (k : ℝ) + 1 := by
        field_simp [hdpos.ne']
      linarith
    have hfl : ⌊x⌋₊ = d * k := (Nat.floor_eq_iff hx).mpr ⟨hx1, hx2⟩
    exact ⟨k, hfl⟩

private lemma tendsto_joint_fract_indicator
    {θ₁ θ₂ γ₁ γ₂ : ℝ}
    (hind : ∀ k₁ k₂ : ℤ, k₁ ≠ 0 ∨ k₂ ≠ 0 →
      ∀ m : ℤ, (k₁ : ℝ) * θ₁ + (k₂ : ℝ) * θ₂ ≠ (m : ℝ))
    {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    Tendsto
      (fun X : ℕ =>
        (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
          (if Int.fract (θ₁ * (n : ℝ) + γ₁) < (d₁ : ℝ)⁻¹ then (1 : ℝ) else 0) *
          (if Int.fract (θ₂ * (n : ℝ) + γ₂) < (d₂ : ℝ)⁻¹ then (1 : ℝ) else 0))
      atTop (nhds (((d₁ : ℝ)⁻¹) * ((d₂ : ℝ)⁻¹))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := min 1 (ε / 20)
  have hη : 0 < η := lt_min one_pos (by linarith)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη20 : η ≤ ε / 20 := min_le_right _ _
  obtain ⟨f₁L, f₁U, hf₁L_b, hf₁U_b, hf₁L_le, hf₁U_ge, hf₁L_int, hf₁U_int⟩ :=
    exists_bump_functions d₁ hd₁ hη
  obtain ⟨f₂L, f₂U, hf₂L_b, hf₂U_b, hf₂L_le, hf₂U_ge, hf₂L_int, hf₂U_int⟩ :=
    exists_bump_functions d₂ hd₂ hη
  let toC : C(UnitAddCircle, ℝ) → C(UnitAddCircle, ℂ) := fun f =>
    ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  obtain ⟨c₁L, hc₁L⟩ := exists_fourier_poly_approx (toC f₁L) hη
  obtain ⟨c₂L, hc₂L⟩ := exists_fourier_poly_approx (toC f₂L) hη
  obtain ⟨c₁U, hc₁U⟩ := exists_fourier_poly_approx (toC f₁U) hη
  obtain ⟨c₂U, hc₂U⟩ := exists_fourier_poly_approx (toC f₂U) hη
  let P : (ℤ →₀ ℂ) → UnitAddCircle → ℂ := fun c x =>
    ∑ k ∈ c.support, c k * fourier (T := (1 : ℝ)) k x
  have hprod_approx : ∀ (f₁ f₂ : C(UnitAddCircle, ℝ)) (c₁ c₂ : ℤ →₀ ℂ),
      (∀ x, 0 ≤ f₁ x ∧ f₁ x ≤ 1) → (∀ x, 0 ≤ f₂ x ∧ f₂ x ≤ 1) →
      (∀ x, ‖(f₁ x : ℂ) - P c₁ x‖ < η) → (∀ x, ‖(f₂ x : ℂ) - P c₂ x‖ < η) →
      ∀ x y, |(P c₁ x * P c₂ y).re - f₁ x * f₂ y| ≤ 3 * η := by
    intro f₁ f₂ c₁ c₂ hb₁ hb₂ ha₁ ha₂ x y
    have hnorm1 : ‖P c₁ x‖ ≤ 1 + η := by
      have h1 : ‖P c₁ x‖ ≤ ‖(f₁ x : ℂ)‖ + ‖P c₁ x - (f₁ x : ℂ)‖ := by
        simpa [sub_eq_add_neg] using norm_add_le (f₁ x : ℂ) (P c₁ x - (f₁ x : ℂ))
      rw [Complex.norm_real, Real.norm_of_nonneg (hb₁ x).1, norm_sub_rev] at h1
      linarith [(hb₁ x).2, ha₁ x]
    have hnorm2 : ‖(f₂ y : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hb₂ y).1]
      exact (hb₂ y).2
    have hsub : P c₁ x * P c₂ y - (f₁ x : ℂ) * (f₂ y : ℂ) =
        P c₁ x * (P c₂ y - (f₂ y : ℂ)) + (P c₁ x - (f₁ x : ℂ)) * (f₂ y : ℂ) := by ring
    have hre : (P c₁ x * P c₂ y).re - f₁ x * f₂ y =
        (P c₁ x * P c₂ y - (f₁ x : ℂ) * (f₂ y : ℂ)).re := by simp
    rw [hre]
    calc |(P c₁ x * P c₂ y - (f₁ x : ℂ) * (f₂ y : ℂ)).re|
        ≤ ‖P c₁ x * P c₂ y - (f₁ x : ℂ) * (f₂ y : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖P c₁ x‖ * ‖P c₂ y - (f₂ y : ℂ)‖ + ‖P c₁ x - (f₁ x : ℂ)‖ * ‖(f₂ y : ℂ)‖ := by
          rw [hsub]
          exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ (1 + η) * η + η * 1 := by
          have ha₁' : ‖P c₁ x - (f₁ x : ℂ)‖ ≤ η := by rw [norm_sub_rev]; exact (ha₁ x).le
          have ha₂' : ‖P c₂ y - (f₂ y : ℂ)‖ ≤ η := by rw [norm_sub_rev]; exact (ha₂ y).le
          have hmul1 : ‖P c₁ x‖ * ‖P c₂ y - (f₂ y : ℂ)‖ ≤ (1 + η) * η :=
            mul_le_mul hnorm1 ha₂' (norm_nonneg _) (by linarith)
          have hmul2 : ‖P c₁ x - (f₁ x : ℂ)‖ * ‖(f₂ y : ℂ)‖ ≤ η * 1 :=
            mul_le_mul ha₁' hnorm2 (norm_nonneg _) hη.le
          linarith
      _ ≤ 3 * η := by nlinarith
  have hint_approx : ∀ (f : C(UnitAddCircle, ℝ)) (c : ℤ →₀ ℂ),
      (∀ x, ‖(f x : ℂ) - P c x‖ < η) →
      ‖((∫ x : UnitAddCircle, f x : ℝ) : ℂ) - c 0‖ ≤ η := by
    intro f c ha
    rw [← integral_poly_eq_zero_coeff c]
    have hofReal : ((∫ x : UnitAddCircle, f x : ℝ) : ℂ) = ∫ x : UnitAddCircle, (f x : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
    have hint_f : Integrable (fun x : UnitAddCircle => (f x : ℂ)) :=
      (Complex.continuous_ofReal.comp f.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_P : Integrable (fun x : UnitAddCircle => P c x) :=
      (continuous_finsetSum _ (fun k _ =>
        Continuous.const_mul (fourier (T := (1 : ℝ)) k).continuous (c k))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hofReal, ← integral_sub hint_f hint_P]
    calc ‖∫ x : UnitAddCircle, ((f x : ℂ) - P c x)‖
        ≤ ∫ x : UnitAddCircle, ‖(f x : ℂ) - P c x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x : UnitAddCircle, η := by
          refine integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _))
            (integrable_const η) (ae_of_all _ (fun x => (ha x).le))
      _ = η := by simp [Measure.real]
  have hprod_int_approx : ∀ (f₁ f₂ : C(UnitAddCircle, ℝ)) (c₁ c₂ : ℤ →₀ ℂ),
      (∀ x, 0 ≤ f₁ x ∧ f₁ x ≤ 1) → (∀ x, 0 ≤ f₂ x ∧ f₂ x ≤ 1) →
      (∀ x, ‖(f₁ x : ℂ) - P c₁ x‖ < η) → (∀ x, ‖(f₂ x : ℂ) - P c₂ x‖ < η) →
      |(c₁ 0 * c₂ 0).re - (∫ x : UnitAddCircle, f₁ x) * (∫ x : UnitAddCircle, f₂ x)| ≤ 3 * η := by
    intro f₁ f₂ c₁ c₂ hb₁ hb₂ ha₁ ha₂
    set I₁ : ℝ := ∫ x : UnitAddCircle, f₁ x
    set I₂ : ℝ := ∫ x : UnitAddCircle, f₂ x
    have hI₁_nn : 0 ≤ I₁ := integral_nonneg (fun x => (hb₁ x).1)
    have hI₂_nn : 0 ≤ I₂ := integral_nonneg (fun x => (hb₂ x).1)
    have hI₁_le : I₁ ≤ 1 := by
      calc I₁ ≤ ∫ _x : UnitAddCircle, (1 : ℝ) :=
            integral_mono_of_nonneg (ae_of_all _ (fun x => (hb₁ x).1)) (integrable_const 1)
              (ae_of_all _ (fun x => (hb₁ x).2))
        _ = 1 := by simp [Measure.real]
    have hI₂_le : I₂ ≤ 1 := by
      calc I₂ ≤ ∫ _x : UnitAddCircle, (1 : ℝ) :=
            integral_mono_of_nonneg (ae_of_all _ (fun x => (hb₂ x).1)) (integrable_const 1)
              (ae_of_all _ (fun x => (hb₂ x).2))
        _ = 1 := by simp [Measure.real]
    have h1 := hint_approx f₁ c₁ ha₁
    have h2 := hint_approx f₂ c₂ ha₂
    have hc1_norm : ‖c₁ 0‖ ≤ 1 + η := by
      have h : ‖c₁ 0‖ ≤ ‖(I₁ : ℂ)‖ + ‖c₁ 0 - (I₁ : ℂ)‖ := by
        simpa [sub_eq_add_neg] using norm_add_le (I₁ : ℂ) (c₁ 0 - (I₁ : ℂ))
      rw [Complex.norm_real, Real.norm_of_nonneg hI₁_nn, norm_sub_rev] at h
      linarith
    have hI2_norm : ‖(I₂ : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hI₂_nn]; exact hI₂_le
    have hsub : c₁ 0 * c₂ 0 - (I₁ : ℂ) * (I₂ : ℂ) =
        c₁ 0 * (c₂ 0 - (I₂ : ℂ)) + (c₁ 0 - (I₁ : ℂ)) * (I₂ : ℂ) := by ring
    have hre : (c₁ 0 * c₂ 0).re - I₁ * I₂ = (c₁ 0 * c₂ 0 - (I₁ : ℂ) * (I₂ : ℂ)).re := by simp
    rw [hre]
    calc |(c₁ 0 * c₂ 0 - (I₁ : ℂ) * (I₂ : ℂ)).re|
        ≤ ‖c₁ 0 * c₂ 0 - (I₁ : ℂ) * (I₂ : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖c₁ 0‖ * ‖c₂ 0 - (I₂ : ℂ)‖ + ‖c₁ 0 - (I₁ : ℂ)‖ * ‖(I₂ : ℂ)‖ := by
          rw [hsub]; exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ (1 + η) * η + η * 1 := by
          rw [norm_sub_rev (c₁ 0), norm_sub_rev (c₂ 0)]
          have m1 : ‖c₁ 0‖ * ‖(I₂ : ℂ) - c₂ 0‖ ≤ (1 + η) * η :=
            mul_le_mul hc1_norm h2 (norm_nonneg _) (by linarith)
          have m2 : ‖(I₁ : ℂ) - c₁ 0‖ * ‖(I₂ : ℂ)‖ ≤ η * 1 :=
            mul_le_mul h1 hI2_norm (norm_nonneg _) hη.le
          linarith
      _ ≤ 3 * η := by nlinarith
  have hlimL := (Complex.continuous_re.tendsto _).comp
    (tendsto_avg_poly_prod (γ₁ := γ₁) (γ₂ := γ₂) hind c₁L c₂L)
  have hlimU := (Complex.continuous_re.tendsto _).comp
    (tendsto_avg_poly_prod (γ₁ := γ₁) (γ₂ := γ₂) hind c₁U c₂U)
  obtain ⟨NL, hNL⟩ := Metric.tendsto_atTop.mp hlimL η hη
  obtain ⟨NU, hNU⟩ := Metric.tendsto_atTop.mp hlimU η hη
  refine ⟨max (max NL NU) 1, fun X hX => ?_⟩
  have hXNL : NL ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXNU : NU ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hcard : ((Finset.Icc 1 X).card : ℝ) = (X : ℝ) := by simp [Nat.card_Icc]
  have hd1_le : (d₁ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hd₁)
  have hd2_le : (d₂ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hd₂)
  have hd1_nn : 0 ≤ (d₁ : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hd2_nn : 0 ≤ (d₂ : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hre_avg : ∀ (c₁ c₂ : ℤ →₀ ℂ),
      (((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
        P c₁ ((θ₁ * (n : ℝ) + γ₁ : ℝ) : UnitAddCircle) *
        P c₂ ((θ₂ * (n : ℝ) + γ₂ : ℝ) : UnitAddCircle)).re =
      (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
        (P c₁ ((θ₁ * (n : ℝ) + γ₁ : ℝ) : UnitAddCircle) *
         P c₂ ((θ₂ * (n : ℝ) + γ₂ : ℝ) : UnitAddCircle)).re := by
    intro c₁ c₂
    have hinv : ((X : ℂ)⁻¹) = (((X : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hinv, Complex.re_ofReal_mul, Complex.re_sum]
  -- Lower bound
  have hlow : (d₁ : ℝ)⁻¹ * (d₂ : ℝ)⁻¹ - 10 * η ≤
      (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
        (if Int.fract (θ₁ * (n : ℝ) + γ₁) < (d₁ : ℝ)⁻¹ then (1 : ℝ) else 0) *
        (if Int.fract (θ₂ * (n : ℝ) + γ₂) < (d₂ : ℝ)⁻¹ then (1 : ℝ) else 0) := by
    have hpt : ∀ n ∈ Finset.Icc 1 X,
        (P c₁L ((θ₁ * (n : ℝ) + γ₁ : ℝ) : UnitAddCircle) *
         P c₂L ((θ₂ * (n : ℝ) + γ₂ : ℝ) : UnitAddCircle)).re - 3 * η ≤
        (if Int.fract (θ₁ * (n : ℝ) + γ₁) < (d₁ : ℝ)⁻¹ then (1 : ℝ) else 0) *
        (if Int.fract (θ₂ * (n : ℝ) + γ₂) < (d₂ : ℝ)⁻¹ then (1 : ℝ) else 0) := by
      intro n _
      have h1 := hprod_approx f₁L f₂L c₁L c₂L hf₁L_b hf₂L_b hc₁L hc₂L
        ((θ₁ * (n : ℝ) + γ₁ : ℝ) : UnitAddCircle) ((θ₂ * (n : ℝ) + γ₂ : ℝ) : UnitAddCircle)
      have h2 : f₁L ((θ₁ * (n : ℝ) + γ₁ : ℝ) : UnitAddCircle) *
          f₂L ((θ₂ * (n : ℝ) + γ₂ : ℝ) : UnitAddCircle) ≤
          (if Int.fract (θ₁ * (n : ℝ) + γ₁) < (d₁ : ℝ)⁻¹ then (1 : ℝ) else 0) *
          (if Int.fract (θ₂ * (n : ℝ) + γ₂) < (d₂ : ℝ)⁻¹ then (1 : ℝ) else 0) :=
        mul_le_mul (hf₁L_le _) (hf₂L_le _) (hf₂L_b _).1 (by split_ifs <;> norm_num)
      linarith [(abs_le.mp h1).2]
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard] at hsum
    have havg := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hXpos.le)
    rw [mul_sub, inv_mul_cancel_left₀ hXpos.ne', ← hre_avg] at havg
    have hL1 : |(((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
        P c₁L ((θ₁ * (n : ℝ) + γ₁ : ℝ) : UnitAddCircle) *
        P c₂L ((θ₂ * (n : ℝ) + γ₂ : ℝ) : UnitAddCircle)).re - (c₁L 0 * c₂L 0).re| < η := by
      simpa only [Real.dist_eq, Function.comp_apply, P] using hNL X hXNL
    have hL2 := hprod_int_approx f₁L f₂L c₁L c₂L hf₁L_b hf₂L_b hc₁L hc₂L
    have hI1_nn : 0 ≤ ∫ x : UnitAddCircle, f₁L x := integral_nonneg (fun x => (hf₁L_b x).1)
    have hI2_nn : 0 ≤ ∫ x : UnitAddCircle, f₂L x := integral_nonneg (fun x => (hf₂L_b x).1)
    have hI1_le : ∫ x : UnitAddCircle, f₁L x ≤ 1 := by
      calc ∫ x : UnitAddCircle, f₁L x ≤ ∫ _x : UnitAddCircle, (1 : ℝ) :=
            integral_mono_of_nonneg (ae_of_all _ (fun x => (hf₁L_b x).1)) (integrable_const 1)
              (ae_of_all _ (fun x => (hf₁L_b x).2))
        _ = 1 := by simp [Measure.real]
    have hprod_I : (d₁ : ℝ)⁻¹ * (d₂ : ℝ)⁻¹ - 2 * η ≤
        (∫ x : UnitAddCircle, f₁L x) * (∫ x : UnitAddCircle, f₂L x) := by
      have hm1 : ((d₁ : ℝ)⁻¹ - ∫ x : UnitAddCircle, f₁L x) * (d₂ : ℝ)⁻¹ ≤ η * 1 := by
        nlinarith [hf₁L_int, hd2_le, hd2_nn, hη]
      have hm2 : (∫ x : UnitAddCircle, f₁L x) * ((d₂ : ℝ)⁻¹ - ∫ x : UnitAddCircle, f₂L x) ≤ 1 * η := by
        nlinarith [hf₂L_int, hI1_nn, hI1_le, hη]
      linarith
    linarith [(abs_le.mp hL1.le).1, (abs_le.mp hL2).1]
  -- Upper bound
  have hup :
      (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
        (if Int.fract (θ₁ * (n : ℝ) + γ₁) < (d₁ : ℝ)⁻¹ then (1 : ℝ) else 0) *
        (if Int.fract (θ₂ * (n : ℝ) + γ₂) < (d₂ : ℝ)⁻¹ then (1 : ℝ) else 0) ≤
      (d₁ : ℝ)⁻¹ * (d₂ : ℝ)⁻¹ + 10 * η := by
    have hpt : ∀ n ∈ Finset.Icc 1 X,
        (if Int.fract (θ₁ * (n : ℝ) + γ₁) < (d₁ : ℝ)⁻¹ then (1 : ℝ) else 0) *
        (if Int.fract (θ₂ * (n : ℝ) + γ₂) < (d₂ : ℝ)⁻¹ then (1 : ℝ) else 0) ≤
        (P c₁U ((θ₁ * (n : ℝ) + γ₁ : ℝ) : UnitAddCircle) *
         P c₂U ((θ₂ * (n : ℝ) + γ₂ : ℝ) : UnitAddCircle)).re + 3 * η := by
      intro n _
      have h1 := hprod_approx f₁U f₂U c₁U c₂U hf₁U_b hf₂U_b hc₁U hc₂U
        ((θ₁ * (n : ℝ) + γ₁ : ℝ) : UnitAddCircle) ((θ₂ * (n : ℝ) + γ₂ : ℝ) : UnitAddCircle)
      have h2 : (if Int.fract (θ₁ * (n : ℝ) + γ₁) < (d₁ : ℝ)⁻¹ then (1 : ℝ) else 0) *
          (if Int.fract (θ₂ * (n : ℝ) + γ₂) < (d₂ : ℝ)⁻¹ then (1 : ℝ) else 0) ≤
          f₁U ((θ₁ * (n : ℝ) + γ₁ : ℝ) : UnitAddCircle) *
          f₂U ((θ₂ * (n : ℝ) + γ₂ : ℝ) : UnitAddCircle) :=
        mul_le_mul (hf₁U_ge _) (hf₂U_ge _) (by split_ifs <;> norm_num) (hf₁U_b _).1
      linarith [(abs_le.mp h1).1]
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard] at hsum
    have havg := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hXpos.le)
    rw [mul_add, inv_mul_cancel_left₀ hXpos.ne', ← hre_avg] at havg
    have hU1 : |(((X : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 X,
        P c₁U ((θ₁ * (n : ℝ) + γ₁ : ℝ) : UnitAddCircle) *
        P c₂U ((θ₂ * (n : ℝ) + γ₂ : ℝ) : UnitAddCircle)).re - (c₁U 0 * c₂U 0).re| < η := by
      simpa only [Real.dist_eq, Function.comp_apply, P] using hNU X hXNU
    have hU2 := hprod_int_approx f₁U f₂U c₁U c₂U hf₁U_b hf₂U_b hc₁U hc₂U
    have hI1_nn : 0 ≤ ∫ x : UnitAddCircle, f₁U x := integral_nonneg (fun x => (hf₁U_b x).1)
    have hI2_nn : 0 ≤ ∫ x : UnitAddCircle, f₂U x := integral_nonneg (fun x => (hf₂U_b x).1)
    have hprod_I : (∫ x : UnitAddCircle, f₁U x) * (∫ x : UnitAddCircle, f₂U x) ≤
        (d₁ : ℝ)⁻¹ * (d₂ : ℝ)⁻¹ + 3 * η := by
      have hm := mul_le_mul hf₁U_int hf₂U_int hI2_nn (by linarith)
      nlinarith [hd1_le, hd2_le, hη1, hη]
    linarith [(abs_le.mp hU1.le).2, (abs_le.mp hU2).2]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma tendsto_joint_div_density
    {α₁ α₂ β₁ β₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlin : LinearIndependent ℚ ![(1 : ℝ), α₁, α₂])
    {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    Tendsto
      (fun X : ℕ =>
        (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
          (if d₁ ∣ ⌊α₁ * (n : ℝ) + β₁⌋₊ ∧ d₂ ∣ ⌊α₂ * (n : ℝ) + β₂⌋₊ then (1 : ℝ) else 0))
      atTop (nhds (((d₁ : ℝ)⁻¹) * ((d₂ : ℝ)⁻¹))) := by
  have hind : ∀ k₁ k₂ : ℤ, k₁ ≠ 0 ∨ k₂ ≠ 0 →
      ∀ m : ℤ, (k₁ : ℝ) * (α₁ / (d₁ : ℝ)) + (k₂ : ℝ) * (α₂ / (d₂ : ℝ)) ≠ (m : ℝ) :=
    fun _ _ hk => scaled_not_int hlin hd₁ hd₂ hk
  have hfr := tendsto_joint_fract_indicator (γ₁ := β₁ / (d₁ : ℝ)) (γ₂ := β₂ / (d₂ : ℝ))
    hind hd₁ hd₂
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (-β₁ / α₁) (-β₂ / α₂))
  let F : ℕ → ℝ := fun n =>
    if d₁ ∣ ⌊α₁ * (n : ℝ) + β₁⌋₊ ∧ d₂ ∣ ⌊α₂ * (n : ℝ) + β₂⌋₊ then 1 else 0
  let G : ℕ → ℝ := fun n =>
    (if Int.fract ((α₁ / (d₁ : ℝ)) * (n : ℝ) + β₁ / (d₁ : ℝ)) < (d₁ : ℝ)⁻¹ then 1 else 0) *
    (if Int.fract ((α₂ / (d₂ : ℝ)) * (n : ℝ) + β₂ / (d₂ : ℝ)) < (d₂ : ℝ)⁻¹ then 1 else 0)
  have heq : ∀ n : ℕ, N₀ ≤ n → F n = G n := by
    intro n hn
    have h1 : 0 ≤ α₁ * (n : ℝ) + β₁ := by
      have : -β₁ / α₁ < (n : ℝ) :=
        lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn))
      rw [div_lt_iff₀ hα₁] at this
      linarith
    have h2 : 0 ≤ α₂ * (n : ℝ) + β₂ := by
      have : -β₂ / α₂ < (n : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn))
      rw [div_lt_iff₀ hα₂] at this
      linarith
    have hdiv1 : (α₁ * (n : ℝ) + β₁) / (d₁ : ℝ) = (α₁ / (d₁ : ℝ)) * (n : ℝ) + β₁ / (d₁ : ℝ) := by
      ring
    have hdiv2 : (α₂ * (n : ℝ) + β₂) / (d₂ : ℝ) = (α₂ / (d₂ : ℝ)) * (n : ℝ) + β₂ / (d₂ : ℝ) := by
      ring
    simp only [F, G, dvd_floor_iff_fract_lt h1 hd₁, dvd_floor_iff_fract_lt h2 hd₂, hdiv1, hdiv2]
    split_ifs <;> simp_all
  have hdiff_zero : Tendsto (fun X : ℕ => (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, (F n - G n))
      atTop (nhds 0) := by
    have hbd : ∀ X : ℕ, |(X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, (F n - G n)| ≤
        (X : ℝ)⁻¹ * (N₀ : ℝ) := by
      intro X
      rw [abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg X)]
      gcongr
      calc |∑ n ∈ Finset.Icc 1 X, (F n - G n)|
          ≤ ∑ n ∈ Finset.Icc 1 X, |F n - G n| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ n ∈ (Finset.Icc 1 X).filter (· < N₀), |F n - G n| := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) (fun n hn hnot => ?_)
            rw [Finset.mem_filter] at hnot
            push Not at hnot
            rw [heq n (hnot hn), sub_self, abs_zero]
        _ ≤ ∑ _n ∈ (Finset.Icc 1 X).filter (· < N₀), (1 : ℝ) := by
            refine Finset.sum_le_sum (fun n _ => ?_)
            have hF : 0 ≤ F n ∧ F n ≤ 1 := by simp only [F]; split_ifs <;> norm_num
            have hG : 0 ≤ G n ∧ G n ≤ 1 := by simp only [G]; split_ifs <;> norm_num
            rw [abs_le]; constructor <;> linarith
        _ = (((Finset.Icc 1 X).filter (· < N₀)).card : ℝ) := by simp
        _ ≤ (N₀ : ℝ) := by
            have hsub : (Finset.Icc 1 X).filter (· < N₀) ⊆ Finset.range N₀ := by
              intro n hn; rw [Finset.mem_filter] at hn; rw [Finset.mem_range]; exact hn.2
            exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    have h0 : Tendsto (fun X : ℕ => (X : ℝ)⁻¹ * (N₀ : ℝ)) atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (N₀ : ℝ)
    exact squeeze_zero_norm hbd h0
  have hadd := hfr.add hdiff_zero
  rw [add_zero] at hadd
  refine hadd.congr (fun X => ?_)
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun n _ => by ring)

/-! ### Step 3.2: Truncated Euler product for totient, uniform tail bound, and Basel limit -/

private noncomputable def phiP (P m : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesBelow P, (if p ∣ m then (1 - (p : ℝ)⁻¹) else 1)

private lemma phiP_nonneg (P m : ℕ) : 0 ≤ phiP P m := by
  refine Finset.prod_nonneg (fun p hp => ?_)
  split_ifs
  · have hp2 : 2 ≤ p := (Nat.prime_of_mem_primesBelow hp).two_le
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ p))
    linarith
  · norm_num

private lemma phiP_le_one (P m : ℕ) : phiP P m ≤ 1 := by
  refine Finset.prod_le_one (fun p hp => ?_) (fun p hp => ?_)
  · split_ifs
    · have hp2 : 2 ≤ p := (Nat.prime_of_mem_primesBelow hp).two_le
      have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ p))
      linarith
    · norm_num
  · split_ifs
    · have : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
      linarith
    · norm_num

private lemma normalizedTotient_nonneg (m : ℕ) : 0 ≤ normalizedTotient m := by
  unfold normalizedTotient
  split_ifs
  · exact le_rfl
  · positivity

private lemma normalizedTotient_le_one (m : ℕ) : normalizedTotient m ≤ 1 := by
  unfold normalizedTotient
  split_ifs with hm
  · norm_num
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))]
    exact_mod_cast Nat.totient_le m

private lemma normalizedTotient_eq_prod {m : ℕ} (hm : m ≠ 0) :
    normalizedTotient m = ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := by
  unfold normalizedTotient
  rw [if_neg hm]
  have hQ := Nat.totient_eq_mul_prod_factors m
  have hR : (Nat.totient m : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (Rat.cast (K := ℝ)) hQ
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv,
      Rat.cast_natCast] using h
  rw [hR, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm)]

private lemma one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi => ha1 i (Finset.mem_insert_of_mem hi)
    have hprod_le : ∏ i ∈ s, (1 - a i) ≤ 1 :=
      Finset.prod_le_one (fun i hi => by linarith [hs1 i hi]) (fun i hi => by linarith [hs0 i hi])
    have hih := ih hs0 hs1
    nlinarith

private lemma phiP_sub_normalizedTotient_bounds (P : ℕ) {m : ℕ} (hm : m ≠ 0) :
    0 ≤ phiP P m - normalizedTotient m ∧
      phiP P m - normalizedTotient m ≤
        ∑ p ∈ m.primeFactors.filter (P ≤ ·), (p : ℝ)⁻¹ := by
  have hphiP : phiP P m = ∏ p ∈ m.primeFactors.filter (· < P), (1 - (p : ℝ)⁻¹) := by
    unfold phiP
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesBelow, Nat.mem_primeFactors]
    tauto
  have hsplit : m.primeFactors =
      m.primeFactors.filter (· < P) ∪ m.primeFactors.filter (P ≤ ·) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp; by_cases h : p < P
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, not_lt.mp h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint (m.primeFactors.filter (· < P)) (m.primeFactors.filter (P ≤ ·)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  have hnorm : normalizedTotient m =
      phiP P m * ∏ p ∈ m.primeFactors.filter (P ≤ ·), (1 - (p : ℝ)⁻¹) := by
    rw [normalizedTotient_eq_prod hm, hphiP, ← Finset.prod_union hdisj, ← hsplit]
  have htail_nn : ∀ p ∈ m.primeFactors.filter (P ≤ ·), 0 ≤ (p : ℝ)⁻¹ :=
    fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p)
  have htail_le1 : ∀ p ∈ m.primeFactors.filter (P ≤ ·), (p : ℝ)⁻¹ ≤ 1 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hp_prime.one_lt.le)
  have hprod_le1 : ∏ p ∈ m.primeFactors.filter (P ≤ ·), (1 - (p : ℝ)⁻¹) ≤ 1 :=
    Finset.prod_le_one (fun p hp => by linarith [htail_le1 p hp]) (fun p hp => by linarith [htail_nn p hp])
  have hdiff : phiP P m - normalizedTotient m =
      phiP P m * (1 - ∏ p ∈ m.primeFactors.filter (P ≤ ·), (1 - (p : ℝ)⁻¹)) := by
    rw [hnorm]; ring
  constructor
  · rw [hdiff]
    exact mul_nonneg (phiP_nonneg P m) (by linarith)
  · rw [hdiff]
    calc phiP P m * (1 - ∏ p ∈ m.primeFactors.filter (P ≤ ·), (1 - (p : ℝ)⁻¹))
        ≤ 1 * (1 - ∏ p ∈ m.primeFactors.filter (P ≤ ·), (1 - (p : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_right (phiP_le_one P m) (by linarith)
      _ = 1 - ∏ p ∈ m.primeFactors.filter (P ≤ ·), (1 - (p : ℝ)⁻¹) := one_mul _
      _ ≤ ∑ p ∈ m.primeFactors.filter (P ≤ ·), (p : ℝ)⁻¹ :=
          one_sub_prod_le_sum _ _ htail_nn htail_le1

private lemma prod_primes_dvd_iff {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (m : ℕ) :
    (∏ p ∈ T, p) ∣ m ↔ ∀ p ∈ T, p ∣ m := by
  constructor
  · intro h p hp
    exact dvd_trans (Finset.dvd_prod_of_mem _ hp) h
  · intro h
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.prod_insert has]
      have ha : a.Prime := hT a (Finset.mem_insert_self a s)
      have hs : ∀ p ∈ s, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
        Nat.Coprime.prod_right (fun p hp =>
          (Nat.coprime_primes ha (hs p hp)).mpr (fun heq => has (heq ▸ hp)))
      exact hcop.mul_dvd_of_dvd_of_dvd (h a (Finset.mem_insert_self a s))
        (ih hs (fun p hp => h p (Finset.mem_insert_of_mem hp)))

private lemma phiP_expand (P m : ℕ) :
    phiP P m = ∑ T ∈ (Nat.primesBelow P).powerset,
      (∏ p ∈ T, (-(p : ℝ)⁻¹)) * (if (∏ p ∈ T, p) ∣ m then (1 : ℝ) else 0) := by
  unfold phiP
  have hrew : ∀ p ∈ Nat.primesBelow P,
      (if p ∣ m then 1 - (p : ℝ)⁻¹ else 1) = 1 + (if p ∣ m then -(p : ℝ)⁻¹ else 0) := by
    intro p _; split_ifs <;> ring
  rw [Finset.prod_congr rfl hrew, Finset.prod_one_add]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  have hT_prime : ∀ p ∈ T, p.Prime := fun p hp =>
    Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hT hp)
  by_cases hdvd : (∏ p ∈ T, p) ∣ m
  · rw [if_pos hdvd, mul_one]
    have hall := (prod_primes_dvd_iff hT_prime m).mp hdvd
    exact Finset.prod_congr rfl (fun p hp => if_pos (hall p hp))
  · rw [if_neg hdvd, mul_zero]
    have hnot : ¬ ∀ p ∈ T, p ∣ m := fun hall => hdvd ((prod_primes_dvd_iff hT_prime m).mpr hall)
    push Not at hnot
    obtain ⟨p, hp, hndvd⟩ := hnot
    exact Finset.prod_eq_zero hp (if_neg hndvd)

private lemma tendsto_phiP_joint_mean
    {α₁ α₂ β₁ β₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlin : LinearIndependent ℚ ![(1 : ℝ), α₁, α₂]) (P : ℕ) :
    Tendsto
      (fun X : ℕ =>
        (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
          phiP P ⌊α₁ * (n : ℝ) + β₁⌋₊ * phiP P ⌊α₂ * (n : ℝ) + β₂⌋₊)
      atTop (nhds ((∏ p ∈ Nat.primesBelow P, (1 - ((p : ℝ) ^ 2)⁻¹)) ^ 2)) := by
  let S := Nat.primesBelow P
  let w : Finset ℕ → ℝ := fun T => ∏ p ∈ T, (-(p : ℝ)⁻¹)
  let d : Finset ℕ → ℕ := fun T => ∏ p ∈ T, p
  have hrew : ∀ X : ℕ,
      (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
        phiP P ⌊α₁ * (n : ℝ) + β₁⌋₊ * phiP P ⌊α₂ * (n : ℝ) + β₂⌋₊ =
      ∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset,
        (w T₁ * w T₂) *
          ((X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
            (if d T₁ ∣ ⌊α₁ * (n : ℝ) + β₁⌋₊ ∧ d T₂ ∣ ⌊α₂ * (n : ℝ) + β₂⌋₊ then (1 : ℝ) else 0)) := by
    intro X
    simp_rw [phiP_expand P, Finset.sum_mul_sum]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun T₁ _ => ?_)
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun T₂ _ => ?_)
    rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [w, d]
    by_cases h1 : (∏ p ∈ T₁, p) ∣ ⌊α₁ * (n : ℝ) + β₁⌋₊ <;>
    by_cases h2 : (∏ p ∈ T₂, p) ∣ ⌊α₂ * (n : ℝ) + β₂⌋₊ <;>
    (simp [h1, h2]; try ring)
  have hlim : Tendsto
      (fun X : ℕ =>
        ∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset,
          (w T₁ * w T₂) *
            ((X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
              (if d T₁ ∣ ⌊α₁ * (n : ℝ) + β₁⌋₊ ∧ d T₂ ∣ ⌊α₂ * (n : ℝ) + β₂⌋₊ then (1 : ℝ) else 0)))
      atTop
      (nhds (∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset,
        (w T₁ * w T₂) * (((d T₁ : ℝ)⁻¹) * ((d T₂ : ℝ)⁻¹)))) := by
    refine tendsto_finsetSum _ (fun T₁ hT₁ => tendsto_finsetSum _ (fun T₂ hT₂ => ?_))
    have hd1 : 1 ≤ d T₁ := Finset.one_le_prod' (fun p hp =>
      (Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hT₁ hp)).one_lt.le)
    have hd2 : 1 ≤ d T₂ := Finset.one_le_prod' (fun p hp =>
      (Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hT₂ hp)).one_lt.le)
    exact (tendsto_joint_div_density hα₁ hα₂ hlin hd1 hd2).const_mul (w T₁ * w T₂)
  have hsum_eq :
      (∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset,
        (w T₁ * w T₂) * (((d T₁ : ℝ)⁻¹) * ((d T₂ : ℝ)⁻¹))) =
      (∏ p ∈ S, (1 - ((p : ℝ) ^ 2)⁻¹)) ^ 2 := by
    have hfactor : ∀ T : Finset ℕ, w T * (d T : ℝ)⁻¹ = ∏ p ∈ T, (-((p : ℝ) ^ 2)⁻¹) := by
      intro T
      simp only [w, d, Nat.cast_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      rw [neg_mul, sq, mul_inv]
    have hsingle : ∑ T ∈ S.powerset, w T * (d T : ℝ)⁻¹ =
        ∏ p ∈ S, (1 - ((p : ℝ) ^ 2)⁻¹) := by
      simp_rw [hfactor]
      rw [← Finset.prod_one_add]
      refine Finset.prod_congr rfl (fun p _ => by ring)
    calc ∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset,
          (w T₁ * w T₂) * (((d T₁ : ℝ)⁻¹) * ((d T₂ : ℝ)⁻¹))
        = ∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset,
          (w T₁ * (d T₁ : ℝ)⁻¹) * (w T₂ * (d T₂ : ℝ)⁻¹) := by
          refine Finset.sum_congr rfl (fun T₁ _ => Finset.sum_congr rfl (fun T₂ _ => by ring))
      _ = (∑ T₁ ∈ S.powerset, w T₁ * (d T₁ : ℝ)⁻¹) *
          (∑ T₂ ∈ S.powerset, w T₂ * (d T₂ : ℝ)⁻¹) := (Finset.sum_mul_sum _ _ _ _).symm
      _ = (∏ p ∈ S, (1 - ((p : ℝ) ^ 2)⁻¹)) ^ 2 := by rw [hsingle, sq]
  rw [hsum_eq] at hlim
  exact hlim.congr (fun X => (hrew X).symm)

private lemma sum_inv_sq_Icc_le (P M : ℕ) (hP : 2 ≤ P) :
    ∑ k ∈ Finset.Icc P M, ((k : ℝ) ^ 2)⁻¹ ≤ ((P - 1 : ℕ) : ℝ)⁻¹ := by
  by_cases hPM : M < P
  · rw [Finset.Icc_eq_empty (not_le.mpr hPM), Finset.sum_empty]
    positivity
  · push Not at hPM
    have htele : ∀ k ∈ Finset.Icc P M,
        ((k : ℝ) ^ 2)⁻¹ ≤ ((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹ := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk2 : 2 ≤ k := le_trans hP hk.1
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hkm1pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hsub : ((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹ = (((k - 1 : ℕ) : ℝ) * (k : ℝ))⁻¹ := by
        have hkm1ne : (k : ℝ) - 1 ≠ 0 := by linarith [hcast, hkm1pos]
        rw [hcast]
        field_simp [hkpos.ne', hkm1ne]
        ring
      rw [hsub]
      apply inv_anti₀ (mul_pos hkm1pos hkpos)
      rw [hcast, sq]
      nlinarith
    have hsum_tele : ∀ n : ℕ,
        ∑ k ∈ Finset.Icc P (P + n), (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) =
          ((P - 1 : ℕ) : ℝ)⁻¹ - ((P + n : ℕ) : ℝ)⁻¹ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hIcc : Finset.Icc P (P + (n + 1)) = insert (P + (n + 1)) (Finset.Icc P (P + n)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : P + (n + 1) ∉ Finset.Icc P (P + n) := by simp
        rw [hIcc, Finset.sum_insert hnm, ih]
        have hsub : P + (n + 1) - 1 = P + n := by omega
        rw [hsub]
        ring
    calc ∑ k ∈ Finset.Icc P M, ((k : ℝ) ^ 2)⁻¹
        ≤ ∑ k ∈ Finset.Icc P M, (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) := Finset.sum_le_sum htele
      _ = ((P - 1 : ℕ) : ℝ)⁻¹ - (M : ℝ)⁻¹ := by
          have hM : M = P + (M - P) := by omega
          conv_lhs => rw [hM]
          rw [hsum_tele (M - P), ← hM]
      _ ≤ ((P - 1 : ℕ) : ℝ)⁻¹ := by
          have : 0 ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg M)
          linarith

private lemma card_fiber_floor_le {α : ℝ} (hα : 0 < α) (β : ℝ) (F : Finset ℕ) (m : ℕ)
    (hF : ∀ n ∈ F, ⌊α * (n : ℝ) + β⌋₊ = m) (hm : 1 ≤ m) :
    F.card ≤ ⌊α⁻¹⌋₊ + 1 := by
  by_cases hne : F.Nonempty
  · set n₀ : ℕ := F.min' hne
    have hn₀ : n₀ ∈ F := Finset.min'_mem F hne
    have hsub : F ⊆ Finset.Icc n₀ (n₀ + ⌊α⁻¹⌋₊) := by
      intro n hn
      rw [Finset.mem_Icc]
      refine ⟨Finset.min'_le F n hn, ?_⟩
      have h1 : (m : ℝ) ≤ α * (n₀ : ℝ) + β := by
        have hnn : 0 ≤ α * (n₀ : ℝ) + β := by
          by_contra hlt
          push Not at hlt
          have := Nat.floor_eq_zero.mpr (lt_trans hlt one_pos)
          rw [hF n₀ hn₀] at this
          omega
        exact (hF n₀ hn₀) ▸ Nat.floor_le hnn
      have h2 : α * (n : ℝ) + β < (m : ℝ) + 1 := (hF n hn) ▸ Nat.lt_floor_add_one _
      have hdiff : ((n - n₀ : ℕ) : ℝ) < α⁻¹ := by
        have hle : n₀ ≤ n := Finset.min'_le F n hn
        rw [Nat.cast_sub hle, inv_eq_one_div, lt_div_iff₀ hα]
        nlinarith
      have hnat : n - n₀ ≤ ⌊α⁻¹⌋₊ := by
        by_contra hgt
        push Not at hgt
        have h3 : (⌊α⁻¹⌋₊ : ℝ) + 1 ≤ ((n - n₀ : ℕ) : ℝ) := by exact_mod_cast hgt
        have h4 : α⁻¹ < (⌊α⁻¹⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        linarith
      omega
    calc F.card ≤ (Finset.Icc n₀ (n₀ + ⌊α⁻¹⌋₊)).card := Finset.card_le_card hsub
      _ = ⌊α⁻¹⌋₊ + 1 := by simp [Nat.card_Icc]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

private lemma uniform_tail_1d {α : ℝ} (hα : 0 < α) (β : ℝ) {N₀ P X : ℕ}
    (hN₀ : ∀ n : ℕ, N₀ < n → 1 ≤ ⌊α * (n : ℝ) + β⌋₊) (hP : 2 ≤ P) (hX : 1 ≤ X) :
    (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (N₀ + 1) X,
        ∑ p ∈ (⌊α * (n : ℝ) + β⌋₊).primeFactors.filter (P ≤ ·), (p : ℝ)⁻¹ ≤
      (α + |β|) * ((⌊α⁻¹⌋₊ : ℝ) + 1) * ((P - 1 : ℕ) : ℝ)⁻¹ := by
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  set M : ℕ := ⌊α * (X : ℝ) + |β|⌋₊
  have hinner_le :
      ∑ n ∈ Finset.Icc (N₀ + 1) X,
        ∑ p ∈ (⌊α * (n : ℝ) + β⌋₊).primeFactors.filter (P ≤ ·), (p : ℝ)⁻¹ ≤
      ∑ p ∈ Finset.Icc P M,
        (p : ℝ)⁻¹ * (((Finset.Icc (N₀ + 1) X).filter (fun n : ℕ => p ∣ ⌊α * (n : ℝ) + β⌋₊)).card : ℝ) := by
    have hstep1 : ∀ n ∈ Finset.Icc (N₀ + 1) X,
        ∑ p ∈ (⌊α * (n : ℝ) + β⌋₊).primeFactors.filter (P ≤ ·), (p : ℝ)⁻¹ ≤
        ∑ p ∈ Finset.Icc P M, (if p ∣ ⌊α * (n : ℝ) + β⌋₊ then (p : ℝ)⁻¹ else 0) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))
      intro p hp
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hm1 : 1 ≤ ⌊α * (n : ℝ) + β⌋₊ := hN₀ n (by omega)
      have hpm : p ≤ ⌊α * (n : ℝ) + β⌋₊ := Nat.le_of_dvd (by omega) hp.1.2.1
      have hmM : ⌊α * (n : ℝ) + β⌋₊ ≤ M := by
        apply Nat.floor_mono
        have hnX : (n : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hn.2
        have hβ : β ≤ |β| := le_abs_self β
        nlinarith
      exact ⟨⟨hp.2, le_trans hpm hmM⟩, hp.1.2.1⟩
    calc ∑ n ∈ Finset.Icc (N₀ + 1) X,
          ∑ p ∈ (⌊α * (n : ℝ) + β⌋₊).primeFactors.filter (P ≤ ·), (p : ℝ)⁻¹
        ≤ ∑ n ∈ Finset.Icc (N₀ + 1) X,
          ∑ p ∈ Finset.Icc P M, (if p ∣ ⌊α * (n : ℝ) + β⌋₊ then (p : ℝ)⁻¹ else 0) :=
          Finset.sum_le_sum hstep1
      _ = ∑ p ∈ Finset.Icc P M,
          ∑ n ∈ Finset.Icc (N₀ + 1) X, (if p ∣ ⌊α * (n : ℝ) + β⌋₊ then (p : ℝ)⁻¹ else 0) :=
          Finset.sum_comm
      _ = ∑ p ∈ Finset.Icc P M,
          (p : ℝ)⁻¹ * (((Finset.Icc (N₀ + 1) X).filter (fun n : ℕ => p ∣ ⌊α * (n : ℝ) + β⌋₊)).card : ℝ) := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard_p : ∀ p ∈ Finset.Icc P M,
      (((Finset.Icc (N₀ + 1) X).filter (fun n : ℕ => p ∣ ⌊α * (n : ℝ) + β⌋₊)).card : ℝ) ≤
        ((α * (X : ℝ) + |β|) / (p : ℝ)) * ((⌊α⁻¹⌋₊ : ℝ) + 1) := by
    intro p hp
    rw [Finset.mem_Icc] at hp
    have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    let A := (Finset.Icc (N₀ + 1) X).filter (fun n : ℕ => p ∣ ⌊α * (n : ℝ) + β⌋₊)
    let K := Finset.Icc 1 ⌊(α * (X : ℝ) + |β|) / (p : ℝ)⌋₊
    have hmap : ∀ n ∈ A, ⌊α * (n : ℝ) + β⌋₊ / p ∈ K := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_Icc]
      have hm1 : 1 ≤ ⌊α * (n : ℝ) + β⌋₊ := hN₀ n (by omega)
      have hdiv_pos : 1 ≤ ⌊α * (n : ℝ) + β⌋₊ / p := by
        obtain ⟨k, hk⟩ := hn.2
        have hkpos : 1 ≤ k := by
          by_contra h0; push Not at h0
          have hk0 : k = 0 := by omega
          rw [hk0, mul_zero] at hk; omega
        rw [hk, Nat.mul_div_cancel_left k (by omega)]
        exact hkpos
      refine ⟨hdiv_pos, ?_⟩
      apply Nat.le_floor
      rw [le_div_iff₀ hppos]
      have hle : ((⌊α * (n : ℝ) + β⌋₊ / p : ℕ) : ℝ) * (p : ℝ) ≤ (⌊α * (n : ℝ) + β⌋₊ : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self _ p
      have hfl : (⌊α * (n : ℝ) + β⌋₊ : ℝ) ≤ α * (n : ℝ) + β :=
        Nat.floor_le (by
          by_contra hlt; push Not at hlt
          have := Nat.floor_eq_zero.mpr (lt_trans hlt one_pos); omega)
      have hnX : (n : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hn.1.2
      have hβ : β ≤ |β| := le_abs_self β
      nlinarith
    have hfib : ∀ k ∈ K,
        (A.filter (fun n : ℕ => ⌊α * (n : ℝ) + β⌋₊ / p = k)).card ≤ ⌊α⁻¹⌋₊ + 1 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      refine card_fiber_floor_le hα β _ (p * k) ?_ (Nat.mul_pos (by omega) (by omega))
      intro n hn
      rw [Finset.mem_filter] at hn
      have hdvd : p ∣ ⌊α * (n : ℝ) + β⌋₊ := (Finset.mem_filter.mp hn.1).2
      rw [← hn.2, Nat.mul_div_cancel' hdvd]
    have hcard_nat : A.card ≤ K.card * (⌊α⁻¹⌋₊ + 1) := by
      calc A.card = ∑ k ∈ K, (A.filter (fun n : ℕ => ⌊α * (n : ℝ) + β⌋₊ / p = k)).card := by
            rw [Finset.card_eq_sum_card_fiberwise hmap]
        _ ≤ ∑ _k ∈ K, (⌊α⁻¹⌋₊ + 1) := Finset.sum_le_sum hfib
        _ = K.card * (⌊α⁻¹⌋₊ + 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hKcard : (K.card : ℝ) ≤ (α * (X : ℝ) + |β|) / (p : ℝ) := by
      simp only [K, Nat.card_Icc, add_tsub_cancel_right]
      exact Nat.floor_le (div_nonneg (by positivity) hppos.le)
    calc (A.card : ℝ) ≤ (K.card : ℝ) * ((⌊α⁻¹⌋₊ : ℝ) + 1) := by exact_mod_cast hcard_nat
      _ ≤ ((α * (X : ℝ) + |β|) / (p : ℝ)) * ((⌊α⁻¹⌋₊ : ℝ) + 1) := by gcongr
  have hXge1 : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX
  have hcoeff : (X : ℝ)⁻¹ * (α * (X : ℝ) + |β|) ≤ α + |β| := by
    rw [mul_add, ← mul_assoc, mul_comm ((X : ℝ)⁻¹) α, mul_assoc,
      inv_mul_cancel₀ hXpos.ne', mul_one]
    have hinv_le : (X : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hXge1
    nlinarith [abs_nonneg β]
  calc (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (N₀ + 1) X,
        ∑ p ∈ (⌊α * (n : ℝ) + β⌋₊).primeFactors.filter (P ≤ ·), (p : ℝ)⁻¹
      ≤ (X : ℝ)⁻¹ * ∑ p ∈ Finset.Icc P M,
          (p : ℝ)⁻¹ * (((Finset.Icc (N₀ + 1) X).filter (fun n : ℕ => p ∣ ⌊α * (n : ℝ) + β⌋₊)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hinner_le (inv_nonneg.mpr hXpos.le)
    _ ≤ (X : ℝ)⁻¹ * ∑ p ∈ Finset.Icc P M,
          (p : ℝ)⁻¹ * (((α * (X : ℝ) + |β|) / (p : ℝ)) * ((⌊α⁻¹⌋₊ : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hXpos.le)
        refine Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hcard_p p hp)
          (inv_nonneg.mpr (Nat.cast_nonneg p)))
    _ = ((X : ℝ)⁻¹ * (α * (X : ℝ) + |β|)) * ((⌊α⁻¹⌋₊ : ℝ) + 1) *
          ∑ p ∈ Finset.Icc P M, ((p : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [div_eq_mul_inv, sq, mul_inv]
        ring
    _ ≤ (α + |β|) * ((⌊α⁻¹⌋₊ : ℝ) + 1) * ((P - 1 : ℕ) : ℝ)⁻¹ := by
        have hsum_nn : 0 ≤ ∑ p ∈ Finset.Icc P M, ((p : ℝ) ^ 2)⁻¹ :=
          Finset.sum_nonneg (fun p _ => by positivity)
        have hsum_le := sum_inv_sq_Icc_le P M hP
        have h1 : ((X : ℝ)⁻¹ * (α * (X : ℝ) + |β|)) * ((⌊α⁻¹⌋₊ : ℝ) + 1) ≤
            (α + |β|) * ((⌊α⁻¹⌋₊ : ℝ) + 1) := by
          gcongr
        have h2 : ((X : ℝ)⁻¹ * (α * (X : ℝ) + |β|)) * ((⌊α⁻¹⌋₊ : ℝ) + 1) *
            ∑ p ∈ Finset.Icc P M, ((p : ℝ) ^ 2)⁻¹ ≤
            (α + |β|) * ((⌊α⁻¹⌋₊ : ℝ) + 1) * ∑ p ∈ Finset.Icc P M, ((p : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 hsum_nn
        exact h2.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))

private lemma tendsto_euler_prod_two :
    Tendsto (fun P : ℕ => ∏ p ∈ Nat.primesBelow P, (1 - ((p : ℝ) ^ 2)⁻¹))
      atTop (nhds (6 / Real.pi ^ 2)) := by
  have h1 : (1 : ℝ) < ((2 : ℂ)).re := by norm_num
  have hzeta := riemannZeta_eulerProduct h1
  rw [riemannZeta_two] at hzeta
  have hne : ((Real.pi : ℂ) ^ 2 / 6) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have hinv := hzeta.inv₀ hne
  have hre := (Complex.continuous_re.tendsto _).comp hinv
  have hval : (((Real.pi : ℂ) ^ 2 / 6)⁻¹).re = 6 / Real.pi ^ 2 := by
    have : (((Real.pi : ℂ) ^ 2 / 6)⁻¹) = (((6 / Real.pi ^ 2 : ℝ) : ℂ)) := by
      push_cast; field_simp [Real.pi_ne_zero]
    rw [this, Complex.ofReal_re]
  rw [hval] at hre
  refine hre.congr (fun P => ?_)
  have hprod : (∏ p ∈ Nat.primesBelow P, (1 - (p : ℂ) ^ (-(2 : ℂ)))⁻¹)⁻¹ =
      ((∏ p ∈ Nat.primesBelow P, (1 - ((p : ℝ) ^ 2)⁻¹) : ℝ) : ℂ) := by
    rw [← Finset.prod_inv_distrib, Complex.ofReal_prod]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [inv_inv, Complex.cpow_neg, Complex.cpow_two]
    push_cast
    rfl
  rw [Function.comp_apply, hprod, Complex.ofReal_re]

private lemma part2a_normalized_totient
    {α₁ α₂ β₁ β₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlin : LinearIndependent ℚ ![(1 : ℝ), α₁, α₂]) :
    Tendsto
      (fun X : ℕ =>
        (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
          normalizedTotient ⌊α₁ * (n : ℝ) + β₁⌋₊ *
          normalizedTotient ⌊α₂ * (n : ℝ) + β₂⌋₊)
      atTop (nhds ((6 / Real.pi ^ 2) ^ 2)) := by
  let a₁ : ℕ → ℕ := fun n => ⌊α₁ * (n : ℝ) + β₁⌋₊
  let a₂ : ℕ → ℕ := fun n => ⌊α₂ * (n : ℝ) + β₂⌋₊
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (max ((1 - β₁) / α₁) ((1 - β₂) / α₂))
  have hN₀_1 : ∀ n : ℕ, N₀ < n → 1 ≤ a₁ n := by
    intro n hn
    apply Nat.le_floor
    have : (1 - β₁) / α₁ < (n : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_trans hN₀_gt (Nat.cast_lt.mpr hn))
    rw [div_lt_iff₀ hα₁] at this
    push_cast
    linarith
  have hN₀_2 : ∀ n : ℕ, N₀ < n → 1 ≤ a₂ n := by
    intro n hn
    apply Nat.le_floor
    have : (1 - β₂) / α₂ < (n : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_trans hN₀_gt (Nat.cast_lt.mpr hn))
    rw [div_lt_iff₀ hα₂] at this
    push_cast
    linarith
  set C : ℝ := (α₁ + |β₁|) * ((⌊α₁⁻¹⌋₊ : ℝ) + 1) + (α₂ + |β₂|) * ((⌊α₂⁻¹⌋₊ : ℝ) + 1)
  have hC_nn : 0 ≤ C := by positivity
  have heuler_sq : Tendsto
      (fun P : ℕ => (∏ p ∈ Nat.primesBelow P, (1 - ((p : ℝ) ^ 2)⁻¹)) ^ 2)
      atTop (nhds ((6 / Real.pi ^ 2) ^ 2)) :=
    tendsto_euler_prod_two.pow 2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P₁, hP₁⟩ := Metric.tendsto_atTop.mp heuler_sq (ε / 3) (by linarith)
  obtain ⟨P₂, hP₂⟩ := exists_nat_gt (3 * C / ε + 1)
  let P : ℕ := max (max P₁ P₂) 2
  have hPP₁ : P₁ ≤ P := le_trans (le_max_left _ _) (le_max_left _ _)
  have hPP₂ : P₂ ≤ P := le_trans (le_max_right _ _) (le_max_left _ _)
  have hP2 : 2 ≤ P := le_max_right _ _
  have hE_close : |(∏ p ∈ Nat.primesBelow P, (1 - ((p : ℝ) ^ 2)⁻¹)) ^ 2 -
      (6 / Real.pi ^ 2) ^ 2| < ε / 3 := by
    simpa [Real.dist_eq] using hP₁ P hPP₁
  have htail_small : C * ((P - 1 : ℕ) : ℝ)⁻¹ < ε / 3 := by
    have hPm1 : 0 < ((P - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgt : 3 * C / ε < ((P - 1 : ℕ) : ℝ) := by
      have h1 : 3 * C / ε + 1 < (P : ℝ) := lt_of_lt_of_le hP₂ (Nat.cast_le.mpr hPP₂)
      rw [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
      linarith
    rw [div_lt_iff₀ hε] at hgt
    rw [mul_inv_lt_iff₀ hPm1]
    linarith
  have hphiP_lim := tendsto_phiP_joint_mean (β₁ := β₁) (β₂ := β₂) hα₁ hα₂ hlin P
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hphiP_lim (ε / 6) (by linarith)
  obtain ⟨X₂, hX₂⟩ := exists_nat_gt (6 * (N₀ : ℝ) / ε)
  refine ⟨max (max X₁ X₂) 1, fun X hX => ?_⟩
  have hXX₁ : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXX₂ : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hphiP_close :
      |(X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, phiP P (a₁ n) * phiP P (a₂ n) -
        (∏ p ∈ Nat.primesBelow P, (1 - ((p : ℝ) ^ 2)⁻¹)) ^ 2| < ε / 6 := by
    simpa [Real.dist_eq] using hX₁ X hXX₁
  have hN₀_small : (X : ℝ)⁻¹ * (N₀ : ℝ) < ε / 6 := by
    have hgt : 6 * (N₀ : ℝ) / ε < (X : ℝ) := lt_of_lt_of_le hX₂ (Nat.cast_le.mpr hXX₂)
    rw [div_lt_iff₀ hε] at hgt
    rw [inv_mul_lt_iff₀ hXpos]
    linarith
  have hdiff_bound :
      |(X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, normalizedTotient (a₁ n) * normalizedTotient (a₂ n) -
        (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, phiP P (a₁ n) * phiP P (a₂ n)| ≤
      (X : ℝ)⁻¹ * (N₀ : ℝ) + C * ((P - 1 : ℕ) : ℝ)⁻¹ := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, abs_of_pos hXpos]
    have hsplit : Finset.Icc 1 X =
        Finset.Icc 1 (min X N₀) ∪ Finset.Icc (N₀ + 1) X := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (min X N₀)) (Finset.Icc (N₀ + 1) X) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    have hhead : ∑ n ∈ Finset.Icc 1 (min X N₀),
        |normalizedTotient (a₁ n) * normalizedTotient (a₂ n) - phiP P (a₁ n) * phiP P (a₂ n)| ≤
        (N₀ : ℝ) := by
      calc ∑ n ∈ Finset.Icc 1 (min X N₀),
            |normalizedTotient (a₁ n) * normalizedTotient (a₂ n) - phiP P (a₁ n) * phiP P (a₂ n)|
          ≤ ∑ _n ∈ Finset.Icc 1 (min X N₀), (1 : ℝ) := by
            refine Finset.sum_le_sum (fun n _ => ?_)
            have h1 : 0 ≤ normalizedTotient (a₁ n) * normalizedTotient (a₂ n) :=
              mul_nonneg (normalizedTotient_nonneg _) (normalizedTotient_nonneg _)
            have h2 : normalizedTotient (a₁ n) * normalizedTotient (a₂ n) ≤ 1 :=
              mul_le_one₀ (normalizedTotient_le_one _) (normalizedTotient_nonneg _) (normalizedTotient_le_one _)
            have h3 : 0 ≤ phiP P (a₁ n) * phiP P (a₂ n) :=
              mul_nonneg (phiP_nonneg _ _) (phiP_nonneg _ _)
            have h4 : phiP P (a₁ n) * phiP P (a₂ n) ≤ 1 :=
              mul_le_one₀ (phiP_le_one _ _) (phiP_nonneg _ _) (phiP_le_one _ _)
            rw [abs_le]; constructor <;> linarith
        _ = ((Finset.Icc 1 (min X N₀)).card : ℝ) := by simp
        _ ≤ (N₀ : ℝ) := by
            simp only [Nat.card_Icc, add_tsub_cancel_right]
            exact_mod_cast Nat.min_le_right X N₀
    have htail_pt : ∀ n ∈ Finset.Icc (N₀ + 1) X,
        |normalizedTotient (a₁ n) * normalizedTotient (a₂ n) - phiP P (a₁ n) * phiP P (a₂ n)| ≤
          (∑ p ∈ (a₁ n).primeFactors.filter (P ≤ ·), (p : ℝ)⁻¹) +
          (∑ p ∈ (a₂ n).primeFactors.filter (P ≤ ·), (p : ℝ)⁻¹) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have ha1_ne : a₁ n ≠ 0 := by have := hN₀_1 n (by omega); omega
      have ha2_ne : a₂ n ≠ 0 := by have := hN₀_2 n (by omega); omega
      obtain ⟨h1nn, h1le⟩ := phiP_sub_normalizedTotient_bounds P ha1_ne
      obtain ⟨h2nn, h2le⟩ := phiP_sub_normalizedTotient_bounds P ha2_ne
      have hsub_eq : phiP P (a₁ n) * phiP P (a₂ n) - normalizedTotient (a₁ n) * normalizedTotient (a₂ n) =
          (phiP P (a₁ n) - normalizedTotient (a₁ n)) * phiP P (a₂ n) +
          normalizedTotient (a₁ n) * (phiP P (a₂ n) - normalizedTotient (a₂ n)) := by ring
      have hge0 : 0 ≤ phiP P (a₁ n) * phiP P (a₂ n) - normalizedTotient (a₁ n) * normalizedTotient (a₂ n) := by
        rw [hsub_eq]
        exact add_nonneg (mul_nonneg h1nn (phiP_nonneg _ _)) (mul_nonneg (normalizedTotient_nonneg _) h2nn)
      rw [abs_sub_comm, abs_of_nonneg hge0, hsub_eq]
      have hm1 : (phiP P (a₁ n) - normalizedTotient (a₁ n)) * phiP P (a₂ n) ≤
          phiP P (a₁ n) - normalizedTotient (a₁ n) := by
        simpa using mul_le_mul_of_nonneg_left (phiP_le_one P (a₂ n)) h1nn
      have hm2 : normalizedTotient (a₁ n) * (phiP P (a₂ n) - normalizedTotient (a₂ n)) ≤
          phiP P (a₂ n) - normalizedTotient (a₂ n) := by
        simpa using mul_le_mul_of_nonneg_right (normalizedTotient_le_one (a₁ n)) h2nn
      linarith
    have htail1 := uniform_tail_1d hα₁ β₁ hN₀_1 hP2 hX1
    have htail2 := uniform_tail_1d hα₂ β₂ hN₀_2 hP2 hX1
    calc (X : ℝ)⁻¹ * |∑ n ∈ Finset.Icc 1 X,
            (normalizedTotient (a₁ n) * normalizedTotient (a₂ n) - phiP P (a₁ n) * phiP P (a₂ n))|
        ≤ (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
            |normalizedTotient (a₁ n) * normalizedTotient (a₂ n) - phiP P (a₁ n) * phiP P (a₂ n)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hXpos.le)
      _ = (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (min X N₀),
            |normalizedTotient (a₁ n) * normalizedTotient (a₂ n) - phiP P (a₁ n) * phiP P (a₂ n)| +
          (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (N₀ + 1) X,
            |normalizedTotient (a₁ n) * normalizedTotient (a₂ n) - phiP P (a₁ n) * phiP P (a₂ n)| := by
          rw [hsplit, Finset.sum_union hdisj, mul_add]
      _ ≤ (X : ℝ)⁻¹ * (N₀ : ℝ) +
          ((X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (N₀ + 1) X,
              ∑ p ∈ (a₁ n).primeFactors.filter (P ≤ ·), (p : ℝ)⁻¹ +
           (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (N₀ + 1) X,
              ∑ p ∈ (a₂ n).primeFactors.filter (P ≤ ·), (p : ℝ)⁻¹) := by
          gcongr
          rw [← mul_add, ← Finset.sum_add_distrib]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum htail_pt) (inv_nonneg.mpr hXpos.le)
      _ ≤ (X : ℝ)⁻¹ * (N₀ : ℝ) + C * ((P - 1 : ℕ) : ℝ)⁻¹ := by
          have : (α₁ + |β₁|) * ((⌊α₁⁻¹⌋₊ : ℝ) + 1) * ((P - 1 : ℕ) : ℝ)⁻¹ +
              (α₂ + |β₂|) * ((⌊α₂⁻¹⌋₊ : ℝ) + 1) * ((P - 1 : ℕ) : ℝ)⁻¹ =
              C * ((P - 1 : ℕ) : ℝ)⁻¹ := by simp only [C]; ring
          linarith
  rw [Real.dist_eq]
  calc |(X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, normalizedTotient (a₁ n) * normalizedTotient (a₂ n) -
        (6 / Real.pi ^ 2) ^ 2|
      ≤ |(X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, normalizedTotient (a₁ n) * normalizedTotient (a₂ n) -
          (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, phiP P (a₁ n) * phiP P (a₂ n)| +
        |(X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, phiP P (a₁ n) * phiP P (a₂ n) -
          (∏ p ∈ Nat.primesBelow P, (1 - ((p : ℝ) ^ 2)⁻¹)) ^ 2| +
        |(∏ p ∈ Nat.primesBelow P, (1 - ((p : ℝ) ^ 2)⁻¹)) ^ 2 - (6 / Real.pi ^ 2) ^ 2| := by
        have h1 := abs_sub_le
          ((X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, normalizedTotient (a₁ n) * normalizedTotient (a₂ n))
          ((X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, phiP P (a₁ n) * phiP P (a₂ n))
          ((6 / Real.pi ^ 2) ^ 2)
        have h2 := abs_sub_le
          ((X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, phiP P (a₁ n) * phiP P (a₂ n))
          ((∏ p ∈ Nat.primesBelow P, (1 - ((p : ℝ) ^ 2)⁻¹)) ^ 2)
          ((6 / Real.pi ^ 2) ^ 2)
        linarith
    _ < ε := by linarith

private lemma part2b_unnormalized_totient
    {α₁ α₂ β₁ β₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlin : LinearIndependent ℚ ![(1 : ℝ), α₁, α₂]) :
    Tendsto
      (fun X : ℕ =>
        ((X : ℝ) ^ 3)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
          (Nat.totient ⌊α₁ * (n : ℝ) + β₁⌋₊ : ℝ) *
          (Nat.totient ⌊α₂ * (n : ℝ) + β₂⌋₊ : ℝ))
      atTop (nhds (α₁ * α₂ / 3 * (6 / Real.pi ^ 2) ^ 2)) := by
  let a₁ : ℕ → ℕ := fun n => ⌊α₁ * (n : ℝ) + β₁⌋₊
  let a₂ : ℕ → ℕ := fun n => ⌊α₂ * (n : ℝ) + β₂⌋₊
  let c : ℕ → ℝ := fun n => normalizedTotient (a₁ n) * normalizedTotient (a₂ n)
  have h2a := part2a_normalized_totient (β₁ := β₁) (β₂ := β₂) hα₁ hα₂ hlin
  have hmain := (tendsto_weighted_sq_of_cesaro h2a).const_mul (α₁ * α₂)
  have hval : α₁ * α₂ * ((6 / Real.pi ^ 2) ^ 2 / 3) = α₁ * α₂ / 3 * (6 / Real.pi ^ 2) ^ 2 := by
    ring
  rw [hval] at hmain
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (max ((1 - β₁) / α₁) ((1 - β₂) / α₂))
  have hN₀_1 : ∀ n : ℕ, N₀ < n → 1 ≤ a₁ n := by
    intro n hn
    apply Nat.le_floor
    have : (1 - β₁) / α₁ < (n : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_trans hN₀_gt (Nat.cast_lt.mpr hn))
    rw [div_lt_iff₀ hα₁] at this
    push_cast
    linarith
  have hN₀_2 : ∀ n : ℕ, N₀ < n → 1 ≤ a₂ n := by
    intro n hn
    apply Nat.le_floor
    have : (1 - β₂) / α₂ < (n : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_trans hN₀_gt (Nat.cast_lt.mpr hn))
    rw [div_lt_iff₀ hα₂] at this
    push_cast
    linarith
  set K₁ : ℝ := (|β₁| + 1) * α₂ + α₁ * (|β₂| + 1)
  set K₂ : ℝ := (|β₁| + 1) * |β₂|
  set H₀ : ℝ := ∑ n ∈ Finset.Icc 1 N₀,
    |(Nat.totient (a₁ n) : ℝ) * (Nat.totient (a₂ n) : ℝ) - α₁ * α₂ * (n : ℝ) ^ 2 * c n|
  have hdiff_zero : Tendsto
      (fun X : ℕ =>
        ((X : ℝ) ^ 3)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
          ((Nat.totient (a₁ n) : ℝ) * (Nat.totient (a₂ n) : ℝ) -
            α₁ * α₂ * (n : ℝ) ^ 2 * c n))
      atTop (nhds 0) := by
    have hpt : ∀ n : ℕ, N₀ < n →
        |(Nat.totient (a₁ n) : ℝ) * (Nat.totient (a₂ n) : ℝ) -
          α₁ * α₂ * (n : ℝ) ^ 2 * c n| ≤ K₁ * (n : ℝ) + K₂ := by
      intro n hn
      have ha1_pos : 1 ≤ a₁ n := hN₀_1 n hn
      have ha2_pos : 1 ≤ a₂ n := hN₀_2 n hn
      have hφ1 : (Nat.totient (a₁ n) : ℝ) = (a₁ n : ℝ) * normalizedTotient (a₁ n) := by
        unfold normalizedTotient
        rw [if_neg (by omega), mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
      have hφ2 : (Nat.totient (a₂ n) : ℝ) = (a₂ n : ℝ) * normalizedTotient (a₂ n) := by
        unfold normalizedTotient
        rw [if_neg (by omega), mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
      have hc_nn : 0 ≤ c n := mul_nonneg (normalizedTotient_nonneg _) (normalizedTotient_nonneg _)
      have hc_le : c n ≤ 1 :=
        mul_le_one₀ (normalizedTotient_le_one _) (normalizedTotient_nonneg _) (normalizedTotient_le_one _)
      have hrew : (Nat.totient (a₁ n) : ℝ) * (Nat.totient (a₂ n) : ℝ) -
          α₁ * α₂ * (n : ℝ) ^ 2 * c n =
          ((a₁ n : ℝ) * (a₂ n : ℝ) - α₁ * α₂ * (n : ℝ) ^ 2) * c n := by
        rw [hφ1, hφ2]; simp only [c]; ring
      rw [hrew, abs_mul, abs_of_nonneg hc_nn]
      have ha1_diff : |(a₁ n : ℝ) - α₁ * (n : ℝ)| ≤ |β₁| + 1 := by
        have h1 : (a₁ n : ℝ) ≤ α₁ * (n : ℝ) + β₁ :=
          Nat.floor_le (by
            by_contra hlt; push Not at hlt
            have h0 : a₁ n = 0 := Nat.floor_eq_zero.mpr (lt_trans hlt one_pos); omega)
        have h2 : α₁ * (n : ℝ) + β₁ < (a₁ n : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [abs_le]
        constructor <;> linarith [le_abs_self β₁, neg_le_abs β₁]
      have ha2_diff : |(a₂ n : ℝ) - α₂ * (n : ℝ)| ≤ |β₂| + 1 := by
        have h1 : (a₂ n : ℝ) ≤ α₂ * (n : ℝ) + β₂ :=
          Nat.floor_le (by
            by_contra hlt; push Not at hlt
            have h0 : a₂ n = 0 := Nat.floor_eq_zero.mpr (lt_trans hlt one_pos); omega)
        have h2 : α₂ * (n : ℝ) + β₂ < (a₂ n : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [abs_le]
        constructor <;> linarith [le_abs_self β₂, neg_le_abs β₂]
      have ha2_le : (a₂ n : ℝ) ≤ α₂ * (n : ℝ) + |β₂| := by
        have h1 : (a₂ n : ℝ) ≤ α₂ * (n : ℝ) + β₂ :=
          Nat.floor_le (by
            by_contra hlt; push Not at hlt
            have h0 : a₂ n = 0 := Nat.floor_eq_zero.mpr (lt_trans hlt one_pos); omega)
        linarith [le_abs_self β₂]
      have hprod_diff : |(a₁ n : ℝ) * (a₂ n : ℝ) - α₁ * α₂ * (n : ℝ) ^ 2| ≤
          K₁ * (n : ℝ) + K₂ := by
        have heq : (a₁ n : ℝ) * (a₂ n : ℝ) - α₁ * α₂ * (n : ℝ) ^ 2 =
            ((a₁ n : ℝ) - α₁ * (n : ℝ)) * (a₂ n : ℝ) +
            (α₁ * (n : ℝ)) * ((a₂ n : ℝ) - α₂ * (n : ℝ)) := by ring
        rw [heq]
        calc |((a₁ n : ℝ) - α₁ * (n : ℝ)) * (a₂ n : ℝ) +
              (α₁ * (n : ℝ)) * ((a₂ n : ℝ) - α₂ * (n : ℝ))|
            ≤ |((a₁ n : ℝ) - α₁ * (n : ℝ)) * (a₂ n : ℝ)| +
              |(α₁ * (n : ℝ)) * ((a₂ n : ℝ) - α₂ * (n : ℝ))| := abs_add_le _ _
          _ = |(a₁ n : ℝ) - α₁ * (n : ℝ)| * (a₂ n : ℝ) +
              (α₁ * (n : ℝ)) * |(a₂ n : ℝ) - α₂ * (n : ℝ)| := by
              have h_abs1 : |(a₂ n : ℝ)| = (a₂ n : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
              have h_abs2 : |α₁ * (n : ℝ)| = α₁ * (n : ℝ) :=
                abs_of_nonneg (mul_nonneg hα₁.le (Nat.cast_nonneg _))
              rw [abs_mul, abs_mul, h_abs1, h_abs2]
          _ ≤ (|β₁| + 1) * (α₂ * (n : ℝ) + |β₂|) + (α₁ * (n : ℝ)) * (|β₂| + 1) := by
              have h1 := mul_le_mul ha1_diff ha2_le (Nat.cast_nonneg (a₂ n)) (by positivity)
              have h2 := mul_le_mul_of_nonneg_left ha2_diff (mul_nonneg hα₁.le (Nat.cast_nonneg n))
              linarith
          _ = K₁ * (n : ℝ) + K₂ := by simp only [K₁, K₂]; ring
      calc |(a₁ n : ℝ) * (a₂ n : ℝ) - α₁ * α₂ * (n : ℝ) ^ 2| * c n
          ≤ |(a₁ n : ℝ) * (a₂ n : ℝ) - α₁ * α₂ * (n : ℝ) ^ 2| * 1 :=
            mul_le_mul_of_nonneg_left hc_le (abs_nonneg _)
        _ ≤ K₁ * (n : ℝ) + K₂ := by linarith
    have hbd : ∀ X : ℕ,
        |((X : ℝ) ^ 3)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
          ((Nat.totient (a₁ n) : ℝ) * (Nat.totient (a₂ n) : ℝ) -
            α₁ * α₂ * (n : ℝ) ^ 2 * c n)| ≤
        ((X : ℝ) ^ 3)⁻¹ * H₀ + K₁ * (X : ℝ)⁻¹ + K₂ * ((X : ℝ) ^ 2)⁻¹ := by
      intro X
      by_cases hX0 : X = 0
      · subst hX0; simp
      · have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX0)
        rw [abs_mul, abs_inv, abs_of_pos (pow_pos hXpos 3)]
        have hsplit : Finset.Icc 1 X =
            Finset.Icc 1 (min X N₀) ∪ Finset.Icc (N₀ + 1) X := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 (min X N₀)) (Finset.Icc (N₀ + 1) X) := by
          rw [Finset.disjoint_left]
          intro n h1 h2
          simp only [Finset.mem_Icc] at h1 h2
          omega
        have hhead : ∑ n ∈ Finset.Icc 1 (min X N₀),
            |(Nat.totient (a₁ n) : ℝ) * (Nat.totient (a₂ n) : ℝ) -
              α₁ * α₂ * (n : ℝ) ^ 2 * c n| ≤ H₀ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
          intro n hn
          simp only [Finset.mem_Icc] at hn ⊢
          exact ⟨hn.1, le_trans hn.2 (Nat.min_le_right X N₀)⟩
        have htail : ∑ n ∈ Finset.Icc (N₀ + 1) X,
            |(Nat.totient (a₁ n) : ℝ) * (Nat.totient (a₂ n) : ℝ) -
              α₁ * α₂ * (n : ℝ) ^ 2 * c n| ≤
            K₁ * (X : ℝ) ^ 2 + K₂ * (X : ℝ) := by
          calc ∑ n ∈ Finset.Icc (N₀ + 1) X,
                |(Nat.totient (a₁ n) : ℝ) * (Nat.totient (a₂ n) : ℝ) -
                  α₁ * α₂ * (n : ℝ) ^ 2 * c n|
              ≤ ∑ n ∈ Finset.Icc (N₀ + 1) X, (K₁ * (n : ℝ) + K₂) :=
                Finset.sum_le_sum (fun n hn => hpt n (by rw [Finset.mem_Icc] at hn; omega))
            _ ≤ ∑ _n ∈ Finset.Icc (N₀ + 1) X, (K₁ * (X : ℝ) + K₂) := by
                refine Finset.sum_le_sum (fun n hn => ?_)
                rw [Finset.mem_Icc] at hn
                have : (n : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hn.2
                have hK1 : 0 ≤ K₁ := by positivity
                nlinarith
            _ = ((Finset.Icc (N₀ + 1) X).card : ℝ) * (K₁ * (X : ℝ) + K₂) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (X : ℝ) * (K₁ * (X : ℝ) + K₂) := by
                have hc : (Finset.Icc (N₀ + 1) X).card ≤ X := by
                  rw [Nat.card_Icc]; omega
                have hnn : 0 ≤ K₁ * (X : ℝ) + K₂ := by positivity
                exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hnn
            _ = K₁ * (X : ℝ) ^ 2 + K₂ * (X : ℝ) := by ring
        calc ((X : ℝ) ^ 3)⁻¹ * |∑ n ∈ Finset.Icc 1 X,
              ((Nat.totient (a₁ n) : ℝ) * (Nat.totient (a₂ n) : ℝ) -
                α₁ * α₂ * (n : ℝ) ^ 2 * c n)|
            ≤ ((X : ℝ) ^ 3)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
              |(Nat.totient (a₁ n) : ℝ) * (Nat.totient (a₂ n) : ℝ) -
                α₁ * α₂ * (n : ℝ) ^ 2 * c n| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ ((X : ℝ) ^ 3)⁻¹ * (H₀ + (K₁ * (X : ℝ) ^ 2 + K₂ * (X : ℝ))) := by
              rw [hsplit, Finset.sum_union hdisj]
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ((X : ℝ) ^ 3)⁻¹ * H₀ + K₁ * (X : ℝ)⁻¹ + K₂ * ((X : ℝ) ^ 2)⁻¹ := by
              field_simp [hXpos.ne']
              ring
    have hinv : Tendsto (fun X : ℕ => (X : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlim0 : Tendsto
        (fun X : ℕ => ((X : ℝ) ^ 3)⁻¹ * H₀ + K₁ * (X : ℝ)⁻¹ + K₂ * ((X : ℝ) ^ 2)⁻¹)
        atTop (nhds (0 ^ 3 * H₀ + K₁ * 0 + K₂ * 0 ^ 2)) := by
      have h2 : Tendsto (fun X : ℕ => ((X : ℝ) ^ 2)⁻¹) atTop (nhds (0 ^ 2)) := by
        simpa [inv_pow] using hinv.pow 2
      have h3 : Tendsto (fun X : ℕ => ((X : ℝ) ^ 3)⁻¹) atTop (nhds (0 ^ 3)) := by
        simpa [inv_pow] using hinv.pow 3
      exact ((h3.mul_const H₀).add (hinv.const_mul K₁)).add (h2.const_mul K₂)
    have h0 : (0 : ℝ) ^ 3 * H₀ + K₁ * 0 + K₂ * 0 ^ 2 = 0 := by ring
    rw [h0] at hlim0
    exact squeeze_zero_norm hbd hlim0
  have hadd := hmain.add hdiff_zero
  rw [add_zero] at hadd
  refine hadd.congr (fun X => ?_)
  have hpull : α₁ * α₂ * (((X : ℝ) ^ 3)⁻¹ * ∑ n ∈ Finset.Icc 1 X, (n : ℝ) ^ 2 * c n) =
      ((X : ℝ) ^ 3)⁻¹ * ∑ n ∈ Finset.Icc 1 X, α₁ * α₂ * (n : ℝ) ^ 2 * c n := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun n _ => by ring)
  rw [hpull, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun n _ => by ring)

end JointTotient

end OMA.P_mo_401032

theorem OMA.solution : type_of% @OMA.S_mo_401032.main :=
  ⟨OMA.P_mo_401032.part1_family_averaged,
   fun _ _ _ _ hα₁ hα₂ hlin =>
     ⟨OMA.P_mo_401032.part2a_normalized_totient hα₁ hα₂ hlin,
      OMA.P_mo_401032.part2b_unnormalized_totient hα₁ hα₂ hlin⟩,
   OMA.P_mo_401032.part3_vonMangoldt_obstruction⟩
