import OMAReductions.R_OeisA247824_conjecture_2_R2_H3_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

namespace ChebUB

open Finset Real ArithmeticFunction

-- ============================================================
-- Part 1: Elementary log bounds via Taylor series of exp
-- ============================================================

private theorem taylor6_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x^2 / 2 + x^3 / 6 + x^4 / 24 + x^5 / 120 + x^6 / 720 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at h
  linarith

private theorem log_lt_of_lt_taylor6 {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x)
    (h : a < 1 + x + x^2 / 2 + x^3 / 6 + x^4 / 24 + x^5 / 120 + x^6 / 720) :
    Real.log a < x := by
  rw [Real.log_lt_iff_lt_exp ha]
  exact h.trans_le (taylor6_le_exp hx)

private theorem log_two_lt : Real.log 2 < 69315 / 100000 := by
  have := Real.log_two_lt_d9; linarith

private theorem log_two_gt : (69314 : ℝ) / 100000 < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

private theorem log_three_lt : Real.log 3 < 109862 / 100000 := by
  have h1 : Real.log (3 / 2 : ℝ) < 40547 / 100000 :=
    log_lt_of_lt_taylor6 (by norm_num) (by norm_num) (by norm_num)
  have h2 : Real.log (3 : ℝ) = Real.log (3 / 2 : ℝ) + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith [log_two_lt]

private theorem log_five_lt : Real.log 5 < 160944 / 100000 := by
  have h1 : Real.log (5 / 4 : ℝ) < 223144 / 1000000 :=
    log_lt_of_lt_taylor6 (by norm_num) (by norm_num) (by norm_num)
  have h2 : Real.log (5 : ℝ) = Real.log (5 / 4 : ℝ) + 2 * Real.log 2 := by
    rw [show (2 : ℝ) * Real.log 2 = Real.log (2 ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num,
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith [Real.log_two_lt_d9]

private theorem log_seven_lt : Real.log 7 < 194592 / 100000 := by
  have h1 : Real.log (7 / 6 : ℝ) < 154151 / 1000000 :=
    log_lt_of_lt_taylor6 (by norm_num) (by norm_num) (by norm_num)
  have h2 : Real.log (7 : ℝ) = Real.log (7 / 6 : ℝ) + Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith [Real.log_two_lt_d9, log_three_lt]

private theorem log_eleven_lt : Real.log 11 < 239790 / 100000 := by
  have h1 : Real.log (11 / 10 : ℝ) < 95311 / 1000000 :=
    log_lt_of_lt_taylor6 (by norm_num) (by norm_num) (by norm_num)
  have h2 : Real.log (11 : ℝ) = Real.log (11 / 10 : ℝ) + Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith [Real.log_two_lt_d9, log_five_lt]

private theorem two_mul_div_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    2 * u / (2 + u) ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - 2 * t / (2 + t)
  have hf0 : f 0 = 0 := by simp [f]
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t ht
      have ht0 : 0 ≤ t := ht
      have h1 : 1 + t ≠ 0 := by linarith
      have h2 : 2 + t ≠ 0 := by linarith
      exact ((ContinuousAt.log (continuousAt_const.add continuousAt_id) h1).sub
        ((continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id) h2)).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      have h1 : 1 + t ≠ 0 := by linarith
      have h2 : 2 + t ≠ 0 := by linarith
      exact (((differentiableAt_const 1).add differentiableAt_id).log h1).sub
        (((differentiableAt_const 2).mul differentiableAt_id).div
          ((differentiableAt_const 2).add differentiableAt_id) h2) |>.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      have h1 : (0 : ℝ) < 1 + t := by linarith
      have h2 : (0 : ℝ) < 2 + t := by linarith
      have hd : HasDerivAt f ((1 + t)⁻¹ - 4 / (2 + t) ^ 2) t := by
        have hd1 : HasDerivAt (fun s => Real.log (1 + s)) ((1 + t)⁻¹) t := by
          have := ((hasDerivAt_id t).const_add (1 : ℝ)).log h1.ne'
          simpa using this
        have hd2 : HasDerivAt (fun s => 2 * s / (2 + s)) (4 / (2 + t) ^ 2) t := by
          have ha : HasDerivAt (fun s => (2 : ℝ) * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
          have hb : HasDerivAt (fun s => (2 : ℝ) + s) 1 t := by simpa using (hasDerivAt_id t).const_add (2 : ℝ)
          exact (ha.div hb h2.ne').congr_deriv (by ring)
        exact hd1.sub hd2
      rw [hd.deriv]
      have hsq : 0 ≤ t ^ 2 := sq_nonneg t
      rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos h2), inv_mul_eq_div, le_div_iff₀ h1]
      nlinarith
  have := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [f, add_zero, Real.log_one, mul_zero, zero_div, sub_self] at this
  linarith

private theorem log_540_gt : (25 : ℝ) / 4 < Real.log 540 := by
  have h1 : Real.log (540 : ℝ) = 9 * Real.log 2 + Real.log (1 + 7 / 128 : ℝ) := by
    rw [show (9 : ℝ) * Real.log 2 = Real.log (2 ^ (9 : ℕ)) by rw [Real.log_pow]; norm_num,
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h2 := two_mul_div_le_log_one_add (u := 7 / 128) (by norm_num)
  linarith [log_two_gt]

-- ============================================================
-- Part 2: T(n) = log(n!) = sum Λ(d) * floor(n/d) and elementary bounds
-- ============================================================

private noncomputable def T (n : ℕ) : ℝ := ∑ m ∈ Icc 1 n, Real.log m

private theorem T_eq_sum_vonMangoldt (n : ℕ) :
    T n = ∑ d ∈ Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) := by
  unfold T
  have hlog : ∀ m ∈ Icc 1 n, Real.log (m : ℝ) = ∑ d ∈ m.divisors, Λ d := by
    intro m _; exact (vonMangoldt_sum (n := m)).symm
  rw [Finset.sum_congr rfl hlog]
  have hswap : ∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, Λ d =
      ∑ d ∈ Icc 1 n, ∑ m ∈ (Icc 1 n).filter (fun m => d ∣ m), Λ d := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hmn : m ≤ n := (mem_Icc.mp hm).2
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hmn⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  rw [hswap]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
  have hcard : ((Icc 1 n).filter (fun m => d ∣ m)).card = n / d := by
    have : (Icc 1 n).filter (fun m => d ∣ m) = (Icc 1 (n / d)).image (fun k => d * k) := by
      ext m
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hm1, hmn⟩, k, rfl⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hk; push Not at hk; simp [show k = 0 by omega] at hm1
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
        refine ⟨⟨by nlinarith, ?_⟩, k, rfl⟩
        exact (mul_comm d k).trans_le ((Nat.le_div_iff_mul_le (by omega)).mp hkn)
    rw [this, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
    simp
  exact_mod_cast hcard

private noncomputable def g (x : ℝ) : ℝ := x * Real.log x - x

private theorem g_ge_neg_one {x : ℝ} (hx : 0 ≤ x) : -1 ≤ g x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [g]
  · unfold g
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have hmul := mul_le_mul_of_nonneg_left h hpos.le
    have : x * x⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    nlinarith

private theorem g_le_zero_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : g x ≤ 0 := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp [g]
  · unfold g
    have : Real.log x ≤ 0 := Real.log_nonpos hx0 hx1
    nlinarith

private theorem g_step_lower (m : ℕ) (hm : 1 ≤ m) :
    g ((m + 1 : ℕ) : ℝ) - g m ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : Real.log ((m + 1 : ℝ) / m) ≤ (m + 1 : ℝ) / m - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (m + 1 : ℝ) - Real.log m = Real.log ((m + 1 : ℝ) / m) :=
    (Real.log_div (by positivity) hm_pos.ne').symm
  have h3 : (m : ℝ) * ((m + 1 : ℝ) / m - 1) = 1 := by field_simp; ring
  have h4 : (m : ℝ) * (Real.log (m + 1 : ℝ) - Real.log m) ≤ 1 := by
    rw [h2]; exact (mul_le_mul_of_nonneg_left h1 hm_pos.le).trans_eq h3
  unfold g
  push_cast
  linarith

private theorem g_step_upper (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m : ℝ) ≤ g ((m + 1 : ℕ) : ℝ) - g m := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 : Real.log ((m : ℝ) / ((m : ℝ) + 1)) ≤ (m : ℝ) / ((m : ℝ) + 1) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (m : ℝ) - Real.log ((m : ℝ) + 1) = Real.log ((m : ℝ) / ((m : ℝ) + 1)) :=
    (Real.log_div hm_pos.ne' hm1_pos.ne').symm
  have h3 : ((m : ℝ) + 1) * ((m : ℝ) / ((m : ℝ) + 1) - 1) = -1 := by field_simp; ring
  have h4 : ((m : ℝ) + 1) * (Real.log (m : ℝ) - Real.log ((m : ℝ) + 1)) ≤ -1 := by
    rw [h2]; exact (mul_le_mul_of_nonneg_left h1 hm1_pos.le).trans_eq h3
  unfold g
  push_cast
  linarith

private theorem g_le_T (n : ℕ) : g n ≤ T n := by
  induction n with
  | zero => simp [T, g]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [T, g]
    · unfold T at ih ⊢
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      linarith [g_step_lower k hk]

private theorem T_le_g_add (n : ℕ) : T n ≤ g n + Real.log ((n : ℝ) + 1) + 1 := by
  have hstep : ∀ m : ℕ, T m ≤ g ((m + 1 : ℕ) : ℝ) + 1 := by
    intro m
    induction m with
    | zero => simp [T, g]
    | succ k ih =>
      unfold T at ih ⊢
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      linarith [g_step_upper (k + 1) (by omega)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [T, g]
  · have h1 := hstep n
    have h2 := g_step_lower n hn
    push_cast at h1 h2
    linarith

private theorem g_mono_ge_one {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : g a ≤ g b := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log a - Real.log b = Real.log (a / b) := (Real.log_div ha_pos.ne' hb_pos.ne').symm
  have h3 : b * (a / b - 1) = a - b := by field_simp
  have h4 : b * (Real.log a - Real.log b) ≤ a - b := by
    rw [h2]; exact (mul_le_mul_of_nonneg_left h1 hb_pos.le).trans_eq h3
  have h5 : 0 ≤ (b - a) * Real.log a := mul_nonneg (by linarith) (Real.log_nonneg ha)
  unfold g; nlinarith

private theorem T_div_upper (n d : ℕ) (hd : 1 ≤ d) :
    T (n / d) ≤ g ((n : ℝ) / d) + Real.log ((n : ℝ) + 2) + 1 := by
  have hle : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le
  rcases Nat.eq_zero_or_pos (n / d) with h0 | hpos
  · rw [h0]
    simp only [T, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]
    have h1 : -1 ≤ g ((n : ℝ) / d) := g_ge_neg_one (by positivity)
    have h2 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    linarith
  · have h1 : (1 : ℝ) ≤ (n / d : ℕ) := by exact_mod_cast hpos
    have hgm : g (n / d : ℕ) ≤ g ((n : ℝ) / d) := g_mono_ge_one h1 hle
    have hnd_le : (n / d : ℕ) ≤ n := Nat.div_le_self n d
    have hlog : Real.log (((n / d : ℕ) : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by
        have : ((n / d : ℕ) : ℝ) ≤ n := by exact_mod_cast hnd_le
        linarith)
    linarith [T_le_g_add (n / d)]

private theorem T_div_lower (n d : ℕ) (hd : 1 ≤ d) :
    g ((n : ℝ) / d) - Real.log ((n : ℝ) + 2) ≤ T (n / d) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hle : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le
  have hlt : (n : ℝ) / d < ((n / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd_pos]
    have hmod := Nat.div_add_mod n d
    have hmlt := Nat.mod_lt n (by omega : 0 < d)
    have : n < (n / d + 1) * d := by nlinarith
    have hcast : (n : ℝ) < ((n / d + 1 : ℕ) : ℝ) * d := by exact_mod_cast this
    push_cast at hcast; linarith
  have hdiff : (n : ℝ) / d - ((n / d : ℕ) : ℝ) ≤ 1 := by linarith
  have hT := g_le_T (n / d)
  rcases Nat.eq_zero_or_pos (n / d) with h0 | hpos
  · rw [h0] at hT hlt ⊢
    simp only [Nat.cast_zero, zero_add] at hlt
    have hg0 : g ((n : ℝ) / d) ≤ 0 := g_le_zero_of_le_one (by positivity) hlt.le
    have hlog0 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    simp only [Nat.cast_zero, g, zero_mul, sub_zero] at hT
    linarith
  · have hm_pos : (0 : ℝ) < (n / d : ℕ) := by exact_mod_cast hpos
    have hx_pos : (0 : ℝ) < (n : ℝ) / d := lt_of_lt_of_le hm_pos hle
    have h1 : Real.log (((n : ℝ) / d) / ((n / d : ℕ) : ℝ)) ≤ ((n : ℝ) / d) / ((n / d : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log ((n : ℝ) / d) - Real.log ((n / d : ℕ) : ℝ) =
        Real.log (((n : ℝ) / d) / ((n / d : ℕ) : ℝ)) := (Real.log_div hx_pos.ne' hm_pos.ne').symm
    have h3 : ((n / d : ℕ) : ℝ) * (((n : ℝ) / d) / ((n / d : ℕ) : ℝ) - 1) =
        (n : ℝ) / d - ((n / d : ℕ) : ℝ) := by field_simp
    have h4 : ((n / d : ℕ) : ℝ) * (Real.log ((n : ℝ) / d) - Real.log ((n / d : ℕ) : ℝ)) ≤
        (n : ℝ) / d - ((n / d : ℕ) : ℝ) := by
      rw [h2]; exact (mul_le_mul_of_nonneg_left h1 hm_pos.le).trans_eq h3
    have hlogx_nonneg : 0 ≤ Real.log ((n : ℝ) / d) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ (n / d : ℕ) := by exact_mod_cast hpos
      linarith)
    have hlog_ub : Real.log ((n : ℝ) / d) ≤ Real.log ((n : ℝ) + 2) := by
      apply Real.log_le_log hx_pos
      have : (n : ℝ) / d ≤ n := div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hd)
      linarith
    have hdiff_log : ((n : ℝ) / d - ((n / d : ℕ) : ℝ)) * Real.log ((n : ℝ) / d) ≤
        Real.log ((n : ℝ) + 2) :=
      (mul_le_of_le_one_left hlogx_nonneg hdiff).trans hlog_ub
    unfold g at hT ⊢
    linarith

-- ============================================================
-- Part 3: 9-term M=11 Chebyshev identity (L = 2310)
-- ============================================================

private noncomputable def S (n : ℕ) : ℝ :=
  T n - T (n / 2) - T (n / 3) - T (n / 5) + T (n / 6) - T (n / 7) + T (n / 10) - T (n / 11) + T (n / 2310)

private def Epos (t : ℕ) : ℕ := t + t / 6 + t / 10 + t / 2310

private def Eneg (t : ℕ) : ℕ := t / 2 + t / 3 + t / 5 + t / 7 + t / 11

private def E (t : ℕ) : ℤ := (Epos t : ℤ) - (Eneg t : ℤ)

private theorem E_periodic (t : ℕ) : E (t + 2310) = E t := by
  unfold E Epos Eneg; omega

private theorem E_mod (t : ℕ) : E t = E (t % 2310) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hlt : t < 2310
    · rw [Nat.mod_eq_of_lt hlt]
    · have hsub : t = (t - 2310) + 2310 := by omega
      rw [hsub, E_periodic, Nat.add_mod_right]
      exact ih (t - 2310) (by omega)

private def checkEAt (t : ℕ) : Bool :=
  let p := Epos t
  let q := Eneg t
  (if Nat.ble 1 t && Nat.blt t 15 then Nat.ble (q + 1) p else true) &&
  (if Nat.blt t 616 then Nat.ble q p else true) &&
  Nat.ble q (p + 1)

private noncomputable def checkELoop : ℕ → Bool :=
  Nat.rec true (fun t ih => checkEAt t && ih)

private theorem checkELoop_sound : ∀ n, checkELoop n = true → ∀ t < n, checkEAt t = true := by
  intro n
  induction n with
  | zero => intro _ t ht; omega
  | succ k ih =>
    intro h t ht
    change (checkEAt k && checkELoop k) = true at h
    rw [Bool.and_eq_true] at h
    rcases (show t = k ∨ t < k by omega) with rfl | hlt
    · exact h.1
    · exact ih h.2 t hlt

set_option maxRecDepth 20000 in
private theorem checkELoop_ok : checkELoop 2310 = true := by decide +kernel

private theorem E_bounds_nat {t : ℕ} (ht : t < 2310) :
    (1 ≤ t → t < 15 → Eneg t + 1 ≤ Epos t) ∧
    (t < 616 → Eneg t ≤ Epos t) ∧
    (Eneg t ≤ Epos t + 1) := by
  have h := checkELoop_sound 2310 checkELoop_ok t ht
  unfold checkEAt at h
  simp only [Bool.and_eq_true] at h
  refine ⟨fun h1 h2 => ?_, fun h3 => ?_, ?_⟩
  · have hc := h.1.1
    rw [Nat.ble_eq.mpr h1, Nat.blt_eq.mpr h2] at hc
    exact Nat.le_of_ble_eq_true (by simpa using hc)
  · have hc := h.1.2
    rw [Nat.blt_eq.mpr h3] at hc
    exact Nat.le_of_ble_eq_true (by simpa using hc)
  · exact Nat.le_of_ble_eq_true h.2

private theorem E_lower (t : ℕ) :
    ((if 1 ≤ t then (1 : ℝ) else 0) - (if 15 ≤ t then (1 : ℝ) else 0) -
      (if 616 ≤ t then (1 : ℝ) else 0)) ≤ (E t : ℝ) := by
  by_cases h0 : t = 0
  · subst h0; simp [E, Epos, Eneg]
  · by_cases h15 : t < 15
    · have h := (E_bounds_nat (by omega : t < 2310)).1 (by omega) h15
      have hi : (1 : ℤ) ≤ E t := by unfold E; omega
      have ha : 1 ≤ t := by omega
      have hb : ¬(15 ≤ t) := by omega
      have hc : ¬(616 ≤ t) := by omega
      simp only [ha, hb, hc, ite_true, ite_false, sub_zero]
      exact_mod_cast hi
    · by_cases h616 : t < 616
      · have h := (E_bounds_nat (by omega : t < 2310)).2.1 h616
        have hi : (0 : ℤ) ≤ E t := by unfold E; omega
        have ha : 1 ≤ t := by omega
        have hb : 15 ≤ t := by omega
        have hc : ¬(616 ≤ t) := by omega
        simp only [ha, hb, hc, ite_true, ite_false, sub_self]
        exact_mod_cast hi
      · have h := (E_bounds_nat (Nat.mod_lt t (by decide : 0 < 2310))).2.2
        have hi : (-1 : ℤ) ≤ E (t % 2310) := by unfold E; omega
        rw [← E_mod t] at hi
        have ha : 1 ≤ t := by omega
        have hb : 15 ≤ t := by omega
        have hc : 616 ≤ t := by omega
        simp only [ha, hb, hc, ite_true]
        norm_num
        exact_mod_cast hi

private theorem psi_nat_eq_Icc (m : ℕ) : Chebyshev.psi (m : ℝ) = ∑ d ∈ Icc 1 m, Λ d := by
  rw [Chebyshev.psi, Nat.floor_natCast]
  rfl

private theorem sum_indicator_psi (n r : ℕ) (hr : 1 ≤ r) :
    ∑ d ∈ Icc 1 n, Λ d * (if r ≤ n / d then (1 : ℝ) else 0) = Chebyshev.psi ((n / r : ℕ) : ℝ) := by
  rw [psi_nat_eq_Icc]
  have h1 : ∑ d ∈ Icc 1 n, Λ d * (if r ≤ n / d then (1 : ℝ) else 0) =
      ∑ d ∈ (Icc 1 n).filter (fun d => r ≤ n / d), Λ d := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> ring
  rw [h1]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hd1, _⟩, hle⟩
    refine ⟨hd1, (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr ?_⟩
    have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hle
    linarith
  · rintro ⟨hd1, hle⟩
    have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mp hle
    refine ⟨⟨hd1, by nlinarith⟩, (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by linarith)⟩

private theorem S_eq_sum_E (n : ℕ) :
    S n = ∑ d ∈ Icc 1 n, Λ d * (E (n / d) : ℝ) := by
  have hsub (k : ℕ) (hk : 1 ≤ k) :
      T (n / k) = ∑ d ∈ Icc 1 n, Λ d * ((n / d / k : ℕ) : ℝ) := by
    rw [T_eq_sum_vonMangoldt]
    have hsub' : Icc 1 (n / k) ⊆ Icc 1 n := Icc_subset_Icc_right (Nat.div_le_self n k)
    rw [← Finset.sum_subset hsub']
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm k d]
    · intro d hd hnot
      simp only [mem_Icc] at hd hnot
      have hlt : n / k < d := by omega
      have h0 : n / d / k = 0 := by
        rw [Nat.div_div_eq_div_mul, Nat.div_eq_of_lt]
        have := Nat.lt_mul_of_div_lt hlt (by omega : 0 < k)
        linarith [mul_comm d k]
      simp [h0]
  unfold S
  rw [T_eq_sum_vonMangoldt, hsub 2 (by decide), hsub 3 (by decide), hsub 5 (by decide),
    hsub 6 (by decide), hsub 7 (by decide), hsub 10 (by decide), hsub 11 (by decide),
    hsub 2310 (by decide)]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold E Epos Eneg
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Nat.cast_add]
  ring

private theorem psi_sub_le_S (n : ℕ) :
    Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n / 15 : ℕ) : ℝ) - Chebyshev.psi ((n / 616 : ℕ) : ℝ) ≤ S n := by
  rw [S_eq_sum_E]
  have h1 := sum_indicator_psi n 1 (by decide)
  have h15 := sum_indicator_psi n 15 (by decide)
  have h616 := sum_indicator_psi n 616 (by decide)
  rw [Nat.div_one] at h1
  rw [← h1, ← h15, ← h616, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  have hL : 0 ≤ Λ d := vonMangoldt_nonneg
  have hE := E_lower (n / d)
  nlinarith

private theorem g_comb_eq (n : ℕ) (hn : 1 ≤ n) :
    g (n : ℝ) - g ((n : ℝ) / 2) - g ((n : ℝ) / 3) - g ((n : ℝ) / 5) + g ((n : ℝ) / 6)
      - g ((n : ℝ) / 7) + g ((n : ℝ) / 10) - g ((n : ℝ) / 11) + g ((n : ℝ) / 2310) =
    (n : ℝ) * ((538 * Real.log 2 + 384 * Real.log 3 + 230 * Real.log 5 +
      329 * Real.log 7 + 209 * Real.log 11) / 2310) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hl6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hl10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hl2310 : Real.log (2310 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 + Real.log 11 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  unfold g
  rw [Real.log_div hn0 (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (3 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (5 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (6 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (7 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (10 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (11 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (2310 : ℝ) ≠ 0),
    hl6, hl10, hl2310]
  ring

private theorem A_lt :
    (538 * Real.log 2 + 384 * Real.log 3 + 230 * Real.log 5 +
      329 * Real.log 7 + 209 * Real.log 11) / 2310 < 9985 / 10000 := by
  linarith [log_two_lt, log_three_lt, log_five_lt, log_seven_lt, log_eleven_lt]

private theorem S_upper (n : ℕ) (hn : 1 ≤ n) :
    S n ≤ (9985 / 10000 : ℝ) * n + 9 * Real.log ((n : ℝ) + 2) + 4 := by
  have h1 := T_div_upper n 1 (by decide)
  have h2 := T_div_lower n 2 (by decide)
  have h3 := T_div_lower n 3 (by decide)
  have h5 := T_div_lower n 5 (by decide)
  have h6 := T_div_upper n 6 (by decide)
  have h7 := T_div_lower n 7 (by decide)
  have h10 := T_div_upper n 10 (by decide)
  have h11 := T_div_lower n 11 (by decide)
  have h2310 := T_div_upper n 2310 (by decide)
  simp only [Nat.div_one, Nat.cast_one, div_one] at h1
  have hg := g_comb_eq n hn
  have hA := A_lt
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold S
  nlinarith

private theorem hasDerivAt_two_sqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => 2 * Real.sqrt s) ((Real.sqrt t)⁻¹) t := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ ((1 : ℝ) / 2)) ((1 / 2 : ℝ) * t ^ ((1 : ℝ) / 2 - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h2 : (fun s : ℝ => 2 * Real.sqrt s) = (fun s : ℝ => 2 * (s ^ ((1 : ℝ) / 2))) := by
    funext s; rw [Real.sqrt_eq_rpow]
  rw [h2]
  exact (h1.const_mul 2).congr_deriv (by
    rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    ring)

private theorem log_add_two_le_two_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log (x + 2) ≤ 2 * Real.sqrt x - 9 / 10 := by
  let f : ℝ → ℝ := fun t => 2 * Real.sqrt t - Real.log (t + 2)
  have hf1 : (9 / 10 : ℝ) ≤ f 1 := by
    simp only [f, Real.sqrt_one, mul_one]
    have : (1 : ℝ) + 2 = 3 := by norm_num
    rw [this]
    linarith [log_three_lt]
  have hmono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro t ht
      have ht1 : 1 ≤ t := ht
      have h2 : t + 2 ≠ 0 := by linarith
      exact (((continuousAt_const.mul (Real.continuous_sqrt.continuousAt)).sub
        (ContinuousAt.log (continuousAt_id.add continuousAt_const) h2)).continuousWithinAt)
    · intro t ht
      rw [interior_Ici] at ht
      have ht1 : 1 < t := ht
      have ht_pos : 0 < t := by linarith
      have h2 : t + 2 ≠ 0 := by linarith
      exact ((hasDerivAt_two_sqrt ht_pos).sub
        (((hasDerivAt_id t).add_const (2 : ℝ)).log h2)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht1 : 1 < t := ht
      have ht_pos : 0 < t := by linarith
      have h2_pos : 0 < t + 2 := by linarith
      have hd : HasDerivAt f ((Real.sqrt t)⁻¹ - (t + 2)⁻¹) t := by
        have hd2 : HasDerivAt (fun s => Real.log (s + 2)) ((t + 2)⁻¹) t := by
          simpa using ((hasDerivAt_id t).add_const (2 : ℝ)).log h2_pos.ne'
        exact (hasDerivAt_two_sqrt ht_pos).sub hd2
      rw [hd.deriv, sub_nonneg, inv_le_inv₀ h2_pos (Real.sqrt_pos.mpr ht_pos)]
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
      nlinarith [sq_nonneg (Real.sqrt t - 1)]
  have := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp [f] at this
  linarith

-- ============================================================
-- Part 4: Strong induction for psi(n) <= 1.072 * n + 26 * sqrt(n)
-- ============================================================

theorem psi_nat_upper (n : ℕ) :
    Chebyshev.psi (n : ℝ) ≤ (1072 / 1000 : ℝ) * n + 26 * Real.sqrt n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Chebyshev.psi]
    · have h15 : Chebyshev.psi ((n / 15 : ℕ) : ℝ) ≤ (1072 / 1000 : ℝ) * (n / 15 : ℕ) + 26 * Real.sqrt (n / 15 : ℕ) :=
        ih (n / 15) (Nat.div_lt_self hn (by decide))
      have h616 : Chebyshev.psi ((n / 616 : ℕ) : ℝ) ≤ (1072 / 1000 : ℝ) * (n / 616 : ℕ) + 26 * Real.sqrt (n / 616 : ℕ) :=
        ih (n / 616) (Nat.div_lt_self hn (by decide))
      have hd15 : ((n / 15 : ℕ) : ℝ) ≤ (n : ℝ) / 15 := Nat.cast_div_le
      have hd616 : ((n / 616 : ℕ) : ℝ) ≤ (n : ℝ) / 616 := Nat.cast_div_le
      have hsq15 : Real.sqrt (n / 15 : ℕ) ≤ (26 / 100 : ℝ) * Real.sqrt n := by
        calc Real.sqrt (n / 15 : ℕ) ≤ Real.sqrt ((n : ℝ) / 15) := Real.sqrt_le_sqrt hd15
          _ = Real.sqrt n / Real.sqrt 15 := Real.sqrt_div (Nat.cast_nonneg n) 15
          _ ≤ (26 / 100 : ℝ) * Real.sqrt n := by
            rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
            have h15_gt : (100 / 26 : ℝ) ≤ Real.sqrt 15 := by
              rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
            nlinarith [Real.sqrt_nonneg n]
      have hsq616 : Real.sqrt (n / 616 : ℕ) ≤ (41 / 1000 : ℝ) * Real.sqrt n := by
        calc Real.sqrt (n / 616 : ℕ) ≤ Real.sqrt ((n : ℝ) / 616) := Real.sqrt_le_sqrt hd616
          _ = Real.sqrt n / Real.sqrt 616 := Real.sqrt_div (Nat.cast_nonneg n) 616
          _ ≤ (41 / 1000 : ℝ) * Real.sqrt n := by
            rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
            have h616_gt : (1000 / 41 : ℝ) ≤ Real.sqrt 616 := by
              rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
            nlinarith [Real.sqrt_nonneg n]
      have hlog := log_add_two_le_two_sqrt (x := (n : ℝ)) (by exact_mod_cast hn)
      have hSl := psi_sub_le_S n
      have hSu := S_upper n hn
      have hsq_ge : (1 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]; exact_mod_cast hn
      nlinarith

theorem theta_upper {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.theta x ≤ (1072 / 1000 : ℝ) * x + 26 * Real.sqrt x := by
  calc Chebyshev.theta x ≤ Chebyshev.psi x := Chebyshev.theta_le_psi x
    _ = Chebyshev.psi (⌊x⌋₊ : ℝ) := Chebyshev.psi_eq_psi_coe_floor x
    _ ≤ (1072 / 1000 : ℝ) * (⌊x⌋₊ : ℝ) + 26 * Real.sqrt (⌊x⌋₊ : ℝ) := psi_nat_upper ⌊x⌋₊
    _ ≤ (1072 / 1000 : ℝ) * x + 26 * Real.sqrt x := by
      have hf : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
      have hsq : Real.sqrt (⌊x⌋₊ : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hf
      linarith

-- ============================================================
-- Part 5: Summation by parts -> explicit pi(x) bound for x >= 540
-- ============================================================

private noncomputable def F_antideriv (t : ℝ) : ℝ :=
  t * ((Real.log t)⁻¹ ^ 2 + 2 * (Real.log t)⁻¹ ^ 3 + 6 * (Real.log t)⁻¹ ^ 4 + 120 * (Real.log t)⁻¹ ^ 5)

private theorem hasDerivAt_F {t : ℝ} (ht : 540 ≤ t) :
    HasDerivAt F_antideriv
      ((Real.log t)⁻¹ ^ 2 + (96 * Real.log t - 600) * (Real.log t)⁻¹ ^ 6) t := by
  have ht_pos : 0 < t := by linarith
  have hl_gt : (25 : ℝ) / 4 < Real.log t :=
    lt_of_lt_of_le log_540_gt (Real.log_le_log (by norm_num) ht)
  have hl_ne : Real.log t ≠ 0 := by linarith
  have hd_inv : HasDerivAt (fun s => (Real.log s)⁻¹) (-(t * (Real.log t) ^ 2)⁻¹) t :=
    ((Real.hasDerivAt_log ht_pos.ne').inv hl_ne).congr_deriv (by rw [div_eq_mul_inv, mul_inv, neg_mul])
  have hd_pow (k : ℕ) : HasDerivAt (fun s => (Real.log s)⁻¹ ^ k)
      ((k : ℝ) * (Real.log t)⁻¹ ^ (k - 1) * (-(t * (Real.log t) ^ 2)⁻¹)) t := by
    exact hd_inv.pow k
  have hd_sum : HasDerivAt
      (fun s => (Real.log s)⁻¹ ^ 2 + 2 * (Real.log s)⁻¹ ^ 3 + 6 * (Real.log s)⁻¹ ^ 4 + 120 * (Real.log s)⁻¹ ^ 5)
      (((2 : ℝ) * (Real.log t)⁻¹ ^ 1 * (-(t * (Real.log t) ^ 2)⁻¹)) +
       2 * ((3 : ℝ) * (Real.log t)⁻¹ ^ 2 * (-(t * (Real.log t) ^ 2)⁻¹)) +
       6 * ((4 : ℝ) * (Real.log t)⁻¹ ^ 3 * (-(t * (Real.log t) ^ 2)⁻¹)) +
       120 * ((5 : ℝ) * (Real.log t)⁻¹ ^ 4 * (-(t * (Real.log t) ^ 2)⁻¹))) t := by
    exact (((hd_pow 2).add ((hd_pow 3).const_mul 2)).add ((hd_pow 4).const_mul 6)).add ((hd_pow 5).const_mul 120)
  have hd_mul := (hasDerivAt_id t).mul hd_sum
  exact hd_mul.congr_deriv (by
    dsimp only [id]
    have ht_ne : t ≠ 0 := ht_pos.ne'
    field_simp [ht_ne, hl_ne]
    ring)

theorem pi_real_upper {x : ℝ} (hx : 540 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      (1072 / 1000 : ℝ) * x * ((Real.log x)⁻¹ + (Real.log x)⁻¹ ^ 2 + 2 * (Real.log x)⁻¹ ^ 3 +
        6 * (Real.log x)⁻¹ ^ 4 + 120 * (Real.log x)⁻¹ ^ 5) +
      (26 / Real.log x + 2) * Real.sqrt x + 540 := by
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have h540 : (2 : ℝ) ≤ 540 := by norm_num
  have hpi_x := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2
  have hpi_a := Chebyshev.primeCounting_eq_theta_div_log_add_integral h540
  have hint_2a : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2)) MeasureTheory.volume 2 540 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h540]
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq 540
  have hint_ax : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2)) MeasureTheory.volume 540 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set (Set.Icc_subset_Icc_left h540)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_2a hint_ax
  have htheta_a_nonneg : 0 ≤ Chebyshev.theta 540 / Real.log 540 :=
    div_nonneg (Chebyshev.theta_nonneg 540) (Real.log_nonneg (by norm_num))
  have hfl540 : ⌊(540 : ℝ)⌋₊ = 540 := by norm_num
  rw [hfl540] at hpi_a
  have hpi_540 : (Nat.primeCounting 540 : ℝ) ≤ 540 := by
    have hc : Nat.primeCounting 540 ≤ 540 := by
      unfold Nat.primeCounting Nat.primeCounting'
      have : Nat.count Nat.Prime 541 ≤ (Finset.Icc 1 540).card := by
        rw [Nat.count_eq_card_filter_range]
        refine Finset.card_le_card fun p hp => ?_
        simp only [mem_filter, mem_range, mem_Icc] at hp ⊢
        exact ⟨hp.2.one_le, by omega⟩
      simpa using this
    exact_mod_cast hc
  let G : ℝ → ℝ := fun t => (1072 / 1000 : ℝ) * F_antideriv t + 2 * Real.sqrt t
  let g' : ℝ → ℝ := fun t =>
    (1072 / 1000 : ℝ) * ((Real.log t)⁻¹ ^ 2 + (96 * Real.log t - 600) * (Real.log t)⁻¹ ^ 6) + (Real.sqrt t)⁻¹
  have hderivG : ∀ t ∈ Set.uIcc 540 x, HasDerivAt G (g' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    exact ((hasDerivAt_F ht.1).const_mul (1072 / 1000 : ℝ)).add (hasDerivAt_two_sqrt ht_pos)
  have hcont_g' : ContinuousOn g' (Set.uIcc 540 x) := by
    rw [Set.uIcc_of_le hx]
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hl_gt : (25 : ℝ) / 4 < Real.log t :=
      lt_of_lt_of_le log_540_gt (Real.log_le_log (by norm_num) ht.1)
    have hl_ne : Real.log t ≠ 0 := by linarith
    have hsq_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    have hc_log : ContinuousAt Real.log t := Real.continuousAt_log ht_pos.ne'
    have hc_inv : ContinuousAt (fun s => (Real.log s)⁻¹) t := hc_log.inv₀ hl_ne
    exact ((((hc_inv.pow 2).add (((continuousAt_const.mul hc_log).sub continuousAt_const).mul
      (hc_inv.pow 6))).const_mul (1072 / 1000 : ℝ)).add
      (Real.continuous_sqrt.continuousAt.inv₀ hsq_ne)).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivG (hcont_g'.intervalIntegrable)
  have hmono_int : ∫ t in (540 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
      ∫ t in (540 : ℝ)..x, g' t := by
    apply intervalIntegral.integral_mono_on hx hint_ax (hcont_g'.intervalIntegrable)
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hl_gt : (25 : ℝ) / 4 < Real.log t :=
      lt_of_lt_of_le log_540_gt (Real.log_le_log (by norm_num) ht.1)
    have hl_pos : 0 < Real.log t := by linarith
    have hth := theta_upper ht_pos.le
    have hdiv : Chebyshev.theta t / (t * Real.log t ^ 2) ≤
        (1072 / 1000 : ℝ) * (Real.log t)⁻¹ ^ 2 + 26 / (Real.sqrt t * Real.log t ^ 2) := by
      have h1 : Chebyshev.theta t / (t * Real.log t ^ 2) ≤
          ((1072 / 1000 : ℝ) * t + 26 * Real.sqrt t) / (t * Real.log t ^ 2) :=
        div_le_div_of_nonneg_right hth (by positivity)
      have h2 : ((1072 / 1000 : ℝ) * t + 26 * Real.sqrt t) / (t * Real.log t ^ 2) =
          (1072 / 1000 : ℝ) * (Real.log t)⁻¹ ^ 2 + 26 / (Real.sqrt t * Real.log t ^ 2) := by
        have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
        have hsq_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
        field_simp
        nlinarith
      linarith
    have h96 : 0 ≤ (96 * Real.log t - 600) * (Real.log t)⁻¹ ^ 6 :=
      mul_nonneg (by linarith) (by positivity)
    have h26 : 26 / (Real.sqrt t * Real.log t ^ 2) ≤ (Real.sqrt t)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have : (Real.sqrt t)⁻¹ * (Real.sqrt t * Real.log t ^ 2) = Real.log t ^ 2 := by
        have hsq_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
        field_simp
      rw [this]
      nlinarith
    dsimp [g']
    linarith
  have hG540_nonneg : 0 ≤ G 540 := by
    dsimp [G, F_antideriv]
    have hl_pos : 0 < Real.log 540 := by linarith [log_540_gt]
    positivity
  have hth_x := theta_upper (by linarith : (0 : ℝ) ≤ x)
  have hlx_pos : 0 < Real.log x := lt_of_lt_of_le (by linarith [log_540_gt]) (Real.log_le_log (by norm_num) hx)
  have hth_div : Chebyshev.theta x / Real.log x ≤
      (1072 / 1000 : ℝ) * x * (Real.log x)⁻¹ + 26 / Real.log x * Real.sqrt x := by
    have := div_le_div_of_nonneg_right hth_x hlx_pos.le
    calc Chebyshev.theta x / Real.log x ≤ ((1072 / 1000 : ℝ) * x + 26 * Real.sqrt x) / Real.log x := this
      _ = (1072 / 1000 : ℝ) * x * (Real.log x)⁻¹ + 26 / Real.log x * Real.sqrt x := by ring
  have hint_2a_le : ∫ t in (2 : ℝ)..540, Chebyshev.theta t / (t * Real.log t ^ 2) ≤ 540 := by
    linarith [hpi_a, htheta_a_nonneg, hpi_540]
  have hint_ax_le : ∫ t in (540 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) ≤ G x := by
    linarith [hmono_int, hFTC, hG540_nonneg]
  have hGx : G x = (1072 / 1000 : ℝ) * (x * ((Real.log x)⁻¹ ^ 2 + 2 * (Real.log x)⁻¹ ^ 3 +
      6 * (Real.log x)⁻¹ ^ 4 + 120 * (Real.log x)⁻¹ ^ 5)) + 2 * Real.sqrt x := rfl
  have hdist :
      (1072 / 1000 : ℝ) * x * (Real.log x)⁻¹ +
        (1072 / 1000 : ℝ) * (x * ((Real.log x)⁻¹ ^ 2 + 2 * (Real.log x)⁻¹ ^ 3 +
          6 * (Real.log x)⁻¹ ^ 4 + 120 * (Real.log x)⁻¹ ^ 5)) +
        (26 / Real.log x * Real.sqrt x + 2 * Real.sqrt x) =
      (1072 / 1000 : ℝ) * x * ((Real.log x)⁻¹ + (Real.log x)⁻¹ ^ 2 + 2 * (Real.log x)⁻¹ ^ 3 +
        6 * (Real.log x)⁻¹ ^ 4 + 120 * (Real.log x)⁻¹ ^ 5) +
      (26 / Real.log x + 2) * Real.sqrt x := by ring
  linarith [hpi_x, hsplit, hint_2a_le, hint_ax_le, hGx, hth_div, hdist]

-- ============================================================
-- Part 6: Pure-Nat computable upper bound chebUB (1-step AM-GM sqrt!)
-- ============================================================

def logLowerNat (x : ℕ) : ℕ :=
  let m := Nat.log2 x
  let r := Nat.shiftRight x (m - 6)
  69314 * m + (200000 * (r - 64)) / (r + 64)

def ceilDiv (a b : ℕ) : ℕ := (a + (b - 1)) / b

def sqrtUpperNat (x : ℕ) : ℕ :=
  let s := 2 ^ (Nat.log2 x / 2)
  (s + x / s + 1) / 2 + 1

def chebUB (x : ℕ) : ℕ :=
  if Nat.blt x 540 then x else
  let L := logLowerNat x
  let S : ℕ := 100000
  let L2 := L * L
  let L3 := L2 * L
  let L4 := L3 * L
  let L5 := L4 * L
  let S2 := S * S
  let S3 := S2 * S
  let S4 := S3 * S
  let S5 := S4 * S
  let t1 := ceilDiv (1072 * S * x) (1000 * L)
  let t2 := ceilDiv (1072 * S2 * x) (1000 * L2)
  let t3 := ceilDiv (2144 * S3 * x) (1000 * L3)
  let t4 := ceilDiv (6432 * S4 * x) (1000 * L4)
  let t5 := ceilDiv (128640 * S5 * x) (1000 * L5)
  let sq := sqrtUpperNat x
  let ts := ceilDiv (26 * S * sq) L + 2 * sq
  t1 + t2 + t3 + t4 + t5 + ts + 540

private theorem logLowerNat_spec {x : ℕ} (hx : 540 ≤ x) :
    (0 : ℝ) < (logLowerNat x : ℝ) / 100000 ∧ (logLowerNat x : ℝ) / 100000 ≤ Real.log x := by
  set m := Nat.log2 x with hm_def
  have hm9 : 9 ≤ m := by
    have h1 : 2 ^ 9 ≤ x := by omega
    exact (Nat.le_log2 (by omega)).mpr h1
  set r := Nat.shiftRight x (m - 6) with hr_def
  have hpow_le : 2 ^ m ≤ x := (Nat.le_log2 (by omega)).mp le_rfl
  have hr_eq : r = x / 2 ^ (m - 6) := Nat.shiftRight_eq_div_pow x (m - 6)
  have hr_lo : 64 ≤ r := by
    rw [hr_eq, Nat.le_div_iff_mul_le (by positivity)]
    have : 64 * 2 ^ (m - 6) = 2 ^ m := by
      rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_add, show 6 + (m - 6) = m by omega]
    omega
  have hr_mul : r * 2 ^ (m - 6) ≤ x := by
    rw [hr_eq]; exact Nat.div_mul_le_self x _
  have hpos : 0 < logLowerNat x := by
    unfold logLowerNat; dsimp only; rw [← hm_def]
    exact Nat.add_pos_left (by omega) _
  constructor
  · exact div_pos (by exact_mod_cast hpos) (by norm_num)
  · have hx_ge : (2 : ℝ) ^ m * (1 + ((r - 64 : ℕ) : ℝ) / 64) ≤ (x : ℝ) := by
      have h1 : (r : ℝ) * (2 : ℝ) ^ (m - 6) ≤ (x : ℝ) := by exact_mod_cast hr_mul
      have h2 : (2 : ℝ) ^ m = (64 : ℝ) * (2 : ℝ) ^ (m - 6) := by
        rw [show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_add, show 6 + (m - 6) = m by omega]
      have h3 : ((r - 64 : ℕ) : ℝ) = (r : ℝ) - 64 := Nat.cast_sub hr_lo
      rw [h2, h3]
      nlinarith
    have hlog_ge : Real.log ((2 : ℝ) ^ m * (1 + ((r - 64 : ℕ) : ℝ) / 64)) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by positivity) hx_ge
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_ge
    have hu : 2 * (((r - 64 : ℕ) : ℝ) / 64) / (2 + ((r - 64 : ℕ) : ℝ) / 64) ≤
        Real.log (1 + ((r - 64 : ℕ) : ℝ) / 64) :=
      two_mul_div_le_log_one_add (by positivity)
    have hfrac : 2 * (((r - 64 : ℕ) : ℝ) / 64) / (2 + ((r - 64 : ℕ) : ℝ) / 64) =
        (2 * ((r - 64 : ℕ) : ℝ)) / ((r : ℝ) + 64) := by
      have h3 : ((r - 64 : ℕ) : ℝ) = (r : ℝ) - 64 := Nat.cast_sub hr_lo
      have hrp : (0 : ℝ) < (r : ℝ) + 64 := by positivity
      have hd1 : (2 : ℝ) + ((r - 64 : ℕ) : ℝ) / 64 ≠ 0 := by positivity
      rw [div_eq_div_iff hd1 hrp.ne', h3]
      ring
    rw [hfrac] at hu
    have hdiv_le : ((200000 * (r - 64) / (r + 64) : ℕ) : ℝ) / 100000 ≤
        (2 * ((r - 64 : ℕ) : ℝ)) / ((r : ℝ) + 64) := by
      have h1 : ((200000 * (r - 64) / (r + 64) : ℕ) : ℝ) ≤
          ((200000 * (r - 64) : ℕ) : ℝ) / ((r + 64 : ℕ) : ℝ) := Nat.cast_div_le
      push_cast at h1
      have h2 : (200000 * ((r - 64 : ℕ) : ℝ) / ((r : ℝ) + 64)) / 100000 =
          2 * ((r - 64 : ℕ) : ℝ) / ((r : ℝ) + 64) := by ring
      linarith
    have hm_log : ((69314 * m : ℕ) : ℝ) / 100000 ≤ (m : ℝ) * Real.log 2 := by
      push_cast
      have := log_two_gt
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hlogLower_eq : (logLowerNat x : ℝ) / 100000 =
        ((69314 * m : ℕ) : ℝ) / 100000 + ((200000 * (r - 64) / (r + 64) : ℕ) : ℝ) / 100000 := by
      unfold logLowerNat
      dsimp only
      rw [← hm_def, ← hr_def]
      push_cast
      ring
    linarith

private theorem sqrt_le_sqrtUpperNat (x : ℕ) : Real.sqrt x ≤ (sqrtUpperNat x : ℝ) := by
  unfold sqrtUpperNat
  set s := 2 ^ (Nat.log2 x / 2)
  have hs_pos : 0 < s := by positivity
  have hs_rpos : (0 : ℝ) < s := by exact_mod_cast hs_pos
  have ham : 2 * (s : ℝ) * Real.sqrt x ≤ (s : ℝ) ^ 2 + (x : ℝ) := by
    have hsq := Real.sq_sqrt (Nat.cast_nonneg x)
    nlinarith [sq_nonneg ((s : ℝ) - Real.sqrt x)]
  have hdiv : (x : ℝ) < ((x / s : ℕ) + 1 : ℝ) * (s : ℝ) := by
    have hmod := Nat.div_add_mod x s
    have hlt := Nat.mod_lt x hs_pos
    have : x < (x / s + 1) * s := by nlinarith
    have hcast : (x : ℝ) < ((x / s + 1 : ℕ) : ℝ) * (s : ℝ) := by exact_mod_cast this
    push_cast at hcast; linarith
  have hnat : s + x / s + 1 ≤ 2 * ((s + x / s + 1) / 2 + 1) := by omega
  have hnat_r : (s : ℝ) + ((x / s : ℕ) : ℝ) + 1 ≤ 2 * (((s + x / s + 1) / 2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  nlinarith

private theorem div_le_ceilDiv {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb_pos]
  unfold ceilDiv
  have h1 : a ≤ ((a + (b - 1)) / b) * b := by
    have hmod : b * ((a + (b - 1)) / b) + (a + (b - 1)) % b = a + (b - 1) := Nat.div_add_mod _ _
    have hlt : (a + (b - 1)) % b < b := Nat.mod_lt _ hb
    have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel hb
    nlinarith
  exact_mod_cast h1

theorem primeCounting_le_chebUB (x : ℕ) : Nat.primeCounting x ≤ chebUB x := by
  unfold chebUB
  by_cases hx : x < 540
  · rw [Nat.blt_eq.mpr hx, if_pos rfl]
    unfold Nat.primeCounting Nat.primeCounting'
    have : Nat.count Nat.Prime (x + 1) ≤ (Finset.Icc 1 x).card := by
      rw [Nat.count_eq_card_filter_range]
      refine Finset.card_le_card fun p hp => ?_
      simp only [mem_filter, mem_range, mem_Icc] at hp ⊢
      exact ⟨hp.2.one_le, by omega⟩
    simpa using this
  · rw [Bool.eq_false_iff.mpr (fun h => hx (Nat.blt_eq.mp h)), if_neg (by decide)]
    have hx540 : (540 : ℝ) ≤ x := by exact_mod_cast (show 540 ≤ x by omega)
    have hpi := pi_real_upper hx540
    rw [Nat.floor_natCast] at hpi
    obtain ⟨hL_pos, hL_le⟩ := logLowerNat_spec (show 540 ≤ x by omega)
    set L := logLowerNat x with hL_def
    have hL_nat_pos : 0 < L := by
      have : (0 : ℝ) < L := by linarith
      exact_mod_cast this
    have hinv : (Real.log x)⁻¹ ≤ ((L : ℝ) / 100000)⁻¹ :=
      inv_anti₀ hL_pos hL_le
    have hinv_eq : ((L : ℝ) / 100000)⁻¹ = (100000 : ℝ) / L := by ring
    rw [hinv_eq] at hinv
    have hinv_nonneg : 0 ≤ (Real.log x)⁻¹ := inv_nonneg.mpr (by linarith)
    have hp2 : (Real.log x)⁻¹ ^ 2 ≤ ((100000 : ℝ) / L) ^ 2 := pow_le_pow_left₀ hinv_nonneg hinv 2
    have hp3 : (Real.log x)⁻¹ ^ 3 ≤ ((100000 : ℝ) / L) ^ 3 := pow_le_pow_left₀ hinv_nonneg hinv 3
    have hp4 : (Real.log x)⁻¹ ^ 4 ≤ ((100000 : ℝ) / L) ^ 4 := pow_le_pow_left₀ hinv_nonneg hinv 4
    have hp5 : (Real.log x)⁻¹ ^ 5 ≤ ((100000 : ℝ) / L) ^ 5 := pow_le_pow_left₀ hinv_nonneg hinv 5
    have hsq_le : Real.sqrt x ≤ (sqrtUpperNat x : ℝ) := sqrt_le_sqrtUpperNat x
    have h1 : (1072 / 1000 : ℝ) * x * ((100000 : ℝ) / L) ≤ (ceilDiv (1072 * 100000 * x) (1000 * L) : ℝ) := by
      have := div_le_ceilDiv (a := 1072 * 100000 * x) (b := 1000 * L) (by positivity)
      push_cast at this; linarith [show (1072 / 1000 : ℝ) * x * ((100000 : ℝ) / L) = (1072 * 100000 * (x : ℝ)) / (1000 * (L : ℝ)) by ring]
    have h2 : (1072 / 1000 : ℝ) * x * ((100000 : ℝ) / L) ^ 2 ≤
        (ceilDiv (1072 * (100000 * 100000) * x) (1000 * (L * L)) : ℝ) := by
      have := div_le_ceilDiv (a := 1072 * (100000 * 100000) * x) (b := 1000 * (L * L)) (by positivity)
      push_cast at this; linarith [show (1072 / 1000 : ℝ) * x * ((100000 : ℝ) / L) ^ 2 = (1072 * (100000 * 100000) * (x : ℝ)) / (1000 * ((L : ℝ) * L)) by ring]
    have h3 : (1072 / 1000 : ℝ) * x * (2 * ((100000 : ℝ) / L) ^ 3) ≤
        (ceilDiv (2144 * (100000 * 100000 * 100000) * x) (1000 * (L * L * L)) : ℝ) := by
      have := div_le_ceilDiv (a := 2144 * (100000 * 100000 * 100000) * x) (b := 1000 * (L * L * L)) (by positivity)
      push_cast at this; linarith [show (1072 / 1000 : ℝ) * x * (2 * ((100000 : ℝ) / L) ^ 3) = (2144 * (100000 * 100000 * 100000) * (x : ℝ)) / (1000 * ((L : ℝ) * L * L)) by ring]
    have h4 : (1072 / 1000 : ℝ) * x * (6 * ((100000 : ℝ) / L) ^ 4) ≤
        (ceilDiv (6432 * (100000 * 100000 * 100000 * 100000) * x) (1000 * (L * L * L * L)) : ℝ) := by
      have := div_le_ceilDiv (a := 6432 * (100000 * 100000 * 100000 * 100000) * x) (b := 1000 * (L * L * L * L)) (by positivity)
      push_cast at this; linarith [show (1072 / 1000 : ℝ) * x * (6 * ((100000 : ℝ) / L) ^ 4) = (6432 * (100000 * 100000 * 100000 * 100000) * (x : ℝ)) / (1000 * ((L : ℝ) * L * L * L)) by ring]
    have h5 : (1072 / 1000 : ℝ) * x * (120 * ((100000 : ℝ) / L) ^ 5) ≤
        (ceilDiv (128640 * (100000 * 100000 * 100000 * 100000 * 100000) * x) (1000 * (L * L * L * L * L)) : ℝ) := by
      have := div_le_ceilDiv (a := 128640 * (100000 * 100000 * 100000 * 100000 * 100000) * x) (b := 1000 * (L * L * L * L * L)) (by positivity)
      push_cast at this; linarith [show (1072 / 1000 : ℝ) * x * (120 * ((100000 : ℝ) / L) ^ 5) = (128640 * (100000 * 100000 * 100000 * 100000 * 100000) * (x : ℝ)) / (1000 * ((L : ℝ) * L * L * L * L)) by ring]
    have h6 : (26 / Real.log x) * Real.sqrt x ≤ (ceilDiv (26 * 100000 * sqrtUpperNat x) L : ℝ) := by
      have ha : 26 / Real.log x ≤ 26 * ((100000 : ℝ) / L) := by
        rw [div_eq_mul_inv]; linarith
      have hb : (26 / Real.log x) * Real.sqrt x ≤ (26 * ((100000 : ℝ) / L)) * (sqrtUpperNat x : ℝ) :=
        mul_le_mul ha hsq_le (Real.sqrt_nonneg x) (by positivity)
      have hc := div_le_ceilDiv (a := 26 * 100000 * sqrtUpperNat x) (b := L) hL_nat_pos
      push_cast at hc
      linarith [show (26 * ((100000 : ℝ) / L)) * (sqrtUpperNat x : ℝ) = (26 * 100000 * (sqrtUpperNat x : ℝ)) / (L : ℝ) by ring]
    have hfin : (Nat.primeCounting x : ℝ) ≤
        ((ceilDiv (1072 * 100000 * x) (1000 * L) +
          ceilDiv (1072 * (100000 * 100000) * x) (1000 * (L * L)) +
          ceilDiv (2144 * (100000 * 100000 * 100000) * x) (1000 * (L * L * L)) +
          ceilDiv (6432 * (100000 * 100000 * 100000 * 100000) * x) (1000 * (L * L * L * L)) +
          ceilDiv (128640 * (100000 * 100000 * 100000 * 100000 * 100000) * x) (1000 * (L * L * L * L * L)) +
          (ceilDiv (26 * 100000 * sqrtUpperNat x) L + 2 * sqrtUpperNat x) + 540 : ℕ) : ℝ) := by
      push_cast
      have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      nlinarith
    exact_mod_cast hfin

-- Pure kernel-reducible min and Phase-1 iterator!
def minNat (a b : ℕ) : ℕ := if Nat.ble a b then a else b

theorem minNat_eq_min (a b : ℕ) : minNat a b = min a b := by
  unfold minNat
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, if_pos rfl, min_eq_left h]
  · rw [Bool.eq_false_iff.mpr (fun h' => h (Nat.ble_eq.mp h')), if_neg (by decide), min_eq_right (by omega)]

def chebStep (k b : ℕ) : ℕ :=
  minNat b (chebUB (k * (b + 1322164) - 20868473))

noncomputable def chebIter (k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun b => b) (fun _ ih b => ih (chebStep k b))


end ChebUB


section
open Finset
namespace H2PrefixProduct
def pack (B : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, f i * B^i
def rep (B n : ℕ) : ℕ := ∑ i ∈ range n, B^i
def pre (f : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range (i+1), f j
theorem pack_head (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pack B f (n+1) = f 0 + B * pack B (fun i => f (i+1)) n := by
  unfold pack
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, mul_one, pow_succ]
  simp only [mul_left_comm, mul_comm, mul_assoc, add_comm]
theorem pre_head (f : ℕ → ℕ) (i : ℕ) :
    pre f (i+1) = f 0 + pre (fun j => f (j+1)) i := by
  unfold pre
  rw [sum_range_succ']
  exact add_comm _ _
theorem pack_prefix_head (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pack B (pre f) (n+1) =
      f 0 * rep B (n+1) + B * pack B (pre (fun j => f (j+1))) n := by
  rw [pack_head]
  simp only [pre_head, pack, add_mul, sum_add_distrib, ← mul_sum, rep]
  rw [sum_range_succ' (f := fun i => B^i)]
  simp only [pow_succ, ← sum_mul, pow_zero, pre, Nat.zero_add, sum_range_one]
  ring
theorem prefix_product (B : ℕ) (n : ℕ) (f : ℕ → ℕ) :
    pack B f n * rep B n ≡ pack B (pre f) n [MOD B^n] := by
  induction n generalizing f with
  | zero => simp [pack, rep, Nat.ModEq]
  | succ n ih =>
    rw [pack_prefix_head, pack_head, add_mul]
    apply Nat.ModEq.add_left
    rw [mul_assoc]
    have h := (ih (fun i => f (i+1))).mul_left' B
    rw [← pow_succ'] at h
    apply Nat.ModEq.trans _ h
    rw [rep, sum_range_succ, mul_add, mul_add]
    apply Nat.ModEq.symm
    rw [show B * (pack B (fun i => f (i+1)) n * B^n) =
        pack B (fun i => f (i+1)) n * B^(n+1) by ring]
    simp [Nat.ModEq, rep]
theorem pack_digits (B t n : ℕ) :
    pack B (fun i => t / B^i % B) n = t % B^n := by
  induction n with
  | zero => simp [pack, Nat.mod_one]
  | succ n ih =>
    rw [pack, sum_range_succ, ← pack, ih, pow_succ, Nat.mod_mul]
    ac_rfl
theorem field_of_pack {B n : ℕ} (hB : 0 < B) (f : ℕ → ℕ) (hf : ∀ i < n, f i < B)
    (i : ℕ) (hi : i < n) : pack B f n / B^i % B = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [pack_head]
    have h0 := hf 0 (by omega)
    cases i with
    | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt h0, zero_add]
      exact ih _ (fun j hj => hf (j+1) (by omega)) i (by omega)
theorem rep_eq {B : ℕ} (hB : 1 < B) (n : ℕ) : rep B n = (B^n-1)/(B-1) := by
  unfold rep
  rw [← geom_sum_mul_of_one_le hB.le n, Nat.mul_div_cancel _ (by omega)]
theorem prefix_field {B t n i : ℕ} (hB : 1 < B) (hi : i < n)
    (f : ℕ → ℕ) (hd : ∀ j < n, t / B^j % B = f j) (hb : ∀ j < n, pre f j < B) :
    (t * ((B^n-1)/(B-1))) / B^i % B = pre f i := by
  have he : pack B f n = t % B^n := by
    rw [← pack_digits]
    apply sum_congr rfl
    intro j hj
    exact congrArg (fun a => a * B^j) (hd j (mem_range.mp hj)).symm
  have ht : t ≡ pack B f n [MOD B^n] := he ▸ (Nat.mod_modEq _ _).symm
  have h := ((ht.mul_right (rep B n)).trans (prefix_product B n f)).of_dvd
    (pow_dvd_pow B (show i+1 ≤ n by omega))
  unfold Nat.ModEq at h
  rw [pow_succ] at h
  rw [← rep_eq hB, ← Nat.mod_mul_right_div_self, h, Nat.mod_mul_right_div_self,
    field_of_pack (by omega) _ hb i hi]
end H2PrefixProduct
end

section
open Finset
namespace H2Phi
def Φ (z k : ℕ) : ℕ := ((Icc 1 z).filter (fun n => ∀ m < k, 2 ≤ m → ¬ m ∣ n)).card
theorem phi_le_two (z k : ℕ) (hk : k ≤ 2) : Φ z k = z := by
  unfold Φ
  rw [filter_true_of_mem]
  · simp
  · intro n _ m hm h2
    omega
theorem phi_succ_of_not_prime {k : ℕ} (hk : ¬ k.Prime) (z : ℕ) : Φ z (k + 1) = Φ z k := by
  unfold Φ
  congr 1
  apply filter_congr
  intro n _
  constructor
  · intro h m hm
    exact h m (by omega)
  · intro h m hm h2 hmn
    rcases (show m < k ∨ m = k by omega) with hlt | heq
    · exact h m hlt h2 hmn
    · subst heq
      have hm1 : m ≠ 1 := by omega
      have hmin := Nat.minFac_prime hm1
      have hlt : m.minFac < m := by
        rcases Nat.lt_or_ge m.minFac m with h1 | h1
        · exact h1
        · exact absurd (Nat.prime_def_minFac.mpr
            ⟨by omega, le_antisymm (Nat.minFac_le (by omega)) h1⟩) hk
      exact h m.minFac hlt hmin.two_le ((Nat.minFac_dvd m).trans hmn)
theorem phi_succ_of_prime {p : ℕ} (hp : p.Prime) (z : ℕ) :
    Φ z (p + 1) + Φ (z / p) p = Φ z p := by
  unfold Φ
  set A := (Icc 1 z).filter (fun n => ∀ m < p, 2 ≤ m → ¬ m ∣ n)
  have hsplit := card_filter_add_card_filter_not (s := A) (fun n => p ∣ n)
  have hA : ((Icc 1 z).filter (fun n => ∀ m < p + 1, 2 ≤ m → ¬ m ∣ n)) =
      A.filter (fun n => ¬ p ∣ n) := by
    ext n
    simp only [A, mem_filter, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun m hm => h2 m (by omega)⟩, h2 p (by omega) hp.two_le⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun m hm h2m => ?_⟩
      rcases (show m < p ∨ m = p by omega) with hlt | heq
      · exact h2 m hlt h2m
      · subst heq; exact h3
  have hB : ((Icc 1 (z / p)).filter (fun n => ∀ m < p, 2 ≤ m → ¬ m ∣ n)).card =
      (A.filter (fun n => p ∣ n)).card := by
    apply card_bij (fun m _ => p * m)
    · intro m hm
      simp only [A, mem_filter, mem_Icc] at hm ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hm
      refine ⟨⟨⟨by nlinarith [hp.two_le], ?_⟩, ?_⟩, dvd_mul_right _ _⟩
      · have := Nat.div_mul_le_self z p
        nlinarith [Nat.mul_le_mul_left p h2]
      · intro d hd h2d hdvd
        have hd1 : d ≠ 1 := by omega
        have hq := Nat.minFac_prime hd1
        have hqd : d.minFac ∣ p * m := (Nat.minFac_dvd d).trans hdvd
        have hle := Nat.minFac_le (show 0 < d by omega)
        rcases (Nat.Prime.dvd_mul hq).mp hqd with c | c
        · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp c
          omega
        · exact h3 d.minFac (by omega) hq.two_le c
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro n hn
      simp only [A, mem_filter, mem_Icc] at hn
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨m, rfl⟩⟩ := hn
      refine ⟨m, ?_, rfl⟩
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at h1
        · exact h
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith [mul_comm p m])
      · intro d hd h2d hdvd
        exact h3 d hd h2d (hdvd.mul_left p)
  rw [hA, hB]
  omega
theorem phi_telescope (z k0 : ℕ) : ∀ K, k0 ≤ K →
    Φ z K + ∑ p ∈ (Ico k0 K).filter Nat.Prime, Φ (z / p) p = Φ z k0 := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [← ih]
    have hIco : Ico k0 (K + 1) = insert K (Ico k0 K) := by
      ext n; simp only [mem_Ico, mem_insert]; omega
    have hnot : K ∉ Ico k0 K := by simp
    by_cases hp : K.Prime
    · rw [hIco, filter_insert, if_pos hp, sum_insert (by simp)]
      rw [← phi_succ_of_prime hp z]
      ring
    · rw [hIco, filter_insert, if_neg hp, phi_succ_of_not_prime hp]
theorem phi_easy {z k : ℕ} (hk : 2 ≤ k) (hz : z < k ^ 2) (hkz : k ≤ z + 1) :
    Φ z k + Nat.primeCounting (k - 1) = 1 + Nat.primeCounting z := by
  have hset : (Icc 1 z).filter (fun n => ∀ m < k, 2 ≤ m → ¬ m ∣ n) =
      insert 1 ((Nat.primesLE z) \ (Nat.primesLE (k - 1))) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_insert, mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hn : n = 1
      · exact Or.inl hn
      · right
        have hmf := Nat.minFac_prime hn
        have hge : k ≤ n.minFac := by
          by_contra hlt
          exact h3 n.minFac (by omega) hmf.two_le (Nat.minFac_dvd n)
        have hprime : n.Prime := by
          by_contra hnp
          have := Nat.minFac_sq_le_self (by omega) hnp
          have : k ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
          omega
        refine ⟨⟨h2, hprime⟩, fun h => ?_⟩
        have := Nat.minFac_le (show 0 < n by omega)
        rw [hprime.minFac_eq] at hge
        omega
    · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
      · subst h
        refine ⟨⟨le_rfl, by omega⟩, fun m hm h2m hdvd => ?_⟩
        have := Nat.le_of_dvd one_pos hdvd
        omega
      · have hkn : k ≤ n := by
          by_contra hlt
          exact h3 ⟨by omega, h2⟩
        refine ⟨⟨h2.one_lt.le, h1⟩, fun m hm h2m hdvd => ?_⟩
        rcases (Nat.dvd_prime h2).mp hdvd with c | c <;> omega
  have hsub : Nat.primesLE (k - 1) ⊆ Nat.primesLE z := Nat.primesLE_mono (by omega)
  have h1 : (1 : ℕ) ∉ (Nat.primesLE z) \ (Nat.primesLE (k - 1)) := by
    simp [Nat.mem_primesLE, Nat.not_prime_one]
  have hc := card_le_card hsub
  unfold Φ
  rw [hset, card_insert_of_notMem h1, card_sdiff_of_subset hsub]
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hc ⊢
  omega
end H2Phi
end

section
namespace H2Seg
def periodic (step : ℕ) : ℕ → ℕ
  | 0 => 1
  | depth + 1 =>
    let below := periodic step depth
    Nat.lor below (Nat.shiftLeft below (Nat.mul step (Nat.pow 2 depth)))
theorem testBit_periodic {step : ℕ} (hstep : 0 < step) (depth k : ℕ) :
    (periodic step depth).testBit k =
      decide (k < step * 2 ^ depth ∧ k % step = 0) := by
  induction depth generalizing k with
  | zero =>
    simp only [periodic, pow_zero, Nat.mul_one]
    have hone : (1 : ℕ).testBit k = decide (k = 0) := by
      simpa [eq_comm] using (Nat.testBit_two_pow (n := 0) (m := k))
    rw [hone]
    by_cases h : k < step
    · simp [h, Nat.mod_eq_of_lt h]
    · have hk : k ≠ 0 := by omega
      simp [h, hk]
  | succ depth ih =>
    let span := step * 2 ^ depth
    have hspan : span % step = 0 := by simp [span]
    have hdouble : step * 2 ^ (depth + 1) = span + span := by
      simp only [span, pow_succ, Nat.mul_two, Nat.mul_add]
    have hl : Nat.lor (periodic step depth) (Nat.shiftLeft (periodic step depth)
        (Nat.mul step (Nat.pow 2 depth))) =
        (periodic step depth) ||| ((periodic step depth) <<< (step * 2 ^ depth)) := rfl
    simp only [periodic]
    rw [hl]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ih, hdouble]
    change
      (decide (k < span ∧ k % step = 0) ||
        (decide (span ≤ k) && decide (k - span < span ∧ (k - span) % step = 0))) =
        decide (k < span + span ∧ k % step = 0)
    by_cases hk : k < span
    · have hk' : ¬span ≤ k := by omega
      have hk'' : k < span + span := by omega
      simp [hk, hk', hk'']
    · have hle : span ≤ k := by omega
      have heq : (k - span) % step = k % step := by
        conv_rhs => rw [← Nat.sub_add_cancel hle]
        simp [Nat.add_mod, hspan]
      have hiff : (k - span < span) ↔ (k < span + span) := by omega
      simp [hk, hle, heq, hiff]
def cpat (p depth len : ℕ) : ℕ := Nat.xor (periodic p depth) (Nat.sub (Nat.pow 2 len) 1)
theorem testBit_cpat {p depth len k : ℕ} (hp : 0 < p) (hlen : len ≤ p * 2 ^ depth)
    (hk : k < len) : (cpat p depth len).testBit k = decide (¬ p ∣ k) := by
  have h : cpat p depth len = periodic p depth ^^^ (2 ^ len - 1) := rfl
  rw [h, Nat.testBit_xor, testBit_periodic hp, Nat.testBit_two_pow_sub_one]
  have hk2 : k < p * 2 ^ depth := lt_of_lt_of_le hk hlen
  by_cases hd : p ∣ k
  · simp [hk, hk2, hd, Nat.mod_eq_zero_of_dvd hd]
  · have : k % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    simp [hk, hk2, hd, this]
theorem dvd_odd_iff {p A j : ℕ} (hp : p % 2 = 1) :
    p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) % p := by
  have hp1 : 0 < p := by omega
  have key : 2 * (j + (A + (p + 1) / 2)) = (2 * (A + j) + 1) + p := by omega
  have hcop : Nat.Coprime p 2 := by
    rw [Nat.coprime_comm, Nat.coprime_two_left]; exact Nat.odd_iff.mpr hp
  have h1 : p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) := by
    constructor
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := by rw [key]; exact dvd_add h dvd_rfl
      exact hcop.dvd_of_dvd_mul_left this
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := dvd_mul_of_dvd_right h 2
      rw [key] at this
      exact (Nat.dvd_add_right dvd_rfl).mp (by simpa [add_comm] using this)
  rw [h1, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
    Nat.add_mod j ((A + (p + 1) / 2) % p), Nat.mod_mod]
def clr (A s p depth S : ℕ) : ℕ :=
  Nat.land s (Nat.shiftRight (cpat p depth (Nat.add S p)) (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p))
theorem testBit_clr {A s p depth S j : ℕ} (hp : p % 2 = 1) (hlen : S + p ≤ p * 2 ^ depth)
    (hj : j < S) :
    (clr A s p depth S).testBit j = (s.testBit j && decide (¬ p ∣ 2 * (A + j) + 1)) := by
  have hp1 : 0 < p := by omega
  have hr : (A + (p + 1) / 2) % p < p := Nat.mod_lt _ hp1
  have hc : clr A s p depth S = s &&& (cpat p depth (S + p) >>> ((A + (p + 1) / 2) % p)) := rfl
  rw [hc, Nat.testBit_and, Nat.testBit_shiftRight, testBit_cpat hp1 hlen (by omega)]
  have := (dvd_odd_iff (A := A) (j := j) hp)
  rw [add_comm j] at this
  simp only [this]
def sieveSeg (A S : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => sieveSeg A S t
      (Nat.land s (Nat.shiftRight e.2 (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1)))
def ValidPat (S : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 % 2 = 1 ∧ ∃ depth, S + e.1 ≤ e.1 * 2 ^ depth ∧ e.2 = cpat e.1 depth (S + e.1)
theorem testBit_sieveSeg {A S j : ℕ} (hj : j < S) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidPat S e) →
    ((sieveSeg A S L s).testBit j = true ↔
      (s.testBit j = true ∧ ∀ e ∈ L, ¬ e.1 ∣ 2 * (A + j) + 1)) := by
  intro L
  induction L with
  | nil => intro s _; simp [sieveSeg]
  | cons e t ih =>
    intro s hv
    obtain ⟨hodd, depth, hlen, hpat⟩ := hv e (by simp)
    have hstep : Nat.land s (Nat.shiftRight e.2 (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1))
        = clr A s e.1 depth S := by
      rw [hpat]; rfl
    simp only [sieveSeg]
    rw [hstep, ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he')),
      testBit_clr hodd hlen hj]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    tauto
end H2Seg
end

section
open Finset
namespace H2Pop
def cntBits (s N : ℕ) : ℕ := ((range N).filter (fun i => s.testBit i)).card
theorem bitIndices_length_eq {t N : ℕ} (hN : t < 2 ^ N) :
    t.bitIndices.length = cntBits t N := by
  unfold cntBits
  rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  congr 1
  ext i
  simp only [List.mem_toFinset, Nat.mem_bitIndices, mem_filter, mem_range]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra hc
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hN
      (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
    exact Bool.false_ne_true h
  · exact fun h => h.2
theorem modEq_count {g M t N : ℕ} (hg : 2 ^ g ≡ 1 [MOD M])
    (hbits : ∀ i, t.testBit i = true → g ∣ i) (hN : t < 2 ^ N) :
    t ≡ cntBits t N [MOD M] := by
  rw [← bitIndices_length_eq hN]
  conv_lhs => rw [← Nat.sum_map_two_pow_bitIndices t]
  have hall : ∀ i ∈ t.bitIndices, g ∣ i := fun i hi => hbits i (Nat.mem_bitIndices.mp hi)
  generalize t.bitIndices = L at hall ⊢
  induction L with
  | nil => simp; rfl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    obtain ⟨c, hc⟩ := hall a (by simp)
    have h1 : 2 ^ a ≡ 1 [MOD M] := by
      rw [hc, pow_mul]
      simpa using hg.pow c
    have h2 := ih (fun i hi => hall i (List.mem_cons_of_mem _ hi))
    rw [add_comm L.length 1]
    exact h1.add h2
def classPart (s g W r : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land s (Nat.shiftLeft (H2Seg.periodic g W) r)) r
theorem testBit_classPart {s g W r i : ℕ} (hg : 0 < g) :
    (classPart s g W r).testBit i =
      (s.testBit (i + r) && decide (i < g * 2 ^ W ∧ i % g = 0)) := by
  have h : classPart s g W r = (s &&& (H2Seg.periodic g W <<< r)) >>> r := rfl
  rw [h, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
    H2Seg.testBit_periodic hg]
  simp [show r ≤ i + r by omega]
  rw [add_comm r i]
theorem cnt_classPart {s g W r : ℕ} (hg : 0 < g) (hr : r < g) :
    cntBits (classPart s g W r) (g * 2 ^ W) =
      ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g = r)).card := by
  unfold cntBits
  apply card_bij (fun i _ => i + r)
  · intro i hi
    simp only [mem_filter, mem_range, testBit_classPart hg, Bool.and_eq_true,
      decide_eq_true_eq] at hi ⊢
    obtain ⟨_, h1, h2, h3⟩ := hi
    have hdiv : g ∣ g * 2 ^ W := dvd_mul_right _ _
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h3
    obtain ⟨d, hd⟩ := hdiv
    refine ⟨?_, h1, ?_⟩
    · have : c < d := by
        by_contra hcd
        have : g * d ≤ g * c := Nat.mul_le_mul_left g (by omega)
        omega
      have : g * c + g ≤ g * d := by nlinarith
      omega
    · rw [hc, Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · intro a _ b _ h; omega
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    have hkr : r ≤ k := by
      have := Nat.mod_le k g; omega
    refine ⟨k - r, ?_, by omega⟩
    simp only [mem_filter, mem_range, testBit_classPart hg, Bool.and_eq_true,
      decide_eq_true_eq, Nat.sub_add_cancel hkr]
    refine ⟨by omega, h2, by omega, ?_⟩
    have := Nat.div_add_mod k g
    have : k - r = g * (k / g) := by omega
    rw [this, Nat.mul_mod_right]
def classSum (s g W : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => Nat.add (classSum s g W r) (classPart s g W r)
theorem classSum_modEq {s g W M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    ∀ n, n ≤ g → classSum s g W n ≡
      ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n)).card [MOD M] := by
  intro n
  induction n with
  | zero => intro _; simp [classSum]; rfl
  | succ n ih =>
    intro hn
    have hbits : ∀ i, (classPart s g W n).testBit i = true → g ∣ i := by
      intro i hi
      rw [testBit_classPart hg] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      exact Nat.dvd_of_mod_eq_zero hi.2.2
    have hlt : classPart s g W n < 2 ^ (g * 2 ^ W) := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [testBit_classPart hg]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right; omega
    have hpart := (modEq_count hgM hbits hlt)
    rw [cnt_classPart hg (by omega)] at hpart
    have hsplit : ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n + 1)).card =
        ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n)).card +
        ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g = n)).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext k; simp only [mem_filter, mem_union]
        by_cases hb : s.testBit k = true <;> simp [hb] <;> omega
      · rw [disjoint_filter]; intro k _ h1 h2; omega
    rw [hsplit]
    exact (ih (by omega)).add hpart
theorem classSum_count {s g W M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    classSum s g W g ≡ cntBits s (g * 2 ^ W) [MOD M] := by
  have := classSum_modEq (s := s) (W := W) hg hgM g le_rfl
  unfold cntBits
  convert this using 2
  ext k; simp only [mem_filter]
  constructor
  · intro h; exact ⟨h.1, h.2, Nat.mod_lt _ hg⟩
  · intro h; exact ⟨h.1, h.2.1⟩
end H2Pop
end

section
open Finset
namespace H2Count
open H2Phi H2Seg H2Pop
def Surv (k n : ℕ) : Prop := ∀ m < k, 2 ≤ m → ¬ m ∣ n
instance (k n : ℕ) : Decidable (Surv k n) := by unfold Surv; infer_instance
def Complete (k : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ L, 3 ≤ e.1 ∧ e.1 < k) ∧ (∀ p, p.Prime → 3 ≤ p → p < k → ∃ e ∈ L, e.1 = p)
theorem surv_iff {k n : ℕ} {L : List (ℕ × ℕ)} (hk : 3 ≤ k) (hn : n % 2 = 1)
    (hL : Complete k L) : (∀ e ∈ L, ¬ e.1 ∣ n) ↔ Surv k n := by
  constructor
  · intro h m hm h2 hdvd
    have hm1 : m ≠ 1 := by omega
    have hq := Nat.minFac_prime hm1
    have hqm := Nat.minFac_le (show 0 < m by omega)
    have hqn : m.minFac ∣ n := (Nat.minFac_dvd m).trans hdvd
    by_cases h2q : m.minFac = 2
    · rw [h2q] at hqn; omega
    · have h3 : 3 ≤ m.minFac := by have := hq.two_le; omega
      obtain ⟨e, he, hep⟩ := hL.2 _ hq h3 (by omega)
      exact h e he (hep ▸ hqn)
  · intro h e he hdvd
    exact h e.1 (hL.1 e he).2 (by have := (hL.1 e he).1; omega) hdvd
theorem phi_odd {z k : ℕ} (hk : 3 ≤ k) :
    Φ z k = ((range ((z + 1) / 2)).filter (fun i => Surv k (2 * i + 1))).card := by
  unfold Φ
  symm
  apply card_bij (fun i _ => 2 * i + 1)
  · intro i hi
    simp only [mem_filter, mem_range, mem_Icc] at hi ⊢
    exact ⟨⟨by omega, by omega⟩, hi.2⟩
  · intro a _ b _ h; omega
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    have hodd : n % 2 = 1 := by
      by_contra hc
      exact h3 2 (by omega) le_rfl (Nat.dvd_of_mod_eq_zero (by omega))
    refine ⟨n / 2, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    have : 2 * (n / 2) + 1 = n := by omega
    rw [this]; exact h3
theorem seg_count {A S t k : ℕ} {L : List (ℕ × ℕ)} (hk : 3 ≤ k) (ht : t ≤ S)
    (hv : ∀ e ∈ L, ValidPat S e) (hL : Complete k L) (N : ℕ) (hN : S ≤ N) :
    cntBits (sieveSeg A S L (2 ^ S - 1) % 2 ^ t) N =
      ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))).card := by
  unfold cntBits
  apply card_bij (fun j _ => A + j)
  · intro j hj
    simp only [mem_filter, mem_range, mem_Ico, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq] at hj ⊢
    obtain ⟨_, hjt, hbit⟩ := hj
    have hjS : j < S := by omega
    rw [testBit_sieveSeg hjS L _ hv, Nat.testBit_two_pow_sub_one] at hbit
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have := (surv_iff hk (by omega) hL).mp hbit.2
    simpa using this
  · intro a _ b _ h; omega
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    refine ⟨i - A, ?_, by omega⟩
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    have hjS : i - A < S := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [testBit_sieveSeg hjS L _ hv, Nat.testBit_two_pow_sub_one]
    refine ⟨by simp; omega, ?_⟩
    have : A + (i - A) = i := by omega
    rw [this]
    exact (surv_iff hk (by omega) hL).mpr h3
end H2Count
end

section
open Finset
namespace H2SegG
open H2Seg H2Pop H2Count
def sieveSegG (A S g : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => sieveSegG A S g t
      (Nat.land s (Nat.shiftRight e.2 (Nat.mul g (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1))))
def ValidPatG (S g : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 % 2 = 1 ∧ ∃ depth, g * (S + e.1) ≤ (g * e.1) * 2 ^ depth ∧
    e.2 = cpat (g * e.1) depth (g * (S + e.1))
theorem testBit_sieveSegG {A S g : ℕ} (hg : 0 < g) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidPatG S g e) → ∀ i, i < g * S →
    ((sieveSegG A S g L s).testBit i = true ↔
      (s.testBit i = true ∧ (g ∣ i → ∀ e ∈ L, ¬ e.1 ∣ 2 * (A + i / g) + 1))) := by
  intro L
  induction L with
  | nil => intro s _ i _; simp [sieveSegG]
  | cons e t ih =>
    intro s hv i hi
    obtain ⟨hodd, depth, hlen, hpat⟩ := hv e (by simp)
    have hp : 0 < e.1 := by omega
    set r := (A + (e.1 + 1) / 2) % e.1 with hr
    have hrp : r < e.1 := Nat.mod_lt _ hp
    simp only [sieveSegG]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he')) i hi]
    have hstep : (Nat.land s (Nat.shiftRight e.2 (Nat.mul g
        (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1)))).testBit i =
        (s.testBit i && (cpat (g * e.1) depth (g * (S + e.1))).testBit (g * r + i)) := by
      rw [hpat]
      show (s &&& (_ >>> (g * r))).testBit i = _
      rw [Nat.testBit_and, Nat.testBit_shiftRight]
    have hlt : g * r + i < g * (S + e.1) := by nlinarith
    rw [hstep, testBit_cpat (by positivity) hlen hlt]
    have key : g ∣ i → (g * e.1 ∣ g * r + i ↔ e.1 ∣ 2 * (A + i / g) + 1) := by
      intro hgi
      obtain ⟨j, rfl⟩ := hgi
      rw [Nat.mul_div_cancel_left j hg, ← Nat.mul_add, Nat.mul_dvd_mul_iff_left hg,
        dvd_odd_iff hodd, add_comm j r]
    have hnot : ¬ g ∣ i → ¬ (g * e.1 ∣ g * r + i) := by
      intro hgi h
      exact hgi ((Nat.dvd_add_right (dvd_mul_right g r)).mp (dvd_trans (dvd_mul_right g e.1) h))
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    by_cases hgi : g ∣ i
    · rw [key hgi]; tauto
    · have := hnot hgi; tauto
theorem testBit_full {g d i : ℕ} (hg : 0 < g) :
    (periodic g d).testBit i = true ↔ (i < g * 2 ^ d ∧ g ∣ i) := by
  rw [testBit_periodic hg]
  simp [Nat.dvd_iff_mod_eq_zero]
theorem segG_count {A d g t k M : ℕ} {L : List (ℕ × ℕ)} (hk : 3 ≤ k) (hg : 0 < g)
    (ht : t ≤ 2 ^ d) (hv : ∀ e ∈ L, ValidPatG (2 ^ d) g e) (hL : Complete k L)
    (hgM : 2 ^ g ≡ 1 [MOD M]) :
    sieveSegG A (2 ^ d) g L (periodic g d) % 2 ^ (g * t) ≡
      ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))).card [MOD M] := by
  set s := sieveSegG A (2 ^ d) g L (periodic g d) % 2 ^ (g * t)
  have hbits : ∀ i, s.testBit i = true → g ∣ i := by
    intro i hi
    simp only [s, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
    have hi2 : i < g * 2 ^ d := by nlinarith
    rw [testBit_sieveSegG hg L _ hv i hi2, testBit_full hg] at hi
    exact hi.2.1.2
  have hlt : s < 2 ^ (g * t) := Nat.mod_lt _ (by positivity)
  have hc := modEq_count hgM hbits hlt
  refine hc.trans ?_
  rw [show cntBits s (g * t) = ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))).card from ?_]
  unfold cntBits
  apply card_bij (fun i _ => A + i / g)
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    have hgi := hbits i hi.2
    simp only [s, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨hi1, hi3, hi4⟩ := hi
    have hi2 : i < g * 2 ^ d := by nlinarith
    rw [testBit_sieveSegG hg L _ hv i hi2, testBit_full hg] at hi4
    obtain ⟨j, rfl⟩ := hgi
    rw [Nat.mul_div_cancel_left j hg] at hi4 ⊢
    simp only [mem_filter, mem_Ico]
    refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
    exact (surv_iff hk (by omega) hL).mp (hi4.2 ⟨j, rfl⟩)
  · intro a ha b hb h
    have ha' := hbits a (mem_filter.mp ha).2
    have hb' := hbits b (mem_filter.mp hb).2
    obtain ⟨u, rfl⟩ := ha'; obtain ⟨v, rfl⟩ := hb'
    rw [Nat.mul_div_cancel_left u hg, Nat.mul_div_cancel_left v hg] at h
    have : u = v := by omega
    rw [this]
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    refine ⟨g * (i - A), ?_, by rw [Nat.mul_div_cancel_left _ hg]; omega⟩
    simp only [mem_filter, mem_range, s, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    have hlt1 : g * (i - A) < g * t := by
      exact Nat.mul_lt_mul_of_pos_left (by omega) hg
    have hlt2 : g * (i - A) < g * 2 ^ d := lt_of_lt_of_le hlt1 (Nat.mul_le_mul_left g ht)
    refine ⟨hlt1, hlt1, ?_⟩
    rw [testBit_sieveSegG hg L _ hv _ hlt2, testBit_full hg]
    refine ⟨⟨hlt2, dvd_mul_right _ _⟩, fun _ => ?_⟩
    rw [Nat.mul_div_cancel_left _ hg, show A + (i - A) = i by omega]
    exact (surv_iff hk (by omega) hL).mpr h3
end H2SegG
end

section
open Finset
open H2Phi H2Seg H2Pop H2Count
namespace H2Demo
def depthOf (S p : ℕ) : ℕ := Nat.add (Nat.log2 (Nat.div (Nat.add S p) p)) 1
def oddPats (S k : ℕ) : List (ℕ × ℕ) :=
  ((List.range k).filter (fun m => Nat.ble 3 m && Nat.beq (Nat.mod m 2) 1)).map
    (fun p => (p, cpat p (depthOf S p) (Nat.add S p)))
theorem mem_oddPats {S k : ℕ} {e : ℕ × ℕ} (he : e ∈ oddPats S k) :
    ∃ p, p < k ∧ 3 ≤ p ∧ p % 2 = 1 ∧ e = (p, cpat p (depthOf S p) (Nat.add S p)) := by
  unfold oddPats at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨hpk, hb⟩ := List.mem_filter.mp hp
  rw [Bool.and_eq_true] at hb
  exact ⟨p, List.mem_range.mp hpk, Nat.le_of_ble_eq_true hb.1, Nat.eq_of_beq_eq_true hb.2, rfl⟩
theorem oddPats_valid (S k : ℕ) : ∀ e ∈ oddPats S k, ValidPat S e := by
  intro e he
  obtain ⟨p, _, h3, hodd, rfl⟩ := mem_oddPats he
  refine ⟨hodd, depthOf S p, ?_, rfl⟩
  have hp : 0 < p := by omega
  have h1 := @Nat.lt_log2_self ((S + p) / p)
  have h2 := Nat.lt_mul_div_succ (S + p) hp
  show S + p ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1)
  calc S + p ≤ p * ((S + p) / p + 1) := h2.le
    _ ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1) := Nat.mul_le_mul_left p h1
theorem oddPats_complete {S k : ℕ} : Complete k (oddPats S k) := by
  constructor
  · intro e he
    obtain ⟨p, hk, h3, _, rfl⟩ := mem_oddPats he
    exact ⟨h3, hk⟩
  · intro p hp h3 hk
    refine ⟨(p, cpat p (depthOf S p) (Nat.add S p)), ?_, rfl⟩
    unfold oddPats
    apply List.mem_map.mpr
    refine ⟨p, List.mem_filter.mpr ⟨List.mem_range.mpr hk, ?_⟩, rfl⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    rw [Bool.and_eq_true]
    exact ⟨Nat.ble_eq.mpr h3, Nat.beq_eq.mpr hodd⟩
theorem pi_mod {z k S W g M : ℕ} (hk : 3 ≤ k) (hz : z < k ^ 2) (hkz : k ≤ z + 1)
    (hS : (z + 1) / 2 ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    1 + Nat.primeCounting z ≡
      classSum (sieveSeg 0 S (oddPats S k) (2 ^ S - 1) % 2 ^ ((z + 1) / 2)) g W g +
        Nat.primeCounting (k - 1) [MOD M] := by
  have he := phi_easy (by omega : 2 ≤ k) hz hkz
  rw [← he, phi_odd hk]
  have hc := seg_count (A := 0) (S := S) (t := (z + 1) / 2) hk hS (oddPats_valid S k)
    oddPats_complete (g * 2 ^ W) hW
  have hcs := classSum_count (s := sieveSeg 0 S (oddPats S k) (2 ^ S - 1) % 2 ^ ((z + 1) / 2))
    (W := W) hg hgM
  rw [hc, zero_add, ← range_eq_Ico] at hcs
  exact (hcs.symm.add_right _)
end H2Demo
end

section
namespace H2Bits
noncomputable def bitsDesc (fuel : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih b => Bool.rec (Nat.log2 b :: ih (Nat.sub b (Nat.pow 2 (Nat.log2 b)))) []
      (Nat.beq b 0)) fuel
private theorem split_top {b : ℕ} (hb : b ≠ 0) :
    b = 2 ^ b.log2 + (b - 2 ^ b.log2) ∧ b - 2 ^ b.log2 < 2 ^ b.log2 := by
  have h1 := Nat.log2_self_le hb
  have h2 := @Nat.lt_log2_self b
  rw [pow_succ] at h2
  omega
theorem bitsDesc_spec : ∀ (fuel b : ℕ), b < 2 ^ fuel →
    (∀ i, i ∈ bitsDesc fuel b ↔ b.testBit i = true) ∧
    (bitsDesc fuel b).Pairwise (· > ·) ∧ (∀ i ∈ bitsDesc fuel b, i < fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b hb
    have : b = 0 := by simpa using hb
    subst this
    simp [bitsDesc]
  | succ fuel ih =>
    intro b hb
    by_cases h0 : b = 0
    · subst h0
      simp [bitsDesc]
    · have hbeq : Nat.beq b 0 = false := by
        cases h : Nat.beq b 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) h0
      have hdef : bitsDesc (fuel + 1) b = b.log2 :: bitsDesc fuel (b - 2 ^ b.log2) := by
        simp only [bitsDesc, hbeq]; rfl
      obtain ⟨hsplit, hrest⟩ := split_top h0
      have hk : b.log2 < fuel + 1 := (Nat.log2_lt h0).mpr hb
      have hrest' : b - 2 ^ b.log2 < 2 ^ fuel :=
        lt_of_lt_of_le hrest (Nat.pow_le_pow_right (by norm_num) (by omega))
      obtain ⟨hm, hp, hlt⟩ := ih _ hrest'
      rw [hdef]
      set k := b.log2
      set r := b - 2 ^ k
      have hbits : ∀ i, b.testBit i = (if i = k then true else if i < k then r.testBit i else false) := by
        intro i
        rw [hsplit]
        split_ifs with h1 h2
        · subst h1
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hrest]; rfl
        · exact Nat.testBit_two_pow_add_gt h2 r
        · have : k < i := by omega
          apply Nat.testBit_eq_false_of_lt
          calc 2 ^ k + r < 2 ^ k + 2 ^ k := by omega
            _ = 2 ^ (k + 1) := by ring
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) this
      have hr_lt : ∀ i, r.testBit i = true → i < k := by
        intro i hi
        by_contra hc
        rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hrest
          (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi
        exact Bool.false_ne_true hi
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [List.mem_cons, hm, hbits]
        constructor
        · rintro (h | h)
          · simp [h]
          · have := hr_lt i h
            simp [show i ≠ k by omega, this, h]
        · intro h
          split_ifs at h with h1 h2
          · exact Or.inl h1
          · exact Or.inr h
      · rw [List.pairwise_cons]
        exact ⟨fun i hi => hr_lt i ((hm i).mp hi), hp⟩
      · intro i hi
        rcases List.mem_cons.mp hi with h | h
        · omega
        · have := hlt i h; omega
end H2Bits
end

section
namespace H2Small
open H2Seg
def ValidC (N : ℕ) (e : ℕ × ℕ) : Prop :=
  0 < e.1 ∧ ∃ depth, N ≤ e.1 * 2 ^ depth ∧ e.2 = cpat e.1 depth N
def landFold : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => landFold t (Nat.land s e.2)
theorem testBit_landFold {N k : ℕ} (hk : k < N) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidC N e) →
    ((landFold L s).testBit k = true ↔ (s.testBit k = true ∧ ∀ e ∈ L, ¬ e.1 ∣ k)) := by
  intro L
  induction L with
  | nil => intro s _; simp [landFold]
  | cons e t ih =>
    intro s hv
    obtain ⟨hp, depth, hlen, hpat⟩ := hv e (by simp)
    simp only [landFold]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))]
    have : (Nat.land s e.2).testBit k = (s.testBit k && (cpat e.1 depth N).testBit k) := by
      rw [hpat]; exact Nat.testBit_and _ _ _
    rw [this, testBit_cpat hp hlen hk]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    tauto
def ValidM (N : ℕ) (e : ℕ × ℕ) : Prop :=
  0 < e.1 ∧ ∃ depth, N ≤ e.1 * 2 ^ depth ∧ e.2 = periodic e.1 depth
def xorFold : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => xorFold t (Nat.xor s e.2)
theorem testBit_xorFold {N k : ℕ} (hk : k < N) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidM N e) →
    (xorFold L s).testBit k = (s.testBit k ^^ decide ((L.filter (fun e => e.1 ∣ k)).length % 2 = 1)) := by
  intro L
  induction L with
  | nil => intro s _; simp [xorFold]
  | cons e t ih =>
    intro s hv
    obtain ⟨hp, depth, hlen, hpat⟩ := hv e (by simp)
    simp only [xorFold]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))]
    have : (Nat.xor s e.2).testBit k = (s.testBit k ^^ (periodic e.1 depth).testBit k) := by
      rw [hpat]; exact Nat.testBit_xor _ _ _
    rw [this, testBit_periodic hp]
    have hk' : k < e.1 * 2 ^ depth := lt_of_lt_of_le hk hlen
    by_cases hd : e.1 ∣ k
    · have hm : k % e.1 = 0 := Nat.mod_eq_zero_of_dvd hd
      simp only [hk', hm, and_self, decide_true, List.filter_cons, hd, List.length_cons]
      cases s.testBit k <;> cases h : decide ((List.filter (fun e => decide (e.1 ∣ k)) t).length % 2 = 1) <;>
        simp_all <;> omega
    · have hm : k % e.1 ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      simp [hm, List.filter_cons, hd]
end H2Small
end

section
open ArithmeticFunction
namespace H2Mu
theorem mu_eq {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) :
    moebius n = (-1) ^ n.primeFactors.card := by
  rw [moebius_apply_of_squarefree hsq,
    ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hn).mpr hsq,
    cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
theorem card_pf_eq {n y : ℕ} {PL : List ℕ} (hnd : PL.Nodup)
    (hPL : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y) (h1 : 1 ≤ n) (hy : n ≤ y) :
    n.primeFactors.card = (PL.filter (fun p => p ∣ n)).length := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext p
  simp only [Nat.mem_primeFactors, List.mem_toFinset, List.mem_filter, hPL, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, hd, _⟩
    exact ⟨⟨hp, le_trans (Nat.le_of_dvd (by omega) hd) hy⟩, hd⟩
  · rintro ⟨⟨hp, _⟩, hd⟩
    exact ⟨hp, hd, by omega⟩
theorem sqfree_iff {n y : ℕ} (h1 : 1 ≤ n) (hy : n ≤ y) :
    Squarefree n ↔ ∀ m, 2 ≤ m → m * m ≤ y → ¬ (m * m) ∣ n := by
  constructor
  · intro hs m hm _ hd
    have := hs m hd
    rw [Nat.isUnit_iff] at this
    omega
  · intro h x hx
    rw [Nat.isUnit_iff]
    by_contra hne
    rcases Nat.lt_or_ge x 2 with hlt | hge
    · interval_cases x
      · simp at hx; omega
      · exact hne rfl
    · exact h x hge (le_trans (Nat.le_of_dvd (by omega) hx) hy) hx
end H2Mu
end

section
open Finset
namespace H2Glue
open H2Phi H2Seg H2Pop H2Count H2Demo H2Bits
noncomputable def lsum (f : ℕ → ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add (f a) ih) l
theorem lsum_eq (f : ℕ → ℕ) (l : List ℕ) : lsum f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lsum] at ih ⊢; rw [List.map_cons, List.sum_cons, ← ih]; rfl
theorem finset_sum_bits {B N : ℕ} {s : Finset ℕ} (hB : B < 2 ^ N)
    (hs : ∀ n, n ∈ s ↔ B.testBit n = true) {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ n ∈ s, f n = ((bitsDesc N B).map f).sum := by
  obtain ⟨hm, hp, _⟩ := bitsDesc_spec N B hB
  have hnd : (bitsDesc N B).Nodup := hp.imp (fun h => ne_of_gt h)
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext n; rw [List.mem_toFinset, hm, hs]
def oddTab (S k : ℕ) : ℕ := sieveSeg 0 S (oddPats S k) (Nat.sub (Nat.pow 2 S) 1)
def cntTab (T n g W : ℕ) : ℕ := classSum (Nat.mod T (Nat.pow 2 n)) g W g
theorem phi_tab {z k S W g M : ℕ} (hk : 3 ≤ k) (hS : (z + 1) / 2 ≤ S) (hW : S ≤ g * 2 ^ W)
    (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    cntTab (oddTab S k) ((z + 1) / 2) g W ≡ Φ z k [MOD M] := by
  rw [phi_odd hk]
  have hc := seg_count (A := 0) (S := S) (t := (z + 1) / 2) hk hS (oddPats_valid S k)
    oddPats_complete (g * 2 ^ W) hW
  have hcs := classSum_count (s := sieveSeg 0 S (oddPats S k) (2 ^ S - 1) % 2 ^ ((z + 1) / 2))
    (W := W) hg hgM
  rw [hc, zero_add, ← range_eq_Ico] at hcs
  exact hcs
theorem surv_prime {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n < k ^ 2) :
    Surv k n ↔ n.Prime := by
  constructor
  · intro h
    have hn1 : n ≠ 1 := by omega
    have hmf := Nat.minFac_prime hn1
    have hge : k ≤ n.minFac := by
      by_contra hlt
      exact h n.minFac (by omega) hmf.two_le (Nat.minFac_dvd n)
    by_contra hnp
    have := Nat.minFac_sq_le_self (by omega) hnp
    have : k ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  · intro hp m hm h2 hd
    rcases (Nat.dvd_prime hp).mp hd with c | c <;> omega
noncomputable def primesIn (S k a b : ℕ) : List ℕ :=
  (bitsDesc (Nat.sub (Nat.div b 2) (Nat.div a 2))
      (Nat.mod (Nat.shiftRight (oddTab S k) (Nat.div a 2))
        (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2))))).map
    (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
theorem mem_primesIn {S k a b : ℕ} (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2)
    (hS : b / 2 ≤ S) (p : ℕ) :
    p ∈ primesIn S k a b ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  have hlt : (oddTab S k >>> lo) % 2 ^ len < 2 ^ len := Nat.mod_lt _ (by positivity)
  obtain ⟨hm, _, _⟩ := bitsDesc_spec len _ hlt
  unfold primesIn
  show p ∈ (bitsDesc len ((oddTab S k >>> lo) % 2 ^ len)).map (fun j => 2 * (lo + j) + 1) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [hm, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨hjl, hbit⟩ := hj
    have hjS : lo + j < S := by omega
    unfold oddTab at hbit
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg hjS _ _ (oddPats_valid S k), Nat.testBit_two_pow_sub_one] at hbit
    rw [zero_add] at hbit
    have hsurv := (surv_iff hk (by omega) oddPats_complete).mp hbit.2
    have h1 : a ≤ 2 * (lo + j) + 1 := by omega
    have h2 : 2 * (lo + j) + 1 < b := by omega
    exact ⟨(surv_prime (by omega) (by omega) (by omega)).mp hsurv, h1, h2⟩
  · rintro ⟨hp, h1, h2⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    refine ⟨p / 2 - lo, ?_, by omega⟩
    rw [hm, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    have hjS : lo + (p / 2 - lo) < S := by omega
    unfold oddTab
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg hjS _ _ (oddPats_valid S k), Nat.testBit_two_pow_sub_one]
    refine ⟨by simp; omega, ?_⟩
    have heq : 2 * (0 + (lo + (p / 2 - lo))) + 1 = p := by omega
    rw [heq]
    exact (surv_iff hk hodd oddPats_complete).mpr
      ((surv_prime (by omega) (by omega) (by omega)).mpr hp)
end H2Glue
end

section
namespace H2Enum
noncomputable def enumAcc (d : ℕ) : ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ)
    (fun m off acc => Bool.rec (List.cons off acc) acc (Nat.beq m 0))
    (fun d ih m off acc => Bool.rec
      (ih (Nat.mod m (Nat.pow 2 (Nat.pow 2 d))) off
        (ih (Nat.shiftRight m (Nat.pow 2 d)) (Nat.add off (Nat.pow 2 d)) acc)) acc (Nat.beq m 0)) d
theorem beq_rec {α : Type} (m : ℕ) (a b : α) :
    Bool.rec (motive := fun _ => α) a b (Nat.beq m 0) = if m = 0 then b else a := by
  by_cases h : m = 0
  · subst h; rfl
  · have hb : Nat.beq m 0 = false := by
      cases h' : Nat.beq m 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h') h
    rw [hb, if_neg h]
theorem enumAcc_zero (m off : ℕ) (acc : List ℕ) :
    enumAcc 0 m off acc = if m = 0 then acc else off :: acc := beq_rec m _ _
theorem enumAcc_succ (d m off : ℕ) (acc : List ℕ) :
    enumAcc (d + 1) m off acc = if m = 0 then acc else
      enumAcc d (m % 2 ^ 2 ^ d) off (enumAcc d (m >>> 2 ^ d) (off + 2 ^ d) acc) :=
  beq_rec m _ _
theorem enumAcc_spec : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d →
    ∀ i, i ∈ enumAcc d m off acc ↔ (off ≤ i ∧ m.testBit (i - off) = true) ∨ i ∈ acc := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm i
    have hm1 : m = 0 ∨ m = 1 := by simp at hm; omega
    rw [enumAcc_zero]
    rcases hm1 with rfl | rfl
    · simp
    · simp only [one_ne_zero, if_false, List.mem_cons]
      constructor
      · rintro (h | h)
        · left; subst h; simp
        · right; exact h
      · rintro (⟨h1, h2⟩ | h)
        · left
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · exact h.symm
          · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h2; omega
        · right; exact h
  | succ d ih =>
    intro m off acc hm i
    rw [enumAcc_succ]
    by_cases h0 : m = 0
    · subst h0; simp
    · rw [if_neg h0]
      have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by
        rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      rw [ih _ _ _ hlo, ih _ _ _ hhi]
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      constructor
      · rintro (⟨h1, h2⟩ | (⟨h1, h2⟩ | h))
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          left; exact ⟨h1, h2.2⟩
        · left; refine ⟨by have := Nat.zero_le (2 ^ d); omega, ?_⟩
          have : 2 ^ d + (i - (off + 2 ^ d)) = i - off := by have := Nat.zero_le (2 ^ d); omega
          rw [this] at h2; exact h2
        · right; exact h
      · rintro (⟨h1, h2⟩ | h)
        · by_cases hlt : i - off < 2 ^ d
          · left; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, hlt, h2⟩
          · right; left
            refine ⟨by omega, ?_⟩
            have : 2 ^ d + (i - (off + 2 ^ d)) = i - off := by have := Nat.zero_le (2 ^ d); omega
            rw [this]; exact h2
        · right; right; exact h
theorem enumAcc_nodup : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d → acc.Nodup →
    (∀ a ∈ acc, off + 2 ^ d ≤ a) → (enumAcc d m off acc).Nodup ∧
      ∀ a ∈ enumAcc d m off acc, off ≤ a := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm hnd hacc
    rw [enumAcc_zero]
    split_ifs
    · exact ⟨hnd, fun a ha => by have := hacc a ha; omega⟩
    · refine ⟨List.nodup_cons.mpr ⟨fun h => by have := hacc off h; simp at this, hnd⟩, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with h | h
      · omega
      · have := hacc a h; omega
  | succ d ih =>
    intro m off acc hm hnd hacc
    rw [enumAcc_succ]
    split_ifs
    · exact ⟨hnd, fun a ha => le_trans (Nat.le_add_right _ _) (hacc a ha)⟩
    · have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by
        rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      obtain ⟨n1, b1⟩ := ih _ (off + 2 ^ d) acc hhi hnd
        (fun a ha => by have := hacc a ha; rw [h2] at this; linarith)
      obtain ⟨n2, b2⟩ := ih _ off _ hlo n1 b1
      exact ⟨n2, fun a ha => b2 a ha⟩
theorem sum_enum {d m off : ℕ} (hm : m < 2 ^ 2 ^ d) {s : Finset ℕ}
    (hs : ∀ i, i ∈ s ↔ off ≤ i ∧ m.testBit (i - off) = true)
    {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ i ∈ s, f i = ((enumAcc d m off []).map f).sum := by
  have hnd := (enumAcc_nodup d m off [] hm List.nodup_nil (by simp)).1
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext i
  rw [List.mem_toFinset, enumAcc_spec d m off [] hm, hs]
  simp
end H2Enum
end

section
open Finset ArithmeticFunction
namespace H2Lmo
open H2Phi
def SFP (P : ℕ → Prop) [DecidablePred P] (y : ℕ) : Finset ℕ :=
  (Icc 1 y).filter (fun n => Squarefree n ∧ ∀ q ∈ n.primeFactors, P q)
theorem mu_prime_mul {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) : moebius (p * m) = - moebius m := by
  rw [isMultiplicative_moebius.map_mul_of_coprime ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm),
    moebius_apply_prime hp]
  ring
theorem sum_split {p : ℕ} (hp : p.Prime) (y : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hPp : ¬ P p) (f : ℕ → ℤ) :
    ∑ n ∈ SFP (fun q => P q ∨ q = p) y, f n =
      ∑ n ∈ SFP P y, f n + ∑ m ∈ SFP P (y / p), f (p * m) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hdisj : Disjoint (SFP P y) ((SFP P (y / p)).image (p * ·)) := by
    rw [disjoint_left]
    intro n hn hn'
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn'
    simp only [SFP, mem_filter, mem_Icc] at hn hm
    have hm0 : m ≠ 0 := by omega
    have : p ∈ (p * m).primeFactors := by
      rw [Nat.primeFactors_mul hp0 hm0, hp.primeFactors]; simp
    exact hPp (hn.2.2 p this)
  have hinj : Set.InjOn (p * ·) (SFP P (y / p) : Set ℕ) := by
    intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [← sum_image hinj, ← sum_union hdisj]
  congr 1
  ext n
  simp only [SFP, mem_filter, mem_Icc, mem_union, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, hsq, hP⟩
    by_cases hpn : p ∣ n
    · right
      obtain ⟨m, rfl⟩ := hpn
      have hm0 : m ≠ 0 := by rintro rfl; simp at h1
      obtain ⟨_, _, hsqm⟩ := Nat.squarefree_mul_iff.mp hsq
      have hcop := (Nat.squarefree_mul_iff.mp hsq).1
      have hpm : ¬ p ∣ m := (Nat.Prime.coprime_iff_not_dvd hp).mp hcop
      refine ⟨m, ⟨⟨by omega, ?_⟩, hsqm, ?_⟩, rfl⟩
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith [mul_comm p m])
      · intro q hq
        have hq' : q ∈ (p * m).primeFactors := by
          rw [Nat.primeFactors_mul hp0 hm0]; exact mem_union_right _ hq
        rcases hP q hq' with h | h
        · exact h
        · subst h
          exact absurd (Nat.dvd_of_mem_primeFactors hq) hpm
    · left
      refine ⟨⟨h1, h2⟩, hsq, fun q hq => ?_⟩
      rcases hP q hq with h | h
      · exact h
      · subst h; exact absurd (Nat.dvd_of_mem_primeFactors hq) hpn
  · rintro (⟨⟨h1, h2⟩, hsq, hP⟩ | ⟨m, ⟨⟨h1, h2⟩, hsq, hP⟩, rfl⟩)
    · exact ⟨⟨h1, h2⟩, hsq, fun q hq => Or.inl (hP q hq)⟩
    · have hm0 : m ≠ 0 := by omega
      have hpm : ¬ p ∣ m := by
        intro hdvd
        have := hP p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩)
        exact hPp this
      refine ⟨⟨by nlinarith [hp.two_le], ?_⟩, ?_, ?_⟩
      · have := Nat.div_mul_le_self y p
        nlinarith [Nat.mul_le_mul_left p h2]
      · exact Nat.squarefree_mul_iff.mpr
          ⟨(Nat.Prime.coprime_iff_not_dvd hp).mpr hpm, hp.prime.squarefree, hsq⟩
      · intro q hq
        rw [Nat.primeFactors_mul hp0 hm0, hp.primeFactors] at hq
        rcases mem_union.mp hq with h | h
        · exact Or.inr (mem_singleton.mp h)
        · exact Or.inl (hP q h)
def Ord (k y z : ℕ) : ℤ := ∑ n ∈ SFP (· < k) y, moebius n * ((z / n : ℕ) : ℤ)
def Inner (r k y z : ℕ) : ℤ :=
  ∑ n ∈ SFP (fun q => r < q ∧ q < k) y,
    if y < n * r then moebius n * ((Φ (z / (n * r)) r : ℕ) : ℤ) else 0
def Spec (k y z : ℕ) : ℤ := ∑ r ∈ (range k).filter Nat.Prime, Inner r k y z
theorem SFP_congr {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ q, q.Prime → (P q ↔ Q q)) (y : ℕ) : SFP P y = SFP Q y := by
  unfold SFP
  apply filter_congr
  intro n _
  constructor
  · rintro ⟨hs, hP⟩; exact ⟨hs, fun q hq => (h q (Nat.prime_of_mem_primeFactors hq)).mp (hP q hq)⟩
  · rintro ⟨hs, hP⟩; exact ⟨hs, fun q hq => (h q (Nat.prime_of_mem_primeFactors hq)).mpr (hP q hq)⟩
theorem SFP_zero (P : ℕ → Prop) [DecidablePred P] : SFP P 0 = ∅ := by
  unfold SFP; simp
theorem SFP_empty_factors (P : ℕ → Prop) [DecidablePred P] (hP : ∀ q, q.Prime → ¬ P q)
    {y : ℕ} (hy : 1 ≤ y) : SFP P y = {1} := by
  ext n
  simp only [SFP, mem_filter, mem_Icc, mem_singleton]
  constructor
  · rintro ⟨⟨h1, _⟩, _, hq⟩
    by_contra hn
    have hn1 : n ≠ 1 := hn
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_prime_and_dvd hn1
    exact hP q hq1 (hq q (Nat.mem_primeFactors.mpr ⟨hq1, hq2, by omega⟩))
  · rintro rfl
    exact ⟨⟨le_rfl, hy⟩, squarefree_one, by simp⟩
theorem not_dvd_of_mem {P : ℕ → Prop} [DecidablePred P] {p m y : ℕ} (hp : p.Prime)
    (hPp : ¬ P p) (hm : m ∈ SFP P y) : ¬ p ∣ m := by
  intro h
  simp only [SFP, mem_filter, mem_Icc] at hm
  exact hPp (hm.2.2 p (Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩))
theorem ord_step {p : ℕ} (hp : p.Prime) (y z : ℕ) :
    Ord (p + 1) y z = Ord p y z - Ord p (y / p) (z / p) := by
  unfold Ord
  rw [SFP_congr (P := (· < p + 1)) (Q := fun q => q < p ∨ q = p) (fun q _ => by omega) y,
    sum_split hp y (· < p) (lt_irrefl p)]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro m hm
  rw [mu_prime_mul hp (not_dvd_of_mem (P := (· < p)) hp (lt_irrefl p) hm), Nat.mul_comm p m,
    ← Nat.div_div_eq_div_mul z m p, Nat.div_div_eq_div_mul, Nat.mul_comm m p,
    ← Nat.div_div_eq_div_mul]
  ring
theorem inner_step {p r : ℕ} (hp : p.Prime) (hr : r < p) (y z : ℕ) :
    Inner r (p + 1) y z = Inner r p y z - Inner r p (y / p) (z / p) := by
  unfold Inner
  rw [SFP_congr (P := fun q => r < q ∧ q < p + 1) (Q := fun q => (r < q ∧ q < p) ∨ q = p)
      (fun q _ => by omega) y,
    sum_split hp y (fun q => r < q ∧ q < p) (by omega)]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro m hm
  have hpm := not_dvd_of_mem hp (P := fun q => r < q ∧ q < p) (by omega) hm
  have hcond : (y < p * m * r) ↔ (y / p < m * r) := by
    rw [Nat.div_lt_iff_lt_mul hp.pos]
    constructor <;> intro h <;> linarith [mul_comm p (m * r), mul_assoc p m r]
  have hz : z / (p * m * r) = z / p / (m * r) := by
    rw [Nat.div_div_eq_div_mul, mul_assoc]
  by_cases hc : y / p < m * r
  · rw [if_pos (hcond.mpr hc), if_pos hc, mu_prime_mul hp hpm, hz]; ring
  · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]; ring
theorem inner_self {p : ℕ} (hp : p.Prime) {y : ℕ} (hy : 1 ≤ y) (z : ℕ) :
    Inner p (p + 1) y z = if y < p then ((Φ (z / p) p : ℕ) : ℤ) else 0 := by
  unfold Inner
  rw [SFP_empty_factors _ (fun q _ => by omega) hy]
  simp
theorem lmo (k : ℕ) : ∀ y, 1 ≤ y → ∀ z, ((Φ z k : ℕ) : ℤ) = Ord k y z - Spec k y z := by
  induction k with
  | zero =>
    intro y hy z
    have h1 : SFP (· < 0) y = {1} := SFP_empty_factors _ (fun q _ => by omega) hy
    unfold Ord Spec
    rw [h1]
    simp [phi_le_two z 0 (by omega)]
  | succ k ih =>
    intro y hy z
    by_cases hk : k.Prime
    · have hstep := phi_succ_of_prime hk z
      have hspec : Spec (k + 1) y z = Spec k y z - Spec k (y / k) (z / k) +
          (if y < k then ((Φ (z / k) k : ℕ) : ℤ) else 0) := by
        unfold Spec
        have hr : (range (k + 1)).filter Nat.Prime = insert k ((range k).filter Nat.Prime) := by
          rw [range_add_one, filter_insert, if_pos hk]
        rw [hr, sum_insert (by simp), inner_self hk hy, ← sum_sub_distrib]
        rw [add_comm]
        congr 1
        apply sum_congr rfl
        intro r hr'
        exact inner_step hk (by simpa using (mem_filter.mp hr').1) y z
      rw [hspec, ord_step hk]
      have hphi : ((Φ z (k + 1) : ℕ) : ℤ) = Φ z k - Φ (z / k) k := by omega
      rw [hphi, ih y hy z]
      by_cases hyk : y < k
      · have h0 : y / k = 0 := Nat.div_eq_of_lt hyk
        have ho : Ord k 0 (z / k) = 0 := by simp [Ord, SFP_zero]
        have hs : Spec k 0 (z / k) = 0 := by simp [Spec, Inner, SFP_zero]
        rw [if_pos hyk, h0, ho, hs]
        ring
      · rw [if_neg hyk, ih (y / k) ((Nat.le_div_iff_mul_le hk.pos).mpr (by omega)) (z / k)]
        ring
    · have hphi := phi_succ_of_not_prime hk z
      have hord : Ord (k + 1) y z = Ord k y z := by
        unfold Ord
        rw [SFP_congr (P := (· < k + 1)) (Q := (· < k))
          (fun q hq => ⟨fun h => by
            rcases (show q < k ∨ q = k by omega) with h | h
            · exact h
            · exact absurd (h ▸ hq) hk, fun h => by omega⟩) y]
      have hspec : Spec (k + 1) y z = Spec k y z := by
        unfold Spec
        rw [range_add_one, filter_insert, if_neg hk]
        apply sum_congr rfl
        intro r _
        unfold Inner
        rw [SFP_congr (P := fun q => r < q ∧ q < k + 1) (Q := fun q => r < q ∧ q < k)
          (fun q hq => ⟨fun h => ⟨h.1, by
            rcases (show q < k ∨ q = k by omega) with h' | h'
            · exact h'
            · exact absurd (h' ▸ hq) hk⟩, fun h => ⟨h.1, by omega⟩⟩) y]
      rw [hphi, hord, hspec, ih y hy z]
end H2Lmo
end

section
open Finset
namespace H2Masks
open H2Seg H2Small H2Mu H2Enum
noncomputable def lmap (f : ℕ → ℕ × ℕ) (l : List ℕ) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun a _ ih => f a :: ih) l
theorem lmap_eq (f : ℕ → ℕ × ℕ) (l : List ℕ) : lmap f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmap] at ih ⊢; rw [List.map_cons, ← ih]
def depthC (N m : ℕ) : ℕ := Nat.add (Nat.log2 (Nat.div N m)) 1
def cEntry (N m : ℕ) : ℕ × ℕ := (m, cpat m (depthC N m) N)
def mEntry (N m : ℕ) : ℕ × ℕ := (m, periodic m (depthC N m))
theorem depthC_spec {N m : ℕ} (hm : 0 < m) : N ≤ m * 2 ^ depthC N m := by
  have h1 := @Nat.lt_log2_self (N / m)
  have h2 := Nat.lt_mul_div_succ N hm
  show N ≤ m * 2 ^ (Nat.log2 (N / m) + 1)
  calc N ≤ m * (N / m + 1) := h2.le
    _ ≤ m * 2 ^ (Nat.log2 (N / m) + 1) := Nat.mul_le_mul_left m h1
theorem cEntry_valid {N m : ℕ} (hm : 0 < m) : ValidC N (cEntry N m) :=
  ⟨hm, depthC N m, depthC_spec hm, rfl⟩
theorem mEntry_valid {N m : ℕ} (hm : 0 < m) : ValidM N (mEntry N m) :=
  ⟨hm, depthC N m, depthC_spec hm, rfl⟩
noncomputable def sqPats (N s : ℕ) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ)) []
    (fun k ih => cEntry N (Nat.mul (Nat.add k 2) (Nat.add k 2)) :: ih) s
theorem mem_sqPats {N s : ℕ} {e : ℕ × ℕ} :
    e ∈ sqPats N s ↔ ∃ m, 2 ≤ m ∧ m < s + 2 ∧ e = cEntry N (m * m) := by
  induction s with
  | zero =>
    show e ∈ ([] : List (ℕ × ℕ)) ↔ _
    simp only [List.not_mem_nil, false_iff]; rintro ⟨m, h1, h2, _⟩; omega
  | succ s ih =>
    show e ∈ cEntry N ((s + 2) * (s + 2)) :: sqPats N s ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨m, h1, h2, h3⟩)
      · exact ⟨s + 2, by omega, by omega, h⟩
      · exact ⟨m, h1, by omega, h3⟩
    · rintro ⟨m, h1, h2, h3⟩
      rcases (show m = s + 2 ∨ m < s + 2 by omega) with h | h
      · left; rw [h3, h]
      · right; exact ⟨m, h1, h, h3⟩
noncomputable def sqMask (N s : ℕ) : ℕ := landFold (sqPats N s) (Nat.sub (Nat.pow 2 N) 2)
theorem testBit_sqMask {N s n : ℕ} (hn : n < N) (hs : ∀ m, m * m < N → m < s + 2) :
    (sqMask N s).testBit n = true ↔ (1 ≤ n ∧ Squarefree n) := by
  unfold sqMask
  rw [testBit_landFold hn _ _ (fun e he => by
    obtain ⟨m, h1, _, rfl⟩ := mem_sqPats.mp he
    exact cEntry_valid (by nlinarith))]
  have hb : (Nat.sub (Nat.pow 2 N) 2).testBit n = decide (1 ≤ n) := by
    show (2 ^ N - 2).testBit n = _
    have hN : 1 ≤ N := by omega
    have : 2 ^ N - 2 = 2 * (2 ^ (N - 1) - 1) := by
      have : 2 ^ N = 2 * 2 ^ (N - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hp : 1 ≤ 2 ^ (N - 1) := Nat.one_le_two_pow
      omega
    rw [this]
    rcases n with _ | n
    · simp [Nat.testBit_zero]
    · rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num),
        Nat.testBit_two_pow_sub_one]
      simp; omega
  rw [hb, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, (sqfree_iff (y := N - 1) h1 (by omega)).mpr fun m hm hmy hd => ?_⟩
    have := hs m (by omega)
    exact h2 _ (mem_sqPats.mpr ⟨m, hm, this, rfl⟩) hd
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun e he hd => ?_⟩
    obtain ⟨m, hm1, _, rfl⟩ := mem_sqPats.mp he
    have := (sqfree_iff (y := N - 1) h1 (by omega)).mp h2 m hm1
    exact this (le_trans (Nat.le_of_dvd (by omega) hd) (by omega)) hd
noncomputable def parMask (N : ℕ) (PL : List ℕ) : ℕ := xorFold (lmap (mEntry N) PL) 0
theorem testBit_parMask {N n : ℕ} {PL : List ℕ} (hn : n < N) (hpos : ∀ p ∈ PL, 0 < p) :
    (parMask N PL).testBit n = decide ((PL.filter (fun p => p ∣ n)).length % 2 = 1) := by
  unfold parMask
  rw [testBit_xorFold hn _ _ (fun e he => by
    rw [lmap_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact mEntry_valid (hpos p hp)), Nat.zero_testBit, Bool.false_xor, lmap_eq]
  congr 3
  rw [List.filter_map, List.length_map]
  rfl
noncomputable def negMask (y s : ℕ) (PL : List ℕ) : ℕ :=
  Nat.land (sqMask (Nat.add y 1) s) (parMask (Nat.add y 1) PL)
noncomputable def posMask (y s : ℕ) (PL : List ℕ) : ℕ :=
  Nat.xor (sqMask (Nat.add y 1) s) (negMask y s PL)
structure PrimeList (y : ℕ) (PL : List ℕ) : Prop where
  nodup : PL.Nodup
  mem : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y
theorem mu_of_bits {y n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (h1 : 1 ≤ n) (hy : n ≤ y)
    (hsq : Squarefree n) :
    ArithmeticFunction.moebius n =
      if (PL.filter (fun p => p ∣ n)).length % 2 = 1 then -1 else 1 := by
  rw [mu_eq (by omega) hsq, card_pf_eq hPL.nodup hPL.mem h1 hy]
  split_ifs with h
  · rw [← Nat.odd_iff] at h; exact h.neg_one_pow
  · have h' : (PL.filter (fun p => p ∣ n)).length % 2 = 0 := by omega
    rw [← Nat.even_iff] at h'; exact h'.neg_one_pow
theorem testBit_negMask {y s n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hn : n ≤ y) :
    (negMask y s PL).testBit n = true ↔
      (1 ≤ n ∧ Squarefree n ∧ ArithmeticFunction.moebius n = -1) := by
  have hpos : ∀ p ∈ PL, 0 < p := fun p hp => ((hPL.mem p).mp hp).1.pos
  unfold negMask
  show (sqMask (y + 1) s &&& parMask (y + 1) PL).testBit n = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_sqMask (by omega) hs,
    testBit_parMask (by omega) hpos, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, by rw [mu_of_bits hPL h1 hn h2, if_pos h3]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [mu_of_bits hPL h1 hn h2] at h3
    by_contra hc; rw [if_neg hc] at h3; norm_num at h3
theorem testBit_posMask {y s n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hn : n ≤ y) :
    (posMask y s PL).testBit n = true ↔
      (1 ≤ n ∧ Squarefree n ∧ ArithmeticFunction.moebius n = 1) := by
  have hpos : ∀ p ∈ PL, 0 < p := fun p hp => ((hPL.mem p).mp hp).1.pos
  unfold posMask negMask
  show (sqMask (y + 1) s ^^^ (sqMask (y + 1) s &&& parMask (y + 1) PL)).testBit n = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and, testBit_parMask (by omega) hpos]
  have hsq := testBit_sqMask (N := y + 1) (s := s) (n := n) (by omega) hs
  cases hb : (sqMask (y + 1) s).testBit n
  · simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, false_iff]
    rw [hb] at hsq
    rintro ⟨h1, h2, _⟩; exact absurd (hsq.mpr ⟨h1, h2⟩) (by simp)
  · rw [hb] at hsq
    obtain ⟨h1, h2⟩ := hsq.mp rfl
    rw [mu_of_bits hPL h1 hn h2]
    by_cases hc : (PL.filter (fun p => p ∣ n)).length % 2 = 1
    · simp [hc]
    · simp [hc, h1, h2]
theorem landFold_le : ∀ (L : List (ℕ × ℕ)) (s : ℕ), landFold L s ≤ s := by
  intro L
  induction L with
  | nil => intro s; exact le_rfl
  | cons e t ih => intro s; exact le_trans (ih _) Nat.and_le_left
theorem sqMask_lt (N s : ℕ) : sqMask N s < 2 ^ N := by
  unfold sqMask
  have := landFold_le (sqPats N s) (Nat.sub (Nat.pow 2 N) 2)
  have h2 : Nat.sub (Nat.pow 2 N) 2 < 2 ^ N := by
    show 2 ^ N - 2 < 2 ^ N
    have : 0 < 2 ^ N := by positivity
    omega
  omega
theorem negMask_lt (y s : ℕ) (PL : List ℕ) : negMask y s PL < 2 ^ (y + 1) :=
  lt_of_le_of_lt Nat.and_le_left (sqMask_lt _ _)
theorem posMask_lt (y s : ℕ) (PL : List ℕ) : posMask y s PL < 2 ^ (y + 1) :=
  Nat.xor_lt_two_pow (sqMask_lt _ _) (negMask_lt y s PL)
theorem mask_bit_le {m N n : ℕ} (hm : m < 2 ^ N) (h : m.testBit n = true) : n < N := by
  by_contra hc
  rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  exact Bool.false_ne_true h
theorem ord_eq {y s d : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (x : ℕ) :
    H2Lmo.Ord (y + 1) y x =
      ((enumAcc d (posMask y s PL) 0 []).map (fun n => ((x / n : ℕ) : ℤ))).sum -
      ((enumAcc d (negMask y s PL) 0 []).map (fun n => ((x / n : ℕ) : ℤ))).sum := by
  have hle : ∀ m, m < 2 ^ (y + 1) → m < 2 ^ 2 ^ d := fun m hm =>
    lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) hd)
  have hset : H2Lmo.SFP (· < y + 1) y = (Icc 1 y).filter Squarefree := by
    unfold H2Lmo.SFP
    apply filter_congr
    intro n hn
    simp only [mem_Icc] at hn
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, fun q hq => ?_⟩
      have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
      omega
  unfold H2Lmo.Ord
  rw [hset]
  have hsplit : ∀ n ∈ (Icc 1 y).filter Squarefree,
      ArithmeticFunction.moebius n * ((x / n : ℕ) : ℤ) =
        (if ArithmeticFunction.moebius n = 1 then ((x / n : ℕ) : ℤ) else 0) -
        (if ArithmeticFunction.moebius n = -1 then ((x / n : ℕ) : ℤ) else 0) := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    have hmu : ArithmeticFunction.moebius n = 1 ∨ ArithmeticFunction.moebius n = -1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hn.2]
      exact neg_one_pow_eq_or ℤ _
    rcases hmu with h | h <;> simp [h]
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_filter, ← sum_filter]
  congr 1
  · apply sum_enum (hle _ (posMask_lt y s PL))
    intro n
    simp only [mem_filter, mem_Icc, Nat.sub_zero, zero_le, true_and]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact (testBit_posMask hPL hs h2).mpr ⟨h1, h3, h4⟩
    · intro h
      have hn := mask_bit_le (posMask_lt y s PL) h
      obtain ⟨h1, h3, h4⟩ := (testBit_posMask hPL hs (by omega)).mp h
      exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩
  · apply sum_enum (hle _ (negMask_lt y s PL))
    intro n
    simp only [mem_filter, mem_Icc, Nat.sub_zero, zero_le, true_and]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact (testBit_negMask hPL hs h2).mpr ⟨h1, h3, h4⟩
    · intro h
      have hn := mask_bit_le (negMask_lt y s PL) h
      obtain ⟨h1, h3, h4⟩ := (testBit_negMask hPL hs (by omega)).mp h
      exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩
noncomputable def roughMask (N : ℕ) (L : List ℕ) : ℕ :=
  landFold (lmap (cEntry N) L) (Nat.sub (Nat.pow 2 N) 1)
theorem testBit_roughMask {N n : ℕ} {L : List ℕ} (hn : n < N) (hpos : ∀ p ∈ L, 0 < p) :
    (roughMask N L).testBit n = true ↔ ∀ p ∈ L, ¬ p ∣ n := by
  unfold roughMask
  rw [testBit_landFold hn _ _ (fun e he => by
    rw [lmap_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact cEntry_valid (hpos p hp))]
  rw [show Nat.sub (Nat.pow 2 N) 1 = 2 ^ N - 1 from rfl, Nat.testBit_two_pow_sub_one, lmap_eq]
  simp [hn, cEntry]
theorem roughMask_lt (N : ℕ) (L : List ℕ) : roughMask N L < 2 ^ N := by
  unfold roughMask
  have := landFold_le (lmap (cEntry N) L) (Nat.sub (Nat.pow 2 N) 1)
  have h2 : Nat.sub (Nat.pow 2 N) 1 < 2 ^ N := by
    show 2 ^ N - 1 < 2 ^ N
    have : 0 < 2 ^ N := by positivity
    omega
  omega
theorem sum_modEq {M : ℤ} (t : Finset ℕ) (f g : ℕ → ℤ) (h : ∀ i ∈ t, f i ≡ g i [ZMOD M]) :
    ∑ i ∈ t, f i ≡ ∑ i ∈ t, g i [ZMOD M] := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a t)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))
noncomputable def leafMask (sgn rough : ℕ) (r y : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land sgn rough) (Nat.add (Nat.div y r) 1)
theorem inner_eq {y s d r x M : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (hr : r.Prime) (hry : r ≤ y)
    (F : ℕ → ℕ) (hF : ∀ n, y / r < n → n ≤ y → (F n : ℤ) ≡ (H2Phi.Φ (x / (n * r)) r : ℤ) [ZMOD M]) :
    H2Lmo.Inner r (y + 1) y x ≡
      ((enumAcc d (leafMask (posMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) r y)
          (y / r + 1) []).map (fun n => (F n : ℤ))).sum -
      ((enumAcc d (leafMask (negMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) r y)
          (y / r + 1) []).map (fun n => (F n : ℤ))).sum [ZMOD M] := by
  set R := roughMask (y + 1) (PL.filter (· ≤ r)) with hR
  have hpos : ∀ p ∈ PL.filter (· ≤ r), 0 < p := fun p hp =>
    ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos
  have hRbit : ∀ n, 1 ≤ n → n ≤ y → (R.testBit n = true ↔ ∀ q ∈ n.primeFactors, r < q) := by
    intro n h1 hn
    rw [hR, testBit_roughMask (by generalize y / r = Q at *; omega) hpos]
    constructor
    · intro h q hq
      by_contra hc
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hqy : q ≤ y := le_trans (Nat.le_of_dvd (by generalize y / r = Q at *; omega) hqd) hn
      exact h q (List.mem_filter.mpr ⟨(hPL.mem q).mpr ⟨hqp, hqy⟩, by simp; omega⟩) hqd
    · intro h p hp hpd
      obtain ⟨hpl, hpr⟩ := List.mem_filter.mp hp
      have hpp := ((hPL.mem p).mp hpl).1
      have := h p (Nat.mem_primeFactors.mpr ⟨hpp, hpd, by generalize y / r = Q at *; omega⟩)
      simp at hpr; omega
  have hlt : ∀ sg, sg < 2 ^ (y + 1) → leafMask sg R r y < 2 ^ 2 ^ d := by
    intro sg hsg
    unfold leafMask
    show (sg &&& R) >>> (y / r + 1) < _
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt Nat.and_le_left
      (lt_of_lt_of_le hsg (Nat.pow_le_pow_right (by norm_num) hd)))
  have hbit : ∀ sg n, y / r + 1 ≤ n → ((leafMask sg R r y).testBit (n - (y / r + 1)) =
      (sg.testBit n && R.testBit n)) := by
    intro sg n hn
    unfold leafMask
    show ((sg &&& R) >>> (y / r + 1)).testBit _ = _
    rw [Nat.testBit_shiftRight, Nat.testBit_and, show y / r + 1 + (n - (y / r + 1)) = n by generalize y / r = Q at *; omega]
  have hmem : ∀ n, n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r) ↔
      (y / r + 1 ≤ n ∧ n ≤ y ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors, r < q) := by
    intro n
    simp only [H2Lmo.SFP, mem_filter, mem_Icc]
    have hdiv : y < n * r ↔ y / r + 1 ≤ n := by
      rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hr.pos]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      exact ⟨hdiv.mp h5, h2, h3, fun q hq => (h4 q hq).1⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨by generalize y / r = Q at *; omega, h2⟩, h3, fun q hq => ⟨h4 q hq, ?_⟩⟩, hdiv.mpr h1⟩
      have := Nat.le_of_dvd (by generalize y / r = Q at *; omega) (Nat.dvd_of_mem_primeFactors hq); omega
  unfold H2Lmo.Inner
  rw [← sum_filter]
  have hsplit : ∀ n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r),
      ArithmeticFunction.moebius n * ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) =
        (if ArithmeticFunction.moebius n = 1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) -
        (if ArithmeticFunction.moebius n = -1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) := by
    intro n hn
    have hsq := ((hmem n).mp hn).2.2.1
    have hmu : ArithmeticFunction.moebius n = 1 ∨ ArithmeticFunction.moebius n = -1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      exact neg_one_pow_eq_or ℤ _
    rcases hmu with h | h <;> simp [h]
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_filter, ← sum_filter]
  refine Int.ModEq.sub ?_ ?_
  · rw [← sum_enum (hlt _ (posMask_lt y s PL)) (s := ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter
      (fun n => y < n * r)).filter (fun n => ArithmeticFunction.moebius n = 1))]
    · exact Int.ModEq.symm (sum_modEq _ _ _ (fun n hn => by
          obtain ⟨h1, h2, _, _⟩ := (hmem n).mp (mem_filter.mp hn).1
          exact hF n (by generalize y / r = Q at *; omega) h2))
    · intro n
      rw [mem_filter, hmem]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, ?_⟩
        rw [hbit _ n h1, Bool.and_eq_true, testBit_posMask hPL hs h2, hRbit n (by generalize y / r = Q at *; omega) h2]
        exact ⟨⟨by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
      · rintro ⟨h1, h2⟩
        rw [hbit _ n h1, Bool.and_eq_true] at h2
        have hny := mask_bit_le (posMask_lt y s PL) h2.1
        rw [testBit_posMask hPL hs (by generalize y / r = Q at *; omega), hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2
        exact ⟨⟨h1, by generalize y / r = Q at *; omega, h2.1.2.1, h2.2⟩, h2.1.2.2⟩
  · rw [← sum_enum (hlt _ (negMask_lt y s PL)) (s := ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter
      (fun n => y < n * r)).filter (fun n => ArithmeticFunction.moebius n = -1))]
    · exact Int.ModEq.symm (sum_modEq _ _ _ (fun n hn => by
          obtain ⟨h1, h2, _, _⟩ := (hmem n).mp (mem_filter.mp hn).1
          exact hF n (by generalize y / r = Q at *; omega) h2))
    · intro n
      rw [mem_filter, hmem]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, ?_⟩
        rw [hbit _ n h1, Bool.and_eq_true, testBit_negMask hPL hs h2, hRbit n (by generalize y / r = Q at *; omega) h2]
        exact ⟨⟨by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
      · rintro ⟨h1, h2⟩
        rw [hbit _ n h1, Bool.and_eq_true] at h2
        have hny := mask_bit_le (negMask_lt y s PL) h2.1
        rw [testBit_negMask hPL hs (by generalize y / r = Q at *; omega), hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2
        exact ⟨⟨h1, by generalize y / r = Q at *; omega, h2.1.2.1, h2.2⟩, h2.1.2.2⟩
noncomputable def leafMaskR (sgn rough a b : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (Nat.land sgn rough) a) (Nat.pow 2 (Nat.sub b a))
noncomputable def InnerR (r k y z a b : ℕ) : ℤ :=
  ∑ n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < k) y).filter (fun n => a ≤ n ∧ n < b),
    if y < n * r then ArithmeticFunction.moebius n * ((H2Phi.Φ (z / (n * r)) r : ℕ) : ℤ) else 0
theorem inner_range_eq {y s d r x M : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (hr : r.Prime)
    {a b : ℕ} (ha : y / r + 1 ≤ a) (hb : b ≤ y + 1)
    (F : ℕ → ℕ) (hF : ∀ n, a ≤ n → n < b → (F n : ℤ) ≡ (H2Phi.Φ (x / (n * r)) r : ℤ) [ZMOD M]) :
    InnerR r (y + 1) y x a b ≡
      ((enumAcc d (leafMaskR (posMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) a b)
          a []).map (fun n => (F n : ℤ))).sum -
      ((enumAcc d (leafMaskR (negMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) a b)
          a []).map (fun n => (F n : ℤ))).sum [ZMOD M] := by
  set R := roughMask (y + 1) (PL.filter (· ≤ r)) with hR
  have hpos : ∀ p ∈ PL.filter (· ≤ r), 0 < p := fun p hp =>
    ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos
  have hRbit : ∀ n, 1 ≤ n → n ≤ y → (R.testBit n = true ↔ ∀ q ∈ n.primeFactors, r < q) := by
    intro n h1 hn
    rw [hR, testBit_roughMask (by generalize y / r = Q at *; omega) hpos]
    constructor
    · intro h q hq
      by_contra hc
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hqy : q ≤ y := le_trans (Nat.le_of_dvd (by generalize y / r = Q at *; omega) hqd) hn
      exact h q (List.mem_filter.mpr ⟨(hPL.mem q).mpr ⟨hqp, hqy⟩, by simp; omega⟩) hqd
    · intro h p hp hpd
      obtain ⟨hpl, hpr⟩ := List.mem_filter.mp hp
      have hpp := ((hPL.mem p).mp hpl).1
      have := h p (Nat.mem_primeFactors.mpr ⟨hpp, hpd, by generalize y / r = Q at *; omega⟩)
      simp at hpr; omega
  have hlt : ∀ sg, leafMaskR sg R a b < 2 ^ 2 ^ d := by
    intro sg
    unfold leafMaskR
    show ((sg &&& R) >>> a) % 2 ^ (b - a) < _
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by generalize y / r = Q at *; omega))
  have hbit : ∀ sg n, a ≤ n → ((leafMaskR sg R a b).testBit (n - a) =
      (decide (n < b) && sg.testBit n && R.testBit n)) := by
    intro sg n hn
    unfold leafMaskR
    show (((sg &&& R) >>> a) % 2 ^ (b - a)).testBit _ = _
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_and, show a + (n - a) = n by generalize y / r = Q at *; omega]
    have : (n - a < b - a) ↔ n < b := by generalize y / r = Q at *; omega
    simp only [this, Bool.and_assoc]
  have hdiv : ∀ n, a ≤ n → y < n * r := by
    intro n hn
    have := (Nat.div_lt_iff_lt_mul hr.pos).mp (show y / r < n by generalize y / r = Q at *; omega)
    linarith
  have hmem : ∀ n, n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => a ≤ n ∧ n < b) ↔
      (a ≤ n ∧ n < b ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors, r < q) := by
    intro n
    simp only [H2Lmo.SFP, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
      exact ⟨h5, h6, h3, fun q hq => (h4 q hq).1⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨by generalize y / r = Q at *; omega, by generalize y / r = Q at *; omega⟩, h3, fun q hq => ⟨h4 q hq, ?_⟩⟩, h1, h2⟩
      have := Nat.le_of_dvd (by generalize y / r = Q at *; omega) (Nat.dvd_of_mem_primeFactors hq); omega
  unfold InnerR
  have hsplit : ∀ n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => a ≤ n ∧ n < b),
      (if y < n * r then ArithmeticFunction.moebius n * ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) =
        (if ArithmeticFunction.moebius n = 1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) -
        (if ArithmeticFunction.moebius n = -1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) := by
    intro n hn
    obtain ⟨h1, _, hsq, _⟩ := (hmem n).mp hn
    rw [if_pos (hdiv n h1)]
    have hmu : ArithmeticFunction.moebius n = 1 ∨ ArithmeticFunction.moebius n = -1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      exact neg_one_pow_eq_or ℤ _
    rcases hmu with h | h <;> simp [h]
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_filter, ← sum_filter]
  refine Int.ModEq.sub ?_ ?_
  · rw [← sum_enum (hlt _) (s := ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter
      (fun n => a ≤ n ∧ n < b)).filter (fun n => ArithmeticFunction.moebius n = 1))]
    · exact Int.ModEq.symm (sum_modEq _ _ _ (fun n hn => by
          obtain ⟨h1, h2, _, _⟩ := (hmem n).mp (mem_filter.mp hn).1
          exact hF n h1 h2))
    · intro n
      rw [mem_filter, hmem]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, ?_⟩
        rw [hbit _ n h1, Bool.and_eq_true, Bool.and_eq_true, testBit_posMask hPL hs (by generalize y / r = Q at *; omega),
          hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)]
        exact ⟨⟨by simpa using h2, by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
      · rintro ⟨h1, h2⟩
        rw [hbit _ n h1, Bool.and_eq_true, Bool.and_eq_true] at h2
        obtain ⟨⟨h2a, h2b⟩, h2c⟩ := h2
        have hnb : n < b := by simpa using h2a
        rw [testBit_posMask hPL hs (by generalize y / r = Q at *; omega), ] at h2b
        rw [hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2c
        exact ⟨⟨h1, hnb, h2b.2.1, h2c⟩, h2b.2.2⟩
  · rw [← sum_enum (hlt _) (s := ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter
      (fun n => a ≤ n ∧ n < b)).filter (fun n => ArithmeticFunction.moebius n = -1))]
    · exact Int.ModEq.symm (sum_modEq _ _ _ (fun n hn => by
          obtain ⟨h1, h2, _, _⟩ := (hmem n).mp (mem_filter.mp hn).1
          exact hF n h1 h2))
    · intro n
      rw [mem_filter, hmem]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, ?_⟩
        rw [hbit _ n h1, Bool.and_eq_true, Bool.and_eq_true, testBit_negMask hPL hs (by generalize y / r = Q at *; omega),
          hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)]
        exact ⟨⟨by simpa using h2, by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
      · rintro ⟨h1, h2⟩
        rw [hbit _ n h1, Bool.and_eq_true, Bool.and_eq_true] at h2
        obtain ⟨⟨h2a, h2b⟩, h2c⟩ := h2
        have hnb : n < b := by simpa using h2a
        rw [testBit_negMask hPL hs (by generalize y / r = Q at *; omega)] at h2b
        rw [hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2c
        exact ⟨⟨h1, hnb, h2b.2.1, h2c⟩, h2b.2.2⟩
theorem innerR_split {r k y z a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    InnerR r k y z a b + InnerR r k y z b c = InnerR r k y z a c := by
  unfold InnerR
  rw [← sum_union]
  · congr 1; ext n; simp only [mem_filter, mem_union]; constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨h1, by omega, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases hn : n < b
      · exact Or.inl ⟨h1, h2, hn⟩
      · exact Or.inr ⟨h1, by omega, h3⟩
  · rw [disjoint_left]; intro n h1 h2; simp only [mem_filter] at h1 h2; omega
theorem innerR_full {r y z : ℕ} (hr : 0 < r) :
    InnerR r (y + 1) y z (y / r + 1) (y + 1) = H2Lmo.Inner r (y + 1) y z := by
  unfold InnerR H2Lmo.Inner
  rw [sum_filter]
  apply sum_congr rfl
  intro n hn
  simp only [H2Lmo.SFP, mem_filter, mem_Icc] at hn
  by_cases h : y / r + 1 ≤ n
  · rw [if_pos ⟨h, by omega⟩]
  · rw [if_neg (fun h' => h h'.1)]
    have : ¬ y < n * r := by
      intro hlt
      have := (Nat.div_lt_iff_lt_mul hr).mpr hlt
      omega
    rw [if_neg this]
end H2Masks
end

section
open Finset
namespace H2Primes
open H2Glue H2Enum H2Seg H2Count H2Demo H2Masks
noncomputable def lmapN (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun a _ ih => f a :: ih) l
theorem lmapN_eq (f : ℕ → ℕ) (l : List ℕ) : lmapN f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmapN] at ih ⊢; rw [List.map_cons, ← ih]
noncomputable def primesE (S k a b d : ℕ) : List ℕ :=
  lmapN (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
    (enumAcc d (Nat.mod (Nat.shiftRight (oddTab S k) (Nat.div a 2))
      (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2)))) 0 [])
theorem primesE_spec {S k a b d : ℕ} (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2)
    (hS : b / 2 ≤ S) (hd : b / 2 - a / 2 ≤ 2 ^ d) :
    (primesE S k a b d).Nodup ∧ ∀ p, p ∈ primesE S k a b d ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  set m := (oddTab S k >>> lo) % 2 ^ len with hm
  have hlt : m < 2 ^ 2 ^ d :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hd)
  have hspec := enumAcc_spec d m 0 [] hlt
  have hnd := (enumAcc_nodup d m 0 [] hlt List.nodup_nil (by simp)).1
  have heq : primesE S k a b d = (enumAcc d m 0 []).map (fun j => 2 * (lo + j) + 1) := by
    unfold primesE; rw [lmapN_eq]; rfl
  rw [heq]
  refine ⟨hnd.map (fun i j h => by simp at h; omega), ?_⟩
  intro p
  have hmem := mem_primesIn hk hka hb hS p
  unfold primesIn at hmem
  rw [List.mem_map] at hmem ⊢
  rw [← hmem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [hspec] at hj
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false] at hj
    have hlt2 : m < 2 ^ len := Nat.mod_lt _ (by positivity)
    obtain ⟨hm', -, -⟩ := H2Bits.bitsDesc_spec len m hlt2
    exact (hm' j).mpr hj
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [hspec]
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false]
    have hlt2 : m < 2 ^ len := Nat.mod_lt _ (by positivity)
    obtain ⟨hm', -, -⟩ := H2Bits.bitsDesc_spec len m hlt2
    exact (hm' j).mp hj
theorem range_append {l1 l2 : List ℕ} {a b c : ℕ}
    (h1 : l1.Nodup ∧ ∀ p, p ∈ l1 ↔ p.Prime ∧ a ≤ p ∧ p < b)
    (h2 : l2.Nodup ∧ ∀ p, p ∈ l2 ↔ p.Prime ∧ b ≤ p ∧ p < c) (hab : a ≤ b) (hbc : b ≤ c) :
    (l1 ++ l2).Nodup ∧ ∀ p, p ∈ l1 ++ l2 ↔ p.Prime ∧ a ≤ p ∧ p < c := by
  refine ⟨List.nodup_append.mpr ⟨h1.1, h2.1, ?_⟩, ?_⟩
  · intro p hp q hq hpq
    have := ((h1.2 p).mp hp).2.2; have := ((h2.2 q).mp hq).2.1; omega
  · intro p
    rw [List.mem_append, h1.2, h2.2]
    constructor
    · rintro (⟨h, h3, h4⟩ | ⟨h, h3, h4⟩) <;> exact ⟨h, by omega, by omega⟩
    · rintro ⟨h, h3, h4⟩
      by_cases hpb : p < b
      · exact Or.inl ⟨h, h3, hpb⟩
      · exact Or.inr ⟨h, by omega, h4⟩
theorem small_primes (b : ℕ) (l : List ℕ) (hb : b ≤ 64)
    (h : ∀ p < 64, (p ∈ l ↔ (Nat.Prime p ∧ 2 ≤ p ∧ p < b))) (hl : ∀ p ∈ l, p < 64)
    (hnd : l.Nodup) :
    l.Nodup ∧ ∀ p, p ∈ l ↔ p.Prime ∧ 2 ≤ p ∧ p < b := by
  refine ⟨hnd, fun p => ?_⟩
  by_cases hp : p < 64
  · exact h p hp
  · constructor
    · intro hm; exact absurd (hl p hm) hp
    · rintro ⟨_, _, h3⟩; omega
theorem toPrimeList {y : ℕ} {l : List ℕ}
    (h : l.Nodup ∧ ∀ p, p ∈ l ↔ p.Prime ∧ 2 ≤ p ∧ p < y + 1) : PrimeList y l :=
  ⟨h.1, fun p => by rw [h.2]; constructor
                    · rintro ⟨h1, _, h3⟩; exact ⟨h1, by omega⟩
                    · rintro ⟨h1, h3⟩; exact ⟨h1, h1.two_le, by omega⟩⟩
end H2Primes
end

section
open Finset
namespace H2SegT
open H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes
noncomputable def primePats (S : ℕ) (PL : List ℕ) : List (ℕ × ℕ) :=
  lmap (fun p => (p, cpat p (depthOf S p) (Nat.add S p)))
    (PL.filter (fun p => Nat.beq (Nat.mod p 2) 1))
theorem mem_primePats {S : ℕ} {PL : List ℕ} {e : ℕ × ℕ} (he : e ∈ primePats S PL) :
    ∃ p ∈ PL, p % 2 = 1 ∧ e = (p, cpat p (depthOf S p) (Nat.add S p)) := by
  unfold primePats at he
  rw [lmap_eq] at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
  exact ⟨p, h1, Nat.eq_of_beq_eq_true h2, rfl⟩
theorem primePats_valid {S : ℕ} {PL : List ℕ} : ∀ e ∈ primePats S PL, ValidPat S e := by
  intro e he
  obtain ⟨p, _, hodd, rfl⟩ := mem_primePats he
  refine ⟨hodd, depthOf S p, ?_, rfl⟩
  have hp : 0 < p := by omega
  have h1 := @Nat.lt_log2_self ((S + p) / p)
  have h2 := Nat.lt_mul_div_succ (S + p) hp
  show S + p ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1)
  calc S + p ≤ p * ((S + p) / p + 1) := h2.le
    _ ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1) := Nat.mul_le_mul_left p h1
theorem primePats_complete {S k : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k) :
    Complete k (primePats S PL) := by
  constructor
  · intro e he
    obtain ⟨p, hp, hodd, rfl⟩ := mem_primePats he
    have := (hPL.mem p).mp hp
    have h2 := this.1.two_le
    exact ⟨by omega, by omega⟩
  · intro p hp h3 hk'
    refine ⟨(p, cpat p (depthOf S p) (Nat.add S p)), ?_, rfl⟩
    unfold primePats; rw [lmap_eq]
    apply List.mem_map.mpr
    refine ⟨p, List.mem_filter.mpr ⟨(hPL.mem p).mpr ⟨hp, by omega⟩, ?_⟩, rfl⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    exact Nat.beq_eq.mpr hodd
noncomputable def segTab (A S : ℕ) (PL : List ℕ) : ℕ :=
  sieveSeg A S (primePats S PL) (Nat.sub (Nat.pow 2 S) 1)
def Fc (k n : ℕ) : ℕ := ((range n).filter (fun i => Surv k (2 * i + 1))).card
theorem Fc_seg {A S t k W g M : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k)
    (ht : t ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    Fc k (A + t) ≡ Fc k A + classSum (segTab A S PL % 2 ^ t) g W g [MOD M] := by
  have hc := seg_count (A := A) (S := S) (t := t) hk ht primePats_valid
    (primePats_complete (S := S) hPL hk) (g * 2 ^ W) hW
  have hcs := classSum_count (s := sieveSeg A S (primePats S PL) (2 ^ S - 1) % 2 ^ t)
    (W := W) hg hgM
  rw [hc] at hcs
  have hsplit : Fc k (A + t) = Fc k A +
      ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))).card := by
    unfold Fc
    have hr : range (A + t) = range A ∪ Ico A (A + t) := by
      ext i; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd : Disjoint (range A) (Ico A (A + t)) := by
      rw [disjoint_left]; intro i h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [hr, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
  rw [hsplit]
  exact Nat.ModEq.add_left _ hcs.symm
theorem phi_Fc {z k : ℕ} (hk : 3 ≤ k) : Φ z k = Fc k ((z + 1) / 2) := phi_odd hk
theorem surv_mono {k k' n : ℕ} (hkk : k ≤ k') (h : Surv k' n) : Surv k n :=
  fun m hm h2 => h m (by omega) h2
theorem surv_eq_of_prime_range {k Y m : ℕ} (hk : 2 ≤ k) (hkY : k ≤ Y) (hYm : Y ≤ m) (hm : m < k ^ 2) :
    Surv k m ↔ Surv Y m := by
  constructor
  · intro h
    have hp := (H2Glue.surv_prime hk (by omega) hm).mp h
    intro d hd h2 hdd
    rcases (Nat.dvd_prime hp).mp hdd with c | c <;> omega
  · exact surv_mono hkY
theorem Fc_seg_lo {A S t k Y W g M : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k)
    (hkY : k ≤ Y) (hA : Y ≤ 2 * A + 1) (hend : 2 * (A + S) < k ^ 2)
    (ht : t ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    Fc Y (A + t) ≡ Fc Y A + classSum (segTab A S PL % 2 ^ t) g W g [MOD M] := by
  have hc := seg_count (A := A) (S := S) (t := t) hk ht primePats_valid
    (primePats_complete (S := S) hPL hk) (g * 2 ^ W) hW
  have hcs := classSum_count (s := sieveSeg A S (primePats S PL) (2 ^ S - 1) % 2 ^ t)
    (W := W) hg hgM
  rw [hc] at hcs
  have hsame : ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))) =
      ((Ico A (A + t)).filter (fun i => Surv Y (2 * i + 1))) := by
    apply filter_congr
    intro i hi
    simp only [mem_Ico] at hi
    exact surv_eq_of_prime_range (by omega) hkY (by omega) (by nlinarith)
  rw [hsame] at hcs
  have hsplit : Fc Y (A + t) = Fc Y A +
      ((Ico A (A + t)).filter (fun i => Surv Y (2 * i + 1))).card := by
    unfold Fc
    have hr : range (A + t) = range A ∪ Ico A (A + t) := by
      ext i; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd : Disjoint (range A) (Ico A (A + t)) := by
      rw [disjoint_left]; intro i h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [hr, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
  rw [hsplit]
  exact Nat.ModEq.add_left _ hcs.symm
theorem Fc_seg_gen {A S t k Y W g M : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k)
    (hcase : k = Y ∨ (k ≤ Y ∧ Y ≤ 2 * A + 1 ∧ 2 * (A + S) < k ^ 2))
    (ht : t ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    Fc Y (A + t) ≡ Fc Y A + classSum (segTab A S PL % 2 ^ t) g W g [MOD M] := by
  rcases hcase with rfl | ⟨h1, h2, h3⟩
  · exact Fc_seg hPL hk ht hW hg hgM
  · exact Fc_seg_lo hPL hk h1 h2 h3 ht hW hg hgM
theorem primeList_filter {y z : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hz : z ≤ y) :
    PrimeList z (PL.filter (fun p => Nat.ble p z)) := by
  constructor
  · exact hPL.nodup.filter _
  · intro p
    rw [List.mem_filter, hPL.mem, Nat.ble_eq]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
end H2SegT
end

section
open Finset H2Seg H2SegT H2Count H2SegG H2PrefixProduct H2Masks H2Demo
namespace H2PackedRank
def entry (S g p : ℕ) : ℕ × ℕ :=
  (p, cpat (Nat.mul g p) (depthOf S p) (Nat.mul g (Nat.add S p)))
noncomputable def pats (S g : ℕ) (PL : List ℕ) :=
  lmap (entry S g) (PL.filter fun p => Nat.beq (Nat.mod p 2) 1)
theorem valid {S g : ℕ} {PL : List ℕ} : ∀ e ∈ pats S g PL, ValidPatG S g e := by
  intro e he
  unfold pats at he
  rw [lmap_eq] at he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  obtain ⟨_,h⟩ := List.mem_filter.mp hp
  have ho : p % 2 = 1 := Nat.eq_of_beq_eq_true h
  refine ⟨ho,depthOf S p,?_,rfl⟩
  have hp : 0 < p := by omega
  have ha := Nat.lt_mul_div_succ (S+p) hp
  have hb := @Nat.lt_log2_self ((S+p)/p)
  change g*(S+p) ≤ g*p*2^(Nat.log2 ((S+p)/p)+1)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left g (ha.le.trans (Nat.mul_le_mul_left p hb))
theorem complete {S g k : ℕ} {PL : List ℕ} (hp : PrimeList (k-1) PL) (hk : 3 ≤ k) :
    Complete k (pats S g PL) := by
  unfold pats
  rw [lmap_eq]
  constructor
  · intro e he
    obtain ⟨p,hpMem,rfl⟩ := List.mem_map.mp he
    obtain ⟨h,hodd⟩ := List.mem_filter.mp hpMem
    obtain ⟨hpr,hlt⟩ := (hp.mem p).mp h
    have := hpr.two_le
    have ho : p % 2 = 1 := Nat.eq_of_beq_eq_true hodd
    change 3 ≤ p ∧ p < k
    omega
  · intro p hpr h3 hlt
    refine ⟨entry S g p, List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨(hp.mem p).mpr ⟨hpr,by omega⟩,?_⟩,rfl⟩,rfl⟩
    exact Nat.beq_eq.mpr (hpr.eq_two_or_odd.resolve_left (by omega))
noncomputable def tab (A d g : ℕ) (PL : List ℕ) :=
  sieveSegG A (Nat.pow 2 d) g (pats (Nat.pow 2 d) g PL) (periodic g d)
private theorem bit_one {b : ℕ} (hb : b ≠ 0) : (1 : ℕ).testBit b = false :=
  Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) hb)
theorem field {A d g k : ℕ} {PL : List ℕ} (hk : 3 ≤ k) (hg : 0 < g)
    (hPL : PrimeList (k-1) PL) {j : ℕ} (hj : j < 2^d) :
    tab A d g PL / (2^g)^j % 2^g = if Surv k (2*(A+j)+1) then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hb : b < g
  · simp only [hb, decide_true, Bool.true_and]
    have hlim : g*j+b < g*2^d := by
      calc
        g*j+b < g*(j+1) := by rw [Nat.mul_succ]; omega
        _ ≤ _ := Nat.mul_le_mul_left g hj
    have he := testBit_sieveSegG (A := A) hg (pats (2^d) g PL) (periodic g d)
      valid (g*j+b) hlim
    rw [testBit_full hg] at he
    by_cases h0 : b = 0
    · subst b
      simp only [Nat.add_zero, dvd_mul_right, Nat.mul_div_cancel_left _ hg,
        true_implies, true_and, hlim] at he
      rw [surv_iff hk (by omega) (complete hPL hk)] at he
      have hjg := Nat.mul_lt_mul_of_pos_left hj hg
      simp only [hjg, and_self, true_and] at he
      by_cases hs : Surv k (2*(A+j)+1)
      · simpa [hs, tab] using he.mpr hs
      · simpa [hs, tab] using Bool.eq_false_iff.mpr (fun h => hs (he.mp h))
    · have hnd : ¬g ∣ g*j+b := by
        rw [Nat.dvd_add_right (dvd_mul_right g j)]
        exact fun h => (Nat.le_of_dvd (by omega) h).not_gt hb
      have hfalse := Bool.eq_false_iff.mpr (fun h => hnd (he.mp h).1.2)
      simpa [tab, bit_one h0, hfalse] using
        (show false = (if Surv k (2*(A+j)+1) then 1 else 0 : ℕ).testBit b by
          split <;> simp [bit_one h0])
  · have hb0 : b ≠ 0 := by omega
    simp only [hb, decide_false, Bool.false_and]
    split <;> simp [bit_one hb0]
noncomputable def packed (A d g : ℕ) (PL : List ℕ) : ℕ :=
  Nat.mul (tab A d g PL)
    (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul g (Nat.pow 2 d))) 1) (Nat.sub (Nat.pow 2 g) 1))
def atField (v g j : ℕ) := Nat.mod (Nat.shiftRight v (Nat.mul g j)) (Nat.pow 2 g)
theorem count_prefix {A d g k : ℕ} {PL : List ℕ} (hk : 3 ≤ k) (hd : d < g)
    (hPL : PrimeList (k-1) PL) {j : ℕ} (hj : j < 2^d) :
    Fc k (A+(j+1)) = Fc k A + atField (packed A d g PL) g j := by
  let f := fun i => if Surv k (2*(A+i)+1) then 1 else 0
  have hb : ∀ i < 2^d, pre f i < 2^g := by
    intro i hi
    have hle : pre f i ≤ ∑ _a ∈ range (i+1), 1 := by
      apply sum_le_sum
      intro a _
      dsimp [f]
      split <;> decide
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at hle
    exact lt_of_le_of_lt (hle.trans hi) (Nat.pow_lt_pow_right (by decide) hd)
  have hf := prefix_field (t := tab A d g PL) (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : g ≠ 0))
    hj f (fun _ hj => field hk (by omega) hPL hj) hb
  have hev : atField (packed A d g PL) g j = pre f j := by
    change ((tab A d g PL * ((2^(g*2^d)-1)/(2^g-1))) >>> (g*j)) % 2^g = _
    rw [Nat.shiftRight_eq_div_pow]
    simpa only [← pow_mul] using hf
  rw [hev]
  unfold Fc pre
  simp only [card_filter]
  rw [sum_range_add]
end H2PackedRank
end

section
open H2Glue H2Enum H2Masks H2Primes
namespace H2TargetOrd
noncomputable def primes (y : ℕ) : List ℕ :=
  [2,3,5,7,11,13] ++ primesE 128 14 14 177 7 ++ primesE 16384 177 177 (y+1) 14
theorem primes_ok {y : ℕ} (ha : 177 ≤ y + 1) (hb : y ≤ 31110) : PrimeList y (primes y) := by
  apply toPrimeList
  refine range_append (range_append (small_primes 14 _ (by norm_num) (by decide) (by decide) (by decide))
    (primesE_spec (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num))
    (primesE_spec (by norm_num) le_rfl (by norm_num; omega) (by omega) (by norm_num; omega)) (by norm_num) ha
theorem lsum_cast (f : ℕ → ℕ) (l : List ℕ) :
    ((lsum f l : ℕ) : ℤ) = (l.map (fun a => (f a : ℤ))).sum := by
  rw [lsum_eq]
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]
end H2TargetOrd
end


section
open H2Phi H2Lmo H2Masks H2Enum H2Glue H2TargetOrd H2Primes
namespace H2Levels
def f2 (z : ℕ) := z
theorem ok2 (z : ℕ) : f2 z = Φ z 2 := (phi_le_two z 2 (by decide)).symm
def f3 (z : ℕ) := Nat.sub (f2 z) (f2 (Nat.div z 2))
theorem ok3 (z : ℕ) : f3 z = Φ z 3 := by
  have h := phi_succ_of_prime (p := 2) (by decide) z
  unfold f3
  rw [ok2, ok2]
  change Φ z 2 - Φ (z / 2) 2 = Φ z 3
  rw [← h, Nat.add_sub_cancel]
def f5 (z : ℕ) := Nat.sub (f3 z) (f3 (Nat.div z 3))
theorem ok5 (z : ℕ) : f5 z = Φ z 5 := by
  have h := phi_succ_of_prime (p := 3) (by decide) z
  rw [← phi_succ_of_not_prime (k := 4) (by decide) z] at h
  unfold f5
  rw [ok3, ok3]
  change Φ z 3 - Φ (z / 3) 3 = Φ z 5
  rw [← h, Nat.add_sub_cancel]
def f7 (z : ℕ) := Nat.sub (f5 z) (f5 (Nat.div z 5))
theorem ok7 (z : ℕ) : f7 z = Φ z 7 := by
  have h := phi_succ_of_prime (p := 5) (by decide) z
  rw [← phi_succ_of_not_prime (k := 6) (by decide) z] at h
  unfold f7
  rw [ok5, ok5]
  change Φ z 5 - Φ (z / 5) 5 = Φ z 7
  rw [← h, Nat.add_sub_cancel]
def f11 (z : ℕ) := Nat.sub (f7 z) (f7 (Nat.div z 7))
theorem ok11 (z : ℕ) : f11 z = Φ z 11 := by
  have h := phi_succ_of_prime (p := 7) (by decide) z
  rw [← phi_succ_of_not_prime (k := 8) (by decide) z] at h
  rw [← phi_succ_of_not_prime (k := 9) (by decide) z] at h
  rw [← phi_succ_of_not_prime (k := 10) (by decide) z] at h
  unfold f11
  rw [ok7, ok7]
  change Φ z 7 - Φ (z / 7) 7 = Φ z 11
  rw [← h, Nat.add_sub_cancel]
def f13 (z : ℕ) := Nat.sub (f11 z) (f11 (Nat.div z 11))
theorem ok13 (z : ℕ) : f13 z = Φ z 13 := by
  have h := phi_succ_of_prime (p := 11) (by decide) z
  rw [← phi_succ_of_not_prime (k := 12) (by decide) z] at h
  unfold f13
  rw [ok11, ok11]
  change Φ z 11 - Φ (z / 11) 11 = Φ z 13
  rw [← h, Nat.add_sub_cancel]
noncomputable def leafSum (x y s r : ℕ) (f : ℕ → ℕ) (mask : ℕ) :=
  lsum (fun n => f (Nat.div x (Nat.mul n r)))
    (enumAcc 15 (leafMask mask (roughMask (y+1) ((primes y).filter (· ≤ r))) r y)
      (y/r+1) [])
theorem level {x y s r : ℕ} (ha : 177 ≤ y+1) (hb : y ≤ 31110)
    (hs : ∀ m, m*m < y+1 → m < s+2) (hr : r.Prime) (hry : r ≤ y)
    (f : ℕ → ℕ) (hf : ∀ z, f z = Φ z r) (M : ℕ) :
    Inner r (y+1) y x ≡
      (leafSum x y s r f (posMask y s (primes y)) : ℤ) -
      (leafSum x y s r f (negMask y s (primes y)) : ℤ) [ZMOD M] := by
  unfold leafSum
  rw [lsum_cast, lsum_cast]
  exact inner_eq (primes_ok ha hb) hs (by norm_num; omega) hr hry _
    (fun n _ _ => by rw [hf]; rfl)
end H2Levels
end

section
open Finset
namespace H2Phi
theorem phi_const_of_no_primes {a b : ℕ} (hab : a ≤ b)
    (h : ∀ p, a ≤ p → p < b → ¬ p.Prime) (z : ℕ) : Φ z b = Φ z a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    rw [phi_succ_of_not_prime (h b hb (by omega))]
    exact ih (fun p h1 h2 => h p h1 (by omega))
def DescPrimes : ℕ → List ℕ → Prop
  | k, [] => ∀ p, p < k → ¬ p.Prime
  | k, r :: t => r.Prime ∧ r < k ∧ (∀ p, r < p → p < k → ¬ p.Prime) ∧ DescPrimes r t
def dfs (L : ℕ → ℕ → ℤ) (y : ℕ) : List ℕ → ℕ → ℕ → ℤ
  | [], z, _ => z
  | r :: t, z, n => dfs L y t z n -
      (if y < n * r then L (z / r) r else dfs L y t (z / r) (n * r))
theorem dfs_correct {L : ℕ → ℕ → ℤ} (hL : ∀ w r, L w r = Φ w r) (y : ℕ) :
    ∀ (l : List ℕ) (k z n : ℕ), DescPrimes k l → dfs L y l z n = Φ z k := by
  intro l
  induction l with
  | nil =>
    intro k z n h
    have hk : k ≤ 2 := by
      by_contra hk
      exact h 2 (by omega) Nat.prime_two
    simp [dfs, phi_le_two z k hk]
  | cons r t ih =>
    intro k z n h
    obtain ⟨hr, hrk, hgap, ht⟩ := h
    have hchild : (if y < n * r then L (z / r) r else dfs L y t (z / r) (n * r)) =
        Φ (z / r) r := by
      split_ifs
      · exact hL _ _
      · exact ih r (z / r) (n * r) ht
    rw [dfs, hchild, ih r z n ht,
      phi_const_of_no_primes (show r + 1 ≤ k by omega)
        (fun p h1 h2 => hgap p (by omega) h2) z]
    have := phi_succ_of_prime hr z
    omega
theorem pi_assembly {x y K : ℕ} (hK : x < K ^ 2) (hK2 : (K - 1) ^ 2 ≤ x) (h2K : 2 ≤ K)
    (hy : x < (y + 1) ^ 3) (hyK : y + 1 ≤ K) :
    Φ x (y + 1) + ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Nat.primeCounting (p - 1) +
        Nat.primeCounting (K - 1) =
      1 + Nat.primeCounting x +
        ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, (1 + Nat.primeCounting (x / p)) := by
  have htel := phi_telescope x (y + 1) K hyK
  have hKx : K ≤ x + 1 := by
    rcases Nat.lt_or_ge (x + 1) K with h | h
    · have : (x + 1) ^ 2 ≤ (K - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    · exact h
  have hend := phi_easy h2K hK hKx
  have hterm : ∀ p ∈ (Ico (y + 1) K).filter Nat.Prime,
      Φ (x / p) p + Nat.primeCounting (p - 1) = 1 + Nat.primeCounting (x / p) := by
    intro p hp
    simp only [mem_filter, mem_Ico] at hp
    obtain ⟨⟨h1, h2⟩, hpr⟩ := hp
    have hp2 := hpr.two_le
    apply phi_easy hp2
    · have hcube : x < p ^ 3 := lt_of_lt_of_le hy (Nat.pow_le_pow_left h1 3)
      have := Nat.div_mul_le_self x p
      by_contra hc
      replace hc := Nat.le_of_not_lt hc
      have : p ^ 2 * p ≤ x / p * p := Nat.mul_le_mul_right p hc
      nlinarith
    · have hpk : p ≤ K - 1 := by omega
      have hsq : p * p ≤ x := by nlinarith [Nat.pow_le_pow_left hpk 2]
      have : p ≤ x / p := (Nat.le_div_iff_mul_le (by omega)).mpr hsq
      omega
  rw [← htel]
  have hsum := sum_congr rfl hterm
  rw [sum_add_distrib] at hsum
  rw [← hsum]
  omega
end H2Phi
end

section
open Finset
namespace H2Assemble
open H2Phi H2Lmo H2Masks H2Enum H2Primes
theorem primes_toFinset {y : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) :
    (range (y + 1)).filter Nat.Prime = PL.toFinset := by
  ext p; simp only [mem_filter, mem_range, List.mem_toFinset, hPL.mem]; constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
theorem spec_eq {y : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (x : ℕ) :
    Spec (y + 1) y x = (PL.map (fun r => Inner r (y + 1) y x)).sum := by
  unfold Spec
  rw [primes_toFinset hPL, List.sum_toFinset _ hPL.nodup]
theorem master {x y K : ℕ} (hK : x < K ^ 2) (hK2 : (K - 1) ^ 2 ≤ x) (h2K : 2 ≤ K)
    (hy : x < (y + 1) ^ 3) (hyK : y + 1 ≤ K) (hy1 : 1 ≤ y) :
    ((1 + Nat.primeCounting x : ℕ) : ℤ) +
        ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ) =
      Ord (y + 1) y x - Spec (y + 1) y x +
        ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, ((Nat.primeCounting (p - 1) : ℕ) : ℤ) +
        ((Nat.primeCounting (K - 1) : ℕ) : ℤ) := by
  have h := pi_assembly hK hK2 h2K hy hyK
  have hl := lmo (y + 1) y hy1 x
  have h' := congrArg (fun n : ℕ => (n : ℤ)) h
  push_cast at h' ⊢
  rw [← hl]
  linarith
end H2Assemble
end


-- ============================================================
-- BatchLMO + WindowSieve + BackwardTraj (ZERO mod M, 100% exact)
-- ============================================================

section
open Finset H2Phi H2Seg H2Pop H2Count H2SegG H2PrefixProduct H2Glue H2Enum H2Lmo H2Masks H2Primes H2SegT H2PackedRank H2TargetOrd H2Levels H2Assemble

namespace BatchUtil

noncomputable def ival (B a b dd : ℕ) : List ℕ :=
  enumAcc dd (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) a []

theorem ival_spec {B a b dd : ℕ} (h : b - a ≤ 2 ^ dd) :
    (ival B a b dd).Nodup ∧ ∀ i, i ∈ ival B a b dd ↔ a ≤ i ∧ i < b ∧ B.testBit i = true := by
  have hlt : (B >>> a) % 2 ^ (b - a) < 2 ^ 2 ^ dd :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) h)
  refine ⟨(enumAcc_nodup dd _ a [] hlt List.nodup_nil (by simp)).1, fun i => ?_⟩
  show i ∈ enumAcc dd ((B >>> a) % 2 ^ (b - a)) a [] ↔ _
  rw [enumAcc_spec dd _ a [] hlt, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp only [List.not_mem_nil, or_false, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by rwa [show a + (i - a) = i by omega] at h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by rwa [show a + (i - a) = i by omega]⟩

theorem sum_ival {B a b dd : ℕ} (h : b - a ≤ 2 ^ dd) {s : Finset ℕ}
    (hs : ∀ i, i ∈ s ↔ a ≤ i ∧ i < b ∧ B.testBit i = true) (f : ℕ → ℕ) :
    ∑ i ∈ s, f i = lsum f (ival B a b dd) := by
  obtain ⟨hnd, hm⟩ := ival_spec (B := B) h
  rw [lsum_eq, ← List.sum_toFinset f hnd]
  congr 1; ext i; rw [List.mem_toFinset, hm, hs]

noncomputable def ivalA (B a b : ℕ) : List ℕ :=
  ival B a b (Nat.add (Nat.log2 (Nat.sub b a)) 1)

def incFrom : List ℕ → ℕ → Bool
  | [], _ => true
  | p :: t, lo => Nat.ble lo p && incFrom t (p + 1)

theorem incFrom_spec : ∀ (l : List ℕ) (lo : ℕ), incFrom l lo = true →
    (∀ x ∈ l, lo ≤ x) ∧ l.Pairwise (· < ·) := by
  intro l
  induction l with
  | nil => intro _ _; exact ⟨by simp, List.Pairwise.nil⟩
  | cons p t ih =>
    intro lo h
    simp only [incFrom, Bool.and_eq_true] at h
    have hlo : lo ≤ p := Nat.le_of_ble_eq_true h.1
    obtain ⟨ht1, ht2⟩ := ih (p + 1) h.2
    refine ⟨fun x hx => ?_, List.pairwise_cons.mpr ⟨fun x hx => by have := ht1 x hx; omega, ht2⟩⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hlo
    · have := ht1 x hx; omega

theorem primeCount_list {y : ℕ} {l : List ℕ} (h : PrimeList y l) :
    Nat.primeCounting y = l.length := by
  have hs : Nat.primesLE y = l.toFinset := by
    ext p
    rw [Nat.mem_primesLE, List.mem_toFinset, h.mem]
    exact and_comm
  rw [← Nat.primesLE_card_eq_primeCounting, hs, List.toFinset_card_of_nodup h.nodup]

theorem primeList_filter {y m : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hm : m ≤ y) :
    PrimeList m (PL.filter (fun p => Nat.ble p m)) := by
  refine ⟨hPL.nodup.filter _, fun p => ?_⟩
  simp only [List.mem_filter, hPL.mem, Nat.ble_eq]
  constructor
  · rintro ⟨⟨hp, _⟩, hpm⟩; exact ⟨hp, hpm⟩
  · rintro ⟨hp, hpm⟩; exact ⟨⟨hp, hpm.trans hm⟩, hpm⟩

theorem pi_from_fc {z k a b c n : ℕ} (hk : 3 ≤ k) (hz : z < k ^ 2)
    (hkz : k ≤ z + 1) (ha : a = (z + 1) / 2) (hb : b = k - 1)
    (hf : Fc k a = c) (hp : Nat.primeCounting b = n) :
    Nat.primeCounting z = c + n - 1 := by
  have h := phi_easy (by omega : 2 ≤ k) hz hkz
  rw [phi_Fc hk, ← ha, ← hb, hf, hp] at h
  omega

theorem fc_from_pi {z k a b c n : ℕ} (hk : 3 ≤ k) (hz : z < k ^ 2)
    (hkz : k ≤ z + 1) (ha : a = (z + 1) / 2) (hb : b = k - 1)
    (hpz : Nat.primeCounting z = c) (hpb : Nat.primeCounting b = n) :
    Fc k a = c + 1 - n := by
  have h := phi_easy (by omega : 2 ≤ k) hz hkz
  rw [phi_Fc hk, ← ha, ← hb, hpz, hpb] at h
  omega

theorem pi_sub_one {y p : ℕ} (hy : y < p) :
    Nat.primeCounting (p - 1) = Nat.primeCounting y + ((Ico (y + 1) p).filter Nat.Prime).card := by
  have h1 : Nat.primesLE (p - 1) = Nat.primesLE y ∪ (Ico (y + 1) p).filter Nat.Prime := by
    ext q
    simp only [Nat.mem_primesLE, mem_union, mem_filter, mem_Ico]
    constructor
    · rintro ⟨hq1, hq2⟩
      by_cases hqy : q ≤ y
      · exact Or.inl ⟨hqy, hq2⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hq2⟩
    · rintro (⟨hq1, hq2⟩ | ⟨⟨hq1, hq2⟩, hq3⟩)
      · exact ⟨by omega, hq2⟩
      · exact ⟨by omega, hq3⟩
  have hdisj : Disjoint (Nat.primesLE y) ((Ico (y + 1) p).filter Nat.Prime) := by
    rw [disjoint_left]
    intro q hq1 hq2
    rw [Nat.mem_primesLE] at hq1
    simp only [mem_filter, mem_Ico] at hq2
    omega
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting, h1, card_union_of_disjoint hdisj]

theorem sum_pi_sub_one (y K : ℕ) :
    2 * (∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Nat.primeCounting (p - 1)) =
      ((Ico (y + 1) K).filter Nat.Prime).card * (2 * Nat.primeCounting y + ((Ico (y + 1) K).filter Nat.Prime).card - 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    by_cases hK : y + 1 ≤ K
    · have hIco : Ico (y + 1) (K + 1) = insert K (Ico (y + 1) K) := by
        ext q; simp only [mem_Ico, mem_insert]; omega
      rw [hIco, filter_insert]
      by_cases hp : K.Prime
      · rw [if_pos hp]
        have hnot : K ∉ (Ico (y + 1) K).filter Nat.Prime := by simp
        rw [sum_insert hnot, card_insert_of_notMem hnot, pi_sub_one (by omega : y < K)]
        set c := ((Ico (y + 1) K).filter Nat.Prime).card
        have hmul : 2 * (Nat.primeCounting y + c) + c * (2 * Nat.primeCounting y + c - 1) =
            (c + 1) * (2 * Nat.primeCounting y + (c + 1) - 1) := by
          rcases Nat.eq_zero_or_pos c with hc0 | hc
          · rw [hc0]; simp
          · zify [show 1 ≤ 2 * Nat.primeCounting y + c by omega,
              show 1 ≤ 2 * Nat.primeCounting y + (c + 1) by omega]
            ring
        omega
      · rw [if_neg hp]; exact ih
    · have he1 : Ico (y + 1) (K + 1) = ∅ := by ext q; simp only [mem_Ico, notMem_empty, iff_false]; omega
      rw [he1]; simp

theorem lt_seg {x p c : ℕ} (hp : 0 < p) (hc : 1 ≤ c) : (x / p + 1) / 2 < c ↔ x / (2 * c - 1) < p := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  constructor
  · intro h; have : x / p < 2 * c - 1 := by omega
    rw [Nat.div_lt_iff_lt_mul hp] at this
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith [mul_comm p (2 * c - 1)])
  · intro h
    have : x < p * (2 * c - 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp h
    have : x / p < 2 * c - 1 := (Nat.div_lt_iff_lt_mul hp).mpr (by linarith [mul_comm p (2 * c - 1)])
    omega

theorem le_seg {x p c : ℕ} (hp : 0 < p) (hc : 1 ≤ c) : c ≤ (x / p + 1) / 2 ↔ p ≤ x / (2 * c - 1) := by
  have := lt_seg (x := x) hp hc
  constructor
  · intro h; by_contra hc'; push Not at hc'; exact absurd (this.mpr hc') (by omega)
  · intro h; by_contra hc'; push Not at hc'; exact absurd (this.mp hc') (by omega)

end BatchUtil

-- ============================================================
-- 1. Binary tree of packed Fc blocks (single-use Prod.casesOn!)
-- ============================================================
namespace BatchTree

inductive FcTree where
  | empty
  | leaf (base packed : ℕ)
  | node (l r : FcTree)

def repMask (d g : ℕ) : ℕ :=
  (2 ^ (g * 2 ^ d) - 1) / (2 ^ g - 1)

def atFieldM (v g mask j : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight v (Nat.mul g j)) mask

theorem land_two_pow_sub_one (x k : ℕ) : x &&& (2 ^ k - 1) = x % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  exact Bool.and_comm ..

theorem atFieldM_eq (v g j : ℕ) : atFieldM v g (2 ^ g - 1) j = H2PackedRank.atField v g j := by
  unfold atFieldM H2PackedRank.atField
  exact land_two_pow_sub_one _ g

noncomputable def packedPre (A d g rep initT : ℕ) (ps : List (ℕ × ℕ)) : ℕ :=
  sieveSegG A (2 ^ d) g ps initT * rep

theorem packedPre_eq (A d g : ℕ) (PL : List ℕ) :
    packedPre A d g (repMask d g) (periodic g d) (H2PackedRank.pats (2 ^ d) g PL) =
      H2PackedRank.packed A d g PL := rfl

noncomputable def buildAux (d g mask rep initT lim : ℕ) (ps : List (ℕ × ℕ)) :
    ℕ → ℕ → ℕ → ℕ × FcTree
  | 0, b0, base =>
    if Nat.blt b0 lim then
      let P := packedPre (b0 * 2 ^ d) d g rep initT ps
      let step := atFieldM P g mask (2 ^ d - 1)
      (base + step, .leaf base P)
    else (base, .empty)
  | h + 1, b0, base =>
    Prod.casesOn (buildAux d g mask rep initT lim ps h b0 base) fun b1 t1 =>
      Prod.casesOn (buildAux d g mask rep initT lim ps h (b0 + 2 ^ h) b1) fun b2 t2 =>
        (b2, .node t1 t2)

noncomputable def buildTree (d g lim h : ℕ) (PL : List ℕ) : FcTree :=
  (buildAux d g (2 ^ g - 1) (repMask d g) (periodic g d) lim
    (H2PackedRank.pats (2 ^ d) g PL) h 0 0).2

def lookupTree (d g mask S1 : ℕ) : ℕ → FcTree → ℕ → ℕ
  | _, .empty, _ => 0
  | _, .leaf base P, u => base + atFieldM P g mask (u &&& S1)
  | 0, .node _ _, _ => 0
  | h + 1, .node l r, u =>
    if u.testBit (d + h) then lookupTree d g mask S1 h r u
    else lookupTree d g mask S1 h l u

private def endBlk (lim b0 h : ℕ) : ℕ :=
  if b0 < lim then min (b0 + 2 ^ h) lim else b0

private theorem buildAux_noop (d g mask rep initT lim : ℕ) (ps : List (ℕ × ℕ)) :
    ∀ h b0 base, lim ≤ b0 → (buildAux d g mask rep initT lim ps h b0 base).1 = base := by
  intro h
  induction h with
  | zero =>
    intro b0 base hb
    unfold buildAux
    have hbf : Nat.blt b0 lim = false := Bool.eq_false_iff.mpr (fun h' => by have := Nat.blt_eq.mp h'; omega)
    rw [hbf, if_neg (by decide)]
  | succ h ih =>
    intro b0 base hb
    unfold buildAux
    have h1 := ih b0 base hb
    have h2 := ih (b0 + 2 ^ h) base (Nat.le_trans hb (Nat.le_add_right _ _))
    cases hres1 : buildAux d g mask rep initT lim ps h b0 base with
    | mk b1 t1 =>
      rw [hres1] at h1; dsimp only at h1 ⊢; subst h1
      cases hres2 : buildAux d g mask rep initT lim ps h (b0 + 2 ^ h) b1 with
      | mk b2 t2 =>
        rw [hres2] at h2; exact h2

private theorem testBit_eq_mod2 (n k : ℕ) : n.testBit k = decide ((n / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hlt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (n / 2 ^ k) % 2 with
  | zero => simp
  | succ m =>
    have hm0 : m = 0 := by omega
    subst hm0
    simp

private theorem testBit_add_pow_split {d h b0 u : ℕ} (hdiv : 2 ^ (h + 1) ∣ b0)
    (hlo : b0 * 2 ^ d ≤ u) (hhi : u < (b0 + 2 ^ (h + 1)) * 2 ^ d) :
    u.testBit (d + h) = decide (b0 + 2 ^ h ≤ u / 2 ^ d) := by
  have h2d : 0 < 2 ^ d := by positivity
  set b := u / 2 ^ d with hb_def
  have hb_lo : b0 ≤ b := (Nat.le_div_iff_mul_le h2d).mpr hlo
  have hb_hi : b < b0 + 2 ^ (h + 1) := (Nat.div_lt_iff_lt_mul h2d).mpr hhi
  obtain ⟨q, rfl⟩ := hdiv
  set rem := b - 2 ^ (h + 1) * q with hrem_def
  have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  have hb_eq : b = 2 ^ (h + 1) * q + rem := by omega
  have hrem_lt : rem < 2 ^ (h + 1) := by omega
  have hbit : u.testBit (d + h) = b.testBit h := by
    rw [testBit_eq_mod2, testBit_eq_mod2, pow_add, ← Nat.div_div_eq_div_mul]
  rw [hbit, hb_eq, testBit_eq_mod2]
  have hdiv_eq : (2 ^ (h + 1) * q + rem) / 2 ^ h = 2 * q + rem / 2 ^ h := by
    rw [show 2 ^ (h + 1) * q = 2 ^ h * (2 * q) by rw [hpow]; ring,
      Nat.mul_add_div (by positivity : 0 < 2 ^ h)]
  rw [hdiv_eq, Nat.mul_add_mod]
  by_cases hge : 2 ^ h ≤ rem
  · have hd1 : rem / 2 ^ h = 1 := by
      apply Nat.div_eq_of_lt_le
      · simpa using hge
      · rw [hpow] at hrem_lt; omega
    simp [hd1]
    exact hge
  · have hd0 : rem / 2 ^ h = 0 := Nat.div_eq_of_lt (by omega)
    simp [hd0]
    omega

private theorem buildAux_spec {k d g lim : ℕ} {PL : List ℕ}
    (hk : 3 ≤ k) (hd : d < g) (hPL : PrimeList (k - 1) PL) :
    ∀ h b0 base, 2 ^ h ∣ b0 → base = Fc k (b0 * 2 ^ d) →
      let res := buildAux d g (2 ^ g - 1) (repMask d g) (periodic g d) lim
        (H2PackedRank.pats (2 ^ d) g PL) h b0 base
      res.1 = Fc k (endBlk lim b0 h * 2 ^ d) ∧
      ∀ u, b0 * 2 ^ d ≤ u → u < (b0 + 2 ^ h) * 2 ^ d → u < lim * 2 ^ d →
        lookupTree d g (2 ^ g - 1) (2 ^ d - 1) h res.2 u = Fc k (u + 1) := by
  intro h
  induction h with
  | zero =>
    intro b0 base _ hbase
    dsimp only [buildAux]
    by_cases hbl : b0 < lim
    · rw [Nat.blt_eq.mpr hbl, if_pos rfl]
      dsimp only
      have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      have hcnt := H2PackedRank.count_prefix (A := b0 * 2 ^ d) hk hd hPL (j := 2 ^ d - 1) (by omega)
      constructor
      · rw [atFieldM_eq, packedPre_eq]
        have he1 : endBlk lim b0 0 = b0 + 1 := by unfold endBlk; rw [if_pos hbl]; omega
        rw [he1, hbase, show (b0 + 1) * 2 ^ d = b0 * 2 ^ d + (2 ^ d - 1 + 1) by
          rw [Nat.sub_add_cancel h2d]; ring]
        exact hcnt.symm
      · intro u hlo hhi _
        dsimp only [lookupTree]
        rw [atFieldM_eq, packedPre_eq, land_two_pow_sub_one]
        have hlt : u - b0 * 2 ^ d < 2 ^ d := by rw [Nat.add_mul, pow_zero, one_mul] at hhi; omega
        have hmod : u % 2 ^ d = u - b0 * 2 ^ d := by
          have hu : u = 2 ^ d * b0 + (u - b0 * 2 ^ d) := by rw [Nat.mul_comm]; omega
          conv_lhs => rw [hu]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        rw [hmod, hbase]
        have hcu := H2PackedRank.count_prefix (A := b0 * 2 ^ d) hk hd hPL hlt
        rw [show b0 * 2 ^ d + (u - b0 * 2 ^ d + 1) = u + 1 by omega] at hcu
        exact hcu.symm
    · have hbf : Nat.blt b0 lim = false := Bool.eq_false_iff.mpr (fun h' => hbl (Nat.blt_eq.mp h'))
      rw [hbf, if_neg (by decide)]
      dsimp only
      constructor
      · have he1 : endBlk lim b0 0 = b0 := by unfold endBlk; rw [if_neg hbl]
        rw [he1, hbase]
      · intro u hlo _ hulim
        have : lim * 2 ^ d ≤ b0 * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
        omega
  | succ h ih =>
    intro b0 base hdiv hbase
    have hdiv1 : 2 ^ h ∣ b0 := dvd_trans (pow_dvd_pow 2 (Nat.le_succ h)) hdiv
    have hdiv2 : 2 ^ h ∣ b0 + 2 ^ h := dvd_add hdiv1 (dvd_refl _)
    have hr1 := ih b0 base hdiv1 hbase
    have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ]; ring
    dsimp only [buildAux]
    cases hres1 : buildAux d g (2 ^ g - 1) (repMask d g) (periodic g d) lim
        (H2PackedRank.pats (2 ^ d) g PL) h b0 base with
    | mk b1 t1 =>
      rw [hres1] at hr1
      dsimp only at hr1 ⊢
      cases hres2 : buildAux d g (2 ^ g - 1) (repMask d g) (periodic g d) lim
          (H2PackedRank.pats (2 ^ d) g PL) h (b0 + 2 ^ h) b1 with
      | mk b2 t2 =>
        dsimp only
        constructor
        · by_cases hmid : b0 + 2 ^ h < lim
          · have he1 : endBlk lim b0 h = b0 + 2 ^ h := by unfold endBlk; rw [if_pos (by omega)]; omega
            have hbase2 : b1 = Fc k ((b0 + 2 ^ h) * 2 ^ d) := by rw [hr1.1, he1]
            have hr2 := ih (b0 + 2 ^ h) b1 hdiv2 hbase2
            rw [hres2] at hr2
            dsimp only at hr2
            have he2 : endBlk lim (b0 + 2 ^ h) h = endBlk lim b0 (h + 1) := by
              unfold endBlk; rw [if_pos hmid, if_pos (by omega), hpow]; omega
            rw [hr2.1, he2]
          · have hnoop := buildAux_noop d g (2 ^ g - 1) (repMask d g) (periodic g d) lim
              (H2PackedRank.pats (2 ^ d) g PL) h (b0 + 2 ^ h) b1 (by omega)
            rw [hres2] at hnoop
            have he : endBlk lim b0 h = endBlk lim b0 (h + 1) := by
              unfold endBlk
              by_cases hbl : b0 < lim
              · rw [if_pos hbl, if_pos hbl]; omega
              · rw [if_neg hbl, if_neg hbl]
            exact hnoop.trans (by rw [hr1.1, he])
        · intro u hlo hhi hulim
          dsimp only [lookupTree]
          have htb := testBit_add_pow_split hdiv hlo hhi
          have h2d : 0 < 2 ^ d := by positivity
          rw [htb]
          by_cases hge : b0 + 2 ^ h ≤ u / 2 ^ d
          · rw [decide_eq_true hge, if_pos rfl]
            have hu_lo : (b0 + 2 ^ h) * 2 ^ d ≤ u := (Nat.le_div_iff_mul_le h2d).mp hge
            have hmid : b0 + 2 ^ h < lim := by
              have : u / 2 ^ d < lim := (Nat.div_lt_iff_lt_mul h2d).mpr hulim
              omega
            have he1 : endBlk lim b0 h = b0 + 2 ^ h := by unfold endBlk; rw [if_pos (by omega)]; omega
            have hr2 := ih (b0 + 2 ^ h) b1 hdiv2 (by rw [hr1.1, he1])
            rw [hres2] at hr2
            exact hr2.2 u hu_lo (by rw [hpow] at hhi; nlinarith) hulim
          · rw [decide_eq_false hge, if_neg (by decide)]
            have hu_hi : u < (b0 + 2 ^ h) * 2 ^ d := (Nat.div_lt_iff_lt_mul h2d).mp (by omega)
            exact hr1.2 u hlo hu_hi hulim

theorem lookupTree_eq {k d g lim h : ℕ} {PL : List ℕ}
    (hk : 3 ≤ k) (hd : d < g) (hPL : PrimeList (k - 1) PL)
    {u : ℕ} (hu1 : u < 2 ^ h * 2 ^ d) (hu2 : u < lim * 2 ^ d) :
    lookupTree d g (2 ^ g - 1) (2 ^ d - 1) h (buildTree d g lim h PL) u =
      Fc k (u + 1) := by
  have hsp := buildAux_spec (lim := lim) hk hd hPL h 0 0 (dvd_zero _) (by simp [Fc])
  exact hsp.2 u (by simp) (by simpa using hu1) hu2

noncomputable def lookupTreeFast (g mask S1 : ℕ) : FcTree → ℕ → ℕ → ℕ :=
  FcTree.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun _ _ => 0)
    (fun base P _ u => Nat.add base (atFieldM P g mask (Nat.land u S1)))
    (fun _ _ ihl ihr bit u =>
      Bool.rec (ihr (Nat.shiftRight bit 1) u) (ihl (Nat.shiftRight bit 1) u)
        (Nat.beq (Nat.land u bit) 0))

private def HeightOk : ℕ → FcTree → Prop
  | _, .empty => True
  | _, .leaf _ _ => True
  | 0, .node _ _ => False
  | h + 1, .node l r => HeightOk h l ∧ HeightOk h r

private theorem buildAux_heightOk (d g mask rep initT lim : ℕ) (ps : List (ℕ × ℕ)) :
    ∀ h b0 base, HeightOk h (buildAux d g mask rep initT lim ps h b0 base).2 := by
  intro h
  induction h with
  | zero =>
    intro b0 base
    unfold buildAux
    split_ifs <;> trivial
  | succ h ih =>
    intro b0 base
    unfold buildAux
    have h1 := ih b0 base
    cases hr1 : buildAux d g mask rep initT lim ps h b0 base with
    | mk b1 t1 =>
      rw [hr1] at h1; dsimp only at h1 ⊢
      have h2 := ih (b0 + 2 ^ h) b1
      cases hr2 : buildAux d g mask rep initT lim ps h (b0 + 2 ^ h) b1 with
      | mk b2 t2 =>
        rw [hr2] at h2; dsimp only at h2 ⊢
        exact ⟨h1, h2⟩

private theorem land_two_pow_eq_zero_iff (u k : ℕ) : (u &&& 2 ^ k = 0) ↔ u.testBit k = false := by
  constructor
  · intro h
    have hb := congrArg (fun n => n.testBit k) h
    rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at hb
    exact hb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hkb : k = b
    · subst hkb; simp [h]
    · simp [hkb]

private theorem lookupTreeFast_eq_aux {d g mask S1 : ℕ} (hd1 : 1 ≤ d) :
    ∀ (T : FcTree) (h u : ℕ), HeightOk h T →
      lookupTreeFast g mask S1 T (2 ^ (d + h - 1)) u = lookupTree d g mask S1 h T u := by
  intro T
  induction T with
  | empty => intro h _ _; cases h <;> rfl
  | leaf base P => intro h _ _; cases h <;> rfl
  | node l r ihl ihr =>
    intro h u hok
    cases h with
    | zero => exact False.elim hok
    | succ h =>
      have hsh : Nat.shiftRight (2 ^ (d + (h + 1) - 1)) 1 = 2 ^ (d + h - 1) := by
        change (2 ^ (d + (h + 1) - 1)) >>> 1 = 2 ^ (d + h - 1)
        rw [Nat.shiftRight_eq_div_pow, pow_one, show d + (h + 1) - 1 = (d + h - 1) + 1 by omega,
          pow_succ, Nat.mul_div_cancel _ (by decide)]
      change Bool.rec (lookupTreeFast g mask S1 r (Nat.shiftRight (2 ^ (d + (h + 1) - 1)) 1) u)
        (lookupTreeFast g mask S1 l (Nat.shiftRight (2 ^ (d + (h + 1) - 1)) 1) u)
        (Nat.beq (Nat.land u (2 ^ (d + (h + 1) - 1))) 0) =
        if u.testBit (d + h) then lookupTree d g mask S1 h r u else lookupTree d g mask S1 h l u
      rw [hsh, ihl h u hok.1, ihr h u hok.2, show d + (h + 1) - 1 = d + h by omega]
      cases htb : u.testBit (d + h) with
      | false =>
        have hz : Nat.land u (2 ^ (d + h)) = 0 := (land_two_pow_eq_zero_iff u (d + h)).mpr htb
        rw [Nat.beq_eq.mpr hz]; rfl
      | true =>
        have hnz : Nat.beq (Nat.land u (2 ^ (d + h))) 0 = false :=
          Bool.eq_false_iff.mpr (fun heq => by
            have := (land_two_pow_eq_zero_iff u (d + h)).mp (Nat.beq_eq.mp heq)
            rw [htb] at this; cases this)
        rw [hnz]; rfl

theorem lookupTreeFast_eq {k d g lim h : ℕ} {PL : List ℕ}
    (hk : 3 ≤ k) (hd1 : 1 ≤ d) (hd : d < g) (hPL : PrimeList (k - 1) PL)
    {u : ℕ} (hu1 : u < 2 ^ h * 2 ^ d) (hu2 : u < lim * 2 ^ d) :
    lookupTreeFast g (2 ^ g - 1) (2 ^ d - 1) (buildTree d g lim h PL) (2 ^ (d + h - 1)) u =
      Fc k (u + 1) := by
  have hok : HeightOk h (buildTree d g lim h PL) := buildAux_heightOk ..
  rw [lookupTreeFast_eq_aux hd1 _ h u hok]
  exact lookupTree_eq hk hd hPL hu1 hu2

end BatchTree

-- ============================================================
-- 2. Batched Ord - Small (r in {2,3,5,7,11,13})
-- ============================================================
namespace BatchOrdSmall

theorem inner_eq_exact {y s d r x : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (hr : r.Prime) (hry : r ≤ y)
    (f : ℕ → ℕ) (hf : ∀ z, f z = Φ z r) :
    H2Lmo.Inner r (y + 1) y x =
      (lsum (fun n => f (x / (n * r)))
        (enumAcc d (leafMask (posMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) r y) (y / r + 1) []) : ℤ) -
      (lsum (fun n => f (x / (n * r)))
        (enumAcc d (leafMask (negMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) r y) (y / r + 1) []) : ℤ) := by
  have h := H2Masks.inner_eq (M := 0) hPL hs hd hr hry (fun n => f (x / (n * r)))
    (fun n _ _ => by rw [hf])
  simp only [Int.ModEq, Nat.cast_zero, Int.emod_zero] at h
  rw [lsum_cast, lsum_cast]
  exact h

structure SmallLists where
  posO : List ℕ
  negO : List ℕ
  pos2 : List ℕ
  neg2 : List ℕ
  pos3 : List ℕ
  neg3 : List ℕ
  pos5 : List ℕ
  neg5 : List ℕ
  pos7 : List ℕ
  neg7 : List ℕ
  pos11 : List ℕ
  neg11 : List ℕ
  pos13 : List ℕ
  neg13 : List ℕ

noncomputable def mkSmallLists (y s d : ℕ) (PL : List ℕ) : SmallLists :=
  let P := posMask y s PL
  let N := negMask y s PL
  let mk (M r : ℕ) := enumAcc d (leafMask M (roughMask (y + 1) (PL.filter (· ≤ r))) r y) (y / r + 1) []
  { posO := enumAcc d P 0 [], negO := enumAcc d N 0 [],
    pos2 := mk P 2, neg2 := mk N 2,
    pos3 := mk P 3, neg3 := mk N 3,
    pos5 := mk P 5, neg5 := mk N 5,
    pos7 := mk P 7, neg7 := mk N 7,
    pos11 := mk P 11, neg11 := mk N 11,
    pos13 := mk P 13, neg13 := mk N 13 }

noncomputable def evalOrdSubSmall (sl : SmallLists) (x : ℕ) : ℤ :=
  let o : ℤ := (lsum (fun n => x / n) sl.posO : ℤ) - (lsum (fun n => x / n) sl.negO : ℤ)
  let s2 : ℤ := (lsum (fun n => f2 (x / (n * 2))) sl.pos2 : ℤ) - (lsum (fun n => f2 (x / (n * 2))) sl.neg2 : ℤ)
  let s3 : ℤ := (lsum (fun n => f3 (x / (n * 3))) sl.pos3 : ℤ) - (lsum (fun n => f3 (x / (n * 3))) sl.neg3 : ℤ)
  let s5 : ℤ := (lsum (fun n => f5 (x / (n * 5))) sl.pos5 : ℤ) - (lsum (fun n => f5 (x / (n * 5))) sl.neg5 : ℤ)
  let s7 : ℤ := (lsum (fun n => f7 (x / (n * 7))) sl.pos7 : ℤ) - (lsum (fun n => f7 (x / (n * 7))) sl.neg7 : ℤ)
  let s11 : ℤ := (lsum (fun n => f11 (x / (n * 11))) sl.pos11 : ℤ) - (lsum (fun n => f11 (x / (n * 11))) sl.neg11 : ℤ)
  let s13 : ℤ := (lsum (fun n => f13 (x / (n * 13))) sl.pos13 : ℤ) - (lsum (fun n => f13 (x / (n * 13))) sl.neg13 : ℤ)
  o - (s2 + s3 + s5 + s7 + s11 + s13)

theorem small_sum_17 (F : ℕ → ℤ) :
    ∑ r ∈ (range 17).filter Nat.Prime, F r = F 2 + F 3 + F 5 + F 7 + F 11 + F 13 := by
  have hset : (range 17).filter Nat.Prime = {2, 3, 5, 7, 11, 13} := by decide
  rw [hset]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

theorem evalOrdSubSmall_eq {y s d : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (hy13 : 13 ≤ y) (x : ℕ) :
    evalOrdSubSmall (mkSmallLists y s d PL) x =
      Ord (y + 1) y x - ∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (y + 1) y x := by
  rw [small_sum_17]
  unfold evalOrdSubSmall mkSmallLists
  dsimp only
  have ho := ord_eq hPL hs hd x
  rw [← lsum_cast, ← lsum_cast] at ho
  have h2 := inner_eq_exact hPL hs hd (by decide) (by omega) f2 ok2 (x := x)
  have h3 := inner_eq_exact hPL hs hd (by decide) (by omega) f3 ok3 (x := x)
  have h5 := inner_eq_exact hPL hs hd (by decide) (by omega) f5 ok5 (x := x)
  have h7 := inner_eq_exact hPL hs hd (by decide) (by omega) f7 ok7 (x := x)
  have h11 := inner_eq_exact hPL hs hd (by decide) (by omega) f11 ok11 (x := x)
  have h13 := inner_eq_exact hPL hs hd (by decide) (by omega) f13 ok13 (x := x)
  rw [ho, h2, h3, h5, h7, h11, h13]

noncomputable def checkOrdSub (sl : SmallLists) : List (ℕ × ℤ) → Bool
  | [] => true
  | (x, v) :: rest => decide (evalOrdSubSmall sl x = v) && checkOrdSub sl rest

theorem checkOrdSub_sound {y s d : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (hy13 : 13 ≤ y) :
    ∀ l : List (ℕ × ℤ), checkOrdSub (mkSmallLists y s d PL) l = true →
      ∀ e ∈ l, Ord (y + 1) y e.1 - ∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (y + 1) y e.1 = e.2 := by
  intro l
  induction l with
  | nil => intro _ e he; simp at he
  | cons hd' rest ih =>
    obtain ⟨x, v⟩ := hd'
    intro h e he
    simp only [checkOrdSub, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp he with rfl | hrest
    · rw [← evalOrdSubSmall_eq hPL hs hd hy13 x]; exact h.1
    · exact ih h.2 e hrest

end BatchOrdSmall

-- ============================================================
-- 3. Batched P2 & EasyI using BatchTree.FcTree (LINEAR time!)
-- ============================================================
namespace BatchP2EasyI
open BatchUtil BatchTree

-- Single-value linear tail-recursive P2 count & sum (pure Nat.* + Bool.rec + lookupTreeFast!)
def evalP2Cnt (K : ℕ) : List ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun p _ ih acc => Bool.rec acc (ih (Nat.add acc 1)) (Nat.blt p K))

noncomputable def evalP2Sum (g mask S1 bit0 : ℕ) (T : FcTree) (x K : ℕ) : List ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun p _ ih acc =>
      Bool.rec acc
        (ih (Nat.add acc (lookupTreeFast g mask S1 T bit0 (Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) 1))))
        (Nat.blt p K))

theorem evalP2_spec {y d g lim h Kmax : ℕ} {PLy PLK : List ℕ}
    (hy2 : 2 ≤ y) (hd1 : 1 ≤ d) (hd : d < g) (hPLy : PrimeList y PLy)
    (hPLK_sort : PLK.Pairwise (· < ·))
    (hPLK_mem : ∀ p, p ∈ PLK ↔ p.Prime ∧ y < p ∧ p < Kmax)
    {x K : ℕ} (hKK : K ≤ Kmax) (hK2 : (K - 1) ^ 2 ≤ x) (hyK : y + 1 ≤ K)
    (hlim1 : (x / (y + 1) + 1) / 2 ≤ 2 ^ h * 2 ^ d)
    (hlim2 : (x / (y + 1) + 1) / 2 ≤ lim * 2 ^ d) :
    evalP2Cnt K PLK 0 = ((Ico (y + 1) K).filter Nat.Prime).card ∧
    evalP2Sum g (2 ^ g - 1) (2 ^ d - 1) (2 ^ (d + h - 1)) (buildTree d g lim h PLy) x K PLK 0 =
      ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Fc (y + 1) ((x / p + 1) / 2) := by
  have hcnt : ∀ (l : List ℕ) (acc : ℕ), l.Pairwise (· < ·) →
      evalP2Cnt K l acc = acc + (l.filter (· < K)).length := by
    intro l
    induction l with
    | nil => intro acc _; simp [evalP2Cnt]
    | cons p t ih =>
      intro acc hs
      obtain ⟨hpt, hts⟩ := List.pairwise_cons.mp hs
      change Bool.rec (motive := fun _ => ℕ) acc (evalP2Cnt K t (acc + 1)) (Nat.blt p K) = _
      by_cases hpK : p < K
      · rw [Nat.blt_eq.mpr hpK]
        change evalP2Cnt K t (acc + 1) = _
        rw [ih (acc + 1) hts, List.filter_cons, if_pos (by simp [hpK]), List.length_cons]
        omega
      · have hbf : Nat.blt p K = false := Bool.eq_false_iff.mpr (fun h' => hpK (Nat.blt_eq.mp h'))
        rw [hbf]
        change acc = _
        have hnil : (p :: t).filter (· < K) = [] := by
          rw [List.filter_eq_nil_iff]
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hqt
          · simp; omega
          · have := hpt q hqt; simp; omega
        rw [hnil]; simp
  have hsum : ∀ (l : List ℕ) (acc : ℕ), l.Pairwise (· < ·) → (∀ p ∈ l, p.Prime ∧ y < p) →
      evalP2Sum g (2 ^ g - 1) (2 ^ d - 1) (2 ^ (d + h - 1)) (buildTree d g lim h PLy) x K l acc =
        acc + ((l.filter (· < K)).map (fun p => Fc (y + 1) ((x / p + 1) / 2))).sum := by
    intro l
    induction l with
    | nil => intro acc _ _; simp [evalP2Sum]
    | cons p t ih =>
      intro acc hs hm
      obtain ⟨hpt, hts⟩ := List.pairwise_cons.mp hs
      obtain ⟨hp, hpy⟩ := hm p (by simp)
      change Bool.rec (motive := fun _ => ℕ) acc
        (evalP2Sum g (2 ^ g - 1) (2 ^ d - 1) (2 ^ (d + h - 1)) (buildTree d g lim h PLy) x K t
          (acc + lookupTreeFast g (2 ^ g - 1) (2 ^ d - 1) (buildTree d g lim h PLy) (2 ^ (d + h - 1)) ((x / p + 1) / 2 - 1)))
        (Nat.blt p K) = _
      by_cases hpK : p < K
      · rw [Nat.blt_eq.mpr hpK]
        change evalP2Sum g (2 ^ g - 1) (2 ^ d - 1) (2 ^ (d + h - 1)) (buildTree d g lim h PLy) x K t _ = _
        rw [ih _ hts (fun q hq => hm q (List.mem_cons_of_mem _ hq)),
          List.filter_cons, if_pos (by simp [hpK]), List.map_cons, List.sum_cons]
        have hsq : p * p ≤ x := by
          have : p ≤ K - 1 := by omega
          nlinarith [Nat.pow_le_pow_left this 2]
        have hxp : 1 ≤ x / p := by
          have : p ≤ x / p := (Nat.le_div_iff_mul_le hp.pos).mpr hsq
          omega
        have ht_pos : 1 ≤ (x / p + 1) / 2 := by omega
        have ht_le : (x / p + 1) / 2 ≤ (x / (y + 1) + 1) / 2 :=
          Nat.div_le_div_right (Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 1)
        have hlu := lookupTreeFast_eq (k := y + 1) (lim := lim) (h := h) (by omega) hd1 hd
          (by simpa using hPLy) (u := (x / p + 1) / 2 - 1) (by omega) (by omega)
        rw [Nat.sub_add_cancel ht_pos] at hlu
        rw [hlu]; omega
      · have hbf : Nat.blt p K = false := Bool.eq_false_iff.mpr (fun h' => hpK (Nat.blt_eq.mp h'))
        rw [hbf]
        change acc = _
        have hnil : (p :: t).filter (· < K) = [] := by
          rw [List.filter_eq_nil_iff]
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hqt
          · simp; omega
          · have := hpt q hqt; simp; omega
        rw [hnil]; simp
  have h1 := hcnt PLK 0 hPLK_sort
  have h2 := hsum PLK 0 hPLK_sort (fun p hp => ⟨((hPLK_mem p).mp hp).1, ((hPLK_mem p).mp hp).2.1⟩)
  have hnd : (PLK.filter (· < K)).Nodup := (hPLK_sort.imp (fun h => ne_of_lt h)).filter _
  have hset : (PLK.filter (· < K)).toFinset = (Ico (y + 1) K).filter Nat.Prime := by
    ext p
    simp only [List.mem_toFinset, List.mem_filter, hPLK_mem, mem_filter, mem_Ico, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hp, h1, _⟩, h2⟩; exact ⟨⟨by omega, h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨hp, by omega, by omega⟩, h2⟩
  refine ⟨?_, ?_⟩
  · rw [h1, Nat.zero_add, ← List.toFinset_card_of_nodup hnd, hset]
  · rw [h2, Nat.zero_add, ← List.sum_toFinset _ hnd, hset]

noncomputable def checkP2 (g mask S1 bit0 : ℕ) (T : FcTree) (PLK : List ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (x, K, nP2, p2fc) :: rest =>
    Nat.beq (evalP2Cnt K PLK 0) nP2 &&
    Nat.beq (evalP2Sum g mask S1 bit0 T x K PLK 0) p2fc &&
    checkP2 g mask S1 bit0 T PLK rest

theorem checkP2_sound {y d g lim h Kmax : ℕ} {PLy PLK : List ℕ}
    (hy2 : 2 ≤ y) (hd1 : 1 ≤ d) (hd : d < g) (hPLy : PrimeList y PLy)
    (hPLK_sort : PLK.Pairwise (· < ·))
    (hPLK_mem : ∀ p, p ∈ PLK ↔ p.Prime ∧ y < p ∧ p < Kmax) :
    ∀ l : List (ℕ × ℕ × ℕ × ℕ),
      checkP2 g (2 ^ g - 1) (2 ^ d - 1) (2 ^ (d + h - 1)) (buildTree d g lim h PLy) PLK l = true →
      ∀ e ∈ l,
        e.2.1 ≤ Kmax → (e.2.1 - 1) ^ 2 ≤ e.1 → y + 1 ≤ e.2.1 →
        (e.1 / (y + 1) + 1) / 2 ≤ 2 ^ h * 2 ^ d →
        (e.1 / (y + 1) + 1) / 2 ≤ lim * 2 ^ d →
        ((Ico (y + 1) e.2.1).filter Nat.Prime).card = e.2.2.1 ∧
        ∑ p ∈ (Ico (y + 1) e.2.1).filter Nat.Prime, Fc (y + 1) ((e.1 / p + 1) / 2) = e.2.2.2 := by
  intro l
  induction l with
  | nil => intro _ e he; simp at he
  | cons hd' rest ih =>
    obtain ⟨x, K, nP2, p2fc⟩ := hd'
    intro hok e he h1 h2 h3 h4 h5
    simp only [checkP2, Bool.and_eq_true] at hok
    rcases List.mem_cons.mp he with rfl | hrest
    · have hsp := evalP2_spec hy2 hd1 hd hPLy hPLK_sort hPLK_mem h1 h2 h3 h4 h5
      have hr1 := Nat.eq_of_beq_eq_true hok.1.1
      have hr2 := Nat.eq_of_beq_eq_true hok.1.2
      exact ⟨hsp.1.symm.trans hr1, hsp.2.symm.trans hr2⟩
    · exact ih hok.2 e hrest h1 h2 h3 h4 h5

-- EasyI: exact evaluation of - sum_{r in [Re, y], prime} Inner r (y+1) y x!
theorem phi_lt_r {z r : ℕ} (hz1 : 1 ≤ z) (hzr : z < r) : Φ z r = 1 := by
  unfold Φ
  have hset : (Icc 1 z).filter (fun n => ∀ m < r, 2 ≤ m → ¬ m ∣ n) = {1} := by
    ext n
    simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hdiv⟩
      by_contra hn
      exact hdiv n (by omega) (by omega) (dvd_refl n)
    · rintro rfl
      exact ⟨⟨le_rfl, hz1⟩, fun m _ hm hd => by have := Nat.le_of_dvd (by decide) hd; omega⟩
  rw [hset, card_singleton]

theorem inner_easy_eq {y Re r x : ℕ} (hr : r.Prime) (hRe : Re ≤ r) (hry : r ≤ y) (hyRe : y < Re * Re) :
    H2Lmo.Inner r (y + 1) y x = - ∑ p ∈ (Ioc r y).filter Nat.Prime, ((Φ (x / (p * r)) r : ℕ) : ℤ) := by
  unfold H2Lmo.Inner
  rw [← sum_neg_distrib]
  have hset : (SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r) =
      (Ioc r y).filter Nat.Prime := by
    ext n
    simp only [SFP, mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, _, hpf⟩, hnr⟩
      have hn1 : n ≠ 1 := by rintro rfl; simp at hnr; omega
      have hq := Nat.minFac_prime hn1
      have hqd := Nat.minFac_dvd n
      have hqr : r < n.minFac := (hpf n.minFac (Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩)).1
      have hne : n = n.minFac := by
        by_contra hne
        obtain ⟨m, hm⟩ := hqd
        have hm1 : m ≠ 1 := by rintro rfl; simp at hm; exact hne hm
        have hm0 : m ≠ 0 := by rintro rfl; simp at hm; omega
        have hq2 := Nat.minFac_prime hm1
        have hq2d : m.minFac ∣ n := hm ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd m) _
        have hq2r : r < m.minFac := (hpf m.minFac (Nat.mem_primeFactors.mpr ⟨hq2, hq2d, by omega⟩)).1
        have hmle : m.minFac ≤ m := Nat.minFac_le (by omega)
        have : Re * Re ≤ n.minFac * m := by nlinarith
        omega
      rw [hne] at h2 ⊢
      exact ⟨⟨hqr, h2⟩, hq⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      refine ⟨⟨⟨hp.one_le, h2⟩, hp.prime.squarefree, fun q hq => ?_⟩, ?_⟩
      · rw [hp.primeFactors, mem_singleton] at hq; subst hq; omega
      · nlinarith
  rw [← sum_filter_ne_zero]
  have hsub : (SFP (fun q => r < q ∧ q < y + 1) y).filter
      (fun n => (if y < n * r then ArithmeticFunction.moebius n * ((Φ (x / (n * r)) r : ℕ) : ℤ) else 0) ≠ 0) ⊆
      (SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r) := by
    intro n hn
    simp only [mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    by_contra hc; simp [hc] at hn
  rw [sum_subset hsub]
  · rw [hset]
    refine sum_congr rfl fun p hp => ?_
    simp only [mem_filter, mem_Ioc] at hp
    have hpr : y < p * r := by nlinarith
    rw [if_pos hpr, ArithmeticFunction.moebius_apply_prime hp.2]
    ring
  · intro n hn hnot
    simp only [mem_filter, not_and, not_not] at hnot
    exact hnot (mem_filter.mp hn).1

-- 1-block pure-Nat.* + Bool.rec EasyI (4.88s for all 30 points of Slope16!)
def evalEasyIRow (P g mask x r idx : ℕ) : List ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun p _ ih acc =>
      let z := Nat.div x (Nat.mul p r)
      let term := Bool.rec (Nat.sub (atFieldM P g mask (Nat.sub (Nat.div (Nat.add z 1) 2) 1)) idx) 1 (Nat.blt z r)
      ih (Nat.add acc term))

def evalEasyI (P g mask x : ℕ) : List ℕ → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
    (fun r t ih idx acc => ih (Nat.add idx 1) (evalEasyIRow P g mask x r idx t acc))

theorem evalEasyI_spec {y Re d g : ℕ} {PLe Sps : List ℕ}
    (hRe3 : 3 ≤ Re) (hd : d < g) (hPLe : PrimeList (Re - 1) PLe)
    (hyRe : y < Re * Re)
    (hSps_sort : Sps.Pairwise (· < ·))
    (hSps_mem : ∀ p, p ∈ Sps ↔ p.Prime ∧ Re ≤ p ∧ p ≤ y)
    {x : ℕ} (hx_lo : y * y ≤ x) (hx_hi : x < Re ^ 4)
    (hlim : (x / (Re * Re) + 1) / 2 ≤ 2 ^ d) :
    ((evalEasyI (H2PackedRank.packed 0 d g PLe) g (2 ^ g - 1) x Sps 0 0 : ℕ) : ℤ) =
      - ∑ r ∈ (Icc Re y).filter Nat.Prime, H2Lmo.Inner r (y + 1) y x := by
  have hgen : ∀ (l : List ℕ) (idx acc : ℕ),
      l.Pairwise (· < ·) →
      (∀ p ∈ l, p.Prime ∧ Re ≤ p ∧ p ≤ y) →
      (∀ r ∈ l, Nat.primeCounting (r - 1) = Nat.primeCounting (Re - 1) + idx + (l.filter (· < r)).length) →
      (∀ r ∈ l, ∀ p, r < p → p ≤ y → p.Prime → p ∈ l) →
      evalEasyI (H2PackedRank.packed 0 d g PLe) g (2 ^ g - 1) x l idx acc =
        acc + (l.map (fun r => ∑ p ∈ (Ioc r y).filter Nat.Prime, Φ (x / (p * r)) r)).sum := by
    intro l
    induction l with
    | nil => intro _ acc _ _ _ _; simp [evalEasyI]
    | cons r t ih =>
      intro idx acc hs hm hcnt hcomp
      obtain ⟨hrt, hts⟩ := List.pairwise_cons.mp hs
      obtain ⟨hr, hRe_r, hry⟩ := hm r (by simp)
      have hidx_r : Nat.primeCounting (r - 1) = Nat.primeCounting (Re - 1) + idx := by
        have h0 := hcnt r (by simp)
        have hnil : (r :: t).filter (· < r) = [] := by
          rw [List.filter_eq_nil_iff]
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hqt
          · simp
          · have := hrt q hqt; simp; omega
        rw [hnil] at h0; simpa using h0
      have hrow : evalEasyIRow (H2PackedRank.packed 0 d g PLe) g (2 ^ g - 1) x r idx t acc =
          acc + ∑ p ∈ (Ioc r y).filter Nat.Prime, Φ (x / (p * r)) r := by
        have ht_set : t.toFinset = (Ioc r y).filter Nat.Prime := by
          ext p
          simp only [List.mem_toFinset, mem_filter, mem_Ioc]
          constructor
          · intro hp
            obtain ⟨hpr, _, hpy⟩ := hm p (List.mem_cons_of_mem _ hp)
            exact ⟨⟨hrt p hp, hpy⟩, hpr⟩
          · rintro ⟨⟨hrp, hpy⟩, hpr⟩
            have hmem := hcomp r (by simp) p hrp hpy hpr
            exact (List.mem_cons.mp hmem).resolve_left (by omega)
        have hnd : t.Nodup := hts.imp (fun h => ne_of_lt h)
        rw [← ht_set, List.sum_toFinset _ hnd]
        have hrow_map : ∀ (l' : List ℕ) (a : ℕ), (∀ p ∈ l', p.Prime ∧ r < p ∧ p ≤ y) →
            evalEasyIRow (H2PackedRank.packed 0 d g PLe) g (2 ^ g - 1) x r idx l' a =
              a + (l'.map (fun p => Φ (x / (p * r)) r)).sum := by
          intro l'
          induction l' with
          | nil => intro a _; simp [evalEasyIRow]
          | cons p ps ihp =>
            intro a hpl
            obtain ⟨hp, hrp, hpy⟩ := hpl p (by simp)
            set z := x / (p * r)
            change evalEasyIRow (H2PackedRank.packed 0 d g PLe) g (2 ^ g - 1) x r idx ps
              (a + Bool.rec (atFieldM (H2PackedRank.packed 0 d g PLe) g (2 ^ g - 1) ((z + 1) / 2 - 1) - idx) 1 (Nat.blt z r)) = _
            rw [ihp _ (fun q hq => hpl q (List.mem_cons_of_mem _ hq)), List.map_cons, List.sum_cons]
            have hterm : Bool.rec (atFieldM (H2PackedRank.packed 0 d g PLe) g (2 ^ g - 1) ((z + 1) / 2 - 1) - idx) 1 (Nat.blt z r) =
                Φ z r := by
              have hz1 : 1 ≤ z := (Nat.le_div_iff_mul_le (Nat.mul_pos hp.pos hr.pos)).mpr (by nlinarith)
              by_cases hzr : z < r
              · rw [Nat.blt_eq.mpr hzr]; exact (phi_lt_r hz1 hzr).symm
              · have hbf : Nat.blt z r = false := Bool.eq_false_iff.mpr (fun h' => hzr (Nat.blt_eq.mp h'))
                rw [hbf]
                change atFieldM (H2PackedRank.packed 0 d g PLe) g (2 ^ g - 1) ((z + 1) / 2 - 1) - idx = Φ z r
                have hz_lt_Re2 : z < Re ^ 2 := by
                  have hmul : Re ^ 2 ≤ p * r := by nlinarith
                  have := Nat.div_le_div_left (a := x) hmul (by positivity)
                  have hdiv : x / Re ^ 2 < Re ^ 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by linarith [show Re ^ 2 * Re ^ 2 = Re ^ 4 by ring])
                  omega
                have hz_lt_r2 : z < r ^ 2 := lt_of_lt_of_le hz_lt_Re2 (Nat.pow_le_pow_left hRe_r 2)
                have hphi_r := phi_easy (z := z) (k := r) hr.two_le hz_lt_r2 (by omega)
                have hphi_Re := phi_easy (z := z) (k := Re) (by omega) hz_lt_Re2 (by omega)
                rw [phi_Fc hRe3] at hphi_Re
                have ht_pos : 1 ≤ (z + 1) / 2 := by omega
                have ht_le : (z + 1) / 2 ≤ (x / (Re * Re) + 1) / 2 :=
                  Nat.div_le_div_right (Nat.add_le_add_right (Nat.div_le_div_left (by nlinarith) (by positivity)) 1)
                have hcp := H2PackedRank.count_prefix (A := 0) (d := d) (g := g) (k := Re) hRe3 hd hPLe
                  (j := (z + 1) / 2 - 1) (by omega)
                rw [Nat.zero_add, Nat.sub_add_cancel ht_pos, show Fc Re 0 = 0 by simp [Fc], Nat.zero_add] at hcp
                rw [atFieldM_eq, ← hcp]
                omega
            dsimp only [z] at hterm
            rw [hterm]; omega
        exact hrow_map t acc (fun p hp => ⟨(hm p (List.mem_cons_of_mem _ hp)).1, hrt p hp, (hm p (List.mem_cons_of_mem _ hp)).2.2⟩)
      have hcnt_t : ∀ r' ∈ t, Nat.primeCounting (r' - 1) = Nat.primeCounting (Re - 1) + (idx + 1) + (t.filter (· < r')).length := by
        intro r' hr'
        have h0 := hcnt r' (List.mem_cons_of_mem _ hr')
        have hlt : r < r' := hrt r' hr'
        rw [List.filter_cons, if_pos (by simp [hlt]), List.length_cons] at h0
        omega
      have hcomp_t : ∀ r' ∈ t, ∀ p, r' < p → p ≤ y → p.Prime → p ∈ t := by
        intro r' hr' p hp1 hp2 hp3
        have hmem := hcomp r' (List.mem_cons_of_mem _ hr') p hp1 hp2 hp3
        have hlt : r < r' := hrt r' hr'
        exact (List.mem_cons.mp hmem).resolve_left (by omega)
      change evalEasyI (H2PackedRank.packed 0 d g PLe) g (2 ^ g - 1) x t (idx + 1)
        (evalEasyIRow (H2PackedRank.packed 0 d g PLe) g (2 ^ g - 1) x r idx t acc) = _
      rw [ih (idx + 1) _ hts (fun q hq => hm q (List.mem_cons_of_mem _ hq)) hcnt_t hcomp_t,
        hrow, List.map_cons, List.sum_cons]
      omega
  have hcnt0 : ∀ r ∈ Sps, Nat.primeCounting (r - 1) = Nat.primeCounting (Re - 1) + 0 + (Sps.filter (· < r)).length := by
    intro r hr
    obtain ⟨hpr, hRe_r, hry⟩ := (hSps_mem r).mp hr
    have hnd : (Sps.filter (· < r)).Nodup := (hSps_sort.imp (fun h => ne_of_lt h)).filter _
    have hset : (Sps.filter (· < r)).toFinset = (Ico Re r).filter Nat.Prime := by
      ext q
      simp only [List.mem_toFinset, List.mem_filter, hSps_mem, mem_filter, mem_Ico, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hq, h1, _⟩, h2⟩; exact ⟨⟨h1, h2⟩, hq⟩
      · rintro ⟨⟨h1, h2⟩, hq⟩; exact ⟨⟨hq, h1, by omega⟩, h2⟩
    have hlen : (Sps.filter (· < r)).length = ((Ico Re r).filter Nat.Prime).card := by
      rw [← List.toFinset_card_of_nodup hnd, hset]
    have hpi := pi_sub_one (y := Re - 1) (p := r) (by omega)
    rw [show Re - 1 + 1 = Re by omega] at hpi
    omega
  have hmain := hgen Sps 0 0 hSps_sort (fun p hp => (hSps_mem p).mp hp) hcnt0
    (fun r hr p hp1 hp2 hp3 => (hSps_mem p).mpr ⟨hp3, by have := ((hSps_mem r).mp hr).2.1; omega, hp2⟩)
  have hnd : Sps.Nodup := hSps_sort.imp (fun h => ne_of_lt h)
  have hset : Sps.toFinset = (Icc Re y).filter Nat.Prime := by
    ext r
    simp only [List.mem_toFinset, hSps_mem, mem_filter, mem_Icc]
    tauto
  rw [hmain, Nat.zero_add, ← List.sum_toFinset _ hnd, hset, Nat.cast_sum]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun r hr => ?_
  simp only [mem_filter, mem_Icc] at hr
  rw [inner_easy_eq hr.2 hr.1.1 hr.1.2 hyRe, neg_neg, Nat.cast_sum]

def checkEasyI (P g mask : ℕ) (Sps : List ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (x, eI) :: rest =>
    Nat.beq (evalEasyI P g mask x Sps 0 0) eI && checkEasyI P g mask Sps rest

theorem checkEasyI_sound {y Re d g : ℕ} {PLe Sps : List ℕ}
    (hRe3 : 3 ≤ Re) (hd : d < g) (hPLe : PrimeList (Re - 1) PLe)
    (hyRe : y < Re * Re)
    (hSps_sort : Sps.Pairwise (· < ·))
    (hSps_mem : ∀ p, p ∈ Sps ↔ p.Prime ∧ Re ≤ p ∧ p ≤ y) :
    ∀ l : List (ℕ × ℕ),
      checkEasyI (H2PackedRank.packed 0 d g PLe) g (2 ^ g - 1) Sps l = true →
      ∀ e ∈ l,
        y * y ≤ e.1 → e.1 < Re ^ 4 →
        (e.1 / (Re * Re) + 1) / 2 ≤ 2 ^ d →
        (e.2 : ℤ) = - ∑ r ∈ (Icc Re y).filter Nat.Prime, H2Lmo.Inner r (y + 1) y e.1 := by
  intro l
  induction l with
  | nil => intro _ e he; simp at he
  | cons hd' rest ih =>
    obtain ⟨x, eI⟩ := hd'
    intro hok e he h1 h2 h3
    simp only [checkEasyI, Bool.and_eq_true] at hok
    rcases List.mem_cons.mp he with rfl | hrest
    · have hsp := evalEasyI_spec hRe3 hd hPLe hyRe hSps_sort hSps_mem h1 h2 h3
      have heq := Nat.eq_of_beq_eq_true hok.1
      rw [← heq]; exact hsp
    · exact ih hok.2 e hrest h1 h2 h3

end BatchP2EasyI

-- ============================================================
-- 4. Batched Packed Middle Sweep (17 <= r < Re, EXACT Z!)
-- ============================================================
namespace BatchMiddle
open BatchUtil BatchTree

def MatchesG (T A S g r : ℕ) : Prop :=
  ∀ i < g * S, T.testBit i = true ↔ (g ∣ i ∧ Surv r (2 * (A + i / g) + 1))

theorem initialG (A d g : ℕ) (hg : 0 < g) : MatchesG (periodic g d) A (2 ^ d) g 3 := by
  intro i hi
  rw [testBit_full hg]
  constructor
  · rintro ⟨_, hgi⟩
    refine ⟨hgi, fun m hm h2 hd => ?_⟩
    have : m = 2 := by omega
    subst m; omega
  · rintro ⟨hgi, _⟩
    exact ⟨hi, hgi⟩

theorem skipG {T A S g a b : ℕ} (ht : MatchesG T A S g a) (ha : 2 ≤ a)
    (hab : a ≤ b) (hgap : ∀ p, a ≤ p → p < b → ¬ p.Prime) : MatchesG T A S g b := by
  intro i hi
  rw [ht i hi]
  constructor
  · rintro ⟨hgi, hs⟩
    refine ⟨hgi, fun m hm h2 hd => ?_⟩
    have hpr := Nat.minFac_prime (show m ≠ 1 by omega)
    have hle := Nat.minFac_le (show 0 < m by omega)
    have hlt : m.minFac < a := by
      by_contra! hma
      exact hgap _ hma (by omega) hpr
    exact hs _ hlt hpr.two_le ((Nat.minFac_dvd m).trans hd)
  · rintro ⟨hgi, hs⟩
    exact ⟨hgi, surv_mono hab hs⟩

theorem clearG {T A S g p pat : ℕ} (hg : 0 < g) (hp : p.Prime) (h3 : 3 ≤ p)
    (hv : ValidPatG S g (p, pat)) (ht : MatchesG T A S g p) :
    MatchesG (sieveSegG A S g [(p, pat)] T) A S g (p + 1) := by
  intro i hi
  rw [testBit_sieveSegG hg [(p, pat)] T (by intro e he; simp only [List.mem_singleton] at he; subst he; exact hv) i hi,
    ht i hi]
  simp only [List.mem_singleton, forall_eq]
  constructor
  · rintro ⟨⟨hgi, hs⟩, hnp⟩
    refine ⟨hgi, fun m hm h2 hd => ?_⟩
    by_cases he : m = p
    · subst he; exact hnp hgi hd
    · exact hs m (by omega) h2 hd
  · rintro ⟨hgi, hs⟩
    exact ⟨⟨hgi, fun m hm h2 hd => hs m (by omega) h2 hd⟩, fun _ hd => hs p (by omega) (by omega) hd⟩

private theorem bit_one {b : ℕ} (hb : b ≠ 0) : (1 : ℕ).testBit b = false :=
  Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) hb)

theorem fieldG {T A d g r : ℕ} (hg : 0 < g) (ht : MatchesG T A (2 ^ d) g r)
    {j : ℕ} (hj : j < 2 ^ d) :
    T / (2 ^ g) ^ j % 2 ^ g = if Surv r (2 * (A + j) + 1) then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hb : b < g
  · simp only [hb, decide_true, Bool.true_and]
    have hlim : g * j + b < g * 2 ^ d := by
      calc g * j + b < g * (j + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ g * 2 ^ d := Nat.mul_le_mul_left g hj
    have he := ht (g * j + b) hlim
    by_cases h0 : b = 0
    · subst b
      simp only [Nat.add_zero, dvd_mul_right, Nat.mul_div_cancel_left _ hg, true_and] at he
      by_cases hs : Surv r (2 * (A + j) + 1)
      · simpa [hs] using he.mpr hs
      · simpa [hs] using Bool.eq_false_iff.mpr (fun h => hs (he.mp h))
    · have hnd : ¬ g ∣ g * j + b := by
        rw [Nat.dvd_add_right (dvd_mul_right g j)]
        exact fun h => (Nat.le_of_dvd (by omega) h).not_gt hb
      have hfalse := Bool.eq_false_iff.mpr (fun h => hnd (he.mp h).1)
      simpa [bit_one h0, hfalse] using
        (show false = (if Surv r (2 * (A + j) + 1) then 1 else 0 : ℕ).testBit b by
          split <;> simp [bit_one h0])
  · have hb0 : b ≠ 0 := by omega
    simp only [hb, decide_false, Bool.false_and]
    split <;> simp [bit_one hb0]

theorem packG_prefix {T A d g r : ℕ} (hd : d < g) (ht : MatchesG T A (2 ^ d) g r)
    {j : ℕ} (hj : j < 2 ^ d) :
    Fc r (A + (j + 1)) = Fc r A + atFieldM (T * repMask d g) g (2 ^ g - 1) j := by
  rw [atFieldM_eq]
  let f := fun i => if Surv r (2 * (A + i) + 1) then 1 else 0
  have hb : ∀ i < 2 ^ d, pre f i < 2 ^ g := by
    intro i hi
    have hle : pre f i ≤ ∑ _a ∈ range (i + 1), 1 := by
      apply sum_le_sum; intro a _; dsimp [f]; split <;> decide
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at hle
    exact lt_of_le_of_lt (hle.trans hi) (Nat.pow_lt_pow_right (by decide) hd)
  have hf := prefix_field (t := T) (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : g ≠ 0))
    hj f (fun _ hj' => fieldG (by omega) ht hj') hb
  have hev : H2PackedRank.atField (T * repMask d g) g j = pre f j := by
    change ((T * ((2 ^ (g * 2 ^ d) - 1) / (2 ^ g - 1))) >>> (g * j)) % 2 ^ g = _
    rw [Nat.shiftRight_eq_div_pow]
    simpa only [← pow_mul] using hf
  rw [hev]
  unfold Fc pre
  simp only [card_filter]
  rw [sum_range_add]

def exactPop (B a u : ℕ) : ℕ :=
  if Nat.ble u a then 0 else classSum ((B >>> a) % 2 ^ (u - a)) 11 7 11 % 2047

def bits (B a b : ℕ) := (Ico a b).filter (fun i => B.testBit i)
def cut (w a b t : ℕ) :=
  let c := w / (2 * t + 1) + 1
  let m := if Nat.ble b c then b else c
  if Nat.ble a m then m else a
def target (w n : ℕ) := (w / n + 1) / 2
def prefixTotal (B w a b k A : ℕ) := ∑ n ∈ bits B a b, Fc k (min (target w n) A)

theorem cut_eq (w a b t : ℕ) : cut w a b t = max a (min b (w / (2 * t + 1) + 1)) := by
  unfold cut
  dsimp only
  split_ifs with h1 h2 h3
  · have := Nat.le_of_ble_eq_true h1; have := Nat.le_of_ble_eq_true h2; omega
  · have := Nat.le_of_ble_eq_true h1; have : ¬ (a ≤ b) := fun h => h2 (Nat.ble_eq.mpr h); omega
  · have : ¬ (b ≤ w / (2 * t + 1) + 1) := fun h => h1 (Nat.ble_eq.mpr h); have := Nat.le_of_ble_eq_true h3; omega
  · have : ¬ (b ≤ w / (2 * t + 1) + 1) := fun h => h1 (Nat.ble_eq.mpr h)
    have : ¬ (a ≤ w / (2 * t + 1) + 1) := fun h => h3 (Nat.ble_eq.mpr h); omega

theorem exactPop_eq {B a u : ℕ} (hu : u - a ≤ 1024) :
    exactPop B a u = (bits B a u).card := by
  unfold exactPop
  by_cases hua : u ≤ a
  · rw [Nat.ble_eq.mpr hua, if_pos rfl]
    have hempty : Ico a u = ∅ := by ext n; simp only [mem_Ico, notMem_empty, iff_false]; omega
    simp [bits, hempty]
  · have hbf : Nat.ble u a = false := Bool.eq_false_iff.mpr (fun h => hua (Nat.le_of_ble_eq_true h))
    rw [hbf, if_neg (by decide)]
    have hh := classSum_count (s := (B >>> a) % 2 ^ (u - a)) (g := 11) (W := 7) (M := 2047)
      (by decide) (by decide)
    have hcard_eq : cntBits ((B >>> a) % 2 ^ (u - a)) (11 * 2 ^ 7) = (bits B a u).card := by
      unfold cntBits bits
      apply card_bij (fun j _ => a + j)
      · intro j hj
        simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
          decide_eq_true_eq, Nat.testBit_shiftRight] at hj
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hj.2.2⟩
      · intro i _ j _ h; omega
      · intro n hn
        obtain ⟨hab, hbit⟩ := mem_filter.mp hn
        obtain ⟨han, hnb⟩ := mem_Ico.mp hab
        refine ⟨n - a, ?_, by omega⟩
        simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
          decide_eq_true_eq, Nat.testBit_shiftRight]
        exact ⟨by omega, by omega, by simpa [Nat.add_sub_of_le han] using hbit⟩
    have hlt : (bits B a u).card < 2047 := by
      have h1 : (bits B a u).card ≤ (Ico a u).card := card_filter_le _ _
      simp only [Nat.card_Ico] at h1
      omega
    rw [hcard_eq] at hh
    unfold Nat.ModEq at hh
    rw [Nat.mod_eq_of_lt hlt] at hh
    exact hh

theorem before {w a b n t : ℕ} (ha : a ≤ n) (hb : n < b) (hn : 0 < n) :
    n < cut w a b t ↔ t < target w n := by
  rw [cut_eq]
  have h := le_seg (x := w) (c := t + 1) hn (by omega)
  rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega] at h
  unfold target
  omega

theorem bits_split {a b c B : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℕ) :
    ∑ n ∈ bits B a c, f n = (∑ n ∈ bits B a b, f n) + ∑ n ∈ bits B b c, f n := by
  have hu : bits B a c = bits B a b ∪ bits B b c := by
    ext n
    simp only [bits, mem_union, mem_filter, mem_Ico]
    by_cases h : n < b
    · simp [h, show ¬ b ≤ n by omega, show n < c by omega]
    · simp [h, show b ≤ n by omega, show a ≤ n by omega]
  have hd : Disjoint (bits B a b) (bits B b c) := by
    rw [disjoint_left]
    intro n h1 h2
    exact (mem_Ico.mp (mem_filter.mp h1).1).2.not_ge (mem_Ico.mp (mem_filter.mp h2).1).1
  rw [hu, sum_union hd]

noncomputable def pieceG (P g mask full B w a b A S : ℕ) : ℕ :=
  let u := cut w a b (A + S)
  let v := cut w a b A
  exactPop B a u * full +
    lsum (fun n => atFieldM P g mask (target w n - A - 1)) (ivalA B u v)

theorem pieceG_eq {T B w a b A d g r : ℕ} (ht : MatchesG T A (2 ^ d) g r) (hd : d < g)
    (ha : 0 < a) (hab : a ≤ b) (hba : b - a ≤ 1024) :
    let P := T * repMask d g
    let mask := 2 ^ g - 1
    let full := atFieldM P g mask (2 ^ d - 1)
    prefixTotal B w a b r (A + 2 ^ d) = prefixTotal B w a b r A + pieceG P g mask full B w a b A (2 ^ d) := by
  set S := 2 ^ d
  have hS_pos : 1 ≤ S := Nat.one_le_pow d 2 (by decide)
  set P := T * repMask d g
  set mask := 2 ^ g - 1
  set full := atFieldM P g mask (S - 1)
  let u := cut w a b (A + S)
  let v := cut w a b A
  have hau : a ≤ u := by dsimp only [u]; rw [cut_eq]; exact le_max_left ..
  have hvb : v ≤ b := by dsimp only [v]; rw [cut_eq]; exact max_le hab (min_le_left ..)
  have huv : u ≤ v := by
    dsimp only [u, v]; rw [cut_eq, cut_eq]
    apply max_le_max_left; apply min_le_min_left
    exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 1
  unfold prefixTotal pieceG
  dsimp only
  rw [bits_split hau (huv.trans hvb), bits_split huv hvb,
    bits_split hau (huv.trans hvb), bits_split huv hvb]
  have hpart1 : ∑ n ∈ bits B a u, Fc r (min (target w n) (A + S)) =
      (∑ n ∈ bits B a u, Fc r (min (target w n) A)) + exactPop B a u * full := by
    have hfull := packG_prefix hd ht (j := S - 1) (by omega)
    rw [show S - 1 + 1 = S by omega] at hfull
    have hsum : ∑ n ∈ bits B a u, Fc r (min (target w n) (A + S)) =
        ∑ n ∈ bits B a u, (Fc r (min (target w n) A) + full) := by
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨h1, h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
      have hgt := (before (w := w) h1 (h2.trans_le (huv.trans hvb)) (by omega)).mp h2
      rw [min_eq_right (by omega : A + S ≤ target w n), min_eq_right (by omega : A ≤ target w n), hfull]
    rw [hsum, sum_add_distrib, sum_const, smul_eq_mul, exactPop_eq (by omega)]
  have hpart2 : ∑ n ∈ bits B u v, Fc r (min (target w n) (A + S)) =
      (∑ n ∈ bits B u v, Fc r (min (target w n) A)) +
      lsum (fun n => atFieldM P g mask (target w n - A - 1)) (ivalA B u v) := by
    have hsum : ∑ n ∈ bits B u v, Fc r (min (target w n) (A + S)) =
        ∑ n ∈ bits B u v, (Fc r (min (target w n) A) + atFieldM P g mask (target w n - A - 1)) := by
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨h1, h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
      have hgtA := (before (w := w) (t := A) (hau.trans h1) (h2.trans_le hvb) (by omega)).mp h2
      have hleAS := (before (w := w) (t := A + S) (hau.trans h1) (h2.trans_le hvb) (by omega)).not.mp (not_lt.mpr h1)
      have hδ1 : 1 ≤ target w n - A := by omega
      have hδS : target w n - A - 1 < S := by omega
      have hpk := packG_prefix hd ht hδS
      rw [show A + (target w n - A - 1 + 1) = target w n by omega] at hpk
      rw [min_eq_left (by omega : target w n ≤ A + S), min_eq_right (by omega : A ≤ target w n), hpk]
    rw [hsum, sum_add_distrib]
    congr 1
    change _ = lsum _ (ival B u v (Nat.log2 (v - u) + 1))
    rw [sum_ival (B := B) (a := u) (b := v) (le_of_lt Nat.lt_log2_self) (s := bits B u v)
      (fun n => by simp [bits, and_assoc])]
  have hpart3 : ∑ n ∈ bits B v b, Fc r (min (target w n) (A + S)) =
      ∑ n ∈ bits B v b, Fc r (min (target w n) A) := by
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨h1, h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have hleA := (before (w := w) (t := A) ((hau.trans huv).trans h1) h2 (by omega)).not.mp (not_lt.mpr h1)
    rw [min_eq_left (by omega : target w n ≤ A + S), min_eq_left (by omega : target w n ≤ A)]
  rw [hpart1, hpart2, hpart3]
  ring

noncomputable def rough (y r : ℕ) (PL : List ℕ) := roughMask (y + 1) (PL.filter (· ≤ r))
noncomputable def prior (y k : ℕ) (PL : List ℕ) := roughMask (y + 1) (PL.filter (· < k))
def nextR (R y p : ℕ) := R &&& (cEntry (y + 1) p).2

def signTotal (x y r A sg R : ℕ) := prefixTotal (sg &&& R) (x / r) (y / r + 1) (y + 1) r A
def level (x y r A P N R : ℕ) : ℤ := (signTotal x y r A P R : ℤ) - (signTotal x y r A N R : ℤ)

theorem level_zero (x y r P N R : ℕ) : level x y r 0 P N R = 0 := by
  simp [level, signTotal, prefixTotal, Fc]

theorem evalSign {x y r A sg R d : ℕ} (hr : 3 ≤ r) (hs : sg < 2 ^ (y + 1))
    (hd : y + 1 ≤ 2 ^ d) (hA : (x / (y + 1) + 1) / 2 ≤ A) :
    ((enumAcc d (leafMask sg R r y) (y / r + 1) []).map
      (fun n => (Φ (x / (n * r)) r : ℤ))).sum = (signTotal x y r A sg R : ℤ) := by
  have hlt : leafMask sg R r y < 2 ^ 2 ^ d := by
    change ((sg &&& R) >>> (y / r + 1)) < _
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ _).trans_lt ((Nat.and_le_left.trans_lt hs).trans_le
      (Nat.pow_le_pow_right (by decide) hd))
  rw [← sum_enum hlt (s := bits (sg &&& R) (y / r + 1) (y + 1))]
  · unfold signTotal prefixTotal
    push_cast
    apply sum_congr rfl
    intro n hn
    obtain ⟨hl, _⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have hnr := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mp (show y / r < n by omega)
    have hw := Nat.div_le_div_left (a := x) (show y + 1 ≤ n * r by omega) (by omega)
    have he : (x / r) / n = x / (n * r) := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm r n]
    rw [phi_Fc hr]
    simp only [target, he, min_eq_left (show (x / (n * r) + 1) / 2 ≤ A by omega)]
  · intro n
    simp only [bits, mem_filter, mem_Ico]
    change ((y / r + 1 ≤ n ∧ n < y + 1) ∧ (sg &&& R).testBit n = true) ↔
      y / r + 1 ≤ n ∧ ((sg &&& R) >>> (y / r + 1)).testBit (n - (y / r + 1)) = true
    by_cases h : y / r + 1 ≤ n
    · rw [Nat.testBit_shiftRight, Nat.add_sub_of_le h]
      have hh := mask_bit_le (Nat.and_le_left.trans_lt hs) (n := n) (m := sg &&& R)
      tauto
    · simp [h]

theorem level_final {x y r s d A : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d)
    (hr : r.Prime) (h3 : 3 ≤ r) (hy : r ≤ y) (hA : (x / (y + 1) + 1) / 2 ≤ A) :
    H2Lmo.Inner r (y + 1) y x = level x y r A (posMask y s PL) (negMask y s PL) (rough y r PL) := by
  have he := H2Masks.inner_eq (x := x) (M := 0) hPL hs hd hr hy (fun n => Φ (x / (n * r)) r) (fun _ _ _ => rfl)
  simp only [Int.ModEq, Nat.cast_zero, Int.emod_zero] at he
  rw [evalSign (A := A) h3 (posMask_lt ..) hd hA, evalSign (A := A) h3 (negMask_lt ..) hd hA] at he
  exact he

theorem nextR_ok {y p : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hp : p.Prime) (hy : p ≤ y) :
    nextR (prior y p PL) y p = rough y p PL := by
  have hpos (f : ℕ → Bool) : ∀ n ∈ PL.filter f, 0 < n :=
    fun n hn => ((hPL.mem n).mp (List.mem_filter.mp hn).1).1.pos
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < y + 1
  · apply Bool.eq_iff_iff.mpr
    change ((prior y p PL &&& cpat p (depthC (y + 1) p) (y + 1)).testBit j = true) ↔ _
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_cpat hp.pos (depthC_spec hp.pos) hj,
      decide_eq_true_eq, prior, rough, testBit_roughMask hj (hpos _), testBit_roughMask hj (hpos _)]
    constructor
    · rintro ⟨h1, h2⟩ q hq
      have ⟨hm, hb⟩ := List.mem_filter.mp hq
      have hle : q ≤ p := of_decide_eq_true hb
      by_cases he : q = p
      · simpa [he] using h2
      · exact h1 q (List.mem_filter.mpr ⟨hm, decide_eq_true (by omega : q < p)⟩)
    · intro h
      refine ⟨fun q hq => ?_, h p (List.mem_filter.mpr ⟨(hPL.mem p).mpr ⟨hp, hy⟩, by simp⟩)⟩
      have ⟨hq, hb⟩ := List.mem_filter.mp hq
      have hlt : q < p := of_decide_eq_true hb
      exact h q (List.mem_filter.mpr ⟨hq, decide_eq_true hlt.le⟩)
  · have hb := Nat.pow_le_pow_right (n := 2) (by decide) (show y + 1 ≤ j by omega)
    have h1 : nextR (prior y p PL) y p < 2 ^ j :=
      (Nat.and_le_left.trans_lt (roughMask_lt _ _)).trans_le hb
    have h2 : rough y p PL < 2 ^ j := (roughMask_lt _ _).trans_le hb
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]

theorem gap {y a p : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hap : a ≤ p)
    (hn : ∀ q, a ≤ q → q < p → ¬ q.Prime) : prior y a PL = prior y p PL := by
  unfold prior; congr 1; apply List.filter_congr; intro q hq
  have hp := ((hPL.mem q).mp hq).1
  have h : q < a ↔ q < p := ⟨fun h => by omega, fun h => by by_contra! h'; exact hn q h' h hp⟩
  simp [h]

theorem succ_prior (y p : ℕ) (PL : List ℕ) : prior y (p + 1) PL = rough y p PL := by
  unfold prior rough; congr 1; apply List.filter_congr; intro q _; simp [Nat.lt_succ_iff]

theorem frozen {x y r A S P N : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hr : 0 < r) (hy : r ≤ y) (h : x / r / (2 * A + 1) ≤ r) :
    level x y r (A + S) P N (rough y r PL) = level x y r A P N (rough y r PL) := by
  have hsign (sg : ℕ) : signTotal x y r (A + S) sg (rough y r PL) = signTotal x y r A sg (rough y r PL) := by
    unfold signTotal prefixTotal
    apply sum_congr rfl
    intro n hn
    obtain ⟨hn, hbit⟩ := mem_filter.mp hn
    obtain ⟨hn1, hn2⟩ := mem_Ico.mp hn
    have h1 := (Nat.le_div_iff_mul_le hr).mpr (show 1 * r ≤ y by simpa)
    have h2 : n ≠ 1 := by omega
    rw [Nat.testBit_and, Bool.and_eq_true] at hbit
    have hb := (testBit_roughMask hn2 (L := PL.filter (· ≤ r))
      (fun p hp => ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos)).mp hbit.2
    have hgt : r < n := by
      by_contra! hnr
      have hp := Nat.minFac_prime h2
      have hsmall := Nat.minFac_le (show 0 < n by omega)
      exact hb n.minFac (List.mem_filter.mpr ⟨(hPL.mem _).mpr ⟨hp, by omega⟩,
        decide_eq_true (by omega : n.minFac ≤ r)⟩) (Nat.minFac_dvd _)
    have he := le_seg (x := x / r) (p := n) (c := A + 1) (by omega) (by omega)
    rw [show 2 * (A + 1) - 1 = 2 * A + 1 by omega] at he
    have hA : target (x / r) n ≤ A := by unfold target; omega
    rw [min_eq_left (by omega), min_eq_left hA]
  unfold level; rw [hsign, hsign]

noncomputable def incSingle (P g mask full PR NR x y p A S : ℕ) : ℤ :=
  if Nat.ble (x / p / (2 * A + 1)) p then 0
  else
    let w := x / p
    let a := y / p + 1
    let b := y + 1
    (pieceG P g mask full PR w a b A S : ℤ) - (pieceG P g mask full NR w a b A S : ℤ)

noncomputable def mapAddInc (P g mask full PR NR y p A S : ℕ) : List ℕ → List ℤ → List ℤ
  | [], _ => []
  | _, [] => []
  | x :: xs, acc :: accs =>
    (acc + incSingle P g mask full PR NR x y p A S) ::
      mapAddInc P g mask full PR NR y p A S xs accs

noncomputable def batchBlockSweep (xmax y A S g mask rep PLm NLm : ℕ) (xs : List ℕ)
    (pats : List (ℕ × ℕ)) (T R : ℕ) (accs : List ℤ) : List ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → List ℤ → List ℤ) (fun _ _ accs => accs)
    (fun e _ ih T R accs =>
      if Nat.ble (xmax / e.1 / (2 * A + 1)) e.1 then accs
      else
        let R' := nextR R y e.1
        let accs' :=
          if Nat.ble 17 e.1 then
            let P := T * rep
            let full := atFieldM P g mask (S - 1)
            let PR := PLm &&& R'
            let NR := NLm &&& R'
            mapAddInc P g mask full PR NR y e.1 A S xs accs
          else accs
        let T' := sieveSegG A S g [e] T
        ih T' R' accs') pats T R accs

noncomputable def batchRunBlocks (xmax y d g mask rep initT PLm NLm RLm : ℕ) (xs : List ℕ)
    (pats : List (ℕ × ℕ)) (n : ℕ) (A : ℕ) (accs : List ℤ) : List ℤ :=
  let S := 2 ^ d
  Nat.rec (motive := fun _ => ℕ → List ℤ → List ℤ) (fun _ accs => accs)
    (fun _ ih a accs =>
      ih (a + S) (batchBlockSweep xmax y a S g mask rep PLm NLm xs pats initT RLm accs)) n A accs

def CoversPats (a b S g : ℕ) (pats : List (ℕ × ℕ)) : Prop :=
  (pats.map Prod.fst).Pairwise (· < ·) ∧
  (∀ e ∈ pats, ValidPatG S g e) ∧
  (∀ p, p ∈ pats.map Prod.fst ↔ p.Prime ∧ a ≤ p ∧ p < b)

noncomputable def totalM (x y A P N : ℕ) (PL : List ℕ) (pats : List (ℕ × ℕ)) : ℤ :=
  (pats.map (fun e => if 17 ≤ e.1 then level x y e.1 A P N (rough y e.1 PL) else 0)).sum

private theorem mapAddInc_length (P g mask full PR NR y p A S : ℕ) :
    ∀ xs accs, accs.length = xs.length →
      (mapAddInc P g mask full PR NR y p A S xs accs).length = xs.length := by
  intro xs
  induction xs with
  | nil => intro accs h; cases accs <;> simp_all [mapAddInc]
  | cons x xs ih =>
    intro accs h
    cases accs with
    | nil => simp at h
    | cons a as => simp only [mapAddInc, List.length_cons] at h ⊢; exact congrArg Nat.succ (ih as (by omega))

private theorem mapAddInc_getElem (P g mask full PR NR y p A S : ℕ) :
    ∀ (xs : List ℕ) (accs : List ℤ) (hlen : accs.length = xs.length) (i : ℕ) (hi : i < xs.length),
      (mapAddInc P g mask full PR NR y p A S xs accs)[i]'(by rw [mapAddInc_length _ _ _ _ _ _ _ _ _ _ xs accs hlen]; exact hi) =
        accs[i]'(hlen.symm ▸ hi) + incSingle P g mask full PR NR (xs[i]'hi) y p A S := by
  intro xs
  induction xs with
  | nil => intro _ _ i hi; simp at hi
  | cons x xs ih =>
    intro accs hlen i hi
    cases accs with
    | nil => simp at hlen
    | cons a as =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [mapAddInc, List.getElem_cons_succ]
        exact ih as (by simpa using hlen) i (by simpa using hi)

theorem batchBlockSweep_spec {xmax y A d g PLm NLm b : ℕ} {PL : List ℕ}
    (hPL : PrimeList y PL) (hd : d < g) (hy1024 : y + 1 ≤ 1024) (hb : b ≤ y + 1)
    (xs : List ℕ) (hxmax : ∀ x ∈ xs, x ≤ xmax) :
    ∀ (pats : List (ℕ × ℕ)) (a T : ℕ) (accs : List ℤ) (hlen : accs.length = xs.length),
      3 ≤ a → CoversPats a b (2 ^ d) g pats → MatchesG T A (2 ^ d) g a →
      let out := batchBlockSweep xmax y A (2 ^ d) g (2 ^ g - 1) (repMask d g) PLm NLm xs pats T (prior y a PL) accs
      ∃ hlen_out : out.length = xs.length,
        ∀ (i : ℕ) (hi : i < xs.length),
          out[i]'(hlen_out.symm ▸ hi) - accs[i]'(hlen.symm ▸ hi) =
            totalM (xs[i]'hi) y (A + 2 ^ d) PLm NLm PL pats - totalM (xs[i]'hi) y A PLm NLm PL pats := by
  intro pats
  induction pats with
  | nil =>
    intro a T accs hlen _ _ _
    exact ⟨hlen, fun i hi => by simp [batchBlockSweep, totalM]⟩
  | cons e ps ih =>
    intro a T accs hlen ha hc hT
    obtain ⟨hsort, hval, hmem⟩ := hc
    have he_mem : e.1 ∈ (e :: ps).map Prod.fst := by simp
    obtain ⟨hp, hap, hpb⟩ := (hmem e.1).mp he_mem
    have hlt := (List.pairwise_cons.mp hsort).1
    have hgap : ∀ q, a ≤ q → q < e.1 → ¬ q.Prime := by
      intro q hqa hqp hq
      have hm := (hmem q).mpr ⟨hq, hqa, by omega⟩
      rcases List.mem_cons.mp hm with h1 | h2
      · omega
      · have := hlt q h2; omega
    have hc' : CoversPats (e.1 + 1) b (2 ^ d) g ps := by
      refine ⟨(List.pairwise_cons.mp hsort).2, fun e' he' => hval e' (List.mem_cons_of_mem _ he'), fun q => ?_⟩
      constructor
      · intro hq
        obtain ⟨hpr, _, hqb⟩ := (hmem q).mp (List.mem_cons_of_mem _ hq)
        exact ⟨hpr, hlt q hq, hqb⟩
      · rintro ⟨hpr, hq1, hq2⟩
        exact (List.mem_cons.mp ((hmem q).mpr ⟨hpr, by omega, hq2⟩)).resolve_left (by omega)
    have hout_def : batchBlockSweep xmax y A (2 ^ d) g (2 ^ g - 1) (repMask d g) PLm NLm xs (e :: ps) T (prior y a PL) accs =
        if Nat.ble (xmax / e.1 / (2 * A + 1)) e.1 then accs
        else
          let R' := nextR (prior y a PL) y e.1
          let accs' :=
            if Nat.ble 17 e.1 then
              let P := T * repMask d g
              let full := atFieldM P g (2 ^ g - 1) (2 ^ d - 1)
              let PR := PLm &&& R'
              let NR := NLm &&& R'
              mapAddInc P g (2 ^ g - 1) full PR NR y e.1 A (2 ^ d) xs accs
            else accs
          batchBlockSweep xmax y A (2 ^ d) g (2 ^ g - 1) (repMask d g) PLm NLm xs ps (sieveSegG A (2 ^ d) g [e] T) R' accs' := rfl
    dsimp only
    rw [hout_def]
    by_cases hfr : xmax / e.1 / (2 * A + 1) ≤ e.1
    · have hbt : Nat.ble (xmax / e.1 / (2 * A + 1)) e.1 = true := Nat.ble_eq.mpr hfr
      simp only [hbt, ↓reduceIte]
      refine ⟨hlen, fun i hi => ?_⟩
      rw [sub_self]
      have hxle : xs[i]'hi ≤ xmax := hxmax _ (List.getElem_mem hi)
      have htot_eq : totalM (xs[i]'hi) y (A + 2 ^ d) PLm NLm PL (e :: ps) =
          totalM (xs[i]'hi) y A PLm NLm PL (e :: ps) := by
        unfold totalM
        apply congrArg List.sum
        apply List.map_congr_left
        intro e' he'
        have hm' := (hmem e'.1).mp (List.mem_map_of_mem he')
        have hge : e.1 ≤ e'.1 := by
          rcases List.mem_cons.mp he' with rfl | hps
          · exact le_rfl
          · exact (hlt e'.1 (List.mem_map_of_mem hps)).le
        have hfr' : (xs[i]'hi) / e'.1 / (2 * A + 1) ≤ e'.1 := by
          have h1 : (xs[i]'hi) / e'.1 ≤ xmax / e.1 :=
            le_trans (Nat.div_le_div_right hxle) (Nat.div_le_div_left hge hp.pos)
          have h2 := Nat.div_le_div_right (c := 2 * A + 1) h1
          omega
        by_cases h17 : 17 ≤ e'.1
        · rw [if_pos h17, if_pos h17, frozen hPL (by omega) (by omega) hfr']
        · rw [if_neg h17, if_neg h17]
      omega
    · have hbf : Nat.ble (xmax / e.1 / (2 * A + 1)) e.1 = false :=
        Bool.eq_false_iff.mpr (fun h' => hfr (Nat.le_of_ble_eq_true h'))
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hT_skip := skipG hT (by omega) hap hgap
      have hT_clr := clearG (by omega) hp (by omega) (hval e (by simp)) hT_skip
      have hR_eq : nextR (prior y a PL) y e.1 = prior y (e.1 + 1) PL := by
        rw [gap hPL hap hgap, nextR_ok hPL hp (by omega), succ_prior]
      set mask := 2 ^ g - 1
      set rep := repMask d g
      set R' := nextR (prior y a PL) y e.1
      set P := T * rep
      set full := atFieldM P g mask (2 ^ d - 1)
      set PR := PLm &&& R'
      set NR := NLm &&& R'
      set accs' := if Nat.ble 17 e.1 then mapAddInc P g mask full PR NR y e.1 A (2 ^ d) xs accs else accs
      have hlen' : accs'.length = xs.length := by
        dsimp only [accs']
        split_ifs
        · exact mapAddInc_length _ _ _ _ _ _ _ _ _ _ xs accs hlen
        · exact hlen
      obtain ⟨hlen_out, htail⟩ := ih (e.1 + 1) (sieveSegG A (2 ^ d) g [e] T) accs' hlen' (by omega) hc' hT_clr
      have hrec_eq : batchBlockSweep xmax y A (2 ^ d) g mask rep PLm NLm xs ps (sieveSegG A (2 ^ d) g [e] T) R' accs' =
          batchBlockSweep xmax y A (2 ^ d) g mask rep PLm NLm xs ps (sieveSegG A (2 ^ d) g [e] T) (prior y (e.1 + 1) PL) accs' := by
        rw [hR_eq]
      refine ⟨by rw [hrec_eq]; exact hlen_out, fun i hi => ?_⟩
      have htail_i := htail i hi
      have hR_rough : R' = rough y e.1 PL := by rw [hR_eq, succ_prior]
      have hhead : accs'[i]'(hlen'.symm ▸ hi) - accs[i]'(hlen.symm ▸ hi) =
          (if 17 ≤ e.1 then level (xs[i]'hi) y e.1 (A + 2 ^ d) PLm NLm (rough y e.1 PL) else 0) -
          (if 17 ≤ e.1 then level (xs[i]'hi) y e.1 A PLm NLm (rough y e.1 PL) else 0) := by
        by_cases h17 : 17 ≤ e.1
        · have haccs'_eq : accs' = mapAddInc P g mask full PR NR y e.1 A (2 ^ d) xs accs := by
            dsimp only [accs']; rw [Nat.ble_eq.mpr h17, if_pos rfl]
          have hacc_i : accs'[i]'(hlen'.symm ▸ hi) = accs[i]'(hlen.symm ▸ hi) + incSingle P g mask full PR NR (xs[i]'hi) y e.1 A (2 ^ d) := by
            have hget := mapAddInc_getElem P g mask full PR NR y e.1 A (2 ^ d) xs accs hlen i hi
            simpa [haccs'_eq] using hget
          rw [hacc_i, if_pos h17, if_pos h17]
          unfold incSingle
          by_cases hfx : (xs[i]'hi) / e.1 / (2 * A + 1) ≤ e.1
          · rw [Nat.ble_eq.mpr hfx, if_pos rfl, frozen hPL hp.pos (by omega) hfx]
            omega
          · have hfx_f : Nat.ble ((xs[i]'hi) / e.1 / (2 * A + 1)) e.1 = false :=
              Bool.eq_false_iff.mpr (fun h' => hfx (Nat.le_of_ble_eq_true h'))
            rw [hfx_f, if_neg (by decide)]
            have hba : (y + 1) - (y / e.1 + 1) ≤ 1024 :=
              (Nat.sub_le (y + 1) (y / e.1 + 1)).trans hy1024
            have hpP := pieceG_eq (B := PLm &&& rough y e.1 PL) (w := (xs[i]'hi) / e.1)
              (a := y / e.1 + 1) (b := y + 1) hT_skip hd (Nat.zero_lt_succ _)
              (Nat.succ_le_succ (Nat.div_le_self y e.1)) hba
            have hpN := pieceG_eq (B := NLm &&& rough y e.1 PL) (w := (xs[i]'hi) / e.1)
              (a := y / e.1 + 1) (b := y + 1) hT_skip hd (Nat.zero_lt_succ _)
              (Nat.succ_le_succ (Nat.div_le_self y e.1)) hba
            have hPR : PR = PLm &&& rough y e.1 PL := by simp [PR, hR_rough]
            have hNR : NR = NLm &&& rough y e.1 PL := by simp [NR, hR_rough]
            rw [hPR, hNR]
            unfold level signTotal
            dsimp only at hpP hpN ⊢
            rw [hpP, hpN]
            push_cast
            ring
        · have haccs'_eq : accs' = accs := by
            dsimp only [accs']
            have h17f : Nat.ble 17 e.1 = false := Bool.eq_false_iff.mpr (fun h' => h17 (Nat.le_of_ble_eq_true h'))
            rw [h17f, if_neg (by decide)]
          have hacc_i : accs'[i]'(hlen'.symm ▸ hi) = accs[i]'(hlen.symm ▸ hi) := by
            simp [haccs'_eq]
          rw [hacc_i, if_neg h17, if_neg h17]; omega
      have htot_cons : ∀ A', totalM (xs[i]'hi) y A' PLm NLm PL (e :: ps) =
          (if 17 ≤ e.1 then level (xs[i]'hi) y e.1 A' PLm NLm (rough y e.1 PL) else 0) +
          totalM (xs[i]'hi) y A' PLm NLm PL ps := fun _ => rfl
      rw [htot_cons, htot_cons]
      have hout_i : (batchBlockSweep xmax y A (2 ^ d) g mask rep PLm NLm xs ps (sieveSegG A (2 ^ d) g [e] T) R' accs')[i]'(by rw [hrec_eq]; exact hlen_out.symm ▸ hi) =
          (batchBlockSweep xmax y A (2 ^ d) g mask rep PLm NLm xs ps (sieveSegG A (2 ^ d) g [e] T) (prior y (e.1 + 1) PL) accs')[i]'(hlen_out.symm ▸ hi) := by
        simp [hrec_eq]
      change (batchBlockSweep xmax y A (2 ^ d) g mask rep PLm NLm xs ps (sieveSegG A (2 ^ d) g [e] T) R' accs')[i]'(by rw [hrec_eq]; exact hlen_out.symm ▸ hi) - accs[i]'(hlen.symm ▸ hi) = _
      rw [hout_i]
      omega

structure StateM (xs : List ℕ) (y Re s A : ℕ) (PL : List ℕ) (pats : List (ℕ × ℕ)) (accs : List ℤ) : Prop where
  hlen : accs.length = xs.length
  heq : ∀ (i : ℕ) (hi : i < xs.length),
    accs[i]'(hlen.symm ▸ hi) = totalM (xs[i]'hi) y A (posMask y s PL) (negMask y s PL) PL pats

theorem stateM_zero (xs : List ℕ) (y Re s : ℕ) (PL : List ℕ) (pats : List (ℕ × ℕ)) :
    StateM xs y Re s 0 PL pats (List.replicate xs.length 0) := by
  refine ⟨List.length_replicate, fun i hi => ?_⟩
  rw [List.getElem_replicate]
  symm
  unfold totalM
  induction pats with
  | nil => rfl
  | cons e ps ih =>
    simp only [List.map_cons, List.sum_cons, ih, add_zero]
    split_ifs <;> simp [level_zero]

theorem stateM_run {xmax y Re s d g PLm NLm RLm : ℕ} {PL : List ℕ} {pats : List (ℕ × ℕ)} {xs : List ℕ}
    (hPL : PrimeList y PL) (hd : d < g) (hy1024 : y + 1 ≤ 1024) (hRe : Re ≤ y + 1)
    (hxmax : ∀ x ∈ xs, x ≤ xmax)
    (hPLm : PLm = posMask y s PL) (hNLm : NLm = negMask y s PL) (hRLm : RLm = prior y 3 PL)
    (hc : CoversPats 3 Re (2 ^ d) g pats) :
    ∀ (n A : ℕ) (accs : List ℤ),
      StateM xs y Re s A PL pats accs →
      StateM xs y Re s (A + n * 2 ^ d) PL pats
        (batchRunBlocks xmax y d g (2 ^ g - 1) (repMask d g) (periodic g d) PLm NLm RLm xs pats n A accs) := by
  intro n
  induction n with
  | zero =>
    intro A accs hst
    simpa [batchRunBlocks] using hst
  | succ n ih =>
    intro A accs hst
    change StateM xs y Re s (A + (n + 1) * 2 ^ d) PL pats
      (batchRunBlocks xmax y d g (2 ^ g - 1) (repMask d g) (periodic g d) PLm NLm RLm xs pats n
        (A + 2 ^ d) (batchBlockSweep xmax y A (2 ^ d) g (2 ^ g - 1) (repMask d g) PLm NLm xs pats
          (periodic g d) RLm accs))
    obtain ⟨hlen_out, hstep⟩ := batchBlockSweep_spec (PLm := PLm) (NLm := NLm) hPL hd hy1024 hRe xs hxmax
      pats 3 (periodic g d) accs hst.hlen le_rfl hc (initialG A d g (by omega))
    have hsw_eq : batchBlockSweep xmax y A (2 ^ d) g (2 ^ g - 1) (repMask d g) PLm NLm xs pats (periodic g d) RLm accs =
        batchBlockSweep xmax y A (2 ^ d) g (2 ^ g - 1) (repMask d g) PLm NLm xs pats (periodic g d) (prior y 3 PL) accs := by
      rw [hRLm]
    have hst' : StateM xs y Re s (A + 2 ^ d) PL pats
        (batchBlockSweep xmax y A (2 ^ d) g (2 ^ g - 1) (repMask d g) PLm NLm xs pats
          (periodic g d) RLm accs) := by
      refine ⟨by rw [hsw_eq]; exact hlen_out, fun i hi => ?_⟩
      have h1 := hstep i hi
      have h2 := hst.heq i hi
      have htot : totalM (xs[i]'hi) y (A + 2 ^ d) PLm NLm PL pats - totalM (xs[i]'hi) y A PLm NLm PL pats =
          totalM (xs[i]'hi) y (A + 2 ^ d) (posMask y s PL) (negMask y s PL) PL pats -
          totalM (xs[i]'hi) y A (posMask y s PL) (negMask y s PL) PL pats := by rw [hPLm, hNLm]
      rw [htot] at h1
      have h3 : (batchBlockSweep xmax y A (2 ^ d) g (2 ^ g - 1) (repMask d g) PLm NLm xs pats (periodic g d) RLm accs)[i]'(by rw [hsw_eq]; exact hlen_out.symm ▸ hi) =
          (batchBlockSweep xmax y A (2 ^ d) g (2 ^ g - 1) (repMask d g) PLm NLm xs pats (periodic g d) (prior y 3 PL) accs)[i]'(hlen_out.symm ▸ hi) := by
        simp [hsw_eq]
      rw [h3]; omega
    have hfin := ih (A + 2 ^ d) _ hst'
    rwa [show A + 2 ^ d + n * 2 ^ d = A + (n + 1) * 2 ^ d by ring] at hfin

theorem stateM_finish {xs : List ℕ} {y Re s dM A : ℕ} {PL : List ℕ} {pats : List (ℕ × ℕ)} {accs : List ℤ}
    {S g : ℕ} (hPL : PrimeList y PL) (hRe : Re ≤ y + 1)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hdM : y + 1 ≤ 2 ^ dM)
    (hc : CoversPats 3 Re S g pats)
    (hst : StateM xs y Re s A PL pats accs)
    {i : ℕ} (hi : i < xs.length) (hA : ((xs[i]'hi) / (y + 1) + 1) / 2 ≤ A) :
    ∑ r ∈ (Ico 17 Re).filter Nat.Prime, H2Lmo.Inner r (y + 1) y (xs[i]'hi) = accs[i]'(hst.hlen.symm ▸ hi) := by
  rw [hst.heq i hi]
  obtain ⟨hsort, _, hmem⟩ := hc
  have hnd : (pats.map Prod.fst).Nodup := hsort.imp (fun h => ne_of_lt h)
  have heq : (Ico 17 Re).filter Nat.Prime = ((pats.map Prod.fst).toFinset).filter (fun p => 17 ≤ p) := by
    ext p
    simp only [mem_filter, mem_Ico, List.mem_toFinset, hmem]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨hp, by omega, h2⟩, h1⟩
    · rintro ⟨⟨hp, _, h2⟩, h1⟩; exact ⟨⟨h1, h2⟩, hp⟩
  rw [heq, sum_filter, List.sum_toFinset (fun p => if 17 ≤ p then H2Lmo.Inner p (y + 1) y (xs[i]'hi) else 0) hnd]
  unfold totalM
  rw [List.map_map]
  have hmap : pats.map ((fun p => if 17 ≤ p then H2Lmo.Inner p (y + 1) y (xs[i]'hi) else 0) ∘ Prod.fst) =
      pats.map (fun e => if 17 ≤ e.1 then level (xs[i]'hi) y e.1 A (posMask y s PL) (negMask y s PL) (rough y e.1 PL) else 0) := by
    apply List.map_congr_left
    intro e he
    obtain ⟨hpr, h3, hlt⟩ := (hmem e.1).mp (List.mem_map_of_mem he)
    dsimp only [Function.comp]
    by_cases h17 : 17 ≤ e.1
    · rw [if_pos h17, if_pos h17, level_final hPL hs hdM hpr h3 (by omega) hA]
    · rw [if_neg h17, if_neg h17]
  rw [hmap]

theorem coversPats_of_primes {y Re d g : ℕ} {PL : List ℕ}
    (hPL : PrimeList y PL) (hsort : PL.Pairwise (· < ·)) (hRe : Re ≤ y + 1) :
    CoversPats 3 Re (2 ^ d) g (H2PackedRank.pats (2 ^ d) g (PL.filter (fun p => decide (3 ≤ p ∧ p < Re)))) := by
  set l := PL.filter (fun p => decide (3 ≤ p ∧ p < Re))
  have hl_mem : ∀ p, p ∈ l ↔ p.Prime ∧ 3 ≤ p ∧ p < Re := by
    intro p
    simp only [l, List.mem_filter, hPL.mem, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hp, _⟩, h3, hlt⟩; exact ⟨hp, h3, hlt⟩
    · rintro ⟨hp, h3, hlt⟩; exact ⟨⟨hp, by omega⟩, h3, hlt⟩
  have hl_odd : l.filter (fun p => Nat.beq (Nat.mod p 2) 1) = l := by
    rw [List.filter_eq_self]
    intro p hp
    obtain ⟨hpr, h3, _⟩ := (hl_mem p).mp hp
    exact Nat.beq_eq.mpr (hpr.eq_two_or_odd.resolve_left (by omega))
  have hmap_fst : (H2PackedRank.pats (2 ^ d) g l).map Prod.fst = l := by
    unfold H2PackedRank.pats
    rw [lmap_eq, hl_odd, List.map_map]
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left (fun p _ => rfl)
  refine ⟨?_, fun e he => H2PackedRank.valid e he, fun p => by rw [hmap_fst]; exact hl_mem p⟩
  rw [hmap_fst]
  exact hsort.filter _

-- Pure-Nat.* + Bool.rec fast evaluators (16x faster, proved pointwise equal to batchRunBlocks!)
def cutF (w a b t : ℕ) : ℕ :=
  let c := Nat.add (Nat.div w (Nat.add (Nat.mul 2 t) 1)) 1
  let m := Bool.rec c b (Nat.ble b c)
  Bool.rec a m (Nat.ble a m)

def exactPopF (B a u : ℕ) : ℕ :=
  Bool.rec (Nat.mod (classSum (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub u a))) 11 7 11) 2047) 0 (Nat.ble u a)

noncomputable def pieceF (P g mask full B w a b A S : ℕ) : ℕ :=
  let u := cutF w a b (Nat.add A S)
  let v := cutF w a b A
  let part1 := Nat.mul (exactPopF B a u) full
  let part2 := Bool.rec (lsum (fun n => atFieldM P g mask (Nat.sub (Nat.sub (Nat.div (Nat.add (Nat.div w n) 1) 2) A) 1)) (ivalA B u v)) 0 (Nat.ble v u)
  Nat.add part1 part2

noncomputable def incF (P g mask full PR NR x y p A S : ℕ) : ℤ :=
  Bool.rec
    (let w := Nat.div x p
     let a := Nat.add (Nat.div y p) 1
     let b := Nat.add y 1
     Int.sub (Int.ofNat (pieceF P g mask full PR w a b A S)) (Int.ofNat (pieceF P g mask full NR w a b A S)))
    0 (Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p)

noncomputable def mapAddF (P g mask full PR NR y p A S : ℕ) : List ℕ → List ℤ → List ℤ
  | [], _ => []
  | _, [] => []
  | x :: xs, acc :: accs =>
    Int.add acc (incF P g mask full PR NR x y p A S) :: mapAddF P g mask full PR NR y p A S xs accs

noncomputable def sweepF (xmax y A S g mask rep PLm NLm : ℕ) (xs : List ℕ)
    (pats : List (ℕ × ℕ)) (T R : ℕ) (accs : List ℤ) : List ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → List ℤ → List ℤ) (fun _ _ accs => accs)
    (fun e _ ih T R accs =>
      Bool.rec
        (let R1 := Nat.land R (cEntry (Nat.add y 1) e.1).2
         let accs1 := Bool.rec accs
           (let P := Nat.mul T rep
            let full := atFieldM P g mask (Nat.sub S 1)
            mapAddF P g mask full (Nat.land PLm R1) (Nat.land NLm R1) y e.1 A S xs accs)
           (Nat.ble 17 e.1)
         ih (sieveSegG A S g [e] T) R1 accs1)
        accs (Nat.ble (Nat.div (Nat.div xmax e.1) (Nat.add (Nat.mul 2 A) 1)) e.1)) pats T R accs

noncomputable def batchRunF (xmax y d g mask rep initT PLm NLm RLm : ℕ) (xs : List ℕ)
    (pats : List (ℕ × ℕ)) (n A : ℕ) (accs : List ℤ) : List ℤ :=
  let S := Nat.pow 2 d
  Nat.rec (motive := fun _ => ℕ → List ℤ → List ℤ) (fun _ accs => accs)
    (fun _ ih a accs => ih (Nat.add a S) (sweepF xmax y a S g mask rep PLm NLm xs pats initT RLm accs)) n A accs

private theorem cutF_eq (w a b t : ℕ) : cutF w a b t = cut w a b t := by
  change Bool.rec (motive := fun _ => ℕ) a
      (Bool.rec (motive := fun _ => ℕ) (w / (2 * t + 1) + 1) b (Nat.ble b (w / (2 * t + 1) + 1)))
      (Nat.ble a (Bool.rec (motive := fun _ => ℕ) (w / (2 * t + 1) + 1) b (Nat.ble b (w / (2 * t + 1) + 1)))) =
    if Nat.ble a (if Nat.ble b (w / (2 * t + 1) + 1) then b else w / (2 * t + 1) + 1) then
      if Nat.ble b (w / (2 * t + 1) + 1) then b else w / (2 * t + 1) + 1
    else a
  cases h1 : Nat.ble b (w / (2 * t + 1) + 1) <;> dsimp only
  · cases h2 : Nat.ble a (w / (2 * t + 1) + 1) <;> simp [h1, h2]
  · cases h2 : Nat.ble a b <;> simp [h1, h2]

private theorem exactPopF_eq (B a u : ℕ) : exactPopF B a u = exactPop B a u := by
  unfold exactPopF exactPop
  cases Nat.ble u a <;> rfl

private theorem pieceF_eq (P g mask full B w a b A S : ℕ) :
    pieceF P g mask full B w a b A S = pieceG P g mask full B w a b A S := by
  unfold pieceF pieceG
  dsimp only
  rw [cutF_eq, cutF_eq, exactPopF_eq]
  set u := cut w a b (A + S)
  set v := cut w a b A
  cases h : Nat.ble v u with
  | false => rfl
  | true =>
    have hvu : v ≤ u := Nat.le_of_ble_eq_true h
    have hnil : ivalA B u v = [] := by
      have hsub : v - u = 0 := Nat.sub_eq_zero_of_le hvu
      change enumAcc ((v - u).log2 + 1) ((B >>> u) % 2 ^ (v - u)) u [] = []
      rw [hsub]
      simp [enumAcc, Nat.mod_one]
    rw [hnil]; rfl

private theorem incF_eq (P g mask full PR NR x y p A S : ℕ) :
    incF P g mask full PR NR x y p A S = incSingle P g mask full PR NR x y p A S := by
  unfold incF incSingle
  cases Nat.ble (x / p / (2 * A + 1)) p
  · dsimp only; rw [pieceF_eq, pieceF_eq]; rfl
  · rfl

private theorem mapAddF_eq (P g mask full PR NR y p A S : ℕ) :
    ∀ xs accs, mapAddF P g mask full PR NR y p A S xs accs = mapAddInc P g mask full PR NR y p A S xs accs := by
  intro xs
  induction xs with
  | nil => intro accs; cases accs <;> rfl
  | cons x xs ih =>
    intro accs
    cases accs with
    | nil => rfl
    | cons a as =>
      simp only [mapAddF, mapAddInc, incF_eq, ih]
      rfl

private theorem sweepF_eq (xmax y A S g mask rep PLm NLm : ℕ) (xs : List ℕ) :
    ∀ pats T R accs, sweepF xmax y A S g mask rep PLm NLm xs pats T R accs =
      batchBlockSweep xmax y A S g mask rep PLm NLm xs pats T R accs := by
  intro pats
  induction pats with
  | nil => intro _ _ _; rfl
  | cons e ps ih =>
    intro T R accs
    change Bool.rec (motive := fun _ => List ℤ)
      (sweepF xmax y A S g mask rep PLm NLm xs ps (sieveSegG A S g [e] T) (nextR R y e.1)
        (Bool.rec (motive := fun _ => List ℤ) accs
          (mapAddF (T * rep) g mask (atFieldM (T * rep) g mask (S - 1))
            (PLm &&& nextR R y e.1) (NLm &&& nextR R y e.1) y e.1 A S xs accs)
          (Nat.ble 17 e.1)))
      accs (Nat.ble (xmax / e.1 / (2 * A + 1)) e.1) =
      if Nat.ble (xmax / e.1 / (2 * A + 1)) e.1 then accs
      else batchBlockSweep xmax y A S g mask rep PLm NLm xs ps (sieveSegG A S g [e] T) (nextR R y e.1)
        (if Nat.ble 17 e.1 then
          mapAddInc (T * rep) g mask (atFieldM (T * rep) g mask (S - 1))
            (PLm &&& nextR R y e.1) (NLm &&& nextR R y e.1) y e.1 A S xs accs
         else accs)
    cases Nat.ble (xmax / e.1 / (2 * A + 1)) e.1
    · dsimp only
      rw [ih]
      cases Nat.ble 17 e.1
      · simp
      · dsimp only; rw [mapAddF_eq]; simp
    · rfl

theorem batchRunF_eq (xmax y d g mask rep initT PLm NLm RLm : ℕ) (xs : List ℕ) (pats : List (ℕ × ℕ)) :
    ∀ n A accs, batchRunF xmax y d g mask rep initT PLm NLm RLm xs pats n A accs =
      batchRunBlocks xmax y d g mask rep initT PLm NLm RLm xs pats n A accs := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro A accs
    change batchRunF xmax y d g mask rep initT PLm NLm RLm xs pats n (A + 2 ^ d)
        (sweepF xmax y A (2 ^ d) g mask rep PLm NLm xs pats initT RLm accs) =
      batchRunBlocks xmax y d g mask rep initT PLm NLm RLm xs pats n (A + 2 ^ d)
        (batchBlockSweep xmax y A (2 ^ d) g mask rep PLm NLm xs pats initT RLm accs)
    rw [ih, sweepF_eq]

theorem stateM_runF {xmax y Re s d g PLm NLm RLm : ℕ} {PL : List ℕ} {pats : List (ℕ × ℕ)} {xs : List ℕ}
    (hPL : PrimeList y PL) (hd : d < g) (hy1024 : y + 1 ≤ 1024) (hRe : Re ≤ y + 1)
    (hxmax : ∀ x ∈ xs, x ≤ xmax)
    (hPLm : PLm = posMask y s PL) (hNLm : NLm = negMask y s PL) (hRLm : RLm = prior y 3 PL)
    (hc : CoversPats 3 Re (2 ^ d) g pats) (n A : ℕ) (accs : List ℤ)
    (hst : StateM xs y Re s A PL pats accs) :
    StateM xs y Re s (A + n * 2 ^ d) PL pats
      (batchRunF xmax y d g (2 ^ g - 1) (repMask d g) (periodic g d) PLm NLm RLm xs pats n A accs) := by
  rw [batchRunF_eq]
  exact stateM_run hPL hd hy1024 hRe hxmax hPLm hNLm hRLm hc n A accs hst

end BatchMiddle

-- ============================================================
-- 5. Combine all 4 LMO components -> exact Nat.primeCounting x!
-- ============================================================
namespace BatchAssemble
open BatchUtil

theorem spec_split {y Re x : ℕ} (h17 : 17 ≤ Re) (hRe : Re ≤ y + 1) :
    Spec (y + 1) y x =
      (∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (y + 1) y x) +
      (∑ r ∈ (Ico 17 Re).filter Nat.Prime, H2Lmo.Inner r (y + 1) y x) +
      (∑ r ∈ (Icc Re y).filter Nat.Prime, H2Lmo.Inner r (y + 1) y x) := by
  unfold Spec
  have h1 : (range (y + 1)).filter Nat.Prime =
      ((range 17).filter Nat.Prime ∪ (Ico 17 Re).filter Nat.Prime) ∪ (Icc Re y).filter Nat.Prime := by
    ext r
    simp only [mem_union, mem_filter, mem_range, mem_Ico, mem_Icc]
    by_cases hA : r < 17
    · simp [hA, show r < y + 1 by omega, show ¬ 17 ≤ r by omega, show ¬ Re ≤ r by omega]
    · by_cases hB : r < Re
      · simp [hA, hB, show r < y + 1 by omega, show 17 ≤ r by omega, show ¬ Re ≤ r by omega]
      · simp [hA, hB, show Re ≤ r by omega]
  have hd1 : Disjoint ((range 17).filter Nat.Prime) ((Ico 17 Re).filter Nat.Prime) := by
    rw [disjoint_left]; intro r h1 h2; simp only [mem_filter, mem_range, mem_Ico] at h1 h2; omega
  have hd2 : Disjoint ((range 17).filter Nat.Prime ∪ (Ico 17 Re).filter Nat.Prime) ((Icc Re y).filter Nat.Prime) := by
    rw [disjoint_left]; intro r h1 h2; simp only [mem_union, mem_filter, mem_range, mem_Ico, mem_Icc] at h1 h2; omega
  rw [h1, sum_union hd2, sum_union hd1]

theorem lmo_point_exact {x y Re K piY nP2 p2fc eI piVal : ℕ} {ordSub mid : ℤ}
    (h17 : 17 ≤ Re) (hRe : Re ≤ y + 1) (hy1 : 1 ≤ y) (h2K : 2 ≤ K)
    (hK : x < K ^ 2) (hK2 : (K - 1) ^ 2 ≤ x) (hy : x < (y + 1) ^ 3) (hyK : y + 1 ≤ K)
    (hpiY : Nat.primeCounting y = piY)
    (hnP2 : ((Ico (y + 1) K).filter Nat.Prime).card = nP2)
    (hordSub : Ord (y + 1) y x - ∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (y + 1) y x = ordSub)
    (hmid : ∑ r ∈ (Ico 17 Re).filter Nat.Prime, H2Lmo.Inner r (y + 1) y x = mid)
    (heI : (eI : ℤ) = - ∑ r ∈ (Icc Re y).filter Nat.Prime, H2Lmo.Inner r (y + 1) y x)
    (hp2 : ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Fc (y + 1) ((x / p + 1) / 2) = p2fc)
    (heq : (piVal : ℤ) = ordSub - mid + (eI : ℤ) - (p2fc : ℤ) + ((nP2 * (nP2 + 1) / 2 : ℕ) : ℤ) + (piY : ℤ) - 1) :
    Nat.primeCounting x = piVal := by
  have hm := H2Assemble.master hK hK2 h2K hy hyK hy1
  have hsp := spec_split (x := x) h17 hRe
  have hpiK : Nat.primeCounting (K - 1) = piY + nP2 := by
    rw [pi_sub_one (by omega : y < K), hpiY, hnP2]
  have hsum_p : 2 * (∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Nat.primeCounting (p - 1)) =
      nP2 * (2 * piY + nP2 - 1) := by
    rw [sum_pi_sub_one, hpiY, hnP2]
  have hsum_p2 : ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, (1 + Nat.primeCounting (x / p)) =
      p2fc + nP2 * piY := by
    have hterm : ∀ p ∈ (Ico (y + 1) K).filter Nat.Prime,
        1 + Nat.primeCounting (x / p) = Fc (y + 1) ((x / p + 1) / 2) + piY := by
      intro p hp
      simp only [mem_filter, mem_Ico] at hp
      have hsq : p * p ≤ x := by
        have hpk : p ≤ K - 1 := by omega
        have h2 : p ^ 2 ≤ (K - 1) ^ 2 := Nat.pow_le_pow_left hpk 2
        nlinarith
      have hxp_lo : y + 1 ≤ x / p + 1 := by
        have : p ≤ x / p := (Nat.le_div_iff_mul_le hp.2.pos).mpr hsq
        omega
      have hxp_hi : x / p < (y + 1) ^ 2 := by
        have h1 := Nat.div_le_div_left (a := x) hp.1.1 (by omega)
        have h2 : x / (y + 1) < (y + 1) ^ 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith [show (y + 1) ^ 2 * (y + 1) = (y + 1) ^ 3 by ring])
        omega
      have hpe := phi_easy (z := x / p) (k := y + 1) (by omega) hxp_hi hxp_lo
      rw [phi_Fc (by omega), show y + 1 - 1 = y by omega, hpiY] at hpe
      omega
    rw [sum_congr rfl hterm, sum_add_distrib, hp2, sum_const, hnP2, smul_eq_mul]
  have htri : 2 * (nP2 * (nP2 + 1) / 2) = nP2 * (nP2 + 1) := by
    have hev : Even (nP2 * (nP2 + 1)) := Nat.even_mul_succ_self nP2
    obtain ⟨t, ht⟩ := hev
    omega
  have hp2_z : (∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ)) =
      (p2fc : ℤ) + (nP2 : ℤ) * (piY : ℤ) := by
    rw [← Nat.cast_sum, hsum_p2]; push_cast; rfl
  have hsump_z : 2 * (∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, ((Nat.primeCounting (p - 1) : ℕ) : ℤ)) =
      2 * ((nP2 : ℤ) * (piY : ℤ)) + (nP2 : ℤ) * (nP2 : ℤ) - (nP2 : ℤ) := by
    have h2 : (2 * (∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Nat.primeCounting (p - 1)) : ℕ) =
        nP2 * (2 * piY + nP2 - 1) := hsum_p
    rcases Nat.eq_zero_or_pos nP2 with rfl | hn
    · rw [Finset.card_eq_zero.mp hnP2]; simp
    · have hge1 : 1 ≤ 2 * piY + nP2 := by omega
      have h2z : ((2 * (∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Nat.primeCounting (p - 1)) : ℕ) : ℤ) =
          ((nP2 * (2 * piY + nP2 - 1) : ℕ) : ℤ) := congrArg Nat.cast h2
      rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hge1] at h2z
      push_cast at h2z
      linarith
  rw [hp2_z, hpiK, hsp] at hm
  have htri_z : (2 : ℤ) * ((nP2 * (nP2 + 1) / 2 : ℕ) : ℤ) = (nP2 : ℤ) * (nP2 : ℤ) + (nP2 : ℤ) := by
    have hz : ((2 * (nP2 * (nP2 + 1) / 2) : ℕ) : ℤ) = ((nP2 * (nP2 + 1) : ℕ) : ℤ) := congrArg Nat.cast htri
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hz
    simp only [Nat.cast_ofNat] at hz
    linarith
  have hpi_eq : (Nat.primeCounting x : ℤ) = (piVal : ℤ) := by
    push_cast at hm
    linarith
  exact_mod_cast hpi_eq

structure LmoRow where
  x : ℕ
  K : ℕ
  nP2 : ℕ
  p2fc : ℕ
  ordSub : ℤ
  eI : ℕ
  mid : ℤ
  piVal : ℕ

def checkLmoRowMeta (y Re piY xmax Kmax Aend limP2 powP2 powI : ℕ) (r : LmoRow) : Bool :=
  Nat.ble r.x xmax &&
  Nat.ble r.K Kmax &&
  Nat.ble 2 r.K &&
  Nat.blt r.x (r.K ^ 2) &&
  Nat.ble ((r.K - 1) ^ 2) r.x &&
  Nat.blt r.x ((y + 1) ^ 3) &&
  Nat.ble (y + 1) r.K &&
  Nat.ble (y * y) r.x &&
  Nat.blt r.x (Re ^ 4) &&
  Nat.ble ((r.x / (y + 1) + 1) / 2) Aend &&
  Nat.ble ((r.x / (y + 1) + 1) / 2) powP2 &&
  Nat.ble ((r.x / (y + 1) + 1) / 2) limP2 &&
  Nat.ble ((r.x / (Re * Re) + 1) / 2) powI &&
  decide ((r.piVal : ℤ) = r.ordSub - r.mid + (r.eI : ℤ) - (r.p2fc : ℤ) +
    ((r.nP2 * (r.nP2 + 1) / 2 : ℕ) : ℤ) + (piY : ℤ) - 1)

def checkLmoMeta (y Re piY xmax Kmax Aend limP2 powP2 powI : ℕ) : List LmoRow → Bool
  | [] => true
  | r :: rest =>
    checkLmoRowMeta y Re piY xmax Kmax Aend limP2 powP2 powI r &&
    checkLmoMeta y Re piY xmax Kmax Aend limP2 powP2 powI rest

theorem checkLmoMeta_mem {y Re piY xmax Kmax Aend limP2 powP2 powI : ℕ} :
    ∀ (rows : List LmoRow),
      checkLmoMeta y Re piY xmax Kmax Aend limP2 powP2 powI rows = true →
      ∀ r ∈ rows, checkLmoRowMeta y Re piY xmax Kmax Aend limP2 powP2 powI r = true := by
  intro rows
  induction rows with
  | nil => intro _ r hr; simp at hr
  | cons hd rest ih =>
    intro h r hr
    simp only [checkLmoMeta, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hrest
    · exact h.1
    · exact ih h.2 r hrest

theorem lmo_rows_sound {y Re piY xmax Kmax Aend s dM dP2 gP2 limP2 hP2 dI gI S g : ℕ}
    {PLy PLe Sps PLK : List ℕ} {pats : List (ℕ × ℕ)} {rows : List LmoRow}
    (h17 : 17 ≤ Re) (hRe : Re ≤ y + 1) (hy13 : 13 ≤ y) (hyRe : y < Re * Re)
    (hPLy : PrimeList y PLy) (hPLe : PrimeList (Re - 1) PLe)
    (hpiY : Nat.primeCounting y = piY)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hdM : y + 1 ≤ 2 ^ dM)
    (hdP2_1 : 1 ≤ dP2) (hdP2 : dP2 < gP2) (hPLK_sort : PLK.Pairwise (· < ·))
    (hPLK_mem : ∀ p, p ∈ PLK ↔ p.Prime ∧ y < p ∧ p < Kmax)
    (hdI : dI < gI) (hSps_sort : Sps.Pairwise (· < ·))
    (hSps_mem : ∀ p, p ∈ Sps ↔ p.Prime ∧ Re ≤ p ∧ p ≤ y)
    (hc : BatchMiddle.CoversPats 3 Re S g pats)
    (hmeta : checkLmoMeta y Re piY xmax Kmax Aend (limP2 * 2 ^ dP2) (2 ^ hP2 * 2 ^ dP2) (2 ^ dI) rows = true)
    (hord : BatchOrdSmall.checkOrdSub (BatchOrdSmall.mkSmallLists y s dM PLy)
      (rows.map (fun r => (r.x, r.ordSub))) = true)
    (hp2 : BatchP2EasyI.checkP2 gP2 (2 ^ gP2 - 1) (2 ^ dP2 - 1) (2 ^ (dP2 + hP2 - 1))
      (BatchTree.buildTree dP2 gP2 limP2 hP2 PLy) PLK
      (rows.map (fun r => (r.x, r.K, r.nP2, r.p2fc))) = true)
    (heI : BatchP2EasyI.checkEasyI (H2PackedRank.packed 0 dI gI PLe) gI (2 ^ gI - 1) Sps
      (rows.map (fun r => (r.x, r.eI))) = true)
    (hmid : BatchMiddle.StateM (rows.map LmoRow.x) y Re s Aend PLy pats (rows.map LmoRow.mid)) :
    ∀ r ∈ rows, Nat.primeCounting r.x = r.piVal := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  have hm := checkLmoMeta_mem rows hmeta (rows[i]'hi) (List.getElem_mem hi)
  simp only [checkLmoRowMeta, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hKmax⟩, h2K⟩, hK⟩, hK2⟩, hy3⟩, hyK⟩, hy2x⟩, hRe4⟩, hAend⟩, hpowP2⟩, hlimP2⟩, hpowI⟩, heq⟩ := hm
  have hord_i := BatchOrdSmall.checkOrdSub_sound hPLy hs hdM hy13 _ hord
    ((rows[i]'hi).x, (rows[i]'hi).ordSub) (List.mem_map.mpr ⟨rows[i]'hi, List.getElem_mem hi, rfl⟩)
  have hp2_i := BatchP2EasyI.checkP2_sound (by omega) hdP2_1 hdP2 hPLy hPLK_sort hPLK_mem _ hp2
    ((rows[i]'hi).x, (rows[i]'hi).K, (rows[i]'hi).nP2, (rows[i]'hi).p2fc)
    (List.mem_map.mpr ⟨rows[i]'hi, List.getElem_mem hi, rfl⟩)
    (Nat.le_of_ble_eq_true hKmax) (Nat.le_of_ble_eq_true hK2) (Nat.le_of_ble_eq_true hyK)
    (Nat.le_of_ble_eq_true hpowP2) (Nat.le_of_ble_eq_true hlimP2)
  have heI_i := BatchP2EasyI.checkEasyI_sound (by omega) hdI hPLe hyRe hSps_sort hSps_mem _ heI
    ((rows[i]'hi).x, (rows[i]'hi).eI) (List.mem_map.mpr ⟨rows[i]'hi, List.getElem_mem hi, rfl⟩)
    (Nat.le_of_ble_eq_true hy2x) (Nat.blt_eq.mp hRe4)
    (Nat.le_of_ble_eq_true hpowI)
  have hmid_i := BatchMiddle.stateM_finish hPLy hRe hs hdM hc hmid (i := i)
    (by simpa using hi) (by simpa using Nat.le_of_ble_eq_true hAend)
  simp only [List.getElem_map] at hmid_i
  exact lmo_point_exact h17 hRe (by omega) (Nat.le_of_ble_eq_true h2K)
    (Nat.blt_eq.mp hK) (Nat.le_of_ble_eq_true hK2) (Nat.blt_eq.mp hy3)
    (Nat.le_of_ble_eq_true hyK) hpiY hp2_i.1 hord_i hmid_i heI_i hp2_i.2 heq

end BatchAssemble

-- ============================================================
-- 6. Fast Window Sieve (262144-odd blocks, precomputed pats!)
-- ============================================================
namespace WindowSieve
open BatchUtil

noncomputable def segTabPre (A S : ℕ) (pats : List (ℕ × ℕ)) : ℕ :=
  sieveSeg A S pats (2 ^ S - 1)

theorem segTabPre_eq (A S : ℕ) (PL : List ℕ) :
    segTabPre A S (primePats S PL) = segTab A S PL := rfl

def checkWinBlock (seg base : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (t, c) :: rest =>
    Nat.ble t 262144 &&
    Nat.blt c 134217727 &&
    Nat.beq ((base + classSum (seg % 2 ^ t) 27 14 27) % 134217727) c &&
    checkWinBlock seg base rest

theorem checkWinBlock_sound {k A base : ℕ} {PL : List ℕ}
    (hk : 3 ≤ k) (hPL : PrimeList (k - 1) PL)
    (hA : A + 262144 < 134217727) (hbase : Fc k A = base)
    (qs : List (ℕ × ℕ))
    (hok : checkWinBlock (segTabPre A 262144 (primePats 262144 PL)) base qs = true) :
    ∀ e ∈ qs, Fc k (A + e.1) = e.2 := by
  induction qs with
  | nil => intro e he; simp at he
  | cons hd rest ih =>
    obtain ⟨t, c⟩ := hd
    simp only [checkWinBlock, Bool.and_eq_true] at hok
    have ht : t ≤ 262144 := Nat.le_of_ble_eq_true hok.1.1.1
    have hc : c < 134217727 := Nat.blt_eq.mp hok.1.1.2
    have hmod : (base + classSum (segTab A 262144 PL % 2 ^ t) 27 14 27) % 134217727 = c := by
      rw [← segTabPre_eq]; exact Nat.eq_of_beq_eq_true hok.1.2
    have hfc : Fc k (A + t) = c := by
      have he := Fc_seg (A := A) (S := 262144) (t := t) (k := k) (W := 14) (g := 27) (M := 134217727)
        hPL hk ht (by decide) (by decide) (by decide)
      have hb : Fc k (A + t) ≤ A + t := (card_filter_le _ _).trans_eq (card_range _)
      unfold Nat.ModEq at he
      rw [hbase, Nat.mod_eq_of_lt (by omega), hmod] at he
      exact he
    intro e he
    rcases List.mem_cons.mp he with rfl | hrest
    · exact hfc
    · exact ih hok.2 e hrest

noncomputable def checkWinBlocks (pats : List (ℕ × ℕ)) : ℕ → ℕ → List (List (ℕ × ℕ) × ℕ) → Bool
  | _, _, [] => true
  | A, base, (qs, nextBase) :: rest =>
    let seg := segTabPre A 262144 pats
    checkWinBlock seg base ((262144, nextBase) :: qs) &&
    checkWinBlocks pats (A + 262144) nextBase rest

theorem checkWinBlocks_sound {k : ℕ} {PL : List ℕ} (hk : 3 ≤ k) (hPL : PrimeList (k - 1) PL) :
    ∀ (blks : List (List (ℕ × ℕ) × ℕ)) (A base : ℕ),
      A + blks.length * 262144 < 134217727 →
      Fc k A = base →
      checkWinBlocks (primePats 262144 PL) A base blks = true →
      ∀ (j : ℕ) (hj : j < blks.length), ∀ e ∈ (blks[j]'hj).1,
        Fc k (A + j * 262144 + e.1) = e.2 := by
  intro blks
  induction blks with
  | nil => intro _ _ _ _ _ j hj; simp at hj
  | cons hd rest ih =>
    obtain ⟨qs, nextBase⟩ := hd
    intro A base hA hbase hok j hj e he
    simp only [checkWinBlocks, Bool.and_eq_true] at hok
    have hblk := checkWinBlock_sound hk hPL (by simp at hA; omega) hbase ((262144, nextBase) :: qs) hok.1
    have hnext : Fc k (A + 262144) = nextBase := hblk (262144, nextBase) (by simp)
    cases j with
    | zero =>
      simpa using hblk e (List.mem_cons_of_mem _ he)
    | succ j =>
      have hrec := ih (A + 262144) nextBase (by simp at hA; omega) hnext hok.2 j (by simpa using hj) e he
      rwa [show A + 262144 + j * 262144 + e.1 = A + (j + 1) * 262144 + e.1 by ring] at hrec

def checkWinQueries (k piKw A : ℕ) : List (List (ℕ × ℕ) × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | blks, (j, t, c, z, pi) :: rest =>
    match blks[j]? with
    | none => false
    | some (qs, _) =>
      qs.elem (t, c) &&
      Nat.blt z (k ^ 2) &&
      Nat.ble k (z + 1) &&
      Nat.beq (A + j * 262144 + t) ((z + 1) / 2) &&
      Nat.beq (c + piKw - 1) pi &&
      checkWinQueries k piKw A blks rest

theorem checkWinQueries_sound {k piKw A base : ℕ} {PL : List ℕ}
    (hk : 3 ≤ k) (hPL : PrimeList (k - 1) PL) (hpiKw : Nat.primeCounting (k - 1) = piKw)
    (blks : List (List (ℕ × ℕ) × ℕ))
    (hA : A + blks.length * 262144 < 134217727)
    (hbase : Fc k A = base)
    (hblks : checkWinBlocks (primePats 262144 PL) A base blks = true) :
    ∀ (ws : List (ℕ × ℕ × ℕ × ℕ × ℕ)),
      checkWinQueries k piKw A blks ws = true →
      ∀ e ∈ ws, Nat.primeCounting e.2.2.2.1 = e.2.2.2.2 := by
  have hall := checkWinBlocks_sound hk hPL blks A base hA hbase hblks
  intro ws
  induction ws with
  | nil => intro _ e he; simp at he
  | cons hd rest ih =>
    obtain ⟨j, t, c, z, pi⟩ := hd
    intro h e he
    unfold checkWinQueries at h
    cases hget : blks[j]? with
    | none => rw [hget] at h; simp at h
    | some blk =>
      rw [hget] at h
      obtain ⟨qs, nb⟩ := blk
      simp only [Bool.and_eq_true] at h
      rcases List.mem_cons.mp he with rfl | hrest
      · have hj : j < blks.length := by
          by_contra hc
          have hnone : blks[j]? = none := List.getElem?_eq_none (by omega)
          rw [hnone] at hget
          cases hget
        have hblk_eq : blks[j]'hj = (qs, nb) := by
          rw [List.getElem?_eq_getElem hj] at hget; exact Option.some.inj hget
        have hmem : (t, c) ∈ (blks[j]'hj).1 := by
          rw [hblk_eq]; exact List.mem_of_elem_eq_true h.1.1.1.1.1
        have hfc := hall j hj (t, c) hmem
        have hz := Nat.blt_eq.mp h.1.1.1.1.2
        have hkz := Nat.le_of_ble_eq_true h.1.1.1.2
        have ha := Nat.eq_of_beq_eq_true h.1.1.2
        have hpi := Nat.eq_of_beq_eq_true h.1.2
        rw [← hpi]
        exact pi_from_fc hk hz hkz ha rfl hfc hpiKw
      · exact ih h.2 e hrest

end WindowSieve

-- ============================================================
-- 7. Backward Rank-Trap Trajectory Driver
-- ============================================================
namespace BackwardTraj

def bstep (k b : ℕ) : ℕ := min b (Nat.primeCounting (k * (b + 1322164) - 20868473))

theorem bstep_mono (k : ℕ) : Monotone (bstep k) := by
  intro a b hab
  unfold bstep
  exact min_le_min hab (Nat.monotone_primeCounting (Nat.sub_le_sub_right (Nat.mul_le_mul_left k (Nat.add_le_add_right hab _)) _))

theorem bstep_le (k b : ℕ) : bstep k b ≤ b := min_le_left ..

theorem iterate_bstep_mono (k n : ℕ) : Monotone ((bstep k)^[n]) := by
  induction n with
  | zero => exact monotone_id
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact bstep_mono k (ih hab)

theorem iterate_bstep_antitone {k m n : ℕ} (hmn : m ≤ n) (b : ℕ) :
    (bstep k)^[n] b ≤ (bstep k)^[m] b := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [Function.iterate_succ_apply']
    exact (bstep_le k _).trans ih

theorem bstep_le_chebStep (k b : ℕ) : bstep k b ≤ ChebUB.chebStep k b := by
  unfold bstep ChebUB.chebStep
  rw [ChebUB.minNat_eq_min]
  exact min_le_min le_rfl (ChebUB.primeCounting_le_chebUB _)

theorem iterate_bstep_le_chebIter (k n b : ℕ) :
    (bstep k)^[n] b ≤ ChebUB.chebIter k n b := by
  induction n generalizing b with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change (bstep k)^[n] (bstep k b) ≤ ChebUB.chebIter k n (ChebUB.chebStep k b)
    exact (iterate_bstep_mono k n (bstep_le_chebStep k b)).trans (ih _)

def checkChain (k : ℕ) : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | b, [], tgt => Nat.ble b tgt
  | b, (x, pi) :: rest, tgt =>
    Nat.ble (k * (b + 1322164) - 20868473) x &&
    checkChain k (ChebUB.minNat b pi) rest tgt

theorem checkChain_sound {k : ℕ} :
    ∀ (l : List (ℕ × ℕ)) (b tgt : ℕ),
      (∀ e ∈ l, Nat.primeCounting e.1 ≤ e.2) →
      checkChain k b l tgt = true →
      (bstep k)^[l.length] b ≤ tgt := by
  intro l
  induction l with
  | nil =>
    intro b tgt _ h
    exact Nat.le_of_ble_eq_true h
  | cons hd rest ih =>
    obtain ⟨x, pi⟩ := hd
    intro b tgt hall h
    simp only [checkChain, Bool.and_eq_true] at h
    have hx : k * (b + 1322164) - 20868473 ≤ x := Nat.le_of_ble_eq_true h.1
    have hstep : bstep k b ≤ ChebUB.minNat b pi := by
      rw [ChebUB.minNat_eq_min]
      unfold bstep
      exact min_le_min le_rfl ((Nat.monotone_primeCounting hx).trans (hall (x, pi) (by simp)))
    rw [List.length_cons, Function.iterate_succ_apply]
    exact (iterate_bstep_mono k rest.length hstep).trans
      (ih (ChebUB.minNat b pi) tgt (fun e he => hall e (List.mem_cons_of_mem _ he)) h.2)

theorem backward_trap {k n1 b0 b1 tgt : ℕ} {l : List (ℕ × ℕ)}
    (hsteps : n1 + l.length ≤ 850)
    (hp1 : ChebUB.chebIter k n1 b0 ≤ b1)
    (hall : ∀ e ∈ l, Nat.primeCounting e.1 ≤ e.2)
    (hchain : checkChain k b1 l tgt = true) :
    (bstep k)^[850] b0 ≤ tgt := by
  have h1 : (bstep k)^[n1] b0 ≤ b1 := (iterate_bstep_le_chebIter k n1 b0).trans hp1
  have h2 : (bstep k)^[l.length] ((bstep k)^[n1] b0) ≤ tgt :=
    (iterate_bstep_mono k l.length h1).trans (checkChain_sound l b1 tgt hall hchain)
  rw [← Function.iterate_add_apply, Nat.add_comm] at h2
  exact (iterate_bstep_antitone hsteps b0).trans h2

end BackwardTraj
end


namespace Slope15
open BackwardTraj
theorem bound : (bstep 15)^[850] 1748116320731 ≤ 0 := by
  have h1 : (bstep 15)^[195] 1748116320731 ≤ ChebUB.chebIter 15 195 1748116320731 :=
    iterate_bstep_le_chebIter 15 195 1748116320731
  have h2 : ChebUB.chebIter 15 195 1748116320731 = 0 := by decide +kernel
  have h3 : (bstep 15)^[850] 1748116320731 ≤ (bstep 15)^[195] 1748116320731 :=
    iterate_bstep_antitone (by decide) 1748116320731
  omega
end Slope15

namespace Slope16
open Finset H2Phi H2Seg H2Pop H2Count H2SegG H2Glue H2Enum H2Lmo H2Masks H2Primes H2SegT H2PackedRank H2TargetOrd H2Levels H2Assemble
open BatchUtil BatchTree BatchOrdSmall BatchP2EasyI BatchMiddle BatchAssemble WindowSieve BackwardTraj

private def rows : List LmoRow := [
  ⟨104923879, 10244, 1164, 4188677, 5301716, 491090, -3746331, 6028580⟩,
  ⟨96743431, 9836, 1122, 3841423, 4888383, 451722, -3455785, 5584560⟩,
  ⟨89639111, 9468, 1082, 3538804, 4529409, 417243, -3203555, 5197396⟩,
  ⟨83444487, 9135, 1041, 3270917, 4216393, 386965, -2983655, 4858547⟩,
  ⟨78022903, 8834, 1009, 3042857, 3942449, 360321, -2791254, 4560802⟩,
  ⟨73258983, 8560, 975, 2838152, 3701732, 336773, -2622068, 4298311⟩,
  ⟨69059127, 8311, 951, 2665189, 3489509, 315851, -2473007, 4065944⟩,
  ⟨65341255, 8084, 924, 2507784, 3301663, 297234, -2340947, 3859500⟩,
  ⟨62038151, 7877, 903, 2371719, 3134739, 280752, -2223723, 3675741⟩,
  ⟨59098007, 7688, 884, 2250957, 2986187, 265947, -2119357, 3511794⟩,
  ⟨56474855, 7515, 860, 2138005, 2853619, 252789, -2026185, 3364908⟩,
  ⟨54124679, 7357, 846, 2043726, 2734881, 240958, -1942713, 3233197⟩,
  ⟨52017303, 7213, 830, 1956808, 2628412, 230351, -1867899, 3114809⟩,
  ⟨50123095, 7080, 818, 1881061, 2532677, 220728, -1800643, 3008048⟩,
  ⟨48414919, 6959, 801, 1808084, 2446384, 212079, -1739878, 2911548⟩,
  ⟨46870919, 6847, 790, 1745918, 2368355, 204279, -1685099, 2824350⟩,
  ⟨45475751, 6744, 778, 1688341, 2297860, 197194, -1635509, 2745343⟩,
  ⟨44211639, 6650, 765, 1634958, 2233977, 190788, -1590483, 2673375⟩,
  ⟨43060151, 6563, 756, 1588647, 2175786, 184940, -1549588, 2607903⟩,
  ⟨42012599, 6482, 750, 1548252, 2122879, 179654, -1512340, 2548336⟩,
  ⟨41059527, 6408, 743, 1510411, 2074710, 174803, -1478528, 2494116⟩,
  ⟨40192007, 6340, 734, 1474168, 2030878, 170397, -1447680, 2444622⟩,
  ⟨39400103, 6277, 725, 1440679, 1990871, 166422, -1419486, 2399365⟩,
  ⟨38675991, 6220, 718, 1411152, 1954275, 162735, -1393680, 2357749⟩,
  ⟨38010135, 6166, 712, 1384320, 1920631, 159308, -1370012, 2319549⟩,
  ⟨37398935, 6116, 706, 1359360, 1889730, 156264, -1348275, 2284570⟩,
  ⟨36839271, 6070, 700, 1336221, 1861457, 153395, -1328366, 2252437⟩,
  ⟨36325143, 6028, 694, 1314639, 1835485, 150800, -1310066, 2222967⟩,
  ⟨35853623, 5988, 692, 1297367, 1811656, 148438, -1293276, 2195871⟩,
  ⟨30178574, 5494, 634, 1069111, 1524897, 119853, -1091257, 1868281⟩
]

private def PLm : ℕ := 0xa44468e0200842a8884ec4620824480428c6ca8422ec8880440a48628028042ee66e040a860042c806e0620cc88400e8e42422468840ce0460c442
private def NLm : ℕ := 0x4aa2820ccee42c0646a0228864c0a62a02080462c800246e22a4868842c2e8c00800aac46864a824a00e0c80066ae20208c2cc28208e20e08a28ac
private def RLm : ℕ := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa

private noncomputable def PLy : List ℕ := primes 472
private noncomputable def PLe : List ℕ := PLy.filter (fun p => Nat.ble p 101)
private noncomputable def Sps : List ℕ := PLy.filter (fun p => decide (102 ≤ p))
private noncomputable def PLK : List ℕ := (primes 10243).filter (fun p => decide (472 < p))
private noncomputable def PLw : List ℕ := primes 5959
private noncomputable def midPats : List (ℕ × ℕ) := H2PackedRank.pats (2 ^ 12) 13 (PLy.filter (fun p => decide (3 ≤ p ∧ p < 102)))

private theorem hPLy : PrimeList 472 PLy := by unfold PLy; exact primes_ok (by decide) (by decide)
private theorem hPLe : PrimeList 101 PLe := by unfold PLe; exact BatchUtil.primeList_filter hPLy (by decide)
private theorem hPLw : PrimeList 5959 PLw := by unfold PLw; exact primes_ok (by decide) (by decide)
private theorem hPLy_sort : PLy.Pairwise (· < ·) := (incFrom_spec PLy 0 (by decide +kernel)).2
private theorem hSps_sort : Sps.Pairwise (· < ·) := by unfold Sps; exact hPLy_sort.filter _
private theorem hSps_mem : ∀ p, p ∈ Sps ↔ p.Prime ∧ 102 ≤ p ∧ p ≤ 472 := by
  intro p; simp only [Sps, List.mem_filter, hPLy.mem, decide_eq_true_eq]; tauto
private theorem hPLK_sort : PLK.Pairwise (· < ·) := (incFrom_spec PLK 0 (by decide +kernel)).2
private theorem hPLK_mem : ∀ p, p ∈ PLK ↔ p.Prime ∧ 472 < p ∧ p < 10244 := by
  have hbase : PrimeList 10243 (primes 10243) := primes_ok (by decide) (by decide)
  intro p; simp only [PLK, List.mem_filter, hbase.mem, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, h2⟩
private theorem hpiY : Nat.primeCounting 472 = 91 := by rw [primeCount_list hPLy]; decide +kernel
private theorem hpiKw : Nat.primeCounting 5959 = 781 := by rw [primeCount_list hPLw]; decide +kernel
private theorem hPLm : PLm = posMask 472 20 PLy := by decide +kernel
private theorem hNLm : NLm = negMask 472 20 PLy := by decide +kernel
private theorem hRLm : RLm = prior 472 3 PLy := by decide +kernel
private theorem hcov : CoversPats 3 102 (2 ^ 12) 13 midPats := by unfold midPats; exact coversPats_of_primes hPLy hPLy_sort (by decide)

private theorem hmeta : checkLmoMeta 472 102 91 104923879 10244 114688 (7 * 2 ^ 14) (2 ^ 3 * 2 ^ 14) (2 ^ 13) rows = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem hord : checkOrdSub (mkSmallLists 472 20 9 PLy) (rows.map (fun r => (r.x, r.ordSub))) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem hp2 : checkP2 15 (2 ^ 15 - 1) (2 ^ 14 - 1) (2 ^ (14 + 3 - 1)) (buildTree 14 15 7 3 PLy) PLK (rows.map (fun r => (r.x, r.K, r.nP2, r.p2fc))) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem heI : checkEasyI (H2PackedRank.packed 0 13 14 PLe) 14 (2 ^ 14 - 1) Sps (rows.map (fun r => (r.x, r.eI))) = true := by decide +kernel

private def midC0 : List ℤ := [-1482568, -1445105, -1408475, -1372654, -1337914, -1304574, -1272926, -1242537, -1213407, -1185857, -1159640, -1135010, -1111793, -1090178, -1069879, -1050958, -1033343, -1016869, -1001650, -987378, -974182, -961943, -950627, -940060, -930246, -921092, -912603, -904703, -897404, -803095]
private def midC1 : List ℤ := [-2213028, -2118374, -2029534, -1946944, -1870528, -1799619, -1734064, -1673395, -1617522, -1566109, -1519042, -1475881, -1436126, -1399495, -1365525, -1334353, -1305607, -1279153, -1255012, -1232655, -1212153, -1193091, -1175497, -1159248, -1144251, -1130382, -1117598, -1105738, -1094827, -958444]
private def midC2 : List ℤ := [-2611817, -2478329, -2356048, -2244983, -2143776, -2050730, -1965664, -1888247, -1817935, -1753424, -1694561, -1640827, -1591714, -1547027, -1505969, -1468563, -1434098, -1402327, -1373263, -1346460, -1321867, -1299229, -1278339, -1259155, -1241490, -1225146, -1210074, -1196097, -1183301, -1024624]
private def midC3 : List ℤ := [-3048436, -2868776, -2707191, -2561827, -2431210, -2312723, -2205719, -2108549, -2020958, -1941434, -1869792, -1804274, -1744817, -1690693, -1641035, -1595904, -1554452, -1516624, -1481961, -1450266, -1421379, -1394663, -1370150, -1347712, -1327038, -1308034, -1290622, -1274366, -1259405, -1076707]
private def midC4 : List ℤ := [-3371059, -3152779, -2959070, -2785219, -2629575, -2489549, -2363933, -2251213, -2149449, -2058282, -1975448, -1900754, -1833263, -1771889, -1716213, -1665772, -1619475, -1576908, -1538091, -1502621, -1470373, -1440726, -1413628, -1388827, -1365905, -1344823, -1325524, -1307777, -1291414, -1091257]
private def midC5 : List ℤ := [-3606548, -3353419, -3129205, -2930892, -2754770, -2597269, -2455888, -2329612, -2216759, -2115574, -2024513, -1942085, -1867899, -1800643, -1739878, -1685099, -1635509, -1590483, -1549588, -1512340, -1478528, -1447680, -1419486, -1393680, -1370012, -1348275, -1328366, -1310066, -1293276, -1091257]
private def midC6 : List ℤ := [-3722218, -3443589, -3198901, -2982615, -2791254, -2622068, -2473007, -2340947, -2223723, -2119357, -2026185, -1942713, -1867899, -1800643, -1739878, -1685099, -1635509, -1590483, -1549588, -1512340, -1478528, -1447680, -1419486, -1393680, -1370012, -1348275, -1328366, -1310066, -1293276, -1091257]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC0 : batchRunF 104923879 472 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 1 0 (List.replicate 30 0) = midC0 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC1 : batchRunF 104923879 472 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 1 4096 midC0 = midC1 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC2 : batchRunF 104923879 472 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 1 8192 midC1 = midC2 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC3 : batchRunF 104923879 472 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 2 12288 midC2 = midC3 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC4 : batchRunF 104923879 472 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 3 20480 midC3 = midC4 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC5 : batchRunF 104923879 472 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 5 32768 midC4 = midC5 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC6 : batchRunF 104923879 472 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 7 53248 midC5 = midC6 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC7 : batchRunF 104923879 472 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 8 81920 midC6 = rows.map LmoRow.mid := by decide +kernel

private theorem hmid : StateM (rows.map LmoRow.x) 472 102 20 114688 PLy midPats (rows.map LmoRow.mid) := by
  have hxmax : ∀ x ∈ rows.map LmoRow.x, x ≤ 104923879 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have hm := checkLmoMeta_mem rows hmeta r hr
    simp only [checkLmoRowMeta, Bool.and_eq_true] at hm
    exact Nat.le_of_ble_eq_true hm.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hst0 := stateM_zero (rows.map LmoRow.x) 472 102 20 PLy midPats
  rw [show (rows.map LmoRow.x).length = 30 by decide] at hst0
  have hst1 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 1 0 _ hst0
  rw [hmidC0] at hst1
  rw [show 0 + 1 * 2 ^ 12 = 4096 by decide] at hst1
  have hst2 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 1 4096 _ hst1
  rw [hmidC1] at hst2
  rw [show 4096 + 1 * 2 ^ 12 = 8192 by decide] at hst2
  have hst3 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 1 8192 _ hst2
  rw [hmidC2] at hst3
  rw [show 8192 + 1 * 2 ^ 12 = 12288 by decide] at hst3
  have hst4 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 2 12288 _ hst3
  rw [hmidC3] at hst4
  rw [show 12288 + 2 * 2 ^ 12 = 20480 by decide] at hst4
  have hst5 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 3 20480 _ hst4
  rw [hmidC4] at hst5
  rw [show 20480 + 3 * 2 ^ 12 = 32768 by decide] at hst5
  have hst6 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 5 32768 _ hst5
  rw [hmidC5] at hst6
  rw [show 32768 + 5 * 2 ^ 12 = 53248 by decide] at hst6
  have hst7 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 7 53248 _ hst6
  rw [hmidC6] at hst7
  rw [show 53248 + 7 * 2 ^ 12 = 81920 by decide] at hst7
  have hst8 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 8 81920 _ hst7
  rw [hmidC7] at hst8
  simpa only [show 81920 + 8 * 2 ^ 12 = 114688 by decide] using hst8

private theorem hlmo_all : ∀ r ∈ rows, Nat.primeCounting r.x = r.piVal := by
  refine lmo_rows_sound (by decide) (by decide) (by decide) (by decide) hPLy hPLe hpiY ?_ (by decide) (by decide) (by decide) hPLK_sort hPLK_mem (by decide) hSps_sort hSps_mem hcov hmeta hord hp2 heI hmid
  intro m hm; by_contra hc; push Not at hc; nlinarith

private theorem hfc0 : Fc 5960 15089287 = 1867501 := by
  have hpi0 : Nat.primeCounting 30178574 = 1868281 := hlmo_all ⟨30178574, 5494, 634, 1069111, 1524897, 119853, -1091257, 1868281⟩ (by simp [rows])
  have h := fc_from_pi (z := 30178574) (k := 5960) (a := 15089287) (b := 5959) (by decide) (by decide) (by decide) (by decide) rfl hpi0 hpiKw
  simpa using h

private def winBlks : List (List (ℕ × ℕ) × ℕ) := [
  ([(509, 1867559), (549, 1867560), (605, 1867565), (693, 1867572), (797, 1867583), (901, 1867596), (1021, 1867609), (1117, 1867624), (1221, 1867636), (1341, 1867649), (1485, 1867664), (1613, 1867682), (1701, 1867698), (1797, 1867709), (1941, 1867721), (2069, 1867739), (2237, 1867755), (2421, 1867776), (2597, 1867799), (2805, 1867821), (3021, 1867847), (3245, 1867874), (3477, 1867902), (3709, 1867931), (3933, 1867960), (4157, 1867988), (4429, 1868016), (4701, 1868050), (4917, 1868084), (5173, 1868111), (5493, 1868143), (5845, 1868183), (6261, 1868227), (6757, 1868279), (7301, 1868341), (7877, 1868409), (8461, 1868481), (9093, 1868554), (9701, 1868633), (10285, 1868709), (10933, 1868782), (11621, 1868863), (12365, 1868949), (13213, 1869042), (14101, 1869148), (15077, 1869259), (16045, 1869381), (17149, 1869502), (18349, 1869640), (19509, 1869790), (20757, 1869935), (22149, 1870091), (23549, 1870265), (25053, 1870440), (26749, 1870628), (28629, 1870840), (30685, 1871075), (32757, 1871332), (34989, 1871591), (37565, 1871870), (40285, 1872192), (43221, 1872532), (46381, 1872899), (49829, 1873294), (53389, 1873725), (57277, 1874170), (61349, 1874656), (65757, 1875165), (70501, 1875716), (75453, 1876309), (80637, 1876928), (86293, 1877576), (92341, 1878283), (99141, 1879039), (106237, 1879889), (113773, 1880776), (121901, 1881718), (131133, 1882734), (141213, 1883888), (152069, 1885148), (163901, 1886505), (176549, 1887984), (190181, 1889565), (204589, 1891269), (219861, 1893070), (236109, 1894979), (253469, 1897010)], 1898024),
  ([(10053, 1899180), (30365, 1901521), (52349, 1904060), (75885, 1906808), (100981, 1909750), (128173, 1912887), (157741, 1916286), (190253, 1919982), (225221, 1924046)], 1928286),
  ([(1173, 1928417), (41957, 1933179), (86077, 1938277), (134221, 1943792), (185925, 1949810), (241741, 1956273)], 1958605),
  ([(40069, 1963250), (105165, 1970809), (175653, 1978946), (251789, 1987757)], 1988965),
  ([(71693, 1997274), (159925, 2007530), (255613, 2018559)], 2019325),
  ([(96741, 2030520), (208877, 2043429)], 2049621),
  ([(67445, 2057446), (198581, 2072535)], 2079917),
  ([(78541, 2088927), (233925, 2106690)], 2109876),
  ([(140709, 2126113)], 2140071),
  ([(62269, 2147229), (261461, 2170192)], 2170260)
]

private def winQs : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (9, 261461, 2170192, 35420087, 2170972),
  (9, 62269, 2147229, 35021703, 2148009),
  (8, 140709, 2126113, 34654295, 2126893),
  (7, 233925, 2106690, 34316439, 2107470),
  (7, 78541, 2088927, 34005671, 2089707),
  (6, 198581, 2072535, 33721463, 2073315),
  (6, 67445, 2057446, 33459191, 2058226),
  (5, 208877, 2043429, 33217767, 2044209),
  (5, 96741, 2030520, 32993495, 2031300),
  (4, 255613, 2018559, 32786951, 2019339),
  (4, 159925, 2007530, 32595575, 2008310),
  (4, 71693, 1997274, 32419111, 1998054),
  (3, 251789, 1987757, 32255015, 1988537),
  (3, 175653, 1978946, 32102743, 1979726),
  (3, 105165, 1970809, 31961767, 1971589),
  (3, 40069, 1963250, 31831575, 1964030),
  (2, 241741, 1956273, 31710631, 1957053),
  (2, 185925, 1949810, 31598999, 1950590),
  (2, 134221, 1943792, 31495591, 1944572),
  (2, 86077, 1938277, 31399303, 1939057),
  (2, 41957, 1933179, 31311063, 1933959),
  (2, 1173, 1928417, 31229495, 1929197),
  (1, 225221, 1924046, 31153303, 1924826),
  (1, 190253, 1919982, 31083367, 1920762),
  (1, 157741, 1916286, 31018343, 1917066),
  (1, 128173, 1912887, 30959207, 1913667),
  (1, 100981, 1909750, 30904823, 1910530),
  (1, 75885, 1906808, 30854631, 1907588),
  (1, 52349, 1904060, 30807559, 1904840),
  (1, 30365, 1901521, 30763591, 1902301),
  (1, 10053, 1899180, 30722967, 1899960),
  (0, 253469, 1897010, 30685511, 1897790),
  (0, 236109, 1894979, 30650791, 1895759),
  (0, 219861, 1893070, 30618295, 1893850),
  (0, 204589, 1891269, 30587751, 1892049),
  (0, 190181, 1889565, 30558935, 1890345),
  (0, 176549, 1887984, 30531671, 1888764),
  (0, 163901, 1886505, 30506375, 1887285),
  (0, 152069, 1885148, 30482711, 1885928),
  (0, 141213, 1883888, 30460999, 1884668),
  (0, 131133, 1882734, 30440839, 1883514),
  (0, 121901, 1881718, 30422375, 1882498),
  (0, 113773, 1880776, 30406119, 1881556),
  (0, 106237, 1879889, 30391047, 1880669),
  (0, 99141, 1879039, 30376855, 1879819),
  (0, 92341, 1878283, 30363255, 1879063),
  (0, 86293, 1877576, 30351159, 1878356),
  (0, 80637, 1876928, 30339847, 1877708),
  (0, 75453, 1876309, 30329479, 1877089),
  (0, 70501, 1875716, 30319575, 1876496),
  (0, 65757, 1875165, 30310087, 1875945),
  (0, 61349, 1874656, 30301271, 1875436),
  (0, 57277, 1874170, 30293127, 1874950),
  (0, 53389, 1873725, 30285351, 1874505),
  (0, 49829, 1873294, 30278231, 1874074),
  (0, 46381, 1872899, 30271335, 1873679),
  (0, 43221, 1872532, 30265015, 1873312),
  (0, 40285, 1872192, 30259143, 1872972),
  (0, 37565, 1871870, 30253703, 1872650),
  (0, 34989, 1871591, 30248551, 1872371),
  (0, 32757, 1871332, 30244087, 1872112),
  (0, 30685, 1871075, 30239943, 1871855),
  (0, 28629, 1870840, 30235831, 1871620),
  (0, 26749, 1870628, 30232071, 1871408),
  (0, 25053, 1870440, 30228679, 1871220),
  (0, 23549, 1870265, 30225671, 1871045),
  (0, 22149, 1870091, 30222871, 1870871),
  (0, 20757, 1869935, 30220087, 1870715),
  (0, 19509, 1869790, 30217591, 1870570),
  (0, 18349, 1869640, 30215271, 1870420),
  (0, 17149, 1869502, 30212871, 1870282),
  (0, 16045, 1869381, 30210663, 1870161),
  (0, 15077, 1869259, 30208727, 1870039),
  (0, 14101, 1869148, 30206775, 1869928),
  (0, 13213, 1869042, 30204999, 1869822),
  (0, 12365, 1868949, 30203303, 1869729),
  (0, 11621, 1868863, 30201815, 1869643),
  (0, 10933, 1868782, 30200439, 1869562),
  (0, 10285, 1868709, 30199143, 1869489),
  (0, 9701, 1868633, 30197975, 1869413),
  (0, 9093, 1868554, 30196759, 1869334),
  (0, 8461, 1868481, 30195495, 1869261),
  (0, 7877, 1868409, 30194327, 1869189),
  (0, 7301, 1868341, 30193175, 1869121),
  (0, 6757, 1868279, 30192087, 1869059),
  (0, 6261, 1868227, 30191095, 1869007),
  (0, 5845, 1868183, 30190263, 1868963),
  (0, 5493, 1868143, 30189559, 1868923),
  (0, 5173, 1868111, 30188919, 1868891),
  (0, 4917, 1868084, 30188407, 1868864),
  (0, 4701, 1868050, 30187975, 1868830),
  (0, 4429, 1868016, 30187431, 1868796),
  (0, 4157, 1867988, 30186887, 1868768),
  (0, 3933, 1867960, 30186439, 1868740),
  (0, 3709, 1867931, 30185991, 1868711),
  (0, 3477, 1867902, 30185527, 1868682),
  (0, 3245, 1867874, 30185063, 1868654),
  (0, 3021, 1867847, 30184615, 1868627),
  (0, 2805, 1867821, 30184183, 1868601),
  (0, 2597, 1867799, 30183767, 1868579),
  (0, 2421, 1867776, 30183415, 1868556),
  (0, 2237, 1867755, 30183047, 1868535),
  (0, 2069, 1867739, 30182711, 1868519),
  (0, 1941, 1867721, 30182455, 1868501),
  (0, 1797, 1867709, 30182167, 1868489),
  (0, 1701, 1867698, 30181975, 1868478),
  (0, 1613, 1867682, 30181799, 1868462),
  (0, 1485, 1867664, 30181543, 1868444),
  (0, 1341, 1867649, 30181255, 1868429),
  (0, 1221, 1867636, 30181015, 1868416),
  (0, 1117, 1867624, 30180807, 1868404),
  (0, 1021, 1867609, 30180615, 1868389),
  (0, 901, 1867596, 30180375, 1868376),
  (0, 797, 1867583, 30180167, 1868363),
  (0, 693, 1867572, 30179959, 1868352),
  (0, 605, 1867565, 30179783, 1868345),
  (0, 549, 1867560, 30179671, 1868340),
  (0, 509, 1867559, 30179591, 1868339)
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem hwin_blks : checkWinBlocks (primePats 262144 PLw) 15089287 1867501 winBlks = true := by decide +kernel

private theorem hwin_qs : checkWinQueries 5960 781 15089287 winBlks winQs = true := by decide +kernel

private def chain : List (ℕ × ℕ) :=
  (rows.take 29).map (fun r => (r.x, r.piVal)) ++ winQs.map (fun e => (e.2.2.2.1, e.2.2.2.2))

private theorem hchain : checkChain 16 6539858 chain 1868339 = true := by decide +kernel

theorem bound : (bstep 16)^[850] 1748116320731 ≤ 1868339 := by
  have hp1 : ChebUB.chebIter 16 87 1748116320731 ≤ 6539858 := by
    exact le_of_eq (by decide +kernel : ChebUB.chebIter 16 87 1748116320731 = 6539858)
  have hwin_all := checkWinQueries_sound (k := 5960) (piKw := 781) (A := 15089287) (base := 1867501) (by decide) hPLw hpiKw winBlks (by decide +kernel) hfc0 hwin_blks winQs hwin_qs
  have hall : ∀ e ∈ chain, Nat.primeCounting e.1 ≤ e.2 := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h1
      exact le_of_eq (hlmo_all r (List.mem_of_mem_take hr))
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h2
      exact le_of_eq (hwin_all w hw)
  have hsteps : 87 + chain.length ≤ 850 := by decide +kernel
  exact backward_trap hsteps hp1 hall hchain

end Slope16

namespace Slope17
open Finset H2Phi H2Seg H2Pop H2Count H2SegG H2Glue H2Enum H2Lmo H2Masks H2Primes H2SegT H2PackedRank H2TargetOrd H2Levels H2Assemble
open BatchUtil BatchTree BatchOrdSmall BatchP2EasyI BatchMiddle BatchAssemble WindowSieve BackwardTraj

private def rows : List LmoRow := [
  ⟨308712805, 17571, 1897, 11699499, 13025644, 1403353, -12168784, 16698656⟩,
  ⟨285485467, 16897, 1826, 10759145, 12045616, 1295952, -11257090, 15507685⟩,
  ⟨265238960, 16287, 1769, 9955291, 11191330, 1201710, -10462676, 14466111⟩,
  ⟨247532202, 15734, 1712, 9245637, 10444240, 1118581, -9767953, 13551586⟩,
  ⟨231985277, 15232, 1655, 8615879, 9788244, 1045113, -9157848, 12745787⟩,
  ⟨218286694, 14775, 1609, 8072496, 9210255, 980010, -8620355, 12033490⟩,
  ⟨206177645, 14359, 1561, 7584275, 8699333, 922313, -8145242, 11401875⟩,
  ⟨195440190, 13980, 1528, 7169028, 8246265, 870902, -7724117, 10840533⟩,
  ⟨185897376, 13635, 1490, 6789205, 7843656, 825021, -7349736, 10340124⟩,
  ⟨177390423, 13319, 1459, 6457017, 7484705, 784056, -7015896, 9892831⟩,
  ⟨169786442, 13031, 1429, 6158641, 7163852, 747307, -6717458, 9491832⟩,
  ⟨162969459, 12766, 1401, 5891011, 6876221, 714287, -6449824, 9131543⟩,
  ⟨156844546, 12524, 1373, 5647826, 6617788, 684624, -6209484, 8807442⟩,
  ⟨151334829, 12302, 1349, 5431861, 6385321, 657833, -5993211, 8515200⟩,
  ⟨146366715, 12099, 1325, 5234909, 6175715, 633661, -5798279, 8251342⟩,
  ⟨141881129, 11912, 1305, 5060353, 5986443, 611766, -5622094, 8012236⟩,
  ⟨137816327, 11740, 1286, 4901375, 5814950, 591971, -5462567, 7795775⟩,
  ⟨134136490, 11582, 1271, 4761083, 5659672, 574058, -5318094, 7599218⟩,
  ⟨130795021, 11437, 1256, 4632152, 5518688, 557751, -5186890, 7420694⟩,
  ⟨127760113, 11304, 1244, 4517568, 5390644, 542915, -5067665, 7258167⟩,
  ⟨124997154, 11181, 1233, 4413566, 5274068, 529389, -4959206, 7109979⟩,
  ⟨122477958, 11067, 1218, 4312944, 5167748, 517100, -4860219, 6974615⟩,
  ⟨120176770, 10963, 1209, 4226799, 5070659, 505886, -4769875, 6851187⟩,
  ⟨118078494, 10867, 1199, 4146378, 4982125, 495656, -4687566, 6738490⟩,
  ⟨116162645, 10778, 1190, 4073238, 4901295, 486307, -4612261, 6635391⟩,
  ⟨114409962, 10697, 1182, 4006826, 4827362, 477758, -4543433, 6541001⟩,
  ⟨112805332, 10621, 1173, 3944064, 4759635, 469911, -4480429, 6454583⟩,
  ⟨111336226, 10552, 1166, 3888286, 4697666, 462719, -4422733, 6375314⟩,
  ⟨109988653, 10488, 1161, 3838693, 4640785, 456167, -4369782, 6302703⟩,
  ⟨108754266, 10429, 1153, 3789632, 4588722, 450156, -4321269, 6235917⟩,
  ⟨107618904, 10374, 1150, 3749549, 4540812, 444540, -4276630, 6174379⟩,
  ⟨106572758, 10324, 1144, 3708921, 4496667, 439445, -4235517, 6117769⟩,
  ⟨105610388, 10277, 1139, 3672127, 4456065, 434791, -4197621, 6065701⟩,
  ⟨104725232, 10234, 1132, 3635661, 4418710, 430453, -4162912, 6017813⟩,
  ⟨103911136, 10194, 1130, 3607164, 4384382, 426427, -4130842, 5973623⟩,
  ⟨103159906, 10157, 1124, 3576188, 4352666, 422771, -4101331, 5932951⟩,
  ⟨102468482, 10123, 1120, 3549399, 4323468, 419406, -4074144, 5895500⟩,
  ⟨101831815, 10092, 1116, 3524526, 4296640, 416236, -4049051, 5860808⟩,
  ⟨101242051, 10062, 1112, 3501141, 4271741, 413383, -4025895, 5828827⟩,
  ⟨100698374, 10035, 1109, 3480369, 4248819, 410743, -4004485, 5799294⟩,
  ⟨100196313, 10010, 1109, 3464160, 4227608, 408344, -3984727, 5772135⟩,
  ⟨99734610, 9987, 1107, 3447151, 4208136, 406039, -3966634, 5747057⟩,
  ⟨94090238, 9701, 1075, 3231515, 3969992, 378474, -3744693, 5440115⟩
]

private def PLm : ℕ := 0x4a84082000e24c0480020a4a824648686c6a0c0acc262222642a44468e0200842a8884ec4620824480428c6ca8422ec8880440a48628028042ee66e040a860042c806e0620cc88400e8e42422468840ce0460c442
private def NLm : ℕ := 0x242ac68ee40880ea6c6ca48424a0a280820440a40248c4888844aa2820ccee42c0646a0228864c0a62a02080462c800246e22a4868842c2e8c00800aac46864a824a00e0c80066ae20208c2cc28208e20e08a28ac
private def RLm : ℕ := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa

private noncomputable def PLy : List ℕ := primes 676
private noncomputable def PLe : List ℕ := PLy.filter (fun p => Nat.ble p 132)
private noncomputable def Sps : List ℕ := PLy.filter (fun p => decide (133 ≤ p))
private noncomputable def PLK : List ℕ := (primes 17570).filter (fun p => decide (676 < p))
private noncomputable def PLw : List ℕ := primes 9969
private noncomputable def midPats : List (ℕ × ℕ) := H2PackedRank.pats (2 ^ 12) 13 (PLy.filter (fun p => decide (3 ≤ p ∧ p < 133)))

private theorem hPLy : PrimeList 676 PLy := by unfold PLy; exact primes_ok (by decide) (by decide)
private theorem hPLe : PrimeList 132 PLe := by unfold PLe; exact BatchUtil.primeList_filter hPLy (by decide)
private theorem hPLw : PrimeList 9969 PLw := by unfold PLw; exact primes_ok (by decide) (by decide)
private theorem hPLy_sort : PLy.Pairwise (· < ·) := (incFrom_spec PLy 0 (by decide +kernel)).2
private theorem hSps_sort : Sps.Pairwise (· < ·) := by unfold Sps; exact hPLy_sort.filter _
private theorem hSps_mem : ∀ p, p ∈ Sps ↔ p.Prime ∧ 133 ≤ p ∧ p ≤ 676 := by
  intro p; simp only [Sps, List.mem_filter, hPLy.mem, decide_eq_true_eq]; tauto
private theorem hPLK_sort : PLK.Pairwise (· < ·) := (incFrom_spec PLK 0 (by decide +kernel)).2
private theorem hPLK_mem : ∀ p, p ∈ PLK ↔ p.Prime ∧ 676 < p ∧ p < 17571 := by
  have hbase : PrimeList 17570 (primes 17570) := primes_ok (by decide) (by decide)
  intro p; simp only [PLK, List.mem_filter, hbase.mem, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, h2⟩
private theorem hpiY : Nat.primeCounting 676 = 122 := by rw [primeCount_list hPLy]; decide +kernel
private theorem hpiKw : Nat.primeCounting 9969 = 1228 := by rw [primeCount_list hPLw]; decide +kernel
private theorem hPLm : PLm = posMask 676 25 PLy := by decide +kernel
private theorem hNLm : NLm = negMask 676 25 PLy := by decide +kernel
private theorem hRLm : RLm = prior 676 3 PLy := by decide +kernel
private theorem hcov : CoversPats 3 133 (2 ^ 12) 13 midPats := by unfold midPats; exact coversPats_of_primes hPLy hPLy_sort (by decide)

private theorem hmeta : checkLmoMeta 676 133 122 308712805 17571 229376 (14 * 2 ^ 14) (2 ^ 4 * 2 ^ 14) (2 ^ 14) rows = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem hord : checkOrdSub (mkSmallLists 676 25 10 PLy) (rows.map (fun r => (r.x, r.ordSub))) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem hp2 : checkP2 15 (2 ^ 15 - 1) (2 ^ 14 - 1) (2 ^ (14 + 4 - 1)) (buildTree 14 15 14 4 PLy) PLK (rows.map (fun r => (r.x, r.K, r.nP2, r.p2fc))) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem heI : checkEasyI (H2PackedRank.packed 0 14 15 PLe) 15 (2 ^ 15 - 1) Sps (rows.map (fun r => (r.x, r.eI))) = true := by decide +kernel

private def midC0 : List ℤ := [-2857049, -2821383, -2784212, -2746695, -2708772, -2670959, -2633436, -2596496, -2560546, -2525782, -2492505, -2460614, -2430212, -2401046, -2373237, -2346802, -2321977, -2298599, -2276572, -2255901, -2236650, -2218607, -2201715, -2186055, -2171300, -2157560, -2144711, -2132841, -2121666, -2111386, -2101734, -2092756, -2084400, -2076683, -2069460, -2062818, -2056634, -2050833, -2045478, -2040511, -2035913, -2031649, -1977719]
private def midC1 : List ℤ := [-4771993, -4642990, -4517952, -4397911, -4283367, -4173963, -4070421, -3973049, -3881427, -3794645, -3712524, -3635288, -3563137, -3495801, -3433262, -3375017, -3321005, -3270677, -3223829, -3180329, -3139947, -3102505, -3067934, -3035875, -3006130, -2978535, -2952964, -2929412, -2907596, -2887470, -2868743, -2851394, -2835226, -2820313, -2806494, -2793722, -2781937, -2770919, -2760788, -2751381, -2742686, -2734667, -2634128]
private def midC2 : List ℤ := [-6071199, -5857412, -5653766, -5459582, -5276410, -5105529, -4946395, -4797909, -4659612, -4531609, -4412625, -4302684, -4200990, -4107116, -4020701, -3940373, -3866605, -3798457, -3735719, -3677753, -3624106, -3574599, -3529137, -3487303, -3448569, -3412829, -3379885, -3349391, -3321193, -3295276, -3271216, -3248895, -3228170, -3209106, -3191431, -3175128, -3160062, -3145988, -3133039, -3121065, -3109936, -3099760, -2972625]
private def midC3 : List ℤ := [-7711087, -7355917, -7028141, -6726409, -6448931, -6195065, -5961815, -5749062, -5554072, -5375187, -5210712, -5060030, -4921816, -4795053, -4679099, -4572862, -4475781, -4386507, -4304388, -4228842, -4159201, -4095018, -4035908, -3981584, -3931463, -3885373, -3843003, -3803976, -3768076, -3735160, -3704748, -3676593, -3650500, -3626481, -3604242, -3583688, -3564743, -3547119, -3530832, -3515733, -3501744, -3488943, -3330121]
private def midC4 : List ℤ := [-9085850, -8603150, -8163387, -7764394, -7402169, -7075495, -6778492, -6507330, -6260311, -6035671, -5832389, -5646537, -5476436, -5321446, -5180200, -5050901, -4932615, -4824772, -4725750, -4635433, -4552460, -4475902, -4405762, -4341274, -4282027, -4227599, -4177486, -4131328, -4088793, -4049654, -4013570, -3980121, -3949225, -3920944, -3894771, -3870621, -3848316, -3827711, -3808723, -3791123, -3774800, -3759854, -3574693]
private def midC5 : List ℤ := [-10311514, -9699688, -9152774, -8658906, -8215143, -7815819, -7456445, -7131267, -6836803, -6569581, -6327230, -6107767, -5907945, -5727031, -5562753, -5412317, -5274571, -5149438, -5034783, -4929729, -4833487, -4745361, -4664258, -4589929, -4521796, -4459415, -4401945, -4349284, -4300890, -4256389, -4215431, -4177559, -4142428, -4110160, -4080294, -4052826, -4027511, -4004135, -3982578, -3962645, -3944202, -3927267, -3718676]
private def midC6 : List ℤ := [-11185721, -10471913, -9832882, -9263242, -8753560, -8297500, -7886666, -7516853, -7183236, -6881618, -6609565, -6363471, -6139870, -5937933, -5755114, -5587587, -5435572, -5297457, -5171326, -5055943, -4950372, -4853993, -4766030, -4685447, -4611464, -4543373, -4480429, -4422733, -4369782, -4321269, -4276630, -4235517, -4197621, -4162912, -4130842, -4101331, -4074144, -4049051, -4025895, -4004485, -3984727, -3966634, -3744693]
private def midC7 : List ℤ := [-11699729, -10911165, -10209184, -9582975, -9025405, -8526416, -8082138, -7681982, -7323800, -7001059, -6710483, -6448531, -6209484, -5993211, -5798279, -5622094, -5462567, -5318094, -5186890, -5067665, -4959206, -4860219, -4769875, -4687566, -4612261, -4543433, -4480429, -4422733, -4369782, -4321269, -4276630, -4235517, -4197621, -4162912, -4130842, -4101331, -4074144, -4049051, -4025895, -4004485, -3984727, -3966634, -3744693]
private def midC8 : List ℤ := [-12075290, -11207207, -10441297, -9763842, -9157848, -8620355, -8145242, -7724117, -7349736, -7015896, -6717458, -6449824, -6209484, -5993211, -5798279, -5622094, -5462567, -5318094, -5186890, -5067665, -4959206, -4860219, -4769875, -4687566, -4612261, -4543433, -4480429, -4422733, -4369782, -4321269, -4276630, -4235517, -4197621, -4162912, -4130842, -4101331, -4074144, -4049051, -4025895, -4004485, -3984727, -3966634, -3744693]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC0 : batchRunF 308712805 676 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 1 0 (List.replicate 43 0) = midC0 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC1 : batchRunF 308712805 676 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 1 4096 midC0 = midC1 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC2 : batchRunF 308712805 676 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 1 8192 midC1 = midC2 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC3 : batchRunF 308712805 676 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 2 12288 midC2 = midC3 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC4 : batchRunF 308712805 676 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 3 20480 midC3 = midC4 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC5 : batchRunF 308712805 676 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 5 32768 midC4 = midC5 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC6 : batchRunF 308712805 676 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 7 53248 midC5 = midC6 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC7 : batchRunF 308712805 676 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 8 81920 midC6 = midC7 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC8 : batchRunF 308712805 676 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 14 114688 midC7 = midC8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC9 : batchRunF 308712805 676 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 14 172032 midC8 = rows.map LmoRow.mid := by decide +kernel

private theorem hmid : StateM (rows.map LmoRow.x) 676 133 25 229376 PLy midPats (rows.map LmoRow.mid) := by
  have hxmax : ∀ x ∈ rows.map LmoRow.x, x ≤ 308712805 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have hm := checkLmoMeta_mem rows hmeta r hr
    simp only [checkLmoRowMeta, Bool.and_eq_true] at hm
    exact Nat.le_of_ble_eq_true hm.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hst0 := stateM_zero (rows.map LmoRow.x) 676 133 25 PLy midPats
  rw [show (rows.map LmoRow.x).length = 43 by decide] at hst0
  have hst1 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 1 0 _ hst0
  rw [hmidC0] at hst1
  rw [show 0 + 1 * 2 ^ 12 = 4096 by decide] at hst1
  have hst2 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 1 4096 _ hst1
  rw [hmidC1] at hst2
  rw [show 4096 + 1 * 2 ^ 12 = 8192 by decide] at hst2
  have hst3 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 1 8192 _ hst2
  rw [hmidC2] at hst3
  rw [show 8192 + 1 * 2 ^ 12 = 12288 by decide] at hst3
  have hst4 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 2 12288 _ hst3
  rw [hmidC3] at hst4
  rw [show 12288 + 2 * 2 ^ 12 = 20480 by decide] at hst4
  have hst5 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 3 20480 _ hst4
  rw [hmidC4] at hst5
  rw [show 20480 + 3 * 2 ^ 12 = 32768 by decide] at hst5
  have hst6 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 5 32768 _ hst5
  rw [hmidC5] at hst6
  rw [show 32768 + 5 * 2 ^ 12 = 53248 by decide] at hst6
  have hst7 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 7 53248 _ hst6
  rw [hmidC6] at hst7
  rw [show 53248 + 7 * 2 ^ 12 = 81920 by decide] at hst7
  have hst8 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 8 81920 _ hst7
  rw [hmidC7] at hst8
  rw [show 81920 + 8 * 2 ^ 12 = 114688 by decide] at hst8
  have hst9 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 14 114688 _ hst8
  rw [hmidC8] at hst9
  rw [show 114688 + 14 * 2 ^ 12 = 172032 by decide] at hst9
  have hst10 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 14 172032 _ hst9
  rw [hmidC9] at hst10
  simpa only [show 172032 + 14 * 2 ^ 12 = 229376 by decide] using hst10

private theorem hlmo_all : ∀ r ∈ rows, Nat.primeCounting r.x = r.piVal := by
  refine lmo_rows_sound (by decide) (by decide) (by decide) (by decide) hPLy hPLe hpiY ?_ (by decide) (by decide) (by decide) hPLK_sort hPLK_mem (by decide) hSps_sort hSps_mem hcov hmeta hord hp2 heI hmid
  intro m hm; by_contra hc; push Not at hc; nlinarith

private theorem hfc0 : Fc 9970 47045119 = 5438888 := by
  have hpi0 : Nat.primeCounting 94090238 = 5440115 := hlmo_all ⟨94090238, 9701, 1075, 3231515, 3969992, 378474, -3744693, 5440115⟩ (by simp [rows])
  have h := fc_from_pi (z := 94090238) (k := 9970) (a := 47045119) (b := 9969) (by decide) (by decide) (by decide) (by decide) rfl hpi0 hpiKw
  simpa using h

private def winBlks : List (List (ℕ × ℕ) × ℕ) := [
  ([(509, 5438945), (526, 5438946), (543, 5438948), (552, 5438950), (560, 5438951), (569, 5438952), (577, 5438953), (594, 5438954), (628, 5438956), (645, 5438960), (662, 5438962), (671, 5438964), (679, 5438965), (705, 5438966), (730, 5438969), (756, 5438972), (807, 5438975), (849, 5438981), (892, 5438986), (917, 5438991), (934, 5438994), (943, 5438996), (960, 5438997), (994, 5438999), (1028, 5439003), (1070, 5439007), (1104, 5439012), (1138, 5439016), (1164, 5439020), (1181, 5439023), (1206, 5439025), (1232, 5439028), (1257, 5439031), (1300, 5439034), (1368, 5439039), (1419, 5439047), (1512, 5439053), (1597, 5439064), (1657, 5439074), (1742, 5439081), (1818, 5439091), (1929, 5439100), (2073, 5439113), (2252, 5439130), (2464, 5439151), (2668, 5439176), (2872, 5439200), (3119, 5439224), (3374, 5439253), (3654, 5439283), (3943, 5439316), (4258, 5439350), (4615, 5439387), (4963, 5439429), (5346, 5439470), (5703, 5439515), (6017, 5439557), (6349, 5439594), (6714, 5439633), (7063, 5439676), (7513, 5439717), (7964, 5439770), (8482, 5439823), (8975, 5439884), (9511, 5439942), (10097, 5440005), (10658, 5440074), (11330, 5440140), (12069, 5440219), (12936, 5440306), (13990, 5440408), (15180, 5440532), (16625, 5440672), (18104, 5440842), (19702, 5441016), (21547, 5441204), (23706, 5441421), (25950, 5441675), (28457, 5441939), (31024, 5442234), (33676, 5442536), (36507, 5442848), (39626, 5443181), (43018, 5443548), (46987, 5443947), (51195, 5444414), (55776, 5444909), (60519, 5445448), (65696, 5446006), (71221, 5446615), (77179, 5447265), (83597, 5447966), (90771, 5448721), (98344, 5449565), (106751, 5450456), (115710, 5451445), (125553, 5452499), (136212, 5453657), (147610, 5454911), (159944, 5456252), (173382, 5457703), (187841, 5459284), (203498, 5460985), (220175, 5462827), (238450, 5464789), (257974, 5466939)], 5467388),
  ([(16868, 5469236), (39673, 5471711), (64391, 5474394), (91132, 5477302), (119242, 5480448), (149408, 5483755), (181504, 5487304), (216456, 5491080), (254375, 5495192)], 5496015),
  ([(33260, 5499653), (77528, 5504480), (125494, 5509688), (176664, 5515331), (232033, 5521351)], 5524604),
  ([(30349, 5527865), (95621, 5534978), (165372, 5542657), (241702, 5550863)], 5553127),
  ([(62441, 5559843), (151912, 5569594), (248175, 5580120)], 5581669),
  ([(90147, 5591445), (202568, 5603694)], 5610052),
  ([(63071, 5616920), (194336, 5631349)], 5638708),
  ([(74117, 5646792), (228451, 5663489)], 5667172),
  ([(132831, 5681646)], 5695597),
  ([(52145, 5701237), (249727, 5722585)], 5723934)
]

private def winQs : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (9, 249727, 5722585, 99308284, 5723812),
  (9, 52145, 5701237, 98913119, 5702464),
  (8, 132831, 5681646, 98550203, 5682873),
  (7, 228451, 5663489, 98217156, 5664716),
  (7, 74117, 5646792, 97908487, 5648019),
  (6, 194336, 5631349, 97624638, 5632576),
  (6, 63071, 5616920, 97362107, 5618147),
  (5, 202568, 5603694, 97116814, 5604921),
  (5, 90147, 5591445, 96891972, 5592672),
  (4, 248175, 5580120, 96683739, 5581347),
  (4, 151912, 5569594, 96491214, 5570821),
  (4, 62441, 5559843, 96312272, 5561070),
  (3, 241702, 5550863, 96146505, 5552090),
  (3, 165372, 5542657, 95993845, 5543884),
  (3, 95621, 5534978, 95854343, 5536205),
  (3, 30349, 5527865, 95723800, 5529092),
  (2, 232033, 5521351, 95602879, 5522578),
  (2, 176664, 5515331, 95492141, 5516558),
  (2, 125494, 5509688, 95389801, 5510915),
  (2, 77528, 5504480, 95293870, 5505707),
  (2, 33260, 5499653, 95205334, 5500880),
  (1, 254375, 5495192, 95123275, 5496419),
  (1, 216456, 5491080, 95047438, 5492307),
  (1, 181504, 5487304, 94977534, 5488531),
  (1, 149408, 5483755, 94913342, 5484982),
  (1, 119242, 5480448, 94853009, 5481675),
  (1, 91132, 5477302, 94796790, 5478529),
  (1, 64391, 5474394, 94743308, 5475621),
  (1, 39673, 5471711, 94693872, 5472938),
  (1, 16868, 5469236, 94648261, 5470463),
  (0, 257974, 5466939, 94606186, 5468166),
  (0, 238450, 5464789, 94567137, 5466016),
  (0, 220175, 5462827, 94530587, 5464054),
  (0, 203498, 5460985, 94497233, 5462212),
  (0, 187841, 5459284, 94465919, 5460511),
  (0, 173382, 5457703, 94437002, 5458930),
  (0, 159944, 5456252, 94410125, 5457479),
  (0, 147610, 5454911, 94385458, 5456138),
  (0, 136212, 5453657, 94362661, 5454884),
  (0, 125553, 5452499, 94341343, 5453726),
  (0, 115710, 5451445, 94321657, 5452672),
  (0, 106751, 5450456, 94303739, 5451683),
  (0, 98344, 5449565, 94286926, 5450792),
  (0, 90771, 5448721, 94271779, 5449948),
  (0, 83597, 5447966, 94257431, 5449193),
  (0, 77179, 5447265, 94244596, 5448492),
  (0, 71221, 5446615, 94232679, 5447842),
  (0, 65696, 5446006, 94221629, 5447233),
  (0, 60519, 5445448, 94211276, 5446675),
  (0, 55776, 5444909, 94201790, 5446136),
  (0, 51195, 5444414, 94192627, 5445641),
  (0, 46987, 5443947, 94184212, 5445174),
  (0, 43018, 5443548, 94176273, 5444775),
  (0, 39626, 5443181, 94169490, 5444408),
  (0, 36507, 5442848, 94163251, 5444075),
  (0, 33676, 5442536, 94157590, 5443763),
  (0, 31024, 5442234, 94152286, 5443461),
  (0, 28457, 5441939, 94147152, 5443166),
  (0, 25950, 5441675, 94142137, 5442902),
  (0, 23706, 5441421, 94137649, 5442648),
  (0, 21547, 5441204, 94133331, 5442431),
  (0, 19702, 5441016, 94129642, 5442243),
  (0, 18104, 5440842, 94126446, 5442069),
  (0, 16625, 5440672, 94123488, 5441899),
  (0, 15180, 5440532, 94120598, 5441759),
  (0, 13990, 5440408, 94118218, 5441635),
  (0, 12936, 5440306, 94116110, 5441533),
  (0, 12069, 5440219, 94114376, 5441446),
  (0, 11330, 5440140, 94112897, 5441367),
  (0, 10658, 5440074, 94111554, 5441301),
  (0, 10097, 5440005, 94110432, 5441232),
  (0, 9511, 5439942, 94109259, 5441169),
  (0, 8975, 5439884, 94108188, 5441111),
  (0, 8482, 5439823, 94107202, 5441050),
  (0, 7964, 5439770, 94106165, 5440997),
  (0, 7513, 5439717, 94105264, 5440944),
  (0, 7063, 5439676, 94104363, 5440903),
  (0, 6714, 5439633, 94103666, 5440860),
  (0, 6349, 5439594, 94102935, 5440821),
  (0, 6017, 5439557, 94102272, 5440784),
  (0, 5703, 5439515, 94101643, 5440742),
  (0, 5346, 5439470, 94100929, 5440697),
  (0, 4963, 5439429, 94100164, 5440656),
  (0, 4615, 5439387, 94099467, 5440614),
  (0, 4258, 5439350, 94098753, 5440577),
  (0, 3943, 5439316, 94098124, 5440543),
  (0, 3654, 5439283, 94097546, 5440510),
  (0, 3374, 5439253, 94096985, 5440480),
  (0, 3119, 5439224, 94096475, 5440451),
  (0, 2872, 5439200, 94095982, 5440427),
  (0, 2668, 5439176, 94095574, 5440403),
  (0, 2464, 5439151, 94095166, 5440378),
  (0, 2252, 5439130, 94094741, 5440357),
  (0, 2073, 5439113, 94094384, 5440340),
  (0, 1929, 5439100, 94094095, 5440327),
  (0, 1818, 5439091, 94093874, 5440318),
  (0, 1742, 5439081, 94093721, 5440308),
  (0, 1657, 5439074, 94093551, 5440301),
  (0, 1597, 5439064, 94093432, 5440291),
  (0, 1512, 5439053, 94093262, 5440280),
  (0, 1419, 5439047, 94093075, 5440274),
  (0, 1368, 5439039, 94092973, 5440266),
  (0, 1300, 5439034, 94092837, 5440261),
  (0, 1257, 5439031, 94092752, 5440258),
  (0, 1232, 5439028, 94092701, 5440255),
  (0, 1206, 5439025, 94092650, 5440252),
  (0, 1181, 5439023, 94092599, 5440250),
  (0, 1164, 5439020, 94092565, 5440247),
  (0, 1138, 5439016, 94092514, 5440243),
  (0, 1104, 5439012, 94092446, 5440239),
  (0, 1070, 5439007, 94092378, 5440234),
  (0, 1028, 5439003, 94092293, 5440230),
  (0, 994, 5438999, 94092225, 5440226),
  (0, 960, 5438997, 94092157, 5440224),
  (0, 943, 5438996, 94092123, 5440223),
  (0, 934, 5438994, 94092106, 5440221),
  (0, 917, 5438991, 94092072, 5440218),
  (0, 892, 5438986, 94092021, 5440213),
  (0, 849, 5438981, 94091936, 5440208),
  (0, 807, 5438975, 94091851, 5440202),
  (0, 756, 5438972, 94091749, 5440199),
  (0, 730, 5438969, 94091698, 5440196),
  (0, 705, 5438966, 94091647, 5440193),
  (0, 679, 5438965, 94091596, 5440192),
  (0, 671, 5438964, 94091579, 5440191),
  (0, 662, 5438962, 94091562, 5440189),
  (0, 645, 5438960, 94091528, 5440187),
  (0, 628, 5438956, 94091494, 5440183),
  (0, 594, 5438954, 94091426, 5440181),
  (0, 577, 5438953, 94091392, 5440180),
  (0, 569, 5438952, 94091375, 5440179),
  (0, 560, 5438951, 94091358, 5440178),
  (0, 552, 5438950, 94091341, 5440177),
  (0, 543, 5438948, 94091324, 5440175),
  (0, 526, 5438946, 94091290, 5440173),
  (0, 509, 5438945, 94091256, 5440172)
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem hwin_blks : checkWinBlocks (primePats 262144 PLw) 47045119 5438888 winBlks = true := by decide +kernel

private theorem hwin_qs : checkWinQueries 9970 1228 47045119 winBlks winQs = true := by decide +kernel

private def chain : List (ℕ × ℕ) :=
  (rows.take 42).map (fun r => (r.x, r.piVal)) ++ winQs.map (fun e => (e.2.2.2.1, e.2.2.2.2))

private theorem hchain : checkChain 17 18064970 chain 5440172 = true := by decide +kernel

theorem bound : (bstep 17)^[850] 1748116320731 ≤ 5440172 := by
  have hp1 : ChebUB.chebIter 17 88 1748116320731 ≤ 18064970 := by
    exact le_of_eq (by decide +kernel : ChebUB.chebIter 17 88 1748116320731 = 18064970)
  have hwin_all := checkWinQueries_sound (k := 9970) (piKw := 1228) (A := 47045119) (base := 5438888) (by decide) hPLw hpiKw winBlks (by decide +kernel) hfc0 hwin_blks winQs hwin_qs
  have hall : ∀ e ∈ chain, Nat.primeCounting e.1 ≤ e.2 := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h1
      exact le_of_eq (hlmo_all r (List.mem_of_mem_take hr))
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h2
      exact le_of_eq (hwin_all w hw)
  have hsteps : 88 + chain.length ≤ 850 := by decide +kernel
  exact backward_trap hsteps hp1 hall hchain

end Slope17

namespace Slope18
open Finset H2Phi H2Seg H2Pop H2Count H2SegG H2Glue H2Enum H2Lmo H2Masks H2Primes H2SegT H2PackedRank H2TargetOrd H2Levels H2Assemble
open BatchUtil BatchTree BatchOrdSmall BatchP2EasyI BatchMiddle BatchAssemble WindowSieve BackwardTraj

private def rows : List LmoRow := [
  ⟨868140367, 29465, 3039, 31356640, 30887747, 3883097, -36429932, 44463577⟩,
  ⟨803274865, 28343, 2923, 28855730, 28579856, 3590938, -33717233, 41305884⟩,
  ⟨746436391, 27321, 2827, 26699713, 26557585, 3333094, -31340449, 38528954⟩,
  ⟨696451651, 26391, 2736, 24800101, 24779188, 3104799, -29250638, 36078901⟩,
  ⟨652350697, 25542, 2651, 23125129, 23210099, 2901904, -27406953, 33909214⟩,
  ⟨613296331, 24765, 2577, 21655758, 21820577, 2721441, -25774363, 31982537⟩,
  ⟨578616145, 24055, 2513, 20364790, 20586682, 2560122, -24324513, 30265529⟩,
  ⟨547710001, 23404, 2445, 19194228, 19487105, 2415841, -23032390, 28731504⟩,
  ⟨520097551, 22806, 2385, 18157281, 18504629, 2286656, -21878094, 27357564⟩,
  ⟨495366631, 22257, 2329, 17228485, 17624704, 2170575, -20844317, 26124557⟩,
  ⟨473172505, 21753, 2278, 16398774, 16835088, 2066032, -19916267, 25014555⟩,
  ⟨453192469, 21289, 2229, 15649208, 16124220, 1971665, -19080994, 24013167⟩,
  ⟨435167485, 20861, 2184, 14975053, 15482916, 1886427, -18327306, 23107777⟩,
  ⟨418870465, 20467, 2148, 14378600, 14903070, 1809199, -17645971, 22287827⟩,
  ⟨404111365, 20103, 2110, 13829466, 14377952, 1739074, -17028946, 21543772⟩,
  ⟨390718375, 19767, 2076, 13334465, 13901426, 1675463, -16468863, 20867374⟩,
  ⟨378543211, 19457, 2043, 12882030, 13468252, 1617617, -15959707, 20251653⟩,
  ⟨367460233, 19170, 2012, 12470309, 13073928, 1564868, -15496061, 19689787⟩,
  ⟨357346645, 18904, 1988, 12104455, 12714108, 1516685, -15073067, 19176632⟩,
  ⟨348109855, 18658, 1968, 11775160, 12385467, 1472564, -14686748, 18707276⟩,
  ⟨339661447, 18430, 1948, 11471499, 12084887, 1432328, -14333163, 18277366⟩,
  ⟨331923067, 18219, 1925, 11185133, 11809543, 1395441, -14009481, 17883268⟩,
  ⟨324829303, 18024, 1903, 10921584, 11557170, 1361539, -13712674, 17521616⟩,
  ⟨318319567, 17842, 1884, 10682566, 11325520, 1330493, -13440336, 17189614⟩,
  ⟨312343531, 17674, 1868, 10466672, 11112916, 1301939, -13190240, 16884230⟩,
  ⟨306846619, 17518, 1853, 10268094, 10917331, 1275627, -12960195, 16602951⟩,
  ⟨301783597, 17372, 1834, 10076145, 10737195, 1251512, -12748354, 16343772⟩,
  ⟨297118375, 17238, 1822, 9909802, 10571192, 1229214, -12553148, 16104666⟩,
  ⟨292814467, 17112, 1810, 9754802, 10418083, 1208614, -12373012, 15884023⟩,
  ⟨288842893, 16996, 1798, 9610502, 10276781, 1189655, -12206757, 15680153⟩,
  ⟨285173233, 16888, 1785, 9474080, 10146254, 1172224, -12053114, 15491678⟩,
  ⟨281780683, 16787, 1776, 9353268, 10025530, 1156080, -11911214, 15317693⟩,
  ⟨278648953, 16693, 1768, 9242741, 9914125, 1141066, -11780162, 15156569⟩,
  ⟨275748721, 16606, 1758, 9135811, 9810902, 1127240, -11658749, 15007402⟩,
  ⟨273063715, 16525, 1751, 9041069, 9715382, 1114407, -11546256, 14869013⟩,
  ⟨270572713, 16450, 1744, 8952149, 9626748, 1102535, -11441956, 14740891⟩,
  ⟨268266517, 16379, 1737, 8869158, 9544697, 1091552, -11345383, 14622088⟩,
  ⟨266128063, 16314, 1730, 8791216, 9468628, 1081360, -11255941, 14512189⟩,
  ⟨264149881, 16253, 1726, 8723807, 9398227, 1071857, -11173031, 14409870⟩,
  ⟨262308139, 16196, 1721, 8658581, 9332716, 1063090, -11096059, 14315226⟩,
  ⟨260604547, 16144, 1717, 8599631, 9272078, 1054872, -11024711, 14227094⟩,
  ⟨259018171, 16095, 1711, 8540841, 9215664, 1047383, -10958248, 14145231⟩,
  ⟨257544637, 16049, 1703, 8482047, 9163223, 1040376, -10896523, 14069192⟩,
  ⟨256175935, 16006, 1701, 8436714, 9114529, 1033889, -10839201, 13998617⟩,
  ⟨254905585, 15966, 1697, 8391099, 9069335, 1027822, -10785939, 13932911⟩,
  ⟨253722877, 15929, 1695, 8351636, 9027255, 1022135, -10736432, 13871707⟩,
  ⟨252621205, 15895, 1690, 8309471, 8988059, 1016840, -10690367, 13814851⟩,
  ⟨251597797, 15862, 1686, 8271426, 8951630, 1011994, -10647518, 13762018⟩,
  ⟨250646803, 15832, 1685, 8240830, 8917807, 1007471, -10607680, 13712744⟩,
  ⟨249759871, 15804, 1682, 8208690, 8886240, 1003232, -10570551, 13666897⟩,
  ⟨248934625, 15778, 1678, 8176800, 8856886, 999261, -10535984, 13624173⟩,
  ⟨248165593, 15754, 1675, 8148356, 8829511, 995613, -10503733, 13584312⟩,
  ⟨247448095, 15731, 1670, 8118063, 8803985, 992227, -10473665, 13547260⟩,
  ⟨246781159, 15710, 1669, 8096129, 8780281, 989032, -10445816, 13512776⟩,
  ⟨246160447, 15690, 1669, 8077194, 8758197, 986067, -10419759, 13480605⟩,
  ⟨245581369, 15672, 1667, 8056108, 8737576, 983339, -10395534, 13450780⟩,
  ⟨245044519, 15654, 1664, 8034799, 8718479, 980768, -10373099, 13422988⟩,
  ⟨244544263, 15638, 1660, 8013034, 8700672, 978364, -10352009, 13396802⟩,
  ⟨244072915, 15623, 1659, 7997058, 8683899, 976097, -10332268, 13372337⟩,
  ⟨243632545, 15609, 1658, 7981932, 8668228, 974014, -10313863, 13349645⟩,
  ⟨243224089, 15596, 1656, 7966170, 8653717, 972084, -10296723, 13328511⟩,
  ⟨242843677, 15584, 1656, 7954583, 8640192, 970242, -10280806, 13308814⟩,
  ⟨237570566, 15414, 1639, 7766159, 8452571, 945150, -10059874, 13035577⟩
]

private def PLm : ℕ := 0xa088644e26422ca240c0e6440a0c488006a08cc6a22c0cc84a2602480a660c8ec6a284a84082000e24c0480020a4a824648686c6a0c0acc262222642a44468e0200842a8884ec4620824480428c6ca8422ec8880440a48628028042ee66e040a860042c806e0620cc88400e8e42422468840ce0460c442
private def NLm : ℕ := 0x20c668200888cc244aa2400aa6000846ce04a60284c422206a480e82480886220080c6242ac68ee40880ea6c6ca48424a0a280820440a40248c4888844aa2820ccee42c0646a0228864c0a62a02080462c800246e22a4868842c2e8c00800aac46864a824a00e0c80066ae20208c2cc28208e20e08a28ac
private def RLm : ℕ := 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa

private noncomputable def PLy : List ℕ := primes 954
private noncomputable def PLe : List ℕ := PLy.filter (fun p => Nat.ble p 171)
private noncomputable def Sps : List ℕ := PLy.filter (fun p => decide (172 ≤ p))
private noncomputable def PLK : List ℕ := (primes 29464).filter (fun p => decide (954 < p))
private noncomputable def PLw : List ℕ := primes 15599
private noncomputable def midPats : List (ℕ × ℕ) := H2PackedRank.pats (2 ^ 12) 13 (PLy.filter (fun p => decide (3 ≤ p ∧ p < 172)))

private theorem hPLy : PrimeList 954 PLy := by unfold PLy; exact primes_ok (by decide) (by decide)
private theorem hPLe : PrimeList 171 PLe := by unfold PLe; exact BatchUtil.primeList_filter hPLy (by decide)
private theorem hPLw : PrimeList 15599 PLw := by unfold PLw; exact primes_ok (by decide) (by decide)
private theorem hPLy_sort : PLy.Pairwise (· < ·) := (incFrom_spec PLy 0 (by decide +kernel)).2
private theorem hSps_sort : Sps.Pairwise (· < ·) := by unfold Sps; exact hPLy_sort.filter _
private theorem hSps_mem : ∀ p, p ∈ Sps ↔ p.Prime ∧ 172 ≤ p ∧ p ≤ 954 := by
  intro p; simp only [Sps, List.mem_filter, hPLy.mem, decide_eq_true_eq]; tauto
private theorem hPLK_sort : PLK.Pairwise (· < ·) := (incFrom_spec PLK 0 (by decide +kernel)).2
private theorem hPLK_mem : ∀ p, p ∈ PLK ↔ p.Prime ∧ 954 < p ∧ p < 29465 := by
  have hbase : PrimeList 29464 (primes 29464) := primes_ok (by decide) (by decide)
  intro p; simp only [PLK, List.mem_filter, hbase.mem, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, h2⟩
private theorem hpiY : Nat.primeCounting 954 = 162 := by rw [primeCount_list hPLy]; decide +kernel
private theorem hpiKw : Nat.primeCounting 15599 = 1818 := by rw [primeCount_list hPLw]; decide +kernel
private theorem hPLm : PLm = posMask 954 29 PLy := by decide +kernel
private theorem hNLm : NLm = negMask 954 29 PLy := by decide +kernel
private theorem hRLm : RLm = prior 954 3 PLy := by decide +kernel
private theorem hcov : CoversPats 3 172 (2 ^ 12) 13 midPats := by unfold midPats; exact coversPats_of_primes hPLy hPLy_sort (by decide)

private theorem hmeta : checkLmoMeta 954 172 162 868140367 29465 454656 (28 * 2 ^ 14) (2 ^ 5 * 2 ^ 14) (2 ^ 14) rows = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem hord : checkOrdSub (mkSmallLists 954 29 10 PLy) (rows.map (fun r => (r.x, r.ordSub))) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem hp2 : checkP2 15 (2 ^ 15 - 1) (2 ^ 14 - 1) (2 ^ (14 + 5 - 1)) (buildTree 14 15 28 5 PLy) PLK (rows.map (fun r => (r.x, r.K, r.nP2, r.p2fc))) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem heI : checkEasyI (H2PackedRank.packed 0 14 15 PLe) 15 (2 ^ 15 - 1) Sps (rows.map (fun r => (r.x, r.eI))) = true := by decide +kernel

private def midC0 : List ℤ := [-4974897, -4954150, -4929006, -4899822, -4867887, -4833928, -4798385, -4761875, -4724481, -4686506, -4648539, -4610994, -4574123, -4537976, -4502980, -4468919, -4436129, -4404594, -4374337, -4345316, -4317607, -4291368, -4266289, -4242577, -4219952, -4198551, -4178240, -4159086, -4141025, -4123994, -4107796, -4092597, -4078415, -4064924, -4052188, -4040233, -4029105, -4018654, -4008844, -3999729, -3991138, -3983120, -3975551, -3968434, -3961767, -3955590, -3949800, -3944391, -3939331, -3934580, -3930099, -3925899, -3922042, -3918417, -3915015, -3911836, -3908901, -3906090, -3903440, -3900977, -3898734, -3896601, -3866649]
private def midC1 : List ℤ := [-8961748, -8816895, -8670460, -8524242, -8380099, -8237719, -8098313, -7962009, -7830585, -7704059, -7582693, -7466694, -7355845, -7249897, -7149158, -7053427, -6963075, -6877928, -6797740, -6722385, -6651242, -6584582, -6521881, -6462948, -6407943, -6356192, -6307555, -6261984, -6219377, -6179499, -6142003, -6107015, -6074364, -6043691, -6015000, -5988077, -5963014, -5939623, -5917656, -5897190, -5878019, -5860083, -5843344, -5827640, -5812964, -5799252, -5786468, -5774542, -5763408, -5753039, -5743328, -5734232, -5725743, -5717888, -5710486, -5703577, -5697172, -5691128, -5685435, -5680119, -5675185, -5670631, -5606153]
private def midC2 : List ℤ := [-12059504, -11770954, -11489300, -11215541, -10950798, -10694563, -10448514, -10214514, -9992923, -9782994, -9584681, -9397409, -9220807, -9054326, -8897982, -8750594, -8612010, -8482093, -8360067, -8245738, -8137891, -8037056, -7942735, -7854606, -7772198, -7695249, -7623441, -7556380, -7493823, -7435582, -7381166, -7330293, -7282807, -7238402, -7196940, -7158187, -7122062, -7088470, -7056986, -7027694, -7000263, -6974704, -6950795, -6928444, -6907644, -6888180, -6870102, -6853243, -6837465, -6822753, -6808974, -6796050, -6784075, -6772932, -6762474, -6752774, -6743771, -6735253, -6727247, -6719811, -6712865, -6706448, -6616195]
private def midC3 : List ℤ := [-16563865, -16006640, -15477045, -14975278, -14500789, -14052293, -13629734, -13230732, -12856990, -12507818, -12183087, -11879341, -11595769, -11331165, -11084900, -10855746, -10642833, -10445140, -10261587, -10091227, -9932330, -9784638, -9647171, -9519303, -9400272, -9289783, -9187262, -9091629, -9002599, -8919667, -8842315, -8770424, -8703721, -8641614, -8583682, -8529683, -8479454, -8432827, -8389240, -8348653, -8310735, -8275404, -8242491, -8211838, -8183351, -8156815, -8132119, -8109065, -8087576, -8067548, -8048767, -8031229, -8014928, -7999811, -7985615, -7972407, -7960184, -7948620, -7937783, -7927699, -7918249, -7909500, -7786955]
private def midC4 : List ℤ := [-20985646, -20089655, -19256375, -18479385, -17756172, -17085800, -16467523, -15896524, -15367869, -14878498, -14427462, -14009708, -13624543, -13268274, -12939325, -12635688, -12353994, -12094048, -11853404, -11631289, -11424927, -11233581, -11056443, -10893195, -10741645, -10600989, -10470510, -10349178, -10236466, -10131917, -10034626, -9944087, -9860034, -9781781, -9709029, -9641159, -9578171, -9519732, -9465305, -9414720, -9367659, -9323608, -9282549, -9244365, -9208874, -9175768, -9144981, -9116266, -9089498, -9064595, -9041315, -9019521, -8999219, -8980393, -8962751, -8946347, -8931133, -8916740, -8903313, -8890805, -8879128, -8868278, -8717339]
private def midC5 : List ℤ := [-25337825, -24063138, -22895724, -21826355, -20847283, -19951133, -19131425, -18381091, -17693331, -17064396, -16487003, -15955985, -15467762, -15019086, -14606482, -14226261, -13876777, -13555729, -13260077, -12987031, -12734458, -12500959, -12284536, -12084383, -11899148, -11727446, -11568424, -11421002, -11284465, -11157893, -11040767, -10932350, -10831886, -10738332, -10651267, -10570220, -10494957, -10425141, -10360050, -10299453, -10243122, -10190549, -10141735, -10096217, -10053835, -10014408, -9977763, -9943599, -9911732, -9882068, -9854438, -9828629, -9804557, -9782192, -9761258, -9741814, -9723791, -9706816, -9690974, -9676168, -9662362, -9649535, -9470925]
private def midC6 : List ℤ := [-28831033, -27226297, -25774759, -24453963, -23253273, -22161024, -21168036, -20268158, -19447128, -18695470, -18007748, -17378723, -16804697, -16280194, -15798112, -15354569, -14947711, -14574060, -14230126, -13913223, -13621734, -13352831, -13104730, -12876579, -12665217, -12469234, -12288374, -12120596, -11964854, -11821047, -11687387, -11563476, -11448536, -11341753, -11242451, -11150311, -11064662, -10985074, -10911186, -10842618, -10779041, -10719660, -10664442, -10613074, -10565347, -10520968, -10479702, -10441192, -10405286, -10371823, -10340668, -10311560, -10284338, -10259092, -10235466, -10213470, -10193065, -10173865, -10155916, -10139171, -10123585, -10109109, -9908028]
private def midC7 : List ℤ := [-31242656, -29385986, -27719407, -26209793, -24840789, -23602713, -22485073, -21466509, -20542135, -19701761, -18937336, -18240708, -17605569, -17023627, -16490496, -16001564, -15552704, -15140259, -14762200, -14415013, -14094038, -13799415, -13528722, -13279186, -13048747, -12835071, -12636783, -12453930, -12285205, -12128690, -11983693, -11849002, -11724371, -11608461, -11500819, -11400699, -11307954, -11222072, -11142187, -11067877, -10998748, -10934188, -10874236, -10818402, -10766455, -10718177, -10673255, -10631470, -10592626, -10556411, -10522704, -10491248, -10461842, -10434580, -10409078, -10385280, -10363239, -10342510, -10323116, -10305027, -10288186, -10272547, -10055401]
private def midC8 : List ℤ := [-33668538, -31522896, -29600742, -27875747, -26326696, -24926404, -23661130, -22514488, -21478737, -20538450, -19688727, -18912218, -18205655, -17560525, -16969943, -16430129, -15934445, -15481344, -15065721, -14684520, -14333163, -14009481, -13712674, -13440336, -13190240, -12960195, -12748354, -12553148, -12373012, -12206757, -12053114, -11911214, -11780162, -11658749, -11546256, -11441956, -11345383, -11255941, -11173031, -11096059, -11024711, -10958248, -10896523, -10839201, -10785939, -10736432, -10690367, -10647518, -10607680, -10570551, -10535984, -10503733, -10473665, -10445816, -10419759, -10395534, -10373099, -10352009, -10332268, -10313863, -10296723, -10280806, -10059874]
private def midC9 : List ℤ := [-35264036, -32882424, -30756215, -28855080, -27152858, -25620591, -24238072, -22989107, -21860607, -20842196, -19916267, -19080994, -18327306, -17645971, -17028946, -16468863, -15959707, -15496061, -15073067, -14686748, -14333163, -14009481, -13712674, -13440336, -13190240, -12960195, -12748354, -12553148, -12373012, -12206757, -12053114, -11911214, -11780162, -11658749, -11546256, -11441956, -11345383, -11255941, -11173031, -11096059, -11024711, -10958248, -10896523, -10839201, -10785939, -10736432, -10690367, -10647518, -10607680, -10570551, -10535984, -10503733, -10473665, -10445816, -10419759, -10395534, -10373099, -10352009, -10332268, -10313863, -10296723, -10280806, -10059874]
private def midC10 : List ℤ := [-36191921, -33607494, -31301002, -29246070, -27406953, -25774363, -24324513, -23032390, -21878094, -20844317, -19916267, -19080994, -18327306, -17645971, -17028946, -16468863, -15959707, -15496061, -15073067, -14686748, -14333163, -14009481, -13712674, -13440336, -13190240, -12960195, -12748354, -12553148, -12373012, -12206757, -12053114, -11911214, -11780162, -11658749, -11546256, -11441956, -11345383, -11255941, -11173031, -11096059, -11024711, -10958248, -10896523, -10839201, -10785939, -10736432, -10690367, -10647518, -10607680, -10570551, -10535984, -10503733, -10473665, -10445816, -10419759, -10395534, -10373099, -10352009, -10332268, -10313863, -10296723, -10280806, -10059874]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC0 : batchRunF 868140367 954 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 1 0 (List.replicate 63 0) = midC0 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC1 : batchRunF 868140367 954 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 1 4096 midC0 = midC1 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC2 : batchRunF 868140367 954 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 1 8192 midC1 = midC2 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC3 : batchRunF 868140367 954 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 2 12288 midC2 = midC3 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC4 : batchRunF 868140367 954 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 3 20480 midC3 = midC4 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC5 : batchRunF 868140367 954 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 5 32768 midC4 = midC5 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC6 : batchRunF 868140367 954 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 7 53248 midC5 = midC6 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC7 : batchRunF 868140367 954 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 8 81920 midC6 = midC7 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC8 : batchRunF 868140367 954 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 14 114688 midC7 = midC8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC9 : batchRunF 868140367 954 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 18 172032 midC8 = midC9 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC10 : batchRunF 868140367 954 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 24 245760 midC9 = midC10 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidC11 : batchRunF 868140367 954 12 13 (2 ^ 13 - 1) (repMask 12 13) (periodic 13 12) PLm NLm RLm (rows.map LmoRow.x) midPats 27 344064 midC10 = rows.map LmoRow.mid := by decide +kernel

private theorem hmid : StateM (rows.map LmoRow.x) 954 172 29 454656 PLy midPats (rows.map LmoRow.mid) := by
  have hxmax : ∀ x ∈ rows.map LmoRow.x, x ≤ 868140367 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have hm := checkLmoMeta_mem rows hmeta r hr
    simp only [checkLmoRowMeta, Bool.and_eq_true] at hm
    exact Nat.le_of_ble_eq_true hm.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hst0 := stateM_zero (rows.map LmoRow.x) 954 172 29 PLy midPats
  rw [show (rows.map LmoRow.x).length = 63 by decide] at hst0
  have hst1 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 1 0 _ hst0
  rw [hmidC0] at hst1
  rw [show 0 + 1 * 2 ^ 12 = 4096 by decide] at hst1
  have hst2 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 1 4096 _ hst1
  rw [hmidC1] at hst2
  rw [show 4096 + 1 * 2 ^ 12 = 8192 by decide] at hst2
  have hst3 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 1 8192 _ hst2
  rw [hmidC2] at hst3
  rw [show 8192 + 1 * 2 ^ 12 = 12288 by decide] at hst3
  have hst4 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 2 12288 _ hst3
  rw [hmidC3] at hst4
  rw [show 12288 + 2 * 2 ^ 12 = 20480 by decide] at hst4
  have hst5 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 3 20480 _ hst4
  rw [hmidC4] at hst5
  rw [show 20480 + 3 * 2 ^ 12 = 32768 by decide] at hst5
  have hst6 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 5 32768 _ hst5
  rw [hmidC5] at hst6
  rw [show 32768 + 5 * 2 ^ 12 = 53248 by decide] at hst6
  have hst7 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 7 53248 _ hst6
  rw [hmidC6] at hst7
  rw [show 53248 + 7 * 2 ^ 12 = 81920 by decide] at hst7
  have hst8 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 8 81920 _ hst7
  rw [hmidC7] at hst8
  rw [show 81920 + 8 * 2 ^ 12 = 114688 by decide] at hst8
  have hst9 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 14 114688 _ hst8
  rw [hmidC8] at hst9
  rw [show 114688 + 14 * 2 ^ 12 = 172032 by decide] at hst9
  have hst10 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 18 172032 _ hst9
  rw [hmidC9] at hst10
  rw [show 172032 + 18 * 2 ^ 12 = 245760 by decide] at hst10
  have hst11 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 24 245760 _ hst10
  rw [hmidC10] at hst11
  rw [show 245760 + 24 * 2 ^ 12 = 344064 by decide] at hst11
  have hst12 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax hPLm hNLm hRLm hcov 27 344064 _ hst11
  rw [hmidC11] at hst12
  simpa only [show 344064 + 27 * 2 ^ 12 = 454656 by decide] using hst12

private theorem hlmo_all : ∀ r ∈ rows, Nat.primeCounting r.x = r.piVal := by
  refine lmo_rows_sound (by decide) (by decide) (by decide) (by decide) hPLy hPLe hpiY ?_ (by decide) (by decide) (by decide) hPLK_sort hPLK_mem (by decide) hSps_sort hSps_mem hcov hmeta hord hp2 heI hmid
  intro m hm; by_contra hc; push Not at hc; nlinarith

private theorem hfc0 : Fc 15600 118785283 = 13033760 := by
  have hpi0 : Nat.primeCounting 237570566 = 13035577 := hlmo_all ⟨237570566, 15414, 1639, 7766159, 8452571, 945150, -10059874, 13035577⟩ (by simp [rows])
  have h := fc_from_pi (z := 237570566) (k := 15600) (a := 118785283) (b := 15599) (by decide) (by decide) (by decide) (by decide) rfl hpi0 hpiKw
  simpa using h

private def winBlks : List (List (ℕ × ℕ) × ℕ) := [
  ([(510, 13033799), (519, 13033800), (528, 13033801), (537, 13033802), (573, 13033803), (600, 13033807), (618, 13033810), (654, 13033812), (699, 13033816), (753, 13033821), (870, 13033827), (978, 13033840), (1077, 13033852), (1194, 13033863), (1365, 13033876), (1563, 13033895), (1797, 13033917), (2040, 13033943), (2247, 13033970), (2499, 13033993), (2769, 13034021), (3093, 13034051), (3516, 13034087), (3930, 13034134), (4470, 13034180), (5028, 13034240), (5640, 13034302), (6270, 13034370), (6918, 13034440), (7584, 13034512), (8196, 13034586), (8817, 13034654), (9456, 13034723), (10113, 13034794), (10761, 13034867), (11436, 13034939), (12210, 13035014), (13119, 13035100), (14028, 13035201), (15063, 13035302), (16143, 13035417), (17304, 13035537), (18564, 13035666), (19716, 13035806), (20868, 13035934), (22092, 13036062), (23289, 13036198), (24666, 13036331), (26187, 13036484), (27744, 13036653), (29409, 13036826), (31263, 13037011), (33207, 13037217), (35268, 13037433), (37392, 13037662), (39552, 13037898), (41856, 13038138), (44259, 13038394), (47004, 13038661), (49911, 13038966), (53169, 13039289), (56787, 13039651), (60603, 13040053), (64680, 13040477), (69108, 13040930), (73689, 13041422), (78648, 13041931), (84138, 13042482), (89844, 13043092), (96243, 13043726), (103245, 13044437), (110886, 13045215), (119121, 13046064), (127923, 13046979), (137139, 13047957), (147075, 13048981), (157371, 13050085), (168441, 13051229), (180195, 13052459), (192471, 13053765), (205584, 13055129), (219498, 13056586), (234483, 13058132), (250089, 13059797)], 13061039),
  ([(4703, 13061531), (22802, 13063393), (42035, 13065404), (62663, 13067541), (84641, 13069833), (108122, 13072275), (132917, 13074884), (159602, 13077639), (188465, 13080604), (219731, 13083811), (253058, 13087285)], 13088251),
  ([(26149, 13090988), (63652, 13094903), (103846, 13099070), (147514, 13103536), (194296, 13108388), (245011, 13113586)], 13115358),
  ([(37119, 13119221), (95655, 13125249), (158286, 13131753), (225201, 13138712)], 13142549),
  ([(34481, 13146147), (111269, 13154083), (193412, 13162615)], 13169733),
  ([(19108, 13171742), (112852, 13181502), (212914, 13191918)], 13197082),
  ([(57177, 13203036), (171990, 13214859)], 13224228),
  ([(32903, 13227616), (164825, 13241289)], 13251324),
  ([(44971, 13255947), (197602, 13271757)], 13278417),
  ([(99987, 13288716)], 13305390)
]

private def winQs : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (9, 99987, 13288716, 242489131, 13290533),
  (8, 197602, 13271757, 242160073, 13273574),
  (8, 44971, 13255947, 241854811, 13257764),
  (7, 164825, 13241289, 241570231, 13243106),
  (7, 32903, 13227616, 241306387, 13229433),
  (6, 171990, 13214859, 241060273, 13216676),
  (6, 57177, 13203036, 240830647, 13204853),
  (5, 212914, 13191918, 240617833, 13193735),
  (5, 112852, 13181502, 240417709, 13183319),
  (5, 19108, 13171742, 240230221, 13173559),
  (4, 193412, 13162615, 240054541, 13164432),
  (4, 111269, 13154083, 239890255, 13155900),
  (4, 34481, 13146147, 239736679, 13147964),
  (3, 225201, 13138712, 239593831, 13140529),
  (3, 158286, 13131753, 239460001, 13133570),
  (3, 95655, 13125249, 239334739, 13127066),
  (3, 37119, 13119221, 239217667, 13121038),
  (2, 245011, 13113586, 239109163, 13115403),
  (2, 194296, 13108388, 239007733, 13110205),
  (2, 147514, 13103536, 238914169, 13105353),
  (2, 103846, 13099070, 238826833, 13100887),
  (2, 63652, 13094903, 238746445, 13096720),
  (2, 26149, 13090988, 238671439, 13092805),
  (1, 253058, 13087285, 238600969, 13089102),
  (1, 219731, 13083811, 238534315, 13085628),
  (1, 188465, 13080604, 238471783, 13082421),
  (1, 159602, 13077639, 238414057, 13079456),
  (1, 132917, 13074884, 238360687, 13076701),
  (1, 108122, 13072275, 238311097, 13074092),
  (1, 84641, 13069833, 238264135, 13071650),
  (1, 62663, 13067541, 238220179, 13069358),
  (1, 42035, 13065404, 238178923, 13067221),
  (1, 22802, 13063393, 238140457, 13065210),
  (1, 4703, 13061531, 238104259, 13063348),
  (0, 250089, 13059797, 238070743, 13061614),
  (0, 234483, 13058132, 238039531, 13059949),
  (0, 219498, 13056586, 238009561, 13058403),
  (0, 205584, 13055129, 237981733, 13056946),
  (0, 192471, 13053765, 237955507, 13055582),
  (0, 180195, 13052459, 237930955, 13054276),
  (0, 168441, 13051229, 237907447, 13053046),
  (0, 157371, 13050085, 237885307, 13051902),
  (0, 147075, 13048981, 237864715, 13050798),
  (0, 137139, 13047957, 237844843, 13049774),
  (0, 127923, 13046979, 237826411, 13048796),
  (0, 119121, 13046064, 237808807, 13047881),
  (0, 110886, 13045215, 237792337, 13047032),
  (0, 103245, 13044437, 237777055, 13046254),
  (0, 96243, 13043726, 237763051, 13045543),
  (0, 89844, 13043092, 237750253, 13044909),
  (0, 84138, 13042482, 237738841, 13044299),
  (0, 78648, 13041931, 237727861, 13043748),
  (0, 73689, 13041422, 237717943, 13043239),
  (0, 69108, 13040930, 237708781, 13042747),
  (0, 64680, 13040477, 237699925, 13042294),
  (0, 60603, 13040053, 237691771, 13041870),
  (0, 56787, 13039651, 237684139, 13041468),
  (0, 53169, 13039289, 237676903, 13041106),
  (0, 49911, 13038966, 237670387, 13040783),
  (0, 47004, 13038661, 237664573, 13040478),
  (0, 44259, 13038394, 237659083, 13040211),
  (0, 41856, 13038138, 237654277, 13039955),
  (0, 39552, 13037898, 237649669, 13039715),
  (0, 37392, 13037662, 237645349, 13039479),
  (0, 35268, 13037433, 237641101, 13039250),
  (0, 33207, 13037217, 237636979, 13039034),
  (0, 31263, 13037011, 237633091, 13038828),
  (0, 29409, 13036826, 237629383, 13038643),
  (0, 27744, 13036653, 237626053, 13038470),
  (0, 26187, 13036484, 237622939, 13038301),
  (0, 24666, 13036331, 237619897, 13038148),
  (0, 23289, 13036198, 237617143, 13038015),
  (0, 22092, 13036062, 237614749, 13037879),
  (0, 20868, 13035934, 237612301, 13037751),
  (0, 19716, 13035806, 237609997, 13037623),
  (0, 18564, 13035666, 237607693, 13037483),
  (0, 17304, 13035537, 237605173, 13037354),
  (0, 16143, 13035417, 237602851, 13037234),
  (0, 15063, 13035302, 237600691, 13037119),
  (0, 14028, 13035201, 237598621, 13037018),
  (0, 13119, 13035100, 237596803, 13036917),
  (0, 12210, 13035014, 237594985, 13036831),
  (0, 11436, 13034939, 237593437, 13036756),
  (0, 10761, 13034867, 237592087, 13036684),
  (0, 10113, 13034794, 237590791, 13036611),
  (0, 9456, 13034723, 237589477, 13036540),
  (0, 8817, 13034654, 237588199, 13036471),
  (0, 8196, 13034586, 237586957, 13036403),
  (0, 7584, 13034512, 237585733, 13036329),
  (0, 6918, 13034440, 237584401, 13036257),
  (0, 6270, 13034370, 237583105, 13036187),
  (0, 5640, 13034302, 237581845, 13036119),
  (0, 5028, 13034240, 237580621, 13036057),
  (0, 4470, 13034180, 237579505, 13035997),
  (0, 3930, 13034134, 237578425, 13035951),
  (0, 3516, 13034087, 237577597, 13035904),
  (0, 3093, 13034051, 237576751, 13035868),
  (0, 2769, 13034021, 237576103, 13035838),
  (0, 2499, 13033993, 237575563, 13035810),
  (0, 2247, 13033970, 237575059, 13035787),
  (0, 2040, 13033943, 237574645, 13035760),
  (0, 1797, 13033917, 237574159, 13035734),
  (0, 1563, 13033895, 237573691, 13035712),
  (0, 1365, 13033876, 237573295, 13035693),
  (0, 1194, 13033863, 237572953, 13035680),
  (0, 1077, 13033852, 237572719, 13035669),
  (0, 978, 13033840, 237572521, 13035657),
  (0, 870, 13033827, 237572305, 13035644),
  (0, 753, 13033821, 237572071, 13035638),
  (0, 699, 13033816, 237571963, 13035633),
  (0, 654, 13033812, 237571873, 13035629),
  (0, 618, 13033810, 237571801, 13035627),
  (0, 600, 13033807, 237571765, 13035624),
  (0, 573, 13033803, 237571711, 13035620),
  (0, 537, 13033802, 237571639, 13035619),
  (0, 528, 13033801, 237571621, 13035618),
  (0, 519, 13033800, 237571603, 13035617),
  (0, 510, 13033799, 237571585, 13035616)
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem hwin_blks : checkWinBlocks (primePats 262144 PLw) 118785283 13033760 winBlks = true := by decide +kernel

private theorem hwin_qs : checkWinQueries 15600 1818 118785283 winBlks winQs = true := by decide +kernel

private def chain : List (ℕ × ℕ) :=
  (rows.take 62).map (fun r => (r.x, r.piVal)) ++ winQs.map (fun e => (e.2.2.2.1, e.2.2.2.2))

private theorem hchain : checkChain 18 48067216 chain 13035616 = true := by decide +kernel

theorem bound : (bstep 18)^[850] 1748116320731 ≤ 13035616 := by
  have hp1 : ChebUB.chebIter 18 91 1748116320731 ≤ 48067216 := by
    exact le_of_eq (by decide +kernel : ChebUB.chebIter 18 91 1748116320731 = 48067216)
  have hwin_all := checkWinQueries_sound (k := 15600) (piKw := 1818) (A := 118785283) (base := 13033760) (by decide) hPLw hpiKw winBlks (by decide +kernel) hfc0 hwin_blks winQs hwin_qs
  have hall : ∀ e ∈ chain, Nat.primeCounting e.1 ≤ e.2 := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h1
      exact le_of_eq (hlmo_all r (List.mem_of_mem_take hr))
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h2
      exact le_of_eq (hwin_all w hw)
  have hsteps : 91 + chain.length ≤ 850 := by decide +kernel
  exact backward_trap hsteps hp1 hall hchain

end Slope18

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H3_R1.H1 := by
  intro k hlo hhi
  interval_cases k
  · exact Slope15.bound
  · exact Slope16.bound
  · exact Slope17.bound
  · exact Slope18.bound
