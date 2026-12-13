import OMAReductions.R_OeisA247824_conjecture_2_R2_H3_R1_H2_R1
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

private theorem log_two_gt : (69314 : ℝ) / 100000 < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

private theorem log_three_lt : Real.log 3 < 1098614 / 1000000 := by
  have h1 : Real.log (3 / 2 : ℝ) < 405466 / 1000000 :=
    log_lt_of_lt_taylor6 (by norm_num) (by norm_num) (by norm_num)
  have h2 : Real.log (3 : ℝ) = Real.log (3 / 2 : ℝ) + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith [Real.log_two_lt_d9]

private theorem log_three_gt : (1098611 : ℝ) / 1000000 < Real.log 3 := by
  have h1 : Real.log (4 / 3 : ℝ) < 287683 / 1000000 :=
    log_lt_of_lt_taylor6 (by norm_num) (by norm_num) (by norm_num)
  have h2 : Real.log (3 : ℝ) = 2 * Real.log 2 - Real.log (4 / 3 : ℝ) := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h4]; ring
  linarith [Real.log_two_gt_d9]

private theorem log_five_lt : Real.log 5 < 1609439 / 1000000 := by
  have h1 : Real.log (5 / 4 : ℝ) < 223144 / 1000000 :=
    log_lt_of_lt_taylor6 (by norm_num) (by norm_num) (by norm_num)
  have h2 : Real.log (5 : ℝ) = Real.log (5 / 4 : ℝ) + 2 * Real.log 2 := by
    rw [show (2 : ℝ) * Real.log 2 = Real.log (2 ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num,
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith [Real.log_two_lt_d9]

private theorem log_five_gt : (1609436 : ℝ) / 1000000 < Real.log 5 := by
  have h1 : Real.log (6 / 5 : ℝ) < 182322 / 1000000 :=
    log_lt_of_lt_taylor6 (by norm_num) (by norm_num) (by norm_num)
  have h2 : Real.log (5 : ℝ) = Real.log 2 + Real.log 3 - Real.log (6 / 5 : ℝ) := by
    have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h6]; ring
  linarith [Real.log_two_gt_d9, log_three_gt]

private theorem log_seven_lt : Real.log 7 < 1945913 / 1000000 := by
  have h1 : Real.log (7 / 6 : ℝ) < 154151 / 1000000 :=
    log_lt_of_lt_taylor6 (by norm_num) (by norm_num) (by norm_num)
  have h2 : Real.log (7 : ℝ) = Real.log (7 / 6 : ℝ) + Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith [Real.log_two_lt_d9, log_three_lt]

private theorem log_eleven_lt : Real.log 11 < 2397898 / 1000000 := by
  have h1 : Real.log (11 / 10 : ℝ) < 95311 / 1000000 :=
    log_lt_of_lt_taylor6 (by norm_num) (by norm_num) (by norm_num)
  have h2 : Real.log (11 : ℝ) = Real.log (11 / 10 : ℝ) + Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith [Real.log_two_lt_d9, log_five_lt]

private theorem log_thirteen_lt : Real.log 13 < 2564952 / 1000000 := by
  have h1 : Real.log (13 / 12 : ℝ) < 80043 / 1000000 :=
    log_lt_of_lt_taylor6 (by norm_num) (by norm_num) (by norm_num)
  have h2 : Real.log (13 : ℝ) = Real.log (13 / 12 : ℝ) + 2 * Real.log 2 + Real.log 3 := by
    rw [show (2 : ℝ) * Real.log 2 = Real.log (2 ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num,
      ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith [Real.log_two_lt_d9, log_three_lt]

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

private theorem log_3000_gt : (8 : ℝ) < Real.log 3000 := by
  have h1 : Real.log (3000 : ℝ) = 11 * Real.log 2 + Real.log (1 + 119 / 256 : ℝ) := by
    rw [show (11 : ℝ) * Real.log 2 = Real.log (2 ^ (11 : ℕ)) by rw [Real.log_pow]; norm_num,
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h2 := two_mul_div_le_log_one_add (u := 119 / 256) (by norm_num)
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

private theorem T_div_sum_vonMangoldt (n k : ℕ) (hk : 1 ≤ k) :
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
-- Part 3: Zero-induction Chebyshev-30 lower bound for psi(n)
-- ============================================================

private noncomputable def S30 (n : ℕ) : ℝ :=
  T n - T (n / 2) - T (n / 3) - T (n / 5) + T (n / 30)

private def E30 (t : ℕ) : ℤ :=
  ((t + t / 30 : ℕ) : ℤ) - ((t / 2 + t / 3 + t / 5 : ℕ) : ℤ)

private theorem E30_le_one (t : ℕ) : E30 t ≤ 1 := by
  unfold E30; omega

private theorem S30_eq_sum_E30 (n : ℕ) :
    S30 n = ∑ d ∈ Icc 1 n, Λ d * (E30 (n / d) : ℝ) := by
  unfold S30
  rw [T_eq_sum_vonMangoldt, T_div_sum_vonMangoldt n 2 (by decide),
    T_div_sum_vonMangoldt n 3 (by decide), T_div_sum_vonMangoldt n 5 (by decide),
    T_div_sum_vonMangoldt n 30 (by decide)]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold E30
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Nat.cast_add]
  ring

private theorem S30_le_psi (n : ℕ) : S30 n ≤ Chebyshev.psi (n : ℝ) := by
  rw [S30_eq_sum_E30, psi_nat_eq_Icc]
  refine Finset.sum_le_sum fun d _ => ?_
  have hL : 0 ≤ Λ d := vonMangoldt_nonneg
  have hE : (E30 (n / d) : ℝ) ≤ 1 := by exact_mod_cast E30_le_one (n / d)
  nlinarith

private theorem g_comb30_eq (n : ℕ) (hn : 1 ≤ n) :
    g (n : ℝ) - g ((n : ℝ) / 2) - g ((n : ℝ) / 3) - g ((n : ℝ) / 5) + g ((n : ℝ) / 30) =
    (n : ℝ) * ((14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5) / 30) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hl30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  unfold g
  rw [Real.log_div hn0 (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (3 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (5 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (30 : ℝ) ≠ 0),
    hl30]
  ring

private theorem A30_gt :
    (92129 / 100000 : ℝ) < (14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5) / 30 := by
  linarith [Real.log_two_gt_d9, log_three_gt, log_five_gt]

theorem psi_nat_lower (n : ℕ) :
    (92129 / 100000 : ℝ) * n - 10 * Real.sqrt n ≤ Chebyshev.psi (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Chebyshev.psi]
  · have h1 := T_div_lower n 1 (by decide)
    have h2 := T_div_upper n 2 (by decide)
    have h3 := T_div_upper n 3 (by decide)
    have h5 := T_div_upper n 5 (by decide)
    have h30 := T_div_lower n 30 (by decide)
    simp only [Nat.div_one, Nat.cast_one, div_one] at h1
    have hg := g_comb30_eq n hn
    have hA := A30_gt
    have hlog := log_add_two_le_two_sqrt (x := (n : ℝ)) (by exact_mod_cast hn)
    have hS := S30_le_psi n
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    unfold S30 at hS
    nlinarith

-- ============================================================
-- Part 4: 15-term L=30030 Chebyshev identity -> psi(n) <= 1.0495*n + 95*sqrt(n)
-- ============================================================

private noncomputable def S3 (n : ℕ) : ℝ :=
  T n + T (n / 6) + T (n / 10) + T (n / 14) + T (n / 15)
  - T (n / 2) - T (n / 3) - T (n / 5) - T (n / 7) - T (n / 11) - T (n / 13)
  - T (n / 30) - T (n / 42) - T (n / 286) - T (n / 10010)

private def E3pos (t : ℕ) : ℕ :=
  t + t / 6 + t / 10 + t / 14 + t / 15

private def E3neg (t : ℕ) : ℕ :=
  t / 2 + t / 3 + t / 5 + t / 7 + t / 11 + t / 13 + t / 30 + t / 42 + t / 286 + t / 10010

private def E3 (t : ℕ) : ℤ := (E3pos t : ℤ) - (E3neg t : ℤ)

private theorem E3_periodic (t : ℕ) : E3 (t + 30030) = E3 t := by
  unfold E3 E3pos E3neg; omega

private theorem E3_mod (t : ℕ) : E3 t = E3 (t % 30030) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hlt : t < 30030
    · rw [Nat.mod_eq_of_lt hlt]
    · have hsub : t = (t - 30030) + 30030 := by omega
      rw [hsub, E3_periodic, Nat.add_mod_right]
      exact ih (t - 30030) (by omega)

private def lb3 (t : ℕ) : ℕ :=
  Nat.add
    (Nat.add (if Nat.ble 1 t && Nat.blt t 66 then 1 else 0)
             (if Nat.ble 67 t && Nat.blt t 429 then 1 else 0))
    (Nat.add (if Nat.ble 17 t && Nat.blt t 22 then 1 else 0)
             (if Nat.ble 29 t && Nat.blt t 35 then 1 else 0))

private def checkE3At (t : ℕ) : Bool :=
  Nat.ble (Nat.add (E3neg t) (lb3 t)) (E3pos t)

private def checkE3Span (base : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkE3At (Nat.add base k) && checkE3Span base k

private def checkE3Outer : ℕ → Bool
  | 0 => true
  | c + 1 => checkE3Span (Nat.mul c 100) 100 && checkE3Outer c

private theorem checkE3Span_sound (base : ℕ) :
    ∀ n, checkE3Span base n = true → ∀ k < n, checkE3At (base + k) = true := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ m ih =>
    intro h k hk
    simp only [checkE3Span, Bool.and_eq_true] at h
    rcases (show k = m ∨ k < m by omega) with rfl | hlt
    · exact h.1
    · exact ih h.2 k hlt

private theorem checkE3Outer_sound :
    ∀ m, checkE3Outer m = true → ∀ t < m * 100, checkE3At t = true := by
  intro m
  induction m with
  | zero => intro _ t ht; omega
  | succ c ih =>
    intro h t ht
    simp only [checkE3Outer, Bool.and_eq_true] at h
    by_cases hlt : t < c * 100
    · exact ih h.2 t hlt
    · have hsp := checkE3Span_sound (c * 100) 100 h.1 (t - c * 100) (by omega)
      rwa [show c * 100 + (t - c * 100) = t by omega] at hsp

private theorem checkE3Outer_ok : checkE3Outer 301 = true := by decide +kernel

private theorem E3_lower_nat (t : ℕ) (ht : t < 30030) : E3neg t + lb3 t ≤ E3pos t := by
  have h := checkE3Outer_sound 301 checkE3Outer_ok t (by omega)
  exact Nat.le_of_ble_eq_true h

private theorem E3_nonneg (t : ℕ) : (0 : ℤ) ≤ E3 t := by
  have h := E3_lower_nat (t % 30030) (Nat.mod_lt t (by decide))
  rw [E3_mod t]
  unfold E3
  omega

private theorem E3_lower (t : ℕ) :
    ((if 1 ≤ t then (1 : ℝ) else 0) - (if 66 ≤ t then (1 : ℝ) else 0) +
     ((if 67 ≤ t then (1 : ℝ) else 0) - (if 429 ≤ t then (1 : ℝ) else 0)) +
     ((if 17 ≤ t then (1 : ℝ) else 0) - (if 22 ≤ t then (1 : ℝ) else 0)) +
     ((if 29 ≤ t then (1 : ℝ) else 0) - (if 35 ≤ t then (1 : ℝ) else 0))) ≤ (E3 t : ℝ) := by
  by_cases hlt : t < 30030
  · have hnat := E3_lower_nat t hlt
    have hi : (lb3 t : ℤ) ≤ E3 t := by unfold E3; omega
    have hr : (lb3 t : ℝ) ≤ (E3 t : ℝ) := by exact_mod_cast hi
    have hlb :
        ((if 1 ≤ t then (1 : ℝ) else 0) - (if 66 ≤ t then (1 : ℝ) else 0) +
         ((if 67 ≤ t then (1 : ℝ) else 0) - (if 429 ≤ t then (1 : ℝ) else 0)) +
         ((if 17 ≤ t then (1 : ℝ) else 0) - (if 22 ≤ t then (1 : ℝ) else 0)) +
         ((if 29 ≤ t then (1 : ℝ) else 0) - (if 35 ≤ t then (1 : ℝ) else 0))) = (lb3 t : ℝ) := by
      unfold lb3
      have hseg (a b : ℕ) (hab : a ≤ b) :
          (if a ≤ t then (1 : ℝ) else 0) - (if b ≤ t then (1 : ℝ) else 0) =
          ((if Nat.ble a t && Nat.blt t b then 1 else 0 : ℕ) : ℝ) := by
        by_cases ha : a ≤ t
        · by_cases hb : t < b
          · have hnb : ¬ (b ≤ t) := by omega
            simp [ha, hnb, Nat.ble_eq.mpr ha, Nat.blt_eq.mpr hb]
          · have hge : b ≤ t := by omega
            have hbf : Nat.blt t b = false := Bool.eq_false_iff.mpr (fun h => hb (Nat.blt_eq.mp h))
            simp [ha, hge, hbf]
        · have hnb : ¬ (b ≤ t) := by omega
          have haf : Nat.ble a t = false := Bool.eq_false_iff.mpr (fun h => ha (Nat.le_of_ble_eq_true h))
          simp [ha, hnb, haf]
      rw [hseg 1 66 (by decide), hseg 67 429 (by decide), hseg 17 22 (by decide), hseg 29 35 (by decide)]
      simp only [Nat.add_eq, Nat.cast_add]
      ring
    linarith
  · have hnn : (0 : ℝ) ≤ (E3 t : ℝ) := by exact_mod_cast E3_nonneg t
    have h1 : 1 ≤ t := by omega
    have h2 : 66 ≤ t := by omega
    have h3 : 67 ≤ t := by omega
    have h4 : 429 ≤ t := by omega
    have h5 : 17 ≤ t := by omega
    have h6 : 22 ≤ t := by omega
    have h7 : 29 ≤ t := by omega
    have h8 : 35 ≤ t := by omega
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, ite_true]
    linarith

private theorem S3_eq_sum_E3 (n : ℕ) :
    S3 n = ∑ d ∈ Icc 1 n, Λ d * (E3 (n / d) : ℝ) := by
  unfold S3
  rw [T_eq_sum_vonMangoldt,
    T_div_sum_vonMangoldt n 6 (by decide), T_div_sum_vonMangoldt n 10 (by decide),
    T_div_sum_vonMangoldt n 14 (by decide), T_div_sum_vonMangoldt n 15 (by decide),
    T_div_sum_vonMangoldt n 2 (by decide), T_div_sum_vonMangoldt n 3 (by decide),
    T_div_sum_vonMangoldt n 5 (by decide), T_div_sum_vonMangoldt n 7 (by decide),
    T_div_sum_vonMangoldt n 11 (by decide), T_div_sum_vonMangoldt n 13 (by decide),
    T_div_sum_vonMangoldt n 30 (by decide), T_div_sum_vonMangoldt n 42 (by decide),
    T_div_sum_vonMangoldt n 286 (by decide), T_div_sum_vonMangoldt n 10010 (by decide)]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold E3 E3pos E3neg
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Nat.cast_add]
  ring

private theorem psi_comb_le_S3 (n : ℕ) :
    Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n / 66 : ℕ) : ℝ) +
      (Chebyshev.psi ((n / 67 : ℕ) : ℝ) - Chebyshev.psi ((n / 429 : ℕ) : ℝ)) +
      (Chebyshev.psi ((n / 17 : ℕ) : ℝ) - Chebyshev.psi ((n / 22 : ℕ) : ℝ)) +
      (Chebyshev.psi ((n / 29 : ℕ) : ℝ) - Chebyshev.psi ((n / 35 : ℕ) : ℝ)) ≤ S3 n := by
  rw [S3_eq_sum_E3]
  have h1 := sum_indicator_psi n 1 (by decide)
  have h66 := sum_indicator_psi n 66 (by decide)
  have h67 := sum_indicator_psi n 67 (by decide)
  have h429 := sum_indicator_psi n 429 (by decide)
  have h17 := sum_indicator_psi n 17 (by decide)
  have h22 := sum_indicator_psi n 22 (by decide)
  have h29 := sum_indicator_psi n 29 (by decide)
  have h35 := sum_indicator_psi n 35 (by decide)
  rw [Nat.div_one] at h1
  rw [← h1, ← h66, ← h67, ← h429, ← h17, ← h22, ← h29, ← h35]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  have hL : 0 ≤ Λ d := vonMangoldt_nonneg
  have hE := E3_lower (n / d)
  nlinarith

private theorem g_comb3_eq (n : ℕ) (hn : 1 ≤ n) :
    g (n : ℝ) + g ((n : ℝ) / 6) + g ((n : ℝ) / 10) + g ((n : ℝ) / 14) + g ((n : ℝ) / 15)
    - g ((n : ℝ) / 2) - g ((n : ℝ) / 3) - g ((n : ℝ) / 5) - g ((n : ℝ) / 7)
    - g ((n : ℝ) / 11) - g ((n : ℝ) / 13) - g ((n : ℝ) / 30) - g ((n : ℝ) / 42)
    - g ((n : ℝ) / 286) - g ((n : ℝ) / 10010) =
    (n : ℝ) * ((6686 * Real.log 2 + 4719 * Real.log 3 + 2005 * Real.log 5 +
      2863 * Real.log 7 + 2838 * Real.log 11 + 2418 * Real.log 13) / 30030) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hl6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hl10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hl14 : Real.log (14 : ℝ) = Real.log 2 + Real.log 7 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hl15 : Real.log (15 : ℝ) = Real.log 3 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hl30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hl42 : Real.log (42 : ℝ) = Real.log 2 + Real.log 3 + Real.log 7 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hl286 : Real.log (286 : ℝ) = Real.log 2 + Real.log 11 + Real.log 13 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hl10010 : Real.log (10010 : ℝ) = Real.log 2 + Real.log 5 + Real.log 7 + Real.log 11 + Real.log 13 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  unfold g
  rw [Real.log_div hn0 (by norm_num : (6 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (10 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (14 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (15 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (3 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (5 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (7 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (11 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (13 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (30 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (42 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (286 : ℝ) ≠ 0),
    Real.log_div hn0 (by norm_num : (10010 : ℝ) ≠ 0),
    hl6, hl10, hl14, hl15, hl30, hl42, hl286, hl10010]
  ring

private theorem A3_lt :
    (6686 * Real.log 2 + 4719 * Real.log 3 + 2005 * Real.log 5 +
      2863 * Real.log 7 + 2838 * Real.log 11 + 2418 * Real.log 13) / 30030 < 105309 / 100000 := by
  linarith [Real.log_two_lt_d9, log_three_lt, log_five_lt, log_seven_lt, log_eleven_lt, log_thirteen_lt]

private theorem S3_upper (n : ℕ) (hn : 1 ≤ n) :
    S3 n ≤ (105309 / 100000 : ℝ) * n + 15 * Real.log ((n : ℝ) + 2) + 5 := by
  have h1 := T_div_upper n 1 (by decide)
  have h6 := T_div_upper n 6 (by decide)
  have h10 := T_div_upper n 10 (by decide)
  have h14 := T_div_upper n 14 (by decide)
  have h15 := T_div_upper n 15 (by decide)
  have h2 := T_div_lower n 2 (by decide)
  have h3 := T_div_lower n 3 (by decide)
  have h5 := T_div_lower n 5 (by decide)
  have h7 := T_div_lower n 7 (by decide)
  have h11 := T_div_lower n 11 (by decide)
  have h13 := T_div_lower n 13 (by decide)
  have h30 := T_div_lower n 30 (by decide)
  have h42 := T_div_lower n 42 (by decide)
  have h286 := T_div_lower n 286 (by decide)
  have h10010 := T_div_lower n 10010 (by decide)
  simp only [Nat.div_one, Nat.cast_one, div_one] at h1
  have hg := g_comb3_eq n hn
  have hA := A3_lt
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold S3
  nlinarith

private theorem sqrt_div_le_mul (n d : ℕ) (r : ℝ) (hr : 0 < r) (hdr : 1 ≤ r ^ 2 * (d : ℝ)) :
    Real.sqrt ((n / d : ℕ) : ℝ) ≤ r * Real.sqrt n := by
  have hd_pos : (0 : ℝ) < d := by nlinarith [sq_pos_of_pos hr]
  have hle : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le
  calc Real.sqrt ((n / d : ℕ) : ℝ) ≤ Real.sqrt ((n : ℝ) / d) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt n / Real.sqrt d := Real.sqrt_div (Nat.cast_nonneg n) d
    _ ≤ r * Real.sqrt n := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hd_pos)]
      have hsq : 1 / r ≤ Real.sqrt d := by
        rw [Real.le_sqrt (by positivity) hd_pos.le]
        rw [div_pow, one_pow, div_le_iff₀ (sq_pos_of_pos hr)]
        linarith
      have hmul := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg n)
      have : r * Real.sqrt n * Real.sqrt d = r * (Real.sqrt d * Real.sqrt n) := by ring
      have h2 : r * (1 / r * Real.sqrt n) = Real.sqrt n := by field_simp
      nlinarith

private theorem div_nat_ge_sub_one (n d : ℕ) (hd : 1 ≤ d) :
    (n : ℝ) / d - 1 ≤ ((n / d : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hmod := Nat.div_add_mod n d
  have hlt := Nat.mod_lt n (by omega : 0 < d)
  have hnat : n < (n / d + 1) * d := by nlinarith
  have hcast : (n : ℝ) < ((n / d + 1 : ℕ) : ℝ) * d := by exact_mod_cast hnat
  push_cast at hcast
  rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
  linarith

theorem psi_nat_upper (n : ℕ) :
    Chebyshev.psi (n : ℝ) ≤ (10495 / 10000 : ℝ) * n + 95 * Real.sqrt n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Chebyshev.psi]
    · have h66 := ih (n / 66) (Nat.div_lt_self hn (by decide))
      have h429 := ih (n / 429) (Nat.div_lt_self hn (by decide))
      have h22 := ih (n / 22) (Nat.div_lt_self hn (by decide))
      have h35 := ih (n / 35) (Nat.div_lt_self hn (by decide))
      have hl67 := psi_nat_lower (n / 67)
      have hl17 := psi_nat_lower (n / 17)
      have hl29 := psi_nat_lower (n / 29)
      have hd66 : ((n / 66 : ℕ) : ℝ) ≤ (n : ℝ) / 66 := Nat.cast_div_le
      have hd429 : ((n / 429 : ℕ) : ℝ) ≤ (n : ℝ) / 429 := Nat.cast_div_le
      have hd22 : ((n / 22 : ℕ) : ℝ) ≤ (n : ℝ) / 22 := Nat.cast_div_le
      have hd35 : ((n / 35 : ℕ) : ℝ) ≤ (n : ℝ) / 35 := Nat.cast_div_le
      have hg67 := div_nat_ge_sub_one n 67 (by decide)
      have hg17 := div_nat_ge_sub_one n 17 (by decide)
      have hg29 := div_nat_ge_sub_one n 29 (by decide)
      have hs66 := sqrt_div_le_mul n 66 (13 / 100) (by norm_num) (by norm_num)
      have hs429 := sqrt_div_le_mul n 429 (5 / 100) (by norm_num) (by norm_num)
      have hs22 := sqrt_div_le_mul n 22 (22 / 100) (by norm_num) (by norm_num)
      have hs35 := sqrt_div_le_mul n 35 (17 / 100) (by norm_num) (by norm_num)
      have hs67 := sqrt_div_le_mul n 67 (13 / 100) (by norm_num) (by norm_num)
      have hs17 := sqrt_div_le_mul n 17 (25 / 100) (by norm_num) (by norm_num)
      have hs29 := sqrt_div_le_mul n 29 (19 / 100) (by norm_num) (by norm_num)
      have hlog := log_add_two_le_two_sqrt (x := (n : ℝ)) (by exact_mod_cast hn)
      have hSl := psi_comb_le_S3 n
      have hSu := S3_upper n hn
      have hsq_ge : (1 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]; exact_mod_cast hn
      nlinarith

theorem theta_upper {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.theta x ≤ (10495 / 10000 : ℝ) * x + 95 * Real.sqrt x := by
  calc Chebyshev.theta x ≤ Chebyshev.psi x := Chebyshev.theta_le_psi x
    _ = Chebyshev.psi (⌊x⌋₊ : ℝ) := Chebyshev.psi_eq_psi_coe_floor x
    _ ≤ (10495 / 10000 : ℝ) * (⌊x⌋₊ : ℝ) + 95 * Real.sqrt (⌊x⌋₊ : ℝ) := psi_nat_upper ⌊x⌋₊
    _ ≤ (10495 / 10000 : ℝ) * x + 95 * Real.sqrt x := by
      have hf : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
      have hsq : Real.sqrt (⌊x⌋₊ : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hf
      linarith

-- ============================================================
-- Part 5: Summation by parts -> explicit pi(x) bound for x >= 3000
-- ============================================================

private noncomputable def F_antideriv (t : ℝ) : ℝ :=
  t * ((Real.log t)⁻¹ ^ 2 + 2 * (Real.log t)⁻¹ ^ 3 + 6 * (Real.log t)⁻¹ ^ 4 +
    24 * (Real.log t)⁻¹ ^ 5 + 480 * (Real.log t)⁻¹ ^ 6)

private theorem hasDerivAt_F {t : ℝ} (ht : 3000 ≤ t) :
    HasDerivAt F_antideriv
      ((Real.log t)⁻¹ ^ 2 + (360 * Real.log t - 2880) * (Real.log t)⁻¹ ^ 7) t := by
  have ht_pos : 0 < t := by linarith
  have hl_gt : (8 : ℝ) < Real.log t :=
    lt_of_lt_of_le log_3000_gt (Real.log_le_log (by norm_num) ht)
  have hl_ne : Real.log t ≠ 0 := by linarith
  have hd_inv : HasDerivAt (fun s => (Real.log s)⁻¹) (-(t * (Real.log t) ^ 2)⁻¹) t :=
    ((Real.hasDerivAt_log ht_pos.ne').inv hl_ne).congr_deriv (by rw [div_eq_mul_inv, mul_inv, neg_mul])
  have hd_pow (k : ℕ) : HasDerivAt (fun s => (Real.log s)⁻¹ ^ k)
      ((k : ℝ) * (Real.log t)⁻¹ ^ (k - 1) * (-(t * (Real.log t) ^ 2)⁻¹)) t := by
    exact hd_inv.pow k
  have hd_sum : HasDerivAt
      (fun s => (Real.log s)⁻¹ ^ 2 + 2 * (Real.log s)⁻¹ ^ 3 + 6 * (Real.log s)⁻¹ ^ 4 +
        24 * (Real.log s)⁻¹ ^ 5 + 480 * (Real.log s)⁻¹ ^ 6)
      (((2 : ℝ) * (Real.log t)⁻¹ ^ 1 * (-(t * (Real.log t) ^ 2)⁻¹)) +
       2 * ((3 : ℝ) * (Real.log t)⁻¹ ^ 2 * (-(t * (Real.log t) ^ 2)⁻¹)) +
       6 * ((4 : ℝ) * (Real.log t)⁻¹ ^ 3 * (-(t * (Real.log t) ^ 2)⁻¹)) +
       24 * ((5 : ℝ) * (Real.log t)⁻¹ ^ 4 * (-(t * (Real.log t) ^ 2)⁻¹)) +
       480 * ((6 : ℝ) * (Real.log t)⁻¹ ^ 5 * (-(t * (Real.log t) ^ 2)⁻¹))) t := by
    exact ((((hd_pow 2).add ((hd_pow 3).const_mul 2)).add ((hd_pow 4).const_mul 6)).add
      ((hd_pow 5).const_mul 24)).add ((hd_pow 6).const_mul 480)
  have hd_mul := (hasDerivAt_id t).mul hd_sum
  exact hd_mul.congr_deriv (by
    dsimp only [id]
    have ht_ne : t ≠ 0 := ht_pos.ne'
    field_simp [ht_ne, hl_ne]
    ring)

theorem pi_real_upper {x : ℝ} (hx : 3000 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      (10495 / 10000 : ℝ) * x * ((Real.log x)⁻¹ + (Real.log x)⁻¹ ^ 2 + 2 * (Real.log x)⁻¹ ^ 3 +
        6 * (Real.log x)⁻¹ ^ 4 + 24 * (Real.log x)⁻¹ ^ 5 + 480 * (Real.log x)⁻¹ ^ 6) +
      (95 / Real.log x + 3) * Real.sqrt x + 3000 := by
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have h3000 : (2 : ℝ) ≤ 3000 := by norm_num
  have hpi_x := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2
  have hpi_a := Chebyshev.primeCounting_eq_theta_div_log_add_integral h3000
  have hint_2a : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2)) MeasureTheory.volume 2 3000 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h3000]
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq 3000
  have hint_ax : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2)) MeasureTheory.volume 3000 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set (Set.Icc_subset_Icc_left h3000)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_2a hint_ax
  have htheta_a_nonneg : 0 ≤ Chebyshev.theta 3000 / Real.log 3000 :=
    div_nonneg (Chebyshev.theta_nonneg 3000) (Real.log_nonneg (by norm_num))
  have hfl3000 : ⌊(3000 : ℝ)⌋₊ = 3000 := by norm_num
  rw [hfl3000] at hpi_a
  have hpi_3000 : (Nat.primeCounting 3000 : ℝ) ≤ 3000 := by
    have hc : Nat.primeCounting 3000 ≤ 3000 := by
      unfold Nat.primeCounting Nat.primeCounting'
      have : Nat.count Nat.Prime 3001 ≤ (Finset.Icc 1 3000).card := by
        rw [Nat.count_eq_card_filter_range]
        refine Finset.card_le_card fun p hp => ?_
        simp only [mem_filter, mem_range, mem_Icc] at hp ⊢
        exact ⟨hp.2.one_le, by omega⟩
      simpa using this
    exact_mod_cast hc
  let G : ℝ → ℝ := fun t => (10495 / 10000 : ℝ) * F_antideriv t + (3 / 2 : ℝ) * (2 * Real.sqrt t)
  let g' : ℝ → ℝ := fun t =>
    (10495 / 10000 : ℝ) * ((Real.log t)⁻¹ ^ 2 + (360 * Real.log t - 2880) * (Real.log t)⁻¹ ^ 7) +
      (3 / 2 : ℝ) * (Real.sqrt t)⁻¹
  have hderivG : ∀ t ∈ Set.uIcc 3000 x, HasDerivAt G (g' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    exact ((hasDerivAt_F ht.1).const_mul (10495 / 10000 : ℝ)).add ((hasDerivAt_two_sqrt ht_pos).const_mul (3 / 2 : ℝ))
  have hcont_g' : ContinuousOn g' (Set.uIcc 3000 x) := by
    rw [Set.uIcc_of_le hx]
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hl_gt : (8 : ℝ) < Real.log t :=
      lt_of_lt_of_le log_3000_gt (Real.log_le_log (by norm_num) ht.1)
    have hl_ne : Real.log t ≠ 0 := by linarith
    have hsq_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    have hc_log : ContinuousAt Real.log t := Real.continuousAt_log ht_pos.ne'
    have hc_inv : ContinuousAt (fun s => (Real.log s)⁻¹) t := hc_log.inv₀ hl_ne
    exact ((((hc_inv.pow 2).add (((continuousAt_const.mul hc_log).sub continuousAt_const).mul
      (hc_inv.pow 7))).const_mul (10495 / 10000 : ℝ)).add
      ((Real.continuous_sqrt.continuousAt.inv₀ hsq_ne).const_mul (3 / 2 : ℝ))).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivG (hcont_g'.intervalIntegrable)
  have hmono_int : ∫ t in (3000 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
      ∫ t in (3000 : ℝ)..x, g' t := by
    apply intervalIntegral.integral_mono_on hx hint_ax (hcont_g'.intervalIntegrable)
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hl_gt : (8 : ℝ) < Real.log t :=
      lt_of_lt_of_le log_3000_gt (Real.log_le_log (by norm_num) ht.1)
    have hl_pos : 0 < Real.log t := by linarith
    have hth := theta_upper ht_pos.le
    have hdiv : Chebyshev.theta t / (t * Real.log t ^ 2) ≤
        (10495 / 10000 : ℝ) * (Real.log t)⁻¹ ^ 2 + 95 / (Real.sqrt t * Real.log t ^ 2) := by
      have h1 : Chebyshev.theta t / (t * Real.log t ^ 2) ≤
          ((10495 / 10000 : ℝ) * t + 95 * Real.sqrt t) / (t * Real.log t ^ 2) :=
        div_le_div_of_nonneg_right hth (by positivity)
      have h2 : ((10495 / 10000 : ℝ) * t + 95 * Real.sqrt t) / (t * Real.log t ^ 2) =
          (10495 / 10000 : ℝ) * (Real.log t)⁻¹ ^ 2 + 95 / (Real.sqrt t * Real.log t ^ 2) := by
        have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
        have hsq_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
        field_simp
        nlinarith
      linarith
    have h360 : 0 ≤ (360 * Real.log t - 2880) * (Real.log t)⁻¹ ^ 7 :=
      mul_nonneg (by linarith) (by positivity)
    have h95 : 95 / (Real.sqrt t * Real.log t ^ 2) ≤ (3 / 2 : ℝ) * (Real.sqrt t)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have : (3 / 2 : ℝ) * (Real.sqrt t)⁻¹ * (Real.sqrt t * Real.log t ^ 2) = (3 / 2 : ℝ) * Real.log t ^ 2 := by
        have hsq_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
        field_simp
      rw [this]
      nlinarith
    dsimp [g']
    linarith
  have hG3000_nonneg : 0 ≤ G 3000 := by
    dsimp [G, F_antideriv]
    have hl_pos : 0 < Real.log 3000 := by linarith [log_3000_gt]
    positivity
  have hth_x := theta_upper (by linarith : (0 : ℝ) ≤ x)
  have hlx_pos : 0 < Real.log x := lt_of_lt_of_le (by linarith [log_3000_gt]) (Real.log_le_log (by norm_num) hx)
  have hth_div : Chebyshev.theta x / Real.log x ≤
      (10495 / 10000 : ℝ) * x * (Real.log x)⁻¹ + 95 / Real.log x * Real.sqrt x := by
    have := div_le_div_of_nonneg_right hth_x hlx_pos.le
    calc Chebyshev.theta x / Real.log x ≤ ((10495 / 10000 : ℝ) * x + 95 * Real.sqrt x) / Real.log x := this
      _ = (10495 / 10000 : ℝ) * x * (Real.log x)⁻¹ + 95 / Real.log x * Real.sqrt x := by ring
  have hint_2a_le : ∫ t in (2 : ℝ)..3000, Chebyshev.theta t / (t * Real.log t ^ 2) ≤ 3000 := by
    linarith [hpi_a, htheta_a_nonneg, hpi_3000]
  have hint_ax_le : ∫ t in (3000 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) ≤ G x := by
    linarith [hmono_int, hFTC, hG3000_nonneg]
  have hGx : G x = (10495 / 10000 : ℝ) * (x * ((Real.log x)⁻¹ ^ 2 + 2 * (Real.log x)⁻¹ ^ 3 +
      6 * (Real.log x)⁻¹ ^ 4 + 24 * (Real.log x)⁻¹ ^ 5 + 480 * (Real.log x)⁻¹ ^ 6)) + 3 * Real.sqrt x := by
    dsimp [G, F_antideriv]; ring
  have hdist :
      (10495 / 10000 : ℝ) * x * (Real.log x)⁻¹ +
        (10495 / 10000 : ℝ) * (x * ((Real.log x)⁻¹ ^ 2 + 2 * (Real.log x)⁻¹ ^ 3 +
          6 * (Real.log x)⁻¹ ^ 4 + 24 * (Real.log x)⁻¹ ^ 5 + 480 * (Real.log x)⁻¹ ^ 6)) +
        (95 / Real.log x * Real.sqrt x + 3 * Real.sqrt x) =
      (10495 / 10000 : ℝ) * x * ((Real.log x)⁻¹ + (Real.log x)⁻¹ ^ 2 + 2 * (Real.log x)⁻¹ ^ 3 +
        6 * (Real.log x)⁻¹ ^ 4 + 24 * (Real.log x)⁻¹ ^ 5 + 480 * (Real.log x)⁻¹ ^ 6) +
      (95 / Real.log x + 3) * Real.sqrt x := by ring
  linarith [hpi_x, hsplit, hint_2a_le, hint_ax_le, hGx, hth_div, hdist]

-- ============================================================
-- Part 6: Pure-Nat computable upper bound chebUB (10-bit log + AM-GM sqrt)
-- ============================================================

def logLowerNat (x : ℕ) : ℕ :=
  let m := Nat.log2 x
  let r := Nat.shiftRight x (m - 10)
  69314 * m + (200000 * (r - 1024)) / (r + 1024)

def ceilDiv (a b : ℕ) : ℕ := (a + (b - 1)) / b

def sqrtUpperNat (x : ℕ) : ℕ :=
  let s := 2 ^ (Nat.log2 x / 2)
  (s + x / s + 1) / 2 + 1

def chebUB (x : ℕ) : ℕ :=
  if Nat.blt x 3000 then x else
  let L := logLowerNat x
  let S : ℕ := 100000
  let L2 := L * L
  let L3 := L2 * L
  let L4 := L3 * L
  let L5 := L4 * L
  let L6 := L5 * L
  let S2 := S * S
  let S3 := S2 * S
  let S4 := S3 * S
  let S5 := S4 * S
  let S6 := S5 * S
  let t1 := ceilDiv (10495 * S * x) (10000 * L)
  let t2 := ceilDiv (10495 * S2 * x) (10000 * L2)
  let t3 := ceilDiv (20990 * S3 * x) (10000 * L3)
  let t4 := ceilDiv (62970 * S4 * x) (10000 * L4)
  let t5 := ceilDiv (251880 * S5 * x) (10000 * L5)
  let t6 := ceilDiv (5037600 * S6 * x) (10000 * L6)
  let sq := sqrtUpperNat x
  let ts := ceilDiv (95 * S * sq) L + 3 * sq
  t1 + t2 + t3 + t4 + t5 + t6 + ts + 3000

private theorem logLowerNat_spec {x : ℕ} (hx : 3000 ≤ x) :
    (0 : ℝ) < (logLowerNat x : ℝ) / 100000 ∧ (logLowerNat x : ℝ) / 100000 ≤ Real.log x := by
  set m := Nat.log2 x with hm_def
  have hm11 : 11 ≤ m := by
    have h1 : 2 ^ 11 ≤ x := by omega
    exact (Nat.le_log2 (by omega)).mpr h1
  set r := Nat.shiftRight x (m - 10) with hr_def
  have hpow_le : 2 ^ m ≤ x := (Nat.le_log2 (by omega)).mp le_rfl
  have hr_eq : r = x / 2 ^ (m - 10) := Nat.shiftRight_eq_div_pow x (m - 10)
  have hr_lo : 1024 ≤ r := by
    rw [hr_eq, Nat.le_div_iff_mul_le (by positivity)]
    have : 1024 * 2 ^ (m - 10) = 2 ^ m := by
      rw [show (1024 : ℕ) = 2 ^ 10 by decide, ← pow_add, show 10 + (m - 10) = m by omega]
    omega
  have hr_mul : r * 2 ^ (m - 10) ≤ x := by
    rw [hr_eq]; exact Nat.div_mul_le_self x _
  have hpos : 0 < logLowerNat x := by
    unfold logLowerNat; dsimp only; rw [← hm_def]
    exact Nat.add_pos_left (by omega) _
  constructor
  · exact div_pos (by exact_mod_cast hpos) (by norm_num)
  · have hx_ge : (2 : ℝ) ^ m * (1 + ((r - 1024 : ℕ) : ℝ) / 1024) ≤ (x : ℝ) := by
      have h1 : (r : ℝ) * (2 : ℝ) ^ (m - 10) ≤ (x : ℝ) := by exact_mod_cast hr_mul
      have h2 : (2 : ℝ) ^ m = (1024 : ℝ) * (2 : ℝ) ^ (m - 10) := by
        rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, ← pow_add, show 10 + (m - 10) = m by omega]
      have h3 : ((r - 1024 : ℕ) : ℝ) = (r : ℝ) - 1024 := Nat.cast_sub hr_lo
      rw [h2, h3]
      nlinarith
    have hpos_u : (0 : ℝ) ≤ ((r - 1024 : ℕ) : ℝ) / 1024 :=
      div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
    have hpos_1u : (0 : ℝ) < 1 + ((r - 1024 : ℕ) : ℝ) / 1024 := by linarith
    have hlog_ge : Real.log ((2 : ℝ) ^ m * (1 + ((r - 1024 : ℕ) : ℝ) / 1024)) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (mul_pos hpos_pow hpos_1u) hx_ge
    rw [Real.log_mul hpos_pow.ne' hpos_1u.ne', Real.log_pow] at hlog_ge
    have hu : 2 * (((r - 1024 : ℕ) : ℝ) / 1024) / (2 + ((r - 1024 : ℕ) : ℝ) / 1024) ≤
        Real.log (1 + ((r - 1024 : ℕ) : ℝ) / 1024) :=
      two_mul_div_le_log_one_add hpos_u
    have hfrac : 2 * (((r - 1024 : ℕ) : ℝ) / 1024) / (2 + ((r - 1024 : ℕ) : ℝ) / 1024) =
        (2 * ((r - 1024 : ℕ) : ℝ)) / ((r : ℝ) + 1024) := by
      have h3 : ((r - 1024 : ℕ) : ℝ) = (r : ℝ) - 1024 := Nat.cast_sub hr_lo
      have hrp : (0 : ℝ) < (r : ℝ) + 1024 := by linarith [Nat.cast_nonneg (α := ℝ) r]
      have hd1 : (2 : ℝ) + ((r - 1024 : ℕ) : ℝ) / 1024 ≠ 0 := by linarith
      rw [div_eq_div_iff hd1 hrp.ne', h3]
      ring
    rw [hfrac] at hu
    have hdiv_le : ((200000 * (r - 1024) / (r + 1024) : ℕ) : ℝ) / 100000 ≤
        (2 * ((r - 1024 : ℕ) : ℝ)) / ((r : ℝ) + 1024) := by
      have h1 : ((200000 * (r - 1024) / (r + 1024) : ℕ) : ℝ) ≤
          ((200000 * (r - 1024) : ℕ) : ℝ) / ((r + 1024 : ℕ) : ℝ) := Nat.cast_div_le
      push_cast at h1
      have h2 : (200000 * ((r - 1024 : ℕ) : ℝ) / ((r : ℝ) + 1024)) / 100000 =
          2 * ((r - 1024 : ℕ) : ℝ) / ((r : ℝ) + 1024) := by ring
      linarith
    have hm_log : ((69314 * m : ℕ) : ℝ) / 100000 ≤ (m : ℝ) * Real.log 2 := by
      push_cast
      have := log_two_gt
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hlogLower_eq : (logLowerNat x : ℝ) / 100000 =
        ((69314 * m : ℕ) : ℝ) / 100000 + ((200000 * (r - 1024) / (r + 1024) : ℕ) : ℝ) / 100000 := by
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
  by_cases hx : x < 3000
  · rw [Nat.blt_eq.mpr hx, if_pos rfl]
    unfold Nat.primeCounting Nat.primeCounting'
    have : Nat.count Nat.Prime (x + 1) ≤ (Finset.Icc 1 x).card := by
      rw [Nat.count_eq_card_filter_range]
      refine Finset.card_le_card fun p hp => ?_
      simp only [mem_filter, mem_range, mem_Icc] at hp ⊢
      exact ⟨hp.2.one_le, by omega⟩
    simpa using this
  · rw [Bool.eq_false_iff.mpr (fun h => hx (Nat.blt_eq.mp h)), if_neg (by decide)]
    have hx3000 : (3000 : ℝ) ≤ x := by exact_mod_cast (show 3000 ≤ x by omega)
    have hpi := pi_real_upper hx3000
    rw [Nat.floor_natCast] at hpi
    obtain ⟨hL_pos, hL_le⟩ := logLowerNat_spec (show 3000 ≤ x by omega)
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
    have hp6 : (Real.log x)⁻¹ ^ 6 ≤ ((100000 : ℝ) / L) ^ 6 := pow_le_pow_left₀ hinv_nonneg hinv 6
    have hsq_le : Real.sqrt x ≤ (sqrtUpperNat x : ℝ) := sqrt_le_sqrtUpperNat x
    have h1 : (10495 / 10000 : ℝ) * x * ((100000 : ℝ) / L) ≤ (ceilDiv (10495 * 100000 * x) (10000 * L) : ℝ) := by
      have := div_le_ceilDiv (a := 10495 * 100000 * x) (b := 10000 * L) (by positivity)
      push_cast at this; linarith [show (10495 / 10000 : ℝ) * x * ((100000 : ℝ) / L) = (10495 * 100000 * (x : ℝ)) / (10000 * (L : ℝ)) by ring]
    have h2 : (10495 / 10000 : ℝ) * x * ((100000 : ℝ) / L) ^ 2 ≤
        (ceilDiv (10495 * (100000 * 100000) * x) (10000 * (L * L)) : ℝ) := by
      have := div_le_ceilDiv (a := 10495 * (100000 * 100000) * x) (b := 10000 * (L * L)) (by positivity)
      push_cast at this; linarith [show (10495 / 10000 : ℝ) * x * ((100000 : ℝ) / L) ^ 2 = (10495 * (100000 * 100000) * (x : ℝ)) / (10000 * ((L : ℝ) * L)) by ring]
    have h3 : (10495 / 10000 : ℝ) * x * (2 * ((100000 : ℝ) / L) ^ 3) ≤
        (ceilDiv (20990 * (100000 * 100000 * 100000) * x) (10000 * (L * L * L)) : ℝ) := by
      have := div_le_ceilDiv (a := 20990 * (100000 * 100000 * 100000) * x) (b := 10000 * (L * L * L)) (by positivity)
      push_cast at this; linarith [show (10495 / 10000 : ℝ) * x * (2 * ((100000 : ℝ) / L) ^ 3) = (20990 * (100000 * 100000 * 100000) * (x : ℝ)) / (10000 * ((L : ℝ) * L * L)) by ring]
    have h4 : (10495 / 10000 : ℝ) * x * (6 * ((100000 : ℝ) / L) ^ 4) ≤
        (ceilDiv (62970 * (100000 * 100000 * 100000 * 100000) * x) (10000 * (L * L * L * L)) : ℝ) := by
      have := div_le_ceilDiv (a := 62970 * (100000 * 100000 * 100000 * 100000) * x) (b := 10000 * (L * L * L * L)) (by positivity)
      push_cast at this; linarith [show (10495 / 10000 : ℝ) * x * (6 * ((100000 : ℝ) / L) ^ 4) = (62970 * (100000 * 100000 * 100000 * 100000) * (x : ℝ)) / (10000 * ((L : ℝ) * L * L * L)) by ring]
    have h5 : (10495 / 10000 : ℝ) * x * (24 * ((100000 : ℝ) / L) ^ 5) ≤
        (ceilDiv (251880 * (100000 * 100000 * 100000 * 100000 * 100000) * x) (10000 * (L * L * L * L * L)) : ℝ) := by
      have := div_le_ceilDiv (a := 251880 * (100000 * 100000 * 100000 * 100000 * 100000) * x) (b := 10000 * (L * L * L * L * L)) (by positivity)
      push_cast at this; linarith [show (10495 / 10000 : ℝ) * x * (24 * ((100000 : ℝ) / L) ^ 5) = (251880 * (100000 * 100000 * 100000 * 100000 * 100000) * (x : ℝ)) / (10000 * ((L : ℝ) * L * L * L * L)) by ring]
    have h6 : (10495 / 10000 : ℝ) * x * (480 * ((100000 : ℝ) / L) ^ 6) ≤
        (ceilDiv (5037600 * (100000 * 100000 * 100000 * 100000 * 100000 * 100000) * x) (10000 * (L * L * L * L * L * L)) : ℝ) := by
      have := div_le_ceilDiv (a := 5037600 * (100000 * 100000 * 100000 * 100000 * 100000 * 100000) * x) (b := 10000 * (L * L * L * L * L * L)) (by positivity)
      push_cast at this; linarith [show (10495 / 10000 : ℝ) * x * (480 * ((100000 : ℝ) / L) ^ 6) = (5037600 * (100000 * 100000 * 100000 * 100000 * 100000 * 100000) * (x : ℝ)) / (10000 * ((L : ℝ) * L * L * L * L * L)) by ring]
    have h7 : (95 / Real.log x) * Real.sqrt x ≤ (ceilDiv (95 * 100000 * sqrtUpperNat x) L : ℝ) := by
      have ha : 95 / Real.log x ≤ 95 * ((100000 : ℝ) / L) := by
        rw [div_eq_mul_inv]; linarith
      have hb : (95 / Real.log x) * Real.sqrt x ≤ (95 * ((100000 : ℝ) / L)) * (sqrtUpperNat x : ℝ) :=
        mul_le_mul ha hsq_le (Real.sqrt_nonneg x) (by positivity)
      have hc := div_le_ceilDiv (a := 95 * 100000 * sqrtUpperNat x) (b := L) hL_nat_pos
      push_cast at hc
      linarith [show (95 * ((100000 : ℝ) / L)) * (sqrtUpperNat x : ℝ) = (95 * 100000 * (sqrtUpperNat x : ℝ)) / (L : ℝ) by ring]
    have hfin : (Nat.primeCounting x : ℝ) ≤
        ((ceilDiv (10495 * 100000 * x) (10000 * L) +
          ceilDiv (10495 * (100000 * 100000) * x) (10000 * (L * L)) +
          ceilDiv (20990 * (100000 * 100000 * 100000) * x) (10000 * (L * L * L)) +
          ceilDiv (62970 * (100000 * 100000 * 100000 * 100000) * x) (10000 * (L * L * L * L)) +
          ceilDiv (251880 * (100000 * 100000 * 100000 * 100000 * 100000) * x) (10000 * (L * L * L * L * L)) +
          ceilDiv (5037600 * (100000 * 100000 * 100000 * 100000 * 100000 * 100000) * x) (10000 * (L * L * L * L * L * L)) +
          (ceilDiv (95 * 100000 * sqrtUpperNat x) L + 3 * sqrtUpperNat x) + 3000 : ℕ) : ℝ) := by
      push_cast
      have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      nlinarith
    exact_mod_cast hfin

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

def forceNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  Bool.rec (k n) (k n) (Nat.beq n 0)

theorem forceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := by
  unfold forceNat; cases Nat.beq n 0 <;> rfl

noncomputable def primesBig (y : ℕ) : List ℕ :=
  H2TargetOrd.primes 31109 ++ H2Primes.primesE 32768 257 31110 (y + 1) 15

theorem primesBig_ok {y : ℕ} (ha : 31110 ≤ y + 1) (hb : y ≤ 65535) : PrimeList y (primesBig y) := by
  have h1 : PrimeList 31109 (H2TargetOrd.primes 31109) := H2TargetOrd.primes_ok (by decide) (by decide)
  have h1' : (H2TargetOrd.primes 31109).Nodup ∧ ∀ p, p ∈ H2TargetOrd.primes 31109 ↔ p.Prime ∧ 2 ≤ p ∧ p < 31110 := by
    refine ⟨h1.nodup, fun p => ?_⟩
    rw [h1.mem]
    constructor
    · intro h; exact ⟨h.1, h.1.two_le, by omega⟩
    · intro h; exact ⟨h.1, by omega⟩
  have h2 := H2Primes.primesE_spec (S := 32768) (k := 257) (a := 31110) (b := y + 1) (d := 15)
    (by decide) (by decide) (by omega) (by omega) (by omega)
  exact H2Primes.toPrimeList (H2Primes.range_append h1' h2 (by decide) ha)

noncomputable def primesBigS (S k y d : ℕ) : List ℕ :=
  H2TargetOrd.primes 31109 ++ H2Primes.primesE S k 31110 (y + 1) d

theorem primesBigS_ok {S k y d : ℕ} (hk : 3 ≤ k) (hka : k ≤ 31110) (ha : 31110 ≤ y + 1)
    (hb : y + 1 ≤ k ^ 2) (hS : (y + 1) / 2 ≤ S) (hd : (y + 1) / 2 - 15555 ≤ 2 ^ d) :
    PrimeList y (primesBigS S k y d) := by
  have h1 : PrimeList 31109 (H2TargetOrd.primes 31109) := H2TargetOrd.primes_ok (by decide) (by decide)
  have h1' : (H2TargetOrd.primes 31109).Nodup ∧ ∀ p, p ∈ H2TargetOrd.primes 31109 ↔ p.Prime ∧ 2 ≤ p ∧ p < 31110 := by
    refine ⟨h1.nodup, fun p => ?_⟩
    rw [h1.mem]
    constructor
    · intro h; exact ⟨h.1, h.1.two_le, by omega⟩
    · intro h; exact ⟨h.1, by omega⟩
  have h2 := H2Primes.primesE_spec (S := S) (k := k) (a := 31110) (b := y + 1) (d := d)
    hk hka hb hS hd
  exact H2Primes.toPrimeList (H2Primes.range_append h1' h2 (by decide) ha)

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
        (forceNat (Nat.add acc (lookupTreeFast g mask S1 T bit0 (Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) 1))) ih)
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
        (forceNat (acc + lookupTreeFast g (2 ^ g - 1) (2 ^ d - 1) (buildTree d g lim h PLy) (2 ^ (d + h - 1)) ((x / p + 1) / 2 - 1))
          (evalP2Sum g (2 ^ g - 1) (2 ^ d - 1) (2 ^ (d + h - 1)) (buildTree d g lim h PLy) x K t))
        (Nat.blt p K) = _
      by_cases hpK : p < K
      · rw [Nat.blt_eq.mpr hpK]
        change forceNat _ (evalP2Sum g (2 ^ g - 1) (2 ^ d - 1) (2 ^ (d + h - 1)) (buildTree d g lim h PLy) x K t) = _
        rw [forceNat_eq]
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

theorem checkP2_append (g mask S1 bit0 : ℕ) (T : FcTree) (PLK : List ℕ)
    (l1 l2 : List (ℕ × ℕ × ℕ × ℕ)) :
    checkP2 g mask S1 bit0 T PLK (l1 ++ l2) =
      (checkP2 g mask S1 bit0 T PLK l1 && checkP2 g mask S1 bit0 T PLK l2) := by
  induction l1 with
  | nil => simp [checkP2]
  | cons hd rest ih =>
    obtain ⟨x, K, nP2, p2fc⟩ := hd
    simp [checkP2, ih, Bool.and_assoc]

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

-- Hybrid EasyI: zero-tree leaf0 (d0=13, 16384 cutoff) + FcTree fallback + outer forceNat + deferred idx*cnt!
noncomputable def evalEasyITree (g mask S1 hiBit : ℕ) (T : FcTree) (w r : ℕ) : List ℕ → ℕ → ℕ → ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ × ℕ) (fun cnt acc => (cnt, acc))
    (fun p _ ih cnt acc =>
      let z := Nat.div w p
      Bool.rec (motive := fun _ => ℕ × ℕ)
        (ih (Nat.add cnt 1) (Nat.add acc (lookupTreeFast g mask S1 T hiBit (Nat.sub (Nat.div (Nat.add z 1) 2) 1))))
        (cnt, acc)
        (Nat.blt z r))

noncomputable def evalEasyILeaf0 (P0 w r : ℕ) : List ℕ → ℕ → ℕ → ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ × ℕ) (fun cnt acc => (cnt, acc))
    (fun p _ ih cnt acc =>
      let z := Nat.div w p
      Bool.rec (motive := fun _ => ℕ × ℕ)
        (ih (Nat.add cnt 1) (Nat.add acc (atFieldM P0 14 16383 (Nat.sub (Nat.div (Nat.add z 1) 2) 1))))
        (cnt, acc)
        (Nat.blt z r))

noncomputable def evalEasyI (g mask S1 hiBit : ℕ) (T : FcTree) (P0 x : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
    (fun r t ih rem idx acc =>
      let rem1 := Nat.sub rem 1
      let w := Nat.div x r
      let res : ℕ × ℕ := Bool.rec (motive := fun _ => ℕ × ℕ)
        (evalEasyITree g mask S1 hiBit T w r t 0 0)
        (evalEasyILeaf0 P0 w r t 0 0)
        (Nat.blt (Nat.div w r) 16384)
      let cnt := res.1
      let acc' := Nat.add acc (Nat.add (Nat.sub res.2 (Nat.mul idx cnt)) (Nat.sub rem1 cnt))
      forceNat acc' (ih rem1 (Nat.add idx 1)))

set_option maxHeartbeats 1200000 in
theorem evalEasyI_spec {y Re d g lim h : ℕ} {PLe Sps : List ℕ}
    (hRe3 : 3 ≤ Re) (hd1 : 1 ≤ d) (hd : d < g) (hPLe : PrimeList (Re - 1) PLe)
    (hyRe : y < Re * Re)
    (hSps_sort : Sps.Pairwise (· < ·))
    (hSps_mem : ∀ p, p ∈ Sps ↔ p.Prime ∧ Re ≤ p ∧ p ≤ y)
    {x : ℕ} (hx_lo : y * y ≤ x) (hx_hi : x < Re ^ 4)
    (hpow : (x / (Re * Re) + 1) / 2 ≤ 2 ^ h * 2 ^ d)
    (hlim : (x / (Re * Re) + 1) / 2 ≤ lim * 2 ^ d) :
    ((evalEasyI g (2 ^ g - 1) (2 ^ d - 1) (2 ^ (d + h - 1)) (buildTree d g lim h PLe)
        (H2PackedRank.packed 0 13 14 PLe) x Sps Sps.length 0 0 : ℕ) : ℤ) =
      - ∑ r ∈ (Icc Re y).filter Nat.Prime, H2Lmo.Inner r (y + 1) y x := by
  set T := buildTree d g lim h PLe
  set P0 := H2PackedRank.packed 0 13 14 PLe
  have hgen : ∀ (l : List ℕ) (rem idx acc : ℕ),
      rem = l.length →
      l.Pairwise (· < ·) →
      (∀ p ∈ l, p.Prime ∧ Re ≤ p ∧ p ≤ y) →
      (∀ r ∈ l, Nat.primeCounting (r - 1) = Nat.primeCounting (Re - 1) + idx + (l.filter (· < r)).length) →
      (∀ r ∈ l, ∀ p, r < p → p ≤ y → p.Prime → p ∈ l) →
      evalEasyI g (2 ^ g - 1) (2 ^ d - 1) (2 ^ (d + h - 1)) T P0 x l rem idx acc =
        acc + (l.map (fun r => ∑ p ∈ (Ioc r y).filter Nat.Prime, Φ (x / (p * r)) r)).sum := by
    intro l
    induction l with
    | nil => intro _ _ acc _ _ _ _ _; simp [evalEasyI]
    | cons r t ih =>
      intro rem idx acc hrem hs hm hcnt hcomp
      obtain ⟨hrt, hts⟩ := List.pairwise_cons.mp hs
      obtain ⟨hr, hRe_r, hry⟩ := hm r (by simp)
      have hrem1 : rem - 1 = t.length := by simp [hrem]
      have hidx_r : Nat.primeCounting (r - 1) = Nat.primeCounting (Re - 1) + idx := by
        have h0 := hcnt r (by simp)
        have hnil : (r :: t).filter (· < r) = [] := by
          rw [List.filter_eq_nil_iff]
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hqt
          · simp
          · have := hrt q hqt; simp; omega
        rw [hnil] at h0; simpa using h0
      have htree_fn : ∀ p, p.Prime → r < p → p ≤ y → r ≤ x / (p * r) →
          lookupTreeFast g (2 ^ g - 1) (2 ^ d - 1) T (2 ^ (d + h - 1)) ((x / (p * r) + 1) / 2 - 1) =
            Φ (x / (p * r)) r + idx := by
        intro p hp hrp hpy hge
        set z := x / (p * r)
        have hz1 : 1 ≤ z := (Nat.le_div_iff_mul_le (Nat.mul_pos hp.pos hr.pos)).mpr (by nlinarith)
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
          Nat.div_le_div_right (Nat.add_le_add_right
            (Nat.div_le_div_left (Nat.mul_le_mul (by omega : Re ≤ p) hRe_r) (Nat.mul_pos (by omega) (by omega))) 1)
        have hlu := lookupTreeFast_eq hRe3 hd1 hd hPLe (lim := lim) (h := h)
          (u := (z + 1) / 2 - 1) (by omega) (by omega)
        rw [Nat.sub_add_cancel ht_pos] at hlu
        dsimp only [T]
        rw [hlu]
        omega
      have hleaf0_fn : (x / r) / r < 16384 → ∀ p, p.Prime → r < p → p ≤ y → r ≤ x / (p * r) →
          atFieldM P0 14 16383 ((x / (p * r) + 1) / 2 - 1) = Φ (x / (p * r)) r + idx := by
        intro hwr p hp hrp hpy hge
        have hte := htree_fn p hp hrp hpy hge
        set z := x / (p * r)
        have hz_le : z ≤ (x / r) / r := by
          have hz_eq : z = (x / r) / p := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
          rw [hz_eq]
          exact Nat.div_le_div_left (by omega : r ≤ p) hr.pos
        have hz1 : 1 ≤ z := (Nat.le_div_iff_mul_le (Nat.mul_pos hp.pos hr.pos)).mpr (by nlinarith)
        have hu_lt : (z + 1) / 2 - 1 < 2 ^ 13 := by omega
        have hcp := H2PackedRank.count_prefix (A := 0) (d := 13) (g := 14) (k := Re) (PL := PLe)
          hRe3 (by decide) hPLe hu_lt
        have hfc0 : Fc Re 0 = 0 := by simp [Fc]
        have haf : atFieldM P0 14 16383 ((z + 1) / 2 - 1) = Fc Re ((z + 1) / 2) := by
          dsimp only [P0]
          rw [show (16383 : ℕ) = 2 ^ 14 - 1 by decide, atFieldM_eq]
          rw [hfc0, Nat.zero_add, Nat.zero_add, Nat.sub_add_cancel (by omega : 1 ≤ (z + 1) / 2)] at hcp
          exact hcp.symm
        have hlu := lookupTreeFast_eq hRe3 hd1 hd hPLe (lim := lim) (h := h)
          (u := (z + 1) / 2 - 1)
          (by
            have ht_le : (z + 1) / 2 ≤ (x / (Re * Re) + 1) / 2 :=
              Nat.div_le_div_right (Nat.add_le_add_right
                (Nat.div_le_div_left (Nat.mul_le_mul (by omega : Re ≤ p) hRe_r) (Nat.mul_pos (by omega) (by omega))) 1)
            omega)
          (by
            have ht_le : (z + 1) / 2 ≤ (x / (Re * Re) + 1) / 2 :=
              Nat.div_le_div_right (Nat.add_le_add_right
                (Nat.div_le_div_left (Nat.mul_le_mul (by omega : Re ≤ p) hRe_r) (Nat.mul_pos (by omega) (by omega))) 1)
            omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ (z + 1) / 2)] at hlu
        dsimp only [T] at hte
        rw [haf, ← hlu]; exact hte
      have hpair_eq : ∀ (f : ℕ → ℕ),
          (∀ p, p.Prime → r < p → p ≤ y → r ≤ x / (p * r) → f ((x / (p * r) + 1) / 2 - 1) = Φ (x / (p * r)) r + idx) →
          ∀ (l' : List ℕ) (c a : ℕ), l'.Pairwise (· < ·) →
            (∀ p ∈ l', p.Prime ∧ r < p ∧ p ≤ y) →
            let G := fun (l0 : List ℕ) (c0 a0 : ℕ) =>
              List.rec (motive := fun _ => ℕ → ℕ → ℕ × ℕ) (fun cnt acc => (cnt, acc))
                (fun p _ ih cnt acc =>
                  let z := Nat.div (x / r) p
                  Bool.rec (motive := fun _ => ℕ × ℕ)
                    (ih (Nat.add cnt 1) (Nat.add acc (f (Nat.sub (Nat.div (Nat.add z 1) 2) 1))))
                    (cnt, acc)
                    (Nat.blt z r)) l0 c0 a0
            (G l' c a).1 ≤ c + l'.length ∧
            ((G l' c a).2 - a) - idx * ((G l' c a).1 - c) + (l'.length - ((G l' c a).1 - c)) =
              (l'.map (fun p => Φ (x / (p * r)) r)).sum ∧
            a + idx * ((G l' c a).1 - c) ≤ (G l' c a).2 := by
        intro f hf l'
        set G := fun (l0 : List ℕ) (c0 a0 : ℕ) =>
          List.rec (motive := fun _ => ℕ → ℕ → ℕ × ℕ) (fun cnt acc => (cnt, acc))
            (fun p _ ih cnt acc =>
              let z := Nat.div (x / r) p
              Bool.rec (motive := fun _ => ℕ × ℕ)
                (ih (Nat.add cnt 1) (Nat.add acc (f (Nat.sub (Nat.div (Nat.add z 1) 2) 1))))
                (cnt, acc)
                (Nat.blt z r)) l0 c0 a0
        have hG_mono : ∀ (l0 : List ℕ) (c0 a0 : ℕ), c0 ≤ (G l0 c0 a0).1 := by
          intro l0; induction l0 with
          | nil => intro c0 _; exact le_rfl
          | cons q qs ihq =>
            intro c0 a0
            change c0 ≤ (Bool.rec (motive := fun _ => ℕ × ℕ)
              (G qs (c0 + 1) (a0 + f (((x / r) / q + 1) / 2 - 1))) (c0, a0) (Nat.blt ((x / r) / q) r)).1
            cases Nat.blt ((x / r) / q) r
            · exact le_trans (Nat.le_succ c0) (ihq _ _)
            · exact le_rfl
        induction l' with
        | nil => intro c a _ _; simp [G]
        | cons p ps ihp =>
          intro c a hps hpl
          obtain ⟨hp_lt, hps_sort⟩ := List.pairwise_cons.mp hps
          obtain ⟨hp, hrp, hpy⟩ := hpl p (by simp)
          have hstep : G (p :: ps) c a = Bool.rec (motive := fun _ => ℕ × ℕ)
              (G ps (c + 1) (a + f ((x / (p * r) + 1) / 2 - 1))) (c, a) (Nat.blt (x / (p * r)) r) := by
            have hz_eq : (x / r) / p = x / (p * r) := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
            change Bool.rec (motive := fun _ => ℕ × ℕ)
              (G ps (c + 1) (a + f (((x / r) / p + 1) / 2 - 1))) (c, a) (Nat.blt ((x / r) / p) r) = _
            rw [hz_eq]
          dsimp only
          rw [hstep]
          by_cases hzr : x / (p * r) < r
          · rw [Nat.blt_eq.mpr hzr]
            dsimp only
            have hall1 : ∀ q ∈ p :: ps, Φ (x / (q * r)) r = 1 := by
              intro q hq
              obtain ⟨hq_pr, _, hqy⟩ := hpl q hq
              have hqp : p ≤ q := by
                rcases List.mem_cons.mp hq with rfl | hqps
                · exact le_rfl
                · exact le_of_lt (hp_lt q hqps)
              have hzq_lo : 1 ≤ x / (q * r) :=
                (Nat.le_div_iff_mul_le (Nat.mul_pos hq_pr.pos hr.pos)).mpr (by nlinarith)
              have hzq_hi : x / (q * r) < r :=
                lt_of_le_of_lt (Nat.div_le_div_left (Nat.mul_le_mul_right r hqp) (Nat.mul_pos hp.pos hr.pos)) hzr
              exact phi_lt_r hzq_lo hzq_hi
            have hmap1 : (p :: ps).map (fun q => Φ (x / (q * r)) r) = List.replicate (p :: ps).length 1 :=
              List.eq_replicate_iff.mpr ⟨by simp, fun y hy => by
                obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
                exact hall1 q hq⟩
            rw [hmap1, List.sum_replicate, smul_eq_mul, mul_one]
            simp
          · have hbf : Nat.blt (x / (p * r)) r = false := Bool.eq_false_iff.mpr (fun h' => hzr (Nat.blt_eq.mp h'))
            rw [hbf]
            dsimp only
            have hfv := hf p hp hrp hpy (by omega)
            have hrec := ihp (c + 1) (a + f ((x / (p * r) + 1) / 2 - 1)) hps_sort
              (fun q hq => hpl q (List.mem_cons_of_mem _ hq))
            dsimp only at hrec
            obtain ⟨h1, h2, h3⟩ := hrec
            have hge_c1 : c + 1 ≤ (G ps (c + 1) (a + f ((x / (p * r) + 1) / 2 - 1))).1 := hG_mono ps _ _
            rw [List.length_cons, List.map_cons, List.sum_cons]
            rw [hfv] at h1 h2 h3 hge_c1 ⊢
            set r1 := (G ps (c + 1) (a + (Φ (x / (p * r)) r + idx))).1
            set r2 := (G ps (c + 1) (a + (Φ (x / (p * r)) r + idx))).2
            have hmul : idx * (r1 - c) = idx + idx * (r1 - (c + 1)) := by
              rw [show r1 - c = 1 + (r1 - (c + 1)) by omega, Nat.mul_add, Nat.mul_one]
            refine ⟨by omega, by omega, by omega⟩
      have hrow : ∀ res : ℕ × ℕ,
          res = Bool.rec (motive := fun _ => ℕ × ℕ)
            (evalEasyITree g (2 ^ g - 1) (2 ^ d - 1) (2 ^ (d + h - 1)) T (x / r) r t 0 0)
            (evalEasyILeaf0 P0 (x / r) r t 0 0)
            (Nat.blt ((x / r) / r) 16384) →
          acc + ((res.2 - idx * res.1) + (t.length - res.1)) =
            acc + ∑ p ∈ (Ioc r y).filter Nat.Prime, Φ (x / (p * r)) r := by
        intro res hres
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
        have ht_mem : ∀ p ∈ t, p.Prime ∧ r < p ∧ p ≤ y :=
          fun p hp => ⟨(hm p (List.mem_cons_of_mem _ hp)).1, hrt p hp, (hm p (List.mem_cons_of_mem _ hp)).2.2⟩
        by_cases hwr : (x / r) / r < 16384
        · rw [Nat.blt_eq.mpr hwr] at hres
          dsimp only at hres
          rw [hres]
          unfold evalEasyILeaf0
          have hp0 := hpair_eq (fun u => atFieldM P0 14 16383 u) (hleaf0_fn hwr) t 0 0 hts ht_mem
          dsimp only at hp0
          simpa only [Nat.sub_zero] using congrArg (acc + ·) hp0.2.1
        · have hbf : Nat.blt ((x / r) / r) 16384 = false :=
            Bool.eq_false_iff.mpr (fun h' => hwr (Nat.blt_eq.mp h'))
          rw [hbf] at hres
          dsimp only at hres
          rw [hres]
          unfold evalEasyITree
          have hp0 := hpair_eq (fun u => lookupTreeFast g (2 ^ g - 1) (2 ^ d - 1) T (2 ^ (d + h - 1)) u)
            htree_fn t 0 0 hts ht_mem
          dsimp only at hp0
          simpa only [Nat.sub_zero] using congrArg (acc + ·) hp0.2.1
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
      set res : ℕ × ℕ := Bool.rec (motive := fun _ => ℕ × ℕ)
        (evalEasyITree g (2 ^ g - 1) (2 ^ d - 1) (2 ^ (d + h - 1)) T (x / r) r t 0 0)
        (evalEasyILeaf0 P0 (x / r) r t 0 0)
        (Nat.blt ((x / r) / r) 16384)
      change forceNat (acc + ((res.2 - idx * res.1) + ((rem - 1) - res.1)))
        (evalEasyI g (2 ^ g - 1) (2 ^ d - 1) (2 ^ (d + h - 1)) T P0 x t (rem - 1) (idx + 1)) = _
      rw [forceNat_eq, hrem1, ih t.length (idx + 1) _ rfl hts (fun q hq => hm q (List.mem_cons_of_mem _ hq)) hcnt_t hcomp_t,
        hrow res rfl, List.map_cons, List.sum_cons]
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
  have hmain := hgen Sps Sps.length 0 0 rfl hSps_sort (fun p hp => (hSps_mem p).mp hp) hcnt0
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

noncomputable def checkEasyIAux (g mask S1 hiBit : ℕ) (T : FcTree) (P0 : ℕ) (Sps : List ℕ) (len : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (x, eI) :: rest =>
    Nat.beq (evalEasyI g mask S1 hiBit T P0 x Sps len 0 0) eI && checkEasyIAux g mask S1 hiBit T P0 Sps len rest

noncomputable def checkEasyI (g mask S1 hiBit : ℕ) (T : FcTree) (P0 : ℕ) (Sps : List ℕ) (l : List (ℕ × ℕ)) : Bool :=
  checkEasyIAux g mask S1 hiBit T P0 Sps Sps.length l

theorem checkEasyI_sound {y Re d g lim h : ℕ} {PLe Sps : List ℕ}
    (hRe3 : 3 ≤ Re) (hd1 : 1 ≤ d) (hd : d < g) (hPLe : PrimeList (Re - 1) PLe)
    (hyRe : y < Re * Re)
    (hSps_sort : Sps.Pairwise (· < ·))
    (hSps_mem : ∀ p, p ∈ Sps ↔ p.Prime ∧ Re ≤ p ∧ p ≤ y) :
    ∀ l : List (ℕ × ℕ),
      checkEasyI g (2 ^ g - 1) (2 ^ d - 1) (2 ^ (d + h - 1)) (buildTree d g lim h PLe)
        (H2PackedRank.packed 0 13 14 PLe) Sps l = true →
      ∀ e ∈ l,
        y * y ≤ e.1 → e.1 < Re ^ 4 →
        (e.1 / (Re * Re) + 1) / 2 ≤ 2 ^ h * 2 ^ d →
        (e.1 / (Re * Re) + 1) / 2 ≤ lim * 2 ^ d →
        (e.2 : ℤ) = - ∑ r ∈ (Icc Re y).filter Nat.Prime, H2Lmo.Inner r (y + 1) y e.1 := by
  intro l
  induction l with
  | nil => intro _ e he; simp at he
  | cons hd' rest ih =>
    obtain ⟨x, eI⟩ := hd'
    intro hok e he h1 h2 h3 h4
    simp only [checkEasyI, checkEasyIAux, Bool.and_eq_true] at hok
    rcases List.mem_cons.mp he with rfl | hrest
    · have hsp := evalEasyI_spec hRe3 hd1 hd hPLe hyRe hSps_sort hSps_mem h1 h2 h3 h4
      have heq := Nat.eq_of_beq_eq_true hok.1
      rw [← heq]; exact hsp
    · exact ih hok.2 e hrest h1 h2 h3 h4

theorem checkEasyI_append (g mask S1 hiBit : ℕ) (T : FcTree) (P0 : ℕ) (Sps : List ℕ) (l1 l2 : List (ℕ × ℕ)) :
    checkEasyI g mask S1 hiBit T P0 Sps (l1 ++ l2) =
      (checkEasyI g mask S1 hiBit T P0 Sps l1 && checkEasyI g mask S1 hiBit T P0 Sps l2) := by
  unfold checkEasyI
  induction l1 with
  | nil => simp [checkEasyIAux]
  | cons hd rest ih =>
    obtain ⟨x, eI⟩ := hd
    simp [checkEasyIAux, ih, Bool.and_assoc]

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
  if Nat.ble u a then 0 else classSum ((B >>> a) % 2 ^ (u - a)) 14 10 14 % 16383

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

theorem exactPop_eq {B a u : ℕ} (hu : u - a ≤ 8192) :
    exactPop B a u = (bits B a u).card := by
  unfold exactPop
  by_cases hua : u ≤ a
  · rw [Nat.ble_eq.mpr hua, if_pos rfl]
    have hempty : Ico a u = ∅ := by ext n; simp only [mem_Ico, notMem_empty, iff_false]; omega
    simp [bits, hempty]
  · have hbf : Nat.ble u a = false := Bool.eq_false_iff.mpr (fun h => hua (Nat.le_of_ble_eq_true h))
    rw [hbf, if_neg (by decide)]
    have hh := classSum_count (s := (B >>> a) % 2 ^ (u - a)) (g := 14) (W := 10) (M := 16383)
      (by decide) (by decide)
    have hcard_eq : cntBits ((B >>> a) % 2 ^ (u - a)) (14 * 2 ^ 10) = (bits B a u).card := by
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
    have hlt : (bits B a u).card < 16383 := by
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
    (ha : 0 < a) (hab : a ≤ b) (hba : b - a ≤ 8192) :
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
    (hPL : PrimeList y PL) (hd : d < g) (hy2048 : y + 1 ≤ 8192) (hb : b ≤ y + 1)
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
            have hba : (y + 1) - (y / e.1 + 1) ≤ 8192 :=
              (Nat.sub_le (y + 1) (y / e.1 + 1)).trans hy2048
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
    (hPL : PrimeList y PL) (hd : d < g) (hy2048 : y + 1 ≤ 8192) (hRe : Re ≤ y + 1)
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
    obtain ⟨hlen_out, hstep⟩ := batchBlockSweep_spec (PLm := PLm) (NLm := NLm) hPL hd hy2048 hRe xs hxmax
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
  Bool.rec (Nat.mod (classSum (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub u a))) 14 10 14) 16383) 0 (Nat.ble u a)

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

def forceInt {α : Type} (v : ℤ) (k : ℤ → α) : α :=
  Int.casesOn v (fun n => forceNat n (fun n => k (Int.ofNat n)))
                (fun n => forceNat n (fun n => k (Int.negSucc n)))

private theorem forceInt_eq {α : Type} (v : ℤ) (k : ℤ → α) : forceInt v k = k v := by
  cases v <;> simp [forceInt, forceNat_eq]

def forceListInt {α : Type} : List ℤ → (List ℤ → α) → α
  | [], k => k []
  | v :: vs, k => forceInt v (fun v' => forceListInt vs (fun vs' => k (v' :: vs')))

private theorem forceListInt_eq {α : Type} (l : List ℤ) (k : List ℤ → α) :
    forceListInt l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons v vs ih => simp [forceListInt, forceInt_eq, ih]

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
         forceListInt accs1 (fun accs2 =>
           forceNat (sieveSegG A S g [e] T) (fun T1 => ih T1 R1 accs2)))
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
      (forceListInt
        (Bool.rec (motive := fun _ => List ℤ) accs
          (mapAddF (T * rep) g mask (atFieldM (T * rep) g mask (S - 1))
            (PLm &&& nextR R y e.1) (NLm &&& nextR R y e.1) y e.1 A S xs accs)
          (Nat.ble 17 e.1))
        (fun accs2 => forceNat (sieveSegG A S g [e] T) (fun T1 =>
          sweepF xmax y A S g mask rep PLm NLm xs ps T1 (nextR R y e.1) accs2)))
      accs (Nat.ble (xmax / e.1 / (2 * A + 1)) e.1) =
      if Nat.ble (xmax / e.1 / (2 * A + 1)) e.1 then accs
      else batchBlockSweep xmax y A S g mask rep PLm NLm xs ps (sieveSegG A S g [e] T) (nextR R y e.1)
        (if Nat.ble 17 e.1 then
          mapAddInc (T * rep) g mask (atFieldM (T * rep) g mask (S - 1))
            (PLm &&& nextR R y e.1) (NLm &&& nextR R y e.1) y e.1 A S xs accs
         else accs)
    cases Nat.ble (xmax / e.1 / (2 * A + 1)) e.1
    · dsimp only
      rw [forceListInt_eq, forceNat_eq, ih]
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
    (hPL : PrimeList y PL) (hd : d < g) (hy2048 : y + 1 ≤ 8192) (hRe : Re ≤ y + 1)
    (hxmax : ∀ x ∈ xs, x ≤ xmax)
    (hPLm : PLm = posMask y s PL) (hNLm : NLm = negMask y s PL) (hRLm : RLm = prior y 3 PL)
    (hc : CoversPats 3 Re (2 ^ d) g pats) (n A : ℕ) (accs : List ℤ)
    (hst : StateM xs y Re s A PL pats accs) :
    StateM xs y Re s (A + n * 2 ^ d) PL pats
      (batchRunF xmax y d g (2 ^ g - 1) (repMask d g) (periodic g d) PLm NLm RLm xs pats n A accs) := by
  rw [batchRunF_eq]
  exact stateM_run hPL hd hy2048 hRe hxmax hPLm hNLm hRLm hc n A accs hst

theorem totalM_congr_fst {x y A PLm NLm : ℕ} {PL : List ℕ} {p1 p2 : List (ℕ × ℕ)}
    (hfst : p1.map Prod.fst = p2.map Prod.fst) :
    totalM x y A PLm NLm PL p1 = totalM x y A PLm NLm PL p2 := by
  unfold totalM
  induction p1 generalizing p2 with
  | nil => cases p2 with | nil => rfl | cons _ _ => simp at hfst
  | cons a t1 ih =>
    cases p2 with
    | nil => simp at hfst
    | cons b t2 =>
      simp only [List.map_cons, List.cons.injEq] at hfst
      simp only [List.map_cons, List.sum_cons, hfst.1, ih hfst.2]

theorem stateM_switch_pats {xs : List ℕ} {y Re s A : ℕ} {PL : List ℕ}
    {p1 p2 : List (ℕ × ℕ)} {accs : List ℤ}
    (hfst : p1.map Prod.fst = p2.map Prod.fst)
    (h : StateM xs y Re s A PL p1 accs) : StateM xs y Re s A PL p2 accs :=
  ⟨h.hlen, fun i hi => (h.heq i hi).trans (totalM_congr_fst hfst)⟩

theorem pats_map_fst_eq (S1 g1 S2 g2 : ℕ) (l : List ℕ) :
    (H2PackedRank.pats S1 g1 l).map Prod.fst = (H2PackedRank.pats S2 g2 l).map Prod.fst := by
  unfold H2PackedRank.pats
  rw [lmap_eq, lmap_eq, List.map_map, List.map_map]
  rfl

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

theorem lmo_rows_sound {y Re piY xmax Kmax Aend s dM dP2 gP2 limP2 hP2 dI gI limI hI S g : ℕ}
    {PLy PLe Sps PLK : List ℕ} {pats : List (ℕ × ℕ)} {rows : List LmoRow}
    (h17 : 17 ≤ Re) (hRe : Re ≤ y + 1) (hy13 : 13 ≤ y) (hyRe : y < Re * Re)
    (hPLy : PrimeList y PLy) (hPLe : PrimeList (Re - 1) PLe)
    (hpiY : Nat.primeCounting y = piY)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hdM : y + 1 ≤ 2 ^ dM)
    (hdP2_1 : 1 ≤ dP2) (hdP2 : dP2 < gP2) (hPLK_sort : PLK.Pairwise (· < ·))
    (hPLK_mem : ∀ p, p ∈ PLK ↔ p.Prime ∧ y < p ∧ p < Kmax)
    (hdI_1 : 1 ≤ dI) (hdI : dI < gI) (hlimI_eq : limI = 2 ^ hI) (hSps_sort : Sps.Pairwise (· < ·))
    (hSps_mem : ∀ p, p ∈ Sps ↔ p.Prime ∧ Re ≤ p ∧ p ≤ y)
    (hc : BatchMiddle.CoversPats 3 Re S g pats)
    (hmeta : checkLmoMeta y Re piY xmax Kmax Aend (limP2 * 2 ^ dP2) (2 ^ hP2 * 2 ^ dP2) (2 ^ hI * 2 ^ dI) rows = true)
    (hord : BatchOrdSmall.checkOrdSub (BatchOrdSmall.mkSmallLists y s dM PLy)
      (rows.map (fun r => (r.x, r.ordSub))) = true)
    (hp2 : BatchP2EasyI.checkP2 gP2 (2 ^ gP2 - 1) (2 ^ dP2 - 1) (2 ^ (dP2 + hP2 - 1))
      (BatchTree.buildTree dP2 gP2 limP2 hP2 PLy) PLK
      (rows.map (fun r => (r.x, r.K, r.nP2, r.p2fc))) = true)
    (heI : BatchP2EasyI.checkEasyI gI (2 ^ gI - 1) (2 ^ dI - 1) (2 ^ (dI + hI - 1))
      (BatchTree.buildTree dI gI limI hI PLe) (H2PackedRank.packed 0 13 14 PLe) Sps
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
  have hpowI' := Nat.le_of_ble_eq_true hpowI
  have heI_i := BatchP2EasyI.checkEasyI_sound (by omega) hdI_1 hdI hPLe hyRe hSps_sort hSps_mem _ heI
    ((rows[i]'hi).x, (rows[i]'hi).eI) (List.mem_map.mpr ⟨rows[i]'hi, List.getElem_mem hi, rfl⟩)
    (Nat.le_of_ble_eq_true hy2x) (Nat.blt_eq.mp hRe4) hpowI' (hlimI_eq ▸ hpowI')
  have hmid_i := BatchMiddle.stateM_finish hPLy hRe hs hdM hc hmid (i := i)
    (by simpa using hi) (by simpa using Nat.le_of_ble_eq_true hAend)
  simp only [List.getElem_map] at hmid_i
  exact lmo_point_exact h17 hRe (by omega) (Nat.le_of_ble_eq_true h2K)
    (Nat.blt_eq.mp hK) (Nat.le_of_ble_eq_true hK2) (Nat.blt_eq.mp hy3)
    (Nat.le_of_ble_eq_true hyK) hpiY hp2_i.1 hord_i hmid_i heI_i hp2_i.2 heq

end BatchAssemble

-- ============================================================
-- 6. Fast Window Sieve (524288-odd blocks, precomputed pats!)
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
    Nat.ble t 524288 &&
    Nat.beq (Nat.add base (Nat.mod (classSum (seg % 2 ^ t) 28 15 28) 268435455)) c &&
    checkWinBlock seg base rest

theorem checkWinBlock_sound {k A base : ℕ} {PL : List ℕ}
    (hk : 3 ≤ k) (hPL : PrimeList (k - 1) PL)
    (hbase : Fc k A = base)
    (qs : List (ℕ × ℕ))
    (hok : checkWinBlock (segTabPre A 524288 (primePats 524288 PL)) base qs = true) :
    ∀ e ∈ qs, Fc k (A + e.1) = e.2 := by
  induction qs with
  | nil => intro e he; simp at he
  | cons hd rest ih =>
    obtain ⟨t, c⟩ := hd
    simp only [checkWinBlock, Bool.and_eq_true] at hok
    have ht : t ≤ 524288 := Nat.le_of_ble_eq_true hok.1.1
    have hmod : base + (classSum (segTab A 524288 PL % 2 ^ t) 28 15 28) % 268435455 = c := by
      rw [← segTabPre_eq]; exact Nat.eq_of_beq_eq_true hok.1.2
    have hfc : Fc k (A + t) = c := by
      have he := Fc_seg (A := A) (S := 524288) (t := t) (k := k) (W := 15) (g := 28) (M := 268435455)
        hPL hk ht (by decide) (by decide) (by decide)
      set d := ((range t).filter (fun i => Surv k (2 * (A + i) + 1))).card
      have hsplit : Fc k (A + t) = Fc k A + d := by
        unfold Fc; simp only [card_filter, d]; rw [sum_range_add]
      have hd_le : d ≤ t := (card_filter_le _ _).trans_eq (card_range t)
      have hd_lt : d < 268435455 := by omega
      rw [hsplit] at he
      have hcancel : d ≡ classSum (segTab A 524288 PL % 2 ^ t) 28 15 28 [MOD 268435455] :=
        Nat.ModEq.add_left_cancel' (Fc k A) he
      unfold Nat.ModEq at hcancel
      rw [Nat.mod_eq_of_lt hd_lt] at hcancel
      rw [hsplit, hbase, hcancel, hmod]
    intro e he
    rcases List.mem_cons.mp he with rfl | hrest
    · exact hfc
    · exact ih hok.2 e hrest

noncomputable def checkWinBlocks (pats : List (ℕ × ℕ)) : ℕ → ℕ → List (List (ℕ × ℕ) × ℕ) → Bool
  | _, _, [] => true
  | A, base, (qs, nextBase) :: rest =>
    let seg := segTabPre A 524288 pats
    checkWinBlock seg base ((524288, nextBase) :: qs) &&
    checkWinBlocks pats (A + 524288) nextBase rest

def winBlocksEnd (base : ℕ) : List (List (ℕ × ℕ) × ℕ) → ℕ
  | [] => base
  | (_, nb) :: rest => winBlocksEnd nb rest

theorem checkWinBlocks_append (pats : List (ℕ × ℕ)) :
    ∀ (b1 b2 : List (List (ℕ × ℕ) × ℕ)) (A base : ℕ),
      checkWinBlocks pats A base (b1 ++ b2) =
        (checkWinBlocks pats A base b1 &&
         checkWinBlocks pats (A + b1.length * 524288) (winBlocksEnd base b1) b2) := by
  intro b1
  induction b1 with
  | nil => intro b2 A base; simp [checkWinBlocks, winBlocksEnd]
  | cons hd rest ih =>
    obtain ⟨qs, nb⟩ := hd
    intro b2 A base
    simp only [List.cons_append, checkWinBlocks, winBlocksEnd, List.length_cons]
    rw [ih b2 (A + 524288) nb, show A + (rest.length + 1) * 524288 = A + 524288 + rest.length * 524288 by ring]
    exact (Bool.and_assoc _ _ _).symm

theorem checkWinBlocks_sound {k : ℕ} {PL : List ℕ} (hk : 3 ≤ k) (hPL : PrimeList (k - 1) PL) :
    ∀ (blks : List (List (ℕ × ℕ) × ℕ)) (A base : ℕ),
      Fc k A = base →
      checkWinBlocks (primePats 524288 PL) A base blks = true →
      ∀ (j : ℕ) (hj : j < blks.length), ∀ e ∈ (blks[j]'hj).1,
        Fc k (A + j * 524288 + e.1) = e.2 := by
  intro blks
  induction blks with
  | nil => intro _ _ _ _ j hj; simp at hj
  | cons hd rest ih =>
    obtain ⟨qs, nextBase⟩ := hd
    intro A base hbase hok j hj e he
    simp only [checkWinBlocks, Bool.and_eq_true] at hok
    have hblk := checkWinBlock_sound hk hPL hbase ((524288, nextBase) :: qs) hok.1
    have hnext : Fc k (A + 524288) = nextBase := hblk (524288, nextBase) (by simp)
    cases j with
    | zero =>
      simpa using hblk e (List.mem_cons_of_mem _ he)
    | succ j =>
      have hrec := ih (A + 524288) nextBase hnext hok.2 j (by simpa using hj) e he
      rwa [show A + 524288 + j * 524288 + e.1 = A + (j + 1) * 524288 + e.1 by ring] at hrec

def checkWinQueries (k piKw A : ℕ) : List (List (ℕ × ℕ) × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | blks, (j, t, c, z, pi) :: rest =>
    match blks[j]? with
    | none => false
    | some (qs, _) =>
      qs.elem (t, c) &&
      Nat.blt z (k ^ 2) &&
      Nat.ble k (z + 1) &&
      Nat.beq (A + j * 524288 + t) ((z + 1) / 2) &&
      Nat.beq (c + piKw - 1) pi &&
      checkWinQueries k piKw A blks rest

theorem checkWinQueries_sound {k piKw A base : ℕ} {PL : List ℕ}
    (hk : 3 ≤ k) (hPL : PrimeList (k - 1) PL) (hpiKw : Nat.primeCounting (k - 1) = piKw)
    (blks : List (List (ℕ × ℕ) × ℕ))
    (hbase : Fc k A = base)
    (hblks : checkWinBlocks (primePats 524288 PL) A base blks = true) :
    ∀ (ws : List (ℕ × ℕ × ℕ × ℕ × ℕ)),
      checkWinQueries k piKw A blks ws = true →
      ∀ e ∈ ws, Nat.primeCounting e.2.2.2.1 = e.2.2.2.2 := by
  have hall := checkWinBlocks_sound hk hPL blks A base hbase hblks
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


namespace Slope19
open Finset H2Phi H2Seg H2Pop H2Count H2SegG H2Glue H2Enum H2Lmo H2Masks H2Primes H2SegT H2PackedRank H2TargetOrd H2Levels H2Assemble
open BatchUtil BatchTree BatchOrdSmall BatchP2EasyI BatchMiddle BatchAssemble WindowSieve BackwardTraj

private theorem stateM_append {xs1 xs2 : List ℕ} {y Re s A : ℕ} {PL : List ℕ} {pats : List (ℕ × ℕ)}
    {a1 a2 : List ℤ} (h1 : StateM xs1 y Re s A PL pats a1) (h2 : StateM xs2 y Re s A PL pats a2) :
    StateM (xs1 ++ xs2) y Re s A PL pats (a1 ++ a2) := by
  refine ⟨by simp [h1.hlen, h2.hlen], fun i hi => ?_⟩
  by_cases hlt : i < xs1.length
  · have hlt' : i < a1.length := by rw [h1.hlen]; exact hlt
    simp [List.getElem_append_left, hlt, hlt', h1.heq i hlt]
  · have hge : xs1.length ≤ i := Nat.le_of_not_lt hlt
    have hge' : a1.length ≤ i := by rw [h1.hlen]; exact hge
    have hi2 : i - xs1.length < xs2.length := by rw [List.length_append] at hi; omega
    simpa [List.getElem_append_right, hge, hge', h1.hlen] using h2.heq (i - xs1.length) hi2

namespace B0
def rows : List LmoRow := [
  ⟨1531763210, 39138, 3929, 53720932, 48888821, 6470275, -66870248, 76229087⟩,
  ⟨1452605296, 38114, 3833, 50789426, 46362393, 6133315, -63426445, 72480778⟩,
  ⟨1381387425, 37168, 3746, 48163160, 44089349, 5828409, -60328393, 69101312⟩,
  ⟨1317177571, 36293, 3659, 45776822, 42039981, 5552279, -57535238, 66046836⟩,
  ⟨1259142527, 35485, 3586, 43651820, 40187684, 5301516, -55011066, 63280127⟩,
  ⟨1206575056, 34736, 3518, 41729481, 38509906, 5073724, -52724568, 60768828⟩,
  ⟨1158860375, 34043, 3451, 39973840, 36987007, 4866111, -50649304, 58485198⟩,
  ⟨1115471405, 33399, 3385, 38366824, 35602190, 4676917, -48762156, 56405434⟩,
  ⟨1075955889, 32802, 3327, 36918208, 34340973, 4503713, -47043503, 54506299⟩,
  ⟨1039872324, 32248, 3267, 35577043, 33189324, 4345358, -45473893, 52770000⟩,
  ⟨1006882643, 31732, 3222, 34388316, 32136370, 4200101, -44038835, 51179433⟩,
  ⟨976661870, 31252, 3177, 33290855, 31171820, 4066803, -42724235, 49720446⟩,
  ⟨948941117, 30805, 3129, 32266755, 30287098, 3944344, -41518493, 48380255⟩,
  ⟨923477488, 30389, 3091, 31347877, 29474392, 3831537, -40411057, 47147985⟩,
  ⟨900064358, 30002, 3054, 30500107, 28727123, 3727652, -39392501, 46012344⟩
]
private def PLm : ℕ := 0x42a6ea0468cc0284006a2080a80ce20080408c84a22486060c8a088644e26422ca240c0e6440a0c488006a08cc6a22c0cc84a2602480a660c8ec6a284a84082000e24c0480020a4a824648686c6a0c0acc262222642a44468e0200842a8884ec4620824480428c6ca8422ec8880440a48628028042ee66e040a860042c806e0620cc88400e8e42422468840ce0460c442
private def NLm : ℕ := 0x284000e086226c2ace00466a04a20c6c0e8a626248c860e84220c668200888cc244aa2400aa6000846ce04a60284c422206a480e82480886220080c6242ac68ee40880ea6c6ca48424a0a280820440a40248c4888844aa2820ccee42c0646a0228864c0a62a02080462c800246e22a4868842c2e8c00800aac46864a824a00e0c80066ae20208c2cc28208e20e08a28ac
private def RLm : ℕ := 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
private noncomputable def PLy : List ℕ := primes 1154
private noncomputable def PLe : List ℕ := PLy.filter (fun p => Nat.ble p 197)
private noncomputable def Sps : List ℕ := PLy.filter (fun p => decide (198 ≤ p))
private noncomputable def PLK : List ℕ := (primesBigS 19585 199 39137 12).filter (fun p => decide (1154 < p))
private noncomputable def midPrimes : List ℕ := PLy.filter (fun p => decide (3 ≤ p ∧ p < 198))
private noncomputable def midPats14 : List (ℕ × ℕ) := H2PackedRank.pats (2 ^ 14) 15 midPrimes
private noncomputable def midPats16 : List (ℕ × ℕ) := H2PackedRank.pats (2 ^ 16) 17 midPrimes
private theorem hPLy : PrimeList 1154 PLy := by unfold PLy; exact primes_ok (by decide) (by decide)
private theorem hPLe : PrimeList 197 PLe := by unfold PLe; exact BatchUtil.primeList_filter hPLy (by decide)
private theorem hPLy_sort : PLy.Pairwise (· < ·) := (incFrom_spec PLy 0 (by decide +kernel)).2
private theorem hSps_sort : Sps.Pairwise (· < ·) := by unfold Sps; exact hPLy_sort.filter _
private theorem hSps_mem : ∀ p, p ∈ Sps ↔ p.Prime ∧ 198 ≤ p ∧ p ≤ 1154 := by
  intro p; simp only [Sps, List.mem_filter, hPLy.mem, decide_eq_true_eq]; tauto
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hPLK_sort : PLK.Pairwise (· < ·) := (incFrom_spec PLK 0 (by decide +kernel)).2
private theorem hPLK_mem : ∀ p, p ∈ PLK ↔ p.Prime ∧ 1154 < p ∧ p < 39138 := by
  have hbase : PrimeList 39137 (primesBigS 19585 199 39137 12) := primesBigS_ok (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  intro p; simp only [PLK, List.mem_filter, hbase.mem, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, h2⟩
private theorem hpiY : Nat.primeCounting 1154 = 191 := by rw [primeCount_list hPLy]; decide +kernel
private theorem hPLm : PLm = posMask 1154 32 PLy := by decide +kernel
private theorem hNLm : NLm = negMask 1154 32 PLy := by decide +kernel
private theorem hRLm : RLm = prior 1154 3 PLy := by decide +kernel
private theorem hcov14 : CoversPats 3 198 (2 ^ 14) 15 midPats14 := by unfold midPats14 midPrimes; exact coversPats_of_primes hPLy hPLy_sort (by decide)
private theorem hcov16 : CoversPats 3 198 (2 ^ 16) 17 midPats16 := by unfold midPats16 midPrimes; exact coversPats_of_primes hPLy hPLy_sort (by decide)
private theorem hmeta : checkLmoMeta 1154 198 191 1531763210 39138 720896 (21 * 2 ^ 15) (2 ^ 5 * 2 ^ 15) (2 ^ 3 * 2 ^ 12) rows = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hord : checkOrdSub (mkSmallLists 1154 32 11 PLy) (rows.map (fun r => (r.x, r.ordSub))) = true := by decide +kernel
private def p2C0 : List (ℕ × ℕ × ℕ × ℕ) := [(1531763210, 39138, 3929, 53720932), (1452605296, 38114, 3833, 50789426), (1381387425, 37168, 3746, 48163160), (1317177571, 36293, 3659, 45776822), (1259142527, 35485, 3586, 43651820), (1206575056, 34736, 3518, 41729481), (1158860375, 34043, 3451, 39973840), (1115471405, 33399, 3385, 38366824), (1075955889, 32802, 3327, 36918208), (1039872324, 32248, 3267, 35577043), (1006882643, 31732, 3222, 34388316), (976661870, 31252, 3177, 33290855), (948941117, 30805, 3129, 32266755), (923477488, 30389, 3091, 31347877), (900064358, 30002, 3054, 30500107)]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hp2C0 : checkP2 16 (2 ^ 16 - 1) (2 ^ 15 - 1) (2 ^ (15 + 5 - 1)) (buildTree 15 16 21 5 PLy) PLK p2C0 = true := by decide +kernel
private theorem hp2 : checkP2 16 (2 ^ 16 - 1) (2 ^ 15 - 1) (2 ^ (15 + 5 - 1)) (buildTree 15 16 21 5 PLy) PLK (rows.map (fun r => (r.x, r.K, r.nP2, r.p2fc))) = true := by
  have hsp : rows.map (fun r => (r.x, r.K, r.nP2, r.p2fc)) = p2C0 := by decide +kernel
  rw [hsp]
  exact hp2C0
private def eIC0 : List (ℕ × ℕ) := [(1531763210, 6470275), (1452605296, 6133315), (1381387425, 5828409), (1317177571, 5552279), (1259142527, 5301516), (1206575056, 5073724), (1158860375, 4866111), (1115471405, 4676917), (1075955889, 4503713), (1039872324, 4345358)]
private def eIC1 : List (ℕ × ℕ) := [(1006882643, 4200101), (976661870, 4066803), (948941117, 3944344), (923477488, 3831537), (900064358, 3727652)]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem heIC0 : checkEasyI 13 (2 ^ 13 - 1) (2 ^ 12 - 1) (2 ^ (12 + 3 - 1)) (buildTree 12 13 8 3 PLe) (H2PackedRank.packed 0 13 14 PLe) Sps eIC0 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem heIC1 : checkEasyI 13 (2 ^ 13 - 1) (2 ^ 12 - 1) (2 ^ (12 + 3 - 1)) (buildTree 12 13 8 3 PLe) (H2PackedRank.packed 0 13 14 PLe) Sps eIC1 = true := by decide +kernel
private theorem heI : checkEasyI 13 (2 ^ 13 - 1) (2 ^ 12 - 1) (2 ^ (12 + 3 - 1)) (buildTree 12 13 8 3 PLe) (H2PackedRank.packed 0 13 14 PLe) Sps (rows.map (fun r => (r.x, r.eI))) = true := by
  have hsp : rows.map (fun r => (r.x, r.eI)) = eIC0 ++ eIC1 := by decide +kernel
  rw [hsp]
  simp only [checkEasyI_append, heIC0, heIC1, Bool.and_true]
private def midXs0 : List ℕ := [1531763210, 1452605296, 1381387425, 1317177571, 1259142527, 1206575056, 1158860375, 1115471405, 1075955889, 1039872324, 1006882643, 976661870, 948941117, 923477488, 900064358]
private def midOut0 : List ℤ := [-66870248, -63426445, -60328393, -57535238, -55011066, -52724568, -50649304, -48762156, -47043503, -45473893, -44038835, -42724235, -41518493, -40411057, -39392501]
private def midS0C0 : List ℤ := [-21366448, -21010704, -20664600, -20330681, -20008904, -19700154, -19405888, -19124417, -18856131, -18601033, -18357784, -18126397, -17907025, -17699307, -17503170]
private def midS0C1 : List ℤ := [-32290139, -31475761, -30708554, -29984251, -29300917, -28653548, -28041654, -27464176, -26921434, -26409520, -25928682, -25478144, -25055121, -24657812, -24283653]
private def midS0C2 : List ℤ := [-43764637, -42313763, -40961821, -39702688, -38533228, -37446821, -36439076, -35503824, -34633520, -33822444, -33066680, -32363809, -31709834, -31099601, -30530166]
private def midS0C3 : List ℤ := [-54013588, -51904167, -49965864, -48177773, -46536484, -45022831, -43624599, -42331308, -41135842, -40030244, -39005806, -38056558, -37177229, -36362209, -35608932]
private def midS0C4 : List ℤ := [-65187711, -62123958, -59327300, -56771145, -54432654, -52297940, -50338167, -48546756, -46904146, -45385531, -43988228, -42701358, -41510752, -40409187, -39392501]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C0 : batchRunF 1531763210 1154 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs0 midPats14 1 0 (List.replicate 15 0) = midS0C0 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C1 : batchRunF 1531763210 1154 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs0 midPats14 1 16384 midS0C0 = midS0C1 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C2 : batchRunF 1531763210 1154 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs0 midPats14 2 32768 midS0C1 = midS0C2 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C3 : batchRunF 1531763210 1154 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs0 midPats14 4 65536 midS0C2 = midS0C3 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C4 : batchRunF 1531763210 1154 16 17 (2 ^ 17 - 1) (repMask 16 17) (periodic 17 16) PLm NLm RLm midXs0 midPats16 4 131072 midS0C3 = midS0C4 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C5 : batchRunF 1531763210 1154 16 17 (2 ^ 17 - 1) (repMask 16 17) (periodic 17 16) PLm NLm RLm midXs0 midPats16 5 393216 midS0C4 = midOut0 := by decide +kernel
private theorem hmidS0 : StateM midXs0 1154 198 32 720896 PLy midPats16 midOut0 := by
  have hxmax_s : ∀ x ∈ midXs0, x ≤ 1531763210 := by decide
  have hst0 := stateM_zero midXs0 1154 198 32 PLy midPats14
  rw [show midXs0.length = 15 by decide] at hst0
  have hst1 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 1 0 _ hst0
  rw [hmidS0C0] at hst1
  rw [show 0 + 1 * 2 ^ 14 = 16384 by decide] at hst1
  have hst2 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 1 16384 _ hst1
  rw [hmidS0C1] at hst2
  rw [show 16384 + 1 * 2 ^ 14 = 32768 by decide] at hst2
  have hst3 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 2 32768 _ hst2
  rw [hmidS0C2] at hst3
  rw [show 32768 + 2 * 2 ^ 14 = 65536 by decide] at hst3
  have hst4 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 4 65536 _ hst3
  rw [hmidS0C3] at hst4
  rw [show 65536 + 4 * 2 ^ 14 = 131072 by decide] at hst4
  have hsw4 := stateM_switch_pats (pats_map_fst_eq (2 ^ 14) 15 (2 ^ 16) 17 midPrimes) hst4
  have hst5 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov16 4 131072 _ hsw4
  rw [hmidS0C4] at hst5
  rw [show 131072 + 4 * 2 ^ 16 = 393216 by decide] at hst5
  have hst6 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov16 5 393216 _ hst5
  rw [hmidS0C5] at hst6
  simpa only [show 393216 + 5 * 2 ^ 16 = 720896 by decide] using hst6
private theorem hmid : StateM (rows.map LmoRow.x) 1154 198 32 720896 PLy midPats16 (rows.map LmoRow.mid) := by
  have hxs_eq : rows.map LmoRow.x = midXs0 := by decide +kernel
  have hmd_eq : rows.map LmoRow.mid = midOut0 := by decide +kernel
  rw [hxs_eq, hmd_eq]
  exact hmidS0
theorem all_exact : ∀ r ∈ rows, Nat.primeCounting r.x = r.piVal := by
  refine lmo_rows_sound (by decide) (by decide) (by decide) (by decide) hPLy hPLe hpiY ?_ (by decide) (by decide) (by decide) hPLK_sort hPLK_mem (by decide) (by decide) rfl hSps_sort hSps_mem hcov16 hmeta hord hp2 heI hmid
  intro m hm; by_contra hc; push Not at hc; nlinarith
end B0

namespace B1
def rows : List LmoRow := [
  ⟨878487179, 29640, 3054, 31747292, 31255842, 3929402, -36862652, 44965750⟩,
  ⟨858601893, 29302, 3021, 30984485, 30548336, 3840304, -36031060, 44000107⟩,
  ⟨840254676, 28988, 2991, 30284011, 29895563, 3757862, -35263651, 43107762⟩,
  ⟨823300121, 28694, 2963, 29637524, 29292343, 3681485, -34554540, 42282171⟩,
  ⟨807613892, 28419, 2930, 29019872, 28734231, 3610657, -33898699, 41517791⟩,
  ⟨793090672, 28162, 2908, 28474484, 28217523, 3544901, -33291355, 40809142⟩,
  ⟨779626341, 27922, 2885, 27962573, 27738451, 3483912, -32728135, 40151141⟩,
  ⟨767124322, 27698, 2859, 27474393, 27293680, 3427042, -32205347, 39540207⟩,
  ⟨755516576, 27487, 2841, 27039352, 26880661, 3374374, -31720093, 38972998⟩,
  ⟨744739605, 27290, 2826, 26640768, 26497208, 3325351, -31269616, 38446119⟩,
  ⟨734728904, 27106, 2810, 26265531, 26141055, 3279571, -30851013, 37955724⟩,
  ⟨725411399, 26934, 2792, 25907742, 25809516, 3237134, -30461454, 37499551⟩,
  ⟨716744112, 26773, 2775, 25575287, 25501148, 3197509, -30099117, 37074348⟩,
  ⟨708665255, 26621, 2756, 25256666, 25213719, 3160708, -29761322, 36678390⟩,
  ⟨701142053, 26480, 2746, 24981872, 24946087, 3126239, -29446747, 36308993⟩,
  ⟨694123510, 26347, 2732, 24712842, 24696340, 3094072, -29153290, 35964299⟩,
  ⟨687574324, 26222, 2719, 24462330, 24463326, 3064019, -28879459, 35642475⟩,
  ⟨681459668, 26105, 2706, 24226436, 24245762, 3035841, -28623735, 35341634⟩,
  ⟨675743689, 25996, 2696, 24011710, 24042407, 3009624, -28384788, 35060826⟩,
  ⟨670408337, 25893, 2686, 23809814, 23852594, 2985076, -28161837, 34798495⟩,
  ⟨665424048, 25796, 2677, 23622259, 23675228, 2962122, -27953494, 34553249⟩,
  ⟨660764374, 25706, 2669, 23448344, 23509444, 2940751, -27758733, 34323860⟩,
  ⟨656405983, 25621, 2659, 23279026, 23354366, 2920476, -27576618, 34109065⟩,
  ⟨652324878, 25541, 2650, 23121622, 23209185, 2901797, -27405877, 33907973⟩,
  ⟨648504130, 25466, 2646, 22986009, 23073251, 2884178, -27246188, 33719750⟩,
  ⟨644927893, 25396, 2638, 22848088, 22946013, 2867646, -27096600, 33543173⟩,
  ⟨641572930, 25330, 2631, 22719721, 22826621, 2852274, -26956488, 33378219⟩,
  ⟨638438804, 25268, 2626, 22604040, 22715115, 2837717, -26825410, 33223614⟩,
  ⟨635501309, 25210, 2619, 22489847, 22610589, 2824116, -26702493, 33078402⟩,
  ⟨632742281, 25155, 2614, 22386645, 22512475, 2811377, -26587293, 32942466⟩,
  ⟨630159497, 25103, 2608, 22286511, 22420561, 2799484, -26479286, 32815117⟩,
  ⟨627739866, 25055, 2604, 22197003, 22334482, 2788288, -26378088, 32695726⟩,
  ⟨625471437, 25010, 2600, 22112786, 22253758, 2777712, -26283353, 32583498⟩,
  ⟨623339105, 24967, 2595, 22030138, 22177900, 2767884, -26194061, 32478178⟩,
  ⟨621338025, 24927, 2593, 21959623, 22106705, 2758635, -26110434, 32379433⟩,
  ⟨619461870, 24889, 2588, 21885519, 22039921, 2749878, -26032141, 32286748⟩,
  ⟨617700855, 24854, 2586, 21822897, 21977293, 2741733, -25958385, 32199666⟩,
  ⟨616046297, 24821, 2582, 21758356, 21918413, 2734178, -25889291, 32118340⟩,
  ⟨614501103, 24790, 2579, 21700288, 21863426, 2727028, -25824671, 32041908⟩,
  ⟨613048895, 24760, 2576, 21645137, 21811765, 2720213, -25764042, 31970220⟩,
  ⟨611686823, 24733, 2574, 21595680, 21763308, 2713928, -25707000, 31902742⟩,
  ⟨610404741, 24707, 2573, 21551264, 21717707, 2707938, -25653527, 31839520⟩,
  ⟨609203523, 24683, 2570, 21504393, 21674967, 2702363, -25603217, 31780050⟩,
  ⟨608073593, 24660, 2568, 21462313, 21634764, 2697157, -25555991, 31724356⟩,
  ⟨607015407, 24638, 2567, 21425341, 21597113, 2692195, -25511816, 31671972⟩,
  ⟨606020111, 24618, 2565, 21387809, 21561706, 2687548, -25470200, 31622701⟩,
  ⟨605083962, 24599, 2564, 21354590, 21528393, 2683185, -25431124, 31576603⟩,
  ⟨604208100, 24581, 2563, 21323444, 21497244, 2679166, -25394492, 31533385⟩,
  ⟨603386958, 24564, 2562, 21294260, 21468021, 2675309, -25360072, 31492506⟩,
  ⟨590239534, 24295, 2538, 20805516, 21000240, 2614170, -24810376, 30841422⟩
]
private def PLm : ℕ := 0xc8a088644e26422ca240c0e6440a0c488006a08cc6a22c0cc84a2602480a660c8ec6a284a84082000e24c0480020a4a824648686c6a0c0acc262222642a44468e0200842a8884ec4620824480428c6ca8422ec8880440a48628028042ee66e040a860042c806e0620cc88400e8e42422468840ce0460c442
private def NLm : ℕ := 0x220c668200888cc244aa2400aa6000846ce04a60284c422206a480e82480886220080c6242ac68ee40880ea6c6ca48424a0a280820440a40248c4888844aa2820ccee42c0646a0228864c0a62a02080462c800246e22a4868842c2e8c00800aac46864a824a00e0c80066ae20208c2cc28208e20e08a28ac
private def RLm : ℕ := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
private noncomputable def PLy : List ℕ := primes 959
private noncomputable def PLe : List ℕ := PLy.filter (fun p => Nat.ble p 172)
private noncomputable def Sps : List ℕ := PLy.filter (fun p => decide (173 ≤ p))
private noncomputable def PLK : List ℕ := (primes 29639).filter (fun p => decide (959 < p))
private noncomputable def midPrimes : List ℕ := PLy.filter (fun p => decide (3 ≤ p ∧ p < 173))
private noncomputable def midPats14 : List (ℕ × ℕ) := H2PackedRank.pats (2 ^ 14) 15 midPrimes
private noncomputable def midPats16 : List (ℕ × ℕ) := H2PackedRank.pats (2 ^ 16) 17 midPrimes
private theorem hPLy : PrimeList 959 PLy := by unfold PLy; exact primes_ok (by decide) (by decide)
private theorem hPLe : PrimeList 172 PLe := by unfold PLe; exact BatchUtil.primeList_filter hPLy (by decide)
private theorem hPLy_sort : PLy.Pairwise (· < ·) := (incFrom_spec PLy 0 (by decide +kernel)).2
private theorem hSps_sort : Sps.Pairwise (· < ·) := by unfold Sps; exact hPLy_sort.filter _
private theorem hSps_mem : ∀ p, p ∈ Sps ↔ p.Prime ∧ 173 ≤ p ∧ p ≤ 959 := by
  intro p; simp only [Sps, List.mem_filter, hPLy.mem, decide_eq_true_eq]; tauto
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hPLK_sort : PLK.Pairwise (· < ·) := (incFrom_spec PLK 0 (by decide +kernel)).2
private theorem hPLK_mem : ∀ p, p ∈ PLK ↔ p.Prime ∧ 959 < p ∧ p < 29640 := by
  have hbase : PrimeList 29639 (primes 29639) := primes_ok (by decide) (by decide)
  intro p; simp only [PLK, List.mem_filter, hbase.mem, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, h2⟩
private theorem hpiY : Nat.primeCounting 959 = 162 := by rw [primeCount_list hPLy]; decide +kernel
private theorem hPLm : PLm = posMask 959 29 PLy := by decide +kernel
private theorem hNLm : NLm = negMask 959 29 PLy := by decide +kernel
private theorem hRLm : RLm = prior 959 3 PLy := by decide +kernel
private theorem hcov14 : CoversPats 3 173 (2 ^ 14) 15 midPats14 := by unfold midPats14 midPrimes; exact coversPats_of_primes hPLy hPLy_sort (by decide)
private theorem hcov16 : CoversPats 3 173 (2 ^ 16) 17 midPats16 := by unfold midPats16 midPrimes; exact coversPats_of_primes hPLy hPLy_sort (by decide)
private theorem hmeta : checkLmoMeta 959 173 162 878487179 29640 458752 (14 * 2 ^ 15) (2 ^ 4 * 2 ^ 15) (2 ^ 2 * 2 ^ 12) rows = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hord : checkOrdSub (mkSmallLists 959 29 10 PLy) (rows.map (fun r => (r.x, r.ordSub))) = true := by decide +kernel
private def p2C0 : List (ℕ × ℕ × ℕ × ℕ) := [(878487179, 29640, 3054, 31747292), (858601893, 29302, 3021, 30984485), (840254676, 28988, 2991, 30284011), (823300121, 28694, 2963, 29637524), (807613892, 28419, 2930, 29019872), (793090672, 28162, 2908, 28474484), (779626341, 27922, 2885, 27962573), (767124322, 27698, 2859, 27474393), (755516576, 27487, 2841, 27039352), (744739605, 27290, 2826, 26640768), (734728904, 27106, 2810, 26265531), (725411399, 26934, 2792, 25907742), (716744112, 26773, 2775, 25575287), (708665255, 26621, 2756, 25256666), (701142053, 26480, 2746, 24981872), (694123510, 26347, 2732, 24712842), (687574324, 26222, 2719, 24462330), (681459668, 26105, 2706, 24226436), (675743689, 25996, 2696, 24011710), (670408337, 25893, 2686, 23809814)]
private def p2C1 : List (ℕ × ℕ × ℕ × ℕ) := [(665424048, 25796, 2677, 23622259), (660764374, 25706, 2669, 23448344), (656405983, 25621, 2659, 23279026), (652324878, 25541, 2650, 23121622), (648504130, 25466, 2646, 22986009), (644927893, 25396, 2638, 22848088), (641572930, 25330, 2631, 22719721), (638438804, 25268, 2626, 22604040), (635501309, 25210, 2619, 22489847), (632742281, 25155, 2614, 22386645), (630159497, 25103, 2608, 22286511), (627739866, 25055, 2604, 22197003), (625471437, 25010, 2600, 22112786), (623339105, 24967, 2595, 22030138), (621338025, 24927, 2593, 21959623), (619461870, 24889, 2588, 21885519), (617700855, 24854, 2586, 21822897), (616046297, 24821, 2582, 21758356), (614501103, 24790, 2579, 21700288), (613048895, 24760, 2576, 21645137)]
private def p2C2 : List (ℕ × ℕ × ℕ × ℕ) := [(611686823, 24733, 2574, 21595680), (610404741, 24707, 2573, 21551264), (609203523, 24683, 2570, 21504393), (608073593, 24660, 2568, 21462313), (607015407, 24638, 2567, 21425341), (606020111, 24618, 2565, 21387809), (605083962, 24599, 2564, 21354590), (604208100, 24581, 2563, 21323444), (603386958, 24564, 2562, 21294260), (590239534, 24295, 2538, 20805516)]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hp2C0 : checkP2 16 (2 ^ 16 - 1) (2 ^ 15 - 1) (2 ^ (15 + 4 - 1)) (buildTree 15 16 14 4 PLy) PLK p2C0 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hp2C1 : checkP2 16 (2 ^ 16 - 1) (2 ^ 15 - 1) (2 ^ (15 + 4 - 1)) (buildTree 15 16 14 4 PLy) PLK p2C1 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hp2C2 : checkP2 16 (2 ^ 16 - 1) (2 ^ 15 - 1) (2 ^ (15 + 4 - 1)) (buildTree 15 16 14 4 PLy) PLK p2C2 = true := by decide +kernel
private theorem hp2 : checkP2 16 (2 ^ 16 - 1) (2 ^ 15 - 1) (2 ^ (15 + 4 - 1)) (buildTree 15 16 14 4 PLy) PLK (rows.map (fun r => (r.x, r.K, r.nP2, r.p2fc))) = true := by
  have hsp : rows.map (fun r => (r.x, r.K, r.nP2, r.p2fc)) = p2C0 ++ p2C1 ++ p2C2 := by decide +kernel
  rw [hsp]
  simp only [checkP2_append, hp2C0, hp2C1, hp2C2, Bool.and_true]
private def eIC0 : List (ℕ × ℕ) := [(878487179, 3929402), (858601893, 3840304), (840254676, 3757862), (823300121, 3681485), (807613892, 3610657), (793090672, 3544901), (779626341, 3483912), (767124322, 3427042), (755516576, 3374374), (744739605, 3325351)]
private def eIC1 : List (ℕ × ℕ) := [(734728904, 3279571), (725411399, 3237134), (716744112, 3197509), (708665255, 3160708), (701142053, 3126239), (694123510, 3094072), (687574324, 3064019), (681459668, 3035841), (675743689, 3009624), (670408337, 2985076)]
private def eIC2 : List (ℕ × ℕ) := [(665424048, 2962122), (660764374, 2940751), (656405983, 2920476), (652324878, 2901797), (648504130, 2884178), (644927893, 2867646), (641572930, 2852274), (638438804, 2837717), (635501309, 2824116), (632742281, 2811377)]
private def eIC3 : List (ℕ × ℕ) := [(630159497, 2799484), (627739866, 2788288), (625471437, 2777712), (623339105, 2767884), (621338025, 2758635), (619461870, 2749878), (617700855, 2741733), (616046297, 2734178), (614501103, 2727028), (613048895, 2720213)]
private def eIC4 : List (ℕ × ℕ) := [(611686823, 2713928), (610404741, 2707938), (609203523, 2702363), (608073593, 2697157), (607015407, 2692195), (606020111, 2687548), (605083962, 2683185), (604208100, 2679166), (603386958, 2675309), (590239534, 2614170)]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem heIC0 : checkEasyI 13 (2 ^ 13 - 1) (2 ^ 12 - 1) (2 ^ (12 + 2 - 1)) (buildTree 12 13 4 2 PLe) (H2PackedRank.packed 0 13 14 PLe) Sps eIC0 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem heIC1 : checkEasyI 13 (2 ^ 13 - 1) (2 ^ 12 - 1) (2 ^ (12 + 2 - 1)) (buildTree 12 13 4 2 PLe) (H2PackedRank.packed 0 13 14 PLe) Sps eIC1 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem heIC2 : checkEasyI 13 (2 ^ 13 - 1) (2 ^ 12 - 1) (2 ^ (12 + 2 - 1)) (buildTree 12 13 4 2 PLe) (H2PackedRank.packed 0 13 14 PLe) Sps eIC2 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem heIC3 : checkEasyI 13 (2 ^ 13 - 1) (2 ^ 12 - 1) (2 ^ (12 + 2 - 1)) (buildTree 12 13 4 2 PLe) (H2PackedRank.packed 0 13 14 PLe) Sps eIC3 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem heIC4 : checkEasyI 13 (2 ^ 13 - 1) (2 ^ 12 - 1) (2 ^ (12 + 2 - 1)) (buildTree 12 13 4 2 PLe) (H2PackedRank.packed 0 13 14 PLe) Sps eIC4 = true := by decide +kernel
private theorem heI : checkEasyI 13 (2 ^ 13 - 1) (2 ^ 12 - 1) (2 ^ (12 + 2 - 1)) (buildTree 12 13 4 2 PLe) (H2PackedRank.packed 0 13 14 PLe) Sps (rows.map (fun r => (r.x, r.eI))) = true := by
  have hsp : rows.map (fun r => (r.x, r.eI)) = eIC0 ++ eIC1 ++ eIC2 ++ eIC3 ++ eIC4 := by decide +kernel
  rw [hsp]
  simp only [checkEasyI_append, heIC0, heIC1, heIC2, heIC3, heIC4, Bool.and_true]
private def midXs0 : List ℕ := [878487179, 858601893, 840254676, 823300121, 807613892, 793090672, 779626341, 767124322, 755516576, 744739605, 734728904, 725411399, 716744112, 708665255, 701142053, 694123510, 687574324, 681459668, 675743689, 670408337, 665424048]
private def midOut0 : List ℤ := [-36862652, -36031060, -35263651, -34554540, -33898699, -33291355, -32728135, -32205347, -31720093, -31269616, -30851013, -30461454, -30099117, -29761322, -29446747, -29153290, -28879459, -28623735, -28384788, -28161837, -27953494]
private def midS0C0 : List ℤ := [-14596324, -14471198, -14352118, -14239046, -14131832, -14029817, -13933280, -13842040, -13755612, -13674240, -13597481, -13524816, -13456519, -13392079, -13331203, -13273670, -13219438, -13168303, -13120147, -13074760, -13032033]
private def midS0C1 : List ℤ := [-21123154, -20857607, -20607735, -20372484, -20151484, -19943693, -19748456, -19565390, -19393094, -19230768, -19078332, -18934897, -18800357, -18673566, -18554195, -18442048, -18336611, -18237436, -18144027, -18056496, -17974167]
private def midS0C2 : List ℤ := [-27295713, -26865150, -26462334, -26085594, -25734557, -25406344, -25099134, -24810279, -24540649, -24288598, -24053212, -23832349, -23625617, -23432272, -23251481, -23081652, -22922315, -22772681, -22632184, -22500533, -22377003]
private def midS0C3 : List ℤ := [-32413483, -31825944, -31278408, -30768784, -30292427, -29847792, -29432763, -29045363, -28683102, -28345168, -28029474, -27734948, -27459542, -27202394, -26962561, -26738371, -26528694, -26332073, -26147595, -25974736, -25812957]
private def midS0C4 : List ℤ := [-36791158, -35980231, -35229768, -34533009, -33887134, -33287680, -32727817, -32205347, -31720093, -31269616, -30851013, -30461454, -30099117, -29761322, -29446747, -29153290, -28879459, -28623735, -28384788, -28161837, -27953494]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C0 : batchRunF 878487179 959 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs0 midPats14 1 0 (List.replicate 21 0) = midS0C0 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C1 : batchRunF 878487179 959 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs0 midPats14 1 16384 midS0C0 = midS0C1 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C2 : batchRunF 878487179 959 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs0 midPats14 2 32768 midS0C1 = midS0C2 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C3 : batchRunF 878487179 959 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs0 midPats14 4 65536 midS0C2 = midS0C3 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C4 : batchRunF 878487179 959 16 17 (2 ^ 17 - 1) (repMask 16 17) (periodic 17 16) PLm NLm RLm midXs0 midPats16 4 131072 midS0C3 = midS0C4 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C5 : batchRunF 878487179 959 16 17 (2 ^ 17 - 1) (repMask 16 17) (periodic 17 16) PLm NLm RLm midXs0 midPats16 1 393216 midS0C4 = midOut0 := by decide +kernel
private theorem hmidS0 : StateM midXs0 959 173 29 458752 PLy midPats16 midOut0 := by
  have hxmax_s : ∀ x ∈ midXs0, x ≤ 878487179 := by decide
  have hst0 := stateM_zero midXs0 959 173 29 PLy midPats14
  rw [show midXs0.length = 21 by decide] at hst0
  have hst1 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 1 0 _ hst0
  rw [hmidS0C0] at hst1
  rw [show 0 + 1 * 2 ^ 14 = 16384 by decide] at hst1
  have hst2 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 1 16384 _ hst1
  rw [hmidS0C1] at hst2
  rw [show 16384 + 1 * 2 ^ 14 = 32768 by decide] at hst2
  have hst3 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 2 32768 _ hst2
  rw [hmidS0C2] at hst3
  rw [show 32768 + 2 * 2 ^ 14 = 65536 by decide] at hst3
  have hst4 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 4 65536 _ hst3
  rw [hmidS0C3] at hst4
  rw [show 65536 + 4 * 2 ^ 14 = 131072 by decide] at hst4
  have hsw4 := stateM_switch_pats (pats_map_fst_eq (2 ^ 14) 15 (2 ^ 16) 17 midPrimes) hst4
  have hst5 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov16 4 131072 _ hsw4
  rw [hmidS0C4] at hst5
  rw [show 131072 + 4 * 2 ^ 16 = 393216 by decide] at hst5
  have hst6 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov16 1 393216 _ hst5
  rw [hmidS0C5] at hst6
  simpa only [show 393216 + 1 * 2 ^ 16 = 458752 by decide] using hst6
private def midXs1 : List ℕ := [660764374, 656405983, 652324878, 648504130, 644927893, 641572930, 638438804, 635501309, 632742281, 630159497, 627739866, 625471437, 623339105, 621338025, 619461870, 617700855, 616046297, 614501103, 613048895, 611686823, 610404741]
private def midOut1 : List ℤ := [-27758733, -27576618, -27405877, -27246188, -27096600, -26956488, -26825410, -26702493, -26587293, -26479286, -26378088, -26283353, -26194061, -26110434, -26032141, -25958385, -25889291, -25824671, -25764042, -25707000, -25653527]
private def midS1C0 : List ℤ := [-12991659, -12953772, -12917843, -12884096, -12852244, -12822217, -12793968, -12767333, -12742448, -12718951, -12696849, -12676124, -12656457, -12637927, -12620579, -12604138, -12588667, -12574143, -12560501, -12547514, -12535450]
private def midS1C1 : List ℤ := [-17896773, -17824180, -17755730, -17691423, -17630937, -17574074, -17520704, -17470510, -17423330, -17378852, -17337147, -17297972, -17260890, -17226072, -17193470, -17162649, -17133797, -17106788, -17081491, -17057550, -17035215]
private def midS1C2 : List ℤ := [-22261284, -22152853, -22050796, -21955229, -21865710, -21781866, -21703215, -21629215, -21559596, -21494170, -21432722, -21375213, -21320873, -21269830, -21222137, -21177044, -21134748, -21095115, -21057888, -21022755, -20989901]
private def midS1C3 : List ℤ := [-25661203, -25519171, -25385468, -25259882, -25142080, -25031497, -24927861, -24830654, -24739516, -24653735, -24573222, -24497896, -24426846, -24360311, -24297913, -24238971, -24183766, -24132107, -24083682, -24038059, -23995335]
private def midS1C4 : List ℤ := [-27758733, -27576618, -27405877, -27246188, -27096600, -26956488, -26825410, -26702493, -26587293, -26479286, -26378088, -26283353, -26194061, -26110434, -26032141, -25958385, -25889291, -25824671, -25764042, -25707000, -25653527]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS1C0 : batchRunF 660764374 959 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs1 midPats14 1 0 (List.replicate 21 0) = midS1C0 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS1C1 : batchRunF 660764374 959 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs1 midPats14 1 16384 midS1C0 = midS1C1 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS1C2 : batchRunF 660764374 959 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs1 midPats14 2 32768 midS1C1 = midS1C2 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS1C3 : batchRunF 660764374 959 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs1 midPats14 4 65536 midS1C2 = midS1C3 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS1C4 : batchRunF 660764374 959 16 17 (2 ^ 17 - 1) (repMask 16 17) (periodic 17 16) PLm NLm RLm midXs1 midPats16 4 131072 midS1C3 = midS1C4 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS1C5 : batchRunF 660764374 959 16 17 (2 ^ 17 - 1) (repMask 16 17) (periodic 17 16) PLm NLm RLm midXs1 midPats16 1 393216 midS1C4 = midOut1 := by decide +kernel
private theorem hmidS1 : StateM midXs1 959 173 29 458752 PLy midPats16 midOut1 := by
  have hxmax_s : ∀ x ∈ midXs1, x ≤ 660764374 := by decide
  have hst0 := stateM_zero midXs1 959 173 29 PLy midPats14
  rw [show midXs1.length = 21 by decide] at hst0
  have hst1 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 1 0 _ hst0
  rw [hmidS1C0] at hst1
  rw [show 0 + 1 * 2 ^ 14 = 16384 by decide] at hst1
  have hst2 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 1 16384 _ hst1
  rw [hmidS1C1] at hst2
  rw [show 16384 + 1 * 2 ^ 14 = 32768 by decide] at hst2
  have hst3 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 2 32768 _ hst2
  rw [hmidS1C2] at hst3
  rw [show 32768 + 2 * 2 ^ 14 = 65536 by decide] at hst3
  have hst4 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 4 65536 _ hst3
  rw [hmidS1C3] at hst4
  rw [show 65536 + 4 * 2 ^ 14 = 131072 by decide] at hst4
  have hsw4 := stateM_switch_pats (pats_map_fst_eq (2 ^ 14) 15 (2 ^ 16) 17 midPrimes) hst4
  have hst5 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov16 4 131072 _ hsw4
  rw [hmidS1C4] at hst5
  rw [show 131072 + 4 * 2 ^ 16 = 393216 by decide] at hst5
  have hst6 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov16 1 393216 _ hst5
  rw [hmidS1C5] at hst6
  simpa only [show 393216 + 1 * 2 ^ 16 = 458752 by decide] using hst6
private def midXs2 : List ℕ := [609203523, 608073593, 607015407, 606020111, 605083962, 604208100, 603386958, 590239534]
private def midOut2 : List ℤ := [-25603217, -25555991, -25511816, -25470200, -25431124, -25394492, -25360072, -24810376]
private def midS2C0 : List ℤ := [-12524004, -12513257, -12503148, -12493696, -12484769, -12476331, -12468526, -12340898]
private def midS2C1 : List ℤ := [-17014107, -16994255, -16975637, -16958136, -16941648, -16926132, -16911630, -16677254]
private def midS2C2 : List ℤ := [-20958928, -20929851, -20902609, -20876999, -20852903, -20830275, -20809015, -20466845]
private def midS2C3 : List ℤ := [-23955013, -23917128, -23881649, -23848247, -23816873, -23787469, -23759814, -23316946]
private def midS2C4 : List ℤ := [-25603217, -25555991, -25511816, -25470200, -25431124, -25394492, -25360072, -24810376]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS2C0 : batchRunF 609203523 959 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs2 midPats14 1 0 (List.replicate 8 0) = midS2C0 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS2C1 : batchRunF 609203523 959 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs2 midPats14 1 16384 midS2C0 = midS2C1 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS2C2 : batchRunF 609203523 959 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs2 midPats14 2 32768 midS2C1 = midS2C2 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS2C3 : batchRunF 609203523 959 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs2 midPats14 4 65536 midS2C2 = midS2C3 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS2C4 : batchRunF 609203523 959 16 17 (2 ^ 17 - 1) (repMask 16 17) (periodic 17 16) PLm NLm RLm midXs2 midPats16 4 131072 midS2C3 = midS2C4 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS2C5 : batchRunF 609203523 959 16 17 (2 ^ 17 - 1) (repMask 16 17) (periodic 17 16) PLm NLm RLm midXs2 midPats16 1 393216 midS2C4 = midOut2 := by decide +kernel
private theorem hmidS2 : StateM midXs2 959 173 29 458752 PLy midPats16 midOut2 := by
  have hxmax_s : ∀ x ∈ midXs2, x ≤ 609203523 := by decide
  have hst0 := stateM_zero midXs2 959 173 29 PLy midPats14
  rw [show midXs2.length = 8 by decide] at hst0
  have hst1 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 1 0 _ hst0
  rw [hmidS2C0] at hst1
  rw [show 0 + 1 * 2 ^ 14 = 16384 by decide] at hst1
  have hst2 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 1 16384 _ hst1
  rw [hmidS2C1] at hst2
  rw [show 16384 + 1 * 2 ^ 14 = 32768 by decide] at hst2
  have hst3 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 2 32768 _ hst2
  rw [hmidS2C2] at hst3
  rw [show 32768 + 2 * 2 ^ 14 = 65536 by decide] at hst3
  have hst4 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 4 65536 _ hst3
  rw [hmidS2C3] at hst4
  rw [show 65536 + 4 * 2 ^ 14 = 131072 by decide] at hst4
  have hsw4 := stateM_switch_pats (pats_map_fst_eq (2 ^ 14) 15 (2 ^ 16) 17 midPrimes) hst4
  have hst5 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov16 4 131072 _ hsw4
  rw [hmidS2C4] at hst5
  rw [show 131072 + 4 * 2 ^ 16 = 393216 by decide] at hst5
  have hst6 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov16 1 393216 _ hst5
  rw [hmidS2C5] at hst6
  simpa only [show 393216 + 1 * 2 ^ 16 = 458752 by decide] using hst6
private theorem hmid : StateM (rows.map LmoRow.x) 959 173 29 458752 PLy midPats16 (rows.map LmoRow.mid) := by
  have hxs_eq : rows.map LmoRow.x = midXs0 ++ midXs1 ++ midXs2 := by decide +kernel
  have hmd_eq : rows.map LmoRow.mid = midOut0 ++ midOut1 ++ midOut2 := by decide +kernel
  rw [hxs_eq, hmd_eq]
  exact stateM_append (stateM_append (hmidS0) hmidS1) hmidS2
theorem all_exact : ∀ r ∈ rows, Nat.primeCounting r.x = r.piVal := by
  refine lmo_rows_sound (by decide) (by decide) (by decide) (by decide) hPLy hPLe hpiY ?_ (by decide) (by decide) (by decide) hPLK_sort hPLK_mem (by decide) (by decide) rfl hSps_sort hSps_mem hcov16 hmeta hord hp2 heI hmid
  intro m hm; by_contra hc; push Not at hc; nlinarith
end B1

private def allRows : List LmoRow := B0.rows ++ B1.rows
private theorem hlmo_all : ∀ r ∈ allRows, Nat.primeCounting r.x = r.piVal := by
  intro r hr
  unfold allRows at hr
  simp only [List.mem_append] at hr
  rcases hr with h0 | h1
  · exact B0.all_exact r h0
  · exact B1.all_exact r h1

private noncomputable def PLw : List ℕ := primes 24699
private theorem hPLw : PrimeList 24699 PLw := by unfold PLw; exact primes_ok (by decide) (by decide)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hpiKw : Nat.primeCounting 24699 = 2735 := by rw [primeCount_list hPLw]; decide +kernel
private theorem hfc0 : Fc 24700 295119767 = 30838688 := by
  have hpi0 : Nat.primeCounting 590239534 = 30841422 := B1.all_exact ⟨590239534, 24295, 2538, 20805516, 21000240, 2614170, -24810376, 30841422⟩ (by simp [B1.rows])
  have h := fc_from_pi (z := 590239534) (k := 24700) (a := 295119767) (b := 24699) (by decide) (by decide) (by decide) (by decide) rfl hpi0 hpiKw
  simpa using h

private def winC0 : List (List (ℕ × ℕ) × ℕ) := [
  ([(510, 30838734), (529, 30838735), (539, 30838737), (548, 30838738), (567, 30838739), (615, 30838741), (653, 30838746), (719, 30838750), (786, 30838757), (843, 30838764), (900, 30838770), (985, 30838776), (1090, 30838785), (1213, 30838796), (1375, 30838809), (1546, 30838826), (1717, 30838844), (1850, 30838862), (1983, 30838876), (2192, 30838890), (2420, 30838912), (2648, 30838936), (2866, 30838960), (3151, 30838983), (3398, 30839013), (3626, 30839039), (3911, 30839063), (4253, 30839093), (4605, 30839129), (4985, 30839166), (5469, 30839206), (6011, 30839257), (6552, 30839314), (7227, 30839371), (7882, 30839442), (8595, 30839511), (9288, 30839586), (10010, 30839659), (10770, 30839735), (11578, 30839815), (12433, 30839900), (13383, 30839990), (14352, 30840090), (15378, 30840192), (16375, 30840300), (17458, 30840405), (18636, 30840519), (19729, 30840643), (20859, 30840758), (22037, 30840877), (23139, 30841001), (24222, 30841117), (25343, 30841231), (26502, 30841349), (27737, 30841471), (29029, 30841601), (30350, 30841737), (31670, 30841876), (33171, 30842015), (34720, 30842173), (36344, 30842336), (38045, 30842507), (39736, 30842686), (41541, 30842864), (43555, 30843054), (45901, 30843266), (48504, 30843513), (51259, 30843787), (54432, 30844077), (57776, 30844411), (61529, 30844763), (65509, 30845158), (69509, 30845577), (73955, 30845998), (78581, 30846466), (83417, 30846953), (88889, 30847462), (94978, 30848038), (101381, 30848679), (108402, 30849353), (115422, 30850092), (123003, 30850831), (130888, 30851629), (139096, 30852459), (147599, 30853323), (156415, 30854218), (165620, 30855146), (175605, 30856115), (186121, 30857166), (197189, 30858273), (209320, 30859438), (222231, 30860715), (235806, 30862074), (249990, 30863503), (265294, 30864996), (281986, 30866607), (299399, 30868364), (317801, 30870197), (336829, 30872134), (356846, 30874137), (377869, 30876244), (400118, 30878457), (423783, 30880799), (448834, 30883290), (475605, 30885927), (503792, 30888745)], 30890777),
  ([(9438, 30891712), (41235, 30894863), (75121, 30898210), (111345, 30901777), (149829, 30905590), (190356, 30909641), (233258, 30913907), (278051, 30918423), (325959, 30923138), (376889, 30928181), (431210, 30933542), (488846, 30939260)], 30942780),
  ([(25558, 30945327), (90642, 30951748), (161075, 30958599), (235603, 30966013), (315013, 30973858), (399772, 30982217), (491466, 30991139)], 30994402),
  ([(63888, 31000791), (166735, 31010971), (275368, 31021797), (389672, 31033232), (511595, 31045264)], 31046511),
  ([(117286, 31058098), (255596, 31071780), (401773, 31086339)], 31098441),
  ([(32933, 31101726), (197122, 31118089), (370383, 31135372)], 31150631),
  ([(30613, 31153610), (226247, 31173033), (434287, 31193626)], 31202359),
  ([(132594, 31215525), (370588, 31238956)], 31254254),
  ([(98382, 31264008), (367042, 31290543)], 31306033),
  ([(129645, 31318823), (433920, 31349022)], 31357964),
  ([(232898, 31381051)], 31409923),
  ([(52491, 31415079), (418194, 31451277)], 31461766)
]
private def winBlks : List (List (ℕ × ℕ) × ℕ) := winC0
private def winQs : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (11, 418194, 31451277, 602610257, 31454011),
  (11, 52491, 31415079, 601878852, 31417813),
  (10, 232898, 31381051, 601191090, 31383785),
  (9, 433920, 31349022, 600544558, 31351756),
  (9, 129645, 31318823, 599936007, 31321557),
  (8, 367042, 31290543, 599362226, 31293277),
  (8, 98382, 31264008, 598824906, 31266742),
  (7, 370588, 31238956, 598320741, 31241690),
  (7, 132594, 31215525, 597844753, 31218259),
  (6, 434287, 31193626, 597399564, 31196360),
  (6, 226247, 31173033, 596983483, 31175767),
  (6, 30613, 31153610, 596592216, 31156344),
  (5, 370383, 31135372, 596223179, 31138106),
  (5, 197122, 31118089, 595876657, 31120823),
  (5, 32933, 31101726, 595548280, 31104460),
  (4, 401773, 31086339, 595237383, 31089073),
  (4, 255596, 31071780, 594945030, 31074514),
  (4, 117286, 31058098, 594668409, 31060832),
  (3, 511595, 31045264, 594408451, 31047998),
  (3, 389672, 31033232, 594164605, 31035966),
  (3, 275368, 31021797, 593935997, 31024531),
  (3, 166735, 31010971, 593718732, 31013705),
  (3, 63888, 31000791, 593513038, 31003525),
  (2, 491466, 30991139, 593319618, 30993873),
  (2, 399772, 30982217, 593136230, 30984951),
  (2, 315013, 30973858, 592966712, 30976592),
  (2, 235603, 30966013, 592807891, 30968747),
  (2, 161075, 30958599, 592658836, 30961333),
  (2, 90642, 30951748, 592517970, 30954482),
  (2, 25558, 30945327, 592387801, 30948061),
  (1, 488846, 30939260, 592265802, 30941994),
  (1, 431210, 30933542, 592150529, 30936276),
  (1, 376889, 30928181, 592041887, 30930915),
  (1, 325959, 30923138, 591940028, 30925872),
  (1, 278051, 30918423, 591844211, 30921157),
  (1, 233258, 30913907, 591754626, 30916641),
  (1, 190356, 30909641, 591668822, 30912375),
  (1, 149829, 30905590, 591587768, 30908324),
  (1, 111345, 30901777, 591510799, 30904511),
  (1, 75121, 30898210, 591438352, 30900944),
  (1, 41235, 30894863, 591370579, 30897597),
  (1, 9438, 30891712, 591306986, 30894446),
  (0, 503792, 30888745, 591247117, 30891479),
  (0, 475605, 30885927, 591190744, 30888661),
  (0, 448834, 30883290, 591137202, 30886024),
  (0, 423783, 30880799, 591087099, 30883533),
  (0, 400118, 30878457, 591039770, 30881191),
  (0, 377869, 30876244, 590995272, 30878978),
  (0, 356846, 30874137, 590953225, 30876871),
  (0, 336829, 30872134, 590913192, 30874868),
  (0, 317801, 30870197, 590875135, 30872931),
  (0, 299399, 30868364, 590838332, 30871098),
  (0, 281986, 30866607, 590803505, 30869341),
  (0, 265294, 30864996, 590770122, 30867730),
  (0, 249990, 30863503, 590739513, 30866237),
  (0, 235806, 30862074, 590711146, 30864808),
  (0, 222231, 30860715, 590683995, 30863449),
  (0, 209320, 30859438, 590658174, 30862172),
  (0, 197189, 30858273, 590633911, 30861007),
  (0, 186121, 30857166, 590611776, 30859900),
  (0, 175605, 30856115, 590590743, 30858849),
  (0, 165620, 30855146, 590570774, 30857880),
  (0, 156415, 30854218, 590552363, 30856952),
  (0, 147599, 30853323, 590534731, 30856057),
  (0, 139096, 30852459, 590517726, 30855193),
  (0, 130888, 30851629, 590501310, 30854363),
  (0, 123003, 30850831, 590485540, 30853565),
  (0, 115422, 30850092, 590470378, 30852826),
  (0, 108402, 30849353, 590456337, 30852087),
  (0, 101381, 30848679, 590442296, 30851413),
  (0, 94978, 30848038, 590429490, 30850772),
  (0, 88889, 30847462, 590417311, 30850196),
  (0, 83417, 30846953, 590406367, 30849687),
  (0, 78581, 30846466, 590396696, 30849200),
  (0, 73955, 30845998, 590387443, 30848732),
  (0, 69509, 30845577, 590378551, 30848311),
  (0, 65509, 30845158, 590370552, 30847892),
  (0, 61529, 30844763, 590362591, 30847497),
  (0, 57776, 30844411, 590355086, 30847145),
  (0, 54432, 30844077, 590348398, 30846811),
  (0, 51259, 30843787, 590342052, 30846521),
  (0, 48504, 30843513, 590336542, 30846247),
  (0, 45901, 30843266, 590331336, 30846000),
  (0, 43555, 30843054, 590326643, 30845788),
  (0, 41541, 30842864, 590322615, 30845598),
  (0, 39736, 30842686, 590319005, 30845420),
  (0, 38045, 30842507, 590315623, 30845241),
  (0, 36344, 30842336, 590312222, 30845070),
  (0, 34720, 30842173, 590308973, 30844907),
  (0, 33171, 30842015, 590305876, 30844749),
  (0, 31670, 30841876, 590302874, 30844610),
  (0, 30350, 30841737, 590300233, 30844471),
  (0, 29029, 30841601, 590297592, 30844335),
  (0, 27737, 30841471, 590295008, 30844205),
  (0, 26502, 30841349, 590292538, 30844083),
  (0, 25343, 30841231, 590290220, 30843965),
  (0, 24222, 30841117, 590287978, 30843851),
  (0, 23139, 30841001, 590285812, 30843735),
  (0, 22037, 30840877, 590283608, 30843611),
  (0, 20859, 30840758, 590281252, 30843492),
  (0, 19729, 30840643, 590278991, 30843377),
  (0, 18636, 30840519, 590276806, 30843253),
  (0, 17458, 30840405, 590274450, 30843139),
  (0, 16375, 30840300, 590272284, 30843034),
  (0, 15378, 30840192, 590270289, 30842926),
  (0, 14352, 30840090, 590268237, 30842824),
  (0, 13383, 30839990, 590266299, 30842724),
  (0, 12433, 30839900, 590264399, 30842634),
  (0, 11578, 30839815, 590262689, 30842549),
  (0, 10770, 30839735, 590261074, 30842469),
  (0, 10010, 30839659, 590259554, 30842393),
  (0, 9288, 30839586, 590258110, 30842320),
  (0, 8595, 30839511, 590256723, 30842245),
  (0, 7882, 30839442, 590255298, 30842176),
  (0, 7227, 30839371, 590253987, 30842105),
  (0, 6552, 30839314, 590252638, 30842048),
  (0, 6011, 30839257, 590251555, 30841991),
  (0, 5469, 30839206, 590250472, 30841940),
  (0, 4985, 30839166, 590249503, 30841900),
  (0, 4605, 30839129, 590248743, 30841863),
  (0, 4253, 30839093, 590248040, 30841827),
  (0, 3911, 30839063, 590247356, 30841797),
  (0, 3626, 30839039, 590246786, 30841773),
  (0, 3398, 30839013, 590246330, 30841747),
  (0, 3151, 30838983, 590245836, 30841717),
  (0, 2866, 30838960, 590245266, 30841694),
  (0, 2648, 30838936, 590244829, 30841670),
  (0, 2420, 30838912, 590244373, 30841646),
  (0, 2192, 30838890, 590243917, 30841624),
  (0, 1983, 30838876, 590243499, 30841610),
  (0, 1850, 30838862, 590243233, 30841596),
  (0, 1717, 30838844, 590242967, 30841578),
  (0, 1546, 30838826, 590242625, 30841560),
  (0, 1375, 30838809, 590242283, 30841543),
  (0, 1213, 30838796, 590241960, 30841530),
  (0, 1090, 30838785, 590241713, 30841519),
  (0, 985, 30838776, 590241504, 30841510),
  (0, 900, 30838770, 590241333, 30841504),
  (0, 843, 30838764, 590241219, 30841498),
  (0, 786, 30838757, 590241105, 30841491),
  (0, 719, 30838750, 590240972, 30841484),
  (0, 653, 30838746, 590240839, 30841480),
  (0, 615, 30838741, 590240763, 30841475),
  (0, 567, 30838739, 590240668, 30841473),
  (0, 548, 30838738, 590240630, 30841472),
  (0, 539, 30838737, 590240611, 30841471),
  (0, 529, 30838735, 590240592, 30841469),
  (0, 510, 30838734, 590240554, 30841468)
]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hwinC0 : checkWinBlocks (primePats 524288 PLw) 295119767 30838688 winC0 = true := by decide +kernel
private theorem hwin_blks : checkWinBlocks (primePats 524288 PLw) 295119767 30838688 winBlks = true := by
  unfold winBlks
  exact hwinC0
private theorem hwin_qs : checkWinQueries 24700 2735 295119767 winBlks winQs = true := by decide +kernel
private def chain : List (ℕ × ℕ) :=
  (allRows.take 64).map (fun r => (r.x, r.piVal)) ++ winQs.map (fun e => (e.2.2.2.1, e.2.2.2.2))
private theorem hchain : checkChain 19 80395293 chain 30841468 = true := by decide +kernel
theorem bound : (bstep 19)^[850] 1748116320731 ≤ 30841468 := by
  have hp1 : ChebUB.chebIter 19 125 1748116320731 ≤ 80395293 := by
    exact le_of_eq (by decide +kernel : ChebUB.chebIter 19 125 1748116320731 = 80395293)
  have hwin_all := checkWinQueries_sound (k := 24700) (piKw := 2735) (A := 295119767) (base := 30838688) (by decide) hPLw hpiKw winBlks hfc0 hwin_blks winQs hwin_qs
  have hall : ∀ e ∈ chain, Nat.primeCounting e.1 ≤ e.2 := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h1
      exact le_of_eq (hlmo_all r (List.mem_of_mem_take hr))
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h2
      exact le_of_eq (hwin_all w hw)
  have hsteps : 125 + chain.length ≤ 850 := by decide +kernel
  exact backward_trap hsteps hp1 hall hchain
end Slope19

namespace Slope20
open Finset H2Phi H2Seg H2Pop H2Count H2SegG H2Glue H2Enum H2Lmo H2Masks H2Primes H2SegT H2PackedRank H2TargetOrd H2Levels H2Assemble
open BatchUtil BatchTree BatchOrdSmall BatchP2EasyI BatchMiddle BatchAssemble WindowSieve BackwardTraj

private theorem stateM_append {xs1 xs2 : List ℕ} {y Re s A : ℕ} {PL : List ℕ} {pats : List (ℕ × ℕ)}
    {a1 a2 : List ℤ} (h1 : StateM xs1 y Re s A PL pats a1) (h2 : StateM xs2 y Re s A PL pats a2) :
    StateM (xs1 ++ xs2) y Re s A PL pats (a1 ++ a2) := by
  refine ⟨by simp [h1.hlen, h2.hlen], fun i hi => ?_⟩
  by_cases hlt : i < xs1.length
  · have hlt' : i < a1.length := by rw [h1.hlen]; exact hlt
    simp [List.getElem_append_left, hlt, hlt', h1.heq i hlt]
  · have hge : xs1.length ≤ i := Nat.le_of_not_lt hlt
    have hge' : a1.length ≤ i := by rw [h1.hlen]; exact hge
    have hi2 : i - xs1.length < xs2.length := by rw [List.length_append] at hi; omega
    simpa [List.getElem_append_right, hge, hge', h1.hlen] using h2.heq (i - xs1.length) hi2

namespace B0
def rows : List LmoRow := [
  ⟨4229815887, 65038, 6242, 141250879, 111220588, 18115021, -192772484, 200341872⟩,
  ⟨4012412247, 63344, 6090, 133604112, 105504126, 17183932, -182891580, 190522876⟩,
  ⟨3816032327, 61775, 5958, 126764534, 100340425, 16338643, -173966593, 181633243⟩,
  ⟨3638239667, 60318, 5830, 120553918, 95665443, 15569797, -165885862, 173564804⟩,
  ⟨3476870887, 58965, 5703, 114881892, 91422362, 14868732, -158552116, 166226529⟩,
  ⟨3330105387, 57708, 5588, 109751181, 87563236, 14229144, -151882628, 159539748⟩,
  ⟨3196369767, 56537, 5479, 105074116, 84046721, 13644271, -145805404, 153434995⟩,
  ⟨3074274707, 55447, 5373, 100787810, 80836301, 13108650, -140257223, 147851870⟩,
  ⟨2962612207, 54430, 5282, 96917150, 77900195, 12617242, -135183314, 142736259⟩,
  ⟨2860299987, 53482, 5196, 93371061, 75209969, 12166154, -130534210, 138041333⟩,
  ⟨2766401467, 52597, 5115, 90118669, 72740969, 11750678, -126267581, 133724984⟩,
  ⟨2680074487, 51770, 5041, 87140744, 70471062, 11368255, -122345202, 129752391⟩,
  ⟨2600622627, 50997, 4966, 84375099, 68381892, 11015340, -118735458, 126090907⟩,
  ⟨2527392947, 50274, 4904, 81871468, 66456353, 10689334, -115407611, 122709145⟩,
  ⟨2459757707, 49596, 4837, 79517761, 64677924, 10387882, -112334284, 119583287⟩,
  ⟨2397240547, 48962, 4776, 77353630, 63034060, 10108848, -109493579, 116690588⟩,
  ⟨2339386567, 48368, 4719, 75353904, 61512841, 9850200, -106864742, 114010974⟩,
  ⟨2285794287, 47810, 4673, 73539281, 60103660, 9610411, -104429484, 111525330⟩
]
private def PLm : ℕ := 0x4040804e202422a0c04268284662862004462262240026040068c2e22aac808682cae8a26446a044864640288e2e08a444c0c48acc8e40242a0ac2a6ea0468cc0284006a2080a80ce20080408c84a22486060c8a088644e26422ca240c0e6440a0c488006a08cc6a22c0cc84a2602480a660c8ec6a284a84082000e24c0480020a4a824648686c6a0c0acc262222642a44468e0200842a8884ec4620824480428c6ca8422ec8880440a48628028042ee66e040a860042c806e0620cc88400e8e42422468840ce0460c442
private def NLm : ℕ := 0x8e2e2e804ec0c84c2aac0684808c60cae8a8480c8a8cc8e2c8842c0c440246486420044c08280e8a68a0aa0460c0260a8a0e22202060a64284c4284000e086226c2ace00466a04a20c6c0e8a626248c860e84220c668200888cc244aa2400aa6000846ce04a60284c422206a480e82480886220080c6242ac68ee40880ea6c6ca48424a0a280820440a40248c4888844aa2820ccee42c0646a0228864c0a62a02080462c800246e22a4868842c2e8c00800aac46864a824a00e0c80066ae20208c2cc28208e20e08a28ac
private def RLm : ℕ := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
private noncomputable def PLy : List ℕ := primes 1619
private noncomputable def PLe : List ℕ := PLy.filter (fun p => Nat.ble p 255)
private noncomputable def Sps : List ℕ := PLy.filter (fun p => decide (256 ≤ p))
private noncomputable def PLK : List ℕ := (primesBigS 32535 257 65037 15).filter (fun p => decide (1619 < p))
private noncomputable def midPrimes : List ℕ := PLy.filter (fun p => decide (3 ≤ p ∧ p < 256))
private noncomputable def midPats14 : List (ℕ × ℕ) := H2PackedRank.pats (2 ^ 14) 15 midPrimes
private noncomputable def midPats16 : List (ℕ × ℕ) := H2PackedRank.pats (2 ^ 16) 17 midPrimes
private theorem hPLy : PrimeList 1619 PLy := by unfold PLy; exact primes_ok (by decide) (by decide)
private theorem hPLe : PrimeList 255 PLe := by unfold PLe; exact BatchUtil.primeList_filter hPLy (by decide)
private theorem hPLy_sort : PLy.Pairwise (· < ·) := (incFrom_spec PLy 0 (by decide +kernel)).2
private theorem hSps_sort : Sps.Pairwise (· < ·) := by unfold Sps; exact hPLy_sort.filter _
private theorem hSps_mem : ∀ p, p ∈ Sps ↔ p.Prime ∧ 256 ≤ p ∧ p ≤ 1619 := by
  intro p; simp only [Sps, List.mem_filter, hPLy.mem, decide_eq_true_eq]; tauto
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hPLK_sort : PLK.Pairwise (· < ·) := (incFrom_spec PLK 0 (by decide +kernel)).2
private theorem hPLK_mem : ∀ p, p ∈ PLK ↔ p.Prime ∧ 1619 < p ∧ p < 65038 := by
  have hbase : PrimeList 65037 (primesBigS 32535 257 65037 15) := primesBigS_ok (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  intro p; simp only [PLK, List.mem_filter, hbase.mem, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, h2⟩
private theorem hpiY : Nat.primeCounting 1619 = 256 := by rw [primeCount_list hPLy]; decide +kernel
private theorem hPLm : PLm = posMask 1619 39 PLy := by decide +kernel
private theorem hNLm : NLm = negMask 1619 39 PLy := by decide +kernel
private theorem hRLm : RLm = prior 1619 3 PLy := by decide +kernel
private theorem hcov14 : CoversPats 3 256 (2 ^ 14) 15 midPats14 := by unfold midPats14 midPrimes; exact coversPats_of_primes hPLy hPLy_sort (by decide)
private theorem hcov16 : CoversPats 3 256 (2 ^ 16) 17 midPats16 := by unfold midPats16 midPrimes; exact coversPats_of_primes hPLy hPLy_sort (by decide)
private theorem hmeta : checkLmoMeta 1619 256 256 4229815887 65038 1310720 (40 * 2 ^ 15) (2 ^ 6 * 2 ^ 15) (2 ^ 3 * 2 ^ 12) rows = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hord : checkOrdSub (mkSmallLists 1619 39 11 PLy) (rows.map (fun r => (r.x, r.ordSub))) = true := by decide +kernel
private def p2C0 : List (ℕ × ℕ × ℕ × ℕ) := [(4229815887, 65038, 6242, 141250879), (4012412247, 63344, 6090, 133604112), (3816032327, 61775, 5958, 126764534), (3638239667, 60318, 5830, 120553918), (3476870887, 58965, 5703, 114881892), (3330105387, 57708, 5588, 109751181), (3196369767, 56537, 5479, 105074116), (3074274707, 55447, 5373, 100787810), (2962612207, 54430, 5282, 96917150), (2860299987, 53482, 5196, 93371061), (2766401467, 52597, 5115, 90118669), (2680074487, 51770, 5041, 87140744), (2600622627, 50997, 4966, 84375099), (2527392947, 50274, 4904, 81871468), (2459757707, 49596, 4837, 79517761), (2397240547, 48962, 4776, 77353630), (2339386567, 48368, 4719, 75353904), (2285794287, 47810, 4673, 73539281)]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hp2C0 : checkP2 16 (2 ^ 16 - 1) (2 ^ 15 - 1) (2 ^ (15 + 6 - 1)) (buildTree 15 16 40 6 PLy) PLK p2C0 = true := by decide +kernel
private theorem hp2 : checkP2 16 (2 ^ 16 - 1) (2 ^ 15 - 1) (2 ^ (15 + 6 - 1)) (buildTree 15 16 40 6 PLy) PLK (rows.map (fun r => (r.x, r.K, r.nP2, r.p2fc))) = true := by
  have hsp : rows.map (fun r => (r.x, r.K, r.nP2, r.p2fc)) = p2C0 := by decide +kernel
  rw [hsp]
  exact hp2C0
private def eIC0 : List (ℕ × ℕ) := [(4229815887, 18115021), (4012412247, 17183932), (3816032327, 16338643), (3638239667, 15569797), (3476870887, 14868732), (3330105387, 14229144), (3196369767, 13644271), (3074274707, 13108650), (2962612207, 12617242), (2860299987, 12166154)]
private def eIC1 : List (ℕ × ℕ) := [(2766401467, 11750678), (2680074487, 11368255), (2600622627, 11015340), (2527392947, 10689334), (2459757707, 10387882), (2397240547, 10108848), (2339386567, 9850200), (2285794287, 9610411)]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem heIC0 : checkEasyI 13 (2 ^ 13 - 1) (2 ^ 12 - 1) (2 ^ (12 + 3 - 1)) (buildTree 12 13 8 3 PLe) (H2PackedRank.packed 0 13 14 PLe) Sps eIC0 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem heIC1 : checkEasyI 13 (2 ^ 13 - 1) (2 ^ 12 - 1) (2 ^ (12 + 3 - 1)) (buildTree 12 13 8 3 PLe) (H2PackedRank.packed 0 13 14 PLe) Sps eIC1 = true := by decide +kernel
private theorem heI : checkEasyI 13 (2 ^ 13 - 1) (2 ^ 12 - 1) (2 ^ (12 + 3 - 1)) (buildTree 12 13 8 3 PLe) (H2PackedRank.packed 0 13 14 PLe) Sps (rows.map (fun r => (r.x, r.eI))) = true := by
  have hsp : rows.map (fun r => (r.x, r.eI)) = eIC0 ++ eIC1 := by decide +kernel
  rw [hsp]
  simp only [checkEasyI_append, heIC0, heIC1, Bool.and_true]
private def midXs0 : List ℕ := [4229815887, 4012412247, 3816032327, 3638239667, 3476870887, 3330105387, 3196369767, 3074274707, 2962612207, 2860299987, 2766401467, 2680074487, 2600622627, 2527392947, 2459757707, 2397240547, 2339386567, 2285794287]
private def midOut0 : List ℤ := [-192772484, -182891580, -173966593, -165885862, -158552116, -151882628, -145805404, -140257223, -135183314, -130534210, -126267581, -122345202, -118735458, -115407611, -112334284, -109493579, -106864742, -104429484]
private def midS0C0 : List ℤ := [-38962437, -38548436, -38138906, -37733595, -37333963, -36941070, -36557846, -36184868, -35822393, -35471413, -35131739, -34803550, -34488860, -34186355, -33896186, -33617931, -33351633, -33098014]
private def midS0C1 : List ℤ := [-63808124, -62614547, -61460661, -60351443, -59289238, -58274282, -57306460, -56383280, -55502273, -54660329, -53858256, -53097758, -52375797, -51690918, -51042255, -50426832, -49844176, -49291254]
private def midS0C2 : List ℤ := [-94352015, -91868648, -89517131, -87296415, -85194210, -83208203, -81332049, -79556649, -77885910, -76314139, -74835302, -73442818, -72133358, -70899738, -69739141, -68642612, -67612128, -66641872]
private def midS0C3 : List ℤ := [-126342108, -122099022, -118154530, -114474098, -111039594, -107840070, -104859396, -102085673, -99497062, -97079443, -94818391, -92703888, -90728414, -88881579, -87152367, -85538224, -84027463, -82613499]
private def midS0C4 : List ℤ := [-169966630, -162875312, -156360548, -150365098, -144833494, -139719696, -134993480, -130622386, -126577114, -122827214, -119353956, -116142162, -113155998, -110377571, -107790045, -105373382, -103119729, -101017105]
private def midS0C5 : List ℤ := [-190254722, -181115449, -172759050, -165111077, -158104024, -151653358, -145714525, -140237766, -135183314, -130534210, -126267581, -122345202, -118735458, -115407611, -112334284, -109493579, -106864742, -104429484]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C0 : batchRunF 4229815887 1619 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs0 midPats14 1 0 (List.replicate 18 0) = midS0C0 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C1 : batchRunF 4229815887 1619 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs0 midPats14 1 16384 midS0C0 = midS0C1 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C2 : batchRunF 4229815887 1619 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs0 midPats14 2 32768 midS0C1 = midS0C2 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C3 : batchRunF 4229815887 1619 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs0 midPats14 4 65536 midS0C2 = midS0C3 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C4 : batchRunF 4229815887 1619 16 17 (2 ^ 17 - 1) (repMask 16 17) (periodic 17 16) PLm NLm RLm midXs0 midPats16 4 131072 midS0C3 = midS0C4 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C5 : batchRunF 4229815887 1619 16 17 (2 ^ 17 - 1) (repMask 16 17) (periodic 17 16) PLm NLm RLm midXs0 midPats16 8 393216 midS0C4 = midS0C5 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C6 : batchRunF 4229815887 1619 16 17 (2 ^ 17 - 1) (repMask 16 17) (periodic 17 16) PLm NLm RLm midXs0 midPats16 6 917504 midS0C5 = midOut0 := by decide +kernel
private theorem hmidS0 : StateM midXs0 1619 256 39 1310720 PLy midPats16 midOut0 := by
  have hxmax_s : ∀ x ∈ midXs0, x ≤ 4229815887 := by decide
  have hst0 := stateM_zero midXs0 1619 256 39 PLy midPats14
  rw [show midXs0.length = 18 by decide] at hst0
  have hst1 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 1 0 _ hst0
  rw [hmidS0C0] at hst1
  rw [show 0 + 1 * 2 ^ 14 = 16384 by decide] at hst1
  have hst2 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 1 16384 _ hst1
  rw [hmidS0C1] at hst2
  rw [show 16384 + 1 * 2 ^ 14 = 32768 by decide] at hst2
  have hst3 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 2 32768 _ hst2
  rw [hmidS0C2] at hst3
  rw [show 32768 + 2 * 2 ^ 14 = 65536 by decide] at hst3
  have hst4 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 4 65536 _ hst3
  rw [hmidS0C3] at hst4
  rw [show 65536 + 4 * 2 ^ 14 = 131072 by decide] at hst4
  have hsw4 := stateM_switch_pats (pats_map_fst_eq (2 ^ 14) 15 (2 ^ 16) 17 midPrimes) hst4
  have hst5 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov16 4 131072 _ hsw4
  rw [hmidS0C4] at hst5
  rw [show 131072 + 4 * 2 ^ 16 = 393216 by decide] at hst5
  have hst6 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov16 8 393216 _ hst5
  rw [hmidS0C5] at hst6
  rw [show 393216 + 8 * 2 ^ 16 = 917504 by decide] at hst6
  have hst7 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov16 6 917504 _ hst6
  rw [hmidS0C6] at hst7
  simpa only [show 917504 + 6 * 2 ^ 16 = 1310720 by decide] using hst7
private theorem hmid : StateM (rows.map LmoRow.x) 1619 256 39 1310720 PLy midPats16 (rows.map LmoRow.mid) := by
  have hxs_eq : rows.map LmoRow.x = midXs0 := by decide +kernel
  have hmd_eq : rows.map LmoRow.mid = midOut0 := by decide +kernel
  rw [hxs_eq, hmd_eq]
  exact hmidS0
theorem all_exact : ∀ r ∈ rows, Nat.primeCounting r.x = r.piVal := by
  refine lmo_rows_sound (by decide) (by decide) (by decide) (by decide) hPLy hPLe hpiY ?_ (by decide) (by decide) (by decide) hPLK_sort hPLK_mem (by decide) (by decide) rfl hSps_sort hSps_mem hcov16 hmeta hord hp2 heI hmid
  intro m hm; by_contra hc; push Not at hc; nlinarith
end B0

namespace B1
def rows : List LmoRow := [
  ⟨2236081407, 47288, 4661, 76821564, 66221101, 9909465, -99042374, 109216380⟩,
  ⟨2189902407, 46797, 4620, 75165126, 64853471, 9704709, -97002921, 107070698⟩,
  ⟨2146988767, 46336, 4577, 73606620, 63582608, 9513994, -95107632, 105074580⟩,
  ⟨2107066407, 45903, 4540, 72173346, 62400302, 9336089, -93344691, 103216019⟩,
  ⟨2069895187, 45497, 4502, 70825733, 61299491, 9170370, -91703010, 101483604⟩,
  ⟨2035246887, 45114, 4467, 69573268, 60273407, 9015722, -90172902, 99868254⟩,
  ⟨2002939887, 44755, 4437, 68419401, 59316634, 8870812, -88746009, 98359970⟩,
  ⟨1972774207, 44416, 4404, 67321942, 58423283, 8735482, -87414011, 96950857⟩,
  ⟨1944591947, 44098, 4375, 66306395, 57588647, 8609030, -86169288, 95633283⟩,
  ⟨1918240467, 43798, 4349, 65362892, 56808272, 8490697, -85005663, 94401028⟩,
  ⟨1893595367, 43516, 4320, 64461397, 56078420, 8379849, -83917514, 93247959⟩,
  ⟨1870533987, 43250, 4300, 63649752, 55395477, 8275751, -82899252, 92168091⟩,
  ⟨1848936627, 43000, 4280, 62885051, 54755858, 8178563, -81945653, 91156576⟩,
  ⟨1828706327, 42764, 4257, 62151276, 54156728, 8087199, -81052421, 90208438⟩,
  ⟨1809743567, 42542, 4235, 61462269, 53595119, 8001606, -80215155, 89319554⟩,
  ⟨1791965887, 42332, 4211, 60803605, 53068693, 7921113, -79430056, 88484836⟩,
  ⟨1775271527, 42134, 4190, 60192341, 52574273, 7845512, -78693023, 87700825⟩,
  ⟨1759591307, 41948, 4171, 59621341, 52109916, 7774659, -78000592, 86964745⟩,
  ⟨1744869707, 41772, 4154, 59089523, 51673901, 7707884, -77350537, 86272947⟩,
  ⟨1731033747, 41606, 4136, 58581555, 51264190, 7645088, -76739711, 85622963⟩,
  ⟨1718034067, 41450, 4121, 58112750, 50879187, 7585988, -76165732, 85011751⟩,
  ⟨1705809827, 41302, 4110, 57685305, 50517233, 7530465, -75625855, 84436566⟩,
  ⟨1694306127, 41162, 4093, 57255955, 50176491, 7478189, -75118099, 83895408⟩,
  ⟨1683482967, 41031, 4080, 56864815, 49855981, 7428852, -74640182, 83385653⟩,
  ⟨1673287867, 40906, 4070, 56505468, 49554075, 7382517, -74189972, 82905794⟩,
  ⟨1663690687, 40789, 4056, 56149044, 49269838, 7338821, -73766346, 82453770⟩,
  ⟨1654650207, 40678, 4046, 55826061, 49002096, 7297627, -73367091, 82028047⟩,
  ⟨1646135747, 40573, 4038, 55527903, 48749939, 7259100, -72991201, 81627291⟩,
  ⟨1638120627, 40474, 4028, 55237230, 48512581, 7222545, -72637339, 81249854⟩,
  ⟨1630571887, 40381, 4021, 54973923, 48289052, 7188017, -72304057, 80893647⟩,
  ⟨1623447747, 40293, 4017, 54735817, 48078053, 7155578, -71989476, 80557656⟩,
  ⟨1616727927, 40209, 4009, 54494236, 47879045, 7124824, -71692917, 80240808⟩,
  ⟨1610390967, 40130, 4002, 54268602, 47691359, 7095899, -71413121, 79941993⟩,
  ⟨1604414667, 40056, 3994, 54050266, 47514367, 7068641, -71149232, 79660202⟩,
  ⟨1598778847, 39985, 3988, 53850910, 47347507, 7042813, -70900471, 79394160⟩,
  ⟨1593458007, 39919, 3982, 53661041, 47189916, 7018494, -70665547, 79143282⟩,
  ⟨1588440447, 39856, 3975, 53477021, 47041298, 6995737, -70443881, 78906408⟩,
  ⟨1583702967, 39796, 3968, 53301665, 46901018, 6974066, -70234770, 78682898⟩,
  ⟨1579232767, 39740, 3963, 53142897, 46768636, 6953676, -70037376, 78471670⟩,
  ⟨1575008207, 39687, 3958, 52991787, 46643519, 6934359, -69850669, 78271834⟩,
  ⟨1571011487, 39636, 3954, 52851655, 46525152, 6916077, -69674381, 78083203⟩,
  ⟨1567238867, 39589, 3950, 52718212, 46413441, 6898732, -69507761, 77905160⟩,
  ⟨1563678007, 39544, 3946, 52591641, 46307964, 6882505, -69350521, 77736993⟩,
  ⟨1560314667, 39501, 3941, 52466995, 46208358, 6867152, -69202092, 77578531⟩,
  ⟨1557145427, 39461, 3939, 52360564, 46114533, 6852607, -69062173, 77428792⟩,
  ⟨1554150647, 39423, 3936, 52255583, 46025835, 6838933, -68929923, 77287337⟩,
  ⟨1551321547, 39387, 3933, 52155702, 45942051, 6825874, -68805079, 77153726⟩,
  ⟨1548649327, 39353, 3928, 52053214, 45862973, 6813693, -68687077, 77027298⟩,
  ⟨1546120767, 39321, 3925, 51962970, 45787998, 6802224, -68575409, 76907649⟩,
  ⟨1543727787, 39291, 3921, 51873078, 45717179, 6791256, -68469740, 76794391⟩,
  ⟨1541462627, 39262, 3921, 51802725, 45650070, 6780891, -68369857, 76687387⟩,
  ⟨1539322547, 39235, 3918, 51724267, 45586713, 6771086, -68275158, 76586224⟩,
  ⟨1537299287, 39209, 3913, 51641603, 45526778, 6761769, -68185947, 76490845⟩,
  ⟨1535391707, 39185, 3911, 51574560, 45470280, 6752993, -68101819, 76400661⟩,
  ⟨1533588027, 39162, 3909, 51510702, 45416895, 6744703, -68022103, 76315307⟩,
  ⟨1531880947, 39140, 3907, 51449804, 45366327, 6736953, -67946703, 76234670⟩,
  ⟨1530268207, 39119, 3904, 51387835, 45318576, 6729566, -67875659, 76158739⟩,
  ⟨1528749587, 39100, 3901, 51329171, 45273562, 6722579, -67808546, 76086580⟩,
  ⟨1527306407, 39081, 3899, 51276754, 45230845, 6716067, -67744750, 76018171⟩,
  ⟨1525938227, 39064, 3898, 51230368, 45190316, 6709714, -67684436, 75953462⟩,
  ⟨1524644047, 39047, 3897, 51186276, 45152016, 6703833, -67627298, 75892337⟩,
  ⟨1523421547, 39032, 3895, 51140463, 45115773, 6698252, -67573241, 75834476⟩,
  ⟨1501933046, 38755, 3871, 50380239, 44479424, 6599680, -66624585, 74817919⟩
]
private def PLm : ℕ := 0x44864640288e2e08a444c0c48acc8e40242a0ac2a6ea0468cc0284006a2080a80ce20080408c84a22486060c8a088644e26422ca240c0e6440a0c488006a08cc6a22c0cc84a2602480a660c8ec6a284a84082000e24c0480020a4a824648686c6a0c0acc262222642a44468e0200842a8884ec4620824480428c6ca8422ec8880440a48628028042ee66e040a860042c806e0620cc88400e8e42422468840ce0460c442
private def NLm : ℕ := 0x28a68a0aa0460c0260a8a0e22202060a64284c4284000e086226c2ace00466a04a20c6c0e8a626248c860e84220c668200888cc244aa2400aa6000846ce04a60284c422206a480e82480886220080c6242ac68ee40880ea6c6ca48424a0a280820440a40248c4888844aa2820ccee42c0646a0228864c0a62a02080462c800246e22a4868842c2e8c00800aac46864a824a00e0c80066ae20208c2cc28208e20e08a28ac
private def RLm : ℕ := 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
private noncomputable def PLy : List ℕ := primes 1309
private noncomputable def PLe : List ℕ := PLy.filter (fun p => Nat.ble p 217)
private noncomputable def Sps : List ℕ := PLy.filter (fun p => decide (218 ≤ p))
private noncomputable def PLK : List ℕ := (primesBigS 23660 219 47287 13).filter (fun p => decide (1309 < p))
private noncomputable def midPrimes : List ℕ := PLy.filter (fun p => decide (3 ≤ p ∧ p < 218))
private noncomputable def midPats14 : List (ℕ × ℕ) := H2PackedRank.pats (2 ^ 14) 15 midPrimes
private noncomputable def midPats16 : List (ℕ × ℕ) := H2PackedRank.pats (2 ^ 16) 17 midPrimes
private theorem hPLy : PrimeList 1309 PLy := by unfold PLy; exact primes_ok (by decide) (by decide)
private theorem hPLe : PrimeList 217 PLe := by unfold PLe; exact BatchUtil.primeList_filter hPLy (by decide)
private theorem hPLy_sort : PLy.Pairwise (· < ·) := (incFrom_spec PLy 0 (by decide +kernel)).2
private theorem hSps_sort : Sps.Pairwise (· < ·) := by unfold Sps; exact hPLy_sort.filter _
private theorem hSps_mem : ∀ p, p ∈ Sps ↔ p.Prime ∧ 218 ≤ p ∧ p ≤ 1309 := by
  intro p; simp only [Sps, List.mem_filter, hPLy.mem, decide_eq_true_eq]; tauto
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hPLK_sort : PLK.Pairwise (· < ·) := (incFrom_spec PLK 0 (by decide +kernel)).2
private theorem hPLK_mem : ∀ p, p ∈ PLK ↔ p.Prime ∧ 1309 < p ∧ p < 47288 := by
  have hbase : PrimeList 47287 (primesBigS 23660 219 47287 13) := primesBigS_ok (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  intro p; simp only [PLK, List.mem_filter, hbase.mem, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, h2⟩
private theorem hpiY : Nat.primeCounting 1309 = 214 := by rw [primeCount_list hPLy]; decide +kernel
private theorem hPLm : PLm = posMask 1309 35 PLy := by decide +kernel
private theorem hNLm : NLm = negMask 1309 35 PLy := by decide +kernel
private theorem hRLm : RLm = prior 1309 3 PLy := by decide +kernel
private theorem hcov14 : CoversPats 3 218 (2 ^ 14) 15 midPats14 := by unfold midPats14 midPrimes; exact coversPats_of_primes hPLy hPLy_sort (by decide)
private theorem hcov16 : CoversPats 3 218 (2 ^ 16) 17 midPats16 := by unfold midPats16 midPrimes; exact coversPats_of_primes hPLy hPLy_sort (by decide)
private theorem hmeta : checkLmoMeta 1309 218 214 2236081407 47288 917504 (27 * 2 ^ 15) (2 ^ 5 * 2 ^ 15) (2 ^ 3 * 2 ^ 12) rows = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hord : checkOrdSub (mkSmallLists 1309 35 11 PLy) (rows.map (fun r => (r.x, r.ordSub))) = true := by decide +kernel
private def p2C0 : List (ℕ × ℕ × ℕ × ℕ) := [(2236081407, 47288, 4661, 76821564), (2189902407, 46797, 4620, 75165126), (2146988767, 46336, 4577, 73606620), (2107066407, 45903, 4540, 72173346), (2069895187, 45497, 4502, 70825733), (2035246887, 45114, 4467, 69573268), (2002939887, 44755, 4437, 68419401), (1972774207, 44416, 4404, 67321942), (1944591947, 44098, 4375, 66306395), (1918240467, 43798, 4349, 65362892), (1893595367, 43516, 4320, 64461397), (1870533987, 43250, 4300, 63649752), (1848936627, 43000, 4280, 62885051), (1828706327, 42764, 4257, 62151276), (1809743567, 42542, 4235, 61462269), (1791965887, 42332, 4211, 60803605), (1775271527, 42134, 4190, 60192341), (1759591307, 41948, 4171, 59621341), (1744869707, 41772, 4154, 59089523), (1731033747, 41606, 4136, 58581555)]
private def p2C1 : List (ℕ × ℕ × ℕ × ℕ) := [(1718034067, 41450, 4121, 58112750), (1705809827, 41302, 4110, 57685305), (1694306127, 41162, 4093, 57255955), (1683482967, 41031, 4080, 56864815), (1673287867, 40906, 4070, 56505468), (1663690687, 40789, 4056, 56149044), (1654650207, 40678, 4046, 55826061), (1646135747, 40573, 4038, 55527903), (1638120627, 40474, 4028, 55237230), (1630571887, 40381, 4021, 54973923), (1623447747, 40293, 4017, 54735817), (1616727927, 40209, 4009, 54494236), (1610390967, 40130, 4002, 54268602), (1604414667, 40056, 3994, 54050266), (1598778847, 39985, 3988, 53850910), (1593458007, 39919, 3982, 53661041), (1588440447, 39856, 3975, 53477021), (1583702967, 39796, 3968, 53301665), (1579232767, 39740, 3963, 53142897), (1575008207, 39687, 3958, 52991787)]
private def p2C2 : List (ℕ × ℕ × ℕ × ℕ) := [(1571011487, 39636, 3954, 52851655), (1567238867, 39589, 3950, 52718212), (1563678007, 39544, 3946, 52591641), (1560314667, 39501, 3941, 52466995), (1557145427, 39461, 3939, 52360564), (1554150647, 39423, 3936, 52255583), (1551321547, 39387, 3933, 52155702), (1548649327, 39353, 3928, 52053214), (1546120767, 39321, 3925, 51962970), (1543727787, 39291, 3921, 51873078), (1541462627, 39262, 3921, 51802725), (1539322547, 39235, 3918, 51724267), (1537299287, 39209, 3913, 51641603), (1535391707, 39185, 3911, 51574560), (1533588027, 39162, 3909, 51510702), (1531880947, 39140, 3907, 51449804), (1530268207, 39119, 3904, 51387835), (1528749587, 39100, 3901, 51329171), (1527306407, 39081, 3899, 51276754), (1525938227, 39064, 3898, 51230368)]
private def p2C3 : List (ℕ × ℕ × ℕ × ℕ) := [(1524644047, 39047, 3897, 51186276), (1523421547, 39032, 3895, 51140463), (1501933046, 38755, 3871, 50380239)]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hp2C0 : checkP2 16 (2 ^ 16 - 1) (2 ^ 15 - 1) (2 ^ (15 + 5 - 1)) (buildTree 15 16 27 5 PLy) PLK p2C0 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hp2C1 : checkP2 16 (2 ^ 16 - 1) (2 ^ 15 - 1) (2 ^ (15 + 5 - 1)) (buildTree 15 16 27 5 PLy) PLK p2C1 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hp2C2 : checkP2 16 (2 ^ 16 - 1) (2 ^ 15 - 1) (2 ^ (15 + 5 - 1)) (buildTree 15 16 27 5 PLy) PLK p2C2 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hp2C3 : checkP2 16 (2 ^ 16 - 1) (2 ^ 15 - 1) (2 ^ (15 + 5 - 1)) (buildTree 15 16 27 5 PLy) PLK p2C3 = true := by decide +kernel
private theorem hp2 : checkP2 16 (2 ^ 16 - 1) (2 ^ 15 - 1) (2 ^ (15 + 5 - 1)) (buildTree 15 16 27 5 PLy) PLK (rows.map (fun r => (r.x, r.K, r.nP2, r.p2fc))) = true := by
  have hsp : rows.map (fun r => (r.x, r.K, r.nP2, r.p2fc)) = p2C0 ++ p2C1 ++ p2C2 ++ p2C3 := by decide +kernel
  rw [hsp]
  simp only [checkP2_append, hp2C0, hp2C1, hp2C2, hp2C3, Bool.and_true]
private def eIC0 : List (ℕ × ℕ) := [(2236081407, 9909465), (2189902407, 9704709), (2146988767, 9513994), (2107066407, 9336089), (2069895187, 9170370), (2035246887, 9015722), (2002939887, 8870812), (1972774207, 8735482), (1944591947, 8609030), (1918240467, 8490697)]
private def eIC1 : List (ℕ × ℕ) := [(1893595367, 8379849), (1870533987, 8275751), (1848936627, 8178563), (1828706327, 8087199), (1809743567, 8001606), (1791965887, 7921113), (1775271527, 7845512), (1759591307, 7774659), (1744869707, 7707884), (1731033747, 7645088)]
private def eIC2 : List (ℕ × ℕ) := [(1718034067, 7585988), (1705809827, 7530465), (1694306127, 7478189), (1683482967, 7428852), (1673287867, 7382517), (1663690687, 7338821), (1654650207, 7297627), (1646135747, 7259100), (1638120627, 7222545), (1630571887, 7188017)]
private def eIC3 : List (ℕ × ℕ) := [(1623447747, 7155578), (1616727927, 7124824), (1610390967, 7095899), (1604414667, 7068641), (1598778847, 7042813), (1593458007, 7018494), (1588440447, 6995737), (1583702967, 6974066), (1579232767, 6953676), (1575008207, 6934359)]
private def eIC4 : List (ℕ × ℕ) := [(1571011487, 6916077), (1567238867, 6898732), (1563678007, 6882505), (1560314667, 6867152), (1557145427, 6852607), (1554150647, 6838933), (1551321547, 6825874), (1548649327, 6813693), (1546120767, 6802224), (1543727787, 6791256)]
private def eIC5 : List (ℕ × ℕ) := [(1541462627, 6780891), (1539322547, 6771086), (1537299287, 6761769), (1535391707, 6752993), (1533588027, 6744703), (1531880947, 6736953), (1530268207, 6729566), (1528749587, 6722579), (1527306407, 6716067), (1525938227, 6709714)]
private def eIC6 : List (ℕ × ℕ) := [(1524644047, 6703833), (1523421547, 6698252), (1501933046, 6599680)]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem heIC0 : checkEasyI 13 (2 ^ 13 - 1) (2 ^ 12 - 1) (2 ^ (12 + 3 - 1)) (buildTree 12 13 8 3 PLe) (H2PackedRank.packed 0 13 14 PLe) Sps eIC0 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem heIC1 : checkEasyI 13 (2 ^ 13 - 1) (2 ^ 12 - 1) (2 ^ (12 + 3 - 1)) (buildTree 12 13 8 3 PLe) (H2PackedRank.packed 0 13 14 PLe) Sps eIC1 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem heIC2 : checkEasyI 13 (2 ^ 13 - 1) (2 ^ 12 - 1) (2 ^ (12 + 3 - 1)) (buildTree 12 13 8 3 PLe) (H2PackedRank.packed 0 13 14 PLe) Sps eIC2 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem heIC3 : checkEasyI 13 (2 ^ 13 - 1) (2 ^ 12 - 1) (2 ^ (12 + 3 - 1)) (buildTree 12 13 8 3 PLe) (H2PackedRank.packed 0 13 14 PLe) Sps eIC3 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem heIC4 : checkEasyI 13 (2 ^ 13 - 1) (2 ^ 12 - 1) (2 ^ (12 + 3 - 1)) (buildTree 12 13 8 3 PLe) (H2PackedRank.packed 0 13 14 PLe) Sps eIC4 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem heIC5 : checkEasyI 13 (2 ^ 13 - 1) (2 ^ 12 - 1) (2 ^ (12 + 3 - 1)) (buildTree 12 13 8 3 PLe) (H2PackedRank.packed 0 13 14 PLe) Sps eIC5 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem heIC6 : checkEasyI 13 (2 ^ 13 - 1) (2 ^ 12 - 1) (2 ^ (12 + 3 - 1)) (buildTree 12 13 8 3 PLe) (H2PackedRank.packed 0 13 14 PLe) Sps eIC6 = true := by decide +kernel
private theorem heI : checkEasyI 13 (2 ^ 13 - 1) (2 ^ 12 - 1) (2 ^ (12 + 3 - 1)) (buildTree 12 13 8 3 PLe) (H2PackedRank.packed 0 13 14 PLe) Sps (rows.map (fun r => (r.x, r.eI))) = true := by
  have hsp : rows.map (fun r => (r.x, r.eI)) = eIC0 ++ eIC1 ++ eIC2 ++ eIC3 ++ eIC4 ++ eIC5 ++ eIC6 := by decide +kernel
  rw [hsp]
  simp only [checkEasyI_append, heIC0, heIC1, heIC2, heIC3, heIC4, heIC5, heIC6, Bool.and_true]
private def midXs0 : List ℕ := [2236081407, 2189902407, 2146988767, 2107066407, 2069895187, 2035246887, 2002939887, 1972774207, 1944591947, 1918240467, 1893595367, 1870533987, 1848936627, 1828706327, 1809743567, 1791965887, 1775271527, 1759591307, 1744869707, 1731033747, 1718034067]
private def midOut0 : List ℤ := [-99042374, -97002921, -95107632, -93344691, -91703010, -90172902, -88746009, -87414011, -86169288, -85005663, -83917514, -82899252, -81945653, -81052421, -80215155, -79430056, -78693023, -78000592, -77350537, -76739711, -76165732]
private def midS0C0 : List ℤ := [-26672220, -26525891, -26385403, -26250712, -26121624, -25998187, -25880164, -25767292, -25659178, -25556177, -25458023, -25364430, -25275500, -25190952, -25110340, -25033537, -24960540, -24891021, -24825007, -24762120, -24702428]
private def midS0C1 : List ℤ := [-41758497, -41385342, -41031793, -40696814, -40379116, -40077357, -39791122, -39519637, -39261675, -39016599, -38784610, -38564705, -38356895, -38159676, -37973058, -37796320, -37628694, -37469654, -37319431, -37177051, -37042225]
private def midS0C2 : List ℤ := [-58682724, -57969981, -57296469, -56660079, -56059733, -55493437, -54958426, -54455315, -53979605, -53530636, -53106852, -52707076, -52328974, -51971372, -51633551, -51314495, -51013544, -50728916, -50460331, -50206587, -49967001]
private def midS0C3 : List ℤ := [-74607031, -73511741, -72482970, -71516228, -70606985, -69752297, -68947793, -68192246, -67482278, -66814330, -66184725, -65592177, -65033459, -64506963, -64011247, -63544366, -63105054, -62690694, -62300164, -61931819, -61584431]
private def midS0C4 : List ℤ := [-93816457, -92128572, -90551937, -89080794, -87707013, -86419464, -85210956, -84078002, -83012796, -82011840, -81073235, -80191013, -79363056, -78585813, -77854672, -77168208, -76521906, -75912886, -75339775, -74800279, -74292364]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C0 : batchRunF 2236081407 1309 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs0 midPats14 1 0 (List.replicate 21 0) = midS0C0 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C1 : batchRunF 2236081407 1309 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs0 midPats14 1 16384 midS0C0 = midS0C1 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C2 : batchRunF 2236081407 1309 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs0 midPats14 2 32768 midS0C1 = midS0C2 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C3 : batchRunF 2236081407 1309 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs0 midPats14 4 65536 midS0C2 = midS0C3 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C4 : batchRunF 2236081407 1309 16 17 (2 ^ 17 - 1) (repMask 16 17) (periodic 17 16) PLm NLm RLm midXs0 midPats16 4 131072 midS0C3 = midS0C4 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS0C5 : batchRunF 2236081407 1309 16 17 (2 ^ 17 - 1) (repMask 16 17) (periodic 17 16) PLm NLm RLm midXs0 midPats16 8 393216 midS0C4 = midOut0 := by decide +kernel
private theorem hmidS0 : StateM midXs0 1309 218 35 917504 PLy midPats16 midOut0 := by
  have hxmax_s : ∀ x ∈ midXs0, x ≤ 2236081407 := by decide
  have hst0 := stateM_zero midXs0 1309 218 35 PLy midPats14
  rw [show midXs0.length = 21 by decide] at hst0
  have hst1 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 1 0 _ hst0
  rw [hmidS0C0] at hst1
  rw [show 0 + 1 * 2 ^ 14 = 16384 by decide] at hst1
  have hst2 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 1 16384 _ hst1
  rw [hmidS0C1] at hst2
  rw [show 16384 + 1 * 2 ^ 14 = 32768 by decide] at hst2
  have hst3 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 2 32768 _ hst2
  rw [hmidS0C2] at hst3
  rw [show 32768 + 2 * 2 ^ 14 = 65536 by decide] at hst3
  have hst4 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 4 65536 _ hst3
  rw [hmidS0C3] at hst4
  rw [show 65536 + 4 * 2 ^ 14 = 131072 by decide] at hst4
  have hsw4 := stateM_switch_pats (pats_map_fst_eq (2 ^ 14) 15 (2 ^ 16) 17 midPrimes) hst4
  have hst5 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov16 4 131072 _ hsw4
  rw [hmidS0C4] at hst5
  rw [show 131072 + 4 * 2 ^ 16 = 393216 by decide] at hst5
  have hst6 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov16 8 393216 _ hst5
  rw [hmidS0C5] at hst6
  simpa only [show 393216 + 8 * 2 ^ 16 = 917504 by decide] using hst6
private def midXs1 : List ℕ := [1705809827, 1694306127, 1683482967, 1673287867, 1663690687, 1654650207, 1646135747, 1638120627, 1630571887, 1623447747, 1616727927, 1610390967, 1604414667, 1598778847, 1593458007, 1588440447, 1583702967, 1579232767, 1575008207, 1571011487, 1567238867]
private def midOut1 : List ℤ := [-75625855, -75118099, -74640182, -74189972, -73766346, -73367091, -72991201, -72637339, -72304057, -71989476, -71692917, -71413121, -71149232, -70900471, -70665547, -70443881, -70234770, -70037376, -69850669, -69674381, -69507761]
private def midS1C0 : List ℤ := [-24645480, -24591635, -24540276, -24491638, -24445484, -24401606, -24359980, -24320404, -24282883, -24247391, -24213674, -24181670, -24151420, -24122722, -24095448, -24069629, -24045173, -24021972, -23999858, -23978990, -23959224]
private def midS1C1 : List ℤ := [-36914592, -36794076, -36679826, -36571548, -36469096, -36371893, -36280065, -36193301, -36111066, -36033166, -35959307, -35889383, -35823177, -35760390, -35700929, -35644543, -35591225, -35540770, -35492903, -35447660, -35404918]
private def midS1C2 : List ℤ := [-49740651, -49526797, -49324729, -49133307, -48952495, -48781580, -48620311, -48467959, -48324142, -48187967, -48059283, -47937526, -47822530, -47713892, -47611036, -47513777, -47421926, -47335101, -47252747, -47174960, -47101242]
private def midS1C3 : List ℤ := [-61256602, -60946977, -60654376, -60377652, -60116895, -59870730, -59638499, -59419600, -59213164, -59018163, -58833924, -58659560, -58495164, -58339813, -58192810, -58053962, -57922844, -57798935, -57681515, -57570649, -57465717]
private def midS1C4 : List ℤ := [-73813615, -73362418, -72936638, -72535054, -72157112, -71800318, -71464380, -71148122, -70850065, -70567932, -70301600, -70049988, -69812260, -69588109, -69375946, -69175667, -68986503, -68807886, -68639020, -68479500, -68328766]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS1C0 : batchRunF 1705809827 1309 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs1 midPats14 1 0 (List.replicate 21 0) = midS1C0 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS1C1 : batchRunF 1705809827 1309 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs1 midPats14 1 16384 midS1C0 = midS1C1 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS1C2 : batchRunF 1705809827 1309 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs1 midPats14 2 32768 midS1C1 = midS1C2 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS1C3 : batchRunF 1705809827 1309 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs1 midPats14 4 65536 midS1C2 = midS1C3 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS1C4 : batchRunF 1705809827 1309 16 17 (2 ^ 17 - 1) (repMask 16 17) (periodic 17 16) PLm NLm RLm midXs1 midPats16 4 131072 midS1C3 = midS1C4 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS1C5 : batchRunF 1705809827 1309 16 17 (2 ^ 17 - 1) (repMask 16 17) (periodic 17 16) PLm NLm RLm midXs1 midPats16 8 393216 midS1C4 = midOut1 := by decide +kernel
private theorem hmidS1 : StateM midXs1 1309 218 35 917504 PLy midPats16 midOut1 := by
  have hxmax_s : ∀ x ∈ midXs1, x ≤ 1705809827 := by decide
  have hst0 := stateM_zero midXs1 1309 218 35 PLy midPats14
  rw [show midXs1.length = 21 by decide] at hst0
  have hst1 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 1 0 _ hst0
  rw [hmidS1C0] at hst1
  rw [show 0 + 1 * 2 ^ 14 = 16384 by decide] at hst1
  have hst2 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 1 16384 _ hst1
  rw [hmidS1C1] at hst2
  rw [show 16384 + 1 * 2 ^ 14 = 32768 by decide] at hst2
  have hst3 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 2 32768 _ hst2
  rw [hmidS1C2] at hst3
  rw [show 32768 + 2 * 2 ^ 14 = 65536 by decide] at hst3
  have hst4 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 4 65536 _ hst3
  rw [hmidS1C3] at hst4
  rw [show 65536 + 4 * 2 ^ 14 = 131072 by decide] at hst4
  have hsw4 := stateM_switch_pats (pats_map_fst_eq (2 ^ 14) 15 (2 ^ 16) 17 midPrimes) hst4
  have hst5 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov16 4 131072 _ hsw4
  rw [hmidS1C4] at hst5
  rw [show 131072 + 4 * 2 ^ 16 = 393216 by decide] at hst5
  have hst6 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov16 8 393216 _ hst5
  rw [hmidS1C5] at hst6
  simpa only [show 393216 + 8 * 2 ^ 16 = 917504 by decide] using hst6
private def midXs2 : List ℕ := [1563678007, 1560314667, 1557145427, 1554150647, 1551321547, 1548649327, 1546120767, 1543727787, 1541462627, 1539322547, 1537299287, 1535391707, 1533588027, 1531880947, 1530268207, 1528749587, 1527306407, 1525938227, 1524644047, 1523421547, 1501933046]
private def midOut2 : List ℤ := [-69350521, -69202092, -69062173, -68929923, -68805079, -68687077, -68575409, -68469740, -68369857, -68275158, -68185947, -68101819, -68022103, -67946703, -67875659, -67808546, -67744750, -67684436, -67627298, -67573241, -66624585]
private def midS2C0 : List ℤ := [-23940391, -23922575, -23905804, -23889913, -23874891, -23860647, -23846973, -23834136, -23822014, -23810416, -23799525, -23789186, -23779385, -23770050, -23761364, -23753102, -23745200, -23737755, -23730761, -23724072, -23605335]
private def midS2C1 : List ℤ := [-35364311, -35326085, -35289816, -35255596, -35223241, -35192636, -35163503, -35135940, -35110001, -35085189, -35061925, -35039874, -35018970, -34999136, -34980507, -34962847, -34945947, -34930041, -34914955, -34900621, -34648303]
private def midS2C2 : List ℤ := [-47031686, -46966017, -46903958, -46845374, -46789953, -46737606, -46687961, -46640959, -46596588, -46554256, -46514555, -46476970, -46441290, -46407538, -46375798, -46345769, -46317125, -46290148, -46264479, -46240210, -45811393]
private def midS2C3 : List ℤ := [-57366471, -57272669, -57184072, -57100326, -57021153, -56946192, -56875095, -56807674, -56743994, -56683462, -56626594, -56572901, -56522040, -56473896, -56428598, -56385743, -56344928, -56306418, -56269906, -56235321, -55627503]
private def midS2C4 : List ℤ := [-68186490, -68052234, -67925616, -67805967, -67693032, -67586278, -67485234, -67389617, -67299229, -67213374, -67132343, -67055919, -66983480, -66914983, -66850450, -66789483, -66731419, -66676523, -66624515, -66575274, -65708930]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS2C0 : batchRunF 1563678007 1309 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs2 midPats14 1 0 (List.replicate 21 0) = midS2C0 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS2C1 : batchRunF 1563678007 1309 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs2 midPats14 1 16384 midS2C0 = midS2C1 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS2C2 : batchRunF 1563678007 1309 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs2 midPats14 2 32768 midS2C1 = midS2C2 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS2C3 : batchRunF 1563678007 1309 14 15 (2 ^ 15 - 1) (repMask 14 15) (periodic 15 14) PLm NLm RLm midXs2 midPats14 4 65536 midS2C2 = midS2C3 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS2C4 : batchRunF 1563678007 1309 16 17 (2 ^ 17 - 1) (repMask 16 17) (periodic 17 16) PLm NLm RLm midXs2 midPats16 4 131072 midS2C3 = midS2C4 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hmidS2C5 : batchRunF 1563678007 1309 16 17 (2 ^ 17 - 1) (repMask 16 17) (periodic 17 16) PLm NLm RLm midXs2 midPats16 8 393216 midS2C4 = midOut2 := by decide +kernel
private theorem hmidS2 : StateM midXs2 1309 218 35 917504 PLy midPats16 midOut2 := by
  have hxmax_s : ∀ x ∈ midXs2, x ≤ 1563678007 := by decide
  have hst0 := stateM_zero midXs2 1309 218 35 PLy midPats14
  rw [show midXs2.length = 21 by decide] at hst0
  have hst1 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 1 0 _ hst0
  rw [hmidS2C0] at hst1
  rw [show 0 + 1 * 2 ^ 14 = 16384 by decide] at hst1
  have hst2 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 1 16384 _ hst1
  rw [hmidS2C1] at hst2
  rw [show 16384 + 1 * 2 ^ 14 = 32768 by decide] at hst2
  have hst3 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 2 32768 _ hst2
  rw [hmidS2C2] at hst3
  rw [show 32768 + 2 * 2 ^ 14 = 65536 by decide] at hst3
  have hst4 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov14 4 65536 _ hst3
  rw [hmidS2C3] at hst4
  rw [show 65536 + 4 * 2 ^ 14 = 131072 by decide] at hst4
  have hsw4 := stateM_switch_pats (pats_map_fst_eq (2 ^ 14) 15 (2 ^ 16) 17 midPrimes) hst4
  have hst5 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov16 4 131072 _ hsw4
  rw [hmidS2C4] at hst5
  rw [show 131072 + 4 * 2 ^ 16 = 393216 by decide] at hst5
  have hst6 := stateM_runF hPLy (by decide) (by decide) (by decide) hxmax_s hPLm hNLm hRLm hcov16 8 393216 _ hst5
  rw [hmidS2C5] at hst6
  simpa only [show 393216 + 8 * 2 ^ 16 = 917504 by decide] using hst6
private theorem hmid : StateM (rows.map LmoRow.x) 1309 218 35 917504 PLy midPats16 (rows.map LmoRow.mid) := by
  have hxs_eq : rows.map LmoRow.x = midXs0 ++ midXs1 ++ midXs2 := by decide +kernel
  have hmd_eq : rows.map LmoRow.mid = midOut0 ++ midOut1 ++ midOut2 := by decide +kernel
  rw [hxs_eq, hmd_eq]
  exact stateM_append (stateM_append (hmidS0) hmidS1) hmidS2
theorem all_exact : ∀ r ∈ rows, Nat.primeCounting r.x = r.piVal := by
  refine lmo_rows_sound (by decide) (by decide) (by decide) (by decide) hPLy hPLe hpiY ?_ (by decide) (by decide) (by decide) hPLK_sort hPLK_mem (by decide) (by decide) rfl hSps_sort hSps_mem hcov16 hmeta hord hp2 heI hmid
  intro m hm; by_contra hc; push Not at hc; nlinarith
end B1

private def allRows : List LmoRow := B0.rows ++ B1.rows
private theorem hlmo_all : ∀ r ∈ allRows, Nat.primeCounting r.x = r.piVal := by
  intro r hr
  unfold allRows at hr
  simp only [List.mem_append] at hr
  rcases hr with h0 | h1
  · exact B0.all_exact r h0
  · exact B1.all_exact r h1

private noncomputable def PLw : List ℕ := primesBigS 19616 199 39199 12
private theorem hPLw : PrimeList 39199 PLw := by unfold PLw; exact primesBigS_ok (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hpiKw : Nat.primeCounting 39199 = 4127 := by rw [primeCount_list hPLw]; decide +kernel
private theorem hfc0 : Fc 39200 750966523 = 74813793 := by
  have hpi0 : Nat.primeCounting 1501933046 = 74817919 := B1.all_exact ⟨1501933046, 38755, 3871, 50380239, 44479424, 6599680, -66624585, 74817919⟩ (by simp [B1.rows])
  have h := fc_from_pi (z := 1501933046) (k := 39200) (a := 750966523) (b := 39199) (by decide) (by decide) (by decide) (by decide) rfl hpi0 hpiKw
  simpa using h

private def winC0 : List (List (ℕ × ℕ) × ℕ) := [
  ([(521, 74813836), (561, 74813838), (591, 74813842), (611, 74813845), (661, 74813847), (721, 74813852), (851, 74813858), (971, 74813871), (1061, 74813883), (1181, 74813892), (1351, 74813904), (1571, 74813921), (1811, 74813943), (2061, 74813967), (2291, 74813992), (2541, 74814015), (2891, 74814040), (3251, 74814075), (3671, 74814111), (4161, 74814153), (4671, 74814202), (5181, 74814253), (5651, 74814304), (6051, 74814351), (6421, 74814391), (6751, 74814428), (7101, 74814461), (7341, 74814496), (7641, 74814520), (8001, 74814550), (8361, 74814586), (8721, 74814622), (9031, 74814658), (9351, 74814689), (9761, 74814721), (10201, 74814762), (10631, 74814806), (11071, 74814849), (11411, 74814893), (11741, 74814927), (12181, 74814960), (12611, 74815004), (13011, 74815047), (13591, 74815087), (14171, 74815145), (14831, 74815203), (15541, 74815269), (16211, 74815340), (16981, 74815407), (17851, 74815484), (18751, 74815571), (19691, 74815661), (20641, 74815755), (21731, 74815850), (22871, 74815959), (24161, 74816073), (25521, 74816202), (26971, 74816338), (28461, 74816483), (29891, 74816632), (31291, 74816775), (32781, 74816915), (34261, 74817064), (35871, 74817212), (37631, 74817373), (39591, 74817549), (41621, 74817745), (43981, 74817948), (46491, 74818184), (49161, 74818435), (51831, 74818702), (54601, 74818969), (57681, 74819246), (60851, 74819554), (64171, 74819871), (67591, 74820203), (71281, 74820545), (75291, 74820914), (79401, 74821315), (83701, 74821726), (88281, 74822156), (92951, 74822614), (97811, 74823081), (103061, 74823567), (108651, 74824092), (114611, 74824651), (121021, 74825247), (128081, 74825888), (135751, 74826594), (144331, 74827361), (153401, 74828219), (162811, 74829126), (172641, 74830067), (183061, 74831050), (194011, 74832092), (205861, 74833187), (218591, 74834372), (231571, 74835645), (245341, 74836943), (259511, 74838320), (274791, 74839737), (291081, 74841265), (307931, 74842894), (325981, 74844579), (345111, 74846384), (365441, 74848297), (387071, 74850330), (409741, 74852493), (433561, 74854760), (458531, 74857142), (485101, 74859639), (513531, 74862296)], 74863312),
  ([(19373, 74865139), (51483, 74868152), (85143, 74871363), (120493, 74874729), (157793, 74878264), (197403, 74881994), (239223, 74885955), (283753, 74890137), (330913, 74894590), (380733, 74899306), (433303, 74904288), (489423, 74909545)], 74912864),
  ([(24005, 74915157), (85185, 74921044), (149575, 74927162), (216435, 74933601), (287495, 74940287), (362905, 74947393), (442585, 74954934)], 74962699),
  ([(2207, 74962902), (90247, 74971293), (182817, 74980097), (280207, 74989354), (383287, 74999093), (491377, 75009401)], 75012516),
  ([(81649, 75020210), (202699, 75031666), (330799, 75043771), (466649, 75056581)], 75061991),
  ([(86291, 75070166), (238101, 75084559), (398111, 75099740)], 75111746),
  ([(41793, 75115741), (218713, 75132538), (405543, 75150230)], 75161341),
  ([(80995, 75168913), (292155, 75188887), (516045, 75210003)], 75210757),
  ([(229867, 75232392), (482997, 75256203)], 75260200),
  ([(226579, 75281516), (509079, 75308303)], 75309733),
  ([(282971, 75336553)], 75359334),
  ([(74903, 75366371), (409753, 75397993)], 75408891),
  ([(237365, 75431478)], 75458584),
  ([(85037, 75466668), (477847, 75503864)], 75508341),
  ([(369289, 75543145)], 75557816),
  ([(285791, 75584718)], 75607420)
]
private def winC1 : List (List (ℕ × ℕ) × ℕ) := [
  ([(223733, 75628797)], 75657166),
  ([(188165, 75675020)], 75706713),
  ([(181317, 75723892)], 75756227),
  ([(204169, 75775636)], 75805856)
]
private def winBlks : List (List (ℕ × ℕ) × ℕ) := winC0 ++ (winC1)
private def winQs : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (19, 204169, 75775636, 1522264327, 75779762),
  (18, 181317, 75723892, 1521170047, 75728018),
  (17, 188165, 75675020, 1520135167, 75679146),
  (16, 223733, 75628797, 1519157727, 75632923),
  (15, 285791, 75584718, 1518233267, 75588844),
  (14, 369289, 75543145, 1517351687, 75547271),
  (13, 477847, 75503864, 1516520227, 75507990),
  (13, 85037, 75466668, 1515734607, 75470794),
  (12, 237365, 75431478, 1514990687, 75435604),
  (11, 409753, 75397993, 1514286887, 75402119),
  (11, 74903, 75366371, 1513617187, 75370497),
  (10, 282971, 75336553, 1512984747, 75340679),
  (9, 509079, 75308303, 1512388387, 75312429),
  (9, 226579, 75281516, 1511823387, 75285642),
  (8, 482997, 75256203, 1511287647, 75260329),
  (8, 229867, 75232392, 1510781387, 75236518),
  (7, 516045, 75210003, 1510305167, 75214129),
  (7, 292155, 75188887, 1509857387, 75193013),
  (7, 80995, 75168913, 1509435067, 75173039),
  (6, 405543, 75150230, 1509035587, 75154356),
  (6, 218713, 75132538, 1508661927, 75136664),
  (6, 41793, 75115741, 1508308087, 75119867),
  (5, 398111, 75099740, 1507972147, 75103866),
  (5, 238101, 75084559, 1507652127, 75088685),
  (5, 86291, 75070166, 1507348507, 75074292),
  (4, 466649, 75056581, 1507060647, 75060707),
  (4, 330799, 75043771, 1506788947, 75047897),
  (4, 202699, 75031666, 1506532747, 75035792),
  (4, 81649, 75020210, 1506290647, 75024336),
  (3, 491377, 75009401, 1506061527, 75013527),
  (3, 383287, 74999093, 1505845347, 75003219),
  (3, 280207, 74989354, 1505639187, 74993480),
  (3, 182817, 74980097, 1505444407, 74984223),
  (3, 90247, 74971293, 1505259267, 74975419),
  (3, 2207, 74962902, 1505083187, 74967028),
  (2, 442585, 74954934, 1504915367, 74959060),
  (2, 362905, 74947393, 1504756007, 74951519),
  (2, 287495, 74940287, 1504605187, 74944413),
  (2, 216435, 74933601, 1504463067, 74937727),
  (2, 149575, 74927162, 1504329347, 74931288),
  (2, 85185, 74921044, 1504200567, 74925170),
  (2, 24005, 74915157, 1504078207, 74919283),
  (1, 489423, 74909545, 1503960467, 74913671),
  (1, 433303, 74904288, 1503848227, 74908414),
  (1, 380733, 74899306, 1503743087, 74903432),
  (1, 330913, 74894590, 1503643447, 74898716),
  (1, 283753, 74890137, 1503549127, 74894263),
  (1, 239223, 74885955, 1503460067, 74890081),
  (1, 197403, 74881994, 1503376427, 74886120),
  (1, 157793, 74878264, 1503297207, 74882390),
  (1, 120493, 74874729, 1503222607, 74878855),
  (1, 85143, 74871363, 1503151907, 74875489),
  (1, 51483, 74868152, 1503084587, 74872278),
  (1, 19373, 74865139, 1503020367, 74869265),
  (0, 513531, 74862296, 1502960107, 74866422),
  (0, 485101, 74859639, 1502903247, 74863765),
  (0, 458531, 74857142, 1502850107, 74861268),
  (0, 433561, 74854760, 1502800167, 74858886),
  (0, 409741, 74852493, 1502752527, 74856619),
  (0, 387071, 74850330, 1502707187, 74854456),
  (0, 365441, 74848297, 1502663927, 74852423),
  (0, 345111, 74846384, 1502623267, 74850510),
  (0, 325981, 74844579, 1502585007, 74848705),
  (0, 307931, 74842894, 1502548907, 74847020),
  (0, 291081, 74841265, 1502515207, 74845391),
  (0, 274791, 74839737, 1502482627, 74843863),
  (0, 259511, 74838320, 1502452067, 74842446),
  (0, 245341, 74836943, 1502423727, 74841069),
  (0, 231571, 74835645, 1502396187, 74839771),
  (0, 218591, 74834372, 1502370227, 74838498),
  (0, 205861, 74833187, 1502344767, 74837313),
  (0, 194011, 74832092, 1502321067, 74836218),
  (0, 183061, 74831050, 1502299167, 74835176),
  (0, 172641, 74830067, 1502278327, 74834193),
  (0, 162811, 74829126, 1502258667, 74833252),
  (0, 153401, 74828219, 1502239847, 74832345),
  (0, 144331, 74827361, 1502221707, 74831487),
  (0, 135751, 74826594, 1502204547, 74830720),
  (0, 128081, 74825888, 1502189207, 74830014),
  (0, 121021, 74825247, 1502175087, 74829373),
  (0, 114611, 74824651, 1502162267, 74828777),
  (0, 108651, 74824092, 1502150347, 74828218),
  (0, 103061, 74823567, 1502139167, 74827693),
  (0, 97811, 74823081, 1502128667, 74827207),
  (0, 92951, 74822614, 1502118947, 74826740),
  (0, 88281, 74822156, 1502109607, 74826282),
  (0, 83701, 74821726, 1502100447, 74825852),
  (0, 79401, 74821315, 1502091847, 74825441),
  (0, 75291, 74820914, 1502083627, 74825040),
  (0, 71281, 74820545, 1502075607, 74824671),
  (0, 67591, 74820203, 1502068227, 74824329),
  (0, 64171, 74819871, 1502061387, 74823997),
  (0, 60851, 74819554, 1502054747, 74823680),
  (0, 57681, 74819246, 1502048407, 74823372),
  (0, 54601, 74818969, 1502042247, 74823095),
  (0, 51831, 74818702, 1502036707, 74822828),
  (0, 49161, 74818435, 1502031367, 74822561),
  (0, 46491, 74818184, 1502026027, 74822310),
  (0, 43981, 74817948, 1502021007, 74822074),
  (0, 41621, 74817745, 1502016287, 74821871),
  (0, 39591, 74817549, 1502012227, 74821675),
  (0, 37631, 74817373, 1502008307, 74821499),
  (0, 35871, 74817212, 1502004787, 74821338),
  (0, 34261, 74817064, 1502001567, 74821190),
  (0, 32781, 74816915, 1501998607, 74821041),
  (0, 31291, 74816775, 1501995627, 74820901),
  (0, 29891, 74816632, 1501992827, 74820758),
  (0, 28461, 74816483, 1501989967, 74820609),
  (0, 26971, 74816338, 1501986987, 74820464),
  (0, 25521, 74816202, 1501984087, 74820328),
  (0, 24161, 74816073, 1501981367, 74820199),
  (0, 22871, 74815959, 1501978787, 74820085),
  (0, 21731, 74815850, 1501976507, 74819976),
  (0, 20641, 74815755, 1501974327, 74819881),
  (0, 19691, 74815661, 1501972427, 74819787),
  (0, 18751, 74815571, 1501970547, 74819697),
  (0, 17851, 74815484, 1501968747, 74819610),
  (0, 16981, 74815407, 1501967007, 74819533),
  (0, 16211, 74815340, 1501965467, 74819466),
  (0, 15541, 74815269, 1501964127, 74819395),
  (0, 14831, 74815203, 1501962707, 74819329),
  (0, 14171, 74815145, 1501961387, 74819271),
  (0, 13591, 74815087, 1501960227, 74819213),
  (0, 13011, 74815047, 1501959067, 74819173),
  (0, 12611, 74815004, 1501958267, 74819130),
  (0, 12181, 74814960, 1501957407, 74819086),
  (0, 11741, 74814927, 1501956527, 74819053),
  (0, 11411, 74814893, 1501955867, 74819019),
  (0, 11071, 74814849, 1501955187, 74818975),
  (0, 10631, 74814806, 1501954307, 74818932),
  (0, 10201, 74814762, 1501953447, 74818888),
  (0, 9761, 74814721, 1501952567, 74818847),
  (0, 9351, 74814689, 1501951747, 74818815),
  (0, 9031, 74814658, 1501951107, 74818784),
  (0, 8721, 74814622, 1501950487, 74818748),
  (0, 8361, 74814586, 1501949767, 74818712),
  (0, 8001, 74814550, 1501949047, 74818676),
  (0, 7641, 74814520, 1501948327, 74818646),
  (0, 7341, 74814496, 1501947727, 74818622),
  (0, 7101, 74814461, 1501947247, 74818587),
  (0, 6751, 74814428, 1501946547, 74818554),
  (0, 6421, 74814391, 1501945887, 74818517),
  (0, 6051, 74814351, 1501945147, 74818477),
  (0, 5651, 74814304, 1501944347, 74818430),
  (0, 5181, 74814253, 1501943407, 74818379),
  (0, 4671, 74814202, 1501942387, 74818328),
  (0, 4161, 74814153, 1501941367, 74818279),
  (0, 3671, 74814111, 1501940387, 74818237),
  (0, 3251, 74814075, 1501939547, 74818201),
  (0, 2891, 74814040, 1501938827, 74818166),
  (0, 2541, 74814015, 1501938127, 74818141),
  (0, 2291, 74813992, 1501937627, 74818118),
  (0, 2061, 74813967, 1501937167, 74818093),
  (0, 1811, 74813943, 1501936667, 74818069),
  (0, 1571, 74813921, 1501936187, 74818047),
  (0, 1351, 74813904, 1501935747, 74818030),
  (0, 1181, 74813892, 1501935407, 74818018),
  (0, 1061, 74813883, 1501935167, 74818009),
  (0, 971, 74813871, 1501934987, 74817997),
  (0, 851, 74813858, 1501934747, 74817984),
  (0, 721, 74813852, 1501934487, 74817978),
  (0, 661, 74813847, 1501934367, 74817973),
  (0, 611, 74813845, 1501934267, 74817971),
  (0, 591, 74813842, 1501934227, 74817968),
  (0, 561, 74813838, 1501934167, 74817964),
  (0, 521, 74813836, 1501934087, 74817962)
]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hwinC0 : checkWinBlocks (primePats 524288 PLw) 750966523 74813793 winC0 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem hwinC1 : checkWinBlocks (primePats 524288 PLw) 759355131 75607420 winC1 = true := by decide +kernel
private theorem hwin_blks : checkWinBlocks (primePats 524288 PLw) 750966523 74813793 winBlks = true := by
  unfold winBlks
  rw [checkWinBlocks_append]
  rw [hwinC0, Bool.true_and]
  rw [show 750966523 + winC0.length * 524288 = 759355131 by decide]
  rw [show winBlocksEnd 74813793 winC0 = 75607420 by decide]
  exact hwinC1
private theorem hwin_qs : checkWinQueries 39200 4127 750966523 winBlks winQs = true := by decide +kernel
private def chain : List (ℕ × ℕ) :=
  (allRows.take 80).map (fun r => (r.x, r.piVal)) ++ winQs.map (fun e => (e.2.2.2.1, e.2.2.2.2))
private theorem hchain : checkChain 20 211212054 chain 74817962 = true := by decide +kernel
theorem bound : (bstep 20)^[850] 1748116320731 ≤ 74817962 := by
  have hp1 : ChebUB.chebIter 20 125 1748116320731 ≤ 211212054 := by
    exact le_of_eq (by decide +kernel : ChebUB.chebIter 20 125 1748116320731 = 211212054)
  have hwin_all := checkWinQueries_sound (k := 39200) (piKw := 4127) (A := 750966523) (base := 74813793) (by decide) hPLw hpiKw winBlks hfc0 hwin_blks winQs hwin_qs
  have hall : ∀ e ∈ chain, Nat.primeCounting e.1 ≤ e.2 := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h1
      exact le_of_eq (hlmo_all r (List.mem_of_mem_take hr))
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h2
      exact le_of_eq (hwin_all w hw)
  have hsteps : 125 + chain.length ≤ 850 := by decide +kernel
  exact backward_trap hsteps hp1 hall hchain
end Slope20

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H3_R1_H2_R1.H1 := by
  intro k hlo hhi
  interval_cases k
  · exact Slope19.bound
  · exact Slope20.bound
