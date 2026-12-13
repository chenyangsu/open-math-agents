import OMAReductions.R_Erdos89_erdos_89_R1_H2_R1_H2_R1_H1_R1
import Mathlib

open scoped BigOperators

namespace OMA.Proof_Erdos89_H1

/-! ### Part 1: Elementary arithmetic, squarefree decomposition, and sums of two squares -/

private lemma exists_sq_mul_sqfree (m : ℕ) (hm : 1 ≤ m) :
    ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ Squarefree t ∧ m = s ^ 2 * t := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hsq : Squarefree m
    · exact ⟨1, m, le_rfl, hm, hsq, by ring⟩
    · simp only [Squarefree, not_forall] at hsq
      obtain ⟨d, hd, hnu⟩ := hsq
      have hd0 : d ≠ 0 := by
        intro h0
        subst h0
        simp at hd
        omega
      have hd2 : 2 ≤ d := by
        by_contra hlt
        have hd1 : d = 1 := by omega
        subst hd1
        exact hnu isUnit_one
      obtain ⟨m', hm'⟩ := hd
      have hm'_pos : 1 ≤ m' := by
        by_contra h0
        have : m' = 0 := by omega
        subst this
        omega
      have hdd : 4 ≤ d * d := by nlinarith
      have hm'_lt : m' < m := by nlinarith
      obtain ⟨s', t, hs', ht, htsq, hm'_eq⟩ := ih m' hm'_lt hm'_pos
      refine ⟨d * s', t, by nlinarith, ht, htsq, ?_⟩
      rw [hm', hm'_eq]
      ring

private lemma dvd_both_of_dvd_sum_sq {p x y : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hdvd : p ∣ x ^ 2 + y ^ 2) : p ∣ x ∧ p ∣ y := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hcast : ((x : ZMod p) ^ 2 + (y : ZMod p) ^ 2) = 0 := by
    have h0 : ((x ^ 2 + y ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    simpa [Nat.cast_add, Nat.cast_pow] using h0
  have hy : p ∣ y := by
    by_contra hny
    have hy0 : (y : ZMod p) ≠ 0 := fun h => hny ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have hsq : ((x : ZMod p) * (y : ZMod p)⁻¹) ^ 2 = -1 := by
      have h1 : (x : ZMod p) ^ 2 = -((y : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left hcast
      calc ((x : ZMod p) * (y : ZMod p)⁻¹) ^ 2
          = (x : ZMod p) ^ 2 * ((y : ZMod p) ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
        _ = -((y : ZMod p) ^ 2) * ((y : ZMod p) ^ 2)⁻¹ := by rw [h1]
        _ = -((y : ZMod p) ^ 2 * ((y : ZMod p) ^ 2)⁻¹) := by ring
        _ = -1 := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hy0)]
    have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp ⟨_, by rw [← sq]; exact hsq.symm⟩
    exact hne3 hp4
  have hx : p ∣ x := by
    have hy2 : p ∣ y ^ 2 := dvd_pow hy (by omega)
    have hx2 : p ∣ x ^ 2 := (Nat.dvd_add_left hy2).mp hdvd
    exact hp.dvd_of_dvd_pow hx2
  exact ⟨hx, hy⟩

private lemma no_prime_3mod4_dvd_sqfree_of_sum_sq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    ∀ s t x y : ℕ, 1 ≤ s → 1 ≤ t → Squarefree t → x ^ 2 + y ^ 2 = s ^ 2 * t → ¬ p ∣ t := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro t x y hs ht hsq heq hpt
    have hsum : p ∣ x ^ 2 + y ^ 2 := by
      rw [heq]
      exact dvd_mul_of_dvd_right hpt (s ^ 2)
    obtain ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ := dvd_both_of_dvd_sum_sq hp hp4 hsum
    have heq2 : p ^ 2 * (x' ^ 2 + y' ^ 2) = s ^ 2 * t := by
      rw [← heq, hx', hy']
      ring
    by_cases hps : p ∣ s
    · obtain ⟨s', hs'⟩ := hps
      have hs'_pos : 1 ≤ s' := by
        by_contra h0
        have : s' = 0 := by omega
        subst this
        omega
      have hs'_lt : s' < s := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have heq3 : p ^ 2 * (x' ^ 2 + y' ^ 2) = p ^ 2 * (s' ^ 2 * t) := by
        rw [heq2, hs']
        ring
      have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
      have heq4 : x' ^ 2 + y' ^ 2 = s' ^ 2 * t := Nat.eq_of_mul_eq_mul_left hp2_pos heq3
      exact ih s' hs'_lt t x' y' hs'_pos ht hsq heq4 hpt
    · have hcop : (p ^ 2).Coprime (s ^ 2) := (hp.coprime_iff_not_dvd.mpr hps).pow 2 2
      have hp2_dvd : p ^ 2 ∣ s ^ 2 * t := ⟨x' ^ 2 + y' ^ 2, heq2.symm⟩
      have hp2_t : p ^ 2 ∣ t := hcop.dvd_of_dvd_mul_left hp2_dvd
      have hpp_t : p * p ∣ t := by simpa [sq] using hp2_t
      have hunit : IsUnit p := hsq p hpp_t
      exact hp.ne_one (Nat.isUnit_iff.mp hunit)

private lemma coprime_div_of_squarefree {d e : ℕ} (hsq : Squarefree d) (he : e ∣ d) :
    e.Coprime (d / e) := by
  by_contra hnc
  have hg1 : Nat.gcd e (d / e) ≠ 1 := hnc
  have hg0 : Nat.gcd e (d / e) ≠ 0 := by
    intro h0
    have he0 : e = 0 := (Nat.gcd_eq_zero_iff.mp h0).1
    subst he0
    have hd0 : d = 0 := zero_dvd_iff.mp he
    subst hd0
    exact hsq.ne_zero rfl
  let p := (Nat.gcd e (d / e)).minFac
  have hp : p.Prime := Nat.minFac_prime hg1
  have hpg : p ∣ Nat.gcd e (d / e) := Nat.minFac_dvd _
  have hpe : p ∣ e := dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpde : p ∣ d / e := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hpp : p * p ∣ d := by
    rw [← Nat.mul_div_cancel' he]
    exact mul_dvd_mul hpe hpde
  exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))

/-! ### Part 2: Analytic elementary bounds (harmonic sums, inverse squares, and chi4) -/

private lemma sum_Icc_one_succ {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (m + 1), f k = (∑ k ∈ Finset.Icc 1 m, f k) + f (m + 1) := by
  have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : m + 1 ∉ Finset.Icc 1 m := by
    simp only [Finset.mem_Icc]
    omega
  rw [hins, Finset.sum_insert hnot, add_comm]

private lemma sum_inv_sq_Icc_le_sub (a : ℕ) (ha : 2 ≤ a) :
    ∀ b : ℕ, a - 1 ≤ b →
      ∑ s ∈ Finset.Icc a b, (1 : ℝ) / ((s : ℝ) ^ 2) ≤
        1 / ((a - 1 : ℕ) : ℝ) - 1 / (b : ℝ) := by
  intro b hb
  induction b with
  | zero => omega
  | succ m ih =>
    by_cases hm : a - 1 ≤ m
    · have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : m + 1 ∉ Finset.Icc a m := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnot]
      have hih := ih hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have : 1 ≤ m := by omega
        positivity
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        have hdiff : (1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) =
            1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp
          ring
        rw [hdiff, one_div_le_one_div (pow_pos hm1_pos 2) (mul_pos hm_pos hm1_pos)]
        push_cast
        nlinarith
      linarith
    · have hEq : m + 1 = a - 1 := by omega
      have hEmpty : Finset.Icc a (m + 1) = ∅ := by
        ext x
        simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      rw [hEmpty, Finset.sum_empty, hEq, sub_self]

private lemma sum_inv_sq_Icc_le (a b : ℕ) (ha : 2 ≤ a) :
    ∑ s ∈ Finset.Icc a b, (1 : ℝ) / ((s : ℝ) ^ 2) ≤ 1 / ((a - 1 : ℕ) : ℝ) := by
  by_cases hb : a - 1 ≤ b
  · have h := sum_inv_sq_Icc_le_sub a ha b hb
    have hb_nonneg : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith
  · have hEmpty : Finset.Icc a b = ∅ := by
      ext x
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hEmpty, Finset.sum_empty]
    positivity

private lemma sum_inv_sq_one_to_le (R : ℕ) :
    ∑ s ∈ Finset.Icc 1 R, (1 : ℝ) / ((s : ℝ) ^ 2) ≤ 2 := by
  by_cases hR : R = 0
  · subst hR
    have : Finset.Icc 1 0 = ∅ := by decide
    rw [this, Finset.sum_empty]
    norm_num
  · have hins : Finset.Icc 1 R = insert 1 (Finset.Icc 2 R) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 R := by
      simp only [Finset.mem_Icc]
      omega
    rw [hins, Finset.sum_insert hnot]
    have h2 := sum_inv_sq_Icc_le 2 R (by omega)
    norm_num at h2 ⊢
    linarith

private lemma harmonic_le_one_add_log :
    ∀ M : ℕ, 1 ≤ M → ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  intro M hM
  induction M with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      norm_num
    · have hk1 : 1 ≤ k := by omega
      rw [sum_Icc_one_succ]
      have hih := ih hk1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have halg : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      rw [halg] at hlog
      linarith

private lemma log_add_one_le_harmonic :
    ∀ M : ℕ, Real.log ((M + 1 : ℕ) : ℝ) ≤ ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) := by
  intro M
  induction M with
  | zero =>
    have : Finset.Icc 1 0 = ∅ := by decide
    rw [this, Finset.sum_empty]
    norm_num
  | succ k ih =>
    rw [sum_Icc_one_succ]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk2_pos hk1_pos)
    rw [Real.log_div hk2_pos.ne' hk1_pos.ne'] at hlog
    have halg : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [halg] at hlog
    have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    linarith

private lemma half_log_le_odd_harmonic (z : ℕ) (hz : 1 ≤ z) :
    (1 / 2 : ℝ) * Real.log (z : ℝ) ≤
      ∑ n ∈ (Finset.Icc 1 z).filter Odd, (1 : ℝ) / (n : ℝ) := by
  let K := z / 2
  have hz_le : z ≤ 2 * K + 1 := by omega
  have hlog_le : Real.log (z : ℝ) ≤ Real.log ((2 * K + 1 : ℕ) : ℝ) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast hz_le
  have hharm := log_add_one_le_harmonic (2 * K)
  have hpair_gen : ∀ m : ℕ, ∑ i ∈ Finset.Icc 1 (2 * m), (1 : ℝ) / (i : ℝ) ≤
      2 * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((2 * k - 1 : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero =>
      have : Finset.Icc 1 0 = ∅ := by decide
      simp [this]
    | succ j ih =>
      have h2j : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
      rw [h2j, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, mul_add]
      have hle : (1 : ℝ) / ((2 * j + 1 + 1 : ℕ) : ℝ) ≤ 1 / ((2 * j + 1 : ℕ) : ℝ) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * j + 1 + 1)
      have hodd : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      rw [hodd]
      linarith
  have hpair := hpair_gen K
  have hsub : ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((2 * k - 1 : ℕ) : ℝ) ≤
      ∑ n ∈ (Finset.Icc 1 z).filter Odd, (1 : ℝ) / (n : ℝ) := by
    have himg : (Finset.Icc 1 K).image (fun k : ℕ => (2 * k - 1 : ℕ)) ⊆ (Finset.Icc 1 z).filter Odd := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ⟨k - 1, by omega⟩⟩
    have hinj : Set.InjOn (fun k : ℕ => (2 * k - 1 : ℕ)) (Finset.Icc 1 K : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      omega
    calc ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((2 * k - 1 : ℕ) : ℝ)
        = ∑ n ∈ (Finset.Icc 1 K).image (fun k : ℕ => (2 * k - 1 : ℕ)), (1 : ℝ) / ((n : ℕ) : ℝ) := by
            rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      _ ≤ ∑ n ∈ (Finset.Icc 1 z).filter Odd, (1 : ℝ) / ((n : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
  linarith

/-! ### Part 3: Dirichlet character chi4 and divisor sum r4 -/

private def chi4 (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

private lemma chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  rw [Nat.mul_mod]
  set ra := a % 4
  set rb := b % 4
  have hra : ra < 4 := Nat.mod_lt a (by omega)
  have hrb : rb < 4 := Nat.mod_lt b (by omega)
  interval_cases ra <;> interval_cases rb <;> rfl

private lemma chi4_pow (a k : ℕ) : chi4 (a ^ k) = (chi4 a) ^ k := by
  induction k with
  | zero => simp [chi4]
  | succ m ih => rw [pow_succ, pow_succ, chi4_mul, ih]

private def r4 (n : ℕ) : ℤ := ∑ d ∈ n.divisors, chi4 d

private lemma r4_mul_of_coprime {a b : ℕ} (h : a.Coprime b) :
    r4 (a * b) = r4 a * r4 b := by
  unfold r4
  rw [h.divisors_mul, Finset.sum_map]
  change (∑ x ∈ (a.divisors ×ˢ b.divisors).attach, chi4 (x.val.1 * x.val.2)) = _
  rw [Finset.sum_attach (f := fun x : ℕ × ℕ => chi4 (x.1 * x.2))]
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => chi4_mul i j

private lemma sum_neg_one_pow_range_nonneg (k : ℕ) :
    0 ≤ ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i := by
  have h : ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i = if k % 2 = 0 then 1 else 0 := by
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hm : m % 2 = 0
      · have h1 : (m + 1) % 2 ≠ 0 := by omega
        have hev : Even m := Nat.even_iff.mpr hm
        rw [if_pos hm, if_neg h1, pow_succ, hev.neg_one_pow]
        ring
      · have h1 : (m + 1) % 2 = 0 := by omega
        have hodd : Odd m := Nat.odd_iff.mpr (by omega)
        rw [if_neg hm, if_pos h1, pow_succ, hodd.neg_one_pow]
        ring
  rw [h]
  split_ifs <;> omega

private lemma r4_prime_pow_nonneg {p : ℕ} (hp : p.Prime) (k : ℕ) : 0 ≤ r4 (p ^ k) := by
  unfold r4
  rw [Nat.sum_divisors_prime_pow hp]
  rcases hp.eq_two_or_odd with rfl | hodd
  · rw [Finset.sum_range_succ']
    have hzero : ∀ i ∈ Finset.range k, chi4 (2 ^ (i + 1)) = 0 := by
      intro i _
      have h2 : 2 ^ (i + 1) % 2 = 0 := by
        rw [pow_succ']
        omega
      simp only [chi4]
      split_ifs <;> omega
    rw [Finset.sum_eq_zero hzero, zero_add]
    decide
  · rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
    · have hterm : ∀ i ∈ Finset.range (k + 1), chi4 (p ^ i) = 1 := by
        intro i _
        rw [chi4_pow]
        have : chi4 p = 1 := by simp [chi4, h1]
        rw [this, one_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact Nat.cast_nonneg _
    · have hterm : ∀ i ∈ Finset.range (k + 1), chi4 (p ^ i) = (-1 : ℤ) ^ i := by
        intro i _
        rw [chi4_pow]
        have : chi4 p = -1 := by simp [chi4, h3]
        rw [this]
      rw [Finset.sum_congr rfl hterm]
      exact sum_neg_one_pow_range_nonneg k

private lemma exists_prime_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 1 ≤ n → ∃ k m : ℕ, ¬ p ∣ m ∧ n = p ^ k * m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hpn : p ∣ n
    · obtain ⟨n', hn'⟩ := hpn
      have hn'_pos : 1 ≤ n' := by
        by_contra h0
        have : n' = 0 := by omega
        subst this
        omega
      have hn'_lt : n' < n := by
        have hp2 := hp.two_le
        nlinarith
      obtain ⟨k, m, hpm, heq⟩ := ih n' hn'_lt hn'_pos
      refine ⟨k + 1, m, hpm, ?_⟩
      rw [hn', heq, pow_succ']
      ring
    · exact ⟨0, n, hpn, by ring⟩

private lemma r4_nonneg (n : ℕ) : 0 ≤ r4 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst hn0; rfl
    · by_cases hn1 : n = 1
      · subst hn1; decide
      · have hn2 : 2 ≤ n := by omega
        let p := n.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hpn : p ∣ n := Nat.minFac_dvd n
        obtain ⟨k, m, hpm, hnm⟩ := exists_prime_pow_mul_not_dvd hp n (by omega)
        have hk1 : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          subst hk0
          simp at hnm
          rw [hnm] at hpn
          exact hpm hpn
        have hm_pos : 1 ≤ m := by
          by_contra h0
          have hm0 : m = 0 := by omega
          subst hm0
          simp at hnm
          omega
        have hm_lt : m < n := by
          have hp2 : 2 ≤ p ^ k := by
            calc 2 ≤ p := hp.two_le
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk1
          nlinarith
        have hcop : (p ^ k).Coprime m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left k
        rw [hnm, r4_mul_of_coprime hcop]
        exact mul_nonneg (r4_prime_pow_nonneg hp k) (ih m hm_lt)

private lemma mod_four_eq_one_of_primes {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1) : n % 4 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1; rfl
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hp4 : p % 4 = 1 := h p hp hpn
      obtain ⟨m, hm⟩ := hpn
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have : m = 0 := by omega
        subst this
        omega
      have hm_lt : m < n := by
        have := hp.two_le
        nlinarith
      have hm4 : m % 4 = 1 := ih m hm_lt hm_pos (fun q hq hqm => h q hq (dvd_trans hqm ⟨p, by rw [hm, mul_comm]⟩))
      rw [hm, Nat.mul_mod, hp4, hm4]

private lemma r4_eq_card_divisors_of_primes {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1) : r4 n = (n.divisors.card : ℤ) := by
  unfold r4
  have hall : ∀ d ∈ n.divisors, chi4 d = 1 := by
    intro d hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hd4 : d % 4 = 1 := mod_four_eq_one_of_primes hd_pos (fun p hp hpd => h p hp (dvd_trans hpd hdn))
    simp [chi4, hd4]
  rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma chi4_partial_sum_step (m : ℕ) :
    (∑ d ∈ Finset.Icc 1 (4 * m + 1), (chi4 d : ℝ) / (d : ℝ) ≤ 1) ∧
    (∑ d ∈ Finset.Icc 1 (4 * m + 3), (chi4 d : ℝ) / (d : ℝ) ≤
      1 - 1 / ((4 * m + 3 : ℕ) : ℝ)) := by
  induction m with
  | zero =>
    have h1 : Finset.Icc 1 1 = {1} := by decide
    have h3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
    constructor
    · rw [h1, Finset.sum_singleton]; norm_num [chi4]
    · rw [h3]; norm_num [chi4]
  | succ j ih =>
    have h4 : chi4 (4 * j + 4) = 0 := by simp only [chi4]; split_ifs <;> omega
    have h5 : chi4 (4 * j + 5) = 1 := by simp only [chi4]; split_ifs <;> omega
    have h6 : chi4 (4 * j + 6) = 0 := by simp only [chi4]; split_ifs <;> omega
    have h7 : chi4 (4 * j + 7) = -1 := by simp only [chi4]; split_ifs <;> omega
    have heq5 : 4 * (j + 1) + 1 = 4 * j + 5 := by omega
    have heq7 : 4 * (j + 1) + 3 = 4 * j + 7 := by omega
    have hsum5 : ∑ d ∈ Finset.Icc 1 (4 * j + 5), (chi4 d : ℝ) / (d : ℝ) =
        (∑ d ∈ Finset.Icc 1 (4 * j + 3), (chi4 d : ℝ) / (d : ℝ)) +
          1 / ((4 * j + 5 : ℕ) : ℝ) := by
      rw [show 4 * j + 5 = (4 * j + 4) + 1 by omega, sum_Icc_one_succ,
        show 4 * j + 4 = (4 * j + 3) + 1 by omega, sum_Icc_one_succ, h4, h5]
      simp
    have hle5 : ∑ d ∈ Finset.Icc 1 (4 * j + 5), (chi4 d : ℝ) / (d : ℝ) ≤ 1 := by
      rw [hsum5]
      have hcmp : (1 : ℝ) / ((4 * j + 5 : ℕ) : ℝ) ≤ 1 / ((4 * j + 3 : ℕ) : ℝ) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (by omega : 4 * j + 3 ≤ 4 * j + 5)
      linarith [ih.2]
    have hsum7 : ∑ d ∈ Finset.Icc 1 (4 * j + 7), (chi4 d : ℝ) / (d : ℝ) =
        (∑ d ∈ Finset.Icc 1 (4 * j + 5), (chi4 d : ℝ) / (d : ℝ)) -
          1 / ((4 * j + 7 : ℕ) : ℝ) := by
      rw [show 4 * j + 7 = (4 * j + 6) + 1 by omega, sum_Icc_one_succ,
        show 4 * j + 6 = (4 * j + 5) + 1 by omega, sum_Icc_one_succ, h6, h7]
      push_cast
      ring
    rw [heq5, heq7]
    exact ⟨hle5, by rw [hsum7]; linarith⟩

private lemma chi4_partial_sum_le_one (K : ℕ) :
    ∑ d ∈ Finset.Icc 1 K, (chi4 d : ℝ) / (d : ℝ) ≤ 1 := by
  by_cases hK : K = 0
  · subst hK
    have : Finset.Icc 1 0 = ∅ := by decide
    rw [this, Finset.sum_empty]
    norm_num
  · let q := (K - 1) / 4
    let r := (K - 1) % 4
    have hr : r < 4 := Nat.mod_lt _ (by omega)
    have hKeq : K = 4 * q + r + 1 := by omega
    have hstep := chi4_partial_sum_step q
    interval_cases r
    · have : K = 4 * q + 1 := by omega
      rw [this]; exact hstep.1
    · have : K = (4 * q + 1) + 1 := by omega
      rw [this, sum_Icc_one_succ]
      have h0 : chi4 (4 * q + 1 + 1) = 0 := by simp only [chi4]; split_ifs <;> omega
      rw [h0]; simp; exact hstep.1
    · have : K = 4 * q + 3 := by omega
      rw [this]
      have hpos : (0 : ℝ) ≤ 1 / ((4 * q + 3 : ℕ) : ℝ) := by positivity
      linarith [hstep.2]
    · have : K = (4 * q + 3) + 1 := by omega
      rw [this, sum_Icc_one_succ]
      have h0 : chi4 (4 * q + 3 + 1) = 0 := by simp only [chi4]; split_ifs <;> omega
      rw [h0]
      have hpos : (0 : ℝ) ≤ 1 / ((4 * q + 3 : ℕ) : ℝ) := by positivity
      simp
      linarith [hstep.2]

private lemma sum_r4_div_le_harmonic (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (r4 n : ℝ) / (n : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) := by
  have hlhs : ∑ n ∈ Finset.Icc 1 M, (r4 n : ℝ) / (n : ℝ) =
      ∑ x ∈ (Finset.Icc 1 M).sigma (fun n => n.divisors), (chi4 x.2 : ℝ) / (x.1 : ℝ) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold r4
    rw [Int.cast_sum, Finset.sum_div]
  have hrhs : ∑ m ∈ Finset.Icc 1 M, (1 / (m : ℝ)) *
        ∑ d ∈ Finset.Icc 1 (M / m), (chi4 d : ℝ) / (d : ℝ) =
      ∑ y ∈ (Finset.Icc 1 M).sigma (fun m => Finset.Icc 1 (M / m)),
        (chi4 y.2 : ℝ) / ((y.1 * y.2 : ℕ) : ℝ) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    push_cast
    ring
  have hbij : ∑ y ∈ (Finset.Icc 1 M).sigma (fun m => Finset.Icc 1 (M / m)),
        (chi4 y.2 : ℝ) / ((y.1 * y.2 : ℕ) : ℝ) =
      ∑ x ∈ (Finset.Icc 1 M).sigma (fun n => n.divisors), (chi4 x.2 : ℝ) / (x.1 : ℝ) := by
    refine Finset.sum_nbij (fun y => ⟨y.1 * y.2, y.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hy ⊢
      have hmul_le : y.1 * y.2 ≤ M := by
        calc y.1 * y.2 ≤ y.1 * (M / y.1) := Nat.mul_le_mul_left y.1 hy.2.2
          _ ≤ M := Nat.mul_div_le M y.1
      have hmul_pos : 1 ≤ y.1 * y.2 := by nlinarith
      exact ⟨⟨hmul_pos, hmul_le⟩, ⟨dvd_mul_left y.2 y.1, by omega⟩⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hy₁ hy₂
      have h2 : y₁.2 = y₂.2 := congrArg Sigma.snd heq
      have h12 : y₁.1 * y₁.2 = y₂.1 * y₂.2 := congrArg Sigma.fst heq
      rw [h2] at h12
      have h1 : y₁.1 = y₂.1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < y₂.2) h12
      cases y₁; cases y₂
      simp only at h1 h2
      subst h1; subst h2; rfl
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
      obtain ⟨⟨hx1, hxM⟩, ⟨hdvd, _⟩⟩ := hx
      have hd_pos : 1 ≤ x.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
      let m := x.1 / x.2
      have hmd : m * x.2 = x.1 := Nat.div_mul_cancel hdvd
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
      have hm_le : m ≤ M := by nlinarith
      have hd_le : x.2 ≤ M / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, hmd]; exact hxM)
      refine ⟨⟨m, x.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc]
        exact ⟨⟨hm_pos, hm_le⟩, ⟨hd_pos, hd_le⟩⟩
      · cases x; simp only at hmd ⊢; simp [hmd]
  rw [hlhs, ← hbij, ← hrhs]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm_nonneg : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  calc (1 / (m : ℝ)) * ∑ d ∈ Finset.Icc 1 (M / m), (chi4 d : ℝ) / (d : ℝ)
      ≤ (1 / (m : ℝ)) * 1 := mul_le_mul_of_nonneg_left (chi4_partial_sum_le_one _) hm_nonneg
    _ = 1 / (m : ℝ) := mul_one _

/-! ### Part 4: Sets A1(z), D(z), and lower bound on G(z) -/

open scoped Classical

private noncomputable def A1 (z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun a => ∀ p : ℕ, p.Prime → p ∣ a → p % 4 = 1)

private noncomputable def D (z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → p % 4 = 3)

private noncomputable def S1 (z : ℕ) : ℝ :=
  ∑ a ∈ A1 z, (1 : ℝ) / (a : ℝ)

private noncomputable def G (z : ℕ) : ℝ :=
  ∑ e ∈ D z, (1 : ℝ) / (Nat.totient e : ℝ)

private lemma S1_sq_le (z : ℕ) (hz : 1 ≤ z) :
    (S1 z) ^ 2 ≤ 1 + 2 * Real.log (z : ℝ) := by
  have hsq : (S1 z) ^ 2 =
      ∑ p ∈ A1 z ×ˢ A1 z, (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) := by
    unfold S1
    rw [sq, Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    push_cast
    ring
  have hmaps : ∀ p ∈ A1 z ×ˢ A1 z, p.1 * p.2 ∈ Finset.Icc 1 (z * z) := by
    intro p hp
    simp only [Finset.mem_product, A1, Finset.mem_filter, Finset.mem_Icc] at hp
    simp only [Finset.mem_Icc]
    exact ⟨by nlinarith, Nat.mul_le_mul hp.1.1.2 hp.2.1.2⟩
  have hfib : ∑ p ∈ A1 z ×ˢ A1 z, (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 (z * z), (r4 n : ℝ) / (n : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun n hn => ?_
    simp only [Finset.mem_Icc] at hn
    let F := (A1 z ×ˢ A1 z).filter (fun p => p.1 * p.2 = n)
    have heq_f : ∑ p ∈ F, (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) = (F.card : ℝ) / (n : ℝ) := by
      have hcon : ∀ p ∈ F, (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) = 1 / (n : ℝ) := by
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [heq_f]
    apply div_le_div_of_nonneg_right _ (by positivity)
    by_cases hne : F.Nonempty
    · obtain ⟨⟨a₀, b₀⟩, h₀⟩ := hne
      simp only [F, Finset.mem_filter, Finset.mem_product, A1, Finset.mem_Icc] at h₀
      have hn_primes : ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1 := by
        intro p hp hpn
        rw [← h₀.2] at hpn
        rcases hp.dvd_mul.mp hpn with hpa | hpb
        · exact h₀.1.1.2 p hp hpa
        · exact h₀.1.2.2 p hp hpb
      have hr4_eq : r4 n = (n.divisors.card : ℤ) := r4_eq_card_divisors_of_primes hn.1 hn_primes
      have hcard_le : F.card ≤ n.divisors.card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro p hp
          simp only [F, Finset.mem_coe, Finset.mem_filter] at hp
          simp only [Finset.mem_coe, Nat.mem_divisors]
          exact ⟨⟨p.2, hp.2.symm⟩, by omega⟩
        · intro p₁ hp₁ p₂ hp₂ hfst
          simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, A1, Finset.mem_Icc] at hp₁ hp₂
          have h1 : p₁.1 = p₂.1 := hfst
          have hmul : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by rw [hp₁.2, ← hp₂.2, h1]
          have h2 : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p₁.1) hmul
          exact Prod.ext h1 h2
      have hcast : (F.card : ℤ) ≤ r4 n := by rw [hr4_eq]; exact_mod_cast hcard_le
      exact_mod_cast hcast
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.card_empty, Nat.cast_zero]
      exact_mod_cast r4_nonneg n
  have hharm := sum_r4_div_le_harmonic (z * z)
  have hlog := harmonic_le_one_add_log (z * z) (by nlinarith)
  have hlog_zz : Real.log ((z * z : ℕ) : ℝ) = 2 * Real.log (z : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    ring
  rw [hsq]
  linarith

private lemma odd_factor_A1_sq_D (z : ℕ) :
    ∀ n : ℕ, 1 ≤ n → n ≤ z → Odd n →
      ∃ a ∈ A1 z, ∃ s ∈ Finset.Icc 1 z, ∃ e ∈ D z, n = a * s ^ 2 * e := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1 hnz hodd
    by_cases hn_one : n = 1
    · subst hn_one
      refine ⟨1, ?_, 1, ?_, 1, ?_, by ring⟩
      · simp only [A1, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨le_rfl, hnz⟩, fun p hp h => (hp.not_dvd_one h).elim⟩
      · simp only [Finset.mem_Icc]; exact ⟨le_rfl, hnz⟩
      · simp only [D, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨le_rfl, hnz⟩, squarefree_one, fun p hp h => (hp.not_dvd_one h).elim⟩
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hp_odd : Odd p := by
        rcases hp.eq_two_or_odd with hp2 | hpo
        · exfalso
          obtain ⟨k, hk⟩ := hodd
          obtain ⟨m, hm⟩ := hpn
          rw [hp2] at hm
          omega
        · exact Nat.odd_iff.mpr hpo
      have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by
        obtain ⟨t, ht⟩ := hp_odd
        omega
      rcases hp_mod with hp1 | hp3
      · obtain ⟨m, hm⟩ := hpn
        have hm_pos : 1 ≤ m := by
          by_contra h0
          have : m = 0 := by omega
          subst this; omega
        have hm_lt : m < n := by have := hp.two_le; nlinarith
        have hm_odd : Odd m := by
          by_contra hne
          rw [Nat.not_odd_iff_even] at hne
          have h2n : Even n := by rw [hm]; exact hne.mul_left p
          exact (Nat.not_even_iff_odd.mpr hodd) h2n
        obtain ⟨a, ha, s, hs, e, he, hmeq⟩ := ih m hm_lt hm_pos (by omega) hm_odd
        simp only [A1, Finset.mem_filter, Finset.mem_Icc] at ha
        simp only [Finset.mem_Icc] at hs
        simp only [D, Finset.mem_filter, Finset.mem_Icc] at he
        refine ⟨p * a, ?_, s, Finset.mem_Icc.mpr hs, e, ?_, ?_⟩
        · simp only [A1, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨Nat.mul_pos hp.pos ha.1.1, ?_⟩, ?_⟩
          · have hpa_le : p * a ≤ p * m := by
              have ha_le : a ≤ m := by
                have hs1 : 1 ≤ s ^ 2 := by nlinarith [hs.1]
                have hse : 1 ≤ s ^ 2 * e := Nat.mul_pos hs1 he.1.1
                have h1 : a * 1 ≤ a * (s ^ 2 * e) := Nat.mul_le_mul_left a hse
                have h2 : a * (s ^ 2 * e) = m := by rw [hmeq]; ring
                omega
              exact Nat.mul_le_mul_left p ha_le
            omega
          · intro q hq hqpa
            rcases hq.dvd_mul.mp hqpa with hqp | hqa
            · have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
              subst this; exact hp1
            · exact ha.2 q hq hqa
        · simp only [D, Finset.mem_filter, Finset.mem_Icc]; exact he
        · rw [hm, hmeq]; ring
      · by_cases hpp : p * p ∣ n
        · obtain ⟨m, hm⟩ := hpp
          have hm_pos : 1 ≤ m := by
            by_contra h0
            have : m = 0 := by omega
            subst this; omega
          have hm_lt : m < n := by
            have hp2 : 2 ≤ p := hp.two_le
            have hpp4 : 4 ≤ p * p := by nlinarith
            nlinarith
          have hm_odd : Odd m := by
            by_contra hne
            rw [Nat.not_odd_iff_even] at hne
            have h2n : Even n := by rw [hm]; exact hne.mul_left (p * p)
            exact (Nat.not_even_iff_odd.mpr hodd) h2n
          obtain ⟨a, ha, s, hs, e, he, hmeq⟩ := ih m hm_lt hm_pos (by omega) hm_odd
          simp only [A1, Finset.mem_filter, Finset.mem_Icc] at ha
          simp only [Finset.mem_Icc] at hs
          simp only [D, Finset.mem_filter, Finset.mem_Icc] at he
          refine ⟨a, ?_, p * s, ?_, e, ?_, ?_⟩
          · simp only [A1, Finset.mem_filter, Finset.mem_Icc]; exact ha
          · simp only [Finset.mem_Icc]
            have hps_pos : 1 ≤ p * s := Nat.mul_pos hp.pos hs.1
            refine ⟨hps_pos, ?_⟩
            have hps_le : p * s ≤ (p * s) ^ 2 := by nlinarith
            have hsq_le : (p * s) ^ 2 ≤ n := by
              have h1 : 1 ≤ a * e := Nat.mul_pos ha.1.1 he.1.1
              have h2 : n = (a * e) * (p * s) ^ 2 := by rw [hm, hmeq]; ring
              nlinarith
            omega
          · simp only [D, Finset.mem_filter, Finset.mem_Icc]; exact he
          · rw [hm, hmeq]; ring
        · obtain ⟨m, hm⟩ := hpn
          have hm_pos : 1 ≤ m := by
            by_contra h0
            have : m = 0 := by omega
            subst this; omega
          have hm_lt : m < n := by have := hp.two_le; nlinarith
          have hpm_not : ¬ p ∣ m := by
            intro hpm
            obtain ⟨r, hr⟩ := hpm
            exact hpp ⟨r, by rw [hm, hr]; ring⟩
          have hm_odd : Odd m := by
            by_contra hne
            rw [Nat.not_odd_iff_even] at hne
            have h2n : Even n := by rw [hm]; exact hne.mul_left p
            exact (Nat.not_even_iff_odd.mpr hodd) h2n
          obtain ⟨a, ha, s, hs, e, he, hmeq⟩ := ih m hm_lt hm_pos (by omega) hm_odd
          simp only [A1, Finset.mem_filter, Finset.mem_Icc] at ha
          simp only [Finset.mem_Icc] at hs
          simp only [D, Finset.mem_filter, Finset.mem_Icc] at he
          have hpe_not : ¬ p ∣ e := fun hpe => hpm_not (dvd_trans hpe ⟨a * s ^ 2, by rw [hmeq]; ring⟩)
          have hcop : p.Coprime e := hp.coprime_iff_not_dvd.mpr hpe_not
          refine ⟨a, ?_, s, Finset.mem_Icc.mpr hs, p * e, ?_, ?_⟩
          · simp only [A1, Finset.mem_filter, Finset.mem_Icc]; exact ha
          · simp only [D, Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨Nat.mul_pos hp.pos he.1.1, ?_⟩, (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, he.2.1⟩, ?_⟩
            · have he_le : e ≤ m := by
                have h1 : 1 ≤ a * s ^ 2 := Nat.mul_pos ha.1.1 (by nlinarith [hs.1])
                nlinarith
              have hpe_le : p * e ≤ p * m := Nat.mul_le_mul_left p he_le
              omega
            · intro q hq hqpe
              rcases hq.dvd_mul.mp hqpe with hqp | hqe
              · have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
                subst this; exact hp3
              · exact he.2.2 q hq hqe
          · rw [hm, hmeq]; ring

private lemma sum_le_sum_of_surj {α β : Type*} [DecidableEq β]
    (s : Finset β) (t : Finset α) (f : α → β) (g : β → ℝ)
    (hg' : ∀ a ∈ t, 0 ≤ g (f a))
    (hsurj : ∀ b ∈ s, ∃ a ∈ t, f a = b) :
    ∑ b ∈ s, g b ≤ ∑ a ∈ t, g (f a) := by
  classical
  have h1 : ∀ b ∈ s, g b ≤ ∑ a ∈ t.filter (fun a => f a = b), g (f a) := by
    intro b hb
    obtain ⟨a₀, ha₀t, ha₀f⟩ := hsurj b hb
    have ha₀ : a₀ ∈ t.filter (fun a => f a = b) := Finset.mem_filter.mpr ⟨ha₀t, ha₀f⟩
    calc g b = g (f a₀) := by rw [ha₀f]
      _ ≤ ∑ a ∈ t.filter (fun a => f a = b), g (f a) :=
        Finset.single_le_sum (fun a ha => hg' a (Finset.mem_filter.mp ha).1) ha₀
  calc ∑ b ∈ s, g b ≤ ∑ b ∈ s, ∑ a ∈ t.filter (fun a => f a = b), g (f a) :=
        Finset.sum_le_sum h1
    _ = ∑ a ∈ t.filter (fun a => f a ∈ s), g (f a) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun a ha => (Finset.mem_filter.mp ha).2)]
        refine Finset.sum_congr rfl fun b hb => Finset.sum_congr ?_ (fun _ _ => rfl)
        ext a; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hat, hfa⟩ => ⟨⟨hat, hfa ▸ hb⟩, hfa⟩, fun ⟨⟨hat, _⟩, hfa⟩ => ⟨hat, hfa⟩⟩
    _ ≤ ∑ a ∈ t, g (f a) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a ha _ => hg' a ha)

private lemma G_lower_bound (z : ℕ) (hz : 4 ≤ z) :
    (1 / 8 : ℝ) * (Real.log (z : ℝ)).sqrt ≤ G z := by
  have hodd_le : ∑ n ∈ (Finset.Icc 1 z).filter Odd, (1 : ℝ) / (n : ℝ) ≤
      S1 z * (∑ s ∈ Finset.Icc 1 z, (1 : ℝ) / ((s : ℝ) ^ 2)) *
        (∑ e ∈ D z, (1 : ℝ) / (e : ℝ)) := by
    let T := A1 z ×ˢ (Finset.Icc 1 z ×ˢ D z)
    let f : ℕ × ℕ × ℕ → ℕ := fun x => x.1 * x.2.1 ^ 2 * x.2.2
    have hsurj : ∀ n ∈ (Finset.Icc 1 z).filter Odd, ∃ x ∈ T, f x = n := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨a, ha, s, hs, e, he, hneq⟩ := odd_factor_A1_sq_D z n hn.1.1 hn.1.2 hn.2
      exact ⟨(a, s, e), Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hs, he⟩⟩, hneq.symm⟩
    have hle := sum_le_sum_of_surj ((Finset.Icc 1 z).filter Odd) T f
      (fun n => (1 : ℝ) / (n : ℝ)) (fun _ _ => by positivity) hsurj
    have hprod : ∑ x ∈ T, (1 : ℝ) / ((f x : ℕ) : ℝ) =
        S1 z * (∑ s ∈ Finset.Icc 1 z, (1 : ℝ) / ((s : ℝ) ^ 2)) *
          (∑ e ∈ D z, (1 : ℝ) / (e : ℝ)) := by
      unfold T f S1
      rw [Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_product, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      push_cast
      ring
    linarith
  have hD_le_G : ∑ e ∈ D z, (1 : ℝ) / (e : ℝ) ≤ G z := by
    unfold G
    refine Finset.sum_le_sum fun e he => ?_
    simp only [D, Finset.mem_filter, Finset.mem_Icc] at he
    have hphi_pos : 0 < Nat.totient e := Nat.totient_pos.mpr (by omega)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.totient_le e)
  have hG_nonneg : 0 ≤ G z := Finset.sum_nonneg fun _ _ => by positivity
  have hS1_nonneg : 0 ≤ S1 z := Finset.sum_nonneg fun _ _ => by positivity
  have hinv_le : ∑ s ∈ Finset.Icc 1 z, (1 : ℝ) / ((s : ℝ) ^ 2) ≤ 2 := sum_inv_sq_one_to_le z
  have hinv_nonneg : 0 ≤ ∑ s ∈ Finset.Icc 1 z, (1 : ℝ) / ((s : ℝ) ^ 2) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hlog1 : (1 : ℝ) ≤ Real.log (z : ℝ) := by
    have he3 : Real.exp 1 ≤ (z : ℝ) := by
      have h1 := Real.exp_one_lt_d9
      have h2 : (4 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (z : ℝ) := Real.log_le_log (Real.exp_pos 1) he3
  have hS1_le : S1 z ≤ 2 * (Real.log (z : ℝ)).sqrt := by
    have h1 := S1_sq_le z (by omega)
    have h2 : (S1 z) ^ 2 ≤ (2 * (Real.log (z : ℝ)).sqrt) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      linarith
    have h3 : 0 ≤ 2 * (Real.log (z : ℝ)).sqrt := by positivity
    nlinarith
  have hhalf := half_log_le_odd_harmonic z (by omega)
  have hcomb : (1 / 2 : ℝ) * Real.log (z : ℝ) ≤ 4 * (Real.log (z : ℝ)).sqrt * G z := by
    calc (1 / 2 : ℝ) * Real.log (z : ℝ)
        ≤ ∑ n ∈ (Finset.Icc 1 z).filter Odd, (1 : ℝ) / (n : ℝ) := hhalf
      _ ≤ S1 z * (∑ s ∈ Finset.Icc 1 z, (1 : ℝ) / ((s : ℝ) ^ 2)) *
            (∑ e ∈ D z, (1 : ℝ) / (e : ℝ)) := hodd_le
      _ ≤ (2 * (Real.log (z : ℝ)).sqrt) * 2 * G z := by
            have h12 : S1 z * (∑ s ∈ Finset.Icc 1 z, (1 : ℝ) / ((s : ℝ) ^ 2)) ≤
                (2 * (Real.log (z : ℝ)).sqrt) * 2 :=
              mul_le_mul hS1_le hinv_le hinv_nonneg (by positivity)
            exact mul_le_mul h12 hD_le_G (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 4 * (Real.log (z : ℝ)).sqrt * G z := by ring
  have hsqrt_pos : 0 < (Real.log (z : ℝ)).sqrt := Real.sqrt_pos.mpr (by linarith)
  have hsq_eq : (Real.log (z : ℝ)).sqrt * (Real.log (z : ℝ)).sqrt = Real.log (z : ℝ) :=
    Real.mul_self_sqrt (by linarith)
  nlinarith

/-! ### Part 5: Selberg sieve on GoodSqFree(Y) -/

private lemma G_pos (z : ℕ) (hz : 1 ≤ z) : 0 < G z := by
  have h1 : (1 : ℕ) ∈ D z := by
    simp only [D, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hz⟩, squarefree_one, fun p hp h => (hp.not_dvd_one h).elim⟩
  have hle : (1 : ℝ) / (Nat.totient 1 : ℝ) ≤ G z :=
    Finset.single_le_sum (f := fun e => (1 : ℝ) / (Nat.totient e : ℝ)) (fun _ _ => by positivity) h1
  norm_num at hle
  linarith

private lemma dvd_mem_D {z d e : ℕ} (hd : d ∈ D z) (hed : e ∣ d) : e ∈ D z := by
  simp only [D, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
  have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos hed (by omega)
  have he_le : e ≤ d := Nat.le_of_dvd (by omega) hed
  exact ⟨⟨he_pos, by omega⟩, hd.2.1.squarefree_of_dvd hed,
    fun p hp hpe => hd.2.2 p hp (dvd_trans hpe hed)⟩

private noncomputable def selbergLam (z d : ℕ) : ℝ :=
  (d : ℝ) * ((ArithmeticFunction.moebius d : ℝ) / G z) *
    ∑ e ∈ (D z).filter (fun e => d ∣ e), (1 : ℝ) / (Nat.totient e : ℝ)

private lemma selbergLam_one (z : ℕ) (hz : 1 ≤ z) : selbergLam z 1 = 1 := by
  unfold selbergLam
  have hfilt : (D z).filter (fun e => 1 ∣ e) = D z := by
    ext e; simp
  rw [hfilt, ArithmeticFunction.moebius_apply_one]
  simp only [Nat.cast_one, Int.cast_one]
  change (1 : ℝ) * ((1 : ℝ) / G z) * G z = 1
  have hG := (G_pos z hz).ne'
  field_simp

private lemma sum_inv_totient_divisors_eq {d : ℕ} (hd : 1 ≤ d) (hsq : Squarefree d) :
    ∑ r ∈ d.divisors, (1 : ℝ) / (Nat.totient r : ℝ) = (d : ℝ) / (Nat.totient d : ℝ) := by
  have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by
    have := Nat.totient_pos.mpr (by omega : 0 < d)
    positivity
  rw [eq_div_iff hphi_pos.ne', Finset.sum_mul]
  have hterm : ∀ r ∈ d.divisors,
      (1 : ℝ) / (Nat.totient r : ℝ) * (Nat.totient d : ℝ) = (Nat.totient (d / r) : ℝ) := by
    intro r hr
    have hrd : r ∣ d := Nat.dvd_of_mem_divisors hr
    have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hrd (by omega)
    have hcop := coprime_div_of_squarefree hsq hrd
    have hmul : Nat.totient d = Nat.totient r * Nat.totient (d / r) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hrd]
      exact Nat.totient_mul hcop
    have hphir_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by
      have := Nat.totient_pos.mpr hr_pos
      positivity
    rw [hmul, Nat.cast_mul]
    field_simp
  rw [Finset.sum_congr rfl hterm]
  have hbij : ∑ r ∈ d.divisors, (Nat.totient (d / r) : ℝ) =
      ∑ s ∈ d.divisors, (Nat.totient s : ℝ) := by
    refine Finset.sum_nbij (fun r => d / r) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro r hr
      simp only [Nat.mem_divisors] at hr ⊢
      exact ⟨Nat.div_dvd_of_dvd hr.1, hr.2⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Nat.mem_divisors] at hr₁ hr₂
      have h1 : r₁ * (d / r₁) = d := Nat.mul_div_cancel' hr₁.1
      have h2 : r₂ * (d / r₂) = d := Nat.mul_div_cancel' hr₂.1
      have hq_pos : 0 < d / r₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hr₁.1) (Nat.pos_of_dvd_of_pos hr₁.1 (by omega))
      rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_right (by rw [← heq]; exact hq_pos) (h1.trans h2.symm)
    · intro s hs
      simp only [Finset.mem_coe, Nat.mem_divisors] at hs
      refine ⟨d / s, ?_, Nat.div_div_self hs.1 (by omega)⟩
      simp only [Finset.mem_coe, Nat.mem_divisors]
      exact ⟨Nat.div_dvd_of_dvd hs.1, hs.2⟩
  rw [hbij, ← Nat.cast_sum, Nat.sum_totient]

private lemma abs_selbergLam_le_one {z d : ℕ} (hz : 1 ≤ z) (hd : d ∈ D z) :
    |selbergLam z d| ≤ 1 := by
  have hd_mem := hd
  simp only [D, Finset.mem_filter, Finset.mem_Icc] at hd_mem
  have hd_pos : 1 ≤ d := hd_mem.1.1
  have hsq : Squarefree d := hd_mem.2.1
  have hG_pos : 0 < G z := G_pos z hz
  have hmu_abs : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
    have hne : ArithmeticFunction.moebius d ≠ 0 :=
      ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsq
    rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp hne with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hsum_nonneg : 0 ≤ ∑ e ∈ (D z).filter (fun e => d ∣ e), (1 : ℝ) / (Nat.totient e : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have habs : |selbergLam z d| =
      ((d : ℝ) * ∑ e ∈ (D z).filter (fun e => d ∣ e), (1 : ℝ) / (Nat.totient e : ℝ)) / G z := by
    unfold selbergLam
    rw [abs_mul, abs_mul, abs_div, hmu_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ)),
      abs_of_pos hG_pos, abs_of_nonneg hsum_nonneg]
    ring
  rw [habs, div_le_one hG_pos]
  let Kd : Finset ℕ := (D z).filter (fun k => d * k ≤ z ∧ d.Coprime k)
  have hphi_d_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by
    have := Nat.totient_pos.mpr (by omega : 0 < d)
    positivity
  have hsum_eq : ∑ e ∈ (D z).filter (fun e => d ∣ e), (1 : ℝ) / (Nat.totient e : ℝ) =
      (1 / (Nat.totient d : ℝ)) * ∑ k ∈ Kd, (1 : ℝ) / (Nat.totient k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun e => e / d) ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Kd] at he ⊢
      have hsq_e : Squarefree e := (Finset.mem_filter.mp he.1).2.1
      have hcop := coprime_div_of_squarefree hsq_e he.2
      have hdk : d * (e / d) = e := Nat.mul_div_cancel' he.2
      have he_le : e ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp he.1).1).2
      exact ⟨dvd_mem_D he.1 (Nat.div_dvd_of_dvd he.2), by omega, hcop⟩
    · intro e₁ he₁ e₂ he₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
      rw [← Nat.mul_div_cancel' he₁.2, ← Nat.mul_div_cancel' he₂.2, heq]
    · intro k hk
      simp only [Finset.mem_coe, Kd, Finset.mem_filter] at hk
      have hk_mem := hk.1
      simp only [D, Finset.mem_filter, Finset.mem_Icc] at hk_mem
      refine ⟨d * k, ?_, Nat.mul_div_cancel_left k (by omega)⟩
      simp only [Finset.mem_coe, Finset.mem_filter]
      refine ⟨?_, dvd_mul_right d k⟩
      simp only [D, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by nlinarith, hk.2.1⟩, (Nat.squarefree_mul hk.2.2).mpr ⟨hsq, hk_mem.2.1⟩, ?_⟩
      intro p hp hpdk
      rcases hp.dvd_mul.mp hpdk with hpd | hpk
      · exact hd_mem.2.2 p hp hpd
      · exact hk_mem.2.2 p hp hpk
    · intro e he
      simp only [Finset.mem_filter] at he
      have hsq_e : Squarefree e := (Finset.mem_filter.mp he.1).2.1
      have hcop := coprime_div_of_squarefree hsq_e he.2
      have htot : Nat.totient e = Nat.totient d * Nat.totient (e / d) := by
        conv_lhs => rw [← Nat.mul_div_cancel' he.2]
        exact Nat.totient_mul hcop
      rw [htot, Nat.cast_mul]
      ring
  have hprod_eq : (d : ℝ) * ∑ e ∈ (D z).filter (fun e => d ∣ e), (1 : ℝ) / (Nat.totient e : ℝ) =
      ∑ p ∈ d.divisors ×ˢ Kd, (1 : ℝ) / (Nat.totient (p.1 * p.2) : ℝ) := by
    rw [hsum_eq, ← mul_assoc, mul_one_div, ← sum_inv_totient_divisors_eq hd_pos hsq,
      Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hrd : r ∣ d := Nat.dvd_of_mem_divisors hr
    have hdk : d.Coprime k := (Finset.mem_filter.mp hk).2.2
    have hrk : r.Coprime k := hdk.coprime_dvd_left hrd
    rw [Nat.totient_mul hrk, Nat.cast_mul]
    ring
  rw [hprod_eq]
  have himg_sub : (d.divisors ×ˢ Kd).image (fun p => p.1 * p.2) ⊆ D z := by
    intro e he
    obtain ⟨⟨r, k⟩, hrk, rfl⟩ := Finset.mem_image.mp he
    simp only [Finset.mem_product, Nat.mem_divisors, Kd, Finset.mem_filter] at hrk
    have hrD : r ∈ D z := dvd_mem_D hd hrk.1.1
    have hkD : k ∈ D z := hrk.2.1
    have hr_le_d : r ≤ d := Nat.le_of_dvd (by omega) hrk.1.1
    have hcop : r.Coprime k := hrk.2.2.2.coprime_dvd_left hrk.1.1
    simp only [D, Finset.mem_filter, Finset.mem_Icc] at hrD hkD ⊢
    refine ⟨⟨by nlinarith, by nlinarith [hrk.2.2.1]⟩,
      (Nat.squarefree_mul hcop).mpr ⟨hrD.2.1, hkD.2.1⟩, ?_⟩
    intro p hp hprk
    rcases hp.dvd_mul.mp hprk with hpr | hpk
    · exact hrD.2.2 p hp hpr
    · exact hkD.2.2 p hp hpk
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ((d.divisors ×ˢ Kd : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro ⟨r₁, k₁⟩ h₁ ⟨r₂, k₂⟩ h₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Kd, Finset.mem_filter] at h₁ h₂
    have hg1 : Nat.gcd (r₁ * k₁) d = r₁ := by
      have hcop : k₁.Coprime d := h₁.2.2.2.symm
      rw [hcop.gcd_mul_right_cancel r₁, Nat.gcd_eq_left h₁.1.1]
    have hg2 : Nat.gcd (r₂ * k₂) d = r₂ := by
      have hcop : k₂.Coprime d := h₂.2.2.2.symm
      rw [hcop.gcd_mul_right_cancel r₂, Nat.gcd_eq_left h₂.1.1]
    have hr_eq : r₁ = r₂ := by rw [← hg1, ← hg2, heq]
    have hr1_pos : 0 < r₁ := Nat.pos_of_dvd_of_pos h₁.1.1 (by omega)
    have hk_eq : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left hr1_pos (by rw [← hr_eq] at heq; exact heq)
    exact Prod.ext hr_eq hk_eq
  calc ∑ p ∈ d.divisors ×ˢ Kd, (1 : ℝ) / (Nat.totient (p.1 * p.2) : ℝ)
      = ∑ e ∈ (d.divisors ×ˢ Kd).image (fun p => p.1 * p.2), (1 : ℝ) / (Nat.totient e : ℝ) := by
          rw [Finset.sum_image hinj]
    _ ≤ G z := Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)

private lemma selberg_y_eval {z m : ℕ} (hz : 1 ≤ z) (hm : m ∈ D z) :
    ∑ d ∈ (D z).filter (fun d => m ∣ d), selbergLam z d / (d : ℝ) =
      (ArithmeticFunction.moebius m : ℝ) / (G z * (Nat.totient m : ℝ)) := by
  have hterm : ∀ d ∈ (D z).filter (fun d => m ∣ d),
      selbergLam z d / (d : ℝ) =
        ∑ e ∈ (D z).filter (fun e => d ∣ e),
          (ArithmeticFunction.moebius d : ℝ) / (G z * (Nat.totient e : ℝ)) := by
    intro d hd
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    unfold selbergLam
    rw [mul_assoc, mul_div_cancel_left₀ _ hd_ne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [Finset.sum_congr rfl hterm]
  have hswap : ∑ d ∈ (D z).filter (fun d => m ∣ d),
        ∑ e ∈ (D z).filter (fun e => d ∣ e),
          (ArithmeticFunction.moebius d : ℝ) / (G z * (Nat.totient e : ℝ)) =
      ∑ e ∈ (D z).filter (fun e => m ∣ e),
        (1 / (G z * (Nat.totient e : ℝ))) *
          ∑ d ∈ (D z).filter (fun d => m ∣ d ∧ d ∣ e), (ArithmeticFunction.moebius d : ℝ) := by
    have h1 : ∀ d ∈ (D z).filter (fun d => m ∣ d),
        ∑ e ∈ (D z).filter (fun e => d ∣ e),
          (ArithmeticFunction.moebius d : ℝ) / (G z * (Nat.totient e : ℝ)) =
        ∑ e ∈ (D z).filter (fun e => m ∣ e),
          if d ∣ e then (ArithmeticFunction.moebius d : ℝ) / (G z * (Nat.totient e : ℝ)) else 0 := by
      intro d hd
      have hmd : m ∣ d := (Finset.mem_filter.mp hd).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨he, hde⟩ => ⟨⟨he, dvd_trans hmd hde⟩, hde⟩, fun ⟨⟨he, _⟩, hde⟩ => ⟨he, hde⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hfilt : ((D z).filter (fun d => m ∣ d)).filter (fun d => d ∣ e) =
        (D z).filter (fun d => m ∣ d ∧ d ∣ e) := by
      ext d; simp [and_assoc]
    rw [hfilt]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hswap]
  have hinner : ∀ e ∈ (D z).filter (fun e => m ∣ e),
      ∑ d ∈ (D z).filter (fun d => m ∣ d ∧ d ∣ e), (ArithmeticFunction.moebius d : ℝ) =
        if e = m then (ArithmeticFunction.moebius m : ℝ) else 0 := by
    intro e he
    simp only [Finset.mem_filter] at he
    have heD := he.1
    have hme := he.2
    have hsq_e : Squarefree e := (Finset.mem_filter.mp heD).2.1
    have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hcop_em : m.Coprime (e / m) := coprime_div_of_squarefree hsq_e hme
    have hbij : ∑ d ∈ (D z).filter (fun d => m ∣ d ∧ d ∣ e), (ArithmeticFunction.moebius d : ℝ) =
        ∑ r ∈ (e / m).divisors, (ArithmeticFunction.moebius (m * r) : ℝ) := by
      symm
      refine Finset.sum_nbij (fun r => m * r) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro r hr
        simp only [Nat.mem_divisors] at hr
        simp only [Finset.mem_filter]
        have hmr_dvd : m * r ∣ e := by
          rw [← Nat.mul_div_cancel' hme]
          exact mul_dvd_mul_left m hr.1
        exact ⟨dvd_mem_D heD hmr_dvd, dvd_mul_right m r, hmr_dvd⟩
      · intro r₁ _ r₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) heq
      · intro d hd
        simp only [Finset.mem_coe, Finset.mem_filter] at hd
        obtain ⟨r, hr⟩ := hd.2.1
        have hre : r ∣ e / m := by
          have : m * r ∣ m * (e / m) := by rw [Nat.mul_div_cancel' hme, ← hr]; exact hd.2.2
          exact (mul_dvd_mul_iff_left (by omega : m ≠ 0)).mp this
        have heq0 : e / m ≠ 0 := by
          have he_pos : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp heD).1).1
          exact (Nat.div_pos (Nat.le_of_dvd (by omega) hme) (by omega)).ne'
        exact ⟨r, Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨hre, heq0⟩), hr.symm⟩
    rw [hbij]
    have hmult : ∀ r ∈ (e / m).divisors,
        (ArithmeticFunction.moebius (m * r) : ℝ) =
          (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) := by
      intro r hr
      have hcop_mr : m.Coprime r := hcop_em.coprime_dvd_right (Nat.dvd_of_mem_divisors hr)
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_mr, Int.cast_mul]
    rw [Finset.sum_congr rfl hmult, ← Finset.mul_sum]
    have hmob : (∑ r ∈ (e / m).divisors, (ArithmeticFunction.moebius r : ℝ)) =
        if e / m = 1 then 1 else 0 := by
      have hint : (∑ r ∈ (e / m).divisors, ArithmeticFunction.moebius r) =
          if e / m = 1 then 1 else 0 := by
        rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
          ArithmeticFunction.one_apply]
      rw [← Int.cast_sum, hint]
      split_ifs <;> simp
    rw [hmob]
    have hiff : e / m = 1 ↔ e = m := by
      constructor
      · intro h1
        rw [← Nat.mul_div_cancel' hme, h1, mul_one]
      · intro h2
        subst h2
        exact Nat.div_self (by omega)
    by_cases hem : e = m
    · rw [if_pos (hiff.mpr hem), if_pos hem, mul_one]
    · rw [if_neg (fun h => hem (hiff.mp h)), if_neg hem, mul_zero]
  have hsingle : ∀ e ∈ (D z).filter (fun e => m ∣ e),
      (1 / (G z * (Nat.totient e : ℝ))) *
        ∑ d ∈ (D z).filter (fun d => m ∣ d ∧ d ∣ e), (ArithmeticFunction.moebius d : ℝ) =
      if e = m then (ArithmeticFunction.moebius m : ℝ) / (G z * (Nat.totient m : ℝ)) else 0 := by
    intro e he
    rw [hinner e he]
    by_cases hem : e = m
    · subst hem; simp [div_eq_mul_inv, mul_comm]
    · simp [hem]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq']
  have hm_mem : m ∈ (D z).filter (fun e => m ∣ e) := Finset.mem_filter.mpr ⟨hm, dvd_rfl⟩
  rw [if_pos hm_mem]

private lemma selberg_Q_eq (z : ℕ) (hz : 1 ≤ z) :
    ∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
      selbergLam z d₁ * selbergLam z d₂ / (Nat.lcm d₁ d₂ : ℝ) = 1 / G z := by
  have hstep1 : ∀ d₁ ∈ D z, ∀ d₂ ∈ D z,
      selbergLam z d₁ * selbergLam z d₂ / (Nat.lcm d₁ d₂ : ℝ) =
        ∑ e ∈ D z, if e ∣ d₁ ∧ e ∣ d₂ then
          (Nat.totient e : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
        else 0 := by
    intro d₁ hd₁ d₂ hd₂
    have h1_pos : 1 ≤ d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
    have h2_pos : 1 ≤ d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
    have hlcm_gcd : Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
    have hlcm_pos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos (by omega) (by omega)
    have hgcd_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ (by omega)
    have hdiv_eq : (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) =
        (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) := by
      have hcast : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
        exact_mod_cast hlcm_gcd
      have h1 : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 := by positivity
      have h2 : (d₁ : ℝ) * (d₂ : ℝ) ≠ 0 := by positivity
      rw [div_eq_div_iff h1 h2, one_mul]
      linarith
    have hgcd_sum : (Nat.gcd d₁ d₂ : ℝ) =
        ∑ e ∈ D z, if e ∣ d₁ ∧ e ∣ d₂ then (Nat.totient e : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      have hfilt : (D z).filter (fun e => e ∣ d₁ ∧ e ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
        ext e
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨_, h1, h2⟩
          exact ⟨Nat.dvd_gcd h1 h2, hgcd_pos.ne'⟩
        · rintro ⟨hg, _⟩
          have he1 : e ∣ d₁ := dvd_trans hg (Nat.gcd_dvd_left _ _)
          have he2 : e ∣ d₂ := dvd_trans hg (Nat.gcd_dvd_right _ _)
          exact ⟨dvd_mem_D hd₁ he1, he1, he2⟩
      rw [hfilt, ← Nat.cast_sum, Nat.sum_totient]
    calc selbergLam z d₁ * selbergLam z d₂ / (Nat.lcm d₁ d₂ : ℝ)
        = (selbergLam z d₁ * selbergLam z d₂) * (1 / (Nat.lcm d₁ d₂ : ℝ)) := by ring
      _ = (selbergLam z d₁ * selbergLam z d₂) * ((Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ))) := by
            rw [hdiv_eq]
      _ = (Nat.gcd d₁ d₂ : ℝ) * ((selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))) := by
            ring
      _ = (∑ e ∈ D z, if e ∣ d₁ ∧ e ∣ d₂ then (Nat.totient e : ℝ) else 0) *
            ((selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))) := by rw [hgcd_sum]
      _ = ∑ e ∈ D z, if e ∣ d₁ ∧ e ∣ d₂ then
            (Nat.totient e : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
          else 0 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun e _ => ?_
            split_ifs <;> ring
  have hQ : ∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
        selbergLam z d₁ * selbergLam z d₂ / (Nat.lcm d₁ d₂ : ℝ) =
      ∑ e ∈ D z, (Nat.totient e : ℝ) *
        (∑ d ∈ (D z).filter (fun d => e ∣ d), selbergLam z d / (d : ℝ)) ^ 2 := by
    calc ∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
          selbergLam z d₁ * selbergLam z d₂ / (Nat.lcm d₁ d₂ : ℝ)
        = ∑ d₁ ∈ D z, ∑ d₂ ∈ D z, ∑ e ∈ D z,
            if e ∣ d₁ ∧ e ∣ d₂ then
              (Nat.totient e : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
            else 0 := by
              refine Finset.sum_congr rfl fun d₁ hd₁ =>
                Finset.sum_congr rfl fun d₂ hd₂ => hstep1 d₁ hd₁ d₂ hd₂
      _ = ∑ d₁ ∈ D z, ∑ e ∈ D z, ∑ d₂ ∈ D z,
            if e ∣ d₁ ∧ e ∣ d₂ then
              (Nat.totient e : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
            else 0 := by
              refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
      _ = ∑ e ∈ D z, ∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
            if e ∣ d₁ ∧ e ∣ d₂ then
              (Nat.totient e : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
            else 0 := Finset.sum_comm
      _ = ∑ e ∈ D z, (Nat.totient e : ℝ) *
            (∑ d ∈ (D z).filter (fun d => e ∣ d), selbergLam z d / (d : ℝ)) ^ 2 := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [sq, Finset.sum_mul, Finset.mul_sum]
              have hzero_out : ∀ d₁ ∈ D z, ¬ e ∣ d₁ →
                  ∑ d₂ ∈ D z,
                    (if e ∣ d₁ ∧ e ∣ d₂ then
                      (Nat.totient e : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
                    else 0) = 0 := by
                intro d₁ _ hnd
                refine Finset.sum_eq_zero fun d₂ _ => ?_
                simp [hnd]
              have hsplit : ∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
                    (if e ∣ d₁ ∧ e ∣ d₂ then
                      (Nat.totient e : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
                    else 0) =
                  ∑ d₁ ∈ (D z).filter (fun d => e ∣ d), ∑ d₂ ∈ D z,
                    (if e ∣ d₁ ∧ e ∣ d₂ then
                      (Nat.totient e : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
                    else 0) := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun d₁ hd₁ hnot => ?_
                have hnd : ¬ e ∣ d₁ := fun h => hnot (Finset.mem_filter.mpr ⟨hd₁, h⟩)
                exact hzero_out d₁ hd₁ hnd
              rw [hsplit]
              refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
              have hed₁ : e ∣ d₁ := (Finset.mem_filter.mp hd₁).2
              have hinner : ∀ d₂ ∈ D z,
                  (if e ∣ d₁ ∧ e ∣ d₂ then
                    (Nat.totient e : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
                  else 0) =
                  (if e ∣ d₂ then
                    (Nat.totient e : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
                  else 0) := by
                intro d₂ _; simp [hed₁]
              rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun d₂ _ => ?_
              ring
  rw [hQ]
  have hterm : ∀ e ∈ D z,
      (Nat.totient e : ℝ) * (∑ d ∈ (D z).filter (fun d => e ∣ d), selbergLam z d / (d : ℝ)) ^ 2 =
        (1 / (G z) ^ 2) * (1 / (Nat.totient e : ℝ)) := by
    intro e he
    rw [selberg_y_eval hz he]
    have hsq : Squarefree e := (Finset.mem_filter.mp he).2.1
    have he_pos : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
    have hphi_ne : (Nat.totient e : ℝ) ≠ 0 := by
      have := Nat.totient_pos.mpr (by omega : 0 < e)
      positivity
    have hmu2 : (ArithmeticFunction.moebius e : ℝ) ^ 2 = 1 := by
      have hne := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsq
      rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp hne with h1 | hm1
      · simp [h1]
      · simp [hm1]
    rw [div_pow, hmu2, mul_pow]
    field_simp [hphi_ne, (G_pos z hz).ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  change (1 / (G z) ^ 2) * G z = 1 / G z
  have hG := (G_pos z hz).ne'
  field_simp

private noncomputable def GoodNo3 (Y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Y).filter (fun t => ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ t)

private lemma card_mult_Icc (Y L : ℕ) (hL : 1 ≤ L) :
    ((Finset.Icc 1 Y).filter (fun t => L ∣ t)).card = Y / L := by
  have hbij : ((Finset.Icc 1 Y).filter (fun t => L ∣ t)).card = (Finset.Icc 1 (Y / L)).card := by
    symm
    refine Finset.card_bij (fun k _ => L * k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
      have hle : L * k ≤ Y := by
        calc L * k ≤ L * (Y / L) := Nat.mul_le_mul_left L hk.2
          _ ≤ Y := Nat.mul_div_le Y L
      exact ⟨⟨by nlinarith, hle⟩, dvd_mul_right L k⟩
    · intro k₁ _ k₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < L) heq
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_Icc] at ht
      obtain ⟨k, rfl⟩ := ht.2
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have : k = 0 := by omega
        subst this; omega
      have hk_le : k ≤ Y / L := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact ht.1.2)
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, rfl⟩
  rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]

private lemma selberg_sieve_bound (Y z : ℕ) (hz : 1 ≤ z) :
    ((GoodNo3 Y).card : ℝ) ≤ (Y : ℝ) / G z + (z : ℝ) ^ 2 := by
  have h1 : ((GoodNo3 Y).card : ℝ) ≤
      ∑ t ∈ Finset.Icc 1 Y, (∑ d ∈ D z, if d ∣ t then selbergLam z d else 0) ^ 2 := by
    have hsub : GoodNo3 Y ⊆ Finset.Icc 1 Y := Finset.filter_subset _ _
    have hones : ∀ t ∈ GoodNo3 Y,
        (1 : ℝ) = (∑ d ∈ D z, if d ∣ t then selbergLam z d else 0) ^ 2 := by
      intro t ht
      simp only [GoodNo3, Finset.mem_filter] at ht
      have hsum1 : (∑ d ∈ D z, if d ∣ t then selbergLam z d else 0) = selbergLam z 1 := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro d hd hd1
          rw [if_neg]
          intro hdt
          have hd_mem := hd
          simp only [D, Finset.mem_filter, Finset.mem_Icc] at hd_mem
          have hd2 : 2 ≤ d := by omega
          let p := d.minFac
          have hp : p.Prime := Nat.minFac_prime (by omega)
          have hpd : p ∣ d := Nat.minFac_dvd d
          have hp3 : p % 4 = 3 := hd_mem.2.2 p hp hpd
          exact ht.2 p hp hp3 (dvd_trans hpd hdt)
        · intro h1not
          exfalso
          apply h1not
          simp only [D, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨le_rfl, hz⟩, squarefree_one, fun p hp h => (hp.not_dvd_one h).elim⟩
      rw [hsum1, selbergLam_one z hz]
      norm_num
    calc ((GoodNo3 Y).card : ℝ)
        = ∑ _t ∈ GoodNo3 Y, (1 : ℝ) := by simp
      _ = ∑ t ∈ GoodNo3 Y, (∑ d ∈ D z, if d ∣ t then selbergLam z d else 0) ^ 2 :=
            Finset.sum_congr rfl hones
      _ ≤ ∑ t ∈ Finset.Icc 1 Y, (∑ d ∈ D z, if d ∣ t then selbergLam z d else 0) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have hexpand : ∑ t ∈ Finset.Icc 1 Y, (∑ d ∈ D z, if d ∣ t then selbergLam z d else 0) ^ 2 =
      ∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
        selbergLam z d₁ * selbergLam z d₂ * ((Y / Nat.lcm d₁ d₂ : ℕ) : ℝ) := by
    have hsq_t : ∀ t : ℕ,
        (∑ d ∈ D z, if d ∣ t then selbergLam z d else 0) ^ 2 =
          ∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
            if Nat.lcm d₁ d₂ ∣ t then selbergLam z d₁ * selbergLam z d₂ else 0 := by
      intro t
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      by_cases h1 : d₁ ∣ t <;> by_cases h2 : d₂ ∣ t
      · simp [h1, h2, Nat.lcm_dvd h1 h2]
      · have : ¬ Nat.lcm d₁ d₂ ∣ t := fun h => h2 (dvd_trans (Nat.dvd_lcm_right _ _) h)
        simp [h1, h2, this]
      · have : ¬ Nat.lcm d₁ d₂ ∣ t := fun h => h1 (dvd_trans (Nat.dvd_lcm_left _ _) h)
        simp [h1, h2, this]
      · have : ¬ Nat.lcm d₁ d₂ ∣ t := fun h => h1 (dvd_trans (Nat.dvd_lcm_left _ _) h)
        simp [h1, h2, this]
    calc ∑ t ∈ Finset.Icc 1 Y, (∑ d ∈ D z, if d ∣ t then selbergLam z d else 0) ^ 2
        = ∑ t ∈ Finset.Icc 1 Y, ∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
            if Nat.lcm d₁ d₂ ∣ t then selbergLam z d₁ * selbergLam z d₂ else 0 :=
            Finset.sum_congr rfl (fun t _ => hsq_t t)
      _ = ∑ d₁ ∈ D z, ∑ t ∈ Finset.Icc 1 Y, ∑ d₂ ∈ D z,
            if Nat.lcm d₁ d₂ ∣ t then selbergLam z d₁ * selbergLam z d₂ else 0 := Finset.sum_comm
      _ = ∑ d₁ ∈ D z, ∑ d₂ ∈ D z, ∑ t ∈ Finset.Icc 1 Y,
            if Nat.lcm d₁ d₂ ∣ t then selbergLam z d₁ * selbergLam z d₂ else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
            selbergLam z d₁ * selbergLam z d₂ * ((Y / Nat.lcm d₁ d₂ : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
            have h1_pos : 1 ≤ d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
            have h2_pos : 1 ≤ d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
            have hL_pos : 1 ≤ Nat.lcm d₁ d₂ := Nat.lcm_pos (by omega) (by omega)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_mult_Icc Y _ hL_pos, mul_comm]
  have hsplit : ∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
        selbergLam z d₁ * selbergLam z d₂ * ((Y / Nat.lcm d₁ d₂ : ℕ) : ℝ) =
      (Y : ℝ) * (∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
        selbergLam z d₁ * selbergLam z d₂ / (Nat.lcm d₁ d₂ : ℝ)) +
      ∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
        selbergLam z d₁ * selbergLam z d₂ *
          (((Y / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    ring
  have herr : ∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
        selbergLam z d₁ * selbergLam z d₂ *
          (((Y / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) ≤ (z : ℝ) ^ 2 := by
    have hterm_le : ∀ d₁ ∈ D z, ∀ d₂ ∈ D z,
        selbergLam z d₁ * selbergLam z d₂ *
          (((Y / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) ≤ 1 := by
      intro d₁ hd₁ d₂ hd₂
      have h1_pos : 1 ≤ d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
      have h2_pos : 1 ≤ d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
      let L := Nat.lcm d₁ d₂
      have hL_pos : 0 < L := Nat.lcm_pos (by omega) (by omega)
      have hL_real : (0 : ℝ) < (L : ℝ) := by positivity
      have hrem : |((Y / L : ℕ) : ℝ) - (Y : ℝ) / (L : ℝ)| ≤ 1 := by
        have hle1 : (L : ℝ) * ((Y / L : ℕ) : ℝ) ≤ (Y : ℝ) := by
          exact_mod_cast Nat.mul_div_le Y L
        have hlt2 : (Y : ℝ) < (L : ℝ) * (((Y / L : ℕ) : ℝ) + 1) := by
          have : Y < L * (Y / L + 1) := by
            have hmod := Nat.div_add_mod Y L
            have hlt := Nat.mod_lt Y hL_pos
            nlinarith
          exact_mod_cast this
        have hdiv1 : ((Y / L : ℕ) : ℝ) ≤ (Y : ℝ) / (L : ℝ) := (le_div_iff₀ hL_real).mpr (by linarith)
        have hdiv2 : (Y : ℝ) / (L : ℝ) < ((Y / L : ℕ) : ℝ) + 1 := (div_lt_iff₀ hL_real).mpr (by linarith)
        rw [abs_le]
        constructor <;> linarith
      have hl1 := abs_selbergLam_le_one hz hd₁
      have hl2 := abs_selbergLam_le_one hz hd₂
      calc selbergLam z d₁ * selbergLam z d₂ *
            (((Y / L : ℕ) : ℝ) - (Y : ℝ) / (L : ℝ))
          ≤ |selbergLam z d₁ * selbergLam z d₂ *
              (((Y / L : ℕ) : ℝ) - (Y : ℝ) / (L : ℝ))| := le_abs_self _
        _ = |selbergLam z d₁| * |selbergLam z d₂| *
              |((Y / L : ℕ) : ℝ) - (Y : ℝ) / (L : ℝ)| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 * 1 := by
              have h12 : |selbergLam z d₁| * |selbergLam z d₂| ≤ 1 * 1 :=
                mul_le_mul hl1 hl2 (abs_nonneg _) (by norm_num)
              exact mul_le_mul h12 hrem (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hD_card : (D z).card ≤ z := by
      have hsub : D z ⊆ Finset.Icc 1 z := fun x hx => by
        simp only [D, Finset.mem_filter] at hx
        exact hx.1
      calc (D z).card ≤ (Finset.Icc 1 z).card := Finset.card_le_card hsub
        _ = z := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    calc ∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
          selbergLam z d₁ * selbergLam z d₂ *
            (((Y / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ))
        ≤ ∑ _d₁ ∈ D z, ∑ _d₂ ∈ D z, (1 : ℝ) :=
            Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => hterm_le d₁ hd₁ d₂ hd₂
      _ = ((D z).card : ℝ) ^ 2 := by simp [sq]
      _ ≤ (z : ℝ) ^ 2 := by
            have hcast : ((D z).card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hD_card
            nlinarith
  rw [hexpand, hsplit, selberg_Q_eq z hz] at h1
  have hmain : (Y : ℝ) * (1 / G z) = (Y : ℝ) / G z := by ring
  linarith

private lemma goodNo3_card_bound (Y : ℕ) (hY : 256 ≤ Y) :
    ((GoodNo3 Y).card : ℝ) ≤ 25 * (Y : ℝ) / (Real.log (Y : ℝ)).sqrt := by
  let z := Nat.sqrt (Nat.sqrt Y)
  have hsqY : 16 ≤ Nat.sqrt Y := Nat.le_sqrt.mpr (by omega)
  have hz4 : 4 ≤ z := Nat.le_sqrt.mpr (by omega)
  have hz2_le : z * z ≤ Nat.sqrt Y := Nat.sqrt_le (Nat.sqrt Y)
  have hz4_le : z ^ 4 ≤ Y := by
    calc z ^ 4 = (z * z) * (z * z) := by ring
      _ ≤ Nat.sqrt Y * Nat.sqrt Y := Nat.mul_le_mul hz2_le hz2_le
      _ ≤ Y := Nat.sqrt_le Y
  have hY_lt : Y < (z + 1) ^ 4 := by
    have h1 : Nat.sqrt Y < (z + 1) * (z + 1) := Nat.lt_succ_sqrt (Nat.sqrt Y)
    have h2 : Y < (Nat.sqrt Y + 1) * (Nat.sqrt Y + 1) := Nat.lt_succ_sqrt Y
    have h3 : Nat.sqrt Y + 1 ≤ (z + 1) * (z + 1) := by omega
    calc Y < (Nat.sqrt Y + 1) * (Nat.sqrt Y + 1) := h2
      _ ≤ ((z + 1) * (z + 1)) * ((z + 1) * (z + 1)) := Nat.mul_le_mul h3 h3
      _ = (z + 1) ^ 4 := by ring
  have hY_le_z8 : Y ≤ z ^ 8 := by
    have h1 : (z + 1) ^ 4 ≤ (2 * z) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : (2 * z) ^ 4 = 16 * z ^ 4 := by ring
    have h3 : 16 ≤ z ^ 4 := by
      have : 4 ^ 4 ≤ z ^ 4 := Nat.pow_le_pow_left hz4 4
      omega
    have h4 : 16 * z ^ 4 ≤ z ^ 4 * z ^ 4 := Nat.mul_le_mul_right (z ^ 4) h3
    have h5 : z ^ 4 * z ^ 4 = z ^ 8 := by ring
    omega
  have hY_posR : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hz_posR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogY_le : Real.log (Y : ℝ) ≤ 8 * Real.log (z : ℝ) := by
    have h1 : Real.log (Y : ℝ) ≤ Real.log (((z ^ 8 : ℕ) : ℝ)) :=
      Real.log_le_log hY_posR (by exact_mod_cast hY_le_z8)
    rw [Nat.cast_pow, Real.log_pow] at h1
    push_cast at h1
    exact h1
  have hlogz_pos : 0 < Real.log (z : ℝ) := by
    have : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 1 < z)
    exact Real.log_pos this
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by
    have : (1 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 1 < Y)
    exact Real.log_pos this
  have hsqrt_le : (Real.log (Y : ℝ)).sqrt ≤ 3 * (Real.log (z : ℝ)).sqrt := by
    have h1 : Real.log (Y : ℝ) ≤ 9 * Real.log (z : ℝ) := by linarith
    calc (Real.log (Y : ℝ)).sqrt
        ≤ (9 * Real.log (z : ℝ)).sqrt := Real.sqrt_le_sqrt h1
      _ = (9 : ℝ).sqrt * (Real.log (z : ℝ)).sqrt := Real.sqrt_mul (by norm_num) _
      _ = 3 * (Real.log (z : ℝ)).sqrt := by
            have : (9 : ℝ).sqrt = 3 := by
              rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [this]
  have hG_lb : (Real.log (Y : ℝ)).sqrt / 24 ≤ G z := by
    have h1 := G_lower_bound z hz4
    linarith
  have hsqrtY_pos : 0 < (Real.log (Y : ℝ)).sqrt := Real.sqrt_pos.mpr hlogY_pos
  have hmain_le : (Y : ℝ) / G z ≤ 24 * (Y : ℝ) / (Real.log (Y : ℝ)).sqrt := by
    rw [div_le_div_iff₀ (G_pos z (by omega)) hsqrtY_pos]
    nlinarith
  have herr_le : (z : ℝ) ^ 2 ≤ (Y : ℝ) / (Real.log (Y : ℝ)).sqrt := by
    rw [le_div_iff₀ hsqrtY_pos]
    have hlog_z : Real.log (z : ℝ) ≤ (z : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos hz_posR) (by linarith)
    have hlogY_z4 : Real.log (Y : ℝ) ≤ (z : ℝ) ^ 4 := by
      have hz_real : (4 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz4
      have hz2 : (16 : ℝ) ≤ (z : ℝ) ^ 2 := by nlinarith
      have hz3 : (64 : ℝ) ≤ (z : ℝ) ^ 3 := by nlinarith
      have h8z : 8 * (z : ℝ) ≤ (z : ℝ) ^ 4 := by
        calc 8 * (z : ℝ) ≤ 64 * (z : ℝ) := by linarith
          _ ≤ (z : ℝ) ^ 3 * (z : ℝ) := by nlinarith
          _ = (z : ℝ) ^ 4 := by ring
      linarith
    have hsqrt_z2 : (Real.log (Y : ℝ)).sqrt ≤ (z : ℝ) ^ 2 := by
      calc (Real.log (Y : ℝ)).sqrt
          ≤ ((z : ℝ) ^ 4).sqrt := Real.sqrt_le_sqrt hlogY_z4
        _ = ((z : ℝ) ^ 2 * (z : ℝ) ^ 2).sqrt := by ring_nf
        _ = (z : ℝ) ^ 2 := Real.sqrt_mul_self (by positivity)
    have hz4_real : (z : ℝ) ^ 4 ≤ (Y : ℝ) := by exact_mod_cast hz4_le
    calc (z : ℝ) ^ 2 * (Real.log (Y : ℝ)).sqrt
        ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsqrt_z2 (by positivity)
      _ = (z : ℝ) ^ 4 := by ring
      _ ≤ (Y : ℝ) := hz4_real
  have hsieve := selberg_sieve_bound Y z (by omega)
  have hcomb : 24 * (Y : ℝ) / (Real.log (Y : ℝ)).sqrt + (Y : ℝ) / (Real.log (Y : ℝ)).sqrt =
      25 * (Y : ℝ) / (Real.log (Y : ℝ)).sqrt := by ring
  linarith

/-! ### Part 6: Sums of two squares bound and square-lattice distinct distances -/

private noncomputable def SumTwoSq (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun m => ∃ x y : ℕ, m = x ^ 2 + y ^ 2)

private lemma sumTwoSq_card_bound (X : ℕ) (hX : 131072 ≤ X) :
    ((SumTwoSq X).card : ℝ) ≤ 103 * (X : ℝ) / (Real.log (X : ℝ)).sqrt := by
  let M := Nat.sqrt X
  let R := Nat.sqrt M
  have hM256 : 256 ≤ M := Nat.le_sqrt.mpr (by omega)
  have hR16 : 16 ≤ R := Nat.le_sqrt.mpr (by omega)
  have hR2_le : R * R ≤ M := Nat.sqrt_le M
  have hM2_le : M * M ≤ X := Nat.sqrt_le X
  let Bsmall : Finset ℕ := (Finset.Icc 1 R).biUnion (fun s => (GoodNo3 (X / s ^ 2)).image (fun t => s ^ 2 * t))
  let Blarge : Finset ℕ := (Finset.Icc (R + 1) M).biUnion (fun s => (Finset.Icc 1 (X / s ^ 2)).image (fun t => s ^ 2 * t))
  have hcover : SumTwoSq X ⊆ Bsmall ∪ Blarge := by
    intro m hm
    simp only [SumTwoSq, Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm1, hmX⟩, ⟨x, y, hxy⟩⟩ := hm
    obtain ⟨s, t, hs1, ht1, htsq, hm_eq⟩ := exists_sq_mul_sqfree m hm1
    have hs2_le : s ^ 2 ≤ X := by nlinarith
    have hs_le_M : s ≤ M := Nat.le_sqrt.mpr (by nlinarith)
    have ht_le : t ≤ X / s ^ 2 :=
      (Nat.le_div_iff_mul_le (by nlinarith : 0 < s ^ 2)).mpr (by rw [mul_comm, ← hm_eq]; exact hmX)
    rw [Finset.mem_union]
    by_cases hsR : s ≤ R
    · left
      refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨hs1, hsR⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨t, ?_, hm_eq.symm⟩
      simp only [GoodNo3, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨ht1, ht_le⟩, fun p hp hp3 => ?_⟩
      exact no_prime_3mod4_dvd_sqfree_of_sum_sq hp hp3 s t x y hs1 ht1 htsq (hxy.symm.trans hm_eq)
    · right
      refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨by omega, hs_le_M⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, ht_le⟩, hm_eq.symm⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hsqrtX_pos : 0 < (Real.log (X : ℝ)).sqrt := Real.sqrt_pos.mpr hlogX_pos
  have hsmall : (Bsmall.card : ℝ) ≤ 100 * (X : ℝ) / (Real.log (X : ℝ)).sqrt := by
    have h1 : Bsmall.card ≤ ∑ s ∈ Finset.Icc 1 R, (GoodNo3 (X / s ^ 2)).card := by
      calc Bsmall.card
          ≤ ∑ s ∈ Finset.Icc 1 R, ((GoodNo3 (X / s ^ 2)).image (fun t => s ^ 2 * t)).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ s ∈ Finset.Icc 1 R, (GoodNo3 (X / s ^ 2)).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
    have hterm : ∀ s ∈ Finset.Icc 1 R,
        ((GoodNo3 (X / s ^ 2)).card : ℝ) ≤
          50 * ((X : ℝ) / (Real.log (X : ℝ)).sqrt) * (1 / ((s : ℝ) ^ 2)) := by
      intro s hs
      simp only [Finset.mem_Icc] at hs
      have hs2_le_M : s ^ 2 ≤ M := by
        calc s ^ 2 = s * s := by ring
          _ ≤ R * R := Nat.mul_le_mul hs.2 hs.2
          _ ≤ M := hR2_le
      have hY_ge_M : M ≤ X / s ^ 2 :=
        (Nat.le_div_iff_mul_le (by nlinarith : 0 < s ^ 2)).mpr
          (le_trans (Nat.mul_le_mul_left M hs2_le_M) hM2_le)
      have hgb := goodNo3_card_bound (X / s ^ 2) (by omega)
      have hX_le_M4 : X ≤ M ^ 4 := by
        have h1' : X < (M + 1) * (M + 1) := Nat.lt_succ_sqrt X
        have h2' : (M + 1) * (M + 1) ≤ (2 * M) * (2 * M) := Nat.mul_le_mul (by omega) (by omega)
        have h3' : (2 * M) * (2 * M) = 4 * M ^ 2 := by ring
        have h4' : 4 * M ^ 2 ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul_right (M ^ 2) (by nlinarith)
        have h5' : M ^ 2 * M ^ 2 = M ^ 4 := by ring
        omega
      have hX_posR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hlogX_le : Real.log (X : ℝ) ≤ 4 * Real.log ((X / s ^ 2 : ℕ) : ℝ) := by
        have h1' : Real.log (X : ℝ) ≤ Real.log (((M ^ 4 : ℕ) : ℝ)) :=
          Real.log_le_log hX_posR (by exact_mod_cast hX_le_M4)
        rw [Nat.cast_pow, Real.log_pow] at h1'
        push_cast at h1'
        have h2' : Real.log (M : ℝ) ≤ Real.log ((X / s ^ 2 : ℕ) : ℝ) :=
          Real.log_le_log hM_posR (by exact_mod_cast hY_ge_M)
        linarith
      have hsqrt_le : (Real.log (X : ℝ)).sqrt ≤ 2 * (Real.log ((X / s ^ 2 : ℕ) : ℝ)).sqrt := by
        calc (Real.log (X : ℝ)).sqrt
            ≤ (4 * Real.log ((X / s ^ 2 : ℕ) : ℝ)).sqrt := Real.sqrt_le_sqrt hlogX_le
          _ = (4 : ℝ).sqrt * (Real.log ((X / s ^ 2 : ℕ) : ℝ)).sqrt := Real.sqrt_mul (by norm_num) _
          _ = 2 * (Real.log ((X / s ^ 2 : ℕ) : ℝ)).sqrt := by
                have : (4 : ℝ).sqrt = 2 := by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
                rw [this]
      have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have hY_cast : ((X / s ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((s : ℝ) ^ 2) := by
        rw [le_div_iff₀ (pow_pos hs_posR 2)]
        have : (X / s ^ 2) * s ^ 2 ≤ X := Nat.div_mul_le_self X (s ^ 2)
        exact_mod_cast this
      have hsqrtY_pos : 0 < (Real.log ((X / s ^ 2 : ℕ) : ℝ)).sqrt :=
        Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < X / s ^ 2)))
      have hinv_sqrt : 1 / (Real.log ((X / s ^ 2 : ℕ) : ℝ)).sqrt ≤ 2 / (Real.log (X : ℝ)).sqrt := by
        rw [div_le_div_iff₀ hsqrtY_pos hsqrtX_pos]
        linarith
      calc ((GoodNo3 (X / s ^ 2)).card : ℝ)
          ≤ 25 * ((X / s ^ 2 : ℕ) : ℝ) / (Real.log ((X / s ^ 2 : ℕ) : ℝ)).sqrt := hgb
        _ = 25 * ((X / s ^ 2 : ℕ) : ℝ) * (1 / (Real.log ((X / s ^ 2 : ℕ) : ℝ)).sqrt) := by ring
        _ ≤ 25 * ((X : ℝ) / ((s : ℝ) ^ 2)) * (2 / (Real.log (X : ℝ)).sqrt) := by
              apply mul_le_mul _ hinv_sqrt (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left hY_cast (by norm_num)
        _ = 50 * ((X : ℝ) / (Real.log (X : ℝ)).sqrt) * (1 / ((s : ℝ) ^ 2)) := by ring
    calc (Bsmall.card : ℝ)
        ≤ ∑ s ∈ Finset.Icc 1 R, ((GoodNo3 (X / s ^ 2)).card : ℝ) := by
            rw [← Nat.cast_sum]; exact_mod_cast h1
      _ ≤ ∑ s ∈ Finset.Icc 1 R, 50 * ((X : ℝ) / (Real.log (X : ℝ)).sqrt) * (1 / ((s : ℝ) ^ 2)) :=
            Finset.sum_le_sum hterm
      _ = 50 * ((X : ℝ) / (Real.log (X : ℝ)).sqrt) *
            ∑ s ∈ Finset.Icc 1 R, (1 : ℝ) / ((s : ℝ) ^ 2) := by rw [← Finset.mul_sum]
      _ ≤ 50 * ((X : ℝ) / (Real.log (X : ℝ)).sqrt) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_one_to_le R) (by positivity)
      _ = 100 * (X : ℝ) / (Real.log (X : ℝ)).sqrt := by ring
  have hlarge : (Blarge.card : ℝ) ≤ 3 * (X : ℝ) / (Real.log (X : ℝ)).sqrt := by
    have h1 : Blarge.card ≤ ∑ s ∈ Finset.Icc (R + 1) M, (X / s ^ 2) := by
      calc Blarge.card
          ≤ ∑ s ∈ Finset.Icc (R + 1) M, ((Finset.Icc 1 (X / s ^ 2)).image (fun t => s ^ 2 * t)).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ s ∈ Finset.Icc (R + 1) M, (Finset.Icc 1 (X / s ^ 2)).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = ∑ s ∈ Finset.Icc (R + 1) M, (X / s ^ 2) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Nat.card_Icc, Nat.add_sub_cancel]
    have h2 : (Blarge.card : ℝ) ≤ (X : ℝ) / (R : ℝ) := by
      have hle_sum : (Blarge.card : ℝ) ≤ ∑ s ∈ Finset.Icc (R + 1) M, (X : ℝ) * (1 / ((s : ℝ) ^ 2)) := by
        calc (Blarge.card : ℝ)
            ≤ ∑ s ∈ Finset.Icc (R + 1) M, ((X / s ^ 2 : ℕ) : ℝ) := by
                rw [← Nat.cast_sum]; exact_mod_cast h1
          _ ≤ ∑ s ∈ Finset.Icc (R + 1) M, (X : ℝ) * (1 / ((s : ℝ) ^ 2)) := by
                refine Finset.sum_le_sum fun s hs => ?_
                simp only [Finset.mem_Icc] at hs
                have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
                rw [mul_one_div, le_div_iff₀ (pow_pos hs_posR 2)]
                exact_mod_cast Nat.div_mul_le_self X (s ^ 2)
      rw [← Finset.mul_sum] at hle_sum
      have htail := sum_inv_sq_Icc_le (R + 1) M (by omega)
      simp only [Nat.add_sub_cancel] at htail
      calc (Blarge.card : ℝ)
          ≤ (X : ℝ) * (1 / (R : ℝ)) := le_trans hle_sum (mul_le_mul_of_nonneg_left htail (by positivity))
        _ = (X : ℝ) / (R : ℝ) := by ring
    have hX_le_2R4 : X ≤ (2 * R) ^ 4 := by
      have h1' : M < (R + 1) * (R + 1) := Nat.lt_succ_sqrt M
      have h2' : X < (M + 1) * (M + 1) := Nat.lt_succ_sqrt X
      have h3' : M + 1 ≤ (R + 1) * (R + 1) := by omega
      have h4' : (R + 1) ^ 4 ≤ (2 * R) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      calc X ≤ (M + 1) * (M + 1) := le_of_lt h2'
        _ ≤ ((R + 1) * (R + 1)) * ((R + 1) * (R + 1)) := Nat.mul_le_mul h3' h3'
        _ = (R + 1) ^ 4 := by ring
        _ ≤ (2 * R) ^ 4 := h4'
    have hX_posR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hR_posR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have hsqrt_le_3R : (Real.log (X : ℝ)).sqrt ≤ 3 * (R : ℝ) := by
      have hlog1 : Real.log (X : ℝ) ≤ 4 * Real.log (2 * (R : ℝ)) := by
        have h' : Real.log (X : ℝ) ≤ Real.log (((2 * R) ^ 4 : ℕ) : ℝ) :=
          Real.log_le_log hX_posR (by exact_mod_cast hX_le_2R4)
        rw [Nat.cast_pow, Real.log_pow] at h'
        push_cast at h'
        exact h'
      have hlog2 : Real.log (2 * (R : ℝ)) ≤ 2 * (R : ℝ) :=
        le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
      have hlog3 : Real.log (X : ℝ) ≤ (3 * (R : ℝ)) ^ 2 := by
        have hR_real : (16 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR16
        nlinarith
      calc (Real.log (X : ℝ)).sqrt
          ≤ ((3 * (R : ℝ)) ^ 2).sqrt := Real.sqrt_le_sqrt hlog3
        _ = 3 * (R : ℝ) := Real.sqrt_sq (by positivity)
    have hXR : (X : ℝ) / (R : ℝ) ≤ 3 * (X : ℝ) / (Real.log (X : ℝ)).sqrt := by
      rw [div_le_div_iff₀ hR_posR hsqrtX_pos]
      nlinarith
    linarith
  have hcard : (SumTwoSq X).card ≤ Bsmall.card + Blarge.card :=
    le_trans (Finset.card_le_card hcover) (Finset.card_union_le Bsmall Blarge)
  have hcard_r : ((SumTwoSq X).card : ℝ) ≤ (Bsmall.card : ℝ) + (Blarge.card : ℝ) := by
    exact_mod_cast hcard
  have hcomb : 100 * (X : ℝ) / (Real.log (X : ℝ)).sqrt + 3 * (X : ℝ) / (Real.log (X : ℝ)).sqrt =
      103 * (X : ℝ) / (Real.log (X : ℝ)).sqrt := by ring
  linarith

end OMA.Proof_Erdos89_H1

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R1_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨206, by norm_num, 65536, fun n hn => ?_⟩
  let k := Nat.sqrt n
  have hk256 : 256 ≤ k := Nat.le_sqrt.mpr (by omega)
  let I : Finset ℤ := (Finset.range k).image (Nat.cast : ℕ → ℤ)
  let S : Finset (ℤ × ℤ) := I ×ˢ I
  have hI_card : I.card = k :=
    (Finset.card_image_of_injective _ Nat.cast_injective).trans (Finset.card_range k)
  have hS_card : S.card = k * k := by
    rw [Finset.card_product, hI_card]
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [hS_card]; exact Nat.sqrt_le n
  · rw [hS_card]
    have hlt : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
    have hle : (k + 1) * (k + 1) ≤ (2 * k) * (2 * k) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  · dsimp only
    let q : ℤ × ℤ → ℝ := fun z => (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2
    have hsub : (S.offDiag.image fun pq => q (pq.1 - pq.2)) ⊆
        (OMA.Proof_Erdos89_H1.SumTwoSq (2 * n)).image (Nat.cast : ℕ → ℝ) := by
      intro r hr
      obtain ⟨⟨p₁, p₂⟩, hp, rfl⟩ := Finset.mem_image.mp hr
      simp only [Finset.mem_offDiag, S, Finset.mem_product, I, Finset.mem_image, Finset.mem_range] at hp
      obtain ⟨⟨⟨a₁, ha₁, ha₁_eq⟩, ⟨b₁, hb₁, hb₁_eq⟩⟩, ⟨⟨a₂, ha₂, ha₂_eq⟩, ⟨b₂, hb₂, hb₂_eq⟩⟩, hne⟩ := hp
      let dx : ℕ := (p₁.1 - p₂.1).natAbs
      let dy : ℕ := (p₁.2 - p₂.2).natAbs
      let m : ℕ := dx ^ 2 + dy ^ 2
      have hcast : q (p₁ - p₂) = (m : ℝ) := by
        dsimp only [q, m, dx, dy, Prod.fst_sub, Prod.snd_sub]
        have h1 : ((p₁.1 - p₂.1 : ℤ) : ℝ) ^ 2 = ((p₁.1 - p₂.1).natAbs : ℝ) ^ 2 := by
          have hi : (p₁.1 - p₂.1) ^ 2 = ((p₁.1 - p₂.1).natAbs : ℤ) ^ 2 := (Int.natAbs_sq _).symm
          have hr := congrArg (Int.cast : ℤ → ℝ) hi
          simpa only [Int.cast_pow, Int.cast_natCast] using hr
        have h2 : ((p₁.2 - p₂.2 : ℤ) : ℝ) ^ 2 = ((p₁.2 - p₂.2).natAbs : ℝ) ^ 2 := by
          have hi : (p₁.2 - p₂.2) ^ 2 = ((p₁.2 - p₂.2).natAbs : ℤ) ^ 2 := (Int.natAbs_sq _).symm
          have hr := congrArg (Int.cast : ℤ → ℝ) hi
          simpa only [Int.cast_pow, Int.cast_natCast] using hr
        rw [h1, h2]
        push_cast
        rfl
      have hdx_lt : dx < k := by
        dsimp only [dx]
        rw [← ha₁_eq, ← ha₂_eq]
        omega
      have hdy_lt : dy < k := by
        dsimp only [dy]
        rw [← hb₁_eq, ← hb₂_eq]
        omega
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hdx0 : dx = 0 := by dsimp only [m] at h0; nlinarith
        have hdy0 : dy = 0 := by dsimp only [m] at h0; nlinarith
        have h1 : p₁.1 = p₂.1 := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hdx0)
        have h2 : p₁.2 = p₂.2 := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hdy0)
        exact hne (Prod.ext h1 h2)
      have hm_le : m ≤ 2 * n := by
        have hk2 : k * k ≤ n := Nat.sqrt_le n
        dsimp only [m]
        nlinarith
      refine Finset.mem_image.mpr ⟨m, ?_, hcast.symm⟩
      simp only [OMA.Proof_Erdos89_H1.SumTwoSq, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hm_pos, hm_le⟩, ⟨dx, dy, rfl⟩⟩
    have hcard_le : (S.offDiag.image fun pq => q (pq.1 - pq.2)).card ≤
        (OMA.Proof_Erdos89_H1.SumTwoSq (2 * n)).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hbound := OMA.Proof_Erdos89_H1.sumTwoSq_card_bound (2 * n) (by omega)
    have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_le : Real.log (n : ℝ) ≤ Real.log ((2 * n : ℕ) : ℝ) :=
      Real.log_le_log hn_posR (by exact_mod_cast (by omega : n ≤ 2 * n))
    have hsqrt_le : (Real.log (n : ℝ)).sqrt ≤ (Real.log ((2 * n : ℕ) : ℝ)).sqrt :=
      Real.sqrt_le_sqrt hlog_le
    have hsqrt_n_pos : 0 < (Real.log (n : ℝ)).sqrt :=
      Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
    have hstep : 103 * ((2 * n : ℕ) : ℝ) / (Real.log ((2 * n : ℕ) : ℝ)).sqrt ≤
        206 * ((n : ℝ) / (Real.log (n : ℝ)).sqrt) := by
      have hcast2 : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
      have h1 : 103 * ((2 * n : ℕ) : ℝ) = 206 * (n : ℝ) := by rw [hcast2]; ring
      have h2 : 206 * ((n : ℝ) / (Real.log (n : ℝ)).sqrt) =
          206 * (n : ℝ) / (Real.log (n : ℝ)).sqrt := by ring
      rw [h1, h2]
      exact div_le_div_of_nonneg_left (by positivity) hsqrt_n_pos hsqrt_le
    calc ((S.offDiag.image fun pq => q (pq.1 - pq.2)).card : ℝ)
        ≤ ((OMA.Proof_Erdos89_H1.SumTwoSq (2 * n)).card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ 103 * ((2 * n : ℕ) : ℝ) / (Real.log ((2 * n : ℕ) : ℝ)).sqrt := hbound
      _ ≤ 206 * ((n : ℝ) / (Real.log (n : ℝ)).sqrt) := hstep
