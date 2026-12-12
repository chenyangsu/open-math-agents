import OMAReductions.R_oeis_a182134_R1
import Mathlib

/-!
# Upper-endpoint monotonicity for OEIS A182134

We prove `OMA.R_oeis_a182134_R1.H1`: for all `n ≥ 16`,
`nthPrime n ^ ((n + 1) * (n + 1)) ≤ nthPrime (n + 1) ^ ((n + 2) * n)`.

Proof outline:
1. For `n ≥ 16`, both `nthPrime n` and `nthPrime (n + 1)` are odd primes, so
   `nthPrime n + 2 ≤ nthPrime (n + 1)`.
2. Taking the `k = 4` term of the binomial expansion of `(2 + nthPrime n) ^ (n * (n + 2))` shows
   that `nthPrime n ^ 5 ≤ 16 * Nat.choose (n * (n + 2)) 4` suffices.
3. Chebyshev's elementary central-binomial estimate
   `4 ^ m ≤ (2 * m + 1) * C(2m, m) ≤ (2 * m + 1) * (2 * m) ^ π(2m)` (via Kummer's
   `padicValNat_choose'`) yields `nthPrime n ≤ 2 * n * (Nat.log 2 n + 2)` for all `n ≥ 2`.
4. For `n ≥ 256` (`L = Nat.log 2 n ≥ 8`), the elementary induction `48 * (L + 2) ^ 5 ≤ 8 ^ L`
   gives `nthPrime n ^ 5 ≤ 16 * Nat.choose (n * (n + 2)) 4`.
5. For `16 ≤ n ≤ 255`, five prime-counting checkpoints (`π(83) ≥ 23`, `π(157) ≥ 37`,
   `π(317) ≥ 66`, `π(787) ≥ 138`, `π(1613) ≥ 255`) close all remaining `n`.
-/

namespace OMA.OeisA182134R1H1

open Finset OMA.S_oeis_a182134

/-! ### Part 1: Fast certified prime-counting for small checkpoints -/

private def trialDiv (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f + 1 => if n < d * d then true else if n % d = 0 then false else trialDiv n (d + 1) f

private lemma trialDiv_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d + f) * (d + f) →
    (trialDiv n d f = true ↔ ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [trialDiv, true_iff]
    intro m hm hmm
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [trialDiv]
    by_cases h1 : n < d * d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true, Bool.false_eq_true, false_iff]
        intro H
        exact H d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero h2)
      · simp only [h2, if_false]
        rw [ih (d + 1) (by omega) (by rw [show d + 1 + f = d + (f + 1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with rfl | hlt
          · intro hdvd
            exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
          · exact H m hlt hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && trialDiv n 2 (Nat.sqrt n + 1)

private lemma isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  have hsq : n < (2 + (Nat.sqrt n + 1)) * (2 + (Nat.sqrt n + 1)) := by
    have h := Nat.lt_succ_sqrt' n
    rw [sq, Nat.succ_eq_add_one] at h
    have hle : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ (2 + (Nat.sqrt n + 1)) * (2 + (Nat.sqrt n + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact lt_of_lt_of_le h hle
  rw [Nat.prime_def_le_sqrt, isPrimeB, Bool.and_eq_true, decide_eq_true_iff,
    trialDiv_spec n (Nat.sqrt n + 1) 2 (by decide) hsq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

private def primeCountB : ℕ → ℕ
  | 0 => 0
  | n + 1 => primeCountB n + if isPrimeB n then 1 else 0

private lemma primeCountB_eq_count (n : ℕ) : primeCountB n = Nat.count Nat.Prime n := by
  induction n with
  | zero => simp [primeCountB]
  | succ n ih =>
    rw [primeCountB, Nat.count_succ, ih]
    by_cases h : Nat.Prime n
    · simp [h, (isPrimeB_iff n).mpr h]
    · have hf : isPrimeB n = false := by
        cases e : isPrimeB n
        · rfl
        · exact (h ((isPrimeB_iff n).mp e)).elim
      simp [h, hf]

private lemma nthPrime_le_of_countB {n K B : ℕ} (hn1 : 1 ≤ n) (hnK : n ≤ K)
    (hcnt : K ≤ primeCountB (B + 1)) : nthPrime n ≤ B := by
  rw [primeCountB_eq_count] at hcnt
  have hlt : nthPrime n < B + 1 := Nat.nth_lt_of_lt_count (show n - 1 < Nat.count Nat.Prime (B + 1) by omega)
  omega

set_option maxRecDepth 200000 in
private lemma countB_checkpoints :
    23 ≤ primeCountB 84 ∧ 37 ≤ primeCountB 158 ∧ 66 ≤ primeCountB 318 ∧
    138 ≤ primeCountB 788 ∧ 255 ≤ primeCountB 1614 := by
  decide +kernel

/-! ### Part 2: Elementary Chebyshev bound `nthPrime n ≤ 2 * n * (Nat.log 2 n + 2)` -/

private lemma central_binom_lower (m : ℕ) :
    4 ^ m ≤ (2 * m + 1) * Nat.choose (2 * m) m := by
  have hsum : 2 ^ (2 * m) = ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k :=
    (Nat.sum_range_choose (2 * m)).symm
  have h4 : 4 ^ m = 2 ^ (2 * m) := by
    rw [pow_mul]
    norm_num
  rw [h4, hsum]
  calc
    ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k
        ≤ ∑ _k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) m := by
          apply Finset.sum_le_sum
          intro k _
          simpa [show 2 * m / 2 = m by omega] using Nat.choose_le_middle k (2 * m)
    _ = (2 * m + 1) * Nat.choose (2 * m) m := by simp

private lemma central_binom_upper (m : ℕ) (hm : 1 ≤ m) :
    Nat.choose (2 * m) m ≤ (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) := by
  classical
  have hne : Nat.choose (2 * m) m ≠ 0 := Nat.choose_ne_zero (by omega)
  have hfac : ∏ p ∈ (Nat.choose (2 * m) m).primeFactors,
      p ^ ((Nat.choose (2 * m) m).factorization p) = Nat.choose (2 * m) m := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.factorization_prod_pow_eq_self hne
  let P : Finset ℕ := (Finset.range (2 * m + 1)).filter Nat.Prime
  have hsub : (Nat.choose (2 * m) m).primeFactors ⊆ P := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ Nat.choose (2 * m) m := Nat.dvd_of_mem_primeFactors hp
    have hfac_eq := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    have hdvd_fac : p ∣ (2 * m).factorial := by
      rw [← hfac_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
    have hple : p ≤ 2 * m := hpr.dvd_factorial.mp hdvd_fac
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩
  have hterm : ∀ p ∈ (Nat.choose (2 * m) m).primeFactors,
      p ^ ((Nat.choose (2 * m) m).factorization p) ≤ 2 * m := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    haveI : Fact p.Prime := ⟨hpr⟩
    have hval : (Nat.choose (2 * m) m).factorization p ≤ Nat.log p (2 * m) := by
      rw [Nat.factorization_def _ hpr]
      have h2m : 2 * m = m + m := by omega
      rw [h2m]
      calc
        padicValNat p (Nat.choose (m + m) m)
            = ((Finset.Ico 1 (Nat.log p (m + m) + 1)).filter _).card :=
              padicValNat_choose' (Nat.log p (m + m)).lt_succ_self
        _ ≤ (Finset.Ico 1 (Nat.log p (m + m) + 1)).card := Finset.card_filter_le _ _
        _ = Nat.log p (m + m) := by rw [Nat.card_Ico]; omega
    exact (Nat.pow_le_pow_right hpr.pos hval).trans (Nat.pow_log_le_self p (by omega))
  calc
    Nat.choose (2 * m) m
        = ∏ p ∈ (Nat.choose (2 * m) m).primeFactors,
            p ^ ((Nat.choose (2 * m) m).factorization p) := hfac.symm
    _ ≤ ∏ _p ∈ (Nat.choose (2 * m) m).primeFactors, (2 * m) :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hterm
    _ ≤ ∏ _p ∈ P, (2 * m) :=
          Finset.prod_le_prod_of_subset_of_one_le' hsub (fun _ _ _ => by omega)
    _ = (2 * m) ^ P.card := by simp
    _ = (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) := by
          rw [Nat.count_eq_card_filter_range]

private lemma add_two_le_two_pow_succ : ∀ L : ℕ, 1 ≤ L → L + 2 ≤ 2 ^ (L + 1) := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      rw [pow_succ]
      omega

private lemma nthPrime_le_chebyshev (n : ℕ) (hn : 2 ≤ n) :
    nthPrime n ≤ 2 * n * (Nat.log 2 n + 2) := by
  let L := Nat.log 2 n
  let m := n * (L + 2)
  have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 1 ≤ n)
  have hm1 : 1 ≤ m := by
    have : 1 ≤ L + 2 := by omega
    exact Nat.mul_pos (by omega) this
  have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hLpow : L + 2 ≤ 2 ^ (L + 1) := add_two_le_two_pow_succ L hL1
  have h2m1_le : 2 * m + 1 ≤ 2 ^ (2 * L + 3) := by
    have h1 : 2 * n * (L + 2) + 1 ≤ 2 * (2 ^ (L + 1) - 1) * (L + 2) + 1 := by
      have : n ≤ 2 ^ (L + 1) - 1 := by omega
      have hmul := Nat.mul_le_mul_right (L + 2) (Nat.mul_le_mul_left 2 this)
      omega
    have h2 : 2 * (2 ^ (L + 1) - 1) * (L + 2) + 1 ≤ 2 * 2 ^ (L + 1) * (L + 2) := by
      have hp1 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ _ (by decide)
      have hrew : 2 * (2 ^ (L + 1) - 1) * (L + 2) + 2 * (L + 2) = 2 * 2 ^ (L + 1) * (L + 2) := by
        have hsub : (2 ^ (L + 1) - 1) + 1 = 2 ^ (L + 1) := by omega
        calc
          2 * (2 ^ (L + 1) - 1) * (L + 2) + 2 * (L + 2)
              = 2 * ((2 ^ (L + 1) - 1) + 1) * (L + 2) := by ring
          _ = 2 * 2 ^ (L + 1) * (L + 2) := by rw [hsub]
      omega
    have h3 : 2 * 2 ^ (L + 1) * (L + 2) ≤ 2 ^ (2 * L + 3) := by
      have hmul := Nat.mul_le_mul_left (2 * 2 ^ (L + 1)) hLpow
      have hpow : 2 * 2 ^ (L + 1) * 2 ^ (L + 1) = 2 ^ (2 * L + 3) := by
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
      omega
    change 2 * (n * (L + 2)) + 1 ≤ 2 ^ (2 * L + 3)
    have hassoc : 2 * (n * (L + 2)) + 1 = 2 * n * (L + 2) + 1 := by ring
    omega
  let pi := Nat.count Nat.Prime (2 * m + 1)
  have hpow_le : 2 ^ (2 * m) ≤ 2 ^ ((2 * L + 3) * (pi + 1)) := by
    calc
      2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
      _ ≤ (2 * m + 1) * Nat.choose (2 * m) m := central_binom_lower m
      _ ≤ (2 * m + 1) * (2 * m) ^ pi := Nat.mul_le_mul_left _ (central_binom_upper m hm1)
      _ ≤ (2 * m + 1) * (2 * m + 1) ^ pi :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) pi)
      _ = (2 * m + 1) ^ (pi + 1) := by rw [pow_succ']
      _ ≤ (2 ^ (2 * L + 3)) ^ (pi + 1) := Nat.pow_le_pow_left h2m1_le (pi + 1)
      _ = 2 ^ ((2 * L + 3) * (pi + 1)) := (pow_mul _ _ _).symm
  have hexp : 2 * m ≤ (2 * L + 3) * (pi + 1) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le
  have hpi_ge : n ≤ pi := by
    by_contra hlt
    have hle : pi + 1 ≤ n := by omega
    have h1 : (2 * L + 3) * (pi + 1) ≤ (2 * L + 3) * n := Nat.mul_le_mul_left _ hle
    have h2 : 2 * m = (2 * L + 3) * n + n := by dsimp only [m]; ring
    omega
  have hnth_lt : nthPrime n < 2 * m + 1 :=
    Nat.nth_lt_of_lt_count (show n - 1 < Nat.count Nat.Prime (2 * m + 1) by omega)
  have hle : nthPrime n ≤ 2 * m := Nat.lt_succ_iff.mp hnth_lt
  have hassoc : 2 * m = 2 * n * (L + 2) := by dsimp only [m]; ring
  rw [hassoc] at hle
  exact hle

/-! ### Part 3: Binomial step and `48 * (L + 2) ^ 5 ≤ 8 ^ L` for `L ≥ 8` -/

private lemma nthPrime_add_two_le (n : ℕ) (hn : 2 ≤ n) :
    nthPrime n + 2 ≤ nthPrime (n + 1) := by
  have hp1 : (nthPrime n).Prime := Nat.prime_nth_prime (n - 1)
  have hp2 : (nthPrime (n + 1)).Prime := Nat.prime_nth_prime n
  have hlt : nthPrime n < nthPrime (n + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (show n - 1 < n by omega)
  have hgt2 : 2 < nthPrime n := by
    have h2 : nthPrime 1 = 2 := Nat.nth_prime_zero_eq_two
    have hs : nthPrime 1 < nthPrime n :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < n - 1 by omega)
    omega
  obtain ⟨k1, hk1⟩ := hp1.odd_of_ne_two (by omega)
  obtain ⟨k2, hk2⟩ := hp2.odd_of_ne_two (by omega)
  omega

private lemma step_of_fifth_le (n : ℕ) (hn : 16 ≤ n)
    (h5 : nthPrime n ^ 5 ≤ 16 * Nat.choose (n * (n + 2)) 4) :
    nthPrime n ^ ((n + 1) * (n + 1)) ≤ nthPrime (n + 1) ^ ((n + 2) * n) := by
  let N := n * (n + 2)
  have hN4 : 4 ≤ N := by dsimp only [N]; nlinarith
  have hbin : 16 * Nat.choose N 4 * nthPrime n ^ (N - 4) ≤ (nthPrime n + 2) ^ N := by
    have hadd : (2 + nthPrime n) ^ N =
        ∑ k ∈ Finset.range (N + 1), 2 ^ k * nthPrime n ^ (N - k) * Nat.choose N k :=
      add_pow 2 (nthPrime n) N
    have hterm : 2 ^ 4 * nthPrime n ^ (N - 4) * Nat.choose N 4 ≤ (2 + nthPrime n) ^ N := by
      rw [hadd]
      exact Finset.single_le_sum (f := fun k => 2 ^ k * nthPrime n ^ (N - k) * Nat.choose N k)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have hcomm : 2 + nthPrime n = nthPrime n + 2 := add_comm _ _
    have hrew : 16 * Nat.choose N 4 * nthPrime n ^ (N - 4) =
        2 ^ 4 * nthPrime n ^ (N - 4) * Nat.choose N 4 := by ring
    rw [hcomm] at hterm
    rw [hrew]
    exact hterm
  have hpow_split : nthPrime n ^ ((n + 1) * (n + 1)) = nthPrime n ^ 5 * nthPrime n ^ (N - 4) := by
    rw [← pow_add]
    congr 1
    have hN1 : (n + 1) * (n + 1) = N + 1 := by dsimp only [N]; ring
    omega
  have hgap := nthPrime_add_two_le n (by omega)
  have hNcomm : N = (n + 2) * n := Nat.mul_comm n (n + 2)
  calc
    nthPrime n ^ ((n + 1) * (n + 1))
        = nthPrime n ^ 5 * nthPrime n ^ (N - 4) := hpow_split
    _ ≤ (16 * Nat.choose N 4) * nthPrime n ^ (N - 4) := Nat.mul_le_mul_right _ h5
    _ ≤ (nthPrime n + 2) ^ N := hbin
    _ ≤ nthPrime (n + 1) ^ N := Nat.pow_le_pow_left hgap N
    _ = nthPrime (n + 1) ^ ((n + 2) * n) := by rw [hNcomm]

private lemma fortyEight_pow_le_eight_pow : ∀ L : ℕ, 8 ≤ L → 48 * (L + 2) ^ 5 ≤ 8 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hstep : (k + 3) ^ 5 ≤ 8 * (k + 2) ^ 5 := by
        have hlin : 2 * (k + 3) ≤ 3 * (k + 2) := by omega
        have hpow : (2 * (k + 3)) ^ 5 ≤ (3 * (k + 2)) ^ 5 := Nat.pow_le_pow_left hlin 5
        have h32 : 32 * (k + 3) ^ 5 ≤ 243 * (k + 2) ^ 5 := by
          have hl : (2 * (k + 3)) ^ 5 = 32 * (k + 3) ^ 5 := by ring
          have hr : (3 * (k + 2)) ^ 5 = 243 * (k + 2) ^ 5 := by ring
          omega
        omega
      calc
        48 * (k + 1 + 2) ^ 5 = 48 * (k + 3) ^ 5 := by ring
        _ ≤ 48 * (8 * (k + 2) ^ 5) := Nat.mul_le_mul_left 48 hstep
        _ = 8 * (48 * (k + 2) ^ 5) := by ring
        _ ≤ 8 * 8 ^ k := Nat.mul_le_mul_left 8 ih
        _ = 8 ^ (k + 1) := (pow_succ' 8 k).symm

private lemma choose_four_lower (N : ℕ) :
    N * (N - 1) * (N - 2) * (N - 3) = 24 * Nat.choose N 4 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose N 4
  rw [Nat.descFactorial_eq_prod_range] at h
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.sub_zero] at h
  have h24 : Nat.factorial 4 = 24 := by decide
  rw [h24] at h
  exact h

private lemma fifth_le_choose_four {B N : ℕ}
    (h : 3 * B ^ 5 ≤ 2 * (N * (N - 1) * (N - 2) * (N - 3))) :
    B ^ 5 ≤ 16 * Nat.choose N 4 := by
  have hch := choose_four_lower N
  omega

theorem main_solution : OMA.R_oeis_a182134_R1.H1 := by
  intro n hn
  apply step_of_fifth_le n hn
  by_cases hbig : 256 ≤ n
  · let L := Nat.log 2 n
    have hL8 : 8 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 8 ≤ n)
    have hp_le : nthPrime n ≤ 2 * n * (L + 2) := nthPrime_le_chebyshev n (by omega)
    have h48 : 48 * (L + 2) ^ 5 ≤ 8 ^ L := fortyEight_pow_le_eight_pow L hL8
    have h8L : 8 ^ L ≤ n ^ 3 := by
      have h2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
      have h8 : 8 ^ L = (2 ^ L) ^ 3 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [h8]
      exact Nat.pow_le_pow_left h2L 3
    have h48n : 48 * (L + 2) ^ 5 ≤ n ^ 3 := h48.trans h8L
    let N := n * (n + 2)
    have hNge : n ^ 2 ≤ N - 3 := by
      have h1 : n ^ 2 + 3 ≤ N := by dsimp only [N]; nlinarith
      omega
    have hprod_ge : n ^ 8 ≤ N * (N - 1) * (N - 2) * (N - 3) := by
      have h1 : n ^ 2 ≤ N := by omega
      have h2 : n ^ 2 ≤ N - 1 := by omega
      have h3 : n ^ 2 ≤ N - 2 := by omega
      have h4 : n ^ 2 ≤ N - 3 := hNge
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
      have hl : n ^ 2 * n ^ 2 * n ^ 2 * n ^ 2 = n ^ 8 := by ring
      omega
    have hch := choose_four_lower N
    have h3 : 3 * nthPrime n ^ 5 ≤ 3 * (16 * Nat.choose N 4) := by
      calc
        3 * nthPrime n ^ 5
            ≤ 3 * (2 * n * (L + 2)) ^ 5 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hp_le 5)
        _ = 2 * n ^ 5 * (48 * (L + 2) ^ 5) := by ring
        _ ≤ 2 * n ^ 5 * n ^ 3 := Nat.mul_le_mul_left _ h48n
        _ = 2 * n ^ 8 := by ring
        _ ≤ 2 * (N * (N - 1) * (N - 2) * (N - 3)) := Nat.mul_le_mul_left 2 hprod_ge
        _ = 2 * (24 * Nat.choose N 4) := by rw [hch]
        _ = 3 * (16 * Nat.choose N 4) := by ring
    exact Nat.le_of_mul_le_mul_left h3 (by decide : 0 < 3)
  · obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := countB_checkpoints
    have hmono : ∀ a : ℕ, a ≤ n →
        16 * Nat.choose (a * (a + 2)) 4 ≤ 16 * Nat.choose (n * (n + 2)) 4 := fun a ha =>
      Nat.mul_le_mul_left 16 (Nat.choose_le_choose 4 (Nat.mul_le_mul ha (by omega)))
    by_cases h1 : n ≤ 23
    · have hp : nthPrime n ≤ 83 := nthPrime_le_of_countB (by omega) h1 hc1
      exact (Nat.pow_le_pow_left hp 5).trans
        ((fifth_le_choose_four (B := 83) (N := 16 * (16 + 2)) (by norm_num)).trans (hmono 16 hn))
    · by_cases h2 : n ≤ 37
      · have hp : nthPrime n ≤ 157 := nthPrime_le_of_countB (by omega) h2 hc2
        exact (Nat.pow_le_pow_left hp 5).trans
          ((fifth_le_choose_four (B := 157) (N := 24 * (24 + 2)) (by norm_num)).trans (hmono 24 (by omega)))
      · by_cases h3 : n ≤ 66
        · have hp : nthPrime n ≤ 317 := nthPrime_le_of_countB (by omega) h3 hc3
          exact (Nat.pow_le_pow_left hp 5).trans
            ((fifth_le_choose_four (B := 317) (N := 38 * (38 + 2)) (by norm_num)).trans (hmono 38 (by omega)))
        · by_cases h4 : n ≤ 138
          · have hp : nthPrime n ≤ 787 := nthPrime_le_of_countB (by omega) h4 hc4
            exact (Nat.pow_le_pow_left hp 5).trans
              ((fifth_le_choose_four (B := 787) (N := 67 * (67 + 2)) (by norm_num)).trans (hmono 67 (by omega)))
          · have hp : nthPrime n ≤ 1613 := nthPrime_le_of_countB (by omega) (by omega) hc5
            exact (Nat.pow_le_pow_left hp 5).trans
              ((fifth_le_choose_four (B := 1613) (N := 139 * (139 + 2)) (by norm_num)).trans (hmono 139 (by omega)))

end OMA.OeisA182134R1H1

theorem OMA.solution : OMA.R_oeis_a182134_R1.H1 := OMA.OeisA182134R1H1.main_solution
