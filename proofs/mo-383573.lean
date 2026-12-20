import OMAStatements.S_mo_383573

-- Problem: Average size of class groups of cyclotomic fields: three perspectives, MathOverflow 383573
-- Credit: @chenyangsu
--
-- Disproof outline. No asymptotic `S(X) ~ c X^α` with `c > 0`, `α > 0` can hold for any of the three
-- families, because their discriminants are too sparse.
-- * Analytic step (`no_formula`): if `S(X) ~ c X^α` and `μ > 1`, then `S(μX)/(c X^α) → μ^α ≠ 1`, so
--   `S(μX) ≠ S(X)` for all large `X`; that is, eventually every interval `(X, μX]` contains a
--   discriminant of the family.
-- * Arithmetic step (`key`): by Mathlib, `|Δ(ℚ(ζ_n))| = D(n) := n^φ(n) / ∏_{p ∣ n} p^(φ(n)/(p-1))`.
--   For `n ≥ 2` with `n ≢ 2 (mod 4)` this gives `D(n)^2 ≥ n^φ(n)`, and with `φ(n) (ω(n) + 1) ≥ n` and
--   `2^ω(n) ≤ n` we get `D(n)^4 ≥ 2^n`.
-- * Counting step (`gap`): take `μ = 17/16` (so `μ^8 ≤ 2`). If all intervals `(2^a μ^j, 2^a μ^(j+1)]`,
--   `j < 8a`, contained some `D(n)`, these would be `8a` distinct `n` with `2 ≤ n ≤ 8a`, which is
--   impossible. So intervals `(X, μX]` with no cyclotomic discriminant occur for arbitrarily large `X`,
--   and on them `S(μX) = S(X)` for each family (the members of `𝒦'` and `𝒦_p` are among the `ℚ(ζ_n)`
--   with `n ≢ 2 (mod 4)`, except `ℚ(ζ_2) = ℚ` with discriminant `1`).

namespace OMA.P_mo_383573

open NumberField Filter Asymptotics Topology OMA.S_mo_383573

/-- The closed formula for `|Δ(ℚ(ζ_n))|` from Mathlib. -/
def D (n : ℕ) : ℕ := n ^ n.totient / ∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1))

lemma absDisc_eq (n : ℕ) (hn : 0 < n) : absDisc n = (D n : ℝ) := by
  have : NeZero n := ⟨hn.ne'⟩
  have h1 := CyclotomicField.isCyclotomicExtension n ℚ
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) := by
    convert h1
    · rfl
    · exact Subsingleton.elim _ _
  rw [absDisc, D, ← IsCyclotomicExtension.Rat.natAbs_discr n (CyclotomicField n ℚ),
    Nat.cast_natAbs, Int.cast_abs]

lemma D_one : D 1 = 1 := by simp [D]

lemma D_two : D 2 = 1 := by
  simp [D, Nat.totient_prime Nat.prime_two, Nat.Prime.primeFactors Nat.prime_two]

lemma prod_le_card_mul (S : Finset ℕ) (hS : ∀ x ∈ S, 2 ≤ x) :
    ∏ p ∈ S, p ≤ (S.card + 1) * ∏ p ∈ S, (p - 1) := by
  revert hS
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    intro hS
    have haS : a ∉ S := fun h => lt_irrefl a (ha a h)
    have hS' : ∀ x ∈ S, 2 ≤ x := fun x hx => hS x (Finset.mem_insert_of_mem hx)
    have ha2 : 2 ≤ a := hS a (Finset.mem_insert_self a S)
    have hcard : (insert a S).card ≤ a - 1 := by
      have hsub : insert a S ⊆ Finset.Icc 2 a := by
        intro x hx
        rw [Finset.mem_Icc]
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨ha2, le_rfl⟩
        · exact ⟨hS' x hx, (ha x hx).le⟩
      have := Finset.card_le_card hsub
      simpa using this
    rw [Finset.card_insert_of_notMem haS] at hcard ⊢
    rw [Finset.prod_insert haS, Finset.prod_insert haS]
    have ih' := ih hS'
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hcard ⊢
    calc (b + 1) * ∏ p ∈ S, p ≤ (b + 1) * ((S.card + 1) * ∏ p ∈ S, (p - 1)) :=
          Nat.mul_le_mul_left _ ih'
      _ = ((b + 1) * (S.card + 1)) * ∏ p ∈ S, (p - 1) := by ring
      _ ≤ ((S.card + 1 + 1) * b) * ∏ p ∈ S, (p - 1) :=
          Nat.mul_le_mul_right _ (by nlinarith)
      _ = (S.card + 1 + 1) * (b * ∏ p ∈ S, (p - 1)) := by ring

lemma le_totient_mul (n : ℕ) : n ≤ n.totient * (n.primeFactors.card + 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors n
  have h2 := prod_le_card_mul n.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hP : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  refine Nat.le_of_mul_le_mul_right ?_ hP
  calc n * ∏ p ∈ n.primeFactors, p
      ≤ n * ((n.primeFactors.card + 1) * ∏ p ∈ n.primeFactors, (p - 1)) :=
        Nat.mul_le_mul_left _ h2
    _ = (n.primeFactors.card + 1) * (n * ∏ p ∈ n.primeFactors, (p - 1)) := by ring
    _ = (n.primeFactors.card + 1) * (n.totient * ∏ p ∈ n.primeFactors, p) := by rw [h1]
    _ = n.totient * (n.primeFactors.card + 1) * ∏ p ∈ n.primeFactors, p := by ring

lemma two_pow_card_le (n : ℕ) (hn : 0 < n) : 2 ^ n.primeFactors.card ≤ n := by
  calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_le_prod (fun _ _ => by norm_num)
          (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

lemma P_sq_le (n : ℕ) (hn : 0 < n) (h4 : n % 4 ≠ 2) :
    (∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1))) ^ 2 ≤ n ^ n.totient := by
  have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self hn.ne'
  calc (∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1))) ^ 2
      ≤ (∏ p ∈ n.primeFactors, p ^ n.factorization p) ^ n.totient := ?_
    _ = n ^ n.totient := by rw [hfac]
  rw [← Finset.prod_pow, ← Finset.prod_pow]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  rw [← pow_mul, ← pow_mul]
  apply Nat.pow_le_pow_right hpp.pos
  have hf1 : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hn.ne').mp hpd
  rcases hpp.eq_two_or_odd' with rfl | hodd
  · have h4d : 2 ^ 2 ∣ n := by
      have : 4 ∣ n := by omega
      simpa using this
    have hf2 : 2 ≤ n.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp h4d
    calc n.totient / (2 - 1) * 2 = 2 * n.totient := by simp [mul_comm]
      _ ≤ n.factorization 2 * n.totient := Nat.mul_le_mul_right _ hf2
  · have hp3 : 3 ≤ p := by
      rcases hodd with ⟨k, hk⟩
      have := hpp.two_le
      omega
    calc n.totient / (p - 1) * 2 ≤ n.totient := by
          have h1 : n.totient / (p - 1) ≤ n.totient / 2 :=
            Nat.div_le_div_left (by omega) (by norm_num)
          have h2 : n.totient / 2 * 2 ≤ n.totient := Nat.div_mul_le_self _ _
          omega
      _ ≤ n.factorization p * n.totient := Nat.le_mul_of_pos_left _ hf1

lemma key (n : ℕ) (hn : 2 ≤ n) (h4 : n % 4 ≠ 2) : 2 ^ n ≤ D n ^ 4 := by
  have hn0 : 0 < n := by omega
  have hdvd := Nat.prod_primeFactors_pow_totient_ediv_dvd hn0
  have hDP : D n * ∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1)) = n ^ n.totient :=
    Nat.div_mul_cancel hdvd
  have hP2 := P_sq_le n hn0 h4
  have hpos : 0 < n ^ n.totient := pow_pos hn0 _
  have hD2 : n ^ n.totient ≤ D n ^ 2 := by
    have : n ^ n.totient * n ^ n.totient ≤ D n ^ 2 * n ^ n.totient := by
      calc n ^ n.totient * n ^ n.totient
          = (D n * ∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1))) ^ 2 := by rw [hDP]; ring
        _ = D n ^ 2 * (∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1))) ^ 2 := by ring
        _ ≤ D n ^ 2 * n ^ n.totient := Nat.mul_le_mul_left _ hP2
    exact Nat.le_of_mul_le_mul_right this hpos
  have hω := le_totient_mul n
  have h2ω := two_pow_card_le n hn0
  have h3 : 2 ^ n ≤ (n ^ n.totient) ^ 2 := by
    calc 2 ^ n ≤ 2 ^ (n.totient * (n.primeFactors.card + 1)) :=
          Nat.pow_le_pow_right (by norm_num) hω
      _ = (2 ^ n.primeFactors.card) ^ n.totient * 2 ^ n.totient := by
          rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ n ^ n.totient * n ^ n.totient :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h2ω _) (Nat.pow_le_pow_left hn _)
      _ = (n ^ n.totient) ^ 2 := by ring
  calc 2 ^ n ≤ (n ^ n.totient) ^ 2 := h3
    _ ≤ (D n ^ 2) ^ 2 := Nat.pow_le_pow_left hD2 2
    _ = D n ^ 4 := by ring

/-- The ratio used for the gaps. -/
noncomputable def μ : ℝ := 17 / 16

lemma gap (X₀ : ℝ) : ∃ X ≥ X₀, 1 ≤ X ∧
    ∀ n : ℕ, 0 < n → n % 4 ≠ 2 → ¬ (X < (D n : ℝ) ∧ (D n : ℝ) ≤ μ * X) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (max X₀ 1) (by norm_num : (1:ℝ) < 2)
  have hμ1 : (1:ℝ) ≤ μ := by norm_num [μ]
  have hμ8 : μ ^ 8 ≤ 2 := by norm_num [μ]
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at ha
    · exact h
  have h2a : (1:ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  have hXj : ∀ j : ℕ, X₀ ≤ 2 ^ a * μ ^ j ∧ 1 ≤ 2 ^ a * μ ^ j := by
    intro j
    have hμj : (1:ℝ) ≤ μ ^ j := one_le_pow₀ hμ1
    have : (2:ℝ) ^ a ≤ 2 ^ a * μ ^ j := le_mul_of_one_le_right (by positivity) hμj
    exact ⟨(le_max_left _ _).trans (ha.le.trans this), h2a.trans this⟩
  choose f hf using fun j : ℕ => hcon (2 ^ a * μ ^ j) (hXj j).1 (hXj j).2
  have hup : ∀ j, (D (f j) : ℝ) ≤ 2 ^ a * μ ^ (j + 1) := by
    intro j
    have := (hf j).2.2.2
    calc (D (f j) : ℝ) ≤ μ * (2 ^ a * μ ^ j) := this
      _ = 2 ^ a * μ ^ (j + 1) := by ring
  have hmaps : ∀ j ∈ Finset.range (8 * a), f j ∈ Finset.Icc 2 (8 * a) := by
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨hpos, h4, hlo, -⟩ := hf j
    have hf2 : 2 ≤ f j := by
      by_contra hlt
      have h1 : f j = 1 := by omega
      rw [h1, D_one] at hlo
      push_cast at hlo
      linarith [(hXj j).2]
    rw [Finset.mem_Icc]
    refine ⟨hf2, ?_⟩
    have hbound : (D (f j) : ℝ) ≤ 2 ^ (2 * a) := by
      calc (D (f j) : ℝ) ≤ 2 ^ a * μ ^ (j + 1) := hup j
        _ ≤ 2 ^ a * μ ^ (8 * a) := by
            gcongr
            omega
        _ = 2 ^ a * (μ ^ 8) ^ a := by rw [← pow_mul]
        _ ≤ 2 ^ a * 2 ^ a := by
            gcongr
        _ = 2 ^ (2 * a) := by ring
    have hbN : D (f j) ≤ 2 ^ (2 * a) := by exact_mod_cast hbound
    have hk := key (f j) hf2 h4
    have : 2 ^ f j ≤ 2 ^ (8 * a) := by
      calc 2 ^ f j ≤ D (f j) ^ 4 := hk
        _ ≤ (2 ^ (2 * a)) ^ 4 := Nat.pow_le_pow_left hbN 4
        _ = 2 ^ (8 * a) := by ring
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  have hinj : Set.InjOn f (Finset.range (8 * a) : Set ℕ) := by
    have hlt : ∀ i j, i < j → f i ≠ f j := by
      intro i j hij heq
      have h1 := hup i
      have h2 := (hf j).2.2.1
      rw [heq] at h1
      have : (2:ℝ) ^ a * μ ^ (i + 1) ≤ 2 ^ a * μ ^ j := by
        gcongr
        omega
      linarith
    intro i _ j _ hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hlt i j h)
    · exact h
    · exact absurd hij.symm (hlt j i h)
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  simp only [Finset.card_range, Nat.card_Icc] at hcard
  omega

lemma no_formula (S : ℝ → ℝ) (hgap : ∀ X₀ : ℝ, ∃ X ≥ X₀, S (μ * X) = S X) :
    ¬ HasFormulaLike1 S := by
  rintro ⟨c, α, hc, hα, h⟩
  have hμ0 : (0:ℝ) < μ := by norm_num [μ]
  have hμ1 : (1:ℝ) < μ := by norm_num [μ]
  have hv : ∀ᶠ X in atTop, (fun X : ℝ => c * X ^ α) X ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with X hX
    exact (mul_pos hc (Real.rpow_pos_of_pos hX α)).ne'
  have h1 : Tendsto (fun X => S X / (c * X ^ α)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hv).mp h
  have hlin : Tendsto (fun X : ℝ => μ * X) atTop atTop := tendsto_id.const_mul_atTop hμ0
  have h2 : Tendsto (fun X => S (μ * X) / (c * (μ * X) ^ α)) atTop (𝓝 1) := h1.comp hlin
  have h3 : Tendsto (fun X => S (μ * X) / (c * (μ * X) ^ α) * μ ^ α - S X / (c * X ^ α))
      atTop (𝓝 (1 * μ ^ α - 1)) := (h2.mul_const _).sub h1
  have hpos : 0 < 1 * μ ^ α - 1 := by
    have := Real.one_lt_rpow hμ1 hα
    linarith
  have hev := (h3.eventually (lt_mem_nhds hpos)).and (eventually_gt_atTop (0:ℝ))
  obtain ⟨X₁, hX₁⟩ := hev.exists_forall_of_atTop
  obtain ⟨X, hX, hSX⟩ := hgap X₁
  obtain ⟨hlt, hXpos⟩ := hX₁ X hX
  rw [hSX, Real.mul_rpow hμ0.le hXpos.le] at hlt
  have hcX : 0 < X ^ α := Real.rpow_pos_of_pos hXpos α
  have hμα : 0 < μ ^ α := Real.rpow_pos_of_pos hμ0 α
  have : S X / (c * (μ ^ α * X ^ α)) * μ ^ α - S X / (c * X ^ α) = 0 := by
    field_simp
    ring
  linarith

lemma finsum_cond_congr {f : ℕ → ℝ} {A B : ℕ → Prop} (h : ∀ n, A n ↔ B n) :
    ∑ᶠ (n) (_ : A n), f n = ∑ᶠ (n) (_ : B n), f n := by
  have : A = B := funext fun n => propext (h n)
  subst this
  rfl

lemma gapAbs (X₀ : ℝ) : ∃ X ≥ X₀, 1 ≤ X ∧ X ≤ μ * X ∧
    ∀ n : ℕ, 0 < n → n % 4 ≠ 2 → absDisc n ≤ μ * X → absDisc n ≤ X := by
  obtain ⟨X, hX, h1, hg⟩ := gap X₀
  refine ⟨X, hX, h1, by nlinarith [show (1:ℝ) ≤ μ by norm_num [μ]], fun n hn h4 hd => ?_⟩
  rw [absDisc_eq n hn] at hd ⊢
  by_contra hlt
  exact hg n hn h4 ⟨lt_of_not_ge hlt, hd⟩

lemma gap_sumAll (X₀ : ℝ) : ∃ X ≥ X₀, sumAll (μ * X) = sumAll X := by
  obtain ⟨X, hX, -, hXle, hg⟩ := gapAbs X₀
  refine ⟨X, hX, finsum_cond_congr fun n => ?_⟩
  constructor
  · rintro ⟨hn, h4, hd⟩
    exact ⟨hn, h4, hg n hn h4 hd⟩
  · rintro ⟨hn, h4, hd⟩
    exact ⟨hn, h4, hd.trans hXle⟩

lemma gap_sumPrime (X₀ : ℝ) : ∃ X ≥ X₀, sumPrime (μ * X) = sumPrime X := by
  obtain ⟨X, hX, h1, hXle, hg⟩ := gapAbs X₀
  refine ⟨X, hX, finsum_cond_congr fun p => ?_⟩
  constructor
  · rintro ⟨hp, hd⟩
    refine ⟨hp, ?_⟩
    rcases hp.eq_two_or_odd' with rfl | hodd
    · rw [absDisc_eq 2 (by norm_num), D_two]
      exact_mod_cast h1
    · have h4 : p % 4 ≠ 2 := by
        rcases hodd with ⟨k, hk⟩
        omega
      exact hg p hp.pos h4 hd
  · rintro ⟨hp, hd⟩
    exact ⟨hp, hd.trans hXle⟩

lemma gap_sumPrimePow (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (X₀ : ℝ) :
    ∃ X ≥ X₀, sumPrimePow p (μ * X) = sumPrimePow p X := by
  obtain ⟨X, hX, -, hXle, hg⟩ := gapAbs X₀
  refine ⟨X, hX, finsum_cond_congr fun n => ?_⟩
  have hodd : Odd (p ^ n) := (hp.odd_of_ne_two hp2).pow
  have h4 : p ^ n % 4 ≠ 2 := by
    rcases hodd with ⟨k, hk⟩
    omega
  have hpos : 0 < p ^ n := pow_pos hp.pos n
  constructor
  · rintro ⟨hn, hd⟩
    exact ⟨hn, hg _ hpos h4 hd⟩
  · rintro ⟨hn, hd⟩
    exact ⟨hn, hd.trans hXle⟩

end OMA.P_mo_383573

open OMA.P_mo_383573 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383573.main) := by
  rintro (h | h | ⟨p, hp, hp2, h⟩)
  · exact no_formula _ gap_sumAll h
  · exact no_formula _ gap_sumPrime h
  · exact no_formula _ (gap_sumPrimePow p hp hp2) h
