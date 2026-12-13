import OMAReductions.R_oeis_a319940_R1

-- Step oeis-a319940.R1.H2: hypothesis H2 of reduction oeis-a319940.R1
-- Method: truncate A below n to an integer power series B, giving n * a_n = [x^n] F(B, n).
-- Work in the 2-local subring R2 = {q : ℚ | Nat.Coprime q.den 2}.
-- Since n > 2 is even, every term in [x^n] (exp(-n B) * (1 - n X)^(-n)) / (2 n) lies in R2:
--   - terms with degree >= 1 from (1 - n X)^(-n) gain extra powers of n;
--   - for pure exp(-n B) terms of order d >= 2, Legendre bounds v_2(d!) <= d - 1, and <= d - 2
--     whenever d is not a power of 2, so n^(d-1) / (2 d!) lies in R2 unless v_2(n) = 1 and d = 2^r;
--   - when v_2(n) = 1 (so n >= 6 and ¬ 4 ∣ n) and d = 2^r (r >= 1), Freshman's dream in
--     (ZMod 2)[[X]] gives B^(2^r) ≡ b_1^(2^r) X^(2^r) + b_2^(2^r) X^(2^(r+1)) (mod 2),
--     whose X^n coefficient vanishes since n is not a power of 2.

open PowerSeries Finset

namespace OMA.L_oeis_a319940_R1_H2

/-- The row series exp(-t A) / (1 - t X)^t, matching S_oeis_a319940.IsSol. -/
private noncomputable def F (A : PowerSeries ℚ) (t : ℕ) : PowerSeries ℚ :=
  PowerSeries.subst (PowerSeries.C (-(t : ℚ)) * A) (PowerSeries.exp ℚ) *
    ((1 - PowerSeries.C (t : ℚ) * PowerSeries.X) ^ t)⁻¹

private theorem inv_one_sub (r : ℚ) :
    ((1 : PowerSeries ℚ) - C r * X)⁻¹ = PowerSeries.mk (fun j => r ^ j) := by
  have hP : constantCoeff ((1 : PowerSeries ℚ) - C r * X) ≠ 0 := by simp
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one hP]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp [mul_sub, ← mul_assoc, coeff_succ_mul_X, pow_succ]

private theorem inv_pow_eq (n : ℕ) :
    (((1 : PowerSeries ℚ) - C (n : ℚ) * X) ^ n)⁻¹ =
      (PowerSeries.mk (fun j => (n : ℚ) ^ j)) ^ n := by
  have hP : constantCoeff ((1 : PowerSeries ℚ) - C (n : ℚ) * X) ≠ 0 := by simp
  have hPn : constantCoeff (((1 : PowerSeries ℚ) - C (n : ℚ) * X) ^ n) ≠ 0 := by simp
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one hPn, ← inv_one_sub, ← mul_pow,
    PowerSeries.inv_mul_cancel _ hP, one_pow]

private theorem deriv_F (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (t : ℕ) (ht : 0 < t) :
    derivative ℚ (F A t) =
      F A t * (derivative ℚ (C (-(t : ℚ)) * A) +
        C ((t : ℚ) ^ 2) * ((1 : PowerSeries ℚ) - C (t : ℚ) * X)⁻¹) := by
  have hg : HasSubst (C (-(t : ℚ)) * A) := HasSubst.of_constantCoeff_zero' (by simp [hA0])
  have hP : constantCoeff ((1 : PowerSeries ℚ) - C (t : ℚ) * X) ≠ 0 := by simp
  have hPt : constantCoeff (((1 : PowerSeries ℚ) - C (t : ℚ) * X) ^ t) ≠ 0 := by simp
  have hE : derivative ℚ ((exp ℚ).subst (C (-(t : ℚ)) * A)) =
      (exp ℚ).subst (C (-(t : ℚ)) * A) * derivative ℚ (C (-(t : ℚ)) * A) := by
    rw [derivative_subst hg, derivative_exp]
  have hdP : derivative ℚ ((1 : PowerSeries ℚ) - C (t : ℚ) * X) = - C (t : ℚ) := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, derivative_X, derivative_C]
    simp
  have hQ : (((1 : PowerSeries ℚ) - C (t : ℚ) * X) ^ t)⁻¹ * ((1 : PowerSeries ℚ) - C (t : ℚ) * X) ^ (t - 1)
      = ((1 : PowerSeries ℚ) - C (t : ℚ) * X)⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one hP, mul_assoc, ← pow_succ, Nat.sub_add_cancel ht]
    exact PowerSeries.inv_mul_cancel _ hPt
  have hC2 : (C ((t : ℚ) ^ 2) : PowerSeries ℚ) = C (t : ℚ) * C (t : ℚ) := by
    rw [← map_mul, pow_two]
  have hCt : ((t : ℕ) : PowerSeries ℚ) = C (t : ℚ) := by simp
  unfold F
  rw [Derivation.leibniz, hE, derivative_inv', derivative_pow, hdP, ← hQ, hC2, hCt]
  simp only [smul_eq_mul]
  ring

private theorem coeff_G (A : PowerSeries ℚ) (t j : ℕ) :
    coeff j (derivative ℚ (C (-(t : ℚ)) * A) +
        C ((t : ℚ) ^ 2) * ((1 : PowerSeries ℚ) - C (t : ℚ) * X)⁻¹)
      = (t : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) A * t := by
  rw [inv_one_sub, map_add, coeff_derivative, coeff_C_mul, coeff_C_mul, coeff_mk]
  ring

private theorem deriv_rec (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (t : ℕ) (ht : 0 < t)
    (u : ℕ) :
    (u : ℚ) * coeff u (F A t) =
      ∑ j ∈ range u, ((t : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) A * t) *
        coeff (u - 1 - j) (F A t) := by
  cases u with
  | zero => simp
  | succ v =>
    have h := congrArg (coeff v) (deriv_F A hA0 t ht)
    rw [coeff_derivative, mul_comm (F A t), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simp only [coeff_G] at h
    rw [mul_comm]
    push_cast
    rw [h]

private theorem coeff_zero_F (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (t : ℕ) :
    coeff 0 (F A t) = 1 := by
  have hg : HasSubst (C (-(t : ℚ)) * A) := HasSubst.of_constantCoeff_zero' (by simp [hA0])
  have h1 : constantCoeff ((exp ℚ).subst (C (-(t : ℚ)) * A)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' hg, finsum_eq_single _ 0]
    · simp
    · intro d hd
      simp [hA0, zero_pow hd]
  unfold F
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_inv, map_pow, h1]
  simp

private theorem F_congr (A B : PowerSeries ℚ) (hA0 : constantCoeff A = 0)
    (hB0 : constantCoeff B = 0) (t : ℕ) (ht : 0 < t) :
    ∀ u, (∀ j, j ≤ u → coeff j A = coeff j B) → coeff u (F A t) = coeff u (F B t) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro h
    rcases Nat.eq_zero_or_pos u with hu | hu
    · subst hu
      rw [coeff_zero_F A hA0, coeff_zero_F B hB0]
    · have hA := deriv_rec A hA0 t ht u
      have hB := deriv_rec B hB0 t ht u
      have hsum : ∑ j ∈ range u, ((t : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) A * t)
            * coeff (u - 1 - j) (F A t)
          = ∑ j ∈ range u, ((t : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) B * t)
            * coeff (u - 1 - j) (F B t) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [h (j + 1) (by omega), ih (u - 1 - j) (by omega) (fun i hi => h i (by omega))]
      rw [hsum, ← hB] at hA
      have hu' : (u : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
      exact mul_left_cancel₀ hu' hA

private theorem trunc_rel (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0)
    (hrow : ∀ u : ℕ, 0 < u → coeff u (F A u) = 0) (n : ℕ) (hn : 0 < n)
    (hden : ∀ j, (coeff j A).den = 1) :
    let b : ℕ → ℤ := fun j => if j < n then (coeff j A).num else 0
    let BZ : PowerSeries ℤ := PowerSeries.mk b
    let B : PowerSeries ℚ := BZ.map (Int.castRingHom ℚ)
    constantCoeff B = 0 ∧ (∀ j, coeff j B = (b j : ℚ)) ∧
      (n : ℚ) * coeff n A = coeff n (F B n) := by
  intro b BZ B
  have hB : ∀ j, coeff j B = (b j : ℚ) := by
    intro j
    simp [B, BZ, PowerSeries.coeff_map]
  have hagree : ∀ j, j < n → coeff j B = coeff j A := by
    intro j hj
    rw [hB, show b j = (coeff j A).num by simp [b, hj]]
    exact Rat.coe_int_num_of_den_eq_one (hden j)
  have hB0 : constantCoeff B = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hagree 0 hn, coeff_zero_eq_constantCoeff_apply, hA0]
  have hBn : coeff n B = 0 := by
    rw [hB]
    simp [b]
  refine ⟨hB0, hB, ?_⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hA := deriv_rec A hA0 (n' + 1) hn (n' + 1)
  have hBr := deriv_rec B hB0 (n' + 1) hn (n' + 1)
  rw [hrow (n' + 1) hn, mul_zero, Finset.sum_range_succ] at hA
  rw [Finset.sum_range_succ] at hBr
  have hsum : ∑ j ∈ range n', (((n' + 1 : ℕ) : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) A
          * ((n' + 1 : ℕ) : ℚ)) * coeff (n' + 1 - 1 - j) (F A (n' + 1))
      = ∑ j ∈ range n', (((n' + 1 : ℕ) : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) B
          * ((n' + 1 : ℕ) : ℚ)) * coeff (n' + 1 - 1 - j) (F B (n' + 1)) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [hagree (j + 1) (by omega),
      F_congr A B hA0 hB0 (n' + 1) hn (n' + 1 - 1 - j) (fun i hi => (hagree i (by omega)).symm)]
  rw [hsum, show n' + 1 - 1 - n' = 0 by omega, coeff_zero_F A hA0] at hA
  rw [show n' + 1 - 1 - n' = 0 by omega, coeff_zero_F B hB0, hBn] at hBr
  have hn0 : ((n' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn0
  push_cast at hA hBr ⊢
  linear_combination hA - hBr

/-! ### 2-local integers R2 -/

private def R2 : Subring ℚ where
  carrier := {q | Nat.Coprime q.den 2}
  mul_mem' := fun hx hy =>
    Nat.Coprime.coprime_dvd_left (Rat.mul_den_dvd _ _) (Nat.coprime_mul_iff_left.mpr ⟨hx, hy⟩)
  one_mem' := by show Nat.Coprime (1 : ℚ).den 2; simp
  add_mem' := fun hx hy =>
    Nat.Coprime.coprime_dvd_left (Rat.add_den_dvd _ _) (Nat.coprime_mul_iff_left.mpr ⟨hx, hy⟩)
  zero_mem' := by show Nat.Coprime (0 : ℚ).den 2; simp
  neg_mem' := fun hx => by show Nat.Coprime (-_ : ℚ).den 2; rw [Rat.neg_den]; exact hx

private theorem mem_R2_of_nat_div {a b : ℕ} (hb : b ≠ 0)
    (hv : padicValNat 2 b ≤ padicValNat 2 a) :
    ((a : ℚ) / (b : ℚ)) ∈ R2 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Subring.zero_mem]
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  show Nat.Coprime (((a : ℚ) / (b : ℚ))).den 2
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  intro h2d
  have hval : 0 ≤ padicValRat 2 ((a : ℚ) / (b : ℚ)) := by
    rw [padicValRat.div (Nat.cast_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr hb),
      padicValRat.of_nat, padicValRat.of_nat]
    have hv' : (padicValNat 2 b : ℤ) ≤ (padicValNat 2 a : ℤ) := by exact_mod_cast hv
    linarith
  have hneg : padicValRat 2 ((a : ℚ) / (b : ℚ)) < 0 := by
    rw [padicValRat_def]
    have hden : 1 ≤ padicValNat 2 ((a : ℚ) / (b : ℚ)).den :=
      one_le_padicValNat_of_dvd (Rat.den_nz _) h2d
    have hnum : padicValInt 2 ((a : ℚ) / (b : ℚ)).num = 0 := by
      apply padicValInt.eq_zero_of_not_dvd
      intro hdiv
      have h1 : 2 ∣ ((a : ℚ) / (b : ℚ)).num.natAbs := Int.natCast_dvd.mp hdiv
      have h2 := Nat.dvd_gcd h1 h2d
      rw [show Nat.gcd ((a : ℚ) / (b : ℚ)).num.natAbs ((a : ℚ) / (b : ℚ)).den = 1 from Rat.reduced _]
        at h2
      omega
    rw [hnum, Nat.cast_zero]
    have hden' : (1 : ℤ) ≤ (padicValNat 2 ((a : ℚ) / (b : ℚ)).den : ℤ) := by exact_mod_cast hden
    linarith
  linarith

private theorem even_of_div_two_mem_R2 (m : ℤ) (hm : ((m : ℚ) / 2) ∈ R2) : m % 2 = 0 := by
  set r : ℚ := (m : ℚ) / 2 with hr_def
  have hcop : Nat.Coprime r.den 2 := hm
  have h2r : (2 : ℚ) * r = (m : ℚ) := by
    rw [hr_def]
    ring
  have hq : (2 : ℚ) * (r.num : ℚ) = (m : ℚ) * (r.den : ℚ) := by
    have hmul := Rat.mul_den_eq_num r
    linear_combination (r.den : ℚ) * h2r - (2 : ℚ) * hmul
  have hz : (2 : ℤ) * r.num = m * (r.den : ℤ) := by exact_mod_cast hq
  have hdvd : (2 : ℤ) ∣ m * (r.den : ℤ) := ⟨r.num, hz.symm⟩
  have hcopZ : IsCoprime (2 : ℤ) (r.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    show Nat.gcd (2 : ℤ).natAbs (r.den : ℤ).natAbs = 1
    simpa using hcop.symm
  exact Int.emod_eq_zero_of_dvd (hcopZ.dvd_of_dvd_mul_right hdvd)

/-! ### 2-adic valuation of factorials -/

private theorem two_mul_factorial_eq (m : ℕ) :
    ∃ u : ℕ, ¬ 2 ∣ u ∧ (2 * m).factorial = 2 ^ m * m.factorial * u := by
  induction m with
  | zero => exact ⟨1, by decide, by simp⟩
  | succ m ih =>
    obtain ⟨u, hu, heq⟩ := ih
    refine ⟨u * (2 * m + 1), ?_, ?_⟩
    · intro h
      rcases Nat.prime_two.dvd_mul.mp h with h1 | h2
      · exact hu h1
      · omega
    · rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ, heq, pow_succ, Nat.factorial_succ]
      ring

private theorem padicValNat_two_mul_factorial (m : ℕ) :
    padicValNat 2 (2 * m).factorial = m + padicValNat 2 m.factorial := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u, hu, heq⟩ := two_mul_factorial_eq m
  have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero 2)
  have h2m0 : (2 ^ m * m.factorial) ≠ 0 :=
    mul_ne_zero (pow_ne_zero m (by decide)) (Nat.factorial_ne_zero m)
  rw [heq, padicValNat.mul h2m0 hu0, padicValNat.mul (pow_ne_zero m (by decide)) (Nat.factorial_ne_zero m),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hu, add_zero]

private theorem padicValNat_factorial_le_sub_two {d : ℕ} (hd : 0 < d)
    (hnp : ∀ r : ℕ, d ≠ 2 ^ r) :
    padicValNat 2 d.factorial + 2 ≤ d := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
    · have hm : 0 < m := by omega
      have hnpm : ∀ r : ℕ, m ≠ 2 ^ r := by
        intro r hr
        exact hnp (r + 1) (by rw [hr, pow_succ, mul_comm])
      have hih := ih m (by omega) hm hnpm
      rw [padicValNat_two_mul_factorial m]
      omega
    · have hm : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        exact hnp 0 (by simp [hm0])
      have hodd : ¬ 2 ∣ 2 * m + 1 := by omega
      have hval : padicValNat 2 (2 * m + 1).factorial = padicValNat 2 (2 * m).factorial := by
        rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero _),
          padicValNat.eq_zero_of_not_dvd hodd, zero_add]
      have hlt := padicValNat_factorial_lt_of_ne_zero 2 (show 2 * m ≠ 0 by omega)
      omega

/-! ### Powers of the geometric series and Freshman's dream mod 2 -/

private theorem coeff_geom_pow_mul (n : ℕ) :
    ∀ k u : ℕ, ∃ z : ℤ,
      coeff u ((PowerSeries.mk (fun j => (n : ℚ) ^ j)) ^ k) = (z : ℚ) * (n : ℚ) ^ u := by
  intro k
  induction k with
  | zero =>
    intro u
    rw [pow_zero, coeff_one]
    split_ifs with hu
    · subst hu; exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | succ k ih =>
    intro u
    rw [pow_succ, coeff_mul]
    choose f hf using ih
    refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal u, f p.1, ?_⟩
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro p hp
    have hp' : p.1 + p.2 = u := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [hf p.1, coeff_mk, mul_assoc, ← pow_add, hp']

private theorem coeff_pow_int (BZ : PowerSeries ℤ) (d u : ℕ) :
    coeff u ((BZ.map (Int.castRingHom ℚ)) ^ d) = ((coeff u (BZ ^ d) : ℤ) : ℚ) := by
  rw [← map_pow, PowerSeries.coeff_map]
  rfl

private theorem add_pow_two_pow_zmod2 (u v : PowerSeries (ZMod 2)) :
    ∀ r : ℕ, (u + v) ^ (2 ^ r) = u ^ (2 ^ r) + v ^ (2 ^ r) := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    have hsq : ∀ a b : PowerSeries (ZMod 2), (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
      intro a b
      have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        calc (2 : PowerSeries (ZMod 2)) = C ((1 : ZMod 2) + 1) := by rw [map_add, map_one]; ring
          _ = C 0 := by rw [h11]
          _ = 0 := map_zero _
      linear_combination a * b * h2
    rw [pow_succ, pow_mul, ih, hsq, ← pow_mul, ← pow_mul]

private theorem two_dvd_coeff_pow_two_pow (b : ℕ → ℤ) (n r : ℕ)
    (hn2 : 2 < n) (hn4 : ¬ 4 ∣ n) (hr : 1 ≤ r)
    (hb0 : b 0 = 0) (hbeven : ∀ j : ℕ, 2 < j → 2 ∣ b j) :
    (2 : ℤ) ∣ coeff n ((PowerSeries.mk b) ^ (2 ^ r)) := by
  let BZ : PowerSeries ℤ := PowerSeries.mk b
  let B2 : PowerSeries (ZMod 2) := BZ.map (Int.castRingHom (ZMod 2))
  let q2 : PowerSeries (ZMod 2) :=
    C ((b 1 : ℤ) : ZMod 2) * X + C ((b 2 : ℤ) : ZMod 2) * X ^ 2
  have hB2 : B2 = q2 := by
    ext j
    simp only [B2, BZ, q2, PowerSeries.coeff_map, coeff_mk, map_add, coeff_C_mul, coeff_X,
      coeff_X_pow]
    change ((b j : ℤ) : ZMod 2) = _
    rcases lt_or_ge j 3 with hj3 | hj3
    · interval_cases j
      · simp [hb0]
      · simp
      · simp
    · have h0 : ((b j : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (b j) 2).mpr (hbeven j (by omega))
      rw [h0, if_neg (by omega), if_neg (by omega)]
      simp
  have hpow : B2 ^ (2 ^ r) =
      C (((b 1 : ℤ) : ZMod 2) ^ (2 ^ r)) * X ^ (2 ^ r) +
      C (((b 2 : ℤ) : ZMod 2) ^ (2 ^ r)) * X ^ (2 ^ (r + 1)) := by
    rw [hB2]
    dsimp only [q2]
    rw [add_pow_two_pow_zmod2, mul_pow, mul_pow, ← map_pow, ← map_pow, ← pow_mul,
      show 2 * 2 ^ r = 2 ^ (r + 1) by rw [pow_succ, mul_comm]]
  have hne1 : n ≠ 2 ^ r := by
    intro h
    rcases Nat.eq_or_lt_of_le hr with rfl | hr2
    · omega
    · apply hn4
      rw [h]
      exact (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ pow_dvd_pow 2 (by omega)
  have hne2 : n ≠ 2 ^ (r + 1) := by
    intro h
    apply hn4
    rw [h]
    exact (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ pow_dvd_pow 2 (by omega)
  have hcoeff0 : coeff n (B2 ^ (2 ^ r)) = 0 := by
    rw [hpow, map_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow,
      if_neg hne1, if_neg hne2]
    simp
  have hcast : ((coeff n (BZ ^ (2 ^ r)) : ℤ) : ZMod 2) = 0 := by
    have hmap : ((coeff n (BZ ^ (2 ^ r)) : ℤ) : ZMod 2) = coeff n (B2 ^ (2 ^ r)) := by
      change (Int.castRingHom (ZMod 2)) (coeff n (BZ ^ (2 ^ r))) = coeff n (B2 ^ (2 ^ r))
      rw [← PowerSeries.coeff_map, map_pow]
    exact hmap.trans hcoeff0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hcast

/-! ### 2-local bounds for exp(-n B) -/

private theorem coeff_exp_div_n_mem_R2 (n : ℕ) (hn : 0 < n) (h2n : 2 ∣ n)
    (BZ : PowerSeries ℤ) (hBZ0 : constantCoeff BZ = 0) (u : ℕ) (hu : 0 < u) :
    let B : PowerSeries ℚ := BZ.map (Int.castRingHom ℚ)
    coeff u ((exp ℚ).subst (C (-(n : ℚ)) * B)) / (n : ℚ) ∈ R2 := by
  intro B
  have hB0 : constantCoeff B = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      coeff_zero_eq_constantCoeff_apply, hBZ0, map_zero]
  have hg : HasSubst (C (-(n : ℚ)) * B) := HasSubst.of_constantCoeff_zero' (by simp [hB0])
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsupp : (Function.support fun d => coeff d (exp ℚ) • coeff u ((C (-(n : ℚ)) * B) ^ d))
      ⊆ ↑(range (u + 1)) := by
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply hd
    have hX : (X : PowerSeries ℚ) ^ d ∣ (C (-(n : ℚ)) * B) ^ d :=
      pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp [hB0])) d
    rw [(X_pow_dvd_iff.mp hX) u (by omega), smul_zero]
  rw [coeff_subst' hg, finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_div]
  refine R2.sum_mem ?_
  intro d _
  rw [coeff_exp, mul_pow, ← map_pow, coeff_C_mul, smul_eq_mul]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, one_div]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [coeff_one, if_neg hu.ne', Subring.zero_mem]
  · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have hf0 : ((e + 1).factorial : ℚ) ≠ 0 := by positivity
    have hrew : ((e + 1).factorial : ℚ)⁻¹ * ((-(n : ℚ)) ^ (e + 1) * coeff u (B ^ (e + 1))) / (n : ℚ)
        = (-1) ^ (e + 1) * (((n ^ e : ℕ) : ℚ) / (((e + 1).factorial : ℕ) : ℚ)) *
            ((coeff u (BZ ^ (e + 1)) : ℤ) : ℚ) := by
      rw [coeff_pow_int]
      push_cast
      field_simp
      ring
    rw [hrew]
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hv : padicValNat 2 (e + 1).factorial ≤ padicValNat 2 (n ^ e) := by
      rw [padicValNat.pow n e]
      have h1 : 1 ≤ padicValNat 2 n := one_le_padicValNat_of_dvd hn.ne' h2n
      have h2 := padicValNat_factorial_lt_of_ne_zero 2 (show e + 1 ≠ 0 by omega)
      have h3 : e ≤ e * padicValNat 2 n := Nat.le_mul_of_pos_right e h1
      omega
    have hL := mem_R2_of_nat_div (Nat.factorial_ne_zero (e + 1)) hv
    exact R2.mul_mem (R2.mul_mem (R2.pow_mem (R2.neg_mem R2.one_mem) _) hL) (intCast_mem R2 _)

private theorem coeff_exp_mem_R2 (n : ℕ) (hn : 0 < n) (h2n : 2 ∣ n)
    (BZ : PowerSeries ℤ) (hBZ0 : constantCoeff BZ = 0) (u : ℕ) :
    let B : PowerSeries ℚ := BZ.map (Int.castRingHom ℚ)
    coeff u ((exp ℚ).subst (C (-(n : ℚ)) * B)) ∈ R2 := by
  intro B
  have hB0 : constantCoeff B = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      coeff_zero_eq_constantCoeff_apply, hBZ0, map_zero]
  have hg : HasSubst (C (-(n : ℚ)) * B) := HasSubst.of_constantCoeff_zero' (by simp [hB0])
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · have h1 : coeff 0 ((exp ℚ).subst (C (-(n : ℚ)) * B)) = 1 := by
      rw [coeff_subst' hg, finsum_eq_single _ 0]
      · simp
      · intro d hd; simp [hB0, zero_pow hd]
    rw [h1]
    exact R2.one_mem
  · have hdiv := coeff_exp_div_n_mem_R2 n hn h2n BZ hBZ0 u hu
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hmul := R2.mul_mem (natCast_mem R2 n) hdiv
    have heq : (n : ℚ) * (coeff u ((exp ℚ).subst (C (-(n : ℚ)) * B)) / (n : ℚ)) =
        coeff u ((exp ℚ).subst (C (-(n : ℚ)) * B)) := by field_simp
    rwa [heq] at hmul

private theorem coeff_exp_n_div_two_n_mem_R2 (b : ℕ → ℤ) (n : ℕ)
    (hn2 : 2 < n) (h2n : 2 ∣ n) (hb0 : b 0 = 0) (hbn : b n = 0)
    (hbeven : ∀ j : ℕ, 2 < j → 2 ∣ b j) :
    let BZ : PowerSeries ℤ := PowerSeries.mk b
    let B : PowerSeries ℚ := BZ.map (Int.castRingHom ℚ)
    coeff n ((exp ℚ).subst (C (-(n : ℚ)) * B)) / (2 * (n : ℚ)) ∈ R2 := by
  intro BZ B
  have hBZ0 : constantCoeff BZ = 0 := by simp [BZ, hb0]
  have hB0 : constantCoeff B = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      coeff_zero_eq_constantCoeff_apply, hBZ0, map_zero]
  have hg : HasSubst (C (-(n : ℚ)) * B) := HasSubst.of_constantCoeff_zero' (by simp [hB0])
  have hn : 0 < n := by omega
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsupp : (Function.support fun d => coeff d (exp ℚ) • coeff n ((C (-(n : ℚ)) * B) ^ d))
      ⊆ ↑(range (n + 1)) := by
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply hd
    have hX : (X : PowerSeries ℚ) ^ d ∣ (C (-(n : ℚ)) * B) ^ d :=
      pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp [hB0])) d
    rw [(X_pow_dvd_iff.mp hX) n (by omega), smul_zero]
  rw [coeff_subst' hg, finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_div]
  refine R2.sum_mem ?_
  intro d _
  rw [coeff_exp, mul_pow, ← map_pow, coeff_C_mul, smul_eq_mul]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, one_div]
  rcases lt_or_ge d 2 with hd2 | hd2
  · interval_cases d
    · simp [coeff_one, if_neg hn.ne', Subring.zero_mem]
    · have hB1 : coeff n (B ^ 1) = 0 := by
        rw [pow_one]
        simp [B, BZ, PowerSeries.coeff_map, hbn]
      rw [hB1, mul_zero, mul_zero, zero_div]
      exact R2.zero_mem
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hf0 : (d.factorial : ℚ) ≠ 0 := by positivity
    have hrew1 : (d.factorial : ℚ)⁻¹ * ((-(n : ℚ)) ^ d * coeff n (B ^ d)) / (2 * (n : ℚ))
        = (-1) ^ d * (((n ^ (d - 1) : ℕ) : ℚ) / (((2 * d.factorial : ℕ) : ℚ))) *
            ((coeff n (BZ ^ d) : ℤ) : ℚ) := by
      rw [coeff_pow_int]
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
    by_cases h4n : 4 ∣ n
    · rw [hrew1]
      have hv2n : 2 ≤ padicValNat 2 n := by
        have h4 : 2 ^ 2 ∣ n := by simpa using h4n
        exact (padicValNat_dvd_iff_le hn.ne').mp h4
      have hv : padicValNat 2 (2 * d.factorial) ≤ padicValNat 2 (n ^ (d - 1)) := by
        rw [padicValNat.mul (by decide) (Nat.factorial_ne_zero d), padicValNat_self,
          padicValNat.pow n (d - 1)]
        have hlt := padicValNat_factorial_lt_of_ne_zero 2 (by omega : d ≠ 0)
        have hmul : 2 * (d - 1) ≤ (d - 1) * padicValNat 2 n := by
          rw [mul_comm]; exact Nat.mul_le_mul_left (d - 1) hv2n
        omega
      have hL := mem_R2_of_nat_div (mul_ne_zero (by decide) (Nat.factorial_ne_zero d)) hv
      exact R2.mul_mem (R2.mul_mem (R2.pow_mem (R2.neg_mem R2.one_mem) _) hL) (intCast_mem R2 _)
    · by_cases hpow : ∃ r : ℕ, d = 2 ^ r
      · obtain ⟨r, rfl⟩ := hpow
        have hr : 1 ≤ r := by
          by_contra hr0
          have hr' : r = 0 := by omega
          subst hr'
          norm_num at hd2
        obtain ⟨k, hk⟩ := two_dvd_coeff_pow_two_pow b n r hn2 h4n hr hb0 hbeven
        have hrew2 : (((2 ^ r).factorial : ℚ)⁻¹ *
              ((-(n : ℚ)) ^ (2 ^ r) * coeff n (B ^ (2 ^ r)))) / (2 * (n : ℚ))
            = (-1) ^ (2 ^ r) * (((n ^ (2 ^ r - 1) : ℕ) : ℚ) / (((2 ^ r).factorial : ℕ) : ℚ)) *
                (k : ℚ) := by
          rw [coeff_pow_int, hk]
          obtain ⟨e, he⟩ : ∃ e, 2 ^ r = e + 1 := ⟨2 ^ r - 1, by omega⟩
          rw [he, Nat.add_sub_cancel]
          push_cast
          field_simp
          ring
        rw [hrew2]
        have hv : padicValNat 2 (2 ^ r).factorial ≤ padicValNat 2 (n ^ (2 ^ r - 1)) := by
          rw [padicValNat.pow n (2 ^ r - 1)]
          have h1 : 1 ≤ padicValNat 2 n := one_le_padicValNat_of_dvd hn.ne' h2n
          have hlt := padicValNat_factorial_lt_of_ne_zero 2 (by omega : 2 ^ r ≠ 0)
          have hmul : 2 ^ r - 1 ≤ (2 ^ r - 1) * padicValNat 2 n := Nat.le_mul_of_pos_right _ h1
          omega
        have hL := mem_R2_of_nat_div (Nat.factorial_ne_zero (2 ^ r)) hv
        exact R2.mul_mem (R2.mul_mem (R2.pow_mem (R2.neg_mem R2.one_mem) _) hL) (intCast_mem R2 _)
      · rw [hrew1]
        have hnp : ∀ r : ℕ, d ≠ 2 ^ r := fun r hr => hpow ⟨r, hr⟩
        have hleg := padicValNat_factorial_le_sub_two (by omega : 0 < d) hnp
        have hv : padicValNat 2 (2 * d.factorial) ≤ padicValNat 2 (n ^ (d - 1)) := by
          rw [padicValNat.mul (by decide) (Nat.factorial_ne_zero d), padicValNat_self,
            padicValNat.pow n (d - 1)]
          have h1 : 1 ≤ padicValNat 2 n := one_le_padicValNat_of_dvd hn.ne' h2n
          have hmul : d - 1 ≤ (d - 1) * padicValNat 2 n := Nat.le_mul_of_pos_right _ h1
          omega
        have hL := mem_R2_of_nat_div (mul_ne_zero (by decide) (Nat.factorial_ne_zero d)) hv
        exact R2.mul_mem (R2.mul_mem (R2.pow_mem (R2.neg_mem R2.one_mem) _) hL) (intCast_mem R2 _)

/-! ### Main theorem for H2 -/

private theorem H2_holds : OMA.R_oeis_a319940_R1.H2 := by
  intro A hA hden n hn2 heven hprev
  obtain ⟨hA0, hrows⟩ := hA
  have hrow : ∀ u : ℕ, 0 < u → coeff u (F A u) = 0 := fun u hu => hrows u hu
  have hn : 0 < n := by omega
  have h2n : 2 ∣ n := even_iff_two_dvd.mp heven
  obtain ⟨m, hm⟩ := h2n
  let b : ℕ → ℤ := fun j => if j < n then (coeff j A).num else 0
  let BZ : PowerSeries ℤ := PowerSeries.mk b
  let B : PowerSeries ℚ := BZ.map (Int.castRingHom ℚ)
  obtain ⟨hB0, hB, hrel⟩ := trunc_rel A hA0 hrow n hn hden
  have hb0 : b 0 = 0 := by
    have hc0 : coeff 0 A = 0 := by rw [coeff_zero_eq_constantCoeff_apply, hA0]
    simp [b, hn, hc0]
  have hbn : b n = 0 := by simp [b]
  have hBZ0 : constantCoeff BZ = 0 := by simp [BZ, hb0]
  have hbeven : ∀ j : ℕ, 2 < j → 2 ∣ b j := by
    intro j hj
    dsimp only [b]
    split_ifs with hjn
    · exact Int.dvd_of_emod_eq_zero (hprev j hj hjn)
    · exact dvd_zero 2
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have han : (((coeff n A).num : ℤ) : ℚ) / 2 = coeff n (F B n) / (2 * (n : ℚ)) := by
    have hcn : (((coeff n A).num : ℤ) : ℚ) = coeff n A := Rat.coe_int_num_of_den_eq_one (hden n)
    rw [hcn, ← hrel]
    field_simp
  apply even_of_div_two_mem_R2 (coeff n A).num
  rw [han]
  unfold F
  rw [inv_pow_eq, coeff_mul, Finset.sum_div]
  refine R2.sum_mem ?_
  intro p hp
  have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  set E : PowerSeries ℚ := (exp ℚ).subst (C (-(n : ℚ)) * B)
  set W : PowerSeries ℚ := (PowerSeries.mk (fun j => (n : ℚ) ^ j)) ^ n
  rcases lt_or_ge p.2 2 with hp2 | hp2
  · interval_cases h2val : p.2
    · have hp1 : p.1 = n := by omega
      have hW0 : coeff 0 W = 1 := by
        rw [coeff_zero_eq_constantCoeff_apply]
        simp [W]
      rw [hp1, hW0, mul_one]
      exact coeff_exp_n_div_two_n_mem_R2 b n hn2 ⟨m, hm⟩ hb0 hbn hbeven
    · have hp1 : 0 < p.1 := by omega
      obtain ⟨z, hz⟩ := coeff_geom_pow_mul n n 1
      have hW1 : coeff 1 W = (z : ℚ) * (n : ℚ) := by simpa [W] using hz
      have hrew : coeff p.1 E * coeff 1 W / (2 * (n : ℚ)) =
          (coeff p.1 E / (n : ℚ)) * ((z : ℚ) * (m : ℚ)) := by
        rw [hW1, hm]
        push_cast
        field_simp
      rw [hrew]
      exact R2.mul_mem (coeff_exp_div_n_mem_R2 n hn ⟨m, hm⟩ BZ hBZ0 p.1 hp1)
        (R2.mul_mem (intCast_mem R2 z) (natCast_mem R2 m))
  · obtain ⟨z, hz⟩ := coeff_geom_pow_mul n n p.2
    have hW : coeff p.2 W = (z : ℚ) * (n : ℚ) ^ p.2 := hz
    obtain ⟨k, hk⟩ : ∃ k, p.2 = k + 2 := ⟨p.2 - 2, by omega⟩
    have hrew : coeff p.1 E * coeff p.2 W / (2 * (n : ℚ)) =
        coeff p.1 E * ((z : ℚ) * (m : ℚ) * (n : ℚ) ^ k) := by
      rw [div_eq_iff (by positivity : 2 * (n : ℚ) ≠ 0), hW, hk, pow_add, hm]
      push_cast
      ring
    rw [hrew]
    exact R2.mul_mem (coeff_exp_mem_R2 n hn ⟨m, hm⟩ BZ hBZ0 p.1)
      (R2.mul_mem (R2.mul_mem (intCast_mem R2 z) (natCast_mem R2 m))
        (R2.pow_mem (natCast_mem R2 n) _))

end OMA.L_oeis_a319940_R1_H2

theorem OMA.solution : OMA.R_oeis_a319940_R1.H2 :=
  OMA.L_oeis_a319940_R1_H2.H2_holds
