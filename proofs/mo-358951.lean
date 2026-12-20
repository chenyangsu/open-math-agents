import OMAStatements.S_mo_358951

open scoped Real Nat Topology BigOperators
open Filter MeasureTheory Set Real

namespace Mo358951

open OMA.S_mo_358951

/-! ### Section 1: Algebraic identities and differential equation for Jacobi polynomials -/

lemma realBinom_zero (a : ℝ) : realBinom a 0 = 1 := by
  simp [realBinom]

lemma prod_range_succ_shift (a : ℝ) (m : ℕ) :
    ∏ j ∈ Finset.range (m + 1), (a + 1 - (j : ℝ)) =
      (a + 1) * ∏ j ∈ Finset.range m, (a - (j : ℝ)) := by
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

lemma realBinom_succ (a : ℝ) (m : ℕ) :
    realBinom a (m + 1) = realBinom a m * (a - (m : ℝ)) / ((m : ℝ) + 1) := by
  simp only [realBinom, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp

lemma mul_realBinom_succ (a : ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * realBinom a (m + 1) = (a - (m : ℝ)) * realBinom a m := by
  rw [realBinom_succ]
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp

lemma realBinom_succ_left (a : ℝ) (m : ℕ) :
    realBinom (a + 1) (m + 1) = realBinom a (m + 1) + realBinom a m := by
  unfold realBinom
  rw [prod_range_succ_shift, Finset.prod_range_succ]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp
  ring

lemma mul_realBinom_sub_one (a : ℝ) (m : ℕ) :
    (a + 1) * realBinom a m = (a + 1 - (m : ℝ)) * realBinom (a + 1) m := by
  cases m with
  | zero => simp [realBinom]
  | succ m =>
    unfold realBinom
    rw [prod_range_succ_shift, Finset.prod_range_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    have hf : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    ring

lemma realBinom_eq_gamma {α : ℝ} (hα : -1 < α) (n : ℕ) :
    realBinom ((n : ℝ) + α) n = Real.Gamma ((n : ℝ) + α + 1) / ((n.factorial : ℝ) * Real.Gamma (α + 1)) := by
  induction n with
  | zero =>
    have hpos : 0 < α + 1 := by linarith
    have hne : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
    simp [realBinom, hne]
  | succ n ih =>
    have h1 : (n + 1 : ℕ) + α = ((n : ℝ) + α) + 1 := by push_cast; ring
    rw [h1, realBinom_succ_left]
    -- simpler: use mul_realBinom_sub_one directly on realBinom ((n + α) + 1) (n + 1)
    have hstep : realBinom ((n : ℝ) + α + 1) (n + 1) =
        ((n : ℝ) + α + 1) / ((n : ℝ) + 1) * realBinom ((n : ℝ) + α) n := by
      simp only [realBinom, prod_range_succ_shift, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp
    rw [← realBinom_succ_left, hstep, ih]
    have hpos : 0 < (n : ℝ) + α + 1 := by linarith
    have hgam : Real.Gamma ((n : ℝ) + α + 1 + 1) = ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + α + 1) :=
      Real.Gamma_add_one hpos.ne'
    rw [hgam]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hg : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp

lemma jacobiP_eq_uv (n : ℕ) (α β x : ℝ) :
    jacobiP n α β x = ∑ k ∈ Finset.range (n + 1),
      realBinom ((n : ℝ) + α) (n - k) * realBinom ((n : ℝ) + β) k *
        ((x - 1) / 2) ^ k * ((x + 1) / 2) ^ (n - k) := by
  unfold jacobiP
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [div_pow, div_pow]
  have hpow : (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [inv_pow]
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp [h2]
  rw [← hpow]; ring

lemma jacobiP_at_one (n : ℕ) (α β : ℝ) :
    jacobiP n α β 1 = realBinom ((n : ℝ) + α) n := by
  rw [jacobiP_eq_uv, Finset.sum_range_succ']
  have hzero : ∑ k ∈ Finset.range n,
      realBinom ((n : ℝ) + α) (n - (k + 1)) * realBinom ((n : ℝ) + β) (k + 1) *
        (((1 : ℝ) - 1) / 2) ^ (k + 1) * (((1 : ℝ) + 1) / 2) ^ (n - (k + 1)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    simp
  rw [hzero, zero_add]
  simp [realBinom_zero]

lemma jacobiP_symm (n : ℕ) (α β x : ℝ) :
    jacobiP n α β (-x) = (-1 : ℝ) ^ n * jacobiP n β α x := by
  rw [jacobiP_eq_uv, jacobiP_eq_uv, Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  have hsub2 : n - (n - k) = k := Nat.sub_sub_self hle
  rw [hsub, hsub2]
  have hu : (-x - 1) / 2 = -((x + 1) / 2) := by ring
  have hv : (-x + 1) / 2 = -((x - 1) / 2) := by ring
  rw [hu, hv, neg_eq_neg_one_mul ((x + 1) / 2), neg_eq_neg_one_mul ((x - 1) / 2),
    mul_pow, mul_pow]
  have hneg : (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k = (-1 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  calc
    realBinom ((n : ℝ) + α) k * realBinom ((n : ℝ) + β) (n - k) *
        ((-1 : ℝ) ^ (n - k) * ((x + 1) / 2) ^ (n - k)) * ((-1 : ℝ) ^ k * ((x - 1) / 2) ^ k)
      = ((-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k) *
          (realBinom ((n : ℝ) + β) (n - k) * realBinom ((n : ℝ) + α) k *
            ((x - 1) / 2) ^ k * ((x + 1) / 2) ^ (n - k)) := by ring
    _ = (-1 : ℝ) ^ n * (realBinom ((n : ℝ) + β) (n - k) * realBinom ((n : ℝ) + α) k *
          ((x - 1) / 2) ^ k * ((x + 1) / 2) ^ (n - k)) := by rw [hneg]

lemma jacobiP_cos_pi_sub (n : ℕ) (α β θ : ℝ) :
    jacobiP n α β (Real.cos (Real.pi - θ)) = (-1 : ℝ) ^ n * jacobiP n β α (Real.cos θ) := by
  rw [Real.cos_pi_sub, jacobiP_symm]

/-- Exact downward α-shift identity for Jacobi polynomials, valid for all real α, β, x. -/
lemma jacobiP_shift_alpha (n : ℕ) (α β x : ℝ) :
    (((n + 1 : ℕ) : ℝ) + α) * jacobiP (n + 1) (α - 1) β x =
      α * jacobiP (n + 1) α (β - 1) x -
        (((n + 1 : ℕ) : ℝ) + α + β) * ((1 - x) / 2) * jacobiP n (α + 1) β x := by
  rw [jacobiP_eq_uv, jacobiP_eq_uv, jacobiP_eq_uv]
  set u := (x - 1) / 2
  set v := (x + 1) / 2
  have h1x : (1 - x) / 2 = -u := by simp only [u]; ring
  rw [h1x]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ (n + 1)]
  -- Match the k = 0 term and the k + 1 terms separately
  have hk0 : (((n + 1 : ℕ) : ℝ) + α) *
      (realBinom (((n + 1 : ℕ) : ℝ) + (α - 1)) (n + 1 - 0) * realBinom (((n + 1 : ℕ) : ℝ) + β) 0 *
        u ^ 0 * v ^ (n + 1 - 0)) =
      α * (realBinom (((n + 1 : ℕ) : ℝ) + α) (n + 1 - 0) * realBinom (((n + 1 : ℕ) : ℝ) + (β - 1)) 0 *
        u ^ 0 * v ^ (n + 1 - 0)) := by
    simp only [Nat.sub_zero, realBinom_zero, pow_zero, mul_one]
    have hmul := mul_realBinom_sub_one (((n + 1 : ℕ) : ℝ) + (α - 1)) (n + 1)
    have h1 : ((n + 1 : ℕ) : ℝ) + (α - 1) + 1 = ((n + 1 : ℕ) : ℝ) + α := by ring
    have h2 : ((n + 1 : ℕ) : ℝ) + α - ((n + 1 : ℕ) : ℝ) = α := by ring
    rw [h1, h2] at hmul
    calc
      (((n + 1 : ℕ) : ℝ) + α) * (realBinom (((n + 1 : ℕ) : ℝ) + (α - 1)) (n + 1) * v ^ (n + 1))
        = ((((n + 1 : ℕ) : ℝ) + α) * realBinom (((n + 1 : ℕ) : ℝ) + (α - 1)) (n + 1)) * v ^ (n + 1) := by ring
      _ = (α * realBinom (((n + 1 : ℕ) : ℝ) + α) (n + 1)) * v ^ (n + 1) := by rw [hmul]
      _ = α * (realBinom (((n + 1 : ℕ) : ℝ) + α) (n + 1) * v ^ (n + 1)) := by ring
  have hsum : ∑ k ∈ Finset.range (n + 1),
      (((n + 1 : ℕ) : ℝ) + α) *
        (realBinom (((n + 1 : ℕ) : ℝ) + (α - 1)) (n + 1 - (k + 1)) *
          realBinom (((n + 1 : ℕ) : ℝ) + β) (k + 1) * u ^ (k + 1) * v ^ (n + 1 - (k + 1))) =
      ∑ k ∈ Finset.range (n + 1),
        (α * (realBinom (((n + 1 : ℕ) : ℝ) + α) (n + 1 - (k + 1)) *
          realBinom (((n + 1 : ℕ) : ℝ) + (β - 1)) (k + 1) * u ^ (k + 1) * v ^ (n + 1 - (k + 1))) -
        (((n + 1 : ℕ) : ℝ) + α + β) * (-u) *
          (realBinom ((n : ℝ) + (α + 1)) (n - k) * realBinom ((n : ℝ) + β) k * u ^ k * v ^ (n - k))) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
    rw [hsub]
    have ha1 : ((n : ℝ) + (α + 1)) = ((n + 1 : ℕ) : ℝ) + α := by push_cast; ring
    have ha2 : ((n + 1 : ℕ) : ℝ) + (α - 1) + 1 = ((n + 1 : ℕ) : ℝ) + α := by ring
    have hb1 : ((n + 1 : ℕ) : ℝ) + (β - 1) = (n : ℝ) + β := by push_cast; ring
    have hb2 : ((n + 1 : ℕ) : ℝ) + β = ((n : ℝ) + β) + 1 := by push_cast; ring
    rw [ha1, hb1, hb2]
    have hA := mul_realBinom_sub_one (((n + 1 : ℕ) : ℝ) + (α - 1)) (n - k)
    rw [ha2] at hA
    have hA_coef : ((n + 1 : ℕ) : ℝ) + α - ((n - k : ℕ) : ℝ) = (k : ℝ) + 1 + α := by
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [hA_coef] at hA
    have hB := realBinom_succ_left ((n : ℝ) + β) k
    have hC := mul_realBinom_succ ((n : ℝ) + β) k
    have hpow : u ^ (k + 1) = u * u ^ k := by rw [pow_succ']
    rw [hpow]
    calc
      (((n + 1 : ℕ) : ℝ) + α) * (realBinom (((n + 1 : ℕ) : ℝ) + (α - 1)) (n - k) *
          realBinom (((n : ℝ) + β) + 1) (k + 1) * (u * u ^ k) * v ^ (n - k))
        = ((((n + 1 : ℕ) : ℝ) + α) * realBinom (((n + 1 : ℕ) : ℝ) + (α - 1)) (n - k)) *
            realBinom (((n : ℝ) + β) + 1) (k + 1) * (u * u ^ k) * v ^ (n - k) := by ring
      _ = (((k : ℝ) + 1 + α) * realBinom (((n + 1 : ℕ) : ℝ) + α) (n - k)) *
            (realBinom ((n : ℝ) + β) (k + 1) + realBinom ((n : ℝ) + β) k) * (u * u ^ k) * v ^ (n - k) := by
          rw [hA, hB]
      _ = realBinom (((n + 1 : ℕ) : ℝ) + α) (n - k) *
            ((((k : ℝ) + 1) * realBinom ((n : ℝ) + β) (k + 1)) +
              α * realBinom ((n : ℝ) + β) (k + 1) + ((k : ℝ) + 1 + α) * realBinom ((n : ℝ) + β) k) *
            (u * u ^ k) * v ^ (n - k) := by ring
      _ = realBinom (((n + 1 : ℕ) : ℝ) + α) (n - k) *
            ((((n : ℝ) + β - (k : ℝ)) * realBinom ((n : ℝ) + β) k) +
              α * realBinom ((n : ℝ) + β) (k + 1) + ((k : ℝ) + 1 + α) * realBinom ((n : ℝ) + β) k) *
            (u * u ^ k) * v ^ (n - k) := by rw [hC]
      _ = α * (realBinom (((n + 1 : ℕ) : ℝ) + α) (n - k) *
            realBinom ((n : ℝ) + β) (k + 1) * (u * u ^ k) * v ^ (n - k)) -
          (((n + 1 : ℕ) : ℝ) + α + β) * (-u) *
            (realBinom (((n + 1 : ℕ) : ℝ) + α) (n - k) * realBinom ((n : ℝ) + β) k *
              u ^ k * v ^ (n - k)) := by
          push_cast; ring
  rw [Finset.sum_sub_distrib] at hsum
  linarith

/-! ### Section 1b: Jacobi differential equation and transformed ODE -/

/-- Term T_k(x) = ((x - 1)/2)^k ((x + 1)/2)^(n - k) and its derivatives. -/
private noncomputable def jacTerm (n k : ℕ) (x : ℝ) : ℝ :=
  ((x - 1) / 2) ^ k * ((x + 1) / 2) ^ (n - k)

private noncomputable def jacTermD1 (n k : ℕ) (x : ℝ) : ℝ :=
  (k : ℝ) / 2 * ((x - 1) / 2) ^ (k - 1) * ((x + 1) / 2) ^ (n - k) +
    ((n - k : ℕ) : ℝ) / 2 * ((x - 1) / 2) ^ k * ((x + 1) / 2) ^ (n - k - 1)

private noncomputable def jacTermD2 (n k : ℕ) (x : ℝ) : ℝ :=
  (k : ℝ) * ((k - 1 : ℕ) : ℝ) / 4 * ((x - 1) / 2) ^ (k - 2) * ((x + 1) / 2) ^ (n - k) +
    (k : ℝ) * ((n - k : ℕ) : ℝ) / 2 * ((x - 1) / 2) ^ (k - 1) * ((x + 1) / 2) ^ (n - k - 1) +
    ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) / 4 * ((x - 1) / 2) ^ k * ((x + 1) / 2) ^ (n - k - 2)

private lemma hasDerivAt_lin_pow (c : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((t + c) / 2) ^ m)
      ((m : ℝ) / 2 * ((x + c) / 2) ^ (m - 1)) x := by
  have h1 : HasDerivAt (fun t : ℝ => (t + c) / 2) (1 / 2) x := by
    simpa using ((hasDerivAt_id x).add_const c).div_const (2 : ℝ)
  refine (h1.pow m).congr_deriv ?_
  ring

private lemma hasDerivAt_jacTerm (n k : ℕ) (x : ℝ) :
    HasDerivAt (jacTerm n k) (jacTermD1 n k x) x := by
  have hu : HasDerivAt (fun t : ℝ => ((t - 1) / 2) ^ k)
      ((k : ℝ) / 2 * ((x - 1) / 2) ^ (k - 1)) x := by
    simpa [sub_eq_add_neg] using hasDerivAt_lin_pow (-1) k x
  have hv : HasDerivAt (fun t : ℝ => ((t + 1) / 2) ^ (n - k))
      (((n - k : ℕ) : ℝ) / 2 * ((x + 1) / 2) ^ (n - k - 1)) x :=
    hasDerivAt_lin_pow 1 (n - k) x
  refine (hu.mul hv).congr_deriv ?_
  unfold jacTermD1
  ring

private lemma hasDerivAt_jacTermD1 (n k : ℕ) (x : ℝ) :
    HasDerivAt (jacTermD1 n k) (jacTermD2 n k x) x := by
  have hu1 : HasDerivAt (fun t : ℝ => ((t - 1) / 2) ^ (k - 1))
      (((k - 1 : ℕ) : ℝ) / 2 * ((x - 1) / 2) ^ (k - 2)) x := by
    simpa [sub_eq_add_neg, Nat.sub_sub] using hasDerivAt_lin_pow (-1) (k - 1) x
  have hv0 : HasDerivAt (fun t : ℝ => ((t + 1) / 2) ^ (n - k))
      (((n - k : ℕ) : ℝ) / 2 * ((x + 1) / 2) ^ (n - k - 1)) x :=
    hasDerivAt_lin_pow 1 (n - k) x
  have hu0 : HasDerivAt (fun t : ℝ => ((t - 1) / 2) ^ k)
      ((k : ℝ) / 2 * ((x - 1) / 2) ^ (k - 1)) x := by
    simpa [sub_eq_add_neg] using hasDerivAt_lin_pow (-1) k x
  have hv1 : HasDerivAt (fun t : ℝ => ((t + 1) / 2) ^ (n - k - 1))
      (((n - k - 1 : ℕ) : ℝ) / 2 * ((x + 1) / 2) ^ (n - k - 2)) x := by
    simpa [Nat.sub_sub] using hasDerivAt_lin_pow 1 (n - k - 1) x
  have hA := (hu1.const_mul ((k : ℝ) / 2)).mul hv0
  have hB := (hu0.const_mul (((n - k : ℕ) : ℝ) / 2)).mul hv1
  refine (hA.add hB).congr_deriv ?_
  unfold jacTermD2
  ring

private lemma jacTerm_ode_apply (n k : ℕ) (hk : k ≤ n) (α β x : ℝ) :
    (1 - x ^ 2) * jacTermD2 n k x + (β - α - (α + β + 2) * x) * jacTermD1 n k x +
      (n : ℝ) * ((n : ℝ) + α + β + 1) * jacTerm n k x =
    ((k : ℝ) * ((k : ℝ) + α) + ((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) + β)) * jacTerm n k x -
      (k : ℝ) * ((k : ℝ) + α) * jacTerm n (k - 1) x -
      ((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) + β) * jacTerm n (k + 1) x := by
  set u := (x - 1) / 2
  set v := (x + 1) / 2
  have h1x2 : 1 - x ^ 2 = -4 * u * v := by simp only [u, v]; ring
  have hlin : β - α - (α + β + 2) * x = -2 * (α + 1) * v - 2 * (β + 1) * u := by
    simp only [u, v]; ring
  -- Useful power absorption lemmas
  have hu2 : ∀ (m : ℕ), (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (u * u ^ (m - 2)) =
      (m : ℝ) * ((m : ℝ) - 1) * u ^ (m - 1) := by
    intro m
    match m with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega, pow_succ']
      push_cast; ring
  have hu1 : ∀ (m : ℕ), (m : ℝ) * (u * u ^ (m - 1)) = (m : ℝ) * u ^ m := by
    intro m
    cases m with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel, pow_succ']
  have hv2 : ∀ (m : ℕ), (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (v * v ^ (m - 2)) =
      (m : ℝ) * ((m : ℝ) - 1) * v ^ (m - 1) := by
    intro m
    match m with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega, pow_succ']
      push_cast; ring
  have hv1 : ∀ (m : ℕ), (m : ℝ) * (v * v ^ (m - 1)) = (m : ℝ) * v ^ m := by
    intro m
    cases m with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel, pow_succ']
  have hv_km1 : (k : ℝ) * (v * v ^ (n - k)) = (k : ℝ) * v ^ (n - (k - 1)) := by
    cases k with
    | zero => simp
    | succ k =>
      have : n - k = (n - (k + 1)) + 1 := by omega
      rw [Nat.add_sub_cancel, this, pow_succ']
  have hu_kp1 : ((n - k : ℕ) : ℝ) * (u * u ^ k) = ((n - k : ℕ) : ℝ) * u ^ (k + 1) := by
    rw [pow_succ']
  have hv_kp1 : n - (k + 1) = n - k - 1 := by omega
  have hcast_n : (n : ℝ) = (k : ℝ) + ((n - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk]; ring
  simp only [jacTerm, jacTermD1, jacTermD2]
  change (1 - x ^ 2) *
      ((k : ℝ) * ((k - 1 : ℕ) : ℝ) / 4 * u ^ (k - 2) * v ^ (n - k) +
        (k : ℝ) * ((n - k : ℕ) : ℝ) / 2 * u ^ (k - 1) * v ^ (n - k - 1) +
        ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) / 4 * u ^ k * v ^ (n - k - 2)) +
      (β - α - (α + β + 2) * x) *
        ((k : ℝ) / 2 * u ^ (k - 1) * v ^ (n - k) +
          ((n - k : ℕ) : ℝ) / 2 * u ^ k * v ^ (n - k - 1)) +
      (n : ℝ) * ((n : ℝ) + α + β + 1) * (u ^ k * v ^ (n - k)) =
    ((k : ℝ) * ((k : ℝ) + α) + ((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) + β)) * (u ^ k * v ^ (n - k)) -
      (k : ℝ) * ((k : ℝ) + α) * (u ^ (k - 1) * v ^ (n - (k - 1))) -
      ((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) + β) * (u ^ (k + 1) * v ^ (n - (k + 1)))
  rw [h1x2, hlin, hv_kp1]
  have t1 : (-4 * u * v) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) / 4 * u ^ (k - 2) * v ^ (n - k)) =
      -((k : ℝ) * ((k : ℝ) - 1)) * (u ^ (k - 1) * v ^ (n - (k - 1))) := by
    have h1 := hu2 k
    have h2 := hv_km1
    calc
      (-4 * u * v) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) / 4 * u ^ (k - 2) * v ^ (n - k))
        = -(((k : ℝ) * ((k - 1 : ℕ) : ℝ) * (u * u ^ (k - 2))) * (v * v ^ (n - k))) := by ring
      _ = -(((k : ℝ) * ((k : ℝ) - 1) * u ^ (k - 1)) * (v * v ^ (n - k))) := by rw [h1]
      _ = -(((k : ℝ) - 1) * u ^ (k - 1) * ((k : ℝ) * (v * v ^ (n - k)))) := by ring
      _ = -(((k : ℝ) - 1) * u ^ (k - 1) * ((k : ℝ) * v ^ (n - (k - 1)))) := by rw [h2]
      _ = -((k : ℝ) * ((k : ℝ) - 1)) * (u ^ (k - 1) * v ^ (n - (k - 1))) := by ring
  have t2 : (-4 * u * v) * ((k : ℝ) * ((n - k : ℕ) : ℝ) / 2 * u ^ (k - 1) * v ^ (n - k - 1)) =
      -2 * (k : ℝ) * ((n - k : ℕ) : ℝ) * (u ^ k * v ^ (n - k)) := by
    calc
      (-4 * u * v) * ((k : ℝ) * ((n - k : ℕ) : ℝ) / 2 * u ^ (k - 1) * v ^ (n - k - 1))
        = -2 * ((k : ℝ) * (u * u ^ (k - 1))) * (((n - k : ℕ) : ℝ) * (v * v ^ (n - k - 1))) := by ring
      _ = -2 * ((k : ℝ) * u ^ k) * (((n - k : ℕ) : ℝ) * v ^ (n - k)) := by rw [hu1 k, hv1 (n - k)]
      _ = -2 * (k : ℝ) * ((n - k : ℕ) : ℝ) * (u ^ k * v ^ (n - k)) := by ring
  have t3 : (-4 * u * v) *
      (((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) / 4 * u ^ k * v ^ (n - k - 2)) =
      -(((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) - 1)) * (u ^ (k + 1) * v ^ (n - k - 1)) := by
    have h1 := hv2 (n - k)
    calc
      (-4 * u * v) * (((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) / 4 * u ^ k * v ^ (n - k - 2))
        = -((u * u ^ k) * (((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) * (v * v ^ (n - k - 2)))) := by ring
      _ = -((u ^ (k + 1)) * (((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) - 1) * v ^ (n - k - 1))) := by
          rw [h1, ← pow_succ']
      _ = -(((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) - 1)) * (u ^ (k + 1) * v ^ (n - k - 1)) := by ring
  have t4 : (-2 * (α + 1) * v) * ((k : ℝ) / 2 * u ^ (k - 1) * v ^ (n - k)) =
      -((α + 1) * (k : ℝ)) * (u ^ (k - 1) * v ^ (n - (k - 1))) := by
    calc
      (-2 * (α + 1) * v) * ((k : ℝ) / 2 * u ^ (k - 1) * v ^ (n - k))
        = -(α + 1) * u ^ (k - 1) * ((k : ℝ) * (v * v ^ (n - k))) := by ring
      _ = -(α + 1) * u ^ (k - 1) * ((k : ℝ) * v ^ (n - (k - 1))) := by rw [hv_km1]
      _ = -((α + 1) * (k : ℝ)) * (u ^ (k - 1) * v ^ (n - (k - 1))) := by ring
  have t5 : (-2 * (β + 1) * u) * ((k : ℝ) / 2 * u ^ (k - 1) * v ^ (n - k)) =
      -((β + 1) * (k : ℝ)) * (u ^ k * v ^ (n - k)) := by
    calc
      (-2 * (β + 1) * u) * ((k : ℝ) / 2 * u ^ (k - 1) * v ^ (n - k))
        = -(β + 1) * ((k : ℝ) * (u * u ^ (k - 1))) * v ^ (n - k) := by ring
      _ = -(β + 1) * ((k : ℝ) * u ^ k) * v ^ (n - k) := by rw [hu1 k]
      _ = -((β + 1) * (k : ℝ)) * (u ^ k * v ^ (n - k)) := by ring
  have t6 : (-2 * (α + 1) * v) * (((n - k : ℕ) : ℝ) / 2 * u ^ k * v ^ (n - k - 1)) =
      -((α + 1) * ((n - k : ℕ) : ℝ)) * (u ^ k * v ^ (n - k)) := by
    calc
      (-2 * (α + 1) * v) * (((n - k : ℕ) : ℝ) / 2 * u ^ k * v ^ (n - k - 1))
        = -(α + 1) * u ^ k * (((n - k : ℕ) : ℝ) * (v * v ^ (n - k - 1))) := by ring
      _ = -(α + 1) * u ^ k * (((n - k : ℕ) : ℝ) * v ^ (n - k)) := by rw [hv1 (n - k)]
      _ = -((α + 1) * ((n - k : ℕ) : ℝ)) * (u ^ k * v ^ (n - k)) := by ring
  have t7 : (-2 * (β + 1) * u) * (((n - k : ℕ) : ℝ) / 2 * u ^ k * v ^ (n - k - 1)) =
      -((β + 1) * ((n - k : ℕ) : ℝ)) * (u ^ (k + 1) * v ^ (n - k - 1)) := by
    rw [pow_succ']; ring
  -- Combine all 7 terms
  have hexpand : (-4 * u * v) *
      ((k : ℝ) * ((k - 1 : ℕ) : ℝ) / 4 * u ^ (k - 2) * v ^ (n - k) +
        (k : ℝ) * ((n - k : ℕ) : ℝ) / 2 * u ^ (k - 1) * v ^ (n - k - 1) +
        ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) / 4 * u ^ k * v ^ (n - k - 2)) +
      (-2 * (α + 1) * v - 2 * (β + 1) * u) *
        ((k : ℝ) / 2 * u ^ (k - 1) * v ^ (n - k) +
          ((n - k : ℕ) : ℝ) / 2 * u ^ k * v ^ (n - k - 1)) =
      (-4 * u * v) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) / 4 * u ^ (k - 2) * v ^ (n - k)) +
      (-4 * u * v) * ((k : ℝ) * ((n - k : ℕ) : ℝ) / 2 * u ^ (k - 1) * v ^ (n - k - 1)) +
      (-4 * u * v) * (((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) / 4 * u ^ k * v ^ (n - k - 2)) +
      (-2 * (α + 1) * v) * ((k : ℝ) / 2 * u ^ (k - 1) * v ^ (n - k)) +
      (-2 * (β + 1) * u) * ((k : ℝ) / 2 * u ^ (k - 1) * v ^ (n - k)) +
      (-2 * (α + 1) * v) * (((n - k : ℕ) : ℝ) / 2 * u ^ k * v ^ (n - k - 1)) +
      (-2 * (β + 1) * u) * (((n - k : ℕ) : ℝ) / 2 * u ^ k * v ^ (n - k - 1)) := by ring
  rw [hexpand, t1, t2, t3, t4, t5, t6, t7, hcast_n]
  ring

/-- First and second x-derivatives of `jacobiP n α β`. -/
noncomputable def jacobiPD1 (n : ℕ) (α β x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    realBinom ((n : ℝ) + α) (n - k) * realBinom ((n : ℝ) + β) k * jacTermD1 n k x

noncomputable def jacobiPD2 (n : ℕ) (α β x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    realBinom ((n : ℝ) + α) (n - k) * realBinom ((n : ℝ) + β) k * jacTermD2 n k x

lemma hasDerivAt_jacobiP (n : ℕ) (α β x : ℝ) :
    HasDerivAt (jacobiP n α β) (jacobiPD1 n α β x) x := by
  have heq : jacobiP n α β = fun t => ∑ k ∈ Finset.range (n + 1),
      realBinom ((n : ℝ) + α) (n - k) * realBinom ((n : ℝ) + β) k * jacTerm n k t := by
    ext t; rw [jacobiP_eq_uv]; refine Finset.sum_congr rfl fun k _ => ?_; simp [jacTerm, mul_assoc]
  rw [heq]
  exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_jacTerm n k x).const_mul _

lemma hasDerivAt_jacobiPD1 (n : ℕ) (α β x : ℝ) :
    HasDerivAt (jacobiPD1 n α β) (jacobiPD2 n α β x) x :=
  HasDerivAt.fun_sum fun k _ => (hasDerivAt_jacTermD1 n k x).const_mul _

/-- Jacobi differential equation for ALL real α, β, x and all n : ℕ. -/
lemma jacobiP_ode (n : ℕ) (α β x : ℝ) :
    (1 - x ^ 2) * jacobiPD2 n α β x + (β - α - (α + β + 2) * x) * jacobiPD1 n α β x +
      (n : ℝ) * ((n : ℝ) + α + β + 1) * jacobiP n α β x = 0 := by
  have heq : jacobiP n α β x = ∑ k ∈ Finset.range (n + 1),
      realBinom ((n : ℝ) + α) (n - k) * realBinom ((n : ℝ) + β) k * jacTerm n k x := by
    rw [jacobiP_eq_uv]; refine Finset.sum_congr rfl fun k _ => ?_; simp [jacTerm, mul_assoc]
  rw [heq, jacobiPD1, jacobiPD2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  -- Define the telescoping sequence F(k) = c_k * k * (k + α) * (T_k - T_{k-1})?
  -- Better: define A(k) = c_k * k * (k + α), B(k) = c_k * (n - k) * (n - k + β), show A(k+1) = B(k).
  let c : ℕ → ℝ := fun k => realBinom ((n : ℝ) + α) (n - k) * realBinom ((n : ℝ) + β) k
  let A : ℕ → ℝ := fun k => c k * ((k : ℝ) * ((k : ℝ) + α))
  let B : ℕ → ℝ := fun k => c k * (((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) + β))
  have hAB : ∀ k < n, A (k + 1) = B k := by
    intro k hk
    simp only [A, B, c]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have h1 := mul_realBinom_succ ((n : ℝ) + α) (n - (k + 1))
    rw [← hsub] at h1
    have h1' : (((n - k : ℕ) : ℝ)) * realBinom ((n : ℝ) + α) (n - k) =
        (((k : ℝ) + 1 + α)) * realBinom ((n : ℝ) + α) (n - (k + 1)) := by
      have hc1 : ((n - (k + 1) : ℕ) : ℝ) + 1 = ((n - k : ℕ) : ℝ) := by
        rw [hsub]; push_cast; ring
      have hc2 : (n : ℝ) + α - ((n - (k + 1) : ℕ) : ℝ) = (k : ℝ) + 1 + α := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc1, hc2] at h1
      exact h1
    have h2 := mul_realBinom_succ ((n : ℝ) + β) k
    have hc3 : (n : ℝ) + β - (k : ℝ) = ((n - k : ℕ) : ℝ) + β := by
      rw [Nat.cast_sub (by omega)]; ring
    rw [hc3] at h2
    calc
      realBinom ((n : ℝ) + α) (n - (k + 1)) * realBinom ((n : ℝ) + β) (k + 1) *
          (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + α))
        = ((((k : ℝ) + 1 + α)) * realBinom ((n : ℝ) + α) (n - (k + 1))) *
            (((k : ℝ) + 1) * realBinom ((n : ℝ) + β) (k + 1)) := by push_cast; ring
      _ = ((((n - k : ℕ) : ℝ)) * realBinom ((n : ℝ) + α) (n - k)) *
            ((((n - k : ℕ) : ℝ) + β) * realBinom ((n : ℝ) + β) k) := by rw [h1', h2]
      _ = realBinom ((n : ℝ) + α) (n - k) * realBinom ((n : ℝ) + β) k *
            (((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) + β)) := by ring
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (1 - x ^ 2) * (c k * jacTermD2 n k x) +
        (β - α - (α + β + 2) * x) * (c k * jacTermD1 n k x) +
        (n : ℝ) * ((n : ℝ) + α + β + 1) * (c k * jacTerm n k x) =
      (A k * jacTerm n k x - A k * jacTerm n (k - 1) x) -
        (B k * jacTerm n (k + 1) x - B k * jacTerm n k x) := by
    intro k hk
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hode := jacTerm_ode_apply n k hle α β x
    calc
      (1 - x ^ 2) * (c k * jacTermD2 n k x) +
          (β - α - (α + β + 2) * x) * (c k * jacTermD1 n k x) +
          (n : ℝ) * ((n : ℝ) + α + β + 1) * (c k * jacTerm n k x)
        = c k * ((1 - x ^ 2) * jacTermD2 n k x + (β - α - (α + β + 2) * x) * jacTermD1 n k x +
            (n : ℝ) * ((n : ℝ) + α + β + 1) * jacTerm n k x) := by ring
      _ = c k * (((k : ℝ) * ((k : ℝ) + α) + ((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) + β)) *
            jacTerm n k x - (k : ℝ) * ((k : ℝ) + α) * jacTerm n (k - 1) x -
            ((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) + β) * jacTerm n (k + 1) x) := by rw [hode]
      _ = (A k * jacTerm n k x - A k * jacTerm n (k - 1) x) -
            (B k * jacTerm n (k + 1) x - B k * jacTerm n k x) := by simp only [A, B]; ring
  rw [Finset.sum_congr rfl hterm]
  -- Now telescope! Let D(k) = A(k) * (T_k - T_{k-1}) for k ≤ n, D(0) = 0, D(n+1) = 0!
  -- Notice B(k) * (T_{k+1} - T_k) = A(k+1) * (T_{k+1} - T_k) for k < n, and B(n) = 0!
  have hsum_eq : ∑ k ∈ Finset.range (n + 1),
      ((A k * jacTerm n k x - A k * jacTerm n (k - 1) x) -
        (B k * jacTerm n (k + 1) x - B k * jacTerm n k x)) =
      ∑ k ∈ Finset.range (n + 1),
        (A k * (jacTerm n k x - jacTerm n (k - 1) x) -
          (if k < n then A (k + 1) * (jacTerm n (k + 1) x - jacTerm n k x) else 0)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hlt : k < n
    · simp only [hlt, ↓reduceIte, hAB k hlt]; ring
    · have hkn : k = n := by omega
      subst hkn
      simp [B]; ring
  rw [hsum_eq]
  let g : ℕ → ℝ := fun k => if k ≤ n then A k * (jacTerm n k x - jacTerm n (k - 1) x) else 0
  have hg_step : ∀ k ∈ Finset.range (n + 1),
      A k * (jacTerm n k x - jacTerm n (k - 1) x) -
        (if k < n then A (k + 1) * (jacTerm n (k + 1) x - jacTerm n k x) else 0) =
      g k - g (k + 1) := by
    intro k hk
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [g, hle, ↓reduceIte]
    by_cases hlt : k < n
    · have hle1 : k + 1 ≤ n := by omega
      simp [hlt, hle1]
    · have hgt1 : ¬ (k + 1 ≤ n) := by omega
      simp [hlt, hgt1]
  rw [Finset.sum_congr rfl hg_step, Finset.sum_range_sub']
  have hg0 : g 0 = 0 := by simp [g, A]
  have hgn : g (n + 1) = 0 := by simp [g]
  rw [hg0, hgn, sub_self]

/-! ### Section 1c: Transformed Jacobi ODE in θ and potential bound -/

noncomputable def jacobiU (n : ℕ) (α β θ : ℝ) : ℝ :=
  (Real.sin (θ / 2)) ^ (α + 1 / 2) * (Real.cos (θ / 2)) ^ (β + 1 / 2) *
    jacobiP n α β (Real.cos θ)

noncomputable def jacobiL (α β θ : ℝ) : ℝ :=
  (α + 1 / 2) * Real.cos (θ / 2) / (2 * Real.sin (θ / 2)) -
    (β + 1 / 2) * Real.sin (θ / 2) / (2 * Real.cos (θ / 2))

noncomputable def jacobiUD1 (n : ℕ) (α β θ : ℝ) : ℝ :=
  (Real.sin (θ / 2)) ^ (α + 1 / 2) * (Real.cos (θ / 2)) ^ (β + 1 / 2) *
    (jacobiL α β θ * jacobiP n α β (Real.cos θ) -
      Real.sin θ * jacobiPD1 n α β (Real.cos θ))

noncomputable def jacobiPot (α β θ : ℝ) : ℝ :=
  (1 / 4 - α ^ 2) * (1 / θ ^ 2 - 1 / (4 * (Real.sin (θ / 2)) ^ 2)) -
    (1 / 4 - β ^ 2) / (4 * (Real.cos (θ / 2)) ^ 2)

lemma sin_half_pos {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) : 0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

lemma cos_half_pos {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) : 0 < Real.cos (θ / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

lemma hasDerivAt_jacobiU (n : ℕ) (α β : ℝ) {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    HasDerivAt (jacobiU n α β) (jacobiUD1 n α β θ) θ := by
  have hs_pos : 0 < Real.sin (θ / 2) := sin_half_pos h0 hpi
  have hc_pos : 0 < Real.cos (θ / 2) := cos_half_pos h0 hpi
  have hhalf : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).div_const (2 : ℝ)
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos (θ / 2) * (1 / 2)) θ :=
    hhalf.sin
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-Real.sin (θ / 2) * (1 / 2)) θ :=
    hhalf.cos
  have hspow := hsin.rpow_const (Or.inl hs_pos.ne') (p := α + 1 / 2)
  have hcpow := hcos.rpow_const (Or.inl hc_pos.ne') (p := β + 1 / 2)
  have hp : HasDerivAt (fun t : ℝ => jacobiP n α β (Real.cos t))
      (jacobiPD1 n α β (Real.cos θ) * (-Real.sin θ)) θ :=
    (hasDerivAt_jacobiP n α β (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
  have hs_split : (Real.sin (θ / 2)) ^ (α + 1 / 2 - 1) = (Real.sin (θ / 2)) ^ (α + 1 / 2) / Real.sin (θ / 2) := by
    rw [Real.rpow_sub hs_pos, Real.rpow_one]
  have hc_split : (Real.cos (θ / 2)) ^ (β + 1 / 2 - 1) = (Real.cos (θ / 2)) ^ (β + 1 / 2) / Real.cos (θ / 2) := by
    rw [Real.rpow_sub hc_pos, Real.rpow_one]
  refine ((hspow.mul hcpow).mul hp).congr_deriv ?_
  simp only [Pi.mul_apply, jacobiUD1, jacobiL, hs_split, hc_split]
  field_simp [hs_pos.ne', hc_pos.ne']
  ring

lemma hasDerivAt_jacobiUD1 (n : ℕ) (α β : ℝ) {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    HasDerivAt (jacobiUD1 n α β)
      ((jacobiPot α β θ - (hilbN n α β) ^ 2 - (1 / 4 - α ^ 2) / θ ^ 2) * jacobiU n α β θ) θ := by
  have hs_pos : 0 < Real.sin (θ / 2) := sin_half_pos h0 hpi
  have hc_pos : 0 < Real.cos (θ / 2) := cos_half_pos h0 hpi
  have hhalf : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).div_const (2 : ℝ)
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos (θ / 2) * (1 / 2)) θ :=
    hhalf.sin
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-Real.sin (θ / 2) * (1 / 2)) θ :=
    hhalf.cos
  have hspow := hsin.rpow_const (Or.inl hs_pos.ne') (p := α + 1 / 2)
  have hcpow := hcos.rpow_const (Or.inl hc_pos.ne') (p := β + 1 / 2)
  have hs_split : (Real.sin (θ / 2)) ^ (α + 1 / 2 - 1) = (Real.sin (θ / 2)) ^ (α + 1 / 2) / Real.sin (θ / 2) := by
    rw [Real.rpow_sub hs_pos, Real.rpow_one]
  have hc_split : (Real.cos (θ / 2)) ^ (β + 1 / 2 - 1) = (Real.cos (θ / 2)) ^ (β + 1 / 2) / Real.cos (θ / 2) := by
    rw [Real.rpow_sub hc_pos, Real.rpow_one]
  have hw : HasDerivAt (fun t => (Real.sin (t / 2)) ^ (α + 1 / 2) * (Real.cos (t / 2)) ^ (β + 1 / 2))
      ((Real.sin (θ / 2)) ^ (α + 1 / 2) * (Real.cos (θ / 2)) ^ (β + 1 / 2) * jacobiL α β θ) θ := by
    refine (hspow.mul hcpow).congr_deriv ?_
    simp only [jacobiL, hs_split, hc_split]
    field_simp [hs_pos.ne', hc_pos.ne']
    ring
  have hL1 : HasDerivAt (fun t => (α + 1 / 2) * Real.cos (t / 2) / (2 * Real.sin (t / 2)))
      (-(α + 1 / 2) / (4 * (Real.sin (θ / 2)) ^ 2)) θ := by
    have hnum := hcos.const_mul (α + 1 / 2)
    have hden := hsin.const_mul (2 : ℝ)
    refine (hnum.div hden (mul_ne_zero two_ne_zero hs_pos.ne')).congr_deriv ?_
    have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
    field_simp [hs_pos.ne']
    linear_combination -4 * (2 * α + 1) * hpyth
  have hL2 : HasDerivAt (fun t => (β + 1 / 2) * Real.sin (t / 2) / (2 * Real.cos (t / 2)))
      ((β + 1 / 2) / (4 * (Real.cos (θ / 2)) ^ 2)) θ := by
    have hnum := hsin.const_mul (β + 1 / 2)
    have hden := hcos.const_mul (2 : ℝ)
    refine (hnum.div hden (mul_ne_zero two_ne_zero hc_pos.ne')).congr_deriv ?_
    have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
    field_simp [hc_pos.ne']
    linear_combination 4 * (2 * β + 1) * hpyth
  have hL : HasDerivAt (jacobiL α β)
      (-(α + 1 / 2) / (4 * (Real.sin (θ / 2)) ^ 2) - (β + 1 / 2) / (4 * (Real.cos (θ / 2)) ^ 2)) θ :=
    hL1.sub hL2
  have hp : HasDerivAt (fun t => jacobiP n α β (Real.cos t))
      (-Real.sin θ * jacobiPD1 n α β (Real.cos θ)) θ := by
    refine ((hasDerivAt_jacobiP n α β (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).congr_deriv ?_
    ring
  have hp1 : HasDerivAt (fun t => jacobiPD1 n α β (Real.cos t))
      (-Real.sin θ * jacobiPD2 n α β (Real.cos θ)) θ := by
    refine ((hasDerivAt_jacobiPD1 n α β (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).congr_deriv ?_
    ring
  have hbracket : HasDerivAt
      (fun t => jacobiL α β t * jacobiP n α β (Real.cos t) - Real.sin t * jacobiPD1 n α β (Real.cos t))
      ((-(α + 1 / 2) / (4 * (Real.sin (θ / 2)) ^ 2) - (β + 1 / 2) / (4 * (Real.cos (θ / 2)) ^ 2)) *
          jacobiP n α β (Real.cos θ) +
        jacobiL α β θ * (-Real.sin θ * jacobiPD1 n α β (Real.cos θ)) -
        (Real.cos θ * jacobiPD1 n α β (Real.cos θ) +
          Real.sin θ * (-Real.sin θ * jacobiPD2 n α β (Real.cos θ)))) θ :=
    (hL.mul hp).sub ((Real.hasDerivAt_sin θ).mul hp1)
  refine (hw.mul hbracket).congr_deriv ?_
  have hode := jacobiP_ode n α β (Real.cos θ)
  have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (θ / 2)
  have hcos2 : Real.cos θ = (Real.cos (θ / 2)) ^ 2 - (Real.sin (θ / 2)) ^ 2 := by
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.cos_two_mul' (θ / 2)
  have hpyth : (Real.sin (θ / 2)) ^ 2 + (Real.cos (θ / 2)) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  have h1c2 : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  set s := Real.sin (θ / 2)
  set c := Real.cos (θ / 2)
  set p := jacobiP n α β (Real.cos θ)
  set p1 := jacobiPD1 n α β (Real.cos θ)
  set p2 := jacobiPD2 n α β (Real.cos θ)
  have hode' : 4 * s ^ 2 * c ^ 2 * p2 + (β - α - (α + β + 2) * (c ^ 2 - s ^ 2)) * p1 +
      (n : ℝ) * ((n : ℝ) + α + β + 1) * p = 0 := by
    rw [h1c2, hsin2, hcos2] at hode
    linarith
  have hL_def : jacobiL α β θ = (α + 1 / 2) * c / (2 * s) - (β + 1 / 2) * s / (2 * c) := rfl
  -- Step A: L^2 + L' = -(1/4 - α^2)/(4 s^2) - (1/4 - β^2)/(4 c^2) - (α + β + 1)^2 / 4
  have hL_id : jacobiL α β θ ^ 2 +
      (-(α + 1 / 2) / (4 * s ^ 2) - (β + 1 / 2) / (4 * c ^ 2)) =
      -(1 / 4 - α ^ 2) / (4 * s ^ 2) - (1 / 4 - β ^ 2) / (4 * c ^ 2) -
        (α + β + 1) ^ 2 / 4 := by
    rw [hL_def]
    field_simp [hs_pos.ne', hc_pos.ne']
    have hpyth1 : c ^ 2 = 1 - s ^ 2 := by linarith
    ring_nf
    rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hpyth1]
    ring
  -- Step B: 2 L (-sin θ p1) - cos θ p1 + sin^2 θ p2 = -n(n + α + β + 1) p
  have hP_id : jacobiL α β θ * (-Real.sin θ * p1) + jacobiL α β θ * (-Real.sin θ * p1) -
      (Real.cos θ * p1 + Real.sin θ * (-Real.sin θ * p2)) =
      -(n : ℝ) * ((n : ℝ) + α + β + 1) * p := by
    rw [hL_def, hsin2, hcos2]
    have hcoef : 2 * (((α + 1 / 2) * c / (2 * s) - (β + 1 / 2) * s / (2 * c)) * (-(2 * s * c))) -
        (c ^ 2 - s ^ 2) = β - α - (α + β + 2) * (c ^ 2 - s ^ 2) := by
      field_simp [hs_pos.ne', hc_pos.ne']
      have hpyth1 : c ^ 2 = 1 - s ^ 2 := by linarith
      rw [hpyth1]; ring
    have hlin' : ((α + 1 / 2) * c / (2 * s) - (β + 1 / 2) * s / (2 * c)) * (-(2 * s * c) * p1) +
        ((α + 1 / 2) * c / (2 * s) - (β + 1 / 2) * s / (2 * c)) * (-(2 * s * c) * p1) -
        ((c ^ 2 - s ^ 2) * p1 + 2 * s * c * (-(2 * s * c) * p2)) =
        4 * s ^ 2 * c ^ 2 * p2 + (β - α - (α + β + 2) * (c ^ 2 - s ^ 2)) * p1 := by
      rw [← hcoef]; ring
    linarith
  -- Combine Step A and Step B
  have hth_ne : θ ≠ 0 := h0.ne'
  have hpot_def : jacobiPot α β θ = (1 / 4 - α ^ 2) * (1 / θ ^ 2 - 1 / (4 * s ^ 2)) -
      (1 / 4 - β ^ 2) / (4 * c ^ 2) := rfl
  have hpot_id : -(1 / 4 - α ^ 2) / (4 * s ^ 2) - (1 / 4 - β ^ 2) / (4 * c ^ 2) -
      (α + β + 1) ^ 2 / 4 - (n : ℝ) * ((n : ℝ) + α + β + 1) =
      jacobiPot α β θ - (hilbN n α β) ^ 2 - (1 / 4 - α ^ 2) / θ ^ 2 := by
    rw [hpot_def]
    simp only [hilbN]
    field_simp [hs_pos.ne', hc_pos.ne', hth_ne]
    ring
  have hcomb :
      s ^ (α + 1 / 2) * c ^ (β + 1 / 2) * jacobiL α β θ *
          (jacobiL α β θ * p - Real.sin θ * p1) +
        s ^ (α + 1 / 2) * c ^ (β + 1 / 2) *
          ((-(α + 1 / 2) / (4 * s ^ 2) - (β + 1 / 2) / (4 * c ^ 2)) * p +
            jacobiL α β θ * (-Real.sin θ * p1) -
            (Real.cos θ * p1 + Real.sin θ * (-Real.sin θ * p2))) =
      s ^ (α + 1 / 2) * c ^ (β + 1 / 2) *
        ((jacobiL α β θ ^ 2 + (-(α + 1 / 2) / (4 * s ^ 2) - (β + 1 / 2) / (4 * c ^ 2))) * p +
          (jacobiL α β θ * (-Real.sin θ * p1) + jacobiL α β θ * (-Real.sin θ * p1) -
            (Real.cos θ * p1 + Real.sin θ * (-Real.sin θ * p2)))) := by ring
  rw [hcomb, hL_id, hP_id]
  simp only [jacobiU]
  have hfinal : (-(1 / 4 - α ^ 2) / (4 * s ^ 2) - (1 / 4 - β ^ 2) / (4 * c ^ 2) -
        (α + β + 1) ^ 2 / 4) * p + -(n : ℝ) * ((n : ℝ) + α + β + 1) * p =
      (-(1 / 4 - α ^ 2) / (4 * s ^ 2) - (1 / 4 - β ^ 2) / (4 * c ^ 2) -
        (α + β + 1) ^ 2 / 4 - (n : ℝ) * ((n : ℝ) + α + β + 1)) * p := by ring
  rw [hfinal, hpot_id]
  ring

/-- Uniform bound on `jacobiPot α β θ` for θ ∈ (0, π - ε]. -/
lemma jacobiPot_bound (α β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi - ε → |jacobiPot α β θ| ≤ M := by
  by_cases hεpi : Real.pi ≤ ε
  · exact ⟨1, one_pos, fun θ h0 hle => by linarith⟩
  · push Not at hεpi
    have hsin_eps : 0 < Real.sin (ε / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    refine ⟨|1 / 4 - α ^ 2| * (Real.pi ^ 2 / 48) + |1 / 4 - β ^ 2| / (4 * (Real.sin (ε / 2)) ^ 2) + 1,
      by positivity, fun θ h0 hle => ?_⟩
    have hpi : θ < Real.pi := by linarith
    have hs_pos : 0 < Real.sin (θ / 2) := sin_half_pos h0 hpi
    have hc_pos : 0 < Real.cos (θ / 2) := cos_half_pos h0 hpi
    -- Bound |1/θ^2 - 1/(4 sin(θ/2)^2)| ≤ π^2 / 48
    have hterm1 : |1 / θ ^ 2 - 1 / (4 * (Real.sin (θ / 2)) ^ 2)| ≤ Real.pi ^ 2 / 48 := by
      set t := θ / 2
      have ht0 : 0 < t := by simp only [t]; linarith
      have htpi : t ≤ Real.pi / 2 := by simp only [t]; linarith
      have hsin_gt : t - t ^ 3 / 6 < Real.sin t := Real.sin_gt_sub_cube ht0
      have hsin_le : Real.sin t ≤ t := (Real.sin_lt ht0).le
      have hsin_lb : 2 / Real.pi * t ≤ Real.sin t := Real.mul_le_sin ht0.le htpi
      have heq : 1 / θ ^ 2 - 1 / (4 * (Real.sin t) ^ 2) =
          ((Real.sin t) ^ 2 - t ^ 2) / (4 * t ^ 2 * (Real.sin t) ^ 2) := by
        have hth : θ = 2 * t := by simp only [t]; ring
        rw [hth]
        field_simp [ht0.ne', hs_pos.ne']
        ring
      rw [heq, abs_div, abs_of_pos (by positivity : 0 < 4 * t ^ 2 * (Real.sin t) ^ 2)]
      have hnum : |(Real.sin t) ^ 2 - t ^ 2| ≤ t ^ 4 / 3 := by
        have hdiff : t ^ 2 - (Real.sin t) ^ 2 = (t - Real.sin t) * (t + Real.sin t) := by ring
        have hnn : 0 ≤ t ^ 2 - (Real.sin t) ^ 2 := by nlinarith [hs_pos]
        rw [abs_sub_comm, abs_of_nonneg hnn, hdiff]
        have h1 : t - Real.sin t ≤ t ^ 3 / 6 := by linarith
        have h2 : t + Real.sin t ≤ 2 * t := by linarith
        nlinarith [hs_pos]
      have hden : 4 * t ^ 2 * (2 / Real.pi * t) ^ 2 ≤ 4 * t ^ 2 * (Real.sin t) ^ 2 := by
        gcongr
      have hden_pos : 0 < 4 * t ^ 2 * (2 / Real.pi * t) ^ 2 := by positivity
      calc
        |(Real.sin t) ^ 2 - t ^ 2| / (4 * t ^ 2 * (Real.sin t) ^ 2)
          ≤ (t ^ 4 / 3) / (4 * t ^ 2 * (2 / Real.pi * t) ^ 2) :=
            div_le_div₀ (by positivity) hnum hden_pos hden
        _ = Real.pi ^ 2 / 48 := by
            have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp [ht0.ne', hpi_ne]
            ring
    -- Bound cos(θ/2) ≥ sin(ε/2)
    have hcos_lb : Real.sin (ε / 2) ≤ Real.cos (θ / 2) := by
      have h1 : Real.sin (ε / 2) = Real.cos (Real.pi / 2 - ε / 2) := by
        rw [Real.cos_pi_div_two_sub]
      rw [h1]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have hterm2 : |(1 / 4 - β ^ 2) / (4 * (Real.cos (θ / 2)) ^ 2)| ≤
        |1 / 4 - β ^ 2| / (4 * (Real.sin (ε / 2)) ^ 2) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * (Real.cos (θ / 2)) ^ 2)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by gcongr)
    unfold jacobiPot
    calc
      |(1 / 4 - α ^ 2) * (1 / θ ^ 2 - 1 / (4 * (Real.sin (θ / 2)) ^ 2)) -
          (1 / 4 - β ^ 2) / (4 * (Real.cos (θ / 2)) ^ 2)|
        ≤ |(1 / 4 - α ^ 2) * (1 / θ ^ 2 - 1 / (4 * (Real.sin (θ / 2)) ^ 2))| +
          |(1 / 4 - β ^ 2) / (4 * (Real.cos (θ / 2)) ^ 2)| := abs_sub _ _
      _ = |1 / 4 - α ^ 2| * |1 / θ ^ 2 - 1 / (4 * (Real.sin (θ / 2)) ^ 2)| +
          |(1 / 4 - β ^ 2) / (4 * (Real.cos (θ / 2)) ^ 2)| := by rw [abs_mul]
      _ ≤ |1 / 4 - α ^ 2| * (Real.pi ^ 2 / 48) + |1 / 4 - β ^ 2| / (4 * (Real.sin (ε / 2)) ^ 2) := by
          gcongr
      _ ≤ |1 / 4 - α ^ 2| * (Real.pi ^ 2 / 48) + |1 / 4 - β ^ 2| / (4 * (Real.sin (ε / 2)) ^ 2) + 1 := by
          linarith

/-! ### Section 2: Bessel series summability, 3-term recurrence, small-z bound, and Gamma ratio -/

lemma gamma_ge_exp_neg_two {x : ℝ} (hx : 1 ≤ x) : Real.exp (-2) ≤ Real.Gamma x := by
  have hpos : 0 < x := by linarith
  rw [Real.Gamma_eq_integral hpos]
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (x - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hpos
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le zero_lt_one ht.1
  have h1 : ∫ t in Icc (1 : ℝ) 2, Real.exp (-2) ≤
      ∫ t in Icc (1 : ℝ) 2, Real.exp (-t) * t ^ (x - 1) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hint.mono_set hsub) measurableSet_Icc fun t ht => ?_
    have hpow1 : 1 ≤ t ^ (x - 1) := Real.one_le_rpow ht.1 (by linarith)
    have hexp1 : Real.exp (-2) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
    calc Real.exp (-2) = Real.exp (-2) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-t) * t ^ (x - 1) :=
          mul_le_mul hexp1 hpow1 zero_le_one (Real.exp_pos _).le
  have h2 : ∫ t in Icc (1 : ℝ) 2, Real.exp (-t) * t ^ (x - 1) ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (x - 1) := by
    refine setIntegral_mono_set hint ?_ (Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _)
  have hconst : ∫ t in Icc (1 : ℝ) 2, Real.exp (-2) = Real.exp (-2) := by
    simp [show (2 : ℝ) - 1 = 1 by norm_num]
  linarith

lemma besselJ_summable (α : ℝ) {z : ℝ} (hz : 0 < z) :
    Summable fun m : ℕ =>
      ((-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + α + 1))) *
        (z / 2) ^ (2 * (m : ℝ) + α) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 1 ≤ (M : ℝ) + α + 1 := ⟨Nat.ceil (max 0 (-α)), by
    have := Nat.le_ceil (max 0 (-α))
    linarith [le_max_right (0 : ℝ) (-α)]⟩
  have hexp : Summable fun m : ℕ => ((z / 2) ^ 2) ^ m / (m.factorial : ℝ) :=
    Real.summable_pow_div_factorial ((z / 2) ^ 2)
  refine Summable.of_norm_bounded_eventually (g := fun m : ℕ =>
      (z / 2) ^ α * Real.exp 2 * (((z / 2) ^ 2) ^ m / (m.factorial : ℝ))) ?_ ?_
  · exact hexp.mul_left ((z / 2) ^ α * Real.exp 2)
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop M] with m hm
    have hge1 : (1 : ℝ) ≤ (m : ℝ) + α + 1 := by
      have : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    have hgam_lb : Real.exp (-2) ≤ Real.Gamma ((m : ℝ) + α + 1) := gamma_ge_exp_neg_two hge1
    have hgam_pos : 0 < Real.Gamma ((m : ℝ) + α + 1) := lt_of_lt_of_le (Real.exp_pos _) hgam_lb
    have hz2 : 0 < z / 2 := half_pos hz
    have hpow : (z / 2) ^ (2 * (m : ℝ) + α) = (z / 2) ^ α * ((z / 2) ^ 2) ^ m := by
      rw [add_comm, Real.rpow_add hz2, mul_comm, Real.rpow_mul hz2.le, Real.rpow_two,
        Real.rpow_natCast, mul_comm]
    rw [hpow, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_mul, abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)), abs_of_pos hgam_pos,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hz2 _) (pow_pos (pow_pos hz2 2) m))]
    have hinv : (Real.Gamma ((m : ℝ) + α + 1))⁻¹ ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = -(-2 : ℝ) by norm_num, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hgam_lb
    calc
      1 / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + α + 1)) * ((z / 2) ^ α * ((z / 2) ^ 2) ^ m)
        = (z / 2) ^ α * (Real.Gamma ((m : ℝ) + α + 1))⁻¹ * (((z / 2) ^ 2) ^ m / (m.factorial : ℝ)) := by
            ring
      _ ≤ (z / 2) ^ α * Real.exp 2 * (((z / 2) ^ 2) ^ m / (m.factorial : ℝ)) := by
            gcongr

/-- Exact three-term recurrence J_{α-1}(z) + J_{α+1}(z) = (2α/z) J_α(z) for ALL real α and z > 0. -/
lemma besselJ_recurrence (α : ℝ) {z : ℝ} (hz : 0 < z) :
    besselJ (α - 1) z + besselJ (α + 1) z = (2 * α / z) * besselJ α z := by
  have hs1 := besselJ_summable (α - 1) hz
  have hs2 := besselJ_summable (α + 1) hz
  have hs0 := besselJ_summable α hz
  have hz2 : 0 < z / 2 := half_pos hz
  -- Rewrite (2α/z) * besselJ α z - besselJ (α - 1) z as a single tsum and shift index by 1
  suffices h : (2 * α / z) * besselJ α z - besselJ (α - 1) z = besselJ (α + 1) z by linarith
  unfold besselJ
  rw [← tsum_mul_left, ← (hs0.mul_left (2 * α / z)).tsum_sub hs1]
  rw [((hs0.mul_left (2 * α / z)).sub hs1).tsum_eq_zero_add]
  have h0 : (2 * α / z) * (((-1 : ℝ) ^ 0 / (((0 : ℕ).factorial : ℝ) * Real.Gamma (((0 : ℕ) : ℝ) + α + 1))) *
      (z / 2) ^ (2 * ((0 : ℕ) : ℝ) + α)) -
      (((-1 : ℝ) ^ 0 / (((0 : ℕ).factorial : ℝ) * Real.Gamma (((0 : ℕ) : ℝ) + (α - 1) + 1))) *
        (z / 2) ^ (2 * ((0 : ℕ) : ℝ) + (α - 1))) = 0 := by
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, zero_add,
      mul_zero, sub_add_cancel]
    have hpow : (z / 2) ^ α = (z / 2) * (z / 2) ^ (α - 1) := by
      have : α = 1 + (α - 1) := by ring
      conv_lhs => rw [this, Real.rpow_add hz2, Real.rpow_one]
    rw [hpow]
    by_cases hα : α = 0
    · simp [hα, Real.Gamma_zero]
    · rw [Real.Gamma_add_one hα]
      have hz_ne : z ≠ 0 := hz.ne'
      field_simp [hz_ne, hα]
      ring
  rw [h0, zero_add]
  refine tsum_congr fun k => ?_
  have hpow1 : (z / 2) ^ (2 * ((k + 1 : ℕ) : ℝ) + α) = (z / 2) * (z / 2) ^ (2 * (k : ℝ) + (α + 1)) := by
    have : 2 * ((k + 1 : ℕ) : ℝ) + α = 1 + (2 * (k : ℝ) + (α + 1)) := by push_cast; ring
    rw [this, Real.rpow_add hz2, Real.rpow_one]
  have hpow2 : (z / 2) ^ (2 * ((k + 1 : ℕ) : ℝ) + (α - 1)) = (z / 2) ^ (2 * (k : ℝ) + (α + 1)) := by
    congr 1; push_cast; ring
  have hg1 : ((k + 1 : ℕ) : ℝ) + α + 1 = (k : ℝ) + (α + 1) + 1 := by push_cast; ring
  have hg2 : ((k + 1 : ℕ) : ℝ) + (α - 1) + 1 = (k : ℝ) + α + 1 := by push_cast; ring
  rw [hpow1, hpow2, hg1, hg2, pow_succ]
  have hfact : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfact_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hz_ne : z ≠ 0 := hz.ne'
  by_cases hka : (k : ℝ) + α + 1 = 0
  · have hαeq : α = -((k : ℝ) + 1) := by linarith
    have hka2 : (k : ℝ) + (α + 1) + 1 = 1 := by linarith
    rw [hka, hka2, Real.Gamma_zero, Real.Gamma_one, hfact, hαeq]
    field_simp [hz_ne, hfact_ne, hk1_ne]
    ring
  · have hgam : Real.Gamma ((k : ℝ) + (α + 1) + 1) = ((k : ℝ) + α + 1) * Real.Gamma ((k : ℝ) + α + 1) := by
      have : (k : ℝ) + (α + 1) + 1 = ((k : ℝ) + α + 1) + 1 := by ring
      rw [this, Real.Gamma_add_one hka]
    by_cases hgam0 : Real.Gamma ((k : ℝ) + α + 1) = 0
    · rw [hgam, hgam0]
      simp
    · rw [hgam, hfact]
      field_simp [hz_ne, hfact_ne, hk1_ne, hka, hgam0]
      ring

/-- Small-z bound |J_α(z)| ≤ C z^α for ALL real α and all z ∈ (0, c]. -/
lemma besselJ_small_bound (α : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 0 < z → z ≤ c → |besselJ α z| ≤ C * z ^ α := by
  have hs := besselJ_summable α hc
  have hsn : Summable fun m : ℕ =>
      ‖((-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + α + 1))) *
        (c / 2) ^ (2 * (m : ℝ) + α)‖ := hs.norm
  set S := ∑' m : ℕ, ‖((-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + α + 1))) *
        (c / 2) ^ (2 * (m : ℝ) + α)‖
  have hS_nn : 0 ≤ S := tsum_nonneg fun m => norm_nonneg _
  refine ⟨S * c ^ (-α) + 1, by positivity, fun z hz hzc => ?_⟩
  have hsz := besselJ_summable α hz
  have hz2 : 0 < z / 2 := half_pos hz
  have hc2 : 0 < c / 2 := half_pos hc
  have hle_term : ∀ m : ℕ,
      ‖((-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + α + 1))) *
          (z / 2) ^ (2 * (m : ℝ) + α)‖ ≤
        (z / c) ^ α * ‖((-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + α + 1))) *
          (c / 2) ^ (2 * (m : ℝ) + α)‖ := by
    intro m
    have hpowz : (z / 2) ^ (2 * (m : ℝ) + α) = (z / 2) ^ α * ((z / 2) ^ 2) ^ m := by
      rw [add_comm, Real.rpow_add hz2, mul_comm, Real.rpow_mul hz2.le, Real.rpow_two,
        Real.rpow_natCast, mul_comm]
    have hpowc : (c / 2) ^ (2 * (m : ℝ) + α) = (c / 2) ^ α * ((c / 2) ^ 2) ^ m := by
      rw [add_comm, Real.rpow_add hc2, mul_comm, Real.rpow_mul hc2.le, Real.rpow_two,
        Real.rpow_natCast, mul_comm]
    rw [hpowz, hpowc, norm_mul, norm_mul, norm_mul, norm_mul]
    have hr1 : ‖(z / 2) ^ α‖ = (z / c) ^ α * ‖(c / 2) ^ α‖ := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hz2.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hc2.le _),
        ← Real.mul_rpow (div_nonneg hz.le hc.le) hc2.le]
      congr 1; field_simp [hc.ne']
    have hr2 : ‖((z / 2) ^ 2) ^ m‖ ≤ ‖((c / 2) ^ 2) ^ m‖ := by
      rw [Real.norm_of_nonneg (pow_nonneg (sq_nonneg _) _),
        Real.norm_of_nonneg (pow_nonneg (sq_nonneg _) _)]
      gcongr
    rw [hr1]
    have hpos_r : 0 ≤ (z / c) ^ α := Real.rpow_nonneg (div_nonneg hz.le hc.le) _
    have hpos_c : 0 ≤ ‖(c / 2) ^ α‖ := norm_nonneg _
    have hpos_a : 0 ≤ ‖(-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + α + 1))‖ :=
      norm_nonneg _
    calc
      ‖(-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + α + 1))‖ *
          ((z / c) ^ α * ‖(c / 2) ^ α‖ * ‖((z / 2) ^ 2) ^ m‖)
        ≤ ‖(-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + α + 1))‖ *
          ((z / c) ^ α * ‖(c / 2) ^ α‖ * ‖((c / 2) ^ 2) ^ m‖) := by gcongr
      _ = (z / c) ^ α * (‖(-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + α + 1))‖ *
          (‖(c / 2) ^ α‖ * ‖((c / 2) ^ 2) ^ m‖)) := by ring
  have hnorm_le : |besselJ α z| ≤ (z / c) ^ α * S := by
    unfold besselJ
    calc
      |∑' m : ℕ, ((-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + α + 1))) *
            (z / 2) ^ (2 * (m : ℝ) + α)|
        = ‖∑' m : ℕ, ((-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + α + 1))) *
            (z / 2) ^ (2 * (m : ℝ) + α)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' m : ℕ, ‖((-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + α + 1))) *
            (z / 2) ^ (2 * (m : ℝ) + α)‖ := norm_tsum_le_tsum_norm hsz.norm
      _ ≤ ∑' m : ℕ, (z / c) ^ α * ‖((-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + α + 1))) *
            (c / 2) ^ (2 * (m : ℝ) + α)‖ :=
          Summable.tsum_le_tsum hle_term hsz.norm (hsn.mul_left _)
      _ = (z / c) ^ α * S := tsum_mul_left
  have hzc_eq : (z / c) ^ α = c ^ (-α) * z ^ α := by
    rw [div_eq_mul_inv, Real.mul_rpow hz.le (inv_nonneg.mpr hc.le), Real.inv_rpow hc.le,
      ← Real.rpow_neg hc.le, mul_comm]
  rw [hzc_eq] at hnorm_le
  have hzα_pos : 0 ≤ z ^ α := Real.rpow_nonneg hz.le _
  nlinarith

/-- Gautschi's inequality for a ∈ [0, 1] and n ≥ 1 from log-convexity of Gamma. -/
lemma gautschi_unit {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ Real.Gamma ((n : ℝ) + a + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ a) ∧
    Real.Gamma ((n : ℝ) + a + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ a) ≤ 1 + 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hna_pos : (0 : ℝ) < (n : ℝ) + a := by linarith
  have hna1_pos : (0 : ℝ) < (n : ℝ) + a + 1 := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hconv := Real.convexOn_log_Gamma
  have hgam_n1 : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := Real.Gamma_nat_eq_factorial n
  -- Upper bound: n + a + 1 = (1 - a) * (n + 1) + a * (n + 2)
  have hup_log : Real.log (Real.Gamma ((n : ℝ) + a + 1)) ≤
      (1 - a) * Real.log (Real.Gamma ((n : ℝ) + 1)) + a * Real.log (Real.Gamma ((n : ℝ) + 2)) := by
    have hcomb : (1 - a) * ((n : ℝ) + 1) + a * ((n : ℝ) + 2) = (n : ℝ) + a + 1 := by ring
    have h := hconv.2 (show (n : ℝ) + 1 ∈ Ioi (0 : ℝ) from hn1_pos)
      (show (n : ℝ) + 2 ∈ Ioi (0 : ℝ) from hn2_pos) (by linarith : 0 ≤ 1 - a) ha0 (by ring)
    simp only [Function.comp_apply, smul_eq_mul, hcomb] at h
    exact h
  have hgam_n2 : Real.Gamma ((n : ℝ) + 2) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [show (n : ℝ) + 2 = ((n : ℝ) + 1) + 1 by ring, Real.Gamma_add_one hn1_pos.ne', hgam_n1]
  have hup : Real.Gamma ((n : ℝ) + a + 1) ≤ (n.factorial : ℝ) * ((n : ℝ) + 1) ^ a := by
    have hlog_rhs : (1 - a) * Real.log (Real.Gamma ((n : ℝ) + 1)) +
        a * Real.log (Real.Gamma ((n : ℝ) + 2)) =
        Real.log ((n.factorial : ℝ) * ((n : ℝ) + 1) ^ a) := by
      rw [hgam_n1, hgam_n2, Real.log_mul hn1_pos.ne' hf_pos.ne',
        Real.log_mul hf_pos.ne' (Real.rpow_pos_of_pos hn1_pos a).ne',
        Real.log_rpow hn1_pos]
      ring
    rw [hlog_rhs] at hup_log
    exact (Real.log_le_log_iff (Real.Gamma_pos_of_pos hna1_pos)
      (mul_pos hf_pos (Real.rpow_pos_of_pos hn1_pos a))).mp hup_log
  -- Lower bound: n + 1 = a * (n + a) + (1 - a) * (n + a + 1)
  have hlo_log : Real.log (Real.Gamma ((n : ℝ) + 1)) ≤
      a * Real.log (Real.Gamma ((n : ℝ) + a)) + (1 - a) * Real.log (Real.Gamma ((n : ℝ) + a + 1)) := by
    have hcomb : a * ((n : ℝ) + a) + (1 - a) * ((n : ℝ) + a + 1) = (n : ℝ) + 1 := by ring
    have h := hconv.2 (show (n : ℝ) + a ∈ Ioi (0 : ℝ) from hna_pos)
      (show (n : ℝ) + a + 1 ∈ Ioi (0 : ℝ) from hna1_pos) ha0 (by linarith : 0 ≤ 1 - a) (by ring)
    simp only [Function.comp_apply, smul_eq_mul, hcomb] at h
    exact h
  have hgam_na : Real.Gamma ((n : ℝ) + a + 1) = ((n : ℝ) + a) * Real.Gamma ((n : ℝ) + a) :=
    Real.Gamma_add_one hna_pos.ne'
  have hlo : (n.factorial : ℝ) * ((n : ℝ) + a) ^ a ≤ Real.Gamma ((n : ℝ) + a + 1) := by
    have hlog_eq : a * Real.log (Real.Gamma ((n : ℝ) + a)) +
        (1 - a) * Real.log (Real.Gamma ((n : ℝ) + a + 1)) =
        Real.log (Real.Gamma ((n : ℝ) + a + 1)) - a * Real.log ((n : ℝ) + a) := by
      have h1 : Real.log (Real.Gamma ((n : ℝ) + a + 1)) =
          Real.log ((n : ℝ) + a) + Real.log (Real.Gamma ((n : ℝ) + a)) := by
        rw [hgam_na, Real.log_mul hna_pos.ne' (Real.Gamma_pos_of_pos hna_pos).ne']
      rw [h1]; ring
    rw [hgam_n1, hlog_eq] at hlo_log
    have hlog2 : Real.log ((n.factorial : ℝ) * ((n : ℝ) + a) ^ a) ≤
        Real.log (Real.Gamma ((n : ℝ) + a + 1)) := by
      rw [Real.log_mul hf_pos.ne' (Real.rpow_pos_of_pos hna_pos a).ne', Real.log_rpow hna_pos]
      linarith
    exact (Real.log_le_log_iff (mul_pos hf_pos (Real.rpow_pos_of_pos hna_pos a))
      (Real.Gamma_pos_of_pos hna1_pos)).mp hlog2
  constructor
  · rw [le_div_iff₀ (mul_pos hf_pos (Real.rpow_pos_of_pos hn_pos a))]
    have hpow_ge : (n : ℝ) ^ a ≤ ((n : ℝ) + a) ^ a :=
      Real.rpow_le_rpow hn_pos.le (by linarith) ha0
    calc
      1 * ((n.factorial : ℝ) * (n : ℝ) ^ a) = (n.factorial : ℝ) * (n : ℝ) ^ a := one_mul _
      _ ≤ (n.factorial : ℝ) * ((n : ℝ) + a) ^ a := by gcongr
      _ ≤ Real.Gamma ((n : ℝ) + a + 1) := hlo
  · rw [div_le_iff₀ (mul_pos hf_pos (Real.rpow_pos_of_pos hn_pos a))]
    have hpow_le : ((n : ℝ) + 1) ^ a ≤ (1 + 1 / (n : ℝ)) * (n : ℝ) ^ a := by
      have h1 : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by field_simp [hn_pos.ne']
      have h1_le : (1 : ℝ) ≤ 1 + 1 / (n : ℝ) := by linarith [div_pos one_pos hn_pos]
      have h2 : (1 + 1 / (n : ℝ)) ^ a ≤ (1 + 1 / (n : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1_le ha1
      rw [Real.rpow_one] at h2
      calc
        ((n : ℝ) + 1) ^ a = (((n : ℝ) + 1) / (n : ℝ) * (n : ℝ)) ^ a := by
            congr 1; field_simp [hn_pos.ne']
        _ = (1 + 1 / (n : ℝ)) ^ a * (n : ℝ) ^ a := by
            rw [h1, Real.mul_rpow (by positivity) hn_pos.le]
        _ ≤ (1 + 1 / (n : ℝ)) * (n : ℝ) ^ a := by gcongr
    calc
      Real.Gamma ((n : ℝ) + a + 1) ≤ (n.factorial : ℝ) * ((n : ℝ) + 1) ^ a := hup
      _ ≤ (n.factorial : ℝ) * ((1 + 1 / (n : ℝ)) * (n : ℝ) ^ a) := by gcongr
      _ = (1 + 1 / (n : ℝ)) * ((n.factorial : ℝ) * (n : ℝ) ^ a) := by ring

/-- Gamma ratio asymptotic: |N^{-α} Γ(n+α+1)/n! - 1| ≤ C / n for ALL real α, β. -/
lemma gamma_ratio_asymp (α β : ℝ) :
    ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ n : ℕ, n₀ ≤ n →
      0 < (n : ℝ) ∧ 0 < hilbN n α β ∧ 0 < (n : ℝ) + α + 1 ∧
      |(hilbN n α β) ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) - 1| ≤
        C / (n : ℝ) := by
  -- First prove |Γ(n + α + 1) / (n! * n^α) - 1| ≤ C₁ / n by shifting α = k + a with a ∈ [0, 1)
  have hstep_pos : ∀ (x : ℝ), ∃ (m₀ : ℕ) (K : ℝ), 0 < K ∧ ∀ n : ℕ, m₀ ≤ n →
      0 < (n : ℝ) ∧ 0 < (n : ℝ) + x + 1 ∧
      |Real.Gamma ((n : ℝ) + x + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ x) - 1| ≤ K / (n : ℝ) := by
    intro x
    set k : ℤ := Int.floor x
    set a : ℝ := x - (k : ℝ)
    have ha0 : 0 ≤ a := sub_nonneg.mpr (Int.floor_le x)
    have ha1 : a ≤ 1 := by linarith [Int.lt_floor_add_one x]
    have hx_eq : x = (k : ℝ) + a := by simp only [a]; ring
    -- First show by induction on |k| that shifting by ±1 preserves the O(1/n) bound!
    have hbase : ∃ (m₀ : ℕ) (K : ℝ), 0 < K ∧ ∀ n : ℕ, m₀ ≤ n →
        0 < (n : ℝ) ∧ 0 < (n : ℝ) + a + 1 ∧
        |Real.Gamma ((n : ℝ) + a + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ a) - 1| ≤ K / (n : ℝ) := by
      refine ⟨1, 1, one_pos, fun n hn => ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have ⟨hlo, hup⟩ := gautschi_unit ha0 ha1 hn
      refine ⟨hn_pos, by linarith, ?_⟩
      rw [abs_le]
      constructor <;> linarith [div_nonneg zero_le_one hn_pos.le]
    -- Helper: shift y -> y + 1 and y -> y - 1
    have hshift_up : ∀ y : ℝ,
        (∃ (m₀ : ℕ) (K : ℝ), 0 < K ∧ ∀ n : ℕ, m₀ ≤ n →
          0 < (n : ℝ) ∧ 0 < (n : ℝ) + y + 1 ∧
          |Real.Gamma ((n : ℝ) + y + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ y) - 1| ≤ K / (n : ℝ)) →
        (∃ (m₀ : ℕ) (K : ℝ), 0 < K ∧ ∀ n : ℕ, m₀ ≤ n →
          0 < (n : ℝ) ∧ 0 < (n : ℝ) + (y + 1) + 1 ∧
          |Real.Gamma ((n : ℝ) + (y + 1) + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ (y + 1)) - 1| ≤
            K / (n : ℝ)) := by
      rintro y ⟨m₀, K, hK, hy⟩
      refine ⟨max m₀ (Nat.ceil (|y| + 2)), K * 2 + (|y| + 1), by positivity, fun n hn => ?_⟩
      have hm₀ : m₀ ≤ n := le_trans (le_max_left _ _) hn
      have hnc : |y| + 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
      obtain ⟨hn_pos, hy_pos, hbd⟩ := hy n hm₀
      refine ⟨hn_pos, by linarith, ?_⟩
      set r := Real.Gamma ((n : ℝ) + y + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ y)
      have hgam : Real.Gamma ((n : ℝ) + (y + 1) + 1) = ((n : ℝ) + y + 1) * Real.Gamma ((n : ℝ) + y + 1) := by
        rw [show (n : ℝ) + (y + 1) + 1 = ((n : ℝ) + y + 1) + 1 by ring, Real.Gamma_add_one hy_pos.ne']
      have hpow : (n : ℝ) ^ (y + 1) = (n : ℝ) ^ y * (n : ℝ) := by
        rw [Real.rpow_add hn_pos, Real.rpow_one]
      have hratio : Real.Gamma ((n : ℝ) + (y + 1) + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ (y + 1)) =
          (1 + (y + 1) / (n : ℝ)) * r := by
        rw [hgam, hpow]
        have hf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hp_ne : (n : ℝ) ^ y ≠ 0 := (Real.rpow_pos_of_pos hn_pos y).ne'
        simp only [r]
        field_simp [hn_pos.ne', hf_ne, hp_ne]
        ring
      rw [hratio]
      have hsplit : (1 + (y + 1) / (n : ℝ)) * r - 1 =
          (1 + (y + 1) / (n : ℝ)) * (r - 1) + (y + 1) / (n : ℝ) := by ring
      rw [hsplit]
      have h1 : |1 + (y + 1) / (n : ℝ)| ≤ 2 := by
        rw [abs_le]
        have hyn : |y + 1| ≤ (n : ℝ) := by
          calc |y + 1| ≤ |y| + 1 := by simpa using abs_add_le y 1
            _ ≤ (n : ℝ) := by linarith
        have hdiv : |(y + 1) / (n : ℝ)| ≤ 1 := by
          rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]; exact hyn
        rw [abs_le] at hdiv
        constructor <;> linarith
      have h2 : |(y + 1) / (n : ℝ)| ≤ (|y| + 1) / (n : ℝ) := by
        rw [abs_div, abs_of_pos hn_pos]
        gcongr; simpa using abs_add_le y 1
      calc
        |(1 + (y + 1) / (n : ℝ)) * (r - 1) + (y + 1) / (n : ℝ)|
          ≤ |(1 + (y + 1) / (n : ℝ)) * (r - 1)| + |(y + 1) / (n : ℝ)| := abs_add_le _ _
        _ = |1 + (y + 1) / (n : ℝ)| * |r - 1| + |(y + 1) / (n : ℝ)| := by rw [abs_mul]
        _ ≤ 2 * (K / (n : ℝ)) + (|y| + 1) / (n : ℝ) := by gcongr
        _ = (K * 2 + (|y| + 1)) / (n : ℝ) := by ring
    have hshift_down : ∀ y : ℝ,
        (∃ (m₀ : ℕ) (K : ℝ), 0 < K ∧ ∀ n : ℕ, m₀ ≤ n →
          0 < (n : ℝ) ∧ 0 < (n : ℝ) + y + 1 ∧
          |Real.Gamma ((n : ℝ) + y + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ y) - 1| ≤ K / (n : ℝ)) →
        (∃ (m₀ : ℕ) (K : ℝ), 0 < K ∧ ∀ n : ℕ, m₀ ≤ n →
          0 < (n : ℝ) ∧ 0 < (n : ℝ) + (y - 1) + 1 ∧
          |Real.Gamma ((n : ℝ) + (y - 1) + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ (y - 1)) - 1| ≤
            K / (n : ℝ)) := by
      rintro y ⟨m₀, K, hK, hy⟩
      refine ⟨max m₀ (Nat.ceil (2 * |y| + 2)), 2 * K + 2 * |y|, by positivity, fun n hn => ?_⟩
      have hm₀ : m₀ ≤ n := le_trans (le_max_left _ _) hn
      have hnc : 2 * |y| + 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
      obtain ⟨hn_pos, hy_pos, hbd⟩ := hy n hm₀
      have hny_pos : 0 < (n : ℝ) + y := by linarith [neg_abs_le y]
      have hny_half : (n : ℝ) / 2 ≤ (n : ℝ) + y := by linarith [neg_abs_le y]
      refine ⟨hn_pos, by linarith, ?_⟩
      set r := Real.Gamma ((n : ℝ) + y + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ y)
      have hgam : Real.Gamma ((n : ℝ) + y + 1) = ((n : ℝ) + y) * Real.Gamma ((n : ℝ) + (y - 1) + 1) := by
        rw [show (n : ℝ) + (y - 1) + 1 = (n : ℝ) + y by ring, Real.Gamma_add_one hny_pos.ne']
      have hpow : (n : ℝ) ^ y = (n : ℝ) ^ (y - 1) * (n : ℝ) := by
        conv_lhs => rw [show y = (y - 1) + 1 by ring, Real.rpow_add hn_pos, Real.rpow_one]
      have hratio : Real.Gamma ((n : ℝ) + (y - 1) + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ (y - 1)) =
          ((n : ℝ) / ((n : ℝ) + y)) * r := by
        have hf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hp_ne : (n : ℝ) ^ (y - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos (y - 1)).ne'
        simp only [r]
        rw [hgam, hpow]
        field_simp [hn_pos.ne', hny_pos.ne', hf_ne, hp_ne]
      rw [hratio]
      have hsplit : ((n : ℝ) / ((n : ℝ) + y)) * r - 1 =
          ((n : ℝ) / ((n : ℝ) + y)) * (r - 1) - y / ((n : ℝ) + y) := by
        field_simp [hny_pos.ne']; ring
      rw [hsplit]
      have h1 : |(n : ℝ) / ((n : ℝ) + y)| ≤ 2 := by
        rw [abs_of_pos (div_pos hn_pos hny_pos), div_le_iff₀ hny_pos]; linarith
      have h2 : |y / ((n : ℝ) + y)| ≤ 2 * |y| / (n : ℝ) := by
        rw [abs_div, abs_of_pos hny_pos]
        rw [div_le_div_iff₀ hny_pos hn_pos]
        nlinarith [abs_nonneg y]
      calc
        |((n : ℝ) / ((n : ℝ) + y)) * (r - 1) - y / ((n : ℝ) + y)|
          ≤ |((n : ℝ) / ((n : ℝ) + y)) * (r - 1)| + |y / ((n : ℝ) + y)| := abs_sub _ _
        _ = |(n : ℝ) / ((n : ℝ) + y)| * |r - 1| + |y / ((n : ℝ) + y)| := by rw [abs_mul]
        _ ≤ 2 * (K / (n : ℝ)) + 2 * |y| / (n : ℝ) := by gcongr
        _ = (2 * K + 2 * |y|) / (n : ℝ) := by ring
    -- Apply induction on k : ℤ
    rw [hx_eq]
    induction k using Int.induction_on with
    | zero => simpa using hbase
    | succ m ih =>
      have := hshift_up ((m : ℝ) + a) ih
      simpa [add_assoc, add_comm, add_left_comm] using this
    | pred m ih =>
      have h1 : (((-(m : ℤ) - 1) : ℤ) : ℝ) + a = (-(m : ℝ) + a) - 1 := by push_cast; ring
      have h2 : ((-(m : ℤ) : ℤ) : ℝ) + a = -(m : ℝ) + a := by push_cast; ring
      rw [h1]
      exact hshift_down (-(m : ℝ) + a) (by simpa [h2] using ih)
  obtain ⟨m₁, K₁, hK₁, hgam⟩ := hstep_pos α
  -- Now compare (hilbN n α β)^(-α) with n^(-α) via MVT on t ↦ (1 + t)^(-α)
  set s := (α + β + 1) / 2
  refine ⟨max (max m₁ 1) (Nat.ceil (2 * |s| + 2)),
    2 ^ |α| * K₁ + 2 ^ (|α| + 1) * |α| * |s| + 1, by positivity, fun n hn => ?_⟩
  have hm₁ : m₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have h1n : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hns : 2 * |s| + 2 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
  obtain ⟨hn_pos, hna_pos, hg_bd⟩ := hgam n hm₁
  have hN_eq : hilbN n α β = (n : ℝ) + s := rfl
  have hN_pos : 0 < hilbN n α β := by rw [hN_eq]; linarith [neg_abs_le s]
  refine ⟨hn_pos, hN_pos, hna_pos, ?_⟩
  -- Write (hilbN n α β)^(-α) * Γ(n+α+1)/n! = (1 + s/n)^(-α) * (Γ(n+α+1) / (n! * n^α))
  set u := s / (n : ℝ)
  have hu_abs : |u| ≤ 1 / 2 := by
    simp only [u]
    rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]; linarith
  have h1u_lo : (1 / 2 : ℝ) ≤ 1 + u := by linarith [(abs_le.mp hu_abs).1]
  have h1u_hi : 1 + u ≤ 2 := by linarith [(abs_le.mp hu_abs).2]
  have hpow_fac : (hilbN n α β) ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) =
      (1 + u) ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ α)) := by
    have hNu : hilbN n α β = (1 + u) * (n : ℝ) := by
      simp only [hN_eq, u]; field_simp [hn_pos.ne']
    rw [hNu, Real.mul_rpow (by linarith) hn_pos.le, Real.rpow_neg hn_pos.le]
    ring
  -- Bound |(1 + u)^(-α) - 1| using MVT on [min 0 u, max 0 u] ⊆ [-1/2, 1/2]
  have hpow_mvt : |(1 + u) ^ (-α) - 1| ≤ 2 ^ (|α| + 1) * |α| * |u| := by
    have hf : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun x : ℝ => (1 + x) ^ (-α)) ((-α) * (1 + t) ^ (-α - 1)) t := by
      intro t ht
      have h1t : 0 < 1 + t := by linarith [ht.1]
      have h1 := ((hasDerivAt_id t).const_add 1).rpow_const (Or.inl h1t.ne') (p := -α)
      simpa using h1
    have hnorm : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        ‖(-α) * (1 + t) ^ (-α - 1)‖ ≤ 2 ^ (|α| + 1) * |α| := by
      intro t ht
      have h1t_lo : (1 / 2 : ℝ) ≤ 1 + t := by linarith [ht.1]
      have h1t_hi : 1 + t ≤ 2 := by linarith [ht.2]
      have h1t_pos : 0 < 1 + t := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos h1t_pos _)]
      have hbound : (1 + t) ^ (-α - 1) ≤ 2 ^ (|α| + 1) := by
        by_cases he : 0 ≤ -α - 1
        · calc (1 + t) ^ (-α - 1) ≤ 2 ^ (-α - 1) := Real.rpow_le_rpow h1t_pos.le h1t_hi he
            _ ≤ 2 ^ (|α| + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [neg_abs_le α])
        · have he' : -α - 1 ≤ 0 := le_of_not_ge he
          have h1 : (1 + t) ^ (-α - 1) ≤ (1 / 2 : ℝ) ^ (-α - 1) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) h1t_lo he'
          have h2 : (1 / 2 : ℝ) ^ (-α - 1) = 2 ^ (α + 1) := by
            rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; ring
          rw [h2] at h1
          exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [le_abs_self α]))
      nlinarith [abs_nonneg α]
    have hu_mem : u ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
      have ⟨h1, h2⟩ := abs_le.mp hu_abs
      exact ⟨by linarith, h2⟩
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x : ℝ => (1 + x) ^ (-α)) (f' := fun x => (-α) * (1 + x) ^ (-α - 1))
      (s := Icc (-1 / 2 : ℝ) (1 / 2)) (C := 2 ^ (|α| + 1) * |α|)
      (fun t ht => (hf t ht).hasDerivWithinAt)
      hnorm (convex_Icc _ _)
      (show (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) by constructor <;> norm_num)
      hu_mem
    simpa [Real.norm_eq_abs] using hlip
  have h1u_bound : |(1 + u) ^ (-α)| ≤ 2 ^ |α| := by
    have hpos : 0 < 1 + u := by linarith
    rw [abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    by_cases hα : 0 ≤ -α
    · calc (1 + u) ^ (-α) ≤ 2 ^ (-α) := Real.rpow_le_rpow hpos.le h1u_hi hα
        _ ≤ 2 ^ |α| := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [neg_abs_le α])
    · have hα' : -α ≤ 0 := le_of_not_ge hα
      have h1 : (1 + u) ^ (-α) ≤ (1 / 2 : ℝ) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h1u_lo hα'
      have h2 : (1 / 2 : ℝ) ^ (-α) = 2 ^ α := by
        rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
      rw [h2] at h1
      exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_abs_self α))
  rw [hpow_fac]
  set r := Real.Gamma ((n : ℝ) + α + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ α)
  have hsplit : (1 + u) ^ (-α) * r - 1 = (1 + u) ^ (-α) * (r - 1) + ((1 + u) ^ (-α) - 1) := by ring
  rw [hsplit]
  have hu_eq : |u| = |s| / (n : ℝ) := by simp only [u, abs_div, abs_of_pos hn_pos]
  calc
    |(1 + u) ^ (-α) * (r - 1) + ((1 + u) ^ (-α) - 1)|
      ≤ |(1 + u) ^ (-α) * (r - 1)| + |(1 + u) ^ (-α) - 1| := abs_add_le _ _
    _ = |(1 + u) ^ (-α)| * |r - 1| + |(1 + u) ^ (-α) - 1| := by rw [abs_mul]
    _ ≤ 2 ^ |α| * (K₁ / (n : ℝ)) + 2 ^ (|α| + 1) * |α| * (|s| / (n : ℝ)) := by
        rw [← hu_eq]; gcongr
    _ ≤ (2 ^ |α| * K₁ + 2 ^ (|α| + 1) * |α| * |s| + 1) / (n : ℝ) := by
        have : 0 ≤ 1 / (n : ℝ) := div_nonneg zero_le_one hn_pos.le
        linarith [show (2 ^ |α| * K₁ + 2 ^ (|α| + 1) * |α| * |s| + 1) / (n : ℝ) =
            2 ^ |α| * (K₁ / (n : ℝ)) + 2 ^ (|α| + 1) * |α| * (|s| / (n : ℝ)) + 1 / (n : ℝ) by ring]

/-! ### Section 3a: Poisson integral and Hankel integral representation for α > 1/2 -/

lemma gamma_add_half_div_two_mul_fac (m : ℕ) :
    Real.Gamma ((m : ℝ) + 1 / 2) / (Real.sqrt Real.pi * ((2 * m).factorial : ℝ)) =
      1 / ((4 : ℝ) ^ m * (m.factorial : ℝ)) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]
    have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    simp [hsq]
  | succ m ih =>
    have hpos : (0 : ℝ) < (m : ℝ) + 1 / 2 := by positivity
    have hgam : Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 / 2) =
        ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) := by
      rw [show ((m + 1 : ℕ) : ℝ) + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 by push_cast; ring,
        Real.Gamma_add_one hpos.ne']
    have hfac2 : ((2 * (m + 1)).factorial : ℝ) =
        (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hgam, hfac2, hfac, pow_succ]
    have hne1 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    have hne2 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have hne3 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hne4 : (4 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hne5 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hne6 : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h1 : ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) /
        (Real.sqrt Real.pi * ((2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ))) =
        ((m : ℝ) + 1 / 2) / ((2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1)) *
          (Real.Gamma ((m : ℝ) + 1 / 2) / (Real.sqrt Real.pi * ((2 * m).factorial : ℝ))) := by
      field_simp [hne1, hne2, hne6, hsq]
    rw [h1, ih]
    field_simp [hne1, hne2, hne3, hne4, hne5]
    ring

lemma beta_even_moment {p : ℝ} (hp : 0 < p) (m : ℕ) :
    ∫ u in Ioo (-1 : ℝ) 1, (1 - u ^ 2) ^ p * u ^ (2 * m) =
      Real.Gamma ((m : ℝ) + 1 / 2) * Real.Gamma (p + 1) / Real.Gamma ((m : ℝ) + p + 3 / 2) := by
  -- Step 1: ∫_{-1}^1 = 2 * ∫_0^1 by evenness
  have heven : ∫ u in Ioo (-1 : ℝ) 1, (1 - u ^ 2) ^ p * u ^ (2 * m) =
      2 * ∫ u in Ioo (0 : ℝ) 1, (1 - u ^ 2) ^ p * u ^ (2 * m) := by
    have h1 : ∫ u in Ioo (-1 : ℝ) 1, (1 - u ^ 2) ^ p * u ^ (2 * m) =
        ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ p * u ^ (2 * m) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have h2 : ∫ u in Ioo (0 : ℝ) 1, (1 - u ^ 2) ^ p * u ^ (2 * m) =
        ∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ p * u ^ (2 * m) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [h1, h2]
    have hcont : ContinuousOn (fun u : ℝ => (1 - u ^ 2) ^ p * u ^ (2 * m)) (Icc (-1 : ℝ) 1) := by
      refine ContinuousOn.mul ?_ (continuous_pow (2 * m)).continuousOn
      refine ContinuousOn.rpow_const (continuous_const.sub (continuous_pow 2)).continuousOn ?_
      intro u _; exact Or.inr hp.le
    have hint1 : IntervalIntegrable (fun u : ℝ => (1 - u ^ 2) ^ p * u ^ (2 * m)) volume (-1) 0 :=
      (hcont.mono (by intro u hu; exact ⟨hu.1, le_trans hu.2 (by norm_num)⟩)).intervalIntegrable_of_Icc
        (by norm_num)
    have hint2 : IntervalIntegrable (fun u : ℝ => (1 - u ^ 2) ^ p * u ^ (2 * m)) volume 0 1 :=
      (hcont.mono (by intro u hu; exact ⟨le_trans (by norm_num) hu.1, hu.2⟩)).intervalIntegrable_of_Icc
        (by norm_num)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hneg : ∫ u in (-1 : ℝ)..0, (1 - u ^ 2) ^ p * u ^ (2 * m) =
        ∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ p * u ^ (2 * m) := by
      have hsub := intervalIntegral.integral_comp_neg (f := fun u : ℝ => (1 - u ^ 2) ^ p * u ^ (2 * m))
        (a := (0 : ℝ)) (b := 1)
      simp only [neg_zero, neg_sq, Even.neg_pow (even_two_mul m)] at hsub
      exact hsub.symm
    rw [hneg]; ring
  -- Step 2: Change variable v = u^2 on Ioo 0 1
  have hsub : 2 * ∫ u in Ioo (0 : ℝ) 1, (1 - u ^ 2) ^ p * u ^ (2 * m) =
      ∫ v in Ioo (0 : ℝ) 1, v ^ ((m : ℝ) - 1 / 2) * (1 - v) ^ p := by
    have himg : (fun u : ℝ => u ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
      ext v; constructor
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        exact ⟨sq_pos_of_pos hu0, by nlinarith⟩
      · rintro ⟨hv0, hv1⟩
        refine ⟨Real.sqrt v, ⟨Real.sqrt_pos.mpr hv0, ?_⟩, Real.sq_sqrt hv0.le⟩
        have : Real.sqrt v < Real.sqrt 1 := Real.sqrt_lt_sqrt hv0.le hv1
        simpa using this
    have hinj : Set.InjOn (fun u : ℝ => u ^ 2) (Ioo (0 : ℝ) 1) := by
      intro x hx y hy hxy
      have := congr_arg Real.sqrt hxy
      rwa [Real.sqrt_sq hx.1.le, Real.sqrt_sq hy.1.le] at this
    have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => t ^ 2) (2 * u) (Ioo 0 1) u :=
      fun u _ => (hasDerivAt_pow 2 u).hasDerivWithinAt.congr_deriv (by ring)
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (f := fun u : ℝ => u ^ 2) (f' := fun u : ℝ => 2 * u)
      (g := fun v : ℝ => v ^ ((m : ℝ) - 1 / 2) * (1 - v) ^ p)
      measurableSet_Ioo hderiv hinj
    rw [himg] at hchg
    rw [hchg, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    simp only [smul_eq_mul, abs_of_pos (mul_pos two_pos hu.1)]
    have hupow : (u ^ 2) ^ ((m : ℝ) - 1 / 2) * u = u ^ (2 * m) := by
      have h1 : (u ^ 2) ^ ((m : ℝ) - 1 / 2) = u ^ (2 * ((m : ℝ) - 1 / 2)) := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.1.le]; push_cast; rfl
      rw [h1, ← Real.rpow_add_one hu.1.ne']
      have h2 : 2 * ((m : ℝ) - 1 / 2) + 1 = ((2 * m : ℕ) : ℝ) := by push_cast; ring
      rw [h2, Real.rpow_natCast]
    calc
      2 * ((1 - u ^ 2) ^ p * u ^ (2 * m))
        = 2 * ((1 - u ^ 2) ^ p * ((u ^ 2) ^ ((m : ℝ) - 1 / 2) * u)) := by rw [hupow]
      _ = 2 * u * ((u ^ 2) ^ ((m : ℝ) - 1 / 2) * (1 - u ^ 2) ^ p) := by ring
  -- Step 3: Evaluate via Complex.Gamma_mul_Gamma_eq_betaIntegral
  have hbeta : ∫ v in Ioo (0 : ℝ) 1, v ^ ((m : ℝ) - 1 / 2) * (1 - v) ^ p =
      Real.Gamma ((m : ℝ) + 1 / 2) * Real.Gamma (p + 1) / Real.Gamma ((m : ℝ) + p + 3 / 2) := by
    have hu_re : 0 < (((m : ℝ) + 1 / 2 : ℝ) : ℂ).re := by simp; positivity
    have hv_re : 0 < ((p + 1 : ℝ) : ℂ).re := by simp; linarith
    have hbg := Complex.Gamma_mul_Gamma_eq_betaIntegral hu_re hv_re
    have hsum_eq : (((m : ℝ) + 1 / 2 : ℝ) : ℂ) + ((p + 1 : ℝ) : ℂ) = (((m : ℝ) + p + 3 / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsum_eq] at hbg
    have hbeta_eq : Complex.betaIntegral (((m : ℝ) + 1 / 2 : ℝ) : ℂ) ((p + 1 : ℝ) : ℂ) =
        ((∫ v in Ioo (0 : ℝ) 1, v ^ ((m : ℝ) - 1 / 2) * (1 - v) ^ p : ℝ) : ℂ) := by
      rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hof : (∫ v in Ioo (0 : ℝ) 1, ((v ^ ((m : ℝ) - 1 / 2) * (1 - v) ^ p : ℝ) : ℂ)) =
          ((∫ v in Ioo (0 : ℝ) 1, v ^ ((m : ℝ) - 1 / 2) * (1 - v) ^ p : ℝ) : ℂ) := integral_ofReal
      rw [← hof]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
      have hv0 : 0 ≤ v := hv.1.le
      have h1v0 : 0 ≤ 1 - v := by linarith [hv.2]
      have h1 : (((m : ℝ) + 1 / 2 : ℝ) : ℂ) - 1 = (((m : ℝ) - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
      have h2 : ((p + 1 : ℝ) : ℂ) - 1 = (p : ℂ) := by push_cast; ring
      rw [h1, h2, ← Complex.ofReal_cpow hv0, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow h1v0, ← Complex.ofReal_mul]
    rw [hbeta_eq] at hbg
    have hre := congr_arg Complex.re hbg
    simp only [Complex.Gamma_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    have hgam_pos : 0 < Real.Gamma ((m : ℝ) + p + 3 / 2) := Real.Gamma_pos_of_pos (by positivity)
    rw [eq_div_iff hgam_pos.ne']
    linarith
  rw [heven, hsub, hbeta]

/-- Poisson's integral representation of J_α(z) for α > 1/2 and z > 0. -/
lemma besselJ_eq_poisson {α z : ℝ} (hα : 1 / 2 < α) (hz : 0 < z) :
    besselJ α z =
      (z / 2) ^ α / (Real.Gamma (α + 1 / 2) * Real.sqrt Real.pi) *
        ∫ u in Ioo (-1 : ℝ) 1, (1 - u ^ 2) ^ (α - 1 / 2) * Real.cos (z * u) := by
  set p := α - 1 / 2
  have hp : 0 < p := by simp only [p]; linarith
  have hcos_eq : ∀ u : ℝ, (1 - u ^ 2) ^ p * Real.cos (z * u) =
      ∑' m : ℕ, (1 - u ^ 2) ^ p * ((-1 : ℝ) ^ m * (z * u) ^ (2 * m) / ((2 * m).factorial : ℝ)) := by
    intro u
    rw [tsum_mul_left]
    congr 1
    rw [Real.cos_eq_tsum]
  have hint_tsum : ∫ u in Ioo (-1 : ℝ) 1, (1 - u ^ 2) ^ p * Real.cos (z * u) =
      ∑' m : ℕ, ∫ u in Ioo (-1 : ℝ) 1,
        (1 - u ^ 2) ^ p * ((-1 : ℝ) ^ m * (z * u) ^ (2 * m) / ((2 * m).factorial : ℝ)) := by
    simp_rw [hcos_eq]
    refine MeasureTheory.integral_tsum ?_ ?_
    · intro m
      refine (Continuous.aestronglyMeasurable ?_)
      refine Continuous.mul ?_ ?_
      · exact Continuous.rpow_const (continuous_const.sub (continuous_pow 2)) fun _ => Or.inr hp.le
      · fun_prop
    · -- Bound ∑' m, ∫⁻ u in Ioo (-1) 1, ‖f m u‖ₑ ≠ ⊤
      have hterm_le : ∀ m : ℕ,
          ∫⁻ u in Ioo (-1 : ℝ) 1,
            ‖(1 - u ^ 2) ^ p * ((-1 : ℝ) ^ m * (z * u) ^ (2 * m) / ((2 * m).factorial : ℝ))‖ₑ ≤
          ENNReal.ofReal (2 * (z ^ (2 * m) / ((2 * m).factorial : ℝ))) := by
        intro m
        have hpt : ∀ u ∈ Ioo (-1 : ℝ) 1,
            ‖(1 - u ^ 2) ^ p * ((-1 : ℝ) ^ m * (z * u) ^ (2 * m) / ((2 * m).factorial : ℝ))‖ₑ ≤
              ENNReal.ofReal (z ^ (2 * m) / ((2 * m).factorial : ℝ)) := by
          intro u hu
          rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          have hfac_abs : |((2 * m).factorial : ℝ)| = ((2 * m).factorial : ℝ) :=
            abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos (2 * m)))
          have h1u_abs : |(1 - u ^ 2) ^ p| = (1 - u ^ 2) ^ p :=
            abs_of_nonneg (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _)
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
            one_mul, h1u_abs, hfac_abs, mul_pow, abs_mul,
            abs_of_pos (pow_pos hz _), abs_pow]
          have h1u : (1 - u ^ 2) ^ p ≤ 1 :=
            Real.rpow_le_one (by nlinarith [hu.1, hu.2]) (by nlinarith [sq_nonneg u]) hp.le
          have hu_le : |u| ^ (2 * m) ≤ 1 := pow_le_one₀ (abs_nonneg u) (abs_le.mpr ⟨hu.1.le, hu.2.le⟩)
          calc
            (1 - u ^ 2) ^ p * (z ^ (2 * m) * |u| ^ (2 * m) / ((2 * m).factorial : ℝ))
              ≤ 1 * (z ^ (2 * m) * 1 / ((2 * m).factorial : ℝ)) := by gcongr
            _ = z ^ (2 * m) / ((2 * m).factorial : ℝ) := by ring
        calc
          ∫⁻ u in Ioo (-1 : ℝ) 1,
              ‖(1 - u ^ 2) ^ p * ((-1 : ℝ) ^ m * (z * u) ^ (2 * m) / ((2 * m).factorial : ℝ))‖ₑ
            ≤ ∫⁻ _ in Ioo (-1 : ℝ) 1, ENNReal.ofReal (z ^ (2 * m) / ((2 * m).factorial : ℝ)) :=
              setLIntegral_mono_ae measurable_const.aemeasurable (by
                filter_upwards with u hu using hpt u hu)
          _ = ENNReal.ofReal (z ^ (2 * m) / ((2 * m).factorial : ℝ)) * volume (Ioo (-1 : ℝ) 1) :=
              setLIntegral_const _ _
          _ = ENNReal.ofReal (2 * (z ^ (2 * m) / ((2 * m).factorial : ℝ))) := by
              rw [Real.volume_Ioo, show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num,
                ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
      have hsum_lt : (∑' m : ℕ, ENNReal.ofReal (2 * (z ^ (2 * m) / ((2 * m).factorial : ℝ)))) < ⊤ := by
        have hsumm : Summable fun m : ℕ => 2 * (z ^ (2 * m) / ((2 * m).factorial : ℝ)) := by
          have hexp := Real.summable_pow_div_factorial z
          have hcomp : Summable fun m : ℕ => z ^ (2 * m) / ((2 * m).factorial : ℝ) :=
            hexp.comp_injective (fun a b h => by omega)
          exact hcomp.mul_left 2
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsumm]
        exact ENNReal.ofReal_lt_top
      exact ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm_le) hsum_lt)
  rw [hint_tsum, ← tsum_mul_left]
  unfold besselJ
  refine tsum_congr fun m => ?_
  have hterm : ∫ u in Ioo (-1 : ℝ) 1,
      (1 - u ^ 2) ^ p * ((-1 : ℝ) ^ m * (z * u) ^ (2 * m) / ((2 * m).factorial : ℝ)) =
      ((-1 : ℝ) ^ m * z ^ (2 * m) / ((2 * m).factorial : ℝ)) *
        ∫ u in Ioo (-1 : ℝ) 1, (1 - u ^ 2) ^ p * u ^ (2 * m) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
    rw [mul_pow]; ring
  rw [hterm, beta_even_moment hp m]
  have hp1 : p + 1 = α + 1 / 2 := by simp only [p]; ring
  have hp32 : (m : ℝ) + p + 3 / 2 = (m : ℝ) + α + 1 := by simp only [p]; ring
  rw [hp1, hp32]
  have hz2 : 0 < z / 2 := half_pos hz
  have hpow : (z / 2) ^ (2 * (m : ℝ) + α) = (z / 2) ^ α * (z ^ (2 * m) / (4 : ℝ) ^ m) := by
    rw [add_comm, Real.rpow_add hz2, mul_comm, Real.rpow_mul hz2.le, Real.rpow_two,
      Real.rpow_natCast, div_pow, div_pow, ← pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm]
  rw [hpow]
  have hgam_fac := gamma_add_half_div_two_mul_fac m
  have hga_ne : Real.Gamma (α + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsq_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2m_ne : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h4_ne : (4 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hgam_m_ne : Real.Gamma ((m : ℝ) + α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  symm
  calc
    (z / 2) ^ α / (Real.Gamma (α + 1 / 2) * Real.sqrt Real.pi) *
        ((-1 : ℝ) ^ m * z ^ (2 * m) / ((2 * m).factorial : ℝ) *
          (Real.Gamma ((m : ℝ) + 1 / 2) * Real.Gamma (α + 1 / 2) / Real.Gamma ((m : ℝ) + α + 1)))
      = (z / 2) ^ α * (-1 : ℝ) ^ m * z ^ (2 * m) / Real.Gamma ((m : ℝ) + α + 1) *
          (Real.Gamma ((m : ℝ) + 1 / 2) / (Real.sqrt Real.pi * ((2 * m).factorial : ℝ))) := by
          field_simp [hga_ne, hsq_ne, h2m_ne, hgam_m_ne]
    _ = (z / 2) ^ α * (-1 : ℝ) ^ m * z ^ (2 * m) / Real.Gamma ((m : ℝ) + α + 1) *
          (1 / ((4 : ℝ) ^ m * (m.factorial : ℝ))) := by rw [hgam_fac]
    _ = (-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + α + 1)) *
          ((z / 2) ^ α * (z ^ (2 * m) / (4 : ℝ) ^ m)) := by
          field_simp [hm_ne, h4_ne, hgam_m_ne]

/-- Complex phase e^{i (z - (α + 1/2) π / 2)} in Hankel's integral representation. -/
noncomputable def hankelPhase (α z : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((z : ℂ) - ((α + 1 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)))

/-- Complex Hankel function H_α^{(1)}(z) via its Laplace-type integral representation (α > 1/2, z > 0). -/
noncomputable def hankelH1 (α z : ℝ) : ℂ :=
  ((Real.sqrt (2 / (Real.pi * z)) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ) *
    hankelPhase α z *
    ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ (α - 1 / 2) : ℝ) : ℂ) *
      (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ ((α - 1 / 2 : ℝ) : ℂ)

/-- Bessel function of the second kind Y_α(z) = Im H_α^{(1)}(z) for α > 1/2, z > 0. -/
noncomputable def besselY (α z : ℝ) : ℝ :=
  (hankelH1 α z).im

lemma norm_cpow_ofReal {w : ℂ} (hw : w ≠ 0) (p : ℝ) :
    ‖w ^ (p : ℂ)‖ = ‖w‖ ^ p := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp, Complex.mul_re, Complex.log_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]

lemma norm_one_add_I_mul_cpow_le {p : ℝ} (hp : 0 ≤ p) (y : ℝ) :
    ‖(1 + Complex.I * (y : ℂ)) ^ (p : ℂ)‖ ≤ (1 + |y|) ^ p := by
  have hre : 0 < (1 + Complex.I * (y : ℂ)).re := by simp
  have hne : (1 + Complex.I * (y : ℂ)) ≠ 0 := fun h => by rw [h] at hre; simp at hre
  rw [norm_cpow_ofReal hne p]
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp
  calc
    ‖(1 : ℂ) + Complex.I * (y : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := norm_add_le _ _
    _ = 1 + |y| := by simp [Complex.norm_real]

lemma integrableOn_exp_mul_rpow_mul_one_add {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (q : ℝ) (hq : 0 ≤ q) :
    IntegrableOn (fun y : ℝ => Real.exp (-a * y) * y ^ p * (1 + y) ^ q) (Ioi 0) := by
  have hgam1 : IntegrableOn (fun y : ℝ => Real.exp (-a * y) * y ^ p) (Ioi 0) := by
    have h0 := Real.GammaIntegral_convergent (show 0 < p + 1 by linarith)
    have hcomp : IntegrableOn (fun y : ℝ => Real.exp (-(a * y)) * (a * y) ^ (p + 1 - 1)) (Ioi 0) := by
      have := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
        (fun x : ℝ => Real.exp (-x) * x ^ (p + 1 - 1)) 0 ha).mpr (by simpa using h0)
      exact this
    have hscale : IntegrableOn (fun y : ℝ => a ^ (-p) * (Real.exp (-(a * y)) * (a * y) ^ (p + 1 - 1))) (Ioi 0) :=
      hcomp.const_mul (a ^ (-p))
    refine IntegrableOn.congr_fun hscale (fun y hy => ?_) measurableSet_Ioi
    simp only [add_sub_cancel_right]
    rw [Real.mul_rpow ha.le hy.le, ← mul_assoc, mul_comm (a ^ (-p)) _, mul_assoc, ← mul_assoc (a ^ (-p)),
      ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul, neg_mul]
  have hgam2 : IntegrableOn (fun y : ℝ => Real.exp (-a * y) * y ^ (p + q)) (Ioi 0) := by
    have h0 := Real.GammaIntegral_convergent (show 0 < p + q + 1 by linarith)
    have hcomp : IntegrableOn (fun y : ℝ => Real.exp (-(a * y)) * (a * y) ^ (p + q + 1 - 1)) (Ioi 0) :=
      (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
        (fun x : ℝ => Real.exp (-x) * x ^ (p + q + 1 - 1)) 0 ha).mpr (by simpa using h0)
    have hscale : IntegrableOn (fun y : ℝ => a ^ (-(p + q)) * (Real.exp (-(a * y)) * (a * y) ^ (p + q + 1 - 1))) (Ioi 0) :=
      hcomp.const_mul (a ^ (-(p + q)))
    refine IntegrableOn.congr_fun hscale (fun y hy => ?_) measurableSet_Ioi
    simp only [add_sub_cancel_right]
    rw [Real.mul_rpow ha.le hy.le, ← mul_assoc, mul_comm (a ^ (-(p + q))) _, mul_assoc,
      ← mul_assoc (a ^ (-(p + q))), ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul, neg_mul]
  have hdom : IntegrableOn (fun y : ℝ => (2 : ℝ) ^ q * (Real.exp (-a * y) * y ^ p + Real.exp (-a * y) * y ^ (p + q))) (Ioi 0) :=
    (hgam1.add hgam2).const_mul ((2 : ℝ) ^ q)
  refine hdom.mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    refine ((continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_id.rpow_const fun _ => Or.inr hp.le)).mul
      ((continuous_const.add continuous_id).rpow_const fun _ => Or.inr hq)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    have h1y_pos : 0 ≤ 1 + y := by linarith
    have hpre_nn : 0 ≤ Real.exp (-a * y) * y ^ p := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hy0.le _)
    rw [Real.norm_of_nonneg (mul_nonneg hpre_nn (Real.rpow_nonneg h1y_pos _))]
    have h1y : (1 + y) ^ q ≤ (2 : ℝ) ^ q * (1 + y ^ q) := by
      by_cases hy1 : y ≤ 1
      · calc (1 + y) ^ q ≤ (2 : ℝ) ^ q := Real.rpow_le_rpow h1y_pos (by linarith) hq
          _ = (2 : ℝ) ^ q * 1 := (mul_one _).symm
          _ ≤ (2 : ℝ) ^ q * (1 + y ^ q) := by gcongr; linarith [Real.rpow_nonneg hy0.le q]
      · push Not at hy1
        calc (1 + y) ^ q ≤ (2 * y) ^ q := Real.rpow_le_rpow h1y_pos (by linarith) hq
          _ = (2 : ℝ) ^ q * y ^ q := Real.mul_rpow (by norm_num) hy0.le
          _ ≤ (2 : ℝ) ^ q * (1 + y ^ q) := by gcongr; linarith
    have hy_add : y ^ p * y ^ q = y ^ (p + q) := (Real.rpow_add hy0 p q).symm
    calc
      Real.exp (-a * y) * y ^ p * (1 + y) ^ q
        ≤ Real.exp (-a * y) * y ^ p * ((2 : ℝ) ^ q * (1 + y ^ q)) := by gcongr
      _ = (2 : ℝ) ^ q * (Real.exp (-a * y) * y ^ p + Real.exp (-a * y) * (y ^ p * y ^ q)) := by ring
      _ = (2 : ℝ) ^ q * (Real.exp (-a * y) * y ^ p + Real.exp (-a * y) * y ^ (p + q)) := by rw [hy_add]

/-- Cauchy rectangle identity: Re H_α^{(1)}(z) = J_α(z) for all α > 1/2 and z > 0. -/
lemma hankelH1_re_eq_besselJ {α z : ℝ} (hα : 1 / 2 < α) (hz : 0 < z) :
    (hankelH1 α z).re = besselJ α z := by
  set p := α - 1 / 2
  have hp : 0 < p := by simp only [p]; linarith
  -- Holomorphic integrand Φ(w) = (1 - w)^p * (1 + w)^p * exp(I * z * w) on {Im w > 0}
  let Φ : ℂ → ℂ := fun w =>
    (1 - w) ^ (p : ℂ) * (1 + w) ^ (p : ℂ) * Complex.exp (Complex.I * (z : ℂ) * w)
  have hΦ_diff : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℂ Φ w := by
    intro w hw
    have h1m : 1 - w ∈ Complex.slitPlane := Or.inr (by simp; linarith)
    have h1p : 1 + w ∈ Complex.slitPlane := Or.inr (by simp; linarith)
    have hd1 : DifferentiableAt ℂ (fun s : ℂ => (1 - s) ^ (p : ℂ)) w :=
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow_const h1m
    have hd2 : DifferentiableAt ℂ (fun s : ℂ => (1 + s) ^ (p : ℂ)) w :=
      ((differentiableAt_const (1 : ℂ)).add differentiableAt_id).cpow_const h1p
    have hd3 : DifferentiableAt ℂ (fun s : ℂ => Complex.exp (Complex.I * (z : ℂ) * s)) w :=
      ((differentiableAt_const _).mul differentiableAt_id).cexp
    exact (hd1.mul hd2).mul hd3
  -- Rectangle identity for any 0 < δ < R
  have hrect : ∀ δ R : ℝ, 0 < δ → δ < R →
      (∫ u in (-1 : ℝ)..1, Φ ((u : ℂ) + (δ : ℂ) * Complex.I)) -
        (∫ u in (-1 : ℝ)..1, Φ ((u : ℂ) + (R : ℂ) * Complex.I)) +
        Complex.I * (∫ y in δ..R, Φ ((1 : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in δ..R, Φ ((-1 : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    intro δ R hδ hδR
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Φ
      ((-1 : ℂ) + (δ : ℂ) * Complex.I) ((1 : ℂ) + (R : ℂ) * Complex.I)
      (fun w hw => (hΦ_diff w (by
        have him := hw.2
        rw [uIcc_of_le (by simp; linarith : ((-1 : ℂ) + (δ : ℂ) * Complex.I).im ≤ ((1 : ℂ) + (R : ℂ) * Complex.I).im)] at him
        simp at him
        linarith)).differentiableWithinAt)
    simpa [smul_eq_mul] using h
  -- Symmetry Φ(-1 + y*I) = star (Φ(1 + y*I)) for y > 0
  have hconj : ∀ y : ℝ, 0 < y →
      Φ ((-1 : ℂ) + (y : ℂ) * Complex.I) = starRingEnd ℂ (Φ ((1 : ℂ) + (y : ℂ) * Complex.I)) := by
    intro y hy
    simp only [Φ, map_mul]
    have h1 : (1 : ℂ) - ((-1 : ℂ) + (y : ℂ) * Complex.I) = starRingEnd ℂ ((1 : ℂ) + ((1 : ℂ) + (y : ℂ) * Complex.I)) := by
      simp; ring
    have h2 : (1 : ℂ) + ((-1 : ℂ) + (y : ℂ) * Complex.I) = starRingEnd ℂ ((1 : ℂ) - ((1 : ℂ) + (y : ℂ) * Complex.I)) := by
      simp
    have harg1 : ((1 : ℂ) + ((1 : ℂ) + (y : ℂ) * Complex.I)).arg ≠ Real.pi := by
      intro h
      have := (Complex.arg_eq_pi_iff.mp h).2
      simp at this
      linarith
    have harg2 : ((1 : ℂ) - ((1 : ℂ) + (y : ℂ) * Complex.I)).arg ≠ Real.pi := by
      intro h
      have := (Complex.arg_eq_pi_iff.mp h).2
      simp at this
      linarith
    have hc1 : ((1 : ℂ) - ((-1 : ℂ) + (y : ℂ) * Complex.I)) ^ (p : ℂ) =
        starRingEnd ℂ (((1 : ℂ) + ((1 : ℂ) + (y : ℂ) * Complex.I)) ^ (p : ℂ)) := by
      rw [h1]
      have hcc := Complex.cpow_conj ((1 : ℂ) + ((1 : ℂ) + (y : ℂ) * Complex.I)) (p : ℂ) harg1
      have hcc' := congr_arg (starRingEnd ℂ) hcc
      simpa using hcc'.symm
    have hc2 : ((1 : ℂ) + ((-1 : ℂ) + (y : ℂ) * Complex.I)) ^ (p : ℂ) =
        starRingEnd ℂ (((1 : ℂ) - ((1 : ℂ) + (y : ℂ) * Complex.I)) ^ (p : ℂ)) := by
      rw [h2]
      have hcc := Complex.cpow_conj ((1 : ℂ) - ((1 : ℂ) + (y : ℂ) * Complex.I)) (p : ℂ) harg2
      have hcc' := congr_arg (starRingEnd ℂ) hcc
      simpa using hcc'.symm
    have hc3 : Complex.exp (Complex.I * (z : ℂ) * ((-1 : ℂ) + (y : ℂ) * Complex.I)) =
        starRingEnd ℂ (Complex.exp (Complex.I * (z : ℂ) * ((1 : ℂ) + (y : ℂ) * Complex.I))) := by
      rw [← Complex.exp_conj]
      congr 1; simp; ring
    rw [hc1, hc2, hc3]; ring
  -- Explicit evaluation of -I * Φ(1 + y*I) for y > 0
  have hright_eval : ∀ y : ℝ, 0 < y →
      -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I) =
        hankelPhase α z * ((Real.exp (-z * y) * (2 * y) ^ p : ℝ) : ℂ) *
          (1 + Complex.I * ((y / 2 : ℝ) : ℂ)) ^ (p : ℂ) := by
    intro y hy
    simp only [Φ, hankelPhase]
    have h1m : (1 : ℂ) - ((1 : ℂ) + (y : ℂ) * Complex.I) = (y : ℂ) * (-Complex.I) := by ring
    have h1p : (1 : ℂ) + ((1 : ℂ) + (y : ℂ) * Complex.I) = (2 : ℂ) * (1 + Complex.I * ((y / 2 : ℝ) : ℂ)) := by
      push_cast; ring
    -- Compute (y * (-I))^p = y^p * exp(-I * p * π/2)
    have hpow1 : ((y : ℂ) * (-Complex.I)) ^ (p : ℂ) =
        ((y ^ p : ℝ) : ℂ) * Complex.exp (-Complex.I * (p : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) := by
      have hne : (y : ℂ) * (-Complex.I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') (neg_ne_zero.mpr Complex.I_ne_zero)
      rw [Complex.cpow_def_of_ne_zero hne, Real.rpow_def_of_pos hy, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      have hlog : Complex.log ((y : ℂ) * (-Complex.I)) = ((Real.log y : ℝ) : ℂ) + ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        rw [Complex.log]
        congr 1
        · simp [abs_of_pos hy]
        · have harg : ((y : ℂ) * (-Complex.I)).arg = -(Real.pi / 2) := by
            rw [Complex.arg_real_mul (-Complex.I) hy, Complex.arg_neg_I]
          rw [harg]; push_cast; ring
      rw [hlog]; push_cast; ring
    -- Compute (2 * (1 + I*(y/2)))^p = 2^p * (1 + I*(y/2))^p
    have hpow2 : ((2 : ℂ) * (1 + Complex.I * ((y / 2 : ℝ) : ℂ))) ^ (p : ℂ) =
        (((2 : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * ((y / 2 : ℝ) : ℂ)) ^ (p : ℂ) := by
      have hne1 : (2 : ℂ) ≠ 0 := two_ne_zero
      have hre : 0 < (1 + Complex.I * ((y / 2 : ℝ) : ℂ)).re := by simp
      have hne2 : (1 + Complex.I * ((y / 2 : ℝ) : ℂ)) ≠ 0 := fun h => by rw [h] at hre; simp at hre
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hne1 hne2), Complex.cpow_def_of_ne_zero hne2,
        Real.rpow_def_of_pos two_pos, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      have hlog_mul : Complex.log ((2 : ℂ) * (1 + Complex.I * ((y / 2 : ℝ) : ℂ))) =
          ((Real.log 2 : ℝ) : ℂ) + Complex.log (1 + Complex.I * ((y / 2 : ℝ) : ℂ)) := by
        have harg2 : (2 : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg (by norm_num)
        have hmem := Complex.arg_mem_Ioc (1 + Complex.I * ((y / 2 : ℝ) : ℂ))
        have hadd := Complex.log_mul hne1 hne2 (by rw [harg2, zero_add]; exact hmem)
        rw [hadd, show Complex.log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) by
          exact (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm]
      rw [hlog_mul]; push_cast; ring
    have hnegI : -Complex.I = Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
      rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -(((Real.pi : ℂ) / 2) * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
      simp
    have hmul_rpow : (2 * y) ^ p = (2 : ℝ) ^ p * y ^ p := Real.mul_rpow (by norm_num) hy.le
    rw [h1m, h1p, hpow1, hpow2, hmul_rpow]
    have hexp_eq : Complex.exp (Complex.I * (z : ℂ) * ((1 : ℂ) + (y : ℂ) * Complex.I)) =
        Complex.exp (Complex.I * (z : ℂ)) * Complex.exp ((-(z * y) : ℝ) : ℂ) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [hexp_eq]
    have hphase_eq : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (p : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (z : ℂ)) =
        Complex.exp (Complex.I * ((z : ℂ) - ((α + 1 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      have : (α + 1 / 2 : ℝ) = p + 1 := by simp only [p]; ring
      rw [this]; push_cast; ring
    calc
      -Complex.I *
          (((y ^ p : ℝ) : ℂ) * Complex.exp (-Complex.I * (p : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
            ((((2 : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * ((y / 2 : ℝ) : ℂ)) ^ (p : ℂ)) *
            (Complex.exp (Complex.I * (z : ℂ)) * Complex.exp ((-(z * y) : ℝ) : ℂ)))
        = (Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (p : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (z : ℂ))) *
            (Complex.exp ((-(z * y) : ℝ) : ℂ) * ((((2 : ℝ) ^ p : ℝ) : ℂ) * ((y ^ p : ℝ) : ℂ))) *
            (1 + Complex.I * ((y / 2 : ℝ) : ℂ)) ^ (p : ℂ) := by
            rw [← hnegI]; ring
      _ = Complex.exp (Complex.I * ((z : ℂ) - ((α + 1 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ))) *
            ((Real.exp (-z * y) * ((2 : ℝ) ^ p * y ^ p) : ℝ) : ℂ) *
            (1 + Complex.I * ((y / 2 : ℝ) : ℂ)) ^ (p : ℂ) := by
            rw [hphase_eq, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
            simp [neg_mul]
  -- Integrability of vertical edge on Ioi 0
  have hint_vert : IntegrableOn (fun y : ℝ => -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I)) (Ioi 0) := by
    have hdom := (integrableOn_exp_mul_rpow_mul_one_add hp hz p hp.le).const_mul ((2 : ℝ) ^ p)
    refine hdom.mono' ?_ ?_
    · have hmeas : AEStronglyMeasurable
          (fun y : ℝ => hankelPhase α z * ((Real.exp (-z * y) * (2 * y) ^ p : ℝ) : ℂ) *
            (1 + Complex.I * ((y / 2 : ℝ) : ℂ)) ^ (p : ℂ)) (volume.restrict (Ioi 0)) := by
        refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
        intro y hy
        refine ContinuousAt.continuousWithinAt ?_
        have hre : 0 < (1 + Complex.I * ((y / 2 : ℝ) : ℂ)).re := by simp
        have hcp : ContinuousAt (fun s : ℝ => (1 + Complex.I * ((s / 2 : ℝ) : ℂ)) ^ (p : ℂ)) y := by
          have hg : Continuous (fun s : ℝ => (1 : ℂ) + Complex.I * ((s / 2 : ℝ) : ℂ)) :=
            continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const 2)))
          exact ContinuousAt.comp (g := fun w : ℂ => w ^ (p : ℂ))
            (continuousAt_cpow_const (Or.inl hre)) hg.continuousAt
        have hrp : ContinuousAt (fun s : ℝ => ((Real.exp (-z * s) * (2 * s) ^ p : ℝ) : ℂ)) y :=
          Complex.continuous_ofReal.continuousAt.comp
            ((Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)).mul
              ((continuousAt_const.mul continuousAt_id).rpow_const (Or.inr hp.le)))
        exact (continuousAt_const.mul hrp).mul hcp
      exact hmeas.congr (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using (hright_eval y hy).symm)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      rw [hright_eval y hy0, norm_mul, norm_mul]
      have hph : ‖hankelPhase α z‖ = 1 := by
        unfold hankelPhase
        rw [Complex.norm_exp]
        simp
      have hpre_nn : 0 ≤ Real.exp (-z * y) * (2 * y) ^ p :=
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _)
      rw [hph, one_mul, Complex.norm_real, Real.norm_of_nonneg hpre_nn]
      have hcp_le : ‖(1 + Complex.I * ((y / 2 : ℝ) : ℂ)) ^ (p : ℂ)‖ ≤ (1 + y) ^ p := by
        calc ‖(1 + Complex.I * ((y / 2 : ℝ) : ℂ)) ^ (p : ℂ)‖
            ≤ (1 + |y / 2|) ^ p := norm_one_add_I_mul_cpow_le hp.le (y / 2)
          _ ≤ (1 + y) ^ p := by
              rw [abs_of_pos (half_pos hy0)]
              exact Real.rpow_le_rpow (by linarith) (by linarith) hp.le
      have h2y : (2 * y) ^ p = (2 : ℝ) ^ p * y ^ p := Real.mul_rpow (by norm_num) hy0.le
      rw [h2y] at hpre_nn ⊢
      calc
        Real.exp (-z * y) * ((2 : ℝ) ^ p * y ^ p) * ‖(1 + Complex.I * ((y / 2 : ℝ) : ℂ)) ^ (p : ℂ)‖
          ≤ Real.exp (-z * y) * ((2 : ℝ) ^ p * y ^ p) * (1 + y) ^ p := by gcongr
        _ = (2 : ℝ) ^ p * (Real.exp (-z * y) * y ^ p * (1 + y) ^ p) := by ring
  -- Now pass to R → ∞ then δ → 0+ in hrect!
  have hrect_inf : ∀ δ : ℝ, 0 < δ →
      (∫ u in (-1 : ℝ)..1, Φ ((u : ℂ) + (δ : ℂ) * Complex.I)) =
        ((2 * (∫ y in Ioi δ, -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ) := by
    intro δ hδ
    -- For R > δ, rewrite hrect in terms of -I * Φ(1 + y*I) and its conjugate
    have hstep : ∀ R : ℝ, δ < R →
        (∫ u in (-1 : ℝ)..1, Φ ((u : ℂ) + (δ : ℂ) * Complex.I)) -
          (∫ u in (-1 : ℝ)..1, Φ ((u : ℂ) + (R : ℂ) * Complex.I)) =
        ((2 * (∫ y in δ..R, -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ) := by
      intro R hδR
      have hr := hrect δ R hδ hδR
      have hleft_eq : Complex.I * (∫ y in δ..R, Φ ((-1 : ℂ) + (y : ℂ) * Complex.I)) =
          starRingEnd ℂ (∫ y in δ..R, -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I)) := by
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hδR.le,
          intervalIntegral.integral_of_le hδR.le, ← integral_conj]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
        rw [hconj y (lt_of_lt_of_le hδ hy.1.le)]
        simp
      have hright_eq : -(Complex.I * (∫ y in δ..R, Φ ((1 : ℂ) + (y : ℂ) * Complex.I))) =
          ∫ y in δ..R, -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun y _ => by ring
      have hsum_conj : ∀ w : ℂ, w + starRingEnd ℂ w = ((2 * w.re : ℝ) : ℂ) := by
        intro w
        apply Complex.ext
        · simp; ring
        · simp
      calc
        (∫ u in (-1 : ℝ)..1, Φ ((u : ℂ) + (δ : ℂ) * Complex.I)) -
            (∫ u in (-1 : ℝ)..1, Φ ((u : ℂ) + (R : ℂ) * Complex.I))
          = -(Complex.I * (∫ y in δ..R, Φ ((1 : ℂ) + (y : ℂ) * Complex.I))) +
              Complex.I * (∫ y in δ..R, Φ ((-1 : ℂ) + (y : ℂ) * Complex.I)) := by
              linear_combination hr
        _ = (∫ y in δ..R, -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I)) +
              starRingEnd ℂ (∫ y in δ..R, -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I)) := by
              rw [hright_eq, hleft_eq]
        _ = ((2 * (∫ y in δ..R, -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ) :=
              hsum_conj _
    -- Top edge → 0 as R → ∞
    have htop_lim : Tendsto (fun R : ℝ => ∫ u in (-1 : ℝ)..1, Φ ((u : ℂ) + (R : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      have hdom_lim : Tendsto (fun R : ℝ => 2 * (2 + R) ^ (2 * p) * Real.exp (-z * R)) atTop (𝓝 0) := by
        -- Rewrite as C * (2+R)^(2p) * exp(-z*(2+R)) → 0 using Real.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
        have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * p) z hz
        have h2 := h1.comp (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id)
        have h3 := h2.const_mul (2 * Real.exp (2 * z))
        rw [mul_zero] at h3
        refine h3.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        simp only [Function.comp_apply, id_eq]
        rw [show -z * (2 + R) = -(2 * z) + (-z * R) by ring, Real.exp_add]
        have : Real.exp (2 * z) * Real.exp (-(2 * z)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linear_combination (2 * (2 + R) ^ (2 * p) * Real.exp (-z * R)) * this
      refine squeeze_zero_norm' ?_ hdom_lim
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hpt : ∀ u ∈ Ioc (-1 : ℝ) 1,
          ‖Φ ((u : ℂ) + (R : ℂ) * Complex.I)‖ ≤ (2 + R) ^ (2 * p) * Real.exp (-z * R) := by
        intro u hu
        simp only [Φ, norm_mul]
        have h1m : ‖(1 - ((u : ℂ) + (R : ℂ) * Complex.I)) ^ (p : ℂ)‖ ≤ (2 + R) ^ p := by
          have hne : (1 - ((u : ℂ) + (R : ℂ) * Complex.I)) ≠ 0 := by
            intro h; have := congr_arg Complex.im h; simp at this; linarith
          rw [norm_cpow_ofReal hne p]
          refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
          calc
            ‖(1 : ℂ) - ((u : ℂ) + (R : ℂ) * Complex.I)‖
              = ‖((1 - u : ℝ) : ℂ) + (-R : ℝ) * Complex.I‖ := by congr 1; push_cast; ring
            _ ≤ ‖((1 - u : ℝ) : ℂ)‖ + ‖(-R : ℝ) * Complex.I‖ := norm_add_le _ _
            _ = |1 - u| + |R| := by
                rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]; simp
            _ ≤ 2 + R := by rw [abs_of_pos hR, abs_of_nonneg (by linarith [hu.2])]; linarith [hu.1]
        have h1p : ‖(1 + ((u : ℂ) + (R : ℂ) * Complex.I)) ^ (p : ℂ)‖ ≤ (2 + R) ^ p := by
          have hne : (1 + ((u : ℂ) + (R : ℂ) * Complex.I)) ≠ 0 := by
            intro h; have := congr_arg Complex.im h; simp at this; linarith
          rw [norm_cpow_ofReal hne p]
          refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
          calc
            ‖(1 : ℂ) + ((u : ℂ) + (R : ℂ) * Complex.I)‖
              = ‖((1 + u : ℝ) : ℂ) + (R : ℝ) * Complex.I‖ := by congr 1; push_cast; ring
            _ ≤ ‖((1 + u : ℝ) : ℂ)‖ + ‖(R : ℝ) * Complex.I‖ := norm_add_le _ _
            _ = |1 + u| + |R| := by
                rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]; simp
            _ ≤ 2 + R := by rw [abs_of_pos hR, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
        have hexp : ‖Complex.exp (Complex.I * (z : ℂ) * ((u : ℂ) + (R : ℂ) * Complex.I))‖ = Real.exp (-z * R) := by
          rw [Complex.norm_exp]; congr 1; simp
        rw [hexp]
        have hpp : (2 + R) ^ p * (2 + R) ^ p = (2 + R) ^ (2 * p) := by
          rw [← Real.rpow_add (by linarith)]; congr 1; ring
        calc
          ‖(1 - ((u : ℂ) + (R : ℂ) * Complex.I)) ^ (p : ℂ)‖ *
              ‖(1 + ((u : ℂ) + (R : ℂ) * Complex.I)) ^ (p : ℂ)‖ * Real.exp (-z * R)
            ≤ (2 + R) ^ p * (2 + R) ^ p * Real.exp (-z * R) := by gcongr
          _ = (2 + R) ^ (2 * p) * Real.exp (-z * R) := by rw [hpp]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
        (C := (2 + R) ^ (2 * p) * Real.exp (-z * R)) fun u hu => by
          rw [uIoc_of_le (by norm_num)] at hu; exact hpt u hu
      have hlen : |(1 : ℝ) - (-1 : ℝ)| = 2 := by norm_num
      rw [hlen] at hnorm
      linarith [show (2 + R) ^ (2 * p) * Real.exp (-z * R) * 2 = 2 * (2 + R) ^ (2 * p) * Real.exp (-z * R) by ring]
    -- Right-hand side → 2 * Re ∫_{Ioi δ} as R → ∞
    have hrhs_lim : Tendsto
        (fun R : ℝ => ((2 * (∫ y in δ..R, -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ))
        atTop (𝓝 ((2 * (∫ y in Ioi δ, -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ)) := by
      have hint_δ : IntegrableOn (fun y : ℝ => -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I)) (Ioi δ) :=
        hint_vert.mono_set (Ioi_subset_Ioi hδ.le)
      have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi δ hint_δ tendsto_id
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((continuous_const_mul (2 : ℝ)).continuousAt.tendsto.comp
          (Complex.continuous_re.continuousAt.tendsto.comp hlim))
    have hlhs_lim : Tendsto
        (fun R : ℝ => (∫ u in (-1 : ℝ)..1, Φ ((u : ℂ) + (δ : ℂ) * Complex.I)) -
          (∫ u in (-1 : ℝ)..1, Φ ((u : ℂ) + (R : ℂ) * Complex.I)))
        atTop (𝓝 (∫ u in (-1 : ℝ)..1, Φ ((u : ℂ) + (δ : ℂ) * Complex.I))) := by
      simpa using tendsto_const_nhds.sub htop_lim
    refine tendsto_nhds_unique hlhs_lim ?_
    refine hrhs_lim.congr' ?_
    filter_upwards [eventually_gt_atTop δ] with R hR using (hstep R hR).symm
  -- Now let δ → 0+ in hrect_inf!
  have hlim_zero : (∫ u in Ioo (-1 : ℝ) 1, (((1 - u ^ 2) ^ p : ℝ) : ℂ) * Complex.exp (Complex.I * (z : ℂ) * (u : ℂ))) =
      ((2 * (∫ y in Ioi (0 : ℝ), -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ) := by
    -- LHS limit as δ → 0+ via Dominated Convergence on Ioo (-1) 1
    have hlhs_δ : Tendsto (fun δ : ℝ => ∫ u in (-1 : ℝ)..1, Φ ((u : ℂ) + (δ : ℂ) * Complex.I))
        (𝓝[>] 0)
        (𝓝 (∫ u in Ioo (-1 : ℝ) 1, (((1 - u ^ 2) ^ p : ℝ) : ℂ) * Complex.exp (Complex.I * (z : ℂ) * (u : ℂ)))) := by
      have heq_ioo : ∀ δ : ℝ, (∫ u in (-1 : ℝ)..1, Φ ((u : ℂ) + (δ : ℂ) * Complex.I)) =
          ∫ u in Ioo (-1 : ℝ) 1, Φ ((u : ℂ) + (δ : ℂ) * Complex.I) := fun δ => by
        rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
      simp_rw [heq_ioo]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (3 : ℝ) ^ (2 * p))
        ?_ ?_ (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        have hδ0 : 0 < δ := hδ
        refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
        intro u _
        have hg : Continuous (fun t : ℝ => (t : ℂ) + (δ : ℂ) * Complex.I) :=
          Complex.continuous_ofReal.add continuous_const
        have hcomp : ContinuousAt (fun t : ℝ => Φ ((t : ℂ) + (δ : ℂ) * Complex.I)) u :=
          ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + (δ : ℂ) * Complex.I) (g := Φ)
            (hΦ_diff ((u : ℂ) + (δ : ℂ) * Complex.I) (by simp; exact hδ0)).continuousAt hg.continuousAt
        exact hcomp.continuousWithinAt
      · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with δ hδ
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        simp only [Φ, norm_mul]
        have h1m : ‖(1 - ((u : ℂ) + (δ : ℂ) * Complex.I)) ^ (p : ℂ)‖ ≤ (3 : ℝ) ^ p := by
          have hne : (1 - ((u : ℂ) + (δ : ℂ) * Complex.I)) ≠ 0 := by
            intro h; have := congr_arg Complex.im h; simp at this; linarith [hδ.1]
          rw [norm_cpow_ofReal hne p]
          refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
          calc
            ‖(1 : ℂ) - ((u : ℂ) + (δ : ℂ) * Complex.I)‖
              = ‖((1 - u : ℝ) : ℂ) + (-δ : ℝ) * Complex.I‖ := by congr 1; push_cast; ring
            _ ≤ ‖((1 - u : ℝ) : ℂ)‖ + ‖(-δ : ℝ) * Complex.I‖ := norm_add_le _ _
            _ = |1 - u| + |δ| := by
                rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]; simp
            _ ≤ 3 := by rw [abs_of_pos hδ.1, abs_of_nonneg (by linarith [hu.2])]; linarith [hu.1, hδ.2]
        have h1p : ‖(1 + ((u : ℂ) + (δ : ℂ) * Complex.I)) ^ (p : ℂ)‖ ≤ (3 : ℝ) ^ p := by
          have hne : (1 + ((u : ℂ) + (δ : ℂ) * Complex.I)) ≠ 0 := by
            intro h; have := congr_arg Complex.im h; simp at this; linarith [hδ.1]
          rw [norm_cpow_ofReal hne p]
          refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
          calc
            ‖(1 : ℂ) + ((u : ℂ) + (δ : ℂ) * Complex.I)‖
              = ‖((1 + u : ℝ) : ℂ) + (δ : ℝ) * Complex.I‖ := by congr 1; push_cast; ring
            _ ≤ ‖((1 + u : ℝ) : ℂ)‖ + ‖(δ : ℝ) * Complex.I‖ := norm_add_le _ _
            _ = |1 + u| + |δ| := by
                rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]; simp
            _ ≤ 3 := by rw [abs_of_pos hδ.1, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2, hδ.2]
        have hexp : ‖Complex.exp (Complex.I * (z : ℂ) * ((u : ℂ) + (δ : ℂ) * Complex.I))‖ ≤ 1 := by
          rw [Complex.norm_exp]
          have hre : (Complex.I * (z : ℂ) * ((u : ℂ) + (δ : ℂ) * Complex.I)).re = -(z * δ) := by simp
          rw [hre]; exact Real.exp_le_one_iff.mpr (by nlinarith [hδ.1])
        have hpp : (3 : ℝ) ^ p * (3 : ℝ) ^ p = (3 : ℝ) ^ (2 * p) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        calc
          ‖(1 - ((u : ℂ) + (δ : ℂ) * Complex.I)) ^ (p : ℂ)‖ *
              ‖(1 + ((u : ℂ) + (δ : ℂ) * Complex.I)) ^ (p : ℂ)‖ *
              ‖Complex.exp (Complex.I * (z : ℂ) * ((u : ℂ) + (δ : ℂ) * Complex.I))‖
            ≤ (3 : ℝ) ^ p * (3 : ℝ) ^ p * 1 := by gcongr
          _ = (3 : ℝ) ^ (2 * p) := by rw [mul_one, hpp]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have h1m_pos : 0 < 1 - u := by linarith [hu.2]
        have h1p_pos : 0 < 1 + u := by linarith [hu.1]
        have h1m_slit : (1 - (u : ℂ)) ∈ Complex.slitPlane := Or.inl (by simp; linarith [hu.2])
        have h1p_slit : (1 + (u : ℂ)) ∈ Complex.slitPlane := Or.inl (by simp; linarith [hu.1])
        have hc1 : ContinuousAt (fun δ : ℝ => (1 - ((u : ℂ) + (δ : ℂ) * Complex.I)) ^ (p : ℂ)) 0 :=
          (continuousAt_cpow_const (by simpa using h1m_slit)).comp
            (continuousAt_const.sub (continuousAt_const.add
              (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)))
        have hc2 : ContinuousAt (fun δ : ℝ => (1 + ((u : ℂ) + (δ : ℂ) * Complex.I)) ^ (p : ℂ)) 0 :=
          (continuousAt_cpow_const (by simpa using h1p_slit)).comp
            (continuousAt_const.add (continuousAt_const.add
              (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)))
        have hc3 : ContinuousAt (fun δ : ℝ => Complex.exp (Complex.I * (z : ℂ) * ((u : ℂ) + (δ : ℂ) * Complex.I))) 0 :=
          Complex.continuous_exp.continuousAt.comp
            (continuousAt_const.mul (continuousAt_const.add
              (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)))
        have hct := ((hc1.mul hc2).mul hc3).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        have hval : (1 - ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) ^ (p : ℂ) *
            (1 + ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) ^ (p : ℂ) *
            Complex.exp (Complex.I * (z : ℂ) * ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) =
            (((1 - u ^ 2) ^ p : ℝ) : ℂ) * Complex.exp (Complex.I * (z : ℂ) * (u : ℂ)) := by
          simp only [Complex.ofReal_zero, zero_mul, add_zero]
          have hprod : (1 - (u : ℂ)) ^ (p : ℂ) * (1 + (u : ℂ)) ^ (p : ℂ) = (((1 - u ^ 2) ^ p : ℝ) : ℂ) := by
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add,
              ← Complex.ofReal_cpow h1m_pos.le, ← Complex.ofReal_cpow h1p_pos.le,
              ← Complex.ofReal_mul, ← Real.mul_rpow h1m_pos.le h1p_pos.le]
            congr 2; ring
          rw [hprod]
        have hct0 : Tendsto (fun δ : ℝ => Φ ((u : ℂ) + (δ : ℂ) * Complex.I)) (𝓝[>] 0)
            (𝓝 ((1 - ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) ^ (p : ℂ) *
              (1 + ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) ^ (p : ℂ) *
              Complex.exp (Complex.I * (z : ℂ) * ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)))) := hct
        rwa [hval] at hct0
    -- RHS limit as δ → 0+ via Dominated Convergence on Ioi 0 (indicator of Ioi δ → indicator of Ioi 0)
    have hrhs_δ : Tendsto
        (fun δ : ℝ => ((2 * (∫ y in Ioi δ, -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ))
        (𝓝[>] 0)
        (𝓝 ((2 * (∫ y in Ioi (0 : ℝ), -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ)) := by
      have hint_lim : Tendsto
          (fun δ : ℝ => ∫ y in Ioi δ, -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I))
          (𝓝[>] 0)
          (𝓝 (∫ y in Ioi (0 : ℝ), -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I))) := by
        have hrew : ∀ δ : ℝ, 0 < δ →
            (∫ y in Ioi δ, -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I)) =
              ∫ y in Ioi (0 : ℝ), Set.indicator (Ioi δ) (fun y => -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I)) y := by
          intro δ hδ
          rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi,
            Set.inter_eq_right.mpr (Ioi_subset_Ioi hδ.le)]
        refine (MeasureTheory.tendsto_integral_filter_of_dominated_convergence
            (F := fun (δ : ℝ) (y : ℝ) => Set.indicator (Ioi δ) (fun y => -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I)) y)
            (fun y : ℝ => ‖-Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I)‖)
            ?_ ?_ hint_vert.norm ?_).congr' ?_
        · exact Eventually.of_forall fun δ => hint_vert.aestronglyMeasurable.indicator measurableSet_Ioi
        · exact Eventually.of_forall fun δ => Eventually.of_forall fun y => by
            by_cases hy : y ∈ Ioi δ <;> simp [hy]
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          have hmem : Ioo (0 : ℝ) y ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hy
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hmem] with δ hδ
          simp [Set.indicator_of_mem (show y ∈ Ioi δ from hδ.2)]
        · filter_upwards [self_mem_nhdsWithin] with δ hδ using (hrew δ hδ).symm
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((continuous_const_mul (2 : ℝ)).continuousAt.tendsto.comp
          (Complex.continuous_re.continuousAt.tendsto.comp hint_lim))
    refine tendsto_nhds_unique hlhs_δ ?_
    refine hrhs_δ.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ using (hrect_inf δ hδ).symm
  -- Take real parts of hlim_zero and substitute t = z * y!
  have hre := congr_arg Complex.re hlim_zero
  simp only [Complex.ofReal_re] at hre
  have hlhs_re : (∫ u in Ioo (-1 : ℝ) 1, (((1 - u ^ 2) ^ p : ℝ) : ℂ) * Complex.exp (Complex.I * (z : ℂ) * (u : ℂ))).re =
      ∫ u in Ioo (-1 : ℝ) 1, (1 - u ^ 2) ^ p * Real.cos (z * u) := by
    have hint_c : IntegrableOn
        (fun u : ℝ => (((1 - u ^ 2) ^ p : ℝ) : ℂ) * Complex.exp (Complex.I * (z : ℂ) * (u : ℂ)))
        (Ioo (-1 : ℝ) 1) := by
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono' ?_ ?_
      · refine Continuous.aestronglyMeasurable ?_
        refine Continuous.mul ?_ (by fun_prop)
        exact Complex.continuous_ofReal.comp
          (Continuous.rpow_const (continuous_const.sub (continuous_pow 2)) fun _ => Or.inr hp.le)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _),
          Complex.norm_exp]
        have hre0 : (Complex.I * (z : ℂ) * (u : ℂ)).re = 0 := by simp
        rw [hre0, Real.exp_zero, mul_one]
        exact Real.rpow_le_one (by nlinarith [hu.1, hu.2]) (by nlinarith [sq_nonneg u]) hp.le
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hexp_re : (Complex.exp (Complex.I * (z : ℂ) * (u : ℂ))).re = Real.cos (z * u) := by
      rw [show Complex.I * (z : ℂ) * (u : ℂ) = ((z * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      ring
    rw [hexp_re]
  -- Evaluate the vertical integral via substitution t = z * y
  have hvert_sub : (∫ y in Ioi (0 : ℝ), -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I)) =
      (((2 : ℝ) ^ p * z ^ (-(p + 1)) : ℝ) : ℂ) * hankelPhase α z *
        ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
          (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ) := by
    have hcongr : (∫ y in Ioi (0 : ℝ), -Complex.I * Φ ((1 : ℂ) + (y : ℂ) * Complex.I)) =
        hankelPhase α z * ∫ y in Ioi (0 : ℝ),
          ((Real.exp (-z * y) * (2 * y) ^ p : ℝ) : ℂ) *
            (1 + Complex.I * ((y / 2 : ℝ) : ℂ)) ^ (p : ℂ) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      rw [hright_eval y hy]; ring
    rw [hcongr]
    have hchg := MeasureTheory.integral_comp_mul_left_Ioi
      (fun t : ℝ => ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
        (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ)) (0 : ℝ) hz
    simp only [mul_zero] at hchg
    have hinv_z : (z⁻¹ : ℝ) • ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
          (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ) =
        ∫ y in Ioi (0 : ℝ), ((Real.exp (-(z * y)) * (z * y) ^ p : ℝ) : ℂ) *
          (1 + Complex.I * (((z * y) / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ) := hchg.symm
    have hfactor : ∫ y in Ioi (0 : ℝ),
          ((Real.exp (-z * y) * (2 * y) ^ p : ℝ) : ℂ) *
            (1 + Complex.I * ((y / 2 : ℝ) : ℂ)) ^ (p : ℂ) =
        (((2 : ℝ) ^ p * z ^ (-p) : ℝ) : ℂ) *
          ∫ y in Ioi (0 : ℝ), ((Real.exp (-(z * y)) * (z * y) ^ p : ℝ) : ℂ) *
            (1 + Complex.I * (((z * y) / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have hdiv : z * y / (2 * z) = y / 2 := by field_simp [hz.ne']
      have hpow_y : (2 : ℝ) ^ p * z ^ (-p) * (z * y) ^ p = (2 * y) ^ p := by
        rw [Real.mul_rpow hz.le hy.le, Real.mul_rpow (by norm_num) hy.le]
        have hz0 : z ^ (-p) * z ^ p = 1 := by
          rw [← Real.rpow_add hz, neg_add_cancel, Real.rpow_zero]
        calc
          (2 : ℝ) ^ p * z ^ (-p) * (z ^ p * y ^ p) = (2 : ℝ) ^ p * (z ^ (-p) * z ^ p) * y ^ p := by ring
          _ = (2 : ℝ) ^ p * y ^ p := by rw [hz0, mul_one]
      rw [hdiv, neg_mul, ← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      rw [show Real.exp (-(z * y)) * (2 * y) ^ p =
          (2 : ℝ) ^ p * z ^ (-p) * (Real.exp (-(z * y)) * (z * y) ^ p) by
            rw [← hpow_y]; ring]
    rw [hfactor, ← hinv_z, Complex.real_smul]
    have hzp : (2 : ℝ) ^ p * z ^ (-p) * z⁻¹ = (2 : ℝ) ^ p * z ^ (-(p + 1)) := by
      rw [show -(p + 1) = -p + (-1) by ring, Real.rpow_add hz, Real.rpow_neg_one]; ring
    calc
      hankelPhase α z * ((((2 : ℝ) ^ p * z ^ (-p) : ℝ) : ℂ) * (((z⁻¹ : ℝ) : ℂ) *
          ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
            (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ)))
        = (((2 : ℝ) ^ p * z ^ (-p) * z⁻¹ : ℝ) : ℂ) * hankelPhase α z *
            ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
              (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ) := by push_cast; ring
      _ = (((2 : ℝ) ^ p * z ^ (-(p + 1)) : ℝ) : ℂ) * hankelPhase α z *
            ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
              (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ) := by rw [hzp]
  -- Combine Poisson's integral with hre and hvert_sub!
  rw [besselJ_eq_poisson hα hz, ← hlhs_re, hre, hvert_sub]
  unfold hankelH1
  set I0 : ℂ := hankelPhase α z *
    ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ (α - 1 / 2) : ℝ) : ℂ) *
      (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ ((α - 1 / 2 : ℝ) : ℂ)
  have hre_mul : ∀ (c : ℝ) (w : ℂ), ((c : ℂ) * w).re = c * w.re := by
    intro c w; simp
  have h1 : (((Real.sqrt (2 / (Real.pi * z)) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ) * hankelPhase α z *
      ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ (α - 1 / 2) : ℝ) : ℂ) *
        (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ ((α - 1 / 2 : ℝ) : ℂ)).re =
      (Real.sqrt (2 / (Real.pi * z)) / Real.Gamma (α + 1 / 2)) * I0.re := by
    rw [mul_assoc, hre_mul]
  have h2 : ((((2 : ℝ) ^ p * z ^ (-(p + 1)) : ℝ) : ℂ) * hankelPhase α z *
      ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
        (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ)).re =
      ((2 : ℝ) ^ p * z ^ (-(p + 1))) * I0.re := by
    rw [mul_assoc, hre_mul]
  rw [h1, h2]
  have hpref : (z / 2) ^ α / (Real.Gamma (α + 1 / 2) * Real.sqrt Real.pi) *
      (2 * ((2 : ℝ) ^ p * z ^ (-(p + 1)))) =
      Real.sqrt (2 / (Real.pi * z)) / Real.Gamma (α + 1 / 2) := by
    have h2pow : (2 : ℝ) ^ α = (2 : ℝ) ^ p * Real.sqrt 2 := by
      have : α = p + 1 / 2 := by simp only [p]; ring
      rw [this, Real.rpow_add two_pos, Real.sqrt_eq_rpow]
    have hzpow : z ^ α * z ^ (-(p + 1)) = (Real.sqrt z)⁻¹ := by
      rw [← Real.rpow_add hz, show α + -(p + 1) = -(1 / 2 : ℝ) by simp only [p]; ring,
        Real.rpow_neg hz.le, Real.sqrt_eq_rpow]
    rw [Real.div_rpow hz.le two_pos.le, h2pow, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul Real.pi_pos.le z]
    have hga_ne : Real.Gamma (α + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hz_ne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
    have h2p_ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos two_pos p).ne'
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hsq2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
    calc
      z ^ α / ((2 : ℝ) ^ p * Real.sqrt 2) / (Real.Gamma (α + 1 / 2) * Real.sqrt Real.pi) *
          (2 * ((2 : ℝ) ^ p * z ^ (-(p + 1))))
        = (z ^ α * z ^ (-(p + 1))) * (2 / Real.sqrt 2) / (Real.Gamma (α + 1 / 2) * Real.sqrt Real.pi) := by
            field_simp [hga_ne, hpi_ne, h2p_ne, hsq2_ne]
      _ = (Real.sqrt z)⁻¹ * Real.sqrt 2 / (Real.Gamma (α + 1 / 2) * Real.sqrt Real.pi) := by
            rw [hzpow, show (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 by
              rw [div_eq_iff hsq2_ne, hsq2_sq]]
      _ = Real.sqrt 2 / (Real.sqrt Real.pi * Real.sqrt z) / Real.Gamma (α + 1 / 2) := by
            field_simp [hga_ne, hpi_ne, hz_ne]
  rw [← hpref]
  ring

/-! ### Section 3b: Bessel ODE, global/large-z bounds, Wronskian, and small-z limits for α > 1/2 -/

lemma hasDerivAt_re_of_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t).re) f'.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf

lemma hasDerivAt_im_of_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t).im) f'.im x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf

noncomputable def hankelC (α : ℝ) : ℂ :=
  (((2 : ℝ) ^ (α + 1) / (Real.sqrt Real.pi * Real.Gamma (α + 1 / 2)) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((α + 1 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ))

noncomputable def hankelG (p z : ℝ) : ℂ :=
  ∫ s in Ioi (0 : ℝ),
    Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
      (((s : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)

noncomputable def hankelGD1 (p z : ℝ) : ℂ :=
  ∫ s in Ioi (0 : ℝ),
    Complex.I * (1 + 2 * Complex.I * (s : ℂ)) *
      Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
      (((s : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)

noncomputable def hankelGD2 (p z : ℝ) : ℂ :=
  ∫ s in Ioi (0 : ℝ),
    (Complex.I * (1 + 2 * Complex.I * (s : ℂ))) ^ 2 *
      Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
      (((s : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)

noncomputable def hankelH1D1 (α z : ℝ) : ℂ :=
  hankelC α *
    (((α * z ^ (α - 1) : ℝ) : ℂ) * hankelG (α - 1 / 2) z +
      ((z ^ α : ℝ) : ℂ) * hankelGD1 (α - 1 / 2) z)

noncomputable def besselJD1 (α z : ℝ) : ℝ :=
  (hankelH1D1 α z).re

noncomputable def besselYD1 (α z : ℝ) : ℝ :=
  (hankelH1D1 α z).im

lemma hankelH1_eq_hankelG {α z : ℝ} (hα : 1 / 2 < α) (hz : 0 < z) :
    hankelH1 α z = hankelC α * ((z ^ α : ℝ) : ℂ) * hankelG (α - 1 / 2) z := by
  set p := α - 1 / 2
  have hp : 0 < p := by simp only [p]; linarith
  have h2z : 0 < 2 * z := by linarith
  unfold hankelH1 hankelC hankelG
  have hchg := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ => ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
      (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ)) (0 : ℝ) h2z
  simp only [mul_zero] at hchg
  have hint_eq : ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
        (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ) =
      (((2 * z) ^ (p + 1) : ℝ) : ℂ) *
        ∫ s in Ioi (0 : ℝ), ((Real.exp (-(2 * z * s)) * s ^ p : ℝ) : ℂ) *
          (1 + Complex.I * (s : ℂ)) ^ (p : ℂ) := by
    have h1 : ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
          (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ) =
        ((2 * z : ℝ) : ℂ) * ∫ s in Ioi (0 : ℝ),
          ((Real.exp (-(2 * z * s)) * (2 * z * s) ^ p : ℝ) : ℂ) *
            (1 + Complex.I * (((2 * z * s) / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ) := by
      rw [hchg, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ h2z.ne', Complex.ofReal_one, one_mul]
    rw [h1, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hdiv : 2 * z * s / (2 * z) = s := mul_div_cancel_left₀ s h2z.ne'
    have hpow : (2 * z) * (2 * z * s) ^ p = (2 * z) ^ (p + 1) * s ^ p := by
      rw [Real.mul_rpow h2z.le hs.le, Real.rpow_add_one h2z.ne']; ring
    rw [hdiv, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 2
    rw [show (2 * z) * (Real.exp (-(2 * z * s)) * (2 * z * s) ^ p) =
        Real.exp (-(2 * z * s)) * ((2 * z) * (2 * z * s) ^ p) by ring, hpow]
    ring
  rw [hint_eq]
  -- Move exp(I * z) into the integral!
  have hphase_split : hankelPhase α z =
      Complex.exp (-Complex.I * ((α + 1 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (z : ℂ)) := by
    unfold hankelPhase
    rw [← Complex.exp_add]; congr 1; ring
  have hmove : Complex.exp (Complex.I * (z : ℂ)) *
      ∫ s in Ioi (0 : ℝ), ((Real.exp (-(2 * z * s)) * s ^ p : ℝ) : ℂ) *
        (1 + Complex.I * (s : ℂ)) ^ (p : ℂ) =
      ∫ s in Ioi (0 : ℝ),
        Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
          (((s : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    have hexp : Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) =
        Complex.exp (Complex.I * (z : ℂ)) * ((Real.exp (-(2 * z * s)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [hexp, Complex.ofReal_mul]; ring
  have hreal_pref : Real.sqrt (2 / (Real.pi * z)) / Real.Gamma (α + 1 / 2) * (2 * z) ^ (p + 1) =
      (2 : ℝ) ^ (α + 1) / (Real.sqrt Real.pi * Real.Gamma (α + 1 / 2)) * z ^ α := by
    have hp1 : p + 1 = α + 1 / 2 := by simp only [p]; ring
    rw [hp1, Real.mul_rpow two_pos.le hz.le, Real.sqrt_div two_pos.le, Real.sqrt_mul Real.pi_pos.le z]
    have h2 : Real.sqrt 2 * (2 : ℝ) ^ (α + 1 / 2) = (2 : ℝ) ^ (α + 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add two_pos]; congr 1; ring
    have hz' : (Real.sqrt z)⁻¹ * z ^ (α + 1 / 2) = z ^ α := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hz.le, ← Real.rpow_add hz]; congr 1; ring
    have hga_ne : Real.Gamma (α + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hz_ne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
    calc
      Real.sqrt 2 / (Real.sqrt Real.pi * Real.sqrt z) / Real.Gamma (α + 1 / 2) *
          ((2 : ℝ) ^ (α + 1 / 2) * z ^ (α + 1 / 2))
        = (Real.sqrt 2 * (2 : ℝ) ^ (α + 1 / 2)) / (Real.sqrt Real.pi * Real.Gamma (α + 1 / 2)) *
            ((Real.sqrt z)⁻¹ * z ^ (α + 1 / 2)) := by field_simp [hga_ne, hpi_ne, hz_ne]
      _ = (2 : ℝ) ^ (α + 1) / (Real.sqrt Real.pi * Real.Gamma (α + 1 / 2)) * z ^ α := by
            rw [h2, hz']
  rw [hphase_split]
  calc
    ((Real.sqrt (2 / (Real.pi * z)) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((α + 1 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (z : ℂ))) *
        ((((2 * z) ^ (p + 1) : ℝ) : ℂ) *
          ∫ s in Ioi (0 : ℝ), ((Real.exp (-(2 * z * s)) * s ^ p : ℝ) : ℂ) *
            (1 + Complex.I * (s : ℂ)) ^ (p : ℂ))
      = ((Real.sqrt (2 / (Real.pi * z)) / Real.Gamma (α + 1 / 2) * (2 * z) ^ (p + 1) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((α + 1 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (z : ℂ)) *
            ∫ s in Ioi (0 : ℝ), ((Real.exp (-(2 * z * s)) * s ^ p : ℝ) : ℂ) *
              (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)) := by push_cast; ring
    _ = (((2 : ℝ) ^ (α + 1) / (Real.sqrt Real.pi * Real.Gamma (α + 1 / 2)) * z ^ α : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((α + 1 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
          ∫ s in Ioi (0 : ℝ),
            Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
              (((s : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ) := by
          rw [hreal_pref, hmove]
    _ = (((2 : ℝ) ^ (α + 1) / (Real.sqrt Real.pi * Real.Gamma (α + 1 / 2)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((α + 1 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
          ((z ^ α : ℝ) : ℂ) *
          ∫ s in Ioi (0 : ℝ),
            Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
              (((s : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ) := by push_cast; ring

lemma norm_hankel_kernel_le {p : ℝ} (hp : 0 < p) (k : ℕ) {w s : ℝ} (hs : 0 < s) :
    ‖(Complex.I * (1 + 2 * Complex.I * (s : ℂ))) ^ k *
        Complex.exp (Complex.I * (w : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
        (((s : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)‖ ≤
      (2 : ℝ) ^ k * (Real.exp (-2 * w * s) * s ^ p * (1 + s) ^ (p + (k : ℝ))) := by
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _)]
  have hexp : ‖Complex.exp (Complex.I * (w : ℂ) * (1 + 2 * Complex.I * (s : ℂ)))‖ =
      Real.exp (-2 * w * s) := by
    rw [Complex.norm_exp]; congr 1; simp; ring
  have h1s : ‖(1 : ℂ) + 2 * Complex.I * (s : ℂ)‖ ≤ 2 * (1 + s) := by
    calc
      ‖(1 : ℂ) + 2 * Complex.I * (s : ℂ)‖
        ≤ ‖(1 : ℂ)‖ + ‖(2 : ℂ) * Complex.I * (s : ℂ)‖ := norm_add_le _ _
      _ = 1 + 2 * |s| := by simp [Complex.norm_real]
      _ ≤ 2 * (1 + s) := by rw [abs_of_pos hs]; linarith
  have hpow_k : ‖(1 : ℂ) + 2 * Complex.I * (s : ℂ)‖ ^ k ≤ (2 : ℝ) ^ k * (1 + s) ^ (k : ℝ) := by
    rw [Real.rpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1s k
  have hcp : ‖(1 + Complex.I * (s : ℂ)) ^ (p : ℂ)‖ ≤ (1 + s) ^ p := by
    simpa [abs_of_pos hs] using norm_one_add_I_mul_cpow_le hp.le s
  have hadd : (1 + s) ^ (k : ℝ) * (1 + s) ^ p = (1 + s) ^ (p + (k : ℝ)) := by
    rw [← Real.rpow_add (by linarith), add_comm (k : ℝ) p]
  rw [hexp]
  calc
    ‖(1 : ℂ) + 2 * Complex.I * (s : ℂ)‖ ^ k * Real.exp (-2 * w * s) * s ^ p *
        ‖(1 + Complex.I * (s : ℂ)) ^ (p : ℂ)‖
      ≤ ((2 : ℝ) ^ k * (1 + s) ^ (k : ℝ)) * Real.exp (-2 * w * s) * s ^ p * (1 + s) ^ p := by
          gcongr
    _ = (2 : ℝ) ^ k * (Real.exp (-2 * w * s) * s ^ p * ((1 + s) ^ (k : ℝ) * (1 + s) ^ p)) := by ring
    _ = (2 : ℝ) ^ k * (Real.exp (-2 * w * s) * s ^ p * (1 + s) ^ (p + (k : ℝ))) := by rw [hadd]

lemma integrableOn_hankel_kernel {p z : ℝ} (hp : 0 < p) (hz : 0 < z) (k : ℕ) :
    IntegrableOn
      (fun s : ℝ =>
        (Complex.I * (1 + 2 * Complex.I * (s : ℂ))) ^ k *
          Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
          (((s : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)) (Ioi 0) := by
  have hdom := (integrableOn_exp_mul_rpow_mul_one_add hp (show 0 < 2 * z by linarith)
    (p + (k : ℝ)) (by positivity)).const_mul ((2 : ℝ) ^ k)
  refine hdom.mono' ?_ ?_
  · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
    intro s hs
    have hre : 0 < (1 + Complex.I * (s : ℂ)).re := by simp
    have hcp : ContinuousAt (fun t : ℝ => (1 + Complex.I * (t : ℂ)) ^ (p : ℂ)) s :=
      ContinuousAt.comp (g := fun w : ℂ => w ^ (p : ℂ))
        (continuousAt_cpow_const (Or.inl hre))
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
    have hrp : ContinuousAt (fun t : ℝ => (((t : ℝ) ^ p : ℝ) : ℂ)) s :=
      Complex.continuous_ofReal.continuousAt.comp (continuousAt_id.rpow_const (Or.inr hp.le))
    have hpoly : ContinuousAt (fun t : ℝ => (Complex.I * (1 + 2 * Complex.I * (t : ℂ))) ^ k) s :=
      ((continuous_const.mul (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))).pow k).continuousAt
    have hexp : ContinuousAt (fun t : ℝ => Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (t : ℂ)))) s :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))).continuousAt
    exact (((hpoly.mul hexp).mul hrp).mul hcp).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simpa [neg_mul] using norm_hankel_kernel_le hp k (w := z) hs

lemma hasDerivAt_hankelG_gen {p z : ℝ} (hp : 0 < p) (hz : 0 < z) (k : ℕ) :
    HasDerivAt
      (fun w : ℝ => ∫ s in Ioi (0 : ℝ),
        (Complex.I * (1 + 2 * Complex.I * (s : ℂ))) ^ k *
          Complex.exp (Complex.I * (w : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
          (((s : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ))
      (∫ s in Ioi (0 : ℝ),
        (Complex.I * (1 + 2 * Complex.I * (s : ℂ))) ^ (k + 1) *
          Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
          (((s : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)) z := by
  let F : ℝ → ℝ → ℂ := fun w s =>
    (Complex.I * (1 + 2 * Complex.I * (s : ℂ))) ^ k *
      Complex.exp (Complex.I * (w : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
      (((s : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)
  let F' : ℝ → ℝ → ℂ := fun w s =>
    (Complex.I * (1 + 2 * Complex.I * (s : ℂ))) ^ (k + 1) *
      Complex.exp (Complex.I * (w : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
      (((s : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)
  let bound : ℝ → ℝ := fun s =>
    (2 : ℝ) ^ (k + 1) * (Real.exp (-z * s) * s ^ p * (1 + s) ^ (p + ((k + 1 : ℕ) : ℝ)))
  have hmem : Ioo (z / 2) (2 * z) ∈ 𝓝 z := Ioo_mem_nhds (by linarith) (by linarith)
  have hdom : IntegrableOn bound (Ioi 0) :=
    (integrableOn_exp_mul_rpow_mul_one_add hp hz (p + ((k + 1 : ℕ) : ℝ)) (by positivity)).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := bound)
    (μ := volume.restrict (Ioi (0 : ℝ))) hmem ?_ ?_ ?_ ?_ hdom ?_).2
  · filter_upwards [hmem] with w hw
    exact (integrableOn_hankel_kernel hp (by linarith [hw.1]) k).aestronglyMeasurable
  · exact integrableOn_hankel_kernel hp hz k
  · exact (integrableOn_hankel_kernel hp hz (k + 1)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs w hw
    have hs0 : 0 < s := hs
    have hbd := norm_hankel_kernel_le hp (k + 1) (w := w) hs0
    have hexp_le : Real.exp (-2 * w * s) ≤ Real.exp (-z * s) :=
      Real.exp_le_exp.mpr (by nlinarith [hw.1, hs0])
    have hsp_nn : 0 ≤ s ^ p := Real.rpow_nonneg hs0.le _
    have h1s_nn : 0 ≤ (1 + s) ^ (p + ((k + 1 : ℕ) : ℝ)) := Real.rpow_nonneg (by linarith) _
    calc
      ‖F' w s‖ ≤ (2 : ℝ) ^ (k + 1) * (Real.exp (-2 * w * s) * s ^ p * (1 + s) ^ (p + ((k + 1 : ℕ) : ℝ))) := hbd
      _ ≤ bound s := by simp only [bound]; gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _ w _
    have hlin : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * (1 + 2 * Complex.I * (s : ℂ)))
        (Complex.I * (1 + 2 * Complex.I * (s : ℂ))) w := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) w := (hasDerivAt_id w).ofReal_comp
      have h2 := (h1.const_mul Complex.I).mul_const (1 + 2 * Complex.I * (s : ℂ))
      exact h2.congr_deriv (by ring)
    have hexp := hlin.cexp
    have hmul := ((hexp.const_mul ((Complex.I * (1 + 2 * Complex.I * (s : ℂ))) ^ k)).mul_const
      (((s : ℝ) ^ p : ℝ) : ℂ)).mul_const ((1 + Complex.I * (s : ℂ)) ^ (p : ℂ))
    refine hmul.congr_deriv ?_
    simp only [F', pow_succ]
    ring

lemma hasDerivAt_hankelG {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    HasDerivAt (hankelG p) (hankelGD1 p z) z := by
  have h := hasDerivAt_hankelG_gen hp hz 0
  have heq : (fun w : ℝ => ∫ s in Ioi (0 : ℝ),
      (Complex.I * (1 + 2 * Complex.I * (s : ℂ))) ^ 0 *
        Complex.exp (Complex.I * (w : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
        (((s : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)) = hankelG p := by
    ext w; simp [hankelG]
  have hd : (∫ s in Ioi (0 : ℝ),
      (Complex.I * (1 + 2 * Complex.I * (s : ℂ))) ^ (0 + 1) *
        Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
        (((s : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)) = hankelGD1 p z := by
    simp [hankelGD1]
  rw [heq, hd] at h
  exact h

lemma hasDerivAt_hankelGD1 {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    HasDerivAt (hankelGD1 p) (hankelGD2 p z) z := by
  have h := hasDerivAt_hankelG_gen hp hz 1
  have heq : (fun w : ℝ => ∫ s in Ioi (0 : ℝ),
      (Complex.I * (1 + 2 * Complex.I * (s : ℂ))) ^ 1 *
        Complex.exp (Complex.I * (w : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
        (((s : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)) = hankelGD1 p := by
    ext w; simp [hankelGD1]
  have hd : (∫ s in Ioi (0 : ℝ),
      (Complex.I * (1 + 2 * Complex.I * (s : ℂ))) ^ (1 + 1) *
        Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
        (((s : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)) = hankelGD2 p z := by
    simp [hankelGD2]
  rw [heq, hd] at h
  exact h

/-- Differential equation for hankelG via one integration by parts on (0, ∞). -/
lemma hankelG_ode {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    hankelGD2 p z + ((2 * (p + 1) / z : ℝ) : ℂ) * hankelGD1 p z + hankelG p z = 0 := by
  let A : ℝ → ℂ := fun s =>
    Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
      (((s : ℝ) ^ (p + 1) : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ ((p + 1 : ℝ) : ℂ)
  let A' : ℝ → ℂ := fun s =>
    Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
      (((-2 * (z : ℂ)) * (((s : ℝ) ^ (p + 1) : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ ((p + 1 : ℝ) : ℂ)) +
        (((p + 1 : ℝ) : ℂ) * (1 + 2 * Complex.I * (s : ℂ)) * (((s : ℝ) ^ p : ℝ) : ℂ) *
          (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)))
  -- 1. ContinuousWithinAt A (Ici 0) 0, with A 0 = 0
  have hA0 : A 0 = 0 := by
    simp only [A, Real.zero_rpow (by linarith : p + 1 ≠ 0), Complex.ofReal_zero, mul_zero, zero_mul]
  have hcont0 : ContinuousWithinAt A (Ici 0) 0 := by
    have h1 : ContinuousAt (fun s : ℝ => Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ)))) 0 :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))).continuousAt
    have h2 : ContinuousAt (fun s : ℝ => (((s : ℝ) ^ (p + 1) : ℝ) : ℂ)) 0 :=
      Complex.continuous_ofReal.continuousAt.comp (continuousAt_id.rpow_const (Or.inr (by linarith)))
    have h3 : ContinuousAt (fun s : ℝ => (1 + Complex.I * (s : ℂ)) ^ ((p + 1 : ℝ) : ℂ)) 0 :=
      ContinuousAt.comp (g := fun w : ℂ => w ^ ((p + 1 : ℝ) : ℂ))
        (continuousAt_cpow_const (Or.inl (by simp)))
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
    exact ((h1.mul h2).mul h3).continuousWithinAt
  -- 2. HasDerivAt A (A' s) s for s > 0
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt A (A' s) s := by
    intro s hs
    have hs0 : 0 < s := hs
    have hd1 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (t : ℂ))))
        ((-2 * (z : ℂ)) * Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ)))) s := by
      have hlin : HasDerivAt (fun t : ℝ => Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (t : ℂ)))
          (-2 * (z : ℂ)) s := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := (hasDerivAt_id s).ofReal_comp
        have h2 := ((h1.const_mul (2 * Complex.I)).const_add (1 : ℂ)).const_mul (Complex.I * (z : ℂ))
        refine h2.congr_deriv ?_
        ring_nf; simp [Complex.I_sq]
      exact hlin.cexp.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ => (((t : ℝ) ^ (p + 1) : ℝ) : ℂ))
        ((((p + 1 : ℝ) : ℂ) * (((s : ℝ) ^ p : ℝ) : ℂ))) s := by
      have hr : HasDerivAt (fun t : ℝ => t ^ (p + 1)) ((p + 1) * s ^ p) s := by
        simpa [add_sub_cancel_right] using (hasDerivAt_id s).rpow_const (Or.inl hs0.ne') (p := p + 1)
      simpa using hr.ofReal_comp
    have hd3 : HasDerivAt (fun t : ℝ => (1 + Complex.I * (t : ℂ)) ^ ((p + 1 : ℝ) : ℂ))
        (((p + 1 : ℝ) : ℂ) * Complex.I * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)) s := by
      have hlin : HasDerivAt (fun t : ℝ => (1 : ℂ) + Complex.I * (t : ℂ)) Complex.I s := by
        simpa using ((hasDerivAt_id s).ofReal_comp.const_mul Complex.I).const_add (1 : ℂ)
      have hcp_c := (Complex.hasStrictDerivAt_cpow_const
        (x := (1 : ℂ) + Complex.I * (s : ℂ)) (c := ((p + 1 : ℝ) : ℂ))
        (Or.inl (by simp))).hasDerivAt
      have hcp := hcp_c.scomp s hlin
      refine hcp.congr_deriv ?_
      have : ((p + 1 : ℝ) : ℂ) - 1 = (p : ℂ) := by push_cast; ring
      rw [this, smul_eq_mul]; ring
    have hsp1 : (((s : ℝ) ^ (p + 1) : ℝ) : ℂ) = (s : ℂ) * (((s : ℝ) ^ p : ℝ) : ℂ) := by
      rw [Real.rpow_add_one hs0.ne', Complex.ofReal_mul]; ring
    have hcp1 : (1 + Complex.I * (s : ℂ)) ^ ((p + 1 : ℝ) : ℂ) =
        (1 + Complex.I * (s : ℂ)) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ) := by
      have hne : (1 : ℂ) + Complex.I * (s : ℂ) ≠ 0 := fun h => by
        have := congr_arg Complex.re h; simp at this
      rw [show ((p + 1 : ℝ) : ℂ) = (p : ℂ) + 1 by push_cast; ring, Complex.cpow_add _ _ hne,
        Complex.cpow_one]; ring
    refine ((hd1.mul hd2).mul hd3).congr_deriv ?_
    simp only [Pi.mul_apply, A']
    rw [hsp1, hcp1]
    set E := Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ)))
    set sp := (((s : ℝ) ^ p : ℝ) : ℂ)
    set cp := (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)
    ring
  -- 3. Tendsto A atTop (𝓝 0)
  have hlim_top : Tendsto A atTop (𝓝 0) := by
    have hdom_lim : Tendsto (fun s : ℝ => (2 : ℝ) ^ (p + 1) * (s ^ (p + 1) * Real.exp (-2 * z * s) +
        s ^ (2 * p + 2) * Real.exp (-2 * z * s))) atTop (𝓝 0) := by
      have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p + 1) (2 * z) (by linarith)
      have h2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * p + 2) (2 * z) (by linarith)
      simpa [neg_mul] using (h1.add h2).const_mul ((2 : ℝ) ^ (p + 1))
    refine squeeze_zero_norm' ?_ hdom_lim
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
    have hs0 : 0 < s := by linarith
    simp only [A, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
    have hexp : ‖Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ)))‖ =
        Real.exp (-2 * z * s) := by rw [Complex.norm_exp]; congr 1; simp; ring
    have hcp : ‖(1 + Complex.I * (s : ℂ)) ^ ((p + 1 : ℝ) : ℂ)‖ ≤ (2 : ℝ) ^ (p + 1) * s ^ (p + 1) := by
      calc ‖(1 + Complex.I * (s : ℂ)) ^ ((p + 1 : ℝ) : ℂ)‖
          ≤ (1 + |s|) ^ (p + 1) := norm_one_add_I_mul_cpow_le (by linarith) s
        _ ≤ (2 * s) ^ (p + 1) := by
            rw [abs_of_pos hs0]; exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        _ = (2 : ℝ) ^ (p + 1) * s ^ (p + 1) := Real.mul_rpow two_pos.le hs0.le
    rw [hexp]
    have hpow : s ^ (p + 1) * s ^ (p + 1) = s ^ (2 * p + 2) := by
      rw [← Real.rpow_add hs0]; congr 1; ring
    have hnn1 : 0 ≤ s ^ (p + 1) * Real.exp (-2 * z * s) := by positivity
    calc
      Real.exp (-2 * z * s) * s ^ (p + 1) * ‖(1 + Complex.I * (s : ℂ)) ^ ((p + 1 : ℝ) : ℂ)‖
        ≤ Real.exp (-2 * z * s) * s ^ (p + 1) * ((2 : ℝ) ^ (p + 1) * s ^ (p + 1)) := by gcongr
      _ = (2 : ℝ) ^ (p + 1) * (s ^ (2 * p + 2) * Real.exp (-2 * z * s)) := by rw [← hpow]; ring
      _ ≤ (2 : ℝ) ^ (p + 1) * (s ^ (p + 1) * Real.exp (-2 * z * s) +
            s ^ (2 * p + 2) * Real.exp (-2 * z * s)) := by gcongr; linarith
  -- 4. Identify A'(s) as a linear combination of the hankelG, hankelGD1, hankelGD2 integrands!
  have hA'_eq : ∀ s ∈ Ioi (0 : ℝ),
      ((2 * Complex.I / (z : ℂ)) * A' s) =
      ((Complex.I * (1 + 2 * Complex.I * (s : ℂ))) ^ 2 *
          Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
          (((s : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)) +
      ((2 * (p + 1) / z : ℝ) : ℂ) *
        (Complex.I * (1 + 2 * Complex.I * (s : ℂ)) *
          Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
          (((s : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)) +
      (Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
          (((s : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)) := by
    intro s hs
    have hs0 : 0 < s := hs
    have hsp1 : (((s : ℝ) ^ (p + 1) : ℝ) : ℂ) = (s : ℂ) * (((s : ℝ) ^ p : ℝ) : ℂ) := by
      rw [Real.rpow_add_one hs0.ne', Complex.ofReal_mul]; ring
    have hcp1 : (1 + Complex.I * (s : ℂ)) ^ ((p + 1 : ℝ) : ℂ) =
        (1 + Complex.I * (s : ℂ)) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ) := by
      have hne : (1 : ℂ) + Complex.I * (s : ℂ) ≠ 0 := fun h => by
        have := congr_arg Complex.re h; simp at this
      rw [show ((p + 1 : ℝ) : ℂ) = (p : ℂ) + 1 by push_cast; ring, Complex.cpow_add _ _ hne,
        Complex.cpow_one]; ring
    have hz_ne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
    simp only [A', hsp1, hcp1]
    set E := Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ)))
    set sp := (((s : ℝ) ^ p : ℝ) : ℂ)
    set cp := (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hcoeff' : (Complex.I * (1 + 2 * Complex.I * (s : ℂ))) ^ 2 + 1 =
        -4 * Complex.I * (s : ℂ) * (1 + Complex.I * (s : ℂ)) := by
      calc
        (Complex.I * (1 + 2 * Complex.I * (s : ℂ))) ^ 2 + 1
          = Complex.I ^ 2 * (1 + 4 * Complex.I * (s : ℂ) + 4 * Complex.I ^ 2 * (s : ℂ) ^ 2) + 1 := by ring
        _ = (-1) * (1 + 4 * Complex.I * (s : ℂ) + 4 * (-1) * (s : ℂ) ^ 2) + 1 := by rw [hI2]
        _ = -4 * Complex.I * (s : ℂ) + 4 * (s : ℂ) ^ 2 := by ring
        _ = -4 * Complex.I * (s : ℂ) - 4 * (-1) * (s : ℂ) ^ 2 := by ring
        _ = -4 * Complex.I * (s : ℂ) - 4 * Complex.I ^ 2 * (s : ℂ) ^ 2 := by rw [← hI2]
        _ = -4 * Complex.I * (s : ℂ) * (1 + Complex.I * (s : ℂ)) := by ring
    push_cast
    field_simp [hz_ne]
    linear_combination E * sp * cp * (-(z : ℂ)) * hcoeff'
  have hint0 : IntegrableOn
      (fun s : ℝ => Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
        (((s : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)) (Ioi 0) := by
    simpa using integrableOn_hankel_kernel hp hz 0
  have hint1 : IntegrableOn
      (fun s : ℝ => Complex.I * (1 + 2 * Complex.I * (s : ℂ)) *
        Complex.exp (Complex.I * (z : ℂ) * (1 + 2 * Complex.I * (s : ℂ))) *
        (((s : ℝ) ^ p : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (p : ℂ)) (Ioi 0) := by
    simpa using integrableOn_hankel_kernel hp hz 1
  have hint2 := integrableOn_hankel_kernel hp hz 2
  have hint1c := hint1.const_mul (((2 * (p + 1) / z : ℝ) : ℂ))
  have hint_rhs := (hint2.add hint1c).add hint0
  have hint_A' : IntegrableOn A' (Ioi 0) := by
    have hcoeff_ne : (2 * Complex.I / (z : ℂ)) ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hz.ne')
    have h1 := hint_rhs.const_mul (2 * Complex.I / (z : ℂ))⁻¹
    refine IntegrableOn.congr_fun h1 (fun s hs => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]
    rw [← hA'_eq s hs, inv_mul_cancel_left₀ hcoeff_ne]
  have hftc : ∫ s in Ioi (0 : ℝ), A' s = 0 := by
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hint_A' hlim_top
    simpa [hA0] using h
  have hcomb : ∫ s in Ioi (0 : ℝ), ((2 * Complex.I / (z : ℂ)) * A' s) =
      hankelGD2 p z + ((2 * (p + 1) / z : ℝ) : ℂ) * hankelGD1 p z + hankelG p z := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hA'_eq]
    have hadd1 := MeasureTheory.integral_add (μ := volume.restrict (Ioi (0 : ℝ))) (hint2.add hint1c) hint0
    have hadd2 := MeasureTheory.integral_add (μ := volume.restrict (Ioi (0 : ℝ))) hint2 hint1c
    simp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2, MeasureTheory.integral_const_mul]
    rfl
  rw [← hcomb, MeasureTheory.integral_const_mul, hftc, mul_zero]

lemma hasDerivAt_hankelH1 {α z : ℝ} (hα : 1 / 2 < α) (hz : 0 < z) :
    HasDerivAt (hankelH1 α) (hankelH1D1 α z) z := by
  have hp : 0 < α - 1 / 2 := by linarith
  have heq : hankelH1 α =ᶠ[𝓝 z] fun w => hankelC α * (((w ^ α : ℝ) : ℂ) * hankelG (α - 1 / 2) w) := by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    rw [hankelH1_eq_hankelG hα hw, mul_assoc]
  have hpow : HasDerivAt (fun w : ℝ => ((w ^ α : ℝ) : ℂ)) (((α * z ^ (α - 1) : ℝ) : ℂ)) z := by
    simpa using ((hasDerivAt_id z).rpow_const (Or.inl hz.ne') (p := α)).ofReal_comp
  have hg := hasDerivAt_hankelG hp hz
  have hprod := (hpow.mul hg).const_mul (hankelC α)
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  unfold hankelH1D1
  ring

lemma hasDerivAt_hankelH1D1 {α z : ℝ} (hα : 1 / 2 < α) (hz : 0 < z) :
    HasDerivAt (hankelH1D1 α)
      (-(1 / (z : ℂ)) * hankelH1D1 α z - (1 - ((α : ℂ) ^ 2) / ((z : ℂ) ^ 2)) * hankelH1 α z) z := by
  have hp : 0 < α - 1 / 2 := by linarith
  have hpow0 : HasDerivAt (fun w : ℝ => ((w ^ α : ℝ) : ℂ)) (((α * z ^ (α - 1) : ℝ) : ℂ)) z := by
    simpa using ((hasDerivAt_id z).rpow_const (Or.inl hz.ne') (p := α)).ofReal_comp
  have hpow1 : HasDerivAt (fun w : ℝ => ((α * w ^ (α - 1) : ℝ) : ℂ))
      (((α * (α - 1) * z ^ (α - 2) : ℝ) : ℂ)) z := by
    have h := (((hasDerivAt_id z).rpow_const (Or.inl hz.ne') (p := α - 1)).const_mul α).ofReal_comp
    refine h.congr_deriv ?_
    have : α - 1 - 1 = α - 2 := by ring
    simp only [id_eq, this]; push_cast; ring
  have hg0 := hasDerivAt_hankelG hp hz
  have hg1 := hasDerivAt_hankelGD1 hp hz
  have hfull : HasDerivAt (hankelH1D1 α)
      (hankelC α *
        ((((α * (α - 1) * z ^ (α - 2) : ℝ) : ℂ) * hankelG (α - 1 / 2) z +
            ((α * z ^ (α - 1) : ℝ) : ℂ) * hankelGD1 (α - 1 / 2) z) +
          (((α * z ^ (α - 1) : ℝ) : ℂ) * hankelGD1 (α - 1 / 2) z +
            ((z ^ α : ℝ) : ℂ) * hankelGD2 (α - 1 / 2) z))) z :=
    ((hpow1.mul hg0).add (hpow0.mul hg1)).const_mul (hankelC α)
  refine hfull.congr_deriv ?_
  rw [hankelH1_eq_hankelG hα hz]
  unfold hankelH1D1
  have hode := hankelG_ode hp hz
  have hp1 : (α - 1 / 2 : ℝ) + 1 = α + 1 / 2 := by ring
  rw [hp1] at hode
  have hz_ne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have hza1 : ((z ^ (α - 1) : ℝ) : ℂ) = ((z ^ α : ℝ) : ℂ) / (z : ℂ) := by
    rw [Real.rpow_sub hz, Real.rpow_one, Complex.ofReal_div]
  have hza2 : ((z ^ (α - 2) : ℝ) : ℂ) = ((z ^ α : ℝ) : ℂ) / ((z : ℂ) ^ 2) := by
    rw [Real.rpow_sub hz, Real.rpow_two, Complex.ofReal_div, Complex.ofReal_pow]
  simp only [Complex.ofReal_mul, hza1, hza2]
  have hg2_eq : hankelGD2 (α - 1 / 2) z =
      -((2 * (α + 1 / 2) / z : ℝ) : ℂ) * hankelGD1 (α - 1 / 2) z - hankelG (α - 1 / 2) z := by
    linear_combination hode
  rw [hg2_eq]
  set C := hankelC α
  set g0 := hankelG (α - 1 / 2) z
  set g1 := hankelGD1 (α - 1 / 2) z
  set za := ((z ^ α : ℝ) : ℂ)
  push_cast
  field_simp [hz_ne]
  ring

lemma hasDerivAt_besselJ {α z : ℝ} (hα : 1 / 2 < α) (hz : 0 < z) :
    HasDerivAt (besselJ α) (besselJD1 α z) z := by
  have heq : besselJ α =ᶠ[𝓝 z] fun w => (hankelH1 α w).re := by
    filter_upwards [Ioi_mem_nhds hz] with w hw using (hankelH1_re_eq_besselJ hα hw).symm
  exact (hasDerivAt_re_of_hasDerivAt (hasDerivAt_hankelH1 hα hz)).congr_of_eventuallyEq heq

lemma hasDerivAt_besselJD1 {α z : ℝ} (hα : 1 / 2 < α) (hz : 0 < z) :
    HasDerivAt (besselJD1 α)
      (-(1 / z) * besselJD1 α z - (1 - α ^ 2 / z ^ 2) * besselJ α z) z := by
  have h := hasDerivAt_re_of_hasDerivAt (hasDerivAt_hankelH1D1 hα hz)
  refine h.congr_deriv ?_
  rw [← hankelH1_re_eq_besselJ hα hz]
  unfold besselJD1
  have h1 : (-(1 / (z : ℂ)) * hankelH1D1 α z).re = -(1 / z) * (hankelH1D1 α z).re := by
    rw [show -(1 / (z : ℂ)) = ((-(1 / z) : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  have h2 : ((1 - (α : ℂ) ^ 2 / (z : ℂ) ^ 2) * hankelH1 α z).re =
      (1 - α ^ 2 / z ^ 2) * (hankelH1 α z).re := by
    rw [show (1 - (α : ℂ) ^ 2 / (z : ℂ) ^ 2) = ((1 - α ^ 2 / z ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
  simp only [Complex.sub_re, h1, h2]

lemma hasDerivAt_besselY {α z : ℝ} (hα : 1 / 2 < α) (hz : 0 < z) :
    HasDerivAt (besselY α) (besselYD1 α z) z :=
  hasDerivAt_im_of_hasDerivAt (hasDerivAt_hankelH1 hα hz)

lemma hasDerivAt_besselYD1 {α z : ℝ} (hα : 1 / 2 < α) (hz : 0 < z) :
    HasDerivAt (besselYD1 α)
      (-(1 / z) * besselYD1 α z - (1 - α ^ 2 / z ^ 2) * besselY α z) z := by
  have h := hasDerivAt_im_of_hasDerivAt (hasDerivAt_hankelH1D1 hα hz)
  refine h.congr_deriv ?_
  unfold besselY besselYD1
  have h1 : (-(1 / (z : ℂ)) * hankelH1D1 α z).im = -(1 / z) * (hankelH1D1 α z).im := by
    rw [show -(1 / (z : ℂ)) = ((-(1 / z) : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul]
  have h2 : ((1 - (α : ℂ) ^ 2 / (z : ℂ) ^ 2) * hankelH1 α z).im =
      (1 - α ^ 2 / z ^ 2) * (hankelH1 α z).im := by
    rw [show (1 - (α : ℂ) ^ 2 / (z : ℂ) ^ 2) = ((1 - α ^ 2 / z ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.im_ofReal_mul]
  simp only [Complex.sub_im, h1, h2]

/-! ### Section 3c: Global/large-z bounds, Wronskian, and small-z limits for Hankel/Bessel (α > 1/2) -/

noncomputable def hankelI (p z : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
    (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ)

noncomputable def hankelID1 (p z : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
    ((p : ℂ) * (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ) *
      (-Complex.I * ((t / (2 * z ^ 2) : ℝ) : ℂ)))

lemma hankelH1_eq_hankelI (α z : ℝ) :
    hankelH1 α z = ((Real.sqrt (2 / (Real.pi * z)) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ) *
      hankelPhase α z * hankelI (α - 1 / 2) z := rfl

lemma norm_one_add_I_mul_ge_one (y : ℝ) : 1 ≤ ‖(1 : ℂ) + Complex.I * (y : ℂ)‖ := by
  have h := Complex.abs_re_le_norm ((1 : ℂ) + Complex.I * (y : ℂ))
  simpa using h

lemma sqrt_two_div_pi_mul {z : ℝ} (hz : 0 < z) :
    Real.sqrt (2 / (Real.pi * z)) = Real.sqrt (2 / Real.pi) * z ^ (-(1 / 2 : ℝ)) := by
  rw [show 2 / (Real.pi * z) = (2 / Real.pi) * z⁻¹ by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_inv, Real.sqrt_eq_rpow z, ← Real.rpow_neg hz.le]

lemma integrableOn_exp_neg_rpow_one_add {p : ℝ} (hp : 0 < p) (q : ℝ) (hq : 0 ≤ q) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ p * (1 + t) ^ q) (Ioi 0) :=
  (integrableOn_exp_mul_rpow_mul_one_add hp one_pos q hq).congr_fun
    (fun t _ => by dsimp only; rw [neg_mul, one_mul]) measurableSet_Ioi

lemma re_one_add_I_mul_ofReal (y : ℝ) : ((1 : ℂ) + Complex.I * (y : ℂ)).re = 1 := by
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]

lemma norm_one_add_I_mul_cpow_sub_one_le {p : ℝ} (hp : 0 < p) {y : ℝ} (hy : 0 ≤ y) :
    ‖((1 : ℂ) + Complex.I * (y : ℂ)) ^ ((p - 1 : ℝ) : ℂ)‖ ≤ (1 + y) ^ p := by
  have hge : 1 ≤ ‖(1 : ℂ) + Complex.I * (y : ℂ)‖ := norm_one_add_I_mul_ge_one y
  have hne : (1 : ℂ) + Complex.I * (y : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
  have hle : ‖(1 : ℂ) + Complex.I * (y : ℂ)‖ ≤ 1 + y := by
    calc ‖(1 : ℂ) + Complex.I * (y : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := norm_add_le _ _
      _ = 1 + y := by simp [Complex.norm_real, abs_of_nonneg hy]
  rw [norm_cpow_ofReal hne (p - 1)]
  by_cases hp1 : 0 ≤ p - 1
  · calc ‖(1 : ℂ) + Complex.I * (y : ℂ)‖ ^ (p - 1)
        ≤ (1 + y) ^ (p - 1) := Real.rpow_le_rpow (by linarith) hle hp1
      _ ≤ (1 + y) ^ p := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  · have hp1' : p - 1 ≤ 0 := le_of_not_ge hp1
    calc ‖(1 : ℂ) + Complex.I * (y : ℂ)‖ ^ (p - 1)
        ≤ (1 : ℝ) ^ (p - 1) := Real.rpow_le_rpow_of_nonpos zero_lt_one hge hp1'
      _ = 1 := Real.one_rpow _
      _ ≤ (1 + y) ^ p := Real.one_le_rpow (by linarith) hp.le

lemma norm_hankelH1_le {α : ℝ} (hα : 1 / 2 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 0 < z →
      ‖hankelH1 α z‖ ≤ C * (z ^ (-(1 / 2 : ℝ)) + z ^ (-α)) := by
  set p := α - 1 / 2
  have hp : 0 < p := by simp only [p]; linarith
  have hgam_pos : 0 < Real.Gamma (α + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hgam2_pos : 0 < Real.Gamma (2 * p + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hc0 : 0 < Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) *
      ((2 : ℝ) ^ p * (Real.Gamma (p + 1) + Real.Gamma (2 * p + 1) / (2 : ℝ) ^ p)) := by positivity
  refine ⟨Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) *
      ((2 : ℝ) ^ p * (Real.Gamma (p + 1) + Real.Gamma (2 * p + 1) / (2 : ℝ) ^ p)), hc0, fun z hz => ?_⟩
  rw [hankelH1_eq_hankelI, norm_mul, norm_mul]
  have hph : ‖hankelPhase α z‖ = 1 := by unfold hankelPhase; rw [Complex.norm_exp]; simp
  rw [hph, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  -- Bound ‖hankelI p z‖ ≤ 2^p * (Γ(p+1) + Γ(2p+1) / (2z)^p)
  have hI_le : ‖hankelI p z‖ ≤ (2 : ℝ) ^ p * (Real.Gamma (p + 1) + Real.Gamma (2 * p + 1) / (2 * z) ^ p) := by
    have hdom1 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ p) (Ioi 0) := by
      simpa [add_sub_cancel_right] using Real.GammaIntegral_convergent (show 0 < p + 1 by linarith)
    have hdom2 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (2 * p)) (Ioi 0) := by
      simpa [add_sub_cancel_right] using Real.GammaIntegral_convergent (show 0 < 2 * p + 1 by linarith)
    have hdom : IntegrableOn
        (fun t : ℝ => (2 : ℝ) ^ p * (Real.exp (-t) * t ^ p + (2 * z) ^ (-p) * (Real.exp (-t) * t ^ (2 * p))))
        (Ioi 0) := (hdom1.add (hdom2.const_mul _)).const_mul _
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        ‖((Real.exp (-t) * t ^ p : ℝ) : ℂ) * (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ)‖ ≤
          (2 : ℝ) ^ p * (Real.exp (-t) * t ^ p + (2 * z) ^ (-p) * (Real.exp (-t) * t ^ (2 * p))) := by
      intro t ht
      have ht0 : 0 < t := ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _))]
      have h1 : ‖(1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ)‖ ≤ (1 + t / (2 * z)) ^ p := by
        simpa [abs_of_pos (div_pos ht0 (by linarith : 0 < 2 * z))] using
          norm_one_add_I_mul_cpow_le hp.le (t / (2 * z))
      have h2 : (1 + t / (2 * z)) ^ p ≤ (2 : ℝ) ^ p * (1 + (t / (2 * z)) ^ p) := by
        have hu_nn : 0 ≤ t / (2 * z) := div_nonneg ht0.le (by linarith)
        by_cases hu1 : t / (2 * z) ≤ 1
        · calc (1 + t / (2 * z)) ^ p ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp.le
            _ = (2 : ℝ) ^ p * 1 := (mul_one _).symm
            _ ≤ (2 : ℝ) ^ p * (1 + (t / (2 * z)) ^ p) := by gcongr; linarith [Real.rpow_nonneg hu_nn p]
        · push Not at hu1
          calc (1 + t / (2 * z)) ^ p ≤ (2 * (t / (2 * z))) ^ p :=
                Real.rpow_le_rpow (by linarith) (by linarith) hp.le
            _ = (2 : ℝ) ^ p * (t / (2 * z)) ^ p := Real.mul_rpow two_pos.le hu_nn
            _ ≤ (2 : ℝ) ^ p * (1 + (t / (2 * z)) ^ p) := by gcongr; linarith
      have h3 : t ^ p * (t / (2 * z)) ^ p = (2 * z) ^ (-p) * t ^ (2 * p) := by
        rw [Real.div_rpow ht0.le (by linarith), div_eq_mul_inv, ← Real.rpow_neg (by linarith : 0 ≤ 2 * z)]
        have hpp : t ^ p * t ^ p = t ^ (2 * p) := by rw [← Real.rpow_add ht0]; congr 1; ring
        calc t ^ p * (t ^ p * (2 * z) ^ (-p)) = (2 * z) ^ (-p) * (t ^ p * t ^ p) := by ring
          _ = (2 * z) ^ (-p) * t ^ (2 * p) := by rw [hpp]
      have hpre_nn : 0 ≤ Real.exp (-t) * t ^ p := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)
      calc
        Real.exp (-t) * t ^ p * ‖(1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ)‖
          ≤ Real.exp (-t) * t ^ p * ((2 : ℝ) ^ p * (1 + (t / (2 * z)) ^ p)) :=
              mul_le_mul_of_nonneg_left (le_trans h1 h2) hpre_nn
        _ = (2 : ℝ) ^ p * (Real.exp (-t) * t ^ p + Real.exp (-t) * (t ^ p * (t / (2 * z)) ^ p)) := by ring
        _ = (2 : ℝ) ^ p * (Real.exp (-t) * t ^ p + (2 * z) ^ (-p) * (Real.exp (-t) * t ^ (2 * p))) := by
              rw [h3]; ring
    have hint_norm := MeasureTheory.norm_integral_le_of_norm_le (μ := volume.restrict (Ioi (0 : ℝ))) hdom
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hpt t ht)
    have hval1 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ p = Real.Gamma (p + 1) := by
      rw [Real.Gamma_eq_integral (by linarith)]; simp [add_sub_cancel_right]
    have hval2 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (2 * p) = Real.Gamma (2 * p + 1) := by
      rw [Real.Gamma_eq_integral (by linarith)]; simp [add_sub_cancel_right]
    have hdom_eval : ∫ t in Ioi (0 : ℝ),
          (2 : ℝ) ^ p * (Real.exp (-t) * t ^ p + (2 * z) ^ (-p) * (Real.exp (-t) * t ^ (2 * p))) =
        (2 : ℝ) ^ p * (Real.Gamma (p + 1) + Real.Gamma (2 * p + 1) / (2 * z) ^ p) := by
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add (μ := volume.restrict (Ioi (0 : ℝ))) hdom1 (hdom2.const_mul _),
        MeasureTheory.integral_const_mul, hval1, hval2, Real.rpow_neg (by linarith : 0 ≤ 2 * z)]
      ring
    rw [hdom_eval] at hint_norm
    exact hint_norm
  have hsqrt_split : Real.sqrt (2 / (Real.pi * z)) = Real.sqrt (2 / Real.pi) * z ^ (-(1 / 2 : ℝ)) :=
    sqrt_two_div_pi_mul hz
  have h2z_split : (2 * z) ^ p = (2 : ℝ) ^ p * z ^ p := Real.mul_rpow two_pos.le hz.le
  have hz_comb : z ^ (-(1 / 2 : ℝ)) * (z ^ p)⁻¹ = z ^ (-α) := by
    rw [← Real.rpow_neg hz.le, ← Real.rpow_add hz]; congr 1; simp only [p]; ring
  rw [hsqrt_split]
  have hstep : Real.sqrt (2 / Real.pi) * z ^ (-(1 / 2 : ℝ)) / Real.Gamma (α + 1 / 2) *
      ((2 : ℝ) ^ p * (Real.Gamma (p + 1) + Real.Gamma (2 * p + 1) / (2 * z) ^ p)) =
      Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) * (2 : ℝ) ^ p *
        (Real.Gamma (p + 1) * z ^ (-(1 / 2 : ℝ)) + Real.Gamma (2 * p + 1) / (2 : ℝ) ^ p * z ^ (-α)) := by
    rw [h2z_split, div_mul_eq_div_div, div_eq_mul_inv (Real.Gamma (2 * p + 1) / (2 : ℝ) ^ p) (z ^ p)]
    have : z ^ (-(1 / 2 : ℝ)) * (Real.Gamma (p + 1) + Real.Gamma (2 * p + 1) / (2 : ℝ) ^ p * (z ^ p)⁻¹) =
        Real.Gamma (p + 1) * z ^ (-(1 / 2 : ℝ)) +
          Real.Gamma (2 * p + 1) / (2 : ℝ) ^ p * (z ^ (-(1 / 2 : ℝ)) * (z ^ p)⁻¹) := by ring
    rw [← hz_comb]
    linear_combination (Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) * (2 : ℝ) ^ p) * this
  calc
    Real.sqrt (2 / Real.pi) * z ^ (-(1 / 2 : ℝ)) / Real.Gamma (α + 1 / 2) * ‖hankelI p z‖
      ≤ Real.sqrt (2 / Real.pi) * z ^ (-(1 / 2 : ℝ)) / Real.Gamma (α + 1 / 2) *
          ((2 : ℝ) ^ p * (Real.Gamma (p + 1) + Real.Gamma (2 * p + 1) / (2 * z) ^ p)) := by gcongr
    _ = Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) * (2 : ℝ) ^ p *
          (Real.Gamma (p + 1) * z ^ (-(1 / 2 : ℝ)) + Real.Gamma (2 * p + 1) / (2 : ℝ) ^ p * z ^ (-α)) := hstep
    _ ≤ Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) *
          ((2 : ℝ) ^ p * (Real.Gamma (p + 1) + Real.Gamma (2 * p + 1) / (2 : ℝ) ^ p)) *
          (z ^ (-(1 / 2 : ℝ)) + z ^ (-α)) := by
        have h1 : 0 ≤ Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith) |>.le
        have h2 : 0 ≤ Real.Gamma (2 * p + 1) / (2 : ℝ) ^ p := by positivity
        have hz1 : 0 ≤ z ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hz.le _
        have hz2 : 0 ≤ z ^ (-α) := Real.rpow_nonneg hz.le _
        have hfac : 0 ≤ Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) * (2 : ℝ) ^ p := by positivity
        have hineq : Real.Gamma (p + 1) * z ^ (-(1 / 2 : ℝ)) + Real.Gamma (2 * p + 1) / (2 : ℝ) ^ p * z ^ (-α) ≤
            (Real.Gamma (p + 1) + Real.Gamma (2 * p + 1) / (2 : ℝ) ^ p) * (z ^ (-(1 / 2 : ℝ)) + z ^ (-α)) := by
          nlinarith
        calc
          Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) * (2 : ℝ) ^ p *
              (Real.Gamma (p + 1) * z ^ (-(1 / 2 : ℝ)) + Real.Gamma (2 * p + 1) / (2 : ℝ) ^ p * z ^ (-α))
            ≤ Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) * (2 : ℝ) ^ p *
              ((Real.Gamma (p + 1) + Real.Gamma (2 * p + 1) / (2 : ℝ) ^ p) * (z ^ (-(1 / 2 : ℝ)) + z ^ (-α))) :=
                mul_le_mul_of_nonneg_left hineq hfac
          _ = Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) *
              ((2 : ℝ) ^ p * (Real.Gamma (p + 1) + Real.Gamma (2 * p + 1) / (2 : ℝ) ^ p)) *
              (z ^ (-(1 / 2 : ℝ)) + z ^ (-α)) := by ring

lemma hasDerivAt_hankelI {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    HasDerivAt (hankelI p) (hankelID1 p z) z := by
  let F : ℝ → ℝ → ℂ := fun w t =>
    ((Real.exp (-t) * t ^ p : ℝ) : ℂ) * (1 + Complex.I * ((t / (2 * w) : ℝ) : ℂ)) ^ (p : ℂ)
  let F' : ℝ → ℝ → ℂ := fun w t =>
    ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
      ((p : ℂ) * (1 + Complex.I * ((t / (2 * w) : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ) *
        (-Complex.I * ((t / (2 * w ^ 2) : ℝ) : ℂ)))
  let bound : ℝ → ℝ := fun t =>
    (p * (2 / z ^ 2) * (1 + 1 / z) ^ p) * (Real.exp (-t) * t ^ (p + 1) * (1 + t) ^ p)
  have hmem : Ioo (z / 2) (2 * z) ∈ 𝓝 z := Ioo_mem_nhds (by linarith) (by linarith)
  have hdom : IntegrableOn bound (Ioi 0) :=
    (integrableOn_exp_neg_rpow_one_add (by linarith : 0 < p + 1) p hp.le).const_mul _
  have hint_F : ∀ w > 0, IntegrableOn (F w) (Ioi 0) := by
    intro w hw
    have hdomw := (integrableOn_exp_neg_rpow_one_add hp p hp.le).const_mul ((1 + 1 / (2 * w)) ^ p)
    refine hdomw.mono' ?_ ?_
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
      intro t ht
      have hre : 0 < (1 + Complex.I * ((t / (2 * w) : ℝ) : ℂ)).re := by
        rw [re_one_add_I_mul_ofReal]; exact zero_lt_one
      have hcp : ContinuousAt (fun s : ℝ => (1 + Complex.I * ((s / (2 * w) : ℝ) : ℂ)) ^ (p : ℂ)) t :=
        ContinuousAt.comp (g := fun u : ℂ => u ^ (p : ℂ))
          (continuousAt_cpow_const (Or.inl hre))
          (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const _)))).continuousAt
      have hrp : ContinuousAt (fun s : ℝ => ((Real.exp (-s) * s ^ p : ℝ) : ℂ)) t :=
        Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuous_exp.comp continuous_neg).mul (continuous_id.rpow_const fun _ => Or.inr hp.le)).continuousAt
      exact (hrp.mul hcp).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      simp only [F, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _))]
      have h1 : ‖(1 + Complex.I * ((t / (2 * w) : ℝ) : ℂ)) ^ (p : ℂ)‖ ≤ (1 + t / (2 * w)) ^ p := by
        simpa [abs_of_pos (div_pos ht0 (by linarith : 0 < 2 * w))] using
          norm_one_add_I_mul_cpow_le hp.le (t / (2 * w))
      have h2 : 1 + t / (2 * w) ≤ (1 + 1 / (2 * w)) * (1 + t) := by
        have : 0 ≤ 1 / (2 * w) := by positivity
        nlinarith [show t / (2 * w) = 1 / (2 * w) * t by ring]
      have h3 : (1 + t / (2 * w)) ^ p ≤ (1 + 1 / (2 * w)) ^ p * (1 + t) ^ p := by
        rw [← Real.mul_rpow (by positivity) (by linarith)]
        exact Real.rpow_le_rpow (by positivity) h2 hp.le
      have hpre_nn : 0 ≤ Real.exp (-t) * t ^ p := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)
      calc
        Real.exp (-t) * t ^ p * ‖(1 + Complex.I * ((t / (2 * w) : ℝ) : ℂ)) ^ (p : ℂ)‖
          ≤ Real.exp (-t) * t ^ p * ((1 + 1 / (2 * w)) ^ p * (1 + t) ^ p) :=
              mul_le_mul_of_nonneg_left (le_trans h1 h3) hpre_nn
        _ = (1 + 1 / (2 * w)) ^ p * (Real.exp (-t) * t ^ p * (1 + t) ^ p) := by ring
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := bound)
    (μ := volume.restrict (Ioi (0 : ℝ))) hmem ?_ ?_ ?_ ?_ hdom ?_).2
  · filter_upwards [hmem] with w hw
    exact (hint_F w (by linarith [hw.1])).aestronglyMeasurable
  · exact hint_F z hz
  · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
    intro t ht
    have hre : 0 < (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)).re := by
      rw [re_one_add_I_mul_ofReal]; exact zero_lt_one
    have hcp : ContinuousAt (fun s : ℝ => (1 + Complex.I * ((s / (2 * z) : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ)) t :=
      ContinuousAt.comp (g := fun u : ℂ => u ^ ((p - 1 : ℝ) : ℂ))
        (continuousAt_cpow_const (Or.inl hre))
        (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const _)))).continuousAt
    have hrp : ContinuousAt (fun s : ℝ => ((Real.exp (-s) * s ^ p : ℝ) : ℂ)) t :=
      Complex.continuous_ofReal.continuousAt.comp
        ((Real.continuous_exp.comp continuous_neg).mul (continuous_id.rpow_const fun _ => Or.inr hp.le)).continuousAt
    have hlin : ContinuousAt (fun s : ℝ => -Complex.I * ((s / (2 * z ^ 2) : ℝ) : ℂ)) t :=
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const _))).continuousAt
    exact (hrp.mul ((continuousAt_const.mul hcp).mul hlin)).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    have ht0 : 0 < t := ht
    have hw0 : 0 < w := by linarith [hw.1]
    simp only [F', norm_mul, Complex.norm_real, norm_neg, Complex.norm_I, one_mul,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)),
      Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (div_nonneg ht0.le (by positivity : 0 ≤ 2 * w ^ 2))]
    have hcp : ‖(1 + Complex.I * ((t / (2 * w) : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ)‖ ≤ (1 + 1 / z) ^ p * (1 + t) ^ p := by
      have h1 := norm_one_add_I_mul_cpow_sub_one_le hp (div_nonneg ht0.le (by linarith : 0 ≤ 2 * w))
      have h2 : 1 + t / (2 * w) ≤ (1 + 1 / z) * (1 + t) := by
        have hzw : t / (2 * w) ≤ t / z := by
          rw [div_le_div_iff₀ (by linarith) hz]; nlinarith [hw.1]
        have : 0 ≤ 1 / z := by positivity
        nlinarith [show t / z = 1 / z * t by ring]
      calc ‖(1 + Complex.I * ((t / (2 * w) : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ)‖
          ≤ (1 + t / (2 * w)) ^ p := h1
        _ ≤ ((1 + 1 / z) * (1 + t)) ^ p := Real.rpow_le_rpow (by positivity) h2 hp.le
        _ = (1 + 1 / z) ^ p * (1 + t) ^ p := Real.mul_rpow (by positivity) (by linarith)
    have hdiv : t / (2 * w ^ 2) ≤ (2 / z ^ 2) * t := by
      have hw2 : z ^ 2 / 4 ≤ w ^ 2 := by nlinarith [hw.1]
      rw [div_le_iff₀ (by positivity)]
      have : (2 / z ^ 2) * t * (2 * w ^ 2) = t * (4 * w ^ 2 / z ^ 2) := by ring
      rw [this]
      have hge1 : 1 ≤ 4 * w ^ 2 / z ^ 2 := by rw [one_le_div (sq_pos_of_pos hz)]; linarith
      nlinarith
    have htp1 : t ^ p * t = t ^ (p + 1) := (Real.rpow_add_one ht0.ne' p).symm
    have hpre_nn : 0 ≤ Real.exp (-t) * t ^ p := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)
    calc
      Real.exp (-t) * t ^ p * (p * ‖(1 + Complex.I * ((t / (2 * w) : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ)‖ *
          (t / (2 * w ^ 2)))
        ≤ Real.exp (-t) * t ^ p * (p * ((1 + 1 / z) ^ p * (1 + t) ^ p) * ((2 / z ^ 2) * t)) := by gcongr
      _ = (p * (2 / z ^ 2) * (1 + 1 / z) ^ p) * (Real.exp (-t) * (t ^ p * t) * (1 + t) ^ p) := by ring
      _ = bound t := by simp only [bound, htp1]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w hw
    have hw0 : 0 < w := by linarith [hw.1]
    have hdiv_d : HasDerivAt (fun u : ℝ => t / (2 * u)) (-(t / (2 * w ^ 2))) w := by
      have h1 : HasDerivAt (fun u : ℝ => (2 : ℝ) * u) 2 w := by
        simpa using (hasDerivAt_id w).const_mul (2 : ℝ)
      have h2 := (h1.inv (mul_ne_zero two_ne_zero hw0.ne')).const_mul t
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [div_eq_mul_inv])).congr_deriv ?_
      field_simp [hw0.ne']
    have hlin : HasDerivAt (fun u : ℝ => (1 : ℂ) + Complex.I * ((t / (2 * u) : ℝ) : ℂ))
        (-Complex.I * ((t / (2 * w ^ 2) : ℝ) : ℂ)) w := by
      have h := (hdiv_d.ofReal_comp.const_mul Complex.I).const_add (1 : ℂ)
      refine h.congr_deriv ?_; push_cast; ring
    have hcp_c := (Complex.hasStrictDerivAt_cpow_const
      (x := (1 : ℂ) + Complex.I * ((t / (2 * w) : ℝ) : ℂ)) (c := (p : ℂ))
      (Or.inl (by rw [re_one_add_I_mul_ofReal]; exact zero_lt_one))).hasDerivAt
    have hcp := (hcp_c.scomp w hlin).const_mul ((Real.exp (-t) * t ^ p : ℝ) : ℂ)
    refine hcp.congr_deriv ?_
    simp only [F', smul_eq_mul]
    have : (p : ℂ) - 1 = ((p - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this]; ring

/-- Large-z asymptotics of H_α^{(1)}(z) and its derivative for α > 1/2 and z ≥ 1. -/
lemma hankelH1_large_z {α : ℝ} (hα : 1 / 2 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 1 ≤ z →
      ‖hankelH1 α z - ((Real.sqrt (2 / (Real.pi * z)) : ℝ) : ℂ) * hankelPhase α z‖ ≤
        C * z ^ (-(3 / 2 : ℝ)) ∧
      ‖hankelH1D1 α z - Complex.I * ((Real.sqrt (2 / (Real.pi * z)) : ℝ) : ℂ) * hankelPhase α z‖ ≤
        C * z ^ (-(3 / 2 : ℝ)) := by
  set p := α - 1 / 2
  have hp : 0 < p := by simp only [p]; linarith
  have hgam_pos : 0 < Real.Gamma (α + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hdom_int : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (p + 1) * (1 + t) ^ p) (Ioi 0) :=
    integrableOn_exp_neg_rpow_one_add (by linarith : 0 < p + 1) p hp.le
  set M := ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (p + 1) * (1 + t) ^ p
  have hM_nn : 0 ≤ M := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _)) (Real.rpow_nonneg (by linarith [ht.out]) _)
  -- Bound ‖hankelI p z - Γ(p + 1)‖ ≤ (p/2 * M) / z and ‖hankelID1 p z‖ ≤ (p/2 * M) / z^2 for z ≥ 1!
  have hI_err : ∀ z : ℝ, 1 ≤ z → ‖hankelI p z - ((Real.Gamma (p + 1) : ℝ) : ℂ)‖ ≤ (p / 2 * M) / z := by
    intro z hz1
    have hz : 0 < z := by linarith
    have hgam_int : ((Real.Gamma (p + 1) : ℝ) : ℂ) =
        ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ p : ℝ) : ℂ) := by
      have hof : (∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ p : ℝ) : ℂ)) =
          ((∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ p : ℝ) : ℂ) := integral_ofReal
      rw [hof, Real.Gamma_eq_integral (by linarith)]
      congr 1
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [add_sub_cancel_right]
    have hint1 : IntegrableOn (fun t : ℝ => ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
        (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ)) (Ioi 0) := by
      have hdom := integrableOn_exp_neg_rpow_one_add hp p hp.le
      refine hdom.mono' ?_ ?_
      · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
        intro t ht
        have hre : 0 < (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)).re := by
          rw [re_one_add_I_mul_ofReal]; exact zero_lt_one
        have hcp : ContinuousAt (fun s : ℝ => (1 + Complex.I * ((s / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ)) t :=
          ContinuousAt.comp (g := fun u : ℂ => u ^ (p : ℂ))
            (continuousAt_cpow_const (Or.inl hre))
            (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const _)))).continuousAt
        have hrp : ContinuousAt (fun s : ℝ => ((Real.exp (-s) * s ^ p : ℝ) : ℂ)) t :=
          Complex.continuous_ofReal.continuousAt.comp
            ((Real.continuous_exp.comp continuous_neg).mul (continuous_id.rpow_const fun _ => Or.inr hp.le)).continuousAt
        exact (hrp.mul hcp).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _))]
        have h1 : ‖(1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ)‖ ≤ (1 + t) ^ p := by
          calc ‖(1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ)‖
              ≤ (1 + |t / (2 * z)|) ^ p := norm_one_add_I_mul_cpow_le hp.le (t / (2 * z))
            _ ≤ (1 + t) ^ p := by
                rw [abs_of_pos (div_pos ht0 (by linarith))]
                have : t / (2 * z) ≤ t := div_le_self ht0.le (by linarith)
                exact Real.rpow_le_rpow (by positivity) (by linarith) hp.le
        have hpre_nn : 0 ≤ Real.exp (-t) * t ^ p := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)
        exact mul_le_mul_of_nonneg_left h1 hpre_nn
    have hint2 : IntegrableOn (fun t : ℝ => ((Real.exp (-t) * t ^ p : ℝ) : ℂ)) (Ioi 0) := by
      have h0 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ p) (Ioi 0) := by
        simpa [add_sub_cancel_right] using Real.GammaIntegral_convergent (show 0 < p + 1 by linarith)
      exact h0.ofReal
    have hdiff_eq : hankelI p z - ((Real.Gamma (p + 1) : ℝ) : ℂ) =
        ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
          ((1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ) - 1) := by
      unfold hankelI
      rw [hgam_int, ← MeasureTheory.integral_sub (μ := volume.restrict (Ioi (0 : ℝ))) hint1 hint2]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    rw [hdiff_eq]
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        ‖((Real.exp (-t) * t ^ p : ℝ) : ℂ) * ((1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ) - 1)‖ ≤
          (p / (2 * z)) * (Real.exp (-t) * t ^ (p + 1) * (1 + t) ^ p) := by
      intro t ht
      have ht0 : 0 < t := ht
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _))]
      -- MVT on s ↦ (1 + s * I * (t / (2*z))) ^ p on [0, 1]
      set y := t / (2 * z)
      have hy0 : 0 < y := div_pos ht0 (by linarith)
      have hy_le : y ≤ t := div_le_self ht0.le (by linarith)
      have hderiv_s : ∀ s ∈ Icc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ => ((1 : ℂ) + Complex.I * ((u * y : ℝ) : ℂ)) ^ (p : ℂ))
            ((p : ℂ) * ((1 : ℂ) + Complex.I * ((s * y : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ) *
              (Complex.I * (y : ℂ))) s := by
        intro s _
        have hlin : HasDerivAt (fun u : ℝ => (1 : ℂ) + Complex.I * ((u * y : ℝ) : ℂ))
            (Complex.I * (y : ℂ)) s := by
          have h1 : HasDerivAt (fun u : ℝ => u * y) y s := by simpa using (hasDerivAt_id s).mul_const y
          exact (h1.ofReal_comp.const_mul Complex.I).const_add (1 : ℂ)
        have hcp_c := (Complex.hasStrictDerivAt_cpow_const
          (x := (1 : ℂ) + Complex.I * ((s * y : ℝ) : ℂ)) (c := (p : ℂ))
          (Or.inl (by simp))).hasDerivAt
        refine (hcp_c.scomp s hlin).congr_deriv ?_
        simp only [smul_eq_mul]
        have : (p : ℂ) - 1 = ((p - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this]; ring
      have hnorm_s : ∀ s ∈ Icc (0 : ℝ) 1,
          ‖(p : ℂ) * ((1 : ℂ) + Complex.I * ((s * y : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ) * (Complex.I * (y : ℂ))‖ ≤
            p * (1 + t) ^ p * y := by
        intro s hs
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le, norm_mul,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hy0.le]
        have hsy_nn : 0 ≤ s * y := mul_nonneg hs.1 hy0.le
        have hsy_le : s * y ≤ t := le_trans (mul_le_of_le_one_left hy0.le hs.2) hy_le
        have hcp := norm_one_add_I_mul_cpow_sub_one_le hp hsy_nn
        have hcp2 : (1 + s * y) ^ p ≤ (1 + t) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp.le
        have : ‖((1 : ℂ) + Complex.I * ((s * y : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ)‖ ≤ (1 + t) ^ p :=
          le_trans hcp hcp2
        gcongr
      have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u : ℝ => ((1 : ℂ) + Complex.I * ((u * y : ℝ) : ℂ)) ^ (p : ℂ))
        (f' := fun s => (p : ℂ) * ((1 : ℂ) + Complex.I * ((s * y : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ) *
          (Complex.I * (y : ℂ)))
        (s := Icc (0 : ℝ) 1) (C := p * (1 + t) ^ p * y)
        (fun s hs => (hderiv_s s hs).hasDerivWithinAt) hnorm_s (convex_Icc 0 1)
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      simp only [zero_mul, Complex.ofReal_zero, mul_zero, add_zero, Complex.one_cpow, one_mul,
        sub_zero, Real.norm_of_nonneg zero_le_one, mul_one] at hlip
      have htp1 : t ^ p * t = t ^ (p + 1) := (Real.rpow_add_one ht0.ne' p).symm
      have hpre_nn : 0 ≤ Real.exp (-t) * t ^ p := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)
      calc
        Real.exp (-t) * t ^ p * ‖(1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ) - 1‖
          ≤ Real.exp (-t) * t ^ p * (p * (1 + t) ^ p * (t / (2 * z))) := mul_le_mul_of_nonneg_left hlip hpre_nn
        _ = (p / (2 * z)) * (Real.exp (-t) * (t ^ p * t) * (1 + t) ^ p) := by ring
        _ = (p / (2 * z)) * (Real.exp (-t) * t ^ (p + 1) * (1 + t) ^ p) := by rw [htp1]
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le (μ := volume.restrict (Ioi (0 : ℝ)))
      (hdom_int.const_mul (p / (2 * z)))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hpt t ht)
    rw [MeasureTheory.integral_const_mul] at hnorm
    linarith [show p / (2 * z) * M = (p / 2 * M) / z by ring]
  have hID1_err : ∀ z : ℝ, 1 ≤ z → ‖hankelID1 p z‖ ≤ (p / 2 * M) / z ^ 2 := by
    intro z hz1
    have hz : 0 < z := by linarith
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        ‖((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
          ((p : ℂ) * (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ) *
            (-Complex.I * ((t / (2 * z ^ 2) : ℝ) : ℂ)))‖ ≤
          (p / (2 * z ^ 2)) * (Real.exp (-t) * t ^ (p + 1) * (1 + t) ^ p) := by
      intro t ht
      have ht0 : 0 < t := ht
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_neg,
        Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)),
        Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (div_nonneg ht0.le (by positivity))]
      have hcp : ‖(1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ)‖ ≤ (1 + t) ^ p := by
        calc ‖(1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ)‖
            ≤ (1 + t / (2 * z)) ^ p := norm_one_add_I_mul_cpow_sub_one_le hp (div_nonneg ht0.le (by linarith))
          _ ≤ (1 + t) ^ p := Real.rpow_le_rpow (by positivity) (by linarith [div_le_self ht0.le (by linarith : (1 : ℝ) ≤ 2 * z)]) hp.le
      have htp1 : t ^ p * t = t ^ (p + 1) := (Real.rpow_add_one ht0.ne' p).symm
      have hpre_nn : 0 ≤ Real.exp (-t) * t ^ p := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)
      calc
        Real.exp (-t) * t ^ p * (p * ‖(1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ)‖ *
            (t / (2 * z ^ 2)))
          ≤ Real.exp (-t) * t ^ p * (p * (1 + t) ^ p * (t / (2 * z ^ 2))) := by gcongr
        _ = (p / (2 * z ^ 2)) * (Real.exp (-t) * (t ^ p * t) * (1 + t) ^ p) := by ring
        _ = (p / (2 * z ^ 2)) * (Real.exp (-t) * t ^ (p + 1) * (1 + t) ^ p) := by rw [htp1]
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le (μ := volume.restrict (Ioi (0 : ℝ)))
      (hdom_int.const_mul (p / (2 * z ^ 2)))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hpt t ht)
    rw [MeasureTheory.integral_const_mul] at hnorm
    change ‖hankelID1 p z‖ ≤ p / (2 * z ^ 2) * M at hnorm
    linarith [show p / (2 * z ^ 2) * M = (p / 2 * M) / z ^ 2 by ring]
  -- Relate hankelH1D1 α z to hankelI and hankelID1 via uniqueness of HasDerivAt!
  have hH1D1_eq : ∀ z : ℝ, 0 < z →
      hankelH1D1 α z = ((Real.sqrt (2 / (Real.pi * z)) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ) *
        hankelPhase α z *
        ((Complex.I - 1 / (2 * (z : ℂ))) * hankelI p z + hankelID1 p z) := by
    intro z hz
    have hd1 := hasDerivAt_hankelH1 hα hz
    have hsqrt_d : HasDerivAt (fun w : ℝ => ((Real.sqrt (2 / (Real.pi * w)) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ))
        (((-(1 / (2 * z)) * (Real.sqrt (2 / (Real.pi * z)) / Real.Gamma (α + 1 / 2)) : ℝ) : ℂ)) z := by
      have hrew : (fun w : ℝ => Real.sqrt (2 / (Real.pi * w)) / Real.Gamma (α + 1 / 2)) =ᶠ[𝓝 z]
          fun w => (Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2)) * w ^ (-(1 / 2 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds hz] with w hw
        rw [sqrt_two_div_pi_mul hw]; ring
      have hr : HasDerivAt (fun w : ℝ => (Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2)) * w ^ (-(1 / 2 : ℝ)))
          ((Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2)) * (-(1 / 2 : ℝ) * z ^ (-(1 / 2 : ℝ) - 1))) z := by
        simpa using ((hasDerivAt_id z).rpow_const (Or.inl hz.ne') (p := -(1 / 2 : ℝ))).const_mul _
      have hr' := (hr.congr_of_eventuallyEq hrew).ofReal_comp
      refine hr'.congr_deriv ?_
      congr 1
      rw [sqrt_two_div_pi_mul hz, Real.rpow_sub hz, Real.rpow_one]
      ring
    have hph_d : HasDerivAt (hankelPhase α) (Complex.I * hankelPhase α z) z := by
      unfold hankelPhase
      have hlin : HasDerivAt (fun w : ℝ => Complex.I * ((w : ℂ) - ((α + 1 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)))
          Complex.I z := by
        simpa using ((hasDerivAt_id z).ofReal_comp.sub_const _).const_mul Complex.I
      exact hlin.cexp.congr_deriv (by ring)
    have hI_d := hasDerivAt_hankelI hp hz
    have hd2 := (hsqrt_d.mul hph_d).mul hI_d
    have hfn : (fun w : ℝ => ((Real.sqrt (2 / (Real.pi * w)) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ)) *
        hankelPhase α * hankelI p = hankelH1 α := rfl
    rw [hfn] at hd2
    have heq := hd1.unique hd2
    rw [heq]
    simp only [Pi.mul_apply]
    set S := ((Real.sqrt (2 / (Real.pi * z)) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ)
    set E := hankelPhase α z
    set I0 := hankelI p z
    set I1 := hankelID1 p z
    have hS_eq : (((-(1 / (2 * z)) * (Real.sqrt (2 / (Real.pi * z)) / Real.Gamma (α + 1 / 2)) : ℝ) : ℂ)) =
        -(1 / (2 * (z : ℂ))) * S := by simp only [S]; push_cast; ring
    rw [hS_eq]
    ring
  -- Now finish both bounds with one uniform constant C!
  set K := Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2)
  have hK_pos : 0 < K := by positivity
  refine ⟨K * (2 * p * M + Real.Gamma (p + 1) + 1), by positivity, fun z hz1 => ?_⟩
  have hz : 0 < z := by linarith
  have hph : ‖hankelPhase α z‖ = 1 := by unfold hankelPhase; rw [Complex.norm_exp]; simp
  have hsqrt_split : Real.sqrt (2 / (Real.pi * z)) = Real.sqrt (2 / Real.pi) * z ^ (-(1 / 2 : ℝ)) :=
    sqrt_two_div_pi_mul hz
  have hz32 : z ^ (-(1 / 2 : ℝ)) / z = z ^ (-(3 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one z, ← Real.rpow_add hz]; congr 1; ring
  have hgp1 : p + 1 = α + 1 / 2 := by simp only [p]; ring
  have hgam_ne : (Real.Gamma (α + 1 / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgam_pos.ne'
  constructor
  · have hrew : hankelH1 α z - ((Real.sqrt (2 / (Real.pi * z)) : ℝ) : ℂ) * hankelPhase α z =
        ((Real.sqrt (2 / (Real.pi * z)) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ) * hankelPhase α z *
          (hankelI p z - ((Real.Gamma (p + 1) : ℝ) : ℂ)) := by
      rw [hankelH1_eq_hankelI, hgp1, Complex.ofReal_div]
      set R := ((Real.sqrt (2 / (Real.pi * z)) : ℝ) : ℂ)
      set G := ((Real.Gamma (α + 1 / 2) : ℝ) : ℂ)
      set E := hankelPhase α z
      set I0 := hankelI p z
      field_simp [hgam_ne]
    rw [hrew, norm_mul, norm_mul, hph, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      hsqrt_split]
    have hI := hI_err z hz1
    calc
      Real.sqrt (2 / Real.pi) * z ^ (-(1 / 2 : ℝ)) / Real.Gamma (α + 1 / 2) *
          ‖hankelI p z - ((Real.Gamma (p + 1) : ℝ) : ℂ)‖
        ≤ Real.sqrt (2 / Real.pi) * z ^ (-(1 / 2 : ℝ)) / Real.Gamma (α + 1 / 2) * ((p / 2 * M) / z) := by gcongr
      _ = K * (p / 2 * M) * (z ^ (-(1 / 2 : ℝ)) / z) := by simp only [K]; ring
      _ = K * (p / 2 * M) * z ^ (-(3 / 2 : ℝ)) := by rw [hz32]
      _ ≤ K * (2 * p * M + Real.Gamma (p + 1) + 1) * z ^ (-(3 / 2 : ℝ)) := by
          gcongr
          have : 0 ≤ Real.Gamma (p + 1) := (Real.Gamma_pos_of_pos (by linarith)).le
          nlinarith
  · have hrew : hankelH1D1 α z - Complex.I * ((Real.sqrt (2 / (Real.pi * z)) : ℝ) : ℂ) * hankelPhase α z =
        ((Real.sqrt (2 / (Real.pi * z)) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ) * hankelPhase α z *
          (Complex.I * (hankelI p z - ((Real.Gamma (p + 1) : ℝ) : ℂ)) -
            (1 / (2 * (z : ℂ))) * hankelI p z + hankelID1 p z) := by
      rw [hH1D1_eq z hz, hgp1, Complex.ofReal_div]
      set R := ((Real.sqrt (2 / (Real.pi * z)) : ℝ) : ℂ)
      set G := ((Real.Gamma (α + 1 / 2) : ℝ) : ℂ)
      set E := hankelPhase α z
      set I0 := hankelI p z
      set I1 := hankelID1 p z
      field_simp [hgam_ne]; ring
    rw [hrew, norm_mul, norm_mul, hph, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      hsqrt_split]
    have hI := hI_err z hz1
    have hI1 := hID1_err z hz1
    have hI0_le : ‖hankelI p z‖ ≤ Real.Gamma (p + 1) + p / 2 * M := by
      have h1 : ‖hankelI p z‖ ≤ ‖hankelI p z - ((Real.Gamma (p + 1) : ℝ) : ℂ)‖ + ‖((Real.Gamma (p + 1) : ℝ) : ℂ)‖ := by
        simpa using norm_add_le (hankelI p z - ((Real.Gamma (p + 1) : ℝ) : ℂ)) ((Real.Gamma (p + 1) : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by linarith)).le] at h1
      have hdiv_le : (p / 2 * M) / z ≤ p / 2 * M := div_le_self (by positivity) hz1
      linarith
    have hbr_le : ‖Complex.I * (hankelI p z - ((Real.Gamma (p + 1) : ℝ) : ℂ)) -
          (1 / (2 * (z : ℂ))) * hankelI p z + hankelID1 p z‖ ≤
        (2 * p * M + Real.Gamma (p + 1) + 1) / z := by
      have h1 : ‖Complex.I * (hankelI p z - ((Real.Gamma (p + 1) : ℝ) : ℂ)) -
            (1 / (2 * (z : ℂ))) * hankelI p z + hankelID1 p z‖ ≤
          ‖hankelI p z - ((Real.Gamma (p + 1) : ℝ) : ℂ)‖ +
            (1 / (2 * z)) * ‖hankelI p z‖ + ‖hankelID1 p z‖ := by
        calc
          ‖Complex.I * (hankelI p z - ((Real.Gamma (p + 1) : ℝ) : ℂ)) -
              (1 / (2 * (z : ℂ))) * hankelI p z + hankelID1 p z‖
            ≤ ‖Complex.I * (hankelI p z - ((Real.Gamma (p + 1) : ℝ) : ℂ)) -
                (1 / (2 * (z : ℂ))) * hankelI p z‖ + ‖hankelID1 p z‖ := norm_add_le _ _
          _ ≤ ‖Complex.I * (hankelI p z - ((Real.Gamma (p + 1) : ℝ) : ℂ))‖ +
                ‖(1 / (2 * (z : ℂ))) * hankelI p z‖ + ‖hankelID1 p z‖ := by
                gcongr; exact norm_sub_le _ _
          _ = ‖hankelI p z - ((Real.Gamma (p + 1) : ℝ) : ℂ)‖ +
                (1 / (2 * z)) * ‖hankelI p z‖ + ‖hankelID1 p z‖ := by
                rw [norm_mul, Complex.norm_I, one_mul, norm_mul, norm_div, norm_one, norm_mul,
                  Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hz.le]
      have hz2_le : (p / 2 * M) / z ^ 2 ≤ (p / 2 * M) / z := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hz) hz]
        exact mul_le_mul_of_nonneg_left (by nlinarith : z ≤ z ^ 2) (by positivity : 0 ≤ p / 2 * M)
      have h2_le : (1 / (2 * z)) * ‖hankelI p z‖ ≤ (Real.Gamma (p + 1) / 2 + p / 4 * M) / z := by
        calc (1 / (2 * z)) * ‖hankelI p z‖
            ≤ (1 / (2 * z)) * (Real.Gamma (p + 1) + p / 2 * M) := by gcongr
          _ = (Real.Gamma (p + 1) / 2 + p / 4 * M) / z := by ring
      have hgp_nn : 0 ≤ Real.Gamma (p + 1) := (Real.Gamma_pos_of_pos (by linarith)).le
      have hpm_nn : 0 ≤ p * M := mul_nonneg hp.le hM_nn
      calc
        ‖Complex.I * (hankelI p z - ((Real.Gamma (p + 1) : ℝ) : ℂ)) -
            (1 / (2 * (z : ℂ))) * hankelI p z + hankelID1 p z‖
          ≤ (p / 2 * M) / z + (Real.Gamma (p + 1) / 2 + p / 4 * M) / z + (p / 2 * M) / z := by linarith
        _ = (5 / 4 * (p * M) + Real.Gamma (p + 1) / 2) / z := by ring
        _ ≤ (2 * p * M + Real.Gamma (p + 1) + 1) / z := by
            exact div_le_div_of_nonneg_right (by linarith) hz.le
    calc
      Real.sqrt (2 / Real.pi) * z ^ (-(1 / 2 : ℝ)) / Real.Gamma (α + 1 / 2) *
          ‖Complex.I * (hankelI p z - ((Real.Gamma (p + 1) : ℝ) : ℂ)) -
            (1 / (2 * (z : ℂ))) * hankelI p z + hankelID1 p z‖
        ≤ Real.sqrt (2 / Real.pi) * z ^ (-(1 / 2 : ℝ)) / Real.Gamma (α + 1 / 2) *
            ((2 * p * M + Real.Gamma (p + 1) + 1) / z) := by gcongr
      _ = K * (2 * p * M + Real.Gamma (p + 1) + 1) * (z ^ (-(1 / 2 : ℝ)) / z) := by simp only [K]; ring
      _ = K * (2 * p * M + Real.Gamma (p + 1) + 1) * z ^ (-(3 / 2 : ℝ)) := by rw [hz32]

/-- Constant Wronskian J_α(z) Y'_α(z) - J'_α(z) Y_α(z) = 2 / (π z) for α > 1/2 and z > 0. -/
lemma wronskian_besselJ_besselY {α z : ℝ} (hα : 1 / 2 < α) (hz : 0 < z) :
    besselJ α z * besselYD1 α z - besselJD1 α z * besselY α z = 2 / (Real.pi * z) := by
  let W : ℝ → ℝ := fun w => w * (besselJ α w * besselYD1 α w - besselJD1 α w * besselY α w)
  have hW_deriv : ∀ w ∈ Ioi (0 : ℝ), HasDerivAt W 0 w := by
    intro w hw
    have hw0 : 0 < w := hw
    have hJ := hasDerivAt_besselJ hα hw0
    have hJD := hasDerivAt_besselJD1 hα hw0
    have hY := hasDerivAt_besselY hα hw0
    have hYD := hasDerivAt_besselYD1 hα hw0
    have hdiff := (hJ.mul hYD).sub (hJD.mul hY)
    refine ((hasDerivAt_id w).mul hdiff).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
    field_simp [hw0.ne']
    ring
  -- W is constant on Ioi 0
  have hW_const : ∀ w : ℝ, 0 < w → W w = W z := by
    intro w hw
    have hconv : Convex ℝ (Ioi (0 : ℝ)) := convex_Ioi (0 : ℝ)
    exact hconv.is_const_of_fderivWithin_eq_zero
      (fun x hx => (hW_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [((hW_deriv x hx).hasFDerivAt.hasFDerivWithinAt).fderivWithin (isOpen_Ioi.uniqueDiffWithinAt hx)]
        simp) hw hz
  -- Compute lim_{w → ∞} W w = 2 / π using hankelH1_large_z!
  obtain ⟨C, hC, hlarge⟩ := hankelH1_large_z hα
  have hW_lim : Tendsto W atTop (𝓝 (2 / Real.pi)) := by
    -- Express W w = w * (conj(H_α(w)) * H'_α(w)).im
    have hW_im : ∀ w : ℝ, 0 < w →
        W w = w * ((starRingEnd ℂ (hankelH1 α w)) * hankelH1D1 α w).im := by
      intro w hw
      simp only [W, ← hankelH1_re_eq_besselJ hα hw, besselY, besselJD1, besselYD1,
        Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    -- Asymptotics of conj(H) * H' = (2 / (π w)) * I + O(w^(-2))
    have hdom_lim : Tendsto (fun w : ℝ => (2 * C * Real.sqrt (2 / Real.pi) + C ^ 2) / w) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ hdom_lim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw1
    have hw : 0 < w := by linarith
    obtain ⟨h0, h1⟩ := hlarge w hw1
    set A : ℂ := ((Real.sqrt (2 / (Real.pi * w)) : ℝ) : ℂ) * hankelPhase α w
    set e0 : ℂ := hankelH1 α w - A
    set e1 : ℂ := hankelH1D1 α w - Complex.I * A
    have hA_norm : ‖A‖ = Real.sqrt (2 / (Real.pi * w)) := by
      simp only [A, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hph : ‖hankelPhase α w‖ = 1 := by unfold hankelPhase; rw [Complex.norm_exp]; simp
      rw [hph, mul_one]
    have hAA : ((starRingEnd ℂ A) * (Complex.I * A)).im = 2 / (Real.pi * w) := by
      have h1 : (starRingEnd ℂ A) * (Complex.I * A) = Complex.I * ((‖A‖ ^ 2 : ℝ) : ℂ) := by
        rw [← mul_assoc, mul_comm (starRingEnd ℂ A) Complex.I, mul_assoc,
          Complex.conj_mul']
        simp
      rw [h1, hA_norm, Real.sq_sqrt (by positivity : 0 ≤ 2 / (Real.pi * w)),
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hsplit : (starRingEnd ℂ (hankelH1 α w)) * hankelH1D1 α w - (starRingEnd ℂ A) * (Complex.I * A) =
        (starRingEnd ℂ A) * e1 + (starRingEnd ℂ e0) * (Complex.I * A) + (starRingEnd ℂ e0) * e1 := by
      have hH0 : hankelH1 α w = A + e0 := by simp only [e0]; ring
      have hH1 : hankelH1D1 α w = Complex.I * A + e1 := by simp only [e1]; ring
      rw [hH0, hH1, map_add]; ring
    have hdiff_im : |W w - 2 / Real.pi| ≤
        w * (‖A‖ * ‖e1‖ + ‖e0‖ * ‖A‖ + ‖e0‖ * ‖e1‖) := by
      rw [hW_im w hw]
      have h2pi : 2 / Real.pi = w * (2 / (Real.pi * w)) := by field_simp [hw.ne', Real.pi_ne_zero]
      rw [h2pi, ← hAA, ← mul_sub, abs_mul, abs_of_pos hw, ← Complex.sub_im, hsplit]
      have him_le := Complex.abs_im_le_norm ((starRingEnd ℂ A) * e1 + (starRingEnd ℂ e0) * (Complex.I * A) +
        (starRingEnd ℂ e0) * e1)
      have htri : ‖(starRingEnd ℂ A) * e1 + (starRingEnd ℂ e0) * (Complex.I * A) + (starRingEnd ℂ e0) * e1‖ ≤
          ‖A‖ * ‖e1‖ + ‖e0‖ * ‖A‖ + ‖e0‖ * ‖e1‖ := by
        calc
          ‖(starRingEnd ℂ A) * e1 + (starRingEnd ℂ e0) * (Complex.I * A) + (starRingEnd ℂ e0) * e1‖
            ≤ ‖(starRingEnd ℂ A) * e1 + (starRingEnd ℂ e0) * (Complex.I * A)‖ + ‖(starRingEnd ℂ e0) * e1‖ :=
                norm_add_le _ _
          _ ≤ ‖(starRingEnd ℂ A) * e1‖ + ‖(starRingEnd ℂ e0) * (Complex.I * A)‖ + ‖(starRingEnd ℂ e0) * e1‖ := by
                gcongr; exact norm_add_le _ _
          _ = ‖A‖ * ‖e1‖ + ‖e0‖ * ‖A‖ + ‖e0‖ * ‖e1‖ := by simp
      exact mul_le_mul_of_nonneg_left (le_trans him_le htri) hw.le
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    have hsqrt_split : Real.sqrt (2 / (Real.pi * w)) = Real.sqrt (2 / Real.pi) * w ^ (-(1 / 2 : ℝ)) :=
      sqrt_two_div_pi_mul hw
    have hw_pow1 : w * (w ^ (-(1 / 2 : ℝ)) * w ^ (-(3 / 2 : ℝ))) = 1 / w := by
      calc w * (w ^ (-(1 / 2 : ℝ)) * w ^ (-(3 / 2 : ℝ)))
          = w ^ (1 : ℝ) * w ^ (-2 : ℝ) := by
              rw [Real.rpow_one, ← Real.rpow_add hw]; norm_num
        _ = w ^ (-1 : ℝ) := by rw [← Real.rpow_add hw]; norm_num
        _ = 1 / w := by rw [Real.rpow_neg_one, one_div]
    have hw_pow2 : w * (w ^ (-(3 / 2 : ℝ)) * w ^ (-(3 / 2 : ℝ))) ≤ 1 / w := by
      calc w * (w ^ (-(3 / 2 : ℝ)) * w ^ (-(3 / 2 : ℝ)))
          = w ^ (1 : ℝ) * w ^ (-3 : ℝ) := by
              rw [Real.rpow_one, ← Real.rpow_add hw]; norm_num
        _ = w ^ (-2 : ℝ) := by rw [← Real.rpow_add hw]; norm_num
        _ = (w ^ 2)⁻¹ := by rw [Real.rpow_neg hw.le, Real.rpow_two]
        _ ≤ w⁻¹ := inv_anti₀ hw (by nlinarith)
        _ = 1 / w := (one_div w).symm
    have h1' : ‖e1‖ ≤ C * w ^ (-(3 / 2 : ℝ)) := by simpa only [e1, A, mul_assoc] using h1
    calc
      |W w - 2 / Real.pi|
        ≤ w * (‖A‖ * ‖e1‖ + ‖e0‖ * ‖A‖ + ‖e0‖ * ‖e1‖) := hdiff_im
      _ ≤ w * (Real.sqrt (2 / (Real.pi * w)) * (C * w ^ (-(3 / 2 : ℝ))) +
            (C * w ^ (-(3 / 2 : ℝ))) * Real.sqrt (2 / (Real.pi * w)) +
            (C * w ^ (-(3 / 2 : ℝ))) * (C * w ^ (-(3 / 2 : ℝ)))) := by rw [hA_norm]; gcongr
      _ = 2 * C * Real.sqrt (2 / Real.pi) * (w * (w ^ (-(1 / 2 : ℝ)) * w ^ (-(3 / 2 : ℝ)))) +
            C ^ 2 * (w * (w ^ (-(3 / 2 : ℝ)) * w ^ (-(3 / 2 : ℝ)))) := by rw [hsqrt_split]; ring
      _ ≤ 2 * C * Real.sqrt (2 / Real.pi) * (1 / w) + C ^ 2 * (1 / w) := by
          rw [hw_pow1]; gcongr
      _ = (2 * C * Real.sqrt (2 / Real.pi) + C ^ 2) / w := by ring
  have hW_eq : W z = 2 / Real.pi := by
    have hconst_lim : Tendsto W atTop (𝓝 (W z)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw using (hW_const w hw).symm
    exact tendsto_nhds_unique hconst_lim hW_lim
  have hWz : z * (besselJ α z * besselYD1 α z - besselJD1 α z * besselY α z) = 2 / Real.pi := hW_eq
  rw [eq_div_iff (mul_ne_zero Real.pi_ne_zero hz.ne')]
  have := congr_arg (· * Real.pi) hWz
  field_simp [Real.pi_ne_zero] at this
  linarith

/-- Small-z limits of J_α(z) and J'_α(z) as z → 0⁺ for α > 1/2 (from Poisson's integral). -/
lemma tendsto_besselJ_small {α : ℝ} (hα : 1 / 2 < α) :
    Tendsto (fun z : ℝ => z ^ (-α) * besselJ α z) (𝓝[>] 0)
      (𝓝 ((2 : ℝ) ^ (-α) / Real.Gamma (α + 1))) ∧
    Tendsto (fun z : ℝ => z ^ (1 - α) * besselJD1 α z) (𝓝[>] 0)
      (𝓝 (α * (2 : ℝ) ^ (-α) / Real.Gamma (α + 1))) := by
  set p := α - 1 / 2
  have hp : 0 < p := by simp only [p]; linarith
  let P : ℝ → ℝ := fun z => ∫ u in Ioo (-1 : ℝ) 1, (1 - u ^ 2) ^ p * Real.cos (z * u)
  let P' : ℝ → ℝ := fun z => ∫ u in Ioo (-1 : ℝ) 1, -((1 - u ^ 2) ^ p * u * Real.sin (z * u))
  have hP0 : P 0 = Real.sqrt Real.pi * Real.Gamma (α + 1 / 2) / Real.Gamma (α + 1) := by
    have hb := beta_even_moment hp 0
    simp only [Nat.cast_zero, zero_add, mul_zero, pow_zero, mul_one, Real.Gamma_one_half_eq] at hb
    have hp1 : p + 1 = α + 1 / 2 := by simp only [p]; ring
    have hp32 : p + 3 / 2 = α + 1 := by simp only [p]; ring
    simp only [P, zero_mul, Real.cos_zero, mul_one]
    rw [hb, hp1, hp32]
  have hP_cont : Continuous P := by
    refine MeasureTheory.continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
    · intro z
      refine Continuous.aestronglyMeasurable ?_
      exact (Continuous.rpow_const (continuous_const.sub (continuous_pow 2)) fun _ => Or.inr hp.le).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    · intro z
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _)]
      have h1 : (1 - u ^ 2) ^ p ≤ 1 := Real.rpow_le_one (by nlinarith [hu.1, hu.2]) (by nlinarith [sq_nonneg u]) hp.le
      have h2 : |Real.cos (z * u)| ≤ 1 := Real.abs_cos_le_one _
      nlinarith [Real.rpow_nonneg (by nlinarith [hu.1, hu.2] : 0 ≤ 1 - u ^ 2) p]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
      exact continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  have hP'_cont : Continuous P' := by
    refine MeasureTheory.continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
    · intro z
      refine Continuous.aestronglyMeasurable ?_
      exact (((Continuous.rpow_const (continuous_const.sub (continuous_pow 2)) fun _ => Or.inr hp.le).mul
        continuous_id).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg
    · intro z
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _)]
      have h1 : (1 - u ^ 2) ^ p ≤ 1 := Real.rpow_le_one (by nlinarith [hu.1, hu.2]) (by nlinarith [sq_nonneg u]) hp.le
      have h2 : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le, hu.2.le⟩
      have h3 : |Real.sin (z * u)| ≤ 1 := Real.abs_sin_le_one _
      have h1_nn : 0 ≤ (1 - u ^ 2) ^ p := Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _
      calc (1 - u ^ 2) ^ p * |u| * |Real.sin (z * u)| ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by norm_num
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
      exact (continuous_const.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const))).neg
  have hP_deriv : ∀ z : ℝ, HasDerivAt P (P' z) z := by
    intro z
    let F : ℝ → ℝ → ℝ := fun w u => (1 - u ^ 2) ^ p * Real.cos (w * u)
    let F' : ℝ → ℝ → ℝ := fun w u => -((1 - u ^ 2) ^ p * u * Real.sin (w * u))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := fun _ => (1 : ℝ))
      (μ := volume.restrict (Ioo (-1 : ℝ) 1)) Filter.univ_mem ?_ ?_ ?_ ?_
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_).2
    · exact Eventually.of_forall fun w => Continuous.aestronglyMeasurable
        ((Continuous.rpow_const (continuous_const.sub (continuous_pow 2)) fun _ => Or.inr hp.le).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    · refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono'
        (Continuous.aestronglyMeasurable ((Continuous.rpow_const (continuous_const.sub (continuous_pow 2)) fun _ => Or.inr hp.le).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _)]
      have h1 : (1 - u ^ 2) ^ p ≤ 1 := Real.rpow_le_one (by nlinarith [hu.1, hu.2]) (by nlinarith [sq_nonneg u]) hp.le
      have h2 : |Real.cos (z * u)| ≤ 1 := Real.abs_cos_le_one _
      nlinarith [Real.rpow_nonneg (by nlinarith [hu.1, hu.2] : 0 ≤ 1 - u ^ 2) p]
    · exact Continuous.aestronglyMeasurable
        ((((Continuous.rpow_const (continuous_const.sub (continuous_pow 2)) fun _ => Or.inr hp.le).mul
          continuous_id).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu w _
      have h1u_nn : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have h1_nn : 0 ≤ (1 - u ^ 2) ^ p := Real.rpow_nonneg h1u_nn _
      simp only [F', Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg h1_nn]
      have h1 : (1 - u ^ 2) ^ p ≤ 1 := Real.rpow_le_one h1u_nn (by nlinarith [sq_nonneg u]) hp.le
      have h2 : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le, hu.2.le⟩
      have h3 : |Real.sin (w * u)| ≤ 1 := Real.abs_sin_le_one _
      calc (1 - u ^ 2) ^ p * |u| * |Real.sin (w * u)| ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by norm_num
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _ w _
      have h1 : HasDerivAt (fun t : ℝ => t * u) u w := by simpa using (hasDerivAt_id w).mul_const u
      refine (h1.cos.const_mul ((1 - u ^ 2) ^ p)).congr_deriv ?_
      simp only [F']; ring
  -- Express z^(-α) J_α(z) and z^(1-α) J'_α(z) in terms of P(z) and P'(z)!
  set c0 := (2 : ℝ) ^ (-α) / (Real.Gamma (α + 1 / 2) * Real.sqrt Real.pi)
  have hJ_eq : ∀ z : ℝ, 0 < z → z ^ (-α) * besselJ α z = c0 * P z := by
    intro z hz
    rw [besselJ_eq_poisson hα hz]
    simp only [c0, P]
    rw [Real.div_rpow hz.le two_pos.le, div_eq_mul_inv (z ^ α) ((2 : ℝ) ^ α),
      ← Real.rpow_neg two_pos.le]
    have hzz : z ^ (-α) * z ^ α = 1 := by rw [← Real.rpow_add hz, neg_add_cancel, Real.rpow_zero]
    calc
      z ^ (-α) * (z ^ α * (2 : ℝ) ^ (-α) / (Real.Gamma (α + 1 / 2) * Real.sqrt Real.pi) * P z)
        = (z ^ (-α) * z ^ α) * ((2 : ℝ) ^ (-α) / (Real.Gamma (α + 1 / 2) * Real.sqrt Real.pi) * P z) := by ring
      _ = (2 : ℝ) ^ (-α) / (Real.Gamma (α + 1 / 2) * Real.sqrt Real.pi) * P z := by rw [hzz, one_mul]
  have hJD1_eq : ∀ z : ℝ, 0 < z → z ^ (1 - α) * besselJD1 α z = c0 * (α * P z + z * P' z) := by
    intro z hz
    have heq : besselJ α =ᶠ[𝓝 z] fun w => c0 * (w ^ α * P w) := by
      filter_upwards [Ioi_mem_nhds hz] with w hw
      have h1 := hJ_eq w hw
      have hww : w ^ α * w ^ (-α) = 1 := by rw [← Real.rpow_add hw, add_neg_cancel, Real.rpow_zero]
      calc besselJ α w = (w ^ α * w ^ (-α)) * besselJ α w := by rw [hww, one_mul]
        _ = w ^ α * (w ^ (-α) * besselJ α w) := by ring
        _ = w ^ α * (c0 * P w) := by rw [h1]
        _ = c0 * (w ^ α * P w) := by ring
    have hd1 := hasDerivAt_besselJ hα hz
    have hd2 := ((((hasDerivAt_id z).rpow_const (Or.inl hz.ne') (p := α)).mul (hP_deriv z)).const_mul c0)
    have hEq := hd1.unique (hd2.congr_of_eventuallyEq heq)
    rw [hEq]
    have h1 : z ^ (1 - α) * z ^ (α - 1) = 1 := by
      rw [← Real.rpow_add hz, show 1 - α + (α - 1) = 0 by ring, Real.rpow_zero]
    have h2 : z ^ (1 - α) * z ^ α = z := by
      rw [← Real.rpow_add hz, show 1 - α + α = 1 by ring, Real.rpow_one]
    simp only [id_eq, one_mul]
    calc
      z ^ (1 - α) * (c0 * (α * z ^ (α - 1) * P z + z ^ α * P' z))
        = c0 * (α * (z ^ (1 - α) * z ^ (α - 1)) * P z + (z ^ (1 - α) * z ^ α) * P' z) := by ring
      _ = c0 * (α * P z + z * P' z) := by rw [h1, h2]; ring
  have hc0P0 : c0 * P 0 = (2 : ℝ) ^ (-α) / Real.Gamma (α + 1) := by
    simp only [c0, hP0]
    have hga : Real.Gamma (α + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hga1 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hga, hsq, hga1]
  have hP0_lim : Tendsto P (𝓝[>] 0) (𝓝 (P 0)) := hP_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hP'0_lim : Tendsto P' (𝓝[>] 0) (𝓝 (P' 0)) := hP'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  constructor
  · have hlim : Tendsto (fun z : ℝ => c0 * P z) (𝓝[>] 0) (𝓝 (c0 * P 0)) := hP0_lim.const_mul c0
    rw [hc0P0] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (hJ_eq z hz).symm
  · have hlim : Tendsto (fun z : ℝ => c0 * (α * P z + z * P' z)) (𝓝[>] 0) (𝓝 (c0 * (α * P 0 + 0 * P' 0))) :=
      ((hP0_lim.const_mul α).add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hP'0_lim)).const_mul c0
    have hval : c0 * (α * P 0 + 0 * P' 0) = α * (2 : ℝ) ^ (-α) / Real.Gamma (α + 1) := by
      rw [zero_mul, add_zero, show c0 * (α * P 0) = α * (c0 * P 0) by ring, hc0P0]; ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (hJD1_eq z hz).symm

/-- Small-z limits of Y_α(z) and Y'_α(z) as z → 0⁺ for α > 1/2. -/
lemma tendsto_besselY_small {α : ℝ} (hα : 1 / 2 < α) :
    Tendsto (fun z : ℝ => z ^ α * besselY α z) (𝓝[>] 0)
      (𝓝 (-((2 : ℝ) ^ α * Real.Gamma α / Real.pi))) ∧
    Tendsto (fun z : ℝ => z ^ (α + 1) * besselYD1 α z) (𝓝[>] 0)
      (𝓝 (α * (2 : ℝ) ^ α * Real.Gamma α / Real.pi)) := by
  set p := α - 1 / 2
  have hp : 0 < p := by simp only [p]; linarith
  let J : ℝ → ℂ := fun z => ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
    ((z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) ^ (p : ℂ)
  let J' : ℝ → ℂ := fun z => ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
    ((p : ℂ) * ((z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ))
  -- Identity z^α * hankelH1 α z = (√(2/π) / Γ(α+1/2)) * hankelPhase α z * J z for z > 0
  have hH_eq_J : ∀ z : ℝ, 0 < z →
      ((z ^ α : ℝ) : ℂ) * hankelH1 α z =
        ((Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ) * hankelPhase α z * J z := by
    intro z hz
    rw [hankelH1_eq_hankelI]
    have hsqrt_split : Real.sqrt (2 / (Real.pi * z)) = Real.sqrt (2 / Real.pi) * z ^ (-(1 / 2 : ℝ)) :=
      sqrt_two_div_pi_mul hz
    have hzp : z ^ α * z ^ (-(1 / 2 : ℝ)) = z ^ p := by
      rw [← Real.rpow_add hz, show α + -(1 / 2 : ℝ) = p by simp only [p]; ring]
    have hJ_eq : ((z ^ p : ℝ) : ℂ) * hankelI p z = J z := by
      unfold hankelI J
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have hne1 : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
      have hre : 0 < (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)).re := by
        rw [re_one_add_I_mul_ofReal]; exact zero_lt_one
      have hne2 : (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ≠ 0 := fun h => by rw [h] at hre; simp at hre
      have hmul : (z : ℂ) * (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) = (z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ) := by
        have : z * (t / (2 * z)) = t / 2 := by field_simp [hz.ne']
        calc (z : ℂ) * (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ))
            = (z : ℂ) + Complex.I * ((z * (t / (2 * z)) : ℝ) : ℂ) := by push_cast; ring
          _ = (z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ) := by rw [this]
      have hcpow : ((z ^ p : ℝ) : ℂ) * (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ) =
          ((z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) ^ (p : ℂ) := by
        rw [← hmul, Complex.cpow_def_of_ne_zero hne2, Complex.cpow_def_of_ne_zero (mul_ne_zero hne1 hne2),
          Real.rpow_def_of_pos hz, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        have hargz : (z : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hz.le
        have hlog_mul := Complex.log_mul hne1 hne2 (by rw [hargz, zero_add]; exact Complex.arg_mem_Ioc _)
        rw [hlog_mul, show Complex.log (z : ℂ) = ((Real.log z : ℝ) : ℂ) from (Complex.ofReal_log hz.le).symm]
        push_cast; ring
      calc
        ((z ^ p : ℝ) : ℂ) * (((Real.exp (-t) * t ^ p : ℝ) : ℂ) * (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ))
          = ((Real.exp (-t) * t ^ p : ℝ) : ℂ) * (((z ^ p : ℝ) : ℂ) * (1 + Complex.I * ((t / (2 * z) : ℝ) : ℂ)) ^ (p : ℂ)) := by ring
        _ = ((Real.exp (-t) * t ^ p : ℝ) : ℂ) * ((z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) ^ (p : ℂ) := by rw [hcpow]
    rw [hsqrt_split, ← hJ_eq]
    have hcoeff : ((z ^ α : ℝ) : ℂ) * ((Real.sqrt (2 / Real.pi) * z ^ (-(1 / 2 : ℝ)) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ) =
        ((Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ) * ((z ^ p : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      calc z ^ α * (Real.sqrt (2 / Real.pi) * z ^ (-(1 / 2 : ℝ)) / Real.Gamma (α + 1 / 2))
          = Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) * (z ^ α * z ^ (-(1 / 2 : ℝ))) := by ring
        _ = Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) * z ^ p := by rw [hzp]
    set E := hankelPhase α z
    set I0 := hankelI p z
    calc
      ((z ^ α : ℝ) : ℂ) * (((Real.sqrt (2 / Real.pi) * z ^ (-(1 / 2 : ℝ)) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ) * E * I0)
        = (((z ^ α : ℝ) : ℂ) * ((Real.sqrt (2 / Real.pi) * z ^ (-(1 / 2 : ℝ)) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ)) * E * I0 := by ring
      _ = (((Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ) * ((z ^ p : ℝ) : ℂ)) * E * I0 := by rw [hcoeff]
      _ = ((Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ) * E * (((z ^ p : ℝ) : ℂ) * I0) := by ring
  -- Differentiate J(z) for z > 0: HasDerivAt J (J' z) z
  have hJ_deriv : ∀ z : ℝ, 0 < z → HasDerivAt J (J' z) z := by
    intro z hz
    -- Use hasDerivAt_hankelI + product rule on J(w) = w^p * hankelI p w!
    -- Even faster: just differentiate J directly with hasDerivAt_integral_of_dominated_loc_of_deriv_le on Ioo (z/2) (2*z)!
    let F : ℝ → ℝ → ℂ := fun w t => ((Real.exp (-t) * t ^ p : ℝ) : ℂ) * ((w : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) ^ (p : ℂ)
    let F' : ℝ → ℝ → ℂ := fun w t => ((Real.exp (-t) * t ^ p : ℝ) : ℂ) * ((p : ℂ) * ((w : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ))
    have hmem : Ioo (z / 2) (2 * z) ∈ 𝓝 z := Ioo_mem_nhds (by linarith) (by linarith)
    -- On w ∈ (z/2, 2z), ‖w + I*(t/2)‖ ≥ z/2 and ‖w + I*(t/2)‖ ≤ (2*z + 1)*(1 + t)
    set R := max (2 * z) 1
    have hR : 1 ≤ R := le_max_right _ _
    let bound : ℝ → ℝ := fun t => (p * ((z / 2) ^ (-1 : ℝ) * (2 * R) ^ p)) * (Real.exp (-t) * t ^ p * (1 + t) ^ p)
    have hdom : IntegrableOn bound (Ioi 0) :=
      (integrableOn_exp_neg_rpow_one_add hp p hp.le).const_mul _
    have hint_F : ∀ w ∈ Ioo (z / 2) (2 * z), IntegrableOn (F w) (Ioi 0) := by
      intro w hw
      have hdomw := (integrableOn_exp_neg_rpow_one_add hp p hp.le).const_mul ((2 * R) ^ p)
      refine hdomw.mono' ?_ ?_
      · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
        intro t ht
        have hre : 0 < ((w : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)).re := by simp; linarith [hw.1]
        have hcp : ContinuousAt (fun s : ℝ => ((w : ℂ) + Complex.I * ((s / 2 : ℝ) : ℂ)) ^ (p : ℂ)) t :=
          ContinuousAt.comp (g := fun u : ℂ => u ^ (p : ℂ)) (continuousAt_cpow_const (Or.inl hre))
            (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const 2)))).continuousAt
        have hrp : ContinuousAt (fun s : ℝ => ((Real.exp (-s) * s ^ p : ℝ) : ℂ)) t :=
          Complex.continuous_ofReal.continuousAt.comp
            ((Real.continuous_exp.comp continuous_neg).mul (continuous_id.rpow_const fun _ => Or.inr hp.le)).continuousAt
        exact (hrp.mul hcp).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        have hw0 : 0 < w := by linarith [hw.1]
        have hne : (w : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ) ≠ 0 := by
          intro h; have := congr_arg Complex.re h; simp at this; linarith
        simp only [F, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _))]
        rw [norm_cpow_ofReal hne p]
        have hle : ‖(w : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖ ≤ (2 * R) * (1 + t) := by
          calc ‖(w : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖
              ≤ ‖(w : ℂ)‖ + ‖Complex.I * ((t / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
            _ = w + t / 2 := by simp [Complex.norm_real, abs_of_pos hw0, abs_of_pos ht0]
            _ ≤ (2 * R) * (1 + t) := by
                have h2zR : 2 * z ≤ R := le_max_left _ _
                nlinarith [hw.2]
        have hpow_le : ‖(w : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖ ^ p ≤ (2 * R) ^ p * (1 + t) ^ p := by
          rw [← Real.mul_rpow (by positivity) (by linarith)]
          exact Real.rpow_le_rpow (norm_nonneg _) hle hp.le
        have hpre_nn : 0 ≤ Real.exp (-t) * t ^ p := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)
        calc Real.exp (-t) * t ^ p * ‖(w : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖ ^ p
            ≤ Real.exp (-t) * t ^ p * ((2 * R) ^ p * (1 + t) ^ p) := mul_le_mul_of_nonneg_left hpow_le hpre_nn
          _ = (2 * R) ^ p * (Real.exp (-t) * t ^ p * (1 + t) ^ p) := by ring
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := bound)
      (μ := volume.restrict (Ioi (0 : ℝ))) hmem ?_ ?_ ?_ ?_ hdom ?_).2
    · filter_upwards [hmem] with w hw using (hint_F w hw).aestronglyMeasurable
    · exact hint_F z ⟨by linarith, by linarith⟩
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
      intro t ht
      have hre : 0 < ((z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)).re := by simp [hz]
      have hcp : ContinuousAt (fun s : ℝ => ((z : ℂ) + Complex.I * ((s / 2 : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ)) t :=
        ContinuousAt.comp (g := fun u : ℂ => u ^ ((p - 1 : ℝ) : ℂ)) (continuousAt_cpow_const (Or.inl hre))
          (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const 2)))).continuousAt
      have hrp : ContinuousAt (fun s : ℝ => ((Real.exp (-s) * s ^ p : ℝ) : ℂ)) t :=
        Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuous_exp.comp continuous_neg).mul (continuous_id.rpow_const fun _ => Or.inr hp.le)).continuousAt
      exact (hrp.mul (continuousAt_const.mul hcp)).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
      have ht0 : 0 < t := ht
      have hw0 : 0 < w := by linarith [hw.1]
      have hne : (w : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ) ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith
      have hge : z / 2 ≤ ‖(w : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖ := by
        have hre := Complex.abs_re_le_norm ((w : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ))
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, abs_of_pos hw0] at hre
        linarith [hw.1]
      have hle : ‖(w : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖ ≤ (2 * R) * (1 + t) := by
        calc ‖(w : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖
            ≤ ‖(w : ℂ)‖ + ‖Complex.I * ((t / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = w + t / 2 := by simp [Complex.norm_real, abs_of_pos hw0, abs_of_pos ht0]
          _ ≤ (2 * R) * (1 + t) := by have h2zR : 2 * z ≤ R := le_max_left _ _; nlinarith [hw.2]
      have hnm_pos : 0 < ‖(w : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖ := norm_pos_iff.mpr hne
      have hpow_bd : ‖((w : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ)‖ ≤
          (z / 2) ^ (-1 : ℝ) * (2 * R) ^ p * (1 + t) ^ p := by
        rw [norm_cpow_ofReal hne (p - 1), Real.rpow_sub hnm_pos, Real.rpow_one, div_eq_mul_inv,
          Real.rpow_neg_one]
        have h1 : ‖(w : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖ ^ p ≤ (2 * R) ^ p * (1 + t) ^ p := by
          rw [← Real.mul_rpow (by positivity) (by linarith)]
          exact Real.rpow_le_rpow hnm_pos.le hle hp.le
        have h2 : ‖(w : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖⁻¹ ≤ (z / 2)⁻¹ :=
          inv_anti₀ (half_pos hz) hge
        calc
          ‖(w : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖ ^ p * ‖(w : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖⁻¹
            ≤ ((2 * R) ^ p * (1 + t) ^ p) * (z / 2)⁻¹ := by gcongr
          _ = (z / 2)⁻¹ * (2 * R) ^ p * (1 + t) ^ p := by ring
      simp only [F', norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)),
        Real.norm_of_nonneg hp.le]
      have hpre_nn : 0 ≤ Real.exp (-t) * t ^ p := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)
      calc
        Real.exp (-t) * t ^ p * (p * ‖((w : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ)‖)
          ≤ Real.exp (-t) * t ^ p * (p * ((z / 2) ^ (-1 : ℝ) * (2 * R) ^ p * (1 + t) ^ p)) := by gcongr
        _ = bound t := by simp only [bound]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w hw
      have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) (1 : ℂ) w := by
        simpa using (hasDerivAt_id w).ofReal_comp.add_const (Complex.I * ((t / 2 : ℝ) : ℂ))
      have hcp_c := (Complex.hasStrictDerivAt_cpow_const
        (x := (w : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) (c := (p : ℂ))
        (Or.inl (by simp; linarith [hw.1]))).hasDerivAt
      refine ((hcp_c.scomp w hlin).const_mul ((Real.exp (-t) * t ^ p : ℝ) : ℂ)).congr_deriv ?_
      simp only [F', smul_eq_mul, one_mul]
      have : (p : ℂ) - 1 = ((p - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this]
  -- Limit 1: J z → exp(I * p * π/2) * 2^(-p) * Γ(2p+1) as z → 0⁺
  have hJ_lim : Tendsto J (𝓝[>] 0)
      (𝓝 (Complex.exp (Complex.I * (p : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
        (((2 : ℝ) ^ (-p) * Real.Gamma (2 * p + 1) : ℝ) : ℂ))) := by
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ p * (1 + t) ^ p) (Ioi 0) :=
      integrableOn_exp_neg_rpow_one_add hp p hp.le
    have hlim_int : Tendsto J (𝓝[>] 0)
        (𝓝 (∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
          (Complex.I * ((t / 2 : ℝ) : ℂ)) ^ (p : ℂ))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (F := fun (z : ℝ) (t : ℝ) => ((Real.exp (-t) * t ^ p : ℝ) : ℂ) * ((z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) ^ (p : ℂ))
        (fun t : ℝ => Real.exp (-t) * t ^ p * (1 + t) ^ p) ?_ ?_ hdom ?_
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have hz0 : 0 < z := hz
        refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
        intro t ht
        have hre : 0 < ((z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)).re := by simp [hz0]
        have hcp : ContinuousAt (fun s : ℝ => ((z : ℂ) + Complex.I * ((s / 2 : ℝ) : ℂ)) ^ (p : ℂ)) t :=
          ContinuousAt.comp (g := fun u : ℂ => u ^ (p : ℂ)) (continuousAt_cpow_const (Or.inl hre))
            (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const 2)))).continuousAt
        have hrp : ContinuousAt (fun s : ℝ => ((Real.exp (-s) * s ^ p : ℝ) : ℂ)) t :=
          Complex.continuous_ofReal.continuousAt.comp
            ((Real.continuous_exp.comp continuous_neg).mul (continuous_id.rpow_const fun _ => Or.inr hp.le)).continuousAt
        exact (hrp.mul hcp).continuousWithinAt
      · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with z hz
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        have hne : (z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ) ≠ 0 := by
          intro h; have := congr_arg Complex.re h; simp at this; linarith [hz.1]
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)),
          norm_cpow_ofReal hne p]
        have hle : ‖(z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖ ≤ 1 + t := by
          calc ‖(z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖
              ≤ ‖(z : ℂ)‖ + ‖Complex.I * ((t / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
            _ = z + t / 2 := by simp [Complex.norm_real, abs_of_pos hz.1, abs_of_pos ht0]
            _ ≤ 1 + t := by linarith [hz.2]
        have hpre_nn : 0 ≤ Real.exp (-t) * t ^ p := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hle hp.le) hpre_nn
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        have hslit : Complex.I * ((t / 2 : ℝ) : ℂ) ∈ Complex.slitPlane := Or.inr (by simp; linarith)
        have hcp : ContinuousAt (fun z : ℝ => ((z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) ^ (p : ℂ)) 0 :=
          ContinuousAt.comp (g := fun u : ℂ => u ^ (p : ℂ))
            (continuousAt_cpow_const (by simpa using hslit))
            (Complex.continuous_ofReal.add continuous_const).continuousAt
        have hct := (hcp.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul
          ((Real.exp (-t) * t ^ p : ℝ) : ℂ)
        simpa using hct
    -- Evaluate the limit integral explicitly!
    have heval : (∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
          (Complex.I * ((t / 2 : ℝ) : ℂ)) ^ (p : ℂ)) =
        Complex.exp (Complex.I * (p : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
          (((2 : ℝ) ^ (-p) * Real.Gamma (2 * p + 1) : ℝ) : ℂ) := by
      have hterm : ∀ t ∈ Ioi (0 : ℝ),
          ((Real.exp (-t) * t ^ p : ℝ) : ℂ) * (Complex.I * ((t / 2 : ℝ) : ℂ)) ^ (p : ℂ) =
          (Complex.exp (Complex.I * (p : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) * (((2 : ℝ) ^ (-p) : ℝ) : ℂ)) *
            ((Real.exp (-t) * t ^ (2 * p) : ℝ) : ℂ) := by
        intro t ht
        have ht0 : 0 < t := ht
        have ht2 : 0 < t / 2 := half_pos ht0
        have hne : Complex.I * ((t / 2 : ℝ) : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht2.ne')
        have hpow_I : (Complex.I * ((t / 2 : ℝ) : ℂ)) ^ (p : ℂ) =
            Complex.exp (Complex.I * (p : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) * (((t / 2) ^ p : ℝ) : ℂ) := by
          rw [Complex.cpow_def_of_ne_zero hne, Real.rpow_def_of_pos ht2, Complex.ofReal_exp, ← Complex.exp_add]
          congr 1
          have hlog : Complex.log (Complex.I * ((t / 2 : ℝ) : ℂ)) =
              ((Real.log (t / 2) : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
            rw [Complex.log]
            congr 1
            · simp [abs_of_pos ht0]
            · rw [mul_comm Complex.I _, Complex.arg_real_mul Complex.I ht2, Complex.arg_I]
          rw [hlog]; push_cast; ring
        have htp : t ^ p * (t / 2) ^ p = (2 : ℝ) ^ (-p) * t ^ (2 * p) := by
          rw [Real.div_rpow ht0.le two_pos.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le]
          have hpp : t ^ p * t ^ p = t ^ (2 * p) := by rw [← Real.rpow_add ht0]; congr 1; ring
          calc t ^ p * (t ^ p * (2 : ℝ) ^ (-p)) = (2 : ℝ) ^ (-p) * (t ^ p * t ^ p) := by ring
            _ = (2 : ℝ) ^ (-p) * t ^ (2 * p) := by rw [hpp]
        rw [hpow_I]
        calc
          ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (p : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) * (((t / 2) ^ p : ℝ) : ℂ))
            = Complex.exp (Complex.I * (p : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
                ((Real.exp (-t) * (t ^ p * (t / 2) ^ p) : ℝ) : ℂ) := by push_cast; ring
          _ = Complex.exp (Complex.I * (p : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
                ((Real.exp (-t) * ((2 : ℝ) ^ (-p) * t ^ (2 * p)) : ℝ) : ℂ) := by rw [htp]
          _ = (Complex.exp (Complex.I * (p : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) * (((2 : ℝ) ^ (-p) : ℝ) : ℂ)) *
                ((Real.exp (-t) * t ^ (2 * p) : ℝ) : ℂ) := by push_cast; ring
      have hof : (∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ (2 * p) : ℝ) : ℂ)) =
          ((∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (2 * p) : ℝ) : ℂ) := integral_ofReal
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hterm, MeasureTheory.integral_const_mul, hof]
      have hgam : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (2 * p) = Real.Gamma (2 * p + 1) := by
        rw [Real.Gamma_eq_integral (by linarith)]; simp [add_sub_cancel_right]
      rw [hgam]; push_cast; ring
    rwa [heval] at hlim_int
  -- Limit 2: z * J' z → 0 as z → 0⁺ via Dominated Convergence!
  have hzJ'_lim : Tendsto (fun z : ℝ => (z : ℂ) * J' z) (𝓝[>] 0) (𝓝 0) := by
    have hdom : IntegrableOn (fun t : ℝ => p * (Real.exp (-t) * t ^ p * (1 + t) ^ p)) (Ioi 0) :=
      (integrableOn_exp_neg_rpow_one_add hp p hp.le).const_mul p
    have hrew : ∀ z : ℝ, (z : ℂ) * J' z =
        ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
          ((p : ℂ) * (z : ℂ) * ((z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ)) := by
      intro z
      unfold J'
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    simp_rw [hrew]
    have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (l := 𝓝[>] (0 : ℝ))
      (F := fun (z : ℝ) (t : ℝ) => ((Real.exp (-t) * t ^ p : ℝ) : ℂ) *
        ((p : ℂ) * (z : ℂ) * ((z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ)))
      (f := fun _ => (0 : ℂ)) (bound := fun t : ℝ => p * (Real.exp (-t) * t ^ p * (1 + t) ^ p))
      ?_ ?_ hdom ?_
    · simpa using hlim
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz0 : 0 < z := hz
      refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
      intro t ht
      have hre : 0 < ((z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)).re := by simp [hz0]
      have hcp : ContinuousAt (fun s : ℝ => ((z : ℂ) + Complex.I * ((s / 2 : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ)) t :=
        ContinuousAt.comp (g := fun u : ℂ => u ^ ((p - 1 : ℝ) : ℂ)) (continuousAt_cpow_const (Or.inl hre))
          (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const 2)))).continuousAt
      have hrp : ContinuousAt (fun s : ℝ => ((Real.exp (-s) * s ^ p : ℝ) : ℂ)) t :=
        Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuous_exp.comp continuous_neg).mul (continuous_id.rpow_const fun _ => Or.inr hp.le)).continuousAt
      exact (hrp.mul (continuousAt_const.mul hcp)).continuousWithinAt
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with z hz
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hne : (z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ) ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith [hz.1]
      have hnm_pos : 0 < ‖(z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖ := norm_pos_iff.mpr hne
      have hz_le_nm : z ≤ ‖(z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖ := by
        have hre := Complex.abs_re_le_norm ((z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ))
        simpa [abs_of_pos hz.1] using hre
      have hnm_le : ‖(z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖ ≤ 1 + t := by
        calc ‖(z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖
            ≤ ‖(z : ℂ)‖ + ‖Complex.I * ((t / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = z + t / 2 := by simp [Complex.norm_real, abs_of_pos hz.1, abs_of_pos ht0]
          _ ≤ 1 + t := by linarith [hz.2]
      have hkey : z * ‖((z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ)‖ ≤ (1 + t) ^ p := by
        rw [norm_cpow_ofReal hne (p - 1)]
        calc z * ‖(z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖ ^ (p - 1)
            ≤ ‖(z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖ * ‖(z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖ ^ (p - 1) := by
                gcongr
          _ = ‖(z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)‖ ^ p := by
                rw [Real.rpow_sub hnm_pos, Real.rpow_one, mul_div_cancel₀ _ hnm_pos.ne']
          _ ≤ (1 + t) ^ p := Real.rpow_le_rpow hnm_pos.le hnm_le hp.le
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)),
        Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hz.1.le]
      have hpre_nn : 0 ≤ Real.exp (-t) * t ^ p := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)
      calc
        Real.exp (-t) * t ^ p * (p * z * ‖((z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ)‖)
          = p * (Real.exp (-t) * t ^ p * (z * ‖((z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ)‖)) := by ring
        _ ≤ p * (Real.exp (-t) * t ^ p * (1 + t) ^ p) := by gcongr
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hslit : Complex.I * ((t / 2 : ℝ) : ℂ) ∈ Complex.slitPlane := Or.inr (by simp; linarith)
      have hcp : ContinuousAt (fun z : ℝ => ((z : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) ^ ((p - 1 : ℝ) : ℂ)) 0 :=
        ContinuousAt.comp (g := fun u : ℂ => u ^ ((p - 1 : ℝ) : ℂ))
          (continuousAt_cpow_const (by simpa using hslit))
          (Complex.continuous_ofReal.add continuous_const).continuousAt
      have hct := ((((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul (p : ℂ)).mul
        (hcp.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).const_mul
        ((Real.exp (-t) * t ^ p : ℝ) : ℂ)
      simpa using hct
  -- Combine with Legendre duplication to compute the exact complex limit L = -I * (2^α * Γ(α) / π)!
  set L : ℂ := -Complex.I * (((2 : ℝ) ^ α * Real.Gamma α / Real.pi : ℝ) : ℂ)
  have hH_lim : Tendsto (fun z : ℝ => ((z ^ α : ℝ) : ℂ) * hankelH1 α z) (𝓝[>] 0) (𝓝 L) := by
    have hph0 : Tendsto (hankelPhase α) (𝓝[>] 0)
        (𝓝 (Complex.exp (-Complex.I * ((α + 1 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)))) := by
      unfold hankelPhase
      have hc : Continuous (fun z : ℝ => Complex.exp (Complex.I * ((z : ℂ) - ((α + 1 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)))) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.sub continuous_const))
      have h := hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [mul_neg, mul_assoc] using h
    have hprod := (hph0.const_mul ((Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ)).mul hJ_lim
    -- Compute the limit value using Legendre duplication!
    have hval : ((Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((α + 1 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (p : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
            (((2 : ℝ) ^ (-p) * Real.Gamma (2 * p + 1) : ℝ) : ℂ)) = L := by
      have hphase_eq : Complex.exp (-Complex.I * ((α + 1 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (p : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
        rw [← Complex.exp_add]
        have hexp : -Complex.I * ((α + 1 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) +
            Complex.I * (p : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) = -(((Real.pi : ℂ) / 2) * Complex.I) := by
          have : (p : ℂ) = (α : ℂ) - 1 / 2 := by simp only [p]; push_cast; ring
          rw [this]; push_cast; ring
        rw [hexp, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]; simp
      have hreal_eq : Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) *
          ((2 : ℝ) ^ (-p) * Real.Gamma (2 * p + 1)) = (2 : ℝ) ^ α * Real.Gamma α / Real.pi := by
        have h2p1 : 2 * p + 1 = 2 * α := by simp only [p]; ring
        rw [h2p1]
        have hdup := Real.Gamma_mul_Gamma_add_half α
        -- Real.Gamma α * Real.Gamma (α + 1/2) = Real.Gamma (2 * α) * 2 ^ (1 - 2 * α) * √π
        have hga_ne : Real.Gamma (α + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
        have hsq_pi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have h2pow : Real.sqrt 2 * (2 : ℝ) ^ (-p) * (2 : ℝ) ^ (2 * α - 1) = (2 : ℝ) ^ α := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 1; simp only [p]; ring
        have hgam2 : Real.Gamma (2 * α) = Real.Gamma α * Real.Gamma (α + 1 / 2) * (2 : ℝ) ^ (2 * α - 1) / Real.sqrt Real.pi := by
          have h2inv : (2 : ℝ) ^ (1 - 2 * α) * (2 : ℝ) ^ (2 * α - 1) = 1 := by
            rw [← Real.rpow_add two_pos, show 1 - 2 * α + (2 * α - 1) = 0 by ring, Real.rpow_zero]
          rw [eq_div_iff hsq_pi_ne]
          calc Real.Gamma (2 * α) * Real.sqrt Real.pi
              = (Real.Gamma (2 * α) * (2 : ℝ) ^ (1 - 2 * α) * Real.sqrt Real.pi) * (2 : ℝ) ^ (2 * α - 1) := by
                  calc Real.Gamma (2 * α) * Real.sqrt Real.pi
                      = Real.Gamma (2 * α) * Real.sqrt Real.pi * ((2 : ℝ) ^ (1 - 2 * α) * (2 : ℝ) ^ (2 * α - 1)) := by
                          rw [h2inv, mul_one]
                    _ = (Real.Gamma (2 * α) * (2 : ℝ) ^ (1 - 2 * α) * Real.sqrt Real.pi) * (2 : ℝ) ^ (2 * α - 1) := by ring
            _ = Real.Gamma α * Real.Gamma (α + 1 / 2) * (2 : ℝ) ^ (2 * α - 1) := by rw [← hdup]
        rw [hgam2, Real.sqrt_div two_pos.le]
        have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
        calc
          Real.sqrt 2 / Real.sqrt Real.pi / Real.Gamma (α + 1 / 2) *
              ((2 : ℝ) ^ (-p) * (Real.Gamma α * Real.Gamma (α + 1 / 2) * (2 : ℝ) ^ (2 * α - 1) / Real.sqrt Real.pi))
            = (Real.sqrt 2 * (2 : ℝ) ^ (-p) * (2 : ℝ) ^ (2 * α - 1)) * Real.Gamma α /
                (Real.sqrt Real.pi * Real.sqrt Real.pi) := by field_simp [hga_ne, hsq_pi_ne]
          _ = (2 : ℝ) ^ α * Real.Gamma α / Real.pi := by rw [h2pow, hpi_sq]
      simp only [L]
      calc
        ((Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((α + 1 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (p : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
              (((2 : ℝ) ^ (-p) * Real.Gamma (2 * p + 1) : ℝ) : ℂ))
          = (Complex.exp (-Complex.I * ((α + 1 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (p : ℂ) * ((Real.pi / 2 : ℝ) : ℂ))) *
              ((Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) * ((2 : ℝ) ^ (-p) * Real.Gamma (2 * p + 1)) : ℝ) : ℂ) := by
              push_cast; ring
        _ = -Complex.I * (((2 : ℝ) ^ α * Real.Gamma α / Real.pi : ℝ) : ℂ) := by rw [hphase_eq, hreal_eq]
    rw [hval] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (hH_eq_J z hz).symm
  -- Also relate z^(α+1) * hankelH1D1 α z to z * (z^α * hankelH1 α z)' - α * (z^α * hankelH1 α z)!
  have hHD1_lim : Tendsto (fun z : ℝ => ((z ^ (α + 1) : ℝ) : ℂ) * hankelH1D1 α z) (𝓝[>] 0)
      (𝓝 (-(α : ℂ) * L)) := by
    have hrel : ∀ z : ℝ, 0 < z →
        ((z ^ (α + 1) : ℝ) : ℂ) * hankelH1D1 α z =
          (Complex.I * (z : ℂ) - (α : ℂ)) * (((z ^ α : ℝ) : ℂ) * hankelH1 α z) +
            ((Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ) * hankelPhase α z * ((z : ℂ) * J' z) := by
      intro z hz
      have hpow_d : HasDerivAt (fun w : ℝ => ((w ^ α : ℝ) : ℂ)) (((α * z ^ (α - 1) : ℝ) : ℂ)) z := by
        simpa using ((hasDerivAt_id z).rpow_const (Or.inl hz.ne') (p := α)).ofReal_comp
      have hd_lhs := hpow_d.mul (hasDerivAt_hankelH1 hα hz)
      have hph_d : HasDerivAt (hankelPhase α) (Complex.I * hankelPhase α z) z := by
        unfold hankelPhase
        have hlin : HasDerivAt (fun w : ℝ => Complex.I * ((w : ℂ) - ((α + 1 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)))
            Complex.I z := by
          simpa using ((hasDerivAt_id z).ofReal_comp.sub_const _).const_mul Complex.I
        exact hlin.cexp.congr_deriv (by ring)
      have hd_rhs := (hph_d.mul (hJ_deriv z hz)).const_mul ((Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ)
      have hev : (fun w : ℝ => ((w ^ α : ℝ) : ℂ) * hankelH1 α w) =ᶠ[𝓝 z]
          fun w => ((Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ) * (hankelPhase α w * J w) := by
        filter_upwards [Ioi_mem_nhds hz] with w hw using by rw [hH_eq_J w hw, mul_assoc]
      have hEq := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev)
      have hmulz := congr_arg (fun w : ℂ => (z : ℂ) * w) hEq
      have hz1 : (z : ℂ) * ((z ^ α : ℝ) : ℂ) = ((z ^ (α + 1) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.rpow_add_one hz.ne']; ring
      have hz2 : (z : ℂ) * ((α * z ^ (α - 1) : ℝ) : ℂ) = (α : ℂ) * ((z ^ α : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
        rw [Real.rpow_sub hz, Real.rpow_one]; field_simp [hz.ne']
      have hJ_back := hH_eq_J z hz
      set K := ((Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ)
      set E := hankelPhase α z
      set H := hankelH1 α z
      set HD := hankelH1D1 α z
      set J0 := J z
      set J1 := J' z
      -- From hmulz: α * z^α * H + z^(α+1) * HD = I * z * (K * E * J0) + K * E * (z * J1)
      have h1 : (α : ℂ) * (((z ^ α : ℝ) : ℂ) * H) + ((z ^ (α + 1) : ℝ) : ℂ) * HD =
          Complex.I * (z : ℂ) * (K * E * J0) + K * E * ((z : ℂ) * J1) := by
        calc
          (α : ℂ) * (((z ^ α : ℝ) : ℂ) * H) + ((z ^ (α + 1) : ℝ) : ℂ) * HD
            = ((z : ℂ) * ((α * z ^ (α - 1) : ℝ) : ℂ)) * H + ((z : ℂ) * ((z ^ α : ℝ) : ℂ)) * HD := by
                rw [hz1, hz2]; ring
          _ = (z : ℂ) * (((α * z ^ (α - 1) : ℝ) : ℂ) * H + ((z ^ α : ℝ) : ℂ) * HD) := by ring
          _ = (z : ℂ) * (K * (Complex.I * E * J0 + E * J1)) := hmulz
          _ = Complex.I * (z : ℂ) * (K * E * J0) + K * E * ((z : ℂ) * J1) := by ring
      rw [← hJ_back] at h1
      linear_combination h1
    have hph0 : Tendsto (hankelPhase α) (𝓝[>] 0)
        (𝓝 (Complex.exp (-Complex.I * ((α + 1 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)))) := by
      unfold hankelPhase
      have hc : Continuous (fun z : ℝ => Complex.exp (Complex.I * ((z : ℂ) - ((α + 1 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)))) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.sub continuous_const))
      have h := hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [mul_neg, mul_assoc] using h
    have hz0 : Tendsto (fun z : ℝ => Complex.I * (z : ℂ) - (α : ℂ)) (𝓝[>] 0) (𝓝 (-(α : ℂ))) := by
      have hc : Continuous (fun z : ℝ => Complex.I * (z : ℂ) - (α : ℂ)) :=
        (continuous_const.mul Complex.continuous_ofReal).sub continuous_const
      simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hlim := (hz0.mul hH_lim).add
      ((hph0.const_mul ((Real.sqrt (2 / Real.pi) / Real.Gamma (α + 1 / 2) : ℝ) : ℂ)).mul hzJ'_lim)
    simp only [mul_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (hrel z hz).symm
  -- Take imaginary parts!
  constructor
  · have h := Complex.continuous_im.continuousAt.tendsto.comp hH_lim
    have hL_im : L.im = -((2 : ℝ) ^ α * Real.Gamma α / Real.pi) := by simp [L]
    rw [hL_im] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z _
    simp [besselY]
  · have h := Complex.continuous_im.continuousAt.tendsto.comp hHD1_lim
    have hL_im : (-(α : ℂ) * L).im = α * (2 : ℝ) ^ α * Real.Gamma α / Real.pi := by
      simp [L]; ring
    rw [hL_im] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z _
    simp [besselYD1]

/-! ### Section 4: Volterra integral equation and Hilb's formula for α > 1/2, β ∈ ℝ -/

noncomputable def besselV1 (α N θ : ℝ) : ℝ :=
  Real.sqrt θ * besselJ α (N * θ)

noncomputable def besselV2 (α N θ : ℝ) : ℝ :=
  Real.sqrt θ * besselY α (N * θ)

noncomputable def besselV1D1 (α N θ : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt θ)) * besselJ α (N * θ) + Real.sqrt θ * (N * besselJD1 α (N * θ))

noncomputable def besselV2D1 (α N θ : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt θ)) * besselY α (N * θ) + Real.sqrt θ * (N * besselYD1 α (N * θ))

lemma hasDerivAt_besselV1 {α N θ : ℝ} (hα : 1 / 2 < α) (hN : 0 < N) (hθ : 0 < θ) :
    HasDerivAt (besselV1 α N) (besselV1D1 α N θ) θ := by
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt θ)) θ := Real.hasDerivAt_sqrt hθ.ne'
  have hlin : HasDerivAt (fun t : ℝ => N * t) N θ := by simpa using (hasDerivAt_id θ).const_mul N
  have hJ : HasDerivAt (fun t : ℝ => besselJ α (N * t)) (besselJD1 α (N * θ) * N) θ :=
    (hasDerivAt_besselJ hα (mul_pos hN hθ)).comp θ hlin
  refine (hsq.mul hJ).congr_deriv ?_
  unfold besselV1D1; ring

lemma hasDerivAt_besselV2 {α N θ : ℝ} (hα : 1 / 2 < α) (hN : 0 < N) (hθ : 0 < θ) :
    HasDerivAt (besselV2 α N) (besselV2D1 α N θ) θ := by
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt θ)) θ := Real.hasDerivAt_sqrt hθ.ne'
  have hlin : HasDerivAt (fun t : ℝ => N * t) N θ := by simpa using (hasDerivAt_id θ).const_mul N
  have hY : HasDerivAt (fun t : ℝ => besselY α (N * t)) (besselYD1 α (N * θ) * N) θ :=
    (hasDerivAt_besselY hα (mul_pos hN hθ)).comp θ hlin
  refine (hsq.mul hY).congr_deriv ?_
  unfold besselV2D1; ring

lemma hasDerivAt_besselV1D1 {α N θ : ℝ} (hα : 1 / 2 < α) (hN : 0 < N) (hθ : 0 < θ) :
    HasDerivAt (besselV1D1 α N) (-(N ^ 2 + (1 / 4 - α ^ 2) / θ ^ 2) * besselV1 α N θ) θ := by
  have hsq_pos : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt θ)) θ := Real.hasDerivAt_sqrt hθ.ne'
  have hinv : HasDerivAt (fun t : ℝ => 1 / (2 * Real.sqrt t))
      (-(1 / (4 * θ * Real.sqrt θ))) θ := by
    have h1 := ((hsq.const_mul 2).inv (by positivity : 2 * Real.sqrt θ ≠ 0))
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [one_div])).congr_deriv ?_
    have hsq2 : Real.sqrt θ * Real.sqrt θ = θ := Real.mul_self_sqrt hθ.le
    set s := Real.sqrt θ
    have hs_ne : s ≠ 0 := hsq_pos.ne'
    have hθ_ne : θ ≠ 0 := hθ.ne'
    field_simp [hs_ne, hθ_ne]
    nlinarith [hsq2]
  have hlin : HasDerivAt (fun t : ℝ => N * t) N θ := by simpa using (hasDerivAt_id θ).const_mul N
  have hJ : HasDerivAt (fun t : ℝ => besselJ α (N * t)) (besselJD1 α (N * θ) * N) θ :=
    (hasDerivAt_besselJ hα (mul_pos hN hθ)).comp θ hlin
  have hJD : HasDerivAt (fun t : ℝ => N * besselJD1 α (N * t))
      (N * ((-(1 / (N * θ)) * besselJD1 α (N * θ) - (1 - α ^ 2 / (N * θ) ^ 2) * besselJ α (N * θ)) * N)) θ :=
    ((hasDerivAt_besselJD1 hα (mul_pos hN hθ)).comp θ hlin).const_mul N
  refine ((hinv.mul hJ).add (hsq.mul hJD)).congr_deriv ?_
  unfold besselV1
  have hsq2 : Real.sqrt θ * Real.sqrt θ = θ := Real.mul_self_sqrt hθ.le
  set s := Real.sqrt θ
  set J0 := besselJ α (N * θ)
  set J1 := besselJD1 α (N * θ)
  have hs_ne : s ≠ 0 := hsq_pos.ne'
  have hθ_ne : θ ≠ 0 := hθ.ne'
  have hN_ne : N ≠ 0 := hN.ne'
  field_simp [hs_ne, hθ_ne, hN_ne]
  rw [show s ^ 2 = θ by nlinarith [hsq2]]
  ring

lemma hasDerivAt_besselV2D1 {α N θ : ℝ} (hα : 1 / 2 < α) (hN : 0 < N) (hθ : 0 < θ) :
    HasDerivAt (besselV2D1 α N) (-(N ^ 2 + (1 / 4 - α ^ 2) / θ ^ 2) * besselV2 α N θ) θ := by
  have hsq_pos : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt θ)) θ := Real.hasDerivAt_sqrt hθ.ne'
  have hinv : HasDerivAt (fun t : ℝ => 1 / (2 * Real.sqrt t))
      (-(1 / (4 * θ * Real.sqrt θ))) θ := by
    have h1 := ((hsq.const_mul 2).inv (by positivity : 2 * Real.sqrt θ ≠ 0))
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [one_div])).congr_deriv ?_
    have hsq2 : Real.sqrt θ * Real.sqrt θ = θ := Real.mul_self_sqrt hθ.le
    set s := Real.sqrt θ
    have hs_ne : s ≠ 0 := hsq_pos.ne'
    have hθ_ne : θ ≠ 0 := hθ.ne'
    field_simp [hs_ne, hθ_ne]
    nlinarith [hsq2]
  have hlin : HasDerivAt (fun t : ℝ => N * t) N θ := by simpa using (hasDerivAt_id θ).const_mul N
  have hY : HasDerivAt (fun t : ℝ => besselY α (N * t)) (besselYD1 α (N * θ) * N) θ :=
    (hasDerivAt_besselY hα (mul_pos hN hθ)).comp θ hlin
  have hYD : HasDerivAt (fun t : ℝ => N * besselYD1 α (N * t))
      (N * ((-(1 / (N * θ)) * besselYD1 α (N * θ) - (1 - α ^ 2 / (N * θ) ^ 2) * besselY α (N * θ)) * N)) θ :=
    ((hasDerivAt_besselYD1 hα (mul_pos hN hθ)).comp θ hlin).const_mul N
  refine ((hinv.mul hY).add (hsq.mul hYD)).congr_deriv ?_
  unfold besselV2
  have hsq2 : Real.sqrt θ * Real.sqrt θ = θ := Real.mul_self_sqrt hθ.le
  set s := Real.sqrt θ
  set Y0 := besselY α (N * θ)
  set Y1 := besselYD1 α (N * θ)
  have hs_ne : s ≠ 0 := hsq_pos.ne'
  have hθ_ne : θ ≠ 0 := hθ.ne'
  have hN_ne : N ≠ 0 := hN.ne'
  field_simp [hs_ne, hθ_ne, hN_ne]
  rw [show s ^ 2 = θ by nlinarith [hsq2]]
  ring

lemma wronskian_besselV {α N θ : ℝ} (hα : 1 / 2 < α) (hN : 0 < N) (hθ : 0 < θ) :
    besselV1 α N θ * besselV2D1 α N θ - besselV1D1 α N θ * besselV2 α N θ = 2 / Real.pi := by
  unfold besselV1 besselV2 besselV1D1 besselV2D1
  have hW := wronskian_besselJ_besselY hα (mul_pos hN hθ)
  have hsq2 : Real.sqrt θ * Real.sqrt θ = θ := Real.mul_self_sqrt hθ.le
  set s := Real.sqrt θ
  set J0 := besselJ α (N * θ)
  set J1 := besselJD1 α (N * θ)
  set Y0 := besselY α (N * θ)
  set Y1 := besselYD1 α (N * θ)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hθ).ne'
  have hN_ne : N ≠ 0 := hN.ne'
  have hθ_ne : θ ≠ 0 := hθ.ne'
  have halg : s * J0 * (1 / (2 * s) * Y0 + s * (N * Y1)) -
      (1 / (2 * s) * J0 + s * (N * J1)) * (s * Y0) =
      (s * s) * N * (J0 * Y1 - J1 * Y0) := by
    field_simp [hs_ne]; ring
  rw [halg, hsq2, hW]
  field_simp [hN_ne, hθ_ne, Real.pi_ne_zero]

lemma besselJ_global_bound {α : ℝ} (hα : 1 / 2 < α) :
    ∃ C : ℝ, 0 < C ∧
      (∀ z : ℝ, 0 < z → z ≤ 1 → |besselJ α z| ≤ C * z ^ α) ∧
      (∀ z : ℝ, 1 ≤ z → |besselJ α z| ≤ C * z ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C₁, hC₁, hsmall⟩ := besselJ_small_bound α one_pos
  obtain ⟨C₂, hC₂, hnorm⟩ := norm_hankelH1_le hα
  refine ⟨max C₁ (2 * C₂), lt_of_lt_of_le hC₁ (le_max_left _ _), ?_, ?_⟩
  · intro z hz0 hz1
    have h1 := hsmall z hz0 hz1
    have h2 : C₁ ≤ max C₁ (2 * C₂) := le_max_left _ _
    have hp : 0 ≤ z ^ α := Real.rpow_nonneg hz0.le _
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hp)
  · intro z hz1
    have hz0 : 0 < z := by linarith
    have hre : |besselJ α z| ≤ ‖hankelH1 α z‖ := by
      rw [← hankelH1_re_eq_besselJ hα hz0]
      exact Complex.abs_re_le_norm _
    have hpow : z ^ (-α) ≤ z ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
    have hle : ‖hankelH1 α z‖ ≤ 2 * C₂ * z ^ (-(1 / 2 : ℝ)) := by
      calc ‖hankelH1 α z‖ ≤ C₂ * (z ^ (-(1 / 2 : ℝ)) + z ^ (-α)) := hnorm z hz0
        _ ≤ C₂ * (z ^ (-(1 / 2 : ℝ)) + z ^ (-(1 / 2 : ℝ))) := by gcongr
        _ = 2 * C₂ * z ^ (-(1 / 2 : ℝ)) := by ring
    have h2 : 2 * C₂ ≤ max C₁ (2 * C₂) := le_max_right _ _
    have hp : 0 ≤ z ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hz0.le _
    exact le_trans (le_trans hre hle) (mul_le_mul_of_nonneg_right h2 hp)

lemma besselY_global_bound {α : ℝ} (hα : 1 / 2 < α) :
    ∃ C : ℝ, 0 < C ∧
      (∀ z : ℝ, 0 < z → z ≤ 1 → |besselY α z| ≤ C * z ^ (-α)) ∧
      (∀ z : ℝ, 1 ≤ z → |besselY α z| ≤ C * z ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C₂, hC₂, hnorm⟩ := norm_hankelH1_le hα
  refine ⟨2 * C₂, by positivity, ?_, ?_⟩
  · intro z hz0 hz1
    have him : |besselY α z| ≤ ‖hankelH1 α z‖ := Complex.abs_im_le_norm _
    have hpow : z ^ (-(1 / 2 : ℝ)) ≤ z ^ (-α) :=
      Real.rpow_le_rpow_of_exponent_ge hz0 hz1 (by linarith)
    calc |besselY α z| ≤ ‖hankelH1 α z‖ := him
      _ ≤ C₂ * (z ^ (-(1 / 2 : ℝ)) + z ^ (-α)) := hnorm z hz0
      _ ≤ C₂ * (z ^ (-α) + z ^ (-α)) := by gcongr
      _ = 2 * C₂ * z ^ (-α) := by ring
  · intro z hz1
    have hz0 : 0 < z := by linarith
    have him : |besselY α z| ≤ ‖hankelH1 α z‖ := Complex.abs_im_le_norm _
    have hpow : z ^ (-α) ≤ z ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
    calc |besselY α z| ≤ ‖hankelH1 α z‖ := him
      _ ≤ C₂ * (z ^ (-(1 / 2 : ℝ)) + z ^ (-α)) := hnorm z hz0
      _ ≤ C₂ * (z ^ (-(1 / 2 : ℝ)) + z ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = 2 * C₂ * z ^ (-(1 / 2 : ℝ)) := by ring

lemma continuous_jacobiP (n : ℕ) (α β : ℝ) : Continuous (jacobiP n α β) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_jacobiP n α β x).continuousAt

lemma continuous_jacobiPD1 (n : ℕ) (α β : ℝ) : Continuous (jacobiPD1 n α β) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_jacobiPD1 n α β x).continuousAt

lemma tendsto_sin_half_div : Tendsto (fun t : ℝ => Real.sin (t / 2) / t) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hd : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (1 / 2) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const 2
    simpa using hlin.sin
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
  have h1 := hslope.mono_left (nhdsWithin_mono (0 : ℝ) (fun t (ht : 0 < t) => ht.ne'))
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [smul_eq_mul, div_eq_inv_mul]

lemma jacobiU_small_lim (n : ℕ) {α β : ℝ} (_hα : 1 / 2 < α) :
    Tendsto (fun t : ℝ => t ^ (-(α + 1 / 2)) * jacobiU n α β t) (𝓝[>] 0)
      (𝓝 ((2 : ℝ) ^ (-(α + 1 / 2)) * jacobiP n α β 1)) ∧
    Tendsto (fun t : ℝ => t ^ (1 / 2 - α) * jacobiUD1 n α β t) (𝓝[>] 0)
      (𝓝 ((α + 1 / 2) * (2 : ℝ) ^ (-(α + 1 / 2)) * jacobiP n α β 1)) := by
  have hsin_pow : Tendsto (fun t : ℝ => (Real.sin (t / 2) / t) ^ (α + 1 / 2)) (𝓝[>] 0)
      (𝓝 ((2 : ℝ) ^ (-(α + 1 / 2)))) := by
    have h1 := tendsto_sin_half_div.rpow_const (p := α + 1 / 2) (Or.inl (by norm_num : (1 / 2 : ℝ) ≠ 0))
    have hval : (1 / 2 : ℝ) ^ (α + 1 / 2) = (2 : ℝ) ^ (-(α + 1 / 2)) := by
      rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le]
    rwa [hval] at h1
  have hcos_pow : Tendsto (fun t : ℝ => (Real.cos (t / 2)) ^ (β + 1 / 2)) (𝓝[>] 0) (𝓝 1) := by
    have hcos0 : Tendsto (fun t : ℝ => Real.cos (t / 2)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ => Real.cos (t / 2)) := Real.continuous_cos.comp (continuous_id.div_const 2)
      simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using hcos0.rpow_const (p := β + 1 / 2) (Or.inl one_ne_zero)
  have hP0 : Tendsto (fun t : ℝ => jacobiP n α β (Real.cos t)) (𝓝[>] 0) (𝓝 (jacobiP n α β 1)) := by
    have hc : Continuous (fun t : ℝ => jacobiP n α β (Real.cos t)) :=
      (continuous_jacobiP n α β).comp Real.continuous_cos
    simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hP1 : Tendsto (fun t : ℝ => jacobiPD1 n α β (Real.cos t)) (𝓝[>] 0) (𝓝 (jacobiPD1 n α β 1)) := by
    have hc : Continuous (fun t : ℝ => jacobiPD1 n α β (Real.cos t)) :=
      (continuous_jacobiPD1 n α β).comp Real.continuous_cos
    simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hbase_eq : ∀ t : ℝ, 0 < t → t < Real.pi →
      t ^ (-(α + 1 / 2)) * (Real.sin (t / 2)) ^ (α + 1 / 2) = (Real.sin (t / 2) / t) ^ (α + 1 / 2) := by
    intro t ht0 htpi
    have hs0 : 0 < Real.sin (t / 2) := sin_half_pos ht0 htpi
    rw [Real.div_rpow hs0.le ht0.le, Real.rpow_neg ht0.le]; ring
  constructor
  · have hprod := (hsin_pow.mul hcos_pow).mul hP0
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    unfold jacobiU
    rw [← hbase_eq t ht.1 ht.2]; ring
  · -- For jacobiUD1: factor t^(1/2 - α) = t^(-(α + 1/2)) * t
    have htL : Tendsto (fun t : ℝ => t * jacobiL α β t) (𝓝[>] 0) (𝓝 (α + 1 / 2)) := by
      have ht_sin : Tendsto (fun t : ℝ => t / Real.sin (t / 2)) (𝓝[>] 0) (𝓝 2) := by
        have h1 := tendsto_sin_half_div.inv₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)
        have h2 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
        rw [h2] at h1
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        rw [inv_div]
      have hcos0 : Tendsto (fun t : ℝ => Real.cos (t / 2)) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun t : ℝ => Real.cos (t / 2)) := Real.continuous_cos.comp (continuous_id.div_const 2)
        simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hsin0 : Tendsto (fun t : ℝ => Real.sin (t / 2)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ => Real.sin (t / 2)) := Real.continuous_sin.comp (continuous_id.div_const 2)
        simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hterm1 : Tendsto (fun t : ℝ => ((α + 1 / 2) / 2) * (Real.cos (t / 2) * (t / Real.sin (t / 2))))
          (𝓝[>] 0) (𝓝 (α + 1 / 2)) := by
        have h := (hcos0.mul ht_sin).const_mul ((α + 1 / 2) / 2)
        have hval : (α + 1 / 2) / 2 * (1 * 2) = α + 1 / 2 := by ring
        rwa [hval] at h
      have hterm2 : Tendsto (fun t : ℝ => ((β + 1 / 2) / 2) * (t * (Real.sin (t / 2) / Real.cos (t / 2))))
          (𝓝[>] 0) (𝓝 0) := by
        have h := (ht0.mul (hsin0.div hcos0 one_ne_zero)).const_mul ((β + 1 / 2) / 2)
        simpa using h
      have hsub := hterm1.sub hterm2
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      unfold jacobiL; ring
    have htsinP1 : Tendsto (fun t : ℝ => t * Real.sin t * jacobiPD1 n α β (Real.cos t)) (𝓝[>] 0) (𝓝 0) := by
      have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      have hsin0 : Tendsto Real.sin (𝓝[>] 0) (𝓝 0) := by
        simpa using Real.continuous_sin.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using (ht0.mul hsin0).mul hP1
    have hbr := (htL.mul hP0).sub htsinP1
    rw [sub_zero] at hbr
    have hfull := (hsin_pow.mul hcos_pow).mul hbr
    have hval : (2 : ℝ) ^ (-(α + 1 / 2)) * 1 * ((α + 1 / 2) * jacobiP n α β 1) =
        (α + 1 / 2) * (2 : ℝ) ^ (-(α + 1 / 2)) * jacobiP n α β 1 := by ring
    rw [hval] at hfull
    refine hfull.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    unfold jacobiUD1
    have hpow : t ^ (1 / 2 - α) = t ^ (-(α + 1 / 2)) * t := by
      rw [← Real.rpow_add_one ht.1.ne']; congr 1; ring
    rw [← hbase_eq t ht.1 ht.2, hpow]; ring

/-- Exact Volterra integral equation for `jacobiU n α β θ` when α > 1/2, N > 0, and 0 < θ < π. -/
lemma jacobiU_volterra (n : ℕ) {α β θ : ℝ} (hα : 1 / 2 < α) (hN : 0 < hilbN n α β)
    (h0 : 0 < θ) (hpi : θ < Real.pi) :
    IntegrableOn (fun t : ℝ =>
        (besselV2 α (hilbN n α β) θ * besselV1 α (hilbN n α β) t -
          besselV1 α (hilbN n α β) θ * besselV2 α (hilbN n α β) t) *
        jacobiPot α β t * jacobiU n α β t) (Ioo 0 θ) ∧
    jacobiU n α β θ =
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (hilbN n α β) ^ (-α) *
        (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) * besselV1 α (hilbN n α β) θ +
      (Real.pi / 2) * ∫ t in Ioo 0 θ,
        (besselV2 α (hilbN n α β) θ * besselV1 α (hilbN n α β) t -
          besselV1 α (hilbN n α β) θ * besselV2 α (hilbN n α β) t) *
        jacobiPot α β t * jacobiU n α β t := by
  set N := hilbN n α β
  let g : ℝ → ℝ := fun t =>
    (besselV2 α N θ * besselV1 α N t - besselV1 α N θ * besselV2 α N t) *
      jacobiPot α β t * jacobiU n α β t
  let W1 : ℝ → ℝ := fun t => jacobiUD1 n α β t * besselV1 α N t - jacobiU n α β t * besselV1D1 α N t
  let W2 : ℝ → ℝ := fun t => jacobiUD1 n α β t * besselV2 α N t - jacobiU n α β t * besselV2D1 α N t
  let F : ℝ → ℝ := fun t => besselV2 α N θ * W1 t - besselV1 α N θ * W2 t
  -- Step 1: F' = g on Ioo 0 π
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) Real.pi, HasDerivAt F (g t) t := by
    intro t ht
    have hu := hasDerivAt_jacobiU n α β ht.1 ht.2
    have hu1 := hasDerivAt_jacobiUD1 n α β ht.1 ht.2
    have hv1 := hasDerivAt_besselV1 hα hN ht.1
    have hv1' := hasDerivAt_besselV1D1 hα hN ht.1
    have hv2 := hasDerivAt_besselV2 hα hN ht.1
    have hv2' := hasDerivAt_besselV2D1 hα hN ht.1
    have hW1 : HasDerivAt W1 (jacobiPot α β t * jacobiU n α β t * besselV1 α N t) t := by
      refine ((hu1.mul hv1).sub (hu.mul hv1')).congr_deriv ?_
      set u0 := jacobiU n α β t
      set u1 := jacobiUD1 n α β t
      set v0 := besselV1 α N t
      set v1 := besselV1D1 α N t
      set pot := jacobiPot α β t
      ring
    have hW2 : HasDerivAt W2 (jacobiPot α β t * jacobiU n α β t * besselV2 α N t) t := by
      refine ((hu1.mul hv2).sub (hu.mul hv2')).congr_deriv ?_
      set u0 := jacobiU n α β t
      set u1 := jacobiUD1 n α β t
      set v0 := besselV2 α N t
      set v1 := besselV2D1 α N t
      set pot := jacobiPot α β t
      ring
    refine ((hW1.const_mul (besselV2 α N θ)).sub (hW2.const_mul (besselV1 α N θ))).congr_deriv ?_
    simp only [g]; ring
  -- Step 2: g is continuous and bounded on Ioo 0 θ, hence IntegrableOn g (Ioo 0 θ)
  have hg_cont : ContinuousOn g (Ioo 0 θ) := by
    intro t ht
    have htpi : t < Real.pi := lt_trans ht.2 hpi
    have h1 : ContinuousAt (besselV1 α N) t := (hasDerivAt_besselV1 hα hN ht.1).continuousAt
    have h2 : ContinuousAt (besselV2 α N) t := (hasDerivAt_besselV2 hα hN ht.1).continuousAt
    have h3 : ContinuousAt (jacobiU n α β) t := (hasDerivAt_jacobiU n α β ht.1 htpi).continuousAt
    have h4 : ContinuousAt (jacobiPot α β) t := by
      unfold jacobiPot
      have hs0 : Real.sin (t / 2) ≠ 0 := (sin_half_pos ht.1 htpi).ne'
      have hc0 : Real.cos (t / 2) ≠ 0 := (cos_half_pos ht.1 htpi).ne'
      have hsq1 : 4 * Real.sin (t / 2) ^ 2 ≠ 0 := by positivity
      have hsq2 : 4 * Real.cos (t / 2) ^ 2 ≠ 0 := by positivity
      have htsq : t ^ 2 ≠ 0 := (sq_pos_of_pos ht.1).ne'
      exact (((continuousAt_const.mul ((continuousAt_const.div (continuousAt_id.pow 2) htsq).sub
        (continuousAt_const.div (continuousAt_const.mul ((Real.continuous_sin.comp (continuous_id.div_const 2)).continuousAt.pow 2)) hsq1)))).sub
        (continuousAt_const.div (continuousAt_const.mul ((Real.continuous_cos.comp (continuous_id.div_const 2)).continuousAt.pow 2)) hsq2))
    exact ((((continuousAt_const.mul h1).sub (continuousAt_const.mul h2)).mul h4).mul h3).continuousWithinAt
  have hg_int : IntegrableOn g (Ioo 0 θ) := by
    obtain ⟨M, hM, hpot⟩ := jacobiPot_bound α β (show 0 < Real.pi - θ by linarith)
    obtain ⟨CJ, hCJ, hJ_sm, hJ_lg⟩ := besselJ_global_bound hα
    obtain ⟨CY, hCY, hY_sm, hY_lg⟩ := besselY_global_bound hα
    obtain ⟨BP, hBP⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (continuous_jacobiP n α β).continuousOn
    set BP' := max BP 0
    have hcos_lb : Real.sin ((Real.pi - θ) / 2) ≤ Real.cos (θ / 2) := by
      rw [show Real.sin ((Real.pi - θ) / 2) = Real.cos (Real.pi / 2 - (Real.pi - θ) / 2) by
        rw [Real.cos_pi_div_two_sub]]
      exact le_of_eq (congr_arg Real.cos (by ring))
    have hsin_eps_pos : 0 < Real.sin ((Real.pi - θ) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    set Bcos := max (1 : ℝ) ((Real.sin ((Real.pi - θ) / 2)) ^ (β + 1 / 2))
    have hBcos_pos : 0 < Bcos := lt_of_lt_of_le one_pos (le_max_left _ _)
    -- Bound |u(t)| ≤ B_u * t^(α+1/2) on Ioo 0 θ
    set Bu := Bcos * BP'
    have hu_bd : ∀ t ∈ Ioo (0 : ℝ) θ, |jacobiU n α β t| ≤ Bu * t ^ (α + 1 / 2) := by
      intro t ht
      have htpi : t < Real.pi := lt_trans ht.2 hpi
      have hs0 : 0 < Real.sin (t / 2) := sin_half_pos ht.1 htpi
      have hc0 : 0 < Real.cos (t / 2) := cos_half_pos ht.1 htpi
      have hsin_le : Real.sin (t / 2) ≤ t := le_trans (Real.sin_lt (half_pos ht.1)).le (by linarith [ht.1])
      have hs_pow : (Real.sin (t / 2)) ^ (α + 1 / 2) ≤ t ^ (α + 1 / 2) :=
        Real.rpow_le_rpow hs0.le hsin_le (by linarith)
      have hcos_ge : Real.sin ((Real.pi - θ) / 2) ≤ Real.cos (t / 2) := by
        rw [show Real.sin ((Real.pi - θ) / 2) = Real.cos (θ / 2) by
          rw [← Real.cos_pi_div_two_sub]; congr 1; ring]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith) (by linarith [ht.2])
      have hcos_le1 : Real.cos (t / 2) ≤ 1 := Real.cos_le_one _
      have hc_pow : (Real.cos (t / 2)) ^ (β + 1 / 2) ≤ Bcos := by
        by_cases hb : 0 ≤ β + 1 / 2
        · exact le_trans (Real.rpow_le_one hc0.le hcos_le1 hb) (le_max_left _ _)
        · exact le_trans (Real.rpow_le_rpow_of_nonpos hsin_eps_pos hcos_ge (le_of_not_ge hb)) (le_max_right _ _)
      have hP_le : |jacobiP n α β (Real.cos t)| ≤ BP' :=
        le_trans (by simpa [Real.norm_eq_abs] using hBP (Real.cos t) ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩)
          (le_max_left _ _)
      unfold jacobiU
      rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 _), abs_of_pos (Real.rpow_pos_of_pos hc0 _)]
      have ht_nn : 0 ≤ t ^ (α + 1 / 2) := Real.rpow_nonneg ht.1.le _
      calc
        (Real.sin (t / 2)) ^ (α + 1 / 2) * (Real.cos (t / 2)) ^ (β + 1 / 2) * |jacobiP n α β (Real.cos t)|
          ≤ t ^ (α + 1 / 2) * Bcos * BP' := by gcongr
        _ = Bu * t ^ (α + 1 / 2) := by simp only [Bu]; ring
    -- Bound |v1(t) * u(t)| and |v2(t) * u(t)| by a constant on Ioo 0 θ!
    set K1 := max (CJ * N ^ α * θ ^ (2 * α + 1)) (CJ * N ^ (-(1 / 2 : ℝ)) * θ ^ (α + 1 / 2))
    set K2 := max (CY * N ^ (-α) * θ) (CY * N ^ (-(1 / 2 : ℝ)) * θ ^ (α + 1 / 2))
    set B := (|besselV2 α N θ| * K1 + |besselV1 α N θ| * K2) * M * Bu
    refine (integrableOn_const (C := B) (hs := measure_Ioo_lt_top.ne)).mono'
      (hg_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have hNt : 0 < N * t := mul_pos hN ht0
    have hv1u : |besselV1 α N t| * t ^ (α + 1 / 2) ≤ K1 := by
      unfold besselV1
      rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr ht0), Real.sqrt_eq_rpow]
      by_cases h1 : N * t ≤ 1
      · have hJ := hJ_sm (N * t) hNt h1
        have hcomb : t ^ (1 / 2 : ℝ) * (N * t) ^ α * t ^ (α + 1 / 2) = N ^ α * t ^ (2 * α + 1) := by
          rw [Real.mul_rpow hN.le ht0.le]
          calc t ^ (1 / 2 : ℝ) * (N ^ α * t ^ α) * t ^ (α + 1 / 2)
              = N ^ α * (t ^ (1 / 2 : ℝ) * t ^ α * t ^ (α + 1 / 2)) := by ring
            _ = N ^ α * t ^ (2 * α + 1) := by
                rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 2; ring
        have htp : t ^ (2 * α + 1) ≤ θ ^ (2 * α + 1) := Real.rpow_le_rpow ht0.le ht.2.le (by linarith)
        calc t ^ (1 / 2 : ℝ) * |besselJ α (N * t)| * t ^ (α + 1 / 2)
            ≤ t ^ (1 / 2 : ℝ) * (CJ * (N * t) ^ α) * t ^ (α + 1 / 2) := by gcongr
          _ = CJ * (t ^ (1 / 2 : ℝ) * (N * t) ^ α * t ^ (α + 1 / 2)) := by ring
          _ = CJ * N ^ α * t ^ (2 * α + 1) := by rw [hcomb]; ring
          _ ≤ CJ * N ^ α * θ ^ (2 * α + 1) := by gcongr
          _ ≤ K1 := le_max_left _ _
      · have h1' : 1 ≤ N * t := le_of_not_ge h1
        have hJ := hJ_lg (N * t) h1'
        have hcomb : t ^ (1 / 2 : ℝ) * (N * t) ^ (-(1 / 2 : ℝ)) = N ^ (-(1 / 2 : ℝ)) := by
          rw [Real.mul_rpow hN.le ht0.le]
          have : t ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) = 1 := by
            rw [← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero]
          calc t ^ (1 / 2 : ℝ) * (N ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)))
              = N ^ (-(1 / 2 : ℝ)) * (t ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) := by ring
            _ = N ^ (-(1 / 2 : ℝ)) := by rw [this, mul_one]
        have htp : t ^ (α + 1 / 2) ≤ θ ^ (α + 1 / 2) := Real.rpow_le_rpow ht0.le ht.2.le (by linarith)
        calc t ^ (1 / 2 : ℝ) * |besselJ α (N * t)| * t ^ (α + 1 / 2)
            ≤ t ^ (1 / 2 : ℝ) * (CJ * (N * t) ^ (-(1 / 2 : ℝ))) * t ^ (α + 1 / 2) := by gcongr
          _ = CJ * (t ^ (1 / 2 : ℝ) * (N * t) ^ (-(1 / 2 : ℝ))) * t ^ (α + 1 / 2) := by ring
          _ = CJ * N ^ (-(1 / 2 : ℝ)) * t ^ (α + 1 / 2) := by rw [hcomb]
          _ ≤ CJ * N ^ (-(1 / 2 : ℝ)) * θ ^ (α + 1 / 2) := by gcongr
          _ ≤ K1 := le_max_right _ _
    have hv2u : |besselV2 α N t| * t ^ (α + 1 / 2) ≤ K2 := by
      unfold besselV2
      rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr ht0), Real.sqrt_eq_rpow]
      by_cases h1 : N * t ≤ 1
      · have hY := hY_sm (N * t) hNt h1
        have hcomb : t ^ (1 / 2 : ℝ) * (N * t) ^ (-α) * t ^ (α + 1 / 2) = N ^ (-α) * t := by
          rw [Real.mul_rpow hN.le ht0.le]
          calc t ^ (1 / 2 : ℝ) * (N ^ (-α) * t ^ (-α)) * t ^ (α + 1 / 2)
              = N ^ (-α) * (t ^ (1 / 2 : ℝ) * t ^ (-α) * t ^ (α + 1 / 2)) := by ring
            _ = N ^ (-α) * t := by
                rw [← Real.rpow_add ht0, ← Real.rpow_add ht0,
                  show (1 / 2 : ℝ) + -α + (α + 1 / 2) = 1 by ring, Real.rpow_one]
        calc t ^ (1 / 2 : ℝ) * |besselY α (N * t)| * t ^ (α + 1 / 2)
            ≤ t ^ (1 / 2 : ℝ) * (CY * (N * t) ^ (-α)) * t ^ (α + 1 / 2) := by gcongr
          _ = CY * (t ^ (1 / 2 : ℝ) * (N * t) ^ (-α) * t ^ (α + 1 / 2)) := by ring
          _ = CY * N ^ (-α) * t := by rw [hcomb]; ring
          _ ≤ CY * N ^ (-α) * θ := by gcongr; exact ht.2.le
          _ ≤ K2 := le_max_left _ _
      · have h1' : 1 ≤ N * t := le_of_not_ge h1
        have hY := hY_lg (N * t) h1'
        have hcomb : t ^ (1 / 2 : ℝ) * (N * t) ^ (-(1 / 2 : ℝ)) = N ^ (-(1 / 2 : ℝ)) := by
          rw [Real.mul_rpow hN.le ht0.le]
          have : t ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) = 1 := by
            rw [← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero]
          calc t ^ (1 / 2 : ℝ) * (N ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)))
              = N ^ (-(1 / 2 : ℝ)) * (t ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) := by ring
            _ = N ^ (-(1 / 2 : ℝ)) := by rw [this, mul_one]
        have htp : t ^ (α + 1 / 2) ≤ θ ^ (α + 1 / 2) := Real.rpow_le_rpow ht0.le ht.2.le (by linarith)
        calc t ^ (1 / 2 : ℝ) * |besselY α (N * t)| * t ^ (α + 1 / 2)
            ≤ t ^ (1 / 2 : ℝ) * (CY * (N * t) ^ (-(1 / 2 : ℝ))) * t ^ (α + 1 / 2) := by gcongr
          _ = CY * (t ^ (1 / 2 : ℝ) * (N * t) ^ (-(1 / 2 : ℝ))) * t ^ (α + 1 / 2) := by ring
          _ = CY * N ^ (-(1 / 2 : ℝ)) * t ^ (α + 1 / 2) := by rw [hcomb]
          _ ≤ CY * N ^ (-(1 / 2 : ℝ)) * θ ^ (α + 1 / 2) := by gcongr
          _ ≤ K2 := le_max_right _ _
    have hpot_t : |jacobiPot α β t| ≤ M := hpot t ht0 (by linarith [ht.2])
    have hu_t := hu_bd t ht
    have hBu_nn : 0 ≤ Bu := mul_nonneg hBcos_pos.le (le_max_right _ _)
    rw [Real.norm_eq_abs]
    simp only [g]
    rw [abs_mul, abs_mul]
    have htri : |besselV2 α N θ * besselV1 α N t - besselV1 α N θ * besselV2 α N t| ≤
        |besselV2 α N θ| * |besselV1 α N t| + |besselV1 α N θ| * |besselV2 α N t| := by
      simpa [abs_mul] using abs_sub (besselV2 α N θ * besselV1 α N t) (besselV1 α N θ * besselV2 α N t)
    calc
      |besselV2 α N θ * besselV1 α N t - besselV1 α N θ * besselV2 α N t| * |jacobiPot α β t| * |jacobiU n α β t|
        ≤ (|besselV2 α N θ| * |besselV1 α N t| + |besselV1 α N θ| * |besselV2 α N t|) * M * (Bu * t ^ (α + 1 / 2)) := by
            gcongr
      _ = (|besselV2 α N θ| * (|besselV1 α N t| * t ^ (α + 1 / 2)) +
            |besselV1 α N θ| * (|besselV2 α N t| * t ^ (α + 1 / 2))) * M * Bu := by ring
      _ ≤ (|besselV2 α N θ| * K1 + |besselV1 α N θ| * K2) * M * Bu := by gcongr
  refine ⟨hg_int, ?_⟩
  -- Step 3: FTC on [δ, θ] for 0 < δ < θ
  have hftc : ∀ δ : ℝ, 0 < δ → δ < θ →
      ∫ t in Ioc δ θ, g t = F θ - F δ := by
    intro δ hδ0 hδθ
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := g) (a := δ) (b := θ)
      (fun t ht => by
        rw [Set.uIcc_of_le hδθ.le] at ht
        exact hF_deriv t ⟨lt_of_lt_of_le hδ0 ht.1, lt_of_le_of_lt ht.2 hpi⟩)
      (by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδθ.le]
        have hsub : Ioo δ θ ⊆ Ioo 0 θ := Ioo_subset_Ioo hδ0.le le_rfl
        exact (hg_int.mono_set hsub).congr_set_ae Ioo_ae_eq_Ioc.symm)
    rwa [intervalIntegral.integral_of_le hδθ.le] at h1
  -- Step 4: Value F θ = (2 / π) * jacobiU n α β θ
  have hFθ : F θ = (2 / Real.pi) * jacobiU n α β θ := by
    have hW := wronskian_besselV hα hN h0
    simp only [F, W1, W2]
    linear_combination jacobiU n α β θ * hW
  -- Step 5: Limit of ∫_{Ioc δ θ} g = ∫_{Ioo 0 θ} g as δ → 0⁺
  have hint_lim : Tendsto (fun δ : ℝ => ∫ t in Ioc δ θ, g t) (𝓝[>] 0) (𝓝 (∫ t in Ioo 0 θ, g t)) := by
    have hrew : ∀ δ : ℝ, 0 < δ → δ < θ →
        ∫ t in Ioc δ θ, g t = ∫ t in Ioo 0 θ, Set.indicator (Ioc δ θ) g t := by
      intro δ hδ0 hδθ
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        show Ioo 0 θ ∩ Ioc δ θ = Ioo δ θ by
          ext t; simp only [Set.mem_inter_iff, mem_Ioo, mem_Ioc]
          exact ⟨fun ⟨⟨_, h2⟩, ⟨h3, _⟩⟩ => ⟨h3, h2⟩,
            fun ⟨h1, h2⟩ => ⟨⟨lt_trans hδ0 h1, h2⟩, ⟨h1, h2.le⟩⟩⟩]
      exact (MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc).symm
    refine (MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (l := 𝓝[>] (0 : ℝ)) (μ := volume.restrict (Ioo (0 : ℝ) θ))
      (F := fun (δ : ℝ) (t : ℝ) => Set.indicator (Ioc δ θ) g t) (f := g)
      (bound := fun t => ‖g t‖) ?_ ?_ hg_int.norm ?_).congr' ?_
    · exact Eventually.of_forall fun δ => hg_int.aestronglyMeasurable.indicator measurableSet_Ioc
    · exact Eventually.of_forall fun δ => Eventually.of_forall fun t => by
        by_cases ht : t ∈ Ioc δ θ <;> simp [ht]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht.1] with δ hδ
      exact (Set.indicator_of_mem (show t ∈ Ioc δ θ from ⟨hδ.2, ht.2.le⟩) g).symm
    · filter_upwards [Ioo_mem_nhdsGT h0] with δ hδ using (hrew δ hδ.1 hδ.2).symm
  -- Step 6: Limits of W1 δ → 0 and W2 δ → -(2/π) * 2^(-1/2) * N^(-α) * (Γ(n+α+1)/n!) as δ → 0⁺!
  obtain ⟨hu_lim, hu'_lim⟩ := jacobiU_small_lim n (β := β) hα
  obtain ⟨hJ_sm_lim, hJD_sm_lim⟩ := tendsto_besselJ_small hα
  obtain ⟨hY_sm_lim, hYD_sm_lim⟩ := tendsto_besselY_small hα
  have hNt_lim : Tendsto (fun t : ℝ => N * t) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ => N * t) := continuous_const.mul continuous_id
      simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hN ht
  have hv1_lim : Tendsto (fun t : ℝ => t ^ (-(α + 1 / 2)) * besselV1 α N t) (𝓝[>] 0)
      (𝓝 (N ^ α * (2 : ℝ) ^ (-α) / Real.Gamma (α + 1))) := by
    have h1 := (hJ_sm_lim.comp hNt_lim).const_mul (N ^ α)
    rw [show N ^ α * ((2 : ℝ) ^ (-α) / Real.Gamma (α + 1)) = N ^ α * (2 : ℝ) ^ (-α) / Real.Gamma (α + 1) by ring] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    unfold besselV1
    rw [Function.comp_apply, Real.sqrt_eq_rpow, Real.mul_rpow hN.le ht0.le]
    have hNN : N ^ α * N ^ (-α) = 1 := by rw [← Real.rpow_add hN, add_neg_cancel, Real.rpow_zero]
    have htt : t ^ (-(α + 1 / 2)) * t ^ (1 / 2 : ℝ) = t ^ (-α) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    calc
      N ^ α * (N ^ (-α) * t ^ (-α) * besselJ α (N * t))
        = (N ^ α * N ^ (-α)) * (t ^ (-α) * besselJ α (N * t)) := by ring
      _ = t ^ (-α) * besselJ α (N * t) := by rw [hNN, one_mul]
      _ = t ^ (-(α + 1 / 2)) * (t ^ (1 / 2 : ℝ) * besselJ α (N * t)) := by rw [← htt]; ring
  have hv1'_lim : Tendsto (fun t : ℝ => t ^ (1 / 2 - α) * besselV1D1 α N t) (𝓝[>] 0)
      (𝓝 ((α + 1 / 2) * N ^ α * (2 : ℝ) ^ (-α) / Real.Gamma (α + 1))) := by
    have h1 := (((hJ_sm_lim.comp hNt_lim).const_mul (1 / 2 : ℝ)).add (hJD_sm_lim.comp hNt_lim)).const_mul (N ^ α)
    have hval : N ^ α * (1 / 2 * ((2 : ℝ) ^ (-α) / Real.Gamma (α + 1)) +
        α * (2 : ℝ) ^ (-α) / Real.Gamma (α + 1)) =
        (α + 1 / 2) * N ^ α * (2 : ℝ) ^ (-α) / Real.Gamma (α + 1) := by ring
    rw [hval] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    unfold besselV1D1
    rw [Function.comp_apply, Function.comp_apply, Real.sqrt_eq_rpow, Real.mul_rpow hN.le ht0.le,
      Real.mul_rpow hN.le ht0.le]
    have hN1 : N ^ α * N ^ (-α) = 1 := by rw [← Real.rpow_add hN, add_neg_cancel, Real.rpow_zero]
    have hN2 : N ^ α * N ^ (1 - α) = N := by
      rw [← Real.rpow_add hN, show α + (1 - α) = 1 by ring, Real.rpow_one]
    have ht1 : t ^ (1 / 2 - α) / t ^ (1 / 2 : ℝ) = t ^ (-α) := by
      rw [← Real.rpow_sub ht0]; congr 1; ring
    have ht2 : t ^ (1 / 2 - α) * t ^ (1 / 2 : ℝ) = t ^ (1 - α) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    calc
      N ^ α * (1 / 2 * (N ^ (-α) * t ^ (-α) * besselJ α (N * t)) +
          N ^ (1 - α) * t ^ (1 - α) * besselJD1 α (N * t))
        = (N ^ α * N ^ (-α)) * (1 / 2 * t ^ (-α) * besselJ α (N * t)) +
          (N ^ α * N ^ (1 - α)) * (t ^ (1 - α) * besselJD1 α (N * t)) := by ring
      _ = 1 / 2 * (t ^ (1 / 2 - α) / t ^ (1 / 2 : ℝ)) * besselJ α (N * t) +
          N * (t ^ (1 / 2 - α) * t ^ (1 / 2 : ℝ) * besselJD1 α (N * t)) := by rw [hN1, hN2, ht1, ht2, one_mul]
      _ = t ^ (1 / 2 - α) * (1 / (2 * t ^ (1 / 2 : ℝ)) * besselJ α (N * t) +
          t ^ (1 / 2 : ℝ) * (N * besselJD1 α (N * t))) := by ring
  have hW1_lim : Tendsto W1 (𝓝[>] 0) (𝓝 0) := by
    have ht2a : Tendsto (fun t : ℝ => t ^ (2 * α)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ => t ^ (2 * α)) 0 :=
        continuousAt_id.rpow_const (Or.inr (by linarith))
      simpa [Real.zero_rpow (by linarith : 2 * α ≠ 0)] using
        hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hprod := ht2a.mul ((hu'_lim.mul hv1_lim).sub (hu_lim.mul hv1'_lim))
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have hp1 : t ^ (2 * α) * (t ^ (1 / 2 - α) * t ^ (-(α + 1 / 2))) = 1 := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0,
        show 2 * α + (1 / 2 - α + -(α + 1 / 2)) = 0 by ring, Real.rpow_zero]
    have hp2 : t ^ (2 * α) * (t ^ (-(α + 1 / 2)) * t ^ (1 / 2 - α)) = 1 := by
      rw [mul_comm (t ^ (-(α + 1 / 2)))]; exact hp1
    simp only [W1]
    calc
      t ^ (2 * α) * (t ^ (1 / 2 - α) * jacobiUD1 n α β t * (t ^ (-(α + 1 / 2)) * besselV1 α N t) -
          t ^ (-(α + 1 / 2)) * jacobiU n α β t * (t ^ (1 / 2 - α) * besselV1D1 α N t))
        = (t ^ (2 * α) * (t ^ (1 / 2 - α) * t ^ (-(α + 1 / 2)))) * (jacobiUD1 n α β t * besselV1 α N t) -
          (t ^ (2 * α) * (t ^ (-(α + 1 / 2)) * t ^ (1 / 2 - α))) * (jacobiU n α β t * besselV1D1 α N t) := by ring
      _ = jacobiUD1 n α β t * besselV1 α N t - jacobiU n α β t * besselV1D1 α N t := by rw [hp1, hp2, one_mul, one_mul]
  have hv2_lim : Tendsto (fun t : ℝ => t ^ (α - 1 / 2) * besselV2 α N t) (𝓝[>] 0)
      (𝓝 (-(N ^ (-α) * (2 : ℝ) ^ α * Real.Gamma α / Real.pi))) := by
    have h1 := (hY_sm_lim.comp hNt_lim).const_mul (N ^ (-α))
    have hval : N ^ (-α) * -((2 : ℝ) ^ α * Real.Gamma α / Real.pi) =
        -(N ^ (-α) * (2 : ℝ) ^ α * Real.Gamma α / Real.pi) := by ring
    rw [hval] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    unfold besselV2
    rw [Function.comp_apply, Real.sqrt_eq_rpow, Real.mul_rpow hN.le ht0.le]
    have hNN : N ^ (-α) * N ^ α = 1 := by rw [← Real.rpow_add hN, neg_add_cancel, Real.rpow_zero]
    have htt : t ^ (α - 1 / 2) * t ^ (1 / 2 : ℝ) = t ^ α := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    calc
      N ^ (-α) * (N ^ α * t ^ α * besselY α (N * t))
        = (N ^ (-α) * N ^ α) * (t ^ α * besselY α (N * t)) := by ring
      _ = t ^ α * besselY α (N * t) := by rw [hNN, one_mul]
      _ = t ^ (α - 1 / 2) * (t ^ (1 / 2 : ℝ) * besselY α (N * t)) := by rw [← htt]; ring
  have hv2'_lim : Tendsto (fun t : ℝ => t ^ (α + 1 / 2) * besselV2D1 α N t) (𝓝[>] 0)
      (𝓝 ((α - 1 / 2) * N ^ (-α) * (2 : ℝ) ^ α * Real.Gamma α / Real.pi)) := by
    have h1 := (((hY_sm_lim.comp hNt_lim).const_mul (1 / 2 : ℝ)).add (hYD_sm_lim.comp hNt_lim)).const_mul (N ^ (-α))
    have hval : N ^ (-α) * (1 / 2 * -((2 : ℝ) ^ α * Real.Gamma α / Real.pi) +
        α * (2 : ℝ) ^ α * Real.Gamma α / Real.pi) =
        (α - 1 / 2) * N ^ (-α) * (2 : ℝ) ^ α * Real.Gamma α / Real.pi := by ring
    rw [hval] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    unfold besselV2D1
    rw [Function.comp_apply, Function.comp_apply, Real.sqrt_eq_rpow, Real.mul_rpow hN.le ht0.le,
      Real.mul_rpow hN.le ht0.le]
    have hN1 : N ^ (-α) * N ^ α = 1 := by rw [← Real.rpow_add hN, neg_add_cancel, Real.rpow_zero]
    have hN2 : N ^ (-α) * N ^ (α + 1) = N := by
      rw [← Real.rpow_add hN, show -α + (α + 1) = 1 by ring, Real.rpow_one]
    have ht1 : t ^ (α + 1 / 2) / t ^ (1 / 2 : ℝ) = t ^ α := by
      rw [← Real.rpow_sub ht0]; congr 1; ring
    have ht2 : t ^ (α + 1 / 2) * t ^ (1 / 2 : ℝ) = t ^ (α + 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    calc
      N ^ (-α) * (1 / 2 * (N ^ α * t ^ α * besselY α (N * t)) +
          N ^ (α + 1) * t ^ (α + 1) * besselYD1 α (N * t))
        = (N ^ (-α) * N ^ α) * (1 / 2 * t ^ α * besselY α (N * t)) +
          (N ^ (-α) * N ^ (α + 1)) * (t ^ (α + 1) * besselYD1 α (N * t)) := by ring
      _ = 1 / 2 * (t ^ (α + 1 / 2) / t ^ (1 / 2 : ℝ)) * besselY α (N * t) +
          N * (t ^ (α + 1 / 2) * t ^ (1 / 2 : ℝ) * besselYD1 α (N * t)) := by rw [hN1, hN2, ht1, ht2, one_mul]
      _ = t ^ (α + 1 / 2) * (1 / (2 * t ^ (1 / 2 : ℝ)) * besselY α (N * t) +
          t ^ (1 / 2 : ℝ) * (N * besselYD1 α (N * t))) := by ring
  set C0 := (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ))
  have hW2_lim : Tendsto W2 (𝓝[>] 0) (𝓝 (-(2 / Real.pi) * C0)) := by
    have hprod := (hu'_lim.mul hv2_lim).sub (hu_lim.mul hv2'_lim)
    have hval : (α + 1 / 2) * (2 : ℝ) ^ (-(α + 1 / 2)) * jacobiP n α β 1 *
          -(N ^ (-α) * (2 : ℝ) ^ α * Real.Gamma α / Real.pi) -
        (2 : ℝ) ^ (-(α + 1 / 2)) * jacobiP n α β 1 *
          ((α - 1 / 2) * N ^ (-α) * (2 : ℝ) ^ α * Real.Gamma α / Real.pi) =
        -(2 / Real.pi) * C0 := by
      have h2pow : (2 : ℝ) ^ (-(α + 1 / 2)) * (2 : ℝ) ^ α = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      have hgam : α * Real.Gamma α = Real.Gamma (α + 1) := (Real.Gamma_add_one (by linarith)).symm
      have hP1 : jacobiP n α β 1 = Real.Gamma ((n : ℝ) + α + 1) / ((n.factorial : ℝ) * Real.Gamma (α + 1)) := by
        rw [jacobiP_at_one, realBinom_eq_gamma (by linarith)]
      have hga_ne : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      simp only [C0]
      calc
        (α + 1 / 2) * (2 : ℝ) ^ (-(α + 1 / 2)) * jacobiP n α β 1 *
            -(N ^ (-α) * (2 : ℝ) ^ α * Real.Gamma α / Real.pi) -
          (2 : ℝ) ^ (-(α + 1 / 2)) * jacobiP n α β 1 *
            ((α - 1 / 2) * N ^ (-α) * (2 : ℝ) ^ α * Real.Gamma α / Real.pi)
          = -(2 / Real.pi) * (((2 : ℝ) ^ (-(α + 1 / 2)) * (2 : ℝ) ^ α) * N ^ (-α) *
              (jacobiP n α β 1 * (α * Real.Gamma α))) := by ring
        _ = -(2 / Real.pi) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (-α) *
              (Real.Gamma ((n : ℝ) + α + 1) / ((n.factorial : ℝ) * Real.Gamma (α + 1)) * Real.Gamma (α + 1))) := by
              rw [h2pow, hgam, hP1]
        _ = -(2 / Real.pi) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (-α) *
              (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ))) := by
              congr 2; field_simp [hga_ne]
    rw [hval] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have hp1 : t ^ (1 / 2 - α) * t ^ (α - 1 / 2) = 1 := by
      rw [← Real.rpow_add ht0, show 1 / 2 - α + (α - 1 / 2) = 0 by ring, Real.rpow_zero]
    have hp2 : t ^ (-(α + 1 / 2)) * t ^ (α + 1 / 2) = 1 := by
      rw [← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero]
    simp only [W2]
    calc
      t ^ (1 / 2 - α) * jacobiUD1 n α β t * (t ^ (α - 1 / 2) * besselV2 α N t) -
          t ^ (-(α + 1 / 2)) * jacobiU n α β t * (t ^ (α + 1 / 2) * besselV2D1 α N t)
        = (t ^ (1 / 2 - α) * t ^ (α - 1 / 2)) * (jacobiUD1 n α β t * besselV2 α N t) -
          (t ^ (-(α + 1 / 2)) * t ^ (α + 1 / 2)) * (jacobiU n α β t * besselV2D1 α N t) := by ring
      _ = jacobiUD1 n α β t * besselV2 α N t - jacobiU n α β t * besselV2D1 α N t := by rw [hp1, hp2, one_mul, one_mul]
  -- Step 7: Combine F θ - F δ = ∫_{Ioc δ θ} g and take δ → 0⁺!
  have hF_lim : Tendsto (fun δ : ℝ => F θ - F δ) (𝓝[>] 0)
      (𝓝 ((2 / Real.pi) * jacobiU n α β θ - (2 / Real.pi) * C0 * besselV1 α N θ)) := by
    have hF0 : Tendsto F (𝓝[>] 0) (𝓝 ((2 / Real.pi) * C0 * besselV1 α N θ)) := by
      have h := (hW1_lim.const_mul (besselV2 α N θ)).sub (hW2_lim.const_mul (besselV1 α N θ))
      have hval : besselV2 α N θ * 0 - besselV1 α N θ * (-(2 / Real.pi) * C0) =
          (2 / Real.pi) * C0 * besselV1 α N θ := by ring
      rwa [hval] at h
    rw [← hFθ]
    exact tendsto_const_nhds.sub hF0
  have hEq : ∫ t in Ioo 0 θ, g t = (2 / Real.pi) * jacobiU n α β θ - (2 / Real.pi) * C0 * besselV1 α N θ := by
    refine tendsto_nhds_unique hint_lim ?_
    refine hF_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h0] with δ hδ using (hftc δ hδ.1 hδ.2).symm
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hfinal := congr_arg (fun x => (Real.pi / 2) * x) hEq
  have hscale : (Real.pi / 2) * ((2 / Real.pi) * jacobiU n α β θ - (2 / Real.pi) * C0 * besselV1 α N θ) =
      jacobiU n α β θ - C0 * besselV1 α N θ := by
    field_simp [hpi_ne]
  rw [hscale] at hfinal
  linarith

noncomputable def volterraWeight (α N θ : ℝ) : ℝ :=
  if θ ≤ 1 / N then (N * θ) ^ (α + 1 / 2) else 1

lemma volterraWeight_pos {α N θ : ℝ} (hN : 0 < N) (hθ : 0 < θ) :
    0 < volterraWeight α N θ := by
  unfold volterraWeight
  split_ifs
  · exact Real.rpow_pos_of_pos (mul_pos hN hθ) _
  · exact one_pos

/-- Kernel and main-term bounds for the Volterra integral operator with weight `volterraWeight`. -/
lemma volterra_kernel_bounds {α N CJ CY : ℝ} (hα : 1 / 2 < α) (hN : 0 < N)
    (hCJ : 0 < CJ) (hCY : 0 < CY)
    (hJ_sm : ∀ z : ℝ, 0 < z → z ≤ 1 → |besselJ α z| ≤ CJ * z ^ α)
    (hJ_lg : ∀ z : ℝ, 1 ≤ z → |besselJ α z| ≤ CJ * z ^ (-(1 / 2 : ℝ)))
    (hY_sm : ∀ z : ℝ, 0 < z → z ≤ 1 → |besselY α z| ≤ CY * z ^ (-α))
    (hY_lg : ∀ z : ℝ, 1 ≤ z → |besselY α z| ≤ CY * z ^ (-(1 / 2 : ℝ))) :
    (∀ θ : ℝ, 0 < θ → |besselV1 α N θ| ≤ CJ * N ^ (-(1 / 2 : ℝ)) * volterraWeight α N θ) ∧
    (∀ θ t : ℝ, 0 < t → t ≤ θ → θ ≤ 1 / N →
      |besselV2 α N θ * besselV1 α N t - besselV1 α N θ * besselV2 α N t| * volterraWeight α N t ≤
        (2 * CJ * CY) * volterraWeight α N θ * t) ∧
    (∀ θ t : ℝ, 0 < t → t ≤ θ → 1 / N < θ →
      |besselV2 α N θ * besselV1 α N t - besselV1 α N θ * besselV2 α N t| * volterraWeight α N t ≤
        (2 * CJ * CY) / N * volterraWeight α N θ) := by
  have hv1_w : ∀ θ : ℝ, 0 < θ → |besselV1 α N θ| ≤ CJ * N ^ (-(1 / 2 : ℝ)) * volterraWeight α N θ := by
    intro θ hθ
    unfold besselV1 volterraWeight
    rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr hθ), Real.sqrt_eq_rpow]
    split_ifs with hle
    · have hNt : N * θ ≤ 1 := by rwa [le_div_iff₀' hN] at hle
      have hJ := hJ_sm (N * θ) (mul_pos hN hθ) hNt
      have hcomb : θ ^ (1 / 2 : ℝ) * (N * θ) ^ α = N ^ (-(1 / 2 : ℝ)) * (N * θ) ^ (α + 1 / 2) := by
        rw [Real.mul_rpow hN.le hθ.le, Real.mul_rpow hN.le hθ.le]
        have h1 : N ^ (-(1 / 2 : ℝ)) * N ^ (α + 1 / 2) = N ^ α := by
          rw [← Real.rpow_add hN, show -(1 / 2 : ℝ) + (α + 1 / 2) = α by ring]
        have h2 : θ ^ (1 / 2 : ℝ) * θ ^ α = θ ^ (α + 1 / 2) := by
          rw [← Real.rpow_add hθ, show (1 / 2 : ℝ) + α = α + 1 / 2 by ring]
        calc θ ^ (1 / 2 : ℝ) * (N ^ α * θ ^ α)
            = N ^ α * (θ ^ (1 / 2 : ℝ) * θ ^ α) := by ring
          _ = (N ^ (-(1 / 2 : ℝ)) * N ^ (α + 1 / 2)) * θ ^ (α + 1 / 2) := by rw [h1, h2]
          _ = N ^ (-(1 / 2 : ℝ)) * (N ^ (α + 1 / 2) * θ ^ (α + 1 / 2)) := by ring
      calc θ ^ (1 / 2 : ℝ) * |besselJ α (N * θ)|
          ≤ θ ^ (1 / 2 : ℝ) * (CJ * (N * θ) ^ α) := by gcongr
        _ = CJ * (θ ^ (1 / 2 : ℝ) * (N * θ) ^ α) := by ring
        _ = CJ * N ^ (-(1 / 2 : ℝ)) * (N * θ) ^ (α + 1 / 2) := by rw [hcomb]; ring
    · have hNt : 1 ≤ N * θ := by
        have hgt : 1 / N < θ := lt_of_not_ge hle
        rw [div_lt_iff₀' hN] at hgt; linarith
      have hJ := hJ_lg (N * θ) hNt
      have hcomb : θ ^ (1 / 2 : ℝ) * (N * θ) ^ (-(1 / 2 : ℝ)) = N ^ (-(1 / 2 : ℝ)) := by
        rw [Real.mul_rpow hN.le hθ.le]
        have h1 : θ ^ (1 / 2 : ℝ) * θ ^ (-(1 / 2 : ℝ)) = 1 := by
          rw [← Real.rpow_add hθ, add_neg_cancel, Real.rpow_zero]
        calc θ ^ (1 / 2 : ℝ) * (N ^ (-(1 / 2 : ℝ)) * θ ^ (-(1 / 2 : ℝ)))
            = N ^ (-(1 / 2 : ℝ)) * (θ ^ (1 / 2 : ℝ) * θ ^ (-(1 / 2 : ℝ))) := by ring
          _ = N ^ (-(1 / 2 : ℝ)) := by rw [h1, mul_one]
      calc θ ^ (1 / 2 : ℝ) * |besselJ α (N * θ)|
          ≤ θ ^ (1 / 2 : ℝ) * (CJ * (N * θ) ^ (-(1 / 2 : ℝ))) := by gcongr
        _ = CJ * (θ ^ (1 / 2 : ℝ) * (N * θ) ^ (-(1 / 2 : ℝ))) := by ring
        _ = CJ * N ^ (-(1 / 2 : ℝ)) * 1 := by rw [hcomb, mul_one]
  refine ⟨hv1_w, ?_, ?_⟩
  · intro θ t ht0 htθ hθN
    have hθ0 : 0 < θ := lt_of_lt_of_le ht0 htθ
    have htN : t ≤ 1 / N := le_trans htθ hθN
    have hNθ_le : N * θ ≤ 1 := by rwa [le_div_iff₀' hN] at hθN
    have hNt_le : N * t ≤ 1 := by rwa [le_div_iff₀' hN] at htN
    have hwθ : volterraWeight α N θ = (N * θ) ^ (α + 1 / 2) := if_pos hθN
    have hwt : volterraWeight α N t = (N * t) ^ (α + 1 / 2) := if_pos htN
    have hv1t : |besselV1 α N t| ≤ CJ * N ^ (-(1 / 2 : ℝ)) * (N * t) ^ (α + 1 / 2) := by
      simpa [hwt] using hv1_w t ht0
    have hv1θ : |besselV1 α N θ| ≤ CJ * N ^ (-(1 / 2 : ℝ)) * (N * θ) ^ (α + 1 / 2) := by
      simpa [hwθ] using hv1_w θ hθ0
    have hv2_bd : ∀ x : ℝ, 0 < x → N * x ≤ 1 →
        |besselV2 α N x| ≤ CY * N ^ (-(1 / 2 : ℝ)) * (N * x) ^ (1 / 2 - α) := by
      intro x hx0 hNx
      unfold besselV2
      rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr hx0), Real.sqrt_eq_rpow]
      have hY := hY_sm (N * x) (mul_pos hN hx0) hNx
      have hcomb : x ^ (1 / 2 : ℝ) * (N * x) ^ (-α) = N ^ (-(1 / 2 : ℝ)) * (N * x) ^ (1 / 2 - α) := by
        rw [Real.mul_rpow hN.le hx0.le, Real.mul_rpow hN.le hx0.le]
        have h1 : N ^ (-(1 / 2 : ℝ)) * N ^ (1 / 2 - α) = N ^ (-α) := by
          rw [← Real.rpow_add hN, show -(1 / 2 : ℝ) + (1 / 2 - α) = -α by ring]
        have h2 : x ^ (1 / 2 : ℝ) * x ^ (-α) = x ^ (1 / 2 - α) := by
          rw [← Real.rpow_add hx0, show (1 / 2 : ℝ) + -α = 1 / 2 - α by ring]
        calc x ^ (1 / 2 : ℝ) * (N ^ (-α) * x ^ (-α))
            = N ^ (-α) * (x ^ (1 / 2 : ℝ) * x ^ (-α)) := by ring
          _ = (N ^ (-(1 / 2 : ℝ)) * N ^ (1 / 2 - α)) * x ^ (1 / 2 - α) := by rw [h1, h2]
          _ = N ^ (-(1 / 2 : ℝ)) * (N ^ (1 / 2 - α) * x ^ (1 / 2 - α)) := by ring
      calc x ^ (1 / 2 : ℝ) * |besselY α (N * x)|
          ≤ x ^ (1 / 2 : ℝ) * (CY * (N * x) ^ (-α)) := by gcongr
        _ = CY * (x ^ (1 / 2 : ℝ) * (N * x) ^ (-α)) := by ring
        _ = CY * N ^ (-(1 / 2 : ℝ)) * (N * x) ^ (1 / 2 - α) := by rw [hcomb]; ring
    have hv2θ := hv2_bd θ hθ0 hNθ_le
    have hv2t := hv2_bd t ht0 hNt_le
    have hN_inv : N ^ (-(1 / 2 : ℝ)) * N ^ (-(1 / 2 : ℝ)) = N⁻¹ := by
      rw [← Real.rpow_add hN, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
    have hterm1 : |besselV2 α N θ| * |besselV1 α N t| * volterraWeight α N t ≤
        CJ * CY * volterraWeight α N θ * t := by
      rw [hwt, hwθ]
      have hNt_pow : (N * t) ^ (α + 1 / 2) * (N * t) ^ (α + 1 / 2) = (N * t) ^ (2 * α) * (N * t) := by
        rw [← Real.rpow_add (mul_pos hN ht0), ← Real.rpow_add_one (mul_pos hN ht0).ne']; congr 1; ring
      have hmono : (N * t) ^ (2 * α) ≤ (N * θ) ^ (2 * α) :=
        Real.rpow_le_rpow (mul_pos hN ht0).le (mul_le_mul_of_nonneg_left htθ hN.le) (by linarith)
      have hcomb_θ : (N * θ) ^ (1 / 2 - α) * (N * θ) ^ (2 * α) = (N * θ) ^ (α + 1 / 2) := by
        rw [← Real.rpow_add (mul_pos hN hθ0)]; congr 1; ring
      calc
        |besselV2 α N θ| * |besselV1 α N t| * (N * t) ^ (α + 1 / 2)
          ≤ (CY * N ^ (-(1 / 2 : ℝ)) * (N * θ) ^ (1 / 2 - α)) *
              (CJ * N ^ (-(1 / 2 : ℝ)) * (N * t) ^ (α + 1 / 2)) * (N * t) ^ (α + 1 / 2) := by gcongr
        _ = CJ * CY * (N ^ (-(1 / 2 : ℝ)) * N ^ (-(1 / 2 : ℝ))) *
              ((N * θ) ^ (1 / 2 - α) * ((N * t) ^ (α + 1 / 2) * (N * t) ^ (α + 1 / 2))) := by ring
        _ = CJ * CY * N⁻¹ * ((N * θ) ^ (1 / 2 - α) * ((N * t) ^ (2 * α) * (N * t))) := by
              rw [hN_inv, hNt_pow]
        _ ≤ CJ * CY * N⁻¹ * ((N * θ) ^ (1 / 2 - α) * ((N * θ) ^ (2 * α) * (N * t))) := by gcongr
        _ = CJ * CY * (N⁻¹ * N) * ((N * θ) ^ (1 / 2 - α) * (N * θ) ^ (2 * α)) * t := by ring
        _ = CJ * CY * (N * θ) ^ (α + 1 / 2) * t := by rw [inv_mul_cancel₀ hN.ne', mul_one, hcomb_θ]
    have hterm2 : |besselV1 α N θ| * |besselV2 α N t| * volterraWeight α N t ≤
        CJ * CY * volterraWeight α N θ * t := by
      rw [hwt, hwθ]
      have hNt_pow : (N * t) ^ (1 / 2 - α) * (N * t) ^ (α + 1 / 2) = N * t := by
        rw [← Real.rpow_add (mul_pos hN ht0), show 1 / 2 - α + (α + 1 / 2) = 1 by ring, Real.rpow_one]
      calc
        |besselV1 α N θ| * |besselV2 α N t| * (N * t) ^ (α + 1 / 2)
          ≤ (CJ * N ^ (-(1 / 2 : ℝ)) * (N * θ) ^ (α + 1 / 2)) *
              (CY * N ^ (-(1 / 2 : ℝ)) * (N * t) ^ (1 / 2 - α)) * (N * t) ^ (α + 1 / 2) := by gcongr
        _ = CJ * CY * (N ^ (-(1 / 2 : ℝ)) * N ^ (-(1 / 2 : ℝ))) *
              (N * θ) ^ (α + 1 / 2) * ((N * t) ^ (1 / 2 - α) * (N * t) ^ (α + 1 / 2)) := by ring
        _ = CJ * CY * (N⁻¹ * N) * (N * θ) ^ (α + 1 / 2) * t := by rw [hN_inv, hNt_pow]; ring
        _ = CJ * CY * (N * θ) ^ (α + 1 / 2) * t := by rw [inv_mul_cancel₀ hN.ne', mul_one]
    have htri : |besselV2 α N θ * besselV1 α N t - besselV1 α N θ * besselV2 α N t| ≤
        |besselV2 α N θ| * |besselV1 α N t| + |besselV1 α N θ| * |besselV2 α N t| := by
      simpa [abs_mul] using abs_sub (besselV2 α N θ * besselV1 α N t) (besselV1 α N θ * besselV2 α N t)
    have hwt_nn : 0 ≤ volterraWeight α N t := (volterraWeight_pos hN ht0).le
    calc
      |besselV2 α N θ * besselV1 α N t - besselV1 α N θ * besselV2 α N t| * volterraWeight α N t
        ≤ (|besselV2 α N θ| * |besselV1 α N t| + |besselV1 α N θ| * |besselV2 α N t|) * volterraWeight α N t :=
            mul_le_mul_of_nonneg_right htri hwt_nn
      _ = |besselV2 α N θ| * |besselV1 α N t| * volterraWeight α N t +
            |besselV1 α N θ| * |besselV2 α N t| * volterraWeight α N t := by ring
      _ ≤ CJ * CY * volterraWeight α N θ * t + CJ * CY * volterraWeight α N θ * t := add_le_add hterm1 hterm2
      _ = (2 * CJ * CY) * volterraWeight α N θ * t := by ring
  · intro θ t ht0 htθ hNθ
    have hθ0 : 0 < θ := lt_of_lt_of_le ht0 htθ
    have hNθ_ge : 1 ≤ N * θ := by rw [div_lt_iff₀' hN] at hNθ; linarith
    have hwθ : volterraWeight α N θ = 1 := if_neg (not_le.mpr hNθ)
    have hN_inv : N ^ (-(1 / 2 : ℝ)) * N ^ (-(1 / 2 : ℝ)) = N⁻¹ := by
      rw [← Real.rpow_add hN, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
    have hv1θ : |besselV1 α N θ| ≤ CJ * N ^ (-(1 / 2 : ℝ)) := by simpa [hwθ] using hv1_w θ hθ0
    have hv2θ : |besselV2 α N θ| ≤ CY * N ^ (-(1 / 2 : ℝ)) := by
      unfold besselV2
      rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr hθ0), Real.sqrt_eq_rpow]
      have hY := hY_lg (N * θ) hNθ_ge
      have hcomb : θ ^ (1 / 2 : ℝ) * (N * θ) ^ (-(1 / 2 : ℝ)) = N ^ (-(1 / 2 : ℝ)) := by
        rw [Real.mul_rpow hN.le hθ0.le]
        have h1 : θ ^ (1 / 2 : ℝ) * θ ^ (-(1 / 2 : ℝ)) = 1 := by
          rw [← Real.rpow_add hθ0, add_neg_cancel, Real.rpow_zero]
        calc θ ^ (1 / 2 : ℝ) * (N ^ (-(1 / 2 : ℝ)) * θ ^ (-(1 / 2 : ℝ)))
            = N ^ (-(1 / 2 : ℝ)) * (θ ^ (1 / 2 : ℝ) * θ ^ (-(1 / 2 : ℝ))) := by ring
          _ = N ^ (-(1 / 2 : ℝ)) := by rw [h1, mul_one]
      calc θ ^ (1 / 2 : ℝ) * |besselY α (N * θ)|
          ≤ θ ^ (1 / 2 : ℝ) * (CY * (N * θ) ^ (-(1 / 2 : ℝ))) := by gcongr
        _ = CY * (θ ^ (1 / 2 : ℝ) * (N * θ) ^ (-(1 / 2 : ℝ))) := by ring
        _ = CY * N ^ (-(1 / 2 : ℝ)) := by rw [hcomb]
    have hwt_le1 : volterraWeight α N t ≤ 1 := by
      unfold volterraWeight; split_ifs with hle
      · have hNt : N * t ≤ 1 := by rwa [le_div_iff₀' hN] at hle
        exact Real.rpow_le_one (mul_pos hN ht0).le hNt (by linarith)
      · exact le_rfl
    have hv1t : |besselV1 α N t| * volterraWeight α N t ≤ CJ * N ^ (-(1 / 2 : ℝ)) := by
      have hwt_nn : 0 ≤ volterraWeight α N t := (volterraWeight_pos hN ht0).le
      calc |besselV1 α N t| * volterraWeight α N t
          ≤ (CJ * N ^ (-(1 / 2 : ℝ)) * volterraWeight α N t) * volterraWeight α N t :=
              mul_le_mul_of_nonneg_right (hv1_w t ht0) hwt_nn
        _ ≤ (CJ * N ^ (-(1 / 2 : ℝ)) * 1) * 1 := by gcongr
        _ = CJ * N ^ (-(1 / 2 : ℝ)) := by ring
    have hv2t : |besselV2 α N t| * volterraWeight α N t ≤ CY * N ^ (-(1 / 2 : ℝ)) := by
      unfold besselV2 volterraWeight
      rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr ht0), Real.sqrt_eq_rpow]
      split_ifs with hle
      · have hNt_le : N * t ≤ 1 := by rwa [le_div_iff₀' hN] at hle
        have hY := hY_sm (N * t) (mul_pos hN ht0) hNt_le
        have hcomb : t ^ (1 / 2 : ℝ) * (N * t) ^ (-α) * (N * t) ^ (α + 1 / 2) =
            N ^ (-(1 / 2 : ℝ)) * (N * t) := by
          rw [Real.mul_rpow hN.le ht0.le, Real.mul_rpow hN.le ht0.le]
          have h1 : N ^ (-α) * N ^ (α + 1 / 2) = N ^ (-(1 / 2 : ℝ)) * N := by
            rw [← Real.rpow_add hN, ← Real.rpow_add_one hN.ne']; congr 1; ring
          have h2 : t ^ (1 / 2 : ℝ) * t ^ (-α) * t ^ (α + 1 / 2) = t := by
            rw [← Real.rpow_add ht0, ← Real.rpow_add ht0,
              show (1 / 2 : ℝ) + -α + (α + 1 / 2) = 1 by ring, Real.rpow_one]
          calc t ^ (1 / 2 : ℝ) * (N ^ (-α) * t ^ (-α)) * (N ^ (α + 1 / 2) * t ^ (α + 1 / 2))
              = (N ^ (-α) * N ^ (α + 1 / 2)) * (t ^ (1 / 2 : ℝ) * t ^ (-α) * t ^ (α + 1 / 2)) := by ring
            _ = N ^ (-(1 / 2 : ℝ)) * N * t := by rw [h1, h2]
            _ = N ^ (-(1 / 2 : ℝ)) * (N * t) := by ring
        calc t ^ (1 / 2 : ℝ) * |besselY α (N * t)| * (N * t) ^ (α + 1 / 2)
            ≤ t ^ (1 / 2 : ℝ) * (CY * (N * t) ^ (-α)) * (N * t) ^ (α + 1 / 2) := by gcongr
          _ = CY * (t ^ (1 / 2 : ℝ) * (N * t) ^ (-α) * (N * t) ^ (α + 1 / 2)) := by ring
          _ = CY * N ^ (-(1 / 2 : ℝ)) * (N * t) := by rw [hcomb]; ring
          _ ≤ CY * N ^ (-(1 / 2 : ℝ)) * 1 := by gcongr
          _ = CY * N ^ (-(1 / 2 : ℝ)) := mul_one _
      · have hNt_ge : 1 ≤ N * t := by
          have hgt : 1 / N < t := lt_of_not_ge hle
          rw [div_lt_iff₀' hN] at hgt; linarith
        have hY := hY_lg (N * t) hNt_ge
        have hcomb : t ^ (1 / 2 : ℝ) * (N * t) ^ (-(1 / 2 : ℝ)) = N ^ (-(1 / 2 : ℝ)) := by
          rw [Real.mul_rpow hN.le ht0.le]
          have h1 : t ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) = 1 := by
            rw [← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero]
          calc t ^ (1 / 2 : ℝ) * (N ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)))
              = N ^ (-(1 / 2 : ℝ)) * (t ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) := by ring
            _ = N ^ (-(1 / 2 : ℝ)) := by rw [h1, mul_one]
        calc t ^ (1 / 2 : ℝ) * |besselY α (N * t)| * 1
            ≤ t ^ (1 / 2 : ℝ) * (CY * (N * t) ^ (-(1 / 2 : ℝ))) * 1 := by gcongr
          _ = CY * (t ^ (1 / 2 : ℝ) * (N * t) ^ (-(1 / 2 : ℝ))) := by ring
          _ = CY * N ^ (-(1 / 2 : ℝ)) := by rw [hcomb]
    have htri : |besselV2 α N θ * besselV1 α N t - besselV1 α N θ * besselV2 α N t| ≤
        |besselV2 α N θ| * |besselV1 α N t| + |besselV1 α N θ| * |besselV2 α N t| := by
      simpa [abs_mul] using abs_sub (besselV2 α N θ * besselV1 α N t) (besselV1 α N θ * besselV2 α N t)
    have hwt_nn : 0 ≤ volterraWeight α N t := (volterraWeight_pos hN ht0).le
    rw [hwθ, mul_one]
    calc
      |besselV2 α N θ * besselV1 α N t - besselV1 α N θ * besselV2 α N t| * volterraWeight α N t
        ≤ (|besselV2 α N θ| * |besselV1 α N t| + |besselV1 α N θ| * |besselV2 α N t|) * volterraWeight α N t :=
            mul_le_mul_of_nonneg_right htri hwt_nn
      _ = |besselV2 α N θ| * (|besselV1 α N t| * volterraWeight α N t) +
            |besselV1 α N θ| * (|besselV2 α N t| * volterraWeight α N t) := by ring
      _ ≤ (CY * N ^ (-(1 / 2 : ℝ))) * (CJ * N ^ (-(1 / 2 : ℝ))) +
            (CJ * N ^ (-(1 / 2 : ℝ))) * (CY * N ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = (2 * CJ * CY) * (N ^ (-(1 / 2 : ℝ)) * N ^ (-(1 / 2 : ℝ))) := by ring
      _ = (2 * CJ * CY) / N := by rw [hN_inv, div_eq_mul_inv]

/-- Helper converting the Volterra error bound on `jacobiU` into both Hilb bounds on `(0, π - ε']`. -/
lemma hilb_volterra_divide (n : ℕ) {α β ε' N B_int C_main S θ : ℝ}
    (hα : 1 / 2 < α) (hε' : 0 < ε') (hε'_le : ε' ≤ Real.pi / 2)
    (hN : 0 < N) (hB_int : 0 < B_int) (hC_main : 0 < C_main) (_hS_nn : 0 ≤ S)
    (hS_le : S ≤ 2 * C_main * N ^ (-(1 / 2 : ℝ)))
    (hθ0 : 0 < θ) (hθhi : θ ≤ Real.pi - ε')
    (herr : |jacobiU n α β θ - (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (-α) *
        (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) * besselV1 α N θ| ≤
      (if θ ≤ 1 / N then B_int * θ ^ 2 * volterraWeight α N θ * S
        else B_int * (θ / N) * volterraWeight α N θ * S)) :
    |(Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ β * jacobiP n α β (Real.cos θ) -
      N ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
        Real.sqrt (θ / Real.sin θ) * besselJ α (N * θ)| ≤
      ((Real.sqrt (Real.sin (ε' / 2) / Real.pi))⁻¹ * (B_int * (2 * C_main))) *
        Real.sqrt θ * N ^ (-(3 / 2 : ℝ)) ∧
    |(Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ β * jacobiP n α β (Real.cos θ) -
      N ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
        Real.sqrt (θ / Real.sin θ) * besselJ α (N * θ)| ≤
      ((Real.sqrt (Real.sin (ε' / 2) / Real.pi))⁻¹ * (B_int * (2 * C_main))) *
        θ ^ (α + 2) * N ^ α := by
  have hθpi : θ < Real.pi := by linarith
  have hs0 : 0 < Real.sin (θ / 2) := sin_half_pos hθ0 hθpi
  have hc0 : 0 < Real.cos (θ / 2) := cos_half_pos hθ0 hθpi
  have hsin_eps_pos : 0 < Real.sin (ε' / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set D_eps := (Real.sqrt (Real.sin (ε' / 2) / Real.pi))⁻¹
  have hD_eps_pos : 0 < D_eps := inv_pos.mpr (Real.sqrt_pos.mpr (div_pos hsin_eps_pos Real.pi_pos))
  set C_vol := D_eps * (B_int * (2 * C_main))
  have hC_vol_pos : 0 < C_vol := by positivity
  have hsinθ : Real.sin θ = 2 * (Real.sin (θ / 2) * Real.cos (θ / 2)) := by
    have h := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith
  have hsinθ_pos : 0 < Real.sin θ := by rw [hsinθ]; positivity
  set denom := (Real.sin (θ / 2)) ^ (1 / 2 : ℝ) * (Real.cos (θ / 2)) ^ (1 / 2 : ℝ)
  have hdenom_pos : 0 < denom := mul_pos (Real.rpow_pos_of_pos hs0 _) (Real.rpow_pos_of_pos hc0 _)
  have hdenom_eq : denom = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.sin θ) := by
    simp only [denom, hsinθ]
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hs0.le,
      Real.sqrt_mul two_pos.le, Real.sqrt_eq_rpow 2, ← mul_assoc, ← Real.rpow_add two_pos,
      neg_add_cancel, Real.rpow_zero, one_mul]
  have hquot :
      (Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ β * jacobiP n α β (Real.cos θ) -
        N ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
          Real.sqrt (θ / Real.sin θ) * besselJ α (N * θ) =
      (jacobiU n α β θ - (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (-α) *
        (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) * besselV1 α N θ) / denom := by
    rw [eq_div_iff hdenom_pos.ne']
    have hu_eq : jacobiU n α β θ =
        ((Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ β * jacobiP n α β (Real.cos θ)) * denom := by
      unfold jacobiU
      simp only [denom]
      rw [Real.rpow_add hs0, Real.rpow_add hc0]; ring
    have hv_eq : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * besselV1 α N θ =
        Real.sqrt (θ / Real.sin θ) * besselJ α (N * θ) * denom := by
      unfold besselV1
      rw [hdenom_eq, Real.sqrt_div hθ0.le]
      have hsq_ne : Real.sqrt (Real.sin θ) ≠ 0 := (Real.sqrt_pos.mpr hsinθ_pos).ne'
      field_simp [hsq_ne]
    rw [hu_eq, show (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (-α) *
        (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) * besselV1 α N θ =
        N ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
          ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * besselV1 α N θ) by ring, hv_eq]
    ring
  have hdenom_lb : Real.sqrt (Real.sin (ε' / 2) / Real.pi) * Real.sqrt θ ≤ denom := by
    have hs_lb : θ / Real.pi ≤ Real.sin (θ / 2) := by
      have h1 := Real.mul_le_sin (half_pos hθ0).le (by linarith : θ / 2 ≤ Real.pi / 2)
      linarith [show 2 / Real.pi * (θ / 2) = θ / Real.pi by ring]
    have hc_lb : Real.sin (ε' / 2) ≤ Real.cos (θ / 2) := by
      rw [show Real.sin (ε' / 2) = Real.cos (Real.pi / 2 - ε' / 2) by rw [Real.cos_pi_div_two_sub]]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have hprod_lb : (Real.sin (ε' / 2) / Real.pi) * θ ≤ Real.sin (θ / 2) * Real.cos (θ / 2) := by
      calc (Real.sin (ε' / 2) / Real.pi) * θ = (θ / Real.pi) * Real.sin (ε' / 2) := by ring
        _ ≤ Real.sin (θ / 2) * Real.cos (θ / 2) := mul_le_mul hs_lb hc_lb hsin_eps_pos.le hs0.le
    simp only [denom]
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hs0.le,
      ← Real.sqrt_mul (div_nonneg hsin_eps_pos.le Real.pi_pos.le)]
    exact Real.sqrt_le_sqrt hprod_lb
  have hinv_denom : denom⁻¹ ≤ D_eps / Real.sqrt θ := by
    calc denom⁻¹
        ≤ (Real.sqrt (Real.sin (ε' / 2) / Real.pi) * Real.sqrt θ)⁻¹ :=
          inv_anti₀ (mul_pos (Real.sqrt_pos.mpr (div_pos hsin_eps_pos Real.pi_pos)) (Real.sqrt_pos.mpr hθ0)) hdenom_lb
      _ = D_eps / Real.sqrt θ := by simp only [D_eps]; rw [mul_inv]; ring
  rw [hquot, abs_div, abs_of_pos hdenom_pos, div_eq_mul_inv]
  have hcross : θ ^ (α + 2) * N ^ α = Real.sqrt θ * N ^ (-(3 / 2 : ℝ)) * (N * θ) ^ (α + 3 / 2) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hN.le hθ0.le]
    have h1 : N ^ (-(3 / 2 : ℝ)) * N ^ (α + 3 / 2) = N ^ α := by
      rw [← Real.rpow_add hN]; congr 1; ring
    have h2 : θ ^ (1 / 2 : ℝ) * θ ^ (α + 3 / 2) = θ ^ (α + 2) := by
      rw [← Real.rpow_add hθ0]; congr 1; ring
    calc θ ^ (α + 2) * N ^ α
        = (θ ^ (1 / 2 : ℝ) * θ ^ (α + 3 / 2)) * (N ^ (-(3 / 2 : ℝ)) * N ^ (α + 3 / 2)) := by rw [h1, h2]
      _ = θ ^ (1 / 2 : ℝ) * N ^ (-(3 / 2 : ℝ)) * (N ^ (α + 3 / 2) * θ ^ (α + 3 / 2)) := by ring
  split_ifs at herr with hle
  · have hNt_le : N * θ ≤ 1 := by rwa [le_div_iff₀' hN] at hle
    have hwθ : volterraWeight α N θ = (N * θ) ^ (α + 1 / 2) := if_pos hle
    rw [hwθ] at herr
    have hsm : |jacobiU n α β θ - (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (-α) *
        (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) * besselV1 α N θ| * denom⁻¹ ≤
        C_vol * θ ^ (α + 2) * N ^ α := by
      have hpow_comb : θ ^ 2 * (N * θ) ^ (α + 1 / 2) * N ^ (-(1 / 2 : ℝ)) / Real.sqrt θ =
          θ ^ (α + 2) * N ^ α := by
        rw [Real.mul_rpow hN.le hθ0.le, Real.sqrt_eq_rpow]
        have h1 : N ^ (α + 1 / 2) * N ^ (-(1 / 2 : ℝ)) = N ^ α := by
          rw [← Real.rpow_add hN]; congr 1; ring
        have h2 : θ ^ 2 * θ ^ (α + 1 / 2) / θ ^ (1 / 2 : ℝ) = θ ^ (α + 2) := by
          rw [← Real.rpow_natCast θ 2, ← Real.rpow_add hθ0, ← Real.rpow_sub hθ0]; congr 1; push_cast; ring
        calc θ ^ 2 * (N ^ (α + 1 / 2) * θ ^ (α + 1 / 2)) * N ^ (-(1 / 2 : ℝ)) / θ ^ (1 / 2 : ℝ)
            = (θ ^ 2 * θ ^ (α + 1 / 2) / θ ^ (1 / 2 : ℝ)) * (N ^ (α + 1 / 2) * N ^ (-(1 / 2 : ℝ))) := by ring
          _ = θ ^ (α + 2) * N ^ α := by rw [h1, h2]
      calc
        |jacobiU n α β θ - (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (-α) *
            (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) * besselV1 α N θ| * denom⁻¹
          ≤ (B_int * θ ^ 2 * (N * θ) ^ (α + 1 / 2) * (2 * C_main * N ^ (-(1 / 2 : ℝ)))) *
              (D_eps / Real.sqrt θ) := by
              have h1 := le_trans herr (mul_le_mul_of_nonneg_left hS_le (by positivity))
              exact mul_le_mul h1 hinv_denom (inv_nonneg.mpr hdenom_pos.le) (by positivity)
        _ = C_vol * (θ ^ 2 * (N * θ) ^ (α + 1 / 2) * N ^ (-(1 / 2 : ℝ)) / Real.sqrt θ) := by
              simp only [C_vol]; ring
        _ = C_vol * θ ^ (α + 2) * N ^ α := by rw [hpow_comb]; ring
    refine ⟨?_, hsm⟩
    have hNt_pow : (N * θ) ^ (α + 3 / 2) ≤ 1 := Real.rpow_le_one (mul_pos hN hθ0).le hNt_le (by linarith)
    calc
      |jacobiU n α β θ - (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (-α) *
          (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) * besselV1 α N θ| * denom⁻¹
        ≤ C_vol * (θ ^ (α + 2) * N ^ α) := by linarith
      _ = C_vol * Real.sqrt θ * N ^ (-(3 / 2 : ℝ)) * (N * θ) ^ (α + 3 / 2) := by rw [hcross]; ring
      _ ≤ C_vol * Real.sqrt θ * N ^ (-(3 / 2 : ℝ)) * 1 := by gcongr
      _ = C_vol * Real.sqrt θ * N ^ (-(3 / 2 : ℝ)) := mul_one _
  · have hNt_ge : 1 ≤ N * θ := by
      have hgt : 1 / N < θ := lt_of_not_ge hle
      rw [div_lt_iff₀' hN] at hgt; linarith
    have hwθ : volterraWeight α N θ = 1 := if_neg hle
    rw [hwθ, mul_one] at herr
    have hlg : |jacobiU n α β θ - (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (-α) *
        (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) * besselV1 α N θ| * denom⁻¹ ≤
        C_vol * Real.sqrt θ * N ^ (-(3 / 2 : ℝ)) := by
      have hpow_comb : (θ / N) * N ^ (-(1 / 2 : ℝ)) / Real.sqrt θ = Real.sqrt θ * N ^ (-(3 / 2 : ℝ)) := by
        have h1 : θ / Real.sqrt θ = Real.sqrt θ := by
          rw [div_eq_iff (Real.sqrt_pos.mpr hθ0).ne', Real.mul_self_sqrt hθ0.le]
        have h2 : N ^ (-(1 / 2 : ℝ)) / N = N ^ (-(3 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one N, ← Real.rpow_add hN]; congr 1; ring
        calc (θ / N) * N ^ (-(1 / 2 : ℝ)) / Real.sqrt θ
            = (θ / Real.sqrt θ) * (N ^ (-(1 / 2 : ℝ)) / N) := by ring
          _ = Real.sqrt θ * N ^ (-(3 / 2 : ℝ)) := by rw [h1, h2]
      calc
        |jacobiU n α β θ - (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (-α) *
            (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) * besselV1 α N θ| * denom⁻¹
          ≤ (B_int * (θ / N) * (2 * C_main * N ^ (-(1 / 2 : ℝ)))) * (D_eps / Real.sqrt θ) := by
              have h1 := le_trans herr (mul_le_mul_of_nonneg_left hS_le (by positivity))
              exact mul_le_mul h1 hinv_denom (inv_nonneg.mpr hdenom_pos.le) (by positivity)
        _ = C_vol * ((θ / N) * N ^ (-(1 / 2 : ℝ)) / Real.sqrt θ) := by simp only [C_vol]; ring
        _ = C_vol * Real.sqrt θ * N ^ (-(3 / 2 : ℝ)) := by rw [hpow_comb]; ring
    refine ⟨hlg, ?_⟩
    have hNt_pow : 1 ≤ (N * θ) ^ (α + 3 / 2) := Real.one_le_rpow hNt_ge (by linarith)
    calc
      |jacobiU n α β θ - (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (-α) *
          (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) * besselV1 α N θ| * denom⁻¹
        ≤ C_vol * Real.sqrt θ * N ^ (-(3 / 2 : ℝ)) * 1 := by linarith
      _ ≤ C_vol * Real.sqrt θ * N ^ (-(3 / 2 : ℝ)) * (N * θ) ^ (α + 3 / 2) := by gcongr
      _ = C_vol * (Real.sqrt θ * N ^ (-(3 / 2 : ℝ)) * (N * θ) ^ (α + 3 / 2)) := by ring
      _ = C_vol * θ ^ (α + 2) * N ^ α := by rw [← hcross]; ring

/-- Base case of Hilb's formula (Szego Theorem 8.21.12) for all α > 1/2 and arbitrary real β. -/
lemma hilb_of_gt_half {α β c ε : ℝ} (hα : 1 / 2 < α) (hc : 0 < c) (hε : 0 < ε) :
    ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ), n₀ ≤ n →
      (∀ θ : ℝ, c / (n : ℝ) ≤ θ → θ ≤ Real.pi - ε →
        |(Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ β * jacobiP n α β (Real.cos θ) -
          (hilbN n α β) ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
            Real.sqrt (θ / Real.sin θ) * besselJ α (hilbN n α β * θ)|
          ≤ C * Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      (∀ θ : ℝ, 0 < θ → θ ≤ c / (n : ℝ) →
        |(Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ β * jacobiP n α β (Real.cos θ) -
          (hilbN n α β) ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
            Real.sqrt (θ / Real.sin θ) * besselJ α (hilbN n α β * θ)|
          ≤ C * θ ^ (α + 2) * (n : ℝ) ^ α) := by
  set ε' := min ε (Real.pi / 2)
  have hε' : 0 < ε' := lt_min hε (half_pos Real.pi_pos)
  have hε'_le_pi2 : ε' ≤ Real.pi / 2 := min_le_right _ _
  have hpi_sub_pos : 0 < Real.pi - ε' := by linarith [Real.pi_pos]
  obtain ⟨M, hM, hpot⟩ := jacobiPot_bound α β hε'
  obtain ⟨CJ, hCJ, hJ_sm, hJ_lg⟩ := besselJ_global_bound hα
  obtain ⟨CY, hCY, hY_sm, hY_lg⟩ := besselY_global_bound hα
  obtain ⟨n_gam, C_gam, hC_gam, hgam_asymp⟩ := gamma_ratio_asymp α β
  set C_main := (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + C_gam) * CJ
  have hC_main_pos : 0 < C_main := by positivity
  set B_int := (Real.pi / 2) * M * (2 * CJ * CY)
  have hB_int_pos : 0 < B_int := by positivity
  set hsin_eps := Real.sin (ε' / 2)
  have hsin_eps_pos : 0 < hsin_eps := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set D_eps := (Real.sqrt (hsin_eps / Real.pi))⁻¹
  have hD_eps_pos : 0 < D_eps := inv_pos.mpr (Real.sqrt_pos.mpr (div_pos hsin_eps_pos Real.pi_pos))
  set s := (α + β + 1) / 2
  set n₀ : ℕ := max (max n_gam 2)
    (max (Nat.ceil (2 * |s| + 2))
      (max (Nat.ceil (c / (Real.pi - ε') + 1)) (Nat.ceil (4 * B_int * Real.pi + 2 * |s| + 2))))
  set C_vol := D_eps * (B_int * (2 * C_main))
  have hC_vol_pos : 0 < C_vol := by positivity
  set C_fin := C_vol * max ((2 : ℝ) ^ (3 / 2 : ℝ)) ((2 : ℝ) ^ α)
  have hC_fin_pos : 0 < C_fin := by positivity
  refine ⟨n₀, C_fin, hC_fin_pos, fun n hn => ?_⟩
  have hn_gam : n_gam ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hns : 2 * |s| + 2 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn))
  have hnc : c / (Real.pi - ε') + 1 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr
      (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn))
  have hnB : 4 * B_int * Real.pi + 2 * |s| + 2 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr
      (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn))
  set N := hilbN n α β
  have hN_eq : N = (n : ℝ) + s := rfl
  have hN_lo : (n : ℝ) / 2 ≤ N := by linarith [neg_abs_le s]
  have hN_hi : N ≤ 2 * (n : ℝ) := by linarith [le_abs_self s]
  have hN1 : 1 ≤ N := by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2]
  have hN : 0 < N := by linarith
  have hN_big : 2 * B_int * Real.pi ≤ N := by linarith [neg_abs_le s]
  have hcn_le : c / (n : ℝ) ≤ Real.pi - ε' := by
    rw [div_le_iff₀ hn_pos]
    have h1 : c / (Real.pi - ε') ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ hpi_sub_pos] at h1
    linarith
  obtain ⟨_, _, _, hgam_bd⟩ := hgam_asymp n hn_gam
  have hgam_le : |N ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ))| ≤ 1 + C_gam := by
    have h1 : |N ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) - 1| ≤ C_gam :=
      le_trans hgam_bd (div_le_self hC_gam.le (by exact_mod_cast (by omega : 1 ≤ n)))
    have h2 := abs_sub_abs_le_abs_sub (N ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ))) 1
    rw [abs_one] at h2; linarith
  obtain ⟨hv1_w, hker_small, hker_large⟩ :=
    volterra_kernel_bounds hα hN hCJ hCY hJ_sm hJ_lg hY_sm hY_lg
  let w : ℝ → ℝ := volterraWeight α N
  have hw_pos : ∀ θ : ℝ, 0 < θ → 0 < w θ := fun θ hθ => volterraWeight_pos hN hθ
  let Sset : Set ℝ := (fun t => |jacobiU n α β t| / w t) '' Ioc (0 : ℝ) (Real.pi - ε')
  have hS_ne : Sset.Nonempty := ⟨|jacobiU n α β (Real.pi - ε')| / w (Real.pi - ε'),
    Real.pi - ε', ⟨hpi_sub_pos, le_rfl⟩, rfl⟩
  have hS_bdd : BddAbove Sset := by
    obtain ⟨BP, hBP⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (continuous_jacobiP n α β).continuousOn
    set BP' := max BP 0
    set Bcos := max (1 : ℝ) (hsin_eps ^ (β + 1 / 2))
    refine ⟨max (N ^ (-(α + 1 / 2))) 1 * Bcos * BP', ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 < t := ht.1
    have htpi : t < Real.pi := by linarith [ht.2]
    have hs0 : 0 < Real.sin (t / 2) := sin_half_pos ht0 htpi
    have hc0 : 0 < Real.cos (t / 2) := cos_half_pos ht0 htpi
    have hcos_ge : hsin_eps ≤ Real.cos (t / 2) := by
      simp only [hsin_eps]
      rw [show Real.sin (ε' / 2) = Real.cos (Real.pi / 2 - ε' / 2) by rw [Real.cos_pi_div_two_sub]]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith [ht.2])
    have hc_pow : (Real.cos (t / 2)) ^ (β + 1 / 2) ≤ Bcos := by
      by_cases hb : 0 ≤ β + 1 / 2
      · exact le_trans (Real.rpow_le_one hc0.le (Real.cos_le_one _) hb) (le_max_left _ _)
      · exact le_trans (Real.rpow_le_rpow_of_nonpos hsin_eps_pos hcos_ge (le_of_not_ge hb)) (le_max_right _ _)
    have hP_le : |jacobiP n α β (Real.cos t)| ≤ BP' :=
      le_trans (by simpa [Real.norm_eq_abs] using hBP (Real.cos t) ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩)
        (le_max_left _ _)
    have hs_div : (Real.sin (t / 2)) ^ (α + 1 / 2) / w t ≤ max (N ^ (-(α + 1 / 2))) 1 := by
      dsimp only [w]; unfold volterraWeight; split_ifs with hle
      · have hsin_le : Real.sin (t / 2) ≤ t := le_trans (Real.sin_lt (half_pos ht0)).le (by linarith)
        have h1 : (Real.sin (t / 2)) ^ (α + 1 / 2) / (N * t) ^ (α + 1 / 2) ≤
            t ^ (α + 1 / 2) / (N * t) ^ (α + 1 / 2) :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow hs0.le hsin_le (by linarith))
            (Real.rpow_nonneg (mul_pos hN ht0).le _)
        have h2 : t ^ (α + 1 / 2) / (N * t) ^ (α + 1 / 2) = N ^ (-(α + 1 / 2)) := by
          rw [Real.mul_rpow hN.le ht0.le, Real.rpow_neg hN.le]
          have htp_ne : t ^ (α + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
          field_simp [htp_ne]
        exact le_trans (by rwa [h2] at h1) (le_max_left _ _)
      · rw [div_one]
        exact le_trans (Real.rpow_le_one hs0.le (Real.sin_le_one _) (by linarith)) (le_max_right _ _)
    dsimp only
    unfold jacobiU
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 _), abs_of_pos (Real.rpow_pos_of_pos hc0 _),
      mul_div_right_comm, mul_div_right_comm]
    have hBcos_nn : 0 ≤ Bcos := le_trans zero_le_one (le_max_left _ _)
    have hBP'_nn : 0 ≤ BP' := le_max_right _ _
    gcongr
  set S := sSup Sset
  have hS_nn : 0 ≤ S := by
    have hmem : |jacobiU n α β (Real.pi - ε')| / w (Real.pi - ε') ∈ Sset :=
      ⟨Real.pi - ε', ⟨hpi_sub_pos, le_rfl⟩, rfl⟩
    exact le_trans (div_nonneg (abs_nonneg _) (hw_pos _ hpi_sub_pos).le) (le_csSup hS_bdd hmem)
  have hu_le_Sw : ∀ t ∈ Ioc (0 : ℝ) (Real.pi - ε'), |jacobiU n α β t| ≤ S * w t := by
    intro t ht
    have hmem : |jacobiU n α β t| / w t ∈ Sset := ⟨t, ht, rfl⟩
    exact (div_le_iff₀ (hw_pos t ht.1)).mp (le_csSup hS_bdd hmem)
  -- Bound the Volterra integral in terms of S for every θ ∈ Ioc 0 (π - ε')
  have hvol_err : ∀ θ ∈ Ioc (0 : ℝ) (Real.pi - ε'),
      |jacobiU n α β θ - (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (-α) *
        (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) * besselV1 α N θ| ≤
        (if θ ≤ 1 / N then B_int * θ ^ 2 * w θ * S else B_int * (θ / N) * w θ * S) := by
    intro θ hθ
    have hθ0 : 0 < θ := hθ.1
    have hθpi : θ < Real.pi := by linarith [hθ.2]
    obtain ⟨hint, hvol⟩ := jacobiU_volterra n (β := β) hα hN hθ0 hθpi
    have hdiff : jacobiU n α β θ - (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (-α) *
        (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) * besselV1 α N θ =
        (Real.pi / 2) * ∫ t in Ioo 0 θ,
          (besselV2 α N θ * besselV1 α N t - besselV1 α N θ * besselV2 α N t) *
          jacobiPot α β t * jacobiU n α β t := by linarith
    rw [hdiff, abs_mul, abs_of_pos (half_pos Real.pi_pos)]
    split_ifs with hle
    · have hdom : IntegrableOn (fun t : ℝ => (M * (2 * CJ * CY) * w θ * S) * t) (Ioo 0 θ) :=
        ((continuousOn_const.mul continuousOn_id).integrableOn_Icc).mono_set Ioo_subset_Icc_self
      have hnorm := MeasureTheory.norm_integral_le_of_norm_le
        (f := fun t : ℝ => (besselV2 α N θ * besselV1 α N t - besselV1 α N θ * besselV2 α N t) *
          jacobiPot α β t * jacobiU n α β t)
        (μ := volume.restrict (Ioo (0 : ℝ) θ)) hdom (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht0 : 0 < t := ht.1
        have ht_mem : t ∈ Ioc (0 : ℝ) (Real.pi - ε') := ⟨ht0, le_trans ht.2.le hθ.2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 := hpot t ht0 (le_trans ht.2.le hθ.2)
        have h2 := hu_le_Sw t ht_mem
        have h3 := hker_small θ t ht0 ht.2.le hle
        calc
          |besselV2 α N θ * besselV1 α N t - besselV1 α N θ * besselV2 α N t| * |jacobiPot α β t| * |jacobiU n α β t|
            ≤ |besselV2 α N θ * besselV1 α N t - besselV1 α N θ * besselV2 α N t| * M * (S * w t) := by gcongr
          _ = M * S * (|besselV2 α N θ * besselV1 α N t - besselV1 α N θ * besselV2 α N t| * w t) := by ring
          _ ≤ M * S * ((2 * CJ * CY) * w θ * t) := by gcongr
          _ = (M * (2 * CJ * CY) * w θ * S) * t := by ring)
      rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul] at hnorm
      have hint_t : ∫ t in Ioo (0 : ℝ) θ, t = θ ^ 2 / 2 := by
        rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hθ0.le]
        simp [integral_id]
      rw [hint_t] at hnorm
      have hhalf : θ ^ 2 / 2 ≤ θ ^ 2 := by nlinarith [sq_nonneg θ]
      have hwθ_nn : 0 ≤ w θ := (hw_pos θ hθ0).le
      calc
        Real.pi / 2 * |∫ t in Ioo 0 θ, (besselV2 α N θ * besselV1 α N t - besselV1 α N θ * besselV2 α N t) *
            jacobiPot α β t * jacobiU n α β t|
          ≤ Real.pi / 2 * (M * (2 * CJ * CY) * w θ * S * (θ ^ 2 / 2)) := by gcongr
        _ ≤ Real.pi / 2 * (M * (2 * CJ * CY) * w θ * S * θ ^ 2) := by gcongr
        _ = B_int * θ ^ 2 * w θ * S := by simp only [B_int]; ring
    · have hgt : 1 / N < θ := lt_of_not_ge hle
      have hdom : IntegrableOn (fun _ : ℝ => M * ((2 * CJ * CY) / N * w θ) * S) (Ioo 0 θ) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      have hnorm := MeasureTheory.norm_integral_le_of_norm_le
        (f := fun t : ℝ => (besselV2 α N θ * besselV1 α N t - besselV1 α N θ * besselV2 α N t) *
          jacobiPot α β t * jacobiU n α β t)
        (μ := volume.restrict (Ioo (0 : ℝ) θ)) hdom (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht0 : 0 < t := ht.1
        have ht_mem : t ∈ Ioc (0 : ℝ) (Real.pi - ε') := ⟨ht0, le_trans ht.2.le hθ.2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 := hpot t ht0 (le_trans ht.2.le hθ.2)
        have h2 := hu_le_Sw t ht_mem
        have h3 := hker_large θ t ht0 ht.2.le hgt
        calc
          |besselV2 α N θ * besselV1 α N t - besselV1 α N θ * besselV2 α N t| * |jacobiPot α β t| * |jacobiU n α β t|
            ≤ |besselV2 α N θ * besselV1 α N t - besselV1 α N θ * besselV2 α N t| * M * (S * w t) := by gcongr
          _ = M * S * (|besselV2 α N θ * besselV1 α N t - besselV1 α N θ * besselV2 α N t| * w t) := by ring
          _ ≤ M * S * ((2 * CJ * CY) / N * w θ) := by gcongr
          _ = M * ((2 * CJ * CY) / N * w θ) * S := by ring)
      rw [Real.norm_eq_abs, MeasureTheory.setIntegral_const, smul_eq_mul,
        Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith : 0 ≤ θ - 0), sub_zero] at hnorm
      calc
        Real.pi / 2 * |∫ t in Ioo 0 θ, (besselV2 α N θ * besselV1 α N t - besselV1 α N θ * besselV2 α N t) *
            jacobiPot α β t * jacobiU n α β t|
          ≤ Real.pi / 2 * (θ * (M * ((2 * CJ * CY) / N * w θ) * S)) := by gcongr
        _ = B_int * (θ / N) * w θ * S := by simp only [B_int]; ring
  -- Deduce S ≤ 2 * C_main * N ^ (-1/2) by contraction!
  have hS_le : S ≤ 2 * C_main * N ^ (-(1 / 2 : ℝ)) := by
    have hS_step : S ≤ C_main * N ^ (-(1 / 2 : ℝ)) + (B_int * Real.pi / N) * S := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨θ, hθ, rfl⟩
      have hθ0 : 0 < θ := hθ.1
      have hθpi : θ ≤ Real.pi := by linarith [hθ.2]
      have herr := hvol_err θ hθ
      have herr_unif : |jacobiU n α β θ - (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (-α) *
          (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) * besselV1 α N θ| ≤
          (B_int * Real.pi / N) * S * w θ := by
        split_ifs at herr with hle
        · have hθ2 : θ ^ 2 ≤ Real.pi / N := by
            calc θ ^ 2 = θ * θ := sq θ
              _ ≤ Real.pi * (1 / N) := mul_le_mul hθpi hle hθ0.le Real.pi_pos.le
              _ = Real.pi / N := by ring
          calc
            |jacobiU n α β θ - (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (-α) *
                (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) * besselV1 α N θ|
              ≤ B_int * θ ^ 2 * w θ * S := herr
            _ ≤ B_int * (Real.pi / N) * w θ * S := by gcongr; exact (hw_pos θ hθ0).le
            _ = (B_int * Real.pi / N) * S * w θ := by ring
        · calc
            |jacobiU n α β θ - (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (-α) *
                (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) * besselV1 α N θ|
              ≤ B_int * (θ / N) * w θ * S := herr
            _ ≤ B_int * (Real.pi / N) * w θ * S := by gcongr; exact (hw_pos θ hθ0).le
            _ = (B_int * Real.pi / N) * S * w θ := by ring
      have hmain : |(2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (-α) *
          (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) * besselV1 α N θ| ≤
          C_main * N ^ (-(1 / 2 : ℝ)) * w θ := by
        rw [show (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (-α) *
            (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) * besselV1 α N θ =
            (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (N ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ))) *
              besselV1 α N θ by ring,
          abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos two_pos _)]
        have hv1 := hv1_w θ hθ0
        calc
          (2 : ℝ) ^ (-(1 / 2 : ℝ)) * |N ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ))| *
              |besselV1 α N θ|
            ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + C_gam) * (CJ * N ^ (-(1 / 2 : ℝ)) * w θ) := by gcongr
          _ = C_main * N ^ (-(1 / 2 : ℝ)) * w θ := by simp only [C_main]; ring
      have hu_tri : |jacobiU n α β θ| ≤ (C_main * N ^ (-(1 / 2 : ℝ)) + (B_int * Real.pi / N) * S) * w θ := by
        have h1 := abs_add_le
          (jacobiU n α β θ - (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (-α) *
            (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) * besselV1 α N θ)
          ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ^ (-α) *
            (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) * besselV1 α N θ)
        rw [sub_add_cancel] at h1
        linarith
      exact (div_le_iff₀ (hw_pos θ hθ0)).mpr hu_tri
    have hcoeff : B_int * Real.pi / N ≤ 1 / 2 := by
      rw [div_le_iff₀ hN]; linarith
    have hhalf : (B_int * Real.pi / N) * S ≤ (1 / 2) * S :=
      mul_le_mul_of_nonneg_right hcoeff hS_nn
    linarith
  -- Now divide by (sin(θ/2))^(1/2) * (cos(θ/2))^(1/2) = √(sin θ / 2) for ANY θ ∈ Ioc 0 (π - ε')!
  have hmaster : ∀ θ ∈ Ioc (0 : ℝ) (Real.pi - ε'),
      |(Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ β * jacobiP n α β (Real.cos θ) -
        N ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
          Real.sqrt (θ / Real.sin θ) * besselJ α (N * θ)| ≤
        C_vol * Real.sqrt θ * N ^ (-(3 / 2 : ℝ)) ∧
      |(Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ β * jacobiP n α β (Real.cos θ) -
        N ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
          Real.sqrt (θ / Real.sin θ) * besselJ α (N * θ)| ≤
        C_vol * θ ^ (α + 2) * N ^ α :=
    fun θ hθ => hilb_volterra_divide n hα hε' hε'_le_pi2 hN hB_int_pos hC_main_pos hS_nn hS_le
      hθ.1 hθ.2 (hvol_err θ hθ)
  -- Convert N^(-3/2) ≤ 2^(3/2) * n^(-3/2) and N^α ≤ 2^α * n^α!
  have hN_pow1 : N ^ (-(3 / 2 : ℝ)) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (half_pos hn_pos) hN_lo (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    have h2 : ((n : ℝ) / 2) ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.div_rpow hn_pos.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
    rwa [h2] at h1
  have hN_pow2 : N ^ α ≤ (2 : ℝ) ^ α * (n : ℝ) ^ α := by
    have h1 := Real.rpow_le_rpow hN.le hN_hi (by linarith : 0 ≤ α)
    rwa [Real.mul_rpow two_pos.le hn_pos.le] at h1
  constructor
  · intro θ hθlo hθhi
    have hθ0 : 0 < θ := lt_of_lt_of_le (div_pos hc hn_pos) hθlo
    have hθhi' : θ ≤ Real.pi - ε' := le_trans hθhi (by linarith [min_le_left ε (Real.pi / 2)])
    have h1 := (hmaster θ ⟨hθ0, hθhi'⟩).1
    have hmax : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ max ((2 : ℝ) ^ (3 / 2 : ℝ)) ((2 : ℝ) ^ α) := le_max_left _ _
    calc
      |(Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ β * jacobiP n α β (Real.cos θ) -
          N ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
            Real.sqrt (θ / Real.sin θ) * besselJ α (N * θ)|
        ≤ C_vol * Real.sqrt θ * N ^ (-(3 / 2 : ℝ)) := h1
      _ ≤ C_vol * Real.sqrt θ * ((2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by gcongr
      _ = (C_vol * (2 : ℝ) ^ (3 / 2 : ℝ)) * Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
      _ ≤ C_fin * Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
          simp only [C_fin]; gcongr
  · intro θ hθ0 hθhi
    have hθhi' : θ ≤ Real.pi - ε' := le_trans hθhi hcn_le
    have h1 := (hmaster θ ⟨hθ0, hθhi'⟩).2
    have hmax : (2 : ℝ) ^ α ≤ max ((2 : ℝ) ^ (3 / 2 : ℝ)) ((2 : ℝ) ^ α) := le_max_right _ _
    calc
      |(Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ β * jacobiP n α β (Real.cos θ) -
          N ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
            Real.sqrt (θ / Real.sin θ) * besselJ α (N * θ)|
        ≤ C_vol * θ ^ (α + 2) * N ^ α := h1
      _ ≤ C_vol * θ ^ (α + 2) * ((2 : ℝ) ^ α * (n : ℝ) ^ α) := by gcongr
      _ = (C_vol * (2 : ℝ) ^ α) * θ ^ (α + 2) * (n : ℝ) ^ α := by ring
      _ ≤ C_fin * θ ^ (α + 2) * (n : ℝ) ^ α := by
          simp only [C_fin]; gcongr

/-! ### Section 5: Downward α-shift induction to ALL real α, β ∈ ℝ -/

/-- Hankel asymptotic formula for J_α(z) on [c, ∞) for α > 1/2. -/
lemma besselJ_hankel_asymp_gt_half {α c : ℝ} (hα : 1 / 2 < α) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, c ≤ z →
      |besselJ α z - Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - (α + 1 / 2) * (Real.pi / 2))| ≤
        C * z ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁, hlarge⟩ := hankelH1_large_z hα
  obtain ⟨CJ, hCJ, hJ_sm, _⟩ := besselJ_global_bound hα
  set C₂ := CJ + Real.sqrt (2 / (Real.pi * c)) + 1
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun z hz => ?_⟩
  have hz0 : 0 < z := lt_of_lt_of_le hc hz
  by_cases hz1 : 1 ≤ z
  · have h1 := (hlarge z hz1).1
    have hre_eq : (hankelH1 α z - ((Real.sqrt (2 / (Real.pi * z)) : ℝ) : ℂ) * hankelPhase α z).re =
        besselJ α z - Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - (α + 1 / 2) * (Real.pi / 2)) := by
      rw [Complex.sub_re, hankelH1_re_eq_besselJ hα hz0, Complex.re_ofReal_mul]
      congr 2
      unfold hankelPhase
      set x := z - (α + 1 / 2) * (Real.pi / 2)
      have harg : Complex.I * ((z : ℂ) - ((α + 1 / 2 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) =
          (x : ℂ) * Complex.I := by simp only [x]; push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    have h2 : |besselJ α z - Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - (α + 1 / 2) * (Real.pi / 2))| ≤
        C₁ * z ^ (-(3 / 2 : ℝ)) := by
      rw [← hre_eq]
      exact le_trans (Complex.abs_re_le_norm _) h1
    exact le_trans h2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hz0.le _))
  · have hz_le1 : z ≤ 1 := le_of_not_ge hz1
    have hJ : |besselJ α z| ≤ CJ := by
      have h1 := hJ_sm z hz0 hz_le1
      have h2 : z ^ α ≤ 1 := Real.rpow_le_one hz0.le hz_le1 (by linarith)
      nlinarith
    have hsq : Real.sqrt (2 / (Real.pi * z)) ≤ Real.sqrt (2 / (Real.pi * c)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left two_pos.le (mul_pos Real.pi_pos hc)
        (mul_le_mul_of_nonneg_left hz Real.pi_pos.le))
    have htri : |besselJ α z - Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - (α + 1 / 2) * (Real.pi / 2))| ≤ C₂ := by
      have h1 := abs_sub (besselJ α z) (Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - (α + 1 / 2) * (Real.pi / 2)))
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
      have h2 : Real.sqrt (2 / (Real.pi * z)) * |Real.cos (z - (α + 1 / 2) * (Real.pi / 2))| ≤
          Real.sqrt (2 / (Real.pi * c)) :=
        le_trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)) hsq
      simp only [C₂]; linarith
    have hz_pow : 1 ≤ z ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg hz0.le]
      exact one_le_inv₀ (Real.rpow_pos_of_pos hz0 _) |>.mpr (Real.rpow_le_one hz0.le hz_le1 (by norm_num))
    have hC2_nn : 0 ≤ C₂ := by simp only [C₂]; positivity
    calc
      |besselJ α z - Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - (α + 1 / 2) * (Real.pi / 2))|
        ≤ C₂ * 1 := by linarith
      _ ≤ C₂ * z ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hz_pow hC2_nn
      _ ≤ max C₁ C₂ * z ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hz0.le _)

/-- Hankel asymptotic formula for J_α(z) on [c, ∞) for ALL real α ∈ ℝ, proved by downward recurrence! -/
lemma besselJ_hankel_asymp_all (α : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, c ≤ z →
      |besselJ α z - Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - (α + 1 / 2) * (Real.pi / 2))| ≤
        C * z ^ (-(3 / 2 : ℝ)) := by
  have hind : ∀ k : ℕ, ∀ x : ℝ, (1 / 2 : ℝ) - (k : ℝ) < x →
      ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, c ≤ z →
        |besselJ x z - Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - (x + 1 / 2) * (Real.pi / 2))| ≤
          C * z ^ (-(3 / 2 : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      exact besselJ_hankel_asymp_gt_half (by simpa using hx) hc
    | succ k ih =>
      intro x hx
      obtain ⟨C₀, hC₀, h0⟩ := ih (x + 1) (by push_cast at hx; linarith)
      obtain ⟨C₁, hC₁, h1⟩ := ih (x + 2) (by push_cast at hx; linarith)
      set B₀ := Real.sqrt (2 / Real.pi) + C₀ / c
      have hB₀_pos : 0 < B₀ := by positivity
      refine ⟨2 * |x + 1| * B₀ + C₁, by positivity, fun z hz => ?_⟩
      have hz0 : 0 < z := lt_of_lt_of_le hc hz
      have hrec := besselJ_recurrence (x + 1) hz0
      have hJx : besselJ x z = (2 * (x + 1) / z) * besselJ (x + 1) z - besselJ (x + 2) z := by
        have h1' : x + 1 - 1 = x := by ring
        have h2' : x + 1 + 1 = x + 2 := by ring
        rw [h1', h2'] at hrec
        linarith
      have hcos : Real.cos (z - (x + 1 / 2) * (Real.pi / 2)) =
          -Real.cos (z - ((x + 2) + 1 / 2) * (Real.pi / 2)) := by
        rw [show z - (x + 1 / 2) * (Real.pi / 2) = (z - ((x + 2) + 1 / 2) * (Real.pi / 2)) + Real.pi by ring,
          Real.cos_add_pi]
      have hsplit : besselJ x z - Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - (x + 1 / 2) * (Real.pi / 2)) =
          (2 * (x + 1) / z) * besselJ (x + 1) z -
            (besselJ (x + 2) z - Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - ((x + 2) + 1 / 2) * (Real.pi / 2))) := by
        rw [hJx, hcos]; ring
      -- Bound |J_{x+1}(z)| ≤ B₀ * z^(-1/2)
      have hJ1_bd : |besselJ (x + 1) z| ≤ B₀ * z ^ (-(1 / 2 : ℝ)) := by
        have htri := abs_add_le
          (besselJ (x + 1) z - Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - ((x + 1) + 1 / 2) * (Real.pi / 2)))
          (Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - ((x + 1) + 1 / 2) * (Real.pi / 2)))
        rw [sub_add_cancel] at htri
        have hmain : |Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - ((x + 1) + 1 / 2) * (Real.pi / 2))| ≤
            Real.sqrt (2 / Real.pi) * z ^ (-(1 / 2 : ℝ)) := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), sqrt_two_div_pi_mul hz0]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
        have herr : C₀ * z ^ (-(3 / 2 : ℝ)) ≤ (C₀ / c) * z ^ (-(1 / 2 : ℝ)) := by
          have hz32 : z ^ (-(3 / 2 : ℝ)) = z ^ (-(1 / 2 : ℝ)) / z := by
            calc z ^ (-(3 / 2 : ℝ)) = z ^ (-(1 / 2 : ℝ) - 1) := by congr 1; ring
              _ = z ^ (-(1 / 2 : ℝ)) / z := by rw [Real.rpow_sub hz0, Real.rpow_one]
          rw [hz32]
          calc C₀ * (z ^ (-(1 / 2 : ℝ)) / z) = (C₀ / z) * z ^ (-(1 / 2 : ℝ)) := by ring
            _ ≤ (C₀ / c) * z ^ (-(1 / 2 : ℝ)) := by
                gcongr
        have h0z := h0 z hz
        simp only [B₀]
        linarith
      have hz32 : z ^ (-(1 / 2 : ℝ)) / z = z ^ (-(3 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one z, ← Real.rpow_add hz0]; congr 1; ring
      have hterm1 : |(2 * (x + 1) / z) * besselJ (x + 1) z| ≤ 2 * |x + 1| * B₀ * z ^ (-(3 / 2 : ℝ)) := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hz0]
        calc
          2 * |x + 1| / z * |besselJ (x + 1) z|
            ≤ 2 * |x + 1| / z * (B₀ * z ^ (-(1 / 2 : ℝ))) := by gcongr
          _ = 2 * |x + 1| * B₀ * (z ^ (-(1 / 2 : ℝ)) / z) := by ring
          _ = 2 * |x + 1| * B₀ * z ^ (-(3 / 2 : ℝ)) := by rw [hz32]
      rw [hsplit]
      calc
        |(2 * (x + 1) / z) * besselJ (x + 1) z -
            (besselJ (x + 2) z - Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - ((x + 2) + 1 / 2) * (Real.pi / 2)))|
          ≤ |(2 * (x + 1) / z) * besselJ (x + 1) z| +
              |besselJ (x + 2) z - Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - ((x + 2) + 1 / 2) * (Real.pi / 2))| :=
              abs_sub _ _
        _ ≤ 2 * |x + 1| * B₀ * z ^ (-(3 / 2 : ℝ)) + C₁ * z ^ (-(3 / 2 : ℝ)) := add_le_add hterm1 (h1 z hz)
        _ = (2 * |x + 1| * B₀ + C₁) * z ^ (-(3 / 2 : ℝ)) := by ring
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 / 2 : ℝ) - (k : ℝ) < α :=
    ⟨Nat.ceil (max 0 (1 - α)), by
      have h1 : max 0 (1 - α) ≤ (Nat.ceil (max 0 (1 - α)) : ℝ) := Nat.le_ceil _
      linarith [le_max_right (0 : ℝ) (1 - α)]⟩
  exact hind k α hk

/-- Large-z bound |J_α(z)| ≤ C * z^(-1/2) for ALL real α ∈ ℝ and z ≥ c > 0. -/
lemma besselJ_large_bound (α : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, c ≤ z → |besselJ α z| ≤ C * z ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hhan⟩ := besselJ_hankel_asymp_all α hc
  refine ⟨Real.sqrt (2 / Real.pi) + C₀ / c, by positivity, fun z hz => ?_⟩
  have hz0 : 0 < z := lt_of_lt_of_le hc hz
  have htri := abs_add_le
    (besselJ α z - Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - (α + 1 / 2) * (Real.pi / 2)))
    (Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - (α + 1 / 2) * (Real.pi / 2)))
  rw [sub_add_cancel] at htri
  have hmain : |Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - (α + 1 / 2) * (Real.pi / 2))| ≤
      Real.sqrt (2 / Real.pi) * z ^ (-(1 / 2 : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), sqrt_two_div_pi_mul hz0]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have herr : C₀ * z ^ (-(3 / 2 : ℝ)) ≤ (C₀ / c) * z ^ (-(1 / 2 : ℝ)) := by
    have hz32 : z ^ (-(3 / 2 : ℝ)) = z ^ (-(1 / 2 : ℝ)) / z := by
      calc z ^ (-(3 / 2 : ℝ)) = z ^ (-(1 / 2 : ℝ) - 1) := by congr 1; ring
        _ = z ^ (-(1 / 2 : ℝ)) / z := by rw [Real.rpow_sub hz0, Real.rpow_one]
    rw [hz32]
    calc C₀ * (z ^ (-(1 / 2 : ℝ)) / z) = (C₀ / z) * z ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ (C₀ / c) * z ^ (-(1 / 2 : ℝ)) := by gcongr
  have h0z := hhan z hz
  linarith

/-- Elementary cotangent approximation |(θ/2) * cos(θ/2) / sin(θ/2) - 1| ≤ (π/12) * θ^2 for θ ∈ (0, π). -/
lemma half_cot_sub_one_le {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    |(θ / 2) * (Real.cos (θ / 2) / Real.sin (θ / 2)) - 1| ≤ (Real.pi / 12) * θ ^ 2 := by
  set t := θ / 2
  have ht0 : 0 < t := half_pos h0
  have htpi : t ≤ Real.pi / 2 := by simp only [t]; linarith
  have hs0 : 0 < Real.sin t := sin_half_pos h0 hpi
  have hrew : t * (Real.cos t / Real.sin t) - 1 = (t * (Real.cos t - 1) + (t - Real.sin t)) / Real.sin t := by
    field_simp [hs0.ne']; ring
  rw [hrew, abs_div, abs_of_pos hs0]
  have hcos_err : |Real.cos t - 1| ≤ t ^ 2 / 2 := by
    have h1 : 1 - Real.cos t = 2 * (Real.sin (t / 2)) ^ 2 := by
      have hc := Real.cos_two_mul' (t / 2)
      rw [show 2 * (t / 2) = t by ring] at hc
      nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
    rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.cos_le_one t]), h1]
    have h2 : |Real.sin (t / 2)| ≤ t / 2 := by
      rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (half_pos ht0) (by linarith))]
      exact (Real.sin_lt (half_pos ht0)).le
    have h3 : (Real.sin (t / 2)) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2))]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (t / 2))]) h2
    linarith [show (2 : ℝ) * (t / 2) ^ 2 = t ^ 2 / 2 by ring]
  have hsin_err : |t - Real.sin t| ≤ t ^ 3 / 6 := by
    rw [abs_of_nonneg (by linarith [(Real.sin_lt ht0).le])]
    linarith [Real.sin_gt_sub_cube ht0]
  have hnum : |t * (Real.cos t - 1) + (t - Real.sin t)| ≤ (2 / 3) * t ^ 3 := by
    calc |t * (Real.cos t - 1) + (t - Real.sin t)|
        ≤ |t * (Real.cos t - 1)| + |t - Real.sin t| := abs_add_le _ _
      _ = t * |Real.cos t - 1| + |t - Real.sin t| := by rw [abs_mul, abs_of_pos ht0]
      _ ≤ t * (t ^ 2 / 2) + t ^ 3 / 6 := add_le_add (mul_le_mul_of_nonneg_left hcos_err ht0.le) hsin_err
      _ = (2 / 3) * t ^ 3 := by ring
  have hden : (2 / Real.pi) * t ≤ Real.sin t := Real.mul_le_sin ht0.le htpi
  calc
    |t * (Real.cos t - 1) + (t - Real.sin t)| / Real.sin t
      ≤ ((2 / 3) * t ^ 3) / ((2 / Real.pi) * t) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = (Real.pi / 12) * θ ^ 2 := by
          simp only [t]; field_simp [h0.ne', Real.pi_ne_zero]; ring

/-- Hilb's formula statement parameterized by `(α, β)` for downward induction. -/
def HilbHolds (α β : ℝ) : Prop :=
  ∀ c ε : ℝ, 0 < c → 0 < ε →
    ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ), n₀ ≤ n →
      (∀ θ : ℝ, c / (n : ℝ) ≤ θ → θ ≤ Real.pi - ε →
        |(Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ β * jacobiP n α β (Real.cos θ) -
          (hilbN n α β) ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
            Real.sqrt (θ / Real.sin θ) * besselJ α (hilbN n α β * θ)|
          ≤ C * Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      (∀ θ : ℝ, 0 < θ → θ ≤ c / (n : ℝ) →
        |(Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ β * jacobiP n α β (Real.cos θ) -
          (hilbN n α β) ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
            Real.sqrt (θ / Real.sin θ) * besselJ α (hilbN n α β * θ)|
          ≤ C * θ ^ (α + 2) * (n : ℝ) ^ α)

/-- Exact 4-term decomposition of Hilb's remainder for `(α - 1, β)` in terms of `(α, β - 1)` and `(α + 1, β)`. -/
lemma hilb_shift_decomp (m : ℕ) {α β θ : ℝ}
    (h0 : 0 < θ) (hpi : θ < Real.pi)
    (hna : 0 < ((m + 1 : ℕ) : ℝ) + α) (hN : 0 < hilbN (m + 1) (α - 1) β) :
    let n := m + 1
    let N := hilbN n (α - 1) β
    let G0 := N ^ (-(α - 1)) * (Real.Gamma ((n : ℝ) + (α - 1) + 1) / (n.factorial : ℝ))
    let G1 := (hilbN n α (β - 1)) ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ))
    let G2 := (hilbN m (α + 1) β) ^ (-(α + 1)) * (Real.Gamma ((m : ℝ) + (α + 1) + 1) / (m.factorial : ℝ))
    let L0 := (Real.sin (θ / 2)) ^ (α - 1) * (Real.cos (θ / 2)) ^ β * jacobiP n (α - 1) β (Real.cos θ)
    let L1 := (Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ (β - 1) * jacobiP n α (β - 1) (Real.cos θ)
    let L2 := (Real.sin (θ / 2)) ^ (α + 1) * (Real.cos (θ / 2)) ^ β * jacobiP m (α + 1) β (Real.cos θ)
    let M0 := G0 * Real.sqrt (θ / Real.sin θ) * besselJ (α - 1) (N * θ)
    let M1 := G1 * Real.sqrt (θ / Real.sin θ) * besselJ α (hilbN n α (β - 1) * θ)
    let M2 := G2 * Real.sqrt (θ / Real.sin θ) * besselJ (α + 1) (hilbN m (α + 1) β * θ)
    L0 - M0 =
      (α / ((n : ℝ) + α)) * (Real.cos (θ / 2) / Real.sin (θ / 2)) * (L1 - M1) -
      (((n : ℝ) + α + β) / ((n : ℝ) + α)) * (L2 - M2) +
      (2 * α / (N * θ)) * ((θ / 2) * (Real.cos (θ / 2) / Real.sin (θ / 2)) - 1) *
        G0 * Real.sqrt (θ / Real.sin θ) * besselJ α (N * θ) +
      ((α + β) ^ 2 / (4 * N ^ 2)) * G0 * Real.sqrt (θ / Real.sin θ) * besselJ (α + 1) (N * θ) := by
  dsimp only
  set n := m + 1
  set N := hilbN n (α - 1) β
  have hN1 : hilbN n α (β - 1) = N := by simp only [N, hilbN]; ring
  have hN2 : hilbN m (α + 1) β = N := by simp only [N, n, hilbN]; push_cast; ring
  have hs0 : 0 < Real.sin (θ / 2) := sin_half_pos h0 hpi
  have hc0 : 0 < Real.cos (θ / 2) := cos_half_pos h0 hpi
  have h1cos : (1 - Real.cos θ) / 2 = (Real.sin (θ / 2)) ^ 2 := by
    have hc := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hc
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  -- Step 1: L0 = (α / (n + α)) * (cos(θ/2)/sin(θ/2)) * L1 - ((n + α + β)/(n + α)) * L2
  have hL : (Real.sin (θ / 2)) ^ (α - 1) * (Real.cos (θ / 2)) ^ β * jacobiP n (α - 1) β (Real.cos θ) =
      (α / ((n : ℝ) + α)) * (Real.cos (θ / 2) / Real.sin (θ / 2)) *
        ((Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ (β - 1) * jacobiP n α (β - 1) (Real.cos θ)) -
      (((n : ℝ) + α + β) / ((n : ℝ) + α)) *
        ((Real.sin (θ / 2)) ^ (α + 1) * (Real.cos (θ / 2)) ^ β * jacobiP m (α + 1) β (Real.cos θ)) := by
    have hsh := jacobiP_shift_alpha m α β (Real.cos θ)
    rw [h1cos] at hsh
    have hP : jacobiP n (α - 1) β (Real.cos θ) =
        (α / ((n : ℝ) + α)) * jacobiP n α (β - 1) (Real.cos θ) -
        (((n : ℝ) + α + β) / ((n : ℝ) + α)) * (Real.sin (θ / 2)) ^ 2 * jacobiP m (α + 1) β (Real.cos θ) := by
      have hna_ne : ((n : ℝ) + α) ≠ 0 := hna.ne'
      simp only [n] at hna_ne ⊢
      field_simp [hna_ne]
      linarith
    have hs1 : (Real.sin (θ / 2)) ^ (α - 1) = (Real.sin (θ / 2)) ^ α / Real.sin (θ / 2) := by
      rw [Real.rpow_sub hs0, Real.rpow_one]
    have hc1 : (Real.cos (θ / 2)) ^ β = Real.cos (θ / 2) * (Real.cos (θ / 2)) ^ (β - 1) := by
      conv_lhs => rw [show β = 1 + (β - 1) by ring, Real.rpow_add hc0, Real.rpow_one]
    have hs2 : (Real.sin (θ / 2)) ^ (α - 1) * (Real.sin (θ / 2)) ^ 2 = (Real.sin (θ / 2)) ^ (α + 1) := by
      rw [← Real.rpow_natCast (Real.sin (θ / 2)) 2, ← Real.rpow_add hs0]; congr 1; push_cast; ring
    have hsc : (Real.sin (θ / 2)) ^ (α - 1) * (Real.cos (θ / 2)) ^ β =
        (Real.cos (θ / 2) / Real.sin (θ / 2)) * ((Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ (β - 1)) := by
      rw [hs1, hc1]; ring
    rw [hP]
    calc
      (Real.sin (θ / 2)) ^ (α - 1) * (Real.cos (θ / 2)) ^ β *
          (α / ((n : ℝ) + α) * jacobiP n α (β - 1) (Real.cos θ) -
            ((n : ℝ) + α + β) / ((n : ℝ) + α) * (Real.sin (θ / 2)) ^ 2 * jacobiP m (α + 1) β (Real.cos θ))
        = (α / ((n : ℝ) + α)) * ((Real.sin (θ / 2)) ^ (α - 1) * (Real.cos (θ / 2)) ^ β) *
            jacobiP n α (β - 1) (Real.cos θ) -
          (((n : ℝ) + α + β) / ((n : ℝ) + α)) *
            (((Real.sin (θ / 2)) ^ (α - 1) * (Real.sin (θ / 2)) ^ 2) * (Real.cos (θ / 2)) ^ β *
              jacobiP m (α + 1) β (Real.cos θ)) := by ring
      _ = (α / ((n : ℝ) + α)) * (Real.cos (θ / 2) / Real.sin (θ / 2)) *
            ((Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ (β - 1) * jacobiP n α (β - 1) (Real.cos θ)) -
          (((n : ℝ) + α + β) / ((n : ℝ) + α)) *
            ((Real.sin (θ / 2)) ^ (α + 1) * (Real.cos (θ / 2)) ^ β * jacobiP m (α + 1) β (Real.cos θ)) := by
            rw [hsc, hs2]; ring
  -- Step 2: Relate G1 and G2 to G0!
  set G0 := N ^ (-(α - 1)) * (Real.Gamma ((n : ℝ) + (α - 1) + 1) / (n.factorial : ℝ))
  have hgam_step : Real.Gamma ((n : ℝ) + α + 1) = ((n : ℝ) + α) * Real.Gamma ((n : ℝ) + (α - 1) + 1) := by
    rw [show (n : ℝ) + (α - 1) + 1 = (n : ℝ) + α by ring, Real.Gamma_add_one hna.ne']
  have hG1 : (α / ((n : ℝ) + α)) * (N ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ))) =
      (α / N) * G0 := by
    have hpow : N ^ (-α) = N ^ (-(α - 1)) / N := by
      calc N ^ (-α) = N ^ (-(α - 1) - 1) := by congr 1; ring
        _ = N ^ (-(α - 1)) / N := by rw [Real.rpow_sub hN, Real.rpow_one]
    have hna_ne : ((n : ℝ) + α) ≠ 0 := hna.ne'
    simp only [G0]
    rw [hgam_step, hpow]
    field_simp [hna_ne, hN.ne']
  have hG2 : (((n : ℝ) + α + β) / ((n : ℝ) + α)) *
      (N ^ (-(α + 1)) * (Real.Gamma ((m : ℝ) + (α + 1) + 1) / (m.factorial : ℝ))) =
      (((n : ℝ) * ((n : ℝ) + α + β)) / N ^ 2) * G0 := by
    have hpow : N ^ (-(α + 1)) = N ^ (-(α - 1)) / N ^ 2 := by
      rw [← Real.rpow_natCast N 2, ← Real.rpow_sub hN]; congr 1; push_cast; ring
    have harg : (m : ℝ) + (α + 1) + 1 = (n : ℝ) + α + 1 := by simp only [n]; push_cast; ring
    have hfac : (n.factorial : ℝ) = (n : ℝ) * (m.factorial : ℝ) := by
      simp only [n, Nat.factorial_succ]; push_cast; ring
    have hna_ne : ((n : ℝ) + α) ≠ 0 := hna.ne'
    have hmf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hn_ne : (n : ℝ) ≠ 0 := by simp only [n]; positivity
    simp only [G0]
    rw [harg, hgam_step, hpow, hfac]
    field_simp [hna_ne, hN.ne', hmf_ne, hn_ne]
  have hN_sq : ((n : ℝ) * ((n : ℝ) + α + β)) / N ^ 2 = 1 - (α + β) ^ 2 / (4 * N ^ 2) := by
    have hN_val : N = (n : ℝ) + (α + β) / 2 := by simp only [N, hilbN]; ring
    have hN2_ne : N ^ 2 ≠ 0 := pow_ne_zero 2 hN.ne'
    field_simp [hN2_ne]
    rw [hN_val]; ring
  -- Step 3: Bessel recurrence J_{α-1}(Nθ) = (2α/(Nθ)) J_α(Nθ) - J_{α+1}(Nθ)
  have hrec : besselJ (α - 1) (N * θ) = (2 * α / (N * θ)) * besselJ α (N * θ) - besselJ (α + 1) (N * θ) := by
    linarith [besselJ_recurrence α (mul_pos hN h0)]
  -- Step 4: Pure ring assembly (with set-abstracted variables so it is instantaneous!)
  rw [hN1, hN2, hL, hrec]
  set R := Real.sqrt (θ / Real.sin θ)
  set J1 := besselJ α (N * θ)
  set J2 := besselJ (α + 1) (N * θ)
  set S1 := (Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ (β - 1) * jacobiP n α (β - 1) (Real.cos θ)
  set S2 := (Real.sin (θ / 2)) ^ (α + 1) * (Real.cos (θ / 2)) ^ β * jacobiP m (α + 1) β (Real.cos θ)
  set cot := Real.cos (θ / 2) / Real.sin (θ / 2)
  set A1 := N ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ))
  set A2 := N ^ (-(α + 1)) * (Real.Gamma ((m : ℝ) + (α + 1) + 1) / (m.factorial : ℝ))
  have h1 : α / ((n : ℝ) + α) * cot * (A1 * R * J1) =
      (2 * α / (N * θ)) * ((θ / 2) * cot) * G0 * R * J1 := by
    have : α / ((n : ℝ) + α) * A1 = (α / N) * G0 := hG1
    calc
      α / ((n : ℝ) + α) * cot * (A1 * R * J1)
        = (α / ((n : ℝ) + α) * A1) * cot * R * J1 := by ring
      _ = ((α / N) * G0) * cot * R * J1 := by rw [this]
      _ = (2 * α / (N * θ)) * ((θ / 2) * cot) * G0 * R * J1 := by field_simp [hN.ne', h0.ne']
  have h2 : ((n : ℝ) + α + β) / ((n : ℝ) + α) * (A2 * R * J2) =
      (1 - (α + β) ^ 2 / (4 * N ^ 2)) * G0 * R * J2 := by
    have : ((n : ℝ) + α + β) / ((n : ℝ) + α) * A2 = (1 - (α + β) ^ 2 / (4 * N ^ 2)) * G0 := by
      rw [hG2, hN_sq]
    calc
      ((n : ℝ) + α + β) / ((n : ℝ) + α) * (A2 * R * J2)
        = (((n : ℝ) + α + β) / ((n : ℝ) + α) * A2) * R * J2 := by ring
      _ = (1 - (α + β) ^ 2 / (4 * N ^ 2)) * G0 * R * J2 := by rw [this]
  change (α / ((n : ℝ) + α) * cot * S1 - ((n : ℝ) + α + β) / ((n : ℝ) + α) * S2) -
      G0 * R * (2 * α / (N * θ) * J1 - J2) =
    α / ((n : ℝ) + α) * cot * (S1 - A1 * R * J1) -
      ((n : ℝ) + α + β) / ((n : ℝ) + α) * (S2 - A2 * R * J2) +
      2 * α / (N * θ) * (θ / 2 * cot - 1) * G0 * R * J1 +
      (α + β) ^ 2 / (4 * N ^ 2) * G0 * R * J2
  linear_combination h1 - h2

/-- Uniform bound on `√(θ / sin θ)` on `(0, π - ε']`. -/
lemma sqrt_theta_div_sin_le {ε' θ : ℝ} (hε' : 0 < ε') (hε'_le : ε' ≤ Real.pi / 2)
    (hθ0 : 0 < θ) (hθhi : θ ≤ Real.pi - ε') :
    Real.sqrt (θ / Real.sin θ) ≤ Real.sqrt (Real.pi / (2 * Real.sin (ε' / 2))) := by
  have hθpi : θ < Real.pi := by linarith
  have hs0 : 0 < Real.sin (θ / 2) := sin_half_pos hθ0 hθpi
  have hc0 : 0 < Real.cos (θ / 2) := cos_half_pos hθ0 hθpi
  have hsin_eps_pos : 0 < Real.sin (ε' / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsinθ : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at h
  have hs_lb : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have h := Real.mul_le_sin (half_pos hθ0).le (by linarith : θ / 2 ≤ Real.pi / 2)
    linarith [show 2 / Real.pi * (θ / 2) = θ / Real.pi by ring]
  have hc_lb : Real.sin (ε' / 2) ≤ Real.cos (θ / 2) := by
    rw [show Real.sin (ε' / 2) = Real.cos (Real.pi / 2 - ε' / 2) by rw [Real.cos_pi_div_two_sub]]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hden_lb : (2 * Real.sin (ε' / 2) / Real.pi) * θ ≤ Real.sin θ := by
    rw [hsinθ]
    calc (2 * Real.sin (ε' / 2) / Real.pi) * θ = 2 * (θ / Real.pi) * Real.sin (ε' / 2) := by ring
      _ ≤ 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by gcongr
  have hdiv_le : θ / Real.sin θ ≤ Real.pi / (2 * Real.sin (ε' / 2)) := by
    rw [div_le_div_iff₀ (by rw [hsinθ]; positivity) (by positivity)]
    have h1 : (2 * Real.sin (ε' / 2) / Real.pi) * θ * Real.pi = θ * (2 * Real.sin (ε' / 2)) := by
      field_simp [Real.pi_ne_zero]
    have h2 := mul_le_mul_of_nonneg_right hden_lb Real.pi_pos.le
    nlinarith only [h1, h2]
  exact Real.sqrt_le_sqrt hdiv_le

lemma cot_half_le_pi_div {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    |Real.cos (θ / 2) / Real.sin (θ / 2)| ≤ Real.pi / θ := by
  have hs0 : 0 < Real.sin (θ / 2) := sin_half_pos hθ0 hθpi
  have hc0 : 0 < Real.cos (θ / 2) := cos_half_pos hθ0 hθpi
  have hs_lb : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have h := Real.mul_le_sin (half_pos hθ0).le (by linarith : θ / 2 ≤ Real.pi / 2)
    linarith [show 2 / Real.pi * (θ / 2) = θ / Real.pi by ring]
  rw [abs_div, abs_of_pos hc0, abs_of_pos hs0]
  calc Real.cos (θ / 2) / Real.sin (θ / 2)
      ≤ 1 / (θ / Real.pi) := div_le_div₀ zero_le_one (Real.cos_le_one _) (div_pos hθ0 Real.pi_pos) hs_lb
    _ = Real.pi / θ := by field_simp [hθ0.ne', Real.pi_ne_zero]

/-- Regime 1 (`c/n ≤ θ ≤ π - ε`) of downward α-shift step for Hilb's formula. -/
lemma hilb_step_down_large {α β c ε : ℝ} (h1 : HilbHolds α (β - 1)) (h2 : HilbHolds (α + 1) β)
    (hc : 0 < c) (hε : 0 < ε) :
    ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ), n₀ ≤ n →
      ∀ θ : ℝ, c / (n : ℝ) ≤ θ → θ ≤ Real.pi - ε →
        |(Real.sin (θ / 2)) ^ (α - 1) * (Real.cos (θ / 2)) ^ β * jacobiP n (α - 1) β (Real.cos θ) -
          (hilbN n (α - 1) β) ^ (-(α - 1)) * (Real.Gamma ((n : ℝ) + (α - 1) + 1) / (n.factorial : ℝ)) *
            Real.sqrt (θ / Real.sin θ) * besselJ (α - 1) (hilbN n (α - 1) β * θ)|
          ≤ C * Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  set ε' := min ε (Real.pi / 2)
  have hε' : 0 < ε' := lt_min hε (half_pos Real.pi_pos)
  have hε'_le_pi2 : ε' ≤ Real.pi / 2 := min_le_right _ _
  obtain ⟨n₁, C₁, hC₁, hH1⟩ := h1 c ε' hc hε'
  obtain ⟨n₂a, C₂a, hC₂a, hH2a⟩ := h2 (c / 2) ε' (half_pos hc) hε'
  obtain ⟨n_gam, C_gam, hC_gam, hgam_asymp⟩ := gamma_ratio_asymp (α - 1) β
  obtain ⟨CJ1_lg, hCJ1_lg, hJ1_lg⟩ := besselJ_large_bound α (half_pos hc)
  obtain ⟨CJ2_lg, hCJ2_lg, hJ2_lg⟩ := besselJ_large_bound (α + 1) (half_pos hc)
  have hsin_eps_pos : 0 < Real.sin (ε' / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set D1 := Real.sqrt (Real.pi / (2 * Real.sin (ε' / 2)))
  have hD1_pos : 0 < D1 := Real.sqrt_pos.mpr (by positivity)
  set s := (α + β) / 2
  set n₀ : ℕ := max (max n₁ (n₂a + 1)) (max (max n_gam 2) (Nat.ceil (2 * |α| + 2 * |β| + 2 * |s| + 4)))
  set G_bd := 1 + C_gam
  have hG_bd_pos : 0 < G_bd := by positivity
  set K_lg := (2 * Real.pi * |α| / c) * C₁ + 4 * (2 : ℝ) ^ (3 / 2 : ℝ) * C₂a +
    (Real.pi * |α| / 6) * G_bd * D1 * CJ1_lg * (2 : ℝ) ^ (3 / 2 : ℝ) +
    ((α + β) ^ 2 / (2 * c)) * G_bd * D1 * CJ2_lg * (2 : ℝ) ^ (3 / 2 : ℝ) + 1
  refine ⟨n₀, K_lg, by positivity, fun n hn θ hθlo hθhi => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2a : n₂a + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hngam : n_gam ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hn_big : 2 * |α| + 2 * |β| + 2 * |s| + 4 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn))
  set m := n - 1
  have hmn : m + 1 = n := Nat.sub_add_cancel (by omega)
  have hm_n2a : n₂a ≤ m := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_lo : (n : ℝ) / 2 ≤ (m : ℝ) := by
    have : (m : ℝ) = (n : ℝ) - 1 := by rw [← hmn]; push_cast; ring
    linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2]
  have hna_lo : (n : ℝ) / 2 ≤ (n : ℝ) + α := by linarith [neg_abs_le α, abs_nonneg β, abs_nonneg s]
  have hna_pos : 0 < (n : ℝ) + α := by linarith
  have hnab_hi : |(n : ℝ) + α + β| ≤ 2 * (n : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le α, le_abs_self α, neg_abs_le β, le_abs_self β, abs_nonneg s]
  set N := hilbN n (α - 1) β
  have hN_eq : N = (n : ℝ) + s := by simp only [N, s, hilbN]; ring
  have hN_lo : (n : ℝ) / 2 ≤ N := by linarith [neg_abs_le s, abs_nonneg α, abs_nonneg β]
  have hN_pos : 0 < N := by linarith
  obtain ⟨_, _, _, hgam_bd⟩ := hgam_asymp n hngam
  set G0 := N ^ (-(α - 1)) * (Real.Gamma ((n : ℝ) + (α - 1) + 1) / (n.factorial : ℝ))
  have hG0_le : |G0| ≤ G_bd := by
    have h1' : |G0 - 1| ≤ C_gam :=
      le_trans hgam_bd (div_le_self hC_gam.le (by exact_mod_cast (by omega : 1 ≤ n)))
    have h2' := abs_sub_abs_le_abs_sub G0 1
    rw [abs_one] at h2'; simp only [G_bd]; linarith
  have hcoef_A : |α / ((n : ℝ) + α)| ≤ 2 * |α| / (n : ℝ) := by
    rw [abs_div, abs_of_pos hna_pos, div_le_div_iff₀ hna_pos hn_pos]; nlinarith only [hna_lo, abs_nonneg α]
  have hcoef_B : |((n : ℝ) + α + β) / ((n : ℝ) + α)| ≤ 4 := by
    rw [abs_div, abs_of_pos hna_pos, div_le_iff₀ hna_pos]; linarith
  have hN_m32 : N ^ (-(3 / 2 : ℝ)) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have h1' := Real.rpow_le_rpow_of_nonpos (half_pos hn_pos) hN_lo (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    have h2' : ((n : ℝ) / 2) ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.div_rpow hn_pos.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
    rwa [h2'] at h1'
  have hm_m32 : (m : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have h1' := Real.rpow_le_rpow_of_nonpos (half_pos hn_pos) hm_lo (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    have h2' : ((n : ℝ) / 2) ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.div_rpow hn_pos.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
    rwa [h2'] at h1'
  have hθ0 : 0 < θ := lt_of_lt_of_le (div_pos hc hn_pos) hθlo
  have hθhi' : θ ≤ Real.pi - ε' := le_trans hθhi (by linarith [min_le_left ε (Real.pi / 2)])
  have hθpi : θ < Real.pi := by linarith
  have hdecomp := hilb_shift_decomp m (α := α) (β := β) hθ0 hθpi (by rwa [hmn]) (by rwa [hmn])
  dsimp only at hdecomp; rw [hmn] at hdecomp; rw [hdecomp]
  have h1 := (hH1 n hn1).1 θ hθlo hθhi'
  have hθlo_m : (c / 2) / (m : ℝ) ≤ θ := by
    have hcm : (c / 2) / (m : ℝ) ≤ c / (n : ℝ) := by
      rw [div_le_div_iff₀ hm_pos hn_pos]; nlinarith only [hm_lo, hc]
    exact le_trans hcm hθlo
  have h2 := (hH2a m hm_n2a).1 θ hθlo_m hθhi'
  have hnt_ge : c ≤ (n : ℝ) * θ := by linarith [(div_le_iff₀ hn_pos).mp hθlo]
  have hNθ_ge : c / 2 ≤ N * θ := by nlinarith only [hnt_ge, hN_lo, hθ0]
  have hJ1 := hJ1_lg (N * θ) hNθ_ge
  have hJ2 := hJ2_lg (N * θ) hNθ_ge
  have hR := sqrt_theta_div_sin_le hε' hε'_le_pi2 hθ0 hθhi'
  have hcot_err := half_cot_sub_one_le hθ0 hθpi
  have hcot_le := cot_half_le_pi_div hθ0 hθpi
  have hpow_C : (θ / N) * (N * θ) ^ (-(1 / 2 : ℝ)) = Real.sqrt θ * N ^ (-(3 / 2 : ℝ)) := by
    rw [Real.mul_rpow hN_pos.le hθ0.le, Real.sqrt_eq_rpow]
    have h1' : θ * θ ^ (-(1 / 2 : ℝ)) = θ ^ (1 / 2 : ℝ) := by
      calc θ * θ ^ (-(1 / 2 : ℝ)) = θ ^ (1 : ℝ) * θ ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = θ ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hθ0]; norm_num
    have h2' : N ^ (-(1 / 2 : ℝ)) / N = N ^ (-(3 / 2 : ℝ)) := by
      calc N ^ (-(1 / 2 : ℝ)) / N = N ^ (-(1 / 2 : ℝ)) / N ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = N ^ (-(3 / 2 : ℝ)) := by rw [← Real.rpow_sub hN_pos]; norm_num
    calc (θ / N) * (N ^ (-(1 / 2 : ℝ)) * θ ^ (-(1 / 2 : ℝ)))
        = (θ * θ ^ (-(1 / 2 : ℝ))) * (N ^ (-(1 / 2 : ℝ)) / N) := by ring
      _ = θ ^ (1 / 2 : ℝ) * N ^ (-(3 / 2 : ℝ)) := by rw [h1', h2']
  have hA : |α / ((n : ℝ) + α) * (Real.cos (θ / 2) / Real.sin (θ / 2)) *
      ((Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ (β - 1) * jacobiP n α (β - 1) (Real.cos θ) -
        hilbN n α (β - 1) ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
          Real.sqrt (θ / Real.sin θ) * besselJ α (hilbN n α (β - 1) * θ))| ≤
      (2 * Real.pi * |α| / c) * C₁ * Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [abs_mul, abs_mul]
    have hinv : 1 / ((n : ℝ) * θ) ≤ 1 / c := one_div_le_one_div_of_le hc hnt_ge
    calc
      |α / ((n : ℝ) + α)| * |Real.cos (θ / 2) / Real.sin (θ / 2)| *
          |(Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ (β - 1) * jacobiP n α (β - 1) (Real.cos θ) -
            hilbN n α (β - 1) ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
              Real.sqrt (θ / Real.sin θ) * besselJ α (hilbN n α (β - 1) * θ)|
        ≤ (2 * |α| / (n : ℝ)) * (Real.pi / θ) * (C₁ * Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by gcongr
      _ = (2 * Real.pi * |α| * (1 / ((n : ℝ) * θ))) * (C₁ * Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
      _ ≤ (2 * Real.pi * |α| * (1 / c)) * (C₁ * Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by gcongr
      _ = (2 * Real.pi * |α| / c) * C₁ * Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
  have hB : |((n : ℝ) + α + β) / ((n : ℝ) + α) *
      ((Real.sin (θ / 2)) ^ (α + 1) * (Real.cos (θ / 2)) ^ β * jacobiP m (α + 1) β (Real.cos θ) -
        hilbN m (α + 1) β ^ (-(α + 1)) * (Real.Gamma ((m : ℝ) + (α + 1) + 1) / (m.factorial : ℝ)) *
          Real.sqrt (θ / Real.sin θ) * besselJ (α + 1) (hilbN m (α + 1) β * θ))| ≤
      4 * (2 : ℝ) ^ (3 / 2 : ℝ) * C₂a * Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [abs_mul]
    calc
      |((n : ℝ) + α + β) / ((n : ℝ) + α)| *
          |(Real.sin (θ / 2)) ^ (α + 1) * (Real.cos (θ / 2)) ^ β * jacobiP m (α + 1) β (Real.cos θ) -
            hilbN m (α + 1) β ^ (-(α + 1)) * (Real.Gamma ((m : ℝ) + (α + 1) + 1) / (m.factorial : ℝ)) *
              Real.sqrt (θ / Real.sin θ) * besselJ (α + 1) (hilbN m (α + 1) β * θ)|
        ≤ 4 * (C₂a * Real.sqrt θ * (m : ℝ) ^ (-(3 / 2 : ℝ))) := by gcongr
      _ ≤ 4 * (C₂a * Real.sqrt θ * ((2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)))) := by gcongr
      _ = 4 * (2 : ℝ) ^ (3 / 2 : ℝ) * C₂a * Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
  have hC : |2 * α / (N * θ) * (θ / 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) - 1) *
      G0 * Real.sqrt (θ / Real.sin θ) * besselJ α (N * θ)| ≤
      (Real.pi * |α| / 6) * G_bd * D1 * CJ1_lg * (2 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos two_pos,
      abs_of_pos (mul_pos hN_pos hθ0), abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      2 * |α| / (N * θ) * |θ / 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) - 1| *
          |G0| * Real.sqrt (θ / Real.sin θ) * |besselJ α (N * θ)|
        ≤ 2 * |α| / (N * θ) * ((Real.pi / 12) * θ ^ 2) * G_bd * D1 * (CJ1_lg * (N * θ) ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = (Real.pi * |α| / 6) * G_bd * D1 * CJ1_lg * ((θ / N) * (N * θ) ^ (-(1 / 2 : ℝ))) := by
            field_simp [hN_pos.ne', hθ0.ne']; ring
      _ = (Real.pi * |α| / 6) * G_bd * D1 * CJ1_lg * (Real.sqrt θ * N ^ (-(3 / 2 : ℝ))) := by rw [hpow_C]
      _ ≤ (Real.pi * |α| / 6) * G_bd * D1 * CJ1_lg * (Real.sqrt θ * ((2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)))) := by gcongr
      _ = (Real.pi * |α| / 6) * G_bd * D1 * CJ1_lg * (2 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
  have hD : |(α + β) ^ 2 / (4 * N ^ 2) * G0 * Real.sqrt (θ / Real.sin θ) * besselJ (α + 1) (N * θ)| ≤
      ((α + β) ^ 2 / (2 * c)) * G_bd * D1 * CJ2_lg * (2 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (α + β) ^ 2 / (4 * N ^ 2)),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hpow_D : (1 / N ^ 2) * (N * θ) ^ (-(1 / 2 : ℝ)) ≤ (2 / c) * (Real.sqrt θ * N ^ (-(3 / 2 : ℝ))) := by
      have h1' : (1 / N ^ 2) * (N * θ) ^ (-(1 / 2 : ℝ)) = (1 / (N * θ)) * (Real.sqrt θ * N ^ (-(3 / 2 : ℝ))) := by
        rw [← hpow_C]; field_simp [hN_pos.ne', hθ0.ne']
      have h2' : 1 / (N * θ) ≤ 2 / c := by
        rw [div_le_div_iff₀ (mul_pos hN_pos hθ0) hc]; linarith
      rw [h1']
      exact mul_le_mul_of_nonneg_right h2' (by positivity)
    calc
      (α + β) ^ 2 / (4 * N ^ 2) * |G0| * Real.sqrt (θ / Real.sin θ) * |besselJ (α + 1) (N * θ)|
        ≤ (α + β) ^ 2 / (4 * N ^ 2) * G_bd * D1 * (CJ2_lg * (N * θ) ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = ((α + β) ^ 2 / 4) * G_bd * D1 * CJ2_lg * ((1 / N ^ 2) * (N * θ) ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ ((α + β) ^ 2 / 4) * G_bd * D1 * CJ2_lg * ((2 / c) * (Real.sqrt θ * N ^ (-(3 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hpow_D (by positivity)
      _ ≤ ((α + β) ^ 2 / 4) * G_bd * D1 * CJ2_lg * ((2 / c) * (Real.sqrt θ * ((2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))))) := by
            gcongr
      _ = ((α + β) ^ 2 / (2 * c)) * G_bd * D1 * CJ2_lg * (2 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
  set tA := α / ((n : ℝ) + α) * (Real.cos (θ / 2) / Real.sin (θ / 2)) *
    ((Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ (β - 1) * jacobiP n α (β - 1) (Real.cos θ) -
      hilbN n α (β - 1) ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
        Real.sqrt (θ / Real.sin θ) * besselJ α (hilbN n α (β - 1) * θ))
  set tB := ((n : ℝ) + α + β) / ((n : ℝ) + α) *
    ((Real.sin (θ / 2)) ^ (α + 1) * (Real.cos (θ / 2)) ^ β * jacobiP m (α + 1) β (Real.cos θ) -
      hilbN m (α + 1) β ^ (-(α + 1)) * (Real.Gamma ((m : ℝ) + (α + 1) + 1) / (m.factorial : ℝ)) *
        Real.sqrt (θ / Real.sin θ) * besselJ (α + 1) (hilbN m (α + 1) β * θ))
  set tC := 2 * α / (N * θ) * (θ / 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) - 1) *
    G0 * Real.sqrt (θ / Real.sin θ) * besselJ α (N * θ)
  set tD := (α + β) ^ 2 / (4 * N ^ 2) * G0 * Real.sqrt (θ / Real.sin θ) * besselJ (α + 1) (N * θ)
  have htri : |tA - tB + tC + tD| ≤ |tA| + |tB| + |tC| + |tD| := by
    calc |tA - tB + tC + tD| ≤ |tA - tB + tC| + |tD| := abs_add_le _ _
      _ ≤ |tA - tB| + |tC| + |tD| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |tA| + |tB| + |tC| + |tD| := add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
  have h1_nn : 0 ≤ Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
  simp only [K_lg]
  linarith [htri, hA, hB, hC, hD, h1_nn]

/-- Regime 2 (`0 < θ ≤ c/n`) of downward α-shift step for Hilb's formula. -/
lemma hilb_step_down_small {α β c ε : ℝ} (h1 : HilbHolds α (β - 1)) (h2 : HilbHolds (α + 1) β)
    (hc : 0 < c) (hε : 0 < ε) :
    ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ), n₀ ≤ n →
      ∀ θ : ℝ, 0 < θ → θ ≤ c / (n : ℝ) →
        |(Real.sin (θ / 2)) ^ (α - 1) * (Real.cos (θ / 2)) ^ β * jacobiP n (α - 1) β (Real.cos θ) -
          (hilbN n (α - 1) β) ^ (-(α - 1)) * (Real.Gamma ((n : ℝ) + (α - 1) + 1) / (n.factorial : ℝ)) *
            Real.sqrt (θ / Real.sin θ) * besselJ (α - 1) (hilbN n (α - 1) β * θ)|
          ≤ C * θ ^ ((α - 1) + 2) * (n : ℝ) ^ (α - 1) := by
  set ε' := min ε (Real.pi / 2)
  have hε' : 0 < ε' := lt_min hε (half_pos Real.pi_pos)
  have hε'_le_pi2 : ε' ≤ Real.pi / 2 := min_le_right _ _
  have hpi_sub_pos : 0 < Real.pi - ε' := by linarith [Real.pi_pos]
  obtain ⟨n₁, C₁, hC₁, hH1⟩ := h1 c ε' hc hε'
  obtain ⟨n₂b, C₂b, hC₂b, hH2b⟩ := h2 (2 * c) ε' (by positivity) hε'
  obtain ⟨n_gam, C_gam, hC_gam, hgam_asymp⟩ := gamma_ratio_asymp (α - 1) β
  obtain ⟨CJ1_sm, hCJ1_sm, hJ1_sm⟩ := besselJ_small_bound α (show 0 < 2 * c by positivity)
  obtain ⟨CJ2_sm, hCJ2_sm, hJ2_sm⟩ := besselJ_small_bound (α + 1) (show 0 < 2 * c by positivity)
  have hsin_eps_pos : 0 < Real.sin (ε' / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set D1 := Real.sqrt (Real.pi / (2 * Real.sin (ε' / 2)))
  have hD1_pos : 0 < D1 := Real.sqrt_pos.mpr (by positivity)
  set s := (α + β) / 2
  set n₀ : ℕ := max (max n₁ (n₂b + 1))
    (max (max n_gam 2) (max (Nat.ceil (2 * |α| + 2 * |β| + 2 * |s| + 4)) (Nat.ceil (c / (Real.pi - ε') + 1))))
  set G_bd := 1 + C_gam
  have hG_bd_pos : 0 < G_bd := by positivity
  set P_a1 := max ((2 : ℝ) ^ (α + 1)) ((2 : ℝ) ^ (-(α + 1)))
  set P_am1 := max ((2 : ℝ) ^ (α - 1)) ((2 : ℝ) ^ (-(α - 1)))
  have hPa1_pos : 0 < P_a1 := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) (le_max_left _ _)
  have hPam1_pos : 0 < P_am1 := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) (le_max_left _ _)
  set K_sm := 2 * Real.pi * |α| * C₁ + 4 * P_a1 * c ^ 2 * C₂b +
    (Real.pi * |α| / 6) * G_bd * D1 * CJ1_sm * P_am1 +
    ((α + β) ^ 2 / 4) * G_bd * D1 * CJ2_sm * P_am1 + 1
  refine ⟨n₀, K_sm, by positivity, fun n hn θ hθ0 hθhi => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2b : n₂b + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hngam : n_gam ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hn_big : 2 * |α| + 2 * |β| + 2 * |s| + 4 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr
      (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn))
  have hn_c : c / (Real.pi - ε') + 1 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr
      (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn))
  set m := n - 1
  have hmn : m + 1 = n := Nat.sub_add_cancel (by omega)
  have hm_n2b : n₂b ≤ m := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_lo : (n : ℝ) / 2 ≤ (m : ℝ) := by
    have : (m : ℝ) = (n : ℝ) - 1 := by rw [← hmn]; push_cast; ring
    linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2]
  have hm_hi : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
  have hna_lo : (n : ℝ) / 2 ≤ (n : ℝ) + α := by linarith [neg_abs_le α, abs_nonneg β, abs_nonneg s]
  have hna_pos : 0 < (n : ℝ) + α := by linarith
  have hnab_hi : |(n : ℝ) + α + β| ≤ 2 * (n : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le α, le_abs_self α, neg_abs_le β, le_abs_self β, abs_nonneg s]
  set N := hilbN n (α - 1) β
  have hN_eq : N = (n : ℝ) + s := by simp only [N, s, hilbN]; ring
  have hN_lo : (n : ℝ) / 2 ≤ N := by linarith [neg_abs_le s, abs_nonneg α, abs_nonneg β]
  have hN_hi : N ≤ 2 * (n : ℝ) := by linarith [le_abs_self s, abs_nonneg α, abs_nonneg β]
  have hN_pos : 0 < N := by linarith
  have hcn_le : c / (n : ℝ) ≤ Real.pi - ε' := by
    rw [div_le_iff₀ hn_pos]
    have h1' : c / (Real.pi - ε') ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ hpi_sub_pos] at h1'; linarith
  obtain ⟨_, _, _, hgam_bd⟩ := hgam_asymp n hngam
  set G0 := N ^ (-(α - 1)) * (Real.Gamma ((n : ℝ) + (α - 1) + 1) / (n.factorial : ℝ))
  have hG0_le : |G0| ≤ G_bd := by
    have h1' : |G0 - 1| ≤ C_gam :=
      le_trans hgam_bd (div_le_self hC_gam.le (by exact_mod_cast (by omega : 1 ≤ n)))
    have h2' := abs_sub_abs_le_abs_sub G0 1
    rw [abs_one] at h2'; simp only [G_bd]; linarith
  have hcoef_A : |α / ((n : ℝ) + α)| ≤ 2 * |α| / (n : ℝ) := by
    rw [abs_div, abs_of_pos hna_pos, div_le_div_iff₀ hna_pos hn_pos]; nlinarith only [hna_lo, abs_nonneg α]
  have hcoef_B : |((n : ℝ) + α + β) / ((n : ℝ) + α)| ≤ 4 := by
    rw [abs_div, abs_of_pos hna_pos, div_le_iff₀ hna_pos]; linarith
  have hm_pow_a1 : (m : ℝ) ^ (α + 1) ≤ P_a1 * (n : ℝ) ^ (α + 1) := by
    by_cases hsign : 0 ≤ α + 1
    · have h1' := Real.rpow_le_rpow hm_pos.le hm_hi hsign
      have hP1 : 1 ≤ P_a1 := le_trans (Real.one_le_rpow (by norm_num) hsign) (le_max_left _ _)
      calc (m : ℝ) ^ (α + 1) ≤ 1 * (n : ℝ) ^ (α + 1) := by linarith
        _ ≤ P_a1 * (n : ℝ) ^ (α + 1) := mul_le_mul_of_nonneg_right hP1 (Real.rpow_nonneg hn_pos.le _)
    · have h1' := Real.rpow_le_rpow_of_nonpos (half_pos hn_pos) hm_lo (le_of_not_ge hsign)
      have h2' : ((n : ℝ) / 2) ^ (α + 1) = (2 : ℝ) ^ (-(α + 1)) * (n : ℝ) ^ (α + 1) := by
        rw [Real.div_rpow hn_pos.le two_pos.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le, mul_comm]
      rw [h2'] at h1'
      exact le_trans h1' (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _))
  have hN_pow_am1 : N ^ (α - 1) ≤ P_am1 * (n : ℝ) ^ (α - 1) := by
    by_cases hsign : 0 ≤ α - 1
    · have h1' := Real.rpow_le_rpow hN_pos.le hN_hi hsign
      rw [Real.mul_rpow two_pos.le hn_pos.le] at h1'
      exact le_trans h1' (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _))
    · have h1' := Real.rpow_le_rpow_of_nonpos (half_pos hn_pos) hN_lo (le_of_not_ge hsign)
      have h2' : ((n : ℝ) / 2) ^ (α - 1) = (2 : ℝ) ^ (-(α - 1)) * (n : ℝ) ^ (α - 1) := by
        rw [Real.div_rpow hn_pos.le two_pos.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le, mul_comm]
      rw [h2'] at h1'
      exact le_trans h1' (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _))
  have hθhi' : θ ≤ Real.pi - ε' := le_trans hθhi hcn_le
  have hθpi : θ < Real.pi := by linarith
  have hdecomp := hilb_shift_decomp m (α := α) (β := β) hθ0 hθpi (by rwa [hmn]) (by rwa [hmn])
  dsimp only at hdecomp; rw [hmn] at hdecomp; rw [hdecomp]
  have h1 := (hH1 n hn1).2 θ hθ0 hθhi
  have hθhi_m : θ ≤ (2 * c) / (m : ℝ) := by
    have hcm : c / (n : ℝ) ≤ (2 * c) / (m : ℝ) := by
      rw [div_le_div_iff₀ hn_pos hm_pos]; nlinarith only [hm_hi, hc]
    exact le_trans hθhi hcm
  have h2 := (hH2b m hm_n2b).2 θ hθ0 hθhi_m
  have hnt_le : (n : ℝ) * θ ≤ c := by linarith [(le_div_iff₀ hn_pos).mp hθhi]
  have hNθ_le : N * θ ≤ 2 * c := by nlinarith only [hN_hi, hnt_le, hθ0]
  have hJ1 := hJ1_sm (N * θ) (mul_pos hN_pos hθ0) hNθ_le
  have hJ2 := hJ2_sm (N * θ) (mul_pos hN_pos hθ0) hNθ_le
  have hR := sqrt_theta_div_sin_le hε' hε'_le_pi2 hθ0 hθhi'
  have hcot_err := half_cot_sub_one_le hθ0 hθpi
  have hcot_le := cot_half_le_pi_div hθ0 hθpi
  have hA : |α / ((n : ℝ) + α) * (Real.cos (θ / 2) / Real.sin (θ / 2)) *
      ((Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ (β - 1) * jacobiP n α (β - 1) (Real.cos θ) -
        hilbN n α (β - 1) ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
          Real.sqrt (θ / Real.sin θ) * besselJ α (hilbN n α (β - 1) * θ))| ≤
      2 * Real.pi * |α| * C₁ * θ ^ (α + 1) * (n : ℝ) ^ (α - 1) := by
    rw [abs_mul, abs_mul]
    have hpow_θ : θ ^ (α + 2) / θ = θ ^ (α + 1) := by
      calc θ ^ (α + 2) / θ = θ ^ (α + 2) / θ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = θ ^ (α + 1) := by rw [← Real.rpow_sub hθ0]; congr 1; ring
    have hpow_n : (n : ℝ) ^ α / (n : ℝ) = (n : ℝ) ^ (α - 1) := by
      calc (n : ℝ) ^ α / (n : ℝ) = (n : ℝ) ^ α / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (α - 1) := by rw [← Real.rpow_sub hn_pos]
    calc
      |α / ((n : ℝ) + α)| * |Real.cos (θ / 2) / Real.sin (θ / 2)| *
          |(Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ (β - 1) * jacobiP n α (β - 1) (Real.cos θ) -
            hilbN n α (β - 1) ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
              Real.sqrt (θ / Real.sin θ) * besselJ α (hilbN n α (β - 1) * θ)|
        ≤ (2 * |α| / (n : ℝ)) * (Real.pi / θ) * (C₁ * θ ^ (α + 2) * (n : ℝ) ^ α) := by gcongr
      _ = 2 * Real.pi * |α| * C₁ * (θ ^ (α + 2) / θ) * ((n : ℝ) ^ α / (n : ℝ)) := by ring
      _ = 2 * Real.pi * |α| * C₁ * θ ^ (α + 1) * (n : ℝ) ^ (α - 1) := by rw [hpow_θ, hpow_n]
  have hB : |((n : ℝ) + α + β) / ((n : ℝ) + α) *
      ((Real.sin (θ / 2)) ^ (α + 1) * (Real.cos (θ / 2)) ^ β * jacobiP m (α + 1) β (Real.cos θ) -
        hilbN m (α + 1) β ^ (-(α + 1)) * (Real.Gamma ((m : ℝ) + (α + 1) + 1) / (m.factorial : ℝ)) *
          Real.sqrt (θ / Real.sin θ) * besselJ (α + 1) (hilbN m (α + 1) β * θ))| ≤
      4 * P_a1 * c ^ 2 * C₂b * θ ^ (α + 1) * (n : ℝ) ^ (α - 1) := by
    rw [abs_mul]
    have hpow_B : θ ^ (α + 1 + 2) * (n : ℝ) ^ (α + 1) = ((n : ℝ) * θ) ^ 2 * (θ ^ (α + 1) * (n : ℝ) ^ (α - 1)) := by
      have hθp : θ ^ (α + 1 + 2) = θ ^ 2 * θ ^ (α + 1) := by
        rw [← Real.rpow_natCast θ 2, ← Real.rpow_add hθ0]; congr 1; push_cast; ring
      have hnp : (n : ℝ) ^ (α + 1) = (n : ℝ) ^ 2 * (n : ℝ) ^ (α - 1) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; congr 1; push_cast; ring
      rw [hθp, hnp]; ring
    have hnt2 : ((n : ℝ) * θ) ^ 2 ≤ c ^ 2 := by nlinarith only [hnt_le, mul_pos hn_pos hθ0]
    have hfac_nn : 0 ≤ θ ^ (α + 1) * (n : ℝ) ^ (α - 1) :=
      mul_nonneg (Real.rpow_nonneg hθ0.le _) (Real.rpow_nonneg hn_pos.le _)
    calc
      |((n : ℝ) + α + β) / ((n : ℝ) + α)| *
          |(Real.sin (θ / 2)) ^ (α + 1) * (Real.cos (θ / 2)) ^ β * jacobiP m (α + 1) β (Real.cos θ) -
            hilbN m (α + 1) β ^ (-(α + 1)) * (Real.Gamma ((m : ℝ) + (α + 1) + 1) / (m.factorial : ℝ)) *
              Real.sqrt (θ / Real.sin θ) * besselJ (α + 1) (hilbN m (α + 1) β * θ)|
        ≤ 4 * (C₂b * θ ^ (α + 1 + 2) * (m : ℝ) ^ (α + 1)) := by gcongr
      _ ≤ 4 * (C₂b * θ ^ (α + 1 + 2) * (P_a1 * (n : ℝ) ^ (α + 1))) := by gcongr
      _ = 4 * P_a1 * C₂b * (θ ^ (α + 1 + 2) * (n : ℝ) ^ (α + 1)) := by ring
      _ = 4 * P_a1 * C₂b * (((n : ℝ) * θ) ^ 2 * (θ ^ (α + 1) * (n : ℝ) ^ (α - 1))) := by rw [hpow_B]
      _ ≤ 4 * P_a1 * C₂b * (c ^ 2 * (θ ^ (α + 1) * (n : ℝ) ^ (α - 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnt2 hfac_nn) (by positivity)
      _ = 4 * P_a1 * c ^ 2 * C₂b * θ ^ (α + 1) * (n : ℝ) ^ (α - 1) := by ring
  have hC : |2 * α / (N * θ) * (θ / 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) - 1) *
      G0 * Real.sqrt (θ / Real.sin θ) * besselJ α (N * θ)| ≤
      (Real.pi * |α| / 6) * G_bd * D1 * CJ1_sm * P_am1 * θ ^ (α + 1) * (n : ℝ) ^ (α - 1) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos two_pos,
      abs_of_pos (mul_pos hN_pos hθ0), abs_of_nonneg (Real.sqrt_nonneg _)]
    have hpow_C : (θ / N) * (N * θ) ^ α = θ ^ (α + 1) * N ^ (α - 1) := by
      rw [Real.mul_rpow hN_pos.le hθ0.le]
      have h1' : θ * θ ^ α = θ ^ (α + 1) := by rw [mul_comm, ← Real.rpow_add_one hθ0.ne']
      have h2' : N ^ α / N = N ^ (α - 1) := by
        calc N ^ α / N = N ^ α / N ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = N ^ (α - 1) := by rw [← Real.rpow_sub hN_pos]
      calc (θ / N) * (N ^ α * θ ^ α) = (θ * θ ^ α) * (N ^ α / N) := by ring
        _ = θ ^ (α + 1) * N ^ (α - 1) := by rw [h1', h2']
    calc
      2 * |α| / (N * θ) * |θ / 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) - 1| *
          |G0| * Real.sqrt (θ / Real.sin θ) * |besselJ α (N * θ)|
        ≤ 2 * |α| / (N * θ) * ((Real.pi / 12) * θ ^ 2) * G_bd * D1 * (CJ1_sm * (N * θ) ^ α) := by gcongr
      _ = (Real.pi * |α| / 6) * G_bd * D1 * CJ1_sm * ((θ / N) * (N * θ) ^ α) := by
            field_simp [hN_pos.ne', hθ0.ne']; ring
      _ = (Real.pi * |α| / 6) * G_bd * D1 * CJ1_sm * (θ ^ (α + 1) * N ^ (α - 1)) := by rw [hpow_C]
      _ ≤ (Real.pi * |α| / 6) * G_bd * D1 * CJ1_sm * (θ ^ (α + 1) * (P_am1 * (n : ℝ) ^ (α - 1))) := by gcongr
      _ = (Real.pi * |α| / 6) * G_bd * D1 * CJ1_sm * P_am1 * θ ^ (α + 1) * (n : ℝ) ^ (α - 1) := by ring
  have hD : |(α + β) ^ 2 / (4 * N ^ 2) * G0 * Real.sqrt (θ / Real.sin θ) * besselJ (α + 1) (N * θ)| ≤
      ((α + β) ^ 2 / 4) * G_bd * D1 * CJ2_sm * P_am1 * θ ^ (α + 1) * (n : ℝ) ^ (α - 1) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (α + β) ^ 2 / (4 * N ^ 2)),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hpow_D : (1 / N ^ 2) * (N * θ) ^ (α + 1) = θ ^ (α + 1) * N ^ (α - 1) := by
      rw [Real.mul_rpow hN_pos.le hθ0.le]
      have h1' : N ^ (α + 1) / N ^ 2 = N ^ (α - 1) := by
        rw [← Real.rpow_natCast N 2, ← Real.rpow_sub hN_pos]; congr 1; push_cast; ring
      calc (1 / N ^ 2) * (N ^ (α + 1) * θ ^ (α + 1)) = θ ^ (α + 1) * (N ^ (α + 1) / N ^ 2) := by ring
        _ = θ ^ (α + 1) * N ^ (α - 1) := by rw [h1']
    calc
      (α + β) ^ 2 / (4 * N ^ 2) * |G0| * Real.sqrt (θ / Real.sin θ) * |besselJ (α + 1) (N * θ)|
        ≤ (α + β) ^ 2 / (4 * N ^ 2) * G_bd * D1 * (CJ2_sm * (N * θ) ^ (α + 1)) := by gcongr
      _ = ((α + β) ^ 2 / 4) * G_bd * D1 * CJ2_sm * ((1 / N ^ 2) * (N * θ) ^ (α + 1)) := by ring
      _ = ((α + β) ^ 2 / 4) * G_bd * D1 * CJ2_sm * (θ ^ (α + 1) * N ^ (α - 1)) := by rw [hpow_D]
      _ ≤ ((α + β) ^ 2 / 4) * G_bd * D1 * CJ2_sm * (θ ^ (α + 1) * (P_am1 * (n : ℝ) ^ (α - 1))) := by gcongr
      _ = ((α + β) ^ 2 / 4) * G_bd * D1 * CJ2_sm * P_am1 * θ ^ (α + 1) * (n : ℝ) ^ (α - 1) := by ring
  set tA := α / ((n : ℝ) + α) * (Real.cos (θ / 2) / Real.sin (θ / 2)) *
    ((Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ (β - 1) * jacobiP n α (β - 1) (Real.cos θ) -
      hilbN n α (β - 1) ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
        Real.sqrt (θ / Real.sin θ) * besselJ α (hilbN n α (β - 1) * θ))
  set tB := ((n : ℝ) + α + β) / ((n : ℝ) + α) *
    ((Real.sin (θ / 2)) ^ (α + 1) * (Real.cos (θ / 2)) ^ β * jacobiP m (α + 1) β (Real.cos θ) -
      hilbN m (α + 1) β ^ (-(α + 1)) * (Real.Gamma ((m : ℝ) + (α + 1) + 1) / (m.factorial : ℝ)) *
        Real.sqrt (θ / Real.sin θ) * besselJ (α + 1) (hilbN m (α + 1) β * θ))
  set tC := 2 * α / (N * θ) * (θ / 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) - 1) *
    G0 * Real.sqrt (θ / Real.sin θ) * besselJ α (N * θ)
  set tD := (α + β) ^ 2 / (4 * N ^ 2) * G0 * Real.sqrt (θ / Real.sin θ) * besselJ (α + 1) (N * θ)
  have htri : |tA - tB + tC + tD| ≤ |tA| + |tB| + |tC| + |tD| := by
    calc |tA - tB + tC + tD| ≤ |tA - tB + tC| + |tD| := abs_add_le _ _
      _ ≤ |tA - tB| + |tC| + |tD| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |tA| + |tB| + |tC| + |tD| := add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
  have htarget_exp : α - 1 + 2 = α + 1 := by ring
  have h1_nn : 0 ≤ θ ^ (α + 1) * (n : ℝ) ^ (α - 1) := by positivity
  rw [htarget_exp]
  simp only [K_sm]
  linarith [htri, hA, hB, hC, hD, h1_nn]

/-- Downward α-shift step: Hilb for `(α, β - 1)` and `(α + 1, β)` implies Hilb for `(α - 1, β)`. -/
lemma hilb_step_down {α β : ℝ} (h1 : HilbHolds α (β - 1)) (h2 : HilbHolds (α + 1) β) :
    HilbHolds (α - 1) β := by
  intro c ε hc hε
  obtain ⟨n₁, C₁, hC₁, hlg⟩ := hilb_step_down_large h1 h2 hc hε
  obtain ⟨n₂, C₂, hC₂, hsm⟩ := hilb_step_down_small h1 h2 hc hε
  refine ⟨max n₁ n₂, max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun n hn => ⟨?_, ?_⟩⟩
  · intro θ hθlo hθhi
    have h := hlg n (le_trans (le_max_left _ _) hn) θ hθlo hθhi
    have hC : C₁ ≤ max C₁ C₂ := le_max_left _ _
    have hn_nn : 0 ≤ Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
    calc _ ≤ C₁ * (Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by linarith
      _ ≤ max C₁ C₂ * (Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_right hC hn_nn
      _ = max C₁ C₂ * Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
  · intro θ hθ0 hθhi
    have h := hsm n (le_trans (le_max_right _ _) hn) θ hθ0 hθhi
    have hC : C₂ ≤ max C₁ C₂ := le_max_right _ _
    have hn_nn : 0 ≤ θ ^ ((α - 1) + 2) * (n : ℝ) ^ (α - 1) :=
      mul_nonneg (Real.rpow_nonneg hθ0.le _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    calc _ ≤ C₂ * (θ ^ ((α - 1) + 2) * (n : ℝ) ^ (α - 1)) := by linarith
      _ ≤ max C₁ C₂ * (θ ^ ((α - 1) + 2) * (n : ℝ) ^ (α - 1)) := mul_le_mul_of_nonneg_right hC hn_nn
      _ = max C₁ C₂ * θ ^ ((α - 1) + 2) * (n : ℝ) ^ (α - 1) := by ring

/-- Hilb's formula (Szego Theorem 8.21.12) holds verbatim for ALL real parameters α, β ∈ ℝ! -/
lemma hilb_all (α β c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ), n₀ ≤ n →
      (∀ θ : ℝ, c / (n : ℝ) ≤ θ → θ ≤ Real.pi - ε →
        |(Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ β * jacobiP n α β (Real.cos θ) -
          (hilbN n α β) ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
            Real.sqrt (θ / Real.sin θ) * besselJ α (hilbN n α β * θ)|
          ≤ C * Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      (∀ θ : ℝ, 0 < θ → θ ≤ c / (n : ℝ) →
        |(Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ β * jacobiP n α β (Real.cos θ) -
          (hilbN n α β) ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
            Real.sqrt (θ / Real.sin θ) * besselJ α (hilbN n α β * θ)|
          ≤ C * θ ^ (α + 2) * (n : ℝ) ^ α) := by
  have hind : ∀ k : ℕ, ∀ x y : ℝ, (1 / 2 : ℝ) - (k : ℝ) < x → HilbHolds x y := by
    intro k
    induction k with
    | zero =>
      intro x y hx c' ε' hc' hε'
      exact hilb_of_gt_half (by simpa using hx) hc' hε'
    | succ k ih =>
      intro x y hx
      have h1 : HilbHolds (x + 1) (y - 1) := ih (x + 1) (y - 1) (by push_cast at hx; linarith)
      have h2 : HilbHolds (x + 1 + 1) y := ih (x + 1 + 1) y (by push_cast at hx; linarith)
      have hstep := hilb_step_down h1 h2
      rwa [add_sub_cancel_right] at hstep
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 / 2 : ℝ) - (k : ℝ) < α :=
    ⟨Nat.ceil (max 0 (1 - α)), by
      have h1 : max 0 (1 - α) ≤ (Nat.ceil (max 0 (1 - α)) : ℝ) := Nat.le_ceil _
      linarith [le_max_right (0 : ℝ) (1 - α)]⟩
  exact hind k α β hk c ε hc hε

/-! ### Section 6: Laplace's formula for ALL real α, β ∈ ℝ and final proof of `OMA.solution` -/

/-- Helper for the prefactor difference |G * N^(-1/2) - n^(-1/2)| ≤ √2 * (C_gam + |s|) * n^(-3/2). -/
lemma laplace_prefactor_err {n N s G C_gam : ℝ} (hn_pos : 0 < n) (hN_eq : N = n + s)
    (hN_lo : n / 2 ≤ N) (hG_err : |G - 1| ≤ C_gam / n) :
    |G * (Real.sqrt N)⁻¹ - (Real.sqrt n)⁻¹| ≤ Real.sqrt 2 * (C_gam + |s|) * n ^ (-(3 / 2 : ℝ)) := by
  have hN_pos : 0 < N := by linarith
  have hsqN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqN_inv : (Real.sqrt N)⁻¹ ≤ Real.sqrt 2 * (Real.sqrt n)⁻¹ := by
    have h1 : Real.sqrt (n / 2) ≤ Real.sqrt N := Real.sqrt_le_sqrt hN_lo
    rw [Real.sqrt_div hn_pos.le] at h1
    have h2 := inv_anti₀ (div_pos hsqn_pos (Real.sqrt_pos.mpr two_pos)) h1
    rwa [inv_div, div_eq_mul_inv] at h2
  have hinv_diff : |(Real.sqrt N)⁻¹ - (Real.sqrt n)⁻¹| ≤ Real.sqrt 2 * |s| * n ^ (-(3 / 2 : ℝ)) := by
    have hrat : (Real.sqrt N)⁻¹ - (Real.sqrt n)⁻¹ =
        -s / (Real.sqrt N * Real.sqrt n * (Real.sqrt N + Real.sqrt n)) := by
      have hdiff_sq : (Real.sqrt n - Real.sqrt N) * (Real.sqrt N + Real.sqrt n) = -s := by
        have : (Real.sqrt n - Real.sqrt N) * (Real.sqrt N + Real.sqrt n) =
            Real.sqrt n * Real.sqrt n - Real.sqrt N * Real.sqrt N := by ring
        rw [this, Real.mul_self_sqrt hn_pos.le, Real.mul_self_sqrt hN_pos.le, hN_eq]; ring
      field_simp [hsqN_pos.ne', hsqn_pos.ne', (add_pos hsqN_pos hsqn_pos).ne']
      linarith
    rw [hrat, abs_div, abs_neg,
      abs_of_pos (show 0 < Real.sqrt N * Real.sqrt n * (Real.sqrt N + Real.sqrt n) by positivity)]
    have hden_ge : n ^ (3 / 2 : ℝ) / Real.sqrt 2 ≤ Real.sqrt N * Real.sqrt n * (Real.sqrt N + Real.sqrt n) := by
      have h1 : Real.sqrt n / Real.sqrt 2 ≤ Real.sqrt N := by
        rw [← Real.sqrt_div hn_pos.le]; exact Real.sqrt_le_sqrt hN_lo
      have h2 : Real.sqrt n ≤ Real.sqrt N + Real.sqrt n := by linarith
      have h3 : Real.sqrt n * Real.sqrt n * Real.sqrt n = n ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
      calc n ^ (3 / 2 : ℝ) / Real.sqrt 2
          = (Real.sqrt n / Real.sqrt 2) * Real.sqrt n * Real.sqrt n := by rw [← h3]; ring
        _ ≤ Real.sqrt N * Real.sqrt n * (Real.sqrt N + Real.sqrt n) := by gcongr
    calc
      |s| / (Real.sqrt N * Real.sqrt n * (Real.sqrt N + Real.sqrt n))
        ≤ |s| / (n ^ (3 / 2 : ℝ) / Real.sqrt 2) :=
            div_le_div_of_nonneg_left (abs_nonneg s) (by positivity) hden_ge
      _ = Real.sqrt 2 * |s| * n ^ (-(3 / 2 : ℝ)) := by
            rw [Real.rpow_neg hn_pos.le, div_div_eq_mul_div, div_eq_mul_inv]; ring
  have hsp : G * (Real.sqrt N)⁻¹ - (Real.sqrt n)⁻¹ =
      (G - 1) * (Real.sqrt N)⁻¹ + ((Real.sqrt N)⁻¹ - (Real.sqrt n)⁻¹) := by ring
  have hpow_n : (1 / n) * (Real.sqrt n)⁻¹ = n ^ (-(3 / 2 : ℝ)) := by
    rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg_one n, ← Real.rpow_neg hn_pos.le,
      ← Real.rpow_add hn_pos]; norm_num
  have hCn_nn : 0 ≤ C_gam / n := le_trans (abs_nonneg _) hG_err
  rw [hsp]
  calc
    |(G - 1) * (Real.sqrt N)⁻¹ + ((Real.sqrt N)⁻¹ - (Real.sqrt n)⁻¹)|
      ≤ |(G - 1) * (Real.sqrt N)⁻¹| + |(Real.sqrt N)⁻¹ - (Real.sqrt n)⁻¹| := abs_add_le _ _
    _ = |G - 1| * (Real.sqrt N)⁻¹ + |(Real.sqrt N)⁻¹ - (Real.sqrt n)⁻¹| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hsqN_pos)]
    _ ≤ (C_gam / n) * (Real.sqrt 2 * (Real.sqrt n)⁻¹) + Real.sqrt 2 * |s| * n ^ (-(3 / 2 : ℝ)) := by gcongr
    _ = Real.sqrt 2 * C_gam * ((1 / n) * (Real.sqrt n)⁻¹) + Real.sqrt 2 * |s| * n ^ (-(3 / 2 : ℝ)) := by ring
    _ = Real.sqrt 2 * (C_gam + |s|) * n ^ (-(3 / 2 : ℝ)) := by rw [hpow_n]; ring

/-- Laplace's formula on the first half [c/n, π/2] for ALL real α, β ∈ ℝ. -/
lemma laplace_first_half (α β c : ℝ) (hc : 0 < c) :
    ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ), n₀ ≤ n →
      ∀ θ : ℝ, c / (n : ℝ) ≤ θ → θ ≤ Real.pi / 2 →
        |jacobiP n α β (Real.cos θ) -
          (Real.sqrt (n : ℝ))⁻¹ * laplaceK α β θ *
            Real.cos (hilbN n α β * θ + laplaceGamma α)|
          ≤ C * (Real.sqrt (n : ℝ))⁻¹ * laplaceK α β θ * ((n : ℝ) * Real.sin θ)⁻¹ := by
  obtain ⟨n_hilb, C_hilb, hC_hilb, hHilb⟩ := hilb_all α β c (Real.pi / 2) hc (half_pos Real.pi_pos)
  obtain ⟨C_han, hC_han, hHan⟩ := besselJ_hankel_asymp_all α (half_pos hc)
  obtain ⟨n_gam, C_gam, hC_gam, hGam⟩ := gamma_ratio_asymp α β
  set s := (α + β + 1) / 2
  set n₀ : ℕ := max (max n_hilb n_gam) (max 2 (Nat.ceil (2 * |s| + 2)))
  set C_pref := Real.sqrt 2 * (C_gam + |s|)
  set C_tot := Real.sqrt (Real.pi / 2) *
    (C_hilb * (Real.pi / 2) ^ 2 +
      (1 + C_gam) * Real.sqrt (Real.pi / 2) * C_han * (2 : ℝ) ^ (3 / 2 : ℝ) +
      C_pref * Real.sqrt (2 / Real.pi)) + 1
  refine ⟨n₀, C_tot, by positivity, fun n hn θ hθlo hθhi => ?_⟩
  have hn_hilb : n_hilb ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_gam : n_gam ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hns : 2 * |s| + 2 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set N := hilbN n α β
  have hN_eq : N = (n : ℝ) + s := rfl
  have hN_lo : (n : ℝ) / 2 ≤ N := by linarith [neg_abs_le s]
  have hN_pos : 0 < N := by linarith
  have hθ0 : 0 < θ := lt_of_lt_of_le (div_pos hc hn_pos) hθlo
  have hθpi : θ < Real.pi := by linarith [Real.pi_pos]
  have hs0 : 0 < Real.sin (θ / 2) := sin_half_pos hθ0 hθpi
  have hc0 : 0 < Real.cos (θ / 2) := cos_half_pos hθ0 hθpi
  have hsinθ : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at h
  have hsinθ_pos : 0 < Real.sin θ := by rw [hsinθ]; positivity
  have hsin_le_θ : Real.sin θ ≤ θ := (Real.sin_lt hθ0).le
  have hsin_ge_θ : (2 / Real.pi) * θ ≤ Real.sin θ := Real.mul_le_sin hθ0.le hθhi
  -- Weight W = sin(θ/2)^α * cos(θ/2)^β > 0, and W * laplaceK α β θ = √(2 / (π sin θ))!
  set W := (Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ β
  have hW_pos : 0 < W := mul_pos (Real.rpow_pos_of_pos hs0 _) (Real.rpow_pos_of_pos hc0 _)
  have hWK : W * laplaceK α β θ = Real.sqrt (2 / (Real.pi * Real.sin θ)) := by
    unfold laplaceK
    simp only [W]
    have hs_comb : (Real.sin (θ / 2)) ^ α * (Real.sin (θ / 2)) ^ (-α - 1 / 2) = (Real.sqrt (Real.sin (θ / 2)))⁻¹ := by
      rw [← Real.rpow_add hs0, show α + (-α - 1 / 2) = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg hs0.le, Real.sqrt_eq_rpow]
    have hc_comb : (Real.cos (θ / 2)) ^ β * (Real.cos (θ / 2)) ^ (-β - 1 / 2) = (Real.sqrt (Real.cos (θ / 2)))⁻¹ := by
      rw [← Real.rpow_add hc0, show β + (-β - 1 / 2) = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg hc0.le, Real.sqrt_eq_rpow]
    have hsq_eq : Real.sqrt (2 / (Real.pi * Real.sin θ)) =
        (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (Real.sin (θ / 2)))⁻¹ * (Real.sqrt (Real.cos (θ / 2)))⁻¹ := by
      rw [hsinθ, show 2 / (Real.pi * (2 * Real.sin (θ / 2) * Real.cos (θ / 2))) =
          (Real.pi * (Real.sin (θ / 2) * Real.cos (θ / 2)))⁻¹ by
            field_simp [Real.pi_ne_zero, hs0.ne', hc0.ne'],
        Real.sqrt_inv, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul hs0.le, mul_inv, mul_inv, mul_assoc]
    calc
      (Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ β *
          ((Real.sqrt Real.pi)⁻¹ * (Real.sin (θ / 2)) ^ (-α - 1 / 2) * (Real.cos (θ / 2)) ^ (-β - 1 / 2))
        = (Real.sqrt Real.pi)⁻¹ *
            ((Real.sin (θ / 2)) ^ α * (Real.sin (θ / 2)) ^ (-α - 1 / 2)) *
            ((Real.cos (θ / 2)) ^ β * (Real.cos (θ / 2)) ^ (-β - 1 / 2)) := by ring
      _ = (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (Real.sin (θ / 2)))⁻¹ * (Real.sqrt (Real.cos (θ / 2)))⁻¹ := by
            rw [hs_comb, hc_comb]
      _ = Real.sqrt (2 / (Real.pi * Real.sin θ)) := hsq_eq.symm
  -- Multiply both sides of the target inequality by W > 0!
  rw [← mul_le_mul_iff_right₀ hW_pos]
  rw [← abs_of_pos hW_pos, ← abs_mul, abs_of_pos hW_pos]
  have hLHS_eq : W * (jacobiP n α β (Real.cos θ) -
        (Real.sqrt (n : ℝ))⁻¹ * laplaceK α β θ * Real.cos (N * θ + laplaceGamma α)) =
      W * jacobiP n α β (Real.cos θ) -
        (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (2 / (Real.pi * Real.sin θ)) * Real.cos (N * θ + laplaceGamma α) := by
    rw [mul_sub, show W * ((Real.sqrt (n : ℝ))⁻¹ * laplaceK α β θ * Real.cos (N * θ + laplaceGamma α)) =
        (Real.sqrt (n : ℝ))⁻¹ * (W * laplaceK α β θ) * Real.cos (N * θ + laplaceGamma α) by ring, hWK]
  have hRHS_eq : W * (C_tot * (Real.sqrt (n : ℝ))⁻¹ * laplaceK α β θ * ((n : ℝ) * Real.sin θ)⁻¹) =
      C_tot * Real.sqrt (2 / Real.pi) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.sin θ) ^ (-(3 / 2 : ℝ)) := by
    have hpow_n : (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ)⁻¹ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
      norm_num
    have hpow_s : Real.sqrt (2 / (Real.pi * Real.sin θ)) * (Real.sin θ)⁻¹ =
        Real.sqrt (2 / Real.pi) * (Real.sin θ) ^ (-(3 / 2 : ℝ)) := by
      rw [sqrt_two_div_pi_mul hsinθ_pos, mul_assoc, ← Real.rpow_neg_one (Real.sin θ), ← Real.rpow_add hsinθ_pos]
      norm_num
    calc
      W * (C_tot * (Real.sqrt (n : ℝ))⁻¹ * laplaceK α β θ * ((n : ℝ) * Real.sin θ)⁻¹)
        = C_tot * ((W * laplaceK α β θ) * (Real.sin θ)⁻¹) * ((Real.sqrt (n : ℝ))⁻¹ * (n : ℝ)⁻¹) := by
            rw [mul_inv]; ring
      _ = C_tot * (Real.sqrt (2 / Real.pi) * (Real.sin θ) ^ (-(3 / 2 : ℝ))) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [hWK, hpow_s, hpow_n]
      _ = C_tot * Real.sqrt (2 / Real.pi) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.sin θ) ^ (-(3 / 2 : ℝ)) := by ring
  rw [hLHS_eq, hRHS_eq]
  -- Split into 3 pieces: Hilb error + Hankel error + Prefactor error!
  set G := N ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ))
  set Ccos := Real.cos (N * θ + laplaceGamma α)
  have hcos_eq : N * θ + laplaceGamma α = N * θ - (α + 1 / 2) * (Real.pi / 2) := by
    unfold laplaceGamma; ring
  have hsq_comb : Real.sqrt (θ / Real.sin θ) * Real.sqrt (2 / (Real.pi * (N * θ))) =
      (Real.sqrt N)⁻¹ * Real.sqrt (2 / (Real.pi * Real.sin θ)) := by
    rw [← Real.sqrt_mul (div_nonneg hθ0.le hsinθ_pos.le), ← Real.sqrt_inv,
      ← Real.sqrt_mul (inv_nonneg.mpr hN_pos.le)]
    congr 1
    field_simp [hθ0.ne', hN_pos.ne', hsinθ_pos.ne', Real.pi_ne_zero]
  have hsplit : W * jacobiP n α β (Real.cos θ) -
        (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (2 / (Real.pi * Real.sin θ)) * Ccos =
      (W * jacobiP n α β (Real.cos θ) - G * Real.sqrt (θ / Real.sin θ) * besselJ α (N * θ)) +
      G * Real.sqrt (θ / Real.sin θ) * (besselJ α (N * θ) - Real.sqrt (2 / (Real.pi * (N * θ))) * Ccos) +
      (G * (Real.sqrt N)⁻¹ - (Real.sqrt (n : ℝ))⁻¹) * Real.sqrt (2 / (Real.pi * Real.sin θ)) * Ccos := by
    have h1 : G * Real.sqrt (θ / Real.sin θ) * (Real.sqrt (2 / (Real.pi * (N * θ))) * Ccos) =
        G * (Real.sqrt N)⁻¹ * Real.sqrt (2 / (Real.pi * Real.sin θ)) * Ccos := by
      calc G * Real.sqrt (θ / Real.sin θ) * (Real.sqrt (2 / (Real.pi * (N * θ))) * Ccos)
          = G * (Real.sqrt (θ / Real.sin θ) * Real.sqrt (2 / (Real.pi * (N * θ)))) * Ccos := by ring
        _ = G * ((Real.sqrt N)⁻¹ * Real.sqrt (2 / (Real.pi * Real.sin θ))) * Ccos := by rw [hsq_comb]
        _ = G * (Real.sqrt N)⁻¹ * Real.sqrt (2 / (Real.pi * Real.sin θ)) * Ccos := by ring
    linarith
  -- Piece 1: Hilb error ≤ C_hilb * (π/2)^2 * n^(-3/2) * (sin θ)^(-3/2)
  have hP1 : |W * jacobiP n α β (Real.cos θ) - G * Real.sqrt (θ / Real.sin θ) * besselJ α (N * θ)| ≤
      C_hilb * (Real.pi / 2) ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.sin θ) ^ (-(3 / 2 : ℝ)) := by
    have h1 := (hHilb n hn_hilb).1 θ hθlo (by linarith)
    have hsq_le : Real.sqrt θ ≤ (Real.pi / 2) ^ 2 * (Real.sin θ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg hsinθ_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hsinθ_pos _)]
      have hsin32 : (Real.sin θ) ^ (3 / 2 : ℝ) ≤ θ ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow hsinθ_pos.le hsin_le_θ (by norm_num)
      calc Real.sqrt θ * (Real.sin θ) ^ (3 / 2 : ℝ)
          ≤ Real.sqrt θ * θ ^ (3 / 2 : ℝ) := by gcongr
        _ = θ ^ 2 := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hθ0, show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num,
              Real.rpow_two]
        _ ≤ (Real.pi / 2) ^ 2 := by nlinarith only [hθ0, hθhi]
    calc
      |W * jacobiP n α β (Real.cos θ) - G * Real.sqrt (θ / Real.sin θ) * besselJ α (N * θ)|
        ≤ C_hilb * Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := h1
      _ ≤ C_hilb * ((Real.pi / 2) ^ 2 * (Real.sin θ) ^ (-(3 / 2 : ℝ))) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr
      _ = C_hilb * (Real.pi / 2) ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.sin θ) ^ (-(3 / 2 : ℝ)) := by ring
  -- Gamma ratio bounds
  obtain ⟨_, _, _, hgam_bd⟩ := hGam n hn_gam
  have hG_le : |G| ≤ 1 + C_gam := by
    have h1 : |G - 1| ≤ C_gam :=
      le_trans hgam_bd (div_le_self hC_gam.le (by exact_mod_cast (by omega : 1 ≤ n)))
    have h2 := abs_sub_abs_le_abs_sub G 1
    rw [abs_one] at h2; linarith
  -- Piece 2: Hankel error ≤ (1 + C_gam) * √(π/2) * C_han * 2^(3/2) * n^(-3/2) * (sin θ)^(-3/2)
  have hP2 : |G * Real.sqrt (θ / Real.sin θ) * (besselJ α (N * θ) - Real.sqrt (2 / (Real.pi * (N * θ))) * Ccos)| ≤
      (1 + C_gam) * Real.sqrt (Real.pi / 2) * C_han * (2 : ℝ) ^ (3 / 2 : ℝ) *
        (n : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.sin θ) ^ (-(3 / 2 : ℝ)) := by
    have hNθ_ge : c / 2 ≤ N * θ := by
      have h1 : c ≤ θ * (n : ℝ) := (div_le_iff₀ hn_pos).mp hθlo
      nlinarith only [h1, hN_lo, hθ0]
    have hhan := hHan (N * θ) hNθ_ge
    rw [← hcos_eq] at hhan
    have hsq_th : Real.sqrt (θ / Real.sin θ) ≤ Real.sqrt (Real.pi / 2) := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_div_iff₀ hsinθ_pos two_pos]
      have h1 : (2 / Real.pi) * θ * Real.pi = 2 * θ := by field_simp [Real.pi_ne_zero]
      have h2 := mul_le_mul_of_nonneg_right hsin_ge_θ Real.pi_pos.le
      nlinarith only [h1, h2]
    have hNθ_pow : (N * θ) ^ (-(3 / 2 : ℝ)) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.sin θ) ^ (-(3 / 2 : ℝ)) := by
      have hlo : ((n : ℝ) / 2) * Real.sin θ ≤ N * θ := mul_le_mul hN_lo hsin_le_θ hsinθ_pos.le hN_pos.le
      have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos (half_pos hn_pos) hsinθ_pos) hlo (by norm_num : -(3 / 2 : ℝ) ≤ 0)
      rw [Real.mul_rpow (half_pos hn_pos).le hsinθ_pos.le, Real.div_rpow hn_pos.le two_pos.le,
        Real.rpow_neg two_pos.le, div_inv_eq_mul] at h1
      linarith
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      |G| * Real.sqrt (θ / Real.sin θ) * |besselJ α (N * θ) - Real.sqrt (2 / (Real.pi * (N * θ))) * Ccos|
        ≤ (1 + C_gam) * Real.sqrt (Real.pi / 2) * (C_han * (N * θ) ^ (-(3 / 2 : ℝ))) := by gcongr
      _ ≤ (1 + C_gam) * Real.sqrt (Real.pi / 2) * (C_han * ((2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.sin θ) ^ (-(3 / 2 : ℝ)))) := by
            gcongr
      _ = (1 + C_gam) * Real.sqrt (Real.pi / 2) * C_han * (2 : ℝ) ^ (3 / 2 : ℝ) *
            (n : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.sin θ) ^ (-(3 / 2 : ℝ)) := by ring
  -- Piece 3: Prefactor error ≤ C_pref * √(2/π) * n^(-3/2) * (sin θ)^(-3/2)
  have hP3 : |(G * (Real.sqrt N)⁻¹ - (Real.sqrt (n : ℝ))⁻¹) * Real.sqrt (2 / (Real.pi * Real.sin θ)) * Ccos| ≤
      C_pref * Real.sqrt (2 / Real.pi) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.sin θ) ^ (-(3 / 2 : ℝ)) := by
    have hpref : |G * (Real.sqrt N)⁻¹ - (Real.sqrt (n : ℝ))⁻¹| ≤ C_pref * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
      laplace_prefactor_err hn_pos hN_eq hN_lo hgam_bd
    have hsin_pow : (Real.sin θ) ^ (-(1 / 2 : ℝ)) ≤ (Real.sin θ) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hsinθ_pos (Real.sin_le_one θ) (by norm_num)
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), sqrt_two_div_pi_mul hsinθ_pos]
    calc
      |G * (Real.sqrt N)⁻¹ - (Real.sqrt (n : ℝ))⁻¹| * (Real.sqrt (2 / Real.pi) * (Real.sin θ) ^ (-(1 / 2 : ℝ))) * |Ccos|
        ≤ (C_pref * (n : ℝ) ^ (-(3 / 2 : ℝ))) * (Real.sqrt (2 / Real.pi) * (Real.sin θ) ^ (-(3 / 2 : ℝ))) * 1 := by
            have h1 := Real.abs_cos_le_one (N * θ + laplaceGamma α)
            have hCpref_nn : 0 ≤ C_pref := by simp only [C_pref]; positivity
            gcongr
      _ = C_pref * Real.sqrt (2 / Real.pi) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.sin θ) ^ (-(3 / 2 : ℝ)) := by ring
  -- Combine all 3 pieces!
  rw [hsplit]
  set p1 := W * jacobiP n α β (Real.cos θ) - G * Real.sqrt (θ / Real.sin θ) * besselJ α (N * θ)
  set p2 := G * Real.sqrt (θ / Real.sin θ) * (besselJ α (N * θ) - Real.sqrt (2 / (Real.pi * (N * θ))) * Ccos)
  set p3 := (G * (Real.sqrt N)⁻¹ - (Real.sqrt (n : ℝ))⁻¹) * Real.sqrt (2 / (Real.pi * Real.sin θ)) * Ccos
  have htri : |p1 + p2 + p3| ≤ |p1| + |p2| + |p3| :=
    le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
  have hCtot_ge : C_hilb * (Real.pi / 2) ^ 2 +
      (1 + C_gam) * Real.sqrt (Real.pi / 2) * C_han * (2 : ℝ) ^ (3 / 2 : ℝ) +
      C_pref * Real.sqrt (2 / Real.pi) ≤ C_tot * Real.sqrt (2 / Real.pi) := by
    have hsq_id : Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) = 1 := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / 2),
        show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp [Real.pi_ne_zero], Real.sqrt_one]
    simp only [C_tot]
    have hpos_sq : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
    calc
      C_hilb * (Real.pi / 2) ^ 2 +
          (1 + C_gam) * Real.sqrt (Real.pi / 2) * C_han * (2 : ℝ) ^ (3 / 2 : ℝ) +
          C_pref * Real.sqrt (2 / Real.pi)
        = (Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi)) *
            (C_hilb * (Real.pi / 2) ^ 2 +
              (1 + C_gam) * Real.sqrt (Real.pi / 2) * C_han * (2 : ℝ) ^ (3 / 2 : ℝ) +
              C_pref * Real.sqrt (2 / Real.pi)) := by rw [hsq_id, one_mul]
      _ ≤ (Real.sqrt (Real.pi / 2) *
            (C_hilb * (Real.pi / 2) ^ 2 +
              (1 + C_gam) * Real.sqrt (Real.pi / 2) * C_han * (2 : ℝ) ^ (3 / 2 : ℝ) +
              C_pref * Real.sqrt (2 / Real.pi)) + 1) * Real.sqrt (2 / Real.pi) := by linarith
  have hsum : |p1| + |p2| + |p3| ≤
      (C_hilb * (Real.pi / 2) ^ 2 +
        (1 + C_gam) * Real.sqrt (Real.pi / 2) * C_han * (2 : ℝ) ^ (3 / 2 : ℝ) +
        C_pref * Real.sqrt (2 / Real.pi)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.sin θ) ^ (-(3 / 2 : ℝ)) := by
    linarith
  calc |p1 + p2 + p3|
      ≤ (C_hilb * (Real.pi / 2) ^ 2 +
          (1 + C_gam) * Real.sqrt (Real.pi / 2) * C_han * (2 : ℝ) ^ (3 / 2 : ℝ) +
          C_pref * Real.sqrt (2 / Real.pi)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.sin θ) ^ (-(3 / 2 : ℝ)) :=
          le_trans htri hsum
    _ ≤ C_tot * Real.sqrt (2 / Real.pi) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.sin θ) ^ (-(3 / 2 : ℝ)) := by
          gcongr

lemma cos_nat_mul_pi_sub (n : ℕ) (x : ℝ) :
    Real.cos ((n : ℝ) * Real.pi - x) = (-1 : ℝ) ^ n * Real.cos x := by
  induction n with
  | zero => simp [Real.cos_neg]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, show (n : ℝ) * Real.pi + Real.pi - x = ((n : ℝ) * Real.pi - x) + Real.pi by ring,
      Real.cos_add_pi, ih, pow_succ]; ring

/-- Laplace's formula (Szego Theorem 8.21.13) holds verbatim for ALL real parameters α, β ∈ ℝ! -/
lemma laplace_all (α β c : ℝ) (hc : 0 < c) :
    ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ), n₀ ≤ n →
      ∀ θ : ℝ, c / (n : ℝ) ≤ θ → θ ≤ Real.pi - c / (n : ℝ) →
        |jacobiP n α β (Real.cos θ) -
          (Real.sqrt (n : ℝ))⁻¹ * laplaceK α β θ *
            Real.cos (hilbN n α β * θ + laplaceGamma α)|
          ≤ C * (Real.sqrt (n : ℝ))⁻¹ * laplaceK α β θ * ((n : ℝ) * Real.sin θ)⁻¹ := by
  obtain ⟨n₁, C₁, hC₁, hL1⟩ := laplace_first_half α β c hc
  obtain ⟨n₂, C₂, hC₂, hL2⟩ := laplace_first_half β α c hc
  refine ⟨max (max n₁ n₂) 1, max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun n hn θ hθlo hθhi => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hn))
  have hθ0 : 0 < θ := lt_of_lt_of_le (div_pos hc hn_pos) hθlo
  have hθpi : θ < Real.pi := by linarith [div_pos hc hn_pos]
  have hsin_nn : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi).le
  have hK_nn : 0 ≤ laplaceK α β θ := by
    unfold laplaceK
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Real.rpow_nonneg (sin_half_pos hθ0 hθpi).le _))
      (Real.rpow_nonneg (cos_half_pos hθ0 hθpi).le _)
  by_cases hhalf : θ ≤ Real.pi / 2
  · have h1 := hL1 n hn1 θ hθlo hhalf
    have hC : C₁ ≤ max C₁ C₂ := le_max_left _ _
    have hfac_nn : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ * laplaceK α β θ * ((n : ℝ) * Real.sin θ)⁻¹ := by positivity
    calc
      |jacobiP n α β (Real.cos θ) - (Real.sqrt (n : ℝ))⁻¹ * laplaceK α β θ * Real.cos (hilbN n α β * θ + laplaceGamma α)|
        ≤ C₁ * ((Real.sqrt (n : ℝ))⁻¹ * laplaceK α β θ * ((n : ℝ) * Real.sin θ)⁻¹) := by linarith
      _ ≤ max C₁ C₂ * ((Real.sqrt (n : ℝ))⁻¹ * laplaceK α β θ * ((n : ℝ) * Real.sin θ)⁻¹) :=
          mul_le_mul_of_nonneg_right hC hfac_nn
      _ = max C₁ C₂ * (Real.sqrt (n : ℝ))⁻¹ * laplaceK α β θ * ((n : ℝ) * Real.sin θ)⁻¹ := by ring
  · -- θ > π/2: reflect psi = π - θ ∈ [c/n, π/2] and apply laplace_first_half β α!
    set psi := Real.pi - θ
    have hpsilo : c / (n : ℝ) ≤ psi := by simp only [psi]; linarith
    have hpsihi : psi ≤ Real.pi / 2 := by simp only [psi]; linarith
    have h2 := hL2 n hn2 psi hpsilo hpsihi
    have hP_sym : jacobiP n α β (Real.cos θ) = (-1 : ℝ) ^ n * jacobiP n β α (Real.cos psi) := by
      have h1 : θ = Real.pi - psi := by simp only [psi]; ring
      rw [h1, jacobiP_cos_pi_sub]
    have hK_sym : laplaceK α β θ = laplaceK β α psi := by
      unfold laplaceK
      have hs : Real.sin (θ / 2) = Real.cos (psi / 2) := by
        rw [show θ / 2 = Real.pi / 2 - psi / 2 by simp only [psi]; ring, Real.sin_pi_div_two_sub]
      have hc' : Real.cos (θ / 2) = Real.sin (psi / 2) := by
        rw [show θ / 2 = Real.pi / 2 - psi / 2 by simp only [psi]; ring, Real.cos_pi_div_two_sub]
      rw [hs, hc']; ring
    have hsin_sym : Real.sin θ = Real.sin psi := by
      rw [show θ = Real.pi - psi by simp only [psi]; ring, Real.sin_pi_sub]
    have hcos_sym : Real.cos (hilbN n α β * θ + laplaceGamma α) =
        (-1 : ℝ) ^ n * Real.cos (hilbN n β α * psi + laplaceGamma β) := by
      have harg : hilbN n β α * psi + laplaceGamma β =
          (n : ℝ) * Real.pi - (hilbN n α β * θ + laplaceGamma α) := by
        unfold hilbN laplaceGamma; simp only [psi]; ring
      rw [harg, cos_nat_mul_pi_sub]
      have hsq : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * Real.cos (hilbN n α β * θ + laplaceGamma α)) =
          ((-1 : ℝ) ^ n) ^ 2 * Real.cos (hilbN n α β * θ + laplaceGamma α) := by ring
      have hneg1_sq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow]
      rw [hsq, hneg1_sq, one_mul]
    rw [hP_sym, hK_sym, hsin_sym, hcos_sym]
    have hfac_abs : |(-1 : ℝ) ^ n * jacobiP n β α (Real.cos psi) -
          (Real.sqrt (n : ℝ))⁻¹ * laplaceK β α psi * ((-1 : ℝ) ^ n * Real.cos (hilbN n β α * psi + laplaceGamma β))| =
        |jacobiP n β α (Real.cos psi) -
          (Real.sqrt (n : ℝ))⁻¹ * laplaceK β α psi * Real.cos (hilbN n β α * psi + laplaceGamma β)| := by
      rw [show (-1 : ℝ) ^ n * jacobiP n β α (Real.cos psi) -
          (Real.sqrt (n : ℝ))⁻¹ * laplaceK β α psi * ((-1 : ℝ) ^ n * Real.cos (hilbN n β α * psi + laplaceGamma β)) =
          (-1 : ℝ) ^ n * (jacobiP n β α (Real.cos psi) -
            (Real.sqrt (n : ℝ))⁻¹ * laplaceK β α psi * Real.cos (hilbN n β α * psi + laplaceGamma β)) by ring,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [hfac_abs]
    have hC : C₂ ≤ max C₁ C₂ := le_max_right _ _
    have hfac_nn : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ * laplaceK β α psi * ((n : ℝ) * Real.sin psi)⁻¹ := by
      rw [← hK_sym, ← hsin_sym]; positivity
    calc
      |jacobiP n β α (Real.cos psi) - (Real.sqrt (n : ℝ))⁻¹ * laplaceK β α psi * Real.cos (hilbN n β α * psi + laplaceGamma β)|
        ≤ C₂ * ((Real.sqrt (n : ℝ))⁻¹ * laplaceK β α psi * ((n : ℝ) * Real.sin psi)⁻¹) := by linarith
      _ ≤ max C₁ C₂ * ((Real.sqrt (n : ℝ))⁻¹ * laplaceK β α psi * ((n : ℝ) * Real.sin psi)⁻¹) :=
          mul_le_mul_of_nonneg_right hC hfac_nn
      _ = max C₁ C₂ * (Real.sqrt (n : ℝ))⁻¹ * laplaceK β α psi * ((n : ℝ) * Real.sin psi)⁻¹ := by ring

end Mo358951

theorem OMA.solution : type_of% @OMA.S_mo_358951.main :=
  ⟨Mo358951.hilb_all, Mo358951.laplace_all⟩
