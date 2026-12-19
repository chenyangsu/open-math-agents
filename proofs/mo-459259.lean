import OMAStatements.S_mo_459259

/-!
Disproof of MathOverflow 459259:
For the odd prime b = 7 and a = 1, sn(K(k) / 7; k) cannot be expressed as a complex rational
function of finitely many thetanulls theta00(q^(m_j)), theta01(q^(m_j)) with positive integer
exponents m_j.

Outline:
1. Elementary finite q-binomial proof of Jacobi's triple product for w in (0, 1) and z in C^x,
   yielding theta00(q^m) = theta_3(m tau), theta01(q^m) = theta_4(m tau), positivity of all
   four Jacobi theta functions on the positive imaginary axis, and Jacobi's derivative formula
   theta_1'(0) = pi * theta_00 * theta_01 * theta_10.
2. Quadratic theta identities (via 2D lattice parity split) and the Wronskian identity
   theta_1' * theta_4 - theta_1 * theta_4' = pi * theta_01^2 * theta_2 * theta_3 (via Fourier
   coefficient recurrence), yielding by the Fundamental Theorem of Calculus
   K(k(t)) = (pi/2) theta_00(i t)^2, q(k(t)) = exp(-pi t), and
   sn(K(k(t))/7; k(t)) = (theta_00 / theta_10) * (theta_1(1/14) / theta_4(1/14)).
3. Analytic continuation from the positive imaginary axis to the upper half-plane H.
4. Universal SL_2(Z) transformation law for jacobiTheta_2 via 1D Poisson summation and
   Landsberg-Schaar reciprocity for quadratic Gauss sums.
5. Elimination of non-homogeneity via gamma_n = [[1, 0], [56 M n, 1]] and contradiction via a
   Dirichlet prime D = 1 (mod 8 M'), D = 4 (mod 7), giving sn_7(gamma tau) = -sn_3(tau) while
   all thetanulls theta_00(m_j tau), theta_01(m_j tau) share the exact same automorphy factor.
-/

open Complex Real Filter Topology
open scoped Real

namespace OMA.P_mo_459259

open OMA.S_mo_459259

/-! ### Section 1: Finite q-binomial identity and Jacobi triple product -/

noncomputable def qPochR (q : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 - q ^ (j + 1))

noncomputable def qPoch (q : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (1 - q ^ (j + 1))

noncomputable def qBinom (q : ℂ) (m k : ℕ) : ℂ :=
  if k ≤ m then qPoch q m / (qPoch q k * qPoch q (m - k)) else 0

lemma qPoch_ofReal (q : ℝ) (n : ℕ) : (qPochR q n : ℂ) = qPoch (q : ℂ) n := by
  simp [qPochR, qPoch]

lemma qPochR_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) : 0 < qPochR q n := by
  unfold qPochR
  apply Finset.prod_pos
  intro j _
  have hlt : q ^ (j + 1) < 1 := pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero j)
  linarith

lemma qPochR_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) : qPochR q n ≤ 1 := by
  unfold qPochR
  apply Finset.prod_le_one
  · intro j _
    have hlt : q ^ (j + 1) < 1 := pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero j)
    linarith
  · intro j _
    have hnn : 0 ≤ q ^ (j + 1) := pow_nonneg hq0 _
    linarith

lemma qPochR_antitone {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : Antitone (qPochR q) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [qPochR, Finset.prod_range_succ, ← qPochR]
  have hpos := qPochR_pos hq0 hq1 n
  have hle : 1 - q ^ (n + 1) ≤ 1 := by
    have : 0 ≤ q ^ (n + 1) := pow_nonneg hq0 _
    linarith
  nlinarith

lemma qPochR_tendsto_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ A : ℝ, 0 < A ∧ (∀ n, A ≤ qPochR q n) ∧ Tendsto (qPochR q) atTop (𝓝 A) := by
  have hsum_log : Summable fun j : ℕ => Real.log (1 - q ^ (j + 1)) := by
    have hgeom : Summable fun j : ℕ => (1 - q)⁻¹ * q ^ (j + 1) := by
      have hg : Summable fun j : ℕ => q ^ j := summable_geometric_of_lt_one hq0 hq1
      have hg1 : Summable fun j : ℕ => q ^ (j + 1) := by
        simpa [pow_succ] using hg.mul_right q
      exact hg1.mul_left _
    refine Summable.of_norm_bounded hgeom fun j => ?_
    have hq_le : q ^ (j + 1) ≤ q := by
      simpa [pow_one] using pow_le_pow_of_le_one hq0 hq1.le (Nat.succ_pos j)
    have hpos1 : 0 < 1 - q ^ (j + 1) := by linarith
    have hle1 : 1 - q ^ (j + 1) ≤ 1 := by
      have : 0 ≤ q ^ (j + 1) := pow_nonneg hq0 _
      linarith
    have hlog_nonpos : Real.log (1 - q ^ (j + 1)) ≤ 0 := Real.log_nonpos hpos1.le hle1
    have hlog_lb : 1 - (1 - q ^ (j + 1))⁻¹ ≤ Real.log (1 - q ^ (j + 1)) :=
      Real.one_sub_inv_le_log_of_pos hpos1
    rw [Real.norm_eq_abs, abs_of_nonpos hlog_nonpos]
    have h1 : (1 - q ^ (j + 1))⁻¹ - 1 = q ^ (j + 1) / (1 - q ^ (j + 1)) := by
      field_simp [hpos1.ne']
      ring
    have h2 : q ^ (j + 1) / (1 - q ^ (j + 1)) ≤ (1 - q)⁻¹ * q ^ (j + 1) := by
      rw [div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _)
      exact inv_anti₀ (by linarith) (by linarith)
    linarith
  have hprod : HasProd (fun j : ℕ => 1 - q ^ (j + 1)) (Real.exp (∑' j : ℕ, Real.log (1 - q ^ (j + 1)))) := by
    have h := hsum_log.hasSum.rexp
    refine h.congr_fun fun j => ?_
    have hlt : q ^ (j + 1) < 1 := pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero j)
    exact (Real.exp_log (show 0 < 1 - q ^ (j + 1) by linarith)).symm
  have htend : Tendsto (qPochR q) atTop (𝓝 (Real.exp (∑' j : ℕ, Real.log (1 - q ^ (j + 1))))) :=
    hprod.tendsto_prod_nat
  refine ⟨Real.exp (∑' j : ℕ, Real.log (1 - q ^ (j + 1))), Real.exp_pos _, ?_, htend⟩
  intro n
  exact (qPochR_antitone hq0 hq1).le_of_tendsto htend n

lemma qPoch_ne_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) : qPoch (q : ℂ) n ≠ 0 := by
  rw [← qPoch_ofReal]
  exact Complex.ofReal_ne_zero.mpr (qPochR_pos hq0 hq1 n).ne'

lemma qPoch_succ (q : ℂ) (n : ℕ) : qPoch q (n + 1) = qPoch q n * (1 - q ^ (n + 1)) := by
  simp [qPoch, Finset.prod_range_succ]

lemma qBinom_zero_right {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    qBinom (q : ℂ) m 0 = 1 := by
  have hp := qPoch_ne_zero hq0 hq1 m
  simp [qBinom, show qPoch (q : ℂ) 0 = 1 from rfl, div_self hp]

lemma qBinom_self {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    qBinom (q : ℂ) m m = 1 := by
  have hp := qPoch_ne_zero hq0 hq1 m
  simp [qBinom, show qPoch (q : ℂ) 0 = 1 from rfl, div_self hp]

lemma qBinom_pascal₁ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    qBinom (q : ℂ) (m + 1) k =
      qBinom (q : ℂ) m k + (q : ℂ) ^ (m + 1 - k) * qBinom (q : ℂ) m (k - 1) := by
  have hk_le : k ≤ m + 1 := Nat.le_succ_of_le hkm
  have hk1_le : k - 1 ≤ m := by omega
  simp only [qBinom, if_pos hk_le, if_pos hkm, if_pos hk1_le]
  have hm1 : m + 1 - k = (m - k) + 1 := by omega
  have hm2 : m - (k - 1) = (m - k) + 1 := by omega
  have hk_eq : k = (k - 1) + 1 := by omega
  have hp1 := qPoch_ne_zero hq0 hq1 k
  have hp2 := qPoch_ne_zero hq0 hq1 (m - k)
  have hp3 := qPoch_ne_zero hq0 hq1 (k - 1)
  have hp4 := qPoch_ne_zero hq0 hq1 (m - k + 1)
  have h1 : (1 - (q : ℂ) ^ (m - k + 1)) ≠ 0 := by
    have hlt : q ^ (m - k + 1) < 1 := pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero _)
    exact_mod_cast (sub_ne_zero.mpr hlt.ne')
  have h2 : (1 - (q : ℂ) ^ k) ≠ 0 := by
    have hlt : q ^ k < 1 := pow_lt_one₀ hq0 hq1 (by omega)
    exact_mod_cast (sub_ne_zero.mpr hlt.ne')
  rw [hm1, hm2, qPoch_succ (q : ℂ) m, qPoch_succ (q : ℂ) (m - k)]
  conv_lhs => rw [hk_eq, qPoch_succ (q : ℂ) (k - 1), ← hk_eq]
  conv_rhs => enter [1, 2, 1]; rw [hk_eq, qPoch_succ (q : ℂ) (k - 1), ← hk_eq]
  have hp3' : qPoch (q : ℂ) (k - 1) ≠ 0 := hp3
  field_simp [hp2, hp3', h1, h2]
  have hexp : m - k + 1 + k = m + 1 := by omega
  calc
    qPoch (q : ℂ) m * (1 - (q : ℂ) ^ (m + 1))
        = qPoch (q : ℂ) m * ((1 - (q : ℂ) ^ (m - k + 1)) +
            (q : ℂ) ^ (m - k + 1) * (1 - (q : ℂ) ^ k)) := by
          rw [← hexp, pow_add]; ring
    _ = qPoch (q : ℂ) m * (1 - (q : ℂ) ^ (m - k + 1)) +
          (q : ℂ) ^ (m - k + 1) * qPoch (q : ℂ) m * (1 - (q : ℂ) ^ k) := by ring
    _ = qPoch (q : ℂ) m * (1 - (q : ℂ) ^ (m - k + 1) + (1 - (q : ℂ) ^ k) * (q : ℂ) ^ (m - k + 1)) := by ring

lemma qBinom_pascal₂ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    qBinom (q : ℂ) (m + 1) k =
      (q : ℂ) ^ k * qBinom (q : ℂ) m k + qBinom (q : ℂ) m (k - 1) := by
  have hk_le : k ≤ m + 1 := Nat.le_succ_of_le hkm
  have hk1_le : k - 1 ≤ m := by omega
  simp only [qBinom, if_pos hk_le, if_pos hkm, if_pos hk1_le]
  have hm1 : m + 1 - k = (m - k) + 1 := by omega
  have hm2 : m - (k - 1) = (m - k) + 1 := by omega
  have hk_eq : k = (k - 1) + 1 := by omega
  have hp2 := qPoch_ne_zero hq0 hq1 (m - k)
  have hp3 := qPoch_ne_zero hq0 hq1 (k - 1)
  have h1 : (1 - (q : ℂ) ^ (m - k + 1)) ≠ 0 := by
    have hlt : q ^ (m - k + 1) < 1 := pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero _)
    exact_mod_cast (sub_ne_zero.mpr hlt.ne')
  have h2 : (1 - (q : ℂ) ^ k) ≠ 0 := by
    have hlt : q ^ k < 1 := pow_lt_one₀ hq0 hq1 (by omega)
    exact_mod_cast (sub_ne_zero.mpr hlt.ne')
  rw [hm1, hm2, qPoch_succ (q : ℂ) m, qPoch_succ (q : ℂ) (m - k)]
  conv_lhs => rw [hk_eq, qPoch_succ (q : ℂ) (k - 1), ← hk_eq]
  conv_rhs => enter [1, 2, 2, 1]; rw [hk_eq, qPoch_succ (q : ℂ) (k - 1), ← hk_eq]
  field_simp [hp2, hp3, h1, h2]
  have hexp : k + (m - k + 1) = m + 1 := by omega
  calc
    qPoch (q : ℂ) m * (1 - (q : ℂ) ^ (m + 1))
        = qPoch (q : ℂ) m * ((q : ℂ) ^ k * (1 - (q : ℂ) ^ (m - k + 1)) +
            (1 - (q : ℂ) ^ k)) := by
          rw [← hexp, pow_add]; ring
    _ = (q : ℂ) ^ k * qPoch (q : ℂ) m * (1 - (q : ℂ) ^ (m - k + 1)) +
          qPoch (q : ℂ) m * (1 - (q : ℂ) ^ k) := by ring
    _ = qPoch (q : ℂ) m * ((q : ℂ) ^ k * (1 - (q : ℂ) ^ (m - k + 1)) + (1 - (q : ℂ) ^ k)) := by ring

lemma natAbs_sq_add_step1 (N k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) :
    (2 * N + 1) + ((k - 1 : ℕ) - (N : ℤ)).natAbs ^ 2 =
      ((k : ℤ) - (N : ℤ)).natAbs ^ 2 + 2 * (2 * N + 1 - k) := by
  zify [hk1, show k ≤ 2 * N + 1 by omega]
  rw [sq_abs, sq_abs]
  ring

lemma natAbs_sq_add_step2 (N j : ℕ) :
    (2 * N + 1) + ((j : ℤ) - (N : ℤ)).natAbs ^ 2 =
      ((j : ℤ) - ((N + 1 : ℕ) : ℤ)).natAbs ^ 2 + 2 * j := by
  zify
  rw [sq_abs, sq_abs]
  ring

lemma finite_jacobi_triple_product {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) {z : ℂ} (hz : z ≠ 0)
    (N : ℕ) :
    ∏ k ∈ Finset.range N, (1 + (w : ℂ) ^ (2 * k + 1) * z) * (1 + (w : ℂ) ^ (2 * k + 1) * z⁻¹) =
      ∑ k ∈ Finset.range (2 * N + 1),
        (w : ℂ) ^ (((k : ℤ) - (N : ℤ)).natAbs ^ 2) *
          qBinom ((w : ℂ) ^ 2) (2 * N) k * z ^ ((k : ℤ) - (N : ℤ)) := by
  have hq0 : 0 ≤ w ^ 2 := sq_nonneg w
  have hq1 : w ^ 2 < 1 := by nlinarith
  have hw2_cast : ((w ^ 2 : ℝ) : ℂ) = (w : ℂ) ^ 2 := by push_cast; rfl
  induction N with
  | zero =>
    simp [qBinom, qPoch]
  | succ N ih =>
    rw [Finset.prod_range_succ, ih]
    -- Step 1: multiply by (1 + w^(2N+1) * z)
    let f : ℕ → ℂ := fun k =>
      (w : ℂ) ^ (((k : ℤ) - (N : ℤ)).natAbs ^ 2) *
        qBinom ((w : ℂ) ^ 2) (2 * N) k * z ^ ((k : ℤ) - (N : ℤ))
    let g : ℕ → ℂ := fun k =>
      (w : ℂ) ^ (((k : ℤ) - (N : ℤ)).natAbs ^ 2) *
        qBinom ((w : ℂ) ^ 2) (2 * N + 1) k * z ^ ((k : ℤ) - (N : ℤ))
    have hstep1 :
        (∑ k ∈ Finset.range (2 * N + 1), f k) * (1 + (w : ℂ) ^ (2 * N + 1) * z) =
          ∑ k ∈ Finset.range (2 * N + 2), g k := by
      rw [mul_add, mul_one, Finset.sum_mul]
      rw [Finset.sum_range_succ' f (2 * N), Finset.sum_range_succ' g (2 * N + 1)]
      rw [Finset.sum_range_succ (fun k => g (k + 1)) (2 * N)]
      rw [Finset.sum_range_succ (fun k => f k * ((w : ℂ) ^ (2 * N + 1) * z)) (2 * N)]
      have h0 : f 0 = g 0 := by
        simp only [f, g, ← hw2_cast, qBinom_zero_right hq0 hq1]
      have htop : f (2 * N) * ((w : ℂ) ^ (2 * N + 1) * z) = g (2 * N + 1) := by
        simp only [f, g, ← hw2_cast, qBinom_self hq0 hq1, mul_one]
        have he1 : (((2 * N : ℕ) : ℤ) - (N : ℤ)).natAbs ^ 2 + (2 * N + 1) =
            (((2 * N + 1 : ℕ) : ℤ) - (N : ℤ)).natAbs ^ 2 := by
          zify; rw [sq_abs, sq_abs]; ring
        have hz1 : z ^ (((2 * N : ℕ) : ℤ) - (N : ℤ)) * z =
            z ^ (((2 * N + 1 : ℕ) : ℤ) - (N : ℤ)) := by
          rw [← zpow_add_one₀ hz]; congr 1; push_cast; ring
        calc
          (w : ℂ) ^ (((2 * N : ℕ) : ℤ) - (N : ℤ)).natAbs ^ 2 * z ^ (((2 * N : ℕ) : ℤ) - (N : ℤ)) *
              ((w : ℂ) ^ (2 * N + 1) * z)
              = ((w : ℂ) ^ (((2 * N : ℕ) : ℤ) - (N : ℤ)).natAbs ^ 2 * (w : ℂ) ^ (2 * N + 1)) *
                  (z ^ (((2 * N : ℕ) : ℤ) - (N : ℤ)) * z) := by ring
          _ = (w : ℂ) ^ ((((2 * N : ℕ) : ℤ) - (N : ℤ)).natAbs ^ 2 + (2 * N + 1)) *
                z ^ (((2 * N + 1 : ℕ) : ℤ) - (N : ℤ)) := by rw [← pow_add, hz1]
          _ = _ := by rw [he1]
      have hmid :
          ∑ k ∈ Finset.range (2 * N), f (k + 1) +
            ∑ k ∈ Finset.range (2 * N), f k * ((w : ℂ) ^ (2 * N + 1) * z) =
          ∑ k ∈ Finset.range (2 * N), g (k + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk2 : k + 1 ≤ 2 * N := Finset.mem_range.mp hk
        simp only [f, g]
        rw [← hw2_cast, qBinom_pascal₁ hq0 hq1 (Nat.succ_pos k) hk2]
        simp only [hw2_cast, Nat.succ_eq_add_one, Nat.add_sub_cancel]
        have he := natAbs_sq_add_step1 N (k + 1) (Nat.succ_pos k) hk2
        simp only [Nat.add_sub_cancel] at he
        have hz2 : z ^ ((k : ℤ) - (N : ℤ)) * z = z ^ (((k + 1 : ℕ) : ℤ) - (N : ℤ)) := by
          rw [← zpow_add_one₀ hz]; congr 1; push_cast; ring
        have hpow : (w : ℂ) ^ ((k : ℤ) - (N : ℤ)).natAbs ^ 2 * (w : ℂ) ^ (2 * N + 1) =
            (w : ℂ) ^ (((k + 1 : ℕ) : ℤ) - (N : ℤ)).natAbs ^ 2 *
              ((w : ℂ) ^ 2) ^ (2 * N + 1 - (k + 1)) := by
          rw [← pow_add, ← pow_mul, ← pow_add, add_comm, he]
        calc
          (w : ℂ) ^ (((k + 1 : ℕ) : ℤ) - (N : ℤ)).natAbs ^ 2 * qBinom ((w : ℂ) ^ 2) (2 * N) (k + 1) *
              z ^ (((k + 1 : ℕ) : ℤ) - (N : ℤ)) +
            (w : ℂ) ^ ((k : ℤ) - (N : ℤ)).natAbs ^ 2 * qBinom ((w : ℂ) ^ 2) (2 * N) k *
              z ^ ((k : ℤ) - (N : ℤ)) * ((w : ℂ) ^ (2 * N + 1) * z)
              = (w : ℂ) ^ (((k + 1 : ℕ) : ℤ) - (N : ℤ)).natAbs ^ 2 * qBinom ((w : ℂ) ^ 2) (2 * N) (k + 1) *
                  z ^ (((k + 1 : ℕ) : ℤ) - (N : ℤ)) +
                ((w : ℂ) ^ ((k : ℤ) - (N : ℤ)).natAbs ^ 2 * (w : ℂ) ^ (2 * N + 1)) *
                  qBinom ((w : ℂ) ^ 2) (2 * N) k * (z ^ ((k : ℤ) - (N : ℤ)) * z) := by ring
          _ = _ := by rw [hpow, hz2]; ring
      calc
        ∑ k ∈ Finset.range (2 * N), f (k + 1) + f 0 +
            (∑ k ∈ Finset.range (2 * N), f k * ((w : ℂ) ^ (2 * N + 1) * z) +
              f (2 * N) * ((w : ℂ) ^ (2 * N + 1) * z))
            = (∑ k ∈ Finset.range (2 * N), f (k + 1) +
                ∑ k ∈ Finset.range (2 * N), f k * ((w : ℂ) ^ (2 * N + 1) * z)) +
              f 0 + f (2 * N) * ((w : ℂ) ^ (2 * N + 1) * z) := by ring
        _ = (∑ k ∈ Finset.range (2 * N), g (k + 1) + g (2 * N + 1)) + g 0 := by
              rw [hmid, h0, htop]; ring
    -- Step 2: multiply by (1 + w^(2N+1) * z⁻¹)
    let h : ℕ → ℂ := fun j =>
      (w : ℂ) ^ (((j : ℤ) - ((N + 1 : ℕ) : ℤ)).natAbs ^ 2) *
        qBinom ((w : ℂ) ^ 2) (2 * (N + 1)) j * z ^ ((j : ℤ) - ((N + 1 : ℕ) : ℤ))
    have hstep2 :
        (∑ k ∈ Finset.range (2 * N + 2), g k) * (1 + (w : ℂ) ^ (2 * N + 1) * z⁻¹) =
          ∑ j ∈ Finset.range (2 * (N + 1) + 1), h j := by
      rw [mul_add, mul_one, Finset.sum_mul]
      have hlen : 2 * (N + 1) + 1 = (2 * N + 2) + 1 := by omega
      rw [hlen, Finset.sum_range_succ' h (2 * N + 2)]
      rw [Finset.sum_range_succ (fun k => h (k + 1)) (2 * N + 1)]
      rw [Finset.sum_range_succ g (2 * N + 1)]
      rw [Finset.sum_range_succ' (fun k => g k * ((w : ℂ) ^ (2 * N + 1) * z⁻¹)) (2 * N + 1)]
      have hbot : g 0 * ((w : ℂ) ^ (2 * N + 1) * z⁻¹) = h 0 := by
        simp only [g, h, ← hw2_cast, qBinom_zero_right hq0 hq1, mul_one]
        have he0 : ((0 : ℤ) - (N : ℤ)).natAbs ^ 2 + (2 * N + 1) =
            ((0 : ℤ) - ((N + 1 : ℕ) : ℤ)).natAbs ^ 2 := by
          zify; rw [sq_abs, sq_abs]; ring
        have hz0 : z ^ ((0 : ℤ) - (N : ℤ)) * z⁻¹ = z ^ ((0 : ℤ) - ((N + 1 : ℕ) : ℤ)) := by
          rw [← zpow_neg_one, ← zpow_add₀ hz]; congr 1; push_cast; ring
        simp only [Nat.cast_zero]
        calc
          (w : ℂ) ^ ((0 : ℤ) - (N : ℤ)).natAbs ^ 2 * z ^ ((0 : ℤ) - (N : ℤ)) *
              ((w : ℂ) ^ (2 * N + 1) * z⁻¹)
              = ((w : ℂ) ^ ((0 : ℤ) - (N : ℤ)).natAbs ^ 2 * (w : ℂ) ^ (2 * N + 1)) *
                  (z ^ ((0 : ℤ) - (N : ℤ)) * z⁻¹) := by ring
          _ = (w : ℂ) ^ (((0 : ℤ) - (N : ℤ)).natAbs ^ 2 + (2 * N + 1)) *
                z ^ ((0 : ℤ) - ((N + 1 : ℕ) : ℤ)) := by rw [← pow_add, hz0]
          _ = _ := by rw [he0]
      have htop : g (2 * N + 1) = h (2 * N + 2) := by
        simp only [g, h, ← hw2_cast, show 2 * (N + 1) = 2 * N + 2 by omega,
          qBinom_self hq0 hq1, mul_one]
        have heq : (((2 * N + 1 : ℕ) : ℤ) - (N : ℤ)) =
            (((2 * N + 2 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)) := by push_cast; ring
        rw [heq]
      have hmid :
          ∑ k ∈ Finset.range (2 * N + 1), g k +
            ∑ k ∈ Finset.range (2 * N + 1), g (k + 1) * ((w : ℂ) ^ (2 * N + 1) * z⁻¹) =
          ∑ k ∈ Finset.range (2 * N + 1), h (k + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk2 : k + 1 ≤ 2 * N + 1 := Finset.mem_range.mp hk
        simp only [g, h]
        have h2n : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
        rw [h2n, ← hw2_cast, qBinom_pascal₂ hq0 hq1 (Nat.succ_pos k) hk2]
        simp only [hw2_cast, Nat.succ_eq_add_one, Nat.add_sub_cancel]
        have heq1 : ((k : ℤ) - (N : ℤ)) = (((k + 1 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)) := by
          push_cast; ring
        have hz2 : z ^ (((k + 1 : ℕ) : ℤ) - (N : ℤ)) * z⁻¹ =
            z ^ (((k + 1 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)) := by
          rw [← zpow_neg_one, ← zpow_add₀ hz]; congr 1; push_cast; ring
        have he := natAbs_sq_add_step2 N (k + 1)
        have hpow : (w : ℂ) ^ (((k + 1 : ℕ) : ℤ) - (N : ℤ)).natAbs ^ 2 * (w : ℂ) ^ (2 * N + 1) =
            (w : ℂ) ^ (((k + 1 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)).natAbs ^ 2 *
              ((w : ℂ) ^ 2) ^ (k + 1) := by
          rw [← pow_add, ← pow_mul, ← pow_add, add_comm, he]
        calc
          (w : ℂ) ^ ((k : ℤ) - (N : ℤ)).natAbs ^ 2 * qBinom ((w : ℂ) ^ 2) (2 * N + 1) k *
              z ^ ((k : ℤ) - (N : ℤ)) +
            (w : ℂ) ^ (((k + 1 : ℕ) : ℤ) - (N : ℤ)).natAbs ^ 2 *
              qBinom ((w : ℂ) ^ 2) (2 * N + 1) (k + 1) * z ^ (((k + 1 : ℕ) : ℤ) - (N : ℤ)) *
              ((w : ℂ) ^ (2 * N + 1) * z⁻¹)
              = (w : ℂ) ^ (((k + 1 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)).natAbs ^ 2 *
                  qBinom ((w : ℂ) ^ 2) (2 * N + 1) k *
                  z ^ (((k + 1 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)) +
                ((w : ℂ) ^ (((k + 1 : ℕ) : ℤ) - (N : ℤ)).natAbs ^ 2 * (w : ℂ) ^ (2 * N + 1)) *
                  qBinom ((w : ℂ) ^ 2) (2 * N + 1) (k + 1) *
                  (z ^ (((k + 1 : ℕ) : ℤ) - (N : ℤ)) * z⁻¹) := by
                rw [heq1]; ring
          _ = _ := by rw [hpow, hz2]; ring
      calc
        ∑ k ∈ Finset.range (2 * N + 1), g k + g (2 * N + 1) +
            (∑ k ∈ Finset.range (2 * N + 1), g (k + 1) * ((w : ℂ) ^ (2 * N + 1) * z⁻¹) +
              g 0 * ((w : ℂ) ^ (2 * N + 1) * z⁻¹))
            = (∑ k ∈ Finset.range (2 * N + 1), g k +
                ∑ k ∈ Finset.range (2 * N + 1), g (k + 1) * ((w : ℂ) ^ (2 * N + 1) * z⁻¹)) +
              g (2 * N + 1) + g 0 * ((w : ℂ) ^ (2 * N + 1) * z⁻¹) := by ring
        _ = (∑ k ∈ Finset.range (2 * N + 1), h (k + 1) + h (2 * N + 2)) + h 0 := by
              rw [hmid, htop, hbot]
    rw [← mul_assoc, hstep1, hstep2]

lemma summable_pow_natAbs_sq_mul_zpow {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) {z : ℂ} (hz : z ≠ 0) :
    Summable fun m : ℤ => w ^ (m.natAbs ^ 2) * ‖z‖ ^ m := by
  have hlog : Real.log w < 0 := Real.log_neg hw0 hw1
  set t : ℝ := -Real.log w / Real.pi
  have ht : 0 < t := div_pos (neg_pos.mpr hlog) Real.pi_pos
  set y : ℝ := -Real.log ‖z‖ / (2 * Real.pi)
  have hsum := ((summable_jacobiTheta₂_term_iff (Complex.I * (y : ℂ)) (Complex.I * (t : ℂ))).mpr
    (by simpa using ht)).norm
  refine hsum.congr fun m => ?_
  rw [norm_jacobiTheta₂_term]
  have h1 : (Complex.I * (t : ℂ)).im = t := by simp
  have h2 : (Complex.I * (y : ℂ)).im = y := by simp
  rw [h1, h2]
  have h3 : -Real.pi * (m : ℝ) ^ 2 * t - 2 * Real.pi * (m : ℝ) * y =
      (m.natAbs ^ 2 : ℕ) * Real.log w + (m : ℤ) * Real.log ‖z‖ := by
    simp only [t, y, Nat.cast_pow]
    have hsq : ((m.natAbs : ℝ) ^ 2) = (m : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
    rw [hsq]
    field_simp [Real.pi_ne_zero]
    ring
  rw [h3, Real.exp_add, Real.exp_nat_mul, Real.exp_log hw0,
    mul_comm (m : ℝ), ← Real.rpow_def_of_pos (norm_pos_iff.mpr hz), Real.rpow_intCast]

lemma jacobi_triple_product_hasProd {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) {z : ℂ} (hz : z ≠ 0) :
    HasProd
      (fun n : ℕ =>
        (1 - (w : ℂ) ^ (2 * (n + 1))) *
          (1 + (w : ℂ) ^ (2 * n + 1) * z) * (1 + (w : ℂ) ^ (2 * n + 1) * z⁻¹))
      (∑' m : ℤ, (w : ℂ) ^ (m.natAbs ^ 2) * z ^ m) := by
  have hq0 : 0 ≤ w ^ 2 := sq_nonneg w
  have hq1 : w ^ 2 < 1 := by nlinarith
  have hw2_cast : ((w ^ 2 : ℝ) : ℂ) = (w : ℂ) ^ 2 := by push_cast; rfl
  -- Multipliability of the infinite product
  have hmult : Multipliable fun n : ℕ =>
      (1 - (w : ℂ) ^ (2 * (n + 1))) *
        (1 + (w : ℂ) ^ (2 * n + 1) * z) * (1 + (w : ℂ) ^ (2 * n + 1) * z⁻¹) := by
    have hgeom : Summable fun n : ℕ => (w : ℂ) ^ n := by
      refine Summable.of_norm ?_
      simpa [Complex.norm_real, Real.norm_of_nonneg hw0.le] using
        summable_geometric_of_lt_one hw0.le hw1
    have h1 : Multipliable fun n : ℕ => 1 + (-(w : ℂ) ^ (2 * (n + 1))) := by
      refine Complex.multipliable_one_add_of_summable ?_
      refine Summable.neg ?_
      exact hgeom.comp_injective fun a b h => by omega
    have h2 : Multipliable fun n : ℕ => 1 + (w : ℂ) ^ (2 * n + 1) * z := by
      refine Complex.multipliable_one_add_of_summable ?_
      exact (hgeom.comp_injective fun a b h => by omega).mul_right z
    have h3 : Multipliable fun n : ℕ => 1 + (w : ℂ) ^ (2 * n + 1) * z⁻¹ := by
      refine Complex.multipliable_one_add_of_summable ?_
      exact (hgeom.comp_injective fun a b h => by omega).mul_right z⁻¹
    have h12 := h1.mul h2
    have h123 := h12.mul h3
    simpa [sub_eq_add_neg] using h123
  rw [hmult.hasProd_iff_tendsto_nat]
  -- Obtain positive limit A of qPochR (w^2)
  obtain ⟨A, hA_pos, hA_le, hA_tend⟩ := qPochR_tendsto_pos hq0 hq1
  have hA_tendC : Tendsto (fun N => qPoch ((w : ℂ) ^ 2) N) atTop (𝓝 (A : ℂ)) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hA_tend
    simpa [Function.comp_def, qPoch_ofReal, hw2_cast] using h
  -- Rewrite the N-th partial product as an infinite sum over Z supported on [-N, N]
  let coeff : ℕ → ℤ → ℂ := fun N m =>
    if m.natAbs ≤ N then
      (w : ℂ) ^ (m.natAbs ^ 2) * z ^ m *
        (qPoch ((w : ℂ) ^ 2) N * qBinom ((w : ℂ) ^ 2) (2 * N) (N + m).toNat)
    else 0
  have hpart : ∀ N : ℕ,
      ∏ n ∈ Finset.range N,
        (1 - (w : ℂ) ^ (2 * (n + 1))) *
          (1 + (w : ℂ) ^ (2 * n + 1) * z) * (1 + (w : ℂ) ^ (2 * n + 1) * z⁻¹) =
      ∑' m : ℤ, coeff N m := by
    intro N
    have hprod_split :
        ∏ n ∈ Finset.range N,
          (1 - (w : ℂ) ^ (2 * (n + 1))) *
            (1 + (w : ℂ) ^ (2 * n + 1) * z) * (1 + (w : ℂ) ^ (2 * n + 1) * z⁻¹) =
        qPoch ((w : ℂ) ^ 2) N *
          ∏ n ∈ Finset.range N,
            (1 + (w : ℂ) ^ (2 * n + 1) * z) * (1 + (w : ℂ) ^ (2 * n + 1) * z⁻¹) := by
      simp_rw [mul_assoc, Finset.prod_mul_distrib, qPoch, ← pow_mul]
    rw [hprod_split, finite_jacobi_triple_product hw0 hw1 hz N, Finset.mul_sum]
    rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ))]
    · refine Finset.sum_nbij (fun k : ℕ => (k : ℤ) - (N : ℤ)) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      · intro a _ b _ h
        dsimp at h; omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        refine ⟨(N + m).toNat, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_range]; omega
        · dsimp; omega
      · intro k hk
        rw [Finset.mem_range] at hk
        have habs : ((k : ℤ) - (N : ℤ)).natAbs ≤ N := by omega
        have hto : ((N : ℤ) + ((k : ℤ) - (N : ℤ))).toNat = k := by omega
        simp only [coeff, if_pos habs, hto]
        ring
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have : ¬ m.natAbs ≤ N := by omega
      simp [coeff, this]
  simp_rw [hpart]
  -- Dominated convergence on Z
  have hbound_sum : Summable fun m : ℤ => (w ^ (m.natAbs ^ 2) * ‖z‖ ^ m) * (A ^ 2)⁻¹ :=
    (summable_pow_natAbs_sq_mul_zpow hw0 hw1 hz).mul_right _
  refine tendsto_tsum_of_dominated_convergence hbound_sum ?_ ?_
  · intro m
    have h_ev : ∀ᶠ N : ℕ in atTop, m.natAbs ≤ N := Filter.eventually_atTop.mpr ⟨m.natAbs, fun _ h => h⟩
    have h2N_nat : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun N hN => by omega⟩
    have h2N : Tendsto (fun N => qPoch ((w : ℂ) ^ 2) (2 * N)) atTop (𝓝 (A : ℂ)) :=
      hA_tendC.comp h2N_nat
    have hadd : Tendsto (fun N : ℕ => (N + m).toNat) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b + m.natAbs, fun N hN => by omega⟩
    have hsub : Tendsto (fun N : ℕ => (N - m).toNat) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b + m.natAbs, fun N hN => by omega⟩
    have h1 := hA_tendC.comp hadd
    have h2 := hA_tendC.comp hsub
    have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
    have hratio : Tendsto
        (fun N => qPoch ((w : ℂ) ^ 2) N * qPoch ((w : ℂ) ^ 2) (2 * N) /
          (qPoch ((w : ℂ) ^ 2) (N + m).toNat * qPoch ((w : ℂ) ^ 2) (N - m).toNat))
        atTop (𝓝 1) := by
      have hnum := hA_tendC.mul h2N
      have hden := h1.mul h2
      have hdiv := hnum.div hden (mul_ne_zero hA_ne hA_ne)
      rw [div_self (mul_ne_zero hA_ne hA_ne)] at hdiv
      exact hdiv
    have hmul := (tendsto_const_nhds (x := (w : ℂ) ^ (m.natAbs ^ 2) * z ^ m)).mul hratio
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [h_ev] with N hN
    have hle : (N + m).toNat ≤ 2 * N := by omega
    have hdiff : 2 * N - (N + m).toNat = (N - m).toNat := by omega
    simp only [coeff, if_pos hN, qBinom, if_pos hle, hdiff]
    ring
  · refine Filter.Eventually.of_forall fun N m => ?_
    by_cases hN : m.natAbs ≤ N
    · have hle : (N + m).toNat ≤ 2 * N := by omega
      have hdiff : 2 * N - (N + m).toNat = (N - m).toNat := by omega
      simp only [coeff, if_pos hN, qBinom, if_pos hle, hdiff]
      rw [norm_mul, norm_mul, norm_pow, norm_zpow, Complex.norm_real,
        Real.norm_of_nonneg hw0.le, norm_mul, norm_div, norm_mul]
      simp only [← hw2_cast, ← qPoch_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (qPochR_pos hq0 hq1 _).le]
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (pow_nonneg hw0.le _) (zpow_nonneg (norm_nonneg _) _))
      have hnum : qPochR (w ^ 2) N * qPochR (w ^ 2) (2 * N) ≤ 1 := by
        nlinarith [qPochR_le_one hq0 hq1 N, qPochR_le_one hq0 hq1 (2 * N),
          qPochR_pos hq0 hq1 N, qPochR_pos hq0 hq1 (2 * N)]
      have hden : A ^ 2 ≤ qPochR (w ^ 2) (N + m).toNat * qPochR (w ^ 2) (N - m).toNat := by
        nlinarith [hA_le (N + m).toNat, hA_le (N - m).toNat, hA_pos]
      rw [mul_div_assoc', ← one_div]
      calc
        qPochR (w ^ 2) N * qPochR (w ^ 2) (2 * N) /
            (qPochR (w ^ 2) (N + m).toNat * qPochR (w ^ 2) (N - m).toNat)
            ≤ 1 / (qPochR (w ^ 2) (N + m).toNat * qPochR (w ^ 2) (N - m).toNat) := by
              exact div_le_div_of_nonneg_right hnum
                (mul_nonneg (qPochR_pos hq0 hq1 _).le (qPochR_pos hq0 hq1 _).le)
        _ ≤ 1 / A ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hA_pos) hden
    · simp only [coeff, if_neg hN, norm_zero]
      exact mul_nonneg (mul_nonneg (pow_nonneg hw0.le _) (zpow_nonneg (norm_nonneg _) _))
        (inv_nonneg.mpr (sq_nonneg A))

/-! ### Section 2A: The four Jacobi theta functions, product formulas, positivity, and derivative at 0 -/

noncomputable def th3 (u τ : ℂ) : ℂ := jacobiTheta₂ u τ
noncomputable def th4 (u τ : ℂ) : ℂ := jacobiTheta₂ (u + 1 / 2) τ
noncomputable def th2 (u τ : ℂ) : ℂ :=
  cexp (π * I * τ / 4 + π * I * u) * jacobiTheta₂ (u + τ / 2) τ
noncomputable def th1 (u τ : ℂ) : ℂ :=
  -I * cexp (π * I * τ / 4 + π * I * u) * jacobiTheta₂ (u + 1 / 2 + τ / 2) τ

noncomputable def th00 (τ : ℂ) : ℂ := th3 0 τ
noncomputable def th01 (τ : ℂ) : ℂ := th4 0 τ
noncomputable def th10 (τ : ℂ) : ℂ := th2 0 τ

lemma cexp_pi_I_mul_natAbs_sq (t : ℝ) (m : ℤ) :
    cexp (π * I * (m : ℂ) ^ 2 * (I * (t : ℂ))) = ((Real.exp (-π * t) : ℝ) : ℂ) ^ (m.natAbs ^ 2) := by
  rw [Complex.ofReal_exp, ← Complex.exp_nat_mul]
  congr 1
  have hsq : ((m.natAbs ^ 2 : ℕ) : ℂ) = (m : ℂ) ^ 2 := by
    rw [Nat.cast_pow, ← Int.cast_natCast, Int.natCast_natAbs, ← Int.cast_pow, sq_abs, Int.cast_pow]
  rw [hsq]
  push_cast
  ring_nf
  simp only [I_sq]
  ring

lemma jacobiTheta₂_term_I_mul (u : ℝ) (t : ℝ) (m : ℤ) :
    jacobiTheta₂_term m (u : ℂ) (I * (t : ℂ)) =
      ((Real.exp (-π * t) : ℝ) : ℂ) ^ (m.natAbs ^ 2) * cexp (2 * π * I * (u : ℂ)) ^ m := by
  rw [jacobiTheta₂_term, Complex.exp_add, cexp_pi_I_mul_natAbs_sq, ← Complex.exp_int_mul, mul_comm]
  congr 2
  ring

lemma theta00_eq_th00_I_mul {t : ℝ} (ht : 0 < t) :
    theta00 (Real.exp (-π * t) : ℂ) = th00 (I * (t : ℂ)) := by
  set w : ℝ := Real.exp (-π * t)
  have hw0 : 0 < w := Real.exp_pos _
  have hw1 : w < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hp := jacobi_triple_product_hasProd hw0 hw1 one_ne_zero
  have hprod : theta00 (w : ℂ) = ∑' m : ℤ, (w : ℂ) ^ (m.natAbs ^ 2) * (1 : ℂ) ^ m := by
    rw [theta00]
    refine HasProd.tprod_eq ?_
    refine hp.congr_fun fun n => ?_
    ring
  rw [hprod, th00, th3, jacobiTheta₂]
  refine tsum_congr fun m => ?_
  have h := jacobiTheta₂_term_I_mul 0 t m
  simpa [w] using h.symm

lemma theta01_eq_th01_I_mul {t : ℝ} (ht : 0 < t) :
    theta01 (Real.exp (-π * t) : ℂ) = th01 (I * (t : ℂ)) := by
  set w : ℝ := Real.exp (-π * t)
  have hw0 : 0 < w := Real.exp_pos _
  have hw1 : w < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hp := jacobi_triple_product_hasProd hw0 hw1 (neg_ne_zero.mpr one_ne_zero)
  have hprod : theta01 (w : ℂ) = ∑' m : ℤ, (w : ℂ) ^ (m.natAbs ^ 2) * (-1 : ℂ) ^ m := by
    rw [theta01]
    refine HasProd.tprod_eq ?_
    refine hp.congr_fun fun n => ?_
    ring
  rw [hprod, th01, th4, jacobiTheta₂]
  refine tsum_congr fun m => ?_
  rw [zero_add]
  have h := jacobiTheta₂_term_I_mul (1 / 2) t m
  have hexp : cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
    have : 2 * π * I * ((1 / 2 : ℝ) : ℂ) = π * I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  rw [hexp] at h
  simpa [w] using h.symm

lemma theta00_pow_eq_th00 {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : 0 < m) :
    theta00 ((Real.exp (-π * t) : ℂ) ^ m) = th00 ((m : ℂ) * (I * (t : ℂ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) * t := mul_pos (Nat.cast_pos.mpr hm) ht
  have hpow : ((Real.exp (-π * t) : ℂ) ^ m) = (Real.exp (-π * ((m : ℝ) * t)) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2; ring
  have htau : I * (((m : ℝ) * t : ℝ) : ℂ) = (m : ℂ) * (I * (t : ℂ)) := by push_cast; ring
  rw [hpow, theta00_eq_th00_I_mul hm_pos, htau]

lemma theta01_pow_eq_th01 {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : 0 < m) :
    theta01 ((Real.exp (-π * t) : ℂ) ^ m) = th01 ((m : ℂ) * (I * (t : ℂ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) * t := mul_pos (Nat.cast_pos.mpr hm) ht
  have hpow : ((Real.exp (-π * t) : ℂ) ^ m) = (Real.exp (-π * ((m : ℝ) * t)) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2; ring
  have htau : I * (((m : ℝ) * t : ℝ) : ℂ) = (m : ℂ) * (I * (t : ℂ)) := by push_cast; ring
  rw [hpow, theta01_eq_th01_I_mul hm_pos, htau]

lemma th2_eq_tsum (u τ : ℂ) :
    th2 u τ = ∑' m : ℤ, cexp (2 * π * I * ((m : ℂ) + 1 / 2) * u + π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ) := by
  rw [th2, jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1; ring

lemma th1_eq_tsum (u τ : ℂ) :
    th1 u τ = ∑' m : ℤ,
      -I * (-1 : ℂ) ^ m * cexp (2 * π * I * ((m : ℂ) + 1 / 2) * u + π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ) := by
  rw [th1, jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [jacobiTheta₂_term, mul_assoc, ← Complex.exp_add]
  have h1 : π * I * τ / 4 + π * I * u + (2 * π * I * (m : ℂ) * (u + 1 / 2 + τ / 2) + π * I * (m : ℂ) ^ 2 * τ) =
      (m : ℂ) * (π * I) + (2 * π * I * ((m : ℂ) + 1 / 2) * u + π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ) := by ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  ring

lemma neg_one_zpow_inv (m : ℤ) : ((-1 : ℂ) ^ m)⁻¹ = (-1 : ℂ) ^ m := by
  rw [← zpow_neg]
  have h1 : (-1 : ℂ) ^ (-m) * (-1 : ℂ) ^ m = 1 := by
    rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]; simp
  have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
    have : m + m = 2 * m := by omega
    rw [this, zpow_mul]; norm_num
  calc (-1 : ℂ) ^ (-m) = (-1 : ℂ) ^ (-m) * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) := by rw [hsq, mul_one]
    _ = ((-1 : ℂ) ^ (-m) * (-1 : ℂ) ^ m) * (-1 : ℂ) ^ m := by ring
    _ = (-1 : ℂ) ^ m := by rw [h1, one_mul]

lemma th1_neg (u τ : ℂ) : th1 (-u) τ = -th1 u τ := by
  rw [th1_eq_tsum, th1_eq_tsum, ← tsum_neg]
  rw [← (Equiv.neg ℤ).tsum_eq, ← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  simp only [Equiv.coe_addRight, Equiv.neg_apply]
  have harg : 2 * π * I * ((-(m + 1) : ℤ) + 1 / 2) * -u + π * I * ((-(m + 1) : ℤ) + 1 / 2) ^ 2 * τ =
      2 * π * I * ((m : ℂ) + 1 / 2) * u + π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ := by
    push_cast; ring
  have hsign : (-1 : ℂ) ^ (-(m + 1 : ℤ)) = -(-1 : ℂ) ^ m := by
    have h1 : -(m + 1 : ℤ) = (-m) - 1 := by omega
    rw [h1, zpow_sub_one₀ (neg_ne_zero.mpr one_ne_zero), zpow_neg, neg_one_zpow_inv]
    ring
  rw [harg, hsign]
  ring

lemma th1_zero (τ : ℂ) : th1 0 τ = 0 := by
  have h := th1_neg 0 τ
  rw [neg_zero] at h
  have : (2 : ℂ) * th1 0 τ = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

lemma th1_half (τ : ℂ) : th1 (1 / 2) τ = th10 τ := by
  rw [th1_eq_tsum, th10, th2_eq_tsum]
  refine tsum_congr fun m => ?_
  have h1 : 2 * π * I * ((m : ℂ) + 1 / 2) * (1 / 2) + π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ =
      (m : ℂ) * (π * I) + ((π : ℂ) / 2 * I) + (2 * π * I * ((m : ℂ) + 1 / 2) * 0 + π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ) := by
    ring
  rw [h1, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I,
    Complex.exp_pi_div_two_mul_I]
  have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
    have : m + m = 2 * m := by omega
    rw [this, zpow_mul]; norm_num
  calc
    -I * (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m * I * cexp _)
        = (-I * I) * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * cexp _ := by ring
    _ = cexp _ := by rw [hsq]; simp

lemma th2_half (τ : ℂ) : th2 (1 / 2) τ = 0 := by
  have hneg : th2 (1 / 2) τ = -th2 (1 / 2) τ := by
    rw [th2_eq_tsum, ← tsum_neg]
    rw [← (Equiv.neg ℤ).tsum_eq, ← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun m => ?_
    simp only [Equiv.coe_addRight, Equiv.neg_apply]
    have h1 : 2 * π * I * ((-(m + 1 : ℤ) : ℤ) + 1 / 2) * (1 / 2) +
        π * I * ((-(m + 1 : ℤ) : ℤ) + 1 / 2) ^ 2 * τ =
        ((-(2 * m + 1) : ℤ) : ℂ) * (π * I) +
        (2 * π * I * ((m : ℂ) + 1 / 2) * (1 / 2) + π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ) := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hodd : (-1 : ℂ) ^ (-(2 * m + 1 : ℤ)) = -1 := by
      rw [zpow_neg, zpow_add_one₀ (neg_ne_zero.mpr one_ne_zero), zpow_mul]
      norm_num
    rw [hodd]; ring
  have : (2 : ℂ) * th2 (1 / 2) τ = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

lemma hasProd_real_pos {f : ℕ → ℝ} (hf_pos : ∀ n, 0 < f n)
    (hf_sum : Summable fun n => |f n - 1|) :
    ∃ L : ℝ, 0 < L ∧ HasProd f L := by
  have htend : Tendsto (fun n => |f n - 1|) atTop (𝓝 0) := hf_sum.tendsto_atTop_zero
  have h_ev : ∀ᶠ n in atTop, |f n - 1| ≤ 1 / 2 := by
    have hball : Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds (0 : ℝ) (by norm_num)
    filter_upwards [htend.eventually hball] with n hn
    rw [Real.dist_eq, sub_zero, abs_abs] at hn
    exact hn.le
  have hlog : Summable fun n => Real.log (f n) := by
    refine Summable.of_norm_bounded_eventually (hf_sum.mul_left 2) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h_ev] with n hn
    rw [Real.norm_eq_abs]
    have h1 : 1 / 2 ≤ f n := by linarith [(abs_le.mp hn).1]
    have hup : Real.log (f n) ≤ f n - 1 := Real.log_le_sub_one_of_pos (hf_pos n)
    have hlo : 1 - (f n)⁻¹ ≤ Real.log (f n) := Real.one_sub_inv_le_log_of_pos (hf_pos n)
    have hinv : (f n)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (hf_pos n) zero_lt_two]
      linarith
    have hlo2 : -2 * |f n - 1| ≤ Real.log (f n) := by
      have hdiff : (f n)⁻¹ - 1 = (1 - f n) / f n := by field_simp [(hf_pos n).ne']
      have hle : (1 - f n) / f n ≤ 2 * |f n - 1| := by
        rw [div_eq_mul_inv]
        calc
          (1 - f n) * (f n)⁻¹ ≤ |f n - 1| * (f n)⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (hf_pos n).le)
            have : 1 - f n = -(f n - 1) := by ring
            rw [this]; exact neg_le_abs _
          _ ≤ |f n - 1| * 2 := mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
          _ = 2 * |f n - 1| := by ring
      linarith
    have hup2 : Real.log (f n) ≤ 2 * |f n - 1| := by
      have : f n - 1 ≤ |f n - 1| := le_abs_self _
      linarith [abs_nonneg (f n - 1)]
    exact abs_le.mpr ⟨by linarith, hup2⟩
  refine ⟨Real.exp (∑' n, Real.log (f n)), Real.exp_pos _, ?_⟩
  refine hlog.hasSum.rexp.congr_fun fun n => (Real.exp_log (hf_pos n)).symm

lemma one_add_cos_factor (r u : ℝ) :
    (1 + (r : ℂ) * cexp (2 * π * I * (u : ℂ))) * (1 + (r : ℂ) * (cexp (2 * π * I * (u : ℂ)))⁻¹) =
      ((1 + 2 * r * Real.cos (2 * π * u) + r ^ 2 : ℝ) : ℂ) := by
  have hcos : cexp (2 * π * I * (u : ℂ)) + (cexp (2 * π * I * (u : ℂ)))⁻¹ =
      ((2 * Real.cos (2 * π * u) : ℝ) : ℂ) := by
    rw [← Complex.exp_neg]
    have h1 : 2 * π * I * (u : ℂ) = ((2 * π * u : ℝ) : ℂ) * I := by push_cast; ring
    rw [h1]
    conv_rhs => rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    ring
  have hmul : cexp (2 * π * I * (u : ℂ)) * (cexp (2 * π * I * (u : ℂ)))⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.exp_ne_zero _)
  push_cast at hcos ⊢
  linear_combination (r : ℂ) * hcos + (r : ℂ) ^ 2 * hmul

lemma one_sub_cos_factor (r u : ℝ) :
    (1 - (r : ℂ) * cexp (2 * π * I * (u : ℂ))) * (1 - (r : ℂ) * (cexp (2 * π * I * (u : ℂ)))⁻¹) =
      ((1 - 2 * r * Real.cos (2 * π * u) + r ^ 2 : ℝ) : ℂ) := by
  have h := one_add_cos_factor (-r) u
  push_cast at h ⊢
  linear_combination h

lemma th3_real_pos {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ∃ r : ℝ, 0 < r ∧ th3 (u : ℂ) (I * (t : ℂ)) = (r : ℂ) := by
  set w : ℝ := Real.exp (-π * t)
  have hw0 : 0 < w := Real.exp_pos _
  have hw1 : w < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  let f : ℕ → ℝ := fun n =>
    (1 - w ^ (2 * (n + 1))) * (1 + 2 * w ^ (2 * n + 1) * Real.cos (2 * π * u) + (w ^ (2 * n + 1)) ^ 2)
  have hf_pos : ∀ n, 0 < f n := by
    intro n
    have h1 : 0 < 1 - w ^ (2 * (n + 1)) := by
      have : w ^ (2 * (n + 1)) < 1 := pow_lt_one₀ hw0.le hw1 (by omega)
      linarith
    have h2 : 0 < 1 + 2 * w ^ (2 * n + 1) * Real.cos (2 * π * u) + (w ^ (2 * n + 1)) ^ 2 := by
      have hcos : -1 ≤ Real.cos (2 * π * u) := Real.neg_one_le_cos _
      have hlt : w ^ (2 * n + 1) < 1 := pow_lt_one₀ hw0.le hw1 (by omega)
      have hpos : 0 < w ^ (2 * n + 1) := pow_pos hw0 _
      nlinarith [sq_nonneg (1 - w ^ (2 * n + 1))]
    exact mul_pos h1 h2
  have hf_sum : Summable fun n => |f n - 1| := by
    have hgeom : Summable fun n : ℕ => 7 * w ^ n :=
      (summable_geometric_of_lt_one hw0.le hw1).mul_left 7
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hgeom
    have hwn_le : w ^ (2 * n + 1) ≤ w ^ n := pow_le_pow_of_le_one hw0.le hw1.le (by omega)
    have hwn2_le : w ^ (2 * (n + 1)) ≤ w ^ n := pow_le_pow_of_le_one hw0.le hw1.le (by omega)
    have hwn_le1 : w ^ (2 * n + 1) ≤ 1 := pow_le_one₀ hw0.le hw1.le
    have hwn2_le1 : w ^ (2 * (n + 1)) ≤ 1 := pow_le_one₀ hw0.le hw1.le
    have hcos : |Real.cos (2 * π * u)| ≤ 1 := Real.abs_cos_le_one _
    have h1 : |2 * w ^ (2 * n + 1) * Real.cos (2 * π * u) + (w ^ (2 * n + 1)) ^ 2| ≤ 3 * w ^ n := by
      have ha : |2 * w ^ (2 * n + 1) * Real.cos (2 * π * u)| ≤ 2 * w ^ n := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (pow_pos hw0 _)]
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hwn_le zero_le_two) hcos (abs_nonneg _) (by positivity)
        linarith
      have hb : |(w ^ (2 * n + 1)) ^ 2| ≤ w ^ n := by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [pow_nonneg hw0.le (2 * n + 1)]
      linarith [abs_add_le (2 * w ^ (2 * n + 1) * Real.cos (2 * π * u)) ((w ^ (2 * n + 1)) ^ 2)]
    set a := w ^ (2 * (n + 1))
    set b := 2 * w ^ (2 * n + 1) * Real.cos (2 * π * u) + (w ^ (2 * n + 1)) ^ 2
    have hdiff : f n - 1 = b - a - a * b := by simp only [f, a, b]; ring
    rw [hdiff]
    have hab : |a * b| ≤ 3 * w ^ n := by
      rw [abs_mul, abs_of_pos (pow_pos hw0 _)]
      nlinarith [abs_nonneg b]
    have ha : |a| ≤ w ^ n := by rw [abs_of_pos (pow_pos hw0 _)]; exact hwn2_le
    have : |b - a - a * b| ≤ |b| + |a| + |a * b| := by
      calc |b - a - a * b| ≤ |b - a| + |a * b| := abs_sub _ _
        _ ≤ |b| + |a| + |a * b| := by linarith [abs_sub b a]
    linarith
  obtain ⟨L, hL_pos, hL_prod⟩ := hasProd_real_pos hf_pos hf_sum
  refine ⟨L, hL_pos, ?_⟩
  have hC_prod : HasProd (fun n => (f n : ℂ)) (L : ℂ) := by
    rw [HasProd] at hL_prod ⊢
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hL_prod
    simpa [Function.comp_def, Complex.ofReal_prod] using h
  have hjtp := jacobi_triple_product_hasProd hw0 hw1 (Complex.exp_ne_zero (2 * π * I * (u : ℂ)))
  have hcongr : (fun n => (f n : ℂ)) =
      fun n => (1 - (w : ℂ) ^ (2 * (n + 1))) *
        (1 + (w : ℂ) ^ (2 * n + 1) * cexp (2 * π * I * (u : ℂ))) *
        (1 + (w : ℂ) ^ (2 * n + 1) * (cexp (2 * π * I * (u : ℂ)))⁻¹) := by
    funext n
    have hc := one_add_cos_factor (w ^ (2 * n + 1)) u
    simp only [Complex.ofReal_pow] at hc
    simp only [f, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    conv_rhs => rw [mul_assoc, hc]
  rw [hcongr] at hC_prod
  have heq := hjtp.unique hC_prod
  rw [th3, jacobiTheta₂]
  have hsum : (∑' m : ℤ, jacobiTheta₂_term m (u : ℂ) (I * (t : ℂ))) =
      ∑' m : ℤ, (w : ℂ) ^ (m.natAbs ^ 2) * cexp (2 * π * I * (u : ℂ)) ^ m :=
    tsum_congr (jacobiTheta₂_term_I_mul u t)
  rw [hsum, heq]

lemma th4_real_pos {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ∃ r : ℝ, 0 < r ∧ th4 (u : ℂ) (I * (t : ℂ)) = (r : ℂ) := by
  have h := th3_real_pos ht (u + 1 / 2)
  simpa [th4, th3] using h

lemma th00_real_pos {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ th00 (I * (t : ℂ)) = (r : ℂ) := by
  simpa [th00] using th3_real_pos ht 0

lemma th01_real_pos {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ th01 (I * (t : ℂ)) = (r : ℂ) := by
  simpa [th01] using th4_real_pos ht 0

lemma th2_prod_formula {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ∃ P : ℝ, 0 < P ∧
      HasProd (fun n : ℕ =>
        (1 - Real.exp (-π * t) ^ (2 * (n + 1))) *
          (1 + 2 * Real.exp (-π * t) ^ (2 * (n + 1)) * Real.cos (2 * π * u) +
            (Real.exp (-π * t) ^ (2 * (n + 1))) ^ 2)) P ∧
      th2 (u : ℂ) (I * (t : ℂ)) = ((2 * Real.exp (-π * t / 4) * Real.cos (π * u) * P : ℝ) : ℂ) := by
  set w : ℝ := Real.exp (-π * t)
  have hw0 : 0 < w := Real.exp_pos _
  have hw1 : w < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  let f : ℕ → ℝ := fun n =>
    (1 - w ^ (2 * (n + 1))) *
      (1 + 2 * w ^ (2 * (n + 1)) * Real.cos (2 * π * u) + (w ^ (2 * (n + 1))) ^ 2)
  have hf_pos : ∀ n, 0 < f n := by
    intro n
    have h1 : 0 < 1 - w ^ (2 * (n + 1)) := by
      have : w ^ (2 * (n + 1)) < 1 := pow_lt_one₀ hw0.le hw1 (by omega)
      linarith
    have h2 : 0 < 1 + 2 * w ^ (2 * (n + 1)) * Real.cos (2 * π * u) + (w ^ (2 * (n + 1))) ^ 2 := by
      have hcos : -1 ≤ Real.cos (2 * π * u) := Real.neg_one_le_cos _
      have hlt : w ^ (2 * (n + 1)) < 1 := pow_lt_one₀ hw0.le hw1 (by omega)
      have hpos : 0 < w ^ (2 * (n + 1)) := pow_pos hw0 _
      nlinarith [sq_nonneg (1 - w ^ (2 * (n + 1)))]
    exact mul_pos h1 h2
  have hf_sum : Summable fun n => |f n - 1| := by
    have hgeom : Summable fun n : ℕ => 7 * w ^ n :=
      (summable_geometric_of_lt_one hw0.le hw1).mul_left 7
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hgeom
    have hwn2_le : w ^ (2 * (n + 1)) ≤ w ^ n := pow_le_pow_of_le_one hw0.le hw1.le (by omega)
    have hwn2_le1 : w ^ (2 * (n + 1)) ≤ 1 := pow_le_one₀ hw0.le hw1.le
    have hcos : |Real.cos (2 * π * u)| ≤ 1 := Real.abs_cos_le_one _
    set a := w ^ (2 * (n + 1))
    set b := 2 * a * Real.cos (2 * π * u) + a ^ 2
    have h1 : |b| ≤ 3 * w ^ n := by
      have ha : |2 * a * Real.cos (2 * π * u)| ≤ 2 * w ^ n := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (pow_pos hw0 _)]
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hwn2_le zero_le_two) hcos (abs_nonneg _) (by positivity)
        linarith
      have hb : |a ^ 2| ≤ w ^ n := by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [pow_nonneg hw0.le (2 * (n + 1))]
      linarith [abs_add_le (2 * a * Real.cos (2 * π * u)) (a ^ 2)]
    have hdiff : f n - 1 = b - a - a * b := by simp only [f, a, b]; ring
    rw [hdiff]
    have hab : |a * b| ≤ 3 * w ^ n := by
      rw [abs_mul, abs_of_pos (pow_pos hw0 _)]
      nlinarith [abs_nonneg b]
    have ha : |a| ≤ w ^ n := by rw [abs_of_pos (pow_pos hw0 _)]; exact hwn2_le
    have : |b - a - a * b| ≤ |b| + |a| + |a * b| := by
      calc |b - a - a * b| ≤ |b - a| + |a * b| := abs_sub _ _
        _ ≤ |b| + |a| + |a * b| := by linarith [abs_sub b a]
    linarith
  obtain ⟨P, hP_pos, hP_prod⟩ := hasProd_real_pos hf_pos hf_sum
  refine ⟨P, hP_pos, hP_prod, ?_⟩
  -- Apply Jacobi triple product at z = w * exp(2 * pi * I * u)
  set z : ℂ := (w : ℂ) * cexp (2 * π * I * (u : ℂ))
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hw0.ne') (Complex.exp_ne_zero _)
  have hjtp := (jacobi_triple_product_hasProd hw0 hw1 hz).tendsto_prod_nat
  -- Express jacobiTheta₂ (u + I*t/2) (I*t) as ∑' m, w^(m^2) * z^m
  have hsum : jacobiTheta₂ ((u : ℂ) + I * (t : ℂ) / 2) (I * (t : ℂ)) =
      ∑' m : ℤ, (w : ℂ) ^ (m.natAbs ^ 2) * z ^ m := by
    rw [jacobiTheta₂]
    refine tsum_congr fun m => ?_
    rw [jacobiTheta₂_term, Complex.exp_add, cexp_pi_I_mul_natAbs_sq, mul_comm]
    congr 1
    rw [mul_zpow, ← Complex.exp_int_mul, show (w : ℂ) = cexp (-((π * t : ℝ) : ℂ)) by
      rw [show (w : ℂ) = ((Real.exp (-π * t) : ℝ) : ℂ) from rfl, Complex.ofReal_exp]
      congr 1; push_cast; ring, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1; push_cast; ring_nf; simp only [I_sq]; ring
  -- Relate N-th partial product of hjtp to (1 + exp(-2*pi*I*u)) * ∏_{n < N-1} f n
  have hpart : ∀ N : ℕ,
      ∏ n ∈ Finset.range (N + 1),
        (1 - (w : ℂ) ^ (2 * (n + 1))) *
          (1 + (w : ℂ) ^ (2 * n + 1) * z) * (1 + (w : ℂ) ^ (2 * n + 1) * z⁻¹) =
      (1 + (cexp (2 * π * I * (u : ℂ)))⁻¹) *
        (1 - (w : ℂ) ^ (2 * (N + 1))) * (1 + (w : ℂ) ^ (2 * (N + 1)) * cexp (2 * π * I * (u : ℂ))) *
        ∏ n ∈ Finset.range N, (f n : ℂ) := by
    intro N
    have hsplit :
        ∏ n ∈ Finset.range (N + 1),
          (1 - (w : ℂ) ^ (2 * (n + 1))) *
            (1 + (w : ℂ) ^ (2 * n + 1) * z) * (1 + (w : ℂ) ^ (2 * n + 1) * z⁻¹) =
        (∏ n ∈ Finset.range (N + 1), (1 - (w : ℂ) ^ (2 * (n + 1)))) *
          (∏ n ∈ Finset.range (N + 1), (1 + (w : ℂ) ^ (2 * n + 1) * z)) *
          (∏ n ∈ Finset.range (N + 1), (1 + (w : ℂ) ^ (2 * n + 1) * z⁻¹)) := by
      simp_rw [Finset.prod_mul_distrib]
    rw [hsplit, Finset.prod_range_succ (fun n => 1 - (w : ℂ) ^ (2 * (n + 1))) N,
      Finset.prod_range_succ (fun n => 1 + (w : ℂ) ^ (2 * n + 1) * z) N,
      Finset.prod_range_succ' (fun n => 1 + (w : ℂ) ^ (2 * n + 1) * z⁻¹) N]
    have h0 : 1 + (w : ℂ) ^ (2 * 0 + 1) * z⁻¹ = 1 + (cexp (2 * π * I * (u : ℂ)))⁻¹ := by
      simp only [z, mul_inv, mul_zero, zero_add, pow_one]
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hw0.ne'), one_mul]
    have htop : 1 + (w : ℂ) ^ (2 * N + 1) * z =
        1 + (w : ℂ) ^ (2 * (N + 1)) * cexp (2 * π * I * (u : ℂ)) := by
      simp only [z, ← mul_assoc, ← pow_succ]
      congr 2
    have hmid :
        (∏ n ∈ Finset.range N, (1 - (w : ℂ) ^ (2 * (n + 1)))) *
          (∏ n ∈ Finset.range N, (1 + (w : ℂ) ^ (2 * n + 1) * z)) *
          (∏ n ∈ Finset.range N, (1 + (w : ℂ) ^ (2 * (n + 1) + 1) * z⁻¹)) =
        ∏ n ∈ Finset.range N, (f n : ℂ) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n _ => ?_
      have ha : (w : ℂ) ^ (2 * n + 1) * z = (w : ℂ) ^ (2 * (n + 1)) * cexp (2 * π * I * (u : ℂ)) := by
        simp only [z, ← mul_assoc, ← pow_succ]
        congr 2
      have hb : (w : ℂ) ^ (2 * (n + 1) + 1) * z⁻¹ =
          (w : ℂ) ^ (2 * (n + 1)) * (cexp (2 * π * I * (u : ℂ)))⁻¹ := by
        simp only [z, mul_inv]
        rw [pow_succ, mul_assoc, ← mul_assoc (w : ℂ) (w : ℂ)⁻¹,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hw0.ne'), one_mul]
      rw [ha, hb, mul_assoc]
      have hc := one_add_cos_factor (w ^ (2 * (n + 1))) u
      simp only [Complex.ofReal_pow] at hc
      rw [hc]
      simp [f]
    rw [h0, htop]
    calc
      (∏ n ∈ Finset.range N, (1 - (w : ℂ) ^ (2 * (n + 1)))) * (1 - (w : ℂ) ^ (2 * (N + 1))) *
          ((∏ n ∈ Finset.range N, (1 + (w : ℂ) ^ (2 * n + 1) * z)) *
            (1 + (w : ℂ) ^ (2 * (N + 1)) * cexp (2 * π * I * (u : ℂ)))) *
          ((∏ n ∈ Finset.range N, (1 + (w : ℂ) ^ (2 * (n + 1) + 1) * z⁻¹)) *
            (1 + (cexp (2 * π * I * (u : ℂ)))⁻¹))
          = (1 + (cexp (2 * π * I * (u : ℂ)))⁻¹) * (1 - (w : ℂ) ^ (2 * (N + 1))) *
              (1 + (w : ℂ) ^ (2 * (N + 1)) * cexp (2 * π * I * (u : ℂ))) *
              ((∏ n ∈ Finset.range N, (1 - (w : ℂ) ^ (2 * (n + 1)))) *
                (∏ n ∈ Finset.range N, (1 + (w : ℂ) ^ (2 * n + 1) * z)) *
                (∏ n ∈ Finset.range N, (1 + (w : ℂ) ^ (2 * (n + 1) + 1) * z⁻¹))) := by ring
      _ = _ := by rw [hmid]
  have hjtp_shift := hjtp.comp (tendsto_add_atTop_nat 1)
  have hP_tendC : Tendsto (fun N => ∏ n ∈ Finset.range N, (f n : ℂ)) atTop (𝓝 (P : ℂ)) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hP_prod.tendsto_prod_nat
    simpa [Function.comp_def, Complex.ofReal_prod] using h
  have hw_tend : Tendsto (fun N : ℕ => (w : ℂ) ^ (2 * (N + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (w : ℂ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by simpa [Complex.norm_real, Real.norm_of_nonneg hw0.le] using hw1)
    exact h1.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun N hN => by omega⟩)
  have hlim_rhs : Tendsto (fun N : ℕ =>
      (1 + (cexp (2 * π * I * (u : ℂ)))⁻¹) *
        (1 - (w : ℂ) ^ (2 * (N + 1))) * (1 + (w : ℂ) ^ (2 * (N + 1)) * cexp (2 * π * I * (u : ℂ))) *
        ∏ n ∈ Finset.range N, (f n : ℂ))
      atTop (𝓝 ((1 + (cexp (2 * π * I * (u : ℂ)))⁻¹) * (P : ℂ))) := by
    have h1 : Tendsto (fun N : ℕ => 1 - (w : ℂ) ^ (2 * (N + 1))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hw_tend
    have h2 : Tendsto (fun N : ℕ => 1 + (w : ℂ) ^ (2 * (N + 1)) * cexp (2 * π * I * (u : ℂ))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hw_tend.mul tendsto_const_nhds)
    have h3 := (((tendsto_const_nhds (x := 1 + (cexp (2 * π * I * (u : ℂ)))⁻¹)).mul h1).mul h2).mul hP_tendC
    simpa using h3
  have hjac_eq : jacobiTheta₂ ((u : ℂ) + I * (t : ℂ) / 2) (I * (t : ℂ)) =
      (1 + (cexp (2 * π * I * (u : ℂ)))⁻¹) * (P : ℂ) := by
    rw [hsum]
    have h1 : Tendsto (fun N : ℕ =>
        (1 + (cexp (2 * π * I * (u : ℂ)))⁻¹) *
          (1 - (w : ℂ) ^ (2 * (N + 1))) * (1 + (w : ℂ) ^ (2 * (N + 1)) * cexp (2 * π * I * (u : ℂ))) *
          ∏ n ∈ Finset.range N, (f n : ℂ))
        atTop (𝓝 (∑' m : ℤ, (w : ℂ) ^ (m.natAbs ^ 2) * z ^ m)) := by
      refine hjtp_shift.congr fun N => hpart N
    exact tendsto_nhds_unique h1 hlim_rhs
  rw [th2, hjac_eq]
  have hpref : cexp (π * I * (I * (t : ℂ)) / 4 + π * I * (u : ℂ)) * (1 + (cexp (2 * π * I * (u : ℂ)))⁻¹) =
      ((2 * Real.exp (-π * t / 4) * Real.cos (π * u) : ℝ) : ℂ) := by
    have ht4 : cexp (π * I * (I * (t : ℂ)) / 4) = (Real.exp (-π * t / 4) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring_nf; simp only [I_sq]; ring
    have hu1 : π * I * (u : ℂ) + -(2 * π * I * (u : ℂ)) = -(((π * u : ℝ) : ℂ) * I) := by push_cast; ring
    have hu2 : π * I * (u : ℂ) = ((π * u : ℝ) : ℂ) * I := by push_cast; ring
    rw [Complex.exp_add, ht4, mul_assoc, mul_add, mul_one, ← Complex.exp_neg, ← Complex.exp_add,
      hu1, hu2]
    conv_rhs => rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    ring
  rw [← mul_assoc, hpref]
  push_cast; ring

lemma th1_prod_formula {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ∃ P : ℝ, 0 < P ∧
      HasProd (fun n : ℕ =>
        (1 - Real.exp (-π * t) ^ (2 * (n + 1))) *
          (1 - 2 * Real.exp (-π * t) ^ (2 * (n + 1)) * Real.cos (2 * π * u) +
            (Real.exp (-π * t) ^ (2 * (n + 1))) ^ 2)) P ∧
      th1 (u : ℂ) (I * (t : ℂ)) = ((2 * Real.exp (-π * t / 4) * Real.sin (π * u) * P : ℝ) : ℂ) := by
  have h := th2_prod_formula ht (u - 1 / 2)
  obtain ⟨P, hP_pos, hP_prod, hth2⟩ := h
  refine ⟨P, hP_pos, ?_, ?_⟩
  · refine hP_prod.congr_fun fun n => ?_
    have hcos : Real.cos (2 * π * (u - 1 / 2)) = -Real.cos (2 * π * u) := by
      have : 2 * π * (u - 1 / 2) = 2 * π * u - π := by ring
      rw [this, Real.cos_sub_pi]
    rw [hcos]; ring
  · have hsin : Real.cos (π * (u - 1 / 2)) = Real.sin (π * u) := by
      have : π * (u - 1 / 2) = π * u - π / 2 := by ring
      rw [this, Real.cos_sub_pi_div_two]
    rw [hsin] at hth2
    rw [← hth2, th1, th2]
    have harg : (u : ℂ) + 1 / 2 + I * (t : ℂ) / 2 =
        (((u - 1 / 2 : ℝ) : ℂ) + I * (t : ℂ) / 2) + 1 := by push_cast; ring
    rw [harg, jacobiTheta₂_add_left]
    congr 1
    have hexp : π * I * (I * (t : ℂ)) / 4 + π * I * (u : ℂ) =
        ((π : ℂ) / 2 * I) + (π * I * (I * (t : ℂ)) / 4 + π * I * ((u - 1 / 2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    ring_nf
    simp only [I_sq]
    ring

lemma th10_real_pos {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ th10 (I * (t : ℂ)) = (r : ℂ) := by
  obtain ⟨P, hP_pos, _, h⟩ := th2_prod_formula ht 0
  refine ⟨2 * Real.exp (-π * t / 4) * P, by positivity, ?_⟩
  simpa [th10] using h

lemma th2_real_pos {t : ℝ} (ht : 0 < t) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1 / 2) :
    ∃ r : ℝ, 0 < r ∧ th2 (u : ℂ) (I * (t : ℂ)) = (r : ℂ) := by
  obtain ⟨P, hP_pos, _, h⟩ := th2_prod_formula ht u
  have hcos : 0 < Real.cos (π * u) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  exact ⟨2 * Real.exp (-π * t / 4) * Real.cos (π * u) * P, by positivity, h⟩

lemma th1_real_pos {t : ℝ} (ht : 0 < t) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    ∃ r : ℝ, 0 < r ∧ th1 (u : ℂ) (I * (t : ℂ)) = (r : ℂ) := by
  obtain ⟨P, hP_pos, _, h⟩ := th1_prod_formula ht u
  have hsin : 0 < Real.sin (π * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  exact ⟨2 * Real.exp (-π * t / 4) * Real.sin (π * u) * P, by positivity, h⟩

lemma th1_deriv_zero_eq {t : ℝ} (ht : 0 < t) :
    deriv (fun z : ℂ => th1 z (I * (t : ℂ))) 0 =
      (π : ℂ) * th00 (I * (t : ℂ)) * th01 (I * (t : ℂ)) * th10 (I * (t : ℂ)) := by
  set w : ℝ := Real.exp (-π * t)
  have hw0 : 0 < w := Real.exp_pos _
  have hw1 : w < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hq0 : 0 ≤ w ^ 2 := sq_nonneg w
  have hq1 : w ^ 2 < 1 := by nlinarith
  obtain ⟨A, hA_pos, _, hA_tend⟩ := qPochR_tendsto_pos hq0 hq1
  -- Step 1: P_1(u) = exp(∑' n, log(f_n(u))) is continuous on ℝ and P_1(0) = A^3
  let g : ℕ → ℝ → ℝ := fun n u =>
    (1 - w ^ (2 * (n + 1))) *
      (1 - 2 * w ^ (2 * (n + 1)) * Real.cos (2 * π * u) + (w ^ (2 * (n + 1))) ^ 2)
  have hg_pos : ∀ n u, 0 < g n u := by
    intro n u
    have h1 : 0 < 1 - w ^ (2 * (n + 1)) := by
      have : w ^ (2 * (n + 1)) < 1 := pow_lt_one₀ hw0.le hw1 (by omega)
      linarith
    have h2 : 0 < 1 - 2 * w ^ (2 * (n + 1)) * Real.cos (2 * π * u) + (w ^ (2 * (n + 1))) ^ 2 := by
      have hcos : Real.cos (2 * π * u) ≤ 1 := Real.cos_le_one _
      have hlt : w ^ (2 * (n + 1)) < 1 := pow_lt_one₀ hw0.le hw1 (by omega)
      have hpos : 0 < w ^ (2 * (n + 1)) := pow_pos hw0 _
      nlinarith [sq_nonneg (1 - w ^ (2 * (n + 1)))]
    exact mul_pos h1 h2
  have hg_lb : ∀ n u, (1 - w ^ 2) ^ 3 ≤ g n u := by
    intro n u
    have hle : w ^ (2 * (n + 1)) ≤ w ^ 2 := pow_le_pow_of_le_one hw0.le hw1.le (by omega)
    have h1 : 1 - w ^ 2 ≤ 1 - w ^ (2 * (n + 1)) := by linarith
    have h2 : (1 - w ^ 2) ^ 2 ≤ 1 - 2 * w ^ (2 * (n + 1)) * Real.cos (2 * π * u) + (w ^ (2 * (n + 1))) ^ 2 := by
      have hcos : Real.cos (2 * π * u) ≤ 1 := Real.cos_le_one _
      have hpos : 0 < w ^ (2 * (n + 1)) := pow_pos hw0 _
      nlinarith [sq_nonneg (1 - w ^ (2 * (n + 1))), h1]
    have h0 : 0 ≤ 1 - w ^ 2 := by linarith
    calc (1 - w ^ 2) ^ 3 = (1 - w ^ 2) * (1 - w ^ 2) ^ 2 := by ring
      _ ≤ g n u := mul_le_mul h1 h2 (sq_nonneg _) (by linarith)
  let M_c : ℝ := ((1 - w ^ 2) ^ 3)⁻¹ * 7
  have hlog_bound : ∀ n u, ‖Real.log (g n u)‖ ≤ M_c * w ^ n := by
    intro n u
    have hpos := hg_pos n u
    have hlb := hg_lb n u
    have hc_pos : 0 < (1 - w ^ 2) ^ 3 := pow_pos (by linarith) 3
    have hdiff_le : |g n u - 1| ≤ 7 * w ^ n := by
      have hwn2_le : w ^ (2 * (n + 1)) ≤ w ^ n := pow_le_pow_of_le_one hw0.le hw1.le (by omega)
      have hwn2_le1 : w ^ (2 * (n + 1)) ≤ 1 := pow_le_one₀ hw0.le hw1.le
      have hcos : |Real.cos (2 * π * u)| ≤ 1 := Real.abs_cos_le_one _
      set a := w ^ (2 * (n + 1))
      set b := -2 * a * Real.cos (2 * π * u) + a ^ 2
      have h1 : |b| ≤ 3 * w ^ n := by
        have ha : |-2 * a * Real.cos (2 * π * u)| ≤ 2 * w ^ n := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_pos (pow_pos hw0 _)]
          have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hwn2_le zero_le_two) hcos (abs_nonneg _) (by positivity)
          linarith
        have hb : |a ^ 2| ≤ w ^ n := by
          rw [abs_of_nonneg (sq_nonneg _)]
          nlinarith [pow_nonneg hw0.le (2 * (n + 1))]
        linarith [abs_add_le (-2 * a * Real.cos (2 * π * u)) (a ^ 2)]
      have hdiff : g n u - 1 = b - a - a * b := by simp only [g, a, b]; ring
      rw [hdiff]
      have hab : |a * b| ≤ 3 * w ^ n := by
        rw [abs_mul, abs_of_pos (pow_pos hw0 _)]
        nlinarith [abs_nonneg b]
      have ha : |a| ≤ w ^ n := by rw [abs_of_pos (pow_pos hw0 _)]; exact hwn2_le
      have : |b - a - a * b| ≤ |b| + |a| + |a * b| := by
        calc |b - a - a * b| ≤ |b - a| + |a * b| := abs_sub _ _
          _ ≤ |b| + |a| + |a * b| := by linarith [abs_sub b a]
      linarith
    rw [Real.norm_eq_abs]
    have hup : Real.log (g n u) ≤ g n u - 1 := Real.log_le_sub_one_of_pos hpos
    have hlo : 1 - (g n u)⁻¹ ≤ Real.log (g n u) := Real.one_sub_inv_le_log_of_pos hpos
    have hinv : (g n u)⁻¹ ≤ ((1 - w ^ 2) ^ 3)⁻¹ := inv_anti₀ hc_pos hlb
    have h1_le_inv : 1 ≤ ((1 - w ^ 2) ^ 3)⁻¹ := by
      have : (1 - w ^ 2) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      exact one_le_inv₀ hc_pos |>.mpr this
    have hup2 : Real.log (g n u) ≤ M_c * w ^ n := by
      have : g n u - 1 ≤ |g n u - 1| := le_abs_self _
      have h7 : |g n u - 1| ≤ ((1 - w ^ 2) ^ 3)⁻¹ * (7 * w ^ n) := by
        nlinarith [abs_nonneg (g n u - 1), pow_nonneg hw0.le n]
      simp only [M_c]; linarith
    have hlo2 : -(M_c * w ^ n) ≤ Real.log (g n u) := by
      have hdiff : (g n u)⁻¹ - 1 = (1 - g n u) * (g n u)⁻¹ := by field_simp [hpos.ne']
      have hle : (1 - g n u) * (g n u)⁻¹ ≤ ((1 - w ^ 2) ^ 3)⁻¹ * (7 * w ^ n) := by
        calc
          (1 - g n u) * (g n u)⁻¹ ≤ |g n u - 1| * (g n u)⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hpos.le)
            have : 1 - g n u = -(g n u - 1) := by ring
            rw [this]; exact neg_le_abs _
          _ ≤ (7 * w ^ n) * ((1 - w ^ 2) ^ 3)⁻¹ :=
            mul_le_mul hdiff_le hinv (inv_nonneg.mpr hpos.le) (by positivity)
          _ = ((1 - w ^ 2) ^ 3)⁻¹ * (7 * w ^ n) := by ring
      simp only [M_c]; linarith
    exact abs_le.mpr ⟨hlo2, hup2⟩
  let P1 : ℝ → ℝ := fun u => Real.exp (∑' n : ℕ, Real.log (g n u))
  have hP1_cont : Continuous P1 := by
    apply Real.continuous_exp.comp
    refine continuous_tsum (fun n => Continuous.log (by dsimp only [g]; fun_prop) (fun u => (hg_pos n u).ne'))
      ((summable_geometric_of_lt_one hw0.le hw1).mul_left M_c) hlog_bound
  have hP1_eq : ∀ u : ℝ, th1 (u : ℂ) (I * (t : ℂ)) =
      ((2 * Real.exp (-π * t / 4) * Real.sin (π * u) * P1 u : ℝ) : ℂ) := by
    intro u
    obtain ⟨P, _, hP_prod, hth1⟩ := th1_prod_formula ht u
    have hlog_sum : Summable fun n => Real.log (g n u) :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one hw0.le hw1).mul_left M_c) (fun n => hlog_bound n u)
    have hP1_prod : HasProd (fun n => g n u) (P1 u) :=
      hlog_sum.hasSum.rexp.congr_fun fun n => (Real.exp_log (hg_pos n u)).symm
    have heq : P = P1 u := hP_prod.unique hP1_prod
    rw [hth1, heq]
  have hP1_zero : P1 0 = A ^ 3 := by
    have hlog_sum : Summable fun n => Real.log (g n 0) :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one hw0.le hw1).mul_left M_c) (fun n => hlog_bound n 0)
    have hP1_prod : HasProd (fun n => g n 0) (P1 0) :=
      hlog_sum.hasSum.rexp.congr_fun fun n => (Real.exp_log (hg_pos n 0)).symm
    have hpart : ∀ N : ℕ, ∏ n ∈ Finset.range N, g n 0 = (qPochR (w ^ 2) N) ^ 3 := by
      intro N
      rw [qPochR, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun n _ => ?_
      simp only [g, mul_zero, Real.cos_zero, mul_one, ← pow_mul]
      ring
    have ht1 : Tendsto (fun N => ∏ n ∈ Finset.range N, g n 0) atTop (𝓝 (P1 0)) := hP1_prod.tendsto_prod_nat
    have ht2 : Tendsto (fun N => (qPochR (w ^ 2) N) ^ 3) atTop (𝓝 (A ^ 3)) := hA_tend.pow 3
    simp_rw [hpart] at ht1
    exact tendsto_nhds_unique ht1 ht2
  -- Step 2: Compute real derivative of th1 at 0, hence complex derivative at 0
  have hdiff_C : DifferentiableAt ℂ (fun z : ℂ => th1 z (I * (t : ℂ))) 0 := by
    have htau_im : 0 < (I * (t : ℂ)).im := by simpa using ht
    have h1 : DifferentiableAt ℂ (fun z : ℂ => jacobiTheta₂ (z + 1 / 2 + I * (t : ℂ) / 2) (I * (t : ℂ))) 0 := by
      have hj := differentiableAt_jacobiTheta₂_fst (0 + 1 / 2 + I * (t : ℂ) / 2) htau_im
      exact hj.comp 0 ((differentiableAt_id.add (differentiableAt_const _)).add (differentiableAt_const _))
    have h2 : DifferentiableAt ℂ (fun z : ℂ => -I * cexp (π * I * (I * (t : ℂ)) / 4 + π * I * z)) 0 := by
      fun_prop
    exact h2.mul h1
  have hderiv_R : HasDerivAt (fun u : ℝ => th1 (u : ℂ) (I * (t : ℂ)))
      ((2 * Real.exp (-π * t / 4) * π * A ^ 3 : ℝ) : ℂ) 0 := by
    have hsin : HasDerivAt (fun u : ℝ => ((2 * Real.exp (-π * t / 4) * Real.sin (π * u) : ℝ) : ℂ))
        ((2 * Real.exp (-π * t / 4) * π : ℝ) : ℂ) 0 := by
      have h1 : HasDerivAt (fun u : ℝ => Real.sin (π * u)) π 0 := by
        have hcomp := (Real.hasDerivAt_sin (π * (0 : ℝ))).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul π)
        simpa [Function.comp_def] using hcomp
      have h2 : HasDerivAt (fun u : ℝ => 2 * Real.exp (-π * t / 4) * Real.sin (π * u))
          (2 * Real.exp (-π * t / 4) * π) 0 := h1.const_mul _
      exact h2.ofReal_comp
    have hP_contC : ContinuousAt (fun u : ℝ => (P1 u : ℂ)) 0 :=
      (Complex.continuous_ofReal.comp hP1_cont).continuousAt
    rw [hasDerivAt_iff_tendsto_slope_zero] at hsin ⊢
    have hmul := hsin.mul (hP_contC.tendsto.mono_left nhdsWithin_le_nhds)
    have hgoal_lim : ((2 * Real.exp (-π * t / 4) * π : ℝ) : ℂ) * (P1 0 : ℂ) =
        ((2 * Real.exp (-π * t / 4) * π * A ^ 3 : ℝ) : ℂ) := by
      rw [hP1_zero]; push_cast; ring
    rw [hgoal_lim] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u _
    simp only [hP1_eq, th1_zero, mul_zero, Real.sin_zero, zero_add, Complex.ofReal_mul,
      Complex.ofReal_zero, sub_zero, Complex.real_smul]
    ring
  have hderiv_C : deriv (fun z : ℂ => th1 z (I * (t : ℂ))) 0 =
      ((2 * Real.exp (-π * t / 4) * π * A ^ 3 : ℝ) : ℂ) :=
    (hdiff_C.hasDerivAt.comp_ofReal (z := (0 : ℝ))).unique hderiv_R
  rw [hderiv_C]
  -- Step 3: Euler's product identity: th00 * th01 * th10 = 2 * exp(-pi*t/4) * A^3
  obtain ⟨P0, _, hP0_prod, hth10⟩ := th2_prod_formula ht 0
  have hth10' : th10 (I * (t : ℂ)) = ((2 * Real.exp (-π * t / 4) * P0 : ℝ) : ℂ) := by
    simpa [th10] using hth10
  have hth00_tend : Tendsto (fun N => ∏ n ∈ Finset.range N, (1 - w ^ (2 * (n + 1))) * (1 + w ^ (2 * n + 1)) ^ 2)
      atTop (𝓝 (th00 (I * (t : ℂ))).re) := by
    have hp := (jacobi_triple_product_hasProd hw0 hw1 one_ne_zero).tendsto_prod_nat
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hp
    have hsum_eq : (∑' m : ℤ, (w : ℂ) ^ (m.natAbs ^ 2) * (1 : ℂ) ^ m) = th00 (I * (t : ℂ)) := by
      rw [← theta00_eq_th00_I_mul ht, theta00]
      exact (jacobi_triple_product_hasProd hw0 hw1 one_ne_zero |>.congr_fun fun n => by ring).tprod_eq.symm
    rw [hsum_eq] at hre
    refine hre.congr fun N => ?_
    simp only [Function.comp_def]
    have : ∏ n ∈ Finset.range N, (1 - (w : ℂ) ^ (2 * (n + 1))) *
        (1 + (w : ℂ) ^ (2 * n + 1) * 1) * (1 + (w : ℂ) ^ (2 * n + 1) * 1⁻¹) =
        ((∏ n ∈ Finset.range N, (1 - w ^ (2 * (n + 1))) * (1 + w ^ (2 * n + 1)) ^ 2 : ℝ) : ℂ) := by
      push_cast; refine Finset.prod_congr rfl fun n _ => by ring
    rw [this, Complex.ofReal_re]
  have hth01_tend : Tendsto (fun N => ∏ n ∈ Finset.range N, (1 - w ^ (2 * (n + 1))) * (1 - w ^ (2 * n + 1)) ^ 2)
      atTop (𝓝 (th01 (I * (t : ℂ))).re) := by
    have hp := (jacobi_triple_product_hasProd hw0 hw1 (neg_ne_zero.mpr one_ne_zero)).tendsto_prod_nat
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hp
    have hsum_eq : (∑' m : ℤ, (w : ℂ) ^ (m.natAbs ^ 2) * (-1 : ℂ) ^ m) = th01 (I * (t : ℂ)) := by
      rw [← theta01_eq_th01_I_mul ht, theta01]
      exact (jacobi_triple_product_hasProd hw0 hw1 (neg_ne_zero.mpr one_ne_zero) |>.congr_fun fun n => by ring).tprod_eq.symm
    rw [hsum_eq] at hre
    refine hre.congr fun N => ?_
    simp only [Function.comp_def]
    have : ∏ n ∈ Finset.range N, (1 - (w : ℂ) ^ (2 * (n + 1))) *
        (1 + (w : ℂ) ^ (2 * n + 1) * -1) * (1 + (w : ℂ) ^ (2 * n + 1) * (-1)⁻¹) =
        ((∏ n ∈ Finset.range N, (1 - w ^ (2 * (n + 1))) * (1 - w ^ (2 * n + 1)) ^ 2 : ℝ) : ℂ) := by
      push_cast; refine Finset.prod_congr rfl fun n _ => by ring
    rw [this, Complex.ofReal_re]
  have hP0_tend : Tendsto (fun N => ∏ n ∈ Finset.range N, (1 - w ^ (2 * (n + 1))) * (1 + w ^ (2 * (n + 1))) ^ 2)
      atTop (𝓝 P0) := by
    refine hP0_prod.tendsto_prod_nat.congr fun N => Finset.prod_congr rfl fun n _ => ?_
    simp only [mul_zero, Real.cos_zero, mul_one]; ring
  have hprod_alg : ∀ N : ℕ,
      (∏ n ∈ Finset.range N, (1 - w ^ (2 * (n + 1))) * (1 + w ^ (2 * n + 1)) ^ 2) *
        (∏ n ∈ Finset.range N, (1 - w ^ (2 * (n + 1))) * (1 - w ^ (2 * n + 1)) ^ 2) *
        (∏ n ∈ Finset.range N, (1 - w ^ (2 * (n + 1))) * (1 + w ^ (2 * (n + 1))) ^ 2) =
      (qPochR (w ^ 2) N) * (qPochR (w ^ 2) (2 * N)) ^ 2 := by
    intro N
    have hsplit_2N : qPochR (w ^ 2) (2 * N) =
        (∏ n ∈ Finset.range N, (1 - (w ^ 2) ^ (2 * n + 1))) *
          (∏ n ∈ Finset.range N, (1 - (w ^ 2) ^ (2 * (n + 1)))) := by
      rw [qPochR]
      induction N with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
          Finset.prod_range_succ, Finset.prod_range_succ, ih,
          Finset.prod_range_succ (fun n => 1 - (w ^ 2) ^ (2 * n + 1)) k,
          Finset.prod_range_succ (fun n => 1 - (w ^ 2) ^ (2 * (n + 1))) k]
        ring
    rw [hsplit_2N, qPochR, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
    simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun n _ => ?_
    have h1 : (w ^ 2) ^ (n + 1) = w ^ (2 * (n + 1)) := by rw [← pow_mul]
    have h2 : (w ^ 2) ^ (2 * n + 1) = (w ^ (2 * n + 1)) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h3 : (w ^ 2) ^ (2 * (n + 1)) = (w ^ (2 * (n + 1))) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [h1, h2, h3]
    ring
  have hlim1 := (hth00_tend.mul hth01_tend).mul hP0_tend
  have h2N_nat : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun N hN => by omega⟩
  have hlim2 : Tendsto (fun N => qPochR (w ^ 2) N * (qPochR (w ^ 2) (2 * N)) ^ 2) atTop (𝓝 (A ^ 3)) := by
    have := hA_tend.mul ((hA_tend.comp h2N_nat).pow 2)
    simpa [pow_succ, mul_assoc] using this
  simp_rw [hprod_alg] at hlim1
  have hEuler : (th00 (I * (t : ℂ))).re * (th01 (I * (t : ℂ))).re * P0 = A ^ 3 :=
    tendsto_nhds_unique hlim1 hlim2
  obtain ⟨r00, _, hr00⟩ := th00_real_pos ht
  obtain ⟨r01, _, hr01⟩ := th01_real_pos ht
  rw [hr00, hr01] at hEuler
  rw [hr00, hr01, hth10']
  simp only [Complex.ofReal_re] at hEuler
  have hE : ((r00 * r01 * P0 : ℝ) : ℂ) = ((A ^ 3 : ℝ) : ℂ) := congrArg Complex.ofReal hEuler
  simp only [Complex.ofReal_mul, Complex.ofReal_pow] at hE ⊢
  rw [← hE]
  ring

/-! ### Section 2B: Quadratic theta identities and Wronskian identity -/

def parityEquiv1 : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (a, b) => (a + b, a - b)
    | Sum.inr (a, b) => (a + b + 1, a - b)
  invFun p :=
    if (p.1 + p.2) % 2 = 0 then
      Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else
      Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  left_inv x := by
    cases x with
    | inl p =>
      rcases p with ⟨a, b⟩
      have h : (a + b + (a - b)) % 2 = 0 := by omega
      simp only [if_pos h, Sum.inl.injEq, Prod.mk.injEq]
      omega
    | inr p =>
      rcases p with ⟨a, b⟩
      have h : (a + b + 1 + (a - b)) % 2 ≠ 0 := by omega
      simp only [if_neg h, Sum.inr.injEq, Prod.mk.injEq]
      omega
  right_inv p := by
    rcases p with ⟨m, n⟩
    by_cases h : (m + n) % 2 = 0
    · simp only [if_pos h, Prod.mk.injEq]; omega
    · simp only [if_neg h, Prod.mk.injEq]; omega

def parityEquiv2 : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (a, b) => (a + b, a - b)
    | Sum.inr (a, b) => (a + b, a - b - 1)
  invFun p :=
    if (p.1 + p.2) % 2 = 0 then
      Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else
      Sum.inr ((p.1 + p.2 + 1) / 2, (p.1 - p.2 - 1) / 2)
  left_inv x := by
    cases x with
    | inl p =>
      rcases p with ⟨a, b⟩
      have h : (a + b + (a - b)) % 2 = 0 := by omega
      simp only [if_pos h, Sum.inl.injEq, Prod.mk.injEq]
      omega
    | inr p =>
      rcases p with ⟨a, b⟩
      have h : (a + b + (a - b - 1)) % 2 ≠ 0 := by omega
      simp only [if_neg h, Sum.inr.injEq, Prod.mk.injEq]
      omega
  right_inv p := by
    rcases p with ⟨m, n⟩
    by_cases h : (m + n) % 2 = 0
    · simp only [if_pos h, Prod.mk.injEq]; omega
    · simp only [if_neg h, Prod.mk.injEq]; omega

lemma summable_th2_term (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun m : ℤ =>
      cexp (2 * π * I * ((m : ℂ) + 1 / 2) * u + π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ) := by
  have h := ((summable_jacobiTheta₂_term_iff (u + τ / 2) τ).mpr hτ).mul_left
    (cexp (π * I * τ / 4 + π * I * u))
  refine h.congr fun m => ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1; ring

lemma summable_norm_th2_term (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun m : ℤ =>
      ‖cexp (2 * π * I * ((m : ℂ) + 1 / 2) * u + π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ)‖ := by
  have h := ((summable_jacobiTheta₂_term_iff (u + τ / 2) τ).mpr hτ).norm.mul_left
    ‖cexp (π * I * τ / 4 + π * I * u)‖
  refine h.congr fun m => ?_
  rw [← norm_mul, jacobiTheta₂_term, ← Complex.exp_add]
  congr 2; ring

lemma summable_norm_jacobiTheta₂_term (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun m : ℤ => ‖jacobiTheta₂_term m u τ‖ :=
  ((summable_jacobiTheta₂_term_iff u τ).mpr hτ).norm

lemma th2_add_one (u τ : ℂ) : th2 (u + 1) τ = -th2 u τ := by
  rw [th2_eq_tsum, th2_eq_tsum, ← tsum_neg]
  refine tsum_congr fun m => ?_
  have h : 2 * π * I * ((m : ℂ) + 1 / 2) * (u + 1) + π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ =
      (m : ℂ) * (2 * π * I) + π * I +
      (2 * π * I * ((m : ℂ) + 1 / 2) * u + π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ) := by ring
  rw [h, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
  ring

lemma jacobiTheta₂_mul_jacobiTheta₂ (u v : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ u τ * jacobiTheta₂ v τ =
      jacobiTheta₂ (u + v) (2 * τ) * jacobiTheta₂ (u - v) (2 * τ) +
        th2 (u + v) (2 * τ) * th2 (u - v) (2 * τ) := by
  have h2τ : 0 < (2 * τ).im := by simp [Complex.mul_im]; linarith
  have hprod_sum : Summable fun p : ℤ × ℤ => jacobiTheta₂_term p.1 u τ * jacobiTheta₂_term p.2 v τ :=
    (summable_norm_jacobiTheta₂_term u hτ).mul_of_nonneg (summable_norm_jacobiTheta₂_term v hτ)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) |> Summable.of_norm_bounded <| fun p => by
        rw [norm_mul]
  rw [jacobiTheta₂, jacobiTheta₂,
    ((summable_jacobiTheta₂_term_iff u τ).mpr hτ).tsum_mul_tsum
      ((summable_jacobiTheta₂_term_iff v τ).mpr hτ) hprod_sum]
  rw [← parityEquiv1.tsum_eq]
  let F : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℂ := fun x =>
    jacobiTheta₂_term (parityEquiv1 x).1 u τ * jacobiTheta₂_term (parityEquiv1 x).2 v τ
  have hsum_comp : Summable F := hprod_sum.comp_injective parityEquiv1.injective
  have hsplit : ∑' x, F x = (∑' p, F (Sum.inl p)) + ∑' p, F (Sum.inr p) :=
    (hsum_comp.comp_injective Sum.inl_injective).tsum_sum
      (hsum_comp.comp_injective Sum.inr_injective)
  change ∑' x, F x = _
  rw [hsplit]
  simp only [F]
  congr 1
  · have hT_prod : Summable fun p : ℤ × ℤ =>
        jacobiTheta₂_term p.1 (u + v) (2 * τ) * jacobiTheta₂_term p.2 (u - v) (2 * τ) :=
      (summable_norm_jacobiTheta₂_term (u + v) h2τ).mul_of_nonneg
        (summable_norm_jacobiTheta₂_term (u - v) h2τ)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) |> Summable.of_norm_bounded <| fun p => by
          rw [norm_mul]
    rw [jacobiTheta₂, jacobiTheta₂,
      ((summable_jacobiTheta₂_term_iff (u + v) (2 * τ)).mpr h2τ).tsum_mul_tsum
        ((summable_jacobiTheta₂_term_iff (u - v) (2 * τ)).mpr h2τ) hT_prod]
    refine tsum_congr fun ⟨a, b⟩ => ?_
    simp only [parityEquiv1, Equiv.coe_fn_mk, jacobiTheta₂_term, ← Complex.exp_add]
    congr 1; push_cast; ring
  · have hU_prod : Summable fun p : ℤ × ℤ =>
        cexp (2 * π * I * ((p.1 : ℂ) + 1 / 2) * (u + v) + π * I * ((p.1 : ℂ) + 1 / 2) ^ 2 * (2 * τ)) *
          cexp (2 * π * I * ((p.2 : ℂ) + 1 / 2) * (u - v) + π * I * ((p.2 : ℂ) + 1 / 2) ^ 2 * (2 * τ)) :=
      (summable_norm_th2_term (u + v) h2τ).mul_of_nonneg (summable_norm_th2_term (u - v) h2τ)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) |> Summable.of_norm_bounded <| fun p => by
          rw [norm_mul]
    rw [th2_eq_tsum, th2_eq_tsum,
      (summable_th2_term (u + v) h2τ).tsum_mul_tsum (summable_th2_term (u - v) h2τ) hU_prod]
    refine tsum_congr fun ⟨a, b⟩ => ?_
    simp only [parityEquiv1, Equiv.coe_fn_mk, jacobiTheta₂_term, ← Complex.exp_add]
    congr 1; push_cast; ring

lemma th2_mul_th2 (u v : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    th2 u τ * th2 v τ =
      th2 (u + v) (2 * τ) * jacobiTheta₂ (u - v) (2 * τ) +
        jacobiTheta₂ (u + v) (2 * τ) * th2 (u - v) (2 * τ) := by
  have h2τ : 0 < (2 * τ).im := by simp [Complex.mul_im]; linarith
  let f : ℤ → ℂ → ℂ := fun m z =>
    cexp (2 * π * I * ((m : ℂ) + 1 / 2) * z + π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ)
  have hprod_sum : Summable fun p : ℤ × ℤ => f p.1 u * f p.2 v :=
    (summable_norm_th2_term u hτ).mul_of_nonneg (summable_norm_th2_term v hτ)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) |> Summable.of_norm_bounded <| fun p => by
        rw [norm_mul]
  rw [th2_eq_tsum, th2_eq_tsum,
    (summable_th2_term u hτ).tsum_mul_tsum (summable_th2_term v hτ) hprod_sum]
  rw [← parityEquiv2.tsum_eq]
  let G : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℂ := fun x => f (parityEquiv2 x).1 u * f (parityEquiv2 x).2 v
  have hsum_comp : Summable G := hprod_sum.comp_injective parityEquiv2.injective
  have hsplit : ∑' x, G x = (∑' p, G (Sum.inl p)) + ∑' p, G (Sum.inr p) :=
    (hsum_comp.comp_injective Sum.inl_injective).tsum_sum
      (hsum_comp.comp_injective Sum.inr_injective)
  change ∑' x, G x = _
  rw [hsplit]
  simp only [G]
  congr 1
  · have hUT_prod : Summable fun p : ℤ × ℤ =>
        cexp (2 * π * I * ((p.1 : ℂ) + 1 / 2) * (u + v) + π * I * ((p.1 : ℂ) + 1 / 2) ^ 2 * (2 * τ)) *
          jacobiTheta₂_term p.2 (u - v) (2 * τ) :=
      (summable_norm_th2_term (u + v) h2τ).mul_of_nonneg (summable_norm_jacobiTheta₂_term (u - v) h2τ)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) |> Summable.of_norm_bounded <| fun p => by
          rw [norm_mul]
    rw [th2_eq_tsum, jacobiTheta₂,
      (summable_th2_term (u + v) h2τ).tsum_mul_tsum
        ((summable_jacobiTheta₂_term_iff (u - v) (2 * τ)).mpr h2τ) hUT_prod]
    refine tsum_congr fun ⟨a, b⟩ => ?_
    simp only [parityEquiv2, Equiv.coe_fn_mk, f, jacobiTheta₂_term, ← Complex.exp_add]
    congr 1; push_cast; ring
  · have hTU_prod : Summable fun p : ℤ × ℤ =>
        jacobiTheta₂_term p.1 (u + v) (2 * τ) *
          cexp (2 * π * I * ((p.2 : ℂ) + 1 / 2) * (u - v) + π * I * ((p.2 : ℂ) + 1 / 2) ^ 2 * (2 * τ)) :=
      (summable_norm_jacobiTheta₂_term (u + v) h2τ).mul_of_nonneg (summable_norm_th2_term (u - v) h2τ)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) |> Summable.of_norm_bounded <| fun p => by
          rw [norm_mul]
    rw [jacobiTheta₂, th2_eq_tsum,
      ((summable_jacobiTheta₂_term_iff (u + v) (2 * τ)).mpr h2τ).tsum_mul_tsum
        (summable_th2_term (u - v) h2τ) hTU_prod]
    refine tsum_congr fun ⟨a, b⟩ => ?_
    simp only [parityEquiv2, Equiv.coe_fn_mk, f, jacobiTheta₂_term, ← Complex.exp_add]
    congr 1; push_cast; ring

lemma th3_sq_eq (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    th3 u τ ^ 2 = jacobiTheta₂ (2 * u) (2 * τ) * jacobiTheta₂ 0 (2 * τ) +
      th2 (2 * u) (2 * τ) * th2 0 (2 * τ) := by
  rw [sq, th3, jacobiTheta₂_mul_jacobiTheta₂ u u hτ]
  have h1 : u + u = 2 * u := by ring
  have h2 : u - u = 0 := sub_self u
  rw [h1, h2]

lemma th4_sq_eq (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    th4 u τ ^ 2 = jacobiTheta₂ (2 * u) (2 * τ) * jacobiTheta₂ 0 (2 * τ) -
      th2 (2 * u) (2 * τ) * th2 0 (2 * τ) := by
  rw [sq, th4, jacobiTheta₂_mul_jacobiTheta₂ (u + 1 / 2) (u + 1 / 2) hτ]
  have h1 : u + 1 / 2 + (u + 1 / 2) = 2 * u + 1 := by ring
  have h2 : u + 1 / 2 - (u + 1 / 2) = 0 := sub_self _
  rw [h1, h2, jacobiTheta₂_add_left, th2_add_one]
  ring

lemma th2_sq_eq (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    th2 u τ ^ 2 = th2 (2 * u) (2 * τ) * jacobiTheta₂ 0 (2 * τ) +
      jacobiTheta₂ (2 * u) (2 * τ) * th2 0 (2 * τ) := by
  rw [sq, th2_mul_th2 u u hτ]
  have h1 : u + u = 2 * u := by ring
  have h2 : u - u = 0 := sub_self u
  rw [h1, h2]

lemma th1_eq_neg_th2_add_half (u τ : ℂ) : th1 u τ = -th2 (u + 1 / 2) τ := by
  rw [th1, th2]
  have h2 : π * I * τ / 4 + π * I * (u + 1 / 2) =
      (π : ℂ) / 2 * I + (π * I * τ / 4 + π * I * u) := by ring
  rw [h2]
  conv_rhs => rw [Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  ring

lemma th1_sq_eq (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    th1 u τ ^ 2 = jacobiTheta₂ (2 * u) (2 * τ) * th2 0 (2 * τ) -
      th2 (2 * u) (2 * τ) * jacobiTheta₂ 0 (2 * τ) := by
  rw [th1_eq_neg_th2_add_half, neg_sq, sq, th2_mul_th2 (u + 1 / 2) (u + 1 / 2) hτ]
  have h1 : u + 1 / 2 + (u + 1 / 2) = 2 * u + 1 := by ring
  have h2 : u + 1 / 2 - (u + 1 / 2) = 0 := sub_self _
  rw [h1, h2, th2_add_one, jacobiTheta₂_add_left]
  ring

lemma th00_pow_four_eq {τ : ℂ} (hτ : 0 < τ.im) :
    th00 τ ^ 4 = th10 τ ^ 4 + th01 τ ^ 4 := by
  have h00 := th3_sq_eq 0 hτ
  have h01 := th4_sq_eq 0 hτ
  have h10 := th2_sq_eq 0 hτ
  simp only [mul_zero] at h00 h01 h10
  have h1 : th00 τ ^ 4 = (th3 0 τ ^ 2) ^ 2 := by simp [th00]; ring
  have h2 : th01 τ ^ 4 = (th4 0 τ ^ 2) ^ 2 := by simp [th01]; ring
  have h3 : th10 τ ^ 4 = (th2 0 τ ^ 2) ^ 2 := by simp [th10]; ring
  rw [h1, h2, h3, h00, h01, h10]
  ring

lemma th_pythagorean1 (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    th00 τ ^ 2 * th1 u τ ^ 2 + th01 τ ^ 2 * th2 u τ ^ 2 = th10 τ ^ 2 * th4 u τ ^ 2 := by
  have h00 := th3_sq_eq 0 hτ
  have h01 := th4_sq_eq 0 hτ
  have h10 := th2_sq_eq 0 hτ
  simp only [mul_zero] at h00 h01 h10
  rw [th00, th01, th10, h00, h01, h10, th1_sq_eq u hτ, th2_sq_eq u hτ, th4_sq_eq u hτ]
  ring

lemma th_pythagorean2 (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    th10 τ ^ 2 * th1 u τ ^ 2 + th01 τ ^ 2 * th3 u τ ^ 2 = th00 τ ^ 2 * th4 u τ ^ 2 := by
  have h00 := th3_sq_eq 0 hτ
  have h01 := th4_sq_eq 0 hτ
  have h10 := th2_sq_eq 0 hτ
  simp only [mul_zero] at h00 h01 h10
  rw [th00, th01, th10, h00, h01, h10, th1_sq_eq u hτ, th3_sq_eq u hτ, th4_sq_eq u hτ]
  ring

/-! #### Wronskian identity via Fourier coefficient recurrence -/

lemma hasDerivAt_th4 (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (fun z => th4 z τ)
      (∑' k : ℤ, 2 * π * I * (k : ℂ) * (-1 : ℂ) ^ k *
        cexp (2 * π * I * (k : ℂ) * u + π * I * (k : ℂ) ^ 2 * τ)) u := by
  have h := (hasDerivAt_jacobiTheta₂_fst (u + 1 / 2) hτ).comp u
    ((hasDerivAt_id u).add (hasDerivAt_const u (1 / 2 : ℂ)))
  simp only [add_zero, mul_one] at h
  have hval : jacobiTheta₂' (u + 1 / 2) τ =
      ∑' k : ℤ, 2 * π * I * (k : ℂ) * (-1 : ℂ) ^ k *
        cexp (2 * π * I * (k : ℂ) * u + π * I * (k : ℂ) ^ 2 * τ) := by
    unfold jacobiTheta₂'
    refine tsum_congr fun k => ?_
    rw [jacobiTheta₂'_term, jacobiTheta₂_term]
    have h1 : 2 * π * I * (k : ℂ) * (u + 1 / 2) + π * I * (k : ℂ) ^ 2 * τ =
        (k : ℂ) * (π * I) + (2 * π * I * (k : ℂ) * u + π * I * (k : ℂ) ^ 2 * τ) := by ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    ring
  rw [← hval]
  exact h

lemma hasDerivAt_th1 (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (fun z => th1 z τ)
      (∑' j : ℤ, 2 * π * (-1 : ℂ) ^ j * ((j : ℂ) + 1 / 2) *
        cexp (2 * π * I * ((j : ℂ) + 1 / 2) * u + π * I * ((j : ℂ) + 1 / 2) ^ 2 * τ)) u := by
  have hj : HasDerivAt (fun z => jacobiTheta₂ (z + 1 / 2 + τ / 2) τ)
      (jacobiTheta₂' (u + 1 / 2 + τ / 2) τ) u := by
    have h := (hasDerivAt_jacobiTheta₂_fst (u + 1 / 2 + τ / 2) hτ).comp u
      (((hasDerivAt_id u).add (hasDerivAt_const u (1 / 2 : ℂ))).add (hasDerivAt_const u (τ / 2)))
    simpa [Function.comp_def] using h
  have he : HasDerivAt (fun z => -I * cexp (π * I * τ / 4 + π * I * z))
      (-I * (cexp (π * I * τ / 4 + π * I * u) * (π * I))) u := by
    have h1 : HasDerivAt (fun z => π * I * τ / 4 + π * I * z) (π * I) u := by
      have hmul : HasDerivAt (fun z : ℂ => π * I * z) (π * I) u := by
        simpa using (hasDerivAt_id u).const_mul (π * I)
      simpa using hmul.const_add (π * I * τ / 4)
    exact (h1.cexp).const_mul (-I)
  have hprod := he.mul hj
  have hval :
      (-I * (cexp (π * I * τ / 4 + π * I * u) * (π * I))) * jacobiTheta₂ (u + 1 / 2 + τ / 2) τ +
        (-I * cexp (π * I * τ / 4 + π * I * u)) * jacobiTheta₂' (u + 1 / 2 + τ / 2) τ =
      ∑' j : ℤ, 2 * π * (-1 : ℂ) ^ j * ((j : ℂ) + 1 / 2) *
        cexp (2 * π * I * ((j : ℂ) + 1 / 2) * u + π * I * ((j : ℂ) + 1 / 2) ^ 2 * τ) := by
    have hs1 := ((summable_jacobiTheta₂_term_iff (u + 1 / 2 + τ / 2) τ).mpr hτ).mul_left
      (-I * (cexp (π * I * τ / 4 + π * I * u) * (π * I)))
    have hs2 := ((summable_jacobiTheta₂'_term_iff (u + 1 / 2 + τ / 2) τ).mpr hτ).mul_left
      (-I * cexp (π * I * τ / 4 + π * I * u))
    unfold jacobiTheta₂ jacobiTheta₂'
    rw [← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_add hs2]
    refine tsum_congr fun j => ?_
    rw [jacobiTheta₂'_term, jacobiTheta₂_term]
    have h1 : π * I * τ / 4 + π * I * u +
        (2 * π * I * (j : ℂ) * (u + 1 / 2 + τ / 2) + π * I * (j : ℂ) ^ 2 * τ) =
        (j : ℂ) * (π * I) + (2 * π * I * ((j : ℂ) + 1 / 2) * u + π * I * ((j : ℂ) + 1 / 2) ^ 2 * τ) := by
      ring
    have hmul : cexp (π * I * τ / 4 + π * I * u) *
        cexp (2 * π * I * (j : ℂ) * (u + 1 / 2 + τ / 2) + π * I * (j : ℂ) ^ 2 * τ) =
        (-1 : ℂ) ^ j * cexp (2 * π * I * ((j : ℂ) + 1 / 2) * u + π * I * ((j : ℂ) + 1 / 2) ^ 2 * τ) := by
      rw [← Complex.exp_add, h1, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    calc
      -I * (cexp (π * I * τ / 4 + π * I * u) * (π * I)) *
            cexp (2 * π * I * (j : ℂ) * (u + 1 / 2 + τ / 2) + π * I * (j : ℂ) ^ 2 * τ) +
          -I * cexp (π * I * τ / 4 + π * I * u) *
            (2 * π * I * (j : ℂ) * cexp (2 * π * I * (j : ℂ) * (u + 1 / 2 + τ / 2) + π * I * (j : ℂ) ^ 2 * τ))
          = (-I * (π * I) + -I * (2 * π * I * (j : ℂ))) *
              (cexp (π * I * τ / 4 + π * I * u) *
                cexp (2 * π * I * (j : ℂ) * (u + 1 / 2 + τ / 2) + π * I * (j : ℂ) ^ 2 * τ)) := by ring
      _ = (-I * (π * I) + -I * (2 * π * I * (j : ℂ))) *
            ((-1 : ℂ) ^ j * cexp (2 * π * I * ((j : ℂ) + 1 / 2) * u + π * I * ((j : ℂ) + 1 / 2) ^ 2 * τ)) := by
          rw [hmul]
      _ = _ := by ring_nf; simp only [I_sq]; ring
  rw [← hval]
  exact hprod

lemma fourier_recurrence_eq {τ : ℂ} {a : ℤ → ℂ}
    (hstep : ∀ n : ℤ, a (n + 2) = cexp (π * I * (2 * (n : ℂ) + 3) * τ) * a n)
    (hsym : ∀ n : ℤ, a (-1 - n) = a n) :
    ∀ n : ℤ, a n = a 0 * cexp (π * I * ((n : ℂ) * ((n : ℂ) + 1) / 2) * τ) := by
  have h1 : a 1 = a 0 * cexp (π * I * τ) := by
    have hs := hstep (-1)
    have hsym0 := hsym 0
    simp only [sub_zero] at hsym0
    rw [show (-1 : ℤ) + 2 = 1 by omega, hsym0] at hs
    rw [hs]; push_cast; rw [mul_comm]; congr 2; ring
  have hnat : ∀ k : ℕ, a (k : ℤ) = a 0 * cexp (π * I * ((k : ℂ) * ((k : ℂ) + 1) / 2) * τ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp
      | 1 =>
        simp only [Nat.cast_one]
        rw [h1]; congr 2; ring
      | m + 2 =>
        have hm := ih m (by omega)
        have hs := hstep (m : ℤ)
        rw [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by omega, hs, hm]
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2; push_cast; ring
  intro n
  cases le_or_gt 0 n with
  | inl hn =>
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact hnat k
  | inr hn =>
    have hpos : 0 ≤ -1 - n := by omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hpos
    rw [← hsym n, hk, hnat k]
    have hk' : (k : ℂ) = -1 - (n : ℂ) := by
      have : (k : ℤ) = -1 - n := hk.symm
      exact_mod_cast this
    rw [hk']
    congr 2; ring

lemma th2_mul_th3_fourier (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    th2 u τ * th3 u τ =
      ∑' n : ℤ,
        (∑' k : ℤ, cexp (π * I * ((((n - k : ℤ) : ℂ) + 1 / 2) ^ 2 + (k : ℂ) ^ 2) * τ)) *
          cexp (2 * π * I * ((n : ℂ) + 1 / 2) * u) := by
  let shear : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp }
  have hB_prod_norm : Summable fun p : ℤ × ℤ =>
      ‖cexp (2 * π * I * ((p.1 : ℂ) + 1 / 2) * u + π * I * ((p.1 : ℂ) + 1 / 2) ^ 2 * τ) *
        jacobiTheta₂_term p.2 u τ‖ := by
    have h := (summable_norm_th2_term u hτ).mul_of_nonneg (summable_norm_jacobiTheta₂_term u hτ)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    exact h.congr fun p => (norm_mul _ _).symm
  have hcomp : Summable fun c : ℤ × ℤ =>
      cexp (2 * π * I * (((shear c).1 : ℂ) + 1 / 2) * u +
        π * I * (((shear c).1 : ℂ) + 1 / 2) ^ 2 * τ) * jacobiTheta₂_term (shear c).2 u τ :=
    hB_prod_norm.of_norm.comp_injective shear.injective
  rw [th2_eq_tsum, th3, jacobiTheta₂,
    (summable_th2_term u hτ).tsum_mul_tsum ((summable_jacobiTheta₂_term_iff u τ).mpr hτ)
      hB_prod_norm.of_norm, ← shear.tsum_eq,
    hcomp.tsum_prod' (fun b => hcomp.comp_injective (Prod.mk_right_injective b))]
  refine tsum_congr fun n => ?_
  rw [← tsum_mul_right]
  refine tsum_congr fun k => ?_
  simp only [shear, Equiv.coe_fn_mk]
  rw [jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma wronskian_fourier (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun z => th1 z τ) u * th4 u τ - th1 u τ * deriv (fun z => th4 z τ) u =
      ∑' n : ℤ,
        (∑' k : ℤ, 2 * π * (-1 : ℂ) ^ n * ((n : ℂ) + 1 / 2 - 2 * (k : ℂ)) *
          cexp (π * I * ((((n - k : ℤ) : ℂ) + 1 / 2) ^ 2 + (k : ℂ) ^ 2) * τ)) *
          cexp (2 * π * I * ((n : ℂ) + 1 / 2) * u) := by
  let shear : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp }
  have hth1'_norm : Summable fun j : ℤ =>
      ‖2 * π * (-1 : ℂ) ^ j * ((j : ℂ) + 1 / 2) *
        cexp (2 * π * I * ((j : ℂ) + 1 / 2) * u + π * I * ((j : ℂ) + 1 / 2) ^ 2 * τ)‖ := by
    have h1 := ((summable_jacobiTheta₂'_term_iff (u + 1 / 2 + τ / 2) τ).mpr hτ).norm.mul_left
      ‖cexp (π * I * τ / 4 + π * I * u)‖
    have h2 := ((summable_jacobiTheta₂_term_iff (u + 1 / 2 + τ / 2) τ).mpr hτ).norm.mul_left
      ‖π * cexp (π * I * τ / 4 + π * I * u)‖
    refine (h1.add h2).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
    have hexp : ‖cexp (π * I * τ / 4 + π * I * u) *
        jacobiTheta₂_term j (u + 1 / 2 + τ / 2) τ‖ =
        ‖cexp (2 * π * I * ((j : ℂ) + 1 / 2) * u + π * I * ((j : ℂ) + 1 / 2) ^ 2 * τ)‖ := by
      rw [jacobiTheta₂_term, ← Complex.exp_add]
      have harg : π * I * τ / 4 + π * I * u +
          (2 * π * I * (j : ℂ) * (u + 1 / 2 + τ / 2) + π * I * (j : ℂ) ^ 2 * τ) =
          (j : ℂ) * (π * I) + (2 * π * I * ((j : ℂ) + 1 / 2) * u + π * I * ((j : ℂ) + 1 / 2) ^ 2 * τ) := by
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, norm_mul, norm_zpow]
      simp
    have hnorm_lhs :
        ‖2 * π * (-1 : ℂ) ^ j * ((j : ℂ) + 1 / 2) *
          cexp (2 * π * I * ((j : ℂ) + 1 / 2) * u + π * I * ((j : ℂ) + 1 / 2) ^ 2 * τ)‖ =
        ‖2 * π * ((j : ℂ) + 1 / 2) *
          (cexp (π * I * τ / 4 + π * I * u) * jacobiTheta₂_term j (u + 1 / 2 + τ / 2) τ)‖ := by
      simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, mul_one, ← hexp]
    rw [hnorm_lhs]
    have hsplit : 2 * π * ((j : ℂ) + 1 / 2) *
        (cexp (π * I * τ / 4 + π * I * u) * jacobiTheta₂_term j (u + 1 / 2 + τ / 2) τ) =
        (-I) * (cexp (π * I * τ / 4 + π * I * u) * jacobiTheta₂'_term j (u + 1 / 2 + τ / 2) τ) +
        (π * cexp (π * I * τ / 4 + π * I * u)) * jacobiTheta₂_term j (u + 1 / 2 + τ / 2) τ := by
      rw [jacobiTheta₂'_term]; ring_nf; simp only [I_sq]; ring
    rw [hsplit]
    calc
      ‖(-I) * (cexp (π * I * τ / 4 + π * I * u) * jacobiTheta₂'_term j (u + 1 / 2 + τ / 2) τ) +
          (π * cexp (π * I * τ / 4 + π * I * u)) * jacobiTheta₂_term j (u + 1 / 2 + τ / 2) τ‖
          ≤ ‖(-I) * (cexp (π * I * τ / 4 + π * I * u) * jacobiTheta₂'_term j (u + 1 / 2 + τ / 2) τ)‖ +
            ‖(π * cexp (π * I * τ / 4 + π * I * u)) * jacobiTheta₂_term j (u + 1 / 2 + τ / 2) τ‖ :=
        norm_add_le _ _
      _ = _ := by simp
  have hth4_norm : Summable fun k : ℤ =>
      ‖(-1 : ℂ) ^ k * cexp (2 * π * I * (k : ℂ) * u + π * I * (k : ℂ) ^ 2 * τ)‖ := by
    refine (summable_norm_jacobiTheta₂_term u hτ).congr fun k => ?_
    rw [jacobiTheta₂_term, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  have hth1_norm : Summable fun j : ℤ =>
      ‖-I * (-1 : ℂ) ^ j * cexp (2 * π * I * ((j : ℂ) + 1 / 2) * u + π * I * ((j : ℂ) + 1 / 2) ^ 2 * τ)‖ := by
    refine (summable_norm_th2_term u hτ).congr fun j => ?_
    rw [norm_mul, norm_mul, norm_neg, norm_I, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, one_mul]
  have hth4'_norm : Summable fun k : ℤ =>
      ‖2 * π * I * (k : ℂ) * (-1 : ℂ) ^ k * cexp (2 * π * I * (k : ℂ) * u + π * I * (k : ℂ) ^ 2 * τ)‖ := by
    refine (((summable_jacobiTheta₂'_term_iff u τ).mpr hτ).norm).congr fun k => ?_
    simp [jacobiTheta₂'_term, jacobiTheta₂_term, norm_zpow]
  have hth4_tsum : th4 u τ = ∑' k : ℤ, (-1 : ℂ) ^ k * cexp (2 * π * I * (k : ℂ) * u + π * I * (k : ℂ) ^ 2 * τ) := by
    rw [th4, jacobiTheta₂]
    refine tsum_congr fun k => ?_
    rw [jacobiTheta₂_term]
    have h1 : 2 * π * I * (k : ℂ) * (u + 1 / 2) + π * I * (k : ℂ) ^ 2 * τ =
        (k : ℂ) * (π * I) + (2 * π * I * (k : ℂ) * u + π * I * (k : ℂ) ^ 2 * τ) := by ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hP1 : Summable fun p : ℤ × ℤ =>
      (2 * π * (-1 : ℂ) ^ p.1 * ((p.1 : ℂ) + 1 / 2) *
        cexp (2 * π * I * ((p.1 : ℂ) + 1 / 2) * u + π * I * ((p.1 : ℂ) + 1 / 2) ^ 2 * τ)) *
      ((-1 : ℂ) ^ p.2 * cexp (2 * π * I * (p.2 : ℂ) * u + π * I * (p.2 : ℂ) ^ 2 * τ)) :=
    (hth1'_norm.mul_of_nonneg hth4_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) |>
      Summable.of_norm_bounded) fun p => by rw [norm_mul]
  have hP2 : Summable fun p : ℤ × ℤ =>
      (-I * (-1 : ℂ) ^ p.1 *
        cexp (2 * π * I * ((p.1 : ℂ) + 1 / 2) * u + π * I * ((p.1 : ℂ) + 1 / 2) ^ 2 * τ)) *
      (2 * π * I * (p.2 : ℂ) * (-1 : ℂ) ^ p.2 *
        cexp (2 * π * I * (p.2 : ℂ) * u + π * I * (p.2 : ℂ) ^ 2 * τ)) :=
    (hth1_norm.mul_of_nonneg hth4'_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) |>
      Summable.of_norm_bounded) fun p => by rw [norm_mul]
  have hcomp : Summable fun c : ℤ × ℤ =>
      (2 * π * (-1 : ℂ) ^ (shear c).1 * (((shear c).1 : ℂ) + 1 / 2) *
        cexp (2 * π * I * (((shear c).1 : ℂ) + 1 / 2) * u +
          π * I * (((shear c).1 : ℂ) + 1 / 2) ^ 2 * τ)) *
      ((-1 : ℂ) ^ (shear c).2 *
        cexp (2 * π * I * ((shear c).2 : ℂ) * u + π * I * ((shear c).2 : ℂ) ^ 2 * τ)) -
      (-I * (-1 : ℂ) ^ (shear c).1 *
        cexp (2 * π * I * (((shear c).1 : ℂ) + 1 / 2) * u +
          π * I * (((shear c).1 : ℂ) + 1 / 2) ^ 2 * τ)) *
      (2 * π * I * ((shear c).2 : ℂ) * (-1 : ℂ) ^ (shear c).2 *
        cexp (2 * π * I * ((shear c).2 : ℂ) * u + π * I * ((shear c).2 : ℂ) ^ 2 * τ)) :=
    (hP1.sub hP2).comp_injective shear.injective
  rw [(hasDerivAt_th1 u hτ).deriv, (hasDerivAt_th4 u hτ).deriv, hth4_tsum, th1_eq_tsum]
  rw [hth1'_norm.of_norm.tsum_mul_tsum hth4_norm.of_norm hP1,
    hth1_norm.of_norm.tsum_mul_tsum hth4'_norm.of_norm hP2, ← hP1.tsum_sub hP2,
    ← shear.tsum_eq, hcomp.tsum_prod' (fun b => hcomp.comp_injective (Prod.mk_right_injective b))]
  refine tsum_congr fun n => ?_
  rw [← tsum_mul_right]
  refine tsum_congr fun k => ?_
  simp only [shear, Equiv.coe_fn_mk]
  have hpow : (-1 : ℂ) ^ (n - k) * (-1 : ℂ) ^ k = (-1 : ℂ) ^ n := by
    rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]; simp
  have hexp :
      cexp (2 * π * I * (((n - k : ℤ) : ℂ) + 1 / 2) * u +
          π * I * (((n - k : ℤ) : ℂ) + 1 / 2) ^ 2 * τ) *
        cexp (2 * π * I * (k : ℂ) * u + π * I * (k : ℂ) ^ 2 * τ) =
      cexp (π * I * ((((n - k : ℤ) : ℂ) + 1 / 2) ^ 2 + (k : ℂ) ^ 2) * τ) *
        cexp (2 * π * I * ((n : ℂ) + 1 / 2) * u) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  calc
    2 * π * (-1 : ℂ) ^ (n - k) * (((n - k : ℤ) : ℂ) + 1 / 2) *
          cexp (2 * π * I * (((n - k : ℤ) : ℂ) + 1 / 2) * u +
            π * I * (((n - k : ℤ) : ℂ) + 1 / 2) ^ 2 * τ) *
          ((-1 : ℂ) ^ k * cexp (2 * π * I * (k : ℂ) * u + π * I * (k : ℂ) ^ 2 * τ)) -
        -I * (-1 : ℂ) ^ (n - k) *
          cexp (2 * π * I * (((n - k : ℤ) : ℂ) + 1 / 2) * u +
            π * I * (((n - k : ℤ) : ℂ) + 1 / 2) ^ 2 * τ) *
          (2 * π * I * (k : ℂ) * (-1 : ℂ) ^ k *
            cexp (2 * π * I * (k : ℂ) * u + π * I * (k : ℂ) ^ 2 * τ))
        = (2 * π * (((n - k : ℤ) : ℂ) + 1 / 2) + 2 * π * I * I * (k : ℂ)) *
            ((-1 : ℂ) ^ (n - k) * (-1 : ℂ) ^ k) *
            (cexp (2 * π * I * (((n - k : ℤ) : ℂ) + 1 / 2) * u +
                π * I * (((n - k : ℤ) : ℂ) + 1 / 2) ^ 2 * τ) *
              cexp (2 * π * I * (k : ℂ) * u + π * I * (k : ℂ) ^ 2 * τ)) := by ring
    _ = _ := by rw [hpow, hexp, mul_assoc (2 * (π : ℂ)) I I, Complex.I_mul_I]; push_cast; ring

lemma wronskian_theta_eq {t : ℝ} (ht : 0 < t) (u : ℂ) :
    deriv (fun z => th1 z (I * (t : ℂ))) u * th4 u (I * (t : ℂ)) -
      th1 u (I * (t : ℂ)) * deriv (fun z => th4 z (I * (t : ℂ))) u =
    (π : ℂ) * th01 (I * (t : ℂ)) ^ 2 * th2 u (I * (t : ℂ)) * th3 u (I * (t : ℂ)) := by
  set τ : ℂ := I * (t : ℂ)
  have hτ : 0 < τ.im := by simpa [τ] using ht
  let b : ℤ → ℂ := fun n =>
    ∑' k : ℤ, cexp (π * I * ((((n - k : ℤ) : ℂ) + 1 / 2) ^ 2 + (k : ℂ) ^ 2) * τ)
  let w : ℤ → ℂ := fun n =>
    ∑' k : ℤ, 2 * π * (-1 : ℂ) ^ n * ((n : ℂ) + 1 / 2 - 2 * (k : ℂ)) *
      cexp (π * I * ((((n - k : ℤ) : ℂ) + 1 / 2) ^ 2 + (k : ℂ) ^ 2) * τ)
  have hb_step : ∀ n : ℤ, b (n + 2) = cexp (π * I * (2 * (n : ℂ) + 3) * τ) * b n := by
    intro n
    simp only [b, ← tsum_mul_left]
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [Equiv.coe_addRight, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hb_sym : ∀ n : ℤ, b (-1 - n) = b n := by
    intro n
    simp only [b]
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [Equiv.neg_apply]
    congr 1; push_cast; ring
  have hw_step : ∀ n : ℤ, w (n + 2) = cexp (π * I * (2 * (n : ℂ) + 3) * τ) * w n := by
    intro n
    simp only [w, ← tsum_mul_left]
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [Equiv.coe_addRight]
    have hpow : (-1 : ℂ) ^ (n + 2) = (-1 : ℂ) ^ n := by
      rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]; norm_num
    rw [hpow, mul_left_comm (cexp _), ← Complex.exp_add]
    congr 1
    · push_cast; ring
    · congr 1; push_cast; ring
  have hw_sym : ∀ n : ℤ, w (-1 - n) = w n := by
    intro n
    simp only [w]
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [Equiv.neg_apply]
    have hpow : (-1 : ℂ) ^ (-1 - n) = -(-1 : ℂ) ^ n := by
      rw [zpow_sub₀ (neg_ne_zero.mpr one_ne_zero), div_eq_mul_inv, neg_one_zpow_inv]
      norm_num
    rw [hpow]
    have harg : π * I * ((((-1 - n - -k : ℤ) : ℂ) + 1 / 2) ^ 2 + ((-k : ℤ) : ℂ) ^ 2) * τ =
        π * I * ((((n - k : ℤ) : ℂ) + 1 / 2) ^ 2 + (k : ℂ) ^ 2) * τ := by
      push_cast; ring
    rw [harg]
    push_cast; ring
  have hb_eq := fourier_recurrence_eq hb_step hb_sym
  have hw_eq := fourier_recurrence_eq hw_step hw_sym
  have hrel : ∀ z : ℂ,
      b 0 * (deriv (fun s => th1 s τ) z * th4 z τ - th1 z τ * deriv (fun s => th4 s τ) z) =
        w 0 * (th2 z τ * th3 z τ) := by
    intro z
    have hB : th2 z τ * th3 z τ =
        b 0 * ∑' n : ℤ, cexp (π * I * ((n : ℂ) * ((n : ℂ) + 1) / 2) * τ) *
          cexp (2 * π * I * ((n : ℂ) + 1 / 2) * z) := by
      rw [th2_mul_th3_fourier z hτ, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      change b n * _ = _
      rw [hb_eq n]; ring
    have hW : deriv (fun s => th1 s τ) z * th4 z τ - th1 z τ * deriv (fun s => th4 s τ) z =
        w 0 * ∑' n : ℤ, cexp (π * I * ((n : ℂ) * ((n : ℂ) + 1) / 2) * τ) *
          cexp (2 * π * I * ((n : ℂ) + 1 / 2) * z) := by
      rw [wronskian_fourier z hτ, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      change w n * _ = _
      rw [hw_eq n]; ring
    rw [hB, hW]; ring
  -- Show b 0 ≠ 0 (sum of strictly positive reals on τ = I * t)
  have hb0_ne : b 0 ≠ 0 := by
    have hterm : ∀ k : ℤ,
        cexp (π * I * ((((0 - k : ℤ) : ℂ) + 1 / 2) ^ 2 + (k : ℂ) ^ 2) * τ) =
          (Real.exp (-π * t * ((-(k : ℝ) + 1 / 2) ^ 2 + (k : ℝ) ^ 2)) : ℂ) := by
      intro k
      rw [Complex.ofReal_exp]
      congr 1; simp only [τ]; push_cast; ring_nf; simp only [I_sq]; ring
    have hsumR : Summable fun k : ℤ => Real.exp (-π * t * ((-(k : ℝ) + 1 / 2) ^ 2 + (k : ℝ) ^ 2)) := by
      have h := (summable_norm_jacobiTheta₂_term 0 hτ)
      refine h.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun k => ?_
      rw [norm_jacobiTheta₂_term]
      have him : τ.im = t := by simp [τ]
      rw [him, Complex.zero_im, mul_zero, sub_zero, Real.exp_le_exp]
      have hpit : 0 < π * t := mul_pos Real.pi_pos ht
      nlinarith [sq_nonneg (-(k : ℝ) + 1 / 2)]
    have hb0_eq : b 0 = ((∑' k : ℤ, Real.exp (-π * t * ((-(k : ℝ) + 1 / 2) ^ 2 + (k : ℝ) ^ 2)) : ℝ) : ℂ) := by
      simp only [b]
      rw [Complex.ofReal_tsum]
      exact tsum_congr hterm
    rw [hb0_eq, Complex.ofReal_ne_zero]
    have hpos : 0 < ∑' k : ℤ, Real.exp (-π * t * ((-(k : ℝ) + 1 / 2) ^ 2 + (k : ℝ) ^ 2)) := by
      have h0 : 0 < Real.exp (-π * t * ((-(0 : ℝ) + 1 / 2) ^ 2 + (0 : ℝ) ^ 2)) := Real.exp_pos _
      have hle : Real.exp (-π * t * ((-(0 : ℝ) + 1 / 2) ^ 2 + (0 : ℝ) ^ 2)) ≤
          ∑' k : ℤ, Real.exp (-π * t * ((-(k : ℝ) + 1 / 2) ^ 2 + (k : ℝ) ^ 2)) := by
        simpa using hsumR.le_tsum (0 : ℤ) (fun k _ => (Real.exp_pos _).le)
      linarith
    exact hpos.ne'
  -- Plug in z = 0 to solve for w 0 / b 0 = pi * th01^2
  have hrel0 := hrel 0
  rw [th1_zero, zero_mul, sub_zero, th1_deriv_zero_eq ht] at hrel0
  have h00_ne : th00 τ ≠ 0 := by
    obtain ⟨r, hr, h⟩ := th00_real_pos ht
    rw [h]; exact Complex.ofReal_ne_zero.mpr hr.ne'
  have h10_ne : th10 τ ≠ 0 := by
    obtain ⟨r, hr, h⟩ := th10_real_pos ht
    rw [h]; exact Complex.ofReal_ne_zero.mpr hr.ne'
  have hw0_eq : w 0 = b 0 * ((π : ℂ) * th01 τ ^ 2) := by
    have h1 : w 0 * (th10 τ * th00 τ) = b 0 * ((π : ℂ) * th01 τ ^ 2) * (th10 τ * th00 τ) := by
      change w 0 * (th2 0 τ * th3 0 τ) = _
      rw [← hrel0]
      change b 0 * ((π : ℂ) * th00 τ * th01 τ * th10 τ * th01 τ) = _
      ring
    exact mul_right_cancel₀ (mul_ne_zero h10_ne h00_ne) h1
  have hrelu := hrel u
  rw [hw0_eq] at hrelu
  have h2 : b 0 * (deriv (fun s => th1 s τ) u * th4 u τ - th1 u τ * deriv (fun s => th4 s τ) u) =
      b 0 * ((π : ℂ) * th01 τ ^ 2 * th2 u τ * th3 u τ) := by
    rw [hrelu]; ring
  exact mul_left_cancel₀ hb0_ne h2

/-! ### Section 2C: Connection to elliptic integrals K(k), q(k), and sn(K(k)/7; k) -/

lemma neg_I_mul_I_mul_ofReal_cpow_half {t : ℝ} (ht : 0 < t) :
    (-I * (I * (t : ℂ))) ^ (1 / 2 : ℂ) = (Real.sqrt t : ℂ) := by
  have h1 : -I * (I * (t : ℂ)) = (t : ℂ) := by ring_nf; simp only [I_sq]; ring
  rw [h1, Real.sqrt_eq_rpow, Complex.ofReal_cpow ht.le]
  push_cast; rfl

lemma th00_inv_I_mul {t : ℝ} (ht : 0 < t) :
    th00 (I * ((t⁻¹ : ℝ) : ℂ)) = (Real.sqrt t : ℂ) * th00 (I * (t : ℂ)) := by
  have hfe := jacobiTheta₂_functional_equation 0 (I * (t : ℂ))
  have hS : (-1 : ℂ) / (I * (t : ℂ)) = I * ((t⁻¹ : ℝ) : ℂ) := by
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [Complex.ofReal_inv]
    field_simp [ht', Complex.I_ne_zero]
    simp only [I_sq]
  rw [neg_I_mul_I_mul_ofReal_cpow_half ht, hS] at hfe
  simp only [zero_pow two_ne_zero, mul_zero, zero_div, Complex.exp_zero, mul_one] at hfe
  have hsq : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  rw [th00, th3, th00, th3]
  calc
    jacobiTheta₂ 0 (I * ((t⁻¹ : ℝ) : ℂ))
        = (Real.sqrt t : ℂ) * (1 / (Real.sqrt t : ℂ) * jacobiTheta₂ 0 (I * ((t⁻¹ : ℝ) : ℂ))) := by
          field_simp [hsq]
    _ = (Real.sqrt t : ℂ) * jacobiTheta₂ 0 (I * (t : ℂ)) := by rw [← hfe]

lemma th10_inv_I_mul {t : ℝ} (ht : 0 < t) :
    th10 (I * ((t⁻¹ : ℝ) : ℂ)) = (Real.sqrt t : ℂ) * th01 (I * (t : ℂ)) := by
  have hfe := jacobiTheta₂_functional_equation (1 / 2) (I * (t : ℂ))
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hS : (-1 : ℂ) / (I * (t : ℂ)) = I * ((t⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]
    field_simp [ht', Complex.I_ne_zero]
    simp only [I_sq]
  have hz : (1 / 2 : ℂ) / (I * (t : ℂ)) = -(I * ((t⁻¹ : ℝ) : ℂ) / 2) := by
    rw [Complex.ofReal_inv]
    field_simp [ht', Complex.I_ne_zero]
    simp only [I_sq]; ring
  have hexp : -(π : ℂ) * I * (1 / 2 : ℂ) ^ 2 / (I * (t : ℂ)) =
      π * I * (I * ((t⁻¹ : ℝ) : ℂ)) / 4 + π * I * 0 := by
    rw [Complex.ofReal_inv]
    field_simp [ht', Complex.I_ne_zero]
    ring_nf; simp only [I_sq]; ring
  rw [neg_I_mul_I_mul_ofReal_cpow_half ht, hS, hz, jacobiTheta₂_neg_left, hexp] at hfe
  have hsq : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  rw [th10, th2, th01, th4, zero_add, zero_add]
  calc
    cexp (π * I * (I * ((t⁻¹ : ℝ) : ℂ)) / 4 + π * I * 0) *
        jacobiTheta₂ (I * ((t⁻¹ : ℝ) : ℂ) / 2) (I * ((t⁻¹ : ℝ) : ℂ))
        = (Real.sqrt t : ℂ) * (1 / (Real.sqrt t : ℂ) *
            cexp (π * I * (I * ((t⁻¹ : ℝ) : ℂ)) / 4 + π * I * 0) *
            jacobiTheta₂ (I * ((t⁻¹ : ℝ) : ℂ) / 2) (I * ((t⁻¹ : ℝ) : ℂ))) := by
          field_simp [hsq]
    _ = (Real.sqrt t : ℂ) * jacobiTheta₂ (1 / 2) (I * (t : ℂ)) := by rw [← hfe]

lemma th01_inv_I_mul {t : ℝ} (ht : 0 < t) :
    th01 (I * ((t⁻¹ : ℝ) : ℂ)) = (Real.sqrt t : ℂ) * th10 (I * (t : ℂ)) := by
  have h := th10_inv_I_mul (inv_pos.mpr ht)
  rw [inv_inv, Real.sqrt_inv] at h
  have hsq : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  calc
    th01 (I * ((t⁻¹ : ℝ) : ℂ))
        = (Real.sqrt t : ℂ) * ((Real.sqrt t : ℂ)⁻¹ * th01 (I * ((t⁻¹ : ℝ) : ℂ))) := by
          field_simp [hsq]
    _ = (Real.sqrt t : ℂ) * th10 (I * (t : ℂ)) := by
          rw [Complex.ofReal_inv] at h
          rw [← h]

noncomputable def kOf (t : ℝ) : ℝ :=
  (th10 (I * (t : ℂ))).re ^ 2 / (th00 (I * (t : ℂ))).re ^ 2

lemma kOf_mem_Ioo {t : ℝ} (ht : 0 < t) : 0 < kOf t ∧ kOf t < 1 := by
  obtain ⟨r00, hr00_pos, hr00⟩ := th00_real_pos ht
  obtain ⟨r01, hr01_pos, hr01⟩ := th01_real_pos ht
  obtain ⟨r10, hr10_pos, hr10⟩ := th10_real_pos ht
  have h4 := th00_pow_four_eq (τ := I * (t : ℂ)) (by simpa using ht)
  rw [hr00, hr01, hr10] at h4
  have h4R : r00 ^ 4 = r10 ^ 4 + r01 ^ 4 := by
    have := congrArg Complex.re h4
    simpa [← Complex.ofReal_pow, ← Complex.ofReal_add] using this
  have hk_eq : kOf t = r10 ^ 2 / r00 ^ 2 := by simp [kOf, hr00, hr10]
  rw [hk_eq]
  refine ⟨div_pos (sq_pos_of_pos hr10_pos) (sq_pos_of_pos hr00_pos), ?_⟩
  rw [div_lt_one (sq_pos_of_pos hr00_pos)]
  have hlt4 : r10 ^ 4 < r00 ^ 4 := by nlinarith [pow_pos hr01_pos 4]
  nlinarith [sq_pos_of_pos hr10_pos, sq_pos_of_pos hr00_pos]

lemma sqrt_one_sub_kOf_sq {t : ℝ} (ht : 0 < t) :
    Real.sqrt (1 - kOf t ^ 2) = kOf t⁻¹ := by
  obtain ⟨r00, hr00_pos, hr00⟩ := th00_real_pos ht
  obtain ⟨r01, hr01_pos, hr01⟩ := th01_real_pos ht
  obtain ⟨r10, hr10_pos, hr10⟩ := th10_real_pos ht
  have h4 := th00_pow_four_eq (τ := I * (t : ℂ)) (by simpa using ht)
  rw [hr00, hr01, hr10] at h4
  have h4R : r00 ^ 4 = r10 ^ 4 + r01 ^ 4 := by
    have := congrArg Complex.re h4
    simpa [← Complex.ofReal_pow, ← Complex.ofReal_add] using this
  have h00_inv := th00_inv_I_mul ht
  have h10_inv := th10_inv_I_mul ht
  rw [hr00] at h00_inv
  rw [hr01] at h10_inv
  have h00_re : (th00 (I * ((t⁻¹ : ℝ) : ℂ))).re = Real.sqrt t * r00 := by
    rw [h00_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h10_re : (th10 (I * ((t⁻¹ : ℝ) : ℂ))).re = Real.sqrt t * r01 := by
    rw [h10_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hkinv : kOf t⁻¹ = r01 ^ 2 / r00 ^ 2 := by
    rw [kOf, h10_re, h00_re]
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    rw [mul_pow, mul_pow, hsq]
    field_simp [ht.ne', hr00_pos.ne']
  have hk : kOf t = r10 ^ 2 / r00 ^ 2 := by simp [kOf, hr00, hr10]
  rw [hkinv, hk]
  have h1 : 1 - (r10 ^ 2 / r00 ^ 2) ^ 2 = (r01 ^ 2 / r00 ^ 2) ^ 2 := by
    field_simp [hr00_pos.ne']
    linarith
  rw [h1, Real.sqrt_sq (by positivity)]

lemma hasDerivAt_ellipticF {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (x : ℝ) :
    HasDerivAt (fun φ => ellipticF φ k) (1 / Real.sqrt (1 - k ^ 2 * Real.sin x ^ 2)) x := by
  have hpos : ∀ y : ℝ, 0 < 1 - k ^ 2 * Real.sin y ^ 2 := by
    intro y
    have hsin : Real.sin y ^ 2 ≤ 1 := Real.sin_sq_le_one y
    have hk2 : k ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg k, sq_nonneg (Real.sin y)]
  have hcont : Continuous fun y : ℝ => 1 / Real.sqrt (1 - k ^ 2 * Real.sin y ^ 2) := by
    refine Continuous.div continuous_const ?_ (fun y => (Real.sqrt_pos.mpr (hpos y)).ne')
    exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter _ _)
    hcont.continuousAt

lemma ellipticF_strictMono {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    StrictMono (fun φ => ellipticF φ k) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_ellipticF hk0 hk1 x).deriv]
  have hsin : Real.sin x ^ 2 ≤ 1 := Real.sin_sq_le_one x
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hpos : 0 < 1 - k ^ 2 * Real.sin x ^ 2 := by nlinarith [sq_nonneg k, sq_nonneg (Real.sin x)]
  exact div_pos one_pos (Real.sqrt_pos.mpr hpos)

lemma ellipticF_theta_eq {t : ℝ} (ht : 0 < t) :
    ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
      let r00 := (th00 (I * (t : ℂ))).re
      let r10 := (th10 (I * (t : ℂ))).re
      let S := (r00 / r10) * ((th1 (u : ℂ) (I * (t : ℂ))).re / (th4 (u : ℂ) (I * (t : ℂ))).re)
      ellipticF (Real.arcsin S) (kOf t) = π * r00 ^ 2 * u := by
  set τ : ℂ := I * (t : ℂ)
  have hτ : 0 < τ.im := by simpa [τ] using ht
  obtain ⟨r00, hr00_pos, hr00⟩ := th00_real_pos ht
  obtain ⟨r01, hr01_pos, hr01⟩ := th01_real_pos ht
  obtain ⟨r10, hr10_pos, hr10⟩ := th10_real_pos ht
  have hk := kOf_mem_Ioo ht
  have hk_eq : kOf t = r10 ^ 2 / r00 ^ 2 := by simp [kOf, hr00, hr10]
  have hr00_re : (th00 τ).re = r00 := by simp [τ, hr00]
  have hr01_re : (th01 τ).re = r01 := by simp [τ, hr01]
  have hr10_re : (th10 τ).re = r10 := by simp [τ, hr10]
  let S : ℝ → ℝ := fun u => (r00 / r10) * ((th1 (u : ℂ) τ).re / (th4 (u : ℂ) τ).re)
  let C : ℝ → ℝ := fun u => (r01 / r10) * ((th2 (u : ℂ) τ).re / (th4 (u : ℂ) τ).re)
  let D : ℝ → ℝ := fun u => (r01 / r00) * ((th3 (u : ℂ) τ).re / (th4 (u : ℂ) τ).re)
  -- Helper: th1, th2, th3, th4 are real on real u
  have hreal1 : ∀ u : ℝ, th1 (u : ℂ) τ = ((th1 (u : ℂ) τ).re : ℂ) := fun u => by
    obtain ⟨P, _, _, h⟩ := th1_prod_formula ht u
    simp only [τ, h, Complex.ofReal_re]
  have hreal2 : ∀ u : ℝ, th2 (u : ℂ) τ = ((th2 (u : ℂ) τ).re : ℂ) := fun u => by
    obtain ⟨P, _, _, h⟩ := th2_prod_formula ht u
    simp only [τ, h, Complex.ofReal_re]
  have hreal3 : ∀ u : ℝ, th3 (u : ℂ) τ = ((th3 (u : ℂ) τ).re : ℂ) := fun u => by
    obtain ⟨r, _, h⟩ := th3_real_pos ht u
    simp only [τ, h, Complex.ofReal_re]
  have hreal4 : ∀ u : ℝ, th4 (u : ℂ) τ = ((th4 (u : ℂ) τ).re : ℂ) := fun u => by
    obtain ⟨r, _, h⟩ := th4_real_pos ht u
    simp only [τ, h, Complex.ofReal_re]
  have hth4_pos : ∀ u : ℝ, 0 < (th4 (u : ℂ) τ).re := fun u => by
    obtain ⟨r, hr, h⟩ := th4_real_pos ht u
    simp only [τ, h, Complex.ofReal_re]; exact hr
  have hth3_pos : ∀ u : ℝ, 0 < (th3 (u : ℂ) τ).re := fun u => by
    obtain ⟨r, hr, h⟩ := th3_real_pos ht u
    simp only [τ, h, Complex.ofReal_re]; exact hr
  -- Pythagorean identities for S, C, D
  have hSC : ∀ u : ℝ, S u ^ 2 + C u ^ 2 = 1 := by
    intro u
    have h := th_pythagorean1 (u : ℂ) hτ
    rw [hr00, hr01, hr10, hreal1 u, hreal2 u, hreal4 u] at h
    have hR : r00 ^ 2 * (th1 (u : ℂ) τ).re ^ 2 + r01 ^ 2 * (th2 (u : ℂ) τ).re ^ 2 =
        r10 ^ 2 * (th4 (u : ℂ) τ).re ^ 2 := by
      have := congrArg Complex.re h
      simpa [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add] using this
    simp only [S, C]
    field_simp [hr10_pos.ne', (hth4_pos u).ne']
    linarith
  have hSD : ∀ u : ℝ, kOf t ^ 2 * S u ^ 2 + D u ^ 2 = 1 := by
    intro u
    have h := th_pythagorean2 (u : ℂ) hτ
    rw [hr00, hr01, hr10, hreal1 u, hreal3 u, hreal4 u] at h
    have hR : r10 ^ 2 * (th1 (u : ℂ) τ).re ^ 2 + r01 ^ 2 * (th3 (u : ℂ) τ).re ^ 2 =
        r00 ^ 2 * (th4 (u : ℂ) τ).re ^ 2 := by
      have := congrArg Complex.re h
      simpa [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add] using this
    simp only [S, D, hk_eq]
    field_simp [hr00_pos.ne', hr10_pos.ne', (hth4_pos u).ne']
    nlinarith
  -- Derivative of S
  have hS_deriv : ∀ u : ℝ, HasDerivAt S (π * r00 ^ 2 * C u * D u) u := by
    intro u
    have hd1C := (hasDerivAt_th1 (u : ℂ) hτ).comp_ofReal
    have hd4C := (hasDerivAt_th4 (u : ℂ) hτ).comp_ofReal
    have hd1 : HasDerivAt (fun x : ℝ => (th1 (x : ℂ) τ).re) (deriv (fun z => th1 z τ) (u : ℂ)).re u := by
      rw [(hasDerivAt_th1 (u : ℂ) hτ).deriv]
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hd1C
    have hd4 : HasDerivAt (fun x : ℝ => (th4 (x : ℂ) τ).re) (deriv (fun z => th4 z τ) (u : ℂ)).re u := by
      rw [(hasDerivAt_th4 (u : ℂ) hτ).deriv]
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hd4C
    have hquot := (hd1.div hd4 (hth4_pos u).ne').const_mul (r00 / r10)
    -- Compute the numerator from wronskian_theta_eq
    have hw := wronskian_theta_eq ht (u : ℂ)
    rw [hr01, hreal2 u, hreal3 u, hreal1 u, hreal4 u] at hw
    have hwR : (deriv (fun z => th1 z τ) (u : ℂ)).re * (th4 (u : ℂ) τ).re -
        (th1 (u : ℂ) τ).re * (deriv (fun z => th4 z τ) (u : ℂ)).re =
        π * r01 ^ 2 * (th2 (u : ℂ) τ).re * (th3 (u : ℂ) τ).re := by
      have h1 := congrArg Complex.re hw
      have hl : (deriv (fun z => th1 z τ) (u : ℂ) * ((th4 (u : ℂ) τ).re : ℂ) -
          ((th1 (u : ℂ) τ).re : ℂ) * deriv (fun z => th4 z τ) (u : ℂ)).re =
          (deriv (fun z => th1 z τ) (u : ℂ)).re * (th4 (u : ℂ) τ).re -
          (th1 (u : ℂ) τ).re * (deriv (fun z => th4 z τ) (u : ℂ)).re := by
        simp [Complex.mul_re]
      rw [hl] at h1
      simpa [← Complex.ofReal_pow, ← Complex.ofReal_mul] using h1
    have hval : (r00 / r10) * (((deriv (fun z => th1 z τ) (u : ℂ)).re * (th4 (u : ℂ) τ).re -
        (th1 (u : ℂ) τ).re * (deriv (fun z => th4 z τ) (u : ℂ)).re) / (th4 (u : ℂ) τ).re ^ 2) =
        π * r00 ^ 2 * C u * D u := by
      rw [hwR]
      simp only [C, D]
      field_simp [hr00_pos.ne', hr10_pos.ne', (hth4_pos u).ne']
    rw [hval] at hquot
    exact hquot
  -- Define g(u) = ellipticF (arcsin (S u)) (kOf t) - pi * r00^2 * u
  let g : ℝ → ℝ := fun u => ellipticF (Real.arcsin (S u)) (kOf t) - π * r00 ^ 2 * u
  have hg_cont : Continuous g := by
    have hS_cont : Continuous S := continuous_iff_continuousAt.mpr fun u => (hS_deriv u).continuousAt
    have hF_cont : Continuous (fun φ => ellipticF φ (kOf t)) :=
      continuous_iff_continuousAt.mpr fun φ => (hasDerivAt_ellipticF hk.1 hk.2 φ).continuousAt
    exact (hF_cont.comp (Real.continuous_arcsin.comp hS_cont)).sub (continuous_const.mul continuous_id)
  have hg_zero : g 0 = 0 := by
    have hS0 : S 0 = 0 := by simp [S, th1_zero]
    simp [g, hS0, ellipticF]
  have hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt g 0 u := by
    intro u hu
    have hC_pos : 0 < C u := by
      obtain ⟨r2, hr2, h2⟩ := th2_real_pos ht hu.1.le hu.2
      simp only [C, τ, h2, Complex.ofReal_re]
      exact mul_pos (div_pos hr01_pos hr10_pos) (div_pos hr2 (hth4_pos u))
    have hD_pos : 0 < D u := by
      simp only [D]
      exact mul_pos (div_pos hr01_pos hr00_pos) (div_pos (hth3_pos u) (hth4_pos u))
    have hS_sq_lt : S u ^ 2 < 1 := by nlinarith [hSC u, sq_pos_of_pos hC_pos]
    have hS_ne1 : S u ≠ 1 := fun h => by rw [h] at hS_sq_lt; norm_num at hS_sq_lt
    have hS_ne_neg1 : S u ≠ -1 := fun h => by rw [h] at hS_sq_lt; norm_num at hS_sq_lt
    have hS_abs : -1 ≤ S u ∧ S u ≤ 1 := ⟨by nlinarith [sq_nonneg (S u + 1)], by nlinarith [sq_nonneg (S u - 1)]⟩
    have hsqrt_C : Real.sqrt (1 - S u ^ 2) = C u := by
      have : 1 - S u ^ 2 = C u ^ 2 := by linarith [hSC u]
      rw [this, Real.sqrt_sq hC_pos.le]
    have hsqrt_D : Real.sqrt (1 - kOf t ^ 2 * Real.sin (Real.arcsin (S u)) ^ 2) = D u := by
      rw [Real.sin_arcsin hS_abs.1 hS_abs.2]
      have : 1 - kOf t ^ 2 * S u ^ 2 = D u ^ 2 := by linarith [hSD u]
      rw [this, Real.sqrt_sq hD_pos.le]
    have hphi : HasDerivAt (fun x => Real.arcsin (S x)) (π * r00 ^ 2 * D u) u := by
      have h1 := (Real.hasDerivAt_arcsin hS_ne_neg1 hS_ne1).comp u (hS_deriv u)
      rw [hsqrt_C] at h1
      have heq : 1 / C u * (π * r00 ^ 2 * C u * D u) = π * r00 ^ 2 * D u := by
        field_simp [hC_pos.ne']
      rw [heq] at h1
      exact h1
    have hFphi : HasDerivAt (fun x => ellipticF (Real.arcsin (S x)) (kOf t)) (π * r00 ^ 2) u := by
      have h1 := (hasDerivAt_ellipticF hk.1 hk.2 (Real.arcsin (S u))).comp u hphi
      rw [hsqrt_D] at h1
      have heq : 1 / D u * (π * r00 ^ 2 * D u) = π * r00 ^ 2 := by
        field_simp [hD_pos.ne']
      rw [heq] at h1
      exact h1
    have hlin : HasDerivAt (fun x => π * r00 ^ 2 * x) (π * r00 ^ 2) u := by
      simpa using (hasDerivAt_id u).const_mul (π * r00 ^ 2)
    have hsub := hFphi.sub hlin
    rw [sub_self] at hsub
    exact hsub
  intro u hu
  simp only [hr00_re, hr10_re]
  change ellipticF (Real.arcsin (S u)) (kOf t) = π * r00 ^ 2 * u
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · have hS0 : S 0 = 0 := by simp [S, th1_zero]
    simp [hS0, ellipticF]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hu_pos
      hg_cont.continuousOn (fun x hx => hg_deriv x ⟨hx.1, lt_of_lt_of_le hx.2 hu.2⟩)
    rw [hg_zero, sub_zero, sub_zero] at hslope
    have hgu : g u = 0 := by
      have := (div_eq_zero_iff.mp hslope.symm).resolve_right hu_pos.ne'
      exact this
    linarith [show g u = ellipticF (Real.arcsin (S u)) (kOf t) - π * r00 ^ 2 * u from rfl]

lemma ellipticK_kOf {t : ℝ} (ht : 0 < t) :
    ellipticK (kOf t) = (π / 2) * (th00 (I * (t : ℂ))).re ^ 2 := by
  have h := ellipticF_theta_eq ht (1 / 2) ⟨by norm_num, le_rfl⟩
  have h1 : (th1 ((1 / 2 : ℝ) : ℂ) (I * (t : ℂ))).re = (th10 (I * (t : ℂ))).re := by
    have : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; rfl
    rw [this, th1_half]
  have h4 : (th4 ((1 / 2 : ℝ) : ℂ) (I * (t : ℂ))).re = (th00 (I * (t : ℂ))).re := by
    have : ((1 / 2 : ℝ) : ℂ) + 1 / 2 = 0 + 1 := by push_cast; ring
    rw [th4, this, jacobiTheta₂_add_left, ← th3, ← th00]
  obtain ⟨r00, hr00_pos, hr00⟩ := th00_real_pos ht
  obtain ⟨r10, hr10_pos, hr10⟩ := th10_real_pos ht
  dsimp only at h
  rw [h1, h4, hr00, hr10] at h
  simp only [Complex.ofReal_re] at h
  have hS1 : r00 / r10 * (r10 / r00) = 1 := by field_simp [hr00_pos.ne', hr10_pos.ne']
  rw [hS1, Real.arcsin_one] at h
  change ellipticF (π / 2) (kOf t) = (π / 2) * (th00 (I * (t : ℂ))).re ^ 2
  rw [hr00, Complex.ofReal_re]
  linarith

lemma ellipticNome_kOf {t : ℝ} (ht : 0 < t) :
    ellipticNome (kOf t) = Real.exp (-π * t) := by
  rw [ellipticNome, sqrt_one_sub_kOf_sq ht, ellipticK_kOf (inv_pos.mpr ht), ellipticK_kOf ht]
  obtain ⟨r00, hr00_pos, hr00⟩ := th00_real_pos ht
  have h00_inv := th00_inv_I_mul ht
  rw [hr00] at h00_inv
  have h00_re : (th00 (I * ((t⁻¹ : ℝ) : ℂ))).re = Real.sqrt t * r00 := by
    rw [h00_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h00_re, hr00, Complex.ofReal_re, mul_pow, Real.sq_sqrt ht.le]
  congr 1
  field_simp [Real.pi_ne_zero, hr00_pos.ne']

lemma jacobiSn_div_seven_kOf {t : ℝ} (ht : 0 < t) :
    (jacobiSn ((1 : ℕ) * ellipticK (kOf t) / (7 : ℕ)) (kOf t) : ℂ) =
      (th00 (I * (t : ℂ)) / th10 (I * (t : ℂ))) *
        (th1 (1 / 14 : ℂ) (I * (t : ℂ)) / th4 (1 / 14 : ℂ) (I * (t : ℂ))) := by
  set τ : ℂ := I * (t : ℂ)
  have hk := kOf_mem_Ioo ht
  obtain ⟨r00, hr00_pos, hr00⟩ := th00_real_pos ht
  obtain ⟨r10, hr10_pos, hr10⟩ := th10_real_pos ht
  obtain ⟨r1, hr1_pos, hr1⟩ := th1_real_pos ht (u := 1 / 14) (by norm_num) (by norm_num)
  obtain ⟨r4, hr4_pos, hr4⟩ := th4_real_pos ht (1 / 14)
  obtain ⟨r2, hr2_pos, hr2⟩ := th2_real_pos ht (u := 1 / 14) (by norm_num) (by norm_num)
  obtain ⟨r01, hr01_pos, hr01⟩ := th01_real_pos ht
  set S : ℝ := (r00 / r10) * (r1 / r4)
  have h14C : ((1 / 14 : ℝ) : ℂ) = (1 / 14 : ℂ) := by push_cast; rfl
  have hF := ellipticF_theta_eq ht (1 / 14) ⟨by norm_num, by norm_num⟩
  dsimp only at hF
  rw [hr00, hr10, hr1, hr4] at hF
  simp only [Complex.ofReal_re] at hF
  have hK := ellipticK_kOf ht
  rw [hr00, Complex.ofReal_re] at hK
  have hF_eq : ellipticF (Real.arcsin S) (kOf t) = (1 : ℕ) * ellipticK (kOf t) / (7 : ℕ) := by
    rw [hF, hK]; push_cast; ring
  -- Check 0 ≤ S ≤ 1 so arcsin S ∈ [0, π/2]
  have hS_pos : 0 < S := mul_pos (div_pos hr00_pos hr10_pos) (div_pos hr1_pos hr4_pos)
  have hS_le1 : S ≤ 1 := by
    have hτ : 0 < τ.im := by simpa [τ] using ht
    have hpy := th_pythagorean1 (1 / 14 : ℂ) hτ
    rw [hr00, hr01, hr10, ← h14C, hr1, hr2, hr4] at hpy
    have hR : r00 ^ 2 * r1 ^ 2 + r01 ^ 2 * r2 ^ 2 = r10 ^ 2 * r4 ^ 2 := by
      have := congrArg Complex.re hpy
      simpa [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add] using this
    have hS2 : S ^ 2 ≤ 1 := by
      simp only [S]
      have : (r00 / r10 * (r1 / r4)) ^ 2 = r00 ^ 2 * r1 ^ 2 / (r10 ^ 2 * r4 ^ 2) := by ring
      rw [this, div_le_one (mul_pos (sq_pos_of_pos hr10_pos) (sq_pos_of_pos hr4_pos))]
      nlinarith [sq_nonneg r01, sq_nonneg r2]
    nlinarith
  have hphi0 : 0 ≤ Real.arcsin S := Real.arcsin_nonneg.mpr hS_pos.le
  have hphi1 : Real.arcsin S ≤ π / 2 := Real.arcsin_le_pi_div_two S
  have hex : ∃ φ : ℝ, 0 ≤ φ ∧ φ ≤ π / 2 ∧ ellipticF φ (kOf t) = (1 : ℕ) * ellipticK (kOf t) / (7 : ℕ) :=
    ⟨Real.arcsin S, hphi0, hphi1, hF_eq⟩
  have hspec := Classical.epsilon_spec hex
  have heps : (Classical.epsilon fun φ : ℝ =>
      0 ≤ φ ∧ φ ≤ π / 2 ∧ ellipticF φ (kOf t) = (1 : ℕ) * ellipticK (kOf t) / (7 : ℕ)) =
      Real.arcsin S :=
    (ellipticF_strictMono hk.1 hk.2).injective (hspec.2.2.trans hF_eq.symm)
  rw [jacobiSn, heps, Real.sin_arcsin (by linarith) hS_le1]
  rw [hr00, hr10, ← h14C, hr1, hr4]
  simp only [S]
  push_cast; rfl

/-! ### Section 3: Quadratic Gauss sums, Landsberg-Schaar reciprocity, and SL_2(Z) transformation -/

noncomputable def quadGauss (a : ℤ) (c : ℕ) : ℂ :=
  ∑ r ∈ Finset.range c, cexp (π * I * (a : ℂ) * (r : ℂ) ^ 2 / (c : ℂ))

lemma cexp_pi_I_even_int (k : ℤ) (hk : Even k) : cexp (π * I * (k : ℂ)) = 1 := by
  obtain ⟨m, rfl⟩ := hk
  have h : π * I * ((m + m : ℤ) : ℂ) = (m : ℂ) * (2 * π * I) := by push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma quadGauss_term_congr {a : ℤ} {c : ℕ} (hc : 0 < c) (heven : Even (a * (c : ℤ)))
    {r₁ r₂ : ℤ} (hmod : (c : ℤ) ∣ r₁ - r₂) :
    cexp (π * I * (a : ℂ) * (r₁ : ℂ) ^ 2 / (c : ℂ)) =
      cexp (π * I * (a : ℂ) * (r₂ : ℂ) ^ 2 / (c : ℂ)) := by
  obtain ⟨q, hq⟩ := hmod
  have hr1 : r₁ = r₂ + (c : ℤ) * q := by omega
  have hc' : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have harg : π * I * (a : ℂ) * (r₁ : ℂ) ^ 2 / (c : ℂ) =
      π * I * (((2 * a * r₂ * q + (a * (c : ℤ)) * q ^ 2 : ℤ) : ℂ)) +
      π * I * (a : ℂ) * (r₂ : ℂ) ^ 2 / (c : ℂ) := by
    rw [hr1]; push_cast; field_simp [hc']; ring
  have hev : Even (2 * a * r₂ * q + (a * (c : ℤ)) * q ^ 2) := by
    refine Even.add ⟨a * r₂ * q, by ring⟩ (heven.mul_right _)
  rw [harg, Complex.exp_add, cexp_pi_I_even_int _ hev, one_mul]

lemma even_int_of_nat {n : ℕ} (hn : Even n) : Even (n : ℤ) := by
  obtain ⟨k, rfl⟩ := hn
  exact ⟨(k : ℤ), by push_cast; ring⟩

lemma quadGauss_eq_zmod_sum (a : ℤ) {c : ℕ} [NeZero c] :
    quadGauss a c = ∑ r : ZMod c, cexp (π * I * (a : ℂ) * (r.val : ℂ) ^ 2 / (c : ℂ)) := by
  rw [quadGauss]
  refine Finset.sum_nbij (fun n : ℕ => (n : ZMod c)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro n₁ hn₁ n₂ hn₂ h
    simp only [Finset.mem_coe, Finset.mem_range] at hn₁ hn₂
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hn₁, ZMod.val_natCast_of_lt hn₂] at hv
    exact hv
  · intro r _
    refine ⟨r.val, ?_, ZMod.natCast_zmod_val r⟩
    simp only [Finset.mem_coe, Finset.mem_range]
    exact ZMod.val_lt r
  · intro n hn
    rw [Finset.mem_range] at hn
    rw [ZMod.val_natCast_of_lt hn]

lemma quadGauss_shift {a : ℤ} {c : ℕ} (hc : 0 < c) (heven : Even (a * (c : ℤ))) (s : ℤ) :
    ∑ r ∈ Finset.range c, cexp (π * I * (a : ℂ) * ((r : ℂ) + (s : ℂ)) ^ 2 / (c : ℂ)) =
      quadGauss a c := by
  have : NeZero c := ⟨hc.ne'⟩
  rw [quadGauss_eq_zmod_sum a]
  have h1 : ∑ r ∈ Finset.range c, cexp (π * I * (a : ℂ) * ((r : ℂ) + (s : ℂ)) ^ 2 / (c : ℂ)) =
      ∑ r : ZMod c, cexp (π * I * (a : ℂ) * (((r + (s : ZMod c)).val : ℕ) : ℂ) ^ 2 / (c : ℂ)) := by
    refine Finset.sum_nbij (fun n : ℕ => (n : ZMod c)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro n₁ hn₁ n₂ hn₂ h
      simp only [Finset.mem_coe, Finset.mem_range] at hn₁ hn₂
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hn₁, ZMod.val_natCast_of_lt hn₂] at hv
      exact hv
    · intro r _
      refine ⟨r.val, ?_, ZMod.natCast_zmod_val r⟩
      simp only [Finset.mem_coe, Finset.mem_range]
      exact ZMod.val_lt r
    · intro n _
      have hmod : (c : ℤ) ∣ ((n : ℤ) + s) - (((((n : ZMod c) + (s : ZMod c)).val : ℕ) : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp
      have hEq := quadGauss_term_congr hc heven hmod
      simpa using hEq
  rw [h1]
  exact Fintype.sum_equiv (Equiv.addRight (s : ZMod c))
    (fun r : ZMod c => cexp (π * I * (a : ℂ) * (((r + (s : ZMod c)).val : ℕ) : ℂ) ^ 2 / (c : ℂ)))
    (fun r : ZMod c => cexp (π * I * (a : ℂ) * (r.val : ℂ) ^ 2 / (c : ℂ))) (fun _ => rfl)

lemma quadGauss_A_eq_D {A B D : ℤ} {c : ℕ} (hc : 0 < c)
    (hdet : A * D - B * (c : ℤ) = 1) (hc_even : Even c) (hB_even : Even B) :
    quadGauss A c = quadGauss D c := by
  have : NeZero c := ⟨hc.ne'⟩
  have hAc_even : Even (A * (c : ℤ)) := (even_int_of_nat hc_even).mul_left A
  rw [quadGauss_eq_zmod_sum A, quadGauss_eq_zmod_sum D]
  have hAD_one : (A : ZMod c) * (D : ZMod c) = 1 := by
    have h1 : ((A * D - B * (c : ℤ) : ℤ) : ZMod c) = (1 : ZMod c) := by rw [hdet]; simp
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using h1
  let uD : (ZMod c)ˣ := ⟨(D : ZMod c), (A : ZMod c), by rw [mul_comm]; exact hAD_one, hAD_one⟩
  rw [← Fintype.sum_equiv (Units.mulLeft uD)
      (fun r : ZMod c => cexp (π * I * (A : ℂ) * (((uD * r).val : ℕ) : ℂ) ^ 2 / (c : ℂ)))
      (fun r : ZMod c => cexp (π * I * (A : ℂ) * (r.val : ℂ) ^ 2 / (c : ℂ))) (fun _ => rfl)]
  refine Fintype.sum_congr _ _ fun r => ?_
  have hmod : (c : ℤ) ∣ (((uD * r).val : ℕ) : ℤ) - D * (r.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [uD]
  have hq := quadGauss_term_congr hc hAc_even hmod
  rw [Int.cast_natCast] at hq
  rw [hq]
  have hc' : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hdiff : π * I * (A : ℂ) * ((D * (r.val : ℤ) : ℤ) : ℂ) ^ 2 / (c : ℂ) =
      π * I * ((B * D * (r.val : ℤ) ^ 2 : ℤ) : ℂ) +
      π * I * (D : ℂ) * (r.val : ℂ) ^ 2 / (c : ℂ) := by
    have hAD : (A : ℂ) * (D : ℂ) = 1 + (B : ℂ) * (c : ℂ) := by
      have : A * D = 1 + B * (c : ℤ) := by omega
      exact_mod_cast this
    have h1 : (A : ℂ) * (D : ℂ) ^ 2 = (D : ℂ) + (B : ℂ) * (D : ℂ) * (c : ℂ) := by
      calc (A : ℂ) * (D : ℂ) ^ 2 = ((A : ℂ) * (D : ℂ)) * (D : ℂ) := by ring
        _ = (1 + (B : ℂ) * (c : ℂ)) * (D : ℂ) := by rw [hAD]
        _ = _ := by ring
    push_cast
    calc
      π * I * (A : ℂ) * ((D : ℂ) * (r.val : ℂ)) ^ 2 / (c : ℂ)
          = π * I * ((A : ℂ) * (D : ℂ) ^ 2) * (r.val : ℂ) ^ 2 / (c : ℂ) := by ring
      _ = π * I * ((D : ℂ) + (B : ℂ) * (D : ℂ) * (c : ℂ)) * (r.val : ℂ) ^ 2 / (c : ℂ) := by rw [h1]
      _ = _ := by field_simp [hc']; ring
  have hev : Even (B * D * (r.val : ℤ) ^ 2) := (hB_even.mul_right D).mul_right _
  rw [hdiff, Complex.exp_add, cexp_pi_I_even_int _ hev, one_mul]

lemma quadGauss_mul_sq_mod {c m D : ℕ} (hc_even : Even c) (hD : 0 < D)
    {s : ZMod D} (hs_unit : IsUnit s) (hs_sq : s ^ 2 = (m : ZMod D)) :
    quadGauss (c : ℤ) D = quadGauss ((c * m : ℕ) : ℤ) D := by
  have : NeZero D := ⟨hD.ne'⟩
  obtain ⟨u, rfl⟩ := hs_unit
  obtain ⟨c', rfl⟩ := hc_even
  rw [quadGauss_eq_zmod_sum _, quadGauss_eq_zmod_sum _]
  rw [← Fintype.sum_equiv (Units.mulLeft u)
      (fun r : ZMod D => cexp (π * I * (((c' + c' : ℕ) : ℤ) : ℂ) * (((u * r).val : ℕ) : ℂ) ^ 2 / (D : ℂ)))
      (fun r : ZMod D => cexp (π * I * (((c' + c' : ℕ) : ℤ) : ℂ) * (r.val : ℂ) ^ 2 / (D : ℂ))) (fun _ => rfl)]
  refine Fintype.sum_congr _ _ fun r => ?_
  have hdvd : (D : ℤ) ∣ (((u * r).val : ℕ) : ℤ) ^ 2 - (m : ℤ) * (r.val : ℤ) ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 : (((u * r).val : ℕ) : ZMod D) = (u : ZMod D) * r := by simp
    push_cast
    rw [h1, mul_pow, hs_sq, ZMod.natCast_zmod_val]
    ring
  obtain ⟨q, hq⟩ := hdvd
  have hD' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have harg : π * I * (((c' + c' : ℕ) : ℤ) : ℂ) * (((u * r).val : ℕ) : ℂ) ^ 2 / (D : ℂ) =
      ((c' : ℤ) * q : ℤ) * (2 * π * I) +
      π * I * (((((c' + c') * m : ℕ) : ℤ) : ℂ)) * (r.val : ℂ) ^ 2 / (D : ℂ) := by
    have hqC : ((((u * r).val : ℕ) : ℂ)) ^ 2 = (m : ℂ) * (r.val : ℂ) ^ 2 + (D : ℂ) * (q : ℂ) := by
      have : (((u * r).val : ℕ) : ℤ) ^ 2 = (m : ℤ) * (r.val : ℤ) ^ 2 + (D : ℤ) * q := by omega
      exact_mod_cast this
    rw [hqC]
    push_cast
    field_simp [hD']
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

lemma quadGauss_neg (a : ℤ) (c : ℕ) :
    quadGauss (-a) c = starRingEnd ℂ (quadGauss a c) := by
  rw [quadGauss, quadGauss, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_neg]
  ring

def divModEquiv (c : ℕ) (hc : 0 < c) : ℤ × Fin c ≃ ℤ where
  toFun p := (c : ℤ) * p.1 + (p.2.val : ℤ)
  invFun n := (n / (c : ℤ), ⟨(n % (c : ℤ)).toNat, by
    have h0 : 0 ≤ n % (c : ℤ) := Int.emod_nonneg n (Nat.cast_ne_zero.mpr hc.ne')
    have h1 : n % (c : ℤ) < (c : ℤ) := Int.emod_lt_of_pos n (Nat.cast_pos.mpr hc)
    omega⟩)
  left_inv p := by
    rcases p with ⟨k, ⟨r, hr⟩⟩
    ext
    · dsimp
      have : ((c : ℤ) * k + (r : ℤ)) / (c : ℤ) = k := by
        rw [add_comm, Int.add_mul_ediv_left _ _ (Nat.cast_ne_zero.mpr hc.ne'),
          Int.ediv_eq_zero_of_lt (Nat.cast_nonneg r) (Nat.cast_lt.mpr hr), zero_add]
      exact this
    · dsimp
      have : ((c : ℤ) * k + (r : ℤ)) % (c : ℤ) = (r : ℤ) := by
        rw [add_comm, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (Nat.cast_nonneg r) (Nat.cast_lt.mpr hr)]
      omega
  right_inv n := by
    dsimp
    have h0 : 0 ≤ n % (c : ℤ) := Int.emod_nonneg n (Nat.cast_ne_zero.mpr hc.ne')
    rw [Int.toNat_of_nonneg h0]
    exact Int.mul_ediv_add_emod n (c : ℤ)

lemma cpow_half_pos_mul {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) :
    ((r : ℂ) * z) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) * z ^ (1 / 2 : ℂ) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have h1 : (r : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hr.le]; push_cast; rfl
  rw [← h1, Complex.cpow_def_of_ne_zero (mul_ne_zero hrC hz),
    Complex.cpow_def_of_ne_zero hrC, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add, ← add_mul]
  congr 2
  refine Complex.log_mul hrC hz ?_
  rw [Complex.arg_ofReal_of_nonneg hr.le, zero_add]
  exact Set.mem_Ioc.mpr ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩

lemma jacobiTheta_rat_add_eq {p : ℤ} {q : ℕ} (hq : 0 < q) (heven : Even (p * (q : ℤ)))
    {δ : ℂ} (hδ : 0 < δ.im) :
    jacobiTheta₂ 0 ((p : ℂ) / (q : ℂ) + δ) =
      1 / ((q : ℂ) * (-I * δ) ^ (1 / 2 : ℂ)) *
        ∑ r ∈ Finset.range q,
          cexp (π * I * (p : ℂ) * (r : ℂ) ^ 2 / (q : ℂ)) *
            jacobiTheta₂ ((r : ℂ) / (q : ℂ)) (-1 / ((q : ℂ) ^ 2 * δ)) := by
  have hτ : 0 < ((p : ℂ) / (q : ℂ) + δ).im := by
    have : ((p : ℂ) / (q : ℂ)).im = 0 := by
      have : ((p : ℂ) / (q : ℂ)) = (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    simp [this, hδ]
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hδ_ne : δ ≠ 0 := fun h => by rw [h, Complex.zero_im] at hδ; linarith
  have hsum := (summable_jacobiTheta₂_term_iff 0 ((p : ℂ) / (q : ℂ) + δ)).mpr hτ
  rw [jacobiTheta₂, ← (divModEquiv q hq).tsum_eq, ← (Equiv.prodComm (Fin q) ℤ).tsum_eq]
  have hcomp : Summable fun x : Fin q × ℤ =>
      jacobiTheta₂_term (divModEquiv q hq (Equiv.prodComm (Fin q) ℤ x)) 0 ((p : ℂ) / (q : ℂ) + δ) :=
    (hsum.comp_injective (divModEquiv q hq).injective).comp_injective (Equiv.prodComm (Fin q) ℤ).injective
  rw [hcomp.tsum_prod' (fun r => hcomp.comp_injective (Prod.mk_right_injective r))]
  rw [tsum_fintype]
  simp only [Equiv.prodComm_apply, divModEquiv, Equiv.coe_fn_mk, Prod.fst_swap, Prod.snd_swap]
  rw [Fin.sum_univ_eq_sum_range (f := fun r : ℕ =>
      ∑' k : ℤ, jacobiTheta₂_term ((q : ℤ) * k + (r : ℤ)) 0 ((p : ℂ) / (q : ℂ) + δ))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  -- Evaluate the k-sum for fixed r using jacobiTheta₂_functional_equation
  have hterm : ∀ k : ℤ,
      jacobiTheta₂_term ((q : ℤ) * k + (r : ℤ)) 0 ((p : ℂ) / (q : ℂ) + δ) =
      cexp (π * I * (p : ℂ) * (r : ℂ) ^ 2 / (q : ℂ)) * cexp (π * I * (r : ℂ) ^ 2 * δ) *
        jacobiTheta₂_term k ((q : ℂ) * (r : ℂ) * δ) ((q : ℂ) ^ 2 * δ) := by
    intro k
    rw [jacobiTheta₂_term, jacobiTheta₂_term, mul_zero, zero_add]
    have hmod : (q : ℤ) ∣ ((q : ℤ) * k + (r : ℤ)) - (r : ℤ) := ⟨k, by ring⟩
    have hrat : cexp (π * I * (((q : ℤ) * k + (r : ℤ) : ℤ) : ℂ) ^ 2 * ((p : ℂ) / (q : ℂ))) =
        cexp (π * I * (p : ℂ) * (r : ℂ) ^ 2 / (q : ℂ)) := by
      have h1 := quadGauss_term_congr hq heven hmod
      convert h1 using 2 <;> push_cast <;> ring
    have hsplit : π * I * (((q : ℤ) * k + (r : ℤ) : ℤ) : ℂ) ^ 2 * ((p : ℂ) / (q : ℂ) + δ) =
        π * I * (((q : ℤ) * k + (r : ℤ) : ℤ) : ℂ) ^ 2 * ((p : ℂ) / (q : ℂ)) +
        (π * I * (r : ℂ) ^ 2 * δ + (2 * π * I * (k : ℂ) * ((q : ℂ) * (r : ℂ) * δ) +
          π * I * (k : ℂ) ^ 2 * ((q : ℂ) ^ 2 * δ))) := by push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_add, hrat, ← mul_assoc]
  simp_rw [hterm, tsum_mul_left]
  change _ = _
  rw [← jacobiTheta₂]
  have hfe := jacobiTheta₂_functional_equation ((q : ℂ) * (r : ℂ) * δ) ((q : ℂ) ^ 2 * δ)
  have hne_negIδ : -I * δ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hδ_ne
  have hcpow : (-I * ((q : ℂ) ^ 2 * δ)) ^ (1 / 2 : ℂ) = (q : ℂ) * (-I * δ) ^ (1 / 2 : ℂ) := by
    have h1 : -I * ((q : ℂ) ^ 2 * δ) = (((q : ℝ) ^ 2 : ℝ) : ℂ) * (-I * δ) := by push_cast; ring
    rw [h1, cpow_half_pos_mul (sq_pos_of_pos (Nat.cast_pos.mpr hq)) hne_negIδ,
      Real.sqrt_sq (Nat.cast_nonneg q)]
    push_cast; rfl
  have hexp_cancel : cexp (π * I * (r : ℂ) ^ 2 * δ) *
      cexp (-π * I * ((q : ℂ) * (r : ℂ) * δ) ^ 2 / ((q : ℂ) ^ 2 * δ)) = 1 := by
    rw [← Complex.exp_add]
    have h0 : π * I * (r : ℂ) ^ 2 * δ + -π * I * ((q : ℂ) * (r : ℂ) * δ) ^ 2 / ((q : ℂ) ^ 2 * δ) = 0 := by
      field_simp [hq', hδ_ne]; ring
    rw [h0, Complex.exp_zero]
  have hz_eq : ((q : ℂ) * (r : ℂ) * δ) / ((q : ℂ) ^ 2 * δ) = (r : ℂ) / (q : ℂ) := by
    field_simp [hq', hδ_ne]
  rw [hfe, hcpow, hz_eq]
  calc
    cexp (π * I * (p : ℂ) * (r : ℂ) ^ 2 / (q : ℂ)) * cexp (π * I * (r : ℂ) ^ 2 * δ) *
        (1 / ((q : ℂ) * (-I * δ) ^ (1 / 2 : ℂ)) *
          cexp (-π * I * ((q : ℂ) * (r : ℂ) * δ) ^ 2 / ((q : ℂ) ^ 2 * δ)) *
          jacobiTheta₂ ((r : ℂ) / (q : ℂ)) (-1 / ((q : ℂ) ^ 2 * δ)))
        = 1 / ((q : ℂ) * (-I * δ) ^ (1 / 2 : ℂ)) *
          (cexp (π * I * (p : ℂ) * (r : ℂ) ^ 2 / (q : ℂ)) *
            (cexp (π * I * (r : ℂ) ^ 2 * δ) *
              cexp (-π * I * ((q : ℂ) * (r : ℂ) * δ) ^ 2 / ((q : ℂ) ^ 2 * δ))) *
            jacobiTheta₂ ((r : ℂ) / (q : ℂ)) (-1 / ((q : ℂ) ^ 2 * δ))) := by ring
    _ = _ := by rw [hexp_cancel, mul_one]

lemma jacobiTheta_rat_add_asymptotic {p : ℤ} {q : ℕ} (hq : 0 < q) (heven : Even (p * (q : ℤ)))
    {δ : ℝ → ℂ} (hδ_im : ∀ ε : ℝ, 0 < ε → 0 < (δ ε).im)
    {L : ℝ} (hL : 0 < L)
    (hδ_lim : Tendsto (fun ε : ℝ => δ ε / (ε : ℂ)) (𝓝[>] 0) (𝓝 (I * (L : ℂ)))) :
    Tendsto (fun ε : ℝ => (Real.sqrt ε : ℂ) * jacobiTheta₂ 0 ((p : ℂ) / (q : ℂ) + δ ε))
      (𝓝[>] 0) (𝓝 (quadGauss p q / ((q : ℂ) * (Real.sqrt L : ℂ)))) := by
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  -- Step 1: √ε / (-I * δ ε)^(1/2) → 1 / √L
  have hnegI_lim : Tendsto (fun ε : ℝ => -I * (δ ε / (ε : ℂ))) (𝓝[>] 0) (𝓝 (L : ℂ)) := by
    have h := (tendsto_const_nhds (x := (-I : ℂ))).mul hδ_lim
    have hL' : -I * (I * (L : ℂ)) = (L : ℂ) := by ring_nf; simp only [I_sq]; ring
    rw [hL'] at h
    exact h
  have hcpow_lim : Tendsto (fun ε : ℝ => (-I * (δ ε / (ε : ℂ))) ^ (1 / 2 : ℂ))
      (𝓝[>] 0) (𝓝 (Real.sqrt L : ℂ)) := by
    have hcont : ContinuousAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) (L : ℂ) :=
      (Complex.hasStrictDerivAt_cpow_const (Or.inl (by simp only [Complex.ofReal_re]; exact hL))).hasDerivAt.continuousAt
    have hval : ((L : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt L : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hL.le]; push_cast; rfl
    rw [← hval]
    exact hcont.tendsto.comp hnegI_lim
  have hpref_lim : Tendsto (fun ε : ℝ => 1 / ((q : ℂ) * (-I * (δ ε / (ε : ℂ))) ^ (1 / 2 : ℂ)))
      (𝓝[>] 0) (𝓝 (1 / ((q : ℂ) * (Real.sqrt L : ℂ)))) := by
    refine tendsto_const_nhds.div (tendsto_const_nhds.mul hcpow_lim) ?_
    exact mul_ne_zero hq' (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hL).ne')
  -- Step 2: Im(-1 / (q^2 * δ ε)) → +∞ as ε → 0⁺
  have him_tend : Tendsto (fun ε : ℝ => (-1 / ((q : ℂ) ^ 2 * δ ε)).im) (𝓝[>] 0) atTop := by
    have hnorm_lim : Tendsto (fun ε : ℝ => ‖δ ε / (ε : ℂ)‖) (𝓝[>] 0) (𝓝 L) := by
      have := hδ_lim.norm
      simpa [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hL.le] using this
    have him_div_lim : Tendsto (fun ε : ℝ => (δ ε / (ε : ℂ)).im) (𝓝[>] 0) (𝓝 L) := by
      have := Complex.continuous_im.continuousAt.tendsto.comp hδ_lim
      simpa [Function.comp_def] using this
    have hratio : Tendsto (fun ε : ℝ => (δ ε / (ε : ℂ)).im / ((q : ℝ) ^ 2 * ‖δ ε / (ε : ℂ)‖ ^ 2))
        (𝓝[>] 0) (𝓝 (L / ((q : ℝ) ^ 2 * L ^ 2))) := by
      refine him_div_lim.div (tendsto_const_nhds.mul (hnorm_lim.pow 2)) ?_
      exact mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hq.ne')) (pow_ne_zero 2 hL.ne')
    have hpos_lim : 0 < L / ((q : ℝ) ^ 2 * L ^ 2) :=
      div_pos hL (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hq)) (sq_pos_of_pos hL))
    have hinv_tend : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hprod := Filter.Tendsto.atTop_mul_pos hpos_lim hinv_tend hratio
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    have hδ_ne : δ ε ≠ 0 := fun h => by have := hδ_im ε hε; rw [h, Complex.zero_im] at this; linarith
    have h1 : (-1 / ((q : ℂ) ^ 2 * δ ε)).im = (δ ε).im / ((q : ℝ) ^ 2 * ‖δ ε‖ ^ 2) := by
      have hsq : ((q : ℂ) ^ 2 * δ ε) = (((q : ℝ) ^ 2 : ℝ) : ℂ) * δ ε := by push_cast; rfl
      rw [hsq, neg_div, Complex.neg_im, one_div, mul_inv, ← Complex.ofReal_inv,
        Complex.im_ofReal_mul, Complex.inv_im, Complex.normSq_eq_norm_sq]
      ring
    have h2 : (δ ε / (ε : ℂ)).im = (δ ε).im / ε := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul, div_eq_inv_mul]
    have h3 : ‖δ ε / (ε : ℂ)‖ = ‖δ ε‖ / ε := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le]
    rw [h1, h2, h3]
    field_simp [hε.ne', (Nat.cast_pos.mpr hq).ne', (norm_pos_iff.mpr hδ_ne).ne']
  -- Step 3: For each r, jacobiTheta₂ (r/q) (-1/(q^2 * δ ε)) → 1
  have hj_lim : ∀ r : ℕ,
      Tendsto (fun ε : ℝ => jacobiTheta₂ ((r : ℂ) / (q : ℂ)) (-1 / ((q : ℂ) ^ 2 * δ ε)))
        (𝓝[>] 0) (𝓝 1) := by
    intro r
    have h1_eq : (1 : ℂ) = ∑' m : ℤ, if m = 0 then (1 : ℂ) else 0 := by
      rw [tsum_ite_eq]
    have hbound : Summable fun m : ℤ => Real.exp (-π * (m : ℝ) ^ 2) := by
      have h := (summable_norm_jacobiTheta₂_term 0 (show 0 < (I : ℂ).im by simp))
      refine h.congr fun m => ?_
      rw [norm_jacobiTheta₂_term]; simp
    have h_ev1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 1 ≤ (-1 / ((q : ℂ) ^ 2 * δ ε)).im :=
      him_tend.eventually (Filter.eventually_ge_atTop 1)
    have hlim_tsum : Tendsto
        (fun ε : ℝ => ∑' m : ℤ, jacobiTheta₂_term m ((r : ℂ) / (q : ℂ)) (-1 / ((q : ℂ) ^ 2 * δ ε)))
        (𝓝[>] 0) (𝓝 (∑' m : ℤ, if m = 0 then (1 : ℂ) else 0)) := by
      refine tendsto_tsum_of_dominated_convergence hbound (fun m => ?_) ?_
      · by_cases hm : m = 0
        · subst hm
          simp only [jacobiTheta₂_term, Int.cast_zero, mul_zero, zero_mul,
            zero_pow two_ne_zero, zero_add, Complex.exp_zero]
          exact tendsto_const_nhds
        · simp only [if_neg hm]
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hre_im : ((r : ℂ) / (q : ℂ)).im = 0 := by
            have : ((r : ℂ) / (q : ℂ)) = (((r : ℝ) / (q : ℝ) : ℝ) : ℂ) := by push_cast; rfl
            rw [this, Complex.ofReal_im]
          have hm2 : 0 < π * (m : ℝ) ^ 2 := by
            have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
            exact mul_pos Real.pi_pos (sq_pos_of_ne_zero hm_ne)
          have hneg_tend : Tendsto (fun ε : ℝ => -π * (m : ℝ) ^ 2 * (-1 / ((q : ℂ) ^ 2 * δ ε)).im)
              (𝓝[>] 0) atBot := by
            have := (him_tend.const_mul_atTop hm2)
            rw [← tendsto_neg_atBot_iff] at this
            simpa [neg_mul] using this
          have hexp_tend := Real.tendsto_exp_atBot.comp hneg_tend
          refine hexp_tend.congr fun ε => ?_
          simp only [Function.comp_def, norm_jacobiTheta₂_term, hre_im, mul_zero, sub_zero]
      · filter_upwards [h_ev1] with ε hε m
        have hre_im : ((r : ℂ) / (q : ℂ)).im = 0 := by
          have : ((r : ℂ) / (q : ℂ)) = (((r : ℝ) / (q : ℝ) : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.ofReal_im]
        rw [norm_jacobiTheta₂_term, hre_im, mul_zero, sub_zero, Real.exp_le_exp]
        have hm2 : 0 ≤ π * (m : ℝ) ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg _)
        nlinarith
    rw [← h1_eq] at hlim_tsum
    exact hlim_tsum
  -- Step 4: Combine everything!
  have hsum_lim : Tendsto
      (fun ε : ℝ => ∑ r ∈ Finset.range q,
        cexp (π * I * (p : ℂ) * (r : ℂ) ^ 2 / (q : ℂ)) *
          jacobiTheta₂ ((r : ℂ) / (q : ℂ)) (-1 / ((q : ℂ) ^ 2 * δ ε)))
      (𝓝[>] 0) (𝓝 (quadGauss p q)) := by
    rw [quadGauss]
    refine tendsto_finsetSum _ fun r _ => ?_
    simpa using (tendsto_const_nhds.mul (hj_lim r))
  have hprod_lim := hpref_lim.mul hsum_lim
  have hgoal_lim : 1 / ((q : ℂ) * (Real.sqrt L : ℂ)) * quadGauss p q =
      quadGauss p q / ((q : ℂ) * (Real.sqrt L : ℂ)) := by ring
  rw [hgoal_lim] at hprod_lim
  refine hprod_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [jacobiTheta_rat_add_eq hq heven (hδ_im ε hε)]
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hδ_ne : δ ε ≠ 0 := fun h => by have := hδ_im ε hε; rw [h, Complex.zero_im] at this; linarith
  have hne : -I * (δ ε / (ε : ℂ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (div_ne_zero hδ_ne hε')
  have hcpow : (-I * δ ε) ^ (1 / 2 : ℂ) = (Real.sqrt ε : ℂ) * (-I * (δ ε / (ε : ℂ))) ^ (1 / 2 : ℂ) := by
    have h1 : -I * δ ε = (ε : ℂ) * (-I * (δ ε / (ε : ℂ))) := by field_simp [hε']
    rw [h1, cpow_half_pos_mul hε hne]
  have hsq_ne : (Real.sqrt ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hε).ne'
  rw [hcpow]
  field_simp [hq', hsq_ne]

lemma landsberg_schaar {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hc_even : Even c) :
    quadGauss (a : ℤ) c / (Real.sqrt c : ℂ) =
      cexp (π * I / 4) * starRingEnd ℂ (quadGauss (c : ℤ) a) / (Real.sqrt a : ℂ) := by
  have ha' : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hc' : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hsqrt_a : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ha)).ne'
  have hsqrt_c : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hc)).ne'
  -- Limit 1: direct on a/c + I*ε
  have hlim1 : Tendsto (fun ε : ℝ => (Real.sqrt ε : ℂ) * jacobiTheta₂ 0 ((a : ℂ) / (c : ℂ) + I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 (quadGauss (a : ℤ) c / (c : ℂ))) := by
    have h := jacobiTheta_rat_add_asymptotic (p := (a : ℤ)) (q := c) hc
      ((even_int_of_nat hc_even).mul_left (a : ℤ))
      (δ := fun ε => I * (ε : ℂ)) (fun ε hε => by simpa using hε) (L := 1) one_pos (by
        refine (tendsto_const_nhds (x := I * (1 : ℂ))).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
        field_simp [hε'])
    simpa using h
  -- Limit 2: via jacobiTheta₂_functional_equation on -1 / (a/c + I*ε) = -c/a + δ₂ ε
  let δ₂ : ℝ → ℂ := fun ε => -1 / ((a : ℂ) / (c : ℂ) + I * (ε : ℂ)) + (c : ℂ) / (a : ℂ)
  have hδ₂_im : ∀ ε : ℝ, 0 < ε → 0 < (δ₂ ε).im := by
    intro ε hε
    have h1 : ((c : ℂ) / (a : ℂ)).im = 0 := by
      have : (c : ℂ) / (a : ℂ) = (((c : ℝ) / (a : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    have h2 : ((a : ℂ) / (c : ℂ) + I * (ε : ℂ)).im = ε := by
      have h0 : ((a : ℂ) / (c : ℂ)).im = 0 := by
        have : (a : ℂ) / (c : ℂ) = (((a : ℝ) / (c : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_im]
      rw [Complex.add_im, h0, zero_add]; simp
    have hne : (a : ℂ) / (c : ℂ) + I * (ε : ℂ) ≠ 0 := fun h => by
      rw [h, Complex.zero_im] at h2; linarith
    simp only [δ₂, Complex.add_im, h1, add_zero, neg_div, Complex.neg_im, one_div, Complex.inv_im, h2, neg_neg]
    exact div_pos hε (Complex.normSq_pos.mpr hne)
  have hδ₂_lim : Tendsto (fun ε : ℝ => δ₂ ε / (ε : ℂ)) (𝓝[>] 0)
      (𝓝 (I * (((c : ℝ) / (a : ℝ)) ^ 2 : ℝ))) := by
    have hden : Tendsto (fun ε : ℝ => (a : ℂ) * ((a : ℂ) / (c : ℂ) + I * (ε : ℂ)))
        (𝓝[>] 0) (𝓝 ((a : ℂ) * ((a : ℂ) / (c : ℂ)))) := by
      have hε0 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hε0))
    have hdiv := (tendsto_const_nhds (x := I * (c : ℂ))).div hden
      (mul_ne_zero ha' (div_ne_zero ha' hc'))
    have hlim_val : I * (c : ℂ) / ((a : ℂ) * ((a : ℂ) / (c : ℂ))) = I * (((c : ℝ) / (a : ℝ)) ^ 2 : ℝ) := by
      push_cast; field_simp [ha', hc']
    rw [hlim_val] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    have h2 : ((a : ℂ) / (c : ℂ) + I * (ε : ℂ)).im = ε := by
      have h0 : ((a : ℂ) / (c : ℂ)).im = 0 := by
        have : (a : ℂ) / (c : ℂ) = (((a : ℝ) / (c : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_im]
      rw [Complex.add_im, h0, zero_add]; simp
    have hne : (a : ℂ) / (c : ℂ) + I * (ε : ℂ) ≠ 0 := fun h => by
      rw [h, Complex.zero_im] at h2; linarith
    have hne2 : (a : ℂ) + I * (c : ℂ) * (ε : ℂ) ≠ 0 := by
      intro h0
      apply hne
      have : (a : ℂ) / (c : ℂ) + I * (ε : ℂ) = ((a : ℂ) + I * (c : ℂ) * (ε : ℂ)) / (c : ℂ) := by
        field_simp [hc']
      rw [this, h0, zero_div]
    dsimp only [Pi.div_apply, δ₂]
    have hfrac : (a : ℂ) / (c : ℂ) + I * (ε : ℂ) = ((a : ℂ) + I * (c : ℂ) * (ε : ℂ)) / (c : ℂ) := by
      field_simp [hc']
    rw [hfrac]
    field_simp [ha', hc', hε', hne2]
    ring
  have hlim_j2 := jacobiTheta_rat_add_asymptotic (p := -(c : ℤ)) (q := a) ha
    (((even_int_of_nat hc_even).neg).mul_right (a : ℤ))
    hδ₂_im (L := ((c : ℝ) / (a : ℝ)) ^ 2) (sq_pos_of_pos (div_pos (Nat.cast_pos.mpr hc) (Nat.cast_pos.mpr ha))) hδ₂_lim
  -- Prefactor 1 / (-I * (a/c + I*ε))^(1/2) → exp(pi*I/4) * √(c/a)
  have hnegI_lim : Tendsto (fun ε : ℝ => -I * ((a : ℂ) / (c : ℂ) + I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 (-I * ((a : ℂ) / (c : ℂ)))) := by
    have hε0 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hε0))
  have hcpow_val : (-I * ((a : ℂ) / (c : ℂ))) ^ (1 / 2 : ℂ) =
      (Real.sqrt ((a : ℝ) / (c : ℝ)) : ℂ) * cexp (-(π * I / 4)) := by
    have h1 : -I * ((a : ℂ) / (c : ℂ)) = (((a : ℝ) / (c : ℝ) : ℝ) : ℂ) * (-I) := by push_cast; ring
    have hnegI_cpow : (-I : ℂ) ^ (1 / 2 : ℂ) = cexp (-(π * I / 4)) := by
      rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)]
      congr 1
      rw [Complex.log, norm_neg, Complex.norm_I, Real.log_one, Complex.ofReal_zero, zero_add,
        Complex.arg_neg_I]
      push_cast; ring
    rw [h1, cpow_half_pos_mul (div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hc))
      (neg_ne_zero.mpr Complex.I_ne_zero), hnegI_cpow]
  have hcpow_cont : ContinuousAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) (-I * ((a : ℂ) / (c : ℂ))) := by
    refine (Complex.hasStrictDerivAt_cpow_const (Or.inr ?_)).hasDerivAt.continuousAt
    have him : (-I * ((a : ℂ) / (c : ℂ))).im = -((a : ℝ) / (c : ℝ)) := by
      have : (a : ℂ) / (c : ℂ) = (((a : ℝ) / (c : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this]; simp [Complex.mul_im]
    rw [him]
    exact (neg_lt_zero.mpr (div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hc))).ne
  have hpref_lim : Tendsto (fun ε : ℝ => 1 / (-I * ((a : ℂ) / (c : ℂ) + I * (ε : ℂ))) ^ (1 / 2 : ℂ))
      (𝓝[>] 0) (𝓝 (1 / ((Real.sqrt ((a : ℝ) / (c : ℝ)) : ℂ) * cexp (-(π * I / 4))))) := by
    have h := hcpow_cont.tendsto.comp hnegI_lim
    rw [hcpow_val] at h
    refine tendsto_const_nhds.div h ?_
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hc))).ne')
      (Complex.exp_ne_zero _)
  have hlim2 := hpref_lim.mul hlim_j2
  have hlim2' : Tendsto (fun ε : ℝ => (Real.sqrt ε : ℂ) * jacobiTheta₂ 0 ((a : ℂ) / (c : ℂ) + I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 ((1 / ((Real.sqrt ((a : ℝ) / (c : ℝ)) : ℂ) * cexp (-(π * I / 4)))) *
        (quadGauss (-(c : ℤ)) a / ((a : ℂ) * (Real.sqrt (((c : ℝ) / (a : ℝ)) ^ 2) : ℂ))))) := by
    refine hlim2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    have hfe := jacobiTheta₂_functional_equation 0 ((a : ℂ) / (c : ℂ) + I * (ε : ℂ))
    simp only [zero_pow two_ne_zero, mul_zero, zero_div, Complex.exp_zero, mul_one] at hfe
    have harg : ((-(c : ℤ) : ℤ) : ℂ) / (a : ℂ) + δ₂ ε = -1 / ((a : ℂ) / (c : ℂ) + I * (ε : ℂ)) := by
      simp only [δ₂]; push_cast; ring
    rw [hfe, harg]; ring
  have heq := tendsto_nhds_unique hlim1 hlim2'
  rw [quadGauss_neg, Real.sqrt_sq (div_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg a)),
    Real.sqrt_div (Nat.cast_nonneg a)] at heq
  have hca : (c : ℂ) = (Real.sqrt c : ℂ) ^ 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg c), Complex.ofReal_natCast]
  have h1 : quadGauss (a : ℤ) c / (Real.sqrt c : ℂ) =
      (Real.sqrt c : ℂ) * (quadGauss (a : ℤ) c / (c : ℂ)) := by
    conv_rhs => rw [hca]
    field_simp [hsqrt_c]
  rw [h1, heq]
  push_cast
  field_simp [ha', hc', hsqrt_a, hsqrt_c, Complex.exp_ne_zero _]
  have hexp1 : cexp (-(π * I / 4)) * cexp (π * I / 4) = 1 := by
    rw [← Complex.exp_add]; simp
  calc
    (Real.sqrt c : ℂ) ^ 2 * starRingEnd ℂ (quadGauss (c : ℤ) a)
        = (cexp (-(π * I / 4)) * cexp (π * I / 4)) *
            (starRingEnd ℂ (quadGauss (c : ℤ) a) * (Real.sqrt c : ℂ) ^ 2) := by
          rw [hexp1, one_mul]; ring
    _ = cexp (-(π * I / 4)) * starRingEnd ℂ (quadGauss (c : ℤ) a) * (c : ℂ) * cexp (π * I / 4) := by
          rw [hca]; ring

lemma quadGauss_one_div_sqrt {c : ℕ} (hc : 0 < c) (hc_even : Even c) :
    quadGauss 1 c / (Real.sqrt c : ℂ) = cexp (π * I / 4) := by
  have h := landsberg_schaar (a := 1) (c := c) one_pos hc hc_even
  have h1 : quadGauss (c : ℤ) 1 = 1 := by simp [quadGauss]
  simpa [h1] using h

/-! ### Section 3B: Universal SL_2(Z) transformation for jacobiTheta₂ and specializations -/

lemma jacobiTheta₂_add_int_left (z τ : ℂ) (k : ℤ) :
    jacobiTheta₂ (z + (k : ℂ)) τ = jacobiTheta₂ z τ := by
  unfold jacobiTheta₂
  refine tsum_congr fun n => ?_
  rw [jacobiTheta₂_term, jacobiTheta₂_term]
  have h : 2 * π * I * (n : ℂ) * (z + (k : ℂ)) + π * I * (n : ℂ) ^ 2 * τ =
      ((n * k : ℤ) : ℂ) * (2 * π * I) + (2 * π * I * (n : ℂ) * z + π * I * (n : ℂ) ^ 2 * τ) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

lemma jacobiTheta₂_add_int_mul_tau (z τ : ℂ) (k : ℤ) :
    jacobiTheta₂ (z + (k : ℂ) * τ) τ =
      cexp (-π * I * ((k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * z)) * jacobiTheta₂ z τ := by
  conv_rhs => rw [jacobiTheta₂, ← tsum_mul_left, ← (Equiv.addRight k).tsum_eq]
  unfold jacobiTheta₂
  refine tsum_congr fun n => ?_
  simp only [Equiv.coe_addRight, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma sl2_im_pos {A B D : ℤ} {C : ℕ} (hdet : A * D - B * (C : ℤ) = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < (((A : ℂ) * τ + (B : ℂ)) / ((C : ℂ) * τ + (D : ℂ))).im := by
  have hw_ne : (C : ℂ) * τ + (D : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      Complex.intCast_im, zero_mul, add_zero, Complex.zero_im] at him
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.intCast_re, zero_mul, sub_zero, Complex.zero_re] at hre
    have hC0 : C = 0 := by
      rcases mul_eq_zero.mp him with hC | hτ0
      · exact Nat.cast_eq_zero.mp hC
      · linarith
    rw [hC0] at hre hdet
    simp only [Nat.cast_zero, zero_mul, zero_add] at hre
    have hD0 : D = 0 := Int.cast_eq_zero.mp hre
    rw [hD0] at hdet
    omega
  have hdiv_im : (((A : ℂ) * τ + (B : ℂ)) / ((C : ℂ) * τ + (D : ℂ))).im =
      ((A : ℝ) * (D : ℝ) - (B : ℝ) * (C : ℝ)) * τ.im / ‖(C : ℂ) * τ + (D : ℂ)‖ ^ 2 := by
    rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq_eq_norm_sq]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero, add_zero]
    ring
  have hdetR : (A : ℝ) * (D : ℝ) - (B : ℝ) * (C : ℝ) = 1 := by exact_mod_cast hdet
  rw [hdiv_im, hdetR, one_mul]
  exact div_pos hτ (sq_pos_of_pos (norm_pos_iff.mpr hw_ne))

lemma jacobiTheta₂_sl2_transform {A B D : ℤ} {C : ℕ} (hC : 0 < C)
    (hdet : A * D - B * (C : ℤ) = 1) (hC_even : Even C) (hB_even : Even B)
    (z' : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    let w : ℂ := (C : ℂ) * τ + (D : ℂ)
    let τ' : ℂ := ((A : ℂ) * τ + (B : ℂ)) / w
    jacobiTheta₂ z' τ' =
      (quadGauss A C / (Real.sqrt C : ℂ)) * (-I * w) ^ (1 / 2 : ℂ) *
        cexp (π * I * (C : ℂ) * w * z' ^ 2) * jacobiTheta₂ (w * z') τ := by
  intro w τ'
  have hC' : (C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  have hsqrtC : (Real.sqrt C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hC)).ne'
  have hw_im : 0 < w.im := by
    have : w.im = (C : ℝ) * τ.im := by simp [w, Complex.mul_im]
    rw [this]; exact mul_pos (Nat.cast_pos.mpr hC) hτ
  have hw_ne : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw_im; linarith
  have hτ'_im : 0 < τ'.im := sl2_im_pos hdet hτ
  have hτ'_split : τ' = (A : ℂ) / (C : ℂ) - 1 / ((C : ℂ) * w) := by
    have hdetC : (A : ℂ) * (D : ℂ) - (B : ℂ) * (C : ℂ) = 1 := by exact_mod_cast hdet
    have hnum : (A : ℂ) * w - 1 = (C : ℂ) * ((A : ℂ) * τ + (B : ℂ)) := by
      simp only [w]; linear_combination hdetC
    calc τ' = ((A : ℂ) * τ + (B : ℂ)) / w := rfl
      _ = ((C : ℂ) * ((A : ℂ) * τ + (B : ℂ))) / ((C : ℂ) * w) := by field_simp [hC', hw_ne]
      _ = ((A : ℂ) * w - 1) / ((C : ℂ) * w) := by rw [← hnum]
      _ = (A : ℂ) / (C : ℂ) - 1 / ((C : ℂ) * w) := by field_simp [hC', hw_ne]
  have hAc_even : Even (A * (C : ℤ)) := (even_int_of_nat hC_even).mul_left A
  have hsum := (summable_jacobiTheta₂_term_iff z' τ').mpr hτ'_im
  rw [jacobiTheta₂, ← (divModEquiv C hC).tsum_eq, ← (Equiv.prodComm (Fin C) ℤ).tsum_eq]
  have hcomp : Summable fun x : Fin C × ℤ =>
      jacobiTheta₂_term (divModEquiv C hC (Equiv.prodComm (Fin C) ℤ x)) z' τ' :=
    (hsum.comp_injective (divModEquiv C hC).injective).comp_injective (Equiv.prodComm (Fin C) ℤ).injective
  rw [hcomp.tsum_prod' (fun r => hcomp.comp_injective (Prod.mk_right_injective r))]
  rw [tsum_fintype]
  simp only [Equiv.prodComm_apply, divModEquiv, Equiv.coe_fn_mk, Prod.fst_swap, Prod.snd_swap]
  rw [Fin.sum_univ_eq_sum_range (f := fun r : ℕ =>
      ∑' k : ℤ, jacobiTheta₂_term ((C : ℤ) * k + (r : ℤ)) z' τ')]
  -- Transform each inner k-sum using jacobiTheta₂_functional_equation at (C*z' - r/w, -C/w)
  have hinner : ∀ r : ℕ,
      ∑' k : ℤ, jacobiTheta₂_term ((C : ℤ) * k + (r : ℤ)) z' τ' =
      ((-I * w) ^ (1 / 2 : ℂ) / (Real.sqrt C : ℂ)) * cexp (π * I * (C : ℂ) * w * z' ^ 2) *
        cexp (π * I * (A : ℂ) * (r : ℂ) ^ 2 / (C : ℂ)) *
        jacobiTheta₂ (-w * z' + (r : ℂ) / (C : ℂ)) (τ + (D : ℂ) / (C : ℂ)) := by
    intro r
    have hterm : ∀ k : ℤ,
        jacobiTheta₂_term ((C : ℤ) * k + (r : ℤ)) z' τ' =
        cexp (π * I * (A : ℂ) * (r : ℂ) ^ 2 / (C : ℂ)) *
          cexp (2 * π * I * (r : ℂ) * z' - π * I * (r : ℂ) ^ 2 / ((C : ℂ) * w)) *
          jacobiTheta₂_term k ((C : ℂ) * z' - (r : ℂ) / w) (-(C : ℂ) / w) := by
      intro k
      rw [jacobiTheta₂_term, jacobiTheta₂_term, hτ'_split]
      have hmod : (C : ℤ) ∣ ((C : ℤ) * k + (r : ℤ)) - (r : ℤ) := ⟨k, by ring⟩
      have hrat : cexp (π * I * (((C : ℤ) * k + (r : ℤ) : ℤ) : ℂ) ^ 2 * ((A : ℂ) / (C : ℂ))) =
          cexp (π * I * (A : ℂ) * (r : ℂ) ^ 2 / (C : ℂ)) := by
        have h1 := quadGauss_term_congr hC hAc_even hmod
        convert h1 using 2 <;> push_cast <;> ring
      have hsplit : 2 * π * I * (((C : ℤ) * k + (r : ℤ) : ℤ) : ℂ) * z' +
          π * I * (((C : ℤ) * k + (r : ℤ) : ℤ) : ℂ) ^ 2 * ((A : ℂ) / (C : ℂ) - 1 / ((C : ℂ) * w)) =
          π * I * (((C : ℤ) * k + (r : ℤ) : ℤ) : ℂ) ^ 2 * ((A : ℂ) / (C : ℂ)) +
          ((2 * π * I * (r : ℂ) * z' - π * I * (r : ℂ) ^ 2 / ((C : ℂ) * w)) +
            (2 * π * I * (k : ℂ) * ((C : ℂ) * z' - (r : ℂ) / w) +
              π * I * (k : ℂ) ^ 2 * (-(C : ℂ) / w))) := by
        push_cast; field_simp [hC', hw_ne]; ring
      rw [hsplit, Complex.exp_add, Complex.exp_add, hrat, ← mul_assoc]
    simp_rw [hterm, tsum_mul_left]
    change _ = _
    rw [← jacobiTheta₂]
    have hfe := jacobiTheta₂_functional_equation ((C : ℂ) * z' - (r : ℂ) / w) (-(C : ℂ) / w)
    have hnegIw_re : 0 < (-I * w).re := by simpa [Complex.mul_re] using hw_im
    have hnegIw_ne : -I * w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hnegIw_re; linarith
    have hnegIw_arg : (-I * w).arg ≠ π := fun h => by
      have hle := Complex.arg_eq_pi_iff.mp h; linarith
    have hcpow : 1 / (-I * (-(C : ℂ) / w)) ^ (1 / 2 : ℂ) = (-I * w) ^ (1 / 2 : ℂ) / (Real.sqrt C : ℂ) := by
      have h1 : -I * (-(C : ℂ) / w) = (((C : ℝ) : ℂ)) * (-I * w)⁻¹ := by
        push_cast; field_simp [hw_ne, Complex.I_ne_zero]; ring_nf; simp [I_sq]
      rw [h1, cpow_half_pos_mul (Nat.cast_pos.mpr hC) (inv_ne_zero hnegIw_ne),
        Complex.inv_cpow_eq_ite, if_neg hnegIw_arg]
      have hne_p : (-I * w) ^ (1 / 2 : ℂ) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hnegIw_ne
      field_simp [hsqrtC, hne_p]
    have htau2 : -1 / (-(C : ℂ) / w) = τ + (D : ℂ) / (C : ℂ) := by
      simp only [w]; field_simp [hC', hw_ne]
    have hz2 : ((C : ℂ) * z' - (r : ℂ) / w) / (-(C : ℂ) / w) = -w * z' + (r : ℂ) / (C : ℂ) := by
      field_simp [hC', hw_ne]; ring
    have hexp2 : (2 * π * I * (r : ℂ) * z' - π * I * (r : ℂ) ^ 2 / ((C : ℂ) * w)) +
        (-π * I * ((C : ℂ) * z' - (r : ℂ) / w) ^ 2 / (-(C : ℂ) / w)) =
        π * I * (C : ℂ) * w * z' ^ 2 := by
      field_simp [hC', hw_ne]; ring
    rw [hfe, hcpow, htau2, hz2]
    calc
      cexp (π * I * (A : ℂ) * (r : ℂ) ^ 2 / (C : ℂ)) *
          cexp (2 * π * I * (r : ℂ) * z' - π * I * (r : ℂ) ^ 2 / ((C : ℂ) * w)) *
          ((-I * w) ^ (1 / 2 : ℂ) / (Real.sqrt C : ℂ) *
            cexp (-π * I * ((C : ℂ) * z' - (r : ℂ) / w) ^ 2 / (-(C : ℂ) / w)) *
            jacobiTheta₂ (-w * z' + (r : ℂ) / (C : ℂ)) (τ + (D : ℂ) / (C : ℂ)))
          = ((-I * w) ^ (1 / 2 : ℂ) / (Real.sqrt C : ℂ)) *
            (cexp (2 * π * I * (r : ℂ) * z' - π * I * (r : ℂ) ^ 2 / ((C : ℂ) * w)) *
              cexp (-π * I * ((C : ℂ) * z' - (r : ℂ) / w) ^ 2 / (-(C : ℂ) / w))) *
            cexp (π * I * (A : ℂ) * (r : ℂ) ^ 2 / (C : ℂ)) *
            jacobiTheta₂ (-w * z' + (r : ℂ) / (C : ℂ)) (τ + (D : ℂ) / (C : ℂ)) := by ring
      _ = _ := by rw [← Complex.exp_add, hexp2]
  simp_rw [hinner]
  -- Pull common factor outside finite sum over r, then swap finite sum with ∑' m : ℤ
  have hpull :
      ∑ r ∈ Finset.range C,
        ((-I * w) ^ (1 / 2 : ℂ) / (Real.sqrt C : ℂ)) * cexp (π * I * (C : ℂ) * w * z' ^ 2) *
          cexp (π * I * (A : ℂ) * (r : ℂ) ^ 2 / (C : ℂ)) *
          jacobiTheta₂ (-w * z' + (r : ℂ) / (C : ℂ)) (τ + (D : ℂ) / (C : ℂ)) =
      ((-I * w) ^ (1 / 2 : ℂ) / (Real.sqrt C : ℂ)) * cexp (π * I * (C : ℂ) * w * z' ^ 2) *
        ∑ r ∈ Finset.range C,
          cexp (π * I * (A : ℂ) * (r : ℂ) ^ 2 / (C : ℂ)) *
            jacobiTheta₂ (-w * z' + (r : ℂ) / (C : ℂ)) (τ + (D : ℂ) / (C : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hpull]
  have hτDC_im : 0 < (τ + (D : ℂ) / (C : ℂ)).im := by
    have : ((D : ℂ) / (C : ℂ)).im = 0 := by
      have : (D : ℂ) / (C : ℂ) = (((D : ℝ) / (C : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    simp [this, hτ]
  have hswap :
      ∑ r ∈ Finset.range C,
        cexp (π * I * (A : ℂ) * (r : ℂ) ^ 2 / (C : ℂ)) *
          jacobiTheta₂ (-w * z' + (r : ℂ) / (C : ℂ)) (τ + (D : ℂ) / (C : ℂ)) =
      quadGauss A C * jacobiTheta₂ (w * z') τ := by
    have hsum_r : ∀ r ∈ Finset.range C,
        Summable fun m : ℤ =>
          cexp (π * I * (A : ℂ) * (r : ℂ) ^ 2 / (C : ℂ)) *
            jacobiTheta₂_term m (-w * z' + (r : ℂ) / (C : ℂ)) (τ + (D : ℂ) / (C : ℂ)) := fun r _ =>
      ((summable_jacobiTheta₂_term_iff _ _).mpr hτDC_im).mul_left _
    have h1 :
        ∑ r ∈ Finset.range C,
          cexp (π * I * (A : ℂ) * (r : ℂ) ^ 2 / (C : ℂ)) *
            jacobiTheta₂ (-w * z' + (r : ℂ) / (C : ℂ)) (τ + (D : ℂ) / (C : ℂ)) =
        ∑' m : ℤ, ∑ r ∈ Finset.range C,
          cexp (π * I * (A : ℂ) * (r : ℂ) ^ 2 / (C : ℂ)) *
            jacobiTheta₂_term m (-w * z' + (r : ℂ) / (C : ℂ)) (τ + (D : ℂ) / (C : ℂ)) := by
      simp_rw [jacobiTheta₂, ← tsum_mul_left]
      exact (Summable.tsum_finsetSum hsum_r).symm
    rw [h1, ← jacobiTheta₂_neg_left (w * z') τ, jacobiTheta₂, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have hfactor :
        ∑ r ∈ Finset.range C,
          cexp (π * I * (A : ℂ) * (r : ℂ) ^ 2 / (C : ℂ)) *
            jacobiTheta₂_term m (-w * z' + (r : ℂ) / (C : ℂ)) (τ + (D : ℂ) / (C : ℂ)) =
        (∑ r ∈ Finset.range C,
          cexp (π * I * (A : ℂ) * ((r : ℂ) + ((D * m : ℤ) : ℂ)) ^ 2 / (C : ℂ))) *
          jacobiTheta₂_term m (-(w * z')) τ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [jacobiTheta₂_term, jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add]
      have hAD : (A : ℂ) * (D : ℂ) = 1 + (B : ℂ) * (C : ℂ) := by
        have : A * D = 1 + B * (C : ℤ) := by omega
        exact_mod_cast this
      have hsq0 : π * I * (A : ℂ) * ((r : ℂ) + (D : ℂ) * (m : ℂ)) ^ 2 =
          π * I * ((2 * (B : ℂ) * (r : ℂ) * (m : ℂ) + (B : ℂ) * (D : ℂ) * (m : ℂ) ^ 2) * (C : ℂ)) +
          π * I * (A : ℂ) * (r : ℂ) ^ 2 + 2 * π * I * (m : ℂ) * (r : ℂ) +
          π * I * (m : ℂ) ^ 2 * (D : ℂ) := by
        linear_combination (2 * π * I * (r : ℂ) * (m : ℂ) + π * I * (D : ℂ) * (m : ℂ) ^ 2) * hAD
      have hsq :
          π * I * (A : ℂ) * ((r : ℂ) + ((D * m : ℤ) : ℂ)) ^ 2 / (C : ℂ) +
            (2 * π * I * (m : ℂ) * -(w * z') + π * I * (m : ℂ) ^ 2 * τ) =
          π * I * ((2 * B * (r : ℤ) * m + B * D * m ^ 2 : ℤ) : ℂ) +
            (π * I * (A : ℂ) * (r : ℂ) ^ 2 / (C : ℂ) +
              (2 * π * I * (m : ℂ) * (-w * z' + (r : ℂ) / (C : ℂ)) +
                π * I * (m : ℂ) ^ 2 * (τ + (D : ℂ) / (C : ℂ)))) := by
        push_cast
        have hdiv := congrArg (· / (C : ℂ)) hsq0
        have hstep : π * I * (A : ℂ) * ((r : ℂ) + (D : ℂ) * (m : ℂ)) ^ 2 / (C : ℂ) =
            π * I * (2 * (B : ℂ) * (r : ℂ) * (m : ℂ) + (B : ℂ) * (D : ℂ) * (m : ℂ) ^ 2) +
            π * I * (A : ℂ) * (r : ℂ) ^ 2 / (C : ℂ) +
            2 * π * I * (m : ℂ) * ((r : ℂ) / (C : ℂ)) +
            π * I * (m : ℂ) ^ 2 * ((D : ℂ) / (C : ℂ)) := by
          rw [hdiv]; field_simp [hC']
        rw [hstep]; ring
      have hev : Even (2 * B * (r : ℤ) * m + B * D * m ^ 2) :=
        Even.add ⟨B * (r : ℤ) * m, by ring⟩ ((hB_even.mul_right D).mul_right _)
      conv_rhs => rw [hsq, Complex.exp_add, cexp_pi_I_even_int _ hev, one_mul]
    rw [hfactor, quadGauss_shift hC hAc_even (D * m)]
  rw [hswap]; ring

lemma th00_sl2_transform {A B D : ℤ} {C : ℕ} (hC : 0 < C)
    (hdet : A * D - B * (C : ℤ) = 1) (hC_even : Even C) (hB_even : Even B)
    {τ : ℂ} (hτ : 0 < τ.im) :
    let w : ℂ := (C : ℂ) * τ + (D : ℂ)
    let τ' : ℂ := ((A : ℂ) * τ + (B : ℂ)) / w
    th00 τ' = (quadGauss A C / (Real.sqrt C : ℂ)) * (-I * w) ^ (1 / 2 : ℂ) * th00 τ := by
  have h := jacobiTheta₂_sl2_transform hC hdet hC_even hB_even 0 hτ
  simpa [th00, th3] using h

lemma th01_sl2_transform {A B D : ℤ} {C : ℕ} (hC : 0 < C)
    (hdet : A * D - B * (C : ℤ) = 1) (hC8 : 8 ∣ C) (hB_even : Even B) (hD_odd : Odd D)
    {τ : ℂ} (hτ : 0 < τ.im) :
    let w : ℂ := (C : ℂ) * τ + (D : ℂ)
    let τ' : ℂ := ((A : ℂ) * τ + (B : ℂ)) / w
    th01 τ' = (quadGauss A C / (Real.sqrt C : ℂ)) * (-I * w) ^ (1 / 2 : ℂ) * th01 τ := by
  intro w τ'
  obtain ⟨c8, rfl⟩ := hC8
  obtain ⟨d2, rfl⟩ := hD_odd
  have hC_even : Even (8 * c8) := ⟨4 * c8, by omega⟩
  have h := jacobiTheta₂_sl2_transform hC hdet hC_even hB_even (1 / 2 : ℂ) hτ
  dsimp only at h
  rw [th01, th4, zero_add, h, th01, th4, zero_add]
  have hwz : w * (1 / 2 : ℂ) = ((1 / 2 : ℂ) + ((4 * c8 : ℕ) : ℤ) * τ) + (d2 : ℂ) := by
    simp only [w]; push_cast; ring
  rw [hwz, jacobiTheta₂_add_int_left, jacobiTheta₂_add_int_mul_tau]
  have hexp : cexp (π * I * ((8 * c8 : ℕ) : ℂ) * w * (1 / 2 : ℂ) ^ 2) *
      cexp (-π * I * ((((4 * c8 : ℕ) : ℤ) : ℂ) ^ 2 * τ + 2 * (((4 * c8 : ℕ) : ℤ) : ℂ) * (1 / 2 : ℂ))) = 1 := by
    rw [← Complex.exp_add]
    have harg : π * I * ((8 * c8 : ℕ) : ℂ) * w * (1 / 2 : ℂ) ^ 2 +
        -π * I * ((((4 * c8 : ℕ) : ℤ) : ℂ) ^ 2 * τ + 2 * (((4 * c8 : ℕ) : ℤ) : ℂ) * (1 / 2 : ℂ)) =
        π * I * (((2 * (c8 : ℤ) * (2 * d2 + 1) - 4 * (c8 : ℤ) : ℤ) : ℂ)) := by
      simp only [w]; push_cast; ring
    have hev : Even (2 * (c8 : ℤ) * (2 * d2 + 1) - 4 * (c8 : ℤ)) :=
      ⟨(c8 : ℤ) * (2 * d2 + 1) - 2 * (c8 : ℤ), by ring⟩
    rw [harg, cexp_pi_I_even_int _ hev]
  linear_combination (quadGauss A (8 * c8) / (Real.sqrt ((8 * c8 : ℕ) : ℝ) : ℂ) *
    (-I * w) ^ (1 / 2 : ℂ) * jacobiTheta₂ (1 / 2) τ) * hexp

lemma th10_sl2_transform {A B D : ℤ} {C : ℕ} (hC : 0 < C)
    (hdet : A * D - B * (C : ℤ) = 1) (hC_even : Even C) (hB8 : (8 : ℤ) ∣ B)
    {τ : ℂ} (hτ : 0 < τ.im) :
    let w : ℂ := (C : ℂ) * τ + (D : ℂ)
    let τ' : ℂ := ((A : ℂ) * τ + (B : ℂ)) / w
    th10 τ' = (quadGauss A C / (Real.sqrt C : ℂ)) * (-I * w) ^ (1 / 2 : ℂ) * th10 τ := by
  intro w τ'
  obtain ⟨b8, rfl⟩ := hB8
  have hB_even : Even (8 * b8) := ⟨4 * b8, by ring⟩
  have hA_odd : Odd A := by
    have h1 : A * D = 1 + 8 * b8 * (C : ℤ) := by omega
    by_contra h
    rw [Int.not_odd_iff_even] at h
    have hev : Even (A * D) := h.mul_right D
    rw [h1] at hev
    have hodd : Odd (1 + 8 * b8 * (C : ℤ)) := ⟨4 * b8 * (C : ℤ), by ring⟩
    exact Int.not_even_iff_odd.mpr hodd hev
  obtain ⟨a2, rfl⟩ := hA_odd
  have hw_im : 0 < w.im := by
    have : w.im = (C : ℝ) * τ.im := by simp [w, Complex.mul_im]
    rw [this]; exact mul_pos (Nat.cast_pos.mpr hC) hτ
  have hw_ne : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw_im; linarith
  have h := jacobiTheta₂_sl2_transform hC hdet hC_even hB_even (τ' / 2) hτ
  dsimp only at h
  rw [th10, th2, mul_zero, add_zero, zero_add, h, th10, th2, mul_zero, add_zero, zero_add]
  have hwτ' : w * τ' = ((2 * a2 + 1 : ℤ) : ℂ) * τ + ((8 * b8 : ℤ) : ℂ) := by
    simp only [τ']; field_simp [hw_ne]
  have hwz : w * (τ' / 2) = (τ / 2 + (a2 : ℂ) * τ) + ((4 * b8 : ℤ) : ℂ) := by
    calc w * (τ' / 2) = (w * τ') / 2 := by ring
      _ = (((2 * a2 + 1 : ℤ) : ℂ) * τ + ((8 * b8 : ℤ) : ℂ)) / 2 := by rw [hwτ']
      _ = _ := by push_cast; ring
  rw [hwz, jacobiTheta₂_add_int_left, jacobiTheta₂_add_int_mul_tau]
  have hexp :
      cexp (π * I * τ' / 4) * cexp (π * I * (C : ℂ) * w * (τ' / 2) ^ 2) *
        cexp (-π * I * ((a2 : ℂ) ^ 2 * τ + 2 * (a2 : ℂ) * (τ / 2))) =
      cexp (π * I * τ / 4) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hdetC : ((2 * a2 + 1 : ℤ) : ℂ) * (D : ℂ) - ((8 * b8 : ℤ) : ℂ) * (C : ℂ) = 1 := by
      exact_mod_cast hdet
    have h1C : 1 + (C : ℂ) * (w * τ') = ((2 * a2 + 1 : ℤ) : ℂ) * w := by
      rw [hwτ']; simp only [w]; linear_combination -hdetC
    have hquad : τ' / 4 + (C : ℂ) * w * (τ' / 2) ^ 2 =
        ((2 * a2 + 1 : ℤ) : ℂ) * (w * τ') / 4 := by
      calc τ' / 4 + (C : ℂ) * w * (τ' / 2) ^ 2 = τ' * (1 + (C : ℂ) * (w * τ')) / 4 := by ring
        _ = τ' * (((2 * a2 + 1 : ℤ) : ℂ) * w) / 4 := by rw [h1C]
        _ = _ := by ring
    have harg : π * I * τ' / 4 + π * I * (C : ℂ) * w * (τ' / 2) ^ 2 +
        -π * I * ((a2 : ℂ) ^ 2 * τ + 2 * (a2 : ℂ) * (τ / 2)) =
        π * I * (((2 * (2 * a2 + 1) * b8 : ℤ) : ℂ)) + π * I * τ / 4 := by
      have : π * I * τ' / 4 + π * I * (C : ℂ) * w * (τ' / 2) ^ 2 =
          π * I * (τ' / 4 + (C : ℂ) * w * (τ' / 2) ^ 2) := by ring
      rw [this, hquad, hwτ']; push_cast; ring
    have hev : Even (2 * (2 * a2 + 1) * b8) := ⟨(2 * a2 + 1) * b8, by ring⟩
    rw [harg, Complex.exp_add, cexp_pi_I_even_int _ hev, one_mul]
  linear_combination (quadGauss (2 * a2 + 1) C / (Real.sqrt C : ℂ) * (-I * w) ^ (1 / 2 : ℂ) *
    jacobiTheta₂ (τ / 2) τ) * hexp

lemma th4_seven_sl2_transform {A B D : ℤ} {C : ℕ} (hC : 0 < C)
    (hdet : A * D - B * (C : ℤ) = 1) (hC98 : 98 ∣ C) (hB_even : Even B)
    {τ : ℂ} (hτ : 0 < τ.im) :
    let w : ℂ := (C : ℂ) * τ + (D : ℂ)
    let τ' : ℂ := ((A : ℂ) * τ + (B : ℂ)) / w
    th4 (1 / 14 : ℂ) τ' =
      (quadGauss A C / (Real.sqrt C : ℂ)) * (-I * w) ^ (1 / 2 : ℂ) *
        jacobiTheta₂ (4 * (D : ℂ) / 7) τ := by
  intro w τ'
  obtain ⟨c98, rfl⟩ := hC98
  have hC_even : Even (98 * c98) := ⟨49 * c98, by omega⟩
  have h := jacobiTheta₂_sl2_transform hC hdet hC_even hB_even (4 / 7 : ℂ) hτ
  dsimp only at h
  have h47 : (1 / 14 : ℂ) + 1 / 2 = 4 / 7 := by norm_num
  rw [th4, h47, h]
  have hwz : w * (4 / 7 : ℂ) = 4 * (D : ℂ) / 7 + (((56 * c98 : ℕ) : ℤ) : ℂ) * τ := by
    simp only [w]; push_cast; ring
  rw [hwz, jacobiTheta₂_add_int_mul_tau]
  have hexp :
      cexp (π * I * ((98 * c98 : ℕ) : ℂ) * w * (4 / 7 : ℂ) ^ 2) *
        cexp (-π * I * ((((56 * c98 : ℕ) : ℤ) : ℂ) ^ 2 * τ +
          2 * (((56 * c98 : ℕ) : ℤ) : ℂ) * (4 * (D : ℂ) / 7))) = 1 := by
    rw [← Complex.exp_add]
    have harg : π * I * ((98 * c98 : ℕ) : ℂ) * w * (4 / 7 : ℂ) ^ 2 +
        -π * I * ((((56 * c98 : ℕ) : ℤ) : ℂ) ^ 2 * τ +
          2 * (((56 * c98 : ℕ) : ℤ) : ℂ) * (4 * (D : ℂ) / 7)) =
        π * I * (((-(32 * (c98 : ℤ) * D) : ℤ) : ℂ)) := by
      simp only [w]; push_cast; ring
    have hev : Even (-(32 * (c98 : ℤ) * D)) := ⟨-(16 * (c98 : ℤ) * D), by ring⟩
    rw [harg, cexp_pi_I_even_int _ hev]
  linear_combination (quadGauss A (98 * c98) / (Real.sqrt ((98 * c98 : ℕ) : ℝ) : ℂ) *
    (-I * w) ^ (1 / 2 : ℂ) * jacobiTheta₂ (4 * (D : ℂ) / 7) τ) * hexp

lemma th1_seven_sl2_transform {A B D : ℤ} {C : ℕ} (hC : 0 < C)
    (hdet : A * D - B * (C : ℤ) = 1) (hC98 : 98 ∣ C) (hB8 : (8 : ℤ) ∣ B)
    {τ : ℂ} (hτ : 0 < τ.im) :
    let w : ℂ := (C : ℂ) * τ + (D : ℂ)
    let τ' : ℂ := ((A : ℂ) * τ + (B : ℂ)) / w
    th1 (1 / 14 : ℂ) τ' =
      (quadGauss A C / (Real.sqrt C : ℂ)) * (-I * w) ^ (1 / 2 : ℂ) *
        (-cexp (π * I * (4 * (D : ℂ) / 7)) * cexp (π * I * τ / 4) *
          jacobiTheta₂ (4 * (D : ℂ) / 7 + τ / 2) τ) := by
  intro w τ'
  obtain ⟨c98, rfl⟩ := hC98
  obtain ⟨b8, rfl⟩ := hB8
  have hC_even : Even (98 * c98) := ⟨49 * c98, by omega⟩
  have hB_even : Even (8 * b8) := ⟨4 * b8, by ring⟩
  have hA_odd : Odd A := by
    have h1 : A * D = 1 + 8 * b8 * ((98 * c98 : ℕ) : ℤ) := by omega
    by_contra h
    rw [Int.not_odd_iff_even] at h
    have hev : Even (A * D) := h.mul_right D
    rw [h1] at hev
    have hodd : Odd (1 + 8 * b8 * ((98 * c98 : ℕ) : ℤ)) := ⟨4 * b8 * ((98 * c98 : ℕ) : ℤ), by ring⟩
    exact Int.not_even_iff_odd.mpr hodd hev
  obtain ⟨a2, rfl⟩ := hA_odd
  have hw_im : 0 < w.im := by
    have : w.im = ((98 * c98 : ℕ) : ℝ) * τ.im := by simp [w, Complex.mul_im]
    rw [this]; exact mul_pos (Nat.cast_pos.mpr hC) hτ
  have hw_ne : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw_im; linarith
  have h47 : (1 / 14 : ℂ) + 1 / 2 + τ' / 2 = 4 / 7 + τ' / 2 := by ring
  have h := jacobiTheta₂_sl2_transform hC hdet hC_even hB_even (4 / 7 + τ' / 2) hτ
  dsimp only at h
  rw [th1, h47, h]
  set k : ℤ := 56 * (c98 : ℤ) + a2
  have hwτ' : w * τ' = ((2 * a2 + 1 : ℤ) : ℂ) * τ + ((8 * b8 : ℤ) : ℂ) := by
    simp only [τ']; field_simp [hw_ne]
  have hwz : w * (4 / 7 + τ' / 2) =
      ((4 * (D : ℂ) / 7 + τ / 2) + (k : ℂ) * τ) + ((4 * b8 : ℤ) : ℂ) := by
    calc w * (4 / 7 + τ' / 2) = 4 / 7 * w + (w * τ') / 2 := by ring
      _ = 4 / 7 * (((98 * c98 : ℕ) : ℂ) * τ + (D : ℂ)) +
          (((2 * a2 + 1 : ℤ) : ℂ) * τ + ((8 * b8 : ℤ) : ℂ)) / 2 := by rw [hwτ']
      _ = _ := by simp only [k]; push_cast; ring
  rw [hwz, jacobiTheta₂_add_int_left, jacobiTheta₂_add_int_mul_tau]
  have hexp :
      -I * cexp (π * I * τ' / 4 + π * I * (1 / 14 : ℂ)) *
        cexp (π * I * ((98 * c98 : ℕ) : ℂ) * w * (4 / 7 + τ' / 2) ^ 2) *
        cexp (-π * I * ((k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * (4 * (D : ℂ) / 7 + τ / 2))) =
      -cexp (π * I * (4 * (D : ℂ) / 7)) * cexp (π * I * τ / 4) := by
    have hnegI : -I = -cexp ((π : ℂ) / 2 * I) := by rw [Complex.exp_pi_div_two_mul_I]
    rw [hnegI]
    have hlhs : -cexp ((π : ℂ) / 2 * I) * cexp (π * I * τ' / 4 + π * I * (1 / 14 : ℂ)) *
        cexp (π * I * ((98 * c98 : ℕ) : ℂ) * w * (4 / 7 + τ' / 2) ^ 2) *
        cexp (-π * I * ((k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * (4 * (D : ℂ) / 7 + τ / 2))) =
        -(cexp ((π : ℂ) / 2 * I) * cexp (π * I * τ' / 4 + π * I * (1 / 14 : ℂ)) *
          cexp (π * I * ((98 * c98 : ℕ) : ℂ) * w * (4 / 7 + τ' / 2) ^ 2) *
          cexp (-π * I * ((k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * (4 * (D : ℂ) / 7 + τ / 2)))) := by ring
    have hrhs : -cexp (π * I * (4 * (D : ℂ) / 7)) * cexp (π * I * τ / 4) =
        -(cexp (π * I * (4 * (D : ℂ) / 7)) * cexp (π * I * τ / 4)) := by ring
    rw [hlhs, hrhs]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    conv_rhs => rw [← Complex.exp_add]
    have hdetC : ((2 * a2 + 1 : ℤ) : ℂ) * (D : ℂ) - ((8 * b8 : ℤ) : ℂ) * ((98 * c98 : ℕ) : ℂ) = 1 := by
      exact_mod_cast hdet
    have h1C : 1 + ((98 * c98 : ℕ) : ℂ) * (w * τ') = ((2 * a2 + 1 : ℤ) : ℂ) * w := by
      rw [hwτ']; simp only [w]; linear_combination -hdetC
    have hquad : τ' / 4 + ((98 * c98 : ℕ) : ℂ) * w * (τ' / 2) ^ 2 =
        ((2 * a2 + 1 : ℤ) : ℂ) * (w * τ') / 4 := by
      calc τ' / 4 + ((98 * c98 : ℕ) : ℂ) * w * (τ' / 2) ^ 2
          = τ' * (1 + ((98 * c98 : ℕ) : ℂ) * (w * τ')) / 4 := by ring
        _ = τ' * (((2 * a2 + 1 : ℤ) : ℂ) * w) / 4 := by rw [h1C]
        _ = _ := by ring
    have harg : (π : ℂ) / 2 * I + (π * I * τ' / 4 + π * I * (1 / 14 : ℂ)) +
        π * I * ((98 * c98 : ℕ) : ℂ) * w * (4 / 7 + τ' / 2) ^ 2 +
        -π * I * ((k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * (4 * (D : ℂ) / 7 + τ / 2)) =
        π * I * (((2 * (2 * a2 + 1) * b8 - 32 * (c98 : ℤ) * D : ℤ) : ℂ)) +
        (π * I * (4 * (D : ℂ) / 7) + π * I * τ / 4) := by
      have hsplit : π * I * τ' / 4 + π * I * ((98 * c98 : ℕ) : ℂ) * w * (4 / 7 + τ' / 2) ^ 2 =
          π * I * (τ' / 4 + ((98 * c98 : ℕ) : ℂ) * w * (τ' / 2) ^ 2) +
          π * I * ((98 * c98 : ℕ) : ℂ) * (16 / 49 * w + 4 / 7 * (w * τ')) := by ring
      have hgoal : (π : ℂ) / 2 * I + (π * I * τ' / 4 + π * I * (1 / 14 : ℂ)) +
          π * I * ((98 * c98 : ℕ) : ℂ) * w * (4 / 7 + τ' / 2) ^ 2 +
          -π * I * ((k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * (4 * (D : ℂ) / 7 + τ / 2)) =
          (π : ℂ) / 2 * I + π * I * (1 / 14 : ℂ) +
          (π * I * τ' / 4 + π * I * ((98 * c98 : ℕ) : ℂ) * w * (4 / 7 + τ' / 2) ^ 2) +
          -π * I * ((k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * (4 * (D : ℂ) / 7 + τ / 2)) := by ring
      rw [hgoal, hsplit, hquad, hwτ']
      simp only [w, k]
      push_cast at hdetC ⊢
      linear_combination (-(4 / 7 : ℂ) * π * I) * hdetC
    have hev : Even (2 * (2 * a2 + 1) * b8 - 32 * (c98 : ℤ) * D) :=
      ⟨(2 * a2 + 1) * b8 - 16 * (c98 : ℤ) * D, by ring⟩
    rw [harg, Complex.exp_add, cexp_pi_I_even_int _ hev, one_mul]
  linear_combination (quadGauss (2 * a2 + 1) (98 * c98) / (Real.sqrt ((98 * c98 : ℕ) : ℝ) : ℂ) *
    (-I * w) ^ (1 / 2 : ℂ) * jacobiTheta₂ (4 * (D : ℂ) / 7 + τ / 2) τ) * hexp

/-! ### Section 4: Specializations at D = 1 and D = 25 (mod 56), and Dirichlet killer matrix -/

lemma th4_seven_sl2_D1 {A B : ℤ} {C : ℕ} (hC : 0 < C)
    (hdet : A * 1 - B * (C : ℤ) = 1) (hC98 : 98 ∣ C) (hB_even : Even B)
    {τ : ℂ} (hτ : 0 < τ.im) :
    let w : ℂ := (C : ℂ) * τ + 1
    let τ' : ℂ := ((A : ℂ) * τ + (B : ℂ)) / w
    th4 (1 / 14 : ℂ) τ' =
      (quadGauss A C / (Real.sqrt C : ℂ)) * (-I * w) ^ (1 / 2 : ℂ) * th4 (1 / 14 : ℂ) τ := by
  have h := th4_seven_sl2_transform hC hdet hC98 hB_even hτ
  dsimp only at h ⊢
  have h47 : (4 : ℂ) * ((1 : ℤ) : ℂ) / 7 = 1 / 14 + 1 / 2 := by push_cast; norm_num
  rw [h47] at h
  simpa [th4] using h

lemma th1_seven_sl2_D1 {A B : ℤ} {C : ℕ} (hC : 0 < C)
    (hdet : A * 1 - B * (C : ℤ) = 1) (hC98 : 98 ∣ C) (hB8 : (8 : ℤ) ∣ B)
    {τ : ℂ} (hτ : 0 < τ.im) :
    let w : ℂ := (C : ℂ) * τ + 1
    let τ' : ℂ := ((A : ℂ) * τ + (B : ℂ)) / w
    th1 (1 / 14 : ℂ) τ' =
      (quadGauss A C / (Real.sqrt C : ℂ)) * (-I * w) ^ (1 / 2 : ℂ) * th1 (1 / 14 : ℂ) τ := by
  have h := th1_seven_sl2_transform hC hdet hC98 hB8 hτ
  dsimp only at h ⊢
  simp only [Int.cast_one] at h
  have h47 : (4 : ℂ) * 1 / 7 + τ / 2 = 1 / 14 + 1 / 2 + τ / 2 := by ring
  have hexp : -cexp (π * I * (4 * 1 / 7)) * cexp (π * I * τ / 4) =
      -I * cexp (π * I * τ / 4 + π * I * (1 / 14 : ℂ)) := by
    have hnegI : (-I : ℂ) = -cexp ((π : ℂ) / 2 * I) := by rw [Complex.exp_pi_div_two_mul_I]
    conv_rhs => rw [hnegI]
    have hlhs : -cexp (π * I * (4 * 1 / 7)) * cexp (π * I * τ / 4) =
        -(cexp (π * I * (4 * 1 / 7)) * cexp (π * I * τ / 4)) := by ring
    have hrhs : -cexp ((π : ℂ) / 2 * I) * cexp (π * I * τ / 4 + π * I * (1 / 14 : ℂ)) =
        -(cexp ((π : ℂ) / 2 * I) * cexp (π * I * τ / 4 + π * I * (1 / 14 : ℂ))) := by ring
    rw [hlhs, hrhs, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; ring
  rw [h, th1, h47, hexp]

lemma th4_seven_sl2_D25 {A B D : ℤ} {C : ℕ} (hC : 0 < C)
    (hdet : A * D - B * (C : ℤ) = 1) (hC98 : 98 ∣ C) (hB_even : Even B)
    (hD56 : ∃ q : ℤ, D = 56 * q + 25) {τ : ℂ} (hτ : 0 < τ.im) :
    let w : ℂ := (C : ℂ) * τ + (D : ℂ)
    let τ' : ℂ := ((A : ℂ) * τ + (B : ℂ)) / w
    th4 (1 / 14 : ℂ) τ' =
      (quadGauss A C / (Real.sqrt C : ℂ)) * (-I * w) ^ (1 / 2 : ℂ) * th4 (3 / 14 : ℂ) τ := by
  have h := th4_seven_sl2_transform hC hdet hC98 hB_even hτ
  dsimp only at h ⊢
  obtain ⟨q, rfl⟩ := hD56
  have harg : 4 * ((56 * q + 25 : ℤ) : ℂ) / 7 = (2 / 7 : ℂ) + ((32 * q + 14 : ℤ) : ℂ) := by
    push_cast; ring
  have hj : jacobiTheta₂ (4 * ((56 * q + 25 : ℤ) : ℂ) / 7) τ = th4 (3 / 14 : ℂ) τ := by
    rw [harg, jacobiTheta₂_add_int_left, ← jacobiTheta₂_neg_left]
    have h2 : -(2 / 7 : ℂ) = ((3 / 14 : ℂ) + 1 / 2) + ((-1 : ℤ) : ℂ) := by push_cast; norm_num
    rw [h2, jacobiTheta₂_add_int_left, th4]
  rw [h, hj]

lemma th1_seven_sl2_D25 {A B D : ℤ} {C : ℕ} (hC : 0 < C)
    (hdet : A * D - B * (C : ℤ) = 1) (hC98 : 98 ∣ C) (hB8 : (8 : ℤ) ∣ B)
    (hD56 : ∃ q : ℤ, D = 56 * q + 25) {τ : ℂ} (hτ : 0 < τ.im) :
    let w : ℂ := (C : ℂ) * τ + (D : ℂ)
    let τ' : ℂ := ((A : ℂ) * τ + (B : ℂ)) / w
    th1 (1 / 14 : ℂ) τ' =
      -((quadGauss A C / (Real.sqrt C : ℂ)) * (-I * w) ^ (1 / 2 : ℂ) * th1 (3 / 14 : ℂ) τ) := by
  have h := th1_seven_sl2_transform hC hdet hC98 hB8 hτ
  dsimp only at h ⊢
  obtain ⟨q, rfl⟩ := hD56
  have harg : 4 * ((56 * q + 25 : ℤ) : ℂ) / 7 = (2 / 7 : ℂ) + ((32 * q + 14 : ℤ) : ℂ) := by
    push_cast; ring
  have hj : jacobiTheta₂ (4 * ((56 * q + 25 : ℤ) : ℂ) / 7 + τ / 2) τ =
      jacobiTheta₂ (-(3 / 14 : ℂ) + 1 / 2 + τ / 2) τ := by
    have h1 : 4 * ((56 * q + 25 : ℤ) : ℂ) / 7 + τ / 2 =
        (-(3 / 14 : ℂ) + 1 / 2 + τ / 2) + ((32 * q + 14 : ℤ) : ℂ) := by
      push_cast; ring
    rw [h1, jacobiTheta₂_add_int_left]
  have hexp : -cexp (π * I * (4 * ((56 * q + 25 : ℤ) : ℂ) / 7)) * cexp (π * I * τ / 4) =
      -I * cexp (π * I * τ / 4 + π * I * -(3 / 14 : ℂ)) := by
    have hnegI : (-I : ℂ) = -cexp ((π : ℂ) / 2 * I) := by rw [Complex.exp_pi_div_two_mul_I]
    conv_rhs => rw [hnegI]
    rw [harg, mul_add, Complex.exp_add]
    have hev : Even (32 * q + 14) := ⟨16 * q + 7, by ring⟩
    rw [cexp_pi_I_even_int _ hev, mul_one]
    have hlhs : -cexp (π * I * (2 / 7 : ℂ)) * cexp (π * I * τ / 4) =
        -(cexp (π * I * (2 / 7 : ℂ)) * cexp (π * I * τ / 4)) := by ring
    have hrhs : -cexp ((π : ℂ) / 2 * I) * cexp (π * I * τ / 4 + π * I * -(3 / 14 : ℂ)) =
        -(cexp ((π : ℂ) / 2 * I) * cexp (π * I * τ / 4 + π * I * -(3 / 14 : ℂ))) := by ring
    rw [hlhs, hrhs, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; ring
  have hneg : -cexp (π * I * (4 * ((56 * q + 25 : ℤ) : ℂ) / 7)) * cexp (π * I * τ / 4) *
      jacobiTheta₂ (4 * ((56 * q + 25 : ℤ) : ℂ) / 7 + τ / 2) τ = -th1 (3 / 14 : ℂ) τ := by
    rw [hexp, hj, ← th1, th1_neg]
  rw [h, hneg]; ring

/-- Existence of a killer matrix gamma = [[A, B], [C, D]] in SL_2(Z) with C = 56 * M,
98 | C, 8 | B, D = 25 (mod 56), and equal quadratic Gauss sum factors for all divisors m_j | M. -/
lemma exists_killer_matrix {r : ℕ} (m : Fin r → ℕ) (hm : ∀ j : Fin r, 0 < m j) :
    ∃ (A B : ℤ) (C D : ℕ),
      0 < C ∧ 98 ∣ C ∧ (8 : ℤ) ∣ B ∧
      A * (D : ℤ) - B * (C : ℤ) = 1 ∧
      Odd (D : ℤ) ∧
      (∃ q : ℤ, (D : ℤ) = 56 * q + 25) ∧
      ∀ j : Fin r,
        m j ∣ C ∧ 0 < C / m j ∧ 8 ∣ (C / m j) ∧
        quadGauss A (C / m j) / (Real.sqrt ((C / m j : ℕ) : ℝ) : ℂ) =
          quadGauss A C / (Real.sqrt (C : ℝ) : ℂ) := by
  let M : ℕ := 14 * ∏ j : Fin r, m j
  have hM_pos : 0 < M := mul_pos (by norm_num) (Finset.prod_pos fun j _ => hm j)
  have hm_dvd_M : ∀ j : Fin r, m j ∣ M := fun j =>
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem m (Finset.mem_univ j)) 14
  let M' : ℕ := ordCompl[7] M
  have hM'_pos : 0 < M' := Nat.ordCompl_pos 7 hM_pos.ne'
  have h7_cop_M' : Nat.Coprime 7 M' := Nat.coprime_ordCompl Nat.prime_seven hM_pos.ne'
  have h8M'_cop_7 : Nat.Coprime (8 * M') 7 :=
    (show Nat.Coprime 8 7 by decide).mul_left h7_cop_M'.symm
  let cr := Nat.chineseRemainder h8M'_cop_7 1 4
  let d₀ : ℕ := cr.val
  have hd₀_1 : d₀ ≡ 1 [MOD 8 * M'] := cr.property.1
  have hd₀_4 : d₀ ≡ 4 [MOD 7] := cr.property.2
  have hd₀_cop_8M' : d₀.Coprime (8 * M') := by
    rw [Nat.Coprime, hd₀_1.gcd_eq]; exact Nat.gcd_one_left _
  have hd₀_cop_7 : d₀.Coprime 7 := by
    rw [Nat.Coprime, hd₀_4.gcd_eq]; decide
  have hd₀_cop_56M' : d₀.Coprime (56 * M') := by
    have hmul : 56 * M' = (8 * M') * 7 := by ring
    rw [hmul]
    exact hd₀_cop_8M'.mul_right hd₀_cop_7
  have h56M'_ne : 56 * M' ≠ 0 := by positivity
  obtain ⟨D, hD_gt, hD_prime, hD_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (56 * M) h56M'_ne hd₀_cop_56M'
  have hD_pos : 0 < D := hD_prime.pos
  have hD_mod_8M' : D ≡ 1 [MOD 8 * M'] :=
    (hD_mod.of_dvd ⟨7, by ring⟩).trans hd₀_1
  have hD_mod_8 : D ≡ 1 [MOD 8] := hD_mod_8M'.of_dvd ⟨M', rfl⟩
  have hD_mod_M' : D ≡ 1 [MOD M'] := hD_mod_8M'.of_dvd ⟨8, by ring⟩
  have hD_mod_7 : D ≡ 4 [MOD 7] :=
    (hD_mod.of_dvd ⟨8 * M', by ring⟩).trans hd₀_4
  have hD_rem8 : D % 8 = 1 := hD_mod_8
  have hD_rem4 : D % 4 = 1 := by omega
  have hD_rem7 : D % 7 = 4 := hD_mod_7
  have hD_rem56 : D % 56 = 25 := by omega
  have hD56 : ∃ q : ℤ, (D : ℤ) = 56 * q + 25 := ⟨((D / 56 : ℕ) : ℤ), by omega⟩
  have hD_odd : Odd (D : ℤ) := ⟨((D / 2 : ℕ) : ℤ), by omega⟩
  have hD_ne2 : D ≠ 2 := by omega
  have : Fact D.Prime := ⟨hD_prime⟩
  -- Every prime divisor p of M is a square mod D
  have hp_sq : ∀ p : ℕ, p.Prime → p ∣ M → IsSquare (p : ZMod D) := by
    intro p hp hpM
    have hp_le_M : p ≤ M := Nat.le_of_dvd hM_pos hpM
    have hp_lt_D : p < D := by omega
    have hp_ne0 : (p : ZMod D) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hp.pos hp_lt_D
    by_cases hp2 : p = 2
    · subst hp2
      rw [Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff hD_ne2]
      exact Or.inl hD_rem8
    · by_cases hp7 : p = 7
      · subst hp7
        have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
        rw [← legendreSym.eq_one_iff' D hp_ne0]
        rw [← legendreSym.quadratic_reciprocity_one_mod_four hD_rem4 (by decide : (7 : ℕ) ≠ 2)]
        have hD7_ne0 : (D : ZMod 7) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hdvd
          have : D % 7 = 0 := Nat.mod_eq_zero_of_dvd hdvd
          omega
        rw [legendreSym.eq_one_iff' 7 hD7_ne0]
        have hD7_eq : (D : ZMod 7) = ((4 : ℕ) : ZMod 7) :=
          (ZMod.natCast_eq_natCast_iff D 4 7).mpr hD_mod_7
        rw [hD7_eq]
        exact ⟨(2 : ZMod 7), by norm_num⟩
      · have hp_dvd_M' : p ∣ M' := by
          have hfact : ordProj[7] M * M' = M := Nat.ordProj_mul_ordCompl_eq_self M 7
          rw [← hfact] at hpM
          rcases hp.dvd_mul.mp hpM with h7pow | hM'
          · exfalso
            have hp7_dvd : p ∣ 7 := hp.dvd_of_dvd_pow h7pow
            rcases (Nat.dvd_prime Nat.prime_seven).mp hp7_dvd with h1 | h7
            · exact hp.ne_one h1
            · exact hp7 h7
          · exact hM'
        have hD_mod_p : D ≡ 1 [MOD p] := hD_mod_M'.of_dvd hp_dvd_M'
        have : Fact p.Prime := ⟨hp⟩
        rw [← legendreSym.eq_one_iff' D hp_ne0]
        rw [← legendreSym.quadratic_reciprocity_one_mod_four hD_rem4 hp2]
        have hDp_eq : (D : ZMod p) = (1 : ZMod p) := by
          have h : (D : ZMod p) = ((1 : ℕ) : ZMod p) := (ZMod.natCast_eq_natCast_iff D 1 p).mpr hD_mod_p
          simpa using h
        have hDp_ne0 : (D : ZMod p) ≠ 0 := by rw [hDp_eq]; exact one_ne_zero
        rw [legendreSym.eq_one_iff' p hDp_ne0, hDp_eq]
        exact IsSquare.one
  -- Every divisor d of M is a unit square in ZMod D
  have hd_sq : ∀ d : ℕ, d ∣ M → ∃ s : ZMod D, IsUnit s ∧ s ^ 2 = (d : ZMod D) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hdM
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdM hM_pos
      by_cases hd1 : d = 1
      · subst hd1
        exact ⟨1, isUnit_one, by simp⟩
      · let p := d.minFac
        have hp : p.Prime := Nat.minFac_prime hd1
        have hp_dvd_d : p ∣ d := Nat.minFac_dvd d
        have hp_dvd_M : p ∣ M := hp_dvd_d.trans hdM
        let d' := d / p
        have hpd' : p * d' = d := Nat.mul_div_cancel' hp_dvd_d
        have hd'_lt : d' < d := Nat.div_lt_self hd_pos hp.one_lt
        have hd'_dvd_M : d' ∣ M := dvd_trans ⟨p, by rw [mul_comm, hpd']⟩ hdM
        obtain ⟨s1, hs1⟩ := hp_sq p hp hp_dvd_M
        obtain ⟨s2, hs2_u, hs2⟩ := ih d' hd'_lt hd'_dvd_M
        have hp_lt_D : p < D := by
          have := Nat.le_of_dvd hM_pos hp_dvd_M
          omega
        have hp_ne0 : (p : ZMod D) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt hp.pos hp_lt_D
        have hs1_ne0 : s1 ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hs1; exact hp_ne0 hs1
        have hs1_u : IsUnit s1 := isUnit_iff_ne_zero.mpr hs1_ne0
        refine ⟨s1 * s2, hs1_u.mul hs2_u, ?_⟩
        rw [mul_pow, sq, ← hs1, hs2, ← Nat.cast_mul, hpd']
  -- Set C = 56 * M and solve A * D - B * C = 1 with 8 | B
  let C : ℕ := 56 * M
  have hC_pos : 0 < C := by positivity
  have hC_even : Even C := ⟨28 * M, by simp [C]; omega⟩
  have hC98 : 98 ∣ C := by
    refine ⟨8 * ∏ j : Fin r, m j, ?_⟩
    simp only [C, M]; ring
  have hD_cop_8C : Nat.Coprime D (8 * C) := by
    rw [hD_prime.coprime_iff_not_dvd]
    intro hdvd
    rcases hD_prime.dvd_mul.mp hdvd with h8 | hC_d
    · have := Nat.le_of_dvd (by norm_num) h8; omega
    · have := Nat.le_of_dvd hC_pos hC_d; omega
  have hgcd : (D : ℤ).gcd (8 * (C : ℤ)) = 1 := by
    have h1 : (D : ℤ).gcd (8 * (C : ℤ)) = Nat.gcd D (8 * C) := by
      rw [show (8 * (C : ℤ)) = ((8 * C : ℕ) : ℤ) by push_cast; rfl, Int.gcd_natCast_natCast]
    rw [h1, hD_cop_8C]
  let A : ℤ := Int.gcdA (D : ℤ) (8 * (C : ℤ))
  let B₀ : ℤ := Int.gcdB (D : ℤ) (8 * (C : ℤ))
  let B : ℤ := -(8 * B₀)
  have hbez := Int.gcd_eq_gcd_ab (D : ℤ) (8 * (C : ℤ))
  rw [hgcd] at hbez
  have hdet : A * (D : ℤ) - B * (C : ℤ) = 1 := by
    have : (1 : ℤ) = (D : ℤ) * A + 8 * (C : ℤ) * B₀ := by exact_mod_cast hbez
    simp only [B]; linarith
  have hB8 : (8 : ℤ) ∣ B := ⟨-B₀, by simp only [B]; ring⟩
  have hB_even : Even B := ⟨-(4 * B₀), by simp only [B]; ring⟩
  refine ⟨A, B, C, D, hC_pos, hC98, hB8, hdet, hD_odd, hD56, fun j => ?_⟩
  have hm_dvd_C : m j ∣ C := dvd_mul_of_dvd_right (hm_dvd_M j) 56
  let cj : ℕ := C / m j
  have hmcj : cj * m j = C := Nat.div_mul_cancel hm_dvd_C
  have hcj_pos : 0 < cj :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hmcj; exact hC_pos.ne' hmcj.symm
  have hcj8 : 8 ∣ cj := by
    obtain ⟨qM, hqM⟩ := hm_dvd_M j
    have hcj_eq : cj = 56 * qM := by
      have : cj * m j = (56 * qM) * m j := by
        calc cj * m j = 56 * M := hmcj
          _ = 56 * (m j * qM) := by rw [hqM]
          _ = (56 * qM) * m j := by ring
      exact Nat.eq_of_mul_eq_mul_right (hm j) this
    exact ⟨7 * qM, by rw [hcj_eq]; ring⟩
  have hcj_even : Even cj := by
    obtain ⟨k, hk⟩ := hcj8
    exact ⟨4 * k, by omega⟩
  have hdet_j : A * (D : ℤ) - ((m j : ℤ) * B) * (cj : ℤ) = 1 := by
    have hmcjZ : (cj : ℤ) * (m j : ℤ) = (C : ℤ) := by exact_mod_cast hmcj
    linear_combination hdet - B * hmcjZ
  have hBj_even : Even ((m j : ℤ) * B) := hB_even.mul_left _
  obtain ⟨s, hs_u, hs_sq⟩ := hd_sq (m j) (hm_dvd_M j)
  refine ⟨hm_dvd_C, hcj_pos, hcj8, ?_⟩
  rw [quadGauss_A_eq_D hcj_pos hdet_j hcj_even hBj_even,
      landsberg_schaar hD_pos hcj_pos hcj_even,
      quadGauss_mul_sq_mod hcj_even hD_pos hs_u hs_sq,
      hmcj,
      ← landsberg_schaar hD_pos hC_pos hC_even,
      ← quadGauss_A_eq_D hC_pos hdet hC_even hB_even]

/-! ### Section 5: Analyticity on the upper half-plane, scaling trick, and final disproof -/

def U : Set ℂ := {τ : ℂ | 0 < τ.im}

lemma isOpen_U : IsOpen U := isOpen_lt continuous_const Complex.continuous_im

lemma isPreconnected_U : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected

lemma differentiableOn_jacobiTheta₂_comp {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hg_im : ∀ τ ∈ U, 0 < (g τ).im) :
    DifferentiableOn ℂ (fun τ => jacobiTheta₂ (f τ) (g τ)) U := by
  intro τ hτ
  have hf' : DifferentiableAt ℂ f τ := hf.differentiableAt (isOpen_U.mem_nhds hτ)
  have hg' : DifferentiableAt ℂ g τ := hg.differentiableAt (isOpen_U.mem_nhds hτ)
  have hj : DifferentiableAt ℂ (fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2) (f τ, g τ) :=
    (hasFDerivAt_jacobiTheta₂ (f τ) (hg_im τ hτ)).differentiableAt
  exact (hj.comp τ (hf'.prodMk hg')).differentiableWithinAt

lemma differentiableOn_th00 : DifferentiableOn ℂ th00 U :=
  differentiableOn_jacobiTheta₂_comp (differentiableOn_const 0) differentiableOn_id (fun _ hτ => hτ)

lemma differentiableOn_th01 : DifferentiableOn ℂ th01 U :=
  differentiableOn_jacobiTheta₂_comp (differentiableOn_const ((0 : ℂ) + 1 / 2))
    differentiableOn_id (fun _ hτ => hτ)

lemma differentiableOn_th10 : DifferentiableOn ℂ th10 U := by
  have h1 : DifferentiableOn ℂ (fun τ : ℂ => cexp (π * I * τ / 4)) U :=
    (((differentiableOn_const _).mul differentiableOn_id).div_const 4).cexp
  have h2 : DifferentiableOn ℂ (fun τ : ℂ => jacobiTheta₂ (τ / 2) τ) U :=
    differentiableOn_jacobiTheta₂_comp (differentiableOn_id.div_const 2) differentiableOn_id (fun _ hτ => hτ)
  refine (h1.mul h2).congr fun τ _ => ?_
  simp [th10, th2]

lemma differentiableOn_th4_const (z : ℂ) : DifferentiableOn ℂ (fun τ => th4 z τ) U :=
  differentiableOn_jacobiTheta₂_comp (differentiableOn_const (z + 1 / 2)) differentiableOn_id (fun _ hτ => hτ)

lemma differentiableOn_th1_const (z : ℂ) : DifferentiableOn ℂ (fun τ => th1 z τ) U := by
  have h1 : DifferentiableOn ℂ (fun τ : ℂ => -I * cexp (π * I * τ / 4 + π * I * z)) U :=
    (differentiableOn_const (-I)).mul
      ((((differentiableOn_const _).mul differentiableOn_id).div_const 4).add
        (differentiableOn_const _)).cexp
  have h2 : DifferentiableOn ℂ (fun τ : ℂ => jacobiTheta₂ (z + 1 / 2 + τ / 2) τ) U :=
    differentiableOn_jacobiTheta₂_comp
      ((differentiableOn_const (z + 1 / 2)).add (differentiableOn_id.div_const 2))
      differentiableOn_id (fun _ hτ => hτ)
  exact h1.mul h2

lemma differentiableOn_th00_mul {m : ℕ} (hm : 0 < m) :
    DifferentiableOn ℂ (fun τ => th00 ((m : ℂ) * τ)) U := by
  refine differentiableOn_jacobiTheta₂_comp (differentiableOn_const 0)
    ((differentiableOn_const (m : ℂ)).mul differentiableOn_id) (fun τ hτ => ?_)
  have : ((m : ℂ) * τ).im = (m : ℝ) * τ.im := by simp [Complex.mul_im]
  rw [this]; exact mul_pos (Nat.cast_pos.mpr hm) hτ

lemma differentiableOn_th01_mul {m : ℕ} (hm : 0 < m) :
    DifferentiableOn ℂ (fun τ => th01 ((m : ℂ) * τ)) U := by
  refine differentiableOn_jacobiTheta₂_comp (differentiableOn_const ((0 : ℂ) + 1 / 2))
    ((differentiableOn_const (m : ℂ)).mul differentiableOn_id) (fun τ hτ => ?_)
  have : ((m : ℂ) * τ).im = (m : ℝ) * τ.im := by simp [Complex.mul_im]
  rw [this]; exact mul_pos (Nat.cast_pos.mpr hm) hτ

lemma differentiableOn_mvPolynomial_eval {σ : Type*} (P : MvPolynomial σ ℂ)
    {v : ℂ → σ → ℂ} (hv : ∀ i : σ, DifferentiableOn ℂ (fun τ => v τ i) U) :
    DifferentiableOn ℂ (fun τ => MvPolynomial.eval (v τ) P) U := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [differentiableOn_const]
  | add p q hp hq =>
    simp_rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp_rw [map_mul, MvPolynomial.eval_X]
    exact hp.mul (hv i)

lemma differentiableOn_sl2_map {A B D : ℤ} {C : ℕ} (hC : 0 < C) :
    DifferentiableOn ℂ (fun τ : ℂ => ((A : ℂ) * τ + (B : ℂ)) / ((C : ℂ) * τ + (D : ℂ))) U := by
  refine DifferentiableOn.div
    (((differentiableOn_const _).mul differentiableOn_id).add (differentiableOn_const _))
    (((differentiableOn_const _).mul differentiableOn_id).add (differentiableOn_const _))
    (fun τ hτ h0 => ?_)
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    Complex.intCast_im, zero_mul, add_zero, Complex.zero_im] at him
  have hpos : 0 < (C : ℝ) * τ.im := mul_pos (Nat.cast_pos.mpr hC) hτ
  linarith

noncomputable def scalePoly {σ : Type*} (P : MvPolynomial σ ℂ) (v : σ → ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.C (v i) * Polynomial.X) P

lemma eval_scalePoly {σ : Type*} (P : MvPolynomial σ ℂ) (v : σ → ℂ) (lam : ℂ) :
    Polynomial.eval lam (scalePoly P v) = MvPolynomial.eval (fun i => lam * v i) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [scalePoly]
  | add p q hp hq =>
    simp only [scalePoly, map_add, Polynomial.eval_add]
    rw [← scalePoly, ← scalePoly, hp, hq]
  | mul_X p i hp =>
    simp only [scalePoly, map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, MvPolynomial.eval_X]
    rw [← scalePoly, hp]; ring

lemma norm_cpow_half {z : ℂ} (hz : z ≠ 0) : ‖z ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖z‖ := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp]
  have hre : (Complex.log z * (1 / 2 : ℂ)).re = Real.log ‖z‖ / 2 := by
    rw [Complex.mul_re, Complex.log_re]; norm_num; ring
  rw [hre, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
  congr 1; ring

lemma poly_eq_zero_of_unbounded_roots {F : Polynomial ℂ}
    (h : ∀ R : ℝ, ∃ z : ℂ, R < ‖z‖ ∧ F.eval z = 0) : F = 0 := by
  by_contra hF
  let R : ℝ := ∑ z ∈ F.roots.toFinset, ‖z‖
  obtain ⟨z, hzR, hz0⟩ := h R
  have hz_mem : z ∈ F.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hF).mpr hz0)
  have hle : ‖z‖ ≤ R :=
    Finset.single_le_sum (fun w _ => norm_nonneg w) hz_mem
  linarith

lemma disproof_main :
    ¬ (∀ (b a : ℕ), Nat.Prime b → Odd b → 0 < a → a < b →
      ∃ (r : ℕ) (m : Fin r → ℕ) (P Q : MvPolynomial (Fin r ⊕ Fin r) ℂ),
        (∀ j : Fin r, 0 < m j) ∧
        ∀ (k : ℝ), 0 < k → k < 1 →
          let q : ℂ := (ellipticNome k : ℂ)
          let vals : Fin r ⊕ Fin r → ℂ :=
            Sum.elim (fun j => theta00 (q ^ m j)) (fun j => theta01 (q ^ m j))
          MvPolynomial.eval vals Q ≠ 0 ∧
          (jacobiSn ((a : ℝ) * ellipticK k / (b : ℝ)) k : ℂ) =
            MvPolynomial.eval vals P / MvPolynomial.eval vals Q) := by
  intro h_main
  obtain ⟨r, m, P, Q, hm_pos, h_id⟩ :=
    h_main 7 1 Nat.prime_seven ⟨3, by norm_num⟩ one_pos (by norm_num)
  let V : ℂ → Fin r ⊕ Fin r → ℂ :=
    fun τ => Sum.elim (fun j => th00 ((m j : ℂ) * τ)) (fun j => th01 ((m j : ℂ) * τ))
  let H : ℂ → ℂ := fun τ =>
    th10 τ * th4 (1 / 14 : ℂ) τ * MvPolynomial.eval (V τ) P -
      th00 τ * th1 (1 / 14 : ℂ) τ * MvPolynomial.eval (V τ) Q
  -- Step 1: On the imaginary axis τ = I * t (t > 0), Q(V(I*t)) ≠ 0 and H(I*t) = 0
  have h_imag : ∀ t : ℝ, 0 < t →
      MvPolynomial.eval (V (I * (t : ℂ))) Q ≠ 0 ∧ H (I * (t : ℂ)) = 0 := by
    intro t ht
    have hk := kOf_mem_Ioo ht
    obtain ⟨hQ, hsn⟩ := h_id (kOf t) hk.1 hk.2
    have hV_eq : Sum.elim (fun j => theta00 ((ellipticNome (kOf t) : ℂ) ^ m j))
        (fun j => theta01 ((ellipticNome (kOf t) : ℂ) ^ m j)) = V (I * (t : ℂ)) := by
      ext x
      cases x with
      | inl j =>
        simp only [V, Sum.elim_inl, ellipticNome_kOf ht]
        exact theta00_pow_eq_th00 ht (hm_pos j)
      | inr j =>
        simp only [V, Sum.elim_inr, ellipticNome_kOf ht]
        exact theta01_pow_eq_th01 ht (hm_pos j)
    rw [hV_eq] at hQ hsn
    refine ⟨hQ, ?_⟩
    have hsn7 := jacobiSn_div_seven_kOf ht
    rw [hsn7] at hsn
    obtain ⟨r10, hr10_pos, hr10⟩ := th10_real_pos ht
    obtain ⟨r4, hr4_pos, hr4⟩ := th4_real_pos ht (1 / 14)
    have h10_ne : th10 (I * (t : ℂ)) ≠ 0 := by
      rw [hr10]; exact Complex.ofReal_ne_zero.mpr hr10_pos.ne'
    have h4_ne : th4 (1 / 14 : ℂ) (I * (t : ℂ)) ≠ 0 := by
      have h14C : ((1 / 14 : ℝ) : ℂ) = (1 / 14 : ℂ) := by push_cast; rfl
      rw [← h14C, hr4]; exact Complex.ofReal_ne_zero.mpr hr4_pos.ne'
    simp only [H]
    have hcross : th00 (I * (t : ℂ)) * th1 (1 / 14 : ℂ) (I * (t : ℂ)) *
        MvPolynomial.eval (V (I * (t : ℂ))) Q =
        th10 (I * (t : ℂ)) * th4 (1 / 14 : ℂ) (I * (t : ℂ)) *
        MvPolynomial.eval (V (I * (t : ℂ))) P := by
      have hmul := congrArg
        (fun z => z * (th10 (I * (t : ℂ)) * th4 (1 / 14 : ℂ) (I * (t : ℂ)) *
          MvPolynomial.eval (V (I * (t : ℂ))) Q)) hsn
      field_simp [h10_ne, h4_ne, hQ] at hmul
      linear_combination hmul
    linear_combination -hcross
  -- Step 2: Analytic continuation of H = 0 to all of U
  have hV_diff : ∀ i : Fin r ⊕ Fin r, DifferentiableOn ℂ (fun τ => V τ i) U := by
    intro i
    cases i with
    | inl j => exact differentiableOn_th00_mul (hm_pos j)
    | inr j => exact differentiableOn_th01_mul (hm_pos j)
  have hH_diff : DifferentiableOn ℂ H U :=
    ((differentiableOn_th10.mul (differentiableOn_th4_const (1 / 14))).mul
      (differentiableOn_mvPolynomial_eval P hV_diff)).sub
    ((differentiableOn_th00.mul (differentiableOn_th1_const (1 / 14))).mul
      (differentiableOn_mvPolynomial_eval Q hV_diff))
  have hH_an : AnalyticOnNhd ℂ H U := hH_diff.analyticOnNhd isOpen_U
  have hI_mem : (I : ℂ) ∈ U := by simp [U]
  have hH_zero : ∀ τ ∈ U, H τ = 0 := by
    have hfreq : ∃ᶠ z in 𝓝[≠] (I : ℂ), H z = 0 := by
      let u : ℕ → ℂ := fun n => I * ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
      have hu_lim : Tendsto u atTop (𝓝 (I : ℂ)) := by
        have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hr : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
          simpa using tendsto_const_nhds.add hinv
        have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
        simpa [u, Function.comp_def] using (tendsto_const_nhds (x := (I : ℂ))).mul hc
      have hu_ne : ∀ n : ℕ, u n ≠ I := by
        intro n h0
        have him := congrArg Complex.im h0
        simp only [u, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, one_mul] at him
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      have hu_within : Tendsto u atTop (𝓝[≠] (I : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim (Eventually.of_forall hu_ne)
      have hu_zero : ∀ n : ℕ, H (u n) = 0 := fun n =>
        (h_imag (1 + 1 / ((n : ℝ) + 1)) (by positivity)).2
      exact hu_within.frequently (Eventually.of_forall hu_zero).frequently
    have heq := hH_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_U hI_mem hfreq
    intro τ hτ
    exact heq hτ
  -- Step 3: Scaling trick via matrices [[1, 0], [56 * M * n, 1]] (n >= 1)
  let M : ℕ := 14 * ∏ j : Fin r, m j
  have hM_pos : 0 < M := mul_pos (by norm_num) (Finset.prod_pos fun j _ => hm_pos j)
  have hm_dvd_M : ∀ j : Fin r, m j ∣ M := fun j =>
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem m (Finset.mem_univ j)) 14
  have h_scale : ∀ τ ∈ U, ∀ lam : ℂ,
      th10 τ * th4 (1 / 14 : ℂ) τ * MvPolynomial.eval (fun i => lam * V τ i) P -
        th00 τ * th1 (1 / 14 : ℂ) τ * MvPolynomial.eval (fun i => lam * V τ i) Q = 0 := by
    intro τ hτ
    let F : Polynomial ℂ :=
      Polynomial.C (th10 τ * th4 (1 / 14 : ℂ) τ) * scalePoly P (V τ) -
        Polynomial.C (th00 τ * th1 (1 / 14 : ℂ) τ) * scalePoly Q (V τ)
    have hF_eval : ∀ lam : ℂ, F.eval lam =
        th10 τ * th4 (1 / 14 : ℂ) τ * MvPolynomial.eval (fun i => lam * V τ i) P -
          th00 τ * th1 (1 / 14 : ℂ) τ * MvPolynomial.eval (fun i => lam * V τ i) Q := by
      intro lam
      simp [F, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_scalePoly]
    have hF0 : F = 0 := by
      refine poly_eq_zero_of_unbounded_roots fun R => ?_
      have hden_pos : (0 : ℝ) < (56 * M : ℝ) * τ.im := mul_pos (by positivity) hτ
      obtain ⟨n0, hn0⟩ := exists_nat_gt ((max R 0 + 1) ^ 2 / ((56 * M : ℝ) * τ.im))
      let n : ℕ := n0 + 1
      have hn_pos : 0 < n := Nat.succ_pos n0
      let Cn : ℕ := 56 * M * n
      have hCn_pos : 0 < Cn := by positivity
      have hCn_even : Even Cn := ⟨28 * M * n, by simp only [Cn]; ring⟩
      have hCn98 : 98 ∣ Cn := by
        refine ⟨8 * (∏ j : Fin r, m j) * n, ?_⟩
        simp only [Cn, M]; ring
      let wn : ℂ := (Cn : ℂ) * τ + 1
      let τn : ℂ := τ / wn
      let lam : ℂ := cexp (π * I / 4) * (-I * wn) ^ (1 / 2 : ℂ)
      have hdetn : (1 : ℤ) * 1 - (0 : ℤ) * (Cn : ℤ) = 1 := by norm_num
      have hτn_U : τn ∈ U := by
        have h := sl2_im_pos hdetn hτ
        simpa [U, τn, wn] using h
      have hwn_im : wn.im = (Cn : ℝ) * τ.im := by simp [wn, Complex.mul_im]
      have hwn_im_pos : 0 < wn.im := by rw [hwn_im]; exact mul_pos (Nat.cast_pos.mpr hCn_pos) hτ
      have hwn_ne : wn ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at hwn_im_pos; linarith
      have hnegIwn_ne : -I * wn ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hwn_ne
      have hnorm_lam : ‖lam‖ = Real.sqrt ‖wn‖ := by
        simp only [lam, norm_mul, norm_cpow_half hnegIwn_ne]
        have hexp_norm : ‖cexp (π * I / 4)‖ = 1 := by
          rw [Complex.norm_exp]
          have : (π * I / 4).re = 0 := by simp [Complex.div_ofNat_re]
          rw [this, Real.exp_zero]
        rw [hexp_norm, one_mul, norm_neg, Complex.norm_I, one_mul]
      have hR_lt : R < ‖lam‖ := by
        have h1 : (max R 0 + 1) ^ 2 < (Cn : ℝ) * τ.im := by
          have hn_gt : (max R 0 + 1) ^ 2 / ((56 * M : ℝ) * τ.im) < (n : ℝ) := by
            have : (n0 : ℝ) < (n : ℝ) := by simp only [n]; push_cast; linarith
            linarith
          have hmul := (div_lt_iff₀ hden_pos).mp hn_gt
          have hCnR : (Cn : ℝ) * τ.im = (n : ℝ) * ((56 * M : ℝ) * τ.im) := by
            simp only [Cn]; push_cast; ring
          linarith
        have h2 : (Cn : ℝ) * τ.im ≤ ‖wn‖ := by
          have := Complex.abs_im_le_norm wn
          rw [hwn_im, abs_of_pos (mul_pos (Nat.cast_pos.mpr hCn_pos) hτ)] at this
          exact this
        have h3 : R < max R 0 + 1 := lt_of_le_of_lt (le_max_left R 0) (by linarith)
        have h4 : max R 0 + 1 = Real.sqrt ((max R 0 + 1) ^ 2) :=
          (Real.sqrt_sq (by linarith [le_max_right R 0])).symm
        have h5 : Real.sqrt ((max R 0 + 1) ^ 2) < Real.sqrt ‖wn‖ :=
          Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_lt_of_le h1 h2)
        rw [hnorm_lam]; linarith
      have hlam_ne : lam ≠ 0 := by
        intro h0
        have : ‖lam‖ = 0 := by rw [h0, norm_zero]
        have h0_lt : 0 < ‖lam‖ := by
          rw [hnorm_lam]
          exact Real.sqrt_pos.mpr (norm_pos_iff.mpr hwn_ne)
        linarith
      -- Transformation of every factor under γ_n
      have h00_n : th00 τn = lam * th00 τ := by
        have h := th00_sl2_transform hCn_pos hdetn hCn_even ⟨0, rfl⟩ hτ
        rw [quadGauss_one_div_sqrt hCn_pos hCn_even] at h
        simpa [τn, wn, lam] using h
      have h10_n : th10 τn = lam * th10 τ := by
        have h := th10_sl2_transform hCn_pos hdetn hCn_even (dvd_zero 8) hτ
        rw [quadGauss_one_div_sqrt hCn_pos hCn_even] at h
        simpa [τn, wn, lam] using h
      have h4_n : th4 (1 / 14 : ℂ) τn = lam * th4 (1 / 14 : ℂ) τ := by
        have h := th4_seven_sl2_D1 hCn_pos hdetn hCn98 ⟨0, rfl⟩ hτ
        rw [quadGauss_one_div_sqrt hCn_pos hCn_even] at h
        simpa [τn, wn, lam] using h
      have h1_n : th1 (1 / 14 : ℂ) τn = lam * th1 (1 / 14 : ℂ) τ := by
        have h := th1_seven_sl2_D1 hCn_pos hdetn hCn98 (dvd_zero 8) hτ
        rw [quadGauss_one_div_sqrt hCn_pos hCn_even] at h
        simpa [τn, wn, lam] using h
      have hV_n : V τn = fun i => lam * V τ i := by
        ext i
        cases i with
        | inl j =>
          simp only [V, Sum.elim_inl]
          obtain ⟨qM, hqM⟩ := hm_dvd_M j
          let cnj : ℕ := 56 * qM * n
          have hqM_pos : 0 < qM :=
            Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hqM; exact hM_pos.ne' hqM
          have hcnj_pos : 0 < cnj := by positivity
          have hcnj_even : Even cnj := ⟨28 * qM * n, by simp only [cnj]; ring⟩
          have hdet_j : (1 : ℤ) * 1 - (0 : ℤ) * (cnj : ℤ) = 1 := by norm_num
          have hmτ_im : 0 < ((m j : ℂ) * τ).im := by
            have : ((m j : ℂ) * τ).im = (m j : ℝ) * τ.im := by simp [Complex.mul_im]
            rw [this]; exact mul_pos (Nat.cast_pos.mpr (hm_pos j)) hτ
          have hcnj_mul : (cnj : ℂ) * ((m j : ℂ) * τ) + 1 = wn := by
            have hnat : cnj * m j = Cn := by
              simp only [cnj, Cn]; rw [hqM]; ring
            have hC : (cnj : ℂ) * (m j : ℂ) = (Cn : ℂ) := by exact_mod_cast hnat
            simp only [wn]; linear_combination τ * hC
          have harg_eq : ((m j : ℂ) * τ) / ((cnj : ℂ) * ((m j : ℂ) * τ) + 1) = (m j : ℂ) * τn := by
            rw [hcnj_mul]; simp only [τn]; ring
          have h := th00_sl2_transform hcnj_pos hdet_j hcnj_even ⟨0, rfl⟩ hmτ_im
          rw [quadGauss_one_div_sqrt hcnj_pos hcnj_even] at h
          dsimp only at h
          simp only [Int.cast_one, one_mul, Int.cast_zero, add_zero] at h
          rw [harg_eq, hcnj_mul] at h
          exact h
        | inr j =>
          simp only [V, Sum.elim_inr]
          obtain ⟨qM, hqM⟩ := hm_dvd_M j
          let cnj : ℕ := 56 * qM * n
          have hqM_pos : 0 < qM :=
            Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hqM; exact hM_pos.ne' hqM
          have hcnj_pos : 0 < cnj := by positivity
          have hcnj8 : 8 ∣ cnj := ⟨7 * qM * n, by simp only [cnj]; ring⟩
          have hcnj_even : Even cnj := ⟨28 * qM * n, by simp only [cnj]; ring⟩
          have hdet_j : (1 : ℤ) * 1 - (0 : ℤ) * (cnj : ℤ) = 1 := by norm_num
          have hmτ_im : 0 < ((m j : ℂ) * τ).im := by
            have : ((m j : ℂ) * τ).im = (m j : ℝ) * τ.im := by simp [Complex.mul_im]
            rw [this]; exact mul_pos (Nat.cast_pos.mpr (hm_pos j)) hτ
          have hcnj_mul : (cnj : ℂ) * ((m j : ℂ) * τ) + 1 = wn := by
            have hnat : cnj * m j = Cn := by
              simp only [cnj, Cn]; rw [hqM]; ring
            have hC : (cnj : ℂ) * (m j : ℂ) = (Cn : ℂ) := by exact_mod_cast hnat
            simp only [wn]; linear_combination τ * hC
          have harg_eq : ((m j : ℂ) * τ) / ((cnj : ℂ) * ((m j : ℂ) * τ) + 1) = (m j : ℂ) * τn := by
            rw [hcnj_mul]; simp only [τn]; ring
          have h := th01_sl2_transform hcnj_pos hdet_j hcnj8 ⟨0, rfl⟩ odd_one hmτ_im
          rw [quadGauss_one_div_sqrt hcnj_pos hcnj_even] at h
          dsimp only at h
          simp only [Int.cast_one, one_mul, Int.cast_zero, add_zero] at h
          rw [harg_eq, hcnj_mul] at h
          exact h
      refine ⟨lam, hR_lt, ?_⟩
      have hH_n := hH_zero τn hτn_U
      simp only [H, h00_n, h10_n, h4_n, h1_n, hV_n] at hH_n
      have hfac : lam ^ 2 * F.eval lam = 0 := by
        rw [hF_eval lam]
        linear_combination hH_n
      exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hlam_ne)
    intro lam
    rw [← hF_eval lam, hF0, Polynomial.eval_zero]
  -- Step 4: Apply the killer matrix γ = [[A, B], [C, D]]
  obtain ⟨A, B, C, D, hC_pos, hC98, hB8, hdet, hD_odd, hD56, h_div⟩ :=
    exists_killer_matrix m hm_pos
  have hC_even : Even C := by
    obtain ⟨k, rfl⟩ := hC98
    exact ⟨49 * k, by ring⟩
  have hB_even : Even B := by
    obtain ⟨k, rfl⟩ := hB8
    exact ⟨4 * k, by ring⟩
  let γ : ℂ → ℂ := fun τ => ((A : ℂ) * τ + (B : ℂ)) / ((C : ℂ) * τ + (D : ℂ))
  have hγ_U : ∀ τ ∈ U, γ τ ∈ U := fun τ hτ => sl2_im_pos hdet hτ
  -- Preimage τ₀ ∈ U with γ τ₀ = I
  let w₀ : ℂ := -(C : ℂ) * I + (A : ℂ)
  have hw₀_im : w₀.im = -(C : ℝ) := by simp [w₀, Complex.mul_im]
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    rw [hw₀_im, Complex.zero_im] at this
    have : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC_pos
    linarith
  let τ₀ : ℂ := ((D : ℂ) * I - (B : ℂ)) / w₀
  have hτ₀_U : τ₀ ∈ U := by
    change 0 < τ₀.im
    have hdetR : (A : ℝ) * (D : ℝ) - (B : ℝ) * (C : ℝ) = 1 := by exact_mod_cast hdet
    have him : τ₀.im = ((A : ℝ) * (D : ℝ) - (B : ℝ) * (C : ℝ)) / ‖w₀‖ ^ 2 := by
      simp only [τ₀, w₀, div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im,
        Complex.normSq_eq_norm_sq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.intCast_re, Complex.intCast_im, Complex.natCast_re, Complex.natCast_im]
      ring
    rw [him, hdetR]
    exact div_pos one_pos (sq_pos_of_pos (norm_pos_iff.mpr hw₀_ne))
  have hγ_τ₀ : γ τ₀ = I := by
    have hdetC : (A : ℂ) * (D : ℂ) - (B : ℂ) * (C : ℂ) = 1 := by exact_mod_cast hdet
    have hden : (C : ℂ) * τ₀ + (D : ℂ) = 1 / w₀ := by
      simp only [τ₀]
      field_simp [hw₀_ne]
      simp only [w₀]
      linear_combination hdetC
    have hnum : (A : ℂ) * τ₀ + (B : ℂ) = I / w₀ := by
      simp only [τ₀]
      field_simp [hw₀_ne]
      simp only [w₀]
      linear_combination I * hdetC
    simp only [γ, hnum, hden]
    field_simp [hw₀_ne]
  -- Nonvanishing of quadGauss A C (from th00(I) ≠ 0 and th00_sl2_transform at τ₀)
  have hgauss_ne : quadGauss A C ≠ 0 := by
    intro h0
    have h := th00_sl2_transform hC_pos hdet hC_even hB_even hτ₀_U
    dsimp only at h
    change th00 (γ τ₀) = _ at h
    rw [hγ_τ₀, h0, zero_div, zero_mul, zero_mul] at h
    obtain ⟨r00, hr00_pos, hr00⟩ := th00_real_pos one_pos
    have hI1 : I * ((1 : ℝ) : ℂ) = I := by simp
    rw [hI1] at hr00
    rw [hr00] at h
    exact Complex.ofReal_ne_zero.mpr hr00_pos.ne' h
  -- Product identity A_fn τ * B_fn τ = 0 for all τ ∈ U
  let A_fn : ℂ → ℂ := fun τ =>
    th00 τ * (th1 (3 / 14 : ℂ) τ * th4 (1 / 14 : ℂ) τ +
      th1 (1 / 14 : ℂ) τ * th4 (3 / 14 : ℂ) τ)
  let B_fn : ℂ → ℂ := fun τ => MvPolynomial.eval (V (γ τ)) Q
  have hAB_zero : ∀ τ ∈ U, A_fn τ * B_fn τ = 0 := by
    intro τ hτ
    let w : ℂ := (C : ℂ) * τ + (D : ℂ)
    let lam : ℂ := (quadGauss A C / (Real.sqrt (C : ℝ) : ℂ)) * (-I * w) ^ (1 / 2 : ℂ)
    have hw_im : w.im = (C : ℝ) * τ.im := by simp [w, Complex.mul_im]
    have hw_ne : w ≠ 0 := fun h0 => by
      have : (0 : ℝ) < (C : ℝ) * τ.im := mul_pos (Nat.cast_pos.mpr hC_pos) hτ
      have := congrArg Complex.im h0
      rw [hw_im, Complex.zero_im] at this
      linarith
    have hnegIw_ne : -I * w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hw_ne
    have hcpow_ne : (-I * w) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hnegIw_ne
    have hsqrtC_ne : (Real.sqrt (C : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hC_pos)).ne'
    have hlam_ne : lam ≠ 0 := mul_ne_zero (div_ne_zero hgauss_ne hsqrtC_ne) hcpow_ne
    have h00_γ : th00 (γ τ) = lam * th00 τ := th00_sl2_transform hC_pos hdet hC_even hB_even hτ
    have h10_γ : th10 (γ τ) = lam * th10 τ := th10_sl2_transform hC_pos hdet hC_even hB8 hτ
    have h4_γ : th4 (1 / 14 : ℂ) (γ τ) = lam * th4 (3 / 14 : ℂ) τ :=
      th4_seven_sl2_D25 hC_pos hdet hC98 hB_even hD56 hτ
    have h1_γ : th1 (1 / 14 : ℂ) (γ τ) = -(lam * th1 (3 / 14 : ℂ) τ) :=
      th1_seven_sl2_D25 hC_pos hdet hC98 hB8 hD56 hτ
    have hV_γ : V (γ τ) = fun i => lam * V τ i := by
      ext i
      cases i with
      | inl j =>
        simp only [V, Sum.elim_inl]
        obtain ⟨hmC, hcj_pos, hcj8, hgauss_eq⟩ := h_div j
        set cj : ℕ := C / m j
        have hcj_even : Even cj := by obtain ⟨k, hk⟩ := hcj8; exact ⟨4 * k, by omega⟩
        have hmcj : cj * m j = C := Nat.div_mul_cancel hmC
        have hdet_j : A * (D : ℤ) - ((m j : ℤ) * B) * (cj : ℤ) = 1 := by
          have hmcjZ : (cj : ℤ) * (m j : ℤ) = (C : ℤ) := by exact_mod_cast hmcj
          linear_combination hdet - B * hmcjZ
        have hBj_even : Even ((m j : ℤ) * B) := hB_even.mul_left _
        have hmτ_im : 0 < ((m j : ℂ) * τ).im := by
          have : ((m j : ℂ) * τ).im = (m j : ℝ) * τ.im := by simp [Complex.mul_im]
          rw [this]; exact mul_pos (Nat.cast_pos.mpr (hm_pos j)) hτ
        have hwj_eq : (cj : ℂ) * ((m j : ℂ) * τ) + (D : ℂ) = w := by
          have hCeq : (cj : ℂ) * (m j : ℂ) = (C : ℂ) := by exact_mod_cast hmcj
          simp only [w]; linear_combination τ * hCeq
        have harg_eq : ((A : ℂ) * ((m j : ℂ) * τ) + (((m j : ℤ) * B : ℤ) : ℂ)) /
            ((cj : ℂ) * ((m j : ℂ) * τ) + (D : ℂ)) = (m j : ℂ) * γ τ := by
          rw [hwj_eq]; simp only [γ, w]; push_cast; ring
        have h := th00_sl2_transform hcj_pos hdet_j hcj_even hBj_even hmτ_im
        dsimp only at h
        simp only [Int.cast_natCast] at h
        rw [harg_eq, hwj_eq, hgauss_eq] at h
        exact h
      | inr j =>
        simp only [V, Sum.elim_inr]
        obtain ⟨hmC, hcj_pos, hcj8, hgauss_eq⟩ := h_div j
        set cj : ℕ := C / m j
        have hmcj : cj * m j = C := Nat.div_mul_cancel hmC
        have hdet_j : A * (D : ℤ) - ((m j : ℤ) * B) * (cj : ℤ) = 1 := by
          have hmcjZ : (cj : ℤ) * (m j : ℤ) = (C : ℤ) := by exact_mod_cast hmcj
          linear_combination hdet - B * hmcjZ
        have hBj_even : Even ((m j : ℤ) * B) := hB_even.mul_left _
        have hmτ_im : 0 < ((m j : ℂ) * τ).im := by
          have : ((m j : ℂ) * τ).im = (m j : ℝ) * τ.im := by simp [Complex.mul_im]
          rw [this]; exact mul_pos (Nat.cast_pos.mpr (hm_pos j)) hτ
        have hwj_eq : (cj : ℂ) * ((m j : ℂ) * τ) + (D : ℂ) = w := by
          have hCeq : (cj : ℂ) * (m j : ℂ) = (C : ℂ) := by exact_mod_cast hmcj
          simp only [w]; linear_combination τ * hCeq
        have harg_eq : ((A : ℂ) * ((m j : ℂ) * τ) + (((m j : ℤ) * B : ℤ) : ℂ)) /
            ((cj : ℂ) * ((m j : ℂ) * τ) + (D : ℂ)) = (m j : ℂ) * γ τ := by
          rw [hwj_eq]; simp only [γ, w]; push_cast; ring
        have h := th01_sl2_transform hcj_pos hdet_j hcj8 hBj_even hD_odd hmτ_im
        dsimp only at h
        simp only [Int.cast_natCast] at h
        rw [harg_eq, hwj_eq, hgauss_eq] at h
        exact h
    have hH_γ := hH_zero (γ τ) (hγ_U τ hτ)
    simp only [H, h00_γ, h10_γ, h4_γ, h1_γ, hV_γ] at hH_γ
    have heq1 : th10 τ * th4 (3 / 14 : ℂ) τ * MvPolynomial.eval (fun i => lam * V τ i) P +
        th00 τ * th1 (3 / 14 : ℂ) τ * MvPolynomial.eval (fun i => lam * V τ i) Q = 0 := by
      have hfac : lam ^ 2 *
          (th10 τ * th4 (3 / 14 : ℂ) τ * MvPolynomial.eval (fun i => lam * V τ i) P +
            th00 τ * th1 (3 / 14 : ℂ) τ * MvPolynomial.eval (fun i => lam * V τ i) Q) = 0 := by
        linear_combination hH_γ
      exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hlam_ne)
    have heq2 := h_scale τ hτ lam
    simp only [A_fn, B_fn, hV_γ]
    linear_combination th4 (1 / 14 : ℂ) τ * heq1 - th4 (3 / 14 : ℂ) τ * heq2
  -- Step 5: Analyticity + B_fn(τ₀) = Q(V(I)) ≠ 0 => A_fn(I) = 0, contradicting A_fn(I) > 0
  have hA_diff : DifferentiableOn ℂ A_fn U :=
    differentiableOn_th00.mul
      (((differentiableOn_th1_const (3 / 14)).mul (differentiableOn_th4_const (1 / 14))).add
        ((differentiableOn_th1_const (1 / 14)).mul (differentiableOn_th4_const (3 / 14))))
  have hA_an : AnalyticOnNhd ℂ A_fn U := hA_diff.analyticOnNhd isOpen_U
  have hB_diff : DifferentiableOn ℂ B_fn U := by
    have hVγ_diff : ∀ i : Fin r ⊕ Fin r, DifferentiableOn ℂ (fun τ => V (γ τ) i) U := fun i =>
      (hV_diff i).comp (differentiableOn_sl2_map hC_pos) (fun τ hτ => hγ_U τ hτ)
    exact differentiableOn_mvPolynomial_eval Q hVγ_diff
  have hB_an : AnalyticOnNhd ℂ B_fn U := hB_diff.analyticOnNhd isOpen_U
  have hB_τ₀_ne : B_fn τ₀ ≠ 0 := by
    simp only [B_fn, hγ_τ₀]
    have hI1 : I * ((1 : ℝ) : ℂ) = I := by simp
    have h := (h_imag 1 one_pos).1
    rwa [hI1] at h
  have hB_ev_ne : ∀ᶠ τ in 𝓝 τ₀, B_fn τ ≠ 0 :=
    (hB_an τ₀ hτ₀_U).continuousAt.eventually_ne hB_τ₀_ne
  have hA_ev_zero : A_fn =ᶠ[𝓝 τ₀] 0 := by
    filter_upwards [isOpen_U.mem_nhds hτ₀_U, hB_ev_ne] with τ hτ hBne
    exact (mul_eq_zero.mp (hAB_zero τ hτ)).resolve_right hBne
  have hA_I_zero : A_fn I = 0 :=
    hA_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_U hτ₀_U hA_ev_zero hI_mem
  -- Contradiction: A_fn(I) is strictly positive real
  obtain ⟨r00, hr00_pos, hr00⟩ := th00_real_pos one_pos
  obtain ⟨r1_1, hr1_1_pos, hr1_1⟩ := th1_real_pos one_pos (u := 1 / 14) (by norm_num) (by norm_num)
  obtain ⟨r1_3, hr1_3_pos, hr1_3⟩ := th1_real_pos one_pos (u := 3 / 14) (by norm_num) (by norm_num)
  obtain ⟨r4_1, hr4_1_pos, hr4_1⟩ := th4_real_pos one_pos (1 / 14)
  obtain ⟨r4_3, hr4_3_pos, hr4_3⟩ := th4_real_pos one_pos (3 / 14)
  have hI1 : I * ((1 : ℝ) : ℂ) = I := by simp
  have h14C : ((1 / 14 : ℝ) : ℂ) = (1 / 14 : ℂ) := by push_cast; rfl
  have h314C : ((3 / 14 : ℝ) : ℂ) = (3 / 14 : ℂ) := by push_cast; rfl
  rw [hI1] at hr00 hr1_1 hr1_3 hr4_1 hr4_3
  rw [h14C] at hr1_1 hr4_1
  rw [h314C] at hr1_3 hr4_3
  have hA_pos : A_fn I = ((r00 * (r1_3 * r4_1 + r1_1 * r4_3) : ℝ) : ℂ) := by
    simp only [A_fn, hr00, hr1_1, hr1_3, hr4_1, hr4_3]
    push_cast; rfl
  rw [hA_pos] at hA_I_zero
  have hpos : (0 : ℝ) < r00 * (r1_3 * r4_1 + r1_1 * r4_3) :=
    mul_pos hr00_pos (add_pos (mul_pos hr1_3_pos hr4_1_pos) (mul_pos hr1_1_pos hr4_3_pos))
  exact Complex.ofReal_ne_zero.mpr hpos.ne' hA_I_zero

end OMA.P_mo_459259

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459259.main) := by
  exact OMA.P_mo_459259.disproof_main
