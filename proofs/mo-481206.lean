import OMAStatements.S_mo_481206
import Mathlib

/-!
# Disproof of MathOverflow 481206

Source: https://mathoverflow.net/questions/481206
Credit: @chenyangsu, building on desk notes #848490 and #849076 by @davidNbreslauer.

We disprove `OMA.S_mo_481206.main`. Taking the smooth, bounded, Schwartz multiplier
`G(x) = exp(-x^2)` and the modulated Gaussian test functions
`f_R(x) = exp(i * R * x - x^2)` (with fixed `L^2` norm squared `sqrt(pi / 2) <= 2`),
integration by parts and dominated convergence convert `(K_R f_R)(z)` into a Gaussian
integral in frequency `k` centered at `k = R`. Shifting `k = R + u` and bounding the
Taylor remainder of `R * arctan((R + u) / R)` and `(1 + (1 + u / R)^2)^(-1/2)` gives

  `exp(-i * z * R * pi / 4) * (K_R f_R)(z) = sqrt(2) * pi * (exp(-z^2 / 2) - exp(-5 * z^2 / 4)) + O(1 / R)`

uniformly for `z ∈ [1, 3 / 2]`. On `[1, 3 / 2]` the main term is bounded below by `9 / 56`,
so for all large `R` every lattice point `m / R ∈ [1, 3 / 2]` satisfies
`‖(K_R f_R)(m / R)‖ >= 1 / 7`. Since there are at least `R / 8` such lattice points,
`h * ∑_m ‖(K_R f_R)(m * h)‖^2 >= 1 / 392`, contradicting `‖K_R‖ -> 0` as `R -> ∞`.
-/

namespace OMA.P_mo_481206

open MeasureTheory Filter Complex Set
open scoped Topology ContDiff

/-- The frequency-side kernel factor `exp(i z R arctan(k / R)) / sqrt(1 + k^2 / R^2)`. -/
noncomputable def phi (R z k : ℝ) : ℂ :=
  cexp (I * ((z * R * Real.arctan (k / R) : ℝ) : ℂ)) *
    ((1 / Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ)

/-- The `k`-derivative of `phi R z`. -/
noncomputable def phiDeriv (R z k : ℝ) : ℂ :=
  ((I * (z : ℂ) - ((k / R ^ 2 : ℝ) : ℂ)) / ((1 + k ^ 2 / R ^ 2 : ℝ) : ℂ)) * phi R z k

/-- Modulated Gaussian test function `g a R x = exp(i R x) * exp(-a x^2)`. -/
noncomputable def g (a R x : ℝ) : ℂ :=
  cexp (I * (R : ℂ) * (x : ℂ)) * cexp (-(a : ℂ) * (x : ℂ) ^ 2)

/-- Error constant for the `O(1 / R)` frequency-Taylor approximation of `U_R(a, z)`. -/
noncomputable def errConst (a : ℝ) : ℝ :=
  Real.sqrt (Real.pi / a) * ∫ u : ℝ, (|u| + 3 * u ^ 2) * Real.exp (-u ^ 2 / (4 * a))

private lemma kIntegrand_eq (R z x k : ℝ) :
    cexp (-I * ((x * k - z * R * Real.arctan (k / R) : ℝ) : ℂ)) *
        ((1 / Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ) =
      cexp (-I * ((x * k : ℝ) : ℂ)) * phi R z k := by
  unfold phi
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma norm_phi (R z k : ℝ) :
    ‖phi R z k‖ = 1 / Real.sqrt (1 + k ^ 2 / R ^ 2) := by
  unfold phi
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

private lemma norm_phi_le_one (R z k : ℝ) : ‖phi R z k‖ ≤ 1 := by
  rw [norm_phi]
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + k ^ 2 / R ^ 2) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [div_nonneg (sq_nonneg k) (sq_nonneg R)])
  exact div_le_one_of_le₀ h1 (by positivity)

private lemma norm_phi_le_div {R : ℝ} (hR : 0 < R) (z : ℝ) {k : ℝ} (hk : k ≠ 0) :
    ‖phi R z k‖ ≤ R / |k| := by
  rw [norm_phi]
  have hkpos : 0 < |k| := abs_pos.mpr hk
  have hsq : |k| / R ≤ Real.sqrt (1 + k ^ 2 / R ^ 2) := by
    rw [← Real.sqrt_sq (div_nonneg hkpos.le hR.le)]
    apply Real.sqrt_le_sqrt
    rw [div_pow, sq_abs]
    linarith
  have h1 : 1 / Real.sqrt (1 + k ^ 2 / R ^ 2) ≤ 1 / (|k| / R) :=
    one_div_le_one_div_of_le (div_pos hkpos hR) hsq
  simpa [one_div_div] using h1

private lemma hasDerivAt_phi {R : ℝ} (hR : 0 < R) (z k : ℝ) :
    HasDerivAt (phi R z) (phiDeriv R z k) k := by
  have hden_pos : 0 < 1 + k ^ 2 / R ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + k ^ 2 / R ^ 2) := Real.sqrt_pos.mpr hden_pos
  have h1 : HasDerivAt (fun t : ℝ => z * R * Real.arctan (t / R))
      (z / (1 + k ^ 2 / R ^ 2)) k := by
    have ha := (Real.hasDerivAt_arctan (k / R)).comp k ((hasDerivAt_id k).div_const R)
    refine (ha.const_mul (z * R)).congr_deriv ?_
    rw [div_pow]
    field_simp [hR.ne', hden_pos.ne']
  have h1c : HasDerivAt (fun t : ℝ => cexp (I * ((z * R * Real.arctan (t / R) : ℝ) : ℂ)))
      (cexp (I * ((z * R * Real.arctan (k / R) : ℝ) : ℂ)) *
        (I * ((z / (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ))) k := by
    have h1' : HasDerivAt (fun t : ℝ => I * ((z * R * Real.arctan (t / R) : ℝ) : ℂ))
        (I * ((z / (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ)) k :=
      h1.ofReal_comp.const_mul I
    exact h1'.cexp
  have h2 : HasDerivAt (fun t : ℝ => 1 / Real.sqrt (1 + t ^ 2 / R ^ 2))
      (-(k / R ^ 2) / ((1 + k ^ 2 / R ^ 2) * Real.sqrt (1 + k ^ 2 / R ^ 2))) k := by
    have hw : HasDerivAt (fun t : ℝ => 1 + t ^ 2 / R ^ 2) (2 * k / R ^ 2) k := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2 / R ^ 2) (2 * k / R ^ 2) k := by
        refine ((hasDerivAt_pow 2 k).div_const (R ^ 2)).congr_deriv ?_
        ring
      exact hp.const_add (1 : ℝ)
    have hs : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2 / R ^ 2))
        ((2 * k / R ^ 2) / (2 * Real.sqrt (1 + k ^ 2 / R ^ 2))) k := by
      refine ((Real.hasDerivAt_sqrt hden_pos.ne').comp k hw).congr_deriv ?_
      ring
    have hi : HasDerivAt (fun t : ℝ => (Real.sqrt (1 + t ^ 2 / R ^ 2))⁻¹)
        (-((2 * k / R ^ 2) / (2 * Real.sqrt (1 + k ^ 2 / R ^ 2))) /
          (Real.sqrt (1 + k ^ 2 / R ^ 2)) ^ 2) k :=
      hs.inv hsqrt_pos.ne'
    have hi' : HasDerivAt (fun t : ℝ => 1 / Real.sqrt (1 + t ^ 2 / R ^ 2))
        (-((2 * k / R ^ 2) / (2 * Real.sqrt (1 + k ^ 2 / R ^ 2))) /
          (Real.sqrt (1 + k ^ 2 / R ^ 2)) ^ 2) k := by
      simpa only [one_div] using hi
    refine hi'.congr_deriv ?_
    rw [Real.sq_sqrt hden_pos.le]
    field_simp [hR.ne', hden_pos.ne', hsqrt_pos.ne']
  have h2c : HasDerivAt (fun t : ℝ => ((1 / Real.sqrt (1 + t ^ 2 / R ^ 2) : ℝ) : ℂ))
      (((-(k / R ^ 2) / ((1 + k ^ 2 / R ^ 2) * Real.sqrt (1 + k ^ 2 / R ^ 2)) : ℝ) : ℂ)) k :=
    h2.ofReal_comp
  refine (h1c.mul h2c).congr_deriv ?_
  unfold phiDeriv phi
  have hden_c : ((1 + k ^ 2 / R ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hsqrt_c : ((Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  push_cast
  field_simp [hden_c, hsqrt_c]
  ring

private lemma continuous_phi {R : ℝ} (hR : 0 < R) (z : ℝ) : Continuous (phi R z) :=
  continuous_iff_continuousAt.mpr fun k => (hasDerivAt_phi hR z k).continuousAt

private lemma continuous_phiDeriv {R : ℝ} (hR : 0 < R) (z : ℝ) : Continuous (phiDeriv R z) := by
  unfold phiDeriv
  refine Continuous.mul ?_ (continuous_phi hR z)
  refine Continuous.div ?_ ?_ (fun k => Complex.ofReal_ne_zero.mpr (by positivity))
  · exact continuous_const.sub (Complex.continuous_ofReal.comp (continuous_id.div_const (R ^ 2)))
  · exact Complex.continuous_ofReal.comp
      (continuous_const.add ((continuous_id.pow 2).div_const (R ^ 2)))

private lemma norm_phiDeriv_le {R : ℝ} (hR : 0 < R) (z k : ℝ) :
    ‖phiDeriv R z k‖ ≤ (|z| + 1 / R) / (1 + k ^ 2 / R ^ 2) := by
  unfold phiDeriv
  have hden_pos : 0 < 1 + k ^ 2 / R ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + k ^ 2 / R ^ 2) := Real.sqrt_pos.mpr hden_pos
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (1 + k ^ 2 / R ^ 2) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [div_nonneg (sq_nonneg k) (sq_nonneg R)])
  have hk_le_sqrt : |k| / R ≤ Real.sqrt (1 + k ^ 2 / R ^ 2) := by
    rw [← Real.sqrt_sq (div_nonneg (abs_nonneg k) hR.le)]
    apply Real.sqrt_le_sqrt
    rw [div_pow, sq_abs]
    linarith
  rw [norm_mul, norm_div, norm_phi, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hden_pos]
  have hnum : ‖I * (z : ℂ) - ((k / R ^ 2 : ℝ) : ℂ)‖ ≤ |z| + |k| / R ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hR)]
  calc
    ‖I * (z : ℂ) - ((k / R ^ 2 : ℝ) : ℂ)‖ / (1 + k ^ 2 / R ^ 2) *
        (1 / Real.sqrt (1 + k ^ 2 / R ^ 2))
      ≤ (|z| + |k| / R ^ 2) / (1 + k ^ 2 / R ^ 2) * (1 / Real.sqrt (1 + k ^ 2 / R ^ 2)) := by
        gcongr
    _ = (|z| / Real.sqrt (1 + k ^ 2 / R ^ 2) + (|k| / R ^ 2) / Real.sqrt (1 + k ^ 2 / R ^ 2)) /
          (1 + k ^ 2 / R ^ 2) := by
        ring
    _ ≤ (|z| + 1 / R) / (1 + k ^ 2 / R ^ 2) := by
        apply div_le_div_of_nonneg_right _ hden_pos.le
        apply add_le_add
        · exact div_le_self (abs_nonneg z) hsqrt_ge1
        · rw [div_le_div_iff₀ hsqrt_pos hR]
          have hmul : |k| / R ^ 2 * R = |k| / R := by field_simp [hR.ne']
          rw [hmul, one_mul]
          exact hk_le_sqrt

private lemma norm_phiDeriv_le_div_sq {R : ℝ} (hR : 0 < R) (z : ℝ) {k : ℝ} (hk : k ≠ 0) :
    ‖phiDeriv R z k‖ ≤ (R ^ 2 * |z| + R) / k ^ 2 := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hden : k ^ 2 / R ^ 2 ≤ 1 + k ^ 2 / R ^ 2 := by linarith
  have h1 : 1 / (1 + k ^ 2 / R ^ 2) ≤ R ^ 2 / k ^ 2 := by
    have h := one_div_le_one_div_of_le (div_pos hk2 (sq_pos_of_pos hR)) hden
    simpa [one_div_div] using h
  refine (norm_phiDeriv_le hR z k).trans ?_
  calc
    (|z| + 1 / R) / (1 + k ^ 2 / R ^ 2)
      = (|z| + 1 / R) * (1 / (1 + k ^ 2 / R ^ 2)) := by ring
    _ ≤ (|z| + 1 / R) * (R ^ 2 / k ^ 2) := by
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (R ^ 2 * |z| + R) / k ^ 2 := by
        field_simp [hR.ne', hk]

private lemma integrable_phiDeriv {R : ℝ} (hR : 0 < R) (z : ℝ) :
    Integrable (phiDeriv R z) := by
  have hbase : Integrable (fun k : ℝ => (|z| + 1 / R) * (1 + (k / R) ^ 2)⁻¹) := by
    exact (integrable_inv_one_add_sq.comp_div hR.ne').const_mul (|z| + 1 / R)
  refine hbase.mono' (continuous_phiDeriv hR z).aestronglyMeasurable ?_
  filter_upwards with k
  refine (norm_phiDeriv_le hR z k).trans_eq ?_
  rw [div_pow, div_eq_mul_inv]

private lemma ibp_kIntegral_interval {R : ℝ} (hR : 0 < R) (z : ℝ) {x : ℝ} (hx : x ≠ 0)
    (a b : ℝ) :
    ∫ k in a..b, cexp (-I * ((x * k : ℝ) : ℂ)) * phi R z k =
      phi R z b * (cexp (-I * ((x * b : ℝ) : ℂ)) / (-I * (x : ℂ))) -
        phi R z a * (cexp (-I * ((x * a : ℝ) : ℂ)) / (-I * (x : ℂ))) -
        ∫ k in a..b, phiDeriv R z k * (cexp (-I * ((x * k : ℝ) : ℂ)) / (-I * (x : ℂ))) := by
  have hix : (-I * (x : ℂ)) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hx)
  have hv : ∀ k ∈ uIcc a b,
      HasDerivAt (fun t : ℝ => cexp (-I * ((x * t : ℝ) : ℂ)) / (-I * (x : ℂ)))
        (cexp (-I * ((x * k : ℝ) : ℂ))) k := by
    intro k _
    have hlin : HasDerivAt (fun t : ℝ => -I * ((x * t : ℝ) : ℂ)) (-I * (x : ℂ)) k := by
      have ht : HasDerivAt (fun t : ℝ => ((x * t : ℝ) : ℂ)) (x : ℂ) k := by
        simpa using ((hasDerivAt_id k).const_mul x).ofReal_comp
      exact ht.const_mul (-I)
    refine (hlin.cexp.div_const (-I * (x : ℂ))).congr_deriv ?_
    exact mul_div_cancel_right₀ _ hix
  have hmul :
      (∫ k in a..b, phi R z k * cexp (-I * ((x * k : ℝ) : ℂ))) =
        phi R z b * (cexp (-I * ((x * b : ℝ) : ℂ)) / (-I * (x : ℂ))) -
          phi R z a * (cexp (-I * ((x * a : ℝ) : ℂ)) / (-I * (x : ℂ))) -
          ∫ k in a..b, phiDeriv R z k * (cexp (-I * ((x * k : ℝ) : ℂ)) / (-I * (x : ℂ))) := by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun k _ => hasDerivAt_phi hR z k) hv
    · exact (continuous_phiDeriv hR z).intervalIntegrable a b
    · refine Continuous.intervalIntegrable ?_ a b
      exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  simpa [mul_comm] using hmul

private lemma tendsto_phi_atTop {R : ℝ} (hR : 0 < R) (z : ℝ) :
    Tendsto (phi R z) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdiv : Tendsto (fun k : ℝ => R / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ hdiv
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have h := norm_phi_le_div hR z hk.ne'
  rwa [abs_of_pos hk] at h

private lemma tendsto_phi_neg_atTop {R : ℝ} (hR : 0 < R) (z : ℝ) :
    Tendsto (fun L : ℝ => phi R z (-L)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdiv : Tendsto (fun L : ℝ => R / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ hdiv
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have h := norm_phi_le_div hR z (neg_ne_zero.mpr hL.ne')
  simpa [abs_neg, abs_of_pos hL] using h

private lemma tendsto_kIntegral_trunc {R : ℝ} (hR : 0 < R) (z : ℝ) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun L : ℝ => ∫ k in (-L)..L, cexp (-I * ((x * k : ℝ) : ℂ)) * phi R z k)
      atTop (𝓝 (OMA.S_mo_481206.kIntegral R z x)) := by
  set F : ℝ → ℂ := fun k =>
    phiDeriv R z k * (cexp (-I * ((x * k : ℝ) : ℂ)) / (-I * (x : ℂ)))
  have hF_int : Integrable F := by
    have hbd : Integrable (fun k : ℝ => (1 / |x|) * ‖phiDeriv R z k‖) :=
      (integrable_phiDeriv hR z).norm.const_mul (1 / |x|)
    refine hbd.mono' ?_ ?_
    · refine ((continuous_phiDeriv hR z).mul ?_).aestronglyMeasurable
      exact (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)))).div_const _
    · filter_upwards with k
      have hce : ‖cexp (-I * ((x * k : ℝ) : ℂ))‖ = 1 := by
        simpa [neg_mul, mul_neg] using Complex.norm_exp_I_mul_ofReal (-(x * k))
      simp only [F, norm_mul, norm_div, Complex.norm_I, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, one_mul, hce]
      rw [mul_comm]
  have hbd_top : Tendsto (fun L : ℝ =>
      phi R z L * (cexp (-I * ((x * L : ℝ) : ℂ)) / (-I * (x : ℂ)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun L : ℝ => ‖phi R z L‖ * (1 / |x|)) atTop (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_phi_atTop hR z)).mul_const (1 / |x|)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun L => ?_) h0
    have hce : ‖cexp (-I * ((x * L : ℝ) : ℂ))‖ = 1 := by
      simpa [neg_mul, mul_neg] using Complex.norm_exp_I_mul_ofReal (-(x * L))
    simp only [norm_mul, norm_div, Complex.norm_I, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, one_mul, hce]
    exact le_rfl
  have hbd_bot : Tendsto (fun L : ℝ =>
      phi R z (-L) * (cexp (-I * ((x * (-L) : ℝ) : ℂ)) / (-I * (x : ℂ)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun L : ℝ => ‖phi R z (-L)‖ * (1 / |x|)) atTop (𝓝 0) := by
      simpa using
        (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_phi_neg_atTop hR z)).mul_const (1 / |x|)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun L => ?_) h0
    have hce : ‖cexp (-I * ((x * (-L) : ℝ) : ℂ))‖ = 1 := by
      simpa [neg_mul, mul_neg] using Complex.norm_exp_I_mul_ofReal (-(x * (-L)))
    simp only [norm_mul, norm_div, Complex.norm_I, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, one_mul, hce]
    exact le_rfl
  have hint : Tendsto (fun L : ℝ => ∫ k in (-L)..L, F k) atTop (𝓝 (∫ k : ℝ, F k)) :=
    intervalIntegral_tendsto_integral hF_int tendsto_neg_atTop_atBot tendsto_id
  have hlim : Tendsto (fun L : ℝ => ∫ k in (-L)..L, cexp (-I * ((x * k : ℝ) : ℂ)) * phi R z k)
      atTop (𝓝 (0 - 0 - ∫ k : ℝ, F k)) := by
    have hsub := (hbd_top.sub hbd_bot).sub hint
    refine hsub.congr fun L => ?_
    exact (ibp_kIntegral_interval hR z hx (-L) L).symm
  have hlim_orig : Tendsto
      (fun L : ℝ => ∫ k in (-L)..L,
        cexp (-I * ((x * k - z * R * Real.arctan (k / R) : ℝ) : ℂ)) *
          ((1 / Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ))
      atTop (𝓝 (0 - 0 - ∫ k : ℝ, F k)) := by
    refine hlim.congr fun L => ?_
    congr 1; ext k; exact (kIntegrand_eq R z x k).symm
  have hval : OMA.S_mo_481206.kIntegral R z x = 0 - 0 - ∫ k : ℝ, F k :=
    hlim_orig.limUnder_eq
  rw [hval]
  exact hlim

private lemma integral_inv_sq_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ k in a..b, (1 / k ^ 2 : ℝ) ≤ 1 / a := by
  have hderiv : ∀ k ∈ uIcc a b, HasDerivAt (fun t : ℝ => -(1 / t)) (1 / k ^ 2) k := by
    intro k hk
    rw [uIcc_of_le hab] at hk
    have hkpos : 0 < k := lt_of_lt_of_le ha hk.1
    have h1 := ((hasDerivAt_id k).inv hkpos.ne').neg
    have h2 : (fun t : ℝ => -(1 / t)) = fun t : ℝ => -(id t)⁻¹ := by
      ext t; simp [one_div]
    rw [h2]
    refine h1.congr_deriv ?_
    simp [one_div, neg_div]
  have hint : IntervalIntegrable (fun k : ℝ => (1 / k ^ 2 : ℝ)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    intro k hk
    have hkpos : 0 < k := lt_of_lt_of_le ha hk.1
    exact (continuousAt_const.div (continuousAt_id.pow 2) (sq_pos_of_pos hkpos).ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hb : 0 < b := lt_of_lt_of_le ha hab
  linarith [one_div_pos.mpr hb]

private lemma integral_inv_sq_neg_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ k in (-b)..(-a), (1 / k ^ 2 : ℝ) ≤ 1 / a := by
  have hsub : ∫ k in (-b)..(-a), (1 / k ^ 2 : ℝ) = ∫ k in a..b, (1 / k ^ 2 : ℝ) := by
    have := intervalIntegral.integral_comp_neg (f := fun k : ℝ => (1 / k ^ 2 : ℝ)) (a := a) (b := b)
    simpa [neg_sq] using this.symm
  rw [hsub]
  exact integral_inv_sq_le ha hab

private lemma norm_kIntegral_tail_pos {R : ℝ} (hR : 0 < R) (z : ℝ) {x : ℝ} (hx : x ≠ 0)
    {M L : ℝ} (hM : 0 < M) (hML : M ≤ L) :
    ‖∫ k in M..L, cexp (-I * ((x * k : ℝ) : ℂ)) * phi R z k‖ ≤
      (2 * R + R ^ 2 * |z| + R) / (|x| * M) := by
  rw [ibp_kIntegral_interval hR z hx M L]
  have hL : 0 < L := lt_of_lt_of_le hM hML
  have hix : ‖(-I * (x : ℂ))‖ = |x| := by simp [Complex.norm_real]
  have hbd : ∀ k : ℝ, 0 < k → M ≤ k →
      ‖phi R z k * (cexp (-I * ((x * k : ℝ) : ℂ)) / (-I * (x : ℂ)))‖ ≤ R / (|x| * M) := by
    intro k hk hMk
    have hce : ‖cexp (-I * ((x * k : ℝ) : ℂ))‖ = 1 := by
      simpa [neg_mul, mul_neg] using Complex.norm_exp_I_mul_ofReal (-(x * k))
    rw [norm_mul, norm_div, hce, hix]
    calc
      ‖phi R z k‖ * (1 / |x|)
        ≤ (R / |k|) * (1 / |x|) := by
          gcongr
          exact norm_phi_le_div hR z hk.ne'
      _ = R / (|x| * k) := by rw [abs_of_pos hk]; ring
      _ ≤ R / (|x| * M) := by
          gcongr
  have hint_le :
      ‖∫ k in M..L, phiDeriv R z k * (cexp (-I * ((x * k : ℝ) : ℂ)) / (-I * (x : ℂ)))‖ ≤
        (R ^ 2 * |z| + R) / (|x| * M) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hML).trans ?_
    have hle : ∫ k in M..L,
        ‖phiDeriv R z k * (cexp (-I * ((x * k : ℝ) : ℂ)) / (-I * (x : ℂ)))‖ ≤
        ∫ k in M..L, ((R ^ 2 * |z| + R) / |x|) * (1 / k ^ 2) := by
      apply intervalIntegral.integral_mono_on hML
      · apply ContinuousOn.intervalIntegrable
        refine Continuous.continuousOn ?_
        refine ((continuous_phiDeriv hR z).mul ?_).norm
        exact (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id)))).div_const _
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hML]
        intro k hk
        have hkpos : 0 < k := lt_of_lt_of_le hM hk.1
        exact (continuousAt_const.mul
          (continuousAt_const.div (continuousAt_id.pow 2) (sq_pos_of_pos hkpos).ne')).continuousWithinAt
      · intro k hk
        have hkpos : 0 < k := lt_of_lt_of_le hM hk.1
        have hce : ‖cexp (-I * ((x * k : ℝ) : ℂ))‖ = 1 := by
          simpa [neg_mul, mul_neg] using Complex.norm_exp_I_mul_ofReal (-(x * k))
        rw [norm_mul, norm_div, hce, hix]
        calc
          ‖phiDeriv R z k‖ * (1 / |x|)
            ≤ ((R ^ 2 * |z| + R) / k ^ 2) * (1 / |x|) := by
              gcongr
              exact norm_phiDeriv_le_div_sq hR z hkpos.ne'
          _ = ((R ^ 2 * |z| + R) / |x|) * (1 / k ^ 2) := by ring
    refine hle.trans ?_
    rw [intervalIntegral.integral_const_mul]
    calc
      ((R ^ 2 * |z| + R) / |x|) * ∫ k in M..L, (1 / k ^ 2 : ℝ)
        ≤ ((R ^ 2 * |z| + R) / |x|) * (1 / M) := by
          gcongr
          exact integral_inv_sq_le hM hML
      _ = (R ^ 2 * |z| + R) / (|x| * M) := by ring
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) hint_le).trans ?_
  have h1 := hbd L hL hML
  have h2 := hbd M hM le_rfl
  linarith [show R / (|x| * M) + R / (|x| * M) + (R ^ 2 * |z| + R) / (|x| * M) =
    (2 * R + R ^ 2 * |z| + R) / (|x| * M) by ring]

private lemma norm_kIntegral_tail_neg {R : ℝ} (hR : 0 < R) (z : ℝ) {x : ℝ} (hx : x ≠ 0)
    {M L : ℝ} (hM : 0 < M) (hML : M ≤ L) :
    ‖∫ k in (-L)..(-M), cexp (-I * ((x * k : ℝ) : ℂ)) * phi R z k‖ ≤
      (2 * R + R ^ 2 * |z| + R) / (|x| * M) := by
  rw [ibp_kIntegral_interval hR z hx (-L) (-M)]
  have hL : 0 < L := lt_of_lt_of_le hM hML
  have hnegML : -L ≤ -M := neg_le_neg hML
  have hix : ‖(-I * (x : ℂ))‖ = |x| := by simp [Complex.norm_real]
  have hbd : ∀ k : ℝ, k < 0 → M ≤ -k →
      ‖phi R z k * (cexp (-I * ((x * k : ℝ) : ℂ)) / (-I * (x : ℂ)))‖ ≤ R / (|x| * M) := by
    intro k hk hMk
    have hce : ‖cexp (-I * ((x * k : ℝ) : ℂ))‖ = 1 := by
      simpa [neg_mul, mul_neg] using Complex.norm_exp_I_mul_ofReal (-(x * k))
    rw [norm_mul, norm_div, hce, hix]
    calc
      ‖phi R z k‖ * (1 / |x|)
        ≤ (R / |k|) * (1 / |x|) := by
          gcongr
          exact norm_phi_le_div hR z hk.ne
      _ = R / (|x| * (-k)) := by rw [abs_of_neg hk]; ring
      _ ≤ R / (|x| * M) := by
          gcongr
  have hint_le :
      ‖∫ k in (-L)..(-M), phiDeriv R z k * (cexp (-I * ((x * k : ℝ) : ℂ)) / (-I * (x : ℂ)))‖ ≤
        (R ^ 2 * |z| + R) / (|x| * M) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hnegML).trans ?_
    have hle : ∫ k in (-L)..(-M),
        ‖phiDeriv R z k * (cexp (-I * ((x * k : ℝ) : ℂ)) / (-I * (x : ℂ)))‖ ≤
        ∫ k in (-L)..(-M), ((R ^ 2 * |z| + R) / |x|) * (1 / k ^ 2) := by
      apply intervalIntegral.integral_mono_on hnegML
      · apply ContinuousOn.intervalIntegrable
        refine Continuous.continuousOn ?_
        refine ((continuous_phiDeriv hR z).mul ?_).norm
        exact (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id)))).div_const _
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hnegML]
        intro k hk
        have hkneg : k < 0 := lt_of_le_of_lt hk.2 (neg_lt_zero.mpr hM)
        exact (continuousAt_const.mul
          (continuousAt_const.div (continuousAt_id.pow 2) (sq_pos_of_ne_zero hkneg.ne).ne')).continuousWithinAt
      · intro k hk
        have hkneg : k < 0 := lt_of_le_of_lt hk.2 (neg_lt_zero.mpr hM)
        have hce : ‖cexp (-I * ((x * k : ℝ) : ℂ))‖ = 1 := by
          simpa [neg_mul, mul_neg] using Complex.norm_exp_I_mul_ofReal (-(x * k))
        rw [norm_mul, norm_div, hce, hix]
        calc
          ‖phiDeriv R z k‖ * (1 / |x|)
            ≤ ((R ^ 2 * |z| + R) / k ^ 2) * (1 / |x|) := by
              gcongr
              exact norm_phiDeriv_le_div_sq hR z hkneg.ne
          _ = ((R ^ 2 * |z| + R) / |x|) * (1 / k ^ 2) := by ring
    refine hle.trans ?_
    rw [intervalIntegral.integral_const_mul]
    calc
      ((R ^ 2 * |z| + R) / |x|) * ∫ k in (-L)..(-M), (1 / k ^ 2 : ℝ)
        ≤ ((R ^ 2 * |z| + R) / |x|) * (1 / M) := by
          gcongr
          exact integral_inv_sq_neg_le hM hML
      _ = (R ^ 2 * |z| + R) / (|x| * M) := by ring
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) hint_le).trans ?_
  have h1 := hbd (-M) (neg_lt_zero.mpr hM) (by simp)
  have h2 := hbd (-L) (neg_lt_zero.mpr hL) (by simpa using hML)
  linarith [show R / (|x| * M) + R / (|x| * M) + (R ^ 2 * |z| + R) / (|x| * M) =
    (2 * R + R ^ 2 * |z| + R) / (|x| * M) by ring]

private lemma norm_kIntegral_trunc_le {R : ℝ} (hR : 0 < R) (z : ℝ) {x : ℝ} (hx : x ≠ 0)
    {L : ℝ} (hL : 0 ≤ L) :
    ‖∫ k in (-L)..L, cexp (-I * ((x * k : ℝ) : ℂ)) * phi R z k‖ ≤
      (2 + 6 * R + 2 * R ^ 2 * |z|) * |x| ^ (-(1 / 2) : ℝ) := by
  have hxpos : 0 < |x| := abs_pos.mpr hx
  set M : ℝ := |x| ^ (-(1 / 2) : ℝ)
  have hMpos : 0 < M := Real.rpow_pos_of_pos hxpos _
  have hmid : ∀ A : ℝ, 0 ≤ A →
      ‖∫ k in (-A)..A, cexp (-I * ((x * k : ℝ) : ℂ)) * phi R z k‖ ≤ 2 * A := by
    intro A hA
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -A) (b := A)
      (f := fun k => cexp (-I * ((x * k : ℝ) : ℂ)) * phi R z k) (C := 1) (by
        intro k _
        have hce : ‖cexp (-I * ((x * k : ℝ) : ℂ))‖ = 1 := by
          simpa [neg_mul, mul_neg] using Complex.norm_exp_I_mul_ofReal (-(x * k))
        rw [norm_mul, hce, one_mul]
        exact norm_phi_le_one R z k)
    have hlen : |A - -A| = 2 * A := by
      rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by linarith)]
    rw [hlen, one_mul] at hle
    exact hle
  by_cases hLM : L ≤ M
  · refine (hmid L hL).trans ?_
    have hC : (2 : ℝ) ≤ 2 + 6 * R + 2 * R ^ 2 * |z| := by
      linarith [show (0 : ℝ) ≤ 6 * R + 2 * R ^ 2 * |z| by positivity]
    nlinarith
  · push Not at hLM
    have hML : M ≤ L := hLM.le
    have hcont : Continuous (fun k : ℝ => cexp (-I * ((x * k : ℝ) : ℂ)) * phi R z k) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)))).mul (continuous_phi hR z)
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-L) (-M))
      (hcont.intervalIntegrable (μ := volume) (-M) M)).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-L) M)
      (hcont.intervalIntegrable (μ := volume) M L)).symm
    rw [hsplit2, hsplit1]
    have h1 := norm_kIntegral_tail_neg hR z hx hMpos hML
    have h2 := hmid M hMpos.le
    have h3 := norm_kIntegral_tail_pos hR z hx hMpos hML
    have hinv : 1 / (|x| * M) = M := by
      change 1 / (|x| * |x| ^ (-(1 / 2) : ℝ)) = |x| ^ (-(1 / 2) : ℝ)
      have hmul : |x| * |x| ^ (-(1 / 2) : ℝ) = |x| ^ ((1 / 2) : ℝ) := by
        rw [show |x| * |x| ^ (-(1 / 2) : ℝ) = |x| ^ (1 : ℝ) * |x| ^ (-(1 / 2) : ℝ) by
          rw [Real.rpow_one], ← Real.rpow_add hxpos]
        norm_num
      rw [hmul, one_div, ← Real.rpow_neg hxpos.le]
    have h1' : ‖∫ k in (-L)..(-M), cexp (-I * ((x * k : ℝ) : ℂ)) * phi R z k‖ ≤
        (3 * R + R ^ 2 * |z|) * M := by
      refine h1.trans_eq ?_
      rw [div_eq_mul_one_div, hinv]; ring
    have h3' : ‖∫ k in M..L, cexp (-I * ((x * k : ℝ) : ℂ)) * phi R z k‖ ≤
        (3 * R + R ^ 2 * |z|) * M := by
      refine h3.trans_eq ?_
      rw [div_eq_mul_one_div, hinv]; ring
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) h3').trans ?_
    linarith

private lemma integrable_abs_rpow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) {s : ℝ} (hs : -1 < s) :
    Integrable (fun x : ℝ => |x| ^ s * Real.exp (-b * x ^ 2)) := by
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  have hpos : IntegrableOn (fun x : ℝ => |x| ^ s * Real.exp (-b * x ^ 2)) (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_sq hb hs).congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp only [abs_of_pos (mem_Ioi.mp hx)]
  refine ⟨?_, hpos⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simp only [Function.comp_def, abs_neg, neg_sq, neg_preimage, neg_Iio, neg_zero]
  exact hpos

private lemma norm_g (a R x : ℝ) : ‖g a R x‖ = Real.exp (-a * x ^ 2) := by
  unfold g
  rw [norm_mul]
  have h1 : ‖cexp (I * (R : ℂ) * (x : ℂ))‖ = 1 := by
    have : I * (R : ℂ) * (x : ℂ) = I * ((R * x : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_exp_I_mul_ofReal]
  have h2 : ‖cexp (-(a : ℂ) * (x : ℂ) ^ 2)‖ = Real.exp (-a * x ^ 2) := by
    simpa [Complex.ofReal_re] using norm_cexp_neg_mul_sq (a : ℂ) x
  rw [h1, h2, one_mul]

private lemma ofReal_cpow_half {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) ^ (1 / 2 : ℂ)) = ((Real.sqrt r : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hr]
  norm_num

private lemma fourier_g {a : ℝ} (ha : 0 < a) (R k : ℝ) :
    ∫ x : ℝ, cexp (-I * ((x * k : ℝ) : ℂ)) * g a R x =
      ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
        ((Real.exp (-(k - R) ^ 2 / (4 * a)) : ℝ) : ℂ) := by
  have heq : (fun x : ℝ => cexp (-I * ((x * k : ℝ) : ℂ)) * g a R x) =
      fun x : ℝ => cexp (I * ((R - k : ℝ) : ℂ) * (x : ℂ)) * cexp (-(a : ℂ) * (x : ℂ) ^ 2) := by
    ext x
    unfold g
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [heq, fourierIntegral_gaussian (by simpa using ha)]
  rw [← Complex.ofReal_div, ofReal_cpow_half (div_nonneg Real.pi_pos.le ha.le)]
  congr 1
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

private lemma fubini_trunc {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (z : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∫ x : ℝ, (∫ k in (-L)..L, cexp (-I * ((x * k : ℝ) : ℂ)) * phi R z k) * g a R x =
      ∫ k in (-L)..L,
        ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
          ((Real.exp (-(k - R) ^ 2 / (4 * a)) : ℝ) : ℂ) * phi R z k := by
  have hnegL : -L ≤ L := by linarith
  simp_rw [intervalIntegral.integral_of_le hnegL, ← integral_mul_const]
  have hint_prod : Integrable
      (Function.uncurry fun x k : ℝ => cexp (-I * ((x * k : ℝ) : ℂ)) * phi R z k * g a R x)
      (volume.prod (volume.restrict (Ioc (-L) L))) := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        cexp (-I * ((p.1 * p.2 : ℝ) : ℂ)) * phi R z p.2 * g a R p.1) := by
      refine ((Complex.continuous_exp.comp ?_).mul ((continuous_phi hR z).comp continuous_snd)).mul ?_
      · exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_fst.mul continuous_snd))
      · unfold g
        exact (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).mul
          (Complex.continuous_exp.comp
            (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_fst).pow 2)))
    have hmaj : Integrable (fun p : ℝ × ℝ => Real.exp (-a * p.1 ^ 2) * (1 : ℝ))
        (volume.prod (volume.restrict (Ioc (-L) L))) :=
      (integrable_exp_neg_mul_sq ha).mul_prod (integrableOn_const (by simp))
    refine hmaj.mono' hcont.aestronglyMeasurable ?_
    filter_upwards with ⟨x, k⟩
    simp only [Function.uncurry_apply_pair, norm_mul, norm_g, mul_one]
    have hce : ‖cexp (-I * ((x * k : ℝ) : ℂ))‖ = 1 := by
      simpa [neg_mul, mul_neg] using Complex.norm_exp_I_mul_ofReal (-(x * k))
    rw [hce, one_mul]
    calc
      ‖phi R z k‖ * Real.exp (-a * x ^ 2)
        ≤ 1 * Real.exp (-a * x ^ 2) := by
          gcongr
          exact norm_phi_le_one R z k
      _ = Real.exp (-a * x ^ 2) := one_mul _
  rw [integral_integral_swap hint_prod]
  refine setIntegral_congr_fun measurableSet_Ioc fun k _ => ?_
  have hpull : (fun x : ℝ => cexp (-I * ((x * k : ℝ) : ℂ)) * phi R z k * g a R x) =
      fun x : ℝ => (cexp (-I * ((x * k : ℝ) : ℂ)) * g a R x) * phi R z k := by
    ext x; ring
  rw [hpull, integral_mul_const, fourier_g ha R k]

private lemma integrable_and_integral_kIntegral_mul_g {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (z : ℝ) :
    Integrable (fun x : ℝ => OMA.S_mo_481206.kIntegral R z x * g a R x) ∧
      ∫ x : ℝ, OMA.S_mo_481206.kIntegral R z x * g a R x =
        ∫ k : ℝ, ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
          ((Real.exp (-(k - R) ^ 2 / (4 * a)) : ℝ) : ℂ) * phi R z k := by
  let F : ℕ → ℝ → ℂ := fun n x =>
    (∫ k in (-(n : ℝ))..(n : ℝ), cexp (-I * ((x * k : ℝ) : ℂ)) * phi R z k) * g a R x
  let C : ℝ := 2 + 6 * R + 2 * R ^ 2 * |z|
  let bound : ℝ → ℝ := fun x => C * (|x| ^ (-(1 / 2) : ℝ) * Real.exp (-a * x ^ 2))
  have hbound_int : Integrable bound :=
    (integrable_abs_rpow_mul_exp_neg_mul_sq ha (by norm_num)).const_mul C
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := by
    intro n
    have hcont_g : Continuous (g a R) := by
      unfold g
      exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2)))
    have hcont_int : Continuous (fun x : ℝ =>
        ∫ k in (-(n : ℝ))..(n : ℝ), cexp (-I * ((x * k : ℝ) : ℂ)) * phi R z k) := by
      have hneg : -(n : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      simp_rw [intervalIntegral.integral_of_le hneg]
      refine continuous_of_dominated
        (bound := fun _ : ℝ => (1 : ℝ)) ?_ ?_ (integrableOn_const (by simp)) ?_
      · intro x
        exact ((Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id)))).mul (continuous_phi hR z)).aestronglyMeasurable
      · intro x
        filter_upwards with k
        have hce : ‖cexp (-I * ((x * k : ℝ) : ℂ))‖ = 1 := by
          simpa [neg_mul, mul_neg] using Complex.norm_exp_I_mul_ofReal (-(x * k))
        rw [norm_mul, hce, one_mul]
        exact norm_phi_le_one R z k
      · filter_upwards with k
        exact (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_id.mul continuous_const)))).mul continuous_const
    exact (hcont_int.mul hcont_g).aestronglyMeasurable
  have hF_le : ∀ n : ℕ, ∀ᵐ x : ℝ, ‖F n x‖ ≤ bound x := by
    intro n
    have hae : ∀ᵐ x : ℝ, x ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hae] with x hx
    simp only [F, bound, norm_mul, norm_g]
    have h1 := norm_kIntegral_trunc_le hR z hx (Nat.cast_nonneg (α := ℝ) n)
    calc
      ‖∫ k in (-(n : ℝ))..(n : ℝ), cexp (-I * ((x * k : ℝ) : ℂ)) * phi R z k‖ *
          Real.exp (-a * x ^ 2)
        ≤ (C * |x| ^ (-(1 / 2) : ℝ)) * Real.exp (-a * x ^ 2) := by
          gcongr
      _ = C * (|x| ^ (-(1 / 2) : ℝ) * Real.exp (-a * x ^ 2)) := by ring
  have hF_lim : ∀ᵐ x : ℝ,
      Tendsto (fun n : ℕ => F n x) atTop (𝓝 (OMA.S_mo_481206.kIntegral R z x * g a R x)) := by
    have hae : ∀ᵐ x : ℝ, x ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hae] with x hx
    exact ((tendsto_kIntegral_trunc hR z hx).comp tendsto_natCast_atTop_atTop).mul_const (g a R x)
  have hint_lim : Integrable (fun x : ℝ => OMA.S_mo_481206.kIntegral R z x * g a R x) := by
    refine hbound_int.mono' (aestronglyMeasurable_of_tendsto_ae atTop hF_meas hF_lim) ?_
    have hnorm_lim : ∀ᵐ x : ℝ, ‖OMA.S_mo_481206.kIntegral R z x * g a R x‖ ≤ bound x := by
      have hall : ∀ᵐ x : ℝ, ∀ n : ℕ, ‖F n x‖ ≤ bound x := ae_all_iff.mpr hF_le
      filter_upwards [hall, hF_lim] with x hxle hxlim
      exact le_of_tendsto hxlim.norm (Eventually.of_forall hxle)
    filter_upwards [hnorm_lim] with x hx
    exact hx
  have hLHS : Tendsto (fun n : ℕ => ∫ x : ℝ, F n x) atTop
      (𝓝 (∫ x : ℝ, OMA.S_mo_481206.kIntegral R z x * g a R x)) :=
    tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_le hF_lim
  let H : ℝ → ℂ := fun k =>
    ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
      ((Real.exp (-(k - R) ^ 2 / (4 * a)) : ℝ) : ℂ) * phi R z k
  have hH_int : Integrable H := by
    have hexp_int : Integrable (fun k : ℝ => Real.sqrt (Real.pi / a) *
        Real.exp (-(1 / (4 * a)) * (k - R) ^ 2)) := by
      exact ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (4 * a))).comp_sub_right R).const_mul _
    refine hexp_int.mono' ?_ ?_
    · refine ((continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp
          (((continuous_id.sub continuous_const).pow 2).neg.div_const (4 * a))))).mul
        (continuous_phi hR z)).aestronglyMeasurable
    · filter_upwards with k
      simp only [H, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
      have hexp_eq : -(k - R) ^ 2 / (4 * a) = -(1 / (4 * a)) * (k - R) ^ 2 := by ring
      rw [hexp_eq]
      calc
        Real.sqrt (Real.pi / a) * Real.exp (-(1 / (4 * a)) * (k - R) ^ 2) * ‖phi R z k‖
          ≤ Real.sqrt (Real.pi / a) * Real.exp (-(1 / (4 * a)) * (k - R) ^ 2) * 1 := by
            gcongr
            exact norm_phi_le_one R z k
        _ = Real.sqrt (Real.pi / a) * Real.exp (-(1 / (4 * a)) * (k - R) ^ 2) := mul_one _
  have hRHS : Tendsto (fun n : ℕ => ∫ k in (-(n : ℝ))..(n : ℝ), H k) atTop (𝓝 (∫ k : ℝ, H k)) :=
    intervalIntegral_tendsto_integral hH_int
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have heq_n : ∀ n : ℕ, ∫ x : ℝ, F n x = ∫ k in (-(n : ℝ))..(n : ℝ), H k :=
    fun n => fubini_trunc ha hR z (Nat.cast_nonneg n)
  refine ⟨hint_lim, tendsto_nhds_unique hLHS (hRHS.congr fun n => (heq_n n).symm)⟩

private lemma arctan_one_add_sub_bound (t : ℝ) :
    |Real.arctan (1 + t) - Real.pi / 4 - t / 2| ≤ t ^ 2 := by
  let h : ℝ → ℝ := fun s => Real.arctan (1 + s) - Real.pi / 4 - s / 2
  have h0 : h 0 = 0 := by simp [h, Real.arctan_one]
  have hderiv : ∀ s : ℝ, HasDerivAt h (1 / (1 + (1 + s) ^ 2) - 1 / 2) s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ => Real.arctan (1 + r)) (1 / (1 + (1 + s) ^ 2)) s := by
      refine ((Real.hasDerivAt_arctan (1 + s)).comp s ((hasDerivAt_id s).const_add 1)).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun r : ℝ => r / 2) (1 / 2) s := by
      simpa using (hasDerivAt_id s).div_const (2 : ℝ)
    exact (h1.sub_const (Real.pi / 4)).sub h2
  have hderiv_bd : ∀ s : ℝ, |1 / (1 + (1 + s) ^ 2) - 1 / 2| ≤ |s| := by
    intro s
    have hpos : 0 < 1 + (1 + s) ^ 2 := by positivity
    have hrew : 1 / (1 + (1 + s) ^ 2) - 1 / 2 = -(s * (2 + s)) / (2 * (1 + (1 + s) ^ 2)) := by
      field_simp [hpos.ne']; ring
    rw [hrew, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * (1 + (1 + s) ^ 2))]
    rw [div_le_iff₀ (by positivity)]
    have hlin : |2 + s| ≤ 2 * (1 + (1 + s) ^ 2) := by
      rw [abs_le]; constructor <;> nlinarith
    have hmul := mul_le_mul_of_nonneg_left hlin (abs_nonneg s)
    linarith
  have hint : IntervalIntegrable (fun s : ℝ => 1 / (1 + (1 + s) ^ 2) - 1 / 2) volume 0 t := by
    apply Continuous.intervalIntegrable
    exact (continuous_const.div
      (continuous_const.add ((continuous_const.add continuous_id).pow 2))
      (fun s => (by positivity : (0 : ℝ) < 1 + (1 + s) ^ 2).ne')).sub continuous_const
  have hftc : h t - h 0 = ∫ s in (0 : ℝ)..t, (1 / (1 + (1 + s) ^ 2) - 1 / 2) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) hint).symm
  rw [h0, sub_zero] at hftc
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (f := fun s : ℝ => 1 / (1 + (1 + s) ^ 2) - 1 / 2) (C := |t|) (by
      intro s hs
      rw [Real.norm_eq_abs]
      refine (hderiv_bd s).trans ?_
      have hmem := uIoc_subset_uIcc hs
      rcases le_total 0 t with ht | ht
      · rw [uIcc_of_le ht] at hmem
        rw [abs_of_nonneg hmem.1, abs_of_nonneg ht]
        exact hmem.2
      · rw [uIcc_of_ge ht] at hmem
        rw [abs_of_nonpos hmem.2, abs_of_nonpos ht]
        linarith [hmem.1])
  rw [← hftc, Real.norm_eq_abs, sub_zero, ← sq, sq_abs] at hbound
  exact hbound

private lemma inv_sqrt_one_add_sq_sub_bound (t : ℝ) :
    |1 / Real.sqrt (1 + (1 + t) ^ 2) - 1 / Real.sqrt 2| ≤ |t| + t ^ 2 / 2 := by
  set s1 : ℝ := Real.sqrt (1 + (1 + t) ^ 2)
  set s2 : ℝ := Real.sqrt 2
  have hs1_ge1 : (1 : ℝ) ≤ s1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (1 + t)])
  have hs2_ge1 : (1 : ℝ) ≤ s2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs1_pos : 0 < s1 := by linarith
  have hs2_pos : 0 < s2 := by linarith
  have hdiff : 1 / s1 - 1 / s2 = (s2 ^ 2 - s1 ^ 2) / (s1 * s2 * (s1 + s2)) := by
    field_simp [hs1_pos.ne', hs2_pos.ne', (add_pos hs1_pos hs2_pos).ne']
    ring
  have hnum : s2 ^ 2 - s1 ^ 2 = -(2 * t + t ^ 2) := by
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    ring
  have hden_pos : 0 < s1 * s2 * (s1 + s2) := mul_pos (mul_pos hs1_pos hs2_pos) (add_pos hs1_pos hs2_pos)
  rw [hdiff, abs_div, hnum, abs_neg, abs_of_pos hden_pos]
  have hden : (2 : ℝ) ≤ s1 * s2 * (s1 + s2) := by nlinarith
  have hnum_le : |2 * t + t ^ 2| ≤ 2 * |t| + t ^ 2 := by
    refine (abs_add_le (2 * t) (t ^ 2)).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg t)]
  calc
    |2 * t + t ^ 2| / (s1 * s2 * (s1 + s2))
      ≤ (2 * |t| + t ^ 2) / 2 := by
        exact div_le_div₀ (by positivity) hnum_le (by norm_num) hden
    _ = |t| + t ^ 2 / 2 := by ring

private lemma integrand_diff_bound {R : ℝ} (hR : 1 ≤ R) {z : ℝ} (hz : |z| ≤ 2) (u : ℝ) :
    ‖cexp (-I * ((z * R * (Real.pi / 4) : ℝ) : ℂ)) * phi R z (R + u) -
        cexp (I * ((z * u / 2 : ℝ) : ℂ)) * ((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ≤
      (|u| + 3 * u ^ 2) / R := by
  have hRpos : 0 < R := by linarith
  set t : ℝ := u / R
  have hRu : (R + u) / R = 1 + t := by
    simp only [t]; field_simp [hRpos.ne']
  have hsq : 1 + (R + u) ^ 2 / R ^ 2 = 1 + (1 + t) ^ 2 := by
    rw [← div_pow, hRu]
  set θ1 : ℝ := z * R * (Real.arctan (1 + t) - Real.pi / 4)
  set θ2 : ℝ := z * u / 2
  set a1 : ℝ := 1 / Real.sqrt (1 + (1 + t) ^ 2)
  set a2 : ℝ := 1 / Real.sqrt 2
  have hLHS : cexp (-I * ((z * R * (Real.pi / 4) : ℝ) : ℂ)) * phi R z (R + u) =
      cexp (I * (θ1 : ℂ)) * (a1 : ℂ) := by
    unfold phi
    rw [← mul_assoc, ← Complex.exp_add, hRu, hsq]
    congr 2
    simp only [θ1]
    push_cast
    ring
  rw [hLHS]
  have hsplit : cexp (I * (θ1 : ℂ)) * (a1 : ℂ) - cexp (I * (θ2 : ℂ)) * (a2 : ℂ) =
      cexp (I * (θ1 : ℂ)) * ((a1 - a2 : ℝ) : ℂ) +
        (cexp (I * (θ1 : ℂ)) - cexp (I * (θ2 : ℂ))) * (a2 : ℂ) := by
    push_cast; ring
  rw [hsplit]
  have hterm1 : ‖cexp (I * (θ1 : ℂ)) * ((a1 - a2 : ℝ) : ℂ)‖ ≤ (|u| + u ^ 2) / R := by
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (inv_sqrt_one_add_sq_sub_bound t).trans ?_
    simp only [t, abs_div, abs_of_pos hRpos, div_pow]
    have hR2 : R ≤ R ^ 2 := by nlinarith
    have hnn : 0 ≤ u ^ 2 / R ^ 2 := by positivity
    have h1 : u ^ 2 / R ^ 2 / 2 ≤ u ^ 2 / R := by
      have : u ^ 2 / R ^ 2 ≤ u ^ 2 / R := div_le_div_of_nonneg_left (sq_nonneg u) hRpos hR2
      linarith
    linarith [show |u| / R + u ^ 2 / R = (|u| + u ^ 2) / R by ring]
  have hterm2 : ‖(cexp (I * (θ1 : ℂ)) - cexp (I * (θ2 : ℂ))) * (a2 : ℂ)‖ ≤
      2 * u ^ 2 / R := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have ha2_le : |a2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      exact div_le_one_of_le₀ hsq2 (by positivity)
    have hexp_diff : ‖cexp (I * (θ1 : ℂ)) - cexp (I * (θ2 : ℂ))‖ ≤ |θ1 - θ2| := by
      have hfac : cexp (I * (θ1 : ℂ)) - cexp (I * (θ2 : ℂ)) =
          cexp (I * (θ2 : ℂ)) * (cexp (I * ((θ1 - θ2 : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
      simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ1 - θ2)
    have hθ_eq : θ1 - θ2 = z * R * (Real.arctan (1 + t) - Real.pi / 4 - t / 2) := by
      simp only [θ1, θ2, t]
      field_simp [hRpos.ne']
    have hθ_le : |θ1 - θ2| ≤ 2 * u ^ 2 / R := by
      rw [hθ_eq, abs_mul, abs_mul, abs_of_pos hRpos]
      calc
        |z| * R * |Real.arctan (1 + t) - Real.pi / 4 - t / 2|
          ≤ 2 * R * t ^ 2 := by
            gcongr
            exact arctan_one_add_sub_bound t
        _ = 2 * u ^ 2 / R := by
            simp only [t]
            field_simp [hRpos.ne']
    calc
      ‖cexp (I * (θ1 : ℂ)) - cexp (I * (θ2 : ℂ))‖ * |a2|
        ≤ |θ1 - θ2| * 1 := by gcongr
      _ = |θ1 - θ2| := mul_one _
      _ ≤ 2 * u ^ 2 / R := hθ_le
  refine (norm_add_le _ _).trans ?_
  linarith [show (|u| + u ^ 2) / R + 2 * u ^ 2 / R = (|u| + 3 * u ^ 2) / R by ring]

private lemma integrable_err_integrand {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ => (|u| + 3 * u ^ 2) * Real.exp (-u ^ 2 / (4 * a))) := by
  have hb : (0 : ℝ) < 1 / (4 * a) := by positivity
  have h1 : Integrable (fun u : ℝ => |u| * Real.exp (-(1 / (4 * a)) * u ^ 2)) := by
    have h := (integrable_mul_exp_neg_mul_sq hb).norm
    refine h.congr (Eventually.of_forall fun u => ?_)
    simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h2 : Integrable (fun u : ℝ => 3 * (u ^ 2 * Real.exp (-(1 / (4 * a)) * u ^ 2))) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)).const_mul 3
    refine h.congr (Eventually.of_forall fun u => ?_)
    simp
  refine (h1.add h2).congr (Eventually.of_forall fun u => ?_)
  dsimp only [Pi.add_apply]
  have hexp : -(1 / (4 * a)) * u ^ 2 = -u ^ 2 / (4 * a) := by ring
  rw [hexp]; ring

private lemma limit_gaussian_eval {a : ℝ} (ha : 0 < a) (z : ℝ) :
    ∫ u : ℝ, ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
        ((Real.exp (-u ^ 2 / (4 * a)) : ℝ) : ℂ) *
        (cexp (I * ((z * u / 2 : ℝ) : ℂ)) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
      ((Real.sqrt 2 * Real.pi * Real.exp (-a * z ^ 2 / 4) : ℝ) : ℂ) := by
  have hrew : (fun u : ℝ => ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
      ((Real.exp (-u ^ 2 / (4 * a)) : ℝ) : ℂ) *
      (cexp (I * ((z * u / 2 : ℝ) : ℂ)) * ((1 / Real.sqrt 2 : ℝ) : ℂ))) =
    fun u : ℝ => (((Real.sqrt (Real.pi / a) * (1 / Real.sqrt 2) : ℝ) : ℂ)) *
      (cexp (I * ((z / 2 : ℝ) : ℂ) * (u : ℂ)) *
        cexp (-(((1 / (4 * a) : ℝ) : ℂ)) * (u : ℂ) ^ 2)) := by
    ext u
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    have h1 : (I * ((z * u / 2 : ℝ) : ℂ)) = I * ((z / 2 : ℝ) : ℂ) * (u : ℂ) := by
      push_cast; ring
    have h2 : ((-u ^ 2 / (4 * a) : ℝ) : ℂ) = -(((1 / (4 * a) : ℝ) : ℂ)) * (u : ℂ) ^ 2 := by
      push_cast; ring
    rw [h1, h2]
    ring
  rw [hrew, integral_const_mul,
    fourierIntegral_gaussian (by simpa using (by positivity : (0 : ℝ) < 1 / (4 * a)))]
  rw [← Complex.ofReal_div, ofReal_cpow_half (by positivity)]
  have hexp_eq : cexp (-((z / 2 : ℝ) : ℂ) ^ 2 / (4 * ((1 / (4 * a) : ℝ) : ℂ))) =
      ((Real.exp (-a * z ^ 2 / 4) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp [ha.ne']
    ring
  rw [hexp_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hpi4 : Real.pi / (1 / (4 * a)) = 4 * a * Real.pi := by field_simp [ha.ne']
  rw [hpi4]
  have hmul : Real.sqrt (Real.pi / a) * Real.sqrt (4 * a * Real.pi) = 2 * Real.pi := by
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : Real.pi / a * (4 * a * Real.pi) = (2 * Real.pi) ^ 2 := by
      field_simp [ha.ne']; ring
    rw [hprod, Real.sqrt_sq (by positivity)]
  have h2 : (2 : ℝ) * (1 / Real.sqrt 2) = Real.sqrt 2 := by
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
    linarith
  calc
    Real.sqrt (Real.pi / a) * (1 / Real.sqrt 2) *
        (Real.sqrt (4 * a * Real.pi) * Real.exp (-a * z ^ 2 / 4))
      = (Real.sqrt (Real.pi / a) * Real.sqrt (4 * a * Real.pi)) * (1 / Real.sqrt 2) *
          Real.exp (-a * z ^ 2 / 4) := by ring
    _ = (2 * Real.pi) * (1 / Real.sqrt 2) * Real.exp (-a * z ^ 2 / 4) := by rw [hmul]
    _ = (2 * (1 / Real.sqrt 2)) * Real.pi * Real.exp (-a * z ^ 2 / 4) := by ring
    _ = Real.sqrt 2 * Real.pi * Real.exp (-a * z ^ 2 / 4) := by rw [h2]

private lemma norm_phase_mul_U_sub_limit_le {a R : ℝ} (ha : 0 < a) (hR : 1 ≤ R)
    {z : ℝ} (hz : |z| ≤ 2) :
    ‖cexp (-I * ((z * R * (Real.pi / 4) : ℝ) : ℂ)) *
        (∫ x : ℝ, OMA.S_mo_481206.kIntegral R z x * g a R x) -
        ((Real.sqrt 2 * Real.pi * Real.exp (-a * z ^ 2 / 4) : ℝ) : ℂ)‖ ≤
      errConst a / R := by
  have hRpos : 0 < R := by linarith
  rw [(integrable_and_integral_kIntegral_mul_g ha hRpos z).2]
  rw [← integral_add_left_eq_self (fun k : ℝ =>
    ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
      ((Real.exp (-(k - R) ^ 2 / (4 * a)) : ℝ) : ℂ) * phi R z k) R]
  simp_rw [add_sub_cancel_left]
  rw [← integral_const_mul, ← limit_gaussian_eval ha z]
  let f1 : ℝ → ℂ := fun u =>
    cexp (-I * ((z * R * (Real.pi / 4) : ℝ) : ℂ)) *
      (((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
        ((Real.exp (-u ^ 2 / (4 * a)) : ℝ) : ℂ) * phi R z (R + u))
  let f2 : ℝ → ℂ := fun u =>
    ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
      ((Real.exp (-u ^ 2 / (4 * a)) : ℝ) : ℂ) *
      (cexp (I * ((z * u / 2 : ℝ) : ℂ)) * ((1 / Real.sqrt 2 : ℝ) : ℂ))
  have hb : (0 : ℝ) < 1 / (4 * a) := by positivity
  have hexp_int : Integrable (fun u : ℝ => Real.sqrt (Real.pi / a) * Real.exp (-u ^ 2 / (4 * a))) := by
    refine ((integrable_exp_neg_mul_sq hb).const_mul (Real.sqrt (Real.pi / a))).congr
      (Eventually.of_forall fun u => ?_)
    dsimp only
    have : -(1 / (4 * a)) * u ^ 2 = -u ^ 2 / (4 * a) := by ring
    rw [this]
  have hf1_int : Integrable f1 := by
    refine hexp_int.mono' ?_ ?_
    · exact (continuous_const.mul ((continuous_const.mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          ((continuous_id.pow 2).neg.div_const (4 * a))))).mul
        ((continuous_phi hRpos z).comp (continuous_const.add continuous_id)))).aestronglyMeasurable
    · filter_upwards with u
      simp only [f1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
      have hce : ‖cexp (-I * ((z * R * (Real.pi / 4) : ℝ) : ℂ))‖ = 1 := by
        simpa [neg_mul, mul_neg] using Complex.norm_exp_I_mul_ofReal (-(z * R * (Real.pi / 4)))
      rw [hce, one_mul]
      calc
        Real.sqrt (Real.pi / a) * Real.exp (-u ^ 2 / (4 * a)) * ‖phi R z (R + u)‖
          ≤ Real.sqrt (Real.pi / a) * Real.exp (-u ^ 2 / (4 * a)) * 1 := by
            gcongr; exact norm_phi_le_one R z (R + u)
        _ = Real.sqrt (Real.pi / a) * Real.exp (-u ^ 2 / (4 * a)) := mul_one _
  have hf2_int : Integrable f2 := by
    refine hexp_int.mono' ?_ ?_
    · exact ((continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const (4 * a))))).mul
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_id).div_const 2)))).mul
          continuous_const)).aestronglyMeasurable
    · filter_upwards with u
      simp only [f2, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _),
        Complex.norm_exp_I_mul_ofReal, one_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2)]
      have hsq2 : (1 : ℝ) / Real.sqrt 2 ≤ 1 := by
        have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        exact div_le_one_of_le₀ h1 (by positivity)
      calc
        Real.sqrt (Real.pi / a) * Real.exp (-u ^ 2 / (4 * a)) * (1 / Real.sqrt 2)
          ≤ Real.sqrt (Real.pi / a) * Real.exp (-u ^ 2 / (4 * a)) * 1 := by gcongr
        _ = Real.sqrt (Real.pi / a) * Real.exp (-u ^ 2 / (4 * a)) := mul_one _
  change ‖(∫ u : ℝ, f1 u) - (∫ u : ℝ, f2 u)‖ ≤ errConst a / R
  rw [← integral_sub hf1_int hf2_int]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmaj_int : Integrable (fun u : ℝ =>
      (Real.sqrt (Real.pi / a) / R) * ((|u| + 3 * u ^ 2) * Real.exp (-u ^ 2 / (4 * a)))) :=
    (integrable_err_integrand ha).const_mul (Real.sqrt (Real.pi / a) / R)
  have hle : ∫ u : ℝ, ‖f1 u - f2 u‖ ≤
      ∫ u : ℝ, (Real.sqrt (Real.pi / a) / R) * ((|u| + 3 * u ^ 2) * Real.exp (-u ^ 2 / (4 * a))) := by
    apply integral_mono (hf1_int.sub hf2_int).norm hmaj_int
    intro u
    dsimp only [Pi.sub_apply]
    have hfac : f1 u - f2 u =
        ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) * ((Real.exp (-u ^ 2 / (4 * a)) : ℝ) : ℂ) *
          (cexp (-I * ((z * R * (Real.pi / 4) : ℝ) : ℂ)) * phi R z (R + u) -
            cexp (I * ((z * u / 2 : ℝ) : ℂ)) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by
      simp only [f1, f2]; ring
    rw [hfac, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
    calc
      Real.sqrt (Real.pi / a) * Real.exp (-u ^ 2 / (4 * a)) *
          ‖cexp (-I * ((z * R * (Real.pi / 4) : ℝ) : ℂ)) * phi R z (R + u) -
            cexp (I * ((z * u / 2 : ℝ) : ℂ)) * ((1 / Real.sqrt 2 : ℝ) : ℂ)‖
        ≤ Real.sqrt (Real.pi / a) * Real.exp (-u ^ 2 / (4 * a)) * ((|u| + 3 * u ^ 2) / R) := by
          gcongr
          exact integrand_diff_bound hR hz u
      _ = (Real.sqrt (Real.pi / a) / R) * ((|u| + 3 * u ^ 2) * Real.exp (-u ^ 2 / (4 * a))) := by
          ring
  refine hle.trans_eq ?_
  rw [integral_const_mul]
  unfold errConst
  ring

private lemma G_contDiff : ContDiff ℝ ∞ (fun x : ℝ => Real.exp (-x ^ 2)) :=
  Real.contDiff_exp.comp ((contDiff_id.pow 2).neg)

private lemma G_bdd : ∃ C : ℝ, ∀ x : ℝ, |Real.exp (-x ^ 2)| ≤ C := by
  refine ⟨1, fun x => ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])

private lemma Kop_eq_sub {R : ℝ} (hR : 0 < R) (z : ℝ) :
    OMA.S_mo_481206.Kop R (fun x => Real.exp (-x ^ 2)) (g 1 R) z =
      (∫ x : ℝ, OMA.S_mo_481206.kIntegral R z x * g 2 R x) -
        ((Real.exp (-z ^ 2) : ℝ) : ℂ) *
          (∫ x : ℝ, OMA.S_mo_481206.kIntegral R z x * g 1 R x) := by
  unfold OMA.S_mo_481206.Kop
  have hrew : (fun x : ℝ =>
      (((Real.exp (-x ^ 2) : ℝ) : ℂ) - ((Real.exp (-z ^ 2) : ℝ) : ℂ)) *
        OMA.S_mo_481206.kIntegral R z x * g 1 R x) =
      fun x : ℝ =>
        OMA.S_mo_481206.kIntegral R z x * g 2 R x -
          ((Real.exp (-z ^ 2) : ℝ) : ℂ) * (OMA.S_mo_481206.kIntegral R z x * g 1 R x) := by
    ext x
    have hg2 : ((Real.exp (-x ^ 2) : ℝ) : ℂ) * g 1 R x = g 2 R x := by
      unfold g
      rw [Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    calc
      (((Real.exp (-x ^ 2) : ℝ) : ℂ) - ((Real.exp (-z ^ 2) : ℝ) : ℂ)) *
          OMA.S_mo_481206.kIntegral R z x * g 1 R x
        = OMA.S_mo_481206.kIntegral R z x * (((Real.exp (-x ^ 2) : ℝ) : ℂ) * g 1 R x) -
            ((Real.exp (-z ^ 2) : ℝ) : ℂ) * (OMA.S_mo_481206.kIntegral R z x * g 1 R x) := by
          ring
      _ = OMA.S_mo_481206.kIntegral R z x * g 2 R x -
            ((Real.exp (-z ^ 2) : ℝ) : ℂ) * (OMA.S_mo_481206.kIntegral R z x * g 1 R x) := by
          rw [hg2]
  rw [hrew, integral_sub (integrable_and_integral_kIntegral_mul_g (by norm_num) hR z).1
    ((integrable_and_integral_kIntegral_mul_g (by norm_num) hR z).1.const_mul _),
    integral_const_mul]

private lemma limit_diff_lower_bound {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z ≤ 3 / 2) :
    (9 / 56 : ℝ) ≤
      Real.sqrt 2 * Real.pi * Real.exp (-2 * z ^ 2 / 4) -
        Real.exp (-z ^ 2) * (Real.sqrt 2 * Real.pi * Real.exp (-1 * z ^ 2 / 4)) := by
  have hfac :
      Real.sqrt 2 * Real.pi * Real.exp (-2 * z ^ 2 / 4) -
        Real.exp (-z ^ 2) * (Real.sqrt 2 * Real.pi * Real.exp (-1 * z ^ 2 / 4)) =
      Real.sqrt 2 * Real.pi * Real.exp (-z ^ 2 / 2) * (1 - Real.exp (-3 * z ^ 2 / 4)) := by
    have hadd : Real.exp (-z ^ 2) * Real.exp (-1 * z ^ 2 / 4) =
        Real.exp (-z ^ 2 / 2) * Real.exp (-3 * z ^ 2 / 4) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have h1 : Real.exp (-2 * z ^ 2 / 4) = Real.exp (-z ^ 2 / 2) := by
      congr 1; ring
    rw [h1]
    calc
      Real.sqrt 2 * Real.pi * Real.exp (-z ^ 2 / 2) -
          Real.exp (-z ^ 2) * (Real.sqrt 2 * Real.pi * Real.exp (-1 * z ^ 2 / 4))
        = Real.sqrt 2 * Real.pi * (Real.exp (-z ^ 2 / 2) -
            Real.exp (-z ^ 2) * Real.exp (-1 * z ^ 2 / 4)) := by ring
      _ = Real.sqrt 2 * Real.pi * (Real.exp (-z ^ 2 / 2) -
            Real.exp (-z ^ 2 / 2) * Real.exp (-3 * z ^ 2 / 4)) := by rw [hadd]
      _ = Real.sqrt 2 * Real.pi * Real.exp (-z ^ 2 / 2) * (1 - Real.exp (-3 * z ^ 2 / 4)) := by
          ring
  rw [hfac]
  have hsq_ge1 : (1 : ℝ) ≤ z ^ 2 := by nlinarith
  have hsq_le : z ^ 2 ≤ 9 / 4 := by nlinarith
  have hexp2_lt8 : Real.exp 2 < 8 := by
    have he := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have hterm1 : (1 / 8 : ℝ) ≤ Real.exp (-z ^ 2 / 2) := by
    have h1 : Real.exp (-2 : ℝ) ≤ Real.exp (-z ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 / 8 : ℝ) ≤ Real.exp (-2 : ℝ) := by
      rw [Real.exp_neg, one_div]
      exact (inv_le_inv₀ (by norm_num) (Real.exp_pos 2)).mpr hexp2_lt8.le
    linarith
  have hterm2 : (3 / 7 : ℝ) ≤ 1 - Real.exp (-3 * z ^ 2 / 4) := by
    have h1 : (7 / 4 : ℝ) ≤ Real.exp (3 * z ^ 2 / 4) := by
      have ha := Real.add_one_le_exp (3 / 4 : ℝ)
      have hb := Real.exp_le_exp.mpr (show (3 / 4 : ℝ) ≤ 3 * z ^ 2 / 4 by linarith)
      linarith
    have h2 : Real.exp (-3 * z ^ 2 / 4) ≤ 4 / 7 := by
      have hneg : -3 * z ^ 2 / 4 = -(3 * z ^ 2 / 4) := by ring
      rw [hneg, Real.exp_neg]
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 4) h1
      norm_num at hinv ⊢
      exact hinv
    linarith
  have hpre : (3 : ℝ) ≤ Real.sqrt 2 * Real.pi := by
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hprod1 : (3 / 8 : ℝ) ≤ Real.sqrt 2 * Real.pi * Real.exp (-z ^ 2 / 2) := by
    nlinarith
  nlinarith

private lemma norm_Kop_lower_bound {R : ℝ} (hR1 : 1 ≤ R)
    (hRC : 56 * (errConst 2 + errConst 1) ≤ R) {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z ≤ 3 / 2) :
    (1 / 7 : ℝ) ≤ ‖OMA.S_mo_481206.Kop R (fun x => Real.exp (-x ^ 2)) (g 1 R) z‖ := by
  have hRpos : 0 < R := by linarith
  have hz_abs : |z| ≤ 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  set P : ℂ := cexp (-I * ((z * R * (Real.pi / 4) : ℝ) : ℂ))
  have hP : ‖P‖ = 1 := by
    simpa [P, neg_mul, mul_neg] using Complex.norm_exp_I_mul_ofReal (-(z * R * (Real.pi / 4)))
  set L2 : ℝ := Real.sqrt 2 * Real.pi * Real.exp (-2 * z ^ 2 / 4)
  set L1 : ℝ := Real.sqrt 2 * Real.pi * Real.exp (-1 * z ^ 2 / 4)
  set D : ℝ := L2 - Real.exp (-z ^ 2) * L1
  have hD : (9 / 56 : ℝ) ≤ D := limit_diff_lower_bound hz1 hz2
  have hU2 := norm_phase_mul_U_sub_limit_le (a := 2) (by norm_num) hR1 hz_abs
  have hU1 := norm_phase_mul_U_sub_limit_le (a := 1) (by norm_num) hR1 hz_abs
  have hPKop : P * OMA.S_mo_481206.Kop R (fun x => Real.exp (-x ^ 2)) (g 1 R) z - (D : ℂ) =
      (P * (∫ x : ℝ, OMA.S_mo_481206.kIntegral R z x * g 2 R x) - (L2 : ℂ)) -
        ((Real.exp (-z ^ 2) : ℝ) : ℂ) *
          (P * (∫ x : ℝ, OMA.S_mo_481206.kIntegral R z x * g 1 R x) - (L1 : ℂ)) := by
    rw [Kop_eq_sub hRpos z]
    simp only [D, L2, L1]
    push_cast
    ring
  have herr : ‖P * OMA.S_mo_481206.Kop R (fun x => Real.exp (-x ^ 2)) (g 1 R) z - (D : ℂ)‖ ≤
      (errConst 2 + errConst 1) / R := by
    rw [hPKop]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hGz : Real.exp (-z ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg z])
    have h2 : Real.exp (-z ^ 2) *
        ‖P * (∫ x : ℝ, OMA.S_mo_481206.kIntegral R z x * g 1 R x) - (L1 : ℂ)‖ ≤
        errConst 1 / R := by
      calc
        Real.exp (-z ^ 2) *
            ‖P * (∫ x : ℝ, OMA.S_mo_481206.kIntegral R z x * g 1 R x) - (L1 : ℂ)‖
          ≤ 1 * (errConst 1 / R) := by gcongr
        _ = errConst 1 / R := one_mul _
    linarith [show errConst 2 / R + errConst 1 / R = (errConst 2 + errConst 1) / R by ring]
  have hrev : ‖(D : ℂ)‖ - ‖P * OMA.S_mo_481206.Kop R (fun x => Real.exp (-x ^ 2)) (g 1 R) z‖ ≤
      ‖P * OMA.S_mo_481206.Kop R (fun x => Real.exp (-x ^ 2)) (g 1 R) z - (D : ℂ)‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le _ _
  rw [norm_mul, hP, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)] at hrev
  have herr_small : (errConst 2 + errConst 1) / R ≤ 1 / 56 := by
    rw [div_le_div_iff₀ hRpos (by norm_num)]
    linarith
  linarith

private lemma memLp_g1 (R : ℝ) : MemLp (g 1 R) 2 volume := by
  have hcont : Continuous (g 1 R) := by
    unfold g
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2)))
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  have hrew : (fun x : ℝ => ‖g 1 R x‖ₑ ^ (2 : ℝ)) =
      fun x : ℝ => ENNReal.ofReal (Real.exp (-2 * x ^ 2)) := by
    ext x
    rw [← ofReal_norm, norm_g, ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
      ← Real.exp_nat_mul]
    congr 2; ring
  simp only [ENNReal.toReal_ofNat]
  rw [hrew, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (by norm_num))
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_lt_top

private lemma lintegral_enorm_sq_g1_le (R : ℝ) :
    ∫⁻ x : ℝ, ‖g 1 R x‖ₑ ^ 2 ≤ ENNReal.ofReal 2 := by
  have hrew : (fun x : ℝ => ‖g 1 R x‖ₑ ^ 2) =
      fun x : ℝ => ENNReal.ofReal (Real.exp (-2 * x ^ 2)) := by
    ext x
    rw [← ofReal_norm, norm_g, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2; ring
  rw [hrew, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (by norm_num))
    (Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_gaussian]
  apply ENNReal.ofReal_le_ofReal
  have hpi4 : Real.pi / 2 ≤ 4 := by linarith [Real.pi_lt_four]
  calc
    Real.sqrt (Real.pi / 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hpi4
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma lhs_lower_bound {R : ℝ} (hR10 : 10 ≤ R)
    (hRC : 56 * (errConst 2 + errConst 1) ≤ R) :
    ENNReal.ofReal (1 / 392) ≤
      ENNReal.ofReal (1 / R) *
        ∑' m : ℤ, ‖OMA.S_mo_481206.Kop R (fun x => Real.exp (-x ^ 2)) (g 1 R) ((m : ℝ) / R)‖ₑ ^ 2 := by
  have hRpos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  set n : ℕ := Nat.floor R
  have hn_le : (n : ℝ) ≤ R := Nat.floor_le hRpos.le
  have hR_lt : R < (n : ℝ) + 1 := Nat.lt_floor_add_one R
  have hn10 : 10 ≤ n := Nat.le_floor hR10
  set K : ℕ := n / 4
  let emb : ℕ ↪ ℤ := ⟨fun k => ((n + 1 + k : ℕ) : ℤ), by
    intro a b hab
    have : n + 1 + a = n + 1 + b := Int.ofNat.inj hab
    omega⟩
  let S : Finset ℤ := (Finset.range K).map emb
  have hScard : S.card = K := by simp [S]
  have hmem_range : ∀ m ∈ S, (1 : ℝ) ≤ (m : ℝ) / R ∧ (m : ℝ) / R ≤ 3 / 2 := by
    intro m hm
    rcases Finset.mem_map.mp hm with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    have hk_lt : k < n / 4 := hk
    have hm_cast : ((emb k : ℤ) : ℝ) = (n : ℝ) + 1 + (k : ℝ) := by
      simp [emb]
    rw [hm_cast]
    constructor
    · rw [le_div_iff₀ hRpos, one_mul]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    · rw [div_le_iff₀ hRpos]
      have hk_nat : 4 * (k + 1) ≤ n := by omega
      have hk_real : 4 * ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hk_nat
      linarith
  have hterm : ∀ m ∈ S,
      ENNReal.ofReal (1 / 49) ≤
        ‖OMA.S_mo_481206.Kop R (fun x => Real.exp (-x ^ 2)) (g 1 R) ((m : ℝ) / R)‖ₑ ^ 2 := by
    intro m hm
    obtain ⟨hz1, hz2⟩ := hmem_range m hm
    have hlb := norm_Kop_lower_bound hR1 hRC hz1 hz2
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  have hsum : ENNReal.ofReal ((K : ℝ) * (1 / 49)) ≤
      ∑' m : ℤ, ‖OMA.S_mo_481206.Kop R (fun x => Real.exp (-x ^ 2)) (g 1 R) ((m : ℝ) / R)‖ₑ ^ 2 := by
    calc
      ENNReal.ofReal ((K : ℝ) * (1 / 49))
        = ∑ _m ∈ S, ENNReal.ofReal (1 / 49) := by
          rw [Finset.sum_const, hScard, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg K),
            ENNReal.ofReal_natCast]
      _ ≤ ∑ m ∈ S, ‖OMA.S_mo_481206.Kop R (fun x => Real.exp (-x ^ 2)) (g 1 R) ((m : ℝ) / R)‖ₑ ^ 2 :=
          Finset.sum_le_sum hterm
      _ ≤ ∑' m : ℤ, ‖OMA.S_mo_481206.Kop R (fun x => Real.exp (-x ^ 2)) (g 1 R) ((m : ℝ) / R)‖ₑ ^ 2 :=
          ENNReal.sum_le_tsum S
  have hK_ge : R / 8 ≤ (K : ℝ) := by
    have h4K : n ≤ 4 * K + 3 := by omega
    have h4Kr : (n : ℝ) ≤ 4 * (K : ℝ) + 3 := by exact_mod_cast h4K
    linarith
  calc
    ENNReal.ofReal (1 / 392)
      ≤ ENNReal.ofReal ((1 / R) * ((K : ℝ) * (1 / 49))) := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : (1 / R) * ((R / 8) * (1 / 49)) ≤ (1 / R) * ((K : ℝ) * (1 / 49)) := by
          gcongr
        have h2 : (1 / R) * ((R / 8) * (1 / 49)) = 1 / 392 := by
          field_simp [hRpos.ne']
          norm_num
        linarith
    _ = ENNReal.ofReal (1 / R) * ENNReal.ofReal ((K : ℝ) * (1 / 49)) := by
        rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (1 / R) *
          ∑' m : ℤ, ‖OMA.S_mo_481206.Kop R (fun x => Real.exp (-x ^ 2)) (g 1 R) ((m : ℝ) / R)‖ₑ ^ 2 := by
        gcongr

end OMA.P_mo_481206

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481206.main) := by
  intro hmain
  have hR_ev := hmain (fun x : ℝ => Real.exp (-x ^ 2)) OMA.P_mo_481206.G_contDiff
    OMA.P_mo_481206.G_bdd (1 / 100) (by norm_num)
  have hbig : ∀ᶠ R : ℝ in Filter.atTop,
      10 ≤ R ∧ 56 * (OMA.P_mo_481206.errConst 2 + OMA.P_mo_481206.errConst 1) ≤ R :=
    (Filter.eventually_ge_atTop (10 : ℝ)).and
      (Filter.eventually_ge_atTop
        (56 * (OMA.P_mo_481206.errConst 2 + OMA.P_mo_481206.errConst 1)))
  obtain ⟨R, hR_main, hR10, hRC⟩ := (hR_ev.and hbig).exists
  have hineq := hR_main (OMA.P_mo_481206.g 1 R) (OMA.P_mo_481206.memLp_g1 R)
  have hlhs := OMA.P_mo_481206.lhs_lower_bound hR10 hRC
  have hrhs : ENNReal.ofReal ((1 / 100 : ℝ) ^ 2) *
      ∫⁻ x : ℝ, ‖OMA.P_mo_481206.g 1 R x‖ₑ ^ 2 ≤ ENNReal.ofReal (1 / 5000) := by
    calc
      ENNReal.ofReal ((1 / 100 : ℝ) ^ 2) * ∫⁻ x : ℝ, ‖OMA.P_mo_481206.g 1 R x‖ₑ ^ 2
        ≤ ENNReal.ofReal ((1 / 100 : ℝ) ^ 2) * ENNReal.ofReal 2 := by
          gcongr
          exact OMA.P_mo_481206.lintegral_enorm_sq_g1_le R
      _ = ENNReal.ofReal (1 / 5000) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          norm_num
  have hcontra : ENNReal.ofReal (1 / 392) ≤ ENNReal.ofReal (1 / 5000) :=
    hlhs.trans (hineq.trans hrhs)
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hcontra
  norm_num at hcontra
