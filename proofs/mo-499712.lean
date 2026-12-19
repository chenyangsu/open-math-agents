import OMAStatements.S_mo_499712

/-!
Proof of MathOverflow 499712 (Rigorous analysis of an elliptic integration arising from physics).

We establish the full complex asymptotic expansion of the Klemm-Lerche-Theisen SU(3)
Seiberg-Witten period integral on t ∈ [0, π/2]:

  kltIntegral δp δm
    = -3 - (δp / 12) (log δp - i π - 2 log 2 - 3 log 3 - 1) + (log 2 / 6) δm
      + O((δp + δm)^(3/2) (1 + |log δp|))

for all 0 < δp, δm ≤ ε₀ := 1 / 10000.

Strategy:
1. Elementary complex square-root, reciprocal, and logarithm bounds (all algebraic via
   ring identities for 1 / (1 + w), (1 + w)^(1/2), (1 + w)^(-1/2), and FTC for log(1 + w)).
2. Exact branch-cut-free factorization of kltPoly(δp, δm, t)^(1/2) on [0, π/2] via
   w^2 = z ∧ 0 < w.re → z^(1/2) = w, isolating the single singular factor (cos² t - α)^(1/2)
   where α = 2 i s / L and s = √(δp / 3).
3. Uniform second-order jet expansion of the smooth factor H(δp, δm, t) in (i s, s², δm)
   with explicit rational coefficients H0, H1, H2, Hm in v = cos² t and O((δp + δm)^(3/2)) error.
4. Singular integrals J0(α), J2(α), J4(α) evaluated on [0, π/2] by exact FTC, together with
   the L¹ bound ∫₀^(π/2) ‖(cos² t - α)^(1/2)‖⁻¹ dt ≤ 20 (1 + |log δp|).
5. Regular remainder subtraction R0t, R1t, R2t, Rmt (smooth and bounded on [0, π/2] via
   conjugate rationalization) and exact algebraic replacement of cos^(2d) t / (cos² t - α)^(1/2).
6. Exact FTC evaluation of the four resulting real integrals on [0, π/2] via the smooth
   Euler coordinate w(t) = sin t / √(3 + cos² t) ∈ [0, 1 / √3], where all arctan terms
   and all poles at w = 1 / √3 cancel identically.
7. Triangle-inequality assembly of all terms and error bounds.
-/

open MeasureTheory Set

open scoped Real

namespace Mo499712Proof

/-! ### Section 1: Complex square-root, reciprocal, and logarithm tools -/

lemma hasDerivAt_eq {f g : ℝ → ℝ} {f' g' x : ℝ} (h : HasDerivAt f f' x)
    (hf : ∀ y, f y = g y) (hd : f' = g') : HasDerivAt g g' x := by
  have hfg : f = g := funext hf
  subst hfg; subst hd; exact h

lemma hasDerivAt_eq_c {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ} (h : HasDerivAt f f' x)
    (hf : ∀ y, f y = g y) (hd : f' = g') : HasDerivAt g g' x := by
  have hfg : f = g := funext hf
  subst hfg; subst hd; exact h

lemma continuous_cpow_half {f : ℝ → ℂ} (hf : Continuous f) (hslit : ∀ t, f t ∈ Complex.slitPlane) :
    Continuous (fun t => f t ^ ((1 : ℂ) / 2)) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact ContinuousAt.comp (g := fun z : ℂ => z ^ ((1 : ℂ) / 2)) (f := f)
    (continuousAt_cpow_const (hslit t)) hf.continuousAt

lemma cpow_half_sq {z : ℂ} (hz : z ≠ 0) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  rw [sq, ← Complex.cpow_add _ _ hz]
  norm_num

lemma cpow_half_re_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < (z ^ ((1 : ℂ) / 2)).re := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.exp_re]
  have him : (Complex.log z * ((1 : ℂ) / 2)).im = Complex.arg z / 2 := by
    simp [Complex.mul_im, Complex.log_im]
    ring
  rw [him]
  have harg_lt : Complex.arg z < Real.pi := by
    rw [Complex.arg_lt_pi_iff]
    rw [Complex.mem_slitPlane_iff] at hz
    rcases hz with hpos | hne
    · exact Or.inl hpos.le
    · exact Or.inr hne
  have harg_gt : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
  have hcos : 0 < Real.cos (Complex.arg z / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  exact mul_pos (Real.exp_pos _) hcos

lemma sq_mem_slitPlane_of_re_pos {w : ℂ} (hre : 0 < w.re) : w ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : w.im = 0
  · left
    simp [sq, Complex.mul_re, him]
    positivity
  · right
    simp [sq, Complex.mul_im]
    have h2 : w.re * w.im + w.im * w.re = 2 * w.re * w.im := by ring
    rw [h2]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hre.ne') him

lemma cpow_half_eq_of_sq {z w : ℂ} (hsq : w ^ 2 = z) (hre : 0 < w.re) :
    z ^ ((1 : ℂ) / 2) = w := by
  have hslit : z ∈ Complex.slitPlane := hsq ▸ sq_mem_slitPlane_of_re_pos hre
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hsq' : (z ^ ((1 : ℂ) / 2)) ^ 2 = w ^ 2 := by rw [cpow_half_sq hz0, hsq]
  have hre' : 0 < (z ^ ((1 : ℂ) / 2)).re := cpow_half_re_pos hslit
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h | h
  · exact h
  · exfalso
    have : (z ^ ((1 : ℂ) / 2)).re = -w.re := by rw [h]; simp
    linarith

lemma norm_cpow_half (z : ℂ) : ‖z ^ ((1 : ℂ) / 2)‖ = Real.sqrt ‖z‖ := by
  by_cases hz : z = 0
  · subst hz
    simp
  · have hsq : ‖z ^ ((1 : ℂ) / 2)‖ ^ 2 = ‖z‖ := by
      rw [← norm_pow, cpow_half_sq hz]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

lemma hasDerivAt_cpow_half_real {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (h0 : f t ∈ Complex.slitPlane) :
    HasDerivAt (fun s => (f s) ^ ((1 : ℂ) / 2)) (f' / (2 * (f t) ^ ((1 : ℂ) / 2))) t := by
  have hne : f t ≠ 0 := Complex.slitPlane_ne_zero h0
  have hev : (fun s => (f s) ^ ((1 : ℂ) / 2)) =ᶠ[nhds t]
      (fun s => Complex.exp (Complex.log (f s) * ((1 : ℂ) / 2))) := by
    filter_upwards [hf.continuousAt.eventually_ne hne] with s hs
    exact Complex.cpow_def_of_ne_zero hs _
  have hlog : HasDerivAt (fun s => Complex.log (f s) * ((1 : ℂ) / 2))
      ((f' / f t) * ((1 : ℂ) / 2)) t :=
    (hf.clog_real h0).mul_const ((1 : ℂ) / 2)
  have hexp := hlog.cexp
  have hval : Complex.exp (Complex.log (f t) * ((1 : ℂ) / 2)) * (f' / f t * ((1 : ℂ) / 2)) =
      f' / (2 * (f t) ^ ((1 : ℂ) / 2)) := by
    rw [← Complex.cpow_def_of_ne_zero hne]
    set w := (f t) ^ ((1 : ℂ) / 2)
    have hw_sq : w ^ 2 = f t := cpow_half_sq hne
    have hw_ne : w ≠ 0 := by
      intro hw0
      rw [hw0, zero_pow (by norm_num)] at hw_sq
      exact hne hw_sq.symm
    rw [← hw_sq]
    field_simp [hw_ne]
  rw [hval] at hexp
  exact hexp.congr_of_eventuallyEq hev

lemma log_cpow_half_of_slit {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Complex.log (z ^ ((1 : ℂ) / 2)) = Complex.log z / 2 := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  rw [Complex.cpow_def_of_ne_zero hz0]
  have him : (Complex.log z * ((1 : ℂ) / 2)).im = Complex.arg z / 2 := by
    simp [Complex.mul_im, Complex.log_im]
    ring
  have h1 : -Real.pi < (Complex.log z * ((1 : ℂ) / 2)).im := by
    rw [him]
    linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
  have h2 : (Complex.log z * ((1 : ℂ) / 2)).im ≤ Real.pi := by
    rw [him]
    linarith [Complex.arg_le_pi z, Real.pi_pos]
  rw [Complex.log_exp h1 h2]
  ring

lemma norm_one_add_ge_half {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : (1 / 2 : ℝ) ≤ ‖1 + w‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (-w)
  simp only [sub_neg_eq_add, norm_one, norm_neg] at h
  linarith

lemma one_add_mem_slitPlane {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : 1 + w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : -‖w‖ ≤ w.re := by linarith [Complex.abs_re_le_norm w, neg_abs_le w.re]
  simp only [Complex.add_re, Complex.one_re]
  linarith

lemma norm_one_add_inv_taylor2 {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖(1 + w)⁻¹ - (1 - w + w ^ 2)‖ ≤ 2 * ‖w‖ ^ 3 := by
  have hge : (1 / 2 : ℝ) ≤ ‖1 + w‖ := norm_one_add_ge_half hw
  have hne : (1 : ℂ) + w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hid : (1 + w)⁻¹ - (1 - w + w ^ 2) = -(w ^ 3) / (1 + w) := by
    field_simp [hne]
    ring
  rw [hid, norm_div, norm_neg, norm_pow]
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖1 + w‖)]
  have hnn : 0 ≤ ‖w‖ ^ 3 := by positivity
  nlinarith

lemma cpow_half_one_add_bounds {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    let z := (1 + w) ^ ((1 : ℂ) / 2)
    0 < z.re ∧ (1 / 2 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ (1 : ℝ) ≤ ‖z + 1‖ := by
  intro z
  have hslit : 1 + w ∈ Complex.slitPlane := one_add_mem_slitPlane hw
  have hre : 0 < z.re := cpow_half_re_pos hslit
  have hnorm_ge : (1 / 2 : ℝ) ≤ ‖1 + w‖ := norm_one_add_ge_half hw
  have hnorm_le : ‖1 + w‖ ≤ 3 / 2 := by
    calc ‖(1 : ℂ) + w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_add_le _ _
    _ = 1 + ‖w‖ := by simp
    _ ≤ 3 / 2 := by linarith
  have hz_norm : ‖z‖ = Real.sqrt ‖1 + w‖ := norm_cpow_half (1 + w)
  have hz_ge : (1 / 2 : ℝ) ≤ ‖z‖ := by
    rw [hz_norm]
    have : Real.sqrt (1 / 4 : ℝ) ≤ Real.sqrt ‖1 + w‖ := Real.sqrt_le_sqrt (by linarith)
    have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hz_le : ‖z‖ ≤ 2 := by
    rw [hz_norm]
    have : Real.sqrt ‖1 + w‖ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
    have hsq : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hz1_ge : (1 : ℝ) ≤ ‖z + 1‖ := by
    calc (1 : ℝ) ≤ (z + 1).re := by simp; linarith
    _ ≤ |(z + 1).re| := le_abs_self _
    _ ≤ ‖z + 1‖ := Complex.abs_re_le_norm _
  exact ⟨hre, hz_ge, hz_le, hz1_ge⟩

lemma norm_cpow_half_one_add_sub_one {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖(1 + w) ^ ((1 : ℂ) / 2) - 1‖ ≤ ‖w‖ := by
  set z := (1 + w) ^ ((1 : ℂ) / 2)
  have ⟨_, _, _, hz1⟩ := cpow_half_one_add_bounds hw
  have h1w : (1 : ℂ) + w ≠ 0 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane hw)
  have hsq : z ^ 2 = 1 + w := cpow_half_sq h1w
  have hz1_ne : z + 1 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hid : z - 1 = w / (z + 1) := by
    field_simp [hz1_ne]
    linear_combination hsq
  rw [hid, norm_div]
  exact div_le_self (norm_nonneg _) hz1

lemma norm_cpow_half_one_add_taylor2 {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖(1 + w) ^ ((1 : ℂ) / 2) - (1 + w / 2 - w ^ 2 / 8)‖ ≤ ‖w‖ ^ 3 := by
  set z := (1 + w) ^ ((1 : ℂ) / 2)
  have ⟨_, _, hz_le, hz1⟩ := cpow_half_one_add_bounds hw
  have h1w : (1 : ℂ) + w ≠ 0 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane hw)
  have hsq : z ^ 2 = 1 + w := cpow_half_sq h1w
  have hz1_ne : z + 1 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hw_eq : w = z ^ 2 - 1 := by linear_combination -hsq
  have hid : z - (1 + w / 2 - w ^ 2 / 8) = w ^ 3 * (z + 3) / (8 * (z + 1) ^ 3) := by
    field_simp [hz1_ne]
    rw [hw_eq]
    ring
  rw [hid, norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
  have hnum : ‖z + 3‖ ≤ 5 := by
    calc ‖z + 3‖ ≤ ‖z‖ + ‖(3 : ℂ)‖ := norm_add_le _ _
    _ = ‖z‖ + 3 := by norm_num
    _ ≤ 5 := by linarith
  have hden : (8 : ℝ) ≤ ‖(8 : ℂ)‖ * ‖z + 1‖ ^ 3 := by
    have hz1' : (1 : ℝ) ≤ ‖z + 1‖ := hz1
    have h1 : (1 : ℝ) ≤ ‖z + 1‖ ^ 3 := one_le_pow₀ hz1'
    have h8 : ‖(8 : ℂ)‖ = 8 := by norm_num
    rw [h8]; linarith
  have hden_pos : (0 : ℝ) < ‖(8 : ℂ)‖ * ‖z + 1‖ ^ 3 := by linarith
  rw [div_le_iff₀ hden_pos]
  have hnn : 0 ≤ ‖w‖ ^ 3 := by positivity
  nlinarith

lemma norm_cpow_half_one_add_inv_taylor2 {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖((1 + w) ^ ((1 : ℂ) / 2))⁻¹ - (1 - w / 2 + 3 * w ^ 2 / 8)‖ ≤ 10 * ‖w‖ ^ 3 := by
  set z := (1 + w) ^ ((1 : ℂ) / 2)
  have ⟨_, hz_ge, hz_le, hz1⟩ := cpow_half_one_add_bounds hw
  have h1w : (1 : ℂ) + w ≠ 0 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane hw)
  have hsq : z ^ 2 = 1 + w := cpow_half_sq h1w
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hz1_ne : z + 1 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hw_eq : w = z ^ 2 - 1 := by linear_combination -hsq
  have hid : z⁻¹ - (1 - w / 2 + 3 * w ^ 2 / 8) =
      -(w ^ 3 * (3 * z ^ 2 + 9 * z + 8)) / (8 * z * (z + 1) ^ 3) := by
    field_simp [hz_ne, hz1_ne]
    rw [hw_eq]
    ring
  rw [hid, norm_div, norm_neg, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  have hnum : ‖3 * z ^ 2 + 9 * z + 8‖ ≤ 38 := by
    calc ‖3 * z ^ 2 + 9 * z + 8‖
        ≤ ‖3 * z ^ 2 + 9 * z‖ + ‖(8 : ℂ)‖ := norm_add_le _ _
      _ ≤ (‖3 * z ^ 2‖ + ‖9 * z‖) + ‖(8 : ℂ)‖ := by gcongr; exact norm_add_le _ _
      _ = 3 * ‖z‖ ^ 2 + 9 * ‖z‖ + 8 := by simp [norm_mul, norm_pow]
      _ ≤ 3 * 2 ^ 2 + 9 * 2 + 8 := by nlinarith [norm_nonneg z]
      _ = 38 := by norm_num
  have hden : (4 : ℝ) ≤ ‖(8 : ℂ)‖ * ‖z‖ * ‖z + 1‖ ^ 3 := by
    have h8 : ‖(8 : ℂ)‖ = 8 := by norm_num
    have hz1' : (1 : ℝ) ≤ ‖z + 1‖ := hz1
    have h1 : (1 : ℝ) ≤ ‖z + 1‖ ^ 3 := one_le_pow₀ hz1'
    have hz_ge' : (1 / 2 : ℝ) ≤ ‖z‖ := hz_ge
    rw [h8]
    nlinarith
  have hden_pos : (0 : ℝ) < ‖(8 : ℂ)‖ * ‖z‖ * ‖z + 1‖ ^ 3 := by linarith
  rw [div_le_iff₀ hden_pos]
  have hnn : 0 ≤ ‖w‖ ^ 3 := by positivity
  nlinarith

lemma norm_log_one_add_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w)‖ ≤ 2 * ‖w‖ := by
  have hre_pos : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, 1 / 2 ≤ (1 + (τ : ℂ) * w).re := by
    intro τ hτ
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hτ
    have hτw : ‖(τ : ℂ) * w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.1]
      nlinarith [hτ.2, norm_nonneg w]
    have hre : -‖(τ : ℂ) * w‖ ≤ ((τ : ℂ) * w).re := by
      linarith [Complex.abs_re_le_norm ((τ : ℂ) * w), neg_abs_le ((τ : ℂ) * w).re]
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hslit : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, 1 + (τ : ℂ) * w ∈ Complex.slitPlane := by
    intro τ hτ
    rw [Complex.mem_slitPlane_iff]
    left
    linarith [hre_pos τ hτ]
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Complex.log (1 + (t : ℂ) * w))
        (w / (1 + (τ : ℂ) * w)) τ := by
    intro τ hτ
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℂ) + (t : ℂ) * w) w τ :=
      hasDerivAt_eq_c
        ((hasDerivAt_const τ (1 : ℂ)).add ((Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const w))
        (fun _ => rfl) (by simp)
    exact h1.clog_real (hslit τ hτ)
  have hcont : ContinuousOn (fun τ : ℝ => w / (1 + (τ : ℂ) * w)) (Set.uIcc 0 1) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
    · intro τ hτ
      exact Complex.slitPlane_ne_zero (hslit τ hτ)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable)
  have hlog : Complex.log (1 + w) = ∫ τ in (0 : ℝ)..1, w / (1 + (τ : ℂ) * w) := by
    rw [hftc]
    simp
  rw [hlog]
  have hbd : ∀ τ ∈ Set.uIoc (0 : ℝ) 1, ‖w / (1 + (τ : ℂ) * w)‖ ≤ 2 * ‖w‖ := by
    intro τ hτ
    have hτ' : τ ∈ Set.uIcc (0 : ℝ) 1 := Set.uIoc_subset_uIcc hτ
    have hge : (1 / 2 : ℝ) ≤ ‖1 + (τ : ℂ) * w‖ := by
      calc (1 / 2 : ℝ) ≤ (1 + (τ : ℂ) * w).re := hre_pos τ hτ'
      _ ≤ |(1 + (τ : ℂ) * w).re| := le_abs_self _
      _ ≤ ‖1 + (τ : ℂ) * w‖ := Complex.abs_re_le_norm _
    rw [norm_div, div_le_iff₀ (by linarith : (0 : ℝ) < ‖1 + (τ : ℂ) * w‖)]
    nlinarith [norm_nonneg w]
  calc ‖∫ τ in (0 : ℝ)..1, w / (1 + (τ : ℂ) * w)‖
      ≤ 2 * ‖w‖ * |(1 : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = 2 * ‖w‖ := by norm_num

/-! ### Section 2: Small-parameter setup and exact factorization of kltPoly^(1/2) -/

noncomputable def eps0 : ℝ := 1 / 10000

noncomputable def sVal (p : ℝ) : ℝ := Real.sqrt (p / 3)

noncomputable def LVal (p m : ℝ) : ℂ := OMA.S_mo_499712.e2 p m - OMA.S_mo_499712.e1 p m

noncomputable def alphaVal (p m : ℝ) : ℂ := 2 * Complex.I * (sVal p : ℂ) / LVal p m

noncomputable def r4Val (p m : ℝ) : ℝ := 1 - p / 12 - m / 36

lemma sVal_pos {p : ℝ} (hp : 0 < p) : 0 < sVal p := Real.sqrt_pos.mpr (by linarith)

lemma sVal_sq {p : ℝ} (hp : 0 < p) : sVal p ^ 2 = p / 3 := Real.sq_sqrt (by linarith)

lemma p_eq_three_sVal_sq {p : ℝ} (hp : 0 < p) : p = 3 * sVal p ^ 2 := by
  linarith [sVal_sq hp]

lemma sVal_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ eps0) : sVal p ≤ 1 / 100 := by
  have h1 : p / 3 ≤ (1 / 100 : ℝ) ^ 2 := by unfold eps0 at hp1; linarith
  calc sVal p = Real.sqrt (p / 3) := rfl
  _ ≤ Real.sqrt ((1 / 100 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
  _ = 1 / 100 := Real.sqrt_sq (by norm_num)

lemma rpow_three_halves_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]
  conv_rhs => lhs; rw [← Real.rpow_one x]
  rw [← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]
  norm_num

lemma LVal_eq (p m : ℝ) (hp : 0 < p) :
    LVal p m = ((1 - 5 * sVal p ^ 2 / 12 + m / 36 : ℝ) : ℂ) + Complex.I * (sVal p : ℂ) := by
  have hp3 : (p : ℂ) = 3 * (sVal p : ℂ) ^ 2 := by exact_mod_cast p_eq_three_sVal_sq hp
  have hrt : (Real.sqrt (p / 3) : ℂ) = (sVal p : ℂ) := rfl
  unfold LVal OMA.S_mo_499712.e2 OMA.S_mo_499712.e1
  rw [hrt, hp3]
  push_cast
  ring

lemma LVal_re_im (p m : ℝ) (hp : 0 < p) :
    (LVal p m).re = 1 - 5 * sVal p ^ 2 / 12 + m / 36 ∧ (LVal p m).im = sVal p := by
  rw [LVal_eq p m hp]
  constructor <;>
    (simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring)

lemma LVal_sub_one_norm {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0)
    (hm0 : 0 < m) (hm1 : m ≤ eps0) :
    ‖LVal p m - 1‖ ≤ 2 * sVal p + m / 36 ∧ ‖LVal p m - 1‖ ≤ 1 / 40 := by
  have hs0 : 0 < sVal p := sVal_pos hp0
  have hs1 : sVal p ≤ 1 / 100 := sVal_le hp0 hp1
  have h1 : LVal p m - 1 = ((-5 * sVal p ^ 2 / 12 + m / 36 : ℝ) : ℂ) +
      Complex.I * (sVal p : ℂ) := by
    rw [LVal_eq p m hp0]; push_cast; ring
  have hbd1 : ‖LVal p m - 1‖ ≤ 2 * sVal p + m / 36 := by
    rw [h1]
    calc ‖((-5 * sVal p ^ 2 / 12 + m / 36 : ℝ) : ℂ) + Complex.I * (sVal p : ℂ)‖
        ≤ ‖((-5 * sVal p ^ 2 / 12 + m / 36 : ℝ) : ℂ)‖ + ‖Complex.I * (sVal p : ℂ)‖ :=
          norm_add_le _ _
      _ = |-5 * sVal p ^ 2 / 12 + m / 36| + sVal p := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_of_nonneg hs0.le]
      _ ≤ (5 * sVal p ^ 2 / 12 + m / 36) + sVal p := by
          have habs : |-5 * sVal p ^ 2 / 12 + m / 36| ≤ 5 * sVal p ^ 2 / 12 + m / 36 := by
            rw [abs_le]; constructor <;> nlinarith
          linarith
      _ ≤ 2 * sVal p + m / 36 := by nlinarith
  have hbd2 : ‖LVal p m - 1‖ ≤ 1 / 40 := by
    unfold eps0 at hm1
    linarith
  exact ⟨hbd1, hbd2⟩

lemma LVal_bounds {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0) (hm0 : 0 < m) (hm1 : m ≤ eps0) :
    1 / 2 ≤ (LVal p m).re ∧ (LVal p m).re ≤ 2 ∧ 1 / 2 ≤ ‖LVal p m‖ ∧ LVal p m ≠ 0 := by
  have hs1 : sVal p ≤ 1 / 100 := sVal_le hp0 hp1
  have hs0 : 0 < sVal p := sVal_pos hp0
  have ⟨hre, _⟩ := LVal_re_im p m hp0
  unfold eps0 at hm1
  have hre_ge : 1 / 2 ≤ (LVal p m).re := by rw [hre]; nlinarith
  have hre_le : (LVal p m).re ≤ 2 := by rw [hre]; nlinarith
  have hnorm_ge : 1 / 2 ≤ ‖LVal p m‖ := by
    calc (1 / 2 : ℝ) ≤ (LVal p m).re := hre_ge
    _ ≤ |(LVal p m).re| := le_abs_self _
    _ ≤ ‖LVal p m‖ := Complex.abs_re_le_norm _
  exact ⟨hre_ge, hre_le, hnorm_ge, norm_pos_iff.mp (by linarith)⟩

lemma alphaVal_re_im {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0) (hm0 : 0 < m) (hm1 : m ≤ eps0) :
    0 < (alphaVal p m).re ∧ (alphaVal p m).re ≤ 4 * sVal p ^ 2 ∧
    sVal p ≤ (alphaVal p m).im ∧ (alphaVal p m).im ≤ 3 * sVal p ∧
    ‖alphaVal p m‖ ≤ 4 * sVal p := by
  set s := sVal p
  have hs0 : 0 < s := sVal_pos hp0
  have hs1 : s ≤ 1 / 100 := sVal_le hp0 hp1
  have ⟨hLre, hLim⟩ := LVal_re_im p m hp0
  have ⟨hLre_ge, hLre_le, hLnorm_ge, hLne⟩ := LVal_bounds hp0 hp1 hm0 hm1
  have hns : Complex.normSq (LVal p m) = (LVal p m).re ^ 2 + s ^ 2 := by
    rw [Complex.normSq_apply, hLim]; ring
  have hns_ge : 1 / 2 ≤ Complex.normSq (LVal p m) := by
    have : 9 / 10 ≤ (LVal p m).re := by
      rw [hLre]; unfold eps0 at hm1; nlinarith
    rw [hns]; nlinarith
  have hns_le : Complex.normSq (LVal p m) ≤ 3 / 2 := by
    have : (LVal p m).re ≤ 11 / 10 := by
      rw [hLre]; unfold eps0 at hm1; nlinarith
    rw [hns]; nlinarith
  have hre_eq : (alphaVal p m).re = 2 * s ^ 2 / Complex.normSq (LVal p m) := by
    unfold alphaVal
    rw [Complex.div_re]
    simp [hLim, s]
    ring
  have him_eq : (alphaVal p m).im = 2 * s * (LVal p m).re / Complex.normSq (LVal p m) := by
    unfold alphaVal
    rw [Complex.div_im]
    simp [hLim, s]
  have h1 : 0 < (alphaVal p m).re := by rw [hre_eq]; positivity
  have h2 : (alphaVal p m).re ≤ 4 * s ^ 2 := by
    rw [hre_eq, div_le_iff₀ (by linarith)]
    nlinarith
  have h3 : s ≤ (alphaVal p m).im := by
    rw [him_eq, le_div_iff₀ (by linarith)]
    have : 9 / 10 ≤ (LVal p m).re := by rw [hLre]; unfold eps0 at hm1; nlinarith
    nlinarith
  have h4 : (alphaVal p m).im ≤ 3 * s := by
    rw [him_eq, div_le_iff₀ (by linarith)]
    have : (LVal p m).re ≤ 11 / 10 := by rw [hLre]; unfold eps0 at hm1; nlinarith
    have : 4 / 5 ≤ Complex.normSq (LVal p m) := by
      have h9 : 9 / 10 ≤ (LVal p m).re := by rw [hLre]; unfold eps0 at hm1; nlinarith
      rw [hns]; nlinarith
    nlinarith
  have h5 : ‖alphaVal p m‖ ≤ 4 * s := by
    unfold alphaVal
    rw [norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hs0.le]
    norm_num
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖LVal p m‖)]
    nlinarith
  exact ⟨h1, h2, h3, h4, h5⟩

lemma alphaVal_approx {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0) (hm0 : 0 < m) (hm1 : m ≤ eps0) :
    ‖alphaVal p m - (2 * Complex.I * (sVal p : ℂ) + 2 * (sVal p : ℂ) ^ 2)‖ ≤
      10 * (p + m) ^ ((3 : ℝ) / 2) ∧
    ‖alphaVal p m ^ 2 - (-4 * (sVal p : ℂ) ^ 2)‖ ≤ 50 * (p + m) ^ ((3 : ℝ) / 2) := by
  set s := sVal p
  have hs0 : 0 < s := sVal_pos hp0
  have hs1 : s ≤ 1 / 100 := sVal_le hp0 hp1
  have hp3 : p = 3 * s ^ 2 := p_eq_three_sVal_sq hp0
  have ⟨_, _, hLge, hLne⟩ := LVal_bounds hp0 hp1 hm0 hm1
  have hsp : s ≤ Real.sqrt (p + m) := by
    have : p / 3 ≤ p + m := by linarith
    exact Real.sqrt_le_sqrt this
  have hpm32 : (p + m) ^ ((3 : ℝ) / 2) = (p + m) * Real.sqrt (p + m) :=
    rpow_three_halves_eq (by linarith)
  have hs_pm : s * (p + m) ≤ (p + m) ^ ((3 : ℝ) / 2) := by
    rw [hpm32]
    nlinarith [mul_le_mul_of_nonneg_right hsp (by linarith : 0 ≤ p + m)]
  have hid1 : alphaVal p m - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2) =
      (2 * Complex.I * (s : ℂ)) *
        (-((s : ℂ) ^ 2) + (1 - Complex.I * (s : ℂ)) *
          ((5 * s ^ 2 / 12 - m / 36 : ℝ) : ℂ)) / LVal p m := by
    unfold alphaVal
    field_simp [hLne]
    rw [LVal_eq p m hp0]
    simp only [s, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have h1 : ‖alphaVal p m - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)‖ ≤
      10 * (p + m) ^ ((3 : ℝ) / 2) := by
    rw [hid1, norm_div, norm_mul]
    have hfac1 : ‖2 * Complex.I * (s : ℂ)‖ = 2 * s := by
      simp [norm_mul, Complex.norm_real, abs_of_pos hs0]
    have h1is : ‖(1 : ℂ) - Complex.I * (s : ℂ)‖ ≤ 2 := by
      calc ‖(1 : ℂ) - Complex.I * (s : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (s : ℂ)‖ := norm_sub_le _ _
      _ = 1 + s := by simp [norm_mul, Complex.norm_real, abs_of_pos hs0]
      _ ≤ 2 := by linarith
    have hreal : ‖((5 * s ^ 2 / 12 - m / 36 : ℝ) : ℂ)‖ ≤ s ^ 2 + m := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith
    have hfac2 : ‖-((s : ℂ) ^ 2) + (1 - Complex.I * (s : ℂ)) *
        ((5 * s ^ 2 / 12 - m / 36 : ℝ) : ℂ)‖ ≤ 2 * (p + m) := by
      calc ‖-((s : ℂ) ^ 2) + (1 - Complex.I * (s : ℂ)) * ((5 * s ^ 2 / 12 - m / 36 : ℝ) : ℂ)‖
          ≤ ‖-((s : ℂ) ^ 2)‖ + ‖(1 - Complex.I * (s : ℂ)) * ((5 * s ^ 2 / 12 - m / 36 : ℝ) : ℂ)‖ :=
            norm_add_le _ _
        _ = s ^ 2 + ‖(1 : ℂ) - Complex.I * (s : ℂ)‖ * ‖((5 * s ^ 2 / 12 - m / 36 : ℝ) : ℂ)‖ := by
            simp [norm_mul, norm_pow, Complex.norm_real, abs_of_pos hs0]
        _ ≤ s ^ 2 + 2 * (s ^ 2 + m) := by
            have := mul_le_mul h1is hreal (norm_nonneg _) (by norm_num)
            linarith
        _ ≤ 2 * (p + m) := by linarith
    rw [hfac1, div_le_iff₀ (by linarith : (0 : ℝ) < ‖LVal p m‖)]
    have hE0 : 0 ≤ (p + m) ^ ((3 : ℝ) / 2) := by positivity
    have hmul : 2 * s * ‖-((s : ℂ) ^ 2) + (1 - Complex.I * (s : ℂ)) *
        ((5 * s ^ 2 / 12 - m / 36 : ℝ) : ℂ)‖ ≤ 4 * s * (p + m) := by
      nlinarith
    nlinarith
  have h2 : ‖alphaVal p m ^ 2 - (-4 * (s : ℂ) ^ 2)‖ ≤ 50 * (p + m) ^ ((3 : ℝ) / 2) := by
    have ⟨_, _, _, _, ha_le⟩ := alphaVal_re_im hp0 hp1 hm0 hm1
    have hsub : alphaVal p m ^ 2 - (-4 * (s : ℂ) ^ 2) =
        (alphaVal p m - 2 * Complex.I * (s : ℂ)) * (alphaVal p m + 2 * Complex.I * (s : ℂ)) := by
      ring_nf; simp only [Complex.I_sq]; ring
    have hdiff : ‖alphaVal p m - 2 * Complex.I * (s : ℂ)‖ ≤ 3 * s ^ 2 + 10 * (p + m) ^ ((3 : ℝ) / 2) := by
      have : alphaVal p m - 2 * Complex.I * (s : ℂ) =
          (alphaVal p m - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)) + 2 * (s : ℂ) ^ 2 := by
        ring
      rw [this]
      calc ‖(alphaVal p m - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)) + 2 * (s : ℂ) ^ 2‖
          ≤ ‖alphaVal p m - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)‖ + ‖2 * (s : ℂ) ^ 2‖ :=
            norm_add_le _ _
        _ ≤ 10 * (p + m) ^ ((3 : ℝ) / 2) + 2 * s ^ 2 := by
            have h2s : ‖2 * (s : ℂ) ^ 2‖ = 2 * s ^ 2 := by
              simp [norm_mul, norm_pow, Complex.norm_real, abs_of_pos hs0]
            linarith
        _ ≤ 3 * s ^ 2 + 10 * (p + m) ^ ((3 : ℝ) / 2) := by nlinarith
    have hsum : ‖alphaVal p m + 2 * Complex.I * (s : ℂ)‖ ≤ 6 * s := by
      calc ‖alphaVal p m + 2 * Complex.I * (s : ℂ)‖
          ≤ ‖alphaVal p m‖ + ‖2 * Complex.I * (s : ℂ)‖ := norm_add_le _ _
        _ ≤ 4 * s + 2 * s := by
            have h2s : ‖2 * Complex.I * (s : ℂ)‖ = 2 * s := by
              simp [norm_mul, Complex.norm_real, abs_of_pos hs0]
            linarith
        _ = 6 * s := by ring
    rw [hsub, norm_mul]
    have hmul := mul_le_mul hdiff hsum (norm_nonneg _) (by positivity)
    have hs3 : 3 * s ^ 3 ≤ (p + m) ^ ((3 : ℝ) / 2) := by nlinarith
    have hE0 : 0 ≤ (p + m) ^ ((3 : ℝ) / 2) := by positivity
    nlinarith
  exact ⟨h1, h2⟩

lemma xParam_eq_cos_sq (p m t : ℝ) :
    OMA.S_mo_499712.xParam p m t =
      OMA.S_mo_499712.e2 p m - LVal p m * ((Real.cos t ^ 2 : ℝ) : ℂ) := by
  unfold OMA.S_mo_499712.xParam LVal
  have hsc : (Real.sin t : ℂ) ^ 2 = 1 - ((Real.cos t ^ 2 : ℝ) : ℂ) := by
    norm_cast
    linarith [Real.sin_sq_add_cos_sq t]
  rw [hsc]
  ring

lemma xParam_expanded (p m : ℝ) (hp : 0 < p) (t : ℝ) :
    let s := sVal p
    let v := Real.cos t ^ 2
    OMA.S_mo_499712.xParam p m t =
      (-(1 + v : ℝ) : ℂ) + Complex.I * (s : ℂ) * ((1 - v : ℝ) : ℂ) +
        (s : ℂ) ^ 2 * ((1 / 12 + 5 * v / 12 : ℝ) : ℂ) +
        (m : ℂ) * ((1 / 12 - v / 36 : ℝ) : ℂ) := by
  intro s v
  rw [xParam_eq_cos_sq, LVal_eq p m hp]
  have hp3 : (p : ℂ) = 3 * (s : ℂ) ^ 2 := by exact_mod_cast p_eq_three_sVal_sq hp
  unfold OMA.S_mo_499712.e2
  change -(1 - Complex.I * (s : ℂ) - (p : ℂ) / 36 - (m : ℂ) / 12) -
    (((1 - 5 * s ^ 2 / 12 + m / 36 : ℝ) : ℂ) + Complex.I * (s : ℂ)) * (v : ℂ) = _
  rw [hp3]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

lemma r4_sub_xParam (p m : ℝ) (hp : 0 < p) (t : ℝ) :
    let s := sVal p
    let v := Real.cos t ^ 2
    (r4Val p m : ℂ) - OMA.S_mo_499712.xParam p m t =
      ((2 + v : ℝ) : ℂ) - Complex.I * (s : ℂ) * ((1 - v : ℝ) : ℂ) +
        (s : ℂ) ^ 2 * ((-1 / 3 - 5 * v / 12 : ℝ) : ℂ) +
        (m : ℂ) * ((-1 / 9 + v / 36 : ℝ) : ℂ) := by
  intro s v
  rw [xParam_expanded p m hp]
  have hp3 : (p : ℂ) = 3 * (s : ℂ) ^ 2 := by exact_mod_cast p_eq_three_sVal_sq hp
  unfold r4Val
  change ((1 - p / 12 - m / 36 : ℝ) : ℂ) -
    ((-(1 + v : ℝ) : ℂ) + Complex.I * (s : ℂ) * ((1 - v : ℝ) : ℂ) +
      (s : ℂ) ^ 2 * ((1 / 12 + 5 * v / 12 : ℝ) : ℂ) +
      (m : ℂ) * ((1 / 12 - v / 36 : ℝ) : ℂ)) = _
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [hp3]
  ring

lemma e6_sub_xParam (p m : ℝ) (hp : 0 < p) (t : ℝ) :
    let s := sVal p
    let v := Real.cos t ^ 2
    OMA.S_mo_499712.e6 p m - OMA.S_mo_499712.xParam p m t =
      ((3 + v : ℝ) : ℂ) - Complex.I * (s : ℂ) * ((1 - v : ℝ) : ℂ) +
        (s : ℂ) ^ 2 * ((-1 / 4 - 5 * v / 12 : ℝ) : ℂ) +
        (m : ℂ) * ((-1 / 4 + v / 36 : ℝ) : ℂ) := by
  intro s v
  rw [xParam_expanded p m hp]
  have hp3 : (p : ℂ) = 3 * (s : ℂ) ^ 2 := by exact_mod_cast p_eq_three_sVal_sq hp
  unfold OMA.S_mo_499712.e6
  change 2 * (1 - (p : ℂ) / 36 - (m : ℂ) / 12) -
    ((-(1 + v : ℝ) : ℂ) + Complex.I * (s : ℂ) * ((1 - v : ℝ) : ℂ) +
      (s : ℂ) ^ 2 * ((1 / 12 + 5 * v / 12 : ℝ) : ℂ) +
      (m : ℂ) * ((1 / 12 - v / 36 : ℝ) : ℂ)) = _
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [hp3]
  ring

lemma kltPoly_factored {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0) (hm0 : 0 < m) (hm1 : m ≤ eps0)
    (t : ℝ) :
    let v := Real.cos t ^ 2
    let x := OMA.S_mo_499712.xParam p m t
    let r4 := (r4Val p m : ℂ)
    OMA.S_mo_499712.kltPoly p m t =
      LVal p m * (((v : ℝ) : ℂ) - alphaVal p m) * (OMA.S_mo_499712.e6 p m - x) *
        (r4 - x) ^ 2 * (1 + (m : ℂ) / (3 * (r4 - x) ^ 2)) := by
  intro v x r4
  have ⟨_, _, _, hLne⟩ := LVal_bounds hp0 hp1 hm0 hm1
  have hr4_ne : r4 - x ≠ 0 := by
    have hr := r4_sub_xParam p m hp0 t
    have hs1 : sVal p ≤ 1 / 100 := sVal_le hp0 hp1
    have hv0 : 0 ≤ v := sq_nonneg _
    have hv1 : v ≤ 1 := Real.cos_sq_le_one t
    have hre : 1 ≤ (r4 - x).re := by
      change 1 ≤ ((r4Val p m : ℂ) - OMA.S_mo_499712.xParam p m t).re
      rw [hr]
      have hs0 : 0 < sVal p := sVal_pos hp0
      have hs2 : sVal p ^ 2 ≤ 1 / 10000 := by nlinarith
      have hs_re : ((sVal p : ℂ) ^ 2).re = sVal p ^ 2 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have hs_im : ((sVal p : ℂ) ^ 2).im = 0 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_im]
      change 1 ≤ (((2 + v : ℝ) : ℂ) - Complex.I * (sVal p : ℂ) * ((1 - v : ℝ) : ℂ) +
        (sVal p : ℂ) ^ 2 * ((-1 / 3 - 5 * v / 12 : ℝ) : ℂ) +
        (m : ℂ) * ((-1 / 9 + v / 36 : ℝ) : ℂ)).re
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, hs_re, hs_im]
      unfold eps0 at hm1
      have h1 : -1 / 100 ≤ sVal p ^ 2 * (-1 / 3 - 5 * v / 12) := by nlinarith
      have h2 : -1 / 100 ≤ m * (-1 / 9 + v / 36) := by nlinarith
      linarith
    intro h0
    rw [h0] at hre
    norm_num at hre
  have h1 : x - OMA.S_mo_499712.e3 p m = -(LVal p m * (((v : ℝ) : ℂ) - alphaVal p m)) := by
    have hx := xParam_eq_cos_sq p m t
    have he23 : OMA.S_mo_499712.e2 p m - OMA.S_mo_499712.e3 p m = 2 * Complex.I * (sVal p : ℂ) := by
      unfold OMA.S_mo_499712.e2 OMA.S_mo_499712.e3 sVal
      ring
    unfold alphaVal
    change OMA.S_mo_499712.xParam p m t - OMA.S_mo_499712.e3 p m = _
    rw [hx]
    field_simp [hLne]
    linear_combination he23
  have h2 : (x - OMA.S_mo_499712.e4 p m) * (x - OMA.S_mo_499712.e5 p m) =
      (r4 - x) ^ 2 + (m : ℂ) / 3 := by
    have hsm : ((Real.sqrt (m / 3) : ℂ)) ^ 2 = (m : ℂ) / 3 := by
      norm_cast
      exact Real.sq_sqrt (by linarith)
    have h4 : OMA.S_mo_499712.e4 p m = r4 + Complex.I * (Real.sqrt (m / 3) : ℂ) := by
      unfold OMA.S_mo_499712.e4 r4 r4Val; push_cast; ring
    have h5 : OMA.S_mo_499712.e5 p m = r4 - Complex.I * (Real.sqrt (m / 3) : ℂ) := by
      unfold OMA.S_mo_499712.e5 r4 r4Val; push_cast; ring
    rw [h4, h5]
    have hmul : (x - (r4 + Complex.I * (Real.sqrt (m / 3) : ℂ))) *
        (x - (r4 - Complex.I * (Real.sqrt (m / 3) : ℂ))) =
        (r4 - x) ^ 2 - Complex.I ^ 2 * ((Real.sqrt (m / 3) : ℂ)) ^ 2 := by ring
    rw [hmul, Complex.I_sq, hsm]
    ring
  have h3 : (r4 - x) ^ 2 + (m : ℂ) / 3 = (r4 - x) ^ 2 * (1 + (m : ℂ) / (3 * (r4 - x) ^ 2)) := by
    field_simp [hr4_ne]
  unfold OMA.S_mo_499712.kltPoly
  change (x - OMA.S_mo_499712.e3 p m) * (x - OMA.S_mo_499712.e4 p m) *
      (x - OMA.S_mo_499712.e5 p m) * (x - OMA.S_mo_499712.e6 p m) = _
  rw [mul_assoc (x - OMA.S_mo_499712.e3 p m), h2, h3, h1]
  ring

lemma v_sub_alpha_slit {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0) (hm0 : 0 < m) (hm1 : m ≤ eps0)
    (t : ℝ) :
    ((Real.cos t ^ 2 : ℝ) : ℂ) - alphaVal p m ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  have ⟨_, _, him_ge, _, _⟩ := alphaVal_re_im hp0 hp1 hm0 hm1
  have hs0 : 0 < sVal p := sVal_pos hp0
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub]
  linarith

lemma sqrt_v_sub_alpha_im_le {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0)
    (hm0 : 0 < m) (hm1 : m ≤ eps0) (t : ℝ) :
    let z := (((Real.cos t ^ 2 : ℝ) : ℂ) - alphaVal p m) ^ ((1 : ℂ) / 2)
    0 < z.re ∧ |z.im| ≤ 2 * z.re := by
  intro z
  have hslit := v_sub_alpha_slit hp0 hp1 hm0 hm1 t
  have hz0 : ((Real.cos t ^ 2 : ℝ) : ℂ) - alphaVal p m ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hre_pos : 0 < z.re := cpow_half_re_pos hslit
  have hsq : z ^ 2 = ((Real.cos t ^ 2 : ℝ) : ℂ) - alphaVal p m := cpow_half_sq hz0
  have hre_sq : z.re ^ 2 - z.im ^ 2 = Real.cos t ^ 2 - (alphaVal p m).re := by
    have := congr_arg Complex.re hsq
    simp only [sq, Complex.mul_re, Complex.sub_re, Complex.ofReal_re] at this
    linarith
  have him_sq : 2 * z.re * z.im = -(alphaVal p m).im := by
    have := congr_arg Complex.im hsq
    simp [sq, Complex.mul_im] at this
    linarith
  have ⟨_, hare_le, haim_ge, _, _⟩ := alphaVal_re_im hp0 hp1 hm0 hm1
  have hs0 : 0 < sVal p := sVal_pos hp0
  have hs1 : sVal p ≤ 1 / 100 := sVal_le hp0 hp1
  have hneg : z.im < 0 := by nlinarith
  have habs : |z.im| ≤ 2 * z.re := by
    rw [abs_of_neg hneg]
    by_contra hgt
    push Not at hgt
    have h1 : 3 * z.re ^ 2 ≤ 4 * sVal p ^ 2 := by
      have hv0 : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
      nlinarith
    have h2 : z.im ^ 2 ≤ 16 * sVal p ^ 2 / 3 := by
      have hv0 : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
      nlinarith
    have h3 : (2 * z.re * (-z.im)) ^ 2 ≤ 4 * (4 * sVal p ^ 2 / 3) * (16 * sVal p ^ 2 / 3) := by
      have : (2 * z.re * (-z.im)) ^ 2 = 4 * z.re ^ 2 * z.im ^ 2 := by ring
      rw [this]
      nlinarith
    have h4 : sVal p ^ 2 ≤ (2 * z.re * (-z.im)) ^ 2 := by nlinarith
    nlinarith
  exact ⟨hre_pos, habs⟩

lemma factor_pert_bounds {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0) (hm0 : 0 < m) (hm1 : m ≤ eps0)
    (t : ℝ) :
    let v := Real.cos t ^ 2
    let x := OMA.S_mo_499712.xParam p m t
    let r4 := (r4Val p m : ℂ)
    ‖(OMA.S_mo_499712.e6 p m - x) / ((3 + v : ℝ) : ℂ) - 1‖ ≤ 1 / 40 ∧
    ‖(r4 - x) / ((2 + v : ℝ) : ℂ) - 1‖ ≤ 1 / 40 ∧
    ‖(m : ℂ) / (3 * (r4 - x) ^ 2)‖ ≤ 1 / 40 := by
  intro v x r4
  have hs0 : 0 < sVal p := sVal_pos hp0
  have hs1 : sVal p ≤ 1 / 100 := sVal_le hp0 hp1
  have hv0 : 0 ≤ v := sq_nonneg _
  have hv1 : v ≤ 1 := Real.cos_sq_le_one t
  unfold eps0 at hp1 hm1
  have he6 : ‖(OMA.S_mo_499712.e6 p m - x) / ((3 + v : ℝ) : ℂ) - 1‖ ≤ 1 / 40 := by
    have hne : ((3 + v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (3 + v : ℝ) ≠ 0)
    have hdiff : (OMA.S_mo_499712.e6 p m - x) / ((3 + v : ℝ) : ℂ) - 1 =
        (-Complex.I * (sVal p : ℂ) * ((1 - v : ℝ) : ℂ) +
          (sVal p : ℂ) ^ 2 * ((-1 / 4 - 5 * v / 12 : ℝ) : ℂ) +
          (m : ℂ) * ((-1 / 4 + v / 36 : ℝ) : ℂ)) / ((3 + v : ℝ) : ℂ) := by
      change (OMA.S_mo_499712.e6 p m - OMA.S_mo_499712.xParam p m t) / ((3 + v : ℝ) : ℂ) - 1 = _
      rw [e6_sub_xParam p m hp0 t]
      change (((3 + v : ℝ) : ℂ) - _ + _ + _) / ((3 + v : ℝ) : ℂ) - 1 = _
      field_simp [hne]
      ring
    rw [hdiff, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 3 + v)]
    have hnum : ‖-Complex.I * (sVal p : ℂ) * ((1 - v : ℝ) : ℂ) +
        (sVal p : ℂ) ^ 2 * ((-1 / 4 - 5 * v / 12 : ℝ) : ℂ) +
        (m : ℂ) * ((-1 / 4 + v / 36 : ℝ) : ℂ)‖ ≤ 3 / 40 := by
      have ha : ‖-Complex.I * (sVal p : ℂ) * ((1 - v : ℝ) : ℂ)‖ ≤ 1 / 100 := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg (by linarith)]
        nlinarith
      have hb : ‖(sVal p : ℂ) ^ 2 * ((-1 / 4 - 5 * v / 12 : ℝ) : ℂ)‖ ≤ 1 / 1000 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hs0.le, Real.norm_eq_abs]
        have : |-1 / 4 - 5 * v / 12| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        nlinarith
      have hc : ‖(m : ℂ) * ((-1 / 4 + v / 36 : ℝ) : ℂ)‖ ≤ 1 / 1000 := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hm0.le, Real.norm_eq_abs]
        have : |-1 / 4 + v / 36| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        nlinarith
      calc _ ≤ ‖-Complex.I * (sVal p : ℂ) * ((1 - v : ℝ) : ℂ) +
            (sVal p : ℂ) ^ 2 * ((-1 / 4 - 5 * v / 12 : ℝ) : ℂ)‖ +
            ‖(m : ℂ) * ((-1 / 4 + v / 36 : ℝ) : ℂ)‖ := norm_add_le _ _
        _ ≤ (‖-Complex.I * (sVal p : ℂ) * ((1 - v : ℝ) : ℂ)‖ +
            ‖(sVal p : ℂ) ^ 2 * ((-1 / 4 - 5 * v / 12 : ℝ) : ℂ)‖) +
            ‖(m : ℂ) * ((-1 / 4 + v / 36 : ℝ) : ℂ)‖ := by gcongr; exact norm_add_le _ _
        _ ≤ 3 / 40 := by linarith
    nlinarith
  have hr4 : ‖(r4 - x) / ((2 + v : ℝ) : ℂ) - 1‖ ≤ 1 / 40 := by
    have hne : ((2 + v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (2 + v : ℝ) ≠ 0)
    have hdiff : (r4 - x) / ((2 + v : ℝ) : ℂ) - 1 =
        (-Complex.I * (sVal p : ℂ) * ((1 - v : ℝ) : ℂ) +
          (sVal p : ℂ) ^ 2 * ((-1 / 3 - 5 * v / 12 : ℝ) : ℂ) +
          (m : ℂ) * ((-1 / 9 + v / 36 : ℝ) : ℂ)) / ((2 + v : ℝ) : ℂ) := by
      change ((r4Val p m : ℂ) - OMA.S_mo_499712.xParam p m t) / ((2 + v : ℝ) : ℂ) - 1 = _
      rw [r4_sub_xParam p m hp0 t]
      change (((2 + v : ℝ) : ℂ) - _ + _ + _) / ((2 + v : ℝ) : ℂ) - 1 = _
      field_simp [hne]
      ring
    rw [hdiff, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 + v)]
    have hnum : ‖-Complex.I * (sVal p : ℂ) * ((1 - v : ℝ) : ℂ) +
        (sVal p : ℂ) ^ 2 * ((-1 / 3 - 5 * v / 12 : ℝ) : ℂ) +
        (m : ℂ) * ((-1 / 9 + v / 36 : ℝ) : ℂ)‖ ≤ 2 / 40 := by
      have ha : ‖-Complex.I * (sVal p : ℂ) * ((1 - v : ℝ) : ℂ)‖ ≤ 1 / 100 := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg (by linarith)]
        nlinarith
      have hb : ‖(sVal p : ℂ) ^ 2 * ((-1 / 3 - 5 * v / 12 : ℝ) : ℂ)‖ ≤ 1 / 1000 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hs0.le, Real.norm_eq_abs]
        have : |-1 / 3 - 5 * v / 12| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        nlinarith
      have hc : ‖(m : ℂ) * ((-1 / 9 + v / 36 : ℝ) : ℂ)‖ ≤ 1 / 1000 := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hm0.le, Real.norm_eq_abs]
        have : |-1 / 9 + v / 36| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        nlinarith
      calc _ ≤ ‖-Complex.I * (sVal p : ℂ) * ((1 - v : ℝ) : ℂ) +
            (sVal p : ℂ) ^ 2 * ((-1 / 3 - 5 * v / 12 : ℝ) : ℂ)‖ +
            ‖(m : ℂ) * ((-1 / 9 + v / 36 : ℝ) : ℂ)‖ := norm_add_le _ _
        _ ≤ (‖-Complex.I * (sVal p : ℂ) * ((1 - v : ℝ) : ℂ)‖ +
            ‖(sVal p : ℂ) ^ 2 * ((-1 / 3 - 5 * v / 12 : ℝ) : ℂ)‖) +
            ‖(m : ℂ) * ((-1 / 9 + v / 36 : ℝ) : ℂ)‖ := by gcongr; exact norm_add_le _ _
        _ ≤ 2 / 40 := by linarith
    nlinarith
  have hm_bd : ‖(m : ℂ) / (3 * (r4 - x) ^ 2)‖ ≤ 1 / 40 := by
    have hr4_norm : (1 : ℝ) ≤ ‖r4 - x‖ := by
      have hge : (1 / 2 : ℝ) ≤ ‖(r4 - x) / ((2 + v : ℝ) : ℂ)‖ := by
        have := norm_one_add_ge_half (w := (r4 - x) / ((2 + v : ℝ) : ℂ) - 1) (by linarith)
        simpa using this
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hge
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 + v)] at hge
      linarith
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hm0.le]
    have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
    rw [h3]
    rw [div_le_iff₀ (by nlinarith : (0 : ℝ) < 3 * ‖r4 - x‖ ^ 2)]
    nlinarith
  exact ⟨he6, hr4, hm_bd⟩

/-- Exact smooth factor H(p, m, t) after extracting √(3 + cos² t) and (cos² t - α)^(1/2). -/
noncomputable def smoothH (p m t : ℝ) : ℂ :=
  let v := Real.cos t ^ 2
  let x := OMA.S_mo_499712.xParam p m t
  let r4 := (r4Val p m : ℂ)
  (3 * x ^ 3 - OMA.S_mo_499712.uParam p m * x) /
    (LVal p m ^ ((1 : ℂ) / 2) *
      ((OMA.S_mo_499712.e6 p m - x) / ((3 + v : ℝ) : ℂ)) ^ ((1 : ℂ) / 2) *
      (r4 - x) *
      (1 + (m : ℂ) / (3 * (r4 - x) ^ 2)) ^ ((1 : ℂ) / 2))

lemma kltPoly_cpow_half_eq {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0)
    (hm0 : 0 < m) (hm1 : m ≤ eps0) (t : ℝ) :
    let v := Real.cos t ^ 2
    let x := OMA.S_mo_499712.xParam p m t
    let r4 := (r4Val p m : ℂ)
    OMA.S_mo_499712.kltPoly p m t ^ ((1 : ℂ) / 2) =
      (Real.sqrt (3 + v) : ℂ) * (((v : ℝ) : ℂ) - alphaVal p m) ^ ((1 : ℂ) / 2) *
        LVal p m ^ ((1 : ℂ) / 2) *
        ((OMA.S_mo_499712.e6 p m - x) / ((3 + v : ℝ) : ℂ)) ^ ((1 : ℂ) / 2) *
        (r4 - x) *
        (1 + (m : ℂ) / (3 * (r4 - x) ^ 2)) ^ ((1 : ℂ) / 2) := by
  intro v x r4
  have ⟨_, hL40⟩ := LVal_sub_one_norm hp0 hp1 hm0 hm1
  have ⟨he6_40, hr4_40, hm_40⟩ := factor_pert_bounds hp0 hp1 hm0 hm1 t
  have hv0 : 0 ≤ v := sq_nonneg _
  have h3v_pos : (0 : ℝ) < 3 + v := by linarith
  have h2v_pos : (0 : ℝ) < 2 + v := by linarith
  set a1 := LVal p m ^ ((1 : ℂ) / 2)
  set a2 := ((OMA.S_mo_499712.e6 p m - x) / ((3 + v : ℝ) : ℂ)) ^ ((1 : ℂ) / 2)
  set a3 := (r4 - x) / ((2 + v : ℝ) : ℂ)
  set a4 := (1 + (m : ℂ) / (3 * (r4 - x) ^ 2)) ^ ((1 : ℂ) / 2)
  have ha1 : ‖a1 - 1‖ ≤ 1 / 40 := by
    have := norm_cpow_half_one_add_sub_one (w := LVal p m - 1) (by linarith)
    simpa [a1] using this.trans hL40
  have ha2 : ‖a2 - 1‖ ≤ 1 / 40 := by
    have := norm_cpow_half_one_add_sub_one
      (w := (OMA.S_mo_499712.e6 p m - x) / ((3 + v : ℝ) : ℂ) - 1) (by linarith)
    simpa [a2] using this.trans he6_40
  have ha3 : ‖a3 - 1‖ ≤ 1 / 40 := hr4_40
  have ha4 : ‖a4 - 1‖ ≤ 1 / 40 := by
    have := norm_cpow_half_one_add_sub_one
      (w := (m : ℂ) / (3 * (r4 - x) ^ 2)) (by linarith)
    simpa [a4] using this.trans hm_40
  have hprod_close : ‖a1 * a2 * a3 * a4 - 1‖ ≤ 1 / 5 := by
    have hnorm_le : ∀ u : ℂ, ‖u - 1‖ ≤ 1 / 40 → ‖u‖ ≤ 41 / 40 := fun u hu => by
      have := norm_sub_le (u - 1) (-1)
      simp only [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at this
      linarith
    have h12 : ‖a1 * a2 - 1‖ ≤ 9 / 160 := by
      have : a1 * a2 - 1 = (a1 - 1) * a2 + (a2 - 1) := by ring
      rw [this]
      calc ‖(a1 - 1) * a2 + (a2 - 1)‖ ≤ ‖(a1 - 1) * a2‖ + ‖a2 - 1‖ := norm_add_le _ _
      _ = ‖a1 - 1‖ * ‖a2‖ + ‖a2 - 1‖ := by rw [norm_mul]
      _ ≤ (1 / 40) * (41 / 40) + 1 / 40 := by
          have := mul_le_mul ha1 (hnorm_le a2 ha2) (norm_nonneg _) (by norm_num)
          linarith
      _ ≤ 9 / 160 := by norm_num
    have h34 : ‖a3 * a4 - 1‖ ≤ 9 / 160 := by
      have : a3 * a4 - 1 = (a3 - 1) * a4 + (a4 - 1) := by ring
      rw [this]
      calc ‖(a3 - 1) * a4 + (a4 - 1)‖ ≤ ‖(a3 - 1) * a4‖ + ‖a4 - 1‖ := norm_add_le _ _
      _ = ‖a3 - 1‖ * ‖a4‖ + ‖a4 - 1‖ := by rw [norm_mul]
      _ ≤ (1 / 40) * (41 / 40) + 1 / 40 := by
          have := mul_le_mul ha3 (hnorm_le a4 ha4) (norm_nonneg _) (by norm_num)
          linarith
      _ ≤ 9 / 160 := by norm_num
    have : a1 * a2 * a3 * a4 - 1 = (a1 * a2 - 1) * (a3 * a4 - 1) + (a1 * a2 - 1) + (a3 * a4 - 1) := by
      ring
    rw [this]
    calc _ ≤ ‖(a1 * a2 - 1) * (a3 * a4 - 1) + (a1 * a2 - 1)‖ + ‖a3 * a4 - 1‖ := norm_add_le _ _
    _ ≤ (‖(a1 * a2 - 1) * (a3 * a4 - 1)‖ + ‖a1 * a2 - 1‖) + ‖a3 * a4 - 1‖ := by
        gcongr; exact norm_add_le _ _
    _ = ‖a1 * a2 - 1‖ * ‖a3 * a4 - 1‖ + ‖a1 * a2 - 1‖ + ‖a3 * a4 - 1‖ := by rw [norm_mul]
    _ ≤ (9 / 160) * (9 / 160) + 9 / 160 + 9 / 160 := by
        have := mul_le_mul h12 h34 (norm_nonneg _) (by norm_num)
        linarith
    _ ≤ 1 / 5 := by norm_num
  set P := a1 * a2 * a3 * a4
  have hPre : 4 / 5 ≤ P.re := by
    have hre := Complex.abs_re_le_norm (P - 1)
    have : -(1 / 5 : ℝ) ≤ (P - 1).re := by linarith [neg_abs_le (P - 1).re]
    simp at this
    linarith
  have hPim : |P.im| ≤ 1 / 5 := by
    have him := Complex.abs_im_le_norm (P - 1)
    simp at him
    linarith
  set z := (((v : ℝ) : ℂ) - alphaVal p m) ^ ((1 : ℂ) / 2)
  have ⟨hzre, hzim⟩ := sqrt_v_sub_alpha_im_le hp0 hp1 hm0 hm1 t
  have hzP_re : 0 < (z * P).re := by
    rw [Complex.mul_re]
    have h1 : |z.im * P.im| ≤ (2 * z.re) * (1 / 5) := by
      rw [abs_mul]
      exact mul_le_mul hzim hPim (abs_nonneg _) (by linarith)
    have h2 : z.im * P.im ≤ 2 / 5 * z.re := by linarith [le_abs_self (z.im * P.im)]
    nlinarith
  set rhs := (Real.sqrt (3 + v) : ℂ) * z * a1 * a2 * (r4 - x) * a4
  have hrhs_eq : rhs = ((Real.sqrt (3 + v) * (2 + v) : ℝ) : ℂ) * (z * P) := by
    have h2v_ne : ((2 + v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2v_pos.ne'
    simp only [rhs, P, a3, Complex.ofReal_mul]
    field_simp [h2v_ne]
  have hrhs_re : 0 < rhs.re := by
    rw [hrhs_eq, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr h3v_pos) h2v_pos) hzP_re
  apply cpow_half_eq_of_sq _ hrhs_re
  have hL_ne : LVal p m ≠ 0 := (LVal_bounds hp0 hp1 hm0 hm1).2.2.2
  have hva_ne : ((v : ℝ) : ℂ) - alphaVal p m ≠ 0 :=
    Complex.slitPlane_ne_zero (v_sub_alpha_slit hp0 hp1 hm0 hm1 t)
  have he6_ne : (OMA.S_mo_499712.e6 p m - x) / ((3 + v : ℝ) : ℂ) ≠ 0 := by
    have := one_add_mem_slitPlane (w := (OMA.S_mo_499712.e6 p m - x) / ((3 + v : ℝ) : ℂ) - 1)
      (by linarith)
    simpa using Complex.slitPlane_ne_zero this
  have hm_ne : 1 + (m : ℂ) / (3 * (r4 - x) ^ 2) ≠ 0 :=
    Complex.slitPlane_ne_zero (one_add_mem_slitPlane (by linarith))
  have h3v_ne : ((3 + v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h3v_pos.ne'
  have hsq_sqrt : ((Real.sqrt (3 + v) : ℂ)) ^ 2 = ((3 + v : ℝ) : ℂ) := by
    norm_cast
    exact Real.sq_sqrt h3v_pos.le
  rw [kltPoly_factored hp0 hp1 hm0 hm1 t]
  change ((Real.sqrt (3 + v) : ℂ) * z * a1 * a2 * (r4 - x) * a4) ^ 2 = _
  have hmul_sq : ((Real.sqrt (3 + v) : ℂ) * z * a1 * a2 * (r4 - x) * a4) ^ 2 =
      ((Real.sqrt (3 + v) : ℂ)) ^ 2 * z ^ 2 * a1 ^ 2 * a2 ^ 2 * (r4 - x) ^ 2 * a4 ^ 2 := by
    ring
  rw [hmul_sq, hsq_sqrt, cpow_half_sq hva_ne, cpow_half_sq hL_ne, cpow_half_sq he6_ne,
    cpow_half_sq hm_ne]
  change ((3 + v : ℝ) : ℂ) * (((v : ℝ) : ℂ) - alphaVal p m) * LVal p m *
      ((OMA.S_mo_499712.e6 p m - x) / ((3 + v : ℝ) : ℂ)) * (r4 - x) ^ 2 *
      (1 + (m : ℂ) / (3 * (r4 - x) ^ 2)) =
    LVal p m * (((v : ℝ) : ℂ) - alphaVal p m) * (OMA.S_mo_499712.e6 p m - x) *
      (r4 - x) ^ 2 * (1 + (m : ℂ) / (3 * (r4 - x) ^ 2))
  field_simp [h3v_ne]

lemma kltIntegrand_eq_smoothH {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0)
    (hm0 : 0 < m) (hm1 : m ≤ eps0) (t : ℝ) :
    OMA.S_mo_499712.kltIntegrand p m t =
      (2 / (Real.sqrt 3 : ℂ)) * smoothH p m t /
        ((Real.sqrt (3 + Real.cos t ^ 2) : ℂ) *
          (((Real.cos t ^ 2 : ℝ) : ℂ) - alphaVal p m) ^ ((1 : ℂ) / 2)) := by
  unfold OMA.S_mo_499712.kltIntegrand smoothH
  dsimp only
  rw [kltPoly_cpow_half_eq hp0 hp1 hm0 hm1 t]
  rw [← mul_div_assoc, div_div]
  congr 1
  ring

lemma continuous_smoothH {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0)
    (hm0 : 0 < m) (hm1 : m ≤ eps0) :
    Continuous (smoothH p m) := by
  have hx_cont : Continuous (OMA.S_mo_499712.xParam p m) := by
    unfold OMA.S_mo_499712.xParam
    exact continuous_const.add
      (continuous_const.mul ((Complex.continuous_ofReal.comp Real.continuous_sin).pow 2))
  have h3v_cont : Continuous (fun t : ℝ => ((3 + Real.cos t ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.add (Real.continuous_cos.pow 2))
  have h3v_ne : ∀ t : ℝ, ((3 + Real.cos t ^ 2 : ℝ) : ℂ) ≠ 0 := fun t => by
    exact_mod_cast (by nlinarith [sq_nonneg (Real.cos t)] : (3 + Real.cos t ^ 2 : ℝ) ≠ 0)
  have hr4_ne : ∀ t : ℝ, (r4Val p m : ℂ) - OMA.S_mo_499712.xParam p m t ≠ 0 := fun t => by
    have ⟨_, hr4_40, _⟩ := factor_pert_bounds hp0 hp1 hm0 hm1 t
    have hge := norm_one_add_ge_half
      (w := ((r4Val p m : ℂ) - OMA.S_mo_499712.xParam p m t) /
        ((2 + Real.cos t ^ 2 : ℝ) : ℂ) - 1) (by linarith)
    rw [add_sub_cancel] at hge
    intro h0
    rw [h0, zero_div, norm_zero] at hge
    norm_num at hge
  have he6_slit : ∀ t : ℝ,
      (OMA.S_mo_499712.e6 p m - OMA.S_mo_499712.xParam p m t) /
        ((3 + Real.cos t ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane := fun t => by
    have ⟨he6_40, _, _⟩ := factor_pert_bounds hp0 hp1 hm0 hm1 t
    have h := one_add_mem_slitPlane
      (w := (OMA.S_mo_499712.e6 p m - OMA.S_mo_499712.xParam p m t) /
        ((3 + Real.cos t ^ 2 : ℝ) : ℂ) - 1) (by linarith)
    rwa [add_sub_cancel] at h
  have hm_slit : ∀ t : ℝ,
      1 + (m : ℂ) / (3 * ((r4Val p m : ℂ) - OMA.S_mo_499712.xParam p m t) ^ 2) ∈
        Complex.slitPlane := fun t => by
    have ⟨_, _, hm_40⟩ := factor_pert_bounds hp0 hp1 hm0 hm1 t
    exact one_add_mem_slitPlane (by linarith)
  have hL_ne : LVal p m ^ ((1 : ℂ) / 2) ≠ 0 := by
    have ⟨_, hL40⟩ := LVal_sub_one_norm hp0 hp1 hm0 hm1
    have ⟨_, hge, _, _⟩ := cpow_half_one_add_bounds (w := LVal p m - 1) (by linarith)
    rw [add_sub_cancel] at hge
    exact norm_pos_iff.mp (by linarith)
  unfold smoothH
  dsimp only
  refine Continuous.div ?_ ?_ ?_
  · exact (continuous_const.mul (hx_cont.pow 3)).sub (continuous_const.mul hx_cont)
  · have hc2 : Continuous (fun t : ℝ =>
        ((OMA.S_mo_499712.e6 p m - OMA.S_mo_499712.xParam p m t) /
          ((3 + Real.cos t ^ 2 : ℝ) : ℂ)) ^ ((1 : ℂ) / 2)) :=
      continuous_cpow_half ((continuous_const.sub hx_cont).div h3v_cont h3v_ne) he6_slit
    have hc4 : Continuous (fun t : ℝ =>
        (1 + (m : ℂ) / (3 * ((r4Val p m : ℂ) - OMA.S_mo_499712.xParam p m t) ^ 2)) ^
          ((1 : ℂ) / 2)) :=
      continuous_cpow_half
        (continuous_const.add (continuous_const.div
          (continuous_const.mul ((continuous_const.sub hx_cont).pow 2))
          (fun x => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hr4_ne x)))))
        hm_slit
    exact ((continuous_const.mul hc2).mul (continuous_const.sub hx_cont)).mul hc4
  · intro t
    have h2ne : ((OMA.S_mo_499712.e6 p m - OMA.S_mo_499712.xParam p m t) /
        ((3 + Real.cos t ^ 2 : ℝ) : ℂ)) ^ ((1 : ℂ) / 2) ≠ 0 := by
      have := cpow_half_re_pos (he6_slit t)
      intro h; rw [h] at this; norm_num at this
    have h4ne : (1 + (m : ℂ) / (3 * ((r4Val p m : ℂ) - OMA.S_mo_499712.xParam p m t) ^ 2)) ^
        ((1 : ℂ) / 2) ≠ 0 := by
      have := cpow_half_re_pos (hm_slit t)
      intro h; rw [h] at this; norm_num at this
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hL_ne h2ne) (hr4_ne t)) h4ne

/-! ### Section 3: Uniform jet expansion of smoothH(p, m, t) -/

structure Jet where
  c0 : ℂ
  c1 : ℂ
  c2 : ℂ
  cm : ℂ

namespace Jet

noncomputable def eval (s m : ℝ) (j : Jet) : ℂ :=
  j.c0 + Complex.I * (s : ℂ) * j.c1 + (s : ℂ) ^ 2 * j.c2 + (m : ℂ) * j.cm

def sub (a b : Jet) : Jet :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.cm - b.cm⟩

def smul (k : ℂ) (a : Jet) : Jet :=
  ⟨k * a.c0, k * a.c1, k * a.c2, k * a.cm⟩

def mul (a b : Jet) : Jet :=
  ⟨a.c0 * b.c0,
   a.c0 * b.c1 + a.c1 * b.c0,
   a.c0 * b.c2 + a.c2 * b.c0 - a.c1 * b.c1,
   a.c0 * b.cm + a.cm * b.c0⟩

def invUnit (a : Jet) : Jet :=
  ⟨1, -a.c1, -a.c2 - a.c1 ^ 2, -a.cm⟩

noncomputable def invSqrtUnit (a : Jet) : Jet :=
  ⟨1, -a.c1 / 2, -a.c2 / 2 - 3 * a.c1 ^ 2 / 8, -a.cm / 2⟩

def Bounded (j : Jet) (B : ℝ) : Prop :=
  ‖j.c0‖ ≤ B ∧ ‖j.c1‖ ≤ B ∧ ‖j.c2‖ ≤ B ∧ ‖j.cm‖ ≤ B

def Approx (s m : ℝ) (z : ℂ) (j : Jet) (K : ℝ) : Prop :=
  ‖z - j.eval s m‖ ≤ K * (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2)

lemma approx_mono {s m : ℝ} {z : ℂ} {j : Jet} {K K' : ℝ}
    (h : Approx s m z j K) (hK : K ≤ K') (hsum : 0 ≤ 3 * s ^ 2 + m) :
    Approx s m z j K' :=
  h.trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hsum _))

lemma monomial_bounds {s m : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 100)
    (hm0 : 0 < m) (hm1 : m ≤ eps0) :
    let E := (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2)
    s ^ 3 ≤ E ∧ s * m ≤ E ∧ s ^ 4 ≤ E ∧ s ^ 2 * m ≤ E ∧ m ^ 2 ≤ E := by
  intro E
  have hsum_pos : 0 < 3 * s ^ 2 + m := by positivity
  have hsum_le : 3 * s ^ 2 + m ≤ 1 := by unfold eps0 at hm1; nlinarith
  have hE : E = (3 * s ^ 2 + m) * Real.sqrt (3 * s ^ 2 + m) := rpow_three_halves_eq hsum_pos.le
  have hs_le_sq : s ≤ Real.sqrt (3 * s ^ 2 + m) := by
    calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs0.le).symm
    _ ≤ Real.sqrt (3 * s ^ 2 + m) := Real.sqrt_le_sqrt (by nlinarith)
  have hsum2_le : (3 * s ^ 2 + m) ^ 2 ≤ E := by
    rw [hE, sq]
    have h1 : 3 * s ^ 2 + m ≤ Real.sqrt (3 * s ^ 2 + m) := by
      have : (3 * s ^ 2 + m) ^ 2 ≤ 3 * s ^ 2 + m := by nlinarith
      calc 3 * s ^ 2 + m = Real.sqrt ((3 * s ^ 2 + m) ^ 2) :=
            (Real.sqrt_sq hsum_pos.le).symm
        _ ≤ Real.sqrt (3 * s ^ 2 + m) := Real.sqrt_le_sqrt this
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hE]; nlinarith
  · rw [hE]; nlinarith
  · have : s ^ 4 ≤ (3 * s ^ 2 + m) ^ 2 := by nlinarith
    linarith
  · have : s ^ 2 * m ≤ (3 * s ^ 2 + m) ^ 2 := by nlinarith
    linarith
  · have : m ^ 2 ≤ (3 * s ^ 2 + m) ^ 2 := by nlinarith
    linarith

lemma eval_norm_le {s m : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 100) (hm0 : 0 < m) (hm1 : m ≤ eps0)
    {j : Jet} {B : ℝ} (hB : j.Bounded B) :
    ‖j.eval s m‖ ≤ 2 * B := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) hB.1
  unfold eval
  have h1 : ‖Complex.I * (s : ℂ) * j.c1‖ ≤ s * B := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    exact mul_le_mul_of_nonneg_left hB.2.1 hs0.le
  have h2 : ‖(s : ℂ) ^ 2 * j.c2‖ ≤ s ^ 2 * B := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    exact mul_le_mul_of_nonneg_left hB.2.2.1 (sq_nonneg s)
  have h3 : ‖(m : ℂ) * j.cm‖ ≤ m * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm0.le]
    exact mul_le_mul_of_nonneg_left hB.2.2.2 hm0.le
  unfold eps0 at hm1
  calc ‖j.c0 + Complex.I * (s : ℂ) * j.c1 + (s : ℂ) ^ 2 * j.c2 + (m : ℂ) * j.cm‖
      ≤ ‖j.c0 + Complex.I * (s : ℂ) * j.c1 + (s : ℂ) ^ 2 * j.c2‖ + ‖(m : ℂ) * j.cm‖ :=
        norm_add_le _ _
    _ ≤ (‖j.c0 + Complex.I * (s : ℂ) * j.c1‖ + ‖(s : ℂ) ^ 2 * j.c2‖) + ‖(m : ℂ) * j.cm‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ((‖j.c0‖ + ‖Complex.I * (s : ℂ) * j.c1‖) + ‖(s : ℂ) ^ 2 * j.c2‖) + ‖(m : ℂ) * j.cm‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ B + s * B + s ^ 2 * B + m * B := by linarith [hB.1]
    _ ≤ 2 * B := by
        have hs2 : s ^ 2 ≤ 1 / 10000 := by nlinarith
        nlinarith

lemma approx_exact (s m : ℝ) (j : Jet) :
    Approx s m (j.eval s m) j 0 := by
  unfold Approx
  simp

lemma approx_sub {s m : ℝ} {z1 z2 : ℂ} {j1 j2 : Jet} {K1 K2 : ℝ}
    (h1 : Approx s m z1 j1 K1) (h2 : Approx s m z2 j2 K2) :
    Approx s m (z1 - z2) (j1.sub j2) (K1 + K2) := by
  unfold Approx at *
  have heq : z1 - z2 - (j1.sub j2).eval s m = (z1 - j1.eval s m) - (z2 - j2.eval s m) := by
    unfold sub eval; ring
  rw [heq]
  calc ‖(z1 - j1.eval s m) - (z2 - j2.eval s m)‖
      ≤ ‖z1 - j1.eval s m‖ + ‖z2 - j2.eval s m‖ := norm_sub_le _ _
    _ ≤ K1 * (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) + K2 * (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) := by
        linarith
    _ = (K1 + K2) * (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) := by ring

lemma approx_smul {s m : ℝ} {z : ℂ} {j : Jet} {K : ℝ} (k : ℂ)
    (h : Approx s m z j K) :
    Approx s m (k * z) (j.smul k) (‖k‖ * K) := by
  unfold Approx at *
  have heq : k * z - (j.smul k).eval s m = k * (z - j.eval s m) := by
    unfold smul eval; ring
  rw [heq, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg k)

lemma bounded_mul {a b : Jet} {Ba Bb : ℝ} (ha : a.Bounded Ba) (hb : b.Bounded Bb) :
    (a.mul b).Bounded (3 * Ba * Bb) := by
  have hBa : 0 ≤ Ba := le_trans (norm_nonneg _) ha.1
  have hBb : 0 ≤ Bb := le_trans (norm_nonneg _) hb.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mul, norm_mul]
    nlinarith [mul_le_mul ha.1 hb.1 (norm_nonneg _) hBa]
  · simp only [mul]
    calc ‖a.c0 * b.c1 + a.c1 * b.c0‖ ≤ ‖a.c0 * b.c1‖ + ‖a.c1 * b.c0‖ := norm_add_le _ _
    _ = ‖a.c0‖ * ‖b.c1‖ + ‖a.c1‖ * ‖b.c0‖ := by simp [norm_mul]
    _ ≤ Ba * Bb + Ba * Bb := by
        have h1 := mul_le_mul ha.1 hb.2.1 (norm_nonneg _) hBa
        have h2 := mul_le_mul ha.2.1 hb.1 (norm_nonneg _) hBa
        linarith
    _ ≤ 3 * Ba * Bb := by nlinarith
  · simp only [mul]
    calc ‖a.c0 * b.c2 + a.c2 * b.c0 - a.c1 * b.c1‖
        ≤ ‖a.c0 * b.c2 + a.c2 * b.c0‖ + ‖a.c1 * b.c1‖ := norm_sub_le _ _
      _ ≤ (‖a.c0 * b.c2‖ + ‖a.c2 * b.c0‖) + ‖a.c1 * b.c1‖ := by gcongr; exact norm_add_le _ _
      _ = ‖a.c0‖ * ‖b.c2‖ + ‖a.c2‖ * ‖b.c0‖ + ‖a.c1‖ * ‖b.c1‖ := by simp [norm_mul]
      _ ≤ Ba * Bb + Ba * Bb + Ba * Bb := by
          have h1 := mul_le_mul ha.1 hb.2.2.1 (norm_nonneg _) hBa
          have h2 := mul_le_mul ha.2.2.1 hb.1 (norm_nonneg _) hBa
          have h3 := mul_le_mul ha.2.1 hb.2.1 (norm_nonneg _) hBa
          linarith
      _ = 3 * Ba * Bb := by ring
  · simp only [mul]
    calc ‖a.c0 * b.cm + a.cm * b.c0‖ ≤ ‖a.c0 * b.cm‖ + ‖a.cm * b.c0‖ := norm_add_le _ _
    _ = ‖a.c0‖ * ‖b.cm‖ + ‖a.cm‖ * ‖b.c0‖ := by simp [norm_mul]
    _ ≤ Ba * Bb + Ba * Bb := by
        have h1 := mul_le_mul ha.1 hb.2.2.2 (norm_nonneg _) hBa
        have h2 := mul_le_mul ha.2.2.2 hb.1 (norm_nonneg _) hBa
        linarith
    _ ≤ 3 * Ba * Bb := by nlinarith

lemma approx_mul {s m : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 100) (hm0 : 0 < m) (hm1 : m ≤ eps0)
    {z1 z2 : ℂ} {j1 j2 : Jet} {B1 B2 K1 K2 : ℝ}
    (hb1 : j1.Bounded B1) (hb2 : j2.Bounded B2)
    (h1 : Approx s m z1 j1 K1) (h2 : Approx s m z2 j2 K2) :
    Approx s m (z1 * z2) (j1.mul j2) (2 * B2 * K1 + (2 * B1 + K1) * K2 + 8 * B1 * B2) := by
  set E := (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2)
  have hE_pos : 0 < E := Real.rpow_pos_of_pos (by positivity) _
  have hE_le1 : E ≤ 1 := by
    have hsum : 3 * s ^ 2 + m ≤ 1 := by unfold eps0 at hm1; nlinarith
    calc E ≤ (1 : ℝ) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hsum (by norm_num)
      _ = 1 := Real.one_rpow _
  have hB1 : 0 ≤ B1 := le_trans (norm_nonneg _) hb1.1
  have hB2 : 0 ≤ B2 := le_trans (norm_nonneg _) hb2.1
  have hK1 : 0 ≤ K1 := nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h1) hE_pos
  have hK2 : 0 ≤ K2 := nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h2) hE_pos
  have hz1_le : ‖z1‖ ≤ 2 * B1 + K1 := by
    unfold Approx at h1
    have := norm_sub_le (z1 - j1.eval s m) (-j1.eval s m)
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
    have hev1 := eval_norm_le hs0 hs1 hm0 hm1 hb1
    nlinarith
  have hev2 := eval_norm_le hs0 hs1 hm0 hm1 hb2
  have hpoly : ‖j1.eval s m * j2.eval s m - (j1.mul j2).eval s m‖ ≤ 8 * B1 * B2 * E := by
    have hrem : j1.eval s m * j2.eval s m - (j1.mul j2).eval s m =
        Complex.I * (s : ℂ) ^ 3 * (j1.c1 * j2.c2 + j1.c2 * j2.c1) +
        Complex.I * (s : ℂ) * (m : ℂ) * (j1.c1 * j2.cm + j1.cm * j2.c1) +
        (s : ℂ) ^ 4 * (j1.c2 * j2.c2) +
        (s : ℂ) ^ 2 * (m : ℂ) * (j1.c2 * j2.cm + j1.cm * j2.c2) +
        (m : ℂ) ^ 2 * (j1.cm * j2.cm) := by
      unfold eval mul
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [hrem]
    have ⟨hs3, hsm, hs4, hs2m, hm2⟩ := monomial_bounds hs0 hs1 hm0 hm1
    have ht1 : ‖Complex.I * (s : ℂ) ^ 3 * (j1.c1 * j2.c2 + j1.c2 * j2.c1)‖ ≤ 2 * B1 * B2 * E := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hs0.le]
      have hsum : ‖j1.c1 * j2.c2 + j1.c2 * j2.c1‖ ≤ 2 * B1 * B2 := by
        calc _ ≤ ‖j1.c1‖ * ‖j2.c2‖ + ‖j1.c2‖ * ‖j2.c1‖ := by
              simpa [norm_mul] using norm_add_le (j1.c1 * j2.c2) (j1.c2 * j2.c1)
        _ ≤ B1 * B2 + B1 * B2 := by
            have := mul_le_mul hb1.2.1 hb2.2.2.1 (norm_nonneg _) hB1
            have := mul_le_mul hb1.2.2.1 hb2.2.1 (norm_nonneg _) hB1
            linarith
        _ = 2 * B1 * B2 := by ring
      have := mul_le_mul hs3 hsum (norm_nonneg _) hE_pos.le
      linarith
    have ht2 : ‖Complex.I * (s : ℂ) * (m : ℂ) * (j1.c1 * j2.cm + j1.cm * j2.c1)‖ ≤
        2 * B1 * B2 * E := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg hm0.le]
      have hsum : ‖j1.c1 * j2.cm + j1.cm * j2.c1‖ ≤ 2 * B1 * B2 := by
        calc _ ≤ ‖j1.c1‖ * ‖j2.cm‖ + ‖j1.cm‖ * ‖j2.c1‖ := by
              simpa [norm_mul] using norm_add_le (j1.c1 * j2.cm) (j1.cm * j2.c1)
        _ ≤ B1 * B2 + B1 * B2 := by
            have := mul_le_mul hb1.2.1 hb2.2.2.2 (norm_nonneg _) hB1
            have := mul_le_mul hb1.2.2.2 hb2.2.1 (norm_nonneg _) hB1
            linarith
        _ = 2 * B1 * B2 := by ring
      have := mul_le_mul hsm hsum (norm_nonneg _) hE_pos.le
      linarith
    have ht3 : ‖(s : ℂ) ^ 4 * (j1.c2 * j2.c2)‖ ≤ B1 * B2 * E := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le, norm_mul]
      have hmul : ‖j1.c2‖ * ‖j2.c2‖ ≤ B1 * B2 :=
        mul_le_mul hb1.2.2.1 hb2.2.2.1 (norm_nonneg _) hB1
      have := mul_le_mul hs4 hmul (by positivity) hE_pos.le
      linarith
    have ht4 : ‖(s : ℂ) ^ 2 * (m : ℂ) * (j1.c2 * j2.cm + j1.cm * j2.c2)‖ ≤ 2 * B1 * B2 * E := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg hm0.le]
      have hsum : ‖j1.c2 * j2.cm + j1.cm * j2.c2‖ ≤ 2 * B1 * B2 := by
        calc _ ≤ ‖j1.c2‖ * ‖j2.cm‖ + ‖j1.cm‖ * ‖j2.c2‖ := by
              simpa [norm_mul] using norm_add_le (j1.c2 * j2.cm) (j1.cm * j2.c2)
        _ ≤ B1 * B2 + B1 * B2 := by
            have := mul_le_mul hb1.2.2.1 hb2.2.2.2 (norm_nonneg _) hB1
            have := mul_le_mul hb1.2.2.2 hb2.2.2.1 (norm_nonneg _) hB1
            linarith
        _ = 2 * B1 * B2 := by ring
      have := mul_le_mul hs2m hsum (norm_nonneg _) hE_pos.le
      linarith
    have ht5 : ‖(m : ℂ) ^ 2 * (j1.cm * j2.cm)‖ ≤ B1 * B2 * E := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hm0.le, norm_mul]
      have hmul : ‖j1.cm‖ * ‖j2.cm‖ ≤ B1 * B2 :=
        mul_le_mul hb1.2.2.2 hb2.2.2.2 (norm_nonneg _) hB1
      have := mul_le_mul hm2 hmul (by positivity) hE_pos.le
      linarith
    calc _ ≤ ‖Complex.I * (s : ℂ) ^ 3 * (j1.c1 * j2.c2 + j1.c2 * j2.c1) +
            Complex.I * (s : ℂ) * (m : ℂ) * (j1.c1 * j2.cm + j1.cm * j2.c1) +
            (s : ℂ) ^ 4 * (j1.c2 * j2.c2) +
            (s : ℂ) ^ 2 * (m : ℂ) * (j1.c2 * j2.cm + j1.cm * j2.c2)‖ +
            ‖(m : ℂ) ^ 2 * (j1.cm * j2.cm)‖ := norm_add_le _ _
      _ ≤ ‖Complex.I * (s : ℂ) ^ 3 * (j1.c1 * j2.c2 + j1.c2 * j2.c1) +
            Complex.I * (s : ℂ) * (m : ℂ) * (j1.c1 * j2.cm + j1.cm * j2.c1) +
            (s : ℂ) ^ 4 * (j1.c2 * j2.c2)‖ +
            ‖(s : ℂ) ^ 2 * (m : ℂ) * (j1.c2 * j2.cm + j1.cm * j2.c2)‖ +
            ‖(m : ℂ) ^ 2 * (j1.cm * j2.cm)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖Complex.I * (s : ℂ) ^ 3 * (j1.c1 * j2.c2 + j1.c2 * j2.c1) +
            Complex.I * (s : ℂ) * (m : ℂ) * (j1.c1 * j2.cm + j1.cm * j2.c1)‖ +
            ‖(s : ℂ) ^ 4 * (j1.c2 * j2.c2)‖ +
            ‖(s : ℂ) ^ 2 * (m : ℂ) * (j1.c2 * j2.cm + j1.cm * j2.c2)‖ +
            ‖(m : ℂ) ^ 2 * (j1.cm * j2.cm)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖Complex.I * (s : ℂ) ^ 3 * (j1.c1 * j2.c2 + j1.c2 * j2.c1)‖ +
            ‖Complex.I * (s : ℂ) * (m : ℂ) * (j1.c1 * j2.cm + j1.cm * j2.c1)‖ +
            ‖(s : ℂ) ^ 4 * (j1.c2 * j2.c2)‖ +
            ‖(s : ℂ) ^ 2 * (m : ℂ) * (j1.c2 * j2.cm + j1.cm * j2.c2)‖ +
            ‖(m : ℂ) ^ 2 * (j1.cm * j2.cm)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 8 * B1 * B2 * E := by linarith
  unfold Approx
  have hsplit : z1 * z2 - (j1.mul j2).eval s m =
      (z1 - j1.eval s m) * j2.eval s m + z1 * (z2 - j2.eval s m) +
      (j1.eval s m * j2.eval s m - (j1.mul j2).eval s m) := by ring
  rw [hsplit]
  calc _ ≤ ‖(z1 - j1.eval s m) * j2.eval s m + z1 * (z2 - j2.eval s m)‖ +
          ‖j1.eval s m * j2.eval s m - (j1.mul j2).eval s m‖ := norm_add_le _ _
    _ ≤ (‖(z1 - j1.eval s m) * j2.eval s m‖ + ‖z1 * (z2 - j2.eval s m)‖) +
          ‖j1.eval s m * j2.eval s m - (j1.mul j2).eval s m‖ := by gcongr; exact norm_add_le _ _
    _ = ‖z1 - j1.eval s m‖ * ‖j2.eval s m‖ + ‖z1‖ * ‖z2 - j2.eval s m‖ +
          ‖j1.eval s m * j2.eval s m - (j1.mul j2).eval s m‖ := by simp [norm_mul]
    _ ≤ (K1 * E) * (2 * B2) + (2 * B1 + K1) * (K2 * E) + 8 * B1 * B2 * E := by
        have ha := mul_le_mul h1 hev2 (norm_nonneg _) (by positivity)
        have hb := mul_le_mul hz1_le h2 (norm_nonneg _) (by positivity)
        linarith
    _ = (2 * B2 * K1 + (2 * B1 + K1) * K2 + 8 * B1 * B2) * E := by ring

lemma w_norm_cubed_le {s m : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 100) (hm0 : 0 < m) (hm1 : m ≤ eps0)
    {j : Jet} {B : ℝ} (hc0 : j.c0 = 1) (hB : j.Bounded B) :
    let w := j.eval s m - 1
    ‖w‖ ≤ 2 * B * Real.sqrt (3 * s ^ 2 + m) ∧
    ‖w‖ ^ 3 ≤ 8 * B ^ 3 * (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) := by
  intro w
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) hB.1
  have hsum_pos : 0 < 3 * s ^ 2 + m := by positivity
  have hs_le : s ≤ Real.sqrt (3 * s ^ 2 + m) := by
    calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs0.le).symm
    _ ≤ Real.sqrt (3 * s ^ 2 + m) := Real.sqrt_le_sqrt (by nlinarith)
  have hsum_le_sq : 3 * s ^ 2 + m ≤ Real.sqrt (3 * s ^ 2 + m) := by
    have h1 : 3 * s ^ 2 + m ≤ 1 := by unfold eps0 at hm1; nlinarith
    calc 3 * s ^ 2 + m = Real.sqrt ((3 * s ^ 2 + m) ^ 2) := (Real.sqrt_sq hsum_pos.le).symm
    _ ≤ Real.sqrt (3 * s ^ 2 + m) := Real.sqrt_le_sqrt (by nlinarith)
  have hw_eq : w = Complex.I * (s : ℂ) * j.c1 + (s : ℂ) ^ 2 * j.c2 + (m : ℂ) * j.cm := by
    simp only [w, eval, hc0]; ring
  have hw_le : ‖w‖ ≤ 2 * B * Real.sqrt (3 * s ^ 2 + m) := by
    rw [hw_eq]
    have h1 : ‖Complex.I * (s : ℂ) * j.c1‖ ≤ s * B := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      exact mul_le_mul_of_nonneg_left hB.2.1 hs0.le
    have h2 : ‖(s : ℂ) ^ 2 * j.c2‖ ≤ s ^ 2 * B := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      exact mul_le_mul_of_nonneg_left hB.2.2.1 (sq_nonneg s)
    have h3 : ‖(m : ℂ) * j.cm‖ ≤ m * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm0.le]
      exact mul_le_mul_of_nonneg_left hB.2.2.2 hm0.le
    calc _ ≤ ‖Complex.I * (s : ℂ) * j.c1 + (s : ℂ) ^ 2 * j.c2‖ + ‖(m : ℂ) * j.cm‖ :=
          norm_add_le _ _
      _ ≤ (‖Complex.I * (s : ℂ) * j.c1‖ + ‖(s : ℂ) ^ 2 * j.c2‖) + ‖(m : ℂ) * j.cm‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ (s + s ^ 2 + m) * B := by linarith
      _ ≤ (s + (3 * s ^ 2 + m)) * B := by nlinarith
      _ ≤ 2 * B * Real.sqrt (3 * s ^ 2 + m) := by nlinarith
  have hw3 : ‖w‖ ^ 3 ≤ 8 * B ^ 3 * (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) := by
    have h1 : ‖w‖ ^ 3 ≤ (2 * B * Real.sqrt (3 * s ^ 2 + m)) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) hw_le 3
    have hsq3 : Real.sqrt (3 * s ^ 2 + m) ^ 3 = (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) := by
      rw [rpow_three_halves_eq hsum_pos.le, pow_succ, sq, Real.mul_self_sqrt hsum_pos.le]
    calc ‖w‖ ^ 3 ≤ (2 * B * Real.sqrt (3 * s ^ 2 + m)) ^ 3 := h1
    _ = 8 * B ^ 3 * Real.sqrt (3 * s ^ 2 + m) ^ 3 := by ring
    _ = 8 * B ^ 3 * (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) := by rw [hsq3]
  exact ⟨hw_le, hw3⟩

lemma w_sq_approx {s m : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 100) (hm0 : 0 < m) (hm1 : m ≤ eps0)
    {j : Jet} {B : ℝ} (hc0 : j.c0 = 1) (hB : j.Bounded B) :
    ‖(j.eval s m - 1) ^ 2 - (-((s : ℂ) ^ 2) * j.c1 ^ 2)‖ ≤
      9 * B ^ 2 * (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) hB.1
  set E := (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2)
  have hE_pos : 0 < E := Real.rpow_pos_of_pos (by positivity) _
  have ⟨hs3, hsm, hs4, hs2m, hm2⟩ := monomial_bounds hs0 hs1 hm0 hm1
  have hid : (j.eval s m - 1) ^ 2 - (-((s : ℂ) ^ 2) * j.c1 ^ 2) =
      2 * Complex.I * (s : ℂ) ^ 3 * (j.c1 * j.c2) +
      2 * Complex.I * (s : ℂ) * (m : ℂ) * (j.c1 * j.cm) +
      (s : ℂ) ^ 4 * j.c2 ^ 2 +
      2 * (s : ℂ) ^ 2 * (m : ℂ) * (j.c2 * j.cm) +
      (m : ℂ) ^ 2 * j.cm ^ 2 := by
    simp only [eval, hc0]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hid]
  have h1 : ‖2 * Complex.I * (s : ℂ) ^ 3 * (j.c1 * j.c2)‖ ≤ 2 * B ^ 2 * E := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hs0.le, norm_mul]
    norm_num
    have hmul : ‖j.c1‖ * ‖j.c2‖ ≤ B ^ 2 := by
      rw [sq]; exact mul_le_mul hB.2.1 hB.2.2.1 (norm_nonneg _) hB0
    have := mul_le_mul hs3 hmul (by positivity) hE_pos.le
    linarith
  have h2 : ‖2 * Complex.I * (s : ℂ) * (m : ℂ) * (j.c1 * j.cm)‖ ≤ 2 * B ^ 2 * E := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg hm0.le, norm_mul]
    norm_num
    have hmul : ‖j.c1‖ * ‖j.cm‖ ≤ B ^ 2 := by
      rw [sq]; exact mul_le_mul hB.2.1 hB.2.2.2 (norm_nonneg _) hB0
    have := mul_le_mul hsm hmul (by positivity) hE_pos.le
    linarith
  have h3 : ‖(s : ℂ) ^ 4 * j.c2 ^ 2‖ ≤ B ^ 2 * E := by
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    have hmul : ‖j.c2‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB.2.2.1 2
    have := mul_le_mul hs4 hmul (by positivity) hE_pos.le
    linarith
  have h4 : ‖2 * (s : ℂ) ^ 2 * (m : ℂ) * (j.c2 * j.cm)‖ ≤ 2 * B ^ 2 * E := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg hm0.le, norm_mul]
    norm_num
    have hmul : ‖j.c2‖ * ‖j.cm‖ ≤ B ^ 2 := by
      rw [sq]; exact mul_le_mul hB.2.2.1 hB.2.2.2 (norm_nonneg _) hB0
    have := mul_le_mul hs2m hmul (by positivity) hE_pos.le
    linarith
  have h5 : ‖(m : ℂ) ^ 2 * j.cm ^ 2‖ ≤ B ^ 2 * E := by
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hm0.le]
    have hmul : ‖j.cm‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB.2.2.2 2
    have := mul_le_mul hm2 hmul (by positivity) hE_pos.le
    linarith
  calc _ ≤ ‖2 * Complex.I * (s : ℂ) ^ 3 * (j.c1 * j.c2) +
          2 * Complex.I * (s : ℂ) * (m : ℂ) * (j.c1 * j.cm) +
          (s : ℂ) ^ 4 * j.c2 ^ 2 +
          2 * (s : ℂ) ^ 2 * (m : ℂ) * (j.c2 * j.cm)‖ + ‖(m : ℂ) ^ 2 * j.cm ^ 2‖ := norm_add_le _ _
    _ ≤ ‖2 * Complex.I * (s : ℂ) ^ 3 * (j.c1 * j.c2) +
          2 * Complex.I * (s : ℂ) * (m : ℂ) * (j.c1 * j.cm) +
          (s : ℂ) ^ 4 * j.c2 ^ 2‖ + ‖2 * (s : ℂ) ^ 2 * (m : ℂ) * (j.c2 * j.cm)‖ +
          ‖(m : ℂ) ^ 2 * j.cm ^ 2‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖2 * Complex.I * (s : ℂ) ^ 3 * (j.c1 * j.c2) +
          2 * Complex.I * (s : ℂ) * (m : ℂ) * (j.c1 * j.cm)‖ +
          ‖(s : ℂ) ^ 4 * j.c2 ^ 2‖ + ‖2 * (s : ℂ) ^ 2 * (m : ℂ) * (j.c2 * j.cm)‖ +
          ‖(m : ℂ) ^ 2 * j.cm ^ 2‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖2 * Complex.I * (s : ℂ) ^ 3 * (j.c1 * j.c2)‖ +
          ‖2 * Complex.I * (s : ℂ) * (m : ℂ) * (j.c1 * j.cm)‖ +
          ‖(s : ℂ) ^ 4 * j.c2 ^ 2‖ + ‖2 * (s : ℂ) ^ 2 * (m : ℂ) * (j.c2 * j.cm)‖ +
          ‖(m : ℂ) ^ 2 * j.cm ^ 2‖ := by gcongr; exact norm_add_le _ _
    _ ≤ 9 * B ^ 2 * E := by nlinarith

lemma approx_invUnit {s m : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 100) (hm0 : 0 < m) (hm1 : m ≤ eps0)
    {j : Jet} {B : ℝ} (hc0 : j.c0 = 1) (hB : j.Bounded B) (hw : ‖j.eval s m - 1‖ ≤ 1 / 2) :
    Approx s m (j.eval s m)⁻¹ j.invUnit (16 * B ^ 3 + 9 * B ^ 2) := by
  set w := j.eval s m - 1
  have h1w : j.eval s m = 1 + w := by simp [w]
  have htay := norm_one_add_inv_taylor2 hw
  have ⟨_, hw3⟩ := w_norm_cubed_le hs0 hs1 hm0 hm1 hc0 hB
  have hw2 := w_sq_approx hs0 hs1 hm0 hm1 hc0 hB
  have hid : (1 - w + w ^ 2) - j.invUnit.eval s m = w ^ 2 - (-((s : ℂ) ^ 2) * j.c1 ^ 2) := by
    simp only [w, invUnit, eval, hc0]
    ring
  unfold Approx
  rw [h1w]
  have hsplit : (1 + w)⁻¹ - j.invUnit.eval s m =
      ((1 + w)⁻¹ - (1 - w + w ^ 2)) + ((1 - w + w ^ 2) - j.invUnit.eval s m) := by ring
  rw [hsplit]
  calc ‖((1 + w)⁻¹ - (1 - w + w ^ 2)) + ((1 - w + w ^ 2) - j.invUnit.eval s m)‖
      ≤ ‖(1 + w)⁻¹ - (1 - w + w ^ 2)‖ + ‖(1 - w + w ^ 2) - j.invUnit.eval s m‖ := norm_add_le _ _
    _ ≤ 2 * ‖w‖ ^ 3 + 9 * B ^ 2 * (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) := by rw [hid]; linarith
    _ ≤ (16 * B ^ 3 + 9 * B ^ 2) * (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) := by nlinarith

lemma approx_invSqrtUnit {s m : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 100)
    (hm0 : 0 < m) (hm1 : m ≤ eps0)
    {j : Jet} {B : ℝ} (hc0 : j.c0 = 1) (hB : j.Bounded B) (hw : ‖j.eval s m - 1‖ ≤ 1 / 2) :
    Approx s m ((j.eval s m) ^ ((1 : ℂ) / 2))⁻¹ j.invSqrtUnit (80 * B ^ 3 + 4 * B ^ 2) := by
  set w := j.eval s m - 1
  have h1w : j.eval s m = 1 + w := by simp [w]
  have htay := norm_cpow_half_one_add_inv_taylor2 hw
  have ⟨_, hw3⟩ := w_norm_cubed_le hs0 hs1 hm0 hm1 hc0 hB
  have hw2 := w_sq_approx hs0 hs1 hm0 hm1 hc0 hB
  have hid : (1 - w / 2 + 3 * w ^ 2 / 8) - j.invSqrtUnit.eval s m =
      (3 / 8 : ℂ) * (w ^ 2 - (-((s : ℂ) ^ 2) * j.c1 ^ 2)) := by
    simp only [w, invSqrtUnit, eval, hc0]
    ring
  unfold Approx
  rw [h1w]
  have hsplit : ((1 + w) ^ ((1 : ℂ) / 2))⁻¹ - j.invSqrtUnit.eval s m =
      (((1 + w) ^ ((1 : ℂ) / 2))⁻¹ - (1 - w / 2 + 3 * w ^ 2 / 8)) +
      ((1 - w / 2 + 3 * w ^ 2 / 8) - j.invSqrtUnit.eval s m) := by ring
  rw [hsplit]
  calc _ ≤ ‖((1 + w) ^ ((1 : ℂ) / 2))⁻¹ - (1 - w / 2 + 3 * w ^ 2 / 8)‖ +
          ‖(1 - w / 2 + 3 * w ^ 2 / 8) - j.invSqrtUnit.eval s m‖ := norm_add_le _ _
    _ ≤ 10 * ‖w‖ ^ 3 + (3 / 8) * (9 * B ^ 2 * (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2)) := by
        rw [hid, norm_mul]
        have h38 : ‖(3 / 8 : ℂ)‖ = 3 / 8 := by norm_num
        rw [h38]
        linarith
    _ ≤ (80 * B ^ 3 + 4 * B ^ 2) * (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) := by
        have hE0 : 0 ≤ (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) := by positivity
        nlinarith

end Jet

/-- Explicit rational jet coefficients H0, H1, H2, HmOverV, Hm as functions of v = cos² t. -/
noncomputable def H0 (v : ℝ) : ℝ := -3 * v - 3 * v ^ 2

noncomputable def H1 (v : ℝ) : ℝ := (9 + 15 * v - 9 * v ^ 2 - 3 * v ^ 3) / (3 + v)

noncomputable def H2 (v : ℝ) : ℝ :=
  (63 / 2 - 27 / 4 * v + 85 / 4 * v ^ 2 + 35 / 4 * v ^ 3 + 5 / 4 * v ^ 4) / (3 + v) ^ 2

noncomputable def HmOverV (v : ℝ) : ℝ :=
  (7 / 2 + 17 / 6 * v - 7 / 12 * v ^ 2 - 2 / 3 * v ^ 3 - 1 / 12 * v ^ 4) /
    ((2 + v) ^ 2 * (3 + v))

noncomputable def Hm (v : ℝ) : ℝ := v * HmOverV v

noncomputable def jX (v : ℝ) : Jet :=
  ⟨(-(1 + v : ℝ) : ℂ), ((1 - v : ℝ) : ℂ), ((1 / 12 + 5 * v / 12 : ℝ) : ℂ),
   ((1 / 12 - v / 36 : ℝ) : ℂ)⟩

noncomputable def jU : Jet := ⟨3, 0, -3 / 2, -1 / 2⟩

noncomputable def jL : Jet := ⟨1, 1, -5 / 12, 1 / 36⟩

noncomputable def jE6Norm (v : ℝ) : Jet :=
  ⟨1, ((-(1 - v) / (3 + v) : ℝ) : ℂ), (((-1 / 4 - 5 * v / 12) / (3 + v) : ℝ) : ℂ),
   (((-1 / 4 + v / 36) / (3 + v) : ℝ) : ℂ)⟩

noncomputable def jR4Norm (v : ℝ) : Jet :=
  ⟨1, ((-(1 - v) / (2 + v) : ℝ) : ℂ), (((-1 / 3 - 5 * v / 12) / (2 + v) : ℝ) : ℂ),
   (((-1 / 9 + v / 36) / (2 + v) : ℝ) : ℂ)⟩

noncomputable def jW3Corr (v : ℝ) : Jet :=
  ⟨1, 0, 0, ((1 / (3 * (2 + v) ^ 2) : ℝ) : ℂ)⟩

noncomputable def jA (v : ℝ) : Jet :=
  (((jX v).mul ((jX v).mul (jX v))).smul 3).sub (jU.mul (jX v))

noncomputable def jH (v : ℝ) : Jet :=
  ((jA v).mul jL.invSqrtUnit).mul
    (((jE6Norm v).invSqrtUnit.mul (((jR4Norm v).invUnit).smul (((2 + v : ℝ) : ℂ)⁻¹))).mul
      (jW3Corr v).invSqrtUnit)

lemma jH_eq_H (v : ℝ) (hv0 : 0 ≤ v) :
    (jH v).c0 = (H0 v : ℂ) ∧ (jH v).c1 = (H1 v : ℂ) ∧
    (jH v).c2 = (H2 v : ℂ) ∧ (jH v).cm = (Hm v : ℂ) := by
  have h2v : ((2 + v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (2 + v : ℝ) ≠ 0)
  have h3v : ((3 + v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (3 + v : ℝ) ≠ 0)
  have h2v' : (2 : ℂ) + (v : ℂ) ≠ 0 := by simpa using h2v
  have h3v' : (3 : ℂ) + (v : ℂ) ≠ 0 := by simpa using h3v
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [jH, jA, jX, jU, jL, jE6Norm, jR4Norm, jW3Corr, H0,
      Jet.mul, Jet.sub, Jet.smul, Jet.invUnit, Jet.invSqrtUnit]
    push_cast
    field_simp [h2v', h3v']
    ring
  · simp only [jH, jA, jX, jU, jL, jE6Norm, jR4Norm, jW3Corr, H1,
      Jet.mul, Jet.sub, Jet.smul, Jet.invUnit, Jet.invSqrtUnit]
    push_cast
    field_simp [h2v', h3v']
    ring
  · simp only [jH, jA, jX, jU, jL, jE6Norm, jR4Norm, jW3Corr, H2,
      Jet.mul, Jet.sub, Jet.smul, Jet.invUnit, Jet.invSqrtUnit]
    push_cast
    field_simp [h2v', h3v']
    ring
  · simp only [jH, jA, jX, jU, jL, jE6Norm, jR4Norm, jW3Corr, Hm, HmOverV,
      Jet.mul, Jet.sub, Jet.smul, Jet.invUnit, Jet.invSqrtUnit]
    push_cast
    field_simp [h2v', h3v']
    ring

lemma inv_cpow_half_one_add_lip {wA wB : ℂ} (hA : ‖wA‖ ≤ 1 / 40) (hB : ‖wB‖ ≤ 1 / 40) :
    ‖((1 + wA) ^ ((1 : ℂ) / 2))⁻¹ - ((1 + wB) ^ ((1 : ℂ) / 2))⁻¹‖ ≤ 3 / 2 * ‖wA - wB‖ := by
  set zA := (1 + wA) ^ ((1 : ℂ) / 2)
  set zB := (1 + wB) ^ ((1 : ℂ) / 2)
  have hA1 : ‖zA - 1‖ ≤ 1 / 40 :=
    (norm_cpow_half_one_add_sub_one (w := wA) (by linarith)).trans (by linarith)
  have hB1 : ‖zB - 1‖ ≤ 1 / 40 :=
    (norm_cpow_half_one_add_sub_one (w := wB) (by linarith)).trans (by linarith)
  have hAre' : 3 / 4 ≤ zA.re := by
    have := Complex.abs_re_le_norm (zA - 1)
    have : -(1 / 40 : ℝ) ≤ (zA - 1).re := by linarith [neg_abs_le (zA - 1).re]
    simp at this; linarith
  have hBre' : 3 / 4 ≤ zB.re := by
    have := Complex.abs_re_le_norm (zB - 1)
    have : -(1 / 40 : ℝ) ≤ (zB - 1).re := by linarith [neg_abs_le (zB - 1).re]
    simp at this; linarith
  have hAge' : 3 / 4 ≤ ‖zA‖ := by
    calc (3 / 4 : ℝ) ≤ zA.re := hAre'
    _ ≤ |zA.re| := le_abs_self _
    _ ≤ ‖zA‖ := Complex.abs_re_le_norm _
  have hBge' : 3 / 4 ≤ ‖zB‖ := by
    calc (3 / 4 : ℝ) ≤ zB.re := hBre'
    _ ≤ |zB.re| := le_abs_self _
    _ ≤ ‖zB‖ := Complex.abs_re_le_norm _
  have hABge' : 3 / 2 ≤ ‖zA + zB‖ := by
    calc (3 / 2 : ℝ) ≤ (zA + zB).re := by simp; linarith
    _ ≤ |(zA + zB).re| := le_abs_self _
    _ ≤ ‖zA + zB‖ := Complex.abs_re_le_norm _
  have hzA_ne : zA ≠ 0 := norm_pos_iff.mp (by linarith)
  have hzB_ne : zB ≠ 0 := norm_pos_iff.mp (by linarith)
  have hAB_ne : zA + zB ≠ 0 := norm_pos_iff.mp (by linarith)
  have hsqA : zA ^ 2 = 1 + wA :=
    cpow_half_sq (Complex.slitPlane_ne_zero (one_add_mem_slitPlane (by linarith)))
  have hsqB : zB ^ 2 = 1 + wB :=
    cpow_half_sq (Complex.slitPlane_ne_zero (one_add_mem_slitPlane (by linarith)))
  have hid : zA⁻¹ - zB⁻¹ = -(wA - wB) / (zA * zB * (zA + zB)) := by
    field_simp [hzA_ne, hzB_ne, hAB_ne]
    linear_combination hsqB - hsqA
  rw [hid, norm_div, norm_neg, norm_mul, norm_mul]
  have hAB1 : 9 / 16 ≤ ‖zA‖ * ‖zB‖ := by
    have := mul_le_mul hAge' hBge' (by norm_num) (by linarith)
    linarith
  have hden_ge' : 3 / 4 ≤ ‖zA‖ * ‖zB‖ * ‖zA + zB‖ := by
    have := mul_le_mul hAB1 hABge' (by norm_num) (by linarith)
    linarith
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖zA‖ * ‖zB‖ * ‖zA + zB‖)]
  have hmul := mul_le_mul_of_nonneg_left hden_ge' (by positivity : 0 ≤ 3 / 2 * ‖wA - wB‖)
  linarith [norm_nonneg (wA - wB)]

lemma W3_diff_w {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0) (hm0 : 0 < m) (hm1 : m ≤ eps0)
    (t : ℝ) :
    ‖(m : ℂ) / (3 * ((r4Val p m : ℂ) - OMA.S_mo_499712.xParam p m t) ^ 2) -
      (m : ℂ) / (3 * ((2 + Real.cos t ^ 2 : ℝ) : ℂ) ^ 2)‖ ≤
      10 * (3 * sVal p ^ 2 + m) ^ ((3 : ℝ) / 2) := by
  set s := sVal p
  set v := Real.cos t ^ 2
  have hs0 : 0 < s := sVal_pos hp0
  have hs1 : s ≤ 1 / 100 := sVal_le hp0 hp1
  have hv0 : 0 ≤ v := sq_nonneg _
  have hv1 : v ≤ 1 := Real.cos_sq_le_one t
  have ⟨_, hr4_40, _⟩ := factor_pert_bounds hp0 hp1 hm0 hm1 t
  set r := (r4Val p m : ℂ) - OMA.S_mo_499712.xParam p m t
  set r0 := ((2 + v : ℝ) : ℂ)
  have hr0_ne : r0 ≠ 0 := by simp only [r0]; exact_mod_cast (by linarith : (2 + v : ℝ) ≠ 0)
  have hr0_n : ‖r0‖ = 2 + v := by
    rw [show r0 = ((2 + v : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hr_ge : (1 : ℝ) ≤ ‖r‖ := by
    have := norm_one_add_ge_half (w := r / r0 - 1) (by linarith)
    have h1 : (1 / 2 : ℝ) ≤ ‖r / r0‖ := by simpa using this
    rw [norm_div, hr0_n, le_div_iff₀ (by linarith : (0 : ℝ) < 2 + v)] at h1
    linarith
  have hr_ne : r ≠ 0 := norm_pos_iff.mp (by linarith)
  have hr_sub : ‖r - r0‖ ≤ 2 * Real.sqrt (3 * s ^ 2 + m) := by
    have hr_eq : r - r0 = -Complex.I * (s : ℂ) * ((1 - v : ℝ) : ℂ) +
        (s : ℂ) ^ 2 * ((-1 / 3 - 5 * v / 12 : ℝ) : ℂ) +
        (m : ℂ) * ((-1 / 9 + v / 36 : ℝ) : ℂ) := by
      change ((r4Val p m : ℂ) - OMA.S_mo_499712.xParam p m t) - ((2 + v : ℝ) : ℂ) = _
      rw [r4_sub_xParam p m hp0 t]
      change (((2 + v : ℝ) : ℂ) - _ + _ + _) - ((2 + v : ℝ) : ℂ) = _
      ring
    rw [hr_eq]
    have ha : ‖-Complex.I * (s : ℂ) * ((1 - v : ℝ) : ℂ)‖ ≤ s := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg (by linarith)]
      nlinarith
    have hb : ‖(s : ℂ) ^ 2 * ((-1 / 3 - 5 * v / 12 : ℝ) : ℂ)‖ ≤ s ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hs0.le, Real.norm_eq_abs]
      have : |-1 / 3 - 5 * v / 12| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      nlinarith
    have hc : ‖(m : ℂ) * ((-1 / 9 + v / 36 : ℝ) : ℂ)‖ ≤ m := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hm0.le, Real.norm_eq_abs]
      have : |-1 / 9 + v / 36| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      nlinarith
    have hs_sq : s ≤ Real.sqrt (3 * s ^ 2 + m) := by
      calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs0.le).symm
      _ ≤ Real.sqrt (3 * s ^ 2 + m) := Real.sqrt_le_sqrt (by nlinarith)
    have hsum_sq : s ^ 2 + m ≤ Real.sqrt (3 * s ^ 2 + m) := by
      have hsum_le : 3 * s ^ 2 + m ≤ 1 := by unfold eps0 at hm1; nlinarith
      have : 3 * s ^ 2 + m ≤ Real.sqrt (3 * s ^ 2 + m) := by
        calc 3 * s ^ 2 + m = Real.sqrt ((3 * s ^ 2 + m) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (3 * s ^ 2 + m) := Real.sqrt_le_sqrt (by nlinarith)
      nlinarith
    calc _ ≤ ‖-Complex.I * (s : ℂ) * ((1 - v : ℝ) : ℂ) +
          (s : ℂ) ^ 2 * ((-1 / 3 - 5 * v / 12 : ℝ) : ℂ)‖ +
          ‖(m : ℂ) * ((-1 / 9 + v / 36 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ (‖-Complex.I * (s : ℂ) * ((1 - v : ℝ) : ℂ)‖ +
          ‖(s : ℂ) ^ 2 * ((-1 / 3 - 5 * v / 12 : ℝ) : ℂ)‖) +
          ‖(m : ℂ) * ((-1 / 9 + v / 36 : ℝ) : ℂ)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 2 * Real.sqrt (3 * s ^ 2 + m) := by linarith
  have hr0_ge : (2 : ℝ) ≤ ‖r0‖ := by linarith
  have hr0_le : ‖r0‖ ≤ 3 := by linarith
  have hr_le : ‖r‖ ≤ 4 := by
    have h2 : Real.sqrt (3 * s ^ 2 + m) ≤ 1 / 2 := by
      unfold eps0 at hm1
      calc Real.sqrt (3 * s ^ 2 + m) ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have := norm_sub_le (r - r0) (-r0)
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
    linarith
  have hdiff_id : (m : ℂ) / (3 * r ^ 2) - (m : ℂ) / (3 * r0 ^ 2) =
      (m : ℂ) * (r0 - r) * (r0 + r) / (3 * r ^ 2 * r0 ^ 2) := by
    field_simp [hr_ne, hr0_ne]
    ring
  change ‖(m : ℂ) / (3 * r ^ 2) - (m : ℂ) / (3 * r0 ^ 2)‖ ≤ _
  rw [hdiff_id, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hm0.le]
  have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  have hsum_r : ‖r0 + r‖ ≤ 7 := by
    calc ‖r0 + r‖ ≤ ‖r0‖ + ‖r‖ := norm_add_le _ _
    _ ≤ 7 := by linarith
  have hr2_ge : (1 : ℝ) ≤ ‖r‖ ^ 2 := by nlinarith
  have hr02_ge : (4 : ℝ) ≤ ‖r0‖ ^ 2 := by nlinarith
  have hden_ge : (12 : ℝ) ≤ ‖(3 : ℂ)‖ * ‖r‖ ^ 2 * ‖r0‖ ^ 2 := by rw [h3]; nlinarith
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖(3 : ℂ)‖ * ‖r‖ ^ 2 * ‖r0‖ ^ 2)]
  have hnum_le : m * ‖r0 - r‖ * ‖r0 + r‖ ≤ 14 * m * Real.sqrt (3 * s ^ 2 + m) := by
    have hsym : ‖r0 - r‖ = ‖r - r0‖ := norm_sub_rev r0 r
    rw [hsym]
    have := mul_le_mul hr_sub hsum_r (norm_nonneg _) (by positivity)
    nlinarith
  have hm_E : m * Real.sqrt (3 * s ^ 2 + m) ≤ (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) := by
    rw [rpow_three_halves_eq (by positivity)]
    nlinarith [Real.sqrt_nonneg (3 * s ^ 2 + m)]
  have hE0 : 0 ≤ (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) := by positivity
  have h120 : 120 * (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) ≤
      10 * (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) * (‖(3 : ℂ)‖ * ‖r‖ ^ 2 * ‖r0‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_left hden_ge (by positivity : 0 ≤ 10 * (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2))
    linarith
  linarith

lemma W3_inv_approx {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0) (hm0 : 0 < m) (hm1 : m ≤ eps0)
    (t : ℝ) :
    Jet.Approx (sVal p) m
      ((1 + (m : ℂ) / (3 * ((r4Val p m : ℂ) - OMA.S_mo_499712.xParam p m t) ^ 2)) ^ ((1 : ℂ) / 2))⁻¹
      (jW3Corr (Real.cos t ^ 2)).invSqrtUnit 100 := by
  set s := sVal p
  set v := Real.cos t ^ 2
  have hs0 : 0 < s := sVal_pos hp0
  have hs1 : s ≤ 1 / 100 := sVal_le hp0 hp1
  have hv0 : 0 ≤ v := sq_nonneg _
  have ⟨_, _, hm_40⟩ := factor_pert_bounds hp0 hp1 hm0 hm1 t
  have hb_jW3 : (jW3Corr v).Bounded 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [jW3Corr]
    · simp [jW3Corr]
    · simp [jW3Corr]
    · simp only [jW3Corr, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by nlinarith)]
      nlinarith
  set wA := (m : ℂ) / (3 * ((r4Val p m : ℂ) - OMA.S_mo_499712.xParam p m t) ^ 2)
  set wB := (m : ℂ) / (3 * ((2 + v : ℝ) : ℂ) ^ 2)
  have hB_eval : (jW3Corr v).eval s m = 1 + wB := by
    unfold jW3Corr Jet.eval wB; simp only [Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_add]; ring
  have hwB_le : ‖wB‖ ≤ 1 / 40 := by
    simp only [wB]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hm0.le, Real.norm_of_nonneg (by linarith)]
    have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
    rw [h3, div_le_iff₀ (by nlinarith)]
    unfold eps0 at hm1; nlinarith
  have hbase := Jet.approx_invSqrtUnit hs0 hs1 hm0 hm1 rfl hb_jW3 (by
    rw [hB_eval]; simp only [add_sub_cancel_left]; linarith)
  have hdiff_w : ‖wA - wB‖ ≤ 10 * (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) :=
    W3_diff_w hp0 hp1 hm0 hm1 t
  have hdiff_inv : ‖((1 + wA) ^ ((1 : ℂ) / 2))⁻¹ - ((1 + wB) ^ ((1 : ℂ) / 2))⁻¹‖ ≤
      15 * (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) := by
    have hlip := inv_cpow_half_one_add_lip hm_40 hwB_le
    linarith
  unfold Jet.Approx at *
  rw [hB_eval] at hbase
  have hsplit : ((1 + wA) ^ ((1 : ℂ) / 2))⁻¹ - (jW3Corr v).invSqrtUnit.eval s m =
      (((1 + wA) ^ ((1 : ℂ) / 2))⁻¹ - ((1 + wB) ^ ((1 : ℂ) / 2))⁻¹) +
      (((1 + wB) ^ ((1 : ℂ) / 2))⁻¹ - (jW3Corr v).invSqrtUnit.eval s m) := by ring
  rw [hsplit]
  have hE0 : 0 ≤ (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) := by positivity
  calc _ ≤ ‖((1 + wA) ^ ((1 : ℂ) / 2))⁻¹ - ((1 + wB) ^ ((1 : ℂ) / 2))⁻¹‖ +
          ‖((1 + wB) ^ ((1 : ℂ) / 2))⁻¹ - (jW3Corr v).invSqrtUnit.eval s m‖ := norm_add_le _ _
    _ ≤ 15 * (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) +
          (80 * 1 ^ 3 + 4 * 1 ^ 2) * (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) := by linarith
    _ ≤ 100 * (3 * s ^ 2 + m) ^ ((3 : ℝ) / 2) := by linarith

lemma smoothH_approx {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0) (hm0 : 0 < m) (hm1 : m ≤ eps0)
    (t : ℝ) :
    let s := sVal p
    let v := Real.cos t ^ 2
    ‖smoothH p m t -
      ((H0 v : ℂ) + Complex.I * (s : ℂ) * (H1 v : ℂ) +
        (s : ℂ) ^ 2 * (H2 v : ℂ) + (m : ℂ) * (Hm v : ℂ))‖ ≤
      10 ^ 13 * (p + m) ^ ((3 : ℝ) / 2) := by
  intro s v
  have hs0 : 0 < s := sVal_pos hp0
  have hs1 : s ≤ 1 / 100 := sVal_le hp0 hp1
  have hp3 : p = 3 * s ^ 2 := p_eq_three_sVal_sq hp0
  have hsum0 : 0 ≤ 3 * s ^ 2 + m := by positivity
  have hv0 : 0 ≤ v := sq_nonneg _
  have hv1 : v ≤ 1 := Real.cos_sq_le_one t
  have ⟨_, hL40⟩ := LVal_sub_one_norm hp0 hp1 hm0 hm1
  have ⟨he6_40, hr4_40, _⟩ := factor_pert_bounds hp0 hp1 hm0 hm1 t
  have hb_jX : (jX v).Bounded 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · simp only [jX, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_le]; constructor <;> linarith
  have hb_jU : jU.Bounded 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> · simp only [jU]; norm_num
  have hb_jL : jL.Bounded 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> · simp only [jL]; norm_num
  have hb_jE6 : (jE6Norm v).Bounded 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [jE6Norm]
    · simp only [jE6Norm, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_le]; constructor <;> [rw [le_div_iff₀ (by linarith)]; rw [div_le_iff₀ (by linarith)]] <;> linarith
    · simp only [jE6Norm, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_le]; constructor <;> [rw [le_div_iff₀ (by linarith)]; rw [div_le_iff₀ (by linarith)]] <;> linarith
    · simp only [jE6Norm, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_le]; constructor <;> [rw [le_div_iff₀ (by linarith)]; rw [div_le_iff₀ (by linarith)]] <;> linarith
  have hb_jR4 : (jR4Norm v).Bounded 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [jR4Norm]
    · simp only [jR4Norm, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_le]; constructor <;> [rw [le_div_iff₀ (by linarith)]; rw [div_le_iff₀ (by linarith)]] <;> linarith
    · simp only [jR4Norm, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_le]; constructor <;> [rw [le_div_iff₀ (by linarith)]; rw [div_le_iff₀ (by linarith)]] <;> linarith
    · simp only [jR4Norm, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_le]; constructor <;> [rw [le_div_iff₀ (by linarith)]; rw [div_le_iff₀ (by linarith)]] <;> linarith
  have hb_jW3 : (jW3Corr v).Bounded 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [jW3Corr]
    · simp [jW3Corr]
    · simp [jW3Corr]
    · simp only [jW3Corr, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by nlinarith)]
      nlinarith
  have hX_eval : (jX v).eval s m = OMA.S_mo_499712.xParam p m t := by
    rw [xParam_expanded p m hp0 t]; rfl
  have hU_eval : jU.eval s m = OMA.S_mo_499712.uParam p m := by
    unfold jU Jet.eval OMA.S_mo_499712.uParam
    have hp3c : (p : ℂ) = 3 * (s : ℂ) ^ 2 := by exact_mod_cast hp3
    rw [hp3c]; ring
  have hL_eval : jL.eval s m = LVal p m := by
    rw [LVal_eq p m hp0]; unfold jL Jet.eval; push_cast; ring
  have hE6_eval : (jE6Norm v).eval s m =
      (OMA.S_mo_499712.e6 p m - OMA.S_mo_499712.xParam p m t) / ((3 + v : ℝ) : ℂ) := by
    rw [e6_sub_xParam p m hp0 t]
    have h3v : (3 : ℂ) + (v : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (3 + v : ℝ) ≠ 0)
    change 1 + Complex.I * (s : ℂ) * ((-(1 - v) / (3 + v) : ℝ) : ℂ) +
        (s : ℂ) ^ 2 * (((-1 / 4 - 5 * v / 12) / (3 + v) : ℝ) : ℂ) +
        (m : ℂ) * (((-1 / 4 + v / 36) / (3 + v) : ℝ) : ℂ) =
      (((3 + v : ℝ) : ℂ) - Complex.I * (s : ℂ) * ((1 - v : ℝ) : ℂ) +
        (s : ℂ) ^ 2 * ((-1 / 4 - 5 * v / 12 : ℝ) : ℂ) +
        (m : ℂ) * ((-1 / 4 + v / 36 : ℝ) : ℂ)) / ((3 + v : ℝ) : ℂ)
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp [h3v]
    ring
  have hR4_eval : (jR4Norm v).eval s m =
      ((r4Val p m : ℂ) - OMA.S_mo_499712.xParam p m t) / ((2 + v : ℝ) : ℂ) := by
    rw [r4_sub_xParam p m hp0 t]
    have h2v : (2 : ℂ) + (v : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (2 + v : ℝ) ≠ 0)
    change 1 + Complex.I * (s : ℂ) * ((-(1 - v) / (2 + v) : ℝ) : ℂ) +
        (s : ℂ) ^ 2 * (((-1 / 3 - 5 * v / 12) / (2 + v) : ℝ) : ℂ) +
        (m : ℂ) * (((-1 / 9 + v / 36) / (2 + v) : ℝ) : ℂ) =
      (((2 + v : ℝ) : ℂ) - Complex.I * (s : ℂ) * ((1 - v : ℝ) : ℂ) +
        (s : ℂ) ^ 2 * ((-1 / 3 - 5 * v / 12 : ℝ) : ℂ) +
        (m : ℂ) * ((-1 / 9 + v / 36 : ℝ) : ℂ)) / ((2 + v : ℝ) : ℂ)
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp [h2v]
    ring
  have hX_ap : Jet.Approx s m (OMA.S_mo_499712.xParam p m t) (jX v) 0 := by
    rw [← hX_eval]; exact Jet.approx_exact s m (jX v)
  have hU_ap : Jet.Approx s m (OMA.S_mo_499712.uParam p m) jU 0 := by
    rw [← hU_eval]; exact Jet.approx_exact s m jU
  have hX2_ap := Jet.approx_mono (Jet.approx_mul hs0 hs1 hm0 hm1 hb_jX hb_jX hX_ap hX_ap)
    (by norm_num : _ ≤ (100 : ℝ)) hsum0
  have hb_X2 := Jet.bounded_mul hb_jX hb_jX
  have hX3_ap := Jet.approx_mono (Jet.approx_mul hs0 hs1 hm0 hm1 hb_jX hb_X2 hX_ap hX2_ap)
    (by norm_num : _ ≤ (1000 : ℝ)) hsum0
  have hb_X3 := Jet.bounded_mul hb_jX hb_X2
  have h3X3_ap := Jet.approx_mono (Jet.approx_smul (3 : ℂ) hX3_ap)
    (by norm_num : ‖(3 : ℂ)‖ * 1000 ≤ (3000 : ℝ)) hsum0
  have hUX_ap := Jet.approx_mono (Jet.approx_mul hs0 hs1 hm0 hm1 hb_jU hb_jX hU_ap hX_ap)
    (by norm_num : _ ≤ (100 : ℝ)) hsum0
  have hb_UX := Jet.bounded_mul hb_jU hb_jX
  have hA_ap := Jet.approx_mono (Jet.approx_sub h3X3_ap hUX_ap)
    (by norm_num : (3000 : ℝ) + 100 ≤ 4000) hsum0
  have hA_eq : (3 : ℂ) * (OMA.S_mo_499712.xParam p m t *
      (OMA.S_mo_499712.xParam p m t * OMA.S_mo_499712.xParam p m t)) -
      OMA.S_mo_499712.uParam p m * OMA.S_mo_499712.xParam p m t =
      3 * OMA.S_mo_499712.xParam p m t ^ 3 -
      OMA.S_mo_499712.uParam p m * OMA.S_mo_499712.xParam p m t := by ring
  rw [hA_eq] at hA_ap
  have hb_jA : (jA v).Bounded 250 := by
    have h3 : (((jX v).mul ((jX v).mul (jX v))).smul 3).Bounded 216 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Jet.smul, norm_mul]; norm_num; linarith [hb_X3.1]
      · simp only [Jet.smul, norm_mul]; norm_num; linarith [hb_X3.2.1]
      · simp only [Jet.smul, norm_mul]; norm_num; linarith [hb_X3.2.2.1]
      · simp only [Jet.smul, norm_mul]; norm_num; linarith [hb_X3.2.2.2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc ‖(jA v).c0‖ ≤ _ := norm_sub_le _ _
      _ ≤ 216 + 18 := by linarith [h3.1, hb_UX.1]
      _ ≤ 250 := by norm_num
    · calc ‖(jA v).c1‖ ≤ _ := norm_sub_le _ _
      _ ≤ 216 + 18 := by linarith [h3.2.1, hb_UX.2.1]
      _ ≤ 250 := by norm_num
    · calc ‖(jA v).c2‖ ≤ _ := norm_sub_le _ _
      _ ≤ 216 + 18 := by linarith [h3.2.2.1, hb_UX.2.2.1]
      _ ≤ 250 := by norm_num
    · calc ‖(jA v).cm‖ ≤ _ := norm_sub_le _ _
      _ ≤ 216 + 18 := by linarith [h3.2.2.2, hb_UX.2.2.2]
      _ ≤ 250 := by norm_num
  have hL_inv_ap := Jet.approx_mono
    (Jet.approx_invSqrtUnit hs0 hs1 hm0 hm1 rfl hb_jL (by rw [hL_eval]; linarith))
    (by norm_num : _ ≤ (100 : ℝ)) hsum0
  rw [hL_eval] at hL_inv_ap
  have hb_L_inv : jL.invSqrtUnit.Bounded 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> · simp only [jL, Jet.invSqrtUnit]; norm_num
  have hE6_inv_ap := Jet.approx_mono
    (Jet.approx_invSqrtUnit hs0 hs1 hm0 hm1 rfl hb_jE6 (by rw [hE6_eval]; linarith))
    (by norm_num : _ ≤ (100 : ℝ)) hsum0
  rw [hE6_eval] at hE6_inv_ap
  have hb_E6_inv : (jE6Norm v).invSqrtUnit.Bounded 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Jet.invSqrtUnit]
    · simp only [Jet.invSqrtUnit, norm_div, norm_neg]; norm_num; linarith [hb_jE6.2.1]
    · simp only [Jet.invSqrtUnit]
      calc ‖-(jE6Norm v).c2 / 2 - 3 * (jE6Norm v).c1 ^ 2 / 8‖
          ≤ ‖-(jE6Norm v).c2 / 2‖ + ‖3 * (jE6Norm v).c1 ^ 2 / 8‖ := norm_sub_le _ _
        _ = ‖(jE6Norm v).c2‖ / 2 + 3 * ‖(jE6Norm v).c1‖ ^ 2 / 8 := by simp [norm_pow]
        _ ≤ 1 / 2 + 3 * 1 ^ 2 / 8 := by
            have h1 : ‖(jE6Norm v).c1‖ ^ 2 ≤ 1 ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hb_jE6.2.1 2
            linarith [hb_jE6.2.2.1]
        _ ≤ 2 := by norm_num
    · simp only [Jet.invSqrtUnit, norm_div, norm_neg]; norm_num; linarith [hb_jE6.2.2.2]
  have hR4_inv_ap0 := Jet.approx_mono
    (Jet.approx_invUnit hs0 hs1 hm0 hm1 rfl hb_jR4 (by rw [hR4_eval]; linarith))
    (by norm_num : _ ≤ (100 : ℝ)) hsum0
  rw [hR4_eval] at hR4_inv_ap0
  have h2vi : ‖(((2 + v : ℝ) : ℂ)⁻¹)‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [inv_le_one₀ (by linarith)]; linarith
  have hR4_inv_ap := Jet.approx_mono (Jet.approx_smul (((2 + v : ℝ) : ℂ)⁻¹) hR4_inv_ap0)
    (by linarith : _ ≤ (100 : ℝ)) hsum0
  have hR4_inv_eq : (((2 + v : ℝ) : ℂ)⁻¹) *
      (((r4Val p m : ℂ) - OMA.S_mo_499712.xParam p m t) / ((2 + v : ℝ) : ℂ))⁻¹ =
      ((r4Val p m : ℂ) - OMA.S_mo_499712.xParam p m t)⁻¹ := by
    have h2v : ((2 + v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (2 + v : ℝ) ≠ 0)
    rw [inv_div]
    field_simp [h2v]
  rw [hR4_inv_eq] at hR4_inv_ap
  have hb_R4_inv : ((jR4Norm v).invUnit.smul (((2 + v : ℝ) : ℂ)⁻¹)).Bounded 2 := by
    have hb_u : (jR4Norm v).invUnit.Bounded 2 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [Jet.invUnit]
      · simp only [Jet.invUnit, norm_neg]; linarith [hb_jR4.2.1]
      · simp only [Jet.invUnit]
        calc ‖-(jR4Norm v).c2 - (jR4Norm v).c1 ^ 2‖
            ≤ ‖-(jR4Norm v).c2‖ + ‖(jR4Norm v).c1 ^ 2‖ := norm_sub_le _ _
          _ = ‖(jR4Norm v).c2‖ + ‖(jR4Norm v).c1‖ ^ 2 := by simp [norm_pow]
          _ ≤ 1 + 1 ^ 2 := by
              have h1 : ‖(jR4Norm v).c1‖ ^ 2 ≤ 1 ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hb_jR4.2.1 2
              linarith [hb_jR4.2.2.1]
          _ = 2 := by norm_num
      · simp only [Jet.invUnit, norm_neg]; linarith [hb_jR4.2.2.2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Jet.smul, norm_mul]; nlinarith [hb_u.1, norm_nonneg (jR4Norm v).invUnit.c0]
    · simp only [Jet.smul, norm_mul]; nlinarith [hb_u.2.1, norm_nonneg (jR4Norm v).invUnit.c1]
    · simp only [Jet.smul, norm_mul]; nlinarith [hb_u.2.2.1, norm_nonneg (jR4Norm v).invUnit.c2]
    · simp only [Jet.smul, norm_mul]; nlinarith [hb_u.2.2.2, norm_nonneg (jR4Norm v).invUnit.cm]
  have hW3_inv_ap := W3_inv_approx hp0 hp1 hm0 hm1 t
  have hb_W3_inv : (jW3Corr v).invSqrtUnit.Bounded 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Jet.invSqrtUnit]
    · simp [jW3Corr, Jet.invSqrtUnit]
    · simp [jW3Corr, Jet.invSqrtUnit]
    · simp only [Jet.invSqrtUnit, norm_div, norm_neg]; norm_num; linarith [hb_jW3.2.2.2]
  have h12_ap := Jet.approx_mono (Jet.approx_mul hs0 hs1 hm0 hm1 hb_jA hb_L_inv hA_ap hL_inv_ap)
    (by norm_num : _ ≤ (500000 : ℝ)) hsum0
  have hb_12 := Jet.bounded_mul hb_jA hb_L_inv
  have h34_ap := Jet.approx_mono
    (Jet.approx_mul hs0 hs1 hm0 hm1 hb_E6_inv hb_R4_inv hE6_inv_ap hR4_inv_ap)
    (by norm_num : _ ≤ (20000 : ℝ)) hsum0
  have hb_34 := Jet.bounded_mul hb_E6_inv hb_R4_inv
  have h345_ap := Jet.approx_mono
    (Jet.approx_mul hs0 hs1 hm0 hm1 hb_34 hb_W3_inv h34_ap hW3_inv_ap)
    (by norm_num : _ ≤ (3000000 : ℝ)) hsum0
  have hb_345 := Jet.bounded_mul hb_34 hb_W3_inv
  have hAll_ap := Jet.approx_mono
    (Jet.approx_mul hs0 hs1 hm0 hm1 hb_12 hb_345 h12_ap h345_ap)
    (by norm_num : _ ≤ (10 ^ 13 : ℝ)) hsum0
  have hprod_eq : ((3 * OMA.S_mo_499712.xParam p m t ^ 3 -
      OMA.S_mo_499712.uParam p m * OMA.S_mo_499712.xParam p m t) *
      (LVal p m ^ ((1 : ℂ) / 2))⁻¹) *
      ((((OMA.S_mo_499712.e6 p m - OMA.S_mo_499712.xParam p m t) / ((3 + v : ℝ) : ℂ)) ^
        ((1 : ℂ) / 2))⁻¹ *
        ((r4Val p m : ℂ) - OMA.S_mo_499712.xParam p m t)⁻¹ *
        ((1 + (m : ℂ) / (3 * ((r4Val p m : ℂ) - OMA.S_mo_499712.xParam p m t) ^ 2)) ^
          ((1 : ℂ) / 2))⁻¹) = smoothH p m t := by
    have hdiv : ∀ a b c d e : ℂ, a * b⁻¹ * (c⁻¹ * d⁻¹ * e⁻¹) = a / (b * c * d * e) := by
      intro a b c d e
      rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
      ring
    unfold smoothH
    dsimp only
    exact hdiv _ _ _ _ _
  have ⟨hc0, hc1, hc2, hcm⟩ := jH_eq_H v hv0
  have hev_eq : (jH v).eval s m =
      (H0 v : ℂ) + Complex.I * (s : ℂ) * (H1 v : ℂ) +
      (s : ℂ) ^ 2 * (H2 v : ℂ) + (m : ℂ) * (Hm v : ℂ) := by
    unfold Jet.eval
    rw [hc0, hc1, hc2, hcm]
  unfold Jet.Approx at hAll_ap
  change ‖_ - (jH v).eval s m‖ ≤ _ at hAll_ap
  rw [hprod_eq, hev_eq, ← hp3] at hAll_ap
  exact hAll_ap

/-! ### Section 4: Singular kernel bound and FTC evaluation of J0, J2, J4 -/

lemma norm_sqrt_v_sub_alpha_ge {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0)
    (hm0 : 0 < m) (hm1 : m ≤ eps0) (t : ℝ) :
    (1 / 2 : ℝ) * Real.sqrt (Real.cos t ^ 2 + sVal p) ≤
      ‖(((Real.cos t ^ 2 : ℝ) : ℂ) - alphaVal p m) ^ ((1 : ℂ) / 2)‖ := by
  set s := sVal p
  set v := Real.cos t ^ 2
  have hs0 : 0 < s := sVal_pos hp0
  have hs1 : s ≤ 1 / 100 := sVal_le hp0 hp1
  have hv0 : 0 ≤ v := sq_nonneg _
  have ⟨_, hare_le, haim_ge, _, _⟩ := alphaVal_re_im hp0 hp1 hm0 hm1
  rw [norm_cpow_half]
  have h1 : (1 / 4 : ℝ) * (v + s) ≤ ‖((v : ℝ) : ℂ) - alphaVal p m‖ := by
    have him_le : s ≤ ‖((v : ℝ) : ℂ) - alphaVal p m‖ := by
      have := Complex.abs_im_le_norm (((v : ℝ) : ℂ) - alphaVal p m)
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at this
      linarith [le_abs_self (alphaVal p m).im]
    by_cases hbig : 2 * (alphaVal p m).re ≤ v
    · have hre_le : v / 2 ≤ ‖((v : ℝ) : ℂ) - alphaVal p m‖ := by
        have := Complex.abs_re_le_norm (((v : ℝ) : ℂ) - alphaVal p m)
        simp only [Complex.sub_re, Complex.ofReal_re] at this
        linarith [le_abs_self (v - (alphaVal p m).re)]
      linarith
    · push Not at hbig
      nlinarith
  calc (1 / 2 : ℝ) * Real.sqrt (v + s)
      = Real.sqrt ((1 / 4 : ℝ) * (v + s)) := by
        rw [Real.sqrt_mul (by norm_num),
          show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt ‖((v : ℝ) : ℂ) - alphaVal p m‖ := Real.sqrt_le_sqrt h1

lemma continuous_sqrt_v_sub_alpha {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0)
    (hm0 : 0 < m) (hm1 : m ≤ eps0) :
    Continuous (fun t : ℝ => (((Real.cos t ^ 2 : ℝ) : ℂ) - alphaVal p m) ^ ((1 : ℂ) / 2)) :=
  continuous_cpow_half
    ((Complex.continuous_ofReal.comp (Real.continuous_cos.pow 2)).sub continuous_const)
    (v_sub_alpha_slit hp0 hp1 hm0 hm1)

lemma sqrt_v_sub_alpha_ne_zero {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0)
    (hm0 : 0 < m) (hm1 : m ≤ eps0) (t : ℝ) :
    (((Real.cos t ^ 2 : ℝ) : ℂ) - alphaVal p m) ^ ((1 : ℂ) / 2) ≠ 0 := by
  have := cpow_half_re_pos (v_sub_alpha_slit hp0 hp1 hm0 hm1 t)
  intro h; rw [h] at this; norm_num at this

lemma integral_inv_norm_sqrt_le {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0)
    (hm0 : 0 < m) (hm1 : m ≤ eps0) :
    ∫ t in (0 : ℝ)..(Real.pi / 2),
      ‖(((Real.cos t ^ 2 : ℝ) : ℂ) - alphaVal p m) ^ ((1 : ℂ) / 2)‖⁻¹ ≤
      20 * (1 + |Real.log p|) := by
  set s := sVal p
  have hs0 : 0 < s := sVal_pos hp0
  have hs1 : s ≤ 1 / 100 := sVal_le hp0 hp1
  have hpi0 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      ‖(((Real.cos t ^ 2 : ℝ) : ℂ) - alphaVal p m) ^ ((1 : ℂ) / 2)‖⁻¹ ≤
        8 / (Real.pi / 2 - t + Real.sqrt s) := by
    intro t ht
    have hge := norm_sqrt_v_sub_alpha_ge hp0 hp1 hm0 hm1 t
    have hcos_ge : (1 / 2 : ℝ) * (Real.pi / 2 - t) ≤ Real.cos t := by
      have hu0 : 0 ≤ Real.pi / 2 - t := by linarith [ht.2]
      have hu1 : Real.pi / 2 - t ≤ Real.pi / 2 := by linarith [ht.1]
      have hsin := Real.mul_le_sin hu0 hu1
      rw [Real.sin_pi_div_two_sub] at hsin
      have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
        rw [le_div_iff₀ Real.pi_pos]
        linarith [Real.pi_lt_four]
      nlinarith
    have hsq_ge : (1 / 4 : ℝ) * (Real.pi / 2 - t + Real.sqrt s) ≤
        Real.sqrt (Real.cos t ^ 2 + s) := by
      have hu0 : 0 ≤ Real.pi / 2 - t := by linarith [ht.2]
      have hrt : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
      have hsq : ((1 / 4 : ℝ) * (Real.pi / 2 - t + Real.sqrt s)) ^ 2 ≤ Real.cos t ^ 2 + s := by
        have h1 : (1 / 4 : ℝ) * (Real.pi / 2 - t) ^ 2 ≤ Real.cos t ^ 2 := by nlinarith
        have h2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0.le
        nlinarith [sq_nonneg ((Real.pi / 2 - t) - Real.sqrt s)]
      calc (1 / 4 : ℝ) * (Real.pi / 2 - t + Real.sqrt s)
          = Real.sqrt (((1 / 4 : ℝ) * (Real.pi / 2 - t + Real.sqrt s)) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (Real.cos t ^ 2 + s) := Real.sqrt_le_sqrt hsq
    have hpos_den : 0 < Real.pi / 2 - t + Real.sqrt s := by
      linarith [ht.2, Real.sqrt_pos.mpr hs0]
    have hnorm_ge : (1 / 8 : ℝ) * (Real.pi / 2 - t + Real.sqrt s) ≤
        ‖(((Real.cos t ^ 2 : ℝ) : ℂ) - alphaVal p m) ^ ((1 : ℂ) / 2)‖ := by linarith
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hpos_den]
    linarith
  have hcont_l : ContinuousOn (fun t : ℝ =>
      ‖(((Real.cos t ^ 2 : ℝ) : ℂ) - alphaVal p m) ^ ((1 : ℂ) / 2)‖⁻¹)
      (Set.uIcc 0 (Real.pi / 2)) :=
    ((continuous_sqrt_v_sub_alpha hp0 hp1 hm0 hm1).norm.continuousOn).inv₀
      (fun t _ => norm_ne_zero_iff.mpr (sqrt_v_sub_alpha_ne_zero hp0 hp1 hm0 hm1 t))
  have hcont_r : ContinuousOn (fun t : ℝ => 8 / (Real.pi / 2 - t + Real.sqrt s))
      (Set.uIcc 0 (Real.pi / 2)) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
    intro t ht
    rw [Set.uIcc_of_le hpi0] at ht
    linarith [ht.2, Real.sqrt_pos.mpr hs0]
  have hle := intervalIntegral.integral_mono_on hpi0 (hcont_l.intervalIntegrable (μ := volume))
    (hcont_r.intervalIntegrable (μ := volume)) hpt
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x : ℝ => -8 * Real.log (Real.pi / 2 - x + Real.sqrt s))
        (8 / (Real.pi / 2 - t + Real.sqrt s)) t := by
    intro t ht
    rw [Set.uIcc_of_le hpi0] at ht
    have hpos : Real.pi / 2 - t + Real.sqrt s ≠ 0 := by
      linarith [ht.2, Real.sqrt_pos.mpr hs0]
    have h1 : HasDerivAt (fun x : ℝ => Real.pi / 2 - x + Real.sqrt s) (-1) t :=
      hasDerivAt_eq
        (((hasDerivAt_const t (Real.pi / 2)).sub (hasDerivAt_id t)).add
          (hasDerivAt_const t (Real.sqrt s)))
        (fun _ => rfl) (by norm_num)
    refine hasDerivAt_eq ((h1.log hpos).const_mul (-8 : ℝ)) (fun _ => rfl) ?_
    field_simp [hpos]
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_r.intervalIntegrable
  rw [hval] at hle
  have hbound : -8 * Real.log (Real.pi / 2 - Real.pi / 2 + Real.sqrt s) -
      -8 * Real.log (Real.pi / 2 - 0 + Real.sqrt s) ≤ 20 * (1 + |Real.log p|) := by
    simp only [sub_self, zero_add, sub_zero, neg_mul, sub_neg_eq_add]
    have hlog1 : Real.log (Real.pi / 2 + Real.sqrt s) ≤ 1 := by
      have hlt : Real.pi / 2 + Real.sqrt s ≤ Real.exp 1 := by
        have hrt : Real.sqrt s ≤ 1 / 10 := by
          calc Real.sqrt s ≤ Real.sqrt ((1 / 10 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = 1 / 10 := Real.sqrt_sq (by norm_num)
        have hexp : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        linarith [Real.pi_lt_four]
      calc Real.log (Real.pi / 2 + Real.sqrt s) ≤ Real.log (Real.exp 1) :=
            Real.log_le_log (by positivity) hlt
        _ = 1 := Real.log_exp 1
    have hlog_rt : Real.log (Real.sqrt s) = (Real.log p - Real.log 3) / 4 := by
      rw [Real.log_sqrt hs0.le]
      unfold s sVal
      rw [Real.log_sqrt (by linarith), Real.log_div hp0.ne' (by norm_num)]
      ring
    have hlog3 : Real.log 3 ≤ 2 := by
      have h3e : (3 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      calc Real.log 3 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h3e
      _ = 2 := Real.log_exp 2
    rw [hlog_rt]
    linarith [neg_abs_le (Real.log p), abs_nonneg (Real.log p)]
  linarith

noncomputable def J0 (α : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..(Real.pi / 2),
    (Real.sin t : ℂ) / (((Real.cos t ^ 2 : ℝ) : ℂ) - α) ^ ((1 : ℂ) / 2)

noncomputable def J2 (α : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..(Real.pi / 2),
    ((Real.cos t ^ 2 * Real.sin t : ℝ) : ℂ) / (((Real.cos t ^ 2 : ℝ) : ℂ) - α) ^ ((1 : ℂ) / 2)

noncomputable def J4 (α : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..(Real.pi / 2),
    ((Real.cos t ^ 4 * Real.sin t : ℝ) : ℂ) / (((Real.cos t ^ 2 : ℝ) : ℂ) - α) ^ ((1 : ℂ) / 2)

lemma J_evals {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0) (hm0 : 0 < m) (hm1 : m ≤ eps0) :
    let α := alphaVal p m
    J0 α = Complex.log (1 + (1 - α) ^ ((1 : ℂ) / 2)) - Complex.log (-α) / 2 ∧
    J2 α = (1 - α) ^ ((1 : ℂ) / 2) / 2 + α / 2 * J0 α ∧
    J4 α = (1 / 4 + 3 * α / 8) * (1 - α) ^ ((1 : ℂ) / 2) + 3 * α ^ 2 / 8 * J0 α := by
  intro α
  have hpi0 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  let z : ℝ → ℂ := fun t => (((Real.cos t ^ 2 : ℝ) : ℂ) - α) ^ ((1 : ℂ) / 2)
  have hz_slit : ∀ t : ℝ, ((Real.cos t ^ 2 : ℝ) : ℂ) - α ∈ Complex.slitPlane :=
    v_sub_alpha_slit hp0 hp1 hm0 hm1
  have hz_sq : ∀ t : ℝ, z t ^ 2 = ((Real.cos t ^ 2 : ℝ) : ℂ) - α := fun t =>
    cpow_half_sq (Complex.slitPlane_ne_zero (hz_slit t))
  have hz_re : ∀ t : ℝ, 0 < (z t).re := fun t => cpow_half_re_pos (hz_slit t)
  have hz_ne : ∀ t : ℝ, z t ≠ 0 := sqrt_v_sub_alpha_ne_zero hp0 hp1 hm0 hm1
  have hu_slit : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      (Real.cos t : ℂ) + z t ∈ Complex.slitPlane := by
    intro t ht
    rw [Set.uIcc_of_le hpi0] at ht
    rw [Complex.mem_slitPlane_iff]
    left
    have hc : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2⟩
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith [hz_re t]
  have hderiv_cos : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (Real.cos x : ℂ)) (-(Real.sin t : ℂ)) t := by
    intro t
    simpa using (Real.hasDerivAt_cos t).ofReal_comp
  have hderiv_z : ∀ t : ℝ,
      HasDerivAt z (-(Real.cos t : ℂ) * (Real.sin t : ℂ) / z t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => ((Real.cos x ^ 2 : ℝ) : ℂ) - α)
        (-2 * (Real.cos t : ℂ) * (Real.sin t : ℂ)) t := by
      have hc2 : HasDerivAt (fun x : ℝ => (Real.cos x : ℂ) ^ 2)
          (2 * (Real.cos t : ℂ) ^ 1 * (-(Real.sin t : ℂ))) t := (hderiv_cos t).pow 2
      have hsub := hc2.sub (hasDerivAt_const t α)
      have hfun : (fun x : ℝ => ((Real.cos x ^ 2 : ℝ) : ℂ) - α) =
          (fun x : ℝ => (Real.cos x : ℂ) ^ 2) - fun _ : ℝ => α := by
        ext x; simp [Pi.sub_apply]
      have hd_eq : 2 * (Real.cos t : ℂ) ^ 1 * (-(Real.sin t : ℂ)) - 0 =
          -2 * (Real.cos t : ℂ) * (Real.sin t : ℂ) := by ring
      rw [hfun, ← hd_eq]
      exact hsub
    have h2 := hasDerivAt_cpow_half_real h1 (hz_slit t)
    have hd_eq : -2 * (Real.cos t : ℂ) * (Real.sin t : ℂ) / (2 * z t) =
        -(Real.cos t : ℂ) * (Real.sin t : ℂ) / z t := by
      field_simp [hz_ne t]
    change HasDerivAt z (-2 * (Real.cos t : ℂ) * (Real.sin t : ℂ) / (2 * z t)) t at h2
    rwa [hd_eq] at h2
  have hderiv_log : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x : ℝ => -Complex.log ((Real.cos x : ℂ) + z x))
        ((Real.sin t : ℂ) / z t) t := by
    intro t ht
    have hadd := (hderiv_cos t).add (hderiv_z t)
    have hlog := (hadd.clog_real (hu_slit t ht)).neg
    have hu_ne : (Real.cos t : ℂ) + z t ≠ 0 := Complex.slitPlane_ne_zero (hu_slit t ht)
    refine hasDerivAt_eq_c hlog (fun _ => rfl) ?_
    simp only [Pi.add_apply]
    field_simp [hu_ne, hz_ne t]
    ring
  have hcont_z : Continuous z := continuous_sqrt_v_sub_alpha hp0 hp1 hm0 hm1
  have hcont0 : ContinuousOn (fun t : ℝ => (Real.sin t : ℂ) / z t) (Set.uIcc 0 (Real.pi / 2)) :=
    (Complex.continuous_ofReal.comp Real.continuous_sin).continuousOn.div hcont_z.continuousOn
      (fun t _ => hz_ne t)
  have hJ0 : J0 α = Complex.log (1 + (1 - α) ^ ((1 : ℂ) / 2)) - Complex.log (-α) / 2 := by
    unfold J0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_log hcont0.intervalIntegrable]
    have hma_slit : -α ∈ Complex.slitPlane := by
      simpa [Real.cos_pi_div_two] using hz_slit (Real.pi / 2)
    simp only [z, Real.cos_pi_div_two, Real.cos_zero]
    norm_num
    rw [log_cpow_half_of_slit hma_slit]
    ring
  have hderiv_J2 : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x : ℝ => -((Real.cos x : ℂ) / 2) * z x -
          α / 2 * Complex.log ((Real.cos x : ℂ) + z x))
        (((Real.cos t ^ 2 * Real.sin t : ℝ) : ℂ) / z t) t := by
    intro t ht
    have h1 := (((hderiv_cos t).div_const 2).neg).mul (hderiv_z t)
    have h2 := ((hderiv_log t ht).const_mul (α / 2))
    have h3 := h1.add h2
    have hfun : (fun x : ℝ => -((Real.cos x : ℂ) / 2) * z x -
        α / 2 * Complex.log ((Real.cos x : ℂ) + z x)) =
        ((-fun x : ℝ => (Real.cos x : ℂ) / 2) * z +
          fun y : ℝ => α / 2 * -Complex.log ((Real.cos y : ℂ) + z y)) := by
      ext x; simp [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]; ring
    have hd_eq : -(-(Real.sin t : ℂ) / 2) * z t +
        (-fun x : ℝ => (Real.cos x : ℂ) / 2) t * (-(Real.cos t : ℂ) * (Real.sin t : ℂ) / z t) +
        α / 2 * ((Real.sin t : ℂ) / z t) =
        (((Real.cos t ^ 2 * Real.sin t : ℝ) : ℂ) / z t) := by
      simp only [Pi.neg_apply, Complex.ofReal_mul, Complex.ofReal_pow]
      have hsq : z t ^ 2 = (Real.cos t : ℂ) ^ 2 - α := by simpa using hz_sq t
      field_simp [hz_ne t]
      linear_combination (Real.sin t : ℂ) * hsq
    rw [hfun, ← hd_eq]
    exact h3
  have hcont2 : ContinuousOn (fun t : ℝ => ((Real.cos t ^ 2 * Real.sin t : ℝ) : ℂ) / z t)
      (Set.uIcc 0 (Real.pi / 2)) :=
    (Complex.continuous_ofReal.comp ((Real.continuous_cos.pow 2).mul Real.continuous_sin)).continuousOn.div
      hcont_z.continuousOn (fun t _ => hz_ne t)
  have hJ2 : J2 α = (1 - α) ^ ((1 : ℂ) / 2) / 2 + α / 2 * J0 α := by
    unfold J2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_J2 hcont2.intervalIntegrable, hJ0]
    have hma_slit : -α ∈ Complex.slitPlane := by
      simpa [Real.cos_pi_div_two] using hz_slit (Real.pi / 2)
    simp only [z, Real.cos_pi_div_two, Real.cos_zero]
    norm_num
    rw [log_cpow_half_of_slit hma_slit]
    ring
  have hderiv_J4 : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x : ℝ =>
          -(((Real.cos x : ℂ) ^ 3 / 4 + 3 * α * (Real.cos x : ℂ) / 8) * z x) -
          3 * α ^ 2 / 8 * Complex.log ((Real.cos x : ℂ) + z x))
        (((Real.cos t ^ 4 * Real.sin t : ℝ) : ℂ) / z t) t := by
    intro t ht
    have hc3 := ((hderiv_cos t).pow 3).div_const 4
    have hc1 := ((hderiv_cos t).const_mul (3 * α)).div_const 8
    have h1 := ((hc3.add hc1).mul (hderiv_z t)).neg
    have h2 := (hderiv_log t ht).const_mul (3 * α ^ 2 / 8)
    have h3 := h1.add h2
    have hfun : (fun x : ℝ =>
          -(((Real.cos x : ℂ) ^ 3 / 4 + 3 * α * (Real.cos x : ℂ) / 8) * z x) -
          3 * α ^ 2 / 8 * Complex.log ((Real.cos x : ℂ) + z x)) =
        (-(((fun x : ℝ => ((fun x : ℝ => (Real.cos x : ℂ)) ^ 3) x / 4) +
            fun x : ℝ => 3 * α * (Real.cos x : ℂ) / 8) * z) +
          fun y : ℝ => 3 * α ^ 2 / 8 * -Complex.log ((Real.cos y : ℂ) + z y)) := by
      ext x; simp [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply]; ring
    have hd_eq :
        -((↑(3 : ℕ) * (Real.cos t : ℂ) ^ (3 - 1) * -(Real.sin t : ℂ) / 4 +
            3 * α * -(Real.sin t : ℂ) / 8) * z t +
          ((fun x : ℝ => ((fun x : ℝ => (Real.cos x : ℂ)) ^ 3) x / 4) +
            fun x : ℝ => 3 * α * (Real.cos x : ℂ) / 8) t *
            (-(Real.cos t : ℂ) * (Real.sin t : ℂ) / z t)) +
        3 * α ^ 2 / 8 * ((Real.sin t : ℂ) / z t) =
        (((Real.cos t ^ 4 * Real.sin t : ℝ) : ℂ) / z t) := by
      simp only [Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_pow]
      have hsq : z t ^ 2 = (Real.cos t : ℂ) ^ 2 - α := by simpa using hz_sq t
      field_simp [hz_ne t]
      ring_nf
      rw [hsq]
      ring
    rw [hfun, ← hd_eq]
    exact h3
  have hcont4 : ContinuousOn (fun t : ℝ => ((Real.cos t ^ 4 * Real.sin t : ℝ) : ℂ) / z t)
      (Set.uIcc 0 (Real.pi / 2)) :=
    (Complex.continuous_ofReal.comp ((Real.continuous_cos.pow 4).mul Real.continuous_sin)).continuousOn.div
      hcont_z.continuousOn (fun t _ => hz_ne t)
  have hJ4 : J4 α = (1 / 4 + 3 * α / 8) * (1 - α) ^ ((1 : ℂ) / 2) + 3 * α ^ 2 / 8 * J0 α := by
    unfold J4
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_J4 hcont4.intervalIntegrable, hJ0]
    have hma_slit : -α ∈ Complex.slitPlane := by
      simpa [Real.cos_pi_div_two] using hz_slit (Real.pi / 2)
    simp only [z, Real.cos_pi_div_two, Real.cos_zero]
    norm_num
    rw [log_cpow_half_of_slit hma_slit]
    ring
  exact ⟨hJ0, hJ2, hJ4⟩

lemma J0_approx {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0) (hm0 : 0 < m) (hm1 : m ≤ eps0) :
    let α := alphaVal p m
    let target := -(Real.log p : ℂ) / 4 + Complex.I * (Real.pi : ℂ) / 4 +
      (Real.log 2 : ℂ) / 2 + (Real.log 3 : ℂ) / 4
    ‖J0 α - target‖ ≤ 10 * (sVal p + m) ∧ ‖J0 α‖ ≤ 10 * (1 + |Real.log p|) := by
  intro α target
  set s := sVal p
  have hs0 : 0 < s := sVal_pos hp0
  have hs1 : s ≤ 1 / 100 := sVal_le hp0 hp1
  have ⟨_, _, _, _, ha_le⟩ := alphaVal_re_im hp0 hp1 hm0 hm1
  have ⟨hL1_le, hL40⟩ := LVal_sub_one_norm hp0 hp1 hm0 hm1
  have ⟨hJ0, _, _⟩ := J_evals hp0 hp1 hm0 hm1
  have hlog1 : ‖Complex.log (1 + (1 - α) ^ ((1 : ℂ) / 2)) - (Real.log 2 : ℂ)‖ ≤ 4 * s := by
    set w := ((1 - α) ^ ((1 : ℂ) / 2) - 1) / 2
    have hw_le : ‖w‖ ≤ 2 * s := by
      have ha1 : ‖-α‖ ≤ 1 / 2 := by rw [norm_neg]; linarith
      have hsub := norm_cpow_half_one_add_sub_one (w := -α) ha1
      rw [show (1 : ℂ) + -α = 1 - α by ring, norm_neg] at hsub
      rw [show w = ((1 - α) ^ ((1 : ℂ) / 2) - 1) / 2 from rfl, norm_div]
      norm_num
      linarith
    have hw_half : ‖w‖ ≤ 1 / 2 := by linarith
    have hprod : 1 + (1 - α) ^ ((1 : ℂ) / 2) = 2 * (1 + w) := by simp [w]; ring
    have hlog_eq : Complex.log (2 * (1 + w)) = (Real.log 2 : ℂ) + Complex.log (1 + w) := by
      have h1w_ne : 1 + w ≠ 0 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane hw_half)
      have hexp : Complex.exp ((Real.log 2 : ℂ) + Complex.log (1 + w)) = 2 * (1 + w) := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by norm_num),
          Complex.exp_log h1w_ne]
        norm_num
      rw [← hexp]
      apply Complex.log_exp
      · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.log_im]
        exact Complex.neg_pi_lt_arg _
      · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.log_im]
        exact Complex.arg_le_pi _
    rw [hprod, hlog_eq, add_sub_cancel_left]
    exact (norm_log_one_add_le hw_half).trans (by linarith)
  have hlog2 : Complex.log (-α) =
      ((Real.log p : ℂ) / 2 + (Real.log 2 : ℂ) - (Real.log 3 : ℂ) / 2 -
        Complex.I * (Real.pi : ℂ) / 2) - Complex.log (LVal p m) := by
    set c : ℂ := (Real.log p : ℂ) / 2 + (Real.log 2 : ℂ) - (Real.log 3 : ℂ) / 2 -
      Complex.I * (Real.pi : ℂ) / 2
    have hLne : LVal p m ≠ 0 := (LVal_bounds hp0 hp1 hm0 hm1).2.2.2
    have hc_exp : Complex.exp c = -2 * Complex.I * (s : ℂ) := by
      have hre : (Real.log p : ℂ) / 2 + (Real.log 2 : ℂ) - (Real.log 3 : ℂ) / 2 =
          (Real.log (2 * s) : ℂ) := by
        have : Real.log (2 * s) = Real.log 2 + (Real.log p - Real.log 3) / 2 := by
          rw [Real.log_mul (by norm_num) hs0.ne']
          unfold s sVal
          rw [Real.log_sqrt (by linarith), Real.log_div hp0.ne' (by norm_num)]
        rw [this]; push_cast; ring
      have hc_eq : c = (Real.log (2 * s) : ℂ) + (-(Real.pi / 2 : ℝ) * Complex.I) := by
        simp only [c]; rw [hre]; push_cast; ring
      rw [hc_eq, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity),
        Complex.exp_mul_I]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    have hexp : Complex.exp (c - Complex.log (LVal p m)) = -α := by
      rw [Complex.exp_sub, hc_exp, Complex.exp_log hLne]
      unfold α alphaVal
      ring
    have hLlog_im : |(Complex.log (LVal p m)).im| ≤ 1 / 10 := by
      have hln : ‖Complex.log (LVal p m)‖ ≤ 1 / 20 := by
        have := norm_log_one_add_le (w := LVal p m - 1) (by linarith)
        simpa using this.trans (by linarith)
      exact (Complex.abs_im_le_norm _).trans (by linarith)
    rw [← hexp]
    apply Complex.log_exp
    · have him : (c - Complex.log (LVal p m)).im = -Real.pi / 2 - (Complex.log (LVal p m)).im := by
        simp only [c, Complex.sub_im, Complex.add_im, Complex.div_ofNat_im, Complex.ofReal_im,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
        ring
      rw [him]
      have hle := abs_le.mp hLlog_im
      linarith [Real.pi_gt_three]
    · have him : (c - Complex.log (LVal p m)).im = -Real.pi / 2 - (Complex.log (LVal p m)).im := by
        simp only [c, Complex.sub_im, Complex.add_im, Complex.div_ofNat_im, Complex.ofReal_im,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
        ring
      rw [him]
      have hle := abs_le.mp hLlog_im
      linarith [Real.pi_gt_three]
  have hlogL : ‖Complex.log (LVal p m)‖ ≤ 4 * s + m := by
    have h1 := norm_log_one_add_le (w := LVal p m - 1) (by linarith)
    have h1' : ‖Complex.log (LVal p m)‖ ≤ 2 * ‖LVal p m - 1‖ := by simpa using h1
    linarith
  have hdiff_id : J0 α - target =
      (Complex.log (1 + (1 - α) ^ ((1 : ℂ) / 2)) - (Real.log 2 : ℂ)) +
      Complex.log (LVal p m) / 2 := by
    rw [hJ0, hlog2]
    simp only [target]
    ring
  have hdiff_le : ‖J0 α - target‖ ≤ 10 * (s + m) := by
    rw [hdiff_id]
    calc _ ≤ ‖Complex.log (1 + (1 - α) ^ ((1 : ℂ) / 2)) - (Real.log 2 : ℂ)‖ +
            ‖Complex.log (LVal p m) / 2‖ := norm_add_le _ _
      _ = ‖Complex.log (1 + (1 - α) ^ ((1 : ℂ) / 2)) - (Real.log 2 : ℂ)‖ +
            ‖Complex.log (LVal p m)‖ / 2 := by rw [norm_div]; norm_num
      _ ≤ 4 * s + (4 * s + m) / 2 := by linarith
      _ ≤ 10 * (s + m) := by linarith
  have hnorm_le : ‖J0 α‖ ≤ 10 * (1 + |Real.log p|) := by
    have hlog2_le : ‖(Real.log 2 : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by norm_num))]
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
    have hlog3_le : ‖(Real.log 3 : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by norm_num))]
      have h3e : (3 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      calc Real.log 3 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h3e
      _ = 2 := Real.log_exp 2
    have ht_le : ‖target‖ ≤ 3 + |Real.log p| := by
      simp only [target]
      calc _ ≤ ‖-(Real.log p : ℂ) / 4 + Complex.I * (Real.pi : ℂ) / 4 + (Real.log 2 : ℂ) / 2‖ +
              ‖(Real.log 3 : ℂ) / 4‖ := norm_add_le _ _
        _ ≤ ‖-(Real.log p : ℂ) / 4 + Complex.I * (Real.pi : ℂ) / 4‖ +
              ‖(Real.log 2 : ℂ) / 2‖ + ‖(Real.log 3 : ℂ) / 4‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖-(Real.log p : ℂ) / 4‖ + ‖Complex.I * (Real.pi : ℂ) / 4‖ +
              ‖(Real.log 2 : ℂ) / 2‖ + ‖(Real.log 3 : ℂ) / 4‖ := by gcongr; exact norm_add_le _ _
        _ = |Real.log p| / 4 + Real.pi / 4 + ‖(Real.log 2 : ℂ)‖ / 2 + ‖(Real.log 3 : ℂ)‖ / 4 := by
            simp [norm_div, norm_mul, Complex.norm_real, abs_of_pos Real.pi_pos]
        _ ≤ 3 + |Real.log p| := by linarith [Real.pi_lt_four, abs_nonneg (Real.log p)]
    have htri := norm_sub_le (J0 α - target) (-target)
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
    unfold eps0 at hm1
    linarith [abs_nonneg (Real.log p)]
  exact ⟨hdiff_le, hnorm_le⟩

noncomputable def singularCombo (p m : ℝ) : ℂ :=
  let s := sVal p
  let α := alphaVal p m
  (2 / (Real.sqrt 3 : ℂ)) *
    (((-3 / Real.sqrt 3 : ℝ) : ℂ) * J2 α +
     ((-4 / Real.sqrt 3 : ℝ) : ℂ) * J4 α +
     Complex.I * (s : ℂ) * (((3 / Real.sqrt 3 : ℝ) : ℂ) * J0 α +
       ((5 / Real.sqrt 3 : ℝ) : ℂ) * J2 α) +
     (s : ℂ) ^ 2 * (((7 / (2 * Real.sqrt 3) : ℝ) : ℂ) * J0 α))

lemma singularCombo_part1 {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0)
    (hm0 : 0 < m) (hm1 : m ≤ eps0) :
    let s := sVal p
    let α := alphaVal p m
    ‖(-5 / 3 - α + 5 / 3 * Complex.I * (s : ℂ)) * (1 - α) ^ ((1 : ℂ) / 2) -
      (-5 / 3 + 4 / 3 * Complex.I * (s : ℂ) - 3 / 2 * (s : ℂ) ^ 2)‖ ≤
      300 * (p + m) ^ ((3 : ℝ) / 2) := by
  intro s α
  set E := (p + m) ^ ((3 : ℝ) / 2)
  have hs0 : 0 < s := sVal_pos hp0
  have hs1 : s ≤ 1 / 100 := sVal_le hp0 hp1
  have hp3 : p = 3 * s ^ 2 := p_eq_three_sVal_sq hp0
  have hE_eq : E = (p + m) * Real.sqrt (p + m) := rpow_three_halves_eq (by linarith)
  have hs_le_rt : s ≤ Real.sqrt (p + m) := Real.sqrt_le_sqrt (by linarith)
  have hE0 : 0 ≤ E := by positivity
  have hs3_le : s ^ 3 ≤ E := by rw [hE_eq]; nlinarith
  have hs4_le : s ^ 4 ≤ E := by
    have h1 : s ^ 4 = s * s ^ 3 := by ring
    have h2 : 0 ≤ s ^ 3 := pow_nonneg hs0.le 3
    have h3 : s * s ^ 3 ≤ 1 * s ^ 3 := mul_le_mul_of_nonneg_right (by linarith) h2
    linarith
  have ⟨_, _, _, _, ha_le⟩ := alphaVal_re_im hp0 hp1 hm0 hm1
  have ⟨ha_ap, ha2_ap⟩ := alphaVal_approx hp0 hp1 hm0 hm1
  set Csqrt : ℂ := -5 / 3 - α + 5 / 3 * Complex.I * (s : ℂ)
  set P1 : ℂ := -5 / 3 - 1 / 3 * Complex.I * (s : ℂ) - 2 * (s : ℂ) ^ 2
  set P2 : ℂ := 1 - Complex.I * (s : ℂ) - (s : ℂ) ^ 2 / 2
  have hCsqrt_diff : ‖Csqrt - P1‖ ≤ 10 * E := by
    have : Csqrt - P1 = -(α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)) := by
      simp only [Csqrt, P1]; ring
    rw [this, norm_neg]; exact ha_ap
  have hsqrt_diff : ‖(1 - α) ^ ((1 : ℂ) / 2) - P2‖ ≤ 80 * E := by
    have ha_half : ‖-α‖ ≤ 1 / 2 := by rw [norm_neg]; linarith
    have htay := norm_cpow_half_one_add_taylor2 (w := -α) ha_half
    have htay' : ‖(1 - α) ^ ((1 : ℂ) / 2) - (1 - α / 2 - α ^ 2 / 8)‖ ≤ 64 * E := by
      rw [show (1 : ℂ) + -α = 1 - α by ring, norm_neg] at htay
      have h1 : 1 + -α / 2 - (-α) ^ 2 / 8 = 1 - α / 2 - α ^ 2 / 8 := by ring
      rw [h1] at htay
      have h3 : ‖α‖ ^ 3 ≤ 64 * s ^ 3 := by
        calc ‖α‖ ^ 3 ≤ (4 * s) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) ha_le 3
        _ = 64 * s ^ 3 := by ring
      nlinarith
    have hpoly : ‖(1 - α / 2 - α ^ 2 / 8) - P2‖ ≤ 16 * E := by
      have : (1 - α / 2 - α ^ 2 / 8) - P2 =
          -(α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)) / 2 -
          (α ^ 2 - (-4 * (s : ℂ) ^ 2)) / 8 := by simp only [P2]; ring
      rw [this]
      calc _ ≤ ‖-(α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)) / 2‖ +
              ‖(α ^ 2 - (-4 * (s : ℂ) ^ 2)) / 8‖ := norm_sub_le _ _
        _ = ‖α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)‖ / 2 +
              ‖α ^ 2 - (-4 * (s : ℂ) ^ 2)‖ / 8 := by
            rw [norm_div, norm_neg, norm_div]; norm_num
        _ ≤ 10 * E / 2 + 50 * E / 8 := by linarith
        _ ≤ 16 * E := by linarith
    have hsp : (1 - α) ^ ((1 : ℂ) / 2) - P2 =
        ((1 - α) ^ ((1 : ℂ) / 2) - (1 - α / 2 - α ^ 2 / 8)) +
        ((1 - α / 2 - α ^ 2 / 8) - P2) := by ring
    rw [hsp]
    exact (norm_add_le _ _).trans (by linarith)
  have hP1P2 : ‖P1 * P2 - (-5 / 3 + 4 / 3 * Complex.I * (s : ℂ) - 3 / 2 * (s : ℂ) ^ 2)‖ ≤ 5 * E := by
    have : P1 * P2 - (-5 / 3 + 4 / 3 * Complex.I * (s : ℂ) - 3 / 2 * (s : ℂ) ^ 2) =
        13 / 6 * Complex.I * (s : ℂ) ^ 3 + (s : ℂ) ^ 4 := by
      simp only [P1, P2]; ring_nf; simp only [Complex.I_sq]; ring
    rw [this]
    calc _ ≤ ‖13 / 6 * Complex.I * (s : ℂ) ^ 3‖ + ‖(s : ℂ) ^ 4‖ := norm_add_le _ _
      _ = 13 / 6 * s ^ 3 + s ^ 4 := by
          simp [norm_pow, Complex.norm_real, abs_of_pos hs0]
      _ ≤ 5 * E := by linarith
  have hP1_le : ‖P1‖ ≤ 2 := by
    simp only [P1]
    calc _ ≤ ‖(-5 / 3 : ℂ) - 1 / 3 * Complex.I * (s : ℂ)‖ + ‖2 * (s : ℂ) ^ 2‖ := norm_sub_le _ _
      _ ≤ ‖(-5 / 3 : ℂ)‖ + ‖1 / 3 * Complex.I * (s : ℂ)‖ + ‖2 * (s : ℂ) ^ 2‖ := by
          gcongr; exact norm_sub_le _ _
      _ = 5 / 3 + s / 3 + 2 * s ^ 2 := by
          simp [norm_pow, Complex.norm_real, abs_of_pos hs0]; ring
      _ ≤ 2 := by nlinarith
  have hCsqrt_le : ‖Csqrt‖ ≤ 3 := by
    have htri := norm_sub_le (Csqrt - P1) (-P1)
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
    have hE1 : E ≤ 1 / 100 := by
      rw [hE_eq]; unfold eps0 at hp1 hm1
      have : Real.sqrt (p + m) ≤ 1 := by
        calc Real.sqrt (p + m) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
        _ = 1 := Real.sqrt_one
      nlinarith
    linarith
  have hP2_le : ‖P2‖ ≤ 2 := by
    simp only [P2]
    calc _ ≤ ‖(1 : ℂ) - Complex.I * (s : ℂ)‖ + ‖(s : ℂ) ^ 2 / 2‖ := norm_sub_le _ _
      _ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (s : ℂ)‖ + ‖(s : ℂ) ^ 2 / 2‖ := by
          gcongr; exact norm_sub_le _ _
      _ = 1 + s + s ^ 2 / 2 := by
          simp [norm_pow, Complex.norm_real, abs_of_pos hs0]
      _ ≤ 2 := by nlinarith
  have hsp : Csqrt * (1 - α) ^ ((1 : ℂ) / 2) -
      (-5 / 3 + 4 / 3 * Complex.I * (s : ℂ) - 3 / 2 * (s : ℂ) ^ 2) =
      (Csqrt - P1) * P2 + Csqrt * ((1 - α) ^ ((1 : ℂ) / 2) - P2) +
      (P1 * P2 - (-5 / 3 + 4 / 3 * Complex.I * (s : ℂ) - 3 / 2 * (s : ℂ) ^ 2)) := by ring
  change ‖Csqrt * (1 - α) ^ ((1 : ℂ) / 2) - _‖ ≤ _
  rw [hsp]
  calc _ ≤ ‖(Csqrt - P1) * P2 + Csqrt * ((1 - α) ^ ((1 : ℂ) / 2) - P2)‖ +
          ‖P1 * P2 - (-5 / 3 + 4 / 3 * Complex.I * (s : ℂ) - 3 / 2 * (s : ℂ) ^ 2)‖ :=
          norm_add_le _ _
    _ ≤ ‖(Csqrt - P1) * P2‖ + ‖Csqrt * ((1 - α) ^ ((1 : ℂ) / 2) - P2)‖ +
          ‖P1 * P2 - (-5 / 3 + 4 / 3 * Complex.I * (s : ℂ) - 3 / 2 * (s : ℂ) ^ 2)‖ := by
          gcongr; exact norm_add_le _ _
    _ = ‖Csqrt - P1‖ * ‖P2‖ + ‖Csqrt‖ * ‖(1 - α) ^ ((1 : ℂ) / 2) - P2‖ +
          ‖P1 * P2 - (-5 / 3 + 4 / 3 * Complex.I * (s : ℂ) - 3 / 2 * (s : ℂ) ^ 2)‖ := by
          simp
    _ ≤ (10 * E) * 2 + 3 * (80 * E) + 5 * E := by
          have ha := mul_le_mul hCsqrt_diff hP2_le (norm_nonneg _) (by positivity)
          have hb := mul_le_mul hCsqrt_le hsqrt_diff (norm_nonneg _) (by positivity)
          linarith
    _ ≤ 300 * E := by linarith

lemma singularCombo_approx {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0)
    (hm0 : 0 < m) (hm1 : m ≤ eps0) :
    let s := sVal p
    ‖singularCombo p m -
      (-5 / 3 + 4 / 3 * Complex.I * (s : ℂ) +
        (s : ℂ) ^ 2 * (-3 / 2 - (Real.log p : ℂ) / 4 + Complex.I * (Real.pi : ℂ) / 4 +
          (Real.log 2 : ℂ) / 2 + (Real.log 3 : ℂ) / 4))‖ ≤
      2000 * (p + m) ^ ((3 : ℝ) / 2) * (1 + |Real.log p|) := by
  intro s
  set α := alphaVal p m
  set E := (p + m) ^ ((3 : ℝ) / 2)
  have hs0 : 0 < s := sVal_pos hp0
  have hs1 : s ≤ 1 / 100 := sVal_le hp0 hp1
  have hp3 : p = 3 * s ^ 2 := p_eq_three_sVal_sq hp0
  have hE_eq : E = (p + m) * Real.sqrt (p + m) := rpow_three_halves_eq (by linarith)
  have hs_le_rt : s ≤ Real.sqrt (p + m) := Real.sqrt_le_sqrt (by linarith)
  have hm_le_rt : m ≤ Real.sqrt (p + m) := by
    unfold eps0 at hp1 hm1
    calc m ≤ p + m := by linarith
    _ = Real.sqrt ((p + m) ^ 2) := (Real.sqrt_sq (by linarith)).symm
    _ ≤ Real.sqrt (p + m) := Real.sqrt_le_sqrt (by nlinarith)
  have hE0 : 0 ≤ E := by positivity
  have hs3_le : s ^ 3 ≤ E := by rw [hE_eq]; nlinarith
  have hs2m_le : s ^ 2 * m ≤ E := by rw [hE_eq]; nlinarith
  have ⟨ha_ap, ha2_ap⟩ := alphaVal_approx hp0 hp1 hm0 hm1
  have ha_ap' : ‖α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)‖ ≤ 10 * E := ha_ap
  have ha2_ap' : ‖α ^ 2 - (-4 * (s : ℂ) ^ 2)‖ ≤ 50 * E := ha2_ap
  have ⟨_, hJ2, hJ4⟩ := J_evals hp0 hp1 hm0 hm1
  have ⟨hJ0_ap, hJ0_norm⟩ := J0_approx hp0 hp1 hm0 hm1
  have hs3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  set Csqrt : ℂ := -5 / 3 - α + 5 / 3 * Complex.I * (s : ℂ)
  set CJ0 : ℂ := -α - α ^ 2 + 2 * Complex.I * (s : ℂ) + 5 / 3 * Complex.I * (s : ℂ) * α +
    7 / 3 * (s : ℂ) ^ 2
  have hsc_eq : singularCombo p m = Csqrt * (1 - α) ^ ((1 : ℂ) / 2) + CJ0 * J0 α := by
    unfold singularCombo
    change (2 / (Real.sqrt 3 : ℂ)) * (((-3 / Real.sqrt 3 : ℝ) : ℂ) * J2 α +
      ((-4 / Real.sqrt 3 : ℝ) : ℂ) * J4 α +
      Complex.I * (s : ℂ) * (((3 / Real.sqrt 3 : ℝ) : ℂ) * J0 α +
        ((5 / Real.sqrt 3 : ℝ) : ℂ) * J2 α) +
      (s : ℂ) ^ 2 * (((7 / (2 * Real.sqrt 3) : ℝ) : ℂ) * J0 α)) = _
    rw [hJ2, hJ4]
    simp only [Csqrt, CJ0, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    field_simp [hs3_ne]
    ring_nf
    rw [hs3_sq]
    ring
  have hpart1 : ‖Csqrt * (1 - α) ^ ((1 : ℂ) / 2) -
      (-5 / 3 + 4 / 3 * Complex.I * (s : ℂ) - 3 / 2 * (s : ℂ) ^ 2)‖ ≤ 300 * E :=
    singularCombo_part1 hp0 hp1 hm0 hm1
  set target : ℂ := -(Real.log p : ℂ) / 4 + Complex.I * (Real.pi : ℂ) / 4 +
    (Real.log 2 : ℂ) / 2 + (Real.log 3 : ℂ) / 4
  have hCJ0_diff : ‖CJ0 - (s : ℂ) ^ 2‖ ≤ 100 * E := by
    have hid : CJ0 - (s : ℂ) ^ 2 =
        -(α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)) -
        (α ^ 2 - (-4 * (s : ℂ) ^ 2)) +
        5 / 3 * Complex.I * (s : ℂ) * (α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)) +
        10 / 3 * Complex.I * (s : ℂ) ^ 3 := by
      simp only [CJ0]; ring_nf; simp only [Complex.I_sq]; ring
    rw [hid]
    have h3 : ‖5 / 3 * Complex.I * (s : ℂ) * (α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2))‖ ≤
        20 * E := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg hs0.le]
      norm_num
      nlinarith
    have h4 : ‖10 / 3 * Complex.I * (s : ℂ) ^ 3‖ ≤ 4 * E := by
      rw [norm_mul, norm_mul, Complex.norm_I, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hs0.le]
      norm_num
      linarith
    calc _ ≤ ‖-(α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)) - (α ^ 2 - (-4 * (s : ℂ) ^ 2)) +
            5 / 3 * Complex.I * (s : ℂ) * (α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2))‖ +
            ‖10 / 3 * Complex.I * (s : ℂ) ^ 3‖ := norm_add_le _ _
      _ ≤ ‖-(α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)) - (α ^ 2 - (-4 * (s : ℂ) ^ 2))‖ +
            ‖5 / 3 * Complex.I * (s : ℂ) * (α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2))‖ +
            ‖10 / 3 * Complex.I * (s : ℂ) ^ 3‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (‖-(α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2))‖ + ‖α ^ 2 - (-4 * (s : ℂ) ^ 2)‖) +
            ‖5 / 3 * Complex.I * (s : ℂ) * (α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2))‖ +
            ‖10 / 3 * Complex.I * (s : ℂ) ^ 3‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ 10 * E + 50 * E + 20 * E + 4 * E := by rw [norm_neg]; linarith
      _ ≤ 100 * E := by linarith
  have hpart2 : ‖CJ0 * J0 α - (s : ℂ) ^ 2 * target‖ ≤ 1100 * E * (1 + |Real.log p|) := by
    have hsp : CJ0 * J0 α - (s : ℂ) ^ 2 * target =
        (CJ0 - (s : ℂ) ^ 2) * J0 α + (s : ℂ) ^ 2 * (J0 α - target) := by ring
    rw [hsp]
    have h1 := mul_le_mul hCJ0_diff hJ0_norm (norm_nonneg _) (by positivity)
    have h2 : ‖(s : ℂ) ^ 2 * (J0 α - target)‖ ≤ 20 * E := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      have := mul_le_mul_of_nonneg_left hJ0_ap (sq_nonneg s)
      nlinarith
    calc _ ≤ ‖(CJ0 - (s : ℂ) ^ 2) * J0 α‖ + ‖(s : ℂ) ^ 2 * (J0 α - target)‖ := norm_add_le _ _
      _ = ‖CJ0 - (s : ℂ) ^ 2‖ * ‖J0 α‖ + ‖(s : ℂ) ^ 2 * (J0 α - target)‖ := by rw [norm_mul]
      _ ≤ 100 * E * (10 * (1 + |Real.log p|)) + 20 * E := by linarith
      _ ≤ 1100 * E * (1 + |Real.log p|) := by
          have hab : 0 ≤ |Real.log p| := abs_nonneg _
          have hE0 : 0 ≤ E := by positivity
          nlinarith
  rw [hsc_eq]
  have hcomb : Csqrt * (1 - α) ^ ((1 : ℂ) / 2) + CJ0 * J0 α -
      (-5 / 3 + 4 / 3 * Complex.I * (s : ℂ) +
        (s : ℂ) ^ 2 * (-3 / 2 - (Real.log p : ℂ) / 4 + Complex.I * (Real.pi : ℂ) / 4 +
          (Real.log 2 : ℂ) / 2 + (Real.log 3 : ℂ) / 4)) =
      (Csqrt * (1 - α) ^ ((1 : ℂ) / 2) -
        (-5 / 3 + 4 / 3 * Complex.I * (s : ℂ) - 3 / 2 * (s : ℂ) ^ 2)) +
      (CJ0 * J0 α - (s : ℂ) ^ 2 * target) := by
    simp only [target]; ring
  rw [hcomb]
  have hab : 0 ≤ |Real.log p| := abs_nonneg _
  have hE0 : 0 ≤ E := by positivity
  calc _ ≤ ‖Csqrt * (1 - α) ^ ((1 : ℂ) / 2) -
          (-5 / 3 + 4 / 3 * Complex.I * (s : ℂ) - 3 / 2 * (s : ℂ) ^ 2)‖ +
          ‖CJ0 * J0 α - (s : ℂ) ^ 2 * target‖ := norm_add_le _ _
    _ ≤ 300 * E + 1100 * E * (1 + |Real.log p|) := by linarith
    _ ≤ 2000 * E * (1 + |Real.log p|) := by nlinarith

/-! ### Section 5: Regular remainders R0t, R1t, R2t, Rmt and kernel replacement -/

noncomputable def R0t (t : ℝ) : ℝ :=
  let v := Real.cos t ^ 2;
  (-36 - 56 * v - 16 * v ^ 2) /
    (3 * (3 + v) * (3 * (1 + v) / Real.sqrt (3 + v) + (3 + 4 * v) * Real.sin t / Real.sqrt 3))

noncomputable def R1t (t : ℝ) : ℝ :=
  let v := Real.cos t ^ 2;
  -(13 + 3 * v) / ((3 + v) * Real.sqrt (3 + v)) +
    (42 + 80 * v + 25 * v ^ 2) /
      (3 * (3 + v) * ((3 + 4 * v) / Real.sqrt (3 + v) + (3 + 5 * v) * Real.sin t / Real.sqrt 3))

noncomputable def R2t (t : ℝ) : ℝ :=
  let v := Real.cos t ^ 2;
  (-111 / 4 + 71 / 4 * v + 35 / 4 * v ^ 2 + 5 / 4 * v ^ 3) /
      ((3 + v) ^ 2 * Real.sqrt (3 + v)) +
    (7 / 2) * (2 + v) /
      (3 * (3 + v) * (1 / Real.sqrt (3 + v) + Real.sin t / Real.sqrt 3))

noncomputable def Rmt (t : ℝ) : ℝ :=
  HmOverV (Real.cos t ^ 2) / Real.sqrt (3 + Real.cos t ^ 2)

lemma sin_cos_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    0 ≤ Real.sin t ∧ Real.sin t ≤ 1 ∧ 0 ≤ Real.cos t ∧ Real.cos t ≤ 1 ∧
    0 ≤ Real.cos t ^ 2 ∧ Real.cos t ^ 2 ≤ 1 ∧
    1 ≤ Real.sqrt (3 + Real.cos t ^ 2) ∧ Real.sqrt (3 + Real.cos t ^ 2) ≤ 2 ∧
    1 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 2 := by
  have hsin0 : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  have hsin1 : Real.sin t ≤ 1 := Real.sin_le_one t
  have hcos0 : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have hcos1 : Real.cos t ≤ 1 := Real.cos_le_one t
  have hv0 : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
  have hv1 : Real.cos t ^ 2 ≤ 1 := Real.cos_sq_le_one t
  have hrt1 : 1 ≤ Real.sqrt (3 + Real.cos t ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (3 + Real.cos t ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hrt2 : Real.sqrt (3 + Real.cos t ^ 2) ≤ 2 := by
    calc Real.sqrt (3 + Real.cos t ^ 2) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = 2 := Real.sqrt_sq (by norm_num)
  have hs3_1 : 1 ≤ Real.sqrt 3 := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
  have hs3_2 : Real.sqrt 3 ≤ 2 := by
    calc Real.sqrt 3 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
    _ = 2 := Real.sqrt_sq (by norm_num)
  exact ⟨hsin0, hsin1, hcos0, hcos1, hv0, hv1, hrt1, hrt2, hs3_1, hs3_2⟩

lemma R_decomp {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    let v := Real.cos t ^ 2
    H0 v / Real.sqrt (3 + v) = Real.sin t * ((-3 * v - 4 * v ^ 2) / Real.sqrt 3) + Real.cos t ^ 6 * R0t t ∧
    H1 v / Real.sqrt (3 + v) = Real.sin t * ((3 + 5 * v) / Real.sqrt 3) + Real.cos t ^ 4 * R1t t ∧
    H2 v / Real.sqrt (3 + v) = Real.sin t * (7 / (2 * Real.sqrt 3)) + Real.cos t ^ 2 * R2t t ∧
    Hm v / Real.sqrt (3 + v) = Real.cos t ^ 2 * Rmt t := by
  intro v
  have ⟨hsin0, _, _, _, hv0, hv1, hrt1, hrt2, hs3_1, hs3_2⟩ := sin_cos_bounds ht
  have hrt_sq : Real.sqrt (3 + v) ^ 2 = 3 + v := Real.sq_sqrt (by linarith)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsin_sq : Real.sin t ^ 2 = 1 - v := by
    simp only [v]; linarith [Real.sin_sq_add_cos_sq t]
  have h3v_ne : 3 + v ≠ 0 := by linarith
  have hrt_ne : Real.sqrt (3 + v) ≠ 0 := by linarith
  have hs3_ne : Real.sqrt 3 ≠ 0 := by linarith
  have hd0' : 3 * (1 + v) * Real.sqrt 3 + (3 + 4 * v) * Real.sin t * Real.sqrt (3 + v) ≠ 0 := by
    have h1 : 0 < 3 * (1 + v) * Real.sqrt 3 := by positivity
    have h2 : 0 ≤ (3 + 4 * v) * Real.sin t * Real.sqrt (3 + v) := by positivity
    linarith
  have hd1' : (3 + 4 * v) * Real.sqrt 3 + (3 + 5 * v) * Real.sin t * Real.sqrt (3 + v) ≠ 0 := by
    have h1 : 0 < (3 + 4 * v) * Real.sqrt 3 := by positivity
    have h2 : 0 ≤ (3 + 5 * v) * Real.sin t * Real.sqrt (3 + v) := by positivity
    linarith
  have hd2' : Real.sqrt 3 + Real.sin t * Real.sqrt (3 + v) ≠ 0 := by
    have h1 : 0 < Real.sqrt 3 := by linarith
    have h2 : 0 ≤ Real.sin t * Real.sqrt (3 + v) := by positivity
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold H0 R0t
    have hc6 : Real.cos t ^ 6 = v ^ 3 := by simp only [v]; ring
    rw [hc6]
    change (-3 * v - 3 * v ^ 2) / Real.sqrt (3 + v) =
      Real.sin t * ((-3 * v - 4 * v ^ 2) / Real.sqrt 3) +
      v ^ 3 * ((-36 - 56 * v - 16 * v ^ 2) /
        (3 * (3 + v) * (3 * (1 + v) / Real.sqrt (3 + v) + (3 + 4 * v) * Real.sin t / Real.sqrt 3)))
    set D0 := 3 * (1 + v) * Real.sqrt 3 + (3 + 4 * v) * Real.sin t * Real.sqrt (3 + v)
    have hden0 : (-36 - 56 * v - 16 * v ^ 2) /
        (3 * (3 + v) * (3 * (1 + v) / Real.sqrt (3 + v) + (3 + 4 * v) * Real.sin t / Real.sqrt 3)) =
        (-36 - 56 * v - 16 * v ^ 2) * (Real.sqrt (3 + v) * Real.sqrt 3) /
          (3 * (3 + v) * D0) := by
      have h : 3 * (1 + v) / Real.sqrt (3 + v) + (3 + 4 * v) * Real.sin t / Real.sqrt 3 =
          D0 / (Real.sqrt (3 + v) * Real.sqrt 3) := by
        simp only [D0]; field_simp [hrt_ne, hs3_ne]
      rw [h, ← mul_div_assoc, div_div_eq_mul_div]
    rw [hden0]
    field_simp [h3v_ne, hrt_ne, hs3_ne, hd0']
    simp only [D0]
    ring_nf
    simp only [hrt_sq, hs3_sq, hsin_sq]
    ring
  · unfold H1 R1t
    have hc4 : Real.cos t ^ 4 = v ^ 2 := by simp only [v]; ring
    rw [hc4]
    change (9 + 15 * v - 9 * v ^ 2 - 3 * v ^ 3) / (3 + v) / Real.sqrt (3 + v) =
      Real.sin t * ((3 + 5 * v) / Real.sqrt 3) +
      v ^ 2 * (-(13 + 3 * v) / ((3 + v) * Real.sqrt (3 + v)) +
        (42 + 80 * v + 25 * v ^ 2) /
          (3 * (3 + v) * ((3 + 4 * v) / Real.sqrt (3 + v) + (3 + 5 * v) * Real.sin t / Real.sqrt 3)))
    set D1 := (3 + 4 * v) * Real.sqrt 3 + (3 + 5 * v) * Real.sin t * Real.sqrt (3 + v)
    have hden1 : (42 + 80 * v + 25 * v ^ 2) /
        (3 * (3 + v) * ((3 + 4 * v) / Real.sqrt (3 + v) + (3 + 5 * v) * Real.sin t / Real.sqrt 3)) =
        (42 + 80 * v + 25 * v ^ 2) * (Real.sqrt (3 + v) * Real.sqrt 3) /
          (3 * (3 + v) * D1) := by
      have h : (3 + 4 * v) / Real.sqrt (3 + v) + (3 + 5 * v) * Real.sin t / Real.sqrt 3 =
          D1 / (Real.sqrt (3 + v) * Real.sqrt 3) := by
        simp only [D1]; field_simp [hrt_ne, hs3_ne]
      rw [h, ← mul_div_assoc, div_div_eq_mul_div]
    rw [hden1]
    field_simp [h3v_ne, hrt_ne, hs3_ne, hd1']
    simp only [D1]
    ring_nf
    simp only [hrt_sq, hs3_sq, hsin_sq]
    ring
  · unfold H2 R2t
    change (63 / 2 - 27 / 4 * v + 85 / 4 * v ^ 2 + 35 / 4 * v ^ 3 + 5 / 4 * v ^ 4) / (3 + v) ^ 2 /
        Real.sqrt (3 + v) =
      Real.sin t * (7 / (2 * Real.sqrt 3)) +
      v * ((-111 / 4 + 71 / 4 * v + 35 / 4 * v ^ 2 + 5 / 4 * v ^ 3) /
          ((3 + v) ^ 2 * Real.sqrt (3 + v)) +
        (7 / 2) * (2 + v) /
          (3 * (3 + v) * (1 / Real.sqrt (3 + v) + Real.sin t / Real.sqrt 3)))
    have hden2 : 1 / Real.sqrt (3 + v) + Real.sin t / Real.sqrt 3 =
        (Real.sqrt 3 + Real.sin t * Real.sqrt (3 + v)) / (Real.sqrt (3 + v) * Real.sqrt 3) := by
      field_simp [hrt_ne, hs3_ne]
    rw [hden2]
    field_simp [h3v_ne, hrt_ne, hs3_ne, hd2']
    ring_nf
    simp only [hrt_sq, hs3_sq, hsin_sq]
    ring
  · unfold Hm Rmt
    ring

lemma R_cont_and_bounds :
    ContinuousOn R0t (Set.uIcc 0 (Real.pi / 2)) ∧
    ContinuousOn R1t (Set.uIcc 0 (Real.pi / 2)) ∧
    ContinuousOn R2t (Set.uIcc 0 (Real.pi / 2)) ∧
    ContinuousOn Rmt (Set.uIcc 0 (Real.pi / 2)) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      |R0t t| ≤ 20 ∧ |R1t t| ≤ 30 ∧ |R2t t| ≤ 30 ∧ |Rmt t| ≤ 10 := by
  have hpi0 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hd0_ge : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      3 / 2 ≤ 3 * (1 + Real.cos t ^ 2) / Real.sqrt (3 + Real.cos t ^ 2) +
        (3 + 4 * Real.cos t ^ 2) * Real.sin t / Real.sqrt 3 := by
    intro t ht
    have ⟨hsin0, _, _, _, hv0, _, hrt1, hrt2, hs3_1, _⟩ := sin_cos_bounds ht
    have h1 : 3 / 2 ≤ 3 * (1 + Real.cos t ^ 2) / Real.sqrt (3 + Real.cos t ^ 2) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have h2 : 0 ≤ (3 + 4 * Real.cos t ^ 2) * Real.sin t / Real.sqrt 3 := by positivity
    linarith
  have hd1_ge : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      3 / 2 ≤ (3 + 4 * Real.cos t ^ 2) / Real.sqrt (3 + Real.cos t ^ 2) +
        (3 + 5 * Real.cos t ^ 2) * Real.sin t / Real.sqrt 3 := by
    intro t ht
    have ⟨hsin0, _, _, _, hv0, _, hrt1, hrt2, hs3_1, _⟩ := sin_cos_bounds ht
    have h1 : 3 / 2 ≤ (3 + 4 * Real.cos t ^ 2) / Real.sqrt (3 + Real.cos t ^ 2) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have h2 : 0 ≤ (3 + 5 * Real.cos t ^ 2) * Real.sin t / Real.sqrt 3 := by positivity
    linarith
  have hd2_ge : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      1 / 2 ≤ 1 / Real.sqrt (3 + Real.cos t ^ 2) + Real.sin t / Real.sqrt 3 := by
    intro t ht
    have ⟨hsin0, _, _, _, hv0, _, hrt1, hrt2, hs3_1, _⟩ := sin_cos_bounds ht
    have h1 : 1 / 2 ≤ 1 / Real.sqrt (3 + Real.cos t ^ 2) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have h2 : 0 ≤ Real.sin t / Real.sqrt 3 := by positivity
    linarith
  have hv_c : ContinuousOn (fun t : ℝ => Real.cos t ^ 2) (Set.Icc 0 (Real.pi / 2)) :=
    Real.continuous_cos.continuousOn.pow 2
  have hsin_c : ContinuousOn Real.sin (Set.Icc 0 (Real.pi / 2)) :=
    Real.continuous_sin.continuousOn
  have h3v_c : ContinuousOn (fun t : ℝ => 3 + Real.cos t ^ 2) (Set.Icc 0 (Real.pi / 2)) :=
    continuousOn_const.add hv_c
  have hrt_c : ContinuousOn (fun t : ℝ => Real.sqrt (3 + Real.cos t ^ 2)) (Set.Icc 0 (Real.pi / 2)) :=
    Real.continuous_sqrt.comp_continuousOn h3v_c
  have hrt_ne : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), Real.sqrt (3 + Real.cos t ^ 2) ≠ 0 := by
    intro t ht; linarith [(sin_cos_bounds ht).2.2.2.2.2.2.1]
  have hc0 : ContinuousOn R0t (Set.uIcc 0 (Real.pi / 2)) := by
    rw [Set.uIcc_of_le hpi0]
    unfold R0t
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((continuousOn_const.sub (continuousOn_const.mul hv_c)).sub
        (continuousOn_const.mul (hv_c.pow 2)))
    · refine (continuousOn_const.mul h3v_c).mul ?_
      refine ContinuousOn.add ?_ ?_
      · exact (continuousOn_const.mul (continuousOn_const.add hv_c)).div hrt_c hrt_ne
      · exact ((continuousOn_const.add (continuousOn_const.mul hv_c)).mul hsin_c).div_const _
    · intro t ht
      have := hd0_ge t ht
      have hv0 : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
      nlinarith
  have hc1 : ContinuousOn R1t (Set.uIcc 0 (Real.pi / 2)) := by
    rw [Set.uIcc_of_le hpi0]
    unfold R1t
    refine ContinuousOn.add ?_ ?_
    · refine ContinuousOn.div ?_ (h3v_c.mul hrt_c) ?_
      · exact (continuousOn_const.add (continuousOn_const.mul hv_c)).neg
      · intro t ht
        have ⟨_, _, _, _, hv0, _, hrt1, _, _, _⟩ := sin_cos_bounds ht
        nlinarith
    · refine ContinuousOn.div ?_ ?_ ?_
      · exact (continuousOn_const.add (continuousOn_const.mul hv_c)).add
          (continuousOn_const.mul (hv_c.pow 2))
      · refine (continuousOn_const.mul h3v_c).mul ?_
        refine ContinuousOn.add ?_ ?_
        · exact (continuousOn_const.add (continuousOn_const.mul hv_c)).div hrt_c hrt_ne
        · exact ((continuousOn_const.add (continuousOn_const.mul hv_c)).mul hsin_c).div_const _
      · intro t ht
        have := hd1_ge t ht
        have hv0 : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
        nlinarith
  have hc2 : ContinuousOn R2t (Set.uIcc 0 (Real.pi / 2)) := by
    rw [Set.uIcc_of_le hpi0]
    unfold R2t
    refine ContinuousOn.add ?_ ?_
    · refine ContinuousOn.div ?_ ((h3v_c.pow 2).mul hrt_c) ?_
      · exact (((continuousOn_const.add (continuousOn_const.mul hv_c)).add
          (continuousOn_const.mul (hv_c.pow 2))).add (continuousOn_const.mul (hv_c.pow 3)))
      · intro t ht
        have ⟨_, _, _, _, hv0, _, hrt1, _, _, _⟩ := sin_cos_bounds ht
        nlinarith
    · refine ContinuousOn.div ?_ ?_ ?_
      · exact continuousOn_const.mul (continuousOn_const.add hv_c)
      · refine (continuousOn_const.mul h3v_c).mul ?_
        refine ContinuousOn.add ?_ ?_
        · exact continuousOn_const.div hrt_c hrt_ne
        · exact hsin_c.div_const _
      · intro t ht
        have := hd2_ge t ht
        have hv0 : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
        nlinarith
  have hcm : ContinuousOn Rmt (Set.uIcc 0 (Real.pi / 2)) := by
    rw [Set.uIcc_of_le hpi0]
    unfold Rmt HmOverV
    refine ContinuousOn.div ?_ hrt_c hrt_ne
    refine ContinuousOn.div ?_ (((continuousOn_const.add hv_c).pow 2).mul h3v_c) ?_
    · exact ((((continuousOn_const.add (continuousOn_const.mul hv_c)).sub
        (continuousOn_const.mul (hv_c.pow 2))).sub (continuousOn_const.mul (hv_c.pow 3))).sub
        (continuousOn_const.mul (hv_c.pow 4)))
    · intro t ht
      have hv0 : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
      nlinarith
  refine ⟨hc0, hc1, hc2, hcm, ?_⟩
  intro t ht
  have ⟨_, _, _, _, hv0, hv1, hrt1, _, _, _⟩ := sin_cos_bounds ht
  set v := Real.cos t ^ 2
  have hv2 : v ^ 2 ≤ 1 := by nlinarith
  have hv3 : v ^ 3 ≤ 1 := by nlinarith
  have hv4 : v ^ 4 ≤ 1 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold R0t
    change |(-36 - 56 * v - 16 * v ^ 2) /
      (3 * (3 + v) * (3 * (1 + v) / Real.sqrt (3 + v) + (3 + 4 * v) * Real.sin t / Real.sqrt 3))| ≤ 20
    have hd : 13 ≤ 3 * (3 + v) * (3 * (1 + v) / Real.sqrt (3 + v) + (3 + 4 * v) * Real.sin t / Real.sqrt 3) := by
      nlinarith [hd0_ge t ht]
    have hden_pos : 0 < 3 * (3 + v) * (3 * (1 + v) / Real.sqrt (3 + v) + (3 + 4 * v) * Real.sin t / Real.sqrt 3) := by
      linarith
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have hnum : |-36 - 56 * v - 16 * v ^ 2| ≤ 108 := by
      rw [abs_le]; constructor <;> nlinarith
    linarith
  · unfold R1t
    change |-(13 + 3 * v) / ((3 + v) * Real.sqrt (3 + v)) +
      (42 + 80 * v + 25 * v ^ 2) /
        (3 * (3 + v) * ((3 + 4 * v) / Real.sqrt (3 + v) + (3 + 5 * v) * Real.sin t / Real.sqrt 3))| ≤ 30
    have hden1 : 0 < (3 + v) * Real.sqrt (3 + v) := by nlinarith
    have ht1 : |-(13 + 3 * v) / ((3 + v) * Real.sqrt (3 + v))| ≤ 6 := by
      rw [abs_div, abs_of_pos hden1, div_le_iff₀ hden1]
      have hnum : |-(13 + 3 * v)| ≤ 16 := by rw [abs_le]; constructor <;> linarith
      nlinarith
    have hd : 13 ≤ 3 * (3 + v) * ((3 + 4 * v) / Real.sqrt (3 + v) + (3 + 5 * v) * Real.sin t / Real.sqrt 3) := by
      nlinarith [hd1_ge t ht]
    have hden2 : 0 < 3 * (3 + v) * ((3 + 4 * v) / Real.sqrt (3 + v) + (3 + 5 * v) * Real.sin t / Real.sqrt 3) := by
      linarith
    have ht2 : |(42 + 80 * v + 25 * v ^ 2) / (3 * (3 + v) *
        ((3 + 4 * v) / Real.sqrt (3 + v) + (3 + 5 * v) * Real.sin t / Real.sqrt 3))| ≤ 15 := by
      rw [abs_div, abs_of_pos hden2, div_le_iff₀ hden2]
      have hnum : |42 + 80 * v + 25 * v ^ 2| ≤ 147 := by
        rw [abs_le]; constructor <;> nlinarith
      linarith
    calc _ ≤ |-(13 + 3 * v) / ((3 + v) * Real.sqrt (3 + v))| +
            |(42 + 80 * v + 25 * v ^ 2) / (3 * (3 + v) *
              ((3 + 4 * v) / Real.sqrt (3 + v) + (3 + 5 * v) * Real.sin t / Real.sqrt 3))| :=
          abs_add_le _ _
      _ ≤ 30 := by linarith
  · unfold R2t
    change |(-111 / 4 + 71 / 4 * v + 35 / 4 * v ^ 2 + 5 / 4 * v ^ 3) /
        ((3 + v) ^ 2 * Real.sqrt (3 + v)) +
      (7 / 2) * (2 + v) /
        (3 * (3 + v) * (1 / Real.sqrt (3 + v) + Real.sin t / Real.sqrt 3))| ≤ 30
    have hden1 : 0 < (3 + v) ^ 2 * Real.sqrt (3 + v) := by nlinarith
    have ht1 : |(-111 / 4 + 71 / 4 * v + 35 / 4 * v ^ 2 + 5 / 4 * v ^ 3) /
        ((3 + v) ^ 2 * Real.sqrt (3 + v))| ≤ 10 := by
      rw [abs_div, abs_of_pos hden1, div_le_iff₀ hden1]
      have hnum : |-111 / 4 + 71 / 4 * v + 35 / 4 * v ^ 2 + 5 / 4 * v ^ 3| ≤ 60 := by
        rw [abs_le]; constructor <;> nlinarith
      nlinarith
    have hd : 4 ≤ 3 * (3 + v) * (1 / Real.sqrt (3 + v) + Real.sin t / Real.sqrt 3) := by
      nlinarith [hd2_ge t ht]
    have hden2 : 0 < 3 * (3 + v) * (1 / Real.sqrt (3 + v) + Real.sin t / Real.sqrt 3) := by
      linarith
    have ht2 : |(7 / 2) * (2 + v) /
        (3 * (3 + v) * (1 / Real.sqrt (3 + v) + Real.sin t / Real.sqrt 3))| ≤ 5 := by
      rw [abs_div, abs_of_pos hden2, div_le_iff₀ hden2]
      have hnum : |(7 / 2) * (2 + v)| ≤ 11 := by rw [abs_le]; constructor <;> linarith
      linarith
    calc _ ≤ |(-111 / 4 + 71 / 4 * v + 35 / 4 * v ^ 2 + 5 / 4 * v ^ 3) /
            ((3 + v) ^ 2 * Real.sqrt (3 + v))| +
            |(7 / 2) * (2 + v) /
              (3 * (3 + v) * (1 / Real.sqrt (3 + v) + Real.sin t / Real.sqrt 3))| :=
          abs_add_le _ _
      _ ≤ 30 := by linarith
  · unfold Rmt HmOverV
    change |((7 / 2 + 17 / 6 * v - 7 / 12 * v ^ 2 - 2 / 3 * v ^ 3 - 1 / 12 * v ^ 4) /
      ((2 + v) ^ 2 * (3 + v))) / Real.sqrt (3 + v)| ≤ 10
    have hden1 : 0 < (2 + v) ^ 2 * (3 + v) := by nlinarith
    have hden2 : 0 < Real.sqrt (3 + v) := by linarith
    rw [abs_div, abs_div, abs_of_pos hden1, abs_of_pos hden2]
    have h1 : |7 / 2 + 17 / 6 * v - 7 / 12 * v ^ 2 - 2 / 3 * v ^ 3 - 1 / 12 * v ^ 4| ≤ 10 := by
      rw [abs_le]; constructor <;> nlinarith
    have h2 : |7 / 2 + 17 / 6 * v - 7 / 12 * v ^ 2 - 2 / 3 * v ^ 3 - 1 / 12 * v ^ 4| /
        ((2 + v) ^ 2 * (3 + v)) ≤ 10 := by
      rw [div_le_iff₀ hden1]; nlinarith
    rw [div_le_iff₀ hden2]
    nlinarith

lemma kernel_replace_bounds {y : ℝ} (hy : 0 ≤ y) {z α : ℂ}
    (hz_re : 0 < z.re) (hsq : z ^ 2 = (y : ℂ) ^ 2 - α) :
    ‖(y : ℂ) ^ 2 / z - (y : ℂ)‖ ≤ ‖α‖ / ‖z‖ ∧
    ‖(y : ℂ) ^ 4 / z - (y : ℂ) ^ 3 - α / 2 * (y : ℂ)‖ ≤ ‖α‖ ^ 2 / ‖z‖ ∧
    ‖(y : ℂ) ^ 6 / z - (y : ℂ) ^ 5 - α / 2 * (y : ℂ) ^ 3 - 3 * α ^ 2 / 8 * (y : ℂ)‖ ≤
      5 / 2 * ‖α‖ ^ 3 / ‖z‖ := by
  have hz_ne : z ≠ 0 := fun h => by rw [h] at hz_re; norm_num at hz_re
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hyz_sq : y ^ 2 + ‖z‖ ^ 2 ≤ ‖(y : ℂ) + z‖ ^ 2 := by
    have h1 : ‖(y : ℂ) + z‖ ^ 2 = (y + z.re) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith
  have hy_le : y ≤ ‖(y : ℂ) + z‖ := by
    have : y ^ 2 ≤ ‖(y : ℂ) + z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
    nlinarith [norm_nonneg ((y : ℂ) + z)]
  have hz_le : ‖z‖ ≤ ‖(y : ℂ) + z‖ := by
    have : ‖z‖ ^ 2 ≤ ‖(y : ℂ) + z‖ ^ 2 := by nlinarith [sq_nonneg y]
    nlinarith [norm_nonneg ((y : ℂ) + z)]
  have hyz_pos : 0 < ‖(y : ℂ) + z‖ := lt_of_lt_of_le hz_pos hz_le
  have hyz_ne : (y : ℂ) + z ≠ 0 := norm_pos_iff.mp hyz_pos
  have hα_eq : α = (y : ℂ) ^ 2 - z ^ 2 := by rw [hsq]; ring
  have hyc_norm : ‖(y : ℂ)‖ = y := by rw [Complex.norm_real, Real.norm_of_nonneg hy]
  refine ⟨?_, ?_, ?_⟩
  · have hid : (y : ℂ) ^ 2 / z - (y : ℂ) = α * (y : ℂ) / (z * ((y : ℂ) + z)) := by
      field_simp [hz_ne, hyz_ne]
      rw [hα_eq]; ring
    rw [hid, norm_div, norm_mul, norm_mul, hyc_norm]
    rw [div_le_div_iff₀ (mul_pos hz_pos hyz_pos) hz_pos]
    have : ‖α‖ * y * ‖z‖ ≤ ‖α‖ * ‖(y : ℂ) + z‖ * ‖z‖ := by
      have := mul_le_mul_of_nonneg_left hy_le (norm_nonneg α)
      exact mul_le_mul_of_nonneg_right this hz_pos.le
    linarith
  · have hid : (y : ℂ) ^ 4 / z - (y : ℂ) ^ 3 - α / 2 * (y : ℂ) =
        α ^ 2 * (y : ℂ) * (2 * (y : ℂ) + z) / (2 * z * ((y : ℂ) + z) ^ 2) := by
      field_simp [hz_ne, hyz_ne]
      rw [hα_eq]; ring
    rw [hid, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, hyc_norm]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have h2yz : ‖2 * (y : ℂ) + z‖ ≤ 2 * ‖(y : ℂ) + z‖ := by
      have : 2 * (y : ℂ) + z = (y : ℂ) + ((y : ℂ) + z) := by ring
      rw [this]
      calc ‖(y : ℂ) + ((y : ℂ) + z)‖ ≤ ‖(y : ℂ)‖ + ‖(y : ℂ) + z‖ := norm_add_le _ _
      _ = y + ‖(y : ℂ) + z‖ := by rw [hyc_norm]
      _ ≤ 2 * ‖(y : ℂ) + z‖ := by linarith
    have hden_pos : 0 < 2 * ‖z‖ * ‖(y : ℂ) + z‖ ^ 2 := by positivity
    rw [div_le_div_iff₀ hden_pos hz_pos]
    have hprod : y * ‖2 * (y : ℂ) + z‖ ≤ 2 * ‖(y : ℂ) + z‖ ^ 2 := by
      have := mul_le_mul hy_le h2yz (norm_nonneg _) hyz_pos.le
      nlinarith
    have := mul_le_mul_of_nonneg_left hprod (sq_nonneg ‖α‖)
    nlinarith
  · have hid : (y : ℂ) ^ 6 / z - (y : ℂ) ^ 5 - α / 2 * (y : ℂ) ^ 3 - 3 * α ^ 2 / 8 * (y : ℂ) =
        α ^ 3 * (y : ℂ) * (8 * (y : ℂ) ^ 2 + 9 * (y : ℂ) * z + 3 * z ^ 2) /
          (8 * z * ((y : ℂ) + z) ^ 3) := by
      field_simp [hz_ne, hyz_ne]
      rw [hα_eq]; ring
    rw [hid, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, hyc_norm]
    have h8 : ‖(8 : ℂ)‖ = 8 := by norm_num
    have h9 : ‖(9 : ℂ)‖ = 9 := by norm_num
    have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
    rw [h8]
    have hq : ‖8 * (y : ℂ) ^ 2 + 9 * (y : ℂ) * z + 3 * z ^ 2‖ ≤ 20 * ‖(y : ℂ) + z‖ ^ 2 := by
      calc _ ≤ ‖8 * (y : ℂ) ^ 2 + 9 * (y : ℂ) * z‖ + ‖3 * z ^ 2‖ := norm_add_le _ _
        _ ≤ ‖8 * (y : ℂ) ^ 2‖ + ‖9 * (y : ℂ) * z‖ + ‖3 * z ^ 2‖ := by gcongr; exact norm_add_le _ _
        _ = 8 * y ^ 2 + 9 * y * ‖z‖ + 3 * ‖z‖ ^ 2 := by
            rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, h8, h9, h3, hyc_norm]
        _ ≤ 20 * ‖(y : ℂ) + z‖ ^ 2 := by nlinarith
    have hden_pos : 0 < 8 * ‖z‖ * ‖(y : ℂ) + z‖ ^ 3 := by positivity
    rw [div_le_div_iff₀ hden_pos hz_pos]
    have hprod : y * ‖8 * (y : ℂ) ^ 2 + 9 * (y : ℂ) * z + 3 * z ^ 2‖ ≤ 20 * ‖(y : ℂ) + z‖ ^ 3 := by
      have := mul_le_mul hy_le hq (norm_nonneg _) hyz_pos.le
      nlinarith
    have := mul_le_mul_of_nonneg_left hprod (pow_nonneg (norm_nonneg α) 3)
    nlinarith

/-! ### Section 6: Exact FTC evaluation of the four real definite integrals on [0, π/2] -/

noncomputable def wCoord (t : ℝ) : ℝ := Real.sin t / Real.sqrt (3 + Real.cos t ^ 2)

lemma wCoord_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    0 ≤ wCoord t ∧ wCoord t ≤ 1 / Real.sqrt 3 ∧
    wCoord t ^ 2 ≤ 1 / 3 ∧ 0 < 3 - wCoord t ^ 2 ∧
    0 < Real.sqrt 3 - wCoord t ∧ 0 < Real.sqrt 3 + wCoord t ∧
    1 ≤ 1 + Real.sqrt 3 * wCoord t ∧ 1 ≤ 1 + wCoord t ^ 2 := by
  have ⟨hsin0, hsin1, _, _, hv0, hv1, hrt1, hrt2, hs3_1, hs3_2⟩ := sin_cos_bounds ht
  have hsq : wCoord t ^ 2 = (1 - Real.cos t ^ 2) / (3 + Real.cos t ^ 2) := by
    unfold wCoord
    rw [div_pow, Real.sq_sqrt (by linarith)]
    have : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
    rw [this]
  have hw0 : 0 ≤ wCoord t := div_nonneg hsin0 (by linarith)
  have hw2 : wCoord t ^ 2 ≤ 1 / 3 := by
    rw [hsq, div_le_iff₀ (by linarith)]
    linarith
  have hw1 : wCoord t ≤ 1 / Real.sqrt 3 := by
    have hsq3 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ Real.sqrt 3)]
  have hsub : 0 < Real.sqrt 3 - wCoord t := by
    have h1 : 1 / Real.sqrt 3 < Real.sqrt 3 := by
      rw [div_lt_iff₀ (by linarith)]
      rw [← sq, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  refine ⟨hw0, hw1, hw2, by linarith, hsub, by linarith, by nlinarith, by nlinarith⟩

lemma hasDerivAt_wCoord (t : ℝ) :
    HasDerivAt wCoord
      (4 * Real.cos t / ((3 + Real.cos t ^ 2) * Real.sqrt (3 + Real.cos t ^ 2))) t := by
  have h3v_pos : 0 < 3 + Real.cos t ^ 2 := by linarith [sq_nonneg (Real.cos t)]
  have hrt_pos : 0 < Real.sqrt (3 + Real.cos t ^ 2) := Real.sqrt_pos.mpr h3v_pos
  have h1 : HasDerivAt (fun x : ℝ => 3 + Real.cos x ^ 2) (-2 * Real.cos t * Real.sin t) t := by
    refine hasDerivAt_eq ((hasDerivAt_const t (3 : ℝ)).add ((Real.hasDerivAt_cos t).pow 2))
      (fun _ => rfl) ?_
    norm_num
  have hrt : HasDerivAt (fun x : ℝ => Real.sqrt (3 + Real.cos x ^ 2))
      (-(Real.cos t * Real.sin t) / Real.sqrt (3 + Real.cos t ^ 2)) t := by
    refine hasDerivAt_eq (h1.sqrt h3v_pos.ne') (fun _ => rfl) ?_
    field_simp [hrt_pos.ne']
  refine hasDerivAt_eq ((Real.hasDerivAt_sin t).div hrt hrt_pos.ne') (fun _ => rfl) ?_
  have hsq : Real.sqrt (3 + Real.cos t ^ 2) ^ 2 = 3 + Real.cos t ^ 2 := Real.sq_sqrt h3v_pos.le
  have hsc : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
  field_simp [h3v_pos.ne', hrt_pos.ne']
  ring_nf
  simp only [hsq, hsc]
  ring

lemma integral_g_const :
    ∫ t in (0 : ℝ)..(Real.pi / 2), (2 / Real.sqrt 3) * Real.cos t ^ 5 * R0t t = -4 / 3 := by
  have hpi0 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  let F : ℝ → ℝ := fun t => (2 / Real.sqrt 3) *
    (-3 / 2 * Real.sin t * Real.sqrt (3 + Real.cos t ^ 2) +
      (-3 / 2 * Real.cos t ^ 2 - Real.cos t ^ 4) / Real.sqrt 3)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F ((2 / Real.sqrt 3) * Real.cos t ^ 5 * R0t t) t := by
    intro t ht
    rw [Set.uIcc_of_le hpi0] at ht
    have h3v_pos : 0 < 3 + Real.cos t ^ 2 := by linarith [sq_nonneg (Real.cos t)]
    have hrt_pos : 0 < Real.sqrt (3 + Real.cos t ^ 2) := Real.sqrt_pos.mpr h3v_pos
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : HasDerivAt (fun x : ℝ => 3 + Real.cos x ^ 2) (-2 * Real.cos t * Real.sin t) t := by
      refine hasDerivAt_eq ((hasDerivAt_const t (3 : ℝ)).add ((Real.hasDerivAt_cos t).pow 2))
        (fun _ => rfl) ?_
      norm_num
    have hrt := h1.sqrt h3v_pos.ne'
    have hterm1 := ((Real.hasDerivAt_sin t).const_mul (-3 / 2 : ℝ)).mul hrt
    have hc2 := ((Real.hasDerivAt_cos t).pow 2).const_mul (-3 / 2 : ℝ)
    have hc4 := (Real.hasDerivAt_cos t).pow 4
    have hterm2 := (hc2.sub hc4).div_const (Real.sqrt 3)
    have hF := (hterm1.add hterm2).const_mul (2 / Real.sqrt 3)
    refine hasDerivAt_eq hF (fun _ => rfl) ?_
    by_cases hcos : Real.cos t = 0
    · simp [hcos]
    · have ⟨hR0, _, _, _⟩ := R_decomp ht
      have hsq : Real.sqrt (3 + Real.cos t ^ 2) ^ 2 = 3 + Real.cos t ^ 2 := Real.sq_sqrt h3v_pos.le
      have hsc : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
      have hR0' : Real.cos t ^ 6 * R0t t =
          (-3 * Real.cos t ^ 2 - 3 * (Real.cos t ^ 2) ^ 2) / Real.sqrt (3 + Real.cos t ^ 2) -
          Real.sin t * ((-3 * Real.cos t ^ 2 - 4 * (Real.cos t ^ 2) ^ 2) / Real.sqrt 3) := by
        unfold H0 at hR0; linarith
      have hR0_eq : Real.cos t ^ 5 * R0t t =
          (-3 * Real.cos t * (1 + Real.cos t ^ 2)) / Real.sqrt (3 + Real.cos t ^ 2) +
          Real.sin t * (3 * Real.cos t + 4 * Real.cos t ^ 3) / Real.sqrt 3 := by
        apply mul_left_cancel₀ hcos
        rw [show Real.cos t * (Real.cos t ^ 5 * R0t t) = Real.cos t ^ 6 * R0t t by ring, hR0']
        field_simp [hrt_pos.ne', hs3_pos.ne']
        ring
      rw [mul_assoc (2 / Real.sqrt 3), hR0_eq]
      norm_num
      field_simp [hrt_pos.ne', hs3_pos.ne']
      ring_nf
      simp only [hsq, hsc]
      ring
  have hcont : ContinuousOn (fun t : ℝ => (2 / Real.sqrt 3) * Real.cos t ^ 5 * R0t t)
      (Set.uIcc 0 (Real.pi / 2)) :=
    (continuousOn_const.mul (Real.continuous_cos.continuousOn.pow 5)).mul R_cont_and_bounds.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  simp only [F, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero]
  field_simp [hs3_ne]
  ring_nf
  simp only [hs3_sq]
  ring

lemma integral_g_is :
    ∫ t in (0 : ℝ)..(Real.pi / 2), (2 / Real.sqrt 3) * Real.cos t ^ 3 * (R0t t + R1t t) = -4 / 3 := by
  have hpi0 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  let f : ℝ → ℝ := fun u => (6 * u - 12 * u / (1 + u ^ 2)) / Real.sqrt 3
  let F : ℝ → ℝ := fun t => f (wCoord t) + Real.cos t ^ 2 / 3
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F ((2 / Real.sqrt 3) * Real.cos t ^ 3 * (R0t t + R1t t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hpi0] at ht
    set u := wCoord t
    have hu1 : 1 + u ^ 2 ≠ 0 := by nlinarith [sq_nonneg u]
    have hdf : HasDerivAt f (((-6 + 24 * u ^ 2 + 6 * u ^ 4) / (1 + u ^ 2) ^ 2) / Real.sqrt 3) u := by
      have h1 : HasDerivAt (fun x : ℝ => 6 * x) 6 u :=
        hasDerivAt_eq ((hasDerivAt_id u).const_mul (6 : ℝ)) (fun _ => rfl) (by norm_num)
      have h2 : HasDerivAt (fun x : ℝ => 12 * x) 12 u :=
        hasDerivAt_eq ((hasDerivAt_id u).const_mul (12 : ℝ)) (fun _ => rfl) (by norm_num)
      have h3 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * u) u :=
        hasDerivAt_eq ((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).pow 2))
          (fun _ => rfl) (by norm_num)
      refine hasDerivAt_eq ((h1.sub (h2.div h3 hu1)).div_const (Real.sqrt 3)) (fun _ => rfl) ?_
      field_simp [hu1, hs3_pos.ne']
      ring
    have hc2 : HasDerivAt (fun x : ℝ => Real.cos x ^ 2 / 3) (-2 * Real.cos t * Real.sin t / 3) t :=
      hasDerivAt_eq (((Real.hasDerivAt_cos t).pow 2).div_const (3 : ℝ))
        (fun _ => rfl) (by norm_num)
    have hF := (hdf.comp t (hasDerivAt_wCoord t)).add hc2
    refine hasDerivAt_eq hF (fun _ => rfl) ?_
    by_cases hcos : Real.cos t = 0
    · simp [hcos]
    · have ⟨hR0, hR1, _, _⟩ := R_decomp ht
      have h3v_pos : 0 < 3 + Real.cos t ^ 2 := by linarith [sq_nonneg (Real.cos t)]
      have hrt_pos : 0 < Real.sqrt (3 + Real.cos t ^ 2) := Real.sqrt_pos.mpr h3v_pos
      have hrt_sq : Real.sqrt (3 + Real.cos t ^ 2) ^ 2 = 3 + Real.cos t ^ 2 := Real.sq_sqrt h3v_pos.le
      have hsc : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
      have hR01 : Real.cos t ^ 3 * (R0t t + R1t t) =
          3 * Real.cos t * (1 - 4 * Real.cos t ^ 2 - Real.cos t ^ 4) /
            ((3 + Real.cos t ^ 2) * Real.sqrt (3 + Real.cos t ^ 2)) -
          Real.cos t * Real.sin t / Real.sqrt 3 := by
        apply mul_left_cancel₀ (pow_ne_zero 3 hcos)
        have hlhs : Real.cos t ^ 3 * (Real.cos t ^ 3 * (R0t t + R1t t)) =
            Real.cos t ^ 6 * R0t t + Real.cos t ^ 2 * (Real.cos t ^ 4 * R1t t) := by ring
        rw [hlhs]
        have h1 : Real.cos t ^ 6 * R0t t =
            H0 (Real.cos t ^ 2) / Real.sqrt (3 + Real.cos t ^ 2) -
            Real.sin t * ((-3 * Real.cos t ^ 2 - 4 * (Real.cos t ^ 2) ^ 2) / Real.sqrt 3) := by linarith
        have h2 : Real.cos t ^ 4 * R1t t =
            H1 (Real.cos t ^ 2) / Real.sqrt (3 + Real.cos t ^ 2) -
            Real.sin t * ((3 + 5 * Real.cos t ^ 2) / Real.sqrt 3) := by linarith
        rw [h1, h2]
        unfold H0 H1
        field_simp [h3v_pos.ne', hrt_pos.ne', hs3_pos.ne']
        ring
      rw [mul_assoc (2 / Real.sqrt 3), hR01]
      have hu2 : u ^ 2 = Real.sin t ^ 2 / (3 + Real.cos t ^ 2) := by
        simp only [u, wCoord]; rw [div_pow, hrt_sq]
      have hu4 : u ^ 4 = (Real.sin t ^ 2 / (3 + Real.cos t ^ 2)) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hu2]
      have h1u : 1 + u ^ 2 = 4 / (3 + Real.cos t ^ 2) := by
        rw [hu2, hsc]; field_simp [h3v_pos.ne']; ring
      have hpol : (-6 + 24 * (Real.sin t ^ 2 / (3 + Real.cos t ^ 2)) +
          6 * (Real.sin t ^ 2 / (3 + Real.cos t ^ 2)) ^ 2) / (4 / (3 + Real.cos t ^ 2)) ^ 2 *
          (4 * Real.cos t / ((3 + Real.cos t ^ 2) * Real.sqrt (3 + Real.cos t ^ 2))) =
          6 * Real.cos t * (1 - 4 * Real.cos t ^ 2 - Real.cos t ^ 4) /
            ((3 + Real.cos t ^ 2) * Real.sqrt (3 + Real.cos t ^ 2)) := by
        have hsc4 : Real.sin t ^ 4 = (1 - Real.cos t ^ 2) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hsc]
        field_simp [h3v_pos.ne', hrt_pos.ne']
        ring_nf
        simp only [hsc, hsc4]
        ring
      rw [h1u, hu2, hu4]
      calc ((-6 + 24 * (Real.sin t ^ 2 / (3 + Real.cos t ^ 2)) +
            6 * (Real.sin t ^ 2 / (3 + Real.cos t ^ 2)) ^ 2) / (4 / (3 + Real.cos t ^ 2)) ^ 2) /
            Real.sqrt 3 * (4 * Real.cos t / ((3 + Real.cos t ^ 2) * Real.sqrt (3 + Real.cos t ^ 2))) +
            -2 * Real.cos t * Real.sin t / 3
          = ((-6 + 24 * (Real.sin t ^ 2 / (3 + Real.cos t ^ 2)) +
              6 * (Real.sin t ^ 2 / (3 + Real.cos t ^ 2)) ^ 2) / (4 / (3 + Real.cos t ^ 2)) ^ 2 *
              (4 * Real.cos t / ((3 + Real.cos t ^ 2) * Real.sqrt (3 + Real.cos t ^ 2)))) /
              Real.sqrt 3 + -2 * Real.cos t * Real.sin t / 3 := by ring
        _ = (6 * Real.cos t * (1 - 4 * Real.cos t ^ 2 - Real.cos t ^ 4) /
              ((3 + Real.cos t ^ 2) * Real.sqrt (3 + Real.cos t ^ 2))) / Real.sqrt 3 +
            -2 * Real.cos t * Real.sin t / 3 := by rw [hpol]
        _ = (2 / Real.sqrt 3) * (3 * Real.cos t * (1 - 4 * Real.cos t ^ 2 - Real.cos t ^ 4) /
              ((3 + Real.cos t ^ 2) * Real.sqrt (3 + Real.cos t ^ 2)) -
              Real.cos t * Real.sin t / Real.sqrt 3) := by
            field_simp [h3v_pos.ne', hrt_pos.ne', hs3_pos.ne']
            ring_nf
            simp only [hs3_sq]
            ring
  have hcont : ContinuousOn (fun t : ℝ => (2 / Real.sqrt 3) * Real.cos t ^ 3 * (R0t t + R1t t))
      (Set.uIcc 0 (Real.pi / 2)) :=
    (continuousOn_const.mul (Real.continuous_cos.continuousOn.pow 3)).mul
      (R_cont_and_bounds.1.add R_cont_and_bounds.2.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hw_pi2 : wCoord (Real.pi / 2) = 1 / Real.sqrt 3 := by
    simp [wCoord, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hw_0 : wCoord 0 = 0 := by simp [wCoord]
  have hinv3 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hs3_sq]
  simp only [F, f, hw_pi2, hw_0, hinv3, Real.cos_pi_div_two, Real.cos_zero]
  field_simp [hs3_pos.ne']
  ring_nf
  simp only [hs3_sq]
  ring

lemma integral_g_m :
    ∫ t in (0 : ℝ)..(Real.pi / 2), (2 / Real.sqrt 3) * Real.cos t * Rmt t = Real.log 2 / 6 := by
  have hpi0 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let f : ℝ → ℝ := fun u =>
    (u / 2 - 2 / 3 * u / (3 - u ^ 2) - u / (3 * (1 + u ^ 2)) +
      1 / (2 * Real.sqrt 3) * Real.log ((Real.sqrt 3 + u) / (Real.sqrt 3 - u))) / Real.sqrt 3
  let F : ℝ → ℝ := fun t => f (wCoord t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F ((2 / Real.sqrt 3) * Real.cos t * Rmt t) t := by
    intro t ht
    rw [Set.uIcc_of_le hpi0] at ht
    set u := wCoord t
    have ⟨_, _, _, h3u, hs3mu, hs3pu, _, h1u⟩ := wCoord_bounds ht
    have h1u_ne : 1 + u ^ 2 ≠ 0 := by linarith
    have h3u_ne : 3 - u ^ 2 ≠ 0 := h3u.ne'
    have hq_pos : 0 < (Real.sqrt 3 + u) / (Real.sqrt 3 - u) := div_pos hs3pu hs3mu
    have hdf : HasDerivAt f
        (((5 / 2 + 34 / 3 * u ^ 2 - 17 / 3 * u ^ 4 - 10 / 3 * u ^ 6 + 1 / 2 * u ^ 8) /
          ((3 - u ^ 2) ^ 2 * (1 + u ^ 2) ^ 2)) / Real.sqrt 3) u := by
      have ht1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) u :=
        hasDerivAt_eq ((hasDerivAt_id u).div_const (2 : ℝ)) (fun _ => rfl) rfl
      have ht2 : HasDerivAt (fun x : ℝ => 2 / 3 * x / (3 - x ^ 2))
          ((2 / 3 * (3 - u ^ 2) - 2 / 3 * u * (-2 * u)) / (3 - u ^ 2) ^ 2) u := by
        have hnum : HasDerivAt (fun x : ℝ => 2 / 3 * x) (2 / 3) u :=
          hasDerivAt_eq ((hasDerivAt_id u).const_mul (2 / 3 : ℝ)) (fun _ => rfl) (by norm_num)
        have hden : HasDerivAt (fun x : ℝ => 3 - x ^ 2) (-2 * u) u :=
          hasDerivAt_eq ((hasDerivAt_const u (3 : ℝ)).sub ((hasDerivAt_id u).pow 2))
            (fun _ => rfl) (by norm_num)
        exact hasDerivAt_eq (hnum.div hden h3u_ne) (fun _ => rfl) rfl
      have ht3 : HasDerivAt (fun x : ℝ => x / (3 * (1 + x ^ 2)))
          ((1 * (3 * (1 + u ^ 2)) - u * (6 * u)) / (3 * (1 + u ^ 2)) ^ 2) u := by
        have hden : HasDerivAt (fun x : ℝ => 3 * (1 + x ^ 2)) (6 * u) u :=
          hasDerivAt_eq (((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).pow 2)).const_mul (3 : ℝ))
            (fun _ => rfl) (by norm_num; ring)
        exact hasDerivAt_eq ((hasDerivAt_id u).div hden (mul_ne_zero (by norm_num) h1u_ne))
          (fun _ => rfl) rfl
      have ht4 : HasDerivAt (fun x : ℝ => 1 / (2 * Real.sqrt 3) *
            Real.log ((Real.sqrt 3 + x) / (Real.sqrt 3 - x)))
          (1 / (3 - u ^ 2)) u := by
        have hnum : HasDerivAt (fun x : ℝ => Real.sqrt 3 + x) 1 u :=
          hasDerivAt_eq ((hasDerivAt_const u (Real.sqrt 3)).add (hasDerivAt_id u))
            (fun _ => rfl) (by norm_num)
        have hden : HasDerivAt (fun x : ℝ => Real.sqrt 3 - x) (-1) u :=
          hasDerivAt_eq ((hasDerivAt_const u (Real.sqrt 3)).sub (hasDerivAt_id u))
            (fun _ => rfl) (by norm_num)
        have hrat := hnum.div hden hs3mu.ne'
        have hlog := (hrat.log hq_pos.ne').const_mul (1 / (2 * Real.sqrt 3))
        refine hasDerivAt_eq hlog (fun _ => rfl) ?_
        simp only [Pi.div_apply]
        field_simp [hs3_pos.ne', hs3mu.ne', hs3pu.ne', h3u_ne]
        ring_nf
        simp only [hs3_sq]
        field_simp [h3u_ne]
        ring
      refine hasDerivAt_eq ((((ht1.sub ht2).sub ht3).add ht4).div_const (Real.sqrt 3))
        (fun _ => rfl) ?_
      field_simp [hs3_pos.ne', h3u_ne, h1u_ne]
      ring
    refine hasDerivAt_eq (hdf.comp t (hasDerivAt_wCoord t)) (fun _ => rfl) ?_
    have h3v_pos : 0 < 3 + Real.cos t ^ 2 := by linarith [sq_nonneg (Real.cos t)]
    have hrt_pos : 0 < Real.sqrt (3 + Real.cos t ^ 2) := Real.sqrt_pos.mpr h3v_pos
    have hrt_sq : Real.sqrt (3 + Real.cos t ^ 2) ^ 2 = 3 + Real.cos t ^ 2 := Real.sq_sqrt h3v_pos.le
    have hsc : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
    have hu2 : u ^ 2 = (1 - Real.cos t ^ 2) / (3 + Real.cos t ^ 2) := by
      simp only [u, wCoord]; rw [div_pow, hrt_sq, hsc]
    have hu4 : u ^ 4 = ((1 - Real.cos t ^ 2) / (3 + Real.cos t ^ 2)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hu2]
    have hu6 : u ^ 6 = ((1 - Real.cos t ^ 2) / (3 + Real.cos t ^ 2)) ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hu2]
    have hu8 : u ^ 8 = ((1 - Real.cos t ^ 2) / (3 + Real.cos t ^ 2)) ^ 4 := by
      rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, hu2]
    have h3mu2 : 3 - u ^ 2 = 4 * (2 + Real.cos t ^ 2) / (3 + Real.cos t ^ 2) := by
      rw [hu2]; field_simp [h3v_pos.ne']; ring
    have h1pu2 : 1 + u ^ 2 = 4 / (3 + Real.cos t ^ 2) := by
      rw [hu2]; field_simp [h3v_pos.ne']; ring
    rw [h3mu2, h1pu2, hu2, hu4, hu6, hu8]
    unfold Rmt HmOverV
    have h2v_ne : 2 + Real.cos t ^ 2 ≠ 0 := by linarith [sq_nonneg (Real.cos t)]
    field_simp [hs3_pos.ne', h3v_pos.ne', hrt_pos.ne', h2v_ne]
    ring
  have hcont : ContinuousOn (fun t : ℝ => (2 / Real.sqrt 3) * Real.cos t * Rmt t)
      (Set.uIcc 0 (Real.pi / 2)) :=
    (continuousOn_const.mul Real.continuous_cos.continuousOn).mul R_cont_and_bounds.2.2.2.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hw_pi2 : wCoord (Real.pi / 2) = 1 / Real.sqrt 3 := by
    simp [wCoord, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hw_0 : wCoord 0 = 0 := by simp [wCoord]
  have hrat : (Real.sqrt 3 + 1 / Real.sqrt 3) / (Real.sqrt 3 - 1 / Real.sqrt 3) = 2 := by
    have hden : Real.sqrt 3 - 1 / Real.sqrt 3 ≠ 0 := by
      have : 1 / Real.sqrt 3 < Real.sqrt 3 := by
        rw [div_lt_iff₀ hs3_pos, ← sq, hs3_sq]; norm_num
      linarith
    field_simp [hs3_pos.ne', hden]
    ring_nf
    simp only [hs3_sq]
    ring
  have hrat0 : (Real.sqrt 3 + 0) / (Real.sqrt 3 - 0) = 1 := by
    simp [div_self hs3_pos.ne']
  have hinv3 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hs3_sq]
  simp only [F, f, hw_pi2, hw_0, hrat, hrat0, hinv3, Real.log_one]
  field_simp [hs3_pos.ne']
  ring_nf
  simp only [hs3_sq]
  ring

lemma integral_g_s2 :
    ∫ t in (0 : ℝ)..(Real.pi / 2),
      (2 / Real.sqrt 3) * Real.cos t *
        ((Real.cos t ^ 2 - 3 / 2) * R0t t - R1t t + R2t t) =
      7 / 4 + Real.log 3 / 2 := by
  have hpi0 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hs3_sq]
  have hs3_4 : Real.sqrt 3 ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hs3_sq]; norm_num
  have hs3_5 : Real.sqrt 3 ^ 5 = 9 * Real.sqrt 3 := by rw [pow_succ, hs3_4]
  have hs3_6 : Real.sqrt 3 ^ 6 = 27 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hs3_sq]; norm_num
  let f : ℝ → ℝ := fun u =>
    (1 / Real.sqrt 3) * (-3 * u - 3 / 2 * u ^ 3 + 5 * u / (1 + u ^ 2)) -
      2 / (3 * (1 + Real.sqrt 3 * u)) - 16 / (3 * (1 + u ^ 2)) +
      Real.log (1 + Real.sqrt 3 * u) - Real.log (1 + u ^ 2) / 2
  let F : ℝ → ℝ := fun t => f (wCoord t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F
        ((2 / Real.sqrt 3) * Real.cos t *
          ((Real.cos t ^ 2 - 3 / 2) * R0t t - R1t t + R2t t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hpi0] at ht
    set u := wCoord t
    have ⟨_, _, _, _, _, _, h1s3u, h1u⟩ := wCoord_bounds ht
    have h1u_ne : 1 + u ^ 2 ≠ 0 := by linarith
    have h1s3u_ne : 1 + Real.sqrt 3 * u ≠ 0 := by linarith
    have hdf : HasDerivAt f
        ((1 / Real.sqrt 3) * (-3 - 9 / 2 * u ^ 2 + 5 * (1 - u ^ 2) / (1 + u ^ 2) ^ 2) +
          2 / (Real.sqrt 3 * (1 + Real.sqrt 3 * u) ^ 2) +
          32 * u / (3 * (1 + u ^ 2) ^ 2) +
          Real.sqrt 3 / (1 + Real.sqrt 3 * u) - u / (1 + u ^ 2)) u := by
      have ha1 : HasDerivAt (fun x : ℝ => -3 * x - 3 / 2 * x ^ 3) (-3 - 9 / 2 * u ^ 2) u := by
        have h1 := (hasDerivAt_id u).const_mul (-3 : ℝ)
        have h2 := ((hasDerivAt_id u).pow 3).const_mul (3 / 2 : ℝ)
        exact hasDerivAt_eq (h1.sub h2) (fun _ => rfl) (by norm_num; ring)
      have ha2 : HasDerivAt (fun x : ℝ => 5 * x / (1 + x ^ 2))
          (5 * (1 - u ^ 2) / (1 + u ^ 2) ^ 2) u := by
        have hnum := (hasDerivAt_id u).const_mul (5 : ℝ)
        have hden := (hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).pow 2)
        refine hasDerivAt_eq (hnum.div hden h1u_ne) (fun _ => rfl) ?_
        norm_num; field_simp [h1u_ne]; ring
      have ha := (ha1.add ha2).const_mul (1 / Real.sqrt 3)
      have hb : HasDerivAt (fun x : ℝ => 2 / (3 * (1 + Real.sqrt 3 * x)))
          (-(2 / (Real.sqrt 3 * (1 + Real.sqrt 3 * u) ^ 2))) u := by
        have hlin : HasDerivAt (fun x : ℝ => 1 + Real.sqrt 3 * x) (Real.sqrt 3) u :=
          hasDerivAt_eq ((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).const_mul (Real.sqrt 3)))
            (fun _ => rfl) (by ring)
        have hden := hlin.const_mul (3 : ℝ)
        refine hasDerivAt_eq ((hasDerivAt_const u (2 : ℝ)).div hden (mul_ne_zero (by norm_num) h1s3u_ne))
          (fun _ => rfl) ?_
        field_simp [hs3_pos.ne', h1s3u_ne]
        ring_nf
        simp only [hs3_sq]
        ring
      have hc : HasDerivAt (fun x : ℝ => 16 / (3 * (1 + x ^ 2)))
          (-(32 * u / (3 * (1 + u ^ 2) ^ 2))) u := by
        have hden := ((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).pow 2)).const_mul (3 : ℝ)
        refine hasDerivAt_eq ((hasDerivAt_const u (16 : ℝ)).div hden (mul_ne_zero (by norm_num) h1u_ne))
          (fun _ => rfl) ?_
        norm_num; field_simp [h1u_ne]; ring
      have hd : HasDerivAt (fun x : ℝ => Real.log (1 + Real.sqrt 3 * x))
          (Real.sqrt 3 / (1 + Real.sqrt 3 * u)) u := by
        have hlin : HasDerivAt (fun x : ℝ => 1 + Real.sqrt 3 * x) (Real.sqrt 3) u :=
          hasDerivAt_eq ((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).const_mul (Real.sqrt 3)))
            (fun _ => rfl) (by ring)
        exact hlin.log h1s3u_ne
      have he : HasDerivAt (fun x : ℝ => Real.log (1 + x ^ 2) / 2) (u / (1 + u ^ 2)) u := by
        have hq : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * u) u :=
          hasDerivAt_eq ((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).pow 2))
            (fun _ => rfl) (by norm_num)
        refine hasDerivAt_eq ((hq.log h1u_ne).div_const (2 : ℝ)) (fun _ => rfl) ?_
        field_simp [h1u_ne]
      exact hasDerivAt_eq ((((ha.sub hb).sub hc).add hd).sub he) (fun _ => rfl) (by ring)
    refine hasDerivAt_eq (hdf.comp t (hasDerivAt_wCoord t)) (fun _ => rfl) ?_
    by_cases hcos : Real.cos t = 0
    · simp [hcos]
    · have ⟨hR0, hR1, hR2, _⟩ := R_decomp ht
      set v := Real.cos t ^ 2
      have hv_ne : v ≠ 0 := pow_ne_zero 2 hcos
      have h3v_pos : 0 < 3 + v := by linarith [sq_nonneg (Real.cos t)]
      have hrt_pos : 0 < Real.sqrt (3 + v) := Real.sqrt_pos.mpr h3v_pos
      have hrt_sq : Real.sqrt (3 + v) ^ 2 = 3 + v := Real.sq_sqrt h3v_pos.le
      have hsc : Real.sin t ^ 2 = 1 - v := by simp only [v]; linarith [Real.sin_sq_add_cos_sq t]
      have hu_eq : u = Real.sin t / Real.sqrt (3 + v) := rfl
      have h1m3u2 : 1 - 3 * u ^ 2 = 4 * v / (3 + v) := by
        rw [hu_eq, div_pow, hrt_sq, hsc]
        field_simp [h3v_pos.ne']
        ring
      have h1m3u2_ne : 1 - 3 * u ^ 2 ≠ 0 := by
        rw [h1m3u2]; exact div_ne_zero (mul_ne_zero (by norm_num) hv_ne) h3v_pos.ne'
      have hf_split :
          (1 / Real.sqrt 3) * (-3 - 9 / 2 * u ^ 2 + 5 * (1 - u ^ 2) / (1 + u ^ 2) ^ 2) +
            2 / (Real.sqrt 3 * (1 + Real.sqrt 3 * u) ^ 2) +
            32 * u / (3 * (1 + u ^ 2) ^ 2) +
            Real.sqrt 3 / (1 + Real.sqrt 3 * u) - u / (1 + u ^ 2) =
          ((7 - 41 / 2 * u ^ 2 + 98 * u ^ 4 - 75 * u ^ 6 - 81 * u ^ 8 - 81 / 2 * u ^ 10) /
            ((1 - 3 * u ^ 2) ^ 2 * (1 + u ^ 2) ^ 2)) / Real.sqrt 3 +
          u * (8 - 192 * u ^ 2 + 312 * u ^ 4) / (3 * (1 - 3 * u ^ 2) ^ 2 * (1 + u ^ 2) ^ 2) := by
        field_simp [hs3_pos.ne', h1u_ne, h1s3u_ne, h1m3u2_ne]
        ring_nf
        simp only [hs3_sq, hs3_3, hs3_4, hs3_5, hs3_6]
        ring
      rw [hf_split]
      have hcomb_R : (2 / Real.sqrt 3) * Real.cos t * ((v - 3 / 2) * R0t t - R1t t + R2t t) =
          (2 / Real.sqrt 3) * Real.cos t *
            ((27 / 2 * v + 18 * v ^ 2 - 33 / 4 * v ^ 3 + 91 / 4 * v ^ 4 + 35 / 4 * v ^ 5 +
              5 / 4 * v ^ 6) / ((3 + v) ^ 2 * v ^ 3 * Real.sqrt (3 + v)) +
            Real.sin t * (-3 / 2 * v - 3 / 2 * v ^ 2 + 4 * v ^ 3) / (v ^ 3 * Real.sqrt 3)) := by
        congr 1
        apply mul_left_cancel₀ (pow_ne_zero 3 hv_ne)
        have h1 : v ^ 3 * R0t t = H0 v / Real.sqrt (3 + v) -
            Real.sin t * ((-3 * v - 4 * v ^ 2) / Real.sqrt 3) := by
          have : Real.cos t ^ 6 = v ^ 3 := by simp only [v]; ring
          linarith
        have h2 : v ^ 2 * R1t t = H1 v / Real.sqrt (3 + v) -
            Real.sin t * ((3 + 5 * v) / Real.sqrt 3) := by
          have : Real.cos t ^ 4 = v ^ 2 := by simp only [v]; ring
          linarith
        have h3 : v * R2t t = H2 v / Real.sqrt (3 + v) -
            Real.sin t * (7 / (2 * Real.sqrt 3)) := by linarith
        have hlhs : v ^ 3 * ((v - 3 / 2) * R0t t - R1t t + R2t t) =
            (v - 3 / 2) * (v ^ 3 * R0t t) - v * (v ^ 2 * R1t t) + v ^ 2 * (v * R2t t) := by ring
        rw [hlhs, h1, h2, h3]
        unfold H0 H1 H2
        field_simp [h3v_pos.ne', hrt_pos.ne', hs3_pos.ne', hv_ne]
        ring
      rw [hcomb_R]
      have hu2 : u ^ 2 = (1 - v) / (3 + v) := by rw [hu_eq, div_pow, hrt_sq, hsc]
      have h1u_eq : 1 + u ^ 2 = 4 / (3 + v) := by rw [hu2]; field_simp [h3v_pos.ne']; ring
      have hpartA :
          ((7 - 41 / 2 * u ^ 2 + 98 * u ^ 4 - 75 * u ^ 6 - 81 * u ^ 8 - 81 / 2 * u ^ 10) /
            ((1 - 3 * u ^ 2) ^ 2 * (1 + u ^ 2) ^ 2)) / Real.sqrt 3 *
            (4 * Real.cos t / ((3 + v) * Real.sqrt (3 + v))) =
          (2 / Real.sqrt 3) * Real.cos t *
            ((27 / 2 * v + 18 * v ^ 2 - 33 / 4 * v ^ 3 + 91 / 4 * v ^ 4 + 35 / 4 * v ^ 5 +
              5 / 4 * v ^ 6) / ((3 + v) ^ 2 * v ^ 3 * Real.sqrt (3 + v))) := by
        have hu4 : u ^ 4 = ((1 - v) / (3 + v)) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hu2]
        have hu6 : u ^ 6 = ((1 - v) / (3 + v)) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hu2]
        have hu8 : u ^ 8 = ((1 - v) / (3 + v)) ^ 4 := by rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, hu2]
        have hu10 : u ^ 10 = ((1 - v) / (3 + v)) ^ 5 := by rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, hu2]
        rw [h1m3u2, h1u_eq, hu2, hu4, hu6, hu8, hu10]
        field_simp [hs3_pos.ne', h3v_pos.ne', hrt_pos.ne', hv_ne]
        ring
      have hpartB :
          u * (8 - 192 * u ^ 2 + 312 * u ^ 4) / (3 * (1 - 3 * u ^ 2) ^ 2 * (1 + u ^ 2) ^ 2) *
            (4 * Real.cos t / ((3 + v) * Real.sqrt (3 + v))) =
          (2 / Real.sqrt 3) * Real.cos t *
            (Real.sin t * (-3 / 2 * v - 3 / 2 * v ^ 2 + 4 * v ^ 3) / (v ^ 3 * Real.sqrt 3)) := by
        have hu4 : u ^ 4 = ((1 - v) / (3 + v)) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hu2]
        rw [h1m3u2, h1u_eq, hu2, hu4, hu_eq]
        field_simp [hs3_pos.ne', h3v_pos.ne', hrt_pos.ne', hv_ne]
        ring_nf
        simp only [hrt_sq, hs3_sq]
        ring
      rw [add_mul, hpartA, hpartB]
      ring
  have hcont : ContinuousOn (fun t : ℝ => (2 / Real.sqrt 3) * Real.cos t *
      ((Real.cos t ^ 2 - 3 / 2) * R0t t - R1t t + R2t t))
      (Set.uIcc 0 (Real.pi / 2)) :=
    (continuousOn_const.mul Real.continuous_cos.continuousOn).mul
      ((((Real.continuous_cos.continuousOn.pow 2).sub continuousOn_const).mul
        R_cont_and_bounds.1).sub R_cont_and_bounds.2.1 |>.add R_cont_and_bounds.2.2.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hw_pi2 : wCoord (Real.pi / 2) = 1 / Real.sqrt 3 := by
    simp [wCoord, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hw_0 : wCoord 0 = 0 := by simp [wCoord]
  have hinv3_2 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hs3_sq]
  have hinv3_3 : (1 / Real.sqrt 3) ^ 3 = 1 / (3 * Real.sqrt 3) := by
    rw [div_pow, one_pow, hs3_3]
  have hlog43 : Real.log (1 + 1 / 3) = 2 * Real.log 2 - Real.log 3 := by
    have h43 : (1 : ℝ) + 1 / 3 = (2 : ℝ) ^ 2 / 3 := by norm_num
    rw [h43, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have h1s3 : 1 + Real.sqrt 3 * (1 / Real.sqrt 3) = 2 := by
    field_simp [hs3_pos.ne']; ring
  simp only [F, f, hw_pi2, hw_0, h1s3, hinv3_2, hinv3_3, hlog43, mul_zero, add_zero,
    zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0), Real.log_one]
  field_simp [hs3_pos.ne']
  ring_nf
  simp only [hs3_sq, hs3_3, hs3_4]
  ring

/-! ### Section 7: Final assembly and proof of OMA.solution -/

lemma real_integral_bounds :
    |∫ t in (0 : ℝ)..(Real.pi / 2), (2 / Real.sqrt 3) * Real.cos t ^ 3 * R0t t| ≤ 100 ∧
    |∫ t in (0 : ℝ)..(Real.pi / 2), (2 / Real.sqrt 3) * Real.cos t * R0t t| ≤ 100 ∧
    |∫ t in (0 : ℝ)..(Real.pi / 2), (2 / Real.sqrt 3) * Real.cos t * R1t t| ≤ 100 := by
  have hpi0 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hpi_abs : |Real.pi / 2 - 0| = Real.pi / 2 := by rw [sub_zero, abs_of_nonneg hpi0]
  have hs3_ge : 1 ≤ Real.sqrt 3 := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) (Real.pi / 2),
        ‖(2 / Real.sqrt 3) * Real.cos t ^ 3 * R0t t‖ ≤ 40 := by
      intro t ht
      rw [Set.uIoc_of_le hpi0] at ht
      have ht' : t ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := Set.Ioc_subset_Icc_self ht
      have ⟨_, _, hcos0, hcos1, _, _, _, _, _, _⟩ := sin_cos_bounds ht'
      have hR0 := (R_cont_and_bounds.2.2.2.2 t ht').1
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by linarith : 0 < Real.sqrt 3), abs_of_nonneg (pow_nonneg hcos0 3)]
      have h2s3 : 2 / Real.sqrt 3 ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hc3 : Real.cos t ^ 3 ≤ 1 := by nlinarith
      have h1 : 2 / Real.sqrt 3 * Real.cos t ^ 3 ≤ 2 := by nlinarith [pow_nonneg hcos0 3]
      nlinarith [abs_nonneg (R0t t)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, hpi_abs] at h
    linarith [Real.pi_lt_four]
  · have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) (Real.pi / 2),
        ‖(2 / Real.sqrt 3) * Real.cos t * R0t t‖ ≤ 40 := by
      intro t ht
      rw [Set.uIoc_of_le hpi0] at ht
      have ht' : t ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := Set.Ioc_subset_Icc_self ht
      have ⟨_, _, hcos0, hcos1, _, _, _, _, _, _⟩ := sin_cos_bounds ht'
      have hR0 := (R_cont_and_bounds.2.2.2.2 t ht').1
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by linarith : 0 < Real.sqrt 3), abs_of_nonneg hcos0]
      have h2s3 : 2 / Real.sqrt 3 ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h1 : 2 / Real.sqrt 3 * Real.cos t ≤ 2 := by nlinarith
      nlinarith [abs_nonneg (R0t t)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, hpi_abs] at h
    linarith [Real.pi_lt_four]
  · have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) (Real.pi / 2),
        ‖(2 / Real.sqrt 3) * Real.cos t * R1t t‖ ≤ 60 := by
      intro t ht
      rw [Set.uIoc_of_le hpi0] at ht
      have ht' : t ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := Set.Ioc_subset_Icc_self ht
      have ⟨_, _, hcos0, hcos1, _, _, _, _, _, _⟩ := sin_cos_bounds ht'
      have hR1 := (R_cont_and_bounds.2.2.2.2 t ht').2.1
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by linarith : 0 < Real.sqrt 3), abs_of_nonneg hcos0]
      have h2s3 : 2 / Real.sqrt 3 ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h1 : 2 / Real.sqrt 3 * Real.cos t ≤ 2 := by nlinarith
      nlinarith [abs_nonneg (R1t t)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, hpi_abs] at h
    linarith [Real.pi_lt_d2]

noncomputable def HjetFn (p m t : ℝ) : ℂ :=
  (H0 (Real.cos t ^ 2) : ℂ) + Complex.I * (sVal p : ℂ) * (H1 (Real.cos t ^ 2) : ℂ) +
  (sVal p : ℂ) ^ 2 * (H2 (Real.cos t ^ 2) : ℂ) + (m : ℂ) * (Hm (Real.cos t ^ 2) : ℂ)

noncomputable def IjetVal (p m : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..(Real.pi / 2),
    (2 / (Real.sqrt 3 : ℂ)) * HjetFn p m t /
      ((Real.sqrt (3 + Real.cos t ^ 2) : ℂ) *
        (((Real.cos t ^ 2 : ℝ) : ℂ) - alphaVal p m) ^ ((1 : ℂ) / 2))

noncomputable def fRemFn (p m t : ℝ) : ℂ :=
  let z := (((Real.cos t ^ 2 : ℝ) : ℂ) - alphaVal p m) ^ ((1 : ℂ) / 2);
  (2 / (Real.sqrt 3 : ℂ)) *
    ((Real.cos t : ℂ) ^ 6 / z * (R0t t : ℂ) +
     Complex.I * (sVal p : ℂ) * ((Real.cos t : ℂ) ^ 4 / z) * (R1t t : ℂ) +
     (sVal p : ℂ) ^ 2 * ((Real.cos t : ℂ) ^ 2 / z) * (R2t t : ℂ) +
     (m : ℂ) * ((Real.cos t : ℂ) ^ 2 / z) * (Rmt t : ℂ))

noncomputable def fPolyFn (p m t : ℝ) : ℂ :=
  let α := alphaVal p m;
  (2 / (Real.sqrt 3 : ℂ)) *
    (((Real.cos t : ℂ) ^ 5 + α / 2 * (Real.cos t : ℂ) ^ 3 + 3 * α ^ 2 / 8 * (Real.cos t : ℂ)) *
        (R0t t : ℂ) +
     Complex.I * (sVal p : ℂ) * ((Real.cos t : ℂ) ^ 3 + α / 2 * (Real.cos t : ℂ)) * (R1t t : ℂ) +
     (sVal p : ℂ) ^ 2 * (Real.cos t : ℂ) * (R2t t : ℂ) +
     (m : ℂ) * (Real.cos t : ℂ) * (Rmt t : ℂ))

noncomputable def IrealVal (p m : ℝ) : ℂ :=
  (-4 / 3 : ℂ) + Complex.I * (sVal p : ℂ) * (-4 / 3 : ℂ) +
    (sVal p : ℂ) ^ 2 * ((7 / 4 + Real.log 3 / 2 : ℝ) : ℂ) +
    (m : ℂ) * ((Real.log 2 / 6 : ℝ) : ℂ)

lemma continuousOn_fRemFn {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0) (hm0 : 0 < m) (hm1 : m ≤ eps0) :
    ContinuousOn (fRemFn p m) (Set.uIcc 0 (Real.pi / 2)) := by
  have hz_cont := continuous_sqrt_v_sub_alpha hp0 hp1 hm0 hm1
  have hz_ne := sqrt_v_sub_alpha_ne_zero hp0 hp1 hm0 hm1
  have hcos_c : ContinuousOn (fun t : ℝ => (Real.cos t : ℂ)) (Set.uIcc 0 (Real.pi / 2)) :=
    (Complex.continuous_ofReal.comp Real.continuous_cos).continuousOn
  unfold fRemFn
  refine continuousOn_const.mul
    (ContinuousOn.add (ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_) ?_)
  · exact ((hcos_c.pow 6).div hz_cont.continuousOn (fun t _ => hz_ne t)).mul
      (Complex.continuous_ofReal.continuousOn.comp R_cont_and_bounds.1 (Set.mapsTo_univ _ _))
  · exact (continuousOn_const.mul ((hcos_c.pow 4).div hz_cont.continuousOn (fun t _ => hz_ne t))).mul
      (Complex.continuous_ofReal.continuousOn.comp R_cont_and_bounds.2.1 (Set.mapsTo_univ _ _))
  · exact (continuousOn_const.mul ((hcos_c.pow 2).div hz_cont.continuousOn (fun t _ => hz_ne t))).mul
      (Complex.continuous_ofReal.continuousOn.comp R_cont_and_bounds.2.2.1 (Set.mapsTo_univ _ _))
  · exact (continuousOn_const.mul ((hcos_c.pow 2).div hz_cont.continuousOn (fun t _ => hz_ne t))).mul
      (Complex.continuous_ofReal.continuousOn.comp R_cont_and_bounds.2.2.2.1 (Set.mapsTo_univ _ _))

lemma continuousOn_fPolyFn (p m : ℝ) :
    ContinuousOn (fPolyFn p m) (Set.uIcc 0 (Real.pi / 2)) := by
  have hcos_c : ContinuousOn (fun t : ℝ => (Real.cos t : ℂ)) (Set.uIcc 0 (Real.pi / 2)) :=
    (Complex.continuous_ofReal.comp Real.continuous_cos).continuousOn
  unfold fPolyFn
  refine continuousOn_const.mul
    (ContinuousOn.add (ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_) ?_)
  · exact (((hcos_c.pow 5).add (continuousOn_const.mul (hcos_c.pow 3))).add
      (continuousOn_const.mul hcos_c)).mul
      (Complex.continuous_ofReal.continuousOn.comp R_cont_and_bounds.1 (Set.mapsTo_univ _ _))
  · exact (continuousOn_const.mul ((hcos_c.pow 3).add (continuousOn_const.mul hcos_c))).mul
      (Complex.continuous_ofReal.continuousOn.comp R_cont_and_bounds.2.1 (Set.mapsTo_univ _ _))
  · exact (continuousOn_const.mul hcos_c).mul
      (Complex.continuous_ofReal.continuousOn.comp R_cont_and_bounds.2.2.1 (Set.mapsTo_univ _ _))
  · exact (continuousOn_const.mul hcos_c).mul
      (Complex.continuous_ofReal.continuousOn.comp R_cont_and_bounds.2.2.2.1 (Set.mapsTo_univ _ _))

lemma main_step1 {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0) (hm0 : 0 < m) (hm1 : m ≤ eps0) :
    ‖OMA.S_mo_499712.kltIntegral p m - IjetVal p m‖ ≤
      4 * 10 ^ 14 * (p + m) ^ ((3 : ℝ) / 2) * (1 + |Real.log p|) := by
  set E := (p + m) ^ ((3 : ℝ) / 2)
  set L := 1 + |Real.log p|
  have hpi0 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  let z : ℝ → ℂ := fun t => (((Real.cos t ^ 2 : ℝ) : ℂ) - alphaVal p m) ^ ((1 : ℂ) / 2)
  have hz_cont : Continuous z := continuous_sqrt_v_sub_alpha hp0 hp1 hm0 hm1
  have hz_ne : ∀ t, z t ≠ 0 := sqrt_v_sub_alpha_ne_zero hp0 hp1 hm0 hm1
  have hint_zinv : ∫ t in (0 : ℝ)..(Real.pi / 2), ‖z t‖⁻¹ ≤ 20 * L :=
    integral_inv_norm_sqrt_le hp0 hp1 hm0 hm1
  have hcont_zinv : ContinuousOn (fun t => ‖z t‖⁻¹) (Set.uIcc 0 (Real.pi / 2)) :=
    hz_cont.norm.continuousOn.inv₀ (fun t _ => norm_ne_zero_iff.mpr (hz_ne t))
  have hs3_ge : 1 ≤ Real.sqrt 3 := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
  have h2s3_le : ‖(2 / (Real.sqrt 3 : ℂ))‖ ≤ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    norm_num; rw [div_le_iff₀ (by linarith)]; linarith
  have hv_cont : Continuous (fun t : ℝ => Real.cos t ^ 2) := Real.continuous_cos.pow 2
  have h3v_cont : Continuous (fun t : ℝ => 3 + Real.cos t ^ 2) := continuous_const.add hv_cont
  have hrt_cont : Continuous (fun t : ℝ => (Real.sqrt (3 + Real.cos t ^ 2) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp h3v_cont)
  have hcont_klt : ContinuousOn (OMA.S_mo_499712.kltIntegrand p m) (Set.uIcc 0 (Real.pi / 2)) := by
    have heq : OMA.S_mo_499712.kltIntegrand p m = fun t =>
        (2 / (Real.sqrt 3 : ℂ)) * smoothH p m t / ((Real.sqrt (3 + Real.cos t ^ 2) : ℂ) * z t) :=
      funext (kltIntegrand_eq_smoothH hp0 hp1 hm0 hm1)
    rw [heq]
    refine ContinuousOn.div (continuousOn_const.mul (continuous_smoothH hp0 hp1 hm0 hm1).continuousOn)
      (hrt_cont.continuousOn.mul hz_cont.continuousOn) ?_
    intro t _
    refine mul_ne_zero ?_ (hz_ne t)
    exact_mod_cast (Real.sqrt_pos.mpr (by linarith [sq_nonneg (Real.cos t)])).ne'
  have hcont_Hjet : Continuous (HjetFn p m) := by
    unfold HjetFn H0 H1 H2 Hm HmOverV
    refine Continuous.add (Continuous.add (Continuous.add ?_ ?_) ?_) ?_
    · exact Complex.continuous_ofReal.comp
        ((continuous_const.mul hv_cont).sub (continuous_const.mul (hv_cont.pow 2)))
    · refine continuous_const.mul (Complex.continuous_ofReal.comp (Continuous.div ?_ h3v_cont ?_))
      · exact (((continuous_const.add (continuous_const.mul hv_cont)).sub
          (continuous_const.mul (hv_cont.pow 2))).sub (continuous_const.mul (hv_cont.pow 3)))
      · intro t; linarith [sq_nonneg (Real.cos t)]
    · refine continuous_const.mul (Complex.continuous_ofReal.comp (Continuous.div ?_ (h3v_cont.pow 2) ?_))
      · exact ((((continuous_const.sub (continuous_const.mul hv_cont)).add
          (continuous_const.mul (hv_cont.pow 2))).add (continuous_const.mul (hv_cont.pow 3))).add
          (continuous_const.mul (hv_cont.pow 4)))
      · intro t; nlinarith [sq_nonneg (Real.cos t)]
    · refine continuous_const.mul (Complex.continuous_ofReal.comp (Continuous.mul hv_cont
        (Continuous.div ?_ (((continuous_const.add hv_cont).pow 2).mul h3v_cont) ?_)))
      · exact ((((continuous_const.add (continuous_const.mul hv_cont)).sub
          (continuous_const.mul (hv_cont.pow 2))).sub (continuous_const.mul (hv_cont.pow 3))).sub
          (continuous_const.mul (hv_cont.pow 4)))
      · intro t; nlinarith [sq_nonneg (Real.cos t)]
  have hcont_Ijet : ContinuousOn (fun t =>
      (2 / (Real.sqrt 3 : ℂ)) * HjetFn p m t / ((Real.sqrt (3 + Real.cos t ^ 2) : ℂ) * z t))
      (Set.uIcc 0 (Real.pi / 2)) := by
    refine ContinuousOn.div (continuousOn_const.mul hcont_Hjet.continuousOn)
      (hrt_cont.continuousOn.mul hz_cont.continuousOn) ?_
    intro t _
    refine mul_ne_zero ?_ (hz_ne t)
    exact_mod_cast (Real.sqrt_pos.mpr (by linarith [sq_nonneg (Real.cos t)])).ne'
  unfold OMA.S_mo_499712.kltIntegral IjetVal
  rw [← intervalIntegral.integral_sub hcont_klt.intervalIntegrable hcont_Ijet.intervalIntegrable]
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      ‖OMA.S_mo_499712.kltIntegrand p m t -
        (2 / (Real.sqrt 3 : ℂ)) * HjetFn p m t / ((Real.sqrt (3 + Real.cos t ^ 2) : ℂ) * z t)‖ ≤
        2 * 10 ^ 13 * E * ‖z t‖⁻¹ := by
    intro t ht
    rw [kltIntegrand_eq_smoothH hp0 hp1 hm0 hm1 t]
    have hdiff : (2 / (Real.sqrt 3 : ℂ)) * smoothH p m t / ((Real.sqrt (3 + Real.cos t ^ 2) : ℂ) * z t) -
        (2 / (Real.sqrt 3 : ℂ)) * HjetFn p m t / ((Real.sqrt (3 + Real.cos t ^ 2) : ℂ) * z t) =
        (2 / (Real.sqrt 3 : ℂ)) * (smoothH p m t - HjetFn p m t) /
          ((Real.sqrt (3 + Real.cos t ^ 2) : ℂ) * z t) := by
      ring
    rw [hdiff, norm_div, norm_mul, norm_mul, Complex.norm_real]
    have ⟨_, _, _, _, _, _, hrt1, _, _, _⟩ := sin_cos_bounds ht
    rw [Real.norm_of_nonneg (by linarith)]
    have hH : ‖smoothH p m t - HjetFn p m t‖ ≤ 10 ^ 13 * E :=
      smoothH_approx hp0 hp1 hm0 hm1 t
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
    have hrt_inv : (Real.sqrt (3 + Real.cos t ^ 2))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by linarith)]; exact hrt1
    have hnum : ‖2 / (Real.sqrt 3 : ℂ)‖ * ‖smoothH p m t - HjetFn p m t‖ ≤ 2 * (10 ^ 13 * E) :=
      mul_le_mul h2s3_le hH (norm_nonneg _) (by norm_num)
    have h1 : ‖2 / (Real.sqrt 3 : ℂ)‖ * ‖smoothH p m t - HjetFn p m t‖ *
        (Real.sqrt (3 + Real.cos t ^ 2))⁻¹ ≤ 2 * 10 ^ 13 * E := by
      have := mul_le_mul hnum hrt_inv (by positivity) (by positivity)
      linarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hle := intervalIntegral.norm_integral_le_of_norm_le hpi0
    (Filter.Eventually.of_forall fun t ht => hpt t (Set.Ioc_subset_Icc_self ht))
    ((hcont_zinv.const_mul (2 * 10 ^ 13 * E)).intervalIntegrable (μ := volume))
  rw [intervalIntegral.integral_const_mul] at hle
  have := mul_le_mul_of_nonneg_left hint_zinv (by positivity : 0 ≤ 2 * 10 ^ 13 * E)
  linarith

lemma main_step2 {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0) (hm0 : 0 < m) (hm1 : m ≤ eps0) :
    IjetVal p m = singularCombo p m + ∫ t in (0 : ℝ)..(Real.pi / 2), fRemFn p m t := by
  set s := sVal p
  set α := alphaVal p m
  have hpi0 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  let z : ℝ → ℂ := fun t => (((Real.cos t ^ 2 : ℝ) : ℂ) - α) ^ ((1 : ℂ) / 2)
  have hz_cont : Continuous z := continuous_sqrt_v_sub_alpha hp0 hp1 hm0 hm1
  have hz_ne : ∀ t, z t ≠ 0 := sqrt_v_sub_alpha_ne_zero hp0 hp1 hm0 hm1
  have hpt_eq : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      (2 / (Real.sqrt 3 : ℂ)) * HjetFn p m t / ((Real.sqrt (3 + Real.cos t ^ 2) : ℂ) * z t) =
        (2 / (Real.sqrt 3 : ℂ)) *
          (((-3 / Real.sqrt 3 : ℝ) : ℂ) * (((Real.cos t ^ 2 * Real.sin t : ℝ) : ℂ) / z t) +
           ((-4 / Real.sqrt 3 : ℝ) : ℂ) * (((Real.cos t ^ 4 * Real.sin t : ℝ) : ℂ) / z t) +
           Complex.I * (s : ℂ) *
             (((3 / Real.sqrt 3 : ℝ) : ℂ) * ((Real.sin t : ℂ) / z t) +
              ((5 / Real.sqrt 3 : ℝ) : ℂ) * (((Real.cos t ^ 2 * Real.sin t : ℝ) : ℂ) / z t)) +
           (s : ℂ) ^ 2 * (((7 / (2 * Real.sqrt 3) : ℝ) : ℂ) * ((Real.sin t : ℂ) / z t))) +
        fRemFn p m t := by
    intro t ht
    have ⟨h0, h1, h2, hm⟩ := R_decomp ht
    have h0c : (H0 (Real.cos t ^ 2) : ℂ) / (Real.sqrt (3 + Real.cos t ^ 2) : ℂ) =
        (Real.sin t : ℂ) * ((-3 * (Real.cos t : ℂ) ^ 2 - 4 * ((Real.cos t : ℂ) ^ 2) ^ 2) /
          (Real.sqrt 3 : ℂ)) +
        (Real.cos t : ℂ) ^ 6 * (R0t t : ℂ) := by exact_mod_cast h0
    have h1c : (H1 (Real.cos t ^ 2) : ℂ) / (Real.sqrt (3 + Real.cos t ^ 2) : ℂ) =
        (Real.sin t : ℂ) * ((3 + 5 * (Real.cos t : ℂ) ^ 2) / (Real.sqrt 3 : ℂ)) +
        (Real.cos t : ℂ) ^ 4 * (R1t t : ℂ) := by exact_mod_cast h1
    have h2c : (H2 (Real.cos t ^ 2) : ℂ) / (Real.sqrt (3 + Real.cos t ^ 2) : ℂ) =
        (Real.sin t : ℂ) * (7 / (2 * (Real.sqrt 3 : ℂ))) +
        (Real.cos t : ℂ) ^ 2 * (R2t t : ℂ) := by exact_mod_cast h2
    have hmc : (Hm (Real.cos t ^ 2) : ℂ) / (Real.sqrt (3 + Real.cos t ^ 2) : ℂ) =
        (Real.cos t : ℂ) ^ 2 * (Rmt t : ℂ) := by exact_mod_cast hm
    have hsplit : (2 / (Real.sqrt 3 : ℂ)) * HjetFn p m t / ((Real.sqrt (3 + Real.cos t ^ 2) : ℂ) * z t) =
        (2 / (Real.sqrt 3 : ℂ)) *
          ((H0 (Real.cos t ^ 2) : ℂ) / (Real.sqrt (3 + Real.cos t ^ 2) : ℂ) +
           Complex.I * (s : ℂ) * ((H1 (Real.cos t ^ 2) : ℂ) / (Real.sqrt (3 + Real.cos t ^ 2) : ℂ)) +
           (s : ℂ) ^ 2 * ((H2 (Real.cos t ^ 2) : ℂ) / (Real.sqrt (3 + Real.cos t ^ 2) : ℂ)) +
           (m : ℂ) * ((Hm (Real.cos t ^ 2) : ℂ) / (Real.sqrt (3 + Real.cos t ^ 2) : ℂ))) / z t := by
      simp only [HjetFn, s]; ring
    rw [hsplit, h0c, h1c, h2c, hmc]
    simp only [fRemFn, z, s, α, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring
  have hint_J0 : IntervalIntegrable (fun t => (Real.sin t : ℂ) / z t) volume 0 (Real.pi / 2) :=
    ((Complex.continuous_ofReal.comp Real.continuous_sin).continuousOn.div hz_cont.continuousOn
      (fun t _ => hz_ne t)).intervalIntegrable
  have hint_J2 : IntervalIntegrable (fun t => ((Real.cos t ^ 2 * Real.sin t : ℝ) : ℂ) / z t)
      volume 0 (Real.pi / 2) :=
    ((Complex.continuous_ofReal.comp ((Real.continuous_cos.pow 2).mul Real.continuous_sin)).continuousOn.div
      hz_cont.continuousOn (fun t _ => hz_ne t)).intervalIntegrable
  have hint_J4 : IntervalIntegrable (fun t => ((Real.cos t ^ 4 * Real.sin t : ℝ) : ℂ) / z t)
      volume 0 (Real.pi / 2) :=
    ((Complex.continuous_ofReal.comp ((Real.continuous_cos.pow 4).mul Real.continuous_sin)).continuousOn.div
      hz_cont.continuousOn (fun t _ => hz_ne t)).intervalIntegrable
  have heq_int : IjetVal p m = ∫ t in (0 : ℝ)..(Real.pi / 2),
      ((2 / (Real.sqrt 3 : ℂ)) *
          (((-3 / Real.sqrt 3 : ℝ) : ℂ) * (((Real.cos t ^ 2 * Real.sin t : ℝ) : ℂ) / z t) +
           ((-4 / Real.sqrt 3 : ℝ) : ℂ) * (((Real.cos t ^ 4 * Real.sin t : ℝ) : ℂ) / z t) +
           Complex.I * (s : ℂ) *
             (((3 / Real.sqrt 3 : ℝ) : ℂ) * ((Real.sin t : ℂ) / z t) +
              ((5 / Real.sqrt 3 : ℝ) : ℂ) * (((Real.cos t ^ 2 * Real.sin t : ℝ) : ℂ) / z t)) +
           (s : ℂ) ^ 2 * (((7 / (2 * Real.sqrt 3) : ℝ) : ℂ) * ((Real.sin t : ℂ) / z t))) +
        fRemFn p m t) := by
    unfold IjetVal
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hpi0] at ht
    exact hpt_eq t ht
  rw [heq_int]
  have hint_sing : IntervalIntegrable (fun t =>
      (2 / (Real.sqrt 3 : ℂ)) *
        (((-3 / Real.sqrt 3 : ℝ) : ℂ) * (((Real.cos t ^ 2 * Real.sin t : ℝ) : ℂ) / z t) +
         ((-4 / Real.sqrt 3 : ℝ) : ℂ) * (((Real.cos t ^ 4 * Real.sin t : ℝ) : ℂ) / z t) +
         Complex.I * (s : ℂ) *
           (((3 / Real.sqrt 3 : ℝ) : ℂ) * ((Real.sin t : ℂ) / z t) +
            ((5 / Real.sqrt 3 : ℝ) : ℂ) * (((Real.cos t ^ 2 * Real.sin t : ℝ) : ℂ) / z t)) +
         (s : ℂ) ^ 2 * (((7 / (2 * Real.sqrt 3) : ℝ) : ℂ) * ((Real.sin t : ℂ) / z t))))
      volume 0 (Real.pi / 2) :=
    ((((hint_J2.const_mul _).add (hint_J4.const_mul _)).add
      (((hint_J0.const_mul _).add (hint_J2.const_mul _)).const_mul _)).add
      ((hint_J0.const_mul _).const_mul _)).const_mul _
  rw [intervalIntegral.integral_add hint_sing (continuousOn_fRemFn hp0 hp1 hm0 hm1).intervalIntegrable]
  congr 1
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      (((hint_J2.const_mul _).add (hint_J4.const_mul _)).add
        (((hint_J0.const_mul _).add (hint_J2.const_mul _)).const_mul _))
      ((hint_J0.const_mul _).const_mul _),
    intervalIntegral.integral_add
      ((hint_J2.const_mul _).add (hint_J4.const_mul _))
      (((hint_J0.const_mul _).add (hint_J2.const_mul _)).const_mul _),
    intervalIntegral.integral_add (hint_J2.const_mul _) (hint_J4.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hint_J0.const_mul _) (hint_J2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rfl

lemma main_step3 {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0) (hm0 : 0 < m) (hm1 : m ≤ eps0) :
    ‖(∫ t in (0 : ℝ)..(Real.pi / 2), fRemFn p m t) -
      (∫ t in (0 : ℝ)..(Real.pi / 2), fPolyFn p m t)‖ ≤
      200000 * (p + m) ^ ((3 : ℝ) / 2) * (1 + |Real.log p|) := by
  set s := sVal p
  set α := alphaVal p m
  set E := (p + m) ^ ((3 : ℝ) / 2)
  set L := 1 + |Real.log p|
  have hpi0 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hs0 : 0 < s := sVal_pos hp0
  have hp3 : p = 3 * s ^ 2 := p_eq_three_sVal_sq hp0
  have hE_eq : E = (p + m) * Real.sqrt (p + m) := rpow_three_halves_eq (by linarith)
  have hs_le_rt : s ≤ Real.sqrt (p + m) := Real.sqrt_le_sqrt (by linarith)
  have hs3_le : s ^ 3 ≤ E := by rw [hE_eq]; nlinarith
  have hsm_le : s * m ≤ E := by rw [hE_eq]; nlinarith
  have ⟨_, _, _, _, ha_le⟩ := alphaVal_re_im hp0 hp1 hm0 hm1
  let z : ℝ → ℂ := fun t => (((Real.cos t ^ 2 : ℝ) : ℂ) - α) ^ ((1 : ℂ) / 2)
  have hz_cont : Continuous z := continuous_sqrt_v_sub_alpha hp0 hp1 hm0 hm1
  have hz_ne : ∀ t, z t ≠ 0 := sqrt_v_sub_alpha_ne_zero hp0 hp1 hm0 hm1
  have hint_zinv : ∫ t in (0 : ℝ)..(Real.pi / 2), ‖z t‖⁻¹ ≤ 20 * L :=
    integral_inv_norm_sqrt_le hp0 hp1 hm0 hm1
  have hcont_zinv : ContinuousOn (fun t => ‖z t‖⁻¹) (Set.uIcc 0 (Real.pi / 2)) :=
    hz_cont.norm.continuousOn.inv₀ (fun t _ => norm_ne_zero_iff.mpr (hz_ne t))
  have hs3_ge : 1 ≤ Real.sqrt 3 := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
  have h2s3_le : ‖(2 / (Real.sqrt 3 : ℂ))‖ ≤ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    norm_num; rw [div_le_iff₀ (by linarith)]; linarith
  rw [← intervalIntegral.integral_sub (continuousOn_fRemFn hp0 hp1 hm0 hm1).intervalIntegrable
    (continuousOn_fPolyFn p m).intervalIntegrable]
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      ‖fRemFn p m t - fPolyFn p m t‖ ≤ 10000 * E * ‖z t‖⁻¹ := by
    intro t ht
    have ⟨_, _, hcos0, _, _, _, _, _, _, _⟩ := sin_cos_bounds ht
    have ⟨hR0, hR1, hR2, hRm⟩ := R_cont_and_bounds.2.2.2.2 t ht
    have hz_re : 0 < (z t).re := cpow_half_re_pos (v_sub_alpha_slit hp0 hp1 hm0 hm1 t)
    have hz_sq : z t ^ 2 = (Real.cos t : ℂ) ^ 2 - α := by
      have h := cpow_half_sq (Complex.slitPlane_ne_zero (v_sub_alpha_slit hp0 hp1 hm0 hm1 t))
      simpa only [z, Complex.ofReal_pow] using h
    have ⟨hk1, hk2, hk3⟩ := kernel_replace_bounds hcos0 hz_re hz_sq
    have hdiff : fRemFn p m t - fPolyFn p m t =
        (2 / (Real.sqrt 3 : ℂ)) *
          (((Real.cos t : ℂ) ^ 6 / z t - (Real.cos t : ℂ) ^ 5 -
              α / 2 * (Real.cos t : ℂ) ^ 3 - 3 * α ^ 2 / 8 * (Real.cos t : ℂ)) * (R0t t : ℂ) +
           Complex.I * (s : ℂ) *
             ((Real.cos t : ℂ) ^ 4 / z t - (Real.cos t : ℂ) ^ 3 - α / 2 * (Real.cos t : ℂ)) *
             (R1t t : ℂ) +
           (s : ℂ) ^ 2 * ((Real.cos t : ℂ) ^ 2 / z t - (Real.cos t : ℂ)) * (R2t t : ℂ) +
           (m : ℂ) * ((Real.cos t : ℂ) ^ 2 / z t - (Real.cos t : ℂ)) * (Rmt t : ℂ)) := by
      simp only [fRemFn, fPolyFn, z, s, α]; ring
    rw [hdiff, norm_mul]
    have ha3 : ‖α‖ ^ 3 ≤ 64 * E := by
      calc ‖α‖ ^ 3 ≤ (4 * s) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) ha_le 3
      _ = 64 * s ^ 3 := by ring
      _ ≤ 64 * E := by linarith
    have ha2 : ‖α‖ ^ 2 ≤ 16 * s ^ 2 := by
      calc ‖α‖ ^ 2 ≤ (4 * s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha_le 2
      _ = 16 * s ^ 2 := by ring
    have hz_pos : 0 < ‖z t‖ := norm_pos_iff.mpr (hz_ne t)
    have hzinv_pos : 0 < ‖z t‖⁻¹ := inv_pos.mpr hz_pos
    have hE0 : 0 ≤ E := by positivity
    have ht0 : ‖((Real.cos t : ℂ) ^ 6 / z t - (Real.cos t : ℂ) ^ 5 -
        α / 2 * (Real.cos t : ℂ) ^ 3 - 3 * α ^ 2 / 8 * (Real.cos t : ℂ)) * (R0t t : ℂ)‖ ≤
        3200 * E * ‖z t‖⁻¹ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : 5 / 2 * ‖α‖ ^ 3 / ‖z t‖ ≤ 160 * E * ‖z t‖⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by linarith) hzinv_pos.le
      have := mul_le_mul (hk3.trans h1) hR0 (abs_nonneg _) (by positivity)
      linarith
    have ht1 : ‖Complex.I * (s : ℂ) *
        ((Real.cos t : ℂ) ^ 4 / z t - (Real.cos t : ℂ) ^ 3 - α / 2 * (Real.cos t : ℂ)) *
        (R1t t : ℂ)‖ ≤ 480 * E * ‖z t‖⁻¹ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hs0.le, Real.norm_eq_abs]
      have h1 : s * (‖α‖ ^ 2 / ‖z t‖) ≤ 16 * E * ‖z t‖⁻¹ := by
        have h1a : s * ‖α‖ ^ 2 ≤ s * (16 * s ^ 2) := mul_le_mul_of_nonneg_left ha2 hs0.le
        have h1b : s * (16 * s ^ 2) = 16 * s ^ 3 := by ring
        have h1c : s * ‖α‖ ^ 2 ≤ 16 * E := by linarith [hs3_le]
        rw [div_eq_mul_inv, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h1c hzinv_pos.le
      have h2 : s * ‖(Real.cos t : ℂ) ^ 4 / z t - (Real.cos t : ℂ) ^ 3 -
          α / 2 * (Real.cos t : ℂ)‖ ≤ 16 * E * ‖z t‖⁻¹ :=
        (mul_le_mul_of_nonneg_left hk2 hs0.le).trans h1
      have := mul_le_mul h2 hR1 (abs_nonneg _) (by positivity)
      linarith
    have ht2 : ‖(s : ℂ) ^ 2 * ((Real.cos t : ℂ) ^ 2 / z t - (Real.cos t : ℂ)) *
        (R2t t : ℂ)‖ ≤ 120 * E * ‖z t‖⁻¹ := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hs0.le, Real.norm_eq_abs]
      have h1 : s ^ 2 * (‖α‖ / ‖z t‖) ≤ 4 * E * ‖z t‖⁻¹ := by
        have h1a : s ^ 2 * ‖α‖ ≤ s ^ 2 * (4 * s) := mul_le_mul_of_nonneg_left ha_le (sq_nonneg s)
        have h1b : s ^ 2 * (4 * s) = 4 * s ^ 3 := by ring
        have h1c : s ^ 2 * ‖α‖ ≤ 4 * E := by linarith [hs3_le]
        rw [div_eq_mul_inv, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h1c hzinv_pos.le
      have h2 : s ^ 2 * ‖(Real.cos t : ℂ) ^ 2 / z t - (Real.cos t : ℂ)‖ ≤ 4 * E * ‖z t‖⁻¹ :=
        (mul_le_mul_of_nonneg_left hk1 (sq_nonneg s)).trans h1
      have := mul_le_mul h2 hR2 (abs_nonneg _) (by positivity)
      linarith
    have ht3 : ‖(m : ℂ) * ((Real.cos t : ℂ) ^ 2 / z t - (Real.cos t : ℂ)) *
        (Rmt t : ℂ)‖ ≤ 40 * E * ‖z t‖⁻¹ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hm0.le, Real.norm_eq_abs]
      have h1 : m * (‖α‖ / ‖z t‖) ≤ 4 * E * ‖z t‖⁻¹ := by
        have h1a : m * ‖α‖ ≤ m * (4 * s) := mul_le_mul_of_nonneg_left ha_le hm0.le
        have h1b : m * (4 * s) = 4 * (s * m) := by ring
        have h1c : m * ‖α‖ ≤ 4 * E := by linarith [hsm_le]
        rw [div_eq_mul_inv, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h1c hzinv_pos.le
      have h2 : m * ‖(Real.cos t : ℂ) ^ 2 / z t - (Real.cos t : ℂ)‖ ≤ 4 * E * ‖z t‖⁻¹ :=
        (mul_le_mul_of_nonneg_left hk1 hm0.le).trans h1
      have := mul_le_mul h2 hRm (abs_nonneg _) (by positivity)
      linarith
    have hsum : ‖((Real.cos t : ℂ) ^ 6 / z t - (Real.cos t : ℂ) ^ 5 -
          α / 2 * (Real.cos t : ℂ) ^ 3 - 3 * α ^ 2 / 8 * (Real.cos t : ℂ)) * (R0t t : ℂ) +
        Complex.I * (s : ℂ) *
          ((Real.cos t : ℂ) ^ 4 / z t - (Real.cos t : ℂ) ^ 3 - α / 2 * (Real.cos t : ℂ)) *
          (R1t t : ℂ) +
        (s : ℂ) ^ 2 * ((Real.cos t : ℂ) ^ 2 / z t - (Real.cos t : ℂ)) * (R2t t : ℂ) +
        (m : ℂ) * ((Real.cos t : ℂ) ^ 2 / z t - (Real.cos t : ℂ)) * (Rmt t : ℂ)‖ ≤
        5000 * E * ‖z t‖⁻¹ := by
      calc _ ≤ ‖((Real.cos t : ℂ) ^ 6 / z t - (Real.cos t : ℂ) ^ 5 -
            α / 2 * (Real.cos t : ℂ) ^ 3 - 3 * α ^ 2 / 8 * (Real.cos t : ℂ)) * (R0t t : ℂ) +
          Complex.I * (s : ℂ) *
            ((Real.cos t : ℂ) ^ 4 / z t - (Real.cos t : ℂ) ^ 3 - α / 2 * (Real.cos t : ℂ)) *
            (R1t t : ℂ) +
          (s : ℂ) ^ 2 * ((Real.cos t : ℂ) ^ 2 / z t - (Real.cos t : ℂ)) * (R2t t : ℂ)‖ +
          ‖(m : ℂ) * ((Real.cos t : ℂ) ^ 2 / z t - (Real.cos t : ℂ)) * (Rmt t : ℂ)‖ :=
            norm_add_le _ _
        _ ≤ ‖((Real.cos t : ℂ) ^ 6 / z t - (Real.cos t : ℂ) ^ 5 -
              α / 2 * (Real.cos t : ℂ) ^ 3 - 3 * α ^ 2 / 8 * (Real.cos t : ℂ)) * (R0t t : ℂ) +
            Complex.I * (s : ℂ) *
              ((Real.cos t : ℂ) ^ 4 / z t - (Real.cos t : ℂ) ^ 3 - α / 2 * (Real.cos t : ℂ)) *
              (R1t t : ℂ)‖ +
            ‖(s : ℂ) ^ 2 * ((Real.cos t : ℂ) ^ 2 / z t - (Real.cos t : ℂ)) * (R2t t : ℂ)‖ +
            ‖(m : ℂ) * ((Real.cos t : ℂ) ^ 2 / z t - (Real.cos t : ℂ)) * (Rmt t : ℂ)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ‖((Real.cos t : ℂ) ^ 6 / z t - (Real.cos t : ℂ) ^ 5 -
              α / 2 * (Real.cos t : ℂ) ^ 3 - 3 * α ^ 2 / 8 * (Real.cos t : ℂ)) * (R0t t : ℂ)‖ +
            ‖Complex.I * (s : ℂ) *
              ((Real.cos t : ℂ) ^ 4 / z t - (Real.cos t : ℂ) ^ 3 - α / 2 * (Real.cos t : ℂ)) *
              (R1t t : ℂ)‖ +
            ‖(s : ℂ) ^ 2 * ((Real.cos t : ℂ) ^ 2 / z t - (Real.cos t : ℂ)) * (R2t t : ℂ)‖ +
            ‖(m : ℂ) * ((Real.cos t : ℂ) ^ 2 / z t - (Real.cos t : ℂ)) * (Rmt t : ℂ)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ 5000 * E * ‖z t‖⁻¹ := by
            have hEz : 0 ≤ E * ‖z t‖⁻¹ := mul_nonneg hE0 hzinv_pos.le
            linarith
    have := mul_le_mul h2s3_le hsum (norm_nonneg _) (by norm_num)
    linarith
  have hle := intervalIntegral.norm_integral_le_of_norm_le hpi0
    (Filter.Eventually.of_forall fun t ht => hpt t (Set.Ioc_subset_Icc_self ht))
    ((hcont_zinv.const_mul (10000 * E)).intervalIntegrable (μ := volume))
  rw [intervalIntegral.integral_const_mul] at hle
  have := mul_le_mul_of_nonneg_left hint_zinv (by positivity : 0 ≤ 10000 * E)
  linarith

lemma main_step4 {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0) (hm0 : 0 < m) (hm1 : m ≤ eps0) :
    ‖(∫ t in (0 : ℝ)..(Real.pi / 2), fPolyFn p m t) - IrealVal p m‖ ≤
      10000 * (p + m) ^ ((3 : ℝ) / 2) := by
  set s := sVal p
  set α := alphaVal p m
  set E := (p + m) ^ ((3 : ℝ) / 2)
  have hs0 : 0 < s := sVal_pos hp0
  have hs1 : s ≤ 1 / 100 := sVal_le hp0 hp1
  have hp3 : p = 3 * s ^ 2 := p_eq_three_sVal_sq hp0
  have hE0 : 0 ≤ E := by positivity
  have hE_eq : E = (p + m) * Real.sqrt (p + m) := rpow_three_halves_eq (by linarith)
  have hs_le_rt : s ≤ Real.sqrt (p + m) := Real.sqrt_le_sqrt (by linarith)
  have hs3_le : s ^ 3 ≤ E := by rw [hE_eq]; nlinarith
  have ⟨ha_ap, ha2_ap⟩ := alphaVal_approx hp0 hp1 hm0 hm1
  have toC : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.uIcc 0 (Real.pi / 2)) →
      IntervalIntegrable (fun t => (f t : ℂ)) volume 0 (Real.pi / 2) := fun hf =>
    (Complex.continuous_ofReal.comp_continuousOn hf).intervalIntegrable
  have hc_c0 : ContinuousOn (fun t : ℝ => (2 / Real.sqrt 3) * Real.cos t ^ 5 * R0t t)
      (Set.uIcc 0 (Real.pi / 2)) :=
    (continuousOn_const.mul (Real.continuous_cos.continuousOn.pow 5)).mul R_cont_and_bounds.1
  have hc_r03 : ContinuousOn (fun t : ℝ => (2 / Real.sqrt 3) * Real.cos t ^ 3 * R0t t)
      (Set.uIcc 0 (Real.pi / 2)) :=
    (continuousOn_const.mul (Real.continuous_cos.continuousOn.pow 3)).mul R_cont_and_bounds.1
  have hc_r01 : ContinuousOn (fun t : ℝ => (2 / Real.sqrt 3) * Real.cos t * R0t t)
      (Set.uIcc 0 (Real.pi / 2)) :=
    (continuousOn_const.mul Real.continuous_cos.continuousOn).mul R_cont_and_bounds.1
  have hc_r11 : ContinuousOn (fun t : ℝ => (2 / Real.sqrt 3) * Real.cos t * R1t t)
      (Set.uIcc 0 (Real.pi / 2)) :=
    (continuousOn_const.mul Real.continuous_cos.continuousOn).mul R_cont_and_bounds.2.1
  have hc_rm1 : ContinuousOn (fun t : ℝ => (2 / Real.sqrt 3) * Real.cos t * Rmt t)
      (Set.uIcc 0 (Real.pi / 2)) :=
    (continuousOn_const.mul Real.continuous_cos.continuousOn).mul R_cont_and_bounds.2.2.2.1
  let gConst : ℝ → ℝ := fun t => (2 / Real.sqrt 3) * Real.cos t ^ 5 * R0t t
  let gIs : ℝ → ℝ := fun t => (2 / Real.sqrt 3) * Real.cos t ^ 3 * (R0t t + R1t t)
  let gS2 : ℝ → ℝ := fun t => (2 / Real.sqrt 3) * Real.cos t *
    ((Real.cos t ^ 2 - 3 / 2) * R0t t - R1t t + R2t t)
  let gM : ℝ → ℝ := fun t => (2 / Real.sqrt 3) * Real.cos t * Rmt t
  have hc_gIs : ContinuousOn gIs (Set.uIcc 0 (Real.pi / 2)) :=
    (continuousOn_const.mul (Real.continuous_cos.continuousOn.pow 3)).mul
      (R_cont_and_bounds.1.add R_cont_and_bounds.2.1)
  have hc_gS2 : ContinuousOn gS2 (Set.uIcc 0 (Real.pi / 2)) :=
    (continuousOn_const.mul Real.continuous_cos.continuousOn).mul
      ((((Real.continuous_cos.continuousOn.pow 2).sub continuousOn_const).mul
        R_cont_and_bounds.1).sub R_cont_and_bounds.2.1 |>.add R_cont_and_bounds.2.2.1)
  have hsplit_poly : ∀ t : ℝ, fPolyFn p m t =
      ((gConst t : ℂ) + Complex.I * (s : ℂ) * (gIs t : ℂ) +
        (s : ℂ) ^ 2 * (gS2 t : ℂ) + (m : ℂ) * (gM t : ℂ)) +
      (((α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)) / 2) *
          (((2 / Real.sqrt 3) * Real.cos t ^ 3 * R0t t : ℝ) : ℂ) +
       (3 * (α ^ 2 - (-4 * (s : ℂ) ^ 2)) / 8) *
          (((2 / Real.sqrt 3) * Real.cos t * R0t t : ℝ) : ℂ) +
       (Complex.I * (s : ℂ) * (α - 2 * Complex.I * (s : ℂ)) / 2) *
          (((2 / Real.sqrt 3) * Real.cos t * R1t t : ℝ) : ℂ)) := by
    intro t
    simp only [fPolyFn, gConst, gIs, gS2, gM, s, α, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_ofNat]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hI_real_eq : ∫ t in (0 : ℝ)..(Real.pi / 2),
      ((gConst t : ℂ) + Complex.I * (s : ℂ) * (gIs t : ℂ) +
        (s : ℂ) ^ 2 * (gS2 t : ℂ) + (m : ℂ) * (gM t : ℂ)) = IrealVal p m := by
    have hi1 : IntervalIntegrable (fun t => (gConst t : ℂ)) volume 0 (Real.pi / 2) := toC hc_c0
    have hi2 : IntervalIntegrable (fun t => Complex.I * (s : ℂ) * (gIs t : ℂ)) volume 0 (Real.pi / 2) :=
      (toC hc_gIs).const_mul _
    have hi3 : IntervalIntegrable (fun t => (s : ℂ) ^ 2 * (gS2 t : ℂ)) volume 0 (Real.pi / 2) :=
      (toC hc_gS2).const_mul _
    have hi4 : IntervalIntegrable (fun t => (m : ℂ) * (gM t : ℂ)) volume 0 (Real.pi / 2) :=
      (toC hc_rm1).const_mul _
    rw [intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
      intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    change ((∫ t in (0 : ℝ)..(Real.pi / 2), gConst t : ℝ) : ℂ) +
      Complex.I * (s : ℂ) * ((∫ t in (0 : ℝ)..(Real.pi / 2), gIs t : ℝ) : ℂ) +
      (s : ℂ) ^ 2 * ((∫ t in (0 : ℝ)..(Real.pi / 2), gS2 t : ℝ) : ℂ) +
      (m : ℂ) * ((∫ t in (0 : ℝ)..(Real.pi / 2), gM t : ℝ) : ℂ) = IrealVal p m
    rw [show ∫ t in (0 : ℝ)..(Real.pi / 2), gConst t = -4 / 3 from integral_g_const,
      show ∫ t in (0 : ℝ)..(Real.pi / 2), gIs t = -4 / 3 from integral_g_is,
      show ∫ t in (0 : ℝ)..(Real.pi / 2), gS2 t = 7 / 4 + Real.log 3 / 2 from integral_g_s2,
      show ∫ t in (0 : ℝ)..(Real.pi / 2), gM t = Real.log 2 / 6 from integral_g_m]
    simp only [IrealVal, s, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_ofNat]
  have hi_err1 : IntervalIntegrable (fun t : ℝ =>
      ((α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)) / 2) *
        (((2 / Real.sqrt 3) * Real.cos t ^ 3 * R0t t : ℝ) : ℂ)) volume 0 (Real.pi / 2) :=
    (toC hc_r03).const_mul _
  have hi_err2 : IntervalIntegrable (fun t : ℝ =>
      (3 * (α ^ 2 - (-4 * (s : ℂ) ^ 2)) / 8) *
        (((2 / Real.sqrt 3) * Real.cos t * R0t t : ℝ) : ℂ)) volume 0 (Real.pi / 2) :=
    (toC hc_r01).const_mul _
  have hi_err3 : IntervalIntegrable (fun t : ℝ =>
      (Complex.I * (s : ℂ) * (α - 2 * Complex.I * (s : ℂ)) / 2) *
        (((2 / Real.sqrt 3) * Real.cos t * R1t t : ℝ) : ℂ)) volume 0 (Real.pi / 2) :=
    (toC hc_r11).const_mul _
  have hi_main : IntervalIntegrable (fun t : ℝ =>
      (gConst t : ℂ) + Complex.I * (s : ℂ) * (gIs t : ℂ) +
        (s : ℂ) ^ 2 * (gS2 t : ℂ) + (m : ℂ) * (gM t : ℂ)) volume 0 (Real.pi / 2) :=
    (((toC hc_c0).add ((toC hc_gIs).const_mul _)).add ((toC hc_gS2).const_mul _)).add
      ((toC hc_rm1).const_mul _)
  have hdiff_int : (∫ t in (0 : ℝ)..(Real.pi / 2), fPolyFn p m t) - IrealVal p m =
      ((α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)) / 2) *
        ((∫ t in (0 : ℝ)..(Real.pi / 2), (2 / Real.sqrt 3) * Real.cos t ^ 3 * R0t t : ℝ) : ℂ) +
      (3 * (α ^ 2 - (-4 * (s : ℂ) ^ 2)) / 8) *
        ((∫ t in (0 : ℝ)..(Real.pi / 2), (2 / Real.sqrt 3) * Real.cos t * R0t t : ℝ) : ℂ) +
      (Complex.I * (s : ℂ) * (α - 2 * Complex.I * (s : ℂ)) / 2) *
        ((∫ t in (0 : ℝ)..(Real.pi / 2), (2 / Real.sqrt 3) * Real.cos t * R1t t : ℝ) : ℂ) := by
    rw [show (∫ t in (0 : ℝ)..(Real.pi / 2), fPolyFn p m t) =
        ∫ t in (0 : ℝ)..(Real.pi / 2),
          (((gConst t : ℂ) + Complex.I * (s : ℂ) * (gIs t : ℂ) +
              (s : ℂ) ^ 2 * (gS2 t : ℂ) + (m : ℂ) * (gM t : ℂ)) +
            (((α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)) / 2) *
                (((2 / Real.sqrt 3) * Real.cos t ^ 3 * R0t t : ℝ) : ℂ) +
             (3 * (α ^ 2 - (-4 * (s : ℂ) ^ 2)) / 8) *
                (((2 / Real.sqrt 3) * Real.cos t * R0t t : ℝ) : ℂ) +
             (Complex.I * (s : ℂ) * (α - 2 * Complex.I * (s : ℂ)) / 2) *
                (((2 / Real.sqrt 3) * Real.cos t * R1t t : ℝ) : ℂ))) from
      intervalIntegral.integral_congr fun t _ => hsplit_poly t]
    rw [intervalIntegral.integral_add hi_main ((hi_err1.add hi_err2).add hi_err3),
      hI_real_eq, add_sub_cancel_left,
      intervalIntegral.integral_add (hi_err1.add hi_err2) hi_err3,
      intervalIntegral.integral_add hi_err1 hi_err2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  rw [hdiff_int]
  have ⟨hb1, hb2, hb3⟩ := real_integral_bounds
  have ha_ap' : ‖α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)‖ ≤ 10 * E := ha_ap
  have ha2_ap' : ‖α ^ 2 - (-4 * (s : ℂ) ^ 2)‖ ≤ 50 * E := ha2_ap
  have hcoeff3 : ‖Complex.I * (s : ℂ) * (α - 2 * Complex.I * (s : ℂ)) / 2‖ ≤ 2 * E := by
    have hd : α - 2 * Complex.I * (s : ℂ) =
        (α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)) + 2 * (s : ℂ) ^ 2 := by ring
    have hd_le : ‖α - 2 * Complex.I * (s : ℂ)‖ ≤ 10 * E + 2 * s ^ 2 := by
      rw [hd]
      calc _ ≤ ‖α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)‖ + ‖2 * (s : ℂ) ^ 2‖ := norm_add_le _ _
        _ ≤ 10 * E + 2 * s ^ 2 := by
            have : ‖2 * (s : ℂ) ^ 2‖ = 2 * s ^ 2 := by
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le]; norm_num
            linarith
    rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hs0.le]
    norm_num
    nlinarith
  calc _ ≤ ‖((α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)) / 2) *
          ((∫ t in (0 : ℝ)..(Real.pi / 2), (2 / Real.sqrt 3) * Real.cos t ^ 3 * R0t t : ℝ) : ℂ) +
        (3 * (α ^ 2 - (-4 * (s : ℂ) ^ 2)) / 8) *
          ((∫ t in (0 : ℝ)..(Real.pi / 2), (2 / Real.sqrt 3) * Real.cos t * R0t t : ℝ) : ℂ)‖ +
        ‖(Complex.I * (s : ℂ) * (α - 2 * Complex.I * (s : ℂ)) / 2) *
          ((∫ t in (0 : ℝ)..(Real.pi / 2), (2 / Real.sqrt 3) * Real.cos t * R1t t : ℝ) : ℂ)‖ :=
          norm_add_le _ _
    _ ≤ ‖((α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)) / 2) *
          ((∫ t in (0 : ℝ)..(Real.pi / 2), (2 / Real.sqrt 3) * Real.cos t ^ 3 * R0t t : ℝ) : ℂ)‖ +
        ‖(3 * (α ^ 2 - (-4 * (s : ℂ) ^ 2)) / 8) *
          ((∫ t in (0 : ℝ)..(Real.pi / 2), (2 / Real.sqrt 3) * Real.cos t * R0t t : ℝ) : ℂ)‖ +
        ‖(Complex.I * (s : ℂ) * (α - 2 * Complex.I * (s : ℂ)) / 2) *
          ((∫ t in (0 : ℝ)..(Real.pi / 2), (2 / Real.sqrt 3) * Real.cos t * R1t t : ℝ) : ℂ)‖ := by
          gcongr; exact norm_add_le _ _
    _ = ‖α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)‖ / 2 *
          |∫ t in (0 : ℝ)..(Real.pi / 2), (2 / Real.sqrt 3) * Real.cos t ^ 3 * R0t t| +
        3 * ‖α ^ 2 - (-4 * (s : ℂ) ^ 2)‖ / 8 *
          |∫ t in (0 : ℝ)..(Real.pi / 2), (2 / Real.sqrt 3) * Real.cos t * R0t t| +
        ‖Complex.I * (s : ℂ) * (α - 2 * Complex.I * (s : ℂ)) / 2‖ *
          |∫ t in (0 : ℝ)..(Real.pi / 2), (2 / Real.sqrt 3) * Real.cos t * R1t t| := by
          simp [norm_mul, norm_div, Complex.norm_real]
    _ ≤ (10 * E / 2) * 100 + (3 * (50 * E) / 8) * 100 + (2 * E) * 100 := by
          have h1 := mul_le_mul (by linarith : ‖α - (2 * Complex.I * (s : ℂ) + 2 * (s : ℂ) ^ 2)‖ / 2 ≤ 10 * E / 2)
            hb1 (abs_nonneg _) (by positivity)
          have h2 := mul_le_mul (by linarith : 3 * ‖α ^ 2 - (-4 * (s : ℂ) ^ 2)‖ / 8 ≤ 3 * (50 * E) / 8)
            hb2 (abs_nonneg _) (by positivity)
          have h3 := mul_le_mul hcoeff3 hb3 (abs_nonneg _) (by positivity)
          linarith
    _ ≤ 10000 * E := by linarith

lemma main_bound {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ eps0) (hm0 : 0 < m) (hm1 : m ≤ eps0) :
    ‖OMA.S_mo_499712.kltIntegral p m -
      (-3 - (p : ℂ) / 12 *
        ((Real.log p : ℂ) - Complex.I * (Real.pi : ℂ) -
          2 * (Real.log 2 : ℂ) - 3 * (Real.log 3 : ℂ) - 1) +
        (Real.log 2 : ℂ) / 6 * (m : ℂ))‖ ≤
      10 ^ 15 * (p + m) ^ ((3 : ℝ) / 2) * (1 + |Real.log p|) := by
  set s := sVal p
  set E := (p + m) ^ ((3 : ℝ) / 2)
  set L := 1 + |Real.log p|
  have hp3 : p = 3 * s ^ 2 := p_eq_three_sVal_sq hp0
  have hE0 : 0 ≤ E := by positivity
  have hL_ge : 1 ≤ L := by linarith [abs_nonneg (Real.log p)]
  have hstep1 := main_step1 hp0 hp1 hm0 hm1
  have hIjet_eq := main_step2 hp0 hp1 hm0 hm1
  have hstep3 := main_step3 hp0 hp1 hm0 hm1
  have hstep4 := main_step4 hp0 hp1 hm0 hm1
  set singMain : ℂ := -5 / 3 + 4 / 3 * Complex.I * (s : ℂ) +
    (s : ℂ) ^ 2 * (-3 / 2 - (Real.log p : ℂ) / 4 + Complex.I * (Real.pi : ℂ) / 4 +
      (Real.log 2 : ℂ) / 2 + (Real.log 3 : ℂ) / 4)
  have hmain_id : singMain + IrealVal p m =
      -3 - (p : ℂ) / 12 *
        ((Real.log p : ℂ) - Complex.I * (Real.pi : ℂ) -
          2 * (Real.log 2 : ℂ) - 3 * (Real.log 3 : ℂ) - 1) +
        (Real.log 2 : ℂ) / 6 * (m : ℂ) := by
    have hp3c : (p : ℂ) = 3 * (s : ℂ) ^ 2 := by exact_mod_cast hp3
    rw [hp3c]
    simp only [singMain, IrealVal, s, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have hsing : ‖singularCombo p m - singMain‖ ≤ 2000 * E * L :=
    singularCombo_approx hp0 hp1 hm0 hm1
  have htot_split : OMA.S_mo_499712.kltIntegral p m -
      (-3 - (p : ℂ) / 12 *
        ((Real.log p : ℂ) - Complex.I * (Real.pi : ℂ) -
          2 * (Real.log 2 : ℂ) - 3 * (Real.log 3 : ℂ) - 1) +
        (Real.log 2 : ℂ) / 6 * (m : ℂ)) =
      (OMA.S_mo_499712.kltIntegral p m - IjetVal p m) +
      (singularCombo p m - singMain) +
      ((∫ t in (0 : ℝ)..(Real.pi / 2), fRemFn p m t) - (∫ t in (0 : ℝ)..(Real.pi / 2), fPolyFn p m t)) +
      ((∫ t in (0 : ℝ)..(Real.pi / 2), fPolyFn p m t) - IrealVal p m) := by
    rw [← hmain_id, hIjet_eq]
    ring
  rw [htot_split]
  calc _ ≤ ‖(OMA.S_mo_499712.kltIntegral p m - IjetVal p m) + (singularCombo p m - singMain) +
          ((∫ t in (0 : ℝ)..(Real.pi / 2), fRemFn p m t) - (∫ t in (0 : ℝ)..(Real.pi / 2), fPolyFn p m t))‖ +
          ‖(∫ t in (0 : ℝ)..(Real.pi / 2), fPolyFn p m t) - IrealVal p m‖ := norm_add_le _ _
    _ ≤ ‖(OMA.S_mo_499712.kltIntegral p m - IjetVal p m) + (singularCombo p m - singMain)‖ +
          ‖(∫ t in (0 : ℝ)..(Real.pi / 2), fRemFn p m t) - (∫ t in (0 : ℝ)..(Real.pi / 2), fPolyFn p m t)‖ +
          ‖(∫ t in (0 : ℝ)..(Real.pi / 2), fPolyFn p m t) - IrealVal p m‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖OMA.S_mo_499712.kltIntegral p m - IjetVal p m‖ + ‖singularCombo p m - singMain‖ +
          ‖(∫ t in (0 : ℝ)..(Real.pi / 2), fRemFn p m t) - (∫ t in (0 : ℝ)..(Real.pi / 2), fPolyFn p m t)‖ +
          ‖(∫ t in (0 : ℝ)..(Real.pi / 2), fPolyFn p m t) - IrealVal p m‖ := by gcongr; exact norm_add_le _ _
    _ ≤ 4 * 10 ^ 14 * E * L + 2000 * E * L + 200000 * E * L + 10000 * E := by linarith
    _ ≤ 10 ^ 15 * E * L := by nlinarith

end Mo499712Proof

theorem OMA.solution : type_of% @OMA.S_mo_499712.main := by
  refine ⟨Mo499712Proof.eps0, by unfold Mo499712Proof.eps0; norm_num, 10 ^ 15, by norm_num, ?_⟩
  intro δp δm hp0 hp1 hm0 hm1
  exact Mo499712Proof.main_bound hp0 hp1 hm0 hm1
