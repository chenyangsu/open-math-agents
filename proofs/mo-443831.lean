import OMAStatements.S_mo_443831

namespace MO443831Proof

open OMA.S_mo_443831
open Filter MeasureTheory Set Topology
open scoped Nat

/-! ### Section 1: Potential `qPot` and holomorphic transport coefficients `bCoeff`, `aCoeff` -/

lemma isOpen_holStrip : IsOpen holStrip := by
  unfold holStrip
  exact isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

lemma mem_holStrip_ofReal (t : ℝ) : (t : ℂ) ∈ holStrip := by
  simp [holStrip, Real.pi_pos]

lemma mem_holStrip_neg {z : ℂ} (hz : z ∈ holStrip) : -z ∈ holStrip := by
  simpa [holStrip] using hz

lemma mem_holStrip_smul_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {z : ℂ} (hz : z ∈ holStrip) :
    (u : ℂ) * z ∈ holStrip := by
  simp only [holStrip, Set.mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, abs_mul, abs_of_nonneg hu0] at hz ⊢
  calc u * |z.im| ≤ 1 * |z.im| := mul_le_mul_of_nonneg_right hu1 (abs_nonneg _)
    _ = |z.im| := one_mul _
    _ < Real.pi / 2 := hz

lemma cosh_ne_zero_of_mem_holStrip {z : ℂ} (hz : z ∈ holStrip) : Complex.cosh z ≠ 0 := by
  intro h
  have h1 : Complex.exp (2 * z) = -1 := by
    rw [Complex.cosh] at h
    have h2 : Complex.exp z + Complex.exp (-z) = 0 := by
      have := congrArg (· * 2) h
      simpa using this
    have h3 : Complex.exp z = -Complex.exp (-z) := eq_neg_of_add_eq_zero_left h2
    calc Complex.exp (2 * z) = Complex.exp (z + z) := by ring_nf
      _ = Complex.exp z * Complex.exp z := Complex.exp_add z z
      _ = (-Complex.exp (-z)) * Complex.exp z := by rw [h3]
      _ = -(Complex.exp (-z) * Complex.exp z) := by ring
      _ = -Complex.exp (-z + z) := by rw [← Complex.exp_add]
      _ = -1 := by simp
  have hpi : Complex.exp (2 * z) = Complex.exp ((Real.pi : ℂ) * Complex.I) := by
    rw [h1, Complex.exp_pi_mul_I]
  rw [Complex.exp_eq_exp_iff_exists_int] at hpi
  rcases hpi with ⟨k, hk⟩
  have him : 2 * z.im = Real.pi + (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa [Complex.mul_im, Complex.mul_re] using this
  simp only [holStrip, Set.mem_ofPred_eq] at hz
  have hlt : |2 * z.im| < Real.pi := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  rw [him] at hlt
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hk_abs : |(1 : ℝ) + (k : ℝ) * 2| < 1 := by
    have hfac : Real.pi + (k : ℝ) * (2 * Real.pi) = (1 + (k : ℝ) * 2) * Real.pi := by ring
    rw [hfac, abs_mul, abs_of_pos hpi_pos] at hlt
    nlinarith
  rw [abs_lt] at hk_abs
  have hk1 : (-1 : ℤ) < k := by
    have : (-1 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast this
  have hk2 : k < (0 : ℤ) := by
    have : (k : ℝ) < (0 : ℝ) := by linarith
    exact_mod_cast this
  omega

lemma sinh_ne_zero_of_mem_holStrip {z : ℂ} (hz : z ∈ holStrip) (hz0 : z ≠ 0) :
    Complex.sinh z ≠ 0 := by
  intro h
  have h1 : Complex.exp (2 * z) = 1 := by
    rw [Complex.sinh] at h
    have h2 : Complex.exp z - Complex.exp (-z) = 0 := by
      have := congrArg (· * 2) h
      simpa using this
    have h3 : Complex.exp z = Complex.exp (-z) := sub_eq_zero.mp h2
    calc Complex.exp (2 * z) = Complex.exp (z + z) := by ring_nf
      _ = Complex.exp z * Complex.exp z := Complex.exp_add z z
      _ = Complex.exp (-z) * Complex.exp z := by rw [h3]
      _ = Complex.exp (-z + z) := by rw [← Complex.exp_add]
      _ = 1 := by simp
  have h0 : Complex.exp (2 * z) = Complex.exp 0 := by simpa using h1
  rw [Complex.exp_eq_exp_iff_exists_int] at h0
  rcases h0 with ⟨k, hk⟩
  have hre : 2 * z.re = 0 := by
    have := congrArg Complex.re hk
    simpa [Complex.mul_re, Complex.mul_im] using this
  have him : 2 * z.im = (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa [Complex.mul_im, Complex.mul_re] using this
  simp only [holStrip, Set.mem_ofPred_eq] at hz
  have hlt : |2 * z.im| < Real.pi := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  rw [him] at hlt
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hk_abs : |(k : ℝ)| < 1 / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hlt
    nlinarith
  rw [abs_lt] at hk_abs
  have hk0 : k = 0 := by
    have hk1 : (-1 : ℤ) < k := by
      have : (-1 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this
    have hk2 : k < (1 : ℤ) := by
      have : (k : ℝ) < (1 : ℝ) := by linarith
      exact_mod_cast this
    omega
  subst hk0
  apply hz0
  apply Complex.ext
  · simp; linarith
  · simp at him ⊢; linarith

/-- Removable singularity helper: `1 / sinh(z)^2 - 1 / z^2` extended to `-1/3` at `0`. -/
noncomputable def sinhKern (z : ℂ) : ℂ :=
  if z = 0 then -(1 / 3 : ℂ) else 1 / Complex.sinh z ^ 2 - 1 / z ^ 2

lemma sinhKern_even (z : ℂ) : sinhKern (-z) = sinhKern z := by
  unfold sinhKern
  by_cases hz : z = 0
  · simp [hz]
  · simp [hz, Complex.sinh_neg]

lemma sinhKern_real (t : ℝ) : (sinhKern (t : ℂ)).im = 0 := by
  unfold sinhKern
  by_cases ht : t = 0
  · simp [ht]
  · have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    rw [if_neg htc, ← Complex.ofReal_sinh]
    have : 1 / ((Real.sinh t : ℂ) ^ 2) - 1 / ((t : ℂ) ^ 2) =
        ((1 / Real.sinh t ^ 2 - 1 / t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_im]

lemma tendsto_sinh_sub_div_cube :
    Tendsto (fun z : ℂ => (Complex.sinh z - z) / z ^ 3) (𝓝[≠] 0) (𝓝 (1 / 6 : ℂ)) := by
  have hexp : ∀ z : ℂ,
      HasSum (fun n : ℕ => z ^ n / (n ! : ℂ)) (Complex.exp z) := by
    intro z
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable z).hasSum
  have htail : ∀ z : ℂ,
      HasSum (fun n : ℕ => z ^ (n + 4) / ((n + 4)! : ℂ))
        (Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6)) := by
    intro z
    have h := (hasSum_nat_add_iff' 4).mpr (hexp z)
    have hsum4 : ∑ i ∈ Finset.range 4, z ^ i / (i ! : ℂ) =
        1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial, Nat.cast_one, Nat.cast_mul, div_one]
      ring
    rwa [hsum4] at h
  have hbound : ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6)‖ ≤ ‖z‖ ^ 4 * Real.exp 1 := by
    intro z hz
    have hsum : Summable (fun n : ℕ => ‖z‖ ^ 4 * (1 ^ n / (n ! : ℝ))) := by
      simpa using (Real.summable_pow_div_factorial 1).mul_left (‖z‖ ^ 4)
    have hterm : ∀ n : ℕ, ‖z ^ (n + 4) / ((n + 4)! : ℂ)‖ ≤ ‖z‖ ^ 4 * (1 ^ n / (n ! : ℝ)) := by
      intro n
      rw [norm_div, norm_pow, Complex.norm_natCast, pow_add]
      have hfac : (n ! : ℝ) ≤ ((n + 4)! : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have hzn : ‖z‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
      calc ‖z‖ ^ n * ‖z‖ ^ 4 / ((n + 4)! : ℝ)
          ≤ 1 * ‖z‖ ^ 4 / (n ! : ℝ) := by gcongr
        _ = ‖z‖ ^ 4 * (1 ^ n / (n ! : ℝ)) := by ring
    have hnorm_sum : Summable (fun n : ℕ => ‖z ^ (n + 4) / ((n + 4)! : ℂ)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
    rw [← (htail z).tsum_eq]
    calc ‖∑' n : ℕ, z ^ (n + 4) / ((n + 4)! : ℂ)‖
        ≤ ∑' n : ℕ, ‖z ^ (n + 4) / ((n + 4)! : ℂ)‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, ‖z‖ ^ 4 * (1 ^ n / (n ! : ℝ)) :=
          Summable.tsum_le_tsum hterm hnorm_sum hsum
      _ = ‖z‖ ^ 4 * ∑' n : ℕ, (1 : ℝ) ^ n / (n ! : ℝ) := tsum_mul_left
      _ = ‖z‖ ^ 4 * Real.exp 1 := by
          congr 1
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min 1 (ε / (2 * Real.exp 1)), lt_min one_pos (by positivity), fun z hz hz0 => ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz0
  rw [dist_zero_right] at hz
  have hz1 : ‖z‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hz (min_le_left _ _))
  have hz_eps : ‖z‖ < ε / (2 * Real.exp 1) := lt_of_lt_of_le hz (min_le_right _ _)
  have hrem_pos := hbound z hz1
  have hrem_neg := hbound (-z) (by simpa using hz1)
  have hdiff : (Complex.sinh z - z) / z ^ 3 - 1 / 6 =
      ((Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6)) -
       (Complex.exp (-z) - (1 + (-z) + (-z) ^ 2 / 2 + (-z) ^ 3 / 6))) / (2 * z ^ 3) := by
    rw [Complex.sinh]
    field_simp [hz0]
    ring
  rw [dist_eq_norm, hdiff, norm_div, norm_mul, Complex.norm_ofNat, norm_pow]
  have hnum : ‖(Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6)) -
      (Complex.exp (-z) - (1 + (-z) + (-z) ^ 2 / 2 + (-z) ^ 3 / 6))‖ ≤
      2 * (‖z‖ ^ 4 * Real.exp 1) := by
    calc _ ≤ ‖Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6)‖ +
          ‖Complex.exp (-z) - (1 + (-z) + (-z) ^ 2 / 2 + (-z) ^ 3 / 6)‖ := norm_sub_le _ _
      _ ≤ ‖z‖ ^ 4 * Real.exp 1 + ‖-z‖ ^ 4 * Real.exp 1 := add_le_add hrem_pos hrem_neg
      _ = 2 * (‖z‖ ^ 4 * Real.exp 1) := by rw [norm_neg]; ring
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  calc _ ≤ (2 * (‖z‖ ^ 4 * Real.exp 1)) / (2 * ‖z‖ ^ 3) := by gcongr
    _ = ‖z‖ * Real.exp 1 := by field_simp [ne_of_gt hzpos]
    _ < (ε / (2 * Real.exp 1)) * Real.exp 1 := by gcongr
    _ = ε / 2 := by field_simp [ne_of_gt (Real.exp_pos 1)]
    _ < ε := half_lt_self hε

lemma sinhKern_continuousAt_zero : ContinuousAt sinhKern 0 := by
  rw [ContinuousAt, show sinhKern 0 = -(1 / 3 : ℂ) by simp [sinhKern]]
  have hnhds : 𝓝 (0 : ℂ) = 𝓝[≠] (0 : ℂ) ⊔ pure (0 : ℂ) := by
    rw [← nhdsWithin_univ, ← Set.compl_union_self ({0} : Set ℂ), nhdsWithin_union,
      nhdsWithin_singleton]
  rw [hnhds, tendsto_sup]
  refine ⟨?_, ?_⟩
  · have h_sinh_div : Tendsto (fun z : ℂ => Complex.sinh z / z) (𝓝[≠] 0) (𝓝 1) := by
      have hd : HasDerivAt Complex.sinh 1 0 := by simpa using Complex.hasDerivAt_sinh 0
      simpa [div_eq_inv_mul] using hd.tendsto_slope_zero
    have h_inv : Tendsto (fun z : ℂ => z / Complex.sinh z) (𝓝[≠] 0) (𝓝 1) := by
      have h1 := h_sinh_div.inv₀ one_ne_zero
      simp only [inv_one] at h1
      exact h1.congr (fun z => by simp [inv_div])
    have h_prod : Tendsto
        (fun z : ℂ => -((Complex.sinh z - z) / z ^ 3) * (z / Complex.sinh z) ^ 2 *
          (1 + Complex.sinh z / z)) (𝓝[≠] 0) (𝓝 (-(1 / 6 : ℂ) * 1 ^ 2 * (1 + 1))) :=
      ((tendsto_sinh_sub_div_cube.neg).mul (h_inv.pow 2)).mul (tendsto_const_nhds.add h_sinh_div)
    have hval : -(1 / 6 : ℂ) * 1 ^ 2 * (1 + 1) = -(1 / 3 : ℂ) := by ring
    rw [hval] at h_prod
    refine h_prod.congr' ?_
    have hmem : holStrip \ {0} ∈ 𝓝[≠] (0 : ℂ) :=
      sdiff_mem_nhdsWithin_compl (isOpen_holStrip.mem_nhds (mem_holStrip_ofReal 0)) {0}
    filter_upwards [hmem] with z hz
    have hz0 : z ≠ 0 := hz.2
    have hsz : Complex.sinh z ≠ 0 := sinh_ne_zero_of_mem_holStrip hz.1 hz0
    simp only [sinhKern, if_neg hz0]
    field_simp [hz0, hsz]
    ring
  · simpa [sinhKern] using tendsto_pure_nhds sinhKern (0 : ℂ)

lemma sinhKern_differentiableOn : DifferentiableOn ℂ sinhKern holStrip := by
  have h0 : holStrip ∈ 𝓝 (0 : ℂ) := isOpen_holStrip.mem_nhds (mem_holStrip_ofReal 0)
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff h0]
  refine ⟨?_, sinhKern_continuousAt_zero⟩
  intro z hz
  have hz0 : z ≠ 0 := hz.2
  have hsz : Complex.sinh z ≠ 0 := sinh_ne_zero_of_mem_holStrip hz.1 hz0
  have hopen : IsOpen (holStrip \ {0}) := isOpen_holStrip.sdiff isClosed_singleton
  refine (DifferentiableAt.differentiableWithinAt ?_)
  have hEq : sinhKern =ᶠ[𝓝 z] fun w => 1 / Complex.sinh w ^ 2 - 1 / w ^ 2 := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact if_neg hw.2
  rw [hEq.differentiableAt_iff]
  exact ((differentiableAt_const 1).div (Complex.differentiable_sinh.differentiableAt.pow 2)
    (pow_ne_zero 2 hsz)).sub ((differentiableAt_const 1).div (differentiableAt_id.pow 2)
    (pow_ne_zero 2 hz0))

/-- The Liouville potential `q_{α,β}(z)` on `holStrip`. -/
noncomputable def qPot (α β : ℝ) (z : ℂ) : ℂ :=
  ((α ^ 2 - 1 / 4 : ℝ) : ℂ) * sinhKern z +
    ((1 / 4 - β ^ 2 : ℝ) : ℂ) / Complex.cosh z ^ 2

lemma qPot_even (α β : ℝ) (z : ℂ) : qPot α β (-z) = qPot α β z := by
  simp [qPot, sinhKern_even, Complex.cosh_neg]

lemma qPot_real (α β t : ℝ) : (qPot α β (t : ℂ)).im = 0 := by
  unfold qPot
  rw [Complex.add_im]
  have h1 : (((α ^ 2 - 1 / 4 : ℝ) : ℂ) * sinhKern (t : ℂ)).im = 0 := by
    rw [Complex.mul_im, Complex.ofReal_im, sinhKern_real]
    ring
  have h2 : (((1 / 4 - β ^ 2 : ℝ) : ℂ) / Complex.cosh (t : ℂ) ^ 2).im = 0 := by
    rw [← Complex.ofReal_cosh]
    have : (((1 / 4 - β ^ 2 : ℝ) : ℂ) / (Real.cosh t : ℂ) ^ 2) =
        (((1 / 4 - β ^ 2) / Real.cosh t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_im]
  rw [h1, h2, add_zero]

lemma qPot_differentiableOn (α β : ℝ) : DifferentiableOn ℂ (qPot α β) holStrip := by
  refine (DifferentiableOn.const_mul sinhKern_differentiableOn _).add ?_
  intro z hz
  refine ((differentiableAt_const _).div (Complex.differentiable_cosh.differentiableAt.pow 2)
    (pow_ne_zero 2 (cosh_ne_zero_of_mem_holStrip hz))).differentiableWithinAt

lemma deriv_comp_neg (g : ℂ → ℂ) (z : ℂ) :
    deriv (fun w => g (-w)) z = -deriv g (-z) := by
  by_cases hd : DifferentiableAt ℂ g (-z)
  · have h1 := (hd.hasDerivAt.comp z (hasDerivAt_neg z)).deriv
    simpa [Function.comp_def] using h1
  · have h2 : ¬ DifferentiableAt ℂ (fun w => g (-w)) z := by
      intro h3
      have h4 : DifferentiableAt ℂ ((fun u => g (-u)) ∘ (fun w => -w)) (-z) :=
        DifferentiableAt.comp (-z) (by simpa using h3) (differentiableAt_id.neg)
      have h5 : ((fun u => g (-u)) ∘ (fun w => -w)) = g := by ext w; simp
      rw [h5] at h4
      exact hd h4
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt h2, neg_zero]

lemma deriv_even_eq_neg {g : ℂ → ℂ} (hg : ∀ z, g (-z) = g z) (z : ℂ) :
    deriv g (-z) = -deriv g z := by
  have h : deriv (fun w => g (-w)) z = deriv g z := by
    congr 1; ext w; exact hg w
  rw [deriv_comp_neg] at h
  exact neg_eq_iff_eq_neg.mp h

lemma deriv_odd_eq_pos {g : ℂ → ℂ} (hg : ∀ z, g (-z) = -g z) (z : ℂ) :
    deriv g (-z) = deriv g z := by
  have h : deriv (fun w => g (-w)) z = -deriv g z := by
    have h1 : (fun w => g (-w)) = -g := by ext w; exact hg w
    rw [h1, deriv.neg]
  rw [deriv_comp_neg] at h
  exact neg_inj.mp h

lemma deriv_im_zero_of_real {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g holStrip)
    (hr : ∀ t : ℝ, (g (t : ℂ)).im = 0) (t : ℝ) : (deriv g (t : ℂ)).im = 0 := by
  have hdt : HasDerivAt g (deriv g (t : ℂ)) (t : ℂ) :=
    (hd.differentiableAt (isOpen_holStrip.mem_nhds (mem_holStrip_ofReal t))).hasDerivAt
  have hcomp : HasDerivAt (fun x : ℝ => g (x : ℂ)) (deriv g (t : ℂ)) t := hdt.comp_ofReal
  have him : HasDerivAt (fun x : ℝ => (g (x : ℂ)).im) (deriv g (t : ℂ)).im t :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hcomp)
  have hzero : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
  have heq : (fun x : ℝ => (g (x : ℂ)).im) = fun _ => (0 : ℝ) := funext hr
  rw [heq] at him
  exact him.unique hzero

/-- Recursive transport coefficients `b_m(z)` (with `a_m(z) = z^m * b_m(z)`). -/
noncomputable def bCoeff (α β : ℝ) : ℕ → ℂ → ℂ
  | 0 => fun _ => (((2 : ℝ) ^ α * Real.Gamma (α + 1) : ℝ) : ℂ)
  | m + 1 => fun z =>
      -(1 / 2 : ℂ) * ∫ u in (0 : ℝ)..(1 : ℝ), ((u : ℝ) ^ m : ℂ) *
        (deriv (deriv (bCoeff α β m)) ((u : ℂ) * z) +
          (1 - 2 * (α : ℂ)) * dslope (deriv (bCoeff α β m)) 0 ((u : ℂ) * z) -
          qPot α β ((u : ℂ) * z) * bCoeff α β m ((u : ℂ) * z))

/-- The transport forcing function `F_m(z)`. -/
noncomputable def FCoeff (α β : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  deriv (deriv (bCoeff α β m)) z +
    (1 - 2 * (α : ℂ)) * dslope (deriv (bCoeff α β m)) 0 z -
    qPot α β z * bCoeff α β m z

lemma bCoeff_succ_eq (α β : ℝ) (m : ℕ) (z : ℂ) :
    bCoeff α β (m + 1) z =
      -(1 / 2 : ℂ) * ∫ u in (0 : ℝ)..(1 : ℝ), ((u : ℝ) ^ m : ℂ) * FCoeff α β m ((u : ℂ) * z) := rfl

/-- The full holomorphic coefficients `a_m(z) = z^m * b_m(z)`. -/
noncomputable def aCoeff (α β : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  z ^ m * bCoeff α β m z

lemma bCoeff_props (α β : ℝ) : ∀ m : ℕ,
    DifferentiableOn ℂ (bCoeff α β m) holStrip ∧
    (∀ z, bCoeff α β m (-z) = bCoeff α β m z) ∧
    (∀ t : ℝ, (bCoeff α β m (t : ℂ)).im = 0)
  | 0 => by
      refine ⟨differentiableOn_const _, fun _ => rfl, fun _ => by simp [bCoeff]⟩
  | m + 1 => by
      obtain ⟨hd, heven, hreal⟩ := bCoeff_props α β m
      have hd1 : DifferentiableOn ℂ (deriv (bCoeff α β m)) holStrip :=
        hd.deriv isOpen_holStrip
      have hd2 : DifferentiableOn ℂ (deriv (deriv (bCoeff α β m))) holStrip :=
        hd1.deriv isOpen_holStrip
      have hdslope : DifferentiableOn ℂ (dslope (deriv (bCoeff α β m)) 0) holStrip :=
        (Complex.differentiableOn_dslope (isOpen_holStrip.mem_nhds (mem_holStrip_ofReal 0))).mpr hd1
      have hF_diff : DifferentiableOn ℂ (FCoeff α β m) holStrip :=
        (hd2.add (hdslope.const_mul _)).sub ((qPot_differentiableOn α β).mul hd)
      have hF_even : ∀ z, FCoeff α β m (-z) = FCoeff α β m z := by
        intro z
        have hodd : ∀ w, deriv (bCoeff α β m) (-w) = -deriv (bCoeff α β m) w :=
          deriv_even_eq_neg heven
        have hdd_even : deriv (deriv (bCoeff α β m)) (-z) = deriv (deriv (bCoeff α β m)) z :=
          deriv_odd_eq_pos hodd z
        have h0 : deriv (bCoeff α β m) 0 = 0 := by
          have := hodd 0
          simp at this
          exact CharZero.eq_neg_self_iff.mp this
        have hdsl_even : dslope (deriv (bCoeff α β m)) 0 (-z) = dslope (deriv (bCoeff α β m)) 0 z := by
          by_cases hz : z = 0
          · simp [hz]
          · rw [dslope_of_ne _ (neg_ne_zero.mpr hz), dslope_of_ne _ hz,
              slope_def_field, slope_def_field, hodd z, h0]
            field_simp [hz]
            ring
        simp only [FCoeff, hdd_even, hdsl_even, qPot_even, heven]
      have hF_real : ∀ t : ℝ, (FCoeff α β m (t : ℂ)).im = 0 := by
        intro t
        have hr1 : ∀ x : ℝ, (deriv (bCoeff α β m) (x : ℂ)).im = 0 :=
          deriv_im_zero_of_real hd hreal
        have hr2 : (deriv (deriv (bCoeff α β m)) (t : ℂ)).im = 0 :=
          deriv_im_zero_of_real hd1 hr1 t
        have hr_dsl : (dslope (deriv (bCoeff α β m)) 0 (t : ℂ)).im = 0 := by
          by_cases ht : t = 0
          · subst ht
            simpa [dslope_same] using hr2
          · have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
            have h0 : deriv (bCoeff α β m) 0 = 0 := by
              have := deriv_even_eq_neg heven 0
              simp at this
              exact CharZero.eq_neg_self_iff.mp this
            rw [dslope_of_ne _ htc, slope_def_field, h0, sub_zero, sub_zero]
            have hre_eq : deriv (bCoeff α β m) (t : ℂ) = ((deriv (bCoeff α β m) (t : ℂ)).re : ℂ) := by
              apply Complex.ext <;> simp [hr1 t]
            rw [hre_eq]
            have : ((deriv (bCoeff α β m) (t : ℂ)).re : ℂ) / (t : ℂ) =
                (((deriv (bCoeff α β m) (t : ℂ)).re / t : ℝ) : ℂ) := by push_cast; rfl
            rw [this, Complex.ofReal_im]
        have hq : (qPot α β (t : ℂ) * bCoeff α β m (t : ℂ)).im = 0 := by
          simp [Complex.mul_im, qPot_real, hreal]
        have hcm : ((1 - 2 * (α : ℂ)) * dslope (deriv (bCoeff α β m)) 0 (t : ℂ)).im = 0 := by
          have : (1 - 2 * (α : ℂ)) = ((1 - 2 * α : ℝ) : ℂ) := by push_cast; rfl
          rw [this]
          simp [Complex.mul_im, hr_dsl]
        simp [FCoeff, Complex.add_im, Complex.sub_im, hr2, hcm, hq]
      refine ⟨?_, ?_, ?_⟩
      · intro z₀ hz₀
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_holStrip z₀ hz₀
        have hr2_pos : 0 < r / 2 := half_pos hr_pos
        have hcb_sub : Metric.closedBall z₀ (r / 2) ⊆ holStrip :=
          (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
        have hF'_diff : DifferentiableOn ℂ (deriv (FCoeff α β m)) holStrip :=
          hF_diff.deriv isOpen_holStrip
        have hF'_cont : ContinuousOn (fun p : ℝ × ℂ =>
            ((p.1 : ℝ) ^ (m + 1) : ℂ) * deriv (FCoeff α β m) ((p.1 : ℂ) * p.2))
            (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z₀ (r / 2)) := by
          have h1 : ContinuousOn (fun p : ℝ × ℂ => ((p.1 : ℝ) ^ (m + 1) : ℂ))
              (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z₀ (r / 2)) := by
            have hc : Continuous (fun p : ℝ × ℂ => ((p.1 : ℂ) ^ (m + 1))) :=
              (Complex.continuous_ofReal.comp continuous_fst).pow (m + 1)
            simpa only [Complex.ofReal_pow] using hc.continuousOn
          have h2 : ContinuousOn (fun p : ℝ × ℂ => deriv (FCoeff α β m) ((p.1 : ℂ) * p.2))
              (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z₀ (r / 2)) :=
            hF'_diff.continuousOn.comp
              (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd).continuousOn)
              (fun p hp => mem_holStrip_smul_Icc hp.1.1 hp.1.2 (hcb_sub hp.2))
          exact h1.mul h2
        obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_closedBall z₀ (r / 2))).exists_bound_of_continuousOn hF'_cont
        let G : ℂ → ℝ → ℂ := fun z u => ((u : ℝ) ^ m : ℂ) * FCoeff α β m ((u : ℂ) * z)
        let G' : ℂ → ℝ → ℂ := fun z u => ((u : ℝ) ^ (m + 1) : ℂ) * deriv (FCoeff α β m) ((u : ℂ) * z)
        have hderiv : HasDerivAt (fun z => ∫ u in (0 : ℝ)..(1 : ℝ), G z u)
            (∫ u in (0 : ℝ)..(1 : ℝ), G' z₀ u) z₀ := by
          refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
            (bound := fun _ => B)
            (Metric.ball_mem_nhds z₀ hr2_pos) ?_ ?_ ?_ ?_ (intervalIntegrable_const (c := B)) ?_).2
          · filter_upwards [Metric.ball_mem_nhds z₀ hr2_pos] with z hz
            have hcont : ContinuousOn (G z) (Set.Icc 0 1) := by
              have h1 : ContinuousOn (fun u : ℝ => ((u : ℝ) ^ m : ℂ)) (Set.Icc 0 1) := by fun_prop
              have h2 : ContinuousOn (fun u : ℝ => FCoeff α β m ((u : ℂ) * z)) (Set.Icc 0 1) :=
                hF_diff.continuousOn.comp
                  ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
                  (fun u hu => mem_holStrip_smul_Icc hu.1 hu.2 (hcb_sub (Metric.ball_subset_closedBall hz)))
              exact h1.mul h2
            rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
            exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
          · have hcont : ContinuousOn (G z₀) (Set.Icc 0 1) := by
              have h1 : ContinuousOn (fun u : ℝ => ((u : ℝ) ^ m : ℂ)) (Set.Icc 0 1) := by fun_prop
              have h2 : ContinuousOn (fun u : ℝ => FCoeff α β m ((u : ℂ) * z₀)) (Set.Icc 0 1) :=
                hF_diff.continuousOn.comp
                  ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
                  (fun u hu => mem_holStrip_smul_Icc hu.1 hu.2 hz₀)
              exact h1.mul h2
            exact hcont.intervalIntegrable_of_Icc (by norm_num)
          · have hcont : ContinuousOn (G' z₀) (Set.Icc 0 1) := by
              have h1 : ContinuousOn (fun u : ℝ => ((u : ℝ) ^ (m + 1) : ℂ)) (Set.Icc 0 1) := by fun_prop
              have h2 : ContinuousOn (fun u : ℝ => deriv (FCoeff α β m) ((u : ℂ) * z₀)) (Set.Icc 0 1) :=
                hF'_diff.continuousOn.comp
                  ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
                  (fun u hu => mem_holStrip_smul_Icc hu.1 hu.2 hz₀)
              exact h1.mul h2
            rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
            exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
          · refine ae_of_all _ fun u hu z hz => ?_
            rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
            exact hB ⟨u, z⟩ ⟨Set.Ioc_subset_Icc_self hu, Metric.ball_subset_closedBall hz⟩
          · refine ae_of_all _ fun u hu z hz => ?_
            rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
            have huz : (u : ℂ) * z ∈ holStrip :=
              mem_holStrip_smul_Icc (le_of_lt hu.1) hu.2 (hcb_sub (Metric.ball_subset_closedBall hz))
            have h1 : HasDerivAt (FCoeff α β m) (deriv (FCoeff α β m) ((u : ℂ) * z)) ((u : ℂ) * z) :=
              (hF_diff.differentiableAt (isOpen_holStrip.mem_nhds huz)).hasDerivAt
            have h2 : HasDerivAt (fun w : ℂ => (u : ℂ) * w) (u : ℂ) z := by
              simpa using (hasDerivAt_id z).const_mul (u : ℂ)
            have h3 := (h1.comp z h2).const_mul ((u : ℝ) ^ m : ℂ)
            have hval : ((u : ℝ) ^ m : ℂ) * (deriv (FCoeff α β m) ((u : ℂ) * z) * (u : ℂ)) = G' z u := by
              dsimp only [G']
              rw [pow_succ]
              ring
            rw [hval] at h3
            exact h3
        have hfull : HasDerivAt (bCoeff α β (m + 1)) (-(1 / 2 : ℂ) * ∫ u in (0 : ℝ)..(1 : ℝ), G' z₀ u) z₀ := by
          have heq : bCoeff α β (m + 1) = fun z => -(1 / 2 : ℂ) * ∫ u in (0 : ℝ)..(1 : ℝ), G z u := by
            ext z; exact bCoeff_succ_eq α β m z
          rw [heq]
          exact hderiv.const_mul (-(1 / 2 : ℂ))
        exact hfull.differentiableAt.differentiableWithinAt
      · intro z
        simp only [bCoeff_succ_eq]
        congr 1
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [mul_neg, hF_even]
      · intro t
        simp only [bCoeff_succ_eq]
        have h_eq : ∀ u : ℝ,
            ((u : ℝ) ^ m : ℂ) * FCoeff α β m ((u : ℂ) * (t : ℂ)) =
            (((u ^ m * (FCoeff α β m ((u * t : ℝ) : ℂ)).re : ℝ)) : ℂ) := by
          intro u
          have hut : (u : ℂ) * (t : ℂ) = ((u * t : ℝ) : ℂ) := by push_cast; rfl
          rw [hut]
          have hre_F : FCoeff α β m ((u * t : ℝ) : ℂ) = ((FCoeff α β m ((u * t : ℝ) : ℂ)).re : ℂ) := by
            apply Complex.ext
            · simp
            · simp only [Complex.ofReal_im]
              exact hF_real (u * t)
          rw [hre_F]
          push_cast
          rfl
        rw [intervalIntegral.integral_congr (fun u _ => h_eq u),
          intervalIntegral.integral_ofReal]
        have : -(1 / 2 : ℂ) * ((∫ u in (0 : ℝ)..(1 : ℝ), u ^ m * (FCoeff α β m ((u * t : ℝ) : ℂ)).re : ℝ) : ℂ) =
            ((-(1 / 2 : ℝ) * ∫ u in (0 : ℝ)..(1 : ℝ), u ^ m * (FCoeff α β m ((u * t : ℝ) : ℂ)).re : ℝ) : ℂ) := by
          push_cast; rfl
        rw [this, Complex.ofReal_im]

lemma aCoeff_differentiableOn (α β : ℝ) (m : ℕ) :
    DifferentiableOn ℂ (aCoeff α β m) holStrip :=
  (differentiableOn_id.pow m).mul (bCoeff_props α β m).1

lemma aCoeff_real (α β : ℝ) (m : ℕ) (t : ℝ) :
    (aCoeff α β m (t : ℂ)).im = 0 := by
  unfold aCoeff
  have hb : bCoeff α β m (t : ℂ) = ((bCoeff α β m (t : ℂ)).re : ℂ) := by
    apply Complex.ext <;> simp [(bCoeff_props α β m).2.2 t]
  rw [hb]
  have : (t : ℂ) ^ m * ((bCoeff α β m (t : ℂ)).re : ℂ) =
      ((t ^ m * (bCoeff α β m (t : ℂ)).re : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_im]

/-- Real restrictions of `qPot`, `bCoeff`, `FCoeff`, `aCoeff`. -/
noncomputable def qReal (α β t : ℝ) : ℝ := (qPot α β (t : ℂ)).re
noncomputable def bReal (α β : ℝ) (m : ℕ) (t : ℝ) : ℝ := (bCoeff α β m (t : ℂ)).re
noncomputable def FReal (α β : ℝ) (m : ℕ) (t : ℝ) : ℝ := (FCoeff α β m (t : ℂ)).re
noncomputable def aReal (α β : ℝ) (m : ℕ) (t : ℝ) : ℝ := (aCoeff α β m (t : ℂ)).re

lemma qReal_eq_of_pos (α β : ℝ) {t : ℝ} (ht : 0 < t) :
    qReal α β t =
      (α ^ 2 - 1 / 4) * (1 / Real.sinh t ^ 2 - 1 / t ^ 2) +
        (1 / 4 - β ^ 2) / Real.cosh t ^ 2 := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  unfold qReal qPot sinhKern
  rw [if_neg htc, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  have : (((α ^ 2 - 1 / 4 : ℝ) : ℂ) * (1 / (Real.sinh t : ℂ) ^ 2 - 1 / (t : ℂ) ^ 2) +
      ((1 / 4 - β ^ 2 : ℝ) : ℂ) / (Real.cosh t : ℂ) ^ 2) =
      (((α ^ 2 - 1 / 4) * (1 / Real.sinh t ^ 2 - 1 / t ^ 2) +
        (1 / 4 - β ^ 2) / Real.cosh t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_re]

lemma aReal_eq_mul_bReal (α β : ℝ) (m : ℕ) (t : ℝ) :
    aReal α β m t = t ^ m * bReal α β m t := by
  unfold aReal aCoeff bReal
  have hb : bCoeff α β m (t : ℂ) = ((bCoeff α β m (t : ℂ)).re : ℂ) := by
    apply Complex.ext <;> simp [(bCoeff_props α β m).2.2 t]
  rw [hb]
  have : (t : ℂ) ^ m * ((bCoeff α β m (t : ℂ)).re : ℂ) =
      ((t ^ m * (bCoeff α β m (t : ℂ)).re : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_re, Complex.ofReal_re]

lemma aCoeff_ofReal_eq (α β : ℝ) (m : ℕ) (t : ℝ) :
    aCoeff α β m (t : ℂ) = (aReal α β m t : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [aCoeff_real]

lemma aReal_zero (α β t : ℝ) : aReal α β 0 t = 2 ^ α * Real.Gamma (α + 1) := by
  simp [aReal, aCoeff, bCoeff]

lemma hasDerivAt_re_of_hol {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g holStrip) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (g (x : ℂ)).re) (deriv g (t : ℂ)).re t := by
  have hdt : HasDerivAt g (deriv g (t : ℂ)) (t : ℂ) :=
    (hd.differentiableAt (isOpen_holStrip.mem_nhds (mem_holStrip_ofReal t))).hasDerivAt
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdt.comp_ofReal

lemma continuous_qReal (α β : ℝ) : Continuous (qReal α β) :=
  Complex.continuous_re.comp ((qPot_differentiableOn α β).continuousOn.comp_continuous
    Complex.continuous_ofReal mem_holStrip_ofReal)

lemma FCoeff_differentiableOn (α β : ℝ) (m : ℕ) :
    DifferentiableOn ℂ (FCoeff α β m) holStrip := by
  have hd := (bCoeff_props α β m).1
  have hd1 := hd.deriv isOpen_holStrip
  have hd2 := hd1.deriv isOpen_holStrip
  have hdsl := (Complex.differentiableOn_dslope (isOpen_holStrip.mem_nhds (mem_holStrip_ofReal 0))).mpr hd1
  exact (hd2.add (hdsl.const_mul _)).sub ((qPot_differentiableOn α β).mul hd)

lemma continuous_FReal (α β : ℝ) (m : ℕ) : Continuous (FReal α β m) :=
  Complex.continuous_re.comp ((FCoeff_differentiableOn α β m).continuousOn.comp_continuous
    Complex.continuous_ofReal mem_holStrip_ofReal)

lemma hasDerivAt_bReal (α β : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (bReal α β m) (deriv (bCoeff α β m) (t : ℂ)).re t :=
  hasDerivAt_re_of_hol (bCoeff_props α β m).1 t

lemma hasDerivAt_deriv_bReal (α β : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (deriv (bReal α β m)) (deriv (deriv (bCoeff α β m)) (t : ℂ)).re t := by
  have heq : deriv (bReal α β m) = fun x : ℝ => (deriv (bCoeff α β m) (x : ℂ)).re := by
    ext x; exact (hasDerivAt_bReal α β m x).deriv
  rw [heq]
  exact hasDerivAt_re_of_hol ((bCoeff_props α β m).1.deriv isOpen_holStrip) t

lemma hasDerivAt_aReal (α β : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (aReal α β m) (deriv (aCoeff α β m) (t : ℂ)).re t :=
  hasDerivAt_re_of_hol (aCoeff_differentiableOn α β m) t

lemma hasDerivAt_deriv_aReal (α β : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (deriv (aReal α β m)) (deriv (deriv (aCoeff α β m)) (t : ℂ)).re t := by
  have heq : deriv (aReal α β m) = fun x : ℝ => (deriv (aCoeff α β m) (x : ℂ)).re := by
    ext x; exact (hasDerivAt_aReal α β m x).deriv
  rw [heq]
  exact hasDerivAt_re_of_hol ((aCoeff_differentiableOn α β m).deriv isOpen_holStrip) t

lemma aReal_succ_eq_integral (α β : ℝ) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    aReal α β (m + 1) t = -(1 / 2) * ∫ s in (0 : ℝ)..t, s ^ m * FReal α β m s := by
  rw [aReal_eq_mul_bReal]
  unfold bReal
  rw [bCoeff_succ_eq]
  have hF_real : ∀ x : ℝ, (FCoeff α β m (x : ℂ)).im = 0 := by
    intro x
    have hd := (bCoeff_props α β m).1
    have heven := (bCoeff_props α β m).2.1
    have hreal := (bCoeff_props α β m).2.2
    have hd1 := hd.deriv isOpen_holStrip
    have hr1 : ∀ y : ℝ, (deriv (bCoeff α β m) (y : ℂ)).im = 0 := deriv_im_zero_of_real hd hreal
    have hr2 : (deriv (deriv (bCoeff α β m)) (x : ℂ)).im = 0 := deriv_im_zero_of_real hd1 hr1 x
    have hr_dsl : (dslope (deriv (bCoeff α β m)) 0 (x : ℂ)).im = 0 := by
      by_cases hx : x = 0
      · subst hx; simpa [dslope_same] using hr2
      · have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
        have h0 : deriv (bCoeff α β m) 0 = 0 := by
          have := deriv_even_eq_neg heven 0
          simp at this
          exact CharZero.eq_neg_self_iff.mp this
        rw [dslope_of_ne _ hxc, slope_def_field, h0, sub_zero, sub_zero]
        have hre_eq : deriv (bCoeff α β m) (x : ℂ) = ((deriv (bCoeff α β m) (x : ℂ)).re : ℂ) := by
          apply Complex.ext <;> simp [hr1 x]
        rw [hre_eq]
        have : ((deriv (bCoeff α β m) (x : ℂ)).re : ℂ) / (x : ℂ) =
            (((deriv (bCoeff α β m) (x : ℂ)).re / x : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_im]
    have hq : (qPot α β (x : ℂ) * bCoeff α β m (x : ℂ)).im = 0 := by
      simp [Complex.mul_im, qPot_real, hreal]
    have hcm : ((1 - 2 * (α : ℂ)) * dslope (deriv (bCoeff α β m)) 0 (x : ℂ)).im = 0 := by
      have : (1 - 2 * (α : ℂ)) = ((1 - 2 * α : ℝ) : ℂ) := by push_cast; rfl
      rw [this]
      simp [Complex.mul_im, hr_dsl]
    simp [FCoeff, Complex.add_im, Complex.sub_im, hr2, hcm, hq]
  have h_eq : ∀ u : ℝ,
      ((u : ℝ) ^ m : ℂ) * FCoeff α β m ((u : ℂ) * (t : ℂ)) =
      ((u ^ m * FReal α β m (u * t) : ℝ) : ℂ) := by
    intro u
    have hut : (u : ℂ) * (t : ℂ) = ((u * t : ℝ) : ℂ) := by push_cast; rfl
    rw [hut]
    have hre_F : FCoeff α β m ((u * t : ℝ) : ℂ) = (FReal α β m (u * t) : ℂ) := by
      apply Complex.ext
      · rfl
      · simp only [Complex.ofReal_im]
        exact hF_real (u * t)
    rw [hre_F]; push_cast; rfl
  rw [intervalIntegral.integral_congr (fun u _ => h_eq u), intervalIntegral.integral_ofReal]
  have hre : (-(1 / 2 : ℂ) * ((∫ u in (0 : ℝ)..(1 : ℝ), u ^ m * FReal α β m (u * t) : ℝ) : ℂ)).re =
      -(1 / 2) * ∫ u in (0 : ℝ)..(1 : ℝ), u ^ m * FReal α β m (u * t) := by
    have : -(1 / 2 : ℂ) * ((∫ u in (0 : ℝ)..(1 : ℝ), u ^ m * FReal α β m (u * t) : ℝ) : ℂ) =
        ((-(1 / 2 : ℝ) * ∫ u in (0 : ℝ)..(1 : ℝ), u ^ m * FReal α β m (u * t) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hre]
  have hsub := intervalIntegral.integral_comp_mul_right (fun s => s ^ m * FReal α β m s) (ne_of_gt ht)
    (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [zero_mul, one_mul, smul_eq_mul] at hsub
  have hscale : ∫ u in (0 : ℝ)..(1 : ℝ), (u * t) ^ m * FReal α β m (u * t) =
      t ^ m * ∫ u in (0 : ℝ)..(1 : ℝ), u ^ m * FReal α β m (u * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [mul_pow]; ring
  rw [hscale] at hsub
  have hsub' : t ^ (m + 1) * ∫ u in (0 : ℝ)..(1 : ℝ), u ^ m * FReal α β m (u * t) =
      ∫ s in (0 : ℝ)..t, s ^ m * FReal α β m s := by
    have htne : t ≠ 0 := ne_of_gt ht
    calc t ^ (m + 1) * ∫ u in (0 : ℝ)..(1 : ℝ), u ^ m * FReal α β m (u * t)
        = t * (t ^ m * ∫ u in (0 : ℝ)..(1 : ℝ), u ^ m * FReal α β m (u * t)) := by
            rw [pow_succ]; ring
      _ = t * (t⁻¹ * ∫ s in (0 : ℝ)..t, s ^ m * FReal α β m s) := by rw [hsub]
      _ = ∫ s in (0 : ℝ)..t, s ^ m * FReal α β m s := by field_simp [htne]
  calc t ^ (m + 1) * (-(1 / 2) * ∫ u in (0 : ℝ)..(1 : ℝ), u ^ m * FReal α β m (u * t))
      = -(1 / 2) * (t ^ (m + 1) * ∫ u in (0 : ℝ)..(1 : ℝ), u ^ m * FReal α β m (u * t)) := by ring
    _ = -(1 / 2) * ∫ s in (0 : ℝ)..t, s ^ m * FReal α β m s := by rw [hsub']

lemma hasDerivAt_aReal_succ (α β : ℝ) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (aReal α β (m + 1)) (-(1 / 2) * (t ^ m * FReal α β m t)) t := by
  have hcont : Continuous (fun s : ℝ => s ^ m * FReal α β m s) :=
    (continuous_pow m).mul (continuous_FReal α β m)
  have hint : HasDerivAt (fun x => -(1 / 2) * ∫ s in (0 : ℝ)..x, s ^ m * FReal α β m s)
      (-(1 / 2) * (t ^ m * FReal α β m t)) t := by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
      hcont.continuousAt
    exact h1.const_mul (-(1 / 2))
  refine hint.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with x hx
  exact aReal_succ_eq_integral α β m hx

lemma FReal_eq_of_pos (α β : ℝ) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    FReal α β m t =
      deriv (deriv (bReal α β m)) t + ((1 - 2 * α) / t) * deriv (bReal α β m) t -
        qReal α β t * bReal α β m t := by
  have hd := (bCoeff_props α β m).1
  have heven := (bCoeff_props α β m).2.1
  have hreal := (bCoeff_props α β m).2.2
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have h0 : deriv (bCoeff α β m) 0 = 0 := by
    have := deriv_even_eq_neg heven 0
    simp at this
    exact CharZero.eq_neg_self_iff.mp this
  have hr1 : (deriv (bCoeff α β m) (t : ℂ)).im = 0 := deriv_im_zero_of_real hd hreal t
  have hdd_eq : deriv (deriv (bReal α β m)) t = (deriv (deriv (bCoeff α β m)) (t : ℂ)).re :=
    (hasDerivAt_deriv_bReal α β m t).deriv
  have hd_eq : deriv (bReal α β m) t = (deriv (bCoeff α β m) (t : ℂ)).re :=
    (hasDerivAt_bReal α β m t).deriv
  rw [hdd_eq, hd_eq]
  unfold FReal FCoeff qReal bReal
  rw [dslope_of_ne _ htc, slope_def_field, h0, sub_zero, sub_zero]
  have hre_d : deriv (bCoeff α β m) (t : ℂ) = ((deriv (bCoeff α β m) (t : ℂ)).re : ℂ) := by
    apply Complex.ext <;> simp [hr1]
  have hre_q : qPot α β (t : ℂ) = ((qPot α β (t : ℂ)).re : ℂ) := by
    apply Complex.ext <;> simp [qPot_real]
  have hre_b : bCoeff α β m (t : ℂ) = ((bCoeff α β m (t : ℂ)).re : ℂ) := by
    apply Complex.ext <;> simp [hreal]
  rw [hre_d, hre_q, hre_b]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  congr 1
  · congr 1
    have : (1 - 2 * (α : ℂ)) * (((deriv (bCoeff α β m) (t : ℂ)).re : ℂ) / (t : ℂ)) =
        ((((1 - 2 * α) / t) * (deriv (bCoeff α β m) (t : ℂ)).re : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
  · have : ((qPot α β (t : ℂ)).re : ℂ) * ((bCoeff α β m (t : ℂ)).re : ℂ) =
        (((qPot α β (t : ℂ)).re * (bCoeff α β m (t : ℂ)).re : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.ofReal_re]

lemma transport_operator_eq (α β : ℝ) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (aReal α β m)) t -
      ((2 * α + 2 * (m : ℝ) - 1) / t) * deriv (aReal α β m) t +
      ((m : ℝ) * (2 * α + (m : ℝ)) / t ^ 2) * aReal α β m t -
      qReal α β t * aReal α β m t =
    t ^ m * FReal α β m t := by
  have htne : t ≠ 0 := ne_of_gt ht
  have ha_eq : aReal α β m = fun x => x ^ m * bReal α β m x := by
    ext x; exact aReal_eq_mul_bReal α β m x
  have hda : ∀ x, HasDerivAt (aReal α β m)
      ((m : ℝ) * x ^ (m - 1) * bReal α β m x + x ^ m * deriv (bReal α β m) x) x := by
    intro x
    rw [ha_eq]
    have h1 : HasDerivAt (fun y : ℝ => y ^ m) ((m : ℝ) * x ^ (m - 1)) x := by
      simpa using hasDerivAt_pow m x
    have h2 : HasDerivAt (bReal α β m) (deriv (bReal α β m) x) x := by
      rw [(hasDerivAt_bReal α β m x).deriv]; exact hasDerivAt_bReal α β m x
    exact h1.mul h2
  have hda_eq : deriv (aReal α β m) = fun x =>
      (m : ℝ) * x ^ (m - 1) * bReal α β m x + x ^ m * deriv (bReal α β m) x := by
    ext x; exact (hda x).deriv
  have hdda : HasDerivAt (deriv (aReal α β m))
      ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ (m - 2) * bReal α β m t +
       2 * (m : ℝ) * t ^ (m - 1) * deriv (bReal α β m) t +
       t ^ m * deriv (deriv (bReal α β m)) t) t := by
    rw [hda_eq]
    have hb1 : HasDerivAt (bReal α β m) (deriv (bReal α β m) t) t := by
      rw [(hasDerivAt_bReal α β m t).deriv]; exact hasDerivAt_bReal α β m t
    have hb2 : HasDerivAt (deriv (bReal α β m)) (deriv (deriv (bReal α β m)) t) t := by
      rw [(hasDerivAt_deriv_bReal α β m t).deriv]; exact hasDerivAt_deriv_bReal α β m t
    have hp1 : HasDerivAt (fun y : ℝ => (m : ℝ) * y ^ (m - 1))
        ((m : ℝ) * (((m - 1 : ℕ) : ℝ) * t ^ (m - 1 - 1))) t :=
      (hasDerivAt_pow (m - 1) t).const_mul (m : ℝ)
    have hp2 : HasDerivAt (fun y : ℝ => y ^ m) ((m : ℝ) * t ^ (m - 1)) t :=
      hasDerivAt_pow m t
    have hsum := (hp1.mul hb1).add (hp2.mul hb2)
    have hval : (m : ℝ) * (((m - 1 : ℕ) : ℝ) * t ^ (m - 1 - 1)) * bReal α β m t +
        (m : ℝ) * t ^ (m - 1) * deriv (bReal α β m) t +
        ((m : ℝ) * t ^ (m - 1) * deriv (bReal α β m) t + t ^ m * deriv (deriv (bReal α β m)) t) =
        (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ (m - 2) * bReal α β m t +
        2 * (m : ℝ) * t ^ (m - 1) * deriv (bReal α β m) t +
        t ^ m * deriv (deriv (bReal α β m)) t := by
      have : m - 1 - 1 = m - 2 := by omega
      rw [this]; ring
    rw [hval] at hsum
    exact hsum
  rw [hdda.deriv, hda_eq, aReal_eq_mul_bReal, FReal_eq_of_pos α β m ht]
  cases m with
  | zero =>
      simp; ring
  | succ k =>
      cases k with
      | zero =>
          simp only [Nat.cast_one, pow_one, pow_zero, Nat.sub_self, Nat.cast_zero, zero_mul,
            mul_zero, zero_add, one_mul]
          field_simp [htne]
          ring
      | succ j =>
          have hpow1 : t ^ (j + 1 + 1) = t * t ^ (j + 1) := by rw [pow_succ]; ring
          have hpow2 : t ^ (j + 1) = t * t ^ j := by rw [pow_succ]; ring
          have hsub1 : j + 1 + 1 - 1 = j + 1 := by omega
          have hsub2 : j + 1 + 1 - 2 = j := by omega
          rw [hsub1, hsub2, hpow1, hpow2]
          push_cast
          field_simp [htne]
          ring

/-! ### Section 2: Bessel core series, scaled Bessel function, recurrences, ODE, and energy bound -/

/-- The entire core series `g_ν(u) = ∑_{k=0}^∞ (-1)^k / (k! * Γ(ν + k + 1)) * u^k`. -/
noncomputable def besselCore (ν u : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / ((k ! : ℝ) * Real.Gamma (ν + (k : ℝ) + 1)) * u ^ k

lemma gamma_add_nat_pos {ν : ℝ} (hν : -1 < ν) (k : ℕ) :
    0 < Real.Gamma (ν + (k : ℝ) + 1) :=
  Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])

lemma gamma_add_nat_lower_bound {ν : ℝ} (hν : -1 < ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ Real.Gamma (ν + (k : ℝ) + 1) := by
  refine ⟨Real.Gamma (ν + 1) * min 1 (ν + 1),
    mul_pos (Real.Gamma_pos_of_pos (by linarith)) (lt_min one_pos (by linarith)), ?_⟩
  intro k
  induction k with
  | zero =>
      simp only [Nat.cast_zero, add_zero]
      calc Real.Gamma (ν + 1) * min 1 (ν + 1)
          ≤ Real.Gamma (ν + 1) * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _)
            (le_of_lt (Real.Gamma_pos_of_pos (by linarith)))
        _ = Real.Gamma (ν + 1) := mul_one _
  | succ j ih =>
      cases j with
      | zero =>
          have h1 : Real.Gamma (ν + ((0 + 1 : ℕ) : ℝ) + 1) = (ν + 1) * Real.Gamma (ν + 1) := by
            have heq : ν + ((0 + 1 : ℕ) : ℝ) + 1 = (ν + 1) + 1 := by norm_num
            rw [heq]
            exact Real.Gamma_add_one (by linarith)
          rw [h1]
          calc Real.Gamma (ν + 1) * min 1 (ν + 1)
              ≤ Real.Gamma (ν + 1) * (ν + 1) := mul_le_mul_of_nonneg_left (min_le_right _ _)
                (le_of_lt (Real.Gamma_pos_of_pos (by linarith)))
            _ = (ν + 1) * Real.Gamma (ν + 1) := mul_comm _ _
      | succ m =>
          have hstep : Real.Gamma (ν + ((m + 1 + 1 : ℕ) : ℝ) + 1) =
              (ν + ((m + 1 : ℕ) : ℝ) + 1) * Real.Gamma (ν + ((m + 1 : ℕ) : ℝ) + 1) := by
            have heq : ν + ((m + 1 + 1 : ℕ) : ℝ) + 1 = (ν + ((m + 1 : ℕ) : ℝ) + 1) + 1 := by
              push_cast; ring
            rw [heq]
            exact Real.Gamma_add_one (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
          rw [hstep]
          have hge1 : (1 : ℝ) ≤ ν + ((m + 1 : ℕ) : ℝ) + 1 := by
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
          calc Real.Gamma (ν + 1) * min 1 (ν + 1)
              ≤ Real.Gamma (ν + ((m + 1 : ℕ) : ℝ) + 1) := ih
            _ = 1 * Real.Gamma (ν + ((m + 1 : ℕ) : ℝ) + 1) := (one_mul _).symm
            _ ≤ (ν + ((m + 1 : ℕ) : ℝ) + 1) * Real.Gamma (ν + ((m + 1 : ℕ) : ℝ) + 1) :=
                mul_le_mul_of_nonneg_right hge1 (le_of_lt (gamma_add_nat_pos hν _))

lemma besselCore_summable {ν : ℝ} (hν : -1 < ν) (u : ℝ) :
    Summable (fun k : ℕ => (-1 : ℝ) ^ k / ((k ! : ℝ) * Real.Gamma (ν + (k : ℝ) + 1)) * u ^ k) := by
  obtain ⟨c, hc, hge⟩ := gamma_add_nat_lower_bound hν
  refine Summable.of_norm_bounded (g := fun k : ℕ => c⁻¹ * (|u| ^ k / (k ! : ℝ)))
    ((Real.summable_pow_div_factorial |u|).mul_left c⁻¹) ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_mul,
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)),
    abs_of_pos (gamma_add_nat_pos hν k), abs_pow]
  have h1 : 1 / ((k ! : ℝ) * Real.Gamma (ν + (k : ℝ) + 1)) ≤ 1 / ((k ! : ℝ) * c) := by
    gcongr
    exact hge k
  calc 1 / ((k ! : ℝ) * Real.Gamma (ν + (k : ℝ) + 1)) * |u| ^ k
      ≤ 1 / ((k ! : ℝ) * c) * |u| ^ k := mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg u) k)
    _ = c⁻¹ * (|u| ^ k / (k ! : ℝ)) := by ring

lemma besselCore_zero (ν : ℝ) :
    besselCore ν 0 = (Real.Gamma (ν + 1))⁻¹ := by
  unfold besselCore
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

lemma hasDerivAt_besselCore {ν : ℝ} (hν : -1 < ν) (u : ℝ) :
    HasDerivAt (besselCore ν) (-besselCore (ν + 1) u) u := by
  obtain ⟨c, hc, hge⟩ := gamma_add_nat_lower_bound hν
  let R : ℝ := |u| + 1
  let bound : ℕ → ℝ := fun k =>
    match k with
    | 0 => 0
    | j + 1 => c⁻¹ * (R ^ j / (j ! : ℝ))
  have hbound_sum : Summable bound := by
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_pow_div_factorial R).mul_left c⁻¹
  have hterm_le : ∀ (k : ℕ) (y : ℝ), |y| ≤ R →
      ‖(-1 : ℝ) ^ k / ((k ! : ℝ) * Real.Gamma (ν + (k : ℝ) + 1)) * ((k : ℝ) * y ^ (k - 1))‖ ≤
        bound k := by
    intro k y hyR
    cases k with
    | zero => simp [bound]
    | succ j =>
        dsimp only [bound]
        have hsub : j + 1 - 1 = j := by omega
        rw [hsub, Real.norm_eq_abs]
        have hfac : (((j + 1)! : ℝ)) = ((j + 1 : ℕ) : ℝ) * (j ! : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
        have hsimp : (-1 : ℝ) ^ (j + 1) / (((j + 1)! : ℝ) * Real.Gamma (ν + ((j + 1 : ℕ) : ℝ) + 1)) *
            (((j + 1 : ℕ) : ℝ) * y ^ j) =
            (-1 : ℝ) ^ (j + 1) / ((j ! : ℝ) * Real.Gamma (ν + ((j + 1 : ℕ) : ℝ) + 1)) * y ^ j := by
          rw [hfac]; field_simp [hne]
        rw [hsimp, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_mul,
          abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos j)),
          abs_of_pos (gamma_add_nat_pos hν (j + 1)), abs_pow]
        have h1 : 1 / ((j ! : ℝ) * Real.Gamma (ν + ((j + 1 : ℕ) : ℝ) + 1)) ≤ 1 / ((j ! : ℝ) * c) := by
          gcongr; exact hge (j + 1)
        have h2 : |y| ^ j ≤ R ^ j := pow_le_pow_left₀ (abs_nonneg _) hyR j
        calc 1 / ((j ! : ℝ) * Real.Gamma (ν + ((j + 1 : ℕ) : ℝ) + 1)) * |y| ^ j
            ≤ 1 / ((j ! : ℝ) * c) * R ^ j :=
              mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) j) (by positivity)
          _ = c⁻¹ * (R ^ j / (j ! : ℝ)) := by ring
  have hd : HasDerivAt (besselCore ν)
      (∑' k : ℕ, (-1 : ℝ) ^ k / ((k ! : ℝ) * Real.Gamma (ν + (k : ℝ) + 1)) *
        ((k : ℝ) * u ^ (k - 1))) u := by
    have hb_eq : besselCore ν = fun z =>
        ∑' k : ℕ, (-1 : ℝ) ^ k / ((k ! : ℝ) * Real.Gamma (ν + (k : ℝ) + 1)) * z ^ k := rfl
    rw [hb_eq]
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun k z => (-1 : ℝ) ^ k / ((k ! : ℝ) * Real.Gamma (ν + (k : ℝ) + 1)) * z ^ k)
      (g' := fun k z => (-1 : ℝ) ^ k / ((k ! : ℝ) * Real.Gamma (ν + (k : ℝ) + 1)) * ((k : ℝ) * z ^ (k - 1)))
      hbound_sum Metric.isOpen_ball
      (convex_ball u 1).isPreconnected ?_ ?_ (Metric.mem_ball_self one_pos)
      (besselCore_summable hν u) (Metric.mem_ball_self one_pos)
    · intro k y _
      exact (hasDerivAt_pow k y).const_mul _
    · intro k y hy
      have hyR : |y| ≤ R := by
        rw [Metric.mem_ball, Real.dist_eq] at hy
        have := abs_sub_abs_le_abs_sub y u
        linarith
      exact hterm_le k y hyR
  have hsum_eq :
      ∑' k : ℕ, (-1 : ℝ) ^ k / ((k ! : ℝ) * Real.Gamma (ν + (k : ℝ) + 1)) * ((k : ℝ) * u ^ (k - 1)) =
      -besselCore (ν + 1) u := by
    have hsumm : Summable (fun k : ℕ =>
        (-1 : ℝ) ^ k / ((k ! : ℝ) * Real.Gamma (ν + (k : ℝ) + 1)) * ((k : ℝ) * u ^ (k - 1))) :=
      Summable.of_norm_bounded hbound_sum fun k => hterm_le k u (by dsimp [R]; linarith)
    rw [hsumm.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    rw [besselCore, ← tsum_neg]
    refine tsum_congr fun j => ?_
    have hfac : (((j + 1)! : ℝ)) = ((j + 1 : ℕ) : ℝ) * (j ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hgam : ν + ((j + 1 : ℕ) : ℝ) + 1 = (ν + 1) + (j : ℝ) + 1 := by push_cast; ring
    have hsub : j + 1 - 1 = j := by omega
    rw [hfac, hgam, pow_succ, hsub]
    field_simp [hne]
  rwa [hsum_eq] at hd

lemma continuous_besselCore {ν : ℝ} (hν : -1 < ν) : Continuous (besselCore ν) :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_besselCore hν u).continuousAt

lemma besselCore_recurrence {ν : ℝ} (hν : -1 < ν) (u : ℝ) :
    u * (-besselCore (ν + 2) u) + (ν + 1) * besselCore (ν + 1) u = besselCore ν u := by
  have hν1 : -1 < ν + 1 := by linarith
  have hν2 : -1 < ν + 2 := by linarith
  have hs1 := (besselCore_summable hν1 u).mul_left (ν + 1)
  have hs2 := (besselCore_summable hν2 u).mul_left (-u)
  have hshift :
      -u * besselCore (ν + 2) u =
      ∑' k : ℕ, match k with
        | 0 => (0 : ℝ)
        | j + 1 => -u * ((-1 : ℝ) ^ j / ((j ! : ℝ) * Real.Gamma (ν + 2 + (j : ℝ) + 1)) * u ^ j) := by
    have hsumm_match : Summable (fun k : ℕ => match k with
        | 0 => (0 : ℝ)
        | j + 1 => -u * ((-1 : ℝ) ^ j / ((j ! : ℝ) * Real.Gamma (ν + 2 + (j : ℝ) + 1)) * u ^ j)) := by
      rw [← summable_nat_add_iff 1]
      exact hs2
    rw [hsumm_match.tsum_eq_zero_add, zero_add, besselCore, ← tsum_mul_left]
  have hsumm_match : Summable (fun k : ℕ => match k with
      | 0 => (0 : ℝ)
      | j + 1 => -u * ((-1 : ℝ) ^ j / ((j ! : ℝ) * Real.Gamma (ν + 2 + (j : ℝ) + 1)) * u ^ j)) := by
    rw [← summable_nat_add_iff 1]
    exact hs2
  calc u * (-besselCore (ν + 2) u) + (ν + 1) * besselCore (ν + 1) u
      = -u * besselCore (ν + 2) u + (ν + 1) * besselCore (ν + 1) u := by ring
    _ = (∑' k : ℕ, match k with
          | 0 => (0 : ℝ)
          | j + 1 => -u * ((-1 : ℝ) ^ j / ((j ! : ℝ) * Real.Gamma (ν + 2 + (j : ℝ) + 1)) * u ^ j)) +
        ∑' k : ℕ, (ν + 1) * ((-1 : ℝ) ^ k / ((k ! : ℝ) * Real.Gamma (ν + 1 + (k : ℝ) + 1)) * u ^ k) := by
          rw [hshift, besselCore, ← tsum_mul_left]
    _ = ∑' k : ℕ, ((match k with
          | 0 => (0 : ℝ)
          | j + 1 => -u * ((-1 : ℝ) ^ j / ((j ! : ℝ) * Real.Gamma (ν + 2 + (j : ℝ) + 1)) * u ^ j)) +
        (ν + 1) * ((-1 : ℝ) ^ k / ((k ! : ℝ) * Real.Gamma (ν + 1 + (k : ℝ) + 1)) * u ^ k)) :=
          (hsumm_match.tsum_add hs1).symm
    _ = besselCore ν u := by
        unfold besselCore
        refine tsum_congr fun k => ?_
        cases k with
        | zero =>
            simp only [Nat.cast_zero, add_zero, zero_add, pow_zero, Nat.factorial_zero,
              Nat.cast_one, one_mul, mul_one]
            rw [Real.Gamma_add_one (by linarith : ν + 1 ≠ 0)]
            field_simp [ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < ν + 1)),
              (by linarith : ν + 1 ≠ 0)]
        | succ j =>
            have hfac : (((j + 1)! : ℝ)) = ((j + 1 : ℕ) : ℝ) * (j ! : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul]
            have hgam1 : Real.Gamma (ν + 2 + (j : ℝ) + 1) =
                (ν + ((j + 1 : ℕ) : ℝ) + 1) * Real.Gamma (ν + ((j + 1 : ℕ) : ℝ) + 1) := by
              have heq : ν + 2 + (j : ℝ) + 1 = (ν + ((j + 1 : ℕ) : ℝ) + 1) + 1 := by
                push_cast; ring
              rw [heq]
              exact Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) j])
            have hgam2 : Real.Gamma (ν + 1 + ((j + 1 : ℕ) : ℝ) + 1) =
                (ν + ((j + 1 : ℕ) : ℝ) + 1) * Real.Gamma (ν + ((j + 1 : ℕ) : ℝ) + 1) := by
              have heq : ν + 1 + ((j + 1 : ℕ) : ℝ) + 1 = (ν + ((j + 1 : ℕ) : ℝ) + 1) + 1 := by
                push_cast; ring
              rw [heq]
              exact Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) j])
            have hpos_g : Real.Gamma (ν + ((j + 1 : ℕ) : ℝ) + 1) ≠ 0 :=
              ne_of_gt (gamma_add_nat_pos hν (j + 1))
            have hpos_f : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
            have hpos_j : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
            have hpos_n : ν + ((j + 1 : ℕ) : ℝ) + 1 ≠ 0 := by
              linarith [Nat.cast_nonneg (α := ℝ) j]
            dsimp only
            rw [hgam1, hgam2, hfac, pow_succ, pow_succ]
            push_cast at hpos_n ⊢
            field_simp [hpos_g, hpos_f, hpos_j, hpos_n]
            ring

lemma scriptJ_eq_core (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    scriptJ ν x = (2 : ℝ) ^ (-ν) * x ^ (ν + 1 / 2) * besselCore ν (x ^ 2 / 4) := by
  unfold scriptJ besselJ besselCore
  have h1 : Real.sqrt x * (x / 2) ^ ν = (2 : ℝ) ^ (-ν) * x ^ (ν + 1 / 2) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow (le_of_lt hx) (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_add hx]
    ring
  rw [← mul_assoc, h1]
  congr 1
  refine tsum_congr fun k => ?_
  congr 1
  rw [pow_mul, div_pow]
  norm_num

/-- The normalized Bessel basis function `ψ_ν(λ, t) = J~_ν(λ t) / λ^(ν + 1/2)`. -/
noncomputable def psi (ν lam t : ℝ) : ℝ :=
  scriptJ ν (lam * t) / lam ^ (ν + 1 / 2)

lemma psi_eq_core (ν : ℝ) {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    psi ν lam t = (2 : ℝ) ^ (-ν) * t ^ (ν + 1 / 2) * besselCore ν (lam ^ 2 * t ^ 2 / 4) := by
  unfold psi
  rw [scriptJ_eq_core ν (mul_pos hlam ht), Real.mul_rpow (le_of_lt hlam) (le_of_lt ht)]
  have hne : lam ^ (ν + 1 / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hlam _)
  have hsq : (lam * t) ^ 2 / 4 = lam ^ 2 * t ^ 2 / 4 := by ring
  rw [hsq]
  field_simp [hne]

lemma hasDerivAt_psi_down {ν lam t : ℝ} (hν : -1 < ν) (hlam : 0 < lam) (ht : 0 < t) :
    HasDerivAt (psi ν lam)
      (((ν + 1 / 2) / t) * psi ν lam t - lam ^ 2 * psi (ν + 1) lam t) t := by
  have hEq : psi ν lam =ᶠ[𝓝 t] fun s =>
      (2 : ℝ) ^ (-ν) * s ^ (ν + 1 / 2) * besselCore ν (lam ^ 2 * s ^ 2 / 4) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact psi_eq_core ν hlam hs
  rw [hEq.hasDerivAt_iff]
  have hp : HasDerivAt (fun s : ℝ => (2 : ℝ) ^ (-ν) * s ^ (ν + 1 / 2))
      ((2 : ℝ) ^ (-ν) * ((ν + 1 / 2) * t ^ (ν + 1 / 2 - 1))) t := by
    have h1 := ((hasDerivAt_id t).rpow_const (p := ν + 1 / 2) (Or.inl (ne_of_gt ht))).const_mul ((2 : ℝ) ^ (-ν))
    simpa only [id_eq, one_mul] using h1
  have harg : HasDerivAt (fun s : ℝ => lam ^ 2 * s ^ 2 / 4) (lam ^ 2 * t / 2) t := by
    have h1 := ((hasDerivAt_pow 2 t).const_mul (lam ^ 2)).div_const 4
    have hval : lam ^ 2 * (↑(2 : ℕ) * t ^ (2 - 1)) / 4 = lam ^ 2 * t / 2 := by norm_num; ring
    rw [hval] at h1
    exact h1
  have hg : HasDerivAt (fun s : ℝ => besselCore ν (lam ^ 2 * s ^ 2 / 4))
      (-besselCore (ν + 1) (lam ^ 2 * t ^ 2 / 4) * (lam ^ 2 * t / 2)) t :=
    (hasDerivAt_besselCore hν _).comp t harg
  have hprod := hp.mul hg
  have hval :
      (2 : ℝ) ^ (-ν) * ((ν + 1 / 2) * t ^ (ν + 1 / 2 - 1)) * besselCore ν (lam ^ 2 * t ^ 2 / 4) +
      (2 : ℝ) ^ (-ν) * t ^ (ν + 1 / 2) * (-besselCore (ν + 1) (lam ^ 2 * t ^ 2 / 4) * (lam ^ 2 * t / 2)) =
      ((ν + 1 / 2) / t) * psi ν lam t - lam ^ 2 * psi (ν + 1) lam t := by
    rw [psi_eq_core ν hlam ht, psi_eq_core (ν + 1) hlam ht]
    have ht_rpow1 : t ^ (ν + 1 / 2 - 1) = t ^ (ν + 1 / 2) / t := by
      rw [Real.rpow_sub ht, Real.rpow_one]
    have ht_rpow2 : t ^ (ν + 1 + 1 / 2) = t ^ (ν + 1 / 2) * t := by
      have : ν + 1 + 1 / 2 = (ν + 1 / 2) + 1 := by ring
      rw [this, Real.rpow_add ht, Real.rpow_one]
    have h2_rpow : (2 : ℝ) ^ (-(ν + 1)) = (2 : ℝ) ^ (-ν) / 2 := by
      have : -(ν + 1) = -ν - 1 := by ring
      rw [this, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [ht_rpow1, ht_rpow2, h2_rpow]
    field_simp [ne_of_gt ht]
    ring
  rw [hval] at hprod
  exact hprod

lemma hasDerivAt_psi_up {ν lam t : ℝ} (hν : -1 < ν) (hlam : 0 < lam) (ht : 0 < t) :
    HasDerivAt (psi (ν + 1) lam)
      (-((ν + 1 / 2) / t) * psi (ν + 1) lam t + psi ν lam t) t := by
  have hν1 : -1 < ν + 1 := by linarith
  have hdown := hasDerivAt_psi_down hν1 hlam ht
  have hval : ((ν + 1 + 1 / 2) / t) * psi (ν + 1) lam t - lam ^ 2 * psi (ν + 1 + 1) lam t =
      -((ν + 1 / 2) / t) * psi (ν + 1) lam t + psi ν lam t := by
    rw [psi_eq_core ν hlam ht, psi_eq_core (ν + 1) hlam ht, psi_eq_core (ν + 1 + 1) hlam ht]
    have hrec := besselCore_recurrence hν (lam ^ 2 * t ^ 2 / 4)
    have h21 : (2 : ℝ) ^ (-(ν + 1)) = (2 : ℝ) ^ (-ν) / 2 := by
      have : -(ν + 1) = -ν - 1 := by ring
      rw [this, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    have h22 : (2 : ℝ) ^ (-(ν + 1 + 1)) = (2 : ℝ) ^ (-ν) / 4 := by
      have : -(ν + 1 + 1) = -ν - 2 := by ring
      rw [this, Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have ht1 : t ^ (ν + 1 + 1 / 2) = t ^ (ν + 1 / 2) * t := by
      have : ν + 1 + 1 / 2 = (ν + 1 / 2) + 1 := by ring
      rw [this, Real.rpow_add ht, Real.rpow_one]
    have ht2 : t ^ (ν + 1 + 1 + 1 / 2) = t ^ (ν + 1 / 2) * t ^ 2 := by
      have : ν + 1 + 1 + 1 / 2 = (ν + 1 / 2) + 2 := by ring
      rw [this, Real.rpow_add ht]
      norm_cast
    have hν2eq : ν + 1 + 1 = ν + 2 := by ring
    rw [h21, h22, ht1, ht2, hν2eq]
    have htne : t ≠ 0 := ne_of_gt ht
    rw [← hrec]
    field_simp [htne]
    ring
  rw [hval] at hdown
  exact hdown

lemma hasDerivAt_deriv_psi {ν lam t : ℝ} (hν : -1 < ν) (hlam : 0 < lam) (ht : 0 < t) :
    HasDerivAt (deriv (psi ν lam))
      (-(lam ^ 2 - (ν ^ 2 - 1 / 4) / t ^ 2) * psi ν lam t) t := by
  have hEq : deriv (psi ν lam) =ᶠ[𝓝 t] fun s =>
      ((ν + 1 / 2) / s) * psi ν lam s - lam ^ 2 * psi (ν + 1) lam s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hasDerivAt_psi_down hν hlam hs).deriv
  rw [hEq.hasDerivAt_iff]
  have htne : t ≠ 0 := ne_of_gt ht
  have h1 : HasDerivAt (fun s : ℝ => (ν + 1 / 2) / s) (-(ν + 1 / 2) / t ^ 2) t := by
    have h := (hasDerivAt_const t (ν + 1 / 2)).fun_div (hasDerivAt_id t) htne
    simp only [id_eq] at h
    have hval : (0 * t - (ν + 1 / 2) * 1) / t ^ 2 = -(ν + 1 / 2) / t ^ 2 := by ring
    rw [hval] at h
    exact h
  have h2 := hasDerivAt_psi_down hν hlam ht
  have h3 := (hasDerivAt_psi_up hν hlam ht).const_mul (lam ^ 2)
  have hall := (h1.fun_mul h2).fun_sub h3
  have hval :
      -(ν + 1 / 2) / t ^ 2 * psi ν lam t +
        (ν + 1 / 2) / t * ((ν + 1 / 2) / t * psi ν lam t - lam ^ 2 * psi (ν + 1) lam t) -
        lam ^ 2 * (-((ν + 1 / 2) / t) * psi (ν + 1) lam t + psi ν lam t) =
      -(lam ^ 2 - (ν ^ 2 - 1 / 4) / t ^ 2) * psi ν lam t := by
    field_simp [htne]
    ring
  rw [hval] at hall
  exact hall

lemma scriptJ_eq_psi_one (ν x : ℝ) : scriptJ ν x = psi ν 1 x := by
  simp [psi]

lemma hasDerivAt_scriptJ {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) :
    HasDerivAt (scriptJ ν)
      (((ν + 1 / 2) / x) * scriptJ ν x - scriptJ (ν + 1) x) x := by
  have h := hasDerivAt_psi_down hν one_pos hx
  have heq : scriptJ ν = psi ν 1 := funext (scriptJ_eq_psi_one ν)
  rw [heq]
  simpa [scriptJ_eq_psi_one] using h

lemma hasDerivAt_deriv_scriptJ {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) :
    HasDerivAt (deriv (scriptJ ν))
      (-(1 - (ν ^ 2 - 1 / 4) / x ^ 2) * scriptJ ν x) x := by
  have h := hasDerivAt_deriv_psi hν one_pos hx
  have heq : scriptJ ν = psi ν 1 := funext (scriptJ_eq_psi_one ν)
  rw [heq]
  simpa [scriptJ_eq_psi_one] using h

/-- Elementary ODE energy bound: any `C^2` solution of `y'' + (1 - (ν^2 - 1/4) / x^2) y = 0` on
`(0, ∞)` is uniformly bounded on `[δ, ∞)` for every `δ > 0`. -/
lemma bessel_energy_bound (ν : ℝ) {y : ℝ → ℝ}
    (hy1 : ∀ x, 0 < x → HasDerivAt y (deriv y x) x)
    (hy2 : ∀ x, 0 < x → HasDerivAt (deriv y) (-(1 - (ν ^ 2 - 1 / 4) / x ^ 2) * y x) x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, δ ≤ x → |y x| ≤ C := by
  let c : ℝ := |ν ^ 2 - 1 / 4|
  let x₀ : ℝ := max δ (Real.sqrt (2 * c) + 1)
  have hx₀_ge_δ : δ ≤ x₀ := le_max_left _ _
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le hδ hx₀_ge_δ
  have hx₀_sq : 2 * c < x₀ ^ 2 := by
    have h1 : Real.sqrt (2 * c) + 1 ≤ x₀ := le_max_right _ _
    have h2 : Real.sqrt (2 * c) < x₀ := by linarith
    have h3 : 0 ≤ Real.sqrt (2 * c) := Real.sqrt_nonneg _
    calc 2 * c = (Real.sqrt (2 * c)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ < x₀ ^ 2 := by nlinarith
  have hcoeff_ge : ∀ x, x₀ ≤ x → (1 / 2 : ℝ) ≤ 1 - (ν ^ 2 - 1 / 4) / x ^ 2 := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hx₀_pos hx
    have hxsq : 2 * c < x ^ 2 := lt_of_lt_of_le hx₀_sq (by nlinarith)
    have hdiv : (ν ^ 2 - 1 / 4) / x ^ 2 ≤ 1 / 2 := by
      have hle : ν ^ 2 - 1 / 4 ≤ c := le_abs_self _
      rw [div_le_iff₀ (sq_pos_of_pos hxpos)]
      linarith
    linarith
  let E : ℝ → ℝ := fun x => (deriv y x) ^ 2 + (1 - (ν ^ 2 - 1 / 4) / x ^ 2) * (y x) ^ 2
  let F : ℝ → ℝ := fun x => E x * Real.exp (2 * c / x ^ 2)
  have hF_deriv : ∀ x, x₀ ≤ x → HasDerivAt F
      (((2 * (ν ^ 2 - 1 / 4) / x ^ 3) * (y x) ^ 2 - (4 * c / x ^ 3) * E x) *
        Real.exp (2 * c / x ^ 2)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hx₀_pos hx
    have hxne : x ≠ 0 := ne_of_gt hxpos
    have hE : HasDerivAt E ((2 * (ν ^ 2 - 1 / 4) / x ^ 3) * (y x) ^ 2) x := by
      have h1 : HasDerivAt (fun t => (deriv y t) ^ 2)
          (2 * deriv y x * (-(1 - (ν ^ 2 - 1 / 4) / x ^ 2) * y x)) x := by
        have h := (hy2 x hxpos).fun_pow 2
        have hv : ((2 : ℕ) : ℝ) * deriv y x ^ (2 - 1) * (-(1 - (ν ^ 2 - 1 / 4) / x ^ 2) * y x) =
            2 * deriv y x * (-(1 - (ν ^ 2 - 1 / 4) / x ^ 2) * y x) := by norm_num
        rw [hv] at h; exact h
      have h2 : HasDerivAt (fun t => 1 - (ν ^ 2 - 1 / 4) / t ^ 2)
          (2 * (ν ^ 2 - 1 / 4) / x ^ 3) x := by
        have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
          have h := hasDerivAt_pow 2 x
          have hv : ((2 : ℕ) : ℝ) * x ^ (2 - 1) = 2 * x := by norm_num
          rw [hv] at h; exact h
        have hd := (hasDerivAt_const x (ν ^ 2 - 1 / 4)).fun_div hp (pow_ne_zero 2 hxne)
        have hs := (hasDerivAt_const x (1 : ℝ)).fun_sub hd
        have hv : 0 - (0 * x ^ 2 - (ν ^ 2 - 1 / 4) * (2 * x)) / (x ^ 2) ^ 2 =
            2 * (ν ^ 2 - 1 / 4) / x ^ 3 := by
          field_simp [hxne]; ring
        rw [hv] at hs; exact hs
      have h3 : HasDerivAt (fun t => (y t) ^ 2) (2 * y x * deriv y x) x := by
        have h := (hy1 x hxpos).fun_pow 2
        have hv : ((2 : ℕ) : ℝ) * y x ^ (2 - 1) * deriv y x = 2 * y x * deriv y x := by norm_num
        rw [hv] at h; exact h
      have hsum := h1.fun_add (h2.fun_mul h3)
      have hv :
          2 * deriv y x * (-(1 - (ν ^ 2 - 1 / 4) / x ^ 2) * y x) +
            (2 * (ν ^ 2 - 1 / 4) / x ^ 3 * y x ^ 2 +
              (1 - (ν ^ 2 - 1 / 4) / x ^ 2) * (2 * y x * deriv y x)) =
          2 * (ν ^ 2 - 1 / 4) / x ^ 3 * y x ^ 2 := by ring
      rw [hv] at hsum; exact hsum
    have hexp_arg : HasDerivAt (fun t => 2 * c / t ^ 2) (-(4 * c / x ^ 3)) x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        have h := hasDerivAt_pow 2 x
        have hv : ((2 : ℕ) : ℝ) * x ^ (2 - 1) = 2 * x := by norm_num
        rw [hv] at h; exact h
      have hd := (hasDerivAt_const x (2 * c)).fun_div hp (pow_ne_zero 2 hxne)
      have hv : (0 * x ^ 2 - 2 * c * (2 * x)) / (x ^ 2) ^ 2 = -(4 * c / x ^ 3) := by
        field_simp [hxne]; ring
      rw [hv] at hd; exact hd
    have hexp : HasDerivAt (fun t => Real.exp (2 * c / t ^ 2))
        (Real.exp (2 * c / x ^ 2) * (-(4 * c / x ^ 3))) x :=
      hexp_arg.exp
    have hprod := hE.fun_mul hexp
    have hv :
        2 * (ν ^ 2 - 1 / 4) / x ^ 3 * y x ^ 2 * Real.exp (2 * c / x ^ 2) +
          E x * (Real.exp (2 * c / x ^ 2) * -(4 * c / x ^ 3)) =
        (2 * (ν ^ 2 - 1 / 4) / x ^ 3 * y x ^ 2 - 4 * c / x ^ 3 * E x) *
          Real.exp (2 * c / x ^ 2) := by ring
    rw [hv] at hprod; exact hprod
  have hF_anti : AntitoneOn F (Set.Ici x₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici x₀) ?_ ?_ ?_
    · exact fun x hx => (hF_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hF_deriv x (le_of_lt (by simpa [interior_Ici] using hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxge : x₀ ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      have hxpos : 0 < x := lt_of_lt_of_le hx₀_pos hxge
      rw [(hF_deriv x hxge).deriv]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (le_of_lt (Real.exp_pos _))
      have hy_le : (y x) ^ 2 ≤ 2 * E x := by
        have hc1 := hcoeff_ge x hxge
        have hsq : 0 ≤ (deriv y x) ^ 2 := sq_nonneg _
        have hysq : 0 ≤ (y x) ^ 2 := sq_nonneg _
        dsimp only [E]
        nlinarith
      have hnu_le : ν ^ 2 - 1 / 4 ≤ c := le_abs_self _
      have h1 : (2 * (ν ^ 2 - 1 / 4) / x ^ 3) * (y x) ^ 2 ≤ (2 * c / x ^ 3) * (y x) ^ 2 := by
        gcongr
      have h2 : (2 * c / x ^ 3) * (y x) ^ 2 ≤ (2 * c / x ^ 3) * (2 * E x) :=
        mul_le_mul_of_nonneg_left hy_le (by positivity)
      have h3 : (2 * c / x ^ 3) * (2 * E x) = (4 * c / x ^ 3) * E x := by ring
      linarith
  have hcont_y : ContinuousOn y (Set.Icc δ x₀) := fun x hx =>
    (hy1 x (lt_of_lt_of_le hδ hx.1)).continuousAt.continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_y
  let M₂ : ℝ := Real.sqrt (2 * max 0 (F x₀))
  refine ⟨max (max M₁ M₂) 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun x hx => ?_⟩
  by_cases hxx₀ : x ≤ x₀
  · calc |y x| = ‖y x‖ := (Real.norm_eq_abs _).symm
      _ ≤ M₁ := hM₁ x ⟨hx, hxx₀⟩
      _ ≤ max M₁ M₂ := le_max_left _ _
      _ ≤ max (max M₁ M₂) 1 := le_max_left _ _
  · push Not at hxx₀
    have hFx : F x ≤ F x₀ := hF_anti Set.self_mem_Ici (le_of_lt hxx₀) (le_of_lt hxx₀)
    have hexp_ge : (1 : ℝ) ≤ Real.exp (2 * c / x ^ 2) :=
      Real.one_le_exp (by positivity)
    have hEx_nonneg : 0 ≤ E x := by
      have hc1 := hcoeff_ge x (le_of_lt hxx₀)
      dsimp only [E]
      nlinarith [sq_nonneg (deriv y x), sq_nonneg (y x)]
    have hEx_le : E x ≤ F x₀ := by
      calc E x = E x * 1 := (mul_one _).symm
        _ ≤ E x * Real.exp (2 * c / x ^ 2) := mul_le_mul_of_nonneg_left hexp_ge hEx_nonneg
        _ = F x := rfl
        _ ≤ F x₀ := hFx
    have hysq : (y x) ^ 2 ≤ 2 * max 0 (F x₀) := by
      have hc1 := hcoeff_ge x (le_of_lt hxx₀)
      have hsq : 0 ≤ (deriv y x) ^ 2 := sq_nonneg _
      have hmax : F x₀ ≤ max 0 (F x₀) := le_max_right _ _
      dsimp only [E] at hEx_le
      nlinarith [sq_nonneg (y x)]
    have habs : |y x| ≤ M₂ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hysq
    calc |y x| ≤ M₂ := habs
      _ ≤ max M₁ M₂ := le_max_right _ _
      _ ≤ max (max M₁ M₂) 1 := le_max_left _ _

lemma scriptJ_bound {ν : ℝ} (hν : -1 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
      |scriptJ ν x| ≤ C * (x / (1 + x)) ^ (ν + 1 / 2) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := bessel_energy_bound ν
    (fun x hx => by
      have h := hasDerivAt_scriptJ hν hx
      rwa [← h.deriv] at h)
    (fun x hx => hasDerivAt_deriv_scriptJ hν hx) one_pos
  have hcont_g : ContinuousOn (fun x : ℝ => besselCore ν (x ^ 2 / 4)) (Set.Icc 0 1) :=
    ((continuous_besselCore hν).comp ((continuous_pow 2).div_const 4)).continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_g
  let C : ℝ := max (C₁ * (2 : ℝ) ^ |ν + 1 / 2|) ((2 : ℝ) ^ (-ν) * max C₂ 0 * (2 : ℝ) ^ |ν + 1 / 2|) + 1
  refine ⟨C, by positivity, fun x hx => ?_⟩
  have h1x_pos : 0 < 1 + x := by linarith
  by_cases hx1 : x ≤ 1
  · rw [scriptJ_eq_core ν hx, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
      abs_of_pos (Real.rpow_pos_of_pos hx _)]
    have hg : |besselCore ν (x ^ 2 / 4)| ≤ max C₂ 0 :=
      le_trans (by simpa [Real.norm_eq_abs] using hC₂ x ⟨le_of_lt hx, hx1⟩) (le_max_left _ _)
    have hpow : x ^ (ν + 1 / 2) ≤ (2 : ℝ) ^ |ν + 1 / 2| * (x / (1 + x)) ^ (ν + 1 / 2) := by
      rw [Real.div_rpow (le_of_lt hx) (le_of_lt h1x_pos)]
      have hle2 : (1 + x) ^ (ν + 1 / 2) ≤ (2 : ℝ) ^ |ν + 1 / 2| := by
        have h1le : (1 : ℝ) ≤ 1 + x := by linarith
        have hle2' : 1 + x ≤ 2 := by linarith
        calc (1 + x) ^ (ν + 1 / 2)
            ≤ (1 + x) ^ |ν + 1 / 2| := Real.rpow_le_rpow_of_exponent_le h1le (le_abs_self _)
          _ ≤ (2 : ℝ) ^ |ν + 1 / 2| := Real.rpow_le_rpow (by positivity) hle2' (abs_nonneg _)
      have hpos : 0 < (1 + x) ^ (ν + 1 / 2) := Real.rpow_pos_of_pos h1x_pos _
      rw [mul_div_assoc', le_div_iff₀ hpos]
      nlinarith [Real.rpow_pos_of_pos hx (ν + 1 / 2)]
    calc (2 : ℝ) ^ (-ν) * x ^ (ν + 1 / 2) * |besselCore ν (x ^ 2 / 4)|
        ≤ (2 : ℝ) ^ (-ν) * x ^ (ν + 1 / 2) * max C₂ 0 := by gcongr
      _ = (2 : ℝ) ^ (-ν) * max C₂ 0 * x ^ (ν + 1 / 2) := by ring
      _ ≤ (2 : ℝ) ^ (-ν) * max C₂ 0 * ((2 : ℝ) ^ |ν + 1 / 2| * (x / (1 + x)) ^ (ν + 1 / 2)) := by
          gcongr
      _ = ((2 : ℝ) ^ (-ν) * max C₂ 0 * (2 : ℝ) ^ |ν + 1 / 2|) * (x / (1 + x)) ^ (ν + 1 / 2) := by ring
      _ ≤ C * (x / (1 + x)) ^ (ν + 1 / 2) := by
          gcongr
          calc (2 : ℝ) ^ (-ν) * max C₂ 0 * (2 : ℝ) ^ |ν + 1 / 2|
              ≤ max (C₁ * (2 : ℝ) ^ |ν + 1 / 2|) ((2 : ℝ) ^ (-ν) * max C₂ 0 * (2 : ℝ) ^ |ν + 1 / 2|) :=
                le_max_right _ _
            _ ≤ C := by dsimp [C]; linarith
  · push Not at hx1
    have hlarge : |scriptJ ν x| ≤ C₁ := hC₁ x (le_of_lt hx1)
    have hfrac_ge : (1 / 2 : ℝ) ≤ x / (1 + x) := by
      rw [div_le_div_iff₀ (by norm_num) h1x_pos]
      linarith
    have hfrac_le : x / (1 + x) ≤ 1 := by
      rw [div_le_one h1x_pos]; linarith
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ |ν + 1 / 2| * (x / (1 + x)) ^ (ν + 1 / 2) := by
      by_cases hsign : 0 ≤ ν + 1 / 2
      · rw [abs_of_nonneg hsign]
        calc (1 : ℝ) = (2 : ℝ) ^ (ν + 1 / 2) * (1 / 2 : ℝ) ^ (ν + 1 / 2) := by
              rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
          _ ≤ (2 : ℝ) ^ (ν + 1 / 2) * (x / (1 + x)) ^ (ν + 1 / 2) := by
              gcongr
      · push Not at hsign
        have hge1 : (1 : ℝ) ≤ (x / (1 + x)) ^ (ν + 1 / 2) := by
          calc (1 : ℝ) = (1 : ℝ) ^ (ν + 1 / 2) := (Real.one_rpow _).symm
            _ ≤ (x / (1 + x)) ^ (ν + 1 / 2) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hfrac_le (le_of_lt hsign)
        have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ |ν + 1 / 2| :=
          Real.one_le_rpow (by norm_num) (abs_nonneg _)
        nlinarith
    calc |scriptJ ν x| ≤ C₁ * 1 := by linarith
      _ ≤ C₁ * ((2 : ℝ) ^ |ν + 1 / 2| * (x / (1 + x)) ^ (ν + 1 / 2)) :=
          mul_le_mul_of_nonneg_left hpow (le_of_lt hC₁_pos)
      _ = (C₁ * (2 : ℝ) ^ |ν + 1 / 2|) * (x / (1 + x)) ^ (ν + 1 / 2) := by ring
      _ ≤ C * (x / (1 + x)) ^ (ν + 1 / 2) := by
          gcongr
          calc C₁ * (2 : ℝ) ^ |ν + 1 / 2|
              ≤ max (C₁ * (2 : ℝ) ^ |ν + 1 / 2|) ((2 : ℝ) ^ (-ν) * max C₂ 0 * (2 : ℝ) ^ |ν + 1 / 2|) :=
                le_max_left _ _
            _ ≤ C := by dsimp [C]; linarith

lemma psi_bound {ν : ℝ} (hν : -1 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam t : ℝ, 0 < lam → 0 < t →
      |psi ν lam t| ≤ C * (t / (1 + lam * t)) ^ (ν + 1 / 2) := by
  obtain ⟨C, hC_pos, hC⟩ := scriptJ_bound hν
  refine ⟨C, hC_pos, fun lam t hlam ht => ?_⟩
  unfold psi
  rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hlam _)]
  calc |scriptJ ν (lam * t)| / lam ^ (ν + 1 / 2)
      ≤ (C * ((lam * t) / (1 + lam * t)) ^ (ν + 1 / 2)) / lam ^ (ν + 1 / 2) := by
        gcongr; exact hC (lam * t) (mul_pos hlam ht)
    _ = C * (t / (1 + lam * t)) ^ (ν + 1 / 2) := by
        have hdiv : (lam * t) / (1 + lam * t) = lam * (t / (1 + lam * t)) := by ring
        rw [hdiv, Real.mul_rpow (le_of_lt hlam) (by positivity)]
        have hne : lam ^ (ν + 1 / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hlam _)
        field_simp [hne]

/-! ### Section 3: Exact telescoping ODE identity for partial sums `S_M` -/

/-- The `M`-th partial sum of the Bessel asymptotic expansion. -/
noncomputable def partialSum (α β : ℝ) (M : ℕ) (lam t : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (M + 1), aReal α β m t * psi (α + (m : ℝ)) lam t

lemma hasDerivAt_term_and_second {α β lam t : ℝ} (hα : -1 < α) (hlam : 0 < lam) (ht : 0 < t)
    (m : ℕ) :
    HasDerivAt (fun s => aReal α β m s * psi (α + (m : ℝ)) lam s)
      (deriv (aReal α β m) t * psi (α + (m : ℝ)) lam t +
       aReal α β m t * deriv (psi (α + (m : ℝ)) lam) t) t ∧
    HasDerivAt (deriv (fun s => aReal α β m s * psi (α + (m : ℝ)) lam s))
      (deriv (deriv (aReal α β m)) t * psi (α + (m : ℝ)) lam t +
       2 * deriv (aReal α β m) t * deriv (psi (α + (m : ℝ)) lam) t +
       aReal α β m t * (-(lam ^ 2 - ((α + (m : ℝ)) ^ 2 - 1 / 4) / t ^ 2) *
         psi (α + (m : ℝ)) lam t)) t := by
  have hν : -1 < α + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h1 : ∀ s, 0 < s → HasDerivAt (fun x => aReal α β m x * psi (α + (m : ℝ)) lam x)
      (deriv (aReal α β m) s * psi (α + (m : ℝ)) lam s +
       aReal α β m s * deriv (psi (α + (m : ℝ)) lam) s) s := by
    intro s hs
    have ha : HasDerivAt (aReal α β m) (deriv (aReal α β m) s) s := by
      rw [(hasDerivAt_aReal α β m s).deriv]; exact hasDerivAt_aReal α β m s
    have hp : HasDerivAt (psi (α + (m : ℝ)) lam) (deriv (psi (α + (m : ℝ)) lam) s) s := by
      have h := hasDerivAt_psi_down hν hlam hs
      rwa [← h.deriv] at h
    exact ha.mul hp
  refine ⟨h1 t ht, ?_⟩
  have hEq : deriv (fun x => aReal α β m x * psi (α + (m : ℝ)) lam x) =ᶠ[𝓝 t]
      fun s => deriv (aReal α β m) s * psi (α + (m : ℝ)) lam s +
        aReal α β m s * deriv (psi (α + (m : ℝ)) lam) s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (h1 s hs).deriv
  rw [hEq.hasDerivAt_iff]
  have ha1 : HasDerivAt (aReal α β m) (deriv (aReal α β m) t) t := by
    rw [(hasDerivAt_aReal α β m t).deriv]; exact hasDerivAt_aReal α β m t
  have ha2 : HasDerivAt (deriv (aReal α β m)) (deriv (deriv (aReal α β m)) t) t := by
    rw [(hasDerivAt_deriv_aReal α β m t).deriv]; exact hasDerivAt_deriv_aReal α β m t
  have hp1 : HasDerivAt (psi (α + (m : ℝ)) lam) (deriv (psi (α + (m : ℝ)) lam) t) t := by
    have h := hasDerivAt_psi_down hν hlam ht
    rwa [← h.deriv] at h
  have hp2 := hasDerivAt_deriv_psi hν hlam ht
  have hsum := (ha2.fun_mul hp1).fun_add (ha1.fun_mul hp2)
  have hv :
      deriv (deriv (aReal α β m)) t * psi (α + (m : ℝ)) lam t +
        deriv (aReal α β m) t * deriv (psi (α + (m : ℝ)) lam) t +
        (deriv (aReal α β m) t * deriv (psi (α + (m : ℝ)) lam) t +
          aReal α β m t * (-(lam ^ 2 - ((α + (m : ℝ)) ^ 2 - 1 / 4) / t ^ 2) *
            psi (α + (m : ℝ)) lam t)) =
      deriv (deriv (aReal α β m)) t * psi (α + (m : ℝ)) lam t +
        2 * deriv (aReal α β m) t * deriv (psi (α + (m : ℝ)) lam) t +
        aReal α β m t * (-(lam ^ 2 - ((α + (m : ℝ)) ^ 2 - 1 / 4) / t ^ 2) *
          psi (α + (m : ℝ)) lam t) := by ring
  rw [hv] at hsum
  exact hsum

lemma hasDerivAt_deriv_partialSum {α β lam t : ℝ} (hα : -1 < α) (hlam : 0 < lam) (ht : 0 < t)
    (M : ℕ) :
    HasDerivAt (deriv (partialSum α β M lam))
      (-(lam ^ 2 - (α ^ 2 - 1 / 4) / t ^ 2 - qReal α β t) * partialSum α β M lam t +
        t ^ M * FReal α β M t * psi (α + (M : ℝ)) lam t) t := by
  have htne : t ≠ 0 := ne_of_gt ht
  have hterm_ode : ∀ m : ℕ,
      deriv (deriv (fun s => aReal α β m s * psi (α + (m : ℝ)) lam s)) t +
        (lam ^ 2 - (α ^ 2 - 1 / 4) / t ^ 2 - qReal α β t) *
          (aReal α β m t * psi (α + (m : ℝ)) lam t) =
      (match m with
        | 0 => 0
        | k + 1 => 2 * deriv (aReal α β (k + 1)) t * psi (α + (k : ℝ)) lam t) +
        t ^ m * FReal α β m t * psi (α + (m : ℝ)) lam t := by
    intro m
    rw [(hasDerivAt_term_and_second hα hlam ht m).2.deriv]
    have htrans := transport_operator_eq α β m ht
    cases m with
    | zero =>
        have ha0_eq : aReal α β 0 = fun _ => 2 ^ α * Real.Gamma (α + 1) :=
          funext (aReal_zero α β)
        have hda0 : deriv (aReal α β 0) t = 0 := by rw [ha0_eq]; simp
        have hdda0 : deriv (deriv (aReal α β 0)) t = 0 := by
          have : deriv (aReal α β 0) = fun _ => 0 := by rw [ha0_eq]; ext; simp
          rw [this]; simp
        simp only [Nat.cast_zero, add_zero, pow_zero, one_mul, zero_add] at htrans ⊢
        rw [hda0, hdda0] at htrans ⊢
        rw [← htrans]
        ring
    | succ k =>
        have hνk : -1 < α + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hup := (hasDerivAt_psi_up hνk hlam ht).deriv
        have hadd : α + ((k + 1 : ℕ) : ℝ) = (α + (k : ℝ)) + 1 := by push_cast; ring
        have hup' : deriv (psi (α + ((k + 1 : ℕ) : ℝ)) lam) t =
            -((α + (k : ℝ) + 1 / 2) / t) * psi (α + ((k + 1 : ℕ) : ℝ)) lam t +
              psi (α + (k : ℝ)) lam t := by
          rw [hadd]; exact hup
        rw [hup']
        have hring :
            deriv (deriv (aReal α β (k + 1))) t * psi (α + ((k + 1 : ℕ) : ℝ)) lam t +
              2 * deriv (aReal α β (k + 1)) t *
                (-((α + (k : ℝ) + 1 / 2) / t) * psi (α + ((k + 1 : ℕ) : ℝ)) lam t +
                  psi (α + (k : ℝ)) lam t) +
              aReal α β (k + 1) t *
                (-(lam ^ 2 - ((α + ((k + 1 : ℕ) : ℝ)) ^ 2 - 1 / 4) / t ^ 2) *
                  psi (α + ((k + 1 : ℕ) : ℝ)) lam t) +
              (lam ^ 2 - (α ^ 2 - 1 / 4) / t ^ 2 - qReal α β t) *
                (aReal α β (k + 1) t * psi (α + ((k + 1 : ℕ) : ℝ)) lam t) =
            2 * deriv (aReal α β (k + 1)) t * psi (α + (k : ℝ)) lam t +
              (deriv (deriv (aReal α β (k + 1))) t -
                ((2 * α + 2 * ((k + 1 : ℕ) : ℝ) - 1) / t) * deriv (aReal α β (k + 1)) t +
                (((k + 1 : ℕ) : ℝ) * (2 * α + ((k + 1 : ℕ) : ℝ)) / t ^ 2) * aReal α β (k + 1) t -
                qReal α β t * aReal α β (k + 1) t) * psi (α + ((k + 1 : ℕ) : ℝ)) lam t := by
          push_cast; field_simp [htne]; ring
        rw [hring, htrans]
  have hderiv_sum : ∀ s, 0 < s →
      deriv (partialSum α β M lam) s =
        ∑ m ∈ Finset.range (M + 1), deriv (fun x => aReal α β m x * psi (α + (m : ℝ)) lam x) s := by
    intro s hs
    have hsum : HasDerivAt (partialSum α β M lam)
        (∑ m ∈ Finset.range (M + 1),
          deriv (fun x => aReal α β m x * psi (α + (m : ℝ)) lam x) s) s := by
      have heq : partialSum α β M lam =
          fun x => ∑ m ∈ Finset.range (M + 1), aReal α β m x * psi (α + (m : ℝ)) lam x := rfl
      rw [heq]
      refine HasDerivAt.fun_sum fun m _ => ?_
      have h := (hasDerivAt_term_and_second (β := β) hα hlam hs m).1
      rwa [← h.deriv] at h
    exact hsum.deriv
  have hEq : deriv (partialSum α β M lam) =ᶠ[𝓝 t]
      fun s => ∑ m ∈ Finset.range (M + 1),
        deriv (fun x => aReal α β m x * psi (α + (m : ℝ)) lam x) s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hderiv_sum s hs
  rw [hEq.hasDerivAt_iff]
  have h2sum : HasDerivAt
      (fun s => ∑ m ∈ Finset.range (M + 1),
        deriv (fun x => aReal α β m x * psi (α + (m : ℝ)) lam x) s)
      (∑ m ∈ Finset.range (M + 1),
        deriv (deriv (fun x => aReal α β m x * psi (α + (m : ℝ)) lam x)) t) t := by
    refine HasDerivAt.fun_sum fun m _ => ?_
    have h := (hasDerivAt_term_and_second (β := β) hα hlam ht m).2
    rwa [← h.deriv] at h
  have htele :
      ∑ m ∈ Finset.range (M + 1),
        (deriv (deriv (fun x => aReal α β m x * psi (α + (m : ℝ)) lam x)) t +
          (lam ^ 2 - (α ^ 2 - 1 / 4) / t ^ 2 - qReal α β t) *
            (aReal α β m t * psi (α + (m : ℝ)) lam t)) =
      t ^ M * FReal α β M t * psi (α + (M : ℝ)) lam t := by
    have hrew : ∀ m ∈ Finset.range (M + 1),
        deriv (deriv (fun x => aReal α β m x * psi (α + (m : ℝ)) lam x)) t +
          (lam ^ 2 - (α ^ 2 - 1 / 4) / t ^ 2 - qReal α β t) *
            (aReal α β m t * psi (α + (m : ℝ)) lam t) =
        (match m with
          | 0 => 0
          | k + 1 => -(t ^ k * FReal α β k t * psi (α + (k : ℝ)) lam t)) +
          t ^ m * FReal α β m t * psi (α + (m : ℝ)) lam t := by
      intro m _
      rw [hterm_ode m]
      cases m with
      | zero => rfl
      | succ k =>
          dsimp only
          have hda := (hasDerivAt_aReal_succ α β k ht).deriv
          rw [hda]
          ring
    rw [Finset.sum_congr rfl hrew]
    clear hrew hderiv_sum hEq h2sum hterm_ode
    induction M with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htele
  have hval :
      ∑ m ∈ Finset.range (M + 1),
        deriv (deriv (fun x => aReal α β m x * psi (α + (m : ℝ)) lam x)) t =
      -(lam ^ 2 - (α ^ 2 - 1 / 4) / t ^ 2 - qReal α β t) * partialSum α β M lam t +
        t ^ M * FReal α β M t * psi (α + (M : ℝ)) lam t := by
    unfold partialSum
    linarith
  rw [hval] at h2sum
  exact h2sum

/-! ### Section 4: Global second-order linear ODE solver, second Bessel solution `y2`, and Green's kernel -/

/-- Direct Picard iteration for `y''(x) = a(x) * y(x)` on `[δ, ∞)` with `y(δ) = y₀, y'(δ) = v₀`. -/
noncomputable def linPicard (a : ℝ → ℝ) (δ y₀ v₀ : ℝ) : ℕ → ℝ → ℝ × ℝ
  | 0 => fun _ => (y₀, v₀)
  | n + 1 => fun x =>
      (y₀ + ∫ u in δ..x, (linPicard a δ y₀ v₀ n u).2,
       v₀ + ∫ u in δ..x, a u * (linPicard a δ y₀ v₀ n u).1)

lemma continuousOn_Ici_of_continuousOn_Icc {f : ℝ → ℝ} {δ : ℝ}
    (h : ∀ R, δ < R → ContinuousOn f (Set.Icc δ R)) : ContinuousOn f (Set.Ici δ) := by
  intro x hx
  have hx' : δ ≤ x := hx
  have h1 := h (x + 1) (by linarith) x ⟨hx', by linarith⟩
  refine h1.mono_of_mem_nhdsWithin ?_
  refine mem_nhdsWithin.mpr ⟨Set.Iio (x + 1), isOpen_Iio, show x < x + 1 by linarith, ?_⟩
  intro z hz
  exact ⟨hz.2, le_of_lt hz.1⟩

lemma linPicard_continuousOn (a : ℝ → ℝ) {δ : ℝ} (ha_cont : ContinuousOn a (Set.Ici δ)) (y₀ v₀ : ℝ) :
    ∀ n : ℕ, ContinuousOn (linPicard a δ y₀ v₀ n) (Set.Ici δ)
  | 0 => continuousOn_const
  | n + 1 => by
      have ih := linPicard_continuousOn a ha_cont y₀ v₀ n
      have hcont1 : ContinuousOn (fun u => (linPicard a δ y₀ v₀ n u).1) (Set.Ici δ) :=
        continuous_fst.comp_continuousOn ih
      have hcont2 : ContinuousOn (fun u => (linPicard a δ y₀ v₀ n u).2) (Set.Ici δ) :=
        continuous_snd.comp_continuousOn ih
      have hc1 : ContinuousOn (fun x => y₀ + ∫ u in δ..x, (linPicard a δ y₀ v₀ n u).2) (Set.Ici δ) := by
        refine continuousOn_const.add (continuousOn_Ici_of_continuousOn_Icc fun R hR => ?_)
        have hint : IntervalIntegrable (fun u => (linPicard a δ y₀ v₀ n u).2) volume δ R :=
          (hcont2.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_of_lt hR)
        simpa [Set.uIcc_of_le (le_of_lt hR)] using
          intervalIntegral.continuousOn_primitive_interval' hint (Set.left_mem_uIcc)
      have hc2 : ContinuousOn (fun x => v₀ + ∫ u in δ..x, a u * (linPicard a δ y₀ v₀ n u).1) (Set.Ici δ) := by
        refine continuousOn_const.add (continuousOn_Ici_of_continuousOn_Icc fun R hR => ?_)
        have hint : IntervalIntegrable (fun u => a u * (linPicard a δ y₀ v₀ n u).1) volume δ R :=
          ((ha_cont.mul hcont1).mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_of_lt hR)
        simpa [Set.uIcc_of_le (le_of_lt hR)] using
          intervalIntegral.continuousOn_primitive_interval' hint (Set.left_mem_uIcc)
      exact hc1.prodMk hc2

lemma linPicard_diff_bound (a : ℝ → ℝ) {δ : ℝ} (ha_cont : ContinuousOn a (Set.Ici δ))
    {A : ℝ} (hA : ∀ x, δ ≤ x → |a x| ≤ A) (y₀ v₀ : ℝ) :
    let L := max 1 A
    let M₀ := max |y₀| |v₀| + 1
    ∀ n : ℕ, ∀ x, δ ≤ x →
      |(linPicard a δ y₀ v₀ (n + 1) x).1 - (linPicard a δ y₀ v₀ n x).1| ≤
        M₀ * (L * (x - δ)) ^ (n + 1) / ((n + 1)! : ℝ) ∧
      |(linPicard a δ y₀ v₀ (n + 1) x).2 - (linPicard a δ y₀ v₀ n x).2| ≤
        M₀ * (L * (x - δ)) ^ (n + 1) / ((n + 1)! : ℝ) := by
  intro L M₀ n
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLA : A ≤ L := le_max_right _ _
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hL1
  have hM0_pos : 0 < M₀ := by positivity
  induction n with
  | zero =>
      intro x hx
      have hxd : 0 ≤ x - δ := sub_nonneg.mpr hx
      simp only [linPicard, add_sub_cancel_left, zero_add, pow_one, Nat.factorial_one,
        Nat.cast_one, div_one]
      constructor
      · rw [intervalIntegral.integral_const, smul_eq_mul, abs_mul, abs_of_nonneg hxd]
        calc (x - δ) * |v₀| ≤ (x - δ) * M₀ := by
              gcongr; dsimp only [M₀]; linarith [le_max_right |y₀| |v₀|]
          _ = M₀ * (1 * (x - δ)) := by ring
          _ ≤ M₀ * (L * (x - δ)) := by gcongr
      · have hle : |∫ u in δ..x, a u * y₀| ≤ (L * M₀) * |x - δ| := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_of_norm_le_const (C := L * M₀) fun u hu => by
            rw [Set.uIoc_of_le hx] at hu
            rw [Real.norm_eq_abs, abs_mul]
            have hau : |a u| ≤ L := le_trans (hA u (le_of_lt hu.1)) hLA
            have hy0 : |y₀| ≤ M₀ := by dsimp only [M₀]; linarith [le_max_left |y₀| |v₀|]
            exact mul_le_mul hau hy0 (abs_nonneg _) (le_of_lt hLpos)
        rw [abs_of_nonneg hxd] at hle
        linarith
  | succ k ih =>
      intro x hx
      have hxd : 0 ≤ x - δ := sub_nonneg.mpr hx
      have hc_k := linPicard_continuousOn a ha_cont y₀ v₀ k
      have hc_k1 := linPicard_continuousOn a ha_cont y₀ v₀ (k + 1)
      have hc_k_1 : ContinuousOn (fun u => (linPicard a δ y₀ v₀ k u).1) (Set.Icc δ x) :=
        (continuous_fst.comp_continuousOn hc_k).mono Set.Icc_subset_Ici_self
      have hc_k_2 : ContinuousOn (fun u => (linPicard a δ y₀ v₀ k u).2) (Set.Icc δ x) :=
        (continuous_snd.comp_continuousOn hc_k).mono Set.Icc_subset_Ici_self
      have hc_k1_1 : ContinuousOn (fun u => (linPicard a δ y₀ v₀ (k + 1) u).1) (Set.Icc δ x) :=
        (continuous_fst.comp_continuousOn hc_k1).mono Set.Icc_subset_Ici_self
      have hc_k1_2 : ContinuousOn (fun u => (linPicard a δ y₀ v₀ (k + 1) u).2) (Set.Icc δ x) :=
        (continuous_snd.comp_continuousOn hc_k1).mono Set.Icc_subset_Ici_self
      have hpow_int :
          ∫ u in δ..x, M₀ * (L * (u - δ)) ^ (k + 1) / ((k + 1)! : ℝ) =
            M₀ * L ^ (k + 1) * (x - δ) ^ (k + 2) / ((k + 2)! : ℝ) := by
        have hrew : ∀ u, M₀ * (L * (u - δ)) ^ (k + 1) / ((k + 1)! : ℝ) =
            (M₀ * L ^ (k + 1) / ((k + 1)! : ℝ)) * (u - δ) ^ (k + 1) := by
          intro u; rw [mul_pow]; ring
        simp_rw [hrew, intervalIntegral.integral_const_mul]
        have hsub := intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ (k + 1)) δ
          (a := δ) (b := x)
        simp only [sub_self] at hsub
        rw [hsub, integral_pow, zero_pow (Nat.succ_ne_zero (k + 1)), sub_zero]
        have hfac : (((k + 2)! : ℝ)) = ((k + 2 : ℕ) : ℝ) * (((k + 1)! : ℝ)) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        rw [hfac]
        have hne1 : (((k + 1)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        push_cast at hne2 ⊢
        field_simp [hne1, hne2]
        ring
      have hint_bound : IntervalIntegrable (fun u => M₀ * (L * (u - δ)) ^ (k + 1) / ((k + 1)! : ℝ)) volume δ x :=
        Continuous.intervalIntegrable (by fun_prop) δ x
      constructor
      · have hdiff : (linPicard a δ y₀ v₀ (k + 2) x).1 - (linPicard a δ y₀ v₀ (k + 1) x).1 =
            ∫ u in δ..x, ((linPicard a δ y₀ v₀ (k + 1) u).2 - (linPicard a δ y₀ v₀ k u).2) := by
          change (y₀ + ∫ u in δ..x, (linPicard a δ y₀ v₀ (k + 1) u).2) -
              (y₀ + ∫ u in δ..x, (linPicard a δ y₀ v₀ k u).2) = _
          rw [add_sub_add_left_eq_sub,
            ← intervalIntegral.integral_sub (hc_k1_2.intervalIntegrable_of_Icc hx)
              (hc_k_2.intervalIntegrable_of_Icc hx)]
        rw [hdiff]
        have h1 : |∫ u in δ..x, ((linPicard a δ y₀ v₀ (k + 1) u).2 - (linPicard a δ y₀ v₀ k u).2)| ≤
            ∫ u in δ..x, M₀ * (L * (u - δ)) ^ (k + 1) / ((k + 1)! : ℝ) := by
          calc |∫ u in δ..x, ((linPicard a δ y₀ v₀ (k + 1) u).2 - (linPicard a δ y₀ v₀ k u).2)|
              ≤ ∫ u in δ..x, |(linPicard a δ y₀ v₀ (k + 1) u).2 - (linPicard a δ y₀ v₀ k u).2| :=
                intervalIntegral.abs_integral_le_integral_abs hx
            _ ≤ ∫ u in δ..x, M₀ * (L * (u - δ)) ^ (k + 1) / ((k + 1)! : ℝ) := by
                refine intervalIntegral.integral_mono_on hx
                  (((hc_k1_2.sub hc_k_2).abs).intervalIntegrable_of_Icc hx)
                  hint_bound fun u hu => (ih u hu.1).2
        rw [hpow_int] at h1
        have hLpow : L ^ (k + 1) ≤ L ^ (k + 2) := by
          calc L ^ (k + 1) = L ^ (k + 1) * 1 := (mul_one _).symm
            _ ≤ L ^ (k + 1) * L := mul_le_mul_of_nonneg_left hL1 (pow_nonneg (le_of_lt hLpos) _)
            _ = L ^ (k + 2) := (pow_succ L (k + 1)).symm
        calc _ ≤ M₀ * L ^ (k + 1) * (x - δ) ^ (k + 2) / ((k + 2)! : ℝ) := h1
          _ ≤ M₀ * L ^ (k + 2) * (x - δ) ^ (k + 2) / ((k + 2)! : ℝ) := by
              refine div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLpow (le_of_lt hM0_pos))
                  (pow_nonneg hxd _))
                (Nat.cast_nonneg _)
          _ = M₀ * (L * (x - δ)) ^ (k + 2) / ((k + 2)! : ℝ) := by rw [mul_pow]; ring
      · have hdiff : (linPicard a δ y₀ v₀ (k + 2) x).2 - (linPicard a δ y₀ v₀ (k + 1) x).2 =
            ∫ u in δ..x, a u * ((linPicard a δ y₀ v₀ (k + 1) u).1 - (linPicard a δ y₀ v₀ k u).1) := by
          change (v₀ + ∫ u in δ..x, a u * (linPicard a δ y₀ v₀ (k + 1) u).1) -
              (v₀ + ∫ u in δ..x, a u * (linPicard a δ y₀ v₀ k u).1) = _
          have hi1 : IntervalIntegrable (fun u => a u * (linPicard a δ y₀ v₀ (k + 1) u).1) volume δ x :=
            ((ha_cont.mono Set.Icc_subset_Ici_self).mul hc_k1_1).intervalIntegrable_of_Icc hx
          have hi2 : IntervalIntegrable (fun u => a u * (linPicard a δ y₀ v₀ k u).1) volume δ x :=
            ((ha_cont.mono Set.Icc_subset_Ici_self).mul hc_k_1).intervalIntegrable_of_Icc hx
          rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
          refine intervalIntegral.integral_congr fun u _ => by ring
        rw [hdiff]
        have h1 : |∫ u in δ..x, a u * ((linPicard a δ y₀ v₀ (k + 1) u).1 - (linPicard a δ y₀ v₀ k u).1)| ≤
            L * ∫ u in δ..x, M₀ * (L * (u - δ)) ^ (k + 1) / ((k + 1)! : ℝ) := by
          rw [← intervalIntegral.integral_const_mul]
          calc |∫ u in δ..x, a u * ((linPicard a δ y₀ v₀ (k + 1) u).1 - (linPicard a δ y₀ v₀ k u).1)|
              ≤ ∫ u in δ..x, |a u * ((linPicard a δ y₀ v₀ (k + 1) u).1 - (linPicard a δ y₀ v₀ k u).1)| :=
                intervalIntegral.abs_integral_le_integral_abs hx
            _ ≤ ∫ u in δ..x, L * (M₀ * (L * (u - δ)) ^ (k + 1) / ((k + 1)! : ℝ)) := by
                refine intervalIntegral.integral_mono_on hx
                  ((((ha_cont.mono Set.Icc_subset_Ici_self).mul (hc_k1_1.sub hc_k_1)).abs).intervalIntegrable_of_Icc hx)
                  (hint_bound.const_mul L) fun u hu => ?_
                rw [abs_mul]
                exact mul_le_mul (le_trans (hA u hu.1) hLA) (ih u hu.1).1 (abs_nonneg _) (le_of_lt hLpos)
        rw [hpow_int] at h1
        calc _ ≤ L * (M₀ * L ^ (k + 1) * (x - δ) ^ (k + 2) / ((k + 2)! : ℝ)) := h1
          _ = M₀ * (L * (x - δ)) ^ (k + 2) / ((k + 2)! : ℝ) := by rw [mul_pow, pow_succ]; ring

/-- Global existence of a `C^2` solution to `y'' = a y` on `[δ, ∞)` with given initial data at `δ`. -/
lemma exists_global_lin_ode (a : ℝ → ℝ) (δ y₀ v₀ : ℝ)
    (ha_cont : ContinuousOn a (Set.Ici δ))
    {A : ℝ} (hA : ∀ x, δ ≤ x → |a x| ≤ A) :
    ∃ y v : ℝ → ℝ,
      y δ = y₀ ∧ v δ = v₀ ∧
      ContinuousOn y (Set.Ici δ) ∧ ContinuousOn v (Set.Ici δ) ∧
      HasDerivWithinAt y v₀ (Set.Ici δ) δ ∧
      HasDerivWithinAt v (a δ * y₀) (Set.Ici δ) δ ∧
      (∀ x, δ < x → HasDerivAt y (v x) x) ∧
      (∀ x, δ < x → HasDerivAt v (a x * y x) x) := by
  let L := max 1 A
  let M₀ := max |y₀| |v₀| + 1
  have hLpos : 0 < L := lt_of_lt_of_le one_pos (le_max_left _ _)
  let y : ℝ → ℝ := fun x => y₀ + ∑' n : ℕ, ((linPicard a δ y₀ v₀ (n + 1) x).1 - (linPicard a δ y₀ v₀ n x).1)
  let v : ℝ → ℝ := fun x => v₀ + ∑' n : ℕ, ((linPicard a δ y₀ v₀ (n + 1) x).2 - (linPicard a δ y₀ v₀ n x).2)
  have hbound := linPicard_diff_bound a ha_cont hA y₀ v₀
  have hpart1 : ∀ n x, (linPicard a δ y₀ v₀ n x).1 =
      y₀ + ∑ k ∈ Finset.range n, ((linPicard a δ y₀ v₀ (k + 1) x).1 - (linPicard a δ y₀ v₀ k x).1) := by
    intro n x
    induction n with
    | zero => simp [linPicard]
    | succ k ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; ring
  have hpart2 : ∀ n x, (linPicard a δ y₀ v₀ n x).2 =
      v₀ + ∑ k ∈ Finset.range n, ((linPicard a δ y₀ v₀ (k + 1) x).2 - (linPicard a δ y₀ v₀ k x).2) := by
    intro n x
    induction n with
    | zero => simp [linPicard]
    | succ k ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; ring
  have hUnif : ∀ R : ℝ, δ ≤ R →
      TendstoUniformlyOn (fun n x => (linPicard a δ y₀ v₀ n x).1) y atTop (Set.Icc δ R) ∧
      TendstoUniformlyOn (fun n x => (linPicard a δ y₀ v₀ n x).2) v atTop (Set.Icc δ R) := by
    intro R hR
    let bound : ℕ → ℝ := fun n => M₀ * (L * (R - δ)) ^ (n + 1) / ((n + 1)! : ℝ)
    have hsum : Summable bound := by
      have h1 := (Real.summable_pow_div_factorial (L * (R - δ))).mul_left M₀
      rw [← summable_nat_add_iff 1] at h1
      exact h1.congr fun n => by dsimp only [bound]; ring
    have ht1 : TendstoUniformlyOn
        (fun n x => ∑ k ∈ Finset.range n, ((linPicard a δ y₀ v₀ (k + 1) x).1 - (linPicard a δ y₀ v₀ k x).1))
        (fun x => ∑' k, ((linPicard a δ y₀ v₀ (k + 1) x).1 - (linPicard a δ y₀ v₀ k x).1))
        atTop (Set.Icc δ R) := by
      refine tendstoUniformlyOn_tsum_nat hsum fun n x hx => ?_
      rw [Real.norm_eq_abs]
      have hxnn : 0 ≤ L * (x - δ) := mul_nonneg (le_of_lt hLpos) (sub_nonneg.mpr hx.1)
      have hxle : L * (x - δ) ≤ L * (R - δ) := mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 δ) (le_of_lt hLpos)
      calc |(linPicard a δ y₀ v₀ (n + 1) x).1 - (linPicard a δ y₀ v₀ n x).1|
          ≤ M₀ * (L * (x - δ)) ^ (n + 1) / ((n + 1)! : ℝ) := (hbound n x hx.1).1
        _ ≤ M₀ * (L * (R - δ)) ^ (n + 1) / ((n + 1)! : ℝ) := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxnn hxle _) (by positivity))
              (Nat.cast_nonneg _)
    have ht2 : TendstoUniformlyOn
        (fun n x => ∑ k ∈ Finset.range n, ((linPicard a δ y₀ v₀ (k + 1) x).2 - (linPicard a δ y₀ v₀ k x).2))
        (fun x => ∑' k, ((linPicard a δ y₀ v₀ (k + 1) x).2 - (linPicard a δ y₀ v₀ k x).2))
        atTop (Set.Icc δ R) := by
      refine tendstoUniformlyOn_tsum_nat hsum fun n x hx => ?_
      rw [Real.norm_eq_abs]
      have hxnn : 0 ≤ L * (x - δ) := mul_nonneg (le_of_lt hLpos) (sub_nonneg.mpr hx.1)
      have hxle : L * (x - δ) ≤ L * (R - δ) := mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 δ) (le_of_lt hLpos)
      calc |(linPicard a δ y₀ v₀ (n + 1) x).2 - (linPicard a δ y₀ v₀ n x).2|
          ≤ M₀ * (L * (x - δ)) ^ (n + 1) / ((n + 1)! : ℝ) := (hbound n x hx.1).2
        _ ≤ M₀ * (L * (R - δ)) ^ (n + 1) / ((n + 1)! : ℝ) := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxnn hxle _) (by positivity))
              (Nat.cast_nonneg _)
    have hconst : ∀ c : ℝ, TendstoUniformlyOn (fun (_ : ℕ) (_ : ℝ) => c) (fun _ => c) atTop (Set.Icc δ R) := by
      intro c
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact Eventually.of_forall fun _ _ _ => by simpa using hε
    constructor
    · exact ((hconst y₀).add ht1).congr (Eventually.of_forall fun n x _ => (hpart1 n x).symm)
    · exact ((hconst v₀).add ht2).congr (Eventually.of_forall fun n x _ => (hpart2 n x).symm)
  have hy_cont : ContinuousOn y (Set.Ici δ) :=
    continuousOn_Ici_of_continuousOn_Icc fun R hR =>
      (hUnif R (le_of_lt hR)).1.continuousOn
        ((Eventually.of_forall fun n =>
          (continuous_fst.comp_continuousOn (linPicard_continuousOn a ha_cont y₀ v₀ n)).mono
            Set.Icc_subset_Ici_self).frequently)
  have hv_cont : ContinuousOn v (Set.Ici δ) :=
    continuousOn_Ici_of_continuousOn_Icc fun R hR =>
      (hUnif R (le_of_lt hR)).2.continuousOn
        ((Eventually.of_forall fun n =>
          (continuous_snd.comp_continuousOn (linPicard_continuousOn a ha_cont y₀ v₀ n)).mono
            Set.Icc_subset_Ici_self).frequently)
  have hy_int : ∀ x, δ ≤ x → y x = y₀ + ∫ u in δ..x, v u := by
    intro x hx
    have hu := hUnif x hx
    have hlim_lhs : Tendsto (fun n => (linPicard a δ y₀ v₀ (n + 1) x).1) atTop (𝓝 (y x)) :=
      (hu.1.tendsto_at ⟨hx, le_refl _⟩).comp (tendsto_add_atTop_nat 1)
    have hsum_bd : Summable (fun k : ℕ => M₀ * (L * (x - δ)) ^ (k + 1) / ((k + 1)! : ℝ)) := by
      have h1 := (Real.summable_pow_div_factorial (L * (x - δ))).mul_left M₀
      rw [← summable_nat_add_iff 1] at h1
      exact h1.congr fun k => by ring
    have hlim_int : Tendsto (fun n => ∫ u in δ..x, (linPicard a δ y₀ v₀ n u).2) atTop
        (𝓝 (∫ u in δ..x, v u)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => |v₀| + ∑' k : ℕ, M₀ * (L * (x - δ)) ^ (k + 1) / ((k + 1)! : ℝ) + 1) ?_ ?_ ?_ ?_
      · refine Eventually.of_forall fun n => ?_
        rw [Set.uIoc_of_le hx]
        exact ((continuous_snd.comp_continuousOn (linPicard_continuousOn a ha_cont y₀ v₀ n)).mono
          (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioc
      · refine Eventually.of_forall fun n => ae_of_all _ fun u hu' => ?_
        rw [Set.uIoc_of_le hx] at hu'
        rw [Real.norm_eq_abs, hpart2 n u]
        have hunn : 0 ≤ L * (u - δ) := mul_nonneg (le_of_lt hLpos) (sub_nonneg.mpr (le_of_lt hu'.1))
        have hule : L * (u - δ) ≤ L * (x - δ) := mul_le_mul_of_nonneg_left (sub_le_sub_right hu'.2 δ) (le_of_lt hLpos)
        have hts_le : ∑ k ∈ Finset.range n, |(linPicard a δ y₀ v₀ (k + 1) u).2 - (linPicard a δ y₀ v₀ k u).2| ≤
            ∑' k : ℕ, M₀ * (L * (x - δ)) ^ (k + 1) / ((k + 1)! : ℝ) := by
          calc ∑ k ∈ Finset.range n, |(linPicard a δ y₀ v₀ (k + 1) u).2 - (linPicard a δ y₀ v₀ k u).2|
              ≤ ∑ k ∈ Finset.range n, M₀ * (L * (x - δ)) ^ (k + 1) / ((k + 1)! : ℝ) := by
                refine Finset.sum_le_sum fun k _ => ?_
                calc |(linPicard a δ y₀ v₀ (k + 1) u).2 - (linPicard a δ y₀ v₀ k u).2|
                    ≤ M₀ * (L * (u - δ)) ^ (k + 1) / ((k + 1)! : ℝ) := (hbound k u (le_of_lt hu'.1)).2
                  _ ≤ M₀ * (L * (x - δ)) ^ (k + 1) / ((k + 1)! : ℝ) :=
                      div_le_div_of_nonneg_right
                        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hunn hule _) (by positivity))
                        (Nat.cast_nonneg _)
            _ ≤ ∑' k : ℕ, M₀ * (L * (x - δ)) ^ (k + 1) / ((k + 1)! : ℝ) :=
                hsum_bd.sum_le_tsum (Finset.range n) fun k _ =>
                  div_nonneg (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (le_of_lt hLpos) (sub_nonneg.mpr hx)) _))
                    (Nat.cast_nonneg _)
        have htri : |v₀ + ∑ k ∈ Finset.range n, ((linPicard a δ y₀ v₀ (k + 1) u).2 - (linPicard a δ y₀ v₀ k u).2)| ≤
            |v₀| + ∑ k ∈ Finset.range n, |(linPicard a δ y₀ v₀ (k + 1) u).2 - (linPicard a δ y₀ v₀ k u).2| := by
          have h1 := abs_add_le v₀ (∑ k ∈ Finset.range n, ((linPicard a δ y₀ v₀ (k + 1) u).2 - (linPicard a δ y₀ v₀ k u).2))
          have h2 := Finset.abs_sum_le_sum_abs (fun k => (linPicard a δ y₀ v₀ (k + 1) u).2 - (linPicard a δ y₀ v₀ k u).2) (Finset.range n)
          linarith
        linarith
      · exact intervalIntegrable_const
      · refine ae_of_all _ fun u hu' => ?_
        rw [Set.uIoc_of_le hx] at hu'
        exact hu.2.tendsto_at ⟨le_of_lt hu'.1, hu'.2⟩
    have hlim_rhs : Tendsto (fun n => y₀ + ∫ u in δ..x, (linPicard a δ y₀ v₀ n u).2) atTop
        (𝓝 (y₀ + ∫ u in δ..x, v u)) := hlim_int.const_add y₀
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  have hv_int : ∀ x, δ ≤ x → v x = v₀ + ∫ u in δ..x, a u * y u := by
    intro x hx
    have hu := hUnif x hx
    have hlim_lhs : Tendsto (fun n => (linPicard a δ y₀ v₀ (n + 1) x).2) atTop (𝓝 (v x)) :=
      (hu.2.tendsto_at ⟨hx, le_refl _⟩).comp (tendsto_add_atTop_nat 1)
    have hsum_bd : Summable (fun k : ℕ => M₀ * (L * (x - δ)) ^ (k + 1) / ((k + 1)! : ℝ)) := by
      have h1 := (Real.summable_pow_div_factorial (L * (x - δ))).mul_left M₀
      rw [← summable_nat_add_iff 1] at h1
      exact h1.congr fun k => by ring
    have hlim_int : Tendsto (fun n => ∫ u in δ..x, a u * (linPicard a δ y₀ v₀ n u).1) atTop
        (𝓝 (∫ u in δ..x, a u * y u)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => L * (|y₀| + ∑' k : ℕ, M₀ * (L * (x - δ)) ^ (k + 1) / ((k + 1)! : ℝ) + 1)) ?_ ?_ ?_ ?_
      · refine Eventually.of_forall fun n => ?_
        rw [Set.uIoc_of_le hx]
        exact ((ha_cont.mul (continuous_fst.comp_continuousOn (linPicard_continuousOn a ha_cont y₀ v₀ n))).mono
          (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioc
      · refine Eventually.of_forall fun n => ae_of_all _ fun u hu' => ?_
        rw [Set.uIoc_of_le hx] at hu'
        rw [Real.norm_eq_abs, abs_mul]
        have hunn : 0 ≤ L * (u - δ) := mul_nonneg (le_of_lt hLpos) (sub_nonneg.mpr (le_of_lt hu'.1))
        have hule : L * (u - δ) ≤ L * (x - δ) := mul_le_mul_of_nonneg_left (sub_le_sub_right hu'.2 δ) (le_of_lt hLpos)
        have hts_le : ∑ k ∈ Finset.range n, |(linPicard a δ y₀ v₀ (k + 1) u).1 - (linPicard a δ y₀ v₀ k u).1| ≤
            ∑' k : ℕ, M₀ * (L * (x - δ)) ^ (k + 1) / ((k + 1)! : ℝ) := by
          calc ∑ k ∈ Finset.range n, |(linPicard a δ y₀ v₀ (k + 1) u).1 - (linPicard a δ y₀ v₀ k u).1|
              ≤ ∑ k ∈ Finset.range n, M₀ * (L * (x - δ)) ^ (k + 1) / ((k + 1)! : ℝ) := by
                refine Finset.sum_le_sum fun k _ => ?_
                calc |(linPicard a δ y₀ v₀ (k + 1) u).1 - (linPicard a δ y₀ v₀ k u).1|
                    ≤ M₀ * (L * (u - δ)) ^ (k + 1) / ((k + 1)! : ℝ) := (hbound k u (le_of_lt hu'.1)).1
                  _ ≤ M₀ * (L * (x - δ)) ^ (k + 1) / ((k + 1)! : ℝ) :=
                      div_le_div_of_nonneg_right
                        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hunn hule _) (by positivity))
                        (Nat.cast_nonneg _)
            _ ≤ ∑' k : ℕ, M₀ * (L * (x - δ)) ^ (k + 1) / ((k + 1)! : ℝ) :=
                hsum_bd.sum_le_tsum (Finset.range n) fun k _ =>
                  div_nonneg (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (le_of_lt hLpos) (sub_nonneg.mpr hx)) _))
                    (Nat.cast_nonneg _)
        have hyle : |(linPicard a δ y₀ v₀ n u).1| ≤
            |y₀| + ∑' k : ℕ, M₀ * (L * (x - δ)) ^ (k + 1) / ((k + 1)! : ℝ) + 1 := by
          rw [hpart1 n u]
          have h1 := abs_add_le y₀ (∑ k ∈ Finset.range n, ((linPicard a δ y₀ v₀ (k + 1) u).1 - (linPicard a δ y₀ v₀ k u).1))
          have h2 := Finset.abs_sum_le_sum_abs (fun k => (linPicard a δ y₀ v₀ (k + 1) u).1 - (linPicard a δ y₀ v₀ k u).1) (Finset.range n)
          linarith
        exact mul_le_mul (le_trans (hA u (le_of_lt hu'.1)) (le_max_right _ _)) hyle
          (abs_nonneg _) (le_of_lt hLpos)
      · exact intervalIntegrable_const
      · refine ae_of_all _ fun u hu' => ?_
        rw [Set.uIoc_of_le hx] at hu'
        exact (hu.1.tendsto_at ⟨le_of_lt hu'.1, hu'.2⟩).const_mul (a u)
    have hlim_rhs : Tendsto (fun n => v₀ + ∫ u in δ..x, a u * (linPicard a δ y₀ v₀ n u).1) atTop
        (𝓝 (v₀ + ∫ u in δ..x, a u * y u)) := hlim_int.const_add v₀
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  have hy0 : y δ = y₀ := by simpa using hy_int δ (le_refl _)
  have hv0 : v δ = v₀ := by simpa using hv_int δ (le_refl _)
  have hay_cont : ContinuousOn (fun u => a u * y u) (Set.Ici δ) := ha_cont.mul hy_cont
  have hy_dw0 : HasDerivWithinAt y v₀ (Set.Ici δ) δ := by
    have h1 : HasDerivWithinAt (fun z => y₀ + ∫ u in δ..z, v u) (v δ) (Set.Ici δ) δ := by
      have h := intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici δ) (t := Set.Ioi δ)
        ((hv_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_refl δ))
        ((hv_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi δ)
        ((hv_cont δ Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self)
      simpa using h.const_add y₀
    rw [hv0] at h1
    exact h1.congr (fun z hz => hy_int z hz) (hy_int δ (le_refl _))
  have hv_dw0 : HasDerivWithinAt v (a δ * y₀) (Set.Ici δ) δ := by
    have h1 : HasDerivWithinAt (fun z => v₀ + ∫ u in δ..z, a u * y u) (a δ * y δ) (Set.Ici δ) δ := by
      have h := intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici δ) (t := Set.Ioi δ)
        ((hay_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_refl δ))
        ((hay_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi δ)
        ((hay_cont δ Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self)
      simpa using h.const_add v₀
    rw [hy0] at h1
    exact h1.congr (fun z hz => hv_int z hz) (hv_int δ (le_refl _))
  refine ⟨y, v, hy0, hv0, hy_cont, hv_cont, hy_dw0, hv_dw0, ?_, ?_⟩
  · intro x hx
    have h1 : HasDerivAt (fun z => y₀ + ∫ u in δ..z, v u) (v x) x := by
      have h := intervalIntegral.integral_hasDerivAt_right
        ((hv_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_of_lt hx))
        ((hv_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx)
        (hv_cont.continuousAt (Ici_mem_nhds hx))
      simpa using h.const_add y₀
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ici_mem_nhds hx] with z hz
    exact hy_int z hz
  · intro x hx
    have h1 : HasDerivAt (fun z => v₀ + ∫ u in δ..z, a u * y u) (a x * y x) x := by
      have h := intervalIntegral.integral_hasDerivAt_right
        ((hay_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_of_lt hx))
        ((hay_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx)
        (hay_cont.continuousAt (Ici_mem_nhds hx))
      simpa using h.const_add v₀
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ici_mem_nhds hx] with z hz
    exact hv_int z hz

/-- Core construction of the second Bessel-Liouville solution `y2` with unit Wronskian `W(J~_α, y2) = 1`. -/
lemma exists_bessel_second_sol_core {α : ℝ} (hα : -1 < α) :
    ∃ (δ c₁ c₂ : ℝ) (y2 : ℝ → ℝ),
      0 < δ ∧ δ ≤ 1 ∧ 0 < c₁ ∧ 0 < c₂ ∧
      (∀ x, 0 < x → x ≤ δ → c₁ * x ^ (α + 1 / 2) ≤ scriptJ α x ∧ scriptJ α x ≤ c₂ * x ^ (α + 1 / 2)) ∧
      (∀ x, 0 < x → HasDerivAt y2 (deriv y2 x) x) ∧
      (∀ x, 0 < x → HasDerivAt (deriv y2) (-(1 - (α ^ 2 - 1 / 4) / x ^ 2) * y2 x) x) ∧
      (∀ x, 0 < x → scriptJ α x * deriv y2 x - deriv (scriptJ α) x * y2 x = 1) ∧
      (∀ x, 0 < x → x ≤ δ →
        y2 x = scriptJ α x *
          (if 0 ≤ α then -(∫ u in x..δ, 1 / (scriptJ α u) ^ 2)
           else ∫ u in (0 : ℝ)..x, 1 / (scriptJ α u) ^ 2)) ∧
      (α < 0 → ∀ x, 0 ≤ x → x ≤ δ →
        IntervalIntegrable (fun u => 1 / (scriptJ α u) ^ 2) volume 0 x) := by
  have hg0_pos : 0 < besselCore α 0 := by
    rw [besselCore_zero]
    exact inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))
  have hcont_g : Continuous (fun x : ℝ => besselCore α (x ^ 2 / 4)) :=
    (continuous_besselCore hα).comp ((continuous_pow 2).div_const 4)
  have hval0 : (fun x : ℝ => besselCore α (x ^ 2 / 4)) 0 = besselCore α 0 := by norm_num
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ),
      besselCore α 0 / 2 < besselCore α (x ^ 2 / 4) ∧
      besselCore α (x ^ 2 / 4) < 2 * besselCore α 0 := by
    have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), besselCore α 0 / 2 < besselCore α (x ^ 2 / 4) :=
      hcont_g.continuousAt.eventually (by rw [hval0]; exact Ioi_mem_nhds (half_lt_self hg0_pos))
    have h2 : ∀ᶠ x in 𝓝 (0 : ℝ), besselCore α (x ^ 2 / 4) < 2 * besselCore α 0 :=
      hcont_g.continuousAt.eventually
        (by rw [hval0]; exact Iio_mem_nhds (by linarith : besselCore α 0 < 2 * besselCore α 0))
    exact h1.and h2
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  let δ : ℝ := min 1 (r / 2)
  have hδ_pos : 0 < δ := lt_min one_pos (half_pos hr_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hcore_bounds : ∀ x, 0 ≤ x → x ≤ δ →
      besselCore α 0 / 2 ≤ besselCore α (x ^ 2 / 4) ∧
      besselCore α (x ^ 2 / 4) ≤ 2 * besselCore α 0 := by
    intro x hx0 hxδ
    have hdist : dist x 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]
      calc x ≤ δ := hxδ
        _ ≤ r / 2 := min_le_right _ _
        _ < r := half_lt_self hr_pos
    exact ⟨le_of_lt (hr hdist).1, le_of_lt (hr hdist).2⟩
  let c₁ : ℝ := (2 : ℝ) ^ (-α) * (besselCore α 0 / 2)
  let c₂ : ℝ := (2 : ℝ) ^ (-α) * (2 * besselCore α 0)
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_pos : 0 < c₂ := by positivity
  have hJ_bounds : ∀ x, 0 < x → x ≤ δ →
      c₁ * x ^ (α + 1 / 2) ≤ scriptJ α x ∧ scriptJ α x ≤ c₂ * x ^ (α + 1 / 2) := by
    intro x hx0 hxδ
    rw [scriptJ_eq_core α hx0]
    have hcb := hcore_bounds x (le_of_lt hx0) hxδ
    have hxp : 0 < x ^ (α + 1 / 2) := Real.rpow_pos_of_pos hx0 _
    have h2p : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
    constructor
    · calc c₁ * x ^ (α + 1 / 2) = (2 : ℝ) ^ (-α) * x ^ (α + 1 / 2) * (besselCore α 0 / 2) := by
            dsimp only [c₁]; ring
        _ ≤ (2 : ℝ) ^ (-α) * x ^ (α + 1 / 2) * besselCore α (x ^ 2 / 4) := by gcongr; exact hcb.1
    · calc (2 : ℝ) ^ (-α) * x ^ (α + 1 / 2) * besselCore α (x ^ 2 / 4)
          ≤ (2 : ℝ) ^ (-α) * x ^ (α + 1 / 2) * (2 * besselCore α 0) := by gcongr; exact hcb.2
        _ = c₂ * x ^ (α + 1 / 2) := by dsimp only [c₂]; ring
  have hJ_pos : ∀ x, 0 < x → x ≤ δ → 0 < scriptJ α x := fun x hx0 hxδ =>
    lt_of_lt_of_le (mul_pos hc₁_pos (Real.rpow_pos_of_pos hx0 _)) (hJ_bounds x hx0 hxδ).1
  have hJ_cont_Ioc : ContinuousOn (fun u => 1 / (scriptJ α u) ^ 2) (Set.Ioc 0 δ) := by
    intro u hu
    have hdu : ContinuousAt (scriptJ α) u := (hasDerivAt_scriptJ hα hu.1).continuousAt
    exact (continuousAt_const.div (hdu.pow 2) (pow_ne_zero 2 (ne_of_gt (hJ_pos u hu.1 hu.2)))).continuousWithinAt
  have hinv_int_neg : α < 0 → ∀ x, 0 ≤ x → x ≤ δ →
      IntervalIntegrable (fun u => 1 / (scriptJ α u) ^ 2) volume 0 x := by
    intro hα_neg x hx0 hxδ
    have hrpow : IntervalIntegrable (fun u : ℝ => c₁ ^ (-2 : ℤ) * u ^ (-2 * α - 1)) volume 0 x :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -2 * α - 1)).const_mul _
    refine hrpow.mono_fun' ?_ ?_
    · rw [Set.uIoc_of_le hx0]
      exact (hJ_cont_Ioc.mono (Set.Ioc_subset_Ioc_right hxδ)).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      rw [Set.uIoc_of_le hx0] at hu
      have huδ : u ≤ δ := le_trans hu.2 hxδ
      rw [Real.norm_eq_abs, abs_of_pos (by positivity [hJ_pos u hu.1 huδ])]
      have hlo : c₁ * u ^ (α + 1 / 2) ≤ scriptJ α u := (hJ_bounds u hu.1 huδ).1
      have hsq : (c₁ * u ^ (α + 1 / 2)) ^ 2 ≤ (scriptJ α u) ^ 2 :=
        sq_le_sq' (by linarith [hJ_pos u hu.1 huδ, mul_pos hc₁_pos (Real.rpow_pos_of_pos hu.1 (α + 1 / 2))]) hlo
      calc 1 / (scriptJ α u) ^ 2 ≤ 1 / (c₁ * u ^ (α + 1 / 2)) ^ 2 := by
            gcongr; exact sq_pos_of_pos (mul_pos hc₁_pos (Real.rpow_pos_of_pos hu.1 _))
        _ = c₁ ^ (-2 : ℤ) * u ^ (-2 * α - 1) := by
            rw [mul_pow, ← Real.rpow_natCast (u ^ (α + 1 / 2)) 2, ← Real.rpow_mul (le_of_lt hu.1)]
            have hexp : (α + 1 / 2) * (2 : ℕ) = -(-2 * α - 1) := by norm_num; ring
            rw [hexp, Real.rpow_neg (le_of_lt hu.1), zpow_neg, zpow_two]
            field_simp [ne_of_gt hc₁_pos, ne_of_gt (Real.rpow_pos_of_pos hu.1 (-2 * α - 1))]
  let I : ℝ → ℝ := fun x =>
    if 0 ≤ α then -(∫ u in x..δ, 1 / (scriptJ α u) ^ 2) else ∫ u in (0 : ℝ)..x, 1 / (scriptJ α u) ^ 2
  have hI_split : ∀ x, 0 < x → x ≤ δ →
      ∃ c : ℝ, ∀ z ∈ Set.Icc (x / 2) δ, I z = c + ∫ u in (x / 2)..z, 1 / (scriptJ α u) ^ 2 := by
    intro x hx0 hxδ
    by_cases hα0 : 0 ≤ α
    · refine ⟨-(∫ u in (x / 2)..δ, 1 / (scriptJ α u) ^ 2), fun z hz => ?_⟩
      simp only [I, hα0, ↓reduceIte]
      have h1 : IntervalIntegrable (fun u => 1 / (scriptJ α u) ^ 2) volume (x / 2) z :=
        (hJ_cont_Ioc.mono fun u hu => ⟨lt_of_lt_of_le (half_pos hx0) hu.1, le_trans hu.2 hz.2⟩).intervalIntegrable_of_Icc hz.1
      have h2 : IntervalIntegrable (fun u => 1 / (scriptJ α u) ^ 2) volume z δ :=
        (hJ_cont_Ioc.mono fun u hu => ⟨lt_of_lt_of_le (lt_of_lt_of_le (half_pos hx0) hz.1) hu.1, hu.2⟩).intervalIntegrable_of_Icc hz.2
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    · push Not at hα0
      refine ⟨∫ u in (0 : ℝ)..(x / 2), 1 / (scriptJ α u) ^ 2, fun z hz => ?_⟩
      simp only [I, not_le.mpr hα0, ↓reduceIte]
      have h1 := hinv_int_neg hα0 (x / 2) (le_of_lt (half_pos hx0)) (le_trans (half_le_self (le_of_lt hx0)) hxδ)
      have h2 : IntervalIntegrable (fun u => 1 / (scriptJ α u) ^ 2) volume (x / 2) z :=
        (hJ_cont_Ioc.mono fun u hu => ⟨lt_of_lt_of_le (half_pos hx0) hu.1, le_trans hu.2 hz.2⟩).intervalIntegrable_of_Icc hz.1
      exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hI_deriv_open : ∀ x, 0 < x → x < δ → HasDerivAt I (1 / (scriptJ α x) ^ 2) x := by
    intro x hx0 hxδ
    obtain ⟨c, hc⟩ := hI_split x hx0 (le_of_lt hxδ)
    have hcont_sub : ContinuousOn (fun u => 1 / (scriptJ α u) ^ 2) (Set.Ioo (x / 2) δ) :=
      hJ_cont_Ioc.mono fun u hu => ⟨lt_trans (half_pos hx0) hu.1, le_of_lt hu.2⟩
    have h1 : HasDerivAt (fun z => c + ∫ u in (x / 2)..z, 1 / (scriptJ α u) ^ 2)
        (1 / (scriptJ α x) ^ 2) x := by
      have h := intervalIntegral.integral_hasDerivAt_right
        ((hJ_cont_Ioc.mono fun u hu => ⟨lt_of_lt_of_le (half_pos hx0) hu.1, le_trans hu.2 (le_of_lt hxδ)⟩).intervalIntegrable_of_Icc (half_le_self (le_of_lt hx0)))
        (hcont_sub.stronglyMeasurableAtFilter isOpen_Ioo x ⟨half_lt_self hx0, hxδ⟩)
        (hcont_sub.continuousAt (Ioo_mem_nhds (half_lt_self hx0) hxδ))
      simpa using h.const_add c
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds (half_lt_self hx0) hxδ] with z hz
    exact hc z hz
  have hI_deriv_left : HasDerivWithinAt I (1 / (scriptJ α δ) ^ 2) (Set.Iic δ) δ := by
    obtain ⟨c, hc⟩ := hI_split δ hδ_pos (le_refl _)
    have hcont_sub : ContinuousOn (fun u => 1 / (scriptJ α u) ^ 2) (Set.Icc (δ / 2) δ) :=
      hJ_cont_Ioc.mono fun u hu => ⟨lt_of_lt_of_le (half_pos hδ_pos) hu.1, hu.2⟩
    have h1 : HasDerivWithinAt (fun z => c + ∫ u in (δ / 2)..z, 1 / (scriptJ α u) ^ 2)
        (1 / (scriptJ α δ) ^ 2) (Set.Iic δ) δ := by
      have h := intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Iic δ) (t := Set.Iic δ)
        (hcont_sub.intervalIntegrable_of_Icc (half_le_self (le_of_lt hδ_pos)))
        ⟨Set.Icc (δ / 2) δ, Icc_mem_nhdsLE (half_lt_self hδ_pos),
          hcont_sub.aestronglyMeasurable measurableSet_Icc⟩
        ((hcont_sub δ ⟨half_le_self (le_of_lt hδ_pos), le_refl _⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLE (half_lt_self hδ_pos)))
      simpa using h.const_add c
    have hmem : Set.Icc (δ / 2) δ ∈ 𝓝[≤] δ := Icc_mem_nhdsLE (half_lt_self hδ_pos)
    exact (h1.mono Set.Icc_subset_Iic_self).congr hc (hc δ ⟨half_le_self (le_of_lt hδ_pos), le_refl _⟩)
      |>.mono_of_mem_nhdsWithin hmem
  let y2s : ℝ → ℝ := fun x => scriptJ α x * I x
  let v2s : ℝ → ℝ := fun x => deriv (scriptJ α) x * I x + 1 / scriptJ α x
  have hy2s_open : ∀ x, 0 < x → x < δ → HasDerivAt y2s (v2s x) x := by
    intro x hx0 hxδ
    have hJ := hasDerivAt_scriptJ hα hx0
    have hJ' : HasDerivAt (scriptJ α) (deriv (scriptJ α) x) x := by rwa [← hJ.deriv] at hJ
    have hprod := hJ'.fun_mul (hI_deriv_open x hx0 hxδ)
    have hv : deriv (scriptJ α) x * I x + scriptJ α x * (1 / (scriptJ α x) ^ 2) = v2s x := by
      dsimp only [v2s]; have hne : scriptJ α x ≠ 0 := ne_of_gt (hJ_pos x hx0 (le_of_lt hxδ)); field_simp [hne]
    rw [hv] at hprod; exact hprod
  have hy2s_left : HasDerivWithinAt y2s (v2s δ) (Set.Iic δ) δ := by
    have hJ := hasDerivAt_scriptJ hα hδ_pos
    have hJ' : HasDerivWithinAt (scriptJ α) (deriv (scriptJ α) δ) (Set.Iic δ) δ := by
      rw [hJ.deriv]; exact hJ.hasDerivWithinAt
    have hprod := hJ'.fun_mul hI_deriv_left
    have hv : deriv (scriptJ α) δ * I δ + scriptJ α δ * (1 / (scriptJ α δ) ^ 2) = v2s δ := by
      dsimp only [v2s]; have hne : scriptJ α δ ≠ 0 := ne_of_gt (hJ_pos δ hδ_pos (le_refl _)); field_simp [hne]
    rw [hv] at hprod; exact hprod
  have hv2s_open : ∀ x, 0 < x → x < δ → HasDerivAt v2s (-(1 - (α ^ 2 - 1 / 4) / x ^ 2) * y2s x) x := by
    intro x hx0 hxδ
    have hJ := hasDerivAt_scriptJ hα hx0
    have hJ1 : HasDerivAt (scriptJ α) (deriv (scriptJ α) x) x := by rwa [← hJ.deriv] at hJ
    have hJ2 := hasDerivAt_deriv_scriptJ hα hx0
    have hne : scriptJ α x ≠ 0 := ne_of_gt (hJ_pos x hx0 (le_of_lt hxδ))
    have hsum := (hJ2.fun_mul (hI_deriv_open x hx0 hxδ)).fun_add ((hasDerivAt_const x (1 : ℝ)).fun_div hJ1 hne)
    have hv :
        -(1 - (α ^ 2 - 1 / 4) / x ^ 2) * scriptJ α x * I x +
          deriv (scriptJ α) x * (1 / (scriptJ α x) ^ 2) +
          (0 * scriptJ α x - 1 * deriv (scriptJ α) x) / (scriptJ α x) ^ 2 =
        -(1 - (α ^ 2 - 1 / 4) / x ^ 2) * y2s x := by
      dsimp only [y2s]; field_simp [hne]; ring
    rw [hv] at hsum; exact hsum
  have hv2s_left : HasDerivWithinAt v2s (-(1 - (α ^ 2 - 1 / 4) / δ ^ 2) * y2s δ) (Set.Iic δ) δ := by
    have hJ := hasDerivAt_scriptJ hα hδ_pos
    have hJ1 : HasDerivWithinAt (scriptJ α) (deriv (scriptJ α) δ) (Set.Iic δ) δ := by
      rw [hJ.deriv]; exact hJ.hasDerivWithinAt
    have hJ2 : HasDerivWithinAt (deriv (scriptJ α))
        (-(1 - (α ^ 2 - 1 / 4) / δ ^ 2) * scriptJ α δ) (Set.Iic δ) δ :=
      (hasDerivAt_deriv_scriptJ hα hδ_pos).hasDerivWithinAt
    have hne : scriptJ α δ ≠ 0 := ne_of_gt (hJ_pos δ hδ_pos (le_refl _))
    have hsum := (hJ2.fun_mul hI_deriv_left).fun_add ((hasDerivWithinAt_const δ (Set.Iic δ) (1 : ℝ)).fun_div hJ1 hne)
    have hv :
        -(1 - (α ^ 2 - 1 / 4) / δ ^ 2) * scriptJ α δ * I δ +
          deriv (scriptJ α) δ * (1 / (scriptJ α δ) ^ 2) +
          (0 * scriptJ α δ - 1 * deriv (scriptJ α) δ) / (scriptJ α δ) ^ 2 =
        -(1 - (α ^ 2 - 1 / 4) / δ ^ 2) * y2s δ := by
      dsimp only [y2s]; field_simp [hne]; ring
    rw [hv] at hsum; exact hsum
  -- Extend from δ to [δ, ∞)
  let aPot : ℝ → ℝ := fun x => -(1 - (α ^ 2 - 1 / 4) / x ^ 2)
  have haPot_cont : ContinuousOn aPot (Set.Ici δ) := by
    intro x hx
    have hxne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hδ_pos hx)
    exact (continuousAt_const.sub (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hxne))).neg.continuousWithinAt
  have haPot_bd : ∀ x, δ ≤ x → |aPot x| ≤ 1 + |α ^ 2 - 1 / 4| / δ ^ 2 := by
    intro x hx
    dsimp only [aPot]
    rw [abs_neg]
    have hxpos : 0 < x := lt_of_lt_of_le hδ_pos hx
    have hsq : δ ^ 2 ≤ x ^ 2 := by nlinarith
    calc |1 - (α ^ 2 - 1 / 4) / x ^ 2|
        ≤ |1| + |(α ^ 2 - 1 / 4) / x ^ 2| := abs_sub _ _
      _ = 1 + |α ^ 2 - 1 / 4| / x ^ 2 := by rw [abs_one, abs_div, abs_of_pos (sq_pos_of_pos hxpos)]
      _ ≤ 1 + |α ^ 2 - 1 / 4| / δ ^ 2 := by gcongr
  obtain ⟨yL, vL, hyL0, hvL0, _, _, hyL_dw0, hvL_dw0, hyL_d, hvL_d⟩ :=
    exists_global_lin_ode aPot δ (y2s δ) (v2s δ) haPot_cont haPot_bd
  let y2 : ℝ → ℝ := fun x => if x ≤ δ then y2s x else yL x
  let v2 : ℝ → ℝ := fun x => if x ≤ δ then v2s x else vL x
  have hy2_deriv : ∀ x, 0 < x → HasDerivAt y2 (v2 x) x := by
    intro x hx
    rcases lt_trichotomy x δ with hlt | heq | hgt
    · have hEq : y2 =ᶠ[𝓝 x] y2s := by
        filter_upwards [Iio_mem_nhds hlt] with z hz; exact if_pos (le_of_lt hz)
      rw [hEq.hasDerivAt_iff]
      simpa [v2, le_of_lt hlt] using hy2s_open x hx hlt
    · subst heq
      have hleft : HasDerivWithinAt y2 (v2s δ) (Set.Iic δ) δ :=
        hy2s_left.congr (fun z hz => if_pos hz) (if_pos (le_refl _))
      have hright : HasDerivWithinAt y2 (v2s δ) (Set.Ici δ) δ := by
        refine hyL_dw0.congr (fun z hz => ?_) (by simp [y2, hyL0])
        by_cases hzd : z = δ
        · subst hzd; simp [y2, hyL0]
        · exact if_neg (not_le.mpr (lt_of_le_of_ne hz (Ne.symm hzd)))
      have hboth := hleft.union hright
      rw [Set.Iic_union_Ici] at hboth
      simpa [v2] using hboth.hasDerivAt Filter.univ_mem
    · have hEq : y2 =ᶠ[𝓝 x] yL := by
        filter_upwards [Ioi_mem_nhds hgt] with z hz; exact if_neg (not_le.mpr hz)
      rw [hEq.hasDerivAt_iff]
      simpa [v2, not_le.mpr hgt] using hyL_d x hgt
  have hv2_deriv : ∀ x, 0 < x → HasDerivAt v2 (aPot x * y2 x) x := by
    intro x hx
    rcases lt_trichotomy x δ with hlt | heq | hgt
    · have hEq : v2 =ᶠ[𝓝 x] v2s := by
        filter_upwards [Iio_mem_nhds hlt] with z hz; exact if_pos (le_of_lt hz)
      rw [hEq.hasDerivAt_iff]
      simpa [aPot, y2, le_of_lt hlt] using hv2s_open x hx hlt
    · subst heq
      have hleft : HasDerivWithinAt v2 (aPot δ * y2s δ) (Set.Iic δ) δ :=
        hv2s_left.congr (fun z hz => if_pos hz) (if_pos (le_refl _))
      have hright : HasDerivWithinAt v2 (aPot δ * y2s δ) (Set.Ici δ) δ := by
        refine hvL_dw0.congr (fun z hz => ?_) (by simp [v2, hvL0])
        by_cases hzd : z = δ
        · subst hzd; simp [v2, hvL0]
        · exact if_neg (not_le.mpr (lt_of_le_of_ne hz (Ne.symm hzd)))
      have hboth := hleft.union hright
      rw [Set.Iic_union_Ici] at hboth
      simpa [y2] using hboth.hasDerivAt Filter.univ_mem
    · have hEq : v2 =ᶠ[𝓝 x] vL := by
        filter_upwards [Ioi_mem_nhds hgt] with z hz; exact if_neg (not_le.mpr hz)
      rw [hEq.hasDerivAt_iff]
      simpa [y2, not_le.mpr hgt] using hvL_d x hgt
  have hy2_ode : ∀ x, 0 < x → HasDerivAt (deriv y2) (-(1 - (α ^ 2 - 1 / 4) / x ^ 2) * y2 x) x := by
    intro x hx
    have hEq : deriv y2 =ᶠ[𝓝 x] v2 := by
      filter_upwards [Ioi_mem_nhds hx] with z hz; exact (hy2_deriv z hz).deriv
    rw [hEq.hasDerivAt_iff]
    exact hv2_deriv x hx
  have hW : ∀ x, 0 < x → scriptJ α x * deriv y2 x - deriv (scriptJ α) x * y2 x = 1 := by
    let W : ℝ → ℝ := fun x => scriptJ α x * deriv y2 x - deriv (scriptJ α) x * y2 x
    have hW_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt W 0 x := by
      intro x hx
      have hJ1 := hasDerivAt_scriptJ hα hx
      have hJ1' : HasDerivAt (scriptJ α) (deriv (scriptJ α) x) x := by rwa [← hJ1.deriv] at hJ1
      have hJ2 := hasDerivAt_deriv_scriptJ hα hx
      have hy1 : HasDerivAt y2 (deriv y2 x) x := by
        have h := hy2_deriv x hx; rwa [← h.deriv] at h
      have hy2 := hy2_ode x hx
      have hsub := (hJ1'.fun_mul hy2).fun_sub (hJ2.fun_mul hy1)
      have hv :
          deriv (scriptJ α) x * deriv y2 x +
            scriptJ α x * (-(1 - (α ^ 2 - 1 / 4) / x ^ 2) * y2 x) -
            (-(1 - (α ^ 2 - 1 / 4) / x ^ 2) * scriptJ α x * y2 x +
              deriv (scriptJ α) x * deriv y2 x) = 0 := by ring
      rw [hv] at hsub; exact hsub
    have hW_const : ∀ x ∈ Set.Ioi (0 : ℝ), W x = W δ := fun x hx =>
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun z hz => (hW_deriv z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (hW_deriv z hz).deriv) hx hδ_pos
    have hWδ : W δ = 1 := by
      dsimp only [W]
      rw [(hy2_deriv δ hδ_pos).deriv]
      simp only [y2, v2, le_refl, ↓reduceIte, y2s, v2s]
      have hne : scriptJ α δ ≠ 0 := ne_of_gt (hJ_pos δ hδ_pos (le_refl _))
      field_simp [hne]; ring
    intro x hx
    exact (hW_const x hx).trans hWδ
  refine ⟨δ, c₁, c₂, y2, hδ_pos, hδ_le1, hc₁_pos, hc₂_pos, hJ_bounds,
    fun x hx => by have h := hy2_deriv x hx; rwa [← h.deriv] at h,
    hy2_ode, hW, fun x _ hxδ => if_pos hxδ, hinv_int_neg⟩

/-- Existence of the second Bessel-Liouville solution `y₂` with unit Wronskian `W(J~_α, y₂) = 1`
and exact small/large-argument bounds for all `α > -1`. -/
lemma exists_bessel_second_sol {α : ℝ} (hα : -1 < α) :
    ∃ (δ : ℝ) (y2 : ℝ → ℝ) (C_J C_Y C_G C_d : ℝ),
      0 < δ ∧ δ ≤ 1 ∧ 0 < C_J ∧ 0 < C_Y ∧ 0 < C_G ∧ 0 < C_d ∧
      (∀ x, 0 < x → HasDerivAt y2 (deriv y2 x) x) ∧
      (∀ x, 0 < x → HasDerivAt (deriv y2) (-(1 - (α ^ 2 - 1 / 4) / x ^ 2) * y2 x) x) ∧
      (∀ x, 0 < x → scriptJ α x * deriv y2 x - deriv (scriptJ α) x * y2 x = 1) ∧
      (∀ x, δ ≤ x → |y2 x| ≤ C_Y) ∧
      (∀ x, 0 < x → x ≤ δ → |y2 x| ≤ C_Y * x ^ (-(if α = 0 then (1 / 2 : ℝ) else |α|) + 1 / 2)) ∧
      (∀ x, 0 < x → x ≤ δ → |y2 x| ≤ C_Y * x ^ (if α = 0 then (0 : ℝ) else -α + 1 / 2)) ∧
      (∀ x, 0 < x → x ≤ δ → |deriv y2 x| ≤ C_d * x ^ (if α = 0 then (-1 : ℝ) else -α - 1 / 2)) ∧
      (∀ x y, 0 < x → x ≤ y → y ≤ δ →
        |scriptJ α x * y2 y - scriptJ α y * y2 x| ≤
          C_G * y ^ ((if α = 0 then (1 / 2 : ℝ) else |α|) + 1 / 2) *
            x ^ (-(if α = 0 then (1 / 2 : ℝ) else |α|) + 1 / 2)) ∧
      (∀ x, 0 < x → |scriptJ α x| ≤ C_J * (x / (1 + x)) ^ (α + 1 / 2)) ∧
      (∀ x, 0 < x → x ≤ δ → |scriptJ α x| ≤ C_J * x ^ (α + 1 / 2)) ∧
      (∀ x, 0 < x → x ≤ δ → |deriv (scriptJ α) x| ≤ C_J * x ^ (α - 1 / 2)) := by
  obtain ⟨δ, c₁, c₂, y2, hδ_pos, hδ_le1, hc₁_pos, hc₂_pos, hJ_bounds, hy2_d1, hy2_ode, hW,
    hy2_small, hinv_int_neg⟩ := exists_bessel_second_sol_core hα
  have hJ_pos : ∀ x, 0 < x → x ≤ δ → 0 < scriptJ α x := fun x hx0 hxδ =>
    lt_of_lt_of_le (mul_pos hc₁_pos (Real.rpow_pos_of_pos hx0 _)) (hJ_bounds x hx0 hxδ).1
  have hJ_cont_Ioc : ContinuousOn (fun u => 1 / (scriptJ α u) ^ 2) (Set.Ioc 0 δ) := by
    intro u hu
    have hdu : ContinuousAt (scriptJ α) u := (hasDerivAt_scriptJ hα hu.1).continuousAt
    exact (continuousAt_const.div (hdu.pow 2) (pow_ne_zero 2 (ne_of_gt (hJ_pos u hu.1 hu.2)))).continuousWithinAt
  obtain ⟨C_Y0, hC_Y0_pos, hC_Y0⟩ := bessel_energy_bound α hy2_d1 hy2_ode hδ_pos
  obtain ⟨C_J0, hC_J0_pos, hC_J0⟩ := scriptJ_bound hα
  obtain ⟨C_J1, hC_J1_pos, hC_J1⟩ := scriptJ_bound (by linarith : -1 < α + 1)
  let C_J : ℝ := max (max C_J0 c₂) ((|α + 1 / 2| * c₂ + C_J1 * (2 : ℝ) ^ |α + 3 / 2|) + 1)
  have hC_J_pos : 0 < C_J := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hJ_small_bd : ∀ x, 0 < x → x ≤ δ → |scriptJ α x| ≤ C_J * x ^ (α + 1 / 2) := by
    intro x hx0 hxδ
    rw [abs_of_pos (hJ_pos x hx0 hxδ)]
    calc scriptJ α x ≤ c₂ * x ^ (α + 1 / 2) := (hJ_bounds x hx0 hxδ).2
      _ ≤ C_J * x ^ (α + 1 / 2) := by gcongr; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hJd_small_bd : ∀ x, 0 < x → x ≤ δ → |deriv (scriptJ α) x| ≤ C_J * x ^ (α - 1 / 2) := by
    intro x hx0 hxδ
    rw [(hasDerivAt_scriptJ hα hx0).deriv]
    have hx1 : x ≤ 1 := le_trans hxδ hδ_le1
    have h1 : |((α + 1 / 2) / x) * scriptJ α x| ≤ |α + 1 / 2| * c₂ * x ^ (α - 1 / 2) := by
      rw [abs_mul, abs_div, abs_of_pos hx0, abs_of_pos (hJ_pos x hx0 hxδ)]
      have hdiv : x ^ (α + 1 / 2) / x = x ^ (α - 1 / 2) := by
        rw [← Real.rpow_sub_one (ne_of_gt hx0)]; congr 1; ring
      calc |α + 1 / 2| / x * scriptJ α x
          ≤ |α + 1 / 2| / x * (c₂ * x ^ (α + 1 / 2)) := by gcongr; exact (hJ_bounds x hx0 hxδ).2
        _ = |α + 1 / 2| * c₂ * (x ^ (α + 1 / 2) / x) := by ring
        _ = |α + 1 / 2| * c₂ * x ^ (α - 1 / 2) := by rw [hdiv]
    have h2 : |scriptJ (α + 1) x| ≤ C_J1 * (2 : ℝ) ^ |α + 3 / 2| * x ^ (α - 1 / 2) := by
      have hbd := hC_J1 x hx0
      have h1x : 1 ≤ 1 + x := by linarith
      have hexp : α + 1 + 1 / 2 = α + 3 / 2 := by ring
      rw [hexp] at hbd
      have hfrac : (x / (1 + x)) ^ (α + 3 / 2) ≤ x ^ (α + 3 / 2) := by
        rw [Real.div_rpow (le_of_lt hx0) (by linarith)]
        exact div_le_self (le_of_lt (Real.rpow_pos_of_pos hx0 _)) (Real.one_le_rpow h1x (by linarith))
      have hxpow : x ^ (α + 3 / 2) ≤ x ^ (α - 1 / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)
      have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ |α + 3 / 2| := Real.one_le_rpow (by norm_num) (abs_nonneg _)
      calc |scriptJ (α + 1) x| ≤ C_J1 * (x / (1 + x)) ^ (α + 3 / 2) := hbd
        _ ≤ C_J1 * x ^ (α + 3 / 2) := by gcongr
        _ ≤ C_J1 * x ^ (α - 1 / 2) := by gcongr
        _ = C_J1 * 1 * x ^ (α - 1 / 2) := by ring
        _ ≤ C_J1 * (2 : ℝ) ^ |α + 3 / 2| * x ^ (α - 1 / 2) := by gcongr
    calc |((α + 1 / 2) / x) * scriptJ α x - scriptJ (α + 1) x|
        ≤ |((α + 1 / 2) / x) * scriptJ α x| + |scriptJ (α + 1) x| := abs_sub _ _
      _ ≤ |α + 1 / 2| * c₂ * x ^ (α - 1 / 2) + C_J1 * (2 : ℝ) ^ |α + 3 / 2| * x ^ (α - 1 / 2) :=
          add_le_add h1 h2
      _ = (|α + 1 / 2| * c₂ + C_J1 * (2 : ℝ) ^ |α + 3 / 2|) * x ^ (α - 1 / 2) := by ring
      _ ≤ C_J * x ^ (α - 1 / 2) := by
          gcongr
          calc |α + 1 / 2| * c₂ + C_J1 * (2 : ℝ) ^ |α + 3 / 2|
              ≤ (|α + 1 / 2| * c₂ + C_J1 * (2 : ℝ) ^ |α + 3 / 2|) + 1 := by linarith
            _ ≤ C_J := le_max_right _ _
  have hinv_le : ∀ u, 0 < u → u ≤ δ → 1 / (scriptJ α u) ^ 2 ≤ c₁ ^ (-2 : ℤ) * u ^ (-2 * α - 1) := by
    intro u hu0 huδ
    have hlo : c₁ * u ^ (α + 1 / 2) ≤ scriptJ α u := (hJ_bounds u hu0 huδ).1
    have hsq : (c₁ * u ^ (α + 1 / 2)) ^ 2 ≤ (scriptJ α u) ^ 2 :=
      sq_le_sq' (by linarith [hJ_pos u hu0 huδ, mul_pos hc₁_pos (Real.rpow_pos_of_pos hu0 (α + 1 / 2))]) hlo
    calc 1 / (scriptJ α u) ^ 2 ≤ 1 / (c₁ * u ^ (α + 1 / 2)) ^ 2 := by gcongr
      _ = c₁ ^ (-2 : ℤ) * u ^ (-2 * α - 1) := by
          rw [mul_pow, ← Real.rpow_natCast (u ^ (α + 1 / 2)) 2, ← Real.rpow_mul (le_of_lt hu0)]
          have hexp : (α + 1 / 2) * (2 : ℕ) = -(-2 * α - 1) := by norm_num; ring
          rw [hexp, Real.rpow_neg (le_of_lt hu0), zpow_neg, zpow_two]
          field_simp [ne_of_gt hc₁_pos, ne_of_gt (Real.rpow_pos_of_pos hu0 (-2 * α - 1))]
  have hint_xy : ∀ x y, 0 < x → x ≤ y → y ≤ δ →
      0 ≤ ∫ u in x..y, 1 / (scriptJ α u) ^ 2 ∧
      ∫ u in x..y, 1 / (scriptJ α u) ^ 2 ≤ c₁ ^ (-2 : ℤ) * ∫ u in x..y, u ^ (-2 * α - 1) := by
    intro x y hx0 hxy hyδ
    have hcont1 : ContinuousOn (fun u => 1 / (scriptJ α u) ^ 2) (Set.Icc x y) :=
      hJ_cont_Ioc.mono fun u hu => ⟨lt_of_lt_of_le hx0 hu.1, le_trans hu.2 hyδ⟩
    have hcont2 : ContinuousOn (fun u : ℝ => u ^ (-2 * α - 1)) (Set.Icc x y) :=
      fun u hu => (Real.continuousAt_rpow_const u (-2 * α - 1)
        (Or.inl (ne_of_gt (lt_of_lt_of_le hx0 hu.1)))).continuousWithinAt
    constructor
    · exact intervalIntegral.integral_nonneg hxy fun u hu =>
        le_of_lt (by positivity [hJ_pos u (lt_of_lt_of_le hx0 hu.1) (le_trans hu.2 hyδ)])
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hxy (hcont1.intervalIntegrable_of_Icc hxy)
        ((hcont2.intervalIntegrable_of_Icc hxy).const_mul _) fun u hu =>
          hinv_le u (lt_of_lt_of_le hx0 hu.1) (le_trans hu.2 hyδ)
  have hlog_le : ∀ t : ℝ, 0 < t → Real.log t ≤ 2 * Real.sqrt t := by
    intro t ht
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)
    have h2 : Real.log t = 2 * Real.log (Real.sqrt t) := by rw [Real.log_sqrt (le_of_lt ht)]; ring
    linarith
  let p : ℝ := if α = 0 then (1 / 2 : ℝ) else |α|
  let K_int : ℝ := if α = 0 then 2 * c₁ ^ (-2 : ℤ) else c₁ ^ (-2 : ℤ) / (2 * |α|)
  have hK_int_pos : 0 < K_int := by
    dsimp only [K_int]
    split_ifs with h0
    · positivity
    · exact div_pos (zpow_pos hc₁_pos _) (mul_pos two_pos (abs_pos.mpr h0))
  have hG_small_aux : ∀ x y, 0 < x → x ≤ y → y ≤ δ →
      scriptJ α x * scriptJ α y * ∫ u in x..y, 1 / (scriptJ α u) ^ 2 ≤
        c₂ ^ 2 * K_int * y ^ (p + 1 / 2) * x ^ (-p + 1 / 2) := by
    intro x y hx0 hxy hyδ
    have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
    have hxδ : x ≤ δ := le_trans hxy hyδ
    have hJxy : scriptJ α x * scriptJ α y ≤ c₂ ^ 2 * x ^ (α + 1 / 2) * y ^ (α + 1 / 2) := by
      calc scriptJ α x * scriptJ α y
          ≤ (c₂ * x ^ (α + 1 / 2)) * (c₂ * y ^ (α + 1 / 2)) :=
            mul_le_mul (hJ_bounds x hx0 hxδ).2 (hJ_bounds y hy0 hyδ).2 (le_of_lt (hJ_pos y hy0 hyδ)) (by positivity)
        _ = c₂ ^ 2 * x ^ (α + 1 / 2) * y ^ (α + 1 / 2) := by ring
    have hint := hint_xy x y hx0 hxy hyδ
    rcases lt_trichotomy α 0 with hα_neg | hα_zero | hα_pos
    · have hne : α ≠ 0 := ne_of_lt hα_neg
      have hp_eq : p = -α := by simp [p, hne, abs_of_neg hα_neg]
      have hK_eq : K_int = c₁ ^ (-2 : ℤ) / (-2 * α) := by
        simp only [K_int, hne, ↓reduceIte, abs_of_neg hα_neg]; ring
      have hrint : ∫ u in x..y, u ^ (-2 * α - 1) = (y ^ (-2 * α) - x ^ (-2 * α)) / (-2 * α) := by
        have hexp : -2 * α - 1 + 1 = -2 * α := by ring
        rw [integral_rpow (Or.inl (by linarith)), hexp]
      have hrle : ∫ u in x..y, u ^ (-2 * α - 1) ≤ y ^ (-2 * α) / (-2 * α) := by
        rw [hrint]; have := Real.rpow_pos_of_pos hx0 (-2 * α)
        rw [div_le_div_iff_of_pos_right (by linarith : 0 < -2 * α)]; linarith
      calc scriptJ α x * scriptJ α y * ∫ u in x..y, 1 / (scriptJ α u) ^ 2
          ≤ (c₂ ^ 2 * x ^ (α + 1 / 2) * y ^ (α + 1 / 2)) * (c₁ ^ (-2 : ℤ) * (y ^ (-2 * α) / (-2 * α))) :=
            mul_le_mul hJxy (le_trans hint.2 (mul_le_mul_of_nonneg_left hrle (by positivity))) hint.1 (by positivity)
        _ = c₂ ^ 2 * (c₁ ^ (-2 : ℤ) / (-2 * α)) * (y ^ (α + 1 / 2) * y ^ (-2 * α)) * x ^ (α + 1 / 2) := by ring
        _ = c₂ ^ 2 * K_int * y ^ (p + 1 / 2) * x ^ (-p + 1 / 2) := by
            rw [← Real.rpow_add hy0, hK_eq, hp_eq]
            have h1 : α + 1 / 2 + -2 * α = -α + 1 / 2 := by ring
            have h2 : α + 1 / 2 = - -α + 1 / 2 := by ring
            rw [h1, h2]
    · subst hα_zero
      have hp_eq : p = 1 / 2 := by simp [p]
      have hK_eq : K_int = 2 * c₁ ^ (-2 : ℤ) := by simp [K_int]
      have hrint : ∫ u in x..y, u ^ (-2 * (0 : ℝ) - 1) = Real.log (y / x) := by
        have hrew : (fun u : ℝ => u ^ (-2 * (0 : ℝ) - 1)) = fun u => u⁻¹ := by
          ext u; simp [Real.rpow_neg_one]
        rw [hrew, integral_inv_of_pos hx0 hy0]
      have hrle : ∫ u in x..y, u ^ (-2 * (0 : ℝ) - 1) ≤ 2 * (y ^ (1 / 2 : ℝ) / x ^ (1 / 2 : ℝ)) := by
        rw [hrint]
        calc Real.log (y / x) ≤ 2 * Real.sqrt (y / x) := hlog_le (y / x) (div_pos hy0 hx0)
          _ = 2 * (y ^ (1 / 2 : ℝ) / x ^ (1 / 2 : ℝ)) := by
              rw [Real.sqrt_eq_rpow, Real.div_rpow (le_of_lt hy0) (le_of_lt hx0)]
      calc scriptJ 0 x * scriptJ 0 y * ∫ u in x..y, 1 / (scriptJ 0 u) ^ 2
          ≤ (c₂ ^ 2 * x ^ ((0 : ℝ) + 1 / 2) * y ^ ((0 : ℝ) + 1 / 2)) *
              (c₁ ^ (-2 : ℤ) * (2 * (y ^ (1 / 2 : ℝ) / x ^ (1 / 2 : ℝ)))) :=
            mul_le_mul hJxy (le_trans hint.2 (mul_le_mul_of_nonneg_left hrle (by positivity))) hint.1 (by positivity)
        _ = c₂ ^ 2 * (2 * c₁ ^ (-2 : ℤ)) * (y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ)) *
              (x ^ (1 / 2 : ℝ) / x ^ (1 / 2 : ℝ)) := by simp only [zero_add]; ring
        _ = c₂ ^ 2 * K_int * y ^ (p + 1 / 2) * x ^ (-p + 1 / 2) := by
            rw [← Real.rpow_add hy0, div_self (ne_of_gt (Real.rpow_pos_of_pos hx0 _)), hK_eq, hp_eq]
            norm_num
    · have hne : α ≠ 0 := ne_of_gt hα_pos
      have hp_eq : p = α := by simp [p, hne, abs_of_pos hα_pos]
      have hK_eq : K_int = c₁ ^ (-2 : ℤ) / (2 * α) := by simp [K_int, hne, abs_of_pos hα_pos]
      have h0not : (0 : ℝ) ∉ Set.uIcc x y := by
        rw [Set.uIcc_of_le hxy]; intro h0; linarith [h0.1]
      have hrint : ∫ u in x..y, u ^ (-2 * α - 1) = (x ^ (-2 * α) - y ^ (-2 * α)) / (2 * α) := by
        rw [integral_rpow (Or.inr ⟨by linarith, h0not⟩)]
        have : -2 * α - 1 + 1 = -2 * α := by ring
        rw [this]; ring
      have hrle : ∫ u in x..y, u ^ (-2 * α - 1) ≤ x ^ (-2 * α) / (2 * α) := by
        rw [hrint]; have := Real.rpow_pos_of_pos hy0 (-2 * α)
        rw [div_le_div_iff_of_pos_right (by linarith : 0 < 2 * α)]; linarith
      calc scriptJ α x * scriptJ α y * ∫ u in x..y, 1 / (scriptJ α u) ^ 2
          ≤ (c₂ ^ 2 * x ^ (α + 1 / 2) * y ^ (α + 1 / 2)) * (c₁ ^ (-2 : ℤ) * (x ^ (-2 * α) / (2 * α))) :=
            mul_le_mul hJxy (le_trans hint.2 (mul_le_mul_of_nonneg_left hrle (by positivity))) hint.1 (by positivity)
        _ = c₂ ^ 2 * (c₁ ^ (-2 : ℤ) / (2 * α)) * y ^ (α + 1 / 2) * (x ^ (α + 1 / 2) * x ^ (-2 * α)) := by ring
        _ = c₂ ^ 2 * K_int * y ^ (p + 1 / 2) * x ^ (-p + 1 / 2) := by
            rw [← Real.rpow_add hx0, hK_eq, hp_eq]
            have h1 : α + 1 / 2 + -2 * α = -α + 1 / 2 := by ring
            rw [h1]
  let C_Y_small : ℝ := c₂ * K_int * max 1 (δ ^ (1 / 2 : ℝ))
  have hY_small_exact : ∀ x, 0 < x → x ≤ δ →
      |y2 x| ≤ C_Y_small * x ^ (if α = 0 then (0 : ℝ) else -α + 1 / 2) := by
    intro x hx0 hxδ
    rw [hy2_small x hx0 hxδ, abs_mul, abs_of_pos (hJ_pos x hx0 hxδ)]
    rcases lt_trichotomy α 0 with hα_neg | hα_zero | hα_pos
    · have hne : α ≠ 0 := ne_of_lt hα_neg
      simp only [hne, ↓reduceIte, not_le.mpr hα_neg]
      have hint0 := hinv_int_neg hα_neg x (le_of_lt hx0) hxδ
      have hI_nonneg : 0 ≤ ∫ u in (0 : ℝ)..x, 1 / (scriptJ α u) ^ 2 := by
        refine intervalIntegral.integral_nonneg (le_of_lt hx0) fun u hu => ?_
        by_cases hu0 : u = 0
        · subst hu0; simp [scriptJ, besselJ]
        · exact le_of_lt (by positivity [hJ_pos u (lt_of_le_of_ne hu.1 (Ne.symm hu0)) (le_trans hu.2 hxδ)])
      have hI_le : ∫ u in (0 : ℝ)..x, 1 / (scriptJ α u) ^ 2 ≤ c₁ ^ (-2 : ℤ) * (x ^ (-2 * α) / (-2 * α)) := by
        have hrpow : IntervalIntegrable (fun u : ℝ => c₁ ^ (-2 : ℤ) * u ^ (-2 * α - 1)) volume 0 x :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -2 * α - 1)).const_mul _
        have hle : ∫ u in (0 : ℝ)..x, 1 / (scriptJ α u) ^ 2 ≤
            ∫ u in (0 : ℝ)..x, c₁ ^ (-2 : ℤ) * u ^ (-2 * α - 1) := by
          refine intervalIntegral.integral_mono_ae_restrict (le_of_lt hx0) hint0 hrpow ?_
          rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact hinv_le u hu.1 (le_trans hu.2 hxδ)
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))] at hle
        have hexp : -2 * α - 1 + 1 = -2 * α := by ring
        rw [hexp, Real.zero_rpow (by linarith : -2 * α ≠ 0), sub_zero] at hle
        exact hle
      rw [abs_of_nonneg hI_nonneg]
      have hK_eq : K_int = c₁ ^ (-2 : ℤ) / (-2 * α) := by
        simp only [K_int, hne, ↓reduceIte, abs_of_neg hα_neg]; ring
      calc scriptJ α x * ∫ u in (0 : ℝ)..x, 1 / (scriptJ α u) ^ 2
          ≤ (c₂ * x ^ (α + 1 / 2)) * (c₁ ^ (-2 : ℤ) * (x ^ (-2 * α) / (-2 * α))) :=
            mul_le_mul (hJ_bounds x hx0 hxδ).2 hI_le hI_nonneg (by positivity)
        _ = (c₂ * K_int * 1) * (x ^ (α + 1 / 2) * x ^ (-2 * α)) := by rw [hK_eq]; ring
        _ = (c₂ * K_int * 1) * x ^ (-α + 1 / 2) := by
            rw [← Real.rpow_add hx0]; exact congrArg (fun e => (c₂ * K_int * 1) * x ^ e) (by ring)
        _ ≤ C_Y_small * x ^ (-α + 1 / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.rpow_pos_of_pos hx0 _))
            dsimp only [C_Y_small]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · subst hα_zero
      simp only [↓reduceIte, Real.rpow_zero, mul_one, le_refl, abs_neg]
      have hint := hint_xy x δ hx0 hxδ (le_refl _)
      rw [abs_of_nonneg hint.1]
      have hrint : ∫ u in x..δ, u ^ (-2 * (0 : ℝ) - 1) = Real.log (δ / x) := by
        have hrew : (fun u : ℝ => u ^ (-2 * (0 : ℝ) - 1)) = fun u => u⁻¹ := by
          ext u; simp [Real.rpow_neg_one]
        rw [hrew, integral_inv_of_pos hx0 hδ_pos]
      have hrle : ∫ u in x..δ, u ^ (-2 * (0 : ℝ) - 1) ≤ 2 * (δ ^ (1 / 2 : ℝ) / x ^ (1 / 2 : ℝ)) := by
        rw [hrint]
        calc Real.log (δ / x) ≤ 2 * Real.sqrt (δ / x) := hlog_le (δ / x) (div_pos hδ_pos hx0)
          _ = 2 * (δ ^ (1 / 2 : ℝ) / x ^ (1 / 2 : ℝ)) := by
              rw [Real.sqrt_eq_rpow, Real.div_rpow (le_of_lt hδ_pos) (le_of_lt hx0)]
      have hK_eq : K_int = 2 * c₁ ^ (-2 : ℤ) := by simp [K_int]
      calc scriptJ 0 x * ∫ u in x..δ, 1 / (scriptJ 0 u) ^ 2
          ≤ (c₂ * x ^ ((0 : ℝ) + 1 / 2)) * (c₁ ^ (-2 : ℤ) * (2 * (δ ^ (1 / 2 : ℝ) / x ^ (1 / 2 : ℝ)))) :=
            mul_le_mul (hJ_bounds x hx0 hxδ).2 (le_trans hint.2 (mul_le_mul_of_nonneg_left hrle (by positivity)))
              hint.1 (by positivity)
        _ = c₂ * K_int * δ ^ (1 / 2 : ℝ) * (x ^ (1 / 2 : ℝ) / x ^ (1 / 2 : ℝ)) := by
            rw [hK_eq]; simp only [zero_add]; ring
        _ = c₂ * K_int * δ ^ (1 / 2 : ℝ) := by
            rw [div_self (ne_of_gt (Real.rpow_pos_of_pos hx0 _)), mul_one]
        _ ≤ C_Y_small := by
            dsimp only [C_Y_small]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    · have hne : α ≠ 0 := ne_of_gt hα_pos
      simp only [hne, ↓reduceIte, le_of_lt hα_pos, abs_neg]
      have hint := hint_xy x δ hx0 hxδ (le_refl _)
      rw [abs_of_nonneg hint.1]
      have h0not : (0 : ℝ) ∉ Set.uIcc x δ := by
        rw [Set.uIcc_of_le hxδ]; intro h0; linarith [h0.1]
      have hrint : ∫ u in x..δ, u ^ (-2 * α - 1) = (x ^ (-2 * α) - δ ^ (-2 * α)) / (2 * α) := by
        rw [integral_rpow (Or.inr ⟨by linarith, h0not⟩)]
        have : -2 * α - 1 + 1 = -2 * α := by ring
        rw [this]; ring
      have hrle : ∫ u in x..δ, u ^ (-2 * α - 1) ≤ x ^ (-2 * α) / (2 * α) := by
        rw [hrint]; have := Real.rpow_pos_of_pos hδ_pos (-2 * α)
        rw [div_le_div_iff_of_pos_right (by linarith : 0 < 2 * α)]; linarith
      have hK_eq : K_int = c₁ ^ (-2 : ℤ) / (2 * α) := by simp [K_int, hne, abs_of_pos hα_pos]
      calc scriptJ α x * ∫ u in x..δ, 1 / (scriptJ α u) ^ 2
          ≤ (c₂ * x ^ (α + 1 / 2)) * (c₁ ^ (-2 : ℤ) * (x ^ (-2 * α) / (2 * α))) :=
            mul_le_mul (hJ_bounds x hx0 hxδ).2 (le_trans hint.2 (mul_le_mul_of_nonneg_left hrle (by positivity)))
              hint.1 (by positivity)
        _ = (c₂ * K_int * 1) * (x ^ (α + 1 / 2) * x ^ (-2 * α)) := by rw [hK_eq]; ring
        _ = (c₂ * K_int * 1) * x ^ (-α + 1 / 2) := by rw [← Real.rpow_add hx0]; congr 2; ring
        _ ≤ C_Y_small * x ^ (-α + 1 / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.rpow_pos_of_pos hx0 _))
            dsimp only [C_Y_small]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  let C_Y : ℝ := max C_Y0 C_Y_small + 1
  let C_G : ℝ := c₂ ^ 2 * K_int + 1
  let C_d : ℝ := (C_J * C_Y + 1) / c₁ + 1
  refine ⟨δ, y2, C_J, C_Y, C_G, C_d, hδ_pos, hδ_le1, hC_J_pos, by positivity, by positivity,
    by positivity, hy2_d1, hy2_ode, hW, ?_, ?_, ?_, ?_, ?_, ?_, hJ_small_bd, hJd_small_bd⟩
  · intro x hx
    exact le_trans (hC_Y0 x hx) (by dsimp only [C_Y]; linarith [le_max_left C_Y0 C_Y_small])
  · intro x hx0 hxδ
    have hx1 : x ≤ 1 := le_trans hxδ hδ_le1
    have hle_exp : (if α = 0 then (0 : ℝ) else -α + 1 / 2) ≥
        -(if α = 0 then (1 / 2 : ℝ) else |α|) + 1 / 2 := by
      rcases lt_trichotomy α 0 with hneg | hzero | hpos
      · simp [ne_of_lt hneg, abs_of_neg hneg]; linarith
      · subst hzero; norm_num
      · simp [ne_of_gt hpos, abs_of_pos hpos]
    have hpow := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hle_exp
    calc |y2 x| ≤ C_Y_small * x ^ (if α = 0 then (0 : ℝ) else -α + 1 / 2) := hY_small_exact x hx0 hxδ
      _ ≤ C_Y * x ^ (-(if α = 0 then (1 / 2 : ℝ) else |α|) + 1 / 2) := by
          refine mul_le_mul ?_ hpow (le_of_lt (Real.rpow_pos_of_pos hx0 _)) (by positivity)
          dsimp only [C_Y]; linarith [le_max_right C_Y0 C_Y_small]
  · intro x hx0 hxδ
    calc |y2 x| ≤ C_Y_small * x ^ (if α = 0 then (0 : ℝ) else -α + 1 / 2) := hY_small_exact x hx0 hxδ
      _ ≤ C_Y * x ^ (if α = 0 then (0 : ℝ) else -α + 1 / 2) := by
          gcongr; dsimp only [C_Y]; linarith [le_max_right C_Y0 C_Y_small]
  · intro x hx0 hxδ
    have hx1 : x ≤ 1 := le_trans hxδ hδ_le1
    have hW1 := hW x hx0
    have hJne : scriptJ α x ≠ 0 := ne_of_gt (hJ_pos x hx0 hxδ)
    have hdy : deriv y2 x = (deriv (scriptJ α) x * y2 x + 1) / scriptJ α x := by
      field_simp [hJne]; linarith
    rw [hdy, abs_div, abs_of_pos (hJ_pos x hx0 hxδ)]
    have hnum : |deriv (scriptJ α) x * y2 x + 1| ≤
        (C_J * C_Y + 1) * x ^ (if α = 0 then (-1 / 2 : ℝ) else 0) := by
      have h1 : |deriv (scriptJ α) x * y2 x| ≤ C_J * C_Y * x ^ (if α = 0 then (-1 / 2 : ℝ) else 0) := by
        rw [abs_mul]
        calc |deriv (scriptJ α) x| * |y2 x|
            ≤ (C_J * x ^ (α - 1 / 2)) * (C_Y * x ^ (if α = 0 then (0 : ℝ) else -α + 1 / 2)) := by
              refine mul_le_mul (hJd_small_bd x hx0 hxδ) ?_ (abs_nonneg _) (by positivity)
              calc |y2 x| ≤ C_Y_small * x ^ (if α = 0 then (0 : ℝ) else -α + 1 / 2) := hY_small_exact x hx0 hxδ
                _ ≤ C_Y * x ^ (if α = 0 then (0 : ℝ) else -α + 1 / 2) := by
                    gcongr; dsimp only [C_Y]; linarith [le_max_right C_Y0 C_Y_small]
          _ = C_J * C_Y * (x ^ (α - 1 / 2) * x ^ (if α = 0 then (0 : ℝ) else -α + 1 / 2)) := by ring
          _ = C_J * C_Y * x ^ (if α = 0 then (-1 / 2 : ℝ) else 0) := by
              rw [← Real.rpow_add hx0]
              split_ifs with h0
              · subst h0; norm_num
              · exact congrArg (fun e => C_J * C_Y * x ^ e) (by ring)
      have h1_le : (1 : ℝ) ≤ x ^ (if α = 0 then (-1 / 2 : ℝ) else 0) := by
        split_ifs with h0
        · calc (1 : ℝ) = (1 : ℝ) ^ (-1 / 2 : ℝ) := (Real.one_rpow _).symm
            _ ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_le_rpow_of_nonpos hx0 hx1 (by norm_num)
        · simp
      calc |deriv (scriptJ α) x * y2 x + 1|
          ≤ |deriv (scriptJ α) x * y2 x| + 1 := by simpa using abs_add_le (deriv (scriptJ α) x * y2 x) 1
        _ ≤ C_J * C_Y * x ^ (if α = 0 then (-1 / 2 : ℝ) else 0) +
              1 * x ^ (if α = 0 then (-1 / 2 : ℝ) else 0) := by linarith
        _ = (C_J * C_Y + 1) * x ^ (if α = 0 then (-1 / 2 : ℝ) else 0) := by ring
    calc |deriv (scriptJ α) x * y2 x + 1| / scriptJ α x
        ≤ ((C_J * C_Y + 1) * x ^ (if α = 0 then (-1 / 2 : ℝ) else 0)) / (c₁ * x ^ (α + 1 / 2)) :=
          div_le_div₀ (by positivity) hnum (mul_pos hc₁_pos (Real.rpow_pos_of_pos hx0 _)) (hJ_bounds x hx0 hxδ).1
      _ = ((C_J * C_Y + 1) / c₁) * (x ^ (if α = 0 then (-1 / 2 : ℝ) else 0) / x ^ (α + 1 / 2)) := by ring
      _ = ((C_J * C_Y + 1) / c₁) * x ^ (if α = 0 then (-1 : ℝ) else -α - 1 / 2) := by
          rw [← Real.rpow_sub hx0]
          split_ifs with h0
          · subst h0; norm_num
          · exact congrArg (fun e => ((C_J * C_Y + 1) / c₁) * x ^ e) (by ring)
      _ ≤ C_d * x ^ (if α = 0 then (-1 : ℝ) else -α - 1 / 2) := by
          gcongr; dsimp only [C_d]; linarith
  · intro x y hx0 hxy hyδ
    have hxδ : x ≤ δ := le_trans hxy hyδ
    have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
    have hhy : scriptJ α x * y2 y - scriptJ α y * y2 x =
        scriptJ α x * scriptJ α y * ∫ u in x..y, 1 / (scriptJ α u) ^ 2 := by
      rw [hy2_small y hy0 hyδ, hy2_small x hx0 hxδ]
      by_cases hα0 : 0 ≤ α
      · simp only [hα0, ↓reduceIte]
        have h1 : IntervalIntegrable (fun u => 1 / (scriptJ α u) ^ 2) volume x y :=
          (hJ_cont_Ioc.mono fun u hu => ⟨lt_of_lt_of_le hx0 hu.1, le_trans hu.2 hyδ⟩).intervalIntegrable_of_Icc hxy
        have h2 : IntervalIntegrable (fun u => 1 / (scriptJ α u) ^ 2) volume y δ :=
          (hJ_cont_Ioc.mono fun u hu => ⟨lt_of_lt_of_le hy0 hu.1, hu.2⟩).intervalIntegrable_of_Icc hyδ
        have hdiff : (∫ u in x..δ, 1 / (scriptJ α u) ^ 2) - (∫ u in y..δ, 1 / (scriptJ α u) ^ 2) =
            ∫ u in x..y, 1 / (scriptJ α u) ^ 2 := by
          linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
        calc scriptJ α x * (scriptJ α y * -(∫ u in y..δ, 1 / (scriptJ α u) ^ 2)) -
              scriptJ α y * (scriptJ α x * -(∫ u in x..δ, 1 / (scriptJ α u) ^ 2))
            = scriptJ α x * scriptJ α y *
                ((∫ u in x..δ, 1 / (scriptJ α u) ^ 2) - ∫ u in y..δ, 1 / (scriptJ α u) ^ 2) := by ring
          _ = scriptJ α x * scriptJ α y * ∫ u in x..y, 1 / (scriptJ α u) ^ 2 := by rw [hdiff]
      · push Not at hα0
        simp only [not_le.mpr hα0, ↓reduceIte]
        have h1 := hinv_int_neg hα0 x (le_of_lt hx0) hxδ
        have h2 : IntervalIntegrable (fun u => 1 / (scriptJ α u) ^ 2) volume x y :=
          (hJ_cont_Ioc.mono fun u hu => ⟨lt_of_lt_of_le hx0 hu.1, le_trans hu.2 hyδ⟩).intervalIntegrable_of_Icc hxy
        have hdiff : (∫ u in (0 : ℝ)..y, 1 / (scriptJ α u) ^ 2) - (∫ u in (0 : ℝ)..x, 1 / (scriptJ α u) ^ 2) =
            ∫ u in x..y, 1 / (scriptJ α u) ^ 2 := by
          linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
        calc scriptJ α x * (scriptJ α y * ∫ u in (0 : ℝ)..y, 1 / (scriptJ α u) ^ 2) -
              scriptJ α y * (scriptJ α x * ∫ u in (0 : ℝ)..x, 1 / (scriptJ α u) ^ 2)
            = scriptJ α x * scriptJ α y *
                ((∫ u in (0 : ℝ)..y, 1 / (scriptJ α u) ^ 2) - ∫ u in (0 : ℝ)..x, 1 / (scriptJ α u) ^ 2) := by ring
          _ = scriptJ α x * scriptJ α y * ∫ u in x..y, 1 / (scriptJ α u) ^ 2 := by rw [hdiff]
    rw [hhy, abs_of_nonneg (mul_nonneg (mul_nonneg (le_of_lt (hJ_pos x hx0 hxδ))
      (le_of_lt (hJ_pos y hy0 hyδ))) (hint_xy x y hx0 hxy hyδ).1)]
    calc scriptJ α x * scriptJ α y * ∫ u in x..y, 1 / (scriptJ α u) ^ 2
        ≤ c₂ ^ 2 * K_int * y ^ (p + 1 / 2) * x ^ (-p + 1 / 2) := hG_small_aux x y hx0 hxy hyδ
      _ ≤ C_G * y ^ (p + 1 / 2) * x ^ (-p + 1 / 2) := by gcongr; dsimp only [C_G]; linarith
  · intro x hx
    exact le_trans (hC_J0 x hx) (by gcongr; exact le_trans (le_max_left _ _) (le_max_left _ _))

/-! ### Section 5: Unified Volterra integral estimates and Picard fixed point for `R_M` -/

/-- Auxiliary exponent `p(α) = 1/2` if `α = 0` else `|α|`, unifying Green's kernel bounds for all `α > -1`. -/
noncomputable def pExp (α : ℝ) : ℝ :=
  if α = 0 then (1 / 2 : ℝ) else |α|

lemma pExp_pos (α : ℝ) : 0 < pExp α := by
  unfold pExp
  split_ifs with h0
  · norm_num
  · exact abs_pos.mpr h0

lemma neg_pExp_le (α : ℝ) : -pExp α ≤ α := by
  unfold pExp
  rcases lt_trichotomy α 0 with hneg | hzero | hpos
  · simp [ne_of_lt hneg, abs_of_neg hneg]
  · subst hzero; norm_num
  · simp [ne_of_gt hpos, abs_of_pos hpos]; linarith

lemma pExp_int_cond {α : ℝ} (hα : -1 < α) : -1 < α - pExp α + 1 := by
  unfold pExp
  rcases lt_trichotomy α 0 with hneg | hzero | hpos
  · simp [ne_of_lt hneg, abs_of_neg hneg]; linarith
  · subst hzero; norm_num
  · simp [ne_of_gt hpos, abs_of_pos hpos]

/-- Bundled Bessel second-solution data produced by `exists_bessel_second_sol`. -/
structure BesselKernel (α : ℝ) where
  δ : ℝ
  y2 : ℝ → ℝ
  C_J : ℝ
  C_Y : ℝ
  C_G : ℝ
  C_d : ℝ
  hδ_pos : 0 < δ
  hδ_le1 : δ ≤ 1
  hCJ_pos : 0 < C_J
  hCY_pos : 0 < C_Y
  hCG_pos : 0 < C_G
  hCd_pos : 0 < C_d
  hy2_d1 : ∀ x, 0 < x → HasDerivAt y2 (deriv y2 x) x
  hy2_ode : ∀ x, 0 < x → HasDerivAt (deriv y2) (-(1 - (α ^ 2 - 1 / 4) / x ^ 2) * y2 x) x
  hW : ∀ x, 0 < x → scriptJ α x * deriv y2 x - deriv (scriptJ α) x * y2 x = 1
  hy2_large : ∀ x, δ ≤ x → |y2 x| ≤ C_Y
  hy2_small_p : ∀ x, 0 < x → x ≤ δ → |y2 x| ≤ C_Y * x ^ (-pExp α + 1 / 2)
  hy2_small_exact : ∀ x, 0 < x → x ≤ δ → |y2 x| ≤ C_Y * x ^ (if α = 0 then (0 : ℝ) else -α + 1 / 2)
  hdy2_small : ∀ x, 0 < x → x ≤ δ → |deriv y2 x| ≤ C_d * x ^ (if α = 0 then (-1 : ℝ) else -α - 1 / 2)
  hG_small : ∀ x y, 0 < x → x ≤ y → y ≤ δ →
    |scriptJ α x * y2 y - scriptJ α y * y2 x| ≤ C_G * y ^ (pExp α + 1 / 2) * x ^ (-pExp α + 1 / 2)
  hJ_all : ∀ x, 0 < x → |scriptJ α x| ≤ C_J * (x / (1 + x)) ^ (α + 1 / 2)
  hJ_small : ∀ x, 0 < x → x ≤ δ → |scriptJ α x| ≤ C_J * x ^ (α + 1 / 2)
  hJd_small : ∀ x, 0 < x → x ≤ δ → |deriv (scriptJ α) x| ≤ C_J * x ^ (α - 1 / 2)

lemma exists_besselKernel {α : ℝ} (hα : -1 < α) : Nonempty (BesselKernel α) := by
  obtain ⟨δ, y2, C_J, C_Y, C_G, C_d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17⟩ := exists_bessel_second_sol hα
  exact ⟨⟨δ, y2, C_J, C_Y, C_G, C_d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17⟩⟩

/-- The Bessel-Liouville Green's kernel `G_α(λ; t, s)`. -/
noncomputable def greenK (α : ℝ) (y2 : ℝ → ℝ) (lam t s : ℝ) : ℝ :=
  (scriptJ α (lam * s) * y2 (lam * t) - scriptJ α (lam * t) * y2 (lam * s)) / lam

lemma greenK_bounds {α : ℝ} (hα : -1 < α) (B : BesselKernel α) :
    ∃ K_G : ℝ, 0 < K_G ∧
      (∀ lam t s, 0 < lam → 0 < s → s ≤ t → lam * t ≤ B.δ →
        |greenK α B.y2 lam t s| ≤ K_G * t ^ (pExp α + 1 / 2) * s ^ (-pExp α + 1 / 2)) ∧
      (∀ lam t s, 0 < lam → 0 < s → lam * s ≤ B.δ → B.δ ≤ lam * t →
        |greenK α B.y2 lam t s| ≤ (K_G / lam) * (lam * s) ^ (-pExp α + 1 / 2)) ∧
      (∀ lam t s, 0 < lam → B.δ ≤ lam * s → s ≤ t →
        |greenK α B.y2 lam t s| ≤ K_G / lam) := by
  have hJ_large : ∃ M_J : ℝ, 0 < M_J ∧ ∀ x, B.δ ≤ x → |scriptJ α x| ≤ M_J :=
    bessel_energy_bound α
      (fun x hx => by have h := hasDerivAt_scriptJ hα hx; rwa [← h.deriv] at h)
      (fun x hx => hasDerivAt_deriv_scriptJ hα hx) B.hδ_pos
  obtain ⟨M_J, hMJ_pos, hMJ⟩ := hJ_large
  have hCG_pos := B.hCG_pos
  have hCJ_pos := B.hCJ_pos
  have hCY_pos := B.hCY_pos
  let K_G : ℝ := max B.C_G (max (B.C_J * B.C_Y + M_J * B.C_Y) (2 * M_J * B.C_Y)) + 1
  have hKG_pos : 0 < K_G := by positivity
  refine ⟨K_G, hKG_pos, ?_, ?_, ?_⟩
  · intro lam t s hlam hs hst hlt
    have ht : 0 < t := lt_of_lt_of_le hs hst
    unfold greenK
    rw [abs_div, abs_of_pos hlam]
    have h1 := B.hG_small (lam * s) (lam * t) (mul_pos hlam hs)
      (mul_le_mul_of_nonneg_left hst (le_of_lt hlam)) hlt
    have hpow : (lam * t) ^ (pExp α + 1 / 2) * (lam * s) ^ (-pExp α + 1 / 2) / lam =
        t ^ (pExp α + 1 / 2) * s ^ (-pExp α + 1 / 2) := by
      rw [Real.mul_rpow (le_of_lt hlam) (le_of_lt (lt_of_lt_of_le hs hst)),
        Real.mul_rpow (le_of_lt hlam) (le_of_lt hs)]
      have hlam_pow : lam ^ (pExp α + 1 / 2) * lam ^ (-pExp α + 1 / 2) = lam := by
        rw [← Real.rpow_add hlam]
        have : pExp α + 1 / 2 + (-pExp α + 1 / 2) = 1 := by ring
        rw [this, Real.rpow_one]
      have hne : lam ≠ 0 := ne_of_gt hlam
      calc lam ^ (pExp α + 1 / 2) * t ^ (pExp α + 1 / 2) *
            (lam ^ (-pExp α + 1 / 2) * s ^ (-pExp α + 1 / 2)) / lam
          = (lam ^ (pExp α + 1 / 2) * lam ^ (-pExp α + 1 / 2)) *
              (t ^ (pExp α + 1 / 2) * s ^ (-pExp α + 1 / 2)) / lam := by ring
        _ = lam * (t ^ (pExp α + 1 / 2) * s ^ (-pExp α + 1 / 2)) / lam := by rw [hlam_pow]
        _ = t ^ (pExp α + 1 / 2) * s ^ (-pExp α + 1 / 2) := by field_simp [hne]
    calc |scriptJ α (lam * s) * B.y2 (lam * t) - scriptJ α (lam * t) * B.y2 (lam * s)| / lam
        ≤ (B.C_G * (lam * t) ^ (pExp α + 1 / 2) * (lam * s) ^ (-pExp α + 1 / 2)) / lam := by
          gcongr
      _ = B.C_G * ((lam * t) ^ (pExp α + 1 / 2) * (lam * s) ^ (-pExp α + 1 / 2) / lam) := by ring
      _ = B.C_G * t ^ (pExp α + 1 / 2) * s ^ (-pExp α + 1 / 2) := by rw [hpow]; ring
      _ ≤ K_G * t ^ (pExp α + 1 / 2) * s ^ (-pExp α + 1 / 2) := by
          gcongr; dsimp only [K_G]; linarith [le_max_left B.C_G (max (B.C_J * B.C_Y + M_J * B.C_Y) (2 * M_J * B.C_Y))]
  · intro lam t s hlam hs hls hlt
    unfold greenK
    rw [abs_div, abs_of_pos hlam]
    have hls_pos : 0 < lam * s := mul_pos hlam hs
    have hls1 : lam * s ≤ 1 := le_trans hls B.hδ_le1
    have hJ_s : |scriptJ α (lam * s)| ≤ B.C_J * (lam * s) ^ (-pExp α + 1 / 2) := by
      calc |scriptJ α (lam * s)| ≤ B.C_J * (lam * s) ^ (α + 1 / 2) := B.hJ_small _ hls_pos hls
        _ ≤ B.C_J * (lam * s) ^ (-pExp α + 1 / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hls_pos hls1 (by linarith [neg_pExp_le α]))
              (le_of_lt hCJ_pos)
    have hY_s : |B.y2 (lam * s)| ≤ B.C_Y * (lam * s) ^ (-pExp α + 1 / 2) := B.hy2_small_p _ hls_pos hls
    have hJ_t : |scriptJ α (lam * t)| ≤ M_J := hMJ _ hlt
    have hY_t : |B.y2 (lam * t)| ≤ B.C_Y := B.hy2_large _ hlt
    have hnum : |scriptJ α (lam * s) * B.y2 (lam * t) - scriptJ α (lam * t) * B.y2 (lam * s)| ≤
        (B.C_J * B.C_Y + M_J * B.C_Y) * (lam * s) ^ (-pExp α + 1 / 2) := by
      calc _ ≤ |scriptJ α (lam * s) * B.y2 (lam * t)| + |scriptJ α (lam * t) * B.y2 (lam * s)| := abs_sub _ _
        _ = |scriptJ α (lam * s)| * |B.y2 (lam * t)| + |scriptJ α (lam * t)| * |B.y2 (lam * s)| := by
            rw [abs_mul, abs_mul]
        _ ≤ (B.C_J * (lam * s) ^ (-pExp α + 1 / 2)) * B.C_Y +
              M_J * (B.C_Y * (lam * s) ^ (-pExp α + 1 / 2)) :=
            add_le_add (mul_le_mul hJ_s hY_t (abs_nonneg _) (by positivity))
              (mul_le_mul hJ_t hY_s (abs_nonneg _) (le_of_lt hMJ_pos))
        _ = (B.C_J * B.C_Y + M_J * B.C_Y) * (lam * s) ^ (-pExp α + 1 / 2) := by ring
    calc |scriptJ α (lam * s) * B.y2 (lam * t) - scriptJ α (lam * t) * B.y2 (lam * s)| / lam
        ≤ ((B.C_J * B.C_Y + M_J * B.C_Y) * (lam * s) ^ (-pExp α + 1 / 2)) / lam := by gcongr
      _ = ((B.C_J * B.C_Y + M_J * B.C_Y) / lam) * (lam * s) ^ (-pExp α + 1 / 2) := by ring
      _ ≤ (K_G / lam) * (lam * s) ^ (-pExp α + 1 / 2) := by
          gcongr
          dsimp only [K_G]
          have := le_trans (le_max_left (B.C_J * B.C_Y + M_J * B.C_Y) (2 * M_J * B.C_Y))
            (le_max_right B.C_G (max (B.C_J * B.C_Y + M_J * B.C_Y) (2 * M_J * B.C_Y)))
          linarith
  · intro lam t s hlam hls hst
    unfold greenK
    rw [abs_div, abs_of_pos hlam]
    have hlt : B.δ ≤ lam * t := le_trans hls (mul_le_mul_of_nonneg_left hst (le_of_lt hlam))
    have hnum : |scriptJ α (lam * s) * B.y2 (lam * t) - scriptJ α (lam * t) * B.y2 (lam * s)| ≤
        2 * M_J * B.C_Y := by
      calc _ ≤ |scriptJ α (lam * s)| * |B.y2 (lam * t)| + |scriptJ α (lam * t)| * |B.y2 (lam * s)| := by
            rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
        _ ≤ M_J * B.C_Y + M_J * B.C_Y :=
            add_le_add (mul_le_mul (hMJ _ hls) (B.hy2_large _ hlt) (abs_nonneg _) (le_of_lt hMJ_pos))
              (mul_le_mul (hMJ _ hlt) (B.hy2_large _ hls) (abs_nonneg _) (le_of_lt hMJ_pos))
        _ = 2 * M_J * B.C_Y := by ring
    calc _ ≤ (2 * M_J * B.C_Y) / lam := by gcongr
      _ ≤ K_G / lam := by
          gcongr
          dsimp only [K_G]
          have := le_trans (le_max_right (B.C_J * B.C_Y + M_J * B.C_Y) (2 * M_J * B.C_Y))
            (le_max_right B.C_G (max (B.C_J * B.C_Y + M_J * B.C_Y) (2 * M_J * B.C_Y)))
          linarith

/-- The uniform remainder weight `w_M(λ, t) = t^(α + 2M + 5/2) / (1 + λ t)^(α + M + 3/2)`. -/
noncomputable def weightW (α : ℝ) (M : ℕ) (lam t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else t ^ (α + 2 * (M : ℝ) + 5 / 2) / (1 + lam * t) ^ (α + (M : ℝ) + 3 / 2)

lemma weightW_of_pos (α : ℝ) (M : ℕ) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    weightW α M lam t = t ^ (α + 2 * (M : ℝ) + 5 / 2) / (1 + lam * t) ^ (α + (M : ℝ) + 3 / 2) :=
  if_neg (not_le.mpr ht)

lemma weightW_pos (α : ℝ) (M : ℕ) {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    0 < weightW α M lam t := by
  rw [weightW_of_pos α M lam ht]
  exact div_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos (by positivity) _)

lemma weightW_eq_factor (α : ℝ) (M : ℕ) {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    weightW α M lam t = t ^ (M + 1) * (t / (1 + lam * t)) ^ (α + (M : ℝ) + 3 / 2) := by
  rw [weightW_of_pos α M lam ht, Real.div_rpow (le_of_lt ht) (by positivity)]
  rw [← mul_div_assoc, ← Real.rpow_natCast t (M + 1), ← Real.rpow_add ht]
  congr 2
  push_cast; ring

lemma weightW_mono {α : ℝ} (hα : -1 < α) (M : ℕ) {lam s t : ℝ}
    (hlam : 0 < lam) (hs : 0 < s) (hst : s ≤ t) :
    weightW α M lam s ≤ weightW α M lam t := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  rw [weightW_eq_factor α M hlam hs, weightW_eq_factor α M hlam ht]
  have h1 : s ^ (M + 1) ≤ t ^ (M + 1) := pow_le_pow_left₀ (le_of_lt hs) hst _
  have hfrac : s / (1 + lam * s) ≤ t / (1 + lam * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : (s / (1 + lam * s)) ^ (α + (M : ℝ) + 3 / 2) ≤
      (t / (1 + lam * t)) ^ (α + (M : ℝ) + 3 / 2) :=
    Real.rpow_le_rpow (by positivity) hfrac (by linarith [Nat.cast_nonneg (α := ℝ) M])
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

lemma weightW_le_rpow {α : ℝ} (hα : -1 < α) (M : ℕ) {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    weightW α M lam t ≤ t ^ (α + 2 * (M : ℝ) + 5 / 2) := by
  rw [weightW_of_pos α M lam ht]
  refine div_le_self (le_of_lt (Real.rpow_pos_of_pos ht _)) ?_
  exact Real.one_le_rpow (by nlinarith) (by linarith [Nat.cast_nonneg (α := ℝ) M])

lemma weightW_ge_small {α : ℝ} (hα : -1 < α) (M : ℕ) {lam t : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (hlt : lam * t ≤ 1) :
    (2 : ℝ) ^ (-(α + (M : ℝ) + 3 / 2)) * t ^ (α + 2 * (M : ℝ) + 5 / 2) ≤ weightW α M lam t := by
  rw [weightW_of_pos α M lam ht, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_mul_eq_div]
  have hle : (1 + lam * t) ^ (α + (M : ℝ) + 3 / 2) ≤ (2 : ℝ) ^ (α + (M : ℝ) + 3 / 2) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) M])
  exact div_le_div_of_nonneg_left (le_of_lt (Real.rpow_pos_of_pos ht _))
    (Real.rpow_pos_of_pos (by positivity) _) hle

lemma weightW_ge_large {α : ℝ} (hα : -1 < α) (M : ℕ) {δ lam t : ℝ}
    (hδ : 0 < δ) (hlam : 0 < lam) (ht : 0 < t) (hlt : δ ≤ lam * t) :
    (δ / (1 + δ)) ^ (α + (M : ℝ) + 3 / 2) * t ^ (M + 1) * lam ^ (-(α + (M : ℝ) + 3 / 2)) ≤
      weightW α M lam t := by
  rw [weightW_eq_factor α M hlam ht]
  have hfrac : (δ / (1 + δ)) / lam ≤ t / (1 + lam * t) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hpow : ((δ / (1 + δ)) / lam) ^ (α + (M : ℝ) + 3 / 2) ≤
      (t / (1 + lam * t)) ^ (α + (M : ℝ) + 3 / 2) :=
    Real.rpow_le_rpow (by positivity) hfrac (by linarith [Nat.cast_nonneg (α := ℝ) M])
  rw [Real.div_rpow (by positivity) (le_of_lt hlam),
    div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hlam)] at hpow
  calc (δ / (1 + δ)) ^ (α + (M : ℝ) + 3 / 2) * t ^ (M + 1) * lam ^ (-(α + (M : ℝ) + 3 / 2))
      = t ^ (M + 1) * ((δ / (1 + δ)) ^ (α + (M : ℝ) + 3 / 2) * lam ^ (-(α + (M : ℝ) + 3 / 2))) := by ring
    _ ≤ t ^ (M + 1) * (t / (1 + lam * t)) ^ (α + (M : ℝ) + 3 / 2) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Core unified power integral bound against `|greenK|`: bounds
`∫_0^t |greenK(λ; t, s)| * s^M * (s / (1 + λ s))^(α + M + 1/2) ds` by `C * weightW(λ, t)`
uniformly for all `λ > 0` and `t > 0`. -/
lemma greenK_inhom_integral_bound {α : ℝ} (hα : -1 < α) (B : BesselKernel α) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam t : ℝ, 0 < lam → 0 < t →
      IntervalIntegrable (fun s => |greenK α B.y2 lam t s| *
        (s ^ M * (s / (1 + lam * s)) ^ (α + (M : ℝ) + 1 / 2))) volume 0 t ∧
      ∫ s in (0 : ℝ)..t, |greenK α B.y2 lam t s| *
        (s ^ M * (s / (1 + lam * s)) ^ (α + (M : ℝ) + 1 / 2)) ≤ C * weightW α M lam t := by
  obtain ⟨K_G, hKG_pos, hG1, hG2, hG3⟩ := greenK_bounds hα B
  have hexp_gt : -1 < α - pExp α + 2 * (M : ℝ) + 1 := by
    linarith [pExp_int_cond hα, Nat.cast_nonneg (α := ℝ) M]
  have hden_pos : 0 < α - pExp α + 2 * (M : ℝ) + 2 := by linarith
  have hδ_pos := B.hδ_pos
  have hδ_le1 := B.hδ_le1
  let c_sm : ℝ := (2 : ℝ) ^ (α + (M : ℝ) + 3 / 2)
  let c_lg : ℝ := ((1 + B.δ) / B.δ) ^ (α + (M : ℝ) + 3 / 2)
  let c_f1 : ℝ := (2 : ℝ) ^ |α + (M : ℝ) + 1 / 2|
  let c_f2 : ℝ := ((1 + B.δ) / B.δ) ^ |α + (M : ℝ) + 1 / 2|
  have hc_sm_pos : 0 < c_sm := by positivity
  have hc_lg_pos : 0 < c_lg := by positivity
  have hc_f1_pos : 0 < c_f1 := by positivity
  have hc_f2_pos : 0 < c_f2 := by positivity
  let C : ℝ := max (K_G * c_f1 / (α - pExp α + 2 * (M : ℝ) + 2) * c_sm)
    (c_lg * (K_G * c_f1 * B.δ ^ (α - pExp α + (M : ℝ) + 1) / (α - pExp α + 2 * (M : ℝ) + 2) +
      K_G * c_f2 / ((M + 1 : ℕ) : ℝ))) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun lam t hlam ht => ?_⟩
  let g : ℝ → ℝ := fun s =>
    |greenK α B.y2 lam t s| * (s ^ M * (s / (1 + lam * s)) ^ (α + (M : ℝ) + 1 / 2))
  have hg_cont : ContinuousOn g (Set.Ioc 0 t) := by
    intro s hs
    have hls : 0 < lam * s := mul_pos hlam hs.1
    have hG_c : ContinuousAt (fun u => greenK α B.y2 lam t u) s := by
      unfold greenK
      have hJ : ContinuousAt (fun u => scriptJ α (lam * u)) s :=
        (hasDerivAt_scriptJ hα hls).continuousAt.comp (continuousAt_const.mul continuousAt_id)
      have hY : ContinuousAt (fun u => B.y2 (lam * u)) s :=
        (B.hy2_d1 _ hls).continuousAt.comp (continuousAt_const.mul continuousAt_id)
      exact ((hJ.mul continuousAt_const).sub (continuousAt_const.mul hY)).div_const lam
    have hpow_c : ContinuousAt (fun u => u ^ M * (u / (1 + lam * u)) ^ (α + (M : ℝ) + 1 / 2)) s := by
      refine (continuousAt_id.pow M).mul ?_
      have h1ls : 0 < 1 + lam * s := by linarith [mul_pos hlam hs.1]
      have hfrac : ContinuousAt (fun u => u / (1 + lam * u)) s :=
        continuousAt_id.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
          (ne_of_gt h1ls)
      exact hfrac.rpow_const (Or.inl (ne_of_gt (div_pos hs.1 h1ls)))
    exact (hG_c.abs.mul hpow_c).continuousWithinAt
  have hfrac_small : ∀ s, 0 < s → lam * s ≤ B.δ →
      s ^ M * (s / (1 + lam * s)) ^ (α + (M : ℝ) + 1 / 2) ≤ c_f1 * s ^ (α + 2 * (M : ℝ) + 1 / 2) := by
    intro s hs hls
    have h1ls_pos : 0 < 1 + lam * s := by positivity
    have h1ls_le2 : 1 + lam * s ≤ 2 := by linarith
    have hpow1 : (s / (1 + lam * s)) ^ (α + (M : ℝ) + 1 / 2) ≤ c_f1 * s ^ (α + (M : ℝ) + 1 / 2) := by
      rw [Real.div_rpow (le_of_lt hs) (le_of_lt h1ls_pos), div_eq_mul_inv,
        ← Real.rpow_neg (le_of_lt h1ls_pos), mul_comm]
      have hbd : (1 + lam * s) ^ (-(α + (M : ℝ) + 1 / 2)) ≤ c_f1 := by
        calc (1 + lam * s) ^ (-(α + (M : ℝ) + 1 / 2))
            ≤ (1 + lam * s) ^ |α + (M : ℝ) + 1 / 2| :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [mul_pos hlam hs]) (neg_le_abs _)
          _ ≤ (2 : ℝ) ^ |α + (M : ℝ) + 1 / 2| :=
              Real.rpow_le_rpow (le_of_lt h1ls_pos) h1ls_le2 (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right hbd (le_of_lt (Real.rpow_pos_of_pos hs _))
    calc s ^ M * (s / (1 + lam * s)) ^ (α + (M : ℝ) + 1 / 2)
        ≤ s ^ M * (c_f1 * s ^ (α + (M : ℝ) + 1 / 2)) :=
          mul_le_mul_of_nonneg_left hpow1 (pow_nonneg (le_of_lt hs) _)
      _ = c_f1 * (s ^ (M : ℝ) * s ^ (α + (M : ℝ) + 1 / 2)) := by
          rw [Real.rpow_natCast]; ring
      _ = c_f1 * s ^ (α + 2 * (M : ℝ) + 1 / 2) := by
          rw [← Real.rpow_add hs]; exact congrArg (fun e => c_f1 * s ^ e) (by ring)
  have hfrac_large : ∀ s, 0 < s → B.δ ≤ lam * s →
      (s / (1 + lam * s)) ^ (α + (M : ℝ) + 1 / 2) ≤ c_f2 * lam ^ (-(α + (M : ℝ) + 1 / 2)) := by
    intro s hs hls
    have h1ls_pos : 0 < 1 + lam * s := by positivity
    have hrew : s / (1 + lam * s) = (lam * s / (1 + lam * s)) / lam := by
      field_simp [ne_of_gt hlam]
    rw [hrew, Real.div_rpow (by positivity) (le_of_lt hlam), div_eq_mul_inv,
      ← Real.rpow_neg (le_of_lt hlam)]
    have hq_ge : B.δ / (1 + B.δ) ≤ lam * s / (1 + lam * s) := by
      rw [div_le_div_iff₀ (by positivity) h1ls_pos]; nlinarith
    have hq_le : lam * s / (1 + lam * s) ≤ 1 := by rw [div_le_one h1ls_pos]; linarith
    have hbd : (lam * s / (1 + lam * s)) ^ (α + (M : ℝ) + 1 / 2) ≤ c_f2 := by
      by_cases hsign : 0 ≤ α + (M : ℝ) + 1 / 2
      · calc (lam * s / (1 + lam * s)) ^ (α + (M : ℝ) + 1 / 2)
            ≤ (1 : ℝ) ^ (α + (M : ℝ) + 1 / 2) := Real.rpow_le_rpow (by positivity) hq_le hsign
          _ = 1 := Real.one_rpow _
          _ ≤ c_f2 := Real.one_le_rpow (by rw [one_le_div hδ_pos]; linarith) (abs_nonneg _)
      · push Not at hsign
        have habs : -(α + (M : ℝ) + 1 / 2) = |α + (M : ℝ) + 1 / 2| := (abs_of_neg hsign).symm
        calc (lam * s / (1 + lam * s)) ^ (α + (M : ℝ) + 1 / 2)
            ≤ (B.δ / (1 + B.δ)) ^ (α + (M : ℝ) + 1 / 2) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hq_ge (le_of_lt hsign)
          _ = ((1 + B.δ) / B.δ) ^ (-(α + (M : ℝ) + 1 / 2)) := by
              rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
          _ = c_f2 := by rw [habs]
    exact mul_le_mul_of_nonneg_right hbd (le_of_lt (Real.rpow_pos_of_pos hlam _))
  have hrpow_int : ∀ b : ℝ, 0 ≤ b →
      IntervalIntegrable (fun s : ℝ => s ^ (α - pExp α + 2 * (M : ℝ) + 1)) volume 0 b := fun b _ =>
    intervalIntegral.intervalIntegrable_rpow' hexp_gt
  have hrpow_val : ∀ b : ℝ, 0 < b →
      ∫ s in (0 : ℝ)..b, s ^ (α - pExp α + 2 * (M : ℝ) + 1) =
        b ^ (α - pExp α + 2 * (M : ℝ) + 2) / (α - pExp α + 2 * (M : ℝ) + 2) := by
    intro b hb
    have hadd : α - pExp α + 2 * (M : ℝ) + 1 + 1 = α - pExp α + 2 * (M : ℝ) + 2 := by ring
    rw [integral_rpow (Or.inl hexp_gt), hadd, Real.zero_rpow (ne_of_gt hden_pos), sub_zero]
  by_cases hlt : lam * t ≤ B.δ
  · -- Small regime: lam * t ≤ δ
    let maj : ℝ → ℝ := fun s => K_G * c_f1 * t ^ (pExp α + 1 / 2) * s ^ (α - pExp α + 2 * (M : ℝ) + 1)
    have hmaj_int : IntervalIntegrable maj volume 0 t := (hrpow_int t (le_of_lt ht)).const_mul _
    have hdom : ∀ s ∈ Set.Ioc 0 t, g s ≤ maj s := by
      intro s hs
      have hs_pos : 0 < s := hs.1
      have hls : lam * s ≤ B.δ := le_trans (mul_le_mul_of_nonneg_left hs.2 (le_of_lt hlam)) hlt
      dsimp only [g, maj]
      calc |greenK α B.y2 lam t s| * (s ^ M * (s / (1 + lam * s)) ^ (α + (M : ℝ) + 1 / 2))
          ≤ (K_G * t ^ (pExp α + 1 / 2) * s ^ (-pExp α + 1 / 2)) *
              (c_f1 * s ^ (α + 2 * (M : ℝ) + 1 / 2)) :=
            mul_le_mul (hG1 lam t s hlam hs.1 hs.2 hlt) (hfrac_small s hs.1 hls) (by positivity) (by positivity)
        _ = K_G * c_f1 * t ^ (pExp α + 1 / 2) * (s ^ (-pExp α + 1 / 2) * s ^ (α + 2 * (M : ℝ) + 1 / 2)) := by ring
        _ = K_G * c_f1 * t ^ (pExp α + 1 / 2) * s ^ (α - pExp α + 2 * (M : ℝ) + 1) := by
            rw [← Real.rpow_add hs.1]
            exact congrArg (fun e => K_G * c_f1 * t ^ (pExp α + 1 / 2) * s ^ e) (by ring)
    have hg_int : IntervalIntegrable g volume 0 t := by
      refine hmaj_int.mono_fun' ?_ ?_
      · rw [Set.uIoc_of_le (le_of_lt ht)]
        exact hg_cont.aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
        rw [Set.uIoc_of_le (le_of_lt ht)] at hs
        have hs_pos : 0 < s := hs.1
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))]
        exact hdom s hs
    refine ⟨hg_int, ?_⟩
    have hle : ∫ s in (0 : ℝ)..t, g s ≤ ∫ s in (0 : ℝ)..t, maj s := by
      refine intervalIntegral.integral_mono_ae_restrict (le_of_lt ht) hg_int hmaj_int ?_
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hdom s hs
    have hmaj_eq : ∫ s in (0 : ℝ)..t, maj s =
        (K_G * c_f1 / (α - pExp α + 2 * (M : ℝ) + 2)) * t ^ (α + 2 * (M : ℝ) + 5 / 2) := by
      dsimp only [maj]
      rw [intervalIntegral.integral_const_mul, hrpow_val t ht]
      have hpow : t ^ (pExp α + 1 / 2) * t ^ (α - pExp α + 2 * (M : ℝ) + 2) =
          t ^ (α + 2 * (M : ℝ) + 5 / 2) := by
        rw [← Real.rpow_add ht]; exact congrArg (t ^ ·) (by ring)
      calc K_G * c_f1 * t ^ (pExp α + 1 / 2) *
            (t ^ (α - pExp α + 2 * (M : ℝ) + 2) / (α - pExp α + 2 * (M : ℝ) + 2))
          = (K_G * c_f1 / (α - pExp α + 2 * (M : ℝ) + 2)) *
              (t ^ (pExp α + 1 / 2) * t ^ (α - pExp α + 2 * (M : ℝ) + 2)) := by ring
        _ = (K_G * c_f1 / (α - pExp α + 2 * (M : ℝ) + 2)) * t ^ (α + 2 * (M : ℝ) + 5 / 2) := by rw [hpow]
    have hw_sm := weightW_ge_small hα M hlam ht (le_trans hlt hδ_le1)
    have htr_le : t ^ (α + 2 * (M : ℝ) + 5 / 2) ≤ c_sm * weightW α M lam t := by
      calc t ^ (α + 2 * (M : ℝ) + 5 / 2)
          = c_sm * ((2 : ℝ) ^ (-(α + (M : ℝ) + 3 / 2)) * t ^ (α + 2 * (M : ℝ) + 5 / 2)) := by
            dsimp only [c_sm]
            rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ c_sm * weightW α M lam t := mul_le_mul_of_nonneg_left hw_sm (le_of_lt hc_sm_pos)
    calc ∫ s in (0 : ℝ)..t, g s
        ≤ (K_G * c_f1 / (α - pExp α + 2 * (M : ℝ) + 2)) * t ^ (α + 2 * (M : ℝ) + 5 / 2) := by
          rwa [hmaj_eq] at hle
      _ ≤ (K_G * c_f1 / (α - pExp α + 2 * (M : ℝ) + 2)) * (c_sm * weightW α M lam t) :=
          mul_le_mul_of_nonneg_left htr_le (by positivity)
      _ = (K_G * c_f1 / (α - pExp α + 2 * (M : ℝ) + 2) * c_sm) * weightW α M lam t := by ring
      _ ≤ C * weightW α M lam t := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (weightW_pos α M hlam ht))
          dsimp only [C]; linarith [le_max_left (K_G * c_f1 / (α - pExp α + 2 * (M : ℝ) + 2) * c_sm)
            (c_lg * (K_G * c_f1 * B.δ ^ (α - pExp α + (M : ℝ) + 1) / (α - pExp α + 2 * (M : ℝ) + 2) +
              K_G * c_f2 / ((M + 1 : ℕ) : ℝ)))]
  · -- Large regime: δ < lam * t; split at a := B.δ / lam ∈ (0, t)
    push Not at hlt
    let a : ℝ := B.δ / lam
    have ha_pos : 0 < a := div_pos hδ_pos hlam
    have ha_lt_t : a < t := by rw [div_lt_iff₀ hlam]; linarith
    have hla : lam * a = B.δ := by dsimp only [a]; field_simp [ne_of_gt hlam]
    -- Part 1: [0, a]
    let maj1 : ℝ → ℝ := fun s =>
      K_G * c_f1 * lam ^ (-pExp α - 1 / 2) * s ^ (α - pExp α + 2 * (M : ℝ) + 1)
    have hmaj1_int : IntervalIntegrable maj1 volume 0 a := (hrpow_int a (le_of_lt ha_pos)).const_mul _
    have hdom1 : ∀ s ∈ Set.Ioc 0 a, g s ≤ maj1 s := by
      intro s hs
      have hs_pos : 0 < s := hs.1
      have hls : lam * s ≤ B.δ := by
        calc lam * s ≤ lam * a := mul_le_mul_of_nonneg_left hs.2 (le_of_lt hlam)
          _ = B.δ := hla
      dsimp only [g, maj1]
      have hG := hG2 lam t s hlam hs.1 hls (le_of_lt hlt)
      have hls_pow : (K_G / lam) * (lam * s) ^ (-pExp α + 1 / 2) =
          K_G * lam ^ (-pExp α - 1 / 2) * s ^ (-pExp α + 1 / 2) := by
        rw [Real.mul_rpow (le_of_lt hlam) (le_of_lt hs.1), div_eq_mul_inv,
          ← Real.rpow_neg_one lam]
        have hlam_p : lam ^ (-1 : ℝ) * lam ^ (-pExp α + 1 / 2) = lam ^ (-pExp α - 1 / 2) := by
          rw [← Real.rpow_add hlam]; exact congrArg (lam ^ ·) (by ring)
        calc K_G * lam ^ (-1 : ℝ) * (lam ^ (-pExp α + 1 / 2) * s ^ (-pExp α + 1 / 2))
            = K_G * (lam ^ (-1 : ℝ) * lam ^ (-pExp α + 1 / 2)) * s ^ (-pExp α + 1 / 2) := by ring
          _ = K_G * lam ^ (-pExp α - 1 / 2) * s ^ (-pExp α + 1 / 2) := by rw [hlam_p]
      rw [hls_pow] at hG
      calc |greenK α B.y2 lam t s| * (s ^ M * (s / (1 + lam * s)) ^ (α + (M : ℝ) + 1 / 2))
          ≤ (K_G * lam ^ (-pExp α - 1 / 2) * s ^ (-pExp α + 1 / 2)) *
              (c_f1 * s ^ (α + 2 * (M : ℝ) + 1 / 2)) :=
            mul_le_mul hG (hfrac_small s hs.1 hls) (by positivity) (by positivity)
        _ = K_G * c_f1 * lam ^ (-pExp α - 1 / 2) *
              (s ^ (-pExp α + 1 / 2) * s ^ (α + 2 * (M : ℝ) + 1 / 2)) := by ring
        _ = K_G * c_f1 * lam ^ (-pExp α - 1 / 2) * s ^ (α - pExp α + 2 * (M : ℝ) + 1) := by
            rw [← Real.rpow_add hs.1]
            exact congrArg (fun e => K_G * c_f1 * lam ^ (-pExp α - 1 / 2) * s ^ e) (by ring)
    have hg_int1 : IntervalIntegrable g volume 0 a := by
      refine hmaj1_int.mono_fun' ?_ ?_
      · rw [Set.uIoc_of_le (le_of_lt ha_pos)]
        exact (hg_cont.mono (Set.Ioc_subset_Ioc_right (le_of_lt ha_lt_t))).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
        rw [Set.uIoc_of_le (le_of_lt ha_pos)] at hs
        have hs_pos : 0 < s := hs.1
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))]
        exact hdom1 s hs
    have hint1_le : ∫ s in (0 : ℝ)..a, g s ≤
        (K_G * c_f1 * B.δ ^ (α - pExp α + (M : ℝ) + 1) / (α - pExp α + 2 * (M : ℝ) + 2)) *
          t ^ (M + 1) * lam ^ (-(α + (M : ℝ) + 3 / 2)) := by
      have hle : ∫ s in (0 : ℝ)..a, g s ≤ ∫ s in (0 : ℝ)..a, maj1 s := by
        refine intervalIntegral.integral_mono_ae_restrict (le_of_lt ha_pos) hg_int1 hmaj1_int ?_
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hdom1 s hs
      have hmaj1_eq : ∫ s in (0 : ℝ)..a, maj1 s =
          (K_G * c_f1 * B.δ ^ (α - pExp α + 2 * (M : ℝ) + 2) / (α - pExp α + 2 * (M : ℝ) + 2)) *
            lam ^ (-(α + 2 * (M : ℝ) + 5 / 2)) := by
        dsimp only [maj1]
        rw [intervalIntegral.integral_const_mul, hrpow_val a ha_pos]
        dsimp only [a]
        rw [Real.div_rpow (le_of_lt hδ_pos) (le_of_lt hlam)]
        have hlam_comb : lam ^ (-pExp α - 1 / 2) / lam ^ (α - pExp α + 2 * (M : ℝ) + 2) =
            lam ^ (-(α + 2 * (M : ℝ) + 5 / 2)) := by
          rw [← Real.rpow_sub hlam]; exact congrArg (lam ^ ·) (by ring)
        calc K_G * c_f1 * lam ^ (-pExp α - 1 / 2) *
              (B.δ ^ (α - pExp α + 2 * (M : ℝ) + 2) / lam ^ (α - pExp α + 2 * (M : ℝ) + 2) /
                (α - pExp α + 2 * (M : ℝ) + 2))
            = (K_G * c_f1 * B.δ ^ (α - pExp α + 2 * (M : ℝ) + 2) / (α - pExp α + 2 * (M : ℝ) + 2)) *
                (lam ^ (-pExp α - 1 / 2) / lam ^ (α - pExp α + 2 * (M : ℝ) + 2)) := by ring
          _ = _ := by rw [hlam_comb]
      have hpow_a : B.δ ^ (M + 1) * lam ^ (-(M + 1 : ℝ)) ≤ t ^ (M + 1) := by
        have ha_le : B.δ / lam ≤ t := le_of_lt ha_lt_t
        calc B.δ ^ (M + 1) * lam ^ (-(M + 1 : ℝ))
            = (B.δ / lam) ^ (M + 1) := by
              rw [div_pow, div_eq_mul_inv, Real.rpow_neg (le_of_lt hlam),
                show ((M + 1 : ℝ)) = ((M + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
          _ ≤ t ^ (M + 1) := pow_le_pow_left₀ (by positivity) ha_le _
      have hsplit_δ : B.δ ^ (α - pExp α + 2 * (M : ℝ) + 2) =
          B.δ ^ (α - pExp α + (M : ℝ) + 1) * B.δ ^ (M + 1) := by
        rw [← Real.rpow_natCast B.δ (M + 1), ← Real.rpow_add hδ_pos]
        exact congrArg (B.δ ^ ·) (by push_cast; ring)
      have hsplit_lam : lam ^ (-(α + 2 * (M : ℝ) + 5 / 2)) =
          lam ^ (-(M + 1 : ℝ)) * lam ^ (-(α + (M : ℝ) + 3 / 2)) := by
        rw [← Real.rpow_add hlam]; exact congrArg (lam ^ ·) (by ring)
      calc ∫ s in (0 : ℝ)..a, g s
          ≤ (K_G * c_f1 * B.δ ^ (α - pExp α + 2 * (M : ℝ) + 2) / (α - pExp α + 2 * (M : ℝ) + 2)) *
              lam ^ (-(α + 2 * (M : ℝ) + 5 / 2)) := by rwa [hmaj1_eq] at hle
        _ = (K_G * c_f1 * B.δ ^ (α - pExp α + (M : ℝ) + 1) / (α - pExp α + 2 * (M : ℝ) + 2)) *
              (B.δ ^ (M + 1) * lam ^ (-(M + 1 : ℝ))) * lam ^ (-(α + (M : ℝ) + 3 / 2)) := by
            rw [hsplit_δ, hsplit_lam]; ring
        _ ≤ (K_G * c_f1 * B.δ ^ (α - pExp α + (M : ℝ) + 1) / (α - pExp α + 2 * (M : ℝ) + 2)) *
              t ^ (M + 1) * lam ^ (-(α + (M : ℝ) + 3 / 2)) := by gcongr
    -- Part 2: [a, t]
    have hg_int2 : IntervalIntegrable g volume a t :=
      (hg_cont.mono fun s hs => ⟨lt_of_lt_of_le ha_pos hs.1, hs.2⟩).intervalIntegrable_of_Icc (le_of_lt ha_lt_t)
    let maj2 : ℝ → ℝ := fun s => (K_G * c_f2 * lam ^ (-(α + (M : ℝ) + 3 / 2))) * s ^ M
    have hmaj2_int : IntervalIntegrable maj2 volume a t := (Continuous.intervalIntegrable (by fun_prop) a t)
    have hdom2 : ∀ s ∈ Set.Icc a t, g s ≤ maj2 s := by
      intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le ha_pos hs.1
      have hls : B.δ ≤ lam * s := by
        calc B.δ = lam * a := hla.symm
          _ ≤ lam * s := mul_le_mul_of_nonneg_left hs.1 (le_of_lt hlam)
      dsimp only [g, maj2]
      have hlam_comb : (K_G / lam) * (c_f2 * lam ^ (-(α + (M : ℝ) + 1 / 2))) =
          K_G * c_f2 * lam ^ (-(α + (M : ℝ) + 3 / 2)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one lam]
        have hlp : lam ^ (-1 : ℝ) * lam ^ (-(α + (M : ℝ) + 1 / 2)) = lam ^ (-(α + (M : ℝ) + 3 / 2)) := by
          rw [← Real.rpow_add hlam]; exact congrArg (lam ^ ·) (by ring)
        calc K_G * lam ^ (-1 : ℝ) * (c_f2 * lam ^ (-(α + (M : ℝ) + 1 / 2)))
            = K_G * c_f2 * (lam ^ (-1 : ℝ) * lam ^ (-(α + (M : ℝ) + 1 / 2))) := by ring
          _ = K_G * c_f2 * lam ^ (-(α + (M : ℝ) + 3 / 2)) := by rw [hlp]
      calc |greenK α B.y2 lam t s| * (s ^ M * (s / (1 + lam * s)) ^ (α + (M : ℝ) + 1 / 2))
          ≤ (K_G / lam) * (s ^ M * (c_f2 * lam ^ (-(α + (M : ℝ) + 1 / 2)))) :=
            mul_le_mul (hG3 lam t s hlam hls hs.2)
              (mul_le_mul_of_nonneg_left (hfrac_large s hs_pos hls) (pow_nonneg (le_of_lt hs_pos) _))
              (by positivity) (by positivity)
        _ = ((K_G / lam) * (c_f2 * lam ^ (-(α + (M : ℝ) + 1 / 2)))) * s ^ M := by ring
        _ = (K_G * c_f2 * lam ^ (-(α + (M : ℝ) + 3 / 2))) * s ^ M := by rw [hlam_comb]
    have hint2_le : ∫ s in a..t, g s ≤
        (K_G * c_f2 / ((M + 1 : ℕ) : ℝ)) * t ^ (M + 1) * lam ^ (-(α + (M : ℝ) + 3 / 2)) := by
      have hle := intervalIntegral.integral_mono_on (le_of_lt ha_lt_t) hg_int2 hmaj2_int hdom2
      have hmaj2_eq : ∫ s in a..t, maj2 s =
          (K_G * c_f2 * lam ^ (-(α + (M : ℝ) + 3 / 2))) * ((t ^ (M + 1) - a ^ (M + 1)) / ((M + 1 : ℕ) : ℝ)) := by
        dsimp only [maj2]
        rw [intervalIntegral.integral_const_mul, integral_pow]
        push_cast; rfl
      rw [hmaj2_eq] at hle
      have hsub : (t ^ (M + 1) - a ^ (M + 1)) / ((M + 1 : ℕ) : ℝ) ≤ t ^ (M + 1) / ((M + 1 : ℕ) : ℝ) := by
        gcongr; linarith [pow_pos ha_pos (M + 1)]
      calc ∫ s in a..t, g s
          ≤ (K_G * c_f2 * lam ^ (-(α + (M : ℝ) + 3 / 2))) * (t ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) :=
            le_trans hle (mul_le_mul_of_nonneg_left hsub (by positivity))
        _ = (K_G * c_f2 / ((M + 1 : ℕ) : ℝ)) * t ^ (M + 1) * lam ^ (-(α + (M : ℝ) + 3 / 2)) := by ring
    refine ⟨hg_int1.trans hg_int2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hg_int1 hg_int2]
    have hw_lg := weightW_ge_large hα M hδ_pos hlam ht (le_of_lt hlt)
    have htr_le : t ^ (M + 1) * lam ^ (-(α + (M : ℝ) + 3 / 2)) ≤ c_lg * weightW α M lam t := by
      calc t ^ (M + 1) * lam ^ (-(α + (M : ℝ) + 3 / 2))
          = c_lg * ((B.δ / (1 + B.δ)) ^ (α + (M : ℝ) + 3 / 2) *
              t ^ (M + 1) * lam ^ (-(α + (M : ℝ) + 3 / 2))) := by
            dsimp only [c_lg]
            have hinv : ((1 + B.δ) / B.δ) ^ (α + (M : ℝ) + 3 / 2) *
                (B.δ / (1 + B.δ)) ^ (α + (M : ℝ) + 3 / 2) = 1 := by
              rw [← Real.mul_rpow (by positivity) (by positivity)]
              have : (1 + B.δ) / B.δ * (B.δ / (1 + B.δ)) = 1 := by
                field_simp [ne_of_gt hδ_pos, ne_of_gt (by linarith : 0 < 1 + B.δ)]
              rw [this, Real.one_rpow]
            calc t ^ (M + 1) * lam ^ (-(α + (M : ℝ) + 3 / 2))
                = 1 * (t ^ (M + 1) * lam ^ (-(α + (M : ℝ) + 3 / 2))) := (one_mul _).symm
              _ = (((1 + B.δ) / B.δ) ^ (α + (M : ℝ) + 3 / 2) *
                    (B.δ / (1 + B.δ)) ^ (α + (M : ℝ) + 3 / 2)) *
                    (t ^ (M + 1) * lam ^ (-(α + (M : ℝ) + 3 / 2))) := by rw [hinv]
              _ = _ := by ring
        _ ≤ c_lg * weightW α M lam t := mul_le_mul_of_nonneg_left hw_lg (le_of_lt hc_lg_pos)
    calc (∫ s in (0 : ℝ)..a, g s) + (∫ s in a..t, g s)
        ≤ (K_G * c_f1 * B.δ ^ (α - pExp α + (M : ℝ) + 1) / (α - pExp α + 2 * (M : ℝ) + 2) +
            K_G * c_f2 / ((M + 1 : ℕ) : ℝ)) * (t ^ (M + 1) * lam ^ (-(α + (M : ℝ) + 3 / 2))) := by
          linarith
      _ ≤ (K_G * c_f1 * B.δ ^ (α - pExp α + (M : ℝ) + 1) / (α - pExp α + 2 * (M : ℝ) + 2) +
            K_G * c_f2 / ((M + 1 : ℕ) : ℝ)) * (c_lg * weightW α M lam t) :=
          mul_le_mul_of_nonneg_left htr_le (by positivity)
      _ = (c_lg * (K_G * c_f1 * B.δ ^ (α - pExp α + (M : ℝ) + 1) / (α - pExp α + 2 * (M : ℝ) + 2) +
            K_G * c_f2 / ((M + 1 : ℕ) : ℝ))) * weightW α M lam t := by ring
      _ ≤ C * weightW α M lam t := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (weightW_pos α M hlam ht))
          dsimp only [C]; linarith [le_max_right (K_G * c_f1 / (α - pExp α + 2 * (M : ℝ) + 2) * c_sm)
            (c_lg * (K_G * c_f1 * B.δ ^ (α - pExp α + (M : ℝ) + 1) / (α - pExp α + 2 * (M : ℝ) + 2) +
              K_G * c_f2 / ((M + 1 : ℕ) : ℝ)))]

/-- Unweighted homogeneous Volterra bound:
`∫_0^t |greenK(λ; t, s)| * weightW(λ, s) ds ≤ C₀ * t^2 * weightW(λ, t)` uniformly in `λ > 0, t > 0`. -/
lemma greenK_hom_unweighted_bound {α : ℝ} (hα : -1 < α) (B : BesselKernel α) (M : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ lam t : ℝ, 0 < lam → 0 < t →
      IntervalIntegrable (fun s => |greenK α B.y2 lam t s| * weightW α M lam s) volume 0 t ∧
      ∫ s in (0 : ℝ)..t, |greenK α B.y2 lam t s| * weightW α M lam s ≤
        C₀ * t ^ 2 * weightW α M lam t := by
  obtain ⟨K_G, hKG_pos, hG1, hG2, hG3⟩ := greenK_bounds hα B
  have hexp_gt : -1 < α - pExp α + 2 * (M : ℝ) + 3 := by
    linarith [pExp_int_cond hα, Nat.cast_nonneg (α := ℝ) M]
  have hden_pos : 0 < α - pExp α + 2 * (M : ℝ) + 4 := by linarith
  have hδ_pos := B.hδ_pos
  have hδ_le1 := B.hδ_le1
  let c_sm : ℝ := (2 : ℝ) ^ (α + (M : ℝ) + 3 / 2)
  let c_lg : ℝ := ((1 + B.δ) / B.δ) ^ (α + (M : ℝ) + 3 / 2)
  let C₀ : ℝ := max (K_G / (α - pExp α + 2 * (M : ℝ) + 4) * c_sm)
    (c_lg * (K_G * B.δ ^ (α - pExp α + (M : ℝ) + 1) / (α - pExp α + 2 * (M : ℝ) + 4)) + K_G / B.δ) + 1
  refine ⟨C₀, by positivity, fun lam t hlam ht => ?_⟩
  let g : ℝ → ℝ := fun s => |greenK α B.y2 lam t s| * weightW α M lam s
  have hg_cont : ContinuousOn g (Set.Ioc 0 t) := by
    intro s hs
    have hls : 0 < lam * s := mul_pos hlam hs.1
    have hG_c : ContinuousAt (fun u => greenK α B.y2 lam t u) s := by
      unfold greenK
      have hJ : ContinuousAt (fun u => scriptJ α (lam * u)) s :=
        (hasDerivAt_scriptJ hα hls).continuousAt.comp (continuousAt_const.mul continuousAt_id)
      have hY : ContinuousAt (fun u => B.y2 (lam * u)) s :=
        (B.hy2_d1 _ hls).continuousAt.comp (continuousAt_const.mul continuousAt_id)
      exact ((hJ.mul continuousAt_const).sub (continuousAt_const.mul hY)).div_const lam
    have hw_c : ContinuousAt (weightW α M lam) s := by
      have hEq : weightW α M lam =ᶠ[𝓝 s] fun u =>
          u ^ (α + 2 * (M : ℝ) + 5 / 2) / (1 + lam * u) ^ (α + (M : ℝ) + 3 / 2) := by
        filter_upwards [Ioi_mem_nhds hs.1] with u hu
        exact weightW_of_pos α M lam hu
      have h1ls : 0 < 1 + lam * s := by linarith [mul_pos hlam hs.1]
      have hnum : ContinuousAt (fun u : ℝ => u ^ (α + 2 * (M : ℝ) + 5 / 2)) s :=
        Real.continuousAt_rpow_const s _ (Or.inl (ne_of_gt hs.1))
      have hlin : ContinuousAt (fun u : ℝ => 1 + lam * u) s := by fun_prop
      have hden : ContinuousAt (fun u : ℝ => (1 + lam * u) ^ (α + (M : ℝ) + 3 / 2)) s :=
        hlin.rpow_const (Or.inl (ne_of_gt h1ls))
      exact (hnum.div hden (ne_of_gt (Real.rpow_pos_of_pos h1ls _))).congr hEq.symm
    exact (hG_c.abs.mul hw_c).continuousWithinAt
  have hrpow_int : ∀ b : ℝ, 0 ≤ b →
      IntervalIntegrable (fun s : ℝ => s ^ (α - pExp α + 2 * (M : ℝ) + 3)) volume 0 b := fun b _ =>
    intervalIntegral.intervalIntegrable_rpow' hexp_gt
  have hrpow_val : ∀ b : ℝ, 0 < b →
      ∫ s in (0 : ℝ)..b, s ^ (α - pExp α + 2 * (M : ℝ) + 3) =
        b ^ (α - pExp α + 2 * (M : ℝ) + 4) / (α - pExp α + 2 * (M : ℝ) + 4) := by
    intro b hb
    have hadd : α - pExp α + 2 * (M : ℝ) + 3 + 1 = α - pExp α + 2 * (M : ℝ) + 4 := by ring
    rw [integral_rpow (Or.inl hexp_gt), hadd, Real.zero_rpow (ne_of_gt hden_pos), sub_zero]
  by_cases hlt : lam * t ≤ B.δ
  · let maj : ℝ → ℝ := fun s => K_G * t ^ (pExp α + 1 / 2) * s ^ (α - pExp α + 2 * (M : ℝ) + 3)
    have hmaj_int : IntervalIntegrable maj volume 0 t := (hrpow_int t (le_of_lt ht)).const_mul _
    have hdom : ∀ s ∈ Set.Ioc 0 t, g s ≤ maj s := by
      intro s hs
      have hs_pos : 0 < s := hs.1
      dsimp only [g, maj]
      calc |greenK α B.y2 lam t s| * weightW α M lam s
          ≤ (K_G * t ^ (pExp α + 1 / 2) * s ^ (-pExp α + 1 / 2)) * s ^ (α + 2 * (M : ℝ) + 5 / 2) :=
            mul_le_mul (hG1 lam t s hlam hs.1 hs.2 hlt) (weightW_le_rpow hα M hlam hs.1)
              (le_of_lt (weightW_pos α M hlam hs.1)) (by positivity)
        _ = K_G * t ^ (pExp α + 1 / 2) * (s ^ (-pExp α + 1 / 2) * s ^ (α + 2 * (M : ℝ) + 5 / 2)) := by ring
        _ = K_G * t ^ (pExp α + 1 / 2) * s ^ (α - pExp α + 2 * (M : ℝ) + 3) := by
            rw [← Real.rpow_add hs.1]
            exact congrArg (fun e => K_G * t ^ (pExp α + 1 / 2) * s ^ e) (by ring)
    have hg_int : IntervalIntegrable g volume 0 t := by
      refine hmaj_int.mono_fun' ?_ ?_
      · rw [Set.uIoc_of_le (le_of_lt ht)]
        exact hg_cont.aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
        rw [Set.uIoc_of_le (le_of_lt ht)] at hs
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (le_of_lt (weightW_pos α M hlam hs.1)))]
        exact hdom s hs
    refine ⟨hg_int, ?_⟩
    have hle : ∫ s in (0 : ℝ)..t, g s ≤ ∫ s in (0 : ℝ)..t, maj s := by
      refine intervalIntegral.integral_mono_ae_restrict (le_of_lt ht) hg_int hmaj_int ?_
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hdom s hs
    have hmaj_eq : ∫ s in (0 : ℝ)..t, maj s =
        (K_G / (α - pExp α + 2 * (M : ℝ) + 4)) * t ^ 2 * t ^ (α + 2 * (M : ℝ) + 5 / 2) := by
      dsimp only [maj]
      rw [intervalIntegral.integral_const_mul, hrpow_val t ht]
      have hpow : t ^ (pExp α + 1 / 2) * t ^ (α - pExp α + 2 * (M : ℝ) + 4) =
          t ^ 2 * t ^ (α + 2 * (M : ℝ) + 5 / 2) := by
        rw [← Real.rpow_add ht, ← Real.rpow_natCast t 2, ← Real.rpow_add ht]
        exact congrArg (t ^ ·) (by norm_num; ring)
      calc K_G * t ^ (pExp α + 1 / 2) * (t ^ (α - pExp α + 2 * (M : ℝ) + 4) / (α - pExp α + 2 * (M : ℝ) + 4))
          = (K_G / (α - pExp α + 2 * (M : ℝ) + 4)) *
              (t ^ (pExp α + 1 / 2) * t ^ (α - pExp α + 2 * (M : ℝ) + 4)) := by ring
        _ = (K_G / (α - pExp α + 2 * (M : ℝ) + 4)) * t ^ 2 * t ^ (α + 2 * (M : ℝ) + 5 / 2) := by
            rw [hpow]; ring
    have hw_sm := weightW_ge_small hα M hlam ht (le_trans hlt hδ_le1)
    have htr_le : t ^ (α + 2 * (M : ℝ) + 5 / 2) ≤ c_sm * weightW α M lam t := by
      calc t ^ (α + 2 * (M : ℝ) + 5 / 2)
          = c_sm * ((2 : ℝ) ^ (-(α + (M : ℝ) + 3 / 2)) * t ^ (α + 2 * (M : ℝ) + 5 / 2)) := by
            dsimp only [c_sm]
            rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ c_sm * weightW α M lam t := mul_le_mul_of_nonneg_left hw_sm (by positivity)
    calc ∫ s in (0 : ℝ)..t, g s
        ≤ (K_G / (α - pExp α + 2 * (M : ℝ) + 4)) * t ^ 2 * t ^ (α + 2 * (M : ℝ) + 5 / 2) := by
          rwa [hmaj_eq] at hle
      _ ≤ (K_G / (α - pExp α + 2 * (M : ℝ) + 4)) * t ^ 2 * (c_sm * weightW α M lam t) :=
          mul_le_mul_of_nonneg_left htr_le (by positivity)
      _ = (K_G / (α - pExp α + 2 * (M : ℝ) + 4) * c_sm) * t ^ 2 * weightW α M lam t := by ring
      _ ≤ C₀ * t ^ 2 * weightW α M lam t := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ (sq_nonneg t))
            (le_of_lt (weightW_pos α M hlam ht))
          dsimp only [C₀]
          linarith [le_max_left (K_G / (α - pExp α + 2 * (M : ℝ) + 4) * c_sm)
            (c_lg * (K_G * B.δ ^ (α - pExp α + (M : ℝ) + 1) / (α - pExp α + 2 * (M : ℝ) + 4)) + K_G / B.δ)]
  · push Not at hlt
    let a : ℝ := B.δ / lam
    have ha_pos : 0 < a := div_pos hδ_pos hlam
    have ha_lt_t : a < t := by rw [div_lt_iff₀ hlam]; linarith
    have hla : lam * a = B.δ := by dsimp only [a]; field_simp [ne_of_gt hlam]
    let maj1 : ℝ → ℝ := fun s => K_G * lam ^ (-pExp α - 1 / 2) * s ^ (α - pExp α + 2 * (M : ℝ) + 3)
    have hmaj1_int : IntervalIntegrable maj1 volume 0 a := (hrpow_int a (le_of_lt ha_pos)).const_mul _
    have hdom1 : ∀ s ∈ Set.Ioc 0 a, g s ≤ maj1 s := by
      intro s hs
      have hs_pos : 0 < s := hs.1
      have hls : lam * s ≤ B.δ := by
        calc lam * s ≤ lam * a := mul_le_mul_of_nonneg_left hs.2 (le_of_lt hlam)
          _ = B.δ := hla
      dsimp only [g, maj1]
      have hG := hG2 lam t s hlam hs.1 hls (le_of_lt hlt)
      have hls_pow : (K_G / lam) * (lam * s) ^ (-pExp α + 1 / 2) =
          K_G * lam ^ (-pExp α - 1 / 2) * s ^ (-pExp α + 1 / 2) := by
        rw [Real.mul_rpow (le_of_lt hlam) (le_of_lt hs.1), div_eq_mul_inv, ← Real.rpow_neg_one lam]
        have hlp : lam ^ (-1 : ℝ) * lam ^ (-pExp α + 1 / 2) = lam ^ (-pExp α - 1 / 2) := by
          rw [← Real.rpow_add hlam]; exact congrArg (lam ^ ·) (by ring)
        calc K_G * lam ^ (-1 : ℝ) * (lam ^ (-pExp α + 1 / 2) * s ^ (-pExp α + 1 / 2))
            = K_G * (lam ^ (-1 : ℝ) * lam ^ (-pExp α + 1 / 2)) * s ^ (-pExp α + 1 / 2) := by ring
          _ = K_G * lam ^ (-pExp α - 1 / 2) * s ^ (-pExp α + 1 / 2) := by rw [hlp]
      rw [hls_pow] at hG
      calc |greenK α B.y2 lam t s| * weightW α M lam s
          ≤ (K_G * lam ^ (-pExp α - 1 / 2) * s ^ (-pExp α + 1 / 2)) * s ^ (α + 2 * (M : ℝ) + 5 / 2) :=
            mul_le_mul hG (weightW_le_rpow hα M hlam hs.1) (le_of_lt (weightW_pos α M hlam hs.1)) (by positivity)
        _ = K_G * lam ^ (-pExp α - 1 / 2) * (s ^ (-pExp α + 1 / 2) * s ^ (α + 2 * (M : ℝ) + 5 / 2)) := by ring
        _ = K_G * lam ^ (-pExp α - 1 / 2) * s ^ (α - pExp α + 2 * (M : ℝ) + 3) := by
            rw [← Real.rpow_add hs.1]
            exact congrArg (fun e => K_G * lam ^ (-pExp α - 1 / 2) * s ^ e) (by ring)
    have hg_int1 : IntervalIntegrable g volume 0 a := by
      refine hmaj1_int.mono_fun' ?_ ?_
      · rw [Set.uIoc_of_le (le_of_lt ha_pos)]
        exact (hg_cont.mono (Set.Ioc_subset_Ioc_right (le_of_lt ha_lt_t))).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
        rw [Set.uIoc_of_le (le_of_lt ha_pos)] at hs
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (le_of_lt (weightW_pos α M hlam hs.1)))]
        exact hdom1 s hs
    have hint1_le : ∫ s in (0 : ℝ)..a, g s ≤
        (c_lg * (K_G * B.δ ^ (α - pExp α + (M : ℝ) + 1) / (α - pExp α + 2 * (M : ℝ) + 4))) *
          t ^ 2 * weightW α M lam t := by
      have hle : ∫ s in (0 : ℝ)..a, g s ≤ ∫ s in (0 : ℝ)..a, maj1 s := by
        refine intervalIntegral.integral_mono_ae_restrict (le_of_lt ha_pos) hg_int1 hmaj1_int ?_
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hdom1 s hs
      have hmaj1_eq : ∫ s in (0 : ℝ)..a, maj1 s =
          (K_G * B.δ ^ (α - pExp α + 2 * (M : ℝ) + 4) / (α - pExp α + 2 * (M : ℝ) + 4)) *
            lam ^ (-(α + 2 * (M : ℝ) + 9 / 2)) := by
        dsimp only [maj1]
        rw [intervalIntegral.integral_const_mul, hrpow_val a ha_pos]
        dsimp only [a]
        rw [Real.div_rpow (le_of_lt hδ_pos) (le_of_lt hlam)]
        have hlam_comb : lam ^ (-pExp α - 1 / 2) / lam ^ (α - pExp α + 2 * (M : ℝ) + 4) =
            lam ^ (-(α + 2 * (M : ℝ) + 9 / 2)) := by
          rw [← Real.rpow_sub hlam]; exact congrArg (lam ^ ·) (by ring)
        calc K_G * lam ^ (-pExp α - 1 / 2) *
              (B.δ ^ (α - pExp α + 2 * (M : ℝ) + 4) / lam ^ (α - pExp α + 2 * (M : ℝ) + 4) /
                (α - pExp α + 2 * (M : ℝ) + 4))
            = (K_G * B.δ ^ (α - pExp α + 2 * (M : ℝ) + 4) / (α - pExp α + 2 * (M : ℝ) + 4)) *
                (lam ^ (-pExp α - 1 / 2) / lam ^ (α - pExp α + 2 * (M : ℝ) + 4)) := by ring
          _ = _ := by rw [hlam_comb]
      have hpow_a : B.δ ^ (M + 3) * lam ^ (-(M + 3 : ℝ)) ≤ t ^ (M + 3) := by
        calc B.δ ^ (M + 3) * lam ^ (-(M + 3 : ℝ))
            = (B.δ / lam) ^ (M + 3) := by
              rw [div_pow, div_eq_mul_inv, Real.rpow_neg (le_of_lt hlam),
                show ((M + 3 : ℝ)) = ((M + 3 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
          _ ≤ t ^ (M + 3) := pow_le_pow_left₀ (by positivity) (le_of_lt ha_lt_t) _
      have hsplit_δ : B.δ ^ (α - pExp α + 2 * (M : ℝ) + 4) =
          B.δ ^ (α - pExp α + (M : ℝ) + 1) * B.δ ^ (M + 3) := by
        rw [← Real.rpow_natCast B.δ (M + 3), ← Real.rpow_add hδ_pos]
        exact congrArg (B.δ ^ ·) (by push_cast; ring)
      have hsplit_lam : lam ^ (-(α + 2 * (M : ℝ) + 9 / 2)) =
          lam ^ (-(M + 3 : ℝ)) * lam ^ (-(α + (M : ℝ) + 3 / 2)) := by
        rw [← Real.rpow_add hlam]; exact congrArg (lam ^ ·) (by ring)
      have hw_lg := weightW_ge_large hα M hδ_pos hlam ht (le_of_lt hlt)
      have htr_le : t ^ (M + 1) * lam ^ (-(α + (M : ℝ) + 3 / 2)) ≤ c_lg * weightW α M lam t := by
        have hinv : ((1 + B.δ) / B.δ) ^ (α + (M : ℝ) + 3 / 2) *
            (B.δ / (1 + B.δ)) ^ (α + (M : ℝ) + 3 / 2) = 1 := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          have : (1 + B.δ) / B.δ * (B.δ / (1 + B.δ)) = 1 := by
            field_simp [ne_of_gt hδ_pos, ne_of_gt (by linarith : 0 < 1 + B.δ)]
          rw [this, Real.one_rpow]
        calc t ^ (M + 1) * lam ^ (-(α + (M : ℝ) + 3 / 2))
            = c_lg * ((B.δ / (1 + B.δ)) ^ (α + (M : ℝ) + 3 / 2) *
                t ^ (M + 1) * lam ^ (-(α + (M : ℝ) + 3 / 2))) := by
              dsimp only [c_lg]
              calc t ^ (M + 1) * lam ^ (-(α + (M : ℝ) + 3 / 2))
                  = 1 * (t ^ (M + 1) * lam ^ (-(α + (M : ℝ) + 3 / 2))) := (one_mul _).symm
                _ = (((1 + B.δ) / B.δ) ^ (α + (M : ℝ) + 3 / 2) *
                      (B.δ / (1 + B.δ)) ^ (α + (M : ℝ) + 3 / 2)) *
                      (t ^ (M + 1) * lam ^ (-(α + (M : ℝ) + 3 / 2))) := by rw [hinv]
                _ = _ := by ring
          _ ≤ c_lg * weightW α M lam t := mul_le_mul_of_nonneg_left hw_lg (by positivity)
      calc ∫ s in (0 : ℝ)..a, g s
          ≤ (K_G * B.δ ^ (α - pExp α + 2 * (M : ℝ) + 4) / (α - pExp α + 2 * (M : ℝ) + 4)) *
              lam ^ (-(α + 2 * (M : ℝ) + 9 / 2)) := by rwa [hmaj1_eq] at hle
        _ = (K_G * B.δ ^ (α - pExp α + (M : ℝ) + 1) / (α - pExp α + 2 * (M : ℝ) + 4)) *
              (B.δ ^ (M + 3) * lam ^ (-(M + 3 : ℝ))) * lam ^ (-(α + (M : ℝ) + 3 / 2)) := by
            rw [hsplit_δ, hsplit_lam]; ring
        _ ≤ (K_G * B.δ ^ (α - pExp α + (M : ℝ) + 1) / (α - pExp α + 2 * (M : ℝ) + 4)) *
              t ^ (M + 3) * lam ^ (-(α + (M : ℝ) + 3 / 2)) := by gcongr
        _ = (K_G * B.δ ^ (α - pExp α + (M : ℝ) + 1) / (α - pExp α + 2 * (M : ℝ) + 4)) * t ^ 2 *
              (t ^ (M + 1) * lam ^ (-(α + (M : ℝ) + 3 / 2))) := by
            have : t ^ (M + 3) = t ^ 2 * t ^ (M + 1) := by rw [← pow_add]; congr 1; omega
            rw [this]; ring
        _ ≤ (K_G * B.δ ^ (α - pExp α + (M : ℝ) + 1) / (α - pExp α + 2 * (M : ℝ) + 4)) * t ^ 2 *
              (c_lg * weightW α M lam t) := mul_le_mul_of_nonneg_left htr_le (by positivity)
        _ = (c_lg * (K_G * B.δ ^ (α - pExp α + (M : ℝ) + 1) / (α - pExp α + 2 * (M : ℝ) + 4))) *
              t ^ 2 * weightW α M lam t := by ring
    have hg_int2 : IntervalIntegrable g volume a t :=
      (hg_cont.mono fun s hs => ⟨lt_of_lt_of_le ha_pos hs.1, hs.2⟩).intervalIntegrable_of_Icc (le_of_lt ha_lt_t)
    have hint2_le : ∫ s in a..t, g s ≤ (K_G / B.δ) * t ^ 2 * weightW α M lam t := by
      have hdom2 : ∀ s ∈ Set.Icc a t, g s ≤ (K_G / lam) * weightW α M lam t := by
        intro s hs
        have hs_pos : 0 < s := lt_of_lt_of_le ha_pos hs.1
        have hls : B.δ ≤ lam * s := by
          calc B.δ = lam * a := hla.symm
            _ ≤ lam * s := mul_le_mul_of_nonneg_left hs.1 (le_of_lt hlam)
        exact mul_le_mul (hG3 lam t s hlam hls hs.2) (weightW_mono hα M hlam hs_pos hs.2)
          (le_of_lt (weightW_pos α M hlam hs_pos)) (by positivity)
      have hle := intervalIntegral.integral_mono_on (le_of_lt ha_lt_t) hg_int2 intervalIntegrable_const hdom2
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hta : t - a ≤ t := by linarith
      have hinv_lam : 1 / lam ≤ t / B.δ := by
        rw [div_le_div_iff₀ hlam hδ_pos]; linarith
      calc ∫ s in a..t, g s ≤ (t - a) * ((K_G / lam) * weightW α M lam t) := hle
        _ ≤ t * ((K_G / lam) * weightW α M lam t) := by
            refine mul_le_mul_of_nonneg_right hta
              (mul_nonneg (by positivity) (le_of_lt (weightW_pos α M hlam ht)))
        _ = K_G * t * (1 / lam) * weightW α M lam t := by ring
        _ ≤ K_G * t * (t / B.δ) * weightW α M lam t := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hinv_lam (by positivity))
              (le_of_lt (weightW_pos α M hlam ht))
        _ = (K_G / B.δ) * t ^ 2 * weightW α M lam t := by ring
    refine ⟨hg_int1.trans hg_int2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hg_int1 hg_int2]
    calc (∫ s in (0 : ℝ)..a, g s) + (∫ s in a..t, g s)
        ≤ (c_lg * (K_G * B.δ ^ (α - pExp α + (M : ℝ) + 1) / (α - pExp α + 2 * (M : ℝ) + 4)) + K_G / B.δ) *
            t ^ 2 * weightW α M lam t := by linarith
      _ ≤ C₀ * t ^ 2 * weightW α M lam t := by
          gcongr
          · exact le_of_lt (weightW_pos α M hlam ht)
          · dsimp only [C₀]
            linarith [le_max_right (K_G / (α - pExp α + 2 * (M : ℝ) + 4) * c_sm)
              (c_lg * (K_G * B.δ ^ (α - pExp α + (M : ℝ) + 1) / (α - pExp α + 2 * (M : ℝ) + 4)) + K_G / B.δ)]

/-- Bielecki-weighted contraction estimate: for any `Q > 0`, `T > 0`, `lam₀ > 0`, there exists
`K > 0` (uniform for all `lam ≥ lam₀`) such that
`∫_0^t |greenK(λ; t, s)| * Q * weightW(λ, s) * exp(-K(t - s)) ds ≤ (1/2) * weightW(λ, t)`
for all `lam ≥ lam₀` and `t ∈ (0, T]`. -/
lemma greenK_hom_bielecki_bound {α : ℝ} (hα : -1 < α) (B : BesselKernel α) (M : ℕ)
    {T Q lam₀ : ℝ} (hT : 0 < T) (hQ : 0 < Q) (hlam₀ : 0 < lam₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ lam t : ℝ, lam₀ ≤ lam → 0 < t → t ≤ T →
      ∫ s in (0 : ℝ)..t, |greenK α B.y2 lam t s| *
        (Q * weightW α M lam s * Real.exp (-K * (t - s))) ≤ (1 / 2) * weightW α M lam t := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := greenK_hom_unweighted_bound hα B M
  obtain ⟨K_G, hKG_pos, hG1, hG2, hG3⟩ := greenK_bounds hα B
  let t₁ : ℝ := min T (1 / (2 * Real.sqrt (C₀ * Q) + 1))
  have ht₁_pos : 0 < t₁ := lt_min hT (by positivity)
  have ht₁_sq : C₀ * Q * t₁ ^ 2 ≤ 1 / 4 := by
    have hle : t₁ ≤ 1 / (2 * Real.sqrt (C₀ * Q) + 1) := min_le_right _ _
    have hlt : 2 * Real.sqrt (C₀ * Q) * t₁ ≤ 1 := by
      have hpos : 0 < 2 * Real.sqrt (C₀ * Q) + 1 := by positivity
      have h1 : t₁ * (2 * Real.sqrt (C₀ * Q) + 1) ≤ 1 := (le_div_iff₀ hpos).mp hle
      nlinarith
    have hnn_sq : 0 ≤ 2 * Real.sqrt (C₀ * Q) * t₁ := by positivity
    have hsq : (2 * Real.sqrt (C₀ * Q) * t₁) ^ 2 ≤ 1 ^ 2 := by nlinarith
    have heq : (2 * Real.sqrt (C₀ * Q) * t₁) ^ 2 = 4 * (C₀ * Q * t₁ ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    linarith
  let eps : ℝ := min B.δ (lam₀ * (t₁ / 2))
  have heps_pos : 0 < eps := lt_min B.hδ_pos (by positivity)
  let M_ker : ℝ :=
    Q * max (K_G / lam₀)
      (max ((K_G / lam₀) * max 1 (eps ^ (-pExp α + 1 / 2)))
        (K_G * T ^ (pExp α + 1 / 2) * max (T ^ (-pExp α + 1 / 2)) ((t₁ / 2) ^ (-pExp α + 1 / 2)))) + 1
  have hMker_pos : 0 < M_ker := by positivity
  let K : ℝ := max (4 * M_ker) ((2 / t₁) * (Real.log (4 * C₀ * Q * T ^ 2 + 1) + 1))
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨K, hK_pos, fun lam t hlam_ge ht0 htT => ?_⟩
  have hlam : 0 < lam := lt_of_lt_of_le hlam₀ hlam_ge
  obtain ⟨hu_int, hu_le⟩ := hC₀ lam t hlam ht0
  have hint_exp : IntervalIntegrable (fun s =>
      |greenK α B.y2 lam t s| * (Q * weightW α M lam s * Real.exp (-K * (t - s)))) volume 0 t := by
    have hrew : (fun s => |greenK α B.y2 lam t s| * (Q * weightW α M lam s * Real.exp (-K * (t - s)))) =
        fun s => (Q * Real.exp (-K * (t - s))) * (|greenK α B.y2 lam t s| * weightW α M lam s) := by
      ext s; ring
    rw [hrew]
    refine (hu_int.const_mul Q).mono_fun' ?_ ?_
    · rw [Set.uIoc_of_le (le_of_lt ht0)]
      have hc : Continuous (fun s => Q * Real.exp (-K * (t - s))) := by fun_prop
      exact (hc.aestronglyMeasurable.mul hu_int.1.aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le (le_of_lt ht0)] at hs
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hQ, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (mul_nonneg (abs_nonneg _) (le_of_lt (weightW_pos α M hlam hs.1)))]
      have hexp_le1 : Real.exp (-K * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
      calc Q * Real.exp (-K * (t - s)) * (|greenK α B.y2 lam t s| * weightW α M lam s)
          ≤ Q * 1 * (|greenK α B.y2 lam t s| * weightW α M lam s) := by
            gcongr; exact mul_nonneg (abs_nonneg _) (le_of_lt (weightW_pos α M hlam hs.1))
        _ = Q * (|greenK α B.y2 lam t s| * weightW α M lam s) := by ring
  by_cases htt₁ : t ≤ t₁
  · have h1 : ∫ s in (0 : ℝ)..t, |greenK α B.y2 lam t s| *
        (Q * weightW α M lam s * Real.exp (-K * (t - s))) ≤
        Q * ∫ s in (0 : ℝ)..t, |greenK α B.y2 lam t s| * weightW α M lam s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_ae_restrict (le_of_lt ht0) hint_exp (hu_int.const_mul Q) ?_
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hexp1 : Real.exp (-K * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
      have hnn : 0 ≤ |greenK α B.y2 lam t s| * weightW α M lam s :=
        mul_nonneg (abs_nonneg _) (le_of_lt (weightW_pos α M hlam hs.1))
      calc |greenK α B.y2 lam t s| * (Q * weightW α M lam s * Real.exp (-K * (t - s)))
          = Q * Real.exp (-K * (t - s)) * (|greenK α B.y2 lam t s| * weightW α M lam s) := by ring
        _ ≤ Q * 1 * (|greenK α B.y2 lam t s| * weightW α M lam s) := by gcongr
        _ = Q * (|greenK α B.y2 lam t s| * weightW α M lam s) := by ring
    calc _ ≤ Q * (C₀ * t ^ 2 * weightW α M lam t) := le_trans h1 (mul_le_mul_of_nonneg_left hu_le (le_of_lt hQ))
      _ = (C₀ * Q * t ^ 2) * weightW α M lam t := by ring
      _ ≤ (C₀ * Q * t₁ ^ 2) * weightW α M lam t := by
          gcongr; exact le_of_lt (weightW_pos α M hlam ht0)
      _ ≤ (1 / 4) * weightW α M lam t :=
          mul_le_mul_of_nonneg_right ht₁_sq (le_of_lt (weightW_pos α M hlam ht0))
      _ ≤ (1 / 2) * weightW α M lam t := by linarith [weightW_pos α M hlam ht0]
  · push Not at htt₁
    let a : ℝ := t₁ / 2
    have ha_pos : 0 < a := half_pos ht₁_pos
    have ha_lt_t : a < t := by dsimp only [a]; linarith
    have hint1 : IntervalIntegrable (fun s => |greenK α B.y2 lam t s| *
        (Q * weightW α M lam s * Real.exp (-K * (t - s)))) volume 0 a :=
      hint_exp.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le (le_of_lt ht0)]; exact ⟨le_of_lt ha_pos, le_of_lt ha_lt_t⟩))
    have hint2 : IntervalIntegrable (fun s => |greenK α B.y2 lam t s| *
        (Q * weightW α M lam s * Real.exp (-K * (t - s)))) volume a t :=
      hint_exp.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le (le_of_lt ht0)]; exact ⟨le_of_lt ha_pos, le_of_lt ha_lt_t⟩))
    have hu_int1 : IntervalIntegrable (fun s => |greenK α B.y2 lam t s| * weightW α M lam s) volume 0 a :=
      hu_int.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le (le_of_lt ht0)]; exact ⟨le_of_lt ha_pos, le_of_lt ha_lt_t⟩))
    have hu_int2 : IntervalIntegrable (fun s => |greenK α B.y2 lam t s| * weightW α M lam s) volume a t :=
      hu_int.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le (le_of_lt ht0)]; exact ⟨le_of_lt ha_pos, le_of_lt ha_lt_t⟩))
    -- Part 1: [0, t₁/2]
    have hpart1 : ∫ s in (0 : ℝ)..a, |greenK α B.y2 lam t s| *
        (Q * weightW α M lam s * Real.exp (-K * (t - s))) ≤ (1 / 4) * weightW α M lam t := by
      have hexp_a : Real.exp (-K * (t₁ / 2)) * (C₀ * Q * T ^ 2) ≤ 1 / 4 := by
        have hK_ge : (2 / t₁) * (Real.log (4 * C₀ * Q * T ^ 2 + 1) + 1) ≤ K := le_max_right _ _
        have hprod : Real.log (4 * C₀ * Q * T ^ 2 + 1) ≤ K * (t₁ / 2) := by
          have : (2 / t₁) * (Real.log (4 * C₀ * Q * T ^ 2 + 1) + 1) * (t₁ / 2) =
              Real.log (4 * C₀ * Q * T ^ 2 + 1) + 1 := by field_simp [ne_of_gt ht₁_pos]
          nlinarith
        have h1 : 4 * C₀ * Q * T ^ 2 + 1 ≤ Real.exp (K * (t₁ / 2)) := by
          rw [← Real.exp_log (by positivity : 0 < 4 * C₀ * Q * T ^ 2 + 1)]
          exact Real.exp_le_exp.mpr hprod
        rw [show -K * (t₁ / 2) = -(K * (t₁ / 2)) by ring, Real.exp_neg, inv_mul_eq_div,
          div_le_iff₀ (Real.exp_pos _)]
        linarith
      have hle1 : ∫ s in (0 : ℝ)..a, |greenK α B.y2 lam t s| *
          (Q * weightW α M lam s * Real.exp (-K * (t - s))) ≤
          (Q * Real.exp (-K * (t₁ / 2))) * ∫ s in (0 : ℝ)..a, |greenK α B.y2 lam t s| * weightW α M lam s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_ae_restrict (le_of_lt ha_pos) hint1 (hu_int1.const_mul _) ?_
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hts : t₁ / 2 ≤ t - s := by dsimp only [a] at hs; linarith [hs.2]
        have hexp_le : Real.exp (-K * (t - s)) ≤ Real.exp (-K * (t₁ / 2)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hnn : 0 ≤ |greenK α B.y2 lam t s| * weightW α M lam s :=
          mul_nonneg (abs_nonneg _) (le_of_lt (weightW_pos α M hlam hs.1))
        calc |greenK α B.y2 lam t s| * (Q * weightW α M lam s * Real.exp (-K * (t - s)))
            = Q * Real.exp (-K * (t - s)) * (|greenK α B.y2 lam t s| * weightW α M lam s) := by ring
          _ ≤ Q * Real.exp (-K * (t₁ / 2)) * (|greenK α B.y2 lam t s| * weightW α M lam s) := by gcongr
      have hu_a_le : ∫ s in (0 : ℝ)..a, |greenK α B.y2 lam t s| * weightW α M lam s ≤
          ∫ s in (0 : ℝ)..t, |greenK α B.y2 lam t s| * weightW α M lam s := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hu_int1 hu_int2]
        have hnn2 : 0 ≤ ∫ s in a..t, |greenK α B.y2 lam t s| * weightW α M lam s :=
          intervalIntegral.integral_nonneg (le_of_lt ha_lt_t) fun s hs =>
            mul_nonneg (abs_nonneg _) (le_of_lt (weightW_pos α M hlam (lt_of_lt_of_le ha_pos hs.1)))
        linarith
      calc ∫ s in (0 : ℝ)..a, |greenK α B.y2 lam t s| * (Q * weightW α M lam s * Real.exp (-K * (t - s)))
          ≤ (Q * Real.exp (-K * (t₁ / 2))) * (C₀ * t ^ 2 * weightW α M lam t) :=
            le_trans hle1 (mul_le_mul_of_nonneg_left (le_trans hu_a_le hu_le) (by positivity))
        _ ≤ (Q * Real.exp (-K * (t₁ / 2))) * (C₀ * T ^ 2 * weightW α M lam t) := by
            gcongr; exact le_of_lt (weightW_pos α M hlam ht0)
        _ = (Real.exp (-K * (t₁ / 2)) * (C₀ * Q * T ^ 2)) * weightW α M lam t := by ring
        _ ≤ (1 / 4) * weightW α M lam t :=
            mul_le_mul_of_nonneg_right hexp_a (le_of_lt (weightW_pos α M hlam ht0))
    -- Part 2: [t₁/2, t]
    have hpart2 : ∫ s in a..t, |greenK α B.y2 lam t s| *
        (Q * weightW α M lam s * Real.exp (-K * (t - s))) ≤ (1 / 4) * weightW α M lam t := by
      have hker : ∀ s ∈ Set.Icc a t, |greenK α B.y2 lam t s| * Q ≤ M_ker := by
        intro s hs
        have hs_pos : 0 < s := lt_of_lt_of_le ha_pos hs.1
        have hls_ge : eps ≤ lam * s := by
          calc eps ≤ lam₀ * (t₁ / 2) := min_le_right _ _
            _ ≤ lam * s := mul_le_mul hlam_ge hs.1 (le_of_lt ha_pos) (le_of_lt hlam)
        have hG_le : |greenK α B.y2 lam t s| ≤
            max (K_G / lam₀)
              (max ((K_G / lam₀) * max 1 (eps ^ (-pExp α + 1 / 2)))
                (K_G * T ^ (pExp α + 1 / 2) *
                  max (T ^ (-pExp α + 1 / 2)) ((t₁ / 2) ^ (-pExp α + 1 / 2)))) := by
          by_cases hlsδ : B.δ ≤ lam * s
          · calc |greenK α B.y2 lam t s| ≤ K_G / lam := hG3 lam t s hlam hlsδ hs.2
              _ ≤ K_G / lam₀ := by gcongr
              _ ≤ _ := le_max_left _ _
          · push Not at hlsδ
            by_cases hltδ : B.δ ≤ lam * t
            · have hpow_le : (lam * s) ^ (-pExp α + 1 / 2) ≤ max 1 (eps ^ (-pExp α + 1 / 2)) := by
                by_cases hsign : 0 ≤ -pExp α + 1 / 2
                · calc (lam * s) ^ (-pExp α + 1 / 2) ≤ (1 : ℝ) ^ (-pExp α + 1 / 2) :=
                        Real.rpow_le_rpow (by positivity) (le_trans (le_of_lt hlsδ) B.hδ_le1) hsign
                    _ = 1 := Real.one_rpow _
                    _ ≤ max 1 _ := le_max_left _ _
                · push Not at hsign
                  calc (lam * s) ^ (-pExp α + 1 / 2) ≤ eps ^ (-pExp α + 1 / 2) :=
                        Real.rpow_le_rpow_of_nonpos heps_pos hls_ge (le_of_lt hsign)
                    _ ≤ max 1 _ := le_max_right _ _
              calc |greenK α B.y2 lam t s| ≤ (K_G / lam) * (lam * s) ^ (-pExp α + 1 / 2) :=
                    hG2 lam t s hlam hs_pos (le_of_lt hlsδ) hltδ
                _ ≤ (K_G / lam₀) * max 1 (eps ^ (-pExp α + 1 / 2)) :=
                    mul_le_mul (by gcongr) hpow_le (by positivity) (by positivity)
                _ ≤ _ := le_trans (le_max_left _ _) (le_max_right _ _)
            · push Not at hltδ
              have htp : t ^ (pExp α + 1 / 2) ≤ T ^ (pExp α + 1 / 2) :=
                Real.rpow_le_rpow (le_of_lt ht0) htT (by linarith [pExp_pos α])
              have hsp : s ^ (-pExp α + 1 / 2) ≤
                  max (T ^ (-pExp α + 1 / 2)) ((t₁ / 2) ^ (-pExp α + 1 / 2)) := by
                by_cases hsign : 0 ≤ -pExp α + 1 / 2
                · calc s ^ (-pExp α + 1 / 2) ≤ T ^ (-pExp α + 1 / 2) :=
                        Real.rpow_le_rpow (le_of_lt hs_pos) (le_trans hs.2 htT) hsign
                    _ ≤ max _ _ := le_max_left _ _
                · push Not at hsign
                  calc s ^ (-pExp α + 1 / 2) ≤ (t₁ / 2) ^ (-pExp α + 1 / 2) :=
                        Real.rpow_le_rpow_of_nonpos ha_pos hs.1 (le_of_lt hsign)
                    _ ≤ max _ _ := le_max_right _ _
              calc |greenK α B.y2 lam t s|
                  ≤ K_G * t ^ (pExp α + 1 / 2) * s ^ (-pExp α + 1 / 2) :=
                    hG1 lam t s hlam hs_pos hs.2 (le_of_lt hltδ)
                _ ≤ K_G * T ^ (pExp α + 1 / 2) *
                      max (T ^ (-pExp α + 1 / 2)) ((t₁ / 2) ^ (-pExp α + 1 / 2)) := by
                    gcongr
                _ ≤ _ := le_trans (le_max_right _ _) (le_max_right _ _)
        calc |greenK α B.y2 lam t s| * Q = Q * |greenK α B.y2 lam t s| := mul_comm _ _
          _ ≤ M_ker := by
              dsimp only [M_ker]
              linarith [mul_le_mul_of_nonneg_left hG_le (le_of_lt hQ)]
      have hexp_int : IntervalIntegrable (fun s => Real.exp (-K * (t - s))) volume a t :=
        (by fun_prop : Continuous (fun s => Real.exp (-K * (t - s)))).intervalIntegrable a t
      have hle2 : ∫ s in a..t, |greenK α B.y2 lam t s| *
          (Q * weightW α M lam s * Real.exp (-K * (t - s))) ≤
          (M_ker * weightW α M lam t) * ∫ s in a..t, Real.exp (-K * (t - s)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (le_of_lt ha_lt_t) hint2 (hexp_int.const_mul _) ?_
        intro s hs
        have hs_pos : 0 < s := lt_of_lt_of_le ha_pos hs.1
        have hw_le : weightW α M lam s ≤ weightW α M lam t := weightW_mono hα M hlam hs_pos hs.2
        have hker_s := hker s hs
        calc |greenK α B.y2 lam t s| * (Q * weightW α M lam s * Real.exp (-K * (t - s)))
            = (|greenK α B.y2 lam t s| * Q) * weightW α M lam s * Real.exp (-K * (t - s)) := by ring
          _ ≤ M_ker * weightW α M lam t * Real.exp (-K * (t - s)) := by
              gcongr
              · exact le_of_lt (weightW_pos α M hlam hs_pos)
      have hexp_val : ∫ s in a..t, Real.exp (-K * (t - s)) ≤ 1 / K := by
        have hderiv : ∀ s ∈ Set.uIcc a t,
            HasDerivAt (fun x => Real.exp (-K * (t - x)) / K) (Real.exp (-K * (t - s))) s := by
          intro s _
          have h1 : HasDerivAt (fun x => -K * (t - x)) K s := by
            have h0 : HasDerivAt (fun x => t - x) (-1) s := by
              simpa using (hasDerivAt_const s t).fun_sub (hasDerivAt_id s)
            have h0' := (hasDerivAt_const s (-K)).fun_mul h0
            have hv : 0 * (t - s) + -K * -1 = K := by ring
            rw [hv] at h0'; exact h0'
          have h2 : HasDerivAt (fun x => Real.exp (-K * (t - x))) (Real.exp (-K * (t - s)) * K) s :=
            h1.exp
          have h3 := h2.div_const K
          have hv : Real.exp (-K * (t - s)) * K / K = Real.exp (-K * (t - s)) := by
            field_simp [ne_of_gt hK_pos]
          rw [hv] at h3; exact h3
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hexp_int]
        have hsub : Real.exp (-K * (t - t)) / K - Real.exp (-K * (t - a)) / K =
            1 / K - Real.exp (-K * (t - a)) / K := by
          simp
        rw [hsub]
        have hnn : 0 ≤ Real.exp (-K * (t - a)) / K := by positivity
        linarith
      have hMK : M_ker * (1 / K) ≤ 1 / 4 := by
        have hK4 : 4 * M_ker ≤ K := le_max_left _ _
        rw [mul_one_div, div_le_iff₀ hK_pos]
        linarith
      calc ∫ s in a..t, |greenK α B.y2 lam t s| * (Q * weightW α M lam s * Real.exp (-K * (t - s)))
          ≤ (M_ker * weightW α M lam t) * (1 / K) :=
            le_trans hle2 (mul_le_mul_of_nonneg_left hexp_val
              (mul_nonneg (le_of_lt hMker_pos) (le_of_lt (weightW_pos α M hlam ht0))))
        _ = (M_ker * (1 / K)) * weightW α M lam t := by ring
        _ ≤ (1 / 4) * weightW α M lam t :=
            mul_le_mul_of_nonneg_right hMK (le_of_lt (weightW_pos α M hlam ht0))
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    linarith

/-- Split integrability and continuity for the Bessel Volterra operator acting on a continuous
function `h` on `(0, T]` with `|h s| ≤ A * s^(α + 2M + 1/2)`. -/
lemma volterra_split_integrable {α : ℝ} (hα : -1 < α) (B : BesselKernel α) (M : ℕ)
    {lam T A : ℝ} (hlam : 0 < lam) (hT : 0 < T) (_hA : 0 ≤ A)
    {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Ioc 0 T))
    (hh_bd : ∀ s ∈ Set.Ioc 0 T, |h s| ≤ A * s ^ (α + 2 * (M : ℝ) + 1 / 2)) :
    IntervalIntegrable (fun s => scriptJ α (lam * s) * h s) volume 0 T ∧
    IntervalIntegrable (fun s => B.y2 (lam * s) * h s) volume 0 T ∧
    (∀ t ∈ Set.Ioc 0 T,
      (B.y2 (lam * t) / lam) * (∫ s in (0 : ℝ)..t, scriptJ α (lam * s) * h s) -
      (scriptJ α (lam * t) / lam) * (∫ s in (0 : ℝ)..t, B.y2 (lam * s) * h s) =
      ∫ s in (0 : ℝ)..t, greenK α B.y2 lam t s * h s) ∧
    ContinuousOn (fun t =>
      (B.y2 (lam * t) / lam) * (∫ s in (0 : ℝ)..t, scriptJ α (lam * s) * h s) -
      (scriptJ α (lam * t) / lam) * (∫ s in (0 : ℝ)..t, B.y2 (lam * s) * h s)) (Set.Ioc 0 T) := by
  have hJ_cont : ContinuousOn (fun s => scriptJ α (lam * s)) (Set.Ioc 0 T) := fun s hs =>
    ((hasDerivAt_scriptJ hα (mul_pos hlam hs.1)).continuousAt.comp
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hY_cont : ContinuousOn (fun s => B.y2 (lam * s)) (Set.Ioc 0 T) := fun s hs =>
    ((B.hy2_d1 _ (mul_pos hlam hs.1)).continuousAt.comp
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  let a : ℝ := min T (B.δ / lam)
  have ha_pos : 0 < a := lt_min hT (div_pos B.hδ_pos hlam)
  have ha_leT : a ≤ T := min_le_left _ _
  have hla : lam * a ≤ B.δ := by
    calc lam * a ≤ lam * (B.δ / lam) := mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hlam)
      _ = B.δ := by field_simp [ne_of_gt hlam]
  have hintJ_0a : IntervalIntegrable (fun s => scriptJ α (lam * s) * h s) volume 0 a := by
    have hexp : -1 < 2 * α + 2 * (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have hmaj : IntervalIntegrable
        (fun s => (B.C_J * lam ^ (α + 1 / 2) * A) * s ^ (2 * α + 2 * (M : ℝ) + 1)) volume 0 a :=
      (intervalIntegral.intervalIntegrable_rpow' hexp).const_mul _
    refine hmaj.mono_fun' ?_ ?_
    · rw [Set.uIoc_of_le (le_of_lt ha_pos)]
      exact ((hJ_cont.mul hh_cont).mono (Set.Ioc_subset_Ioc_right ha_leT)).aestronglyMeasurable
        measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le (le_of_lt ha_pos)] at hs
      have hs_pos : 0 < s := hs.1
      have hls_le : lam * s ≤ B.δ := le_trans (mul_le_mul_of_nonneg_left hs.2 (le_of_lt hlam)) hla
      rw [Real.norm_eq_abs, abs_mul]
      have hJs := B.hJ_small (lam * s) (mul_pos hlam hs_pos) hls_le
      rw [Real.mul_rpow (le_of_lt hlam) (le_of_lt hs_pos)] at hJs
      have hhs := hh_bd s ⟨hs_pos, le_trans hs.2 ha_leT⟩
      have hCJ := B.hCJ_pos
      calc |scriptJ α (lam * s)| * |h s|
          ≤ (B.C_J * (lam ^ (α + 1 / 2) * s ^ (α + 1 / 2))) * (A * s ^ (α + 2 * (M : ℝ) + 1 / 2)) :=
            mul_le_mul hJs hhs (abs_nonneg _) (by positivity)
        _ = (B.C_J * lam ^ (α + 1 / 2) * A) * (s ^ (α + 1 / 2) * s ^ (α + 2 * (M : ℝ) + 1 / 2)) := by ring
        _ = (B.C_J * lam ^ (α + 1 / 2) * A) * s ^ (2 * α + 2 * (M : ℝ) + 1) := by
            rw [← Real.rpow_add hs_pos]
            exact congrArg (fun e => (B.C_J * lam ^ (α + 1 / 2) * A) * s ^ e) (by ring)
  have hintY_0a : IntervalIntegrable (fun s => B.y2 (lam * s) * h s) volume 0 a := by
    have hexp : -1 < α - pExp α + 2 * (M : ℝ) + 1 := by
      linarith [pExp_int_cond hα, Nat.cast_nonneg (α := ℝ) M]
    have hmaj : IntervalIntegrable
        (fun s => (B.C_Y * lam ^ (-pExp α + 1 / 2) * A) * s ^ (α - pExp α + 2 * (M : ℝ) + 1)) volume 0 a :=
      (intervalIntegral.intervalIntegrable_rpow' hexp).const_mul _
    refine hmaj.mono_fun' ?_ ?_
    · rw [Set.uIoc_of_le (le_of_lt ha_pos)]
      exact ((hY_cont.mul hh_cont).mono (Set.Ioc_subset_Ioc_right ha_leT)).aestronglyMeasurable
        measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le (le_of_lt ha_pos)] at hs
      have hs_pos : 0 < s := hs.1
      have hls_le : lam * s ≤ B.δ := le_trans (mul_le_mul_of_nonneg_left hs.2 (le_of_lt hlam)) hla
      rw [Real.norm_eq_abs, abs_mul]
      have hYs := B.hy2_small_p (lam * s) (mul_pos hlam hs_pos) hls_le
      rw [Real.mul_rpow (le_of_lt hlam) (le_of_lt hs_pos)] at hYs
      have hhs := hh_bd s ⟨hs_pos, le_trans hs.2 ha_leT⟩
      have hCY := B.hCY_pos
      calc |B.y2 (lam * s)| * |h s|
          ≤ (B.C_Y * (lam ^ (-pExp α + 1 / 2) * s ^ (-pExp α + 1 / 2))) *
              (A * s ^ (α + 2 * (M : ℝ) + 1 / 2)) :=
            mul_le_mul hYs hhs (abs_nonneg _) (by positivity)
        _ = (B.C_Y * lam ^ (-pExp α + 1 / 2) * A) *
              (s ^ (-pExp α + 1 / 2) * s ^ (α + 2 * (M : ℝ) + 1 / 2)) := by ring
        _ = (B.C_Y * lam ^ (-pExp α + 1 / 2) * A) * s ^ (α - pExp α + 2 * (M : ℝ) + 1) := by
            rw [← Real.rpow_add hs_pos]
            exact congrArg (fun e => (B.C_Y * lam ^ (-pExp α + 1 / 2) * A) * s ^ e) (by ring)
  have hintJ_aT : IntervalIntegrable (fun s => scriptJ α (lam * s) * h s) volume a T :=
    ((hJ_cont.mul hh_cont).mono fun s hs => ⟨lt_of_lt_of_le ha_pos hs.1, hs.2⟩).intervalIntegrable_of_Icc ha_leT
  have hintY_aT : IntervalIntegrable (fun s => B.y2 (lam * s) * h s) volume a T :=
    ((hY_cont.mul hh_cont).mono fun s hs => ⟨lt_of_lt_of_le ha_pos hs.1, hs.2⟩).intervalIntegrable_of_Icc ha_leT
  have hintJ : IntervalIntegrable (fun s => scriptJ α (lam * s) * h s) volume 0 T := hintJ_0a.trans hintJ_aT
  have hintY : IntervalIntegrable (fun s => B.y2 (lam * s) * h s) volume 0 T := hintY_0a.trans hintY_aT
  refine ⟨hintJ, hintY, ?_, ?_⟩
  · intro t ht
    have ht_sub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le (le_of_lt ht.1), Set.uIcc_of_le (le_of_lt hT)]
      exact Set.Icc_subset_Icc_right ht.2
    have hJt : IntervalIntegrable (fun s => scriptJ α (lam * s) * h s) volume 0 t := hintJ.mono_set ht_sub
    have hYt : IntervalIntegrable (fun s => B.y2 (lam * s) * h s) volume 0 t := hintY.mono_set ht_sub
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hJt.const_mul _) (hYt.const_mul _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    unfold greenK; ring
  · have hP1 : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, scriptJ α (lam * s) * h s) (Set.Ioc 0 T) := by
      have hi : IntegrableOn (fun s => scriptJ α (lam * s) * h s) (Set.uIcc 0 T) volume := by
        rw [Set.uIcc_of_le (le_of_lt hT)]
        exact hintJ.1.congr_set_ae Ioc_ae_eq_Icc.symm
      have hc := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := T) hi
      rw [Set.uIcc_of_le (le_of_lt hT)] at hc
      exact hc.mono Set.Ioc_subset_Icc_self
    have hP2 : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, B.y2 (lam * s) * h s) (Set.Ioc 0 T) := by
      have hi : IntegrableOn (fun s => B.y2 (lam * s) * h s) (Set.uIcc 0 T) volume := by
        rw [Set.uIcc_of_le (le_of_lt hT)]
        exact hintY.1.congr_set_ae Ioc_ae_eq_Icc.symm
      have hc := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := T) hi
      rw [Set.uIcc_of_le (le_of_lt hT)] at hc
      exact hc.mono Set.Ioc_subset_Icc_self
    exact ((hY_cont.div_const lam).mul hP1).sub ((hJ_cont.div_const lam).mul hP2)

/-- Continuity on `[0, T]` from continuity on `(0, T]` and a power decay bound at `0`. -/
lemma continuousOn_Icc_of_Ioc_bound {T C p : ℝ} (_hT : 0 < T) (hp : 0 < p) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioc 0 T)) (hg0 : g 0 = 0)
    (hg_bd : ∀ t ∈ Set.Ioc 0 T, |g t| ≤ C * t ^ p) :
    ContinuousOn g (Set.Icc 0 T) := by
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    change Tendsto g (𝓝[Set.Icc 0 T] 0) (𝓝 (g 0))
    rw [hg0]
    let C' : ℝ := max C 0
    have hC'_nn : 0 ≤ C' := le_max_right _ _
    have hlim : Tendsto (fun x : ℝ => C' * x ^ p) (𝓝[Set.Icc 0 T] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ => C' * x ^ p) 0 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const 0 p (Or.inr (le_of_lt hp)))
      have h0 : C' * (0 : ℝ) ^ p = 0 := by rw [Real.zero_rpow (ne_of_gt hp), mul_zero]
      simpa [h0] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Icc 0 T))
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.norm_eq_abs]
    by_cases hx0 : x = 0
    · subst hx0; rw [hg0, abs_zero, Real.zero_rpow (ne_of_gt hp), mul_zero]
    · have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      calc |g x| ≤ C * x ^ p := hg_bd x ⟨hxp, hx.2⟩
        _ ≤ C' * x ^ p := mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt (Real.rpow_pos_of_pos hxp p))
  · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hmem : Set.Ioc 0 T ∈ 𝓝[Set.Icc 0 T] t := by
      rw [mem_nhdsWithin]
      refine ⟨Set.Ioi 0, isOpen_Ioi, htp, ?_⟩
      intro x hx
      exact ⟨hx.1, hx.2.2⟩
    exact (hg_cont t ⟨htp, ht.2⟩).mono_of_mem_nhdsWithin hmem

/-- Existence of a bounded continuous Volterra solution `R` to the remainder integral equation
on `[0, T]` with uniform bound `|R t| ≤ C_rem * weightW α M lam t` for all `lam ≥ lam₀`,
expressed in split form ready for direct differentiation on `(0, T]`. -/
lemma exists_volterra_solution {α : ℝ} (hα : -1 < α) (β : ℝ) (B : BesselKernel α) (M : ℕ)
    {T lam₀ : ℝ} (hT : 0 < T) (hlam₀ : 0 < lam₀) :
    ∃ C_rem : ℝ, 0 < C_rem ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      ∃ R : ℝ → ℝ,
        ContinuousOn R (Set.Icc 0 T) ∧
        R 0 = 0 ∧
        (∀ t, 0 < t → t ≤ T → |R t| ≤ C_rem * weightW α M lam t) ∧
        (∀ t, 0 < t → t ≤ T →
          let Φ : ℝ → ℝ := fun s =>
            qReal α β s * R s - s ^ M * FReal α β M s * psi (α + (M : ℝ)) lam s
          IntervalIntegrable (fun s => scriptJ α (lam * s) * Φ s) volume 0 t ∧
          IntervalIntegrable (fun s => B.y2 (lam * s) * Φ s) volume 0 t ∧
          R t = (B.y2 (lam * t) / lam) * (∫ s in (0 : ℝ)..t, scriptJ α (lam * s) * Φ s) -
                (scriptJ α (lam * t) / lam) * (∫ s in (0 : ℝ)..t, B.y2 (lam * s) * Φ s)) := by
  obtain ⟨Q₀, hQ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_qReal α β).continuousOn (s := Set.Icc 0 T))
  let Q : ℝ := max Q₀ 1
  have hQ_pos : 0 < Q := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hQ_bd : ∀ s ∈ Set.Icc 0 T, |qReal α β s| ≤ Q := fun s hs =>
    le_trans (by simpa [Real.norm_eq_abs] using hQ₀ s hs) (le_max_left _ _)
  obtain ⟨CF₀, hCF₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_FReal α β M).continuousOn (s := Set.Icc 0 T))
  let C_F : ℝ := max CF₀ 1
  have hCF_pos : 0 < C_F := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hCF_bd : ∀ s ∈ Set.Icc 0 T, |FReal α β M s| ≤ C_F := fun s hs =>
    le_trans (by simpa [Real.norm_eq_abs] using hCF₀ s hs) (le_max_left _ _)
  have hαM : -1 < α + (M : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨C_ψ, hCψ_pos, hCψ⟩ := psi_bound hαM
  obtain ⟨C_inh, hCinh_pos, hCinh⟩ := greenK_inhom_integral_bound hα B M
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := greenK_hom_unweighted_bound hα B M
  obtain ⟨K, hK_pos, hK⟩ := greenK_hom_bielecki_bound hα B M hT hQ_pos hlam₀
  let C₁ : ℝ := C_F * C_ψ * C_inh
  have hC₁_pos : 0 < C₁ := by positivity
  let C_rem : ℝ := 2 * C₁ * Real.exp (K * T)
  have hCrem_pos : 0 < C_rem := by positivity
  refine ⟨C_rem, hCrem_pos, fun lam hlam_ge => ?_⟩
  have hlam : 0 < lam := lt_of_lt_of_le hlam₀ hlam_ge
  let Φ_of : (ℝ → ℝ) → ℝ → ℝ := fun g s =>
    qReal α β s * g s - s ^ M * FReal α β M s * psi (α + (M : ℝ)) lam s
  let T_op : (ℝ → ℝ) → ℝ → ℝ := fun g t =>
    if t ≤ 0 then 0 else
      (B.y2 (lam * t) / lam) * (∫ s in (0 : ℝ)..t, scriptJ α (lam * s) * Φ_of g s) -
      (scriptJ α (lam * t) / lam) * (∫ s in (0 : ℝ)..t, B.y2 (lam * s) * Φ_of g s)
  -- Helper: Φ_of g satisfies volterra_split_integrable whenever g is continuous on [0, T] and
  -- bounded by M_g * weightW on (0, T].
  have hΦ_ok : ∀ (g : ℝ → ℝ) (M_g : ℝ), 0 ≤ M_g → ContinuousOn g (Set.Icc 0 T) →
      (∀ s ∈ Set.Ioc 0 T, |g s| ≤ M_g * weightW α M lam s) →
      ∃ A : ℝ, 0 ≤ A ∧ ContinuousOn (Φ_of g) (Set.Ioc 0 T) ∧
        ∀ s ∈ Set.Ioc 0 T, |Φ_of g s| ≤ A * s ^ (α + 2 * (M : ℝ) + 1 / 2) := by
    intro g M_g hMg hg_cont hg_bd
    let A : ℝ := Q * M_g * T ^ 2 + C_F * C_ψ * (1 + lam * T) ^ |α + (M : ℝ) + 1 / 2|
    refine ⟨A, by positivity, ?_, ?_⟩
    · have hpsi_c : ContinuousOn (psi (α + (M : ℝ)) lam) (Set.Ioc 0 T) := fun s hs =>
        (hasDerivAt_psi_down hαM hlam hs.1).continuousAt.continuousWithinAt
      have h1 : ContinuousOn (fun s => qReal α β s * g s) (Set.Ioc 0 T) :=
        ((continuous_qReal α β).continuousOn).mul (hg_cont.mono Set.Ioc_subset_Icc_self)
      have h2 : ContinuousOn (fun s => s ^ M * FReal α β M s * psi (α + (M : ℝ)) lam s) (Set.Ioc 0 T) :=
        (((continuous_pow M).continuousOn).mul (continuous_FReal α β M).continuousOn).mul hpsi_c
      exact h1.sub h2
    · intro s hs
      have hs_pos : 0 < s := hs.1
      have hs_Icc : s ∈ Set.Icc 0 T := ⟨le_of_lt hs_pos, hs.2⟩
      have h1 : |qReal α β s * g s| ≤ (Q * M_g * T ^ 2) * s ^ (α + 2 * (M : ℝ) + 1 / 2) := by
        rw [abs_mul]
        have hpow_s : s ^ (α + 2 * (M : ℝ) + 5 / 2) = s ^ 2 * s ^ (α + 2 * (M : ℝ) + 1 / 2) := by
          rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs_pos]
          exact congrArg (s ^ ·) (by norm_num; ring)
        calc |qReal α β s| * |g s|
            ≤ Q * (M_g * weightW α M lam s) :=
              mul_le_mul (hQ_bd s hs_Icc) (hg_bd s hs) (abs_nonneg _) (le_of_lt hQ_pos)
          _ ≤ Q * (M_g * s ^ (α + 2 * (M : ℝ) + 5 / 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (weightW_le_rpow hα M hlam hs_pos) hMg) (le_of_lt hQ_pos)
          _ = Q * M_g * s ^ 2 * s ^ (α + 2 * (M : ℝ) + 1 / 2) := by rw [hpow_s]; ring
          _ ≤ (Q * M_g * T ^ 2) * s ^ (α + 2 * (M : ℝ) + 1 / 2) := by
              gcongr; exact hs.2
      have h2 : |s ^ M * FReal α β M s * psi (α + (M : ℝ)) lam s| ≤
          (C_F * C_ψ * (1 + lam * T) ^ |α + (M : ℝ) + 1 / 2|) * s ^ (α + 2 * (M : ℝ) + 1 / 2) := by
        rw [abs_mul, abs_mul, abs_of_pos (pow_pos hs_pos M)]
        have h1ls_pos : 0 < 1 + lam * s := by positivity
        have h1ls_le : 1 + lam * s ≤ 1 + lam * T := by linarith [mul_le_mul_of_nonneg_left hs.2 (le_of_lt hlam)]
        have hden_bd : (1 + lam * s) ^ (-(α + (M : ℝ) + 1 / 2)) ≤
            (1 + lam * T) ^ |α + (M : ℝ) + 1 / 2| := by
          calc (1 + lam * s) ^ (-(α + (M : ℝ) + 1 / 2))
              ≤ (1 + lam * s) ^ |α + (M : ℝ) + 1 / 2| :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [mul_pos hlam hs_pos]) (neg_le_abs _)
            _ ≤ (1 + lam * T) ^ |α + (M : ℝ) + 1 / 2| :=
                Real.rpow_le_rpow (le_of_lt h1ls_pos) h1ls_le (abs_nonneg _)
        have hpsi_s : |psi (α + (M : ℝ)) lam s| ≤
            C_ψ * (1 + lam * T) ^ |α + (M : ℝ) + 1 / 2| * s ^ (α + (M : ℝ) + 1 / 2) := by
          calc |psi (α + (M : ℝ)) lam s|
              ≤ C_ψ * (s / (1 + lam * s)) ^ (α + (M : ℝ) + 1 / 2) := hCψ lam s hlam hs_pos
            _ = C_ψ * ((1 + lam * s) ^ (-(α + (M : ℝ) + 1 / 2)) * s ^ (α + (M : ℝ) + 1 / 2)) := by
                rw [Real.div_rpow (le_of_lt hs_pos) (le_of_lt h1ls_pos), div_eq_mul_inv,
                  ← Real.rpow_neg (le_of_lt h1ls_pos)]; ring
            _ ≤ C_ψ * ((1 + lam * T) ^ |α + (M : ℝ) + 1 / 2| * s ^ (α + (M : ℝ) + 1 / 2)) := by
                gcongr
            _ = C_ψ * (1 + lam * T) ^ |α + (M : ℝ) + 1 / 2| * s ^ (α + (M : ℝ) + 1 / 2) := by ring
        calc s ^ M * |FReal α β M s| * |psi (α + (M : ℝ)) lam s|
            ≤ s ^ M * C_F * (C_ψ * (1 + lam * T) ^ |α + (M : ℝ) + 1 / 2| * s ^ (α + (M : ℝ) + 1 / 2)) := by
              gcongr; exact hCF_bd s hs_Icc
          _ = (C_F * C_ψ * (1 + lam * T) ^ |α + (M : ℝ) + 1 / 2|) *
                (s ^ (M : ℝ) * s ^ (α + (M : ℝ) + 1 / 2)) := by rw [Real.rpow_natCast]; ring
          _ = (C_F * C_ψ * (1 + lam * T) ^ |α + (M : ℝ) + 1 / 2|) * s ^ (α + 2 * (M : ℝ) + 1 / 2) := by
              rw [← Real.rpow_add hs_pos]
              exact congrArg (fun e => (C_F * C_ψ * (1 + lam * T) ^ |α + (M : ℝ) + 1 / 2|) * s ^ e) (by ring)
      calc |Φ_of g s| ≤ |qReal α β s * g s| + |s ^ M * FReal α β M s * psi (α + (M : ℝ)) lam s| := abs_sub _ _
        _ ≤ (Q * M_g * T ^ 2) * s ^ (α + 2 * (M : ℝ) + 1 / 2) +
              (C_F * C_ψ * (1 + lam * T) ^ |α + (M : ℝ) + 1 / 2|) * s ^ (α + 2 * (M : ℝ) + 1 / 2) :=
            add_le_add h1 h2
        _ = A * s ^ (α + 2 * (M : ℝ) + 1 / 2) := by dsimp only [A]; ring
  -- Helper: difference of T_op applied to two bounded continuous functions
  have hTop_sub : ∀ (g₁ g₂ : ℝ → ℝ) (M₁ M₂ D : ℝ), 0 ≤ M₁ → 0 ≤ M₂ → 0 ≤ D →
      ContinuousOn g₁ (Set.Icc 0 T) → ContinuousOn g₂ (Set.Icc 0 T) →
      (∀ s ∈ Set.Ioc 0 T, |g₁ s| ≤ M₁ * weightW α M lam s) →
      (∀ s ∈ Set.Ioc 0 T, |g₂ s| ≤ M₂ * weightW α M lam s) →
      (∀ s ∈ Set.Ioc 0 T, |g₁ s - g₂ s| ≤ D * Real.exp (K * s) * weightW α M lam s) →
      ∀ t ∈ Set.Ioc 0 T, |T_op g₁ t - T_op g₂ t| ≤ (D / 2) * Real.exp (K * t) * weightW α M lam t := by
    intro g₁ g₂ M₁ M₂ D hM₁ hM₂ hD hg₁_c hg₂_c hg₁_b hg₂_b hdiff t ht
    obtain ⟨A₁, hA₁, hc₁, hb₁⟩ := hΦ_ok g₁ M₁ hM₁ hg₁_c hg₁_b
    obtain ⟨A₂, hA₂, hc₂, hb₂⟩ := hΦ_ok g₂ M₂ hM₂ hg₂_c hg₂_b
    obtain ⟨hJ₁, hY₁, hEq₁, _⟩ := volterra_split_integrable hα B M hlam hT hA₁ hc₁ hb₁
    obtain ⟨hJ₂, hY₂, hEq₂, _⟩ := volterra_split_integrable hα B M hlam hT hA₂ hc₂ hb₂
    have ht_sub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le (le_of_lt ht.1), Set.uIcc_of_le (le_of_lt hT)]
      exact Set.Icc_subset_Icc_right ht.2
    have hK_int : ∀ (g : ℝ → ℝ),
        IntervalIntegrable (fun s => scriptJ α (lam * s) * Φ_of g s) volume 0 T →
        IntervalIntegrable (fun s => B.y2 (lam * s) * Φ_of g s) volume 0 T →
        IntervalIntegrable (fun s => greenK α B.y2 lam t s * Φ_of g s) volume 0 t := by
      intro g hJg hYg
      have hsub := ((hJg.mono_set ht_sub).const_mul (B.y2 (lam * t) / lam)).sub
        ((hYg.mono_set ht_sub).const_mul (scriptJ α (lam * t) / lam))
      refine hsub.congr fun s _ => ?_
      unfold greenK; ring
    have hi1 := hK_int g₁ hJ₁ hY₁
    have hi2 := hK_int g₂ hJ₂ hY₂
    have hTdiff : T_op g₁ t - T_op g₂ t =
        ∫ s in (0 : ℝ)..t, greenK α B.y2 lam t s * (qReal α β s * (g₁ s - g₂ s)) := by
      dsimp only [T_op]
      rw [if_neg (not_le.mpr ht.1), if_neg (not_le.mpr ht.1), hEq₁ t ht, hEq₂ t ht,
        ← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun s _ => ?_
      dsimp only [Φ_of]; ring
    have hi_diff : IntervalIntegrable (fun s => greenK α B.y2 lam t s * (qReal α β s * (g₁ s - g₂ s))) volume 0 t := by
      refine (hi1.sub hi2).congr fun s _ => ?_
      dsimp only [Φ_of]; ring
    have hmaj_int : IntervalIntegrable (fun s =>
        (D * Real.exp (K * t)) * (|greenK α B.y2 lam t s| *
          (Q * weightW α M lam s * Real.exp (-K * (t - s))))) volume 0 t := by
      refine IntervalIntegrable.const_mul ?_ (D * Real.exp (K * t))
      have hu := (hC₀ lam t hlam ht.1).1
      have hrew : (fun s => |greenK α B.y2 lam t s| * (Q * weightW α M lam s * Real.exp (-K * (t - s)))) =
          fun s => (Q * Real.exp (-K * (t - s))) * (|greenK α B.y2 lam t s| * weightW α M lam s) := by
        ext s; ring
      rw [hrew]
      refine (hu.const_mul Q).mono_fun' ?_ ?_
      · rw [Set.uIoc_of_le (le_of_lt ht.1)]
        have hc : Continuous (fun s => Q * Real.exp (-K * (t - s))) := by fun_prop
        exact hc.aestronglyMeasurable.mul hu.1.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
        rw [Set.uIoc_of_le (le_of_lt ht.1)] at hs
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hQ_pos, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (mul_nonneg (abs_nonneg _) (le_of_lt (weightW_pos α M hlam hs.1)))]
        have hexp1 : Real.exp (-K * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
        calc Q * Real.exp (-K * (t - s)) * (|greenK α B.y2 lam t s| * weightW α M lam s)
            ≤ Q * 1 * (|greenK α B.y2 lam t s| * weightW α M lam s) := by
              gcongr; exact mul_nonneg (abs_nonneg _) (le_of_lt (weightW_pos α M hlam hs.1))
          _ = Q * (|greenK α B.y2 lam t s| * weightW α M lam s) := by ring
    rw [hTdiff]
    have h1 : |∫ s in (0 : ℝ)..t, greenK α B.y2 lam t s * (qReal α β s * (g₁ s - g₂ s))| ≤
        ∫ s in (0 : ℝ)..t, (D * Real.exp (K * t)) * (|greenK α B.y2 lam t s| *
          (Q * weightW α M lam s * Real.exp (-K * (t - s)))) := by
      calc _ ≤ ∫ s in (0 : ℝ)..t, |greenK α B.y2 lam t s * (qReal α β s * (g₁ s - g₂ s))| :=
            intervalIntegral.abs_integral_le_integral_abs (le_of_lt ht.1)
        _ ≤ _ := by
            refine intervalIntegral.integral_mono_ae_restrict (le_of_lt ht.1) hi_diff.abs hmaj_int ?_
            rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            have hs_Ioc : s ∈ Set.Ioc 0 T := ⟨hs.1, le_trans hs.2 ht.2⟩
            have hs_Icc : s ∈ Set.Icc 0 T := ⟨le_of_lt hs.1, le_trans hs.2 ht.2⟩
            rw [abs_mul, abs_mul]
            have hexp_eq : Real.exp (K * s) = Real.exp (K * t) * Real.exp (-K * (t - s)) := by
              rw [← Real.exp_add]; congr 1; ring
            calc |greenK α B.y2 lam t s| * (|qReal α β s| * |g₁ s - g₂ s|)
                ≤ |greenK α B.y2 lam t s| * (Q * (D * Real.exp (K * s) * weightW α M lam s)) := by
                  gcongr
                  · exact hQ_bd s hs_Icc
                  · exact hdiff s hs_Ioc
              _ = (D * Real.exp (K * t)) * (|greenK α B.y2 lam t s| *
                    (Q * weightW α M lam s * Real.exp (-K * (t - s)))) := by
                  rw [hexp_eq]; ring
    rw [intervalIntegral.integral_const_mul] at h1
    calc _ ≤ (D * Real.exp (K * t)) * ((1 / 2) * weightW α M lam t) :=
          le_trans h1 (mul_le_mul_of_nonneg_left (hK lam t hlam_ge ht.1 ht.2) (by positivity))
      _ = (D / 2) * Real.exp (K * t) * weightW α M lam t := by ring
  -- Picard sequence
  let Rseq : ℕ → ℝ → ℝ := fun n => Nat.rec (fun _ => 0) (fun _ prev => T_op prev) n
  have hRseq_zero : ∀ n, Rseq n 0 = 0 := by
    intro n
    cases n with
    | zero => rfl
    | succ k => change T_op (Rseq k) 0 = 0; simp [T_op]
  have hPicard : ∀ n : ℕ,
      ContinuousOn (Rseq n) (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Ioc 0 T, |Rseq n t| ≤ (2 - 2 / (2 : ℝ) ^ n) * C₁ * Real.exp (K * t) * weightW α M lam t) ∧
      (∀ t ∈ Set.Ioc 0 T, |Rseq (n + 1) t - Rseq n t| ≤ (C₁ / (2 : ℝ) ^ n) * Real.exp (K * t) * weightW α M lam t) := by
    intro n
    induction n with
    | zero =>
        refine ⟨continuousOn_const, ?_, ?_⟩
        · intro t _; simp [Rseq]
        · intro t ht
          have h0_cont : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Icc 0 T) := continuousOn_const
          obtain ⟨A₀, hA₀, hc₀, hb₀⟩ := hΦ_ok (fun _ => 0) 0 (le_refl 0) h0_cont (fun _ _ => by simp)
          obtain ⟨hJ₀, hY₀, hEq₀, _⟩ := volterra_split_integrable hα B M hlam hT hA₀ hc₀ hb₀
          have ht_sub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
            rw [Set.uIcc_of_le (le_of_lt ht.1), Set.uIcc_of_le (le_of_lt hT)]
            exact Set.Icc_subset_Icc_right ht.2
          have hi0 : IntervalIntegrable (fun s => greenK α B.y2 lam t s * Φ_of (fun _ => 0) s) volume 0 t := by
            have hsub := ((hJ₀.mono_set ht_sub).const_mul (B.y2 (lam * t) / lam)).sub
              ((hY₀.mono_set ht_sub).const_mul (scriptJ α (lam * t) / lam))
            refine hsub.congr fun s _ => ?_
            unfold greenK; ring
          have hR1 : Rseq (0 + 1) t - Rseq 0 t =
              ∫ s in (0 : ℝ)..t, greenK α B.y2 lam t s * Φ_of (fun _ => 0) s := by
            change T_op (fun _ => 0) t - 0 = _
            rw [sub_zero]
            dsimp only [T_op]
            rw [if_neg (not_le.mpr ht.1), hEq₀ t ht]
          rw [hR1]
          obtain ⟨hinh_int, hinh_le⟩ := hCinh lam t hlam ht.1
          have h1 : |∫ s in (0 : ℝ)..t, greenK α B.y2 lam t s * Φ_of (fun _ => 0) s| ≤
              (C_F * C_ψ) * ∫ s in (0 : ℝ)..t, |greenK α B.y2 lam t s| *
                (s ^ M * (s / (1 + lam * s)) ^ (α + (M : ℝ) + 1 / 2)) := by
            rw [← intervalIntegral.integral_const_mul]
            calc _ ≤ ∫ s in (0 : ℝ)..t, |greenK α B.y2 lam t s * Φ_of (fun _ => 0) s| :=
                  intervalIntegral.abs_integral_le_integral_abs (le_of_lt ht.1)
              _ ≤ _ := by
                  refine intervalIntegral.integral_mono_ae_restrict (le_of_lt ht.1) hi0.abs
                    (hinh_int.const_mul (C_F * C_ψ)) ?_
                  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
                  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                  have hs_pos : 0 < s := hs.1
                  have hs_Icc : s ∈ Set.Icc 0 T := ⟨le_of_lt hs_pos, le_trans hs.2 ht.2⟩
                  dsimp only [Φ_of]
                  rw [mul_zero, zero_sub, abs_mul, abs_neg, abs_mul, abs_mul,
                    abs_of_pos (pow_pos hs_pos M)]
                  calc |greenK α B.y2 lam t s| * (s ^ M * |FReal α β M s| * |psi (α + (M : ℝ)) lam s|)
                      ≤ |greenK α B.y2 lam t s| *
                          (s ^ M * C_F * (C_ψ * (s / (1 + lam * s)) ^ (α + (M : ℝ) + 1 / 2))) := by
                        gcongr
                        · exact hCF_bd s hs_Icc
                        · exact hCψ lam s hlam hs_pos
                    _ = (C_F * C_ψ) * (|greenK α B.y2 lam t s| *
                          (s ^ M * (s / (1 + lam * s)) ^ (α + (M : ℝ) + 1 / 2))) := by ring
          have ht_pos : 0 < t := ht.1
          have hexp1 : 1 ≤ Real.exp (K * t) := Real.one_le_exp (by positivity)
          calc _ ≤ (C_F * C_ψ) * (C_inh * weightW α M lam t) :=
                le_trans h1 (mul_le_mul_of_nonneg_left hinh_le (by positivity))
            _ = C₁ * 1 * weightW α M lam t := by dsimp only [C₁]; ring
            _ ≤ C₁ * Real.exp (K * t) * weightW α M lam t := by
                gcongr; exact le_of_lt (weightW_pos α M hlam ht.1)
            _ = (C₁ / (2 : ℝ) ^ (0 : ℕ)) * Real.exp (K * t) * weightW α M lam t := by simp
    | succ k ih =>
        obtain ⟨hc_k, hb_k, hdiff_k⟩ := ih
        have hb_k_unif : ∀ s ∈ Set.Ioc 0 T, |Rseq k s| ≤ C_rem * weightW α M lam s := by
          intro s hs
          have h2le : 2 - 2 / (2 : ℝ) ^ k ≤ 2 := by
            have : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ k := by positivity
            linarith
          have hexp_le : Real.exp (K * s) ≤ Real.exp (K * T) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (le_of_lt hK_pos))
          calc |Rseq k s|
              ≤ (2 - 2 / (2 : ℝ) ^ k) * C₁ * Real.exp (K * s) * weightW α M lam s := hb_k s hs
            _ ≤ 2 * C₁ * Real.exp (K * T) * weightW α M lam s := by
                have hw := le_of_lt (weightW_pos α M hlam hs.1)
                have hprod : 0 ≤ C₁ * Real.exp (K * s) * weightW α M lam s := by positivity
                calc (2 - 2 / (2 : ℝ) ^ k) * C₁ * Real.exp (K * s) * weightW α M lam s
                    = (2 - 2 / (2 : ℝ) ^ k) * (C₁ * Real.exp (K * s) * weightW α M lam s) := by ring
                  _ ≤ 2 * (C₁ * Real.exp (K * s) * weightW α M lam s) :=
                      mul_le_mul_of_nonneg_right h2le hprod
                  _ = 2 * C₁ * Real.exp (K * s) * weightW α M lam s := by ring
                  _ ≤ 2 * C₁ * Real.exp (K * T) * weightW α M lam s := by gcongr
            _ = C_rem * weightW α M lam s := rfl
        have hb_k1 : ∀ t ∈ Set.Ioc 0 T,
            |Rseq (k + 1) t| ≤ (2 - 2 / (2 : ℝ) ^ (k + 1)) * C₁ * Real.exp (K * t) * weightW α M lam t := by
          intro t ht
          have htri : |Rseq (k + 1) t| ≤ |Rseq k t| + |Rseq (k + 1) t - Rseq k t| := by
            calc |Rseq (k + 1) t| = |Rseq k t + (Rseq (k + 1) t - Rseq k t)| := by ring_nf
              _ ≤ |Rseq k t| + |Rseq (k + 1) t - Rseq k t| := abs_add_le _ _
          calc |Rseq (k + 1) t|
              ≤ (2 - 2 / (2 : ℝ) ^ k) * C₁ * Real.exp (K * t) * weightW α M lam t +
                  (C₁ / (2 : ℝ) ^ k) * Real.exp (K * t) * weightW α M lam t :=
                le_trans htri (add_le_add (hb_k t ht) (hdiff_k t ht))
            _ = (2 - 2 / (2 : ℝ) ^ (k + 1)) * C₁ * Real.exp (K * t) * weightW α M lam t := by
                rw [pow_succ]; ring
        have hb_k1_unif : ∀ s ∈ Set.Ioc 0 T, |Rseq (k + 1) s| ≤ C_rem * weightW α M lam s := by
          intro s hs
          have hexp_le : Real.exp (K * s) ≤ Real.exp (K * T) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (le_of_lt hK_pos))
          have h2le : 2 - 2 / (2 : ℝ) ^ (k + 1) ≤ 2 := by
            have : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ (k + 1) := by positivity
            linarith
          calc |Rseq (k + 1) s|
              ≤ (2 - 2 / (2 : ℝ) ^ (k + 1)) * C₁ * Real.exp (K * s) * weightW α M lam s := hb_k1 s hs
            _ ≤ 2 * C₁ * Real.exp (K * T) * weightW α M lam s := by
                have hw := le_of_lt (weightW_pos α M hlam hs.1)
                have hprod : 0 ≤ C₁ * Real.exp (K * s) * weightW α M lam s := by positivity
                calc (2 - 2 / (2 : ℝ) ^ (k + 1)) * C₁ * Real.exp (K * s) * weightW α M lam s
                    = (2 - 2 / (2 : ℝ) ^ (k + 1)) * (C₁ * Real.exp (K * s) * weightW α M lam s) := by ring
                  _ ≤ 2 * (C₁ * Real.exp (K * s) * weightW α M lam s) :=
                      mul_le_mul_of_nonneg_right h2le hprod
                  _ = 2 * C₁ * Real.exp (K * s) * weightW α M lam s := by ring
                  _ ≤ 2 * C₁ * Real.exp (K * T) * weightW α M lam s := by gcongr
            _ = C_rem * weightW α M lam s := rfl
        have hc_k1 : ContinuousOn (Rseq (k + 1)) (Set.Icc 0 T) := by
          obtain ⟨Ak, hAk, hck, hbk⟩ := hΦ_ok (Rseq k) C_rem (le_of_lt hCrem_pos) hc_k hb_k_unif
          have hIoc := (volterra_split_integrable hα B M hlam hT hAk hck hbk).2.2.2
          have hIoc' : ContinuousOn (Rseq (k + 1)) (Set.Ioc 0 T) := by
            refine hIoc.congr fun t ht => ?_
            change T_op (Rseq k) t = _
            dsimp only [T_op]
            rw [if_neg (not_le.mpr ht.1)]
          exact continuousOn_Icc_of_Ioc_bound hT
            (by linarith [Nat.cast_nonneg (α := ℝ) M] : 0 < α + 2 * (M : ℝ) + 5 / 2)
            hIoc' (hRseq_zero (k + 1)) fun t ht =>
              le_trans (hb_k1_unif t ht)
                (mul_le_mul_of_nonneg_left (weightW_le_rpow hα M hlam ht.1) (le_of_lt hCrem_pos))
        refine ⟨hc_k1, hb_k1, fun t ht => ?_⟩
        have hstep := hTop_sub (Rseq (k + 1)) (Rseq k) C_rem C_rem (C₁ / (2 : ℝ) ^ k)
          (le_of_lt hCrem_pos) (le_of_lt hCrem_pos) (by positivity)
          hc_k1 hc_k hb_k1_unif hb_k_unif hdiff_k t ht
        have hrew : C₁ / (2 : ℝ) ^ k / 2 = C₁ / (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
        rw [hrew] at hstep
        exact hstep
  -- Uniform convergence on [0, T]
  let R : ℝ → ℝ := fun t => ∑' n : ℕ, (Rseq (n + 1) t - Rseq n t)
  have hpart : ∀ n t, Rseq n t = ∑ k ∈ Finset.range n, (Rseq (k + 1) t - Rseq k t) := by
    intro n t
    induction n with
    | zero => simp [Rseq]
    | succ k ih => rw [Finset.sum_range_succ, ← ih]; ring
  let M_unif : ℝ := C₁ * Real.exp (K * T) * T ^ (α + 2 * (M : ℝ) + 5 / 2)
  have hsum_bd : Summable (fun n : ℕ => M_unif * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M_unif
  have hUnif : TendstoUniformlyOn Rseq R atTop (Set.Icc 0 T) := by
    have ht := tendstoUniformlyOn_tsum_nat hsum_bd
      (f := fun n t => Rseq (n + 1) t - Rseq n t) (s := Set.Icc 0 T) ?_
    · exact ht.congr (Eventually.of_forall fun n t _ => (hpart n t).symm)
    · intro n t ht
      rw [Real.norm_eq_abs]
      by_cases ht0 : t = 0
      · subst ht0; rw [hRseq_zero (n + 1), hRseq_zero n, sub_self, abs_zero]; positivity
      · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have h1 := (hPicard n).2.2 t ⟨htp, ht.2⟩
        have hw_le : weightW α M lam t ≤ T ^ (α + 2 * (M : ℝ) + 5 / 2) :=
          le_trans (weightW_le_rpow hα M hlam htp)
            (Real.rpow_le_rpow (le_of_lt htp) ht.2 (by linarith [Nat.cast_nonneg (α := ℝ) M]))
        have hexp_le : Real.exp (K * t) ≤ Real.exp (K * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (le_of_lt hK_pos))
        calc |Rseq (n + 1) t - Rseq n t|
            ≤ (C₁ / (2 : ℝ) ^ n) * Real.exp (K * t) * weightW α M lam t := h1
          _ ≤ (C₁ / (2 : ℝ) ^ n) * Real.exp (K * T) * T ^ (α + 2 * (M : ℝ) + 5 / 2) := by
              gcongr; exact le_of_lt (weightW_pos α M hlam htp)
          _ = M_unif * (1 / 2 : ℝ) ^ n := by
              dsimp only [M_unif]; rw [one_div_pow]; ring
  have hR_cont : ContinuousOn R (Set.Icc 0 T) :=
    hUnif.continuousOn ((Eventually.of_forall fun n => (hPicard n).1).frequently)
  have hR_zero : R 0 = 0 := by
    dsimp only [R]
    simp [hRseq_zero]
  have hR_bd : ∀ t, 0 < t → t ≤ T → |R t| ≤ C_rem * weightW α M lam t := by
    intro t ht0 htT
    have hlim : Tendsto (fun n => |Rseq n t|) atTop (𝓝 |R t|) :=
      continuous_abs.continuousAt.tendsto.comp (hUnif.tendsto_at ⟨le_of_lt ht0, htT⟩)
    refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    have h1 := (hPicard n).2.1 t ⟨ht0, htT⟩
    have hexp_le : Real.exp (K * t) ≤ Real.exp (K * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT (le_of_lt hK_pos))
    have h2le : 2 - 2 / (2 : ℝ) ^ n ≤ 2 := by
      have : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ n := by positivity
      linarith
    have hw := le_of_lt (weightW_pos α M hlam ht0)
    have hprod : 0 ≤ C₁ * Real.exp (K * t) * weightW α M lam t := by positivity
    calc |Rseq n t| ≤ (2 - 2 / (2 : ℝ) ^ n) * C₁ * Real.exp (K * t) * weightW α M lam t := h1
      _ = (2 - 2 / (2 : ℝ) ^ n) * (C₁ * Real.exp (K * t) * weightW α M lam t) := by ring
      _ ≤ 2 * (C₁ * Real.exp (K * t) * weightW α M lam t) := mul_le_mul_of_nonneg_right h2le hprod
      _ = 2 * C₁ * Real.exp (K * t) * weightW α M lam t := by ring
      _ ≤ 2 * C₁ * Real.exp (K * T) * weightW α M lam t := by gcongr
      _ = C_rem * weightW α M lam t := rfl
  -- Tail bound |Rseq n s - R s| ≤ (2 * C₁ / 2^n) * exp(K * s) * weightW
  have htail : ∀ (n : ℕ) (s : ℝ), s ∈ Set.Ioc 0 T →
      |Rseq n s - R s| ≤ (2 * C₁ / (2 : ℝ) ^ n) * Real.exp (K * s) * weightW α M lam s := by
    intro n s hs
    have hlim : Tendsto (fun d => |Rseq n s - Rseq (n + d) s|) atTop (𝓝 |Rseq n s - R s|) := by
      have h1 : Tendsto (fun d => Rseq (n + d) s) atTop (𝓝 (R s)) :=
        (hUnif.tendsto_at ⟨le_of_lt hs.1, hs.2⟩).comp
          (by simpa [add_comm] using tendsto_add_atTop_nat n)
      exact continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub h1)
    refine le_of_tendsto hlim (Eventually.of_forall fun d => ?_)
    have hsum_d : ∀ m : ℕ, |Rseq n s - Rseq (n + m) s| ≤
        (2 - 2 / (2 : ℝ) ^ m) * (C₁ / (2 : ℝ) ^ n) * Real.exp (K * s) * weightW α M lam s := by
      intro m
      induction m with
      | zero => simp
      | succ j ih =>
          have htri : |Rseq n s - Rseq (n + (j + 1)) s| ≤
              |Rseq n s - Rseq (n + j) s| + |Rseq (n + j + 1) s - Rseq (n + j) s| := by
            calc |Rseq n s - Rseq (n + (j + 1)) s|
                = |(Rseq n s - Rseq (n + j) s) - (Rseq (n + j + 1) s - Rseq (n + j) s)| := by
                  have : n + (j + 1) = n + j + 1 := by omega
                  rw [this]; ring_nf
              _ ≤ |Rseq n s - Rseq (n + j) s| + |Rseq (n + j + 1) s - Rseq (n + j) s| := abs_sub _ _
          have hstep := (hPicard (n + j)).2.2 s hs
          calc |Rseq n s - Rseq (n + (j + 1)) s|
              ≤ (2 - 2 / (2 : ℝ) ^ j) * (C₁ / (2 : ℝ) ^ n) * Real.exp (K * s) * weightW α M lam s +
                  (C₁ / (2 : ℝ) ^ (n + j)) * Real.exp (K * s) * weightW α M lam s :=
                le_trans htri (add_le_add ih hstep)
            _ = (2 - 2 / (2 : ℝ) ^ (j + 1)) * (C₁ / (2 : ℝ) ^ n) * Real.exp (K * s) * weightW α M lam s := by
                rw [pow_add, pow_succ]; ring
    have h2le : 2 - 2 / (2 : ℝ) ^ d ≤ 2 := by
      have : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ d := by positivity
      linarith
    have hw := le_of_lt (weightW_pos α M hlam hs.1)
    calc |Rseq n s - Rseq (n + d) s|
        ≤ (2 - 2 / (2 : ℝ) ^ d) * (C₁ / (2 : ℝ) ^ n) * Real.exp (K * s) * weightW α M lam s := hsum_d d
      _ ≤ 2 * (C₁ / (2 : ℝ) ^ n) * Real.exp (K * s) * weightW α M lam s := by
          have hnn : 0 ≤ (C₁ / (2 : ℝ) ^ n) * Real.exp (K * s) * weightW α M lam s := by positivity
          nlinarith
      _ = (2 * C₁ / (2 : ℝ) ^ n) * Real.exp (K * s) * weightW α M lam s := by ring
  obtain ⟨AR, hAR, hcR, hbR⟩ := hΦ_ok R C_rem (le_of_lt hCrem_pos) hR_cont fun s hs => hR_bd s hs.1 hs.2
  obtain ⟨hJR, hYR, _, _⟩ := volterra_split_integrable hα B M hlam hT hAR hcR hbR
  refine ⟨R, hR_cont, hR_zero, hR_bd, fun t ht0 htT => ?_⟩
  have ht_sub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le (le_of_lt ht0), Set.uIcc_of_le (le_of_lt hT)]
    exact Set.Icc_subset_Icc_right htT
  refine ⟨hJR.mono_set ht_sub, hYR.mono_set ht_sub, ?_⟩
  have hlim1 : Tendsto (fun n => Rseq (n + 1) t) atTop (𝓝 (R t)) :=
    (hUnif.tendsto_at ⟨le_of_lt ht0, htT⟩).comp (tendsto_add_atTop_nat 1)
  have hlim2 : Tendsto (fun n => Rseq (n + 1) t) atTop (𝓝 (T_op R t)) := by
    rw [Metric.tendsto_atTop]
    have hgeom : Tendsto (fun n : ℕ => (C₁ * Real.exp (K * t) * weightW α M lam t) * (1 / 2 : ℝ) ^ n)
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
        (C₁ * Real.exp (K * t) * weightW α M lam t)
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hgeom) ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hbn : ∀ s ∈ Set.Ioc 0 T, |Rseq n s| ≤ C_rem * weightW α M lam s := by
      intro s hs
      have hexp_le : Real.exp (K * s) ≤ Real.exp (K * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (le_of_lt hK_pos))
      have h2le : 2 - 2 / (2 : ℝ) ^ n ≤ 2 := by
        have : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ n := by positivity
        linarith
      have hw := le_of_lt (weightW_pos α M hlam hs.1)
      have hprod : 0 ≤ C₁ * Real.exp (K * s) * weightW α M lam s := by positivity
      calc |Rseq n s| ≤ (2 - 2 / (2 : ℝ) ^ n) * C₁ * Real.exp (K * s) * weightW α M lam s := (hPicard n).2.1 s hs
        _ = (2 - 2 / (2 : ℝ) ^ n) * (C₁ * Real.exp (K * s) * weightW α M lam s) := by ring
        _ ≤ 2 * (C₁ * Real.exp (K * s) * weightW α M lam s) := mul_le_mul_of_nonneg_right h2le hprod
        _ = 2 * C₁ * Real.exp (K * s) * weightW α M lam s := by ring
        _ ≤ 2 * C₁ * Real.exp (K * T) * weightW α M lam s := by gcongr
        _ = C_rem * weightW α M lam s := rfl
    have hdiff_n := hTop_sub (Rseq n) R C_rem C_rem (2 * C₁ / (2 : ℝ) ^ n)
      (le_of_lt hCrem_pos) (le_of_lt hCrem_pos) (by positivity)
      (hPicard n).1 hR_cont hbn (fun s hs => hR_bd s hs.1 hs.2) (htail n) t ⟨ht0, htT⟩
    have hN_lt := hN n hn
    have hw_pos := weightW_pos α M hlam ht0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN_lt
    calc |Rseq (n + 1) t - T_op R t|
        = |T_op (Rseq n) t - T_op R t| := rfl
      _ ≤ (2 * C₁ / (2 : ℝ) ^ n / 2) * Real.exp (K * t) * weightW α M lam t := hdiff_n
      _ = (C₁ * Real.exp (K * t) * weightW α M lam t) * (1 / 2 : ℝ) ^ n := by rw [one_div_pow]; ring
      _ < ε := hN_lt
  have hEq := tendsto_nhds_unique hlim1 hlim2
  rw [hEq]
  dsimp only [T_op]
  rw [if_neg (not_le.mpr ht0)]

/-! ### Section 6: ODE verification, Liouville transform, `C^2` regularity at `0`, uniqueness, and global existence -/

/-- Differentiating the split Volterra solution twice on `(0, T')` using 1D FTC and `W(scriptJ, y2) = 1`. -/
lemma volterra_sol_hasDerivAt {α : ℝ} (hα : -1 < α) (β : ℝ) (B : BesselKernel α) (M : ℕ)
    {lam T' : ℝ} (hlam : 0 < lam) (_hT' : 0 < T') {R : ℝ → ℝ}
    (hR_cont : ContinuousOn R (Set.Icc 0 T'))
    (hR_eq : ∀ t, 0 < t → t ≤ T' →
      let Φ : ℝ → ℝ := fun s =>
        qReal α β s * R s - s ^ M * FReal α β M s * psi (α + (M : ℝ)) lam s
      IntervalIntegrable (fun s => scriptJ α (lam * s) * Φ s) volume 0 t ∧
      IntervalIntegrable (fun s => B.y2 (lam * s) * Φ s) volume 0 t ∧
      R t = (B.y2 (lam * t) / lam) * (∫ s in (0 : ℝ)..t, scriptJ α (lam * s) * Φ s) -
            (scriptJ α (lam * t) / lam) * (∫ s in (0 : ℝ)..t, B.y2 (lam * s) * Φ s)) :
    ∀ t ∈ Set.Ioo 0 T',
      let Φ : ℝ → ℝ := fun s =>
        qReal α β s * R s - s ^ M * FReal α β M s * psi (α + (M : ℝ)) lam s
      HasDerivAt R
        (deriv B.y2 (lam * t) * (∫ s in (0 : ℝ)..t, scriptJ α (lam * s) * Φ s) -
         deriv (scriptJ α) (lam * t) * (∫ s in (0 : ℝ)..t, B.y2 (lam * s) * Φ s)) t ∧
      HasDerivAt (deriv R)
        (-(lam ^ 2 - (α ^ 2 - 1 / 4) / t ^ 2) * R t + Φ t) t := by
  have hαM : -1 < α + (M : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
  let Φ : ℝ → ℝ := fun s =>
    qReal α β s * R s - s ^ M * FReal α β M s * psi (α + (M : ℝ)) lam s
  let I₁ : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, scriptJ α (lam * s) * Φ s
  let I₂ : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, B.y2 (lam * s) * Φ s
  have hΦ_cont : ContinuousOn Φ (Set.Ioo 0 T') := by
    have hpsi_c : ContinuousOn (psi (α + (M : ℝ)) lam) (Set.Ioo 0 T') := fun s hs =>
      (hasDerivAt_psi_down hαM hlam hs.1).continuousAt.continuousWithinAt
    exact ((continuous_qReal α β).continuousOn.mul (hR_cont.mono Set.Ioo_subset_Icc_self)).sub
      ((((continuous_pow M).continuousOn).mul (continuous_FReal α β M).continuousOn).mul hpsi_c)
  have hJ_cont : ContinuousOn (fun s => scriptJ α (lam * s)) (Set.Ioo 0 T') := fun s hs =>
    ((hasDerivAt_scriptJ hα (mul_pos hlam hs.1)).continuousAt.comp
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hY_cont : ContinuousOn (fun s => B.y2 (lam * s)) (Set.Ioo 0 T') := fun s hs =>
    ((B.hy2_d1 _ (mul_pos hlam hs.1)).continuousAt.comp
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hI₁_d : ∀ t ∈ Set.Ioo 0 T', HasDerivAt I₁ (scriptJ α (lam * t) * Φ t) t := by
    intro t ht
    have hc : ContinuousOn (fun s => scriptJ α (lam * s) * Φ s) (Set.Ioo 0 T') := hJ_cont.mul hΦ_cont
    exact intervalIntegral.integral_hasDerivAt_right (hR_eq t ht.1 (le_of_lt ht.2)).1
      (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hc.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hI₂_d : ∀ t ∈ Set.Ioo 0 T', HasDerivAt I₂ (B.y2 (lam * t) * Φ t) t := by
    intro t ht
    have hc : ContinuousOn (fun s => B.y2 (lam * s) * Φ s) (Set.Ioo 0 T') := hY_cont.mul hΦ_cont
    exact intervalIntegral.integral_hasDerivAt_right (hR_eq t ht.1 (le_of_lt ht.2)).2.1
      (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hc.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hR_d1 : ∀ t ∈ Set.Ioo 0 T',
      HasDerivAt R (deriv B.y2 (lam * t) * I₁ t - deriv (scriptJ α) (lam * t) * I₂ t) t := by
    intro t ht
    have hlt : 0 < lam * t := mul_pos hlam ht.1
    have hEq : R =ᶠ[𝓝 t] fun x => (B.y2 (lam * x) / lam) * I₁ x - (scriptJ α (lam * x) / lam) * I₂ x := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      exact (hR_eq x hx.1 (le_of_lt hx.2)).2.2
    rw [hEq.hasDerivAt_iff]
    have hlin : HasDerivAt (fun x : ℝ => lam * x) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    have hY_d : HasDerivAt (fun x => B.y2 (lam * x) / lam) (deriv B.y2 (lam * t)) t := by
      have h1 := ((B.hy2_d1 (lam * t) hlt).comp t hlin).div_const lam
      have hv : deriv B.y2 (lam * t) * lam / lam = deriv B.y2 (lam * t) := by
        field_simp [ne_of_gt hlam]
      rw [hv] at h1; exact h1
    have hJ_d : HasDerivAt (fun x => scriptJ α (lam * x) / lam) (deriv (scriptJ α) (lam * t)) t := by
      have hJd0 : HasDerivAt (scriptJ α) (deriv (scriptJ α) (lam * t)) (lam * t) := by
        have h := hasDerivAt_scriptJ hα hlt; rwa [← h.deriv] at h
      have h1 := (hJd0.comp t hlin).div_const lam
      have hv : deriv (scriptJ α) (lam * t) * lam / lam = deriv (scriptJ α) (lam * t) := by
        field_simp [ne_of_gt hlam]
      rw [hv] at h1; exact h1
    have hd := (hY_d.fun_mul (hI₁_d t ht)).fun_sub (hJ_d.fun_mul (hI₂_d t ht))
    have hv :
        deriv B.y2 (lam * t) * I₁ t + B.y2 (lam * t) / lam * (scriptJ α (lam * t) * Φ t) -
          (deriv (scriptJ α) (lam * t) * I₂ t + scriptJ α (lam * t) / lam * (B.y2 (lam * t) * Φ t)) =
        deriv B.y2 (lam * t) * I₁ t - deriv (scriptJ α) (lam * t) * I₂ t := by ring
    rw [hv] at hd; exact hd
  intro t ht
  refine ⟨hR_d1 t ht, ?_⟩
  have hlt : 0 < lam * t := mul_pos hlam ht.1
  have hEq : deriv R =ᶠ[𝓝 t] fun x => deriv B.y2 (lam * x) * I₁ x - deriv (scriptJ α) (lam * x) * I₂ x := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact (hR_d1 x hx).deriv
  rw [hEq.hasDerivAt_iff]
  have hlin : HasDerivAt (fun x : ℝ => lam * x) lam t := by
    simpa using (hasDerivAt_id t).const_mul lam
  have hdY_d : HasDerivAt (fun x => deriv B.y2 (lam * x))
      (-(1 - (α ^ 2 - 1 / 4) / (lam * t) ^ 2) * B.y2 (lam * t) * lam) t :=
    (B.hy2_ode (lam * t) hlt).comp t hlin
  have hdJ_d : HasDerivAt (fun x => deriv (scriptJ α) (lam * x))
      (-(1 - (α ^ 2 - 1 / 4) / (lam * t) ^ 2) * scriptJ α (lam * t) * lam) t :=
    (hasDerivAt_deriv_scriptJ hα hlt).comp t hlin
  have hd2 := (hdY_d.fun_mul (hI₁_d t ht)).fun_sub (hdJ_d.fun_mul (hI₂_d t ht))
  have hW := B.hW (lam * t) hlt
  have hRt := (hR_eq t ht.1 (le_of_lt ht.2)).2.2
  have hv :
      -(1 - (α ^ 2 - 1 / 4) / (lam * t) ^ 2) * B.y2 (lam * t) * lam * I₁ t +
        deriv B.y2 (lam * t) * (scriptJ α (lam * t) * Φ t) -
        (-(1 - (α ^ 2 - 1 / 4) / (lam * t) ^ 2) * scriptJ α (lam * t) * lam * I₂ t +
          deriv (scriptJ α) (lam * t) * (B.y2 (lam * t) * Φ t)) =
      -(lam ^ 2 - (α ^ 2 - 1 / 4) / t ^ 2) * R t + Φ t := by
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    have ht_ne : t ≠ 0 := ne_of_gt ht.1
    rw [hRt]
    have h1 : deriv B.y2 (lam * t) * (scriptJ α (lam * t) * Φ t) -
        deriv (scriptJ α) (lam * t) * (B.y2 (lam * t) * Φ t) = Φ t := by
      calc _ = (scriptJ α (lam * t) * deriv B.y2 (lam * t) -
                  deriv (scriptJ α) (lam * t) * B.y2 (lam * t)) * Φ t := by ring
        _ = 1 * Φ t := by rw [hW]
        _ = Φ t := one_mul _
    calc _ = -(1 - (α ^ 2 - 1 / 4) / (lam * t) ^ 2) * lam *
              (B.y2 (lam * t) * I₁ t - scriptJ α (lam * t) * I₂ t) +
              (deriv B.y2 (lam * t) * (scriptJ α (lam * t) * Φ t) -
                deriv (scriptJ α) (lam * t) * (B.y2 (lam * t) * Φ t)) := by ring
      _ = -(1 - (α ^ 2 - 1 / 4) / (lam * t) ^ 2) * lam *
              (B.y2 (lam * t) * I₁ t - scriptJ α (lam * t) * I₂ t) + Φ t := by rw [h1]
      _ = -(lam ^ 2 - (α ^ 2 - 1 / 4) / t ^ 2) *
              (B.y2 (lam * t) / lam * I₁ t - scriptJ α (lam * t) / lam * I₂ t) + Φ t := by
          field_simp [hlam_ne, ht_ne]
  rw [hv] at hd2
  exact hd2

/-- Positivity of `weightA α β t` for `t > 0`. -/
lemma weightA_pos (α β : ℝ) {t : ℝ} (ht : 0 < t) : 0 < weightA α β t := by
  unfold weightA
  exact mul_pos (Real.rpow_pos_of_pos (Real.sinh_pos_iff.mpr ht) _)
    (Real.rpow_pos_of_pos (Real.cosh_pos t) _)

/-- Exact square root formula for `weightA α β t` on `t > 0`. -/
lemma sqrt_weightA_eq (α β : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.sqrt (weightA α β t) = Real.sinh t ^ (α + 1 / 2) * Real.cosh t ^ (β + 1 / 2) := by
  have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hch : 0 < Real.cosh t := Real.cosh_pos t
  have hsq : (Real.sinh t ^ (α + 1 / 2) * Real.cosh t ^ (β + 1 / 2)) ^ 2 = weightA α β t := by
    unfold weightA
    rw [mul_pow, ← Real.rpow_natCast (Real.sinh t ^ _) 2, ← Real.rpow_mul (le_of_lt hsh),
      ← Real.rpow_natCast (Real.cosh t ^ _) 2, ← Real.rpow_mul (le_of_lt hch)]
    norm_num
    congr 1 <;> congr 1 <;> ring
  rw [← hsq, Real.sqrt_sq (by positivity)]

lemma hasDerivAt_weightA (α β : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (weightA α β)
      (((2 * α + 1) * (Real.cosh t / Real.sinh t) + (2 * β + 1) * (Real.sinh t / Real.cosh t)) *
        weightA α β t) t := by
  have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hch : 0 < Real.cosh t := Real.cosh_pos t
  have h1 : HasDerivAt (fun x => Real.sinh x ^ (2 * α + 1))
      (Real.cosh t * (2 * α + 1) * Real.sinh t ^ (2 * α + 1 - 1)) t :=
    (Real.hasDerivAt_sinh t).rpow_const (Or.inl (ne_of_gt hsh))
  have h2 : HasDerivAt (fun x => Real.cosh x ^ (2 * β + 1))
      (Real.sinh t * (2 * β + 1) * Real.cosh t ^ (2 * β + 1 - 1)) t :=
    (Real.hasDerivAt_cosh t).rpow_const (Or.inl (ne_of_gt hch))
  have hm := h1.fun_mul h2
  have hsh_p : Real.sinh t ^ (2 * α + 1 - 1) = Real.sinh t ^ (2 * α + 1) / Real.sinh t := by
    rw [Real.rpow_sub hsh, Real.rpow_one]
  have hch_p : Real.cosh t ^ (2 * β + 1 - 1) = Real.cosh t ^ (2 * β + 1) / Real.cosh t := by
    rw [Real.rpow_sub hch, Real.rpow_one]
  have hv :
      Real.cosh t * (2 * α + 1) * Real.sinh t ^ (2 * α + 1 - 1) * Real.cosh t ^ (2 * β + 1) +
        Real.sinh t ^ (2 * α + 1) * (Real.sinh t * (2 * β + 1) * Real.cosh t ^ (2 * β + 1 - 1)) =
      ((2 * α + 1) * (Real.cosh t / Real.sinh t) + (2 * β + 1) * (Real.sinh t / Real.cosh t)) *
        weightA α β t := by
    rw [hsh_p, hch_p]
    unfold weightA
    field_simp [ne_of_gt hsh, ne_of_gt hch]
  rw [hv] at hm
  exact hm

lemma hasDerivAt_sqrt_weightA (α β : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => Real.sqrt (weightA α β x))
      (((α + 1 / 2) * (Real.cosh t / Real.sinh t) + (β + 1 / 2) * (Real.sinh t / Real.cosh t)) *
        Real.sqrt (weightA α β t)) t := by
  have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hch : 0 < Real.cosh t := Real.cosh_pos t
  have hEq : (fun x => Real.sqrt (weightA α β x)) =ᶠ[𝓝 t]
      fun x => Real.sinh x ^ (α + 1 / 2) * Real.cosh x ^ (β + 1 / 2) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact sqrt_weightA_eq α β hx
  rw [hEq.hasDerivAt_iff]
  have h1 : HasDerivAt (fun x => Real.sinh x ^ (α + 1 / 2))
      (Real.cosh t * (α + 1 / 2) * Real.sinh t ^ (α + 1 / 2 - 1)) t :=
    (Real.hasDerivAt_sinh t).rpow_const (Or.inl (ne_of_gt hsh))
  have h2 : HasDerivAt (fun x => Real.cosh x ^ (β + 1 / 2))
      (Real.sinh t * (β + 1 / 2) * Real.cosh t ^ (β + 1 / 2 - 1)) t :=
    (Real.hasDerivAt_cosh t).rpow_const (Or.inl (ne_of_gt hch))
  have hm := h1.fun_mul h2
  have hsh_p : Real.sinh t ^ (α + 1 / 2 - 1) = Real.sinh t ^ (α + 1 / 2) / Real.sinh t := by
    rw [Real.rpow_sub hsh, Real.rpow_one]
  have hch_p : Real.cosh t ^ (β + 1 / 2 - 1) = Real.cosh t ^ (β + 1 / 2) / Real.cosh t := by
    rw [Real.rpow_sub hch, Real.rpow_one]
  have hv :
      Real.cosh t * (α + 1 / 2) * Real.sinh t ^ (α + 1 / 2 - 1) * Real.cosh t ^ (β + 1 / 2) +
        Real.sinh t ^ (α + 1 / 2) * (Real.sinh t * (β + 1 / 2) * Real.cosh t ^ (β + 1 / 2 - 1)) =
      ((α + 1 / 2) * (Real.cosh t / Real.sinh t) + (β + 1 / 2) * (Real.sinh t / Real.cosh t)) *
        Real.sqrt (weightA α β t) := by
    rw [hsh_p, hch_p, sqrt_weightA_eq α β ht]
    field_simp [ne_of_gt hsh, ne_of_gt hch]
  rw [hv] at hm
  exact hm

lemma hasDerivAt_deriv_sqrt_weightA (α β : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (fun x => Real.sqrt (weightA α β x)))
      (((α ^ 2 - 1 / 4) / t ^ 2 + qReal α β t + (α + β + 1) ^ 2) *
        Real.sqrt (weightA α β t)) t := by
  have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hch : 0 < Real.cosh t := Real.cosh_pos t
  have hEq : deriv (fun x => Real.sqrt (weightA α β x)) =ᶠ[𝓝 t]
      fun x => ((α + 1 / 2) * (Real.cosh x / Real.sinh x) +
        (β + 1 / 2) * (Real.sinh x / Real.cosh x)) * Real.sqrt (weightA α β x) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact (hasDerivAt_sqrt_weightA α β hx).deriv
  rw [hEq.hasDerivAt_iff]
  have hcoth : HasDerivAt (fun x => Real.cosh x / Real.sinh x) (-1 / Real.sinh t ^ 2) t := by
    have h1 := (Real.hasDerivAt_cosh t).fun_div (Real.hasDerivAt_sinh t) (ne_of_gt hsh)
    have hcs : Real.sinh t * Real.sinh t - Real.cosh t * Real.cosh t = -1 := by
      have := Real.cosh_sq_sub_sinh_sq t; nlinarith
    have hv : (Real.sinh t * Real.sinh t - Real.cosh t * Real.cosh t) / Real.sinh t ^ 2 =
        -1 / Real.sinh t ^ 2 := by rw [hcs]
    rw [hv] at h1; exact h1
  have htanh : HasDerivAt (fun x => Real.sinh x / Real.cosh x) (1 / Real.cosh t ^ 2) t := by
    have h1 := (Real.hasDerivAt_sinh t).fun_div (Real.hasDerivAt_cosh t) (ne_of_gt hch)
    have hcs : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
      have := Real.cosh_sq_sub_sinh_sq t; nlinarith
    have hv : (Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2 =
        1 / Real.cosh t ^ 2 := by rw [hcs]
    rw [hv] at h1; exact h1
  have hL : HasDerivAt
      (fun x => (α + 1 / 2) * (Real.cosh x / Real.sinh x) +
        (β + 1 / 2) * (Real.sinh x / Real.cosh x))
      ((α + 1 / 2) * (-1 / Real.sinh t ^ 2) + (β + 1 / 2) * (1 / Real.cosh t ^ 2)) t :=
    (hcoth.const_mul (α + 1 / 2)).fun_add (htanh.const_mul (β + 1 / 2))
  have hm := hL.fun_mul (hasDerivAt_sqrt_weightA α β ht)
  have hv :
      ((α + 1 / 2) * (-1 / Real.sinh t ^ 2) + (β + 1 / 2) * (1 / Real.cosh t ^ 2)) *
        Real.sqrt (weightA α β t) +
      ((α + 1 / 2) * (Real.cosh t / Real.sinh t) + (β + 1 / 2) * (Real.sinh t / Real.cosh t)) *
        (((α + 1 / 2) * (Real.cosh t / Real.sinh t) + (β + 1 / 2) * (Real.sinh t / Real.cosh t)) *
          Real.sqrt (weightA α β t)) =
      ((α ^ 2 - 1 / 4) / t ^ 2 + qReal α β t + (α + β + 1) ^ 2) * Real.sqrt (weightA α β t) := by
    rw [qReal_eq_of_pos α β ht]
    have hcs := Real.cosh_sq_sub_sinh_sq t
    have hch_sq : Real.cosh t ^ 2 = Real.sinh t ^ 2 + 1 := by linarith
    have hsh_ne : Real.sinh t ≠ 0 := ne_of_gt hsh
    have hch_ne : Real.cosh t ≠ 0 := ne_of_gt hch
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have hcoeff :
        (α + 1 / 2) * (-1 / Real.sinh t ^ 2) + (β + 1 / 2) * (1 / Real.cosh t ^ 2) +
          ((α + 1 / 2) * (Real.cosh t / Real.sinh t) + (β + 1 / 2) * (Real.sinh t / Real.cosh t)) ^ 2 =
        (α ^ 2 - 1 / 4) / Real.sinh t ^ 2 + (1 / 4 - β ^ 2) / Real.cosh t ^ 2 + (α + β + 1) ^ 2 := by
      field_simp [hsh_ne, hch_ne]
      rw [hch_sq]
      ring
    have hq_add : (α ^ 2 - 1 / 4) / t ^ 2 +
        ((α ^ 2 - 1 / 4) * (1 / Real.sinh t ^ 2 - 1 / t ^ 2) + (1 / 4 - β ^ 2) / Real.cosh t ^ 2) +
        (α + β + 1) ^ 2 =
        (α ^ 2 - 1 / 4) / Real.sinh t ^ 2 + (1 / 4 - β ^ 2) / Real.cosh t ^ 2 + (α + β + 1) ^ 2 := by
      field_simp [hsh_ne, hch_ne, ht_ne]; ring
    rw [hq_add, ← hcoeff]
    ring
  rw [hv] at hm
  exact hm

/-- Liouville transformation back from the Bessel-perturbed Schrödinger ODE for `u`
to the Jacobi ODE `jacobiOp α β f = -(lam^2 + (α + β + 1)^2) f` and its divergence form. -/
lemma liouville_to_jacobi {α β lam T' : ℝ} {u f : ℝ → ℝ}
    (hu_d1 : ∀ t ∈ Set.Ioo 0 T', HasDerivAt u (deriv u t) t)
    (hu_ode : ∀ t ∈ Set.Ioo 0 T',
      HasDerivAt (deriv u) (-(lam ^ 2 - (α ^ 2 - 1 / 4) / t ^ 2 - qReal α β t) * u t) t)
    (hf_eq : ∀ t ∈ Set.Ioo 0 T', f t = u t / Real.sqrt (weightA α β t)) :
    ∀ t ∈ Set.Ioo 0 T',
      HasDerivAt f (deriv f t) t ∧
      HasDerivAt (deriv f) (deriv (deriv f) t) t ∧
      jacobiOp α β f t = -(lam ^ 2 + (α + β + 1) ^ 2) * f t ∧
      HasDerivAt (fun x => weightA α β x * deriv f x)
        (-(lam ^ 2 + (α + β + 1) ^ 2) * weightA α β t * f t) t := by
  let w : ℝ → ℝ := fun x => Real.sqrt (weightA α β x)
  have hw_pos : ∀ t, 0 < t → 0 < w t := fun t ht => Real.sqrt_pos.mpr (weightA_pos α β ht)
  have hf_d1 : ∀ t ∈ Set.Ioo 0 T',
      HasDerivAt f ((deriv u t * w t - u t * deriv w t) / w t ^ 2) t := by
    intro t ht
    have hEq : f =ᶠ[𝓝 t] fun x => u x / w x := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      exact hf_eq x hx
    rw [hEq.hasDerivAt_iff]
    have hw_d : HasDerivAt w (deriv w t) t := by
      have h := hasDerivAt_sqrt_weightA α β ht.1; rwa [← h.deriv] at h
    exact (hu_d1 t ht).fun_div hw_d (ne_of_gt (hw_pos t ht.1))
  have hf_d2 : ∀ t ∈ Set.Ioo 0 T',
      HasDerivAt (deriv f)
        ((deriv (deriv u) t * w t - u t * deriv (deriv w) t) / w t ^ 2 -
          2 * (deriv w t / w t) * deriv f t) t := by
    intro t ht
    have hEq : deriv f =ᶠ[𝓝 t] fun x => (deriv u x * w x - u x * deriv w x) / w x ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      exact (hf_d1 x hx).deriv
    rw [hEq.hasDerivAt_iff]
    have hw_d1 : HasDerivAt w (deriv w t) t := by
      have h := hasDerivAt_sqrt_weightA α β ht.1; rwa [← h.deriv] at h
    have hw_d2 : HasDerivAt (deriv w) (deriv (deriv w) t) t := by
      have h := hasDerivAt_deriv_sqrt_weightA α β ht.1; rwa [← h.deriv] at h
    have hu_d2 : HasDerivAt (deriv u) (deriv (deriv u) t) t := by
      have h := hu_ode t ht; rwa [← h.deriv] at h
    have hnum : HasDerivAt (fun x => deriv u x * w x - u x * deriv w x)
        (deriv (deriv u) t * w t - u t * deriv (deriv w) t) t := by
      have h := (hu_d2.fun_mul hw_d1).fun_sub ((hu_d1 t ht).fun_mul hw_d2)
      have hv : deriv (deriv u) t * w t + deriv u t * deriv w t -
          (deriv u t * deriv w t + u t * deriv (deriv w) t) =
          deriv (deriv u) t * w t - u t * deriv (deriv w) t := by ring
      rw [hv] at h; exact h
    have hden : HasDerivAt (fun x => w x ^ 2) (2 * w t * deriv w t) t := by
      have h := hw_d1.fun_pow 2
      have hv : (2 : ℕ) * w t ^ (2 - 1) * deriv w t = 2 * w t * deriv w t := by norm_num
      rw [hv] at h; exact h
    have hq := hnum.fun_div hden (ne_of_gt (pow_pos (hw_pos t ht.1) 2))
    have hwt_ne : w t ≠ 0 := ne_of_gt (hw_pos t ht.1)
    have hft1 := (hf_d1 t ht).deriv
    have hv :
        ((deriv (deriv u) t * w t - u t * deriv (deriv w) t) * w t ^ 2 -
          (deriv u t * w t - u t * deriv w t) * (2 * w t * deriv w t)) / (w t ^ 2) ^ 2 =
        (deriv (deriv u) t * w t - u t * deriv (deriv w) t) / w t ^ 2 -
          2 * (deriv w t / w t) * deriv f t := by
      rw [hft1]; field_simp [hwt_ne]
    rw [hv] at hq
    exact hq
  intro t ht
  have h1 : HasDerivAt f (deriv f t) t := by have h := hf_d1 t ht; rwa [← h.deriv] at h
  have h2 : HasDerivAt (deriv f) (deriv (deriv f) t) t := by
    have h := hf_d2 t ht; rwa [← h.deriv] at h
  have hjac : jacobiOp α β f t = -(lam ^ 2 + (α + β + 1) ^ 2) * f t := by
    unfold jacobiOp
    have hA_pos := weightA_pos α β ht.1
    have hwt_pos := hw_pos t ht.1
    have hwt_ne : w t ≠ 0 := ne_of_gt hwt_pos
    have hA_ne : weightA α β t ≠ 0 := ne_of_gt hA_pos
    have hA_ratio : deriv (weightA α β) t / weightA α β t = 2 * (deriv w t / w t) := by
      rw [(hasDerivAt_weightA α β ht.1).deriv, (hasDerivAt_sqrt_weightA α β ht.1).deriv]
      field_simp [hA_ne, hwt_ne]
      ring
    rw [hA_ratio, (hf_d2 t ht).deriv, (hu_ode t ht).deriv,
      (hasDerivAt_deriv_sqrt_weightA α β ht.1).deriv, hf_eq t ht]
    field_simp [hwt_ne]
    ring
  have hdiv : HasDerivAt (fun x => weightA α β x * deriv f x)
      (-(lam ^ 2 + (α + β + 1) ^ 2) * weightA α β t * f t) t := by
    have hA_d : HasDerivAt (weightA α β) (deriv (weightA α β) t) t := by
      have h := hasDerivAt_weightA α β ht.1; rwa [← h.deriv] at h
    have hm := hA_d.fun_mul h2
    have hA_ne : weightA α β t ≠ 0 := ne_of_gt (weightA_pos α β ht.1)
    have hv : deriv (weightA α β) t * deriv f t + weightA α β t * deriv (deriv f) t =
        -(lam ^ 2 + (α + β + 1) ^ 2) * weightA α β t * f t := by
      have h1' : deriv (deriv f) t + (deriv (weightA α β) t / weightA α β t) * deriv f t =
          -(lam ^ 2 + (α + β + 1) ^ 2) * f t := hjac
      have h2' := congrArg (weightA α β t * ·) h1'
      field_simp [hA_ne] at h2'
      linarith
    rw [hv] at hm
    exact hm
  exact ⟨h1, h2, hjac, hdiv⟩

/-- Elementary hyperbolic inequalities on `(0, ∞)`. -/
lemma sinh_div_bounds {t : ℝ} (ht : 0 < t) :
    t ≤ Real.sinh t ∧
    0 ≤ Real.cosh t / Real.sinh t - 1 / t ∧
    Real.cosh t / Real.sinh t - 1 / t ≤ t / 2 ∧
    Real.sinh t / Real.cosh t ≤ t := by
  have hsh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hch_pos : 0 < Real.cosh t := Real.cosh_pos t
  have h1 : t ≤ Real.sinh t := by
    have hd : ∀ x ∈ Set.uIcc 0 t, HasDerivAt (fun s => Real.sinh s - s) (Real.cosh x - 1) x := fun x _ =>
      (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
    have hint : IntervalIntegrable (fun s => Real.cosh s - 1) volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    simp only [Real.sinh_zero, sub_zero] at hftc
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (Real.cosh s - 1) :=
      intervalIntegral.integral_nonneg (le_of_lt ht) fun s _ => by linarith [Real.one_le_cosh s]
    linarith
  have hftc2 : t * Real.cosh t - Real.sinh t = ∫ s in (0 : ℝ)..t, s * Real.sinh s := by
    have hd : ∀ x ∈ Set.uIcc 0 t,
        HasDerivAt (fun s => s * Real.cosh s - Real.sinh s) (x * Real.sinh x) x := by
      intro x _
      have h := ((hasDerivAt_id x).fun_mul (Real.hasDerivAt_cosh x)).fun_sub (Real.hasDerivAt_sinh x)
      simp only [id_eq] at h
      have hv : 1 * Real.cosh x + x * Real.sinh x - Real.cosh x = x * Real.sinh x := by ring
      rw [hv] at h; exact h
    have hint : IntervalIntegrable (fun s => s * Real.sinh s) volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) 0 t
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    simp only [zero_mul, Real.sinh_zero, sub_self, sub_zero] at h
    exact h.symm
  have hnn2 : 0 ≤ t * Real.cosh t - Real.sinh t := by
    rw [hftc2]
    exact intervalIntegral.integral_nonneg (le_of_lt ht) fun s hs =>
      mul_nonneg hs.1 (Real.sinh_nonneg_iff.mpr hs.1)
  have hle2 : t * Real.cosh t - Real.sinh t ≤ (t ^ 2 / 2) * Real.sinh t := by
    rw [hftc2]
    have hmono : ∫ s in (0 : ℝ)..t, s * Real.sinh s ≤ ∫ s in (0 : ℝ)..t, s * Real.sinh t := by
      refine intervalIntegral.integral_mono_on (le_of_lt ht)
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
        (Continuous.intervalIntegrable (by fun_prop) 0 t) fun s hs => ?_
      exact mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr hs.2) hs.1
    have hval : ∫ s in (0 : ℝ)..t, s * Real.sinh t = (t ^ 2 / 2) * Real.sinh t := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      ring
    linarith
  have hsub_eq : Real.cosh t / Real.sinh t - 1 / t = (t * Real.cosh t - Real.sinh t) / (t * Real.sinh t) := by
    field_simp [ne_of_gt ht, ne_of_gt hsh_pos]
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [hsub_eq]; exact div_nonneg hnn2 (le_of_lt (mul_pos ht hsh_pos))
  · rw [hsub_eq, div_le_iff₀ (mul_pos ht hsh_pos)]
    linarith
  · rw [div_le_iff₀ hch_pos]
    linarith

lemma tendsto_sinh_div_self : Tendsto (fun t : ℝ => Real.sinh t / t) (𝓝[>] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
  simp only [zero_add, Real.sinh_zero, sub_zero, Real.cosh_zero, smul_eq_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  ring

/-- `C^2` regularity on a `UniqueDiffOn` set from explicit first and second within-derivatives. -/
lemma contDiffOn_two_of_hasDerivWithinAt {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {f f₁ f₂ : ℝ → ℝ}
    (hf1 : ∀ x ∈ s, HasDerivWithinAt f (f₁ x) s x)
    (hf2 : ∀ x ∈ s, HasDerivWithinAt f₁ (f₂ x) s x)
    (hf2_cont : ContinuousOn f₂ s) :
    ContDiffOn ℝ 2 f s := by
  have hd1 : DifferentiableOn ℝ f s := fun x hx => (hf1 x hx).differentiableWithinAt
  have heq1 : Set.EqOn (derivWithin f s) f₁ s := fun x hx => (hf1 x hx).derivWithin (hs x hx)
  have hf1_d : ∀ x ∈ s, HasDerivWithinAt (derivWithin f s) (f₂ x) s x := fun x hx =>
    (hf2 x hx).congr heq1 (heq1 hx)
  have hd2 : DifferentiableOn ℝ (derivWithin f s) s := fun x hx => (hf1_d x hx).differentiableWithinAt
  have heq2 : Set.EqOn (derivWithin (derivWithin f s) s) f₂ s := fun x hx =>
    (hf1_d x hx).derivWithin (hs x hx)
  have hc2 : ContinuousOn (derivWithin (derivWithin f s) s) s := hf2_cont.congr heq2
  have h2_eq : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := by norm_num
  have h1_eq : (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := by norm_num
  rw [h2_eq, contDiffOn_succ_iff_derivWithin hs]
  refine ⟨hd1, fun h => by simp at h, ?_⟩
  rw [h1_eq, contDiffOn_succ_iff_derivWithin hs]
  exact ⟨hd2, fun h => by simp at h, contDiffOn_zero.mpr hc2⟩

/-- From continuity on `[0, T]`, `f 0 = 1`, the Jacobi ODE on `(0, T')`, and vanishing boundary
flux `weightA * f' → 0`, deduce full `ContDiffOn ℝ 2 f (Icc 0 T)` and `HasDerivWithinAt f 0 (Ici 0) 0`. -/
lemma jacobi_regularity_at_zero {α : ℝ} (hα : -1 < α) (β lam : ℝ) {T T' : ℝ}
    (hT : 0 < T) (hTT' : T < T') {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hf0 : f 0 = 1)
    (hf_d1 : ∀ t ∈ Set.Ioo 0 T', HasDerivAt f (deriv f t) t)
    (hf_d2 : ∀ t ∈ Set.Ioo 0 T', HasDerivAt (deriv f) (deriv (deriv f) t) t)
    (hf_ode : ∀ t ∈ Set.Ioo 0 T', jacobiOp α β f t = -(lam ^ 2 + (α + β + 1) ^ 2) * f t)
    (hf_div : ∀ t ∈ Set.Ioo 0 T',
      HasDerivAt (fun x => weightA α β x * deriv f x)
        (-(lam ^ 2 + (α + β + 1) ^ 2) * weightA α β t * f t) t)
    (hf_flux : Tendsto (fun t => weightA α β t * deriv f t) (𝓝[>] 0) (𝓝 0)) :
    ContDiffOn ℝ 2 f (Set.Icc 0 T) ∧ HasDerivWithinAt f 0 (Set.Ici 0) 0 := by
  let c : ℝ := lam ^ 2 + (α + β + 1) ^ 2
  let Bw : ℝ → ℝ := fun t =>
    if t = 0 then 1 else (Real.sinh t / t) ^ (2 * α + 1) * Real.cosh t ^ (2 * β + 1)
  have hBw_pos : ∀ t, 0 ≤ t → 0 < Bw t := by
    intro t ht
    dsimp only [Bw]
    split_ifs with h0
    · exact one_pos
    · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
      exact mul_pos (Real.rpow_pos_of_pos (div_pos (Real.sinh_pos_iff.mpr htp) htp) _)
        (Real.rpow_pos_of_pos (Real.cosh_pos t) _)
  have hweightA_eq : ∀ t, 0 < t → weightA α β t = t ^ (2 * α + 1) * Bw t := by
    intro t ht
    unfold weightA
    dsimp only [Bw]
    rw [if_neg (ne_of_gt ht), Real.div_rpow (le_of_lt (Real.sinh_pos_iff.mpr ht)) (le_of_lt ht)]
    have hne : t ^ (2 * α + 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ht _)
    field_simp [hne]
  have hBw_tendsto0 : Tendsto Bw (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ => (Real.sinh t / t) ^ (2 * α + 1)) (𝓝[>] 0) (𝓝 ((1 : ℝ) ^ (2 * α + 1))) :=
      (Real.continuousAt_rpow_const 1 (2 * α + 1) (Or.inl one_ne_zero)).tendsto.comp tendsto_sinh_div_self
    have h2 : Tendsto (fun t : ℝ => Real.cosh t ^ (2 * β + 1)) (𝓝[>] 0) (𝓝 ((1 : ℝ) ^ (2 * β + 1))) := by
      have hc : ContinuousAt (fun t : ℝ => Real.cosh t ^ (2 * β + 1)) 0 :=
        (Real.continuous_cosh.continuousAt).rpow_const (Or.inl (by simp))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hm := h1.mul h2
    simp only [Real.one_rpow, mul_one] at hm
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [Bw]
    rw [if_neg (ne_of_gt ht)]
  have hBw_cont : ContinuousOn Bw (Set.Icc 0 T) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      change Tendsto Bw (𝓝[Set.Icc 0 T] 0) (𝓝 (Bw 0))
      have hBw0 : Bw 0 = 1 := if_pos rfl
      rw [hBw0]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδ_lt⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hBw_tendsto0) ε hε
      refine ⟨δ, hδ, fun x hx hxd => ?_⟩
      by_cases hx0 : x = 0
      · subst hx0; simpa [hBw0] using hε
      · exact hδ_lt (lt_of_le_of_ne hx.1 (Ne.symm hx0)) hxd
    · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hEq : Bw =ᶠ[𝓝 t] fun x => (Real.sinh x / x) ^ (2 * α + 1) * Real.cosh x ^ (2 * β + 1) := by
        filter_upwards [Ioi_mem_nhds htp] with x hx
        dsimp only [Bw]; rw [if_neg (ne_of_gt hx)]
      have hc1 : ContinuousAt (fun x : ℝ => (Real.sinh x / x) ^ (2 * α + 1)) t :=
        (Real.continuous_sinh.continuousAt.div continuousAt_id (ne_of_gt htp)).rpow_const
          (Or.inl (ne_of_gt (div_pos (Real.sinh_pos_iff.mpr htp) htp)))
      have hc2 : ContinuousAt (fun x : ℝ => Real.cosh x ^ (2 * β + 1)) t :=
        Real.continuous_cosh.continuousAt.rpow_const (Or.inl (ne_of_gt (Real.cosh_pos t)))
      exact ((hc1.mul hc2).congr hEq.symm).continuousWithinAt
  have hBf_cont : ContinuousOn (fun x => Bw x * f x) (Set.Icc 0 T) := hBw_cont.mul hf_cont
  obtain ⟨M_Bf, hMBf⟩ := isCompact_Icc.exists_bound_of_continuousOn hBf_cont
  have h2α_gt : -1 < 2 * α + 1 := by linarith
  have h2α2_pos : 0 < 2 * α + 2 := by linarith
  -- Integral formula for deriv f t / t on (0, T]
  have hderiv_ratio : ∀ t ∈ Set.Ioc 0 T,
      deriv f t / t = -(c / Bw t) * ∫ u in (0 : ℝ)..1, u ^ (2 * α + 1) * (Bw (u * t) * f (u * t)) := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have ht_lt : t < T' := lt_of_le_of_lt ht.2 hTT'
    have hg_int : IntervalIntegrable (fun s => -c * weightA α β s * f s) volume 0 t := by
      have hmaj : IntervalIntegrable (fun s => (|c| * max M_Bf 0) * s ^ (2 * α + 1)) volume 0 t :=
        (intervalIntegral.intervalIntegrable_rpow' h2α_gt).const_mul _
      refine hmaj.mono_fun' ?_ ?_
      · rw [Set.uIoc_of_le (le_of_lt ht_pos)]
        have hc_on : ContinuousOn (fun s => -c * weightA α β s * f s) (Set.Ioc 0 t) := by
          have hw_c : ContinuousOn (weightA α β) (Set.Ioc 0 t) := fun s hs =>
            (hasDerivAt_weightA α β hs.1).continuousAt.continuousWithinAt
          exact (continuousOn_const.mul hw_c).mul (hf_cont.mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)))
        exact hc_on.aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
        rw [Set.uIoc_of_le (le_of_lt ht_pos)] at hs
        have hs_pos : 0 < s := hs.1
        have hs_Icc : s ∈ Set.Icc 0 T := ⟨le_of_lt hs_pos, le_trans hs.2 ht.2⟩
        rw [Real.norm_eq_abs, hweightA_eq s hs_pos]
        have h1 : |-c * (s ^ (2 * α + 1) * Bw s) * f s| = |c| * |Bw s * f s| * s ^ (2 * α + 1) := by
          rw [show -c * (s ^ (2 * α + 1) * Bw s) * f s = (-c) * (Bw s * f s) * s ^ (2 * α + 1) by ring,
            abs_mul, abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hs_pos _)]
        rw [h1]
        have hbf : |Bw s * f s| ≤ max M_Bf 0 :=
          le_trans (by simpa [Real.norm_eq_abs] using hMBf s hs_Icc) (le_max_left _ _)
        gcongr
    have hftc_0t : weightA α β t * deriv f t = ∫ s in (0 : ℝ)..t, (-c * weightA α β s * f s) := by
      have hlim_L : Tendsto (fun ε => weightA α β t * deriv f t - weightA α β ε * deriv f ε)
          (𝓝[>] 0) (𝓝 (weightA α β t * deriv f t)) := by
        simpa using tendsto_const_nhds.sub hf_flux
      have hlim_R : Tendsto (fun ε => ∫ s in ε..t, (-c * weightA α β s * f s))
          (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..t, (-c * weightA α β s * f s))) := by
        have hi : IntegrableOn (fun s => -c * weightA α β s * f s) (Set.uIcc 0 t) volume := by
          rw [Set.uIcc_of_le (le_of_lt ht_pos)]
          exact hg_int.1.congr_set_ae Ioc_ae_eq_Icc.symm
        have hc_prim := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := t) hi
        rw [Set.uIcc_of_le (le_of_lt ht_pos)] at hc_prim
        have h0_lim' : Tendsto (fun ε => ∫ s in (0 : ℝ)..ε, (-c * weightA α β s * f s))
            (𝓝[>] 0) (𝓝 0) := by
          have h1 := (hc_prim 0 ⟨le_refl 0, le_of_lt ht_pos⟩).tendsto
          simp only [intervalIntegral.integral_same] at h1
          have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 t] 0 := by
            rw [nhdsWithin_le_iff, mem_nhdsWithin]
            exact ⟨Set.Iio t, isOpen_Iio, ht_pos, fun x hx => ⟨le_of_lt hx.2, le_of_lt hx.1⟩⟩
          exact h1.mono_left hle
        have hsub_lim : Tendsto (fun ε => (∫ s in (0 : ℝ)..t, (-c * weightA α β s * f s)) -
            (∫ s in (0 : ℝ)..ε, (-c * weightA α β s * f s)))
            (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..t, (-c * weightA α β s * f s))) := by
          simpa using tendsto_const_nhds.sub h0_lim'
        refine hsub_lim.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
        have hi1 : IntervalIntegrable (fun s => -c * weightA α β s * f s) volume 0 ε :=
          hg_int.mono_set (by rw [Set.uIcc_of_le (le_of_lt hε.1), Set.uIcc_of_le (le_of_lt ht_pos)]; exact Set.Icc_subset_Icc_right (le_of_lt hε.2))
        have hi2 : IntervalIntegrable (fun s => -c * weightA α β s * f s) volume ε t :=
          hg_int.mono_set (by rw [Set.uIcc_of_le (le_of_lt hε.2), Set.uIcc_of_le (le_of_lt ht_pos)]; exact Set.Icc_subset_Icc_left (le_of_lt hε.1))
        linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hEv : (fun ε => weightA α β t * deriv f t - weightA α β ε * deriv f ε) =ᶠ[𝓝[>] 0]
          fun ε => ∫ s in ε..t, (-c * weightA α β s * f s) := by
        filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
        have hd_on : ∀ x ∈ Set.uIcc ε t, HasDerivAt (fun y => weightA α β y * deriv f y)
            (-c * weightA α β x * f x) x := by
          intro x hx
          rw [Set.uIcc_of_le (le_of_lt hε.2)] at hx
          exact hf_div x ⟨lt_of_lt_of_le hε.1 hx.1, lt_of_le_of_lt hx.2 ht_lt⟩
        have hi2 : IntervalIntegrable (fun s => -c * weightA α β s * f s) volume ε t :=
          hg_int.mono_set (by rw [Set.uIcc_of_le (le_of_lt hε.2), Set.uIcc_of_le (le_of_lt ht_pos)]; exact Set.Icc_subset_Icc_left (le_of_lt hε.1))
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd_on hi2).symm
      exact tendsto_nhds_unique (hlim_L.congr' hEv) hlim_R
    have hsub := intervalIntegral.integral_comp_mul_right (fun s => -c * weightA α β s * f s)
      (ne_of_gt ht_pos) (a := (0 : ℝ)) (b := (1 : ℝ))
    simp only [zero_mul, one_mul, smul_eq_mul] at hsub
    have hcongr : ∫ u in (0 : ℝ)..1, (-c * weightA α β (u * t) * f (u * t)) =
        (-c * t ^ (2 * α + 1)) * ∫ u in (0 : ℝ)..1, u ^ (2 * α + 1) * (Bw (u * t) * f (u * t)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with u hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hut : 0 < u * t := mul_pos hu.1 ht_pos
      rw [hweightA_eq (u * t) hut, Real.mul_rpow (le_of_lt hu.1) (le_of_lt ht_pos)]
      ring
    have hInt_eq : ∫ s in (0 : ℝ)..t, (-c * weightA α β s * f s) =
        (-c * t ^ (2 * α + 2)) * ∫ u in (0 : ℝ)..1, u ^ (2 * α + 1) * (Bw (u * t) * f (u * t)) := by
      have htne : t ≠ 0 := ne_of_gt ht_pos
      have h1 : ∫ s in (0 : ℝ)..t, (-c * weightA α β s * f s) =
          t * ∫ u in (0 : ℝ)..1, (-c * weightA α β (u * t) * f (u * t)) := by
        rw [hsub]; field_simp [htne]
      rw [h1, hcongr]
      have hpow : t * t ^ (2 * α + 1) = t ^ (2 * α + 2) := by
        calc t * t ^ (2 * α + 1) = t ^ (1 : ℝ) * t ^ (2 * α + 1) := by rw [Real.rpow_one]
          _ = t ^ (1 + (2 * α + 1)) := (Real.rpow_add ht_pos _ _).symm
          _ = t ^ (2 * α + 2) := congrArg (t ^ ·) (by ring)
      calc t * ((-c * t ^ (2 * α + 1)) * ∫ u in (0 : ℝ)..1, u ^ (2 * α + 1) * (Bw (u * t) * f (u * t)))
          = (-c * (t * t ^ (2 * α + 1))) * ∫ u in (0 : ℝ)..1, u ^ (2 * α + 1) * (Bw (u * t) * f (u * t)) := by ring
        _ = (-c * t ^ (2 * α + 2)) * ∫ u in (0 : ℝ)..1, u ^ (2 * α + 1) * (Bw (u * t) * f (u * t)) := by rw [hpow]
    have hA_t : t * weightA α β t = t ^ (2 * α + 2) * Bw t := by
      rw [hweightA_eq t ht_pos]
      have hpow : t * t ^ (2 * α + 1) = t ^ (2 * α + 2) := by
        calc t * t ^ (2 * α + 1) = t ^ (1 : ℝ) * t ^ (2 * α + 1) := by rw [Real.rpow_one]
          _ = t ^ (1 + (2 * α + 1)) := (Real.rpow_add ht_pos _ _).symm
          _ = t ^ (2 * α + 2) := congrArg (t ^ ·) (by ring)
      calc t * (t ^ (2 * α + 1) * Bw t) = (t * t ^ (2 * α + 1)) * Bw t := by ring
        _ = t ^ (2 * α + 2) * Bw t := by rw [hpow]
    have htnz : t ≠ 0 := ne_of_gt ht_pos
    have hAnz : weightA α β t ≠ 0 := ne_of_gt (weightA_pos α β ht_pos)
    have hBnz : Bw t ≠ 0 := ne_of_gt (hBw_pos t (le_of_lt ht_pos))
    have hpow_nz : t ^ (2 * α + 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ht_pos _)
    let Ival : ℝ := ∫ u in (0 : ℝ)..1, u ^ (2 * α + 1) * (Bw (u * t) * f (u * t))
    have hftc_I : weightA α β t * deriv f t = (-c * t ^ (2 * α + 2)) * Ival := by
      rw [hftc_0t, hInt_eq]
    have hmul : (t ^ (2 * α + 2) * Bw t) * (deriv f t / t) = (-c * t ^ (2 * α + 2)) * Ival := by
      rw [← hA_t]
      calc t * weightA α β t * (deriv f t / t) = weightA α β t * deriv f t := by field_simp [htnz]
        _ = (-c * t ^ (2 * α + 2)) * Ival := hftc_I
    calc deriv f t / t = ((-c * t ^ (2 * α + 2)) * Ival) / (t ^ (2 * α + 2) * Bw t) := by
          rw [← hmul]; field_simp [hpow_nz, hBnz]
      _ = -(c / Bw t) * Ival := by field_simp [hpow_nz, hBnz]
  -- Limit of deriv f t / t as t → 0+
  have hI_tendsto : Tendsto (fun t => ∫ u in (0 : ℝ)..1, u ^ (2 * α + 1) * (Bw (u * t) * f (u * t)))
      (𝓝[>] 0) (𝓝 (1 / (2 * α + 2))) := by
    have hpow_int : IntervalIntegrable (fun u : ℝ => u ^ (2 * α + 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' h2α_gt
    have hpow_val : ∫ u in (0 : ℝ)..1, u ^ (2 * α + 1) = 1 / (2 * α + 2) := by
      rw [integral_rpow (Or.inl h2α_gt)]
      have hadd : 2 * α + 1 + 1 = 2 * α + 2 := by ring
      rw [hadd, Real.one_rpow, Real.zero_rpow (ne_of_gt h2α2_pos), sub_zero]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hBf0 : Bw 0 * f 0 = 1 := by simp [Bw, hf0]
    have hBf_c0 : ContinuousWithinAt (fun x => Bw x * f x) (Set.Icc 0 T) 0 :=
      hBf_cont 0 ⟨le_refl 0, le_of_lt hT⟩
    obtain ⟨δ₀, hδ₀, hδ₀_bd⟩ := (Metric.continuousWithinAt_iff.mp hBf_c0) (ε * (2 * α + 2) / 2) (by positivity)
    refine ⟨min δ₀ T, lt_min hδ₀ hT, fun t ht htd => ?_⟩
    have ht_pos : 0 < t := ht
    have ht_lt_δ : t < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at htd
      exact lt_of_lt_of_le htd (min_le_left _ _)
    have ht_lt_T : t < T := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at htd
      exact lt_of_lt_of_le htd (min_le_right _ _)
    have hprod_int : IntervalIntegrable (fun u => u ^ (2 * α + 1) * (Bw (u * t) * f (u * t))) volume 0 1 := by
      have hmaj : IntervalIntegrable (fun u => (max M_Bf 0) * u ^ (2 * α + 1)) volume 0 1 :=
        hpow_int.const_mul _
      refine hmaj.mono_fun' ?_ ?_
      · rw [Set.uIoc_of_le zero_le_one]
        have hc1 : ContinuousOn (fun u : ℝ => u ^ (2 * α + 1)) (Set.Ioc 0 1) := fun u hu =>
          (Real.continuousAt_rpow_const u _ (Or.inl (ne_of_gt hu.1))).continuousWithinAt
        have hc2 : ContinuousOn (fun u : ℝ => Bw (u * t) * f (u * t)) (Set.Ioc 0 1) :=
          hBf_cont.comp (continuous_id.mul continuous_const).continuousOn
            (fun u hu => ⟨mul_nonneg (le_of_lt hu.1) (le_of_lt ht_pos), by nlinarith [hu.2]⟩)
        exact (hc1.mul hc2).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
        rw [Set.uIoc_of_le zero_le_one] at hu
        have hu_pos : 0 < u := hu.1
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos _), mul_comm]
        have hu_Icc : u * t ∈ Set.Icc 0 T := ⟨mul_nonneg (le_of_lt hu_pos) (le_of_lt ht_pos), by nlinarith [hu.2]⟩
        have hbf : |Bw (u * t) * f (u * t)| ≤ max M_Bf 0 :=
          le_trans (by simpa [Real.norm_eq_abs] using hMBf (u * t) hu_Icc) (le_max_left _ _)
        exact mul_le_mul_of_nonneg_right hbf (le_of_lt (Real.rpow_pos_of_pos hu_pos _))
    rw [Real.dist_eq, ← hpow_val, ← intervalIntegral.integral_sub hprod_int hpow_int]
    have hrew : ∀ u : ℝ, u ^ (2 * α + 1) * (Bw (u * t) * f (u * t)) - u ^ (2 * α + 1) =
        u ^ (2 * α + 1) * (Bw (u * t) * f (u * t) - 1) := fun u => by ring
    simp_rw [hrew]
    have h1 : |∫ u in (0 : ℝ)..1, u ^ (2 * α + 1) * (Bw (u * t) * f (u * t) - 1)| ≤
        (ε * (2 * α + 2) / 2) * ∫ u in (0 : ℝ)..1, u ^ (2 * α + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      calc _ ≤ ∫ u in (0 : ℝ)..1, |u ^ (2 * α + 1) * (Bw (u * t) * f (u * t) - 1)| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ _ := by
            refine intervalIntegral.integral_mono_ae_restrict zero_le_one
              ((hprod_int.sub hpow_int).congr fun u _ => hrew u).abs (hpow_int.const_mul _) ?_
            rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu.1 _), mul_comm]
            have hut_Icc : u * t ∈ Set.Icc 0 T := ⟨mul_nonneg (le_of_lt hu.1) (le_of_lt ht_pos), by nlinarith [hu.2]⟩
            have hut_dist : dist (u * t) 0 < δ₀ := by
              rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hu.1 ht_pos)]; nlinarith [hu.2]
            have hlt_ε := hδ₀_bd hut_Icc hut_dist
            rw [Real.dist_eq, hBf0] at hlt_ε
            exact mul_le_mul_of_nonneg_right (le_of_lt hlt_ε) (le_of_lt (Real.rpow_pos_of_pos hu.1 _))
    rw [hpow_val] at h1
    have hsimp : ε * (2 * α + 2) / 2 * (1 / (2 * α + 2)) = ε / 2 := by
      have hα1 : α + 1 ≠ 0 := by linarith
      field_simp [ne_of_gt h2α2_pos, hα1]
    linarith
  have hratio_lim : Tendsto (fun t => deriv f t / t) (𝓝[>] 0) (𝓝 (-c / (2 * α + 2))) := by
    have hcoeff : Tendsto (fun t => -(c / Bw t)) (𝓝[>] 0) (𝓝 (-c)) := by
      simpa using (tendsto_const_nhds.div hBw_tendsto0 one_ne_zero).neg
    have hmul := hcoeff.mul hI_tendsto
    have hval : -c * (1 / (2 * α + 2)) = -c / (2 * α + 2) := by ring
    rw [hval] at hmul
    refine hmul.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    exact (hderiv_ratio t ⟨ht.1, le_of_lt ht.2⟩).symm
  have hderiv_lim0 : Tendsto (deriv f) (𝓝[>] 0) (𝓝 0) := by
    have hm := hratio_lim.mul (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    simp only [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_mul_cancel₀ (deriv f t) (ne_of_gt ht)
  -- HasDerivWithinAt f 0 (Ici 0) 0 via MVT
  have hf_d0_Ici : HasDerivWithinAt f 0 (Set.Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hmem : Set.Ioo 0 T ∈ 𝓝[Set.Ici 0 \ {0}] 0 := by
      rw [mem_nhdsWithin]
      refine ⟨Set.Iio T, isOpen_Iio, hT, fun x hx => ⟨lt_of_le_of_ne hx.2.1 (Ne.symm hx.2.2), hx.1⟩⟩
    have hnhds : 𝓝[Set.Ici 0 \ {0}] (0 : ℝ) = 𝓝[>] 0 := by
      congr 1; ext x; simp [lt_iff_le_and_ne, ne_comm]
    rw [hnhds, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ_lt⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hderiv_lim0) ε hε
    refine ⟨min δ T, lt_min hδ hT, fun t ht htd => ?_⟩
    have ht_pos : 0 < t := ht
    have ht_lt_δ : t < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at htd
      exact lt_of_lt_of_le htd (min_le_left _ _)
    have ht_lt_T : t < T := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at htd
      exact lt_of_lt_of_le htd (min_le_right _ _)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) ht_pos
      (hf_cont.mono (Set.Icc_subset_Icc_right (le_of_lt ht_lt_T)))
      (fun x hx => hf_d1 x ⟨hx.1, lt_trans (lt_trans hx.2 ht_lt_T) hTT'⟩)
    rw [slope_def_field, ← hslope]
    have hξ_d : dist ξ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]; exact lt_trans hξ.2 ht_lt_δ
    exact hδ_lt hξ.1 hξ_d
  -- Limit of deriv (deriv f) t as t → 0+
  have hd2_lim : Tendsto (deriv (deriv f)) (𝓝[>] 0) (𝓝 (-c / (2 * α + 2))) := by
    have h1 : Tendsto f (𝓝[>] 0) (𝓝 1) := by
      have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 T] 0 := by
        rw [nhdsWithin_le_iff, mem_nhdsWithin]
        exact ⟨Set.Iio T, isOpen_Iio, hT, fun x hx => ⟨le_of_lt hx.2, le_of_lt hx.1⟩⟩
      simpa [hf0] using (hf_cont 0 ⟨le_refl 0, le_of_lt hT⟩).tendsto.mono_left hle
    have h2 : Tendsto (fun t : ℝ => t * (Real.cosh t / Real.sinh t)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Tendsto (fun t : ℝ => Real.cosh t / (Real.sinh t / t)) (𝓝[>] 0) (𝓝 (Real.cosh 0 / 1)) :=
        (Real.continuous_cosh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div
          tendsto_sinh_div_self one_ne_zero
      simp only [Real.cosh_zero, div_one] at hc
      refine hc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      field_simp [ne_of_gt ht0, ne_of_gt (Real.sinh_pos_iff.mpr ht0)]
    have h3 : Tendsto (fun t : ℝ => t * (Real.sinh t / Real.cosh t)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ => t * (Real.sinh t / Real.cosh t)) 0 :=
        continuousAt_id.mul (Real.continuous_sinh.continuousAt.div Real.continuous_cosh.continuousAt (by simp))
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hcomb := (h1.const_mul (-c)).sub
      (((h2.const_mul (2 * α + 1)).add (h3.const_mul (2 * β + 1))).mul hratio_lim)
    have hval : -c * 1 - ((2 * α + 1) * 1 + (2 * β + 1) * 0) * (-c / (2 * α + 2)) = -c / (2 * α + 2) := by
      have hα1 : α + 1 ≠ 0 := by linarith
      field_simp [ne_of_gt h2α2_pos, hα1]; ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    have hode := hf_ode t ⟨ht.1, lt_trans ht.2 hTT'⟩
    unfold jacobiOp at hode
    have hA_ne : weightA α β t ≠ 0 := ne_of_gt (weightA_pos α β ht.1)
    have hArat : deriv (weightA α β) t / weightA α β t =
        (2 * α + 1) * (Real.cosh t / Real.sinh t) + (2 * β + 1) * (Real.sinh t / Real.cosh t) := by
      rw [(hasDerivAt_weightA α β ht.1).deriv]; field_simp [hA_ne]
    rw [hArat] at hode
    have htne : t ≠ 0 := ne_of_gt ht.1
    have halg : ((2 * α + 1) * (t * (Real.cosh t / Real.sinh t)) +
        (2 * β + 1) * (t * (Real.sinh t / Real.cosh t))) * (deriv f t / t) =
        ((2 * α + 1) * (Real.cosh t / Real.sinh t) +
          (2 * β + 1) * (Real.sinh t / Real.cosh t)) * deriv f t := by
      field_simp [htne]
    rw [halg]
    linarith
  -- Assemble f₁, f₂ and apply contDiffOn_two_of_hasDerivWithinAt
  let f₁ : ℝ → ℝ := fun t => if 0 < t then deriv f t else 0
  let f₂ : ℝ → ℝ := fun t => if 0 < t then deriv (deriv f) t else -c / (2 * α + 2)
  have hf1_d : ∀ x ∈ Set.Icc 0 T, HasDerivWithinAt f (f₁ x) (Set.Icc 0 T) x := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; dsimp only [f₁]; rw [if_neg (lt_irrefl 0)]
      exact hf_d0_Ici.mono Set.Icc_subset_Ici_self
    · have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      dsimp only [f₁]; rw [if_pos hxp]
      exact (hf_d1 x ⟨hxp, lt_of_le_of_lt hx.2 hTT'⟩).hasDerivWithinAt
  have hf2_d : ∀ x ∈ Set.Icc 0 T, HasDerivWithinAt f₁ (f₂ x) (Set.Icc 0 T) x := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; dsimp only [f₂]; rw [if_neg (lt_irrefl 0)]
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have hnhds : 𝓝[Set.Icc 0 T \ {0}] (0 : ℝ) = 𝓝[>] 0 := by
        have hEq : (Set.Icc 0 T \ {0}) = Set.Ioc 0 T := by
          ext y; simp [lt_iff_le_and_ne, ne_comm]
        rw [hEq]
        exact nhdsWithin_Ioc_eq_nhdsGT hT
      rw [hnhds]
      refine hratio_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      dsimp only [f₁]
      rw [slope_def_field, if_pos ht0, if_neg (lt_irrefl 0), sub_zero, sub_zero]
    · have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      dsimp only [f₂]; rw [if_pos hxp]
      have hEq : f₁ =ᶠ[𝓝 x] deriv f := by
        filter_upwards [Ioi_mem_nhds hxp] with y hy
        have hy0 : 0 < y := hy
        dsimp only [f₁]; rw [if_pos hy0]
      exact ((hf_d2 x ⟨hxp, lt_of_le_of_lt hx.2 hTT'⟩).congr_of_eventuallyEq hEq).hasDerivWithinAt
  have hf2_cont : ContinuousOn f₂ (Set.Icc 0 T) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      change Tendsto f₂ (𝓝[Set.Icc 0 T] 0) (𝓝 (f₂ 0))
      have hf20 : f₂ 0 = -c / (2 * α + 2) := if_neg (lt_irrefl 0)
      rw [hf20, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδ_lt⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hd2_lim) ε hε
      refine ⟨δ, hδ, fun y hy hyd => ?_⟩
      by_cases hy0 : y = 0
      · subst hy0; simpa [hf20] using hε
      · have hyp : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
        dsimp only [f₂]; rw [if_pos hyp]
        exact hδ_lt hyp hyd
    · have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hEq : f₂ =ᶠ[𝓝 x] fun y => -c * f y -
          ((2 * α + 1) * (Real.cosh y / Real.sinh y) + (2 * β + 1) * (Real.sinh y / Real.cosh y)) *
            deriv f y := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hxp, lt_of_le_of_lt hx.2 hTT'⟩] with y hy
        dsimp only [f₂]; rw [if_pos hy.1]
        have hode := hf_ode y hy
        unfold jacobiOp at hode
        have hA_ne : weightA α β y ≠ 0 := ne_of_gt (weightA_pos α β hy.1)
        have hArat : deriv (weightA α β) y / weightA α β y =
            (2 * α + 1) * (Real.cosh y / Real.sinh y) + (2 * β + 1) * (Real.sinh y / Real.cosh y) := by
          rw [(hasDerivAt_weightA α β hy.1).deriv]; field_simp [hA_ne]
        rw [hArat] at hode
        linarith
      have hfc : ContinuousAt f x := (hf_d1 x ⟨hxp, lt_of_le_of_lt hx.2 hTT'⟩).continuousAt
      have hdfc : ContinuousAt (deriv f) x := (hf_d2 x ⟨hxp, lt_of_le_of_lt hx.2 hTT'⟩).continuousAt
      have htrig : ContinuousAt (fun y => (2 * α + 1) * (Real.cosh y / Real.sinh y) +
          (2 * β + 1) * (Real.sinh y / Real.cosh y)) x :=
        ((Real.continuous_cosh.continuousAt.div Real.continuous_sinh.continuousAt
          (ne_of_gt (Real.sinh_pos_iff.mpr hxp))).const_mul _).add
        ((Real.continuous_sinh.continuousAt.div Real.continuous_cosh.continuousAt
          (ne_of_gt (Real.cosh_pos x))).const_mul _)
      exact (((hfc.const_mul (-c)).sub (htrig.mul hdfc)).congr hEq.symm).continuousWithinAt
  exact ⟨contDiffOn_two_of_hasDerivWithinAt (uniqueDiffOn_Icc hT) hf1_d hf2_d hf2_cont, hf_d0_Ici⟩

/-- Boundary behavior of the Volterra solution `f = (partialSum + R) / sqrt(weightA)`:
continuity at `0` (`f t → 1`) and vanishing Jacobi flux `weightA * f' → 0` as `t → 0+`. -/
lemma volterra_boundary_limits {α : ℝ} (hα : -1 < α) (β : ℝ) (B : BesselKernel α) (M : ℕ)
    {lam T' C_rem : ℝ} (hlam : 0 < lam) (hT' : 0 < T') (hCrem : 0 < C_rem) {R : ℝ → ℝ}
    (hR_cont : ContinuousOn R (Set.Icc 0 T'))
    (hR_bd : ∀ t, 0 < t → t ≤ T' → |R t| ≤ C_rem * weightW α M lam t)
    (hR_eq : ∀ t, 0 < t → t ≤ T' →
      let Φ : ℝ → ℝ := fun s =>
        qReal α β s * R s - s ^ M * FReal α β M s * psi (α + (M : ℝ)) lam s
      IntervalIntegrable (fun s => scriptJ α (lam * s) * Φ s) volume 0 t ∧
      IntervalIntegrable (fun s => B.y2 (lam * s) * Φ s) volume 0 t ∧
      R t = (B.y2 (lam * t) / lam) * (∫ s in (0 : ℝ)..t, scriptJ α (lam * s) * Φ s) -
            (scriptJ α (lam * t) / lam) * (∫ s in (0 : ℝ)..t, B.y2 (lam * s) * Φ s)) :
    let f : ℝ → ℝ := fun t =>
      if 0 < t then (partialSum α β M lam t + R t) / Real.sqrt (weightA α β t) else 1
    Tendsto f (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t => weightA α β t * deriv f t) (𝓝[>] 0) (𝓝 0) := by
  intro f
  let w : ℝ → ℝ := fun t => Real.sqrt (weightA α β t)
  let bw : ℝ → ℝ := fun t =>
    if t = 0 then 1 else (Real.sinh t / t) ^ (α + 1 / 2) * Real.cosh t ^ (β + 1 / 2)
  have hw_eq : ∀ t, 0 < t → Real.sqrt (weightA α β t) = t ^ (α + 1 / 2) * bw t := by
    intro t ht
    dsimp only [bw]
    rw [sqrt_weightA_eq α β ht, if_neg (ne_of_gt ht),
      Real.div_rpow (le_of_lt (Real.sinh_pos_iff.mpr ht)) (le_of_lt ht)]
    have hne : t ^ (α + 1 / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ht _)
    field_simp [hne]
  have hbw_lim : Tendsto bw (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ => (Real.sinh t / t) ^ (α + 1 / 2)) (𝓝[>] 0) (𝓝 ((1 : ℝ) ^ (α + 1 / 2))) :=
      (Real.continuousAt_rpow_const 1 (α + 1 / 2) (Or.inl one_ne_zero)).tendsto.comp tendsto_sinh_div_self
    have h2 : Tendsto (fun t : ℝ => Real.cosh t ^ (β + 1 / 2)) (𝓝[>] 0) (𝓝 ((1 : ℝ) ^ (β + 1 / 2))) := by
      have hc : ContinuousAt (fun t : ℝ => Real.cosh t ^ (β + 1 / 2)) 0 :=
        Real.continuous_cosh.continuousAt.rpow_const (Or.inl (by simp))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hm := h1.mul h2
    simp only [Real.one_rpow, mul_one] at hm
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [bw]; rw [if_neg (ne_of_gt ht)]
  -- Smooth factor P such that partialSum = t^(α + 1/2) * P on (0, ∞), P 0 = 1, P' 0 = 0
  let gm : ℕ → ℝ → ℝ := fun m t =>
    (t ^ (2 * m) * bReal α β m t) * ((2 : ℝ) ^ (-(α + (m : ℝ))) * besselCore (α + (m : ℝ)) (lam ^ 2 * t ^ 2 / 4))
  let P : ℝ → ℝ := fun t => ∑ m ∈ Finset.range (M + 1), gm m t
  have hS_eq : ∀ t, 0 < t → partialSum α β M lam t = t ^ (α + 1 / 2) * P t := by
    intro t ht
    unfold partialSum
    dsimp only [P, gm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aReal_eq_mul_bReal, psi_eq_core (α + (m : ℝ)) hlam ht]
    have hpow : t ^ (α + (m : ℝ) + 1 / 2) = t ^ (α + 1 / 2) * t ^ m := by
      rw [← Real.rpow_natCast t m, ← Real.rpow_add ht]; exact congrArg (t ^ ·) (by ring)
    have hpow2 : t ^ (2 * m) = t ^ m * t ^ m := by rw [two_mul, pow_add]
    rw [hpow, hpow2]; ring
  have hP0 : P 0 = 1 := by
    dsimp only [P]
    rw [Finset.sum_eq_single 0]
    · dsimp only [gm]
      simp only [mul_zero, pow_zero, one_mul, Nat.cast_zero, add_zero, zero_pow two_ne_zero, zero_div]
      rw [besselCore_zero]
      have hb0 : bReal α β 0 0 = 2 ^ α * Real.Gamma (α + 1) := by
        simpa [aReal_eq_mul_bReal] using aReal_zero α β 0
      rw [hb0]
      have hGne : Real.Gamma (α + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
      have h2ne : (2 : ℝ) ^ α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos two_pos α)
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [hGne, h2ne]
    · intro m _ hm0
      dsimp only [gm]
      have : (0 : ℝ) ^ (2 * m) = 0 := zero_pow (by omega)
      simp [this]
    · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.succ_pos M))
  have hgm_d : ∀ m t,
      HasDerivAt (gm m) (deriv (gm m) t) t ∧
      HasDerivAt (deriv (gm m)) (deriv (deriv (gm m)) t) t ∧
      deriv (gm m) 0 = 0 := by
    intro m t
    have hαm : -1 < α + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hαm1 : -1 < α + (m : ℝ) + 1 := by linarith
    let h1 : ℝ → ℝ := fun x => x ^ (2 * m) * bReal α β m x
    let h2 : ℝ → ℝ := fun x => (2 : ℝ) ^ (-(α + (m : ℝ))) * besselCore (α + (m : ℝ)) (lam ^ 2 * x ^ 2 / 4)
    have hh1 : ∀ x, HasDerivAt h1
        (((2 * m : ℕ) : ℝ) * x ^ (2 * m - 1) * bReal α β m x + x ^ (2 * m) * deriv (bReal α β m) x) x := by
      intro x
      have hb : HasDerivAt (bReal α β m) (deriv (bReal α β m) x) x := by
        have h := hasDerivAt_bReal α β m x; rwa [← h.deriv] at h
      exact (hasDerivAt_pow (2 * m) x).fun_mul hb
    have hh1_d2 : ∀ x, DifferentiableAt ℝ (deriv h1) x := by
      intro x
      have hEq : deriv h1 = fun y =>
          ((2 * m : ℕ) : ℝ) * y ^ (2 * m - 1) * bReal α β m y + y ^ (2 * m) * deriv (bReal α β m) y :=
        funext fun y => (hh1 y).deriv
      rw [hEq]
      have hb1 : DifferentiableAt ℝ (bReal α β m) x := (hasDerivAt_bReal α β m x).differentiableAt
      have hb2 : DifferentiableAt ℝ (deriv (bReal α β m)) x := (hasDerivAt_deriv_bReal α β m x).differentiableAt
      exact ((((differentiableAt_id.pow (2 * m - 1)).const_mul _).mul hb1).add
        ((differentiableAt_id.pow (2 * m)).mul hb2))
    have hh2 : ∀ x, HasDerivAt h2
        ((2 : ℝ) ^ (-(α + (m : ℝ))) * (-besselCore (α + (m : ℝ) + 1) (lam ^ 2 * x ^ 2 / 4)) * (lam ^ 2 * x / 2)) x := by
      intro x
      have harg : HasDerivAt (fun y => lam ^ 2 * y ^ 2 / 4) (lam ^ 2 * x / 2) x := by
        have h := ((hasDerivAt_pow 2 x).const_mul (lam ^ 2)).div_const 4
        have hv : lam ^ 2 * ((2 : ℕ) * x ^ (2 - 1)) / 4 = lam ^ 2 * x / 2 := by norm_num; ring
        rw [hv] at h; exact h
      have hc := ((hasDerivAt_besselCore hαm (lam ^ 2 * x ^ 2 / 4)).comp x harg).const_mul ((2 : ℝ) ^ (-(α + (m : ℝ))))
      have hv : (2 : ℝ) ^ (-(α + (m : ℝ))) * (-besselCore (α + (m : ℝ) + 1) (lam ^ 2 * x ^ 2 / 4) * (lam ^ 2 * x / 2)) =
          (2 : ℝ) ^ (-(α + (m : ℝ))) * (-besselCore (α + (m : ℝ) + 1) (lam ^ 2 * x ^ 2 / 4)) * (lam ^ 2 * x / 2) := by ring
      rw [hv] at hc; exact hc
    have hh2_d2 : ∀ x, DifferentiableAt ℝ (deriv h2) x := by
      intro x
      have hEq : deriv h2 = fun y =>
          (2 : ℝ) ^ (-(α + (m : ℝ))) * (-besselCore (α + (m : ℝ) + 1) (lam ^ 2 * y ^ 2 / 4)) * (lam ^ 2 * y / 2) :=
        funext fun y => (hh2 y).deriv
      rw [hEq]
      have harg : DifferentiableAt ℝ (fun y => lam ^ 2 * y ^ 2 / 4) x := by fun_prop
      have hb : DifferentiableAt ℝ (fun y => besselCore (α + (m : ℝ) + 1) (lam ^ 2 * y ^ 2 / 4)) x :=
        (hasDerivAt_besselCore hαm1 _).differentiableAt.comp x harg
      exact ((hb.neg.const_mul _).mul (by fun_prop))
    have hgm1 : ∀ x, HasDerivAt (gm m) (deriv h1 x * h2 x + h1 x * deriv h2 x) x := by
      intro x
      have d1 : HasDerivAt h1 (deriv h1 x) x := by have h := hh1 x; rwa [← h.deriv] at h
      have d2 : HasDerivAt h2 (deriv h2 x) x := by have h := hh2 x; rwa [← h.deriv] at h
      exact d1.fun_mul d2
    have hgm2 : DifferentiableAt ℝ (deriv (gm m)) t := by
      have hEq : deriv (gm m) = fun y => deriv h1 y * h2 y + h1 y * deriv h2 y :=
        funext fun y => (hgm1 y).deriv
      rw [hEq]
      exact ((hh1_d2 t).mul (hh2 t).differentiableAt).add ((hh1 t).differentiableAt.mul (hh2_d2 t))
    have hgm0 : deriv (gm m) 0 = 0 := by
      rw [(hgm1 0).deriv, (hh1 0).deriv, (hh2 0).deriv]
      have hd1_0 : ((2 * m : ℕ) : ℝ) * (0 : ℝ) ^ (2 * m - 1) * bReal α β m 0 +
          (0 : ℝ) ^ (2 * m) * deriv (bReal α β m) 0 = 0 := by
        cases m with
        | zero =>
            have hb0_eq : bReal α β 0 = fun _ => 2 ^ α * Real.Gamma (α + 1) := by
              ext y; simpa [aReal_eq_mul_bReal] using aReal_zero α β y
            simp [hb0_eq]
        | succ k =>
            have hp1 : (0 : ℝ) ^ (2 * (k + 1) - 1) = 0 := zero_pow (by omega)
            have hp2 : (0 : ℝ) ^ (2 * (k + 1)) = 0 := zero_pow (by omega)
            simp [hp1, hp2]
      rw [hd1_0]; ring
    exact ⟨by have h := hgm1 t; rwa [← h.deriv] at h, hgm2.hasDerivAt, hgm0⟩
  have hP_d1 : ∀ t, HasDerivAt P (deriv P t) t := by
    intro t
    have h := HasDerivAt.fun_sum (u := Finset.range (M + 1)) fun m _ => (hgm_d m t).1
    rwa [← h.deriv] at h
  have hP_d0 : deriv P 0 = 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.range (M + 1)) fun m _ => (hgm_d m 0).1
    rw [h.deriv]
    exact Finset.sum_eq_zero fun m _ => (hgm_d m 0).2.2
  have hP_d2_0 : DifferentiableAt ℝ (deriv P) 0 := by
    have hEq : deriv P = fun x => ∑ m ∈ Finset.range (M + 1), deriv (gm m) x := by
      ext x
      exact (HasDerivAt.fun_sum (u := Finset.range (M + 1)) fun m _ => (hgm_d m x).1).deriv
    rw [hEq]
    exact DifferentiableAt.fun_sum fun m _ => (hgm_d m 0).2.1.differentiableAt
  have hP_ratio : Tendsto (fun t => deriv P t / t) (𝓝[>] 0) (𝓝 (deriv (deriv P) 0)) := by
    have h := hP_d2_0.hasDerivAt.tendsto_slope_zero_right
    simp only [zero_add, hP_d0, sub_zero, smul_eq_mul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    ring
  -- Part 1: Tendsto f (𝓝[>] 0) (𝓝 1)
  have hR_div_lim : Tendsto (fun t => R t / t ^ (α + 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hpow_lim : Tendsto (fun t : ℝ => C_rem * t ^ (2 * (M : ℝ) + 2)) (𝓝[>] 0) (𝓝 0) := by
      have hp : 0 < 2 * (M : ℝ) + 2 := by positivity
      have hc : ContinuousAt (fun t : ℝ => C_rem * t ^ (2 * (M : ℝ) + 2)) 0 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const 0 _ (Or.inr (le_of_lt hp)))
      have h0 : C_rem * (0 : ℝ) ^ (2 * (M : ℝ) + 2) = 0 := by rw [Real.zero_rpow (ne_of_gt hp), mul_zero]
      simpa [h0] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    refine squeeze_zero_norm' ?_ hpow_lim
    filter_upwards [Ioo_mem_nhdsGT hT'] with t ht
    have ht0 : 0 < t := ht.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    have h1 : |R t| ≤ C_rem * t ^ (α + 2 * (M : ℝ) + 5 / 2) :=
      le_trans (hR_bd t ht0 (le_of_lt ht.2))
        (mul_le_mul_of_nonneg_left (weightW_le_rpow hα M hlam ht0) (le_of_lt hCrem))
    calc |R t| / t ^ (α + 1 / 2)
        ≤ (C_rem * t ^ (α + 2 * (M : ℝ) + 5 / 2)) / t ^ (α + 1 / 2) :=
          div_le_div_of_nonneg_right h1 (le_of_lt (Real.rpow_pos_of_pos ht0 _))
      _ = C_rem * (t ^ (α + 2 * (M : ℝ) + 5 / 2) / t ^ (α + 1 / 2)) := by ring
      _ = C_rem * t ^ (2 * (M : ℝ) + 2) := by
          rw [← Real.rpow_sub ht0]
          exact congrArg (fun e => C_rem * t ^ e) (by ring)
  have hf_lim : Tendsto f (𝓝[>] 0) (𝓝 1) := by
    have hP_lim : Tendsto P (𝓝[>] 0) (𝓝 1) := by
      simpa [hP0] using (hP_d1 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hq := (hP_lim.add hR_div_lim).div hbw_lim one_ne_zero
    simp only [add_zero, div_one] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    dsimp only [f]
    rw [if_pos ht0, hS_eq t ht0, hw_eq t ht0]
    change (P t + R t / t ^ (α + 1 / 2)) / bw t = (t ^ (α + 1 / 2) * P t + R t) / (t ^ (α + 1 / 2) * bw t)
    have hne : t ^ (α + 1 / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ht0 _)
    field_simp [hne]
  -- Part 2: Tendsto (weightA * deriv f) (𝓝[>] 0) (𝓝 0)
  have h2α2_pos : 0 < 2 * α + 2 := by linarith
  have hpow2α2_lim : Tendsto (fun t : ℝ => t ^ (2 * α + 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => t ^ (2 * α + 2)) 0 :=
      Real.continuousAt_rpow_const 0 _ (Or.inr (le_of_lt h2α2_pos))
    simpa [Real.zero_rpow (ne_of_gt h2α2_pos)] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  -- Flux contribution from partialSum
  have hS_flux : Tendsto (fun t => w t * deriv (partialSum α β M lam) t - partialSum α β M lam t * deriv w t)
      (𝓝[>] 0) (𝓝 0) := by
    have hrew : (fun t => w t * deriv (partialSum α β M lam) t - partialSum α β M lam t * deriv w t) =ᶠ[𝓝[>] 0]
        fun t => t ^ (2 * α + 2) * (bw t * (deriv P t / t)) +
          t ^ (2 * α + 1) * (bw t * P t) * ((α + 1 / 2) * (1 / t - Real.cosh t / Real.sinh t) -
            (β + 1 / 2) * (Real.sinh t / Real.cosh t)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hS_d : HasDerivAt (partialSum α β M lam)
          ((α + 1 / 2) * t ^ (α + 1 / 2 - 1) * P t + t ^ (α + 1 / 2) * deriv P t) t := by
        have hEq : partialSum α β M lam =ᶠ[𝓝 t] fun x => x ^ (α + 1 / 2) * P x := by
          filter_upwards [Ioi_mem_nhds ht] with x hx; exact hS_eq x hx
        rw [hEq.hasDerivAt_iff]
        have hp : HasDerivAt (fun x : ℝ => x ^ (α + 1 / 2)) ((α + 1 / 2) * t ^ (α + 1 / 2 - 1)) t := by
          simpa using (hasDerivAt_id t).rpow_const (p := α + 1 / 2) (Or.inl (ne_of_gt ht))
        exact hp.fun_mul (hP_d1 t)
      dsimp only [w]
      rw [hS_d.deriv, hS_eq t ht, (hasDerivAt_sqrt_weightA α β ht).deriv, hw_eq t ht]
      have hpow1 : t ^ (α + 1 / 2) * t ^ (α + 1 / 2) = t ^ (2 * α + 1) := by
        rw [← Real.rpow_add ht]; exact congrArg (t ^ ·) (by ring)
      have hpow2 : t ^ (α + 1 / 2) * t ^ (α + 1 / 2 - 1) = t ^ (2 * α + 1) / t := by
        calc t ^ (α + 1 / 2) * t ^ (α + 1 / 2 - 1) = t ^ (α + 1 / 2 + (α + 1 / 2 - 1)) :=
              (Real.rpow_add ht _ _).symm
          _ = t ^ ((2 * α + 1) - 1) := congrArg (t ^ ·) (by ring)
          _ = t ^ (2 * α + 1) / t ^ (1 : ℝ) := Real.rpow_sub ht _ _
          _ = t ^ (2 * α + 1) / t := by rw [Real.rpow_one]
      have hpow3 : t ^ (2 * α + 2) = t ^ (2 * α + 1) * t := by
        calc t ^ (2 * α + 2) = t ^ ((2 * α + 1) + 1) := congrArg (t ^ ·) (by ring)
          _ = t ^ (2 * α + 1) * t ^ (1 : ℝ) := Real.rpow_add ht _ _
          _ = t ^ (2 * α + 1) * t := by rw [Real.rpow_one]
      have htne : t ≠ 0 := ne_of_gt ht
      calc t ^ (α + 1 / 2) * bw t * ((α + 1 / 2) * t ^ (α + 1 / 2 - 1) * P t + t ^ (α + 1 / 2) * deriv P t) -
            t ^ (α + 1 / 2) * P t * (((α + 1 / 2) * (Real.cosh t / Real.sinh t) +
              (β + 1 / 2) * (Real.sinh t / Real.cosh t)) * (t ^ (α + 1 / 2) * bw t))
          = (t ^ (α + 1 / 2) * t ^ (α + 1 / 2)) * (bw t * deriv P t) +
            (t ^ (α + 1 / 2) * t ^ (α + 1 / 2 - 1)) * (bw t * P t * (α + 1 / 2)) -
            (t ^ (α + 1 / 2) * t ^ (α + 1 / 2)) * (bw t * P t *
              ((α + 1 / 2) * (Real.cosh t / Real.sinh t) + (β + 1 / 2) * (Real.sinh t / Real.cosh t))) := by ring
        _ = t ^ (2 * α + 1) * (bw t * deriv P t) +
            (t ^ (2 * α + 1) / t) * (bw t * P t * (α + 1 / 2)) -
            t ^ (2 * α + 1) * (bw t * P t *
              ((α + 1 / 2) * (Real.cosh t / Real.sinh t) + (β + 1 / 2) * (Real.sinh t / Real.cosh t))) := by
            rw [hpow1, hpow2]
        _ = (t ^ (2 * α + 1) * t) * (bw t * (deriv P t / t)) +
            t ^ (2 * α + 1) * (bw t * P t) * ((α + 1 / 2) * (1 / t - Real.cosh t / Real.sinh t) -
              (β + 1 / 2) * (Real.sinh t / Real.cosh t)) := by field_simp [htne]; ring
        _ = _ := by rw [← hpow3]
    have hterm1 : Tendsto (fun t => t ^ (2 * α + 2) * (bw t * (deriv P t / t))) (𝓝[>] 0) (𝓝 0) := by
      simpa using hpow2α2_lim.mul (hbw_lim.mul hP_ratio)
    have hterm2 : Tendsto (fun t => t ^ (2 * α + 1) * (bw t * P t) *
        ((α + 1 / 2) * (1 / t - Real.cosh t / Real.sinh t) - (β + 1 / 2) * (Real.sinh t / Real.cosh t)))
        (𝓝[>] 0) (𝓝 0) := by
      have hP_lim : Tendsto P (𝓝[>] 0) (𝓝 1) := by
        simpa [hP0] using (hP_d1 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have hmaj_lim : Tendsto (fun t => t ^ (2 * α + 2) * (|bw t| * |P t| * (|α + 1 / 2| / 2 + |β + 1 / 2|)))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using hpow2α2_lim.mul ((hbw_lim.abs.mul hP_lim.abs).mul tendsto_const_nhds)
      refine squeeze_zero_norm' ?_ hmaj_lim
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      obtain ⟨_, hcs_nn, hcs_le, hsc_le⟩ := sinh_div_bounds ht0
      have h1 : |1 / t - Real.cosh t / Real.sinh t| ≤ t / 2 := by
        rw [abs_sub_comm, abs_of_nonneg hcs_nn]; exact hcs_le
      have h2 : |Real.sinh t / Real.cosh t| ≤ t := by
        rw [abs_of_pos (div_pos (Real.sinh_pos_iff.mpr ht0) (Real.cosh_pos t))]; exact hsc_le
      have h3 : |(α + 1 / 2) * (1 / t - Real.cosh t / Real.sinh t) -
          (β + 1 / 2) * (Real.sinh t / Real.cosh t)| ≤ t * (|α + 1 / 2| / 2 + |β + 1 / 2|) := by
        calc _ ≤ |(α + 1 / 2) * (1 / t - Real.cosh t / Real.sinh t)| +
              |(β + 1 / 2) * (Real.sinh t / Real.cosh t)| := abs_sub _ _
          _ = |α + 1 / 2| * |1 / t - Real.cosh t / Real.sinh t| +
              |β + 1 / 2| * |Real.sinh t / Real.cosh t| := by rw [abs_mul, abs_mul]
          _ ≤ |α + 1 / 2| * (t / 2) + |β + 1 / 2| * t :=
              add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
          _ = t * (|α + 1 / 2| / 2 + |β + 1 / 2|) := by ring
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
      have hpow : t ^ (2 * α + 1) * t = t ^ (2 * α + 2) := by
        calc t ^ (2 * α + 1) * t = t ^ (2 * α + 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ ((2 * α + 1) + 1) := (Real.rpow_add ht0 _ _).symm
          _ = t ^ (2 * α + 2) := congrArg (t ^ ·) (by ring)
      calc t ^ (2 * α + 1) * (|bw t| * |P t|) *
            |(α + 1 / 2) * (1 / t - Real.cosh t / Real.sinh t) - (β + 1 / 2) * (Real.sinh t / Real.cosh t)|
          ≤ t ^ (2 * α + 1) * (|bw t| * |P t|) * (t * (|α + 1 / 2| / 2 + |β + 1 / 2|)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (t ^ (2 * α + 1) * t) * (|bw t| * |P t| * (|α + 1 / 2| / 2 + |β + 1 / 2|)) := by ring
        _ = t ^ (2 * α + 2) * (|bw t| * |P t| * (|α + 1 / 2| / 2 + |β + 1 / 2|)) := by rw [hpow]
    have hsum_term : Tendsto (fun t => t ^ (2 * α + 2) * (bw t * (deriv P t / t)) +
        t ^ (2 * α + 1) * (bw t * P t) * ((α + 1 / 2) * (1 / t - Real.cosh t / Real.sinh t) -
          (β + 1 / 2) * (Real.sinh t / Real.cosh t))) (𝓝[>] 0) (𝓝 0) := by
      simpa using hterm1.add hterm2
    exact hsum_term.congr' hrew.symm
  -- Flux contribution from R
  have hR_flux : Tendsto (fun t => w t * deriv R t - R t * deriv w t) (𝓝[>] 0) (𝓝 0) := by
    let δs : ℝ := min (min T' 1) (B.δ / lam)
    have hδs_pos : 0 < δs := lt_min (lt_min hT' one_pos) (div_pos B.hδ_pos hlam)
    have hδs_leT : δs ≤ T' := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδs_le1 : δs ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδs_lam : lam * δs ≤ B.δ := by
      calc lam * δs ≤ lam * (B.δ / lam) := mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hlam)
        _ = B.δ := by field_simp [ne_of_gt hlam]
    -- Bound on bw on (0, δs]
    have hbw_bd : ∃ C_bw : ℝ, 0 < C_bw ∧ ∀ t, 0 < t → t ≤ δs → |bw t| ≤ C_bw := by
      obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hbw_lim) 1 one_pos
      have hbw_cont_Icc : ContinuousOn bw (Set.Icc (min δ₁ δs / 2) δs) := by
        intro x hx
        have hxp : 0 < x := lt_of_lt_of_le (half_pos (lt_min hδ₁ hδs_pos)) hx.1
        have hEq : bw =ᶠ[𝓝 x] fun y => (Real.sinh y / y) ^ (α + 1 / 2) * Real.cosh y ^ (β + 1 / 2) := by
          filter_upwards [Ioi_mem_nhds hxp] with y hy; dsimp only [bw]; rw [if_neg (ne_of_gt hy)]
        have hc1 : ContinuousAt (fun y : ℝ => (Real.sinh y / y) ^ (α + 1 / 2)) x :=
          (Real.continuous_sinh.continuousAt.div continuousAt_id (ne_of_gt hxp)).rpow_const
            (Or.inl (ne_of_gt (div_pos (Real.sinh_pos_iff.mpr hxp) hxp)))
        have hc2 : ContinuousAt (fun y : ℝ => Real.cosh y ^ (β + 1 / 2)) x :=
          Real.continuous_cosh.continuousAt.rpow_const (Or.inl (ne_of_gt (Real.cosh_pos x)))
        exact ((hc1.mul hc2).congr hEq.symm).continuousWithinAt
      obtain ⟨M_bw, hMbw⟩ := isCompact_Icc.exists_bound_of_continuousOn hbw_cont_Icc
      refine ⟨max M_bw 2 + 1, by positivity, fun t ht0 htδ => ?_⟩
      by_cases ht1 : t < min δ₁ δs / 2
      · have htd : dist t 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
          linarith [min_le_left δ₁ δs]
        have h1 := hδ₁_bd ht0 htd
        rw [Real.dist_eq] at h1
        have h2 : |bw t| ≤ 2 := by
          have := abs_sub_abs_le_abs_sub (bw t) 1; simp at this; linarith
        linarith [le_max_right M_bw 2]
      · push Not at ht1
        have h1 : |bw t| ≤ M_bw := by simpa [Real.norm_eq_abs] using hMbw t ⟨ht1, htδ⟩
        linarith [le_max_left M_bw 2]
    obtain ⟨C_bw, hCbw_pos, hCbw⟩ := hbw_bd
    -- Term R * w'
    have hRw'_lim : Tendsto (fun t => R t * deriv w t) (𝓝[>] 0) (𝓝 0) := by
      let K_Rw : ℝ := C_rem * C_bw * (|α + 1 / 2| * (3 / 2) + |β + 1 / 2|)
      have hmaj : Tendsto (fun t => K_Rw * t ^ (2 * α + 2 * (M : ℝ) + 2)) (𝓝[>] 0) (𝓝 0) := by
        have hp : 0 < 2 * α + 2 * (M : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) M]
        have hc : ContinuousAt (fun t : ℝ => K_Rw * t ^ (2 * α + 2 * (M : ℝ) + 2)) 0 :=
          continuousAt_const.mul (Real.continuousAt_rpow_const 0 _ (Or.inr (le_of_lt hp)))
        simpa [Real.zero_rpow (ne_of_gt hp)] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      refine squeeze_zero_norm' ?_ hmaj
      filter_upwards [Ioo_mem_nhdsGT hδs_pos] with t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t ≤ 1 := le_trans (le_of_lt ht.2) hδs_le1
      have htT : t ≤ T' := le_trans (le_of_lt ht.2) hδs_leT
      obtain ⟨_, hcs_nn, hcs_le, hsc_le⟩ := sinh_div_bounds ht0
      have hcoth : |Real.cosh t / Real.sinh t| ≤ (3 / 2) / t := by
        rw [abs_of_pos (div_pos (Real.cosh_pos t) (Real.sinh_pos_iff.mpr ht0))]
        have h1 : Real.cosh t / Real.sinh t ≤ 1 / t + t / 2 := by linarith
        have h2 : t / 2 ≤ (1 / 2) / t := by rw [le_div_iff₀ ht0]; nlinarith
        have h3 : 1 / t + (1 / 2) / t = (3 / 2) / t := by ring
        linarith
      have htanh : |Real.sinh t / Real.cosh t| ≤ 1 / t := by
        rw [abs_of_pos (div_pos (Real.sinh_pos_iff.mpr ht0) (Real.cosh_pos t))]
        have h1 : t ≤ 1 / t := by rw [le_div_iff₀ ht0]; nlinarith
        linarith
      have hdw : |deriv w t| ≤ C_bw * (|α + 1 / 2| * (3 / 2) + |β + 1 / 2|) * t ^ (α - 1 / 2) := by
        dsimp only [w]
        rw [(hasDerivAt_sqrt_weightA α β ht0).deriv, hw_eq t ht0, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
        have hL : |(α + 1 / 2) * (Real.cosh t / Real.sinh t) + (β + 1 / 2) * (Real.sinh t / Real.cosh t)| ≤
            (|α + 1 / 2| * (3 / 2) + |β + 1 / 2|) / t := by
          calc _ ≤ |α + 1 / 2| * |Real.cosh t / Real.sinh t| + |β + 1 / 2| * |Real.sinh t / Real.cosh t| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ |α + 1 / 2| * ((3 / 2) / t) + |β + 1 / 2| * (1 / t) :=
                add_le_add (mul_le_mul_of_nonneg_left hcoth (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left htanh (abs_nonneg _))
            _ = (|α + 1 / 2| * (3 / 2) + |β + 1 / 2|) / t := by ring
        have hpow : t ^ (α + 1 / 2) / t = t ^ (α - 1 / 2) := by
          calc t ^ (α + 1 / 2) / t = t ^ (α + 1 / 2) / t ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = t ^ (α + 1 / 2 - 1) := (Real.rpow_sub ht0 _ _).symm
            _ = t ^ (α - 1 / 2) := congrArg (t ^ ·) (by ring)
        calc _ ≤ ((|α + 1 / 2| * (3 / 2) + |β + 1 / 2|) / t) * (t ^ (α + 1 / 2) * C_bw) :=
              mul_le_mul hL (mul_le_mul_of_nonneg_left (hCbw t ht0 (le_of_lt ht.2)) (by positivity))
                (by positivity) (by positivity)
          _ = C_bw * (|α + 1 / 2| * (3 / 2) + |β + 1 / 2|) * (t ^ (α + 1 / 2) / t) := by ring
          _ = _ := by rw [hpow]
      have hRt : |R t| ≤ C_rem * t ^ (α + 2 * (M : ℝ) + 5 / 2) :=
        le_trans (hR_bd t ht0 htT)
          (mul_le_mul_of_nonneg_left (weightW_le_rpow hα M hlam ht0) (le_of_lt hCrem))
      rw [Real.norm_eq_abs, abs_mul]
      calc |R t| * |deriv w t|
          ≤ (C_rem * t ^ (α + 2 * (M : ℝ) + 5 / 2)) *
              (C_bw * (|α + 1 / 2| * (3 / 2) + |β + 1 / 2|) * t ^ (α - 1 / 2)) :=
            mul_le_mul hRt hdw (abs_nonneg _) (by positivity)
        _ = K_Rw * (t ^ (α + 2 * (M : ℝ) + 5 / 2) * t ^ (α - 1 / 2)) := by dsimp only [K_Rw]; ring
        _ = K_Rw * t ^ (2 * α + 2 * (M : ℝ) + 2) := by
            rw [← Real.rpow_add ht0]; exact congrArg (fun e => K_Rw * t ^ e) (by ring)
    -- Term w * R' using exact small-x exponents from BesselKernel
    have hwR'_lim : Tendsto (fun t => w t * deriv R t) (𝓝[>] 0) (𝓝 0) := by
      let Φ : ℝ → ℝ := fun s =>
        qReal α β s * R s - s ^ M * FReal α β M s * psi (α + (M : ℝ)) lam s
      -- Bound |Φ s| ≤ A_Φ * s^(α + 2M + 1/2) on (0, T']
      obtain ⟨Q₀, hQ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((continuous_qReal α β).continuousOn (s := Set.Icc 0 T'))
      obtain ⟨CF₀, hCF₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((continuous_FReal α β M).continuousOn (s := Set.Icc 0 T'))
      have hαM : -1 < α + (M : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
      obtain ⟨C_ψ, hCψ_pos, hCψ⟩ := psi_bound hαM
      let A_Φ : ℝ := max Q₀ 1 * C_rem * T' ^ 2 + max CF₀ 1 * C_ψ * (1 + lam * T') ^ |α + (M : ℝ) + 1 / 2|
      have hAΦ_pos : 0 < A_Φ := by positivity
      have hΦ_bd : ∀ s ∈ Set.Ioc 0 T', |Φ s| ≤ A_Φ * s ^ (α + 2 * (M : ℝ) + 1 / 2) := by
        intro s hs
        have hs0 : 0 < s := hs.1
        have hsI : s ∈ Set.Icc 0 T' := ⟨le_of_lt hs0, hs.2⟩
        have h1 : |qReal α β s * R s| ≤ (max Q₀ 1 * C_rem * T' ^ 2) * s ^ (α + 2 * (M : ℝ) + 1 / 2) := by
          rw [abs_mul]
          have hq : |qReal α β s| ≤ max Q₀ 1 := le_trans (by simpa [Real.norm_eq_abs] using hQ₀ s hsI) (le_max_left _ _)
          have hr : |R s| ≤ C_rem * s ^ (α + 2 * (M : ℝ) + 5 / 2) :=
            le_trans (hR_bd s hs0 hs.2)
              (mul_le_mul_of_nonneg_left (weightW_le_rpow hα M hlam hs0) (le_of_lt hCrem))
          have hpow : s ^ (α + 2 * (M : ℝ) + 5 / 2) = s ^ 2 * s ^ (α + 2 * (M : ℝ) + 1 / 2) := by
            rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs0]; exact congrArg (s ^ ·) (by norm_num; ring)
          calc |qReal α β s| * |R s| ≤ max Q₀ 1 * (C_rem * s ^ (α + 2 * (M : ℝ) + 5 / 2)) :=
                mul_le_mul hq hr (abs_nonneg _) (by positivity)
            _ = max Q₀ 1 * C_rem * s ^ 2 * s ^ (α + 2 * (M : ℝ) + 1 / 2) := by rw [hpow]; ring
            _ ≤ (max Q₀ 1 * C_rem * T' ^ 2) * s ^ (α + 2 * (M : ℝ) + 1 / 2) := by gcongr; exact hs.2
        have h2 : |s ^ M * FReal α β M s * psi (α + (M : ℝ)) lam s| ≤
            (max CF₀ 1 * C_ψ * (1 + lam * T') ^ |α + (M : ℝ) + 1 / 2|) * s ^ (α + 2 * (M : ℝ) + 1 / 2) := by
          rw [abs_mul, abs_mul, abs_of_pos (pow_pos hs0 M)]
          have h1ls_pos : 0 < 1 + lam * s := by positivity
          have hden : (1 + lam * s) ^ (-(α + (M : ℝ) + 1 / 2)) ≤ (1 + lam * T') ^ |α + (M : ℝ) + 1 / 2| := by
            calc _ ≤ (1 + lam * s) ^ |α + (M : ℝ) + 1 / 2| :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [mul_pos hlam hs0]) (neg_le_abs _)
              _ ≤ (1 + lam * T') ^ |α + (M : ℝ) + 1 / 2| :=
                  Real.rpow_le_rpow (le_of_lt h1ls_pos) (by linarith [mul_le_mul_of_nonneg_left hs.2 (le_of_lt hlam)])
                    (abs_nonneg _)
          have hpsi : |psi (α + (M : ℝ)) lam s| ≤
              C_ψ * (1 + lam * T') ^ |α + (M : ℝ) + 1 / 2| * s ^ (α + (M : ℝ) + 1 / 2) := by
            calc _ ≤ C_ψ * (s / (1 + lam * s)) ^ (α + (M : ℝ) + 1 / 2) := hCψ lam s hlam hs0
              _ = C_ψ * ((1 + lam * s) ^ (-(α + (M : ℝ) + 1 / 2)) * s ^ (α + (M : ℝ) + 1 / 2)) := by
                  rw [Real.div_rpow (le_of_lt hs0) (le_of_lt h1ls_pos), div_eq_mul_inv,
                    ← Real.rpow_neg (le_of_lt h1ls_pos)]; ring
              _ ≤ C_ψ * ((1 + lam * T') ^ |α + (M : ℝ) + 1 / 2| * s ^ (α + (M : ℝ) + 1 / 2)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hden (le_of_lt (Real.rpow_pos_of_pos hs0 _)))
                    (le_of_lt hCψ_pos)
              _ = _ := by ring
          have hf_b : |FReal α β M s| ≤ max CF₀ 1 :=
            le_trans (by simpa [Real.norm_eq_abs] using hCF₀ s hsI) (le_max_left _ _)
          calc s ^ M * |FReal α β M s| * |psi (α + (M : ℝ)) lam s|
              ≤ s ^ M * max CF₀ 1 * (C_ψ * (1 + lam * T') ^ |α + (M : ℝ) + 1 / 2| * s ^ (α + (M : ℝ) + 1 / 2)) := by
                gcongr
            _ = (max CF₀ 1 * C_ψ * (1 + lam * T') ^ |α + (M : ℝ) + 1 / 2|) *
                  (s ^ (M : ℝ) * s ^ (α + (M : ℝ) + 1 / 2)) := by rw [Real.rpow_natCast]; ring
            _ = _ := by
                rw [← Real.rpow_add hs0]
                exact congrArg (fun e => (max CF₀ 1 * C_ψ * (1 + lam * T') ^ |α + (M : ℝ) + 1 / 2|) * s ^ e) (by ring)
        calc |Φ s| ≤ |qReal α β s * R s| + |s ^ M * FReal α β M s * psi (α + (M : ℝ)) lam s| := abs_sub _ _
          _ ≤ _ := add_le_add h1 h2
          _ = A_Φ * s ^ (α + 2 * (M : ℝ) + 1 / 2) := by dsimp only [A_Φ]; ring
      let eY : ℝ := if α = 0 then (0 : ℝ) else -α + 1 / 2
      let edY : ℝ := if α = 0 then (-1 : ℝ) else -α - 1 / 2
      let exp_fin : ℝ := if α = 0 then 2 * (M : ℝ) + 3 / 2 else 2 * α + 2 * (M : ℝ) + 2
      have hexp_fin_pos : 0 < exp_fin := by
        dsimp only [exp_fin]; split_ifs
        · positivity
        · linarith [Nat.cast_nonneg (α := ℝ) M]
      have hexp1 : -1 < 2 * α + 2 * (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
      have hexp2 : -1 < eY + α + 2 * (M : ℝ) + 1 / 2 := by
        dsimp only [eY]; split_ifs with h0
        · subst h0; linarith [Nat.cast_nonneg (α := ℝ) M]
        · linarith [Nat.cast_nonneg (α := ℝ) M]
      have hCJ := B.hCJ_pos
      have hCY := B.hCY_pos
      have hCd := B.hCd_pos
      let K_wR : ℝ :=
        C_bw * B.C_d * lam ^ edY * (B.C_J * lam ^ (α + 1 / 2) * A_Φ / (2 * α + 2 * (M : ℝ) + 2)) +
        C_bw * B.C_J * lam ^ (α - 1 / 2) * (B.C_Y * lam ^ eY * A_Φ / (eY + α + 2 * (M : ℝ) + 3 / 2))
      have hmaj : Tendsto (fun t => K_wR * t ^ exp_fin) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℝ => K_wR * t ^ exp_fin) 0 :=
          continuousAt_const.mul (Real.continuousAt_rpow_const 0 _ (Or.inr (le_of_lt hexp_fin_pos)))
        simpa [Real.zero_rpow (ne_of_gt hexp_fin_pos)] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      refine squeeze_zero_norm' ?_ hmaj
      filter_upwards [Ioo_mem_nhdsGT hδs_pos] with t ht
      have ht0 : 0 < t := ht.1
      have ht_lt_T : t < T' := lt_of_lt_of_le ht.2 hδs_leT
      have hlt_le : lam * t ≤ B.δ := le_trans (mul_le_mul_of_nonneg_left (le_of_lt ht.2) (le_of_lt hlam)) hδs_lam
      have hdR := (volterra_sol_hasDerivAt hα β B M hlam hT' hR_cont hR_eq t ⟨ht0, ht_lt_T⟩).1.deriv
      have hI1 : |∫ s in (0 : ℝ)..t, scriptJ α (lam * s) * Φ s| ≤
          (B.C_J * lam ^ (α + 1 / 2) * A_Φ / (2 * α + 2 * (M : ℝ) + 2)) * t ^ (2 * α + 2 * (M : ℝ) + 2) := by
        have hi1 := (hR_eq t ht0 (le_of_lt ht_lt_T)).1
        have hmaj1 : IntervalIntegrable (fun s => (B.C_J * lam ^ (α + 1 / 2) * A_Φ) * s ^ (2 * α + 2 * (M : ℝ) + 1)) volume 0 t :=
          (intervalIntegral.intervalIntegrable_rpow' hexp1).const_mul _
        have h1 : |∫ s in (0 : ℝ)..t, scriptJ α (lam * s) * Φ s| ≤
            ∫ s in (0 : ℝ)..t, (B.C_J * lam ^ (α + 1 / 2) * A_Φ) * s ^ (2 * α + 2 * (M : ℝ) + 1) := by
          calc _ ≤ ∫ s in (0 : ℝ)..t, |scriptJ α (lam * s) * Φ s| :=
                intervalIntegral.abs_integral_le_integral_abs (le_of_lt ht0)
            _ ≤ _ := by
                refine intervalIntegral.integral_mono_ae_restrict (le_of_lt ht0) hi1.abs hmaj1 ?_
                rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                have hs0 : 0 < s := hs.1
                have hls : lam * s ≤ B.δ := le_trans (mul_le_mul_of_nonneg_left hs.2 (le_of_lt hlam)) hlt_le
                rw [abs_mul]
                have hJs := B.hJ_small (lam * s) (mul_pos hlam hs0) hls
                rw [Real.mul_rpow (le_of_lt hlam) (le_of_lt hs0)] at hJs
                calc |scriptJ α (lam * s)| * |Φ s|
                    ≤ (B.C_J * (lam ^ (α + 1 / 2) * s ^ (α + 1 / 2))) * (A_Φ * s ^ (α + 2 * (M : ℝ) + 1 / 2)) :=
                      mul_le_mul hJs (hΦ_bd s ⟨hs0, le_trans hs.2 (le_of_lt ht_lt_T)⟩) (abs_nonneg _) (by positivity)
                  _ = (B.C_J * lam ^ (α + 1 / 2) * A_Φ) * (s ^ (α + 1 / 2) * s ^ (α + 2 * (M : ℝ) + 1 / 2)) := by ring
                  _ = _ := by
                      rw [← Real.rpow_add hs0]
                      exact congrArg (fun e => (B.C_J * lam ^ (α + 1 / 2) * A_Φ) * s ^ e) (by ring)
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hexp1)] at h1
        have hadd : 2 * α + 2 * (M : ℝ) + 1 + 1 = 2 * α + 2 * (M : ℝ) + 2 := by ring
        rw [hadd, Real.zero_rpow (by linarith), sub_zero] at h1
        linarith [show (B.C_J * lam ^ (α + 1 / 2) * A_Φ) * (t ^ (2 * α + 2 * (M : ℝ) + 2) / (2 * α + 2 * (M : ℝ) + 2)) =
            (B.C_J * lam ^ (α + 1 / 2) * A_Φ / (2 * α + 2 * (M : ℝ) + 2)) * t ^ (2 * α + 2 * (M : ℝ) + 2) by ring]
      have hI2 : |∫ s in (0 : ℝ)..t, B.y2 (lam * s) * Φ s| ≤
          (B.C_Y * lam ^ eY * A_Φ / (eY + α + 2 * (M : ℝ) + 3 / 2)) * t ^ (eY + α + 2 * (M : ℝ) + 3 / 2) := by
        have hi2 := (hR_eq t ht0 (le_of_lt ht_lt_T)).2.1
        have hmaj2 : IntervalIntegrable (fun s => (B.C_Y * lam ^ eY * A_Φ) * s ^ (eY + α + 2 * (M : ℝ) + 1 / 2)) volume 0 t :=
          (intervalIntegral.intervalIntegrable_rpow' hexp2).const_mul _
        have h2 : |∫ s in (0 : ℝ)..t, B.y2 (lam * s) * Φ s| ≤
            ∫ s in (0 : ℝ)..t, (B.C_Y * lam ^ eY * A_Φ) * s ^ (eY + α + 2 * (M : ℝ) + 1 / 2) := by
          calc _ ≤ ∫ s in (0 : ℝ)..t, |B.y2 (lam * s) * Φ s| :=
                intervalIntegral.abs_integral_le_integral_abs (le_of_lt ht0)
            _ ≤ _ := by
                refine intervalIntegral.integral_mono_ae_restrict (le_of_lt ht0) hi2.abs hmaj2 ?_
                rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                have hs0 : 0 < s := hs.1
                have hls : lam * s ≤ B.δ := le_trans (mul_le_mul_of_nonneg_left hs.2 (le_of_lt hlam)) hlt_le
                rw [abs_mul]
                have hYs : |B.y2 (lam * s)| ≤ B.C_Y * (lam ^ eY * s ^ eY) := by
                  have h := B.hy2_small_exact (lam * s) (mul_pos hlam hs0) hls
                  dsimp only [eY]
                  rwa [Real.mul_rpow (le_of_lt hlam) (le_of_lt hs0)] at h
                calc |B.y2 (lam * s)| * |Φ s|
                    ≤ (B.C_Y * (lam ^ eY * s ^ eY)) * (A_Φ * s ^ (α + 2 * (M : ℝ) + 1 / 2)) :=
                      mul_le_mul hYs (hΦ_bd s ⟨hs0, le_trans hs.2 (le_of_lt ht_lt_T)⟩) (abs_nonneg _) (by positivity)
                  _ = (B.C_Y * lam ^ eY * A_Φ) * (s ^ eY * s ^ (α + 2 * (M : ℝ) + 1 / 2)) := by ring
                  _ = _ := by
                      rw [← Real.rpow_add hs0]
                      exact congrArg (fun e => (B.C_Y * lam ^ eY * A_Φ) * s ^ e) (by ring)
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hexp2)] at h2
        have hadd : eY + α + 2 * (M : ℝ) + 1 / 2 + 1 = eY + α + 2 * (M : ℝ) + 3 / 2 := by ring
        rw [hadd, Real.zero_rpow (by linarith), sub_zero] at h2
        linarith [show (B.C_Y * lam ^ eY * A_Φ) * (t ^ (eY + α + 2 * (M : ℝ) + 3 / 2) / (eY + α + 2 * (M : ℝ) + 3 / 2)) =
            (B.C_Y * lam ^ eY * A_Φ / (eY + α + 2 * (M : ℝ) + 3 / 2)) * t ^ (eY + α + 2 * (M : ℝ) + 3 / 2) by ring]
      have hdy2 : |deriv B.y2 (lam * t)| ≤ B.C_d * (lam ^ edY * t ^ edY) := by
        have h := B.hdy2_small (lam * t) (mul_pos hlam ht0) hlt_le
        dsimp only [edY]
        rwa [Real.mul_rpow (le_of_lt hlam) (le_of_lt ht0)] at h
      have hdJ : |deriv (scriptJ α) (lam * t)| ≤ B.C_J * (lam ^ (α - 1 / 2) * t ^ (α - 1 / 2)) := by
        simpa [Real.mul_rpow (le_of_lt hlam) (le_of_lt ht0)] using B.hJd_small (lam * t) (mul_pos hlam ht0) hlt_le
      have hwt : |w t| ≤ C_bw * t ^ (α + 1 / 2) := by
        dsimp only [w]
        rw [hw_eq t ht0, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hCbw t ht0 (le_of_lt ht.2)) (by positivity)
      have he1 : (α + 1 / 2) + edY + (2 * α + 2 * (M : ℝ) + 2) = exp_fin := by
        dsimp only [edY, exp_fin]; split_ifs with h0
        · subst h0; ring
        · ring
      have he2 : (α + 1 / 2) + (α - 1 / 2) + (eY + α + 2 * (M : ℝ) + 3 / 2) = exp_fin := by
        dsimp only [eY, exp_fin]; split_ifs with h0
        · subst h0; ring
        · ring
      have hpow_e1 : t ^ (α + 1 / 2) * t ^ edY * t ^ (2 * α + 2 * (M : ℝ) + 2) = t ^ exp_fin := by
        rw [← Real.rpow_add ht0, ← Real.rpow_add ht0, he1]
      have hpow_e2 : t ^ (α + 1 / 2) * t ^ (α - 1 / 2) * t ^ (eY + α + 2 * (M : ℝ) + 3 / 2) = t ^ exp_fin := by
        rw [← Real.rpow_add ht0, ← Real.rpow_add ht0, he2]
      rw [Real.norm_eq_abs, abs_mul, hdR]
      have htri : |deriv B.y2 (lam * t) * (∫ s in (0 : ℝ)..t, scriptJ α (lam * s) * Φ s) -
          deriv (scriptJ α) (lam * t) * (∫ s in (0 : ℝ)..t, B.y2 (lam * s) * Φ s)| ≤
          |deriv B.y2 (lam * t)| * |∫ s in (0 : ℝ)..t, scriptJ α (lam * s) * Φ s| +
          |deriv (scriptJ α) (lam * t)| * |∫ s in (0 : ℝ)..t, B.y2 (lam * s) * Φ s| := by
        rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      calc |w t| * |deriv B.y2 (lam * t) * (∫ s in (0 : ℝ)..t, scriptJ α (lam * s) * Φ s) -
              deriv (scriptJ α) (lam * t) * (∫ s in (0 : ℝ)..t, B.y2 (lam * s) * Φ s)|
          ≤ (C_bw * t ^ (α + 1 / 2)) *
              ((B.C_d * (lam ^ edY * t ^ edY)) *
                  ((B.C_J * lam ^ (α + 1 / 2) * A_Φ / (2 * α + 2 * (M : ℝ) + 2)) * t ^ (2 * α + 2 * (M : ℝ) + 2)) +
               (B.C_J * (lam ^ (α - 1 / 2) * t ^ (α - 1 / 2))) *
                  ((B.C_Y * lam ^ eY * A_Φ / (eY + α + 2 * (M : ℝ) + 3 / 2)) * t ^ (eY + α + 2 * (M : ℝ) + 3 / 2))) :=
            mul_le_mul hwt
              (le_trans htri (add_le_add (mul_le_mul hdy2 hI1 (abs_nonneg _) (by positivity))
                (mul_le_mul hdJ hI2 (abs_nonneg _) (by positivity))))
              (abs_nonneg _) (by positivity)
        _ = (C_bw * B.C_d * lam ^ edY * (B.C_J * lam ^ (α + 1 / 2) * A_Φ / (2 * α + 2 * (M : ℝ) + 2))) *
              (t ^ (α + 1 / 2) * t ^ edY * t ^ (2 * α + 2 * (M : ℝ) + 2)) +
            (C_bw * B.C_J * lam ^ (α - 1 / 2) * (B.C_Y * lam ^ eY * A_Φ / (eY + α + 2 * (M : ℝ) + 3 / 2))) *
              (t ^ (α + 1 / 2) * t ^ (α - 1 / 2) * t ^ (eY + α + 2 * (M : ℝ) + 3 / 2)) := by ring
        _ = K_wR * t ^ exp_fin := by rw [hpow_e1, hpow_e2]; dsimp only [K_wR]; ring
    simpa using hwR'_lim.sub hRw'_lim
  -- Combine partialSum flux and R flux into weightA * deriv f
  refine ⟨hf_lim, ?_⟩
  have hsum_flux : Tendsto (fun t =>
      (w t * deriv (partialSum α β M lam) t - partialSum α β M lam t * deriv w t) +
      (w t * deriv R t - R t * deriv w t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hS_flux.add hR_flux
  refine hsum_flux.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hT'] with t ht
  have hS_d1 : HasDerivAt (partialSum α β M lam) (deriv (partialSum α β M lam) t) t := by
    have hEq : partialSum α β M lam =ᶠ[𝓝 t] fun x => x ^ (α + 1 / 2) * P x := by
      filter_upwards [Ioi_mem_nhds ht.1] with x hx; exact hS_eq x hx
    have hp : HasDerivAt (fun x : ℝ => x ^ (α + 1 / 2)) ((α + 1 / 2) * t ^ (α + 1 / 2 - 1)) t := by
      simpa using (hasDerivAt_id t).rpow_const (p := α + 1 / 2) (Or.inl (ne_of_gt ht.1))
    have h := (hp.fun_mul (hP_d1 t)).congr_of_eventuallyEq hEq
    rwa [← h.deriv] at h
  have hR_d1 : HasDerivAt R (deriv R t) t := by
    have h := (volterra_sol_hasDerivAt hα β B M hlam hT' hR_cont hR_eq t ht).1
    rwa [← h.deriv] at h
  have hw_d1 : HasDerivAt w (deriv w t) t := by
    have h := hasDerivAt_sqrt_weightA α β ht.1; rwa [← h.deriv] at h
  have hf_d1 : HasDerivAt f
      (((deriv (partialSum α β M lam) t + deriv R t) * w t -
        (partialSum α β M lam t + R t) * deriv w t) / w t ^ 2) t := by
    have hEq : f =ᶠ[𝓝 t] fun x => (partialSum α β M lam x + R x) / w x := by
      filter_upwards [Ioi_mem_nhds ht.1] with x hx
      have hx0 : 0 < x := hx
      dsimp only [f]; rw [if_pos hx0]
    rw [hEq.hasDerivAt_iff]
    exact (hS_d1.fun_add hR_d1).fun_div hw_d1 (ne_of_gt (Real.sqrt_pos.mpr (weightA_pos α β ht.1)))
  rw [hf_d1.deriv]
  have hwsq : w t ^ 2 = weightA α β t := Real.sq_sqrt (le_of_lt (weightA_pos α β ht.1))
  have hAne : weightA α β t ≠ 0 := ne_of_gt (weightA_pos α β ht.1)
  rw [hwsq]
  field_simp [hAne]
  ring

/-- Complete packaging: a Volterra solution `R` on `[0, T + 1]` yields a `C^2` Jacobi IVP solution
`f` on `[0, T]` satisfying `sqrt(weightA) * f = partialSum + R` on `(0, T]`. -/
lemma volterra_to_jacobi_on_Icc {α : ℝ} (hα : -1 < α) (β : ℝ) (B : BesselKernel α) (M : ℕ)
    {lam T C_rem : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hCrem : 0 < C_rem) {R : ℝ → ℝ}
    (hR_cont : ContinuousOn R (Set.Icc 0 (T + 1)))
    (hR_bd : ∀ t, 0 < t → t ≤ T + 1 → |R t| ≤ C_rem * weightW α M lam t)
    (hR_eq : ∀ t, 0 < t → t ≤ T + 1 →
      let Φ : ℝ → ℝ := fun s =>
        qReal α β s * R s - s ^ M * FReal α β M s * psi (α + (M : ℝ)) lam s
      IntervalIntegrable (fun s => scriptJ α (lam * s) * Φ s) volume 0 t ∧
      IntervalIntegrable (fun s => B.y2 (lam * s) * Φ s) volume 0 t ∧
      R t = (B.y2 (lam * t) / lam) * (∫ s in (0 : ℝ)..t, scriptJ α (lam * s) * Φ s) -
            (scriptJ α (lam * t) / lam) * (∫ s in (0 : ℝ)..t, B.y2 (lam * s) * Φ s)) :
    let f : ℝ → ℝ := fun t =>
      if 0 < t then (partialSum α β M lam t + R t) / Real.sqrt (weightA α β t) else 1
    ContDiffOn ℝ 2 f (Set.Icc 0 T) ∧
    f 0 = 1 ∧
    HasDerivWithinAt f 0 (Set.Ici 0) 0 ∧
    (∀ t ∈ Set.Ioc 0 T, jacobiOp α β f t = -(lam ^ 2 + (α + β + 1) ^ 2) * f t) ∧
    (∀ t ∈ Set.Ioc 0 T, Real.sqrt (weightA α β t) * f t = partialSum α β M lam t + R t) := by
  intro f
  have hT1 : 0 < T + 1 := by linarith
  let u : ℝ → ℝ := fun t => partialSum α β M lam t + R t
  have hu_d : ∀ t ∈ Set.Ioo 0 (T + 1),
      HasDerivAt u (deriv u t) t ∧
      HasDerivAt (deriv u) (-(lam ^ 2 - (α ^ 2 - 1 / 4) / t ^ 2 - qReal α β t) * u t) t := by
    intro t ht
    have hS_d1 : ∀ s, 0 < s → HasDerivAt (partialSum α β M lam) (deriv (partialSum α β M lam) s) s := by
      intro s hs
      have h : HasDerivAt (partialSum α β M lam)
          (∑ m ∈ Finset.range (M + 1), deriv (fun x => aReal α β m x * psi (α + (m : ℝ)) lam x) s) s := by
        refine HasDerivAt.fun_sum fun m _ => ?_
        have h1 := (hasDerivAt_term_and_second (β := β) hα hlam hs m).1
        rwa [← h1.deriv] at h1
      rwa [← h.deriv] at h
    have hR_d := volterra_sol_hasDerivAt hα β B M hlam hT1 hR_cont hR_eq
    have hu1 : ∀ s ∈ Set.Ioo 0 (T + 1),
        HasDerivAt u (deriv (partialSum α β M lam) s + deriv R s) s := by
      intro s hs
      have hR1 : HasDerivAt R (deriv R s) s := by
        have h := (hR_d s hs).1; rwa [← h.deriv] at h
      exact (hS_d1 s hs.1).fun_add hR1
    have hEq : deriv u =ᶠ[𝓝 t] fun s => deriv (partialSum α β M lam) s + deriv R s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hu1 s hs).deriv
    refine ⟨by have h := hu1 t ht; rwa [← h.deriv] at h, ?_⟩
    rw [hEq.hasDerivAt_iff]
    have h2 := (hasDerivAt_deriv_partialSum (β := β) hα hlam ht.1 M).fun_add (hR_d t ht).2
    have hv :
        -(lam ^ 2 - (α ^ 2 - 1 / 4) / t ^ 2 - qReal α β t) * partialSum α β M lam t +
          t ^ M * FReal α β M t * psi (α + (M : ℝ)) lam t +
          (-(lam ^ 2 - (α ^ 2 - 1 / 4) / t ^ 2) * R t +
            (qReal α β t * R t - t ^ M * FReal α β M t * psi (α + (M : ℝ)) lam t)) =
        -(lam ^ 2 - (α ^ 2 - 1 / 4) / t ^ 2 - qReal α β t) * u t := by
      dsimp only [u]; ring
    rw [hv] at h2
    exact h2
  have hlio := liouville_to_jacobi (β := β) (lam := lam) (T' := T + 1) (u := u) (f := f)
    (fun t ht => (hu_d t ht).1) (fun t ht => (hu_d t ht).2)
    (fun t ht => by dsimp only [f, u]; rw [if_pos ht.1])
  obtain ⟨hf_lim, hf_flux⟩ := volterra_boundary_limits hα β B M hlam hT1 hCrem hR_cont hR_bd hR_eq
  have hf_cont : ContinuousOn f (Set.Icc 0 T) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      change Tendsto f (𝓝[Set.Icc 0 T] 0) (𝓝 (f 0))
      have hf0 : f 0 = 1 := if_neg (lt_irrefl 0)
      rw [hf0, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδ_lt⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hf_lim) ε hε
      refine ⟨δ, hδ, fun y hy hyd => ?_⟩
      by_cases hy0 : y = 0
      · subst hy0; simpa [hf0] using hε
      · exact hδ_lt (lt_of_le_of_ne hy.1 (Ne.symm hy0)) hyd
    · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      exact (hlio t ⟨htp, by linarith [ht.2]⟩).1.continuousAt.continuousWithinAt
  have hf0 : f 0 = 1 := if_neg (lt_irrefl 0)
  obtain ⟨hc2, hd0⟩ := jacobi_regularity_at_zero hα β lam hT (by linarith : T < T + 1)
    hf_cont hf0 (fun t ht => (hlio t ht).1) (fun t ht => (hlio t ht).2.1)
    (fun t ht => (hlio t ht).2.2.1) (fun t ht => (hlio t ht).2.2.2) hf_flux
  refine ⟨hc2, hf0, hd0, fun t ht => (hlio t ⟨ht.1, by linarith [ht.2]⟩).2.2.1, fun t ht => ?_⟩
  dsimp only [f]
  rw [if_pos ht.1]
  exact mul_div_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr (weightA_pos α β ht.1)))

/-- Energy Grönwall uniqueness on `[δ₁, T]` for the homogeneous Jacobi ODE. -/
lemma jacobi_unique_energy_right (α β c δ₁ T : ℝ) (hδ₁ : 0 < δ₁) (hδ₁T : δ₁ < T)
    {h h₁ h₂ : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Icc δ₁ T))
    (hh1_cont : ContinuousOn h₁ (Set.Icc δ₁ T))
    (hh_0 : h δ₁ = 0) (hh1_0 : h₁ δ₁ = 0)
    (hh_int : ∀ t ∈ Set.Ioo δ₁ T,
      HasDerivAt h (h₁ t) t ∧ HasDerivAt h₁ (h₂ t) t ∧
      h₂ t + (deriv (weightA α β) t / weightA α β t) * h₁ t = -c * h t) :
    ∀ t ∈ Set.Icc δ₁ T, h t = 0 := by
  let p : ℝ → ℝ := fun x =>
    (2 * α + 1) * (Real.cosh x / Real.sinh x) + (2 * β + 1) * (Real.sinh x / Real.cosh x)
  have hp_cont : ContinuousOn p (Set.Icc δ₁ T) := by
    intro x hx
    have hxp : 0 < x := lt_of_lt_of_le hδ₁ hx.1
    exact (((Real.continuous_cosh.continuousAt.div Real.continuous_sinh.continuousAt
      (ne_of_gt (Real.sinh_pos_iff.mpr hxp))).const_mul _).add
      ((Real.continuous_sinh.continuousAt.div Real.continuous_cosh.continuousAt
        (ne_of_gt (Real.cosh_pos x))).const_mul _)).continuousWithinAt
  obtain ⟨P₀₀, hP₀₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  let P₀ : ℝ := max P₀₀ 0
  let L : ℝ := |1 - c| + 2 * P₀
  let F : ℝ → ℝ := fun t => Real.exp (-L * t) * (h₁ t ^ 2 + h t ^ 2)
  have hF_cont : ContinuousOn F (Set.Icc δ₁ T) :=
    (Continuous.continuousOn (by fun_prop)).mul ((hh1_cont.pow 2).add (hh_cont.pow 2))
  have hF_deriv : ∀ t ∈ Set.Ioo δ₁ T,
      HasDerivAt F (Real.exp (-L * t) *
        (2 * (1 - c) * h t * h₁ t - 2 * p t * h₁ t ^ 2 - L * (h₁ t ^ 2 + h t ^ 2))) t := by
    intro t ht
    have ht0 : 0 < t := lt_trans hδ₁ ht.1
    obtain ⟨hd1, hd2, hode⟩ := hh_int t ht
    have hA_ne : weightA α β t ≠ 0 := ne_of_gt (weightA_pos α β ht0)
    have hp_eq : deriv (weightA α β) t / weightA α β t = p t := by
      rw [(hasDerivAt_weightA α β ht0).deriv]; dsimp only [p]; field_simp [hA_ne]
    rw [hp_eq] at hode
    have hE_d : HasDerivAt (fun x => h₁ x ^ 2 + h x ^ 2) (2 * h₁ t * h₂ t + 2 * h t * h₁ t) t := by
      have hs := (hd2.fun_pow 2).fun_add (hd1.fun_pow 2)
      have hv : (2 : ℕ) * h₁ t ^ (2 - 1) * h₂ t + (2 : ℕ) * h t ^ (2 - 1) * h₁ t =
          2 * h₁ t * h₂ t + 2 * h t * h₁ t := by norm_num
      rw [hv] at hs; exact hs
    have hexp_d : HasDerivAt (fun x => Real.exp (-L * x)) (Real.exp (-L * t) * (-L)) t := by
      have hlin : HasDerivAt (fun x => -L * x) (-L) t := by simpa using (hasDerivAt_id t).const_mul (-L)
      exact hlin.exp
    have hm := hexp_d.fun_mul hE_d
    have hv :
        Real.exp (-L * t) * (-L) * (h₁ t ^ 2 + h t ^ 2) +
          Real.exp (-L * t) * (2 * h₁ t * h₂ t + 2 * h t * h₁ t) =
        Real.exp (-L * t) *
          (2 * (1 - c) * h t * h₁ t - 2 * p t * h₁ t ^ 2 - L * (h₁ t ^ 2 + h t ^ 2)) := by
      have hh2_eq : h₂ t = -c * h t - p t * h₁ t := by linarith
      rw [hh2_eq]; ring
    rw [hv] at hm; exact hm
  have hF_anti : AntitoneOn F (Set.Icc δ₁ T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc δ₁ T) hF_cont ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hF_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hF_deriv t ht).deriv]
      have hpt : |p t| ≤ P₀ :=
        le_trans (by simpa [Real.norm_eq_abs] using hP₀₀ t (Set.Ioo_subset_Icc_self ht)) (le_max_left _ _)
      have hab : 2 * (1 - c) * h t * h₁ t ≤ |1 - c| * (h₁ t ^ 2 + h t ^ 2) := by
        have h1 : 2 * (1 - c) * h t * h₁ t ≤ |2 * (1 - c) * h t * h₁ t| := le_abs_self _
        have h2 : |2 * (1 - c) * h t * h₁ t| = |1 - c| * (2 * |h t| * |h₁ t|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]; ring
        have h3 : 2 * |h t| * |h₁ t| ≤ h₁ t ^ 2 + h t ^ 2 := by
          have := sq_nonneg (|h t| - |h₁ t|)
          rw [sub_sq, sq_abs, sq_abs] at this
          linarith
        calc _ ≤ |1 - c| * (2 * |h t| * |h₁ t|) := by linarith
          _ ≤ |1 - c| * (h₁ t ^ 2 + h t ^ 2) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      have hp2 : -2 * p t * h₁ t ^ 2 ≤ 2 * P₀ * h₁ t ^ 2 := by
        have h1 : -p t ≤ P₀ := le_trans (neg_le_abs _) hpt
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (h₁ t))
        linarith
      have hP0_nn : 0 ≤ P₀ := le_max_right _ _
      have hP0_h2 : 0 ≤ 2 * P₀ * h t ^ 2 := mul_nonneg (by linarith) (sq_nonneg (h t))
      have hbr : 2 * (1 - c) * h t * h₁ t - 2 * p t * h₁ t ^ 2 - L * (h₁ t ^ 2 + h t ^ 2) ≤ 0 := by
        have hexp : L * (h₁ t ^ 2 + h t ^ 2) =
            |1 - c| * (h₁ t ^ 2 + h t ^ 2) + 2 * P₀ * h₁ t ^ 2 + 2 * P₀ * h t ^ 2 := by
          dsimp only [L]; ring
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) hbr
  intro t ht
  have hF_δ₁ : F δ₁ = 0 := by dsimp only [F]; rw [hh_0, hh1_0]; ring
  have hF_le : F t ≤ 0 := by rw [← hF_δ₁]; exact hF_anti ⟨le_refl δ₁, le_of_lt hδ₁T⟩ ht ht.1
  have hE_le : h₁ t ^ 2 + h t ^ 2 ≤ 0 := by
    have hpos : 0 < Real.exp (-L * t) := Real.exp_pos _
    by_contra hgt
    push Not at hgt
    have : 0 < F t := mul_pos hpos hgt
    linarith
  have hsq : h t ^ 2 = 0 := by linarith [sq_nonneg (h₁ t), sq_nonneg (h t)]
  exact sq_eq_zero_iff.mp hsq

/-- Uniqueness of `C^2` solutions to the Jacobi initial value problem on `[0, T]`,
via contraction near `0` and an elementary energy Grönwall inequality on `[δ₁, T]`. -/
lemma jacobi_unique_on_Icc {α : ℝ} (hα : -1 < α) (β lam T : ℝ) (hT : 0 < T)
    {g₁ g₂ : ℝ → ℝ}
    (hg1_c2 : ContDiffOn ℝ 2 g₁ (Set.Icc 0 T))
    (hg2_c2 : ContDiffOn ℝ 2 g₂ (Set.Icc 0 T))
    (hg1_0 : g₁ 0 = 1) (hg2_0 : g₂ 0 = 1)
    (hg1_d0 : HasDerivWithinAt g₁ 0 (Set.Icc 0 T) 0)
    (hg2_d0 : HasDerivWithinAt g₂ 0 (Set.Icc 0 T) 0)
    (hg1_ode : ∀ t ∈ Set.Ioo 0 T, jacobiOp α β g₁ t = -(lam ^ 2 + (α + β + 1) ^ 2) * g₁ t)
    (hg2_ode : ∀ t ∈ Set.Ioo 0 T, jacobiOp α β g₂ t = -(lam ^ 2 + (α + β + 1) ^ 2) * g₂ t) :
    ∀ t ∈ Set.Icc 0 T, g₁ t = g₂ t := by
  let h : ℝ → ℝ := fun t => g₁ t - g₂ t
  let c : ℝ := lam ^ 2 + (α + β + 1) ^ 2
  have hU := uniqueDiffOn_Icc hT
  have hh_c2 : ContDiffOn ℝ 2 h (Set.Icc 0 T) := hg1_c2.sub hg2_c2
  have hh_cont : ContinuousOn h (Set.Icc 0 T) := hh_c2.continuousOn
  have hh_0 : h 0 = 0 := by dsimp only [h]; linarith
  have hh_d0 : HasDerivWithinAt h 0 (Set.Icc 0 T) 0 := by
    have hsub := hg1_d0.fun_sub hg2_d0
    rw [sub_self] at hsub
    exact hsub
  let h₁ : ℝ → ℝ := derivWithin h (Set.Icc 0 T)
  let h₂ : ℝ → ℝ := derivWithin h₁ (Set.Icc 0 T)
  have h2_eq : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := by norm_num
  have h1_eq : (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := by norm_num
  have hh_split : DifferentiableOn ℝ h (Set.Icc 0 T) ∧ ContDiffOn ℝ 1 h₁ (Set.Icc 0 T) := by
    rw [h2_eq, contDiffOn_succ_iff_derivWithin hU] at hh_c2
    exact ⟨hh_c2.1, hh_c2.2.2⟩
  have hh1_split : DifferentiableOn ℝ h₁ (Set.Icc 0 T) ∧ ContinuousOn h₂ (Set.Icc 0 T) := by
    have h1 := hh_split.2
    rw [h1_eq, contDiffOn_succ_iff_derivWithin hU] at h1
    exact ⟨h1.1, contDiffOn_zero.mp h1.2.2⟩
  have hh1_cont : ContinuousOn h₁ (Set.Icc 0 T) := hh_split.2.continuousOn
  have hh1_0 : h₁ 0 = 0 := hh_d0.derivWithin (hU 0 ⟨le_refl 0, le_of_lt hT⟩)
  -- Interior derivatives of h and divergence form of ODE on (0, T)
  have hh_int : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt h (h₁ t) t ∧ HasDerivAt h₁ (h₂ t) t ∧
      h₂ t + (deriv (weightA α β) t / weightA α β t) * h₁ t = -c * h t ∧
      HasDerivAt (fun x => weightA α β x * h₁ x) (-c * weightA α β t * h t) t := by
    have hg_int : ∀ (g : ℝ → ℝ), ContDiffOn ℝ 2 g (Set.Icc 0 T) →
        ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ (deriv g) t := by
      intro g hg t ht
      have hmem : Set.Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      rw [h2_eq, contDiffOn_succ_iff_derivWithin hU] at hg
      have hg1 : DifferentiableAt ℝ g t := (hg.1 t (Set.Ioo_subset_Icc_self ht)).differentiableAt hmem
      have hderiv_eq : deriv g =ᶠ[𝓝 t] derivWithin g (Set.Icc 0 T) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
        exact (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm
      have hg1_c := hg.2.2
      rw [h1_eq, contDiffOn_succ_iff_derivWithin hU] at hg1_c
      have hg2 : DifferentiableAt ℝ (derivWithin g (Set.Icc 0 T)) t :=
        (hg1_c.1 t (Set.Ioo_subset_Icc_self ht)).differentiableAt hmem
      exact ⟨hg1, hg2.congr_of_eventuallyEq hderiv_eq⟩
    intro t ht
    have hmem : Set.Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hd1 : HasDerivAt h (h₁ t) t := by
      have hd := (hh_split.1 t (Set.Ioo_subset_Icc_self ht)).differentiableAt hmem
      have heq : deriv h t = h₁ t := (derivWithin_of_mem_nhds hmem).symm
      rw [← heq]; exact hd.hasDerivAt
    have hd2 : HasDerivAt h₁ (h₂ t) t := by
      have hd := (hh1_split.1 t (Set.Ioo_subset_Icc_self ht)).differentiableAt hmem
      have heq : deriv h₁ t = h₂ t := (derivWithin_of_mem_nhds hmem).symm
      rw [← heq]; exact hd.hasDerivAt
    have h1_eq_d : deriv h =ᶠ[𝓝 t] h₁ := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      exact (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm
    have hg1_d := hg_int g₁ hg1_c2 t ht
    have hg2_d := hg_int g₂ hg2_c2 t ht
    have hdh_sub : deriv h t = deriv g₁ t - deriv g₂ t := by
      have h_eq : h = fun x => g₁ x - g₂ x := rfl
      rw [h_eq]; exact (hg1_d.1.hasDerivAt.sub hg2_d.1.hasDerivAt).deriv
    have hdh_ev : deriv h =ᶠ[𝓝 t] fun x => deriv g₁ x - deriv g₂ x := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      have h_eq : h = fun y => g₁ y - g₂ y := rfl
      rw [h_eq]; exact ((hg_int g₁ hg1_c2 x hx).1.hasDerivAt.sub (hg_int g₂ hg2_c2 x hx).1.hasDerivAt).deriv
    have hddh_sub : h₂ t = deriv (deriv g₁) t - deriv (deriv g₂) t := by
      have h1 : deriv (deriv h) t = h₂ t := by
        rw [h1_eq_d.deriv_eq]; exact hd2.deriv
      rw [← h1, hdh_ev.deriv_eq]
      exact (hg1_d.2.hasDerivAt.sub hg2_d.2.hasDerivAt).deriv
    have hode : h₂ t + (deriv (weightA α β) t / weightA α β t) * h₁ t = -c * h t := by
      have h1 := hg1_ode t ht
      have h2 := hg2_ode t ht
      unfold jacobiOp at h1 h2
      rw [hddh_sub, ← hd1.deriv, hdh_sub]
      dsimp only [h, c]
      linarith
    have hdiv : HasDerivAt (fun x => weightA α β x * h₁ x) (-c * weightA α β t * h t) t := by
      have hA_d : HasDerivAt (weightA α β) (deriv (weightA α β) t) t := by
        have hA := hasDerivAt_weightA α β ht.1; rwa [← hA.deriv] at hA
      have hm := hA_d.fun_mul hd2
      have hA_ne : weightA α β t ≠ 0 := ne_of_gt (weightA_pos α β ht.1)
      have hv : deriv (weightA α β) t * h₁ t + weightA α β t * h₂ t = -c * weightA α β t * h t := by
        have hmul := congrArg (weightA α β t * ·) hode
        field_simp [hA_ne] at hmul
        linarith
      rw [hv] at hm
      exact hm
    exact ⟨hd1, hd2, hode, hdiv⟩
  -- Smooth factor Bw of weightA on [0, T]
  let Bw : ℝ → ℝ := fun t =>
    if t = 0 then 1 else (Real.sinh t / t) ^ (2 * α + 1) * Real.cosh t ^ (2 * β + 1)
  have hBw_pos : ∀ t, 0 ≤ t → 0 < Bw t := by
    intro t ht; dsimp only [Bw]; split_ifs with h0
    · exact one_pos
    · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
      exact mul_pos (Real.rpow_pos_of_pos (div_pos (Real.sinh_pos_iff.mpr htp) htp) _)
        (Real.rpow_pos_of_pos (Real.cosh_pos t) _)
  have hweightA_eq : ∀ t, 0 < t → weightA α β t = t ^ (2 * α + 1) * Bw t := by
    intro t ht; unfold weightA; dsimp only [Bw]
    rw [if_neg (ne_of_gt ht), Real.div_rpow (le_of_lt (Real.sinh_pos_iff.mpr ht)) (le_of_lt ht)]
    have hne : t ^ (2 * α + 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ht _)
    field_simp [hne]
  have hBw_cont : ContinuousOn Bw (Set.Icc 0 T) := by
    have hBw_lim : Tendsto Bw (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ => (Real.sinh t / t) ^ (2 * α + 1)) (𝓝[>] 0) (𝓝 ((1 : ℝ) ^ (2 * α + 1))) :=
        (Real.continuousAt_rpow_const 1 (2 * α + 1) (Or.inl one_ne_zero)).tendsto.comp tendsto_sinh_div_self
      have h2 : Tendsto (fun t : ℝ => Real.cosh t ^ (2 * β + 1)) (𝓝[>] 0) (𝓝 ((1 : ℝ) ^ (2 * β + 1))) := by
        have hc : ContinuousAt (fun t : ℝ => Real.cosh t ^ (2 * β + 1)) 0 :=
          Real.continuous_cosh.continuousAt.rpow_const (Or.inl (by simp))
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hm := h1.mul h2
      simp only [Real.one_rpow, mul_one] at hm
      refine hm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      dsimp only [Bw]; rw [if_neg (ne_of_gt (show 0 < t from ht))]
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      change Tendsto Bw (𝓝[Set.Icc 0 T] 0) (𝓝 (Bw 0))
      have hBw0 : Bw 0 = 1 := if_pos rfl
      rw [hBw0, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδ_lt⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hBw_lim) ε hε
      refine ⟨δ, hδ, fun x hx hxd => ?_⟩
      by_cases hx0 : x = 0
      · subst hx0; simpa [hBw0] using hε
      · exact hδ_lt (lt_of_le_of_ne hx.1 (Ne.symm hx0)) hxd
    · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hEq : Bw =ᶠ[𝓝 t] fun x => (Real.sinh x / x) ^ (2 * α + 1) * Real.cosh x ^ (2 * β + 1) := by
        filter_upwards [Ioi_mem_nhds htp] with x hx
        dsimp only [Bw]; rw [if_neg (ne_of_gt (show 0 < x from hx))]
      have hc1 : ContinuousAt (fun x : ℝ => (Real.sinh x / x) ^ (2 * α + 1)) t :=
        (Real.continuous_sinh.continuousAt.div continuousAt_id (ne_of_gt htp)).rpow_const
          (Or.inl (ne_of_gt (div_pos (Real.sinh_pos_iff.mpr htp) htp)))
      have hc2 : ContinuousAt (fun x : ℝ => Real.cosh x ^ (2 * β + 1)) t :=
        Real.continuous_cosh.continuousAt.rpow_const (Or.inl (ne_of_gt (Real.cosh_pos t)))
      exact ((hc1.mul hc2).congr hEq.symm).continuousWithinAt
  have hIcc_ne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, le_refl 0, le_of_lt hT⟩
  obtain ⟨tmin, htmin_mem, htmin_le⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hBw_cont
  obtain ⟨tmax, htmax_mem, htmax_ge⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hBw_cont
  let m_B : ℝ := Bw tmin
  let M_B : ℝ := Bw tmax
  have hmB_pos : 0 < m_B := hBw_pos tmin htmin_mem.1
  have hMB_pos : 0 < M_B := hBw_pos tmax htmax_mem.1
  have hBw_ge : ∀ s ∈ Set.Icc 0 T, m_B ≤ Bw s := fun s hs => htmin_le hs
  have hBw_le : ∀ s ∈ Set.Icc 0 T, Bw s ≤ M_B := fun s hs => htmax_ge hs
  -- Vanishing flux weightA * h₁ → 0 as t → 0+
  have hflux : Tendsto (fun t => weightA α β t * h₁ t) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨M₂₀, hM₂₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hh1_split.2
    let M₂ : ℝ := max M₂₀ 0
    have hM₂_nn : 0 ≤ M₂ := le_max_right _ _
    have h2α2_pos : 0 < 2 * α + 2 := by linarith
    have hmaj : Tendsto (fun t : ℝ => (M_B * M₂) * t ^ (2 * α + 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ => (M_B * M₂) * t ^ (2 * α + 2)) 0 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const 0 _ (Or.inr (le_of_lt h2α2_pos)))
      simpa [Real.zero_rpow (ne_of_gt h2α2_pos)] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    have ht0 : 0 < t := ht.1
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope h₁ h₂ ht0
      (hh1_cont.mono (Set.Icc_subset_Icc_right (le_of_lt ht.2)))
      (fun x hx => (hh_int x ⟨hx.1, lt_trans hx.2 ht.2⟩).2.1)
    rw [hh1_0, sub_zero, sub_zero] at hslope
    have hh1_le : |h₁ t| ≤ M₂ * t := by
      have hξ_Icc : ξ ∈ Set.Icc 0 T := ⟨le_of_lt hξ.1, le_of_lt (lt_trans hξ.2 ht.2)⟩
      have h2b : |h₂ ξ| ≤ M₂ := le_trans (by simpa [Real.norm_eq_abs] using hM₂₀ ξ hξ_Icc) (le_max_left _ _)
      have heq : h₁ t = h₂ ξ * t := by
        have htnz : t ≠ 0 := ne_of_gt ht0
        rw [hslope]; field_simp [htnz]
      rw [heq, abs_mul, abs_of_pos ht0]
      exact mul_le_mul_of_nonneg_right h2b (le_of_lt ht0)
    rw [Real.norm_eq_abs, hweightA_eq t ht0, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos ht0 _), abs_of_pos (hBw_pos t (le_of_lt ht0))]
    have hpow : t ^ (2 * α + 1) * t = t ^ (2 * α + 2) := by
      calc t ^ (2 * α + 1) * t = t ^ (2 * α + 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = t ^ ((2 * α + 1) + 1) := (Real.rpow_add ht0 _ _).symm
        _ = t ^ (2 * α + 2) := congrArg (t ^ ·) (by ring)
    calc t ^ (2 * α + 1) * Bw t * |h₁ t|
        ≤ t ^ (2 * α + 1) * M_B * (M₂ * t) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hBw_le t (Set.Ioo_subset_Icc_self ht)) (by positivity))
            hh1_le (abs_nonneg _) (by positivity)
      _ = (M_B * M₂) * (t ^ (2 * α + 1) * t) := by ring
      _ = (M_B * M₂) * t ^ (2 * α + 2) := by rw [hpow]
  -- Integral formula on (0, T)
  have h2α_gt : -1 < 2 * α + 1 := by linarith
  have h2α2_pos : 0 < 2 * α + 2 := by linarith
  obtain ⟨M_h_all, hMh_all⟩ := isCompact_Icc.exists_bound_of_continuousOn hh_cont
  have hint_eq : ∀ t ∈ Set.Ioo 0 T,
      IntervalIntegrable (fun s => -c * weightA α β s * h s) volume 0 t ∧
      weightA α β t * h₁ t = ∫ s in (0 : ℝ)..t, (-c * weightA α β s * h s) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hg_int : IntervalIntegrable (fun s => -c * weightA α β s * h s) volume 0 t := by
      have hmaj : IntervalIntegrable (fun s => (|c| * M_B * max M_h_all 0) * s ^ (2 * α + 1)) volume 0 t :=
        (intervalIntegral.intervalIntegrable_rpow' h2α_gt).const_mul _
      refine hmaj.mono_fun' ?_ ?_
      · rw [Set.uIoc_of_le (le_of_lt ht0)]
        have hw_c : ContinuousOn (weightA α β) (Set.Ioc 0 t) := fun s hs =>
          (hasDerivAt_weightA α β hs.1).continuousAt.continuousWithinAt
        exact ((continuousOn_const.mul hw_c).mul
          (hh_cont.mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right (le_of_lt ht.2))))).aestronglyMeasurable
          measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
        rw [Set.uIoc_of_le (le_of_lt ht0)] at hs
        have hs0 : 0 < s := hs.1
        have hsI : s ∈ Set.Icc 0 T := ⟨le_of_lt hs0, le_trans hs.2 (le_of_lt ht.2)⟩
        rw [Real.norm_eq_abs, hweightA_eq s hs0, abs_mul, abs_mul, abs_neg, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hs0 _), abs_of_pos (hBw_pos s (le_of_lt hs0))]
        have hhs : |h s| ≤ max M_h_all 0 :=
          le_trans (by simpa [Real.norm_eq_abs] using hMh_all s hsI) (le_max_left _ _)
        calc |c| * (s ^ (2 * α + 1) * Bw s) * |h s|
            ≤ |c| * (s ^ (2 * α + 1) * M_B) * max M_h_all 0 := by
              gcongr; exact hBw_le s hsI
          _ = (|c| * M_B * max M_h_all 0) * s ^ (2 * α + 1) := by ring
    refine ⟨hg_int, ?_⟩
    have hlim_L : Tendsto (fun ε => weightA α β t * h₁ t - weightA α β ε * h₁ ε)
        (𝓝[>] 0) (𝓝 (weightA α β t * h₁ t)) := by simpa using tendsto_const_nhds.sub hflux
    have hlim_R : Tendsto (fun ε => ∫ s in ε..t, (-c * weightA α β s * h s))
        (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..t, (-c * weightA α β s * h s))) := by
      have hi : IntegrableOn (fun s => -c * weightA α β s * h s) (Set.uIcc 0 t) volume := by
        rw [Set.uIcc_of_le (le_of_lt ht0)]
        exact hg_int.1.congr_set_ae Ioc_ae_eq_Icc.symm
      have hc_prim := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := t) hi
      rw [Set.uIcc_of_le (le_of_lt ht0)] at hc_prim
      have h0_lim : Tendsto (fun ε => ∫ s in (0 : ℝ)..ε, (-c * weightA α β s * h s)) (𝓝[>] 0) (𝓝 0) := by
        have h1 := (hc_prim 0 ⟨le_refl 0, le_of_lt ht0⟩).tendsto
        simp only [intervalIntegral.integral_same] at h1
        have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 t] 0 := by
          rw [nhdsWithin_le_iff, mem_nhdsWithin]
          exact ⟨Set.Iio t, isOpen_Iio, ht0, fun x hx => ⟨le_of_lt hx.2, le_of_lt hx.1⟩⟩
        exact h1.mono_left hle
      have hsub_lim : Tendsto (fun ε => (∫ s in (0 : ℝ)..t, (-c * weightA α β s * h s)) -
          (∫ s in (0 : ℝ)..ε, (-c * weightA α β s * h s)))
          (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..t, (-c * weightA α β s * h s))) := by
        simpa using tendsto_const_nhds.sub h0_lim
      refine hsub_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht0] with ε hε
      have hi1 : IntervalIntegrable (fun s => -c * weightA α β s * h s) volume 0 ε :=
        hg_int.mono_set (by rw [Set.uIcc_of_le (le_of_lt hε.1), Set.uIcc_of_le (le_of_lt ht0)]; exact Set.Icc_subset_Icc_right (le_of_lt hε.2))
      have hi2 : IntervalIntegrable (fun s => -c * weightA α β s * h s) volume ε t :=
        hg_int.mono_set (by rw [Set.uIcc_of_le (le_of_lt hε.2), Set.uIcc_of_le (le_of_lt ht0)]; exact Set.Icc_subset_Icc_left (le_of_lt hε.1))
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hEv : (fun ε => weightA α β t * h₁ t - weightA α β ε * h₁ ε) =ᶠ[𝓝[>] 0]
        fun ε => ∫ s in ε..t, (-c * weightA α β s * h s) := by
      filter_upwards [Ioo_mem_nhdsGT ht0] with ε hε
      have hd_on : ∀ x ∈ Set.uIcc ε t, HasDerivAt (fun y => weightA α β y * h₁ y)
          (-c * weightA α β x * h x) x := by
        intro x hx
        rw [Set.uIcc_of_le (le_of_lt hε.2)] at hx
        exact (hh_int x ⟨lt_of_lt_of_le hε.1 hx.1, lt_of_le_of_lt hx.2 ht.2⟩).2.2.2
      have hi2 : IntervalIntegrable (fun s => -c * weightA α β s * h s) volume ε t :=
        hg_int.mono_set (by rw [Set.uIcc_of_le (le_of_lt hε.2), Set.uIcc_of_le (le_of_lt ht0)]; exact Set.Icc_subset_Icc_left (le_of_lt hε.1))
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd_on hi2).symm
    exact tendsto_nhds_unique (hlim_L.congr' hEv) hlim_R
  -- Step 1: Contraction on [0, δ₁]
  let K_u : ℝ := |c| * M_B / (m_B * (2 * α + 2))
  have hKu_nn : 0 ≤ K_u := by positivity
  let δ₁ : ℝ := min (T / 2) (1 / (K_u + 1))
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hT) (by positivity)
  have hδ₁_ltT : δ₁ < T := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hT)
  have hδ₁_le1 : δ₁ ≤ 1 := le_trans (min_le_right _ _) (div_le_one_of_le₀ (by linarith) (by positivity))
  have hKu_δ₁ : K_u * δ₁ ^ 2 / 2 ≤ 1 / 2 := by
    have h1 : K_u * δ₁ ≤ 1 := by
      calc K_u * δ₁ ≤ K_u * (1 / (K_u + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hKu_nn
        _ = K_u / (K_u + 1) := by ring
        _ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : K_u * δ₁ ^ 2 ≤ 1 := by
      calc K_u * δ₁ ^ 2 = (K_u * δ₁) * δ₁ := by ring
        _ ≤ 1 * 1 := mul_le_mul h1 hδ₁_le1 (le_of_lt hδ₁_pos) zero_le_one
        _ = 1 := one_mul 1
    linarith
  have hIcc_δ₁_ne : (Set.Icc (0 : ℝ) δ₁).Nonempty := ⟨0, le_refl 0, le_of_lt hδ₁_pos⟩
  obtain ⟨tstar, htstar_mem, htstar_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_δ₁_ne
    ((hh_cont.mono (Set.Icc_subset_Icc_right (le_of_lt hδ₁_ltT))).abs)
  let M_h : ℝ := |h tstar|
  have hMh_nn : 0 ≤ M_h := abs_nonneg _
  have hh1_δ₁_bd : ∀ s ∈ Set.Icc 0 δ₁, |h₁ s| ≤ K_u * M_h * s := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0; simp [hh1_0]
    · have hsp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hs_Ioo : s ∈ Set.Ioo 0 T := ⟨hsp, lt_of_le_of_lt hs.2 hδ₁_ltT⟩
      obtain ⟨hg_int, hEq⟩ := hint_eq s hs_Ioo
      have hmaj : IntervalIntegrable (fun u => (|c| * M_B * M_h) * u ^ (2 * α + 1)) volume 0 s :=
        (intervalIntegral.intervalIntegrable_rpow' h2α_gt).const_mul _
      have h1 : |weightA α β s * h₁ s| ≤ (|c| * M_B * M_h) * (s ^ (2 * α + 2) / (2 * α + 2)) := by
        rw [hEq]
        have hle : |∫ u in (0 : ℝ)..s, (-c * weightA α β u * h u)| ≤
            ∫ u in (0 : ℝ)..s, (|c| * M_B * M_h) * u ^ (2 * α + 1) := by
          calc _ ≤ ∫ u in (0 : ℝ)..s, |-c * weightA α β u * h u| :=
                intervalIntegral.abs_integral_le_integral_abs (le_of_lt hsp)
            _ ≤ _ := by
                refine intervalIntegral.integral_mono_ae_restrict (le_of_lt hsp) hg_int.abs hmaj ?_
                rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                have hu0 : 0 < u := hu.1
                have hu_δ₁ : u ∈ Set.Icc 0 δ₁ := ⟨le_of_lt hu0, le_trans hu.2 hs.2⟩
                have hu_T : u ∈ Set.Icc 0 T := ⟨le_of_lt hu0, le_of_lt (lt_of_le_of_lt (le_trans hu.2 hs.2) hδ₁_ltT)⟩
                rw [hweightA_eq u hu0, abs_mul, abs_mul, abs_neg, abs_mul,
                  abs_of_pos (Real.rpow_pos_of_pos hu0 _), abs_of_pos (hBw_pos u (le_of_lt hu0))]
                have hhu : |h u| ≤ M_h := htstar_max hu_δ₁
                calc |c| * (u ^ (2 * α + 1) * Bw u) * |h u|
                    ≤ |c| * (u ^ (2 * α + 1) * M_B) * M_h := by gcongr; exact hBw_le u hu_T
                  _ = (|c| * M_B * M_h) * u ^ (2 * α + 1) := by ring
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl h2α_gt)] at hle
        have hadd : 2 * α + 1 + 1 = 2 * α + 2 := by ring
        rw [hadd, Real.zero_rpow (ne_of_gt h2α2_pos), sub_zero] at hle
        exact hle
      rw [abs_mul, abs_of_pos (weightA_pos α β hsp), hweightA_eq s hsp] at h1
      have hden_ge : m_B * s ^ (2 * α + 1) ≤ s ^ (2 * α + 1) * Bw s := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hBw_ge s (Set.Ioo_subset_Icc_self hs_Ioo)) (by positivity)
      have h2 : (m_B * s ^ (2 * α + 1)) * |h₁ s| ≤ (|c| * M_B * M_h) * (s ^ (2 * α + 2) / (2 * α + 2)) :=
        le_trans (mul_le_mul_of_nonneg_right hden_ge (abs_nonneg _)) h1
      have hpow : s ^ (2 * α + 2) / s ^ (2 * α + 1) = s := by
        rw [← Real.rpow_sub hsp]
        have hsub : 2 * α + 2 - (2 * α + 1) = 1 := by ring
        rw [hsub, Real.rpow_one]
      have hden_pos : 0 < m_B * s ^ (2 * α + 1) := mul_pos hmB_pos (Real.rpow_pos_of_pos hsp _)
      rw [← le_div_iff₀' hden_pos] at h2
      have hne_s : s ^ (2 * α + 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hsp _)
      calc |h₁ s| ≤ (|c| * M_B * M_h) * (s ^ (2 * α + 2) / (2 * α + 2)) / (m_B * s ^ (2 * α + 1)) := h2
        _ = (|c| * M_B / (m_B * (2 * α + 2))) * M_h * (s ^ (2 * α + 2) / s ^ (2 * α + 1)) := by
            field_simp [ne_of_gt hmB_pos, ne_of_gt h2α2_pos, hne_s]
        _ = K_u * M_h * s := by rw [hpow]
  have hMh_zero : M_h = 0 := by
    have hle : M_h ≤ (1 / 2) * M_h := by
      by_cases ht0 : tstar = 0
      · dsimp only [M_h]; rw [ht0, hh_0, abs_zero]; linarith
      · have hftc : h tstar - h 0 = ∫ s in (0 : ℝ)..tstar, h₁ s := by
          have hd_on : ∀ x ∈ Set.Ioo 0 tstar, HasDerivAt h (h₁ x) x := fun x hx =>
            (hh_int x ⟨hx.1, lt_trans hx.2 (lt_of_le_of_lt htstar_mem.2 hδ₁_ltT)⟩).1
          have hi : IntervalIntegrable h₁ volume 0 tstar :=
            (hh1_cont.mono (Set.Icc_subset_Icc_right (le_of_lt (lt_of_le_of_lt htstar_mem.2 hδ₁_ltT)))).intervalIntegrable_of_Icc
              htstar_mem.1
          exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htstar_mem.1
            (hh_cont.mono (Set.Icc_subset_Icc_right (le_of_lt (lt_of_le_of_lt htstar_mem.2 hδ₁_ltT))))
            hd_on hi).symm
        rw [hh_0, sub_zero] at hftc
        have h1 : M_h ≤ ∫ s in (0 : ℝ)..tstar, (K_u * M_h * s) := by
          calc M_h = |h tstar| := rfl
            _ = |∫ s in (0 : ℝ)..tstar, h₁ s| := by rw [hftc]
            _ ≤ ∫ s in (0 : ℝ)..tstar, |h₁ s| :=
                intervalIntegral.abs_integral_le_integral_abs htstar_mem.1
            _ ≤ _ := by
                refine intervalIntegral.integral_mono_on htstar_mem.1
                  ((hh1_cont.mono (Set.Icc_subset_Icc_right (le_of_lt (lt_of_le_of_lt htstar_mem.2 hδ₁_ltT)))).abs.intervalIntegrable_of_Icc
                    htstar_mem.1)
                  (Continuous.intervalIntegrable (by fun_prop) 0 tstar) fun s hs =>
                    hh1_δ₁_bd s ⟨hs.1, le_trans hs.2 htstar_mem.2⟩
        have hval : ∫ s in (0 : ℝ)..tstar, (K_u * M_h * s) = (K_u * tstar ^ 2 / 2) * M_h := by
          have hrew : (fun s => K_u * M_h * s) = fun s => (K_u * M_h) * s := rfl
          rw [hrew, intervalIntegral.integral_const_mul, integral_id]; ring
        rw [hval] at h1
        calc M_h ≤ (K_u * tstar ^ 2 / 2) * M_h := h1
          _ ≤ (K_u * δ₁ ^ 2 / 2) * M_h :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htstar_mem.1 htstar_mem.2 2) hKu_nn)
                  (by norm_num))
                hMh_nn
          _ ≤ (1 / 2) * M_h := mul_le_mul_of_nonneg_right hKu_δ₁ hMh_nn
    linarith
  have hh_zero_left : ∀ t ∈ Set.Icc 0 δ₁, h t = 0 := by
    intro t ht
    have h1 : |h t| ≤ 0 := by rw [← hMh_zero]; exact htstar_max ht
    exact abs_nonpos_iff.mp h1
  have hh1_δ₁_zero : h₁ δ₁ = 0 := by
    have h1 : |h₁ δ₁| ≤ 0 := by
      have := hh1_δ₁_bd δ₁ ⟨le_of_lt hδ₁_pos, le_refl δ₁⟩
      rwa [hMh_zero, mul_zero, zero_mul] at this
    exact abs_nonpos_iff.mp h1
  have hh_zero_right : ∀ t ∈ Set.Icc δ₁ T, h t = 0 :=
    jacobi_unique_energy_right α β c δ₁ T hδ₁_pos hδ₁_ltT
      (hh_cont.mono (Set.Icc_subset_Icc_left (le_of_lt hδ₁_pos)))
      (hh1_cont.mono (Set.Icc_subset_Icc_left (le_of_lt hδ₁_pos)))
      (hh_zero_left δ₁ ⟨le_of_lt hδ₁_pos, le_refl δ₁⟩) hh1_δ₁_zero
      (fun t ht =>
        let h_all := hh_int t ⟨lt_trans hδ₁_pos ht.1, ht.2⟩
        ⟨h_all.1, h_all.2.1, h_all.2.2.1⟩)
  intro t ht
  have hh0 : h t = 0 := by
    by_cases hle : t ≤ δ₁
    · exact hh_zero_left t ⟨ht.1, hle⟩
    · push Not at hle
      exact hh_zero_right t ⟨le_of_lt hle, ht.2⟩
  dsimp only [h] at hh0
  linarith

/-- Global existence and uniqueness of the Jacobi function `φ_λ^{(α,β)}` on `[0, ∞)` for every
`α > -1`, `β : ℝ`, and `lam > 0`. -/
lemma exists_unique_jacobi_global {α : ℝ} (hα : -1 < α) (β : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ f : ℝ → ℝ,
      IsJacobiFunction α β lam f ∧
      ∀ g : ℝ → ℝ, IsJacobiFunction α β lam g → ∀ t : ℝ, 0 ≤ t → g t = f t := by
  obtain ⟨B⟩ := exists_besselKernel hα
  have hloc : ∀ n : ℕ, ∃ fn : ℝ → ℝ,
      ContDiffOn ℝ 2 fn (Set.Icc 0 ((n : ℝ) + 1)) ∧
      fn 0 = 1 ∧
      HasDerivWithinAt fn 0 (Set.Ici 0) 0 ∧
      ∀ t ∈ Set.Ioc 0 ((n : ℝ) + 1), jacobiOp α β fn t = -(lam ^ 2 + (α + β + 1) ^ 2) * fn t := by
    intro n
    have hTn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨C_rem, hCrem_pos, hvol⟩ := exists_volterra_solution hα β B 0 (show 0 < ((n : ℝ) + 1) + 1 by positivity) hlam
    obtain ⟨R, hR_cont, _hR0, hR_bd, hR_eq⟩ := hvol lam (le_refl lam)
    have hJ := volterra_to_jacobi_on_Icc hα β B 0 hlam hTn hCrem_pos hR_cont hR_bd hR_eq
    exact ⟨_, hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2.1⟩
  let fn : ℕ → ℝ → ℝ := fun n => Classical.choose (hloc n)
  have hfn : ∀ n : ℕ,
      ContDiffOn ℝ 2 (fn n) (Set.Icc 0 ((n : ℝ) + 1)) ∧
      fn n 0 = 1 ∧
      HasDerivWithinAt (fn n) 0 (Set.Ici 0) 0 ∧
      ∀ t ∈ Set.Ioc 0 ((n : ℝ) + 1), jacobiOp α β (fn n) t = -(lam ^ 2 + (α + β + 1) ^ 2) * fn n t :=
    fun n => Classical.choose_spec (hloc n)
  have hcompat : ∀ (m n : ℕ), m ≤ n → ∀ t ∈ Set.Icc 0 ((m : ℝ) + 1), fn m t = fn n t := by
    intro m n hmn
    have hTm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hsub : Set.Icc (0 : ℝ) ((m : ℝ) + 1) ⊆ Set.Icc 0 ((n : ℝ) + 1) :=
      Set.Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact jacobi_unique_on_Icc hα β lam ((m : ℝ) + 1) hTm
      (hfn m).1 ((hfn n).1.mono hsub) (hfn m).2.1 (hfn n).2.1
      ((hfn m).2.2.1.mono Set.Icc_subset_Ici_self) ((hfn n).2.2.1.mono Set.Icc_subset_Ici_self)
      (fun t ht => (hfn m).2.2.2 t ⟨ht.1, le_of_lt ht.2⟩)
      (fun t ht => (hfn n).2.2.2 t ⟨ht.1, le_trans (le_of_lt ht.2) (by exact_mod_cast Nat.add_le_add_right hmn 1)⟩)
  let f : ℝ → ℝ := fun t => fn ⌊t⌋₊ t
  have hf_eq_fn : ∀ (N : ℕ) (t : ℝ), t ∈ Set.Icc 0 ((N : ℝ) + 1) → f t = fn N t := by
    intro N t ht
    dsimp only [f]
    have hfl_le : ⌊t⌋₊ ≤ N + 1 := by
      have : (N : ℝ) + 1 = ((N + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [this] at ht
      exact Nat.floor_le_of_le ht.2
    by_cases hk : ⌊t⌋₊ ≤ N
    · exact hcompat ⌊t⌋₊ N hk t ⟨ht.1, le_of_lt (Nat.lt_floor_add_one t)⟩
    · have hk_eq : ⌊t⌋₊ = N + 1 := by omega
      rw [hk_eq]
      exact (hcompat N (N + 1) (Nat.le_succ N) t ht).symm
  have hf_is : IsJacobiFunction α β lam f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      let N : ℕ := ⌊x⌋₊ + 1
      have hx_lt : x < (N : ℝ) + 1 := by
        dsimp only [N]; push_cast; linarith [Nat.lt_floor_add_one x]
      have hmem : Set.Icc (0 : ℝ) ((N : ℝ) + 1) ∈ 𝓝[Set.Ici 0] x := by
        rw [mem_nhdsWithin]
        exact ⟨Set.Iio ((N : ℝ) + 1), isOpen_Iio, hx_lt, fun y hy => ⟨hy.2, le_of_lt hy.1⟩⟩
      have hEq : f =ᶠ[𝓝[Set.Ici 0] x] fn N := by
        filter_upwards [hmem] with y hy
        exact hf_eq_fn N y hy
      have hcN : ContDiffWithinAt ℝ 2 (fn N) (Set.Ici 0) x :=
        ((hfn N).1 x ⟨hx, le_of_lt hx_lt⟩).mono_of_mem_nhdsWithin hmem
      exact hcN.congr_of_eventuallyEq hEq (hf_eq_fn N x ⟨hx, le_of_lt hx_lt⟩)
    · exact (hf_eq_fn 0 0 ⟨le_refl 0, by norm_num⟩).trans (hfn 0).2.1
    · have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Ici 0] 0 := by
        rw [mem_nhdsWithin]
        exact ⟨Set.Iio 1, isOpen_Iio, Set.mem_Iio.mpr one_pos, fun y hy => ⟨hy.2, le_of_lt hy.1⟩⟩
      have hEq : f =ᶠ[𝓝[Set.Ici 0] 0] fn 0 := by
        filter_upwards [hmem] with y hy
        exact hf_eq_fn 0 y ⟨hy.1, by linarith [hy.2]⟩
      exact (hfn 0).2.2.1.congr_of_eventuallyEq hEq (hf_eq_fn 0 0 ⟨le_refl 0, by norm_num⟩)
    · intro t ht
      let N : ℕ := ⌊t⌋₊ + 1
      have ht_lt : t < (N : ℝ) + 1 := by
        dsimp only [N]; push_cast; linarith [Nat.lt_floor_add_one t]
      have hEq : f =ᶠ[𝓝 t] fn N := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨ht, ht_lt⟩] with y hy
        exact hf_eq_fn N y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      have hd1_eq : deriv f =ᶠ[𝓝 t] deriv (fn N) := hEq.deriv
      have hd1_at : deriv f t = deriv (fn N) t := hEq.deriv_eq
      have hd2_at : deriv (deriv f) t = deriv (deriv (fn N)) t := hd1_eq.deriv_eq
      have hf_at : f t = fn N t := hf_eq_fn N t ⟨le_of_lt ht, le_of_lt ht_lt⟩
      unfold jacobiOp
      rw [hd2_at, hd1_at, hf_at]
      exact (hfn N).2.2.2 t ⟨ht, le_of_lt ht_lt⟩
  refine ⟨f, hf_is, fun g hg t ht => ?_⟩
  have hT : 0 < t + 1 := by linarith
  exact jacobi_unique_on_Icc hα β lam (t + 1) hT
    (hg.1.mono Set.Icc_subset_Ici_self) (hf_is.1.mono Set.Icc_subset_Ici_self)
    hg.2.1 hf_is.2.1
    (hg.2.2.1.mono Set.Icc_subset_Ici_self) (hf_is.2.2.1.mono Set.Icc_subset_Ici_self)
    (fun s hs => hg.2.2.2 s hs.1) (fun s hs => hf_is.2.2.2 s hs.1)
    t ⟨ht, by linarith⟩

end MO443831Proof

/-! ### Section 7: Final theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_443831.main := by
  intro α β hα _hαβ1 _hαβ2
  refine ⟨MO443831Proof.aCoeff α (β : ℝ),
    MO443831Proof.aCoeff_differentiableOn α (β : ℝ),
    fun lam hlam => MO443831Proof.exists_unique_jacobi_global hα (β : ℝ) hlam,
    fun M T hT => ?_⟩
  obtain ⟨B⟩ := MO443831Proof.exists_besselKernel hα
  obtain ⟨C_rem, hCrem_pos, hvol⟩ :=
    MO443831Proof.exists_volterra_solution hα (β : ℝ) B M (show 0 < T + 1 by linarith) one_pos
  refine ⟨C_rem, hCrem_pos, fun lam t hlam1 ht0 htT f hf => ?_⟩
  have hlam : 0 < lam := lt_of_lt_of_le one_pos hlam1
  obtain ⟨R, hR_cont, _hR0, hR_bd, hR_eq⟩ := hvol lam hlam1
  have hJ := MO443831Proof.volterra_to_jacobi_on_Icc hα (β : ℝ) B M hlam hT hCrem_pos hR_cont hR_bd hR_eq
  let f_vol : ℝ → ℝ := fun x =>
    if 0 < x then (MO443831Proof.partialSum α (β : ℝ) M lam x + R x) /
      Real.sqrt (OMA.S_mo_443831.weightA α (β : ℝ) x) else 1
  have hft_eq : f t = f_vol t :=
    MO443831Proof.jacobi_unique_on_Icc hα (β : ℝ) lam T hT
      (hf.1.mono Set.Icc_subset_Ici_self) hJ.1
      hf.2.1 hJ.2.1
      (hf.2.2.1.mono Set.Icc_subset_Ici_self) (hJ.2.2.1.mono Set.Icc_subset_Ici_self)
      (fun s hs => hf.2.2.2 s hs.1) (fun s hs => hJ.2.2.2.1 s ⟨hs.1, le_of_lt hs.2⟩)
      t ⟨le_of_lt ht0, htT⟩
  have hmul_eq : Real.sqrt (OMA.S_mo_443831.weightA α (β : ℝ) t) * f t =
      MO443831Proof.partialSum α (β : ℝ) M lam t + R t := by
    rw [hft_eq]
    exact hJ.2.2.2.2 t ⟨ht0, htT⟩
  have hsum_eq :
      ∑ m ∈ Finset.range (M + 1),
        MO443831Proof.aCoeff α (β : ℝ) m (t : ℂ) *
          ((OMA.S_mo_443831.scriptJ (α + (m : ℝ)) (lam * t) /
            lam ^ ((m : ℝ) + α + 1 / 2) : ℝ) : ℂ) =
      ((MO443831Proof.partialSum α (β : ℝ) M lam t : ℝ) : ℂ) := by
    unfold MO443831Proof.partialSum MO443831Proof.psi
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MO443831Proof.aCoeff_ofReal_eq]
    have hexp : (m : ℝ) + α + 1 / 2 = α + (m : ℝ) + 1 / 2 := by ring
    rw [hexp]
  rw [hmul_eq, hsum_eq]
  have hsub_eq : ((MO443831Proof.partialSum α (β : ℝ) M lam t + R t : ℝ) : ℂ) -
      ((MO443831Proof.partialSum α (β : ℝ) M lam t : ℝ) : ℂ) = ((R t : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsub_eq, Complex.norm_real, Real.norm_eq_abs]
  calc |R t| ≤ C_rem * MO443831Proof.weightW α M lam t := hR_bd t ht0 (by linarith)
    _ = C_rem * (t ^ (α + 2 * (M : ℝ) + 5 / 2) / (1 + lam * t) ^ (α + (M : ℝ) + 3 / 2)) := by
        rw [MO443831Proof.weightW_of_pos α M lam ht0]
