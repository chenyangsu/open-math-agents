import OMAReductions.R_mo_315925_R1
import Mathlib

-- Step mo-315925.R1.H1: Annular Shifted Erdos-Turan Root-Concentration Bound
-- Credit: @chenyangsu

open Polynomial Metric

namespace OMA_mo315925H1

/-- Reflected root: `w⁻¹` outside the unit disc, `conj w` inside. -/
noncomputable def aa (w : ℂ) : ℂ := if 1 ≤ ‖w‖ then w⁻¹ else (starRingEnd ℂ) w

lemma norm_aa_le (w : ℂ) : ‖aa w‖ ≤ 1 := by
  unfold aa
  split_ifs with h
  · rw [norm_inv]; exact inv_le_one_of_one_le₀ h
  · rw [Complex.norm_conj]; linarith [not_le.mp h]

lemma norm_one_sub_aa_mul_le (w z : ℂ) (hz : ‖z‖ = 1) : ‖1 - aa w * z‖ ≤ ‖z - w‖ := by
  unfold aa
  split_ifs with h
  · have hw : w ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h; linarith
    have : 1 - w⁻¹ * z = (w - z) / w := by field_simp
    rw [this, norm_div, norm_sub_rev]
    exact div_le_self (norm_nonneg _) h
  · have hzz : (starRingEnd ℂ) z * z = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
    have : 1 - (starRingEnd ℂ) w * z = z * (starRingEnd ℂ) (z - w) := by
      rw [map_sub]; linear_combination (-1 : ℂ) * hzz
    rw [this, norm_mul, hz, one_mul, Complex.norm_conj]

lemma norm_eval_le (f : ℂ[X]) (n : ℕ) (hdeg : f.natDegree < n)
    (hc : ∀ k, f.coeff k = 0 ∨ f.coeff k = 1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖f.eval z‖ ≤ n := by
  rw [eval_eq_sum_range]
  calc ‖∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * z ^ i‖
      ≤ ∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i * z ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), (1 : ℝ) := by
        apply Finset.sum_le_sum; intro i _
        rw [norm_mul, norm_pow]
        have h1 : ‖f.coeff i‖ ≤ 1 := by rcases hc i with h | h <;> simp [h]
        have h2 : ‖z‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
        calc ‖f.coeff i‖ * ‖z‖ ^ i ≤ 1 * 1 := by gcongr
          _ = 1 := by ring
    _ = f.natDegree + 1 := by simp
    _ ≤ n := by exact_mod_cast hdeg

/-- The reflected product. -/
noncomputable def QQ (s : Multiset ℂ) (z : ℂ) : ℂ := (s.map fun w => 1 - aa w * z).prod

/-- The logarithm of the reflected product. -/
noncomputable def FF (s : Multiset ℂ) (z : ℂ) : ℂ :=
  (s.map fun w => Complex.log (1 - aa w * z)).sum

lemma QQ_diff (s : Multiset ℂ) : Differentiable ℂ (QQ s) := by
  induction s using Multiset.induction_on with
  | empty => unfold QQ; simp
  | cons a s ih =>
    have : QQ (a ::ₘ s) = fun z => (1 - aa a * z) * QQ s z := by
      funext z; simp [QQ, Multiset.map_cons, Multiset.prod_cons]
    rw [this]
    exact Differentiable.mul (by fun_prop) ih

lemma re_pos_of_lt (a z : ℂ) (ha : ‖a‖ ≤ 1) (hz : ‖z‖ < 1) : 0 < (1 - a * z).re := by
  have h1 : ‖a * z‖ < 1 := by
    rw [norm_mul]
    calc ‖a‖ * ‖z‖ ≤ 1 * ‖z‖ := by gcongr
      _ < 1 := by linarith
  have h2 : (a * z).re ≤ ‖a * z‖ := Complex.re_le_norm _
  simp only [Complex.sub_re, Complex.one_re]
  linarith

lemma FF_diff (s : Multiset ℂ) : DifferentiableOn ℂ (FF s) (ball 0 1) := by
  induction s using Multiset.induction_on with
  | empty => unfold FF; simp
  | cons a s ih =>
    have : FF (a ::ₘ s) = fun z => Complex.log (1 - aa a * z) + FF s z := by
      funext z; simp [FF, Multiset.map_cons, Multiset.sum_cons]
    rw [this]
    refine DifferentiableOn.add ?_ ih
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.clog (by fun_prop)
    rw [mem_ball_zero_iff] at hz
    exact Or.inl (re_pos_of_lt _ _ (norm_aa_le a) hz)

lemma FF_zero (s : Multiset ℂ) : FF s 0 = 0 := by
  simp [FF]

lemma FF_re (s : Multiset ℂ) (z : ℂ) :
    (FF s z).re = (s.map fun w => Real.log ‖1 - aa w * z‖).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [FF]
  | cons a s ih =>
    simp only [FF, Multiset.map_cons, Multiset.sum_cons, Complex.add_re, Complex.log_re] at ih ⊢
    rw [ih]

lemma norm_QQ (s : Multiset ℂ) (z : ℂ) :
    ‖QQ s z‖ = (s.map fun w => ‖1 - aa w * z‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [QQ]
  | cons a s ih =>
    simp only [QQ, Multiset.map_cons, Multiset.prod_cons, norm_mul] at ih ⊢
    rw [ih]

lemma norm_one_sub_real_mul_pos (u : ℂ) (hu : ‖u‖ ≤ 1) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < ‖1 - (t : ℂ) * u‖ := by
  have h1 : ‖(t : ℂ) * u‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    calc t * ‖u‖ ≤ t * 1 := by gcongr
      _ < 1 := by linarith
  have h2 : ‖(1 : ℂ)‖ ≤ ‖1 - (t : ℂ) * u‖ + ‖(t : ℂ) * u‖ := norm_le_norm_sub_add _ _
  rw [norm_one] at h2
  linarith

lemma g_lower (u : ℂ) (hu : ‖u‖ ≤ 1) (t1 t2 : ℝ) (h1 : 0 ≤ t1) (h12 : t1 ≤ t2) (h2 : t2 < 1) :
    -(t2 - t1) ≤ Real.log ‖1 - (t1 : ℂ) * u‖ - Real.log ‖1 - (t2 : ℂ) * u‖ := by
  have hA := norm_one_sub_real_mul_pos u hu t2 (by linarith) h2
  have hB := norm_one_sub_real_mul_pos u hu t1 h1 (by linarith)
  have p1 : 0 < 1 + t1 := by linarith
  have p2 : 0 < 1 + t2 := by linarith
  have hu2 : u.re * u.re + u.im * u.im ≤ 1 := by
    have : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    rwa [Complex.sq_norm, Complex.normSq_apply] at this
  have hx : -1 ≤ u.re := by
    have := Complex.abs_re_le_norm u
    have := neg_abs_le u.re
    linarith
  have key : ‖1 - (t2 : ℂ) * u‖ * (1 + t1) ≤ ‖1 - (t1 : ℂ) * u‖ * (1 + t2) := by
    rw [← sq_le_sq₀ (mul_nonneg hA.le p1.le) (mul_nonneg hB.le p2.le), mul_pow, mul_pow,
      Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im, zero_mul, sub_zero,
      add_zero, zero_sub]
    have e1 : 0 ≤ (t2 - t1) * ((1 - (u.re * u.re + u.im * u.im)) * (t1 + t2 + 2 * t1 * t2)) := by
      apply mul_nonneg (by linarith)
      apply mul_nonneg (by linarith)
      have : 0 ≤ t1 * t2 := mul_nonneg h1 (by linarith)
      linarith
    have e2 : 0 ≤ (t2 - t1) * (2 * (1 - t1 * t2) * (1 + u.re)) := by
      apply mul_nonneg (by linarith)
      apply mul_nonneg (mul_nonneg (by norm_num) ?_) (by linarith)
      nlinarith
    nlinarith [e1, e2]
  have hlog : Real.log ((1 + t1) / (1 + t2)) ≤
      Real.log ‖1 - (t1 : ℂ) * u‖ - Real.log ‖1 - (t2 : ℂ) * u‖ := by
    rw [← Real.log_div hB.ne' hA.ne']
    apply Real.log_le_log (div_pos p1 p2)
    rw [div_le_div_iff₀ p2 hA]
    linarith [key]
  have h3 := Real.one_sub_inv_le_log_of_pos (x := (1 + t1) / (1 + t2)) (div_pos p1 p2)
  rw [inv_div] at h3
  have h4 : -(t2 - t1) ≤ 1 - (1 + t2) / (1 + t1) := by
    have : (1 + t2) / (1 + t1) ≤ 1 + (t2 - t1) := by
      rw [div_le_iff₀ p1]
      nlinarith
    linarith
  linarith

lemma g_near (u : ℂ) (hu : ‖u‖ ≤ 1) (ε r : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hr : 5 * r ≤ ε)
    (hur : ‖1 - u‖ < r) :
    1 / 3 ≤ Real.log ‖1 - ((1 - 2 * ε : ℝ) : ℂ) * u‖ - Real.log ‖1 - ((1 - ε : ℝ) : ℂ) * u‖ := by
  have hA := norm_one_sub_real_mul_pos u hu (1 - ε) (by linarith) (by linarith)
  have hB := norm_one_sub_real_mul_pos u hu (1 - 2 * ε) (by linarith) (by linarith)
  have hr0 : 0 ≤ r := le_trans (norm_nonneg _) hur.le
  -- upper bound for the t2 factor
  have hup : ‖1 - ((1 - ε : ℝ) : ℂ) * u‖ ≤ ε + r := by
    have e : 1 - ((1 - ε : ℝ) : ℂ) * u = (ε : ℂ) + ((1 - ε : ℝ) : ℂ) * (1 - u) := by
      push_cast; ring
    rw [e]
    calc ‖(ε : ℂ) + ((1 - ε : ℝ) : ℂ) * (1 - u)‖
        ≤ ‖(ε : ℂ)‖ + ‖((1 - ε : ℝ) : ℂ) * (1 - u)‖ := norm_add_le _ _
      _ = ε + (1 - ε) * ‖1 - u‖ := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hε, abs_of_nonneg (by linarith)]
      _ ≤ ε + r := by nlinarith [norm_nonneg (1 - u)]
  have hlo : 2 * ε - r ≤ ‖1 - ((1 - 2 * ε : ℝ) : ℂ) * u‖ := by
    have e : ((2 * ε : ℝ) : ℂ) = (1 - ((1 - 2 * ε : ℝ) : ℂ) * u) - ((1 - 2 * ε : ℝ) : ℂ) * (1 - u) := by
      push_cast; ring
    have h := norm_sub_le (1 - ((1 - 2 * ε : ℝ) : ℂ) * u) (((1 - 2 * ε : ℝ) : ℂ) * (1 - u))
    rw [← e, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by linarith), abs_of_nonneg (by linarith)] at h
    nlinarith [norm_nonneg (1 - u)]
  have hratio : ‖1 - ((1 - ε : ℝ) : ℂ) * u‖ / ‖1 - ((1 - 2 * ε : ℝ) : ℂ) * u‖ ≤ 2 / 3 := by
    rw [div_le_iff₀ hB]
    linarith
  have h3 := Real.one_sub_inv_le_log_of_pos
    (x := ‖1 - ((1 - 2 * ε : ℝ) : ℂ) * u‖ / ‖1 - ((1 - ε : ℝ) : ℂ) * u‖) (by positivity)
  rw [inv_div, Real.log_div hB.ne' hA.ne'] at h3
  linarith

lemma count_sum (s : Multiset ℂ) (g : ℂ → ℝ) (p : ℂ → Prop) [DecidablePred p] (ε c : ℝ)
    (hε : 0 ≤ ε) (h1 : ∀ w ∈ s, p w → c ≤ g w) (h2 : ∀ w ∈ s, -ε ≤ g w) :
    c * ((s.filter p).card : ℝ) - ε * (s.card : ℝ) ≤ (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ih' := ih (fun w hw hp => h1 w (Multiset.mem_cons_of_mem hw) hp)
      (fun w hw => h2 w (Multiset.mem_cons_of_mem hw))
    have ha1 := h1 a (Multiset.mem_cons_self a s)
    have ha2 := h2 a (Multiset.mem_cons_self a s)
    by_cases hp : p a
    · rw [Multiset.filter_cons_of_pos _ hp]
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
      push_cast
      linarith [ha1 hp]
    · rw [Multiset.filter_cons_of_neg _ hp]
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
      push_cast
      linarith

lemma norm_prod_map (s : Multiset ℂ) (h : ℂ → ℂ) :
    ‖(s.map h).prod‖ = (s.map fun v => ‖h v‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul] at ih ⊢
    rw [ih]

theorem main_bound : OMA.R_mo_315925_R1.H1 := by
  refine ⟨17, by norm_num, ?_⟩
  intro n hn hn3 f hf hdeg hc r hr1 hr2
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) with hζdef
  have hζ : ‖ζ‖ = 1 := by rw [hζdef, Complex.norm_exp]; simp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
  set S := Real.sqrt ((n : ℝ) * Real.log n) with hS
  have hSpos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS2 : S ^ 2 = n * Real.log n := Real.sq_sqrt (by positivity)
  have hcard : (f.roots.card : ℝ) < n := by
    rw [IsAlgClosed.card_roots_eq_natDegree]; exact_mod_cast hdeg
  have hN : ((f.roots.filter (fun w => ‖ζ - w‖ < r)).card : ℝ) ≤ f.roots.card := by
    exact_mod_cast Multiset.card_le_card (Multiset.filter_le _ _)
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr1
  have hnr : 0 < (n : ℝ) * r := mul_pos hnpos hr0
  by_cases hbig : 1 / 10 ≤ r ∨ (n : ℝ) ≤ 10 * S
  · rcases hbig with h | h
    · have : (n : ℝ) / 10 ≤ n * r := by nlinarith
      linarith
    · linarith
  rw [not_or, not_le, not_le] at hbig
  obtain ⟨hrs, hSs⟩ := hbig
  obtain ⟨m, hm⟩ : ∃ m, m = max r (S / n) := ⟨_, rfl⟩
  have hm_r : r ≤ m := hm ▸ le_max_left _ _
  have hm_S : S / n ≤ m := hm ▸ le_max_right _ _
  have hm_lt : m < 1 / 10 := by
    rw [hm]
    refine max_lt hrs ?_
    rw [div_lt_iff₀ hnpos]; linarith
  have hnm : (n : ℝ) * m ≤ n * r + S := by
    rcases le_total r (S / n) with h | h
    · rw [hm, max_eq_right h, mul_div_cancel₀ _ hnpos.ne']; linarith
    · rw [hm, max_eq_left h]; linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 5 * m := ⟨_, rfl⟩
  have hεpos : 0 < ε := by linarith
  have hε2 : ε ≤ 1 / 2 := by linarith
  -- monic factorization
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hmonic : f.Monic := by
    rcases hc f.natDegree with h | h
    · exact absurd h hlc
    · exact h
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
    IsAlgClosed.card_roots_eq_natDegree
  have heval : ∀ z : ℂ, ‖f.eval z‖ = (f.roots.map fun v => ‖z - v‖).prod := by
    intro z
    conv_lhs => rw [← hprod]
    rw [eval_multiset_prod, Multiset.map_map, norm_prod_map]
    congr 1
    apply Multiset.map_congr rfl
    intro v _
    simp
  -- maximum modulus bound for the reflected product
  have hQbound : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖QQ f.roots z‖ ≤ n := by
    intro z hz
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (0 : ℂ)) (r := 1))
      (QQ_diff f.roots).diffContOnCl
    · intro w hw
      rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hw
      rw [norm_QQ]
      calc (f.roots.map fun v => ‖1 - aa v * w‖).prod
          ≤ (f.roots.map fun v => ‖w - v‖).prod :=
            Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _)
              (fun v _ => norm_one_sub_aa_mul_le v w hw)
        _ = ‖f.eval w‖ := (heval w).symm
        _ ≤ n := norm_eval_le f n hdeg hc w hw.le
    · rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]; exact hz
  have hD : ∀ z : ℂ, ‖z‖ < 1 → (FF f.roots z).re ≤ Real.log n := by
    intro z hz
    rw [FF_re]
    have hne : ∀ w : ℂ, 1 - aa w * z ≠ 0 := by
      intro w h0
      have := re_pos_of_lt (aa w) z (norm_aa_le w) hz
      rw [h0, Complex.zero_re] at this
      exact lt_irrefl _ this
    have hpos : ∀ x ∈ f.roots.map (fun w => ‖1 - aa w * z‖), x ≠ 0 := by
      intro x hx
      obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx
      exact (norm_pos_iff.mpr (hne w)).ne'
    have hmap : (f.roots.map fun w => Real.log ‖1 - aa w * z‖) =
        (f.roots.map fun w => ‖1 - aa w * z‖).map (fun x => Real.log x) := by
      rw [Multiset.map_map]; rfl
    have hQpos : 0 < ‖QQ f.roots z‖ := by
      rw [norm_QQ]
      apply Multiset.prod_pos
      intro x hx
      obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx
      exact norm_pos_iff.mpr (hne w)
    rw [hmap, ← Real.log_multiset_prod hpos, ← norm_QQ]
    exact Real.log_le_log hQpos (hQbound z hz.le)
  -- Borel-Caratheodory at (1 - ε) ζ
  have hnorm_t : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ) * ζ‖ = t := by
    intro t ht
    rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  have hz2 : ((1 - ε : ℝ) : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hnorm_t _ (by linarith)]; linarith
  have hmaps : Set.MapsTo (FF f.roots) (ball 0 1) {z | z.re ≤ Real.log n} :=
    fun z hz => hD z (mem_ball_zero_iff.mp hz)
  have hBC := Complex.borelCaratheodory_zero hlogpos (FF_diff f.roots) hmaps one_pos hz2
    (FF_zero f.roots)
  rw [hnorm_t _ (by linarith)] at hBC
  have hre2 : -(FF f.roots (((1 - ε : ℝ) : ℂ) * ζ)).re ≤ ‖FF f.roots (((1 - ε : ℝ) : ℂ) * ζ)‖ := by
    have h1 := Complex.abs_re_le_norm (FF f.roots (((1 - ε : ℝ) : ℂ) * ζ))
    have h2 := neg_abs_le (FF f.roots (((1 - ε : ℝ) : ℂ) * ζ)).re
    linarith
  have hre1 : (FF f.roots (((1 - 2 * ε : ℝ) : ℂ) * ζ)).re ≤ Real.log n := by
    apply hD
    rw [hnorm_t _ (by linarith)]; linarith
  -- the counting inequality
  have hsum := count_sum f.roots
    (fun w => Real.log ‖1 - aa w * (((1 - 2 * ε : ℝ) : ℂ) * ζ)‖ -
      Real.log ‖1 - aa w * (((1 - ε : ℝ) : ℂ) * ζ)‖)
    (fun w => ‖ζ - w‖ < r) ε (1 / 3) hεpos.le ?_ ?_
  rotate_left
  · intro w _ hw
    have hu : ‖aa w * ζ‖ ≤ 1 := by rw [norm_mul, hζ, mul_one]; exact norm_aa_le w
    have hur : ‖1 - aa w * ζ‖ < r := lt_of_le_of_lt (norm_one_sub_aa_mul_le w ζ hζ) hw
    have := g_near (aa w * ζ) hu ε r hεpos hε2 (by linarith) hur
    have e1 : aa w * (((1 - 2 * ε : ℝ) : ℂ) * ζ) = ((1 - 2 * ε : ℝ) : ℂ) * (aa w * ζ) := by ring
    have e2 : aa w * (((1 - ε : ℝ) : ℂ) * ζ) = ((1 - ε : ℝ) : ℂ) * (aa w * ζ) := by ring
    rw [e1, e2]; exact this
  · intro w _
    have hu : ‖aa w * ζ‖ ≤ 1 := by rw [norm_mul, hζ, mul_one]; exact norm_aa_le w
    have := g_lower (aa w * ζ) hu (1 - 2 * ε) (1 - ε) (by linarith) (by linarith) (by linarith)
    have e1 : aa w * (((1 - 2 * ε : ℝ) : ℂ) * ζ) = ((1 - 2 * ε : ℝ) : ℂ) * (aa w * ζ) := by ring
    have e2 : aa w * (((1 - ε : ℝ) : ℂ) * ζ) = ((1 - ε : ℝ) : ℂ) * (aa w * ζ) := by ring
    rw [e1, e2]
    have e3 : -((1 - ε) - (1 - 2 * ε)) = -ε := by ring
    linarith
  rw [Multiset.sum_map_sub, ← FF_re, ← FF_re] at hsum
  -- final arithmetic
  set N := ((f.roots.filter (fun w => ‖ζ - w‖ < r)).card : ℝ) with hNdef
  set d := (f.roots.card : ℝ) with hddef
  set M := Real.log n with hMdef
  obtain ⟨X, hX⟩ : ∃ X, X = M / ε := ⟨_, rfl⟩
  have hXS : X ≤ S / 5 := by
    rw [hX, div_le_div_iff₀ hεpos (by norm_num)]
    have h1 : S * (S / n) ≤ S * m := mul_le_mul_of_nonneg_left hm_S hSpos.le
    have h2 : S * (S / n) = M := by
      rw [← mul_div_assoc, ← sq, hS2]; field_simp
    nlinarith
  have hBC' : 2 * M * (1 - ε) / (1 - (1 - ε)) = 2 * X - 2 * M := by
    have hε0 : ε ≠ 0 := hεpos.ne'
    rw [hX, sub_sub_cancel]; field_simp
  rw [hBC'] at hBC
  have hdε : ε * d ≤ ε * n := mul_le_mul_of_nonneg_left hcard.le hεpos.le
  nlinarith

end OMA_mo315925H1

theorem OMA.solution : OMA.R_mo_315925_R1.H1 := by
  exact OMA_mo315925H1.main_bound
