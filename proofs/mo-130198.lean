import OMAStatements.S_mo_130198

/-!
# Proof of MO 130198: Compact embedding in duals of weighted Sobolev spaces

We prove the exact necessary and sufficient conditions on k, q (for given p, d)
for the compactness of the canonical embedding
  L^p(R^d, omega dx) -> (W^{k,q}(R^d, omega dx))'
with omega(x) = sqrt(1 + ||x||), under both the weighted pairing and the distribution pairing.
-/

namespace MO130198Proof

open MeasureTheory ENNReal Filter Topology Metric Set
open scoped ContDiff NNReal Convolution Pointwise BoundedContinuousFunction
open OMA.S_mo_130198

/-! ## Section 1: Exponent Algebra, Weight, and Weighted Measure -/

lemma holderConj_ge_one (p : ℝ≥0∞) [Fact (1 ≤ p)] : 1 ≤ holderConj p := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  rw [holderConj]
  by_cases htop : p = ⊤
  · subst htop; simp
  · have hge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp1
    have hinv_le : p⁻¹.toReal ≤ 1 := by
      rw [ENNReal.toReal_inv]; exact inv_le_one_of_one_le₀ hge1
    have hsub_le : 1 - p⁻¹.toReal ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := p⁻¹)]
    rw [ENNReal.one_le_inv]
    exact ENNReal.ofReal_le_one.mpr hsub_le

lemma fact_holderConj_ge_one (p : ℝ≥0∞) [Fact (1 ≤ p)] : Fact (1 ≤ holderConj p) :=
  ⟨holderConj_ge_one p⟩

lemma holderConjugate_holderConj (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ENNReal.HolderConjugate p (holderConj p) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  refine ⟨?_⟩
  by_cases hp_top : p = ⊤
  · subst hp_top; simp [holderConj]
  · have hp_ge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
    have hinv_le1 : p⁻¹.toReal ≤ 1 := by
      rw [ENNReal.toReal_inv]; exact inv_le_one_of_one_le₀ hp_ge1
    have hinv_nonneg : 0 ≤ p⁻¹.toReal := ENNReal.toReal_nonneg
    have h1 : ENNReal.ofReal (p⁻¹.toReal) = p⁻¹ :=
      ENNReal.ofReal_toReal (by simp [ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp1).ne'])
    simp only [holderConj, inv_inv]
    rw [← h1, ENNReal.toReal_ofReal hinv_nonneg,
      ← ENNReal.ofReal_add hinv_nonneg (sub_nonneg.mpr hinv_le1), add_sub_cancel,
      ENNReal.ofReal_one, inv_one]

lemma inv_toReal_holderConj (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (holderConj p)⁻¹.toReal = 1 - p⁻¹.toReal := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  simp only [holderConj, inv_inv]
  by_cases htop : p = ⊤
  · subst htop; simp
  · have hge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp1
    have hinv_le : p⁻¹.toReal ≤ 1 := by
      rw [ENNReal.toReal_inv]; exact inv_le_one_of_one_le₀ hge1
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr hinv_le)

lemma holderConj_one : holderConj 1 = ⊤ := by simp [holderConj]

lemma holderConj_top : holderConj ⊤ = 1 := by simp [holderConj]

lemma holderConj_eq_top_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] : holderConj p = ⊤ ↔ p = 1 := by
  have hhc := holderConjugate_holderConj p
  constructor
  · intro h
    rw [h] at hhc
    have := hhc.inv_add_inv_eq_one
    simpa using this
  · intro h; subst h; exact holderConj_one

lemma holderConj_eq_one_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] : holderConj p = 1 ↔ p = ⊤ := by
  have hhc := holderConjugate_holderConj p
  constructor
  · intro h
    rw [h] at hhc
    have h1 := hhc.inv_add_inv_eq_one
    simp only [inv_one] at h1
    have h0 : p⁻¹ = 0 := by
      have h2 : 1 + p⁻¹ = 1 + 0 := by simpa [add_comm] using h1
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp h2
    exact ENNReal.inv_eq_zero.mp h0
  · intro h; subst h; exact holderConj_top

lemma inv_toReal_le_one {s : ℝ≥0∞} (hs : 1 ≤ s) : s⁻¹.toReal ≤ 1 := by
  by_cases htop : s = ⊤
  · subst htop; simp
  · rw [ENNReal.toReal_inv]
    exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono htop hs)

lemma inv_toReal_pos_of_ge_one {s : ℝ≥0∞} (hs1 : 1 ≤ s) (hs_top : s ≠ ⊤) : 0 < s⁻¹.toReal := by
  rw [ENNReal.toReal_inv]
  exact inv_pos.mpr (ENNReal.toReal_pos (zero_lt_one.trans_le hs1).ne' hs_top)

lemma lt_iff_inv_toReal_lt {a b : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a < b ↔ b⁻¹.toReal < a⁻¹.toReal := by
  have ha0 : a ≠ 0 := (zero_lt_one.trans_le ha).ne'
  have hb0 : b ≠ 0 := (zero_lt_one.trans_le hb).ne'
  have hai : a⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr ha0
  have hbi : b⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hb0
  rw [ENNReal.toReal_lt_toReal hbi hai, ENNReal.inv_lt_inv]

lemma le_iff_inv_toReal_le {a b : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a ≤ b ↔ b⁻¹.toReal ≤ a⁻¹.toReal := by
  have ha0 : a ≠ 0 := (zero_lt_one.trans_le ha).ne'
  have hb0 : b ≠ 0 := (zero_lt_one.trans_le hb).ne'
  have hai : a⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr ha0
  have hbi : b⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hb0
  rw [ENNReal.toReal_le_toReal hbi hai, ENNReal.inv_le_inv]

lemma one_le_weight (d : ℕ) (x : Space d) : 1 ≤ weight d x :=
  Real.one_le_sqrt.mpr (by linarith [norm_nonneg x])

lemma weight_pos (d : ℕ) (x : Space d) : 0 < weight d x :=
  lt_of_lt_of_le zero_lt_one (one_le_weight d x)

lemma weight_continuous (d : ℕ) : Continuous (weight d) :=
  Real.continuous_sqrt.comp (continuous_const.add continuous_norm)

lemma weight_measurable (d : ℕ) : Measurable (weight d) :=
  (weight_continuous d).measurable

lemma weight_le_of_dist_le {d : ℕ} {x y : Space d} {D : ℝ} (hD : 0 ≤ D) (hxy : ‖x - y‖ ≤ D) :
    weight d x ≤ Real.sqrt (1 + D) * weight d y := by
  rw [weight, weight, ← Real.sqrt_mul (by linarith)]
  apply Real.sqrt_le_sqrt
  have htri : ‖x‖ ≤ ‖y‖ + D := by
    have := norm_add_le y (x - y)
    have hEq : y + (x - y) = x := by abel
    rw [hEq] at this
    linarith
  nlinarith [norm_nonneg y]

lemma volume_le_weightedMeasure (d : ℕ) : (volume : Measure (Space d)) ≤ weightedMeasure d := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [weightedMeasure, withDensity_apply _ hs]
  calc volume s = ∫⁻ _ in s, 1 ∂volume := by simp
    _ ≤ ∫⁻ x in s, ENNReal.ofReal (weight d x) ∂volume := by
        refine setLIntegral_mono_ae' hs (Eventually.of_forall fun x _ => ?_)
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_weight d x)

lemma volume_ac_weightedMeasure (d : ℕ) :
    (volume : Measure (Space d)) ≪ weightedMeasure d :=
  (volume_le_weightedMeasure d).absolutelyContinuous

lemma weightedMeasure_ac_volume (d : ℕ) :
    weightedMeasure d ≪ (volume : Measure (Space d)) :=
  withDensity_absolutelyContinuous _ _

lemma ae_weightedMeasure_iff_ae_volume {d : ℕ} {p : Space d → Prop} :
    (∀ᵐ x ∂weightedMeasure d, p x) ↔ (∀ᵐ x ∂volume, p x) :=
  ⟨fun h => (volume_ac_weightedMeasure d).ae_le h,
   fun h => (weightedMeasure_ac_volume d).ae_le h⟩

lemma weightedMeasure_ball_lt_top (d : ℕ) (x₀ : Space d) (R : ℝ) :
    weightedMeasure d (ball x₀ R) < ⊤ := by
  rw [weightedMeasure, withDensity_apply _ measurableSet_ball]
  have hbd : ∀ x ∈ ball x₀ R, ENNReal.ofReal (weight d x) ≤
      ENNReal.ofReal (Real.sqrt (1 + ‖x₀‖ + max R 0)) := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    apply Real.sqrt_le_sqrt
    have hx1 : ‖x - x₀‖ < R := by simpa [dist_eq_norm] using hx
    have hx2 : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
      have := norm_add_le x₀ (x - x₀)
      have hEq : x₀ + (x - x₀) = x := by abel
      rw [hEq] at this
      exact this
    linarith [le_max_left R 0]
  calc ∫⁻ x in ball x₀ R, ENNReal.ofReal (weight d x) ∂volume
      ≤ ∫⁻ _ in ball x₀ R, ENNReal.ofReal (Real.sqrt (1 + ‖x₀‖ + max R 0)) ∂volume :=
        setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall hbd)
    _ = ENNReal.ofReal (Real.sqrt (1 + ‖x₀‖ + max R 0)) * volume (ball x₀ R) := by simp
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

instance sigmaFinite_weightedMeasure (d : ℕ) : SigmaFinite (weightedMeasure d) := by
  refine ⟨⟨⟨fun n => ball (0 : Space d) (n + 1), fun _ => mem_univ _,
    fun n => weightedMeasure_ball_lt_top d 0 (n + 1), ?_⟩⟩⟩
  ext x
  simp only [mem_iUnion, mem_ball, dist_zero_right, mem_univ, iff_true]
  exact ⟨Nat.floor ‖x‖, by linarith [Nat.lt_floor_add_one ‖x‖]⟩

lemma integrable_weightedMeasure_iff {d : ℕ} {g : Space d → ℝ} :
    Integrable g (weightedMeasure d) ↔ Integrable (fun x => weight d x * g x) volume := by
  rw [weightedMeasure, integrable_withDensity_iff
    ((weight_measurable d).ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (weight_pos d _).le, mul_comm (g _)]

lemma integral_weightedMeasure_eq {d : ℕ} (g : Space d → ℝ) :
    ∫ x, g x ∂weightedMeasure d = ∫ x, weight d x * g x := by
  rw [weightedMeasure, integral_withDensity_eq_integral_toReal_smul
    ((weight_measurable d).ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (weight_pos d _).le, smul_eq_mul]

lemma eLpNorm_weightedMeasure_le_of_bound {d : ℕ} {g : Space d → ℝ} {s : Set (Space d)}
    (hs : MeasurableSet s) {M : ℝ} (hM : 0 < M) (hbd : ∀ x ∈ s, weight d x ≤ M)
    (p : ℝ≥0∞) :
    eLpNorm g p ((weightedMeasure d).restrict s) ≤
      (ENNReal.ofReal M) ^ p⁻¹.toReal * eLpNorm g p (volume.restrict s) := by
  have hle : (weightedMeasure d).restrict s ≤ ENNReal.ofReal M • (volume.restrict s) := by
    refine Measure.le_iff.mpr fun t ht => ?_
    rw [Measure.smul_apply, Measure.restrict_apply ht, Measure.restrict_apply ht,
      weightedMeasure, withDensity_apply _ (ht.inter hs)]
    calc ∫⁻ x in t ∩ s, ENNReal.ofReal (weight d x) ∂volume
        ≤ ∫⁻ _ in t ∩ s, ENNReal.ofReal M ∂volume :=
          setLIntegral_mono_ae' (ht.inter hs) (Eventually.of_forall fun x hx =>
            ENNReal.ofReal_le_ofReal (hbd x hx.2))
      _ = ENNReal.ofReal M * volume (t ∩ s) := by simp
      _ = ENNReal.ofReal M • volume (t ∩ s) := rfl
  calc eLpNorm g p ((weightedMeasure d).restrict s)
      ≤ eLpNorm g p (ENNReal.ofReal M • (volume.restrict s)) := eLpNorm_mono_measure _ hle
    _ = (ENNReal.ofReal M) ^ p⁻¹.toReal * eLpNorm g p (volume.restrict s) := by
        by_cases hp0 : p = 0
        · subst hp0; simp
        by_cases hptop : p = ⊤
        · subst hptop
          have hMne : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.mpr hM).ne'
          rw [eLpNorm_exponent_top, eLpNorm_exponent_top, eLpNormEssSup_ennreal_smul_measure hMne,
            inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero, one_mul]
        · rw [eLpNorm_smul_measure_of_ne_top hptop, ENNReal.toReal_inv]
          simp [one_div]

lemma eLpNorm_volume_le_weightedMeasure_of_lower {d : ℕ} {g : Space d → ℝ} {s : Set (Space d)}
    (hs : MeasurableSet s) {m : ℝ} (hm : 0 < m) (hbd : ∀ x ∈ s, m ≤ weight d x)
    (p : ℝ≥0∞) :
    (ENNReal.ofReal m) ^ p⁻¹.toReal * eLpNorm g p (volume.restrict s) ≤
      eLpNorm g p ((weightedMeasure d).restrict s) := by
  have hle : ENNReal.ofReal m • (volume.restrict s) ≤ (weightedMeasure d).restrict s := by
    refine Measure.le_iff.mpr fun t ht => ?_
    rw [Measure.smul_apply, Measure.restrict_apply ht, Measure.restrict_apply ht,
      weightedMeasure, withDensity_apply _ (ht.inter hs)]
    calc ENNReal.ofReal m • volume (t ∩ s)
        = ∫⁻ _ in t ∩ s, ENNReal.ofReal m ∂volume := by simp
      _ ≤ ∫⁻ x in t ∩ s, ENNReal.ofReal (weight d x) ∂volume :=
          setLIntegral_mono_ae' (ht.inter hs) (Eventually.of_forall fun x hx =>
            ENNReal.ofReal_le_ofReal (hbd x hx.2))
  calc (ENNReal.ofReal m) ^ p⁻¹.toReal * eLpNorm g p (volume.restrict s)
      = eLpNorm g p (ENNReal.ofReal m • (volume.restrict s)) := by
        by_cases hp0 : p = 0
        · subst hp0; simp
        by_cases hptop : p = ⊤
        · subst hptop
          have hmne : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
          rw [eLpNorm_exponent_top, eLpNorm_exponent_top, eLpNormEssSup_ennreal_smul_measure hmne,
            inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero, one_mul]
        · rw [eLpNorm_smul_measure_of_ne_top hptop, ENNReal.toReal_inv]
          simp [one_div]
    _ ≤ eLpNorm g p ((weightedMeasure d).restrict s) := eLpNorm_mono_measure _ hle

/-! ## Section 2: du Bois-Reymond Lemma, Smooth Sobolev Elements, and Injectivity -/

lemma partialDeriv_contDiff_hasCompactSupport {d : ℕ} :
    ∀ (m : ℕ) (α : Fin m → Fin d) {φ : Space d → ℝ},
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ContDiff ℝ ∞ (partialDeriv d m α φ) ∧ HasCompactSupport (partialDeriv d m α φ)
  | 0, _, _, h1, h2 => ⟨h1, h2⟩
  | m + 1, α, φ, h1, h2 => by
      obtain ⟨h1', h2'⟩ := partialDeriv_contDiff_hasCompactSupport m (fun j => α j.succ) h1 h2
      refine ⟨(h1'.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, ?_⟩
      refine (h2'.fderiv ℝ).mono fun x hx => ?_
      contrapose! hx
      simp only [Function.mem_support, ne_eq, not_not] at hx ⊢
      simp [partialDeriv, hx]

lemma partialDeriv_contDiff {d : ℕ} :
    ∀ (m : ℕ) (α : Fin m → Fin d) {φ : Space d → ℝ},
      ContDiff ℝ ∞ φ → ContDiff ℝ ∞ (partialDeriv d m α φ)
  | 0, _, _, h => h
  | m + 1, α, _, h =>
      ((partialDeriv_contDiff m (fun j => α j.succ) h).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiff_const

lemma fderiv_comm_of_contDiff {d : ℕ} {u : Space d → ℝ} (hu : ContDiff ℝ ∞ u)
    (v w : Space d) (x : Space d) :
    fderiv ℝ (fun y => fderiv ℝ u y w) x v = fderiv ℝ (fun y => fderiv ℝ u y v) x w := by
  have hd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hsym := second_derivative_symmetric
    (fun y => (hu.differentiable (by simp)).differentiableAt (x := y) |>.hasFDerivAt) hd v w
  have h1 : HasFDerivAt (fun y => fderiv ℝ u y w) ((fderiv ℝ (fderiv ℝ u) x).flip w) x :=
    hd.clm_apply (hasFDerivAt_const w x) |>.congr_fderiv (by ext z; simp)
  have h2 : HasFDerivAt (fun y => fderiv ℝ u y v) ((fderiv ℝ (fderiv ℝ u) x).flip v) x :=
    hd.clm_apply (hasFDerivAt_const v x) |>.congr_fderiv (by ext z; simp)
  rw [h1.fderiv, h2.fderiv]
  exact hsym

lemma partialDeriv_fderiv_comm {d : ℕ} :
    ∀ (m : ℕ) (α : Fin m → Fin d) {u : Space d → ℝ}, ContDiff ℝ ∞ u →
      ∀ (v : Space d) (x : Space d),
        partialDeriv d m α (fun y => fderiv ℝ u y v) x =
          fderiv ℝ (partialDeriv d m α u) x v
  | 0, _, _, _, _, _ => rfl
  | m + 1, α, u, hu, v, x => by
      have hdu : ContDiff ℝ ∞ (fun y => fderiv ℝ u y v) :=
        (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      have hih : partialDeriv d m (fun j => α j.succ) (fun y => fderiv ℝ u y v) =
          fun y => fderiv ℝ (partialDeriv d m (fun j => α j.succ) u) y v := by
        funext y
        exact partialDeriv_fderiv_comm m (fun j => α j.succ) hu v y
      simp only [partialDeriv]
      rw [hih]
      exact fderiv_comm_of_contDiff (partialDeriv_contDiff m (fun j => α j.succ) hu)
        (EuclideanSpace.single (α 0) 1) v x

lemma integral_fderiv_eq_zero_of_hasCompactSupport {d : ℕ} {h : Space d → ℝ}
    (hh : ContDiff ℝ ∞ h) (hcs : HasCompactSupport h) (v : Space d) :
    ∫ x, fderiv ℝ h x v = 0 := by
  have hdiff : ∀ x, HasDerivAt (fun t : ℝ => h (x + t • v)) (fderiv ℝ h x v) 0 := by
    intro x
    have h1 : HasFDerivAt h (fderiv ℝ h (x + (0 : ℝ) • v)) (x + (0 : ℝ) • v) :=
      (hh.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hcomp := h1.comp_hasDerivAt 0 h2
    simpa [Function.comp_def] using hcomp
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun x => (((n : ℝ) + 1) * (h (x + (((n : ℝ) + 1)⁻¹) • v) - h x))) volume := by
    intro n
    have hc : Continuous (fun x : Space d =>
        ((n : ℝ) + 1) * (h (x + (((n : ℝ) + 1)⁻¹) • v) - h x)) := by
      fun_prop
    exact hc.aestronglyMeasurable
  have hF_int_zero : ∀ n : ℕ,
      ∫ x, (((n : ℝ) + 1) * (h (x + (((n : ℝ) + 1)⁻¹) • v) - h x)) = 0 := by
    intro n
    rw [integral_const_mul]
    have hint1 : Integrable (fun x => h (x + (((n : ℝ) + 1)⁻¹) • v)) volume :=
      (hh.continuous.integrable_of_hasCompactSupport hcs).comp_add_right _
    have hint2 : Integrable h volume := hh.continuous.integrable_of_hasCompactSupport hcs
    rw [integral_sub hint1 hint2, integral_add_right_eq_self h _, sub_self, mul_zero]
  have hfderiv_cs : HasCompactSupport (fderiv ℝ h) := hcs.fderiv ℝ
  have hfderiv_cont : Continuous (fderiv ℝ h) := (hh.continuous_fderiv (by simp))
  obtain ⟨M₀, hM₀⟩ := hfderiv_cs.isCompact.exists_bound_of_continuousOn hfderiv_cont.continuousOn
  have hM : ∀ y, ‖fderiv ℝ h y‖ ≤ max M₀ 0 := fun y => by
    by_cases hy : y ∈ tsupport (fderiv ℝ h)
    · exact (hM₀ y hy).trans (le_max_left M₀ 0)
    · have h0 : fderiv ℝ h y = 0 := by
        by_contra hne; exact hy (subset_tsupport _ hne)
      simp [h0]
  set M : ℝ := max M₀ 0
  have hK_compact : IsCompact (tsupport h + closedBall (0 : Space d) ‖v‖) :=
    hcs.isCompact.add (isCompact_closedBall 0 ‖v‖)
  let bound : Space d → ℝ :=
    (tsupport h + closedBall (0 : Space d) ‖v‖).indicator (fun _ => max M 0 * ‖v‖)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := hK_compact.measure_lt_top.ne)).integrable_indicator
      hK_compact.measurableSet
  have hF_le : ∀ n : ℕ, ∀ᵐ x ∂volume,
      ‖((n : ℝ) + 1) * (h (x + (((n : ℝ) + 1)⁻¹) • v) - h x)‖ ≤ bound x := by
    intro n
    refine Eventually.of_forall fun x => ?_
    set t : ℝ := ((n : ℝ) + 1)⁻¹
    have ht_pos : 0 < t := by positivity
    have ht_le1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    by_cases hxK : x ∈ tsupport h + closedBall (0 : Space d) ‖v‖
    · simp only [bound, indicator_of_mem hxK]
      have hmvt : ‖h (x + t • v) - h x‖ ≤ max M 0 * ‖(x + t • v) - x‖ := by
        apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
        · intro y _; exact (hh.differentiable (by simp)).differentiableAt
        · intro y _; exact (hM y).trans (le_max_left M 0)
        · exact convex_univ
        · trivial
        · trivial
      have hsub : (x + t • v) - x = t • v := by abel
      rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le] at hmvt
      rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
      calc ((n : ℝ) + 1) * ‖h (x + t • v) - h x‖
          ≤ ((n : ℝ) + 1) * (max M 0 * (t * ‖v‖)) := by gcongr
        _ = ((n : ℝ) + 1) * t * (max M 0 * ‖v‖) := by ring
        _ = max M 0 * ‖v‖ := by simp [t, mul_inv_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)]
    · simp only [bound, indicator_of_notMem hxK]
      have hx0 : h x = 0 := by
        by_contra hne
        apply hxK
        exact ⟨x, subset_tsupport h hne, 0, mem_closedBall_self (norm_nonneg v), by simp⟩
      have hxt : h (x + t • v) = 0 := by
        by_contra hne
        apply hxK
        refine ⟨x + t • v, subset_tsupport h hne, -(t • v), ?_, by abel⟩
        rw [mem_closedBall_zero_iff, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
        exact mul_le_of_le_one_left (norm_nonneg v) ht_le1
      simp [hx0, hxt]
  have hF_lim : ∀ᵐ x ∂volume, Tendsto
      (fun n : ℕ => ((n : ℝ) + 1) * (h (x + (((n : ℝ) + 1)⁻¹) • v) - h x))
      atTop (𝓝 (fderiv ℝ h x v)) := by
    refine Eventually.of_forall fun x => ?_
    have hd := (hdiff x).tendsto_slope_zero_right
    have ht0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => mem_Ioi.mpr (by positivity)⟩
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [one_div] using h1
    have hcomp := hd.comp ht0
    refine hcomp.congr fun n => ?_
    simp [inv_inv]
  have htend := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_le hF_lim
  have htend0 : Tendsto
      (fun n : ℕ => ∫ x, (((n : ℝ) + 1) * (h (x + (((n : ℝ) + 1)⁻¹) • v) - h x)))
      atTop (𝓝 0) := by
    simp_rw [hF_int_zero]; exact tendsto_const_nhds
  exact (tendsto_nhds_unique htend0 htend).symm

lemma integral_mul_fderiv_eq_neg {d : ℕ} {f g : Space d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcsf : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hcsg : HasCompactSupport g) (v : Space d) :
    ∫ x, f x * fderiv ℝ g x v = - ∫ x, fderiv ℝ f x v * g x := by
  have hfg : ContDiff ℝ ∞ (fun x => f x * g x) := hf.mul hg
  have hcsfg : HasCompactSupport (fun x => f x * g x) := hcsf.mul_right
  have hzero := integral_fderiv_eq_zero_of_hasCompactSupport hfg hcsfg v
  have hprod : ∀ x, fderiv ℝ (fun y => f y * g y) x v =
      f x * fderiv ℝ g x v + fderiv ℝ f x v * g x := by
    intro x
    have hf' := (hf.differentiable (by simp)).differentiableAt (x := x)
    have hg' := (hg.differentiable (by simp)).differentiableAt (x := x)
    have hmul := (hf'.hasFDerivAt.mul hg'.hasFDerivAt).fderiv
    change fderiv ℝ (f * g) x v = _
    rw [hmul]
    simp [mul_comm]
  simp_rw [hprod] at hzero
  have hint1 : Integrable (fun x => f x * fderiv ℝ g x v) volume :=
    (hf.continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      hcsf.mul_right
  have hint2 : Integrable (fun x => fderiv ℝ f x v * g x) volume :=
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul hg.continuous).integrable_of_hasCompactSupport
      hcsg.mul_left
  rw [integral_add hint1 hint2] at hzero
  linarith

lemma integral_mul_partialDeriv_eq {d : ℕ} :
    ∀ (m : ℕ) (α : Fin m → Fin d) {u φ : Space d → ℝ},
      ContDiff ℝ ∞ u → HasCompactSupport u →
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, u x * partialDeriv d m α φ x = (-1 : ℝ) ^ m * ∫ x, partialDeriv d m α u x * φ x
  | 0, _, _, _, _, _, _, _ => by simp [partialDeriv]
  | m + 1, α, u, φ, hu, hcsu, hφ, hcsφ => by
      obtain ⟨hDφ_cd, hDφ_cs⟩ :=
        partialDeriv_contDiff_hasCompactSupport m (fun j => α j.succ) hφ hcsφ
      have h1 := integral_mul_fderiv_eq_neg hu hcsu hDφ_cd hDφ_cs (EuclideanSpace.single (α 0) 1)
      have hdu_cd : ContDiff ℝ ∞ (fun x => fderiv ℝ u x (EuclideanSpace.single (α 0) 1)) :=
        (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      have hdu_cs : HasCompactSupport (fun x => fderiv ℝ u x (EuclideanSpace.single (α 0) 1)) := by
        refine (hcsu.fderiv ℝ).mono fun x hx => ?_
        contrapose! hx
        simp only [Function.mem_support, ne_eq, not_not] at hx ⊢
        simp [hx]
      have ih := integral_mul_partialDeriv_eq m (fun j => α j.succ) hdu_cd hdu_cs hφ hcsφ
      have hcomm : ∀ x, partialDeriv d m (fun j => α j.succ)
          (fun y => fderiv ℝ u y (EuclideanSpace.single (α 0) 1)) x =
          partialDeriv d (m + 1) α u x := fun x =>
        partialDeriv_fderiv_comm m (fun j => α j.succ) hu (EuclideanSpace.single (α 0) 1) x
      simp_rw [hcomm] at ih
      calc ∫ x, u x * partialDeriv d (m + 1) α φ x
          = - ∫ x, fderiv ℝ u x (EuclideanSpace.single (α 0) 1) *
              partialDeriv d m (fun j => α j.succ) φ x := h1
        _ = - ((-1 : ℝ) ^ m * ∫ x, partialDeriv d (m + 1) α u x * φ x) := by rw [ih]
        _ = (-1 : ℝ) ^ (m + 1) * ∫ x, partialDeriv d (m + 1) α u x * φ x := by
            rw [pow_succ]; ring

lemma continuous_memLp_weightedMeasure {d : ℕ} {f : Space d → ℝ}
    (hf : Continuous f) (hcs : HasCompactSupport f) (q : ℝ≥0∞) :
    MemLp f q (weightedMeasure d) := by
  have : IsFiniteMeasureOnCompacts (weightedMeasure d) := by
    refine ⟨fun K hK => ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Space d)
    exact lt_of_le_of_lt (measure_mono hR) (weightedMeasure_ball_lt_top d 0 R)
  exact hf.memLp_of_hasCompactSupport hcs

noncomputable def ofSmooth (d k : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {φ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    WeightedSobolev d k q :=
  ⟨WithLp.toLp ⊤ fun i : JetIdx d k =>
    (continuous_memLp_weightedMeasure
      (partialDeriv_contDiff_hasCompactSupport i.1.1 i.2 hφ hcs).1.continuous
      (partialDeriv_contDiff_hasCompactSupport i.1.1 i.2 hφ hcs).2 q).toLp
      (partialDeriv d i.1.1 i.2 φ), by
    intro m α ψ hψ hcsψ
    have h0 : ((continuous_memLp_weightedMeasure
        (partialDeriv_contDiff_hasCompactSupport 0 Fin.elim0 hφ hcs).1.continuous
        (partialDeriv_contDiff_hasCompactSupport 0 Fin.elim0 hφ hcs).2 q).toLp
        (partialDeriv d 0 Fin.elim0 φ) : Space d → ℝ) =ᵐ[volume] φ :=
      (volume_ac_weightedMeasure d).ae_le (MemLp.coeFn_toLp _)
    have hm : ((continuous_memLp_weightedMeasure
        (partialDeriv_contDiff_hasCompactSupport m.1 α hφ hcs).1.continuous
        (partialDeriv_contDiff_hasCompactSupport m.1 α hφ hcs).2 q).toLp
        (partialDeriv d m.1 α φ) : Space d → ℝ) =ᵐ[volume] partialDeriv d m.1 α φ :=
      (volume_ac_weightedMeasure d).ae_le (MemLp.coeFn_toLp _)
    have hL : (fun x => ((continuous_memLp_weightedMeasure
        (partialDeriv_contDiff_hasCompactSupport 0 Fin.elim0 hφ hcs).1.continuous
        (partialDeriv_contDiff_hasCompactSupport 0 Fin.elim0 hφ hcs).2 q).toLp
        (partialDeriv d 0 Fin.elim0 φ) x) * partialDeriv d m.1 α ψ x) =ᵐ[volume]
        (fun x => φ x * partialDeriv d m.1 α ψ x) := by
      filter_upwards [h0] with x hx; rw [hx]
    have hR : (fun x => ((continuous_memLp_weightedMeasure
        (partialDeriv_contDiff_hasCompactSupport m.1 α hφ hcs).1.continuous
        (partialDeriv_contDiff_hasCompactSupport m.1 α hφ hcs).2 q).toLp
        (partialDeriv d m.1 α φ) x) * ψ x) =ᵐ[volume]
        (fun x => partialDeriv d m.1 α φ x * ψ x) := by
      filter_upwards [hm] with x hx; rw [hx]
    change ∫ x, ((continuous_memLp_weightedMeasure
        (partialDeriv_contDiff_hasCompactSupport 0 Fin.elim0 hφ hcs).1.continuous
        (partialDeriv_contDiff_hasCompactSupport 0 Fin.elim0 hφ hcs).2 q).toLp
        (partialDeriv d 0 Fin.elim0 φ) x) * partialDeriv d m.1 α ψ x =
      (-1 : ℝ) ^ m.1 * ∫ x, ((continuous_memLp_weightedMeasure
        (partialDeriv_contDiff_hasCompactSupport m.1 α hφ hcs).1.continuous
        (partialDeriv_contDiff_hasCompactSupport m.1 α hφ hcs).2 q).toLp
        (partialDeriv d m.1 α φ) x) * ψ x
    rw [integral_congr_ae hL, integral_congr_ae hR]
    exact integral_mul_partialDeriv_eq m.1 α hφ hcs hψ hcsψ⟩

lemma ofSmooth_sobolevVal_ae {d k : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {φ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    (sobolevVal (ofSmooth d k q hφ hcs) : Space d → ℝ) =ᵐ[weightedMeasure d] φ := by
  dsimp only [sobolevVal, sobolevDeriv, ofSmooth]
  exact MemLp.coeFn_toLp _

lemma ofSmooth_deriv_ae {d k : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {φ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (m : Fin (k + 1)) (α : Fin m.1 → Fin d) :
    (sobolevDeriv (ofSmooth d k q hφ hcs) m α : Space d → ℝ) =ᵐ[weightedMeasure d]
      partialDeriv d m.1 α φ := by
  dsimp only [sobolevDeriv, ofSmooth]
  exact MemLp.coeFn_toLp _

lemma ae_eq_zero_of_integral_mul_smooth_eq_zero {d : ℕ} {g : Space d → ℝ}
    (hg : LocallyIntegrable g volume)
    (hzero : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, g x * φ x = 0) :
    g =ᵐ[volume] 0 := by
  let bump : ℕ → ContDiffBump (0 : Space d) := fun n =>
    ⟨(1 : ℝ) / (2 * ((n : ℝ) + 1)), (1 : ℝ) / ((n : ℝ) + 1), by positivity, by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [one_div_lt_one_div (by positivity) hpos]
      linarith⟩
  have h_rOut : Tendsto (fun n : ℕ => (bump n).rOut) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h_ratio : ∀ᶠ n in atTop, (bump n).rOut ≤ 2 * (bump n).rIn :=
    Eventually.of_forall fun n => by
      simp only [bump]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp
      linarith
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure (Space d))) h_rOut h_ratio hg
  filter_upwards [hae] with x₀ hx₀
  have hconv0 : ∀ n, ((bump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x₀ = 0 := by
    intro n
    rw [convolution_eq_swap]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    let ψ : Space d → ℝ := fun y => (bump n).normed volume (x₀ - y)
    have hψ_cd : ContDiff ℝ ∞ ψ :=
      (bump n).contDiff_normed.comp (contDiff_const.sub contDiff_id)
    have hψ_cs : HasCompactSupport ψ := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall x₀ (bump n).rOut) fun y hy => ?_
      have hmem : x₀ - y ∈ Function.support ((bump n).normed volume) := hy
      rw [(bump n).support_normed_eq, mem_ball_zero_iff] at hmem
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact hmem.le
    have hEq : (fun y => (bump n).normed volume (x₀ - y) * g y) = (fun y => g y * ψ y) := by
      funext y; simp [ψ, mul_comm]
    rw [hEq]
    exact hzero ψ hψ_cd hψ_cs
  simp_rw [hconv0] at hx₀
  exact tendsto_nhds_unique hx₀ tendsto_const_nhds

lemma lp_locallyIntegrable_volume {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℝ p (weightedMeasure d)) : LocallyIntegrable (fun x => f x) volume := by
  have hf_vol : MemLp (fun x => f x) p volume :=
    (Lp.memLp f).mono_measure (volume_le_weightedMeasure d)
  exact hf_vol.locallyIntegrable Fact.out

lemma lp_mul_weight_locallyIntegrable_volume {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℝ p (weightedMeasure d)) :
    LocallyIntegrable (fun x => f x * weight d x) volume := by
  intro x
  refine ⟨ball x 1, ball_mem_nhds x zero_lt_one, ?_⟩
  have hf_on : IntegrableOn (fun y => f y) (ball x 1) volume :=
    (lp_locallyIntegrable_volume f).integrableOn_isCompact (isCompact_closedBall x 1) |>.mono_set
      ball_subset_closedBall
  have hcont : ContinuousOn (weight d) (closedBall x 1) := (weight_continuous d).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn hcont
  refine (hf_on.norm.const_mul (max M 0)).mono'
    (hf_on.aestronglyMeasurable.mul (weight_continuous d).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((hM y (ball_subset_closedBall hy)).trans (le_max_left M 0)) (norm_nonneg _)

lemma injective_of_weighted_pairing {d k : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {J : Lp ℝ p (weightedMeasure d) →L[ℝ] StrongDual ℝ (WeightedSobolev d k q)}
    (hJ : ∀ (f : Lp ℝ p (weightedMeasure d)) (u : WeightedSobolev d k q),
      J f u = ∫ x, f x * sobolevVal u x ∂(weightedMeasure d)) :
    Function.Injective J := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hzero : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, (f x * weight d x) * φ x = 0 := by
    intro φ hφ hcs
    let u := ofSmooth d k q hφ hcs
    have hu0 : J f u = 0 := by rw [hf]; rfl
    rw [hJ f u, integral_weightedMeasure_eq] at hu0
    have hae : (fun x => weight d x * (f x * sobolevVal u x)) =ᵐ[volume]
        (fun x => (f x * weight d x) * φ x) := by
      filter_upwards [(volume_ac_weightedMeasure d).ae_le
        (ofSmooth_sobolevVal_ae (k := k) (q := q) hφ hcs)] with x hx
      rw [hx]; ring
    rw [← integral_congr_ae hae]
    exact hu0
  have hfw := ae_eq_zero_of_integral_mul_smooth_eq_zero
    (lp_mul_weight_locallyIntegrable_volume (p := p) f) hzero
  have hf0 : (f : Space d → ℝ) =ᵐ[weightedMeasure d] 0 := by
    change ∀ᵐ x ∂weightedMeasure d, f x = (0 : Space d → ℝ) x
    rw [ae_weightedMeasure_iff_ae_volume]
    filter_upwards [hfw] with x hx
    simp only [Pi.zero_apply] at hx ⊢
    exact (mul_eq_zero.mp hx).resolve_right (weight_pos d x).ne'
  exact Lp.ext (hf0.trans (Lp.coeFn_zero ℝ p (weightedMeasure d)).symm)

lemma injective_of_dist_pairing {d k : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {J : Lp ℝ p (weightedMeasure d) →L[ℝ] StrongDual ℝ (WeightedSobolev d k q)}
    (hJ : ∀ (f : Lp ℝ p (weightedMeasure d)) (u : WeightedSobolev d k q),
      J f u = ∫ x, f x * sobolevVal u x) :
    Function.Injective J := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hzero : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, f x * φ x = 0 := by
    intro φ hφ hcs
    let u := ofSmooth d k q hφ hcs
    have hu0 : J f u = 0 := by rw [hf]; rfl
    rw [hJ f u] at hu0
    have hae : (fun x => f x * sobolevVal u x) =ᵐ[volume] (fun x => f x * φ x) := by
      filter_upwards [(volume_ac_weightedMeasure d).ae_le
        (ofSmooth_sobolevVal_ae (k := k) (q := q) hφ hcs)] with x hx
      rw [hx]
    rw [← integral_congr_ae hae]
    exact hu0
  have hf0 : (f : Space d → ℝ) =ᵐ[weightedMeasure d] 0 := by
    change ∀ᵐ x ∂weightedMeasure d, f x = (0 : Space d → ℝ) x
    exact ae_weightedMeasure_iff_ae_volume.mpr
      (ae_eq_zero_of_integral_mul_smooth_eq_zero (lp_locallyIntegrable_volume (p := p) f) hzero)
  exact Lp.ext (hf0.trans (Lp.coeFn_zero ℝ p (weightedMeasure d)).symm)

/-! ## Section 3: Schauder Theorem, L^p-L^r Duality Isometry, and Universal Reduction -/

noncomputable def dualMapCLM {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    StrongDual ℝ F →L[ℝ] StrongDual ℝ E :=
  LinearMap.mkContinuous
    { toFun := fun φ => φ.comp T
      map_add' := fun φ ψ => by ext x; simp
      map_smul' := fun c φ => by ext x; simp }
    ‖T‖ (fun φ => by
      simpa [mul_comm] using ContinuousLinearMap.opNorm_comp_le φ T)

@[simp]
lemma dualMapCLM_apply {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F)
    (φ : StrongDual ℝ F) (x : E) :
    dualMapCLM T φ x = φ (T x) := rfl

lemma isCompactOperator_dualMapCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F} (hT : IsCompactOperator T) :
    IsCompactOperator (dualMapCLM T) := by
  change IsCompactOperator (dualMapCLM T).toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall _ zero_lt_one]
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨TotallyBounded.closure ?_, isClosed_closure.isComplete⟩
  let K : Set F := closure (T '' closedBall (0 : E) 1)
  have hK : IsCompact K := hT.isCompact_closure_image_closedBall 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : F)
  have hM_nn : 0 ≤ max M 0 := le_max_right M 0
  let R : StrongDual ℝ F → (K →ᵇ ℝ) := fun φ =>
    BoundedContinuousFunction.mkOfCompact ⟨fun y => φ y.1, φ.continuous.comp continuous_subtype_val⟩
  let A : Set (K →ᵇ ℝ) := R '' closedBall (0 : StrongDual ℝ F) 1
  have hA_compact : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℝ) (max M 0))
      (isCompact_closedBall 0 (max M 0)) A ?_ ?_
    · rintro _ y ⟨φ, hφ, rfl⟩
      rw [mem_closedBall_zero_iff] at hφ ⊢
      have hy : ‖y.1‖ ≤ max M 0 := by
        have := hM y.2
        rw [mem_closedBall_zero_iff] at this
        exact this.trans (le_max_left M 0)
      calc ‖R φ y‖ = ‖φ y.1‖ := rfl
        _ ≤ ‖φ‖ * ‖y.1‖ := φ.le_opNorm y.1
        _ ≤ 1 * max M 0 := mul_le_mul hφ hy (norm_nonneg _) zero_le_one
        _ = max M 0 := one_mul _
    · intro y
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun y' hy' ⟨f, hf⟩ => ?_⟩
      rcases hf with ⟨φ, hφ, rfl⟩
      rw [mem_closedBall_zero_iff] at hφ
      have hdist : dist (R φ y) (R φ y') = ‖φ (y.1 - y'.1)‖ := by
        simp [R, dist_eq_norm, ← map_sub]
      change dist (R φ y) (R φ y') < ε
      rw [hdist]
      calc ‖φ (y.1 - y'.1)‖ ≤ ‖φ‖ * ‖y.1 - y'.1‖ := φ.le_opNorm _
        _ = ‖φ‖ * dist y y' := by rw [← dist_eq_norm]; rfl
        _ ≤ 1 * dist y y' := mul_le_mul_of_nonneg_right hφ dist_nonneg
        _ = dist y' y := by rw [one_mul, dist_comm]
        _ < ε := hy'
  have hA_tb : TotallyBounded A := hA_compact.totallyBounded.subset subset_closure
  have hdist_le : ∀ φ₁ φ₂ : StrongDual ℝ F,
      dist (dualMapCLM T φ₁) (dualMapCLM T φ₂) ≤ dist (R φ₁) (R φ₂) := by
    intro φ₁ φ₂
    rw [dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ dist_nonneg fun x => ?_
    by_cases hx : x = 0
    · subst hx; simp
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let x' : E := ‖x‖⁻¹ • x
      have hx' : x' ∈ closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le),
          inv_mul_cancel₀ hxn.ne']
      have hTx' : T x' ∈ K := subset_closure ⟨x', hx', rfl⟩
      have hbound : ‖(φ₁ - φ₂) (T x')‖ ≤ dist (R φ₁) (R φ₂) := by
        have h1 := BoundedContinuousFunction.dist_coe_le_dist (f := R φ₁) (g := R φ₂) ⟨T x', hTx'⟩
        simpa [R, dist_eq_norm, ← map_sub] using h1
      have hscale : (dualMapCLM T φ₁ - dualMapCLM T φ₂) x = ‖x‖ * (φ₁ - φ₂) (T x') := by
        simp only [FunLike.coe_sub, Pi.sub_apply, dualMapCLM_apply, x', map_smul,
          smul_eq_mul]
        field_simp [hxn.ne']
      rw [hscale, norm_mul, Real.norm_of_nonneg hxn.le, mul_comm]
      exact mul_le_mul_of_nonneg_right hbound hxn.le
  rw [Metric.totallyBounded_iff] at hA_tb ⊢
  intro ε hε
  obtain ⟨t, ht_fin, ht_cov⟩ := hA_tb (ε / 2) (half_pos hε)
  let s : Set (StrongDual ℝ F) :=
    {φ ∈ closedBall (0 : StrongDual ℝ F) 1 | ∃ g ∈ t, dist (R φ) g < ε / 2}
  have hpick : ∀ g ∈ t, (∃ φ ∈ closedBall (0 : StrongDual ℝ F) 1, dist (R φ) g < ε / 2) →
      ∃ φ ∈ closedBall (0 : StrongDual ℝ F) 1, dist (R φ) g < ε / 2 := fun _ _ h => h
  classical
  let pick : (K →ᵇ ℝ) → StrongDual ℝ E := fun g =>
    if h : ∃ φ ∈ closedBall (0 : StrongDual ℝ F) 1, dist (R φ) g < ε / 2
    then dualMapCLM T h.choose
    else 0
  refine ⟨pick '' t, ht_fin.image pick, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  have hRφ : R φ ∈ A := ⟨φ, hφ, rfl⟩
  obtain ⟨g, hgt, hgdist⟩ := mem_iUnion₂.mp (ht_cov hRφ)
  rw [mem_ball] at hgdist
  have hex : ∃ ψ ∈ closedBall (0 : StrongDual ℝ F) 1, dist (R ψ) g < ε / 2 :=
    ⟨φ, hφ, hgdist⟩
  refine mem_iUnion₂.mpr ⟨pick g, mem_image_of_mem pick hgt, ?_⟩
  rw [mem_ball]
  have hpick_eq : pick g = dualMapCLM T hex.choose := dif_pos hex
  rw [hpick_eq]
  calc dist (dualMapCLM T φ) (dualMapCLM T hex.choose)
      ≤ dist (R φ) (R hex.choose) := hdist_le φ hex.choose
    _ ≤ dist (R φ) g + dist g (R hex.choose) := dist_triangle _ _ _
    _ = dist (R φ) g + dist (R hex.choose) g := by rw [dist_comm g]
    _ < ε / 2 + ε / 2 := add_lt_add hgdist hex.choose_spec.2
    _ = ε := add_halves ε

lemma isCompactOperator_of_isometry_comp {X Z W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {E : Z →L[ℝ] W} (hE : ∀ z, ‖E z‖ = ‖z‖)
    {ι : X →L[ℝ] Z} (hcomp : IsCompactOperator (E.comp ι)) :
    IsCompactOperator ι := by
  have hcomp' : IsCompact (closure ((E.comp ι) '' closedBall (0 : X) 1)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall (E.comp ι).toLinearMap zero_lt_one).mp
      hcomp
  change IsCompactOperator ι.toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall _ zero_lt_one]
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨TotallyBounded.closure ?_, isClosed_closure.isComplete⟩
  have htb : TotallyBounded ((E.comp ι) '' closedBall (0 : X) 1) :=
    hcomp'.totallyBounded.subset subset_closure
  have hdist : ∀ z₁ z₂ : Z, dist (E z₁) (E z₂) = dist z₁ z₂ := by
    intro z₁ z₂; rw [dist_eq_norm, dist_eq_norm, ← map_sub, hE]
  rw [Metric.totallyBounded_iff] at htb ⊢
  intro ε hε
  obtain ⟨t, ht_fin, ht_cov⟩ := htb (ε / 2) (half_pos hε)
  classical
  let pick : W → Z := fun w =>
    if h : ∃ x ∈ closedBall (0 : X) 1, dist (E (ι x)) w < ε / 2
    then ι h.choose
    else 0
  refine ⟨pick '' t, ht_fin.image pick, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hEx : (E.comp ι) x ∈ (E.comp ι) '' closedBall (0 : X) 1 := ⟨x, hx, rfl⟩
  obtain ⟨w, hwt, hwdist⟩ := mem_iUnion₂.mp (ht_cov hEx)
  rw [mem_ball] at hwdist
  have hex : ∃ x' ∈ closedBall (0 : X) 1, dist (E (ι x')) w < ε / 2 := ⟨x, hx, hwdist⟩
  refine mem_iUnion₂.mpr ⟨pick w, mem_image_of_mem pick hwt, ?_⟩
  rw [mem_ball, show pick w = ι hex.choose from dif_pos hex, ← hdist]
  calc dist (E (ι x)) (E (ι hex.choose))
      ≤ dist (E (ι x)) w + dist w (E (ι hex.choose)) := dist_triangle _ _ _
    _ = dist (E (ι x)) w + dist (E (ι hex.choose)) w := by rw [dist_comm w]
    _ < ε / 2 + ε / 2 := add_lt_add hwdist hex.choose_spec.2
    _ = ε := add_halves ε

lemma memLp_of_pairing_bound {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : Space d → ℝ} (hg_meas : AEStronglyMeasurable g (weightedMeasure d))
    {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ f : Lp ℝ p (weightedMeasure d),
      Integrable (fun x => f x * g x) (weightedMeasure d) ∧
      |∫ x, f x * g x ∂weightedMeasure d| ≤ C * ‖f‖) :
    MemLp g (holderConj p) (weightedMeasure d) ∧
    eLpNorm g (holderConj p) (weightedMeasure d) ≤ ENNReal.ofReal C := by
  set ν := weightedMeasure d
  set r := holderConj p
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hr1 : (1 : ℝ≥0∞) ≤ r := holderConj_ge_one p
  have hhc : ENNReal.HolderConjugate p r := holderConjugate_holderConj p
  by_cases hp_top : p = ⊤
  · subst hp_top
    have hr_one : r = 1 := holderConj_top
    rw [hr_one]
    let g' := hg_meas.mk g
    have hg'_meas : StronglyMeasurable g' := hg_meas.stronglyMeasurable_mk
    have hg'_ae : g =ᵐ[ν] g' := hg_meas.ae_eq_mk
    let sgn : Space d → ℝ := fun x => if 0 ≤ g' x then 1 else -1
    have hsgn_meas : AEStronglyMeasurable sgn ν :=
      (measurable_const.ite (measurableSet_le measurable_const hg'_meas.measurable)
        measurable_const).aestronglyMeasurable
    have hsgn_le1 : ∀ x, ‖sgn x‖ ≤ 1 := fun x => by
      by_cases h : 0 ≤ g' x <;> simp [sgn, h]
    have hsgn_mem : MemLp sgn ⊤ ν := memLp_top_of_bound hsgn_meas 1 (Eventually.of_forall hsgn_le1)
    let f : Lp ℝ ⊤ ν := hsgn_mem.toLp sgn
    have hf_norm : ‖f‖ ≤ 1 := by
      rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _), eLpNorm_exponent_top]
      have h1 : eLpNormEssSup sgn ν ≤ 1 := by
        simpa using eLpNormEssSup_le_of_ae_bound (μ := ν) (Eventually.of_forall hsgn_le1)
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
    obtain ⟨hint, hbound⟩ := hbd f
    have hae_mul : (fun x => f x * g x) =ᵐ[ν] (fun x => ‖g x‖) := by
      filter_upwards [MemLp.coeFn_toLp hsgn_mem, hg'_ae] with x hfx hgx
      rw [hfx, hgx]
      by_cases h : 0 ≤ g' x
      · simp [sgn, h, Real.norm_of_nonneg h]
      · push Not at h
        simp [sgn, not_le.mpr h, Real.norm_of_nonpos h.le]
    have hint_norm : Integrable (fun x => ‖g x‖) ν := hint.congr hae_mul
    have hint_g : Integrable g ν := integrable_norm_iff hg_meas |>.mp hint_norm
    refine ⟨memLp_one_iff_integrable.mpr hint_g, ?_⟩
    rw [eLpNorm_one_eq_lintegral_enorm]
    have hEq : ∫⁻ x, ‖g x‖ₑ ∂ν = ENNReal.ofReal (∫ x, ‖g x‖ ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_norm (Eventually.of_forall fun _ => norm_nonneg _)]
      congr 1; funext x; exact (ofReal_norm (g x)).symm
    rw [hEq]
    apply ENNReal.ofReal_le_ofReal
    have hnn : 0 ≤ ∫ x, ‖g x‖ ∂ν := integral_nonneg fun _ => norm_nonneg _
    rw [← integral_congr_ae hae_mul] at hnn ⊢
    calc ∫ x, f x * g x ∂ν ≤ |∫ x, f x * g x ∂ν| := le_abs_self _
      _ ≤ C * ‖f‖ := hbound
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hf_norm hC
      _ = C := mul_one C
  by_cases hp_one : p = 1
  · subst hp_one
    have hr_top : r = ⊤ := holderConj_one
    rw [hr_top]
    have hess : eLpNorm g ⊤ ν ≤ ENNReal.ofReal C := by
      rw [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm]
      by_contra hnot
      push Not at hnot
      have hlt : ∃ M : ℝ, C < M ∧ ENNReal.ofReal M < essSup (fun x => ‖g x‖ₑ) ν := by
        by_cases htop_ess : essSup (fun x => ‖g x‖ₑ) ν = ⊤
        · exact ⟨C + 1, by linarith, by rw [htop_ess]; exact ENNReal.ofReal_lt_top⟩
        · have hC_lt : C < (essSup (fun x => ‖g x‖ₑ) ν).toReal := by
            have := ENNReal.toReal_strict_mono htop_ess hnot
            rwa [ENNReal.toReal_ofReal hC] at this
          refine ⟨(C + (essSup (fun x => ‖g x‖ₑ) ν).toReal) / 2, by linarith, ?_⟩
          have hpos_ess : 0 < (essSup (fun x => ‖g x‖ₑ) ν).toReal := by linarith
          calc ENNReal.ofReal ((C + (essSup (fun x => ‖g x‖ₑ) ν).toReal) / 2)
              < ENNReal.ofReal (essSup (fun x => ‖g x‖ₑ) ν).toReal :=
                (ENNReal.ofReal_lt_ofReal_iff hpos_ess).mpr (by linarith)
            _ = essSup (fun x => ‖g x‖ₑ) ν := ENNReal.ofReal_toReal htop_ess
      obtain ⟨M, hCM, hMlt⟩ := hlt
      have hM_pos : 0 < M := lt_of_le_of_lt hC hCM
      let g' := hg_meas.mk g
      have hg'_meas : StronglyMeasurable g' := hg_meas.stronglyMeasurable_mk
      have hg'_ae : g =ᵐ[ν] g' := hg_meas.ae_eq_mk
      have hess_eq : essSup (fun x => ‖g x‖ₑ) ν = essSup (fun x => ‖g' x‖ₑ) ν :=
        essSup_congr_ae (hg'_ae.mono fun x hx => by dsimp only; rw [hx])
      rw [hess_eq] at hMlt
      have hpos_set : 0 < ν {x | ENNReal.ofReal M < ‖g' x‖ₑ} := by
        by_contra h0
        push Not at h0
        have hle_ae : ∀ᵐ x ∂ν, ‖g' x‖ₑ ≤ ENNReal.ofReal M := by
          rw [ae_iff]
          simpa [not_le] using le_antisymm h0 bot_le
        exact not_le_of_gt hMlt (essSup_le_of_ae_le _ hle_ae)
      have hcov : {x | ENNReal.ofReal M < ‖g' x‖ₑ} =
          ⋃ n : ℕ, ({x | ENNReal.ofReal M < ‖g' x‖ₑ} ∩ ball (0 : Space d) (n + 1)) := by
        ext x
        simp only [mem_iUnion, mem_inter_iff, mem_ball, dist_zero_right]
        exact ⟨fun hx => ⟨Nat.floor ‖x‖, hx, by linarith [Nat.lt_floor_add_one ‖x‖]⟩,
          fun ⟨_, hx, _⟩ => hx⟩
      have hex_n : ∃ n : ℕ, 0 < ν ({x | ENNReal.ofReal M < ‖g' x‖ₑ} ∩ ball (0 : Space d) (n + 1)) := by
        by_contra hall
        push Not at hall
        have h0 : ν {x | ENNReal.ofReal M < ‖g' x‖ₑ} = 0 := by
          rw [hcov, measure_iUnion_null_iff]
          intro n; exact le_antisymm (hall n) bot_le
        exact hpos_set.ne' h0
      obtain ⟨n, hn_pos⟩ := hex_n
      let B : Set (Space d) := {x | ENNReal.ofReal M < ‖g' x‖ₑ} ∩ ball (0 : Space d) (n + 1)
      have hB_meas : MeasurableSet B :=
        (measurableSet_lt measurable_const hg'_meas.measurable.enorm).inter measurableSet_ball
      have hB_lt : ν B < ⊤ :=
        lt_of_le_of_lt (measure_mono inter_subset_right) (weightedMeasure_ball_lt_top d 0 (n + 1))
      have hB_toReal_pos : 0 < (ν B).toReal := ENNReal.toReal_pos hn_pos.ne' hB_lt.ne
      let f₀ : Space d → ℝ :=
        B.indicator (fun x => (ν B).toReal⁻¹ * (if 0 ≤ g' x then 1 else -1))
      have hf₀_meas : AEStronglyMeasurable f₀ ν :=
        ((measurable_const.mul (measurable_const.ite
          (measurableSet_le measurable_const hg'_meas.measurable)
          measurable_const)).indicator hB_meas).aestronglyMeasurable
      have hf₀_norm_pt : ∀ x, ‖f₀ x‖ = B.indicator (fun _ => (ν B).toReal⁻¹) x := by
        intro x
        by_cases hx : x ∈ B
        · simp only [f₀, indicator_of_mem hx, norm_mul,
            Real.norm_of_nonneg (inv_nonneg.mpr hB_toReal_pos.le)]
          by_cases hgx : 0 ≤ g' x <;> simp [hgx]
        · simp [f₀, indicator_of_notMem hx]
      have hf₀_int : Integrable f₀ ν := by
        refine (integrable_norm_iff hf₀_meas).mp ?_
        simp_rw [hf₀_norm_pt]
        exact (integrableOn_const (hs := hB_lt.ne)).integrable_indicator hB_meas
      have hf₀_mem : MemLp f₀ 1 ν := memLp_one_iff_integrable.mpr hf₀_int
      let f : Lp ℝ 1 ν := hf₀_mem.toLp f₀
      have hf_norm : ‖f‖ = 1 := by
        rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _), eLpNorm_one_eq_lintegral_enorm]
        have h1 : ∫⁻ x, ‖f₀ x‖ₑ ∂ν = ∫⁻ x, B.indicator (fun _ => ENNReal.ofReal (ν B).toReal⁻¹) x ∂ν := by
          congr 1; funext x
          rw [← ofReal_norm, hf₀_norm_pt]
          by_cases hx : x ∈ B <;> simp [hx]
        rw [h1, lintegral_indicator hB_meas, setLIntegral_const,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hB_toReal_pos.le),
          inv_mul_cancel₀ hB_toReal_pos.ne']
      obtain ⟨hint, hbound⟩ := hbd f
      have hae_mul : (fun x => f x * g x) =ᵐ[ν] (fun x => B.indicator (fun y => (ν B).toReal⁻¹ * |g' y|) x) := by
        filter_upwards [MemLp.coeFn_toLp hf₀_mem, hg'_ae] with x hfx hgx
        rw [hfx, hgx]
        by_cases hx : x ∈ B
        · simp only [f₀, indicator_of_mem hx]
          by_cases h : 0 ≤ g' x
          · simp [h, abs_of_nonneg h]
          · push Not at h
            simp [not_le.mpr h, abs_of_neg h]
        · simp [f₀, indicator_of_notMem hx]
      have hgeM : ∀ x ∈ B, (ν B).toReal⁻¹ * M ≤ (ν B).toReal⁻¹ * |g' x| := by
        intro x hx
        have hlt_x : ENNReal.ofReal M < ENNReal.ofReal |g' x| := by
          have h1 : ‖g' x‖ₑ = ENNReal.ofReal |g' x| := by rw [← ofReal_norm, Real.norm_eq_abs]
          rw [← h1]
          exact hx.1
        have hMlt_abs : M < |g' x| := by
          by_contra hle_abs
          push Not at hle_abs
          exact not_le_of_gt hlt_x (ENNReal.ofReal_le_ofReal hle_abs)
        exact mul_le_mul_of_nonneg_left hMlt_abs.le (inv_nonneg.mpr hB_toReal_pos.le)
      have hint_ind : Integrable (B.indicator (fun y => (ν B).toReal⁻¹ * |g' y|)) ν :=
        hint.congr hae_mul
      have hlow : M ≤ ∫ x, f x * g x ∂ν := by
        rw [integral_congr_ae hae_mul, integral_indicator hB_meas]
        calc M = (ν B).toReal * ((ν B).toReal⁻¹ * M) := by field_simp [hB_toReal_pos.ne']
          _ = ∫ _ in B, (ν B).toReal⁻¹ * M ∂ν := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def]
          _ ≤ ∫ x in B, (ν B).toReal⁻¹ * |g' x| ∂ν :=
              setIntegral_mono_on (integrableOn_const (hs := hB_lt.ne))
                ((integrable_indicator_iff hB_meas).mp hint_ind) hB_meas hgeM
      have hMleC : M ≤ C := by
        calc M ≤ ∫ x, f x * g x ∂ν := hlow
          _ ≤ |∫ x, f x * g x ∂ν| := le_abs_self _
          _ ≤ C * ‖f‖ := hbound
          _ = C := by rw [hf_norm, mul_one]
      linarith
    exact ⟨⟨hg_meas, lt_of_le_of_lt hess ENNReal.ofReal_lt_top⟩, hess⟩
  · -- Case 1 < p < ∞ (so 1 < r < ∞)
    have hr_ne_top : r ≠ ⊤ := by
      intro h; exact hp_one ((holderConj_eq_top_iff p).mp h)
    have hr_ne_one : r ≠ 1 := by
      intro h; exact hp_top ((holderConj_eq_one_iff p).mp h)
    have hp_gt1 : 1 < p.toReal := by
      have hlt : (1 : ℝ≥0∞) < p := lt_of_le_of_ne hp1 (Ne.symm hp_one)
      simpa using ENNReal.toReal_strict_mono hp_top hlt
    have hr_gt1 : 1 < r.toReal := by
      have hlt : (1 : ℝ≥0∞) < r := lt_of_le_of_ne hr1 (Ne.symm hr_ne_one)
      simpa using ENNReal.toReal_strict_mono hr_ne_top hlt
    have hp_pos : 0 < p.toReal := by linarith
    have hr_pos : 0 < r.toReal := by linarith
    have hconj_real : (p.toReal)⁻¹ + (r.toReal)⁻¹ = 1 := by
      have h1 := inv_toReal_holderConj p
      rw [ENNReal.toReal_inv, ENNReal.toReal_inv] at h1
      linarith
    have hpr_eq : (r.toReal - 1) * p.toReal = r.toReal := by
      have hp0 : p.toReal ≠ 0 := hp_pos.ne'
      have hr0 : r.toReal ≠ 0 := hr_pos.ne'
      field_simp at hconj_real ⊢
      linarith
    let g' := hg_meas.mk g
    have hg'_meas : StronglyMeasurable g' := hg_meas.stronglyMeasurable_mk
    have hg'_ae : g =ᵐ[ν] g' := hg_meas.ae_eq_mk
    let A : ℕ → Set (Space d) := fun n =>
      ball (0 : Space d) (n + 1) ∩ {x | |g' x| ≤ (n : ℝ) + 1}
    have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
      measurableSet_ball.inter (measurableSet_le hg'_meas.measurable.abs measurable_const)
    have hA_lt : ∀ n, ν (A n) < ⊤ := fun n =>
      lt_of_le_of_lt (measure_mono inter_subset_left) (weightedMeasure_ball_lt_top d 0 (n + 1))
    have hA_bound : ∀ n, ∫⁻ x in A n, ‖g' x‖ₑ ^ r.toReal ∂ν ≤ (ENNReal.ofReal C) ^ r.toReal := by
      intro n
      let f₀ : Space d → ℝ :=
        (A n).indicator (fun x => (if 0 ≤ g' x then 1 else -1) * |g' x| ^ (r.toReal - 1))
      have hf₀_meas : AEStronglyMeasurable f₀ ν :=
        (((measurable_const.ite (measurableSet_le measurable_const hg'_meas.measurable)
          measurable_const).mul
          (hg'_meas.measurable.abs.pow_const (r.toReal - 1))).indicator (hA_meas n)).aestronglyMeasurable
      have hf₀_bdd : ∀ x, ‖f₀ x‖ ≤ (A n).indicator (fun _ => ((n : ℝ) + 1) ^ (r.toReal - 1)) x := by
        intro x
        by_cases hx : x ∈ A n
        · simp only [f₀, indicator_of_mem hx, norm_mul]
          have hsgn : ‖if 0 ≤ g' x then (1 : ℝ) else -1‖ = 1 := by
            by_cases h : 0 ≤ g' x <;> simp [h]
          rw [hsgn, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact Real.rpow_le_rpow (abs_nonneg _) hx.2 (by linarith)
        · simp [f₀, indicator_of_notMem hx]
      have hf₀_mem : MemLp f₀ p ν := by
        refine MemLp.mono' (g := (A n).indicator (fun _ => ((n : ℝ) + 1) ^ (r.toReal - 1))) ?_
          hf₀_meas (Eventually.of_forall hf₀_bdd)
        exact memLp_indicator_const p (hA_meas n) _ (Or.inr (hA_lt n).ne)
      let f : Lp ℝ p ν := hf₀_mem.toLp f₀
      obtain ⟨hint, hbound⟩ := hbd f
      have hf₀_pow_eq : ∀ x, ‖f₀ x‖ₑ ^ p.toReal = (A n).indicator (fun y => ‖g' y‖ₑ ^ r.toReal) x := by
        intro x
        by_cases hx : x ∈ A n
        · simp only [f₀, indicator_of_mem hx]
          have hnorm : ‖(if 0 ≤ g' x then (1 : ℝ) else -1) * |g' x| ^ (r.toReal - 1)‖ =
              |g' x| ^ (r.toReal - 1) := by
            rw [norm_mul]
            have hsgn : ‖if 0 ≤ g' x then (1 : ℝ) else -1‖ = 1 := by
              by_cases h : 0 ≤ g' x <;> simp [h]
            rw [hsgn, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          rw [← ofReal_norm, hnorm, ENNReal.ofReal_rpow_of_nonneg
            (Real.rpow_nonneg (abs_nonneg _) _) hp_pos.le, ← Real.rpow_mul (abs_nonneg _),
            hpr_eq, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le,
            ← Real.norm_eq_abs, ofReal_norm]
        · simp [f₀, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hp_pos]
      set I : ℝ≥0∞ := ∫⁻ x in A n, ‖g' x‖ₑ ^ r.toReal ∂ν
      have hI_lt : I < ⊤ := by
        calc I ≤ ∫⁻ _ in A n, ENNReal.ofReal (((n : ℝ) + 1) ^ r.toReal) ∂ν := by
              refine setLIntegral_mono_ae' (hA_meas n) (Eventually.of_forall fun x hx => ?_)
              rw [← ofReal_norm, Real.norm_eq_abs,
                ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le]
              exact ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow (abs_nonneg _) hx.2 hr_pos.le)
          _ = ENNReal.ofReal (((n : ℝ) + 1) ^ r.toReal) * ν (A n) := by simp
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hA_lt n)
      by_cases hI0 : I = 0
      · rw [hI0]; exact bot_le
      have hI_pos : 0 < I.toReal := ENNReal.toReal_pos hI0 hI_lt.ne
      have hf_norm_eq : ‖f‖ = I.toReal ^ (1 / p.toReal) := by
        rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _),
          eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans_le hp1).ne' hp_top]
        simp_rw [hf₀_pow_eq]
        rw [lintegral_indicator (hA_meas n), ENNReal.toReal_rpow]
      have hae_mul : (fun x => f x * g x) =ᵐ[ν]
          (A n).indicator (fun y => |g' y| ^ r.toReal) := by
        filter_upwards [MemLp.coeFn_toLp hf₀_mem, hg'_ae] with x hfx hgx
        rw [hfx, hgx]
        by_cases hx : x ∈ A n
        · simp only [f₀, indicator_of_mem hx]
          have hpow_step : |g' x| ^ (r.toReal - 1) * |g' x| = |g' x| ^ r.toReal := by
            rw [← Real.rpow_add_one' (abs_nonneg _) (by linarith)]
            congr 1; ring
          by_cases h : 0 ≤ g' x
          · simp only [h, ↓reduceIte, one_mul]
            rw [← abs_of_nonneg h, abs_abs, hpow_step]
          · push Not at h
            simp only [not_le.mpr h, ↓reduceIte, neg_mul, one_mul]
            have hneg : -(|g' x| ^ (r.toReal - 1) * g' x) = |g' x| ^ (r.toReal - 1) * |g' x| := by
              rw [abs_of_neg h]; ring
            rw [hneg, hpow_step]
        · simp [f₀, indicator_of_notMem hx]
      have hInt_eq : ∫ x, f x * g x ∂ν = I.toReal := by
        rw [integral_congr_ae hae_mul]
        have hint_ind : Integrable ((A n).indicator (fun y => |g' y| ^ r.toReal)) ν :=
          hint.congr hae_mul
        rw [integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun x => by
            by_cases hx : x ∈ A n
            · simp [indicator_of_mem hx, Real.rpow_nonneg (abs_nonneg _)]
            · simp [indicator_of_notMem hx])
          hint_ind.aestronglyMeasurable]
        congr 1
        have hEq_ind : (fun a => ENNReal.ofReal ((A n).indicator (fun y => |g' y| ^ r.toReal) a)) =
            (A n).indicator (fun y => ‖g' y‖ₑ ^ r.toReal) := by
          funext x
          by_cases hx : x ∈ A n
          · simp only [indicator_of_mem hx]
            rw [← ofReal_norm, Real.norm_eq_abs,
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le]
          · simp [indicator_of_notMem hx]
        rw [hEq_ind, lintegral_indicator (hA_meas n)]
      rw [hInt_eq, hf_norm_eq, abs_of_pos hI_pos] at hbound
      have hI_rpow : I.toReal ^ (1 / r.toReal) ≤ C := by
        have h1 : I.toReal = I.toReal ^ (1 / r.toReal) * I.toReal ^ (1 / p.toReal) := by
          rw [← Real.rpow_add hI_pos, one_div, one_div, add_comm, hconj_real, Real.rpow_one]
        have hp_rpow_pos : 0 < I.toReal ^ (1 / p.toReal) := Real.rpow_pos_of_pos hI_pos _
        nlinarith
      have hI_le : I.toReal ≤ C ^ r.toReal := by
        have := Real.rpow_le_rpow (Real.rpow_nonneg hI_pos.le _) hI_rpow hr_pos.le
        rwa [← Real.rpow_mul hI_pos.le, one_div_mul_cancel hr_pos.ne', Real.rpow_one] at this
      rw [← ENNReal.ofReal_toReal hI_lt.ne, ENNReal.ofReal_rpow_of_nonneg hC hr_pos.le]
      exact ENNReal.ofReal_le_ofReal hI_le
    have hsup : ∫⁻ x, ‖g x‖ₑ ^ r.toReal ∂ν ≤ (ENNReal.ofReal C) ^ r.toReal := by
      have hcongr : ∫⁻ x, ‖g x‖ₑ ^ r.toReal ∂ν = ∫⁻ x, ‖g' x‖ₑ ^ r.toReal ∂ν :=
        lintegral_congr_ae (hg'_ae.mono fun x hx => by dsimp only; rw [hx])
      rw [hcongr]
      have hmono : Monotone (fun n => (A n).indicator (fun x => ‖g' x‖ₑ ^ r.toReal)) := by
        intro m n hmn x
        by_cases hx : x ∈ A m
        · have hx' : x ∈ A n := by
            have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
            refine ⟨?_, ?_⟩
            · exact lt_of_lt_of_le (mem_ball.mp hx.1) hmn'
            · exact le_trans hx.2 hmn'
          simp [indicator_of_mem hx, indicator_of_mem hx']
        · simp [indicator_of_notMem hx]
      have hpt : (fun x => ‖g' x‖ₑ ^ r.toReal) =
          fun x => ⨆ n : ℕ, (A n).indicator (fun y => ‖g' y‖ₑ ^ r.toReal) x := by
        funext x
        apply le_antisymm
        · let n : ℕ := max (Nat.floor ‖x‖) (Nat.floor |g' x|)
          have hx : x ∈ A n := by
            refine ⟨?_, ?_⟩
            · simp only [mem_ball, dist_zero_right]
              have h1 : ‖x‖ < (Nat.floor ‖x‖ : ℝ) + 1 := Nat.lt_floor_add_one ‖x‖
              have h2 : (Nat.floor ‖x‖ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left _ _
              linarith
            · change |g' x| ≤ (n : ℝ) + 1
              have h1 : |g' x| < (Nat.floor |g' x| : ℝ) + 1 := Nat.lt_floor_add_one |g' x|
              have h2 : (Nat.floor |g' x| : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right _ _
              linarith
          exact le_iSup_of_le n (by simp [indicator_of_mem hx])
        · exact iSup_le fun n => by
            by_cases hx : x ∈ A n <;> simp [hx]
      rw [hpt, lintegral_iSup
        (fun n => (hg'_meas.measurable.enorm.pow_const r.toReal).indicator (hA_meas n)) hmono]
      exact iSup_le fun n => by
        rw [lintegral_indicator (hA_meas n)]
        exact hA_bound n
    have heLp_le : eLpNorm g r ν ≤ ENNReal.ofReal C := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans_le hr1).ne' hr_ne_top]
      calc (∫⁻ x, ‖g x‖ₑ ^ r.toReal ∂ν) ^ (1 / r.toReal)
          ≤ ((ENNReal.ofReal C) ^ r.toReal) ^ (1 / r.toReal) :=
            ENNReal.rpow_le_rpow hsup (by positivity)
        _ = ENNReal.ofReal C := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]
    exact ⟨⟨hg_meas, lt_of_le_of_lt heLp_le ENNReal.ofReal_lt_top⟩, heLp_le⟩

noncomputable def lpDualPairing (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ holderConj p)] :
    Lp ℝ (holderConj p) (weightedMeasure d) →L[ℝ] StrongDual ℝ (Lp ℝ p (weightedMeasure d)) :=
  have : ENNReal.HolderConjugate (holderConj p) p := (holderConjugate_holderConj p).symm
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing (weightedMeasure d) (holderConj p) p

lemma lpDualPairing_apply (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ holderConj p)]
    (g : Lp ℝ (holderConj p) (weightedMeasure d)) (f : Lp ℝ p (weightedMeasure d)) :
    lpDualPairing d p g f = ∫ x, f x * g x ∂weightedMeasure d := by
  have : ENNReal.HolderConjugate (holderConj p) p := (holderConjugate_holderConj p).symm
  rw [lpDualPairing, ContinuousLinearMap.lpPairing_eq_integral]
  congr 1; funext x; simp [mul_comm]

lemma lpDualPairing_isometry (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ holderConj p)]
    (g : Lp ℝ (holderConj p) (weightedMeasure d)) :
    ‖lpDualPairing d p g‖ = ‖g‖ := by
  have : ENNReal.HolderConjugate (holderConj p) p := (holderConjugate_holderConj p).symm
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun f => ?_
    rw [lpDualPairing_apply]
    let B := ContinuousLinearMap.mul ℝ ℝ
    have hmul : B.holder 1 g f =ᵐ[weightedMeasure d] fun x => f x * g x := by
      filter_upwards [B.coeFn_holder (r := 1) g f] with x hx
      rw [hx]; simp [B, mul_comm]
    have h1 : ‖∫ x, f x * g x ∂weightedMeasure d‖ ≤
        ∫ x, ‖(B.holder 1 g f : Space d → ℝ) x‖ ∂weightedMeasure d := by
      rw [← integral_congr_ae hmul]
      exact norm_integral_le_integral_norm _
    have h2 : ∫ x, ‖(B.holder 1 g f : Space d → ℝ) x‖ ∂weightedMeasure d = ‖B.holder 1 g f‖ := by
      rw [L1.norm_eq_integral_norm]
    have h3 : ‖B.holder 1 g f‖ ≤ ‖B‖ * ‖g‖ * ‖f‖ :=
      B.norm_holder_apply_apply_le g f
    have hB : ‖B‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
      simp [B]
    have h4 : ‖B‖ * ‖g‖ * ‖f‖ ≤ ‖g‖ * ‖f‖ := calc
      ‖B‖ * ‖g‖ * ‖f‖ ≤ 1 * ‖g‖ * ‖f‖ := by gcongr
      _ = ‖g‖ * ‖f‖ := by ring
    linarith
  · have hbound := memLp_of_pairing_bound (d := d) (p := p) (g := g)
      (Lp.aestronglyMeasurable g) (norm_nonneg (lpDualPairing d p g)) fun f => by
        refine ⟨?_, ?_⟩
        · exact memLp_one_iff_integrable.mp ((Lp.memLp g).mul' (Lp.memLp f))
        · rw [← lpDualPairing_apply d p g f]
          exact (lpDualPairing d p g).le_opNorm f
    rw [Lp.norm_def]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound.2
    rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at this

lemma isCompactWeightedEmbedding_iff_exists_compact_iota
    (d k : ℕ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ holderConj p)] [Fact (1 ≤ q)] :
    IsCompactWeightedEmbedding d k p q ↔
      ∃ ι : WeightedSobolev d k q →L[ℝ] Lp ℝ (holderConj p) (weightedMeasure d),
        IsCompactOperator ι ∧
        ∀ u : WeightedSobolev d k q,
          (ι u : Space d → ℝ) =ᵐ[weightedMeasure d] sobolevVal u := by
  set ν := weightedMeasure d
  set r := holderConj p
  constructor
  · rintro ⟨J, _, hJ_comp, hJ_eq⟩
    have hmem : ∀ u : WeightedSobolev d k q,
        MemLp (fun x => sobolevVal u x) r ν ∧
        eLpNorm (fun x => sobolevVal u x) r ν ≤ ENNReal.ofReal (‖J‖ * ‖u‖) := by
      intro u
      refine memLp_of_pairing_bound (Lp.aestronglyMeasurable (sobolevVal u)) (by positivity)
        fun f => ⟨(hJ_eq f u).1, ?_⟩
      rw [← (hJ_eq f u).2]
      calc |J f u| = ‖J f u‖ := rfl
        _ ≤ ‖J f‖ * ‖u‖ := (J f).le_opNorm u
        _ ≤ (‖J‖ * ‖f‖) * ‖u‖ := mul_le_mul_of_nonneg_right (J.le_opNorm f) (norm_nonneg u)
        _ = ‖J‖ * ‖u‖ * ‖f‖ := by ring
    let ι_lin : WeightedSobolev d k q →ₗ[ℝ] Lp ℝ r ν :=
      { toFun := fun u => (hmem u).1.toLp (fun x => sobolevVal u x)
        map_add' := fun u v => by
          apply Lp.ext
          filter_upwards [MemLp.coeFn_toLp (hmem (u + v)).1,
            Lp.coeFn_add ((hmem u).1.toLp _) ((hmem v).1.toLp _),
            MemLp.coeFn_toLp (hmem u).1, MemLp.coeFn_toLp (hmem v).1,
            Lp.coeFn_add (sobolevVal u) (sobolevVal v)] with x h1 h2 h3 h4 h5
          rw [h1, h2, Pi.add_apply, h3, h4]
          exact h5
        map_smul' := fun c u => by
          apply Lp.ext
          filter_upwards [MemLp.coeFn_toLp (hmem (c • u)).1,
            Lp.coeFn_smul c ((hmem u).1.toLp _),
            MemLp.coeFn_toLp (hmem u).1,
            Lp.coeFn_smul c (sobolevVal u)] with x h1 h2 h3 h4
          simp only [RingHom.id_apply] at h2 ⊢
          rw [h1, h2, Pi.smul_apply, h3]
          exact h4 }
    let ι : WeightedSobolev d k q →L[ℝ] Lp ℝ r ν :=
      LinearMap.mkContinuous ι_lin ‖J‖ fun u => by
        change ‖(hmem u).1.toLp _‖ ≤ ‖J‖ * ‖u‖
        rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmem u).2
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hι_ae : ∀ u, (ι u : Space d → ℝ) =ᵐ[ν] sobolevVal u :=
      fun u => MemLp.coeFn_toLp (hmem u).1
    refine ⟨ι, ?_, hι_ae⟩
    let ev : WeightedSobolev d k q →L[ℝ] StrongDual ℝ (StrongDual ℝ (WeightedSobolev d k q)) :=
      NormedSpace.inclusionInDoubleDual ℝ (WeightedSobolev d k q)
    have hfac : (lpDualPairing d p).comp ι = (dualMapCLM J).comp ev := by
      ext u f
      simp only [ContinuousLinearMap.comp_apply, lpDualPairing_apply, dualMapCLM_apply]
      change ∫ x, f x * ι u x ∂ν = J f u
      rw [(hJ_eq f u).2]
      exact integral_congr_ae ((hι_ae u).mono fun x hx => by dsimp only; rw [hx])
    have hcomp_prod : IsCompactOperator ((lpDualPairing d p).comp ι) := by
      rw [hfac]
      exact (isCompactOperator_dualMapCLM hJ_comp).comp_clm ev
    exact isCompactOperator_of_isometry_comp (lpDualPairing_isometry d p) hcomp_prod
  · rintro ⟨ι, hι_comp, hι_ae⟩
    let Φ : Lp ℝ p ν →L[ℝ] StrongDual ℝ (Lp ℝ r ν) :=
      have : ENNReal.HolderConjugate p r := holderConjugate_holderConj p
      (ContinuousLinearMap.mul ℝ ℝ).lpPairing ν p r
    let J : Lp ℝ p ν →L[ℝ] StrongDual ℝ (WeightedSobolev d k q) :=
      (dualMapCLM ι).comp Φ
    have hJ_eq : ∀ f u, Integrable (fun x => f x * sobolevVal u x) ν ∧
        J f u = ∫ x, f x * sobolevVal u x ∂ν := by
      intro f u
      have : ENNReal.HolderConjugate p r := holderConjugate_holderConj p
      have hint_ι : Integrable (fun x => f x * ι u x) ν :=
        memLp_one_iff_integrable.mp ((Lp.memLp (ι u)).mul' (Lp.memLp f))
      have hae : (fun x => f x * ι u x) =ᵐ[ν] (fun x => f x * sobolevVal u x) :=
        (hι_ae u).mono fun x hx => by dsimp only; rw [hx]
      refine ⟨hint_ι.congr hae, ?_⟩
      change (dualMapCLM ι (Φ f)) u = _
      rw [dualMapCLM_apply]
      change ((ContinuousLinearMap.mul ℝ ℝ).lpPairing ν p r f) (ι u) = _
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      exact integral_congr_ae hae
    exact ⟨J, injective_of_weighted_pairing fun f u => (hJ_eq f u).2,
      (isCompactOperator_dualMapCLM hι_comp).comp_clm Φ, hJ_eq⟩

lemma isCompactDistEmbedding_iff_exists_compact_iota
    (d k : ℕ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ holderConj p)] [Fact (1 ≤ q)] :
    IsCompactDistEmbedding d k p q ↔
      ∃ ι : WeightedSobolev d k q →L[ℝ] Lp ℝ (holderConj p) (weightedMeasure d),
        IsCompactOperator ι ∧
        ∀ u : WeightedSobolev d k q,
          (ι u : Space d → ℝ) =ᵐ[weightedMeasure d] fun x => (weight d x)⁻¹ * sobolevVal u x := by
  set ν := weightedMeasure d
  set r := holderConj p
  constructor
  · rintro ⟨J, _, hJ_comp, hJ_eq⟩
    have hmem : ∀ u : WeightedSobolev d k q,
        MemLp (fun x => (weight d x)⁻¹ * sobolevVal u x) r ν ∧
        eLpNorm (fun x => (weight d x)⁻¹ * sobolevVal u x) r ν ≤ ENNReal.ofReal (‖J‖ * ‖u‖) := by
      intro u
      have hmeas : AEStronglyMeasurable (fun x => (weight d x)⁻¹ * sobolevVal u x) ν :=
        ((weight_continuous d).inv₀ (fun x => (weight_pos d x).ne')).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable (sobolevVal u))
      refine memLp_of_pairing_bound hmeas (by positivity) fun f => ?_
      have hsimp : ∀ x, weight d x * (f x * ((weight d x)⁻¹ * sobolevVal u x)) =
          f x * sobolevVal u x := fun x => by
        field_simp [(weight_pos d x).ne']
      refine ⟨?_, ?_⟩
      · rw [integrable_weightedMeasure_iff]
        simp_rw [hsimp]
        exact (hJ_eq f u).1
      · rw [integral_weightedMeasure_eq]
        simp_rw [hsimp]
        rw [← (hJ_eq f u).2]
        calc |J f u| = ‖J f u‖ := rfl
          _ ≤ ‖J f‖ * ‖u‖ := (J f).le_opNorm u
          _ ≤ (‖J‖ * ‖f‖) * ‖u‖ := mul_le_mul_of_nonneg_right (J.le_opNorm f) (norm_nonneg u)
          _ = ‖J‖ * ‖u‖ * ‖f‖ := by ring
    let ι_lin : WeightedSobolev d k q →ₗ[ℝ] Lp ℝ r ν :=
      { toFun := fun u => (hmem u).1.toLp (fun x => (weight d x)⁻¹ * sobolevVal u x)
        map_add' := fun u v => by
          apply Lp.ext
          filter_upwards [MemLp.coeFn_toLp (hmem (u + v)).1,
            Lp.coeFn_add ((hmem u).1.toLp _) ((hmem v).1.toLp _),
            MemLp.coeFn_toLp (hmem u).1, MemLp.coeFn_toLp (hmem v).1,
            Lp.coeFn_add (sobolevVal u) (sobolevVal v)] with x h1 h2 h3 h4 h5
          rw [h1, h2, Pi.add_apply, h3, h4]
          change (weight d x)⁻¹ * ((sobolevVal u + sobolevVal v : Lp ℝ q ν) x) = _
          rw [h5, Pi.add_apply, mul_add]
        map_smul' := fun c u => by
          apply Lp.ext
          filter_upwards [MemLp.coeFn_toLp (hmem (c • u)).1,
            Lp.coeFn_smul c ((hmem u).1.toLp _),
            MemLp.coeFn_toLp (hmem u).1,
            Lp.coeFn_smul c (sobolevVal u)] with x h1 h2 h3 h4
          simp only [RingHom.id_apply] at h2 ⊢
          rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
          change (weight d x)⁻¹ * ((c • sobolevVal u : Lp ℝ q ν) x) = _
          rw [h4, Pi.smul_apply, smul_eq_mul]; ring }
    let ι : WeightedSobolev d k q →L[ℝ] Lp ℝ r ν :=
      LinearMap.mkContinuous ι_lin ‖J‖ fun u => by
        change ‖(hmem u).1.toLp _‖ ≤ ‖J‖ * ‖u‖
        rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmem u).2
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hι_ae : ∀ u, (ι u : Space d → ℝ) =ᵐ[ν] fun x => (weight d x)⁻¹ * sobolevVal u x :=
      fun u => MemLp.coeFn_toLp (hmem u).1
    refine ⟨ι, ?_, hι_ae⟩
    let ev : WeightedSobolev d k q →L[ℝ] StrongDual ℝ (StrongDual ℝ (WeightedSobolev d k q)) :=
      NormedSpace.inclusionInDoubleDual ℝ (WeightedSobolev d k q)
    have hfac : (lpDualPairing d p).comp ι = (dualMapCLM J).comp ev := by
      ext u f
      simp only [ContinuousLinearMap.comp_apply, lpDualPairing_apply, dualMapCLM_apply]
      change ∫ x, f x * ι u x ∂ν = J f u
      rw [(hJ_eq f u).2, integral_weightedMeasure_eq]
      apply integral_congr_ae
      filter_upwards [(volume_ac_weightedMeasure d).ae_le (hι_ae u)] with x hx
      rw [hx]
      field_simp [(weight_pos d x).ne']
    have hcomp_prod : IsCompactOperator ((lpDualPairing d p).comp ι) := by
      rw [hfac]
      exact (isCompactOperator_dualMapCLM hJ_comp).comp_clm ev
    exact isCompactOperator_of_isometry_comp (lpDualPairing_isometry d p) hcomp_prod
  · rintro ⟨ι, hι_comp, hι_ae⟩
    let Φ : Lp ℝ p ν →L[ℝ] StrongDual ℝ (Lp ℝ r ν) :=
      have : ENNReal.HolderConjugate p r := holderConjugate_holderConj p
      (ContinuousLinearMap.mul ℝ ℝ).lpPairing ν p r
    let J : Lp ℝ p ν →L[ℝ] StrongDual ℝ (WeightedSobolev d k q) :=
      (dualMapCLM ι).comp Φ
    have hJ_eq : ∀ f u, Integrable (fun x => f x * sobolevVal u x) volume ∧
        J f u = ∫ x, f x * sobolevVal u x := by
      intro f u
      have : ENNReal.HolderConjugate p r := holderConjugate_holderConj p
      have hint_ι : Integrable (fun x => f x * ι u x) ν :=
        memLp_one_iff_integrable.mp ((Lp.memLp (ι u)).mul' (Lp.memLp f))
      have hae_vol : (fun x => weight d x * (f x * ι u x)) =ᵐ[volume]
          (fun x => f x * sobolevVal u x) := by
        filter_upwards [(volume_ac_weightedMeasure d).ae_le (hι_ae u)] with x hx
        rw [hx]
        field_simp [(weight_pos d x).ne']
      refine ⟨(integrable_weightedMeasure_iff.mp hint_ι).congr hae_vol, ?_⟩
      change (dualMapCLM ι (Φ f)) u = _
      rw [dualMapCLM_apply]
      change ((ContinuousLinearMap.mul ℝ ℝ).lpPairing ν p r f) (ι u) = _
      rw [ContinuousLinearMap.lpPairing_eq_integral, integral_weightedMeasure_eq]
      exact integral_congr_ae hae_vol
    exact ⟨J, injective_of_dist_pairing fun f u => (hJ_eq f u).2,
      (isCompactOperator_dualMapCLM hι_comp).comp_clm Φ, hJ_eq⟩

/-! ## Section 4: Cutoffs, Weak Leibniz Rule, Mollification, and Young Inequality -/

lemma fderiv_mul_smooth {d : ℕ} {f g : Space d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : Space d) (x : Space d) :
    fderiv ℝ (fun y => f y * g y) x v = f x * fderiv ℝ g x v + fderiv ℝ f x v * g x := by
  have hf' := (hf.differentiable (by simp)).differentiableAt (x := x)
  have hg' := (hg.differentiable (by simp)).differentiableAt (x := x)
  have hmul := (hf'.hasFDerivAt.mul hg'.hasFDerivAt).fderiv
  change fderiv ℝ (f * g) x v = _
  rw [hmul]
  simp [mul_comm]

/-- A Leibniz term of total order at most m: records a derivative order n <= m,
a smooth coefficient function c, and a direction tuple gamma of length n. -/
abbrev LeibnizTerm (d m : ℕ) :=
  Σ n : Fin (m + 1), (Space d → ℝ) × (Fin n.1 → Fin d)

/-- Recursive Leibniz expansion terms for chi * D^alpha phi. -/
noncomputable def leibnizTerms (d : ℕ) :
    (m : ℕ) → (Fin m → Fin d) → (Space d → ℝ) → List (LeibnizTerm d m)
  | 0, _, χ => [⟨⟨0, Nat.zero_lt_succ 0⟩, (χ, Fin.elim0)⟩]
  | m + 1, α, χ =>
      let ts₁ := leibnizTerms d m (fun j => α j.succ) χ
      let ts₂ := leibnizTerms d m (fun j => α j.succ)
        (fun x => fderiv ℝ χ x (EuclideanSpace.single (α 0) 1))
      (ts₁.map fun t => ⟨⟨t.1.1 + 1, Nat.succ_lt_succ t.1.2⟩, (t.2.1, Fin.cons (α 0) t.2.2)⟩) ++
      (ts₂.map fun t => ⟨⟨t.1.1, Nat.lt_succ_of_lt t.1.2⟩, (t.2.1, t.2.2)⟩)

lemma leibnizTerms_smooth_support {d : ℕ} :
    ∀ (m : ℕ) (α : Fin m → Fin d) {χ : Space d → ℝ},
      ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∀ t ∈ leibnizTerms d m α χ,
        ContDiff ℝ ∞ t.2.1 ∧ HasCompactSupport t.2.1 ∧ tsupport t.2.1 ⊆ tsupport χ ∧
        ∃ (j : ℕ) (_ : j ≤ m) (δ : Fin j → Fin d), t.2.1 = partialDeriv d j δ χ
  | 0, _, χ, hχ, hcs, t, ht => by
      simp only [leibnizTerms, List.mem_singleton] at ht
      subst ht
      exact ⟨hχ, hcs, subset_rfl, 0, le_refl 0, Fin.elim0, rfl⟩
  | m + 1, α, χ, hχ, hcs, t, ht => by
      simp only [leibnizTerms, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · obtain ⟨h1, h2, h3, j, hj, δ, h4⟩ :=
          leibnizTerms_smooth_support m (fun j => α j.succ) hχ hcs s hs
        exact ⟨h1, h2, h3, j, Nat.le_succ_of_le hj, δ, h4⟩
      · have hdχ : ContDiff ℝ ∞ (fun x => fderiv ℝ χ x (EuclideanSpace.single (α 0) 1)) :=
          (hχ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
        have hcs_dχ : HasCompactSupport (fun x => fderiv ℝ χ x (EuclideanSpace.single (α 0) 1)) := by
          refine (hcs.fderiv ℝ).mono fun x hx => ?_
          contrapose! hx
          simp only [Function.mem_support, ne_eq, not_not] at hx ⊢
          simp [hx]
        have hsub_dχ : tsupport (fun x => fderiv ℝ χ x (EuclideanSpace.single (α 0) 1)) ⊆
            tsupport χ := by
          refine (closure_mono fun x hx => ?_).trans (tsupport_fderiv_subset ℝ)
          contrapose! hx
          simp only [Function.mem_support, ne_eq, not_not] at hx ⊢
          simp [hx]
        obtain ⟨h1, h2, h3, j, hj, δ, h4⟩ :=
          leibnizTerms_smooth_support m (fun j => α j.succ) hdχ hcs_dχ s hs
        refine ⟨h1, h2, h3.trans hsub_dχ, j + 1, Nat.succ_le_succ hj, Fin.cons (α 0) δ, ?_⟩
        rw [h4]
        funext x
        simpa [partialDeriv, Fin.cons_zero, Fin.cons_succ] using
          partialDeriv_fderiv_comm j δ hχ (EuclideanSpace.single (α 0) 1) x

lemma leibnizTerms_identity {d : ℕ} :
    ∀ (m : ℕ) (α : Fin m → Fin d) {χ φ : Space d → ℝ},
      ContDiff ℝ ∞ χ → ContDiff ℝ ∞ φ → ∀ x : Space d,
      χ x * partialDeriv d m α φ x =
        ((leibnizTerms d m α χ).map fun t =>
          (-1 : ℝ) ^ (m - t.1.1) *
            partialDeriv d t.1.1 t.2.2 (fun y => t.2.1 y * φ y) x).sum
  | 0, _, χ, φ, _, _, x => by simp [leibnizTerms, partialDeriv]
  | m + 1, α, χ, φ, hχ, hφ, x => by
      have hDφ : ContDiff ℝ ∞ (partialDeriv d m (fun j => α j.succ) φ) :=
        partialDeriv_contDiff m (fun j => α j.succ) hφ
      have hdχ : ContDiff ℝ ∞ (fun y => fderiv ℝ χ y (EuclideanSpace.single (α 0) 1)) :=
        (hχ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      have hstep : χ x * partialDeriv d (m + 1) α φ x =
          fderiv ℝ (fun y => χ y * partialDeriv d m (fun j => α j.succ) φ y) x
            (EuclideanSpace.single (α 0) 1) -
          fderiv ℝ χ x (EuclideanSpace.single (α 0) 1) *
            partialDeriv d m (fun j => α j.succ) φ x := by
        have hp := fderiv_mul_smooth hχ hDφ (EuclideanSpace.single (α 0) 1) x
        dsimp only [partialDeriv] at hp ⊢
        linarith
      rw [hstep]
      have hih₁ : (fun y => χ y * partialDeriv d m (fun j => α j.succ) φ y) =
          fun y => ((leibnizTerms d m (fun j => α j.succ) χ).map fun t =>
            (-1 : ℝ) ^ (m - t.1.1) *
              partialDeriv d t.1.1 t.2.2 (fun z => t.2.1 z * φ z) y).sum := by
        funext y
        exact leibnizTerms_identity m (fun j => α j.succ) hχ hφ y
      have hih₂ := leibnizTerms_identity m (fun j => α j.succ) hdχ hφ x
      have hfderiv_list : ∀ (L : List (Space d → ℝ)),
          (∀ f ∈ L, ContDiff ℝ ∞ f) →
          fderiv ℝ (fun y => (L.map fun f => f y).sum) x (EuclideanSpace.single (α 0) 1) =
            (L.map fun f => fderiv ℝ f x (EuclideanSpace.single (α 0) 1)).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons f L ih =>
            have hf : ContDiff ℝ ∞ f := hL f (by simp)
            have hL' : ∀ g ∈ L, ContDiff ℝ ∞ g := fun g hg => hL g (by simp [hg])
            have hsum_cd : ContDiff ℝ ∞ (fun y => (L.map fun g => g y).sum) := by
              clear ih hL hf
              induction L with
              | nil => simpa using contDiff_const
              | cons g L' ih' =>
                  simpa using (hL' g (by simp)).add (ih' fun h hh => hL' h (by simp [hh]))
            have hadd : fderiv ℝ (fun y => f y + (L.map fun g => g y).sum) x
                (EuclideanSpace.single (α 0) 1) =
                fderiv ℝ f x (EuclideanSpace.single (α 0) 1) +
                fderiv ℝ (fun y => (L.map fun g => g y).sum) x
                  (EuclideanSpace.single (α 0) 1) := by
              have hf' := (hf.differentiable (by simp)).differentiableAt (x := x)
              have hs' := (hsum_cd.differentiable (by simp)).differentiableAt (x := x)
              have h := (hf'.hasFDerivAt.add hs'.hasFDerivAt).fderiv
              change fderiv ℝ (f + fun y => (L.map fun g => g y).sum) x _ = _
              rw [h]; simp
            simp only [List.map_cons, List.sum_cons]
            rw [hadd, ih hL']
      have hts₁_cd : ∀ t ∈ leibnizTerms d m (fun j => α j.succ) χ, ContDiff ℝ ∞ t.2.1 := by
        intro t ht
        -- prove smoothness without compact support by a tiny inline induction
        have haux : ∀ (n : ℕ) (β : Fin n → Fin d) {g : Space d → ℝ}, ContDiff ℝ ∞ g →
            ∀ s ∈ leibnizTerms d n β g, ContDiff ℝ ∞ s.2.1 := by
          intro n
          induction n with
          | zero => intro β g hg s hs; simp [leibnizTerms] at hs; subst hs; exact hg
          | succ n ihn =>
              intro β g hg s hs
              simp only [leibnizTerms, List.mem_append, List.mem_map] at hs
              rcases hs with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
              · exact ihn _ hg r hr
              · exact ihn _ ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const) r hr
        exact haux m (fun j => α j.succ) hχ t ht
      have h1 : fderiv ℝ (fun y => χ y * partialDeriv d m (fun j => α j.succ) φ y) x
          (EuclideanSpace.single (α 0) 1) =
          ((leibnizTerms d m (fun j => α j.succ) χ).map fun t =>
            (-1 : ℝ) ^ (m - t.1.1) *
              partialDeriv d (t.1.1 + 1) (Fin.cons (α 0) t.2.2) (fun z => t.2.1 z * φ z) x).sum := by
        rw [hih₁]
        let L : List (Space d → ℝ) :=
          (leibnizTerms d m (fun j => α j.succ) χ).map fun t =>
            fun y => (-1 : ℝ) ^ (m - t.1.1) *
              partialDeriv d t.1.1 t.2.2 (fun z => t.2.1 z * φ z) y
        have hEqL : (fun y => ((leibnizTerms d m (fun j => α j.succ) χ).map fun t =>
            (-1 : ℝ) ^ (m - t.1.1) *
              partialDeriv d t.1.1 t.2.2 (fun z => t.2.1 z * φ z) y).sum) =
            (fun y => (L.map fun f => f y).sum) := by
          funext y; simp [L, Function.comp_def]
        rw [hEqL, hfderiv_list L]
        · simp only [L, List.map_map]
          congr 1
          refine List.map_congr_left fun t ht => ?_
          dsimp only [Function.comp_def]
          have hcd_t : ContDiff ℝ ∞ (partialDeriv d t.1.1 t.2.2 (fun z => t.2.1 z * φ z)) :=
            partialDeriv_contDiff t.1.1 t.2.2 ((hts₁_cd t ht).mul hφ)
          have hsc : fderiv ℝ (fun y => (-1 : ℝ) ^ (m - t.1.1) *
              partialDeriv d t.1.1 t.2.2 (fun z => t.2.1 z * φ z) y) x
              (EuclideanSpace.single (α 0) 1) =
              (-1 : ℝ) ^ (m - t.1.1) *
              fderiv ℝ (partialDeriv d t.1.1 t.2.2 (fun z => t.2.1 z * φ z)) x
                (EuclideanSpace.single (α 0) 1) := by
            have hd := (hcd_t.differentiable (by simp)).differentiableAt (x := x)
            have h := (hd.hasFDerivAt.const_mul ((-1 : ℝ) ^ (m - t.1.1))).fderiv
            rw [h]; simp
          rw [hsc]
          simp [partialDeriv, Fin.cons_zero, Fin.cons_succ]
        · intro f hf
          simp only [L, List.mem_map] at hf
          obtain ⟨t, ht, rfl⟩ := hf
          exact contDiff_const.mul (partialDeriv_contDiff t.1.1 t.2.2 ((hts₁_cd t ht).mul hφ))
      rw [h1, hih₂]
      simp only [leibnizTerms, List.map_append, List.sum_append, List.map_map]
      have hneg_sum : ∀ (L : List ℝ), -L.sum = (L.map fun a => -a).sum := by
        intro L; induction L with
        | nil => simp
        | cons a L ih => simp [ih]; ring
      rw [sub_eq_add_neg, hneg_sum, List.map_map]
      congr 1
      · congr 1
        refine List.map_congr_left fun t _ => ?_
        simp only [Function.comp_def, Nat.succ_sub_succ_eq_sub]
      · congr 1
        refine List.map_congr_left fun t _ => ?_
        have hle : t.1.1 ≤ m := Nat.le_of_lt_succ t.1.2
        have hsub : m + 1 - t.1.1 = (m - t.1.1) + 1 := Nat.succ_sub hle
        simp only [Function.comp_def, hsub, pow_succ]
        ring

lemma integrable_lp_mul_smooth_volume {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (g : Lp ℝ q (weightedMeasure d)) {ψ : Space d → ℝ}
    (hψ_c : Continuous ψ) (hψ_cs : HasCompactSupport ψ) :
    Integrable (fun x => g x * ψ x) volume := by
  have hg_vol : MemLp (fun x => g x) q volume :=
    (Lp.memLp g).mono_measure (volume_le_weightedMeasure d)
  have : ENNReal.HolderConjugate q (holderConj q) := holderConjugate_holderConj q
  have hψ_lp : MemLp ψ (holderConj q) volume := hψ_c.memLp_of_hasCompactSupport hψ_cs
  exact memLp_one_iff_integrable.mp (hψ_lp.mul' hg_vol)

lemma memLp_mul_bounded_smooth {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (g : Lp ℝ q (weightedMeasure d)) {c : Space d → ℝ}
    (hc : Continuous c) (hcs : HasCompactSupport c) :
    MemLp (fun x => c x * g x) q (weightedMeasure d) := by
  obtain ⟨M, hM⟩ := hcs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  have hc_bdd : ∀ x, ‖c x‖ ≤ max M 0 := fun x => by
    by_cases hx : x ∈ tsupport c
    · exact (hM x hx).trans (le_max_left M 0)
    · have h0 : c x = 0 := by by_contra hne; exact hx (subset_tsupport c hne)
      simp [h0]
  have hmeas : AEStronglyMeasurable (fun x => c x * g x) (weightedMeasure d) :=
    hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  refine ((Lp.memLp g).norm.const_mul (max M 0)).mono' hmeas ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hc_bdd x) (norm_nonneg _)

noncomputable def mulSmoothCompList {d k : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {χ : Space d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcs : HasCompactSupport χ)
    (u : WeightedSobolev d k q) (m : Fin (k + 1)) (α : Fin m.1 → Fin d) :
    (L : List (LeibnizTerm d m.1)) → (∀ t ∈ L, t ∈ leibnizTerms d m.1 α χ) →
    Lp ℝ q (weightedMeasure d)
  | [], _ => 0
  | t :: L, hL =>
      (memLp_mul_bounded_smooth (sobolevDeriv u ⟨t.1.1, lt_of_lt_of_le t.1.2 m.2⟩ t.2.2)
        (leibnizTerms_smooth_support m.1 α hχ hcs t (hL t (by simp))).1.continuous
        (leibnizTerms_smooth_support m.1 α hχ hcs t (hL t (by simp))).2.1).toLp
        (fun x => t.2.1 x * sobolevDeriv u ⟨t.1.1, lt_of_lt_of_le t.1.2 m.2⟩ t.2.2 x) +
      mulSmoothCompList hχ hcs u m α L (fun s hs => hL s (by simp [hs]))

lemma mulSmoothCompList_ae {d k : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {χ : Space d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcs : HasCompactSupport χ)
    (u : WeightedSobolev d k q) (m : Fin (k + 1)) (α : Fin m.1 → Fin d) :
    ∀ (L : List (LeibnizTerm d m.1)) (hL : ∀ t ∈ L, t ∈ leibnizTerms d m.1 α χ),
      (mulSmoothCompList hχ hcs u m α L hL : Space d → ℝ) =ᵐ[volume]
        fun x => (L.map fun t =>
          t.2.1 x * sobolevDeriv u ⟨t.1.1, lt_of_lt_of_le t.1.2 m.2⟩ t.2.2 x).sum
  | [], _ =>
      (volume_ac_weightedMeasure d).ae_le (Lp.coeFn_zero ℝ q (weightedMeasure d))
  | t :: L, hL => by
      have h1 := (volume_ac_weightedMeasure d).ae_le (MemLp.coeFn_toLp
        (memLp_mul_bounded_smooth (sobolevDeriv u ⟨t.1.1, lt_of_lt_of_le t.1.2 m.2⟩ t.2.2)
          (leibnizTerms_smooth_support m.1 α hχ hcs t (hL t (by simp))).1.continuous
          (leibnizTerms_smooth_support m.1 α hχ hcs t (hL t (by simp))).2.1))
      have ih := mulSmoothCompList_ae hχ hcs u m α L (fun s hs => hL s (by simp [hs]))
      have hadd := (volume_ac_weightedMeasure d).ae_le
        (Lp.coeFn_add
          ((memLp_mul_bounded_smooth (sobolevDeriv u ⟨t.1.1, lt_of_lt_of_le t.1.2 m.2⟩ t.2.2)
            (leibnizTerms_smooth_support m.1 α hχ hcs t (hL t (by simp))).1.continuous
            (leibnizTerms_smooth_support m.1 α hχ hcs t (hL t (by simp))).2.1).toLp
            (fun x => t.2.1 x * sobolevDeriv u ⟨t.1.1, lt_of_lt_of_le t.1.2 m.2⟩ t.2.2 x))
          (mulSmoothCompList hχ hcs u m α L (fun s hs => hL s (by simp [hs]))))
      dsimp only [mulSmoothCompList]
      filter_upwards [hadd, h1, ih] with x ha h1x h2x
      simp only [List.map_cons, List.sum_cons]
      rw [ha, Pi.add_apply, h1x, h2x]

/-- Multiplication of a weighted Sobolev function by a smooth compactly supported cutoff chi. -/
noncomputable def mulSmooth {d k : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {χ : Space d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcs : HasCompactSupport χ)
    (u : WeightedSobolev d k q) : WeightedSobolev d k q :=
  let comp : ∀ (m : Fin (k + 1)) (α : Fin m.1 → Fin d), Lp ℝ q (weightedMeasure d) :=
    fun m α => mulSmoothCompList hχ hcs u m α (leibnizTerms d m.1 α χ) fun _ h => h
  ⟨WithLp.toLp ⊤ (fun i : JetIdx d k => comp i.1 i.2), by
    intro m α φ hφ hcsφ
    have hcomp_ae : ∀ (m' : Fin (k + 1)) (β : Fin m'.1 → Fin d),
        (comp m' β : Space d → ℝ) =ᵐ[volume]
          fun x => ((leibnizTerms d m'.1 β χ).map fun t =>
            t.2.1 x * sobolevDeriv u ⟨t.1.1, lt_of_lt_of_le t.1.2 m'.2⟩ t.2.2 x).sum :=
      fun m' β => mulSmoothCompList_ae hχ hcs u m' β (leibnizTerms d m'.1 β χ) fun _ h => h
    have h0_ae : (comp ⟨0, Nat.zero_lt_succ k⟩ Fin.elim0 : Space d → ℝ) =ᵐ[volume]
        fun x => χ x * sobolevVal u x := by
      refine (hcomp_ae ⟨0, Nat.zero_lt_succ k⟩ Fin.elim0).mono fun x hx => ?_
      simpa [leibnizTerms, sobolevVal, sobolevDeriv] using hx
    have hL_ae : (fun x => comp ⟨0, Nat.zero_lt_succ k⟩ Fin.elim0 x * partialDeriv d m.1 α φ x) =ᵐ[volume]
        fun x => ((leibnizTerms d m.1 α χ).map fun t =>
          (-1 : ℝ) ^ (m.1 - t.1.1) *
            (sobolevVal u x * partialDeriv d t.1.1 t.2.2 (fun y => t.2.1 y * φ y) x)).sum := by
      filter_upwards [h0_ae] with x hx
      rw [hx]
      have hid := leibnizTerms_identity m.1 α hχ hφ x
      have h1 : χ x * sobolevVal u x * partialDeriv d m.1 α φ x =
          sobolevVal u x * (χ x * partialDeriv d m.1 α φ x) := by ring
      rw [h1, hid]
      have hmul_sum : ∀ (a : ℝ) (L : List ℝ), a * L.sum = (L.map fun b => a * b).sum := by
        intro a L; induction L with
        | nil => simp
        | cons b L ih => simp [ih, mul_add]
      rw [hmul_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_def]; ring
    have hR_ae : (fun x => comp m α x * φ x) =ᵐ[volume]
        fun x => ((leibnizTerms d m.1 α χ).map fun t =>
          sobolevDeriv u ⟨t.1.1, lt_of_lt_of_le t.1.2 m.2⟩ t.2.2 x * (t.2.1 x * φ x)).sum := by
      filter_upwards [hcomp_ae m α] with x hx
      rw [hx]
      have hmul_sum : ∀ (a : ℝ) (L : List ℝ), L.sum * a = (L.map fun b => b * a).sum := by
        intro a L; induction L with
        | nil => simp
        | cons b L ih => simp [ih, add_mul]
      rw [hmul_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_def]; ring
    have hint_list : ∀ (L : List (Space d → ℝ)), (∀ f ∈ L, Integrable f volume) →
        ∫ x, (L.map fun f => f x).sum = (L.map fun f => ∫ x, f x).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons f L ih =>
          have hf : Integrable f volume := hL f (by simp)
          have hL' : ∀ g ∈ L, Integrable g volume := fun g hg => hL g (by simp [hg])
          have hsum_int : Integrable (fun x => (L.map fun g => g x).sum) volume := by
            clear ih hL hf
            induction L with
            | nil => simp
            | cons g L' ih' =>
                simp only [List.map_cons, List.sum_cons]
                exact (hL' g (by simp)).add (ih' fun h hh => hL' h (by simp [hh]))
          simp only [List.map_cons, List.sum_cons]
          rw [integral_add hf hsum_int, ih hL']
    change ∫ x, comp ⟨0, Nat.zero_lt_succ k⟩ Fin.elim0 x * partialDeriv d m.1 α φ x =
      (-1 : ℝ) ^ m.1 * ∫ x, comp m α x * φ x
    rw [integral_congr_ae hL_ae, integral_congr_ae hR_ae]
    let L₁ : List (Space d → ℝ) := (leibnizTerms d m.1 α χ).map fun t =>
      fun x => (-1 : ℝ) ^ (m.1 - t.1.1) *
        (sobolevVal u x * partialDeriv d t.1.1 t.2.2 (fun y => t.2.1 y * φ y) x)
    let L₂ : List (Space d → ℝ) := (leibnizTerms d m.1 α χ).map fun t =>
      fun x => sobolevDeriv u ⟨t.1.1, lt_of_lt_of_le t.1.2 m.2⟩ t.2.2 x * (t.2.1 x * φ x)
    have hEq1 : (fun x => ((leibnizTerms d m.1 α χ).map fun t =>
        (-1 : ℝ) ^ (m.1 - t.1.1) *
          (sobolevVal u x * partialDeriv d t.1.1 t.2.2 (fun y => t.2.1 y * φ y) x)).sum) =
        fun x => (L₁.map fun f => f x).sum := by funext x; simp [L₁, Function.comp_def]
    have hEq2 : (fun x => ((leibnizTerms d m.1 α χ).map fun t =>
        sobolevDeriv u ⟨t.1.1, lt_of_lt_of_le t.1.2 m.2⟩ t.2.2 x * (t.2.1 x * φ x)).sum) =
        fun x => (L₂.map fun f => f x).sum := by funext x; simp [L₂, Function.comp_def]
    rw [hEq1, hEq2, hint_list L₁, hint_list L₂]
    · have hmul_sum : ∀ (a : ℝ) (L : List ℝ), a * L.sum = (L.map fun b => a * b).sum := by
        intro a L; induction L with
        | nil => simp
        | cons b L ih => simp [ih, mul_add]
      rw [hmul_sum]
      simp only [L₁, L₂, List.map_map]
      congr 1
      refine List.map_congr_left fun t ht => ?_
      dsimp only [Function.comp_def]
      obtain ⟨ht_cd, ht_cs, _, _, _, _, _⟩ := leibnizTerms_smooth_support m.1 α hχ hcs t ht
      rw [integral_const_mul]
      have hweak := u.2 ⟨t.1.1, lt_of_lt_of_le t.1.2 m.2⟩ t.2.2 (fun y => t.2.1 y * φ y)
        (ht_cd.mul hφ) ht_cs.mul_right
      change (-1 : ℝ) ^ (m.1 - t.1.1) *
          ∫ x, sobolevVal u x * partialDeriv d t.1.1 t.2.2 (fun y => t.2.1 y * φ y) x =
        (-1 : ℝ) ^ m.1 *
          ∫ x, sobolevDeriv u ⟨t.1.1, lt_of_lt_of_le t.1.2 m.2⟩ t.2.2 x * (t.2.1 x * φ x)
      rw [show ∫ x, sobolevVal u x * partialDeriv d t.1.1 t.2.2 (fun y => t.2.1 y * φ y) x =
          (-1 : ℝ) ^ t.1.1 *
            ∫ x, sobolevDeriv u ⟨t.1.1, lt_of_lt_of_le t.1.2 m.2⟩ t.2.2 x * (t.2.1 x * φ x)
          from hweak]
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ t.1.2)]
    · intro f hf
      simp only [L₂, List.mem_map] at hf
      obtain ⟨t, ht, rfl⟩ := hf
      obtain ⟨ht_cd, ht_cs, _, _, _, _, _⟩ := leibnizTerms_smooth_support m.1 α hχ hcs t ht
      exact integrable_lp_mul_smooth_volume _ (ht_cd.continuous.mul hφ.continuous) ht_cs.mul_right
    · intro f hf
      simp only [L₁, List.mem_map] at hf
      obtain ⟨t, ht, rfl⟩ := hf
      obtain ⟨ht_cd, ht_cs, _, _, _, _, _⟩ := leibnizTerms_smooth_support m.1 α hχ hcs t ht
      obtain ⟨hD_cd, hD_cs⟩ :=
        partialDeriv_contDiff_hasCompactSupport t.1.1 t.2.2 (ht_cd.mul hφ) ht_cs.mul_right
      exact (integrable_lp_mul_smooth_volume _ hD_cd.continuous hD_cs).const_mul _⟩

lemma mulSmooth_sobolevVal_ae {d k : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {χ : Space d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcs : HasCompactSupport χ)
    (u : WeightedSobolev d k q) :
    (sobolevVal (mulSmooth hχ hcs u) : Space d → ℝ) =ᵐ[volume] fun x => χ x * sobolevVal u x := by
  dsimp only [sobolevVal, sobolevDeriv, mulSmooth]
  refine (mulSmoothCompList_ae hχ hcs u ⟨0, Nat.zero_lt_succ k⟩ Fin.elim0 _ fun _ h => h).mono
    fun x hx => ?_
  simpa [leibnizTerms, sobolevVal, sobolevDeriv] using hx

lemma mulSmooth_deriv_ae {d k : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {χ : Space d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcs : HasCompactSupport χ)
    (u : WeightedSobolev d k q) (m : Fin (k + 1)) (α : Fin m.1 → Fin d) :
    (sobolevDeriv (mulSmooth hχ hcs u) m α : Space d → ℝ) =ᵐ[volume]
      fun x => ((leibnizTerms d m.1 α χ).map fun t =>
        t.2.1 x * sobolevDeriv u ⟨t.1.1, lt_of_lt_of_le t.1.2 m.2⟩ t.2.2 x).sum :=
  mulSmoothCompList_ae hχ hcs u m α (leibnizTerms d m.1 α χ) fun _ h => h

lemma mulSmooth_deriv_bound {d k : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {χ : Space d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcs : HasCompactSupport χ)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ (j : Fin (k + 1)) (δ : Fin j.1 → Fin d) (x : Space d), |partialDeriv d j.1 δ χ x| ≤ M)
    (u : WeightedSobolev d k q) (m : Fin (k + 1)) (α : Fin m.1 → Fin d) :
    eLpNorm (fun x => sobolevDeriv (mulSmooth hχ hcs u) m α x) q volume ≤
      ENNReal.ofReal ((2 ^ m.1 : ℝ) * M) *
        (Finset.univ.sup fun i : JetIdx d k =>
          eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q (volume.restrict (tsupport χ))) := by
  have hlen : ∀ (n : ℕ) (β : Fin n → Fin d) (g : Space d → ℝ),
      (leibnizTerms d n β g).length = 2 ^ n := by
    intro n
    induction n with
    | zero => intro _ _; simp [leibnizTerms]
    | succ n ih => intro β g; simp [leibnizTerms, ih, pow_succ]; ring
  set S : ℝ≥0∞ := Finset.univ.sup fun i : JetIdx d k =>
    eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q (volume.restrict (tsupport χ))
  have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
  have hL_meas_aux : ∀ (L : List (LeibnizTerm d m.1)),
      (∀ t ∈ L, t ∈ leibnizTerms d m.1 α χ) →
      AEStronglyMeasurable
        (fun x => (L.map fun s =>
          s.2.1 x * sobolevDeriv u ⟨s.1.1, lt_of_lt_of_le s.1.2 m.2⟩ s.2.2 x).sum) volume := by
    intro L
    induction L with
    | nil => intro _; simpa using aestronglyMeasurable_const
    | cons s L ih =>
        intro hL
        have hs := hL s (by simp)
        have hs_cd := (leibnizTerms_smooth_support m.1 α hχ hcs s hs).1
        have hs_m : AEStronglyMeasurable
            (fun x => s.2.1 x * sobolevDeriv u ⟨s.1.1, lt_of_lt_of_le s.1.2 m.2⟩ s.2.2 x) volume :=
          hs_cd.continuous.aestronglyMeasurable.mul
            ((Lp.aestronglyMeasurable _).mono_ac (volume_ac_weightedMeasure d))
        simp only [List.map_cons, List.sum_cons]
        exact hs_m.add (ih fun r hr => hL r (by simp [hr]))
  have hlist_eLp : ∀ (L : List (LeibnizTerm d m.1)),
      (∀ t ∈ L, t ∈ leibnizTerms d m.1 α χ) →
      eLpNorm (fun x => (L.map fun t =>
        t.2.1 x * sobolevDeriv u ⟨t.1.1, lt_of_lt_of_le t.1.2 m.2⟩ t.2.2 x).sum) q volume ≤
      (L.length : ℝ≥0∞) * (ENNReal.ofReal M * S) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons t L ih =>
        intro hL
        have ht := hL t (by simp)
        obtain ⟨ht_cd, _, hsupp, j, hj, δ, hEq⟩ := leibnizTerms_smooth_support m.1 α hχ hcs t ht
        have h1_meas : AEStronglyMeasurable
            (fun x => t.2.1 x * sobolevDeriv u ⟨t.1.1, lt_of_lt_of_le t.1.2 m.2⟩ t.2.2 x) volume :=
          ht_cd.continuous.aestronglyMeasurable.mul
            ((Lp.aestronglyMeasurable _).mono_ac (volume_ac_weightedMeasure d))
        have hL_meas := hL_meas_aux L fun r hr => hL r (by simp [hr])
        have hterm : eLpNorm
            (fun x => t.2.1 x * sobolevDeriv u ⟨t.1.1, lt_of_lt_of_le t.1.2 m.2⟩ t.2.2 x) q volume ≤
            ENNReal.ofReal M * S := by
          have hsupp_sub : Function.support
              (fun x => t.2.1 x * sobolevDeriv u ⟨t.1.1, lt_of_lt_of_le t.1.2 m.2⟩ t.2.2 x) ⊆
              tsupport χ := by
            intro x hx
            simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hx
            exact hsupp (subset_tsupport _ hx.1)
          rw [← eLpNorm_restrict_eq_of_support_subset hsupp_sub]
          let idx : JetIdx d k := ⟨⟨t.1.1, lt_of_lt_of_le t.1.2 m.2⟩, t.2.2⟩
          have hae : ∀ x, ‖t.2.1 x * sobolevDeriv u idx.1 idx.2 x‖ₑ ≤
              ‖M • sobolevDeriv u idx.1 idx.2 x‖ₑ := by
            intro x
            rw [enorm_mul, smul_eq_mul, enorm_mul]
            refine mul_le_mul_of_nonneg_right ?_ bot_le
            rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_of_nonneg hM_nn, hEq]
            exact ENNReal.ofReal_le_ofReal (hM ⟨j, lt_of_le_of_lt hj m.2⟩ δ x)
          calc eLpNorm (fun x => t.2.1 x * sobolevDeriv u idx.1 idx.2 x)
                q (volume.restrict (tsupport χ))
              ≤ eLpNorm (M • fun x => sobolevDeriv u idx.1 idx.2 x)
                  q (volume.restrict (tsupport χ)) := eLpNorm_mono_enorm hae
            _ = ENNReal.ofReal M *
                  eLpNorm (fun x => sobolevDeriv u idx.1 idx.2 x)
                    q (volume.restrict (tsupport χ)) := by
                rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM_nn]
            _ ≤ ENNReal.ofReal M * S :=
                mul_le_mul_of_nonneg_left
                  (Finset.le_sup (f := fun i : JetIdx d k =>
                    eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q (volume.restrict (tsupport χ)))
                    (Finset.mem_univ idx)) bot_le
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        calc eLpNorm (fun x => t.2.1 x * sobolevDeriv u ⟨t.1.1, lt_of_lt_of_le t.1.2 m.2⟩ t.2.2 x +
              (L.map fun s => s.2.1 x * sobolevDeriv u ⟨s.1.1, lt_of_lt_of_le s.1.2 m.2⟩ s.2.2 x).sum)
              q volume
            ≤ eLpNorm (fun x => t.2.1 x * sobolevDeriv u ⟨t.1.1, lt_of_lt_of_le t.1.2 m.2⟩ t.2.2 x) q volume +
              eLpNorm (fun x => (L.map fun s =>
                s.2.1 x * sobolevDeriv u ⟨s.1.1, lt_of_lt_of_le s.1.2 m.2⟩ s.2.2 x).sum) q volume :=
              eLpNorm_add_le h1_meas hL_meas hq1
          _ ≤ ENNReal.ofReal M * S + (L.length : ℝ≥0∞) * (ENNReal.ofReal M * S) :=
              add_le_add hterm (ih fun s hs => hL s (by simp [hs]))
          _ = ((L.length : ℝ≥0∞) + 1) * (ENNReal.ofReal M * S) := by ring
  rw [eLpNorm_congr_ae (mulSmooth_deriv_ae hχ hcs u m α)]
  calc eLpNorm (fun x => ((leibnizTerms d m.1 α χ).map fun t =>
        t.2.1 x * sobolevDeriv u ⟨t.1.1, lt_of_lt_of_le t.1.2 m.2⟩ t.2.2 x).sum) q volume
      ≤ ((leibnizTerms d m.1 α χ).length : ℝ≥0∞) * (ENNReal.ofReal M * S) :=
        hlist_eLp _ fun _ h => h
    _ = ENNReal.ofReal ((2 ^ m.1 : ℝ) * M) * S := by
        rw [hlen, ENNReal.ofReal_mul (by positivity), mul_assoc]
        congr 1
        simp [ENNReal.ofReal_pow]

/-! ### Mollification commutation and Young inequality -/

lemma partialDeriv_convolution_left {d : ℕ} :
    ∀ (m : ℕ) (α : Fin m → Fin d) {ρ g : Space d → ℝ},
      ContDiff ℝ ∞ ρ → HasCompactSupport ρ → LocallyIntegrable g volume →
      partialDeriv d m α (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) =
        (partialDeriv d m α ρ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  | 0, _, _, _, _, _, _ => rfl
  | m + 1, α, ρ, g, hρ, hcs, hg => by
      have ih := partialDeriv_convolution_left m (fun j => α j.succ) hρ hcs hg
      obtain ⟨hDρ_cd, hDρ_cs⟩ :=
        partialDeriv_contDiff_hasCompactSupport m (fun j => α j.succ) hρ hcs
      funext x
      simp only [partialDeriv]
      rw [ih]
      have hfd := hDρ_cs.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (hDρ_cd.of_le (by exact_mod_cast le_top)) hg x
      rw [hfd.fderiv]
      set v := EuclideanSpace.single (α 0) (1 : ℝ)
      let evalV : (Space d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
      have hint : Integrable (fun t =>
          ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Space d))
            (fderiv ℝ (partialDeriv d m (fun j => α j.succ) ρ) t) (g (x - t))) volume :=
        (hDρ_cs.fderiv ℝ).convolutionExists_left _ (hDρ_cd.continuous_fderiv (by simp)) hg x
      have hcomm := evalV.integral_comp_comm hint
      change evalV (∫ t, ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Space d))
          (fderiv ℝ (partialDeriv d m (fun j => α j.succ) ρ) t) (g (x - t))) =
        ∫ t, (fderiv ℝ (partialDeriv d m (fun j => α j.succ) ρ) t v) * g (x - t)
      rw [← hcomm]
      congr 1

lemma partialDeriv_comp_sub_left {d : ℕ} :
    ∀ (m : ℕ) (α : Fin m → Fin d) {ρ : Space d → ℝ},
      ContDiff ℝ ∞ ρ → ∀ x y : Space d,
      partialDeriv d m α (fun t => ρ (x - t)) y = (-1 : ℝ) ^ m * partialDeriv d m α ρ (x - y)
  | 0, _, _, _, _, _ => by simp [partialDeriv]
  | m + 1, α, ρ, hρ, x, y => by
      have ih : partialDeriv d m (fun j => α j.succ) (fun t => ρ (x - t)) =
          fun t => (-1 : ℝ) ^ m * partialDeriv d m (fun j => α j.succ) ρ (x - t) := by
        funext t
        exact partialDeriv_comp_sub_left m (fun j => α j.succ) hρ x t
      simp only [partialDeriv]
      rw [ih]
      have hDρ := partialDeriv_contDiff m (fun j => α j.succ) hρ
      have hd1 : HasFDerivAt (fun t => partialDeriv d m (fun j => α j.succ) ρ (x - t))
          ((fderiv ℝ (partialDeriv d m (fun j => α j.succ) ρ) (x - y)).comp
            (-ContinuousLinearMap.id ℝ (Space d))) y :=
        ((hDρ.differentiable (by simp)).differentiableAt (x := x - y)).hasFDerivAt.comp y
          ((hasFDerivAt_const x y).sub (hasFDerivAt_id y) |>.congr_fderiv (by ext z; simp))
      have hd2 := hd1.const_mul ((-1 : ℝ) ^ m)
      rw [hd2.fderiv]
      simp [pow_succ, mul_comm]

lemma partialDeriv_mollify_weak {d k : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {ρ : Space d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hcs : HasCompactSupport ρ)
    (u : WeightedSobolev d k q) (m : Fin (k + 1)) (α : Fin m.1 → Fin d) :
    partialDeriv d m.1 α (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun x => sobolevVal u x)) =
      ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun x => sobolevDeriv u m α x) := by
  rw [partialDeriv_convolution_left m.1 α hρ hcs (lp_locallyIntegrable_volume (sobolevVal u))]
  funext x
  rw [convolution_eq_swap, convolution_eq_swap]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  let ψ : Space d → ℝ := fun t => ρ (x - t)
  have hψ_cd : ContDiff ℝ ∞ ψ := hρ.comp (contDiff_const.sub contDiff_id)
  have hψ_cs : HasCompactSupport ψ := by
    obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : Space d)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x R) fun t ht => ?_
    have hmem : x - t ∈ tsupport ρ := subset_tsupport ρ ht
    have hball := hR hmem
    rw [mem_closedBall_zero_iff] at hball
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hball
  have hweak := u.2 m α ψ hψ_cd hψ_cs
  have hpt : ∀ t, partialDeriv d m.1 α ρ (x - t) * sobolevVal u t =
      (-1 : ℝ) ^ m.1 * (sobolevVal u t * partialDeriv d m.1 α ψ t) := by
    intro t
    have hsub := partialDeriv_comp_sub_left m.1 α hρ x t
    change partialDeriv d m.1 α ρ (x - t) * sobolevVal u t =
      (-1 : ℝ) ^ m.1 * (sobolevVal u t * partialDeriv d m.1 α (fun s => ρ (x - s)) t)
    rw [hsub]
    have hsq : (-1 : ℝ) ^ m.1 * (-1 : ℝ) ^ m.1 = 1 := by
      rw [← mul_pow]; simp
    calc partialDeriv d m.1 α ρ (x - t) * sobolevVal u t
        = 1 * (partialDeriv d m.1 α ρ (x - t) * sobolevVal u t) := (one_mul _).symm
      _ = ((-1 : ℝ) ^ m.1 * (-1 : ℝ) ^ m.1) * (partialDeriv d m.1 α ρ (x - t) * sobolevVal u t) := by
          rw [hsq]
      _ = (-1 : ℝ) ^ m.1 * (sobolevVal u t * ((-1 : ℝ) ^ m.1 * partialDeriv d m.1 α ρ (x - t))) := by
          ring
  simp_rw [hpt]
  rw [integral_const_mul]
  change (-1 : ℝ) ^ m.1 * ∫ t, sobolevVal u t * partialDeriv d m.1 α ψ t =
    ∫ t, ρ (x - t) * sobolevDeriv u m α t
  rw [show ∫ t, sobolevVal u t * partialDeriv d m.1 α ψ t =
      (-1 : ℝ) ^ m.1 * ∫ t, sobolevDeriv u m α t * ψ t from hweak]
  rw [← mul_assoc, ← mul_pow]
  simp [ψ, mul_comm]

lemma eLpNorm_convolution_le_of_prob {d : ℕ} {ρ g : Space d → ℝ}
    (hρ_c : Continuous ρ) (hρ_cs : HasCompactSupport ρ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : ∫ x, ρ x = 1)
    (hg : LocallyIntegrable g volume) (s : ℝ≥0∞) [Fact (1 ≤ s)] :
    eLpNorm (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) s volume ≤ eLpNorm g s volume := by
  have hs1 : (1 : ℝ≥0∞) ≤ s := Fact.out
  have hρ_lint : ∫⁻ x, ENNReal.ofReal (ρ x) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hρ_c.integrable_of_hasCompactSupport hρ_cs)
      (Eventually.of_forall hρ_nn), hρ_int, ENNReal.ofReal_one]
  by_cases hs_top : s = ⊤
  · subst hs_top
    rw [eLpNorm_exponent_top, eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm,
      eLpNormEssSup_eq_essSup_enorm]
    by_cases htop : essSup (fun x => ‖g x‖ₑ) volume = ⊤
    · rw [htop]; exact le_top
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun x => ?_)
    have hbound_g : ∀ᵐ t ∂volume, ‖g (x - t)‖ₑ ≤ essSup (fun y => ‖g y‖ₑ) volume := by
      have hae : ∀ᵐ y ∂volume, ‖g y‖ₑ ≤ essSup (fun y => ‖g y‖ₑ) volume := ae_le_essSup
      have hmp : MeasurePreserving (fun t : Space d => x - t) volume volume :=
        Measure.measurePreserving_sub_left volume x
      exact hmp.quasiMeasurePreserving.ae hae
    have hnorm : ‖(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ₑ ≤
        ∫⁻ t, ENNReal.ofReal (ρ t) * ‖g (x - t)‖ₑ := by
      calc ‖∫ t, ρ t * g (x - t)‖ₑ
          ≤ ∫⁻ t, ‖ρ t * g (x - t)‖ₑ := enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ t, ENNReal.ofReal (ρ t) * ‖g (x - t)‖ₑ := by
            congr 1; funext t
            rw [enorm_mul, ← ofReal_norm, Real.norm_of_nonneg (hρ_nn t)]
    calc ‖(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ₑ
        ≤ ∫⁻ t, ENNReal.ofReal (ρ t) * ‖g (x - t)‖ₑ := hnorm
      _ ≤ ∫⁻ t, ENNReal.ofReal (ρ t) * essSup (fun y => ‖g y‖ₑ) volume :=
          lintegral_mono_ae (hbound_g.mono fun t ht => mul_le_mul_of_nonneg_left ht bot_le)
      _ = (∫⁻ t, ENNReal.ofReal (ρ t)) * essSup (fun y => ‖g y‖ₑ) volume :=
          lintegral_mul_const _ (hρ_c.measurable.ennreal_ofReal)
      _ = essSup (fun y => ‖g y‖ₑ) volume := by rw [hρ_lint, one_mul]
  · have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs1).ne'
    have hs_pos : 0 < s.toReal := ENNReal.toReal_pos hs0 hs_top
    have hs_ge1 : 1 ≤ s.toReal := by simpa using ENNReal.toReal_mono hs_top hs1
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hs0 hs_top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hs0 hs_top]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have hpt : ∀ x, ‖(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ₑ ^ s.toReal ≤
        ∫⁻ t, ENNReal.ofReal (ρ t) * ‖g (x - t)‖ₑ ^ s.toReal := by
      intro x
      have h1 : ‖(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ₑ ≤
          ∫⁻ t, ENNReal.ofReal (ρ t) * ‖g (x - t)‖ₑ := by
        calc ‖∫ t, ρ t * g (x - t)‖ₑ
            ≤ ∫⁻ t, ‖ρ t * g (x - t)‖ₑ := enorm_integral_le_lintegral_enorm _
          _ = ∫⁻ t, ENNReal.ofReal (ρ t) * ‖g (x - t)‖ₑ := by
              congr 1; funext t
              rw [enorm_mul, ← ofReal_norm, Real.norm_of_nonneg (hρ_nn t)]
      by_cases hs1_eq : s.toReal = 1
      · simp only [hs1_eq, ENNReal.rpow_one]; exact h1
      have hs_gt1 : 1 < s.toReal := lt_of_le_of_ne hs_ge1 (Ne.symm hs1_eq)
      let s' : ℝ := Real.conjExponent s.toReal
      have hconj : Real.HolderConjugate s.toReal s' := .conjExponent hs_gt1
      have hs'_pos : 0 < s' := hconj.symm.pos
      have hsplit : ∀ t, ENNReal.ofReal (ρ t) * ‖g (x - t)‖ₑ =
          (ENNReal.ofReal (ρ t) ^ (1 / s')) * (ENNReal.ofReal (ρ t) ^ (1 / s.toReal) * ‖g (x - t)‖ₑ) := by
        intro t
        rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
          one_div, one_div, add_comm, hconj.inv_add_inv_eq_one, ENNReal.rpow_one]
      have hmeas1 : AEMeasurable (fun t => ENNReal.ofReal (ρ t) ^ (1 / s')) volume :=
        (hρ_c.measurable.ennreal_ofReal.pow_const _).aemeasurable
      have hmeas2 : AEMeasurable (fun t => ENNReal.ofReal (ρ t) ^ (1 / s.toReal) * ‖g (x - t)‖ₑ) volume := by
        have hmp : MeasurePreserving (fun t : Space d => x - t) volume volume :=
          Measure.measurePreserving_sub_left volume x
        exact (hρ_c.measurable.ennreal_ofReal.pow_const _).aemeasurable.mul
          (hg.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)
      have hhold : ∫⁻ t, ENNReal.ofReal (ρ t) * ‖g (x - t)‖ₑ ≤
          (∫⁻ t, (ENNReal.ofReal (ρ t) ^ (1 / s')) ^ s') ^ (1 / s') *
          (∫⁻ t, (ENNReal.ofReal (ρ t) ^ (1 / s.toReal) * ‖g (x - t)‖ₑ) ^ s.toReal) ^ (1 / s.toReal) := by
        simp_rw [hsplit]
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj.symm hmeas1 hmeas2
      have hterm1 : (∫⁻ t, (ENNReal.ofReal (ρ t) ^ (1 / s')) ^ s') ^ (1 / s') = 1 := by
        have hEq : (fun t => (ENNReal.ofReal (ρ t) ^ (1 / s')) ^ s') = fun t => ENNReal.ofReal (ρ t) := by
          funext t
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hs'_pos.ne', ENNReal.rpow_one]
        rw [hEq, hρ_lint, ENNReal.one_rpow]
      have hterm2 : (fun t => (ENNReal.ofReal (ρ t) ^ (1 / s.toReal) * ‖g (x - t)‖ₑ) ^ s.toReal) =
          fun t => ENNReal.ofReal (ρ t) * ‖g (x - t)‖ₑ ^ s.toReal := by
        funext t
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hs_pos.ne', ENNReal.rpow_one]
      rw [hterm1, one_mul, hterm2] at hhold
      have hle := h1.trans hhold
      have hpow := ENNReal.rpow_le_rpow hle hs_pos.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hs_pos.ne', ENNReal.rpow_one] at hpow
    calc ∫⁻ x, ‖(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ₑ ^ s.toReal
        ≤ ∫⁻ x, ∫⁻ t, ENNReal.ofReal (ρ t) * ‖g (x - t)‖ₑ ^ s.toReal := lintegral_mono hpt
      _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (ρ t) * ‖g (x - t)‖ₑ ^ s.toReal := by
          refine lintegral_lintegral_swap ?_
          have hg' : AEMeasurable (fun p : Space d × Space d => ‖g (p.1 - p.2)‖ₑ ^ s.toReal)
              (volume.prod volume) := by
            have hmp : MeasurePreserving (fun p : Space d × Space d => (p.1 - p.2, p.2))
                (volume.prod volume) (volume.prod volume) :=
              MeasureTheory.measurePreserving_sub_prod volume volume
            have h1 : AEMeasurable (fun p : Space d × Space d => ‖g p.1‖ₑ ^ s.toReal)
                (volume.prod volume) :=
              (hg.aestronglyMeasurable.enorm.pow_const _).comp_quasiMeasurePreserving
                Measure.quasiMeasurePreserving_fst
            exact h1.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
          exact ((hρ_c.measurable.ennreal_ofReal).comp measurable_snd).aemeasurable.mul hg'
      _ = ∫⁻ t, ENNReal.ofReal (ρ t) * ∫⁻ x, ‖g (x - t)‖ₑ ^ s.toReal := by
          congr 1; funext t; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ∫⁻ t, ENNReal.ofReal (ρ t) * ∫⁻ x, ‖g x‖ₑ ^ s.toReal := by
          congr 1; funext t; rw [lintegral_sub_right_eq_self (fun x => ‖g x‖ₑ ^ s.toReal) t]
      _ = (∫⁻ t, ENNReal.ofReal (ρ t)) * ∫⁻ x, ‖g x‖ₑ ^ s.toReal :=
          lintegral_mul_const _ hρ_c.measurable.ennreal_ofReal
      _ = ∫⁻ x, ‖g x‖ₑ ^ s.toReal := by rw [hρ_lint, one_mul]

lemma eLpNorm_sub_mollify_one_le {d : ℕ} {w : Space d → ℝ}
    (hw : ContDiff ℝ ∞ w) (φ : ContDiffBump (0 : Space d)) :
    eLpNorm (fun x => (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x - w x) 1 volume ≤
      ENNReal.ofReal φ.rOut * eLpNorm (fderiv ℝ w) 1 volume := by
  have hρ_nn : ∀ y, 0 ≤ φ.normed volume y := φ.nonneg_normed
  have hρ_int : ∫ y, φ.normed volume y = 1 := φ.integral_normed
  have hρ_lint : ∫⁻ y, ENNReal.ofReal (φ.normed volume y) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (φ.continuous_normed.integrable_of_hasCompactSupport φ.hasCompactSupport_normed)
      (Eventually.of_forall hρ_nn), hρ_int, ENNReal.ofReal_one]
  have hftc : ∀ x y : Space d,
      ‖w (x - y) - w x‖ ≤ ‖y‖ * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ w (x - t • y)‖ := by
    intro x y
    let γ : ℝ → ℝ := fun t => w (x - t • y)
    have hγ : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt γ (fderiv ℝ w (x - t • y) (-y)) t := by
      intro t _
      have h1 : HasFDerivAt w (fderiv ℝ w (x - t • y)) (x - t • y) :=
        (hw.differentiable (by simp)).differentiableAt.hasFDerivAt
      have h2 : HasDerivAt (fun s : ℝ => x - s • y) (-y) t := by
        simpa using ((hasDerivAt_id t).smul_const y).const_sub x
      simpa [γ, Function.comp_def] using h1.comp_hasDerivAt t h2
    have hcont_d : Continuous (fun t : ℝ => fderiv ℝ w (x - t • y) (-y)) :=
      ((hw.continuous_fderiv (by simp)).comp (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply
        continuous_const
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ (hcont_d.intervalIntegrable 0 1)
    have hsub : w (x - y) - w x = ∫ t in (0 : ℝ)..1, fderiv ℝ w (x - t • y) (-y) := by
      simpa [γ] using heq.symm
    rw [hsub]
    calc ‖∫ t in (0 : ℝ)..1, fderiv ℝ w (x - t • y) (-y)‖
        ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ w (x - t • y) (-y)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ w (x - t • y)‖ * ‖y‖ := by
          have hcont_rhs : Continuous (fun t : ℝ => ‖fderiv ℝ w (x - t • y)‖ * ‖y‖) :=
            (((hw.continuous_fderiv (by simp)).comp
              (continuous_const.sub (continuous_id.smul continuous_const))).norm).mul continuous_const
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont_d.norm.intervalIntegrable 0 1) (hcont_rhs.intervalIntegrable 0 1) fun t _ => ?_
          simpa using (fderiv ℝ w (x - t • y)).le_opNorm (-y)
      _ = ‖y‖ * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ w (x - t • y)‖ := by
          rw [intervalIntegral.integral_mul_const, mul_comm]
  have hpt : ∀ x, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x - w x‖ₑ ≤
      ENNReal.ofReal φ.rOut *
        ∫⁻ y, ENNReal.ofReal (φ.normed volume y) *
          ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - t • y)‖ₑ := by
    intro x
    have hdiff_eq : (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x - w x =
        ∫ y, φ.normed volume y * (w (x - y) - w x) := by
      have hint1 : Integrable (fun y => φ.normed volume y * w (x - y)) volume :=
        φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
          φ.continuous_normed hw.continuous.locallyIntegrable x
      have hint2 : Integrable (fun y => φ.normed volume y * w x) volume :=
        (φ.continuous_normed.integrable_of_hasCompactSupport φ.hasCompactSupport_normed).mul_const _
      calc (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x - w x
          = (∫ y, φ.normed volume y * w (x - y)) - (∫ y, φ.normed volume y) * w x := by
            rw [hρ_int, one_mul]; rfl
        _ = (∫ y, φ.normed volume y * w (x - y)) - ∫ y, φ.normed volume y * w x := by
            rw [integral_mul_const]
        _ = ∫ y, (φ.normed volume y * w (x - y) - φ.normed volume y * w x) :=
            (integral_sub hint1 hint2).symm
        _ = ∫ y, φ.normed volume y * (w (x - y) - w x) := by
            congr 1; funext y; ring
    rw [hdiff_eq]
    calc ‖∫ y, φ.normed volume y * (w (x - y) - w x)‖ₑ
        ≤ ∫⁻ y, ‖φ.normed volume y * (w (x - y) - w x)‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y, ENNReal.ofReal φ.rOut * (ENNReal.ofReal (φ.normed volume y) *
            ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - t • y)‖ₑ) := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ ball (0 : Space d) φ.rOut
          · have hy_norm : ‖y‖ ≤ φ.rOut := (mem_ball_zero_iff.mp hy).le
            rw [enorm_mul, ← ofReal_norm, Real.norm_of_nonneg (hρ_nn y)]
            have h1 : ‖w (x - y) - w x‖ₑ ≤ ENNReal.ofReal φ.rOut *
                ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - t • y)‖ₑ := by
              rw [← ofReal_norm]
              have hcont_fd : Continuous (fun t : ℝ => ‖fderiv ℝ w (x - t • y)‖) :=
                ((hw.continuous_fderiv (by simp)).comp
                  (continuous_const.sub (continuous_id.smul continuous_const))).norm
              have hint_eq : ∫ t in (0 : ℝ)..1, ‖fderiv ℝ w (x - t • y)‖ =
                  ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - t • y)‖ :=
                intervalIntegral.integral_of_le zero_le_one
              have hlint_eq : ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - t • y)‖) =
                  ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - t • y)‖ₑ := by
                rw [ofReal_integral_eq_lintegral_ofReal
                  (hcont_fd.integrableOn_Ioc) (Eventually.of_forall fun _ => norm_nonneg _)]
                congr 1; funext t; exact ofReal_norm _
              calc ENNReal.ofReal ‖w (x - y) - w x‖
                  ≤ ENNReal.ofReal (‖y‖ * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ w (x - t • y)‖) :=
                    ENNReal.ofReal_le_ofReal (hftc x y)
                _ ≤ ENNReal.ofReal (φ.rOut * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - t • y)‖) := by
                    rw [hint_eq]
                    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hy_norm
                      (setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _))
                _ = ENNReal.ofReal φ.rOut *
                      ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - t • y)‖) :=
                    ENNReal.ofReal_mul φ.rOut_pos.le
                _ = ENNReal.ofReal φ.rOut * ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - t • y)‖ₑ := by
                    rw [hlint_eq]
            calc ENNReal.ofReal (φ.normed volume y) * ‖w (x - y) - w x‖ₑ
                ≤ ENNReal.ofReal (φ.normed volume y) *
                    (ENNReal.ofReal φ.rOut * ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - t • y)‖ₑ) :=
                  mul_le_mul_of_nonneg_left h1 bot_le
              _ = ENNReal.ofReal φ.rOut * (ENNReal.ofReal (φ.normed volume y) *
                    ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - t • y)‖ₑ) := by ring
          · have h0 : φ.normed volume y = 0 := by
              by_contra hne
              have hmem : y ∈ Function.support (φ.normed volume) := hne
              rw [φ.support_normed_eq] at hmem
              exact hy hmem
            simp [h0]
      _ = ENNReal.ofReal φ.rOut * ∫⁻ y, ENNReal.ofReal (φ.normed volume y) *
            ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - t • y)‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_one_eq_lintegral_enorm]
  have hmeas_fd : Measurable (fun p : Space d × Space d × ℝ => ‖fderiv ℝ w (p.1 - p.2.2 • p.2.1)‖ₑ) :=
    ((hw.continuous_fderiv (by simp)).comp
      (continuous_fst.sub ((continuous_snd.comp continuous_snd).smul
        (continuous_fst.comp continuous_snd)))).measurable.enorm
  calc ∫⁻ x, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x - w x‖ₑ
      ≤ ∫⁻ x, ENNReal.ofReal φ.rOut * ∫⁻ y, ENNReal.ofReal (φ.normed volume y) *
          ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - t • y)‖ₑ := lintegral_mono hpt
    _ = ENNReal.ofReal φ.rOut * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (φ.normed volume y) *
          ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - t • y)‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal φ.rOut * ∫⁻ y, ∫⁻ x, ENNReal.ofReal (φ.normed volume y) *
          ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - t • y)‖ₑ := by
        congr 1
        refine lintegral_lintegral_swap ?_
        have hm1 : Measurable (fun p : Space d × Space d =>
            ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (p.1 - t • p.2)‖ₑ) :=
          Measurable.lintegral_prod_right' (f := fun p : (Space d × Space d) × ℝ =>
            ‖fderiv ℝ w (p.1.1 - p.2 • p.1.2)‖ₑ)
            (((hw.continuous_fderiv (by simp)).comp
              ((continuous_fst.comp continuous_fst).sub
                (continuous_snd.smul (continuous_snd.comp continuous_fst)))).measurable.enorm)
        exact ((φ.continuous_normed.measurable.ennreal_ofReal).comp measurable_snd).mul hm1 |>.aemeasurable
    _ = ENNReal.ofReal φ.rOut * ∫⁻ y, ENNReal.ofReal (φ.normed volume y) *
          ∫⁻ x, ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - t • y)‖ₑ := by
        congr 1; congr 1; funext y
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal φ.rOut * ∫⁻ y, ENNReal.ofReal (φ.normed volume y) *
          ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x, ‖fderiv ℝ w (x - t • y)‖ₑ := by
        congr 1; congr 1; funext y; congr 1
        refine lintegral_lintegral_swap ?_
        exact (((hw.continuous_fderiv (by simp)).comp
          (continuous_fst.sub (continuous_snd.smul continuous_const))).measurable.enorm).aemeasurable
    _ = ENNReal.ofReal φ.rOut * ∫⁻ y, ENNReal.ofReal (φ.normed volume y) *
          ∫⁻ _ in Ioc (0 : ℝ) 1, ∫⁻ x, ‖fderiv ℝ w x‖ₑ := by
        congr 1; congr 1; funext y; congr 1; congr 1; funext t
        exact lintegral_sub_right_eq_self (fun x => ‖fderiv ℝ w x‖ₑ) (t • y)
    _ = ENNReal.ofReal φ.rOut * ∫⁻ x, ‖fderiv ℝ w x‖ₑ := by
        simp only [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
        rw [lintegral_mul_const _ φ.continuous_normed.measurable.ennreal_ofReal, hρ_lint, one_mul]

lemma norm_sub_mollify_le_of_fderiv_top {d : ℕ} {w : Space d → ℝ}
    (hw : ContDiff ℝ ∞ w) (φ : ContDiffBump (0 : Space d))
    {M : ℝ} (hM : ∀ x, ‖fderiv ℝ w x‖ ≤ M) (x : Space d) :
    ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x - w x‖ ≤
      φ.rOut * max M 0 := by
  have h1 := φ.dist_normed_convolution_le (μ := volume) (g := w) (x₀ := x)
    (ε := φ.rOut * max M 0) hw.continuous.aestronglyMeasurable fun y hy => ?_
  · simpa [dist_eq_norm] using h1
  · rw [dist_eq_norm]
    have hmvt : ‖w y - w x‖ ≤ max M 0 * ‖y - x‖ := by
      apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
      · intro z _; exact (hw.differentiable (by simp)).differentiableAt
      · intro z _; exact (hM z).trans (le_max_left M 0)
      · exact convex_univ
      · trivial
      · trivial
    have hyx : ‖y - x‖ ≤ φ.rOut := by
      rw [mem_ball, dist_eq_norm] at hy; exact hy.le
    calc ‖w y - w x‖ ≤ max M 0 * ‖y - x‖ := hmvt
      _ ≤ max M 0 * φ.rOut := mul_le_mul_of_nonneg_left hyx (le_max_right M 0)
      _ = φ.rOut * max M 0 := mul_comm _ _

/-! ## Section 5: Smooth Compactly-Supported Sobolev and Morrey Inequalities -/

lemma norm_fderiv_le_sum_partialDeriv {d : ℕ} (u : Space d → ℝ) (x : Space d) :
    ‖fderiv ℝ u x‖ ≤ ∑ i : Fin d, |partialDeriv d 1 (fun _ => i) u x| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
  conv_lhs => rw [hv]
  rw [map_sum]
  calc ‖∑ i : Fin d, fderiv ℝ u x (v i • EuclideanSpace.single i 1)‖
      ≤ ∑ i : Fin d, ‖fderiv ℝ u x (v i • EuclideanSpace.single i 1)‖ := norm_sum_le _ _
    _ = ∑ i : Fin d, |v i| * |partialDeriv d 1 (fun _ => i) u x| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        rfl
    _ ≤ ∑ i : Fin d, ‖v‖ * |partialDeriv d 1 (fun _ => i) u x| := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    _ = (∑ i : Fin d, |partialDeriv d 1 (fun _ => i) u x|) * ‖v‖ := by
        rw [← Finset.mul_sum, mul_comm]

lemma eLpNorm_fderiv_le_sup_partialDeriv {d : ℕ} {u : Space d → ℝ} (hu : ContDiff ℝ ∞ u)
    (s : ℝ≥0∞) [Fact (1 ≤ s)] :
    eLpNorm (fderiv ℝ u) s volume ≤
      (d : ℝ≥0∞) * ⨆ i : Fin d, eLpNorm (partialDeriv d 1 (fun _ => i) u) s volume := by
  have hs1 : (1 : ℝ≥0∞) ≤ s := Fact.out
  have hmono : eLpNorm (fderiv ℝ u) s volume ≤
      eLpNorm (fun x => ∑ i : Fin d, |partialDeriv d 1 (fun _ => i) u x|) s volume := by
    refine eLpNorm_mono_enorm fun x => ?_
    rw [← ofReal_norm, ← ofReal_norm,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_fderiv_le_sum_partialDeriv u x)
  have hsum : eLpNorm (fun x => ∑ i : Fin d, |partialDeriv d 1 (fun _ => i) u x|) s volume ≤
      ∑ i : Fin d, eLpNorm (fun x => |partialDeriv d 1 (fun _ => i) u x|) s volume := by
    let f : Fin d → Space d → ℝ := fun i x => |partialDeriv d 1 (fun _ => i) u x|
    have hf : ∀ i ∈ (Finset.univ : Finset (Fin d)), AEStronglyMeasurable (f i) volume :=
      fun i _ => (partialDeriv_contDiff 1 (fun _ => i) hu).continuous.abs.aestronglyMeasurable
    have hfn : (fun x => ∑ i : Fin d, |partialDeriv d 1 (fun _ => i) u x|) = ∑ i : Fin d, f i := by
      funext x; simp [f]
    rw [hfn]
    exact eLpNorm_sum_le (s := (Finset.univ : Finset (Fin d))) (f := f) hf hs1
  calc eLpNorm (fderiv ℝ u) s volume
      ≤ ∑ i : Fin d, eLpNorm (fun x => |partialDeriv d 1 (fun _ => i) u x|) s volume := hmono.trans hsum
    _ = ∑ i : Fin d, eLpNorm (partialDeriv d 1 (fun _ => i) u) s volume := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [← Real.norm_eq_abs, eLpNorm_norm]
    _ ≤ ∑ _i : Fin d, ⨆ j : Fin d, eLpNorm (partialDeriv d 1 (fun _ => j) u) s volume :=
        Finset.sum_le_sum fun i _ =>
          le_iSup (fun j : Fin d => eLpNorm (partialDeriv d 1 (fun _ => j) u) s volume) i
    _ = (d : ℝ≥0∞) * ⨆ j : Fin d, eLpNorm (partialDeriv d 1 (fun _ => j) u) s volume := by
        simp

lemma lintegral_comp_smul_pos {d : ℕ} {t : ℝ} (ht : 0 < t)
    {f : Space d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z : Space d, f (t • z) = ENNReal.ofReal ((t ^ d)⁻¹) * ∫⁻ w : Space d, f w := by
  have hmap : Measure.map (fun z : Space d => t • z) volume =
      ENNReal.ofReal ((t ^ d)⁻¹) • (volume : Measure (Space d)) := by
    ext s hs
    rw [Measure.map_apply (measurable_const_smul t) hs, Measure.smul_apply, smul_eq_mul]
    have hpre : (fun z : Space d => t • z) ⁻¹' s = t⁻¹ • s := by
      ext z
      simp only [mem_preimage, mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero ht.ne'), inv_inv]
    rw [hpre, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr ht.le),
      finrank_euclideanSpace_fin, inv_pow]
  rw [← lintegral_map hf (measurable_const_smul t), hmap, lintegral_smul_measure, smul_eq_mul]

lemma dim_one_norm_le_eLpNorm_fderiv_one {u : Space 1 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hcsu : HasCompactSupport u) (x : Space 1) :
    ‖u x‖ₑ ≤ eLpNorm (fderiv ℝ u) 1 volume := by
  obtain ⟨R, hR⟩ := hcsu.isCompact.isBounded.subset_ball (0 : Space 1)
  let a : ℝ := -(max R 0 + ‖x‖ + 1)
  let e0 : Space 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let γ : ℝ → Space 1 := fun t => t • e0
  have hx_eq : x = γ (x 0) := by
    ext i
    fin_cases i
    simp [γ, e0]
  have ha_le : a ≤ x 0 := by
    have h1 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have h2 : -‖x‖ ≤ x 0 := (abs_le.mp h1).1
    linarith [le_max_right R 0]
  have hua : u (γ a) = 0 := by
    by_contra hne
    have hmem : γ a ∈ ball (0 : Space 1) R := hR (subset_tsupport u hne)
    rw [mem_ball_zero_iff] at hmem
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have hnorm : ‖γ a‖ = |a| := by simp [γ, norm_smul, he0_norm]
    rw [hnorm, abs_of_neg (by linarith [le_max_right R 0, norm_nonneg x])] at hmem
    linarith [le_max_left R 0, norm_nonneg x]
  have hdiff : ∀ t ∈ uIcc a (x 0),
      HasDerivAt (fun s : ℝ => u (γ s)) (fderiv ℝ u (γ t) e0) t := by
    intro t _
    have h1 : HasFDerivAt u (fderiv ℝ u (γ t)) (γ t) :=
      (hu.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt γ e0 t := by
      simpa using (hasDerivAt_id t).smul_const e0
    exact h1.comp_hasDerivAt t h2
  have hγ_cont : Continuous γ := continuous_id.smul continuous_const
  have hcont_d : Continuous (fun t : ℝ => fderiv ℝ u (γ t) e0) :=
    ((hu.continuous_fderiv (by simp)).comp hγ_cont).clm_apply continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff (hcont_d.intervalIntegrable a (x 0))
  have hux : u x = ∫ t in a..(x 0), fderiv ℝ u (γ t) e0 := by
    rw [hftc, hua, sub_zero, ← hx_eq]
  have hnorm_le : ‖u x‖ ≤ ∫ t in Ioc a (x 0), ‖fderiv ℝ u (γ t)‖ := by
    rw [hux]
    calc ‖∫ t in a..(x 0), fderiv ℝ u (γ t) e0‖
        ≤ ∫ t in a..(x 0), ‖fderiv ℝ u (γ t) e0‖ :=
          intervalIntegral.norm_integral_le_integral_norm ha_le
      _ ≤ ∫ t in a..(x 0), ‖fderiv ℝ u (γ t)‖ := by
          have hcont_rhs : Continuous (fun t : ℝ => ‖fderiv ℝ u (γ t)‖) :=
            ((hu.continuous_fderiv (by simp)).comp hγ_cont).norm
          refine intervalIntegral.integral_mono_on ha_le
            (hcont_d.norm.intervalIntegrable a (x 0)) (hcont_rhs.intervalIntegrable a (x 0)) fun t _ => ?_
          have he0_norm : ‖e0‖ = 1 := by simp [e0]
          simpa [he0_norm] using (fderiv ℝ u (γ t)).le_opNorm e0
      _ = ∫ t in Ioc a (x 0), ‖fderiv ℝ u (γ t)‖ := intervalIntegral.integral_of_le ha_le
  have hcont_fdγ : Continuous (fun t : ℝ => ‖fderiv ℝ u (γ t)‖) :=
    ((hu.continuous_fderiv (by simp)).comp hγ_cont).norm
  have hmp : MeasurePreserving γ volume (volume : Measure (Space 1)) := by
    have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm
    have h2 : MeasurePreserving (fun t : ℝ => fun _ : Fin 1 => t) volume
        (volume : Measure (Fin 1 → ℝ)) :=
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
    have hcomp := h1.comp h2
    have hEq : (⇑((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.symm) ∘
        fun t : ℝ => fun _ : Fin 1 => t) = γ := by
      funext t; ext i; fin_cases i; simp [γ, e0]
    rwa [hEq] at hcomp
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_norm]
  calc ENNReal.ofReal ‖u x‖
      ≤ ENNReal.ofReal (∫ t in Ioc a (x 0), ‖fderiv ℝ u (γ t)‖) :=
        ENNReal.ofReal_le_ofReal hnorm_le
    _ = ∫⁻ t in Ioc a (x 0), ‖fderiv ℝ u (γ t)‖ₑ := by
        rw [ofReal_integral_eq_lintegral_ofReal hcont_fdγ.integrableOn_Ioc
          (Eventually.of_forall fun _ => norm_nonneg _)]
        congr 1; funext t; exact ofReal_norm _
    _ ≤ ∫⁻ t : ℝ, ‖fderiv ℝ u (γ t)‖ₑ := setLIntegral_le_lintegral _ _
    _ = ∫⁻ y : Space 1, ‖fderiv ℝ u y‖ₑ :=
        hmp.lintegral_comp ((hu.continuous_fderiv (by simp)).measurable.enorm)

/-- Morrey's inequality for smooth compactly supported functions on R^d with s > d. -/
lemma morrey_ineq {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : (d : ℝ) < s) :
    ∃ C > 0, ∀ (u : Space d → ℝ), ContDiff ℝ ∞ u → HasCompactSupport u →
      ∀ x y : Space d,
        ‖u x - u y‖ₑ ≤
          ENNReal.ofReal (C * ‖x - y‖ ^ (1 - (d : ℝ) / s)) *
            eLpNorm (fderiv ℝ u) (ENNReal.ofReal s) volume := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hs_pos : 0 < s := lt_trans hd_pos hs
  have hs_gt1 : 1 < s := lt_of_le_of_lt (by exact_mod_cast hd) hs
  have hα_pos : 0 < 1 - (d : ℝ) / s := by
    rw [sub_pos, div_lt_one hs_pos]; exact hs
  have : Nontrivial (Space d) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩⟩
    intro h
    have h0 := congrArg (fun v : Space d => v ⟨0, hd⟩) h
    simp at h0
  set ωd : ℝ≥0∞ := volume (ball (0 : Space d) 1)
  have hωd_pos : 0 < ωd := measure_ball_pos volume (0 : Space d) zero_lt_one
  have hωd_lt : ωd < ⊤ := measure_ball_lt_top
  have hωd_real_pos : 0 < ωd.toReal := ENNReal.toReal_pos hωd_pos.ne' hωd_lt.ne
  let C : ℝ := 2 * (2 : ℝ) ^ d * ωd.toReal ^ (-(1 / s)) / (1 - (d : ℝ) / s)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun u hu _ x y => ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp
  set r : ℝ := ‖x - y‖
  have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  -- Key ball-average estimate around any center x0
  have hball_avg : ∀ x₀ : Space d,
      ∫⁻ z in ball x₀ r, ‖u z - u x₀‖ₑ ≤
        ENNReal.ofReal (r ^ (1 + (d : ℝ) * (1 - 1 / s)) * ωd.toReal ^ (1 - 1 / s) /
          (1 - (d : ℝ) / s)) * eLpNorm (fderiv ℝ u) (ENNReal.ofReal s) volume := by
    intro x₀
    have hftc : ∀ z ∈ ball x₀ r,
        ‖u z - u x₀‖ₑ ≤ ENNReal.ofReal r * ∫⁻ t in Ioo (0 : ℝ) 1, ‖fderiv ℝ u (x₀ + t • (z - x₀))‖ₑ := by
      intro z hz
      have hzr : ‖z - x₀‖ ≤ r := (mem_ball.mp hz |> fun h => by simpa [dist_eq_norm] using h.le)
      have hdiff : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun τ : ℝ => u (x₀ + τ • (z - x₀)))
            (fderiv ℝ u (x₀ + t • (z - x₀)) (z - x₀)) t := by
        intro t _
        have h1 : HasFDerivAt u (fderiv ℝ u (x₀ + t • (z - x₀))) (x₀ + t • (z - x₀)) :=
          (hu.differentiable (by simp)).differentiableAt.hasFDerivAt
        have h2 : HasDerivAt (fun τ : ℝ => x₀ + τ • (z - x₀)) (z - x₀) t := by
          simpa using ((hasDerivAt_id t).smul_const (z - x₀)).const_add x₀
        exact h1.comp_hasDerivAt t h2
      have hcont_d : Continuous (fun t : ℝ => fderiv ℝ u (x₀ + t • (z - x₀)) (z - x₀)) :=
        ((hu.continuous_fderiv (by simp)).comp
          (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff (hcont_d.intervalIntegrable 0 1)
      have hsub : u z - u x₀ = ∫ t in (0 : ℝ)..1, fderiv ℝ u (x₀ + t • (z - x₀)) (z - x₀) := by
        simpa [add_sub_cancel] using heq.symm
      have hnorm_le : ‖u z - u x₀‖ ≤ r * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ u (x₀ + t • (z - x₀))‖ := by
        rw [hsub]
        calc ‖∫ t in (0 : ℝ)..1, fderiv ℝ u (x₀ + t • (z - x₀)) (z - x₀)‖
            ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ u (x₀ + t • (z - x₀)) (z - x₀)‖ :=
              intervalIntegral.norm_integral_le_integral_norm zero_le_one
          _ ≤ ∫ t in (0 : ℝ)..1, r * ‖fderiv ℝ u (x₀ + t • (z - x₀))‖ := by
              have hcont_rhs : Continuous (fun t : ℝ => r * ‖fderiv ℝ u (x₀ + t • (z - x₀))‖) :=
                continuous_const.mul (((hu.continuous_fderiv (by simp)).comp
                  (continuous_const.add (continuous_id.smul continuous_const))).norm)
              refine intervalIntegral.integral_mono_on zero_le_one
                (hcont_d.norm.intervalIntegrable 0 1) (hcont_rhs.intervalIntegrable 0 1) fun t _ => ?_
              calc ‖fderiv ℝ u (x₀ + t • (z - x₀)) (z - x₀)‖
                  ≤ ‖fderiv ℝ u (x₀ + t • (z - x₀))‖ * ‖z - x₀‖ := (fderiv ℝ u _).le_opNorm _
                _ ≤ ‖fderiv ℝ u (x₀ + t • (z - x₀))‖ * r :=
                    mul_le_mul_of_nonneg_left hzr (norm_nonneg _)
                _ = r * ‖fderiv ℝ u (x₀ + t • (z - x₀))‖ := mul_comm _ _
          _ = r * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ u (x₀ + t • (z - x₀))‖ := by
              rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
      have hcont_fd : Continuous (fun t : ℝ => ‖fderiv ℝ u (x₀ + t • (z - x₀))‖) :=
        ((hu.continuous_fderiv (by simp)).comp
          (continuous_const.add (continuous_id.smul continuous_const))).norm
      rw [← ofReal_norm]
      calc ENNReal.ofReal ‖u z - u x₀‖
          ≤ ENNReal.ofReal (r * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ u (x₀ + t • (z - x₀))‖) :=
            ENNReal.ofReal_le_ofReal hnorm_le
        _ = ENNReal.ofReal r * ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ u (x₀ + t • (z - x₀))‖) :=
            ENNReal.ofReal_mul hr_pos.le
        _ = ENNReal.ofReal r * ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ u (x₀ + t • (z - x₀))‖ₑ := by
            rw [ofReal_integral_eq_lintegral_ofReal hcont_fd.integrableOn_Ioc
              (Eventually.of_forall fun _ => norm_nonneg _)]
            congr 1; congr 1; funext t; exact ofReal_norm _
        _ = ENNReal.ofReal r * ∫⁻ t in Ioo (0 : ℝ) 1, ‖fderiv ℝ u (x₀ + t • (z - x₀))‖ₑ := by
            congr 1; exact setLIntegral_congr Ioo_ae_eq_Ioc.symm
    have hinner : ∀ t ∈ Ioo (0 : ℝ) 1,
        ∫⁻ z in ball x₀ r, ‖fderiv ℝ u (x₀ + t • (z - x₀))‖ₑ ≤
          ENNReal.ofReal (t ^ (-(d : ℝ) / s) * (r ^ d * ωd.toReal) ^ (1 - 1 / s)) *
            eLpNorm (fderiv ℝ u) (ENNReal.ofReal s) volume := by
      intro t ht
      have ht_pos : 0 < t := ht.1
      have hscale : ∫⁻ z in ball x₀ r, ‖fderiv ℝ u (x₀ + t • (z - x₀))‖ₑ =
          ENNReal.ofReal ((t ^ d)⁻¹) * ∫⁻ w in ball x₀ (t * r), ‖fderiv ℝ u w‖ₑ := by
        -- translate z = x₀ + v so v ∈ ball 0 r
        have htr1 : ∫⁻ z in ball x₀ r, ‖fderiv ℝ u (x₀ + t • (z - x₀))‖ₑ =
            ∫⁻ v in ball (0 : Space d) r, ‖fderiv ℝ u (x₀ + t • v)‖ₑ := by
          rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
            ← lintegral_add_left_eq_self _ x₀]
          congr 1; funext v
          by_cases hv : v ∈ ball (0 : Space d) r
          · have hv' : x₀ + v ∈ ball x₀ r := by
              rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp hv
            simp [indicator_of_mem hv, indicator_of_mem hv']
          · have hv' : x₀ + v ∉ ball x₀ r := by
              intro h; apply hv; rw [mem_ball_zero_iff]
              have := mem_ball.mp h; rwa [dist_eq_norm, add_sub_cancel_left] at this
            simp [indicator_of_notMem hv, indicator_of_notMem hv']
        have htr2 : ∫⁻ w in ball x₀ (t * r), ‖fderiv ℝ u w‖ₑ =
            ∫⁻ v in ball (0 : Space d) (t * r), ‖fderiv ℝ u (x₀ + v)‖ₑ := by
          rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
            ← lintegral_add_left_eq_self _ x₀]
          congr 1; funext v
          by_cases hv : v ∈ ball (0 : Space d) (t * r)
          · have hv' : x₀ + v ∈ ball x₀ (t * r) := by
              rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp hv
            simp [indicator_of_mem hv, indicator_of_mem hv']
          · have hv' : x₀ + v ∉ ball x₀ (t * r) := by
              intro h; apply hv; rw [mem_ball_zero_iff]
              have := mem_ball.mp h; rwa [dist_eq_norm, add_sub_cancel_left] at this
            simp [indicator_of_notMem hv, indicator_of_notMem hv']
        rw [htr1, htr2, ← lintegral_indicator measurableSet_ball,
          ← lintegral_indicator measurableSet_ball]
        have hfn : (ball (0 : Space d) r).indicator (fun v => ‖fderiv ℝ u (x₀ + t • v)‖ₑ) =
            fun v => (ball (0 : Space d) (t * r)).indicator (fun w => ‖fderiv ℝ u (x₀ + w)‖ₑ) (t • v) := by
          funext v
          by_cases hv : v ∈ ball (0 : Space d) r
          · have htv : t • v ∈ ball (0 : Space d) (t * r) := by
              rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le]
              exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hv) ht_pos
            simp [indicator_of_mem hv, indicator_of_mem htv]
          · have htv : t • v ∉ ball (0 : Space d) (t * r) := by
              intro h; apply hv
              rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le] at h
              exact mem_ball_zero_iff.mpr ((mul_lt_mul_iff_right₀ ht_pos).mp h)
            simp [indicator_of_notMem hv, indicator_of_notMem htv]
        rw [hfn]
        exact lintegral_comp_smul_pos ht_pos
          (((hu.continuous_fderiv (by simp)).comp (continuous_const.add continuous_id)).measurable.enorm.indicator
            measurableSet_ball)
      rw [hscale]
      have h1_le_s : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs_gt1.le
      have hhold : ∫⁻ w in ball x₀ (t * r), ‖fderiv ℝ u w‖ₑ ≤
          eLpNorm (fderiv ℝ u) (ENNReal.ofReal s) volume *
            (volume (ball x₀ (t * r))) ^ (1 - 1 / s) := by
        have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (ball x₀ (t * r)))
          h1_le_s (hu.continuous_fderiv (by simp)).aestronglyMeasurable
        rw [eLpNorm_one_eq_lintegral_enorm, Measure.restrict_apply_univ, ENNReal.toReal_one,
          ENNReal.toReal_ofReal hs_pos.le, div_one] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          (eLpNorm_mono_measure _ Measure.restrict_le_self) bot_le)
      have hvol_ball : volume (ball x₀ (t * r)) = ENNReal.ofReal ((t * r) ^ d * ωd.toReal) := by
        rw [Measure.addHaar_ball volume x₀ (mul_nonneg ht_pos.le hr_pos.le),
          finrank_euclideanSpace_fin, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal hωd_lt.ne]
      have hexp : (t ^ d)⁻¹ * ((t * r) ^ d * ωd.toReal) ^ (1 - 1 / s) =
          t ^ (-(d : ℝ) / s) * (r ^ d * ωd.toReal) ^ (1 - 1 / s) := by
        rw [mul_pow, mul_assoc, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]
        congr 1
        rw [← Real.rpow_natCast t d, ← Real.rpow_neg ht_pos.le, ← Real.rpow_mul ht_pos.le,
          ← Real.rpow_add ht_pos]
        congr 1; ring
      calc ENNReal.ofReal (t ^ d)⁻¹ * ∫⁻ w in ball x₀ (t * r), ‖fderiv ℝ u w‖ₑ
          ≤ ENNReal.ofReal (t ^ d)⁻¹ *
              (eLpNorm (fderiv ℝ u) (ENNReal.ofReal s) volume *
                (volume (ball x₀ (t * r))) ^ (1 - 1 / s)) :=
            mul_le_mul_of_nonneg_left hhold bot_le
        _ = ENNReal.ofReal (t ^ d)⁻¹ * (ENNReal.ofReal ((t * r) ^ d * ωd.toReal)) ^ (1 - 1 / s) *
              eLpNorm (fderiv ℝ u) (ENNReal.ofReal s) volume := by
            rw [hvol_ball]; ring
        _ = ENNReal.ofReal (t ^ (-(d : ℝ) / s) * (r ^ d * ωd.toReal) ^ (1 - 1 / s)) *
              eLpNorm (fderiv ℝ u) (ENNReal.ofReal s) volume := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by
              rw [sub_nonneg, div_le_one hs_pos]; exact hs_gt1.le),
              ← ENNReal.ofReal_mul (by positivity), hexp]
    have ht_int : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(d : ℝ) / s)) =
        ENNReal.ofReal ((1 - (d : ℝ) / s)⁻¹) := by
      have hgt : -1 < -(d : ℝ) / s := by rw [neg_div]; linarith
      have hint_rpow : IntervalIntegrable (fun t : ℝ => t ^ (-(d : ℝ) / s)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' hgt
      have hval : ∫ t in (0 : ℝ)..1, t ^ (-(d : ℝ) / s) = (1 - (d : ℝ) / s)⁻¹ := by
        rw [integral_rpow (Or.inl hgt), Real.one_rpow,
          Real.zero_rpow (by linarith), sub_zero, one_div]
        congr 1; ring
      have hnn_ae : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), 0 ≤ t ^ (-(d : ℝ) / s) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact Real.rpow_nonneg ht.1.le _
      rw [setLIntegral_congr Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_rpow) hnn_ae,
        ← intervalIntegral.integral_of_le zero_le_one, hval]
    calc ∫⁻ z in ball x₀ r, ‖u z - u x₀‖ₑ
        ≤ ∫⁻ z in ball x₀ r, ENNReal.ofReal r *
            ∫⁻ t in Ioo (0 : ℝ) 1, ‖fderiv ℝ u (x₀ + t • (z - x₀))‖ₑ :=
          setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall hftc)
      _ = ENNReal.ofReal r * ∫⁻ z in ball x₀ r,
            ∫⁻ t in Ioo (0 : ℝ) 1, ‖fderiv ℝ u (x₀ + t • (z - x₀))‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal r * ∫⁻ t in Ioo (0 : ℝ) 1,
            ∫⁻ z in ball x₀ r, ‖fderiv ℝ u (x₀ + t • (z - x₀))‖ₑ := by
          congr 1
          refine lintegral_lintegral_swap ?_
          exact (((hu.continuous_fderiv (by simp)).comp
            (continuous_const.add (continuous_snd.smul
              (continuous_fst.sub continuous_const)))).measurable.enorm).aemeasurable
      _ ≤ ENNReal.ofReal r * ∫⁻ t in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (t ^ (-(d : ℝ) / s) * (r ^ d * ωd.toReal) ^ (1 - 1 / s)) *
              eLpNorm (fderiv ℝ u) (ENNReal.ofReal s) volume := by
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          exact setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hinner)
      _ = ENNReal.ofReal r *
            (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(d : ℝ) / s))) *
            ENNReal.ofReal ((r ^ d * ωd.toReal) ^ (1 - 1 / s)) *
            eLpNorm (fderiv ℝ u) (ENNReal.ofReal s) volume := by
          have hpull : ∫⁻ t in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (t ^ (-(d : ℝ) / s) * (r ^ d * ωd.toReal) ^ (1 - 1 / s)) *
                eLpNorm (fderiv ℝ u) (ENNReal.ofReal s) volume =
              (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(d : ℝ) / s))) *
                (ENNReal.ofReal ((r ^ d * ωd.toReal) ^ (1 - 1 / s)) *
                  eLpNorm (fderiv ℝ u) (ENNReal.ofReal s) volume) := by
            have hcongr : ∫⁻ t in Ioo (0 : ℝ) 1,
                ENNReal.ofReal (t ^ (-(d : ℝ) / s) * (r ^ d * ωd.toReal) ^ (1 - 1 / s)) *
                  eLpNorm (fderiv ℝ u) (ENNReal.ofReal s) volume =
                ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(d : ℝ) / s)) *
                  (ENNReal.ofReal ((r ^ d * ωd.toReal) ^ (1 - 1 / s)) *
                    eLpNorm (fderiv ℝ u) (ENNReal.ofReal s) volume) := by
              refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), mul_assoc]
            rw [hcongr]
            exact lintegral_mul_const _ (Measurable.ennreal_ofReal (measurable_id.pow_const _))
          rw [hpull]; ring
      _ = ENNReal.ofReal (r ^ (1 + (d : ℝ) * (1 - 1 / s)) * ωd.toReal ^ (1 - 1 / s) /
            (1 - (d : ℝ) / s)) * eLpNorm (fderiv ℝ u) (ENNReal.ofReal s) volume := by
          rw [ht_int, ← ENNReal.ofReal_mul hr_pos.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [Real.mul_rpow (by positivity) hωd_real_pos.le,
            ← Real.rpow_natCast r d, ← Real.rpow_mul hr_pos.le,
            Real.rpow_add hr_pos, Real.rpow_one, div_eq_mul_inv]
          ring
  -- Average over B0 = ball ((x + y) / 2) (r / 2) ⊆ ball x r ∩ ball y r
  let mid : Space d := (2 : ℝ)⁻¹ • (x + y)
  let B₀ : Set (Space d) := ball mid (r / 2)
  have hB₀_sub_x : B₀ ⊆ ball x r := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have h1 : z - x = (z - mid) + (2 : ℝ)⁻¹ • (y - x) := by
      ext i; simp [mid]; ring
    rw [h1]
    calc ‖(z - mid) + (2 : ℝ)⁻¹ • (y - x)‖
        ≤ ‖z - mid‖ + ‖(2 : ℝ)⁻¹ • (y - x)‖ := norm_add_le _ _
      _ < r / 2 + 2⁻¹ * r := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev y x]
          linarith
      _ = r := by ring
  have hB₀_sub_y : B₀ ⊆ ball y r := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have h1 : z - y = (z - mid) + (2 : ℝ)⁻¹ • (x - y) := by
      ext i; simp [mid]; ring
    rw [h1]
    calc ‖(z - mid) + (2 : ℝ)⁻¹ • (x - y)‖
        ≤ ‖z - mid‖ + ‖(2 : ℝ)⁻¹ • (x - y)‖ := norm_add_le _ _
      _ < r / 2 + 2⁻¹ * r := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          linarith
      _ = r := by ring
  have hvol_B₀ : volume B₀ = ENNReal.ofReal ((r / 2) ^ d * ωd.toReal) := by
    rw [Measure.addHaar_ball volume mid (by positivity),
      finrank_euclideanSpace_fin, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hωd_lt.ne]
  have hvol_B₀_pos : 0 < volume B₀ := measure_ball_pos volume mid (half_pos hr_pos)
  have hvol_B₀_lt : volume B₀ < ⊤ := measure_ball_lt_top
  have hsum_avg : volume B₀ * ‖u x - u y‖ₑ ≤
      2 * (ENNReal.ofReal (r ^ (1 + (d : ℝ) * (1 - 1 / s)) * ωd.toReal ^ (1 - 1 / s) /
        (1 - (d : ℝ) / s)) * eLpNorm (fderiv ℝ u) (ENNReal.ofReal s) volume) := by
    calc volume B₀ * ‖u x - u y‖ₑ
        = ∫⁻ _ in B₀, ‖u x - u y‖ₑ := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ z in B₀, (‖u z - u x‖ₑ + ‖u z - u y‖ₑ) := by
          refine setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall fun z _ => ?_)
          have htri : u x - u y = (u x - u z) + (u z - u y) := by ring
          rw [htri]
          calc ‖(u x - u z) + (u z - u y)‖ₑ
              ≤ ‖u x - u z‖ₑ + ‖u z - u y‖ₑ := enorm_add_le _ _
            _ = ‖u z - u x‖ₑ + ‖u z - u y‖ₑ := by
                rw [← enorm_neg (u x - u z), neg_sub]
      _ = (∫⁻ z in B₀, ‖u z - u x‖ₑ) + ∫⁻ z in B₀, ‖u z - u y‖ₑ :=
          lintegral_add_left ((hu.continuous.sub continuous_const).measurable.enorm) _
      _ ≤ (∫⁻ z in ball x r, ‖u z - u x‖ₑ) + ∫⁻ z in ball y r, ‖u z - u y‖ₑ :=
          add_le_add (lintegral_mono_set hB₀_sub_x) (lintegral_mono_set hB₀_sub_y)
      _ ≤ ENNReal.ofReal (r ^ (1 + (d : ℝ) * (1 - 1 / s)) * ωd.toReal ^ (1 - 1 / s) /
            (1 - (d : ℝ) / s)) * eLpNorm (fderiv ℝ u) (ENNReal.ofReal s) volume +
          ENNReal.ofReal (r ^ (1 + (d : ℝ) * (1 - 1 / s)) * ωd.toReal ^ (1 - 1 / s) /
            (1 - (d : ℝ) / s)) * eLpNorm (fderiv ℝ u) (ENNReal.ofReal s) volume :=
          add_le_add (hball_avg x) (hball_avg y)
      _ = 2 * (ENNReal.ofReal (r ^ (1 + (d : ℝ) * (1 - 1 / s)) * ωd.toReal ^ (1 - 1 / s) /
            (1 - (d : ℝ) / s)) * eLpNorm (fderiv ℝ u) (ENNReal.ofReal s) volume) := by
          rw [two_mul]
  have hdiv : ‖u x - u y‖ₑ ≤
      2 * (ENNReal.ofReal (r ^ (1 + (d : ℝ) * (1 - 1 / s)) * ωd.toReal ^ (1 - 1 / s) /
        (1 - (d : ℝ) / s)) * eLpNorm (fderiv ℝ u) (ENNReal.ofReal s) volume) / volume B₀ :=
    (ENNReal.le_div_iff_mul_le (Or.inl hvol_B₀_pos.ne') (Or.inl hvol_B₀_lt.ne)).mpr
      ((mul_comm ‖u x - u y‖ₑ (volume B₀)).le.trans hsum_avg)
  refine hdiv.trans_eq ?_
  rw [ENNReal.div_eq_inv_mul, ← mul_assoc, ← mul_assoc]
  congr 1
  have h2_enn : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [hvol_B₀, ← ENNReal.ofReal_inv_of_pos (by positivity),
    h2_enn, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hr_alg : ((r / 2) ^ d * ωd.toReal)⁻¹ * 2 *
      (r ^ (1 + (d : ℝ) * (1 - 1 / s)) * ωd.toReal ^ (1 - 1 / s) / (1 - (d : ℝ) / s)) =
      C * r ^ (1 - (d : ℝ) / s) := by
    simp only [C]
    rw [div_pow, mul_inv, inv_div, div_eq_mul_inv, ← Real.rpow_natCast r d,
      ← Real.rpow_neg hr_pos.le, ← Real.rpow_neg_one ωd.toReal]
    have h1 : r ^ (-(d : ℝ)) * r ^ (1 + (d : ℝ) * (1 - 1 / s)) = r ^ (1 - (d : ℝ) / s) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    have h2 : ωd.toReal ^ (-1 : ℝ) * ωd.toReal ^ (1 - 1 / s) = ωd.toReal ^ (-(1 / s)) := by
      rw [← Real.rpow_add hωd_real_pos]; congr 1; ring
    calc (2 : ℝ) ^ d * r ^ (-(d : ℝ)) * ωd.toReal ^ (-1 : ℝ) * 2 *
          (r ^ (1 + (d : ℝ) * (1 - 1 / s)) * ωd.toReal ^ (1 - 1 / s) / (1 - (d : ℝ) / s))
        = 2 * (2 : ℝ) ^ d * (ωd.toReal ^ (-1 : ℝ) * ωd.toReal ^ (1 - 1 / s)) /
          (1 - (d : ℝ) / s) * (r ^ (-(d : ℝ)) * r ^ (1 + (d : ℝ) * (1 - 1 / s))) := by ring
      _ = 2 * (2 : ℝ) ^ d * ωd.toReal ^ (-(1 / s)) / (1 - (d : ℝ) / s) * r ^ (1 - (d : ℝ) / s) := by
          rw [h1, h2]
  exact hr_alg

noncomputable def smoothJetNorm (d m : ℕ) (q : ℝ≥0∞) (u : Space d → ℝ) : ℝ≥0∞ :=
  ⨆ i : JetIdx d m, eLpNorm (partialDeriv d i.1.1 i.2 u) q volume

lemma eLpNorm_le_smoothJetNorm {d m : ℕ} {q : ℝ≥0∞} (u : Space d → ℝ) :
    eLpNorm u q volume ≤ smoothJetNorm d m q u :=
  le_iSup (fun i : JetIdx d m => eLpNorm (partialDeriv d i.1.1 i.2 u) q volume)
    (⟨⟨0, Nat.zero_lt_succ m⟩, Fin.elim0⟩ : JetIdx d m)

lemma smoothJetNorm_partialDeriv_le {d m : ℕ} {q : ℝ≥0∞} {u : Space d → ℝ}
    (hu : ContDiff ℝ ∞ u) (i : Fin d) :
    smoothJetNorm d m q (partialDeriv d 1 (fun _ => i) u) ≤ smoothJetNorm d (m + 1) q u := by
  refine iSup_le fun j => ?_
  have hEq : partialDeriv d j.1.1 j.2 (partialDeriv d 1 (fun _ => i) u) =
      partialDeriv d (j.1.1 + 1) (Fin.cons i j.2) u := by
    funext x
    have h1 := partialDeriv_fderiv_comm j.1.1 j.2 hu (EuclideanSpace.single i 1) x
    simpa [partialDeriv, Fin.cons_zero, Fin.cons_succ] using h1
  rw [hEq]
  exact le_iSup (fun r : JetIdx d (m + 1) => eLpNorm (partialDeriv d r.1.1 r.2 u) q volume)
    (⟨⟨j.1.1 + 1, Nat.succ_lt_succ j.1.2⟩, Fin.cons i j.2⟩ : JetIdx d (m + 1))

lemma tsupport_partialDeriv_one_subset {d : ℕ} (i : Fin d) (u : Space d → ℝ) :
    tsupport (partialDeriv d 1 (fun _ => i) u) ⊆ tsupport u := by
  refine (closure_mono fun x hx => ?_).trans (tsupport_fderiv_subset ℝ)
  contrapose! hx
  simp only [Function.mem_support, ne_eq, not_not] at hx ⊢
  simp [partialDeriv, hx]

/-- Continuous Sobolev embedding for smooth functions supported in closedBall 0 R
into finite L^s (1 <= s < infty). -/
lemma smooth_sobolev_fin {d : ℕ} (hd : 1 ≤ d) :
    ∀ (m : ℕ) (q s : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ s)],
      s ≠ ⊤ → ∀ (R : ℝ), 0 < R →
      ((m = 0 ∧ s ≤ q) ∨ (1 ≤ m ∧ max (q⁻¹.toReal - (m : ℝ) / (d : ℝ)) 0 < s⁻¹.toReal)) →
      ∃ C > 0, ∀ u : Space d → ℝ, ContDiff ℝ ∞ u → tsupport u ⊆ closedBall (0 : Space d) R →
        eLpNorm u s volume ≤ ENNReal.ofReal C * smoothJetNorm d m q u := by
  intro m
  induction m with
  | zero =>
      intro q s _ _ hs_top R hR hcond
      have hsq : s ≤ q := by
        rcases hcond with ⟨_, h⟩ | ⟨h1, _⟩
        · exact h
        · omega
      have hs1 : (1 : ℝ≥0∞) ≤ s := Fact.out
      have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
      have hvol_lt : volume (closedBall (0 : Space d) R) < ⊤ := measure_closedBall_lt_top
      have hexp_nn : 0 ≤ s⁻¹.toReal - q⁻¹.toReal :=
        sub_nonneg.mpr ((le_iff_inv_toReal_le hs1 hq1).mp hsq)
      let C : ℝ := max ((volume (closedBall (0 : Space d) R)).toReal ^ (s⁻¹.toReal - q⁻¹.toReal)) 1
      refine ⟨C, by positivity, fun u hu hsupp => ?_⟩
      have hsub : Function.support u ⊆ closedBall (0 : Space d) R :=
        (subset_tsupport u).trans hsupp
      have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := volume.restrict (closedBall (0 : Space d) R)) hsq hu.continuous.aestronglyMeasurable
      rw [Measure.restrict_apply_univ, eLpNorm_restrict_eq_of_support_subset hsub,
        eLpNorm_restrict_eq_of_support_subset hsub] at h1
      have hpow_eq : (volume (closedBall (0 : Space d) R)) ^ (1 / s.toReal - 1 / q.toReal) ≤
          ENNReal.ofReal C := by
        have hs_inv : 1 / s.toReal = s⁻¹.toReal := by rw [one_div, ENNReal.toReal_inv]
        have hq_inv : 1 / q.toReal = q⁻¹.toReal := by
          by_cases hq_top : q = ⊤
          · subst hq_top; simp
          · rw [one_div, ENNReal.toReal_inv]
        rw [hs_inv, hq_inv, ← ENNReal.ofReal_toReal hvol_lt.ne,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hexp_nn]
        exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
      calc eLpNorm u s volume
          ≤ eLpNorm u q volume *
              (volume (closedBall (0 : Space d) R)) ^ (1 / s.toReal - 1 / q.toReal) := h1
        _ ≤ smoothJetNorm d 0 q u * ENNReal.ofReal C :=
            mul_le_mul' (eLpNorm_le_smoothJetNorm u) hpow_eq
        _ = ENNReal.ofReal C * smoothJetNorm d 0 q u := mul_comm _ _
  | succ m ih =>
      intro q s _ _ hs_top R hR hcond
      have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
      have hs1 : (1 : ℝ≥0∞) ≤ s := Fact.out
      have hvol_lt : volume (closedBall (0 : Space d) R) < ⊤ := measure_closedBall_lt_top
      have hstrict : max (q⁻¹.toReal - ((m + 1 : ℕ) : ℝ) / (d : ℝ)) 0 < s⁻¹.toReal := by
        rcases hcond with ⟨h0, _⟩ | ⟨_, h⟩
        · omega
        · exact h
      by_cases hd1 : d = 1
      · subst hd1
        have hvol_lt1 : volume (closedBall (0 : Space 1) R) < ⊤ := measure_closedBall_lt_top
        let C₁ : ℝ := (volume (closedBall (0 : Space 1) R)).toReal ^ s⁻¹.toReal
        let C₂ : ℝ := (volume (closedBall (0 : Space 1) R)).toReal ^ (1 - q⁻¹.toReal)
        let C : ℝ := max (C₁ * C₂) 1
        refine ⟨C, by positivity, fun u hu hsupp => ?_⟩
        have hcs : HasCompactSupport u :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
            ((subset_tsupport u).trans hsupp)
        have hsub : Function.support u ⊆ closedBall (0 : Space 1) R :=
          (subset_tsupport u).trans hsupp
        have hfd_sub : Function.support (fderiv ℝ u) ⊆ closedBall (0 : Space 1) R :=
          (subset_tsupport _).trans ((tsupport_fderiv_subset ℝ).trans hsupp)
        have hu_top : eLpNorm u ⊤ volume ≤ eLpNorm (fderiv ℝ u) 1 volume := by
          rw [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm]
          exact essSup_le_of_ae_le _ (Eventually.of_forall fun x =>
            dim_one_norm_le_eLpNorm_fderiv_one hu hcs x)
        have hu_s : eLpNorm u s volume ≤
            ENNReal.ofReal C₁ * eLpNorm u ⊤ volume := by
          have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
            (μ := volume.restrict (closedBall (0 : Space 1) R)) (p := s) (q := ⊤) le_top
            hu.continuous.aestronglyMeasurable
          rw [Measure.restrict_apply_univ, eLpNorm_restrict_eq_of_support_subset hsub,
            eLpNorm_restrict_eq_of_support_subset hsub] at h1
          have hpow : (volume (closedBall (0 : Space 1) R)) ^ (1 / s.toReal - 1 / (⊤ : ℝ≥0∞).toReal) =
              ENNReal.ofReal C₁ := by
            have hexp : 1 / s.toReal - 1 / (⊤ : ℝ≥0∞).toReal = s⁻¹.toReal := by
              simp [one_div, ENNReal.toReal_inv]
            rw [hexp, ← ENNReal.ofReal_toReal hvol_lt1.ne,
              ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
          rw [hpow, mul_comm] at h1; exact h1
        have hfd_1 : eLpNorm (fderiv ℝ u) 1 volume ≤
            ENNReal.ofReal C₂ * eLpNorm (fderiv ℝ u) q volume := by
          have hfd_rest : eLpNorm (fderiv ℝ u) 1 volume =
              eLpNorm (fderiv ℝ u) 1 (volume.restrict (closedBall (0 : Space 1) R)) := by
            rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_one_eq_lintegral_enorm,
              ← lintegral_indicator measurableSet_closedBall]
            congr 1; funext x
            by_cases hx : x ∈ closedBall (0 : Space 1) R
            · simp [indicator_of_mem hx]
            · have h0 : fderiv ℝ u x = 0 := by
                by_contra hne; exact hx (hfd_sub hne)
              simp only [indicator_of_notMem hx, h0]
              rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
          rw [hfd_rest]
          have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
            (μ := volume.restrict (closedBall (0 : Space 1) R)) (p := 1) (q := q) hq1
            (hu.continuous_fderiv (by simp)).aestronglyMeasurable
          rw [Measure.restrict_apply_univ] at h1
          have hpow : (volume (closedBall (0 : Space 1) R)) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) =
              ENNReal.ofReal C₂ := by
            have hq_inv : 1 / q.toReal = q⁻¹.toReal := by
              by_cases hq_top : q = ⊤
              · subst hq_top; simp
              · rw [one_div, ENNReal.toReal_inv]
            rw [ENNReal.toReal_one, div_one, hq_inv, ← ENNReal.ofReal_toReal hvol_lt1.ne,
              ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
                (sub_nonneg.mpr (inv_toReal_le_one hq1))]
          rw [hpow, mul_comm] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left
            (eLpNorm_mono_measure _ Measure.restrict_le_self) bot_le)
        have hfd_jet : eLpNorm (fderiv ℝ u) q volume ≤ smoothJetNorm 1 (m + 1) q u := by
          have h1 := eLpNorm_fderiv_le_sup_partialDeriv hu q
          simp only [Nat.cast_one, one_mul] at h1
          refine h1.trans (iSup_le fun i => ?_)
          exact le_iSup (fun r : JetIdx 1 (m + 1) =>
            eLpNorm (partialDeriv 1 r.1.1 r.2 u) q volume)
            (⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩, fun _ => i⟩ : JetIdx 1 (m + 1))
        calc eLpNorm u s volume
            ≤ ENNReal.ofReal C₁ * eLpNorm u ⊤ volume := hu_s
          _ ≤ ENNReal.ofReal C₁ * eLpNorm (fderiv ℝ u) 1 volume :=
              mul_le_mul_of_nonneg_left hu_top bot_le
          _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal C₂ * eLpNorm (fderiv ℝ u) q volume) :=
              mul_le_mul_of_nonneg_left hfd_1 bot_le
          _ = ENNReal.ofReal (C₁ * C₂) * eLpNorm (fderiv ℝ u) q volume := by
              rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal C * smoothJetNorm 1 (m + 1) q u :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hfd_jet
      · -- Case d ≥ 2: use Mathlib's Gagliardo-Nirenberg-Sobolev inequality + IH!
        have hd2 : 2 ≤ d := by omega
        have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
        have hs_inv_pos : 0 < s⁻¹.toReal := inv_toReal_pos_of_ge_one hs1 hs_top
        let inv_q1 : ℝ := min (s⁻¹.toReal + (d : ℝ)⁻¹) 1
        have hinv_gt_d : (d : ℝ)⁻¹ < inv_q1 := by
          refine lt_min (by linarith) ?_
          rw [inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < d)
        have hinv_pos : 0 < inv_q1 := lt_trans (by positivity) hinv_gt_d
        have hinv_le1 : inv_q1 ≤ 1 := min_le_right _ _
        let q1_nn : ℝ≥0 := ⟨inv_q1⁻¹, by positivity⟩
        let q1 : ℝ≥0∞ := (q1_nn : ℝ≥0∞)
        have hq1_ge1 : (1 : ℝ≥0) ≤ q1_nn := by
          change (1 : ℝ) ≤ inv_q1⁻¹
          exact one_le_inv₀ hinv_pos |>.mpr hinv_le1
        have hq1_ge1_enn : (1 : ℝ≥0∞) ≤ q1 := ENNReal.one_le_coe_iff.mpr hq1_ge1
        have : Fact (1 ≤ q1) := ⟨hq1_ge1_enn⟩
        have hq1_ne_top : q1 ≠ ⊤ := ENNReal.coe_ne_top
        have hq1_inv : q1⁻¹.toReal = inv_q1 := by
          rw [ENNReal.toReal_inv]
          change (q1_nn : ℝ)⁻¹ = inv_q1
          change (inv_q1⁻¹)⁻¹ = inv_q1
          exact inv_inv inv_q1
        have hq1_lt_d : q1_nn < Module.finrank ℝ (Space d) := by
          rw [finrank_euclideanSpace_fin]
          change inv_q1⁻¹ < (d : ℝ)
          exact (inv_lt_comm₀ hinv_pos hd_pos).mpr hinv_gt_d
        let s_nn : ℝ≥0 := s.toNNReal
        have hs_eq : (s_nn : ℝ≥0∞) = s := ENNReal.coe_toNNReal hs_top
        have hpq_gns : (q1_nn : ℝ)⁻¹ - (Module.finrank ℝ (Space d) : ℝ)⁻¹ ≤ (s_nn : ℝ)⁻¹ := by
          rw [finrank_euclideanSpace_fin]
          have h1 : (q1_nn : ℝ)⁻¹ = inv_q1 := by
            change (inv_q1⁻¹)⁻¹ = inv_q1; exact inv_inv inv_q1
          have h2 : (s_nn : ℝ)⁻¹ = s⁻¹.toReal := by
            rw [ENNReal.toReal_inv, ENNReal.coe_toNNReal_eq_toReal]
          rw [h1, h2]
          linarith [min_le_left (s⁻¹.toReal + (d : ℝ)⁻¹) 1]
        -- Check IH condition for order m and target q1
        have hih_cond : (m = 0 ∧ q1 ≤ q) ∨
            (1 ≤ m ∧ max (q⁻¹.toReal - (m : ℝ) / (d : ℝ)) 0 < q1⁻¹.toReal) := by
          by_cases hm0 : m = 0
          · left
            refine ⟨hm0, (le_iff_inv_toReal_le hq1_ge1_enn hq1).mpr ?_⟩
            rw [hq1_inv]
            refine le_min ?_ (inv_toReal_le_one hq1)
            have h1 : q⁻¹.toReal - (1 : ℝ) / (d : ℝ) < s⁻¹.toReal := by
              have := lt_of_le_of_lt (le_max_left _ _) hstrict
              simpa [hm0] using this
            rw [one_div] at h1
            linarith
          · right
            have hm1 : 1 ≤ m := by omega
            refine ⟨hm1, ?_⟩
            rw [hq1_inv]
            refine max_lt ?_ hinv_pos
            refine lt_min ?_ ?_
            · have h1 : q⁻¹.toReal - ((m : ℝ) + 1) / (d : ℝ) < s⁻¹.toReal := by
                have := lt_of_le_of_lt (le_max_left _ _) hstrict
                simpa [Nat.cast_add, Nat.cast_one] using this
              rw [add_div, one_div] at h1
              linarith
            · have hle : q⁻¹.toReal ≤ 1 := inv_toReal_le_one hq1
              have hm_pos : (0 : ℝ) < (m : ℝ) / (d : ℝ) := by
                have : (0 : ℝ) < m := by exact_mod_cast hm1
                positivity
              linarith
        obtain ⟨C_ih, hC_ih_pos, hC_ih⟩ := ih q q1 hq1_ne_top R hR hih_cond
        let C_gns : ℝ :=
          (MeasureTheory.eLpNormLESNormFDerivOfLeConst ℝ volume (closedBall (0 : Space d) R)
            q1_nn s_nn : ℝ)
        let C : ℝ := max (C_gns * (d : ℝ) * C_ih) 1
        refine ⟨C, by positivity, fun u hu hsupp => ?_⟩
        have hsub : Function.support u ⊆ closedBall (0 : Space d) R :=
          (subset_tsupport u).trans hsupp
        have hgns := MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_le (μ := volume)
          (hu.of_le (by exact_mod_cast le_top)) hsub hq1_ge1 hq1_lt_d hpq_gns
          isBounded_closedBall
        rw [hs_eq] at hgns
        have hfd := eLpNorm_fderiv_le_sup_partialDeriv hu q1
        have hsup_ih : (⨆ i : Fin d, eLpNorm (partialDeriv d 1 (fun _ => i) u) q1 volume) ≤
            ENNReal.ofReal C_ih * smoothJetNorm d (m + 1) q u := by
          refine iSup_le fun i => ?_
          have hi_cd : ContDiff ℝ ∞ (partialDeriv d 1 (fun _ => i) u) :=
            partialDeriv_contDiff 1 (fun _ => i) hu
          have hi_supp : tsupport (partialDeriv d 1 (fun _ => i) u) ⊆ closedBall (0 : Space d) R :=
            (tsupport_partialDeriv_one_subset i u).trans hsupp
          exact (hC_ih (partialDeriv d 1 (fun _ => i) u) hi_cd hi_supp).trans
            (mul_le_mul_of_nonneg_left (smoothJetNorm_partialDeriv_le hu i) bot_le)
        calc eLpNorm u s volume
            ≤ (MeasureTheory.eLpNormLESNormFDerivOfLeConst ℝ volume (closedBall (0 : Space d) R)
                q1_nn s_nn : ℝ≥0∞) * eLpNorm (fderiv ℝ u) q1 volume := hgns
          _ ≤ ENNReal.ofReal C_gns * ((d : ℝ≥0∞) *
                (ENNReal.ofReal C_ih * smoothJetNorm d (m + 1) q u)) := by
              have h1 : ((MeasureTheory.eLpNormLESNormFDerivOfLeConst ℝ volume
                  (closedBall (0 : Space d) R) q1_nn s_nn : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal C_gns := by
                simp [C_gns]
              rw [h1]
              exact mul_le_mul_of_nonneg_left
                (hfd.trans (mul_le_mul_of_nonneg_left hsup_ih bot_le)) bot_le
          _ = ENNReal.ofReal (C_gns * (d : ℝ) * C_ih) * smoothJetNorm d (m + 1) q u := by
              have hCg_nn : 0 ≤ C_gns := NNReal.coe_nonneg _
              rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast d,
                ← ENNReal.ofReal_mul hCg_nn, ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal C * smoothJetNorm d (m + 1) q u :=
              mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) bot_le

/-- Smooth compactly supported Sobolev-Morrey embedding into Holder continuous functions
whenever m >= 1 and m > d / q. -/
lemma smooth_sobolev_holder {d : ℕ} (hd : 1 ≤ d) {m : ℕ} (hm : 1 ≤ m)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hmq : (d : ℝ) * q⁻¹.toReal < (m : ℝ))
    (R : ℝ) (hR : 0 < R) :
    ∃ (α : ℝ), 0 < α ∧ ∃ C > 0, ∀ u : Space d → ℝ,
      ContDiff ℝ ∞ u → tsupport u ⊆ closedBall (0 : Space d) R →
      (∀ x y : Space d, ‖u x - u y‖ₑ ≤ ENNReal.ofReal (C * ‖x - y‖ ^ α) * smoothJetNorm d m q u) ∧
      (∀ x : Space d, ‖u x‖ₑ ≤ ENNReal.ofReal C * smoothJetNorm d m q u) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
  by_cases hq_top : q = ⊤
  · subst hq_top
    let C : ℝ := max (max (d : ℝ) (3 * R * (d : ℝ))) 1
    refine ⟨1, zero_lt_one, C, by positivity, fun u hu hsupp => ?_⟩
    have hlip : ∀ x y : Space d, ‖u x - u y‖ₑ ≤
        ENNReal.ofReal ((d : ℝ) * ‖x - y‖) * smoothJetNorm d m ⊤ u := by
      intro x y
      have hfd_top : eLpNorm (fderiv ℝ u) ⊤ volume ≤ (d : ℝ≥0∞) * smoothJetNorm d m ⊤ u := by
        refine (eLpNorm_fderiv_le_sup_partialDeriv hu ⊤).trans
          (mul_le_mul_of_nonneg_left (iSup_le fun i => ?_) bot_le)
        exact le_iSup (fun r : JetIdx d m => eLpNorm (partialDeriv d r.1.1 r.2 u) ⊤ volume)
          (⟨⟨1, Nat.lt_succ_of_le hm⟩, fun _ => i⟩ : JetIdx d m)
      have hfd_lt : eLpNorm (fderiv ℝ u) ⊤ volume ≠ ⊤ := by
        have hcs : HasCompactSupport (fderiv ℝ u) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
            ((subset_tsupport _).trans ((tsupport_fderiv_subset ℝ).trans hsupp))
        exact ((hu.continuous_fderiv (by simp)).memLp_of_hasCompactSupport hcs).eLpNorm_lt_top.ne
      set M : ℝ := (eLpNorm (fderiv ℝ u) ⊤ volume).toReal
      have hM_bound : ∀ z, ‖fderiv ℝ u z‖ ≤ M := by
        intro z
        have hcont : Continuous (fun w => ‖fderiv ℝ u w‖ₑ) :=
          (hu.continuous_fderiv (by simp)).enorm
        have hae : ∀ᵐ w ∂volume, ‖fderiv ℝ u w‖ₑ ≤ eLpNorm (fderiv ℝ u) ⊤ volume := by
          rw [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm]; exact ae_le_essSup
        have hle_enorm : ‖fderiv ℝ u z‖ₑ ≤ eLpNorm (fderiv ℝ u) ⊤ volume := by
          by_contra hlt
          push Not at hlt
          have hopen : IsOpen {w | eLpNorm (fderiv ℝ u) ⊤ volume < ‖fderiv ℝ u w‖ₑ} :=
            isOpen_lt continuous_const hcont
          have hpos : 0 < volume {w | eLpNorm (fderiv ℝ u) ⊤ volume < ‖fderiv ℝ u w‖ₑ} :=
            hopen.measure_pos volume ⟨z, hlt⟩
          have h0 : volume {w | eLpNorm (fderiv ℝ u) ⊤ volume < ‖fderiv ℝ u w‖ₑ} = 0 := by
            rw [ae_iff] at hae; simpa [not_le] using hae
          exact hpos.ne' h0
        have := ENNReal.toReal_mono hfd_lt hle_enorm
        simpa [M] using this
      have hmvt : ‖u x - u y‖ ≤ M * ‖x - y‖ := by
        apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
        · intro z _; exact (hu.differentiable (by simp)).differentiableAt
        · intro z _; exact hM_bound z
        · exact convex_univ
        · trivial
        · trivial
      rw [← ofReal_norm]
      calc ENNReal.ofReal ‖u x - u y‖
          ≤ ENNReal.ofReal (M * ‖x - y‖) := ENNReal.ofReal_le_ofReal hmvt
        _ = ENNReal.ofReal ‖x - y‖ * ENNReal.ofReal M := by
            rw [mul_comm, ENNReal.ofReal_mul (norm_nonneg _)]
        _ = ENNReal.ofReal ‖x - y‖ * eLpNorm (fderiv ℝ u) ⊤ volume := by
            rw [ENNReal.ofReal_toReal hfd_lt]
        _ ≤ ENNReal.ofReal ‖x - y‖ * ((d : ℝ≥0∞) * smoothJetNorm d m ⊤ u) :=
            mul_le_mul_of_nonneg_left hfd_top bot_le
        _ = ENNReal.ofReal ((d : ℝ) * ‖x - y‖) * smoothJetNorm d m ⊤ u := by
            rw [ENNReal.ofReal_mul hd_pos.le, ENNReal.ofReal_natCast]; ring
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [Real.rpow_one]
      calc ‖u x - u y‖ₑ ≤ ENNReal.ofReal ((d : ℝ) * ‖x - y‖) * smoothJetNorm d m ⊤ u := hlip x y
        _ ≤ ENNReal.ofReal (C * ‖x - y‖) * smoothJetNorm d m ⊤ u := by
            refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
            exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (norm_nonneg _)
    · by_cases hx : x ∈ closedBall (0 : Space d) R
      · let y : Space d := (2 * R) • EuclideanSpace.single ⟨0, hd⟩ 1
        have hy0 : u y = 0 := by
          by_contra hne
          have hmem : y ∈ closedBall (0 : Space d) R := hsupp (subset_tsupport u hne)
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith)] at hmem
          simp at hmem; linarith
        have hxy : ‖x - y‖ ≤ 3 * R := by
          have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
          have hyR : ‖y‖ = 2 * R := by
            simp [y, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 2 * R)]
          calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
            _ ≤ R + 2 * R := by linarith
            _ = 3 * R := by ring
        have h1 := hlip x y
        rw [hy0, sub_zero] at h1
        refine h1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)
        calc (d : ℝ) * ‖x - y‖ ≤ (d : ℝ) * (3 * R) :=
              mul_le_mul_of_nonneg_left hxy hd_pos.le
          _ = 3 * R * (d : ℝ) := by ring
          _ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
      · have hx0 : u x = 0 := by
          by_contra hne; exact hx (hsupp (subset_tsupport u hne))
        simp [hx0]
  · -- Case 1 ≤ q < ⊤ and m > d / q
    -- Choose s > d so that (m - 1) derivatives land in L^s by smooth_sobolev_fin, then Morrey!
    have hm_sub : q⁻¹.toReal - ((m - 1 : ℕ) : ℝ) / (d : ℝ) < (d : ℝ)⁻¹ := by
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm, Nat.cast_one]
      rw [hcast, sub_div, one_div]
      have hdiv : q⁻¹.toReal < (m : ℝ) / (d : ℝ) := (lt_div_iff₀' hd_pos).mpr hmq
      linarith
    let inv_s : ℝ := (max (q⁻¹.toReal - ((m - 1 : ℕ) : ℝ) / (d : ℝ)) 0 + (d : ℝ)⁻¹) / 2
    have hinv_pos : 0 < inv_s := by
      dsimp only [inv_s]
      have : 0 ≤ max (q⁻¹.toReal - ((m - 1 : ℕ) : ℝ) / (d : ℝ)) 0 := le_max_right _ _
      have : (0 : ℝ) < (d : ℝ)⁻¹ := by positivity
      linarith
    have hinv_lt_d : inv_s < (d : ℝ)⁻¹ := by
      dsimp only [inv_s]
      have h1 : max (q⁻¹.toReal - ((m - 1 : ℕ) : ℝ) / (d : ℝ)) 0 < (d : ℝ)⁻¹ :=
        max_lt hm_sub (by positivity)
      linarith
    have hinv_gt_max : max (q⁻¹.toReal - ((m - 1 : ℕ) : ℝ) / (d : ℝ)) 0 < inv_s := by
      dsimp only [inv_s]
      have h1 : max (q⁻¹.toReal - ((m - 1 : ℕ) : ℝ) / (d : ℝ)) 0 < (d : ℝ)⁻¹ :=
        max_lt hm_sub (by positivity)
      linarith
    let s_real : ℝ := inv_s⁻¹
    have hs_gt_d : (d : ℝ) < s_real := by
      exact (lt_inv_comm₀ hd_pos hinv_pos).mpr hinv_lt_d
    have hs_pos : 0 < s_real := lt_trans hd_pos hs_gt_d
    have hs_gt1 : 1 < s_real := lt_of_le_of_lt (by exact_mod_cast hd) hs_gt_d
    let s : ℝ≥0∞ := ENNReal.ofReal s_real
    have hs1 : (1 : ℝ≥0∞) ≤ s := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs_gt1.le
    have : Fact (1 ≤ s) := ⟨hs1⟩
    have hs_top : s ≠ ⊤ := ENNReal.ofReal_ne_top
    have hs_inv : s⁻¹.toReal = inv_s := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hs_pos.le, inv_inv]
    obtain ⟨C_m, hC_m_pos, hC_m⟩ := morrey_ineq hd hs_gt_d
    -- Bound eLpNorm (fderiv u) s volume ≤ C_s * smoothJetNorm d m q u
    have hfd_bound : ∃ C_s > 0, ∀ u : Space d → ℝ,
        ContDiff ℝ ∞ u → tsupport u ⊆ closedBall (0 : Space d) R →
        eLpNorm (fderiv ℝ u) s volume ≤ ENNReal.ofReal C_s * smoothJetNorm d m q u := by
      by_cases hm1 : m = 1
      · subst hm1
        -- Here m = 1, so q > d and s_real < q (since inv_s > q⁻¹.toReal)!
        have hsq : s ≤ q := (le_iff_inv_toReal_le hs1 hq1).mpr (by
          rw [hs_inv]
          have hle : q⁻¹.toReal ≤ max (q⁻¹.toReal - ((1 - 1 : ℕ) : ℝ) / (d : ℝ)) 0 := by simp
          exact le_of_lt (lt_of_le_of_lt hle hinv_gt_max))
        obtain ⟨C₀, hC₀_pos, hC₀⟩ := smooth_sobolev_fin hd 0 q s hs_top R hR (Or.inl ⟨rfl, hsq⟩)
        refine ⟨(d : ℝ) * C₀, by positivity, fun u hu hsupp => ?_⟩
        calc eLpNorm (fderiv ℝ u) s volume
            ≤ (d : ℝ≥0∞) * ⨆ i : Fin d, eLpNorm (partialDeriv d 1 (fun _ => i) u) s volume :=
              eLpNorm_fderiv_le_sup_partialDeriv hu s
          _ ≤ (d : ℝ≥0∞) * (ENNReal.ofReal C₀ * smoothJetNorm d 1 q u) := by
              refine mul_le_mul_of_nonneg_left (iSup_le fun i => ?_) bot_le
              have h1 := hC₀ (partialDeriv d 1 (fun _ => i) u) (partialDeriv_contDiff 1 (fun _ => i) hu)
                ((tsupport_partialDeriv_one_subset i u).trans hsupp)
              exact h1.trans (mul_le_mul_of_nonneg_left (smoothJetNorm_partialDeriv_le hu i) bot_le)
          _ = ENNReal.ofReal ((d : ℝ) * C₀) * smoothJetNorm d 1 q u := by
              rw [← mul_assoc, ENNReal.ofReal_mul hd_pos.le, ENNReal.ofReal_natCast]
      · have hm2 : 1 ≤ m - 1 := by omega
        have hm_eq : (m - 1) + 1 = m := by omega
        obtain ⟨C₀, hC₀_pos, hC₀⟩ := smooth_sobolev_fin hd (m - 1) q s hs_top R hR
          (Or.inr ⟨hm2, by rw [hs_inv]; exact hinv_gt_max⟩)
        refine ⟨(d : ℝ) * C₀, by positivity, fun u hu hsupp => ?_⟩
        calc eLpNorm (fderiv ℝ u) s volume
            ≤ (d : ℝ≥0∞) * ⨆ i : Fin d, eLpNorm (partialDeriv d 1 (fun _ => i) u) s volume :=
              eLpNorm_fderiv_le_sup_partialDeriv hu s
          _ ≤ (d : ℝ≥0∞) * (ENNReal.ofReal C₀ * smoothJetNorm d m q u) := by
              refine mul_le_mul_of_nonneg_left (iSup_le fun i => ?_) bot_le
              have h1 := hC₀ (partialDeriv d 1 (fun _ => i) u) (partialDeriv_contDiff 1 (fun _ => i) hu)
                ((tsupport_partialDeriv_one_subset i u).trans hsupp)
              have h2 := smoothJetNorm_partialDeriv_le (m := m - 1) (q := q) hu i
              rw [hm_eq] at h2
              exact h1.trans (mul_le_mul_of_nonneg_left h2 bot_le)
          _ = ENNReal.ofReal ((d : ℝ) * C₀) * smoothJetNorm d m q u := by
              rw [← mul_assoc, ENNReal.ofReal_mul hd_pos.le, ENNReal.ofReal_natCast]
    obtain ⟨C_s, hC_s_pos, hC_s⟩ := hfd_bound
    let α : ℝ := 1 - (d : ℝ) / s_real
    have hα_pos : 0 < α := by rw [sub_pos, div_lt_one hs_pos]; exact hs_gt_d
    let C : ℝ := max (C_m * C_s) (C_m * C_s * (3 * R) ^ α)
    refine ⟨α, hα_pos, C, by positivity, fun u hu hsupp => ?_⟩
    have hcs : HasCompactSupport u :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
        ((subset_tsupport u).trans hsupp)
    have hhold : ∀ x y : Space d,
        ‖u x - u y‖ₑ ≤ ENNReal.ofReal (C_m * C_s * ‖x - y‖ ^ α) * smoothJetNorm d m q u := by
      intro x y
      calc ‖u x - u y‖ₑ
          ≤ ENNReal.ofReal (C_m * ‖x - y‖ ^ α) * eLpNorm (fderiv ℝ u) s volume :=
            hC_m u hu hcs x y
        _ ≤ ENNReal.ofReal (C_m * ‖x - y‖ ^ α) * (ENNReal.ofReal C_s * smoothJetNorm d m q u) :=
            mul_le_mul_of_nonneg_left (hC_s u hu hsupp) bot_le
        _ = ENNReal.ofReal (C_m * C_s * ‖x - y‖ ^ α) * smoothJetNorm d m q u := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · refine (hhold x y).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
    · by_cases hx : x ∈ closedBall (0 : Space d) R
      · let y : Space d := (2 * R) • EuclideanSpace.single ⟨0, hd⟩ 1
        have hy0 : u y = 0 := by
          by_contra hne
          have hmem : y ∈ closedBall (0 : Space d) R := hsupp (subset_tsupport u hne)
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith)] at hmem
          simp at hmem; linarith
        have hxy : ‖x - y‖ ≤ 3 * R := by
          have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
          have hyR : ‖y‖ = 2 * R := by
            simp [y, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 2 * R)]
          calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
            _ ≤ R + 2 * R := by linarith
            _ = 3 * R := by ring
        have h1 := hhold x y
        rw [hy0, sub_zero] at h1
        refine h1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)
        calc C_m * C_s * ‖x - y‖ ^ α
            ≤ C_m * C_s * (3 * R) ^ α :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (norm_nonneg _) hxy hα_pos.le) (by positivity)
          _ ≤ C := le_max_right _ _
      · have hx0 : u x = 0 := by
          by_contra hne; exact hx (hsupp (subset_tsupport u hne))
        simp [hx0]

/-! ## Section 6: Weak Local Sobolev Bounds and Local Compactness -/

noncomputable def stdBump (d : ℕ) (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : Space d) :=
  ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩

noncomputable def mollify {d : ℕ} (ε : ℝ) (hε : 0 < ε) (g : Space d → ℝ) : Space d → ℝ :=
  (stdBump d ε hε).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g

lemma mollify_contDiff {d : ℕ} {ε : ℝ} (hε : 0 < ε) {g : Space d → ℝ}
    (hg : LocallyIntegrable g volume) : ContDiff ℝ ∞ (mollify ε hε g) :=
  (stdBump d ε hε).hasCompactSupport_normed.contDiff_convolution_left _
    (stdBump d ε hε).contDiff_normed hg

lemma mollify_congr_ae {d : ℕ} {ε : ℝ} (hε : 0 < ε) {g₁ g₂ : Space d → ℝ}
    (h : g₁ =ᵐ[volume] g₂) (x : Space d) :
    mollify ε hε g₁ x = mollify ε hε g₂ x := by
  dsimp only [mollify, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hmp : MeasurePreserving (fun y : Space d => x - y) volume volume :=
    Measure.measurePreserving_sub_left volume x
  refine integral_congr_ae ?_
  filter_upwards [hmp.quasiMeasurePreserving.ae h] with y hy
  rw [hy]

lemma tsupport_mollify_subset {d : ℕ} {ε R : ℝ} (hε : 0 < ε) {x₀ : Space d} {g : Space d → ℝ}
    (hzero : ∀ᵐ x ∂volume, x ∉ closedBall x₀ R → g x = 0) :
    tsupport (mollify ε hε g) ⊆ closedBall x₀ (R + ε) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  by_contra hx_out
  rw [mem_closedBall, dist_eq_norm, not_le] at hx_out
  have hmp : MeasurePreserving (fun y : Space d => x - y) volume volume :=
    Measure.measurePreserving_sub_left volume x
  have hae0 : ∀ᵐ y ∂volume, (stdBump d ε hε).normed volume y * g (x - y) = 0 := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hzero] with y hy
    by_cases hyb : y ∈ ball (0 : Space d) ε
    · have hy_norm : ‖y‖ < ε := mem_ball_zero_iff.mp hyb
      have hnot : x - y ∉ closedBall x₀ R := by
        rw [mem_closedBall, dist_eq_norm, not_le]
        have htri : ‖x - x₀‖ ≤ ‖(x - y) - x₀‖ + ‖y‖ := by
          have : x - x₀ = ((x - y) - x₀) + y := by abel
          rw [this]; exact norm_add_le _ _
        linarith
      rw [hy hnot, mul_zero]
    · have hρ0 : (stdBump d ε hε).normed volume y = 0 := by
        by_contra hne
        have hmem : y ∈ Function.support ((stdBump d ε hε).normed volume) := hne
        rw [(stdBump d ε hε).support_normed_eq] at hmem
        exact hyb hmem
      rw [hρ0, zero_mul]
  have hval0 : mollify ε hε g x = 0 := by
    dsimp only [mollify, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [integral_congr_ae hae0, integral_zero]
  exact hx hval0

lemma mollify_comm {d : ℕ} {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {g : Space d → ℝ} (hg : LocallyIntegrable g volume) (x : Space d) :
    mollify ε₁ hε₁ (mollify ε₂ hε₂ g) x = mollify ε₂ hε₂ (mollify ε₁ hε₁ g) x := by
  set ρ₁ := (stdBump d ε₁ hε₁).normed volume
  set ρ₂ := (stdBump d ε₂ hε₂).normed volume
  have hρ₁_c : Continuous ρ₁ := (stdBump d ε₁ hε₁).continuous_normed
  have hρ₂_c : Continuous ρ₂ := (stdBump d ε₂ hε₂).continuous_normed
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : Space d) ε₁).exists_bound_of_continuousOn hρ₁_c.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : Space d) ε₂).exists_bound_of_continuousOn hρ₂_c.continuousOn
  have hρ₁_supp : ∀ y, y ∉ closedBall (0 : Space d) ε₁ → ρ₁ y = 0 := by
    intro y hy; by_contra hne
    have hmem : y ∈ Function.support ρ₁ := hne
    rw [(stdBump d ε₁ hε₁).support_normed_eq] at hmem
    exact hy (ball_subset_closedBall hmem)
  have hρ₂_supp : ∀ z, z ∉ closedBall (0 : Space d) ε₂ → ρ₂ z = 0 := by
    intro z hz; by_contra hne
    have hmem : z ∈ Function.support ρ₂ := hne
    rw [(stdBump d ε₂ hε₂).support_normed_eq] at hmem
    exact hz (ball_subset_closedBall hmem)
  have hρ₁_bd : ∀ y, ‖ρ₁ y‖ ≤ max M₁ 0 := fun y => by
    by_cases hy : y ∈ closedBall (0 : Space d) ε₁
    · exact (hM₁ y hy).trans (le_max_left _ _)
    · rw [hρ₁_supp y hy, norm_zero]; exact le_max_right _ _
  have hρ₂_bd : ∀ z, ‖ρ₂ z‖ ≤ max M₂ 0 := fun z => by
    by_cases hz : z ∈ closedBall (0 : Space d) ε₂
    · exact (hM₂ z hz).trans (le_max_left _ _)
    · rw [hρ₂_supp z hz, norm_zero]; exact le_max_right _ _
  let F : Space d × Space d → ℝ := fun p => ρ₁ p.1 * (ρ₂ p.2 * g (x - p.1 - p.2))
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    have hmp : MeasurePreserving (fun p : Space d × Space d => (p.1, x - p.1 - p.2))
        (volume.prod volume) (volume.prod volume) := by
      have h1 : MeasurePreserving (fun p : Space d × Space d => (p.1, x - p.2))
          (volume.prod volume) (volume.prod volume) :=
        (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume x)
      have h2 : MeasurePreserving (fun p : Space d × Space d => (p.1, p.2 - p.1))
          (volume.prod volume) (volume.prod volume) := by
        have hswap := Measure.measurePreserving_swap
          (μ := (volume : Measure (Space d))) (ν := (volume : Measure (Space d)))
        have hsub := MeasureTheory.measurePreserving_sub_prod (volume : Measure (Space d)) volume
        have hcomp := (hswap.comp hsub).comp hswap
        simpa [Function.comp_def, Prod.swap] using hcomp
      have hcomp := h2.comp h1
      have hEq : ((fun p : Space d × Space d => (p.1, p.2 - p.1)) ∘
          (fun p : Space d × Space d => (p.1, x - p.2))) =
          fun p : Space d × Space d => (p.1, x - p.1 - p.2) := by
        funext p; ext <;> simp [sub_right_comm]
      rwa [hEq] at hcomp
    have hg_prod : AEStronglyMeasurable (fun p : Space d × Space d => g (x - p.1 - p.2))
        (volume.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : Space d × Space d => g p.2) (volume.prod volume) :=
        hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact h1.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
    exact (hρ₁_c.comp continuous_fst).aestronglyMeasurable.mul
      ((hρ₂_c.comp continuous_snd).aestronglyMeasurable.mul hg_prod)
  have hF_fin : HasFiniteIntegral F (volume.prod volume) := by
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hF_meas.enorm]
    have hg_int : ∫⁻ w in closedBall x (ε₁ + ε₂), ‖g w‖ₑ < ⊤ :=
      (hg.integrableOn_isCompact (isCompact_closedBall x (ε₁ + ε₂))).2
    have hinner : ∀ y : Space d, ∫⁻ z, ‖F (y, z)‖ₑ ≤
        (closedBall (0 : Space d) ε₁).indicator
          (fun _ => ENNReal.ofReal (max M₁ 0 * max M₂ 0) * ∫⁻ w in closedBall x (ε₁ + ε₂), ‖g w‖ₑ) y := by
      intro y
      by_cases hy : y ∈ closedBall (0 : Space d) ε₁
      · rw [indicator_of_mem hy]
        have hy_norm : ‖y‖ ≤ ε₁ := mem_closedBall_zero_iff.mp hy
        calc ∫⁻ z, ‖F (y, z)‖ₑ
            ≤ ∫⁻ z in closedBall (0 : Space d) ε₂,
                ENNReal.ofReal (max M₁ 0 * max M₂ 0) * ‖g (x - y - z)‖ₑ := by
              rw [← lintegral_indicator measurableSet_closedBall]
              refine lintegral_mono fun z => ?_
              by_cases hz : z ∈ closedBall (0 : Space d) ε₂
              · rw [indicator_of_mem hz]
                simp only [F, enorm_mul, ← mul_assoc]
                refine mul_le_mul_of_nonneg_right ?_ bot_le
                rw [ENNReal.ofReal_mul (le_max_right _ _)]
                exact mul_le_mul' (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hρ₁_bd y))
                  (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hρ₂_bd z))
              · simp [indicator_of_notMem hz, F, hρ₂_supp z hz]
          _ = ENNReal.ofReal (max M₁ 0 * max M₂ 0) *
                ∫⁻ z in closedBall (0 : Space d) ε₂, ‖g (x - y - z)‖ₑ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (max M₁ 0 * max M₂ 0) *
                ∫⁻ w in closedBall x (ε₁ + ε₂), ‖g w‖ₑ := by
              refine mul_le_mul_of_nonneg_left ?_ bot_le
              have hmp : MeasurePreserving (fun z : Space d => (x - y) - z) volume volume :=
                Measure.measurePreserving_sub_left volume (x - y)
              rw [← lintegral_indicator measurableSet_closedBall,
                ← lintegral_indicator measurableSet_closedBall]
              calc ∫⁻ z, (closedBall (0 : Space d) ε₂).indicator (fun z => ‖g (x - y - z)‖ₑ) z
                  ≤ ∫⁻ z, (closedBall x (ε₁ + ε₂)).indicator (fun w => ‖g w‖ₑ) ((x - y) - z) := by
                    refine lintegral_mono fun z => ?_
                    by_cases hz : z ∈ closedBall (0 : Space d) ε₂
                    · have hmem : (x - y) - z ∈ closedBall x (ε₁ + ε₂) := by
                        rw [mem_closedBall, dist_eq_norm]
                        have hsub : (x - y) - z - x = -(y + z) := by abel
                        rw [hsub, norm_neg]
                        exact (norm_add_le y z).trans (add_le_add hy_norm (mem_closedBall_zero_iff.mp hz))
                      simp [indicator_of_mem hz, indicator_of_mem hmem]
                    · simp [indicator_of_notMem hz]
                _ = ∫⁻ w, (closedBall x (ε₁ + ε₂)).indicator (fun w => ‖g w‖ₑ) w :=
                    hmp.lintegral_comp_emb (MeasurableEquiv.subLeft (x - y)).measurableEmbedding _
      · rw [indicator_of_notMem hy]
        have h0 : ∀ z, ‖F (y, z)‖ₑ = 0 := fun z => by simp [F, hρ₁_supp y hy]
        simp [h0]
    calc ∫⁻ y, ∫⁻ z, ‖F (y, z)‖ₑ
        ≤ ∫⁻ y, (closedBall (0 : Space d) ε₁).indicator
            (fun _ => ENNReal.ofReal (max M₁ 0 * max M₂ 0) *
              ∫⁻ w in closedBall x (ε₁ + ε₂), ‖g w‖ₑ) y := lintegral_mono hinner
      _ = ENNReal.ofReal (max M₁ 0 * max M₂ 0) *
            (∫⁻ w in closedBall x (ε₁ + ε₂), ‖g w‖ₑ) * volume (closedBall (0 : Space d) ε₁) := by
          rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_int)
          measure_closedBall_lt_top
  have hF_int : Integrable F (volume.prod volume) := ⟨hF_meas, hF_fin⟩
  have hswap := MeasureTheory.integral_integral_swap (f := fun y z => ρ₁ y * (ρ₂ z * g (x - y - z))) hF_int
  calc mollify ε₁ hε₁ (mollify ε₂ hε₂ g) x
      = ∫ y, ρ₁ y * ∫ z, ρ₂ z * g (x - y - z) := rfl
    _ = ∫ y, ∫ z, ρ₁ y * (ρ₂ z * g (x - y - z)) := by
        congr 1; funext y; exact (integral_const_mul _ _).symm
    _ = ∫ z, ∫ y, ρ₁ y * (ρ₂ z * g (x - y - z)) := hswap
    _ = ∫ z, ∫ y, ρ₂ z * (ρ₁ y * g (x - z - y)) := by
        congr 1; funext z; congr 1; funext y; rw [sub_right_comm x y z]; ring
    _ = ∫ z, ρ₂ z * ∫ y, ρ₁ y * g (x - z - y) := by
        congr 1; funext z; exact integral_const_mul _ _
    _ = mollify ε₂ hε₂ (mollify ε₁ hε₁ g) x := rfl

lemma partialDeriv_comp_add_right {d : ℕ} :
    ∀ (m : ℕ) (α : Fin m → Fin d) {w : Space d → ℝ}, ContDiff ℝ ∞ w →
      ∀ x₀ x : Space d,
        partialDeriv d m α (fun z => w (z + x₀)) x = partialDeriv d m α w (x + x₀)
  | 0, _, _, _, _, _ => rfl
  | m + 1, α, w, hw, x₀, x => by
      have ih : partialDeriv d m (fun j => α j.succ) (fun z => w (z + x₀)) =
          fun z => partialDeriv d m (fun j => α j.succ) w (z + x₀) := by
        funext z; exact partialDeriv_comp_add_right m (fun j => α j.succ) hw x₀ z
      have hcd : ContDiff ℝ ∞ (partialDeriv d m (fun j => α j.succ) w) :=
        partialDeriv_contDiff m (fun j => α j.succ) hw
      change fderiv ℝ (partialDeriv d m (fun j => α j.succ) (fun z => w (z + x₀))) x
          (EuclideanSpace.single (α 0) 1) =
        fderiv ℝ (partialDeriv d m (fun j => α j.succ) w) (x + x₀)
          (EuclideanSpace.single (α 0) 1)
      rw [ih, fderiv_comp_add_right]

noncomputable def weakJetNorm (d k : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (v : WeightedSobolev d k q) : ℝ≥0∞ :=
  ⨆ i : JetIdx d k, eLpNorm (fun x => sobolevDeriv v i.1 i.2 x) q volume

lemma weakJetNorm_le_norm {d k : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (v : WeightedSobolev d k q) :
    weakJetNorm d k q v ≤ ENNReal.ofReal ‖v‖ := by
  refine iSup_le fun i => ?_
  calc eLpNorm (fun x => sobolevDeriv v i.1 i.2 x) q volume
      ≤ eLpNorm (fun x => sobolevDeriv v i.1 i.2 x) q (weightedMeasure d) :=
        eLpNorm_mono_measure _ (volume_le_weightedMeasure d)
    _ = ENNReal.ofReal ‖sobolevDeriv v i.1 i.2‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    _ ≤ ENNReal.ofReal ‖v‖ := by
        refine ENNReal.ofReal_le_ofReal ?_
        exact PiLp.norm_apply_le v.1 i

lemma smoothJetNorm_mollify_shift_le {d k : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {ε : ℝ} (hε : 0 < ε) (v : WeightedSobolev d k q) (x₀ : Space d) :
    smoothJetNorm d k q (fun z => mollify ε hε (fun y => sobolevVal v y) (z + x₀)) ≤
      weakJetNorm d k q v := by
  have hw_cd : ContDiff ℝ ∞ (mollify ε hε (fun y => sobolevVal v y)) :=
    mollify_contDiff hε (lp_locallyIntegrable_volume (sobolevVal v))
  refine iSup_le fun i => ?_
  have hshift : partialDeriv d i.1.1 i.2
      (fun z => mollify ε hε (fun y => sobolevVal v y) (z + x₀)) =
      fun z => partialDeriv d i.1.1 i.2 (mollify ε hε (fun y => sobolevVal v y)) (z + x₀) := by
    funext z; exact partialDeriv_comp_add_right i.1.1 i.2 hw_cd x₀ z
  rw [hshift]
  have hmp : MeasurePreserving (fun z : Space d => z + x₀) volume volume :=
    measurePreserving_add_right volume x₀
  have hpres : eLpNorm
      (fun z => partialDeriv d i.1.1 i.2 (mollify ε hε (fun y => sobolevVal v y)) (z + x₀)) q volume =
      eLpNorm (partialDeriv d i.1.1 i.2 (mollify ε hε (fun y => sobolevVal v y))) q volume :=
    eLpNorm_comp_measurePreserving
      (partialDeriv_contDiff i.1.1 i.2 hw_cd).continuous.aestronglyMeasurable hmp
  rw [hpres]
  dsimp only [mollify]
  rw [partialDeriv_mollify_weak (stdBump d ε hε).contDiff_normed
    (stdBump d ε hε).hasCompactSupport_normed v i.1 i.2]
  calc eLpNorm (mollify ε hε (fun x => sobolevDeriv v i.1 i.2 x)) q volume
      ≤ eLpNorm (fun x => sobolevDeriv v i.1 i.2 x) q volume :=
        eLpNorm_convolution_le_of_prob (stdBump d ε hε).continuous_normed
          (stdBump d ε hε).hasCompactSupport_normed (stdBump d ε hε).nonneg_normed
          (stdBump d ε hε).integral_normed (lp_locallyIntegrable_volume (sobolevDeriv v i.1 i.2)) q
    _ ≤ weakJetNorm d k q v :=
        le_iSup (fun j : JetIdx d k => eLpNorm (fun x => sobolevDeriv v j.1 j.2 x) q volume) i

lemma exists_bound_partialDeriv {d k : ℕ} {χ : Space d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hcs : HasCompactSupport χ) :
    ∃ M ≥ 0, ∀ (j : Fin (k + 1)) (δ : Fin j.1 → Fin d) (x : Space d),
      |partialDeriv d j.1 δ χ x| ≤ M := by
  have hbd : ∀ i : JetIdx d k, ∃ M ≥ 0, ∀ x : Space d, |partialDeriv d i.1.1 i.2 χ x| ≤ M := by
    intro i
    obtain ⟨hcd, hcsi⟩ := partialDeriv_contDiff_hasCompactSupport i.1.1 i.2 hχ hcs
    obtain ⟨C, hC⟩ := hcd.continuous.bounded_above_of_compact_support hcsi
    refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
    rw [← Real.norm_eq_abs]
    exact (hC x).trans (le_max_left _ _)
  choose M hM_nn hM using hbd
  have hne : (Finset.univ : Finset (JetIdx d k)).Nonempty :=
    ⟨⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩, Finset.mem_univ _⟩
  refine ⟨Finset.univ.sup' hne M, ?_, fun j δ x => ?_⟩
  · exact (hM_nn ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩).trans
      (Finset.le_sup' M (Finset.mem_univ _))
  · exact (hM ⟨j, δ⟩ x).trans (Finset.le_sup' M (Finset.mem_univ (⟨j, δ⟩ : JetIdx d k)))

lemma weakJetNorm_mulSmooth_le {d k : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {χ : Space d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcs : HasCompactSupport χ)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ (j : Fin (k + 1)) (δ : Fin j.1 → Fin d) (x : Space d), |partialDeriv d j.1 δ χ x| ≤ M)
    (u : WeightedSobolev d k q) :
    weakJetNorm d k q (mulSmooth hχ hcs u) ≤
      ENNReal.ofReal ((2 ^ k : ℝ) * M) *
        ⨆ i : JetIdx d k, eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q (volume.restrict (tsupport χ)) := by
  refine iSup_le fun j => ?_
  have h1 := mulSmooth_deriv_bound hχ hcs hM_nn hM u j.1 j.2
  have h2 : (2 ^ j.1.1 : ℝ) * M ≤ (2 ^ k : ℝ) * M := by
    refine mul_le_mul_of_nonneg_right ?_ hM_nn
    exact pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp j.1.2)
  have h3 : (Finset.univ.sup fun i : JetIdx d k =>
      eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q (volume.restrict (tsupport χ))) ≤
      ⨆ i : JetIdx d k, eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q (volume.restrict (tsupport χ)) :=
    Finset.sup_le fun i _ =>
      le_iSup (fun r : JetIdx d k =>
        eLpNorm (fun x => sobolevDeriv u r.1 r.2 x) q (volume.restrict (tsupport χ))) i
  exact h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal h2) h3)

/-- Helper: sequence of standard mollifier bumps with radii 1 / (n + 1). -/
noncomputable def stdBumpSeq (d : ℕ) (n : ℕ) : ContDiffBump (0 : Space d) :=
  stdBump d (1 / ((n : ℝ) + 1)) (by positivity)

lemma stdBumpSeq_rOut_tendsto (d : ℕ) :
    Tendsto (fun n : ℕ => (stdBumpSeq d n).rOut) atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma stdBumpSeq_ratio (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, (stdBumpSeq d n).rOut ≤ 2 * (stdBumpSeq d n).rIn :=
  Eventually.of_forall fun n => by
    simp only [stdBumpSeq, stdBump]
    linarith

lemma weak_sobolev_fin {d k : ℕ} (hd : 1 ≤ d) {q s : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ s)]
    (hs_top : s ≠ ⊤) (R : ℝ) (hR : 0 < R)
    (hcond : (k = 0 ∧ s ≤ q) ∨ (1 ≤ k ∧ max (q⁻¹.toReal - (k : ℝ) / (d : ℝ)) 0 < s⁻¹.toReal)) :
    ∃ C > 0, ∀ (x₀ : Space d) (v : WeightedSobolev d k q),
      (∀ᵐ x ∂volume, x ∉ closedBall x₀ R → sobolevVal v x = 0) →
      eLpNorm (fun x => sobolevVal v x) s volume ≤ ENNReal.ofReal C * weakJetNorm d k q v := by
  have hs1 : (1 : ℝ≥0∞) ≤ s := Fact.out
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs1).ne'
  have hs_pos : 0 < s.toReal := ENNReal.toReal_pos hs0 hs_top
  obtain ⟨C, hC_pos, hC⟩ := smooth_sobolev_fin hd k q s hs_top (R + 1) (by linarith) hcond
  refine ⟨C, hC_pos, fun x₀ v hzero => ?_⟩
  let w : ℕ → Space d → ℝ := fun n =>
    mollify (1 / ((n : ℝ) + 1)) (by positivity) (fun y => sobolevVal v y)
  have hw_le : ∀ n, eLpNorm (w n) s volume ≤ ENNReal.ofReal C * weakJetNorm d k q v := by
    intro n
    let εn : ℝ := 1 / ((n : ℝ) + 1)
    have hεn_pos : 0 < εn := by positivity
    have hεn_le1 : εn ≤ 1 := by
      dsimp only [εn]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    let ws : Space d → ℝ := fun z => w n (z + x₀)
    have hws_cd : ContDiff ℝ ∞ ws :=
      (mollify_contDiff hεn_pos (lp_locallyIntegrable_volume (sobolevVal v))).comp
        (contDiff_id.add contDiff_const)
    have hws_supp : tsupport ws ⊆ closedBall (0 : Space d) (R + 1) := by
      have h1 : tsupport (w n) ⊆ closedBall x₀ (R + 1) :=
        (tsupport_mollify_subset hεn_pos hzero).trans (closedBall_subset_closedBall (by linarith))
      refine closure_minimal (fun z hz => ?_) isClosed_closedBall
      have hmem : z + x₀ ∈ closedBall x₀ (R + 1) := h1 (subset_tsupport (w n) hz)
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right] at hmem
      exact mem_closedBall_zero_iff.mpr hmem
    have hmp : MeasurePreserving (fun z : Space d => z + x₀) volume volume :=
      measurePreserving_add_right volume x₀
    have hpres : eLpNorm ws s volume = eLpNorm (w n) s volume :=
      eLpNorm_comp_measurePreserving (mollify_contDiff hεn_pos
        (lp_locallyIntegrable_volume (sobolevVal v))).continuous.aestronglyMeasurable hmp
    rw [← hpres]
    exact (hC ws hws_cd hws_supp).trans
      (mul_le_mul_of_nonneg_left (smoothJetNorm_mollify_shift_le hεn_pos v x₀) bot_le)
  have hae_lim : ∀ᵐ x ∂volume, Tendsto (fun n => w n x) atTop (𝓝 (sobolevVal v x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (stdBumpSeq_rOut_tendsto d) (stdBumpSeq_ratio d)
      (lp_locallyIntegrable_volume (sobolevVal v))
  have hae_pow : ∀ᵐ x ∂volume,
      ‖sobolevVal v x‖ₑ ^ s.toReal = liminf (fun n => ‖w n x‖ₑ ^ s.toReal) atTop := by
    filter_upwards [hae_lim] with x hx
    have hcont : Continuous (fun t : ℝ => ‖t‖ₑ ^ s.toReal) :=
      (ENNReal.continuous_rpow_const (y := s.toReal)).comp continuous_enorm
    exact ((hcont.tendsto _).comp hx).liminf_eq.symm
  have hmeas_w : ∀ n, Measurable (fun x => ‖w n x‖ₑ ^ s.toReal) := fun n =>
    ((mollify_contDiff (by positivity)
      (lp_locallyIntegrable_volume (sobolevVal v))).continuous.measurable.enorm).pow_const _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hs0 hs_top]
  have hlint_le : ∫⁻ x, ‖sobolevVal v x‖ₑ ^ s.toReal ≤
      (ENNReal.ofReal C * weakJetNorm d k q v) ^ s.toReal := by
    calc ∫⁻ x, ‖sobolevVal v x‖ₑ ^ s.toReal
        = ∫⁻ x, liminf (fun n => ‖w n x‖ₑ ^ s.toReal) atTop := lintegral_congr_ae hae_pow
      _ ≤ liminf (fun n => ∫⁻ x, ‖w n x‖ₑ ^ s.toReal) atTop := lintegral_liminf_le hmeas_w
      _ ≤ (ENNReal.ofReal C * weakJetNorm d k q v) ^ s.toReal := by
          refine liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently
          have h1 := hw_le n
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hs0 hs_top] at h1
          have h2 := ENNReal.rpow_le_rpow h1 hs_pos.le
          rwa [← ENNReal.rpow_mul, one_div_mul_cancel hs_pos.ne', ENNReal.rpow_one] at h2
  have hpow := ENNReal.rpow_le_rpow hlint_le (by positivity : 0 ≤ 1 / s.toReal)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hs_pos.ne', ENNReal.rpow_one] at hpow

lemma weak_sobolev_top_and_mollify {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hkq : (d : ℝ) * q⁻¹.toReal < (k : ℝ)) (R : ℝ) (hR : 0 < R) :
    ∃ (α : ℝ), 0 < α ∧ ∃ C > 0, ∀ (x₀ : Space d) (v : WeightedSobolev d k q),
      (∀ᵐ x ∂volume, x ∉ closedBall x₀ R → sobolevVal v x = 0) →
      eLpNorm (fun x => sobolevVal v x) ⊤ volume ≤ ENNReal.ofReal C * weakJetNorm d k q v ∧
      ∀ (ε : ℝ) (hε : 0 < ε),
        eLpNorm (fun x => mollify ε hε (fun y => sobolevVal v y) x - sobolevVal v x) ⊤ volume ≤
          ENNReal.ofReal (C * ε ^ α) * weakJetNorm d k q v := by
  obtain ⟨α, hα_pos, C, hC_pos, hC⟩ := smooth_sobolev_holder hd hk q hkq (R + 1) (by linarith)
  refine ⟨α, hα_pos, C, hC_pos, fun x₀ v hzero => ?_⟩
  let w : ℕ → Space d → ℝ := fun n =>
    mollify (1 / ((n : ℝ) + 1)) (by positivity) (fun y => sobolevVal v y)
  have hw_bounds : ∀ n,
      (∀ x y : Space d, ‖w n x - w n y‖ₑ ≤
        ENNReal.ofReal (C * ‖x - y‖ ^ α) * weakJetNorm d k q v) ∧
      (∀ x : Space d, ‖w n x‖ₑ ≤ ENNReal.ofReal C * weakJetNorm d k q v) := by
    intro n
    let εn : ℝ := 1 / ((n : ℝ) + 1)
    have hεn_pos : 0 < εn := by positivity
    have hεn_le1 : εn ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    let ws : Space d → ℝ := fun z => w n (z + x₀)
    have hws_cd : ContDiff ℝ ∞ ws :=
      (mollify_contDiff hεn_pos (lp_locallyIntegrable_volume (sobolevVal v))).comp
        (contDiff_id.add contDiff_const)
    have hws_supp : tsupport ws ⊆ closedBall (0 : Space d) (R + 1) := by
      have h1 : tsupport (w n) ⊆ closedBall x₀ (R + 1) :=
        (tsupport_mollify_subset hεn_pos hzero).trans (closedBall_subset_closedBall (by linarith))
      refine closure_minimal (fun z hz => ?_) isClosed_closedBall
      have hmem : z + x₀ ∈ closedBall x₀ (R + 1) := h1 (subset_tsupport (w n) hz)
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right] at hmem
      exact mem_closedBall_zero_iff.mpr hmem
    have ⟨hhold, hsup⟩ := hC ws hws_cd hws_supp
    have hjet := smoothJetNorm_mollify_shift_le hεn_pos v x₀
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · have h1 := hhold (x - x₀) (y - x₀)
      have hsub1 : (x - x₀) + x₀ = x := sub_add_cancel x x₀
      have hsub2 : (y - x₀) + x₀ = y := sub_add_cancel y x₀
      have hsub3 : (x - x₀) - (y - x₀) = x - y := sub_sub_sub_cancel_right x y x₀
      simp only [ws, hsub1, hsub2, hsub3] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hjet bot_le)
    · have h1 := hsup (x - x₀)
      simp only [ws, sub_add_cancel] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hjet bot_le)
  have hae_lim : ∀ᵐ x ∂volume, Tendsto (fun n => w n x) atTop (𝓝 (sobolevVal v x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (stdBumpSeq_rOut_tendsto d) (stdBumpSeq_ratio d)
      (lp_locallyIntegrable_volume (sobolevVal v))
  refine ⟨?_, fun ε hε => ?_⟩
  · rw [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hae_lim] with x hx
    exact le_of_tendsto (continuous_enorm.tendsto _ |>.comp hx)
      (Eventually.of_forall fun n => (hw_bounds n).2 x)
  · rw [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm]
    refine essSup_le_of_ae_le _ ?_
    have hφ_lint : ∫⁻ y, ENNReal.ofReal ((stdBump d ε hε).normed volume y) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((stdBump d ε hε).continuous_normed.integrable_of_hasCompactSupport
          (stdBump d ε hε).hasCompactSupport_normed)
        (Eventually.of_forall (stdBump d ε hε).nonneg_normed),
        (stdBump d ε hε).integral_normed, ENNReal.ofReal_one]
    have hε_cont : Continuous (mollify ε hε (fun y => sobolevVal v y)) :=
      (mollify_contDiff hε (lp_locallyIntegrable_volume (sobolevVal v))).continuous
    filter_upwards [hae_lim] with x hx
    have hlim_moll : Tendsto (fun n => mollify ε hε (w n) x) atTop
        (𝓝 (mollify ε hε (fun y => sobolevVal v y) x)) := by
      have hcomm : (fun n => mollify ε hε (w n) x) =
          fun n => ((stdBumpSeq d n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (mollify ε hε (fun y => sobolevVal v y))) x := by
        funext n
        exact mollify_comm hε (by positivity) (lp_locallyIntegrable_volume (sobolevVal v)) x
      rw [hcomm]
      exact ContDiffBump.convolution_tendsto_right_of_continuous (stdBumpSeq_rOut_tendsto d) hε_cont x
    have hdiff_lim : Tendsto (fun n => mollify ε hε (w n) x - w n x) atTop
        (𝓝 (mollify ε hε (fun y => sobolevVal v y) x - sobolevVal v x)) :=
      hlim_moll.sub hx
    refine le_of_tendsto (continuous_enorm.tendsto _ |>.comp hdiff_lim)
      (Eventually.of_forall fun n => ?_)
    have hw_cont : Continuous (w n) :=
      (mollify_contDiff (by positivity) (lp_locallyIntegrable_volume (sobolevVal v))).continuous
    have hdiff_eq : mollify ε hε (w n) x - w n x =
        ∫ y, (stdBump d ε hε).normed volume y * (w n (x - y) - w n x) := by
      have hint1 : Integrable (fun y => (stdBump d ε hε).normed volume y * w n (x - y)) volume :=
        (stdBump d ε hε).hasCompactSupport_normed.convolutionExists_left
          (ContinuousLinearMap.lsmul ℝ ℝ) (stdBump d ε hε).continuous_normed
          hw_cont.locallyIntegrable x
      have hint2 : Integrable (fun y => (stdBump d ε hε).normed volume y * w n x) volume :=
        ((stdBump d ε hε).continuous_normed.integrable_of_hasCompactSupport
          (stdBump d ε hε).hasCompactSupport_normed).mul_const _
      calc mollify ε hε (w n) x - w n x
          = (∫ y, (stdBump d ε hε).normed volume y * w n (x - y)) -
              (∫ y, (stdBump d ε hε).normed volume y) * w n x := by
            rw [(stdBump d ε hε).integral_normed, one_mul]; rfl
        _ = (∫ y, (stdBump d ε hε).normed volume y * w n (x - y)) -
              ∫ y, (stdBump d ε hε).normed volume y * w n x := by rw [integral_mul_const]
        _ = ∫ y, ((stdBump d ε hε).normed volume y * w n (x - y) -
              (stdBump d ε hε).normed volume y * w n x) := (integral_sub hint1 hint2).symm
        _ = ∫ y, (stdBump d ε hε).normed volume y * (w n (x - y) - w n x) := by
            congr 1; funext y; ring
    change ‖mollify ε hε (w n) x - w n x‖ₑ ≤ _
    rw [hdiff_eq]
    calc ‖∫ y, (stdBump d ε hε).normed volume y * (w n (x - y) - w n x)‖ₑ
        ≤ ∫⁻ y, ‖(stdBump d ε hε).normed volume y * (w n (x - y) - w n x)‖ₑ :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y, ENNReal.ofReal ((stdBump d ε hε).normed volume y) *
            (ENNReal.ofReal (C * ε ^ α) * weakJetNorm d k q v) := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ ball (0 : Space d) ε
          · have hy_norm : ‖y‖ ≤ ε := (mem_ball_zero_iff.mp hy).le
            rw [enorm_mul, ← ofReal_norm, Real.norm_of_nonneg ((stdBump d ε hε).nonneg_normed y)]
            refine mul_le_mul_of_nonneg_left ?_ bot_le
            have h1 := (hw_bounds n).1 (x - y) x
            have hsub : (x - y) - x = -y := by abel
            rw [hsub, norm_neg] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg y) hy_norm hα_pos.le)
                hC_pos.le)) bot_le)
          · have hρ0 : (stdBump d ε hε).normed volume y = 0 := by
              by_contra hne
              have hmem : y ∈ Function.support ((stdBump d ε hε).normed volume) := hne
              rw [(stdBump d ε hε).support_normed_eq] at hmem
              exact hy hmem
            simp [hρ0]
      _ = (∫⁻ y, ENNReal.ofReal ((stdBump d ε hε).normed volume y)) *
            (ENNReal.ofReal (C * ε ^ α) * weakJetNorm d k q v) :=
          lintegral_mul_const _ (stdBump d ε hε).continuous_normed.measurable.ennreal_ofReal
      _ = ENNReal.ofReal (C * ε ^ α) * weakJetNorm d k q v := by rw [hφ_lint, one_mul]

lemma weak_mollify_one_le {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (R : ℝ) (_hR : 0 < R) :
    ∃ C > 0, ∀ (x₀ : Space d) (v : WeightedSobolev d k q),
      (∀ᵐ x ∂volume, x ∉ closedBall x₀ R → sobolevVal v x = 0) →
      ∀ (ε : ℝ) (hε : 0 < ε),
        eLpNorm (fun x => mollify ε hε (fun y => sobolevVal v y) x - sobolevVal v x) 1 volume ≤
          ENNReal.ofReal (C * ε) * weakJetNorm d k q v := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
  have hvol_lt : volume (closedBall (0 : Space d) (R + 1)) < ⊤ := measure_closedBall_lt_top
  let C_vol : ℝ := (volume (closedBall (0 : Space d) (R + 1))).toReal ^ (1 - q⁻¹.toReal)
  let C : ℝ := max ((d : ℝ) * C_vol) 1
  refine ⟨C, by positivity, fun x₀ v hzero ε hε => ?_⟩
  let w : ℕ → Space d → ℝ := fun n =>
    mollify (1 / ((n : ℝ) + 1)) (by positivity) (fun y => sobolevVal v y)
  have hwn_bound : ∀ n, eLpNorm (fun x => mollify ε hε (w n) x - w n x) 1 volume ≤
      ENNReal.ofReal (C * ε) * weakJetNorm d k q v := by
    intro n
    let εn : ℝ := 1 / ((n : ℝ) + 1)
    have hεn_pos : 0 < εn := by positivity
    have hεn_le1 : εn ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hw_cd : ContDiff ℝ ∞ (w n) :=
      mollify_contDiff hεn_pos (lp_locallyIntegrable_volume (sobolevVal v))
    have hw_supp : tsupport (w n) ⊆ closedBall x₀ (R + 1) :=
      (tsupport_mollify_subset hεn_pos hzero).trans (closedBall_subset_closedBall (by linarith))
    have h1 := eLpNorm_sub_mollify_one_le hw_cd (stdBump d ε hε)
    have h2 : eLpNorm (fderiv ℝ (w n)) 1 volume ≤
        (d : ℝ≥0∞) * ⨆ i : Fin d, eLpNorm (partialDeriv d 1 (fun _ => i) (w n)) 1 volume :=
      eLpNorm_fderiv_le_sup_partialDeriv hw_cd 1
    have h3 : ∀ i : Fin d, eLpNorm (partialDeriv d 1 (fun _ => i) (w n)) 1 volume ≤
        ENNReal.ofReal C_vol * weakJetNorm d k q v := by
      intro i
      have hi_sub : Function.support (partialDeriv d 1 (fun _ => i) (w n)) ⊆
          closedBall x₀ (R + 1) :=
        (subset_tsupport _).trans ((tsupport_partialDeriv_one_subset i (w n)).trans hw_supp)
      have hhold := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := volume.restrict (closedBall x₀ (R + 1))) (p := 1) (q := q) hq1
        (partialDeriv_contDiff 1 (fun _ => i) hw_cd).continuous.aestronglyMeasurable
      rw [Measure.restrict_apply_univ, eLpNorm_restrict_eq_of_support_subset hi_sub,
        eLpNorm_restrict_eq_of_support_subset hi_sub] at hhold
      have hvol_eq : volume (closedBall x₀ (R + 1)) = volume (closedBall (0 : Space d) (R + 1)) := by
        have hmp : MeasurePreserving (fun z : Space d => z + x₀) volume volume :=
          measurePreserving_add_right volume x₀
        have hpre : (fun z : Space d => z + x₀) ⁻¹' closedBall x₀ (R + 1) =
            closedBall (0 : Space d) (R + 1) := by
          ext z; simp [mem_closedBall, dist_eq_norm]
        rw [← hpre, hmp.measure_preimage measurableSet_closedBall.nullMeasurableSet]
      have hpow : (volume (closedBall x₀ (R + 1))) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) =
          ENNReal.ofReal C_vol := by
        have hq_inv : 1 / q.toReal = q⁻¹.toReal := by
          by_cases hq_top : q = ⊤
          · subst hq_top; simp
          · rw [one_div, ENNReal.toReal_inv]
        rw [hvol_eq, ENNReal.toReal_one, div_one, hq_inv, ← ENNReal.ofReal_toReal hvol_lt.ne,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
            (sub_nonneg.mpr (inv_toReal_le_one hq1))]
      rw [hpow, mul_comm] at hhold
      have hderiv_le : eLpNorm (partialDeriv d 1 (fun _ => i) (w n)) q volume ≤ weakJetNorm d k q v := by
        have hEq := partialDeriv_mollify_weak ((stdBump d εn hεn_pos).contDiff_normed (μ := volume))
          ((stdBump d εn hεn_pos).hasCompactSupport_normed (μ := volume))
          v ⟨1, Nat.lt_succ_of_le hk⟩ (fun _ => i)
        change eLpNorm (partialDeriv d 1 (fun _ => i)
          ((stdBump d εn hεn_pos).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (fun y => sobolevVal v y))) q volume ≤ weakJetNorm d k q v
        rw [hEq]
        calc eLpNorm (mollify εn hεn_pos (fun y => sobolevDeriv v ⟨1, Nat.lt_succ_of_le hk⟩ (fun _ => i) y))
              q volume
            ≤ eLpNorm (fun y => sobolevDeriv v ⟨1, Nat.lt_succ_of_le hk⟩ (fun _ => i) y) q volume :=
              eLpNorm_convolution_le_of_prob (stdBump d εn hεn_pos).continuous_normed
                (stdBump d εn hεn_pos).hasCompactSupport_normed
                (stdBump d εn hεn_pos).nonneg_normed (stdBump d εn hεn_pos).integral_normed
                (lp_locallyIntegrable_volume (sobolevDeriv v ⟨1, Nat.lt_succ_of_le hk⟩ (fun _ => i))) q
          _ ≤ weakJetNorm d k q v :=
              le_iSup (fun j : JetIdx d k => eLpNorm (fun x => sobolevDeriv v j.1 j.2 x) q volume)
                (⟨⟨1, Nat.lt_succ_of_le hk⟩, fun _ => i⟩ : JetIdx d k)
      exact hhold.trans (mul_le_mul_of_nonneg_left hderiv_le bot_le)
    calc eLpNorm (fun x => mollify ε hε (w n) x - w n x) 1 volume
        ≤ ENNReal.ofReal ε * eLpNorm (fderiv ℝ (w n)) 1 volume := h1
      _ ≤ ENNReal.ofReal ε * ((d : ℝ≥0∞) * (ENNReal.ofReal C_vol * weakJetNorm d k q v)) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (iSup_le h3) bot_le)) bot_le
      _ = ENNReal.ofReal ((d : ℝ) * C_vol * ε) * weakJetNorm d k q v := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast d,
            ← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
      _ ≤ ENNReal.ofReal (C * ε) * weakJetNorm d k q v :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le)) bot_le
  have hε_cont : Continuous (mollify ε hε (fun y => sobolevVal v y)) :=
    (mollify_contDiff hε (lp_locallyIntegrable_volume (sobolevVal v))).continuous
  have hae_lim : ∀ᵐ x ∂volume, Tendsto (fun n => w n x) atTop (𝓝 (sobolevVal v x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (stdBumpSeq_rOut_tendsto d) (stdBumpSeq_ratio d)
      (lp_locallyIntegrable_volume (sobolevVal v))
  have hae_diff : ∀ᵐ x ∂volume,
      ‖mollify ε hε (fun y => sobolevVal v y) x - sobolevVal v x‖ₑ =
        liminf (fun n => ‖mollify ε hε (w n) x - w n x‖ₑ) atTop := by
    filter_upwards [hae_lim] with x hx
    have hlim_moll : Tendsto (fun n => mollify ε hε (w n) x) atTop
        (𝓝 (mollify ε hε (fun y => sobolevVal v y) x)) := by
      have hcomm : (fun n => mollify ε hε (w n) x) =
          fun n => ((stdBumpSeq d n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (mollify ε hε (fun y => sobolevVal v y))) x := by
        funext n
        exact mollify_comm hε (by positivity) (lp_locallyIntegrable_volume (sobolevVal v)) x
      rw [hcomm]
      exact ContDiffBump.convolution_tendsto_right_of_continuous (stdBumpSeq_rOut_tendsto d) hε_cont x
    exact ((continuous_enorm.tendsto _).comp (hlim_moll.sub hx)).liminf_eq.symm
  have hmeas_diff : ∀ n, Measurable (fun x => ‖mollify ε hε (w n) x - w n x‖ₑ) := fun n => by
    have h1 : Continuous (w n) :=
      (mollify_contDiff (by positivity) (lp_locallyIntegrable_volume (sobolevVal v))).continuous
    have h2 : Continuous (mollify ε hε (w n)) :=
      (mollify_contDiff hε h1.locallyIntegrable).continuous
    exact (h2.sub h1).measurable.enorm
  rw [eLpNorm_one_eq_lintegral_enorm]
  calc ∫⁻ x, ‖mollify ε hε (fun y => sobolevVal v y) x - sobolevVal v x‖ₑ
      = ∫⁻ x, liminf (fun n => ‖mollify ε hε (w n) x - w n x‖ₑ) atTop := lintegral_congr_ae hae_diff
    _ ≤ liminf (fun n => ∫⁻ x, ‖mollify ε hε (w n) x - w n x‖ₑ) atTop := lintegral_liminf_le hmeas_diff
    _ ≤ ENNReal.ofReal (C * ε) * weakJetNorm d k q v := by
        refine liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently
        simpa [eLpNorm_one_eq_lintegral_enorm] using hwn_bound n

lemma eLpNorm_interp_one_s {d : ℕ} {r s : ℝ≥0∞} (hr1 : 1 < r) (hrs : r < s) (hs_top : s ≠ ⊤)
    {g : Space d → ℝ} (hg : AEStronglyMeasurable g volume) :
    let θ : ℝ := (r⁻¹.toReal - s⁻¹.toReal) / (1 - s⁻¹.toReal)
    eLpNorm g r volume ≤ (eLpNorm g 1 volume) ^ θ * (eLpNorm g s volume) ^ (1 - θ) := by
  intro θ
  have hr_top : r ≠ ⊤ := (lt_of_lt_of_le hrs le_top).ne
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  have hs0 : s ≠ 0 := (zero_lt_one.trans (hr1.trans hrs)).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hs_pos : 0 < s.toReal := ENNReal.toReal_pos hs0 hs_top
  have hr_gt1 : 1 < r.toReal := by
    have := ENNReal.toReal_strict_mono hr_top hr1
    simpa using this
  have hrs_real : r.toReal < s.toReal := ENNReal.toReal_strict_mono hs_top hrs
  have hs_gt1 : 1 < s.toReal := lt_trans hr_gt1 hrs_real
  have hr_inv : r⁻¹.toReal = r.toReal⁻¹ := ENNReal.toReal_inv r
  have hs_inv : s⁻¹.toReal = s.toReal⁻¹ := ENNReal.toReal_inv s
  have hden_pos : 0 < 1 - s⁻¹.toReal := by
    rw [hs_inv, sub_pos, inv_lt_one_iff₀]; exact Or.inr hs_gt1
  have hθ_pos : 0 < θ := by
    dsimp only [θ]
    refine div_pos ?_ hden_pos
    rw [hr_inv, hs_inv, sub_pos]
    exact inv_strictAnti₀ hr_pos hrs_real
  have hθ_lt1 : θ < 1 := by
    dsimp only [θ]
    rw [div_lt_one hden_pos, hr_inv]
    have : r.toReal⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hr_gt1)
    linarith
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have hθ_eq : θ + (1 - θ) / s.toReal = 1 / r.toReal := by
    dsimp only [θ]
    rw [hr_inv, hs_inv]
    have hs1_ne : s.toReal - 1 ≠ 0 := by linarith
    have hden_eq : 1 - s.toReal⁻¹ = (s.toReal - 1) / s.toReal := by
      field_simp [hs_pos.ne']
    rw [hden_eq]
    field_simp [hs1_ne, hr_pos.ne', hs_pos.ne']
    ring
  let p₁ : ℝ := 1 / (r.toReal * θ)
  let p₂ : ℝ := s.toReal / (r.toReal * (1 - θ))
  have hp₁_gt1 : 1 < p₁ := by
    dsimp only [p₁]
    rw [one_lt_div (by positivity)]
    have : r.toReal * θ < r.toReal * (1 / r.toReal) := by
      refine mul_lt_mul_of_pos_left ?_ hr_pos
      have : 0 < (1 - θ) / s.toReal := by positivity
      linarith
    rwa [mul_one_div_cancel hr_pos.ne'] at this
  have hconj : Real.HolderConjugate p₁ p₂ := by
    refine Real.holderConjugate_iff.mpr ⟨hp₁_gt1, ?_⟩
    dsimp only [p₁, p₂]
    have h1 : (1 / (r.toReal * θ))⁻¹ = r.toReal * θ := by field_simp
    have h2 : (s.toReal / (r.toReal * (1 - θ)))⁻¹ = r.toReal * (1 - θ) / s.toReal := by field_simp
    rw [h1, h2]
    calc r.toReal * θ + r.toReal * (1 - θ) / s.toReal
        = r.toReal * (θ + (1 - θ) / s.toReal) := by ring
      _ = r.toReal * (1 / r.toReal) := by rw [hθ_eq]
      _ = 1 := mul_one_div_cancel hr_pos.ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr_top,
    eLpNorm_one_eq_lintegral_enorm, eLpNorm_eq_lintegral_rpow_enorm_toReal hs0 hs_top]
  have hsplit : ∀ x, ‖g x‖ₑ ^ r.toReal =
      ‖g x‖ₑ ^ (r.toReal * θ) * ‖g x‖ₑ ^ (r.toReal * (1 - θ)) := by
    intro x
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    congr 1; ring
  have hhold : ∫⁻ x, ‖g x‖ₑ ^ r.toReal ≤
      (∫⁻ x, (‖g x‖ₑ ^ (r.toReal * θ)) ^ p₁) ^ (1 / p₁) *
      (∫⁻ x, (‖g x‖ₑ ^ (r.toReal * (1 - θ))) ^ p₂) ^ (1 / p₂) := by
    simp_rw [hsplit]
    exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
      (hg.enorm.pow_const _) (hg.enorm.pow_const _)
  have hterm1 : (fun x => (‖g x‖ₑ ^ (r.toReal * θ)) ^ p₁) = fun x => ‖g x‖ₑ := by
    funext x
    rw [← ENNReal.rpow_mul]
    have : r.toReal * θ * p₁ = 1 := by dsimp only [p₁]; field_simp
    rw [this, ENNReal.rpow_one]
  have hterm2 : (fun x => (‖g x‖ₑ ^ (r.toReal * (1 - θ))) ^ p₂) = fun x => ‖g x‖ₑ ^ s.toReal := by
    funext x
    rw [← ENNReal.rpow_mul]
    have : r.toReal * (1 - θ) * p₂ = s.toReal := by dsimp only [p₂]; field_simp
    rw [this]
  rw [hterm1, hterm2] at hhold
  have hpow := ENNReal.rpow_le_rpow hhold (by positivity : 0 ≤ 1 / r.toReal)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
  have he1 : 1 / p₁ * (1 / r.toReal) = θ := by dsimp only [p₁]; field_simp
  have he2 : 1 / p₂ * (1 / r.toReal) = (1 / s.toReal) * (1 - θ) := by dsimp only [p₂]; field_simp
  rw [he1, he2, ENNReal.rpow_mul] at hpow
  exact hpow

/-- Unified weak local Sobolev bound and uniform L^r mollification rate for all 1 <= q, r <= infty
with k >= 1 and d * max(1/q - 1/r, 0) < k. -/
lemma weak_sobolev_and_mollify_rate {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {q r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (hkr : (d : ℝ) * max (q⁻¹.toReal - r⁻¹.toReal) 0 < (k : ℝ)) (R : ℝ) (hR : 0 < R) :
    ∃ (θ : ℝ), 0 < θ ∧ ∃ C > 0, ∀ (x₀ : Space d) (v : WeightedSobolev d k q),
      (∀ᵐ x ∂volume, x ∉ closedBall x₀ R → sobolevVal v x = 0) →
      eLpNorm (fun x => sobolevVal v x) r volume ≤ ENNReal.ofReal C * weakJetNorm d k q v ∧
      ∀ (ε : ℝ) (hε : 0 < ε),
        eLpNorm (fun x => mollify ε hε (fun y => sobolevVal v y) x - sobolevVal v x) r volume ≤
          ENNReal.ofReal (C * ε ^ θ) * weakJetNorm d k q v := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hr1 : (1 : ℝ≥0∞) ≤ r := Fact.out
  by_cases hr_top : r = ⊤
  · subst hr_top
    have hkq : (d : ℝ) * q⁻¹.toReal < (k : ℝ) := by
      have : max (q⁻¹.toReal - (⊤ : ℝ≥0∞)⁻¹.toReal) 0 = q⁻¹.toReal := by simp
      rwa [this] at hkr
    exact weak_sobolev_top_and_mollify hd hk hkq R hR
  · by_cases hr_eq1 : r = 1
    · subst hr_eq1
      have hcond1 : (k = 0 ∧ (1 : ℝ≥0∞) ≤ q) ∨
          (1 ≤ k ∧ max (q⁻¹.toReal - (k : ℝ) / (d : ℝ)) 0 < (1 : ℝ≥0∞)⁻¹.toReal) := by
        right
        refine ⟨hk, ?_⟩
        rw [inv_one, ENNReal.toReal_one]
        refine max_lt ?_ zero_lt_one
        have h1 : q⁻¹.toReal - 1 < (k : ℝ) / (d : ℝ) := by
          have : q⁻¹.toReal - (1 : ℝ≥0∞)⁻¹.toReal ≤ max (q⁻¹.toReal - (1 : ℝ≥0∞)⁻¹.toReal) 0 :=
            le_max_left _ _
          have h2 : max (q⁻¹.toReal - (1 : ℝ≥0∞)⁻¹.toReal) 0 < (k : ℝ) / (d : ℝ) :=
            (lt_div_iff₀' hd_pos).mpr hkr
          simpa using lt_of_le_of_lt this h2
        linarith
      obtain ⟨C₀, hC₀_pos, hC₀⟩ := weak_sobolev_fin hd (q := q) (s := 1) ENNReal.one_ne_top R hR hcond1
      obtain ⟨C₁, hC₁_pos, hC₁⟩ := weak_mollify_one_le hd hk (q := q) R hR
      let C : ℝ := max C₀ C₁
      refine ⟨1, zero_lt_one, C, by positivity, fun x₀ v hzero => ⟨?_, fun ε hε => ?_⟩⟩
      · exact (hC₀ x₀ v hzero).trans
          (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) bot_le)
      · rw [Real.rpow_one]
        exact (hC₁ x₀ v hzero ε hε).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le)) bot_le)
    · have hr_gt1 : 1 < r := lt_of_le_of_ne hr1 (Ne.symm hr_eq1)
      have hr_inv_pos : 0 < r⁻¹.toReal := inv_toReal_pos_of_ge_one hr1 hr_top
      have hmax_lt_r : max (q⁻¹.toReal - (k : ℝ) / (d : ℝ)) 0 < r⁻¹.toReal := by
        refine max_lt ?_ hr_inv_pos
        have h1 : q⁻¹.toReal - r⁻¹.toReal < (k : ℝ) / (d : ℝ) :=
          lt_of_le_of_lt (le_max_left _ _) ((lt_div_iff₀' hd_pos).mpr hkr)
        linarith
      let inv_s : ℝ := (max (q⁻¹.toReal - (k : ℝ) / (d : ℝ)) 0 + r⁻¹.toReal) / 2
      have hinv_gt : max (q⁻¹.toReal - (k : ℝ) / (d : ℝ)) 0 < inv_s := by dsimp only [inv_s]; linarith
      have hinv_lt : inv_s < r⁻¹.toReal := by dsimp only [inv_s]; linarith
      have hinv_pos : 0 < inv_s := lt_of_le_of_lt (le_max_right _ _) hinv_gt
      have hinv_lt1 : inv_s < 1 := lt_of_lt_of_le hinv_lt (inv_toReal_le_one hr1)
      let s : ℝ≥0∞ := ENNReal.ofReal inv_s⁻¹
      have hs_top : s ≠ ⊤ := ENNReal.ofReal_ne_top
      have hs_ge1 : (1 : ℝ≥0∞) ≤ s := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((one_le_inv₀ hinv_pos).mpr hinv_lt1.le)
      have : Fact (1 ≤ s) := ⟨hs_ge1⟩
      have hs_inv : s⁻¹.toReal = inv_s := by
        rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), inv_inv]
      have hrs : r < s := (lt_iff_inv_toReal_lt hr1 hs_ge1).mpr (by rw [hs_inv]; exact hinv_lt)
      obtain ⟨C_r, hC_r_pos, hC_r⟩ := weak_sobolev_fin hd (q := q) (s := r) hr_top R hR
        (Or.inr ⟨hk, hmax_lt_r⟩)
      obtain ⟨C_s, hC_s_pos, hC_s⟩ := weak_sobolev_fin hd (q := q) (s := s) hs_top R hR
        (Or.inr ⟨hk, by rw [hs_inv]; exact hinv_gt⟩)
      obtain ⟨C_1, hC_1_pos, hC_1⟩ := weak_mollify_one_le hd hk (q := q) R hR
      let θ : ℝ := (r⁻¹.toReal - s⁻¹.toReal) / (1 - s⁻¹.toReal)
      have hden_pos : 0 < 1 - s⁻¹.toReal := by rw [hs_inv]; linarith
      have hθ_pos : 0 < θ := by
        dsimp only [θ]
        exact div_pos (by rw [hs_inv]; linarith) hden_pos
      have hθ_lt1 : θ < 1 := by
        dsimp only [θ]
        rw [div_lt_one hden_pos]
        have hr_inv_lt1 : r⁻¹.toReal < 1 := by
          have := (lt_iff_inv_toReal_lt le_rfl hr1).mp hr_gt1
          simpa using this
        linarith
      let C : ℝ := max C_r (C_1 ^ θ * (2 * C_s) ^ (1 - θ))
      refine ⟨θ, hθ_pos, C, by positivity, fun x₀ v hzero => ⟨?_, fun ε hε => ?_⟩⟩
      · exact (hC_r x₀ v hzero).trans
          (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) bot_le)
      · have hg_meas : AEStronglyMeasurable
            (fun x => mollify ε hε (fun y => sobolevVal v y) x - sobolevVal v x) volume :=
          (mollify_contDiff hε (lp_locallyIntegrable_volume (sobolevVal v))).continuous.aestronglyMeasurable.sub
            ((Lp.aestronglyMeasurable _).mono_ac (volume_ac_weightedMeasure d))
        have hinterp := eLpNorm_interp_one_s hr_gt1 hrs hs_top hg_meas
        have h1_bd := hC_1 x₀ v hzero ε hε
        have hs_bd : eLpNorm (fun x => mollify ε hε (fun y => sobolevVal v y) x - sobolevVal v x) s volume ≤
            ENNReal.ofReal (2 * C_s) * weakJetNorm d k q v := by
          have hmoll_le : eLpNorm (mollify ε hε (fun y => sobolevVal v y)) s volume ≤
              eLpNorm (fun y => sobolevVal v y) s volume :=
            eLpNorm_convolution_le_of_prob (stdBump d ε hε).continuous_normed
              (stdBump d ε hε).hasCompactSupport_normed (stdBump d ε hε).nonneg_normed
              (stdBump d ε hε).integral_normed (lp_locallyIntegrable_volume (sobolevVal v)) s
          have hsub_le := eLpNorm_sub_le
            (mollify_contDiff hε (lp_locallyIntegrable_volume (sobolevVal v))).continuous.aestronglyMeasurable
            ((Lp.aestronglyMeasurable (sobolevVal v)).mono_ac (volume_ac_weightedMeasure d)) hs_ge1
          calc eLpNorm (fun x => mollify ε hε (fun y => sobolevVal v y) x - sobolevVal v x) s volume
              ≤ eLpNorm (mollify ε hε (fun y => sobolevVal v y)) s volume +
                  eLpNorm (fun y => sobolevVal v y) s volume := hsub_le
            _ ≤ eLpNorm (fun y => sobolevVal v y) s volume +
                  eLpNorm (fun y => sobolevVal v y) s volume := add_le_add hmoll_le le_rfl
            _ ≤ ENNReal.ofReal C_s * weakJetNorm d k q v +
                  ENNReal.ofReal C_s * weakJetNorm d k q v :=
                add_le_add (hC_s x₀ v hzero) (hC_s x₀ v hzero)
            _ = ENNReal.ofReal (2 * C_s) * weakJetNorm d k q v := by
                rw [← add_mul, ← ENNReal.ofReal_add hC_s_pos.le hC_s_pos.le, two_mul]
        calc eLpNorm (fun x => mollify ε hε (fun y => sobolevVal v y) x - sobolevVal v x) r volume
            ≤ (eLpNorm (fun x => mollify ε hε (fun y => sobolevVal v y) x - sobolevVal v x) 1 volume) ^ θ *
              (eLpNorm (fun x => mollify ε hε (fun y => sobolevVal v y) x - sobolevVal v x) s volume) ^ (1 - θ) :=
              hinterp
          _ ≤ (ENNReal.ofReal (C_1 * ε) * weakJetNorm d k q v) ^ θ *
              (ENNReal.ofReal (2 * C_s) * weakJetNorm d k q v) ^ (1 - θ) :=
              mul_le_mul' (ENNReal.rpow_le_rpow h1_bd hθ_pos.le)
                (ENNReal.rpow_le_rpow hs_bd (sub_nonneg.mpr hθ_lt1.le))
          _ = ENNReal.ofReal (C_1 ^ θ * (2 * C_s) ^ (1 - θ) * ε ^ θ) * weakJetNorm d k q v := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le,
                ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hθ_lt1.le),
                ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ_pos.le,
                ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hθ_lt1.le),
                Real.mul_rpow hC_1_pos.le hε.le]
              have hmul : ENNReal.ofReal (C_1 ^ θ * ε ^ θ) * weakJetNorm d k q v ^ θ *
                  (ENNReal.ofReal ((2 * C_s) ^ (1 - θ)) * weakJetNorm d k q v ^ (1 - θ)) =
                  (ENNReal.ofReal (C_1 ^ θ * ε ^ θ) * ENNReal.ofReal ((2 * C_s) ^ (1 - θ))) *
                  (weakJetNorm d k q v ^ θ * weakJetNorm d k q v ^ (1 - θ)) := by ring
              rw [hmul, ← ENNReal.rpow_add_of_nonneg _ _ hθ_pos.le (sub_nonneg.mpr hθ_lt1.le),
                add_sub_cancel, ENNReal.rpow_one, ← ENNReal.ofReal_mul (by positivity)]
              congr 2; ring
          _ ≤ ENNReal.ofReal (C * ε ^ θ) * weakJetNorm d k q v :=
              mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hε.le _))) bot_le

/-! ### Local compactness of smooth cutoff operators -/

lemma eLpNorm_weightedMeasure_le_of_ae_zero {d : ℕ} {g : Space d → ℝ} {s : Set (Space d)}
    (hs : MeasurableSet s) {M : ℝ} (hM : 0 < M) (hbd : ∀ x ∈ s, weight d x ≤ M)
    (p : ℝ≥0∞) (hzero : ∀ᵐ x ∂(weightedMeasure d), x ∉ s → g x = 0) :
    eLpNorm g p (weightedMeasure d) ≤ (ENNReal.ofReal M) ^ p⁻¹.toReal * eLpNorm g p volume := by
  have hEq_nu : g =ᵐ[weightedMeasure d] s.indicator g := by
    filter_upwards [hzero] with x hx
    by_cases hxs : x ∈ s
    · simp [indicator_of_mem hxs]
    · simp [indicator_of_notMem hxs, hx hxs]
  have hEq_vol : g =ᵐ[volume] s.indicator g := ae_weightedMeasure_iff_ae_volume.mp hEq_nu
  have hsupp : Function.support (s.indicator g) ⊆ s := fun x hx => by
    by_contra hnot; exact hx (indicator_of_notMem hnot g)
  calc eLpNorm g p (weightedMeasure d)
      = eLpNorm (s.indicator g) p (weightedMeasure d) := eLpNorm_congr_ae hEq_nu
    _ = eLpNorm (s.indicator g) p ((weightedMeasure d).restrict s) :=
        (eLpNorm_restrict_eq_of_support_subset hsupp).symm
    _ ≤ (ENNReal.ofReal M) ^ p⁻¹.toReal * eLpNorm (s.indicator g) p (volume.restrict s) :=
        eLpNorm_weightedMeasure_le_of_bound hs hM hbd p
    _ = (ENNReal.ofReal M) ^ p⁻¹.toReal * eLpNorm (s.indicator g) p volume := by
        rw [eLpNorm_restrict_eq_of_support_subset hsupp]
    _ = (ENNReal.ofReal M) ^ p⁻¹.toReal * eLpNorm g p volume := by
        rw [eLpNorm_congr_ae hEq_vol]

lemma memLp_of_cutoff_sobolev {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {q r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (hkr : (d : ℝ) * max (q⁻¹.toReal - r⁻¹.toReal) 0 < (k : ℝ))
    {χ : Space d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcs : HasCompactSupport χ) :
    ∃ C > 0, ∀ u : WeightedSobolev d k q,
      MemLp (fun x => χ x * sobolevVal u x) r (weightedMeasure d) ∧
      eLpNorm (fun x => χ x * sobolevVal u x) r (weightedMeasure d) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  obtain ⟨R₀, hR₀⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : Space d)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hχ_supp : tsupport χ ⊆ closedBall (0 : Space d) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_partialDeriv (k := k) hχ hcs
  obtain ⟨_, _, C_s, hC_s_pos, hC_s⟩ := weak_sobolev_and_mollify_rate hd hk (q := q) (r := r) hkr R hR_pos
  let W : ℝ := Real.sqrt (1 + R)
  have hW_ge1 : 1 ≤ W := by
    rw [Real.one_le_sqrt]; linarith
  let C : ℝ := W * C_s * ((2 ^ k : ℝ) * M + 1)
  refine ⟨C, by positivity, fun u => ?_⟩
  let v := mulSmooth hχ hcs u
  have hv_ae_vol : (fun x => χ x * sobolevVal u x) =ᵐ[volume] (fun x => sobolevVal v x) :=
    (mulSmooth_sobolevVal_ae hχ hcs u).symm
  have hv_zero : ∀ᵐ x ∂volume, x ∉ closedBall (0 : Space d) R → sobolevVal v x = 0 := by
    filter_upwards [hv_ae_vol] with x hx hnot
    rw [← hx]
    have hχ0 : χ x = 0 := by by_contra hne; exact hnot (hχ_supp (subset_tsupport χ hne))
    rw [hχ0, zero_mul]
  have hv_supp_nu : ∀ᵐ x ∂(weightedMeasure d), x ∉ closedBall (0 : Space d) R → χ x * sobolevVal u x = 0 :=
    Eventually.of_forall fun x hnot => by
      have hχ0 : χ x = 0 := by by_contra hne; exact hnot (hχ_supp (subset_tsupport χ hne))
      rw [hχ0, zero_mul]
  have hmeas : AEStronglyMeasurable (fun x => χ x * sobolevVal u x) (weightedMeasure d) :=
    hχ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  have hjet_le : weakJetNorm d k q v ≤ ENNReal.ofReal ((2 ^ k : ℝ) * M + 1) * ENNReal.ofReal ‖u‖ := by
    calc weakJetNorm d k q v
        ≤ ENNReal.ofReal ((2 ^ k : ℝ) * M) *
            ⨆ i : JetIdx d k, eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q (volume.restrict (tsupport χ)) :=
          weakJetNorm_mulSmooth_le hχ hcs hM_nn hM u
      _ ≤ ENNReal.ofReal ((2 ^ k : ℝ) * M + 1) * weakJetNorm d k q u :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith))
            (iSup_le fun i => (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
              (le_iSup (fun j : JetIdx d k => eLpNorm (fun x => sobolevDeriv u j.1 j.2 x) q volume) i))
      _ ≤ ENNReal.ofReal ((2 ^ k : ℝ) * M + 1) * ENNReal.ofReal ‖u‖ :=
          mul_le_mul_of_nonneg_left (weakJetNorm_le_norm u) bot_le
  have hvol_le : eLpNorm (fun x => χ x * sobolevVal u x) r volume ≤
      ENNReal.ofReal (C_s * ((2 ^ k : ℝ) * M + 1)) * ENNReal.ofReal ‖u‖ := by
    rw [eLpNorm_congr_ae hv_ae_vol]
    calc eLpNorm (fun x => sobolevVal v x) r volume
        ≤ ENNReal.ofReal C_s * weakJetNorm d k q v := (hC_s 0 v hv_zero).1
      _ ≤ ENNReal.ofReal C_s * (ENNReal.ofReal ((2 ^ k : ℝ) * M + 1) * ENNReal.ofReal ‖u‖) :=
          mul_le_mul_of_nonneg_left hjet_le bot_le
      _ = ENNReal.ofReal (C_s * ((2 ^ k : ℝ) * M + 1)) * ENNReal.ofReal ‖u‖ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC_s_pos.le]
  have hnu_le : eLpNorm (fun x => χ x * sobolevVal u x) r (weightedMeasure d) ≤
      ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
    have h1 := eLpNorm_weightedMeasure_le_of_ae_zero measurableSet_closedBall (by positivity : 0 < W)
      (fun x hx => Real.sqrt_le_sqrt (by linarith [mem_closedBall_zero_iff.mp hx]))
      r hv_supp_nu
    have hW_pow : ENNReal.ofReal W ^ r⁻¹.toReal ≤ ENNReal.ofReal W := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_one_le hW_ge1 (inv_toReal_le_one Fact.out))
    calc eLpNorm (fun x => χ x * sobolevVal u x) r (weightedMeasure d)
        ≤ ENNReal.ofReal W ^ r⁻¹.toReal * eLpNorm (fun x => χ x * sobolevVal u x) r volume := h1
      _ ≤ ENNReal.ofReal W * (ENNReal.ofReal (C_s * ((2 ^ k : ℝ) * M + 1)) * ENNReal.ofReal ‖u‖) :=
          mul_le_mul' hW_pow hvol_le
      _ = ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; simp only [C]; ring
  exact ⟨⟨hmeas, hnu_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩, hnu_le⟩

noncomputable def cutoffCLM {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (q r : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (hkr : (d : ℝ) * max (q⁻¹.toReal - r⁻¹.toReal) 0 < (k : ℝ))
    {χ : Space d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcs : HasCompactSupport χ) :
    WeightedSobolev d k q →L[ℝ] Lp ℝ r (weightedMeasure d) :=
  let hex := memLp_of_cutoff_sobolev hd hk (q := q) (r := r) hkr hχ hcs
  LinearMap.mkContinuous
    { toFun := fun u => (hex.choose_spec.2 u).1.toLp (fun x => χ x * sobolevVal u x)
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(hex.choose_spec.2 (u + v)).1.coeFn_toLp,
          Lp.coeFn_add ((hex.choose_spec.2 u).1.toLp _) ((hex.choose_spec.2 v).1.toLp _),
          (hex.choose_spec.2 u).1.coeFn_toLp, (hex.choose_spec.2 v).1.coeFn_toLp,
          Lp.coeFn_add (sobolevVal u) (sobolevVal v)] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        have hadd : sobolevVal (u + v) x = sobolevVal u x + sobolevVal v x := h5
        rw [hadd]; ring
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [(hex.choose_spec.2 (c • u)).1.coeFn_toLp,
          Lp.coeFn_smul c ((hex.choose_spec.2 u).1.toLp _), (hex.choose_spec.2 u).1.coeFn_toLp,
          Lp.coeFn_smul c (sobolevVal u)] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        have hsmul : sobolevVal (c • u) x = c * sobolevVal u x := h4
        rw [hsmul]; ring }
    hex.choose fun u => by
      change ‖(hex.choose_spec.2 u).1.toLp (fun x => χ x * sobolevVal u x)‖ ≤ hex.choose * ‖u‖
      rw [Lp.norm_def, eLpNorm_congr_ae (hex.choose_spec.2 u).1.coeFn_toLp]
      have hbd := (hex.choose_spec.2 u).2
      rw [← ENNReal.ofReal_mul hex.choose_spec.1.le] at hbd
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd
      rwa [ENNReal.toReal_ofReal (mul_nonneg hex.choose_spec.1.le (norm_nonneg u))] at this

lemma cutoffCLM_ae {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {q r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (hkr : (d : ℝ) * max (q⁻¹.toReal - r⁻¹.toReal) 0 < (k : ℝ))
    {χ : Space d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcs : HasCompactSupport χ)
    (u : WeightedSobolev d k q) :
    (cutoffCLM hd hk q r hkr hχ hcs u : Space d → ℝ) =ᵐ[weightedMeasure d]
      fun x => χ x * sobolevVal u x :=
  ((memLp_of_cutoff_sobolev hd hk (q := q) (r := r) hkr hχ hcs).choose_spec.2 u).1.coeFn_toLp

open Classical in
/-- Extension by zero of a bounded continuous function on closedBall 0 R. -/
noncomputable def bcfExtFn {d : ℕ} (R : ℝ) (f : closedBall (0 : Space d) R →ᵇ ℝ) (x : Space d) : ℝ :=
  if hx : x ∈ closedBall (0 : Space d) R then f ⟨x, hx⟩ else 0

lemma bcfExtFn_memLp {d : ℕ} (r : ℝ≥0∞) [Fact (1 ≤ r)] {R : ℝ} (hR : 0 < R)
    (f : closedBall (0 : Space d) R →ᵇ ℝ) :
    MemLp (bcfExtFn R f) r (weightedMeasure d) ∧
    eLpNorm (bcfExtFn R f) r (weightedMeasure d) ≤
      ENNReal.ofReal ((weightedMeasure d (closedBall (0 : Space d) R)).toReal ^ r⁻¹.toReal + 1) *
        ENNReal.ofReal ‖f‖ := by
  classical
  let K : Set (Space d) := closedBall (0 : Space d) R
  have hK_meas : MeasurableSet K := measurableSet_closedBall
  have hK_lt : weightedMeasure d K < ⊤ :=
    (measure_mono (closedBall_subset_ball (by linarith : R < R + 1))).trans_lt
      (weightedMeasure_ball_lt_top d 0 (R + 1))
  let C : ℝ := ((weightedMeasure d K).toReal ^ r⁻¹.toReal) + 1
  have hmeas : AEStronglyMeasurable (bcfExtFn R f) (weightedMeasure d) := by
    have h1 : ContinuousOn (bcfExtFn R f) K := by
      intro x hx
      have hc := f.continuous.continuousAt (x := ⟨x, hx⟩)
      rw [Metric.continuousAt_iff] at hc
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := hc ε hε
      refine ⟨δ, hδ, fun y hy hdist => ?_⟩
      change dist (if h : y ∈ K then f ⟨y, h⟩ else 0) (if h : x ∈ K then f ⟨x, h⟩ else 0) < ε
      rw [dif_pos hy, dif_pos hx]
      exact h hdist
    have hEq : bcfExtFn R f = K.indicator (bcfExtFn R f) := by
      funext x
      by_cases hx : x ∈ K
      · simp [indicator_of_mem hx]
      · dsimp only [K] at hx
        rw [indicator_of_notMem hx]
        simp [bcfExtFn, hx]
    rw [hEq]
    exact (aestronglyMeasurable_indicator_iff hK_meas).mpr (h1.aestronglyMeasurable hK_meas)
  have hbd : eLpNorm (bcfExtFn R f) r (weightedMeasure d) ≤ ENNReal.ofReal C * ENNReal.ofReal ‖f‖ := by
    have hsupp : Function.support (bcfExtFn R f) ⊆ K := fun x hx => by
      by_contra hnot
      dsimp only [K] at hnot
      exact hx (by simp [bcfExtFn, hnot])
    rw [← eLpNorm_restrict_eq_of_support_subset hsupp]
    have hconst : eLpNorm (bcfExtFn R f) r ((weightedMeasure d).restrict K) ≤
        eLpNorm (fun _ : Space d => ‖f‖) r ((weightedMeasure d).restrict K) := by
      refine eLpNorm_mono_enorm fun x => ?_
      change ‖if hx : x ∈ K then f ⟨x, hx⟩ else 0‖ₑ ≤ ‖‖f‖‖ₑ
      by_cases hx : x ∈ K
      · rw [dif_pos hx, ← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg f)]
        exact ENNReal.ofReal_le_ofReal (f.norm_coe_le_norm ⟨x, hx⟩)
      · rw [dif_neg hx]; simp
    have hne0 : (weightedMeasure d).restrict K ≠ 0 := by
      intro h0
      have hpos : 0 < weightedMeasure d K :=
        lt_of_lt_of_le (measure_ball_pos volume (0 : Space d) hR)
          ((volume_le_weightedMeasure d _).trans (measure_mono ball_subset_closedBall))
      have hzero : weightedMeasure d K = 0 := by
        simpa [Measure.restrict_apply_univ] using congrArg (fun μ : Measure (Space d) => μ univ) h0
      exact hpos.ne' hzero
    have hconst_val : eLpNorm (fun _ : Space d => ‖f‖) r ((weightedMeasure d).restrict K) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖f‖ := by
      rw [eLpNorm_const _ (zero_lt_one.trans_le Fact.out).ne' hne0]
      rw [Measure.restrict_apply_univ, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg f),
        mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ bot_le
      have hr_inv : 1 / r.toReal = r⁻¹.toReal := by
        by_cases hr_top : r = ⊤
        · subst hr_top; simp
        · rw [one_div, ENNReal.toReal_inv]
      rw [hr_inv, ← ENNReal.ofReal_toReal hK_lt.ne,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [C]; linarith)
    exact hconst.trans hconst_val
  exact ⟨⟨hmeas, hbd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩, hbd⟩

noncomputable def bcfToLpCLM (d : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)] (R : ℝ) (hR : 0 < R) :
    (closedBall (0 : Space d) R →ᵇ ℝ) →L[ℝ] Lp ℝ r (weightedMeasure d) :=
  let C : ℝ := (weightedMeasure d (closedBall (0 : Space d) R)).toReal ^ r⁻¹.toReal + 1
  LinearMap.mkContinuous
    { toFun := fun f => (bcfExtFn_memLp r hR f).1.toLp (bcfExtFn R f)
      map_add' := fun f g => by
        classical
        apply Lp.ext
        filter_upwards [(bcfExtFn_memLp r hR (f + g)).1.coeFn_toLp,
          Lp.coeFn_add ((bcfExtFn_memLp r hR f).1.toLp _) ((bcfExtFn_memLp r hR g).1.toLp _),
          (bcfExtFn_memLp r hR f).1.coeFn_toLp, (bcfExtFn_memLp r hR g).1.coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hx : x ∈ closedBall (0 : Space d) R <;> simp [bcfExtFn, hx]
      map_smul' := fun c f => by
        classical
        apply Lp.ext
        filter_upwards [(bcfExtFn_memLp r hR (c • f)).1.coeFn_toLp,
          Lp.coeFn_smul c ((bcfExtFn_memLp r hR f).1.toLp _),
          (bcfExtFn_memLp r hR f).1.coeFn_toLp] with x h1 h2 h3
        simp only [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        by_cases hx : x ∈ closedBall (0 : Space d) R <;> simp [bcfExtFn, hx] }
    C fun f => by
      change ‖(bcfExtFn_memLp r hR f).1.toLp (bcfExtFn R f)‖ ≤ C * ‖f‖
      rw [Lp.norm_def, eLpNorm_congr_ae (bcfExtFn_memLp r hR f).1.coeFn_toLp]
      have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
      have hbd := (bcfExtFn_memLp r hR f).2
      change eLpNorm (bcfExtFn R f) r (weightedMeasure d) ≤ ENNReal.ofReal C * ENNReal.ofReal ‖f‖ at hbd
      rw [← ENNReal.ofReal_mul hC_nn] at hbd
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd
      rwa [ENNReal.toReal_ofReal (mul_nonneg hC_nn (norm_nonneg f))] at this

lemma bcfToLpCLM_ae {d : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {R : ℝ} (hR : 0 < R)
    (f : closedBall (0 : Space d) R →ᵇ ℝ) :
    (bcfToLpCLM d r R hR f : Space d → ℝ) =ᵐ[weightedMeasure d] bcfExtFn R f :=
  (bcfExtFn_memLp r hR f).1.coeFn_toLp

/-- Local compactness: the smooth cutoff operator u ↦ χ * u is compact from W^{k,q}(nu) to L^r(nu)
whenever k >= 1 and d * max(1/q - 1/r, 0) < k. -/
lemma isCompactOperator_cutoffCLM {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {q r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (hkr : (d : ℝ) * max (q⁻¹.toReal - r⁻¹.toReal) 0 < (k : ℝ))
    {χ : Space d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcs : HasCompactSupport χ) :
    IsCompactOperator (cutoffCLM hd hk q r hkr hχ hcs) := by
  obtain ⟨R₀, hR₀⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : Space d)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hχ_supp : tsupport χ ⊆ closedBall (0 : Space d) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨M_χ, hM_χ_nn, hM_χ⟩ := exists_bound_partialDeriv (k := k) hχ hcs
  let K : Set (Space d) := closedBall (0 : Space d) (R + 1)
  have hK_comp : IsCompact K := isCompact_closedBall 0 (R + 1)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  -- Bound ∫_{closedBall 0 R} |χ * sobolevVal u| ≤ C_L1 * ‖u‖
  have hvolR_lt : volume (closedBall (0 : Space d) R) < ⊤ := measure_closedBall_lt_top
  let C_L1 : ℝ := M_χ * (volume (closedBall (0 : Space d) R)).toReal ^ (1 - q⁻¹.toReal) + 1
  have hC_L1_pos : 0 < C_L1 := by positivity
  have hL1_bound : ∀ u : WeightedSobolev d k q,
      ∫⁻ t, ‖χ t * sobolevVal u t‖ₑ ≤ ENNReal.ofReal (C_L1 * ‖u‖) := by
    intro u
    have hsupp_sub : Function.support (fun t => χ t * sobolevVal u t) ⊆ closedBall (0 : Space d) R := by
      intro t ht; simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at ht
      exact hχ_supp (subset_tsupport χ ht.1)
    have hmeas : AEStronglyMeasurable (fun t => χ t * sobolevVal u t) volume :=
      hχ.continuous.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable _).mono_ac (volume_ac_weightedMeasure d))
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := volume.restrict (closedBall (0 : Space d) R)) (p := 1) (q := q) Fact.out hmeas.restrict
    rw [Measure.restrict_apply_univ, eLpNorm_restrict_eq_of_support_subset hsupp_sub,
      eLpNorm_one_eq_lintegral_enorm] at h1
    have hpow : (volume (closedBall (0 : Space d) R)) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) =
        ENNReal.ofReal ((volume (closedBall (0 : Space d) R)).toReal ^ (1 - q⁻¹.toReal)) := by
      have hq_inv : 1 / q.toReal = q⁻¹.toReal := by
        by_cases hq_top : q = ⊤
        · subst hq_top; simp
        · rw [one_div, ENNReal.toReal_inv]
      rw [ENNReal.toReal_one, div_one, hq_inv]
      conv_lhs => rw [← ENNReal.ofReal_toReal hvolR_lt.ne]
      exact ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
        (sub_nonneg.mpr (inv_toReal_le_one Fact.out))
    have hq_bd : eLpNorm (fun t => χ t * sobolevVal u t) q (volume.restrict (closedBall (0 : Space d) R)) ≤
        ENNReal.ofReal M_χ * ENNReal.ofReal ‖u‖ := by
      calc eLpNorm (fun t => χ t * sobolevVal u t) q (volume.restrict (closedBall (0 : Space d) R))
          ≤ eLpNorm (fun t => χ t * sobolevVal u t) q volume :=
            eLpNorm_mono_measure _ Measure.restrict_le_self
        _ ≤ eLpNorm (M_χ • fun t => sobolevVal u t) q volume := by
            refine eLpNorm_mono_enorm fun t => ?_
            rw [enorm_mul, Pi.smul_apply, smul_eq_mul, enorm_mul]
            refine mul_le_mul_of_nonneg_right ?_ bot_le
            rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_of_nonneg hM_χ_nn]
            exact ENNReal.ofReal_le_ofReal (hM_χ ⟨0, Nat.zero_lt_succ k⟩ Fin.elim0 t)
        _ = ENNReal.ofReal M_χ * eLpNorm (fun t => sobolevVal u t) q volume := by
            rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM_χ_nn]
        _ ≤ ENNReal.ofReal M_χ * weakJetNorm d k q u :=
            mul_le_mul_of_nonneg_left
              (le_iSup (fun j : JetIdx d k => eLpNorm (fun x => sobolevDeriv u j.1 j.2 x) q volume)
                (⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩ : JetIdx d k)) bot_le
        _ ≤ ENNReal.ofReal M_χ * ENNReal.ofReal ‖u‖ :=
            mul_le_mul_of_nonneg_left (weakJetNorm_le_norm u) bot_le
    rw [hpow] at h1
    calc ∫⁻ t, ‖χ t * sobolevVal u t‖ₑ
        ≤ (ENNReal.ofReal M_χ * ENNReal.ofReal ‖u‖) *
            ENNReal.ofReal ((volume (closedBall (0 : Space d) R)).toReal ^ (1 - q⁻¹.toReal)) :=
          h1.trans (mul_le_mul_of_nonneg_right hq_bd bot_le)
      _ = ENNReal.ofReal (M_χ * (volume (closedBall (0 : Space d) R)).toReal ^ (1 - q⁻¹.toReal) * ‖u‖) := by
          rw [mul_right_comm, ← ENNReal.ofReal_mul hM_χ_nn, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (C_L1 * ‖u‖) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by dsimp only [C_L1]; linarith) (norm_nonneg u))
  -- For each n, build compact mollified operator K_n : W^{k,q}(nu) →L[ℝ] Lp r nu
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp only [ε]; positivity
  have hε_le1 : ∀ n, ε n ≤ 1 := fun n => div_le_one_of_le₀ (by linarith) (by positivity)
  have hbuild : ∀ n : ℕ, ∃ T : WeightedSobolev d k q →L[ℝ] (K →ᵇ ℝ),
      IsCompactOperator T ∧
      ∀ (u : WeightedSobolev d k q) (x : K),
        T u x = mollify (ε n) (hε_pos n) (fun t => χ t * sobolevVal u t) x.1 := by
    intro n
    set ρ := (stdBump d (ε n) (hε_pos n)).normed volume
    have hρ_cd : ContDiff ℝ ∞ ρ := (stdBump d (ε n) (hε_pos n)).contDiff_normed
    have hρ_cs : HasCompactSupport ρ := (stdBump d (ε n) (hε_pos n)).hasCompactSupport_normed
    obtain ⟨M₀, hM₀⟩ := hρ_cd.continuous.bounded_above_of_compact_support hρ_cs
    have hfd_cs : HasCompactSupport (fderiv ℝ ρ) := hρ_cs.fderiv ℝ
    obtain ⟨M₁, hM₁⟩ := (hρ_cd.continuous_fderiv (by simp)).bounded_above_of_compact_support hfd_cs
    let B₀ : ℝ := max M₀ 0 + 1
    let B₁ : ℝ := max M₁ 0 + 1
    have hB₀_pos : 0 < B₀ := by positivity
    have hB₁_pos : 0 < B₁ := by positivity
    have hρ_bd : ∀ z, ‖ρ z‖ ≤ B₀ := fun z => (hM₀ z).trans ((le_max_left _ _).trans (by dsimp only [B₀]; linarith))
    have hρ_lip : ∀ z₁ z₂, ‖ρ z₁ - ρ z₂‖ ≤ B₁ * ‖z₁ - z₂‖ := fun z₁ z₂ => by
      apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
      · intro z _; exact (hρ_cd.differentiable (by simp)).differentiableAt
      · intro z _; exact (hM₁ z).trans ((le_max_left _ _).trans (by dsimp only [B₁]; linarith))
      · exact convex_univ
      · trivial
      · trivial
    have hg_loc : ∀ u : WeightedSobolev d k q, LocallyIntegrable (fun t => χ t * sobolevVal u t) volume :=
      fun u => (lp_locallyIntegrable_volume (sobolevVal u)).continuous_mul hχ.continuous
    have hmoll_bd : ∀ (u : WeightedSobolev d k q) (x : Space d),
        ‖mollify (ε n) (hε_pos n) (fun t => χ t * sobolevVal u t) x‖ ≤ B₀ * C_L1 * ‖u‖ := by
      intro u x
      have hswap : mollify (ε n) (hε_pos n) (fun t => χ t * sobolevVal u t) x =
          ∫ t, ρ (x - t) * (χ t * sobolevVal u t) := by
        dsimp only [mollify]; rw [convolution_eq_swap]; rfl
      rw [hswap]
      have h1 : ‖∫ t, ρ (x - t) * (χ t * sobolevVal u t)‖ₑ ≤ ENNReal.ofReal (B₀ * C_L1 * ‖u‖) := by
        calc ‖∫ t, ρ (x - t) * (χ t * sobolevVal u t)‖ₑ
            ≤ ∫⁻ t, ‖ρ (x - t) * (χ t * sobolevVal u t)‖ₑ := enorm_integral_le_lintegral_enorm _
          _ ≤ ∫⁻ t, ENNReal.ofReal B₀ * ‖χ t * sobolevVal u t‖ₑ := by
              refine lintegral_mono fun t => ?_
              rw [enorm_mul]
              exact mul_le_mul_of_nonneg_right
                (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hρ_bd (x - t))) bot_le
          _ = ENNReal.ofReal B₀ * ∫⁻ t, ‖χ t * sobolevVal u t‖ₑ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal B₀ * ENNReal.ofReal (C_L1 * ‖u‖) :=
              mul_le_mul_of_nonneg_left (hL1_bound u) bot_le
          _ = ENNReal.ofReal (B₀ * C_L1 * ‖u‖) := by
              rw [← ENNReal.ofReal_mul hB₀_pos.le]; congr 1; ring
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ B₀ * C_L1 * ‖u‖)] using h2
    have hmoll_lip : ∀ (u : WeightedSobolev d k q) (x y : Space d),
        ‖mollify (ε n) (hε_pos n) (fun t => χ t * sobolevVal u t) x -
         mollify (ε n) (hε_pos n) (fun t => χ t * sobolevVal u t) y‖ ≤
          B₁ * C_L1 * ‖u‖ * ‖x - y‖ := by
      intro u x y
      have hswap : ∀ z, mollify (ε n) (hε_pos n) (fun t => χ t * sobolevVal u t) z =
          ∫ t, ρ (z - t) * (χ t * sobolevVal u t) := fun z => by
        dsimp only [mollify]; rw [convolution_eq_swap]; rfl
      have hint : ∀ z, Integrable (fun t => ρ (z - t) * (χ t * sobolevVal u t)) volume := fun z => by
        have h1 : Integrable (fun t => ρ t * (χ (z - t) * sobolevVal u (z - t))) volume :=
          hρ_cs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
            hρ_cd.continuous (hg_loc u) z
        have hmp := Measure.measurePreserving_sub_left (volume : Measure (Space d)) z
        have h2 := hmp.integrable_comp_emb (MeasurableEquiv.subLeft z).measurableEmbedding |>.mpr h1
        have hEq : ((fun t => ρ t * (χ (z - t) * sobolevVal u (z - t))) ∘ fun t => z - t) =
            fun t => ρ (z - t) * (χ t * sobolevVal u t) := by
          funext t; simp [_root_.sub_sub_cancel]
        rwa [hEq] at h2
      rw [hswap x, hswap y, ← integral_sub (hint x) (hint y)]
      have h1 : ‖∫ t, (ρ (x - t) * (χ t * sobolevVal u t) - ρ (y - t) * (χ t * sobolevVal u t))‖ₑ ≤
          ENNReal.ofReal (B₁ * C_L1 * ‖u‖ * ‖x - y‖) := by
        calc ‖∫ t, (ρ (x - t) * (χ t * sobolevVal u t) - ρ (y - t) * (χ t * sobolevVal u t))‖ₑ
            ≤ ∫⁻ t, ‖(ρ (x - t) - ρ (y - t)) * (χ t * sobolevVal u t)‖ₑ := by
              have hEq : (fun t => ρ (x - t) * (χ t * sobolevVal u t) -
                  ρ (y - t) * (χ t * sobolevVal u t)) =
                  fun t => (ρ (x - t) - ρ (y - t)) * (χ t * sobolevVal u t) := by
                funext t; ring
              rw [hEq]; exact enorm_integral_le_lintegral_enorm _
          _ ≤ ∫⁻ t, ENNReal.ofReal (B₁ * ‖x - y‖) * ‖χ t * sobolevVal u t‖ₑ := by
              refine lintegral_mono fun t => ?_
              rw [enorm_mul]
              refine mul_le_mul_of_nonneg_right ?_ bot_le
              rw [← ofReal_norm]
              have hsub : (x - t) - (y - t) = x - y := sub_sub_sub_cancel_right x y t
              exact ENNReal.ofReal_le_ofReal (by simpa [hsub] using hρ_lip (x - t) (y - t))
          _ = ENNReal.ofReal (B₁ * ‖x - y‖) * ∫⁻ t, ‖χ t * sobolevVal u t‖ₑ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (B₁ * ‖x - y‖) * ENNReal.ofReal (C_L1 * ‖u‖) :=
              mul_le_mul_of_nonneg_left (hL1_bound u) bot_le
          _ = ENNReal.ofReal (B₁ * C_L1 * ‖u‖ * ‖x - y‖) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ B₁ * C_L1 * ‖u‖ * ‖x - y‖)] using h2
    let toBCF : WeightedSobolev d k q → (K →ᵇ ℝ) := fun u =>
      BoundedContinuousFunction.mkOfCompact
        ⟨fun x : K => mollify (ε n) (hε_pos n) (fun t => χ t * sobolevVal u t) x.1,
          (mollify_contDiff (hε_pos n) (hg_loc u)).continuous.comp continuous_subtype_val⟩
    let T : WeightedSobolev d k q →L[ℝ] (K →ᵇ ℝ) := LinearMap.mkContinuous
      { toFun := toBCF
        map_add' := fun u v => by
          ext ⟨x, _⟩
          change mollify (ε n) (hε_pos n) (fun t => χ t * sobolevVal (u + v) t) x =
            mollify (ε n) (hε_pos n) (fun t => χ t * sobolevVal u t) x +
            mollify (ε n) (hε_pos n) (fun t => χ t * sobolevVal v t) x
          have hae : (fun t => χ t * sobolevVal (u + v) t) =ᵐ[volume]
              fun t => χ t * sobolevVal u t + χ t * sobolevVal v t := by
            filter_upwards [ae_weightedMeasure_iff_ae_volume.mp
              (Lp.coeFn_add (sobolevVal u) (sobolevVal v))] with t ht
            have hadd : sobolevVal (u + v) t = sobolevVal u t + sobolevVal v t := ht
            rw [hadd]; ring
          rw [mollify_congr_ae (hε_pos n) hae x]
          dsimp only [mollify, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
          have h1 : Integrable (fun t => ρ t * (χ (x - t) * sobolevVal u (x - t))) volume :=
            hρ_cs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
              hρ_cd.continuous (hg_loc u) x
          have h2 : Integrable (fun t => ρ t * (χ (x - t) * sobolevVal v (x - t))) volume :=
            hρ_cs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
              hρ_cd.continuous (hg_loc v) x
          have hEq : (fun t => ρ t * (χ (x - t) * sobolevVal u (x - t) +
              χ (x - t) * sobolevVal v (x - t))) =
              fun t => ρ t * (χ (x - t) * sobolevVal u (x - t)) +
                ρ t * (χ (x - t) * sobolevVal v (x - t)) := by funext t; ring
          change ∫ t, ρ t * (χ (x - t) * sobolevVal u (x - t) +
              χ (x - t) * sobolevVal v (x - t)) =
            (∫ t, ρ t * (χ (x - t) * sobolevVal u (x - t))) +
            ∫ t, ρ t * (χ (x - t) * sobolevVal v (x - t))
          rw [hEq, integral_add h1 h2]
        map_smul' := fun c u => by
          ext ⟨x, _⟩
          change mollify (ε n) (hε_pos n) (fun t => χ t * sobolevVal (c • u) t) x =
            c * mollify (ε n) (hε_pos n) (fun t => χ t * sobolevVal u t) x
          have hae : (fun t => χ t * sobolevVal (c • u) t) =ᵐ[volume]
              fun t => c * (χ t * sobolevVal u t) := by
            filter_upwards [ae_weightedMeasure_iff_ae_volume.mp
              (Lp.coeFn_smul c (sobolevVal u))] with t ht
            have hsm : sobolevVal (c • u) t = c * sobolevVal u t := ht
            rw [hsm]; ring
          rw [mollify_congr_ae (hε_pos n) hae x]
          dsimp only [mollify, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
          have hEq : (fun t => ρ t * (c * (χ (x - t) * sobolevVal u (x - t)))) =
              fun t => c * (ρ t * (χ (x - t) * sobolevVal u (x - t))) := by funext t; ring
          change ∫ t, ρ t * (c * (χ (x - t) * sobolevVal u (x - t))) =
            c * ∫ t, ρ t * (χ (x - t) * sobolevVal u (x - t))
          rw [hEq, integral_const_mul] }
      (B₀ * C_L1) fun u => by
        refine BoundedContinuousFunction.norm_le (by positivity) |>.mpr fun x => ?_
        exact hmoll_bd u x.1
    refine ⟨T, ?_, fun _ _ => rfl⟩
    change IsCompactOperator T.toLinearMap
    rw [isCompactOperator_iff_isCompact_closure_image_closedBall _ zero_lt_one]
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℝ) (B₀ * C_L1))
      (isCompact_closedBall 0 (B₀ * C_L1)) (T '' closedBall (0 : WeightedSobolev d k q) 1) ?_ ?_
    · rintro _ x ⟨u, hu, rfl⟩
      rw [mem_closedBall_zero_iff] at hu ⊢
      calc ‖T u x‖ ≤ B₀ * C_L1 * ‖u‖ := hmoll_bd u x.1
        _ ≤ B₀ * C_L1 * 1 := mul_le_mul_of_nonneg_left hu (by positivity)
        _ = B₀ * C_L1 := mul_one _
    · intro x
      rw [Metric.equicontinuousAt_iff]
      intro δ hδ
      refine ⟨δ / (B₁ * C_L1), div_pos hδ (by positivity), fun y hy ⟨_, ⟨u, hu, rfl⟩⟩ => ?_⟩
      rw [mem_closedBall_zero_iff] at hu
      change dist (T u x) (T u y) < δ
      rw [dist_eq_norm]
      calc ‖T u x - T u y‖ ≤ B₁ * C_L1 * ‖u‖ * ‖x.1 - y.1‖ := hmoll_lip u x.1 y.1
        _ ≤ B₁ * C_L1 * 1 * dist x y := by
            rw [← dist_eq_norm]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hu (by positivity)) dist_nonneg
        _ = B₁ * C_L1 * 1 * dist y x := by rw [dist_comm]
        _ < B₁ * C_L1 * 1 * (δ / (B₁ * C_L1)) :=
            mul_lt_mul_of_pos_left hy (by positivity)
        _ = δ := by field_simp
  choose T hT_comp hT_eq using hbuild
  let E := bcfToLpCLM d r (R + 1) (by linarith)
  let K_op : ℕ → WeightedSobolev d k q →L[ℝ] Lp ℝ r (weightedMeasure d) := fun n => E.comp (T n)
  have hK_comp : ∀ n, IsCompactOperator (K_op n) := fun n => (hT_comp n).clm_comp E
  -- Show K_op n → cutoffCLM in operator norm!
  obtain ⟨θ, hθ_pos, C_rate, hC_rate_pos, hC_rate⟩ :=
    weak_sobolev_and_mollify_rate hd hk (q := q) (r := r) hkr R hR_pos
  let W₁ : ℝ := Real.sqrt (1 + (R + 1))
  have hW₁_ge1 : 1 ≤ W₁ := by rw [Real.one_le_sqrt]; linarith
  let C_tot : ℝ := W₁ * C_rate * ((2 ^ k : ℝ) * M_χ + 1)
  have hnorm_bound : ∀ n, ‖K_op n - cutoffCLM hd hk q r hkr hχ hcs‖ ≤ C_tot * (ε n) ^ θ := by
    intro n
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    let v := mulSmooth hχ hcs u
    have hv_ae_vol : (fun x => χ x * sobolevVal u x) =ᵐ[volume] (fun x => sobolevVal v x) :=
      (mulSmooth_sobolevVal_ae hχ hcs u).symm
    have hv_zero : ∀ᵐ x ∂volume, x ∉ closedBall (0 : Space d) R → sobolevVal v x = 0 := by
      filter_upwards [hv_ae_vol] with x hx hnot
      rw [← hx]
      have hχ0 : χ x = 0 := by by_contra hne; exact hnot (hχ_supp (subset_tsupport χ hne))
      rw [hχ0, zero_mul]
    have htsupp_moll : tsupport (mollify (ε n) (hε_pos n) (fun t => sobolevVal v t)) ⊆ K :=
      (tsupport_mollify_subset (hε_pos n) hv_zero).trans
        (closedBall_subset_closedBall (by linarith [hε_le1 n]))
    have hdiff_ae : ((K_op n - cutoffCLM hd hk q r hkr hχ hcs) u : Space d → ℝ) =ᵐ[weightedMeasure d]
        fun x => mollify (ε n) (hε_pos n) (fun t => sobolevVal v t) x - sobolevVal v x := by
      classical
      filter_upwards [Lp.coeFn_sub (K_op n u) (cutoffCLM hd hk q r hkr hχ hcs u),
        bcfToLpCLM_ae (r := r) (by linarith) (T n u), cutoffCLM_ae hd hk hkr hχ hcs u,
        ae_weightedMeasure_iff_ae_volume.mpr hv_ae_vol] with x h1 h2 h3 h4
      change (K_op n u - cutoffCLM hd hk q r hkr hχ hcs u : Lp ℝ r (weightedMeasure d)) x = _
      rw [h1, Pi.sub_apply]
      dsimp only [K_op, E, ContinuousLinearMap.comp_apply]
      rw [h2, h3, h4]
      have hm_eq : mollify (ε n) (hε_pos n) (fun t => χ t * sobolevVal u t) x =
          mollify (ε n) (hε_pos n) (fun t => sobolevVal v t) x :=
        mollify_congr_ae (hε_pos n) hv_ae_vol x
      change (if hx : x ∈ K then T n u ⟨x, hx⟩ else 0) - _ = _
      by_cases hx : x ∈ K
      · rw [dif_pos hx, hT_eq n u ⟨x, hx⟩, hm_eq]
      · rw [dif_neg hx]
        have hm0 : mollify (ε n) (hε_pos n) (fun t => sobolevVal v t) x = 0 := by
          by_contra hne; exact hx (htsupp_moll (subset_tsupport _ hne))
        rw [hm0]
    have hdiff_supp : ∀ᵐ x ∂(weightedMeasure d), x ∉ K →
        mollify (ε n) (hε_pos n) (fun t => sobolevVal v t) x - sobolevVal v x = 0 := by
      filter_upwards [ae_weightedMeasure_iff_ae_volume.mpr hv_zero] with x hvx hnot
      have hm0 : mollify (ε n) (hε_pos n) (fun t => sobolevVal v t) x = 0 := by
        by_contra hne; exact hnot (htsupp_moll (subset_tsupport _ hne))
      have hv0 : sobolevVal v x = 0 := hvx fun hmem =>
        hnot (closedBall_subset_closedBall (by linarith) hmem)
      rw [hm0, hv0, sub_zero]
    have hjet_le : weakJetNorm d k q v ≤ ENNReal.ofReal ((2 ^ k : ℝ) * M_χ + 1) * ENNReal.ofReal ‖u‖ := by
      calc weakJetNorm d k q v
          ≤ ENNReal.ofReal ((2 ^ k : ℝ) * M_χ) *
              ⨆ i : JetIdx d k, eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q (volume.restrict (tsupport χ)) :=
            weakJetNorm_mulSmooth_le hχ hcs hM_χ_nn hM_χ u
        _ ≤ ENNReal.ofReal ((2 ^ k : ℝ) * M_χ + 1) * weakJetNorm d k q u :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith))
              (iSup_le fun i => (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
                (le_iSup (fun j : JetIdx d k => eLpNorm (fun x => sobolevDeriv u j.1 j.2 x) q volume) i))
        _ ≤ ENNReal.ofReal ((2 ^ k : ℝ) * M_χ + 1) * ENNReal.ofReal ‖u‖ :=
            mul_le_mul_of_nonneg_left (weakJetNorm_le_norm u) bot_le
    have hW₁_pow : ENNReal.ofReal W₁ ^ r⁻¹.toReal ≤ ENNReal.ofReal W₁ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_one_le hW₁_ge1 (inv_toReal_le_one Fact.out))
    have hnu_bd : eLpNorm (fun x => ((K_op n - cutoffCLM hd hk q r hkr hχ hcs) u : Space d → ℝ) x)
        r (weightedMeasure d) ≤ ENNReal.ofReal (C_tot * (ε n) ^ θ * ‖u‖) := by
      rw [eLpNorm_congr_ae hdiff_ae]
      have h1 := eLpNorm_weightedMeasure_le_of_ae_zero measurableSet_closedBall (by positivity : 0 < W₁)
        (fun x hx => Real.sqrt_le_sqrt (by linarith [mem_closedBall_zero_iff.mp hx]))
        r hdiff_supp
      calc eLpNorm (fun x => mollify (ε n) (hε_pos n) (fun t => sobolevVal v t) x - sobolevVal v x)
            r (weightedMeasure d)
          ≤ ENNReal.ofReal W₁ ^ r⁻¹.toReal *
              eLpNorm (fun x => mollify (ε n) (hε_pos n) (fun t => sobolevVal v t) x - sobolevVal v x)
                r volume := h1
        _ ≤ ENNReal.ofReal W₁ *
              (ENNReal.ofReal (C_rate * (ε n) ^ θ) * weakJetNorm d k q v) :=
            mul_le_mul' hW₁_pow ((hC_rate 0 v hv_zero).2 (ε n) (hε_pos n))
        _ ≤ ENNReal.ofReal W₁ *
              (ENNReal.ofReal (C_rate * (ε n) ^ θ) *
                (ENNReal.ofReal ((2 ^ k : ℝ) * M_χ + 1) * ENNReal.ofReal ‖u‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjet_le bot_le) bot_le
        _ = ENNReal.ofReal (C_tot * (ε n) ^ θ * ‖u‖) := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; simp only [C_tot]; ring
    rw [Lp.norm_def]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnu_bd
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto
  have htend_norm : Tendsto (fun n => ‖K_op n - cutoffCLM hd hk q r hkr hχ hcs‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => C_tot * (ε n) ^ θ) atTop (𝓝 0) := by
      have h1 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n => (ε n) ^ θ) atTop (𝓝 ((0 : ℝ) ^ θ)) :=
        (Real.continuous_rpow_const hθ_pos.le).tendsto 0 |>.comp h1
      rw [Real.zero_rpow hθ_pos.ne'] at h2
      simpa using h2.const_mul C_tot
    exact squeeze_zero (fun n => norm_nonneg _) hnorm_bound h0
  have htend : Tendsto K_op atTop (𝓝 (cutoffCLM hd hk q r hkr hχ hcs)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr htend_norm
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall hK_comp)

/-- Bounded multiplication operator f ↦ ω⁻¹ * f on L^r(nu) (since 0 < ω⁻¹ ≤ 1). -/
lemma memLp_mulWeightInv {d : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (f : Lp ℝ r (weightedMeasure d)) :
    MemLp (fun x => (weight d x)⁻¹ * f x) r (weightedMeasure d) ∧
    eLpNorm (fun x => (weight d x)⁻¹ * f x) r (weightedMeasure d) ≤
      eLpNorm (fun x => f x) r (weightedMeasure d) := by
  have hmeas : AEStronglyMeasurable (fun x => (weight d x)⁻¹ * f x) (weightedMeasure d) :=
    ((weight_continuous d).inv₀ fun x => (weight_pos d x).ne').aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)
  have hbd : eLpNorm (fun x => (weight d x)⁻¹ * f x) r (weightedMeasure d) ≤
      eLpNorm (fun x => f x) r (weightedMeasure d) := by
    refine eLpNorm_mono_enorm fun x => ?_
    rw [enorm_mul]
    calc ‖(weight d x)⁻¹‖ₑ * ‖f x‖ₑ ≤ 1 * ‖f x‖ₑ := by
          refine mul_le_mul_of_nonneg_right ?_ bot_le
          rw [← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr (weight_pos d x).le),
            ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (one_le_weight d x))
      _ = ‖f x‖ₑ := one_mul _
  exact ⟨⟨hmeas, hbd.trans_lt (Lp.eLpNorm_lt_top f)⟩, hbd⟩

noncomputable def mulWeightInvCLM (d : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    Lp ℝ r (weightedMeasure d) →L[ℝ] Lp ℝ r (weightedMeasure d) :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mulWeightInv f).1.toLp (fun x => (weight d x)⁻¹ * f x)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(memLp_mulWeightInv (f + g)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_mulWeightInv f).1.toLp _) ((memLp_mulWeightInv g).1.toLp _),
          (memLp_mulWeightInv f).1.coeFn_toLp, (memLp_mulWeightInv g).1.coeFn_toLp,
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]; ring
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(memLp_mulWeightInv (c • f)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mulWeightInv f).1.toLp _), (memLp_mulWeightInv f).1.coeFn_toLp,
          Lp.coeFn_smul c f] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4]; ring }
    1 fun f => by
      change ‖(memLp_mulWeightInv f).1.toLp (fun x => (weight d x)⁻¹ * f x)‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_mulWeightInv f).1.coeFn_toLp]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (memLp_mulWeightInv f).2

lemma mulWeightInvCLM_ae {d : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (f : Lp ℝ r (weightedMeasure d)) :
    (mulWeightInvCLM d r f : Space d → ℝ) =ᵐ[weightedMeasure d]
      fun x => (weight d x)⁻¹ * f x :=
  (memLp_mulWeightInv f).1.coeFn_toLp

/-! ## Section 7: Global Tail Decay and Sufficiency for Both Pairings -/

lemma tsum_rpow_le_rpow_tsum {ι : Type*} (a : ι → ℝ≥0∞) {θ : ℝ} (hθ : 1 ≤ θ) :
    ∑' i, (a i) ^ θ ≤ (∑' i, a i) ^ θ := by
  by_cases hθ1 : θ = 1
  · subst hθ1; simp
  have hθ_gt1 : 1 < θ := lt_of_le_of_ne hθ (Ne.symm hθ1)
  have hθm1_pos : 0 < θ - 1 := sub_pos.mpr hθ_gt1
  set S : ℝ≥0∞ := ∑' i, a i
  have hle : ∀ i, (a i) ^ θ ≤ a i * S ^ (θ - 1) := fun i => by
    have hai : a i ≤ S := ENNReal.le_tsum i
    calc (a i) ^ θ = (a i) ^ (1 + (θ - 1)) := by congr 1; ring
      _ = a i * (a i) ^ (θ - 1) := by
          rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hθm1_pos.le, ENNReal.rpow_one]
      _ ≤ a i * S ^ (θ - 1) :=
          mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hai hθm1_pos.le) bot_le
  calc ∑' i, (a i) ^ θ
      ≤ ∑' i, a i * S ^ (θ - 1) := ENNReal.tsum_le_tsum hle
    _ = (∑' i, a i) * S ^ (θ - 1) := ENNReal.tsum_mul_right
    _ = S ^ (1 + (θ - 1)) := by
        rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hθm1_pos.le, ENNReal.rpow_one]
    _ = S ^ θ := by congr 1; ring

def cubeCorner (d : ℕ) (j : Fin d → ℤ) : Space d :=
  WithLp.toLp 2 (fun i : Fin d => (j i : ℝ))

def unitCube (d : ℕ) (j : Fin d → ℤ) : Set (Space d) :=
  {x | ∀ i : Fin d, (j i : ℝ) ≤ x i ∧ x i < (j i : ℝ) + 1}

lemma measurableSet_unitCube (d : ℕ) (j : Fin d → ℤ) : MeasurableSet (unitCube d j) := by
  have hEq : unitCube d j = ⋂ i : Fin d, (fun x : Space d => x i) ⁻¹' Ico (j i : ℝ) ((j i : ℝ) + 1) := by
    ext x; simp [unitCube, mem_Ico]
  rw [hEq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable

lemma mem_unitCube_floor (d : ℕ) (x : Space d) : x ∈ unitCube d (fun i => ⌊x i⌋) :=
  fun i => ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩

lemma unitCube_subset_closedBall (d : ℕ) (j : Fin d → ℤ) :
    unitCube d j ⊆ closedBall (cubeCorner d j) (Real.sqrt d) := by
  intro x hx
  rw [mem_closedBall, dist_eq_norm]
  have hsq : ‖x - cubeCorner d j‖ ^ 2 ≤ (d : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖(x - cubeCorner d j) i‖ ^ 2
        ≤ ∑ _i : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : 0 ≤ x i - (j i : ℝ) := sub_nonneg.mpr (hx i).1
          have h2 : x i - (j i : ℝ) ≤ 1 := by linarith [(hx i).2]
          have h3 : ‖(x - cubeCorner d j) i‖ ≤ 1 := by
            change |x i - (j i : ℝ)| ≤ 1
            rw [abs_of_nonneg h1]; exact h2
          nlinarith [norm_nonneg ((x - cubeCorner d j) i)]
      _ = (d : ℝ) := by simp
  calc ‖x - cubeCorner d j‖ = Real.sqrt (‖x - cubeCorner d j‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt d := Real.sqrt_le_sqrt hsq

lemma cubeBall_overlap (d : ℕ) :
    ∃ N : ℕ, ∀ x : Space d,
      (∑' j : Fin d → ℤ,
        (closedBall (cubeCorner d j) (Real.sqrt d + 1)).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤
        (N : ℝ≥0∞) := by
  let L : ℤ := (Nat.ceil (Real.sqrt d + 1) : ℤ) + 2
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨((2 * L + 1).toNat) ^ d, fun x => ?_⟩
  let S : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun i : Fin d => Finset.Icc (⌊x i⌋ - L) (⌊x i⌋ + L)
  have hsupp : ∀ j : Fin d → ℤ, j ∉ S →
      (closedBall (cubeCorner d j) (Real.sqrt d + 1)).indicator (fun _ => (1 : ℝ≥0∞)) x = 0 := by
    intro j hj
    refine indicator_of_notMem (fun hmem => hj ?_) _
    rw [mem_closedBall, dist_eq_norm] at hmem
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hi : |x i - (j i : ℝ)| ≤ Real.sqrt d + 1 := by
      have h1 : ‖(x - cubeCorner d j) i‖ ≤ ‖x - cubeCorner d j‖ := PiLp.norm_apply_le _ i
      have h2 : |x i - (j i : ℝ)| ≤ ‖x - cubeCorner d j‖ := by
        simpa [cubeCorner, Real.norm_eq_abs] using h1
      exact h2.trans hmem
    have hceil : Real.sqrt d + 1 ≤ (Nat.ceil (Real.sqrt d + 1) : ℝ) := Nat.le_ceil _
    have hfl1 : (⌊x i⌋ : ℝ) ≤ x i := Int.floor_le (x i)
    have hfl2 : x i < (⌊x i⌋ : ℝ) + 1 := Int.lt_floor_add_one (x i)
    have habs := abs_le.mp hi
    have hL_real : (L : ℝ) = (Nat.ceil (Real.sqrt d + 1) : ℝ) + 2 := by
      dsimp only [L]; push_cast; rfl
    constructor
    · have : ((⌊x i⌋ - L : ℤ) : ℝ) ≤ (j i : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : (j i : ℝ) ≤ ((⌊x i⌋ + L : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  rw [tsum_eq_sum hsupp]
  calc ∑ j ∈ S, (closedBall (cubeCorner d j) (Real.sqrt d + 1)).indicator (fun _ => (1 : ℝ≥0∞)) x
      ≤ ∑ _j ∈ S, (1 : ℝ≥0∞) := Finset.sum_le_sum fun j _ => by
        by_cases h : x ∈ closedBall (cubeCorner d j) (Real.sqrt d + 1)
        · simp [indicator_of_mem h]
        · simp [indicator_of_notMem h]
    _ = (S.card : ℝ≥0∞) := by simp
    _ = (((2 * L + 1).toNat ^ d : ℕ) : ℝ≥0∞) := by
        congr 1
        dsimp only [S]
        rw [Fintype.card_piFinset]
        have hcard : ∀ i : Fin d, (Finset.Icc (⌊x i⌋ - L) (⌊x i⌋ + L)).card = (2 * L + 1).toNat := fun i => by
          rw [Int.card_Icc]
          congr 1; ring
        simp [hcard]

/-- Local weighted Sobolev estimate on every unit cube Q_j with constant independent of j. -/
lemma unitCube_weighted_local_bound {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {q r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (hkr : (d : ℝ) * max (q⁻¹.toReal - r⁻¹.toReal) 0 < (k : ℝ)) (β : ℝ) :
    ∃ C > 0, ∀ (j : Fin d → ℤ) (u : WeightedSobolev d k q),
      eLpNorm (fun x => (weight d x) ^ β * sobolevVal u x) r
          ((weightedMeasure d).restrict (unitCube d j)) ≤
        ENNReal.ofReal (C * (weight d (cubeCorner d j)) ^ (β + r⁻¹.toReal - q⁻¹.toReal)) *
          ⨆ i : JetIdx d k, eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q
            ((weightedMeasure d).restrict (closedBall (cubeCorner d j) (Real.sqrt d + 1))) := by
  let R : ℝ := Real.sqrt d + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  let bump0 : ContDiffBump (0 : Space d) := ⟨Real.sqrt d, R, hsqrt_pos, by dsimp only [R]; linarith⟩
  let η₀ : Space d → ℝ := bump0
  have hη₀_cd : ContDiff ℝ ∞ η₀ := bump0.contDiff
  have hη₀_cs : HasCompactSupport η₀ := bump0.hasCompactSupport
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_bound_partialDeriv (k := k) hη₀_cd hη₀_cs
  obtain ⟨_, _, C_s, hC_s_pos, hC_s⟩ := weak_sobolev_and_mollify_rate hd hk (q := q) (r := r) hkr R hR_pos
  let C_w : ℝ := Real.sqrt (1 + R)
  have hC_w_ge1 : 1 ≤ C_w := by rw [Real.one_le_sqrt]; linarith
  have hC_w_pos : 0 < C_w := lt_of_lt_of_le zero_lt_one hC_w_ge1
  let C : ℝ := C_w ^ |β| * C_w ^ r⁻¹.toReal * C_w ^ q⁻¹.toReal * (C_s * ((2 ^ k : ℝ) * M₀ + 1))
  refine ⟨C, by positivity, fun j u => ?_⟩
  let c : Space d := cubeCorner d j
  have hwc_pos : 0 < weight d c := weight_pos d c
  let Q : Set (Space d) := unitCube d j
  let B : Set (Space d) := closedBall c R
  let η : Space d → ℝ := fun x => η₀ (x - c)
  have hη_cd : ContDiff ℝ ∞ η := hη₀_cd.comp (contDiff_id.sub contDiff_const)
  have hη_supp : tsupport η ⊆ B := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    have hmem : x - c ∈ ball (0 : Space d) R := by
      have : x - c ∈ Function.support η₀ := hx
      rwa [bump0.support_eq] at this
    rw [mem_ball_zero_iff] at hmem
    exact mem_closedBall.mpr (by rw [dist_eq_norm]; exact hmem.le)
  have hη_cs : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c R)
      ((subset_tsupport η).trans hη_supp)
  have hη_one : ∀ x ∈ Q, η x = 1 := fun x hx => by
    have hmem : x - c ∈ closedBall (0 : Space d) (Real.sqrt d) := by
      have hsub := unitCube_subset_closedBall d j hx
      rw [mem_closedBall, dist_eq_norm] at hsub
      exact mem_closedBall_zero_iff.mpr hsub
    exact bump0.one_of_mem_closedBall hmem
  have hη_deriv : ∀ (m : Fin (k + 1)) (δ : Fin m.1 → Fin d) (x : Space d),
      |partialDeriv d m.1 δ η x| ≤ M₀ := fun m δ x => by
    have hEq : partialDeriv d m.1 δ η x = partialDeriv d m.1 δ η₀ (x - c) := by
      have h1 := partialDeriv_comp_add_right m.1 δ hη₀_cd (-c) x
      simpa [η, sub_eq_add_neg] using h1
    rw [hEq]
    exact hM₀ m δ (x - c)
  -- Weight comparability on B
  have hw_upper : ∀ x ∈ B, weight d x ≤ C_w * weight d c := fun x hx =>
    weight_le_of_dist_le hR_pos.le (by simpa [B, mem_closedBall, dist_eq_norm] using hx)
  have hw_lower : ∀ x ∈ B, C_w⁻¹ * weight d c ≤ weight d x := fun x hx => by
    have h1 : weight d c ≤ C_w * weight d x :=
      weight_le_of_dist_le hR_pos.le (by
        rw [norm_sub_rev]; simpa [B, mem_closedBall, dist_eq_norm] using hx)
    exact (inv_mul_le_iff₀ hC_w_pos).mpr h1
  have hQ_sub_B : Q ⊆ B := (unitCube_subset_closedBall d j).trans
    (closedBall_subset_closedBall (by dsimp only [R]; linarith))
  have hw_beta : ∀ x ∈ Q, (weight d x) ^ β ≤ C_w ^ |β| * (weight d c) ^ β := fun x hx => by
    have hxB := hQ_sub_B hx
    by_cases hβ : 0 ≤ β
    · rw [abs_of_nonneg hβ, ← Real.mul_rpow hC_w_pos.le (weight_pos d c).le]
      exact Real.rpow_le_rpow (weight_pos d x).le (hw_upper x hxB) hβ
    · push Not at hβ
      rw [abs_of_neg hβ]
      have h1 : (weight d x) ^ β ≤ (C_w⁻¹ * weight d c) ^ β :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (hw_lower x hxB) hβ.le
      rw [Real.mul_rpow (by positivity) (weight_pos d c).le,
        Real.inv_rpow hC_w_pos.le, ← Real.rpow_neg hC_w_pos.le] at h1
      exact h1
  let v := mulSmooth hη_cd hη_cs u
  have hv_ae_vol : (fun x => η x * sobolevVal u x) =ᵐ[volume] (fun x => sobolevVal v x) :=
    (mulSmooth_sobolevVal_ae hη_cd hη_cs u).symm
  have hv_zero : ∀ᵐ x ∂volume, x ∉ B → sobolevVal v x = 0 := by
    filter_upwards [hv_ae_vol] with x hx hnot
    rw [← hx]
    have hη0 : η x = 0 := by by_contra hne; exact hnot (hη_supp (subset_tsupport η hne))
    rw [hη0, zero_mul]
  -- Step 1: pull out (weight d x)^β and weight d on Q
  have hstep1 : eLpNorm (fun x => (weight d x) ^ β * sobolevVal u x) r ((weightedMeasure d).restrict Q) ≤
      ENNReal.ofReal (C_w ^ |β| * (weight d c) ^ β) *
        eLpNorm (fun x => sobolevVal u x) r ((weightedMeasure d).restrict Q) := by
    have hEq : (fun x => (weight d x) ^ β * sobolevVal u x) =ᵐ[(weightedMeasure d).restrict Q]
        Q.indicator (fun x => (weight d x) ^ β * sobolevVal u x) := by
      filter_upwards [ae_restrict_mem (measurableSet_unitCube d j)] with x hx
      rw [indicator_of_mem hx]
    have hEq2 : (fun x => sobolevVal u x) =ᵐ[(weightedMeasure d).restrict Q]
        Q.indicator (fun x => sobolevVal u x) := by
      filter_upwards [ae_restrict_mem (measurableSet_unitCube d j)] with x hx
      rw [indicator_of_mem hx]
    rw [eLpNorm_congr_ae hEq, eLpNorm_congr_ae hEq2]
    calc eLpNorm (Q.indicator fun x => (weight d x) ^ β * sobolevVal u x) r ((weightedMeasure d).restrict Q)
        ≤ eLpNorm ((C_w ^ |β| * (weight d c) ^ β) • Q.indicator (fun x => sobolevVal u x))
            r ((weightedMeasure d).restrict Q) := by
          refine eLpNorm_mono_enorm fun x => ?_
          by_cases hx : x ∈ Q
          · rw [indicator_of_mem hx, Pi.smul_apply, smul_eq_mul, indicator_of_mem hx,
              enorm_mul, enorm_mul]
            refine mul_le_mul_of_nonneg_right ?_ bot_le
            rw [← ofReal_norm, ← ofReal_norm,
              Real.norm_of_nonneg (Real.rpow_nonneg (weight_pos d x).le _),
              Real.norm_of_nonneg (by positivity)]
            exact ENNReal.ofReal_le_ofReal (hw_beta x hx)
          · simp [indicator_of_notMem hx]
      _ = ENNReal.ofReal (C_w ^ |β| * (weight d c) ^ β) *
            eLpNorm (Q.indicator fun x => sobolevVal u x) r ((weightedMeasure d).restrict Q) := by
          rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
  -- Step 2: weightedMeasure on Q to volume on Q to volume of v
  have hstep2 : eLpNorm (fun x => sobolevVal u x) r ((weightedMeasure d).restrict Q) ≤
      ENNReal.ofReal ((C_w * weight d c) ^ r⁻¹.toReal) * eLpNorm (fun x => sobolevVal v x) r volume := by
    have h1 := eLpNorm_weightedMeasure_le_of_bound (g := fun x => sobolevVal u x)
      (measurableSet_unitCube d j) (by positivity : 0 < C_w * weight d c)
      (fun x hx => hw_upper x (hQ_sub_B hx)) r
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg] at h1
    have h2 : eLpNorm (fun x => sobolevVal u x) r (volume.restrict Q) ≤
        eLpNorm (fun x => sobolevVal v x) r volume := by
      have haeQ : (fun x => sobolevVal u x) =ᵐ[volume.restrict Q] (fun x => sobolevVal v x) := by
        filter_upwards [ae_restrict_mem (measurableSet_unitCube d j),
          ae_restrict_of_ae hv_ae_vol] with x hx hvx
        rw [← hvx, hη_one x hx, one_mul]
      rw [eLpNorm_congr_ae haeQ]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    exact h1.trans (mul_le_mul_of_nonneg_left h2 bot_le)
  -- Step 3: weak Sobolev bound on v + weakJetNorm_mulSmooth_le + volume on B to nu on B
  have hstep3 : eLpNorm (fun x => sobolevVal v x) r volume ≤
      ENNReal.ofReal (C_s * ((2 ^ k : ℝ) * M₀ + 1) * (C_w * (weight d c)⁻¹) ^ q⁻¹.toReal) *
        ⨆ i : JetIdx d k, eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q ((weightedMeasure d).restrict B) := by
    have hsob := (hC_s c v hv_zero).1
    have hjet : weakJetNorm d k q v ≤
        ENNReal.ofReal ((2 ^ k : ℝ) * M₀ + 1) *
          ⨆ i : JetIdx d k, eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q (volume.restrict B) := by
      calc weakJetNorm d k q v
          ≤ ENNReal.ofReal ((2 ^ k : ℝ) * M₀) *
              ⨆ i : JetIdx d k, eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q (volume.restrict (tsupport η)) :=
            weakJetNorm_mulSmooth_le hη_cd hη_cs hM₀_nn hη_deriv u
        _ ≤ ENNReal.ofReal ((2 ^ k : ℝ) * M₀ + 1) *
              ⨆ i : JetIdx d k, eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q (volume.restrict B) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith))
              (iSup_le fun i => (eLpNorm_mono_measure _ (Measure.restrict_mono hη_supp le_rfl)).trans
                (le_iSup (fun m : JetIdx d k =>
                  eLpNorm (fun x => sobolevDeriv u m.1 m.2 x) q (volume.restrict B)) i))
    have hvol_to_nu : (⨆ i : JetIdx d k, eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q (volume.restrict B)) ≤
        ENNReal.ofReal ((C_w * (weight d c)⁻¹) ^ q⁻¹.toReal) *
          ⨆ i : JetIdx d k, eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q ((weightedMeasure d).restrict B) := by
      refine iSup_le fun i => ?_
      have hlow := eLpNorm_volume_le_weightedMeasure_of_lower
        (g := fun x => sobolevDeriv u i.1 i.2 x) measurableSet_closedBall
        (by positivity : 0 < C_w⁻¹ * weight d c) hw_lower q
      have hinv_mul : ENNReal.ofReal ((C_w * (weight d c)⁻¹) ^ q⁻¹.toReal) *
          ENNReal.ofReal (C_w⁻¹ * weight d c) ^ q⁻¹.toReal = 1 := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_mul (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity)]
        have h1 : C_w * (weight d c)⁻¹ * (C_w⁻¹ * weight d c) = 1 := by
          field_simp [hC_w_pos.ne', (weight_pos d c).ne']
        rw [h1, Real.one_rpow, ENNReal.ofReal_one]
      calc eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q (volume.restrict B)
          = 1 * eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q (volume.restrict B) := (one_mul _).symm
        _ = ENNReal.ofReal ((C_w * (weight d c)⁻¹) ^ q⁻¹.toReal) *
              (ENNReal.ofReal (C_w⁻¹ * weight d c) ^ q⁻¹.toReal *
                eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q (volume.restrict B)) := by
            rw [← mul_assoc, hinv_mul]
        _ ≤ ENNReal.ofReal ((C_w * (weight d c)⁻¹) ^ q⁻¹.toReal) *
              eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q ((weightedMeasure d).restrict B) :=
            mul_le_mul_of_nonneg_left hlow bot_le
        _ ≤ ENNReal.ofReal ((C_w * (weight d c)⁻¹) ^ q⁻¹.toReal) *
              ⨆ m : JetIdx d k, eLpNorm (fun x => sobolevDeriv u m.1 m.2 x) q ((weightedMeasure d).restrict B) :=
            mul_le_mul_of_nonneg_left
              (le_iSup (fun m : JetIdx d k =>
                eLpNorm (fun x => sobolevDeriv u m.1 m.2 x) q ((weightedMeasure d).restrict B)) i) bot_le
    calc eLpNorm (fun x => sobolevVal v x) r volume
        ≤ ENNReal.ofReal C_s * weakJetNorm d k q v := hsob
      _ ≤ ENNReal.ofReal C_s * (ENNReal.ofReal ((2 ^ k : ℝ) * M₀ + 1) *
            (ENNReal.ofReal ((C_w * (weight d c)⁻¹) ^ q⁻¹.toReal) *
              ⨆ i : JetIdx d k, eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q ((weightedMeasure d).restrict B))) :=
          mul_le_mul_of_nonneg_left (hjet.trans (mul_le_mul_of_nonneg_left hvol_to_nu bot_le)) bot_le
      _ = ENNReal.ofReal (C_s * ((2 ^ k : ℝ) * M₀ + 1) * (C_w * (weight d c)⁻¹) ^ q⁻¹.toReal) *
            ⨆ i : JetIdx d k, eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q ((weightedMeasure d).restrict B) := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hC_s_pos.le,
            ← ENNReal.ofReal_mul (by positivity)]
  -- Combine Steps 1, 2, 3!
  calc eLpNorm (fun x => (weight d x) ^ β * sobolevVal u x) r ((weightedMeasure d).restrict Q)
      ≤ ENNReal.ofReal (C_w ^ |β| * (weight d c) ^ β) *
          (ENNReal.ofReal ((C_w * weight d c) ^ r⁻¹.toReal) *
            (ENNReal.ofReal (C_s * ((2 ^ k : ℝ) * M₀ + 1) * (C_w * (weight d c)⁻¹) ^ q⁻¹.toReal) *
              ⨆ i : JetIdx d k, eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q ((weightedMeasure d).restrict B))) :=
        hstep1.trans (mul_le_mul_of_nonneg_left
          (hstep2.trans (mul_le_mul_of_nonneg_left hstep3 bot_le)) bot_le)
    _ = ENNReal.ofReal (C * (weight d c) ^ (β + r⁻¹.toReal - q⁻¹.toReal)) *
          ⨆ i : JetIdx d k, eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q ((weightedMeasure d).restrict B) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [Real.mul_rpow hC_w_pos.le (weight_pos d c).le,
          Real.mul_rpow hC_w_pos.le (inv_nonneg.mpr (weight_pos d c).le),
          Real.inv_rpow (weight_pos d c).le, ← Real.rpow_neg (weight_pos d c).le]
        have hpow_w : (weight d c) ^ β * (weight d c) ^ r⁻¹.toReal * (weight d c) ^ (-q⁻¹.toReal) =
            (weight d c) ^ (β + r⁻¹.toReal - q⁻¹.toReal) := by
          rw [← Real.rpow_add hwc_pos, ← Real.rpow_add hwc_pos, sub_eq_add_neg]
        dsimp only [C]
        calc C_w ^ |β| * weight d c ^ β * (C_w ^ r⁻¹.toReal * weight d c ^ r⁻¹.toReal) *
              (C_s * ((2 ^ k : ℝ) * M₀ + 1) * (C_w ^ q⁻¹.toReal * weight d c ^ (-q⁻¹.toReal)))
            = C_w ^ |β| * C_w ^ r⁻¹.toReal * C_w ^ q⁻¹.toReal * (C_s * ((2 ^ k : ℝ) * M₀ + 1)) *
              (weight d c ^ β * weight d c ^ r⁻¹.toReal * weight d c ^ (-q⁻¹.toReal)) := by ring
          _ = C_w ^ |β| * C_w ^ r⁻¹.toReal * C_w ^ q⁻¹.toReal * (C_s * ((2 ^ k : ℝ) * M₀ + 1)) *
              weight d c ^ (β + r⁻¹.toReal - q⁻¹.toReal) := by rw [hpow_w]

/-- Global tail decay for q <= r via unit cube decomposition (handles both Weighted and Dist q <= r). -/
lemma tail_decay_of_le {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {q r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)] (hqr : q ≤ r)
    (hkr : (d : ℝ) * max (q⁻¹.toReal - r⁻¹.toReal) 0 < (k : ℝ))
    {β : ℝ} (hγ : β + r⁻¹.toReal - q⁻¹.toReal < 0) :
    ∃ C > 0, ∀ (R : ℝ), 2 * (Real.sqrt d + 1) ≤ R → ∀ (u : WeightedSobolev d k q),
      eLpNorm (fun x => (weight d x) ^ β * sobolevVal u x) r
          ((weightedMeasure d).restrict {x : Space d | R ≤ ‖x‖}) ≤
        ENNReal.ofReal (C * (Real.sqrt (1 + R / 2)) ^ (β + r⁻¹.toReal - q⁻¹.toReal)) *
          ENNReal.ofReal ‖u‖ := by
  let γ : ℝ := β + r⁻¹.toReal - q⁻¹.toReal
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := unitCube_weighted_local_bound hd hk (q := q) (r := r) hkr β
  have hcorner_ge : ∀ (R : ℝ), 2 * (Real.sqrt d + 1) ≤ R → ∀ (j : Fin d → ℤ),
      (unitCube d j ∩ {x : Space d | R ≤ ‖x‖}).Nonempty →
      Real.sqrt (1 + R / 2) ≤ weight d (cubeCorner d j) := by
    intro R hR j ⟨x, hxQ, hxR⟩
    have hdist : ‖x - cubeCorner d j‖ ≤ Real.sqrt d := by
      have := unitCube_subset_closedBall d j hxQ
      rwa [mem_closedBall, dist_eq_norm] at this
    have htri : ‖x‖ ≤ ‖cubeCorner d j‖ + ‖x - cubeCorner d j‖ := by
      have hEq : x = cubeCorner d j + (x - cubeCorner d j) := by abel
      conv_lhs => rw [hEq]
      exact norm_add_le _ _
    have hc_ge : R / 2 ≤ ‖cubeCorner d j‖ := by
      have hxR' : R ≤ ‖x‖ := hxR
      linarith
    exact Real.sqrt_le_sqrt (by linarith)
  by_cases hr_top : r = ⊤
  · subst hr_top
    refine ⟨C₀, hC₀_pos, fun R hR u => ?_⟩
    have hR2_pos : 0 < Real.sqrt (1 + R / 2) := Real.sqrt_pos.mpr (by
      have : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _; linarith)
    rw [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm]
    refine essSup_le_of_ae_le _ ?_
    have hbad : ∀ j : Fin d → ℤ, (unitCube d j ∩ {x : Space d | R ≤ ‖x‖}).Nonempty →
        ∀ᵐ x ∂((weightedMeasure d).restrict (unitCube d j)),
          ‖(weight d x) ^ β * sobolevVal u x‖ₑ ≤
            ENNReal.ofReal (C₀ * (Real.sqrt (1 + R / 2)) ^ γ) * ENNReal.ofReal ‖u‖ := by
      intro j hj
      have h1 := hC₀ j u
      rw [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm] at h1
      have hsup_le : (⨆ i : JetIdx d k, eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q
            ((weightedMeasure d).restrict (closedBall (cubeCorner d j) (Real.sqrt d + 1)))) ≤
          ENNReal.ofReal ‖u‖ := by
        refine iSup_le fun i => ?_
        calc eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q
              ((weightedMeasure d).restrict (closedBall (cubeCorner d j) (Real.sqrt d + 1)))
            ≤ eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q (weightedMeasure d) :=
              eLpNorm_mono_measure _ Measure.restrict_le_self
          _ = ENNReal.ofReal ‖sobolevDeriv u i.1 i.2‖ := by
              rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
          _ ≤ ENNReal.ofReal ‖u‖ := ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le u.1 i)
      have hw_le : (weight d (cubeCorner d j)) ^ γ ≤ (Real.sqrt (1 + R / 2)) ^ γ :=
        Real.rpow_le_rpow_of_nonpos hR2_pos (hcorner_ge R hR j hj) hγ.le
      filter_upwards [_root_.ae_le_essSup (μ := (weightedMeasure d).restrict (unitCube d j))
        (f := fun x => ‖(weight d x) ^ β * sobolevVal u x‖ₑ)] with x hx
      calc ‖(weight d x) ^ β * sobolevVal u x‖ₑ
          ≤ ENNReal.ofReal (C₀ * (weight d (cubeCorner d j)) ^ γ) *
              ⨆ i : JetIdx d k, eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q
                ((weightedMeasure d).restrict (closedBall (cubeCorner d j) (Real.sqrt d + 1))) :=
            hx.trans h1
        _ ≤ ENNReal.ofReal (C₀ * (Real.sqrt (1 + R / 2)) ^ γ) * ENNReal.ofReal ‖u‖ :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hw_le hC₀_pos.le)) hsup_le
    -- Glue countable a.e. bounds over all unit cubes meeting {R ≤ ‖x‖}
    let bad : Set (Space d) := {x | R ≤ ‖x‖ ∧
      ENNReal.ofReal (C₀ * (Real.sqrt (1 + R / 2)) ^ γ) * ENNReal.ofReal ‖u‖ <
        ‖(weight d x) ^ β * sobolevVal u x‖ₑ}
    have hbad_sub : bad ⊆ ⋃ j : Fin d → ℤ, bad ∩ unitCube d j := fun x hx =>
      mem_iUnion.mpr ⟨fun i => ⌊x i⌋, hx, mem_unitCube_floor d x⟩
    have hbad_zero : weightedMeasure d bad = 0 := by
      refine measure_mono_null hbad_sub (measure_iUnion_null fun j => ?_)
      by_cases hj : (unitCube d j ∩ {x : Space d | R ≤ ‖x‖}).Nonempty
      · have h0 := hbad j hj
        rw [ae_iff, Measure.restrict_apply'] at h0
        · refine measure_mono_null (fun x hx => ?_) h0
          exact ⟨not_le.mpr hx.1.2, hx.2⟩
        · exact measurableSet_unitCube d j
      · have hemp : bad ∩ unitCube d j = ∅ := by
          ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          intro hx hxQ; exact hj ⟨x, hxQ, hx.1⟩
        rw [hemp, measure_empty]
    have hmeas_tail : MeasurableSet {x : Space d | R ≤ ‖x‖} :=
      isClosed_le continuous_const continuous_norm |>.measurableSet
    change ∀ᵐ x ∂((weightedMeasure d).restrict {x : Space d | R ≤ ‖x‖}),
      ‖(weight d x) ^ β * sobolevVal u x‖ₑ ≤
        ENNReal.ofReal (C₀ * (Real.sqrt (1 + R / 2)) ^ (β + (⊤ : ℝ≥0∞)⁻¹.toReal - q⁻¹.toReal)) *
          ENNReal.ofReal ‖u‖
    rw [ae_restrict_iff' hmeas_tail]
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hbad_zero
    have ⟨h1, h2⟩ := Classical.not_imp.mp hx
    exact ⟨h1, not_le.mp h2⟩
  · -- Finite r (hence 1 ≤ q ≤ r < ⊤)
    have hr1 : (1 : ℝ≥0∞) ≤ r := Fact.out
    have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
    have hq_top : q ≠ ⊤ := (lt_of_le_of_lt hqr (lt_top_iff_ne_top.mpr hr_top)).ne
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hqr_real : q.toReal ≤ r.toReal := ENNReal.toReal_mono hr_top hqr
    have hθ_ge1 : 1 ≤ r.toReal / q.toReal := (one_le_div hq_pos).mpr hqr_real
    obtain ⟨N, hN⟩ := cubeBall_overlap d
    let cardJ : ℕ := Fintype.card (JetIdx d k)
    let C : ℝ := C₀ * (((cardJ : ℝ) * (N : ℝ) + 1) ^ (1 / q.toReal))
    refine ⟨C, by positivity, fun R hR u => ?_⟩
    have hR2_pos : 0 < Real.sqrt (1 + R / 2) := Real.sqrt_pos.mpr (by
      have : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _; linarith)
    let J_far : Set (Fin d → ℤ) := {j | (unitCube d j ∩ {x : Space d | R ≤ ‖x‖}).Nonempty}
    let A : (Fin d → ℤ) → ℝ≥0∞ := fun j =>
      ∑ i : JetIdx d k, ∫⁻ x in closedBall (cubeCorner d j) (Real.sqrt d + 1),
        ‖sobolevDeriv u i.1 i.2 x‖ₑ ^ q.toReal ∂(weightedMeasure d)
    have hsup_le_A : ∀ j : Fin d → ℤ,
        (⨆ i : JetIdx d k, eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q
            ((weightedMeasure d).restrict (closedBall (cubeCorner d j) (Real.sqrt d + 1)))) ≤
          (A j) ^ (1 / q.toReal) := fun j => by
      refine iSup_le fun i => ?_
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq_top]
      exact ENNReal.rpow_le_rpow
        (Finset.single_le_sum (f := fun m : JetIdx d k =>
          ∫⁻ x in closedBall (cubeCorner d j) (Real.sqrt d + 1),
            ‖sobolevDeriv u m.1 m.2 x‖ₑ ^ q.toReal ∂(weightedMeasure d))
          (fun _ _ => bot_le) (Finset.mem_univ i))
        (by positivity)
    have hcube_pow : ∀ j ∈ J_far,
        ∫⁻ x in unitCube d j, ‖(weight d x) ^ β * sobolevVal u x‖ₑ ^ r.toReal ∂(weightedMeasure d) ≤
          (ENNReal.ofReal (C₀ * (Real.sqrt (1 + R / 2)) ^ γ)) ^ r.toReal *
            (A j) ^ (r.toReal / q.toReal) := by
      intro j hj
      have h1 := hC₀ j u
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr_top] at h1
      have hw_le : (weight d (cubeCorner d j)) ^ γ ≤ (Real.sqrt (1 + R / 2)) ^ γ :=
        Real.rpow_le_rpow_of_nonpos hR2_pos (hcorner_ge R hR j hj) hγ.le
      have h2 : (∫⁻ x in unitCube d j, ‖(weight d x) ^ β * sobolevVal u x‖ₑ ^ r.toReal
            ∂(weightedMeasure d)) ^ (1 / r.toReal) ≤
          ENNReal.ofReal (C₀ * (Real.sqrt (1 + R / 2)) ^ γ) * (A j) ^ (1 / q.toReal) :=
        h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hw_le hC₀_pos.le))
          (hsup_le_A j))
      have h3 := ENNReal.rpow_le_rpow h2 hr_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul, one_div_mul_eq_div] at h3
      exact h3
    have htail_le_sum : ∫⁻ x in {x : Space d | R ≤ ‖x‖},
          ‖(weight d x) ^ β * sobolevVal u x‖ₑ ^ r.toReal ∂(weightedMeasure d) ≤
        ∑' j : J_far, ∫⁻ x in unitCube d j.1,
          ‖(weight d x) ^ β * sobolevVal u x‖ₑ ^ r.toReal ∂(weightedMeasure d) := by
      have hsub : {x : Space d | R ≤ ‖x‖} ⊆ ⋃ j : J_far, unitCube d j.1 := by
        intro x hx
        let j₀ : Fin d → ℤ := fun i => ⌊x i⌋
        have hxQ : x ∈ unitCube d j₀ := mem_unitCube_floor d x
        exact mem_iUnion.mpr ⟨⟨j₀, ⟨x, hxQ, hx⟩⟩, hxQ⟩
      calc ∫⁻ x in {x : Space d | R ≤ ‖x‖},
            ‖(weight d x) ^ β * sobolevVal u x‖ₑ ^ r.toReal ∂(weightedMeasure d)
          ≤ ∫⁻ x in ⋃ j : J_far, unitCube d j.1,
              ‖(weight d x) ^ β * sobolevVal u x‖ₑ ^ r.toReal ∂(weightedMeasure d) :=
            lintegral_mono_set hsub
        _ ≤ ∑' j : J_far, ∫⁻ x in unitCube d j.1,
              ‖(weight d x) ^ β * sobolevVal u x‖ₑ ^ r.toReal ∂(weightedMeasure d) :=
            lintegral_iUnion_le _ _
    have hsum_A : ∑' j : Fin d → ℤ, A j ≤
        ENNReal.ofReal ((cardJ : ℝ) * (N : ℝ) + 1) * (ENNReal.ofReal ‖u‖) ^ q.toReal := by
      have hswap : ∑' j : Fin d → ℤ, A j =
          ∑ i : JetIdx d k, ∑' j : Fin d → ℤ,
            ∫⁻ x in closedBall (cubeCorner d j) (Real.sqrt d + 1),
              ‖sobolevDeriv u i.1 i.2 x‖ₑ ^ q.toReal ∂(weightedMeasure d) := by
        dsimp only [A]
        induction (Finset.univ : Finset (JetIdx d k)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            rw [ENNReal.tsum_add, ih]
      rw [hswap]
      have hterm : ∀ i : JetIdx d k,
          ∑' j : Fin d → ℤ, ∫⁻ x in closedBall (cubeCorner d j) (Real.sqrt d + 1),
            ‖sobolevDeriv u i.1 i.2 x‖ₑ ^ q.toReal ∂(weightedMeasure d) ≤
          (N : ℝ≥0∞) * (ENNReal.ofReal ‖u‖) ^ q.toReal := by
        intro i
        have hEq_ind : ∀ j : Fin d → ℤ,
            ∫⁻ x in closedBall (cubeCorner d j) (Real.sqrt d + 1),
              ‖sobolevDeriv u i.1 i.2 x‖ₑ ^ q.toReal ∂(weightedMeasure d) =
            ∫⁻ x, (closedBall (cubeCorner d j) (Real.sqrt d + 1)).indicator (fun _ => (1 : ℝ≥0∞)) x *
              ‖sobolevDeriv u i.1 i.2 x‖ₑ ^ q.toReal ∂(weightedMeasure d) := fun j => by
          rw [← lintegral_indicator measurableSet_closedBall]
          congr 1; funext x
          by_cases hx : x ∈ closedBall (cubeCorner d j) (Real.sqrt d + 1)
          · simp [indicator_of_mem hx]
          · simp [indicator_of_notMem hx]
        simp_rw [hEq_ind]
        have hmeas_term : ∀ j : Fin d → ℤ,
            AEMeasurable (fun x =>
              (closedBall (cubeCorner d j) (Real.sqrt d + 1)).indicator (fun _ => (1 : ℝ≥0∞)) x *
                ‖sobolevDeriv u i.1 i.2 x‖ₑ ^ q.toReal) (weightedMeasure d) := fun j =>
          AEMeasurable.mul (measurable_const.indicator measurableSet_closedBall).aemeasurable
            ((Lp.aestronglyMeasurable (sobolevDeriv u i.1 i.2)).enorm.pow_const _)
        rw [← lintegral_tsum hmeas_term]
        calc ∫⁻ x, (∑' j : Fin d → ℤ,
              (closedBall (cubeCorner d j) (Real.sqrt d + 1)).indicator (fun _ => (1 : ℝ≥0∞)) x *
                ‖sobolevDeriv u i.1 i.2 x‖ₑ ^ q.toReal) ∂(weightedMeasure d)
            = ∫⁻ x, (∑' j : Fin d → ℤ,
                (closedBall (cubeCorner d j) (Real.sqrt d + 1)).indicator (fun _ => (1 : ℝ≥0∞)) x) *
                ‖sobolevDeriv u i.1 i.2 x‖ₑ ^ q.toReal ∂(weightedMeasure d) := by
              congr 1; funext x; exact ENNReal.tsum_mul_right
          _ ≤ ∫⁻ x, (N : ℝ≥0∞) * ‖sobolevDeriv u i.1 i.2 x‖ₑ ^ q.toReal ∂(weightedMeasure d) :=
              lintegral_mono fun x => mul_le_mul_of_nonneg_right (hN x) bot_le
          _ = (N : ℝ≥0∞) * ∫⁻ x, ‖sobolevDeriv u i.1 i.2 x‖ₑ ^ q.toReal ∂(weightedMeasure d) :=
              lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N)
          _ ≤ (N : ℝ≥0∞) * (ENNReal.ofReal ‖u‖) ^ q.toReal := by
              refine mul_le_mul_of_nonneg_left ?_ bot_le
              have h1 : eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q (weightedMeasure d) ≤
                  ENNReal.ofReal ‖u‖ := by
                calc eLpNorm (fun x => sobolevDeriv u i.1 i.2 x) q (weightedMeasure d)
                    = ENNReal.ofReal ‖sobolevDeriv u i.1 i.2‖ := by
                      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
                  _ ≤ ENNReal.ofReal ‖u‖ :=
                      ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le u.1 i)
              rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq_top] at h1
              have h2 := ENNReal.rpow_le_rpow h1 hq_pos.le
              rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at h2
      calc ∑ i : JetIdx d k, ∑' j : Fin d → ℤ,
            ∫⁻ x in closedBall (cubeCorner d j) (Real.sqrt d + 1),
              ‖sobolevDeriv u i.1 i.2 x‖ₑ ^ q.toReal ∂(weightedMeasure d)
          ≤ ∑ _i : JetIdx d k, (N : ℝ≥0∞) * (ENNReal.ofReal ‖u‖) ^ q.toReal :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = (cardJ : ℝ≥0∞) * ((N : ℝ≥0∞) * (ENNReal.ofReal ‖u‖) ^ q.toReal) := by
            simp [cardJ]
        _ ≤ ENNReal.ofReal ((cardJ : ℝ) * (N : ℝ) + 1) * (ENNReal.ofReal ‖u‖) ^ q.toReal := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ bot_le
            rw [← ENNReal.ofReal_natCast cardJ, ← ENNReal.ofReal_natCast N,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr_top]
    have hmain : ∫⁻ x in {x : Space d | R ≤ ‖x‖},
          ‖(weight d x) ^ β * sobolevVal u x‖ₑ ^ r.toReal ∂(weightedMeasure d) ≤
        (ENNReal.ofReal (C * (Real.sqrt (1 + R / 2)) ^ γ) * ENNReal.ofReal ‖u‖) ^ r.toReal := by
      calc ∫⁻ x in {x : Space d | R ≤ ‖x‖},
            ‖(weight d x) ^ β * sobolevVal u x‖ₑ ^ r.toReal ∂(weightedMeasure d)
          ≤ ∑' j : J_far, ∫⁻ x in unitCube d j.1,
              ‖(weight d x) ^ β * sobolevVal u x‖ₑ ^ r.toReal ∂(weightedMeasure d) := htail_le_sum
        _ ≤ ∑' j : J_far, (ENNReal.ofReal (C₀ * (Real.sqrt (1 + R / 2)) ^ γ)) ^ r.toReal *
              (A j.1) ^ (r.toReal / q.toReal) :=
            ENNReal.tsum_le_tsum fun j => hcube_pow j.1 j.2
        _ = (ENNReal.ofReal (C₀ * (Real.sqrt (1 + R / 2)) ^ γ)) ^ r.toReal *
              ∑' j : J_far, (A j.1) ^ (r.toReal / q.toReal) := ENNReal.tsum_mul_left
        _ ≤ (ENNReal.ofReal (C₀ * (Real.sqrt (1 + R / 2)) ^ γ)) ^ r.toReal *
              (∑' j : J_far, A j.1) ^ (r.toReal / q.toReal) :=
            mul_le_mul_of_nonneg_left (tsum_rpow_le_rpow_tsum (fun j : J_far => A j.1) hθ_ge1) bot_le
        _ ≤ (ENNReal.ofReal (C₀ * (Real.sqrt (1 + R / 2)) ^ γ)) ^ r.toReal *
              (∑' j : Fin d → ℤ, A j) ^ (r.toReal / q.toReal) := by
            refine mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow ?_ (by positivity)) bot_le
            exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective A
        _ ≤ (ENNReal.ofReal (C₀ * (Real.sqrt (1 + R / 2)) ^ γ)) ^ r.toReal *
              (ENNReal.ofReal ((cardJ : ℝ) * (N : ℝ) + 1) * (ENNReal.ofReal ‖u‖) ^ q.toReal) ^
                (r.toReal / q.toReal) :=
            mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hsum_A (by positivity)) bot_le
        _ = (ENNReal.ofReal (C * (Real.sqrt (1 + R / 2)) ^ γ) * ENNReal.ofReal ‖u‖) ^ r.toReal := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ← ENNReal.rpow_mul, mul_div_cancel₀ _ hq_pos.ne',
              ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← mul_assoc]
            congr 1
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hr_pos.le,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hr_pos.le,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have h1 : (((cardJ : ℝ) * (N : ℝ) + 1) ^ (1 / q.toReal)) ^ r.toReal =
                ((cardJ : ℝ) * (N : ℝ) + 1) ^ (r.toReal / q.toReal) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div]
            dsimp only [C]
            rw [mul_right_comm C₀, ← h1, ← Real.mul_rpow (by positivity) (by positivity)]
    have hpow := ENNReal.rpow_le_rpow hmain (by positivity : 0 ≤ 1 / r.toReal)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one] at hpow

/-! ### Dyadic shell integrability and single-Holder tail decay for Dist (r < q) -/

lemma lintegral_one_add_norm_rpow_lt_top {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : (d : ℝ) < α) :
    ∫⁻ x : Space d, ENNReal.ofReal ((1 + ‖x‖) ^ (-α)) ∂volume < ⊤ := by
  have : Nontrivial (Space d) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩⟩
    intro h; have h0 := congrArg (fun v : Space d => v ⟨0, hd⟩) h; simp at h0
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hα_pos : 0 < α := lt_trans hd_pos hα
  set ωd : ℝ≥0∞ := volume (ball (0 : Space d) 1)
  have hωd_lt : ωd < ⊤ := measure_ball_lt_top
  let S : ℕ → Set (Space d) := fun n => {x | (2 : ℝ) ^ n ≤ ‖x‖ ∧ ‖x‖ < (2 : ℝ) ^ (n + 1)}
  have hcov : (univ : Set (Space d)) ⊆ ball (0 : Space d) 1 ∪ ⋃ n : ℕ, S n := by
    intro x _
    by_cases hx : ‖x‖ < 1
    · exact Or.inl (mem_ball_zero_iff.mpr hx)
    · push Not at hx
      right
      let n : ℕ := Nat.floor (Real.logb 2 ‖x‖)
      have hlog_nn : 0 ≤ Real.logb 2 ‖x‖ := Real.logb_nonneg (by norm_num) hx
      refine mem_iUnion.mpr ⟨n, ?_, ?_⟩
      · have h1 : (n : ℝ) ≤ Real.logb 2 ‖x‖ := Nat.floor_le hlog_nn
        have h2 := Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2) |>.mpr h1
        rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at h2
        exact h2
      · have h1 : Real.logb 2 ‖x‖ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 := Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2) |>.mpr h1
        rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
          ← Nat.cast_add_one, Real.rpow_natCast] at h2
        exact h2
  have hball_le : ∫⁻ x in ball (0 : Space d) 1, ENNReal.ofReal ((1 + ‖x‖) ^ (-α)) ∂volume ≤ ωd := by
    calc ∫⁻ x in ball (0 : Space d) 1, ENNReal.ofReal ((1 + ‖x‖) ^ (-α)) ∂volume
        ≤ ∫⁻ _ in ball (0 : Space d) 1, (1 : ℝ≥0∞) ∂volume :=
          setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall fun x _ => by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos
              (by linarith [norm_nonneg x]) (by linarith)))
      _ = ωd := by simp [ωd]
  let ρ : ℝ := (2 : ℝ) ^ ((d : ℝ) - α)
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hshell_le : ∀ n : ℕ,
      ∫⁻ x in S n, ENNReal.ofReal ((1 + ‖x‖) ^ (-α)) ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ d * ωd.toReal) * (ENNReal.ofReal ρ) ^ n := by
    intro n
    have hsub : S n ⊆ ball (0 : Space d) ((2 : ℝ) ^ (n + 1)) := fun x hx =>
      mem_ball_zero_iff.mpr hx.2
    have hvol : volume (S n) ≤ ENNReal.ofReal (((2 : ℝ) ^ (n + 1)) ^ d * ωd.toReal) := by
      calc volume (S n) ≤ volume (ball (0 : Space d) ((2 : ℝ) ^ (n + 1))) := measure_mono hsub
        _ = ENNReal.ofReal (((2 : ℝ) ^ (n + 1)) ^ d * ωd.toReal) := by
            rw [Measure.addHaar_ball volume (0 : Space d) (by positivity),
              finrank_euclideanSpace_fin, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_toReal hωd_lt.ne]
    calc ∫⁻ x in S n, ENNReal.ofReal ((1 + ‖x‖) ^ (-α)) ∂volume
        ≤ ∫⁻ _ in S n, ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-α)) ∂volume := by
          refine lintegral_mono_ae ?_
          have hS_meas : MeasurableSet (S n) :=
            (isClosed_le continuous_const continuous_norm).measurableSet.inter
              (isOpen_lt continuous_norm continuous_const).measurableSet
          filter_upwards [ae_restrict_mem hS_meas] with x hx
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity)
            (by linarith [hx.1]) (by linarith))
      _ = ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-α)) * volume (S n) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-α)) *
            ENNReal.ofReal (((2 : ℝ) ^ (n + 1)) ^ d * ωd.toReal) :=
          mul_le_mul_of_nonneg_left hvol bot_le
      _ = ENNReal.ofReal ((2 : ℝ) ^ d * ωd.toReal) * (ENNReal.ofReal ρ) ^ n := by
          rw [← ENNReal.ofReal_pow hρ_nn, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h1 : ((2 : ℝ) ^ n) ^ (-α) * ((2 : ℝ) ^ (n + 1)) ^ d =
              (2 : ℝ) ^ d * ρ ^ n := by
            dsimp only [ρ]
            rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((2 : ℝ) ^ (n + 1)) d, ← Real.rpow_natCast (2 : ℝ) (n + 1),
              ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) - α)) n, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
          calc ((2 : ℝ) ^ n) ^ (-α) * (((2 : ℝ) ^ (n + 1)) ^ d * ωd.toReal)
              = (((2 : ℝ) ^ n) ^ (-α) * ((2 : ℝ) ^ (n + 1)) ^ d) * ωd.toReal := by ring
            _ = (2 : ℝ) ^ d * ρ ^ n * ωd.toReal := by rw [h1]
            _ = (2 : ℝ) ^ d * ωd.toReal * ρ ^ n := by ring
  have hgeom : ∑' n : ℕ, (ENNReal.ofReal ρ) ^ n < ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr (by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hρ_lt1))
  calc ∫⁻ x : Space d, ENNReal.ofReal ((1 + ‖x‖) ^ (-α)) ∂volume
      = ∫⁻ x in univ, ENNReal.ofReal ((1 + ‖x‖) ^ (-α)) ∂volume := (setLIntegral_univ _).symm
    _ ≤ ∫⁻ x in ball (0 : Space d) 1 ∪ ⋃ n : ℕ, S n,
          ENNReal.ofReal ((1 + ‖x‖) ^ (-α)) ∂volume := lintegral_mono_set hcov
    _ ≤ (∫⁻ x in ball (0 : Space d) 1, ENNReal.ofReal ((1 + ‖x‖) ^ (-α)) ∂volume) +
          ∫⁻ x in ⋃ n : ℕ, S n, ENNReal.ofReal ((1 + ‖x‖) ^ (-α)) ∂volume := lintegral_union_le _ _ _
    _ ≤ ωd + ∑' n : ℕ, ∫⁻ x in S n, ENNReal.ofReal ((1 + ‖x‖) ^ (-α)) ∂volume :=
        add_le_add hball_le (lintegral_iUnion_le _ _)
    _ ≤ ωd + ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ d * ωd.toReal) * (ENNReal.ofReal ρ) ^ n :=
        add_le_add le_rfl (ENNReal.tsum_le_tsum hshell_le)
    _ = ωd + ENNReal.ofReal ((2 : ℝ) ^ d * ωd.toReal) * ∑' n : ℕ, (ENNReal.ofReal ρ) ^ n := by
        rw [ENNReal.tsum_mul_left]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hωd_lt, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgeom⟩

lemma tail_decay_dist_of_lt {d k : ℕ} (hd : 1 ≤ d)
    {q r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)] (hrq : r < q)
    (hgap : r⁻¹.toReal - q⁻¹.toReal < 1 / (2 * (d : ℝ) + 1)) :
    ∃ (δ : ℝ), 0 < δ ∧ ∃ C > 0, ∀ (R : ℝ), 1 ≤ R → ∀ (u : WeightedSobolev d k q),
      eLpNorm (fun x => (weight d x)⁻¹ * sobolevVal u x) r
          ((weightedMeasure d).restrict {x : Space d | R ≤ ‖x‖}) ≤
        ENNReal.ofReal (C * (1 + R) ^ (-δ)) * ENNReal.ofReal ‖u‖ := by
  have hr1 : (1 : ℝ≥0∞) ≤ r := Fact.out
  have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
  have hr_top : r ≠ ⊤ := (lt_of_lt_of_le hrq le_top).ne
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hdiff_pos : 0 < r⁻¹.toReal - q⁻¹.toReal :=
    sub_pos.mpr ((lt_iff_inv_toReal_lt hr1 hq1).mp hrq)
  let s_real : ℝ := (r⁻¹.toReal - q⁻¹.toReal)⁻¹
  have hs_gt : 2 * (d : ℝ) + 1 < s_real := by
    dsimp only [s_real]
    have h2 : r⁻¹.toReal - q⁻¹.toReal < (2 * (d : ℝ) + 1)⁻¹ := by simpa [one_div] using hgap
    exact (lt_inv_comm₀ (by positivity) hdiff_pos).mpr h2
  have hs_pos : 0 < s_real := by linarith
  let α : ℝ := (s_real - 1) / 2
  have hα_gt_d : (d : ℝ) < α := by dsimp only [α]; linarith
  let δ₀ : ℝ := (α - (d : ℝ)) / 2
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; linarith
  let α' : ℝ := α - δ₀
  have hα'_gt_d : (d : ℝ) < α' := by dsimp only [α', δ₀]; linarith
  have hI_lt : ∫⁻ x : Space d, ENNReal.ofReal ((1 + ‖x‖) ^ (-α')) ∂volume < ⊤ :=
    lintegral_one_add_norm_rpow_lt_top hd hα'_gt_d
  let I_val : ℝ := (∫⁻ x : Space d, ENNReal.ofReal ((1 + ‖x‖) ^ (-α')) ∂volume).toReal
  let δ : ℝ := δ₀ / s_real
  have hδ_pos : 0 < δ := div_pos hδ₀_pos hs_pos
  let C : ℝ := I_val ^ (1 / s_real) + 1
  -- Weight tail integral bound in L^{s_real}(nu)
  have hwt_tail : ∀ (R : ℝ), 1 ≤ R →
      (∫⁻ x in {x : Space d | R ≤ ‖x‖},
          ‖(weight d x)⁻¹‖ₑ ^ s_real ∂(weightedMeasure d)) ^ (1 / s_real) ≤
        ENNReal.ofReal (C * (1 + R) ^ (-δ)) := by
    intro R hR
    have hmeas_tail : MeasurableSet {x : Space d | R ≤ ‖x‖} :=
      (isClosed_le continuous_const continuous_norm).measurableSet
    have hrew : ∫⁻ x in {x : Space d | R ≤ ‖x‖},
          ‖(weight d x)⁻¹‖ₑ ^ s_real ∂(weightedMeasure d) =
        ∫⁻ x in {x : Space d | R ≤ ‖x‖}, ENNReal.ofReal ((1 + ‖x‖) ^ (-α)) ∂volume := by
      have hmeas_w : Measurable (fun x : Space d => ‖(weight d x)⁻¹‖ₑ ^ s_real) :=
        ((weight_continuous d).measurable.inv.enorm).pow_const s_real
      rw [weightedMeasure, setLIntegral_withDensity_eq_setLIntegral_mul _
        ((weight_continuous d).measurable.ennreal_ofReal) hmeas_w hmeas_tail]
      refine setLIntegral_congr_fun hmeas_tail fun x _ => ?_
      dsimp only [Pi.mul_apply]
      rw [← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr (weight_pos d x).le),
        ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (weight_pos d x).le) hs_pos.le,
        ← ENNReal.ofReal_mul (weight_pos d x).le]
      congr 1
      have h1x : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
      have hw_eq : weight d x = (1 + ‖x‖) ^ ((1 : ℝ) / 2) := by
        rw [weight, Real.sqrt_eq_rpow]
      rw [hw_eq, Real.inv_rpow (by positivity), ← Real.rpow_mul h1x.le,
        ← Real.rpow_neg h1x.le, ← Real.rpow_add h1x]
      congr 1; dsimp only [α]; ring
    rw [hrew]
    have hsplit : ∫⁻ x in {x : Space d | R ≤ ‖x‖}, ENNReal.ofReal ((1 + ‖x‖) ^ (-α)) ∂volume ≤
        ENNReal.ofReal ((1 + R) ^ (-δ₀)) *
          ∫⁻ x : Space d, ENNReal.ofReal ((1 + ‖x‖) ^ (-α')) ∂volume := by
      calc ∫⁻ x in {x : Space d | R ≤ ‖x‖}, ENNReal.ofReal ((1 + ‖x‖) ^ (-α)) ∂volume
          ≤ ∫⁻ x in {x : Space d | R ≤ ‖x‖},
              ENNReal.ofReal ((1 + R) ^ (-δ₀)) * ENNReal.ofReal ((1 + ‖x‖) ^ (-α')) ∂volume := by
            refine setLIntegral_mono_ae' hmeas_tail (Eventually.of_forall fun x hx => ?_)
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1x : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
            have hEq : (1 + ‖x‖) ^ (-α) = (1 + ‖x‖) ^ (-δ₀) * (1 + ‖x‖) ^ (-α') := by
              rw [← Real.rpow_add h1x]; congr 1; dsimp only [α']; ring
            rw [hEq]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [show R ≤ ‖x‖ from hx])
                (by linarith))
              (Real.rpow_nonneg h1x.le _)
        _ = ENNReal.ofReal ((1 + R) ^ (-δ₀)) *
              ∫⁻ x in {x : Space d | R ≤ ‖x‖}, ENNReal.ofReal ((1 + ‖x‖) ^ (-α')) ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal ((1 + R) ^ (-δ₀)) *
              ∫⁻ x : Space d, ENNReal.ofReal ((1 + ‖x‖) ^ (-α')) ∂volume :=
            mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le
    calc (∫⁻ x in {x : Space d | R ≤ ‖x‖}, ENNReal.ofReal ((1 + ‖x‖) ^ (-α)) ∂volume) ^ (1 / s_real)
        ≤ (ENNReal.ofReal ((1 + R) ^ (-δ₀)) *
            ∫⁻ x : Space d, ENNReal.ofReal ((1 + ‖x‖) ^ (-α')) ∂volume) ^ (1 / s_real) :=
          ENNReal.rpow_le_rpow hsplit (by positivity)
      _ = ENNReal.ofReal (((1 + R) ^ (-δ₀)) ^ (1 / s_real)) * ENNReal.ofReal (I_val ^ (1 / s_real)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.ofReal_toReal hI_lt.ne,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)]
      _ = ENNReal.ofReal (I_val ^ (1 / s_real) * (1 + R) ^ (-δ)) := by
          rw [mul_comm, ← ENNReal.ofReal_mul (by positivity),
            ← Real.rpow_mul (by linarith)]
          congr 2; dsimp only [δ]; ring
      _ ≤ ENNReal.ofReal (C * (1 + R) ^ (-δ)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith)
            (Real.rpow_nonneg (by linarith) _))
  refine ⟨δ, hδ_pos, C, by positivity, fun R hR u => ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr_top]
  by_cases hq_top : q = ⊤
  · subst hq_top
    have hs_eq_r : s_real = r.toReal := by
      dsimp only [s_real]
      rw [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, ENNReal.toReal_inv, inv_inv]
    have hu_ae : ∀ᵐ x ∂(weightedMeasure d), ‖sobolevVal u x‖ₑ ≤ ENNReal.ofReal ‖u‖ := by
      have h1 : eLpNorm (fun x => sobolevVal u x) ⊤ (weightedMeasure d) ≤ ENNReal.ofReal ‖u‖ := by
        calc eLpNorm (fun x => sobolevVal u x) ⊤ (weightedMeasure d)
            = ENNReal.ofReal ‖sobolevVal u‖ := by
              rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
          _ ≤ ENNReal.ofReal ‖u‖ :=
              ENNReal.ofReal_le_ofReal
                (PiLp.norm_apply_le u.1 (⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩ : JetIdx d k))
      rw [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm] at h1
      exact (ENNReal.ae_le_essSup (μ := weightedMeasure d)
        (f := fun x => ‖sobolevVal u x‖ₑ)).mono fun x hx => hx.trans h1
    have hlint : ∫⁻ x in {x : Space d | R ≤ ‖x‖},
          ‖(weight d x)⁻¹ * sobolevVal u x‖ₑ ^ r.toReal ∂(weightedMeasure d) ≤
        (∫⁻ x in {x : Space d | R ≤ ‖x‖}, ‖(weight d x)⁻¹‖ₑ ^ r.toReal ∂(weightedMeasure d)) *
          (ENNReal.ofReal ‖u‖) ^ r.toReal := by
      calc ∫⁻ x in {x : Space d | R ≤ ‖x‖},
            ‖(weight d x)⁻¹ * sobolevVal u x‖ₑ ^ r.toReal ∂(weightedMeasure d)
          ≤ ∫⁻ x in {x : Space d | R ≤ ‖x‖},
              ‖(weight d x)⁻¹‖ₑ ^ r.toReal * (ENNReal.ofReal ‖u‖) ^ r.toReal ∂(weightedMeasure d) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_of_ae hu_ae] with x hx
            rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
            exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hx hr_pos.le) bot_le
        _ = (∫⁻ x in {x : Space d | R ≤ ‖x‖}, ‖(weight d x)⁻¹‖ₑ ^ r.toReal ∂(weightedMeasure d)) *
              (ENNReal.ofReal ‖u‖) ^ r.toReal :=
            lintegral_mul_const _ (((weight_continuous d).inv₀ fun x => (weight_pos d x).ne').measurable.enorm.pow_const _)
    calc (∫⁻ x in {x : Space d | R ≤ ‖x‖},
            ‖(weight d x)⁻¹ * sobolevVal u x‖ₑ ^ r.toReal ∂(weightedMeasure d)) ^ (1 / r.toReal)
        ≤ ((∫⁻ x in {x : Space d | R ≤ ‖x‖}, ‖(weight d x)⁻¹‖ₑ ^ r.toReal ∂(weightedMeasure d)) *
            (ENNReal.ofReal ‖u‖) ^ r.toReal) ^ (1 / r.toReal) :=
          ENNReal.rpow_le_rpow hlint (by positivity)
      _ = (∫⁻ x in {x : Space d | R ≤ ‖x‖}, ‖(weight d x)⁻¹‖ₑ ^ s_real ∂(weightedMeasure d)) ^ (1 / s_real) *
            ENNReal.ofReal ‖u‖ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one, hs_eq_r]
      _ ≤ ENNReal.ofReal (C * (1 + R) ^ (-δ)) * ENNReal.ofReal ‖u‖ :=
          mul_le_mul_of_nonneg_right (hwt_tail R hR) bot_le
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hrq_real : r.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hrq
    let p₁ : ℝ := s_real / r.toReal
    let p₂ : ℝ := q.toReal / r.toReal
    have hp₂_gt1 : 1 < p₂ := (one_lt_div hr_pos).mpr hrq_real
    have hconj : Real.HolderConjugate p₁ p₂ := by
      have hsymm : Real.HolderConjugate p₂ p₁ := by
        refine Real.holderConjugate_iff.mpr ⟨hp₂_gt1, ?_⟩
        dsimp only [p₁, p₂, s_real]
        rw [ENNReal.toReal_inv, ENNReal.toReal_inv]
        field_simp [hr_pos.ne', hq_pos.ne']
        ring
      exact hsymm.symm
    have hhold : ∫⁻ x in {x : Space d | R ≤ ‖x‖},
          ‖(weight d x)⁻¹ * sobolevVal u x‖ₑ ^ r.toReal ∂(weightedMeasure d) ≤
        (∫⁻ x in {x : Space d | R ≤ ‖x‖}, (‖(weight d x)⁻¹‖ₑ ^ r.toReal) ^ p₁ ∂(weightedMeasure d)) ^ (1 / p₁) *
        (∫⁻ x in {x : Space d | R ≤ ‖x‖}, (‖sobolevVal u x‖ₑ ^ r.toReal) ^ p₂ ∂(weightedMeasure d)) ^ (1 / p₂) := by
      have hEq : (fun x => ‖(weight d x)⁻¹ * sobolevVal u x‖ₑ ^ r.toReal) =
          fun x => ‖(weight d x)⁻¹‖ₑ ^ r.toReal * ‖sobolevVal u x‖ₑ ^ r.toReal := by
        funext x; rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
      rw [hEq]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq _ hconj
        (((weight_continuous d).inv₀ fun x => (weight_pos d x).ne').measurable.enorm.pow_const _).aemeasurable
        ((Lp.aestronglyMeasurable (sobolevVal u)).restrict.enorm.pow_const _)
    have ht1 : (fun x => (‖(weight d x)⁻¹‖ₑ ^ r.toReal) ^ p₁) = fun x => ‖(weight d x)⁻¹‖ₑ ^ s_real := by
      funext x; rw [← ENNReal.rpow_mul]; congr 1; dsimp only [p₁]; field_simp [hr_pos.ne']
    have ht2 : (fun x => (‖sobolevVal u x‖ₑ ^ r.toReal) ^ p₂) = fun x => ‖sobolevVal u x‖ₑ ^ q.toReal := by
      funext x; rw [← ENNReal.rpow_mul]; congr 1; dsimp only [p₂]; field_simp [hr_pos.ne']
    rw [ht1, ht2] at hhold
    have hu_q : (∫⁻ x in {x : Space d | R ≤ ‖x‖}, ‖sobolevVal u x‖ₑ ^ q.toReal ∂(weightedMeasure d)) ^
        (1 / q.toReal) ≤ ENNReal.ofReal ‖u‖ := by
      calc (∫⁻ x in {x : Space d | R ≤ ‖x‖}, ‖sobolevVal u x‖ₑ ^ q.toReal ∂(weightedMeasure d)) ^ (1 / q.toReal)
          ≤ (∫⁻ x, ‖sobolevVal u x‖ₑ ^ q.toReal ∂(weightedMeasure d)) ^ (1 / q.toReal) :=
            ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
        _ = eLpNorm (fun x => sobolevVal u x) q (weightedMeasure d) :=
            (eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq_top).symm
        _ = ENNReal.ofReal ‖sobolevVal u‖ := by
            rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
        _ ≤ ENNReal.ofReal ‖u‖ :=
            ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le u.1 ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩)
    calc (∫⁻ x in {x : Space d | R ≤ ‖x‖},
            ‖(weight d x)⁻¹ * sobolevVal u x‖ₑ ^ r.toReal ∂(weightedMeasure d)) ^ (1 / r.toReal)
        ≤ ((∫⁻ x in {x : Space d | R ≤ ‖x‖}, ‖(weight d x)⁻¹‖ₑ ^ s_real ∂(weightedMeasure d)) ^ (1 / p₁) *
           (∫⁻ x in {x : Space d | R ≤ ‖x‖}, ‖sobolevVal u x‖ₑ ^ q.toReal ∂(weightedMeasure d)) ^ (1 / p₂)) ^
            (1 / r.toReal) := ENNReal.rpow_le_rpow hhold (by positivity)
      _ = (∫⁻ x in {x : Space d | R ≤ ‖x‖}, ‖(weight d x)⁻¹‖ₑ ^ s_real ∂(weightedMeasure d)) ^ (1 / s_real) *
          (∫⁻ x in {x : Space d | R ≤ ‖x‖}, ‖sobolevVal u x‖ₑ ^ q.toReal ∂(weightedMeasure d)) ^ (1 / q.toReal) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          congr 2
          · dsimp only [p₁]; field_simp [hr_pos.ne', hs_pos.ne']
          · dsimp only [p₂]; field_simp [hr_pos.ne', hq_pos.ne']
      _ ≤ ENNReal.ofReal (C * (1 + R) ^ (-δ)) * ENNReal.ofReal ‖u‖ :=
          mul_le_mul' (hwt_tail R hR) hu_q

/-! ### Global compactness assembly for Weighted and Dist pairings -/

/-- Generic assembly: if local cutoffs u ↦ ω^β * χ_R * u are compact and tail norms on {R ≤ ‖x‖}
decay uniformly to 0, then u ↦ ω^β * u defines a compact CLM into L^r(nu). -/
lemma exists_compact_iota_of_tail_decay {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {q r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (hkr : (d : ℝ) * max (q⁻¹.toReal - r⁻¹.toReal) 0 < (k : ℝ))
    (β : ℝ) (_hβ_le : β ≤ 0)
    (R₀ : ℝ) (hR₀ : 1 ≤ R₀)
    (rate : ℝ → ℝ) (hrate_nn : ∀ R ≥ R₀, 0 ≤ rate R)
    (hrate_lim : Tendsto (fun n : ℕ => rate ((n : ℝ) + R₀)) atTop (𝓝 0))
    (htail : ∀ R ≥ R₀, ∀ u : WeightedSobolev d k q,
      eLpNorm (fun x => (weight d x) ^ β * sobolevVal u x) r
          ((weightedMeasure d).restrict {x : Space d | R ≤ ‖x‖}) ≤
        ENNReal.ofReal (rate R) * ENNReal.ofReal ‖u‖)
    (hβ_op : ∃ M : Lp ℝ r (weightedMeasure d) →L[ℝ] Lp ℝ r (weightedMeasure d),
      ∀ f : Lp ℝ r (weightedMeasure d), (M f : Space d → ℝ) =ᵐ[weightedMeasure d]
        fun x => (weight d x) ^ β * f x) :
    ∃ ι : WeightedSobolev d k q →L[ℝ] Lp ℝ r (weightedMeasure d),
      IsCompactOperator ι ∧
      ∀ u : WeightedSobolev d k q, (ι u : Space d → ℝ) =ᵐ[weightedMeasure d]
        fun x => (weight d x) ^ β * sobolevVal u x := by
  obtain ⟨M_op, hM_op⟩ := hβ_op
  let bump : ℕ → ContDiffBump (0 : Space d) := fun n =>
    ⟨(n : ℝ) + R₀, (n : ℝ) + R₀ + 1, by positivity, by linarith⟩
  let χ : ℕ → Space d → ℝ := fun n => bump n
  have hχ_cd : ∀ n, ContDiff ℝ ∞ (χ n) := fun n => (bump n).contDiff
  have hχ_cs : ∀ n, HasCompactSupport (χ n) := fun n => (bump n).hasCompactSupport
  let K_op : ℕ → WeightedSobolev d k q →L[ℝ] Lp ℝ r (weightedMeasure d) := fun n =>
    M_op.comp (cutoffCLM hd hk q r hkr (hχ_cd n) (hχ_cs n))
  have hK_comp : ∀ n, IsCompactOperator (K_op n) := fun n =>
    (isCompactOperator_cutoffCLM hd hk (q := q) (r := r) hkr (hχ_cd n) (hχ_cs n)).clm_comp M_op
  have hK_ae : ∀ n u, (K_op n u : Space d → ℝ) =ᵐ[weightedMeasure d]
      fun x => (weight d x) ^ β * (χ n x * sobolevVal u x) := fun n u => by
    filter_upwards [hM_op (cutoffCLM hd hk q r hkr (hχ_cd n) (hχ_cs n) u),
      cutoffCLM_ae hd hk (q := q) (r := r) hkr (hχ_cd n) (hχ_cs n) u] with x h1 h2
    change (M_op (cutoffCLM hd hk q r hkr (hχ_cd n) (hχ_cs n) u) : Space d → ℝ) x = _
    rw [h1, h2]
  have hdiff_tail : ∀ (n : ℕ) (u : WeightedSobolev d k q),
      eLpNorm (fun x => (weight d x) ^ β * sobolevVal u x -
          (weight d x) ^ β * (χ n x * sobolevVal u x)) r (weightedMeasure d) ≤
        ENNReal.ofReal (rate ((n : ℝ) + R₀)) * ENNReal.ofReal ‖u‖ := by
    intro n u
    let T_set : Set (Space d) := {x | (n : ℝ) + R₀ ≤ ‖x‖}
    have hsupp : Function.support (fun x => (weight d x) ^ β * sobolevVal u x -
        (weight d x) ^ β * (χ n x * sobolevVal u x)) ⊆ T_set := by
      intro x hx
      by_contra hnot
      have hx_in : x ∈ closedBall (0 : Space d) ((n : ℝ) + R₀) := by
        rw [mem_closedBall_zero_iff]; exact le_of_not_ge hnot
      have h1 : χ n x = 1 := (bump n).one_of_mem_closedBall hx_in
      apply hx; simp [h1]
    rw [← eLpNorm_restrict_eq_of_support_subset hsupp]
    have hmono : eLpNorm (fun x => (weight d x) ^ β * sobolevVal u x -
          (weight d x) ^ β * (χ n x * sobolevVal u x)) r ((weightedMeasure d).restrict T_set) ≤
        eLpNorm (fun x => (weight d x) ^ β * sobolevVal u x) r ((weightedMeasure d).restrict T_set) := by
      refine eLpNorm_mono_enorm fun x => ?_
      have hfac : (weight d x) ^ β * sobolevVal u x - (weight d x) ^ β * (χ n x * sobolevVal u x) =
          (1 - χ n x) * ((weight d x) ^ β * sobolevVal u x) := by ring
      rw [hfac, enorm_mul]
      have h01 : 0 ≤ χ n x ∧ χ n x ≤ 1 := ⟨(bump n).nonneg, (bump n).le_one⟩
      calc ‖1 - χ n x‖ₑ * ‖(weight d x) ^ β * sobolevVal u x‖ₑ
          ≤ 1 * ‖(weight d x) ^ β * sobolevVal u x‖ₑ := by
            refine mul_le_mul_of_nonneg_right ?_ bot_le
            rw [← ofReal_norm, Real.norm_of_nonneg (by linarith), ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by linarith)
        _ = ‖(weight d x) ^ β * sobolevVal u x‖ₑ := one_mul _
    exact hmono.trans (htail ((n : ℝ) + R₀) (by linarith) u)
  -- Show u ↦ ω^β * sobolevVal u lies in Lp ℝ r ν with linear bound
  have hmem : ∀ u : WeightedSobolev d k q,
      MemLp (fun x => (weight d x) ^ β * sobolevVal u x) r (weightedMeasure d) ∧
      eLpNorm (fun x => (weight d x) ^ β * sobolevVal u x) r (weightedMeasure d) ≤
        ENNReal.ofReal (‖K_op 0‖ + rate R₀) * ENNReal.ofReal ‖u‖ := by
    intro u
    have hmeas : AEStronglyMeasurable (fun x => (weight d x) ^ β * sobolevVal u x) (weightedMeasure d) :=
      ((weight_continuous d).rpow_const fun x => Or.inl (weight_pos d x).ne').aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)
    have hmeas_k0 : AEStronglyMeasurable
        (fun x => (weight d x) ^ β * (χ 0 x * sobolevVal u x)) (weightedMeasure d) :=
      (Lp.aestronglyMeasurable (K_op 0 u)).congr (hK_ae 0 u)
    have hsplit : (fun x => (weight d x) ^ β * sobolevVal u x) =
        fun x => (weight d x) ^ β * (χ 0 x * sobolevVal u x) +
          ((weight d x) ^ β * sobolevVal u x - (weight d x) ^ β * (χ 0 x * sobolevVal u x)) := by
      funext x; ring
    have hk0_le : eLpNorm (fun x => (weight d x) ^ β * (χ 0 x * sobolevVal u x)) r (weightedMeasure d) ≤
        ENNReal.ofReal ‖K_op 0‖ * ENNReal.ofReal ‖u‖ := by
      rw [← eLpNorm_congr_ae (hK_ae 0 u), ← ENNReal.ofReal_mul (norm_nonneg _)]
      have h1 : eLpNorm (K_op 0 u) r (weightedMeasure d) = ENNReal.ofReal ‖K_op 0 u‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      rw [h1]
      exact ENNReal.ofReal_le_ofReal ((K_op 0).le_opNorm u)
    have ht0_le : eLpNorm (fun x => (weight d x) ^ β * sobolevVal u x -
          (weight d x) ^ β * (χ 0 x * sobolevVal u x)) r (weightedMeasure d) ≤
        ENNReal.ofReal (rate R₀) * ENNReal.ofReal ‖u‖ := by
      simpa using hdiff_tail 0 u
    have hbd : eLpNorm (fun x => (weight d x) ^ β * sobolevVal u x) r (weightedMeasure d) ≤
        ENNReal.ofReal (‖K_op 0‖ + rate R₀) * ENNReal.ofReal ‖u‖ := by
      rw [hsplit]
      calc eLpNorm (fun x => (weight d x) ^ β * (χ 0 x * sobolevVal u x) +
              ((weight d x) ^ β * sobolevVal u x - (weight d x) ^ β * (χ 0 x * sobolevVal u x)))
            r (weightedMeasure d)
          ≤ eLpNorm (fun x => (weight d x) ^ β * (χ 0 x * sobolevVal u x)) r (weightedMeasure d) +
            eLpNorm (fun x => (weight d x) ^ β * sobolevVal u x -
              (weight d x) ^ β * (χ 0 x * sobolevVal u x)) r (weightedMeasure d) :=
            eLpNorm_add_le hmeas_k0 (hmeas.sub hmeas_k0) Fact.out
        _ ≤ ENNReal.ofReal ‖K_op 0‖ * ENNReal.ofReal ‖u‖ +
              ENNReal.ofReal (rate R₀) * ENNReal.ofReal ‖u‖ := add_le_add hk0_le ht0_le
        _ = ENNReal.ofReal (‖K_op 0‖ + rate R₀) * ENNReal.ofReal ‖u‖ := by
            rw [← add_mul, ← ENNReal.ofReal_add (norm_nonneg _) (hrate_nn R₀ le_rfl)]
    exact ⟨⟨hmeas, hbd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩, hbd⟩
  let ι : WeightedSobolev d k q →L[ℝ] Lp ℝ r (weightedMeasure d) :=
    LinearMap.mkContinuous
      { toFun := fun u => (hmem u).1.toLp (fun x => (weight d x) ^ β * sobolevVal u x)
        map_add' := fun u v => by
          apply Lp.ext
          filter_upwards [(hmem (u + v)).1.coeFn_toLp,
            Lp.coeFn_add ((hmem u).1.toLp _) ((hmem v).1.toLp _),
            (hmem u).1.coeFn_toLp, (hmem v).1.coeFn_toLp,
            Lp.coeFn_add (sobolevVal u) (sobolevVal v)] with x h1 h2 h3 h4 h5
          rw [h1, h2, Pi.add_apply, h3, h4]
          have hadd : sobolevVal (u + v) x = sobolevVal u x + sobolevVal v x := h5
          rw [hadd]; ring
        map_smul' := fun c u => by
          apply Lp.ext
          filter_upwards [(hmem (c • u)).1.coeFn_toLp,
            Lp.coeFn_smul c ((hmem u).1.toLp _), (hmem u).1.coeFn_toLp,
            Lp.coeFn_smul c (sobolevVal u)] with x h1 h2 h3 h4
          simp only [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3]
          have hsm : sobolevVal (c • u) x = c * sobolevVal u x := h4
          rw [hsm]; ring }
      (‖K_op 0‖ + rate R₀) fun u => by
        change ‖(hmem u).1.toLp (fun x => (weight d x) ^ β * sobolevVal u x)‖ ≤ (‖K_op 0‖ + rate R₀) * ‖u‖
        rw [Lp.norm_def, eLpNorm_congr_ae (hmem u).1.coeFn_toLp]
        have hnn : 0 ≤ ‖K_op 0‖ + rate R₀ := add_nonneg (norm_nonneg _) (hrate_nn R₀ le_rfl)
        have hbd := (hmem u).2
        rw [← ENNReal.ofReal_mul hnn] at hbd
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd
        rwa [ENNReal.toReal_ofReal (mul_nonneg hnn (norm_nonneg u))] at hto
  have hι_ae : ∀ u, (ι u : Space d → ℝ) =ᵐ[weightedMeasure d]
      fun x => (weight d x) ^ β * sobolevVal u x := fun u => (hmem u).1.coeFn_toLp
  have hnorm_diff : ∀ n, ‖K_op n - ι‖ ≤ rate ((n : ℝ) + R₀) := fun n => by
    refine ContinuousLinearMap.opNorm_le_bound _ (hrate_nn _ (by linarith)) fun u => ?_
    have hae : ((K_op n - ι) u : Space d → ℝ) =ᵐ[weightedMeasure d]
        fun x => -((weight d x) ^ β * sobolevVal u x - (weight d x) ^ β * (χ n x * sobolevVal u x)) := by
      filter_upwards [Lp.coeFn_sub (K_op n u) (ι u), hK_ae n u, hι_ae u] with x h1 h2 h3
      change (K_op n u - ι u : Lp ℝ r (weightedMeasure d)) x = _
      rw [h1, Pi.sub_apply, h2, h3]; ring
    rw [Lp.norm_def, eLpNorm_congr_ae hae]
    change (eLpNorm (-(fun x => (weight d x) ^ β * sobolevVal u x -
      (weight d x) ^ β * (χ n x * sobolevVal u x))) r (weightedMeasure d)).toReal ≤ _
    rw [eLpNorm_neg]
    have hbd := hdiff_tail n u
    rw [← ENNReal.ofReal_mul (hrate_nn _ (by linarith))] at hbd
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd
    rwa [ENNReal.toReal_ofReal (mul_nonneg (hrate_nn _ (by linarith)) (norm_nonneg u))] at hto
  have htend : Tendsto K_op atTop (𝓝 ι) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hnorm_diff hrate_lim)
  exact ⟨ι, isCompactOperator_of_tendsto htend (Eventually.of_forall hK_comp), hι_ae⟩

lemma sufficiency_weighted {d k : ℕ} (hd : 1 ≤ d) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ holderConj p)]
    (hqr : q < holderConj p)
    (hkr : (d : ℝ) * (q⁻¹.toReal - (holderConj p)⁻¹.toReal) < (k : ℝ)) :
    IsCompactWeightedEmbedding d k p q := by
  let r := holderConj p
  have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
  have hr1 : (1 : ℝ≥0∞) ≤ r := Fact.out
  have hdiff_pos : 0 < q⁻¹.toReal - r⁻¹.toReal :=
    sub_pos.mpr ((lt_iff_inv_toReal_lt hq1 hr1).mp hqr)
  have hmax_eq : max (q⁻¹.toReal - r⁻¹.toReal) 0 = q⁻¹.toReal - r⁻¹.toReal :=
    max_eq_left hdiff_pos.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans (mul_pos (by exact_mod_cast hd) hdiff_pos) hkr
  have hk : 1 ≤ k := by
    by_contra h0; push Not at h0
    have hk0 : k = 0 := by omega
    subst hk0; simp at hk_pos
  have hγ : (0 : ℝ) + r⁻¹.toReal - q⁻¹.toReal < 0 := by linarith
  obtain ⟨C, hC_pos, hC⟩ := tail_decay_of_le hd hk (q := q) (r := r) hqr.le
    (by rwa [hmax_eq]) hγ
  let R₀ : ℝ := 2 * (Real.sqrt d + 1)
  have hR₀ : 1 ≤ R₀ := by dsimp only [R₀]; have := Real.sqrt_nonneg d; linarith
  let γ : ℝ := (0 : ℝ) + r⁻¹.toReal - q⁻¹.toReal
  let rate : ℝ → ℝ := fun R => C * (Real.sqrt (1 + R / 2)) ^ γ
  have hrate_lim : Tendsto (fun n : ℕ => rate ((n : ℝ) + R₀)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.sqrt (1 + ((n : ℝ) + R₀) / 2)) atTop atTop := by
      refine Filter.tendsto_atTop.mpr fun b => ?_
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2 * (max b 0) ^ 2))] with n hn
      have hn' : 2 * (max b 0) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      calc b ≤ max b 0 := le_max_left _ _
        _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
        _ ≤ Real.sqrt (1 + ((n : ℝ) + R₀) / 2) := Real.sqrt_le_sqrt (by linarith)
    have h2 : Tendsto (fun t : ℝ => t ^ γ) atTop (𝓝 0) := by
      simpa [neg_neg] using tendsto_rpow_neg_atTop (show 0 < -γ by linarith)
    simpa [rate] using (h2.comp h1).const_mul C
  obtain ⟨ι, hcomp, hae⟩ := exists_compact_iota_of_tail_decay hd hk (q := q) (r := r)
    (by rwa [hmax_eq]) 0 le_rfl R₀ hR₀ rate
    (fun R hR => by dsimp only [rate]; positivity) hrate_lim hC
    ⟨ContinuousLinearMap.id ℝ _, fun f => Eventually.of_forall fun x => by simp⟩
  rw [isCompactWeightedEmbedding_iff_exists_compact_iota]
  refine ⟨ι, hcomp, fun u => ?_⟩
  filter_upwards [hae u] with x hx; simpa using hx

lemma sufficiency_dist {d k : ℕ} (hd : 1 ≤ d) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ holderConj p)]
    (hkr : (d : ℝ) * max (q⁻¹.toReal - (holderConj p)⁻¹.toReal) 0 < (k : ℝ))
    (hgap : max ((holderConj p)⁻¹.toReal - q⁻¹.toReal) 0 < 1 / (2 * (d : ℝ) + 1)) :
    IsCompactDistEmbedding d k p q := by
  let r := holderConj p
  have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
  have hr1 : (1 : ℝ≥0∞) ≤ r := Fact.out
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt
    (mul_nonneg (by positivity) (le_max_right _ _)) hkr
  have hk : 1 ≤ k := by
    by_contra h0; push Not at h0
    have hk0 : k = 0 := by omega
    subst hk0; simp at hk_pos
  have hβ_op : ∃ M : Lp ℝ r (weightedMeasure d) →L[ℝ] Lp ℝ r (weightedMeasure d),
      ∀ f : Lp ℝ r (weightedMeasure d), (M f : Space d → ℝ) =ᵐ[weightedMeasure d]
        fun x => (weight d x) ^ (-1 : ℝ) * f x :=
    ⟨mulWeightInvCLM d r, fun f => by
      filter_upwards [mulWeightInvCLM_ae f] with x hx
      rw [hx, Real.rpow_neg_one]⟩
  rw [isCompactDistEmbedding_iff_exists_compact_iota]
  by_cases hqr : q ≤ r
  · have hγ : (-1 : ℝ) + r⁻¹.toReal - q⁻¹.toReal < 0 := by
      have hle : r⁻¹.toReal ≤ q⁻¹.toReal := (le_iff_inv_toReal_le hq1 hr1).mp hqr
      linarith
    obtain ⟨C, hC_pos, hC⟩ := tail_decay_of_le hd hk (q := q) (r := r) hqr hkr hγ
    let R₀ : ℝ := 2 * (Real.sqrt d + 1)
    have hR₀ : 1 ≤ R₀ := by dsimp only [R₀]; have := Real.sqrt_nonneg d; linarith
    let γ : ℝ := (-1 : ℝ) + r⁻¹.toReal - q⁻¹.toReal
    let rate : ℝ → ℝ := fun R => C * (Real.sqrt (1 + R / 2)) ^ γ
    have hrate_lim : Tendsto (fun n : ℕ => rate ((n : ℝ) + R₀)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.sqrt (1 + ((n : ℝ) + R₀) / 2)) atTop atTop := by
        refine Filter.tendsto_atTop.mpr fun b => ?_
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2 * (max b 0) ^ 2))] with n hn
        have hn' : 2 * (max b 0) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
        calc b ≤ max b 0 := le_max_left _ _
          _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
          _ ≤ Real.sqrt (1 + ((n : ℝ) + R₀) / 2) := Real.sqrt_le_sqrt (by linarith)
      have h2 : Tendsto (fun t : ℝ => t ^ γ) atTop (𝓝 0) := by
        simpa [neg_neg] using tendsto_rpow_neg_atTop (show 0 < -γ by linarith)
      simpa [rate] using (h2.comp h1).const_mul C
    obtain ⟨ι, hcomp, hae⟩ := exists_compact_iota_of_tail_decay hd hk (q := q) (r := r)
      hkr (-1) (by norm_num) R₀ hR₀ rate
      (fun R hR => by dsimp only [rate]; positivity) hrate_lim hC hβ_op
    refine ⟨ι, hcomp, fun u => ?_⟩
    filter_upwards [hae u] with x hx; simpa [Real.rpow_neg_one] using hx
  · push Not at hqr
    have hgap' : r⁻¹.toReal - q⁻¹.toReal < 1 / (2 * (d : ℝ) + 1) :=
      lt_of_le_of_lt (le_max_left _ _) hgap
    obtain ⟨δ, hδ_pos, C, hC_pos, hC⟩ := tail_decay_dist_of_lt (k := k) hd hqr hgap'
    let rate : ℝ → ℝ := fun R => C * (1 + R) ^ (-δ)
    have hrate_lim : Tendsto (fun n : ℕ => rate ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 1 + ((n : ℝ) + 1)) atTop atTop := by
        refine Filter.tendsto_atTop.mpr fun b => ?_
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (max b 0))] with n hn
        have hn' : max b 0 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
        linarith [le_max_left b 0]
      have h2 : Tendsto (fun t : ℝ => t ^ (-δ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hδ_pos
      simpa [rate] using (h2.comp h1).const_mul C
    obtain ⟨ι, hcomp, hae⟩ := exists_compact_iota_of_tail_decay hd hk (q := q) (r := r)
      hkr (-1) (by norm_num) 1 le_rfl rate
      (fun R hR => by dsimp only [rate]; positivity) hrate_lim
      (fun R hR u => by simpa [Real.rpow_neg_one] using hC R hR u) hβ_op
    refine ⟨ι, hcomp, fun u => ?_⟩
    filter_upwards [hae u] with x hx; simpa [Real.rpow_neg_one] using hx

/-! ## Section 8: Necessity Counterexamples and Final Theorem -/

lemma not_isCompactOperator_of_separated_seq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : E →L[ℝ] F} (hcomp : IsCompactOperator ι)
    {u : ℕ → E} {M c : ℝ} (hM : 0 < M) (hc : 0 < c)
    (hbd : ∀ n, ‖u n‖ ≤ M) (hsep : ∀ m n, m ≠ n → c ≤ ‖ι (u m) - ι (u n)‖) : False := by
  have hcomp' : IsCompact (closure (ι '' closedBall (0 : E) M)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall ι.toLinearMap hM).mp hcomp
  have htb : TotallyBounded (ι '' closedBall (0 : E) M) :=
    hcomp'.totallyBounded.subset subset_closure
  obtain ⟨t, ht_fin, ht_cov⟩ := (Metric.totallyBounded_iff.mp htb) (c / 2) (half_pos hc)
  have hpick : ∀ n : ℕ, ∃ y : t, dist (ι (u n)) y.1 < c / 2 := fun n => by
    have hmem : ι (u n) ∈ ι '' closedBall (0 : E) M :=
      ⟨u n, mem_closedBall_zero_iff.mpr (hbd n), rfl⟩
    obtain ⟨y, hyt, hyd⟩ := mem_iUnion₂.mp (ht_cov hmem)
    exact ⟨⟨y, hyt⟩, mem_ball.mp hyd⟩
  choose f hf using hpick
  have : Finite t := ht_fin.to_subtype
  obtain ⟨m, n, hne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hdist : dist (ι (u m)) (ι (u n)) < c := by
    calc dist (ι (u m)) (ι (u n))
        ≤ dist (ι (u m)) (f m).1 + dist (f m).1 (ι (u n)) := dist_triangle _ _ _
      _ = dist (ι (u m)) (f m).1 + dist (ι (u n)) (f n).1 := by
          rw [hfeq, dist_comm (f n).1 (ι (u n))]
      _ < c / 2 + c / 2 := add_lt_add (hf m) (hf n)
      _ = c := add_halves c
  rw [dist_eq_norm] at hdist
  linarith [hsep m n hne]

/-! ### Smooth rescaled/translated bumps and their sharp norm bounds -/

noncomputable def unitBump (d : ℕ) : ContDiffBump (0 : Space d) :=
  ⟨(1 : ℝ) / 4, (1 : ℝ) / 2, by norm_num, by norm_num⟩

noncomputable def bumpAt {d : ℕ} (x₀ : Space d) (lam : ℝ) (x : Space d) : ℝ :=
  unitBump d (lam • (x - x₀))

lemma bumpAt_contDiff {d : ℕ} (x₀ : Space d) (lam : ℝ) :
    ContDiff ℝ ∞ (bumpAt x₀ lam) :=
  (unitBump d).contDiff.comp ((contDiff_id.sub contDiff_const).const_smul lam)

lemma tsupport_bumpAt_subset {d : ℕ} (x₀ : Space d) {lam : ℝ} (hlam : 0 < lam) :
    tsupport (bumpAt x₀ lam) ⊆ closedBall x₀ (1 / (2 * lam)) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  have hmem : lam • (x - x₀) ∈ ball (0 : Space d) ((1 : ℝ) / 2) := by
    have : lam • (x - x₀) ∈ Function.support (unitBump d) := hx
    rwa [(unitBump d).support_eq] at this
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hlam.le] at hmem
  rw [mem_closedBall, dist_eq_norm]
  have h1 : ‖x - x₀‖ ≤ (1 / 2) / lam := (le_div_iff₀' hlam).mpr hmem.le
  rwa [div_div] at h1

lemma bumpAt_hasCompactSupport {d : ℕ} (x₀ : Space d) {lam : ℝ} (hlam : 0 < lam) :
    HasCompactSupport (bumpAt x₀ lam) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (1 / (2 * lam)))
    ((subset_tsupport _).trans (tsupport_bumpAt_subset x₀ hlam))

lemma bumpAt_eq_one_on {d : ℕ} (x₀ : Space d) {lam : ℝ} (hlam : 0 < lam)
    {x : Space d} (hx : x ∈ closedBall x₀ (1 / (4 * lam))) :
    bumpAt x₀ lam x = 1 := by
  refine (unitBump d).one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hlam.le]
  rw [mem_closedBall, dist_eq_norm] at hx
  have h1 : lam * ‖x - x₀‖ ≤ lam * (1 / (4 * lam)) := mul_le_mul_of_nonneg_left hx hlam.le
  have h2 : lam * (1 / (4 * lam)) = (1 : ℝ) / 4 := by field_simp [hlam.ne']
  rw [h2] at h1
  exact h1

lemma partialDeriv_bumpAt {d : ℕ} (x₀ : Space d) (lam : ℝ) :
    ∀ (m : ℕ) (α : Fin m → Fin d) (x : Space d),
      partialDeriv d m α (bumpAt x₀ lam) x =
        lam ^ m * partialDeriv d m α (unitBump d) (lam • (x - x₀))
  | 0, _, x => by simp [partialDeriv, bumpAt]
  | m + 1, α, x => by
      have ih : partialDeriv d m (fun j => α j.succ) (bumpAt x₀ lam) =
          fun y => lam ^ m * partialDeriv d m (fun j => α j.succ) (unitBump d) (lam • (y - x₀)) := by
        funext y; exact partialDeriv_bumpAt x₀ lam m (fun j => α j.succ) y
      set g : Space d → ℝ := partialDeriv d m (fun j => α j.succ) (unitBump d)
      have hg_cd : ContDiff ℝ ∞ g := partialDeriv_contDiff m _ (unitBump d).contDiff
      have hdiff1 : HasFDerivAt (fun y : Space d => lam • (y - x₀))
          (lam • ContinuousLinearMap.id ℝ (Space d)) x := by
        have h1 : HasFDerivAt (fun y : Space d => y - x₀) (ContinuousLinearMap.id ℝ (Space d)) x :=
          (hasFDerivAt_id x).sub_const x₀
        exact h1.const_smul lam
      have hdiff2 : HasFDerivAt g (fderiv ℝ g (lam • (x - x₀))) (lam • (x - x₀)) :=
        (hg_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
      have hcomp := (hdiff2.comp x hdiff1).const_mul (lam ^ m)
      change fderiv ℝ (partialDeriv d m (fun j => α j.succ) (bumpAt x₀ lam)) x
          (EuclideanSpace.single (α 0) 1) =
        lam ^ (m + 1) * fderiv ℝ g (lam • (x - x₀)) (EuclideanSpace.single (α 0) 1)
      rw [ih]
      change (fderiv ℝ (fun y => lam ^ m * (g ∘ fun y => lam • (y - x₀)) y) x)
          (EuclideanSpace.single (α 0) 1) = _
      rw [hcomp.fderiv]
      simp [pow_succ, mul_assoc, mul_left_comm]

lemma tsupport_partialDeriv_bumpAt_subset {d : ℕ} (x₀ : Space d) {lam : ℝ} (hlam : 0 < lam)
    (m : ℕ) (α : Fin m → Fin d) :
    tsupport (partialDeriv d m α (bumpAt x₀ lam)) ⊆ closedBall x₀ (1 / (2 * lam)) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  by_contra hnot
  have heq : partialDeriv d m α (bumpAt x₀ lam) x = 0 := by
    have h1 := partialDeriv_bumpAt x₀ lam m α x
    have hnot' : lam • (x - x₀) ∉ closedBall (0 : Space d) ((1 : ℝ) / 2) := by
      intro hmem
      apply hnot
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hlam.le] at hmem
      rw [mem_closedBall, dist_eq_norm]
      have : ‖x - x₀‖ ≤ (1 / 2) / lam := (le_div_iff₀' hlam).mpr hmem
      rwa [div_div] at this
    have h0 : partialDeriv d m α (unitBump d) (lam • (x - x₀)) = 0 := by
      by_contra hne
      have hsub : tsupport (partialDeriv d m α (unitBump d)) ⊆ closedBall (0 : Space d) ((1 : ℝ) / 2) := by
        have hcs : tsupport (unitBump d : Space d → ℝ) ⊆ closedBall (0 : Space d) ((1 : ℝ) / 2) := by
          rw [(unitBump d).tsupport_eq]; rfl
        have hstep : ∀ (n : ℕ) (β : Fin n → Fin d) (f : Space d → ℝ),
            tsupport (partialDeriv d n β f) ⊆ tsupport f := by
          intro n
          induction n with
          | zero => intro _ _; exact Subset.rfl
          | succ n ihn =>
              intro β f
              exact (tsupport_partialDeriv_one_subset (β 0) _).trans (ihn _ _)
        exact (hstep m α (unitBump d)).trans hcs
      exact hnot' (hsub (subset_tsupport _ hne))
    rw [h1, h0, mul_zero]
  exact hx heq

lemma volume_closedBall_eq {d : ℕ} (hd : 1 ≤ d) (x₀ : Space d) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x₀ r) = ENNReal.ofReal (r ^ d * (volume (ball (0 : Space d) 1)).toReal) := by
  have : Nontrivial (Space d) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩⟩
    intro h; have h0 := congrArg (fun v : Space d => v ⟨0, hd⟩) h; simp at h0
  rw [Measure.addHaar_closedBall volume x₀ hr, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]

lemma ofSmooth_bumpAt_norm_le {d k : ℕ} (hd : 1 ≤ d) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ∃ C > 0, ∀ (x₀ : Space d) {lam : ℝ} (hlam : 1 ≤ lam),
      ‖ofSmooth d k q (bumpAt_contDiff x₀ lam) (bumpAt_hasCompactSupport x₀ (by linarith))‖ ≤
        C * (weight d x₀) ^ q⁻¹.toReal * lam ^ ((k : ℝ) - (d : ℝ) * q⁻¹.toReal) := by
  have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_bound_partialDeriv (k := k) (unitBump d).contDiff (unitBump d).hasCompactSupport
  set ωd : ℝ := (volume (ball (0 : Space d) 1)).toReal
  have hωd_pos : 0 < ωd := ENNReal.toReal_pos (measure_ball_pos volume (0 : Space d) zero_lt_one).ne'
    measure_ball_lt_top.ne
  let C : ℝ := (M₀ + 1) * (Real.sqrt 2 * (1 / 2 : ℝ) ^ d * ωd) ^ q⁻¹.toReal
  refine ⟨C, by positivity, fun x₀ lam hlam => ?_⟩
  have hlam_pos : 0 < lam := by linarith
  have hwc_pos : 0 < weight d x₀ := weight_pos d x₀
  let u := ofSmooth d k q (bumpAt_contDiff x₀ lam) (bumpAt_hasCompactSupport x₀ hlam_pos)
  change ‖u.1‖ ≤ _
  rw [PiLp.norm_eq_ciSup]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨i, rfl⟩
  dsimp only
  change ‖sobolevDeriv u i.1 i.2‖ ≤ _
  rw [Lp.norm_def, eLpNorm_congr_ae (ofSmooth_deriv_ae (bumpAt_contDiff x₀ lam)
    (bumpAt_hasCompactSupport x₀ hlam_pos) i.1 i.2)]
  let B : Set (Space d) := closedBall x₀ (1 / (2 * lam))
  have hsupp : Function.support (partialDeriv d i.1.1 i.2 (bumpAt x₀ lam)) ⊆ B :=
    (subset_tsupport _).trans (tsupport_partialDeriv_bumpAt_subset x₀ hlam_pos i.1.1 i.2)
  have hB_nu : weightedMeasure d B ≤
      ENNReal.ofReal (Real.sqrt 2 * weight d x₀ * ((1 / (2 * lam)) ^ d * ωd)) := by
    rw [weightedMeasure, withDensity_apply _ measurableSet_closedBall]
    calc ∫⁻ x in B, ENNReal.ofReal (weight d x) ∂volume
        ≤ ∫⁻ _ in B, ENNReal.ofReal (Real.sqrt 2 * weight d x₀) ∂volume := by
          refine setLIntegral_mono_ae' measurableSet_closedBall (Eventually.of_forall fun x hx => ?_)
          have hdist : ‖x - x₀‖ ≤ 1 := by
            have h1 : ‖x - x₀‖ ≤ 1 / (2 * lam) := by simpa [B, mem_closedBall, dist_eq_norm] using hx
            have h2 : 1 / (2 * lam) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
            exact h1.trans h2
          exact ENNReal.ofReal_le_ofReal (by
            simpa [show (1 : ℝ) + 1 = 2 by norm_num] using weight_le_of_dist_le zero_le_one hdist)
      _ = ENNReal.ofReal (Real.sqrt 2 * weight d x₀) * volume B := by rw [setLIntegral_const]
      _ = ENNReal.ofReal (Real.sqrt 2 * weight d x₀ * ((1 / (2 * lam)) ^ d * ωd)) := by
          rw [volume_closedBall_eq hd x₀ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have hpt : ∀ x, ‖partialDeriv d i.1.1 i.2 (bumpAt x₀ lam) x‖ₑ ≤ ENNReal.ofReal (lam ^ k * (M₀ + 1)) := by
    intro x
    rw [partialDeriv_bumpAt, ← ofReal_norm, norm_mul, Real.norm_of_nonneg (pow_nonneg hlam_pos.le _),
      Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul (pow_le_pow_right₀ hlam (Nat.lt_succ_iff.mp i.1.2))
      ((hM₀ i.1 i.2 _).trans (by linarith)) (abs_nonneg _) (pow_nonneg hlam_pos.le _)
  have hne0 : (weightedMeasure d).restrict B ≠ 0 := by
    intro h0
    have hpos : 0 < weightedMeasure d B :=
      lt_of_lt_of_le (measure_ball_pos volume x₀ (by positivity : 0 < 1 / (2 * lam)))
        ((volume_le_weightedMeasure d _).trans (measure_mono ball_subset_closedBall))
    have hzero : weightedMeasure d B = 0 := by
      simpa [Measure.restrict_apply_univ] using congrArg (fun μ : Measure (Space d) => μ univ) h0
    exact hpos.ne' hzero
  have heLp_le : eLpNorm (partialDeriv d i.1.1 i.2 (bumpAt x₀ lam)) q (weightedMeasure d) ≤
      ENNReal.ofReal (C * (weight d x₀) ^ q⁻¹.toReal * lam ^ ((k : ℝ) - (d : ℝ) * q⁻¹.toReal)) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hsupp]
    calc eLpNorm (partialDeriv d i.1.1 i.2 (bumpAt x₀ lam)) q ((weightedMeasure d).restrict B)
        ≤ eLpNorm (fun _ : Space d => lam ^ k * (M₀ + 1)) q ((weightedMeasure d).restrict B) := by
          refine eLpNorm_mono_enorm fun x => ?_
          exact (hpt x).trans_eq (by rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)])
      _ = ENNReal.ofReal (lam ^ k * (M₀ + 1)) * (weightedMeasure d B) ^ (1 / q.toReal) := by
          rw [eLpNorm_const _ (zero_lt_one.trans_le hq1).ne' hne0, Measure.restrict_apply_univ,
            ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
      _ ≤ ENNReal.ofReal (lam ^ k * (M₀ + 1)) *
            (ENNReal.ofReal (Real.sqrt 2 * weight d x₀ * ((1 / (2 * lam)) ^ d * ωd))) ^ q⁻¹.toReal := by
          have hq_inv : 1 / q.toReal = q⁻¹.toReal := by
            by_cases hq_top : q = ⊤
            · subst hq_top; simp
            · rw [one_div, ENNReal.toReal_inv]
          rw [hq_inv]
          exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hB_nu ENNReal.toReal_nonneg) bot_le
      _ = ENNReal.ofReal (C * (weight d x₀) ^ q⁻¹.toReal * lam ^ ((k : ℝ) - (d : ℝ) * q⁻¹.toReal)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h1 : Real.sqrt 2 * weight d x₀ * ((1 / (2 * lam)) ^ d * ωd) =
              (Real.sqrt 2 * (1 / 2 : ℝ) ^ d * ωd) * weight d x₀ * (lam ^ d)⁻¹ := by
            rw [div_eq_mul_inv, one_mul, mul_inv, mul_pow, ← one_div (2 : ℝ), inv_pow]; ring
          rw [h1, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) hwc_pos.le,
            Real.inv_rpow (by positivity), ← Real.rpow_natCast lam d,
            ← Real.rpow_mul hlam_pos.le, ← Real.rpow_neg hlam_pos.le,
            ← Real.rpow_natCast lam k]
          have hlam_eq : lam ^ (k : ℝ) * lam ^ (-((d : ℝ) * q⁻¹.toReal)) =
              lam ^ ((k : ℝ) - (d : ℝ) * q⁻¹.toReal) := by
            rw [← Real.rpow_add hlam_pos, sub_eq_add_neg]
          dsimp only [C]
          rw [← hlam_eq]
          ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

lemma eLpNorm_bumpAt_lower {d : ℕ} (hd : 1 ≤ d) (r : ℝ≥0∞) [Fact (1 ≤ r)] (β : ℝ) :
    ∃ c > 0, ∀ (x₀ : Space d) {lam : ℝ}, 1 ≤ lam →
      ENNReal.ofReal (c * (weight d x₀) ^ (β + r⁻¹.toReal) * lam ^ (-(d : ℝ) * r⁻¹.toReal)) ≤
        eLpNorm (fun x => (weight d x) ^ β * bumpAt x₀ lam x) r
          ((weightedMeasure d).restrict (closedBall x₀ (1 / (4 * lam)))) := by
  have hr1 : (1 : ℝ≥0∞) ≤ r := Fact.out
  set ωd : ℝ := (volume (ball (0 : Space d) 1)).toReal
  have hωd_pos : 0 < ωd := ENNReal.toReal_pos (measure_ball_pos volume (0 : Space d) zero_lt_one).ne'
    measure_ball_lt_top.ne
  let c : ℝ := (Real.sqrt 2) ^ (-|β| - r⁻¹.toReal) * ((1 / 4 : ℝ) ^ d * ωd) ^ r⁻¹.toReal
  refine ⟨c, by positivity, fun x₀ lam hlam => ?_⟩
  have hlam_pos : 0 < lam := by linarith
  have hwc_pos : 0 < weight d x₀ := weight_pos d x₀
  let B : Set (Space d) := closedBall x₀ (1 / (4 * lam))
  have hw_comp : ∀ x ∈ B, (Real.sqrt 2)⁻¹ * weight d x₀ ≤ weight d x ∧
      weight d x ≤ Real.sqrt 2 * weight d x₀ := fun x hx => by
    have hdist : ‖x - x₀‖ ≤ 1 := by
      have h1 : ‖x - x₀‖ ≤ 1 / (4 * lam) := by simpa [B, mem_closedBall, dist_eq_norm] using hx
      exact h1.trans (div_le_one_of_le₀ (by linarith) (by positivity))
    have hup : weight d x ≤ Real.sqrt 2 * weight d x₀ := by
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using weight_le_of_dist_le zero_le_one hdist
    have hlo : weight d x₀ ≤ Real.sqrt 2 * weight d x := by
      rw [← norm_sub_rev] at hdist
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using weight_le_of_dist_le zero_le_one hdist
    exact ⟨(inv_mul_le_iff₀ (by positivity)).mpr hlo, hup⟩
  have hbeta_lo : ∀ x ∈ B, (Real.sqrt 2) ^ (-|β|) * (weight d x₀) ^ β ≤ (weight d x) ^ β := fun x hx => by
    obtain ⟨hlo, hup⟩ := hw_comp x hx
    by_cases hβ : 0 ≤ β
    · rw [abs_of_nonneg hβ, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
        ← Real.mul_rpow (by positivity) hwc_pos.le]
      exact Real.rpow_le_rpow (by positivity) hlo hβ
    · push Not at hβ
      rw [abs_of_neg hβ, neg_neg]
      have h1 : (Real.sqrt 2 * weight d x₀) ^ β ≤ (weight d x) ^ β :=
        Real.rpow_le_rpow_of_nonpos (weight_pos d x) hup hβ.le
      rw [Real.mul_rpow (by positivity) hwc_pos.le] at h1
      exact h1
  have hB_nu : ENNReal.ofReal ((Real.sqrt 2)⁻¹ * weight d x₀ * ((1 / (4 * lam)) ^ d * ωd)) ≤
      weightedMeasure d B := by
    rw [weightedMeasure, withDensity_apply _ measurableSet_closedBall]
    calc ENNReal.ofReal ((Real.sqrt 2)⁻¹ * weight d x₀ * ((1 / (4 * lam)) ^ d * ωd))
        = ENNReal.ofReal ((Real.sqrt 2)⁻¹ * weight d x₀) * volume B := by
          rw [volume_closedBall_eq hd x₀ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ = ∫⁻ _ in B, ENNReal.ofReal ((Real.sqrt 2)⁻¹ * weight d x₀) ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in B, ENNReal.ofReal (weight d x) ∂volume :=
          setLIntegral_mono_ae' measurableSet_closedBall (Eventually.of_forall fun x hx =>
            ENNReal.ofReal_le_ofReal (hw_comp x hx).1)
  have hne0 : (weightedMeasure d).restrict B ≠ 0 := by
    intro h0
    have hpos : 0 < weightedMeasure d B :=
      lt_of_lt_of_le (measure_ball_pos volume x₀ (by positivity : 0 < 1 / (4 * lam)))
        ((volume_le_weightedMeasure d _).trans (measure_mono ball_subset_closedBall))
    have hzero : weightedMeasure d B = 0 := by
      simpa [Measure.restrict_apply_univ] using congrArg (fun μ : Measure (Space d) => μ univ) h0
    exact hpos.ne' hzero
  have hconst_le : eLpNorm (fun _ : Space d => (Real.sqrt 2) ^ (-|β|) * (weight d x₀) ^ β) r
        ((weightedMeasure d).restrict B) ≤
      eLpNorm (fun x => (weight d x) ^ β * bumpAt x₀ lam x) r ((weightedMeasure d).restrict B) := by
    refine eLpNorm_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    rw [bumpAt_eq_one_on x₀ hlam_pos hx, mul_one,
      Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg (weight_pos d x).le _)]
    exact hbeta_lo x hx
  calc ENNReal.ofReal (c * (weight d x₀) ^ (β + r⁻¹.toReal) * lam ^ (-(d : ℝ) * r⁻¹.toReal))
      = ENNReal.ofReal ((Real.sqrt 2) ^ (-|β|) * (weight d x₀) ^ β) *
          (ENNReal.ofReal ((Real.sqrt 2)⁻¹ * weight d x₀ * ((1 / (4 * lam)) ^ d * ωd))) ^ r⁻¹.toReal := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h1 : (Real.sqrt 2)⁻¹ * weight d x₀ * ((1 / (4 * lam)) ^ d * ωd) =
            (Real.sqrt 2)⁻¹ * ((1 / 4 : ℝ) ^ d * ωd) * weight d x₀ * (lam ^ d)⁻¹ := by
          simp only [one_div, mul_inv, mul_pow, inv_pow]; ring
        rw [h1, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hwc_pos.le,
          Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          Real.inv_rpow (by positivity), ← Real.rpow_natCast lam d,
          ← Real.rpow_mul hlam_pos.le, ← Real.rpow_neg hlam_pos.le]
        have hw_eq : (weight d x₀) ^ β * (weight d x₀) ^ r⁻¹.toReal =
            (weight d x₀) ^ (β + r⁻¹.toReal) := (Real.rpow_add hwc_pos _ _).symm
        have hs_eq : (Real.sqrt 2) ^ (-|β|) * (Real.sqrt 2) ^ (-r⁻¹.toReal) =
            (Real.sqrt 2) ^ (-|β| - r⁻¹.toReal) := by
          rw [← Real.rpow_add (by positivity), sub_eq_add_neg]
        dsimp only [c]
        calc (Real.sqrt 2) ^ (-|β| - r⁻¹.toReal) * ((1 / 4) ^ d * ωd) ^ r⁻¹.toReal *
              weight d x₀ ^ (β + r⁻¹.toReal) * lam ^ (-(d : ℝ) * r⁻¹.toReal)
            = ((Real.sqrt 2) ^ (-|β|) * (Real.sqrt 2) ^ (-r⁻¹.toReal)) * ((1 / 4) ^ d * ωd) ^ r⁻¹.toReal *
              (weight d x₀ ^ β * weight d x₀ ^ r⁻¹.toReal) * lam ^ (-((d : ℝ) * r⁻¹.toReal)) := by
              rw [hs_eq, hw_eq, neg_mul]
          _ = (Real.sqrt 2) ^ (-|β|) * weight d x₀ ^ β *
              ((Real.sqrt 2) ^ (-r⁻¹.toReal) * ((1 / 4) ^ d * ωd) ^ r⁻¹.toReal *
                weight d x₀ ^ r⁻¹.toReal * lam ^ (-((d : ℝ) * r⁻¹.toReal))) := by ring
    _ ≤ ENNReal.ofReal ((Real.sqrt 2) ^ (-|β|) * (weight d x₀) ^ β) *
          (weightedMeasure d B) ^ (1 / r.toReal) := by
        have hr_inv : 1 / r.toReal = r⁻¹.toReal := by
          by_cases hr_top : r = ⊤
          · subst hr_top; simp
          · rw [one_div, ENNReal.toReal_inv]
        rw [hr_inv]
        exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hB_nu ENNReal.toReal_nonneg) bot_le
    _ = eLpNorm (fun _ : Space d => (Real.sqrt 2) ^ (-|β|) * (weight d x₀) ^ β) r
          ((weightedMeasure d).restrict B) := by
        rw [eLpNorm_const _ (zero_lt_one.trans_le hr1).ne' hne0, Measure.restrict_apply_univ,
          ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    _ ≤ eLpNorm (fun x => (weight d x) ^ β * bumpAt x₀ lam x) r ((weightedMeasure d).restrict B) :=
        hconst_le

/-! ### Counterexample 1: Weighted pairing requires q < r -/

lemma necessity_weighted_lt {d k : ℕ} (hd : 1 ≤ d) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ holderConj p)]
    (hcomp : IsCompactWeightedEmbedding d k p q) :
    q < holderConj p := by
  let r := holderConj p
  by_contra hnot
  have hrq : r ≤ q := le_of_not_gt hnot
  have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
  have hr1 : (1 : ℝ≥0∞) ≤ r := Fact.out
  have hinv_le : q⁻¹.toReal ≤ r⁻¹.toReal := (le_iff_inv_toReal_le hr1 hq1).mp hrq
  obtain ⟨ι, hι_comp, hι_ae⟩ := (isCompactWeightedEmbedding_iff_exists_compact_iota d k p q).mp hcomp
  obtain ⟨C, hC_pos, hC⟩ := ofSmooth_bumpAt_norm_le (k := k) hd q
  obtain ⟨c, hc_pos, hc⟩ := eLpNorm_bumpAt_lower hd r 0
  let e0 : Space d := EuclideanSpace.single ⟨0, hd⟩ 1
  let x : ℕ → Space d := fun n => (2 * (n : ℝ)) • e0
  let u : ℕ → WeightedSobolev d k q := fun n =>
    ((weight d (x n)) ^ (-q⁻¹.toReal)) •
      ofSmooth d k q (bumpAt_contDiff (x n) 1) (bumpAt_hasCompactSupport (x n) zero_lt_one)
  refine not_isCompactOperator_of_separated_seq hι_comp hC_pos hc_pos (u := u) (fun n => ?_) (fun m n hne => ?_)
  · dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (weight_pos d _).le _)]
    have h1 := hC (x n) le_rfl
    rw [Real.one_rpow, mul_one] at h1
    calc (weight d (x n)) ^ (-q⁻¹.toReal) * ‖ofSmooth d k q _ _‖
        ≤ (weight d (x n)) ^ (-q⁻¹.toReal) * (C * (weight d (x n)) ^ q⁻¹.toReal) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (weight_pos d _).le _)
      _ = C * ((weight d (x n)) ^ (-q⁻¹.toReal) * (weight d (x n)) ^ q⁻¹.toReal) := by ring
      _ = C := by rw [← Real.rpow_add (weight_pos d _), neg_add_cancel, Real.rpow_zero, mul_one]
  · let B : Set (Space d) := closedBall (x m) (1 / (4 * 1))
    have hdisj : ∀ z ∈ B, bumpAt (x n) 1 z = 0 := fun z hz => by
      by_contra hne0
      have hzn : z ∈ closedBall (x n) (1 / (2 * 1)) :=
        tsupport_bumpAt_subset (x n) zero_lt_one (subset_tsupport _ hne0)
      rw [mem_closedBall, dist_eq_norm] at hz hzn
      have hdist_mn : 2 ≤ ‖x m - x n‖ := by
        have hEq : x m - x n = (2 * ((m : ℝ) - (n : ℝ))) • e0 := by
          dsimp only [x]; rw [← sub_smul]; congr 1; ring
        rw [hEq, norm_smul, show ‖e0‖ = 1 by simp [e0], mul_one, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
          have : (m : ℤ) ≠ (n : ℤ) := by exact_mod_cast hne
          have h2 : (1 : ℤ) ≤ |(m : ℤ) - (n : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr this)
          exact_mod_cast h2
        linarith
      have htri : ‖x m - x n‖ ≤ ‖z - x m‖ + ‖z - x n‖ := by
        have hEq : x m - x n = (z - x n) - (z - x m) := by abel
        rw [hEq]; exact (norm_sub_le _ _).trans_eq (add_comm _ _)
      linarith
    have hae_B : ((ι (u m) - ι (u n) : Lp ℝ r (weightedMeasure d)) : Space d → ℝ) =ᵐ[(weightedMeasure d).restrict B]
        fun z => (weight d (x m)) ^ (-q⁻¹.toReal) * ((weight d z) ^ (0 : ℝ) * bumpAt (x m) 1 z) := by
      have hae_all : ((ι (u m) - ι (u n) : Lp ℝ r (weightedMeasure d)) : Space d → ℝ) =ᵐ[weightedMeasure d]
          fun z => (weight d (x m)) ^ (-q⁻¹.toReal) * bumpAt (x m) 1 z -
            (weight d (x n)) ^ (-q⁻¹.toReal) * bumpAt (x n) 1 z := by
        filter_upwards [Lp.coeFn_sub (ι (u m)) (ι (u n)), hι_ae (u m), hι_ae (u n),
          Lp.coeFn_smul ((weight d (x m)) ^ (-q⁻¹.toReal))
            (sobolevVal (ofSmooth d k q (bumpAt_contDiff (x m) 1) (bumpAt_hasCompactSupport (x m) zero_lt_one))),
          Lp.coeFn_smul ((weight d (x n)) ^ (-q⁻¹.toReal))
            (sobolevVal (ofSmooth d k q (bumpAt_contDiff (x n) 1) (bumpAt_hasCompactSupport (x n) zero_lt_one))),
          ofSmooth_sobolevVal_ae (d := d) (k := k) (q := q)
            (bumpAt_contDiff (x m) 1) (bumpAt_hasCompactSupport (x m) zero_lt_one),
          ofSmooth_sobolevVal_ae (d := d) (k := k) (q := q)
            (bumpAt_contDiff (x n) 1) (bumpAt_hasCompactSupport (x n) zero_lt_one)]
          with z h1 h2 h3 h4 h5 h6 h7
        rw [h1, Pi.sub_apply, h2, h3]
        have hm' : sobolevVal (u m) z = (weight d (x m)) ^ (-q⁻¹.toReal) * bumpAt (x m) 1 z := by
          change ((weight d (x m) ^ (-q⁻¹.toReal) • sobolevVal (ofSmooth d k q
            (bumpAt_contDiff (x m) 1) (bumpAt_hasCompactSupport (x m) zero_lt_one))) : Lp ℝ q _) z = _
          rw [h4, Pi.smul_apply, smul_eq_mul, h6]
        have hn' : sobolevVal (u n) z = (weight d (x n)) ^ (-q⁻¹.toReal) * bumpAt (x n) 1 z := by
          change ((weight d (x n) ^ (-q⁻¹.toReal) • sobolevVal (ofSmooth d k q
            (bumpAt_contDiff (x n) 1) (bumpAt_hasCompactSupport (x n) zero_lt_one))) : Lp ℝ q _) z = _
          rw [h5, Pi.smul_apply, smul_eq_mul, h7]
        rw [hm', hn']
      filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae hae_all] with z hz hEq
      rw [hEq, hdisj z hz, mul_zero, sub_zero, Real.rpow_zero, one_mul]
    have hlow_enn : ENNReal.ofReal c ≤ eLpNorm (ι (u m) - ι (u n)) r (weightedMeasure d) := by
      calc ENNReal.ofReal c
          ≤ ENNReal.ofReal (c * (weight d (x m)) ^ (r⁻¹.toReal - q⁻¹.toReal)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hge1 : 1 ≤ (weight d (x m)) ^ (r⁻¹.toReal - q⁻¹.toReal) :=
              Real.one_le_rpow (one_le_weight d _) (sub_nonneg.mpr hinv_le)
            nlinarith
        _ = ENNReal.ofReal ((weight d (x m)) ^ (-q⁻¹.toReal)) *
              ENNReal.ofReal (c * (weight d (x m)) ^ ((0 : ℝ) + r⁻¹.toReal) * (1 : ℝ) ^ (-(d : ℝ) * r⁻¹.toReal)) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (weight_pos d _).le _)]
            congr 1
            rw [Real.one_rpow, mul_one, zero_add]
            calc c * (weight d (x m)) ^ (r⁻¹.toReal - q⁻¹.toReal)
                = c * ((weight d (x m)) ^ (-q⁻¹.toReal) * (weight d (x m)) ^ r⁻¹.toReal) := by
                  rw [← Real.rpow_add (weight_pos d _)]; congr 2; ring
              _ = (weight d (x m)) ^ (-q⁻¹.toReal) * (c * (weight d (x m)) ^ r⁻¹.toReal) := by ring
        _ ≤ ENNReal.ofReal ((weight d (x m)) ^ (-q⁻¹.toReal)) *
              eLpNorm (fun z => (weight d z) ^ (0 : ℝ) * bumpAt (x m) 1 z) r ((weightedMeasure d).restrict B) :=
            mul_le_mul_of_nonneg_left (hc (x m) le_rfl) bot_le
        _ = eLpNorm (fun z => (weight d (x m)) ^ (-q⁻¹.toReal) * ((weight d z) ^ (0 : ℝ) * bumpAt (x m) 1 z))
              r ((weightedMeasure d).restrict B) := by
            have hsm := eLpNorm_const_smul ((weight d (x m)) ^ (-q⁻¹.toReal))
              (fun z => (weight d z) ^ (0 : ℝ) * bumpAt (x m) 1 z) r ((weightedMeasure d).restrict B)
            rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (weight_pos d _).le _)] at hsm
            exact hsm.symm
        _ = eLpNorm (ι (u m) - ι (u n)) r ((weightedMeasure d).restrict B) :=
            (eLpNorm_congr_ae hae_B).symm
        _ ≤ eLpNorm (ι (u m) - ι (u n)) r (weightedMeasure d) :=
            eLpNorm_mono_measure _ Measure.restrict_le_self
    rw [Lp.norm_def]
    have hto := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hlow_enn
    rwa [ENNReal.toReal_ofReal hc_pos.le] at hto

/-! ### Counterexample 2: Both pairings require d * (1/q - 1/r) < k -/

lemma necessity_sobolev_order {d k : ℕ} (hd : 1 ≤ d) {q r : ℝ≥0∞}
    [Fact (1 ≤ q)] [Fact (1 ≤ r)] (β : ℝ)
    {ι : WeightedSobolev d k q →L[ℝ] Lp ℝ r (weightedMeasure d)}
    (hι_comp : IsCompactOperator ι)
    (hι_ae : ∀ u, (ι u : Space d → ℝ) =ᵐ[weightedMeasure d] fun x => (weight d x) ^ β * sobolevVal u x) :
    (d : ℝ) * (q⁻¹.toReal - r⁻¹.toReal) < (k : ℝ) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨C, hC_pos, hC⟩ := ofSmooth_bumpAt_norm_le (k := k) hd q
  obtain ⟨c, hc_pos, hc⟩ := eLpNorm_bumpAt_lower hd r β
  let e0 : Space d := EuclideanSpace.single ⟨0, hd⟩ 1
  let y : ℕ → Space d := fun n => (3 / (2 : ℝ) ^ (n + 2)) • e0
  let lam : ℕ → ℝ := fun n => (2 : ℝ) ^ (n + 2)
  have hlam_ge1 : ∀ n, 1 ≤ lam n := fun n => one_le_pow₀ (by norm_num)
  have hlam_pos : ∀ n, 0 < lam n := fun n => by positivity
  have hy_norm : ∀ n, ‖y n‖ ≤ 1 := fun n => by
    dsimp only [y]
    rw [norm_smul, show ‖e0‖ = 1 by simp [e0], mul_one, Real.norm_of_nonneg (by positivity)]
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hwy_le : ∀ n, weight d (y n) ≤ Real.sqrt 2 := fun n =>
    Real.sqrt_le_sqrt (by linarith [hy_norm n])
  let u : ℕ → WeightedSobolev d k q := fun n =>
    ((lam n) ^ ((d : ℝ) * q⁻¹.toReal - (k : ℝ))) •
      ofSmooth d k q (bumpAt_contDiff (y n) (lam n)) (bumpAt_hasCompactSupport (y n) (hlam_pos n))
  let M : ℝ := C * (Real.sqrt 2) ^ q⁻¹.toReal
  let c₀ : ℝ := c * min 1 ((Real.sqrt 2) ^ (β + r⁻¹.toReal))
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    exact mul_pos hc_pos (lt_min zero_lt_one (by positivity))
  refine not_isCompactOperator_of_separated_seq hι_comp (by positivity : 0 < M) hc₀_pos (u := u)
    (fun n => ?_) (fun m n hne => ?_)
  · dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (hlam_pos n).le _)]
    have h1 := hC (y n) (hlam_ge1 n)
    calc (lam n) ^ ((d : ℝ) * q⁻¹.toReal - (k : ℝ)) * ‖ofSmooth d k q _ _‖
        ≤ (lam n) ^ ((d : ℝ) * q⁻¹.toReal - (k : ℝ)) *
            (C * (weight d (y n)) ^ q⁻¹.toReal * (lam n) ^ ((k : ℝ) - (d : ℝ) * q⁻¹.toReal)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (hlam_pos n).le _)
      _ = C * (weight d (y n)) ^ q⁻¹.toReal *
            ((lam n) ^ ((d : ℝ) * q⁻¹.toReal - (k : ℝ)) * (lam n) ^ ((k : ℝ) - (d : ℝ) * q⁻¹.toReal)) := by
          ring
      _ = C * (weight d (y n)) ^ q⁻¹.toReal := by
          rw [← Real.rpow_add (hlam_pos n), show ((d : ℝ) * q⁻¹.toReal - (k : ℝ)) +
            ((k : ℝ) - (d : ℝ) * q⁻¹.toReal) = 0 by ring, Real.rpow_zero, mul_one]
      _ ≤ M := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (weight_pos d _).le (hwy_le n) ENNReal.toReal_nonneg) hC_pos.le
  · let B : Set (Space d) := closedBall (y m) (1 / (4 * lam m))
    have hdisj : ∀ z ∈ B, bumpAt (y n) (lam n) z = 0 := fun z hz => by
      by_contra hne0
      have hzn : z ∈ closedBall (y n) (1 / (2 * lam n)) :=
        tsupport_bumpAt_subset (y n) (hlam_pos n) (subset_tsupport _ hne0)
      rw [mem_closedBall, dist_eq_norm] at hz hzn
      have hcoord : ∀ a : ℕ, ‖z - y a‖ ≤ 1 / (2 * lam a) →
          5 / (2 : ℝ) ^ (a + 3) ≤ z ⟨0, hd⟩ ∧ z ⟨0, hd⟩ ≤ 7 / (2 : ℝ) ^ (a + 3) := fun a ha => by
        have h1 : |z ⟨0, hd⟩ - 3 / (2 : ℝ) ^ (a + 2)| ≤ 1 / (2 * (2 : ℝ) ^ (a + 2)) := by
          have := PiLp.norm_apply_le (z - y a) ⟨0, hd⟩
          simpa [y, e0, lam, Real.norm_eq_abs] using this.trans ha
        have h2 := abs_le.mp h1
        have hpow : (2 : ℝ) ^ (a + 3) = 2 * (2 : ℝ) ^ (a + 2) := by rw [pow_succ, mul_comm]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (a + 2) := by positivity
        rw [hpow]
        constructor
        · have : 3 / (2 : ℝ) ^ (a + 2) - 1 / (2 * (2 : ℝ) ^ (a + 2)) = 5 / (2 * (2 : ℝ) ^ (a + 2)) := by
            field_simp [hpos.ne']; ring
          linarith
        · have : 3 / (2 : ℝ) ^ (a + 2) + 1 / (2 * (2 : ℝ) ^ (a + 2)) = 7 / (2 * (2 : ℝ) ^ (a + 2)) := by
            field_simp [hpos.ne']; ring
          linarith
      have hzm : ‖z - y m‖ ≤ 1 / (2 * lam m) := hz.trans (by
        have hpos : 0 < lam m := hlam_pos m
        exact one_div_le_one_div_of_le (by positivity) (by linarith))
      obtain ⟨hm1, hm2⟩ := hcoord m hzm
      obtain ⟨hn1, hn2⟩ := hcoord n hzn
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (2 : ℝ) ^ (m + 4) ≤ (2 : ℝ) ^ (n + 3) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hpow : (2 : ℝ) ^ (m + 4) = 2 * (2 : ℝ) ^ (m + 3) := by rw [pow_succ, mul_comm]
        have h1 : 7 / (2 : ℝ) ^ (n + 3) ≤ 7 / (2 : ℝ) ^ (m + 4) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hle
        rw [hpow] at h1
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 3) := by positivity
        have h2 : 7 / (2 * (2 : ℝ) ^ (m + 3)) < 5 / (2 : ℝ) ^ (m + 3) := by
          rw [div_lt_div_iff₀ (by positivity) hpos]; linarith
        linarith
      · have hle : (2 : ℝ) ^ (n + 4) ≤ (2 : ℝ) ^ (m + 3) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hpow : (2 : ℝ) ^ (n + 4) = 2 * (2 : ℝ) ^ (n + 3) := by rw [pow_succ, mul_comm]
        have h1 : 7 / (2 : ℝ) ^ (m + 3) ≤ 7 / (2 : ℝ) ^ (n + 4) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hle
        rw [hpow] at h1
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 3) := by positivity
        have h2 : 7 / (2 * (2 : ℝ) ^ (n + 3)) < 5 / (2 : ℝ) ^ (n + 3) := by
          rw [div_lt_div_iff₀ (by positivity) hpos]; linarith
        linarith
    have hae_B : ((ι (u m) - ι (u n) : Lp ℝ r (weightedMeasure d)) : Space d → ℝ) =ᵐ[(weightedMeasure d).restrict B]
        fun z => (lam m) ^ ((d : ℝ) * q⁻¹.toReal - (k : ℝ)) * ((weight d z) ^ β * bumpAt (y m) (lam m) z) := by
      have hae_all : ((ι (u m) - ι (u n) : Lp ℝ r (weightedMeasure d)) : Space d → ℝ) =ᵐ[weightedMeasure d]
          fun z => (lam m) ^ ((d : ℝ) * q⁻¹.toReal - (k : ℝ)) * ((weight d z) ^ β * bumpAt (y m) (lam m) z) -
            (lam n) ^ ((d : ℝ) * q⁻¹.toReal - (k : ℝ)) * ((weight d z) ^ β * bumpAt (y n) (lam n) z) := by
        filter_upwards [Lp.coeFn_sub (ι (u m)) (ι (u n)), hι_ae (u m), hι_ae (u n),
          Lp.coeFn_smul ((lam m) ^ ((d : ℝ) * q⁻¹.toReal - (k : ℝ)))
            (sobolevVal (ofSmooth d k q (bumpAt_contDiff (y m) (lam m)) (bumpAt_hasCompactSupport (y m) (hlam_pos m)))),
          Lp.coeFn_smul ((lam n) ^ ((d : ℝ) * q⁻¹.toReal - (k : ℝ)))
            (sobolevVal (ofSmooth d k q (bumpAt_contDiff (y n) (lam n)) (bumpAt_hasCompactSupport (y n) (hlam_pos n)))),
          ofSmooth_sobolevVal_ae (d := d) (k := k) (q := q)
            (bumpAt_contDiff (y m) (lam m)) (bumpAt_hasCompactSupport (y m) (hlam_pos m)),
          ofSmooth_sobolevVal_ae (d := d) (k := k) (q := q)
            (bumpAt_contDiff (y n) (lam n)) (bumpAt_hasCompactSupport (y n) (hlam_pos n))]
          with z h1 h2 h3 h4 h5 h6 h7
        rw [h1, Pi.sub_apply, h2, h3]
        have hm' : sobolevVal (u m) z = (lam m) ^ ((d : ℝ) * q⁻¹.toReal - (k : ℝ)) * bumpAt (y m) (lam m) z := by
          change ((lam m ^ ((d : ℝ) * q⁻¹.toReal - (k : ℝ)) •
            sobolevVal (ofSmooth d k q (bumpAt_contDiff (y m) (lam m))
              (bumpAt_hasCompactSupport (y m) (hlam_pos m)))) : Lp ℝ q _) z = _
          rw [h4, Pi.smul_apply, smul_eq_mul, h6]
        have hn' : sobolevVal (u n) z = (lam n) ^ ((d : ℝ) * q⁻¹.toReal - (k : ℝ)) * bumpAt (y n) (lam n) z := by
          change ((lam n ^ ((d : ℝ) * q⁻¹.toReal - (k : ℝ)) •
            sobolevVal (ofSmooth d k q (bumpAt_contDiff (y n) (lam n))
              (bumpAt_hasCompactSupport (y n) (hlam_pos n)))) : Lp ℝ q _) z = _
          rw [h5, Pi.smul_apply, smul_eq_mul, h7]
        rw [hm', hn']; ring
      filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae hae_all] with z hz hEq
      rw [hEq, hdisj z hz, mul_zero, mul_zero, sub_zero]
    have hw_min : min 1 ((Real.sqrt 2) ^ (β + r⁻¹.toReal)) ≤ (weight d (y m)) ^ (β + r⁻¹.toReal) := by
      by_cases hsign : 0 ≤ β + r⁻¹.toReal
      · exact (min_le_left _ _).trans (Real.one_le_rpow (one_le_weight d _) hsign)
      · push Not at hsign
        exact (min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos (weight_pos d _) (hwy_le m) hsign.le)
    have hlow_enn : ENNReal.ofReal c₀ ≤ eLpNorm (ι (u m) - ι (u n)) r (weightedMeasure d) := by
      calc ENNReal.ofReal c₀
          ≤ ENNReal.ofReal (c * (weight d (y m)) ^ (β + r⁻¹.toReal) *
              (lam m) ^ ((d : ℝ) * (q⁻¹.toReal - r⁻¹.toReal) - (k : ℝ))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hge1 : 1 ≤ (lam m) ^ ((d : ℝ) * (q⁻¹.toReal - r⁻¹.toReal) - (k : ℝ)) :=
              Real.one_le_rpow (hlam_ge1 m) (by linarith)
            have h1 : c₀ ≤ c * (weight d (y m)) ^ (β + r⁻¹.toReal) :=
              mul_le_mul_of_nonneg_left hw_min hc_pos.le
            nlinarith [hc₀_pos]
        _ = ENNReal.ofReal ((lam m) ^ ((d : ℝ) * q⁻¹.toReal - (k : ℝ))) *
              ENNReal.ofReal (c * (weight d (y m)) ^ (β + r⁻¹.toReal) * (lam m) ^ (-(d : ℝ) * r⁻¹.toReal)) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hlam_pos m).le _)]
            congr 1
            have h1 : (lam m) ^ ((d : ℝ) * q⁻¹.toReal - (k : ℝ)) * (lam m) ^ (-(d : ℝ) * r⁻¹.toReal) =
                (lam m) ^ ((d : ℝ) * (q⁻¹.toReal - r⁻¹.toReal) - (k : ℝ)) := by
              rw [← Real.rpow_add (hlam_pos m)]; congr 1; ring
            calc c * (weight d (y m)) ^ (β + r⁻¹.toReal) *
                  (lam m) ^ ((d : ℝ) * (q⁻¹.toReal - r⁻¹.toReal) - (k : ℝ))
                = c * (weight d (y m)) ^ (β + r⁻¹.toReal) *
                  ((lam m) ^ ((d : ℝ) * q⁻¹.toReal - (k : ℝ)) * (lam m) ^ (-(d : ℝ) * r⁻¹.toReal)) := by
                  rw [h1]
              _ = (lam m) ^ ((d : ℝ) * q⁻¹.toReal - (k : ℝ)) *
                  (c * (weight d (y m)) ^ (β + r⁻¹.toReal) * (lam m) ^ (-(d : ℝ) * r⁻¹.toReal)) := by ring
        _ ≤ ENNReal.ofReal ((lam m) ^ ((d : ℝ) * q⁻¹.toReal - (k : ℝ))) *
              eLpNorm (fun z => (weight d z) ^ β * bumpAt (y m) (lam m) z) r ((weightedMeasure d).restrict B) :=
            mul_le_mul_of_nonneg_left (hc (y m) (hlam_ge1 m)) bot_le
        _ = eLpNorm (fun z => (lam m) ^ ((d : ℝ) * q⁻¹.toReal - (k : ℝ)) *
              ((weight d z) ^ β * bumpAt (y m) (lam m) z)) r ((weightedMeasure d).restrict B) := by
            have hsm := eLpNorm_const_smul ((lam m) ^ ((d : ℝ) * q⁻¹.toReal - (k : ℝ)))
              (fun z => (weight d z) ^ β * bumpAt (y m) (lam m) z) r ((weightedMeasure d).restrict B)
            rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (hlam_pos m).le _)] at hsm
            exact hsm.symm
        _ = eLpNorm (ι (u m) - ι (u n)) r ((weightedMeasure d).restrict B) :=
            (eLpNorm_congr_ae hae_B).symm
        _ ≤ eLpNorm (ι (u m) - ι (u n)) r (weightedMeasure d) :=
            eLpNorm_mono_measure _ Measure.restrict_le_self
    rw [Lp.norm_def]
    have hto := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hlow_enn
    rwa [ENNReal.toReal_ofReal hc₀_pos.le] at hto

/-! ### Counterexample 3: Both pairings require k >= 1 (Rademacher functions on [0,1)^d) -/

lemma necessity_k_pos {d : ℕ} (hd : 1 ≤ d) {q r : ℝ≥0∞}
    [Fact (1 ≤ q)] [Fact (1 ≤ r)] (β : ℝ)
    {ι : WeightedSobolev d 0 q →L[ℝ] Lp ℝ r (weightedMeasure d)}
    (hι_comp : IsCompactOperator ι)
    (hι_ae : ∀ u, (ι u : Space d → ℝ) =ᵐ[weightedMeasure d] fun x => (weight d x) ^ β * sobolevVal u x) :
    False := by
  classical
  have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
  have hr1 : (1 : ℝ≥0∞) ≤ r := Fact.out
  let Q0 : Set (Space d) := unitCube d 0
  have hQ0_meas : MeasurableSet Q0 := measurableSet_unitCube d 0
  have hQ0_sub : Q0 ⊆ closedBall (0 : Space d) (Real.sqrt d) := by
    have h := unitCube_subset_closedBall d 0
    have hc0 : cubeCorner d 0 = 0 := by ext i; simp [cubeCorner]
    rwa [hc0] at h
  have hQ0_nu_lt : weightedMeasure d Q0 < ⊤ :=
    (measure_mono (hQ0_sub.trans (closedBall_subset_ball (lt_add_one (Real.sqrt d))))).trans_lt
      (weightedMeasure_ball_lt_top d 0 (Real.sqrt d + 1))
  let rad : ℕ → Space d → ℝ := fun n x =>
    if x ∈ Q0 then (if Even ⌊(2 : ℝ) ^ n * x ⟨0, hd⟩⌋ then (1 : ℝ) else -1) else 0
  have hrad_meas : ∀ n, Measurable (rad n) := fun n => by
    have h1 : Measurable (fun x : Space d => ⌊(2 : ℝ) ^ n * x ⟨0, hd⟩⌋) :=
      (measurable_const.mul (EuclideanSpace.proj (⟨0, hd⟩ : Fin d)).continuous.measurable).floor
    have h2 : MeasurableSet {x : Space d | Even ⌊(2 : ℝ) ^ n * x ⟨0, hd⟩⌋} :=
      (MeasurableSet.of_discrete (s := {z : ℤ | Even z})).preimage h1
    exact Measurable.ite hQ0_meas (Measurable.ite h2 measurable_const measurable_const) measurable_const
  let M : ℝ := (weightedMeasure d Q0).toReal ^ q⁻¹.toReal + 1
  have hrad_mem : ∀ n, MemLp (rad n) q (weightedMeasure d) ∧
      eLpNorm (rad n) q (weightedMeasure d) ≤ ENNReal.ofReal M := fun n => by
    have hsupp : Function.support (rad n) ⊆ Q0 := fun x hx => by
      by_contra hnot; exact hx (by simp [rad, hnot])
    have hbd : eLpNorm (rad n) q (weightedMeasure d) ≤ ENNReal.ofReal M := by
      rw [← eLpNorm_restrict_eq_of_support_subset hsupp]
      calc eLpNorm (rad n) q ((weightedMeasure d).restrict Q0)
          ≤ eLpNorm (fun _ : Space d => (1 : ℝ)) q ((weightedMeasure d).restrict Q0) := by
            refine eLpNorm_mono_enorm fun x => ?_
            dsimp only [rad]
            split_ifs <;> simp
        _ ≤ ENNReal.ofReal M := by
            by_cases h0 : (weightedMeasure d).restrict Q0 = 0
            · rw [h0]; simp
            · rw [eLpNorm_const _ (zero_lt_one.trans_le hq1).ne' h0, Measure.restrict_apply_univ]
              simp only [enorm_one, one_mul]
              have hq_inv : 1 / q.toReal = q⁻¹.toReal := by
                by_cases hq_top : q = ⊤
                · subst hq_top; simp
                · rw [one_div, ENNReal.toReal_inv]
              rw [hq_inv, ← ENNReal.ofReal_toReal hQ0_nu_lt.ne,
                ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
              exact ENNReal.ofReal_le_ofReal (by dsimp only [M]; linarith)
    exact ⟨⟨(hrad_meas n).aestronglyMeasurable, hbd.trans_lt ENNReal.ofReal_lt_top⟩, hbd⟩
  -- Lift each rad n directly into WeightedSobolev d 0 q
  let u : ℕ → WeightedSobolev d 0 q := fun n =>
    ⟨WithLp.toLp ⊤ (fun _ : JetIdx d 0 => (hrad_mem n).1.toLp (rad n)), by
      intro m α ψ _ _
      cases m with
      | mk mv hm =>
          cases mv with
          | zero => simp [partialDeriv]
          | succ _ => omega⟩
  have hu_norm : ∀ n, ‖u n‖ ≤ M := fun n => by
    change ‖(u n).1‖ ≤ M
    rw [PiLp.norm_eq_ciSup]
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨i, rfl⟩
    change ‖(hrad_mem n).1.toLp (rad n)‖ ≤ M
    rw [Lp.norm_def, eLpNorm_congr_ae (hrad_mem n).1.coeFn_toLp]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hrad_mem n).2
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto
  let c_w : ℝ := min 1 ((Real.sqrt (1 + Real.sqrt d)) ^ β)
  have hc_w_pos : 0 < c_w := lt_min zero_lt_one (by positivity)
  let c₀ : ℝ := 2 * c_w * ((1 / 2 : ℝ) ^ r⁻¹.toReal)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  -- Volume of disagreement set {x ∈ Q0 | rad m x ≠ rad n x} is at least 1/2
  have hdisagree_vol : ∀ m n : ℕ, m < n →
      ENNReal.ofReal (1 / 2) ≤ volume {x ∈ Q0 | rad m x ≠ rad n x} := by
    intro m n hlt
    let N : ℕ := 2 ^ (n - 1)
    have h2n : (2 : ℝ) ^ n = 2 * (N : ℝ) := by
      have hnat : 2 ^ n = 2 * N := by
        dsimp only [N]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      exact_mod_cast hnat
    let pick : Fin N → ℕ := fun k =>
      if Even ((2 * k.1) / 2 ^ (n - m)) then 2 * k.1 + 1 else 2 * k.1
    let I_1d : Fin N → Set ℝ := fun k =>
      Ico ((pick k : ℝ) / (2 : ℝ) ^ n) (((pick k : ℝ) + 1) / (2 : ℝ) ^ n)
    let box : Fin N → Set (Space d) := fun k =>
      {x : Space d | x ⟨0, hd⟩ ∈ I_1d k ∧ ∀ i : Fin d, i ≠ ⟨0, hd⟩ → (0 : ℝ) ≤ x i ∧ x i < 1}
    have hbox_sub : ∀ k : Fin N, box k ⊆ {x ∈ Q0 | rad m x ≠ rad n x} := by
      intro k x hx
      have hpk_lt : pick k < 2 ^ n := by
        dsimp only [pick]
        have hk : k.1 < 2 ^ (n - 1) := k.2
        have h2 : 2 * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        split_ifs <;> omega
      have hx0_lo : (0 : ℝ) ≤ x ⟨0, hd⟩ := le_trans (by positivity) hx.1.1
      have hx0_hi : x ⟨0, hd⟩ < 1 := lt_of_lt_of_le hx.1.2 (by
        rw [div_le_one (by positivity)]
        have : pick k + 1 ≤ 2 ^ n := hpk_lt
        exact_mod_cast this)
      have hxQ : x ∈ Q0 := fun i => by
        by_cases hi : i = ⟨0, hd⟩
        · subst hi; simpa [Q0] using ⟨hx0_lo, hx0_hi⟩
        · simpa [Q0] using hx.2 i hi
      refine ⟨hxQ, ?_⟩
      have hfl_n : ⌊(2 : ℝ) ^ n * x ⟨0, hd⟩⌋ = (pick k : ℤ) := by
        refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
        · have := (div_le_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp hx.1.1
          simpa using this
        · have := (lt_div_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp hx.1.2
          simpa using this
      have hfl_m : ⌊(2 : ℝ) ^ m * x ⟨0, hd⟩⌋ = ((2 * k.1) / 2 ^ (n - m) : ℕ) := by
        have hpow_split : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le]
        have hq_div : pick k / 2 ^ (n - m) = (2 * k.1) / 2 ^ (n - m) := by
          have h2div : 2 ∣ 2 ^ (n - m) := dvd_pow_self 2 (by omega)
          obtain ⟨t, ht⟩ := h2div
          dsimp only [pick]
          split_ifs
          · rw [ht, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
            have h1 : (2 * k.1 + 1) / 2 = k.1 := by omega
            have h2 : (2 * k.1) / 2 = k.1 := by omega
            rw [h1, h2]
          · rfl
        set qm : ℕ := (2 * k.1) / 2 ^ (n - m)
        have hqm_le : qm * 2 ^ (n - m) ≤ pick k := by
          rw [← hq_div]; exact Nat.div_mul_le_self _ _
        have hqm_lt : pick k + 1 ≤ (qm + 1) * 2 ^ (n - m) := by
          have : pick k < (qm + 1) * 2 ^ (n - m) := by
            rw [← hq_div, add_mul, one_mul]
            have := Nat.div_add_mod (pick k) (2 ^ (n - m))
            have := Nat.mod_lt (pick k) (by positivity : 0 < 2 ^ (n - m))
            linarith
          omega
        refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
        · have h1 : (qm : ℝ) * (2 : ℝ) ^ (n - m) ≤ (pick k : ℝ) := by exact_mod_cast hqm_le
          have h2 : (pick k : ℝ) ≤ (2 : ℝ) ^ n * x ⟨0, hd⟩ :=
            (div_le_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp hx.1.1
          rw [hpow_split] at h2
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - m) := by positivity
          have : (qm : ℝ) * (2 : ℝ) ^ (n - m) ≤ ((2 : ℝ) ^ m * x ⟨0, hd⟩) * (2 : ℝ) ^ (n - m) := by
            linarith
          exact le_of_mul_le_mul_right this hpos
        · have h1 : (pick k : ℝ) + 1 ≤ ((qm : ℝ) + 1) * (2 : ℝ) ^ (n - m) := by exact_mod_cast hqm_lt
          have h2 : (2 : ℝ) ^ n * x ⟨0, hd⟩ < (pick k : ℝ) + 1 :=
            (lt_div_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp hx.1.2
          rw [hpow_split] at h2
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - m) := by positivity
          have : ((2 : ℝ) ^ m * x ⟨0, hd⟩) * (2 : ℝ) ^ (n - m) < ((qm : ℝ) + 1) * (2 : ℝ) ^ (n - m) := by
            linarith
          exact lt_of_mul_lt_mul_right this hpos.le
      simp only [rad, if_pos hxQ, hfl_m, hfl_n]
      have hpar : Even ((2 * k.1 / 2 ^ (n - m) : ℕ) : ℤ) ↔ ¬ Even (pick k : ℤ) := by
        rw [Int.even_coe_nat, Int.even_coe_nat]
        dsimp only [pick]
        split_ifs with he
        · simp [he]
        · simp [he]
      by_cases he : Even ((2 * k.1 / 2 ^ (n - m) : ℕ) : ℤ)
      · rw [if_pos he, if_neg (hpar.mp he)]; norm_num
      · rw [if_neg he, if_pos (not_not.mp (mt hpar.mpr he))]; norm_num
    have hbox_disj : Pairwise (Function.onFun Disjoint box) := fun k₁ k₂ hne => by
      refine Set.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
      have hlt : ∀ a b : Fin N, a.1 < b.1 → pick a + 1 ≤ pick b := fun a b hab => by
        dsimp only [pick]; split_ifs <;> omega
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
      · have hle : ((pick k₁ : ℝ) + 1) / (2 : ℝ) ^ n ≤ (pick k₂ : ℝ) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt k₁ k₂ h1) (by positivity)
        linarith [hx₁.1.2, hx₂.1.1]
      · have hle : ((pick k₂ : ℝ) + 1) / (2 : ℝ) ^ n ≤ (pick k₁ : ℝ) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt k₂ k₁ h2) (by positivity)
        linarith [hx₂.1.2, hx₁.1.1]
    have hbox_meas : ∀ k : Fin N, MeasurableSet (box k) := fun k => by
      have hEq : box k = ((fun x : Space d => x ⟨0, hd⟩) ⁻¹' I_1d k) ∩
          ⋂ i : {i : Fin d // i ≠ ⟨0, hd⟩}, (fun x : Space d => x i.1) ⁻¹' Ico (0 : ℝ) 1 := by
        ext x; simp [box, mem_Ico]
      rw [hEq]
      exact (measurableSet_Ico.preimage (EuclideanSpace.proj (⟨0, hd⟩ : Fin d)).continuous.measurable).inter
        (MeasurableSet.iInter fun (i : {i : Fin d // i ≠ ⟨0, hd⟩}) =>
          measurableSet_Ico.preimage (EuclideanSpace.proj i.1).continuous.measurable)
    have hbox_vol : ∀ k : Fin N, volume (box k) = ENNReal.ofReal (1 / (2 : ℝ) ^ n) := fun k => by
      have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
      let S_pi : Set (Fin d → ℝ) := Set.univ.pi fun i : Fin d =>
        if i = ⟨0, hd⟩ then I_1d k else Ico (0 : ℝ) 1
      have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' S_pi = box k := by
        ext x
        simp only [mem_preimage, S_pi, Set.mem_univ_pi, box]
        constructor
        · intro h
          refine ⟨by simpa using h ⟨0, hd⟩, fun i hi => by simpa [hi] using h i⟩
        · intro ⟨h0, hrest⟩ i
          by_cases hi : i = ⟨0, hd⟩
          · subst hi; simpa using h0
          · simpa [hi] using hrest i hi
      rw [← hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun i => by split_ifs <;> exact measurableSet_Ico).nullMeasurableSet]
      have hpi : volume S_pi = ∏ i : Fin d, volume (if i = ⟨0, hd⟩ then I_1d k else Ico (0 : ℝ) 1) := by
        dsimp only [S_pi]
        exact Measure.pi_pi (fun _ : Fin d => (volume : Measure ℝ)) _
      rw [hpi]
      have hprod : ∏ i : Fin d, volume (if i = ⟨0, hd⟩ then I_1d k else Ico (0 : ℝ) 1) =
          volume (I_1d k) := by
        rw [Finset.prod_eq_single ⟨0, hd⟩]
        · simp
        · intro i _ hi; simp [hi, Real.volume_Ico]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hprod, Real.volume_Ico]
      congr 1; field_simp; ring
    calc ENNReal.ofReal (1 / 2)
        = (N : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ n) := by
          rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), h2n]
          congr 1
          have hN_pos : (0 : ℝ) < N := by dsimp only [N]; positivity
          field_simp [hN_pos.ne']
      _ = ∑ k : Fin N, volume (box k) := by simp [hbox_vol]
      _ = volume (⋃ k : Fin N, box k) :=
          (tsum_fintype _).symm.trans (measure_iUnion hbox_disj hbox_meas).symm
      _ ≤ volume {x ∈ Q0 | rad m x ≠ rad n x} := measure_mono (iUnion_subset hbox_sub)
  refine not_isCompactOperator_of_separated_seq hι_comp (by positivity : 0 < M) hc₀_pos hu_norm
    (fun m n hne => ?_)
  wlog hlt : m < n generalizing m n
  · rw [norm_sub_rev]; exact this n m hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  let S : Set (Space d) := {x ∈ Q0 | rad m x ≠ rad n x}
  have hS_meas : MeasurableSet S := hQ0_meas.inter
    (measurableSet_eq_fun (hrad_meas m) (hrad_meas n)).compl
  have hS_nu : ENNReal.ofReal (1 / 2) ≤ weightedMeasure d S :=
    (hdisagree_vol m n hlt).trans (volume_le_weightedMeasure d S)
  have hne0 : (weightedMeasure d).restrict S ≠ 0 := by
    intro h0
    have hpos : 0 < weightedMeasure d S :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hS_nu
    have hzero : weightedMeasure d S = 0 := by
      simpa [Measure.restrict_apply_univ] using congrArg (fun μ : Measure (Space d) => μ univ) h0
    exact hpos.ne' hzero
  have hae_S : ∀ᵐ x ∂((weightedMeasure d).restrict S),
      ‖(2 * c_w : ℝ)‖ₑ ≤ ‖((ι (u m) - ι (u n) : Lp ℝ r (weightedMeasure d)) : Space d → ℝ) x‖ₑ := by
    have hae_all : ((ι (u m) - ι (u n) : Lp ℝ r (weightedMeasure d)) : Space d → ℝ) =ᵐ[weightedMeasure d]
        fun x => (weight d x) ^ β * (rad m x - rad n x) := by
      filter_upwards [Lp.coeFn_sub (ι (u m)) (ι (u n)), hι_ae (u m), hι_ae (u n),
        (hrad_mem m).1.coeFn_toLp, (hrad_mem n).1.coeFn_toLp] with x h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3]
      change (weight d x) ^ β * ((hrad_mem m).1.toLp (rad m) x) -
        (weight d x) ^ β * ((hrad_mem n).1.toLp (rad n) x) = _
      rw [h4, h5]; ring
    filter_upwards [ae_restrict_mem hS_meas, ae_restrict_of_ae hae_all] with x hx hEq
    rw [hEq, ← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (by positivity), norm_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (weight_pos d x).le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff : ‖rad m x - rad n x‖ = 2 := by
      have hxQ : x ∈ Q0 := hx.1
      have hne_val : rad m x ≠ rad n x := hx.2
      dsimp only [rad] at hne_val ⊢
      rw [if_pos hxQ] at hne_val ⊢
      split_ifs at hne_val ⊢
      · exact absurd rfl hne_val
      · norm_num
      · norm_num
      · exact absurd rfl hne_val
    have hw_ge : c_w ≤ (weight d x) ^ β := by
      have hw_le : weight d x ≤ Real.sqrt (1 + Real.sqrt d) :=
        Real.sqrt_le_sqrt (by linarith [mem_closedBall_zero_iff.mp (hQ0_sub hx.1)])
      by_cases hβ : 0 ≤ β
      · exact (min_le_left _ _).trans (Real.one_le_rpow (one_le_weight d x) hβ)
      · push Not at hβ
        exact (min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos (weight_pos d x) hw_le hβ.le)
    rw [hdiff]; linarith
  have hlow_enn : ENNReal.ofReal c₀ ≤ eLpNorm (ι (u m) - ι (u n)) r (weightedMeasure d) := by
    calc ENNReal.ofReal c₀
        = ENNReal.ofReal (2 * c_w) * (ENNReal.ofReal (1 / 2)) ^ r⁻¹.toReal := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (2 * c_w) * (weightedMeasure d S) ^ (1 / r.toReal) := by
          have hr_inv : 1 / r.toReal = r⁻¹.toReal := by
            by_cases hr_top : r = ⊤
            · subst hr_top; simp
            · rw [one_div, ENNReal.toReal_inv]
          rw [hr_inv]
          exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hS_nu ENNReal.toReal_nonneg) bot_le
      _ = eLpNorm (fun _ : Space d => (2 * c_w : ℝ)) r ((weightedMeasure d).restrict S) := by
          rw [eLpNorm_const _ (zero_lt_one.trans_le hr1).ne' hne0, Measure.restrict_apply_univ,
            ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
      _ ≤ eLpNorm (ι (u m) - ι (u n)) r ((weightedMeasure d).restrict S) :=
          eLpNorm_mono_enorm_ae hae_S
      _ ≤ eLpNorm (ι (u m) - ι (u n)) r (weightedMeasure d) :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
  rw [Lp.norm_def]
  have hto := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hlow_enn
  rwa [ENNReal.toReal_ofReal hc₀_pos.le] at hto

/-! ### Counterexample 4: Dist pairing requires 1/r - 1/q < 1 / (2d + 1) -/

lemma partialDeriv_finset_sum {d : ℕ} {ι : Type*} (n : ℕ) (α : Fin n → Fin d)
    (s : Finset ι) (g : ι → Space d → ℝ) (hg : ∀ j ∈ s, ContDiff ℝ ∞ (g j)) (z : Space d) :
    partialDeriv d n α (fun y => ∑ j ∈ s, g j y) z = ∑ j ∈ s, partialDeriv d n α (g j) z := by
  induction n generalizing z with
  | zero => simp [partialDeriv]
  | succ n ihn =>
      have hfn : partialDeriv d n (fun l => α l.succ) (fun y => ∑ j ∈ s, g j y) =
          fun y => ∑ j ∈ s, partialDeriv d n (fun l => α l.succ) (g j) y := by
        funext y; exact ihn (fun l => α l.succ) y
      change fderiv ℝ (partialDeriv d n (fun l => α l.succ) (fun y => ∑ j ∈ s, g j y)) z
          (EuclideanSpace.single (α 0) 1) =
        ∑ j ∈ s, fderiv ℝ (partialDeriv d n (fun l => α l.succ) (g j)) z
          (EuclideanSpace.single (α 0) 1)
      rw [hfn, fderiv_fun_sum fun j hj =>
        ((partialDeriv_contDiff n _ (hg j hj)).differentiable (by simp)).differentiableAt]
      simp

lemma partialDeriv_const_mul {d : ℕ} (n : ℕ) (α : Fin n → Fin d)
    (c : ℝ) {g : Space d → ℝ} (hg : ContDiff ℝ ∞ g) (z : Space d) :
    partialDeriv d n α (fun y => c * g y) z = c * partialDeriv d n α g z := by
  induction n generalizing z with
  | zero => simp [partialDeriv]
  | succ n ihn =>
      have hfn : partialDeriv d n (fun l => α l.succ) (fun y => c * g y) =
          fun y => c * partialDeriv d n (fun l => α l.succ) g y := by
        funext y; exact ihn (fun l => α l.succ) y
      change fderiv ℝ (partialDeriv d n (fun l => α l.succ) (fun y => c * g y)) z
          (EuclideanSpace.single (α 0) 1) =
        c * fderiv ℝ (partialDeriv d n (fun l => α l.succ) g) z
          (EuclideanSpace.single (α 0) 1)
      rw [hfn, fderiv_const_mul
        ((partialDeriv_contDiff n _ hg).differentiable (by simp)).differentiableAt]
      simp

def distGapCenter (d : ℕ) (j : Fin d → ℤ) : Space d := (2 : ℝ) • cubeCorner d j

noncomputable def distGapBox (d M : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) (2 ^ M : ℤ)

noncomputable def distGapShell (d m : ℕ) : Finset (Fin d → ℤ) := distGapBox d (m + 1) \ distGapBox d m

noncomputable def distGapCoeff (d : ℕ) (q : ℝ≥0∞) (j : Fin d → ℤ) : ℝ :=
  (1 + ‖distGapCenter d j‖) ^ (-((d : ℝ) + 1 / 2) * q⁻¹.toReal)

noncomputable def distGapSum (d k : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (M : ℕ) : WeightedSobolev d k q :=
  ∑ j ∈ distGapBox d M, distGapCoeff d q j •
    ofSmooth d k q (bumpAt_contDiff (distGapCenter d j) 1)
      (bumpAt_hasCompactSupport (distGapCenter d j) zero_lt_one)

lemma distGapCenter_disjoint {d : ℕ} {j₁ j₂ : Fin d → ℤ} (hne : j₁ ≠ j₂) :
    Disjoint (closedBall (distGapCenter d j₁) (1 / (2 * 1)))
      (closedBall (distGapCenter d j₂) (1 / (2 * 1))) := by
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ => ?_
  rw [mem_closedBall, dist_eq_norm] at hz₁ hz₂
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, j₁ i ≠ j₂ i := Function.ne_iff.mp hne
  have hdist : 2 ≤ ‖distGapCenter d j₁ - distGapCenter d j₂‖ := by
    have h1 : 2 * |(j₁ i₀ : ℝ) - (j₂ i₀ : ℝ)| ≤ ‖distGapCenter d j₁ - distGapCenter d j₂‖ := by
      have := PiLp.norm_apply_le (distGapCenter d j₁ - distGapCenter d j₂) i₀
      have hcoord : ‖(distGapCenter d j₁ - distGapCenter d j₂) i₀‖ = 2 * |(j₁ i₀ : ℝ) - (j₂ i₀ : ℝ)| := by
        change |2 * (j₁ i₀ : ℝ) - 2 * (j₂ i₀ : ℝ)| = _
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rwa [hcoord] at this
    have h2 : (1 : ℝ) ≤ |(j₁ i₀ : ℝ) - (j₂ i₀ : ℝ)| := by
      have : (1 : ℤ) ≤ |j₁ i₀ - j₂ i₀| := Int.one_le_abs (sub_ne_zero.mpr hi₀)
      exact_mod_cast this
    linarith
  have htri : ‖distGapCenter d j₁ - distGapCenter d j₂‖ ≤
      ‖z - distGapCenter d j₁‖ + ‖z - distGapCenter d j₂‖ := by
    have hEq : distGapCenter d j₁ - distGapCenter d j₂ =
        (z - distGapCenter d j₂) - (z - distGapCenter d j₁) := by abel
    rw [hEq]; exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  linarith

lemma distGapBox_card (d M : ℕ) : (distGapBox d M).card = (2 ^ M) ^ d := by
  dsimp only [distGapBox]
  rw [Fintype.card_piFinset]
  have h1 : (Finset.Ico (0 : ℤ) (2 ^ M : ℤ)).card = 2 ^ M := by
    rw [Int.card_Ico, sub_zero, show (2 : ℤ) ^ M = ((2 ^ M : ℕ) : ℤ) by push_cast; rfl,
      Int.toNat_natCast]
  simp [h1]

lemma distGapBox_subset_succ (d m : ℕ) : distGapBox d m ⊆ distGapBox d (m + 1) := by
  intro j hj
  rw [distGapBox, Fintype.mem_piFinset] at hj ⊢
  intro i
  have hi := Finset.mem_Ico.mp (hj i)
  refine Finset.mem_Ico.mpr ⟨hi.1, lt_of_lt_of_le hi.2 ?_⟩
  exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)

lemma distGapShell_card (d m : ℕ) : (2 ^ d - 1) * (2 ^ d) ^ m = (distGapShell d m).card := by
  dsimp only [distGapShell]
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (distGapBox_subset_succ d m),
    distGapBox_card d (m + 1), distGapBox_card d m]
  have h1 : (2 ^ (m + 1)) ^ d = 2 ^ d * (2 ^ d) ^ m := by
    rw [pow_succ', mul_pow, ← pow_mul, mul_comm m d, pow_mul]
  have h2 : (2 ^ m) ^ d = (2 ^ d) ^ m := by rw [← pow_mul, mul_comm m d, pow_mul]
  rw [h1, h2, Nat.sub_mul, one_mul]

lemma distGapShell_norm_hi {d : ℕ} (m : ℕ) {j : Fin d → ℤ} (hj : j ∈ distGapShell d m) :
    1 + ‖distGapCenter d j‖ ≤ (1 + 4 * Real.sqrt d) * (2 : ℝ) ^ m := by
  have hj1 : j ∈ distGapBox d (m + 1) := (Finset.mem_sdiff.mp hj).1
  rw [distGapBox, Fintype.mem_piFinset] at hj1
  have hsq : ‖distGapCenter d j‖ ^ 2 ≤ (4 * Real.sqrt d * (2 : ℝ) ^ m) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖(distGapCenter d j) i‖ ^ 2
        ≤ ∑ _i : Fin d, (4 * (2 : ℝ) ^ m) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi := Finset.mem_Ico.mp (hj1 i)
          have hi0 : (0 : ℝ) ≤ (j i : ℝ) := by exact_mod_cast hi.1
          have hi2 : (j i : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
            have : j i ≤ (2 : ℤ) ^ (m + 1) := hi.2.le
            exact_mod_cast this
          have hnorm : ‖(distGapCenter d j) i‖ ≤ 4 * (2 : ℝ) ^ m := by
            change |2 * (j i : ℝ)| ≤ 4 * (2 : ℝ) ^ m
            rw [abs_of_nonneg (by positivity)]
            rw [pow_succ'] at hi2
            linarith
          nlinarith [norm_nonneg ((distGapCenter d j) i)]
      _ = (d : ℝ) * (4 * (2 : ℝ) ^ m) ^ 2 := by simp
      _ = (4 * Real.sqrt d * (2 : ℝ) ^ m) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
  have hnorm : ‖distGapCenter d j‖ ≤ 4 * Real.sqrt d * (2 : ℝ) ^ m := by
    calc ‖distGapCenter d j‖ = Real.sqrt (‖distGapCenter d j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((4 * Real.sqrt d * (2 : ℝ) ^ m) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 4 * Real.sqrt d * (2 : ℝ) ^ m := Real.sqrt_sq (by positivity)
  have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  nlinarith

lemma distGapShell_norm_lo {d : ℕ} (m : ℕ) {j : Fin d → ℤ} (hj : j ∈ distGapShell d m) :
    (2 : ℝ) ^ m ≤ 1 + ‖distGapCenter d j‖ := by
  have hj_not : j ∉ distGapBox d m := (Finset.mem_sdiff.mp hj).2
  have hj1 : j ∈ distGapBox d (m + 1) := (Finset.mem_sdiff.mp hj).1
  rw [distGapBox, Fintype.mem_piFinset] at hj_not hj1
  push Not at hj_not
  obtain ⟨i₀, hi₀⟩ := hj_not
  have hi0_lo : (0 : ℤ) ≤ j i₀ := (Finset.mem_Ico.mp (hj1 i₀)).1
  have hi0_ge : (2 : ℤ) ^ m ≤ j i₀ := by
    rw [Finset.mem_Ico] at hi₀; omega
  have hnorm : (2 : ℝ) ^ m ≤ ‖distGapCenter d j‖ := by
    have h1 : ‖(distGapCenter d j) i₀‖ ≤ ‖distGapCenter d j‖ := PiLp.norm_apply_le _ i₀
    have h2 : (2 : ℝ) ^ m ≤ ‖(distGapCenter d j) i₀‖ := by
      change (2 : ℝ) ^ m ≤ |2 * (j i₀ : ℝ)|
      have h3 : (2 : ℝ) ^ m ≤ (j i₀ : ℝ) := by exact_mod_cast hi0_ge
      rw [abs_of_nonneg (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity])]
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
    exact h2.trans h1
  linarith

lemma distGapSum_norm_le {d k : ℕ} (hd : 1 ≤ d) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ∃ C_u > 0, ∀ M : ℕ, ‖distGapSum d k q M‖ ≤ C_u * ((M : ℝ) + 1) ^ q⁻¹.toReal := by
  have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_bound_partialDeriv (k := k) (unitBump d).contDiff (unitBump d).hasCompactSupport
  set ωd : ℝ := (volume (ball (0 : Space d) 1)).toReal
  have hωd_pos : 0 < ωd := ENNReal.toReal_pos (measure_ball_pos volume (0 : Space d) zero_lt_one).ne'
    measure_ball_lt_top.ne
  let C_u : ℝ := (M₀ + 1) * (Real.sqrt 2 * (1 / 2 : ℝ) ^ d * ωd) ^ q⁻¹.toReal *
    (((2 : ℝ) ^ d + 1) ^ q⁻¹.toReal)
  refine ⟨C_u, by positivity, fun M => ?_⟩
  have hcoeff_pos : ∀ j, 0 < distGapCoeff d q j := fun j =>
    Real.rpow_pos_of_pos (by linarith [norm_nonneg (distGapCenter d j)]) _
  let fM : Space d → ℝ := fun z => ∑ j ∈ distGapBox d M, distGapCoeff d q j * bumpAt (distGapCenter d j) 1 z
  have hfM_cd : ContDiff ℝ ∞ fM := ContDiff.sum fun j _ =>
    contDiff_const.mul (bumpAt_contDiff (distGapCenter d j) 1)
  have hfM_cs : HasCompactSupport fM := by
    have heq : (∑ j ∈ distGapBox d M, fun z => distGapCoeff d q j * bumpAt (distGapCenter d j) 1 z) = fM := by
      funext z; simp [fM]
    rw [← heq]
    exact HasCompactSupport.finset_sum fun j _ =>
      (bumpAt_hasCompactSupport (distGapCenter d j) zero_lt_one).mul_left
  have hu_eq : distGapSum d k q M = ofSmooth d k q hfM_cd hfM_cs := by
    apply Subtype.ext
    ext i
    have hL : ∀ (s : Finset (Fin d → ℤ)),
        ((sobolevDeriv (∑ j ∈ s, distGapCoeff d q j • ofSmooth d k q
            (bumpAt_contDiff (distGapCenter d j) 1)
            (bumpAt_hasCompactSupport (distGapCenter d j) zero_lt_one)) i.1 i.2 :
            Lp ℝ q (weightedMeasure d)) : Space d → ℝ) =ᵐ[weightedMeasure d]
          fun z => ∑ j ∈ s, distGapCoeff d q j * partialDeriv d i.1.1 i.2 (bumpAt (distGapCenter d j) 1) z := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simp only [Finset.sum_empty]
          change ((0 : Lp ℝ q (weightedMeasure d)) : Space d → ℝ) =ᵐ[weightedMeasure d] 0
          exact Lp.coeFn_zero ℝ q (weightedMeasure d)
      | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          have hadd : sobolevDeriv (distGapCoeff d q a • ofSmooth d k q
              (bumpAt_contDiff (distGapCenter d a) 1)
              (bumpAt_hasCompactSupport (distGapCenter d a) zero_lt_one) +
              ∑ j ∈ s, distGapCoeff d q j • ofSmooth d k q
              (bumpAt_contDiff (distGapCenter d j) 1)
              (bumpAt_hasCompactSupport (distGapCenter d j) zero_lt_one)) i.1 i.2 =
            distGapCoeff d q a • sobolevDeriv (ofSmooth d k q
              (bumpAt_contDiff (distGapCenter d a) 1)
              (bumpAt_hasCompactSupport (distGapCenter d a) zero_lt_one)) i.1 i.2 +
            sobolevDeriv (∑ j ∈ s, distGapCoeff d q j • ofSmooth d k q
              (bumpAt_contDiff (distGapCenter d j) 1)
              (bumpAt_hasCompactSupport (distGapCenter d j) zero_lt_one)) i.1 i.2 := rfl
          rw [hadd]
          filter_upwards [Lp.coeFn_add
              (distGapCoeff d q a • sobolevDeriv (ofSmooth d k q
                (bumpAt_contDiff (distGapCenter d a) 1)
                (bumpAt_hasCompactSupport (distGapCenter d a) zero_lt_one)) i.1 i.2)
              (sobolevDeriv (∑ j ∈ s, distGapCoeff d q j • ofSmooth d k q
                (bumpAt_contDiff (distGapCenter d j) 1)
                (bumpAt_hasCompactSupport (distGapCenter d j) zero_lt_one)) i.1 i.2),
            Lp.coeFn_smul (distGapCoeff d q a) (sobolevDeriv (ofSmooth d k q
              (bumpAt_contDiff (distGapCenter d a) 1)
              (bumpAt_hasCompactSupport (distGapCenter d a) zero_lt_one)) i.1 i.2),
            ofSmooth_deriv_ae (d := d) (k := k) (q := q)
              (bumpAt_contDiff (distGapCenter d a) 1)
              (bumpAt_hasCompactSupport (distGapCenter d a) zero_lt_one) i.1 i.2, ih]
            with z h1 h2 h3 h4
          rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
    filter_upwards [hL (distGapBox d M), ofSmooth_deriv_ae (d := d) (k := k) (q := q) hfM_cd hfM_cs i.1 i.2]
      with z h1 h2
    change (sobolevDeriv (distGapSum d k q M) i.1 i.2 : Space d → ℝ) z =
      (sobolevDeriv (ofSmooth d k q hfM_cd hfM_cs) i.1 i.2 : Space d → ℝ) z
    dsimp only [distGapSum]
    rw [h1, h2, partialDeriv_finset_sum i.1.1 i.2 (distGapBox d M)
      (fun j y => distGapCoeff d q j * bumpAt (distGapCenter d j) 1 y)
      (fun j _ => contDiff_const.mul (bumpAt_contDiff (distGapCenter d j) 1)) z]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (partialDeriv_const_mul i.1.1 i.2 (distGapCoeff d q j) (bumpAt_contDiff (distGapCenter d j) 1) z).symm
  rw [hu_eq]
  change ‖(ofSmooth d k q hfM_cd hfM_cs).1‖ ≤ _
  rw [PiLp.norm_eq_ciSup]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨i, rfl⟩
  dsimp only
  change ‖sobolevDeriv (ofSmooth d k q hfM_cd hfM_cs) i.1 i.2‖ ≤ _
  rw [Lp.norm_def, eLpNorm_congr_ae (ofSmooth_deriv_ae hfM_cd hfM_cs i.1 i.2)]
  have hpd_fM : ∀ z, partialDeriv d i.1.1 i.2 fM z =
      ∑ j ∈ distGapBox d M, distGapCoeff d q j * partialDeriv d i.1.1 i.2 (bumpAt (distGapCenter d j) 1) z := fun z => by
    rw [partialDeriv_finset_sum i.1.1 i.2 (distGapBox d M)
      (fun j w => distGapCoeff d q j * bumpAt (distGapCenter d j) 1 w)
      (fun j _ => contDiff_const.mul (bumpAt_contDiff (distGapCenter d j) 1)) z]
    exact Finset.sum_congr rfl fun j _ =>
      partialDeriv_const_mul i.1.1 i.2 (distGapCoeff d q j) (bumpAt_contDiff (distGapCenter d j) 1) z
  by_cases hq_top : q = ⊤
  · subst hq_top
    have hpt : ∀ z, ‖partialDeriv d i.1.1 i.2 fM z‖ₑ ≤ ENNReal.ofReal (M₀ + 1) := fun z => by
      rw [hpd_fM z]
      by_cases hex : ∃ j ∈ distGapBox d M, z ∈ closedBall (distGapCenter d j) (1 / (2 * 1))
      · obtain ⟨j₀, hj₀, hz₀⟩ := hex
        have hsum_eq : ∑ j ∈ distGapBox d M, distGapCoeff d ⊤ j *
              partialDeriv d i.1.1 i.2 (bumpAt (distGapCenter d j) 1) z =
            distGapCoeff d ⊤ j₀ * partialDeriv d i.1.1 i.2 (bumpAt (distGapCenter d j₀) 1) z := by
          refine Finset.sum_eq_single j₀ (fun j _ hne => ?_) (fun h => absurd hj₀ h)
          have hnot : z ∉ closedBall (distGapCenter d j) (1 / (2 * 1)) :=
            Set.disjoint_left.mp (distGapCenter_disjoint hne.symm) hz₀
          have h0 : partialDeriv d i.1.1 i.2 (bumpAt (distGapCenter d j) 1) z = 0 := by
            by_contra hnz; exact hnot (tsupport_partialDeriv_bumpAt_subset (distGapCenter d j) zero_lt_one _ _ (subset_tsupport _ hnz))
          rw [h0, mul_zero]
        rw [hsum_eq, partialDeriv_bumpAt, one_pow, one_mul, ← ofReal_norm, norm_mul,
          Real.norm_of_nonneg (hcoeff_pos j₀).le, Real.norm_eq_abs]
        simp only [distGapCoeff, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, Real.rpow_zero, one_mul]
        exact ENNReal.ofReal_le_ofReal ((hM₀ i.1 i.2 _).trans (by linarith))
      · push Not at hex
        have hsum0 : ∑ j ∈ distGapBox d M, distGapCoeff d ⊤ j *
            partialDeriv d i.1.1 i.2 (bumpAt (distGapCenter d j) 1) z = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have h0 : partialDeriv d i.1.1 i.2 (bumpAt (distGapCenter d j) 1) z = 0 := by
              by_contra hnz
              exact hex j hj (tsupport_partialDeriv_bumpAt_subset (distGapCenter d j) zero_lt_one _ _ (subset_tsupport _ hnz))
            rw [h0, mul_zero]
        rw [hsum0]; simp
    have hle : eLpNorm (partialDeriv d i.1.1 i.2 fM) ⊤ (weightedMeasure d) ≤ ENNReal.ofReal (M₀ + 1) := by
      rw [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm]
      exact essSup_le_of_ae_le _ (Eventually.of_forall hpt)
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (by positivity)] at hto
    simpa [C_u] using hto
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hpt_pow : ∀ z, ‖partialDeriv d i.1.1 i.2 fM z‖ₑ ^ q.toReal ≤
        ∑ j ∈ distGapBox d M, (closedBall (distGapCenter d j) (1 / (2 * 1))).indicator
          (fun _ => ENNReal.ofReal ((distGapCoeff d q j * (M₀ + 1)) ^ q.toReal)) z := fun z => by
      rw [hpd_fM z]
      by_cases hex : ∃ j ∈ distGapBox d M, z ∈ closedBall (distGapCenter d j) (1 / (2 * 1))
      · obtain ⟨j₀, hj₀, hz₀⟩ := hex
        have hsum_eq : ∑ j ∈ distGapBox d M, distGapCoeff d q j *
              partialDeriv d i.1.1 i.2 (bumpAt (distGapCenter d j) 1) z =
            distGapCoeff d q j₀ * partialDeriv d i.1.1 i.2 (bumpAt (distGapCenter d j₀) 1) z := by
          refine Finset.sum_eq_single j₀ (fun j _ hne => ?_) (fun h => absurd hj₀ h)
          have hnot : z ∉ closedBall (distGapCenter d j) (1 / (2 * 1)) :=
            Set.disjoint_left.mp (distGapCenter_disjoint hne.symm) hz₀
          have h0 : partialDeriv d i.1.1 i.2 (bumpAt (distGapCenter d j) 1) z = 0 := by
            by_contra hnz; exact hnot (tsupport_partialDeriv_bumpAt_subset (distGapCenter d j) zero_lt_one _ _ (subset_tsupport _ hnz))
          rw [h0, mul_zero]
        rw [hsum_eq]
        have hle_j0 : ‖distGapCoeff d q j₀ * partialDeriv d i.1.1 i.2 (bumpAt (distGapCenter d j₀) 1) z‖ₑ ^ q.toReal ≤
            ENNReal.ofReal ((distGapCoeff d q j₀ * (M₀ + 1)) ^ q.toReal) := by
          rw [partialDeriv_bumpAt, one_pow, one_mul, ← ofReal_norm, norm_mul,
            Real.norm_of_nonneg (hcoeff_pos j₀).le, Real.norm_eq_abs,
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hcoeff_pos j₀).le (abs_nonneg _)) hq_pos.le]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (mul_nonneg (hcoeff_pos j₀).le (abs_nonneg _))
            (mul_le_mul_of_nonneg_left ((hM₀ i.1 i.2 _).trans (by linarith)) (hcoeff_pos j₀).le) hq_pos.le)
        calc ‖distGapCoeff d q j₀ * partialDeriv d i.1.1 i.2 (bumpAt (distGapCenter d j₀) 1) z‖ₑ ^ q.toReal
            ≤ (closedBall (distGapCenter d j₀) (1 / (2 * 1))).indicator
                (fun _ => ENNReal.ofReal ((distGapCoeff d q j₀ * (M₀ + 1)) ^ q.toReal)) z := by
              rwa [indicator_of_mem hz₀]
          _ ≤ ∑ j ∈ distGapBox d M, (closedBall (distGapCenter d j) (1 / (2 * 1))).indicator
                (fun _ => ENNReal.ofReal ((distGapCoeff d q j * (M₀ + 1)) ^ q.toReal)) z :=
              Finset.single_le_sum
                (f := fun j => (closedBall (distGapCenter d j) (1 / (2 * 1))).indicator
                  (fun _ => ENNReal.ofReal ((distGapCoeff d q j * (M₀ + 1)) ^ q.toReal)) z)
                (fun _ _ => bot_le) hj₀
      · push Not at hex
        have hsum0 : ∑ j ∈ distGapBox d M, distGapCoeff d q j *
            partialDeriv d i.1.1 i.2 (bumpAt (distGapCenter d j) 1) z = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have h0 : partialDeriv d i.1.1 i.2 (bumpAt (distGapCenter d j) 1) z = 0 := by
              by_contra hnz
              exact hex j hj (tsupport_partialDeriv_bumpAt_subset (distGapCenter d j) zero_lt_one _ _ (subset_tsupport _ hnz))
            rw [h0, mul_zero]
        rw [hsum0, enorm_zero, ENNReal.zero_rpow_of_pos hq_pos]
        exact bot_le
    have hterm_j : ∀ j : Fin d → ℤ,
        ENNReal.ofReal ((distGapCoeff d q j * (M₀ + 1)) ^ q.toReal) *
            weightedMeasure d (closedBall (distGapCenter d j) (1 / (2 * 1))) ≤
          ENNReal.ofReal ((M₀ + 1) ^ q.toReal * (Real.sqrt 2 * (1 / 2 : ℝ) ^ d * ωd)) *
            ENNReal.ofReal ((1 + ‖distGapCenter d j‖) ^ (-(d : ℝ))) := fun j => by
      have hB_nu : weightedMeasure d (closedBall (distGapCenter d j) (1 / (2 * 1))) ≤
          ENNReal.ofReal (Real.sqrt 2 * weight d (distGapCenter d j) * ((1 / 2 : ℝ) ^ d * ωd)) := by
        rw [weightedMeasure, withDensity_apply _ measurableSet_closedBall]
        calc ∫⁻ x in closedBall (distGapCenter d j) (1 / (2 * 1)), ENNReal.ofReal (weight d x) ∂volume
            ≤ ∫⁻ _ in closedBall (distGapCenter d j) (1 / (2 * 1)),
                ENNReal.ofReal (Real.sqrt 2 * weight d (distGapCenter d j)) ∂volume := by
              refine setLIntegral_mono_ae' measurableSet_closedBall (Eventually.of_forall fun x hx => ?_)
              have hdist : ‖x - distGapCenter d j‖ ≤ 1 := by
                have h1 : ‖x - distGapCenter d j‖ ≤ 1 / (2 * 1) := by simpa [mem_closedBall, dist_eq_norm] using hx
                linarith
              exact ENNReal.ofReal_le_ofReal (by
                simpa [show (1 : ℝ) + 1 = 2 by norm_num] using weight_le_of_dist_le zero_le_one hdist)
          _ = ENNReal.ofReal (Real.sqrt 2 * weight d (distGapCenter d j)) *
                volume (closedBall (distGapCenter d j) (1 / (2 * 1))) := by
              rw [setLIntegral_const]
          _ = ENNReal.ofReal (Real.sqrt 2 * weight d (distGapCenter d j) * ((1 / 2 : ℝ) ^ d * ωd)) := by
              rw [volume_closedBall_eq hd (distGapCenter d j) (by norm_num),
                ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg 2) (weight_pos d _).le)]
              congr 1; rw [mul_one]
      refine (mul_le_mul_of_nonneg_left hB_nu bot_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (hcoeff_pos j).le (by positivity)) _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h1x : 0 < 1 + ‖distGapCenter d j‖ := by linarith [norm_nonneg (distGapCenter d j)]
      have hc_q : (distGapCoeff d q j) ^ q.toReal * weight d (distGapCenter d j) =
          (1 + ‖distGapCenter d j‖) ^ (-(d : ℝ)) := by
        dsimp only [distGapCoeff]
        rw [weight, Real.sqrt_eq_rpow, ← Real.rpow_mul h1x.le, ← Real.rpow_add h1x]
        congr 1
        rw [ENNReal.toReal_inv]
        field_simp [hq_pos.ne']
        ring
      rw [Real.mul_rpow (hcoeff_pos j).le (by positivity), ← hc_q]
      ring
    have hbox_sum : ∀ N : ℕ, ∑ j ∈ distGapBox d N, (1 + ‖distGapCenter d j‖) ^ (-(d : ℝ)) ≤
        ((2 : ℝ) ^ d + 1) * ((N : ℝ) + 1) := by
      intro N
      induction N with
      | zero =>
          have h0 : distGapBox d 0 = {0} := by
            ext j; simp only [distGapBox, Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_singleton,
              pow_zero, funext_iff, Pi.zero_apply]
            constructor <;> intro h i
            · have := h i; omega
            · rw [h i]; omega
          rw [h0, Finset.sum_singleton]
          have hx0 : ‖distGapCenter d 0‖ = 0 := by rw [norm_eq_zero]; ext i; simp [distGapCenter, cubeCorner]
          rw [hx0, add_zero, Real.one_rpow]
          have : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
          simp only [Nat.cast_zero, zero_add, mul_one]
          linarith
      | succ N ih =>
          have hunion : distGapBox d (N + 1) = distGapBox d N ∪ distGapShell d N :=
            (Finset.union_sdiff_of_subset (distGapBox_subset_succ d N)).symm
          rw [hunion, Finset.sum_union (show Disjoint (distGapBox d N) (distGapShell d N) from Finset.disjoint_sdiff)]
          have hsh : ∑ j ∈ distGapShell d N, (1 + ‖distGapCenter d j‖) ^ (-(d : ℝ)) ≤ (2 : ℝ) ^ d := by
            calc ∑ j ∈ distGapShell d N, (1 + ‖distGapCenter d j‖) ^ (-(d : ℝ))
                ≤ ∑ _j ∈ distGapShell d N, ((2 : ℝ) ^ N) ^ (-(d : ℝ)) :=
                  Finset.sum_le_sum fun j hj => Real.rpow_le_rpow_of_nonpos (by positivity)
                    (distGapShell_norm_lo N hj) (neg_nonpos.mpr (Nat.cast_nonneg d))
              _ = ((distGapShell d N).card : ℝ) * ((2 : ℝ) ^ N) ^ (-(d : ℝ)) := by simp
              _ ≤ (((2 ^ (N + 1)) ^ d : ℕ) : ℝ) * ((2 : ℝ) ^ N) ^ (-(d : ℝ)) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  have hle : (distGapShell d N).card ≤ (distGapBox d (N + 1)).card :=
                    Finset.card_le_card Finset.sdiff_subset
                  rw [distGapBox_card] at hle; exact_mod_cast hle
              _ = (2 : ℝ) ^ d := by
                  push_cast
                  rw [pow_succ', mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ N) d,
                    mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]
          push_cast
          linarith
    have hlint : ∫⁻ z, ‖partialDeriv d i.1.1 i.2 fM z‖ₑ ^ q.toReal ∂(weightedMeasure d) ≤
        ENNReal.ofReal ((C_u * ((M : ℝ) + 1) ^ q⁻¹.toReal) ^ q.toReal) := by
      calc ∫⁻ z, ‖partialDeriv d i.1.1 i.2 fM z‖ₑ ^ q.toReal ∂(weightedMeasure d)
          ≤ ∫⁻ z, ∑ j ∈ distGapBox d M, (closedBall (distGapCenter d j) (1 / (2 * 1))).indicator
              (fun _ => ENNReal.ofReal ((distGapCoeff d q j * (M₀ + 1)) ^ q.toReal)) z ∂(weightedMeasure d) :=
            lintegral_mono hpt_pow
        _ = ∑ j ∈ distGapBox d M, ∫⁻ z, (closedBall (distGapCenter d j) (1 / (2 * 1))).indicator
              (fun _ => ENNReal.ofReal ((distGapCoeff d q j * (M₀ + 1)) ^ q.toReal)) z ∂(weightedMeasure d) :=
            lintegral_finsetSum _ fun _ _ => measurable_const.indicator measurableSet_closedBall
        _ = ∑ j ∈ distGapBox d M, ENNReal.ofReal ((distGapCoeff d q j * (M₀ + 1)) ^ q.toReal) *
              weightedMeasure d (closedBall (distGapCenter d j) (1 / (2 * 1))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
        _ ≤ ∑ j ∈ distGapBox d M, ENNReal.ofReal ((M₀ + 1) ^ q.toReal * (Real.sqrt 2 * (1 / 2 : ℝ) ^ d * ωd)) *
              ENNReal.ofReal ((1 + ‖distGapCenter d j‖) ^ (-(d : ℝ))) :=
            Finset.sum_le_sum fun j _ => hterm_j j
        _ = ENNReal.ofReal ((M₀ + 1) ^ q.toReal * (Real.sqrt 2 * (1 / 2 : ℝ) ^ d * ωd)) *
              ENNReal.ofReal (∑ j ∈ distGapBox d M, (1 + ‖distGapCenter d j‖) ^ (-(d : ℝ))) := by
            rw [← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _]
        _ ≤ ENNReal.ofReal ((M₀ + 1) ^ q.toReal * (Real.sqrt 2 * (1 / 2 : ℝ) ^ d * ωd)) *
              ENNReal.ofReal (((2 : ℝ) ^ d + 1) * ((M : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hbox_sum M)) bot_le
        _ = ENNReal.ofReal ((C_u * ((M : ℝ) + 1) ^ q⁻¹.toReal) ^ q.toReal) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            dsimp only [C_u]
            rw [ENNReal.toReal_inv, Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
              ← Real.rpow_mul (by positivity)]
            simp only [inv_mul_cancel₀ hq_pos.ne', Real.rpow_one]
            ring
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq_top]
    have hpow := ENNReal.rpow_le_rpow hlint (by positivity : 0 ≤ 1 / q.toReal)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hpow
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto

lemma necessity_dist_gap {d k : ℕ} (hd : 1 ≤ d) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ holderConj p)]
    (hcomp : IsCompactDistEmbedding d k p q) :
    (holderConj p)⁻¹.toReal - q⁻¹.toReal < 1 / (2 * (d : ℝ) + 1) := by
  let r := holderConj p
  by_contra hnot
  push Not at hnot
  have hr1 : (1 : ℝ≥0∞) ≤ r := Fact.out
  have hdiff_pos : 0 < r⁻¹.toReal - q⁻¹.toReal :=
    lt_of_lt_of_le (by positivity) hnot
  have hr_top : r ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.inv_top, ENNReal.toReal_zero] at hdiff_pos
    have : 0 ≤ q⁻¹.toReal := ENNReal.toReal_nonneg
    linarith
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  obtain ⟨ι, _, hι_ae⟩ := (isCompactDistEmbedding_iff_exists_compact_iota d k p q).mp hcomp
  obtain ⟨C_u, hCu_pos, hu_bound⟩ := distGapSum_norm_le (k := k) hd q
  obtain ⟨c_lo, hc_lo_pos, hc_lo⟩ := eLpNorm_bumpAt_lower hd r (-1)
  have hcoeff_pos : ∀ j, 0 < distGapCoeff d q j := fun j =>
    Real.rpow_pos_of_pos (by linarith [norm_nonneg (distGapCenter d j)]) _
  let E : ℝ := ((d : ℝ) + 1 / 2) * q⁻¹.toReal * r.toReal + (r.toReal - 1) / 2
  have hE_le_d : E ≤ (d : ℝ) := by
    have h1 : (2 * (d : ℝ) + 1) * (r⁻¹.toReal - q⁻¹.toReal) ≥ 1 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ) + 1)).mp hnot
      linarith
    have h2 : r.toReal * r⁻¹.toReal = 1 := by rw [ENNReal.toReal_inv, mul_inv_cancel₀ hr_pos.ne']
    have h3 : (d : ℝ) - E = (r.toReal / 2) * ((2 * (d : ℝ) + 1) * (r⁻¹.toReal - q⁻¹.toReal) - 1) := by
      dsimp only [E]
      calc (d : ℝ) - (((d : ℝ) + 1 / 2) * q⁻¹.toReal * r.toReal + (r.toReal - 1) / 2)
          = ((d : ℝ) + 1 / 2) * (1 - q⁻¹.toReal * r.toReal) - r.toReal / 2 := by ring
        _ = ((d : ℝ) + 1 / 2) * (r.toReal * r⁻¹.toReal - q⁻¹.toReal * r.toReal) - r.toReal / 2 := by
            rw [h2]
        _ = (r.toReal / 2) * ((2 * (d : ℝ) + 1) * (r⁻¹.toReal - q⁻¹.toReal) - 1) := by ring
    have : 0 ≤ (d : ℝ) - E := by rw [h3]; exact mul_nonneg (by positivity) (by linarith)
    linarith
  have hE_nn : 0 ≤ E := by
    have hr_ge1 : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hr_top hr1
    dsimp only [E]; positivity
  let c_sh : ℝ := c_lo ^ r.toReal * (1 + 4 * Real.sqrt d) ^ (-E)
  have hc_sh_pos : 0 < c_sh := by dsimp only [c_sh]; positivity
  have hι_lower : ∀ M : ℕ, (c_sh * (M : ℝ)) ^ (1 / r.toReal) ≤ ‖ι (distGapSum d k q M)‖ := by
    intro M
    have hbox_ae : ∀ j ∈ distGapBox d M,
        ((ι (distGapSum d k q M) : Lp ℝ r (weightedMeasure d)) : Space d → ℝ) =ᵐ[(weightedMeasure d).restrict
          (closedBall (distGapCenter d j) (1 / (4 * 1)))]
          fun z => distGapCoeff d q j * ((weight d z) ^ (-1 : ℝ) * bumpAt (distGapCenter d j) 1 z) := by
      intro j hj
      have hu_ae : (sobolevVal (distGapSum d k q M) : Space d → ℝ) =ᵐ[weightedMeasure d]
          fun z => ∑ l ∈ distGapBox d M, distGapCoeff d q l * bumpAt (distGapCenter d l) 1 z := by
        have hL : ∀ s : Finset (Fin d → ℤ),
            (sobolevVal (∑ l ∈ s, distGapCoeff d q l • ofSmooth d k q
              (bumpAt_contDiff (distGapCenter d l) 1)
              (bumpAt_hasCompactSupport (distGapCenter d l) zero_lt_one)) :
              Space d → ℝ) =ᵐ[weightedMeasure d]
              fun z => ∑ l ∈ s, distGapCoeff d q l * bumpAt (distGapCenter d l) 1 z := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
              simp only [Finset.sum_empty]
              change ((0 : Lp ℝ q (weightedMeasure d)) : Space d → ℝ) =ᵐ[weightedMeasure d] 0
              exact Lp.coeFn_zero ℝ q (weightedMeasure d)
          | insert a s ha ih =>
              simp only [Finset.sum_insert ha]
              have hadd : sobolevVal (distGapCoeff d q a • ofSmooth d k q
                  (bumpAt_contDiff (distGapCenter d a) 1)
                  (bumpAt_hasCompactSupport (distGapCenter d a) zero_lt_one) +
                  ∑ l ∈ s, distGapCoeff d q l • ofSmooth d k q
                  (bumpAt_contDiff (distGapCenter d l) 1)
                  (bumpAt_hasCompactSupport (distGapCenter d l) zero_lt_one)) =
                distGapCoeff d q a • sobolevVal (ofSmooth d k q
                  (bumpAt_contDiff (distGapCenter d a) 1)
                  (bumpAt_hasCompactSupport (distGapCenter d a) zero_lt_one)) +
                sobolevVal (∑ l ∈ s, distGapCoeff d q l • ofSmooth d k q
                  (bumpAt_contDiff (distGapCenter d l) 1)
                  (bumpAt_hasCompactSupport (distGapCenter d l) zero_lt_one)) := rfl
              rw [hadd]
              filter_upwards [Lp.coeFn_add
                  (distGapCoeff d q a • sobolevVal (ofSmooth d k q
                    (bumpAt_contDiff (distGapCenter d a) 1)
                    (bumpAt_hasCompactSupport (distGapCenter d a) zero_lt_one)))
                  (sobolevVal (∑ l ∈ s, distGapCoeff d q l • ofSmooth d k q
                    (bumpAt_contDiff (distGapCenter d l) 1)
                    (bumpAt_hasCompactSupport (distGapCenter d l) zero_lt_one))),
                Lp.coeFn_smul (distGapCoeff d q a) (sobolevVal (ofSmooth d k q
                  (bumpAt_contDiff (distGapCenter d a) 1)
                  (bumpAt_hasCompactSupport (distGapCenter d a) zero_lt_one))),
                ofSmooth_sobolevVal_ae (d := d) (k := k) (q := q)
                  (bumpAt_contDiff (distGapCenter d a) 1)
                  (bumpAt_hasCompactSupport (distGapCenter d a) zero_lt_one), ih]
                with z h1 h2 h3 h4
              rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
        exact hL (distGapBox d M)
      filter_upwards [ae_restrict_mem measurableSet_closedBall,
        ae_restrict_of_ae (hι_ae (distGapSum d k q M)), ae_restrict_of_ae hu_ae] with z hz h1 h2
      rw [h1, h2, ← Real.rpow_neg_one]
      have hsum_eq : ∑ l ∈ distGapBox d M, distGapCoeff d q l * bumpAt (distGapCenter d l) 1 z =
          distGapCoeff d q j * bumpAt (distGapCenter d j) 1 z := by
        refine Finset.sum_eq_single j (fun l _ hne => ?_) (fun h => absurd hj h)
        have hz2 : z ∈ closedBall (distGapCenter d j) (1 / (2 * 1)) :=
          closedBall_subset_closedBall (by norm_num) hz
        have hnot : z ∉ closedBall (distGapCenter d l) (1 / (2 * 1)) :=
          Set.disjoint_left.mp (distGapCenter_disjoint hne.symm) hz2
        have h0 : bumpAt (distGapCenter d l) 1 z = 0 := by
          by_contra hnz; exact hnot (tsupport_bumpAt_subset (distGapCenter d l) zero_lt_one (subset_tsupport _ hnz))
        rw [h0, mul_zero]
      rw [hsum_eq]; ring
    have hball_lo : ∀ j ∈ distGapBox d M,
        ENNReal.ofReal (c_lo ^ r.toReal * (1 + ‖distGapCenter d j‖) ^ (-E)) ≤
          ∫⁻ z in closedBall (distGapCenter d j) (1 / (4 * 1)),
            ‖ι (distGapSum d k q M) z‖ₑ ^ r.toReal ∂(weightedMeasure d) := by
      intro j hj
      have h1 := hc_lo (distGapCenter d j) le_rfl
      rw [Real.one_rpow, mul_one] at h1
      have h2 : ENNReal.ofReal (distGapCoeff d q j * (c_lo * (weight d (distGapCenter d j)) ^ ((-1 : ℝ) + r⁻¹.toReal))) ≤
          eLpNorm (ι (distGapSum d k q M)) r
            ((weightedMeasure d).restrict (closedBall (distGapCenter d j) (1 / (4 * 1)))) := by
        rw [eLpNorm_congr_ae (hbox_ae j hj), ENNReal.ofReal_mul (hcoeff_pos j).le]
        have hsm := eLpNorm_const_smul (distGapCoeff d q j)
          (fun z => (weight d z) ^ (-1 : ℝ) * bumpAt (distGapCenter d j) 1 z) r
          ((weightedMeasure d).restrict (closedBall (distGapCenter d j) (1 / (4 * 1))))
        rw [← ofReal_norm, Real.norm_of_nonneg (hcoeff_pos j).le] at hsm
        change ENNReal.ofReal (distGapCoeff d q j) *
            ENNReal.ofReal (c_lo * (weight d (distGapCenter d j)) ^ ((-1 : ℝ) + r⁻¹.toReal)) ≤
          eLpNorm (distGapCoeff d q j • fun z => (weight d z) ^ (-1 : ℝ) * bumpAt (distGapCenter d j) 1 z) r
            ((weightedMeasure d).restrict (closedBall (distGapCenter d j) (1 / (4 * 1))))
        rw [hsm]
        exact mul_le_mul_of_nonneg_left h1 bot_le
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr_top] at h2
      have h3 := ENNReal.rpow_le_rpow h2 hr_pos.le
      have hwnn : 0 ≤ (weight d (distGapCenter d j)) ^ ((-1 : ℝ) + r⁻¹.toReal) :=
        Real.rpow_nonneg (weight_pos d _).le _
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hcoeff_pos j).le (mul_nonneg hc_lo_pos.le hwnn)) hr_pos.le] at h3
      refine le_trans ?_ h3
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have h1x : 0 < 1 + ‖distGapCenter d j‖ := by linarith [norm_nonneg (distGapCenter d j)]
      rw [Real.mul_rpow (hcoeff_pos j).le (mul_nonneg hc_lo_pos.le hwnn),
        Real.mul_rpow hc_lo_pos.le hwnn]
      have hpow_eq : (distGapCoeff d q j) ^ r.toReal *
            ((weight d (distGapCenter d j)) ^ ((-1 : ℝ) + r⁻¹.toReal)) ^ r.toReal =
          (1 + ‖distGapCenter d j‖) ^ (-E) := by
        dsimp only [distGapCoeff, E]
        rw [weight, Real.sqrt_eq_rpow, ← Real.rpow_mul h1x.le, ← Real.rpow_mul h1x.le,
          ← Real.rpow_mul h1x.le, ← Real.rpow_add h1x]
        congr 1
        simp only [ENNReal.toReal_inv]
        field_simp [hr_pos.ne']
        ring
      rw [← hpow_eq]; ring
    have hdisj_small : (distGapBox d M : Set (Fin d → ℤ)).PairwiseDisjoint
        (fun j => closedBall (distGapCenter d j) (1 / (4 * 1))) := fun j₁ _ j₂ _ hne =>
      (distGapCenter_disjoint hne).mono (closedBall_subset_closedBall (by norm_num))
        (closedBall_subset_closedBall (by norm_num))
    have hsum_lo : ENNReal.ofReal (c_sh * (M : ℝ)) ≤
        ∫⁻ z, ‖ι (distGapSum d k q M) z‖ₑ ^ r.toReal ∂(weightedMeasure d) := by
      have hbox_lo : ∀ N : ℕ, c_sh * (N : ℝ) ≤
          ∑ j ∈ distGapBox d N, c_lo ^ r.toReal * (1 + ‖distGapCenter d j‖) ^ (-E) := by
        intro N
        induction N with
        | zero =>
            simp only [Nat.cast_zero, mul_zero]
            exact Finset.sum_nonneg fun _ _ => by positivity
        | succ N ih =>
            have hunion : distGapBox d (N + 1) = distGapBox d N ∪ distGapShell d N :=
              (Finset.union_sdiff_of_subset (distGapBox_subset_succ d N)).symm
            rw [hunion, Finset.sum_union (show Disjoint (distGapBox d N) (distGapShell d N) from Finset.disjoint_sdiff)]
            have hsh_lo : c_sh ≤ ∑ j ∈ distGapShell d N, c_lo ^ r.toReal * (1 + ‖distGapCenter d j‖) ^ (-E) := by
              calc c_sh
                  = c_lo ^ r.toReal * (1 + 4 * Real.sqrt d) ^ (-E) := rfl
                _ ≤ ((distGapShell d N).card : ℝ) * (c_lo ^ r.toReal *
                      ((1 + 4 * Real.sqrt d) * (2 : ℝ) ^ N) ^ (-E)) := by
                    rw [Real.mul_rpow (by positivity) (by positivity)]
                    have hcard_ge : (2 : ℝ) ^ (d * N) ≤ ((distGapShell d N).card : ℝ) := by
                      rw [← distGapShell_card d N]
                      have h2d : 1 ≤ 2 ^ d - 1 := by
                        have : 2 ≤ 2 ^ d := by
                          calc 2 = 2 ^ 1 := (pow_one 2).symm
                            _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
                        omega
                      have h1 : 2 ^ (d * N) ≤ (2 ^ d - 1) * (2 ^ d) ^ N := by
                        rw [pow_mul]
                        exact Nat.le_mul_of_pos_left _ (by omega)
                      exact_mod_cast h1
                    have hpow_ge : 1 ≤ (2 : ℝ) ^ (d * N) * ((2 : ℝ) ^ N) ^ (-E) := by
                      rw [← Real.rpow_natCast (2 : ℝ) (d * N), ← Real.rpow_natCast (2 : ℝ) N,
                        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                      refine Real.one_le_rpow (by norm_num) ?_
                      push_cast
                      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
                      nlinarith
                    have h1 : (1 : ℝ) ≤ ((distGapShell d N).card : ℝ) * ((2 : ℝ) ^ N) ^ (-E) :=
                      hpow_ge.trans (mul_le_mul_of_nonneg_right hcard_ge (by positivity))
                    have h2 := mul_le_mul_of_nonneg_left h1 hc_sh_pos.le
                    rw [mul_one] at h2
                    exact h2.trans_eq (by dsimp only [c_sh]; ring)
                _ = ∑ _j ∈ distGapShell d N, c_lo ^ r.toReal * ((1 + 4 * Real.sqrt d) * (2 : ℝ) ^ N) ^ (-E) := by
                    simp
                _ ≤ ∑ j ∈ distGapShell d N, c_lo ^ r.toReal * (1 + ‖distGapCenter d j‖) ^ (-E) :=
                    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg (distGapCenter d j)])
                        (distGapShell_norm_hi N hj) (neg_nonpos.mpr hE_nn)) (by positivity)
            push_cast; linarith
      calc ENNReal.ofReal (c_sh * (M : ℝ))
          ≤ ENNReal.ofReal (∑ j ∈ distGapBox d M, c_lo ^ r.toReal * (1 + ‖distGapCenter d j‖) ^ (-E)) :=
            ENNReal.ofReal_le_ofReal (hbox_lo M)
        _ = ∑ j ∈ distGapBox d M, ENNReal.ofReal (c_lo ^ r.toReal * (1 + ‖distGapCenter d j‖) ^ (-E)) :=
            ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity
        _ ≤ ∑ j ∈ distGapBox d M, ∫⁻ z in closedBall (distGapCenter d j) (1 / (4 * 1)),
              ‖ι (distGapSum d k q M) z‖ₑ ^ r.toReal ∂(weightedMeasure d) :=
            Finset.sum_le_sum fun j hj => hball_lo j hj
        _ = ∫⁻ z in ⋃ j ∈ distGapBox d M, closedBall (distGapCenter d j) (1 / (4 * 1)),
              ‖ι (distGapSum d k q M) z‖ₑ ^ r.toReal ∂(weightedMeasure d) :=
            (lintegral_biUnion_finset hdisj_small (fun _ _ => measurableSet_closedBall) _).symm
        _ ≤ ∫⁻ z, ‖ι (distGapSum d k q M) z‖ₑ ^ r.toReal ∂(weightedMeasure d) :=
            setLIntegral_le_lintegral _ _
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr_top]
    have hpow := ENNReal.rpow_le_rpow hsum_lo (by positivity : 0 ≤ 1 / r.toReal)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at hpow
    have hto := ENNReal.toReal_mono (by
      have := Lp.eLpNorm_ne_top (ι (distGapSum d k q M))
      rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr_top] at this) hpow
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto
  have hr_inv : 1 / r.toReal = r⁻¹.toReal := by rw [one_div, ENNReal.toReal_inv]
  let K : ℝ := (‖ι‖ * C_u * (2 : ℝ) ^ q⁻¹.toReal) / (c_sh ^ r⁻¹.toReal)
  obtain ⟨M, hM⟩ := exists_nat_gt (max K 1 ^ (1 / (r⁻¹.toReal - q⁻¹.toReal)))
  have hM_pos : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ max K 1 ^ (1 / (r⁻¹.toReal - q⁻¹.toReal)) :=
      Real.one_le_rpow (le_max_right _ _) (by positivity)
    have h2 : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt h1 hM
    exact_mod_cast h2.le
  have hM_real : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hbound_M : (c_sh * (M : ℝ)) ^ (1 / r.toReal) ≤ ‖ι‖ * (C_u * ((M : ℝ) + 1) ^ q⁻¹.toReal) :=
    (hι_lower M).trans ((ι.le_opNorm (distGapSum d k q M)).trans
      (mul_le_mul_of_nonneg_left (hu_bound M) (norm_nonneg ι)))
  have hM1 : ((M : ℝ) + 1) ^ q⁻¹.toReal ≤ (2 * (M : ℝ)) ^ q⁻¹.toReal :=
    Real.rpow_le_rpow (by positivity) (by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
      linarith) ENNReal.toReal_nonneg
  have hstep : (M : ℝ) ^ (r⁻¹.toReal - q⁻¹.toReal) ≤ K := by
    rw [Real.mul_rpow hc_sh_pos.le hM_real.le, hr_inv] at hbound_M
    have h2 : c_sh ^ r⁻¹.toReal * (M : ℝ) ^ r⁻¹.toReal ≤
        ‖ι‖ * C_u * (2 : ℝ) ^ q⁻¹.toReal * (M : ℝ) ^ q⁻¹.toReal := by
      have h3 := hbound_M.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hM1 hCu_pos.le) (norm_nonneg ι))
      rw [Real.mul_rpow (by norm_num) hM_real.le] at h3
      exact h3.trans_eq (by ring)
    have hdiv : (M : ℝ) ^ (r⁻¹.toReal - q⁻¹.toReal) = (M : ℝ) ^ r⁻¹.toReal / (M : ℝ) ^ q⁻¹.toReal := by
      rw [Real.rpow_sub hM_real]
    rw [hdiv, div_le_iff₀ (Real.rpow_pos_of_pos hM_real _)]
    dsimp only [K]
    rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity : 0 < c_sh ^ r⁻¹.toReal)]
    exact h2.trans_eq (by ring)
  have hgt : max K 1 < (M : ℝ) ^ (r⁻¹.toReal - q⁻¹.toReal) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hM hdiff_pos
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hdiff_pos.ne', Real.rpow_one] at h1
  linarith [le_max_left K 1]

end MO130198Proof

/-! ## Final Theorem: OMA.solution -/

theorem OMA.solution : type_of% @OMA.S_mo_130198.main := by
  intro d k hd p q hp hq
  have : Fact (1 ≤ OMA.S_mo_130198.holderConj p) := MO130198Proof.fact_holderConj_ge_one p
  constructor
  · constructor
    · intro hcomp
      have hqr : q < OMA.S_mo_130198.holderConj p :=
        MO130198Proof.necessity_weighted_lt hd hcomp
      obtain ⟨ι, hι_comp, hι_ae⟩ :=
        (MO130198Proof.isCompactWeightedEmbedding_iff_exists_compact_iota d k p q).mp hcomp
      have hkr : (d : ℝ) * (q⁻¹.toReal - (OMA.S_mo_130198.holderConj p)⁻¹.toReal) < (k : ℝ) :=
        MO130198Proof.necessity_sobolev_order hd 0 hι_comp fun u => by
          filter_upwards [hι_ae u] with x hx; simpa using hx
      exact ⟨hqr, hkr⟩
    · rintro ⟨hqr, hkr⟩
      exact MO130198Proof.sufficiency_weighted hd hqr hkr
  · constructor
    · intro hcomp
      obtain ⟨ι, hι_comp, hι_ae⟩ :=
        (MO130198Proof.isCompactDistEmbedding_iff_exists_compact_iota d k p q).mp hcomp
      have hι_ae' : ∀ u, (ι u : OMA.S_mo_130198.Space d → ℝ) =ᵐ[OMA.S_mo_130198.weightedMeasure d]
          fun x => (OMA.S_mo_130198.weight d x) ^ (-1 : ℝ) * OMA.S_mo_130198.sobolevVal u x :=
        fun u => by filter_upwards [hι_ae u] with x hx; simpa [Real.rpow_neg_one] using hx
      have hk1 : (d : ℝ) * (q⁻¹.toReal - (OMA.S_mo_130198.holderConj p)⁻¹.toReal) < (k : ℝ) :=
        MO130198Proof.necessity_sobolev_order hd (-1) hι_comp hι_ae'
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        by_contra h0; push Not at h0
        have hk0 : k = 0 := by
          have : (k : ℝ) ≤ 0 := h0
          exact_mod_cast le_antisymm this (Nat.cast_nonneg k)
        subst hk0
        exact MO130198Proof.necessity_k_pos hd (-1) hι_comp hι_ae'
      have hkr : (d : ℝ) * max (q⁻¹.toReal - (OMA.S_mo_130198.holderConj p)⁻¹.toReal) 0 < (k : ℝ) := by
        rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg d), mul_zero]
        exact max_lt hk1 hk_pos
      have hgap1 : (OMA.S_mo_130198.holderConj p)⁻¹.toReal - q⁻¹.toReal < 1 / (2 * (d : ℝ) + 1) :=
        MO130198Proof.necessity_dist_gap hd hcomp
      have hgap : max ((OMA.S_mo_130198.holderConj p)⁻¹.toReal - q⁻¹.toReal) 0 <
          1 / (2 * (d : ℝ) + 1) :=
        max_lt hgap1 (by positivity)
      exact ⟨hkr, hgap⟩
    · rintro ⟨hkr, hgap⟩
      exact MO130198Proof.sufficiency_dist hd hkr hgap
