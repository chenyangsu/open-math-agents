import OMAStatements.S_mo_445592

/-!
Proof of MathOverflow 445592 (Naive definition of a measure on a fractal).

For any d ∈ (1, 2), we set r = 2 ^ (-(1 / (d - 1))) ∈ (0, 1/2) and α = (2 - d) / 4 ∈ (0, 1/4),
and construct the compact set K = K₁ ∪ K₂ ⊆ ℝ², where:
- K₁ = C(r) × [0, 1] is the product of the self-similar Cantor set of ratio r with [0, 1],
  satisfying 0 < μH[d] K₁ < ⊤ and volume (K₁)_ε ≤ 18 ε^(2 - d) for 0 < ε < 1;
- K₂ = (3 + S(α)) × S(α) with S(α) = {0} ∪ {(n + 1)^(-α) : n ∈ ℕ} is compact and countable,
  so μH[d] K₂ = 0, while its ε-thickening contains a filled square around p₀ = (3, 0) of
  area ≳ ε^(2α / (α + 1)) ≫ ε^(2 - d) + ε.

Thus K is compact with dimH K = d and 0 < μH[d] K < ⊤, yet the normalized ε-neighborhood
measures μ_ε concentrate at p₀ and converge weakly to the Dirac mass δ_{p₀}, which is
mutually singular with respect to μH[d] restricted to K.
-/

open Filter MeasureTheory Set Topology

open scoped MeasureTheory ENNReal NNReal Topology

namespace Mo445592Proof

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Construct a point in ℝ² from its two coordinates. -/
noncomputable def mkPt (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

lemma mkPt_apply_zero (x y : ℝ) : mkPt x y 0 = x := rfl

lemma mkPt_apply_one (x y : ℝ) : mkPt x y 1 = y := rfl

lemma continuous_mkPt : Continuous (fun p : ℝ × ℝ => mkPt p.1 p.2) := by
  have h1 : Continuous (fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h1

/-- Axis-aligned closed rectangle [a, b] × [c, d] in ℝ². -/
def box (a b c d : ℝ) : Set Plane :=
  {z | z 0 ∈ Icc a b ∧ z 1 ∈ Icc c d}

lemma box_eq_image (a b c d : ℝ) :
    box a b c d = (fun p : ℝ × ℝ => mkPt p.1 p.2) '' (Icc a b ×ˢ Icc c d) := by
  ext z
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨(z 0, z 1), ⟨h0, h1⟩, ?_⟩
    ext i
    fin_cases i <;> rfl
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨hx, hy⟩

lemma isCompact_box (a b c d : ℝ) : IsCompact (box a b c d) := by
  rw [box_eq_image]
  exact (isCompact_Icc.prod isCompact_Icc).image continuous_mkPt

lemma isClosed_box (a b c d : ℝ) : IsClosed (box a b c d) :=
  (isCompact_box a b c d).isClosed

lemma box_eq_preimage_pi (a b c d : ℝ) :
    box a b c d = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' (univ.pi ![Icc a b, Icc c d]) := by
  ext z
  simp only [box, mem_ofPred_eq, mem_preimage, mem_univ_pi, Fin.forall_fin_two]
  rfl

lemma volume_box {a b c d : ℝ} :
    volume (box a b c d) = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  rw [box_eq_preimage_pi]
  have hm : MeasurableSet (univ.pi (![Icc a b, Icc c d] : Fin 2 → Set ℝ)) := by
    refine MeasurableSet.univ_pi fun i => ?_
    fin_cases i <;> exact measurableSet_Icc
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hm.nullMeasurableSet]
  rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
  simp [Real.volume_Icc]

lemma abs_sub_le_dist_zero (z w : Plane) : |z 0 - w 0| ≤ dist z w := by
  simpa [Real.norm_eq_abs, PiLp.sub_apply, dist_eq_norm] using PiLp.norm_apply_le (z - w) 0

lemma abs_sub_le_dist_one (z w : Plane) : |z 1 - w 1| ≤ dist z w := by
  simpa [Real.norm_eq_abs, PiLp.sub_apply, dist_eq_norm] using PiLp.norm_apply_le (z - w) 1

lemma dist_le_of_coord_le {z w : Plane} {u v : ℝ}
    (h0 : |z 0 - w 0| ≤ u) (h1 : |z 1 - w 1| ≤ v) :
    dist z w ≤ Real.sqrt (u ^ 2 + v ^ 2) := by
  rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  apply Real.sqrt_le_sqrt
  simp only [Real.dist_eq, sq_abs]
  have hs0 : (z 0 - w 0) ^ 2 ≤ u ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) h0
    simpa [sq, sq_abs] using this
  have hs1 : (z 1 - w 1) ^ 2 ≤ v ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) h1
    simpa [sq, sq_abs] using this
  linarith

lemma closedNeighborhood_eq_cthickening {K : Set Plane} (hK : K.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    OMA.S_mo_445592.closedNeighborhood K ε = Metric.cthickening ε K := by
  ext z
  simp only [OMA.S_mo_445592.closedNeighborhood, mem_ofPred_eq, Metric.mem_cthickening_iff]
  have hne : Metric.infEDist z K ≠ ⊤ := Metric.infEDist_ne_top hK
  rw [← ENNReal.ofReal_toReal hne, Metric.infDist]
  exact (ENNReal.ofReal_le_ofReal_iff hε).symm

/-! ### Section 1: Self-similar Cantor set C(r) and K₁(r) = C(r) × [0, 1] -/

def cantorTerm (r : ℝ) (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω n then (1 - r) * r ^ n else 0

noncomputable def cantorMap (r : ℝ) (ω : ℕ → Bool) : ℝ :=
  ∑' n, cantorTerm r n ω

def cantorSetR (r : ℝ) : Set ℝ :=
  range (cantorMap r)

def cantorPrefixSum (r : ℝ) (k : ℕ) (w : Fin k → Bool) : ℝ :=
  ∑ i : Fin k, if w i then (1 - r) * r ^ (i : ℕ) else 0

def cantorInterval (r : ℝ) (k : ℕ) (w : Fin k → Bool) : Set ℝ :=
  Icc (cantorPrefixSum r k w) (cantorPrefixSum r k w + r ^ k)

def cantorCylinder (k : ℕ) (w : Fin k → Bool) : Set (ℕ → Bool) :=
  {ω | ∀ i : Fin k, ω i = w i}

def K1 (r : ℝ) : Set Plane :=
  {z | z 0 ∈ cantorSetR r ∧ z 1 ∈ Icc 0 1}

lemma summable_cantorBound {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (1 - r) * r ^ n) :=
  (summable_geometric_of_lt_one hr0.le hr1).mul_left (1 - r)

lemma tsum_cantorBound {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∑' n : ℕ, (1 - r) * r ^ n = 1 := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
  have hne : 1 - r ≠ 0 := by linarith
  field_simp [hne]

lemma cantorTerm_nonneg {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) (ω : ℕ → Bool) :
    0 ≤ cantorTerm r n ω := by
  unfold cantorTerm
  split_ifs
  · exact mul_nonneg (by linarith) (pow_nonneg hr0.le n)
  · exact le_rfl

lemma cantorTerm_le_bound {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) (ω : ℕ → Bool) :
    cantorTerm r n ω ≤ (1 - r) * r ^ n := by
  unfold cantorTerm
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by linarith) (pow_nonneg hr0.le n)

lemma summable_cantorTerm {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ω : ℕ → Bool) :
    Summable (fun n => cantorTerm r n ω) :=
  Summable.of_nonneg_of_le (fun n => cantorTerm_nonneg hr0 hr1 n ω)
    (fun n => cantorTerm_le_bound hr0 hr1 n ω) (summable_cantorBound hr0 hr1)

lemma continuous_cantorMap {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Continuous (cantorMap r) := by
  refine continuous_tsum (u := fun n => (1 - r) * r ^ n) ?_ (summable_cantorBound hr0 hr1) ?_
  · intro n
    exact (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 - r) * r ^ n else 0)).comp
      (continuous_apply n)
  · intro n ω
    rw [Real.norm_eq_abs, abs_of_nonneg (cantorTerm_nonneg hr0 hr1 n ω)]
    exact cantorTerm_le_bound hr0 hr1 n ω

lemma cantorMap_mem_Icc {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ω : ℕ → Bool) :
    cantorMap r ω ∈ Icc 0 1 := by
  constructor
  · exact tsum_nonneg fun n => cantorTerm_nonneg hr0 hr1 n ω
  · calc
      cantorMap r ω ≤ ∑' n, (1 - r) * r ^ n :=
        (summable_cantorTerm hr0 hr1 ω).tsum_le_tsum
          (fun n => cantorTerm_le_bound hr0 hr1 n ω) (summable_cantorBound hr0 hr1)
      _ = 1 := tsum_cantorBound hr0 hr1

lemma isCompact_cantorSetR {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IsCompact (cantorSetR r) := by
  rw [cantorSetR, ← image_univ]
  exact isCompact_univ.image (continuous_cantorMap hr0 hr1)

lemma K1_eq_image (r : ℝ) :
    K1 r = (fun p : ℝ × ℝ => mkPt p.1 p.2) '' (cantorSetR r ×ˢ Icc 0 1) := by
  ext z
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨(z 0, z 1), ⟨h0, h1⟩, ?_⟩
    ext i
    fin_cases i <;> rfl
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨hx, hy⟩

lemma isCompact_K1 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : IsCompact (K1 r) := by
  rw [K1_eq_image]
  exact ((isCompact_cantorSetR hr0 hr1).prod isCompact_Icc).image continuous_mkPt

lemma K1_nonempty (r : ℝ) : (K1 r).Nonempty :=
  ⟨mkPt (cantorMap r (fun _ => false)) 0, ⟨⟨fun _ => false, rfl⟩, left_mem_Icc.mpr zero_le_one⟩⟩

lemma cantorMap_mem_interval {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) (ω : ℕ → Bool) :
    cantorMap r ω ∈ cantorInterval r k (fun i => ω i) := by
  have hsplit :
      ∑ i ∈ Finset.range k, cantorTerm r i ω + ∑' m, cantorTerm r (m + k) ω = cantorMap r ω :=
    (summable_cantorTerm hr0 hr1 ω).sum_add_tsum_nat_add k
  have hpref : ∑ i ∈ Finset.range k, cantorTerm r i ω = cantorPrefixSum r k (fun i => ω i) := by
    rw [cantorPrefixSum, Fin.sum_univ_eq_sum_range (fun i => if ω i then (1 - r) * r ^ i else 0)]
    rfl
  rw [cantorInterval, mem_Icc, ← hsplit, hpref]
  constructor
  · have htail_nn : 0 ≤ ∑' m, cantorTerm r (m + k) ω :=
      tsum_nonneg fun m => cantorTerm_nonneg hr0 hr1 (m + k) ω
    linarith
  · have htail_sum : Summable (fun m : ℕ => cantorTerm r (m + k) ω) :=
      (summable_cantorTerm hr0 hr1 ω).comp_injective (add_left_injective k)
    have hbound_sum : Summable (fun m : ℕ => (1 - r) * r ^ (m + k)) :=
      (summable_cantorBound hr0 hr1).comp_injective (add_left_injective k)
    have htail_le : ∑' m, cantorTerm r (m + k) ω ≤ r ^ k := by
      calc
        ∑' m, cantorTerm r (m + k) ω ≤ ∑' m, (1 - r) * r ^ (m + k) :=
          htail_sum.tsum_le_tsum (fun m => cantorTerm_le_bound hr0 hr1 (m + k) ω) hbound_sum
        _ = ∑' m, r ^ k * ((1 - r) * r ^ m) := by
          congr 1; ext m; rw [pow_add]; ring
        _ = r ^ k * ∑' m, (1 - r) * r ^ m := tsum_mul_left
        _ = r ^ k := by rw [tsum_cantorBound hr0 hr1, mul_one]
    linarith

lemma sum_ico_cantor_tail (r : ℝ) (j : ℕ) :
    ∀ n : ℕ, (∑ m ∈ Finset.Ico (j + 1) (j + 1 + n), (1 - r) * r ^ m) + r ^ (j + 1 + n) =
      r ^ (j + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hle : j + 1 ≤ j + 1 + n := Nat.le_add_right _ _
    rw [show j + 1 + (n + 1) = (j + 1 + n) + 1 by omega]
    rw [Finset.sum_Ico_succ_top hle]
    have hstep : (1 - r) * r ^ (j + 1 + n) + r ^ (j + 1 + n + 1) = r ^ (j + 1 + n) := by
      rw [pow_succ]; ring
    linarith

lemma cantorInterval_sep_aux {r : ℝ} (hr0 : 0 < r) (hr2 : r < 1 / 2)
    {k j : ℕ} (hj : j < k) {w₁ w₂ : Fin k → Bool}
    (hagree : ∀ m : ℕ, (hm : m < j) → w₁ ⟨m, hm.trans hj⟩ = w₂ ⟨m, hm.trans hj⟩)
    (hf : w₁ ⟨j, hj⟩ = false) (ht : w₂ ⟨j, hj⟩ = true)
    {x y : ℝ} (hx : x ∈ cantorInterval r k w₁) (hy : y ∈ cantorInterval r k w₂) :
    (1 - 2 * r) * r ^ j ≤ y - x := by
  have hr1 : r < 1 := by linarith
  let f₁ : ℕ → ℝ := fun m => if h : m < k then (if w₁ ⟨m, h⟩ then (1 - r) * r ^ m else 0) else 0
  let f₂ : ℕ → ℝ := fun m => if h : m < k then (if w₂ ⟨m, h⟩ then (1 - r) * r ^ m else 0) else 0
  have hsum₁ : cantorPrefixSum r k w₁ = ∑ m ∈ Finset.range k, f₁ m := by
    rw [cantorPrefixSum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [f₁, i.2]
  have hsum₂ : cantorPrefixSum r k w₂ = ∑ m ∈ Finset.range k, f₂ m := by
    rw [cantorPrefixSum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [f₂, i.2]
  have hsplit₁ :
      ∑ m ∈ Finset.range k, f₁ m =
        (∑ m ∈ Finset.range j, f₁ m) + f₁ j + ∑ m ∈ Finset.Ico (j + 1) k, f₁ m := by
    have h1 : Finset.range k = Finset.range (j + 1) ∪ Finset.Ico (j + 1) k := by
      ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd : Disjoint (Finset.range (j + 1)) (Finset.Ico (j + 1) k) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_range, Finset.mem_Ico] at hm1 hm2
      omega
    rw [h1, Finset.sum_union hd, Finset.sum_range_succ]
  have hsplit₂ :
      ∑ m ∈ Finset.range k, f₂ m =
        (∑ m ∈ Finset.range j, f₂ m) + f₂ j + ∑ m ∈ Finset.Ico (j + 1) k, f₂ m := by
    have h1 : Finset.range k = Finset.range (j + 1) ∪ Finset.Ico (j + 1) k := by
      ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd : Disjoint (Finset.range (j + 1)) (Finset.Ico (j + 1) k) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_range, Finset.mem_Ico] at hm1 hm2
      omega
    rw [h1, Finset.sum_union hd, Finset.sum_range_succ]
  have hpre_eq : ∑ m ∈ Finset.range j, f₁ m = ∑ m ∈ Finset.range j, f₂ m := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmj : m < j := Finset.mem_range.mp hm
    have hmk : m < k := hmj.trans hj
    simp only [f₁, f₂, dif_pos hmk, hagree m hmj]
  have hf1j : f₁ j = 0 := by simp [f₁, hj, hf]
  have hf2j : f₂ j = (1 - r) * r ^ j := by simp [f₂, hj, ht]
  have htail₁ : ∑ m ∈ Finset.Ico (j + 1) k, f₁ m + r ^ k ≤ r ^ (j + 1) := by
    have hle : ∑ m ∈ Finset.Ico (j + 1) k, f₁ m ≤ ∑ m ∈ Finset.Ico (j + 1) k, (1 - r) * r ^ m := by
      refine Finset.sum_le_sum fun m _ => ?_
      simp only [f₁]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by linarith) (pow_nonneg hr0.le m)
      · exact mul_nonneg (by linarith) (pow_nonneg hr0.le m)
    have htel := sum_ico_cantor_tail r j (k - (j + 1))
    rw [show j + 1 + (k - (j + 1)) = k by omega] at htel
    linarith
  have htail₂ : 0 ≤ ∑ m ∈ Finset.Ico (j + 1) k, f₂ m := by
    refine Finset.sum_nonneg fun m _ => ?_
    simp only [f₂]
    split_ifs
    · exact mul_nonneg (by linarith) (pow_nonneg hr0.le m)
    · exact le_rfl
    · exact le_rfl
  have hx_le : x ≤ (∑ m ∈ Finset.range j, f₁ m) + r ^ (j + 1) := by
    have hx2 : x ≤ cantorPrefixSum r k w₁ + r ^ k := hx.2
    rw [hsum₁, hsplit₁, hf1j] at hx2
    linarith
  have hy_ge : (∑ m ∈ Finset.range j, f₁ m) + (1 - r) * r ^ j ≤ y := by
    have hy1 : cantorPrefixSum r k w₂ ≤ y := hy.1
    rw [hsum₂, hsplit₂, ← hpre_eq, hf2j] at hy1
    linarith
  have hgap : (1 - r) * r ^ j - r ^ (j + 1) = (1 - 2 * r) * r ^ j := by
    rw [pow_succ]; ring
  linarith

lemma cantorInterval_sep {r : ℝ} (hr0 : 0 < r) (hr2 : r < 1 / 2)
    {k : ℕ} {w₁ w₂ : Fin k → Bool} (hne : w₁ ≠ w₂)
    {x y : ℝ} (hx : x ∈ cantorInterval r k w₁) (hy : y ∈ cantorInterval r k w₂) :
    (1 - 2 * r) * r ^ (k - 1) ≤ |x - y| := by
  classical
  have hex : ∃ j : ℕ, ∃ hj : j < k, w₁ ⟨j, hj⟩ ≠ w₂ ⟨j, hj⟩ := by
    by_contra h
    push Not at h
    apply hne
    ext i
    exact h i.1 i.2
  let j := Nat.find hex
  obtain ⟨hj, hne_j⟩ := Nat.find_spec hex
  have hagree : ∀ m : ℕ, (hm : m < j) → w₁ ⟨m, hm.trans hj⟩ = w₂ ⟨m, hm.trans hj⟩ := by
    intro m hm
    by_contra hne_m
    exact Nat.find_min hex hm ⟨hm.trans hj, hne_m⟩
  have hpow : r ^ (k - 1) ≤ r ^ j :=
    pow_le_pow_of_le_one hr0.le (by linarith : r ≤ 1) (by omega)
  have hmul : (1 - 2 * r) * r ^ (k - 1) ≤ (1 - 2 * r) * r ^ j :=
    mul_le_mul_of_nonneg_left hpow (by linarith)
  cases hb1 : w₁ ⟨j, hj⟩ <;> cases hb2 : w₂ ⟨j, hj⟩
  · exact absurd (hb1.trans hb2.symm) hne_j
  · have h := cantorInterval_sep_aux hr0 hr2 hj hagree hb1 hb2 hx hy
    calc
      (1 - 2 * r) * r ^ (k - 1) ≤ (1 - 2 * r) * r ^ j := hmul
      _ ≤ y - x := h
      _ ≤ |y - x| := le_abs_self _
      _ = |x - y| := abs_sub_comm y x
  · have hagree' : ∀ m : ℕ, (hm : m < j) → w₂ ⟨m, hm.trans hj⟩ = w₁ ⟨m, hm.trans hj⟩ :=
      fun m hm => (hagree m hm).symm
    have h := cantorInterval_sep_aux hr0 hr2 hj hagree' hb2 hb1 hy hx
    calc
      (1 - 2 * r) * r ^ (k - 1) ≤ (1 - 2 * r) * r ^ j := hmul
      _ ≤ x - y := h
      _ ≤ |x - y| := le_abs_self _
  · exact absurd (hb1.trans hb2.symm) hne_j

lemma cantorMap_mem_interval_iff {r : ℝ} (hr0 : 0 < r) (hr2 : r < 1 / 2)
    (k : ℕ) (w : Fin k → Bool) (ω : ℕ → Bool) :
    cantorMap r ω ∈ cantorInterval r k w ↔ ω ∈ cantorCylinder k w := by
  have hr1 : r < 1 := by linarith
  constructor
  · intro hmem
    by_contra hnot
    have hne : (fun i : Fin k => ω i) ≠ w := by
      intro heq
      apply hnot
      intro i
      exact congr_fun heq i
    have h1 := cantorMap_mem_interval hr0 hr1 k ω
    have hsep := cantorInterval_sep hr0 hr2 hne h1 hmem
    rw [sub_self, abs_zero] at hsep
    have hpos : 0 < (1 - 2 * r) * r ^ (k - 1) := mul_pos (by linarith) (pow_pos hr0 _)
    linarith
  · intro hc
    have heq : (fun i : Fin k => ω i) = w := funext hc
    rw [← heq]
    exact cantorMap_mem_interval hr0 hr1 k ω

/-! ### Section 2: Hausdorff measure bounds for K₁(r) with r = 2 ^ (-(1 / (d - 1))) -/

noncomputable def ratioOfDim (d : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(1 / (d - 1)))

lemma ratioOfDim_pos (d : ℝ) : 0 < ratioOfDim d :=
  Real.rpow_pos_of_pos (by norm_num) _

lemma ratioOfDim_lt_half {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    ratioOfDim d < 1 / 2 := by
  unfold ratioOfDim
  have h1 : (1 : ℝ) < 1 / (d - 1) := by
    rw [one_lt_div (by linarith)]
    linarith
  have h2 : -(1 / (d - 1)) < -1 := by linarith
  have h3 : (2 : ℝ) ^ (-(1 / (d - 1))) < (2 : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h2
  simpa [Real.rpow_neg_one] using h3

lemma ratioOfDim_rpow_sub_one {d : ℝ} (hd1 : 1 < d) :
    ratioOfDim d ^ (d - 1) = 1 / 2 := by
  unfold ratioOfDim
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hne : d - 1 ≠ 0 := by linarith
  have hexp : -(1 / (d - 1)) * (d - 1) = -1 := by field_simp [hne]
  rw [hexp, Real.rpow_neg_one]
  norm_num

lemma pow_ratioOfDim_rpow {d : ℝ} (hd1 : 1 < d) (k : ℕ) :
    (ratioOfDim d ^ k) ^ (d - 1) = (1 / 2 : ℝ) ^ k := by
  rw [← Real.rpow_natCast (ratioOfDim d) k, ← Real.rpow_mul (ratioOfDim_pos d).le, mul_comm,
    Real.rpow_mul (ratioOfDim_pos d).le, Real.rpow_natCast, ratioOfDim_rpow_sub_one hd1]

lemma hausdorffMeasure_K1_lt_top {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    μH[d] (K1 (ratioOfDim d)) < ⊤ := by
  set r := ratioOfDim d
  have hr0 : 0 < r := ratioOfDim_pos d
  have hr2 : r < 1 / 2 := ratioOfDim_lt_half hd1 hd2
  have hr1 : r < 1 := by linarith
  have hd0 : 0 < d := by linarith
  let N : ℕ → ℕ := fun k => Nat.ceil ((r ^ k)⁻¹) + 1
  let ι : ℕ → Type := fun k => (Fin k → Bool) × Fin (N k)
  let rad : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (Real.sqrt 2 * r ^ k)
  let t : ∀ k : ℕ, ι k → Set Plane := fun k p =>
    box (cantorPrefixSum r k p.1) (cantorPrefixSum r k p.1 + r ^ k)
      ((p.2 : ℝ) * r ^ k) (((p.2 : ℝ) + 1) * r ^ k)
  have hrad_tendsto : Tendsto rad atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ => r ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
    have hmul : Tendsto (fun k : ℕ => Real.sqrt 2 * r ^ k) atTop (𝓝 0) := by
      simpa using hpow.const_mul (Real.sqrt 2)
    simpa only [rad, Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hmul
  have hdiam : ∀ k : ℕ, ∀ p : ι k, Metric.ediam (t k p) ≤ rad k := by
    intro k p
    refine Metric.ediam_le_of_forall_dist_le fun z hz w hw => ?_
    have h0 : |z 0 - w 0| ≤ r ^ k := by
      rw [abs_le]
      constructor <;> linarith [hz.1.1, hz.1.2, hw.1.1, hw.1.2]
    have h1 : |z 1 - w 1| ≤ r ^ k := by
      rw [abs_le]
      constructor <;> linarith [hz.2.1, hz.2.2, hw.2.1, hw.2.2]
    have hd_le := dist_le_of_coord_le h0 h1
    have hsq : Real.sqrt ((r ^ k) ^ 2 + (r ^ k) ^ 2) = Real.sqrt 2 * r ^ k := by
      rw [← two_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_sq (pow_nonneg hr0.le k)]
    linarith
  have hcover : ∀ k : ℕ, K1 r ⊆ ⋃ p : ι k, t k p := by
    intro k z hz
    rcases hz with ⟨⟨ω, hω⟩, hy0, hy1⟩
    have hrk_pos : 0 < r ^ k := pow_pos hr0 k
    let m := Nat.floor (z 1 / r ^ k)
    have hm_lt : m < N k := by
      have hdiv_le : z 1 / r ^ k ≤ (r ^ k)⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hrk_pos.le) hy1
      have hfloor_le : m ≤ Nat.ceil ((r ^ k)⁻¹) := by
        have h1 : (m : ℝ) ≤ z 1 / r ^ k := Nat.floor_le (div_nonneg hy0 hrk_pos.le)
        have h2 : (r ^ k)⁻¹ ≤ (Nat.ceil ((r ^ k)⁻¹) : ℝ) := Nat.le_ceil _
        exact_mod_cast (h1.trans (hdiv_le.trans h2))
      exact Nat.lt_succ_of_le hfloor_le
    refine mem_iUnion.mpr ⟨(fun i : Fin k => ω i, ⟨m, hm_lt⟩), ?_, ?_⟩
    · rw [← hω]
      exact cantorMap_mem_interval hr0 hr1 k ω
    · constructor
      · have := (Nat.floor_le (div_nonneg hy0 hrk_pos.le))
        exact (le_div_iff₀ hrk_pos).mp this
      · have := Nat.lt_floor_add_one (z 1 / r ^ k)
        exact ((div_lt_iff₀ hrk_pos).mp this).le
  have hbound : ∀ k : ℕ, ∑ p : ι k, Metric.ediam (t k p) ^ d ≤
      ENNReal.ofReal (3 * Real.sqrt 2 ^ d) := by
    intro k
    have hsum_le : ∑ p : ι k, Metric.ediam (t k p) ^ d ≤
        (Fintype.card (ι k) : ℝ≥0∞) * (rad k) ^ d := by
      calc
        ∑ p : ι k, Metric.ediam (t k p) ^ d ≤ ∑ _p : ι k, (rad k) ^ d :=
          Finset.sum_le_sum fun p _ => ENNReal.rpow_le_rpow (hdiam k p) hd0.le
        _ = (Fintype.card (ι k) : ℝ≥0∞) * (rad k) ^ d := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine hsum_le.trans ?_
    have hcard : Fintype.card (ι k) = 2 ^ k * N k := by
      simp [ι]
    rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hrad_rpow : (rad k) ^ d = ENNReal.ofReal ((Real.sqrt 2 * r ^ k) ^ d) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (pow_nonneg hr0.le k))
        hd0.le]
    rw [hrad_rpow]
    have hcoe : (2 : ℝ≥0∞) ^ k * (N k : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ k * (N k : ℝ)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    rw [hcoe, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hrk_pos : 0 < r ^ k := pow_pos hr0 k
    have hrk_le_one : r ^ k ≤ 1 := pow_le_one₀ hr0.le hr1.le
    have hinv_ge_one : (1 : ℝ) ≤ (r ^ k)⁻¹ := one_le_inv₀ hrk_pos |>.mpr hrk_le_one
    have hN_le : (N k : ℝ) ≤ 3 * (r ^ k)⁻¹ := by
      have hceil_lt : (Nat.ceil ((r ^ k)⁻¹) : ℝ) < (r ^ k)⁻¹ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      simp only [N, Nat.cast_add, Nat.cast_one]
      linarith
    have hprod_le : (2 : ℝ) ^ k * (N k : ℝ) * (Real.sqrt 2 * r ^ k) ^ d ≤
        (2 : ℝ) ^ k * (3 * (r ^ k)⁻¹) * ((Real.sqrt 2) ^ d * (r ^ k) ^ d) := by
      rw [Real.mul_rpow (Real.sqrt_nonneg 2) hrk_pos.le]
      gcongr
    have halg : (2 : ℝ) ^ k * (3 * (r ^ k)⁻¹) * ((Real.sqrt 2) ^ d * (r ^ k) ^ d) =
        3 * (Real.sqrt 2) ^ d := by
      have hsub : (r ^ k)⁻¹ * (r ^ k) ^ d = (r ^ k) ^ (d - 1) := by
        rw [Real.rpow_sub hrk_pos, Real.rpow_one, div_eq_inv_mul]
      have hcancel : (2 : ℝ) ^ k * (r ^ k) ^ (d - 1) = 1 := by
        rw [pow_ratioOfDim_rpow hd1 k, ← mul_pow]
        norm_num
      calc
        (2 : ℝ) ^ k * (3 * (r ^ k)⁻¹) * ((Real.sqrt 2) ^ d * (r ^ k) ^ d)
            = 3 * (Real.sqrt 2) ^ d * ((2 : ℝ) ^ k * ((r ^ k)⁻¹ * (r ^ k) ^ d)) := by ring
        _ = 3 * (Real.sqrt 2) ^ d * ((2 : ℝ) ^ k * (r ^ k) ^ (d - 1)) := by rw [hsub]
        _ = 3 * (Real.sqrt 2) ^ d := by rw [hcancel, mul_one]
    linarith
  have hμ_le : μH[d] (K1 r) ≤ liminf (fun k => ∑ p : ι k, Metric.ediam (t k p) ^ d) atTop :=
    Measure.hausdorffMeasure_le_liminf_sum d (K1 r) rad hrad_tendsto t
      (Eventually.of_forall hdiam) (Eventually.of_forall hcover)
  have hlim_le : liminf (fun k => ∑ p : ι k, Metric.ediam (t k p) ^ d) atTop ≤
      ENNReal.ofReal (3 * Real.sqrt 2 ^ d) := by
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    rcases eventually_atTop.mp hb with ⟨k, hk⟩
    exact (hk k le_rfl).trans (hbound k)
  exact (hμ_le.trans hlim_le).trans_lt ENNReal.ofReal_lt_top

noncomputable def coinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.count

lemma isProbabilityMeasure_coinMeasure : IsProbabilityMeasure coinMeasure := by
  constructor
  rw [coinMeasure, Measure.smul_apply, smul_eq_mul]
  have huniv : (univ : Set Bool) = {false} ∪ {true} := by
    ext b; cases b <;> simp
  rw [huniv, measure_union (by simp) (measurableSet_singleton _),
    Measure.count_singleton, Measure.count_singleton]
  have htwo : (1 : ℝ≥0∞) + 1 = 2 := one_add_one_eq_two
  rw [htwo]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

lemma coinMeasure_singleton (b : Bool) : coinMeasure {b} = 2⁻¹ := by
  simp [coinMeasure]

noncomputable def bernoulliMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => coinMeasure)

lemma isProbabilityMeasure_bernoulliMeasure : IsProbabilityMeasure bernoulliMeasure := by
  have : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  dsimp [bernoulliMeasure]
  infer_instance

lemma bernoulliMeasure_cylinder (k : ℕ) (w : Fin k → Bool) :
    bernoulliMeasure (cantorCylinder k w) = (2⁻¹ : ℝ≥0∞) ^ k := by
  have : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  let t : ℕ → Set Bool := fun n => if h : n < k then {w ⟨n, h⟩} else univ
  have hcyl : cantorCylinder k w = (Finset.range k : Set ℕ).pi t := by
    ext ω
    simp only [cantorCylinder, mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, t]
    constructor
    · intro h n hn
      simp only [dif_pos hn, mem_singleton_iff]
      exact h ⟨n, hn⟩
    · intro h i
      have hi := h i.1 i.2
      simpa only [dif_pos i.2, mem_singleton_iff] using hi
  have hpi :
      Measure.infinitePi (fun _ : ℕ => coinMeasure) ((Finset.range k : Set ℕ).pi t) =
        ∏ n ∈ Finset.range k, coinMeasure (t n) :=
    Measure.infinitePi_pi (fun _ : ℕ => coinMeasure) (fun _ _ => MeasurableSet.of_discrete)
  rw [hcyl, bernoulliMeasure, hpi]
  have hprod : ∏ n ∈ Finset.range k, coinMeasure (t n) = ∏ _n ∈ Finset.range k, (2⁻¹ : ℝ≥0∞) := by
    refine Finset.prod_congr rfl fun n hn => ?_
    have hnk : n < k := Finset.mem_range.mp hn
    simp [t, hnk, coinMeasure_singleton]
  rw [hprod, Finset.prod_const, Finset.card_range]

noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

lemma isProbabilityMeasure_unitIntervalMeasure : IsProbabilityMeasure unitIntervalMeasure := by
  constructor
  simp [unitIntervalMeasure, Real.volume_Icc]

noncomputable def frostmanMap (r : ℝ) : (ℕ → Bool) × ℝ → Plane :=
  fun p => mkPt (cantorMap r p.1) p.2

lemma measurable_frostmanMap {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Measurable (frostmanMap r) := by
  have hc : Continuous (frostmanMap r) :=
    continuous_mkPt.comp ((continuous_cantorMap hr0 hr1).prodMap continuous_id)
  exact hc.measurable

noncomputable def frostmanMeasure (r : ℝ) : Measure Plane :=
  (bernoulliMeasure.prod unitIntervalMeasure).map (frostmanMap r)

lemma frostmanMeasure_K1 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    frostmanMeasure r (K1 r) = 1 := by
  have := isProbabilityMeasure_bernoulliMeasure
  have := isProbabilityMeasure_unitIntervalMeasure
  have hK1_meas : MeasurableSet (K1 r) := (isCompact_K1 hr0 hr1).isClosed.measurableSet
  rw [frostmanMeasure, Measure.map_apply (measurable_frostmanMap hr0 hr1) hK1_meas]
  have hpre : frostmanMap r ⁻¹' K1 r = univ ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨ω, y⟩
    simp [frostmanMap, K1, mkPt_apply_zero, mkPt_apply_one, cantorSetR]
  rw [hpre, Measure.prod_prod, measure_univ]
  simp [unitIntervalMeasure, Real.volume_Icc]

lemma frostmanMeasure_K1_compl {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    frostmanMeasure r (K1 r)ᶜ = 0 := by
  have := isProbabilityMeasure_bernoulliMeasure
  have := isProbabilityMeasure_unitIntervalMeasure
  have hK1_meas : MeasurableSet (K1 r) := (isCompact_K1 hr0 hr1).isClosed.measurableSet
  have huniv : frostmanMeasure r univ = 1 := by
    rw [frostmanMeasure, Measure.map_apply (measurable_frostmanMap hr0 hr1) MeasurableSet.univ,
      preimage_univ, measure_univ]
  have hcompl := measure_compl hK1_meas (by rw [frostmanMeasure_K1 hr0 hr1]; exact ENNReal.one_ne_top)
  rw [hcompl, huniv, frostmanMeasure_K1 hr0 hr1, tsub_self]

lemma hausdorffMeasure_K1_pos {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    0 < μH[d] (K1 (ratioOfDim d)) := by
  have := isProbabilityMeasure_bernoulliMeasure
  have := isProbabilityMeasure_unitIntervalMeasure
  set r := ratioOfDim d
  have hr0 : 0 < r := ratioOfDim_pos d
  have hr2 : r < 1 / 2 := ratioOfDim_lt_half hd1 hd2
  have hr1 : r < 1 := by linarith
  have h12r_pos : 0 < 1 - 2 * r := by linarith
  have hd0 : 0 < d := by linarith
  let ε₀ : ℝ≥0∞ := ENNReal.ofReal ((1 - 2 * r) / 2)
  have hε₀_pos : 0 < ε₀ := ENNReal.ofReal_pos.mpr (by linarith)
  let C : ℝ := 2 * (1 - 2 * r) ^ (-(d - 1))
  have hC_pos : 0 < C := mul_pos (by norm_num) (Real.rpow_pos_of_pos h12r_pos _)
  let M : ℝ≥0∞ := ENNReal.ofReal C
  have hM_ne_zero : M ≠ 0 := (ENNReal.ofReal_pos.mpr hC_pos).ne'
  have hM_ne_top : M ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle : M⁻¹ • frostmanMeasure r ≤ μH[d] := by
    refine Measure.le_hausdorffMeasure d (M⁻¹ • frostmanMeasure r) ε₀ hε₀_pos fun U hU => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.inv_mul_le_iff hM_ne_zero hM_ne_top]
    by_cases hne : (U ∩ K1 r).Nonempty
    · rcases hne with ⟨z₁, hz₁U, ⟨ω₁, hω₁⟩, hy₁_mem⟩
      have hU_ne_top : Metric.ediam U ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU
      set δ : ℝ := (Metric.ediam U).toReal
      have hδ_nn : 0 ≤ δ := ENNReal.toReal_nonneg
      have hediam_eq : Metric.ediam U = ENNReal.ofReal δ := (ENNReal.ofReal_toReal hU_ne_top).symm
      have hδ_le : δ ≤ (1 - 2 * r) / 2 := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU
        simpa [ε₀, ENNReal.toReal_ofReal (by linarith : 0 ≤ (1 - 2 * r) / 2)] using this
      by_cases hδ0 : δ = 0
      · have hU_sub : U ⊆ {z₁} := by
          intro z hz
          rw [mem_singleton_iff]
          have hed : edist z z₁ ≤ Metric.ediam U := Metric.edist_le_ediam_of_mem hz hz₁U
          rw [hediam_eq, hδ0, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hed
          exact edist_eq_zero.mp hed
        have hsing : frostmanMeasure r {z₁} = 0 := by
          rw [frostmanMeasure,
            Measure.map_apply (measurable_frostmanMap hr0 hr1) (measurableSet_singleton z₁)]
          have hpre_sub : frostmanMap r ⁻¹' {z₁} ⊆ univ ×ˢ {z₁ 1} := by
            rintro ⟨ω, y⟩ h
            rw [mem_preimage, mem_singleton_iff] at h
            refine ⟨mem_univ _, ?_⟩
            have h1 := congr_arg (fun v : Plane => v 1) h
            simpa [frostmanMap, mkPt_apply_one] using h1
          have hzero : (bernoulliMeasure.prod unitIntervalMeasure) (univ ×ˢ {z₁ 1}) = 0 := by
            rw [Measure.prod_prod]
            have hunit0 : unitIntervalMeasure {z₁ 1} = 0 := by
              rw [unitIntervalMeasure, Measure.restrict_apply (measurableSet_singleton _)]
              exact measure_mono_null inter_subset_left (measure_singleton _)
            rw [hunit0, mul_zero]
          exact measure_mono_null hpre_sub hzero
        rw [measure_mono_null hU_sub hsing]
        simp
      · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ0)
        have hex : ∃ n : ℕ, (1 - 2 * r) * r ^ n ≤ δ := by
          have htend : Tendsto (fun n : ℕ => (1 - 2 * r) * r ^ n) atTop (𝓝 0) := by
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul (1 - 2 * r)
          rcases (tendsto_order.mp htend).2 δ hδ_pos |>.exists with ⟨n, hn⟩
          exact ⟨n, hn.le⟩
        classical
        let k := Nat.find hex
        have hk_spec : (1 - 2 * r) * r ^ k ≤ δ := Nat.find_spec hex
        have hk_ne_zero : k ≠ 0 := by
          intro hk0
          have h0 : (1 - 2 * r) * r ^ 0 ≤ δ := by
            have := hk_spec
            rw [hk0] at this
            exact this
          rw [pow_zero, mul_one] at h0
          linarith
        have hk_lt : δ < (1 - 2 * r) * r ^ (k - 1) := by
          have hmin := Nat.find_min hex (Nat.pred_lt hk_ne_zero)
          exact not_le.mp hmin
        let w₁ : Fin k → Bool := fun i => ω₁ i
        let B : Set Plane :=
          box (cantorPrefixSum r k w₁) (cantorPrefixSum r k w₁ + r ^ k) (z₁ 1 - δ) (z₁ 1 + δ)
        have hUK1_sub : U ∩ K1 r ⊆ B := by
          rintro z ⟨hzU, ⟨ω, hω⟩, _⟩
          have hdist : dist z z₁ ≤ δ := by
            have hed : edist z z₁ ≤ Metric.ediam U := Metric.edist_le_ediam_of_mem hzU hz₁U
            rw [edist_dist, hediam_eq] at hed
            exact (ENNReal.ofReal_le_ofReal_iff hδ_nn).mp hed
          constructor
          · let w : Fin k → Bool := fun i => ω i
            have hz0_mem : z 0 ∈ cantorInterval r k w := by
              rw [← hω]
              exact cantorMap_mem_interval hr0 hr1 k ω
            have hz1_mem : z₁ 0 ∈ cantorInterval r k w₁ := by
              rw [← hω₁]
              exact cantorMap_mem_interval hr0 hr1 k ω₁
            have hw_eq : w = w₁ := by
              by_contra hne_w
              have hsep := cantorInterval_sep hr0 hr2 hne_w hz0_mem hz1_mem
              have h0 := abs_sub_le_dist_zero z z₁
              linarith
            rwa [← hw_eq]
          · have h1 := abs_sub_le_dist_one z z₁
            rw [abs_le] at h1
            constructor <;> linarith
        have hU_sub : U ⊆ B ∪ (K1 r)ᶜ := by
          intro z hz
          by_cases hzK : z ∈ K1 r
          · exact Or.inl (hUK1_sub ⟨hz, hzK⟩)
          · exact Or.inr hzK
        have hfm_U : frostmanMeasure r U ≤ frostmanMeasure r B := by
          calc
            frostmanMeasure r U ≤ frostmanMeasure r (B ∪ (K1 r)ᶜ) := measure_mono hU_sub
            _ ≤ frostmanMeasure r B + frostmanMeasure r (K1 r)ᶜ := measure_union_le _ _
            _ = frostmanMeasure r B := by rw [frostmanMeasure_K1_compl hr0 hr1, add_zero]
        have hpre_B : frostmanMap r ⁻¹' B = cantorCylinder k w₁ ×ˢ Icc (z₁ 1 - δ) (z₁ 1 + δ) := by
          ext ⟨ω, y⟩
          simp only [mem_preimage, frostmanMap, B, box, mem_ofPred_eq, mkPt_apply_zero,
            mkPt_apply_one, mem_prod]
          exact and_congr (cantorMap_mem_interval_iff hr0 hr2 k w₁ ω) Iff.rfl
        have hfm_B : frostmanMeasure r B ≤ (2⁻¹ : ℝ≥0∞) ^ k * ENNReal.ofReal (2 * δ) := by
          rw [frostmanMeasure,
            Measure.map_apply (measurable_frostmanMap hr0 hr1) (isClosed_box _ _ _ _).measurableSet,
            hpre_B, Measure.prod_prod, bernoulliMeasure_cylinder]
          gcongr
          have hunit_le : unitIntervalMeasure (Icc (z₁ 1 - δ) (z₁ 1 + δ)) ≤
              volume (Icc (z₁ 1 - δ) (z₁ 1 + δ)) := Measure.restrict_le_self _
          refine hunit_le.trans_eq ?_
          rw [Real.volume_Icc]
          congr 1
          ring
        refine (hfm_U.trans hfm_B).trans ?_
        rw [hediam_eq, ENNReal.ofReal_rpow_of_nonneg hδ_nn hd0.le]
        have hhalf_eq : (2⁻¹ : ℝ≥0∞) ^ k = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
          rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
            ENNReal.ofReal_ofNat]
        rw [hhalf_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC_pos.le]
        apply ENNReal.ofReal_le_ofReal
        have hrk_le : r ^ k ≤ δ / (1 - 2 * r) := (le_div_iff₀ h12r_pos).mpr (by linarith)
        have hpow_le : (1 / 2 : ℝ) ^ k ≤ (δ / (1 - 2 * r)) ^ (d - 1) := by
          rw [← pow_ratioOfDim_rpow hd1 k]
          exact Real.rpow_le_rpow (pow_nonneg hr0.le k) hrk_le (by linarith)
        have hmul_le : (1 / 2 : ℝ) ^ k * (2 * δ) ≤ (δ / (1 - 2 * r)) ^ (d - 1) * (2 * δ) :=
          mul_le_mul_of_nonneg_right hpow_le (by linarith)
        have halg : (δ / (1 - 2 * r)) ^ (d - 1) * (2 * δ) = C * δ ^ d := by
          rw [Real.div_rpow hδ_nn h12r_pos.le, div_eq_mul_inv, ← Real.rpow_neg h12r_pos.le]
          have hδd : δ ^ (d - 1) * δ = δ ^ d := by
            conv_lhs => rhs; rw [← Real.rpow_one δ]
            rw [← Real.rpow_add hδ_pos]
            congr 1
            ring
          dsimp only [C]
          calc
            δ ^ (d - 1) * (1 - 2 * r) ^ (-(d - 1)) * (2 * δ)
                = 2 * (1 - 2 * r) ^ (-(d - 1)) * (δ ^ (d - 1) * δ) := by ring
            _ = 2 * (1 - 2 * r) ^ (-(d - 1)) * δ ^ d := by rw [hδd]
        linarith
    · rw [not_nonempty_iff_eq_empty] at hne
      have hU_sub : U ⊆ (K1 r)ᶜ := fun z hz hzK => by
        have : z ∈ (∅ : Set Plane) := hne ▸ ⟨hz, hzK⟩
        exact this
      rw [measure_mono_null hU_sub (frostmanMeasure_K1_compl hr0 hr1)]
      simp
  have hpos : 0 < (M⁻¹ • frostmanMeasure r) (K1 r) := by
    rw [Measure.smul_apply, smul_eq_mul, frostmanMeasure_K1 hr0 hr1, mul_one]
    exact ENNReal.inv_pos.mpr hM_ne_top
  exact hpos.trans_le (hle (K1 r))

/-! ### Section 3: Volume upper bound on the ε-neighborhood of K₁(r) -/

lemma volume_closedNeighborhood_K1_le {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    volume (OMA.S_mo_445592.closedNeighborhood (K1 (ratioOfDim d)) ε) ≤
      ENNReal.ofReal (18 * ε ^ (2 - d)) := by
  set r := ratioOfDim d
  have hr0 : 0 < r := ratioOfDim_pos d
  have hr2 : r < 1 / 2 := ratioOfDim_lt_half hd1 hd2
  have hr1 : r < 1 := by linarith
  have hex : ∃ n : ℕ, r ^ n ≤ ε := by
    rcases (tendsto_order.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)).2 ε hε0 |>.exists
      with ⟨n, hn⟩
    exact ⟨n, hn.le⟩
  classical
  let k := Nat.find hex
  have hk_spec : r ^ k ≤ ε := Nat.find_spec hex
  have hk_ne_zero : k ≠ 0 := by
    intro hk0
    have h0 : r ^ 0 ≤ ε := hk0 ▸ hk_spec
    rw [pow_zero] at h0
    linarith
  have hk_lt : ε < r ^ (k - 1) := not_le.mp (Nat.find_min hex (Nat.pred_lt hk_ne_zero))
  let cover : (Fin k → Bool) → Set Plane := fun w =>
    box (cantorPrefixSum r k w - ε) (cantorPrefixSum r k w + r ^ k + ε) (-ε) (1 + ε)
  have hsub : OMA.S_mo_445592.closedNeighborhood (K1 r) ε ⊆ ⋃ w : Fin k → Bool, cover w := by
    intro z hz
    rcases (isCompact_K1 hr0 hr1).exists_infDist_eq_dist (K1_nonempty r) z with ⟨q, hqK, hq_dist⟩
    have hdist : dist z q ≤ ε := by
      have : Metric.infDist z (K1 r) ≤ ε := hz
      linarith
    rcases hqK with ⟨⟨ω, hω⟩, hq1_lo, hq1_hi⟩
    refine mem_iUnion.mpr ⟨fun i : Fin k => ω i, ?_, ?_⟩
    · have hq0_mem : q 0 ∈ cantorInterval r k (fun i => ω i) := by
        rw [← hω]
        exact cantorMap_mem_interval hr0 hr1 k ω
      have h0 := abs_sub_le_dist_zero z q
      rw [abs_le] at h0
      constructor <;> linarith [hq0_mem.1, hq0_mem.2]
    · have h1 := abs_sub_le_dist_one z q
      rw [abs_le] at h1
      constructor <;> linarith
  have hvol_le : volume (OMA.S_mo_445592.closedNeighborhood (K1 r) ε) ≤
      ∑ w : Fin k → Bool, volume (cover w) :=
    (measure_mono hsub).trans (measure_iUnion_fintype_le volume cover)
  refine hvol_le.trans ?_
  have hbox_vol : ∀ w : Fin k → Bool, volume (cover w) ≤ ENNReal.ofReal (9 * ε) := by
    intro w
    rw [volume_box]
    rw [show cantorPrefixSum r k w + r ^ k + ε - (cantorPrefixSum r k w - ε) = r ^ k + 2 * ε by ring]
    rw [show 1 + ε - -ε = 1 + 2 * ε by ring]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  calc
    ∑ w : Fin k → Bool, volume (cover w) ≤ ∑ _w : Fin k → Bool, ENNReal.ofReal (9 * ε) :=
      Finset.sum_le_sum fun w _ => hbox_vol w
    _ = (2 : ℝ≥0∞) ^ k * ENNReal.ofReal (9 * ε) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = ENNReal.ofReal ((2 : ℝ) ^ k * (9 * ε)) := by
      have h2k : (2 : ℝ≥0∞) ^ k = ENNReal.ofReal ((2 : ℝ) ^ k) := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      rw [h2k, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (18 * ε ^ (2 - d)) := by
      apply ENNReal.ofReal_le_ofReal
      have hε_rpow : ε ^ (d - 1) ≤ (1 / 2 : ℝ) ^ (k - 1) := by
        rw [← pow_ratioOfDim_rpow hd1 (k - 1)]
        exact Real.rpow_le_rpow hε0.le hk_lt.le (by linarith)
      have h2k_mul : (2 : ℝ) ^ k * ε ^ (d - 1) ≤ 2 := by
        calc
          (2 : ℝ) ^ k * ε ^ (d - 1) ≤ (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k - 1) :=
            mul_le_mul_of_nonneg_left hε_rpow (by positivity)
          _ = 2 := by
            have hk1 : k = (k - 1) + 1 := (Nat.succ_pred_eq_of_ne_zero hk_ne_zero).symm
            conv_lhs => lhs; rw [hk1, pow_succ]
            rw [mul_right_comm, ← mul_pow]
            norm_num
      have hε_split : ε = ε ^ (d - 1) * ε ^ (2 - d) := by
        rw [← Real.rpow_add hε0]
        rw [show d - 1 + (2 - d) = 1 by ring, Real.rpow_one]
      have h2k_ε : (2 : ℝ) ^ k * ε ≤ 2 * ε ^ (2 - d) := by
        calc
          (2 : ℝ) ^ k * ε = (2 : ℝ) ^ k * (ε ^ (d - 1) * ε ^ (2 - d)) := by rw [← hε_split]
          _ = ((2 : ℝ) ^ k * ε ^ (d - 1)) * ε ^ (2 - d) := by ring
          _ ≤ 2 * ε ^ (2 - d) := mul_le_mul_of_nonneg_right h2k_mul (Real.rpow_nonneg hε0.le _)
      linarith

/-! ### Section 4: Countable compact set K₂(α) and its ε-thickening -/

noncomputable def seqS (α : ℝ) (n : ℕ) : ℝ :=
  ((n + 1 : ℝ)) ^ (-α)

def S (α : ℝ) : Set ℝ :=
  insert 0 (range (seqS α))

noncomputable def p0 : Plane :=
  mkPt 3 0

def K2 (α : ℝ) : Set Plane :=
  {z | z 0 - 3 ∈ S α ∧ z 1 ∈ S α}

lemma tendsto_seqS {α : ℝ} (hα0 : 0 < α) :
    Tendsto (seqS α) atTop (𝓝 0) := by
  have hadd : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact (tendsto_rpow_neg_atTop hα0).comp hadd

lemma isCompact_S {α : ℝ} (hα0 : 0 < α) : IsCompact (S α) :=
  (tendsto_seqS hα0).isCompact_insert_range

lemma countable_S (α : ℝ) : (S α).Countable :=
  (countable_range (seqS α)).insert 0

lemma S_subset_Icc {α : ℝ} (hα0 : 0 < α) : S α ⊆ Icc 0 1 := by
  intro x hx
  rcases hx with rfl | ⟨n, rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    constructor
    · exact Real.rpow_nonneg (by linarith) _
    · exact Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith)

lemma K2_eq_image (α : ℝ) :
    K2 α = (fun q : ℝ × ℝ => mkPt (3 + q.1) q.2) '' (S α ×ˢ S α) := by
  ext z
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨(z 0 - 3, z 1), ⟨h0, h1⟩, ?_⟩
    ext i
    fin_cases i
    · simp [mkPt_apply_zero]
    · simp [mkPt_apply_one]
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    simp [K2, mkPt_apply_zero, mkPt_apply_one, hx, hy]

lemma isCompact_K2 {α : ℝ} (hα0 : 0 < α) : IsCompact (K2 α) := by
  rw [K2_eq_image]
  have hcont : Continuous (fun q : ℝ × ℝ => mkPt (3 + q.1) q.2) :=
    continuous_mkPt.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)
  exact ((isCompact_S hα0).prod (isCompact_S hα0)).image hcont

lemma countable_K2 (α : ℝ) : (K2 α).Countable := by
  rw [K2_eq_image]
  exact ((countable_S α).prod (countable_S α)).image _

lemma p0_mem_K2 (α : ℝ) : p0 ∈ K2 α := by
  simp [K2, p0, mkPt_apply_zero, mkPt_apply_one, S]

lemma hausdorffMeasure_K2_zero {d α : ℝ} (hd0 : 0 < d) :
    μH[d] (K2 α) = 0 := by
  have : NullSingletonClass (μH[d] : Measure Plane) := Measure.nullSingletonClass_hausdorff Plane hd0
  rw [← biUnion_of_singleton (K2 α), measure_biUnion_null_iff (countable_K2 α)]
  intro x _
  exact measure_singleton x

lemma rpow_gap_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (-α) - ((n + 1 : ℝ)) ^ (-α) ≤ (n : ℝ) ^ (-(α + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hratio_ge : (1 : ℝ) ≤ ((n : ℝ) + 1) / (n : ℝ) := by
    rw [one_le_div hn_pos]; linarith
  have hpow_le : (((n : ℝ) + 1) / (n : ℝ)) ^ α ≤ ((n : ℝ) + 1) / (n : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hratio_ge hα1.le
  have hmul : ((n : ℝ) + 1) ^ (-α) * (((n : ℝ) + 1) / (n : ℝ)) ^ α ≤
      ((n : ℝ) + 1) ^ (-α) * (((n : ℝ) + 1) / (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hn1_pos.le _)
  have hlhs : ((n : ℝ) + 1) ^ (-α) * (((n : ℝ) + 1) / (n : ℝ)) ^ α = (n : ℝ) ^ (-α) := by
    rw [Real.div_rpow hn1_pos.le hn_pos.le, ← mul_div_assoc, ← Real.rpow_add hn1_pos,
      neg_add_cancel, Real.rpow_zero, one_div, Real.rpow_neg hn_pos.le]
  have hrhs_split : ((n : ℝ) + 1) ^ (-α) * (((n : ℝ) + 1) / (n : ℝ)) =
      ((n : ℝ) + 1) ^ (-α) + ((n : ℝ) + 1) ^ (-α) * (n : ℝ)⁻¹ := by
    field_simp [hn_pos.ne']
  have hmono : ((n : ℝ) + 1) ^ (-α) ≤ (n : ℝ) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hn_pos (by linarith) (by linarith)
  have hcomb : (n : ℝ) ^ (-α) * (n : ℝ)⁻¹ = (n : ℝ) ^ (-(α + 1)) := by
    rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
    congr 1; ring
  have hprod_le : ((n : ℝ) + 1) ^ (-α) * (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(α + 1)) := by
    rw [← hcomb]
    exact mul_le_mul_of_nonneg_right hmono (inv_nonneg.mpr hn_pos.le)
  linarith

lemma approx_S_of_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {N : ℕ} (hN : 1 ≤ N)
    {x : ℝ} (hx0 : 0 ≤ x) (hxN : x ≤ (N : ℝ) ^ (-α)) :
    ∃ s ∈ S α, |x - s| ≤ (N : ℝ) ^ (-(α + 1)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  by_cases hx_zero : x = 0
  · refine ⟨0, mem_insert 0 _, ?_⟩
    rw [hx_zero, sub_self, abs_zero]
    exact Real.rpow_nonneg hN_pos.le _
  · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
    have hex : ∃ m : ℕ, ((m + 1 : ℝ)) ^ (-α) < x :=
      ((tendsto_order.mp (tendsto_seqS hα0)).2 x hx_pos).exists
    classical
    let k := Nat.find hex
    have hk_spec : ((k + 1 : ℝ)) ^ (-α) < x := Nat.find_spec hex
    have hN_le_k : N ≤ k := by
      by_contra hlt
      have hk1_le : (k + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.not_le.mp hlt)
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hle : (N : ℝ) ^ (-α) ≤ ((k + 1 : ℝ)) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hk1_pos hk1_le (by linarith)
      linarith
    have hk1 : 1 ≤ k := hN.trans hN_le_k
    have hk_ge : x ≤ (k : ℝ) ^ (-α) := by
      have hmin := Nat.find_min hex (Nat.sub_lt (by omega) zero_lt_one)
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        rw [Nat.cast_sub hk1, Nat.cast_one]; ring
      change ¬(((k - 1 : ℕ) : ℝ) + 1) ^ (-α) < x at hmin
      rw [hcast] at hmin
      exact not_lt.mp hmin
    refine ⟨(k : ℝ) ^ (-α), mem_insert_of_mem 0 ⟨k - 1, ?_⟩, ?_⟩
    · simp only [seqS]
      congr 1
      rw [Nat.cast_sub hk1, Nat.cast_one]; ring
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      have hgap := rpow_gap_le hα0 hα1 hk1
      have hmono : (k : ℝ) ^ (-(α + 1)) ≤ (N : ℝ) ^ (-(α + 1)) :=
        Real.rpow_le_rpow_of_nonpos hN_pos (by exact_mod_cast hN_le_k) (by linarith)
      linarith

lemma volume_closedNeighborhood_K2_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ENNReal.ofReal ((2 ^ (-(α + α / (α + 1)))) ^ 2 * ε ^ (2 * α / (α + 1))) ≤
      volume (OMA.S_mo_445592.closedNeighborhood (K2 α) ε) := by
  have hαp_pos : 0 < α + 1 := by linarith
  have hε2_pos : 0 < ε / 2 := by linarith
  have hε2_le1 : ε / 2 ≤ 1 := by linarith
  let t : ℝ := (ε / 2) ^ (-(1 / (α + 1)))
  have ht_ge1 : 1 ≤ t :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε2_pos hε2_le1 (by
      exact neg_nonpos.mpr (div_nonneg zero_le_one hαp_pos.le))
  let N : ℕ := Nat.ceil t
  have hN_ge_t : t ≤ (N : ℝ) := Nat.le_ceil t
  have hN_ge1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ (N : ℝ) := ht_ge1.trans hN_ge_t
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hgap_le : (N : ℝ) ^ (-(α + 1)) ≤ ε / 2 := by
    have h1 : (N : ℝ) ^ (-(α + 1)) ≤ t ^ (-(α + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hN_ge_t (by linarith)
    have ht_pow : t ^ (-(α + 1)) = ε / 2 := by
      dsimp only [t]
      rw [← Real.rpow_mul hε2_pos.le]
      have hexp : -(1 / (α + 1)) * -(α + 1) = 1 := by field_simp [hαp_pos.ne']
      rw [hexp, Real.rpow_one]
    linarith
  let L : ℝ := (N : ℝ) ^ (-α)
  have hL_nn : 0 ≤ L := Real.rpow_nonneg hN_pos.le _
  have hbox_sub : box 3 (3 + L) 0 L ⊆ OMA.S_mo_445592.closedNeighborhood (K2 α) ε := by
    intro z hz
    rcases hz with ⟨⟨hz0_lo, hz0_hi⟩, ⟨hz1_lo, hz1_hi⟩⟩
    obtain ⟨s₀, hs₀, hds₀⟩ := approx_S_of_le hα0 hα1 hN_ge1 (by linarith) (by linarith : z 0 - 3 ≤ L)
    obtain ⟨s₁, hs₁, hds₁⟩ := approx_S_of_le hα0 hα1 hN_ge1 hz1_lo hz1_hi
    let q : Plane := mkPt (3 + s₀) s₁
    have hq_mem : q ∈ K2 α := by
      simp [K2, q, mkPt_apply_zero, mkPt_apply_one, hs₀, hs₁]
    have hdist_le : dist z q ≤ ε := by
      have h0 : |z 0 - q 0| ≤ ε / 2 := by
        simpa [q, mkPt_apply_zero, sub_add_eq_sub_sub] using hds₀.trans hgap_le
      have h1 : |z 1 - q 1| ≤ ε / 2 := by
        simpa [q, mkPt_apply_one] using hds₁.trans hgap_le
      have hd := dist_le_of_coord_le h0 h1
      have hsq : Real.sqrt ((ε / 2) ^ 2 + (ε / 2) ^ 2) ≤ ε := by
        rw [Real.sqrt_le_left hε0.le]
        nlinarith
      exact hd.trans hsq
    exact (Metric.infDist_le_dist_of_mem hq_mem).trans hdist_le
  have hvol_ge : volume (box 3 (3 + L) 0 L) ≤
      volume (OMA.S_mo_445592.closedNeighborhood (K2 α) ε) := measure_mono hbox_sub
  refine le_trans ?_ hvol_ge
  rw [volume_box]
  rw [show 3 + L - 3 = L by ring, sub_zero, ← ENNReal.ofReal_mul hL_nn]
  apply ENNReal.ofReal_le_ofReal
  have hN_le : (N : ℝ) ≤ 2 * t := by
    have hceil := Nat.ceil_lt_add_one (by linarith : 0 ≤ t)
    linarith
  have hL_ge : (2 * t) ^ (-α) ≤ L :=
    Real.rpow_le_rpow_of_nonpos hN_pos hN_le (by linarith)
  have h2t_eq : (2 * t) ^ (-α) = 2 ^ (-(α + α / (α + 1))) * ε ^ (α / (α + 1)) := by
    rw [Real.mul_rpow (by norm_num) (by linarith)]
    dsimp only [t]
    rw [← Real.rpow_mul hε2_pos.le]
    have hexp1 : -(1 / (α + 1)) * -α = α / (α + 1) := by ring
    rw [hexp1, Real.div_rpow hε0.le (by norm_num), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have h2pow : (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (-(α / (α + 1))) = 2 ^ (-(α + α / (α + 1))) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    calc
      (2 : ℝ) ^ (-α) * (ε ^ (α / (α + 1)) * 2 ^ (-(α / (α + 1))))
          = ((2 : ℝ) ^ (-α) * 2 ^ (-(α / (α + 1)))) * ε ^ (α / (α + 1)) := by ring
      _ = 2 ^ (-(α + α / (α + 1))) * ε ^ (α / (α + 1)) := by rw [h2pow]
  have hL_ge' : 2 ^ (-(α + α / (α + 1))) * ε ^ (α / (α + 1)) ≤ L := by
    rwa [← h2t_eq]
  have hsq_ge : (2 ^ (-(α + α / (α + 1))) * ε ^ (α / (α + 1))) ^ 2 ≤ L * L := by
    rw [sq]
    exact mul_self_le_mul_self (by positivity) hL_ge'
  have hpow2 : (2 ^ (-(α + α / (α + 1))) * ε ^ (α / (α + 1))) ^ 2 =
      (2 ^ (-(α + α / (α + 1)))) ^ 2 * ε ^ (2 * α / (α + 1)) := by
    rw [mul_pow, ← Real.rpow_natCast (ε ^ (α / (α + 1))) 2,
      ← Real.rpow_mul hε0.le]
    congr 2
    push_cast
    ring
  linarith

/-! ### Section 5: Combined set K = K₁ ∪ K₂, tail estimate, and weak* convergence -/

def Kset (d : ℝ) : Set Plane :=
  K1 (ratioOfDim d) ∪ K2 ((2 - d) / 4)

lemma isCompact_Kset {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) : IsCompact (Kset d) := by
  have hr0 := ratioOfDim_pos d
  have hr1 : ratioOfDim d < 1 := by linarith [ratioOfDim_lt_half hd1 hd2]
  have hα0 : 0 < (2 - d) / 4 := by linarith
  exact (isCompact_K1 hr0 hr1).union (isCompact_K2 hα0)

lemma p0_mem_Kset (d : ℝ) : p0 ∈ Kset d :=
  Or.inr (p0_mem_K2 _)

lemma Kset_nonempty (d : ℝ) : (Kset d).Nonempty :=
  ⟨p0, p0_mem_Kset d⟩

lemma hausdorffMeasure_Kset_eq {d : ℝ} (hd1 : 1 < d) :
    μH[d] (Kset d) = μH[d] (K1 (ratioOfDim d)) := by
  have hzero : μH[d] (K2 ((2 - d) / 4)) = 0 := hausdorffMeasure_K2_zero (by linarith)
  apply le_antisymm
  · calc
      μH[d] (Kset d) ≤ μH[d] (K1 (ratioOfDim d)) + μH[d] (K2 ((2 - d) / 4)) :=
        measure_union_le _ _
      _ = μH[d] (K1 (ratioOfDim d)) := by rw [hzero, add_zero]
  · exact measure_mono subset_union_left

lemma dimH_Kset {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    dimH (Kset d) = ENNReal.ofReal d := by
  let d' : ℝ≥0 := ⟨d, by linarith⟩
  have hd'_coe : (d' : ℝ) = d := rfl
  have hpos : μH[d'] (Kset d) ≠ 0 := by
    rw [hd'_coe, hausdorffMeasure_Kset_eq hd1]
    exact (hausdorffMeasure_K1_pos hd1 hd2).ne'
  have hfin : μH[d'] (Kset d) ≠ ⊤ := by
    rw [hd'_coe, hausdorffMeasure_Kset_eq hd1]
    exact (hausdorffMeasure_K1_lt_top hd1 hd2).ne
  rw [dimH_of_hausdorffMeasure_ne_zero_ne_top hpos hfin]
  exact (ENNReal.ofReal_eq_coe_nnreal (by linarith : 0 ≤ d)).symm

lemma volume_closedNeighborhood_Kset_pos_and_lt_top {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2)
    {ε : ℝ} (hε0 : 0 < ε) :
    0 < volume (OMA.S_mo_445592.closedNeighborhood (Kset d) ε) ∧
      volume (OMA.S_mo_445592.closedNeighborhood (Kset d) ε) < ⊤ := by
  constructor
  · have hball_sub : Metric.ball p0 ε ⊆ OMA.S_mo_445592.closedNeighborhood (Kset d) ε := by
      intro z hz
      exact (Metric.infDist_le_dist_of_mem (p0_mem_Kset d)).trans (Metric.mem_ball.mp hz).le
    exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hε0)).trans_le
      (measure_mono hball_sub)
  · rw [closedNeighborhood_eq_cthickening (Kset_nonempty d) hε0.le]
    exact ((isCompact_Kset hd1 hd2).cthickening).measure_lt_top

lemma Kset_closedNeighborhood_subset_bigBox {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2)
    {ε : ℝ} (hε1 : ε ≤ 1) :
    OMA.S_mo_445592.closedNeighborhood (Kset d) ε ⊆ box (-1) 5 (-1) 2 := by
  have hr0 := ratioOfDim_pos d
  have hr1 : ratioOfDim d < 1 := by linarith [ratioOfDim_lt_half hd1 hd2]
  have hα0 : 0 < (2 - d) / 4 := by linarith
  intro z hz
  rcases (isCompact_Kset hd1 hd2).exists_infDist_eq_dist (Kset_nonempty d) z with ⟨q, hqK, hq_dist⟩
  have hdist : dist z q ≤ ε := by
    have : Metric.infDist z (Kset d) ≤ ε := hz
    linarith
  have h0 := abs_sub_le_dist_zero z q
  have h1 := abs_sub_le_dist_one z q
  rw [abs_le] at h0 h1
  rcases hqK with ⟨⟨ω, hω⟩, hq1_lo, hq1_hi⟩ | ⟨hq0_S, hq1_S⟩
  · have hq0_mem : q 0 ∈ Icc 0 1 := by
      rw [← hω]
      exact cantorMap_mem_Icc hr0 hr1 ω
    constructor <;> constructor <;> linarith [hq0_mem.1, hq0_mem.2]
  · have hq0_Icc := S_subset_Icc hα0 hq0_S
    have hq1_Icc := S_subset_Icc hα0 hq1_S
    constructor <;> constructor <;> linarith [hq0_Icc.1, hq0_Icc.2, hq1_Icc.1, hq1_Icc.2]

lemma volume_tail_Kset_le {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ M : ℕ, ∀ ε : ℝ, 0 < ε → ε < min 1 (δ / 4) →
      volume (OMA.S_mo_445592.closedNeighborhood (Kset d) ε ∩ (Metric.ball p0 δ)ᶜ) ≤
        ENNReal.ofReal (18 * ε ^ (2 - d) + 12 * (M : ℝ) * ε) := by
  set α := (2 - d) / 4
  have hα0 : 0 < α := by dsimp only [α]; linarith
  let M : ℕ := Nat.ceil ((δ / 4) ^ (-(1 / α)))
  refine ⟨M, fun ε hε0 hε_lt => ?_⟩
  have hε1 : ε < 1 := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hεδ : ε < δ / 4 := lt_of_lt_of_le hε_lt (min_le_right _ _)
  let V : Fin M → Set Plane := fun m =>
    box (3 + seqS α m - ε) (3 + seqS α m + ε) (-ε) (1 + ε)
  let H : Fin M → Set Plane := fun m =>
    box (3 - ε) (4 + ε) (seqS α m - ε) (seqS α m + ε)
  have hsub :
      OMA.S_mo_445592.closedNeighborhood (Kset d) ε ∩ (Metric.ball p0 δ)ᶜ ⊆
        OMA.S_mo_445592.closedNeighborhood (K1 (ratioOfDim d)) ε ∪
          ((⋃ m : Fin M, V m) ∪ (⋃ m : Fin M, H m)) := by
    rintro z ⟨hzK, hz_out⟩
    rcases (isCompact_Kset hd1 hd2).exists_infDist_eq_dist (Kset_nonempty d) z with ⟨q, hqK, hq_dist⟩
    have hdist_zq : dist z q ≤ ε := by
      have : Metric.infDist z (Kset d) ≤ ε := hzK
      linarith
    rcases hqK with hq1 | hq2
    · exact Or.inl ((Metric.infDist_le_dist_of_mem hq1).trans hdist_zq)
    · refine Or.inr ?_
      have hdist_zp : δ ≤ dist z p0 := not_lt.mp (by simpa [Metric.mem_ball] using hz_out)
      have hdist_qp : δ / 2 < dist q p0 := by
        have htri := dist_triangle z q p0
        linarith
      rcases hq2 with ⟨hs0_mem, hs1_mem⟩
      set s0 := q 0 - 3
      set s1 := q 1
      have hs0_Icc := S_subset_Icc hα0 hs0_mem
      have hs1_Icc := S_subset_Icc hα0 hs1_mem
      have hbig : δ / 4 ≤ s0 ∨ δ / 4 ≤ s1 := by
        by_contra hboth
        push Not at hboth
        have hd_le : dist q p0 ≤ Real.sqrt ((δ / 4) ^ 2 + (δ / 4) ^ 2) := by
          apply dist_le_of_coord_le
          · rw [p0, mkPt_apply_zero, abs_of_nonneg hs0_Icc.1]
            exact hboth.1.le
          · rw [p0, mkPt_apply_one, sub_zero, abs_of_nonneg hs1_Icc.1]
            exact hboth.2.le
        have hsq_lt : Real.sqrt ((δ / 4) ^ 2 + (δ / 4) ^ 2) < δ / 2 := by
          rw [Real.sqrt_lt' (by linarith)]
          nlinarith
        linarith
      have hindex : ∀ s ∈ S α, δ / 4 ≤ s → ∃ m : Fin M, s = seqS α m := by
        intro s hs hge
        rcases hs with rfl | ⟨m, rfl⟩
        · linarith
        · have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hpow := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < δ / 4) hge
            (neg_nonpos.mpr (div_nonneg zero_le_one hα0.le))
          have hsimp : (((m : ℝ) + 1) ^ (-α)) ^ (-(1 / α)) = (m : ℝ) + 1 := by
            rw [← Real.rpow_mul hm_pos.le]
            have hexp : -α * -(1 / α) = 1 := by field_simp [hα0.ne']
            rw [hexp, Real.rpow_one]
          dsimp only [seqS] at hpow
          rw [hsimp] at hpow
          have hm1_le : (m : ℝ) + 1 ≤ (M : ℝ) := hpow.trans (Nat.le_ceil _)
          have hm_lt : m < M := by
            have : m + 1 ≤ M := by exact_mod_cast hm1_le
            omega
          exact ⟨⟨m, hm_lt⟩, rfl⟩
      have h0 := abs_sub_le_dist_zero z q
      have h1 := abs_sub_le_dist_one z q
      rw [abs_le] at h0 h1
      rcases hbig with hbig0 | hbig1
      · obtain ⟨m, hm_eq⟩ := hindex s0 hs0_mem hbig0
        refine Or.inl (mem_iUnion.mpr ⟨m, ?_, ?_⟩)
        · constructor <;> linarith [hm_eq, h0.1, h0.2]
        · constructor <;> linarith [hs1_Icc.1, hs1_Icc.2, h1.1, h1.2]
      · obtain ⟨m, hm_eq⟩ := hindex s1 hs1_mem hbig1
        refine Or.inr (mem_iUnion.mpr ⟨m, ?_, ?_⟩)
        · constructor <;> linarith [hs0_Icc.1, hs0_Icc.2, h0.1, h0.2]
        · constructor <;> linarith [hm_eq, h1.1, h1.2]
  have hV_vol : ∀ m : Fin M, volume (V m) ≤ ENNReal.ofReal (6 * ε) := by
    intro m
    rw [volume_box]
    rw [show 3 + seqS α m + ε - (3 + seqS α m - ε) = 2 * ε by ring]
    rw [show 1 + ε - -ε = 1 + 2 * ε by ring]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  have hH_vol : ∀ m : Fin M, volume (H m) ≤ ENNReal.ofReal (6 * ε) := by
    intro m
    rw [volume_box]
    rw [show 4 + ε - (3 - ε) = 1 + 2 * ε by ring]
    rw [show seqS α m + ε - (seqS α m - ε) = 2 * ε by ring]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  have hsumV : volume (⋃ m : Fin M, V m) ≤ ENNReal.ofReal (6 * (M : ℝ) * ε) := by
    calc
      volume (⋃ m : Fin M, V m) ≤ ∑ m : Fin M, volume (V m) :=
        measure_iUnion_fintype_le volume V
      _ ≤ ∑ _m : Fin M, ENNReal.ofReal (6 * ε) := Finset.sum_le_sum fun m _ => hV_vol m
      _ = (M : ℝ≥0∞) * ENNReal.ofReal (6 * ε) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal (6 * (M : ℝ) * ε) := by
        rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
        congr 1; ring
  have hsumH : volume (⋃ m : Fin M, H m) ≤ ENNReal.ofReal (6 * (M : ℝ) * ε) := by
    calc
      volume (⋃ m : Fin M, H m) ≤ ∑ m : Fin M, volume (H m) :=
        measure_iUnion_fintype_le volume H
      _ ≤ ∑ _m : Fin M, ENNReal.ofReal (6 * ε) := Finset.sum_le_sum fun m _ => hH_vol m
      _ = (M : ℝ≥0∞) * ENNReal.ofReal (6 * ε) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal (6 * (M : ℝ) * ε) := by
        rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
        congr 1; ring
  calc
    volume (OMA.S_mo_445592.closedNeighborhood (Kset d) ε ∩ (Metric.ball p0 δ)ᶜ)
        ≤ volume (OMA.S_mo_445592.closedNeighborhood (K1 (ratioOfDim d)) ε) +
            (volume (⋃ m : Fin M, V m) + volume (⋃ m : Fin M, H m)) :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_union_le _ _)))
    _ ≤ ENNReal.ofReal (18 * ε ^ (2 - d)) +
          (ENNReal.ofReal (6 * (M : ℝ) * ε) + ENNReal.ofReal (6 * (M : ℝ) * ε)) :=
          add_le_add (volume_closedNeighborhood_K1_le hd1 hd2 hε0 hε1) (add_le_add hsumV hsumH)
    _ = ENNReal.ofReal (18 * ε ^ (2 - d) + 12 * (M : ℝ) * ε) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

lemma tendsto_tail_ratio_zero {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) {δ : ℝ} (hδ0 : 0 < δ) :
    Tendsto
      (fun ε =>
        ((OMA.S_mo_445592.normalizedNeighborhoodMeasure (Kset d) ε) (Metric.ball p0 δ)ᶜ).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  set α := (2 - d) / 4
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hα1 : α < 1 := by dsimp only [α]; linarith
  have hαp_pos : 0 < α + 1 := by linarith
  set c0 : ℝ := (2 ^ (-(α + α / (α + 1)))) ^ 2
  have hc0_pos : 0 < c0 := sq_pos_of_pos (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨M, hM⟩ := volume_tail_Kset_le hd1 hd2 hδ0
  set p1 : ℝ := (2 - d) - 2 * α / (α + 1)
  set p2 : ℝ := 1 - 2 * α / (α + 1)
  have h2α_lt : 2 * α / (α + 1) < 2 * α := by
    rw [div_lt_iff₀ hαp_pos]
    nlinarith
  have hp1_pos : 0 < p1 := by dsimp only [p1, α] at *; linarith
  have hp2_pos : 0 < p2 := by dsimp only [p2, α] at *; linarith
  let bound : ℝ → ℝ := fun ε => (18 / c0) * ε ^ p1 + (12 * (M : ℝ) / c0) * ε ^ p2
  have hbound_tendsto : Tendsto bound (𝓝[>] 0) (𝓝 0) := by
    have ht1 : Tendsto (fun ε : ℝ => ε ^ p1) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun ε : ℝ => ε ^ p1) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ p1)) :=
        ((Real.continuous_rpow_const hp1_pos.le).tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [Real.zero_rpow hp1_pos.ne'] using h
    have ht2 : Tendsto (fun ε : ℝ => ε ^ p2) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun ε : ℝ => ε ^ p2) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ p2)) :=
        ((Real.continuous_rpow_const hp2_pos.le).tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [Real.zero_rpow hp2_pos.ne'] using h
    have h := (ht1.const_mul (18 / c0)).add (ht2.const_mul (12 * (M : ℝ) / c0))
    simpa [bound] using h
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hbound_tendsto
  have hmem : Ioo (0 : ℝ) (min 1 (δ / 4)) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min zero_lt_one (by linarith))
  filter_upwards [hmem] with ε ⟨hε0, hε_lt⟩
  have hε1 : ε < 1 := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hK2_sub : OMA.S_mo_445592.closedNeighborhood (K2 α) ε ⊆
      OMA.S_mo_445592.closedNeighborhood (Kset d) ε := by
    intro z hz
    exact (Metric.infDist_le_infDist_of_subset subset_union_right ⟨p0, p0_mem_K2 α⟩).trans hz
  have hvol_low : ENNReal.ofReal (c0 * ε ^ (2 * α / (α + 1))) ≤
      volume (OMA.S_mo_445592.closedNeighborhood (Kset d) ε) :=
    (volume_closedNeighborhood_K2_ge hα0 hα1 hε0 hε1.le).trans (measure_mono hK2_sub)
  have hvol_hi := hM ε hε0 hε_lt
  obtain ⟨hvol_pos, hvol_fin⟩ := volume_closedNeighborhood_Kset_pos_and_lt_top hd1 hd2 hε0
  have hnum_fin :
      volume (OMA.S_mo_445592.closedNeighborhood (Kset d) ε ∩ (Metric.ball p0 δ)ᶜ) ≠ ⊤ :=
    ne_top_of_le_ne_top hvol_fin.ne (measure_mono inter_subset_left)
  have hmeas_eq :
      ((OMA.S_mo_445592.normalizedNeighborhoodMeasure (Kset d) ε) (Metric.ball p0 δ)ᶜ).toReal =
        (volume (OMA.S_mo_445592.closedNeighborhood (Kset d) ε ∩ (Metric.ball p0 δ)ᶜ)).toReal /
          (volume (OMA.S_mo_445592.closedNeighborhood (Kset d) ε)).toReal := by
    rw [OMA.S_mo_445592.normalizedNeighborhoodMeasure, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply Metric.isOpen_ball.measurableSet.compl, inter_comm,
      ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
  rw [hmeas_eq]
  have hden_ge : c0 * ε ^ (2 * α / (α + 1)) ≤
      (volume (OMA.S_mo_445592.closedNeighborhood (Kset d) ε)).toReal := by
    have := ENNReal.toReal_mono hvol_fin.ne hvol_low
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hnum_le :
      (volume (OMA.S_mo_445592.closedNeighborhood (Kset d) ε ∩ (Metric.ball p0 δ)ᶜ)).toReal ≤
        18 * ε ^ (2 - d) + 12 * (M : ℝ) * ε := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_hi
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hden_pos : 0 < c0 * ε ^ (2 * α / (α + 1)) :=
    mul_pos hc0_pos (Real.rpow_pos_of_pos hε0 _)
  have hdiv_le :
      (volume (OMA.S_mo_445592.closedNeighborhood (Kset d) ε ∩ (Metric.ball p0 δ)ᶜ)).toReal /
        (volume (OMA.S_mo_445592.closedNeighborhood (Kset d) ε)).toReal ≤
        (18 * ε ^ (2 - d) + 12 * (M : ℝ) * ε) / (c0 * ε ^ (2 * α / (α + 1))) :=
    div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
  refine hdiv_le.trans_eq ?_
  rw [add_div]
  have h1 : 18 * ε ^ (2 - d) / (c0 * ε ^ (2 * α / (α + 1))) = (18 / c0) * ε ^ p1 := by
    rw [mul_div_mul_comm, ← Real.rpow_sub hε0]
  have h2 : 12 * (M : ℝ) * ε / (c0 * ε ^ (2 * α / (α + 1))) = (12 * (M : ℝ) / c0) * ε ^ p2 := by
    conv_lhs => lhs; rhs; rw [← Real.rpow_one ε]
    rw [mul_div_mul_comm, ← Real.rpow_sub hε0]
  rw [h1, h2]

lemma weak_tendsto_dirac {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2)
    (f : Plane → ℝ) (hf : Continuous f) :
    Tendsto
      (fun ε => ∫ x, f x ∂OMA.S_mo_445592.normalizedNeighborhoodMeasure (Kset d) ε)
      (𝓝[>] 0) (𝓝 (∫ x, f x ∂Measure.dirac p0)) := by
  rw [integral_dirac]
  rw [Metric.tendsto_nhds]
  intro η hη0
  rcases Metric.continuousAt_iff.mp (hf.continuousAt (x := p0)) (η / 2) (by linarith) with
    ⟨δ, hδ0, hδ⟩
  obtain ⟨C, hC⟩ := (isCompact_box (-1) 5 (-1) 2).exists_bound_of_continuousOn
    (hf.sub (continuous_const (y := f p0))).continuousOn
  set C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htail := tendsto_tail_ratio_zero hd1 hd2 hδ0
  have hlt_tail : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((OMA.S_mo_445592.normalizedNeighborhoodMeasure (Kset d) ε) (Metric.ball p0 δ)ᶜ).toReal <
        η / (2 * C') :=
    (tendsto_order.mp htail).2 (η / (2 * C')) (by positivity)
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [hIoo, hlt_tail] with ε ⟨hε0, hε1⟩ hε_tail
  set Kε := OMA.S_mo_445592.closedNeighborhood (Kset d) ε
  set με := OMA.S_mo_445592.normalizedNeighborhoodMeasure (Kset d) ε
  obtain ⟨hvol_pos, hvol_fin⟩ := volume_closedNeighborhood_Kset_pos_and_lt_top hd1 hd2 hε0
  have hKε_comp : IsCompact Kε := by
    dsimp only [Kε]
    rw [closedNeighborhood_eq_cthickening (Kset_nonempty d) hε0.le]
    exact (isCompact_Kset hd1 hd2).cthickening
  have hprob : IsProbabilityMeasure με := by
    constructor
    rw [show με = (volume Kε)⁻¹ • volume.restrict Kε from rfl]
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hvol_pos.ne' hvol_fin.ne
  have hf_int : Integrable f με := by
    have h1 : IntegrableOn f Kε volume := hf.continuousOn.integrableOn_compact hKε_comp
    exact h1.smul_measure (ENNReal.inv_ne_top.mpr hvol_pos.ne')
  have hsub_eq : (∫ x, f x ∂με) - f p0 = ∫ x, (f x - f p0) ∂με := by
    rw [integral_sub hf_int (integrable_const (f p0)), integral_const]
    simp [measureReal_def]
  rw [Real.dist_eq, hsub_eq]
  have habs_le : |∫ x, (f x - f p0) ∂με| ≤ ∫ x, |f x - f p0| ∂με := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x - f p0)
  let g : Plane → ℝ := fun x => η / 2 + (Metric.ball p0 δ)ᶜ.indicator (fun _ => C') x
  have hg_int : Integrable g με :=
    (integrable_const (η / 2)).add
      ((integrable_const C').indicator Metric.isOpen_ball.measurableSet.compl)
  have hKε_ae : ∀ᵐ x ∂με, x ∈ Kε := by
    rw [ae_iff]
    rw [show με = (volume Kε)⁻¹ • volume.restrict Kε from rfl]
    rw [Measure.smul_apply, smul_eq_mul]
    have hzero : volume.restrict Kε {x | ¬x ∈ Kε} = 0 := by
      change volume.restrict Kε Kεᶜ = 0
      rw [Measure.restrict_apply hKε_comp.isClosed.measurableSet.compl, compl_inter_self,
        measure_empty]
    rw [hzero, mul_zero]
  have hae_le : ∀ᵐ x ∂με, |f x - f p0| ≤ g x := by
    filter_upwards [hKε_ae] with x hxKε
    dsimp only [g]
    by_cases hxB : x ∈ Metric.ball p0 δ
    · have hlt := hδ (Metric.mem_ball.mp hxB)
      rw [Real.dist_eq] at hlt
      have hind : (Metric.ball p0 δ)ᶜ.indicator (fun _ => C') x = 0 :=
        indicator_of_notMem (not_not.mpr hxB) _
      linarith
    · have hxBox : x ∈ box (-1) 5 (-1) 2 := Kset_closedNeighborhood_subset_bigBox hd1 hd2 hε1.le hxKε
      have hbd := hC x hxBox
      rw [Pi.sub_apply, Real.norm_eq_abs] at hbd
      have hind : (Metric.ball p0 δ)ᶜ.indicator (fun _ => C') x = C' :=
        indicator_of_mem hxB _
      have hC_le : C ≤ C' := le_max_left _ _
      linarith
  have hint_le : ∫ x, |f x - f p0| ∂με ≤ ∫ x, g x ∂με :=
    integral_mono_ae (hf_int.sub (integrable_const (f p0))).abs hg_int hae_le
  have hint_g : ∫ x, g x ∂με = η / 2 + (με (Metric.ball p0 δ)ᶜ).toReal * C' := by
    dsimp only [g]
    rw [integral_add (integrable_const _)
      ((integrable_const C').indicator Metric.isOpen_ball.measurableSet.compl)]
    rw [integral_const, integral_indicator_const _ Metric.isOpen_ball.measurableSet.compl]
    simp [measureReal_def, smul_eq_mul]
  have hsecond_lt : (με (Metric.ball p0 δ)ᶜ).toReal * C' < η / 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * C')).mp hε_tail
    linarith
  linarith

end Mo445592Proof

theorem OMA.solution : type_of% @OMA.S_mo_445592.main := by
  intro d hd1 hd2
  refine ⟨Mo445592Proof.Kset d, Measure.dirac Mo445592Proof.p0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Mo445592Proof.isCompact_Kset hd1 hd2
  · exact Mo445592Proof.dimH_Kset hd1 hd2
  · rw [Mo445592Proof.hausdorffMeasure_Kset_eq hd1]
    exact Mo445592Proof.hausdorffMeasure_K1_pos hd1 hd2
  · rw [Mo445592Proof.hausdorffMeasure_Kset_eq hd1]
    exact Mo445592Proof.hausdorffMeasure_K1_lt_top hd1 hd2
  · infer_instance
  · simp [Measure.dirac_apply, Mo445592Proof.p0_mem_Kset]
  · intro ε hε0
    exact Mo445592Proof.volume_closedNeighborhood_Kset_pos_and_lt_top hd1 hd2 hε0
  · intro f hf
    exact Mo445592Proof.weak_tendsto_dirac hd1 hd2 f hf
  · refine ⟨({Mo445592Proof.p0} : Set Mo445592Proof.Plane)ᶜ,
      (measurableSet_singleton _).compl, ?_, ?_⟩
    · simp
    · rw [compl_compl, Measure.restrict_apply (measurableSet_singleton _)]
      have : NullSingletonClass (μH[d] : Measure Mo445592Proof.Plane) :=
        Measure.nullSingletonClass_hausdorff Mo445592Proof.Plane (by linarith)
      exact measure_mono_null inter_subset_left (measure_singleton _)
