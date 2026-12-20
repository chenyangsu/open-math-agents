import OMAStatements.S_mo_361573

/-!
# Proof of mo-361573

We prove `OMA.S_mo_361573.main`, settling Question 2 of MathOverflow 361573 negatively under
the formal kinematic escape criterion of Question 3: even all six shortest opposite-corner
`sqrt 5`-geodesics on the unit cube `[0, 1]^3` simultaneously admit a continuous, exact-length,
non-penetrating, non-self-intersecting, pairwise strand-disjoint escape (with an unobstructed
unit vertical hanging ray attached to the upper junction) to a configuration strictly separated
from `[0, 1]^3` by the horizontal hyperplane `z = 3 / 2`.

Following the explicit piecewise-linear escape blueprint of @NotAnonymous33:
1. In Phase 1 (`τ ∈ [0, 1/2]`, with `s = 2τ ∈ [0, 1]`), the two junctions slide along vertical
   edges from `(0, 0, 0)` and `(1, 1, 1)` to `(0, 0, s/2)` and `(1, 1, 1 - s/2)`. Strands 0, 1,
   3, 4 move along the boundary of `[0, 1]^3` via a four-segment constant-speed `sqrt 5` formula
   (related by `x ↔ y` reflection and central inversion `(x, y, z) ↦ (1 - x, 1 - y, 1 - z)`),
   while Strands 2 and 5 bow smoothly outward along the exterior diagonal `(-d(s), 1 + d(s), 1/2)`
   and `(1 + d(s), -d(s), 1/2)` to maintain exact constant speed `sqrt 5`.
2. At `s = 1`, all six strands avoid the open vertical square prism `(0, 1)^2 × ℝ` (each point
   satisfies `x ≤ 0 ∨ 1 ≤ x ∨ y ≤ 0 ∨ 1 ≤ y`), with all `z`-coordinates nonnegative.
3. In Phase 2 (`τ ∈ [1/2, 1]`, with vertical lift `h = 4τ - 2 ∈ [0, 2]`), the entire net and
   vertical hanging ray translate rigidly upward by `(0, 0, h)`, sliding cleanly off the cube
   until every point of the net and hanging ray lies in `{p | p 2 ≥ 2}`, strictly separated from
   `[0, 1]^3 ⊆ {p | p 2 ≤ 1}` by the plane `z = 3 / 2`.
4. Throughout the entire motion, `x + y` is strictly increasing along every strand (proving
   `Set.InjOn` and disjointness from the vertical hanging ray), and the two affine planes
   `x - y = 0` and `z = s/2 + ((1 - s)/2) * (x + y) + h` partition the open interiors `(0, 1)`
   of the six strands into six pairwise disjoint regions.
-/

namespace OMA.P_mo_361573

open OMA.S_mo_361573

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: Coordinates, Euclidean geometry, and the unit cube -/

private lemma mkPt_zero (x y z : ℝ) : (mkPt x y z) 0 = x := rfl
private lemma mkPt_one (x y z : ℝ) : (mkPt x y z) 1 = y := rfl
private lemma mkPt_two (x y z : ℝ) : (mkPt x y z) 2 = z := rfl

private lemma ext_E3 {p q : E3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

private lemma norm_mkPt (x y z : ℝ) :
    ‖mkPt x y z‖ = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [mkPt, Real.norm_eq_abs, sq_abs]

private lemma dist_mkPt_right (a b c : ℝ) (p : E3) :
    dist (mkPt a b c) p =
      Real.sqrt ((a - p 0) ^ 2 + (b - p 1) ^ 2 + (c - p 2) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [mkPt, Real.dist_eq, sq_abs]

private lemma inner_mkPt (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (mkPt x₁ y₁ z₁) (mkPt x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [mkPt]
  ring

private lemma inner_e3 (p : E3) : inner ℝ (mkPt 0 0 1) p = p 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [mkPt]

private lemma continuous_mkPt {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a => mkPt (f a) (g a) (h a)) := by
  have hpi : Continuous (fun a : α => (![f a, g a, h a] : Fin 3 → ℝ)) := by
    refine continuous_pi fun k => ?_
    fin_cases k
    · exact hf
    · exact hg
    · exact hh
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hpi

private lemma continuous_coord (k : Fin 3) : Continuous (fun p : E3 => p k) :=
  (EuclideanSpace.proj k).continuous

private def openUnitCube : Set E3 :=
  {p | ∀ k : Fin 3, 0 < p k ∧ p k < 1}

private lemma isOpen_openUnitCube : IsOpen openUnitCube := by
  have heq : openUnitCube = ⋂ k : Fin 3, (fun p : E3 => p k) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
    ext p
    simp [openUnitCube, Set.mem_iInter, Set.mem_Ioo]
  rw [heq]
  exact isOpen_iInter_of_finite fun k => isOpen_Ioo.preimage (continuous_coord k)

private lemma isClosed_unitCube : IsClosed unitCube := by
  have heq : unitCube = ⋂ k : Fin 3, (fun p : E3 => p k) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext p
    simp [unitCube, Set.mem_iInter, Set.mem_Icc]
  rw [heq]
  exact isClosed_iInter fun k => isClosed_Icc.preimage (continuous_coord k)

private lemma interior_unitCube_eq : interior unitCube = openUnitCube := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    have hδ : 0 < ε / 2 := by linarith
    intro k
    fin_cases k
    · have h1 : mkPt (p 0 + ε / 2) (p 1) (p 2) ∈ unitCube := by
        apply hball
        rw [Metric.mem_ball, dist_mkPt_right]
        have : (p 0 + ε / 2 - p 0) ^ 2 + (p 1 - p 1) ^ 2 + (p 2 - p 2) ^ 2 = (ε / 2) ^ 2 := by
          ring
        rw [this, Real.sqrt_sq hδ.le]
        linarith
      have h2 : mkPt (p 0 - ε / 2) (p 1) (p 2) ∈ unitCube := by
        apply hball
        rw [Metric.mem_ball, dist_mkPt_right]
        have : (p 0 - ε / 2 - p 0) ^ 2 + (p 1 - p 1) ^ 2 + (p 2 - p 2) ^ 2 = (ε / 2) ^ 2 := by
          ring
        rw [this, Real.sqrt_sq hδ.le]
        linarith
      have h2' := (h2 0).1
      have h1' := (h1 0).2
      simp only [mkPt_zero] at h1' h2'
      change 0 < p 0 ∧ p 0 < 1
      exact ⟨by linarith, by linarith⟩
    · have h1 : mkPt (p 0) (p 1 + ε / 2) (p 2) ∈ unitCube := by
        apply hball
        rw [Metric.mem_ball, dist_mkPt_right]
        have : (p 0 - p 0) ^ 2 + (p 1 + ε / 2 - p 1) ^ 2 + (p 2 - p 2) ^ 2 = (ε / 2) ^ 2 := by
          ring
        rw [this, Real.sqrt_sq hδ.le]
        linarith
      have h2 : mkPt (p 0) (p 1 - ε / 2) (p 2) ∈ unitCube := by
        apply hball
        rw [Metric.mem_ball, dist_mkPt_right]
        have : (p 0 - p 0) ^ 2 + (p 1 - ε / 2 - p 1) ^ 2 + (p 2 - p 2) ^ 2 = (ε / 2) ^ 2 := by
          ring
        rw [this, Real.sqrt_sq hδ.le]
        linarith
      have h2' := (h2 1).1
      have h1' := (h1 1).2
      simp only [mkPt_one] at h1' h2'
      change 0 < p 1 ∧ p 1 < 1
      exact ⟨by linarith, by linarith⟩
    · have h1 : mkPt (p 0) (p 1) (p 2 + ε / 2) ∈ unitCube := by
        apply hball
        rw [Metric.mem_ball, dist_mkPt_right]
        have : (p 0 - p 0) ^ 2 + (p 1 - p 1) ^ 2 + (p 2 + ε / 2 - p 2) ^ 2 = (ε / 2) ^ 2 := by
          ring
        rw [this, Real.sqrt_sq hδ.le]
        linarith
      have h2 : mkPt (p 0) (p 1) (p 2 - ε / 2) ∈ unitCube := by
        apply hball
        rw [Metric.mem_ball, dist_mkPt_right]
        have : (p 0 - p 0) ^ 2 + (p 1 - p 1) ^ 2 + (p 2 - ε / 2 - p 2) ^ 2 = (ε / 2) ^ 2 := by
          ring
        rw [this, Real.sqrt_sq hδ.le]
        linarith
      have h2' := (h2 2).1
      have h1' := (h1 2).2
      simp only [mkPt_two] at h1' h2'
      change 0 < p 2 ∧ p 2 < 1
      exact ⟨by linarith, by linarith⟩
  · refine interior_maximal ?_ isOpen_openUnitCube
    intro p hp k
    exact ⟨(hp k).1.le, (hp k).2.le⟩

private lemma not_mem_interior_unitCube_of_coord {p : E3}
    (h : p 0 ≤ 0 ∨ 1 ≤ p 0 ∨ p 1 ≤ 0 ∨ 1 ≤ p 1 ∨ p 2 ≤ 0 ∨ 1 ≤ p 2) :
    p ∉ interior unitCube := by
  rw [interior_unitCube_eq]
  intro hp
  rcases h with h | h | h | h | h | h
  · linarith [(hp 0).1]
  · linarith [(hp 0).2]
  · linarith [(hp 1).1]
  · linarith [(hp 1).2]
  · linarith [(hp 2).1]
  · linarith [(hp 2).2]

private lemma mem_frontier_unitCube_of_coords {p : E3}
    (h0 : 0 ≤ p 0 ∧ p 0 ≤ 1) (h1 : 0 ≤ p 1 ∧ p 1 ≤ 1) (h2 : 0 ≤ p 2 ∧ p 2 ≤ 1)
    (hb : p 0 ≤ 0 ∨ 1 ≤ p 0 ∨ p 1 ≤ 0 ∨ 1 ≤ p 1 ∨ p 2 ≤ 0 ∨ 1 ≤ p 2) :
    p ∈ frontier unitCube := by
  rw [frontier, isClosed_unitCube.closure_eq]
  refine ⟨?_, not_mem_interior_unitCube_of_coord hb⟩
  intro k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

/-! ## Section 2: Intrinsic arc length (`eVariationOn`) helpers -/

private lemma eVariationOn_affine_Icc (p v : E3) {a b : ℝ} (hab : a ≤ b) :
    eVariationOn (fun t : ℝ => p + t • v) (Set.Icc a b) =
      ENNReal.ofReal ((b - a) * ‖v‖) := by
  apply le_antisymm
  · have hlip : LipschitzOnWith ‖v‖₊ (fun t : ℝ => p + t • v) (Set.Icc a b) := by
      intro x _ y _
      rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
      have hsub : (p + x • v) - (p + y • v) = (x - y) • v := by module
      rw [hsub, norm_smul, Real.norm_eq_abs, ← ENNReal.ofReal_coe_nnreal,
        coe_nnnorm, ← ENNReal.ofReal_mul (norm_nonneg v), mul_comm ‖v‖]
    have hcomp := hlip.comp_eVariationOn_le (g := id) (s := Set.Icc a b) (Set.mapsTo_id _)
    simpa only [Function.comp_id, eVariationOn_id_Icc, ← ENNReal.ofReal_coe_nnreal,
      coe_nnnorm, ← ENNReal.ofReal_mul (norm_nonneg v), mul_comm ‖v‖] using hcomp
  · have hle := eVariationOn.edist_le (fun t : ℝ => p + t • v)
      (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    have hed : edist (p + a • v) (p + b • v) = ENNReal.ofReal ((b - a) * ‖v‖) := by
      rw [edist_dist, dist_eq_norm]
      have hsub : (p + a • v) - (p + b • v) = (-(b - a)) • v := by module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hed ▸ hle

private lemma eVariationOn_Icc_split (f : ℝ → E3) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    eVariationOn f (Set.Icc a c) =
      eVariationOn f (Set.Icc a b) + eVariationOn f (Set.Icc b c) := by
  have h := eVariationOn.Icc_add_Icc f (s := Set.Icc a c) hab hbc ⟨hab, hbc⟩
  have h1 : Set.Icc a c ∩ Set.Icc a b = Set.Icc a b :=
    Set.inter_eq_right.mpr (Set.Icc_subset_Icc_right hbc)
  have h2 : Set.Icc a c ∩ Set.Icc b c = Set.Icc b c :=
    Set.inter_eq_right.mpr (Set.Icc_subset_Icc_left hab)
  have h3 : Set.Icc a c ∩ Set.Icc a c = Set.Icc a c := Set.inter_self _
  rw [h1, h2, h3] at h
  exact h.symm

private lemma eVariationOn_isometry_comp {f : ℝ → E3} {T : E3 → E3} (hT : Isometry T)
    (s : Set ℝ) : eVariationOn (fun t => T (f t)) s = eVariationOn f s := by
  simp only [eVariationOn, hT.edist_eq]

private lemma eVariationOn_comp_one_sub (f : ℝ → E3) :
    eVariationOn (fun t : ℝ => f (1 - t)) (Set.Icc (0 : ℝ) 1) =
      eVariationOn f (Set.Icc (0 : ℝ) 1) := by
  have hanti : AntitoneOn (fun t : ℝ => 1 - t) (Set.Icc (0 : ℝ) 1) := by
    intro x _ y _ hxy
    linarith
  have himg : (fun t : ℝ => 1 - t) '' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hx0, hx1⟩
      exact ⟨1 - x, ⟨by linarith, by linarith⟩, by ring⟩
  simpa [Function.comp_def, himg] using
    eVariationOn.comp_eq_of_antitoneOn f (fun t : ℝ => 1 - t) hanti

/-! ## Section 3: Cube symmetries (`swapXY` and `invertCube`) -/

private def swapXY (p : E3) : E3 :=
  mkPt (p 1) (p 0) (p 2)

private def invertCube (p : E3) : E3 :=
  mkPt (1 - p 0) (1 - p 1) (1 - p 2)

private lemma isometry_swapXY : Isometry swapXY := by
  rw [isometry_iff_dist_eq]
  intro p q
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [swapXY, mkPt_zero, mkPt_one, mkPt_two]
  congr 1
  ring

private lemma isometry_invertCube : Isometry invertCube := by
  rw [isometry_iff_dist_eq]
  intro p q
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [invertCube, mkPt_zero, mkPt_one, mkPt_two, Real.dist_eq]
  congr 1
  have h0 : (1 - p 0 - (1 - q 0)) ^ 2 = (p 0 - q 0) ^ 2 := by ring
  have h1 : (1 - p 1 - (1 - q 1)) ^ 2 = (p 1 - q 1) ^ 2 := by ring
  have h2 : (1 - p 2 - (1 - q 2)) ^ 2 = (p 2 - q 2) ^ 2 := by ring
  simp only [sq_abs, h0, h1, h2]

private lemma swapXY_mem_frontier {p : E3} (hp : p ∈ frontier unitCube) :
    swapXY p ∈ frontier unitCube := by
  rw [frontier, isClosed_unitCube.closure_eq, interior_unitCube_eq] at hp ⊢
  refine ⟨?_, ?_⟩
  · intro k
    fin_cases k
    · exact hp.1 1
    · exact hp.1 0
    · exact hp.1 2
  · intro h
    apply hp.2
    intro k
    fin_cases k
    · exact h 1
    · exact h 0
    · exact h 2

private lemma invertCube_mem_frontier {p : E3} (hp : p ∈ frontier unitCube) :
    invertCube p ∈ frontier unitCube := by
  rw [frontier, isClosed_unitCube.closure_eq, interior_unitCube_eq] at hp ⊢
  refine ⟨?_, ?_⟩
  · intro k
    fin_cases k
    · change 0 ≤ 1 - p 0 ∧ 1 - p 0 ≤ 1
      exact ⟨by linarith [(hp.1 0).2], by linarith [(hp.1 0).1]⟩
    · change 0 ≤ 1 - p 1 ∧ 1 - p 1 ≤ 1
      exact ⟨by linarith [(hp.1 1).2], by linarith [(hp.1 1).1]⟩
    · change 0 ≤ 1 - p 2 ∧ 1 - p 2 ≤ 1
      exact ⟨by linarith [(hp.1 2).2], by linarith [(hp.1 2).1]⟩
  · intro h
    apply hp.2
    intro k
    fin_cases k
    · have h0 := h 0; simp only [invertCube, mkPt_zero] at h0
      change 0 < p 0 ∧ p 0 < 1
      exact ⟨by linarith, by linarith⟩
    · have h1 := h 1; simp only [invertCube, mkPt_one] at h1
      change 0 < p 1 ∧ p 1 < 1
      exact ⟨by linarith, by linarith⟩
    · have h2 := h 2; simp only [invertCube, mkPt_two] at h2
      change 0 < p 2 ∧ p 2 < 1
      exact ⟨by linarith, by linarith⟩

/-! ## Section 4: Phase 1 Strand 0 (four-segment exact `sqrt 5` motion on `∂[0,1]^3`) -/

private noncomputable def phase1Strand0 (s t : ℝ) : E3 :=
  mkPt (min (2 * t) 1)
       (max 0 (max (t - s / 2) (2 * t - 1)))
       (max (s / 2 - t) (max 0 (min (2 * t - 1) (t - s / 2))))

private lemma continuous_phase1Strand0 :
    Continuous (fun p : ℝ × ℝ => phase1Strand0 p.1 p.2) := by
  refine continuous_mkPt ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · fun_prop

private lemma phase1Strand0_t0 {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    phase1Strand0 s 0 = mkPt 0 0 (s / 2) := by
  rcases hs with ⟨hs0, hs1⟩
  refine ext_E3 ?_ ?_ ?_
  · simp only [phase1Strand0, mkPt_zero]
    rw [min_eq_left (by linarith)]
    ring
  · simp only [phase1Strand0, mkPt_one]
    rw [max_eq_left (max_le (by linarith) (by linarith))]
  · simp only [phase1Strand0, mkPt_two]
    have hmin : min (2 * (0 : ℝ) - 1) (0 - s / 2) ≤ 0 := le_trans (min_le_left _ _) (by linarith)
    rw [max_eq_left hmin, max_eq_left (by linarith)]
    ring

private lemma phase1Strand0_t1 {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    phase1Strand0 s 1 = mkPt 1 1 (1 - s / 2) := by
  rcases hs with ⟨hs0, hs1⟩
  refine ext_E3 ?_ ?_ ?_
  · simp only [phase1Strand0, mkPt_zero]
    rw [min_eq_right (by linarith)]
  · simp only [phase1Strand0, mkPt_one]
    have hinner : max (1 - s / 2) (2 * (1 : ℝ) - 1) = 2 * 1 - 1 := max_eq_right (by linarith)
    rw [hinner, max_eq_right (by linarith)]
    ring
  · simp only [phase1Strand0, mkPt_two]
    have hmin : min (2 * (1 : ℝ) - 1) (1 - s / 2) = 1 - s / 2 := min_eq_right (by linarith)
    have hinner : max (0 : ℝ) (1 - s / 2) = 1 - s / 2 := max_eq_right (by linarith)
    rw [hmin, hinner, max_eq_right (by linarith)]

private lemma phase1Strand0_seg1 {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) (s / 2)) :
    phase1Strand0 s t = mkPt 0 0 (s / 2) + t • mkPt 2 0 (-1) := by
  rcases hs with ⟨hs0, hs1⟩
  rcases ht with ⟨ht0, ht1⟩
  refine ext_E3 ?_ ?_ ?_
  · simp only [phase1Strand0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]
    rw [min_eq_left (by linarith)]
    ring
  · simp only [phase1Strand0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]
    rw [max_eq_left (max_le (by linarith) (by linarith))]
    ring
  · simp only [phase1Strand0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_two]
    have hmin : min (2 * t - 1) (t - s / 2) ≤ 0 := le_trans (min_le_right _ _) (by linarith)
    rw [max_eq_left hmin, max_eq_left (by linarith)]
    ring

private lemma phase1Strand0_seg2 {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (s / 2) (1 / 2)) :
    phase1Strand0 s t = mkPt 0 (-s / 2) 0 + t • mkPt 2 1 0 := by
  rcases hs with ⟨hs0, hs1⟩
  rcases ht with ⟨ht0, ht1⟩
  refine ext_E3 ?_ ?_ ?_
  · simp only [phase1Strand0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]
    rw [min_eq_left (by linarith)]
    ring
  · simp only [phase1Strand0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]
    have hinner : max (t - s / 2) (2 * t - 1) = t - s / 2 := max_eq_left (by linarith)
    rw [hinner, max_eq_right (by linarith)]
    ring
  · simp only [phase1Strand0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_two]
    have hmin : min (2 * t - 1) (t - s / 2) ≤ 0 := le_trans (min_le_left _ _) (by linarith)
    rw [max_eq_left hmin, max_eq_right (by linarith)]
    ring

private lemma phase1Strand0_seg3 {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (1 / 2) (1 - s / 2)) :
    phase1Strand0 s t = mkPt 1 (-s / 2) (-1) + t • mkPt 0 1 2 := by
  rcases hs with ⟨hs0, hs1⟩
  rcases ht with ⟨ht0, ht1⟩
  refine ext_E3 ?_ ?_ ?_
  · simp only [phase1Strand0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]
    rw [min_eq_right (by linarith)]
    ring
  · simp only [phase1Strand0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]
    have hinner : max (t - s / 2) (2 * t - 1) = t - s / 2 := max_eq_left (by linarith)
    rw [hinner, max_eq_right (by linarith)]
    ring
  · simp only [phase1Strand0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_two]
    have hmin : min (2 * t - 1) (t - s / 2) = 2 * t - 1 := min_eq_left (by linarith)
    have hinner : max (0 : ℝ) (2 * t - 1) = 2 * t - 1 := max_eq_right (by linarith)
    rw [hmin, hinner, max_eq_right (by linarith)]
    ring

private lemma phase1Strand0_seg4 {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (1 - s / 2) 1) :
    phase1Strand0 s t = mkPt 1 (-1) (-s / 2) + t • mkPt 0 2 1 := by
  rcases hs with ⟨hs0, hs1⟩
  rcases ht with ⟨ht0, ht1⟩
  refine ext_E3 ?_ ?_ ?_
  · simp only [phase1Strand0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]
    rw [min_eq_right (by linarith)]
    ring
  · simp only [phase1Strand0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]
    have hinner : max (t - s / 2) (2 * t - 1) = 2 * t - 1 := max_eq_right (by linarith)
    rw [hinner, max_eq_right (by linarith)]
    ring
  · simp only [phase1Strand0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_two]
    have hmin : min (2 * t - 1) (t - s / 2) = t - s / 2 := min_eq_right (by linarith)
    have hinner : max (0 : ℝ) (t - s / 2) = t - s / 2 := max_eq_right (by linarith)
    rw [hmin, hinner, max_eq_right (by linarith)]
    ring

private lemma phase1Strand0_zero_s {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    phase1Strand0 0 t = cubeGeodesic 0 t := by
  rcases ht with ⟨ht0, ht1⟩
  have hs0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  unfold cubeGeodesic
  split_ifs with hhalf
  · rw [phase1Strand0_seg2 hs0 ⟨by linarith, hhalf⟩]
    refine ext_E3 ?_ ?_ ?_ <;>
      simp [geodesicMidpoint, mkPt] <;> ring
  · push Not at hhalf
    rw [phase1Strand0_seg3 hs0 ⟨hhalf.le, by linarith⟩]
    refine ext_E3 ?_ ?_ ?_ <;>
      simp [geodesicMidpoint, corner1, mkPt] <;> ring

private lemma eVariationOn_phase1Strand0 {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    eVariationOn (phase1Strand0 s) (Set.Icc (0 : ℝ) 1) = ENNReal.ofReal (Real.sqrt 5) := by
  rcases hs with ⟨hs0, hs1⟩
  have ha : (0 : ℝ) ≤ s / 2 := by linarith
  have hb : s / 2 ≤ 1 / 2 := by linarith
  have hc : (1 / 2 : ℝ) ≤ 1 - s / 2 := by linarith
  have hd : 1 - s / 2 ≤ 1 := by linarith
  rw [eVariationOn_Icc_split _ (by linarith : (0 : ℝ) ≤ 1 / 2) (by linarith : (1 / 2 : ℝ) ≤ 1),
      eVariationOn_Icc_split _ ha hb,
      eVariationOn_Icc_split _ hc hd]
  have h1 : eVariationOn (phase1Strand0 s) (Set.Icc 0 (s / 2)) =
      ENNReal.ofReal ((s / 2 - 0) * Real.sqrt 5) := by
    rw [eVariationOn.congr (fun t ht => phase1Strand0_seg1 ⟨hs0, hs1⟩ ht),
        eVariationOn_affine_Icc _ _ ha, norm_mkPt]
    norm_num
  have h2 : eVariationOn (phase1Strand0 s) (Set.Icc (s / 2) (1 / 2)) =
      ENNReal.ofReal ((1 / 2 - s / 2) * Real.sqrt 5) := by
    rw [eVariationOn.congr (fun t ht => phase1Strand0_seg2 ⟨hs0, hs1⟩ ht),
        eVariationOn_affine_Icc _ _ hb, norm_mkPt]
    norm_num
  have h3 : eVariationOn (phase1Strand0 s) (Set.Icc (1 / 2) (1 - s / 2)) =
      ENNReal.ofReal ((1 - s / 2 - 1 / 2) * Real.sqrt 5) := by
    rw [eVariationOn.congr (fun t ht => phase1Strand0_seg3 ⟨hs0, hs1⟩ ht),
        eVariationOn_affine_Icc _ _ hc, norm_mkPt]
    norm_num
  have h4 : eVariationOn (phase1Strand0 s) (Set.Icc (1 - s / 2) 1) =
      ENNReal.ofReal ((1 - (1 - s / 2)) * Real.sqrt 5) := by
    rw [eVariationOn.congr (fun t ht => phase1Strand0_seg4 ⟨hs0, hs1⟩ ht),
        eVariationOn_affine_Icc _ _ hd, norm_mkPt]
    norm_num
  rw [h1, h2, h3, h4]
  have hsq : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  rw [← ENNReal.ofReal_add (by positivity) (by nlinarith),
      ← ENNReal.ofReal_add (by nlinarith) (by nlinarith),
      ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
  congr 1
  ring

private lemma phase1Strand0_mem_frontier {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    phase1Strand0 s t ∈ frontier unitCube := by
  rcases hs with ⟨hs0, hs1⟩
  rcases ht with ⟨ht0, ht1⟩
  by_cases h1 : t ≤ s / 2
  · rw [phase1Strand0_seg1 ⟨hs0, hs1⟩ ⟨ht0, h1⟩]
    refine mem_frontier_unitCube_of_coords ?_ ?_ ?_ ?_
    · simp [mkPt]; constructor <;> linarith
    · simp [mkPt]
    · simp [mkPt]; constructor <;> linarith
    · simp [mkPt]
  · push Not at h1
    by_cases h2 : t ≤ 1 / 2
    · rw [phase1Strand0_seg2 ⟨hs0, hs1⟩ ⟨h1.le, h2⟩]
      refine mem_frontier_unitCube_of_coords ?_ ?_ ?_ ?_
      · simp [mkPt]; constructor <;> linarith
      · simp [mkPt]; constructor <;> linarith
      · simp [mkPt]
      · simp [mkPt]
    · push Not at h2
      by_cases h3 : t ≤ 1 - s / 2
      · rw [phase1Strand0_seg3 ⟨hs0, hs1⟩ ⟨h2.le, h3⟩]
        refine mem_frontier_unitCube_of_coords ?_ ?_ ?_ ?_
        · simp [mkPt]
        · simp [mkPt]; constructor <;> linarith
        · simp [mkPt]; constructor <;> linarith
        · simp [mkPt]
      · push Not at h3
        rw [phase1Strand0_seg4 ⟨hs0, hs1⟩ ⟨h3.le, ht1⟩]
        refine mem_frontier_unitCube_of_coords ?_ ?_ ?_ ?_
        · simp [mkPt]
        · simp [mkPt]; constructor <;> linarith
        · simp [mkPt]; constructor <;> linarith
        · simp [mkPt]

private lemma phase1Strand0_s1_props {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((phase1Strand0 1 t) 1 = 0 ∨ (phase1Strand0 1 t) 0 = 1) ∧
    0 ≤ (phase1Strand0 1 t) 2 ∧ (phase1Strand0 1 t) 2 ≤ 1 / 2 := by
  rcases ht with ⟨ht0, ht1⟩
  have hs1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  by_cases h : t ≤ 1 / 2
  · rw [phase1Strand0_seg1 hs1 ⟨ht0, by linarith⟩]
    simp [mkPt]
    constructor <;> linarith
  · push Not at h
    rw [phase1Strand0_seg4 hs1 ⟨by linarith, ht1⟩]
    simp [mkPt]
    constructor <;> linarith

private lemma strictMonoOn_sumXY_phase1Strand0 {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    StrictMonoOn (fun t => (phase1Strand0 s t) 0 + (phase1Strand0 s t) 1) (Set.Icc (0 : ℝ) 1) := by
  rcases hs with ⟨hs0, hs1⟩
  intro t₁ ht₁ t₂ ht₂ hlt
  simp only [phase1Strand0, mkPt_zero, mkPt_one]
  have hy_le : max (0 : ℝ) (max (t₁ - s / 2) (2 * t₁ - 1)) ≤
      max (0 : ℝ) (max (t₂ - s / 2) (2 * t₂ - 1)) := by
    apply max_le_max_left
    exact max_le_max (by linarith) (by linarith)
  by_cases h : t₁ < 1 / 2
  · have hx_lt : min (2 * t₁) 1 < min (2 * t₂) 1 := by
      rw [min_eq_left (by linarith)]
      exact lt_min (by linarith) (by linarith)
    linarith
  · push Not at h
    have hx1 : min (2 * t₁) 1 = 1 := min_eq_right (by linarith)
    have hx2 : min (2 * t₂) 1 = 1 := min_eq_right (by linarith)
    have hy1 : max (0 : ℝ) (max (t₁ - s / 2) (2 * t₁ - 1)) =
        max (t₁ - s / 2) (2 * t₁ - 1) :=
      max_eq_right (le_trans (by linarith : (0 : ℝ) ≤ t₁ - s / 2) (le_max_left _ _))
    have hy2 : max (0 : ℝ) (max (t₂ - s / 2) (2 * t₂ - 1)) =
        max (t₂ - s / 2) (2 * t₂ - 1) :=
      max_eq_right (le_trans (by linarith : (0 : ℝ) ≤ t₂ - s / 2) (le_max_left _ _))
    have hy_lt : max (t₁ - s / 2) (2 * t₁ - 1) < max (t₂ - s / 2) (2 * t₂ - 1) := by
      rw [max_lt_iff]
      exact ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
             lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
    linarith

private lemma phase1Strand0_x_gt_y {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (phase1Strand0 s t) 1 < (phase1Strand0 s t) 0 := by
  rcases hs with ⟨hs0, hs1⟩
  rcases ht with ⟨ht0, ht1⟩
  simp only [phase1Strand0, mkPt_zero, mkPt_one]
  rw [max_lt_iff, max_lt_iff, lt_min_iff, lt_min_iff, lt_min_iff]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma phase1Strand0_z_lt_plane {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (phase1Strand0 s t) 2 <
      s / 2 + (1 - s) / 2 * ((phase1Strand0 s t) 0 + (phase1Strand0 s t) 1) := by
  rcases hs with ⟨hs0, hs1⟩
  rcases ht with ⟨ht0, ht1⟩
  by_cases h1 : t ≤ s / 2
  · rw [phase1Strand0_seg1 ⟨hs0, hs1⟩ ⟨ht0.le, h1⟩]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one, mkPt_two]
    nlinarith
  · push Not at h1
    by_cases h2 : t ≤ 1 / 2
    · rw [phase1Strand0_seg2 ⟨hs0, hs1⟩ ⟨h1.le, h2⟩]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one, mkPt_two]
      nlinarith
    · push Not at h2
      by_cases h3 : t ≤ 1 - s / 2
      · rw [phase1Strand0_seg3 ⟨hs0, hs1⟩ ⟨h2.le, h3⟩]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one, mkPt_two]
        have hdiff :
            s / 2 + (1 - s) / 2 * ((1 + t * 0) + (-s / 2 + t * 1)) - (-1 + t * 2) =
              s ^ 2 / 2 + ((3 + s) / 2) * (1 - s / 2 - t) := by ring
        have hpos : 0 < s ^ 2 / 2 + ((3 + s) / 2) * (1 - s / 2 - t) := by
          rcases eq_or_lt_of_le hs0 with rfl | hs_pos
          · nlinarith
          · nlinarith
        linarith
      · push Not at h3
        rw [phase1Strand0_seg4 ⟨hs0, hs1⟩ ⟨h3.le, ht1.le⟩]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one, mkPt_two]
        nlinarith

/-! ## Section 5: Phase 1 Strand 2 (taut exterior bowing motion of exact length `sqrt 5`) -/

private noncomputable def bowOffset (s : ℝ) : ℝ :=
  let u := max 0 (min s 1)
  (-1 + Real.sqrt (1 + u * (2 - u) / 2)) / 2

private lemma continuous_bowOffset : Continuous bowOffset := by
  unfold bowOffset
  fun_prop

private lemma bowOffset_nonneg (s : ℝ) : 0 ≤ bowOffset s := by
  unfold bowOffset
  set u := max (0 : ℝ) (min s 1)
  have hu0 : 0 ≤ u := le_max_left _ _
  have hu1 : u ≤ 1 := max_le zero_le_one (min_le_right _ _)
  have h1 : (1 : ℝ) ≤ 1 + u * (2 - u) / 2 := by nlinarith
  have hsq : (1 : ℝ) ≤ Real.sqrt (1 + u * (2 - u) / 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + u * (2 - u) / 2) := Real.sqrt_le_sqrt h1
  linarith

private lemma bowOffset_zero : bowOffset 0 = 0 := by
  unfold bowOffset
  norm_num

private lemma bowOffset_norm_sq {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (-2 * bowOffset s) ^ 2 + (2 + 2 * bowOffset s) ^ 2 + (1 - s) ^ 2 = 5 := by
  rcases hs with ⟨hs0, hs1⟩
  have hu : max (0 : ℝ) (min s 1) = s := by
    rw [min_eq_left hs1, max_eq_right hs0]
  have hrad : 0 ≤ 1 + s * (2 - s) / 2 := by nlinarith
  have hd : 2 * bowOffset s + 1 = Real.sqrt (1 + s * (2 - s) / 2) := by
    unfold bowOffset
    rw [hu]
    ring
  have hsq : (2 * bowOffset s + 1) ^ 2 = 1 + s * (2 - s) / 2 := by
    rw [hd, Real.sq_sqrt hrad]
  nlinarith

private noncomputable def phase1Strand2 (s t : ℝ) : E3 :=
  mkPt (max 0 (2 * t - 1) - (1 - |2 * t - 1|) * bowOffset s)
       (min (2 * t) 1 + (1 - |2 * t - 1|) * bowOffset s)
       (s / 2 + (1 - s) * t)

private lemma continuous_phase1Strand2 :
    Continuous (fun p : ℝ × ℝ => phase1Strand2 p.1 p.2) := by
  refine continuous_mkPt ?_ ?_ ?_
  · have hbow : Continuous (fun p : ℝ × ℝ => bowOffset p.1) :=
      continuous_bowOffset.comp continuous_fst
    fun_prop
  · have hbow : Continuous (fun p : ℝ × ℝ => bowOffset p.1) :=
      continuous_bowOffset.comp continuous_fst
    fun_prop
  · fun_prop

private lemma phase1Strand2_t0 (s : ℝ) :
    phase1Strand2 s 0 = mkPt 0 0 (s / 2) := by
  refine ext_E3 ?_ ?_ ?_ <;> simp [phase1Strand2, mkPt]

private lemma phase1Strand2_t1 (s : ℝ) :
    phase1Strand2 s 1 = mkPt 1 1 (1 - s / 2) := by
  refine ext_E3 ?_ ?_ ?_
  · simp [phase1Strand2, mkPt]; norm_num
  · simp [phase1Strand2, mkPt]; norm_num
  · simp [phase1Strand2, mkPt]; ring

private lemma phase1Strand2_seg1 {s t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    phase1Strand2 s t =
      mkPt 0 0 (s / 2) + t • mkPt (-2 * bowOffset s) (2 + 2 * bowOffset s) (1 - s) := by
  rcases ht with ⟨ht0, ht1⟩
  have habs : |2 * t - 1| = 1 - 2 * t := by
    rw [abs_of_nonpos (by linarith)]
    ring
  refine ext_E3 ?_ ?_ ?_
  · simp only [phase1Strand2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]
    rw [max_eq_left (by linarith), habs]
    ring
  · simp only [phase1Strand2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]
    rw [min_eq_left (by linarith), habs]
    ring
  · simp only [phase1Strand2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_two]
    ring

private lemma phase1Strand2_seg2 {s t : ℝ} (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1) :
    phase1Strand2 s t =
      mkPt (-(1 + 2 * bowOffset s)) (1 + 2 * bowOffset s) (s / 2) +
        t • mkPt (2 + 2 * bowOffset s) (-2 * bowOffset s) (1 - s) := by
  rcases ht with ⟨ht0, ht1⟩
  have habs : |2 * t - 1| = 2 * t - 1 := abs_of_nonneg (by linarith)
  refine ext_E3 ?_ ?_ ?_
  · simp only [phase1Strand2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]
    rw [max_eq_right (by linarith), habs]
    ring
  · simp only [phase1Strand2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]
    rw [min_eq_right (by linarith), habs]
    ring
  · simp only [phase1Strand2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_two]
    ring

private lemma phase1Strand2_zero_s {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    phase1Strand2 0 t = cubeGeodesic 2 t := by
  rcases ht with ⟨ht0, ht1⟩
  unfold cubeGeodesic
  split_ifs with hhalf
  · rw [phase1Strand2_seg1 ⟨ht0, hhalf⟩, bowOffset_zero]
    refine ext_E3 ?_ ?_ ?_ <;> simp [geodesicMidpoint, mkPt] <;> ring
  · push Not at hhalf
    rw [phase1Strand2_seg2 ⟨hhalf.le, ht1⟩, bowOffset_zero]
    refine ext_E3 ?_ ?_ ?_ <;> simp [geodesicMidpoint, corner1, mkPt] <;> ring

private lemma phase1Strand2_zero_mem_frontier {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    phase1Strand2 0 t ∈ frontier unitCube := by
  rcases ht with ⟨ht0, ht1⟩
  by_cases h : t ≤ 1 / 2
  · rw [phase1Strand2_seg1 ⟨ht0, h⟩, bowOffset_zero]
    refine mem_frontier_unitCube_of_coords ?_ ?_ ?_ ?_
    · simp [mkPt]
    · simp [mkPt]; constructor <;> linarith
    · simp [mkPt]; constructor <;> linarith
    · simp [mkPt]
  · push Not at h
    rw [phase1Strand2_seg2 ⟨h.le, ht1⟩, bowOffset_zero]
    refine mem_frontier_unitCube_of_coords ?_ ?_ ?_ ?_
    · simp [mkPt]; constructor <;> linarith
    · simp [mkPt]
    · simp [mkPt]; constructor <;> linarith
    · simp [mkPt]

private lemma eVariationOn_phase1Strand2 {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    eVariationOn (phase1Strand2 s) (Set.Icc (0 : ℝ) 1) = ENNReal.ofReal (Real.sqrt 5) := by
  rw [eVariationOn_Icc_split _ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  have hnorm1 : ‖mkPt (-2 * bowOffset s) (2 + 2 * bowOffset s) (1 - s)‖ = Real.sqrt 5 := by
    rw [norm_mkPt, bowOffset_norm_sq hs]
  have hnorm2 : ‖mkPt (2 + 2 * bowOffset s) (-2 * bowOffset s) (1 - s)‖ = Real.sqrt 5 := by
    rw [norm_mkPt]
    have : (2 + 2 * bowOffset s) ^ 2 + (-2 * bowOffset s) ^ 2 + (1 - s) ^ 2 = 5 := by
      linarith [bowOffset_norm_sq hs]
    rw [this]
  have h1 : eVariationOn (phase1Strand2 s) (Set.Icc 0 (1 / 2)) =
      ENNReal.ofReal ((1 / 2 - 0) * Real.sqrt 5) := by
    rw [eVariationOn.congr (fun t ht => phase1Strand2_seg1 ht),
        eVariationOn_affine_Icc _ _ (by norm_num), hnorm1]
  have h2 : eVariationOn (phase1Strand2 s) (Set.Icc (1 / 2) 1) =
      ENNReal.ofReal ((1 - 1 / 2) * Real.sqrt 5) := by
    rw [eVariationOn.congr (fun t ht => phase1Strand2_seg2 ht),
        eVariationOn_affine_Icc _ _ (by norm_num), hnorm2]
  rw [h1, h2]
  have hsq : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private lemma phase1Strand2_side (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (phase1Strand2 s t) 0 ≤ 0 ∨ 1 ≤ (phase1Strand2 s t) 1 := by
  rcases ht with ⟨ht0, ht1⟩
  have hd : 0 ≤ bowOffset s := bowOffset_nonneg s
  by_cases h : t ≤ 1 / 2
  · left
    rw [phase1Strand2_seg1 ⟨ht0, h⟩]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]
    nlinarith
  · right
    push Not at h
    rw [phase1Strand2_seg2 ⟨h.le, ht1⟩]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]
    nlinarith

private lemma phase1Strand2_sumXY (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (phase1Strand2 s t) 0 + (phase1Strand2 s t) 1 = 2 * t := by
  rcases ht with ⟨ht0, ht1⟩
  by_cases h : t ≤ 1 / 2
  · rw [phase1Strand2_seg1 ⟨ht0, h⟩]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]
    ring
  · push Not at h
    rw [phase1Strand2_seg2 ⟨h.le, ht1⟩]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]
    ring

private lemma phase1Strand2_x_lt_y (s : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (phase1Strand2 s t) 0 < (phase1Strand2 s t) 1 := by
  rcases ht with ⟨ht0, ht1⟩
  have hd : 0 ≤ bowOffset s := bowOffset_nonneg s
  by_cases h : t ≤ 1 / 2
  · rw [phase1Strand2_seg1 ⟨ht0.le, h⟩]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]
    nlinarith
  · push Not at h
    rw [phase1Strand2_seg2 ⟨h.le, ht1.le⟩]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]
    nlinarith

private lemma phase1Strand2_z_eq_plane (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (phase1Strand2 s t) 2 =
      s / 2 + (1 - s) / 2 * ((phase1Strand2 s t) 0 + (phase1Strand2 s t) 1) := by
  rw [phase1Strand2_sumXY s ht]
  simp only [phase1Strand2, mkPt_two]
  ring

/-! ## Section 6: All six Phase 1 strands via cube symmetries -/

private noncomputable def phase1 : Fin 6 → ℝ → ℝ → E3
  | 0, s, t => phase1Strand0 s t
  | 1, s, t => swapXY (phase1Strand0 s t)
  | 2, s, t => phase1Strand2 s t
  | 3, s, t => invertCube (phase1Strand0 s (1 - t))
  | 4, s, t => invertCube (swapXY (phase1Strand0 s (1 - t)))
  | 5, s, t => swapXY (phase1Strand2 s t)

private lemma continuous_phase1 (i : Fin 6) :
    Continuous (fun p : ℝ × ℝ => phase1 i p.1 p.2) := by
  have hrev : Continuous (fun p : ℝ × ℝ => phase1Strand0 p.1 (1 - p.2)) :=
    continuous_phase1Strand0.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))
  fin_cases i
  · exact continuous_phase1Strand0
  · exact isometry_swapXY.continuous.comp continuous_phase1Strand0
  · exact continuous_phase1Strand2
  · exact isometry_invertCube.continuous.comp hrev
  · exact isometry_invertCube.continuous.comp (isometry_swapXY.continuous.comp hrev)
  · exact isometry_swapXY.continuous.comp continuous_phase1Strand2

private lemma phase1_t0 (i : Fin 6) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    phase1 i s 0 = mkPt 0 0 (s / 2) := by
  fin_cases i
  · exact phase1Strand0_t0 hs
  · simp only [phase1, phase1Strand0_t0 hs, swapXY, mkPt_zero, mkPt_one, mkPt_two]
  · exact phase1Strand2_t0 s
  · simp only [phase1, sub_zero, phase1Strand0_t1 hs, invertCube, mkPt_zero, mkPt_one, mkPt_two]
    refine ext_E3 ?_ ?_ ?_ <;> simp [mkPt]
  · simp only [phase1, sub_zero, phase1Strand0_t1 hs, swapXY, invertCube,
      mkPt_zero, mkPt_one, mkPt_two]
    refine ext_E3 ?_ ?_ ?_ <;> simp [mkPt]
  · simp only [phase1, phase1Strand2_t0 s, swapXY, mkPt_zero, mkPt_one, mkPt_two]

private lemma phase1_t1 (i : Fin 6) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    phase1 i s 1 = mkPt 1 1 (1 - s / 2) := by
  fin_cases i
  · exact phase1Strand0_t1 hs
  · simp only [phase1, phase1Strand0_t1 hs, swapXY, mkPt_zero, mkPt_one, mkPt_two]
  · exact phase1Strand2_t1 s
  · simp only [phase1, sub_self, phase1Strand0_t0 hs, invertCube, mkPt_zero, mkPt_one, mkPt_two]
    refine ext_E3 ?_ ?_ ?_ <;> simp [mkPt]
  · simp only [phase1, sub_self, phase1Strand0_t0 hs, swapXY, invertCube,
      mkPt_zero, mkPt_one, mkPt_two]
    refine ext_E3 ?_ ?_ ?_ <;> simp [mkPt]
  · simp only [phase1, phase1Strand2_t1 s, swapXY, mkPt_zero, mkPt_one, mkPt_two]

private lemma phase1_zero_s (i : Fin 6) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    phase1 i 0 t = cubeGeodesic i t := by
  rcases ht with ⟨ht0, ht1⟩
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  fin_cases i
  · exact phase1Strand0_zero_s ⟨ht0, ht1⟩
  · change swapXY (phase1Strand0 0 t) = cubeGeodesic 1 t
    rw [phase1Strand0_zero_s ⟨ht0, ht1⟩]
    unfold cubeGeodesic
    split_ifs
    · refine ext_E3 ?_ ?_ ?_ <;> simp [swapXY, geodesicMidpoint, mkPt]
    · refine ext_E3 ?_ ?_ ?_ <;> simp [swapXY, geodesicMidpoint, corner1, mkPt]
  · exact phase1Strand2_zero_s ⟨ht0, ht1⟩
  · change invertCube (phase1Strand0 0 (1 - t)) = cubeGeodesic 3 t
    rw [phase1Strand0_zero_s ht']
    unfold cubeGeodesic
    by_cases h : t < 1 / 2
    · rw [if_neg (by linarith), if_pos (by linarith)]
      refine ext_E3 ?_ ?_ ?_ <;> simp [invertCube, geodesicMidpoint, corner1, mkPt] <;> ring
    · by_cases heq : t = 1 / 2
      · subst heq
        rw [if_pos (by norm_num), if_pos (by norm_num)]
        refine ext_E3 ?_ ?_ ?_ <;> simp [invertCube, geodesicMidpoint, mkPt] <;> norm_num
      · have hgt : 1 / 2 < t := lt_of_le_of_ne (not_lt.mp h) (Ne.symm heq)
        rw [if_pos (by linarith), if_neg (by linarith)]
        refine ext_E3 ?_ ?_ ?_ <;> simp [invertCube, geodesicMidpoint, corner1, mkPt] <;> ring
  · change invertCube (swapXY (phase1Strand0 0 (1 - t))) = cubeGeodesic 4 t
    rw [phase1Strand0_zero_s ht']
    unfold cubeGeodesic
    by_cases h : t < 1 / 2
    · rw [if_neg (by linarith), if_pos (by linarith)]
      refine ext_E3 ?_ ?_ ?_ <;>
        simp [invertCube, swapXY, geodesicMidpoint, corner1, mkPt] <;> ring
    · by_cases heq : t = 1 / 2
      · subst heq
        rw [if_pos (by norm_num), if_pos (by norm_num)]
        refine ext_E3 ?_ ?_ ?_ <;> simp [invertCube, swapXY, geodesicMidpoint, mkPt] <;> norm_num
      · have hgt : 1 / 2 < t := lt_of_le_of_ne (not_lt.mp h) (Ne.symm heq)
        rw [if_pos (by linarith), if_neg (by linarith)]
        refine ext_E3 ?_ ?_ ?_ <;>
          simp [invertCube, swapXY, geodesicMidpoint, corner1, mkPt] <;> ring
  · change swapXY (phase1Strand2 0 t) = cubeGeodesic 5 t
    rw [phase1Strand2_zero_s ⟨ht0, ht1⟩]
    unfold cubeGeodesic
    split_ifs
    · refine ext_E3 ?_ ?_ ?_ <;> simp [swapXY, geodesicMidpoint, mkPt]
    · refine ext_E3 ?_ ?_ ?_ <;> simp [swapXY, geodesicMidpoint, corner1, mkPt]

private lemma eVariationOn_phase1 (i : Fin 6) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    eVariationOn (phase1 i s) (Set.Icc (0 : ℝ) 1) = ENNReal.ofReal (Real.sqrt 5) := by
  fin_cases i
  · exact eVariationOn_phase1Strand0 hs
  · change eVariationOn (fun t => swapXY (phase1Strand0 s t)) (Set.Icc 0 1) = _
    rw [eVariationOn_isometry_comp isometry_swapXY, eVariationOn_phase1Strand0 hs]
  · exact eVariationOn_phase1Strand2 hs
  · change eVariationOn (fun t => invertCube (phase1Strand0 s (1 - t))) (Set.Icc 0 1) = _
    rw [eVariationOn_isometry_comp isometry_invertCube, eVariationOn_comp_one_sub,
        eVariationOn_phase1Strand0 hs]
  · change eVariationOn (fun t => invertCube (swapXY (phase1Strand0 s (1 - t)))) (Set.Icc 0 1) = _
    rw [eVariationOn_isometry_comp isometry_invertCube,
        eVariationOn_isometry_comp isometry_swapXY,
        eVariationOn_comp_one_sub, eVariationOn_phase1Strand0 hs]
  · change eVariationOn (fun t => swapXY (phase1Strand2 s t)) (Set.Icc 0 1) = _
    rw [eVariationOn_isometry_comp isometry_swapXY, eVariationOn_phase1Strand2 hs]

private lemma phase1_not_mem_interior (i : Fin 6) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    phase1 i s t ∉ interior unitCube := by
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  fin_cases i
  · exact (phase1Strand0_mem_frontier hs ht).2
  · exact (swapXY_mem_frontier (phase1Strand0_mem_frontier hs ht)).2
  · rcases phase1Strand2_side s ht with h | h
    · exact not_mem_interior_unitCube_of_coord (Or.inl h)
    · exact not_mem_interior_unitCube_of_coord (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact (invertCube_mem_frontier (phase1Strand0_mem_frontier hs ht')).2
  · exact (invertCube_mem_frontier (swapXY_mem_frontier (phase1Strand0_mem_frontier hs ht'))).2
  · rcases phase1Strand2_side s ht with h | h
    · exact not_mem_interior_unitCube_of_coord (Or.inr (Or.inr (Or.inl h)))
    · exact not_mem_interior_unitCube_of_coord (Or.inr (Or.inl h))

private lemma phase1_s1_side_and_z (i : Fin 6) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((phase1 i 1 t) 0 ≤ 0 ∨ 1 ≤ (phase1 i 1 t) 0 ∨
      (phase1 i 1 t) 1 ≤ 0 ∨ 1 ≤ (phase1 i 1 t) 1) ∧
    0 ≤ (phase1 i 1 t) 2 := by
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  fin_cases i
  · obtain ⟨hside, hz0, _⟩ := phase1Strand0_s1_props ht
    exact ⟨hside.elim (fun h => Or.inr (Or.inr (Or.inl h.le)))
      (fun h => Or.inr (Or.inl h.ge)), hz0⟩
  · obtain ⟨hside, hz0, _⟩ := phase1Strand0_s1_props ht
    change ((phase1Strand0 1 t) 1 ≤ 0 ∨ 1 ≤ (phase1Strand0 1 t) 1 ∨
      (phase1Strand0 1 t) 0 ≤ 0 ∨ 1 ≤ (phase1Strand0 1 t) 0) ∧ 0 ≤ (phase1Strand0 1 t) 2
    exact ⟨hside.elim (fun h => Or.inl h.le)
      (fun h => Or.inr (Or.inr (Or.inr h.ge))), hz0⟩
  · refine ⟨?_, ?_⟩
    · rcases phase1Strand2_side 1 ht with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
    · simp only [phase1, phase1Strand2, mkPt_two]
      linarith
  · obtain ⟨hside, _, hz1⟩ := phase1Strand0_s1_props ht'
    change (1 - (phase1Strand0 1 (1 - t)) 0 ≤ 0 ∨ 1 ≤ 1 - (phase1Strand0 1 (1 - t)) 0 ∨
      1 - (phase1Strand0 1 (1 - t)) 1 ≤ 0 ∨ 1 ≤ 1 - (phase1Strand0 1 (1 - t)) 1) ∧
      0 ≤ 1 - (phase1Strand0 1 (1 - t)) 2
    refine ⟨?_, by linarith⟩
    rcases hside with h | h
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
    · exact Or.inl (by linarith)
  · obtain ⟨hside, _, hz1⟩ := phase1Strand0_s1_props ht'
    change (1 - (phase1Strand0 1 (1 - t)) 1 ≤ 0 ∨ 1 ≤ 1 - (phase1Strand0 1 (1 - t)) 1 ∨
      1 - (phase1Strand0 1 (1 - t)) 0 ≤ 0 ∨ 1 ≤ 1 - (phase1Strand0 1 (1 - t)) 0) ∧
      0 ≤ 1 - (phase1Strand0 1 (1 - t)) 2
    refine ⟨?_, by linarith⟩
    rcases hside with h | h
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · refine ⟨?_, ?_⟩
    · rcases phase1Strand2_side 1 ht with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
    · simp only [phase1, swapXY, phase1Strand2, mkPt_two]
      linarith

private lemma strictMonoOn_sumXY_phase1 (i : Fin 6) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    StrictMonoOn (fun t => (phase1 i s t) 0 + (phase1 i s t) 1) (Set.Icc (0 : ℝ) 1) := by
  have h0 := strictMonoOn_sumXY_phase1Strand0 hs
  fin_cases i
  · exact h0
  · intro t₁ ht₁ t₂ ht₂ hlt
    change (phase1Strand0 s t₁) 1 + (phase1Strand0 s t₁) 0 <
      (phase1Strand0 s t₂) 1 + (phase1Strand0 s t₂) 0
    linarith [h0 ht₁ ht₂ hlt]
  · intro t₁ ht₁ t₂ ht₂ hlt
    change (phase1Strand2 s t₁) 0 + (phase1Strand2 s t₁) 1 <
      (phase1Strand2 s t₂) 0 + (phase1Strand2 s t₂) 1
    rw [phase1Strand2_sumXY s ht₁, phase1Strand2_sumXY s ht₂]
    linarith
  · intro t₁ ht₁ t₂ ht₂ hlt
    have ht₁' : 1 - t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
    have ht₂' : 1 - t₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
    change (1 - (phase1Strand0 s (1 - t₁)) 0) + (1 - (phase1Strand0 s (1 - t₁)) 1) <
      (1 - (phase1Strand0 s (1 - t₂)) 0) + (1 - (phase1Strand0 s (1 - t₂)) 1)
    linarith [h0 ht₂' ht₁' (by linarith)]
  · intro t₁ ht₁ t₂ ht₂ hlt
    have ht₁' : 1 - t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
    have ht₂' : 1 - t₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
    change (1 - (phase1Strand0 s (1 - t₁)) 1) + (1 - (phase1Strand0 s (1 - t₁)) 0) <
      (1 - (phase1Strand0 s (1 - t₂)) 1) + (1 - (phase1Strand0 s (1 - t₂)) 0)
    linarith [h0 ht₂' ht₁' (by linarith)]
  · intro t₁ ht₁ t₂ ht₂ hlt
    change (phase1Strand2 s t₁) 1 + (phase1Strand2 s t₁) 0 <
      (phase1Strand2 s t₂) 1 + (phase1Strand2 s t₂) 0
    linarith [phase1Strand2_sumXY s ht₁, phase1Strand2_sumXY s ht₂]

/-- Signature of the six separating regions in `ℝ^3` for interior strand points `t ∈ (0, 1)`. -/
private lemma phase1_region_sign (i : Fin 6) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let p := phase1 i s t
    let L := s / 2 + (1 - s) / 2 * (p 0 + p 1)
    match i with
    | 0 => p 1 < p 0 ∧ p 2 < L
    | 1 => p 0 < p 1 ∧ p 2 < L
    | 2 => p 0 < p 1 ∧ p 2 = L
    | 3 => p 0 < p 1 ∧ L < p 2
    | 4 => p 1 < p 0 ∧ L < p 2
    | 5 => p 1 < p 0 ∧ p 2 = L := by
  have ht' : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have htc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  fin_cases i
  · exact ⟨phase1Strand0_x_gt_y hs ht, phase1Strand0_z_lt_plane hs ht⟩
  · change (phase1Strand0 s t) 1 < (phase1Strand0 s t) 0 ∧
      (phase1Strand0 s t) 2 <
        s / 2 + (1 - s) / 2 * ((phase1Strand0 s t) 1 + (phase1Strand0 s t) 0)
    have hxy := phase1Strand0_x_gt_y hs ht
    have hz := phase1Strand0_z_lt_plane hs ht
    exact ⟨hxy, by linarith⟩
  · exact ⟨phase1Strand2_x_lt_y s ht, phase1Strand2_z_eq_plane s htc⟩
  · change 1 - (phase1Strand0 s (1 - t)) 0 < 1 - (phase1Strand0 s (1 - t)) 1 ∧
      s / 2 + (1 - s) / 2 * ((1 - (phase1Strand0 s (1 - t)) 0) +
        (1 - (phase1Strand0 s (1 - t)) 1)) < 1 - (phase1Strand0 s (1 - t)) 2
    have hxy := phase1Strand0_x_gt_y hs ht'
    have hz := phase1Strand0_z_lt_plane hs ht'
    exact ⟨by linarith, by linarith⟩
  · change 1 - (phase1Strand0 s (1 - t)) 0 < 1 - (phase1Strand0 s (1 - t)) 1 ∧
      s / 2 + (1 - s) / 2 * ((1 - (phase1Strand0 s (1 - t)) 1) +
        (1 - (phase1Strand0 s (1 - t)) 0)) < 1 - (phase1Strand0 s (1 - t)) 2
    have hxy := phase1Strand0_x_gt_y hs ht'
    have hz := phase1Strand0_z_lt_plane hs ht'
    exact ⟨by linarith, by linarith⟩
  · change (phase1Strand2 s t) 0 < (phase1Strand2 s t) 1 ∧
      (phase1Strand2 s t) 2 =
        s / 2 + (1 - s) / 2 * ((phase1Strand2 s t) 1 + (phase1Strand2 s t) 0)
    have hxy := phase1Strand2_x_lt_y s ht
    have hz := phase1Strand2_z_eq_plane s htc
    exact ⟨hxy, by linarith⟩

private lemma phase1_pairwise_disjoint {i j : Fin 6} (hij : i ≠ j) {s t₁ t₂ : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht₁ : t₁ ∈ Set.Ioo (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) 1) :
    phase1 i s t₁ ≠ phase1 j s t₂ := by
  intro heq
  have hi := phase1_region_sign i hs ht₁
  have hj := phase1_region_sign j hs ht₂
  dsimp only at hi hj
  rw [heq] at hi
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-! ## Section 7: Full two-phase escape motion (`τ ∈ [0, 1]`) -/

private noncomputable def phaseParam (τ : ℝ) : ℝ :=
  min (2 * τ) 1

private noncomputable def liftHeight (τ : ℝ) : ℝ :=
  max (4 * τ - 2) 0

private noncomputable def escapeA (τ : ℝ) : E3 :=
  mkPt 0 0 (phaseParam τ / 2 + liftHeight τ)

private noncomputable def escapeB (τ : ℝ) : E3 :=
  mkPt 1 1 (1 - phaseParam τ / 2 + liftHeight τ)

private def escapeU : E3 :=
  mkPt 0 0 1

private noncomputable def escapeGamma (i : Fin 6) (τ t : ℝ) : E3 :=
  phase1 i (phaseParam τ) t + mkPt 0 0 (liftHeight τ)

private lemma phaseParam_mem {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    phaseParam τ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold phaseParam
  exact ⟨le_min (by linarith [hτ.1]) zero_le_one, min_le_right _ _⟩

private lemma continuous_escapeA : Continuous escapeA := by
  unfold escapeA phaseParam liftHeight
  refine continuous_mkPt continuous_const continuous_const ?_
  fun_prop

private lemma continuous_escapeB : Continuous escapeB := by
  unfold escapeB phaseParam liftHeight
  refine continuous_mkPt continuous_const continuous_const ?_
  fun_prop

private lemma continuous_escapeGamma (i : Fin 6) :
    Continuous (fun p : ℝ × ℝ => escapeGamma i p.1 p.2) := by
  unfold escapeGamma phaseParam liftHeight
  have h1 : Continuous (fun p : ℝ × ℝ => phase1 i (min (2 * p.1) 1) p.2) :=
    (continuous_phase1 i).comp ((by fun_prop : Continuous fun p : ℝ × ℝ => min (2 * p.1) 1).prodMk continuous_snd)
  have h2 : Continuous (fun p : ℝ × ℝ => mkPt 0 0 (max (4 * p.1 - 2) 0)) :=
    continuous_mkPt continuous_const continuous_const (by fun_prop)
  exact h1.add h2

private lemma escape_all_six :
    AdmitsKinematicEscape unitCube cubeGeodesic (fun _ => Real.sqrt 5) := by
  refine ⟨escapeA, escapeB, escapeU, escapeGamma,
    continuous_escapeA, continuous_escapeB, ?_, continuous_escapeGamma,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `‖escapeU‖ = 1`
    simp [escapeU, norm_mkPt]
  · -- Initial configuration `γ i 0 t = cubeGeodesic i t`
    intro i t ht
    have hpar : phaseParam 0 = 0 := by unfold phaseParam; norm_num
    have hlift : liftHeight 0 = 0 := by unfold liftHeight; norm_num
    unfold escapeGamma
    rw [hpar, hlift, phase1_zero_s i ht]
    refine ext_E3 ?_ ?_ ?_ <;> simp [mkPt]
  · -- Junctions stay outside `interior unitCube`
    intro τ _
    exact ⟨not_mem_interior_unitCube_of_coord (Or.inl (by simp [escapeA, mkPt])),
           not_mem_interior_unitCube_of_coord (Or.inr (Or.inl (by simp [escapeB, mkPt])))⟩
  · -- Shared junction endpoints
    intro i τ hτ
    have hs := phaseParam_mem hτ
    constructor
    · unfold escapeGamma escapeA
      rw [phase1_t0 i hs]
      refine ext_E3 ?_ ?_ ?_ <;> simp [mkPt]
    · unfold escapeGamma escapeB
      rw [phase1_t1 i hs]
      refine ext_E3 ?_ ?_ ?_ <;> simp [mkPt]
  · -- Exact constant arc length `Real.sqrt 5`
    intro i τ hτ
    have hs := phaseParam_mem hτ
    unfold escapeGamma
    rw [eVariationOn_isometry_comp (isometry_add_right (mkPt 0 0 (liftHeight τ))),
        eVariationOn_phase1 i hs]
  · -- Non-penetration of `interior unitCube`
    intro i τ hτ t ht
    by_cases hhalf : τ ≤ 1 / 2
    · have hlift : liftHeight τ = 0 := by
        unfold liftHeight
        exact max_eq_right (by linarith)
      have hzero : mkPt 0 0 (liftHeight τ) = (0 : E3) := by
        rw [hlift]
        exact ext_E3 rfl rfl rfl
      unfold escapeGamma
      rw [hzero, add_zero]
      exact phase1_not_mem_interior i (phaseParam_mem hτ) ht
    · push Not at hhalf
      have hpar : phaseParam τ = 1 := by
        unfold phaseParam
        exact min_eq_right (by linarith)
      unfold escapeGamma
      rw [hpar]
      obtain ⟨hside, _⟩ := phase1_s1_side_and_z i ht
      refine not_mem_interior_unitCube_of_coord ?_
      simp only [PiLp.add_apply, mkPt_zero, mkPt_one, add_zero]
      rcases hside with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · -- Simple arcs (`Set.InjOn`)
    intro i τ hτ t₁ ht₁ t₂ ht₂ heq
    have hmono := strictMonoOn_sumXY_phase1 i (phaseParam_mem hτ)
    have hsum : (phase1 i (phaseParam τ) t₁) 0 + (phase1 i (phaseParam τ) t₁) 1 =
        (phase1 i (phaseParam τ) t₂) 0 + (phase1 i (phaseParam τ) t₂) 1 := by
      have h0 : (escapeGamma i τ t₁) 0 = (escapeGamma i τ t₂) 0 := congrArg (fun p => p 0) heq
      have h1 : (escapeGamma i τ t₁) 1 = (escapeGamma i τ t₂) 1 := congrArg (fun p => p 1) heq
      simp only [escapeGamma, PiLp.add_apply, mkPt_zero, mkPt_one, add_zero] at h0 h1
      linarith
    exact hmono.injOn ht₁ ht₂ hsum
  · -- Pairwise strand disjointness on `(0, 1)`
    intro i j hij τ hτ t₁ ht₁ t₂ ht₂ heq
    have h1 : phase1 i (phaseParam τ) t₁ = phase1 j (phaseParam τ) t₂ :=
      add_right_cancel heq
    exact phase1_pairwise_disjoint hij (phaseParam_mem hτ) ht₁ ht₂ h1
  · -- Unobstructed vertical hanging ray from `escapeB τ`
    intro τ hτ r hr
    have hs := phaseParam_mem hτ
    refine ⟨?_, ?_⟩
    · refine not_mem_interior_unitCube_of_coord (Or.inr (Or.inl ?_))
      simp [escapeB, escapeU, mkPt]
    · intro i t ht heq
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · have h2 := congrArg (fun p => p 2) heq
        have hEnd : escapeGamma i τ 1 = escapeB τ := by
          unfold escapeGamma escapeB
          rw [phase1_t1 i hs]
          refine ext_E3 ?_ ?_ ?_ <;> simp [mkPt]
        rw [hEnd] at h2
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, escapeU, mkPt_two, mul_one] at h2
        linarith
      · have hmono := strictMonoOn_sumXY_phase1 i hs
        have hlt := hmono ht ⟨zero_le_one, le_rfl⟩ ht_lt
        have h1 : (phase1 i (phaseParam τ) 1) 0 + (phase1 i (phaseParam τ) 1) 1 = 2 := by
          rw [phase1_t1 i hs]
          simp [mkPt]
          norm_num
        have h0 := congrArg (fun p => p 0) heq
        have hy := congrArg (fun p => p 1) heq
        simp only [escapeB, escapeU, escapeGamma, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, mkPt_zero, mkPt_one, mul_zero, add_zero] at h0 hy
        linarith
  · -- Strict hyperplane separation at `τ = 1` via `z = 3 / 2`
    refine ⟨mkPt 0 0 1, 3 / 2, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [inner_e3]
      linarith [(hx 2).2]
    · rw [inner_e3]
      unfold escapeA phaseParam liftHeight
      simp only [mkPt_two]
      norm_num
    · rw [inner_e3]
      unfold escapeB phaseParam liftHeight
      simp only [mkPt_two]
      norm_num
    · intro i t ht
      rw [inner_e3]
      have hpar : phaseParam 1 = 1 := by unfold phaseParam; norm_num
      have hlift : liftHeight 1 = 2 := by unfold liftHeight; norm_num
      unfold escapeGamma
      rw [hpar, hlift]
      simp only [PiLp.add_apply, mkPt_two]
      linarith [(phase1_s1_side_and_z i ht).2]
    · intro r hr
      rw [inner_e3]
      unfold escapeB escapeU phaseParam liftHeight
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_two]
      norm_num
      linarith

private lemma cubeGeodesic_properties (i : Fin 6) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, cubeGeodesic i t ∈ frontier unitCube) ∧
    cubeGeodesic i 0 = corner0 ∧
    cubeGeodesic i 1 = corner1 ∧
    eVariationOn (cubeGeodesic i) (Set.Icc (0 : ℝ) 1) = ENNReal.ofReal (Real.sqrt 5) := by
  have hs0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [← phase1_zero_s i ht]
    have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    fin_cases i
    · exact phase1Strand0_mem_frontier hs0 ht
    · exact swapXY_mem_frontier (phase1Strand0_mem_frontier hs0 ht)
    · exact phase1Strand2_zero_mem_frontier ht
    · exact invertCube_mem_frontier (phase1Strand0_mem_frontier hs0 ht')
    · exact invertCube_mem_frontier (swapXY_mem_frontier (phase1Strand0_mem_frontier hs0 ht'))
    · exact swapXY_mem_frontier (phase1Strand2_zero_mem_frontier ht)
  · rw [← phase1_zero_s i ⟨le_rfl, zero_le_one⟩, phase1_t0 i hs0]
    unfold corner0
    norm_num
  · rw [← phase1_zero_s i ⟨zero_le_one, le_rfl⟩, phase1_t1 i hs0]
    unfold corner1
    norm_num
  · rw [← eVariationOn.congr (fun t ht => phase1_zero_s i ht)]
    exact eVariationOn_phase1 i hs0

private lemma cubeGeodesic_midpoints_distinct (i j : Fin 6) (hij : i ≠ j) :
    cubeGeodesic i (1 / 2) ≠ cubeGeodesic j (1 / 2) := by
  intro heq
  have hi : cubeGeodesic i (1 / 2) = geodesicMidpoint i := by
    unfold cubeGeodesic
    rw [if_pos le_rfl]
    norm_num
  have hj : cubeGeodesic j (1 / 2) = geodesicMidpoint j := by
    unfold cubeGeodesic
    rw [if_pos le_rfl]
    norm_num
  rw [hi, hj] at heq
  have h0 := congrArg (fun p => p 0) heq
  have h1 := congrArg (fun p => p 1) heq
  have h2 := congrArg (fun p => p 2) heq
  fin_cases i <;> fin_cases j <;> simp [geodesicMidpoint, mkPt] at h0 h1 h2 hij

private lemma escape_subset (S : Set (Fin 6)) :
    AdmitsKinematicEscape unitCube (fun i : S => cubeGeodesic i.1) (fun _ => Real.sqrt 5) := by
  rcases escape_all_six with
    ⟨a, b, u, γ, ha, hb, hu, hγc, hinit, hab, hend, hlen, hnonpen, hinj, hdisj, hray, hsep⟩
  refine ⟨a, b, u, fun i => γ i.1, ha, hb, hu,
    fun i => hγc i.1,
    fun i => hinit i.1,
    hab,
    fun i => hend i.1,
    fun i => hlen i.1,
    fun i => hnonpen i.1,
    fun i => hinj i.1,
    fun i j hij => hdisj i.1 j.1 (fun h => hij (Subtype.ext h)),
    fun τ hτ r hr => ⟨(hray τ hτ r hr).1, fun i => (hray τ hτ r hr).2 i.1⟩, ?_⟩
  rcases hsep with ⟨n, c, hK, ha1, hb1, hγ1, hray1⟩
  exact ⟨n, c, hK, ha1, hb1, fun i => hγ1 i.1, hray1⟩

end OMA.P_mo_361573

theorem OMA.solution : type_of% @OMA.S_mo_361573.main := by
  refine ⟨OMA.P_mo_361573.cubeGeodesic_properties,
    OMA.P_mo_361573.cubeGeodesic_midpoints_distinct,
    OMA.P_mo_361573.escape_all_six, ?_⟩
  intro S hAvoid
  exact hAvoid (OMA.P_mo_361573.escape_subset S)
