import OMAStatements.S_mo_310460

open OMA.S_mo_310460

namespace OMA.Mo310460Proof

/-! ### Section 1: Exact fifth-root-of-unity trigonometry and vector identities -/

private noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

private noncomputable def s1 : ℝ := Real.sin (Real.pi / 5)

private lemma fin5_exhaust (j : Fin 5) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
  fin_cases j <;> simp

private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private lemma sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  have h : (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by
    rw [sqrt5_sq]; norm_num
  nlinarith [Real.sqrt_nonneg 5]

private lemma sqrt5_lt_three : Real.sqrt 5 < (3 : ℝ) := by
  have h : Real.sqrt 5 ^ 2 < (3 : ℝ) ^ 2 := by
    rw [sqrt5_sq]; norm_num
  nlinarith [Real.sqrt_nonneg 5]

private lemma phi_pos : (0 : ℝ) < phi := by
  unfold phi; linarith [sqrt5_gt_two]

private lemma phi_ne_zero : phi ≠ 0 := ne_of_gt phi_pos

private lemma s1_pos : (0 : ℝ) < s1 := by
  unfold s1
  apply Real.sin_pos_of_pos_of_lt_pi
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos]

private lemma s1_ne_zero : s1 ≠ 0 := ne_of_gt s1_pos

private lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith [sqrt5_sq]

private lemma cos_four_pi_div_five : Real.cos (4 * Real.pi / 5) = -(1 + Real.sqrt 5) / 4 := by
  have h : 4 * Real.pi / 5 = Real.pi - Real.pi / 5 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_five]
  ring

private lemma cos_six_pi_div_five : Real.cos (6 * Real.pi / 5) = -(1 + Real.sqrt 5) / 4 := by
  have h : 6 * Real.pi / 5 = Real.pi / 5 + Real.pi := by ring
  rw [h, Real.cos_add_pi, Real.cos_pi_div_five]
  ring

private lemma cos_eight_pi_div_five : Real.cos (8 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h : 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by ring
  rw [h, Real.cos_two_pi_sub, cos_two_pi_div_five]

private lemma sin_two_pi_div_five : Real.sin (2 * Real.pi / 5) = phi * s1 := by
  have h : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h, Real.sin_two_mul, Real.cos_pi_div_five]
  unfold phi s1; ring

private lemma sin_four_pi_div_five : Real.sin (4 * Real.pi / 5) = s1 := by
  have h : 4 * Real.pi / 5 = Real.pi - Real.pi / 5 := by ring
  rw [h, Real.sin_pi_sub]
  rfl

private lemma sin_six_pi_div_five : Real.sin (6 * Real.pi / 5) = -s1 := by
  have h : 6 * Real.pi / 5 = Real.pi / 5 + Real.pi := by ring
  rw [h, Real.sin_add_pi]
  rfl

private lemma sin_eight_pi_div_five : Real.sin (8 * Real.pi / 5) = -(phi * s1) := by
  have h : 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by ring
  rw [h, Real.sin_two_pi_sub, sin_two_pi_div_five]

private lemma gridVec_0 : gridVec 0 = (1, 0) := by
  unfold gridVec; simp

private lemma gridVec_1 : gridVec 1 = ((Real.sqrt 5 - 1) / 4, phi * s1) := by
  unfold gridVec
  have h : (2 : ℝ) * Real.pi * (((1 : Fin 5) : ℕ) : ℝ) / 5 = 2 * Real.pi / 5 := by simp
  rw [h, cos_two_pi_div_five, sin_two_pi_div_five]

private lemma gridVec_2 : gridVec 2 = (-(1 + Real.sqrt 5) / 4, s1) := by
  unfold gridVec
  have h : (2 : ℝ) * Real.pi * (((2 : Fin 5) : ℕ) : ℝ) / 5 = 4 * Real.pi / 5 := by
    simp; ring
  rw [h, cos_four_pi_div_five, sin_four_pi_div_five]

private lemma gridVec_3 : gridVec 3 = (-(1 + Real.sqrt 5) / 4, -s1) := by
  unfold gridVec
  have h : (2 : ℝ) * Real.pi * (((3 : Fin 5) : ℕ) : ℝ) / 5 = 6 * Real.pi / 5 := by
    simp; ring
  rw [h, cos_six_pi_div_five, sin_six_pi_div_five]

private lemma gridVec_4 : gridVec 4 = ((Real.sqrt 5 - 1) / 4, -(phi * s1)) := by
  unfold gridVec
  have h : (2 : ℝ) * Real.pi * (((4 : Fin 5) : ℕ) : ℝ) / 5 = 8 * Real.pi / 5 := by
    simp; ring
  rw [h, cos_eight_pi_div_five, sin_eight_pi_div_five]

private lemma dot_gridVec_self (r : Fin 5) : dot (gridVec r) (gridVec r) = 1 := by
  unfold dot gridVec
  simpa [pow_two] using Real.cos_sq_add_sin_sq (2 * Real.pi * (r : ℕ) / 5)

private lemma dot_gridVec_eq_cos (r s : Fin 5) :
    dot (gridVec r) (gridVec s) =
      Real.cos (2 * Real.pi * ((s : ℕ) : ℝ) / 5 - 2 * Real.pi * ((r : ℕ) : ℝ) / 5) := by
  unfold dot gridVec
  rw [Real.cos_sub]
  ring

private lemma cross_gridVec_eq_sin (r s : Fin 5) :
    cross (gridVec r) (gridVec s) =
      Real.sin (2 * Real.pi * ((s : ℕ) : ℝ) / 5 - 2 * Real.pi * ((r : ℕ) : ℝ) / 5) := by
  unfold cross gridVec
  rw [Real.sin_sub]
  ring

private lemma cross_antisymm (u v : ℝ × ℝ) : cross u v = -cross v u := by
  unfold cross; ring

private lemma angle_diff_eq {r s : Fin 5} (h : r < s) {d : ℕ} (hd : s.val - r.val = d) :
    2 * Real.pi * (s.val : ℝ) / 5 - 2 * Real.pi * (r.val : ℝ) / 5 =
      2 * (d : ℝ) * Real.pi / 5 := by
  have hlt : r.val < s.val := h
  have hsub : (s.val : ℝ) - (r.val : ℝ) = (d : ℝ) := by
    exact_mod_cast (by omega : (s.val : ℤ) - (r.val : ℤ) = (d : ℤ))
  linear_combination (2 * Real.pi / 5) * hsub

private lemma cross_gridVec_lt_val {r s : Fin 5} (h : r < s) :
    (s.val - r.val = 1 → cross (gridVec r) (gridVec s) = phi * s1) ∧
    (s.val - r.val = 2 → cross (gridVec r) (gridVec s) = s1) ∧
    (s.val - r.val = 3 → cross (gridVec r) (gridVec s) = -s1) ∧
    (s.val - r.val = 4 → cross (gridVec r) (gridVec s) = -(phi * s1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hd
  · rw [cross_gridVec_eq_sin, angle_diff_eq h hd]
    have ha : (2 : ℝ) * ((1 : ℕ) : ℝ) * Real.pi / 5 = 2 * Real.pi / 5 := by norm_num
    rw [ha, sin_two_pi_div_five]
  · rw [cross_gridVec_eq_sin, angle_diff_eq h hd]
    have ha : (2 : ℝ) * ((2 : ℕ) : ℝ) * Real.pi / 5 = 4 * Real.pi / 5 := by
      push_cast; ring
    rw [ha, sin_four_pi_div_five]
  · rw [cross_gridVec_eq_sin, angle_diff_eq h hd]
    have ha : (2 : ℝ) * ((3 : ℕ) : ℝ) * Real.pi / 5 = 6 * Real.pi / 5 := by
      push_cast; ring
    rw [ha, sin_six_pi_div_five]
  · rw [cross_gridVec_eq_sin, angle_diff_eq h hd]
    have ha : (2 : ℝ) * ((4 : ℕ) : ℝ) * Real.pi / 5 = 8 * Real.pi / 5 := by
      push_cast; ring
    rw [ha, sin_eight_pi_div_five]

private lemma cross_gridVec_ne_zero {r s : Fin 5} (h : r ≠ s) :
    cross (gridVec r) (gridVec s) ≠ 0 := by
  have hlt_ne : ∀ {a b : Fin 5}, a < b → cross (gridVec a) (gridVec b) ≠ 0 := by
    intro a b hab
    have h14 := cross_gridVec_lt_val hab
    have hr : a.val < b.val := hab
    have hb : b.val < 5 := b.isLt
    have hcases : b.val - a.val = 1 ∨ b.val - a.val = 2 ∨ b.val - a.val = 3 ∨ b.val - a.val = 4 := by
      omega
    rcases hcases with hd | hd | hd | hd
    · rw [h14.1 hd]; exact mul_ne_zero phi_ne_zero s1_ne_zero
    · rw [h14.2.1 hd]; exact s1_ne_zero
    · rw [h14.2.2.1 hd]; exact neg_ne_zero.mpr s1_ne_zero
    · rw [h14.2.2.2 hd]; exact neg_ne_zero.mpr (mul_ne_zero phi_ne_zero s1_ne_zero)
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact hlt_ne hlt
  · rw [cross_antisymm]; exact neg_ne_zero.mpr (hlt_ne hgt)

private lemma dot_gridVec_fat {r s : Fin 5} (h : r < s) (hd : s.val - r.val = 1 ∨ s.val - r.val = 4) :
    dot (gridVec r) (gridVec s) = Real.cos (2 * Real.pi / 5) := by
  rw [dot_gridVec_eq_cos]
  rcases hd with hd | hd
  · rw [angle_diff_eq h hd]
    have ha : (2 : ℝ) * ((1 : ℕ) : ℝ) * Real.pi / 5 = 2 * Real.pi / 5 := by norm_num
    rw [ha]
  · rw [angle_diff_eq h hd]
    have ha : (2 : ℝ) * ((4 : ℕ) : ℝ) * Real.pi / 5 = 8 * Real.pi / 5 := by
      push_cast; ring
    rw [ha, cos_eight_pi_div_five, cos_two_pi_div_five]

private lemma dot_gridVec_thin {r s : Fin 5} (h : r < s) (hd : s.val - r.val = 2 ∨ s.val - r.val = 3) :
    dot (gridVec r) (gridVec s) = -Real.cos (Real.pi / 5) := by
  rw [dot_gridVec_eq_cos]
  rcases hd with hd | hd
  · rw [angle_diff_eq h hd]
    have ha : (2 : ℝ) * ((2 : ℕ) : ℝ) * Real.pi / 5 = 4 * Real.pi / 5 := by
      push_cast; ring
    rw [ha, cos_four_pi_div_five, Real.cos_pi_div_five]; ring
  · rw [angle_diff_eq h hd]
    have ha : (2 : ℝ) * ((3 : ℕ) : ℝ) * Real.pi / 5 = 6 * Real.pi / 5 := by
      push_cast; ring
    rw [ha, cos_six_pi_div_five, Real.cos_pi_div_five]; ring

private lemma sum_gridVec : ∑ j : Fin 5, gridVec j = (0, 0) := by
  rw [Fin.sum_univ_five, gridVec_0, gridVec_1, gridVec_2, gridVec_3, gridVec_4]
  ext
  · simp; ring
  · simp

private lemma vec_rel_consec (m : Fin 5) :
    phi • gridVec m - gridVec (m + 1) + phi • gridVec (m + 2) = (0, 0) := by
  rcases fin5_exhaust m with rfl | rfl | rfl | rfl | rfl
  · change phi • gridVec 0 - gridVec 1 + phi • gridVec 2 = (0, 0)
    rw [gridVec_0, gridVec_1, gridVec_2]
    ext
    · simp; unfold phi; ring_nf; rw [sqrt5_sq]; ring
    · simp
  · change phi • gridVec 1 - gridVec 2 + phi • gridVec 3 = (0, 0)
    rw [gridVec_1, gridVec_2, gridVec_3]
    ext
    · simp; unfold phi; ring_nf
    · simp; unfold phi; ring_nf; rw [sqrt5_sq]; ring
  · change phi • gridVec 2 - gridVec 3 + phi • gridVec 4 = (0, 0)
    rw [gridVec_2, gridVec_3, gridVec_4]
    ext
    · simp; unfold phi; ring_nf
    · simp; unfold phi; ring_nf; rw [sqrt5_sq]; ring
  · change phi • gridVec 3 - gridVec 4 + phi • gridVec 0 = (0, 0)
    rw [gridVec_3, gridVec_4, gridVec_0]
    ext
    · simp; unfold phi; ring_nf; rw [sqrt5_sq]; ring
    · simp
  · change phi • gridVec 4 - gridVec 0 + phi • gridVec 1 = (0, 0)
    rw [gridVec_4, gridVec_0, gridVec_1]
    ext
    · simp; unfold phi; ring_nf; rw [sqrt5_sq]; ring
    · simp

private lemma vec_rel_nonconsec (m : Fin 5) :
    gridVec m + gridVec (m + 1) + phi • gridVec (m + 3) = (0, 0) := by
  rcases fin5_exhaust m with rfl | rfl | rfl | rfl | rfl
  · change gridVec 0 + gridVec 1 + phi • gridVec 3 = (0, 0)
    rw [gridVec_0, gridVec_1, gridVec_3]
    ext
    · simp; unfold phi; ring_nf; rw [sqrt5_sq]; ring
    · simp
  · change gridVec 1 + gridVec 2 + phi • gridVec 4 = (0, 0)
    rw [gridVec_1, gridVec_2, gridVec_4]
    ext
    · simp; unfold phi; ring_nf; rw [sqrt5_sq]; ring
    · simp; unfold phi; ring_nf; rw [sqrt5_sq]; ring
  · change gridVec 2 + gridVec 3 + phi • gridVec 0 = (0, 0)
    rw [gridVec_2, gridVec_3, gridVec_0]
    ext
    · simp; unfold phi; ring_nf
    · simp
  · change gridVec 3 + gridVec 4 + phi • gridVec 1 = (0, 0)
    rw [gridVec_3, gridVec_4, gridVec_1]
    ext
    · simp; unfold phi; ring_nf; rw [sqrt5_sq]; ring
    · simp; unfold phi; ring_nf; rw [sqrt5_sq]; ring
  · change gridVec 4 + gridVec 0 + phi • gridVec 2 = (0, 0)
    rw [gridVec_4, gridVec_0, gridVec_2]
    ext
    · simp; unfold phi; ring_nf; rw [sqrt5_sq]; ring
    · simp

/-! ### Section 2: Basic 2D vector algebra and Part 1 (dualization, geometry, vertex index) -/

private lemma dot_add_left (u v w : ℝ × ℝ) : dot (u + v) w = dot u w + dot v w := by
  unfold dot; simp; ring

private lemma dot_add_right (u v w : ℝ × ℝ) : dot u (v + w) = dot u v + dot u w := by
  unfold dot; simp; ring

private lemma dot_sub_right (u v w : ℝ × ℝ) : dot u (v - w) = dot u v - dot u w := by
  unfold dot; simp; ring

private lemma dot_smul_left (c : ℝ) (u v : ℝ × ℝ) : dot (c • u) v = c * dot u v := by
  unfold dot; simp; ring

private lemma dot_smul_right (c : ℝ) (u v : ℝ × ℝ) : dot u (c • v) = c * dot u v := by
  unfold dot; simp; ring

private lemma dot_zero_right (u : ℝ × ℝ) : dot u (0, 0) = 0 := by
  unfold dot; ring

private lemma dot_zero_right' (u : ℝ × ℝ) : dot u 0 = 0 := by
  unfold dot; simp

private lemma affine_comb_dot (u : ℝ) (x y v : ℝ × ℝ) (c : ℝ) :
    dot ((1 - u) • x + u • y) v + c =
      (1 - u) * (dot x v + c) + u * (dot y v + c) := by
  rw [dot_add_left, dot_smul_left, dot_smul_left]; ring

private lemma dot_sum_right {ι : Type*} (s : Finset ι) (u : ℝ × ℝ) (f : ι → ℝ × ℝ) :
    dot u (∑ i ∈ s, f i) = ∑ i ∈ s, dot u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot_zero_right']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dot_add_right, ih]

private lemma gridIntersect_fst_eq (γ : Fin 5 → ℝ) {r s : Fin 5} (h : r ≠ s) (kr ks : ℤ) :
    dot (gridIntersect γ r s kr ks) (gridVec r) + γ r = (kr : ℝ) := by
  have hd : cross (gridVec r) (gridVec s) ≠ 0 := cross_gridVec_ne_zero h
  unfold gridIntersect dot
  dsimp only
  field_simp [hd]
  unfold cross
  ring

private lemma gridIntersect_snd_eq (γ : Fin 5 → ℝ) {r s : Fin 5} (h : r ≠ s) (kr ks : ℤ) :
    dot (gridIntersect γ r s kr ks) (gridVec s) + γ s = (ks : ℝ) := by
  have hd : cross (gridVec r) (gridVec s) ≠ 0 := cross_gridVec_ne_zero h
  unfold gridIntersect dot
  dsimp only
  field_simp [hd]
  unfold cross
  ring

private lemma gridIntersect_unique (γ : Fin 5 → ℝ) {r s : Fin 5} (h : r ≠ s) (kr ks : ℤ)
    (x : ℝ × ℝ)
    (hr : dot x (gridVec r) + γ r = (kr : ℝ))
    (hs : dot x (gridVec s) + γ s = (ks : ℝ)) :
    x = gridIntersect γ r s kr ks := by
  have hd : cross (gridVec r) (gridVec s) ≠ 0 := cross_gridVec_ne_zero h
  unfold gridIntersect
  dsimp only
  unfold dot at hr hs
  apply Prod.ext
  · apply mul_right_cancel₀ hd
    field_simp [hd]
    unfold cross
    linear_combination (gridVec s).2 * hr - (gridVec r).2 * hs
  · apply mul_right_cancel₀ hd
    field_simp [hd]
    unfold cross
    linear_combination -(gridVec s).1 * hr + (gridVec r).1 * hs

private lemma vertexPos_add (K₁ K₂ : Fin 5 → ℤ) :
    vertexPos (fun j => K₁ j + K₂ j) = vertexPos K₁ + vertexPos K₂ := by
  unfold vertexPos
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [add_smul]

private lemma vertexPos_zero : vertexPos (fun _ => 0) = (0, 0) := by
  unfold vertexPos
  ext <;> simp

private lemma vertexPos_basisInt (r : Fin 5) : vertexPos (basisInt r) = gridVec r := by
  unfold vertexPos basisInt
  rw [Finset.sum_eq_single r]
  · simp
  · intro b _ hbr
    simp [hbr]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

private lemma tileVertex_eq (γ : Fin 5 → ℝ) (T : GridTile) (er es : Bool) :
    tileVertex γ T er es =
      vertexPos (dualLabel γ (tilePoint γ T)) +
      (if er then gridVec T.r else (0, 0)) +
      (if es then gridVec T.s else (0, 0)) := by
  unfold tileVertex tileVertexLabel
  have h1 : (fun j => dualLabel γ (tilePoint γ T) j +
      (if er then basisInt T.r j else 0) +
      (if es then basisInt T.s j else 0)) =
      (fun j => (dualLabel γ (tilePoint γ T) j +
        (if er then basisInt T.r j else 0)) +
        (if es then basisInt T.s j else 0)) := rfl
  rw [h1, vertexPos_add, vertexPos_add]
  congr 1
  · congr 1
    cases er
    · simp [vertexPos_zero]
    · simp [vertexPos_basisInt]
  · cases es
    · simp [vertexPos_zero]
    · simp [vertexPos_basisInt]

private lemma distSq_eq_dot_sub (u v : ℝ × ℝ) : distSq u v = dot (u - v) (u - v) := by
  unfold distSq dot; simp; ring

private lemma distSq_symm (u v : ℝ × ℝ) : distSq u v = distSq v u := by
  unfold distSq; ring

private lemma part1_geometry (γ : Fin 5 → ℝ) (T : GridTile) :
    (distSq (tileVertex γ T false false) (tileVertex γ T true false) = 1 ∧
     distSq (tileVertex γ T true false) (tileVertex γ T true true) = 1 ∧
     distSq (tileVertex γ T true true) (tileVertex γ T false true) = 1 ∧
     distSq (tileVertex γ T false true) (tileVertex γ T false false) = 1 ∧
     tileVertex γ T true false - tileVertex γ T false false = gridVec T.r ∧
     tileVertex γ T true true - tileVertex γ T false true = gridVec T.r ∧
     tileVertex γ T false true - tileVertex γ T false false = gridVec T.s ∧
     tileVertex γ T true true - tileVertex γ T true false = gridVec T.s) := by
  have h1 : tileVertex γ T true false - tileVertex γ T false false = gridVec T.r := by
    rw [tileVertex_eq, tileVertex_eq]; ext <;> simp
  have h2 : tileVertex γ T true true - tileVertex γ T false true = gridVec T.r := by
    rw [tileVertex_eq, tileVertex_eq]; ext <;> simp
  have h3 : tileVertex γ T false true - tileVertex γ T false false = gridVec T.s := by
    rw [tileVertex_eq, tileVertex_eq]; ext <;> simp
  have h4 : tileVertex γ T true true - tileVertex γ T true false = gridVec T.s := by
    rw [tileVertex_eq, tileVertex_eq]; ext <;> simp
  refine ⟨?_, ?_, ?_, ?_, h1, h2, h3, h4⟩
  · rw [distSq_symm, distSq_eq_dot_sub, h1, dot_gridVec_self]
  · rw [distSq_symm, distSq_eq_dot_sub, h4, dot_gridVec_self]
  · rw [distSq_eq_dot_sub, h2, dot_gridVec_self]
  · rw [distSq_eq_dot_sub, h3, dot_gridVec_self]

private lemma part1_angles (T : GridTile) :
    (isFat T = true →
      dot (gridVec T.r) (gridVec T.s) = Real.cos (2 * Real.pi / 5) ∧
      Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4) ∧
    (isFat T = false →
      dot (gridVec T.r) (gridVec T.s) = -Real.cos (Real.pi / 5) ∧
      Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4) := by
  constructor
  · intro hf
    unfold isFat at hf
    have hd : T.s.val - T.r.val = 1 ∨ T.s.val - T.r.val = 4 := by
      simpa using hf
    exact ⟨dot_gridVec_fat T.lt hd, cos_two_pi_div_five⟩
  · intro ht
    unfold isFat at ht
    have hnot : ¬ (T.s.val - T.r.val = 1 ∨ T.s.val - T.r.val = 4) := by
      simpa using ht
    have hlt : T.r.val < T.s.val := T.lt
    have hs : T.s.val < 5 := T.s.isLt
    have hd : T.s.val - T.r.val = 2 ∨ T.s.val - T.r.val = 3 := by omega
    exact ⟨dot_gridVec_thin T.lt hd, Real.cos_pi_div_five⟩

private lemma fin5_other_card (a b : Fin 5) (h : a ≠ b) :
    (Finset.univ.filter (fun j : Fin 5 => ¬ (j = a ∨ j = b))).card = 3 := by
  revert a b h; decide

private lemma part1_vertex_index (γ : Fin 5 → ℝ) (hγ : IsRegularPentagrid γ) (T : GridTile)
    (er es : Bool) :
    1 ≤ (∑ j : Fin 5, tileVertexLabel γ T er es j) ∧
    (∑ j : Fin 5, tileVertexLabel γ T er es j) ≤ 4 := by
  set x := tilePoint γ T
  have hne : T.r ≠ T.s := ne_of_lt T.lt
  have hr : dot x (gridVec T.r) + γ T.r = (T.kr : ℝ) :=
    gridIntersect_fst_eq γ hne T.kr T.ks
  have hs : dot x (gridVec T.s) + γ T.s = (T.ks : ℝ) :=
    gridIntersect_snd_eq γ hne T.kr T.ks
  have hsum_f : (∑ j : Fin 5, (dot x (gridVec j) + γ j)) = 0 := by
    rw [Finset.sum_add_distrib, ← dot_sum_right, sum_gridVec, dot_zero_right, hγ.1, add_zero]
  have hle_j : ∀ j : Fin 5, dot x (gridVec j) + γ j ≤ (dualLabel γ x j : ℝ) := by
    intro j; exact Int.le_ceil _
  have hlt_j : ∀ j : Fin 5, j ≠ T.r → j ≠ T.s →
      dot x (gridVec j) + γ j < (dualLabel γ x j : ℝ) := by
    intro j hjr hjs
    apply lt_of_le_of_ne (hle_j j)
    intro heq
    exact hγ.2 x T.r T.s j hne hjs.symm hjr.symm T.kr T.ks (dualLabel γ x j) ⟨hr, hs, heq⟩
  have hub_j : ∀ j : Fin 5, j ≠ T.r → j ≠ T.s →
      (dualLabel γ x j : ℝ) < dot x (gridVec j) + γ j + 1 := by
    intro j _ _
    exact Int.ceil_lt_add_one _
  have hEq_r : (dualLabel γ x T.r : ℝ) = dot x (gridVec T.r) + γ T.r := by
    unfold dualLabel; rw [hr]; simp
  have hEq_s : (dualLabel γ x T.s : ℝ) = dot x (gridVec T.s) + γ T.s := by
    unfold dualLabel; rw [hs]; simp
  have hex_other : ∃ j0 : Fin 5, j0 ≠ T.r ∧ j0 ≠ T.s := by
    have : ∀ a b : Fin 5, ∃ c : Fin 5, c ≠ a ∧ c ≠ b := by decide
    exact this T.r T.s
  obtain ⟨j0, hj0r, hj0s⟩ := hex_other
  have hlow_real : (0 : ℝ) < ∑ j : Fin 5, (dualLabel γ x j : ℝ) := by
    rw [← hsum_f]
    apply Finset.sum_lt_sum
    · intro j _; exact hle_j j
    · exact ⟨j0, Finset.mem_univ j0, hlt_j j0 hj0r hj0s⟩
  have hup_real : (∑ j : Fin 5, (dualLabel γ x j : ℝ)) < 3 := by
    have hsum_add : (∑ j : Fin 5, (dot x (gridVec j) + γ j +
        if j = T.r ∨ j = T.s then (0 : ℝ) else 1)) = 3 := by
      rw [Finset.sum_add_distrib, hsum_f, zero_add]
      simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      exact_mod_cast fin5_other_card T.r T.s hne
    rw [← hsum_add]
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : j = T.r ∨ j = T.s
      · rw [if_pos hj, add_zero]
        rcases hj with rfl | rfl
        · exact le_of_eq hEq_r
        · exact le_of_eq hEq_s
      · rw [if_neg hj]
        push Not at hj
        exact le_of_lt (hub_j j hj.1 hj.2)
    · refine ⟨j0, Finset.mem_univ j0, ?_⟩
      have hj0 : ¬ (j0 = T.r ∨ j0 = T.s) := by tauto
      rw [if_neg hj0]
      exact hub_j j0 hj0r hj0s
  have hlow_int : (1 : ℤ) ≤ ∑ j : Fin 5, dualLabel γ x j := by
    have : (0 : ℤ) < ∑ j : Fin 5, dualLabel γ x j := by exact_mod_cast hlow_real
    omega
  have hup_int : ∑ j : Fin 5, dualLabel γ x j ≤ (2 : ℤ) := by
    have : ∑ j : Fin 5, dualLabel γ x j < (3 : ℤ) := by exact_mod_cast hup_real
    omega
  have hsum_basis : ∀ r : Fin 5, (∑ j : Fin 5, basisInt r j) = 1 := by
    intro r
    unfold basisInt
    rw [Finset.sum_eq_single r] <;> simp
  have hsum_tv : (∑ j : Fin 5, tileVertexLabel γ T er es j) =
      (∑ j : Fin 5, dualLabel γ x j) + (if er then 1 else 0) + (if es then 1 else 0) := by
    unfold tileVertexLabel
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      cases er <;> simp [hsum_basis]
    · cases es <;> simp [hsum_basis]
  rw [hsum_tv]
  cases er <;> cases es <;> simp <;> omega

/-! ### Section 3: Part 2 (Algorithmic stepAcross, uniqueness, and exact edge sharing) -/

private lemma edgeLine_ne_otherLine (T : GridTile) (alongS : Bool) :
    edgeLine T alongS ≠ otherLine T alongS := by
  cases alongS
  · exact ne_of_lt T.lt
  · exact ne_of_gt T.lt

private lemma tilePoint_edgeLine (γ : Fin 5 → ℝ) (T : GridTile) (alongS : Bool) :
    dot (tilePoint γ T) (gridVec (edgeLine T alongS)) + γ (edgeLine T alongS) =
      (edgeLineIndex T alongS : ℝ) := by
  cases alongS
  · exact gridIntersect_fst_eq γ (ne_of_lt T.lt) T.kr T.ks
  · exact gridIntersect_snd_eq γ (ne_of_lt T.lt) T.kr T.ks

private lemma tilePoint_otherLine (γ : Fin 5 → ℝ) (T : GridTile) (alongS : Bool) :
    dot (tilePoint γ T) (gridVec (otherLine T alongS)) + γ (otherLine T alongS) =
      (otherLineIndex T alongS : ℝ) := by
  cases alongS
  · exact gridIntersect_snd_eq γ (ne_of_lt T.lt) T.kr T.ks
  · exact gridIntersect_fst_eq γ (ne_of_lt T.lt) T.kr T.ks

private lemma dot_cross_identity (v u₁ u₂ u₃ : ℝ × ℝ) :
    dot v u₃ * cross u₁ u₂ - cross u₁ u₃ * dot v u₂ = dot v u₁ * cross u₃ u₂ := by
  unfold dot cross; ring

private lemma line_affine_rel (γ : Fin 5 → ℝ) (T : GridTile) (alongS : Bool)
    (x : ℝ × ℝ)
    (hx : dot x (gridVec (edgeLine T alongS)) + γ (edgeLine T alongS) =
      (edgeLineIndex T alongS : ℝ))
    (j : Fin 5) :
    (dot x (gridVec j) + γ j) - (dot (tilePoint γ T) (gridVec j) + γ j) =
      stepSlope T alongS j *
        ((dot x (gridVec (otherLine T alongS)) + γ (otherLine T alongS)) -
          (otherLineIndex T alongS : ℝ)) := by
  set a := edgeLine T alongS
  set b := otherLine T alongS
  have hab : a ≠ b := edgeLine_ne_otherLine T alongS
  have hd : cross (gridVec a) (gridVec b) ≠ 0 := cross_gridVec_ne_zero hab
  have ha1 : dot (tilePoint γ T) (gridVec a) + γ a = (edgeLineIndex T alongS : ℝ) :=
    tilePoint_edgeLine γ T alongS
  have hb1 : dot (tilePoint γ T) (gridVec b) + γ b = (otherLineIndex T alongS : ℝ) :=
    tilePoint_otherLine γ T alongS
  have hva : dot (x - tilePoint γ T) (gridVec a) = 0 := by
    unfold dot; simp; linarith [show x.1 * (gridVec a).1 + x.2 * (gridVec a).2 + γ a =
      (tilePoint γ T).1 * (gridVec a).1 + (tilePoint γ T).2 * (gridVec a).2 + γ a by
      simpa [dot] using hx.trans ha1.symm]
  have hid := dot_cross_identity (x - tilePoint γ T) (gridVec a) (gridVec b) (gridVec j)
  rw [hva, zero_mul] at hid
  have h1 : (dot x (gridVec j) + γ j) - (dot (tilePoint γ T) (gridVec j) + γ j) =
      dot (x - tilePoint γ T) (gridVec j) := by
    unfold dot; simp; ring
  have h2 : (dot x (gridVec b) + γ b) - (otherLineIndex T alongS : ℝ) =
      dot (x - tilePoint γ T) (gridVec b) := by
    rw [← hb1]; unfold dot; simp; ring
  rw [h1, h2]
  unfold stepSlope
  change dot (x - tilePoint γ T) (gridVec j) =
    cross (gridVec a) (gridVec j) / cross (gridVec a) (gridVec b) *
      dot (x - tilePoint γ T) (gridVec b)
  field_simp [hd]
  linarith

private lemma stepSlope_ne_zero (T : GridTile) (alongS : Bool) {j : Fin 5}
    (hj : j ≠ edgeLine T alongS) : stepSlope T alongS j ≠ 0 := by
  unfold stepSlope
  exact div_ne_zero (cross_gridVec_ne_zero hj.symm)
    (cross_gridVec_ne_zero (edgeLine_ne_otherLine T alongS))

private lemma sgn_mul_self (side : Bool) :
    (if side then (1 : ℝ) else -1) * (if side then (1 : ℝ) else -1) = 1 := by
  cases side <;> norm_num

private lemma sgn_ne_zero (side : Bool) : (if side then (1 : ℝ) else -1) ≠ 0 := by
  cases side <;> norm_num

private lemma candDist_pos (γ : Fin 5 → ℝ) (T : GridTile) (alongS side : Bool) {j : Fin 5}
    (hj : j ≠ edgeLine T alongS) : 0 < candDist γ T alongS side j := by
  unfold candDist candLineIdx
  dsimp only
  set sgn : ℝ := if side then 1 else -1
  set α : ℝ := stepSlope T alongS j
  set cj : ℝ := dot (tilePoint γ T) (gridVec j) + γ j
  have hα : α ≠ 0 := stepSlope_ne_zero T alongS hj
  have hsgn : sgn ≠ 0 := sgn_ne_zero side
  have hsq : sgn * sgn = 1 := sgn_mul_self side
  have hprod : sgn * α ≠ 0 := mul_ne_zero hsgn hα
  have hrewrite : ∀ k : ℤ, sgn * ((k : ℝ) - cj) / α = ((k : ℝ) - cj) / (sgn * α) := by
    intro k
    field_simp [hα, hsgn]
    linear_combination ((k : ℝ) - cj) * hsq
  split_ifs with hpos
  · rw [hrewrite]
    apply div_pos _ hpos
    push_cast
    linarith [Int.lt_floor_add_one cj]
  · have hneg : sgn * α < 0 := lt_of_le_of_ne (not_lt.mp hpos) hprod
    rw [hrewrite]
    apply div_pos_of_neg_of_neg _ hneg
    push_cast
    linarith [Int.ceil_lt_add_one cj]

private lemma candDist_le_of_crossing (γ : Fin 5 → ℝ) (T : GridTile) (alongS side : Bool)
    {x : ℝ × ℝ}
    (hx_a : dot x (gridVec (edgeLine T alongS)) + γ (edgeLine T alongS) =
      (edgeLineIndex T alongS : ℝ))
    (hx_side : 0 < (if side then (1 : ℝ) else -1) *
      ((dot x (gridVec (otherLine T alongS)) + γ (otherLine T alongS)) -
        (otherLineIndex T alongS : ℝ)))
    {j : Fin 5} (hj : j ≠ edgeLine T alongS) {k : ℤ}
    (hx_j : dot x (gridVec j) + γ j = (k : ℝ)) :
    candDist γ T alongS side j ≤
      (if side then (1 : ℝ) else -1) *
        ((dot x (gridVec (otherLine T alongS)) + γ (otherLine T alongS)) -
          (otherLineIndex T alongS : ℝ)) := by
  set sgn : ℝ := if side then 1 else -1
  set α : ℝ := stepSlope T alongS j
  set cj : ℝ := dot (tilePoint γ T) (gridVec j) + γ j
  set w : ℝ := sgn * ((dot x (gridVec (otherLine T alongS)) + γ (otherLine T alongS)) -
    (otherLineIndex T alongS : ℝ))
  have hα : α ≠ 0 := stepSlope_ne_zero T alongS hj
  have hsgn : sgn ≠ 0 := sgn_ne_zero side
  have hsq : sgn * sgn = 1 := sgn_mul_self side
  have hrel := line_affine_rel γ T alongS x hx_a j
  rw [hx_j] at hrel
  have hrel2 : (k : ℝ) - cj = (sgn * α) * w := by
    have hfb : (dot x (gridVec (otherLine T alongS)) + γ (otherLine T alongS)) -
        (otherLineIndex T alongS : ℝ) = sgn * w := by
      dsimp only [w]
      linear_combination -((dot x (gridVec (otherLine T alongS)) + γ (otherLine T alongS)) -
        (otherLineIndex T alongS : ℝ)) * hsq
    rw [hfb] at hrel
    linarith
  have hw_eq : w = ((k : ℝ) - cj) / (sgn * α) := by
    have hprod : sgn * α ≠ 0 := mul_ne_zero hsgn hα
    field_simp [hprod]
    linarith
  unfold candDist candLineIdx
  dsimp only
  change sgn * (((if 0 < sgn * α then ⌊cj⌋ + 1 else ⌈cj⌉ - 1 : ℤ) : ℝ) - cj) / α ≤ w
  have hrewrite : ∀ m : ℤ, sgn * ((m : ℝ) - cj) / α = ((m : ℝ) - cj) / (sgn * α) := by
    intro m
    field_simp [hα, hsgn]
    linear_combination ((m : ℝ) - cj) * hsq
  split_ifs with hpos
  · rw [hrewrite, hw_eq]
    apply div_le_div_of_nonneg_right _ (le_of_lt hpos)
    have hlt : cj < (k : ℝ) := by nlinarith
    have hle : ⌊cj⌋ + 1 ≤ k := by
      have : ⌊cj⌋ < k := Int.floor_lt.mpr hlt
      omega
    have hleR : ((⌊cj⌋ + 1 : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
    linarith
  · have hneg : sgn * α < 0 := lt_of_le_of_ne (not_lt.mp hpos) (mul_ne_zero hsgn hα)
    rw [hrewrite, hw_eq]
    rw [div_le_iff_of_neg hneg, div_mul_cancel₀ _ (ne_of_lt hneg)]
    have hlt : (k : ℝ) < cj := by nlinarith
    have hle : k ≤ ⌈cj⌉ - 1 := by
      have : k < ⌈cj⌉ := Int.lt_ceil.mpr hlt
      omega
    have hleR : (k : ℝ) ≤ ((⌈cj⌉ - 1 : ℤ) : ℝ) := by exact_mod_cast hle
    linarith

private lemma pickCloser_le_left (d : Fin 5 → ℝ) (j₁ j₂ : Fin 5) :
    d (pickCloser d j₁ j₂) ≤ d j₁ := by
  unfold pickCloser; split_ifs with h
  · exact le_rfl
  · exact le_of_not_ge h

private lemma pickCloser_le_right (d : Fin 5 → ℝ) (j₁ j₂ : Fin 5) :
    d (pickCloser d j₁ j₂) ≤ d j₂ := by
  unfold pickCloser; split_ifs with h
  · exact h
  · exact le_rfl

private lemma nextGridFamily_ne (γ : Fin 5 → ℝ) (T : GridTile) (alongS side : Bool) :
    nextGridFamily γ T alongS side ≠ edgeLine T alongS := by
  unfold nextGridFamily pickCloser
  dsimp only
  have h1 : ∀ a : Fin 5, a + 1 ≠ a := by decide
  have h2 : ∀ a : Fin 5, a + 2 ≠ a := by decide
  have h3 : ∀ a : Fin 5, a + 3 ≠ a := by decide
  have h4 : ∀ a : Fin 5, a + 4 ≠ a := by decide
  split_ifs <;> first
    | exact h1 (edgeLine T alongS)
    | exact h2 (edgeLine T alongS)
    | exact h3 (edgeLine T alongS)
    | exact h4 (edgeLine T alongS)

private lemma fin5_ne_cases (a j : Fin 5) (h : j ≠ a) :
    j = a + 1 ∨ j = a + 2 ∨ j = a + 3 ∨ j = a + 4 := by
  revert a j h; decide

private lemma nextGridFamily_le (γ : Fin 5 → ℝ) (T : GridTile) (alongS side : Bool)
    {j : Fin 5} (hj : j ≠ edgeLine T alongS) :
    candDist γ T alongS side (nextGridFamily γ T alongS side) ≤
      candDist γ T alongS side j := by
  set a := edgeLine T alongS
  set d := candDist γ T alongS side
  have h1 : d (nextGridFamily γ T alongS side) ≤ d (a + 1) :=
    (pickCloser_le_left d _ _).trans (pickCloser_le_left d _ _)
  have h2 : d (nextGridFamily γ T alongS side) ≤ d (a + 2) :=
    (pickCloser_le_left d _ _).trans (pickCloser_le_right d _ _)
  have h3 : d (nextGridFamily γ T alongS side) ≤ d (a + 3) :=
    (pickCloser_le_right d _ _).trans (pickCloser_le_left d _ _)
  have h4 : d (nextGridFamily γ T alongS side) ≤ d (a + 4) :=
    (pickCloser_le_right d _ _).trans (pickCloser_le_right d _ _)
  rcases fin5_ne_cases a j hj with rfl | rfl | rfl | rfl <;> assumption

private lemma mkGridTile_mem_first (a t : Fin 5) (h : a ≠ t) (ka kt : ℤ) :
    let T₂ := mkGridTile a t h ka kt
    (T₂.r = a ∧ T₂.kr = ka) ∨ (T₂.s = a ∧ T₂.ks = ka) := by
  unfold mkGridTile
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private lemma mkGridTile_tilePoint_first (γ : Fin 5 → ℝ) (a t : Fin 5) (h : a ≠ t) (ka kt : ℤ) :
    dot (tilePoint γ (mkGridTile a t h ka kt)) (gridVec a) + γ a = (ka : ℝ) := by
  unfold tilePoint mkGridTile
  split_ifs with hlt
  · exact gridIntersect_fst_eq γ h ka kt
  · exact gridIntersect_snd_eq γ h.symm kt ka

private lemma mkGridTile_tilePoint_second (γ : Fin 5 → ℝ) (a t : Fin 5) (h : a ≠ t) (ka kt : ℤ) :
    dot (tilePoint γ (mkGridTile a t h ka kt)) (gridVec t) + γ t = (kt : ℝ) := by
  unfold tilePoint mkGridTile
  split_ifs with hlt
  · exact gridIntersect_snd_eq γ h ka kt
  · exact gridIntersect_fst_eq γ h.symm kt ka

private lemma gridTile_ext {T₁ T₂ : GridTile}
    (hr : T₁.r = T₂.r) (hs : T₁.s = T₂.s) (hkr : T₁.kr = T₂.kr) (hks : T₁.ks = T₂.ks) :
    T₁ = T₂ := by
  cases T₁; cases T₂; simp only at hr hs hkr hks; subst hr; subst hs; subst hkr; subst hks; rfl

private lemma stepAcross_isNeighborAcross (γ : Fin 5 → ℝ) (T : GridTile) (alongS side : Bool) :
    IsNeighborAcross γ T alongS side (stepAcross γ T alongS side) := by
  unfold IsNeighborAcross
  dsimp only
  set a := edgeLine T alongS
  set b := otherLine T alongS
  set ka := edgeLineIndex T alongS
  set kb := otherLineIndex T alongS
  set t := nextGridFamily γ T alongS side
  set kt := candLineIdx γ T alongS side t
  set T₂ := stepAcross γ T alongS side
  set x₁ := tilePoint γ T
  set x₂ := tilePoint γ T₂
  set sgn : ℝ := if side then 1 else -1
  have ht_ne : t ≠ a := nextGridFamily_ne γ T alongS side
  have hx₂_a : dot x₂ (gridVec a) + γ a = (ka : ℝ) :=
    mkGridTile_tilePoint_first γ a t ht_ne.symm ka kt
  have hx₂_t : dot x₂ (gridVec t) + γ t = (kt : ℝ) :=
    mkGridTile_tilePoint_second γ a t ht_ne.symm ka kt
  have hrel : (kt : ℝ) - (dot x₁ (gridVec t) + γ t) =
      stepSlope T alongS t * ((dot x₂ (gridVec b) + γ b) - (kb : ℝ)) := by
    have h := line_affine_rel γ T alongS x₂ hx₂_a t
    rw [hx₂_t] at h
    exact h
  have hα : stepSlope T alongS t ≠ 0 := stepSlope_ne_zero T alongS ht_ne
  have hw₂ : sgn * ((dot x₂ (gridVec b) + γ b) - (kb : ℝ)) = candDist γ T alongS side t := by
    unfold candDist
    change sgn * ((dot x₂ (gridVec b) + γ b) - (kb : ℝ)) =
      sgn * ((kt : ℝ) - (dot x₁ (gridVec t) + γ t)) / stepSlope T alongS t
    rw [hrel]
    field_simp [hα]
  have hw₂_pos : 0 < sgn * ((dot x₂ (gridVec b) + γ b) - (kb : ℝ)) := by
    rw [hw₂]; exact candDist_pos γ T alongS side ht_ne
  refine ⟨mkGridTile_mem_first a t ht_ne.symm ka kt, ?_, ?_⟩
  · dsimp only [sgn] at hw₂_pos
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte] at hw₂_pos ⊢; linarith
    · simp only [↓reduceIte] at hw₂_pos ⊢; linarith
  · intro u hu0 hu1 j hj k hjk
    set y := (1 - u) • x₁ + u • x₂
    have hx₁_a : dot x₁ (gridVec a) + γ a = (ka : ℝ) := tilePoint_edgeLine γ T alongS
    have hx₁_b : dot x₁ (gridVec b) + γ b = (kb : ℝ) := tilePoint_otherLine γ T alongS
    have hy_a : dot y (gridVec a) + γ a = (ka : ℝ) := by
      dsimp only [y]
      rw [affine_comb_dot, hx₁_a, hx₂_a]
      ring
    have hy_b : (dot y (gridVec b) + γ b) - (kb : ℝ) =
        u * ((dot x₂ (gridVec b) + γ b) - (kb : ℝ)) := by
      dsimp only [y]
      rw [affine_comb_dot, hx₁_b]
      ring
    have hwy : sgn * ((dot y (gridVec b) + γ b) - (kb : ℝ)) =
        u * (sgn * ((dot x₂ (gridVec b) + γ b) - (kb : ℝ))) := by
      rw [hy_b]; ring
    have hwy_pos : 0 < sgn * ((dot y (gridVec b) + γ b) - (kb : ℝ)) := by
      rw [hwy]; exact mul_pos hu0 hw₂_pos
    have hwy_lt : sgn * ((dot y (gridVec b) + γ b) - (kb : ℝ)) < candDist γ T alongS side t := by
      rw [hwy, hw₂]; nlinarith [candDist_pos γ T alongS side ht_ne]
    have hle1 : candDist γ T alongS side j ≤ sgn * ((dot y (gridVec b) + γ b) - (kb : ℝ)) :=
      candDist_le_of_crossing γ T alongS side hy_a hwy_pos hj hjk
    have hle2 : candDist γ T alongS side t ≤ candDist γ T alongS side j :=
      nextGridFamily_le γ T alongS side hj
    linarith

private lemma isNeighborAcross_unique (γ : Fin 5 → ℝ) (hγ : IsRegularPentagrid γ)
    (T : GridTile) (alongS side : Bool) (T' : GridTile)
    (hN : IsNeighborAcross γ T alongS side T') :
    T' = stepAcross γ T alongS side := by
  unfold IsNeighborAcross at hN
  dsimp only at hN
  obtain ⟨hmem', hside', hopen'⟩ := hN
  set a := edgeLine T alongS
  set b := otherLine T alongS
  set ka := edgeLineIndex T alongS
  set kb := otherLineIndex T alongS
  set t := nextGridFamily γ T alongS side
  set kt := candLineIdx γ T alongS side t
  set T₂ := stepAcross γ T alongS side
  set x₁ := tilePoint γ T
  set x₂ := tilePoint γ T₂
  set x' := tilePoint γ T'
  set sgn : ℝ := if side then 1 else -1
  have ht_ne : t ≠ a := nextGridFamily_ne γ T alongS side
  have hx₁_a : dot x₁ (gridVec a) + γ a = (ka : ℝ) := tilePoint_edgeLine γ T alongS
  have hx₁_b : dot x₁ (gridVec b) + γ b = (kb : ℝ) := tilePoint_otherLine γ T alongS
  have hx₂_a : dot x₂ (gridVec a) + γ a = (ka : ℝ) :=
    mkGridTile_tilePoint_first γ a t ht_ne.symm ka kt
  have hx₂_t : dot x₂ (gridVec t) + γ t = (kt : ℝ) :=
    mkGridTile_tilePoint_second γ a t ht_ne.symm ka kt
  have hw'_pos : 0 < sgn * ((dot x' (gridVec b) + γ b) - (kb : ℝ)) := by
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte] at hside' ⊢; dsimp only [sgn]; simp; linarith
    · simp only [↓reduceIte] at hside' ⊢; dsimp only [sgn]; simp; linarith
  have hdecomp : ∃ j' : Fin 5, ∃ k' : ℤ, j' ≠ a ∧
      dot x' (gridVec a) + γ a = (ka : ℝ) ∧
      dot x' (gridVec j') + γ j' = (k' : ℝ) ∧
      ((T'.r = a ∧ T'.kr = ka ∧ T'.s = j' ∧ T'.ks = k') ∨
       (T'.r = j' ∧ T'.kr = k' ∧ T'.s = a ∧ T'.ks = ka)) := by
    rcases hmem' with ⟨hr, hkr⟩ | ⟨hs, hks⟩
    · refine ⟨T'.s, T'.ks, ?_, ?_, ?_, Or.inl ⟨hr, hkr, rfl, rfl⟩⟩
      · rw [← hr]; exact ne_of_gt T'.lt
      · rw [← hr, ← hkr]; exact gridIntersect_fst_eq γ (ne_of_lt T'.lt) T'.kr T'.ks
      · exact gridIntersect_snd_eq γ (ne_of_lt T'.lt) T'.kr T'.ks
    · refine ⟨T'.r, T'.kr, ?_, ?_, ?_, Or.inr ⟨rfl, rfl, hs, hks⟩⟩
      · rw [← hs]; exact ne_of_lt T'.lt
      · rw [← hs, ← hks]; exact gridIntersect_snd_eq γ (ne_of_lt T'.lt) T'.kr T'.ks
      · exact gridIntersect_fst_eq γ (ne_of_lt T'.lt) T'.kr T'.ks
  obtain ⟨j', k', hj'_ne, hx'_a, hx'_j', hT'form⟩ := hdecomp
  have hw₂_eq : sgn * ((dot x₂ (gridVec b) + γ b) - (kb : ℝ)) = candDist γ T alongS side t := by
    have hrel : (kt : ℝ) - (dot x₁ (gridVec t) + γ t) =
        stepSlope T alongS t * ((dot x₂ (gridVec b) + γ b) - (kb : ℝ)) := by
      have h := line_affine_rel γ T alongS x₂ hx₂_a t
      rw [hx₂_t] at h
      exact h
    have hα : stepSlope T alongS t ≠ 0 := stepSlope_ne_zero T alongS ht_ne
    unfold candDist
    change sgn * ((dot x₂ (gridVec b) + γ b) - (kb : ℝ)) =
      sgn * ((kt : ℝ) - (dot x₁ (gridVec t) + γ t)) / stepSlope T alongS t
    rw [hrel]
    field_simp [hα]
  have hw₂_pos : 0 < sgn * ((dot x₂ (gridVec b) + γ b) - (kb : ℝ)) := by
    rw [hw₂_eq]; exact candDist_pos γ T alongS side ht_ne
  have hw'_ge : sgn * ((dot x₂ (gridVec b) + γ b) - (kb : ℝ)) ≤
      sgn * ((dot x' (gridVec b) + γ b) - (kb : ℝ)) := by
    rw [hw₂_eq]
    exact (nextGridFamily_le γ T alongS side hj'_ne).trans
      (candDist_le_of_crossing γ T alongS side hx'_a hw'_pos hj'_ne hx'_j')
  have hw'_eq : sgn * ((dot x' (gridVec b) + γ b) - (kb : ℝ)) =
      sgn * ((dot x₂ (gridVec b) + γ b) - (kb : ℝ)) := by
    apply le_antisymm _ hw'_ge
    by_contra hnot
    push Not at hnot
    set w' := sgn * ((dot x' (gridVec b) + γ b) - (kb : ℝ))
    set w₂ := sgn * ((dot x₂ (gridVec b) + γ b) - (kb : ℝ))
    set u := w₂ / w'
    have hu0 : 0 < u := div_pos hw₂_pos hw'_pos
    have hu1 : u < 1 := (div_lt_one hw'_pos).mpr hnot
    set y := (1 - u) • x₁ + u • x'
    have hy_a : dot y (gridVec a) + γ a = (ka : ℝ) := by
      dsimp only [y]; rw [affine_comb_dot, hx₁_a, hx'_a]; ring
    have hy_b : dot y (gridVec b) + γ b = dot x₂ (gridVec b) + γ b := by
      have hsgn : sgn ≠ 0 := sgn_ne_zero side
      have hw'ne : w' ≠ 0 := ne_of_gt hw'_pos
      have hlin : (dot y (gridVec b) + γ b) - (kb : ℝ) =
          u * ((dot x' (gridVec b) + γ b) - (kb : ℝ)) := by
        dsimp only [y]; rw [affine_comb_dot, hx₁_b]; ring
      have h1 : sgn * ((dot y (gridVec b) + γ b) - (kb : ℝ)) = w₂ := by
        rw [hlin]
        have hmul : sgn * (u * ((dot x' (gridVec b) + γ b) - (kb : ℝ))) = u * w' := by
          dsimp only [w']; ring
        rw [hmul]
        dsimp only [u]
        field_simp [hw'ne]
      have h2 : sgn * ((dot y (gridVec b) + γ b) - (dot x₂ (gridVec b) + γ b)) = 0 := by
        dsimp only [w₂] at h1; linarith
      rcases mul_eq_zero.mp h2 with h0 | h0
      · exact absurd h0 hsgn
      · linarith
    have hy_t : dot y (gridVec t) + γ t = (kt : ℝ) := by
      have hrel_y := line_affine_rel γ T alongS y hy_a t
      have hrel_2 := line_affine_rel γ T alongS x₂ hx₂_a t
      change (dot y (gridVec t) + γ t) - (dot x₁ (gridVec t) + γ t) =
        stepSlope T alongS t * ((dot y (gridVec b) + γ b) - (kb : ℝ)) at hrel_y
      change (dot x₂ (gridVec t) + γ t) - (dot x₁ (gridVec t) + γ t) =
        stepSlope T alongS t * ((dot x₂ (gridVec b) + γ b) - (kb : ℝ)) at hrel_2
      rw [hy_b] at hrel_y
      linarith
    exact hopen' u hu0 hu1 t ht_ne kt hy_t
  have hfb_eq : dot x' (gridVec b) + γ b = dot x₂ (gridVec b) + γ b := by
    have hsgn : sgn ≠ 0 := sgn_ne_zero side
    have h0 : sgn * ((dot x' (gridVec b) + γ b) - (dot x₂ (gridVec b) + γ b)) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hsgn
    · linarith
  have hx'_eq_x₂ : x' = x₂ := by
    have hab : a ≠ b := edgeLine_ne_otherLine T alongS
    have hd : cross (gridVec a) (gridVec b) ≠ 0 := cross_gridVec_ne_zero hab
    have hda : dot (x' - x₂) (gridVec a) = 0 := by
      unfold dot; simp; linarith [show x'.1 * (gridVec a).1 + x'.2 * (gridVec a).2 + γ a =
        x₂.1 * (gridVec a).1 + x₂.2 * (gridVec a).2 + γ a by simpa [dot] using hx'_a.trans hx₂_a.symm]
    have hdb : dot (x' - x₂) (gridVec b) = 0 := by
      unfold dot; simp; linarith [show x'.1 * (gridVec b).1 + x'.2 * (gridVec b).2 + γ b =
        x₂.1 * (gridVec b).1 + x₂.2 * (gridVec b).2 + γ b by simpa [dot] using hfb_eq]
    unfold dot cross at *
    apply Prod.ext
    · have h1 : (x'.1 - x₂.1) * ((gridVec a).1 * (gridVec b).2 - (gridVec a).2 * (gridVec b).1) = 0 := by
        simp only [Prod.fst_sub, Prod.snd_sub] at hda hdb
        linear_combination (gridVec b).2 * hda - (gridVec a).2 * hdb
      rcases mul_eq_zero.mp h1 with h | h
      · linarith
      · exact absurd h hd
    · have h1 : (x'.2 - x₂.2) * ((gridVec a).1 * (gridVec b).2 - (gridVec a).2 * (gridVec b).1) = 0 := by
        simp only [Prod.fst_sub, Prod.snd_sub] at hda hdb
        linear_combination -(gridVec b).1 * hda + (gridVec a).1 * hdb
      rcases mul_eq_zero.mp h1 with h | h
      · linarith
      · exact absurd h hd
  have hj'_eq_t : j' = t := by
    by_contra hne
    rw [hx'_eq_x₂] at hx'_j'
    exact hγ.2 x₂ a t j' ht_ne.symm (Ne.symm hne) hj'_ne.symm ka kt k' ⟨hx₂_a, hx₂_t, hx'_j'⟩
  subst hj'_eq_t
  have hk'_eq_kt : k' = kt := by
    rw [hx'_eq_x₂] at hx'_j'
    exact_mod_cast hx'_j'.symm.trans hx₂_t
  subst hk'_eq_kt
  dsimp only [T₂, stepAcross, mkGridTile]
  split_ifs with hlt
  · rcases hT'form with ⟨hr, hkr, hs, hks⟩ | ⟨hr, hkr, hs, hks⟩
    · exact gridTile_ext hr hs hkr hks
    · exfalso; have := T'.lt; rw [hr, hs] at this; exact absurd hlt (not_lt_of_gt this)
  · rcases hT'form with ⟨hr, hkr, hs, hks⟩ | ⟨hr, hkr, hs, hks⟩
    · exfalso; have := T'.lt; rw [hr, hs] at this; exact absurd this hlt
    · exact gridTile_ext hr hs hkr hks

private lemma edgeBaseLabel_eq (γ : Fin 5 → ℝ) (T : GridTile) (alongS side : Bool) (j : Fin 5) :
    edgeBaseLabel γ T alongS side j =
      dualLabel γ (tilePoint γ T) j + if side then basisInt (otherLine T alongS) j else 0 := by
  cases alongS <;> simp [edgeBaseLabel, tileVertexLabel, otherLine]

private lemma interp_hit {a b c : ℝ} (hne : b - a ≠ 0) :
    (1 - (c - a) / (b - a)) * a + ((c - a) / (b - a)) * b = c := by
  field_simp [hne]
  ring

private lemma midpoint_dualLabel_eq (γ : Fin 5 → ℝ) (hγ : IsRegularPentagrid γ)
    (T : GridTile) (alongS side : Bool) (y : ℝ × ℝ)
    (hy_a : dot y (gridVec (edgeLine T alongS)) + γ (edgeLine T alongS) =
      (edgeLineIndex T alongS : ℝ))
    (hy_side : if side then (otherLineIndex T alongS : ℝ) <
        dot y (gridVec (otherLine T alongS)) + γ (otherLine T alongS)
      else dot y (gridVec (otherLine T alongS)) + γ (otherLine T alongS) <
        (otherLineIndex T alongS : ℝ))
    (hseg : ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ j : Fin 5, j ≠ edgeLine T alongS → ∀ k : ℤ,
      dot ((1 - u) • tilePoint γ T + u • y) (gridVec j) + γ j ≠ (k : ℝ)) :
    ∀ j : Fin 5, edgeBaseLabel γ T alongS side j = dualLabel γ y j := by
  set a := edgeLine T alongS
  set b := otherLine T alongS
  set ka := edgeLineIndex T alongS
  set kb := otherLineIndex T alongS
  set x := tilePoint γ T
  have hab : a ≠ b := edgeLine_ne_otherLine T alongS
  have hx_a : dot x (gridVec a) + γ a = (ka : ℝ) := tilePoint_edgeLine γ T alongS
  have hx_b : dot x (gridVec b) + γ b = (kb : ℝ) := tilePoint_otherLine γ T alongS
  intro j
  rw [edgeBaseLabel_eq]
  by_cases hja : j = a
  · subst hja
    have hba : basisInt b a = 0 := by unfold basisInt; simp [hab]
    unfold dualLabel
    rw [hx_a, hy_a, hba]
    cases side <;> simp
  · by_cases hjb : j = b
    · subst hjb
      have hbb : basisInt b b = 1 := by unfold basisInt; simp
      unfold dualLabel
      rw [hx_b, hbb]
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Int.ceil_intCast] at hy_side ⊢
        symm
        rw [Int.ceil_eq_iff]
        refine ⟨?_, le_of_lt hy_side⟩
        by_contra hnot
        push Not at hnot
        set fy := dot y (gridVec b) + γ b
        have hne : fy - (kb : ℝ) ≠ 0 := by linarith
        set u := (((kb : ℝ) - 1) - (kb : ℝ)) / (fy - (kb : ℝ))
        have hu0 : 0 < u := by
          dsimp only [u]; apply div_pos_of_neg_of_neg <;> linarith
        have hu1 : u ≤ 1 := by
          dsimp only [u]; rw [div_le_one_of_neg (by linarith)]; linarith
        have hit : dot ((1 - u) • x + u • y) (gridVec b) + γ b = ((kb - 1 : ℤ) : ℝ) := by
          rw [affine_comb_dot, hx_b]
          have hcalc := interp_hit (a := (kb : ℝ)) (b := fy) (c := (kb : ℝ) - 1) hne
          push_cast
          exact hcalc
        exact hseg u hu0 hu1 b hab.symm (kb - 1) hit
      · simp only [↓reduceIte, Int.ceil_intCast] at hy_side ⊢
        symm
        rw [Int.ceil_eq_iff]
        refine ⟨by push_cast; linarith, ?_⟩
        by_contra hnot
        push Not at hnot
        set fy := dot y (gridVec b) + γ b
        have hne : fy - (kb : ℝ) ≠ 0 := by linarith
        set u := (((kb : ℝ) + 1) - (kb : ℝ)) / (fy - (kb : ℝ))
        have hu0 : 0 < u := by
          dsimp only [u]; apply div_pos <;> linarith
        have hu1 : u ≤ 1 := by
          dsimp only [u]; rw [div_le_one (by linarith)]; push_cast at hnot; linarith
        have hit : dot ((1 - u) • x + u • y) (gridVec b) + γ b = ((kb + 1 : ℤ) : ℝ) := by
          rw [affine_comb_dot, hx_b]
          have hcalc := interp_hit (a := (kb : ℝ)) (b := fy) (c := (kb : ℝ) + 1) hne
          push_cast
          exact hcalc
        exact hseg u hu0 hu1 b hab.symm (kb + 1) hit
    · have hbj : basisInt b j = 0 := by unfold basisInt; simp [hjb]
      rw [hbj]
      simp only [ite_self, add_zero]
      set fx := dot x (gridVec j) + γ j
      set fy := dot y (gridVec j) + γ j
      set m : ℤ := ⌈fx⌉
      have hfx_lt_m : fx < (m : ℝ) := by
        apply lt_of_le_of_ne (Int.le_ceil fx)
        intro heq
        exact hγ.2 x a b j hab (Ne.symm hjb) (Ne.symm hja) ka kb m ⟨hx_a, hx_b, heq⟩
      have hm_sub_lt : (m : ℝ) - 1 < fx := by
        linarith [Int.ceil_lt_add_one fx]
      change m = ⌈fy⌉
      symm
      rw [Int.ceil_eq_iff]
      constructor
      · by_contra hnot
        push Not at hnot
        have hne : fy - fx ≠ 0 := by linarith
        set u := (((m : ℝ) - 1) - fx) / (fy - fx)
        have hu0 : 0 < u := by
          dsimp only [u]; apply div_pos_of_neg_of_neg <;> linarith
        have hu1 : u ≤ 1 := by
          dsimp only [u]; rw [div_le_one_of_neg (by linarith)]; linarith
        have hit : dot ((1 - u) • x + u • y) (gridVec j) + γ j = ((m - 1 : ℤ) : ℝ) := by
          rw [affine_comb_dot]
          have hcalc := interp_hit (a := fx) (b := fy) (c := (m : ℝ) - 1) hne
          push_cast
          exact hcalc
        exact hseg u hu0 hu1 j hja (m - 1) hit
      · by_contra hnot
        push Not at hnot
        have hne : fy - fx ≠ 0 := by linarith
        set u := ((m : ℝ) - fx) / (fy - fx)
        have hu0 : 0 < u := by
          dsimp only [u]; apply div_pos <;> linarith
        have hu1 : u ≤ 1 := by
          dsimp only [u]; rw [div_le_one (by linarith)]; linarith
        have hit : dot ((1 - u) • x + u • y) (gridVec j) + γ j = (m : ℝ) := by
          rw [affine_comb_dot]
          exact interp_hit (a := fx) (b := fy) (c := (m : ℝ)) hne
        exact hseg u hu0 hu1 j hja m hit

private lemma stepAcross_shares_edge (γ : Fin 5 → ℝ) (hγ : IsRegularPentagrid γ)
    (T : GridTile) (alongS side : Bool) :
    ∃ alongS₂ side₂ : Bool,
      edgeLine (stepAcross γ T alongS side) alongS₂ = edgeLine T alongS ∧
      edgeBaseLabel γ (stepAcross γ T alongS side) alongS₂ side₂ =
        edgeBaseLabel γ T alongS side ∧
      edgeEndpoints γ (stepAcross γ T alongS side) alongS₂ side₂ =
        edgeEndpoints γ T alongS side := by
  have hN := stepAcross_isNeighborAcross γ T alongS side
  unfold IsNeighborAcross at hN
  dsimp only at hN
  obtain ⟨hmem₂, hside₂, hopen⟩ := hN
  set T₂ := stepAcross γ T alongS side
  set a := edgeLine T alongS
  set b := otherLine T alongS
  set ka := edgeLineIndex T alongS
  set kb := otherLineIndex T alongS
  set x₁ := tilePoint γ T
  set x₂ := tilePoint γ T₂
  set alongS₂ : Bool := decide (T₂.s = a)
  have hedgeLine₂ : edgeLine T₂ alongS₂ = a := by
    unfold edgeLine
    rcases hmem₂ with ⟨hr, _⟩ | ⟨hs, _⟩
    · have hne : T₂.s ≠ a := by rw [← hr]; exact ne_of_gt T₂.lt
      simp [alongS₂, hne, hr]
    · simp [alongS₂, hs]
  have hedgeIdx₂ : edgeLineIndex T₂ alongS₂ = ka := by
    unfold edgeLineIndex
    rcases hmem₂ with ⟨hr, hkr⟩ | ⟨hs, hks⟩
    · have hne : T₂.s ≠ a := by rw [← hr]; exact ne_of_gt T₂.lt
      simp [alongS₂, hne, hkr]
    · simp [alongS₂, hs, hks]
  set t := otherLine T₂ alongS₂
  set kt := otherLineIndex T₂ alongS₂
  have hta : t ≠ a := by
    rw [← hedgeLine₂]; exact (edgeLine_ne_otherLine T₂ alongS₂).symm
  have hx₁_a : dot x₁ (gridVec a) + γ a = (ka : ℝ) := tilePoint_edgeLine γ T alongS
  have hx₁_b : dot x₁ (gridVec b) + γ b = (kb : ℝ) := tilePoint_otherLine γ T alongS
  have hx₂_a : dot x₂ (gridVec a) + γ a = (ka : ℝ) := by
    simpa [hedgeLine₂, hedgeIdx₂] using tilePoint_edgeLine γ T₂ alongS₂
  have hx₂_t : dot x₂ (gridVec t) + γ t = (kt : ℝ) := tilePoint_otherLine γ T₂ alongS₂
  have hft_ne : dot x₁ (gridVec t) + γ t ≠ (kt : ℝ) := by
    intro heq
    have hrel := line_affine_rel γ T alongS x₂ hx₂_a t
    have hα : stepSlope T alongS t ≠ 0 := stepSlope_ne_zero T alongS hta
    change (dot x₂ (gridVec t) + γ t) - (dot x₁ (gridVec t) + γ t) =
      stepSlope T alongS t * ((dot x₂ (gridVec b) + γ b) - (kb : ℝ)) at hrel
    rw [hx₂_t, heq, sub_self] at hrel
    have hfb : dot x₂ (gridVec b) + γ b = (kb : ℝ) := by
      rcases mul_eq_zero.mp hrel.symm with h | h
      · exact absurd h hα
      · linarith
    cases side <;> simp at hside₂ <;> linarith
  set side₂ : Bool := decide ((kt : ℝ) < dot x₁ (gridVec t) + γ t)
  set y : ℝ × ℝ := ((1 : ℝ) / 2) • x₁ + ((1 : ℝ) / 2) • x₂
  have hy_a : dot y (gridVec a) + γ a = (ka : ℝ) := by
    dsimp only [y]; rw [dot_add_left, dot_smul_left, dot_smul_left]; linarith
  have hy_side1 : if side then (kb : ℝ) < dot y (gridVec b) + γ b
      else dot y (gridVec b) + γ b < (kb : ℝ) := by
    dsimp only [y]
    cases side <;> simp at hside₂ ⊢ <;> rw [dot_add_left, dot_smul_left, dot_smul_left] <;> linarith
  have hy_side2 : if side₂ then (kt : ℝ) < dot y (gridVec t) + γ t
      else dot y (gridVec t) + γ t < (kt : ℝ) := by
    dsimp only [y, side₂]
    by_cases hlt : (kt : ℝ) < dot x₁ (gridVec t) + γ t
    · simp only [hlt, decide_true, ↓reduceIte]
      rw [dot_add_left, dot_smul_left, dot_smul_left]; linarith
    · have hgt : dot x₁ (gridVec t) + γ t < (kt : ℝ) := lt_of_le_of_ne (not_lt.mp hlt) hft_ne
      simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [dot_add_left, dot_smul_left, dot_smul_left]; linarith
  have hseg1 : ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ j : Fin 5, j ≠ a → ∀ k : ℤ,
      dot ((1 - u) • x₁ + u • y) (gridVec j) + γ j ≠ (k : ℝ) := by
    intro u hu0 hu1 j hj k
    have hpt : (1 - u) • x₁ + u • y = (1 - u / 2) • x₁ + (u / 2) • x₂ := by
      dsimp only [y]; ext <;> simp <;> ring
    rw [hpt]
    exact hopen (u / 2) (by linarith) (by linarith) j hj k
  have hseg2 : ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ j : Fin 5, j ≠ a → ∀ k : ℤ,
      dot ((1 - u) • x₂ + u • y) (gridVec j) + γ j ≠ (k : ℝ) := by
    intro u hu0 hu1 j hj k
    have hpt : (1 - u) • x₂ + u • y = (1 - (1 - u / 2)) • x₁ + (1 - u / 2) • x₂ := by
      dsimp only [y]; ext <;> simp <;> ring
    rw [hpt]
    exact hopen (1 - u / 2) (by linarith) (by linarith) j hj k
  have hlab1 := midpoint_dualLabel_eq γ hγ T alongS side y hy_a hy_side1 hseg1
  have hlab2 : ∀ j : Fin 5, edgeBaseLabel γ T₂ alongS₂ side₂ j = dualLabel γ y j := by
    apply midpoint_dualLabel_eq γ hγ T₂ alongS₂ side₂ y
    · simpa [hedgeLine₂, hedgeIdx₂] using hy_a
    · simpa using hy_side2
    · simpa [hedgeLine₂] using hseg2
  have hbase : edgeBaseLabel γ T₂ alongS₂ side₂ = edgeBaseLabel γ T alongS side := by
    funext j; rw [hlab2 j, hlab1 j]
  refine ⟨alongS₂, side₂, hedgeLine₂, hbase, ?_⟩
  unfold edgeEndpoints
  rw [hbase, hedgeLine₂]

/-! ### Section 4: Part 3 (Regularity of rational non-integer pentagrids and explicit counterexample) -/

private lemma irrational_phi : Irrational phi := by
  have hns : ¬ IsSquare (5 : ℕ) := by
    rintro ⟨k, hk⟩
    have hk3 : k < 3 := by nlinarith
    interval_cases k <;> omega
  have hirr5 : Irrational (Real.sqrt 5) :=
    irrational_sqrt_natCast_iff.mpr hns
  intro ⟨q, hq⟩
  apply hirr5
  refine ⟨2 * q - 1, ?_⟩
  have hq' : (q : ℝ) = (1 + Real.sqrt 5) / 2 := hq
  push_cast
  linarith

private lemma triple_classify (i j l : Fin 5) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    ∃ m : Fin 5,
      ((m = i ∨ m = j ∨ m = l) ∧
       (m + 1 = i ∨ m + 1 = j ∨ m + 1 = l) ∧
       (m + 2 = i ∨ m + 2 = j ∨ m + 2 = l)) ∨
      ((m = i ∨ m = j ∨ m = l) ∧
       (m + 1 = i ∨ m + 1 = j ∨ m + 1 = l) ∧
       (m + 3 = i ∨ m + 3 = j ∨ m + 3 = l)) := by
  have h : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c →
      ∃ m ∈ (Finset.univ : Finset (Fin 5)),
        ((m = a ∨ m = b ∨ m = c) ∧
         (m + 1 = a ∨ m + 1 = b ∨ m + 1 = c) ∧
         (m + 2 = a ∨ m + 2 = b ∨ m + 2 = c)) ∨
        ((m = a ∨ m = b ∨ m = c) ∧
         (m + 1 = a ∨ m + 1 = b ∨ m + 1 = c) ∧
         (m + 3 = a ∨ m + 3 = b ∨ m + 3 = c)) := by decide
  obtain ⟨m, _, hm⟩ := h i j l hij hjl hil
  exact ⟨m, hm⟩

private lemma isRegularPentagrid_of_rat_not_int (γ : Fin 5 → ℝ)
    (hsum : ∑ j : Fin 5, γ j = 0)
    (hrat : ∀ j : Fin 5, ∃ q : ℚ, γ j = (q : ℝ))
    (hnotint : ∀ (j : Fin 5) (k : ℤ), γ j ≠ (k : ℝ)) :
    IsRegularPentagrid γ := by
  refine ⟨hsum, ?_⟩
  intro x i j l hij hjl hil ki kj kl ⟨hi, hj, hl⟩
  have hrat_nz : ∀ r : Fin 5, (r = i ∨ r = j ∨ r = l) →
      ∃ q : ℚ, dot x (gridVec r) = (q : ℝ) ∧ q ≠ 0 := by
    intro r hr
    obtain ⟨qγ, hqγ⟩ := hrat r
    have hval : ∃ k : ℤ, dot x (gridVec r) + γ r = (k : ℝ) := by
      rcases hr with rfl | rfl | rfl
      · exact ⟨ki, hi⟩
      · exact ⟨kj, hj⟩
      · exact ⟨kl, hl⟩
    obtain ⟨k, hk⟩ := hval
    refine ⟨(k : ℚ) - qγ, ?_, ?_⟩
    · push_cast; linarith
    · intro h0
      have hqk : qγ = (k : ℚ) := by linarith
      apply hnotint r k
      rw [hqγ, hqk]
      norm_cast
  obtain ⟨m, hm⟩ := triple_classify i j l hij hjl hil
  rcases hm with ⟨h0, h1, h2⟩ | ⟨h0, h1, h3⟩
  · obtain ⟨q0, hq0, _⟩ := hrat_nz m h0
    obtain ⟨q1, hq1, hq1_ne⟩ := hrat_nz (m + 1) h1
    obtain ⟨q2, hq2, _⟩ := hrat_nz (m + 2) h2
    have hrel := congrArg (dot x) (vec_rel_consec m)
    rw [dot_add_right, dot_sub_right, dot_smul_right, dot_smul_right, dot_zero_right,
      hq0, hq1, hq2] at hrel
    have hsum_ne : q0 + q2 ≠ 0 := by
      intro hz
      have h0' : (q0 : ℝ) + (q2 : ℝ) = 0 := by exact_mod_cast hz
      have : (q1 : ℝ) = 0 := by linear_combination -hrel + phi * h0'
      exact hq1_ne (by exact_mod_cast this)
    apply irrational_phi
    refine ⟨q1 / (q0 + q2), ?_⟩
    have hden : (q0 : ℝ) + (q2 : ℝ) ≠ 0 := by exact_mod_cast hsum_ne
    push_cast
    field_simp [hden]
    linarith
  · obtain ⟨q0, hq0, _⟩ := hrat_nz m h0
    obtain ⟨q1, hq1, _⟩ := hrat_nz (m + 1) h1
    obtain ⟨q3, hq3, hq3_ne⟩ := hrat_nz (m + 3) h3
    have hrel := congrArg (dot x) (vec_rel_nonconsec m)
    rw [dot_add_right, dot_add_right, dot_smul_right, dot_zero_right, hq0, hq1, hq3] at hrel
    apply irrational_phi
    refine ⟨-(q0 + q1) / q3, ?_⟩
    have hden : (q3 : ℝ) ≠ 0 := by exact_mod_cast hq3_ne
    push_cast
    field_simp [hden]
    linarith

private noncomputable def gamma1 : Fin 5 → ℝ
  | 0 => 1 / 5
  | 1 => -2 / 5
  | 2 => -1 / 5
  | 3 => 3 / 5
  | 4 => -1 / 5

private noncomputable def gamma2 : Fin 5 → ℝ
  | 0 => 1 / 5
  | 1 => -1 / 5
  | 2 => -1 / 5
  | 3 => 3 / 5
  | 4 => -2 / 5

private def T0 : GridTile := ⟨0, 2, by decide, 0, 0⟩

private lemma not_int_fifth {m : ℤ} (hm : ¬ (5 ∣ m)) (k : ℤ) : ((m : ℝ) / 5) ≠ (k : ℝ) := by
  intro hk
  have h1 : (m : ℝ) = (5 * k : ℤ) := by push_cast; linarith
  have h2 : m = 5 * k := by exact_mod_cast h1
  exact hm ⟨k, h2⟩

private lemma isRegularPentagrid_gamma1 : IsRegularPentagrid gamma1 := by
  apply isRegularPentagrid_of_rat_not_int
  · rw [Fin.sum_univ_five]; unfold gamma1; norm_num
  · intro j; rcases fin5_exhaust j with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1 / 5, by unfold gamma1; norm_num⟩
    · exact ⟨-2 / 5, by unfold gamma1; norm_num⟩
    · exact ⟨-1 / 5, by unfold gamma1; norm_num⟩
    · exact ⟨3 / 5, by unfold gamma1; norm_num⟩
    · exact ⟨-1 / 5, by unfold gamma1; norm_num⟩
  · intro j k; rcases fin5_exhaust j with rfl | rfl | rfl | rfl | rfl
    · simpa [gamma1] using not_int_fifth (m := 1) (by decide) k
    · simpa [gamma1] using not_int_fifth (m := -2) (by decide) k
    · simpa [gamma1] using not_int_fifth (m := -1) (by decide) k
    · simpa [gamma1] using not_int_fifth (m := 3) (by decide) k
    · simpa [gamma1] using not_int_fifth (m := -1) (by decide) k

private lemma isRegularPentagrid_gamma2 : IsRegularPentagrid gamma2 := by
  apply isRegularPentagrid_of_rat_not_int
  · rw [Fin.sum_univ_five]; unfold gamma2; norm_num
  · intro j; rcases fin5_exhaust j with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1 / 5, by unfold gamma2; norm_num⟩
    · exact ⟨-1 / 5, by unfold gamma2; norm_num⟩
    · exact ⟨-1 / 5, by unfold gamma2; norm_num⟩
    · exact ⟨3 / 5, by unfold gamma2; norm_num⟩
    · exact ⟨-2 / 5, by unfold gamma2; norm_num⟩
  · intro j k; rcases fin5_exhaust j with rfl | rfl | rfl | rfl | rfl
    · simpa [gamma2] using not_int_fifth (m := 1) (by decide) k
    · simpa [gamma2] using not_int_fifth (m := -1) (by decide) k
    · simpa [gamma2] using not_int_fifth (m := -1) (by decide) k
    · simpa [gamma2] using not_int_fifth (m := 3) (by decide) k
    · simpa [gamma2] using not_int_fifth (m := -2) (by decide) k

private lemma tilePoint_T0_dots (γ : Fin 5 → ℝ) (h0 : γ 0 = 1 / 5) (h2 : γ 2 = -1 / 5) :
    dot (tilePoint γ T0) (gridVec 0) = -1 / 5 ∧
    dot (tilePoint γ T0) (gridVec 1) = 0 ∧
    dot (tilePoint γ T0) (gridVec 2) = 1 / 5 ∧
    dot (tilePoint γ T0) (gridVec 3) = (Real.sqrt 5 - 1) / 10 ∧
    dot (tilePoint γ T0) (gridVec 4) = (1 - Real.sqrt 5) / 10 := by
  set x := tilePoint γ T0
  have hd0 : dot x (gridVec 0) = -1 / 5 := by
    have h := gridIntersect_fst_eq γ (by decide : (0 : Fin 5) ≠ 2) 0 0
    change dot x (gridVec 0) + γ 0 = (0 : ℤ) at h
    rw [h0] at h; push_cast at h; linarith
  have hd2 : dot x (gridVec 2) = 1 / 5 := by
    have h := gridIntersect_snd_eq γ (by decide : (0 : Fin 5) ≠ 2) 0 0
    change dot x (gridVec 2) + γ 2 = (0 : ℤ) at h
    rw [h2] at h; push_cast at h; linarith
  have hd1 : dot x (gridVec 1) = 0 := by
    have hrel := congrArg (dot x) (vec_rel_consec 0)
    change dot x (phi • gridVec 0 - gridVec 1 + phi • gridVec 2) = dot x (0, 0) at hrel
    rw [dot_add_right, dot_sub_right, dot_smul_right, dot_smul_right, dot_zero_right,
      hd0, hd2] at hrel
    linarith
  have hd3 : dot x (gridVec 3) = (Real.sqrt 5 - 1) / 10 := by
    have hrel := congrArg (dot x) (vec_rel_nonconsec 2)
    change dot x (gridVec 2 + gridVec 3 + phi • gridVec 0) = dot x (0, 0) at hrel
    rw [dot_add_right, dot_add_right, dot_smul_right, dot_zero_right, hd0, hd2] at hrel
    unfold phi at hrel; linarith
  have hd4 : dot x (gridVec 4) = (1 - Real.sqrt 5) / 10 := by
    have hrel := congrArg (dot x) (vec_rel_nonconsec 4)
    change dot x (gridVec 4 + gridVec 0 + phi • gridVec 2) = dot x (0, 0) at hrel
    rw [dot_add_right, dot_add_right, dot_smul_right, dot_zero_right, hd0, hd2] at hrel
    unfold phi at hrel; linarith
  exact ⟨hd0, hd1, hd2, hd3, hd4⟩

private lemma dualLabel_T0_gamma1 :
    dualLabel gamma1 (tilePoint gamma1 T0) = fun j : Fin 5 => if j = 3 then 1 else 0 := by
  have hd := tilePoint_T0_dots gamma1 rfl rfl
  funext j
  rcases fin5_exhaust j with rfl | rfl | rfl | rfl | rfl <;> unfold dualLabel
  · simp [hd.1, gamma1]; norm_num
  · change ⌈dot (tilePoint gamma1 T0) (gridVec 1) + gamma1 1⌉ = 0
    rw [hd.2.1]; unfold gamma1; rw [Int.ceil_eq_iff]; norm_num
  · simp [hd.2.2.1, gamma1]; norm_num
  · change ⌈dot (tilePoint gamma1 T0) (gridVec 3) + gamma1 3⌉ = 1
    rw [hd.2.2.2.1]; unfold gamma1; rw [Int.ceil_eq_iff]; norm_num
    constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three]
  · change ⌈dot (tilePoint gamma1 T0) (gridVec 4) + gamma1 4⌉ = 0
    rw [hd.2.2.2.2]; unfold gamma1; rw [Int.ceil_eq_iff]; norm_num
    constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three]

private lemma dualLabel_T0_gamma2 :
    dualLabel gamma2 (tilePoint gamma2 T0) = fun j : Fin 5 => if j = 3 then 1 else 0 := by
  have hd := tilePoint_T0_dots gamma2 rfl rfl
  funext j
  rcases fin5_exhaust j with rfl | rfl | rfl | rfl | rfl <;> unfold dualLabel
  · simp [hd.1, gamma2]; norm_num
  · change ⌈dot (tilePoint gamma2 T0) (gridVec 1) + gamma2 1⌉ = 0
    rw [hd.2.1]; unfold gamma2; rw [Int.ceil_eq_iff]; norm_num
  · simp [hd.2.2.1, gamma2]; norm_num
  · change ⌈dot (tilePoint gamma2 T0) (gridVec 3) + gamma2 3⌉ = 1
    rw [hd.2.2.2.1]; unfold gamma2; rw [Int.ceil_eq_iff]; norm_num
    constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three]
  · change ⌈dot (tilePoint gamma2 T0) (gridVec 4) + gamma2 4⌉ = 0
    rw [hd.2.2.2.2]; unfold gamma2; rw [Int.ceil_eq_iff]; norm_num
    constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three]

private lemma stepSlope_T0_false :
    stepSlope T0 false 1 = phi ∧
    stepSlope T0 false 2 = 1 ∧
    stepSlope T0 false 3 = -1 ∧
    stepSlope T0 false 4 = -phi := by
  have h01 := (cross_gridVec_lt_val (by decide : (0 : Fin 5) < 1)).1 rfl
  have h02 := (cross_gridVec_lt_val (by decide : (0 : Fin 5) < 2)).2.1 rfl
  have h03 := (cross_gridVec_lt_val (by decide : (0 : Fin 5) < 3)).2.2.1 rfl
  have h04 := (cross_gridVec_lt_val (by decide : (0 : Fin 5) < 4)).2.2.2 rfl
  unfold stepSlope edgeLine otherLine T0
  simp only [Bool.false_eq_true, ↓reduceIte, h01, h02, h03, h04]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [s1_ne_zero]

private lemma stepSlope_T0_true :
    stepSlope T0 true 0 = 1 ∧
    stepSlope T0 true 1 = phi ∧
    stepSlope T0 true 3 = -phi ∧
    stepSlope T0 true 4 = -1 := by
  have h02 := (cross_gridVec_lt_val (by decide : (0 : Fin 5) < 2)).2.1 rfl
  have h12 := (cross_gridVec_lt_val (by decide : (1 : Fin 5) < 2)).1 rfl
  have h23 := (cross_gridVec_lt_val (by decide : (2 : Fin 5) < 3)).1 rfl
  have h24 := (cross_gridVec_lt_val (by decide : (2 : Fin 5) < 4)).2.1 rfl
  have h20 : cross (gridVec 2) (gridVec 0) = -s1 := by rw [cross_antisymm, h02]
  have h21 : cross (gridVec 2) (gridVec 1) = -(phi * s1) := by rw [cross_antisymm, h12]
  unfold stepSlope edgeLine otherLine T0
  simp only [↓reduceIte, h20, h21, h23, h24]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [s1_ne_zero]

private lemma candDist_of_pos (γ : Fin 5 → ℝ) (T : GridTile) (alongS side : Bool) (j : Fin 5)
    {α c : ℝ} {k : ℤ}
    (hα : stepSlope T alongS j = α)
    (hc : dot (tilePoint γ T) (gridVec j) + γ j = c)
    (hpos : 0 < (if side then (1 : ℝ) else -1) * α)
    (hfl : ⌊c⌋ = k) :
    candDist γ T alongS side j =
      (if side then (1 : ℝ) else -1) * (((k + 1 : ℤ) : ℝ) - c) / α := by
  unfold candDist candLineIdx
  dsimp only
  rw [hα, hc, if_pos hpos, hfl]

private lemma candDist_of_neg (γ : Fin 5 → ℝ) (T : GridTile) (alongS side : Bool) (j : Fin 5)
    {α c : ℝ} {k : ℤ}
    (hα : stepSlope T alongS j = α)
    (hc : dot (tilePoint γ T) (gridVec j) + γ j = c)
    (hneg : ¬ (0 < (if side then (1 : ℝ) else -1) * α))
    (hceil : ⌈c⌉ = k) :
    candDist γ T alongS side j =
      (if side then (1 : ℝ) else -1) * (((k - 1 : ℤ) : ℝ) - c) / α := by
  unfold candDist candLineIdx
  dsimp only
  rw [hα, hc, if_neg hneg, hceil]

private lemma nextGridFamily_eq_of_lt (γ : Fin 5 → ℝ) (T : GridTile) (alongS side : Bool)
    (t : Fin 5) (ht : t ≠ edgeLine T alongS)
    (hmin : ∀ j : Fin 5, j ≠ edgeLine T alongS → j ≠ t →
      candDist γ T alongS side t < candDist γ T alongS side j) :
    nextGridFamily γ T alongS side = t := by
  by_contra hne
  have hle := nextGridFamily_le γ T alongS side ht
  have hlt := hmin (nextGridFamily γ T alongS side) (nextGridFamily_ne γ T alongS side) hne
  linarith

private lemma isFat_stepAcross_eq (γ : Fin 5 → ℝ) (T : GridTile) (alongS side : Bool)
    (t : Fin 5) (ht : nextGridFamily γ T alongS side = t) :
    let a := edgeLine T alongS
    isFat (stepAcross γ T alongS side) =
      if a < t then decide (t.val - a.val = 1 ∨ t.val - a.val = 4)
      else decide (a.val - t.val = 1 ∨ a.val - t.val = 4) := by
  unfold stepAcross mkGridTile isFat
  simp only [ht]
  split_ifs <;> rfl

private lemma next_gamma1_ff : nextGridFamily gamma1 T0 false false = 4 := by
  have hd := tilePoint_T0_dots gamma1 rfl rfl
  have hsl := stepSlope_T0_false
  have hc1 : candDist gamma1 T0 false false 1 = (3 / 5) / phi := by
    rw [candDist_of_neg gamma1 T0 false false 1 hsl.1
      (by rw [hd.2.1]; unfold gamma1; norm_num : _ = (-2 / 5 : ℝ))
      (by simp; linarith [phi_pos])
      (by rw [Int.ceil_eq_iff]; norm_num : ⌈(-2 / 5 : ℝ)⌉ = 0)]
    simp; ring
  have hc2 : candDist gamma1 T0 false false 2 = 1 := by
    rw [candDist_of_neg gamma1 T0 false false 2 hsl.2.1
      (by rw [hd.2.2.1]; unfold gamma1; norm_num : _ = (0 : ℝ))
      (by norm_num)
      (by norm_num : ⌈(0 : ℝ)⌉ = 0)]
    norm_num
  have hc3 : candDist gamma1 T0 false false 3 = (5 - Real.sqrt 5) / 10 := by
    rw [candDist_of_pos gamma1 T0 false false 3 hsl.2.2.1
      (by rw [hd.2.2.2.1]; unfold gamma1; ring : _ = (5 + Real.sqrt 5) / 10)
      (by norm_num)
      (by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three] :
        ⌊(5 + Real.sqrt 5) / 10⌋ = 0)]
    simp; ring
  have hc4 : candDist gamma1 T0 false false 4 = 1 / 5 := by
    rw [candDist_of_pos gamma1 T0 false false 4 hsl.2.2.2
      (by rw [hd.2.2.2.2]; unfold gamma1; ring : _ = (-1 - Real.sqrt 5) / 10)
      (by simp; linarith [phi_pos])
      (by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three] :
        ⌊(-1 - Real.sqrt 5) / 10⌋ = -1)]
    simp only [Bool.false_eq_true, ↓reduceIte, neg_add_cancel, Int.cast_zero, zero_sub]
    unfold phi
    have hne : (1 + Real.sqrt 5) / 2 ≠ 0 := by linarith [sqrt5_gt_two]
    field_simp [hne]
    ring
  apply nextGridFamily_eq_of_lt gamma1 T0 false false 4 (by decide)
  intro j
  rcases fin5_exhaust j with rfl | rfl | rfl | rfl | rfl <;> intro hja hjt
  · exact absurd rfl hja
  · rw [hc4, hc1, lt_div_iff₀ phi_pos]; unfold phi; linarith [sqrt5_lt_three]
  · rw [hc4, hc2]; norm_num
  · rw [hc4, hc3]; linarith [sqrt5_lt_three]
  · exact absurd rfl hjt

private lemma next_gamma1_ft : nextGridFamily gamma1 T0 false true = 1 := by
  have hd := tilePoint_T0_dots gamma1 rfl rfl
  have hsl := stepSlope_T0_false
  have hc1 : candDist gamma1 T0 false true 1 = (2 / 5) / phi := by
    rw [candDist_of_pos gamma1 T0 false true 1 hsl.1
      (by rw [hd.2.1]; unfold gamma1; norm_num : _ = (-2 / 5 : ℝ))
      (by simp; linarith [phi_pos])
      (by rw [Int.floor_eq_iff]; norm_num : ⌊(-2 / 5 : ℝ)⌋ = -1)]
    simp; ring
  have hc2 : candDist gamma1 T0 false true 2 = 1 := by
    rw [candDist_of_pos gamma1 T0 false true 2 hsl.2.1
      (by rw [hd.2.2.1]; unfold gamma1; norm_num : _ = (0 : ℝ))
      (by norm_num)
      (by norm_num : ⌊(0 : ℝ)⌋ = 0)]
    norm_num
  have hc3 : candDist gamma1 T0 false true 3 = (5 + Real.sqrt 5) / 10 := by
    rw [candDist_of_neg gamma1 T0 false true 3 hsl.2.2.1
      (by rw [hd.2.2.2.1]; unfold gamma1; ring : _ = (5 + Real.sqrt 5) / 10)
      (by norm_num)
      (by rw [Int.ceil_eq_iff]; norm_num; constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three] :
        ⌈(5 + Real.sqrt 5) / 10⌉ = 1)]
    simp
  have hc4 : candDist gamma1 T0 false true 4 = (9 - Real.sqrt 5) / (10 * phi) := by
    rw [candDist_of_neg gamma1 T0 false true 4 hsl.2.2.2
      (by rw [hd.2.2.2.2]; unfold gamma1; ring : _ = (-1 - Real.sqrt 5) / 10)
      (by simp; linarith [phi_pos])
      (by rw [Int.ceil_eq_iff]; norm_num; constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three] :
        ⌈(-1 - Real.sqrt 5) / 10⌉ = 0)]
    simp; ring
  apply nextGridFamily_eq_of_lt gamma1 T0 false true 1 (by decide)
  intro j
  rcases fin5_exhaust j with rfl | rfl | rfl | rfl | rfl <;> intro hja hjt
  · exact absurd rfl hja
  · exact absurd rfl hjt
  · rw [hc1, hc2, div_lt_iff₀ phi_pos]; unfold phi; linarith [sqrt5_gt_two]
  · rw [hc1, hc3, div_lt_iff₀ phi_pos]; unfold phi; nlinarith [sqrt5_sq, sqrt5_gt_two]
  · rw [hc1, hc4, div_lt_div_iff₀ phi_pos (by linarith [phi_pos])]
    nlinarith [phi_pos, sqrt5_lt_three]

private lemma next_gamma1_tf : nextGridFamily gamma1 T0 true false = 3 := by
  have hd := tilePoint_T0_dots gamma1 rfl rfl
  have hsl := stepSlope_T0_true
  have hc0 : candDist gamma1 T0 true false 0 = 1 := by
    rw [candDist_of_neg gamma1 T0 true false 0 hsl.1
      (by rw [hd.1]; unfold gamma1; norm_num : _ = (0 : ℝ))
      (by norm_num)
      (by norm_num : ⌈(0 : ℝ)⌉ = 0)]
    norm_num
  have hc1 : candDist gamma1 T0 true false 1 = (3 / 5) / phi := by
    rw [candDist_of_neg gamma1 T0 true false 1 hsl.2.1
      (by rw [hd.2.1]; unfold gamma1; norm_num : _ = (-2 / 5 : ℝ))
      (by simp; linarith [phi_pos])
      (by rw [Int.ceil_eq_iff]; norm_num : ⌈(-2 / 5 : ℝ)⌉ = 0)]
    simp; ring
  have hc3 : candDist gamma1 T0 true false 3 = (5 - Real.sqrt 5) / (10 * phi) := by
    rw [candDist_of_pos gamma1 T0 true false 3 hsl.2.2.1
      (by rw [hd.2.2.2.1]; unfold gamma1; ring : _ = (5 + Real.sqrt 5) / 10)
      (by simp; linarith [phi_pos])
      (by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three] :
        ⌊(5 + Real.sqrt 5) / 10⌋ = 0)]
    simp; ring
  have hc4 : candDist gamma1 T0 true false 4 = (1 + Real.sqrt 5) / 10 := by
    rw [candDist_of_pos gamma1 T0 true false 4 hsl.2.2.2
      (by rw [hd.2.2.2.2]; unfold gamma1; ring : _ = (-1 - Real.sqrt 5) / 10)
      (by norm_num)
      (by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three] :
        ⌊(-1 - Real.sqrt 5) / 10⌋ = -1)]
    simp; ring
  apply nextGridFamily_eq_of_lt gamma1 T0 true false 3 (by decide)
  intro j
  rcases fin5_exhaust j with rfl | rfl | rfl | rfl | rfl <;> intro hja hjt
  · rw [hc3, hc0, div_lt_iff₀ (by linarith [phi_pos])]; unfold phi; linarith [sqrt5_gt_two]
  · rw [hc3, hc1, div_lt_div_iff₀ (by linarith [phi_pos]) phi_pos]
    nlinarith [phi_pos, sqrt5_gt_two]
  · exact absurd rfl hja
  · exact absurd rfl hjt
  · rw [hc3, hc4, div_lt_iff₀ (by linarith [phi_pos])]; unfold phi
    nlinarith [sqrt5_sq, sqrt5_gt_two]

private lemma next_gamma1_tt : nextGridFamily gamma1 T0 true true = 1 := by
  have hd := tilePoint_T0_dots gamma1 rfl rfl
  have hsl := stepSlope_T0_true
  have hc0 : candDist gamma1 T0 true true 0 = 1 := by
    rw [candDist_of_pos gamma1 T0 true true 0 hsl.1
      (by rw [hd.1]; unfold gamma1; norm_num : _ = (0 : ℝ))
      (by norm_num)
      (by norm_num : ⌊(0 : ℝ)⌋ = 0)]
    norm_num
  have hc1 : candDist gamma1 T0 true true 1 = (2 / 5) / phi := by
    rw [candDist_of_pos gamma1 T0 true true 1 hsl.2.1
      (by rw [hd.2.1]; unfold gamma1; norm_num : _ = (-2 / 5 : ℝ))
      (by simp; linarith [phi_pos])
      (by rw [Int.floor_eq_iff]; norm_num : ⌊(-2 / 5 : ℝ)⌋ = -1)]
    simp; ring
  have hc3 : candDist gamma1 T0 true true 3 = (5 + Real.sqrt 5) / (10 * phi) := by
    rw [candDist_of_neg gamma1 T0 true true 3 hsl.2.2.1
      (by rw [hd.2.2.2.1]; unfold gamma1; ring : _ = (5 + Real.sqrt 5) / 10)
      (by simp; linarith [phi_pos])
      (by rw [Int.ceil_eq_iff]; norm_num; constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three] :
        ⌈(5 + Real.sqrt 5) / 10⌉ = 1)]
    simp; ring
  have hc4 : candDist gamma1 T0 true true 4 = (9 - Real.sqrt 5) / 10 := by
    rw [candDist_of_neg gamma1 T0 true true 4 hsl.2.2.2
      (by rw [hd.2.2.2.2]; unfold gamma1; ring : _ = (-1 - Real.sqrt 5) / 10)
      (by norm_num)
      (by rw [Int.ceil_eq_iff]; norm_num; constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three] :
        ⌈(-1 - Real.sqrt 5) / 10⌉ = 0)]
    simp; ring
  apply nextGridFamily_eq_of_lt gamma1 T0 true true 1 (by decide)
  intro j
  rcases fin5_exhaust j with rfl | rfl | rfl | rfl | rfl <;> intro hja hjt
  · rw [hc1, hc0, div_lt_iff₀ phi_pos]; unfold phi; linarith [sqrt5_gt_two]
  · exact absurd rfl hjt
  · exact absurd rfl hja
  · rw [hc1, hc3, div_lt_div_iff₀ phi_pos (by linarith [phi_pos])]
    nlinarith [phi_pos, sqrt5_gt_two]
  · rw [hc1, hc4, div_lt_iff₀ phi_pos]; unfold phi; nlinarith [sqrt5_sq, sqrt5_gt_two, sqrt5_lt_three]

private lemma next_gamma2_ff : nextGridFamily gamma2 T0 false false = 3 := by
  have hd := tilePoint_T0_dots gamma2 rfl rfl
  have hsl := stepSlope_T0_false
  have hc1 : candDist gamma2 T0 false false 1 = (4 / 5) / phi := by
    rw [candDist_of_neg gamma2 T0 false false 1 hsl.1
      (by rw [hd.2.1]; unfold gamma2; norm_num : _ = (-1 / 5 : ℝ))
      (by simp; linarith [phi_pos])
      (by rw [Int.ceil_eq_iff]; norm_num : ⌈(-1 / 5 : ℝ)⌉ = 0)]
    simp; ring
  have hc2 : candDist gamma2 T0 false false 2 = 1 := by
    rw [candDist_of_neg gamma2 T0 false false 2 hsl.2.1
      (by rw [hd.2.2.1]; unfold gamma2; norm_num : _ = (0 : ℝ))
      (by norm_num)
      (by norm_num : ⌈(0 : ℝ)⌉ = 0)]
    norm_num
  have hc3 : candDist gamma2 T0 false false 3 = (5 - Real.sqrt 5) / 10 := by
    rw [candDist_of_pos gamma2 T0 false false 3 hsl.2.2.1
      (by rw [hd.2.2.2.1]; unfold gamma2; ring : _ = (5 + Real.sqrt 5) / 10)
      (by norm_num)
      (by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three] :
        ⌊(5 + Real.sqrt 5) / 10⌋ = 0)]
    simp; ring
  have hc4 : candDist gamma2 T0 false false 4 = (3 + Real.sqrt 5) / (10 * phi) := by
    rw [candDist_of_pos gamma2 T0 false false 4 hsl.2.2.2
      (by rw [hd.2.2.2.2]; unfold gamma2; ring : _ = (-3 - Real.sqrt 5) / 10)
      (by simp; linarith [phi_pos])
      (by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three] :
        ⌊(-3 - Real.sqrt 5) / 10⌋ = -1)]
    simp; ring
  apply nextGridFamily_eq_of_lt gamma2 T0 false false 3 (by decide)
  intro j
  rcases fin5_exhaust j with rfl | rfl | rfl | rfl | rfl <;> intro hja hjt
  · exact absurd rfl hja
  · rw [hc3, hc1, lt_div_iff₀ phi_pos]; unfold phi; nlinarith [sqrt5_sq, sqrt5_gt_two]
  · rw [hc3, hc2]; linarith [sqrt5_gt_two]
  · exact absurd rfl hjt
  · rw [hc3, hc4, lt_div_iff₀ (by linarith [phi_pos])]; unfold phi
    nlinarith [sqrt5_sq, sqrt5_gt_two]

end OMA.Mo310460Proof

theorem OMA.solution : type_of% @OMA.S_mo_310460.main := by
  constructor
  · intro γ hγ T
    refine ⟨?_, OMA.Mo310460Proof.part1_geometry γ T, OMA.Mo310460Proof.part1_angles T,
      OMA.Mo310460Proof.part1_vertex_index γ hγ T, ?_⟩
    · exact ⟨OMA.Mo310460Proof.gridIntersect_fst_eq γ (ne_of_lt T.lt) T.kr T.ks,
        OMA.Mo310460Proof.gridIntersect_snd_eq γ (ne_of_lt T.lt) T.kr T.ks,
        fun x hr hs => OMA.Mo310460Proof.gridIntersect_unique γ (ne_of_lt T.lt) T.kr T.ks x hr hs⟩
    · intro alongS side
      exact ⟨OMA.Mo310460Proof.stepAcross_isNeighborAcross γ T alongS side,
        fun T₂ hN => OMA.Mo310460Proof.isNeighborAcross_unique γ hγ T alongS side T₂ hN,
        OMA.Mo310460Proof.stepAcross_shares_edge γ hγ T alongS side⟩
  · refine ⟨OMA.Mo310460Proof.gamma1, OMA.Mo310460Proof.gamma2,
      OMA.Mo310460Proof.T0, false, false,
      OMA.Mo310460Proof.isRegularPentagrid_gamma1,
      OMA.Mo310460Proof.isRegularPentagrid_gamma2,
      rfl, ?_, ?_, ?_, ?_⟩
    · intro er es
      unfold tileVertexLabel
      rw [OMA.Mo310460Proof.dualLabel_T0_gamma1, OMA.Mo310460Proof.dualLabel_T0_gamma2]
    · intro er es
      unfold tileVertex tileVertexLabel
      rw [OMA.Mo310460Proof.dualLabel_T0_gamma1, OMA.Mo310460Proof.dualLabel_T0_gamma2]
    · intro a' s'
      cases a' <;> cases s'
      · rw [OMA.Mo310460Proof.isFat_stepAcross_eq _ _ _ _ _ OMA.Mo310460Proof.next_gamma1_ff]
        decide
      · rw [OMA.Mo310460Proof.isFat_stepAcross_eq _ _ _ _ _ OMA.Mo310460Proof.next_gamma1_ft]
        decide
      · rw [OMA.Mo310460Proof.isFat_stepAcross_eq _ _ _ _ _ OMA.Mo310460Proof.next_gamma1_tf]
        decide
      · rw [OMA.Mo310460Proof.isFat_stepAcross_eq _ _ _ _ _ OMA.Mo310460Proof.next_gamma1_tt]
        decide
    · intro steps h0
      have h1 : isFat (stepAcross OMA.Mo310460Proof.gamma1 OMA.Mo310460Proof.T0 false false) = true := by
        rw [OMA.Mo310460Proof.isFat_stepAcross_eq _ _ _ _ _ OMA.Mo310460Proof.next_gamma1_ff]
        decide
      have h2 : isFat (stepAcross OMA.Mo310460Proof.gamma2 OMA.Mo310460Proof.T0 false false) = false := by
        rw [OMA.Mo310460Proof.isFat_stepAcross_eq _ _ _ _ _ OMA.Mo310460Proof.next_gamma2_ff]
        decide
      simp only [walkSeq, tileWalk, tileBit, h0, h1, h2]
      decide
