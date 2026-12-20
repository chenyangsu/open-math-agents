import OMAStatements.S_mo_372475

namespace OMA.S_mo_372475

noncomputable section

open scoped LinearAlgebra.Projectivization MatrixGroups

/-! ## Section 1: Hahn Series Valuation and Part 1(a) -/

private lemma addVal_eq_coe_iff (x : TropField) (r : ℝ) :
    HahnSeries.addVal ℝ ℂ x = (r : WithTop ℝ) ↔
      x.coeff r ≠ 0 ∧ ∀ t : ℝ, t < r → x.coeff t = 0 := by
  constructor
  · intro h
    have hx : x ≠ 0 := by
      intro hx0
      subst hx0
      rw [HahnSeries.addVal_apply, HahnSeries.orderTop_zero] at h
      exact WithTop.top_ne_coe h
    rw [HahnSeries.addVal_apply_of_ne hx, WithTop.coe_eq_coe] at h
    subst h
    refine ⟨?_, fun t ht => HahnSeries.coeff_eq_zero_of_lt_order ht⟩
    rwa [ne_eq, HahnSeries.coeff_order_eq_zero]
  · rintro ⟨hr, hlt⟩
    have hx : x ≠ 0 := fun hx0 => hr (by simp [hx0])
    rw [HahnSeries.addVal_apply_of_ne hx, WithTop.coe_eq_coe]
    have hle : x.order ≤ r := HahnSeries.order_le_of_coeff_ne_zero hr
    by_contra hne
    have hlt_ord : x.order < r := lt_of_le_of_ne hle hne
    have h0 : x.coeff x.order = 0 := hlt x.order hlt_ord
    exact hx (HahnSeries.coeff_order_eq_zero.mp h0)

private lemma coeff_C_apply (c : ℂ) (t : ℝ) :
    (HahnSeries.C c : TropField).coeff t = if t = 0 then c else 0 := by
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]

private lemma tropCurve_eq_starFan (S : Finset ℂ) : tropCurve S = starFan S := by
  ext w
  constructor
  · rintro ⟨x, hx_ne, hw⟩
    by_cases hneg : ∃ t : ℝ, t < 0 ∧ x.coeff t ≠ 0
    · obtain ⟨t0, ht0_lt, ht0_ne⟩ := hneg
      have hx0 : x ≠ 0 := fun h => ht0_ne (by simp [h])
      have hord_lt : x.order < 0 := lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero ht0_ne) ht0_lt
      refine ⟨none, -x.order, by linarith, ?_⟩
      ext s
      have hval : HahnSeries.addVal ℝ ℂ (x - HahnSeries.C s.1) = (x.order : WithTop ℝ) := by
        rw [addVal_eq_coe_iff]
        refine ⟨?_, fun t ht => ?_⟩
        · rw [HahnSeries.coeff_sub, coeff_C_apply, if_neg hord_lt.ne, sub_zero]
          rwa [ne_eq, HahnSeries.coeff_order_eq_zero]
        · have ht0 : t ≠ 0 := (lt_trans ht hord_lt).ne
          rw [HahnSeries.coeff_sub, coeff_C_apply, if_neg ht0, sub_zero]
          exact HahnSeries.coeff_eq_zero_of_lt_order ht
      have hws : w s = x.order := WithTop.coe_injective ((hw s).symm.trans hval)
      simp [rayVec, hws]
    · push Not at hneg
      set c0 : ℂ := x.coeff 0
      by_cases hc0 : c0 ∈ S
      · let s0 : S := ⟨c0, hc0⟩
        have hs0_pos : 0 < w s0 := by
          have h1 := (addVal_eq_coe_iff (x - HahnSeries.C s0.1) (w s0)).mp (hw s0)
          by_contra hle
          push Not at hle
          apply h1.1
          rw [HahnSeries.coeff_sub, coeff_C_apply]
          rcases lt_or_eq_of_le hle with hlt | heq
          · rw [if_neg hlt.ne, sub_zero]
            exact hneg (w s0) hlt
          · rw [heq, if_pos rfl]
            simp [s0, c0]
        refine ⟨some s0, w s0, hs0_pos.le, ?_⟩
        ext s
        by_cases hs : s = s0
        · subst hs
          simp [rayVec]
        · have hne : c0 - s.1 ≠ 0 := by
            intro h
            apply hs
            apply Subtype.ext
            exact (sub_eq_zero.mp h).symm
          have hval : HahnSeries.addVal ℝ ℂ (x - HahnSeries.C s.1) = ((0 : ℝ) : WithTop ℝ) := by
            rw [addVal_eq_coe_iff]
            refine ⟨?_, fun t ht => ?_⟩
            · rw [HahnSeries.coeff_sub, coeff_C_apply, if_pos rfl]
              exact hne
            · rw [HahnSeries.coeff_sub, coeff_C_apply, if_neg ht.ne, sub_zero]
              exact hneg t ht
          have hws : w s = 0 := WithTop.coe_injective ((hw s).symm.trans hval)
          simp [rayVec, hs, hws]
      · refine ⟨none, 0, le_refl 0, ?_⟩
        ext s
        have hne : c0 - s.1 ≠ 0 := by
          intro h
          apply hc0
          have : c0 = s.1 := sub_eq_zero.mp h
          rw [this]
          exact s.2
        have hval : HahnSeries.addVal ℝ ℂ (x - HahnSeries.C s.1) = ((0 : ℝ) : WithTop ℝ) := by
          rw [addVal_eq_coe_iff]
          refine ⟨?_, fun t ht => ?_⟩
          · rw [HahnSeries.coeff_sub, coeff_C_apply, if_pos rfl]
            exact hne
          · rw [HahnSeries.coeff_sub, coeff_C_apply, if_neg ht.ne, sub_zero]
            exact hneg t ht
        have hws : w s = 0 := WithTop.coe_injective ((hw s).symm.trans hval)
        simp [hws]
  · rintro ⟨i, r, hr, rfl⟩
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset S
      refine ⟨HahnSeries.C c, fun s h => hc (by
        have hcs : c = s.1 := HahnSeries.C_injective h
        rw [hcs]; exact s.2), fun s => ?_⟩
      simp only [zero_smul, Pi.zero_apply]
      rw [addVal_eq_coe_iff]
      refine ⟨?_, fun t ht => ?_⟩
      · rw [HahnSeries.coeff_sub, coeff_C_apply, coeff_C_apply, if_pos rfl, if_pos rfl]
        intro h
        exact hc (by rw [sub_eq_zero.mp h]; exact s.2)
      · rw [HahnSeries.coeff_sub, coeff_C_apply, coeff_C_apply, if_neg ht.ne, if_neg ht.ne, sub_zero]
    · cases i with
      | none =>
        refine ⟨HahnSeries.single (-r) 1, fun s h => ?_, fun s => ?_⟩
        · have h0 := congrArg (fun f : TropField => f.coeff (-r)) h
          rw [HahnSeries.coeff_single_same, coeff_C_apply, if_neg (by linarith)] at h0
          exact one_ne_zero h0
        · simp only [Pi.smul_apply, rayVec, smul_eq_mul, mul_neg, mul_one]
          rw [addVal_eq_coe_iff]
          refine ⟨?_, fun t ht => ?_⟩
          · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_same, coeff_C_apply,
              if_neg (by linarith), sub_zero]
            exact one_ne_zero
          · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne ht.ne, coeff_C_apply,
              if_neg (by linarith), sub_zero]
      | some s0 =>
        refine ⟨HahnSeries.C s0.1 + HahnSeries.single r 1, fun s h => ?_, fun s => ?_⟩
        · have h0 := congrArg (fun f : TropField => f.coeff r) h
          rw [HahnSeries.coeff_add, coeff_C_apply, HahnSeries.coeff_single_same,
            coeff_C_apply, if_neg hr_pos.ne', if_neg hr_pos.ne', zero_add] at h0
          exact one_ne_zero h0
        · by_cases hs : s = s0
          · subst hs
            simp only [Pi.smul_apply, rayVec, ↓reduceIte, smul_eq_mul, mul_one,
              add_sub_cancel_left]
            rw [addVal_eq_coe_iff]
            refine ⟨by rw [HahnSeries.coeff_single_same]; exact one_ne_zero,
              fun t ht => HahnSeries.coeff_single_of_ne ht.ne⟩
          · simp only [Pi.smul_apply, rayVec, hs, ↓reduceIte, smul_eq_mul, mul_zero]
            rw [addVal_eq_coe_iff]
            refine ⟨?_, fun t ht => ?_⟩
            · rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, coeff_C_apply, coeff_C_apply,
                HahnSeries.coeff_single_of_ne hr_pos.ne, if_pos rfl, if_pos rfl, add_zero]
              intro h
              exact hs (Subtype.ext (sub_eq_zero.mp h).symm)
            · rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, coeff_C_apply, coeff_C_apply,
                HahnSeries.coeff_single_of_ne (by linarith), if_neg ht.ne, if_neg ht.ne]
              ring

private lemma tropIdealVariety_eq_starFan (S : Finset ℂ) : tropIdealVariety S = starFan S := by
  ext w
  simp only [tropIdealVariety, Set.mem_iInter, tropLinearHypersurface, Set.mem_ofPred_eq]
  constructor
  · intro hw
    by_cases hneg : ∃ s1 : S, w s1 < 0
    · obtain ⟨s1, hs1⟩ := hneg
      refine ⟨none, -w s1, by linarith, ?_⟩
      ext s
      by_cases hs : s = s1
      · subst hs; simp [rayVec]
      · rcases hw s1 s (Ne.symm hs) with ⟨heq, _⟩ | ⟨h0, _⟩ | ⟨_, hge⟩
        · simp [rayVec, heq]
        · linarith
        · linarith
    · push Not at hneg
      by_cases hpos : ∃ s0 : S, 0 < w s0
      · obtain ⟨s0, hs0⟩ := hpos
        refine ⟨some s0, w s0, hs0.le, ?_⟩
        ext s
        by_cases hs : s = s0
        · subst hs; simp [rayVec]
        · rcases hw s0 s (Ne.symm hs) with ⟨_, hle⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
          · linarith
          · linarith
          · simp [rayVec, hs, h0]
      · push Not at hpos
        refine ⟨none, 0, le_refl 0, ?_⟩
        ext s
        have h0 : w s = 0 := le_antisymm (hpos s) (hneg s)
        simp [h0]
  · rintro ⟨i, r, hr, rfl⟩ s1 s2 hne
    cases i with
    | none =>
      left
      simp only [Pi.smul_apply, rayVec, smul_eq_mul, mul_neg, mul_one, true_and]
      linarith
    | some s0 =>
      by_cases h1 : s1 = s0
      · right; right
        have h2 : s2 ≠ s0 := fun h => hne (h1.trans h.symm)
        simp [rayVec, h1, h2, hr]
      · right; left
        simp only [Pi.smul_apply, rayVec, h1, ↓reduceIte, smul_eq_mul, mul_zero, true_and]
        split_ifs <;> linarith

/-! ## Section 2: Intrinsic Tropical Metric and `TropAut S ~= Sym(Option S)` -/

private lemma norm_rayVec {S : Finset ℂ} (hS : S.Nonempty) (i : Option S) : ‖rayVec S i‖ = 1 := by
  rw [Pi.norm_def]
  have hle : (Finset.univ.sup fun s : S => ‖rayVec S i s‖₊) ≤ 1 := by
    refine Finset.sup_le fun s _ => ?_
    cases i with
    | none => simp [rayVec]
    | some s0 =>
      by_cases h : s = s0 <;> simp [rayVec, h]
  have hge : (1 : NNReal) ≤ Finset.univ.sup fun s : S => ‖rayVec S i s‖₊ := by
    cases i with
    | none =>
      obtain ⟨c, hc⟩ := hS
      have hmem : (⟨c, hc⟩ : S) ∈ (Finset.univ : Finset S) := Finset.mem_univ _
      have h1 := Finset.le_sup (f := fun s : S => ‖rayVec S none s‖₊) hmem
      simpa [rayVec] using h1
    | some s0 =>
      have hmem : s0 ∈ (Finset.univ : Finset S) := Finset.mem_univ _
      have h1 := Finset.le_sup (f := fun s : S => ‖rayVec S (some s0) s‖₊) hmem
      simpa [rayVec] using h1
  exact_mod_cast le_antisymm hle hge

private lemma norm_smul_rayVec {S : Finset ℂ} (hS : S.Nonempty) (i : Option S)
    {r : ℝ} (hr : 0 ≤ r) : ‖r • rayVec S i‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg hr, norm_rayVec hS i, mul_one]

private lemma smul_rayVec_mem_tropCurve (S : Finset ℂ) (i : Option S) {r : ℝ} (hr : 0 ≤ r) :
    r • rayVec S i ∈ tropCurve S := by
  rw [tropCurve_eq_starFan]
  exact ⟨i, r, hr, rfl⟩

private lemma zero_mem_tropCurve (S : Finset ℂ) : (0 : S → ℝ) ∈ tropCurve S := by
  simpa using smul_rayVec_mem_tropCurve S none (le_refl 0)

private lemma rayVec_injective {S : Finset ℂ} :
    Function.Injective (rayVec S) := by
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some s2 =>
      have h := congrFun hij s2
      simp [rayVec] at h
      linarith
  | some s1 =>
    cases j with
    | none =>
      have h := congrFun hij s1
      simp [rayVec] at h
      linarith
    | some s2 =>
      have h := congrFun hij s1
      simp only [rayVec, ↓reduceIte] at h
      by_cases hs : s1 = s2
      · rw [hs]
      · simp [hs] at h

private lemma ray_unique {S : Finset ℂ} (hS : S.Nonempty) {i j : Option S} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h : r₁ • rayVec S i = r₂ • rayVec S j) :
    i = j ∧ r₁ = r₂ := by
  have hr : r₁ = r₂ := by
    have hn := congrArg (fun w : S → ℝ => ‖w‖) h
    rw [norm_smul_rayVec hS i hr₁.le, norm_smul_rayVec hS j hr₂.le] at hn
    exact hn
  subst hr
  refine ⟨rayVec_injective ?_, rfl⟩
  exact smul_right_injective (S → ℝ) hr₁.ne' h

private lemma sameRay_smul_rayVec_iff {S : Finset ℂ} (hS : S.Nonempty) {i j : Option S}
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    sameRay (r₁ • rayVec S i) (r₂ • rayVec S j) ↔ i = j := by
  constructor
  · rintro ⟨t, ht, h | h⟩
    · have ht_pos : 0 < t := by
        rcases eq_or_lt_of_le ht with rfl | hpos
        · exfalso
          have hn := congrArg (fun w : S → ℝ => ‖w‖) h
          rw [norm_smul_rayVec hS i hr₁.le, zero_smul, norm_zero] at hn
          linarith
        · exact hpos
      rw [smul_smul] at h
      exact (ray_unique hS hr₁ (mul_pos ht_pos hr₂) h).1
    · have ht_pos : 0 < t := by
        rcases eq_or_lt_of_le ht with rfl | hpos
        · exfalso
          have hn := congrArg (fun w : S → ℝ => ‖w‖) h
          rw [norm_smul_rayVec hS j hr₂.le, zero_smul, norm_zero] at hn
          linarith
        · exact hpos
      rw [smul_smul] at h
      exact (ray_unique hS hr₂ (mul_pos ht_pos hr₁) h).1.symm
  · rintro rfl
    refine ⟨r₁ / r₂, div_nonneg hr₁.le hr₂.le, Or.inl ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ hr₂.ne']

private lemma tropDist_zero_left (S : Finset ℂ) (w : S → ℝ) :
    tropDist S 0 w = ‖w‖ := by
  have hsr : sameRay (0 : S → ℝ) w := ⟨0, le_refl 0, Or.inl (by simp)⟩
  simp [tropDist, hsr]

private lemma tropDist_zero_right (S : Finset ℂ) (w : S → ℝ) :
    tropDist S w 0 = ‖w‖ := by
  have hsr : sameRay w (0 : S → ℝ) := ⟨0, le_refl 0, Or.inr (by simp)⟩
  simp [tropDist, hsr]

private lemma tropDist_same_ray {S : Finset ℂ} (hS : S.Nonempty) (i : Option S)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    tropDist S (r₁ • rayVec S i) (r₂ • rayVec S i) = |r₁ - r₂| := by
  have hsr : sameRay (r₁ • rayVec S i) (r₂ • rayVec S i) := by
    rcases eq_or_lt_of_le hr₂ with rfl | hr₂p
    · exact ⟨0, le_refl 0, Or.inr (by simp)⟩
    · exact ⟨r₁ / r₂, div_nonneg hr₁ hr₂p.le, Or.inl (by rw [smul_smul, div_mul_cancel₀ _ hr₂p.ne'])⟩
  simp [tropDist, hsr, norm_smul_rayVec hS i hr₁, norm_smul_rayVec hS i hr₂]

private lemma tropDist_diff_ray {S : Finset ℂ} (hS : S.Nonempty) {i j : Option S} (hij : i ≠ j)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    tropDist S (r₁ • rayVec S i) (r₂ • rayVec S j) = r₁ + r₂ := by
  have hnsr : ¬ sameRay (r₁ • rayVec S i) (r₂ • rayVec S j) := by
    rw [sameRay_smul_rayVec_iff hS hr₁ hr₂]
    exact hij
  simp [tropDist, hnsr, norm_smul_rayVec hS i hr₁.le, norm_smul_rayVec hS j hr₂.le]

private lemma dist_le_tropDist_and_le_two_dist {S : Finset ℂ} (hS : S.Nonempty)
    {u v : S → ℝ} (hu : u ∈ tropCurve S) (hv : v ∈ tropCurve S) :
    dist u v ≤ tropDist S u v ∧ tropDist S u v ≤ 2 * dist u v := by
  rw [tropCurve_eq_starFan] at hu hv
  obtain ⟨i, r₁, hr₁, rfl⟩ := hu
  obtain ⟨j, r₂, hr₂, rfl⟩ := hv
  rcases eq_or_lt_of_le hr₁ with rfl | hr₁p
  · simp only [zero_smul, dist_zero_left, tropDist_zero_left, norm_smul_rayVec hS j hr₂]
    exact ⟨le_refl r₂, by linarith⟩
  · rcases eq_or_lt_of_le hr₂ with rfl | hr₂p
    · simp only [zero_smul, dist_zero_right, tropDist_zero_right, norm_smul_rayVec hS i hr₁p.le]
      exact ⟨le_refl r₁, by linarith⟩
    · by_cases hij : i = j
      · subst hij
        rw [tropDist_same_ray hS i hr₁p.le hr₂p.le, dist_eq_norm, ← sub_smul,
          norm_smul, Real.norm_eq_abs, norm_rayVec hS i, mul_one]
        exact ⟨le_refl _, by linarith [abs_nonneg (r₁ - r₂)]⟩
      · rw [tropDist_diff_ray hS hij hr₁p hr₂p, dist_eq_norm]
        constructor
        · calc ‖r₁ • rayVec S i - r₂ • rayVec S j‖
              ≤ ‖r₁ • rayVec S i‖ + ‖r₂ • rayVec S j‖ := norm_sub_le _ _
            _ = r₁ + r₂ := by rw [norm_smul_rayVec hS i hr₁p.le, norm_smul_rayVec hS j hr₂p.le]
        · have hle_coord : ∀ s : S, |(r₁ • rayVec S i - r₂ • rayVec S j) s| ≤
              ‖r₁ • rayVec S i - r₂ • rayVec S j‖ := fun s =>
            norm_le_pi_norm (r₁ • rayVec S i - r₂ • rayVec S j) s
          cases i with
          | none =>
            cases j with
            | none => exact (hij rfl).elim
            | some s2 =>
              have h := hle_coord s2
              have hlhs : |(r₁ • rayVec S none - r₂ • rayVec S (some s2)) s2| = r₁ + r₂ := by
                simp only [Pi.sub_apply, Pi.smul_apply, rayVec, smul_eq_mul, mul_neg, mul_one,
                  ↓reduceIte]
                rw [show -r₁ - r₂ = -(r₁ + r₂) by ring, abs_neg, abs_of_pos (by linarith)]
              linarith
          | some s1 =>
            cases j with
            | none =>
              have h := hle_coord s1
              have hlhs : |(r₁ • rayVec S (some s1) - r₂ • rayVec S none) s1| = r₁ + r₂ := by
                simp only [Pi.sub_apply, Pi.smul_apply, rayVec, smul_eq_mul, ↓reduceIte, mul_one,
                  mul_neg, sub_neg_eq_add]
                exact abs_of_pos (by linarith)
              linarith
            | some s2 =>
              have hne : s1 ≠ s2 := fun h => hij (congrArg some h)
              have h1 := hle_coord s1
              have h2 := hle_coord s2
              have hlhs1 : |(r₁ • rayVec S (some s1) - r₂ • rayVec S (some s2)) s1| = r₁ := by
                simp [rayVec, hne, abs_of_pos hr₁p]
              have hlhs2 : |(r₁ • rayVec S (some s1) - r₂ • rayVec S (some s2)) s2| = r₂ := by
                simp [rayVec, hne.symm, abs_of_pos hr₂p]
              linarith

private lemma continuous_of_tropDist_eq {S : Finset ℂ} (hS : S.Nonempty)
    (g : { w : S → ℝ // w ∈ tropCurve S } → { w : S → ℝ // w ∈ tropCurve S })
    (hg : ∀ u v, tropDist S (g u).1 (g v).1 = tropDist S u.1 v.1) : Continuous g := by
  have hlip : LipschitzWith 2 g := by
    intro u v
    rw [edist_dist, edist_dist]
    have hd : dist (g u) (g v) ≤ 2 * dist u v := by
      change dist (g u).1 (g v).1 ≤ 2 * dist u.1 v.1
      have h1 := (dist_le_tropDist_and_le_two_dist hS (g u).2 (g v).2).1
      have h2 := (dist_le_tropDist_and_le_two_dist hS u.2 v.2).2
      rw [hg u v] at h1
      exact h1.trans h2
    have hnn : (2 : NNReal) * ENNReal.ofReal (dist u v) = ENNReal.ofReal (2 * dist u v) := by
      rw [ENNReal.ofReal_mul (by norm_num)]
      simp
    rw [hnn]
    exact ENNReal.ofReal_le_ofReal hd
  exact hlip.continuous

private def permRayFn (S : Finset ℂ) (σ : Equiv.Perm (Option S)) (w : S → ℝ) : S → ℝ :=
  open Classical in
  if h : ∃ p : Option S × ℝ, 0 < p.2 ∧ w = p.2 • rayVec S p.1 then
    (Classical.choose h).2 • rayVec S (σ (Classical.choose h).1)
  else 0

private lemma permRayFn_smul {S : Finset ℂ} (hS : S.Nonempty) (σ : Equiv.Perm (Option S))
    (i : Option S) {r : ℝ} (hr : 0 ≤ r) :
    permRayFn S σ (r • rayVec S i) = r • rayVec S (σ i) := by
  rcases eq_or_lt_of_le hr with rfl | hrp
  · simp only [zero_smul, permRayFn]
    rw [dif_neg]
    rintro ⟨⟨j, t⟩, ht, h0⟩
    have hn := congrArg (fun w : S → ℝ => ‖w‖) h0
    rw [zero_smul, norm_zero, norm_smul_rayVec hS j ht.le] at hn
    linarith
  · have hex : ∃ p : Option S × ℝ, 0 < p.2 ∧ r • rayVec S i = p.2 • rayVec S p.1 :=
      ⟨(i, r), hrp, rfl⟩
    simp only [permRayFn, dif_pos hex]
    have hspec := Classical.choose_spec hex
    obtain ⟨hi, hr'⟩ := ray_unique hS hrp hspec.1 hspec.2
    rw [← hi, ← hr']

private lemma permRayFn_mem {S : Finset ℂ} (hS : S.Nonempty) (σ : Equiv.Perm (Option S))
    {w : S → ℝ} (hw : w ∈ tropCurve S) : permRayFn S σ w ∈ tropCurve S := by
  rw [tropCurve_eq_starFan] at hw
  obtain ⟨i, r, hr, rfl⟩ := hw
  rw [permRayFn_smul hS σ i hr]
  exact smul_rayVec_mem_tropCurve S (σ i) hr

private lemma permRayFn_tropDist {S : Finset ℂ} (hS : S.Nonempty) (σ : Equiv.Perm (Option S))
    {u v : S → ℝ} (hu : u ∈ tropCurve S) (hv : v ∈ tropCurve S) :
    tropDist S (permRayFn S σ u) (permRayFn S σ v) = tropDist S u v := by
  rw [tropCurve_eq_starFan] at hu hv
  obtain ⟨i, r₁, hr₁, rfl⟩ := hu
  obtain ⟨j, r₂, hr₂, rfl⟩ := hv
  rw [permRayFn_smul hS σ i hr₁, permRayFn_smul hS σ j hr₂]
  rcases eq_or_lt_of_le hr₁ with rfl | hr₁p
  · simp [tropDist_zero_left, norm_smul_rayVec hS _ hr₂]
  · rcases eq_or_lt_of_le hr₂ with rfl | hr₂p
    · simp [tropDist_zero_right, norm_smul_rayVec hS _ hr₁p.le]
    · by_cases hij : i = j
      · subst hij
        rw [tropDist_same_ray hS (σ i) hr₁p.le hr₂p.le, tropDist_same_ray hS i hr₁p.le hr₂p.le]
      · have hσ : σ i ≠ σ j := fun h => hij (σ.injective h)
        rw [tropDist_diff_ray hS hσ hr₁p hr₂p, tropDist_diff_ray hS hij hr₁p hr₂p]

private def permToTropAut (S : Finset ℂ) (hS : S.Nonempty) :
    Equiv.Perm (Option S) →* TropAut S where
  toFun σ :=
    let e : Equiv.Perm { w : S → ℝ // w ∈ tropCurve S } :=
      { toFun := fun u => ⟨permRayFn S σ u.1, permRayFn_mem hS σ u.2⟩
        invFun := fun u => ⟨permRayFn S σ⁻¹ u.1, permRayFn_mem hS σ⁻¹ u.2⟩
        left_inv := fun u => by
          apply Subtype.ext
          obtain ⟨i, r, hr, heq⟩ := (tropCurve_eq_starFan S).subset u.2
          dsimp
          rw [heq, permRayFn_smul hS σ i hr, permRayFn_smul hS σ⁻¹ (σ i) hr]
          simp
        right_inv := fun u => by
          apply Subtype.ext
          obtain ⟨i, r, hr, heq⟩ := (tropCurve_eq_starFan S).subset u.2
          dsimp
          rw [heq, permRayFn_smul hS σ⁻¹ i hr, permRayFn_smul hS σ (σ⁻¹ i) hr]
          simp }
    ⟨e,
      continuous_of_tropDist_eq hS e (fun u v => permRayFn_tropDist hS σ u.2 v.2),
      continuous_of_tropDist_eq hS e.symm (fun u v => permRayFn_tropDist hS σ⁻¹ u.2 v.2),
      fun u v => permRayFn_tropDist hS σ u.2 v.2⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    intro u
    apply Subtype.ext
    obtain ⟨i, r, hr, heq⟩ := (tropCurve_eq_starFan S).subset u.2
    change permRayFn S 1 u.1 = u.1
    rw [heq, permRayFn_smul hS 1 i hr]
    rfl
  map_mul' σ τ := by
    apply Subtype.ext
    apply Equiv.ext
    intro u
    apply Subtype.ext
    obtain ⟨i, r, hr, heq⟩ := (tropCurve_eq_starFan S).subset u.2
    change permRayFn S (σ * τ) u.1 = permRayFn S σ (permRayFn S τ u.1)
    rw [heq, permRayFn_smul hS (σ * τ) i hr, permRayFn_smul hS τ i hr,
      permRayFn_smul hS σ (τ i) hr]
    rfl

private lemma permToTropAut_apply_smul {S : Finset ℂ} (hS : S.Nonempty)
    (σ : Equiv.Perm (Option S)) (i : Option S) {r : ℝ} (hr : 0 ≤ r)
    (hu : r • rayVec S i ∈ tropCurve S) :
    ((permToTropAut S hS σ).1 ⟨r • rayVec S i, hu⟩).1 = r • rayVec S (σ i) :=
  permRayFn_smul hS σ i hr

private lemma permToTropAut_injective {S : Finset ℂ} (hS : S.Nonempty) :
    Function.Injective (permToTropAut S hS) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have h1 := congrArg (fun f : TropAut S =>
    (f.1 ⟨(1 : ℝ) • rayVec S i, smul_rayVec_mem_tropCurve S i zero_le_one⟩).1) h
  rw [permToTropAut_apply_smul hS σ i zero_le_one,
    permToTropAut_apply_smul hS τ i zero_le_one] at h1
  exact (ray_unique hS zero_lt_one zero_lt_one h1).1

private lemma tropAut_fix_zero {S : Finset ℂ} (hcard : 2 ≤ S.card) (f : TropAut S) :
    (f.1 ⟨0, zero_mem_tropCurve S⟩).1 = 0 := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  by_contra hne
  obtain ⟨j0, r0, hr0_nonneg, hfj0⟩ :=
    (tropCurve_eq_starFan S).subset (f.1 ⟨0, zero_mem_tropCurve S⟩).2
  have hr0 : 0 < r0 := by
    rcases eq_or_lt_of_le hr0_nonneg with rfl | hpos
    · exact (hne (by simpa using hfj0)).elim
    · exact hpos
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  let i1 : Option S := some ⟨a, ha⟩
  let i2 : Option S := some ⟨b, hb⟩
  let i3 : Option S := none
  have hi12 : i1 ≠ i2 := fun h => hab (congrArg Subtype.val (Option.some.inj h))
  have hi13 : i1 ≠ i3 := Option.some_ne_none _
  have hi23 : i2 ≠ i3 := Option.some_ne_none _
  set ε : ℝ := r0 / 2
  have hε : 0 < ε := by positivity
  let mkPt : Option S → { w : S → ℝ // w ∈ tropCurve S } :=
    fun i => ⟨ε • rayVec S i, smul_rayVec_mem_tropCurve S i hε.le⟩
  have htwo : ∀ i : Option S,
      (f.1 (mkPt i)).1 = (r0 / 2) • rayVec S j0 ∨
      (f.1 (mkPt i)).1 = (3 * r0 / 2) • rayVec S j0 := by
    intro i
    have hd : tropDist S (f.1 ⟨0, zero_mem_tropCurve S⟩).1 (f.1 (mkPt i)).1 = ε := by
      rw [f.2.2.2, tropDist_zero_left, norm_smul_rayVec hS i hε.le]
    rw [hfj0] at hd
    obtain ⟨j, r, hr, hfeq⟩ := (tropCurve_eq_starFan S).subset (f.1 (mkPt i)).2
    rw [hfeq] at hd ⊢
    rcases eq_or_lt_of_le hr with rfl | hrp
    · simp only [zero_smul, tropDist_zero_right, norm_smul_rayVec hS j0 hr0.le] at hd
      dsimp only [ε] at hd
      linarith
    · by_cases hj : j = j0
      · rw [hj] at hd ⊢
        rw [tropDist_same_ray hS j0 hr0.le hrp.le] at hd
        dsimp only [ε] at hd
        rcases eq_or_eq_neg_of_abs_eq hd with h1 | h2
        · left; congr 1; linarith
        · right; congr 1; linarith
      · rw [tropDist_diff_ray hS (Ne.symm hj) hr0 hrp] at hd
        dsimp only [ε] at hd
        linarith
  have hinj : ∀ {x y : Option S}, (f.1 (mkPt x)).1 = (f.1 (mkPt y)).1 → x = y := by
    intro x y hxy
    have h1 := f.1.injective (Subtype.ext hxy)
    have h2 : ε • rayVec S x = ε • rayVec S y := congrArg Subtype.val h1
    exact (ray_unique hS hε hε h2).1
  rcases htwo i1 with h1 | h1 <;> rcases htwo i2 with h2 | h2 <;> rcases htwo i3 with h3 | h3
  · exact hi12 (hinj (h1.trans h2.symm))
  · exact hi12 (hinj (h1.trans h2.symm))
  · exact hi13 (hinj (h1.trans h3.symm))
  · exact hi23 (hinj (h2.trans h3.symm))
  · exact hi23 (hinj (h2.trans h3.symm))
  · exact hi13 (hinj (h1.trans h3.symm))
  · exact hi12 (hinj (h1.trans h2.symm))
  · exact hi12 (hinj (h1.trans h2.symm))

private lemma permToTropAut_surjective {S : Finset ℂ} (hcard : 2 ≤ S.card) :
    Function.Surjective (permToTropAut S (Finset.card_pos.mp (by omega))) := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  intro f
  have hfix : ∀ (g : TropAut S), (g.1 ⟨0, zero_mem_tropCurve S⟩).1 = 0 :=
    tropAut_fix_zero hcard
  have hray : ∀ (g : TropAut S) (i : Option S),
      ∃ j : Option S, ∀ (r : ℝ) (hr : 0 < r) (hu : r • rayVec S i ∈ tropCurve S),
        (g.1 ⟨r • rayVec S i, hu⟩).1 = r • rayVec S j := by
    intro g i
    have h1mem := smul_rayVec_mem_tropCurve S i zero_le_one
    obtain ⟨j, r1, hr1, heq1⟩ :=
      (tropCurve_eq_starFan S).subset (g.1 ⟨(1 : ℝ) • rayVec S i, h1mem⟩).2
    have hd1 : tropDist S (g.1 ⟨0, zero_mem_tropCurve S⟩).1
        (g.1 ⟨(1 : ℝ) • rayVec S i, h1mem⟩).1 = 1 := by
      rw [g.2.2.2, tropDist_zero_left, norm_smul_rayVec hS i zero_le_one]
    rw [hfix g, heq1, tropDist_zero_left, norm_smul_rayVec hS j hr1] at hd1
    rw [hd1] at heq1
    refine ⟨j, fun r hr hu => ?_⟩
    obtain ⟨j', r', hr', heqr⟩ := (tropCurve_eq_starFan S).subset (g.1 ⟨r • rayVec S i, hu⟩).2
    have hdr : tropDist S (g.1 ⟨0, zero_mem_tropCurve S⟩).1 (g.1 ⟨r • rayVec S i, hu⟩).1 = r := by
      rw [g.2.2.2, tropDist_zero_left, norm_smul_rayVec hS i hr.le]
    rw [hfix g, heqr, tropDist_zero_left, norm_smul_rayVec hS j' hr'] at hdr
    rw [hdr] at heqr
    have hj' : j' = j := by
      by_contra hne
      have hd := g.2.2.2 ⟨r • rayVec S i, hu⟩ ⟨(1 : ℝ) • rayVec S i, h1mem⟩
      rw [heqr, heq1, tropDist_diff_ray hS hne hr zero_lt_one,
        tropDist_same_ray hS i hr.le zero_le_one] at hd
      rcases le_total r 1 with hle | hle
      · rw [abs_of_nonpos (by linarith)] at hd; linarith
      · rw [abs_of_nonneg (by linarith)] at hd; linarith
    rw [heqr, hj']
  choose σ hσ using hray f
  choose τ hτ using hray f⁻¹
  have hστ : ∀ i, σ (τ i) = i := by
    intro i
    have h1 := hτ i 1 zero_lt_one (smul_rayVec_mem_tropCurve S i zero_le_one)
    have h2 := hσ (τ i) 1 zero_lt_one (smul_rayVec_mem_tropCurve S (τ i) zero_le_one)
    have h3 : (f.1 (f⁻¹.1 ⟨(1 : ℝ) • rayVec S i, smul_rayVec_mem_tropCurve S i zero_le_one⟩)).1 =
        (1 : ℝ) • rayVec S i := by
      change (f.1 (f.1.symm _)).1 = _
      simp
    have h4 : f⁻¹.1 ⟨(1 : ℝ) • rayVec S i, smul_rayVec_mem_tropCurve S i zero_le_one⟩ =
        ⟨(1 : ℝ) • rayVec S (τ i), smul_rayVec_mem_tropCurve S (τ i) zero_le_one⟩ :=
      Subtype.ext h1
    rw [h4, h2] at h3
    exact (ray_unique hS zero_lt_one zero_lt_one h3).1
  have hτσ : ∀ i, τ (σ i) = i := by
    intro i
    have h1 := hσ i 1 zero_lt_one (smul_rayVec_mem_tropCurve S i zero_le_one)
    have h2 := hτ (σ i) 1 zero_lt_one (smul_rayVec_mem_tropCurve S (σ i) zero_le_one)
    have h3 : (f⁻¹.1 (f.1 ⟨(1 : ℝ) • rayVec S i, smul_rayVec_mem_tropCurve S i zero_le_one⟩)).1 =
        (1 : ℝ) • rayVec S i := by
      change (f.1.symm (f.1 _)).1 = _
      simp
    have h4 : f.1 ⟨(1 : ℝ) • rayVec S i, smul_rayVec_mem_tropCurve S i zero_le_one⟩ =
        ⟨(1 : ℝ) • rayVec S (σ i), smul_rayVec_mem_tropCurve S (σ i) zero_le_one⟩ :=
      Subtype.ext h1
    rw [h4, h2] at h3
    exact (ray_unique hS zero_lt_one zero_lt_one h3).1
  refine ⟨⟨σ, τ, hτσ, hστ⟩, ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro u
  apply Subtype.ext
  obtain ⟨i, r, hr, heq⟩ := (tropCurve_eq_starFan S).subset u.2
  rcases eq_or_lt_of_le hr with rfl | hrp
  · have hu0 : u = ⟨0, zero_mem_tropCurve S⟩ := Subtype.ext (by simpa using heq)
    subst hu0
    change ((permToTropAut S hS ⟨σ, τ, hτσ, hστ⟩).1 ⟨0, zero_mem_tropCurve S⟩).1 =
      (f.1 ⟨0, zero_mem_tropCurve S⟩).1
    rw [hfix, hfix]
  · have hu' : u = ⟨r • rayVec S i, smul_rayVec_mem_tropCurve S i hrp.le⟩ := Subtype.ext heq
    subst hu'
    change ((permToTropAut S hS ⟨σ, τ, hτσ, hστ⟩).1 _).1 = (f.1 _).1
    rw [permToTropAut_apply_smul hS _ i hrp.le, hσ i r hrp]
    rfl

private def tropAutEquivPerm (S : Finset ℂ) (hcard : 2 ≤ S.card) :
    TropAut S ≃* Equiv.Perm (Option S) :=
  (MulEquiv.ofBijective (permToTropAut S (Finset.card_pos.mp (by omega)))
    ⟨permToTropAut_injective _, permToTropAut_surjective hcard⟩).symm

/-! ## Section 3: `PGL(2, K)` Sharp 3-Transitivity and Parts 1(b)-(c) -/

private lemma punctureMap_injective (S : Finset ℂ) : Function.Injective (punctureMap S) := by
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some s =>
      rw [punctureMap, punctureMap, infPt, affinePt, Projectivization.mk_eq_mk_iff] at hij
      obtain ⟨u, hu⟩ := hij
      have h1 := congrFun hu 1
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_one] at h1
      exact (u.ne_zero h1).elim
  | some s1 =>
    cases j with
    | none =>
      rw [punctureMap, punctureMap, infPt, affinePt, Projectivization.mk_eq_mk_iff] at hij
      obtain ⟨u, hu⟩ := hij
      have h1 := congrFun hu 1
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_zero] at h1
      exact (zero_ne_one h1).elim
    | some s2 =>
      rw [punctureMap, punctureMap, affinePt, affinePt, Projectivization.mk_eq_mk_iff] at hij
      obtain ⟨u, hu⟩ := hij
      have h1 := congrFun hu 1
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_one] at h1
      have h0 := congrFun hu 0
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.cons_val_zero, h1,
        one_mul] at h0
      exact congrArg some (Subtype.ext (HahnSeries.C_injective h0.symm))

private lemma PGL2_eq_one_of_fix_three {F : Type*} [Field F]
    {g : Matrix.ProjGenLinGroup (Fin 2) F}
    {p₁ p₂ p₃ : Projectivization F (Fin 2 → F)}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hg1 : g • p₁ = p₁) (hg2 : g • p₂ = p₂) (hg3 : g • p₃ = p₃) :
    g = 1 := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk M =>
  have hli : LinearIndependent F ![p₁.rep, p₂.rep] :=
    Projectivization.linearIndependent_pair_iff_ne.mpr h12
  have hcard : Fintype.card (Fin 2) = Module.finrank F (Fin 2 → F) := by
    simp [Module.finrank_pi]
  let b : Module.Basis (Fin 2) F (Fin 2 → F) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb0 : b 0 = p₁.rep := by simp [b]
  have hb1 : b 1 = p₂.rep := by simp [b]
  set c₀ := b.repr p₃.rep 0
  set c₁ := b.repr p₃.rep 1
  have hv3_eq : p₃.rep = c₀ • p₁.rep + c₁ • p₂.rep := by
    have hsum := (b.sum_repr p₃.rep).symm
    rw [Fin.sum_univ_two, hb0, hb1] at hsum
    exact hsum
  have hc0 : c₀ ≠ 0 := by
    intro h0
    apply h23.symm
    rw [← Projectivization.mk_rep p₃, ← Projectivization.mk_rep p₂,
      Projectivization.mk_eq_mk_iff']
    refine ⟨c₁, ?_⟩
    rw [hv3_eq, h0, zero_smul, zero_add]
  have hc1 : c₁ ≠ 0 := by
    intro h1
    apply h13.symm
    rw [← Projectivization.mk_rep p₃, ← Projectivization.mk_rep p₁,
      Projectivization.mk_eq_mk_iff']
    refine ⟨c₀, ?_⟩
    rw [hv3_eq, h1, zero_smul, add_zero]
  have hsmul : ∀ (p : Projectivization F (Fin 2 → F)),
      (Matrix.ProjGenLinGroup.mk M) • p = p → ∃ u : Fˣ, M • p.rep = u • p.rep := by
    intro p hp
    rw [← Projectivization.mk_rep p, Projectivization.PGL.mk_smul_mk,
      Projectivization.mk_eq_mk_iff] at hp
    obtain ⟨u, hu⟩ := hp
    exact ⟨u, hu.symm⟩
  obtain ⟨u₁, hu₁⟩ := hsmul p₁ hg1
  obtain ⟨u₂, hu₂⟩ := hsmul p₂ hg2
  obtain ⟨u₃, hu₃⟩ := hsmul p₃ hg3
  have hMv3 : M • p₃.rep = (c₀ * u₁.1) • p₁.rep + (c₁ * u₂.1) • p₂.rep := by
    rw [hv3_eq, smul_add, smul_comm M c₀ p₁.rep, smul_comm M c₁ p₂.rep, hu₁, hu₂]
    simp [Units.smul_def, smul_smul]
  have hcomb : (c₀ * (u₁.1 - u₃.1)) • p₁.rep + (c₁ * (u₂.1 - u₃.1)) • p₂.rep = 0 := by
    have h : (c₀ * u₁.1) • p₁.rep + (c₁ * u₂.1) • p₂.rep =
        (u₃.1 * c₀) • p₁.rep + (u₃.1 * c₁) • p₂.rep := by
      have h0 : (c₀ * u₁.1) • p₁.rep + (c₁ * u₂.1) • p₂.rep = u₃ • (c₀ • p₁.rep + c₁ • p₂.rep) := by
        rw [← hMv3, ← hv3_eq, hu₃]
      simpa [smul_add, Units.smul_def, smul_smul] using h0
    calc (c₀ * (u₁.1 - u₃.1)) • p₁.rep + (c₁ * (u₂.1 - u₃.1)) • p₂.rep
        = ((c₀ * u₁.1) • p₁.rep + (c₁ * u₂.1) • p₂.rep) -
            ((u₃.1 * c₀) • p₁.rep + (u₃.1 * c₁) • p₂.rep) := by
          ext k; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
      _ = 0 := sub_eq_zero.mpr h
  have hcoeff := Fintype.linearIndependent_iff.mp hli
    ![c₀ * (u₁.1 - u₃.1), c₁ * (u₂.1 - u₃.1)] (by
      rw [Fin.sum_univ_two]
      simpa using hcomb)
  have hu13 : u₁ = u₃ := Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp (hcoeff 0)).resolve_left hc0))
  have hu23 : u₂ = u₃ := Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp (hcoeff 1)).resolve_left hc1))
  have hM_eq : M = Matrix.GeneralLinearGroup.scalar (Fin 2) u₃ := by
    have hlin : ∀ v : Fin 2 → F, M • v = u₃.1 • v := by
      intro v
      have hv := (b.sum_repr v).symm
      rw [Fin.sum_univ_two, hb0, hb1] at hv
      rw [hv, smul_add, smul_comm M _ p₁.rep, smul_comm M _ p₂.rep, hu₁, hu₂, hu13, hu23]
      ext k; simp [Units.smul_def, Pi.add_apply, Pi.smul_apply]; ring
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    have hj := congrFun (hlin (Pi.single j 1)) i
    change (M.1.mulVec (Pi.single j 1)) i = (u₃.1 • (Pi.single j 1 : Fin 2 → F)) i at hj
    rw [Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul] at hj
    rw [show M.1 i j = M.1.col j i from rfl, hj, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply]
    by_cases hij : i = j <;> simp [hij]
  rw [hM_eq, Matrix.ProjGenLinGroup.mk_scalar]

private lemma PGL2_exists_map_three {F : Type*} [Field F]
    {p₁ p₂ p₃ q₁ q₂ q₃ : Projectivization F (Fin 2 → F)}
    (hp12 : p₁ ≠ p₂) (hp13 : p₁ ≠ p₃) (hp23 : p₂ ≠ p₃)
    (hq12 : q₁ ≠ q₂) (hq13 : q₁ ≠ q₃) (hq23 : q₂ ≠ q₃) :
    ∃ g : Matrix.ProjGenLinGroup (Fin 2) F,
      g • p₁ = q₁ ∧ g • p₂ = q₂ ∧ g • p₃ = q₃ := by
  have mkBasis : ∀ (a b c : Projectivization F (Fin 2 → F)),
      a ≠ b → a ≠ c → b ≠ c →
      ∃ (v₁ v₂ : Fin 2 → F) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0),
        Projectivization.mk F v₁ hv₁ = a ∧
        Projectivization.mk F v₂ hv₂ = b ∧
        v₁ + v₂ = c.rep ∧
        LinearIndependent F ![v₁, v₂] := by
    intro a b c hab hac hbc
    have hli : LinearIndependent F ![a.rep, b.rep] :=
      Projectivization.linearIndependent_pair_iff_ne.mpr hab
    have hcard : Fintype.card (Fin 2) = Module.finrank F (Fin 2 → F) := by
      simp [Module.finrank_pi]
    let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
    have hB0 : B 0 = a.rep := by simp [B]
    have hB1 : B 1 = b.rep := by simp [B]
    set c0 := B.repr c.rep 0
    set c1 := B.repr c.rep 1
    have hsum : c0 • a.rep + c1 • b.rep = c.rep := by
      have h := B.sum_repr c.rep
      rw [Fin.sum_univ_two, hB0, hB1] at h
      exact h
    have hc0 : c0 ≠ 0 := by
      intro h0
      apply hbc.symm
      rw [← Projectivization.mk_rep c, ← Projectivization.mk_rep b, Projectivization.mk_eq_mk_iff']
      exact ⟨c1, by rw [← hsum, h0, zero_smul, zero_add]⟩
    have hc1 : c1 ≠ 0 := by
      intro h1
      apply hac.symm
      rw [← Projectivization.mk_rep c, ← Projectivization.mk_rep a, Projectivization.mk_eq_mk_iff']
      exact ⟨c0, by rw [← hsum, h1, zero_smul, add_zero]⟩
    have hv1 : c0 • a.rep ≠ 0 := smul_ne_zero hc0 a.rep_nonzero
    have hv2 : c1 • b.rep ≠ 0 := smul_ne_zero hc1 b.rep_nonzero
    refine ⟨c0 • a.rep, c1 • b.rep, hv1, hv2, ?_, ?_, hsum, ?_⟩
    · conv_rhs => rw [← Projectivization.mk_rep a]
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨c0, rfl⟩
    · conv_rhs => rw [← Projectivization.mk_rep b]
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨c1, rfl⟩
    · rw [Fintype.linearIndependent_iff]
      intro d hd
      have h' := Fintype.linearIndependent_iff.mp hli ![d 0 * c0, d 1 * c1] (by
        rw [Fin.sum_univ_two] at hd ⊢
        simpa [smul_smul] using hd)
      intro k
      fin_cases k
      · exact (mul_eq_zero.mp (h' 0)).resolve_right hc0
      · exact (mul_eq_zero.mp (h' 1)).resolve_right hc1
  obtain ⟨v₁, v₂, hv₁, hv₂, hp1, hp2, hp3, hlip⟩ := mkBasis p₁ p₂ p₃ hp12 hp13 hp23
  obtain ⟨w₁, w₂, hw₁, hw₂, hq1, hq2, hq3, hliq⟩ := mkBasis q₁ q₂ q₃ hq12 hq13 hq23
  have hcard : Fintype.card (Fin 2) = Module.finrank F (Fin 2 → F) := by
    simp [Module.finrank_pi]
  let Bp := basisOfLinearIndependentOfCardEqFinrank hlip hcard
  let Bq := basisOfLinearIndependentOfCardEqFinrank hliq hcard
  let L : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) := Bp.equiv Bq (Equiv.refl (Fin 2))
  let M : GL (Fin 2) F :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv L)
  have hM_apply : ∀ v : Fin 2 → F, M • v = L v := by
    intro v
    change (Matrix.GeneralLinearGroup.toLin M : (Fin 2 → F) →ₗ[F] (Fin 2 → F)) v = L v
    rw [Matrix.GeneralLinearGroup.toLin.apply_symm_apply]
    rfl
  have hMv1 : M • v₁ = w₁ := by
    rw [hM_apply]
    have : v₁ = Bp 0 := by simp [Bp]
    rw [this]
    simp [L, Bq]
  have hMv2 : M • v₂ = w₂ := by
    rw [hM_apply]
    have : v₂ = Bp 1 := by simp [Bp]
    rw [this]
    simp [L, Bq]
  refine ⟨Matrix.ProjGenLinGroup.mk M, ?_, ?_, ?_⟩
  · rw [← hp1, Projectivization.PGL.mk_smul_mk, ← hq1, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by rw [one_smul, hMv1]⟩
  · rw [← hp2, Projectivization.PGL.mk_smul_mk, ← hq2, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by rw [one_smul, hMv2]⟩
  · rw [← Projectivization.mk_rep p₃, Projectivization.PGL.mk_smul_mk,
      ← Projectivization.mk_rep q₃, Projectivization.mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    rw [one_smul, ← hp3, ← hq3, smul_add, hMv1, hMv2]

private def curveToPerm (S : Finset ℂ) : CurveAut S →* Equiv.Perm (Option S) where
  toFun g :=
    have hmem : ∀ i : Option S, ∃ j : Option S, g.1 • punctureMap S i = punctureMap S j :=
      fun i => by
        have h : g.1 • punctureMap S i ∈ punctureSet S := (g.2 _).mpr ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := h
        exact ⟨j, hj.symm⟩
    have hmem_inv : ∀ i : Option S, ∃ j : Option S, g.1⁻¹ • punctureMap S i = punctureMap S j :=
      fun i => by
        have h : g.1⁻¹ • punctureMap S i ∈ punctureSet S := ((CurveAut S).inv_mem g.2 _).mpr ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := h
        exact ⟨j, hj.symm⟩
    { toFun := fun i => Classical.choose (hmem i)
      invFun := fun i => Classical.choose (hmem_inv i)
      left_inv := fun i => by
        apply punctureMap_injective S
        rw [← Classical.choose_spec (hmem_inv _), ← Classical.choose_spec (hmem i), inv_smul_smul]
      right_inv := fun i => by
        apply punctureMap_injective S
        rw [← Classical.choose_spec (hmem _), ← Classical.choose_spec (hmem_inv i), smul_inv_smul] }
  map_one' := by
    apply Equiv.ext
    intro i
    apply punctureMap_injective S
    have h := Classical.choose_spec (show ∃ j, (1 : CurveAut S).1 • punctureMap S i =
      punctureMap S j from ⟨i, one_smul _ _⟩)
    simpa using h.symm
  map_mul' g h := by
    apply Equiv.ext
    intro i
    apply punctureMap_injective S
    have hgh := Classical.choose_spec (show ∃ j, (g * h).1 • punctureMap S i =
      punctureMap S j from by
        obtain ⟨j, hj⟩ := ((g * h).2 _).mpr ⟨i, rfl⟩; exact ⟨j, hj.symm⟩)
    have hh := Classical.choose_spec (show ∃ j, h.1 • punctureMap S i =
      punctureMap S j from by
        obtain ⟨j, hj⟩ := (h.2 _).mpr ⟨i, rfl⟩; exact ⟨j, hj.symm⟩)
    change punctureMap S (Classical.choose _) = punctureMap S (Classical.choose _)
    rw [← hgh]
    change (g.1 * h.1) • punctureMap S i = _
    rw [mul_smul, hh]
    exact Classical.choose_spec (show ∃ j, g.1 • punctureMap S _ = punctureMap S j from by
      obtain ⟨j, hj⟩ := (g.2 _).mpr ⟨_, rfl⟩; exact ⟨j, hj.symm⟩)

private lemma curveToPerm_spec (S : Finset ℂ) (g : CurveAut S) (i : Option S) :
    g.1 • punctureMap S i = punctureMap S (curveToPerm S g i) :=
  Classical.choose_spec (show ∃ j, g.1 • punctureMap S i = punctureMap S j from by
    obtain ⟨j, hj⟩ := (g.2 _).mpr ⟨i, rfl⟩; exact ⟨j, hj.symm⟩)

private lemma curveToPerm_injective {S : Finset ℂ} (hcard : 2 ≤ S.card) :
    Function.Injective (curveToPerm S) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  let i1 : Option S := some ⟨a, ha⟩
  let i2 : Option S := some ⟨b, hb⟩
  let i3 : Option S := none
  have h1 : g.1 • punctureMap S i1 = punctureMap S i1 := by
    rw [curveToPerm_spec, hg]; rfl
  have h2 : g.1 • punctureMap S i2 = punctureMap S i2 := by
    rw [curveToPerm_spec, hg]; rfl
  have h3 : g.1 • punctureMap S i3 = punctureMap S i3 := by
    rw [curveToPerm_spec, hg]; rfl
  have hi12 : i1 ≠ i2 := fun h => hab (congrArg Subtype.val (Option.some.inj h))
  have hi13 : i1 ≠ i3 := Option.some_ne_none _
  have hi23 : i2 ≠ i3 := Option.some_ne_none _
  apply Subtype.ext
  exact PGL2_eq_one_of_fix_three
    (fun h => hi12 (punctureMap_injective S h))
    (fun h => hi13 (punctureMap_injective S h))
    (fun h => hi23 (punctureMap_injective S h))
    h1 h2 h3

private lemma part1b (S : Finset ℂ) (hcard : 2 ≤ S.card) :
    Nonempty (TropAut S ≃* Equiv.Perm (Option S)) ∧
    ∃ ρ : CurveAut S →* TropAut S,
      Function.Injective ρ ∧
      (∀ g, CompatAut S g (ρ g)) ∧
      (∀ ρ' : CurveAut S →* TropAut S, (∀ g, CompatAut S g (ρ' g)) → ρ' = ρ) := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨⟨tropAutEquivPerm S hcard⟩, ?_⟩
  let ρ : CurveAut S →* TropAut S := (permToTropAut S hS).comp (curveToPerm S)
  refine ⟨ρ, (permToTropAut_injective hS).comp (curveToPerm_injective hcard), ?_, ?_⟩
  · intro g i j
    rw [curveToPerm_spec S g i]
    constructor
    · intro hij r hr hu
      have hσ : curveToPerm S g i = j := punctureMap_injective S hij
      rw [← hσ]
      exact permToTropAut_apply_smul hS (curveToPerm S g) i hr.le hu
    · intro h
      have h1 := h 1 zero_lt_one (smul_rayVec_mem_tropCurve S i zero_le_one)
      dsimp only [ρ, MonoidHom.comp_apply] at h1
      rw [permToTropAut_apply_smul hS (curveToPerm S g) i zero_le_one] at h1
      rw [(ray_unique hS zero_lt_one zero_lt_one h1).1]
  · intro ρ' hρ'
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    apply Equiv.ext
    intro u
    apply Subtype.ext
    obtain ⟨i, r, hr, heq⟩ := (tropCurve_eq_starFan S).subset u.2
    rcases eq_or_lt_of_le hr with rfl | hrp
    · have hu0 : u = ⟨0, zero_mem_tropCurve S⟩ := Subtype.ext (by simpa using heq)
      subst hu0
      change ((ρ' g).1 ⟨0, zero_mem_tropCurve S⟩).1 = ((ρ g).1 ⟨0, zero_mem_tropCurve S⟩).1
      rw [tropAut_fix_zero hcard (ρ' g), tropAut_fix_zero hcard (ρ g)]
    · have hu' : u = ⟨r • rayVec S i, smul_rayVec_mem_tropCurve S i hrp.le⟩ := Subtype.ext heq
      subst hu'
      have h1 := (hρ' g i (curveToPerm S g i)).mp (curveToPerm_spec S g i) r hrp
        (smul_rayVec_mem_tropCurve S i hrp.le)
      have h2 := permToTropAut_apply_smul hS (curveToPerm S g) i hrp.le
        (smul_rayVec_mem_tropCurve S i hrp.le)
      change ((ρ' g).1 _).1 = ((ρ g).1 _).1
      rw [h1, ← h2]
      rfl

private lemma part1c (S : Finset ℂ) (hcard : S.card = 2) :
    Nonempty (CurveAut S ≃* TropAut S) := by
  have hge : 2 ≤ S.card := by omega
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsurj : Function.Surjective (curveToPerm S) := by
    intro σ
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hcard
    have ha : a ∈ S := by rw [hSab]; simp
    have hb : b ∈ S := by rw [hSab]; simp
    let i1 : Option S := some ⟨a, ha⟩
    let i2 : Option S := some ⟨b, hb⟩
    let i3 : Option S := none
    have hall : ∀ i : Option S, i = i1 ∨ i = i2 ∨ i = i3 := by
      intro i
      cases i with
      | none => right; right; rfl
      | some s =>
        have hs : s.1 ∈ ({a, b} : Finset ℂ) := hSab ▸ s.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with h | h
        · left; exact congrArg some (Subtype.ext h)
        · right; left; exact congrArg some (Subtype.ext h)
    have hi12 : i1 ≠ i2 := fun h => hab (congrArg Subtype.val (Option.some.inj h))
    have hi13 : i1 ≠ i3 := Option.some_ne_none _
    have hi23 : i2 ≠ i3 := Option.some_ne_none _
    obtain ⟨g, hg1, hg2, hg3⟩ := PGL2_exists_map_three
      (fun h => hi12 (punctureMap_injective S h))
      (fun h => hi13 (punctureMap_injective S h))
      (fun h => hi23 (punctureMap_injective S h))
      (fun h => hi12 (σ.injective (punctureMap_injective S h)))
      (fun h => hi13 (σ.injective (punctureMap_injective S h)))
      (fun h => hi23 (σ.injective (punctureMap_injective S h)))
    have hg_all : ∀ i : Option S, g • punctureMap S i = punctureMap S (σ i) := by
      intro i
      rcases hall i with rfl | rfl | rfl
      · exact hg1
      · exact hg2
      · exact hg3
    have hg_mem : g ∈ CurveAut S := by
      intro p
      constructor
      · intro hp
        obtain ⟨j, hj⟩ := hp
        refine ⟨σ.symm j, ?_⟩
        have h := hg_all (σ.symm j)
        rw [Equiv.apply_symm_apply, hj] at h
        exact smul_left_cancel g h
      · rintro ⟨i, rfl⟩
        exact ⟨σ i, (hg_all i).symm⟩
    refine ⟨⟨g, hg_mem⟩, ?_⟩
    apply Equiv.ext
    intro i
    apply punctureMap_injective S
    rw [← curveToPerm_spec S ⟨g, hg_mem⟩ i]
    exact hg_all i
  let e1 : CurveAut S ≃* Equiv.Perm (Option S) :=
    MulEquiv.ofBijective (curveToPerm S) ⟨curveToPerm_injective hge, hsurj⟩
  exact ⟨e1.trans (tropAutEquivPerm S hge).symm⟩

/-! ## Section 4: Concrete `S4 = {0, 1, 3}`, General `|S| >= 4`, and `S1 = {0}` -/

private lemma PGL2_smul_affinePt_of_mat (A : Matrix (Fin 2) (Fin 2) TropField)
    (hdet : A.det ≠ 0) (z : TropField) :
    (Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet)) • affinePt z =
      Projectivization.mk TropField ![A 0 0 * z + A 0 1, A 1 0 * z + A 1 1] (by
        intro h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
        apply hdet
        rw [Matrix.det_fin_two]
        have hlin : A 0 0 * A 1 1 - A 0 1 * A 1 0 =
            A 0 0 * (A 1 0 * z + A 1 1) - A 1 0 * (A 0 0 * z + A 0 1) := by ring
        rw [h0, h1] at hlin
        simpa using hlin) := by
  rw [affinePt, Projectivization.PGL.mk_smul_mk]
  congr 1
  ext k
  fin_cases k <;>
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma PGL2_smul_infPt_of_mat (A : Matrix (Fin 2) (Fin 2) TropField) (hdet : A.det ≠ 0) :
    (Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet)) • infPt =
      Projectivization.mk TropField ![A 0 0, A 1 0] (by
        intro h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
        apply hdet
        rw [Matrix.det_fin_two, h0, h1]
        ring) := by
  rw [infPt, Projectivization.PGL.mk_smul_mk]
  congr 1
  ext k
  fin_cases k <;>
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mk_eq_affinePt_iff {a b z : TropField} (hab : ![a, b] ≠ 0) :
    Projectivization.mk TropField ![a, b] hab = affinePt z ↔ b ≠ 0 ∧ a = b * z := by
  rw [affinePt, Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨u, hu⟩
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at h0 h1
    rw [← h1]
    exact ⟨u.ne_zero, h0.symm⟩
  · rintro ⟨hb, ha⟩
    refine ⟨Units.mk0 b hb, ?_⟩
    ext k
    fin_cases k
    · simp [Units.smul_def, ha]
    · simp [Units.smul_def]

private lemma mk_eq_infPt_iff {a b : TropField} (hab : ![a, b] ≠ 0) :
    Projectivization.mk TropField ![a, b] hab = infPt ↔ b = 0 := by
  rw [infPt, Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨u, hu⟩
    have h1 := congrFun hu 1
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_zero] at h1
    exact h1.symm
  · intro hb
    have ha : a ≠ 0 := by
      intro h0
      apply hab
      ext k; fin_cases k <;> simp [h0, hb]
    refine ⟨Units.mk0 a ha, ?_⟩
    ext k
    fin_cases k <;> simp [Units.smul_def, hb]

private lemma S4_card : S4.card = 3 := by
  have h01 : (0 : ℂ) ≠ 1 := by norm_num
  have h03 : (0 : ℂ) ≠ 3 := by norm_num
  have h13 : (1 : ℂ) ≠ 3 := by norm_num
  simp [S4, h01, h03, h13]

private lemma C_nat_cast (n : ℕ) : HahnSeries.C (n : ℂ) = (n : TropField) := map_natCast _ n

private lemma part1d :
    Nat.card (CurveAut S4) = 4 ∧
    Nat.card (TropAut S4) = 24 ∧
    (¬ ∃ φ : TropAut S4 →* CurveAut S4, Function.Injective φ) ∧
    (∃ f : TropAut S4,
      (∀ r : ℝ, 0 < r →
        (∀ h0 : r • rayVec S4 (some ⟨0, by simp [S4]⟩) ∈ tropCurve S4,
          (f.1 ⟨r • rayVec S4 (some ⟨0, by simp [S4]⟩), h0⟩).1 =
            r • rayVec S4 (some ⟨1, by simp [S4]⟩)) ∧
        (∀ h1 : r • rayVec S4 (some ⟨1, by simp [S4]⟩) ∈ tropCurve S4,
          (f.1 ⟨r • rayVec S4 (some ⟨1, by simp [S4]⟩), h1⟩).1 =
            r • rayVec S4 (some ⟨0, by simp [S4]⟩)) ∧
        (∀ h3 : r • rayVec S4 (some ⟨3, by simp [S4]⟩) ∈ tropCurve S4,
          (f.1 ⟨r • rayVec S4 (some ⟨3, by simp [S4]⟩), h3⟩).1 =
            r • rayVec S4 (some ⟨3, by simp [S4]⟩)) ∧
        (∀ hi : r • rayVec S4 none ∈ tropCurve S4,
          (f.1 ⟨r • rayVec S4 none, hi⟩).1 = r • rayVec S4 none)) ∧
      ¬ ∃ g : CurveAut S4, CompatAut S4 g f) := by
  have hS4_card : S4.card = 3 := S4_card
  have hS4_ge2 : 2 ≤ S4.card := by omega
  have hS4_ne : S4.Nonempty := Finset.card_pos.mp (by omega)
  let p0 : Option S4 := some ⟨0, by simp [S4]⟩
  let p1 : Option S4 := some ⟨1, by simp [S4]⟩
  let p3 : Option S4 := some ⟨3, by simp [S4]⟩
  let pi : Option S4 := none
  have hP0 : punctureMap S4 p0 = affinePt 0 := by simp [punctureMap, p0]
  have hP1 : punctureMap S4 p1 = affinePt 1 := by simp [punctureMap, p1]
  have hP3 : punctureMap S4 p3 = affinePt 3 := by
    show affinePt (HahnSeries.C 3) = affinePt 3
    rw [map_ofNat]
  have hPi : punctureMap S4 pi = infPt := rfl
  have hall : ∀ i : Option S4, i = p0 ∨ i = p1 ∨ i = p3 ∨ i = pi := by
    intro i
    cases i with
    | none => right; right; right; rfl
    | some s =>
      have hs := s.2
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with h | h | h
      · left; exact congrArg some (Subtype.ext h)
      · right; left; exact congrArg some (Subtype.ext h)
      · right; right; left; exact congrArg some (Subtype.ext h)
  -- Helper to check membership in CurveAut S4 from action on the 4 punctures
  have mkCurveAut : ∀ (g : Matrix.ProjGenLinGroup (Fin 2) TropField) (σ : Equiv.Perm (Option S4)),
      g • punctureMap S4 p0 = punctureMap S4 (σ p0) →
      g • punctureMap S4 p1 = punctureMap S4 (σ p1) →
      g • punctureMap S4 p3 = punctureMap S4 (σ p3) →
      g • punctureMap S4 pi = punctureMap S4 (σ pi) →
      g ∈ CurveAut S4 := by
    intro g σ h0 h1 h3 hi
    have hact : ∀ i : Option S4, g • punctureMap S4 i = punctureMap S4 (σ i) := by
      intro i
      rcases hall i with rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h3
      · exact hi
    intro p
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨σ.symm j, ?_⟩
      have h := hact (σ.symm j)
      rw [Equiv.apply_symm_apply, hj] at h
      exact smul_left_cancel g h
    · rintro ⟨i, rfl⟩
      exact ⟨σ i, (hact i).symm⟩
  -- Nonzero constants in TropField (via C_injective from C)
  have hne_of_C : ∀ n : ℤ, n ≠ 0 → (n : TropField) ≠ 0 := by
    intro n hn h
    have h1 : (HahnSeries.C (n : ℂ) : TropField) = HahnSeries.C 0 := by
      simpa [map_intCast] using h
    have h2 : (n : ℂ) = 0 := HahnSeries.C_injective h1
    exact hn (Int.cast_eq_zero.mp h2)
  -- The 4 elements of the Klein four-group in CurveAut S4
  -- g0 = id
  let g0 : CurveAut S4 := 1
  -- gA = !![3, -3; 1, -3]: swaps 0 <-> 1 and 3 <-> inf
  let matA : Matrix (Fin 2) (Fin 2) TropField := !![3, -3; 1, -3]
  have hdetA : matA.det ≠ 0 := by
    have hval : matA.det = ((-6 : ℤ) : TropField) := by
      rw [Matrix.det_fin_two]; simp only [matA, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
    rw [hval]
    exact hne_of_C (-6) (by norm_num)
  let pglA : Matrix.ProjGenLinGroup (Fin 2) TropField :=
    Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero matA hdetA)
  let σA : Equiv.Perm (Option S4) := Equiv.swap p0 p1 * Equiv.swap p3 pi
  have h01 : p0 ≠ p1 := fun h => by
    have := congrArg Subtype.val (Option.some.inj h); norm_num at this
  have h03 : p0 ≠ p3 := fun h => by
    have := congrArg Subtype.val (Option.some.inj h); norm_num at this
  have h13 : p1 ≠ p3 := fun h => by
    have := congrArg Subtype.val (Option.some.inj h); norm_num at this
  have h0i : p0 ≠ pi := Option.some_ne_none _
  have h1i : p1 ≠ pi := Option.some_ne_none _
  have h3i : p3 ≠ pi := Option.some_ne_none _
  have hgA_mem : pglA ∈ CurveAut S4 := by
    refine mkCurveAut pglA σA ?_ ?_ ?_ ?_
    · have hσ : σA p0 = p1 := by
        simp [σA, Equiv.swap_apply_of_ne_of_ne h03 h0i]
      rw [hσ, hP0, hP1, PGL2_smul_affinePt_of_mat, mk_eq_affinePt_iff]
      refine ⟨?_, by simp [matA]⟩
      have hval : matA 1 0 * 0 + matA 1 1 = ((-3 : ℤ) : TropField) := by
        simp [matA]
      rw [hval]
      exact hne_of_C (-3) (by norm_num)
    · have hσ : σA p1 = p0 := by
        simp [σA, Equiv.swap_apply_of_ne_of_ne h13 h1i]
      rw [hσ, hP1, hP0, PGL2_smul_affinePt_of_mat, mk_eq_affinePt_iff]
      refine ⟨?_, by simp [matA]⟩
      have hval : matA 1 0 * 1 + matA 1 1 = ((-2 : ℤ) : TropField) := by
        simp only [matA, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one]; push_cast; ring
      rw [hval]
      exact hne_of_C (-2) (by norm_num)
    · have hσ : σA p3 = pi := by
        simp [σA, Equiv.swap_apply_of_ne_of_ne h0i.symm h1i.symm]
      rw [hσ, hP3, hPi, PGL2_smul_affinePt_of_mat, mk_eq_infPt_iff]
      simp [matA]
    · have hσ : σA pi = p3 := by
        simp [σA, Equiv.swap_apply_of_ne_of_ne h03.symm h13.symm]
      rw [hσ, hPi, hP3, PGL2_smul_infPt_of_mat, mk_eq_affinePt_iff]
      refine ⟨by simp [matA], by simp [matA]⟩
  let gA : CurveAut S4 := ⟨pglA, hgA_mem⟩
  -- gB = !![1, -3; 1, -1]: swaps 0 <-> 3 and 1 <-> inf
  let matB : Matrix (Fin 2) (Fin 2) TropField := !![1, -3; 1, -1]
  have hdetB : matB.det ≠ 0 := by
    have hval : matB.det = ((2 : ℤ) : TropField) := by
      rw [Matrix.det_fin_two]; simp only [matB, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
    rw [hval]
    exact hne_of_C 2 (by norm_num)
  let pglB : Matrix.ProjGenLinGroup (Fin 2) TropField :=
    Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero matB hdetB)
  let σB : Equiv.Perm (Option S4) := Equiv.swap p0 p3 * Equiv.swap p1 pi
  have hgB_mem : pglB ∈ CurveAut S4 := by
    refine mkCurveAut pglB σB ?_ ?_ ?_ ?_
    · have hσ : σB p0 = p3 := by
        simp [σB, Equiv.swap_apply_of_ne_of_ne h01 h0i]
      rw [hσ, hP0, hP3, PGL2_smul_affinePt_of_mat, mk_eq_affinePt_iff]
      refine ⟨?_, by simp [matB]; ring⟩
      have hval : matB 1 0 * 0 + matB 1 1 = ((-1 : ℤ) : TropField) := by
        simp [matB]
      rw [hval]
      exact hne_of_C (-1) (by norm_num)
    · have hσ : σB p1 = pi := by
        simp [σB, Equiv.swap_apply_of_ne_of_ne h0i.symm h3i.symm]
      rw [hσ, hP1, hPi, PGL2_smul_affinePt_of_mat, mk_eq_infPt_iff]
      simp [matB]
    · have hσ : σB p3 = p0 := by
        simp [σB, Equiv.swap_apply_of_ne_of_ne h13.symm h3i]
      rw [hσ, hP3, hP0, PGL2_smul_affinePt_of_mat, mk_eq_affinePt_iff]
      refine ⟨?_, by simp [matB]⟩
      have hval : matB 1 0 * 3 + matB 1 1 = ((2 : ℤ) : TropField) := by
        simp only [matB, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one]; push_cast; ring
      rw [hval]
      exact hne_of_C 2 (by norm_num)
    · have hσ : σB pi = p1 := by
        simp [σB, Equiv.swap_apply_of_ne_of_ne h01.symm h13]
      rw [hσ, hPi, hP1, PGL2_smul_infPt_of_mat, mk_eq_affinePt_iff]
      refine ⟨by simp [matB], by simp [matB]⟩
  let gB : CurveAut S4 := ⟨pglB, hgB_mem⟩
  -- gC = !![0, 3; 1, 0]: swaps 0 <-> inf and 1 <-> 3
  let matC : Matrix (Fin 2) (Fin 2) TropField := !![0, 3; 1, 0]
  have hdetC : matC.det ≠ 0 := by
    have hval : matC.det = ((-3 : ℤ) : TropField) := by
      rw [Matrix.det_fin_two]; simp only [matC, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
    rw [hval]
    exact hne_of_C (-3) (by norm_num)
  let pglC : Matrix.ProjGenLinGroup (Fin 2) TropField :=
    Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero matC hdetC)
  let σC : Equiv.Perm (Option S4) := Equiv.swap p0 pi * Equiv.swap p1 p3
  have hgC_mem : pglC ∈ CurveAut S4 := by
    refine mkCurveAut pglC σC ?_ ?_ ?_ ?_
    · have hσ : σC p0 = pi := by
        simp [σC, Equiv.swap_apply_of_ne_of_ne h01 h03]
      rw [hσ, hP0, hPi, PGL2_smul_affinePt_of_mat, mk_eq_infPt_iff]
      simp [matC]
    · have hσ : σC p1 = p3 := by
        simp [σC, Equiv.swap_apply_of_ne_of_ne h03.symm h3i]
      rw [hσ, hP1, hP3, PGL2_smul_affinePt_of_mat, mk_eq_affinePt_iff]
      refine ⟨by simp [matC], by simp [matC]⟩
    · have hσ : σC p3 = p1 := by
        simp [σC, Equiv.swap_apply_of_ne_of_ne h01.symm h1i]
      rw [hσ, hP3, hP1, PGL2_smul_affinePt_of_mat, mk_eq_affinePt_iff]
      refine ⟨?_, by simp [matC]⟩
      have hval : matC 1 0 * 3 + matC 1 1 = ((3 : ℤ) : TropField) := by
        simp [matC]
      rw [hval]
      exact hne_of_C 3 (by norm_num)
    · have hσ : σC pi = p0 := by
        simp [σC, Equiv.swap_apply_of_ne_of_ne h1i.symm h3i.symm]
      rw [hσ, hPi, hP0, PGL2_smul_infPt_of_mat, mk_eq_affinePt_iff]
      refine ⟨by simp [matC], by simp [matC]⟩
  let gC : CurveAut S4 := ⟨pglC, hgC_mem⟩
  -- Helper: any h in CurveAut S4 fixing infPt must be 1
  have hfix_inf_eq_one : ∀ h : CurveAut S4, h.1 • infPt = infPt → h = 1 := by
    intro h hinf
    rcases h with ⟨g, hg⟩
    induction g using Matrix.ProjGenLinGroup.induction_on with | mk M =>
    have hM10 : M.1 1 0 = 0 := by
      have h1 := hinf
      rw [infPt, Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff] at h1
      obtain ⟨u, hu⟩ := h1
      have h2 := congrFun hu 1
      change (u.1 * 0 : TropField) = (M.1.mulVec ![1, 0]) 1 at h2
      simp only [mul_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, add_zero] at h2
      exact h2.symm
    have hM11 : M.1 1 1 ≠ 0 := by
      intro h0
      have hdet : M.1.det ≠ 0 := M.det.ne_zero
      rw [Matrix.det_fin_two, hM10, h0] at hdet
      simp at hdet
    set a : TropField := M.1 0 0 / M.1 1 1
    set b : TropField := M.1 0 1 / M.1 1 1
    have haff : ∀ z : TropField,
        (Matrix.ProjGenLinGroup.mk M) • affinePt z = affinePt (a * z + b) := by
      intro z
      rw [affinePt, Projectivization.PGL.mk_smul_mk, affinePt, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (M.1 1 1) hM11, ?_⟩
      funext k
      fin_cases k
      · change M.1 1 1 * (a * z + b) = (M.1.mulVec ![z, 1]) 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_one, a, b]
        field_simp [hM11]
      · change M.1 1 1 * 1 = (M.1.mulVec ![z, 1]) 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, hM10, zero_mul, zero_add, mul_one]
    have hval_mem : ∀ z ∈ ({0, 1, 3} : Set TropField), a * z + b ∈ ({0, 1, 3} : Set TropField) := by
      intro z hz
      have hzp : affinePt z ∈ punctureSet S4 := by
        rcases hz with rfl | rfl | rfl
        · exact ⟨p0, hP0⟩
        · exact ⟨p1, hP1⟩
        · exact ⟨p3, hP3⟩
      have hgz := (hg _).mpr hzp
      rw [haff z] at hgz
      obtain ⟨j, hj⟩ := hgz
      rcases hall j with rfl | rfl | rfl | rfl
      · rw [hP0] at hj
        left
        have h := (mk_eq_affinePt_iff (z := a * z + b) (by intro h'; have := congrFun h' 1; simp at this)).mp hj
        simpa using h.2.symm
      · rw [hP1] at hj
        right; left
        have h := (mk_eq_affinePt_iff (z := a * z + b) (by intro h'; have := congrFun h' 1; simp at this)).mp hj
        simpa using h.2.symm
      · rw [hP3] at hj
        right; right
        have h := (mk_eq_affinePt_iff (z := a * z + b) (by intro h'; have := congrFun h' 1; simp at this)).mp hj
        simpa using h.2.symm
      · rw [hPi] at hj
        exfalso
        have h := (mk_eq_infPt_iff (by intro h'; have := congrFun h' 1; simp at this)).mp hj.symm
        exact one_ne_zero h
    have ha_ne : a ≠ 0 := by
      intro ha0
      have hdet : M.1.det ≠ 0 := M.det.ne_zero
      have hM00 : M.1 0 0 = 0 := (div_eq_zero_iff.mp ha0).resolve_right hM11
      rw [Matrix.det_fin_two, hM00, hM10] at hdet
      simp at hdet
    have h0m := hval_mem 0 (by simp)
    have h1m := hval_mem 1 (by simp)
    have h3m := hval_mem 3 (by simp)
    simp only [mul_zero, zero_add, mul_one, Set.mem_insert_iff, Set.mem_singleton_iff] at h0m h1m h3m
    have hba : a = 1 ∧ b = 0 := by
      have hc : ∀ (x y : ℤ), x ≠ y → (x : TropField) ≠ (y : TropField) := fun x y hxy h =>
        hne_of_C (x - y) (sub_ne_zero.mpr hxy) (by push_cast; exact sub_eq_zero.mpr h)
      rcases h0m with hb | hb | hb <;> rcases h1m with h1 | h1 | h1
      · exfalso; exact ha_ne (by linear_combination h1 - hb)
      · exact ⟨by linear_combination h1 - hb, hb⟩
      · exfalso
        have ha3 : a = 3 := by linear_combination h1 - hb
        rcases h3m with h3 | h3 | h3
        · exact hc 9 0 (by norm_num) (by push_cast; linear_combination h3 - 3 * ha3 - hb)
        · exact hc 9 1 (by norm_num) (by push_cast; linear_combination h3 - 3 * ha3 - hb)
        · exact hc 9 3 (by norm_num) (by push_cast; linear_combination h3 - 3 * ha3 - hb)
      · exfalso
        have ha_neg : a = -1 := by linear_combination h1 - hb
        rcases h3m with h3 | h3 | h3
        · exact hc (-2) 0 (by norm_num) (by push_cast; linear_combination h3 - 3 * ha_neg - hb)
        · exact hc (-2) 1 (by norm_num) (by push_cast; linear_combination h3 - 3 * ha_neg - hb)
        · exact hc (-2) 3 (by norm_num) (by push_cast; linear_combination h3 - 3 * ha_neg - hb)
      · exfalso; exact ha_ne (by linear_combination h1 - hb)
      · exfalso
        have ha2 : a = 2 := by linear_combination h1 - hb
        rcases h3m with h3 | h3 | h3
        · exact hc 7 0 (by norm_num) (by push_cast; linear_combination h3 - 3 * ha2 - hb)
        · exact hc 7 1 (by norm_num) (by push_cast; linear_combination h3 - 3 * ha2 - hb)
        · exact hc 7 3 (by norm_num) (by push_cast; linear_combination h3 - 3 * ha2 - hb)
      · exfalso
        have ha_neg3 : a = -3 := by linear_combination h1 - hb
        rcases h3m with h3 | h3 | h3
        · exact hc (-6) 0 (by norm_num) (by push_cast; linear_combination h3 - 3 * ha_neg3 - hb)
        · exact hc (-6) 1 (by norm_num) (by push_cast; linear_combination h3 - 3 * ha_neg3 - hb)
        · exact hc (-6) 3 (by norm_num) (by push_cast; linear_combination h3 - 3 * ha_neg3 - hb)
      · exfalso
        have ha_neg2 : a = -2 := by linear_combination h1 - hb
        rcases h3m with h3 | h3 | h3
        · exact hc (-3) 0 (by norm_num) (by push_cast; linear_combination h3 - 3 * ha_neg2 - hb)
        · exact hc (-3) 1 (by norm_num) (by push_cast; linear_combination h3 - 3 * ha_neg2 - hb)
        · exact hc (-3) 3 (by norm_num) (by push_cast; linear_combination h3 - 3 * ha_neg2 - hb)
      · exfalso; exact ha_ne (by linear_combination h1 - hb)
    apply Subtype.ext
    refine PGL2_eq_one_of_fix_three
      (p₁ := affinePt 0) (p₂ := affinePt 1) (p₃ := infPt)
      (by rw [← hP0, ← hP1]; exact fun h => h01 (punctureMap_injective S4 h))
      (by rw [← hP0, ← hPi]; exact fun h => h0i (punctureMap_injective S4 h))
      (by rw [← hP1, ← hPi]; exact fun h => h1i (punctureMap_injective S4 h))
      ?_ ?_ hinf
    · rw [haff, hba.1, hba.2]; simp
    · rw [haff, hba.1, hba.2]; simp
  -- Every element of CurveAut S4 is one of {g0, gA, gB, gC}
  have hmem_four : ∀ g : CurveAut S4, g = g0 ∨ g = gA ∨ g = gB ∨ g = gC := by
    intro g
    have hgi : g.1 • punctureMap S4 pi = punctureMap S4 (curveToPerm S4 g pi) :=
      curveToPerm_spec S4 g pi
    have hinv_inf : ∀ (v : CurveAut S4), v.1 • (g.1 • infPt) = infPt → g = v⁻¹ := by
      intro v hv
      have h1 : v * g = 1 := hfix_inf_eq_one (v * g) (by change (v.1 * g.1) • infPt = infPt; rw [mul_smul]; exact hv)
      exact eq_inv_of_mul_eq_one_right h1
    have hgA_inv : gA⁻¹ = gA := by
      apply curveToPerm_injective hS4_ge2
      have hA_sq : gA * gA = 1 := by
        refine hfix_inf_eq_one (gA * gA) ?_
        change (pglA * pglA) • infPt = infPt
        rw [mul_smul]
        have h1 : pglA • infPt = affinePt 3 := by
          rw [PGL2_smul_infPt_of_mat, mk_eq_affinePt_iff]; exact ⟨by simp [matA], by simp [matA]⟩
        rw [h1, PGL2_smul_affinePt_of_mat, mk_eq_infPt_iff]; simp [matA]
      exact congrArg (curveToPerm S4) (inv_eq_of_mul_eq_one_left hA_sq)
    have hgB_inv : gB⁻¹ = gB := by
      have hB_sq : gB * gB = 1 := by
        refine hfix_inf_eq_one (gB * gB) ?_
        change (pglB * pglB) • infPt = infPt
        rw [mul_smul]
        have h1 : pglB • infPt = affinePt 1 := by
          rw [PGL2_smul_infPt_of_mat, mk_eq_affinePt_iff]; exact ⟨by simp [matB], by simp [matB]⟩
        rw [h1, PGL2_smul_affinePt_of_mat, mk_eq_infPt_iff]; simp [matB]
      exact inv_eq_of_mul_eq_one_left hB_sq
    have hgC_inv : gC⁻¹ = gC := by
      have hC_sq : gC * gC = 1 := by
        refine hfix_inf_eq_one (gC * gC) ?_
        change (pglC * pglC) • infPt = infPt
        rw [mul_smul]
        have h1 : pglC • infPt = affinePt 0 := by
          rw [PGL2_smul_infPt_of_mat, mk_eq_affinePt_iff]; exact ⟨by simp [matC], by simp [matC]⟩
        rw [h1, PGL2_smul_affinePt_of_mat, mk_eq_infPt_iff]; simp [matC]
      exact inv_eq_of_mul_eq_one_left hC_sq
    rcases hall (curveToPerm S4 g pi) with h | h | h | h
    · rw [h, hPi, hP0] at hgi
      right; right; right
      rw [← hgC_inv]
      refine hinv_inf gC ?_
      rw [hgi]
      change pglC • affinePt 0 = infPt
      rw [PGL2_smul_affinePt_of_mat, mk_eq_infPt_iff]; simp [matC]
    · rw [h, hPi, hP1] at hgi
      right; right; left
      rw [← hgB_inv]
      refine hinv_inf gB ?_
      rw [hgi]
      change pglB • affinePt 1 = infPt
      rw [PGL2_smul_affinePt_of_mat, mk_eq_infPt_iff]; simp [matB]
    · rw [h, hPi, hP3] at hgi
      right; left
      rw [← hgA_inv]
      refine hinv_inf gA ?_
      rw [hgi]
      change pglA • affinePt 3 = infPt
      rw [PGL2_smul_affinePt_of_mat, mk_eq_infPt_iff]; simp [matA]
    · rw [h, hPi] at hgi
      left
      exact hfix_inf_eq_one g hgi
  -- Pairwise distinctness of g0, gA, gB, gC via image of infPt
  have himg_g0 : g0.1 • infPt = punctureMap S4 pi := by simp [g0, hPi]
  have himg_gA : gA.1 • infPt = punctureMap S4 p3 := by
    rw [hP3]; change pglA • infPt = affinePt 3
    rw [PGL2_smul_infPt_of_mat, mk_eq_affinePt_iff]; exact ⟨by simp [matA], by simp [matA]⟩
  have himg_gB : gB.1 • infPt = punctureMap S4 p1 := by
    rw [hP1]; change pglB • infPt = affinePt 1
    rw [PGL2_smul_infPt_of_mat, mk_eq_affinePt_iff]; exact ⟨by simp [matB], by simp [matB]⟩
  have himg_gC : gC.1 • infPt = punctureMap S4 p0 := by
    rw [hP0]; change pglC • infPt = affinePt 0
    rw [PGL2_smul_infPt_of_mat, mk_eq_affinePt_iff]; exact ⟨by simp [matC], by simp [matC]⟩
  have himg_eq : ∀ k : Fin 4, (![g0, gA, gB, gC] k).1 • infPt =
      punctureMap S4 (![pi, p3, p1, p0] k) := by
    intro k
    fin_cases k
    · exact himg_g0
    · exact himg_gA
    · exact himg_gB
    · exact himg_gC
  have hp_inj : Function.Injective (![pi, p3, p1, p0] : Fin 4 → Option S4) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢
    all_goals first
      | rfl
      | exact (h3i hij.symm).elim | exact (h3i hij).elim
      | exact (h1i hij.symm).elim | exact (h1i hij).elim
      | exact (h0i hij.symm).elim | exact (h0i hij).elim
      | exact (h13 hij.symm).elim | exact (h13 hij).elim
      | exact (h03 hij.symm).elim | exact (h03 hij).elim
      | exact (h01 hij.symm).elim | exact (h01 hij).elim
  have he4_inj : Function.Injective ![g0, gA, gB, gC] := by
    intro i j hij
    have himg : (![g0, gA, gB, gC] i).1 • infPt = (![g0, gA, gB, gC] j).1 • infPt :=
      congrArg (fun g : CurveAut S4 => g.1 • infPt) hij
    rw [himg_eq i, himg_eq j] at himg
    exact hp_inj (punctureMap_injective S4 himg)
  let e4 : Fin 4 ≃ CurveAut S4 :=
    Equiv.ofBijective ![g0, gA, gB, gC] ⟨he4_inj, fun g => by
      rcases hmem_four g with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩⟩
  have hcard_curve : Nat.card (CurveAut S4) = 4 := by
    rw [← Nat.card_congr e4]
    simp
  have hcard_trop : Nat.card (TropAut S4) = 24 := by
    rw [Nat.card_congr (tropAutEquivPerm S4 hS4_ge2).toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_option, Fintype.card_coe, hS4_card]
    decide
  have hno_inj : ¬ ∃ φ : TropAut S4 →* CurveAut S4, Function.Injective φ := by
    rintro ⟨φ, hφ⟩
    haveI : Finite (CurveAut S4) := Finite.of_equiv (Fin 4) e4
    have hle := Nat.card_le_card_of_injective φ hφ
    omega
  -- Explicit non-liftable ray transposition swapping p0 <-> p1
  let f01 : TropAut S4 := permToTropAut S4 hS4_ne (Equiv.swap p0 p1)
  refine ⟨hcard_curve, hcard_trop, hno_inj, f01, ?_, ?_⟩
  · intro r hr
    refine ⟨fun h0 => ?_, fun h1 => ?_, fun h3 => ?_, fun hi => ?_⟩
    · rw [permToTropAut_apply_smul hS4_ne _ p0 hr.le h0]; simp [p0, p1]
    · rw [permToTropAut_apply_smul hS4_ne _ p1 hr.le h1]; simp [p0, p1]
    · rw [permToTropAut_apply_smul hS4_ne _ p3 hr.le h3]
      simp [Equiv.swap_apply_of_ne_of_ne h03.symm h13.symm, p3]
    · rw [permToTropAut_apply_smul hS4_ne _ pi hr.le hi]
      simp [Equiv.swap_apply_of_ne_of_ne h0i.symm h1i.symm, pi]
  · rintro ⟨g, hg⟩
    have hg_inf : g.1 • infPt = infPt := by
      have := (hg pi pi).mpr fun r hr hu => by
        rw [permToTropAut_apply_smul hS4_ne _ pi hr.le hu]
        simp [Equiv.swap_apply_of_ne_of_ne h0i.symm h1i.symm]
      simpa [hPi] using this
    have hg1 : g = 1 := hfix_inf_eq_one g hg_inf
    have hg01 : g.1 • punctureMap S4 p0 = punctureMap S4 p1 :=
      (hg p0 p1).mpr fun r hr hu => by
        rw [permToTropAut_apply_smul hS4_ne _ p0 hr.le hu]; simp
    rw [hg1] at hg01
    simp only [OneMemClass.coe_one, one_smul] at hg01
    exact h01 (punctureMap_injective S4 hg01)

private lemma desc3_lt_factorial : ∀ n : ℕ, 5 ≤ n → n * (n - 1) * (n - 2) < n.factorial
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by decide
  | n + 6, _ => by
    have ih := desc3_lt_factorial (n + 5) (by omega)
    rw [Nat.factorial_succ]
    have h1 : (n + 6) * (n + 5) * (n + 4) ≤ (n + 6) * ((n + 5) * (n + 4) * (n + 3)) := by
      have : n + 4 ≤ (n + 4) * (n + 3) := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith
    have h2 : (n + 6) * ((n + 5) * (n + 4) * (n + 3)) < (n + 6) * (n + 5).factorial :=
      Nat.mul_lt_mul_of_pos_left (by simpa using ih) (by omega)
    have h3 : (n + 6) * (n + 6 - 1) * (n + 6 - 2) = (n + 6) * (n + 5) * (n + 4) := rfl
    linarith

private lemma part1e (S : Finset ℂ) (hcard : 4 ≤ S.card) :
    Nat.card (CurveAut S) ≤ (S.card + 1) * S.card * (S.card - 1) ∧
    (S.card + 1) * S.card * (S.card - 1) < Nat.card (TropAut S) ∧
    ¬ ∃ φ : TropAut S →* CurveAut S, Function.Injective φ := by
  have hge2 : 2 ≤ S.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  let t : Fin 3 ↪ Option S :=
    ⟨![some ⟨a, ha⟩, some ⟨b, hb⟩, none], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact hab hij
      · exact hab hij.symm⟩
  let eval3 : CurveAut S → (Fin 3 ↪ Option S) :=
    fun g => ⟨fun k => curveToPerm S g (t k), (curveToPerm S g).injective.comp t.injective⟩
  have heval3_inj : Function.Injective eval3 := by
    intro g₁ g₂ h
    have hact : ∀ k : Fin 3, (g₂⁻¹ * g₁).1 • punctureMap S (t k) = punctureMap S (t k) := by
      intro k
      have hk : curveToPerm S g₁ (t k) = curveToPerm S g₂ (t k) := congrFun (congrArg DFunLike.coe h) k
      change (g₂.1⁻¹ * g₁.1) • punctureMap S (t k) = punctureMap S (t k)
      rw [mul_smul, curveToPerm_spec S g₁ (t k), hk, ← curveToPerm_spec S g₂ (t k), inv_smul_smul]
    have heq1 : (g₂⁻¹ * g₁).1 = 1 := PGL2_eq_one_of_fix_three
      (fun heq => by have := t.injective (punctureMap_injective S heq); simp at this)
      (fun heq => by have := t.injective (punctureMap_injective S heq); simp at this)
      (fun heq => by have := t.injective (punctureMap_injective S heq); simp at this)
      (hact 0) (hact 1) (hact 2)
    have : g₂⁻¹ * g₁ = 1 := Subtype.ext heq1
    exact (eq_of_inv_mul_eq_one this).symm
  haveI : Finite (CurveAut S) := Finite.of_injective eval3 heval3_inj
  have hbound : Nat.card (CurveAut S) ≤ (S.card + 1) * S.card * (S.card - 1) := by
    have hle := Nat.card_le_card_of_injective eval3 heval3_inj
    have hcard_emb : Nat.card (Fin 3 ↪ Option S) = (S.card + 1).descFactorial 3 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin,
        Fintype.card_option, Fintype.card_coe]
    have hdesc : (S.card + 1).descFactorial 3 = (S.card + 1) * S.card * (S.card - 1) := by
      have h1 : S.card + 1 - 1 = S.card := by omega
      have h2 : S.card + 1 - 2 = S.card - 1 := by omega
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero, h1, h2]
      ring
    omega
  have hcard_trop : Nat.card (TropAut S) = (S.card + 1).factorial := by
    rw [Nat.card_congr (tropAutEquivPerm S hge2).toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_option, Fintype.card_coe]
  have hstrict : (S.card + 1) * S.card * (S.card - 1) < Nat.card (TropAut S) := by
    rw [hcard_trop]
    have h5 := desc3_lt_factorial (S.card + 1) (by omega)
    simpa [Nat.add_sub_cancel] using h5
  refine ⟨hbound, hstrict, ?_⟩
  rintro ⟨φ, hφ⟩
  have hle := Nat.card_le_card_of_injective φ hφ
  omega

private lemma part1f : ¬ ∃ φ : CurveAut S1 →* TropAut S1, Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  -- Construct an element of order 3 in CurveAut S1 using a primitive cube root of unity in C
  let ω : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩
  have hω3 : ω ^ 3 = 1 := by
    apply Complex.ext
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
        Complex.one_re, ω]
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
        Complex.one_im, ω]
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hcube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
        calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
          _ = 3 * Real.sqrt 3 := by rw [hsq]
      ring_nf
      rw [hcube]
      ring
  have hω_ne1 : ω ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp [ω, Complex.one_re] at hre
    linarith
  have hω_ne0 : ω ≠ 0 := by
    intro h
    have := hω3
    rw [h] at this
    simp at this
  let matW : Matrix (Fin 2) (Fin 2) TropField := !![HahnSeries.C ω, 0; 0, 1]
  have hdetW : matW.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [matW, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
    intro h
    exact hω_ne0 (HahnSeries.C_injective (h.trans (map_zero HahnSeries.C).symm))
  let M : GL (Fin 2) TropField := Matrix.GeneralLinearGroup.mkOfDetNeZero matW hdetW
  let g0 : Matrix.ProjGenLinGroup (Fin 2) TropField := Matrix.ProjGenLinGroup.mk M
  have hg0_fix_inf : g0 • infPt = infPt := by
    rw [PGL2_smul_infPt_of_mat, mk_eq_infPt_iff]; simp [matW]
  have hg0_fix_zero : g0 • affinePt 0 = affinePt 0 := by
    rw [PGL2_smul_affinePt_of_mat, mk_eq_affinePt_iff]; simp [matW]
  have hg0_mem : g0 ∈ CurveAut S1 := by
    have hall : ∀ p ∈ punctureSet S1, p = infPt ∨ p = affinePt 0 := by
      rintro p ⟨i, rfl⟩
      cases i with
      | none => left; rfl
      | some s =>
        right
        have hs : s.1 = 0 := Finset.mem_singleton.mp s.2
        simp [punctureMap, hs]
    intro p
    constructor
    · intro hp
      rcases hall _ hp with h | h
      · have : p = infPt := smul_left_cancel g0 (h.trans hg0_fix_inf.symm)
        rw [this]; exact ⟨none, rfl⟩
      · have : p = affinePt 0 := smul_left_cancel g0 (h.trans hg0_fix_zero.symm)
        rw [this]; exact ⟨some ⟨0, by simp [S1]⟩, by simp [punctureMap]⟩
    · intro hp
      rcases hall _ hp with rfl | rfl
      · rw [hg0_fix_inf]; exact ⟨none, rfl⟩
      · rw [hg0_fix_zero]; exact ⟨some ⟨0, by simp [S1]⟩, by simp [punctureMap]⟩
  let g : CurveAut S1 := ⟨g0, hg0_mem⟩
  have hg_ne1 : g ≠ 1 := by
    intro h
    have h1 : g0 = 1 := congrArg Subtype.val h
    rw [Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at h1
    obtain ⟨u, hu⟩ := h1
    have h00 := congrFun (congrFun hu 0) 0
    have h11 := congrFun (congrFun hu 1) 1
    change u = matW 0 0 at h00
    change u = matW 1 1 at h11
    have hCw : HahnSeries.C ω = (1 : TropField) := by
      have := h00.symm.trans h11
      simpa [matW] using this
    exact hω_ne1 (HahnSeries.C_injective (hCw.trans (map_one HahnSeries.C).symm))
  have hg_pow3 : g ^ 3 = 1 := by
    apply Subtype.ext
    change g0 ^ 3 = 1
    rw [← map_pow]
    have hM3 : M ^ 3 = 1 := by
      apply Matrix.GeneralLinearGroup.ext
      have hC3 : (HahnSeries.C ω : TropField) ^ 3 = 1 := by rw [← map_pow, hω3, map_one]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [pow_succ, M, matW, Matrix.mul_apply, Fin.sum_univ_two]
      simpa [pow_succ, pow_zero] using hC3
    rw [hM3, map_one]
  -- Show f = φ g in TropAut S1 cannot satisfy f ≠ 1 and f ^ 3 = 1
  set f : TropAut S1 := φ g
  have hf_ne1 : f ≠ 1 := fun h => hg_ne1 (hφ (h.trans (map_one φ).symm))
  have hf_pow3 : f ^ 3 = 1 := by rw [← map_pow, hg_pow3, map_one]
  let s0 : S1 := ⟨0, by simp [S1]⟩
  have hS1_ne : S1.Nonempty := ⟨0, by simp [S1]⟩
  have hall_mem : ∀ w : S1 → ℝ, w ∈ tropCurve S1 := by
    intro w
    rw [tropCurve_eq_starFan]
    by_cases h : 0 ≤ w s0
    · refine ⟨some s0, w s0, h, ?_⟩
      ext s
      have hs : s = s0 := Subtype.ext (Finset.mem_singleton.mp s.2)
      subst hs; simp [rayVec]
    · push Not at h
      refine ⟨none, -w s0, by linarith, ?_⟩
      ext s
      have hs : s = s0 := Subtype.ext (Finset.mem_singleton.mp s.2)
      subst hs; simp [rayVec]
  have htropDist_S1 : ∀ u v : S1 → ℝ, tropDist S1 u v = |u s0 - v s0| := by
    intro u v
    have hnorm : ∀ w : S1 → ℝ, ‖w‖ = |w s0| := by
      intro w
      rw [Pi.norm_def]
      have huniv : (Finset.univ : Finset S1) = {s0} := by
        ext s
        have hs : s = s0 := Subtype.ext (Finset.mem_singleton.mp s.2)
        simp [hs]
      rw [huniv, Finset.sup_singleton]
      exact Real.norm_eq_abs _
    unfold tropDist
    by_cases hsr : sameRay u v
    · rw [if_pos hsr, hnorm u, hnorm v]
      rcases hsr with ⟨t, ht, h | h⟩
      · have hu : u s0 = t * v s0 := by simpa using congrFun h s0
        rw [hu, abs_mul, abs_of_nonneg ht]
        rcases le_total 0 (v s0) with hv | hv
        · rw [abs_of_nonneg hv]
        · rw [abs_of_nonpos hv]
          have : |t * (-v s0) - (-v s0)| = |-(t * v s0 - v s0)| := by ring_nf
          rw [this, abs_neg]
      · have hv : v s0 = t * u s0 := by simpa using congrFun h s0
        rw [hv, abs_mul, abs_of_nonneg ht]
        rcases le_total 0 (u s0) with hu | hu
        · rw [abs_of_nonneg hu]
        · rw [abs_of_nonpos hu]
          have : |-u s0 - t * (-u s0)| = |-(u s0 - t * u s0)| := by ring_nf
          rw [this, abs_neg]
    · rw [if_neg hsr, hnorm u, hnorm v]
      have hopp : (0 < u s0 ∧ v s0 < 0) ∨ (u s0 < 0 ∧ 0 < v s0) := by
        by_contra h
        push Not at h
        apply hsr
        by_cases hu : 0 ≤ u s0
        · by_cases hv : 0 ≤ v s0
          · rcases eq_or_lt_of_le hv with hv0 | hvp
            · exact ⟨0, le_refl 0, Or.inr (by ext s; have hs : s = s0 := Subtype.ext (Finset.mem_singleton.mp s.2); subst hs; simp [← hv0])⟩
            · exact ⟨u s0 / v s0, div_nonneg hu hvp.le, Or.inl (by
                ext s; have hs : s = s0 := Subtype.ext (Finset.mem_singleton.mp s.2)
                subst hs; simp [div_mul_cancel₀ _ hvp.ne'])⟩
          · push Not at hv
            rcases eq_or_lt_of_le hu with hu0 | hup
            · exact ⟨0, le_refl 0, Or.inl (by ext s; have hs : s = s0 := Subtype.ext (Finset.mem_singleton.mp s.2); subst hs; simp [← hu0])⟩
            · linarith [h.1 hup]
        · push Not at hu
          have hv : v s0 ≤ 0 := h.2 hu
          rcases eq_or_lt_of_le hv with hv0 | hvn
          · exact ⟨0, le_refl 0, Or.inr (by ext s; have hs : s = s0 := Subtype.ext (Finset.mem_singleton.mp s.2); subst hs; simp [hv0])⟩
          · exact ⟨u s0 / v s0, div_nonneg_of_nonpos hu.le hvn.le, Or.inl (by
              ext s; have hs : s = s0 := Subtype.ext (Finset.mem_singleton.mp s.2)
              subst hs; simp [div_mul_cancel₀ _ hvn.ne])⟩
      rcases hopp with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [abs_of_pos hu, abs_of_neg hv, abs_of_pos (by linarith)]; ring
      · rw [abs_of_neg hu, abs_of_pos hv, abs_of_neg (by linarith)]; ring
  let h : ℝ → ℝ := fun x => (f.1 ⟨fun _ => x, hall_mem _⟩).1 s0
  have hh_iso : ∀ x y : ℝ, |h x - h y| = |x - y| := by
    intro x y
    have hd := f.2.2.2 ⟨fun _ => x, hall_mem _⟩ ⟨fun _ => y, hall_mem _⟩
    rw [htropDist_S1, htropDist_S1] at hd
    exact hd
  set a : ℝ := h 0
  set d : ℝ := h 1 - h 0
  have hd_sq : d ^ 2 = 1 := by
    have h1 := hh_iso 1 0
    simp only [sub_zero, abs_one] at h1
    have := congrArg (fun t : ℝ => t ^ 2) h1
    simpa [d, sq_abs] using this
  have hh_affine : ∀ x : ℝ, h x = a + d * x := by
    intro x
    have h0 : (h x - a) ^ 2 = x ^ 2 := by
      have := congrArg (fun t : ℝ => t ^ 2) (hh_iso x 0)
      simpa [a, sq_abs] using this
    have h1 : (h x - a - d) ^ 2 = (x - 1) ^ 2 := by
      have := congrArg (fun t : ℝ => t ^ 2) (hh_iso x 1)
      have hsub : h x - h 1 = h x - a - d := by simp [a, d]
      rw [hsub] at this
      simpa [sq_abs] using this
    have hlin : 2 * d * (h x - a) = 2 * x := by nlinarith
    have hmul : d * (2 * d * (h x - a)) = d * (2 * x) := congrArg (d * ·) hlin
    nlinarith
  have hh3 : ∀ x : ℝ, h (h (h x)) = x := by
    intro x
    have hpt : ∀ u : { w : S1 → ℝ // w ∈ tropCurve S1 }, (f.1 u).1 = fun _ => h (u.1 s0) := by
      intro u
      ext s
      have hs : s = s0 := Subtype.ext (Finset.mem_singleton.mp s.2)
      subst hs
      have hu : u = ⟨fun _ => u.1 s0, hall_mem _⟩ := by
        apply Subtype.ext; ext s'
        have hs' : s' = s0 := Subtype.ext (Finset.mem_singleton.mp s'.2)
        subst hs'; rfl
      conv_lhs => rw [hu]
    have hf3 : (f ^ 3).1 ⟨fun _ => x, hall_mem _⟩ = ⟨fun _ => x, hall_mem _⟩ := by
      rw [hf_pow3]; rfl
    have hx := congrFun (congrArg Subtype.val hf3) s0
    have hstep : ((f ^ 3).1 ⟨fun _ => x, hall_mem _⟩).1 =
        (f.1 (f.1 (f.1 ⟨fun _ => x, hall_mem _⟩))).1 := by
      simp [pow_succ]
    rw [hstep, hpt, hpt, hpt] at hx
    exact hx
  rcases eq_or_eq_neg_of_sq_eq_sq d 1 (by simpa using hd_sq) with hd1 | hdm1
  · have ha0 : a = 0 := by
      have h0 := hh3 0
      rw [hh_affine, hh_affine, hh_affine, hd1] at h0
      linarith
    apply hf_ne1
    apply Subtype.ext
    ext u s
    have hs : s = s0 := Subtype.ext (Finset.mem_singleton.mp s.2)
    subst hs
    have hu : u = ⟨fun _ => u.1 s0, hall_mem _⟩ := by
      apply Subtype.ext; ext s'
      have hs' : s' = s0 := Subtype.ext (Finset.mem_singleton.mp s'.2)
      subst hs'; rfl
    change (f.1 u).1 s0 = u.1 s0
    conv_lhs => rw [hu]
    change h (u.1 s0) = u.1 s0
    rw [hh_affine, ha0, hd1]; ring
  · have h0 := hh3 0
    have h1 := hh3 1
    rw [hh_affine, hh_affine, hh_affine, hdm1] at h0 h1
    linarith

/-! ## Section 5: Metric Graphs, Tropical Jacobians, and Part 2 -/

private lemma metricGraphAut_vertexDeg {V E : Type} [DecidableEq V] [Fintype E]
    (Γ : MetricGraph V E) (g : MetricGraphAut Γ) (v : V) :
    vertexDeg Γ (g.1.1 v) = vertexDeg Γ v := by
  unfold vertexDeg
  refine Finset.card_bij (fun d _ => g.1.2.symm d) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    apply g.1.1.injective
    rw [← g.2.2.1, Equiv.apply_symm_apply, hd]
  · intro d₁ _ d₂ _ h
    exact g.1.2.symm.injective h
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    refine ⟨g.1.2 d, ?_, Equiv.symm_apply_apply _ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [g.2.2.1, hd]

private def negJacAut {V E : Type} [DecidableEq V] [Fintype E] (Γ : MetricGraph V E) :
    TropJacAut Γ :=
  ⟨{ toFun := fun c => -c
     invFun := fun c => -c
     map_add' := neg_add
     map_smul' := fun r c => by simp
     left_inv := neg_neg
     right_inv := neg_neg },
   fun c₁ c₂ => by
     change jacForm Γ (-c₁.1) (-c₂.1) = jacForm Γ c₁.1 c₂.1
     simp [jacForm]⟩

private lemma part2a (S : Finset ℂ) (hcard : 2 ≤ S.card) :
    Nonempty (TropAut S ≃* MetricGraphAut (starTree (Option S))) ∧
    Nat.card (TropJacAut (starTree (Option S))) = 1 ∧
    ¬ Function.Injective (torelliHom (starTree (Option S))) := by
  let α := Option S
  let T := starTree α
  have hcard_α : 3 ≤ Fintype.card α := by
    rw [Fintype.card_option, Fintype.card_coe]; omega
  -- Automorphisms of starTree α correspond bijectively to Perm α
  let permToStarAut : Equiv.Perm α →* MetricGraphAut T :=
    { toFun := fun σ =>
        ⟨(Equiv.optionCongr σ, Equiv.prodCongr σ (Equiv.refl Bool)),
          fun ⟨e, b⟩ => rfl,
          fun ⟨e, b⟩ => by cases b <;> rfl,
          fun _ => rfl,
          fun _ => rfl⟩
      map_one' := by
        apply Subtype.ext
        apply Prod.ext
        · apply Equiv.ext; intro v; cases v <;> rfl
        · apply Equiv.ext; rintro ⟨e, b⟩; rfl
      map_mul' := fun σ τ => by
        apply Subtype.ext
        apply Prod.ext
        · apply Equiv.ext; intro v; cases v <;> rfl
        · apply Equiv.ext; rintro ⟨e, b⟩; rfl }
  have hdeg_none : vertexDeg T none = Fintype.card α := by
    unfold vertexDeg
    have hfilt : (Finset.univ.filter fun d : α × Bool => dirSrc T d = none) =
        Finset.univ.image (fun a : α => (a, false)) := by
      ext ⟨a, b⟩
      cases b <;> simp [dirSrc, T, starTree]
    rw [hfilt, Finset.card_image_of_injective _ (fun a₁ a₂ h => by simpa using h), Finset.card_univ]
  have hdeg_some : ∀ a : α, vertexDeg T (some a) = 1 := by
    intro a
    unfold vertexDeg
    have hfilt : (Finset.univ.filter fun d : α × Bool => dirSrc T d = some a) = {(a, true)} := by
      ext ⟨a', b⟩
      cases b
      · simp [dirSrc, T, starTree]
      · simp [dirSrc, T, starTree]
    rw [hfilt, Finset.card_singleton]
  have hbij : Function.Bijective permToStarAut := by
    constructor
    · intro σ τ h
      apply Equiv.ext
      intro a
      have h1 := congrArg (fun g : MetricGraphAut T => g.1.1 (some a)) h
      exact Option.some.inj h1
    · intro g
      have hfix_none : g.1.1 none = none := by
        cases h : g.1.1 none with
        | none => rfl
        | some a =>
          have hd := metricGraphAut_vertexDeg T g none
          rw [h, hdeg_some a, hdeg_none] at hd
          omega
      have hsome : ∀ a : α, ∃ b : α, g.1.1 (some a) = some b := by
        intro a
        cases h : g.1.1 (some a) with
        | some b => exact ⟨b, rfl⟩
        | none =>
          exfalso
          have := g.1.1.injective (h.trans hfix_none.symm)
          exact Option.some_ne_none a this
      have hsome_inv : ∀ a : α, ∃ b : α, g.1.1.symm (some a) = some b := by
        intro a
        cases h : g.1.1.symm (some a) with
        | some b => exact ⟨b, rfl⟩
        | none =>
          exfalso
          have h1 := congrArg g.1.1 h
          rw [Equiv.apply_symm_apply, hfix_none] at h1
          exact Option.some_ne_none a h1
      let σ : Equiv.Perm α :=
        { toFun := fun a => Classical.choose (hsome a)
          invFun := fun a => Classical.choose (hsome_inv a)
          left_inv := fun a => Option.some.inj (by
            rw [← Classical.choose_spec (hsome_inv _), ← Classical.choose_spec (hsome a),
              Equiv.symm_apply_apply])
          right_inv := fun a => Option.some.inj (by
            rw [← Classical.choose_spec (hsome _), ← Classical.choose_spec (hsome_inv a),
              Equiv.apply_symm_apply]) }
      have hσ_spec : ∀ a : α, g.1.1 (some a) = some (σ a) := fun a =>
        Classical.choose_spec (hsome a)
      refine ⟨σ, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · apply Equiv.ext
        intro v
        cases v with
        | none => exact hfix_none.symm
        | some a => exact (hσ_spec a).symm
      · apply Equiv.ext
        rintro ⟨a, b⟩
        cases b with
        | true =>
          have hsrc := g.2.2.1 (a, true)
          simp only [dirSrc, T, starTree, ↓reduceIte, hσ_spec a] at hsrc
          rcases h : g.1.2 (a, true) with ⟨a', b'⟩
          rw [h] at hsrc
          cases b' with
          | false => simp at hsrc
          | true =>
            have ha' : a' = σ a := Option.some.inj hsrc
            rw [ha']
            rfl
        | false =>
          have htrue : g.1.2 (a, true) = (σ a, true) := by
            have hsrc := g.2.2.1 (a, true)
            simp only [dirSrc, T, starTree, ↓reduceIte, hσ_spec a] at hsrc
            rcases h : g.1.2 (a, true) with ⟨a', b'⟩
            rw [h] at hsrc
            cases b' with
            | false => simp at hsrc
            | true =>
              have ha' : a' = σ a := Option.some.inj hsrc
              rw [ha']
          have hfl := g.2.1 (a, true)
          simp only [flipDir, Bool.not_true, htrue] at hfl
          exact hfl.symm
  let eStar : Equiv.Perm α ≃* MetricGraphAut T := MulEquiv.ofBijective permToStarAut hbij
  have hH1_sub : Subsingleton (H1 T) := by
    refine ⟨fun c₁ c₂ => Subtype.ext ?_⟩
    have hzero : ∀ c : H1 T, c.1 = 0 := by
      intro c
      ext a
      have hc := congrFun (LinearMap.mem_ker.mp c.2) (some a)
      change (∑ d : α × Bool, if dirSrc T d = some a then -dirChain c.1 d else 0) = 0 at hc
      have hsingle : (∑ d : α × Bool, if dirSrc T d = some a then -dirChain c.1 d else 0) =
          -dirChain c.1 (a, true) := by
        rw [Finset.sum_eq_single (a, true)]
        · simp [dirSrc, T, starTree]
        · rintro ⟨a', b⟩ _ hne
          cases b with
          | false => simp [dirSrc, T, starTree]
          | true =>
            have ha' : a' ≠ a := fun h => hne (by rw [h])
            simp [dirSrc, T, starTree, ha']
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsingle] at hc
      simpa [dirChain] using hc
    rw [hzero c₁, hzero c₂]
  haveI : Subsingleton (H1 T) := hH1_sub
  haveI : Subsingleton (TropJacAut T) :=
    ⟨fun φ ψ => Subtype.ext (LinearEquiv.ext fun c => Subsingleton.elim _ _)⟩
  have hcard_jac : Nat.card (TropJacAut T) = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩
  have hnot_inj : ¬ Function.Injective (torelliHom T) := by
    intro hinj
    have hle := Nat.card_le_card_of_injective (torelliHom T) hinj
    rw [hcard_jac, ← Nat.card_congr eStar.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm] at hle
    have hfact : 6 ≤ (Fintype.card α).factorial := by
      have h3 : (3 : ℕ).factorial ≤ (Fintype.card α).factorial := Nat.factorial_le hcard_α
      exact le_trans (by decide) h3
    omega
  exact ⟨⟨(tropAutEquivPerm S hcard).trans eStar⟩, hcard_jac, hnot_inj⟩

private def loopTwoLeavesFlip12 : Equiv.Perm (Fin 3) :=
  { toFun := ![0, 2, 1]
    invFun := ![0, 2, 1]
    left_inv := fun x => by fin_cases x <;> rfl
    right_inv := fun x => by fin_cases x <;> rfl }

private def loopTwoLeavesSwapVert : Bool → Equiv.Perm (Fin 3)
  | false => 1
  | true => loopTwoLeavesFlip12

private def loopTwoLeavesSwapDir (bL bV : Bool) : Equiv.Perm (Fin 3 × Bool) :=
  { toFun := fun ⟨e, b⟩ =>
      match e with
      | ⟨0, _⟩ => (0, xor b bL)
      | ⟨1, _⟩ => (if bV then 2 else 1, b)
      | ⟨2, _⟩ => (if bV then 1 else 2, b)
    invFun := fun ⟨e, b⟩ =>
      match e with
      | ⟨0, _⟩ => (0, xor b bL)
      | ⟨1, _⟩ => (if bV then 2 else 1, b)
      | ⟨2, _⟩ => (if bV then 1 else 2, b)
    left_inv := fun ⟨e, b⟩ => by cases bL <;> cases bV <;> fin_cases e <;> cases b <;> rfl
    right_inv := fun ⟨e, b⟩ => by cases bL <;> cases bV <;> fin_cases e <;> cases b <;> rfl }

private def loopTwoLeavesMkAut : Bool × Bool → MetricGraphAut loopTwoLeaves :=
  fun ⟨bL, bV⟩ =>
    ⟨(loopTwoLeavesSwapVert bV, loopTwoLeavesSwapDir bL bV),
      fun ⟨e, b⟩ => by cases bL <;> cases bV <;> fin_cases e <;> cases b <;> rfl,
      fun ⟨e, b⟩ => by cases bL <;> cases bV <;> fin_cases e <;> cases b <;> rfl,
      fun _ => rfl,
      fun _ => rfl⟩

private lemma part2b_card_aut : Nat.card (MetricGraphAut loopTwoLeaves) = 4 := by
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
  have hbij : Function.Bijective loopTwoLeavesMkAut := by
    constructor
    · rintro ⟨bL₁, bV₁⟩ ⟨bL₂, bV₂⟩ h
      have hv : loopTwoLeavesSwapVert bV₁ 1 = loopTwoLeavesSwapVert bV₂ 1 :=
        congrArg (fun g : MetricGraphAut loopTwoLeaves => g.1.1 1) h
      have hd : loopTwoLeavesSwapDir bL₁ bV₁ (0, false) =
          loopTwoLeavesSwapDir bL₂ bV₂ (0, false) :=
        congrArg (fun g : MetricGraphAut loopTwoLeaves => g.1.2 (0, false)) h
      cases bL₁ <;> cases bL₂ <;> cases bV₁ <;> cases bV₂ <;>
        first | rfl | (simp [loopTwoLeavesSwapVert, loopTwoLeavesFlip12, loopTwoLeavesSwapDir] at hv hd)
    · intro g
      have hv0 : g.1.1 0 = 0 := by
        have hd := metricGraphAut_vertexDeg loopTwoLeaves g 0
        have h0 : vertexDeg loopTwoLeaves 0 = 4 := by decide
        have h1 : vertexDeg loopTwoLeaves 1 = 1 := by decide
        have h2 : vertexDeg loopTwoLeaves 2 = 1 := by decide
        rcases hfin3 (g.1.1 0) with hv | hv | hv
        · exact hv
        · rw [hv, h1, h0] at hd; omega
        · rw [hv, h2, h0] at hd; omega
      have hv1 : g.1.1 1 = 1 ∨ g.1.1 1 = 2 := by
        rcases hfin3 (g.1.1 1) with hv | hv | hv
        · exfalso; have := g.1.1.injective (hv.trans hv0.symm); simp at this
        · left; exact hv
        · right; exact hv
      have hd0 : (g.1.2 (0, false)).1 = 0 := by
        have hsrc := g.2.2.1 (0, false)
        have htgt := g.2.2.1 (0, true)
        have hfl := g.2.1 (0, false)
        simp only [flipDir, Bool.not_false] at hfl
        rw [hfl] at htgt
        simp only [dirSrc, loopTwoLeaves, hv0, Matrix.cons_val_zero, ↓reduceIte] at hsrc htgt
        rcases h : g.1.2 (0, false) with ⟨e, b⟩
        rw [h] at hsrc htgt
        fin_cases e
        · rfl
        · cases b <;> simp [dirSrc, loopTwoLeaves, hv0] at hsrc htgt
        · cases b <;> simp [dirSrc, loopTwoLeaves, hv0] at hsrc htgt
      let bL : Bool := (g.1.2 (0, false)).2
      let bV : Bool := decide (g.1.1 1 = 2)
      refine ⟨(bL, bV), ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · apply Equiv.ext
        intro v
        rcases hv1 with h1 | h1
        · have hv2 : g.1.1 2 = 2 := by
            rcases hfin3 (g.1.1 2) with h2 | h2 | h2
            · exfalso; have := g.1.1.injective (h2.trans hv0.symm); simp at this
            · exfalso; have := g.1.1.injective (h2.trans h1.symm); simp at this
            · exact h2
          fin_cases v <;> simp [loopTwoLeavesMkAut, loopTwoLeavesSwapVert, bV, h1, hv0, hv2]
        · have hv2 : g.1.1 2 = 1 := by
            rcases hfin3 (g.1.1 2) with h2 | h2 | h2
            · exfalso; have := g.1.1.injective (h2.trans hv0.symm); simp at this
            · exact h2
            · exfalso; have := g.1.1.injective (h2.trans h1.symm); simp at this
          fin_cases v <;>
            simp [loopTwoLeavesMkAut, loopTwoLeavesSwapVert, loopTwoLeavesFlip12, bV, h1, hv0, hv2]
      · apply Equiv.ext
        rintro ⟨e, b⟩
        have he1_true : g.1.2 (1, true) = (g.1.1 1, true) := by
          have hsrc := g.2.2.1 (1, true)
          simp only [dirSrc, loopTwoLeaves, ↓reduceIte, Matrix.cons_val_one,
            Matrix.cons_val_zero] at hsrc
          rcases h : g.1.2 (1, true) with ⟨e', b'⟩
          rw [h] at hsrc
          rcases hv1 with h1 | h1 <;> rw [h1] at hsrc
          · fin_cases e' <;> cases b' <;> simp [dirSrc, loopTwoLeaves] at hsrc
            simp [h, h1]
          · fin_cases e' <;> cases b' <;> simp [dirSrc, loopTwoLeaves] at hsrc
            simp [h, h1]
        have he2_true : g.1.2 (2, true) = (g.1.1 2, true) := by
          have hsrc := g.2.2.1 (2, true)
          simp only [dirSrc, loopTwoLeaves, ↓reduceIte, Matrix.cons_val] at hsrc
          rcases h : g.1.2 (2, true) with ⟨e', b'⟩
          rw [h] at hsrc
          have hv2 : g.1.1 2 = 1 ∨ g.1.1 2 = 2 := by
            rcases hfin3 (g.1.1 2) with h2 | h2 | h2
            · exfalso; have := g.1.1.injective (h2.trans hv0.symm); simp at this
            · left; exact h2
            · right; exact h2
          rcases hv2 with h2 | h2 <;> rw [h2] at hsrc
          · fin_cases e' <;> cases b' <;> simp [dirSrc, loopTwoLeaves] at hsrc
            simp [h, h2]
          · fin_cases e' <;> cases b' <;> simp [dirSrc, loopTwoLeaves] at hsrc
            simp [h, h2]
        have he1_false : g.1.2 (1, false) = (g.1.1 1, false) := by
          have hfl := g.2.1 (1, true)
          simp only [flipDir, Bool.not_true, he1_true] at hfl
          exact hfl
        have he2_false : g.1.2 (2, false) = (g.1.1 2, false) := by
          have hfl := g.2.1 (2, true)
          simp only [flipDir, Bool.not_true, he2_true] at hfl
          exact hfl
        have h0f : g.1.2 (0, false) = (0, bL) := Prod.ext hd0 rfl
        have h0t : g.1.2 (0, true) = (0, !bL) := by
          have hfl := g.2.1 (0, false)
          simp only [flipDir, Bool.not_false] at hfl
          rw [hfl, hd0]
        fin_cases e
        · cases b
          · cases hb : bL <;> simp [loopTwoLeavesMkAut, loopTwoLeavesSwapDir, h0f, hb]
          · cases hb : bL <;> simp [loopTwoLeavesMkAut, loopTwoLeavesSwapDir, h0t, hb]
        · rcases hv1 with h1 | h1
          · cases b <;> simp [loopTwoLeavesMkAut, loopTwoLeavesSwapDir, bV, h1, he1_false, he1_true]
          · cases b <;> simp [loopTwoLeavesMkAut, loopTwoLeavesSwapDir, bV, h1, he1_false, he1_true]
        · rcases hv1 with h1 | h1
          · have hv2 : g.1.1 2 = 2 := by
              rcases hfin3 (g.1.1 2) with h2 | h2 | h2
              · exfalso; have := g.1.1.injective (h2.trans hv0.symm); simp at this
              · exfalso; have := g.1.1.injective (h2.trans h1.symm); simp at this
              · exact h2
            cases b <;>
              simp [loopTwoLeavesMkAut, loopTwoLeavesSwapDir, bV, h1, hv2, he2_false, he2_true]
          · have hv2 : g.1.1 2 = 1 := by
              rcases hfin3 (g.1.1 2) with h2 | h2 | h2
              · exfalso; have := g.1.1.injective (h2.trans hv0.symm); simp at this
              · exact h2
              · exfalso; have := g.1.1.injective (h2.trans h1.symm); simp at this
            cases b <;>
              simp [loopTwoLeavesMkAut, loopTwoLeavesSwapDir, bV, h1, hv2, he2_false, he2_true]
  rw [← Nat.card_congr (Equiv.ofBijective loopTwoLeavesMkAut hbij), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_bool]

private lemma part2b :
    (∀ v, vertexDeg loopTwoLeaves v ≠ 2) ∧
    Nat.card (MetricGraphAut loopTwoLeaves) = 4 ∧
    Nat.card (TropJacAut loopTwoLeaves) = 2 ∧
    Function.Surjective (torelliHom loopTwoLeaves) ∧
    ¬ Function.Injective (torelliHom loopTwoLeaves) := by
  have hdeg : ∀ v : Fin 3, vertexDeg loopTwoLeaves v ≠ 2 := by
    intro v; fin_cases v <;> decide
  have hcard_aut : Nat.card (MetricGraphAut loopTwoLeaves) = 4 := part2b_card_aut
  -- Compute H1 loopTwoLeaves and TropJacAut loopTwoLeaves
  have hH1_mem : ∀ c : Fin 3 → ℤ, c ∈ H1 loopTwoLeaves ↔ c 1 = 0 ∧ c 2 = 0 := by
    intro c
    rw [H1, LinearMap.mem_ker]
    constructor
    · intro hc
      have h1 := congrFun hc 1
      have h2 := congrFun hc 2
      simp only [boundaryMap, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type,
        Fin.sum_univ_three, Fintype.sum_bool, dirSrc, loopTwoLeaves, dirChain,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
      simp at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      ext v
      fin_cases v <;>
        simp [boundaryMap, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool,
          dirSrc, loopTwoLeaves, dirChain, h1, h2]
  let gen : H1 loopTwoLeaves := ⟨![1, 0, 0], (hH1_mem _).mpr ⟨rfl, rfl⟩⟩
  have hgen_span : ∀ c : H1 loopTwoLeaves, c = c.1 0 • gen := by
    intro c
    have ⟨h1, h2⟩ := (hH1_mem c.1).mp c.2
    apply Subtype.ext
    ext e
    fin_cases e <;> simp [gen, h1, h2]
  have hjac_two : ∀ φ : TropJacAut loopTwoLeaves, φ = 1 ∨ φ = negJacAut loopTwoLeaves := by
    intro φ
    have hq := φ.2 gen gen
    have ⟨h1, h2⟩ := (hH1_mem (φ.1 gen).1).mp (φ.1 gen).2
    have hq_rhs : jacForm loopTwoLeaves gen.1 gen.1 = 1 := by
      simp [jacForm, loopTwoLeaves, gen, Fin.sum_univ_three]
    have hq_lhs : jacForm loopTwoLeaves (φ.1 gen).1 (φ.1 gen).1 =
        ((φ.1 gen).1 0 : ℝ) * ((φ.1 gen).1 0 : ℝ) := by
      unfold jacForm
      rw [Fin.sum_univ_three, h1, h2]
      change (1 : ℝ) * ((φ.1 gen).1 0 : ℝ) * ((φ.1 gen).1 0 : ℝ) +
        (1 : ℝ) * ((0 : ℤ) : ℝ) * ((0 : ℤ) : ℝ) + (1 : ℝ) * ((0 : ℤ) : ℝ) * ((0 : ℤ) : ℝ) = _
      simp
    rw [hq_lhs, hq_rhs] at hq
    have hsq : ((φ.1 gen).1 0 : ℝ) ^ 2 = 1 := by nlinarith
    rcases eq_or_eq_neg_of_sq_eq_sq ((φ.1 gen).1 0 : ℝ) 1 (by simpa using hsq) with hpos | hneg
    · left
      have hval : (φ.1 gen).1 0 = 1 := by exact_mod_cast hpos
      have hfg : φ.1 gen = gen := by
        calc φ.1 gen = (φ.1 gen).1 0 • gen := hgen_span (φ.1 gen)
          _ = (1 : ℤ) • gen := by rw [hval]
          _ = gen := one_smul _ _
      apply Subtype.ext
      apply LinearEquiv.ext
      intro c
      calc φ.1 c = φ.1 (c.1 0 • gen) := by rw [← hgen_span c]
        _ = c.1 0 • φ.1 gen := map_zsmul _ _ _
        _ = c.1 0 • gen := by rw [hfg]
        _ = c := (hgen_span c).symm
    · right
      have hval : (φ.1 gen).1 0 = -1 := by exact_mod_cast hneg
      have hfg : φ.1 gen = -gen := by
        calc φ.1 gen = (φ.1 gen).1 0 • gen := hgen_span (φ.1 gen)
          _ = (-1 : ℤ) • gen := by rw [hval]
          _ = -gen := neg_one_zsmul _
      apply Subtype.ext
      apply LinearEquiv.ext
      intro c
      calc φ.1 c = φ.1 (c.1 0 • gen) := by rw [← hgen_span c]
        _ = c.1 0 • φ.1 gen := map_zsmul _ _ _
        _ = c.1 0 • (-gen) := by rw [hfg]
        _ = -(c.1 0 • gen) := smul_neg _ _
        _ = -c := by rw [← hgen_span c]
  have hneg_ne1 : negJacAut loopTwoLeaves ≠ 1 := by
    intro h
    have h0 := congrArg (fun φ : TropJacAut loopTwoLeaves => (φ.1 gen).1 0) h
    change (-1 : ℤ) = 1 at h0
    omega
  let e2 : Fin 2 ≃ TropJacAut loopTwoLeaves :=
    Equiv.ofBijective ![1, negJacAut loopTwoLeaves] ⟨fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact hneg_ne1 hij.symm
      · exact hneg_ne1 hij,
      fun φ => by
        rcases hjac_two φ with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩⟩
  have hcard_jac : Nat.card (TropJacAut loopTwoLeaves) = 2 := by
    rw [← Nat.card_congr e2]; simp
  have hsurj : Function.Surjective (torelliHom loopTwoLeaves) := by
    intro φ
    rcases hjac_two φ with rfl | rfl
    · exact ⟨1, map_one _⟩
    · refine ⟨loopTwoLeavesMkAut (true, false), ?_⟩
      apply Subtype.ext
      ext c e
      have ⟨h1, h2⟩ := (hH1_mem c.1).mp c.2
      change dirChain c.1 ((loopTwoLeavesSwapDir true false).symm (e, false)) = -c.1 e
      fin_cases e <;> simp [loopTwoLeavesSwapDir, dirChain, h1, h2]
  have hnot_inj : ¬ Function.Injective (torelliHom loopTwoLeaves) := by
    intro hinj
    have : Finite (TropJacAut loopTwoLeaves) := Finite.of_equiv (Fin 2) e2
    have hle := Nat.card_le_card_of_injective (torelliHom loopTwoLeaves) hinj
    omega
  exact ⟨hdeg, hcard_aut, hcard_jac, hsurj, hnot_inj⟩

private lemma part2c :
    (∀ v, vertexDeg asymK4 v = 3) ∧
    Nat.card (MetricGraphAut asymK4) = 1 ∧
    2 ≤ Nat.card (TropJacAut asymK4) ∧
    ¬ Function.Surjective (torelliHom asymK4) := by
  have hdeg : ∀ v : Fin 4, vertexDeg asymK4 v = 3 := by
    intro v; fin_cases v <;> decide
  have hlen_inj : Function.Injective asymK4.len := by
    intro e₁ e₂ h
    fin_cases e₁ <;> fin_cases e₂ <;> simp [asymK4] at h ⊢ <;> norm_num at h
  have haut_sub : Subsingleton (MetricGraphAut asymK4) := by
    refine ⟨fun g₁ g₂ => ?_⟩
    have htriv : ∀ g : MetricGraphAut asymK4, g = 1 := by
      intro g
      have he_fix : ∀ d : Fin 6 × Bool, (g.1.2 d).1 = d.1 := fun d => hlen_inj (g.2.2.2.1 d)
      have hend : ∀ (e : Fin 6) (b : Bool),
          g.1.1 (dirSrc asymK4 (e, b)) = asymK4.src e ∨
          g.1.1 (dirSrc asymK4 (e, b)) = asymK4.tgt e := by
        intro e b
        have h := (g.2.2.1 (e, b)).symm
        have heq := he_fix (e, b)
        rcases hpair : g.1.2 (e, b) with ⟨e', b'⟩
        rw [hpair] at h heq
        dsimp at heq
        subst heq
        cases b'
        · left; exact h
        · right; exact h
      have hv_fix : ∀ v : Fin 4, g.1.1 v = v := by
        intro v
        fin_cases v
        · have h0 := hend 0 false
          have h1 := hend 1 false
          simp only [dirSrc, asymK4, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val] at h0 h1
          rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
            first | exact h0 | (rw [h0] at h1; simp at h1)
        · have h0 := hend 0 true
          have h3 := hend 3 false
          simp only [dirSrc, asymK4, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val] at h0 h3
          rcases h0 with h0 | h0 <;> rcases h3 with h3 | h3 <;>
            first | exact h0 | (rw [h0] at h3; simp at h3)
        · have h1 := hend 1 true
          have h3 := hend 3 true
          simp only [dirSrc, asymK4, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val] at h1 h3
          rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3 <;>
            first | exact h1 | (rw [h1] at h3; simp at h3)
        · have h2 := hend 2 true
          have h4 := hend 4 true
          simp only [dirSrc, asymK4, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val] at h2 h4
          rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4 <;>
            first | exact h2 | (rw [h2] at h4; simp at h4)
      apply Subtype.ext
      apply Prod.ext
      · apply Equiv.ext; intro v; exact hv_fix v
      · apply Equiv.ext
        rintro ⟨e, b⟩
        have hsrc := g.2.2.1 (e, b)
        rw [hv_fix] at hsrc
        have heq := he_fix (e, b)
        rcases hpair : g.1.2 (e, b) with ⟨e', b'⟩
        rw [hpair] at hsrc heq
        dsimp at heq
        have hb' : b' = b := by
          rw [heq] at hsrc
          fin_cases e <;> cases b <;> cases b' <;>
            simp [dirSrc, asymK4] at hsrc ⊢
        rw [heq, hb']
        rfl
    rw [htriv g₁, htriv g₂]
  haveI : Subsingleton (MetricGraphAut asymK4) := haut_sub
  have hcard_aut : Nat.card (MetricGraphAut asymK4) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩
  -- Nonzero triangle cycle c = ![1, -1, 0, 1, 0, 0] in H1 asymK4
  let tri : H1 asymK4 :=
    ⟨![1, -1, 0, 1, 0, 0], by
      rw [H1, LinearMap.mem_ker]
      ext v
      fin_cases v <;> decide⟩
  have hneg_ne1 : negJacAut asymK4 ≠ 1 := by
    intro h
    have h0 := congrArg (fun φ : TropJacAut asymK4 => (φ.1 tri).1 0) h
    change (-1 : ℤ) = 1 at h0
    omega
  -- Show TropJacAut asymK4 is finite (or directly prove 2 <= Nat.card using bounded integer coords)
  have hfin_jac : Finite (TropJacAut asymK4) := by
    -- Every φ in TropJacAut is uniquely determined by images of the 6 coordinate projections?
    -- Better: H1 asymK4 is generated by 3 explicit triangles, each of Q-norm <= 20, so finite!
    let t1 : H1 asymK4 := ⟨![1, -1, 0, 1, 0, 0], by rw [H1, LinearMap.mem_ker]; ext v; fin_cases v <;> decide⟩
    let t2 : H1 asymK4 := ⟨![1, 0, -1, 0, 1, 0], by rw [H1, LinearMap.mem_ker]; ext v; fin_cases v <;> decide⟩
    let t3 : H1 asymK4 := ⟨![0, 1, -1, 0, 0, 1], by rw [H1, LinearMap.mem_ker]; ext v; fin_cases v <;> decide⟩
    have hspan : ∀ c : H1 asymK4, c = c.1 3 • t1 + c.1 4 • t2 + c.1 5 • t3 := by
      intro c
      have hc := LinearMap.mem_ker.mp c.2
      have hv0 := congrFun hc 0
      have hv1 := congrFun hc 1
      have hv2 := congrFun hc 2
      have hv3 := congrFun hc 3
      simp only [boundaryMap, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type,
        Fin.sum_univ_six, Fintype.sum_bool, dirSrc, asymK4, dirChain,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hv0 hv1 hv2 hv3
      norm_num at hv0 hv1 hv2 hv3
      apply Subtype.ext
      ext e
      fin_cases e <;> simp [t1, t2, t3] <;> omega
    -- Bound on coordinates of any vector with jacForm <= 12
    have hcoord_bound : ∀ (c : H1 asymK4), jacForm asymK4 c.1 c.1 ≤ 12 →
        ∀ e : Fin 6, |c.1 e| ≤ 4 := by
      intro c hle e
      have hterm : (c.1 e : ℝ) ^ 2 ≤ jacForm asymK4 c.1 c.1 := by
        have hlen1 : ∀ e' : Fin 6, (1 : ℝ) ≤ asymK4.len e' := by
          intro e'; fin_cases e' <;> norm_num [asymK4]
        have hnonneg : ∀ e' : Fin 6, 0 ≤ asymK4.len e' * (c.1 e' : ℝ) * (c.1 e' : ℝ) := by
          intro e'
          rw [mul_assoc]
          exact mul_nonneg (asymK4.len_pos e').le (mul_self_nonneg _)
        have hsingle := Finset.single_le_sum (f := fun e' => asymK4.len e' * (c.1 e' : ℝ) * (c.1 e' : ℝ))
          (fun e' _ => hnonneg e') (Finset.mem_univ e)
        have h1 := hlen1 e
        calc (c.1 e : ℝ) ^ 2
            = 1 * ((c.1 e : ℝ) * (c.1 e : ℝ)) := by ring
          _ ≤ asymK4.len e * ((c.1 e : ℝ) * (c.1 e : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (mul_self_nonneg _)
          _ = asymK4.len e * (c.1 e : ℝ) * (c.1 e : ℝ) := by ring
          _ ≤ jacForm asymK4 c.1 c.1 := hsingle
      have hsq : (c.1 e : ℝ) ^ 2 ≤ 16 := by linarith
      have habs : |(c.1 e : ℝ)| ≤ 4 := by
        rw [abs_le]; constructor <;> nlinarith
      exact_mod_cast habs
    let B := { f : Fin 6 → ℤ // ∀ e, |f e| ≤ 4 }
    haveI : Finite B := by
      let emb : B → (Fin 6 → Fin 9) := fun f e => ⟨(f.1 e + 4).toNat, by
        have := abs_le.mp (f.2 e); omega⟩
      refine Finite.of_injective emb fun f₁ f₂ h => Subtype.ext (funext fun e => ?_)
      have he := congrArg Fin.val (congrFun h e)
      have h1 := abs_le.mp (f₁.2 e)
      have h2 := abs_le.mp (f₂.2 e)
      dsimp [emb] at he
      omega
    let toTrip : TropJacAut asymK4 → B × B × B := fun φ =>
      (⟨(φ.1 t1).1, hcoord_bound (φ.1 t1) (by
          rw [φ.2 t1 t1]; simp [jacForm, asymK4, t1, Fin.sum_univ_six]; norm_num)⟩,
       ⟨(φ.1 t2).1, hcoord_bound (φ.1 t2) (by
          rw [φ.2 t2 t2]; simp [jacForm, asymK4, t2, Fin.sum_univ_six]; norm_num)⟩,
       ⟨(φ.1 t3).1, hcoord_bound (φ.1 t3) (by
          rw [φ.2 t3 t3]; simp [jacForm, asymK4, t3, Fin.sum_univ_six]; norm_num)⟩)
    refine Finite.of_injective toTrip fun φ₁ φ₂ h => ?_
    have h1 : φ₁.1 t1 = φ₂.1 t1 := Subtype.ext (congrArg (fun x => x.1.1) h)
    have h2 : φ₁.1 t2 = φ₂.1 t2 := Subtype.ext (congrArg (fun x => x.2.1.1) h)
    have h3 : φ₁.1 t3 = φ₂.1 t3 := Subtype.ext (congrArg (fun x => x.2.2.1) h)
    apply Subtype.ext
    ext c e
    rw [hspan c, map_add, map_add, map_zsmul, map_zsmul, map_zsmul,
      map_add, map_add, map_zsmul, map_zsmul, map_zsmul, h1, h2, h3]
  haveI : Finite (TropJacAut asymK4) := hfin_jac
  have hcard_jac : 2 ≤ Nat.card (TropJacAut asymK4) := by
    let e2 : Fin 2 → TropJacAut asymK4 := ![1, negJacAut asymK4]
    have he2_inj : Function.Injective e2 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [e2] at hij ⊢
      · exact hneg_ne1 hij.symm
      · exact hneg_ne1 hij
    have hle := Nat.card_le_card_of_injective e2 he2_inj
    simpa using hle
  have hnot_surj : ¬ Function.Surjective (torelliHom asymK4) := by
    intro hsurj
    obtain ⟨g, hg⟩ := hsurj (negJacAut asymK4)
    have hg1 : g = 1 := Subsingleton.elim g 1
    rw [hg1, map_one] at hg
    exact hneg_ne1 hg.symm
  exact ⟨hdeg, hcard_aut, hcard_jac, hnot_surj⟩

private lemma part2d :
    (∀ v, vertexDeg thetaGraph v = 3) ∧
    Function.Bijective (torelliHom thetaGraph) ∧
    Nat.card (MetricGraphAut thetaGraph) = 12 := by
  have hdeg : ∀ v : Fin 2, vertexDeg thetaGraph v = 3 := by
    intro v; fin_cases v <;> decide
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
  -- Isomorphism (Equiv.Perm (Fin 2) x Equiv.Perm (Fin 3)) ->* MetricGraphAut thetaGraph
  let mkTheta : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3) → MetricGraphAut thetaGraph :=
    fun ⟨τ, σ⟩ =>
      ⟨(τ, Equiv.prodCongr σ (if τ 0 = 0 then 1 else Equiv.swap false true)),
        fun ⟨e, b⟩ => by cases b <;> split_ifs <;> rfl,
        fun ⟨e, b⟩ => by
          rcases hfin2 (τ 0) with h0 | h0
          · have h1 : τ 1 = 1 := by
              rcases hfin2 (τ 1) with h | h
              · exfalso; have := τ.injective (h.trans h0.symm); simp at this
              · exact h
            cases b <;> simp [dirSrc, thetaGraph, h0, h1]
          · have h1 : τ 1 = 0 := by
              rcases hfin2 (τ 1) with h | h
              · exact h
              · exfalso; have := τ.injective (h.trans h0.symm); simp at this
            cases b <;> simp [dirSrc, thetaGraph, h0, h1],
        fun _ => rfl,
        fun _ => rfl⟩
  have hbij_theta : Function.Bijective mkTheta := by
    constructor
    · rintro ⟨τ₁, σ₁⟩ ⟨τ₂, σ₂⟩ h
      have hτ : τ₁ = τ₂ := congrArg (fun g : MetricGraphAut thetaGraph => g.1.1) h
      have hσ : σ₁ = σ₂ := by
        apply Equiv.ext; intro e
        exact congrArg (fun g : MetricGraphAut thetaGraph => (g.1.2 (e, false)).1) h
      exact Prod.ext hτ hσ
    · intro g
      have hτ01 : g.1.1 0 = 0 ∨ g.1.1 0 = 1 := hfin2 (g.1.1 0)
      have hb_const : ∀ e : Fin 3, (g.1.2 (e, false)).2 = (g.1.1 0 != 0) := by
        intro e
        have hsrc := g.2.2.1 (e, false)
        simp only [dirSrc, thetaGraph, Bool.false_eq_true, ↓reduceIte] at hsrc
        rcases hτ01 with h0 | h0 <;> rw [h0] at hsrc ⊢
        · cases hb : (g.1.2 (e, false)).2 <;> simp [hb] at hsrc ⊢
        · cases hb : (g.1.2 (e, false)).2 <;> simp [hb] at hsrc ⊢
      have hb_const_t : ∀ e : Fin 3, (g.1.2 (e, true)).2 = !(g.1.1 0 != 0) := by
        intro e
        have hfl := g.2.1 (e, false)
        simp only [flipDir, Bool.not_false] at hfl
        rw [hfl, hb_const e]
      have he_eq : ∀ e : Fin 3, (g.1.2 (e, true)).1 = (g.1.2 (e, false)).1 := by
        intro e
        have hfl := g.2.1 (e, false)
        simp only [flipDir, Bool.not_false] at hfl
        rw [hfl]
      have he_inj : Function.Injective (fun e : Fin 3 => (g.1.2 (e, false)).1) := by
        intro e₁ e₂ h
        have hpair : g.1.2 (e₁, false) = g.1.2 (e₂, false) :=
          Prod.ext h (by rw [hb_const e₁, hb_const e₂])
        exact congrArg Prod.fst (g.1.2.injective hpair)
      let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective (fun e => (g.1.2 (e, false)).1)
        (Finite.injective_iff_bijective.mp he_inj)
      refine ⟨(g.1.1, σ), ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Equiv.ext
        rintro ⟨e, b⟩
        rcases hτ01 with h0 | h0
        · cases b
          · exact Prod.ext rfl (by simp [mkTheta, h0, hb_const e])
          · exact Prod.ext (he_eq e).symm (by simp [mkTheta, h0, hb_const_t e])
        · cases b
          · exact Prod.ext rfl (by simp [mkTheta, h0, hb_const e])
          · exact Prod.ext (he_eq e).symm (by simp [mkTheta, h0, hb_const_t e])
  have hcard_aut : Nat.card (MetricGraphAut thetaGraph) = 12 := by
    rw [← Nat.card_congr (Equiv.ofBijective mkTheta hbij_theta), Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
    decide
  -- Compute H1 thetaGraph = { c : Fin 3 -> Z | c 0 + c 1 + c 2 = 0 }
  have hH1_mem : ∀ c : Fin 3 → ℤ, c ∈ H1 thetaGraph ↔ c 0 + c 1 + c 2 = 0 := by
    intro c
    rw [H1, LinearMap.mem_ker]
    constructor
    · intro hc
      have h1 := congrFun hc 1
      simp only [boundaryMap, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type,
        Fin.sum_univ_three, Fintype.sum_bool, dirSrc, thetaGraph, dirChain] at h1
      norm_num at h1
      omega
    · intro hsum
      ext v
      fin_cases v <;>
        simp [boundaryMap, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool,
          dirSrc, thetaGraph, dirChain] <;> omega
  let b1 : H1 thetaGraph := ⟨![1, -1, 0], (hH1_mem _).mpr (by decide)⟩
  let b2 : H1 thetaGraph := ⟨![0, 1, -1], (hH1_mem _).mpr (by decide)⟩
  have hspan : ∀ c : H1 thetaGraph, c = c.1 0 • b1 + (-c.1 2) • b2 := by
    intro c
    have hsum := (hH1_mem c.1).mp c.2
    apply Subtype.ext
    ext e
    fin_cases e <;> simp [b1, b2] <;> omega
  -- Explicit formula for pushChain of mkTheta (τ, σ)
  have hpush_mkTheta : ∀ (τ : Equiv.Perm (Fin 2)) (σ : Equiv.Perm (Fin 3)) (c : H1 thetaGraph)
      (e : Fin 3),
      ((torelliHom thetaGraph (mkTheta (τ, σ))).1 c).1 e =
        if τ 0 = 0 then c.1 (σ.symm e) else -c.1 (σ.symm e) := by
    intro τ σ c e
    change dirChain c.1 ((mkTheta (τ, σ)).1.2.symm (e, false)) = _
    by_cases h0 : τ 0 = 0
    · simp [mkTheta, h0, dirChain, Equiv.Perm.one_def]
    · simp [mkTheta, h0, dirChain]
  -- Injectivity of torelliHom thetaGraph
  have hinj : Function.Injective (torelliHom thetaGraph) := by
    rw [injective_iff_map_eq_one]
    intro g hg
    obtain ⟨⟨τ, σ⟩, rfl⟩ := hbij_theta.2 g
    have h1 := fun e => congrArg (fun φ : TropJacAut thetaGraph => (φ.1 b1).1 e) hg
    have h2 := fun e => congrArg (fun φ : TropJacAut thetaGraph => (φ.1 b2).1 e) hg
    have hτ01 : τ 0 = 0 ∨ τ 0 = 1 := hfin2 (τ 0)
    have h10 := h1 0; have h11 := h1 1; have h12 := h1 2
    have h20 := h2 0; have h21 := h2 1; have h22 := h2 2
    rw [hpush_mkTheta] at h10 h11 h12 h20 h21 h22
    rcases hτ01 with hτ0 | hτ0
    · simp only [hτ0, ↓reduceIte] at h10 h11 h12 h20 h21 h22
      have hs0 : σ.symm 0 = 0 := by
        rcases hfin3 (σ.symm 0) with h | h | h <;> simp [b1, h] at h10 ⊢
      have hs1 : σ.symm 1 = 1 := by
        rcases hfin3 (σ.symm 1) with h | h | h <;> simp [b1, h] at h11 ⊢
      have hs2 : σ.symm 2 = 2 := by
        rcases hfin3 (σ.symm 2) with h | h | h
        · rw [h] at h12; simp [b1] at h12
        · rw [h] at h22; simp [b2] at h22
        · exact h
      have hτ1 : τ = 1 := by
        apply Equiv.ext; intro x; fin_cases x
        · exact hτ0
        · rcases hfin2 (τ 1) with h | h
          · exfalso; have := τ.injective (h.trans hτ0.symm); simp at this
          · exact h
      have hσ1 : σ = 1 := by
        have hsymm : σ.symm = 1 := by
          apply Equiv.ext; intro x; fin_cases x
          · exact hs0
          · exact hs1
          · exact hs2
        apply Equiv.ext; intro x
        have hx := congrArg (fun f : Equiv.Perm (Fin 3) => f (σ x)) hsymm
        simpa using hx.symm
      rw [hτ1, hσ1]
      apply Subtype.ext; apply Prod.ext
      · rfl
      · apply Equiv.ext; rintro ⟨e, b⟩; cases b <;> simp [mkTheta]
    · simp only [hτ0, one_ne_zero, ↓reduceIte] at h10 h11 h12 h20 h21 h22
      exfalso
      have hs0 : σ.symm 0 = 1 := by
        rcases hfin3 (σ.symm 0) with h | h | h <;> simp [b1, h] at h10 ⊢
      rw [hs0] at h20
      simp [b2] at h20
  -- Surjectivity of torelliHom thetaGraph
  have hsurj : Function.Surjective (torelliHom thetaGraph) := by
    intro φ
    -- Every root v in H1 with Q(v, v) = 2 is one of 6 vectors e_i - e_j
    have hroot : ∀ c : H1 thetaGraph, jacForm thetaGraph c.1 c.1 = 2 →
        ∃ i j : Fin 3, i ≠ j ∧ ∀ e : Fin 3, c.1 e = (if e = i then 1 else 0) - (if e = j then 1 else 0) := by
      intro c hq
      have hsum := (hH1_mem c.1).mp c.2
      simp only [jacForm, thetaGraph, Fin.sum_univ_three, one_mul] at hq
      have hqZ : c.1 0 * c.1 0 + c.1 1 * c.1 1 + c.1 2 * c.1 2 = 2 := by exact_mod_cast hq
      have hb0 : -1 ≤ c.1 0 ∧ c.1 0 ≤ 1 := by
        constructor <;> nlinarith [mul_self_nonneg (c.1 1), mul_self_nonneg (c.1 2)]
      have hb1 : -1 ≤ c.1 1 ∧ c.1 1 ≤ 1 := by
        constructor <;> nlinarith [mul_self_nonneg (c.1 0), mul_self_nonneg (c.1 2)]
      have hb2 : -1 ≤ c.1 2 ∧ c.1 2 ≤ 1 := by
        constructor <;> nlinarith [mul_self_nonneg (c.1 0), mul_self_nonneg (c.1 1)]
      have hc0 : c.1 0 = -1 ∨ c.1 0 = 0 ∨ c.1 0 = 1 := by omega
      have hc1 : c.1 1 = -1 ∨ c.1 1 = 0 ∨ c.1 1 = 1 := by omega
      have hc2 : c.1 2 = -1 ∨ c.1 2 = 0 ∨ c.1 2 = 1 := by omega
      rcases hc0 with h0 | h0 | h0 <;> rcases hc1 with h1 | h1 | h1 <;> rcases hc2 with h2 | h2 | h2
      all_goals try (rw [h0, h1, h2] at hsum hqZ; omega)
      · exact ⟨2, 0, by decide, fun e => by fin_cases e <;> simp [h0, h1, h2]⟩
      · exact ⟨1, 0, by decide, fun e => by fin_cases e <;> simp [h0, h1, h2]⟩
      · exact ⟨2, 1, by decide, fun e => by fin_cases e <;> simp [h0, h1, h2]⟩
      · exact ⟨1, 2, by decide, fun e => by fin_cases e <;> simp [h0, h1, h2]⟩
      · exact ⟨0, 1, by decide, fun e => by fin_cases e <;> simp [h0, h1, h2]⟩
      · exact ⟨0, 2, by decide, fun e => by fin_cases e <;> simp [h0, h1, h2]⟩
    have hq1 : jacForm thetaGraph (φ.1 b1).1 (φ.1 b1).1 = 2 := by
      rw [φ.2 b1 b1]; simp [jacForm, thetaGraph, b1, Fin.sum_univ_three]; norm_num
    have hq2 : jacForm thetaGraph (φ.1 b2).1 (φ.1 b2).1 = 2 := by
      rw [φ.2 b2 b2]; simp [jacForm, thetaGraph, b2, Fin.sum_univ_three]; norm_num
    have hq12 : jacForm thetaGraph (φ.1 b1).1 (φ.1 b2).1 = -1 := by
      rw [φ.2 b1 b2]; simp [jacForm, thetaGraph, b1, b2, Fin.sum_univ_three]
    obtain ⟨i₁, j₁, hij₁, hv₁⟩ := hroot (φ.1 b1) hq1
    obtain ⟨i₂, j₂, hij₂, hv₂⟩ := hroot (φ.1 b2) hq2
    have hdot : ∑ e : Fin 3, (φ.1 b1).1 e * (φ.1 b2).1 e = -1 := by
      simp only [jacForm, thetaGraph, one_mul] at hq12
      exact_mod_cast hq12
    -- Helper: from (τ, σ) matching φ on b1 and b2, deduce torelliHom (mkTheta (τ, σ)) = φ
    have finish : ∀ (τ : Equiv.Perm (Fin 2)) (σ : Equiv.Perm (Fin 3)),
        (∀ e : Fin 3, ((torelliHom thetaGraph (mkTheta (τ, σ))).1 b1).1 e = (φ.1 b1).1 e) →
        (∀ e : Fin 3, ((torelliHom thetaGraph (mkTheta (τ, σ))).1 b2).1 e = (φ.1 b2).1 e) →
        ∃ g, torelliHom thetaGraph g = φ := by
      intro τ σ hb1 hb2
      refine ⟨mkTheta (τ, σ), ?_⟩
      have h1 : (torelliHom thetaGraph (mkTheta (τ, σ))).1 b1 = φ.1 b1 := Subtype.ext (funext hb1)
      have h2 : (torelliHom thetaGraph (mkTheta (τ, σ))).1 b2 = φ.1 b2 := Subtype.ext (funext hb2)
      apply Subtype.ext
      ext c e
      rw [hspan c, map_add, map_zsmul, map_zsmul, map_add, map_zsmul, map_zsmul, h1, h2]
    have hrel : (i₂ = j₁ ∧ j₂ ≠ i₁) ∨ (j₂ = i₁ ∧ i₂ ≠ j₁) := by
      rcases hfin3 i₁ with rfl | rfl | rfl <;> rcases hfin3 j₁ with rfl | rfl | rfl <;>
        rcases hfin3 i₂ with rfl | rfl | rfl <;> rcases hfin3 j₂ with rfl | rfl | rfl
      all_goals try (exact (hij₁ rfl).elim)
      all_goals try (exact (hij₂ rfl).elim)
      all_goals simp only [Fin.sum_univ_three, hv₁, hv₂] at hdot
      all_goals first | (left; decide) | (right; decide) | (exfalso; revert hdot; decide)
    rcases hrel with ⟨hi₂, hj₂i₁⟩ | ⟨hj₂, hi₂j₁⟩
    · -- Case 1: φ b1 = e_{i₁} - e_{j₁}, φ b2 = e_{j₁} - e_{j₂} with i₁, j₁, j₂ distinct
      rw [hi₂] at hv₂ hij₂
      let σ : Equiv.Perm (Fin 3) :=
        Equiv.ofBijective ![i₁, j₁, j₂] (Finite.injective_iff_bijective.mp fun a b hab => by
          fin_cases a <;> fin_cases b <;> simp at hab ⊢
          · exact hij₁ hab
          · exact hj₂i₁ hab.symm
          · exact hij₁ hab.symm
          · exact hij₂ hab
          · exact hj₂i₁ hab
          · exact hij₂ hab.symm)
      have hσ0 : σ 0 = i₁ := rfl
      have hσ1 : σ 1 = j₁ := rfl
      have hσ2 : σ 2 = j₂ := rfl
      refine finish 1 σ (fun e => ?_) (fun e => ?_)
      · rw [hpush_mkTheta, hv₁]; simp only [Equiv.Perm.one_apply, ↓reduceIte]
        have he : e = σ 0 ∨ e = σ 1 ∨ e = σ 2 := by
          obtain ⟨k, rfl⟩ := σ.surjective e
          fin_cases k <;> simp
        rcases he with he | he | he
        · rw [he, Equiv.symm_apply_apply]; simp [b1, hσ0, hij₁]
        · rw [he, Equiv.symm_apply_apply]; simp [b1, hσ1, hij₁.symm]
        · rw [he, Equiv.symm_apply_apply]; simp [b1, hσ2, hj₂i₁, hij₂.symm]
      · rw [hpush_mkTheta, hv₂]; simp only [Equiv.Perm.one_apply, ↓reduceIte]
        have he : e = σ 0 ∨ e = σ 1 ∨ e = σ 2 := by
          obtain ⟨k, rfl⟩ := σ.surjective e
          fin_cases k <;> simp
        rcases he with he | he | he
        · rw [he, Equiv.symm_apply_apply]; simp [b2, hσ0, hij₁, hj₂i₁.symm]
        · rw [he, Equiv.symm_apply_apply]; simp [b2, hσ1, hij₂]
        · rw [he, Equiv.symm_apply_apply]; simp [b2, hσ2, hij₂.symm]
    · -- Case 2: φ b1 = -(e_{j₁} - e_{i₁}), φ b2 = -(e_{i₁} - e_{i₂}) with j₁, i₁, i₂ distinct
      rw [hj₂] at hv₂ hij₂
      let σ : Equiv.Perm (Fin 3) :=
        Equiv.ofBijective ![j₁, i₁, i₂] (Finite.injective_iff_bijective.mp fun a b hab => by
          fin_cases a <;> fin_cases b <;> simp at hab ⊢
          · exact hij₁ hab.symm
          · exact hi₂j₁ hab.symm
          · exact hij₁ hab
          · exact hij₂ hab.symm
          · exact hi₂j₁ hab
          · exact hij₂ hab)
      have hσ0 : σ 0 = j₁ := rfl
      have hσ1 : σ 1 = i₁ := rfl
      have hσ2 : σ 2 = i₂ := rfl
      refine finish (Equiv.swap 0 1) σ (fun e => ?_) (fun e => ?_)
      · rw [hpush_mkTheta, hv₁]; simp only [Equiv.swap_apply_left, one_ne_zero, ↓reduceIte]
        have he : e = σ 0 ∨ e = σ 1 ∨ e = σ 2 := by
          obtain ⟨k, rfl⟩ := σ.surjective e
          fin_cases k <;> simp
        rcases he with he | he | he
        · rw [he, Equiv.symm_apply_apply]; simp [b1, hσ0, hij₁.symm]
        · rw [he, Equiv.symm_apply_apply]; simp [b1, hσ1, hij₁]
        · rw [he, Equiv.symm_apply_apply]; simp [b1, hσ2, hij₂, hi₂j₁]
      · rw [hpush_mkTheta, hv₂]; simp only [Equiv.swap_apply_left, one_ne_zero, ↓reduceIte]
        have he : e = σ 0 ∨ e = σ 1 ∨ e = σ 2 := by
          obtain ⟨k, rfl⟩ := σ.surjective e
          fin_cases k <;> simp
        rcases he with he | he | he
        · rw [he, Equiv.symm_apply_apply]; simp [b2, hσ0, hi₂j₁.symm, hij₁.symm]
        · rw [he, Equiv.symm_apply_apply]; simp [b2, hσ1, hij₂.symm]
        · rw [he, Equiv.symm_apply_apply]; simp [b2, hσ2, hij₂]
  exact ⟨hdeg, ⟨hinj, hsurj⟩, hcard_aut⟩

end

end OMA.S_mo_372475

theorem OMA.solution : type_of% @OMA.S_mo_372475.main :=
  ⟨fun S => ⟨OMA.S_mo_372475.tropCurve_eq_starFan S |>.trans
      (OMA.S_mo_372475.tropIdealVariety_eq_starFan S).symm,
      OMA.S_mo_372475.tropCurve_eq_starFan S⟩,
   OMA.S_mo_372475.part1b,
   OMA.S_mo_372475.part1c,
   OMA.S_mo_372475.part1d,
   OMA.S_mo_372475.part1e,
   OMA.S_mo_372475.part1f,
   OMA.S_mo_372475.part2a,
   OMA.S_mo_372475.part2b,
   OMA.S_mo_372475.part2c,
   OMA.S_mo_372475.part2d⟩
