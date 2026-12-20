import OMAStatements.S_mo_425846

/-!
Complete proof of OMA.S_mo_425846.main (MathOverflow 425846: compatibility of Thom classes).
-/

namespace Mo425846Proof

open OMA.S_mo_425846

noncomputable section

private def homeoCont {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : C(X, Y) :=
  ⟨e, e.continuous⟩

-- ============================================================================
-- Section 1: Finite CW Structures on Unit and [0, 1]
-- ============================================================================

private lemma isFiniteCW_unit : IsFiniteCW Unit := by
  refine ⟨Topology.CWComplex.ofDiscreteTopology, ?_⟩
  exact
    { eventually_isEmpty_cell := Filter.eventually_atTop.mpr ⟨1, fun n hn => by
        cases n with
        | zero => omega
        | succ k => exact inferInstanceAs (IsEmpty PEmpty)⟩
      finite_cell := fun n => by
        cases n with
        | zero => exact inferInstanceAs (Finite (Set.univ : Set Unit))
        | succ k => exact inferInstanceAs (Finite PEmpty) }

private def intervalCell : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | _ + 2 => PEmpty

private def intervalOneCellMap : PartialEquiv (Fin 1 → ℝ) unitInterval where
  toFun x := ⟨max 0 (min 1 ((x 0 + 1) / 2)),
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  invFun t _ := 2 * t.1 - 1
  source := Metric.ball (0 : Fin 1 → ℝ) 1
  target := { t : unitInterval | 0 < t.1 ∧ t.1 < 1 }
  map_source' x hx := by
    rw [Metric.mem_ball, dist_pi_lt_iff zero_lt_one] at hx
    have h0 := hx 0
    rw [Pi.zero_apply, Real.dist_0_eq_abs, abs_lt] at h0
    have hmin : min 1 ((x 0 + 1) / 2) = (x 0 + 1) / 2 := min_eq_right (by linarith)
    have hmax : max 0 ((x 0 + 1) / 2) = (x 0 + 1) / 2 := max_eq_right (by linarith)
    change 0 < max 0 (min 1 ((x 0 + 1) / 2)) ∧ max 0 (min 1 ((x 0 + 1) / 2)) < 1
    rw [hmin, hmax]
    constructor <;> linarith
  map_target' t ht := by
    rw [Metric.mem_ball, dist_pi_lt_iff zero_lt_one]
    intro i
    fin_cases i
    rw [Pi.zero_apply, Real.dist_0_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  left_inv' x hx := by
    rw [Metric.mem_ball, dist_pi_lt_iff zero_lt_one] at hx
    have h0 := hx 0
    rw [Pi.zero_apply, Real.dist_0_eq_abs, abs_lt] at h0
    ext i
    fin_cases i
    have hmin : min 1 ((x 0 + 1) / 2) = (x 0 + 1) / 2 := min_eq_right (by linarith)
    have hmax : max 0 ((x 0 + 1) / 2) = (x 0 + 1) / 2 := max_eq_right (by linarith)
    change 2 * max 0 (min 1 ((x 0 + 1) / 2)) - 1 = x 0
    rw [hmin, hmax]
    ring
  right_inv' t ht := by
    ext
    change max 0 (min 1 ((2 * t.1 - 1 + 1) / 2)) = t.1
    have hval : (2 * t.1 - 1 + 1) / 2 = t.1 := by ring
    rw [hval, min_eq_right (le_of_lt ht.2), max_eq_right (le_of_lt ht.1)]

private def intervalCellMap :
    (n : ℕ) → intervalCell n → PartialEquiv (Fin n → ℝ) unitInterval
  | 0, false => PartialEquiv.single ![] (0 : unitInterval)
  | 0, true => PartialEquiv.single ![] (1 : unitInterval)
  | 1, () => intervalOneCellMap
  | _ + 2, i => i.elim

private lemma isFiniteCW_unitInterval : IsFiniteCW unitInterval := by
  have hev : ∀ᶠ n in Filter.atTop, IsEmpty (intervalCell n) :=
    Filter.eventually_atTop.mpr ⟨2, fun n hn => by
      rcases n with _ | _ | k
      · omega
      · omega
      · exact inferInstanceAs (IsEmpty PEmpty)⟩
  have hfin : ∀ n, Finite (intervalCell n) := fun n => by
    rcases n with _ | _ | k
    · exact inferInstanceAs (Finite Bool)
    · exact inferInstanceAs (Finite Unit)
    · exact inferInstanceAs (Finite PEmpty)
  have hsrc : ∀ n (i : intervalCell n),
      (intervalCellMap n i).source = Metric.ball (0 : Fin n → ℝ) 1 := by
    intro n i
    rcases n with _ | _ | k
    · cases i <;>
        simp [intervalCellMap, Metric.ball, Matrix.empty_eq, Set.eq_univ_iff_forall]
    · cases i
      rfl
    · exact i.elim
  have hcont : ∀ n (i : intervalCell n),
      ContinuousOn (intervalCellMap n i) (Metric.closedBall (0 : Fin n → ℝ) 1) := by
    intro n i
    rcases n with _ | _ | k
    · cases i <;> exact continuousOn_const
    · cases i
      refine Continuous.continuousOn ?_
      refine Continuous.subtype_mk ?_ _
      exact continuous_const.max
        (continuous_const.min (((continuous_apply 0).add continuous_const).div_const 2))
    · exact i.elim
  have hcont_symm : ∀ n (i : intervalCell n),
      ContinuousOn (intervalCellMap n i).symm (intervalCellMap n i).target := by
    intro n i
    rcases n with _ | _ | k
    · cases i <;> exact continuousOn_const
    · cases i
      refine Continuous.continuousOn ?_
      refine continuous_pi fun _ => ?_
      exact (continuous_const.mul continuous_subtype_val).sub continuous_const
    · exact i.elim
  have hdisj : (Set.univ : Set (Σ n, intervalCell n)).PairwiseDisjoint
      (fun ni => intervalCellMap ni.1 ni.2 '' Metric.ball (0 : Fin ni.1 → ℝ) 1) := by
    intro ⟨n, i⟩ _ ⟨m, j⟩ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro t ht1 ht2
    rcases n with _ | _ | kn
    · rcases m with _ | _ | km
      · cases i <;> cases j
        · exact hne rfl
        · rcases ht1 with ⟨_, _, rfl⟩
          rcases ht2 with ⟨_, _, h2⟩
          have : (0 : ℝ) = 1 := congrArg Subtype.val h2.symm
          linarith
        · rcases ht1 with ⟨_, _, rfl⟩
          rcases ht2 with ⟨_, _, h2⟩
          have : (1 : ℝ) = 0 := congrArg Subtype.val h2.symm
          linarith
        · exact hne rfl
      · cases j
        rcases ht2 with ⟨x, hx, rfl⟩
        have hmem := intervalOneCellMap.map_source' hx
        cases i <;> rcases ht1 with ⟨_, _, h1⟩
        · have : (0 : ℝ) = (intervalOneCellMap x).1 := congrArg Subtype.val h1
          linarith [hmem.1]
        · have : (1 : ℝ) = (intervalOneCellMap x).1 := congrArg Subtype.val h1
          linarith [hmem.2]
      · exact j.elim
    · cases i
      rcases ht1 with ⟨x, hx, rfl⟩
      have hmem := intervalOneCellMap.map_source' hx
      rcases m with _ | _ | km
      · cases j <;> rcases ht2 with ⟨_, _, h2⟩
        · have : (0 : ℝ) = (intervalOneCellMap x).1 := congrArg Subtype.val h2
          linarith [hmem.1]
        · have : (1 : ℝ) = (intervalOneCellMap x).1 := congrArg Subtype.val h2
          linarith [hmem.2]
      · cases j
        exact hne rfl
      · exact j.elim
    · exact i.elim
  have hmaps : ∀ n (i : intervalCell n),
      Set.MapsTo (intervalCellMap n i) (Metric.sphere (0 : Fin n → ℝ) 1)
        (⋃ (m < n) (j : intervalCell m),
          intervalCellMap m j '' Metric.closedBall (0 : Fin m → ℝ) 1) := by
    intro n i x hx
    rcases n with _ | _ | k
    · have hdist : dist x (0 : Fin 0 → ℝ) = 0 := by simp [Matrix.empty_eq]
      rw [Metric.mem_sphere, hdist] at hx
      norm_num at hx
    · cases i
      rw [Metric.mem_sphere] at hx
      have hle : |x 0| ≤ 1 := by
        have h := dist_le_pi_dist x (0 : Fin 1 → ℝ) 0
        rw [Pi.zero_apply, Real.dist_0_eq_abs, hx] at h
        exact h
      have hge : 1 ≤ |x 0| := by
        by_contra hlt
        push Not at hlt
        have hlt_pi : dist x (0 : Fin 1 → ℝ) < 1 :=
          (dist_pi_lt_iff zero_lt_one).mpr fun j => by
            fin_cases j
            rw [Pi.zero_apply, Real.dist_0_eq_abs]
            exact hlt
        linarith
      have habs : |x 0| = 1 := le_antisymm hle hge
      rw [abs_eq zero_le_one] at habs
      simp only [Set.mem_iUnion, Set.mem_image]
      rcases habs with hpos | hneg
      · refine ⟨0, Nat.zero_lt_one, true, ![], by simp [Metric.mem_closedBall], ?_⟩
        ext
        change (1 : ℝ) = max 0 (min 1 ((x 0 + 1) / 2))
        rw [hpos]
        norm_num
      · refine ⟨0, Nat.zero_lt_one, false, ![], by simp [Metric.mem_closedBall], ?_⟩
        ext
        change (0 : ℝ) = max 0 (min 1 ((x 0 + 1) / 2))
        rw [hneg]
        norm_num
    · exact i.elim
  have hunion : (⋃ (n : ℕ) (j : intervalCell n),
      intervalCellMap n j '' Metric.closedBall (0 : Fin n → ℝ) 1) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    simp only [Set.mem_iUnion, Set.mem_image]
    refine ⟨1, (), fun _ => 2 * t.1 - 1, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
      intro i
      fin_cases i
      rw [Pi.zero_apply, Real.dist_0_eq_abs, abs_le]
      constructor <;> linarith [t.2.1, t.2.2]
    · ext
      change max 0 (min 1 ((2 * t.1 - 1 + 1) / 2)) = t.1
      have hval : (2 * t.1 - 1 + 1) / 2 = t.1 := by ring
      rw [hval, min_eq_right t.2.2, max_eq_right t.2.1]
  let cw : Topology.CWComplex (Set.univ : Set unitInterval) :=
    Topology.CWComplex.mkFinite Set.univ intervalCell intervalCellMap hev hfin hsrc
      hcont hcont_symm hdisj hmaps hunion
  exact ⟨cw,
    Topology.CWComplex.finite_mkFinite Set.univ intervalCell intervalCellMap hev hfin hsrc
      hcont hcont_symm hdisj hmaps hunion⟩

-- ============================================================================
-- Section 2: Functoriality, Prism Lemma, and Homotopy Invariance of H1Red
-- ============================================================================

private lemma h1Pullback_id {X : Type} [TopologicalSpace X] (x₀ : X) (u : H1Red X x₀) :
    h1Pullback x₀ x₀ (ContinuousMap.id X) rfl u = u := by
  refine QuotientAddGroup.induction_on u fun c => ?_
  apply QuotientAddGroup.eq.mpr
  refine ⟨fun _ => 0, rfl, fun σ => ?_⟩
  simp [coboundary0]

private lemma h1Pullback_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (x₀ : X) (y₀ : Y) (z₀ : Z)
    (φ : C(X, Y)) (hφ : φ x₀ = y₀) (ψ : C(Y, Z)) (hψ : ψ y₀ = z₀)
    (hcomp : (ψ.comp φ) x₀ = z₀) (u : H1Red Z z₀) :
    h1Pullback x₀ z₀ (ψ.comp φ) hcomp u =
      h1Pullback x₀ y₀ φ hφ (h1Pullback y₀ z₀ ψ hψ u) := by
  refine QuotientAddGroup.induction_on u fun c => ?_
  apply QuotientAddGroup.eq.mpr
  refine ⟨fun _ => 0, rfl, fun σ => ?_⟩
  simp [coboundary0, ContinuousMap.comp_assoc]

private lemma h1Pullback_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) (φ₁ φ₂ : C(X, Y)) (heq : ∀ x, φ₁ x = φ₂ x)
    (h₁ : φ₁ x₀ = y₀) (h₂ : φ₂ x₀ = y₀) (u : H1Red Y y₀) :
    h1Pullback x₀ y₀ φ₁ h₁ u = h1Pullback x₀ y₀ φ₂ h₂ u := by
  have hfun : φ₁ = φ₂ := ContinuousMap.ext heq
  subst hfun
  rfl

private lemma thomQuotMap_base {D₁ D₂ : Type} [TopologicalSpace D₁] [TopologicalSpace D₂]
    {S₁ : D₁ → Prop} {S₂ : D₂ → Prop} (φ : C(D₁, D₂)) (hφ : ∀ x, S₁ x → S₂ (φ x)) :
    thomQuotMap φ hφ (thomBase S₁) = thomBase S₂ := rfl

private lemma comp_base {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {x₀ : X} {y₀ : Y} {z₀ : Z}
    {φ : C(X, Y)} {ψ : C(Y, Z)} (hφ : φ x₀ = y₀) (hψ : ψ y₀ = z₀) :
    (ψ.comp φ) x₀ = z₀ := by
  change ψ (φ x₀) = z₀
  rw [hφ, hψ]

private def h1EquivOfHomeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) (e : X ≃ₜ Y) (he : e x₀ = y₀) :
    H1Red Y y₀ ≃+ H1Red X x₀ where
  toFun := h1Pullback x₀ y₀ (homeoCont e) he
  invFun := h1Pullback y₀ x₀ (homeoCont e.symm) (by rw [← he]; exact e.symm_apply_apply x₀)
  map_add' := map_add _
  left_inv u := by
    have hcomp_base : ((homeoCont e).comp (homeoCont e.symm)) y₀ = y₀ := e.apply_symm_apply y₀
    rw [← h1Pullback_comp y₀ x₀ y₀ (homeoCont e.symm) _ (homeoCont e) he hcomp_base u]
    rw [h1Pullback_congr y₀ y₀ ((homeoCont e).comp (homeoCont e.symm)) (ContinuousMap.id Y)
      (fun y => e.apply_symm_apply y) hcomp_base rfl u]
    exact h1Pullback_id y₀ u
  right_inv u := by
    have hcomp_base : ((homeoCont e.symm).comp (homeoCont e)) x₀ = x₀ := e.symm_apply_apply x₀
    rw [← h1Pullback_comp x₀ y₀ x₀ (homeoCont e) he (homeoCont e.symm) _ hcomp_base u]
    rw [h1Pullback_congr x₀ x₀ ((homeoCont e.symm).comp (homeoCont e)) (ContinuousMap.id X)
      (fun x => e.symm_apply_apply x) hcomp_base rfl u]
    exact h1Pullback_id x₀ u

private lemma isInfiniteCyclicGenerator_of_addEquiv {G₁ G₂ : Type}
    [AddCommGroup G₁] [AddCommGroup G₂] (e : G₁ ≃+ G₂) {g : G₁}
    (hg : IsInfiniteCyclicGenerator g) : IsInfiniteCyclicGenerator (e g) := by
  refine ⟨fun y => ?_, fun k hk => ?_⟩
  · rcases hg.1 (e.symm y) with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← map_zsmul, hk, e.apply_symm_apply]
  · apply hg.2 k
    apply e.injective
    rw [map_zsmul, map_zero]
    exact hk

private lemma isInfiniteCyclicGenerator_neg {G : Type} [AddCommGroup G] {g : G}
    (hg : IsInfiniteCyclicGenerator g) : IsInfiniteCyclicGenerator (-g) := by
  refine ⟨fun x => ?_, fun k hk => ?_⟩
  · rcases hg.1 x with ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    simpa [neg_zsmul, zsmul_neg] using hk
  · have hneg : (-k) • g = 0 := by simpa [neg_zsmul, zsmul_neg] using hk
    have hk0 := hg.2 (-k) hneg
    omega

private lemma cocycle_const_eq_zero {X : Type} [TopologicalSpace X] {x₀ : X}
    (c : relCocycles1 X x₀) (x : X) :
    c.1 (ContinuousMap.const Simplex1 x) = 0 := by
  have h := c.2.2 (ContinuousMap.const Simplex2 x)
  have h0 : (ContinuousMap.const Simplex2 x).comp face0 = ContinuousMap.const Simplex1 x := rfl
  have h1 : (ContinuousMap.const Simplex2 x).comp face1 = ContinuousMap.const Simplex1 x := rfl
  have h2 : (ContinuousMap.const Simplex2 x).comp face2 = ContinuousMap.const Simplex1 x := rfl
  simp only [coboundary1, h0, h1, h2] at h
  omega

/-- Convert a continuous path on [0, 1] into a continuous singular 1-simplex on Delta^1. -/
private def pathToSimplex {X : Type} [TopologicalSpace X] (p : C(unitInterval, X)) :
    C(Simplex1, X) :=
  p.comp (homeoCont stdSimplexHomeomorphUnitInterval)

private lemma pathToSimplex_v0 {X : Type} [TopologicalSpace X] (p : C(unitInterval, X)) :
    pathToSimplex p simplex1V0 = p 0 := by
  change p (stdSimplexHomeomorphUnitInterval simplex1V0) = p 0
  rw [simplex1V0, stdSimplexHomeomorphUnitInterval_zero]

private lemma pathToSimplex_v1 {X : Type} [TopologicalSpace X] (p : C(unitInterval, X)) :
    pathToSimplex p simplex1V1 = p 1 := by
  change p (stdSimplexHomeomorphUnitInterval simplex1V1) = p 1
  rw [simplex1V1, stdSimplexHomeomorphUnitInterval_one]

/-- Lower triangle in [0, 1] x [0, 1]: (t0, t1, t2) |-> (t2, t1 + t2). -/
private def triLow : C(Simplex2, unitInterval × unitInterval) :=
  ⟨fun s =>
    (⟨s.1 2, s.2.1 2, stdSimplex.le_one s 2⟩,
     ⟨s.1 1 + s.1 2, add_nonneg (s.2.1 1) (s.2.1 2), by
       have hsum := s.2.2
       simp only [Fin.sum_univ_three] at hsum
       linarith [s.2.1 0]⟩),
    (Continuous.subtype_mk ((continuous_apply 2).comp continuous_subtype_val) _).prodMk
      (Continuous.subtype_mk
        (((continuous_apply 1).comp continuous_subtype_val).add
          ((continuous_apply 2).comp continuous_subtype_val)) _)⟩

/-- Upper triangle in [0, 1] x [0, 1]: (t0, t1, t2) |-> (t1 + t2, t2). -/
private def triHigh : C(Simplex2, unitInterval × unitInterval) :=
  ⟨fun s =>
    (⟨s.1 1 + s.1 2, add_nonneg (s.2.1 1) (s.2.1 2), by
       have hsum := s.2.2
       simp only [Fin.sum_univ_three] at hsum
       linarith [s.2.1 0]⟩,
     ⟨s.1 2, s.2.1 2, stdSimplex.le_one s 2⟩),
    (Continuous.subtype_mk
      (((continuous_apply 1).comp continuous_subtype_val).add
        ((continuous_apply 2).comp continuous_subtype_val)) _).prodMk
      (Continuous.subtype_mk ((continuous_apply 2).comp continuous_subtype_val) _)⟩

/-- Prism / square lemma for singular 1-cocycles:
    for H : [0, 1] x [0, 1] -> X, c(top) - c(bottom) = c(right) - c(left). -/
private lemma cocycle_square {X : Type} [TopologicalSpace X] {x₀ : X}
    (c : relCocycles1 X x₀) (H : C(unitInterval × unitInterval, X)) :
    c.1 (pathToSimplex ⟨fun t => H (1, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩) -
      c.1 (pathToSimplex ⟨fun t => H (0, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩) =
    c.1 (pathToSimplex ⟨fun u => H (u, 1), H.continuous.comp (continuous_id.prodMk continuous_const)⟩) -
      c.1 (pathToSimplex ⟨fun u => H (u, 0), H.continuous.comp (continuous_id.prodMk continuous_const)⟩) := by
  have hlow := c.2.2 (H.comp triLow)
  have hhigh := c.2.2 (H.comp triHigh)
  have hf_low0 : (H.comp triLow).comp face0 =
      pathToSimplex ⟨fun u => H (u, 1), H.continuous.comp (continuous_id.prodMk continuous_const)⟩ := by
    ext s
    change H (triLow (face0 s)) = H (stdSimplexHomeomorphUnitInterval s, 1)
    congr 1
    apply Prod.ext
    · ext; rfl
    · ext
      change s.1 0 + s.1 1 = 1
      exact stdSimplex.add_eq_one s
  have hf_low2 : (H.comp triLow).comp face2 =
      pathToSimplex ⟨fun t => H (0, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩ := by
    ext s
    change H (triLow (face2 s)) = H (0, stdSimplexHomeomorphUnitInterval s)
    congr 1
    apply Prod.ext
    · ext; rfl
    · ext
      change s.1 1 + 0 = s.1 1
      ring
  have hf_high0 : (H.comp triHigh).comp face0 =
      pathToSimplex ⟨fun t => H (1, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩ := by
    ext s
    change H (triHigh (face0 s)) = H (1, stdSimplexHomeomorphUnitInterval s)
    congr 1
    apply Prod.ext
    · ext
      change s.1 0 + s.1 1 = 1
      exact stdSimplex.add_eq_one s
    · ext; rfl
  have hf_high2 : (H.comp triHigh).comp face2 =
      pathToSimplex ⟨fun u => H (u, 0), H.continuous.comp (continuous_id.prodMk continuous_const)⟩ := by
    ext s
    change H (triHigh (face2 s)) = H (stdSimplexHomeomorphUnitInterval s, 0)
    congr 1
    apply Prod.ext
    · ext
      change s.1 1 + 0 = s.1 1
      ring
    · ext; rfl
  have hf_diag : (H.comp triLow).comp face1 = (H.comp triHigh).comp face1 := by
    ext s
    change H (triLow (face1 s)) = H (triHigh (face1 s))
    congr 1
    apply Prod.ext
    · ext; change s.1 1 = 0 + s.1 1; ring
    · ext; change 0 + s.1 1 = s.1 1; ring
  simp only [coboundary1] at hlow hhigh
  rw [hf_low0, hf_low2] at hlow
  rw [hf_high0, hf_high2, ← hf_diag] at hhigh
  omega

/-- Pointed homotopy invariance of H1Red. -/
private lemma h1Pullback_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) (H : C(unitInterval × X, Y))
    (hbase : ∀ u : unitInterval, H (u, x₀) = y₀)
    (φ₀ φ₁ : C(X, Y)) (h0 : ∀ x, H (0, x) = φ₀ x) (h1 : ∀ x, H (1, x) = φ₁ x)
    (hφ₀ : φ₀ x₀ = y₀) (hφ₁ : φ₁ x₀ = y₀) (u : H1Red Y y₀) :
    h1Pullback x₀ y₀ φ₀ hφ₀ u = h1Pullback x₀ y₀ φ₁ hφ₁ u := by
  refine QuotientAddGroup.induction_on u fun c => ?_
  apply QuotientAddGroup.eq.mpr
  let f : X → ℤ := fun x =>
    c.1 (pathToSimplex ⟨fun t => H (t, x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩)
  refine ⟨f, ?_, fun σ => ?_⟩
  · have hconst : pathToSimplex ⟨fun t => H (t, x₀),
        H.continuous.comp (continuous_id.prodMk continuous_const)⟩ =
        ContinuousMap.const Simplex1 y₀ := by
      ext s
      exact hbase _
    change c.1 _ = 0
    rw [hconst, c.2.1]
  · let sq : C(unitInterval × unitInterval, Y) :=
      ⟨fun p => H (p.1, σ (stdSimplexHomeomorphUnitInterval.symm p.2)),
        H.continuous.comp
          (continuous_fst.prodMk
            (σ.continuous.comp
              (stdSimplexHomeomorphUnitInterval.symm.continuous.comp continuous_snd)))⟩
    have hsq := cocycle_square c sq
    have htop : pathToSimplex ⟨fun t => sq (1, t),
        sq.continuous.comp (continuous_const.prodMk continuous_id)⟩ = φ₁.comp σ := by
      ext s
      change H (1, σ (stdSimplexHomeomorphUnitInterval.symm (stdSimplexHomeomorphUnitInterval s))) =
        φ₁ (σ s)
      rw [stdSimplexHomeomorphUnitInterval.symm_apply_apply, h1]
    have hbot : pathToSimplex ⟨fun t => sq (0, t),
        sq.continuous.comp (continuous_const.prodMk continuous_id)⟩ = φ₀.comp σ := by
      ext s
      change H (0, σ (stdSimplexHomeomorphUnitInterval.symm (stdSimplexHomeomorphUnitInterval s))) =
        φ₀ (σ s)
      rw [stdSimplexHomeomorphUnitInterval.symm_apply_apply, h0]
    have hright : pathToSimplex ⟨fun t => sq (t, 1),
        sq.continuous.comp (continuous_id.prodMk continuous_const)⟩ =
        pathToSimplex ⟨fun t => H (t, σ simplex1V1),
          H.continuous.comp (continuous_id.prodMk continuous_const)⟩ := by
      ext s
      change H (stdSimplexHomeomorphUnitInterval s,
          σ (stdSimplexHomeomorphUnitInterval.symm 1)) =
        H (stdSimplexHomeomorphUnitInterval s, σ simplex1V1)
      have hv1 : stdSimplexHomeomorphUnitInterval.symm 1 = simplex1V1 := by
        apply stdSimplexHomeomorphUnitInterval.injective
        rw [stdSimplexHomeomorphUnitInterval.apply_symm_apply, simplex1V1,
          stdSimplexHomeomorphUnitInterval_one]
      rw [hv1]
    have hleft : pathToSimplex ⟨fun t => sq (t, 0),
        sq.continuous.comp (continuous_id.prodMk continuous_const)⟩ =
        pathToSimplex ⟨fun t => H (t, σ simplex1V0),
          H.continuous.comp (continuous_id.prodMk continuous_const)⟩ := by
      ext s
      change H (stdSimplexHomeomorphUnitInterval s,
          σ (stdSimplexHomeomorphUnitInterval.symm 0)) =
        H (stdSimplexHomeomorphUnitInterval s, σ simplex1V0)
      have hv0 : stdSimplexHomeomorphUnitInterval.symm 0 = simplex1V0 := by
        apply stdSimplexHomeomorphUnitInterval.injective
        rw [stdSimplexHomeomorphUnitInterval.apply_symm_apply, simplex1V0,
          stdSimplexHomeomorphUnitInterval_zero]
      rw [hv0]
    rw [htop, hbot, hright, hleft] at hsq
    change -c.1 (φ₀.comp σ) + c.1 (φ₁.comp σ) = f (σ simplex1V1) - f (σ simplex1V0)
    dsimp only [f]
    omega

-- ============================================================================
-- Section 3: Computing H^1_red(AddCircle 1, 0; Z) = Z and Negation Action
-- ============================================================================

private abbrev S1 : Type := AddCircle (1 : ℝ)

private instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private instance : ContractibleSpace Simplex1 :=
  (convex_stdSimplex ℝ (Fin 2)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩

private instance : ContractibleSpace Simplex2 :=
  (convex_stdSimplex ℝ (Fin 3)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩

private instance : LocallyPathConnectedSpace Simplex1 :=
  (convex_stdSimplex ℝ (Fin 2)).locallyPathConnectedSpace

private instance : LocallyPathConnectedSpace Simplex2 :=
  (convex_stdSimplex ℝ (Fin 3)).locallyPathConnectedSpace

private def coeS1 : C(ℝ, S1) :=
  ⟨fun r => (r : S1), continuous_quotient_mk'⟩

private lemma coeS1_eq_iff (a b : ℝ) : (a : S1) = (b : S1) ↔ ∃ k : ℤ, a - b = (k : ℝ) := by
  rw [QuotientAddGroup.eq]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    push_cast
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    push_cast
    linarith

private lemma coeS1_eq_zero_iff (a : ℝ) : (a : S1) = (0 : S1) ↔ ∃ k : ℤ, a = (k : ℝ) := by
  change (a : S1) = ((0 : ℝ) : S1) ↔ _
  rw [coeS1_eq_iff]
  simp

private lemma coeS1_add_int (r : ℝ) (k : ℤ) : ((r + (k : ℝ) : ℝ) : S1) = (r : S1) := by
  rw [coeS1_eq_iff]
  exact ⟨k, by ring⟩

private def circleSec (x : S1) : ℝ :=
  if x = 0 then 0 else Quotient.out x

private lemma circleSec_zero : circleSec 0 = 0 := if_pos rfl

private lemma coe_circleSec (x : S1) : (circleSec x : S1) = x := by
  unfold circleSec
  split_ifs with hx
  · subst hx; rfl
  · exact Quotient.out_eq x

private lemma isCoveringMap_S1 : IsCoveringMap ((↑) : ℝ → S1) :=
  AddCircle.isCoveringMap_coe (1 : ℝ)

private lemma exists_lift_simplex1 (σ : C(Simplex1, S1)) :
    ∃ F : C(Simplex1, ℝ), F simplex1V0 = circleSec (σ simplex1V0) ∧
      ((↑) : ℝ → S1) ∘ F = σ := by
  obtain ⟨F, hF, _⟩ := isCoveringMap_S1.existsUnique_continuousMap_lifts σ simplex1V0
    (circleSec (σ simplex1V0)) (coe_circleSec (σ simplex1V0))
  exact ⟨F, hF⟩

private lemma lift_diff_eq {σ : C(Simplex1, S1)} {F G : C(Simplex1, ℝ)}
    (hF : ((↑) : ℝ → S1) ∘ F = σ) (hG : ((↑) : ℝ → S1) ∘ G = σ) :
    G simplex1V1 - G simplex1V0 = F simplex1V1 - F simplex1V0 := by
  have h0 : (G simplex1V0 : S1) = (F simplex1V0 : S1) := by
    have h1 := congrFun hG simplex1V0
    have h2 := congrFun hF simplex1V0
    simpa [Function.comp_apply] using h1.trans h2.symm
  rcases (coeS1_eq_iff (G simplex1V0) (F simplex1V0)).mp h0 with ⟨m, hm⟩
  let F' : C(Simplex1, ℝ) :=
    ⟨fun s => F s + (m : ℝ), F.continuous.add continuous_const⟩
  have hF'0 : F' simplex1V0 = G simplex1V0 := by
    change F simplex1V0 + (m : ℝ) = G simplex1V0
    linarith
  have hF'lift : ((↑) : ℝ → S1) ∘ F' = σ := by
    funext s
    change ((F s + (m : ℝ) : ℝ) : S1) = σ s
    rw [coeS1_add_int]
    exact congrFun hF s
  obtain ⟨_, _, huniq⟩ := isCoveringMap_S1.existsUnique_continuousMap_lifts σ simplex1V0
    (G simplex1V0) (congrFun hG simplex1V0)
  have hGF' : G = F' := (huniq G ⟨rfl, hG⟩).trans (huniq F' ⟨hF'0, hF'lift⟩).symm
  have hv1 := congrArg (fun f : C(Simplex1, ℝ) => f simplex1V1) hGF'
  change G simplex1V1 = F simplex1V1 + (m : ℝ) at hv1
  linarith

private lemma exists_winding_int (σ : C(Simplex1, S1)) :
    ∃ k : ℤ, ∀ F : C(Simplex1, ℝ), ((↑) : ℝ → S1) ∘ F = σ →
      (k : ℝ) = (F simplex1V1 - F simplex1V0) +
        circleSec (σ simplex1V0) - circleSec (σ simplex1V1) := by
  rcases exists_lift_simplex1 σ with ⟨F₀, hF₀0, hF₀lift⟩
  have h1 : (F₀ simplex1V1 : S1) = (circleSec (σ simplex1V1) : S1) := by
    rw [coe_circleSec]
    exact congrFun hF₀lift simplex1V1
  rcases (coeS1_eq_iff (F₀ simplex1V1) (circleSec (σ simplex1V1))).mp h1 with ⟨k, hk⟩
  refine ⟨k, fun F hF => ?_⟩
  have hdiff := lift_diff_eq hF₀lift hF
  linarith

private def genVal (σ : C(Simplex1, S1)) : ℤ :=
  Classical.choose (exists_winding_int σ)

private lemma genVal_spec (σ : C(Simplex1, S1)) (F : C(Simplex1, ℝ))
    (hF : ((↑) : ℝ → S1) ∘ F = σ) :
    ((genVal σ : ℤ) : ℝ) =
      (F simplex1V1 - F simplex1V0) + circleSec (σ simplex1V0) - circleSec (σ simplex1V1) :=
  Classical.choose_spec (exists_winding_int σ) F hF

private def genCocycle : relCocycles1 S1 0 :=
  ⟨genVal,
    by
      refine ⟨?_, fun τ => ?_⟩
      · have h := genVal_spec (ContinuousMap.const Simplex1 (0 : S1))
          (ContinuousMap.const Simplex1 (0 : ℝ)) (by funext s; rfl)
        have h' : ((genVal (ContinuousMap.const Simplex1 (0 : S1)) : ℤ) : ℝ) = 0 := by
          simpa [circleSec_zero] using h
        exact Int.cast_eq_zero.mp h'
      · let v0_2 : Simplex2 := ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩
        obtain ⟨T, hTlift, _⟩ := isCoveringMap_S1.existsUnique_continuousMap_lifts τ v0_2
          (circleSec (τ v0_2)) (coe_circleSec (τ v0_2))
        have hT := hTlift.2
        have h0 := genVal_spec (τ.comp face0) (T.comp face0)
          (by funext s; exact congrFun hT (face0 s))
        have h1 := genVal_spec (τ.comp face1) (T.comp face1)
          (by funext s; exact congrFun hT (face1 s))
        have h2 := genVal_spec (τ.comp face2) (T.comp face2)
          (by funext s; exact congrFun hT (face2 s))
        have heq01 : face0 simplex1V0 = face2 simplex1V1 := by
          ext i; fin_cases i <;> simp [face0, face2, simplex1V0, simplex1V1]
        have heq02 : face0 simplex1V1 = face1 simplex1V1 := by
          ext i; fin_cases i <;> simp [face0, face1, simplex1V1]
        have heq12 : face1 simplex1V0 = face2 simplex1V0 := by
          ext i; fin_cases i <;> simp [face1, face2, simplex1V0]
        have hcast : ((coboundary1 genVal τ : ℤ) : ℝ) = 0 := by
          simp only [coboundary1, Int.cast_add, Int.cast_sub]
          rw [h0, h1, h2]
          simp only [ContinuousMap.comp_apply, heq01, heq02, heq12]
          ring
        exact Int.cast_eq_zero.mp hcast⟩

private def fundLoop : C(Simplex1, S1) :=
  pathToSimplex ⟨fun t => (t.1 : S1), continuous_quotient_mk'.comp continuous_subtype_val⟩

private lemma fundLoop_v0 : fundLoop simplex1V0 = (0 : S1) := by
  dsimp only [fundLoop]
  rw [pathToSimplex_v0]
  rfl

private lemma fundLoop_v1 : fundLoop simplex1V1 = (0 : S1) := by
  dsimp only [fundLoop]
  rw [pathToSimplex_v1]
  change ((1 : ℝ) : S1) = (0 : S1)
  rw [coeS1_eq_zero_iff]
  exact ⟨1, by norm_num⟩

private def evalLoop : H1Red S1 0 →+ ℤ :=
  QuotientAddGroup.lift (relCoboundaries1 S1 0)
    { toFun := fun c => c.1 fundLoop
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (by
      rintro c ⟨f, _, hf⟩
      change c.1 fundLoop = 0
      rw [hf fundLoop, coboundary0, fundLoop_v0, fundLoop_v1, sub_self])

private lemma evalLoop_gen : evalLoop (QuotientAddGroup.mk genCocycle) = 1 := by
  change genVal fundLoop = 1
  let L : C(Simplex1, ℝ) :=
    pathToSimplex ⟨Subtype.val, continuous_subtype_val⟩
  have hL : ((↑) : ℝ → S1) ∘ L = fundLoop := by
    funext s; rfl
  have h := genVal_spec fundLoop L hL
  have hL0 : L simplex1V0 = 0 := pathToSimplex_v0 ⟨Subtype.val, continuous_subtype_val⟩
  have hL1 : L simplex1V1 = 1 := pathToSimplex_v1 ⟨Subtype.val, continuous_subtype_val⟩
  rw [fundLoop_v0, fundLoop_v1, hL0, hL1, circleSec_zero] at h
  have hcast : ((genVal fundLoop : ℤ) : ℝ) = (1 : ℤ) := by
    push_cast; linarith
  exact Int.cast_injective hcast

private def segReal (a b : ℝ) : C(Simplex1, ℝ) :=
  pathToSimplex ⟨fun t => (1 - t.1) * a + t.1 * b,
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)⟩

private lemma cocycle_lift_eq_seg (c : relCocycles1 S1 0) (α : C(Simplex1, ℝ)) :
    c.1 (coeS1.comp α) = c.1 (coeS1.comp (segReal (α simplex1V0) (α simplex1V1))) := by
  let L : C(Simplex1, ℝ) := segReal (α simplex1V0) (α simplex1V1)
  let H : C(unitInterval × unitInterval, S1) :=
    ⟨fun p => (((1 - p.1.1) * L (stdSimplexHomeomorphUnitInterval.symm p.2) +
        p.1.1 * α (stdSimplexHomeomorphUnitInterval.symm p.2) : ℝ) : S1),
      continuous_quotient_mk'.comp
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (L.continuous.comp
              (stdSimplexHomeomorphUnitInterval.symm.continuous.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (α.continuous.comp
              (stdSimplexHomeomorphUnitInterval.symm.continuous.comp continuous_snd))))⟩
  have hsq := cocycle_square c H
  have htop : pathToSimplex ⟨fun t => H (1, t),
      H.continuous.comp (continuous_const.prodMk continuous_id)⟩ = coeS1.comp α := by
    ext s
    change (((1 - 1) * L (stdSimplexHomeomorphUnitInterval.symm (stdSimplexHomeomorphUnitInterval s)) +
        1 * α (stdSimplexHomeomorphUnitInterval.symm (stdSimplexHomeomorphUnitInterval s)) : ℝ) : S1) =
      (α s : S1)
    rw [stdSimplexHomeomorphUnitInterval.symm_apply_apply]
    congr 1
    ring
  have hbot : pathToSimplex ⟨fun t => H (0, t),
      H.continuous.comp (continuous_const.prodMk continuous_id)⟩ = coeS1.comp L := by
    ext s
    change (((1 - 0) * L (stdSimplexHomeomorphUnitInterval.symm (stdSimplexHomeomorphUnitInterval s)) +
        0 * α (stdSimplexHomeomorphUnitInterval.symm (stdSimplexHomeomorphUnitInterval s)) : ℝ) : S1) =
      (L s : S1)
    rw [stdSimplexHomeomorphUnitInterval.symm_apply_apply]
    congr 1
    ring
  have hv0 : stdSimplexHomeomorphUnitInterval.symm 0 = simplex1V0 := by
    apply stdSimplexHomeomorphUnitInterval.injective
    rw [stdSimplexHomeomorphUnitInterval.apply_symm_apply, simplex1V0,
      stdSimplexHomeomorphUnitInterval_zero]
  have hv1 : stdSimplexHomeomorphUnitInterval.symm 1 = simplex1V1 := by
    apply stdSimplexHomeomorphUnitInterval.injective
    rw [stdSimplexHomeomorphUnitInterval.apply_symm_apply, simplex1V1,
      stdSimplexHomeomorphUnitInterval_one]
  have hL0 : L simplex1V0 = α simplex1V0 := by
    dsimp only [L, segReal]
    rw [pathToSimplex_v0]
    change (1 - (0 : ℝ)) * α simplex1V0 + (0 : ℝ) * α simplex1V1 = α simplex1V0
    ring
  have hL1 : L simplex1V1 = α simplex1V1 := by
    dsimp only [L, segReal]
    rw [pathToSimplex_v1]
    change (1 - (1 : ℝ)) * α simplex1V0 + (1 : ℝ) * α simplex1V1 = α simplex1V1
    ring
  have hright : pathToSimplex ⟨fun u => H (u, 1),
      H.continuous.comp (continuous_id.prodMk continuous_const)⟩ =
      ContinuousMap.const Simplex1 (α simplex1V1 : S1) := by
    ext s
    change (((1 - (stdSimplexHomeomorphUnitInterval s).1) *
        L (stdSimplexHomeomorphUnitInterval.symm 1) +
        (stdSimplexHomeomorphUnitInterval s).1 *
        α (stdSimplexHomeomorphUnitInterval.symm 1) : ℝ) : S1) = (α simplex1V1 : S1)
    rw [hv1, hL1]
    congr 1
    ring
  have hleft : pathToSimplex ⟨fun u => H (u, 0),
      H.continuous.comp (continuous_id.prodMk continuous_const)⟩ =
      ContinuousMap.const Simplex1 (α simplex1V0 : S1) := by
    ext s
    change (((1 - (stdSimplexHomeomorphUnitInterval s).1) *
        L (stdSimplexHomeomorphUnitInterval.symm 0) +
        (stdSimplexHomeomorphUnitInterval s).1 *
        α (stdSimplexHomeomorphUnitInterval.symm 0) : ℝ) : S1) = (α simplex1V0 : S1)
    rw [hv0, hL0]
    congr 1
    ring
  rw [htop, hbot, hright, hleft, cocycle_const_eq_zero, cocycle_const_eq_zero] at hsq
  dsimp only [L] at hsq
  omega

private lemma cocycle_seg_sub (c : relCocycles1 S1 0) (a b : ℝ) :
    c.1 (coeS1.comp (segReal a b)) =
      c.1 (coeS1.comp (segReal 0 b)) - c.1 (coeS1.comp (segReal 0 a)) := by
  let τ : C(Simplex2, S1) :=
    ⟨fun s => ((s.1 1 * a + s.1 2 * b : ℝ) : S1),
      continuous_quotient_mk'.comp
        ((((continuous_apply 1).comp continuous_subtype_val).mul continuous_const).add
          (((continuous_apply 2).comp continuous_subtype_val).mul continuous_const))⟩
  have hτ := c.2.2 τ
  have hf0 : τ.comp face0 = coeS1.comp (segReal a b) := by
    ext s
    change ((s.1 0 * a + s.1 1 * b : ℝ) : S1) = (((1 - s.1 1) * a + s.1 1 * b : ℝ) : S1)
    have hsum := s.2.2
    simp only [Fin.sum_univ_two] at hsum
    have hs : s.1 0 = 1 - s.1 1 := by linarith
    rw [hs]
  have hf1 : τ.comp face1 = coeS1.comp (segReal 0 b) := by
    ext s
    change (((0 : ℝ) * a + s.1 1 * b : ℝ) : S1) = (((1 - s.1 1) * 0 + s.1 1 * b : ℝ) : S1)
    congr 1
    ring
  have hf2 : τ.comp face2 = coeS1.comp (segReal 0 a) := by
    ext s
    change ((s.1 1 * a + (0 : ℝ) * b : ℝ) : S1) = (((1 - s.1 1) * 0 + s.1 1 * a : ℝ) : S1)
    congr 1
    ring
  simp only [coboundary1] at hτ
  rw [hf0, hf1, hf2] at hτ
  omega

private lemma cocycle_seg_shift_one (c : relCocycles1 S1 0) (r : ℝ) :
    c.1 (coeS1.comp (segReal r (r + 1))) = c.1 fundLoop := by
  let H : C(unitInterval × unitInterval, S1) :=
    ⟨fun p => ((p.1.1 * r + p.2.1 : ℝ) : S1),
      continuous_quotient_mk'.comp
        (((continuous_subtype_val.comp continuous_fst).mul continuous_const).add
          (continuous_subtype_val.comp continuous_snd))⟩
  have hsq := cocycle_square c H
  have htop : pathToSimplex ⟨fun t => H (1, t),
      H.continuous.comp (continuous_const.prodMk continuous_id)⟩ =
      coeS1.comp (segReal r (r + 1)) := by
    ext s
    change (((1 : ℝ) * r + s.1 1 : ℝ) : S1) = (((1 - s.1 1) * r + s.1 1 * (r + 1) : ℝ) : S1)
    congr 1
    ring
  have hbot : pathToSimplex ⟨fun t => H (0, t),
      H.continuous.comp (continuous_const.prodMk continuous_id)⟩ = fundLoop := by
    ext s
    change (((0 : ℝ) * r + s.1 1 : ℝ) : S1) = (s.1 1 : S1)
    congr 1
    ring
  have hrl : pathToSimplex ⟨fun u => H (u, 1),
        H.continuous.comp (continuous_id.prodMk continuous_const)⟩ =
      pathToSimplex ⟨fun u => H (u, 0),
        H.continuous.comp (continuous_id.prodMk continuous_const)⟩ := by
    ext s
    change ((s.1 1 * r + (1 : ℝ) : ℝ) : S1) = ((s.1 1 * r + (0 : ℝ) : ℝ) : S1)
    rw [add_zero]
    have h1 := coeS1_add_int (s.1 1 * r) 1
    rw [Int.cast_one] at h1
    exact h1
  rw [htop, hbot, hrl] at hsq
  omega

private lemma evalLoop_injective : Function.Injective evalLoop := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  refine QuotientAddGroup.induction_on u (fun c hc => ?_) hu
  change c.1 fundLoop = 0 at hc
  have hmem : c ∈ relCoboundaries1 S1 0 := by
    let F : ℝ → ℤ := fun r => c.1 (coeS1.comp (segReal 0 r))
    have hF0 : F 0 = 0 := by
      have hconst : coeS1.comp (segReal 0 0) = ContinuousMap.const Simplex1 (0 : S1) := by
        ext s
        change (((1 - s.1 1) * 0 + s.1 1 * 0 : ℝ) : S1) = (0 : S1)
        simp
      change c.1 (coeS1.comp (segReal 0 0)) = 0
      rw [hconst]
      exact c.2.1
    have hF_step : ∀ r : ℝ, F (r + 1) = F r := by
      intro r
      have h1 := cocycle_seg_sub c r (r + 1)
      have h2 := cocycle_seg_shift_one c r
      change F (r + 1) = F r
      dsimp only [F] at h1 ⊢
      omega
    have hF_int : ∀ (k : ℤ) (r : ℝ), F (r + (k : ℝ)) = F r := by
      intro k
      induction k using Int.induction_on with
      | zero => intro r; simp
      | succ n ih =>
        intro r
        have hcast : r + (((n : ℤ) + 1 : ℤ) : ℝ) = (r + ((n : ℤ) : ℝ)) + 1 := by
          push_cast; ring
        rw [hcast]
        exact (hF_step (r + ((n : ℤ) : ℝ))).trans (ih r)
      | pred n ih =>
        intro r
        have hback := hF_step (r + (-((n : ℤ) + 1) : ℤ))
        have hcalc : r + ((-((n : ℤ) + 1) : ℤ) : ℝ) + 1 = r + ((-(n : ℤ) : ℤ) : ℝ) := by
          push_cast; ring
        rw [hcalc] at hback
        have hcalc2 : r + (((-(n : ℤ) - 1 : ℤ) : ℝ)) = r + ((-((n : ℤ) + 1) : ℤ) : ℝ) := by
          push_cast; ring
        rw [hcalc2]
        exact hback.symm.trans (ih r)
    let f : S1 → ℤ := fun x => F (circleSec x)
    have hf_coe : ∀ r : ℝ, f (r : S1) = F r := by
      intro r
      dsimp only [f]
      have heq : (circleSec (r : S1) : S1) = (r : S1) := coe_circleSec (r : S1)
      rcases (coeS1_eq_iff (circleSec (r : S1)) r).mp heq with ⟨k, hk⟩
      have hcr : circleSec (r : S1) = r + (k : ℝ) := by linarith
      rw [hcr]
      exact hF_int k r
    refine ⟨f, by dsimp only [f]; rw [circleSec_zero, hF0], fun σ => ?_⟩
    rcases exists_lift_simplex1 σ with ⟨G, _, hG⟩
    have hσ : σ = coeS1.comp G := by
      ext s
      exact (congrFun hG s).symm
    rw [hσ, cocycle_lift_eq_seg c G, cocycle_seg_sub c (G simplex1V0) (G simplex1V1)]
    change F (G simplex1V1) - F (G simplex1V0) =
      f ((coeS1.comp G) simplex1V1) - f ((coeS1.comp G) simplex1V0)
    simp only [ContinuousMap.comp_apply, coeS1, ContinuousMap.coe_mk, hf_coe]
  change QuotientAddGroup.mk c = QuotientAddGroup.mk 0
  apply QuotientAddGroup.eq.mpr
  rw [add_zero]
  exact neg_mem hmem

private def s1H1Equiv : H1Red S1 0 ≃+ ℤ :=
  AddEquiv.ofBijective evalLoop
    ⟨evalLoop_injective, fun k => ⟨k • QuotientAddGroup.mk genCocycle, by
      rw [map_zsmul, evalLoop_gen]
      simp⟩⟩

private def negS1 : C(S1, S1) := ⟨Neg.neg, continuous_neg⟩

private lemma h1Pullback_negS1 (u : H1Red S1 0) :
    h1Pullback (0 : S1) (0 : S1) negS1 neg_zero u = -u := by
  have hgen : evalLoop (h1Pullback (0 : S1) (0 : S1) negS1 neg_zero
      (QuotientAddGroup.mk genCocycle)) = -1 := by
    change genVal (negS1.comp fundLoop) = -1
    let L : C(Simplex1, ℝ) :=
      pathToSimplex ⟨fun t => -t.1, continuous_subtype_val.neg⟩
    have hL : ((↑) : ℝ → S1) ∘ L = negS1.comp fundLoop := by
      funext s
      exact map_neg (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
        (stdSimplexHomeomorphUnitInterval s).1
    have h := genVal_spec (negS1.comp fundLoop) L hL
    have hv0 : (negS1.comp fundLoop) simplex1V0 = (0 : S1) := by
      change -(fundLoop simplex1V0) = 0
      rw [fundLoop_v0, neg_zero]
    have hv1 : (negS1.comp fundLoop) simplex1V1 = (0 : S1) := by
      change -(fundLoop simplex1V1) = 0
      rw [fundLoop_v1, neg_zero]
    have hL0 : L simplex1V0 = 0 := by
      have h0 := pathToSimplex_v0 ⟨fun t : unitInterval => -t.1, continuous_subtype_val.neg⟩
      change L simplex1V0 = -(0 : ℝ) at h0
      linarith
    have hL1 : L simplex1V1 = -1 := by
      have h1 := pathToSimplex_v1 ⟨fun t : unitInterval => -t.1, continuous_subtype_val.neg⟩
      change L simplex1V1 = -(1 : ℝ) at h1
      exact h1
    rw [hv0, hv1, hL0, hL1, circleSec_zero] at h
    have hcast : ((genVal (negS1.comp fundLoop) : ℤ) : ℝ) = (-1 : ℤ) := by
      push_cast; linarith
    exact Int.cast_injective hcast
  have hu : u = evalLoop u • QuotientAddGroup.mk genCocycle := by
    apply evalLoop_injective
    rw [map_zsmul, evalLoop_gen]
    simp
  apply evalLoop_injective
  rw [hu, map_zsmul, map_zsmul, map_neg, map_zsmul, hgen, evalLoop_gen]
  simp

-- ============================================================================
-- Section 4: Homeomorphism StdLineThom = AddCircle 1 and Reflection on Th(R)
-- ============================================================================

private def stdToS1Raw : StdDisk ⊕ Unit → S1
  | Sum.inl s => (((s.1 + 1) / 2 : ℝ) : S1)
  | Sum.inr () => 0

private lemma stdToS1Raw_respects {a b : StdDisk ⊕ Unit}
    (h : thomRel stdLineIsSphere a b) : stdToS1Raw a = stdToS1Raw b := by
  have hsphere : ∀ s : StdDisk, stdLineIsSphere s → stdToS1Raw (Sum.inl s) = 0 := by
    intro s hs
    change (((s.1 + 1) / 2 : ℝ) : S1) = (0 : S1)
    rw [coeS1_eq_zero_iff]
    rcases (abs_eq zero_le_one).mp hs with h1 | h1
    · exact ⟨1, by linarith⟩
    · exact ⟨0, by linarith⟩
  cases a with
  | inl s₁ =>
    cases b with
    | inl s₂ =>
      rcases h with rfl | ⟨h₁, h₂⟩
      · rfl
      · rw [hsphere s₁ h₁, hsphere s₂ h₂]
    | inr u =>
      cases u
      exact hsphere s₁ h
  | inr u =>
    cases u
    cases b with
    | inl s₂ => exact (hsphere s₂ h).symm
    | inr u' => cases u'; rfl

private def stdToS1Fun : StdLineThom → S1 :=
  Quotient.lift stdToS1Raw (fun _ _ h => stdToS1Raw_respects h)

private lemma continuous_stdToS1Fun : Continuous stdToS1Fun := by
  refine continuous_coinduced_dom.mpr ?_
  refine continuous_sum_dom.mpr ⟨?_, continuous_const⟩
  exact continuous_quotient_mk'.comp
    ((continuous_subtype_val.add continuous_const).div_const 2)

private lemma bijective_stdToS1Fun : Function.Bijective stdToS1Fun := by
  constructor
  · intro x y hxy
    refine Quotient.inductionOn₂ x y (fun a b hab => ?_) hxy
    apply Quotient.sound
    cases a with
    | inl s₁ =>
      cases b with
      | inl s₂ =>
        change (((s₁.1 + 1) / 2 : ℝ) : S1) = (((s₂.1 + 1) / 2 : ℝ) : S1) at hab
        rcases (coeS1_eq_iff _ _).mp hab with ⟨k, hk⟩
        have hdiff : (s₁.1 - s₂.1) / 2 = (k : ℝ) := by linarith
        have hk_ge : (-1 : ℝ) ≤ (k : ℝ) := by linarith [s₁.2.1, s₂.2.2]
        have hk_le : (k : ℝ) ≤ (1 : ℝ) := by linarith [s₁.2.2, s₂.2.1]
        have hk_ge' : (-1 : ℤ) ≤ k := by exact_mod_cast hk_ge
        have hk_le' : k ≤ (1 : ℤ) := by exact_mod_cast hk_le
        have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
        rcases hcases with rfl | rfl | rfl
        · right
          have hs1 : s₁.1 = -1 := by push_cast at hdiff; linarith [s₁.2.1, s₂.2.2]
          have hs2 : s₂.1 = 1 := by push_cast at hdiff; linarith [s₁.2.1, s₂.2.2]
          exact ⟨by change |s₁.1| = 1; rw [hs1]; norm_num,
            by change |s₂.1| = 1; rw [hs2]; norm_num⟩
        · left
          ext
          push_cast at hdiff
          linarith
        · right
          have hs1 : s₁.1 = 1 := by push_cast at hdiff; linarith [s₁.2.2, s₂.2.1]
          have hs2 : s₂.1 = -1 := by push_cast at hdiff; linarith [s₁.2.2, s₂.2.1]
          exact ⟨by change |s₁.1| = 1; rw [hs1]; norm_num,
            by change |s₂.1| = 1; rw [hs2]; norm_num⟩
      | inr u =>
        cases u
        change (((s₁.1 + 1) / 2 : ℝ) : S1) = (0 : S1) at hab
        rcases (coeS1_eq_zero_iff _).mp hab with ⟨k, hk⟩
        have hk_ge : (0 : ℝ) ≤ (k : ℝ) := by linarith [s₁.2.1]
        have hk_le : (k : ℝ) ≤ (1 : ℝ) := by linarith [s₁.2.2]
        have hk_ge' : (0 : ℤ) ≤ k := by exact_mod_cast hk_ge
        have hk_le' : k ≤ (1 : ℤ) := by exact_mod_cast hk_le
        have hcases : k = 0 ∨ k = 1 := by omega
        rcases hcases with rfl | rfl
        · have hs1 : s₁.1 = -1 := by push_cast at hk; linarith
          change |s₁.1| = 1; rw [hs1]; norm_num
        · have hs1 : s₁.1 = 1 := by push_cast at hk; linarith
          change |s₁.1| = 1; rw [hs1]; norm_num
    | inr u =>
      cases u
      cases b with
      | inl s₂ =>
        change (0 : S1) = (((s₂.1 + 1) / 2 : ℝ) : S1) at hab
        rcases (coeS1_eq_zero_iff _).mp hab.symm with ⟨k, hk⟩
        have hk_ge : (0 : ℝ) ≤ (k : ℝ) := by linarith [s₂.2.1]
        have hk_le : (k : ℝ) ≤ (1 : ℝ) := by linarith [s₂.2.2]
        have hk_ge' : (0 : ℤ) ≤ k := by exact_mod_cast hk_ge
        have hk_le' : k ≤ (1 : ℤ) := by exact_mod_cast hk_le
        have hcases : k = 0 ∨ k = 1 := by omega
        rcases hcases with rfl | rfl
        · have hs2 : s₂.1 = -1 := by push_cast at hk; linarith
          change |s₂.1| = 1; rw [hs2]; norm_num
        · have hs2 : s₂.1 = 1 := by push_cast at hk; linarith
          change |s₂.1| = 1; rw [hs2]; norm_num
      | inr u' =>
        cases u'
        trivial
  · intro y
    let r : ℝ := Int.fract (Quotient.out y)
    have hr0 : 0 ≤ r := Int.fract_nonneg _
    have hr1 : r < 1 := Int.fract_lt_one _
    let s : StdDisk := ⟨2 * r - 1, by linarith, by linarith⟩
    refine ⟨Quotient.mk (thomSetoid stdLineIsSphere) (Sum.inl s), ?_⟩
    change (((2 * r - 1 + 1) / 2 : ℝ) : S1) = y
    have hcalc : (2 * r - 1 + 1) / 2 = r := by ring
    rw [hcalc]
    have hfract : (r : S1) = ((Quotient.out y : ℝ) : S1) := by
      rw [coeS1_eq_iff]
      refine ⟨-⌊Quotient.out y⌋, ?_⟩
      change Int.fract (Quotient.out y) - Quotient.out y = _
      rw [Int.fract]
      push_cast
      ring
    rw [hfract]
    exact Quotient.out_eq y

private def stdLineThomHomeoS1 : StdLineThom ≃ₜ S1 :=
  continuous_stdToS1Fun.homeoOfEquivCompactToT2 (f := Equiv.ofBijective stdToS1Fun bijective_stdToS1Fun)

private lemma stdLineThomHomeoS1_base :
    stdLineThomHomeoS1 (thomBase stdLineIsSphere) = 0 := rfl

private def stdLineH1Equiv : H1Red StdLineThom (thomBase stdLineIsSphere) ≃+ ℤ :=
  (h1EquivOfHomeo (thomBase stdLineIsSphere) (0 : S1)
    stdLineThomHomeoS1 stdLineThomHomeoS1_base).symm.trans s1H1Equiv

private def stdGen : H1Red StdLineThom (thomBase stdLineIsSphere) :=
  stdLineH1Equiv.symm 1

private lemma stdGen_isGenerator : IsInfiniteCyclicGenerator stdGen := by
  have h1 : IsInfiniteCyclicGenerator (1 : ℤ) :=
    ⟨fun k => ⟨k, by simp⟩, fun k hk => by simpa using hk⟩
  exact isInfiniteCyclicGenerator_of_addEquiv stdLineH1Equiv.symm h1

private def stdReflect : C(StdLineThom, StdLineThom) :=
  thomQuotMap
    ⟨fun s => ⟨-s.1, by linarith [s.2.2], by linarith [s.2.1]⟩,
      Continuous.subtype_mk continuous_subtype_val.neg _⟩
    (fun s hs => by simpa [stdLineIsSphere, abs_neg] using hs)

private lemma stdReflect_base :
    stdReflect (thomBase stdLineIsSphere) = thomBase stdLineIsSphere := rfl

private lemma h1Pullback_stdReflect (u : H1Red StdLineThom (thomBase stdLineIsSphere)) :
    h1Pullback (thomBase stdLineIsSphere) (thomBase stdLineIsSphere) stdReflect rfl u = -u := by
  let e := h1EquivOfHomeo (thomBase stdLineIsSphere) (0 : S1)
    stdLineThomHomeoS1 stdLineThomHomeoS1_base
  have hcomm : ∀ z : StdLineThom,
      ((homeoCont stdLineThomHomeoS1).comp stdReflect) z =
        (negS1.comp (homeoCont stdLineThomHomeoS1)) z := by
    intro z
    refine Quotient.inductionOn z fun a => ?_
    cases a with
    | inl s =>
      change (((-s.1 + 1) / 2 : ℝ) : S1) = -(((s.1 + 1) / 2 : ℝ) : S1)
      have hneg : -(((s.1 + 1) / 2 : ℝ) : S1) = ((-((s.1 + 1) / 2) : ℝ) : S1) :=
        (map_neg (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) ((s.1 + 1) / 2)).symm
      rw [hneg, coeS1_eq_iff]
      exact ⟨1, by ring⟩
    | inr u =>
      cases u
      exact neg_zero.symm
  have hpull : h1Pullback (thomBase stdLineIsSphere) (0 : S1)
      ((homeoCont stdLineThomHomeoS1).comp stdReflect) rfl (e.symm u) =
      h1Pullback (thomBase stdLineIsSphere) (0 : S1)
        (negS1.comp (homeoCont stdLineThomHomeoS1)) neg_zero (e.symm u) :=
    h1Pullback_congr (thomBase stdLineIsSphere) (0 : S1)
      ((homeoCont stdLineThomHomeoS1).comp stdReflect)
      (negS1.comp (homeoCont stdLineThomHomeoS1)) hcomm rfl neg_zero (e.symm u)
  rw [h1Pullback_comp (thomBase stdLineIsSphere) (thomBase stdLineIsSphere) (0 : S1)
      stdReflect stdReflect_base (homeoCont stdLineThomHomeoS1)
      stdLineThomHomeoS1_base rfl (e.symm u),
    h1Pullback_comp (thomBase stdLineIsSphere) (0 : S1) (0 : S1)
      (homeoCont stdLineThomHomeoS1) stdLineThomHomeoS1_base negS1
      neg_zero neg_zero (e.symm u)] at hpull
  have heu : h1Pullback (thomBase stdLineIsSphere) (0 : S1) (homeoCont stdLineThomHomeoS1)
      stdLineThomHomeoS1_base (e.symm u) = u := e.apply_symm_apply u
  rw [heu, h1Pullback_negS1, map_neg, heu] at hpull
  exact hpull

-- ============================================================================
-- Section 5: Geometry of bundleA and bundleB (Norms, Trivializations, Projections)
-- ============================================================================

private lemma norm_e0 : ‖e0‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [e0, Fin.sum_univ_two]

private lemma norm_rotVec (t : ℝ) : ‖rotVec t‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [rotVec, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

private lemma rotVec_zero : rotVec 0 = e0 := by
  ext i
  fin_cases i <;> simp [rotVec, e0]

private lemma rotVec_one : rotVec 1 = -e0 := by
  ext i
  fin_cases i <;> simp [rotVec, e0]

private lemma span_neg_e0 : Submodule.span ℝ {-e0} = Submodule.span ℝ {e0} := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.neg_mem _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    simpa using Submodule.neg_mem (Submodule.span ℝ {-e0}) (Submodule.subset_span rfl)

private lemma continuous_rotVec : Continuous (fun t : unitInterval => rotVec t.1) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
  · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)

private lemma inner_unit_smul {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (r : ℝ) :
    inner ℝ v (r • v) = r := by
  rw [inner_smul_right, real_inner_self_eq_norm_sq, hv]
  ring

private lemma mem_span_unit_iff {n : ℕ} {v w : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (hw : w ∈ Submodule.span ℝ {v}) :
    w = (inner ℝ v w) • v ∧ |inner ℝ v w| = ‖w‖ := by
  rcases Submodule.mem_span_singleton.mp hw with ⟨r, rfl⟩
  rw [inner_unit_smul hv r, norm_smul, Real.norm_eq_abs, hv, mul_one]
  exact ⟨rfl, rfl⟩

/-- Typed alias of e0 in bundleA's ambient Euclidean space. -/
private def e0A : EuclideanSpace ℝ (Fin bundleA.dim) := e0

/-- Typed alias of rotVec in bundleB's ambient Euclidean space. -/
private def rotVecB (t : unitInterval) : EuclideanSpace ℝ (Fin bundleB.dim) := rotVec t.1

private lemma norm_e0A : ‖e0A‖ = 1 := norm_e0

private lemma norm_rotVecB (t : unitInterval) : ‖rotVecB t‖ = 1 := norm_rotVec t.1

private lemma continuous_rotVecB : Continuous rotVecB := continuous_rotVec

/-- Global frame projection Th(bundleA) -> Th(R), (t, w) |-> <e0, w>. -/
private def projA : C(ThomSpace bundleA, StdLineThom) :=
  let diskMap : DiskBundle bundleA → StdDisk := fun p =>
    ⟨inner ℝ e0A p.1.2,
      abs_le.mp ((mem_span_unit_iff norm_e0A p.2.1).2.trans_le p.2.2)⟩
  thomQuotMap
    ⟨diskMap,
      Continuous.subtype_mk
        (continuous_const.inner (continuous_snd.comp continuous_subtype_val))
        (fun p => (diskMap p).2)⟩
    (fun p hp => by
      change |inner ℝ e0A p.1.2| = 1
      rw [(mem_span_unit_iff norm_e0A p.2.1).2]
      exact hp)

/-- Global frame projection Th(bundleB) -> Th(R), (t, w) |-> <rotVec t, w>. -/
private def projB : C(ThomSpace bundleB, StdLineThom) :=
  let diskMap : DiskBundle bundleB → StdDisk := fun p =>
    ⟨inner ℝ (rotVecB p.1.1) p.1.2,
      abs_le.mp ((mem_span_unit_iff (norm_rotVecB p.1.1) p.2.1).2.trans_le p.2.2)⟩
  thomQuotMap
    ⟨diskMap,
      Continuous.subtype_mk
        ((continuous_rotVecB.comp (continuous_fst.comp continuous_subtype_val)).inner
          (continuous_snd.comp continuous_subtype_val))
        (fun p => (diskMap p).2)⟩
    (fun p hp => by
      change |inner ℝ (rotVecB p.1.1) p.1.2| = 1
      rw [(mem_span_unit_iff (norm_rotVecB p.1.1) p.2.1).2]
      exact hp)

/-- Homeomorphism between any fiber Thom space of a unit-spanned line and StdLineThom. -/
private def fiberHomeoStd {X : Type} [TopologicalSpace X] (E : EuclideanLineBundle X)
    (x : X) (v : EuclideanSpace ℝ (Fin E.dim)) (hv : ‖v‖ = 1)
    (hspan : E.fiber x = Submodule.span ℝ {v}) :
    FiberThom E x ≃ₜ StdLineThom :=
  let toDisk : FiberDisk E x → StdDisk := fun w =>
    ⟨inner ℝ v w.1,
      abs_le.mp ((mem_span_unit_iff hv (hspan ▸ w.2.1)).2.trans_le w.2.2)⟩
  let toF : C(FiberThom E x, StdLineThom) :=
    thomQuotMap
      ⟨toDisk,
        Continuous.subtype_mk (continuous_const.inner continuous_subtype_val)
          (fun w => (toDisk w).2)⟩
      (fun w hw => by
        change |inner ℝ v w.1| = 1
        rw [(mem_span_unit_iff hv (hspan ▸ w.2.1)).2]
        exact hw)
  let invDisk : StdDisk → FiberDisk E x := fun s =>
    ⟨s.1 • v,
      by rw [hspan]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl),
      by rw [norm_smul, Real.norm_eq_abs, hv, mul_one]; exact abs_le.mpr s.2⟩
  let invF : C(StdLineThom, FiberThom E x) :=
    thomQuotMap
      ⟨invDisk,
        Continuous.subtype_mk (continuous_subtype_val.smul continuous_const)
          (fun s => (invDisk s).2)⟩
      (fun s hs => by
        change ‖s.1 • v‖ = 1
        rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
        exact hs)
  { toFun := toF
    invFun := invF
    left_inv := fun z => Quotient.inductionOn z fun a => by
      cases a with
      | inl w =>
        apply congrArg (Quotient.mk (thomSetoid (fiberIsSphere E x)))
        apply congrArg Sum.inl
        apply Subtype.ext
        change (inner ℝ v w.1) • v = w.1
        exact (mem_span_unit_iff hv (hspan ▸ w.2.1)).1.symm
      | inr u => cases u; rfl
    right_inv := fun z => Quotient.inductionOn z fun a => by
      cases a with
      | inl s =>
        apply congrArg (Quotient.mk (thomSetoid stdLineIsSphere))
        apply congrArg Sum.inl
        apply Subtype.ext
        change inner ℝ v (s.1 • v) = s.1
        exact inner_unit_smul hv s.1
      | inr u => cases u; rfl
    continuous_toFun := toF.continuous
    continuous_invFun := invF.continuous }

private def thomClassA : H1Red (ThomSpace bundleA) (thomBase (isSphere bundleA)) :=
  h1Pullback (thomBase (isSphere bundleA)) (thomBase stdLineIsSphere) projA rfl stdGen

private def thomClassB : H1Red (ThomSpace bundleB) (thomBase (isSphere bundleB)) :=
  h1Pullback (thomBase (isSphere bundleB)) (thomBase stdLineIsSphere) projB rfl stdGen

private lemma projA_base : projA (thomBase (isSphere bundleA)) = thomBase stdLineIsSphere := rfl
private lemma projB_base : projB (thomBase (isSphere bundleB)) = thomBase stdLineIsSphere := rfl
private lemma fiberThomIncl_base {X : Type} [TopologicalSpace X] (E : EuclideanLineBundle X) (x : X) :
    fiberThomIncl E x (thomBase (fiberIsSphere E x)) = thomBase (isSphere E) := rfl
private lemma endpointPullbackThomA0_base :
    endpointPullbackThomA0 (thomBase (endpointIsSphere 0)) = thomBase (isSphere bundleA) := rfl
private lemma endpointPullbackThomB0_base :
    endpointPullbackThomB0 (thomBase (endpointIsSphere 0)) = thomBase (isSphere bundleB) := rfl
private lemma endpointPullbackThomA1_base :
    endpointPullbackThomA1 (thomBase (endpointIsSphere 1)) = thomBase (isSphere bundleA) := rfl
private lemma endpointPullbackThomB1_base :
    endpointPullbackThomB1 (thomBase (endpointIsSphere 1)) = thomBase (isSphere bundleB) := rfl

private lemma isIntegralThomClass_thomClassA : IsIntegralThomClass bundleA thomClassA := by
  intro t
  rw [thomClassA]
  have hb : (projA.comp (fiberThomIncl bundleA t)) (thomBase (fiberIsSphere bundleA t)) =
      thomBase stdLineIsSphere := comp_base (fiberThomIncl_base bundleA t) projA_base
  rw [← h1Pullback_comp (thomBase (fiberIsSphere bundleA t)) (thomBase (isSphere bundleA))
      (thomBase stdLineIsSphere) (fiberThomIncl bundleA t) rfl projA rfl hb stdGen]
  let e := fiberHomeoStd bundleA t e0A norm_e0A rfl
  have hcomp : ∀ z, (projA.comp (fiberThomIncl bundleA t)) z = (homeoCont e) z := fun z =>
    Quotient.inductionOn z fun a => by cases a <;> rfl
  rw [h1Pullback_congr (thomBase (fiberIsSphere bundleA t)) (thomBase stdLineIsSphere)
      (projA.comp (fiberThomIncl bundleA t)) (homeoCont e) hcomp hb rfl stdGen]
  exact isInfiniteCyclicGenerator_of_addEquiv
    (h1EquivOfHomeo (thomBase (fiberIsSphere bundleA t)) (thomBase stdLineIsSphere) e rfl)
    stdGen_isGenerator

private lemma isIntegralThomClass_thomClassB : IsIntegralThomClass bundleB thomClassB := by
  intro t
  rw [thomClassB]
  have hb : (projB.comp (fiberThomIncl bundleB t)) (thomBase (fiberIsSphere bundleB t)) =
      thomBase stdLineIsSphere := comp_base (fiberThomIncl_base bundleB t) projB_base
  rw [← h1Pullback_comp (thomBase (fiberIsSphere bundleB t)) (thomBase (isSphere bundleB))
      (thomBase stdLineIsSphere) (fiberThomIncl bundleB t) rfl projB rfl hb stdGen]
  let e := fiberHomeoStd bundleB t (rotVecB t) (norm_rotVecB t) rfl
  have hcomp : ∀ z, (projB.comp (fiberThomIncl bundleB t)) z = (homeoCont e) z := fun z =>
    Quotient.inductionOn z fun a => by cases a <;> rfl
  rw [h1Pullback_congr (thomBase (fiberIsSphere bundleB t)) (thomBase stdLineIsSphere)
      (projB.comp (fiberThomIncl bundleB t)) (homeoCont e) hcomp hb rfl stdGen]
  exact isInfiniteCyclicGenerator_of_addEquiv
    (h1EquivOfHomeo (thomBase (fiberIsSphere bundleB t)) (thomBase stdLineIsSphere) e rfl)
    stdGen_isGenerator

private lemma isIntegralThomClass_neg {X : Type} [TopologicalSpace X]
    {E : EuclideanLineBundle X} {u : H1Red (ThomSpace E) (thomBase (isSphere E))}
    (hu : IsIntegralThomClass E u) : IsIntegralThomClass E (-u) := by
  intro x
  rw [map_neg]
  exact isInfiniteCyclicGenerator_neg (hu x)

-- ============================================================================
-- Section 6: Endpoint Pullbacks, Non-Vacuousness, and Sharp Contradiction
-- ============================================================================

private lemma fiberProdSet_pt0_A : FiberProdSet pt0 bundleA = endpointFiberSet 0 := by
  ext q
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩

private lemma fiberProdSet_pt0_B : FiberProdSet pt0 bundleB = endpointFiberSet 0 := by
  ext q
  change (0 = q.2.1 ∧ q.2.2 ∈ Submodule.span ℝ {rotVec q.2.1.1}) ↔
    (q.2.1 = 0 ∧ q.2.2 ∈ Submodule.span ℝ {e0})
  constructor
  · rintro ⟨ht, hw⟩
    refine ⟨ht.symm, ?_⟩
    rw [← ht] at hw
    change q.2.2 ∈ Submodule.span ℝ {rotVec (0 : ℝ)} at hw
    rwa [rotVec_zero] at hw
  · rintro ⟨ht, hw⟩
    refine ⟨ht.symm, ?_⟩
    rw [ht]
    change q.2.2 ∈ Submodule.span ℝ {rotVec (0 : ℝ)}
    rwa [rotVec_zero]

private lemma fiberProdSet_pt1_A : FiberProdSet pt1 bundleA = endpointFiberSet 1 := by
  ext q
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩

private lemma fiberProdSet_pt1_B : FiberProdSet pt1 bundleB = endpointFiberSet 1 := by
  ext q
  change (1 = q.2.1 ∧ q.2.2 ∈ Submodule.span ℝ {rotVec q.2.1.1}) ↔
    (q.2.1 = 1 ∧ q.2.2 ∈ Submodule.span ℝ {e0})
  constructor
  · rintro ⟨ht, hw⟩
    refine ⟨ht.symm, ?_⟩
    rw [← ht] at hw
    change q.2.2 ∈ Submodule.span ℝ {rotVec (1 : ℝ)} at hw
    rwa [rotVec_one, span_neg_e0] at hw
  · rintro ⟨ht, hw⟩
    refine ⟨ht.symm, ?_⟩
    rw [ht]
    change q.2.2 ∈ Submodule.span ℝ {rotVec (1 : ℝ)}
    rwa [rotVec_one, span_neg_e0]

private lemma endpointFiberSet_ne : endpointFiberSet 0 ≠ endpointFiberSet 1 := by
  intro h
  have hmem : ((), (0, (0 : EuclideanSpace ℝ (Fin 2)))) ∈ endpointFiberSet 0 :=
    ⟨rfl, Submodule.zero_mem _⟩
  rw [h] at hmem
  have h01 : (0 : ℝ) = 1 := congrArg Subtype.val hmem.1
  linarith

/-- Standard trivialization map Th(R) -> EndpointThom t, s |-> ((), (t, s * e0)). -/
private def stdToEndpoint (t : unitInterval) : C(StdLineThom, EndpointThom t) :=
  thomQuotMap
    ⟨fun s =>
      ⟨((), (t, s.1 • e0)),
        ⟨rfl, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩,
        by
          rw [norm_smul, Real.norm_eq_abs, norm_e0, mul_one]
          exact abs_le.mpr s.2⟩,
      Continuous.subtype_mk
        (continuous_const.prodMk
          (continuous_const.prodMk (continuous_subtype_val.smul continuous_const))) _⟩
    (fun s hs => by
      change ‖s.1 • e0‖ = 1
      rw [norm_smul, Real.norm_eq_abs, norm_e0, mul_one]
      exact hs)

private lemma endpoint_compat_0 :
    h1Pullback (thomBase (endpointIsSphere 0)) (thomBase (isSphere bundleA))
      endpointPullbackThomA0 rfl thomClassA =
    h1Pullback (thomBase (endpointIsSphere 0)) (thomBase (isSphere bundleB))
      endpointPullbackThomB0 rfl thomClassB := by
  have hbA : (projA.comp endpointPullbackThomA0) (thomBase (endpointIsSphere 0)) =
      thomBase stdLineIsSphere := comp_base endpointPullbackThomA0_base projA_base
  have hbB : (projB.comp endpointPullbackThomB0) (thomBase (endpointIsSphere 0)) =
      thomBase stdLineIsSphere := comp_base endpointPullbackThomB0_base projB_base
  have hcomp : ∀ z, (projA.comp endpointPullbackThomA0) z =
      (projB.comp endpointPullbackThomB0) z := fun z =>
    Quotient.inductionOn z fun a => by
      cases a with
      | inl q =>
        apply congrArg (Quotient.mk (thomSetoid stdLineIsSphere))
        apply congrArg Sum.inl
        apply Subtype.ext
        change inner ℝ e0 q.1.2.2 = inner ℝ (rotVec q.1.2.1.1) q.1.2.2
        have ht : q.1.2.1 = 0 := q.2.1.1
        rw [ht]
        change inner ℝ e0 q.1.2.2 = inner ℝ (rotVec (0 : ℝ)) q.1.2.2
        rw [rotVec_zero]
      | inr u => cases u; exact hbA.trans hbB.symm
  rw [thomClassA, thomClassB]
  rw [← h1Pullback_comp (thomBase (endpointIsSphere 0)) (thomBase (isSphere bundleA))
      (thomBase stdLineIsSphere) endpointPullbackThomA0 rfl projA rfl hbA stdGen,
      ← h1Pullback_comp (thomBase (endpointIsSphere 0)) (thomBase (isSphere bundleB))
      (thomBase stdLineIsSphere) endpointPullbackThomB0 rfl projB rfl hbB stdGen]
  exact h1Pullback_congr (thomBase (endpointIsSphere 0)) (thomBase stdLineIsSphere)
    (projA.comp endpointPullbackThomA0) (projB.comp endpointPullbackThomB0)
    hcomp hbA hbB stdGen

private lemma endpoint_compat_1 :
    h1Pullback (thomBase (endpointIsSphere 1)) (thomBase (isSphere bundleA))
      endpointPullbackThomA1 rfl thomClassA =
    h1Pullback (thomBase (endpointIsSphere 1)) (thomBase (isSphere bundleB))
      endpointPullbackThomB1 rfl (-thomClassB) := by
  have hbA : (projA.comp endpointPullbackThomA1) (thomBase (endpointIsSphere 1)) =
      thomBase stdLineIsSphere := comp_base endpointPullbackThomA1_base projA_base
  have hbB : (projB.comp endpointPullbackThomB1) (thomBase (endpointIsSphere 1)) =
      thomBase stdLineIsSphere := comp_base endpointPullbackThomB1_base projB_base
  have hbRA : (stdReflect.comp (projA.comp endpointPullbackThomA1)) (thomBase (endpointIsSphere 1)) =
      thomBase stdLineIsSphere := comp_base hbA stdReflect_base
  have hcomp : ∀ z, (projB.comp endpointPullbackThomB1) z =
      (stdReflect.comp (projA.comp endpointPullbackThomA1)) z := fun z =>
    Quotient.inductionOn z fun a => by
      cases a with
      | inl q =>
        apply congrArg (Quotient.mk (thomSetoid stdLineIsSphere))
        apply congrArg Sum.inl
        apply Subtype.ext
        change inner ℝ (rotVec q.1.2.1.1) q.1.2.2 = -inner ℝ e0 q.1.2.2
        have ht : q.1.2.1 = 1 := q.2.1.1
        rw [ht]
        change inner ℝ (rotVec (1 : ℝ)) q.1.2.2 = -inner ℝ e0 q.1.2.2
        rw [rotVec_one, inner_neg_left]
      | inr u => cases u; exact hbB.trans hbRA.symm
  rw [map_neg, thomClassA, thomClassB]
  rw [← h1Pullback_comp (thomBase (endpointIsSphere 1)) (thomBase (isSphere bundleA))
      (thomBase stdLineIsSphere) endpointPullbackThomA1 rfl projA rfl hbA stdGen,
      ← h1Pullback_comp (thomBase (endpointIsSphere 1)) (thomBase (isSphere bundleB))
      (thomBase stdLineIsSphere) endpointPullbackThomB1 rfl projB rfl hbB stdGen]
  rw [h1Pullback_congr (thomBase (endpointIsSphere 1)) (thomBase stdLineIsSphere)
      (projB.comp endpointPullbackThomB1) (stdReflect.comp (projA.comp endpointPullbackThomA1))
      hcomp hbB hbRA stdGen]
  rw [h1Pullback_comp (thomBase (endpointIsSphere 1)) (thomBase stdLineIsSphere)
      (thomBase stdLineIsSphere) (projA.comp endpointPullbackThomA1) hbA stdReflect
      stdReflect_base hbRA stdGen,
      h1Pullback_stdReflect, map_neg, neg_neg]

/-- Continuity helper for maps out of X x (Y + Z). -/
private lemma continuous_prod_sum {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] {f : X × (Y ⊕ Z) → W}
    (hl : Continuous fun p : X × Y => f (p.1, Sum.inl p.2))
    (hr : Continuous fun p : X × Z => f (p.1, Sum.inr p.2)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro p
  rcases p with ⟨x, y | z⟩
  · have hopen : IsOpen ((Set.univ : Set X) ×ˢ (Set.range (Sum.inl : Y → Y ⊕ Z))) :=
      isOpen_univ.prod isOpen_range_inl
    have hmem : (x, (Sum.inl y : Y ⊕ Z)) ∈ (Set.univ : Set X) ×ˢ Set.range Sum.inl :=
      ⟨Set.mem_univ x, ⟨y, rfl⟩⟩
    let g : Y ⊕ Z → Y := Sum.elim id (fun _ => y)
    have hg : Continuous g := continuous_sum_dom.mpr ⟨continuous_id, continuous_const⟩
    have hcont_l : Continuous (fun q : X × (Y ⊕ Z) => f (q.1, Sum.inl (g q.2))) :=
      hl.comp (continuous_fst.prodMk (hg.comp continuous_snd))
    refine (hcont_l.continuousAt).congr ?_
    filter_upwards [hopen.mem_nhds hmem] with q hq
    rcases q with ⟨x', b⟩
    rcases hq.2 with ⟨y', hy'⟩
    dsimp only at hy'
    rw [← hy']
    rfl
  · have hopen : IsOpen ((Set.univ : Set X) ×ˢ (Set.range (Sum.inr : Z → Y ⊕ Z))) :=
      isOpen_univ.prod isOpen_range_inr
    have hmem : (x, (Sum.inr z : Y ⊕ Z)) ∈ (Set.univ : Set X) ×ˢ Set.range Sum.inr :=
      ⟨Set.mem_univ x, ⟨z, rfl⟩⟩
    let g : Y ⊕ Z → Z := Sum.elim (fun _ => z) id
    have hg : Continuous g := continuous_sum_dom.mpr ⟨continuous_const, continuous_id⟩
    have hcont_r : Continuous (fun q : X × (Y ⊕ Z) => f (q.1, Sum.inr (g q.2))) :=
      hr.comp (continuous_fst.prodMk (hg.comp continuous_snd))
    refine (hcont_r.continuousAt).congr ?_
    filter_upwards [hopen.mem_nhds hmem] with q hq
    rcases q with ⟨x', b⟩
    rcases hq.2 with ⟨z', hz'⟩
    dsimp only at hz'
    rw [← hz']
    rfl

/-- Pointed homotopy H_A : [0, 1] x Th(R) -> Th(bundleA), (t, s) |-> (t, s * e0). -/
private def homotopyA : C(unitInterval × StdLineThom, ThomSpace bundleA) :=
  let diskOf : unitInterval × StdDisk → DiskBundle bundleA := fun q =>
    ⟨(q.1, q.2.1 • e0A),
      show q.2.1 • e0 ∈ Submodule.span ℝ {e0} from
        Submodule.smul_mem _ _ (Submodule.subset_span rfl),
      by
        change ‖q.2.1 • e0‖ ≤ 1
        rw [norm_smul, Real.norm_eq_abs, norm_e0, mul_one]
        exact abs_le.mpr q.2.2⟩
  let raw : unitInterval × (StdDisk ⊕ Unit) → ThomSpace bundleA := fun p =>
    match p.2 with
    | Sum.inl s => Quotient.mk (thomSetoid (isSphere bundleA)) (Sum.inl (diskOf (p.1, s)))
    | Sum.inr () => thomBase (isSphere bundleA)
  let fn : unitInterval × StdLineThom → ThomSpace bundleA := fun p =>
    Quotient.liftOn p.2 (fun a => raw (p.1, a)) (fun a b hab => by
      cases a with
      | inl s₁ =>
        cases b with
        | inl s₂ =>
          rcases hab with rfl | ⟨h₁, h₂⟩
          · rfl
          · apply Quotient.sound
            right
            exact ⟨by change ‖s₁.1 • e0‖ = 1; rw [norm_smul, Real.norm_eq_abs, norm_e0, mul_one]; exact h₁,
              by change ‖s₂.1 • e0‖ = 1; rw [norm_smul, Real.norm_eq_abs, norm_e0, mul_one]; exact h₂⟩
        | inr u =>
          cases u
          apply Quotient.sound
          change ‖s₁.1 • e0‖ = 1
          rw [norm_smul, Real.norm_eq_abs, norm_e0, mul_one]
          exact hab
      | inr u =>
        cases u
        cases b with
        | inl s₂ =>
          apply Quotient.sound
          change ‖s₂.1 • e0‖ = 1
          rw [norm_smul, Real.norm_eq_abs, norm_e0, mul_one]
          exact hab
        | inr u' => cases u'; rfl)
  ⟨fn,
    isQuotientMap_quotient_mk'.continuous_lift_prod_right (by
      refine continuous_prod_sum ?_ continuous_const
      refine continuous_quot_mk.comp (continuous_inl.comp ?_)
      exact Continuous.subtype_mk
        (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).smul continuous_const))
        (fun q => (diskOf q).2))⟩

/-- Pointed homotopy H_B : [0, 1] x Th(R) -> Th(bundleB), (t, s) |-> (t, s * rotVec t). -/
private def homotopyB : C(unitInterval × StdLineThom, ThomSpace bundleB) :=
  let diskOf : unitInterval × StdDisk → DiskBundle bundleB := fun q =>
    ⟨(q.1, q.2.1 • rotVecB q.1),
      show q.2.1 • rotVec q.1.1 ∈ Submodule.span ℝ {rotVec q.1.1} from
        Submodule.smul_mem _ _ (Submodule.subset_span rfl),
      by
        change ‖q.2.1 • rotVec q.1.1‖ ≤ 1
        rw [norm_smul, Real.norm_eq_abs, norm_rotVec, mul_one]
        exact abs_le.mpr q.2.2⟩
  let raw : unitInterval × (StdDisk ⊕ Unit) → ThomSpace bundleB := fun p =>
    match p.2 with
    | Sum.inl s => Quotient.mk (thomSetoid (isSphere bundleB)) (Sum.inl (diskOf (p.1, s)))
    | Sum.inr () => thomBase (isSphere bundleB)
  let fn : unitInterval × StdLineThom → ThomSpace bundleB := fun p =>
    Quotient.liftOn p.2 (fun a => raw (p.1, a)) (fun a b hab => by
      cases a with
      | inl s₁ =>
        cases b with
        | inl s₂ =>
          rcases hab with rfl | ⟨h₁, h₂⟩
          · rfl
          · apply Quotient.sound
            right
            exact ⟨by
                change ‖s₁.1 • rotVec p.1.1‖ = 1
                rw [norm_smul, Real.norm_eq_abs, norm_rotVec, mul_one]
                exact h₁,
              by
                change ‖s₂.1 • rotVec p.1.1‖ = 1
                rw [norm_smul, Real.norm_eq_abs, norm_rotVec, mul_one]
                exact h₂⟩
        | inr u =>
          cases u
          apply Quotient.sound
          change ‖s₁.1 • rotVec _‖ = 1
          rw [norm_smul, Real.norm_eq_abs, norm_rotVec, mul_one]
          exact hab
      | inr u =>
        cases u
        cases b with
        | inl s₂ =>
          apply Quotient.sound
          change ‖s₂.1 • rotVec _‖ = 1
          rw [norm_smul, Real.norm_eq_abs, norm_rotVec, mul_one]
          exact hab
        | inr u' => cases u'; rfl)
  ⟨fn,
    isQuotientMap_quotient_mk'.continuous_lift_prod_right (by
      refine continuous_prod_sum ?_ continuous_const
      refine continuous_quot_mk.comp (continuous_inl.comp ?_)
      exact Continuous.subtype_mk
        (continuous_fst.prodMk
          ((continuous_subtype_val.comp continuous_snd).smul
            (continuous_rotVecB.comp continuous_fst)))
        (fun q => (diskOf q).2))⟩

private lemma no_compatible_pair :
    ¬ ∃ uA uB, IsIntegralThomClass bundleA uA ∧ IsIntegralThomClass bundleB uB ∧
      h1Pullback (thomBase (endpointIsSphere 0)) (thomBase (isSphere bundleA))
        endpointPullbackThomA0 rfl uA =
      h1Pullback (thomBase (endpointIsSphere 0)) (thomBase (isSphere bundleB))
        endpointPullbackThomB0 rfl uB ∧
      h1Pullback (thomBase (endpointIsSphere 1)) (thomBase (isSphere bundleA))
        endpointPullbackThomA1 rfl uA =
      h1Pullback (thomBase (endpointIsSphere 1)) (thomBase (isSphere bundleB))
        endpointPullbackThomB1 rfl uB := by
  rintro ⟨uA, uB, hA, _, h0, h1⟩
  have hHA :
      h1Pullback (thomBase stdLineIsSphere) (thomBase (isSphere bundleA))
        (endpointPullbackThomA0.comp (stdToEndpoint 0)) rfl uA =
      h1Pullback (thomBase stdLineIsSphere) (thomBase (isSphere bundleA))
        (endpointPullbackThomA1.comp (stdToEndpoint 1)) rfl uA := by
    refine h1Pullback_homotopic (thomBase stdLineIsSphere) (thomBase (isSphere bundleA))
      homotopyA (fun _ => rfl)
      (endpointPullbackThomA0.comp (stdToEndpoint 0))
      (endpointPullbackThomA1.comp (stdToEndpoint 1)) ?_ ?_ rfl rfl uA
    · intro z
      refine Quotient.inductionOn z fun a => by cases a <;> rfl
    · intro z
      refine Quotient.inductionOn z fun a => by cases a <;> rfl
  have hHB :
      h1Pullback (thomBase stdLineIsSphere) (thomBase (isSphere bundleB))
        (endpointPullbackThomB0.comp (stdToEndpoint 0)) rfl uB =
      h1Pullback (thomBase stdLineIsSphere) (thomBase (isSphere bundleB))
        ((endpointPullbackThomB1.comp (stdToEndpoint 1)).comp stdReflect) rfl uB := by
    refine h1Pullback_homotopic (thomBase stdLineIsSphere) (thomBase (isSphere bundleB))
      homotopyB (fun _ => rfl)
      (endpointPullbackThomB0.comp (stdToEndpoint 0))
      ((endpointPullbackThomB1.comp (stdToEndpoint 1)).comp stdReflect) ?_ ?_ rfl rfl uB
    · intro z
      refine Quotient.inductionOn z fun a => ?_
      cases a with
      | inl s =>
        apply congrArg (Quotient.mk (thomSetoid (isSphere bundleB)))
        apply congrArg Sum.inl
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change s.1 • rotVec (0 : ℝ) = s.1 • e0
          rw [rotVec_zero]
      | inr u => cases u; rfl
    · intro z
      refine Quotient.inductionOn z fun a => ?_
      cases a with
      | inl s =>
        apply congrArg (Quotient.mk (thomSetoid (isSphere bundleB)))
        apply congrArg Sum.inl
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change s.1 • rotVec (1 : ℝ) = (-s.1) • e0
          rw [rotVec_one, smul_neg, neg_smul]
      | inr u => cases u; rfl
  set x : H1Red StdLineThom (thomBase stdLineIsSphere) :=
    h1Pullback (thomBase stdLineIsSphere) (thomBase (isSphere bundleA))
      (endpointPullbackThomA0.comp (stdToEndpoint 0)) rfl uA with hx_def
  have hx_eq_neg : x = -x := by
    calc
      x = h1Pullback (thomBase stdLineIsSphere) (thomBase (endpointIsSphere 0))
            (stdToEndpoint 0) rfl
            (h1Pullback (thomBase (endpointIsSphere 0)) (thomBase (isSphere bundleA))
              endpointPullbackThomA0 rfl uA) :=
          h1Pullback_comp (thomBase stdLineIsSphere) (thomBase (endpointIsSphere 0))
            (thomBase (isSphere bundleA)) (stdToEndpoint 0) rfl endpointPullbackThomA0 rfl rfl uA
      _ = h1Pullback (thomBase stdLineIsSphere) (thomBase (endpointIsSphere 0))
            (stdToEndpoint 0) rfl
            (h1Pullback (thomBase (endpointIsSphere 0)) (thomBase (isSphere bundleB))
              endpointPullbackThomB0 rfl uB) := by rw [h0]
      _ = h1Pullback (thomBase stdLineIsSphere) (thomBase (isSphere bundleB))
            (endpointPullbackThomB0.comp (stdToEndpoint 0)) rfl uB :=
          (h1Pullback_comp (thomBase stdLineIsSphere) (thomBase (endpointIsSphere 0))
            (thomBase (isSphere bundleB)) (stdToEndpoint 0) rfl endpointPullbackThomB0 rfl rfl uB).symm
      _ = h1Pullback (thomBase stdLineIsSphere) (thomBase (isSphere bundleB))
            ((endpointPullbackThomB1.comp (stdToEndpoint 1)).comp stdReflect) rfl uB := hHB
      _ = h1Pullback (thomBase stdLineIsSphere) (thomBase stdLineIsSphere)
            stdReflect rfl
            (h1Pullback (thomBase stdLineIsSphere) (thomBase (isSphere bundleB))
              (endpointPullbackThomB1.comp (stdToEndpoint 1)) rfl uB) :=
          h1Pullback_comp (thomBase stdLineIsSphere) (thomBase stdLineIsSphere)
            (thomBase (isSphere bundleB)) stdReflect rfl
            (endpointPullbackThomB1.comp (stdToEndpoint 1)) rfl rfl uB
      _ = -h1Pullback (thomBase stdLineIsSphere) (thomBase (isSphere bundleB))
            (endpointPullbackThomB1.comp (stdToEndpoint 1)) rfl uB := h1Pullback_stdReflect _
      _ = -h1Pullback (thomBase stdLineIsSphere) (thomBase (endpointIsSphere 1))
            (stdToEndpoint 1) rfl
            (h1Pullback (thomBase (endpointIsSphere 1)) (thomBase (isSphere bundleB))
              endpointPullbackThomB1 rfl uB) :=
          congrArg Neg.neg
            (h1Pullback_comp (thomBase stdLineIsSphere) (thomBase (endpointIsSphere 1))
              (thomBase (isSphere bundleB)) (stdToEndpoint 1) rfl endpointPullbackThomB1 rfl rfl uB)
      _ = -h1Pullback (thomBase stdLineIsSphere) (thomBase (endpointIsSphere 1))
            (stdToEndpoint 1) rfl
            (h1Pullback (thomBase (endpointIsSphere 1)) (thomBase (isSphere bundleA))
              endpointPullbackThomA1 rfl uA) := by rw [← h1]
      _ = -h1Pullback (thomBase stdLineIsSphere) (thomBase (isSphere bundleA))
            (endpointPullbackThomA1.comp (stdToEndpoint 1)) rfl uA :=
          congrArg Neg.neg
            (h1Pullback_comp (thomBase stdLineIsSphere) (thomBase (endpointIsSphere 1))
              (thomBase (isSphere bundleA)) (stdToEndpoint 1) rfl endpointPullbackThomA1 rfl rfl uA).symm
      _ = -x := by rw [← hHA, hx_def]
  have hx_gen : IsInfiniteCyclicGenerator x := by
    let e := (fiberHomeoStd bundleA 0 e0A norm_e0A rfl).symm
    have hcomp : ∀ z, (endpointPullbackThomA0.comp (stdToEndpoint 0)) z =
        ((fiberThomIncl bundleA 0).comp (homeoCont e)) z := fun z =>
      Quotient.inductionOn z fun a => by cases a <;> rfl
    rw [hx_def,
      h1Pullback_congr (thomBase stdLineIsSphere) (thomBase (isSphere bundleA))
        (endpointPullbackThomA0.comp (stdToEndpoint 0))
        ((fiberThomIncl bundleA 0).comp (homeoCont e)) hcomp rfl rfl uA,
      h1Pullback_comp (thomBase stdLineIsSphere) (thomBase (fiberIsSphere bundleA 0))
        (thomBase (isSphere bundleA)) (homeoCont e) rfl (fiberThomIncl bundleA 0) rfl rfl uA]
    exact isInfiniteCyclicGenerator_of_addEquiv
      (h1EquivOfHomeo (thomBase stdLineIsSphere) (thomBase (fiberIsSphere bundleA 0)) e rfl)
      (hA 0)
  have h2x : (2 : ℤ) • x = 0 := by
    rw [two_zsmul]
    conv_rhs => rw [← add_neg_cancel x]
    rw [← hx_eq_neg]
  have h20 : (2 : ℤ) = 0 := hx_gen.2 2 h2x
  omega

-- ============================================================================
-- Section 7: Universal Negative Resolution over All Finite CW Complexes
-- ============================================================================

private lemma euclideanLineBundle_mk_eq {Y : Type} [TopologicalSpace Y] {n : ℕ}
    {f₁ f₂ : Y → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {h₁ h₂} (hf : ∀ y, f₁ y = f₂ y) :
    EuclideanLineBundle.mk n f₁ h₁ = EuclideanLineBundle.mk n f₂ h₂ := by
  have hfun : f₁ = f₂ := funext hf
  subst hfun
  rfl

private lemma pullback_pt0_eq :
    pullbackBundle pt0 bundleA = pullbackBundle pt0 bundleB := by
  refine euclideanLineBundle_mk_eq (n := 2) fun _ => ?_
  change Submodule.span ℝ {e0} = Submodule.span ℝ {rotVec (0 : ℝ)}
  rw [rotVec_zero]

private lemma pullback_pt1_eq :
    pullbackBundle pt1 bundleA = pullbackBundle pt1 bundleB := by
  refine euclideanLineBundle_mk_eq (n := 2) fun _ => ?_
  change Submodule.span ℝ {e0} = Submodule.span ℝ {rotVec (1 : ℝ)}
  rw [rotVec_one, span_neg_e0]

private lemma isOrientable_pullback_pt0_A : IsOrientable (pullbackBundle pt0 bundleA) := by
  refine ⟨h1Pullback (thomBase (isSphere (pullbackBundle pt0 bundleA)))
    (thomBase (isSphere bundleA)) (pullbackThomMap pt0 bundleA) rfl thomClassA, fun u => ?_⟩
  rw [← h1Pullback_comp (thomBase (fiberIsSphere (pullbackBundle pt0 bundleA) u))
      (thomBase (isSphere (pullbackBundle pt0 bundleA))) (thomBase (isSphere bundleA))
      (fiberThomIncl (pullbackBundle pt0 bundleA) u) rfl
      (pullbackThomMap pt0 bundleA) rfl rfl thomClassA]
  have hcomp : ∀ z, ((pullbackThomMap pt0 bundleA).comp
      (fiberThomIncl (pullbackBundle pt0 bundleA) u)) z =
      (fiberThomIncl bundleA 0) z := fun z =>
    Quotient.inductionOn z fun a => by cases a <;> rfl
  rw [h1Pullback_congr (thomBase (fiberIsSphere (pullbackBundle pt0 bundleA) u))
      (thomBase (isSphere bundleA))
      ((pullbackThomMap pt0 bundleA).comp (fiberThomIncl (pullbackBundle pt0 bundleA) u))
      (fiberThomIncl bundleA 0) hcomp rfl rfl thomClassA]
  exact isIntegralThomClass_thomClassA 0

private lemma isOrientable_pullback_pt1_A : IsOrientable (pullbackBundle pt1 bundleA) := by
  refine ⟨h1Pullback (thomBase (isSphere (pullbackBundle pt1 bundleA)))
    (thomBase (isSphere bundleA)) (pullbackThomMap pt1 bundleA) rfl thomClassA, fun u => ?_⟩
  rw [← h1Pullback_comp (thomBase (fiberIsSphere (pullbackBundle pt1 bundleA) u))
      (thomBase (isSphere (pullbackBundle pt1 bundleA))) (thomBase (isSphere bundleA))
      (fiberThomIncl (pullbackBundle pt1 bundleA) u) rfl
      (pullbackThomMap pt1 bundleA) rfl rfl thomClassA]
  have hcomp : ∀ z, ((pullbackThomMap pt1 bundleA).comp
      (fiberThomIncl (pullbackBundle pt1 bundleA) u)) z =
      (fiberThomIncl bundleA 1) z := fun z =>
    Quotient.inductionOn z fun a => by cases a <;> rfl
  rw [h1Pullback_congr (thomBase (fiberIsSphere (pullbackBundle pt1 bundleA) u))
      (thomBase (isSphere bundleA))
      ((pullbackThomMap pt1 bundleA).comp (fiberThomIncl (pullbackBundle pt1 bundleA) u))
      (fiberThomIncl bundleA 1) hcomp rfl rfl thomClassA]
  exact isIntegralThomClass_thomClassA 1

/-- Transport a Thom space map across a literal equality of EuclideanLineBundles. -/
private def thomEquivOfBundleEq {Y : Type} [TopologicalSpace Y]
    {P₁ P₂ : EuclideanLineBundle Y} (h : P₁ = P₂) :
    C(ThomSpace P₁, ThomSpace P₂) :=
  h ▸ ContinuousMap.id (ThomSpace P₁)

private lemma thomEquivOfBundleEq_base {Y : Type} [TopologicalSpace Y]
    {P₁ P₂ : EuclideanLineBundle Y} (h : P₁ = P₂) :
    thomEquivOfBundleEq h (thomBase (isSphere P₁)) = thomBase (isSphere P₂) := by
  cases h
  rfl

private lemma thomEquivOfBundleEq_pullback {Y : Type} [TopologicalSpace Y]
    {P₁ P₂ : EuclideanLineBundle Y} (h : P₁ = P₂)
    (u : ∀ P : EuclideanLineBundle Y, IsOrientable P → H1Red (ThomSpace P) (thomBase (isSphere P)))
    (h1 : IsOrientable P₁) (h2 : IsOrientable P₂) :
    h1Pullback (thomBase (isSphere P₁)) (thomBase (isSphere P₂))
      (thomEquivOfBundleEq h) (thomEquivOfBundleEq_base h) (u P₂ h2) = u P₁ h1 := by
  cases h
  exact h1Pullback_id (thomBase (isSphere P₁)) (u P₁ h1)

private lemma thomEquivOfBundleEq_apply_inl_heq {Y : Type} [TopologicalSpace Y]
    {P₁ P₂ : EuclideanLineBundle Y} (h : P₁ = P₂)
    (p₁ : DiskBundle P₁) (p₂ : DiskBundle P₂)
    (h1 : p₁.1.1 = p₂.1.1) (h2 : HEq p₁.1.2 p₂.1.2) :
    thomEquivOfBundleEq h (Quotient.mk (thomSetoid (isSphere P₁)) (Sum.inl p₁)) =
      Quotient.mk (thomSetoid (isSphere P₂)) (Sum.inl p₂) := by
  cases h
  apply congrArg (Quotient.mk (thomSetoid (isSphere P₁)))
  apply congrArg Sum.inl
  apply Subtype.ext
  apply Prod.ext h1 (eq_of_heq h2)

private def endpointToPullbackA0 :
    C(EndpointThom 0, ThomSpace (pullbackBundle pt0 bundleA)) :=
  thomQuotMap
    ⟨fun q => ⟨(q.1.1, q.1.2.2), q.2.1.2, q.2.2⟩,
      Continuous.subtype_mk
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))) _⟩
    (fun _ h => h)

private def endpointToPullbackA1 :
    C(EndpointThom 1, ThomSpace (pullbackBundle pt1 bundleA)) :=
  thomQuotMap
    ⟨fun q => ⟨(q.1.1, q.1.2.2), q.2.1.2, q.2.2⟩,
      Continuous.subtype_mk
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))) _⟩
    (fun _ h => h)

private lemma pullbackThomMap_base {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(Y, X)) (E : EuclideanLineBundle X) :
    pullbackThomMap f E (thomBase (isSphere (pullbackBundle f E))) = thomBase (isSphere E) := rfl

private lemma endpointToPullbackA0_base :
    endpointToPullbackA0 (thomBase (endpointIsSphere 0)) =
      thomBase (isSphere (pullbackBundle pt0 bundleA)) := rfl

private lemma endpointToPullbackA1_base :
    endpointToPullbackA1 (thomBase (endpointIsSphere 1)) =
      thomBase (isSphere (pullbackBundle pt1 bundleA)) := rfl

private lemma pullback_comp_endpointA0_eq (z : EndpointThom 0) :
    ((pullbackThomMap pt0 bundleA).comp endpointToPullbackA0) z = endpointPullbackThomA0 z := by
  refine Quotient.inductionOn z fun a => ?_
  cases a with
  | inl q =>
    apply congrArg (Quotient.mk (thomSetoid (isSphere bundleA)))
    apply congrArg Sum.inl
    apply Subtype.ext
    apply Prod.ext
    · exact q.2.1.1.symm
    · rfl
  | inr u =>
    cases u
    exact (comp_base endpointToPullbackA0_base (pullbackThomMap_base pt0 bundleA)).trans
      endpointPullbackThomA0_base.symm

private lemma pbB0_step1 (q : EndpointDisk 0) :
    let p₁ : DiskBundle (pullbackBundle pt0 bundleA) := ⟨(q.1.1, q.1.2.2), q.2.1.2, q.2.2⟩
    let p₂ : DiskBundle (pullbackBundle pt0 bundleB) :=
      ⟨(q.1.1, q.1.2.2),
        by change q.1.2.2 ∈ Submodule.span ℝ {rotVec (0 : ℝ)}; rw [rotVec_zero]; exact q.2.1.2,
        q.2.2⟩
    thomEquivOfBundleEq pullback_pt0_eq
      (Quotient.mk (thomSetoid (isSphere (pullbackBundle pt0 bundleA))) (Sum.inl p₁)) =
      Quotient.mk (thomSetoid (isSphere (pullbackBundle pt0 bundleB))) (Sum.inl p₂) := by
  intro p₁ p₂
  exact thomEquivOfBundleEq_apply_inl_heq pullback_pt0_eq p₁ p₂ rfl HEq.rfl

private lemma pbB0_step2 (q : EndpointDisk 0) :
    let p₂ : DiskBundle (pullbackBundle pt0 bundleB) :=
      ⟨(q.1.1, q.1.2.2),
        by change q.1.2.2 ∈ Submodule.span ℝ {rotVec (0 : ℝ)}; rw [rotVec_zero]; exact q.2.1.2,
        q.2.2⟩
    (pullbackThomMap pt0 bundleB)
      (Quotient.mk (thomSetoid (isSphere (pullbackBundle pt0 bundleB))) (Sum.inl p₂)) =
    endpointPullbackThomB0 (Quotient.mk (thomSetoid (endpointIsSphere 0)) (Sum.inl q)) := by
  intro p₂
  apply congrArg (Quotient.mk (thomSetoid (isSphere bundleB)))
  apply congrArg Sum.inl
  apply Subtype.ext
  apply Prod.ext
  · exact q.2.1.1.symm
  · rfl

private lemma endpointToPullbackA0_inl (q : EndpointDisk 0) :
    endpointToPullbackA0 (Quotient.mk (thomSetoid (endpointIsSphere 0)) (Sum.inl q)) =
      Quotient.mk (thomSetoid (isSphere (pullbackBundle pt0 bundleA)))
        (Sum.inl ⟨(q.1.1, q.1.2.2), q.2.1.2, q.2.2⟩) := rfl

private lemma endpointToPullbackA1_inl (q : EndpointDisk 1) :
    endpointToPullbackA1 (Quotient.mk (thomSetoid (endpointIsSphere 1)) (Sum.inl q)) =
      Quotient.mk (thomSetoid (isSphere (pullbackBundle pt1 bundleA)))
        (Sum.inl ⟨(q.1.1, q.1.2.2), q.2.1.2, q.2.2⟩) := rfl

private lemma pbB0_inl (q : EndpointDisk 0) :
    (((pullbackThomMap pt0 bundleB).comp (thomEquivOfBundleEq pullback_pt0_eq)).comp
      endpointToPullbackA0) (Quotient.mk (thomSetoid (endpointIsSphere 0)) (Sum.inl q)) =
    endpointPullbackThomB0 (Quotient.mk (thomSetoid (endpointIsSphere 0)) (Sum.inl q)) :=
  (ContinuousMap.comp_apply _ _ _).trans <|
  (ContinuousMap.comp_apply _ _ _).trans <|
  (congrArg (fun x => pullbackThomMap pt0 bundleB (thomEquivOfBundleEq pullback_pt0_eq x))
    (endpointToPullbackA0_inl q)).trans <|
  (congrArg (pullbackThomMap pt0 bundleB) (pbB0_step1 q)).trans (pbB0_step2 q)

private lemma pbB0_inr :
    (((pullbackThomMap pt0 bundleB).comp (thomEquivOfBundleEq pullback_pt0_eq)).comp
      endpointToPullbackA0) (thomBase (endpointIsSphere 0)) =
    endpointPullbackThomB0 (thomBase (endpointIsSphere 0)) :=
  (ContinuousMap.comp_apply _ _ _).trans <|
  (ContinuousMap.comp_apply _ _ _).trans <|
  (congrArg (fun x => pullbackThomMap pt0 bundleB (thomEquivOfBundleEq pullback_pt0_eq x))
    endpointToPullbackA0_base).trans <|
  (congrArg (pullbackThomMap pt0 bundleB) (thomEquivOfBundleEq_base pullback_pt0_eq)).trans <|
  (pullbackThomMap_base pt0 bundleB).trans endpointPullbackThomB0_base.symm

private lemma pullback_comp_endpointB0_eq (z : EndpointThom 0) :
    (((pullbackThomMap pt0 bundleB).comp (thomEquivOfBundleEq pullback_pt0_eq)).comp
      endpointToPullbackA0) z = endpointPullbackThomB0 z :=
  Quotient.inductionOn z fun a =>
    match a with
    | Sum.inl q => pbB0_inl q
    | Sum.inr () => pbB0_inr

private lemma pullback_comp_endpointA1_eq (z : EndpointThom 1) :
    ((pullbackThomMap pt1 bundleA).comp endpointToPullbackA1) z = endpointPullbackThomA1 z := by
  refine Quotient.inductionOn z fun a => ?_
  cases a with
  | inl q =>
    apply congrArg (Quotient.mk (thomSetoid (isSphere bundleA)))
    apply congrArg Sum.inl
    apply Subtype.ext
    apply Prod.ext
    · exact q.2.1.1.symm
    · rfl
  | inr u =>
    cases u
    exact (comp_base endpointToPullbackA1_base (pullbackThomMap_base pt1 bundleA)).trans
      endpointPullbackThomA1_base.symm

private lemma pbB1_step1 (q : EndpointDisk 1) :
    let p₁ : DiskBundle (pullbackBundle pt1 bundleA) := ⟨(q.1.1, q.1.2.2), q.2.1.2, q.2.2⟩
    let p₂ : DiskBundle (pullbackBundle pt1 bundleB) :=
      ⟨(q.1.1, q.1.2.2),
        by
          change q.1.2.2 ∈ Submodule.span ℝ {rotVec (1 : ℝ)}
          rw [rotVec_one, span_neg_e0]
          exact q.2.1.2,
        q.2.2⟩
    thomEquivOfBundleEq pullback_pt1_eq
      (Quotient.mk (thomSetoid (isSphere (pullbackBundle pt1 bundleA))) (Sum.inl p₁)) =
      Quotient.mk (thomSetoid (isSphere (pullbackBundle pt1 bundleB))) (Sum.inl p₂) := by
  intro p₁ p₂
  exact thomEquivOfBundleEq_apply_inl_heq pullback_pt1_eq p₁ p₂ rfl HEq.rfl

private lemma pbB1_step2 (q : EndpointDisk 1) :
    let p₂ : DiskBundle (pullbackBundle pt1 bundleB) :=
      ⟨(q.1.1, q.1.2.2),
        by
          change q.1.2.2 ∈ Submodule.span ℝ {rotVec (1 : ℝ)}
          rw [rotVec_one, span_neg_e0]
          exact q.2.1.2,
        q.2.2⟩
    (pullbackThomMap pt1 bundleB)
      (Quotient.mk (thomSetoid (isSphere (pullbackBundle pt1 bundleB))) (Sum.inl p₂)) =
    endpointPullbackThomB1 (Quotient.mk (thomSetoid (endpointIsSphere 1)) (Sum.inl q)) := by
  intro p₂
  apply congrArg (Quotient.mk (thomSetoid (isSphere bundleB)))
  apply congrArg Sum.inl
  apply Subtype.ext
  apply Prod.ext
  · exact q.2.1.1.symm
  · rfl

private lemma pbB1_inl (q : EndpointDisk 1) :
    (((pullbackThomMap pt1 bundleB).comp (thomEquivOfBundleEq pullback_pt1_eq)).comp
      endpointToPullbackA1) (Quotient.mk (thomSetoid (endpointIsSphere 1)) (Sum.inl q)) =
    endpointPullbackThomB1 (Quotient.mk (thomSetoid (endpointIsSphere 1)) (Sum.inl q)) :=
  (ContinuousMap.comp_apply _ _ _).trans <|
  (ContinuousMap.comp_apply _ _ _).trans <|
  (congrArg (fun x => pullbackThomMap pt1 bundleB (thomEquivOfBundleEq pullback_pt1_eq x))
    (endpointToPullbackA1_inl q)).trans <|
  (congrArg (pullbackThomMap pt1 bundleB) (pbB1_step1 q)).trans (pbB1_step2 q)

private lemma pbB1_inr :
    (((pullbackThomMap pt1 bundleB).comp (thomEquivOfBundleEq pullback_pt1_eq)).comp
      endpointToPullbackA1) (thomBase (endpointIsSphere 1)) =
    endpointPullbackThomB1 (thomBase (endpointIsSphere 1)) :=
  (ContinuousMap.comp_apply _ _ _).trans <|
  (ContinuousMap.comp_apply _ _ _).trans <|
  (congrArg (fun x => pullbackThomMap pt1 bundleB (thomEquivOfBundleEq pullback_pt1_eq x))
    endpointToPullbackA1_base).trans <|
  (congrArg (pullbackThomMap pt1 bundleB) (thomEquivOfBundleEq_base pullback_pt1_eq)).trans <|
  (pullbackThomMap_base pt1 bundleB).trans endpointPullbackThomB1_base.symm

private lemma pullback_comp_endpointB1_eq (z : EndpointThom 1) :
    (((pullbackThomMap pt1 bundleB).comp (thomEquivOfBundleEq pullback_pt1_eq)).comp
      endpointToPullbackA1) z = endpointPullbackThomB1 z :=
  Quotient.inductionOn z fun a =>
    match a with
    | Sum.inl q => pbB1_inl q
    | Sum.inr () => pbB1_inr

private lemma universal_choice_compat_0
    (choice : ∀ (X : Type) [TopologicalSpace X], IsFiniteCW X →
      (E : EuclideanLineBundle X) → IsOrientable E →
      H1Red (ThomSpace E) (thomBase (isSphere E)))
    (hnat : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
      (hX : IsFiniteCW X) (hY : IsFiniteCW Y)
      (f : C(Y, X)) (E : EuclideanLineBundle X)
      (hE : IsOrientable E) (hfE : IsOrientable (pullbackBundle f E)),
      choice Y hY (pullbackBundle f E) hfE =
        h1Pullback (thomBase (isSphere (pullbackBundle f E))) (thomBase (isSphere E))
          (pullbackThomMap f E) rfl (choice X hX E hE))
    (hA : IsOrientable bundleA) (hB : IsOrientable bundleB) :
    h1Pullback (thomBase (endpointIsSphere 0)) (thomBase (isSphere bundleA))
      endpointPullbackThomA0 rfl (choice unitInterval isFiniteCW_unitInterval bundleA hA) =
    h1Pullback (thomBase (endpointIsSphere 0)) (thomBase (isSphere bundleB))
      endpointPullbackThomB0 rfl (choice unitInterval isFiniteCW_unitInterval bundleB hB) := by
  have hPA0 : IsOrientable (pullbackBundle pt0 bundleA) := isOrientable_pullback_pt0_A
  have hPB0 : IsOrientable (pullbackBundle pt0 bundleB) := pullback_pt0_eq ▸ hPA0
  have hnatA := hnat unitInterval Unit isFiniteCW_unitInterval isFiniteCW_unit pt0 bundleA hA hPA0
  have hnatB := hnat unitInterval Unit isFiniteCW_unitInterval isFiniteCW_unit pt0 bundleB hB hPB0
  have htr := thomEquivOfBundleEq_pullback pullback_pt0_eq (choice Unit isFiniteCW_unit) hPA0 hPB0
  rw [hnatA, hnatB] at htr
  have hpull := congrArg
    (h1Pullback (thomBase (endpointIsSphere 0))
      (thomBase (isSphere (pullbackBundle pt0 bundleA))) endpointToPullbackA0
      endpointToPullbackA0_base) htr
  have hbA : ((pullbackThomMap pt0 bundleA).comp endpointToPullbackA0)
      (thomBase (endpointIsSphere 0)) = thomBase (isSphere bundleA) :=
    comp_base endpointToPullbackA0_base (pullbackThomMap_base pt0 bundleA)
  have hL :
      h1Pullback (thomBase (endpointIsSphere 0))
        (thomBase (isSphere (pullbackBundle pt0 bundleA))) endpointToPullbackA0
        endpointToPullbackA0_base
        (h1Pullback (thomBase (isSphere (pullbackBundle pt0 bundleA))) (thomBase (isSphere bundleA))
          (pullbackThomMap pt0 bundleA) rfl (choice unitInterval isFiniteCW_unitInterval bundleA hA)) =
      h1Pullback (thomBase (endpointIsSphere 0)) (thomBase (isSphere bundleA))
        endpointPullbackThomA0 rfl (choice unitInterval isFiniteCW_unitInterval bundleA hA) := by
    rw [← h1Pullback_comp (thomBase (endpointIsSphere 0))
        (thomBase (isSphere (pullbackBundle pt0 bundleA))) (thomBase (isSphere bundleA))
        endpointToPullbackA0 endpointToPullbackA0_base (pullbackThomMap pt0 bundleA) rfl hbA]
    exact h1Pullback_congr (thomBase (endpointIsSphere 0)) (thomBase (isSphere bundleA))
      ((pullbackThomMap pt0 bundleA).comp endpointToPullbackA0) endpointPullbackThomA0
      pullback_comp_endpointA0_eq hbA endpointPullbackThomA0_base _
  have hb1 : ((pullbackThomMap pt0 bundleB).comp (thomEquivOfBundleEq pullback_pt0_eq))
      (thomBase (isSphere (pullbackBundle pt0 bundleA))) = thomBase (isSphere bundleB) :=
    comp_base (thomEquivOfBundleEq_base pullback_pt0_eq) (pullbackThomMap_base pt0 bundleB)
  have hb2 : (((pullbackThomMap pt0 bundleB).comp (thomEquivOfBundleEq pullback_pt0_eq)).comp
      endpointToPullbackA0) (thomBase (endpointIsSphere 0)) = thomBase (isSphere bundleB) :=
    comp_base endpointToPullbackA0_base hb1
  have hR :
      h1Pullback (thomBase (endpointIsSphere 0))
        (thomBase (isSphere (pullbackBundle pt0 bundleA))) endpointToPullbackA0
        endpointToPullbackA0_base
        (h1Pullback (thomBase (isSphere (pullbackBundle pt0 bundleA)))
          (thomBase (isSphere (pullbackBundle pt0 bundleB)))
          (thomEquivOfBundleEq pullback_pt0_eq) (thomEquivOfBundleEq_base pullback_pt0_eq)
          (h1Pullback (thomBase (isSphere (pullbackBundle pt0 bundleB)))
            (thomBase (isSphere bundleB)) (pullbackThomMap pt0 bundleB) rfl
            (choice unitInterval isFiniteCW_unitInterval bundleB hB))) =
      h1Pullback (thomBase (endpointIsSphere 0)) (thomBase (isSphere bundleB))
        endpointPullbackThomB0 rfl (choice unitInterval isFiniteCW_unitInterval bundleB hB) := by
    rw [← h1Pullback_comp (thomBase (isSphere (pullbackBundle pt0 bundleA)))
        (thomBase (isSphere (pullbackBundle pt0 bundleB))) (thomBase (isSphere bundleB))
        (thomEquivOfBundleEq pullback_pt0_eq) (thomEquivOfBundleEq_base pullback_pt0_eq)
        (pullbackThomMap pt0 bundleB) rfl hb1]
    rw [← h1Pullback_comp (thomBase (endpointIsSphere 0))
        (thomBase (isSphere (pullbackBundle pt0 bundleA))) (thomBase (isSphere bundleB))
        endpointToPullbackA0 endpointToPullbackA0_base
        ((pullbackThomMap pt0 bundleB).comp (thomEquivOfBundleEq pullback_pt0_eq)) hb1 hb2]
    exact h1Pullback_congr (thomBase (endpointIsSphere 0)) (thomBase (isSphere bundleB))
      (((pullbackThomMap pt0 bundleB).comp (thomEquivOfBundleEq pullback_pt0_eq)).comp
        endpointToPullbackA0) endpointPullbackThomB0
      pullback_comp_endpointB0_eq hb2 endpointPullbackThomB0_base _
  exact hL.symm.trans (hpull.symm.trans hR)

private lemma universal_choice_compat_1
    (choice : ∀ (X : Type) [TopologicalSpace X], IsFiniteCW X →
      (E : EuclideanLineBundle X) → IsOrientable E →
      H1Red (ThomSpace E) (thomBase (isSphere E)))
    (hnat : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
      (hX : IsFiniteCW X) (hY : IsFiniteCW Y)
      (f : C(Y, X)) (E : EuclideanLineBundle X)
      (hE : IsOrientable E) (hfE : IsOrientable (pullbackBundle f E)),
      choice Y hY (pullbackBundle f E) hfE =
        h1Pullback (thomBase (isSphere (pullbackBundle f E))) (thomBase (isSphere E))
          (pullbackThomMap f E) rfl (choice X hX E hE))
    (hA : IsOrientable bundleA) (hB : IsOrientable bundleB) :
    h1Pullback (thomBase (endpointIsSphere 1)) (thomBase (isSphere bundleA))
      endpointPullbackThomA1 rfl (choice unitInterval isFiniteCW_unitInterval bundleA hA) =
    h1Pullback (thomBase (endpointIsSphere 1)) (thomBase (isSphere bundleB))
      endpointPullbackThomB1 rfl (choice unitInterval isFiniteCW_unitInterval bundleB hB) := by
  have hPA1 : IsOrientable (pullbackBundle pt1 bundleA) := isOrientable_pullback_pt1_A
  have hPB1 : IsOrientable (pullbackBundle pt1 bundleB) := pullback_pt1_eq ▸ hPA1
  have hnatA := hnat unitInterval Unit isFiniteCW_unitInterval isFiniteCW_unit pt1 bundleA hA hPA1
  have hnatB := hnat unitInterval Unit isFiniteCW_unitInterval isFiniteCW_unit pt1 bundleB hB hPB1
  have htr := thomEquivOfBundleEq_pullback pullback_pt1_eq (choice Unit isFiniteCW_unit) hPA1 hPB1
  rw [hnatA, hnatB] at htr
  have hpull := congrArg
    (h1Pullback (thomBase (endpointIsSphere 1))
      (thomBase (isSphere (pullbackBundle pt1 bundleA))) endpointToPullbackA1
      endpointToPullbackA1_base) htr
  have hbA : ((pullbackThomMap pt1 bundleA).comp endpointToPullbackA1)
      (thomBase (endpointIsSphere 1)) = thomBase (isSphere bundleA) :=
    comp_base endpointToPullbackA1_base (pullbackThomMap_base pt1 bundleA)
  have hL :
      h1Pullback (thomBase (endpointIsSphere 1))
        (thomBase (isSphere (pullbackBundle pt1 bundleA))) endpointToPullbackA1
        endpointToPullbackA1_base
        (h1Pullback (thomBase (isSphere (pullbackBundle pt1 bundleA))) (thomBase (isSphere bundleA))
          (pullbackThomMap pt1 bundleA) rfl (choice unitInterval isFiniteCW_unitInterval bundleA hA)) =
      h1Pullback (thomBase (endpointIsSphere 1)) (thomBase (isSphere bundleA))
        endpointPullbackThomA1 rfl (choice unitInterval isFiniteCW_unitInterval bundleA hA) := by
    rw [← h1Pullback_comp (thomBase (endpointIsSphere 1))
        (thomBase (isSphere (pullbackBundle pt1 bundleA))) (thomBase (isSphere bundleA))
        endpointToPullbackA1 endpointToPullbackA1_base (pullbackThomMap pt1 bundleA) rfl hbA]
    exact h1Pullback_congr (thomBase (endpointIsSphere 1)) (thomBase (isSphere bundleA))
      ((pullbackThomMap pt1 bundleA).comp endpointToPullbackA1) endpointPullbackThomA1
      pullback_comp_endpointA1_eq hbA endpointPullbackThomA1_base _
  have hb1 : ((pullbackThomMap pt1 bundleB).comp (thomEquivOfBundleEq pullback_pt1_eq))
      (thomBase (isSphere (pullbackBundle pt1 bundleA))) = thomBase (isSphere bundleB) :=
    comp_base (thomEquivOfBundleEq_base pullback_pt1_eq) (pullbackThomMap_base pt1 bundleB)
  have hb2 : (((pullbackThomMap pt1 bundleB).comp (thomEquivOfBundleEq pullback_pt1_eq)).comp
      endpointToPullbackA1) (thomBase (endpointIsSphere 1)) = thomBase (isSphere bundleB) :=
    comp_base endpointToPullbackA1_base hb1
  have hR :
      h1Pullback (thomBase (endpointIsSphere 1))
        (thomBase (isSphere (pullbackBundle pt1 bundleA))) endpointToPullbackA1
        endpointToPullbackA1_base
        (h1Pullback (thomBase (isSphere (pullbackBundle pt1 bundleA)))
          (thomBase (isSphere (pullbackBundle pt1 bundleB)))
          (thomEquivOfBundleEq pullback_pt1_eq) (thomEquivOfBundleEq_base pullback_pt1_eq)
          (h1Pullback (thomBase (isSphere (pullbackBundle pt1 bundleB)))
            (thomBase (isSphere bundleB)) (pullbackThomMap pt1 bundleB) rfl
            (choice unitInterval isFiniteCW_unitInterval bundleB hB))) =
      h1Pullback (thomBase (endpointIsSphere 1)) (thomBase (isSphere bundleB))
        endpointPullbackThomB1 rfl (choice unitInterval isFiniteCW_unitInterval bundleB hB) := by
    rw [← h1Pullback_comp (thomBase (isSphere (pullbackBundle pt1 bundleA)))
        (thomBase (isSphere (pullbackBundle pt1 bundleB))) (thomBase (isSphere bundleB))
        (thomEquivOfBundleEq pullback_pt1_eq) (thomEquivOfBundleEq_base pullback_pt1_eq)
        (pullbackThomMap pt1 bundleB) rfl hb1]
    rw [← h1Pullback_comp (thomBase (endpointIsSphere 1))
        (thomBase (isSphere (pullbackBundle pt1 bundleA))) (thomBase (isSphere bundleB))
        endpointToPullbackA1 endpointToPullbackA1_base
        ((pullbackThomMap pt1 bundleB).comp (thomEquivOfBundleEq pullback_pt1_eq)) hb1 hb2]
    exact h1Pullback_congr (thomBase (endpointIsSphere 1)) (thomBase (isSphere bundleB))
      (((pullbackThomMap pt1 bundleB).comp (thomEquivOfBundleEq pullback_pt1_eq)).comp
        endpointToPullbackA1) endpointPullbackThomB1
      pullback_comp_endpointB1_eq hb2 endpointPullbackThomB1_base _
  exact hL.symm.trans (hpull.symm.trans hR)

private lemma no_universal_choice :
    ¬ ∃ choice : ∀ (X : Type) [TopologicalSpace X], IsFiniteCW X →
        (E : EuclideanLineBundle X) → IsOrientable E →
        H1Red (ThomSpace E) (thomBase (isSphere E)),
      (∀ (X : Type) [TopologicalSpace X] (hX : IsFiniteCW X)
        (E : EuclideanLineBundle X) (hE : IsOrientable E),
        IsIntegralThomClass E (choice X hX E hE)) ∧
      (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
        (hX : IsFiniteCW X) (hY : IsFiniteCW Y)
        (f : C(Y, X)) (E : EuclideanLineBundle X)
        (hE : IsOrientable E) (hfE : IsOrientable (pullbackBundle f E)),
        choice Y hY (pullbackBundle f E) hfE =
          h1Pullback (thomBase (isSphere (pullbackBundle f E))) (thomBase (isSphere E))
            (pullbackThomMap f E) rfl (choice X hX E hE)) := by
  rintro ⟨choice, hthom, hnat⟩
  have hA : IsOrientable bundleA := ⟨thomClassA, isIntegralThomClass_thomClassA⟩
  have hB : IsOrientable bundleB := ⟨thomClassB, isIntegralThomClass_thomClassB⟩
  exact no_compatible_pair
    ⟨choice unitInterval isFiniteCW_unitInterval bundleA hA,
     choice unitInterval isFiniteCW_unitInterval bundleB hB,
     hthom unitInterval isFiniteCW_unitInterval bundleA hA,
     hthom unitInterval isFiniteCW_unitInterval bundleB hB,
     universal_choice_compat_0 choice hnat hA hB,
     universal_choice_compat_1 choice hnat hA hB⟩

end

end Mo425846Proof

theorem OMA.solution : type_of% @OMA.S_mo_425846.main :=
  ⟨Mo425846Proof.isFiniteCW_unit,
   Mo425846Proof.isFiniteCW_unitInterval,
   ⟨Mo425846Proof.stdLineH1Equiv⟩,
   ⟨Mo425846Proof.thomClassA, Mo425846Proof.isIntegralThomClass_thomClassA⟩,
   ⟨Mo425846Proof.thomClassB, Mo425846Proof.isIntegralThomClass_thomClassB⟩,
   Mo425846Proof.fiberProdSet_pt0_A,
   Mo425846Proof.fiberProdSet_pt0_B,
   Mo425846Proof.fiberProdSet_pt1_A,
   Mo425846Proof.fiberProdSet_pt1_B,
   Mo425846Proof.endpointFiberSet_ne,
   ⟨Mo425846Proof.thomClassA, Mo425846Proof.thomClassB,
     Mo425846Proof.isIntegralThomClass_thomClassA,
     Mo425846Proof.isIntegralThomClass_thomClassB,
     Mo425846Proof.endpoint_compat_0⟩,
   ⟨Mo425846Proof.thomClassA, -Mo425846Proof.thomClassB,
     Mo425846Proof.isIntegralThomClass_thomClassA,
     Mo425846Proof.isIntegralThomClass_neg Mo425846Proof.isIntegralThomClass_thomClassB,
     Mo425846Proof.endpoint_compat_1⟩,
   Mo425846Proof.no_compatible_pair,
   Mo425846Proof.no_universal_choice⟩
