import OMAStatements.S_mo_262143

open MeasureTheory MeasureTheory.Measure OMA.S_mo_262143
open scoped NNReal ENNReal Pointwise

namespace OMA.P_mo_262143

section FieldModulus

variable {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F]

private lemma fieldModulus_zero : fieldModulus F 0 = 0 := by
  unfold fieldModulus
  simp

private lemma fieldModulus_ne_zero_eq {a : F} (ha : a ≠ 0) :
    fieldModulus F a = MeasureTheory.distribHaarChar F (Units.mk0 a ha) := by
  unfold fieldModulus
  simp [ha]

private lemma fieldModulus_pos {a : F} (ha : a ≠ 0) : 0 < fieldModulus F a := by
  rw [fieldModulus_ne_zero_eq ha]
  exact MeasureTheory.distribHaarChar_pos

private lemma fieldModulus_ne_zero {a : F} (ha : a ≠ 0) : fieldModulus F a ≠ 0 :=
  (fieldModulus_pos ha).ne'

private lemma fieldModulus_one : fieldModulus F 1 = 1 := by
  rw [fieldModulus_ne_zero_eq one_ne_zero]
  have h1 : Units.mk0 (1 : F) one_ne_zero = 1 := by
    ext
    rfl
  rw [h1, map_one]

private lemma fieldModulus_mul (a b : F) :
    fieldModulus F (a * b) = fieldModulus F a * fieldModulus F b := by
  by_cases ha : a = 0
  · subst ha
    simp [fieldModulus_zero]
  · by_cases hb : b = 0
    · subst hb
      simp [fieldModulus_zero]
    · have hab : a * b ≠ 0 := mul_ne_zero ha hb
      rw [fieldModulus_ne_zero_eq hab, fieldModulus_ne_zero_eq ha, fieldModulus_ne_zero_eq hb]
      have hu : Units.mk0 (a * b) hab = Units.mk0 a ha * Units.mk0 b hb := by
        ext
        rfl
      rw [hu, map_mul]

private lemma fieldModulus_inv (a : F) :
    fieldModulus F a⁻¹ = (fieldModulus F a)⁻¹ := by
  by_cases ha : a = 0
  · subst ha
    simp [fieldModulus_zero]
  · have hai : a⁻¹ ≠ 0 := inv_ne_zero ha
    rw [fieldModulus_ne_zero_eq hai, fieldModulus_ne_zero_eq ha]
    have hu : Units.mk0 a⁻¹ hai = (Units.mk0 a ha)⁻¹ := by
      ext
      rfl
    rw [hu, map_inv]

private lemma fieldModulus_prod {ι : Type*} (s : Finset ι) (f : ι → F) :
    fieldModulus F (∏ i ∈ s, f i) = ∏ i ∈ s, fieldModulus F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fieldModulus_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, fieldModulus_mul, ih]

private lemma map_mul_left_field
    [SecondCountableTopology F] [T2Space F] [MeasurableSpace F] [BorelSpace F]
    (μF : Measure F) [μF.IsAddHaarMeasure] {a : F} (ha : a ≠ 0) :
    μF.map (fun x : F => a * x) = (fieldModulus F a)⁻¹ • μF := by
  ext s hs
  have hmeas : Measurable (fun x : F => a * x) := (continuous_const_mul a).measurable
  rw [Measure.map_apply hmeas hs, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  let u : Fˣ := Units.mk0 a ha
  have hpre : (fun x : F => a * x) ⁻¹' s = u⁻¹ • s := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    simp [u, Units.smul_def]
  rw [hpre, ← MeasureTheory.distribHaarChar_mul μF u⁻¹ s, map_inv, fieldModulus_ne_zero_eq ha]

end FieldModulus

section MatrixScaling

variable {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  [LocallyCompactSpace F] [SecondCountableTopology F] [T2Space F]
  [MeasurableSpace F] [BorelSpace F]

omit [LocallyCompactSpace F] [SecondCountableTopology F] [T2Space F]
  [MeasurableSpace F] [BorelSpace F] in
private lemma continuous_matrix_toLin' {d : ℕ} (M : Matrix (Fin d) (Fin d) F) :
    Continuous (Matrix.toLin' M) := by
  refine continuous_pi fun i => ?_
  change Continuous (fun x : Fin d → F => ∑ j : Fin d, M i j * x j)
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

private lemma smul_map_diagonal_pi (μF : Measure F) [μF.IsAddHaarMeasure]
    {d : ℕ} {D : Fin d → F} (hD : (Matrix.diagonal D).det ≠ 0) :
    fieldModulus F (Matrix.diagonal D).det •
      (Measure.pi fun _ : Fin d => μF).map (Matrix.toLin' (Matrix.diagonal D)) =
      Measure.pi fun _ : Fin d => μF := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  simp only [Matrix.det_diagonal, Measure.coe_smul, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [Measure.map_apply (continuous_matrix_toLin' _).measurable (MeasurableSet.univ_pi hs)]
  have hpre : (Matrix.toLin' (Matrix.diagonal D)) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i : Fin d => (fun x : F => D i * x) ⁻¹' s i) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  rw [hpre, Measure.pi_pi, fieldModulus_prod, ENNReal.ofNNReal_finsetProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hDi : D i ≠ 0 := by
    rw [Matrix.det_diagonal] at hD
    exact Finset.prod_ne_zero_iff.1 hD i (Finset.mem_univ i)
  have hmap := congr_arg (fun m : Measure F => m (s i)) (map_mul_left_field μF hDi)
  rw [Measure.map_apply (continuous_const_mul (D i)).measurable (hs i),
    Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hmap
  rw [hmap, ← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ (fieldModulus_ne_zero hDi),
    ENNReal.coe_one, one_mul]

omit [T2Space F] in
private lemma map_transvection_pi (μF : Measure F) [μF.IsAddHaarMeasure]
    {d : ℕ} (t : Matrix.TransvectionStruct (Fin d) F) :
    (Measure.pi fun _ : Fin d => μF).map (Matrix.toLin' t.toMatrix) =
      Measure.pi fun _ : Fin d => μF := by
  have ht : Measurable (Matrix.toLin' t.toMatrix) := (continuous_matrix_toLin' _).measurable
  refine (Measure.pi_eq fun s hs => ?_).symm
  have h2s : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  simp_rw [← Measure.pi_pi, ← lintegral_indicator_one h2s]
  rw [lintegral_map (measurable_one.indicator h2s) ht]
  refine lintegral_eq_of_lmarginal_eq {t.i} ((measurable_one.indicator h2s).comp ht)
    (measurable_one.indicator h2s) ?_
  simp_rw [lmarginal_singleton]
  ext x
  cases t with | mk t_i t_j t_hij t_c =>
  have hupd : ∀ y : F,
      Matrix.toLin' (Matrix.TransvectionStruct.mk t_i t_j t_hij t_c).toMatrix
        (Function.update x t_i y) =
      Function.update x t_i (y + t_c * x t_j) := by
    intro y
    funext k
    simp only [Matrix.TransvectionStruct.toMatrix_mk, Matrix.toLin'_apply, Matrix.transvection,
      Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec, Pi.add_apply]
    by_cases hk : k = t_i
    · subst hk
      simp [Function.update_self, Function.update_of_ne t_hij.symm]
    · simp [Function.update_of_ne hk]
  simp only [hupd]
  exact lintegral_add_right_eq_self
    (fun y : F => (Set.univ.pi s).indicator (1 : (Fin d → F) → ℝ≥0∞) (Function.update x t_i y))
    (t_c * x t_j)

private lemma map_matrix_pi (μF : Measure F) [μF.IsAddHaarMeasure]
    {d : ℕ} {M : Matrix (Fin d) (Fin d) F} (hM : M.det ≠ 0) :
    (Measure.pi fun _ : Fin d => μF).map (Matrix.toLin' M) =
      (fieldModulus F M.det)⁻¹ • Measure.pi fun _ : Fin d => μF := by
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero _ M hM
  · intro D hD
    conv_rhs => rw [← smul_map_diagonal_pi μF hD]
    rw [smul_smul, inv_mul_cancel₀ (fieldModulus_ne_zero hD), one_smul]
  · intro t
    simp only [Matrix.TransvectionStruct.det, fieldModulus_one, inv_one, one_smul]
    exact map_transvection_pi μF t
  · intro A B _ _ ihA ihB
    rw [Matrix.toLin'_mul, Matrix.det_mul, LinearMap.coe_comp,
      ← Measure.map_map (continuous_matrix_toLin' A).measurable (continuous_matrix_toLin' B).measurable,
      ihB, Measure.map_smul, ihA, smul_smul, fieldModulus_mul, mul_inv, mul_comm]

end MatrixScaling

section TriangularScaling

private def tailFinset (r m : ℕ) : Finset (Fin r) :=
  Finset.univ.filter (fun i : Fin r => m ≤ i.1)

private lemma tailFinset_self (r : ℕ) : tailFinset r r = ∅ := by
  ext i
  simp [tailFinset, Nat.not_le_of_lt i.2]

private lemma tailFinset_zero (r : ℕ) : tailFinset r 0 = Finset.univ := by
  ext i
  simp [tailFinset]

private lemma tailFinset_step {r m : ℕ} (hm : m < r) :
    tailFinset r m = insert ⟨m, hm⟩ (tailFinset r (m + 1)) := by
  ext i
  simp only [tailFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]
  omega

private lemma notMem_tailFinset_succ {r m : ℕ} (hm : m < r) :
    (⟨m, hm⟩ : Fin r) ∉ tailFinset r (m + 1) := by
  simp [tailFinset]

private lemma map_triangular_pi
    {r : ℕ} {V : Fin r → Type} [∀ i, MeasurableSpace (V i)]
    (ν : ∀ i : Fin r, Measure (V i)) [∀ i, SigmaFinite (ν i)]
    (φ : (∀ i : Fin r, V i) → (∀ i : Fin r, V i)) (hφ : Measurable φ)
    (s : Fin r → ℝ≥0∞)
    (h_lt : ∀ (k i : Fin r) (u : ∀ j, V j) (v : V k),
      i < k → φ (Function.update u k v) i = φ u i)
    (h_fiber : ∀ (k : Fin r) (u : ∀ j, V j) (g : V k → ℝ≥0∞),
      Measurable g →
      ∫⁻ v, g (φ (Function.update u k v) k) ∂(ν k) = s k * ∫⁻ v, g v ∂(ν k)) :
    (Measure.pi ν).map φ = (∏ i : Fin r, s i) • Measure.pi ν := by
  have h_ind : ∀ (f : (∀ i, V i) → ℝ≥0∞) (hf : Measurable f) (n : ℕ) (hn : n ≤ r)
      (u : ∀ i, V i),
      lmarginal ν (tailFinset r (r - n)) (f ∘ φ) u =
        (∏ i ∈ tailFinset r (r - n), s i) * lmarginal ν (tailFinset r (r - n)) f (φ u) := by
    intro f hf n
    induction n with
    | zero =>
      intro _ u
      simp [tailFinset_self]
    | succ n ih =>
      intro hn u
      have hm : r - (n + 1) < r := by omega
      have hsucc : r - (n + 1) + 1 = r - n := by omega
      let k : Fin r := ⟨r - (n + 1), hm⟩
      have htail : tailFinset r (r - (n + 1)) = insert k (tailFinset r (r - n)) := by
        simpa [hsucc, k] using tailFinset_step hm
      have hk_notMem : k ∉ tailFinset r (r - n) := by
        simpa [hsucc, k] using notMem_tailFinset_succ hm
      rw [htail, Finset.prod_insert hk_notMem,
        lmarginal_insert _ (hf.comp hφ) hk_notMem u,
        lmarginal_insert _ hf hk_notMem (φ u)]
      have h_ih_step : ∀ v : V k,
          lmarginal ν (tailFinset r (r - n)) (f ∘ φ) (Function.update u k v) =
            (∏ i ∈ tailFinset r (r - n), s i) *
              lmarginal ν (tailFinset r (r - n)) f
                (Function.update (φ u) k (φ (Function.update u k v) k)) := by
        intro v
        rw [ih (Nat.le_of_succ_le hn) (Function.update u k v)]
        congr 1
        refine lmarginal_congr ν f fun i hi => ?_
        have hik : i.1 ≤ k.1 := by
          simp only [tailFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
          dsimp [k]
          omega
        rcases eq_or_lt_of_le hik with heq | hlt
        · have hik_eq : i = k := Fin.ext heq
          subst hik_eq
          rw [Function.update_self]
        · have hne : i ≠ k := Fin.ne_of_lt hlt
          rw [Function.update_of_ne hne, h_lt k i u v hlt]
      simp_rw [h_ih_step]
      have hmeas_inner : Measurable (fun w : V k =>
          lmarginal ν (tailFinset r (r - n)) f (Function.update (φ u) k w)) := by
        refine (hf.lmarginal ν).comp ?_
        exact measurable_pi_iff.mpr fun j => by
          by_cases hj : j = k
          · subst hj
            simp only [Function.update_self]
            exact measurable_id
          · simp only [Function.update_of_ne hj]
            exact measurable_const
      have hmeas_comp : Measurable (fun v : V k =>
          lmarginal ν (tailFinset r (r - n)) f
            (Function.update (φ u) k (φ (Function.update u k v) k))) := by
        refine hmeas_inner.comp ((measurable_pi_apply k).comp (hφ.comp ?_))
        exact measurable_pi_iff.mpr fun j => by
          by_cases hj : j = k
          · subst hj
            simp only [Function.update_self]
            exact measurable_id
          · simp only [Function.update_of_ne hj]
            exact measurable_const
      rw [lintegral_const_mul _ hmeas_comp, h_fiber k u _ hmeas_inner]
      ring
  ext E hE
  rw [Measure.map_apply hφ hE, Measure.smul_apply, smul_eq_mul,
    ← lintegral_indicator_one hE, ← lintegral_indicator_one (hφ hE)]
  have hcomp : (φ ⁻¹' E).indicator (1 : (∀ i, V i) → ℝ≥0∞) =
      E.indicator (1 : (∀ i, V i) → ℝ≥0∞) ∘ φ := by
    ext x
    simp [Set.indicator]
    rfl
  rw [hcomp]
  rcases isEmpty_or_nonempty (∀ i, V i) with hEmpty | ⟨⟨u₀⟩⟩
  · simp [lintegral_of_isEmpty]
  · have h0 := h_ind (E.indicator 1) (measurable_one.indicator hE) r (le_refl r) u₀
    simp only [Nat.sub_self, tailFinset_zero, lmarginal_univ] at h0
    exact h0

end TriangularScaling

section UnipotentGeneral

variable {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  [LocallyCompactSpace F] [SecondCountableTopology F] [T2Space F]
  [MeasurableSpace F] [BorelSpace F]
variable {r : ℕ} {d : Fin r → ℕ}
variable {M : Type} [Group M]
variable {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  [MeasurableSpace N] [BorelSpace N]
  [MulDistribMulAction M N] [ContinuousConstSMul M N]

omit [IsTopologicalRing F] [LocallyCompactSpace F] [SecondCountableTopology F] [T2Space F]
  [MeasurableSpace F] [BorelSpace F] [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  [ContinuousConstSMul M N] in
private lemma actLin_aux_eq (chart : TriangularUnipotentChart F d M N)
    (m : M) (i : Fin r) (v : Fin (d i) → F) :
    let u₀ := chart.toHomeomorph 1
    let x := chart.toHomeomorph.symm (Function.update u₀ i (u₀ i + v))
    (∀ j : Fin r, j < i → chart.toHomeomorph (m • x) j = u₀ j) ∧
    chart.toHomeomorph (m • x) i = u₀ i + (chart.actLin m i).mulVec v := by
  intro u₀ x
  have h1 : ∀ j : Fin r,
      u₀ j = (chart.actLin m j).mulVec (u₀ j) + chart.actShift m j u₀ := by
    intro j
    have h := chart.act_coord m 1 j
    rw [smul_one] at h
    exact h
  have hx_lt : ∀ j : Fin r, j < i → chart.toHomeomorph x j = u₀ j := by
    intro j hj
    dsimp [x]
    rw [chart.toHomeomorph.apply_symm_apply, Function.update_of_ne (Fin.ne_of_lt hj)]
  have hx_i : chart.toHomeomorph x i = u₀ i + v := by
    dsimp [x]
    rw [chart.toHomeomorph.apply_symm_apply, Function.update_self]
  constructor
  · intro j hj
    rw [chart.act_coord m x j, hx_lt j hj,
      chart.actShift_lt m j (chart.toHomeomorph x) u₀ (fun k hk => hx_lt k (lt_trans hk hj)),
      ← h1 j]
  · rw [chart.act_coord m x i, hx_i, Matrix.mulVec_add,
      chart.actShift_lt m i (chart.toHomeomorph x) u₀ hx_lt, add_right_comm, ← h1 i]

omit [IsTopologicalRing F] [LocallyCompactSpace F] [SecondCountableTopology F] [T2Space F]
  [MeasurableSpace F] [BorelSpace F] [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  [ContinuousConstSMul M N] in
private lemma actLin_one (chart : TriangularUnipotentChart F d M N) (i : Fin r) :
    chart.actLin 1 i = 1 := by
  ext a b
  have h := (actLin_aux_eq chart 1 i (Pi.single b 1)).2
  rw [one_smul, chart.toHomeomorph.apply_symm_apply, Function.update_self] at h
  have hv : (chart.actLin 1 i).mulVec (Pi.single b 1) = Pi.single b 1 :=
    (add_left_cancel h).symm
  have hval := congr_fun hv a
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using hval

omit [IsTopologicalRing F] [LocallyCompactSpace F] [SecondCountableTopology F] [T2Space F]
  [MeasurableSpace F] [BorelSpace F] [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  [ContinuousConstSMul M N] in
private lemma actLin_mul (chart : TriangularUnipotentChart F d M N) (m₁ m₂ : M) (i : Fin r) :
    chart.actLin (m₁ * m₂) i = chart.actLin m₁ i * chart.actLin m₂ i := by
  ext a b
  let u₀ := chart.toHomeomorph 1
  let v : Fin (d i) → F := Pi.single b 1
  let x := chart.toHomeomorph.symm (Function.update u₀ i (u₀ i + v))
  have hm₂ := actLin_aux_eq chart m₂ i v
  have hm₁₂ := (actLin_aux_eq chart (m₁ * m₂) i v).2
  have h1 : u₀ i = (chart.actLin m₁ i).mulVec (u₀ i) + chart.actShift m₁ i u₀ := by
    have h := chart.act_coord m₁ 1 i
    rw [smul_one] at h
    exact h
  have hcomp : chart.toHomeomorph (m₁ • (m₂ • x)) i =
      u₀ i + (chart.actLin m₁ i * chart.actLin m₂ i).mulVec v := by
    rw [chart.act_coord m₁ (m₂ • x) i, hm₂.2, Matrix.mulVec_add,
      chart.actShift_lt m₁ i (chart.toHomeomorph (m₂ • x)) u₀ hm₂.1,
      add_right_comm, ← h1, Matrix.mulVec_mulVec]
  rw [← mul_smul, hm₁₂] at hcomp
  have hv := add_left_cancel hcomp
  have hval := congr_fun hv a
  simpa [v, Matrix.mulVec_single] using hval

omit [IsTopologicalRing F] [LocallyCompactSpace F] [SecondCountableTopology F] [T2Space F]
  [MeasurableSpace F] [BorelSpace F] [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  [ContinuousConstSMul M N] in
private lemma actLin_det_ne_zero (chart : TriangularUnipotentChart F d M N) (m : M) (i : Fin r) :
    (chart.actLin m i).det ≠ 0 := by
  intro h0
  have hmul : (chart.actLin m i * chart.actLin m⁻¹ i).det = 1 := by
    rw [← actLin_mul chart m m⁻¹ i, mul_inv_cancel, actLin_one chart i, Matrix.det_one]
  rw [Matrix.det_mul, h0, zero_mul] at hmul
  exact zero_ne_one hmul

omit [IsTopologicalRing F] [LocallyCompactSpace F] [SecondCountableTopology F] [T2Space F]
  [MeasurableSpace F] [BorelSpace F] [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  [ContinuousConstSMul M N] in
private lemma actLin_inv_det (chart : TriangularUnipotentChart F d M N) (m : M) (i : Fin r) :
    (chart.actLin m⁻¹ i).det = ((chart.actLin m i).det)⁻¹ := by
  have hmul : (chart.actLin m i).det * (chart.actLin m⁻¹ i).det = 1 := by
    rw [← Matrix.det_mul, ← actLin_mul chart m m⁻¹ i, mul_inv_cancel, actLin_one chart i,
      Matrix.det_one]
  exact eq_inv_of_mul_eq_one_right hmul

omit [T2Space F] [ContinuousConstSMul M N] in
private lemma unipotentMeasure_map_mul_left (μF : Measure F) [μF.IsAddHaarMeasure]
    (chart : TriangularUnipotentChart F d M N) (g : N) :
    (unipotentMeasure μF d chart.toHomeomorph).map (g * ·) =
      unipotentMeasure μF d chart.toHomeomorph := by
  let e := chart.toHomeomorph
  let φ : GradedVec F d → GradedVec F d := fun u => e (g * e.symm u)
  have hφ : Measurable φ :=
    (e.continuous.comp ((continuous_const_mul g).comp e.symm.continuous)).measurable
  have hmap_grad : (gradedMeasure μF d).map φ = gradedMeasure μF d := by
    have h := map_triangular_pi (fun i : Fin r => Measure.pi fun _ : Fin (d i) => μF)
      φ hφ (fun _ => 1)
      (by
        intro k i u v hik
        dsimp [φ]
        rw [chart.mul_coord g (e.symm (Function.update u k v)) i,
          chart.mul_coord g (e.symm u) i,
          e.apply_symm_apply, e.apply_symm_apply,
          Function.update_of_ne (Fin.ne_of_lt hik)]
        congr 1
        refine chart.cocycle_lt i (e g) (e g) (Function.update u k v) u fun j hj => ?_
        exact ⟨rfl, Function.update_of_ne (Fin.ne_of_lt (lt_trans hj hik)) v u⟩)
      (by
        intro k u f _
        rw [one_mul]
        have hstep : ∀ v : Fin (d k) → F,
            φ (Function.update u k v) k =
              v + (e g k + chart.cocycle k (e g) u) := by
          intro v
          dsimp [φ]
          rw [chart.mul_coord g (e.symm (Function.update u k v)) k,
            e.apply_symm_apply, Function.update_self,
            chart.cocycle_lt k (e g) (e g) (Function.update u k v) u
              (fun j hj => ⟨rfl, Function.update_of_ne (Fin.ne_of_lt hj) v u⟩)]
          abel
        simp_rw [hstep]
        exact lintegral_add_right_eq_self f (e g k + chart.cocycle k (e g) u))
    simpa [gradedMeasure] using h
  unfold unipotentMeasure
  rw [Measure.map_map (continuous_const_mul g).measurable e.symm.continuous.measurable]
  have hcomp : ((g * ·) ∘ e.symm) = e.symm ∘ φ := by
    ext u
    simp [φ, e]
  rw [hcomp, ← Measure.map_map e.symm.continuous.measurable hφ, hmap_grad]

omit [T2Space F] [ContinuousConstSMul M N] in
private lemma unipotentMeasure_map_mul_right (μF : Measure F) [μF.IsAddHaarMeasure]
    (chart : TriangularUnipotentChart F d M N) (g : N) :
    (unipotentMeasure μF d chart.toHomeomorph).map (· * g) =
      unipotentMeasure μF d chart.toHomeomorph := by
  let e := chart.toHomeomorph
  let φ : GradedVec F d → GradedVec F d := fun u => e (e.symm u * g)
  have hφ : Measurable φ :=
    (e.continuous.comp ((continuous_mul_const g).comp e.symm.continuous)).measurable
  have hmap_grad : (gradedMeasure μF d).map φ = gradedMeasure μF d := by
    have h := map_triangular_pi (fun i : Fin r => Measure.pi fun _ : Fin (d i) => μF)
      φ hφ (fun _ => 1)
      (by
        intro k i u v hik
        dsimp [φ]
        rw [chart.mul_coord (e.symm (Function.update u k v)) g i,
          chart.mul_coord (e.symm u) g i,
          e.apply_symm_apply, e.apply_symm_apply,
          Function.update_of_ne (Fin.ne_of_lt hik)]
        congr 1
        refine chart.cocycle_lt i (Function.update u k v) u (e g) (e g) fun j hj => ?_
        exact ⟨Function.update_of_ne (Fin.ne_of_lt (lt_trans hj hik)) v u, rfl⟩)
      (by
        intro k u f _
        rw [one_mul]
        have hstep : ∀ v : Fin (d k) → F,
            φ (Function.update u k v) k =
              v + (e g k + chart.cocycle k u (e g)) := by
          intro v
          dsimp [φ]
          rw [chart.mul_coord (e.symm (Function.update u k v)) g k,
            e.apply_symm_apply, Function.update_self,
            chart.cocycle_lt k (Function.update u k v) u (e g) (e g)
              (fun j hj => ⟨Function.update_of_ne (Fin.ne_of_lt hj) v u, rfl⟩)]
          abel
        simp_rw [hstep]
        exact lintegral_add_right_eq_self f (e g k + chart.cocycle k u (e g)))
    simpa [gradedMeasure] using h
  unfold unipotentMeasure
  rw [Measure.map_map (continuous_mul_const g).measurable e.symm.continuous.measurable]
  have hcomp : ((· * g) ∘ e.symm) = e.symm ∘ φ := by
    ext u
    simp [φ, e]
  rw [hcomp, ← Measure.map_map e.symm.continuous.measurable hφ, hmap_grad]

omit [ContinuousConstSMul M N] in
private lemma unipotentMeasure_isHaarMeasure (μF : Measure F) [μF.IsAddHaarMeasure]
    (chart : TriangularUnipotentChart F d M N) :
    (unipotentMeasure μF d chart.toHomeomorph).IsHaarMeasure := by
  let e := chart.toHomeomorph
  have hleft : (unipotentMeasure μF d e).IsMulLeftInvariant :=
    ⟨fun g => unipotentMeasure_map_mul_left μF chart g⟩
  have hgrad_fin : IsFiniteMeasureOnCompacts (gradedMeasure μF d) := by
    unfold gradedMeasure
    infer_instance
  have hgrad_open : IsOpenPosMeasure (gradedMeasure μF d) := by
    unfold gradedMeasure
    infer_instance
  have hfin : IsFiniteMeasureOnCompacts (unipotentMeasure μF d e) := by
    constructor
    intro K hK
    have hK_closed : IsClosed K := by
      have hpre_img : e ⁻¹' (e '' K) = K := Set.preimage_image_eq K e.injective
      rw [← hpre_img]
      exact (hK.image e.continuous).isClosed.preimage e.continuous
    unfold unipotentMeasure
    rw [Measure.map_apply e.symm.continuous.measurable hK_closed.measurableSet]
    have hpre : e.symm ⁻¹' K = e '' K := by
      ext u
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hu
        exact ⟨e.symm u, hu, e.apply_symm_apply u⟩
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
    rw [hpre]
    exact (hK.image e.continuous).measure_lt_top
  have hopen : IsOpenPosMeasure (unipotentMeasure μF d e) :=
    e.symm.continuous.isOpenPosMeasure_map e.symm.surjective
  exact ⟨⟩

private lemma unipotentMeasure_map_smul (μF : Measure F) [μF.IsAddHaarMeasure]
    (chart : TriangularUnipotentChart F d M N) (m : M) :
    (unipotentMeasure μF d chart.toHomeomorph).map (fun x : N => m • x) =
      (∏ i : Fin r, fieldModulus F (chart.actLin m i).det)⁻¹ •
        unipotentMeasure μF d chart.toHomeomorph := by
  let e := chart.toHomeomorph
  let φ : GradedVec F d → GradedVec F d := fun u => e (m • e.symm u)
  have hφ : Measurable φ :=
    (e.continuous.comp ((continuous_const_smul m).comp e.symm.continuous)).measurable
  have hmap_grad : (gradedMeasure μF d).map φ =
      (∏ i : Fin r, (((fieldModulus F (chart.actLin m i).det)⁻¹ : ℝ≥0) : ℝ≥0∞)) •
        gradedMeasure μF d := by
    have h := map_triangular_pi (fun i : Fin r => Measure.pi fun _ : Fin (d i) => μF)
      φ hφ (fun i => (((fieldModulus F (chart.actLin m i).det)⁻¹ : ℝ≥0) : ℝ≥0∞))
      (by
        intro k i u v hik
        dsimp [φ]
        rw [chart.act_coord m (e.symm (Function.update u k v)) i,
          chart.act_coord m (e.symm u) i,
          e.apply_symm_apply, e.apply_symm_apply,
          Function.update_of_ne (Fin.ne_of_lt hik)]
        congr 1
        exact chart.actShift_lt m i (Function.update u k v) u
          (fun j hj => Function.update_of_ne (Fin.ne_of_lt (lt_trans hj hik)) v u))
      (by
        intro k u f hf
        have hstep : ∀ v : Fin (d k) → F,
            φ (Function.update u k v) k =
              Matrix.toLin' (chart.actLin m k) v + chart.actShift m k u := by
          intro v
          dsimp [φ]
          rw [chart.act_coord m (e.symm (Function.update u k v)) k,
            e.apply_symm_apply, Function.update_self,
            chart.actShift_lt m k (Function.update u k v) u
              (fun j hj => Function.update_of_ne (Fin.ne_of_lt hj) v u)]
        simp_rw [hstep]
        let f' : (Fin (d k) → F) → ℝ≥0∞ := fun w => f (w + chart.actShift m k u)
        have hf' : Measurable f' := hf.comp (measurable_id.add measurable_const)
        have hlin : Measurable (Matrix.toLin' (chart.actLin m k)) :=
          (continuous_matrix_toLin' _).measurable
        calc
          ∫⁻ v, f (Matrix.toLin' (chart.actLin m k) v + chart.actShift m k u)
              ∂(Measure.pi fun _ : Fin (d k) => μF)
              = ∫⁻ w, f' w ∂((Measure.pi fun _ : Fin (d k) => μF).map
                  (Matrix.toLin' (chart.actLin m k))) :=
                (lintegral_map hf' hlin).symm
          _ = ∫⁻ w, f' w ∂(((fieldModulus F (chart.actLin m k).det)⁻¹ : ℝ≥0) •
                  Measure.pi fun _ : Fin (d k) => μF) := by
                rw [map_matrix_pi μF (actLin_det_ne_zero chart m k)]
          _ = (((fieldModulus F (chart.actLin m k).det)⁻¹ : ℝ≥0) : ℝ≥0∞) *
                ∫⁻ w, f (w + chart.actShift m k u) ∂(Measure.pi fun _ : Fin (d k) => μF) := by
                rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
          _ = (((fieldModulus F (chart.actLin m k).det)⁻¹ : ℝ≥0) : ℝ≥0∞) *
                ∫⁻ w, f w ∂(Measure.pi fun _ : Fin (d k) => μF) := by
                rw [lintegral_add_right_eq_self f (chart.actShift m k u)])
    simpa [gradedMeasure] using h
  have hprod : (∏ i : Fin r, (((fieldModulus F (chart.actLin m i).det)⁻¹ : ℝ≥0) : ℝ≥0∞)) =
      (((∏ i : Fin r, fieldModulus F (chart.actLin m i).det)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofNNReal_finsetProd, Finset.prod_inv_distrib]
  unfold unipotentMeasure
  rw [Measure.map_map (continuous_const_smul m).measurable e.symm.continuous.measurable]
  have hcomp : ((fun x : N => m • x) ∘ e.symm) = e.symm ∘ φ := by
    ext u
    simp [φ, e]
  rw [hcomp, ← Measure.map_map e.symm.continuous.measurable hφ, hmap_grad, hprod, Measure.map_smul]
  rfl

private lemma unipotentMeasure_smul_image (μF : Measure F) [μF.IsAddHaarMeasure]
    (chart : TriangularUnipotentChart F d M N) (m : M) (E : Set N) :
    unipotentMeasure μF d chart.toHomeomorph ((fun x : N => m • x) '' E) =
      (∏ i : Fin r, fieldModulus F (chart.actLin m i).det) •
        unipotentMeasure μF d chart.toHomeomorph E := by
  let hme : N ≃ᵐ N :=
    { toFun := fun x => m⁻¹ • x
      invFun := fun x => m • x
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      measurable_toFun := (continuous_const_smul m⁻¹).measurable
      measurable_invFun := (continuous_const_smul m).measurable }
  have himg : (fun x : N => m • x) '' E = hme ⁻¹' E := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, hme, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨m⁻¹ • x, hx, by simp⟩
  rw [himg, ← hme.map_apply E]
  change ((unipotentMeasure μF d chart.toHomeomorph).map (fun x : N => m⁻¹ • x)) E = _
  rw [unipotentMeasure_map_smul μF chart m⁻¹, Measure.smul_apply]
  congr 1
  have hprod_inv : (∏ i : Fin r, fieldModulus F (chart.actLin m⁻¹ i).det)⁻¹ =
      ∏ i : Fin r, fieldModulus F (chart.actLin m i).det := by
    simp_rw [actLin_inv_det chart m, fieldModulus_inv]
    rw [Finset.prod_inv_distrib, inv_inv]
  exact hprod_inv

private lemma part1_proof (μF : Measure F) [μF.IsAddHaarMeasure]
    (chart : TriangularUnipotentChart F d M N) :
    let μN := unipotentMeasure μF d chart.toHomeomorph
    μN.IsHaarMeasure ∧
    μN.IsMulRightInvariant ∧
    ∃ δ : M →* ℝ≥0,
      (∀ m : M, δ m = (∏ i : Fin r, fieldModulus F (chart.actLin m i).det)⁻¹) ∧
      (∀ m : M, 0 < δ m) ∧
      (∀ (m : M) (E : Set N),
        μN ((fun x => m • x) '' E) =
          (∏ i : Fin r, fieldModulus F (chart.actLin m i).det) • μN E) ∧
      (∀ (m : M) (E : Set N),
        μN E = δ m • μN ((fun x => m • x) '' E)) ∧
      (∀ m₁ m₂ : M, δ (m₁ * m₂ * m₁⁻¹ * m₂⁻¹) = 1) ∧
      (∀ [MeasurableSpace M] [MeasurableMul M] (μM : Measure M) [μM.IsMulLeftInvariant]
          (m₀ : M) (n₀ : N) (f : N × M → ℝ≥0∞),
        ∫⁻ m, (δ m : ℝ≥0∞) * ∫⁻ n, f (n₀ * (m₀ • n), m₀ * m) ∂μN ∂μM =
          ∫⁻ m, (δ m : ℝ≥0∞) * ∫⁻ n, f (n, m) ∂μN ∂μM) := by
  intro μN
  have hHaar : μN.IsHaarMeasure := unipotentMeasure_isHaarMeasure μF chart
  have hRight : μN.IsMulRightInvariant := ⟨fun g => unipotentMeasure_map_mul_right μF chart g⟩
  refine ⟨hHaar, hRight, ?_⟩
  let δ : M →* ℝ≥0 :=
    { toFun := fun m => (∏ i : Fin r, fieldModulus F (chart.actLin m i).det)⁻¹
      map_one' := by
        simp [actLin_one chart, fieldModulus_one]
      map_mul' := fun m₁ m₂ => by
        simp_rw [actLin_mul chart m₁ m₂, Matrix.det_mul, fieldModulus_mul, Finset.prod_mul_distrib,
          mul_inv] }
  have hδ_pos : ∀ m : M, 0 < δ m := by
    intro m
    dsimp [δ]
    rw [inv_pos]
    exact Finset.prod_pos fun i _ => fieldModulus_pos (actLin_det_ne_zero chart m i)
  refine ⟨δ, fun _ => rfl, hδ_pos, fun m E => unipotentMeasure_smul_image μF chart m E, ?_, ?_, ?_⟩
  · intro m E
    rw [unipotentMeasure_smul_image μF chart m E]
    have hprod_ne : (∏ i : Fin r, fieldModulus F (chart.actLin m i).det) ≠ 0 :=
      (Finset.prod_pos fun i _ => fieldModulus_pos (actLin_det_ne_zero chart m i)).ne'
    change μN E = (δ m : ℝ≥0∞) * ((∏ i : Fin r, fieldModulus F (chart.actLin m i).det : ℝ≥0) * μN E)
    dsimp [δ]
    rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hprod_ne, ENNReal.coe_one, one_mul]
  · intro m₁ m₂
    have h1 : δ m₁ ≠ 0 := (hδ_pos m₁).ne'
    have h2 : δ m₂ ≠ 0 := (hδ_pos m₂).ne'
    have hinv1 : δ m₁⁻¹ = (δ m₁)⁻¹ := by
      have h := δ.map_mul m₁ m₁⁻¹
      rw [mul_inv_cancel, map_one] at h
      exact eq_inv_of_mul_eq_one_right h.symm
    have hinv2 : δ m₂⁻¹ = (δ m₂)⁻¹ := by
      have h := δ.map_mul m₂ m₂⁻¹
      rw [mul_inv_cancel, map_one] at h
      exact eq_inv_of_mul_eq_one_right h.symm
    simp only [map_mul, hinv1, hinv2]
    calc
      δ m₁ * δ m₂ * (δ m₁)⁻¹ * (δ m₂)⁻¹
          = (δ m₁ * (δ m₁)⁻¹) * (δ m₂ * (δ m₂)⁻¹) := by ring
      _ = 1 * 1 := by rw [mul_inv_cancel₀ h1, mul_inv_cancel₀ h2]
      _ = 1 := one_mul 1
  · intro _ _ μM _ m₀ n₀ f
    let e₀ : N ≃ᵐ N :=
      { toFun := fun x => m₀ • x
        invFun := fun x => m₀⁻¹ • x
        left_inv := fun x => by simp
        right_inv := fun x => by simp
        measurable_toFun := (continuous_const_smul m₀).measurable
        measurable_invFun := (continuous_const_smul m₀⁻¹).measurable }
    have hinner : ∀ m : M,
        (δ m : ℝ≥0∞) * ∫⁻ n, f (n₀ * (m₀ • n), m₀ * m) ∂μN =
          (δ (m₀ * m) : ℝ≥0∞) * ∫⁻ n, f (n, m₀ * m) ∂μN := by
      intro m
      have h1 : ∫⁻ n, f (n₀ * (m₀ • n), m₀ * m) ∂μN =
          ∫⁻ w, f (n₀ * w, m₀ * m) ∂(μN.map e₀) :=
        (lintegral_map_equiv (fun w => f (n₀ * w, m₀ * m)) e₀).symm
      have hmap : μN.map e₀ = δ m₀ • μN := unipotentMeasure_map_smul μF chart m₀
      rw [h1, hmap, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
        lintegral_mul_left_eq_self (fun w => f (w, m₀ * m)) n₀,
        ← mul_assoc, ← ENNReal.coe_mul, mul_comm (δ m) (δ m₀), ← map_mul]
    simp_rw [hinner]
    exact lintegral_mul_left_eq_self
      (fun m => (δ m : ℝ≥0∞) * ∫⁻ n, f (n, m) ∂μN) m₀

end UnipotentGeneral

section RelativeRoots

private lemma part2_proof
    {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [LocallyCompactSpace F] [SecondCountableTopology F] [T2Space F]
    [MeasurableSpace F] [BorelSpace F]
    (μF : Measure F) [μF.IsAddHaarMeasure]
    {r : ℕ} {d : Fin r → ℕ}
    {M : Type} [Group M]
    {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [MeasurableSpace N] [BorelSpace N]
    [MulDistribMulAction M N] [ContinuousConstSMul M N]
    (chart : TriangularUnipotentChart F d M N)
    {T : Type} [Group T] (ι : T →* M)
    {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    (α : Φ → (T →* Fˣ))
    (rootOf : ∀ i : Fin r, Fin (d i) → Φ)
    (hdiag : ∀ (a : T) (i : Fin r),
      chart.actLin (ι a) i = Matrix.diagonal (fun k : Fin (d i) => (α (rootOf i k) a : F))) :
    let μN := unipotentMeasure μF d chart.toHomeomorph
    ∀ (a : T) (E : Set N),
      μN ((fun x => (ι a) • x) '' E) =
        (∏ β : Φ, fieldModulus F (α β a : F) ^ rootMult rootOf β) • μN E ∧
      μN E =
        (∏ β : Φ, fieldModulus F (α β a : F) ^ rootMult rootOf β)⁻¹ •
          μN ((fun x => (ι a) • x) '' E) := by
  intro μN a E
  obtain ⟨_, _, δ, hδ_eq, _, hscale, hinv, _, _⟩ := part1_proof μF chart
  have hprod : (∏ i : Fin r, fieldModulus F (chart.actLin (ι a) i).det) =
      ∏ β : Φ, fieldModulus F (α β a : F) ^ rootMult rootOf β := by
    calc
      ∏ i : Fin r, fieldModulus F (chart.actLin (ι a) i).det
          = ∏ i : Fin r, fieldModulus F (∏ k : Fin (d i), (α (rootOf i k) a : F)) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [hdiag a i, Matrix.det_diagonal]
      _ = ∏ i : Fin r, ∏ k : Fin (d i), fieldModulus F (α (rootOf i k) a : F) := by
            refine Finset.prod_congr rfl fun i _ => fieldModulus_prod _ _
      _ = ∏ i : Fin r, ∏ β : Φ,
            ∏ k ∈ Finset.univ.filter (fun k : Fin (d i) => rootOf i k = β),
              fieldModulus F (α (rootOf i k) a : F) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            exact (Finset.prod_fiberwise_of_maps_to (fun k _ => Finset.mem_univ (rootOf i k))
              (fun k => fieldModulus F (α (rootOf i k) a : F))).symm
      _ = ∏ i : Fin r, ∏ β : Φ,
            fieldModulus F (α β a : F) ^
              (Finset.univ.filter (fun k : Fin (d i) => rootOf i k = β)).card := by
            refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun β _ => ?_
            calc
              ∏ k ∈ Finset.univ.filter (fun k : Fin (d i) => rootOf i k = β),
                  fieldModulus F (α (rootOf i k) a : F)
                  = ∏ _k ∈ Finset.univ.filter (fun k : Fin (d i) => rootOf i k = β),
                      fieldModulus F (α β a : F) := by
                        refine Finset.prod_congr rfl fun k hk => ?_
                        rw [(Finset.mem_filter.mp hk).2]
              _ = fieldModulus F (α β a : F) ^
                    (Finset.univ.filter (fun k : Fin (d i) => rootOf i k = β)).card :=
                      Finset.prod_const _
      _ = ∏ β : Φ, ∏ i : Fin r,
            fieldModulus F (α β a : F) ^
              (Finset.univ.filter (fun k : Fin (d i) => rootOf i k = β)).card :=
            Finset.prod_comm
      _ = ∏ β : Φ, fieldModulus F (α β a : F) ^ rootMult rootOf β := by
            refine Finset.prod_congr rfl fun β _ => ?_
            rw [Finset.prod_pow_eq_pow_sum]
            rfl
  constructor
  · rw [← hprod]
    exact hscale (ι a) E
  · rw [← hprod, ← hδ_eq (ι a)]
    exact hinv (ι a) E

end RelativeRoots

section HeisenbergBenchmark

private lemma fieldModulus_real (a : ℝ) : fieldModulus ℝ a = ‖a‖₊ := by
  by_cases ha : a = 0
  · subst ha
    simp [fieldModulus_zero]
  · rw [fieldModulus_ne_zero_eq ha]
    have hs0 : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) ≠ 0 := by
      simp [Real.volume_Icc]
    have hstop : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) ≠ ∞ := by
      simp [Real.volume_Icc]
    refine MeasureTheory.distribHaarChar_eq_of_measure_smul_eq_mul hs0 hstop ?_
    have hsmul : (Units.mk0 a ha) • Set.Icc (0 : ℝ) 1 =
        (fun x : ℝ => a⁻¹ * x) ⁻¹' Set.Icc (0 : ℝ) 1 := by
      ext x
      rw [Set.mem_smul_set_iff_inv_smul_mem]
      simp [Units.smul_def]
    rw [hsmul, Real.volume_preimage_mul_left (inv_ne_zero ha), inv_inv,
      ← Real.norm_eq_abs, ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]

private noncomputable def heisenbergChart :
    TriangularUnipotentChart ℝ heisenbergDim ℂˣ Heisenberg3 where
  toHomeomorph := heisenbergHomeomorph
  cocycle i u v :=
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => fun _ =>
        u ⟨0, by decide⟩ ⟨0, by decide⟩ * v ⟨0, by decide⟩ ⟨1, by decide⟩ -
        u ⟨0, by decide⟩ ⟨1, by decide⟩ * v ⟨0, by decide⟩ ⟨0, by decide⟩
  mul_coord x y i := by
    match i with
    | ⟨0, _⟩ =>
      funext k
      match k with
      | ⟨0, _⟩ =>
        change (x.z + y.z).re = x.z.re + y.z.re + 0
        simp
      | ⟨1, _⟩ =>
        change (x.z + y.z).im = x.z.im + y.z.im + 0
        simp
    | ⟨1, _⟩ =>
      funext k
      match k with
      | ⟨0, _⟩ =>
        change x.t + y.t + (starRingEnd ℂ x.z * y.z).im =
          x.t + y.t + (x.z.re * y.z.im - x.z.im * y.z.re)
        simp [Complex.mul_im]
        ring
  cocycle_lt i u₁ u₂ v₁ v₂ h := by
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      have h0 := h ⟨0, by omega⟩ (by simp)
      funext _
      change u₁ ⟨0, by decide⟩ ⟨0, by decide⟩ * v₁ ⟨0, by decide⟩ ⟨1, by decide⟩ -
          u₁ ⟨0, by decide⟩ ⟨1, by decide⟩ * v₁ ⟨0, by decide⟩ ⟨0, by decide⟩ =
        u₂ ⟨0, by decide⟩ ⟨0, by decide⟩ * v₂ ⟨0, by decide⟩ ⟨1, by decide⟩ -
          u₂ ⟨0, by decide⟩ ⟨1, by decide⟩ * v₂ ⟨0, by decide⟩ ⟨0, by decide⟩
      rw [h0.1, h0.2]
  actLin w i :=
    match i with
    | ⟨0, _⟩ => !![(w : ℂ).re, -(w : ℂ).im; (w : ℂ).im, (w : ℂ).re]
    | ⟨1, _⟩ => !![Complex.normSq (w : ℂ)]
  actShift _ _ _ := 0
  act_coord w x i := by
    match i with
    | ⟨0, _⟩ =>
      funext k
      match k with
      | ⟨0, _⟩ =>
        change ((w : ℂ) * x.z).re =
          ((!![(w : ℂ).re, -(w : ℂ).im; (w : ℂ).im, (w : ℂ).re]).mulVec
            (heisenbergHomeomorph x ⟨0, by decide⟩)) ⟨0, by decide⟩ + 0
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_re, heisenbergHomeomorph]
        ring
      | ⟨1, _⟩ =>
        change ((w : ℂ) * x.z).im =
          ((!![(w : ℂ).re, -(w : ℂ).im; (w : ℂ).im, (w : ℂ).re]).mulVec
            (heisenbergHomeomorph x ⟨0, by decide⟩)) ⟨1, by decide⟩ + 0
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_im, heisenbergHomeomorph]
        ring
    | ⟨1, _⟩ =>
      funext k
      match k with
      | ⟨0, _⟩ =>
        change Complex.normSq (w : ℂ) * x.t =
          ((!![Complex.normSq (w : ℂ)]).mulVec
            (heisenbergHomeomorph x ⟨1, by decide⟩)) ⟨0, by decide⟩ + 0
        simp [Matrix.mulVec, dotProduct, heisenbergHomeomorph]
  actShift_lt _ _ _ _ _ := rfl

private lemma part3_proof :
    (∃ x y : Heisenberg3, x * y ≠ y * x) ∧
    heisenbergMeasure.IsHaarMeasure ∧
    heisenbergMeasure.IsMulRightInvariant ∧
    (∀ (w : ℂˣ) (E : Set Heisenberg3),
      heisenbergMeasure ((fun x => w • x) '' E) =
        (‖(w : ℂ)‖₊ ^ 4) • heisenbergMeasure E) ∧
    (∀ (a : ℝˣ) (E : Set Heisenberg3),
      heisenbergMeasure ((fun x => (Units.map Complex.ofRealHom.toMonoidHom a) • x) '' E) =
        (‖(a : ℝ)‖₊ ^ 4) • heisenbergMeasure E) := by
  have hnonab : ∃ x y : Heisenberg3, x * y ≠ y * x := by
    refine ⟨⟨1, 0⟩, ⟨Complex.I, 0⟩, ?_⟩
    intro heq
    have ht := congr_arg Heisenberg3.t heq
    change (0 : ℝ) + 0 + (starRingEnd ℂ (1 : ℂ) * Complex.I).im =
      0 + 0 + (starRingEnd ℂ Complex.I * 1).im at ht
    simp at ht
    linarith
  obtain ⟨hHaar, hRight, _, _, _, hscale, _, _, _⟩ := part1_proof (volume : Measure ℝ) heisenbergChart
  have hcomplex : ∀ (w : ℂˣ) (E : Set Heisenberg3),
      heisenbergMeasure ((fun x => w • x) '' E) =
        (‖(w : ℂ)‖₊ ^ 4) • heisenbergMeasure E := by
    intro w E
    have hs := hscale w E
    have hdet0 : (heisenbergChart.actLin w 0).det = ‖(w : ℂ)‖ ^ 2 := by
      change (!![(w : ℂ).re, -(w : ℂ).im; (w : ℂ).im, (w : ℂ).re]).det = ‖(w : ℂ)‖ ^ 2
      rw [Matrix.det_fin_two_of]
      have hn : Complex.normSq (w : ℂ) = ‖(w : ℂ)‖ ^ 2 := Complex.normSq_eq_norm_sq (w : ℂ)
      rw [← hn, Complex.normSq_apply]
      ring
    have hdet1 : (heisenbergChart.actLin w 1).det = ‖(w : ℂ)‖ ^ 2 := by
      change (!![Complex.normSq (w : ℂ)]).det = ‖(w : ℂ)‖ ^ 2
      rw [Matrix.det_fin_one_of, Complex.normSq_eq_norm_sq]
    have hmod_sq : fieldModulus ℝ (‖(w : ℂ)‖ ^ 2) = ‖(w : ℂ)‖₊ ^ 2 := by
      rw [fieldModulus_real]
      ext
      simp
    have hprod : (∏ i : Fin 2, fieldModulus ℝ (heisenbergChart.actLin w i).det) =
        ‖(w : ℂ)‖₊ ^ 4 := by
      rw [Fin.prod_univ_two, hdet0, hdet1, hmod_sq]
      ring
    change heisenbergMeasure ((fun x => w • x) '' E) =
      (∏ i : Fin 2, fieldModulus ℝ (heisenbergChart.actLin w i).det) • heisenbergMeasure E at hs
    rwa [hprod] at hs
  refine ⟨hnonab, hHaar, hRight, hcomplex, ?_⟩
  intro a E
  have h := hcomplex (Units.map Complex.ofRealHom.toMonoidHom a) E
  simpa [Complex.nnnorm_real] using h

end HeisenbergBenchmark

end OMA.P_mo_262143

theorem OMA.solution : type_of% @OMA.S_mo_262143.main := by
  refine ⟨?_, ?_, OMA.P_mo_262143.part3_proof⟩
  · intro F _ _ _ _ _ _ _ _ μF _ r d M _ N _ _ _ _ _ _ _ chart
    exact OMA.P_mo_262143.part1_proof μF chart
  · intro F _ _ _ _ _ _ _ _ μF _ r d M _ N _ _ _ _ _ _ _ chart T _ ι Φ _ _ α rootOf hdiag
    exact OMA.P_mo_262143.part2_proof μF chart ι α rootOf hdiag
