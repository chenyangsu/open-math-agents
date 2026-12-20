import OMAStatements.S_mo_457388

namespace OMA_Proof_mo_457388

open OMA.S_mo_457388 MeasureTheory TemperedDistribution FourierTransform Filter Metric Set
open scoped SchwartzMap ContDiff LineDeriv Topology Real ENNReal Manifold

/-! ### Section 1: Multi-index helpers, coordinate derivatives, Fourier formulas, Leibniz rules -/

lemma mem_multiIndexFinset {d m : ℕ} {α : Fin d → ℕ} :
    α ∈ multiIndexFinset d m ↔ ∑ i, α i ≤ m := by
  simp only [multiIndexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
    and_iff_right_iff_imp]
  intro h i
  exact le_trans (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ i)) h

lemma mem_principalMultiIndexFinset {d m : ℕ} {α : Fin d → ℕ} :
    α ∈ principalMultiIndexFinset d m ↔ ∑ i, α i = m := by
  simp only [principalMultiIndexFinset, Finset.mem_filter, mem_multiIndexFinset,
    and_iff_right_iff_imp]
  intro h; exact h.le

noncomputable def eVec {d : ℕ} (i : Fin d) : Rn d := EuclideanSpace.single i 1

lemma norm_eVec {d : ℕ} (i : Fin d) : ‖eVec i‖ = 1 := by
  simp [eVec]

lemma inner_eVec {d : ℕ} (ξ : Rn d) (i : Fin d) : inner ℝ ξ (eVec i) = ξ i := by
  simp [eVec, EuclideanSpace.inner_single_right]

lemma coordDeriv_schwartz_eq {d : ℕ} (i : Fin d) (φ : 𝓢(Rn d, ℂ)) :
    ((∂_{eVec i} φ : 𝓢(Rn d, ℂ)) : Rn d → ℂ) = coordDeriv i (φ : Rn d → ℂ) := by
  rfl

lemma iterate_coordDeriv_schwartz_eq {d : ℕ} (i : Fin d) (k : ℕ) (φ : 𝓢(Rn d, ℂ)) :
    (((∂_{eVec i} : 𝓢(Rn d, ℂ) → 𝓢(Rn d, ℂ))^[k] φ : 𝓢(Rn d, ℂ)) : Rn d → ℂ) =
      (coordDeriv i)^[k] (φ : Rn d → ℂ) := by
  induction k generalizing φ with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    exact ih (∂_{eVec i} φ)

noncomputable def schwartzListDeriv {d : ℕ} (L : List (Fin d)) :
    𝓢(Rn d, ℂ) →L[ℂ] 𝓢(Rn d, ℂ) :=
  L.foldr (fun i A ↦ (LineDeriv.lineDerivOpCLM ℂ 𝓢(Rn d, ℂ) (eVec i)).comp A)
    (ContinuousLinearMap.id ℂ _)

noncomputable def distListDeriv {d : ℕ} (L : List (Fin d)) :
    𝓢'(Rn d, ℂ) →L[ℂ] 𝓢'(Rn d, ℂ) :=
  L.foldr (fun i A ↦ (LineDeriv.lineDerivOpCLM ℂ 𝓢'(Rn d, ℂ) (eVec i)).comp A)
    (ContinuousLinearMap.id ℂ _)

def multiIndexList {d : ℕ} (α : Fin d → ℕ) : List (Fin d) :=
  (List.finRange d).flatMap fun i ↦ List.replicate (α i) i

lemma length_multiIndexList {d : ℕ} (α : Fin d → ℕ) :
    (multiIndexList α).length = ∑ i, α i := by
  simp only [multiIndexList, List.length_flatMap, List.length_replicate]
  rw [← Fin.sum_univ_def]

noncomputable def schwartzPartialDeriv {d : ℕ} (α : Fin d → ℕ) :
    𝓢(Rn d, ℂ) →L[ℂ] 𝓢(Rn d, ℂ) :=
  schwartzListDeriv (multiIndexList α)

noncomputable def distPartialDeriv {d : ℕ} (α : Fin d → ℕ) :
    𝓢'(Rn d, ℂ) →L[ℂ] 𝓢'(Rn d, ℂ) :=
  distListDeriv (multiIndexList α)

lemma schwartzListDeriv_nil {d : ℕ} (φ : 𝓢(Rn d, ℂ)) :
    schwartzListDeriv [] φ = φ := rfl

lemma schwartzListDeriv_cons {d : ℕ} (i : Fin d) (L : List (Fin d)) (φ : 𝓢(Rn d, ℂ)) :
    schwartzListDeriv (i :: L) φ = ∂_{eVec i} (schwartzListDeriv L φ) := rfl

lemma schwartzListDeriv_append {d : ℕ} (L₁ L₂ : List (Fin d)) (φ : 𝓢(Rn d, ℂ)) :
    schwartzListDeriv (L₁ ++ L₂) φ = schwartzListDeriv L₁ (schwartzListDeriv L₂ φ) := by
  induction L₁ with
  | nil => rfl
  | cons i L₁ ih => simp [schwartzListDeriv_cons, ih]

lemma distListDeriv_nil {d : ℕ} (T : 𝓢'(Rn d, ℂ)) :
    distListDeriv [] T = T := rfl

lemma distListDeriv_cons {d : ℕ} (i : Fin d) (L : List (Fin d)) (T : 𝓢'(Rn d, ℂ)) :
    distListDeriv (i :: L) T = ∂_{eVec i} (distListDeriv L T) := rfl

lemma distListDeriv_append {d : ℕ} (L₁ L₂ : List (Fin d)) (T : 𝓢'(Rn d, ℂ)) :
    distListDeriv (L₁ ++ L₂) T = distListDeriv L₁ (distListDeriv L₂ T) := by
  induction L₁ with
  | nil => rfl
  | cons i L₁ ih => simp [distListDeriv_cons, ih]

lemma schwartzListDeriv_replicate {d : ℕ} (i : Fin d) (k : ℕ) (φ : 𝓢(Rn d, ℂ)) :
    schwartzListDeriv (List.replicate k i) φ = (∂_{eVec i})^[k] φ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, schwartzListDeriv_cons, ih, Function.iterate_succ_apply']

lemma schwartzPartialDeriv_coe {d : ℕ} (α : Fin d → ℕ) (φ : 𝓢(Rn d, ℂ)) :
    ((schwartzPartialDeriv α φ : 𝓢(Rn d, ℂ)) : Rn d → ℂ) = partialDeriv α (φ : Rn d → ℂ) := by
  unfold schwartzPartialDeriv partialDeriv multiIndexList
  generalize List.finRange d = L
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [List.flatMap_cons, schwartzListDeriv_append, List.foldr_cons]
    rw [schwartzListDeriv_replicate, iterate_coordDeriv_schwartz_eq, ih]

lemma distListDeriv_apply_apply {d : ℕ} (L : List (Fin d)) (T : 𝓢'(Rn d, ℂ)) (φ : 𝓢(Rn d, ℂ)) :
    distListDeriv L T φ = (-1 : ℂ) ^ L.length * T (schwartzListDeriv L.reverse φ) := by
  induction L generalizing φ with
  | nil => simp [distListDeriv_nil, schwartzListDeriv_nil]
  | cons i L ih =>
    simp only [distListDeriv_cons, TemperedDistribution.lineDerivOp_apply_apply, List.length_cons,
      List.reverse_cons, schwartzListDeriv_append, schwartzListDeriv_cons, schwartzListDeriv_nil]
    rw [ih (-∂_{eVec i} φ), map_neg, map_neg]
    ring

lemma distListDeriv_toTemperedDistribution {d : ℕ} (L : List (Fin d)) (φ : 𝓢(Rn d, ℂ)) :
    distListDeriv L (φ : 𝓢'(Rn d, ℂ)) = (schwartzListDeriv L φ : 𝓢'(Rn d, ℂ)) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [distListDeriv_cons, schwartzListDeriv_cons, ih]
    exact TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq _ _

lemma hasTemperateGrowth_coord_complex {d : ℕ} (i : Fin d) :
    (fun ξ : Rn d ↦ (2 * π * Complex.I) * (ξ i : ℂ)).HasTemperateGrowth := by
  have h1 : (fun ξ : Rn d ↦ inner ℝ ξ (eVec i)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (eVec i)).hasTemperateGrowth
  have h2 : (fun ξ : Rn d ↦ ((inner ℝ ξ (eVec i) : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp h1
  have h3 : (fun ξ : Rn d ↦ (2 * π * Complex.I) * ((inner ℝ ξ (eVec i) : ℝ) : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (2 * π * Complex.I)).mul h2
  simpa [inner_eVec] using h3

lemma hasTemperateGrowth_list_prod {d : ℕ} (L : List (Fin d)) :
    (fun ξ : Rn d ↦ (L.map (fun i ↦ (2 * π * Complex.I) * (ξ i : ℂ))).prod).HasTemperateGrowth := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact Function.HasTemperateGrowth.const (1 : ℂ)
  | cons j L' ihL =>
    simp only [List.map_cons, List.prod_cons]
    exact (hasTemperateGrowth_coord_complex j).mul ihL

lemma fourier_distListDeriv {d : ℕ} (L : List (Fin d)) (T : 𝓢'(Rn d, ℂ)) :
    𝓕 (distListDeriv L T) =
      TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : Rn d ↦ (L.map (fun i ↦ (2 * π * Complex.I) * (ξ i : ℂ))).prod) (𝓕 T) := by
  induction L with
  | nil =>
    simp [distListDeriv_nil]
  | cons i L ih =>
    have hg₁ := hasTemperateGrowth_list_prod L
    have hg₂ := hasTemperateGrowth_coord_complex i
    have hinner_real : (fun ξ : Rn d ↦ inner ℝ ξ (eVec i)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (eVec i)).hasTemperateGrowth
    have hinner : (fun ξ : Rn d ↦ ((inner ℝ ξ (eVec i) : ℝ) : ℂ)).HasTemperateGrowth :=
      Complex.ofRealCLM.hasTemperateGrowth.comp hinner_real
    rw [distListDeriv_cons, TemperedDistribution.fourier_lineDerivOp_eq, ih]
    have hsmul : (2 * π * Complex.I) • TemperedDistribution.smulLeftCLM ℂ (fun x : Rn d ↦ ((inner ℝ x (eVec i) : ℝ) : ℂ))
        (TemperedDistribution.smulLeftCLM ℂ
          (fun ξ : Rn d ↦ (L.map (fun j ↦ (2 * π * Complex.I) * (ξ j : ℂ))).prod) (𝓕 T)) =
        TemperedDistribution.smulLeftCLM ℂ
          (fun ξ : Rn d ↦ (2 * π * Complex.I) * (ξ i : ℂ))
          (TemperedDistribution.smulLeftCLM ℂ
            (fun ξ : Rn d ↦ (L.map (fun j ↦ (2 * π * Complex.I) * (ξ j : ℂ))).prod) (𝓕 T)) := by
      ext u
      simp only [TemperedDistribution.smulLeftCLM_apply_apply, FunLike.coe_smul, Pi.smul_apply]
      rw [← map_smul, ← map_smul]
      congr 2
      ext x
      change (2 * π * Complex.I) * (SchwartzMap.smulLeftCLM ℂ (fun y : Rn d ↦ ((inner ℝ y (eVec i) : ℝ) : ℂ)) u x) =
        SchwartzMap.smulLeftCLM ℂ (fun ξ : Rn d ↦ (2 * π * Complex.I) * (ξ i : ℂ)) u x
      rw [SchwartzMap.smulLeftCLM_apply_apply hinner,
        SchwartzMap.smulLeftCLM_apply_apply hg₂]
      simp [inner_eVec, smul_eq_mul, mul_assoc]
    rw [hsmul, TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hg₁ hg₂]
    congr 2
    funext ξ
    simp [List.map_cons, List.prod_cons, mul_comm]

lemma distListDeriv_reverse {d : ℕ} (L : List (Fin d)) (T : 𝓢'(Rn d, ℂ)) :
    distListDeriv L.reverse T = distListDeriv L T := by
  apply_fun (𝓕 : 𝓢'(Rn d, ℂ) → 𝓢'(Rn d, ℂ)) using
    (fun a b h ↦ by simpa using congrArg 𝓕⁻ h)
  rw [fourier_distListDeriv, fourier_distListDeriv]
  congr 2
  funext ξ
  rw [List.map_reverse, List.prod_reverse]

lemma schwartzListDeriv_reverse {d : ℕ} (L : List (Fin d)) (φ : 𝓢(Rn d, ℂ)) :
    schwartzListDeriv L.reverse φ = schwartzListDeriv L φ := by
  have h := distListDeriv_reverse L (φ : 𝓢'(Rn d, ℂ))
  rw [distListDeriv_toTemperedDistribution, distListDeriv_toTemperedDistribution] at h
  have h2 : (((schwartzListDeriv L.reverse φ).toLp 2 (volume : Measure (Rn d))) : 𝓢'(Rn d, ℂ)) =
      (((schwartzListDeriv L φ).toLp 2 (volume : Measure (Rn d))) : 𝓢'(Rn d, ℂ)) := by
    simpa [Lp.toTemperedDistribution_toLp_eq] using h
  have hker := Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := (volume : Measure (Rn d))) (p := 2)
  have h3 : (schwartzListDeriv L.reverse φ).toLp 2 (volume : Measure (Rn d)) =
      (schwartzListDeriv L φ).toLp 2 (volume : Measure (Rn d)) := by
    rw [← sub_eq_zero]
    have hzero : Lp.toTemperedDistributionCLM ℂ (volume : Measure (Rn d)) 2
        ((schwartzListDeriv L.reverse φ).toLp 2 (volume : Measure (Rn d)) -
          (schwartzListDeriv L φ).toLp 2 (volume : Measure (Rn d))) = 0 := by
      simp [map_sub, h2]
    exact (LinearMap.ker_eq_bot'.mp hker) _ hzero
  exact SchwartzMap.injective_toLp 2 volume h3

lemma list_prod_flatMap {α : Type*} (l : List α) (g : α → List ℂ) :
    (l.flatMap g).prod = (l.map (fun x ↦ (g x).prod)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]

lemma prod_multiIndexList {d : ℕ} (α : Fin d → ℕ) (f : Fin d → ℂ) :
    ((multiIndexList α).map f).prod = ∏ i : Fin d, (f i) ^ (α i) := by
  unfold multiIndexList
  rw [List.map_flatMap, list_prod_flatMap]
  simp only [List.map_replicate, List.prod_replicate]
  rw [← Fin.prod_univ_def]

lemma fourier_distPartialDeriv {d : ℕ} (α : Fin d → ℕ) (T : 𝓢'(Rn d, ℂ)) :
    𝓕 (distPartialDeriv α T) =
      TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : Rn d ↦ ∏ i : Fin d, ((2 * π * Complex.I) * (ξ i : ℂ)) ^ (α i)) (𝓕 T) := by
  unfold distPartialDeriv
  rw [fourier_distListDeriv]
  congr 2
  funext ξ
  exact prod_multiIndexList α (fun i ↦ (2 * π * Complex.I) * (ξ i : ℂ))

lemma lineDeriv_smul_schwartz {d : ℕ} (b φ : 𝓢(Rn d, ℂ)) (v : Rn d) :
    ∂_{v} (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ) =
      SchwartzMap.smulLeftCLM ℂ ((∂_{v} b : 𝓢(Rn d, ℂ)) : Rn d → ℂ) φ +
      SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) (∂_{v} φ) := by
  ext x
  have hmul : ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ : 𝓢(Rn d, ℂ)) : Rn d → ℂ) =
      (b : Rn d → ℂ) * (φ : Rn d → ℂ) := by
    ext y; simp [SchwartzMap.smulLeftCLM_apply_apply b.hasTemperateGrowth]
  have hb : HasFDerivAt (b : Rn d → ℂ) (fderiv ℝ (b : Rn d → ℂ) x) x := b.hasFDerivAt x
  have hφ : HasFDerivAt (φ : Rn d → ℂ) (fderiv ℝ (φ : Rn d → ℂ) x) x := φ.hasFDerivAt x
  change fderiv ℝ ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ : 𝓢(Rn d, ℂ)) : Rn d → ℂ) x v =
    (SchwartzMap.smulLeftCLM ℂ ((∂_{v} b : 𝓢(Rn d, ℂ)) : Rn d → ℂ) φ) x +
    (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) (∂_{v} φ)) x
  rw [hmul, (hb.mul hφ).fderiv]
  simp only [add_apply, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply b.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (∂_{v} b).hasTemperateGrowth,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul]
  ring

lemma lineDeriv_smul_dist {d : ℕ} (b : 𝓢(Rn d, ℂ)) (T : 𝓢'(Rn d, ℂ)) (v : Rn d) :
    ∂_{v} (TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ) T) =
      TemperedDistribution.smulLeftCLM ℂ ((∂_{v} b : 𝓢(Rn d, ℂ)) : Rn d → ℂ) T +
      TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ) (∂_{v} T) := by
  ext φ
  rw [add_apply]
  simp only [TemperedDistribution.lineDerivOp_apply_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, map_neg]
  rw [lineDeriv_smul_schwartz, map_add]
  ring

lemma tsupport_lineDeriv_subset {d : ℕ} (b : 𝓢(Rn d, ℂ)) (v : Rn d) :
    tsupport ((∂_{v} b : 𝓢(Rn d, ℂ)) : Rn d → ℂ) ⊆ tsupport (b : Rn d → ℂ) := by
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  by_contra hxn
  have hopen : IsOpen (tsupport (b : Rn d → ℂ))ᶜ := isClosed_closure.isOpen_compl
  have hev : (b : Rn d → ℂ) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℂ)) := by
    filter_upwards [hopen.mem_nhds hxn] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hfd : fderiv ℝ (b : Rn d → ℂ) x = 0 := by
    rw [hev.fderiv_eq]; simp
  have hval : (∂_{v} b : 𝓢(Rn d, ℂ)) x = 0 := by
    simp [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfd]
  exact hx hval

lemma distListDeriv_smul_commutator {d : ℕ} (L : List (Fin d)) (b : 𝓢(Rn d, ℂ)) :
    ∃ terms : List (𝓢(Rn d, ℂ) × List (Fin d)),
      (∀ p ∈ terms, tsupport (p.1 : Rn d → ℂ) ⊆ tsupport (b : Rn d → ℂ) ∧ p.2.length < L.length) ∧
      ∀ T : 𝓢'(Rn d, ℂ),
        distListDeriv L (TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ) T) =
          TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ) (distListDeriv L T) +
          (terms.map fun p ↦ TemperedDistribution.smulLeftCLM ℂ (p.1 : Rn d → ℂ) (distListDeriv p.2 T)).sum := by
  induction L with
  | nil =>
    refine ⟨[], by simp, fun T ↦ by simp [distListDeriv_nil]⟩
  | cons i L ih =>
    obtain ⟨terms, hterms, heq⟩ := ih
    let newTerms : List (𝓢(Rn d, ℂ) × List (Fin d)) :=
      (∂_{eVec i} b, L) ::
      (terms.flatMap fun p ↦ [(∂_{eVec i} p.1, p.2), (p.1, i :: p.2)])
    refine ⟨newTerms, ?_, ?_⟩
    · intro p hp
      simp only [newTerms, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | ⟨q, hq, rfl | rfl⟩
      · exact ⟨tsupport_lineDeriv_subset b (eVec i), Nat.lt_succ_self L.length⟩
      · exact ⟨(tsupport_lineDeriv_subset q.1 (eVec i)).trans (hterms q hq).1,
          Nat.lt_succ_of_lt (hterms q hq).2⟩
      · exact ⟨(hterms q hq).1, Nat.succ_lt_succ (hterms q hq).2⟩
    · intro T
      rw [distListDeriv_cons, heq T, LineDeriv.lineDerivOp_add, lineDeriv_smul_dist]
      have hmap_sum : ∀ (l : List (𝓢(Rn d, ℂ) × List (Fin d))),
          ∂_{eVec i} (l.map fun p ↦ TemperedDistribution.smulLeftCLM ℂ (p.1 : Rn d → ℂ) (distListDeriv p.2 T)).sum =
            ((l.flatMap fun p ↦ [(∂_{eVec i} p.1, p.2), (p.1, i :: p.2)]).map
              fun p ↦ TemperedDistribution.smulLeftCLM ℂ (p.1 : Rn d → ℂ) (distListDeriv p.2 T)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons p l ihl =>
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.cons_append,
            List.nil_append, LineDeriv.lineDerivOp_add, lineDeriv_smul_dist, distListDeriv_cons, ihl]
          abel
      rw [hmap_sum terms, distListDeriv_cons]
      simp only [newTerms, List.map_cons, List.sum_cons]
      abel

/-! ### Section 2: Graph closure implies distributional equation -/

lemma continuous_eval_tempered {d : ℕ} (ζ : 𝓢(Rn d, ℂ)) :
    Continuous (fun T : 𝓢'(Rn d, ℂ) ↦ T ζ) :=
  continuous_eval_const ζ

lemma tendsto_eval_of_tendstoInSobolev {d : ℕ} {s : ℝ} {u : ℕ → 𝓢'(Rn d, ℂ)} {f : 𝓢'(Rn d, ℂ)}
    (h : TendstoInSobolev s u f) (η : 𝓢(Rn d, ℂ)) :
    Tendsto (fun n ↦ u n η) atTop (𝓝 (f η)) := by
  obtain ⟨u', f', hu', hf', htend⟩ := h
  set ζ : 𝓢(Rn d, ℂ) :=
    SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : Rn d ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) η
  have hcont : Continuous (fun v : Lp ℂ 2 (volume : Measure (Rn d)) ↦
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Rn d)) 2 v) ζ) :=
    (continuous_eval_tempered ζ).comp
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Rn d)) 2).continuous
  have ht : Tendsto (fun n ↦ (u' n : 𝓢'(Rn d, ℂ)) ζ) atTop (𝓝 ((f' : 𝓢'(Rn d, ℂ)) ζ)) :=
    (hcont.tendsto f').comp htend
  have htg : (fun x : Rn d ↦ (((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hneg : 𝓕 (SchwartzMap.smulLeftCLM ℂ (fun x : Rn d ↦ (((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) (𝓕⁻ η)) = ζ := by
    ext y
    simp only [ζ, SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourier_coe,
      SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
    simp only [Real.fourier_eq]
    have hsub := MeasureTheory.integral_neg_eq_self
      (fun v : Rn d ↦ 𝐞 (-inner ℝ v (-y)) •
        (SchwartzMap.smulLeftCLM ℂ (fun x : Rn d ↦ (((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) (𝓕 η)) v)
      (volume : Measure (Rn d))
    rw [← hsub]
    congr 1
    ext v
    simp only [inner_neg_left, inner_neg_right, neg_neg,
      SchwartzMap.smulLeftCLM_apply_apply htg, norm_neg,
      SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  have heval : ∀ T : 𝓢'(Rn d, ℂ), T η = besselPotential (Rn d) ℂ s T ζ := by
    intro T
    have hinv : besselPotential (Rn d) ℂ (-s) (besselPotential (Rn d) ℂ s T) = T := by
      simp
    conv_lhs => rw [← hinv]
    rw [besselPotential, TemperedDistribution.fourierMultiplierCLM_apply_apply, hneg]
  simpa only [heval, hu', hf'] using ht

lemma memSobolev_of_tendstoInSobolev {d : ℕ} {s : ℝ} {u : ℕ → 𝓢'(Rn d, ℂ)} {f : 𝓢'(Rn d, ℂ)}
    (h : TendstoInSobolev s u f) : MemSobolev s 2 f := by
  obtain ⟨_, f', _, hf', _⟩ := h
  exact ⟨f', hf'⟩

noncomputable def formalTranspose {d m : ℕ} (D : DiffOp d m) (η : 𝓢(Rn d, ℂ))
    (hη : HasCompactSupport (η : Rn d → ℂ)) : 𝓢(Rn d, ℂ) :=
  ∑ α ∈ (multiIndexFinset d m).attach,
    (-1 : ℂ) ^ (∑ i, α.1 i) •
      schwartzPartialDeriv α.1
        ((hη.mul_left (f := D.coeff α.1)).toSchwartzMap
          ((D.smooth_coeff α.1 (mem_multiIndexFinset.mp α.2)).mul (η.smooth ⊤)))

lemma formalTranspose_integral_eq {d m : ℕ} (D : DiffOp d m)
    (φ η : 𝓢(Rn d, ℂ)) (hη : HasCompactSupport (η : Rn d → ℂ)) :
    ∫ x, η x * D.apply (φ : Rn d → ℂ) x = (φ : 𝓢'(Rn d, ℂ)) (formalTranspose D η hη) := by
  have h1 : (fun x ↦ η x * D.apply (φ : Rn d → ℂ) x) =
      fun x ↦ ∑ α ∈ (multiIndexFinset d m).attach,
        ((hη.mul_left (f := D.coeff α.1)).toSchwartzMap
          ((D.smooth_coeff α.1 (mem_multiIndexFinset.mp α.2)).mul (η.smooth ⊤))) x *
          schwartzPartialDeriv α.1 φ x := by
    ext x
    unfold DiffOp.apply
    rw [Finset.mul_sum, ← Finset.sum_attach (multiIndexFinset d m)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    change η x * (D.coeff α.1 x * partialDeriv α.1 (φ : Rn d → ℂ) x) =
      (D.coeff α.1 x * η x) * schwartzPartialDeriv α.1 φ x
    rw [schwartzPartialDeriv_coe]
    ring
  rw [h1, integral_finsetSum]
  · simp only [formalTranspose, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    set g : 𝓢(Rn d, ℂ) :=
      (hη.mul_left (f := D.coeff α.1)).toSchwartzMap
        ((D.smooth_coeff α.1 (mem_multiIndexFinset.mp α.2)).mul (η.smooth ⊤))
    have hdist : ∫ x, g x * schwartzPartialDeriv α.1 φ x =
        (distPartialDeriv α.1 (φ : 𝓢'(Rn d, ℂ))) g := by
      unfold distPartialDeriv schwartzPartialDeriv
      rw [distListDeriv_toTemperedDistribution, SchwartzMap.coe_apply]
      congr 1
    rw [hdist]
    unfold distPartialDeriv schwartzPartialDeriv
    rw [distListDeriv_apply_apply, length_multiIndexList, schwartzListDeriv_reverse]
  · intro α _
    set g : 𝓢(Rn d, ℂ) :=
      (hη.mul_left (f := D.coeff α.1)).toSchwartzMap
        ((D.smooth_coeff α.1 (mem_multiIndexFinset.mp α.2)).mul (η.smooth ⊤))
    have hprod : Integrable ((SchwartzMap.smulLeftCLM ℂ (g : Rn d → ℂ)
        (schwartzPartialDeriv α.1 φ) : 𝓢(Rn d, ℂ)) : Rn d → ℂ) volume :=
      SchwartzMap.integrable _
    refine hprod.congr (Eventually.of_forall fun x ↦ ?_)
    simp [SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth]

lemma distributional_eq_of_inGraphClosure {d m : ℕ} {D : DiffOp d m} {s : ℝ}
    {f g : 𝓢'(Rn d, ℂ)} (hgc : InGraphClosure D s f g)
    {G : Rn d → ℂ} (hG : ∀ (η : 𝓢(Rn d, ℂ)), HasCompactSupport (η : Rn d → ℂ) →
      g η = ∫ x, η x * G x)
    (η : 𝓢(Rn d, ℂ)) (hη : HasCompactSupport (η : Rn d → ℂ)) :
    f (formalTranspose D η hη) = ∫ x, η x * G x := by
  obtain ⟨φ, ψ, _, hψ_eq, hφ_tend, hψ_tend⟩ := hgc
  have h1 := tendsto_eval_of_tendstoInSobolev hφ_tend (formalTranspose D η hη)
  have h2 := tendsto_eval_of_tendstoInSobolev hψ_tend η
  have hterm : ∀ n, (φ n : 𝓢'(Rn d, ℂ)) (formalTranspose D η hη) = (ψ n : 𝓢'(Rn d, ℂ)) η := by
    intro n
    rw [← formalTranspose_integral_eq, SchwartzMap.coe_apply]
    congr 1; ext x
    rw [smul_eq_mul, hψ_eq n]
  simp_rw [hterm] at h1
  rw [tendsto_nhds_unique h1 h2, hG η hη]

/-! ### Section 3: The order m = 0 case -/

lemma contDiff_inv_complex {d : ℕ} {a : Rn d → ℂ} (ha : ContDiff ℝ ∞ a) (hne : ∀ x, a x ≠ 0) :
    ContDiff ℝ ∞ (fun x ↦ (a x)⁻¹) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((contDiffAt_inv ℝ (hne x)).restrict_scalars ℝ).comp x (ha.contDiffAt)

lemma isSmoothDistribution_of_order_zero {d : ℕ} (hd : 0 < d) {s : ℝ}
    {D : DiffOp d 0} (hEll : D.IsElliptic) {f g : 𝓢'(Rn d, ℂ)}
    (hgc : InGraphClosure D s f g) (hg : IsSmoothDistribution g) :
    IsSmoothDistribution f := by
  obtain ⟨G, hG_smooth, hG_eq⟩ := hg
  have ha0_ne : ∀ x : Rn d, D.coeff 0 x ≠ 0 := by
    intro x
    have hξ0 : eVec (⟨0, hd⟩ : Fin d) ≠ 0 := by
      intro h0
      have := congrArg (fun v : Rn d ↦ v ⟨0, hd⟩) h0
      simp [eVec] at this
    have hsym := hEll x (eVec ⟨0, hd⟩) hξ0
    have hset : principalMultiIndexFinset d 0 = {0} := by
      ext α
      simp only [mem_principalMultiIndexFinset, Finset.mem_singleton, Finset.sum_eq_zero_iff]
      constructor
      · intro h; ext i; exact h i (Finset.mem_univ i)
      · intro h i _; simp [h]
    simpa [DiffOp.principalSymbol, hset] using hsym
  have ha0_inv_smooth : ContDiff ℝ ∞ (fun x ↦ (D.coeff 0 x)⁻¹) :=
    contDiff_inv_complex (D.smooth_coeff 0 (by simp)) ha0_ne
  refine ⟨fun x ↦ G x * (D.coeff 0 x)⁻¹, hG_smooth.mul ha0_inv_smooth, ?_⟩
  intro φ hφ_cpt
  have hη_smooth : ContDiff ℝ ∞ (fun x ↦ φ x * (D.coeff 0 x)⁻¹) :=
    (φ.smooth ⊤).mul ha0_inv_smooth
  have hη_cpt : HasCompactSupport (fun x ↦ φ x * (D.coeff 0 x)⁻¹) :=
    hφ_cpt.mul_right
  set η : 𝓢(Rn d, ℂ) := hη_cpt.toSchwartzMap hη_smooth
  have hη_cpt' : HasCompactSupport (η : Rn d → ℂ) := hη_cpt
  have hft : formalTranspose D η hη_cpt' = φ := by
    have h0_mem : (0 : Fin d → ℕ) ∈ multiIndexFinset d 0 := by
      rw [mem_multiIndexFinset]; simp
    ext x
    unfold formalTranspose
    rw [Finset.sum_eq_single ⟨0, h0_mem⟩]
    · have h0 : ∑ i : Fin d, (0 : Fin d → ℕ) i = 0 := by simp
      have hlist : multiIndexList (0 : Fin d → ℕ) = [] := by
        simp [multiIndexList]
      simp only [h0, pow_zero, one_smul, schwartzPartialDeriv, hlist, schwartzListDeriv_nil]
      change D.coeff 0 x * (φ x * (D.coeff 0 x)⁻¹) = φ x
      rw [mul_left_comm, mul_inv_cancel₀ (ha0_ne x), mul_one]
    · intro b _ hb
      exfalso; apply hb
      ext i
      have hle : ∑ j, b.1 j ≤ 0 := mem_multiIndexFinset.mp b.2
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le (b.1 j)) (Finset.mem_univ i)).trans hle)
    · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
  conv_lhs => rw [← hft]
  rw [distributional_eq_of_inGraphClosure hgc hG_eq η hη_cpt']
  congr 1; ext x
  change (φ x * (D.coeff 0 x)⁻¹) * G x = φ x * (G x * (D.coeff 0 x)⁻¹)
  ring

/-! ### Section 4: Sobolev norm API and density extension from Schwartz space -/

noncomputable def jpWeight {d : ℕ} (s : ℝ) (ξ : Rn d) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ (s / 2)

lemma jpWeight_pos {d : ℕ} (s : ℝ) (ξ : Rn d) : 0 < jpWeight s ξ := by
  unfold jpWeight; positivity

lemma continuous_jpWeight {d : ℕ} (s : ℝ) : Continuous (jpWeight (d := d) s) := by
  unfold jpWeight
  exact (continuous_const.add (continuous_norm.pow 2)).rpow_const fun _ ↦
    Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖_‖ ^ 2))

lemma measurable_jpWeight {d : ℕ} (s : ℝ) : Measurable (jpWeight (d := d) s) :=
  (continuous_jpWeight s).measurable

lemma jpWeight_add {d : ℕ} (s₁ s₂ : ℝ) (ξ : Rn d) :
    jpWeight (s₁ + s₂) ξ = jpWeight s₁ ξ * jpWeight s₂ ξ := by
  unfold jpWeight
  rw [← Real.rpow_add (by positivity)]
  congr 1; ring

lemma jpWeight_zero {d : ℕ} (ξ : Rn d) : jpWeight 0 ξ = 1 := by
  simp [jpWeight]

lemma hasTemperateGrowth_jpWeight_complex {d : ℕ} (s : ℝ) :
    (fun ξ : Rn d ↦ (jpWeight s ξ : ℂ)).HasTemperateGrowth := by
  unfold jpWeight; fun_prop

lemma lp_toTemperedDistribution_injective {d : ℕ} :
    Function.Injective (Lp.toTemperedDistribution (E := Rn d) (F := ℂ) (μ := (volume : Measure (Rn d))) (p := 2)) := by
  intro u v huv
  have hker := Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := (volume : Measure (Rn d))) (p := 2)
  rw [← sub_eq_zero]
  have h0 : Lp.toTemperedDistributionCLM ℂ (volume : Measure (Rn d)) 2 (u - v) = 0 := by
    simp [map_sub, huv]
  exact (LinearMap.ker_eq_bot'.mp hker) _ h0

noncomputable def sobolevLp {d : ℕ} (s : ℝ) {u : 𝓢'(Rn d, ℂ)} (hu : MemSobolev s 2 u) :
    Lp ℂ 2 (volume : Measure (Rn d)) :=
  Classical.choose hu

lemma sobolevLp_spec {d : ℕ} (s : ℝ) {u : 𝓢'(Rn d, ℂ)} (hu : MemSobolev s 2 u) :
    besselPotential (Rn d) ℂ s u = (sobolevLp s hu : 𝓢'(Rn d, ℂ)) :=
  Classical.choose_spec hu

lemma sobolevLp_eq_of_eq {d : ℕ} (s : ℝ) {u : 𝓢'(Rn d, ℂ)} (hu : MemSobolev s 2 u)
    {v : Lp ℂ 2 (volume : Measure (Rn d))} (hv : besselPotential (Rn d) ℂ s u = (v : 𝓢'(Rn d, ℂ))) :
    sobolevLp s hu = v :=
  lp_toTemperedDistribution_injective ((sobolevLp_spec s hu).symm.trans hv)

noncomputable def sobolevNorm {d : ℕ} (s : ℝ) {u : 𝓢'(Rn d, ℂ)} (hu : MemSobolev s 2 u) : ℝ :=
  ‖sobolevLp s hu‖

lemma sobolevNorm_nonneg {d : ℕ} (s : ℝ) {u : 𝓢'(Rn d, ℂ)} (hu : MemSobolev s 2 u) :
    0 ≤ sobolevNorm s hu := norm_nonneg _

lemma sobolevNorm_eq_fourier_norm {d : ℕ} (s : ℝ) {u : 𝓢'(Rn d, ℂ)} (hu : MemSobolev s 2 u) :
    sobolevNorm s hu = ‖𝓕 (sobolevLp s hu)‖ := by
  simp [sobolevNorm]

lemma sobolevLp_fourier_spec {d : ℕ} (s : ℝ) {u : 𝓢'(Rn d, ℂ)} (hu : MemSobolev s 2 u) :
    TemperedDistribution.smulLeftCLM ℂ (fun ξ : Rn d ↦ (jpWeight s ξ : ℂ)) (𝓕 u) =
      ((𝓕 (sobolevLp s hu) : Lp ℂ 2 (volume : Measure (Rn d))) : 𝓢'(Rn d, ℂ)) := by
  have h := congrArg (𝓕 : 𝓢'(Rn d, ℂ) → 𝓢'(Rn d, ℂ)) (sobolevLp_spec s hu)
  rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply, Lp.fourier_toTemperedDistribution_eq] at h
  exact h

lemma sobolevLp_add {d : ℕ} (s : ℝ) {u v : 𝓢'(Rn d, ℂ)}
    (hu : MemSobolev s 2 u) (hv : MemSobolev s 2 v) :
    sobolevLp s (hu.add hv) = sobolevLp s hu + sobolevLp s hv := by
  apply sobolevLp_eq_of_eq
  rw [map_add, sobolevLp_spec s hu, sobolevLp_spec s hv]
  exact (map_add (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Rn d)) 2) _ _).symm

lemma sobolevLp_sub {d : ℕ} (s : ℝ) {u v : 𝓢'(Rn d, ℂ)}
    (hu : MemSobolev s 2 u) (hv : MemSobolev s 2 v) :
    sobolevLp s (hu.sub hv) = sobolevLp s hu - sobolevLp s hv := by
  apply sobolevLp_eq_of_eq
  rw [map_sub, sobolevLp_spec s hu, sobolevLp_spec s hv]
  exact (map_sub (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Rn d)) 2) _ _).symm

lemma sobolevLp_smul {d : ℕ} (s : ℝ) (c : ℂ) {u : 𝓢'(Rn d, ℂ)} (hu : MemSobolev s 2 u) :
    sobolevLp s (hu.smul c) = c • sobolevLp s hu := by
  apply sobolevLp_eq_of_eq
  rw [map_smul, sobolevLp_spec s hu]
  exact (map_smul (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Rn d)) 2) c _).symm

lemma sobolevNorm_add_le {d : ℕ} (s : ℝ) {u v : 𝓢'(Rn d, ℂ)}
    (hu : MemSobolev s 2 u) (hv : MemSobolev s 2 v) :
    sobolevNorm s (hu.add hv) ≤ sobolevNorm s hu + sobolevNorm s hv := by
  unfold sobolevNorm
  rw [sobolevLp_add]
  exact norm_add_le _ _

lemma sobolevNorm_sub_le {d : ℕ} (s : ℝ) {u v : 𝓢'(Rn d, ℂ)}
    (hu : MemSobolev s 2 u) (hv : MemSobolev s 2 v) :
    sobolevNorm s (hu.sub hv) ≤ sobolevNorm s hu + sobolevNorm s hv := by
  unfold sobolevNorm
  rw [sobolevLp_sub]
  exact norm_sub_le _ _

lemma sobolevNorm_smul {d : ℕ} (s : ℝ) (c : ℂ) {u : 𝓢'(Rn d, ℂ)} (hu : MemSobolev s 2 u) :
    sobolevNorm s (hu.smul c) = ‖c‖ * sobolevNorm s hu := by
  unfold sobolevNorm
  rw [sobolevLp_smul, norm_smul]

lemma sobolevNorm_zero {d : ℕ} (s : ℝ) :
    sobolevNorm s (memSobolev_fun_zero (Rn d) ℂ s 2) = 0 := by
  unfold sobolevNorm
  have h : sobolevLp s (memSobolev_fun_zero (Rn d) ℂ s 2) = 0 := by
    apply sobolevLp_eq_of_eq
    simp [← Lp.toTemperedDistributionCLM_apply]
  rw [h, norm_zero]

lemma sobolevLp_congr {d : ℕ} (s : ℝ) {u v : 𝓢'(Rn d, ℂ)} (heq : u = v)
    (hu : MemSobolev s 2 u) (hv : MemSobolev s 2 v) :
    sobolevLp s hu = sobolevLp s hv := by
  subst heq; exact sobolevLp_eq_of_eq s hu (sobolevLp_spec s hv)

lemma sobolevNorm_congr {d : ℕ} (s : ℝ) {u v : 𝓢'(Rn d, ℂ)} (heq : u = v)
    (hu : MemSobolev s 2 u) (hv : MemSobolev s 2 v) :
    sobolevNorm s hu = sobolevNorm s hv := by
  unfold sobolevNorm; rw [sobolevLp_congr s heq hu hv]

lemma sobolevNorm_congr_order {d : ℕ} {s₁ s₂ : ℝ} (hs : s₁ = s₂) {u : 𝓢'(Rn d, ℂ)}
    (h₁ : MemSobolev s₁ 2 u) (h₂ : MemSobolev s₂ 2 u) :
    sobolevNorm s₁ h₁ = sobolevNorm s₂ h₂ := by
  subst hs; exact sobolevNorm_congr s₁ rfl h₁ h₂

lemma sobolevLp_besselPotential {d : ℕ} (r s : ℝ) {u : 𝓢'(Rn d, ℂ)}
    (hu : MemSobolev (r + s) 2 u) :
    sobolevLp s (memSobolev_besselPotential_iff.mpr hu) = sobolevLp (r + s) hu := by
  apply sobolevLp_eq_of_eq
  rw [besselPotential_besselPotential_apply, sobolevLp_spec]

lemma sobolevNorm_besselPotential {d : ℕ} (r s : ℝ) {u : 𝓢'(Rn d, ℂ)}
    (hu : MemSobolev (r + s) 2 u) :
    sobolevNorm s (memSobolev_besselPotential_iff.mpr hu) = sobolevNorm (r + s) hu := by
  unfold sobolevNorm; rw [sobolevLp_besselPotential]

lemma sobolevLp_schwartz_fourier {d : ℕ} (s : ℝ) (φ : 𝓢(Rn d, ℂ)) :
    𝓕 (sobolevLp s (φ.memSobolev (s := s) (p := 2))) =
      (SchwartzMap.smulLeftCLM ℂ (fun ξ : Rn d ↦ (jpWeight s ξ : ℂ)) (𝓕 φ)).toLp 2 (volume : Measure (Rn d)) := by
  apply lp_toTemperedDistribution_injective
  rw [← sobolevLp_fourier_spec s (φ.memSobolev (s := s) (p := 2)),
    Lp.toTemperedDistribution_toLp_eq, TemperedDistribution.fourier_toTemperedDistributionCLM_eq]
  ext u
  simp only [TemperedDistribution.smulLeftCLM_apply_apply,
    SchwartzMap.toTemperedDistributionCLM_apply_apply]
  congr 1; ext ξ
  simp [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jpWeight_complex s), smul_eq_mul]
  ring

lemma sobolevNorm_schwartz_sq {d : ℕ} (s : ℝ) (φ : 𝓢(Rn d, ℂ)) :
    (sobolevNorm s (φ.memSobolev (s := s) (p := 2))) ^ 2 =
      ∫ ξ : Rn d, (jpWeight s ξ * ‖𝓕 φ ξ‖) ^ 2 := by
  rw [sobolevNorm_eq_fourier_norm, sobolevLp_schwartz_fourier,
    SchwartzMap.norm_toLp' (by simp) (by simp)]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have hpow : (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [hpow, Real.rpow_one]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jpWeight_complex s),
    smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (jpWeight_pos s ξ).le]
  norm_cast

lemma sobolevNorm_fourierMultiplier_le {d : ℕ} {s C : ℝ} (hC : 0 ≤ C)
    {g : Rn d → ℂ} (hg₁ : g.HasTemperateGrowth) (hg₂ : ∀ ξ, ‖g ξ‖ ≤ C)
    {u : 𝓢'(Rn d, ℂ)} (hu : MemSobolev s 2 u) :
    sobolevNorm s (hu.fourierMultiplierCLM_of_bounded hg₁ ⟨C, hg₂⟩) ≤ C * sobolevNorm s hu := by
  rw [sobolevNorm_eq_fourier_norm, sobolevNorm_eq_fourier_norm]
  set f' := 𝓕 (sobolevLp s hu)
  have hgb : MemLp g ⊤ (volume : Measure (Rn d)) :=
    memLp_top_of_bound hg₁.1.continuous.aestronglyMeasurable C (Eventually.of_forall hg₂)
  have hmem : MemLp (fun ξ : Rn d ↦ g ξ * f' ξ) 2 (volume : Measure (Rn d)) := by
    refine ((Lp.memLp f').norm.const_mul C).mono'
      (hg₁.1.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f'))
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hg₂ ξ) (norm_nonneg _)
  have heq : 𝓕 (sobolevLp s (hu.fourierMultiplierCLM_of_bounded hg₁ ⟨C, hg₂⟩)) = hmem.toLp _ := by
    apply lp_toTemperedDistribution_injective
    rw [← sobolevLp_fourier_spec s (hu.fourierMultiplierCLM_of_bounded hg₁ ⟨C, hg₂⟩)]
    have hsm : ((hmem.toLp _ : Lp ℂ 2 (volume : Measure (Rn d))) : 𝓢'(Rn d, ℂ)) =
        TemperedDistribution.smulLeftCLM ℂ g (f' : 𝓢'(Rn d, ℂ)) := by
      have h1 := MeasureTheory.Lp.toTemperedDistribution_smul_eq (p := ⊤) (q := 2) (r := 2)
        hg₁ hgb f'
      rw [← h1]
      congr 1
      apply Lp.ext
      filter_upwards [hmem.coeFn_toLp, Lp.coeFn_lpSMul (r := 2) (hgb.toLp g) f', hgb.coeFn_toLp]
        with ξ hξ1 hξ2 hξ3
      simp [hξ1, hξ2, hξ3]
    rw [hsm, ← sobolevLp_fourier_spec s hu,
      TemperedDistribution.fourierMultiplierCLM_apply, fourier_fourierInv_eq,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hg₁ (hasTemperateGrowth_jpWeight_complex s),
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_jpWeight_complex s) hg₁]
    congr 2; funext ξ; simp [Pi.mul_apply, mul_comm]
  rw [heq, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp]
  have hle : eLpNorm (fun ξ : Rn d ↦ g ξ * f' ξ) 2 (volume : Measure (Rn d)) ≤
      ENNReal.ofReal C * eLpNorm f' 2 (volume : Measure (Rn d)) := by
    have h1 : eLpNorm (fun ξ : Rn d ↦ g ξ * f' ξ) 2 (volume : Measure (Rn d)) ≤
        eLpNorm (fun ξ : Rn d ↦ C * ‖f' ξ‖) 2 (volume : Measure (Rn d)) := by
      refine eLpNorm_mono_ae (Eventually.of_forall fun ξ ↦ ?_)
      simp only [norm_mul, Real.norm_of_nonneg hC, norm_norm]
      exact mul_le_mul_of_nonneg_right (hg₂ ξ) (norm_nonneg _)
    calc eLpNorm (fun ξ : Rn d ↦ g ξ * f' ξ) 2 (volume : Measure (Rn d))
        ≤ eLpNorm (fun ξ : Rn d ↦ C * ‖f' ξ‖) 2 (volume : Measure (Rn d)) := h1
      _ = ENNReal.ofReal C * eLpNorm (fun ξ : Rn d ↦ ‖f' ξ‖) 2 (volume : Measure (Rn d)) := by
          change eLpNorm (C • fun ξ : Rn d ↦ ‖f' ξ‖) 2 (volume : Measure (Rn d)) = _
          rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hC]
      _ = ENNReal.ofReal C * eLpNorm f' 2 (volume : Measure (Rn d)) := by
          rw [eLpNorm_norm]
  calc (eLpNorm (fun ξ : Rn d ↦ g ξ * f' ξ) 2 (volume : Measure (Rn d))).toReal
      ≤ (ENNReal.ofReal C * eLpNorm f' 2 (volume : Measure (Rn d))).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f')) hle
    _ = C * (eLpNorm f' 2 (volume : Measure (Rn d))).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

lemma sobolevNorm_mono {d : ℕ} {s s' : ℝ} (h : s' ≤ s) {u : 𝓢'(Rn d, ℂ)}
    (hu : MemSobolev s 2 u) :
    sobolevNorm s' (hu.mono h) ≤ sobolevNorm s hu := by
  have hs : s' = (s' - s) + s := by ring
  have hle : (s' - s) / 2 ≤ 0 := by linarith
  have h1 : ∀ ξ : Rn d, ‖(jpWeight (s' - s) ξ : ℂ)‖ ≤ 1 := by
    intro ξ
    rw [Complex.norm_real, Real.norm_of_nonneg (jpWeight_pos _ _).le]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) hle
  have hbd := sobolevNorm_fourierMultiplier_le zero_le_one
    (hasTemperateGrowth_jpWeight_complex (s' - s)) h1 hu
  rw [one_mul] at hbd
  have heq : sobolevNorm s' (hu.mono h) =
      sobolevNorm s (hu.fourierMultiplierCLM_of_bounded
        (hasTemperateGrowth_jpWeight_complex (s' - s)) ⟨1, h1⟩) := by
    unfold sobolevNorm
    congr 1
    apply sobolevLp_eq_of_eq
    have hspec := sobolevLp_spec s (hu.fourierMultiplierCLM_of_bounded
      (hasTemperateGrowth_jpWeight_complex (s' - s)) ⟨1, h1⟩)
    rw [← hspec]
    change besselPotential (Rn d) ℂ s' u =
      besselPotential (Rn d) ℂ s (besselPotential (Rn d) ℂ (s' - s) u)
    rw [besselPotential_besselPotential_apply, ← hs]
  rw [heq]
  exact hbd

lemma sobolevNorm_lineDeriv_le {d : ℕ} {s : ℝ} (i : Fin d) {u : 𝓢'(Rn d, ℂ)}
    (hu : MemSobolev s 2 u) :
    sobolevNorm (s - 1) (hu.lineDerivOp (m := eVec i)) ≤ (2 * π) * sobolevNorm s hu := by
  have hg : (fun ξ : Rn d ↦ ((inner ℝ ξ (eVec i) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)).HasTemperateGrowth := by
    have h1 : (fun ξ : Rn d ↦ inner ℝ ξ (eVec i)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (eVec i)).hasTemperateGrowth
    have h2 : (fun ξ : Rn d ↦ (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)).HasTemperateGrowth := by fun_prop
    exact Complex.ofRealCLM.hasTemperateGrowth.comp (h1.mul h2)
  have hbd : ∀ ξ : Rn d, ‖((inner ℝ ξ (eVec i) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    intro ξ
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have h1 : |inner ℝ ξ (eVec i)| ≤ ‖ξ‖ := by
      simpa [norm_eVec] using abs_real_inner_le_norm ξ (eVec i)
    have h2 : ‖ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by linarith)
    calc |inner ℝ ξ (eVec i)| * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)
        ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg (by positivity) _)
      _ = 1 := by
          rw [← Real.rpow_add (by positivity)]
          norm_num
  have hfm := sobolevNorm_fourierMultiplier_le zero_le_one hg hbd hu
  rw [one_mul] at hfm
  have hmul : sobolevNorm (s - 1) (hu.lineDerivOp (m := eVec i)) =
      ‖(2 * π * Complex.I : ℂ)‖ *
        sobolevNorm s (hu.fourierMultiplierCLM_of_bounded hg ⟨1, hbd⟩) := by
    have hsm := sobolevNorm_smul s (2 * π * Complex.I)
      (hu.fourierMultiplierCLM_of_bounded hg ⟨1, hbd⟩)
    rw [← hsm]
    have hbp := sobolevNorm_besselPotential (-1) s (u := ∂_{eVec i} u)
      (by simpa [sub_eq_add_neg, add_comm] using hu.lineDerivOp (m := eVec i))
    rw [← sobolevNorm_congr (s - 1) rfl (hu.lineDerivOp (m := eVec i))
      (by simpa [sub_eq_add_neg, add_comm] using hu.lineDerivOp (m := eVec i))]
    have h1 : sobolevNorm (s - 1) (hu.lineDerivOp (m := eVec i)) =
        sobolevNorm (-1 + s) (by simpa [sub_eq_add_neg, add_comm] using hu.lineDerivOp (m := eVec i)) := by
      unfold sobolevNorm; congr 1
      apply sobolevLp_eq_of_eq
      have hspec := sobolevLp_spec (-1 + s)
        (by simpa [sub_eq_add_neg, add_comm] using hu.lineDerivOp (m := eVec i))
      convert hspec using 2
      ring
    rw [h1, ← hbp]
    exact sobolevNorm_congr s (besselPotential_neg_one_lineDerivOp_eq u) _ _
  rw [hmul]
  have hnorm : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left hfm (by positivity)

lemma memSobolev_distListDeriv {d : ℕ} (L : List (Fin d)) {s : ℝ} {u : 𝓢'(Rn d, ℂ)}
    (hu : MemSobolev s 2 u) :
    MemSobolev (s - (L.length : ℝ)) 2 (distListDeriv L u) := by
  induction L with
  | nil => simpa [distListDeriv_nil] using hu
  | cons i L ih =>
    rw [distListDeriv_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h := ih.lineDerivOp (m := eVec i)
    rwa [show s - ((L.length : ℝ) + 1) = s - (L.length : ℝ) - 1 by ring]

lemma sobolevNorm_distListDeriv_le {d : ℕ} (L : List (Fin d)) {s : ℝ} {u : 𝓢'(Rn d, ℂ)}
    (hu : MemSobolev s 2 u) :
    sobolevNorm (s - (L.length : ℝ)) (memSobolev_distListDeriv L hu) ≤
      (2 * π) ^ L.length * sobolevNorm s hu := by
  induction L with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, sub_zero, pow_zero, one_mul]
    exact le_of_eq (sobolevNorm_congr s rfl _ _)
  | cons i L ih =>
    have hstep := sobolevNorm_lineDeriv_le i (memSobolev_distListDeriv L hu)
    have hcast : s - ((i :: L).length : ℝ) = s - (L.length : ℝ) - 1 := by
      simp [List.length_cons]; ring
    have heq : sobolevNorm (s - ((i :: L).length : ℝ)) (memSobolev_distListDeriv (i :: L) hu) =
        sobolevNorm (s - (L.length : ℝ) - 1) ((memSobolev_distListDeriv L hu).lineDerivOp (m := eVec i)) := by
      unfold sobolevNorm; congr 1
      apply sobolevLp_eq_of_eq
      rw [hcast, distListDeriv_cons]
      exact sobolevLp_spec _ _
    rw [heq, List.length_cons, pow_succ']
    calc sobolevNorm (s - (L.length : ℝ) - 1) ((memSobolev_distListDeriv L hu).lineDerivOp (m := eVec i))
        ≤ (2 * π) * sobolevNorm (s - (L.length : ℝ)) (memSobolev_distListDeriv L hu) := hstep
      _ ≤ (2 * π) * ((2 * π) ^ L.length * sobolevNorm s hu) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (2 * π) * (2 * π) ^ L.length * sobolevNorm s hu := by ring

/-- Master density extension lemma: any Sobolev norm bound for a continuous linear operator
`T : 𝓢' →L[ℂ] 𝓢'` proved on Schwartz functions extends to all `u ∈ H^{s₁}`. -/
lemma extend_sobolev_bound_from_schwartz {d : ℕ}
    (T : 𝓢'(Rn d, ℂ) →L[ℂ] 𝓢'(Rn d, ℂ))
    {s₁ s₂ r C₁ C₂ : ℝ} (hs : s₂ ≤ s₁) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hSchwartz : ∀ φ : 𝓢(Rn d, ℂ),
      ∃ hT : MemSobolev r 2 (T (φ : 𝓢'(Rn d, ℂ))),
        sobolevNorm r hT ≤
          C₁ * sobolevNorm s₁ (φ.memSobolev (s := s₁) (p := 2)) +
          C₂ * sobolevNorm s₂ (φ.memSobolev (s := s₂) (p := 2)))
    {u : 𝓢'(Rn d, ℂ)} (hu : MemSobolev s₁ 2 u) :
    ∃ hTu : MemSobolev r 2 (T u),
      sobolevNorm r hTu ≤ C₁ * sobolevNorm s₁ hu + C₂ * sobolevNorm s₂ (hu.mono hs) := by
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (Rn d))) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hex : ∀ n : ℕ, ∃ g : 𝓢(Rn d, ℂ),
      ‖g.toLp 2 (volume : Measure (Rn d)) - sobolevLp s₁ hu‖ < ((n : ℝ) + 1)⁻¹ := by
    intro n
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hmem := (Metric.mem_closure_iff.mp (hdense (sobolevLp s₁ hu))) _ hpos
    obtain ⟨_, ⟨g, rfl⟩, hdist⟩ := hmem
    refine ⟨g, ?_⟩
    rwa [dist_eq_norm, norm_sub_rev] at hdist
  choose g hg using hex
  have hg_tend : Tendsto (fun n ↦ (g n).toLp 2 (volume : Measure (Rn d))) atTop (𝓝 (sobolevLp s₁ hu)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hg n).le) ?_
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let v : ℕ → 𝓢(Rn d, ℂ) := fun n ↦
    SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : Rn d ↦ (jpWeight (-s₁) ξ : ℂ)) (g n)
  have hv_bp : ∀ n, besselPotential (Rn d) ℂ s₁ (v n : 𝓢'(Rn d, ℂ)) =
      ((g n).toLp 2 (volume : Measure (Rn d)) : 𝓢'(Rn d, ℂ)) := by
    intro n
    rw [← TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
      (hasTemperateGrowth_jpWeight_complex (-s₁)) (g n)]
    change besselPotential (Rn d) ℂ s₁ (besselPotential (Rn d) ℂ (-s₁) (g n : 𝓢'(Rn d, ℂ))) = _
    rw [besselPotential_besselPotential_apply, neg_add_cancel, besselPotential_zero,
      ContinuousLinearMap.id_apply, Lp.toTemperedDistribution_toLp_eq]
  have hv_lp : ∀ n, sobolevLp s₁ ((v n).memSobolev (s := s₁) (p := 2)) =
      (g n).toLp 2 (volume : Measure (Rn d)) :=
    fun n ↦ sobolevLp_eq_of_eq s₁ _ (hv_bp n)
  have hv_norm_s₁ : Tendsto (fun n ↦ sobolevNorm s₁ ((v n).memSobolev (s := s₁) (p := 2)))
      atTop (𝓝 (sobolevNorm s₁ hu)) := by
    simp only [sobolevNorm, hv_lp]
    exact hg_tend.norm
  have hv_sub_s₁ : ∀ m n,
      sobolevNorm s₁ ((v m - v n).memSobolev (s := s₁) (p := 2)) =
        ‖(g m).toLp 2 (volume : Measure (Rn d)) - (g n).toLp 2 (volume : Measure (Rn d))‖ := by
    intro m n
    unfold sobolevNorm
    congr 1
    apply sobolevLp_eq_of_eq
    have hsub : ((v m - v n : 𝓢(Rn d, ℂ)) : 𝓢'(Rn d, ℂ)) = (v m : 𝓢'(Rn d, ℂ)) - (v n : 𝓢'(Rn d, ℂ)) :=
      map_sub (SchwartzMap.toTemperedDistributionCLM (Rn d) ℂ volume) (v m) (v n)
    rw [hsub, map_sub, hv_bp m, hv_bp n]
    exact (map_sub (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Rn d)) 2) _ _).symm
  have hv_sub_s₂ : ∀ m n,
      sobolevNorm s₂ ((v m - v n).memSobolev (s := s₂) (p := 2)) ≤
        sobolevNorm s₁ ((v m - v n).memSobolev (s := s₁) (p := 2)) := by
    intro m n
    rw [sobolevNorm_congr s₂ rfl ((v m - v n).memSobolev (s := s₂) (p := 2))
      (((v m - v n).memSobolev (s := s₁) (p := 2)).mono hs)]
    exact sobolevNorm_mono hs ((v m - v n).memSobolev (s := s₁) (p := 2))
  have hv_tend_s₂ : Tendsto (fun n ↦ sobolevNorm s₂ ((v n).memSobolev (s := s₂) (p := 2)))
      atTop (𝓝 (sobolevNorm s₂ (hu.mono hs))) := by
    have hdiff : ∀ n, ‖sobolevLp s₂ ((v n).memSobolev (s := s₂) (p := 2)) - sobolevLp s₂ (hu.mono hs)‖ ≤
        ‖(g n).toLp 2 (volume : Measure (Rn d)) - sobolevLp s₁ hu‖ := by
      intro n
      have hvn1 : MemSobolev s₁ 2 (v n : 𝓢'(Rn d, ℂ)) := (v n).memSobolev (s := s₁) (p := 2)
      have h1 : sobolevLp s₂ ((v n).memSobolev (s := s₂) (p := 2)) - sobolevLp s₂ (hu.mono hs) =
          sobolevLp s₂ ((hvn1.sub hu).mono hs) := by
        rw [← sobolevLp_sub s₂ ((v n).memSobolev (s := s₂) (p := 2)) (hu.mono hs)]
      rw [h1]
      calc ‖sobolevLp s₂ ((hvn1.sub hu).mono hs)‖
          ≤ sobolevNorm s₁ (hvn1.sub hu) := sobolevNorm_mono hs (hvn1.sub hu)
        _ = ‖(g n).toLp 2 (volume : Measure (Rn d)) - sobolevLp s₁ hu‖ := by
            unfold sobolevNorm; rw [sobolevLp_sub s₁ hvn1 hu, hv_lp]
    have hlp_tend : Tendsto (fun n ↦ sobolevLp s₂ ((v n).memSobolev (s := s₂) (p := 2)))
        atTop (𝓝 (sobolevLp s₂ (hu.mono hs))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hdiff (tendsto_iff_norm_sub_tendsto_zero.mp hg_tend)
    exact hlp_tend.norm
  choose hTv hTv_bd using fun n ↦ hSchwartz (v n)
  have hTv_cauchy : CauchySeq (fun n ↦ sobolevLp r (hTv n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hCpos : 0 < C₁ + C₂ + 1 := by linarith
    have hgc := Metric.cauchySeq_iff.mp hg_tend.cauchySeq (ε / (C₁ + C₂ + 1)) (div_pos hε hCpos)
    obtain ⟨N, hN⟩ := hgc
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    obtain ⟨hTdiff, hTdiff_bd⟩ := hSchwartz (v m - v n)
    have hsub_eq : T ((v m - v n : 𝓢(Rn d, ℂ)) : 𝓢'(Rn d, ℂ)) =
        T (v m : 𝓢'(Rn d, ℂ)) - T (v n : 𝓢'(Rn d, ℂ)) := by
      rw [map_sub (SchwartzMap.toTemperedDistributionCLM (Rn d) ℂ volume), map_sub]
    have hlp_eq : sobolevLp r (hTv m) - sobolevLp r (hTv n) = sobolevLp r hTdiff := by
      rw [← sobolevLp_sub r (hTv m) (hTv n)]
      exact sobolevLp_congr r hsub_eq.symm _ _
    rw [hlp_eq]
    calc ‖sobolevLp r hTdiff‖
        ≤ C₁ * sobolevNorm s₁ ((v m - v n).memSobolev (s := s₁) (p := 2)) +
          C₂ * sobolevNorm s₂ ((v m - v n).memSobolev (s := s₂) (p := 2)) := hTdiff_bd
      _ ≤ (C₁ + C₂) * sobolevNorm s₁ ((v m - v n).memSobolev (s := s₁) (p := 2)) := by
          have := mul_le_mul_of_nonneg_left (hv_sub_s₂ m n) hC₂
          linarith
      _ = (C₁ + C₂) * dist ((g m).toLp 2 (volume : Measure (Rn d)))
            ((g n).toLp 2 (volume : Measure (Rn d))) := by
          rw [hv_sub_s₁, dist_eq_norm]
      _ ≤ (C₁ + C₂) * (ε / (C₁ + C₂ + 1)) := by
          exact mul_le_mul_of_nonneg_left (hN m hm n hn).le (by linarith)
      _ < (C₁ + C₂ + 1) * (ε / (C₁ + C₂ + 1)) := by
          exact mul_lt_mul_of_pos_right (by linarith) (div_pos hε hCpos)
      _ = ε := mul_div_cancel₀ ε hCpos.ne'
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hTv_cauchy
  have hv_tend_dist : Tendsto (fun n ↦ (v n : 𝓢'(Rn d, ℂ))) atTop (𝓝 u) := by
    have h1 : ∀ n, (v n : 𝓢'(Rn d, ℂ)) =
        besselPotential (Rn d) ℂ (-s₁) (((g n).toLp 2 (volume : Measure (Rn d)) : 𝓢'(Rn d, ℂ))) := by
      intro n
      rw [← hv_bp n, besselPotential_besselPotential_apply, add_neg_cancel, besselPotential_zero,
        ContinuousLinearMap.id_apply]
    have h2 : u = besselPotential (Rn d) ℂ (-s₁) (sobolevLp s₁ hu : 𝓢'(Rn d, ℂ)) := by
      rw [← sobolevLp_spec s₁ hu, besselPotential_besselPotential_apply, add_neg_cancel,
        besselPotential_zero, ContinuousLinearMap.id_apply]
    simp_rw [h1]
    rw [h2]
    exact (((besselPotential (Rn d) ℂ (-s₁)).comp
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Rn d)) 2)).continuous.tendsto _).comp hg_tend
  have hlim1 : Tendsto (fun n ↦ besselPotential (Rn d) ℂ r (T (v n : 𝓢'(Rn d, ℂ))))
      atTop (𝓝 (besselPotential (Rn d) ℂ r (T u))) :=
    (((besselPotential (Rn d) ℂ r).comp T).continuous.tendsto u).comp hv_tend_dist
  have hlim2 : Tendsto (fun n ↦ besselPotential (Rn d) ℂ r (T (v n : 𝓢'(Rn d, ℂ))))
      atTop (𝓝 (z : 𝓢'(Rn d, ℂ))) := by
    have h1 := ((Lp.toTemperedDistributionCLM ℂ (volume : Measure (Rn d)) 2).continuous.tendsto z).comp hz
    have hfun : (fun n ↦ besselPotential (Rn d) ℂ r (T (v n : 𝓢'(Rn d, ℂ)))) =
        (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Rn d)) 2) ∘ (fun n ↦ sobolevLp r (hTv n)) := by
      funext n; exact sobolevLp_spec r (hTv n)
    rw [hfun]
    exact h1
  have hzeq : besselPotential (Rn d) ℂ r (T u) = (z : 𝓢'(Rn d, ℂ)) :=
    tendsto_nhds_unique hlim1 hlim2
  have hTu : MemSobolev r 2 (T u) := ⟨z, hzeq⟩
  refine ⟨hTu, ?_⟩
  have hnorm_z : sobolevNorm r hTu = ‖z‖ := by
    unfold sobolevNorm; rw [sobolevLp_eq_of_eq r hTu hzeq]
  rw [hnorm_z]
  have hlim_rhs : Tendsto (fun n ↦ C₁ * sobolevNorm s₁ ((v n).memSobolev (s := s₁) (p := 2)) +
      C₂ * sobolevNorm s₂ ((v n).memSobolev (s := s₂) (p := 2)))
      atTop (𝓝 (C₁ * sobolevNorm s₁ hu + C₂ * sobolevNorm s₂ (hu.mono hs))) :=
    (hv_norm_s₁.const_mul C₁).add (hv_tend_s₂.const_mul C₂)
  exact le_of_tendsto_of_tendsto hz.norm hlim_rhs (Eventually.of_forall hTv_bd)

/-! ### Section 5: Peetre, Young L1 * L2 -> L2, and the four Sobolev estimates -/

lemma one_add_norm_sq_add_le {d : ℕ} (x y : Rn d) :
    1 + ‖x + y‖ ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by
  have h1 : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    have htri : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
    have hsq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (x + y), norm_nonneg x, norm_nonneg y]) htri
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]

lemma peetre_ineq {d : ℕ} (r : ℝ) (ξ η : Rn d) :
    jpWeight r ξ ≤ (2 : ℝ) ^ (|r| / 2) * jpWeight |r| (ξ - η) * jpWeight r η := by
  unfold jpWeight
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr]
    have hbase : 1 + ‖ξ‖ ^ 2 ≤ 2 * (1 + ‖ξ - η‖ ^ 2) * (1 + ‖η‖ ^ 2) := by
      have := one_add_norm_sq_add_le (ξ - η) η
      simpa [sub_add_cancel] using this
    calc (1 + ‖ξ‖ ^ 2) ^ (r / 2)
        ≤ (2 * (1 + ‖ξ - η‖ ^ 2) * (1 + ‖η‖ ^ 2)) ^ (r / 2) :=
          Real.rpow_le_rpow (by positivity) hbase (by linarith)
      _ = (2 : ℝ) ^ (r / 2) * (1 + ‖ξ - η‖ ^ 2) ^ (r / 2) * (1 + ‖η‖ ^ 2) ^ (r / 2) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
  · push Not at hr
    rw [abs_of_neg hr]
    have hbase : 1 + ‖η‖ ^ 2 ≤ 2 * (1 + ‖ξ - η‖ ^ 2) * (1 + ‖ξ‖ ^ 2) := by
      have := one_add_norm_sq_add_le (η - ξ) ξ
      simpa [sub_add_cancel, norm_sub_rev] using this
    have hpos : 0 < (-r) / 2 := by linarith
    have hrpow : (1 + ‖η‖ ^ 2) ^ ((-r) / 2) ≤
        (2 : ℝ) ^ ((-r) / 2) * (1 + ‖ξ - η‖ ^ 2) ^ ((-r) / 2) * (1 + ‖ξ‖ ^ 2) ^ ((-r) / 2) := by
      calc (1 + ‖η‖ ^ 2) ^ ((-r) / 2)
          ≤ (2 * (1 + ‖ξ - η‖ ^ 2) * (1 + ‖ξ‖ ^ 2)) ^ ((-r) / 2) :=
            Real.rpow_le_rpow (by positivity) hbase hpos.le
        _ = (2 : ℝ) ^ ((-r) / 2) * (1 + ‖ξ - η‖ ^ 2) ^ ((-r) / 2) * (1 + ‖ξ‖ ^ 2) ^ ((-r) / 2) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]
    have hmul : (1 + ‖ξ‖ ^ 2) ^ (r / 2) * (1 + ‖ξ‖ ^ 2) ^ ((-r) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity)]; ring_nf; simp
    have hmul2 : (1 + ‖η‖ ^ 2) ^ (r / 2) * (1 + ‖η‖ ^ 2) ^ ((-r) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity)]; ring_nf; simp
    have h1 := mul_le_mul_of_nonneg_left hrpow (show 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (r / 2) * (1 + ‖η‖ ^ 2) ^ (r / 2) by positivity)
    calc (1 + ‖ξ‖ ^ 2) ^ (r / 2)
        = (1 + ‖ξ‖ ^ 2) ^ (r / 2) * ((1 + ‖η‖ ^ 2) ^ (r / 2) * (1 + ‖η‖ ^ 2) ^ ((-r) / 2)) := by
          rw [hmul2, mul_one]
      _ = ((1 + ‖ξ‖ ^ 2) ^ (r / 2) * (1 + ‖η‖ ^ 2) ^ (r / 2)) * (1 + ‖η‖ ^ 2) ^ ((-r) / 2) := by ring
      _ ≤ ((1 + ‖ξ‖ ^ 2) ^ (r / 2) * (1 + ‖η‖ ^ 2) ^ (r / 2)) *
            ((2 : ℝ) ^ ((-r) / 2) * (1 + ‖ξ - η‖ ^ 2) ^ ((-r) / 2) * (1 + ‖ξ‖ ^ 2) ^ ((-r) / 2)) := h1
      _ = (2 : ℝ) ^ ((-r) / 2) * (1 + ‖ξ - η‖ ^ 2) ^ ((-r) / 2) * (1 + ‖η‖ ^ 2) ^ (r / 2) *
            ((1 + ‖ξ‖ ^ 2) ^ (r / 2) * (1 + ‖ξ‖ ^ 2) ^ ((-r) / 2)) := by ring
      _ = (2 : ℝ) ^ ((-r) / 2) * (1 + ‖ξ - η‖ ^ 2) ^ ((-r) / 2) * (1 + ‖η‖ ^ 2) ^ (r / 2) := by
          rw [hmul, mul_one]

/-- Young L1 * L2 -> L2 inequality in lintegral form for nonnegative measurable functions. -/
lemma young_l1_l2_lintegral {d : ℕ} {K h : Rn d → ℝ≥0∞}
    (hK : Measurable K) (hh : Measurable h) :
    ∫⁻ ξ : Rn d, (∫⁻ η : Rn d, K (ξ - η) * h η) ^ (2 : ℝ) ≤
      (∫⁻ z : Rn d, K z) ^ (2 : ℝ) * ∫⁻ η : Rn d, h η ^ (2 : ℝ) := by
  have hstep : ∀ ξ : Rn d,
      (∫⁻ η : Rn d, K (ξ - η) * h η) ^ (2 : ℝ) ≤
        (∫⁻ z : Rn d, K z) * ∫⁻ η : Rn d, K (ξ - η) * h η ^ (2 : ℝ) := by
    intro ξ
    have hsplit : (fun η : Rn d ↦ K (ξ - η) * h η) =
        (fun η : Rn d ↦ K (ξ - η) ^ (1 / 2 : ℝ)) * (fun η : Rn d ↦ K (ξ - η) ^ (1 / 2 : ℝ) * h η) := by
      ext η
      simp only [Pi.mul_apply, ← mul_assoc]
      rw [← ENNReal.rpow_add_of_nonneg (x := K (ξ - η)) (y := (1 / 2 : ℝ)) (z := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)]
      norm_num
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure (Rn d))
      Real.HolderConjugate.two_two
      (f := fun η : Rn d ↦ K (ξ - η) ^ (1 / 2 : ℝ))
      (g := fun η : Rn d ↦ K (ξ - η) ^ (1 / 2 : ℝ) * h η)
      (by fun_prop) (by fun_prop)
    rw [← hsplit] at hcs
    have hpow := ENNReal.rpow_le_rpow hcs (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
    have h12 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [h12, ENNReal.rpow_one, ENNReal.rpow_one] at hpow
    have hK_eq : ∫⁻ η : Rn d, (K (ξ - η) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = ∫⁻ z : Rn d, K z := by
      have hsimp : ∀ η : Rn d, (K (ξ - η) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = K (ξ - η) := fun η ↦ by
        rw [← ENNReal.rpow_mul, h12, ENNReal.rpow_one]
      simp_rw [hsimp]
      exact MeasureTheory.lintegral_sub_left_eq_self (μ := (volume : Measure (Rn d))) K ξ
    have hKh_eq : ∫⁻ η : Rn d, (K (ξ - η) ^ (1 / 2 : ℝ) * h η) ^ (2 : ℝ) =
        ∫⁻ η : Rn d, K (ξ - η) * h η ^ (2 : ℝ) := by
      congr 1; ext η
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.rpow_mul, h12, ENNReal.rpow_one]
    rwa [hK_eq, hKh_eq] at hpow
  calc ∫⁻ ξ : Rn d, (∫⁻ η : Rn d, K (ξ - η) * h η) ^ (2 : ℝ)
      ≤ ∫⁻ ξ : Rn d, (∫⁻ z : Rn d, K z) * ∫⁻ η : Rn d, K (ξ - η) * h η ^ (2 : ℝ) :=
        lintegral_mono hstep
    _ = (∫⁻ z : Rn d, K z) * ∫⁻ ξ : Rn d, ∫⁻ η : Rn d, K (ξ - η) * h η ^ (2 : ℝ) :=
        lintegral_const_mul _ (by fun_prop)
    _ = (∫⁻ z : Rn d, K z) * ∫⁻ η : Rn d, ∫⁻ ξ : Rn d, K (ξ - η) * h η ^ (2 : ℝ) := by
        congr 1
        exact lintegral_lintegral_swap (by fun_prop)
    _ = (∫⁻ z : Rn d, K z) * ∫⁻ η : Rn d, (∫⁻ z : Rn d, K z) * h η ^ (2 : ℝ) := by
        congr 1; congr 1; ext η
        rw [lintegral_mul_const _ (by fun_prop)]
        congr 1
        exact MeasureTheory.lintegral_sub_right_eq_self (μ := (volume : Measure (Rn d))) K η
    _ = (∫⁻ z : Rn d, K z) * ((∫⁻ z : Rn d, K z) * ∫⁻ η : Rn d, h η ^ (2 : ℝ)) := by
        congr 1
        exact lintegral_const_mul _ (by fun_prop)
    _ = (∫⁻ z : Rn d, K z) ^ (2 : ℝ) * ∫⁻ η : Rn d, h η ^ (2 : ℝ) := by
        rw [← mul_assoc, ENNReal.rpow_two, sq]

lemma young_l1_l2_real {d : ℕ} {K h F : Rn d → ℝ}
    (hK_meas : Measurable K) (hK_nn : ∀ x, 0 ≤ K x) (hK_int : Integrable K (volume : Measure (Rn d)))
    (hh_meas : Measurable h) (hh_nn : ∀ x, 0 ≤ h x)
    (hh_sq : Integrable (fun x ↦ h x ^ 2) (volume : Measure (Rn d)))
    (hF_nn : ∀ x, 0 ≤ F x)
    (hF_sq : Integrable (fun x ↦ F x ^ 2) (volume : Measure (Rn d)))
    (hKh_int : ∀ ξ : Rn d, Integrable (fun η : Rn d ↦ K (ξ - η) * h η) (volume : Measure (Rn d)))
    (hbound : ∀ ξ : Rn d, F ξ ≤ ∫ η : Rn d, K (ξ - η) * h η) :
    ∫ ξ : Rn d, F ξ ^ 2 ≤ (∫ z : Rn d, K z) ^ 2 * ∫ η : Rn d, h η ^ 2 := by
  have h1 : ∀ ξ : Rn d, ENNReal.ofReal (F ξ) ≤ ∫⁻ η : Rn d, ENNReal.ofReal (K (ξ - η)) * ENNReal.ofReal (h η) := by
    intro ξ
    calc ENNReal.ofReal (F ξ)
        ≤ ENNReal.ofReal (∫ η : Rn d, K (ξ - η) * h η) := ENNReal.ofReal_le_ofReal (hbound ξ)
      _ = ∫⁻ η : Rn d, ENNReal.ofReal (K (ξ - η) * h η) :=
          ofReal_integral_eq_lintegral_ofReal (hKh_int ξ)
            (Eventually.of_forall fun η ↦ mul_nonneg (hK_nn _) (hh_nn _))
      _ = ∫⁻ η : Rn d, ENNReal.ofReal (K (ξ - η)) * ENNReal.ofReal (h η) := by
          congr 1; ext η; exact ENNReal.ofReal_mul (hK_nn _)
  have h2 : ∫⁻ ξ : Rn d, ENNReal.ofReal (F ξ ^ 2) ≤
      (∫⁻ z : Rn d, ENNReal.ofReal (K z)) ^ (2 : ℝ) * ∫⁻ η : Rn d, ENNReal.ofReal (h η ^ 2) := by
    calc ∫⁻ ξ : Rn d, ENNReal.ofReal (F ξ ^ 2)
        = ∫⁻ ξ : Rn d, ENNReal.ofReal (F ξ) ^ (2 : ℝ) := by
          congr 1; ext ξ; rw [sq, ENNReal.ofReal_mul (hF_nn ξ), ENNReal.rpow_two, sq]
      _ ≤ ∫⁻ ξ : Rn d, (∫⁻ η : Rn d, ENNReal.ofReal (K (ξ - η)) * ENNReal.ofReal (h η)) ^ (2 : ℝ) :=
          lintegral_mono fun ξ ↦ ENNReal.rpow_le_rpow (h1 ξ) (by norm_num)
      _ ≤ (∫⁻ z : Rn d, ENNReal.ofReal (K z)) ^ (2 : ℝ) *
            ∫⁻ η : Rn d, ENNReal.ofReal (h η) ^ (2 : ℝ) :=
          young_l1_l2_lintegral (by fun_prop) (by fun_prop)
      _ = (∫⁻ z : Rn d, ENNReal.ofReal (K z)) ^ (2 : ℝ) *
            ∫⁻ η : Rn d, ENNReal.ofReal (h η ^ 2) := by
          congr 1; congr 1; ext η; rw [sq, ENNReal.ofReal_mul (hh_nn η), ENNReal.rpow_two, sq]
  rw [← ofReal_integral_eq_lintegral_ofReal hF_sq (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hK_int (Eventually.of_forall hK_nn),
    ← ofReal_integral_eq_lintegral_ofReal hh_sq (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ENNReal.rpow_two, sq, ← ENNReal.ofReal_mul (integral_nonneg hK_nn),
    ← ENNReal.ofReal_mul (mul_nonneg (integral_nonneg hK_nn) (integral_nonneg hK_nn)), ← sq] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))).mp h2

lemma fourier_schwartz_mul {d : ℕ} (b φ : 𝓢(Rn d, ℂ)) (ξ : Rn d) :
    𝓕 (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ) ξ =
      ∫ η : Rn d, 𝓕 b (ξ - η) * 𝓕 φ η := by
  have h1 : (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ : Rn d → ℂ) =
      fun x ↦ 𝓕⁻ (MeasureTheory.convolution ((𝓕 b : 𝓢(Rn d, ℂ)) : Rn d → ℂ)
        ((𝓕 φ : 𝓢(Rn d, ℂ)) : Rn d → ℂ)
        (ContinuousLinearMap.mul ℂ ℂ) (volume : Measure (Rn d))) x := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply b.hasTemperateGrowth, smul_eq_mul,
      Real.fourierInv_eq_fourier_neg,
      Real.fourier_mul_convolution_eq (𝓕 b).integrable (𝓕 φ).integrable (-x)]
    have hb : 𝓕 ((𝓕 b : 𝓢(Rn d, ℂ)) : Rn d → ℂ) (-x) = b x := by
      rw [← Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
    have hφ : 𝓕 ((𝓕 φ : 𝓢(Rn d, ℂ)) : Rn d → ℂ) (-x) = φ x := by
      rw [← Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
    rw [hb, hφ]
  have hconv : 𝓕 (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ) =
      SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 b) (𝓕 φ) := by
    apply_fun (𝓕⁻ : 𝓢(Rn d, ℂ) → 𝓢(Rn d, ℂ)) using
      (fun x y h ↦ by simpa using congrArg 𝓕 h)
    rw [fourierInv_fourier_eq]
    ext x
    rw [SchwartzMap.fourierInv_coe,
      show (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 b) (𝓕 φ) : Rn d → ℂ) =
        MeasureTheory.convolution ((𝓕 b : 𝓢(Rn d, ℂ)) : Rn d → ℂ)
          ((𝓕 φ : 𝓢(Rn d, ℂ)) : Rn d → ℂ)
          (ContinuousLinearMap.mul ℂ ℂ) (volume : Measure (Rn d)) from
        funext (SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) (𝓕 b) (𝓕 φ))]
    exact congrFun h1 x
  rw [hconv, SchwartzMap.convolution_apply]
  change ∫ η : Rn d, 𝓕 b η * 𝓕 φ (ξ - η) = ∫ η : Rn d, 𝓕 b (ξ - η) * 𝓕 φ η
  simpa using MeasureTheory.integral_sub_left_eq_self
    (fun η : Rn d ↦ 𝓕 b (ξ - η) * 𝓕 φ η) (volume : Measure (Rn d)) ξ

lemma integrable_jpWeight_mul_norm_schwartz {d : ℕ} (s : ℝ) (ψ : 𝓢(Rn d, ℂ)) :
    Integrable (fun z : Rn d ↦ jpWeight s z * ‖ψ z‖) (volume : Measure (Rn d)) := by
  have h1 : Integrable (SchwartzMap.smulLeftCLM ℂ (fun z : Rn d ↦ (jpWeight s z : ℂ)) ψ : Rn d → ℂ)
      (volume : Measure (Rn d)) := SchwartzMap.integrable _
  refine h1.norm.congr (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jpWeight_complex s),
    smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (jpWeight_pos s z).le]

lemma integrable_jpWeight_mul_norm_schwartz_sq {d : ℕ} (s : ℝ) (ψ : 𝓢(Rn d, ℂ)) :
    Integrable (fun z : Rn d ↦ (jpWeight s z * ‖ψ z‖) ^ 2) (volume : Measure (Rn d)) := by
  have hmem : MemLp (SchwartzMap.smulLeftCLM ℂ (fun z : Rn d ↦ (jpWeight s z : ℂ)) ψ : Rn d → ℂ) 2
      (volume : Measure (Rn d)) := SchwartzMap.memLp _ 2 volume
  have hsq : Integrable (fun z : Rn d ↦ ‖(SchwartzMap.smulLeftCLM ℂ (fun z : Rn d ↦ (jpWeight s z : ℂ)) ψ) z‖ ^ 2)
      (volume : Measure (Rn d)) := hmem.norm.integrable_sq
  refine hsq.congr (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jpWeight_complex s),
    smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (jpWeight_pos s z).le]

/-- Bound 1: Multiplication by a Schwartz function is bounded on H^r for every r in R. -/
lemma schwartz_mul_sobolev_bound {d : ℕ} (r : ℝ) (b : 𝓢(Rn d, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : 𝓢'(Rn d, ℂ)) (hu : MemSobolev r 2 u),
      ∃ hbu : MemSobolev r 2 (TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ) u),
        sobolevNorm r hbu ≤ C * sobolevNorm r hu := by
  let K : Rn d → ℝ := fun z ↦ (2 : ℝ) ^ (|r| / 2) * jpWeight |r| z * ‖𝓕 b z‖
  have hK_nn : ∀ z, 0 ≤ K z := fun z ↦
    mul_nonneg (mul_nonneg (by positivity) (jpWeight_pos _ _).le) (norm_nonneg _)
  have hK_cont : Continuous K :=
    (continuous_const.mul (continuous_jpWeight |r|)).mul (𝓕 b).continuous.norm
  have hK_int : Integrable K (volume : Measure (Rn d)) := by
    have := (integrable_jpWeight_mul_norm_schwartz |r| (𝓕 b)).const_mul ((2 : ℝ) ^ (|r| / 2))
    refine this.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [K]; ring
  let C : ℝ := ∫ z : Rn d, K z
  have hC : 0 ≤ C := integral_nonneg hK_nn
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  have hSch : ∀ φ : 𝓢(Rn d, ℂ),
      ∃ hT : MemSobolev r 2 (TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ) (φ : 𝓢'(Rn d, ℂ))),
        sobolevNorm r hT ≤
          C * sobolevNorm r (φ.memSobolev (s := r) (p := 2)) +
          0 * sobolevNorm r (φ.memSobolev (s := r) (p := 2)) := by
    intro φ
    have hsm : TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ) (φ : 𝓢'(Rn d, ℂ)) =
        ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ : 𝓢(Rn d, ℂ)) : 𝓢'(Rn d, ℂ)) := by
      ext η
      simp only [TemperedDistribution.smulLeftCLM_apply_apply, SchwartzMap.coe_apply]
      congr 1; ext x
      simp [SchwartzMap.smulLeftCLM_apply_apply b.hasTemperateGrowth, smul_eq_mul]
      ring
    have hmem : MemSobolev r 2 (TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ) (φ : 𝓢'(Rn d, ℂ))) := by
      rw [hsm]; exact SchwartzMap.memSobolev _
    refine ⟨hmem, ?_⟩
    rw [zero_mul, add_zero]
    rw [sobolevNorm_congr r hsm hmem ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ).memSobolev)]
    have hKh_int : ∀ ξ : Rn d,
        Integrable (fun η : Rn d ↦ K (ξ - η) * (jpWeight r η * ‖𝓕 φ η‖)) (volume : Measure (Rn d)) := by
      intro ξ
      obtain ⟨M, _, hM⟩ := (SchwartzMap.smulLeftCLM ℂ (fun η : Rn d ↦ (jpWeight r η : ℂ)) (𝓕 φ)).decay 0 0
      have hM' : ∀ η : Rn d, jpWeight r η * ‖𝓕 φ η‖ ≤ M := fun η ↦ by
        have := hM η
        simpa [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jpWeight_complex r),
          Complex.norm_real, Real.norm_of_nonneg (jpWeight_pos r η).le] using this
      have hK_shift : Integrable (fun η : Rn d ↦ K (ξ - η)) (volume : Measure (Rn d)) :=
        hK_int.comp_sub_left ξ
      have hcont_prod : Continuous (fun η : Rn d ↦ K (ξ - η) * (jpWeight r η * ‖𝓕 φ η‖)) :=
        (hK_cont.comp (continuous_const.sub continuous_id)).mul
          ((continuous_jpWeight r).mul (𝓕 φ).continuous.norm)
      refine (hK_shift.mul_const M).mono' hcont_prod.aestronglyMeasurable
        (Eventually.of_forall fun η ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hK_nn _) (mul_nonneg (jpWeight_pos r η).le (norm_nonneg _)))]
      exact mul_le_mul_of_nonneg_left (hM' η) (hK_nn _)
    have hsq : (sobolevNorm r ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ).memSobolev)) ^ 2 ≤
        (C * sobolevNorm r (φ.memSobolev (s := r) (p := 2))) ^ 2 := by
      rw [mul_pow, sobolevNorm_schwartz_sq, sobolevNorm_schwartz_sq]
      refine young_l1_l2_real
        (K := K) (h := fun η ↦ jpWeight r η * ‖𝓕 φ η‖)
        (F := fun ξ ↦ jpWeight r ξ * ‖𝓕 (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ) ξ‖)
        hK_cont.measurable hK_nn hK_int
        ((continuous_jpWeight r).mul (𝓕 φ).continuous.norm).measurable
        (fun η ↦ mul_nonneg (jpWeight_pos r η).le (norm_nonneg _))
        (integrable_jpWeight_mul_norm_schwartz_sq r (𝓕 φ))
        (fun ξ ↦ mul_nonneg (jpWeight_pos r ξ).le (norm_nonneg _))
        (integrable_jpWeight_mul_norm_schwartz_sq r (𝓕 (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ)))
        hKh_int
        (fun ξ ↦ ?_)
      rw [fourier_schwartz_mul]
      have hint1 : Integrable (fun η : Rn d ↦ ‖𝓕 b (ξ - η)‖ * ‖𝓕 φ η‖) (volume : Measure (Rn d)) := by
        obtain ⟨M, _, hM⟩ := (𝓕 b).decay 0 0
        refine ((𝓕 φ).integrable.norm.const_mul M).mono'
          (((𝓕 b).continuous.comp (continuous_const.sub continuous_id)).norm.mul (𝓕 φ).continuous.norm).aestronglyMeasurable
          (Eventually.of_forall fun η ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (by simpa using hM (ξ - η)) (norm_nonneg _)
      calc jpWeight r ξ * ‖∫ η : Rn d, 𝓕 b (ξ - η) * 𝓕 φ η‖
          ≤ jpWeight r ξ * ∫ η : Rn d, ‖𝓕 b (ξ - η) * 𝓕 φ η‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (jpWeight_pos r ξ).le
        _ = ∫ η : Rn d, jpWeight r ξ * (‖𝓕 b (ξ - η)‖ * ‖𝓕 φ η‖) := by
            rw [← integral_const_mul]
            congr 1; ext η; rw [norm_mul]
        _ ≤ ∫ η : Rn d, K (ξ - η) * (jpWeight r η * ‖𝓕 φ η‖) := by
            refine integral_mono (hint1.const_mul (jpWeight r ξ)) (hKh_int ξ) fun η ↦ ?_
            dsimp only [K]
            have hp := peetre_ineq r ξ η
            calc jpWeight r ξ * (‖𝓕 b (ξ - η)‖ * ‖𝓕 φ η‖)
                ≤ ((2 : ℝ) ^ (|r| / 2) * jpWeight |r| (ξ - η) * jpWeight r η) *
                    (‖𝓕 b (ξ - η)‖ * ‖𝓕 φ η‖) :=
                  mul_le_mul_of_nonneg_right hp (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              _ = (2 : ℝ) ^ (|r| / 2) * jpWeight |r| (ξ - η) * ‖𝓕 b (ξ - η)‖ *
                    (jpWeight r η * ‖𝓕 φ η‖) := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg hC (sobolevNorm_nonneg r _))
  obtain ⟨hTu, hbd⟩ := extend_sobolev_bound_from_schwartz
    (TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ)) le_rfl hC le_rfl hSch hu
  rw [zero_mul, add_zero] at hbd
  exact ⟨hTu, hbd⟩

lemma sobolevNorm_schwartz_succ_le {d : ℕ} (k : ℝ) (φ : 𝓢(Rn d, ℂ)) :
    sobolevNorm (k + 1) (φ.memSobolev (s := k + 1) (p := 2)) ≤
      sobolevNorm k (φ.memSobolev (s := k) (p := 2)) +
      (2 * π)⁻¹ * ∑ i : Fin d, sobolevNorm k ((∂_{eVec i} φ).memSobolev (s := k) (p := 2)) := by
  have htri : ∀ ξ : Rn d, jpWeight 1 ξ ≤ 1 + ∑ i : Fin d, |ξ i| := by
    intro ξ
    unfold jpWeight
    rw [← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hnorm : ‖ξ‖ ^ 2 = ∑ i : Fin d, |ξ i| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs]
    rw [hnorm, add_sq]
    have hsum_sq : ∑ i : Fin d, |ξ i| ^ 2 ≤ (∑ i : Fin d, |ξ i|) ^ 2 := by
      have : ∀ s : Finset (Fin d), ∑ i ∈ s, |ξ i| ^ 2 ≤ (∑ i ∈ s, |ξ i|) ^ 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
          have hnn : 0 ≤ 2 * |ξ a| * ∑ x ∈ s, |ξ x| := by positivity
          linarith
      exact this Finset.univ
    have hnn : 0 ≤ 2 * 1 * ∑ i : Fin d, |ξ i| := by positivity
    linarith
  have hfourier_deriv : ∀ i (ξ : Rn d),
      ‖(𝓕 (∂_{eVec i} φ) : 𝓢(Rn d, ℂ)) ξ‖ = (2 * π) * |ξ i| * ‖𝓕 φ ξ‖ := by
    intro i ξ
    rw [SchwartzMap.fourier_lineDerivOp_eq]
    have hinner : (fun x : Rn d ↦ inner ℝ x (eVec i)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (eVec i)).hasTemperateGrowth
    change ‖(2 * π * Complex.I) * (SchwartzMap.smulLeftCLM ℂ (fun x : Rn d ↦ inner ℝ x (eVec i)) (𝓕 φ) ξ)‖ = _
    rw [SchwartzMap.smulLeftCLM_apply_apply hinner, inner_eVec, norm_mul, norm_smul,
      Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    ring
  let F_lhs : Rn d → ℝ := fun ξ ↦ jpWeight (k + 1) ξ * ‖𝓕 φ ξ‖
  let F_rhs : Rn d → ℝ := fun ξ ↦ jpWeight k ξ * ‖𝓕 φ ξ‖ +
    (2 * π)⁻¹ * ∑ i : Fin d, jpWeight k ξ * ‖(𝓕 (∂_{eVec i} φ) : 𝓢(Rn d, ℂ)) ξ‖
  have hpt : ∀ ξ : Rn d, F_lhs ξ ≤ F_rhs ξ := by
    intro ξ
    dsimp only [F_lhs, F_rhs]
    rw [jpWeight_add]
    have hsum : (2 * π)⁻¹ * ∑ i : Fin d, jpWeight k ξ * ‖(𝓕 (∂_{eVec i} φ) : 𝓢(Rn d, ℂ)) ξ‖ =
        jpWeight k ξ * (∑ i : Fin d, |ξ i|) * ‖𝓕 φ ξ‖ := by
      simp_rw [hfourier_deriv]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpi : (2 * π : ℝ) ≠ 0 := by positivity
      field_simp [hpi]
    rw [hsum]
    have hjp0 : 0 ≤ jpWeight k ξ := (jpWeight_pos k ξ).le
    have h1 := mul_le_mul_of_nonneg_left (htri ξ) hjp0
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (𝓕 φ ξ))
    linarith
  have hmem_lhs : MemLp F_lhs 2 (volume : Measure (Rn d)) := by
    have h1 := (SchwartzMap.smulLeftCLM ℂ (fun ξ : Rn d ↦ (jpWeight (k + 1) ξ : ℂ)) (𝓕 φ)).memLp 2
      (volume : Measure (Rn d))
    refine h1.norm.ae_eq (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [F_lhs]
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jpWeight_complex (k + 1)),
      smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (jpWeight_pos _ _).le]
  have hmem_0 : MemLp (fun ξ : Rn d ↦ jpWeight k ξ * ‖𝓕 φ ξ‖) 2 (volume : Measure (Rn d)) := by
    have h1 := (SchwartzMap.smulLeftCLM ℂ (fun ξ : Rn d ↦ (jpWeight k ξ : ℂ)) (𝓕 φ)).memLp 2
      (volume : Measure (Rn d))
    refine h1.norm.ae_eq (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jpWeight_complex k),
      smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (jpWeight_pos _ _).le]
  have hmem_i : ∀ i : Fin d, MemLp (fun ξ : Rn d ↦ jpWeight k ξ * ‖(𝓕 (∂_{eVec i} φ) : 𝓢(Rn d, ℂ)) ξ‖) 2
      (volume : Measure (Rn d)) := by
    intro i
    have h1 := (SchwartzMap.smulLeftCLM ℂ (fun ξ : Rn d ↦ (jpWeight k ξ : ℂ)) (𝓕 (∂_{eVec i} φ))).memLp 2
      (volume : Measure (Rn d))
    refine h1.norm.ae_eq (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jpWeight_complex k),
      smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (jpWeight_pos _ _).le]
  have hmem_sum : MemLp (fun ξ : Rn d ↦ ∑ i : Fin d, jpWeight k ξ * ‖(𝓕 (∂_{eVec i} φ) : 𝓢(Rn d, ℂ)) ξ‖) 2
      (volume : Measure (Rn d)) := memLp_finsetSum Finset.univ fun i _ ↦ hmem_i i
  have hmem_rhs : MemLp F_rhs 2 (volume : Measure (Rn d)) :=
    hmem_0.add (hmem_sum.const_mul (2 * π)⁻¹)
  have hnorm_lhs : ‖hmem_lhs.toLp F_lhs‖ = sobolevNorm (k + 1) (φ.memSobolev (s := k + 1) (p := 2)) := by
    rw [sobolevNorm_eq_fourier_norm, sobolevLp_schwartz_fourier, Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae hmem_lhs.coeFn_toLp, eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ 2 _)]
    congr 1
    refine eLpNorm_congr_norm_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [F_lhs]
    rw [Real.norm_of_nonneg (mul_nonneg (jpWeight_pos _ _).le (norm_nonneg _)),
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jpWeight_complex (k + 1)),
      smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (jpWeight_pos _ _).le]
  have hnorm_0 : ‖hmem_0.toLp _‖ = sobolevNorm k (φ.memSobolev (s := k) (p := 2)) := by
    rw [sobolevNorm_eq_fourier_norm, sobolevLp_schwartz_fourier, Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae hmem_0.coeFn_toLp, eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ 2 _)]
    congr 1
    refine eLpNorm_congr_norm_ae (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (jpWeight_pos _ _).le (norm_nonneg _)),
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jpWeight_complex k),
      smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (jpWeight_pos _ _).le]
  have hnorm_i : ∀ i, ‖(hmem_i i).toLp _‖ = sobolevNorm k ((∂_{eVec i} φ).memSobolev (s := k) (p := 2)) := by
    intro i
    rw [sobolevNorm_eq_fourier_norm, sobolevLp_schwartz_fourier, Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (hmem_i i).coeFn_toLp, eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ 2 _)]
    congr 1
    refine eLpNorm_congr_norm_ae (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (jpWeight_pos _ _).le (norm_nonneg _)),
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jpWeight_complex k),
      smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (jpWeight_pos _ _).le]
  have hle_lp : ‖hmem_lhs.toLp F_lhs‖ ≤ ‖hmem_rhs.toLp F_rhs‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hmem_lhs.coeFn_toLp, eLpNorm_congr_ae hmem_rhs.coeFn_toLp]
    refine ENNReal.toReal_mono hmem_rhs.eLpNorm_ne_top ?_
    refine eLpNorm_mono_ae (Eventually.of_forall fun ξ ↦ ?_)
    have hnn1 : 0 ≤ F_lhs ξ := mul_nonneg (jpWeight_pos _ _).le (norm_nonneg _)
    have hnn2 : 0 ≤ F_rhs ξ := add_nonneg (mul_nonneg (jpWeight_pos _ _).le (norm_nonneg _))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (jpWeight_pos _ _).le (norm_nonneg _)))
    rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2]
    exact hpt ξ
  have hrhs_eq : hmem_rhs.toLp F_rhs =
      hmem_0.toLp _ + (2 * π)⁻¹ • ∑ i : Fin d, (hmem_i i).toLp _ := by
    apply Lp.ext
    have hsum_ae : ∀ s : Finset (Fin d),
        ((∑ i ∈ s, (hmem_i i).toLp _ : Lp ℝ 2 (volume : Measure (Rn d))) : Rn d → ℝ) =ᵐ[volume]
          fun ξ ↦ ∑ i ∈ s, jpWeight k ξ * ‖(𝓕 (∂_{eVec i} φ) : 𝓢(Rn d, ℂ)) ξ‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Rn d))] with ξ _
        simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add ((hmem_i a).toLp _) (∑ i ∈ s, (hmem_i i).toLp _),
          (hmem_i a).coeFn_toLp, ih] with ξ h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha]
    filter_upwards [hmem_rhs.coeFn_toLp, Lp.coeFn_add (hmem_0.toLp _)
        ((2 * π)⁻¹ • ∑ i : Fin d, (hmem_i i).toLp _), hmem_0.coeFn_toLp,
        Lp.coeFn_smul (2 * π)⁻¹ (∑ i : Fin d, (hmem_i i).toLp _), hsum_ae Finset.univ] with ξ h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, smul_eq_mul, h5]
  calc sobolevNorm (k + 1) (φ.memSobolev (s := k + 1) (p := 2))
      = ‖hmem_lhs.toLp F_lhs‖ := hnorm_lhs.symm
    _ ≤ ‖hmem_rhs.toLp F_rhs‖ := hle_lp
    _ = ‖hmem_0.toLp _ + (2 * π)⁻¹ • ∑ i : Fin d, (hmem_i i).toLp _‖ := by rw [hrhs_eq]
    _ ≤ ‖hmem_0.toLp _‖ + ‖(2 * π)⁻¹ • ∑ i : Fin d, (hmem_i i).toLp _‖ := norm_add_le _ _
    _ = ‖hmem_0.toLp _‖ + (2 * π)⁻¹ * ‖∑ i : Fin d, (hmem_i i).toLp _‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ ‖hmem_0.toLp _‖ + (2 * π)⁻¹ * ∑ i : Fin d, ‖(hmem_i i).toLp _‖ := by
        gcongr; exact norm_sum_le _ _
    _ = sobolevNorm k (φ.memSobolev (s := k) (p := 2)) +
        (2 * π)⁻¹ * ∑ i : Fin d, sobolevNorm k ((∂_{eVec i} φ).memSobolev (s := k) (p := 2)) := by
        rw [hnorm_0]; simp_rw [hnorm_i]

/-- Bound 2 on Schwartz functions for nonneg integer orders k : N. -/
lemma small_coeff_mul_nat_schwartz {d : ℕ} (k : ℕ) :
    ∃ C_top : ℝ, 0 ≤ C_top ∧ ∀ (b : 𝓢(Rn d, ℂ)) (M : ℝ), (∀ x, ‖b x‖ ≤ M) → 0 ≤ M →
      ∃ C_low : ℝ, 0 ≤ C_low ∧ ∀ φ : 𝓢(Rn d, ℂ),
        sobolevNorm (k : ℝ) ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ).memSobolev (s := (k : ℝ)) (p := 2)) ≤
          C_top * M * sobolevNorm (k : ℝ) (φ.memSobolev (s := (k : ℝ)) (p := 2)) +
          C_low * sobolevNorm ((k : ℝ) - 1) (φ.memSobolev (s := (k : ℝ) - 1) (p := 2)) := by
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun b M hM hM0 ↦ ⟨0, le_rfl, fun φ ↦ ?_⟩⟩
    rw [Nat.cast_zero, one_mul, zero_mul, add_zero]
    have hlp : sobolevLp (0 : ℝ) ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ).memSobolev (s := 0) (p := 2)) =
        (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ).toLp 2 (volume : Measure (Rn d)) := by
      apply sobolevLp_eq_of_eq
      simp [Lp.toTemperedDistribution_toLp_eq]
    have hlpφ : sobolevLp (0 : ℝ) (φ.memSobolev (s := 0) (p := 2)) = φ.toLp 2 (volume : Measure (Rn d)) := by
      apply sobolevLp_eq_of_eq
      simp [Lp.toTemperedDistribution_toLp_eq]
    unfold sobolevNorm
    rw [hlp, hlpφ, Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ 2 _),
      eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ 2 _)]
    have hle : eLpNorm (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ : Rn d → ℂ) 2 (volume : Measure (Rn d)) ≤
        ENNReal.ofReal M * eLpNorm (φ : Rn d → ℂ) 2 (volume : Measure (Rn d)) := by
      calc eLpNorm (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ : Rn d → ℂ) 2 (volume : Measure (Rn d))
          ≤ eLpNorm (M • fun x : Rn d ↦ ‖φ x‖) 2 (volume : Measure (Rn d)) := by
            refine eLpNorm_mono_ae (Eventually.of_forall fun x ↦ ?_)
            rw [SchwartzMap.smulLeftCLM_apply_apply b.hasTemperateGrowth, smul_eq_mul,
              Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg (mul_nonneg hM0 (norm_nonneg _))]
            exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
        _ = ENNReal.ofReal M * eLpNorm (φ : Rn d → ℂ) 2 (volume : Measure (Rn d)) := by
            rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hM0, eLpNorm_norm]
    calc (eLpNorm (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ : Rn d → ℂ) 2 (volume : Measure (Rn d))).toReal
        ≤ (ENNReal.ofReal M * eLpNorm (φ : Rn d → ℂ) 2 (volume : Measure (Rn d))).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (φ.memLp 2 volume).eLpNorm_ne_top) hle
      _ = M * (eLpNorm (φ : Rn d → ℂ) 2 (volume : Measure (Rn d))).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0]
  | succ k ih =>
    obtain ⟨C_k, hCk, hbd_k⟩ := ih
    refine ⟨(d : ℝ) * C_k, by positivity, fun b M hM hM0 ↦ ?_⟩
    obtain ⟨C_low_k, hClow_k, hmul_k⟩ := hbd_k b M hM hM0
    obtain ⟨C_b, hCb, hmul_b⟩ := schwartz_mul_sobolev_bound (k : ℝ) b
    have hdb : ∀ i : Fin d, ∃ C_i : ℝ, 0 ≤ C_i ∧ ∀ (u : 𝓢'(Rn d, ℂ)) (hu : MemSobolev (k : ℝ) 2 u),
        ∃ hbu : MemSobolev (k : ℝ) 2 (TemperedDistribution.smulLeftCLM ℂ ((∂_{eVec i} b : 𝓢(Rn d, ℂ)) : Rn d → ℂ) u),
          sobolevNorm (k : ℝ) hbu ≤ C_i * sobolevNorm (k : ℝ) hu :=
      fun i ↦ schwartz_mul_sobolev_bound (k : ℝ) (∂_{eVec i} b)
    choose C_db hC_db hmul_db using hdb
    let C_low : ℝ := C_b + (d : ℝ) * C_low_k + (2 * π)⁻¹ * ∑ i : Fin d, C_db i
    have hClow : 0 ≤ C_low := by
      dsimp only [C_low]
      have : 0 ≤ ∑ i : Fin d, C_db i := Finset.sum_nonneg fun i _ ↦ hC_db i
      positivity
    refine ⟨C_low, hClow, fun φ ↦ ?_⟩
    rw [Nat.cast_succ]
    have hstep := sobolevNorm_schwartz_succ_le (k : ℝ) (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ)
    have hterm0 : sobolevNorm (k : ℝ) ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ).memSobolev (s := (k : ℝ)) (p := 2)) ≤
        C_b * sobolevNorm (k : ℝ) (φ.memSobolev (s := (k : ℝ)) (p := 2)) := by
      obtain ⟨hbu, hbu_le⟩ := hmul_b (φ : 𝓢'(Rn d, ℂ)) (φ.memSobolev (s := (k : ℝ)) (p := 2))
      have hsm : TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ) (φ : 𝓢'(Rn d, ℂ)) =
          ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ : 𝓢(Rn d, ℂ)) : 𝓢'(Rn d, ℂ)) := by
        ext η; simp only [TemperedDistribution.smulLeftCLM_apply_apply, SchwartzMap.coe_apply]
        congr 1; ext x; simp [SchwartzMap.smulLeftCLM_apply_apply b.hasTemperateGrowth]; ring
      rwa [sobolevNorm_congr (k : ℝ) hsm hbu _] at hbu_le
    have hterm_i : ∀ i : Fin d,
        sobolevNorm (k : ℝ) ((∂_{eVec i} (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ)).memSobolev (s := (k : ℝ)) (p := 2)) ≤
          C_k * M * (2 * π) * sobolevNorm ((k : ℝ) + 1) (φ.memSobolev (s := (k : ℝ) + 1) (p := 2)) +
          (C_low_k * (2 * π) + C_db i) * sobolevNorm (k : ℝ) (φ.memSobolev (s := (k : ℝ)) (p := 2)) := by
      intro i
      have hleib := lineDeriv_smul_schwartz b φ (eVec i)
      have hadd : sobolevNorm (k : ℝ) ((∂_{eVec i} (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ)).memSobolev (s := (k : ℝ)) (p := 2)) ≤
          sobolevNorm (k : ℝ) ((SchwartzMap.smulLeftCLM ℂ ((∂_{eVec i} b : 𝓢(Rn d, ℂ)) : Rn d → ℂ) φ).memSobolev (s := (k : ℝ)) (p := 2)) +
          sobolevNorm (k : ℝ) ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) (∂_{eVec i} φ)).memSobolev (s := (k : ℝ)) (p := 2)) := by
        have hsum_dist : ((∂_{eVec i} (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ) : 𝓢(Rn d, ℂ)) : 𝓢'(Rn d, ℂ)) =
            ((SchwartzMap.smulLeftCLM ℂ ((∂_{eVec i} b : 𝓢(Rn d, ℂ)) : Rn d → ℂ) φ : 𝓢(Rn d, ℂ)) : 𝓢'(Rn d, ℂ)) +
            ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) (∂_{eVec i} φ) : 𝓢(Rn d, ℂ)) : 𝓢'(Rn d, ℂ)) := by
          rw [hleib, map_add]
        rw [sobolevNorm_congr (k : ℝ) hsum_dist _ (((SchwartzMap.smulLeftCLM ℂ ((∂_{eVec i} b : 𝓢(Rn d, ℂ)) : Rn d → ℂ) φ).memSobolev).add
          ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) (∂_{eVec i} φ)).memSobolev))]
        exact sobolevNorm_add_le _ _ _
      have h1 : sobolevNorm (k : ℝ) ((SchwartzMap.smulLeftCLM ℂ ((∂_{eVec i} b : 𝓢(Rn d, ℂ)) : Rn d → ℂ) φ).memSobolev (s := (k : ℝ)) (p := 2)) ≤
          C_db i * sobolevNorm (k : ℝ) (φ.memSobolev (s := (k : ℝ)) (p := 2)) := by
        obtain ⟨hbu, hbu_le⟩ := hmul_db i (φ : 𝓢'(Rn d, ℂ)) (φ.memSobolev (s := (k : ℝ)) (p := 2))
        have hsm : TemperedDistribution.smulLeftCLM ℂ ((∂_{eVec i} b : 𝓢(Rn d, ℂ)) : Rn d → ℂ) (φ : 𝓢'(Rn d, ℂ)) =
            ((SchwartzMap.smulLeftCLM ℂ ((∂_{eVec i} b : 𝓢(Rn d, ℂ)) : Rn d → ℂ) φ : 𝓢(Rn d, ℂ)) : 𝓢'(Rn d, ℂ)) := by
          ext η; simp only [TemperedDistribution.smulLeftCLM_apply_apply, SchwartzMap.coe_apply]
          congr 1; ext x; simp [SchwartzMap.smulLeftCLM_apply_apply (∂_{eVec i} b).hasTemperateGrowth]; ring
        rwa [sobolevNorm_congr (k : ℝ) hsm hbu _] at hbu_le
      have h2 := hmul_k (∂_{eVec i} φ)
      have hd1 : sobolevNorm (k : ℝ) ((∂_{eVec i} φ).memSobolev (s := (k : ℝ)) (p := 2)) ≤
          (2 * π) * sobolevNorm ((k : ℝ) + 1) (φ.memSobolev (s := (k : ℝ) + 1) (p := 2)) := by
        have hld := sobolevNorm_lineDeriv_le i (φ.memSobolev (s := (k : ℝ) + 1) (p := 2))
        have heq : sobolevNorm (k : ℝ) ((∂_{eVec i} φ).memSobolev (s := (k : ℝ)) (p := 2)) =
            sobolevNorm ((k : ℝ) + 1 - 1) ((φ.memSobolev (s := (k : ℝ) + 1) (p := 2)).lineDerivOp (m := eVec i)) := by
          unfold sobolevNorm; congr 1
          apply sobolevLp_eq_of_eq
          have hspec := sobolevLp_spec ((k : ℝ) + 1 - 1)
            ((φ.memSobolev (s := (k : ℝ) + 1) (p := 2)).lineDerivOp (m := eVec i))
          have hlhs : besselPotential (Rn d) ℂ (k : ℝ) ((∂_{eVec i} φ : 𝓢(Rn d, ℂ)) : 𝓢'(Rn d, ℂ)) =
              besselPotential (Rn d) ℂ ((k : ℝ) + 1 - 1) (∂_{eVec i} (φ : 𝓢'(Rn d, ℂ))) := by
            rw [add_sub_cancel_right, TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq]
          exact hlhs.trans hspec
        rw [heq]; exact hld
      have hd2 : sobolevNorm ((k : ℝ) - 1) ((∂_{eVec i} φ).memSobolev (s := (k : ℝ) - 1) (p := 2)) ≤
          (2 * π) * sobolevNorm (k : ℝ) (φ.memSobolev (s := (k : ℝ)) (p := 2)) := by
        have hld := sobolevNorm_lineDeriv_le i (φ.memSobolev (s := (k : ℝ)) (p := 2))
        have heq : sobolevNorm ((k : ℝ) - 1) ((∂_{eVec i} φ).memSobolev (s := (k : ℝ) - 1) (p := 2)) =
            sobolevNorm ((k : ℝ) - 1) ((φ.memSobolev (s := (k : ℝ)) (p := 2)).lineDerivOp (m := eVec i)) := by
          exact sobolevNorm_congr _ (TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq φ (eVec i)).symm _ _
        rw [heq]; exact hld
      have h2' : sobolevNorm (k : ℝ) ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) (∂_{eVec i} φ)).memSobolev (s := (k : ℝ)) (p := 2)) ≤
          C_k * M * ((2 * π) * sobolevNorm ((k : ℝ) + 1) (φ.memSobolev (s := (k : ℝ) + 1) (p := 2))) +
          C_low_k * ((2 * π) * sobolevNorm (k : ℝ) (φ.memSobolev (s := (k : ℝ)) (p := 2))) := by
        calc _ ≤ C_k * M * sobolevNorm (k : ℝ) ((∂_{eVec i} φ).memSobolev (s := (k : ℝ)) (p := 2)) +
              C_low_k * sobolevNorm ((k : ℝ) - 1) ((∂_{eVec i} φ).memSobolev (s := (k : ℝ) - 1) (p := 2)) := h2
          _ ≤ C_k * M * ((2 * π) * sobolevNorm ((k : ℝ) + 1) (φ.memSobolev (s := (k : ℝ) + 1) (p := 2))) +
              C_low_k * ((2 * π) * sobolevNorm (k : ℝ) (φ.memSobolev (s := (k : ℝ)) (p := 2))) := by
            gcongr
      linarith
    have hsum_le : ∑ i : Fin d,
        sobolevNorm (k : ℝ) ((∂_{eVec i} (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ)).memSobolev (s := (k : ℝ)) (p := 2)) ≤
        (d : ℝ) * (C_k * M * (2 * π) * sobolevNorm ((k : ℝ) + 1) (φ.memSobolev (s := (k : ℝ) + 1) (p := 2))) +
        ((d : ℝ) * (C_low_k * (2 * π)) + ∑ i : Fin d, C_db i) *
          sobolevNorm (k : ℝ) (φ.memSobolev (s := (k : ℝ)) (p := 2)) := by
      calc ∑ i : Fin d, _
          ≤ ∑ i : Fin d, (C_k * M * (2 * π) * sobolevNorm ((k : ℝ) + 1) (φ.memSobolev (s := (k : ℝ) + 1) (p := 2)) +
              (C_low_k * (2 * π) + C_db i) * sobolevNorm (k : ℝ) (φ.memSobolev (s := (k : ℝ)) (p := 2))) :=
            Finset.sum_le_sum fun i _ ↦ hterm_i i
        _ = (d : ℝ) * (C_k * M * (2 * π) * sobolevNorm ((k : ℝ) + 1) (φ.memSobolev (s := (k : ℝ) + 1) (p := 2))) +
            ((d : ℝ) * (C_low_k * (2 * π)) + ∑ i : Fin d, C_db i) *
              sobolevNorm (k : ℝ) (φ.memSobolev (s := (k : ℝ)) (p := 2)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.sum_mul]
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    have hfin : (2 * π)⁻¹ * ((d : ℝ) * (C_k * M * (2 * π) * sobolevNorm ((k : ℝ) + 1) (φ.memSobolev (s := (k : ℝ) + 1) (p := 2))) +
        ((d : ℝ) * (C_low_k * (2 * π)) + ∑ i : Fin d, C_db i) *
          sobolevNorm (k : ℝ) (φ.memSobolev (s := (k : ℝ)) (p := 2))) =
        (d : ℝ) * C_k * M * sobolevNorm ((k : ℝ) + 1) (φ.memSobolev (s := (k : ℝ) + 1) (p := 2)) +
        ((d : ℝ) * C_low_k + (2 * π)⁻¹ * ∑ i : Fin d, C_db i) *
          sobolevNorm (k : ℝ) (φ.memSobolev (s := (k : ℝ)) (p := 2)) := by
      field_simp [hpi]
    have hmul_sum := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ (2 * π)⁻¹ by positivity)
    rw [hfin] at hmul_sum
    have hsub1 : (k : ℝ) + 1 - 1 = (k : ℝ) := by ring
    rw [show sobolevNorm ((k : ℝ) + 1 - 1) (φ.memSobolev (s := (k : ℝ) + 1 - 1) (p := 2)) =
        sobolevNorm (k : ℝ) (φ.memSobolev (s := (k : ℝ)) (p := 2)) from by
      unfold sobolevNorm; congr 1; apply sobolevLp_eq_of_eq
      rw [hsub1]; exact sobolevLp_spec (k : ℝ) (φ.memSobolev (s := (k : ℝ)) (p := 2))]
    dsimp only [C_low]
    linarith

/-- One downward step r -> r - 2 for the small-coefficient multiplication bound on Schwartz space. -/
lemma small_coeff_mul_step_down_two {d : ℕ} {r C_top : ℝ} (_hCtop : 0 ≤ C_top)
    (hstep : ∀ (b : 𝓢(Rn d, ℂ)) (M : ℝ), (∀ x, ‖b x‖ ≤ M) → 0 ≤ M →
      ∃ C_low : ℝ, 0 ≤ C_low ∧ ∀ φ : 𝓢(Rn d, ℂ),
        sobolevNorm r ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ).memSobolev (s := r) (p := 2)) ≤
          C_top * M * sobolevNorm r (φ.memSobolev (s := r) (p := 2)) +
          C_low * sobolevNorm (r - 1) (φ.memSobolev (s := r - 1) (p := 2))) :
    ∀ (b : 𝓢(Rn d, ℂ)) (M : ℝ), (∀ x, ‖b x‖ ≤ M) → 0 ≤ M →
      ∃ C_low : ℝ, 0 ≤ C_low ∧ ∀ φ : 𝓢(Rn d, ℂ),
        sobolevNorm (r - 2) ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ).memSobolev (s := r - 2) (p := 2)) ≤
          C_top * M * sobolevNorm (r - 2) (φ.memSobolev (s := r - 2) (p := 2)) +
          C_low * sobolevNorm (r - 3) (φ.memSobolev (s := r - 3) (p := 2)) := by
  intro b M hM hM0
  obtain ⟨C_low_r, hClow_r, hbd_r⟩ := hstep b M hM hM0
  have hdb1 : ∀ i : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : 𝓢'(Rn d, ℂ)) (hu : MemSobolev (r - 2) 2 u),
      ∃ hbu : MemSobolev (r - 2) 2 (TemperedDistribution.smulLeftCLM ℂ ((∂_{eVec i} b : 𝓢(Rn d, ℂ)) : Rn d → ℂ) u),
        sobolevNorm (r - 2) hbu ≤ C * sobolevNorm (r - 2) hu :=
    fun i ↦ schwartz_mul_sobolev_bound (r - 2) (∂_{eVec i} b)
  have hdb2 : ∀ i : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : 𝓢'(Rn d, ℂ)) (hu : MemSobolev (r - 2) 2 u),
      ∃ hbu : MemSobolev (r - 2) 2 (TemperedDistribution.smulLeftCLM ℂ ((∂_{eVec i} (∂_{eVec i} b) : 𝓢(Rn d, ℂ)) : Rn d → ℂ) u),
        sobolevNorm (r - 2) hbu ≤ C * sobolevNorm (r - 2) hu :=
    fun i ↦ schwartz_mul_sobolev_bound (r - 2) (∂_{eVec i} (∂_{eVec i} b))
  choose C1 hC1 hmul1 using hdb1
  choose C2 hC2 hmul2 using hdb2
  let C_low : ℝ := C_low_r + ((2 * π) ^ 2)⁻¹ * ∑ i : Fin d, (2 * C1 i * (2 * π) + C2 i)
  have hClow : 0 ≤ C_low := by
    dsimp only [C_low]
    have : 0 ≤ ∑ i : Fin d, (2 * C1 i * (2 * π) + C2 i) :=
      Finset.sum_nonneg fun i _ ↦ by have := hC1 i; have := hC2 i; positivity
    positivity
  refine ⟨C_low, hClow, fun φ ↦ ?_⟩
  let φt : 𝓢(Rn d, ℂ) := SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : Rn d ↦ (jpWeight (-2) ξ : ℂ)) φ
  have hφt_dist : (φt : 𝓢'(Rn d, ℂ)) = besselPotential (Rn d) ℂ (-2) (φ : 𝓢'(Rn d, ℂ)) := by
    unfold besselPotential
    exact (TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
      (hasTemperateGrowth_jpWeight_complex (-2)) φ).symm
  have hbp2 : ∀ ψ : 𝓢(Rn d, ℂ),
      besselPotential (Rn d) ℂ 2 (ψ : 𝓢'(Rn d, ℂ)) =
        (ψ : 𝓢'(Rn d, ℂ)) - (((2 * π : ℂ) ^ 2)⁻¹) • ∑ i : Fin d, ∂_{eVec i} (∂_{eVec i} (ψ : 𝓢'(Rn d, ℂ))) := by
    intro ψ
    apply_fun (𝓕 : 𝓢'(Rn d, ℂ) → 𝓢'(Rn d, ℂ)) using
      (fun a b h ↦ by simpa using congrArg 𝓕⁻ h)
    rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply]
    conv_rhs =>
      rw [← FourierTransform.fourierCLM_apply (R := ℂ) (E := 𝓢'(Rn d, ℂ)), map_sub, map_smul, map_sum]
    simp only [FourierTransform.fourierCLM_apply]
    have hterm : ∀ i : Fin d,
        𝓕 (∂_{eVec i} (∂_{eVec i} (ψ : 𝓢'(Rn d, ℂ)))) =
          TemperedDistribution.smulLeftCLM ℂ
            (fun ξ : Rn d ↦ -(((2 * π) ^ 2 : ℝ) : ℂ) * ((ξ i : ℂ) ^ 2)) (𝓕 (ψ : 𝓢'(Rn d, ℂ))) := by
      intro i
      have hL := fourier_distListDeriv [i, i] (ψ : 𝓢'(Rn d, ℂ))
      simp only [distListDeriv_cons, distListDeriv_nil, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one] at hL
      rw [hL]
      congr 2; funext ξ
      push_cast; ring_nf; simp [Complex.I_sq]
    simp_rw [hterm]
    have htg_i : ∀ i : Fin d, (fun ξ : Rn d ↦ -(((2 * π) ^ 2 : ℝ) : ℂ) * ((ξ i : ℂ) ^ 2)).HasTemperateGrowth := by
      intro i
      have h1 : (fun ξ : Rn d ↦ ((inner ℝ ξ (eVec i) : ℝ) : ℂ)).HasTemperateGrowth :=
        Complex.ofRealCLM.hasTemperateGrowth.comp ((innerSL ℝ).flip (eVec i)).hasTemperateGrowth
      have h2 := (Function.HasTemperateGrowth.const (-(((2 * π) ^ 2 : ℝ) : ℂ))).mul (h1.mul h1)
      have heq : (fun ξ : Rn d ↦ -(((2 * π) ^ 2 : ℝ) : ℂ) * ((ξ i : ℂ) ^ 2)) =
          (fun _ : Rn d ↦ -(((2 * π) ^ 2 : ℝ) : ℂ)) *
            ((fun ξ : Rn d ↦ ((inner ℝ ξ (eVec i) : ℝ) : ℂ)) *
             (fun ξ : Rn d ↦ ((inner ℝ ξ (eVec i) : ℝ) : ℂ))) := by
        funext ξ; simp [Pi.mul_apply, inner_eVec, sq]
      rwa [heq]
    rw [← sum_apply, ← TemperedDistribution.smulLeftCLM_sum (fun i _ ↦ htg_i i)]
    have hsum_tg : (fun ξ : Rn d ↦ ∑ i : Fin d, -(((2 * π) ^ 2 : ℝ) : ℂ) * ((ξ i : ℂ) ^ 2)).HasTemperateGrowth :=
      Function.HasTemperateGrowth.sum fun i _ ↦ htg_i i
    rw [← smul_apply,
      ← TemperedDistribution.smulLeftCLM_smul (F := ℂ) hsum_tg (((2 * π : ℂ) ^ 2)⁻¹)]
    have h1_tg : (fun _ : Rn d ↦ (1 : ℂ)).HasTemperateGrowth := Function.HasTemperateGrowth.const 1
    have hsub_tg : ((((2 * π : ℂ) ^ 2)⁻¹) • fun ξ : Rn d ↦ ∑ i : Fin d, -(((2 * π) ^ 2 : ℝ) : ℂ) * ((ξ i : ℂ) ^ 2)).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const _).mul hsum_tg
    have hid : 𝓕 (ψ : 𝓢'(Rn d, ℂ)) = TemperedDistribution.smulLeftCLM ℂ (fun _ : Rn d ↦ (1 : ℂ)) (𝓕 (ψ : 𝓢'(Rn d, ℂ))) := by
      simp
    conv_rhs => arg 1; rw [hid]
    rw [← sub_apply, ← TemperedDistribution.smulLeftCLM_sub h1_tg hsub_tg]
    congr 2; funext ξ
    have hpi : ((2 * π : ℂ) ^ 2) ≠ 0 := by
      have : (2 * π : ℝ) ≠ 0 := by positivity
      exact pow_ne_zero 2 (by exact_mod_cast this)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hnorm : ((‖ξ‖ : ℂ) ^ 2) = ∑ i : Fin d, (ξ i : ℂ) ^ 2 := by
      have hreal : ‖ξ‖ ^ 2 = ∑ i : Fin d, (ξ i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
      exact_mod_cast hreal
    have hpow : ((1 + ‖ξ‖ ^ 2) ^ (2 / 2 : ℝ) : ℝ) = 1 + ‖ξ‖ ^ 2 := by norm_num
    rw [hpow]
    push_cast
    rw [hnorm, ← Finset.mul_sum]
    field_simp [hpi]
    ring
  have hφ_eq : (φ : 𝓢'(Rn d, ℂ)) =
      (φt : 𝓢'(Rn d, ℂ)) - (((2 * π : ℂ) ^ 2)⁻¹) • ∑ i : Fin d, ∂_{eVec i} (∂_{eVec i} (φt : 𝓢'(Rn d, ℂ))) := by
    rw [← hbp2 φt, hφt_dist, besselPotential_besselPotential_apply]
    simp
  have hdecomp : ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ : 𝓢(Rn d, ℂ)) : 𝓢'(Rn d, ℂ)) =
      besselPotential (Rn d) ℂ 2 ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φt : 𝓢(Rn d, ℂ)) : 𝓢'(Rn d, ℂ)) +
      (((2 * π : ℂ) ^ 2)⁻¹) • ∑ i : Fin d,
        ((2 : ℂ) • TemperedDistribution.smulLeftCLM ℂ ((∂_{eVec i} b : 𝓢(Rn d, ℂ)) : Rn d → ℂ) (∂_{eVec i} (φt : 𝓢'(Rn d, ℂ))) +
         TemperedDistribution.smulLeftCLM ℂ ((∂_{eVec i} (∂_{eVec i} b) : 𝓢(Rn d, ℂ)) : Rn d → ℂ) (φt : 𝓢'(Rn d, ℂ))) := by
    have hsm : ∀ ψ : 𝓢(Rn d, ℂ),
        ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) ψ : 𝓢(Rn d, ℂ)) : 𝓢'(Rn d, ℂ)) =
          TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ) (ψ : 𝓢'(Rn d, ℂ)) := by
      intro ψ; ext η
      simp only [TemperedDistribution.smulLeftCLM_apply_apply, SchwartzMap.coe_apply]
      congr 1; ext x; simp [SchwartzMap.smulLeftCLM_apply_apply b.hasTemperateGrowth]; ring
    rw [hsm φ, hφ_eq, hbp2 (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φt), hsm φt,
      map_sub, map_smul, map_sum]
    have h2deriv : ∀ i : Fin d,
        ∂_{eVec i} (∂_{eVec i} (TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ) (φt : 𝓢'(Rn d, ℂ)))) =
          TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ) (∂_{eVec i} (∂_{eVec i} (φt : 𝓢'(Rn d, ℂ)))) +
          ((2 : ℂ) • TemperedDistribution.smulLeftCLM ℂ ((∂_{eVec i} b : 𝓢(Rn d, ℂ)) : Rn d → ℂ) (∂_{eVec i} (φt : 𝓢'(Rn d, ℂ))) +
           TemperedDistribution.smulLeftCLM ℂ ((∂_{eVec i} (∂_{eVec i} b) : 𝓢(Rn d, ℂ)) : Rn d → ℂ) (φt : 𝓢'(Rn d, ℂ))) := by
      intro i
      rw [lineDeriv_smul_dist, LineDeriv.lineDerivOp_add, lineDeriv_smul_dist, lineDeriv_smul_dist]
      module
    simp_rw [h2deriv, Finset.sum_add_distrib, smul_add]
    abel
  have hmain_mem : MemSobolev (r - 2) 2
      (besselPotential (Rn d) ℂ 2 ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φt : 𝓢(Rn d, ℂ)) : 𝓢'(Rn d, ℂ))) := by
    rw [memSobolev_besselPotential_iff]
    exact SchwartzMap.memSobolev _
  have hφt_r : sobolevNorm r (φt.memSobolev (s := r) (p := 2)) =
      sobolevNorm (r - 2) (φ.memSobolev (s := r - 2) (p := 2)) := by
    have hmem2 : MemSobolev (-2 + r) 2 (φ : 𝓢'(Rn d, ℂ)) := φ.memSobolev (s := -2 + r) (p := 2)
    have hbp := sobolevNorm_besselPotential (-2) r hmem2
    rw [sobolevNorm_congr r hφt_dist (φt.memSobolev (s := r) (p := 2))
      (memSobolev_besselPotential_iff.mpr hmem2), hbp]
    unfold sobolevNorm; congr 1; apply sobolevLp_eq_of_eq
    convert sobolevLp_spec (r - 2) (φ.memSobolev (s := r - 2) (p := 2)) using 2; ring
  have hφt_r1 : sobolevNorm (r - 1) (φt.memSobolev (s := r - 1) (p := 2)) =
      sobolevNorm (r - 3) (φ.memSobolev (s := r - 3) (p := 2)) := by
    have hmem3 : MemSobolev (-2 + (r - 1)) 2 (φ : 𝓢'(Rn d, ℂ)) := φ.memSobolev (s := -2 + (r - 1)) (p := 2)
    have hbp := sobolevNorm_besselPotential (-2) (r - 1) hmem3
    rw [sobolevNorm_congr (r - 1) hφt_dist (φt.memSobolev (s := r - 1) (p := 2))
      (memSobolev_besselPotential_iff.mpr hmem3), hbp]
    unfold sobolevNorm; congr 1; apply sobolevLp_eq_of_eq
    convert sobolevLp_spec (r - 3) (φ.memSobolev (s := r - 3) (p := 2)) using 2; ring
  have hmain_norm : sobolevNorm (r - 2) hmain_mem ≤
      C_top * M * sobolevNorm (r - 2) (φ.memSobolev (s := r - 2) (p := 2)) +
      C_low_r * sobolevNorm (r - 3) (φ.memSobolev (s := r - 3) (p := 2)) := by
    have h1 : sobolevNorm (r - 2) hmain_mem =
        sobolevNorm r ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φt).memSobolev (s := r) (p := 2)) := by
      have hmem2 : MemSobolev (2 + (r - 2)) 2
          ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φt : 𝓢(Rn d, ℂ)) : 𝓢'(Rn d, ℂ)) :=
        (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φt).memSobolev (s := 2 + (r - 2)) (p := 2)
      have hbp := sobolevNorm_besselPotential 2 (r - 2) hmem2
      rw [sobolevNorm_congr (r - 2) rfl hmain_mem (memSobolev_besselPotential_iff.mpr hmem2), hbp]
      unfold sobolevNorm; congr 1; apply sobolevLp_eq_of_eq
      convert sobolevLp_spec r ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φt).memSobolev (s := r) (p := 2)) using 2
      ring
    rw [h1, ← hφt_r, ← hφt_r1]
    exact hbd_r φt
  have hrem_i : ∀ i : Fin d,
      ∃ hi : MemSobolev (r - 2) 2
        ((2 : ℂ) • TemperedDistribution.smulLeftCLM ℂ ((∂_{eVec i} b : 𝓢(Rn d, ℂ)) : Rn d → ℂ) (∂_{eVec i} (φt : 𝓢'(Rn d, ℂ))) +
         TemperedDistribution.smulLeftCLM ℂ ((∂_{eVec i} (∂_{eVec i} b) : 𝓢(Rn d, ℂ)) : Rn d → ℂ) (φt : 𝓢'(Rn d, ℂ))),
      sobolevNorm (r - 2) hi ≤ (2 * C1 i * (2 * π) + C2 i) * sobolevNorm (r - 3) (φ.memSobolev (s := r - 3) (p := 2)) := by
    intro i
    have hd_mem : MemSobolev (r - 2) 2 (∂_{eVec i} (φt : 𝓢'(Rn d, ℂ))) := by
      have := (φt.memSobolev (s := r - 1) (p := 2)).lineDerivOp (m := eVec i)
      rwa [show r - 1 - 1 = r - 2 by ring] at this
    obtain ⟨h1, h1_le⟩ := hmul1 i _ hd_mem
    obtain ⟨h2, h2_le⟩ := hmul2 i (φt : 𝓢'(Rn d, ℂ)) (φt.memSobolev (s := r - 2) (p := 2))
    refine ⟨(h1.smul 2).add h2, ?_⟩
    have hd_le : sobolevNorm (r - 2) hd_mem ≤ (2 * π) * sobolevNorm (r - 1) (φt.memSobolev (s := r - 1) (p := 2)) := by
      have hld := sobolevNorm_lineDeriv_le i (φt.memSobolev (s := r - 1) (p := 2))
      have heq : sobolevNorm (r - 2) hd_mem =
          sobolevNorm (r - 1 - 1) ((φt.memSobolev (s := r - 1) (p := 2)).lineDerivOp (m := eVec i)) := by
        unfold sobolevNorm; congr 1; apply sobolevLp_eq_of_eq
        convert sobolevLp_spec (r - 1 - 1) ((φt.memSobolev (s := r - 1) (p := 2)).lineDerivOp (m := eVec i)) using 2
        ring
      rw [heq]; exact hld
    have hφt_mono : sobolevNorm (r - 2) (φt.memSobolev (s := r - 2) (p := 2)) ≤
        sobolevNorm (r - 1) (φt.memSobolev (s := r - 1) (p := 2)) := by
      rw [sobolevNorm_congr (r - 2) rfl _ ((φt.memSobolev (s := r - 1) (p := 2)).mono (by linarith))]
      exact sobolevNorm_mono (by linarith) (φt.memSobolev (s := r - 1) (p := 2))
    calc sobolevNorm (r - 2) ((h1.smul 2).add h2)
        ≤ sobolevNorm (r - 2) (h1.smul 2) + sobolevNorm (r - 2) h2 := sobolevNorm_add_le _ (h1.smul 2) h2
      _ = 2 * sobolevNorm (r - 2) h1 + sobolevNorm (r - 2) h2 := by
          rw [sobolevNorm_smul (r - 2) 2 h1]; norm_num
      _ ≤ 2 * (C1 i * sobolevNorm (r - 2) hd_mem) + C2 i * sobolevNorm (r - 2) (φt.memSobolev (s := r - 2) (p := 2)) := by
          gcongr
      _ ≤ 2 * (C1 i * ((2 * π) * sobolevNorm (r - 1) (φt.memSobolev (s := r - 1) (p := 2)))) +
          C2 i * sobolevNorm (r - 1) (φt.memSobolev (s := r - 1) (p := 2)) := by
          have := hC1 i; have := hC2 i; gcongr
      _ = (2 * C1 i * (2 * π) + C2 i) * sobolevNorm (r - 3) (φ.memSobolev (s := r - 3) (p := 2)) := by
          rw [hφt_r1]; ring
  choose hri hri_le using hrem_i
  let remTerm : Fin d → 𝓢'(Rn d, ℂ) := fun i ↦
    (2 : ℂ) • TemperedDistribution.smulLeftCLM ℂ ((∂_{eVec i} b : 𝓢(Rn d, ℂ)) : Rn d → ℂ) (∂_{eVec i} (φt : 𝓢'(Rn d, ℂ))) +
    TemperedDistribution.smulLeftCLM ℂ ((∂_{eVec i} (∂_{eVec i} b) : 𝓢(Rn d, ℂ)) : Rn d → ℂ) (φt : 𝓢'(Rn d, ℂ))
  have hsum_mem : ∀ s : Finset (Fin d),
      ∃ hs : MemSobolev (r - 2) 2 (∑ i ∈ s, remTerm i),
      sobolevNorm (r - 2) hs ≤ ∑ i ∈ s, sobolevNorm (r - 2) (hri i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : MemSobolev (r - 2) 2 (∑ i ∈ (∅ : Finset (Fin d)), remTerm i) := by
        rw [Finset.sum_empty]; simp
      refine ⟨h0, ?_⟩
      conv_rhs => rw [Finset.sum_empty]
      rw [sobolevNorm_congr (r - 2) Finset.sum_empty h0 (by simp : MemSobolev (r - 2) 2 (0 : 𝓢'(Rn d, ℂ))),
        sobolevNorm_zero]
    | insert a s ha ih =>
      obtain ⟨hs, hs_le⟩ := ih
      have hins : MemSobolev (r - 2) 2 (∑ i ∈ insert a s, remTerm i) := by
        rw [Finset.sum_insert ha]; exact (hri a).add hs
      refine ⟨hins, ?_⟩
      conv_rhs => rw [Finset.sum_insert ha]
      calc sobolevNorm (r - 2) hins
          = sobolevNorm (r - 2) ((hri a).add hs) := sobolevNorm_congr _ (Finset.sum_insert ha) _ _
        _ ≤ sobolevNorm (r - 2) (hri a) + sobolevNorm (r - 2) hs := sobolevNorm_add_le _ _ _
        _ ≤ sobolevNorm (r - 2) (hri a) + ∑ i ∈ s, sobolevNorm (r - 2) (hri i) := by linarith
  obtain ⟨hsum, hsum_le⟩ := hsum_mem Finset.univ
  have htot : sobolevNorm (r - 2) ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ).memSobolev (s := r - 2) (p := 2)) ≤
      sobolevNorm (r - 2) hmain_mem +
      ‖(((2 * π : ℂ) ^ 2)⁻¹)‖ * sobolevNorm (r - 2) hsum := by
    rw [sobolevNorm_congr (r - 2) hdecomp _ (hmain_mem.add (hsum.smul (((2 * π : ℂ) ^ 2)⁻¹)))]
    calc sobolevNorm (r - 2) (hmain_mem.add (hsum.smul (((2 * π : ℂ) ^ 2)⁻¹)))
        ≤ sobolevNorm (r - 2) hmain_mem + sobolevNorm (r - 2) (hsum.smul (((2 * π : ℂ) ^ 2)⁻¹)) :=
          sobolevNorm_add_le _ _ _
      _ = sobolevNorm (r - 2) hmain_mem + ‖(((2 * π : ℂ) ^ 2)⁻¹)‖ * sobolevNorm (r - 2) hsum := by
          rw [sobolevNorm_smul]
  have hnorm_inv : ‖(((2 * π : ℂ) ^ 2)⁻¹)‖ = ((2 * π) ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [hnorm_inv] at htot
  have hsum_le' : sobolevNorm (r - 2) hsum ≤
      (∑ i : Fin d, (2 * C1 i * (2 * π) + C2 i)) * sobolevNorm (r - 3) (φ.memSobolev (s := r - 3) (p := 2)) := by
    calc sobolevNorm (r - 2) hsum
        ≤ ∑ i : Fin d, sobolevNorm (r - 2) (hri i) := hsum_le
      _ ≤ ∑ i : Fin d, (2 * C1 i * (2 * π) + C2 i) * sobolevNorm (r - 3) (φ.memSobolev (s := r - 3) (p := 2)) :=
          Finset.sum_le_sum fun i _ ↦ hri_le i
      _ = (∑ i : Fin d, (2 * C1 i * (2 * π) + C2 i)) * sobolevNorm (r - 3) (φ.memSobolev (s := r - 3) (p := 2)) := by
          rw [← Finset.sum_mul]
  have hmul_sum := mul_le_mul_of_nonneg_left hsum_le' (show (0 : ℝ) ≤ ((2 * π) ^ 2)⁻¹ by positivity)
  dsimp only [C_low]
  linarith

/-- Bound 2 for ALL integer orders r : Z and ALL u in H^r. -/
lemma small_coeff_mul_int {d : ℕ} (r : ℤ) :
    ∃ C_top : ℝ, 0 ≤ C_top ∧ ∀ (b : 𝓢(Rn d, ℂ)) (M : ℝ), (∀ x, ‖b x‖ ≤ M) → 0 ≤ M →
      ∃ C_low : ℝ, 0 ≤ C_low ∧ ∀ (u : 𝓢'(Rn d, ℂ)) (hu : MemSobolev (r : ℝ) 2 u),
        ∃ hbu : MemSobolev (r : ℝ) 2 (TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ) u),
          sobolevNorm (r : ℝ) hbu ≤
            C_top * M * sobolevNorm (r : ℝ) hu +
            C_low * sobolevNorm ((r : ℝ) - 1) (hu.mono (by linarith)) := by
  have hschwartz : ∃ C_top : ℝ, 0 ≤ C_top ∧ ∀ (b : 𝓢(Rn d, ℂ)) (M : ℝ), (∀ x, ‖b x‖ ≤ M) → 0 ≤ M →
      ∃ C_low : ℝ, 0 ≤ C_low ∧ ∀ φ : 𝓢(Rn d, ℂ),
        sobolevNorm (r : ℝ) ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ).memSobolev (s := (r : ℝ)) (p := 2)) ≤
          C_top * M * sobolevNorm (r : ℝ) (φ.memSobolev (s := (r : ℝ)) (p := 2)) +
          C_low * sobolevNorm ((r : ℝ) - 1) (φ.memSobolev (s := (r : ℝ) - 1) (p := 2)) := by
    rcases Int.eq_nat_or_neg r with ⟨n, rfl | rfl⟩
    · simpa using small_coeff_mul_nat_schwartz (d := d) n
    · have hdown : ∀ (q : ℕ),
          ∃ C_top : ℝ, 0 ≤ C_top ∧
            (∀ (b : 𝓢(Rn d, ℂ)) (M : ℝ), (∀ x, ‖b x‖ ≤ M) → 0 ≤ M →
              ∃ C_low : ℝ, 0 ≤ C_low ∧ ∀ φ : 𝓢(Rn d, ℂ),
                sobolevNorm (-(2 * q : ℝ)) ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ).memSobolev (s := -(2 * q : ℝ)) (p := 2)) ≤
                  C_top * M * sobolevNorm (-(2 * q : ℝ)) (φ.memSobolev (s := -(2 * q : ℝ)) (p := 2)) +
                  C_low * sobolevNorm (-(2 * q : ℝ) - 1) (φ.memSobolev (s := -(2 * q : ℝ) - 1) (p := 2))) ∧
            (∀ (b : 𝓢(Rn d, ℂ)) (M : ℝ), (∀ x, ‖b x‖ ≤ M) → 0 ≤ M →
              ∃ C_low : ℝ, 0 ≤ C_low ∧ ∀ φ : 𝓢(Rn d, ℂ),
                sobolevNorm (1 - (2 * q : ℝ)) ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ).memSobolev (s := 1 - (2 * q : ℝ)) (p := 2)) ≤
                  C_top * M * sobolevNorm (1 - (2 * q : ℝ)) (φ.memSobolev (s := 1 - (2 * q : ℝ)) (p := 2)) +
                  C_low * sobolevNorm (1 - (2 * q : ℝ) - 1) (φ.memSobolev (s := 1 - (2 * q : ℝ) - 1) (p := 2))) := by
        intro q
        induction q with
        | zero =>
          obtain ⟨C0, hC0, h0⟩ := small_coeff_mul_nat_schwartz (d := d) 0
          obtain ⟨C1, hC1, h1⟩ := small_coeff_mul_nat_schwartz (d := d) 1
          refine ⟨max C0 C1, le_max_of_le_left hC0, ?_, ?_⟩
          · intro b M hM hM0
            obtain ⟨C_low, hClow, hb⟩ := h0 b M hM hM0
            refine ⟨C_low, hClow, fun φ ↦ ?_⟩
            have hle := hb φ
            simp only [Nat.cast_zero, mul_zero, neg_zero] at hle ⊢
            have : C0 * M * sobolevNorm 0 (φ.memSobolev (s := 0) (p := 2)) ≤
                max C0 C1 * M * sobolevNorm 0 (φ.memSobolev (s := 0) (p := 2)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C0 C1) hM0)
                (sobolevNorm_nonneg 0 _)
            linarith
          · intro b M hM hM0
            obtain ⟨C_low, hClow, hb⟩ := h1 b M hM hM0
            refine ⟨C_low, hClow, fun φ ↦ ?_⟩
            have hle := hb φ
            simp only [Nat.cast_one, Nat.cast_zero, mul_zero, sub_zero] at hle ⊢
            have : C1 * M * sobolevNorm 1 (φ.memSobolev (s := 1) (p := 2)) ≤
                max C0 C1 * M * sobolevNorm 1 (φ.memSobolev (s := 1) (p := 2)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C0 C1) hM0)
                (sobolevNorm_nonneg 1 _)
            linarith
        | succ q ihq =>
          obtain ⟨C_top, hCtop, h_even, h_odd⟩ := ihq
          refine ⟨C_top, hCtop, ?_, ?_⟩
          · have h2 := small_coeff_mul_step_down_two hCtop h_even
            convert h2 using 5; push_cast; ring
          · have h2 := small_coeff_mul_step_down_two hCtop h_odd
            convert h2 using 5; push_cast; ring
      obtain ⟨C_top, hCtop, h_even, h_odd⟩ := hdown ((n + 1) / 2)
      refine ⟨C_top, hCtop, ?_⟩
      by_cases hn : n % 2 = 0
      · have hq_nat : 2 * ((n + 1) / 2) = n := by omega
        have hq : (n : ℝ) = 2 * (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hq_nat.symm
        simpa [hq] using h_even
      · have hq_nat : 2 * ((n + 1) / 2) = n + 1 := by omega
        have hq' : (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hq_nat
        have hq : -(n : ℝ) = 1 - 2 * (((n + 1) / 2 : ℕ) : ℝ) := by linarith
        simpa [hq] using h_odd
  obtain ⟨C_top, hCtop, hsch⟩ := hschwartz
  refine ⟨C_top, hCtop, fun b M hM hM0 ↦ ?_⟩
  obtain ⟨C_low, hClow, hbd⟩ := hsch b M hM hM0
  refine ⟨C_low, hClow, fun u hu ↦ ?_⟩
  refine extend_sobolev_bound_from_schwartz
    (TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ)) (by linarith)
    (mul_nonneg hCtop hM0) hClow (fun φ ↦ ?_) hu
  have hsm : TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ) (φ : 𝓢'(Rn d, ℂ)) =
      ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ : 𝓢(Rn d, ℂ)) : 𝓢'(Rn d, ℂ)) := by
    ext η; simp only [TemperedDistribution.smulLeftCLM_apply_apply, SchwartzMap.coe_apply]
    congr 1; ext x; simp [SchwartzMap.smulLeftCLM_apply_apply b.hasTemperateGrowth]; ring
  have hmem : MemSobolev (r : ℝ) 2 (TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ) (φ : 𝓢'(Rn d, ℂ))) := by
    rw [hsm]; exact SchwartzMap.memSobolev _
  refine ⟨hmem, ?_⟩
  rw [sobolevNorm_congr (r : ℝ) hsm hmem _]
  exact hbd φ

/-! ### Bound 3: Bessel mollifier M_eps and its uniform commutator bound -/

noncomputable def mollifierSymbol {d : ℕ} (ε : ℝ) (ξ : Rn d) : ℂ :=
  ((1 + ε ^ 2 * ‖ξ‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ)

lemma hasTemperateGrowth_mollifierSymbol {d : ℕ} (ε : ℝ) :
    (mollifierSymbol (d := d) ε).HasTemperateGrowth := by
  have h1 : (fun x : Rn d ↦ (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))).HasTemperateGrowth := by fun_prop
  have h2 : (fun ξ : Rn d ↦ ε • ξ).HasTemperateGrowth :=
    (ε • ContinuousLinearMap.id ℝ (Rn d)).hasTemperateGrowth
  have h3 := Complex.ofRealCLM.hasTemperateGrowth.comp (h1.comp h2)
  have heq : (⇑Complex.ofRealCLM ∘ (fun x : Rn d ↦ (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) ∘ fun ξ : Rn d ↦ ε • ξ) =
      mollifierSymbol ε := by
    funext ξ
    simp [mollifierSymbol, norm_smul, mul_pow, sq_abs]
  rwa [heq] at h3

noncomputable def mollifierCLM {d : ℕ} (ε : ℝ) : 𝓢'(Rn d, ℂ) →L[ℂ] 𝓢'(Rn d, ℂ) :=
  TemperedDistribution.fourierMultiplierCLM ℂ (mollifierSymbol ε)

lemma norm_mollifierSymbol_le_one {d : ℕ} (ε : ℝ) (ξ : Rn d) :
    ‖mollifierSymbol ε ξ‖ ≤ 1 := by
  unfold mollifierSymbol
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ε, sq_nonneg ‖ξ‖]) (by norm_num)

lemma mollifierSymbol_sub_bound {d : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (ξ η : Rn d) :
    ‖mollifierSymbol ε ξ - mollifierSymbol ε η‖ ≤
      √2 * (1 + ‖ξ - η‖ ^ 2) * jpWeight (-1) η := by
  let g : ℝ → ℝ := fun t ↦ (1 + ε ^ 2 * ‖η + t • (ξ - η)‖ ^ 2) ^ (-(1 / 2 : ℝ))
  let g' : ℝ → ℝ := fun t ↦
    -(ε ^ 2 * inner ℝ (η + t • (ξ - η)) (ξ - η)) *
      (1 + ε ^ 2 * ‖η + t • (ξ - η)‖ ^ 2) ^ (-(3 / 2 : ℝ))
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    let ζ : ℝ → Rn d := fun s ↦ η + s • (ξ - η)
    have hζ : HasDerivAt ζ (ξ - η) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ η + s • (ξ - η)) ((1 : ℝ) • (ξ - η)) t :=
        ((hasDerivAt_id t).smul_const (ξ - η)).const_add η
      simpa only [one_smul] using h1
    have hnorm : HasDerivAt (fun s : ℝ ↦ ‖ζ s‖ ^ 2) (2 * inner ℝ (ζ t) (ξ - η)) t := by
      have hsq : (fun s : ℝ ↦ ‖ζ s‖ ^ 2) = fun s ↦ inner ℝ (ζ s) (ζ s) := by
        ext s; exact (real_inner_self_eq_norm_sq (ζ s)).symm
      rw [hsq]
      have h := hζ.inner ℝ hζ
      simpa [real_inner_comm (ξ - η) (ζ t), two_mul] using h
    have hinner : HasDerivAt (fun s : ℝ ↦ 1 + ε ^ 2 * ‖ζ s‖ ^ 2)
        (ε ^ 2 * (2 * inner ℝ (ζ t) (ξ - η))) t := by
      simpa using (hnorm.const_mul (ε ^ 2)).const_add 1
    have hpos : 0 < 1 + ε ^ 2 * ‖ζ t‖ ^ 2 := by positivity
    have hrpow := hinner.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')
    convert hrpow using 1
    dsimp only [g', ζ]
    have h32 : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [h32]; ring
  let B : ℝ := √2 * (1 + ‖ξ - η‖ ^ 2) * jpWeight (-1) η
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ B := by
    intro t ht
    set ζ := η + t • (ξ - η)
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have hkey_sq : (1 + ‖ζ‖ ^ 2) * (ε ^ 2 * ‖ζ‖) ^ 2 ≤ (1 + ε ^ 2 * ‖ζ‖ ^ 2) ^ 3 := by
      have h1 : ε ^ 4 * ‖ζ‖ ^ 2 ≤ ε ^ 2 * ‖ζ‖ ^ 2 := by
        nlinarith [sq_nonneg (ε * ‖ζ‖), hε2]
      have h2 : ε ^ 4 * ‖ζ‖ ^ 4 = (ε ^ 2 * ‖ζ‖ ^ 2) ^ 2 := by ring
      nlinarith [sq_nonneg (ε ^ 2 * ‖ζ‖ ^ 2), sq_nonneg ‖ζ‖]
    have hgrad : ε ^ 2 * ‖ζ‖ * (1 + ε ^ 2 * ‖ζ‖ ^ 2) ^ (-(3 / 2 : ℝ)) ≤ jpWeight (-1) ζ := by
      have hpos1 : 0 < 1 + ε ^ 2 * ‖ζ‖ ^ 2 := by positivity
      have hpos2 : 0 < 1 + ‖ζ‖ ^ 2 := by positivity
      have hsq_le : (ε ^ 2 * ‖ζ‖ * (1 + ε ^ 2 * ‖ζ‖ ^ 2) ^ (-(3 / 2 : ℝ))) ^ 2 ≤
          (jpWeight (-1) ζ) ^ 2 := by
        unfold jpWeight
        rw [mul_pow, ← Real.rpow_natCast ((1 + ε ^ 2 * ‖ζ‖ ^ 2) ^ _),
          ← Real.rpow_mul hpos1.le, ← Real.rpow_natCast ((1 + ‖ζ‖ ^ 2) ^ _),
          ← Real.rpow_mul hpos2.le]
        have h1 : -(3 / 2 : ℝ) * (2 : ℕ) = -3 := by norm_num
        have h2 : (-1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
        rw [h1, h2, Real.rpow_neg hpos1.le, Real.rpow_neg hpos2.le,
          Real.rpow_one, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast,
          mul_inv_le_iff₀ (by positivity)]
        rw [inv_mul_eq_div, le_div_iff₀ hpos2]
        nlinarith [hkey_sq]
      exact le_of_sq_le_sq hsq_le (jpWeight_pos (-1) ζ).le
    have hpeetre : jpWeight (-1) ζ ≤ √2 * jpWeight 1 (ξ - η) * jpWeight (-1) η := by
      have hp := peetre_ineq (-1) ζ η
      have hsub : ζ - η = t • (ξ - η) := by simp [ζ]
      rw [hsub, abs_neg, abs_one] at hp
      have hnorm_t : ‖t • (ξ - η)‖ ≤ ‖ξ - η‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have hjp_le : jpWeight 1 (t • (ξ - η)) ≤ jpWeight 1 (ξ - η) := by
        unfold jpWeight
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        nlinarith [norm_nonneg (t • (ξ - η)), norm_nonneg (ξ - η)]
      have h2eq : (2 : ℝ) ^ (1 / 2 : ℝ) = √2 := (Real.sqrt_eq_rpow 2).symm
      rw [h2eq] at hp
      calc jpWeight (-1) ζ
          ≤ √2 * jpWeight 1 (t • (ξ - η)) * jpWeight (-1) η := hp
        _ ≤ √2 * jpWeight 1 (ξ - η) * jpWeight (-1) η :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hjp_le (Real.sqrt_nonneg 2)) (jpWeight_pos (-1) η).le
    have hcs : |inner ℝ ζ (ξ - η)| ≤ ‖ζ‖ * ‖ξ - η‖ := abs_real_inner_le_norm ζ (ξ - η)
    have hnorm_le : ‖ξ - η‖ * jpWeight 1 (ξ - η) ≤ 1 + ‖ξ - η‖ ^ 2 := by
      have h1 : ‖ξ - η‖ ≤ jpWeight 1 (ξ - η) := by
        unfold jpWeight; rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by linarith)
      calc ‖ξ - η‖ * jpWeight 1 (ξ - η)
          ≤ jpWeight 1 (ξ - η) * jpWeight 1 (ξ - η) :=
            mul_le_mul_of_nonneg_right h1 (jpWeight_pos 1 _).le
        _ = 1 + ‖ξ - η‖ ^ 2 := by
            unfold jpWeight; rw [← Real.rpow_add (by positivity)]; norm_num
    rw [Real.norm_eq_abs]
    dsimp only [g', B]
    rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ε),
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    calc ε ^ 2 * |inner ℝ ζ (ξ - η)| * (1 + ε ^ 2 * ‖ζ‖ ^ 2) ^ (-(3 / 2 : ℝ))
        ≤ ε ^ 2 * (‖ζ‖ * ‖ξ - η‖) * (1 + ε ^ 2 * ‖ζ‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by gcongr
      _ = ‖ξ - η‖ * (ε ^ 2 * ‖ζ‖ * (1 + ε ^ 2 * ‖ζ‖ ^ 2) ^ (-(3 / 2 : ℝ))) := by ring
      _ ≤ ‖ξ - η‖ * jpWeight (-1) ζ := by gcongr
      _ ≤ ‖ξ - η‖ * (√2 * jpWeight 1 (ξ - η) * jpWeight (-1) η) := by gcongr
      _ = √2 * (‖ξ - η‖ * jpWeight 1 (ξ - η)) * jpWeight (-1) η := by ring
      _ ≤ √2 * (1 + ‖ξ - η‖ ^ 2) * jpWeight (-1) η :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg 2)) (jpWeight_pos (-1) η).le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hderiv t).hasDerivWithinAt) hbound (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hgx : g 1 = (1 + ε ^ 2 * ‖ξ‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by simp [g]
  have hgy : g 0 = (1 + ε ^ 2 * ‖η‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by simp [g]
  have hnorm_eq : ‖mollifierSymbol ε ξ - mollifierSymbol ε η‖ = ‖g 1 - g 0‖ := by
    unfold mollifierSymbol
    rw [← Complex.ofReal_sub, Complex.norm_real, hgx, hgy]
  rw [hnorm_eq]
  simpa using hmvt

/-- Bound 3: Uniform commutator bound for [M_eps, b] from H^(r-1) to H^r, independent of eps in (0, 1]. -/
lemma mollifier_commutator_bound {d : ℕ} (r : ℝ) (b : 𝓢(Rn d, ℂ)) :
    ∃ C_comm : ℝ, 0 ≤ C_comm ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ (w : 𝓢'(Rn d, ℂ)) (hw : MemSobolev (r - 1) 2 w),
        ∃ hcomm : MemSobolev r 2
          (mollifierCLM ε (TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ) w) -
           TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ) (mollifierCLM ε w)),
        sobolevNorm r hcomm ≤ C_comm * sobolevNorm (r - 1) hw := by
  let K : Rn d → ℝ := fun z ↦
    (2 : ℝ) ^ (|r| / 2) * √2 * jpWeight (|r| + 2) z * ‖𝓕 b z‖
  have hK_nn : ∀ z, 0 ≤ K z := fun z ↦
    mul_nonneg (mul_nonneg (by positivity) (jpWeight_pos _ _).le) (norm_nonneg _)
  have hK_cont : Continuous K :=
    (continuous_const.mul (continuous_jpWeight (|r| + 2))).mul (𝓕 b).continuous.norm
  have hK_int : Integrable K (volume : Measure (Rn d)) := by
    have := (integrable_jpWeight_mul_norm_schwartz (|r| + 2) (𝓕 b)).const_mul ((2 : ℝ) ^ (|r| / 2) * √2)
    refine this.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [K]; ring
  let C_comm : ℝ := ∫ z : Rn d, K z
  have hC : 0 ≤ C_comm := integral_nonneg hK_nn
  refine ⟨C_comm, hC, fun ε hε0 hε1 w hw ↦ ?_⟩
  let T : 𝓢'(Rn d, ℂ) →L[ℂ] 𝓢'(Rn d, ℂ) :=
    (mollifierCLM ε).comp (TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ)) -
    (TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ)).comp (mollifierCLM ε)
  have hSch : ∀ φ : 𝓢(Rn d, ℂ),
      ∃ hT : MemSobolev r 2 (T (φ : 𝓢'(Rn d, ℂ))),
        sobolevNorm r hT ≤
          C_comm * sobolevNorm (r - 1) (φ.memSobolev (s := r - 1) (p := 2)) +
          0 * sobolevNorm (r - 1) (φ.memSobolev (s := r - 1) (p := 2)) := by
    intro φ
    let ψ : 𝓢(Rn d, ℂ) :=
      SchwartzMap.fourierMultiplierCLM ℂ (mollifierSymbol ε)
        (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ) -
      SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ)
        (SchwartzMap.fourierMultiplierCLM ℂ (mollifierSymbol ε) φ)
    have hTφ : T (φ : 𝓢'(Rn d, ℂ)) = (ψ : 𝓢'(Rn d, ℂ)) := by
      have hsm : ∀ f : 𝓢(Rn d, ℂ),
          TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ) (f : 𝓢'(Rn d, ℂ)) =
            ((SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) f : 𝓢(Rn d, ℂ)) : 𝓢'(Rn d, ℂ)) := by
        intro f; ext η
        simp only [TemperedDistribution.smulLeftCLM_apply_apply, SchwartzMap.coe_apply]
        congr 1; ext x; simp [SchwartzMap.smulLeftCLM_apply_apply b.hasTemperateGrowth]; ring
      change mollifierCLM ε (TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ) (φ : 𝓢'(Rn d, ℂ))) -
        TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ) (mollifierCLM ε (φ : 𝓢'(Rn d, ℂ))) =
        (ψ : 𝓢'(Rn d, ℂ))
      unfold mollifierCLM
      rw [hsm φ, TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
          (hasTemperateGrowth_mollifierSymbol ε),
        TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
          (hasTemperateGrowth_mollifierSymbol ε),
        hsm, ← map_sub (SchwartzMap.toTemperedDistributionCLM (Rn d) ℂ volume)]
    have hmem : MemSobolev r 2 (T (φ : 𝓢'(Rn d, ℂ))) := by
      rw [hTφ]; exact SchwartzMap.memSobolev ψ
    refine ⟨hmem, ?_⟩
    rw [zero_mul, add_zero, sobolevNorm_congr r hTφ hmem (ψ.memSobolev (s := r) (p := 2))]
    have hmol_cont : Continuous (mollifierSymbol (d := d) ε) :=
      (hasTemperateGrowth_mollifierSymbol ε).1.continuous
    have hfourier_ψ : ∀ ξ : Rn d, 𝓕 ψ ξ =
        ∫ η : Rn d, (mollifierSymbol ε ξ - mollifierSymbol ε η) * 𝓕 b (ξ - η) * 𝓕 φ η := by
      intro ξ
      have h1 : 𝓕 (SchwartzMap.fourierMultiplierCLM ℂ (mollifierSymbol ε)
          (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ)) ξ =
          mollifierSymbol ε ξ * ∫ η : Rn d, 𝓕 b (ξ - η) * 𝓕 φ η := by
        rw [SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq,
          SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_mollifierSymbol ε),
          smul_eq_mul, fourier_schwartz_mul]
      have h2 : 𝓕 (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ)
          (SchwartzMap.fourierMultiplierCLM ℂ (mollifierSymbol ε) φ)) ξ =
          ∫ η : Rn d, 𝓕 b (ξ - η) * (mollifierSymbol ε η * 𝓕 φ η) := by
        rw [fourier_schwartz_mul]
        congr 1; ext η; congr 1
        rw [SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq,
          SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_mollifierSymbol ε), smul_eq_mul]
      have hint1 : Integrable (fun η : Rn d ↦ 𝓕 b (ξ - η) * 𝓕 φ η) (volume : Measure (Rn d)) := by
        obtain ⟨M, _, hM⟩ := (𝓕 b).decay 0 0
        refine ((𝓕 φ).integrable.norm.const_mul M).mono'
          (((𝓕 b).continuous.comp (continuous_const.sub continuous_id)).mul (𝓕 φ).continuous).aestronglyMeasurable
          (Eventually.of_forall fun η ↦ ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (by simpa using hM (ξ - η)) (norm_nonneg _)
      have hint2 : Integrable (fun η : Rn d ↦ 𝓕 b (ξ - η) * (mollifierSymbol ε η * 𝓕 φ η))
          (volume : Measure (Rn d)) := by
        refine hint1.norm.mono'
          (((𝓕 b).continuous.comp (continuous_const.sub continuous_id)).mul
            (hmol_cont.mul (𝓕 φ).continuous)).aestronglyMeasurable
          (Eventually.of_forall fun η ↦ ?_)
        rw [norm_mul, norm_mul, norm_mul]
        calc ‖𝓕 b (ξ - η)‖ * (‖mollifierSymbol ε η‖ * ‖𝓕 φ η‖)
            ≤ ‖𝓕 b (ξ - η)‖ * (1 * ‖𝓕 φ η‖) := by gcongr; exact norm_mollifierSymbol_le_one ε η
          _ = ‖𝓕 b (ξ - η)‖ * ‖𝓕 φ η‖ := by ring
      change (𝓕 (SchwartzMap.fourierMultiplierCLM ℂ (mollifierSymbol ε)
          (SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ) φ) -
        SchwartzMap.smulLeftCLM ℂ (b : Rn d → ℂ)
          (SchwartzMap.fourierMultiplierCLM ℂ (mollifierSymbol ε) φ)) : 𝓢(Rn d, ℂ)) ξ = _
      rw [← FourierTransform.fourierCLM_apply (R := ℂ) (E := 𝓢(Rn d, ℂ)), map_sub,
        FourierTransform.fourierCLM_apply, FourierTransform.fourierCLM_apply,
        sub_apply, h1, h2, ← integral_const_mul,
        ← integral_sub (hint1.const_mul (mollifierSymbol ε ξ)) hint2]
      congr 1; ext η; ring
    have hKh_int : ∀ ξ : Rn d,
        Integrable (fun η : Rn d ↦ K (ξ - η) * (jpWeight (r - 1) η * ‖𝓕 φ η‖))
          (volume : Measure (Rn d)) := by
      intro ξ
      obtain ⟨M, _, hM⟩ := (SchwartzMap.smulLeftCLM ℂ (fun η : Rn d ↦ (jpWeight (r - 1) η : ℂ)) (𝓕 φ)).decay 0 0
      have hM' : ∀ η : Rn d, jpWeight (r - 1) η * ‖𝓕 φ η‖ ≤ M := fun η ↦ by
        have := hM η
        simpa [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jpWeight_complex (r - 1)),
          Complex.norm_real, Real.norm_of_nonneg (jpWeight_pos (r - 1) η).le] using this
      have hcont_prod : Continuous (fun η : Rn d ↦ K (ξ - η) * (jpWeight (r - 1) η * ‖𝓕 φ η‖)) :=
        (hK_cont.comp (continuous_const.sub continuous_id)).mul
          ((continuous_jpWeight (r - 1)).mul (𝓕 φ).continuous.norm)
      refine ((hK_int.comp_sub_left ξ).mul_const M).mono' hcont_prod.aestronglyMeasurable
        (Eventually.of_forall fun η ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hK_nn _) (mul_nonneg (jpWeight_pos _ _).le (norm_nonneg _)))]
      exact mul_le_mul_of_nonneg_left (hM' η) (hK_nn _)
    have hsq : (sobolevNorm r (ψ.memSobolev (s := r) (p := 2))) ^ 2 ≤
        (C_comm * sobolevNorm (r - 1) (φ.memSobolev (s := r - 1) (p := 2))) ^ 2 := by
      rw [mul_pow, sobolevNorm_schwartz_sq, sobolevNorm_schwartz_sq]
      refine young_l1_l2_real
        (K := K) (h := fun η ↦ jpWeight (r - 1) η * ‖𝓕 φ η‖)
        (F := fun ξ ↦ jpWeight r ξ * ‖𝓕 ψ ξ‖)
        hK_cont.measurable hK_nn hK_int
        ((continuous_jpWeight (r - 1)).mul (𝓕 φ).continuous.norm).measurable
        (fun η ↦ mul_nonneg (jpWeight_pos _ _).le (norm_nonneg _))
        (integrable_jpWeight_mul_norm_schwartz_sq (r - 1) (𝓕 φ))
        (fun ξ ↦ mul_nonneg (jpWeight_pos _ _).le (norm_nonneg _))
        (integrable_jpWeight_mul_norm_schwartz_sq r (𝓕 ψ))
        hKh_int
        (fun ξ ↦ ?_)
      rw [hfourier_ψ]
      have hint_lhs : Integrable (fun η : Rn d ↦ ‖(mollifierSymbol ε ξ - mollifierSymbol ε η) *
          𝓕 b (ξ - η) * 𝓕 φ η‖) (volume : Measure (Rn d)) := by
        obtain ⟨M, _, hM⟩ := (𝓕 b).decay 0 0
        have hcont_lhs : Continuous (fun η : Rn d ↦ ‖(mollifierSymbol ε ξ - mollifierSymbol ε η) *
            𝓕 b (ξ - η) * 𝓕 φ η‖) :=
          (((continuous_const.sub hmol_cont).mul
            ((𝓕 b).continuous.comp (continuous_const.sub continuous_id))).mul (𝓕 φ).continuous).norm
        refine ((𝓕 φ).integrable.norm.const_mul (2 * M)).mono' hcont_lhs.aestronglyMeasurable
          (Eventually.of_forall fun η ↦ ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul]
        have hdiff : ‖mollifierSymbol ε ξ - mollifierSymbol ε η‖ ≤ 2 := by
          calc ‖mollifierSymbol ε ξ - mollifierSymbol ε η‖
              ≤ ‖mollifierSymbol ε ξ‖ + ‖mollifierSymbol ε η‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (norm_mollifierSymbol_le_one ε ξ) (norm_mollifierSymbol_le_one ε η)
            _ = 2 := by norm_num
        have hbM : ‖𝓕 b (ξ - η)‖ ≤ M := by simpa using hM (ξ - η)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hdiff hbM (norm_nonneg _) zero_le_two) (norm_nonneg _)
      calc jpWeight r ξ * ‖∫ η : Rn d, (mollifierSymbol ε ξ - mollifierSymbol ε η) * 𝓕 b (ξ - η) * 𝓕 φ η‖
          ≤ jpWeight r ξ * ∫ η : Rn d, ‖(mollifierSymbol ε ξ - mollifierSymbol ε η) * 𝓕 b (ξ - η) * 𝓕 φ η‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (jpWeight_pos r ξ).le
        _ = ∫ η : Rn d, jpWeight r ξ * ‖(mollifierSymbol ε ξ - mollifierSymbol ε η) * 𝓕 b (ξ - η) * 𝓕 φ η‖ :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ η : Rn d, K (ξ - η) * (jpWeight (r - 1) η * ‖𝓕 φ η‖) := by
            refine integral_mono (hint_lhs.const_mul (jpWeight r ξ)) (hKh_int ξ) fun η ↦ ?_
            rw [norm_mul, norm_mul]
            have hp := peetre_ineq r ξ η
            have hmvt := mollifierSymbol_sub_bound hε0 hε1 ξ η
            have hjp2 : jpWeight |r| (ξ - η) * (1 + ‖ξ - η‖ ^ 2) = jpWeight (|r| + 2) (ξ - η) := by
              rw [jpWeight_add]
              congr 1; unfold jpWeight; norm_num
            have hjp_r1 : jpWeight r η * jpWeight (-1) η = jpWeight (r - 1) η := by
              rw [← jpWeight_add]; ring_nf
            have hp_nn : 0 ≤ (2 : ℝ) ^ (|r| / 2) * jpWeight |r| (ξ - η) * jpWeight r η :=
              mul_nonneg (mul_nonneg (by positivity) (jpWeight_pos _ _).le) (jpWeight_pos _ _).le
            dsimp only [K]
            calc jpWeight r ξ * (‖mollifierSymbol ε ξ - mollifierSymbol ε η‖ * ‖𝓕 b (ξ - η)‖ * ‖𝓕 φ η‖)
                ≤ ((2 : ℝ) ^ (|r| / 2) * jpWeight |r| (ξ - η) * jpWeight r η) *
                    ((√2 * (1 + ‖ξ - η‖ ^ 2) * jpWeight (-1) η) * ‖𝓕 b (ξ - η)‖ * ‖𝓕 φ η‖) :=
                  mul_le_mul hp
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmvt (norm_nonneg _)) (norm_nonneg _))
                    (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
                    hp_nn
              _ = (2 : ℝ) ^ (|r| / 2) * √2 * (jpWeight |r| (ξ - η) * (1 + ‖ξ - η‖ ^ 2)) *
                    ‖𝓕 b (ξ - η)‖ * ((jpWeight r η * jpWeight (-1) η) * ‖𝓕 φ η‖) := by ring
              _ = (2 : ℝ) ^ (|r| / 2) * √2 * jpWeight (|r| + 2) (ξ - η) *
                    ‖𝓕 b (ξ - η)‖ * (jpWeight (r - 1) η * ‖𝓕 φ η‖) := by
                  rw [hjp2, hjp_r1]
    exact le_of_sq_le_sq hsq (mul_nonneg hC (sobolevNorm_nonneg (r - 1) _))
  obtain ⟨hTw, hbd⟩ := extend_sobolev_bound_from_schwartz T le_rfl hC le_rfl hSch hw
  rw [zero_mul, add_zero] at hbd
  exact ⟨hTw, hbd⟩

/-! ### Bound 4: Constant-coefficient frozen elliptic a priori estimate -/

noncomputable def frozenPrincipalOp {d m : ℕ} (D : DiffOp d m) (x₀ : Rn d) :
    𝓢'(Rn d, ℂ) →L[ℂ] 𝓢'(Rn d, ℂ) :=
  ∑ α ∈ principalMultiIndexFinset d m, D.coeff α x₀ • distPartialDeriv α

lemma frozenPrincipalOp_elliptic_bound {d m : ℕ} (hd : 0 < d) (D : DiffOp d m)
    (hEll : D.IsElliptic) (x₀ : Rn d) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (k : ℝ) (w : 𝓢'(Rn d, ℂ)) (hw : MemSobolev (k + 1) 2 w)
      (hPw : MemSobolev (k + 1 - (m : ℝ)) 2 (frozenPrincipalOp D x₀ w)),
      sobolevNorm (k + 1) hw ≤
        C₁ * sobolevNorm (k + 1 - (m : ℝ)) hPw +
        C₁ * sobolevNorm (k + 1 - (m : ℝ)) (hw.mono (by linarith [Nat.cast_nonneg (α := ℝ) m])) := by
  have hcomp : IsCompact (Metric.sphere (0 : Rn d) 1) := isCompact_sphere (0 : Rn d) 1
  have hne : (Metric.sphere (0 : Rn d) 1).Nonempty := by
    refine ⟨eVec ⟨0, hd⟩, ?_⟩
    simp [norm_eVec]
  have hcont : Continuous (fun ξ : Rn d ↦ ‖D.principalSymbol x₀ ξ‖) := by
    unfold DiffOp.principalSymbol
    have : Continuous (fun ξ : Rn d ↦ ∑ α ∈ principalMultiIndexFinset d m,
        D.coeff α x₀ * ∏ i : Fin d, (Complex.I * (ξ i : ℂ)) ^ (α i)) := by
      refine continuous_finsetSum _ fun α _ ↦ continuous_const.mul ?_
      refine continuous_finsetProd _ fun i _ ↦ ?_
      have hcoord : Continuous (fun ξ : Rn d ↦ ξ i) := by
        have : (fun ξ : Rn d ↦ ξ i) = fun ξ ↦ inner ℝ ξ (eVec i) := funext fun ξ ↦ (inner_eVec ξ i).symm
        rw [this]
        exact continuous_id.inner continuous_const
      exact (continuous_const.mul (Complex.continuous_ofReal.comp hcoord)).pow (α i)
    exact this.norm
  obtain ⟨ξ_min, hξ_mem, hξ_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  set c₀ : ℝ := ‖D.principalSymbol x₀ ξ_min‖
  have hc₀_pos : 0 < c₀ := by
    refine norm_pos_iff.mpr (hEll x₀ ξ_min ?_)
    intro h0
    rw [Metric.mem_sphere, h0, dist_self] at hξ_mem
    norm_num at hξ_mem
  have hhom : ∀ (t : ℝ) (ξ : Rn d),
      D.principalSymbol x₀ (t • ξ) = (t : ℂ) ^ m * D.principalSymbol x₀ ξ := by
    intro t ξ
    unfold DiffOp.principalSymbol
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hsum : ∑ i : Fin d, α i = m := mem_principalMultiIndexFinset.mp hα
    have hprod : ∏ i : Fin d, (Complex.I * (((t • ξ) i : ℝ) : ℂ)) ^ (α i) =
        (t : ℂ) ^ m * ∏ i : Fin d, (Complex.I * (ξ i : ℂ)) ^ (α i) := by
      have h1 : ∀ i : Fin d, (Complex.I * (((t • ξ) i : ℝ) : ℂ)) ^ (α i) =
          (t : ℂ) ^ (α i) * (Complex.I * (ξ i : ℂ)) ^ (α i) := by
        intro i
        have hcoord : (t • ξ) i = t * ξ i := rfl
        rw [hcoord, Complex.ofReal_mul]
        rw [show Complex.I * ((t : ℂ) * (ξ i : ℂ)) = (t : ℂ) * (Complex.I * (ξ i : ℂ)) by ring,
          mul_pow]
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
    rw [hprod]; ring
  have hlow : ∀ ξ : Rn d, c₀ * ‖ξ‖ ^ m ≤ ‖D.principalSymbol x₀ ξ‖ := by
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      by_cases hm : m = 0
      · subst hm
        have h1 : D.principalSymbol x₀ (0 : Rn d) = D.principalSymbol x₀ ξ_min := by
          unfold DiffOp.principalSymbol
          refine Finset.sum_congr rfl fun α hα ↦ ?_
          have hsum : ∑ i, α i = 0 := mem_principalMultiIndexFinset.mp hα
          have h0 : ∀ i, α i = 0 := fun i ↦ Nat.eq_zero_of_le_zero
            ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ i)).trans hsum.le)
          simp [h0]
        simp [c₀, h1]
      · simp [zero_pow hm]
    · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      let u : Rn d := ‖ξ‖⁻¹ • ξ
      have hu_mem : u ∈ Metric.sphere (0 : Rn d) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hu_ge : c₀ ≤ ‖D.principalSymbol x₀ u‖ := hξ_min hu_mem
      have hξ_eq : ξ = ‖ξ‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
      conv_rhs => rw [hξ_eq, hhom ‖ξ‖ u]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le]
      calc c₀ * ‖ξ‖ ^ m = ‖ξ‖ ^ m * c₀ := mul_comm _ _
        _ ≤ ‖ξ‖ ^ m * ‖D.principalSymbol x₀ u‖ := mul_le_mul_of_nonneg_left hu_ge (by positivity)
  set c₁ : ℝ := (2 * π) ^ m * c₀
  have hc₁_pos : 0 < c₁ := by positivity
  set C₁ : ℝ := (2 : ℝ) ^ ((m : ℝ) / 2) * max 1 c₁⁻¹
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁_pos, fun k w hw hPw ↦ ?_⟩
  let pF : Rn d → ℂ := fun ξ ↦ ((2 * π : ℂ) ^ m) * D.principalSymbol x₀ ξ
  have hfourier_P : 𝓕 (frozenPrincipalOp D x₀ w) = TemperedDistribution.smulLeftCLM ℂ pF (𝓕 w) := by
    unfold frozenPrincipalOp
    rw [sum_apply, ← FourierTransform.fourierCLM_apply (R := ℂ) (E := 𝓢'(Rn d, ℂ)), map_sum]
    simp only [FourierTransform.fourierCLM_apply]
    have hterm : ∀ α ∈ principalMultiIndexFinset d m,
        𝓕 ((D.coeff α x₀ • distPartialDeriv α) w) =
          TemperedDistribution.smulLeftCLM ℂ
            (fun ξ : Rn d ↦ D.coeff α x₀ * ∏ i : Fin d, ((2 * π * Complex.I) * (ξ i : ℂ)) ^ (α i)) (𝓕 w) := by
      intro α _
      rw [smul_apply, ← FourierTransform.fourierCLM_apply (R := ℂ) (E := 𝓢'(Rn d, ℂ)), map_smul,
        FourierTransform.fourierCLM_apply, fourier_distPartialDeriv]
      have htg : (fun ξ : Rn d ↦ ∏ i : Fin d, ((2 * π * Complex.I) * (ξ i : ℂ)) ^ (α i)).HasTemperateGrowth := by
        have h := hasTemperateGrowth_list_prod (multiIndexList α)
        have heq : (fun ξ : Rn d ↦ ((multiIndexList α).map (fun i ↦ (2 * π * Complex.I) * (ξ i : ℂ))).prod) =
            fun ξ : Rn d ↦ ∏ i : Fin d, ((2 * π * Complex.I) * (ξ i : ℂ)) ^ (α i) :=
          funext fun ξ ↦ prod_multiIndexList α (fun i ↦ (2 * π * Complex.I) * (ξ i : ℂ))
        rwa [heq] at h
      have hsm := TemperedDistribution.smulLeftCLM_smul (F := ℂ) htg (D.coeff α x₀)
      exact congrArg (fun A : 𝓢'(Rn d, ℂ) →L[ℂ] 𝓢'(Rn d, ℂ) ↦ A (𝓕 w)) hsm.symm
    rw [Finset.sum_congr rfl hterm]
    have htg_all : ∀ α ∈ principalMultiIndexFinset d m,
        (fun ξ : Rn d ↦ D.coeff α x₀ * ∏ i : Fin d, ((2 * π * Complex.I) * (ξ i : ℂ)) ^ (α i)).HasTemperateGrowth := by
      intro α _
      have h := hasTemperateGrowth_list_prod (multiIndexList α)
      have heq : (fun ξ : Rn d ↦ ((multiIndexList α).map (fun i ↦ (2 * π * Complex.I) * (ξ i : ℂ))).prod) =
          fun ξ : Rn d ↦ ∏ i : Fin d, ((2 * π * Complex.I) * (ξ i : ℂ)) ^ (α i) :=
        funext fun ξ ↦ prod_multiIndexList α (fun i ↦ (2 * π * Complex.I) * (ξ i : ℂ))
      rw [heq] at h
      exact (Function.HasTemperateGrowth.const (D.coeff α x₀)).mul h
    rw [← sum_apply, ← TemperedDistribution.smulLeftCLM_sum htg_all]
    congr 2; funext ξ
    dsimp only [pF]; unfold DiffOp.principalSymbol
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hsum : ∑ i : Fin d, α i = m := mem_principalMultiIndexFinset.mp hα
    have hprod : ∏ i : Fin d, ((2 * π * Complex.I) * (ξ i : ℂ)) ^ (α i) =
        ((2 * π : ℂ) ^ m) * ∏ i : Fin d, (Complex.I * (ξ i : ℂ)) ^ (α i) := by
      have h1 : ∀ i : Fin d, ((2 * π * Complex.I) * (ξ i : ℂ)) ^ (α i) =
          (2 * π : ℂ) ^ (α i) * (Complex.I * (ξ i : ℂ)) ^ (α i) := fun i ↦ by
        rw [show (2 * π * Complex.I) * (ξ i : ℂ) = (2 * π : ℂ) * (Complex.I * (ξ i : ℂ)) by ring, mul_pow]
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
    rw [hprod]; ring
  have hjp_bound : ∀ ξ : Rn d, jpWeight (m : ℝ) ξ ≤ C₁ * (‖pF ξ‖ + 1) := by
    intro ξ
    have h1 : jpWeight (m : ℝ) ξ ≤ (2 : ℝ) ^ ((m : ℝ) / 2) * (1 + ‖ξ‖ ^ m) := by
      unfold jpWeight
      have hmax : 1 + ‖ξ‖ ^ 2 ≤ 2 * max 1 (‖ξ‖ ^ 2) := by
        rcases le_total 1 (‖ξ‖ ^ 2) with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      calc (1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2)
          ≤ (2 * max 1 (‖ξ‖ ^ 2)) ^ ((m : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hmax (by positivity)
        _ = (2 : ℝ) ^ ((m : ℝ) / 2) * (max 1 (‖ξ‖ ^ 2)) ^ ((m : ℝ) / 2) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (2 : ℝ) ^ ((m : ℝ) / 2) * (1 + ‖ξ‖ ^ m) := by
            gcongr
            rcases le_total 1 (‖ξ‖ ^ 2) with h | h
            · rw [max_eq_right h, ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ)]
              have : ((2 : ℕ) : ℝ) * ((m : ℝ) / 2) = (m : ℝ) := by push_cast; ring
              rw [this, Real.rpow_natCast]
              linarith
            · rw [max_eq_left h, Real.one_rpow]
              linarith [pow_nonneg (norm_nonneg ξ) m]
    have hpF_low : c₁ * ‖ξ‖ ^ m ≤ ‖pF ξ‖ := by
      dsimp only [pF, c₁]
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlow ξ) (by positivity)
    have h2 : 1 + ‖ξ‖ ^ m ≤ max 1 c₁⁻¹ * (‖pF ξ‖ + 1) := by
      have hnorm_m : ‖ξ‖ ^ m ≤ c₁⁻¹ * ‖pF ξ‖ := by
        rw [inv_mul_eq_div, le_div_iff₀ hc₁_pos]; linarith
      have hle1 : (1 : ℝ) ≤ max 1 c₁⁻¹ := le_max_left _ _
      have hle2 : c₁⁻¹ ≤ max 1 c₁⁻¹ := le_max_right _ _
      have : c₁⁻¹ * ‖pF ξ‖ ≤ max 1 c₁⁻¹ * ‖pF ξ‖ := mul_le_mul_of_nonneg_right hle2 (norm_nonneg _)
      linarith
    calc jpWeight (m : ℝ) ξ
        ≤ (2 : ℝ) ^ ((m : ℝ) / 2) * (1 + ‖ξ‖ ^ m) := h1
      _ ≤ (2 : ℝ) ^ ((m : ℝ) / 2) * (max 1 c₁⁻¹ * (‖pF ξ‖ + 1)) := by gcongr
      _ = C₁ * (‖pF ξ‖ + 1) := by dsimp only [C₁]; ring
  set u₁ : Lp ℂ 2 (volume : Measure (Rn d)) := 𝓕 (sobolevLp (k + 1) hw)
  set u₂ : Lp ℂ 2 (volume : Measure (Rn d)) :=
    𝓕 (sobolevLp (k + 1 - (m : ℝ)) (hw.mono (by linarith [Nat.cast_nonneg (α := ℝ) m])))
  set u₃ : Lp ℂ 2 (volume : Measure (Rn d)) := 𝓕 (sobolevLp (k + 1 - (m : ℝ)) hPw)
  have hu₂_ae : (fun ξ : Rn d ↦ (jpWeight (-(m : ℝ)) ξ : ℂ) * u₁ ξ) =ᵐ[volume] u₂ := by
    have htg := hasTemperateGrowth_jpWeight_complex (d := d) (-(m : ℝ))
    have hgb : MemLp (fun ξ : Rn d ↦ (jpWeight (-(m : ℝ)) ξ : ℂ)) ⊤ (volume : Measure (Rn d)) :=
      memLp_top_of_bound htg.1.continuous.aestronglyMeasurable 1 (Eventually.of_forall fun ξ ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (jpWeight_pos _ _).le]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith [Nat.cast_nonneg (α := ℝ) m]))
    have hsm : ((hgb.toLp _ • u₁ : Lp ℂ 2 (volume : Measure (Rn d))) : 𝓢'(Rn d, ℂ)) = (u₂ : 𝓢'(Rn d, ℂ)) := by
      rw [MeasureTheory.Lp.toTemperedDistribution_smul_eq htg hgb u₁,
        ← sobolevLp_fourier_spec (k + 1) hw, ← sobolevLp_fourier_spec (k + 1 - (m : ℝ)) _,
        TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
          (hasTemperateGrowth_jpWeight_complex (k + 1)) htg]
      congr 2; funext ξ
      simp only [Pi.mul_apply, ← Complex.ofReal_mul, ← jpWeight_add, sub_eq_add_neg]
    have heq : hgb.toLp _ • u₁ = u₂ := lp_toTemperedDistribution_injective hsm
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (hgb.toLp _) u₁, hgb.coeFn_toLp,
      Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℂ 2 (volume : Measure (Rn d)) ↦ (f : Rn d → ℂ)) heq)]
      with ξ h1 h2 h3
    rw [← h3, h1]
    change (jpWeight (-(m : ℝ)) ξ : ℂ) * u₁ ξ = (hgb.toLp _ : Rn d → ℂ) ξ * u₁ ξ
    rw [h2]
  have hpF_tg : pF.HasTemperateGrowth := by
    have hsum_eq : pF = fun ξ : Rn d ↦ ∑ α ∈ principalMultiIndexFinset d m,
        D.coeff α x₀ * ∏ i : Fin d, ((2 * π * Complex.I) * (ξ i : ℂ)) ^ (α i) := by
      funext ξ
      dsimp only [pF]; unfold DiffOp.principalSymbol
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hsum : ∑ i : Fin d, α i = m := mem_principalMultiIndexFinset.mp hα
      have hprod : ∏ i : Fin d, ((2 * π * Complex.I) * (ξ i : ℂ)) ^ (α i) =
          ((2 * π : ℂ) ^ m) * ∏ i : Fin d, (Complex.I * (ξ i : ℂ)) ^ (α i) := by
        have h1 : ∀ i : Fin d, ((2 * π * Complex.I) * (ξ i : ℂ)) ^ (α i) =
            (2 * π : ℂ) ^ (α i) * (Complex.I * (ξ i : ℂ)) ^ (α i) := fun i ↦ by
          rw [show (2 * π * Complex.I) * (ξ i : ℂ) = (2 * π : ℂ) * (Complex.I * (ξ i : ℂ)) by ring, mul_pow]
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
      rw [hprod]; ring
    rw [hsum_eq]
    refine Function.HasTemperateGrowth.sum fun α _ ↦ ?_
    have h := hasTemperateGrowth_list_prod (multiIndexList α)
    have heq : (fun ξ : Rn d ↦ ((multiIndexList α).map (fun i ↦ (2 * π * Complex.I) * (ξ i : ℂ))).prod) =
        fun ξ : Rn d ↦ ∏ i : Fin d, ((2 * π * Complex.I) * (ξ i : ℂ)) ^ (α i) :=
      funext fun ξ ↦ prod_multiIndexList α (fun i ↦ (2 * π * Complex.I) * (ξ i : ℂ))
    rw [heq] at h
    exact (Function.HasTemperateGrowth.const (D.coeff α x₀)).mul h
  have hu₃_ae : (fun ξ : Rn d ↦ pF ξ * u₂ ξ) =ᵐ[volume] u₃ := by
    have hmul_tg : (fun ξ : Rn d ↦ pF ξ * (jpWeight (-(m : ℝ)) ξ : ℂ)).HasTemperateGrowth :=
      hpF_tg.mul (hasTemperateGrowth_jpWeight_complex (-(m : ℝ)))
    have hmul_bd : ∃ M, ∀ ξ : Rn d, ‖pF ξ * (jpWeight (-(m : ℝ)) ξ : ℂ)‖ ≤ M := by
      let M : ℝ := (2 * π) ^ m * ∑ α ∈ principalMultiIndexFinset d m, ‖D.coeff α x₀‖
      refine ⟨M, fun ξ ↦ ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (jpWeight_pos _ _).le]
      have hpF_le : ‖pF ξ‖ ≤ M * ‖ξ‖ ^ m := by
        dsimp only [pF, M]; unfold DiffOp.principalSymbol
        rw [norm_mul, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
        gcongr
        calc ‖∑ α ∈ principalMultiIndexFinset d m, D.coeff α x₀ * ∏ i : Fin d, (Complex.I * (ξ i : ℂ)) ^ (α i)‖
            ≤ ∑ α ∈ principalMultiIndexFinset d m, ‖D.coeff α x₀ * ∏ i : Fin d, (Complex.I * (ξ i : ℂ)) ^ (α i)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ α ∈ principalMultiIndexFinset d m, ‖D.coeff α x₀‖ * ‖ξ‖ ^ m := by
              refine Finset.sum_le_sum fun α hα ↦ ?_
              rw [norm_mul, norm_prod]
              have hsum : ∑ i : Fin d, α i = m := mem_principalMultiIndexFinset.mp hα
              have hprod_le : ∏ i : Fin d, ‖(Complex.I * (ξ i : ℂ)) ^ (α i)‖ ≤ ‖ξ‖ ^ m := by
                calc ∏ i : Fin d, ‖(Complex.I * (ξ i : ℂ)) ^ (α i)‖
                    = ∏ i : Fin d, |ξ i| ^ (α i) := by
                      refine Finset.prod_congr rfl fun i _ ↦ ?_
                      rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
                  _ ≤ ∏ i : Fin d, ‖ξ‖ ^ (α i) := by
                      refine Finset.prod_le_prod (fun _ _ ↦ by positivity) fun i _ ↦ ?_
                      gcongr
                      simpa [inner_eVec, norm_eVec] using abs_real_inner_le_norm ξ (eVec i)
                  _ = ‖ξ‖ ^ m := by rw [Finset.prod_pow_eq_pow_sum, hsum]
              exact mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
          _ = (∑ α ∈ principalMultiIndexFinset d m, ‖D.coeff α x₀‖) * ‖ξ‖ ^ m := by
              rw [← Finset.sum_mul]
      have hnorm_jp : ‖ξ‖ ^ m * jpWeight (-(m : ℝ)) ξ ≤ 1 := by
        unfold jpWeight
        have h1 : ‖ξ‖ ^ m ≤ (1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) := by
          have : ‖ξ‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by linarith
          have h2 := Real.rpow_le_rpow (sq_nonneg ‖ξ‖) this (show (0 : ℝ) ≤ (m : ℝ) / 2 by positivity)
          rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ),
            show ((2 : ℕ) : ℝ) * ((m : ℝ) / 2) = (m : ℝ) by push_cast; ring, Real.rpow_natCast] at h2
          simpa using h2
        calc ‖ξ‖ ^ m * (1 + ‖ξ‖ ^ 2) ^ (-(m : ℝ) / 2)
            ≤ (1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) * (1 + ‖ξ‖ ^ 2) ^ (-(m : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by positivity) _)
          _ = 1 := by rw [← Real.rpow_add (by positivity)]; ring_nf; simp
      have hM0 : 0 ≤ M := by
        dsimp only [M]
        have : 0 ≤ ∑ α ∈ principalMultiIndexFinset d m, ‖D.coeff α x₀‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        positivity
      calc ‖pF ξ‖ * jpWeight (-(m : ℝ)) ξ
          ≤ (M * ‖ξ‖ ^ m) * jpWeight (-(m : ℝ)) ξ :=
            mul_le_mul_of_nonneg_right hpF_le (jpWeight_pos _ _).le
        _ = M * (‖ξ‖ ^ m * jpWeight (-(m : ℝ)) ξ) := by ring
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left hnorm_jp hM0
        _ = M := mul_one M
    obtain ⟨M, hM⟩ := hmul_bd
    have hgb : MemLp (fun ξ : Rn d ↦ pF ξ * (jpWeight (-(m : ℝ)) ξ : ℂ)) ⊤ (volume : Measure (Rn d)) :=
      memLp_top_of_bound hmul_tg.1.continuous.aestronglyMeasurable M (Eventually.of_forall hM)
    have hsm : ((hgb.toLp _ • u₁ : Lp ℂ 2 (volume : Measure (Rn d))) : 𝓢'(Rn d, ℂ)) = (u₃ : 𝓢'(Rn d, ℂ)) := by
      rw [MeasureTheory.Lp.toTemperedDistribution_smul_eq hmul_tg hgb u₁,
        ← sobolevLp_fourier_spec (k + 1) hw, ← sobolevLp_fourier_spec (k + 1 - (m : ℝ)) hPw,
        hfourier_P,
        TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_jpWeight_complex (k + 1)) hmul_tg,
        TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hpF_tg (hasTemperateGrowth_jpWeight_complex (k + 1 - (m : ℝ)))]
      congr 2; funext ξ
      simp only [Pi.mul_apply]
      have hjp : (jpWeight (k + 1) ξ : ℂ) * (jpWeight (-(m : ℝ)) ξ : ℂ) =
          (jpWeight (k + 1 - (m : ℝ)) ξ : ℂ) := by
        rw [← Complex.ofReal_mul, ← jpWeight_add, sub_eq_add_neg]
      calc (jpWeight (k + 1) ξ : ℂ) * (pF ξ * (jpWeight (-(m : ℝ)) ξ : ℂ))
          = pF ξ * ((jpWeight (k + 1) ξ : ℂ) * (jpWeight (-(m : ℝ)) ξ : ℂ)) := by ring
        _ = pF ξ * (jpWeight (k + 1 - (m : ℝ)) ξ : ℂ) := by rw [hjp]
    have heq : hgb.toLp _ • u₁ = u₃ := lp_toTemperedDistribution_injective hsm
    filter_upwards [hu₂_ae, Lp.coeFn_lpSMul (r := 2) (hgb.toLp _) u₁, hgb.coeFn_toLp,
      Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℂ 2 (volume : Measure (Rn d)) ↦ (f : Rn d → ℂ)) heq)]
      with ξ h2 hmul hgb_ξ h3
    rw [← h3, hmul]
    change pF ξ * u₂ ξ = (hgb.toLp _ : Rn d → ℂ) ξ * u₁ ξ
    rw [hgb_ξ, ← h2]
    ring
  have hpt_ae : ∀ᵐ ξ ∂(volume : Measure (Rn d)),
      ‖u₁ ξ‖ ≤ C₁ * (‖u₃ ξ‖ + ‖u₂ ξ‖) := by
    filter_upwards [hu₂_ae, hu₃_ae] with ξ h2 h3
    have hinv : jpWeight (m : ℝ) ξ * jpWeight (-(m : ℝ)) ξ = 1 := by
      rw [← jpWeight_add]; simp [jpWeight_zero]
    have hu1_norm : ‖u₁ ξ‖ = jpWeight (m : ℝ) ξ * ‖u₂ ξ‖ := by
      rw [← h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (jpWeight_pos _ _).le,
        ← mul_assoc, hinv, one_mul]
    have hu3_norm : ‖u₃ ξ‖ = ‖pF ξ‖ * ‖u₂ ξ‖ := by
      rw [← h3, norm_mul]
    rw [hu1_norm, hu3_norm]
    calc jpWeight (m : ℝ) ξ * ‖u₂ ξ‖
        ≤ (C₁ * (‖pF ξ‖ + 1)) * ‖u₂ ξ‖ := mul_le_mul_of_nonneg_right (hjp_bound ξ) (norm_nonneg _)
      _ = C₁ * (‖pF ξ‖ * ‖u₂ ξ‖ + ‖u₂ ξ‖) := by ring
  rw [sobolevNorm_eq_fourier_norm (k + 1) hw,
    sobolevNorm_eq_fourier_norm (k + 1 - (m : ℝ)) hPw,
    sobolevNorm_eq_fourier_norm (k + 1 - (m : ℝ)) (hw.mono (by linarith [Nat.cast_nonneg (α := ℝ) m]))]
  have hmem_rhs : MemLp (fun ξ : Rn d ↦ C₁ * (‖u₃ ξ‖ + ‖u₂ ξ‖)) 2 (volume : Measure (Rn d)) :=
    ((Lp.memLp u₃).norm.add (Lp.memLp u₂).norm).const_mul C₁
  have hle_norm : ‖u₁‖ ≤ ‖hmem_rhs.toLp _‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hmem_rhs.coeFn_toLp]
    refine ENNReal.toReal_mono hmem_rhs.eLpNorm_ne_top (eLpNorm_mono_ae ?_)
    filter_upwards [hpt_ae] with ξ hξ
    rwa [Real.norm_of_nonneg (by positivity)]
  have hrhs_eq : hmem_rhs.toLp _ =
      C₁ • ((Lp.memLp u₃).norm.toLp _ + (Lp.memLp u₂).norm.toLp _) := by
    apply Lp.ext
    filter_upwards [hmem_rhs.coeFn_toLp,
      Lp.coeFn_smul C₁ ((Lp.memLp u₃).norm.toLp _ + (Lp.memLp u₂).norm.toLp _),
      Lp.coeFn_add ((Lp.memLp u₃).norm.toLp _) ((Lp.memLp u₂).norm.toLp _),
      (Lp.memLp u₃).norm.coeFn_toLp, (Lp.memLp u₂).norm.coeFn_toLp] with ξ h1 h2 h3 h4 h5
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.add_apply, h4, h5]
  have hnu3 : ‖(Lp.memLp u₃).norm.toLp _‖ = ‖u₃‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp u₃).norm.coeFn_toLp, eLpNorm_norm]
  have hnu2 : ‖(Lp.memLp u₂).norm.toLp _‖ = ‖u₂‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp u₂).norm.coeFn_toLp, eLpNorm_norm]
  calc ‖u₁‖ ≤ ‖hmem_rhs.toLp _‖ := hle_norm
    _ = ‖C₁ • ((Lp.memLp u₃).norm.toLp _ + (Lp.memLp u₂).norm.toLp _)‖ := by rw [hrhs_eq]
    _ = C₁ * ‖(Lp.memLp u₃).norm.toLp _ + (Lp.memLp u₂).norm.toLp _‖ := by
        rw [norm_smul, Real.norm_of_nonneg hC₁_pos.le]
    _ ≤ C₁ * (‖(Lp.memLp u₃).norm.toLp _‖ + ‖(Lp.memLp u₂).norm.toLp _‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hC₁_pos.le
    _ = C₁ * ‖u₃‖ + C₁ * ‖u₂‖ := by rw [hnu3, hnu2]; ring

/-! ### Section 6: Mollifier H^k -> H^(k+1), Fatou limit, and one-step local Sobolev boost -/

lemma mollifier_memSobolev_succ {d : ℕ} {k ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {v : 𝓢'(Rn d, ℂ)} (hv : MemSobolev k 2 v) :
    MemSobolev (k + 1) 2 (mollifierCLM ε v) := by
  have htg : (fun ξ : Rn d ↦ (jpWeight 1 ξ : ℂ) * mollifierSymbol ε ξ).HasTemperateGrowth :=
    (hasTemperateGrowth_jpWeight_complex 1).mul (hasTemperateGrowth_mollifierSymbol ε)
  have hbd : ∀ ξ : Rn d, ‖(jpWeight 1 ξ : ℂ) * mollifierSymbol ε ξ‖ ≤ ε⁻¹ := by
    intro ξ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (jpWeight_pos 1 ξ).le]
    unfold mollifierSymbol jpWeight
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have hsq : ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ε ^ 2 * ‖ξ‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (ε⁻¹) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ _), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast ((1 + ε ^ 2 * ‖ξ‖ ^ 2) ^ _), ← Real.rpow_mul (by positivity)]
      have h1 : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
      have h2 : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
      rw [h1, h2, Real.rpow_one, Real.rpow_neg (by positivity), Real.rpow_one,
        mul_inv_le_iff₀ (by positivity)]
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hε0)]
      nlinarith [sq_nonneg ‖ξ‖, hε2]
    exact le_of_sq_le_sq hsq (inv_nonneg.mpr hε0.le)
  have h1 := hv.fourierMultiplierCLM_of_bounded htg ⟨ε⁻¹, hbd⟩
  have heq : besselPotential (Rn d) ℂ 1 (mollifierCLM ε v) =
      TemperedDistribution.fourierMultiplierCLM ℂ
        (fun ξ : Rn d ↦ (jpWeight 1 ξ : ℂ) * mollifierSymbol ε ξ) v := by
    have hjp1 : (fun x : Rn d ↦ (((1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) =
        fun ξ : Rn d ↦ (jpWeight 1 ξ : ℂ) := rfl
    unfold besselPotential mollifierCLM
    rw [hjp1, TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_mollifierSymbol ε) (hasTemperateGrowth_jpWeight_complex 1)]
    congr 2; funext ξ; simp [mul_comm]
  rw [show k + 1 = 1 + k by ring, ← memSobolev_besselPotential_iff, heq]
  exact h1

lemma mollifier_comm_distListDeriv {d : ℕ} (ε : ℝ) (L : List (Fin d)) (T : 𝓢'(Rn d, ℂ)) :
    mollifierCLM ε (distListDeriv L T) = distListDeriv L (mollifierCLM ε T) := by
  apply_fun (𝓕 : 𝓢'(Rn d, ℂ) → 𝓢'(Rn d, ℂ)) using
    (fun a b h ↦ by simpa using congrArg 𝓕⁻ h)
  unfold mollifierCLM
  rw [TemperedDistribution.fourierMultiplierCLM_apply, fourier_fourierInv_eq,
    fourier_distListDeriv, fourier_distListDeriv,
    TemperedDistribution.fourierMultiplierCLM_apply, fourier_fourierInv_eq,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_list_prod L)
      (hasTemperateGrowth_mollifierSymbol ε),
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_mollifierSymbol ε)
      (hasTemperateGrowth_list_prod L)]
  congr 2; funext ξ; simp [Pi.mul_apply, mul_comm]

lemma mollifier_comm_frozenPrincipalOp {d m : ℕ} (D : DiffOp d m) (x₀ : Rn d) (ε : ℝ) (T : 𝓢'(Rn d, ℂ)) :
    mollifierCLM ε (frozenPrincipalOp D x₀ T) = frozenPrincipalOp D x₀ (mollifierCLM ε T) := by
  unfold frozenPrincipalOp
  rw [sum_apply, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smul_apply, smul_apply, map_smul]
  congr 1
  exact mollifier_comm_distListDeriv ε (multiIndexList α) T

lemma sobolevNorm_mollifier_le {d : ℕ} {s ε : ℝ} {u : 𝓢'(Rn d, ℂ)} (hu : MemSobolev s 2 u) :
    ∃ hMu : MemSobolev s 2 (mollifierCLM ε u), sobolevNorm s hMu ≤ sobolevNorm s hu := by
  refine ⟨hu.fourierMultiplierCLM_of_bounded (hasTemperateGrowth_mollifierSymbol ε)
    ⟨1, norm_mollifierSymbol_le_one ε⟩, ?_⟩
  have h := sobolevNorm_fourierMultiplier_le zero_le_one (hasTemperateGrowth_mollifierSymbol ε)
    (norm_mollifierSymbol_le_one ε) hu
  rwa [one_mul] at h

/-- Fatou limit: if M_(1/(n+1)) v has uniformly bounded H^(k+1) norm, then v in H^(k+1). -/
lemma memSobolev_succ_of_uniform_mollifier_bound {d : ℕ} {k B : ℝ} (hB : 0 ≤ B)
    {v : 𝓢'(Rn d, ℂ)} (hv : MemSobolev k 2 v)
    (hunif : ∀ n : ℕ, sobolevNorm (k + 1)
      (mollifier_memSobolev_succ (ε := ((n : ℝ) + 1)⁻¹) (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) hv) ≤ B) :
    MemSobolev (k + 1) 2 v := by
  rw [memSobolev_iff_exists_smulLeftCLM_fourier]
  set u : Lp ℂ 2 (volume : Measure (Rn d)) := 𝓕 (sobolevLp k hv)
  let fn : ℕ → Rn d → ℝ≥0∞ := fun n ξ ↦
    ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) / (1 + (((n : ℝ) + 1)⁻¹) ^ 2 * ‖ξ‖ ^ 2)) * (‖u ξ‖ₑ ^ (2 : ℝ))
  let flim : Rn d → ℝ≥0∞ := fun ξ ↦
    ENNReal.ofReal (1 + ‖ξ‖ ^ 2) * (‖u ξ‖ₑ ^ (2 : ℝ))
  have hfn_meas : ∀ n, AEMeasurable (fn n) (volume : Measure (Rn d)) := by
    intro n
    have hc : Continuous (fun ξ : Rn d ↦ (1 + ‖ξ‖ ^ 2) / (1 + (((n : ℝ) + 1)⁻¹) ^ 2 * ‖ξ‖ ^ 2)) :=
      (continuous_const.add (continuous_norm.pow 2)).div
        (continuous_const.add (continuous_const.mul (continuous_norm.pow 2)))
        (fun ξ ↦ ne_of_gt (by positivity))
    exact (ENNReal.continuous_ofReal.comp hc).aemeasurable.mul
      ((Lp.aestronglyMeasurable u).enorm.pow_const (2 : ℝ))
  have hfn_tend : ∀ ξ : Rn d, Tendsto (fun n ↦ fn n ξ) atTop (𝓝 (flim ξ)) := by
    intro ξ
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hden : Tendsto (fun n : ℕ ↦ 1 + (((n : ℝ) + 1)⁻¹) ^ 2 * ‖ξ‖ ^ 2) atTop (𝓝 1) := by
      have h1 := ((hinv.pow 2).mul_const (‖ξ‖ ^ 2)).const_add 1
      simpa using h1
    have hdiv : Tendsto (fun n : ℕ ↦ (1 + ‖ξ‖ ^ 2) / (1 + (((n : ℝ) + 1)⁻¹) ^ 2 * ‖ξ‖ ^ 2))
        atTop (𝓝 (1 + ‖ξ‖ ^ 2)) := by
      have h1 := (tendsto_const_nhds (x := 1 + ‖ξ‖ ^ 2)).div hden one_ne_zero
      rw [div_one] at h1
      exact h1.congr fun _ ↦ rfl
    exact ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto _ |>.comp hdiv)
      (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  have hfn_int : ∀ n : ℕ, ∫⁻ ξ : Rn d, fn n ξ ≤ ENNReal.ofReal (B ^ 2) := by
    intro n
    set ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    set hMn := mollifier_memSobolev_succ hε0 hε1 hv
    set un : Lp ℂ 2 (volume : Measure (Rn d)) := 𝓕 (sobolevLp (k + 1) hMn)
    have hun_norm : ‖un‖ ≤ B := by
      rw [← sobolevNorm_eq_fourier_norm (k + 1) hMn]; exact hunif n
    let mulFn : Rn d → ℂ := fun ξ ↦ (jpWeight 1 ξ : ℂ) * mollifierSymbol ε ξ
    have hmul_tg : mulFn.HasTemperateGrowth :=
      (hasTemperateGrowth_jpWeight_complex 1).mul (hasTemperateGrowth_mollifierSymbol ε)
    have hmul_bd : ∀ ξ : Rn d, ‖mulFn ξ‖ ≤ ε⁻¹ := by
      intro ξ
      dsimp only [mulFn]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (jpWeight_pos 1 ξ).le]
      unfold mollifierSymbol jpWeight
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hsq : ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ε ^ 2 * ‖ξ‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (ε⁻¹) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ _), ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast ((1 + ε ^ 2 * ‖ξ‖ ^ 2) ^ _), ← Real.rpow_mul (by positivity)]
        have h1 : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
        have h2 : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
        rw [h1, h2, Real.rpow_one, Real.rpow_neg (by positivity), Real.rpow_one,
          mul_inv_le_iff₀ (by positivity)]
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith
        rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hε0)]
        nlinarith [sq_nonneg ‖ξ‖, hε2]
      exact le_of_sq_le_sq hsq (inv_nonneg.mpr hε0.le)
    have hgb : MemLp mulFn ⊤ (volume : Measure (Rn d)) :=
      memLp_top_of_bound hmul_tg.1.continuous.aestronglyMeasurable ε⁻¹ (Eventually.of_forall hmul_bd)
    have hsm : ((hgb.toLp mulFn • u : Lp ℂ 2 (volume : Measure (Rn d))) : 𝓢'(Rn d, ℂ)) = (un : 𝓢'(Rn d, ℂ)) := by
      rw [MeasureTheory.Lp.toTemperedDistribution_smul_eq hmul_tg hgb u,
        ← sobolevLp_fourier_spec k hv, ← sobolevLp_fourier_spec (k + 1) hMn,
        mollifierCLM, TemperedDistribution.fourierMultiplierCLM_apply, fourier_fourierInv_eq,
        TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_jpWeight_complex k) hmul_tg,
        TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_mollifierSymbol ε)
          (hasTemperateGrowth_jpWeight_complex (k + 1))]
      congr 2; funext ξ
      simp only [Pi.mul_apply, mulFn]
      have hjp : (jpWeight k ξ : ℂ) * (jpWeight 1 ξ : ℂ) = (jpWeight (k + 1) ξ : ℂ) := by
        rw [← Complex.ofReal_mul, ← jpWeight_add]
      calc (jpWeight k ξ : ℂ) * ((jpWeight 1 ξ : ℂ) * mollifierSymbol ε ξ)
          = mollifierSymbol ε ξ * ((jpWeight k ξ : ℂ) * (jpWeight 1 ξ : ℂ)) := by ring
        _ = mollifierSymbol ε ξ * (jpWeight (k + 1) ξ : ℂ) := by rw [hjp]
    have heq_lp : hgb.toLp mulFn • u = un := lp_toTemperedDistribution_injective hsm
    have hfn_ae : fn n =ᵐ[volume] fun ξ ↦ ‖un ξ‖ₑ ^ (2 : ℝ) := by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (hgb.toLp mulFn) u, hgb.coeFn_toLp,
        Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℂ 2 (volume : Measure (Rn d)) ↦ (f : Rn d → ℂ)) heq_lp)]
        with ξ h1 h2 h3
      have hun_eq : un ξ = mulFn ξ * u ξ := by
        rw [← h3, h1]; change (hgb.toLp mulFn : Rn d → ℂ) ξ * u ξ = _; rw [h2]
      rw [hun_eq, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp only [fn]
      congr 1
      have hnorm_sq : ‖mulFn ξ‖ ^ 2 = (1 + ‖ξ‖ ^ 2) / (1 + ε ^ 2 * ‖ξ‖ ^ 2) := by
        dsimp only [mulFn]; unfold jpWeight mollifierSymbol
        rw [norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
          mul_pow, ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ _), ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast ((1 + ε ^ 2 * ‖ξ‖ ^ 2) ^ _), ← Real.rpow_mul (by positivity)]
        have h1' : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
        have h2' : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
        rw [h1', h2', Real.rpow_one, Real.rpow_neg (by positivity), Real.rpow_one, div_eq_mul_inv]
      rw [← hnorm_sq, sq, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.rpow_two, sq, ofReal_norm]
    rw [lintegral_congr_ae hfn_ae]
    have hnorm_def : eLpNorm un 2 (volume : Measure (Rn d)) ≤ ENNReal.ofReal B := by
      rw [Lp.norm_def] at hun_norm
      have := ENNReal.ofReal_le_ofReal hun_norm
      rwa [ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top un)] at this
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)] at hnorm_def
    simp only [ENNReal.toReal_ofNat, one_div] at hnorm_def
    have hpow := ENNReal.rpow_le_rpow hnorm_def (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      ENNReal.rpow_two, sq, ← ENNReal.ofReal_mul hB, ← sq] at hpow
    exact hpow
  have hfatou : ∫⁻ ξ : Rn d, flim ξ ≤ ENNReal.ofReal (B ^ 2) := by
    have hliminf : (fun ξ : Rn d ↦ liminf (fun n ↦ fn n ξ) atTop) = flim := by
      funext ξ; exact (hfn_tend ξ).liminf_eq
    calc ∫⁻ ξ : Rn d, flim ξ
        = ∫⁻ ξ : Rn d, liminf (fun n ↦ fn n ξ) atTop := by rw [hliminf]
      _ ≤ liminf (fun n ↦ ∫⁻ ξ : Rn d, fn n ξ) atTop := lintegral_liminf_le' hfn_meas
      _ ≤ ENNReal.ofReal (B ^ 2) := liminf_le_of_frequently_le' (Eventually.of_forall hfn_int).frequently
  let g : Rn d → ℂ := fun ξ ↦ (jpWeight 1 ξ : ℂ) * u ξ
  have hg_mem : MemLp g 2 (volume : Measure (Rn d)) := by
    refine ⟨((hasTemperateGrowth_jpWeight_complex 1).1.continuous.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable u), ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp) (by simp)]
    simp only [ENNReal.toReal_ofNat]
    have hge : (fun ξ : Rn d ↦ ‖g ξ‖ₑ ^ (2 : ℝ)) = flim := by
      funext ξ
      dsimp only [g, flim]
      rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      have hsq : ‖(jpWeight 1 ξ : ℂ)‖ ^ 2 = 1 + ‖ξ‖ ^ 2 := by
        unfold jpWeight
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [← hsq, sq, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.rpow_two, sq, ofReal_norm]
    rw [hge]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  refine ⟨hg_mem.toLp g, ?_⟩
  ext η
  rw [Lp.toTemperedDistribution_apply]
  have h1 : TemperedDistribution.smulLeftCLM ℂ (fun ξ : Rn d ↦ (jpWeight (k + 1) ξ : ℂ)) (𝓕 v) η =
      (u : 𝓢'(Rn d, ℂ)) (SchwartzMap.smulLeftCLM ℂ (fun ξ : Rn d ↦ (jpWeight 1 ξ : ℂ)) η) := by
    rw [← sobolevLp_fourier_spec k hv, TemperedDistribution.smulLeftCLM_apply_apply,
      TemperedDistribution.smulLeftCLM_apply_apply,
      SchwartzMap.smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_jpWeight_complex k)
        (hasTemperateGrowth_jpWeight_complex 1)]
    congr 2; congr 1; funext ξ
    simp only [Pi.mul_apply, ← Complex.ofReal_mul, ← jpWeight_add]
  change TemperedDistribution.smulLeftCLM ℂ (fun ξ : Rn d ↦ (jpWeight (k + 1) ξ : ℂ)) (𝓕 v) η = _
  rw [h1, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hg_mem.coeFn_toLp] with ξ hξ
  rw [hξ, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jpWeight_complex 1)]
  dsimp only [g]; simp [smul_eq_mul]; ring

/-- Helper: build a smooth compactly supported complex Schwartz bump function equal to 1 on closedBall x₀ rIn
with tsupport = closedBall x₀ rOut and 0 ≤ ‖b x‖ ≤ 1 everywhere. -/
noncomputable def complexBump {d : ℕ} (x₀ : Rn d) {rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut) :
    𝓢(Rn d, ℂ) :=
  let b : ContDiffBump x₀ := ⟨rIn, rOut, hrIn, hlt⟩
  (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

lemma complexBump_apply {d : ℕ} (x₀ : Rn d) {rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut) (x : Rn d) :
    complexBump x₀ hrIn hlt x = (((ContDiffBump.mk rIn rOut hrIn hlt : ContDiffBump x₀) x : ℝ) : ℂ) := rfl

lemma complexBump_one_of_mem_closedBall {d : ℕ} (x₀ : Rn d) {rIn rOut : ℝ}
    (hrIn : 0 < rIn) (hlt : rIn < rOut) {x : Rn d} (hx : x ∈ closedBall x₀ rIn) :
    complexBump x₀ hrIn hlt x = 1 := by
  rw [complexBump_apply]
  exact_mod_cast (ContDiffBump.mk rIn rOut hrIn hlt : ContDiffBump x₀).one_of_mem_closedBall hx

lemma complexBump_tsupport_subset {d : ℕ} (x₀ : Rn d) {rIn rOut : ℝ}
    (hrIn : 0 < rIn) (hlt : rIn < rOut) :
    tsupport (complexBump x₀ hrIn hlt : Rn d → ℂ) ⊆ closedBall x₀ rOut := by
  have h1 : Function.support (complexBump x₀ hrIn hlt : Rn d → ℂ) =
      Function.support (ContDiffBump.mk rIn rOut hrIn hlt : ContDiffBump x₀) := by
    ext x; simp [Function.mem_support, complexBump_apply]
  unfold tsupport
  rw [h1]
  exact ((ContDiffBump.mk rIn rOut hrIn hlt : ContDiffBump x₀).tsupport_eq).subset

lemma complexBump_hasCompactSupport {d : ℕ} (x₀ : Rn d) {rIn rOut : ℝ}
    (hrIn : 0 < rIn) (hlt : rIn < rOut) :
    HasCompactSupport (complexBump x₀ hrIn hlt : Rn d → ℂ) :=
  ((ContDiffBump.mk rIn rOut hrIn hlt : ContDiffBump x₀).hasCompactSupport.comp_left Complex.ofReal_zero)

lemma complexBump_norm_le_one {d : ℕ} (x₀ : Rn d) {rIn rOut : ℝ}
    (hrIn : 0 < rIn) (hlt : rIn < rOut) (x : Rn d) :
    ‖complexBump x₀ hrIn hlt x‖ ≤ 1 := by
  rw [complexBump_apply, Complex.norm_real,
    Real.norm_of_nonneg (ContDiffBump.mk rIn rOut hrIn hlt : ContDiffBump x₀).nonneg]
  exact (ContDiffBump.mk rIn rOut hrIn hlt : ContDiffBump x₀).le_one

lemma smul_eq_self_of_eq_one_on_tsupport {d : ℕ} (ψ φ : 𝓢(Rn d, ℂ))
    (h1 : ∀ x ∈ tsupport (φ : Rn d → ℂ), ψ x = 1) (T : 𝓢'(Rn d, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (ψ : Rn d → ℂ)
      (TemperedDistribution.smulLeftCLM ℂ (φ : Rn d → ℂ) T) =
      TemperedDistribution.smulLeftCLM ℂ (φ : Rn d → ℂ) T := by
  rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply φ.hasTemperateGrowth ψ.hasTemperateGrowth]
  congr 2; funext x
  simp only [Pi.mul_apply]
  by_cases hx : x ∈ tsupport (φ : Rn d → ℂ)
  · rw [h1 x hx, mul_one]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

lemma schwartzListDeriv_eq_on_open {d : ℕ} {U : Set (Rn d)} (hU : IsOpen U)
    (L : List (Fin d)) {f g : 𝓢(Rn d, ℂ)} (hfg : ∀ x ∈ U, f x = g x) :
    ∀ x ∈ U, schwartzListDeriv L f x = schwartzListDeriv L g x := by
  induction L with
  | nil => exact hfg
  | cons i L ih =>
    intro x hx
    have hev : (schwartzListDeriv L f : Rn d → ℂ) =ᶠ[𝓝 x] (schwartzListDeriv L g : Rn d → ℂ) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih y hy
    simp only [schwartzListDeriv_cons, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [hev.fderiv_eq]

lemma smul_distListDeriv_eq_self_of_eq_one_on_open {d : ℕ} {U : Set (Rn d)} (hU : IsOpen U)
    (ψ φ : 𝓢(Rn d, ℂ)) (hsub : tsupport (φ : Rn d → ℂ) ⊆ U)
    (h1 : ∀ x ∈ U, ψ x = 1) (L : List (Fin d)) (T : 𝓢'(Rn d, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (ψ : Rn d → ℂ)
      (distListDeriv L (TemperedDistribution.smulLeftCLM ℂ (φ : Rn d → ℂ) T)) =
      distListDeriv L (TemperedDistribution.smulLeftCLM ℂ (φ : Rn d → ℂ) T) := by
  ext η
  simp only [TemperedDistribution.smulLeftCLM_apply_apply, distListDeriv_apply_apply]
  congr 1; congr 1
  ext x
  simp only [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth, smul_eq_mul]
  by_cases hx : x ∈ tsupport (φ : Rn d → ℂ)
  · congr 1
    exact schwartzListDeriv_eq_on_open hU L.reverse
      (fun y hy ↦ by simp [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth, h1 y hy])
      x (hsub hx)
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]

/-- Helper: finite sum of Sobolev elements is Sobolev. -/
lemma memSobolev_finsetSum {d : ℕ} {ι : Type*} (s : Finset ι) (r : ℝ)
    (u : ι → 𝓢'(Rn d, ℂ)) (hu : ∀ i ∈ s, MemSobolev r 2 (u i)) :
    MemSobolev r 2 (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

/-- Helper: triangle inequality for a finite sum of Sobolev elements. -/
lemma sobolevNorm_finsetSum_le {d : ℕ} {ι : Type*} (s : Finset ι) (r : ℝ)
    (u : ι → 𝓢'(Rn d, ℂ)) (hu : ∀ i, MemSobolev r 2 (u i))
    (hsum : MemSobolev r 2 (∑ i ∈ s, u i)) :
    sobolevNorm r hsum ≤ ∑ i ∈ s, sobolevNorm r (hu i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    conv_rhs => rw [Finset.sum_empty]
    have h0 : sobolevNorm r hsum = sobolevNorm r (by simp : MemSobolev r 2 (0 : 𝓢'(Rn d, ℂ))) :=
      sobolevNorm_congr r (Finset.sum_empty) hsum _
    rw [h0, sobolevNorm_zero]
  | insert a s ha ih =>
    have hs : MemSobolev r 2 (∑ i ∈ s, u i) := memSobolev_finsetSum s r u fun i _ ↦ hu i
    conv_rhs => rw [Finset.sum_insert ha]
    calc sobolevNorm r hsum
        = sobolevNorm r ((hu a).add hs) := sobolevNorm_congr r (Finset.sum_insert ha) hsum _
      _ ≤ sobolevNorm r (hu a) + sobolevNorm r hs := sobolevNorm_add_le r (hu a) hs
      _ ≤ sobolevNorm r (hu a) + ∑ i ∈ s, sobolevNorm r (hu i) := by linarith [ih hs]

/-- Helper: list sum of Sobolev elements is Sobolev. -/
lemma memSobolev_listSum {d : ℕ} (l : List (𝓢'(Rn d, ℂ))) (r : ℝ)
    (hl : ∀ T ∈ l, MemSobolev r 2 T) :
    MemSobolev r 2 l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons]
    exact (hl a (List.mem_cons_self ..)).add (ih fun T hT ↦ hl T (List.mem_cons_of_mem a hT))

/-- Helper: choose δ > 0 with 3 * δ < ρ_k so principal coefficients oscillate by ≤ η_small on closedBall x₀ (2 * δ). -/
lemma exists_small_ball_for_principal_coeffs {d m : ℕ} (D : DiffOp d m) (x₀ : Rn d)
    {ρ_k η_small : ℝ} (hρ_pos : 0 < ρ_k) (hη_pos : 0 < η_small) :
    ∃ δ > 0, 3 * δ < ρ_k ∧
      ∀ α ∈ principalMultiIndexFinset d m, ∀ x ∈ closedBall x₀ (2 * δ),
        ‖D.coeff α x - D.coeff α x₀‖ ≤ η_small := by
  have hcont_all : ∀ α ∈ principalMultiIndexFinset d m,
      ∃ δ_α > 0, ∀ x ∈ closedBall x₀ (2 * δ_α), ‖D.coeff α x - D.coeff α x₀‖ ≤ η_small := by
    intro α hα
    have hc : ContinuousAt (D.coeff α) x₀ :=
      (D.smooth_coeff α (mem_principalMultiIndexFinset.mp hα).le).continuous.continuousAt
    obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousAt_iff.mp hc η_small hη_pos
    refine ⟨δ' / 3, by linarith, fun x hx ↦ ?_⟩
    have hlt : dist x x₀ < δ' := by
      have : dist x x₀ ≤ 2 * (δ' / 3) := mem_closedBall.mp hx
      linarith
    rw [← dist_eq_norm]
    exact (hδ' hlt).le
  have hfin : ∀ t : Finset (Fin d → ℕ), t ⊆ principalMultiIndexFinset d m →
      ∃ δ₀ > 0, ∀ α ∈ t, ∀ x ∈ closedBall x₀ (2 * δ₀), ‖D.coeff α x - D.coeff α x₀‖ ≤ η_small := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; exact ⟨1, zero_lt_one, by simp⟩
    | insert a s ha ih =>
      intro hsub
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := ih ((Finset.subset_insert a s).trans hsub)
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hcont_all a (hsub (Finset.mem_insert_self a s))
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun α hα x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hα with rfl | hαs
      · exact hδ₂ x (closedBall_subset_closedBall (by linarith [min_le_right δ₁ δ₂]) hx)
      · exact hδ₁ α hαs x (closedBall_subset_closedBall (by linarith [min_le_left δ₁ δ₂]) hx)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hfin (principalMultiIndexFinset d m) Finset.Subset.rfl
  refine ⟨min δ₀ (ρ_k / 4), lt_min hδ₀_pos (by linarith), ?_, fun α hα x hx ↦ ?_⟩
  · have : min δ₀ (ρ_k / 4) ≤ ρ_k / 4 := min_le_right _ _
    linarith
  · exact hδ₀ α hα x (closedBall_subset_closedBall (by linarith [min_le_left δ₀ (ρ_k / 4)]) hx)

/-- Pure perturbation + mollifier absorption step:
if P₀(x₀, ∂) v + ∑_{|α|=m} b_α ∂^α v = w ∈ H^(k+1-m) with sup |b_α| small enough, then v ∈ H^(k+1). -/
lemma mollifier_absorption_step {d m : ℕ} (hm : 1 ≤ m)
    {D : DiffOp d m} {x₀ : Rn d} {k : ℤ}
    {C₁ C_top η_small : ℝ} (hC₁_pos : 0 < C₁) (hCtop_nn : 0 ≤ C_top) (hη_pos : 0 < η_small)
    (hEll_bd : ∀ (k' : ℝ) (w : 𝓢'(Rn d, ℂ)) (hw : MemSobolev (k' + 1) 2 w)
      (hPw : MemSobolev (k' + 1 - (m : ℝ)) 2 (frozenPrincipalOp D x₀ w)),
      sobolevNorm (k' + 1) hw ≤
        C₁ * sobolevNorm (k' + 1 - (m : ℝ)) hPw +
        C₁ * sobolevNorm (k' + 1 - (m : ℝ)) (hw.mono (by linarith [Nat.cast_nonneg (α := ℝ) m])))
    (hSmall : ∀ (b : 𝓢(Rn d, ℂ)) (η : ℝ), (∀ x, ‖b x‖ ≤ η) → 0 ≤ η →
      ∃ C_low : ℝ, 0 ≤ C_low ∧ ∀ (u : 𝓢'(Rn d, ℂ)) (hu : MemSobolev ((k + 1 - (m : ℤ) : ℤ) : ℝ) 2 u),
        ∃ hbu : MemSobolev ((k + 1 - (m : ℤ) : ℤ) : ℝ) 2 (TemperedDistribution.smulLeftCLM ℂ (b : Rn d → ℂ) u),
          sobolevNorm ((k + 1 - (m : ℤ) : ℤ) : ℝ) hbu ≤
            C_top * η * sobolevNorm ((k + 1 - (m : ℤ) : ℤ) : ℝ) hu +
            C_low * sobolevNorm (((k + 1 - (m : ℤ) : ℤ) : ℝ) - 1) (hu.mono (by linarith)))
    (habsorb_cond : C₁ * (((principalMultiIndexFinset d m).card : ℝ) * (C_top * η_small * (2 * π) ^ m)) ≤ 1 / 2)
    {v w_rhs : 𝓢'(Rn d, ℂ)} (hv_mem : MemSobolev (k : ℝ) 2 v)
    (hw_mem : MemSobolev ((k + 1 - (m : ℤ) : ℤ) : ℝ) 2 w_rhs)
    (b_coeff : {α // α ∈ principalMultiIndexFinset d m} → 𝓢(Rn d, ℂ))
    (hb_bound : ∀ α x, ‖b_coeff α x‖ ≤ η_small)
    (hsplit : w_rhs = frozenPrincipalOp D x₀ v +
      ∑ α ∈ (principalMultiIndexFinset d m).attach,
        TemperedDistribution.smulLeftCLM ℂ ((b_coeff α : 𝓢(Rn d, ℂ)) : Rn d → ℂ)
          (distPartialDeriv α.1 v)) :
    MemSobolev ((k : ℝ) + 1) 2 v := by
  let r : ℤ := k + 1 - (m : ℤ)
  have hr_cast : (r : ℝ) = (k : ℝ) + 1 - (m : ℝ) := by dsimp only [r]; push_cast; ring
  have hr_le_k : (r : ℝ) ≤ (k : ℝ) := by
    rw [hr_cast]
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hsmall_each : ∀ α : {α // α ∈ principalMultiIndexFinset d m},
      ∃ C_low_α : ℝ, 0 ≤ C_low_α ∧ ∀ (w : 𝓢'(Rn d, ℂ)) (hw : MemSobolev (r : ℝ) 2 w),
        ∃ hbw : MemSobolev (r : ℝ) 2
          (TemperedDistribution.smulLeftCLM ℂ ((b_coeff α : 𝓢(Rn d, ℂ)) : Rn d → ℂ) w),
          sobolevNorm (r : ℝ) hbw ≤
            C_top * η_small * sobolevNorm (r : ℝ) hw +
            C_low_α * sobolevNorm ((r : ℝ) - 1) (hw.mono (by linarith)) :=
    fun α ↦ hSmall (b_coeff α) η_small (hb_bound α) hη_pos.le
  choose C_low_α hClow_α_nn hsmall_α using hsmall_each
  have hcomm_each : ∀ α : {α // α ∈ principalMultiIndexFinset d m},
      ∃ C_comm_α : ℝ, 0 ≤ C_comm_α ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∀ (w : 𝓢'(Rn d, ℂ)) (hw : MemSobolev ((r : ℝ) - 1) 2 w),
          ∃ hcm : MemSobolev (r : ℝ) 2
            (mollifierCLM ε (TemperedDistribution.smulLeftCLM ℂ ((b_coeff α : 𝓢(Rn d, ℂ)) : Rn d → ℂ) w) -
             TemperedDistribution.smulLeftCLM ℂ ((b_coeff α : 𝓢(Rn d, ℂ)) : Rn d → ℂ) (mollifierCLM ε w)),
          sobolevNorm (r : ℝ) hcm ≤ C_comm_α * sobolevNorm ((r : ℝ) - 1) hw :=
    fun α ↦ mollifier_commutator_bound (r : ℝ) (b_coeff α)
  choose C_comm_α hCcomm_α_nn hcomm_α using hcomm_each
  let S_const : ℝ := ∑ α ∈ (principalMultiIndexFinset d m).attach, (C_low_α α + C_comm_α α)
  have hS_nn : 0 ≤ S_const :=
    Finset.sum_nonneg fun α _ ↦ add_nonneg (hClow_α_nn α) (hCcomm_α_nn α)
  let K_rhs : ℝ :=
    C₁ * sobolevNorm (r : ℝ) hw_mem +
    C₁ * sobolevNorm (k : ℝ) hv_mem +
    C₁ * (2 * π) ^ m * sobolevNorm (k : ℝ) hv_mem * S_const
  have hKrhs_nn : 0 ≤ K_rhs := by
    have h1 := mul_nonneg hC₁_pos.le (sobolevNorm_nonneg (r : ℝ) hw_mem)
    have h2 := mul_nonneg hC₁_pos.le (sobolevNorm_nonneg (k : ℝ) hv_mem)
    have h3 : 0 ≤ (2 * π) ^ m := pow_nonneg (by positivity) m
    have h4 := mul_nonneg (mul_nonneg (mul_nonneg hC₁_pos.le h3) (sobolevNorm_nonneg (k : ℝ) hv_mem)) hS_nn
    dsimp only [K_rhs]
    linarith
  refine memSobolev_succ_of_uniform_mollifier_bound (B := 2 * K_rhs) (by linarith) hv_mem fun n ↦ ?_
  set ε : ℝ := ((n : ℝ) + 1)⁻¹
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  set hMv : MemSobolev ((k : ℝ) + 1) 2 (mollifierCLM ε v) := mollifier_memSobolev_succ hε0 hε1 hv_mem
  have hPMv_mem : MemSobolev ((k : ℝ) + 1 - (m : ℝ)) 2 (frozenPrincipalOp D x₀ (mollifierCLM ε v)) := by
    unfold frozenPrincipalOp
    rw [sum_apply]
    refine memSobolev_finsetSum (principalMultiIndexFinset d m) ((k : ℝ) + 1 - (m : ℝ)) _ fun α hα ↦ ?_
    rw [smul_apply]
    have hd_m := memSobolev_distListDeriv (multiIndexList α) hMv
    rw [length_multiIndexList, mem_principalMultiIndexFinset.mp hα] at hd_m
    exact hd_m.smul (D.coeff α x₀)
  have hell := hEll_bd (k : ℝ) (mollifierCLM ε v) hMv hPMv_mem
  have hMv_mono : sobolevNorm ((k : ℝ) + 1 - (m : ℝ))
      (hMv.mono (by linarith [Nat.cast_nonneg (α := ℝ) m])) ≤ sobolevNorm (k : ℝ) hv_mem := by
    obtain ⟨hMv_k, hMv_k_le⟩ := sobolevNorm_mollifier_le (ε := ε) hv_mem
    have hle : (k : ℝ) + 1 - (m : ℝ) ≤ (k : ℝ) := by rw [← hr_cast]; exact hr_le_k
    have h1 : sobolevNorm ((k : ℝ) + 1 - (m : ℝ)) (hMv.mono (by linarith [Nat.cast_nonneg (α := ℝ) m])) ≤
        sobolevNorm (k : ℝ) hMv_k := by
      rw [sobolevNorm_congr ((k : ℝ) + 1 - (m : ℝ)) rfl _ (hMv_k.mono hle)]
      exact sobolevNorm_mono hle hMv_k
    exact h1.trans hMv_k_le
  have hPMv_eq : frozenPrincipalOp D x₀ (mollifierCLM ε v) =
      mollifierCLM ε w_rhs -
      ∑ α ∈ (principalMultiIndexFinset d m).attach,
        (TemperedDistribution.smulLeftCLM ℂ ((b_coeff α : 𝓢(Rn d, ℂ)) : Rn d → ℂ)
            (distPartialDeriv α.1 (mollifierCLM ε v)) +
         (mollifierCLM ε (TemperedDistribution.smulLeftCLM ℂ ((b_coeff α : 𝓢(Rn d, ℂ)) : Rn d → ℂ)
            (distPartialDeriv α.1 v)) -
          TemperedDistribution.smulLeftCLM ℂ ((b_coeff α : 𝓢(Rn d, ℂ)) : Rn d → ℂ)
            (mollifierCLM ε (distPartialDeriv α.1 v)))) := by
    rw [← mollifier_comm_frozenPrincipalOp]
    have hP_eq : frozenPrincipalOp D x₀ v = w_rhs -
        ∑ α ∈ (principalMultiIndexFinset d m).attach,
          TemperedDistribution.smulLeftCLM ℂ ((b_coeff α : 𝓢(Rn d, ℂ)) : Rn d → ℂ)
            (distPartialDeriv α.1 v) := by
      rw [hsplit]; abel
    rw [hP_eq, map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hcd : mollifierCLM ε (distPartialDeriv α.1 v) = distPartialDeriv α.1 (mollifierCLM ε v) :=
      mollifier_comm_distListDeriv ε (multiIndexList α.1) v
    rw [hcd]; abel
  have hterm_α : ∀ α : {α // α ∈ principalMultiIndexFinset d m},
      ∃ hT : MemSobolev (r : ℝ) 2
        (TemperedDistribution.smulLeftCLM ℂ ((b_coeff α : 𝓢(Rn d, ℂ)) : Rn d → ℂ)
            (distPartialDeriv α.1 (mollifierCLM ε v)) +
         (mollifierCLM ε (TemperedDistribution.smulLeftCLM ℂ ((b_coeff α : 𝓢(Rn d, ℂ)) : Rn d → ℂ)
            (distPartialDeriv α.1 v)) -
          TemperedDistribution.smulLeftCLM ℂ ((b_coeff α : 𝓢(Rn d, ℂ)) : Rn d → ℂ)
            (mollifierCLM ε (distPartialDeriv α.1 v)))),
      sobolevNorm (r : ℝ) hT ≤
        C_top * η_small * (2 * π) ^ m * sobolevNorm ((k : ℝ) + 1) hMv +
        (C_low_α α + C_comm_α α) * (2 * π) ^ m * sobolevNorm (k : ℝ) hv_mem := by
    intro α
    have hlen : (multiIndexList α.1).length = m := by
      rw [length_multiIndexList, mem_principalMultiIndexFinset.mp α.2]
    have hdMv_mem : MemSobolev (r : ℝ) 2 (distPartialDeriv α.1 (mollifierCLM ε v)) := by
      have h1 := memSobolev_distListDeriv (multiIndexList α.1) hMv
      rwa [hlen, ← hr_cast] at h1
    have hdMv_le : sobolevNorm (r : ℝ) hdMv_mem ≤ (2 * π) ^ m * sobolevNorm ((k : ℝ) + 1) hMv := by
      have h1 := sobolevNorm_distListDeriv_le (multiIndexList α.1) hMv
      have heq : sobolevNorm (r : ℝ) hdMv_mem =
          sobolevNorm ((k : ℝ) + 1 - ((multiIndexList α.1).length : ℝ))
            (memSobolev_distListDeriv (multiIndexList α.1) hMv) :=
        sobolevNorm_congr_order (by rw [hlen, hr_cast]) _ _
      rw [heq]; simpa [hlen] using h1
    have hdMv_low_le : sobolevNorm ((r : ℝ) - 1) (hdMv_mem.mono (by linarith)) ≤
        (2 * π) ^ m * sobolevNorm (k : ℝ) hv_mem := by
      obtain ⟨hMv_k, hMv_k_le⟩ := sobolevNorm_mollifier_le (ε := ε) hv_mem
      have h1 := sobolevNorm_distListDeriv_le (multiIndexList α.1) hMv_k
      have heq : sobolevNorm ((r : ℝ) - 1) (hdMv_mem.mono (by linarith)) =
          sobolevNorm ((k : ℝ) - ((multiIndexList α.1).length : ℝ))
            (memSobolev_distListDeriv (multiIndexList α.1) hMv_k) :=
        sobolevNorm_congr_order (by rw [hlen, hr_cast]; ring) _ _
      rw [heq]
      calc sobolevNorm ((k : ℝ) - ((multiIndexList α.1).length : ℝ))
              (memSobolev_distListDeriv (multiIndexList α.1) hMv_k)
          ≤ (2 * π) ^ m * sobolevNorm (k : ℝ) hMv_k := by simpa [hlen] using h1
        _ ≤ (2 * π) ^ m * sobolevNorm (k : ℝ) hv_mem :=
            mul_le_mul_of_nonneg_left hMv_k_le (pow_nonneg (by positivity) m)
    obtain ⟨hsm_mem, hsm_le⟩ := hsmall_α α (distPartialDeriv α.1 (mollifierCLM ε v)) hdMv_mem
    have hdv_mem : MemSobolev ((r : ℝ) - 1) 2 (distPartialDeriv α.1 v) := by
      have h1 := memSobolev_distListDeriv (multiIndexList α.1) hv_mem
      rwa [hlen, show (k : ℝ) - (m : ℝ) = (r : ℝ) - 1 by rw [hr_cast]; ring] at h1
    have hdv_le : sobolevNorm ((r : ℝ) - 1) hdv_mem ≤ (2 * π) ^ m * sobolevNorm (k : ℝ) hv_mem := by
      have h1 := sobolevNorm_distListDeriv_le (multiIndexList α.1) hv_mem
      have heq : sobolevNorm ((r : ℝ) - 1) hdv_mem =
          sobolevNorm ((k : ℝ) - ((multiIndexList α.1).length : ℝ))
            (memSobolev_distListDeriv (multiIndexList α.1) hv_mem) :=
        sobolevNorm_congr_order (by rw [hlen, hr_cast]; ring) _ _
      rw [heq]; simpa [hlen] using h1
    obtain ⟨hcm_mem, hcm_le⟩ := hcomm_α α ε hε0 hε1 (distPartialDeriv α.1 v) hdv_mem
    refine ⟨hsm_mem.add hcm_mem, ?_⟩
    calc sobolevNorm (r : ℝ) (hsm_mem.add hcm_mem)
        ≤ sobolevNorm (r : ℝ) hsm_mem + sobolevNorm (r : ℝ) hcm_mem := sobolevNorm_add_le _ _ _
      _ ≤ (C_top * η_small * sobolevNorm (r : ℝ) hdMv_mem +
            C_low_α α * sobolevNorm ((r : ℝ) - 1) (hdMv_mem.mono (by linarith))) +
          C_comm_α α * sobolevNorm ((r : ℝ) - 1) hdv_mem := add_le_add hsm_le hcm_le
      _ ≤ (C_top * η_small * ((2 * π) ^ m * sobolevNorm ((k : ℝ) + 1) hMv) +
            C_low_α α * ((2 * π) ^ m * sobolevNorm (k : ℝ) hv_mem)) +
          C_comm_α α * ((2 * π) ^ m * sobolevNorm (k : ℝ) hv_mem) := by
          have := hClow_α_nn α; have := hCcomm_α_nn α; gcongr
      _ = C_top * η_small * (2 * π) ^ m * sobolevNorm ((k : ℝ) + 1) hMv +
          (C_low_α α + C_comm_α α) * (2 * π) ^ m * sobolevNorm (k : ℝ) hv_mem := by ring
  choose hTα hTα_le using hterm_α
  have hsum_α : MemSobolev (r : ℝ) 2 _ :=
    memSobolev_finsetSum (principalMultiIndexFinset d m).attach (r : ℝ) _ fun α _ ↦ hTα α
  have hsum_α_le := sobolevNorm_finsetSum_le (principalMultiIndexFinset d m).attach (r : ℝ) _ hTα hsum_α
  obtain ⟨hMw, hMw_le⟩ := sobolevNorm_mollifier_le (ε := ε) hw_mem
  have hPMv_r_le : sobolevNorm ((k : ℝ) + 1 - (m : ℝ)) hPMv_mem ≤
      sobolevNorm (r : ℝ) hw_mem +
      ((principalMultiIndexFinset d m).card : ℝ) * (C_top * η_small * (2 * π) ^ m * sobolevNorm ((k : ℝ) + 1) hMv) +
      S_const * (2 * π) ^ m * sobolevNorm (k : ℝ) hv_mem := by
    have hr_eq : sobolevNorm ((k : ℝ) + 1 - (m : ℝ)) hPMv_mem =
        sobolevNorm (r : ℝ) (hMw.sub hsum_α) := by
      unfold sobolevNorm; congr 1; apply sobolevLp_eq_of_eq
      rw [← hr_cast, hPMv_eq]
      exact sobolevLp_spec (r : ℝ) (hMw.sub hsum_α)
    rw [hr_eq]
    have htri1 := sobolevNorm_sub_le (r : ℝ) hMw hsum_α
    have hsum_bd : sobolevNorm (r : ℝ) hsum_α ≤
        ((principalMultiIndexFinset d m).card : ℝ) * (C_top * η_small * (2 * π) ^ m * sobolevNorm ((k : ℝ) + 1) hMv) +
        S_const * (2 * π) ^ m * sobolevNorm (k : ℝ) hv_mem := by
      calc sobolevNorm (r : ℝ) hsum_α
          ≤ ∑ α ∈ (principalMultiIndexFinset d m).attach, sobolevNorm (r : ℝ) (hTα α) := hsum_α_le
        _ ≤ ∑ α ∈ (principalMultiIndexFinset d m).attach,
              (C_top * η_small * (2 * π) ^ m * sobolevNorm ((k : ℝ) + 1) hMv +
               (C_low_α α + C_comm_α α) * (2 * π) ^ m * sobolevNorm (k : ℝ) hv_mem) :=
            Finset.sum_le_sum fun α _ ↦ hTα_le α
        _ = ((principalMultiIndexFinset d m).card : ℝ) * (C_top * η_small * (2 * π) ^ m * sobolevNorm ((k : ℝ) + 1) hMv) +
            S_const * (2 * π) ^ m * sobolevNorm (k : ℝ) hv_mem := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
              ← Finset.sum_mul, S_const]
    linarith
  have habsorb_mul : C₁ * (((principalMultiIndexFinset d m).card : ℝ) *
      (C_top * η_small * (2 * π) ^ m * sobolevNorm ((k : ℝ) + 1) hMv)) ≤
      (1 / 2) * sobolevNorm ((k : ℝ) + 1) hMv := by
    have := mul_le_mul_of_nonneg_right habsorb_cond (sobolevNorm_nonneg ((k : ℝ) + 1) hMv)
    linarith
  have hfinal_ineq : sobolevNorm ((k : ℝ) + 1) hMv ≤ (1 / 2) * sobolevNorm ((k : ℝ) + 1) hMv + K_rhs := by
    have hmul_P := mul_le_mul_of_nonneg_left hPMv_r_le hC₁_pos.le
    have hmul_M := mul_le_mul_of_nonneg_left hMv_mono hC₁_pos.le
    dsimp only [K_rhs]
    linarith
  linarith

/-- One-step local Sobolev boost: for m >= 1, if u = φ_k * f in H^k around x₀, then φ_(k+1) * f in H^(k+1). -/
lemma local_sobolev_step {d m : ℕ} (hd : 0 < d) (hm : 1 ≤ m)
    {D : DiffOp d m} (hEll : D.IsElliptic) {f : 𝓢'(Rn d, ℂ)}
    {G : Rn d → ℂ} (hG_smooth : ContDiff ℝ ∞ G)
    (hdist : ∀ (η : 𝓢(Rn d, ℂ)) (hη : HasCompactSupport (η : Rn d → ℂ)),
      f (formalTranspose D η hη) = ∫ x, η x * G x)
    (x₀ : Rn d) (k : ℤ)
    {ρ_k : ℝ} (hρ_pos : 0 < ρ_k) (φ_k : 𝓢(Rn d, ℂ))
    (hφk_one : ∀ x ∈ ball x₀ ρ_k, φ_k x = 1)
    (hφk_mem : MemSobolev (k : ℝ) 2 (TemperedDistribution.smulLeftCLM ℂ (φ_k : Rn d → ℂ) f)) :
    ∃ (ρ_next : ℝ) (_ : 0 < ρ_next) (φ_next : 𝓢(Rn d, ℂ)),
      (∀ x ∈ ball x₀ ρ_next, φ_next x = 1) ∧
      MemSobolev ((k : ℝ) + 1) 2 (TemperedDistribution.smulLeftCLM ℂ (φ_next : Rn d → ℂ) f) := by
  let r : ℤ := k + 1 - (m : ℤ)
  have hr_cast : (r : ℝ) = (k : ℝ) + 1 - (m : ℝ) := by dsimp only [r]; push_cast; ring
  obtain ⟨C₁, hC₁_pos, hEll_bd⟩ := frozenPrincipalOp_elliptic_bound hd D hEll x₀
  obtain ⟨C_top, hCtop_nn, hSmall⟩ := small_coeff_mul_int (d := d) r
  let N_prin : ℕ := (principalMultiIndexFinset d m).card
  let denom : ℝ := C₁ * (C_top + 1) * (2 * π) ^ m * ((N_prin : ℝ) + 1)
  have hdenom_pos : 0 < denom := by dsimp only [denom]; positivity
  let η_small : ℝ := (2 * denom)⁻¹
  have hη_pos : 0 < η_small := by positivity
  obtain ⟨δ, hδ_pos, h3δ, hsmall_coeff⟩ :=
    exists_small_ball_for_principal_coeffs D x₀ hρ_pos hη_pos
  -- Construct cutoffs ψ (1 on closedBall (3/2 * δ), supp in closedBall (2 * δ))
  -- and φ_next (1 on closedBall (δ / 2), supp in closedBall δ)
  let ψ : 𝓢(Rn d, ℂ) := complexBump x₀ (show 0 < 3 / 2 * δ by linarith) (show 3 / 2 * δ < 2 * δ by linarith)
  let φ_next : 𝓢(Rn d, ℂ) := complexBump x₀ (show 0 < δ / 2 by linarith) (show δ / 2 < δ by linarith)
  have hψ_cpt : HasCompactSupport (ψ : Rn d → ℂ) := complexBump_hasCompactSupport x₀ _ _
  have hψ_supp : tsupport (ψ : Rn d → ℂ) ⊆ closedBall x₀ (2 * δ) := complexBump_tsupport_subset x₀ _ _
  have hψ_one : ∀ x ∈ ball x₀ (3 / 2 * δ), ψ x = 1 :=
    fun x hx ↦ complexBump_one_of_mem_closedBall x₀ _ _ (ball_subset_closedBall hx)
  have hψ_le_one : ∀ x, ‖ψ x‖ ≤ 1 := complexBump_norm_le_one x₀ _ _
  have hφn_cpt : HasCompactSupport (φ_next : Rn d → ℂ) := complexBump_hasCompactSupport x₀ _ _
  have hφn_supp : tsupport (φ_next : Rn d → ℂ) ⊆ closedBall x₀ δ := complexBump_tsupport_subset x₀ _ _
  have hφn_one : ∀ x ∈ ball x₀ (δ / 2), φ_next x = 1 :=
    fun x hx ↦ complexBump_one_of_mem_closedBall x₀ _ _ (ball_subset_closedBall hx)
  have hφn_sub_ball32 : tsupport (φ_next : Rn d → ℂ) ⊆ ball x₀ (3 / 2 * δ) :=
    hφn_supp.trans (closedBall_subset_ball (by linarith))
  have hφn_sub_ballρ : tsupport (φ_next : Rn d → ℂ) ⊆ ball x₀ ρ_k :=
    hφn_supp.trans (closedBall_subset_ball (by linarith))
  refine ⟨δ / 2, by linarith, φ_next, hφn_one, ?_⟩
  let u_loc : 𝓢'(Rn d, ℂ) := TemperedDistribution.smulLeftCLM ℂ (φ_k : Rn d → ℂ) f
  let v : 𝓢'(Rn d, ℂ) := TemperedDistribution.smulLeftCLM ℂ (φ_next : Rn d → ℂ) f
  have hv_eq : v = TemperedDistribution.smulLeftCLM ℂ (φ_next : Rn d → ℂ) u_loc := by
    dsimp only [v, u_loc]
    rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply φ_k.hasTemperateGrowth φ_next.hasTemperateGrowth]
    congr 2; funext x; simp only [Pi.mul_apply]
    by_cases hx : x ∈ tsupport (φ_next : Rn d → ℂ)
    · rw [hφk_one x (hφn_sub_ballρ hx), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  obtain ⟨_, _, hmul_φn⟩ := schwartz_mul_sobolev_bound (k : ℝ) φ_next
  obtain ⟨hv_mem', _⟩ := hmul_φn u_loc hφk_mem
  have hv_mem : MemSobolev (k : ℝ) 2 v := by rwa [hv_eq]
  -- Define localized smooth coefficients a_loc α = ψ * D.coeff α as Schwartz functions
  let a_loc : ∀ α ∈ multiIndexFinset d m, 𝓢(Rn d, ℂ) := fun α hα ↦
    (hψ_cpt.mul_right (f' := D.coeff α)).toSchwartzMap
      ((ψ.smooth ⊤).mul (D.smooth_coeff α (mem_multiIndexFinset.mp hα)))
  -- Define localized operator D_loc on 𝓢'
  let D_loc : 𝓢'(Rn d, ℂ) →L[ℂ] 𝓢'(Rn d, ℂ) :=
    ∑ α ∈ (multiIndexFinset d m).attach,
      (TemperedDistribution.smulLeftCLM ℂ ((a_loc α.1 α.2 : 𝓢(Rn d, ℂ)) : Rn d → ℂ)).comp
        (distPartialDeriv α.1)
  -- Step A: φ_next • (D_loc u_loc) = (φ_next * G : 𝓢')
  let φG : 𝓢(Rn d, ℂ) := (hφn_cpt.mul_right (f' := G)).toSchwartzMap ((φ_next.smooth ⊤).mul hG_smooth)
  have hφ_Dloc_eq : TemperedDistribution.smulLeftCLM ℂ (φ_next : Rn d → ℂ) (D_loc u_loc) =
      (φG : 𝓢'(Rn d, ℂ)) := by
    ext η
    rw [TemperedDistribution.smulLeftCLM_apply_apply, SchwartzMap.coe_apply]
    set φη : 𝓢(Rn d, ℂ) := SchwartzMap.smulLeftCLM ℂ (φ_next : Rn d → ℂ) η
    have hφη_cpt : HasCompactSupport (φη : Rn d → ℂ) := by
      have heq : (φη : Rn d → ℂ) = fun x ↦ φ_next x * η x := by
        ext x; simp [φη, SchwartzMap.smulLeftCLM_apply_apply φ_next.hasTemperateGrowth]
      rw [heq]; exact hφn_cpt.mul_right
    have hlhs : D_loc u_loc φη = f (formalTranspose D φη hφη_cpt) := by
      dsimp only [D_loc, u_loc]
      rw [sum_apply, sum_apply]
      unfold formalTranspose
      rw [map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [ContinuousLinearMap.comp_apply, TemperedDistribution.smulLeftCLM_apply_apply,
        distPartialDeriv, distListDeriv_apply_apply, length_multiIndexList,
        schwartzListDeriv_reverse, TemperedDistribution.smulLeftCLM_apply_apply, map_smul]
      congr 2
      ext x
      rw [SchwartzMap.smulLeftCLM_apply_apply φ_k.hasTemperateGrowth, smul_eq_mul]
      have hsupp_term : tsupport (SchwartzMap.smulLeftCLM ℂ ((a_loc α.1 α.2 : 𝓢(Rn d, ℂ)) : Rn d → ℂ) φη : Rn d → ℂ) ⊆
          ball x₀ ρ_k := by
        have h1 : (SchwartzMap.smulLeftCLM ℂ ((a_loc α.1 α.2 : 𝓢(Rn d, ℂ)) : Rn d → ℂ) φη : Rn d → ℂ) =
            fun y ↦ a_loc α.1 α.2 y * (φ_next y * η y) := by
          ext y
          simp [φη, SchwartzMap.smulLeftCLM_apply_apply (a_loc α.1 α.2).hasTemperateGrowth,
            SchwartzMap.smulLeftCLM_apply_apply φ_next.hasTemperateGrowth]
        rw [h1]
        refine (tsupport_mul_subset_right.trans tsupport_mul_subset_left).trans hφn_sub_ballρ
      have hsame_fun : SchwartzMap.smulLeftCLM ℂ ((a_loc α.1 α.2 : 𝓢(Rn d, ℂ)) : Rn d → ℂ) φη =
          ((hφη_cpt.mul_left (f := D.coeff α.1)).toSchwartzMap
            ((D.smooth_coeff α.1 (mem_multiIndexFinset.mp α.2)).mul (φη.smooth ⊤))) := by
        ext y
        rw [SchwartzMap.smulLeftCLM_apply_apply (a_loc α.1 α.2).hasTemperateGrowth, smul_eq_mul]
        change (ψ y * D.coeff α.1 y) * φη y = D.coeff α.1 y * φη y
        by_cases hy : y ∈ tsupport (φ_next : Rn d → ℂ)
        · rw [hψ_one y (hφn_sub_ball32 hy), one_mul]
        · have hφη0 : φη y = 0 := by
            simp [φη, SchwartzMap.smulLeftCLM_apply_apply φ_next.hasTemperateGrowth,
              image_eq_zero_of_notMem_tsupport hy]
          rw [hφη0, mul_zero, mul_zero]
      rw [hsame_fun]
      set g_α : 𝓢(Rn d, ℂ) := (hφη_cpt.mul_left (f := D.coeff α.1)).toSchwartzMap
        ((D.smooth_coeff α.1 (mem_multiIndexFinset.mp α.2)).mul (φη.smooth ⊤))
      have htsupp_g : tsupport (g_α : Rn d → ℂ) ⊆ ball x₀ ρ_k := by
        rw [← hsame_fun]; exact hsupp_term
      have htsupp_d : tsupport (schwartzPartialDeriv α.1 g_α : Rn d → ℂ) ⊆ ball x₀ ρ_k := by
        have hlist_tsupp : ∀ (L : List (Fin d)) (h : 𝓢(Rn d, ℂ)),
            tsupport (schwartzListDeriv L h : Rn d → ℂ) ⊆ tsupport (h : Rn d → ℂ) := by
          intro L h
          induction L with
          | nil => exact Subset.rfl
          | cons i L ih =>
            rw [schwartzListDeriv_cons]
            exact (tsupport_lineDeriv_subset _ _).trans ih
        exact (hlist_tsupp _ _).trans htsupp_g
      by_cases hx : x ∈ tsupport (schwartzPartialDeriv α.1 g_α : Rn d → ℂ)
      · rw [hφk_one x (htsupp_d hx), one_mul]; rfl
      · have h0 := image_eq_zero_of_notMem_tsupport hx
        change φ_k x * schwartzPartialDeriv α.1 g_α x = schwartzPartialDeriv α.1 g_α x
        rw [h0, mul_zero]
    rw [hlhs, hdist φη hφη_cpt]
    congr 1; ext x
    simp only [φη, φG, SchwartzMap.smulLeftCLM_apply_apply φ_next.hasTemperateGrowth, smul_eq_mul]
    change (φ_next x * η x) * G x = η x * (φ_next x * G x)
    ring
  -- Step B: D_loc v is in H^r
  have hDloc_v_mem : MemSobolev (r : ℝ) 2 (D_loc v) := by
    have hcomm_each : ∀ α : {α // α ∈ multiIndexFinset d m},
        ∃ R_α : 𝓢'(Rn d, ℂ), MemSobolev (r : ℝ) 2 R_α ∧
          TemperedDistribution.smulLeftCLM ℂ ((a_loc α.1 α.2 : 𝓢(Rn d, ℂ)) : Rn d → ℂ)
            (distPartialDeriv α.1 v) =
          TemperedDistribution.smulLeftCLM ℂ (φ_next : Rn d → ℂ)
            (TemperedDistribution.smulLeftCLM ℂ ((a_loc α.1 α.2 : 𝓢(Rn d, ℂ)) : Rn d → ℂ)
              (distPartialDeriv α.1 u_loc)) + R_α := by
      intro α
      obtain ⟨terms, hterms, hcomm⟩ := distListDeriv_smul_commutator (multiIndexList α.1) φ_next
      let R_α : 𝓢'(Rn d, ℂ) := TemperedDistribution.smulLeftCLM ℂ ((a_loc α.1 α.2 : 𝓢(Rn d, ℂ)) : Rn d → ℂ)
        ((terms.map fun p ↦ TemperedDistribution.smulLeftCLM ℂ (p.1 : Rn d → ℂ) (distListDeriv p.2 u_loc)).sum)
      refine ⟨R_α, ?_, ?_⟩
      · have hlist_mem : MemSobolev (r : ℝ) 2
            ((terms.map fun p ↦ TemperedDistribution.smulLeftCLM ℂ (p.1 : Rn d → ℂ) (distListDeriv p.2 u_loc)).sum) := by
          refine memSobolev_listSum _ (r : ℝ) fun T hT ↦ ?_
          rw [List.mem_map] at hT
          obtain ⟨p, hp, rfl⟩ := hT
          have hlen_lt : p.2.length < m := by
            have h1 := (hterms p hp).2
            rw [length_multiIndexList] at h1
            exact lt_of_lt_of_le h1 (mem_multiIndexFinset.mp α.2)
          have hsub_ge : (r : ℝ) ≤ (k : ℝ) - (p.2.length : ℝ) := by
            rw [hr_cast]
            have : (p.2.length : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlen_lt
            linarith
          have hd_mem : MemSobolev (r : ℝ) 2 (distListDeriv p.2 u_loc) :=
            (memSobolev_distListDeriv p.2 hφk_mem).mono hsub_ge
          obtain ⟨_, _, hmul_p⟩ := schwartz_mul_sobolev_bound (r : ℝ) p.1
          exact (hmul_p _ hd_mem).1
        obtain ⟨_, _, hmul_a⟩ := schwartz_mul_sobolev_bound (r : ℝ) (a_loc α.1 α.2)
        exact (hmul_a _ hlist_mem).1
      · rw [hv_eq]
        unfold distPartialDeriv
        rw [hcomm u_loc, map_add]
        congr 1
        rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply φ_next.hasTemperateGrowth (a_loc α.1 α.2).hasTemperateGrowth,
          TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (a_loc α.1 α.2).hasTemperateGrowth φ_next.hasTemperateGrowth]
        congr 2; funext x; simp [Pi.mul_apply, mul_comm]
    choose R_α hR_mem hR_eq using hcomm_each
    have hDloc_decomp : D_loc v = (φG : 𝓢'(Rn d, ℂ)) + ∑ α ∈ (multiIndexFinset d m).attach, R_α α := by
      rw [← hφ_Dloc_eq]
      dsimp only [D_loc]
      rw [sum_apply, sum_apply, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ hR_eq α
    rw [hDloc_decomp]
    exact (φG.memSobolev (s := (r : ℝ)) (p := 2)).add
      (memSobolev_finsetSum _ (r : ℝ) R_α fun α _ ↦ hR_mem α)
  -- Step C: Decompose D_loc v = frozenPrincipalOp D x₀ v + R_m + L_low
  let b_coeff : {α // α ∈ principalMultiIndexFinset d m} → 𝓢(Rn d, ℂ) := fun α ↦
    (hψ_cpt.mul_right (f' := fun x ↦ D.coeff α.1 x - D.coeff α.1 x₀)).toSchwartzMap
      ((ψ.smooth ⊤).mul ((D.smooth_coeff α.1 (mem_principalMultiIndexFinset.mp α.2).le).sub contDiff_const))
  have hb_bound : ∀ α (x : Rn d), ‖b_coeff α x‖ ≤ η_small := by
    intro α x
    change ‖ψ x * (D.coeff α.1 x - D.coeff α.1 x₀)‖ ≤ η_small
    by_cases hx : x ∈ tsupport (ψ : Rn d → ℂ)
    · rw [norm_mul]
      calc ‖ψ x‖ * ‖D.coeff α.1 x - D.coeff α.1 x₀‖
          ≤ 1 * η_small := mul_le_mul (hψ_le_one x) (hsmall_coeff α.1 α.2 x (hψ_supp hx)) (norm_nonneg _) zero_le_one
        _ = η_small := one_mul _
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, norm_zero]
      exact hη_pos.le
  let lowerFinset : Finset (Fin d → ℕ) := (multiIndexFinset d m).filter fun α ↦ ∑ i, α i < m
  let L_low : 𝓢'(Rn d, ℂ) :=
    ∑ α ∈ lowerFinset.attach,
      TemperedDistribution.smulLeftCLM ℂ
        ((a_loc α.1 (Finset.mem_of_mem_filter α.1 α.2) : 𝓢(Rn d, ℂ)) : Rn d → ℂ)
        (distPartialDeriv α.1 v)
  let R_m : 𝓢'(Rn d, ℂ) :=
    ∑ α ∈ (principalMultiIndexFinset d m).attach,
      TemperedDistribution.smulLeftCLM ℂ ((b_coeff α : 𝓢(Rn d, ℂ)) : Rn d → ℂ)
        (distPartialDeriv α.1 v)
  have hLlow_mem : MemSobolev (r : ℝ) 2 L_low := by
    refine memSobolev_finsetSum lowerFinset.attach (r : ℝ) _ fun α _ ↦ ?_
    have hlt : ∑ i, α.1 i < m := (Finset.mem_filter.mp α.2).2
    have hsub : (r : ℝ) ≤ (k : ℝ) - ((multiIndexList α.1).length : ℝ) := by
      rw [hr_cast, length_multiIndexList]
      have : ((∑ i, α.1 i : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
      linarith
    have hd_mem : MemSobolev (r : ℝ) 2 (distPartialDeriv α.1 v) :=
      (memSobolev_distListDeriv (multiIndexList α.1) hv_mem).mono hsub
    obtain ⟨_, _, hmul_a⟩ := schwartz_mul_sobolev_bound (r : ℝ) (a_loc α.1 (Finset.mem_of_mem_filter α.1 α.2))
    exact (hmul_a _ hd_mem).1
  have hsplit_Dloc : D_loc v = frozenPrincipalOp D x₀ v + R_m + L_low := by
    have hpart : multiIndexFinset d m = principalMultiIndexFinset d m ∪ lowerFinset := by
      ext α
      simp only [Finset.mem_union, mem_principalMultiIndexFinset, lowerFinset, Finset.mem_filter,
        mem_multiIndexFinset]
      omega
    have hdisj : Disjoint (principalMultiIndexFinset d m) lowerFinset := by
      rw [Finset.disjoint_left]
      intro α h1 h2
      have := mem_principalMultiIndexFinset.mp h1
      have := (Finset.mem_filter.mp h2).2
      omega
    dsimp only [D_loc]
    rw [sum_apply]
    have htop_eq : ∀ α : {α // α ∈ principalMultiIndexFinset d m},
        TemperedDistribution.smulLeftCLM ℂ ((a_loc α.1 (Finset.mem_of_mem_filter α.1 α.2) : 𝓢(Rn d, ℂ)) : Rn d → ℂ)
          (distPartialDeriv α.1 v) =
        D.coeff α.1 x₀ • distPartialDeriv α.1 v +
        TemperedDistribution.smulLeftCLM ℂ ((b_coeff α : 𝓢(Rn d, ℂ)) : Rn d → ℂ) (distPartialDeriv α.1 v) := by
      intro α
      have hfn : ((a_loc α.1 (Finset.mem_of_mem_filter α.1 α.2) : 𝓢(Rn d, ℂ)) : Rn d → ℂ) =
          (fun x ↦ D.coeff α.1 x₀ * ψ x) + ((b_coeff α : 𝓢(Rn d, ℂ)) : Rn d → ℂ) := by
        funext x
        simp only [Pi.add_apply]
        change ψ x * D.coeff α.1 x = D.coeff α.1 x₀ * ψ x + ψ x * (D.coeff α.1 x - D.coeff α.1 x₀)
        ring
      have htg1 : (fun x : Rn d ↦ D.coeff α.1 x₀ * ψ x).HasTemperateGrowth :=
        (Function.HasTemperateGrowth.const (D.coeff α.1 x₀)).mul ψ.hasTemperateGrowth
      rw [hfn, TemperedDistribution.smulLeftCLM_add htg1 (b_coeff α).hasTemperateGrowth, add_apply]
      congr 1
      have hsm1 : TemperedDistribution.smulLeftCLM ℂ (fun x : Rn d ↦ D.coeff α.1 x₀ * ψ x) (distPartialDeriv α.1 v) =
          D.coeff α.1 x₀ • TemperedDistribution.smulLeftCLM ℂ (ψ : Rn d → ℂ) (distPartialDeriv α.1 v) := by
        have := TemperedDistribution.smulLeftCLM_smul (F := ℂ) ψ.hasTemperateGrowth (D.coeff α.1 x₀)
        exact congrArg (fun A : 𝓢'(Rn d, ℂ) →L[ℂ] 𝓢'(Rn d, ℂ) ↦ A (distPartialDeriv α.1 v)) this
      rw [hsm1]
      congr 1
      exact smul_distListDeriv_eq_self_of_eq_one_on_open isOpen_ball ψ φ_next hφn_sub_ball32 hψ_one
        (multiIndexList α.1) f
    let g_all : (Fin d → ℕ) → 𝓢'(Rn d, ℂ) := fun α ↦
      if h : α ∈ multiIndexFinset d m then
        TemperedDistribution.smulLeftCLM ℂ ((a_loc α h : 𝓢(Rn d, ℂ)) : Rn d → ℂ) (distPartialDeriv α v)
      else 0
    have hlhs_all : ∑ α ∈ (multiIndexFinset d m).attach,
        ((TemperedDistribution.smulLeftCLM ℂ ((a_loc α.1 α.2 : 𝓢(Rn d, ℂ)) : Rn d → ℂ)).comp
          (distPartialDeriv α.1)) v = ∑ α ∈ multiIndexFinset d m, g_all α := by
      rw [← Finset.sum_attach (multiIndexFinset d m) g_all]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp [g_all, α.2]
    rw [hlhs_all, hpart, Finset.sum_union hdisj]
    have hlow_eq : ∑ α ∈ lowerFinset, g_all α = L_low := by
      rw [← Finset.sum_attach lowerFinset g_all]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp [g_all, Finset.mem_of_mem_filter α.1 α.2]
    have hprin_eq : ∑ α ∈ principalMultiIndexFinset d m, g_all α = frozenPrincipalOp D x₀ v + R_m := by
      rw [← Finset.sum_attach (principalMultiIndexFinset d m) g_all]
      have h1 : ∑ α ∈ (principalMultiIndexFinset d m).attach, g_all α.1 =
          ∑ α ∈ (principalMultiIndexFinset d m).attach,
            (D.coeff α.1 x₀ • distPartialDeriv α.1 v +
             TemperedDistribution.smulLeftCLM ℂ ((b_coeff α : 𝓢(Rn d, ℂ)) : Rn d → ℂ)
               (distPartialDeriv α.1 v)) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hm' : α.1 ∈ multiIndexFinset d m := Finset.mem_of_mem_filter α.1 α.2
        simp only [g_all, dif_pos hm']
        exact htop_eq α
      rw [h1, Finset.sum_add_distrib]
      congr 1
      unfold frozenPrincipalOp
      rw [sum_apply, ← Finset.sum_attach (principalMultiIndexFinset d m)]
      rfl
    rw [hprin_eq, hlow_eq]
  have habsorb : C₁ * ((N_prin : ℝ) * (C_top * η_small * (2 * π) ^ m)) ≤ 1 / 2 := by
    have hnum_le : C₁ * (N_prin : ℝ) * C_top * (2 * π) ^ m ≤ denom := by
      dsimp only [denom]
      have h1 : C_top ≤ C_top + 1 := by linarith
      have h2 : (N_prin : ℝ) ≤ (N_prin : ℝ) + 1 := by linarith
      have h3 : C₁ * C_top * (2 * π) ^ m * (N_prin : ℝ) ≤
          C₁ * (C_top + 1) * (2 * π) ^ m * ((N_prin : ℝ) + 1) := by gcongr
      linarith
    dsimp only [η_small]
    calc C₁ * ((N_prin : ℝ) * (C_top * (2 * denom)⁻¹ * (2 * π) ^ m))
        = (C₁ * (N_prin : ℝ) * C_top * (2 * π) ^ m) * (2 * denom)⁻¹ := by ring
      _ ≤ denom * (2 * denom)⁻¹ := mul_le_mul_of_nonneg_right hnum_le (by positivity)
      _ = 1 / 2 := by field_simp [hdenom_pos.ne']
  exact mollifier_absorption_step hm hC₁_pos hCtop_nn hη_pos hEll_bd hSmall habsorb
    hv_mem (hDloc_v_mem.sub hLlow_mem) b_coeff hb_bound (by rw [hsplit_Dloc]; abel)

/-- Induction: for every x₀ and every target integer k ≥ floor(s), f is locally in H^k near x₀. -/
lemma local_sobolev_all_nat {d m : ℕ} (hd : 0 < d) (hm : 1 ≤ m)
    {D : DiffOp d m} (hEll : D.IsElliptic) {s : ℝ} {f : 𝓢'(Rn d, ℂ)}
    (hf : MemSobolev s 2 f)
    {G : Rn d → ℂ} (hG_smooth : ContDiff ℝ ∞ G)
    (hdist : ∀ (η : 𝓢(Rn d, ℂ)) (hη : HasCompactSupport (η : Rn d → ℂ)),
      f (formalTranspose D η hη) = ∫ x, η x * G x)
    (x₀ : Rn d) (n : ℕ) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (φ : 𝓢(Rn d, ℂ)),
      (∀ x ∈ ball x₀ ρ, φ x = 1) ∧
      MemSobolev (((Int.floor s : ℤ) + (n : ℤ) : ℤ) : ℝ) 2
        (TemperedDistribution.smulLeftCLM ℂ (φ : Rn d → ℂ) f) := by
  induction n with
  | zero =>
    let φ₀ : 𝓢(Rn d, ℂ) := complexBump x₀ zero_lt_one (by norm_num : (1 : ℝ) < 2)
    have hmem0 : MemSobolev ((Int.floor s : ℤ) : ℝ) 2 f := hf.mono (Int.floor_le s)
    obtain ⟨_, _, hmul⟩ := schwartz_mul_sobolev_bound ((Int.floor s : ℤ) : ℝ) φ₀
    refine ⟨1, zero_lt_one, φ₀, fun x hx ↦ complexBump_one_of_mem_closedBall x₀ _ _ (ball_subset_closedBall hx), ?_⟩
    simpa using (hmul f hmem0).1
  | succ n ih =>
    obtain ⟨ρ_n, hρ_pos, φ_n, hφ_one, hφ_mem⟩ := ih
    obtain ⟨ρ_next, hρ_next, φ_next, hφn_one, hφn_mem⟩ :=
      local_sobolev_step hd hm hEll hG_smooth hdist x₀ ((Int.floor s : ℤ) + (n : ℤ))
        hρ_pos φ_n hφ_one hφ_mem
    refine ⟨ρ_next, hρ_next, φ_next, hφn_one, ?_⟩
    have hcast : (((Int.floor s : ℤ) + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) =
        (((Int.floor s : ℤ) + (n : ℤ) : ℤ) : ℝ) + 1 := by push_cast; ring
    rwa [hcast]

/-! ### Section 7: Sobolev embedding H^k -> C^N and gluing to global C^infinity -/

/-- Sobolev embedding: if v in H^k with 2*(k - N) > d, then v is represented by a C^N function. -/
lemma exists_contDiff_of_memSobolev {d : ℕ} {k : ℝ} {N : ℕ}
    (hk : (d : ℝ) < 2 * (k - (N : ℝ))) {v : 𝓢'(Rn d, ℂ)} (hv : MemSobolev k 2 v) :
    ∃ U : Rn d → ℂ, ContDiff ℝ (N : ℕ∞) U ∧
      ∀ η : 𝓢(Rn d, ℂ), v η = ∫ x : Rn d, η x * U x := by
  set u : Lp ℂ 2 (volume : Measure (Rn d)) := 𝓕 (sobolevLp k hv)
  let g : Rn d → ℂ := fun ξ ↦ (jpWeight (-k) ξ : ℂ) * u ξ
  have hg_int_pow : ∀ n : ℕ, (n : ℕ∞) ≤ (N : ℕ∞) →
      Integrable (fun ξ : Rn d ↦ ‖ξ‖ ^ n * ‖g (-ξ)‖) (volume : Measure (Rn d)) := by
    intro n hn
    have hn_le : n ≤ N := Nat.cast_le.mp hn
    have hfinrank : (Module.finrank ℝ (Rn d) : ℝ) < 2 * (k - (n : ℝ)) := by
      rw [finrank_euclideanSpace_fin]
      have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn_le
      linarith
    have hmem_w : MemLp (fun ξ : Rn d ↦ jpWeight (-(k - (n : ℝ))) ξ) 2 (volume : Measure (Rn d)) := by
      refine ⟨(continuous_jpWeight _).aestronglyMeasurable, ?_⟩
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp) (by simp)]
      simp only [ENNReal.toReal_ofNat]
      have hint_sq : Integrable (fun ξ : Rn d ↦ (1 + ‖ξ‖ ^ 2) ^ (-(2 * (k - (n : ℝ))) / 2))
          (volume : Measure (Rn d)) :=
        integrable_rpow_neg_one_add_norm_sq hfinrank
      have heq : (fun ξ : Rn d ↦ ‖jpWeight (-(k - (n : ℝ))) ξ‖ₑ ^ (2 : ℝ)) =
          fun ξ : Rn d ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (-(2 * (k - (n : ℝ))) / 2)) := by
        funext ξ
        rw [← ofReal_norm, Real.norm_of_nonneg (jpWeight_pos _ _).le,
          ENNReal.rpow_two, sq, ← ENNReal.ofReal_mul (jpWeight_pos _ _).le]
        congr 1
        unfold jpWeight
        rw [← Real.rpow_add (by positivity)]
        congr 1; ring
      rw [heq]
      have hfi := hint_sq.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_enorm] at hfi
      refine lt_of_eq_of_lt ?_ hfi
      refine lintegral_congr fun ξ ↦ ?_
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (by positivity) _)]
    have hmem_uneg : MemLp (fun ξ : Rn d ↦ ‖u (-ξ)‖) 2 (volume : Measure (Rn d)) := by
      have h1 : MemLp (fun ξ : Rn d ↦ u (-ξ)) 2 (volume : Measure (Rn d)) :=
        (Lp.memLp u).comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure (Rn d)))
      exact h1.norm
    have hprod_int : Integrable (fun ξ : Rn d ↦ jpWeight (-(k - (n : ℝ))) ξ * ‖u (-ξ)‖)
        (volume : Measure (Rn d)) :=
      hmem_w.integrable_mul hmem_uneg
    have hmeas : AEStronglyMeasurable (fun ξ : Rn d ↦ ‖ξ‖ ^ n * ‖g (-ξ)‖) (volume : Measure (Rn d)) := by
      have h1 : AEStronglyMeasurable (fun ξ : Rn d ↦ g (-ξ)) (volume : Measure (Rn d)) := by
        have hu_neg := (Lp.aestronglyMeasurable u).comp_measurePreserving
          (Measure.measurePreserving_neg (volume : Measure (Rn d)))
        exact ((hasTemperateGrowth_jpWeight_complex (-k)).1.continuous.comp continuous_neg).aestronglyMeasurable.mul hu_neg
      exact (continuous_norm.pow n).aestronglyMeasurable.mul h1.norm
    refine hprod_int.mono' hmeas (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (jpWeight_pos _ _).le, ← mul_assoc]
    have hnorm_neg : jpWeight (-k) (-ξ) = jpWeight (-k) ξ := by simp [jpWeight]
    rw [hnorm_neg]
    have hpow_le : ‖ξ‖ ^ n ≤ jpWeight (n : ℝ) ξ := by
      unfold jpWeight
      have : ‖ξ‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by linarith
      have h2 := Real.rpow_le_rpow (sq_nonneg ‖ξ‖) this (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)
      rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ),
        show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by push_cast; ring, Real.rpow_natCast] at h2
      simpa using h2
    have hmul_w : jpWeight (n : ℝ) ξ * jpWeight (-k) ξ = jpWeight (-(k - (n : ℝ))) ξ := by
      rw [← jpWeight_add]; congr 1; ring
    calc ‖ξ‖ ^ n * jpWeight (-k) ξ * ‖u (-ξ)‖
        ≤ jpWeight (n : ℝ) ξ * jpWeight (-k) ξ * ‖u (-ξ)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpow_le (jpWeight_pos _ _).le) (norm_nonneg _)
      _ = jpWeight (-(k - (n : ℝ))) ξ * ‖u (-ξ)‖ := by rw [hmul_w]
  have hg_neg_int : Integrable (fun ξ : Rn d ↦ g (-ξ)) (volume : Measure (Rn d)) := by
    have h0 := hg_int_pow 0 (Nat.cast_le.mpr (Nat.zero_le N))
    simp only [pow_zero, one_mul] at h0
    have hmeas : AEStronglyMeasurable (fun ξ : Rn d ↦ g (-ξ)) (volume : Measure (Rn d)) :=
      ((hasTemperateGrowth_jpWeight_complex (-k)).1.continuous.comp continuous_neg).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable u).comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure (Rn d))))
    exact h0.mono' hmeas (Eventually.of_forall fun _ ↦ le_rfl)
  let U : Rn d → ℂ := 𝓕 (fun ξ : Rn d ↦ g (-ξ))
  refine ⟨U, Real.contDiff_fourier hg_int_pow, fun η ↦ ?_⟩
  have hfub : ∫ x : Rn d, η x * U x = ∫ ξ : Rn d, 𝓕 (η : Rn d → ℂ) ξ * g (-ξ) := by
    have h1 := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ (Rn d)) (e := Real.fourierChar)
      Real.continuous_fourierChar continuous_inner (η.integrable (μ := volume)) hg_neg_int
    simpa [U, Real.fourier_eq, VectorFourier.fourierIntegral, ContinuousLinearMap.mul_apply',
      mul_comm] using h1.symm
  rw [hfub]
  have hneg_sub := MeasureTheory.integral_neg_eq_self
    (fun ξ : Rn d ↦ 𝓕 (η : Rn d → ℂ) (-ξ) * g ξ) (volume : Measure (Rn d))
  have hneg_eq : (fun ξ : Rn d ↦ 𝓕 (η : Rn d → ℂ) ξ * g (-ξ)) =
      fun ξ : Rn d ↦ (fun y : Rn d ↦ 𝓕 (η : Rn d → ℂ) (-y) * g y) (-ξ) := by
    funext ξ; simp
  rw [hneg_eq, hneg_sub]
  have hfinv : ∀ ξ : Rn d, 𝓕 (η : Rn d → ℂ) (-ξ) = (𝓕⁻ η : 𝓢(Rn d, ℂ)) ξ := fun ξ ↦ by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  simp_rw [hfinv]
  have hpair : ∫ ξ : Rn d, (𝓕⁻ η : 𝓢(Rn d, ℂ)) ξ * g ξ =
      (u : 𝓢'(Rn d, ℂ)) (SchwartzMap.smulLeftCLM ℂ (fun ξ : Rn d ↦ (jpWeight (-k) ξ : ℂ)) (𝓕⁻ η)) := by
    rw [Lp.toTemperedDistribution_apply]
    congr 1; ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jpWeight_complex (-k))]
    dsimp only [g]; simp [smul_eq_mul]; ring
  rw [hpair, ← sobolevLp_fourier_spec k hv, TemperedDistribution.smulLeftCLM_apply_apply,
    SchwartzMap.smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_jpWeight_complex k)
      (hasTemperateGrowth_jpWeight_complex (-k))]
  have h1 : (fun ξ : Rn d ↦ (jpWeight k ξ : ℂ)) * (fun ξ : Rn d ↦ (jpWeight (-k) ξ : ℂ)) =
      fun _ : Rn d ↦ (1 : ℂ) := by
    funext ξ
    simp only [Pi.mul_apply, ← Complex.ofReal_mul, ← jpWeight_add, add_neg_cancel, jpWeight_zero,
      Complex.ofReal_one]
  rw [h1, SchwartzMap.smulLeftCLM_const, one_smul, ContinuousLinearMap.id_apply,
    TemperedDistribution.fourier_apply, fourier_fourierInv_eq]

/-- Two continuous functions representing the same distribution on an open set W are equal on W. -/
lemma eq_on_open_of_local_rep {d : ℕ} {f : 𝓢'(Rn d, ℂ)} {W : Set (Rn d)} (hW : IsOpen W)
    {U₁ U₂ : Rn d → ℂ} (hU₁ : Continuous U₁) (hU₂ : Continuous U₂)
    (h1 : ∀ φ : 𝓢(Rn d, ℂ), tsupport (φ : Rn d → ℂ) ⊆ W → f φ = ∫ x, φ x * U₁ x)
    (h2 : ∀ φ : 𝓢(Rn d, ℂ), tsupport (φ : Rn d → ℂ) ⊆ W → f φ = ∫ x, φ x * U₂ x) :
    ∀ x ∈ W, U₁ x = U₂ x := by
  have hae : ∀ᵐ x ∂(volume : Measure (Rn d)), x ∈ W → U₁ x - U₂ x = 0 := by
    refine hW.ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ, Rn d)
      ((hU₁.sub hU₂).locallyIntegrable.locallyIntegrableOn W) fun g hg_smooth hg_cpt hg_tsupp ↦ ?_
    let gC : 𝓢(Rn d, ℂ) := (hg_cpt.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg_smooth.contDiff)
    have hgC_tsupp : tsupport (gC : Rn d → ℂ) ⊆ W := by
      have hsupp : Function.support (gC : Rn d → ℂ) = Function.support g := by
        ext x
        simp only [Function.mem_support]
        change (g x : ℂ) ≠ 0 ↔ g x ≠ 0
        exact Complex.ofReal_ne_zero
      unfold tsupport; rwa [hsupp]
    have heq := (h1 gC hgC_tsupp).symm.trans (h2 gC hgC_tsupp)
    have hint1 : Integrable (fun x : Rn d ↦ gC x * U₁ x) (volume : Measure (Rn d)) :=
      (gC.continuous.mul hU₁).integrable_of_hasCompactSupport
        ((hg_cpt.comp_left Complex.ofReal_zero).mul_right)
    have hint2 : Integrable (fun x : Rn d ↦ gC x * U₂ x) (volume : Measure (Rn d)) :=
      (gC.continuous.mul hU₂).integrable_of_hasCompactSupport
        ((hg_cpt.comp_left Complex.ofReal_zero).mul_right)
    have hsub : ∫ x : Rn d, (gC x * U₁ x - gC x * U₂ x) = 0 := by
      rw [integral_sub hint1 hint2, heq, sub_self]
    convert hsub using 1
    congr 1; ext x
    change (g x : ℂ) * (U₁ x - U₂ x) = (g x : ℂ) * U₁ x - (g x : ℂ) * U₂ x
    ring
  intro x hx
  by_contra hne
  have hne0 : U₁ x - U₂ x ≠ 0 := sub_ne_zero.mpr hne
  let V : Set (Rn d) := W ∩ {y : Rn d | U₁ y - U₂ y ≠ 0}
  have hV_open : IsOpen V := hW.inter ((hU₁.sub hU₂).isOpen_support)
  have hV_ne : V.Nonempty := ⟨x, hx, hne0⟩
  have hV_pos : (volume : Measure (Rn d)) V ≠ 0 := hV_open.measure_ne_zero volume hV_ne
  have hV_zero : (volume : Measure (Rn d)) V = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp hae)
    simp only [mem_ofPred_eq, Classical.not_imp]
    exact ⟨hy.1, hy.2⟩
  exact hV_pos hV_zero

/-- Gluing: if f has local C^N representatives near every point for every N, then IsSmoothDistribution f. -/
lemma isSmoothDistribution_of_local_contDiff {d : ℕ} {f : 𝓢'(Rn d, ℂ)}
    (hloc : ∀ (x₀ : Rn d) (N : ℕ), ∃ (ρ : ℝ) (_ : 0 < ρ) (U : Rn d → ℂ),
      ContDiff ℝ (N : ℕ∞) U ∧
      ∀ φ : 𝓢(Rn d, ℂ), tsupport (φ : Rn d → ℂ) ⊆ ball x₀ ρ → f φ = ∫ x, φ x * U x) :
    IsSmoothDistribution f := by
  have h0 : ∀ x₀ : Rn d, ∃ (ρ : ℝ) (_ : 0 < ρ) (U : Rn d → ℂ),
      Continuous U ∧
      ∀ φ : 𝓢(Rn d, ℂ), tsupport (φ : Rn d → ℂ) ⊆ ball x₀ ρ → f φ = ∫ x, φ x * U x := by
    intro x₀
    obtain ⟨ρ, hρ, U, hU_cd, hU_eq⟩ := hloc x₀ 0
    exact ⟨ρ, hρ, U, hU_cd.continuous, hU_eq⟩
  choose ρ₀ hρ₀ U₀ hU₀_cont hU₀_eq using h0
  let F : Rn d → ℂ := fun x ↦ U₀ x x
  have hF_agree : ∀ (x₀ : Rn d), ∀ y ∈ ball x₀ (ρ₀ x₀), F y = U₀ x₀ y := by
    intro x₀ y hy
    have hW : IsOpen (ball x₀ (ρ₀ x₀) ∩ ball y (ρ₀ y)) := isOpen_ball.inter isOpen_ball
    have heq := eq_on_open_of_local_rep hW (hU₀_cont y) (hU₀_cont x₀)
      (fun φ hφ ↦ hU₀_eq y φ (hφ.trans inter_subset_right))
      (fun φ hφ ↦ hU₀_eq x₀ φ (hφ.trans inter_subset_left))
      y ⟨hy, mem_ball_self (hρ₀ y)⟩
    exact heq
  have hF_smooth : ContDiff ℝ ∞ F := by
    rw [contDiff_infty]
    intro N
    rw [contDiff_iff_contDiffAt]
    intro x₀
    obtain ⟨ρN, hρN, UN, hUN_cd, hUN_eq⟩ := hloc x₀ N
    let W : Set (Rn d) := ball x₀ (ρ₀ x₀) ∩ ball x₀ ρN
    have hW_open : IsOpen W := isOpen_ball.inter isOpen_ball
    have hF_eq_UN : F =ᶠ[𝓝 x₀] UN := by
      filter_upwards [hW_open.mem_nhds ⟨mem_ball_self (hρ₀ x₀), mem_ball_self hρN⟩] with y hy
      rw [hF_agree x₀ y hy.1]
      exact eq_on_open_of_local_rep hW_open (hU₀_cont x₀) hUN_cd.continuous
        (fun φ hφ ↦ hU₀_eq x₀ φ (hφ.trans inter_subset_left))
        (fun φ hφ ↦ hUN_eq φ (hφ.trans inter_subset_right))
        y hy
    exact hUN_cd.contDiffAt.congr_of_eventuallyEq hF_eq_UN
  refine ⟨F, hF_smooth, fun φ hφ_cpt ↦ ?_⟩
  -- Finite partition of unity on the compact set K = tsupport φ
  let K : Set (Rn d) := tsupport (φ : Rn d → ℂ)
  have hK_comp : IsCompact K := hφ_cpt
  have hbump_each : ∀ x : Rn d, ∃ χ : Rn d → ℝ,
      tsupport χ ⊆ ball x (ρ₀ x) ∧ HasCompactSupport χ ∧ ContDiff ℝ ∞ χ ∧
      Set.range χ ⊆ Icc 0 1 ∧ χ x = 1 :=
    fun x ↦ exists_contDiff_tsupport_subset (isOpen_ball.mem_nhds (mem_ball_self (hρ₀ x)))
  choose χ hχ_tsupp hχ_cpt hχ_smooth hχ_range hχ_one using hbump_each
  have hcover : K ⊆ ⋃ x ∈ K, {y : Rn d | 0 < χ x y} := by
    intro x hx
    exact mem_biUnion hx (show 0 < χ x x by rw [hχ_one x]; exact zero_lt_one)
  have hopen_each : ∀ x ∈ K, IsOpen {y : Rn d | 0 < χ x y} :=
    fun x _ ↦ isOpen_lt continuous_const (hχ_smooth x).continuous
  obtain ⟨s_set, hs_sub, hs_fin, hs_cover⟩ := hK_comp.elim_finite_subcover_image hopen_each hcover
  let s : Finset (Rn d) := hs_fin.toFinset
  let S : Rn d → ℝ := fun y ↦ ∑ x ∈ s, χ x y
  have hS_smooth : ContDiff ℝ ∞ S := ContDiff.sum fun x _ ↦ hχ_smooth x
  have hS_pos_on_K : ∀ y ∈ K, 0 < S y := by
    intro y hy
    have hmem := hs_cover hy
    rw [mem_iUnion₂] at hmem
    obtain ⟨x₀, hx₀s, hx₀pos⟩ := hmem
    have hx₀s' : x₀ ∈ s := hs_fin.mem_toFinset.mpr hx₀s
    have hnn : ∀ x ∈ s, 0 ≤ χ x y := fun x _ ↦ (hχ_range x (mem_range_self y)).1
    exact lt_of_lt_of_le hx₀pos (Finset.single_le_sum hnn hx₀s')
  let W_S : Set (Rn d) := {y : Rn d | 0 < S y}
  have hWS_open : IsOpen W_S := isOpen_lt continuous_const hS_smooth.continuous
  -- Build smooth pieces φ_x(y) = (if y ∈ W_S then (χ x y / S y : ℂ) * φ y else 0)
  have hpiece_smooth : ∀ x ∈ s,
      ContDiff ℝ ∞ (fun y : Rn d ↦ if y ∈ W_S then ((χ x y / S y : ℝ) : ℂ) * φ y else 0) := by
    intro x _
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ W_S
    · have hS_ne : S y ≠ 0 := ne_of_gt hy
      have hcd : ContDiffAt ℝ ∞ (fun z : Rn d ↦ ((χ x z / S z : ℝ) : ℂ) * φ z) y :=
        (Complex.ofRealCLM.contDiff.contDiffAt.comp y
          (((hχ_smooth x).contDiffAt).div hS_smooth.contDiffAt hS_ne)).mul (φ.smooth ⊤).contDiffAt
      refine hcd.congr_of_eventuallyEq ?_
      filter_upwards [hWS_open.mem_nhds hy] with z hz
      simp [hz]
    · have hy_notK : y ∉ K := fun hyK ↦ hy (hS_pos_on_K y hyK)
      have hopen_c : IsOpen Kᶜ := isClosed_closure.isOpen_compl
      refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hopen_c.mem_nhds hy_notK] with z hz
      have hφ0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
      by_cases hzW : z ∈ W_S <;> simp [hzW, hφ0]
  have hpiece_tsupp : ∀ x ∈ s,
      tsupport (fun y : Rn d ↦ if y ∈ W_S then ((χ x y / S y : ℝ) : ℂ) * φ y else 0) ⊆
        ball x (ρ₀ x) := by
    intro x _
    refine (closure_mono ?_).trans (hχ_tsupp x)
    intro y hy
    simp only [Function.mem_support] at hy ⊢
    by_contra hχ0
    have : (if y ∈ W_S then ((χ x y / S y : ℝ) : ℂ) * φ y else 0) = 0 := by
      split_ifs <;> simp [hχ0]
    exact hy this
  have hpiece_cpt : ∀ x ∈ s,
      HasCompactSupport (fun y : Rn d ↦ if y ∈ W_S then ((χ x y / S y : ℝ) : ℂ) * φ y else 0) := by
    intro x _
    exact HasCompactSupport.of_support_subset_isCompact (hχ_cpt x)
      ((subset_tsupport _).trans (closure_mono fun y hy ↦ by
        simp only [Function.mem_support] at hy ⊢
        by_contra hχ0
        have : (if y ∈ W_S then ((χ x y / S y : ℝ) : ℂ) * φ y else 0) = 0 := by
          split_ifs <;> simp [hχ0]
        exact hy this))
  let φ_piece : ∀ x ∈ s, 𝓢(Rn d, ℂ) := fun x hx ↦
    (hpiece_cpt x hx).toSchwartzMap (hpiece_smooth x hx)
  have hφ_sum : φ = ∑ x ∈ s.attach, φ_piece x.1 x.2 := by
    ext y
    rw [sum_apply]
    by_cases hy : y ∈ K
    · have hyW : y ∈ W_S := hS_pos_on_K y hy
      have hSne : S y ≠ 0 := ne_of_gt hyW
      have h1 : ∑ x ∈ s.attach, (φ_piece x.1 x.2) y =
          (∑ x ∈ s, ((χ x y / S y : ℝ) : ℂ)) * φ y := by
        rw [Finset.sum_mul, ← Finset.sum_attach s]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        change (if y ∈ W_S then ((χ x.1 y / S y : ℝ) : ℂ) * φ y else 0) = _
        simp [hyW]
      rw [h1]
      have hsum1 : ∑ x ∈ s, ((χ x y / S y : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, ← Finset.sum_div, div_self hSne, Complex.ofReal_one]
      rw [hsum1, one_mul]
    · have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
      rw [hφ0]
      symm
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      change (if y ∈ W_S then ((χ x.1 y / S y : ℝ) : ℂ) * φ y else 0) = 0
      split_ifs <;> simp [hφ0]
  rw [hφ_sum, map_sum]
  have hpiece_eq : ∀ x ∈ s.attach, f (φ_piece x.1 x.2) = ∫ y : Rn d, (φ_piece x.1 x.2) y * F y := by
    intro x _
    rw [hU₀_eq x.1 (φ_piece x.1 x.2) (hpiece_tsupp x.1 x.2)]
    congr 1; ext y
    by_cases hy : y ∈ tsupport (φ_piece x.1 x.2 : Rn d → ℂ)
    · rw [hF_agree x.1 y (hpiece_tsupp x.1 x.2 hy)]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl hpiece_eq, ← integral_finsetSum]
  · congr 1; ext y; rw [sum_apply, Finset.sum_mul]
  · intro x _
    exact ((φ_piece x.1 x.2).continuous.mul hF_smooth.continuous).integrable_of_hasCompactSupport
      ((hpiece_cpt x.1 x.2).mul_right)

/-- Main theorem proved! -/
lemma main_proof :
    ∀ (d : ℕ), 0 < d →
    ∀ (m : ℕ) (s : ℝ) (D : DiffOp d m), D.IsElliptic →
    ∀ (f g : 𝓢'(Rn d, ℂ)),
      InGraphClosure D s f g →
      IsSmoothDistribution g →
      IsSmoothDistribution f := by
  intro d hd m s D hEll f g hgc hg
  by_cases hm : m = 0
  · subst hm
    exact isSmoothDistribution_of_order_zero hd hEll hgc hg
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    obtain ⟨G, hG_smooth, hG_eq⟩ := hg
    have hf_mem : MemSobolev s 2 f := by
      obtain ⟨_, _, _, _, hφ_tend, _⟩ := hgc
      exact memSobolev_of_tendstoInSobolev hφ_tend
    have hdist : ∀ (η : 𝓢(Rn d, ℂ)) (hη : HasCompactSupport (η : Rn d → ℂ)),
        f (formalTranspose D η hη) = ∫ x, η x * G x :=
      fun η hη ↦ distributional_eq_of_inGraphClosure hgc hG_eq η hη
    refine isSmoothDistribution_of_local_contDiff fun x₀ N ↦ ?_
    -- Choose n : ℕ large enough that 2 * ((floor s + n) - N) > d
    let n : ℕ := Int.toNat (max 0 (N + d + 1 - Int.floor s))
    obtain ⟨ρ, hρ_pos, φ, hφ_one, hφ_mem⟩ :=
      local_sobolev_all_nat hd hm1 hEll hf_mem hG_smooth hdist x₀ n
    have hk_gt : (d : ℝ) < 2 * ((((Int.floor s : ℤ) + (n : ℤ) : ℤ) : ℝ) - (N : ℝ)) := by
      have hn_ge : (N : ℤ) + (d : ℤ) + 1 - Int.floor s ≤ (n : ℤ) := by
        dsimp only [n]
        have h1 : (max 0 ((N : ℤ) + (d : ℤ) + 1 - Int.floor s)) ≤
            ((Int.toNat (max 0 ((N : ℤ) + (d : ℤ) + 1 - Int.floor s)) : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg (le_max_left _ _)]
        exact (le_max_right _ _).trans h1
      have hreal : (N : ℝ) + (d : ℝ) + 1 - (Int.floor s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      push_cast
      linarith
    obtain ⟨U, hU_cd, hU_eq⟩ := exists_contDiff_of_memSobolev hk_gt hφ_mem
    refine ⟨ρ, hρ_pos, U, hU_cd, fun η hη_supp ↦ ?_⟩
    have hη_eq : SchwartzMap.smulLeftCLM ℂ (φ : Rn d → ℂ) η = η := by
      ext x
      rw [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth, smul_eq_mul]
      by_cases hx : x ∈ tsupport (η : Rn d → ℂ)
      · rw [hφ_one x (hη_supp hx), one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    have h1 := hU_eq η
    rw [TemperedDistribution.smulLeftCLM_apply_apply, hη_eq] at h1
    exact h1

end OMA_Proof_mo_457388


theorem OMA.solution : type_of% @OMA.S_mo_457388.main :=
  OMA_Proof_mo_457388.main_proof
