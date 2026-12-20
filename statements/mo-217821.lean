import Mathlib

/-!
# Deformations of blow-ups of complex affine space (MathOverflow 217821)

Source: https://mathoverflow.net/questions/217821

Question: Let `ℂ^m` be complex `m`-space with its standard complex structure, and let
`P = {p₁, ..., p_N} ⊂ ℂ^m` be a finite set of points. Let `X = Bl_P(ℂ^m)` be the complex manifold
obtained by blowing up each point of `P`. If `N` is sufficiently large and the points of `P` are in
sufficiently general position, does `X` become rigid (i.e., admit no non-trivial deformations)?

Resolution: The answer is NO for every positive dimension `m ≥ 1` and every finite set `P ⊂ ℂ^m`
(regardless of cardinality `N` or position of the points). We formalize `X = Bl_P(ℂ^m)` as the
incidence multi-blow-up inside `ℂ^m × (ℙ(ℂ^m))^P` equipped with its standard complex-analytic
manifold atlas (`ChartedSpace`, `IsManifold 𝓘(ℂ, Fin m → ℂ) ω`, and underlying real smooth
structure `IsManifold 𝓘(ℝ, Fin m → ℂ) ∞`). We state that for every `m ≥ 1` and every finite
`P ⊂ ℂ^m`, `X` is Hausdorff and admits a smoothly trivial complex-analytic deformation over an open
complex disk `Δ_r = {t ∈ ℂ | ‖t‖ < r}` (`r > 0`) fixing an open neighborhood of the exceptional
locus `π⁻¹(P)` pointwise, whose projection `ϖ : 𝒳 → Δ_r` is a surjective holomorphic submersion
with central fiber `X`, and such that for every `t ∈ Δ_r` with `t ≠ 0` there is no holomorphic
surjection `X → 𝒳_t` (in particular, `𝒳_t` is not biholomorphic to `X`).
-/

namespace OMA.S_mo_217821

open scoped Manifold ContDiff Topology

/-- The blow-up of `ℂ^m` at a finite set of points `P ⊂ ℂ^m`, realized as the incidence variety
inside `ℂ^m × (ℙ(ℂ^m))^P`: a point `(base, dir)` satisfies `base - p ∈ dir(p)` for every `p ∈ P`. -/
structure BlowUp (m : ℕ) (P : Finset (Fin m → ℂ)) : Type where
  base : Fin m → ℂ
  dir : P → Projectivization ℂ (Fin m → ℂ)
  mem_dir : ∀ p : P, base - p.1 ∈ (dir p).submodule

/-- The canonical blow-up projection `π : Bl_P(ℂ^m) → ℂ^m`. -/
def blowUpProj {m : ℕ} {P : Finset (Fin m → ℂ)} (x : BlowUp m P) : Fin m → ℂ :=
  x.base

/-- Predicate stating that the `i`-th homogeneous coordinate of a projective line in `ℙ(ℂ^m)` is
nonzero. -/
def projCoordNonzero {m : ℕ} (i : Fin m) : Projectivization ℂ (Fin m → ℂ) → Prop :=
  Projectivization.lift (fun v => v.1 i ≠ 0) fun a b t h => by
    have ht : t ≠ 0 := by
      intro ht0
      apply a.2
      simpa [ht0] using h
    have hi : a.1 i = t * b.1 i := congr_fun h i
    exact propext (by simp [hi, ht])

/-- Inhomogeneous coordinate ratios `v_j / v_i` of a projective line in `ℙ(ℂ^m)`. -/
noncomputable def projRatio {m : ℕ} (i : Fin m) :
    Projectivization ℂ (Fin m → ℂ) → (Fin m → ℂ) :=
  Projectivization.lift (fun v j => v.1 j / v.1 i) fun a b t h => by
    have ht : t ≠ 0 := by
      intro ht0
      apply a.2
      simpa [ht0] using h
    funext j
    have hj : a.1 j = t * b.1 j := congr_fun h j
    have hi : a.1 i = t * b.1 i := congr_fun h i
    rw [hj, hi, mul_div_mul_left _ _ ht]

/-- Direction vector obtained by replacing the `i`-th coordinate of `u` with `1`. -/
def dirVec {m : ℕ} (i : Fin m) (u : Fin m → ℂ) : Fin m → ℂ :=
  Function.update u i 1

/-- The blow-up projection in the `(p, i)`-chart: `u ↦ p + u_i • dirVec i u`. -/
def chartProj {m : ℕ} (p : Fin m → ℂ) (i : Fin m) (u : Fin m → ℂ) : Fin m → ℂ :=
  p + u i • dirVec i u

/-- The outer coordinate chart on `Bl_P(ℂ^m) \ π⁻¹(P) ≃ ℂ^m \ P`. -/
noncomputable def outerChart (m : ℕ) [NeZero m] (P : Finset (Fin m → ℂ)) :
    PartialEquiv (BlowUp m P) (Fin m → ℂ) where
  toFun x := x.base
  invFun z :=
    let e₀ : Fin m → ℂ := Pi.single (0 : Fin m) (1 : ℂ)
    have he₀ : e₀ ≠ 0 := fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e₀] using congr_fun h 0)
    { base := z
      dir := fun p =>
        if h : z - p.1 ≠ 0 then Projectivization.mk ℂ (z - p.1) h
        else Projectivization.mk ℂ e₀ he₀
      mem_dir := fun p => by
        by_cases h : z - p.1 ≠ 0
        · simp only [dif_pos h, Projectivization.submodule_mk]
          exact Submodule.mem_span_singleton_self _
        · rw [not_ne_iff.mp h]
          exact Submodule.zero_mem _ }
  source := { x | x.base ∉ P }
  target := { z | z ∉ P }
  map_source' _ hx := hx
  map_target' _ hz := hz
  left_inv' x hx := by
    cases x with | mk xb xd xm =>
    dsimp only at hx ⊢
    congr 1
    funext p
    have hne : xb - p.1 ≠ 0 := sub_ne_zero.mpr (fun h => hx (h ▸ p.2))
    simp only [dif_pos hne]
    have hmem : xb - p.1 ∈ ℂ ∙ (xd p).rep := by
      rw [← Projectivization.submodule_eq]
      exact xm p
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    rw [← Projectivization.mk_rep (xd p)]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ hne (Projectivization.rep_nonzero _)).2 ⟨c, hc⟩
  right_inv' _ _ := rfl

/-- The standard blow-up coordinate chart around center `p ∈ P` with nonvanishing `i`-th
homogeneous coordinate. -/
noncomputable def blowUpChart (m : ℕ) (P : Finset (Fin m → ℂ)) (p : P) (i : Fin m) :
    PartialEquiv (BlowUp m P) (Fin m → ℂ) where
  toFun x := Function.update (projRatio i (x.dir p)) i (x.base i - p.1 i)
  invFun u :=
    let d := dirVec i u
    have hd : d ≠ 0 := fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [d, dirVec] using congr_fun h i)
    let z := chartProj p.1 i u
    { base := z
      dir := fun q =>
        if q = p then Projectivization.mk ℂ d hd
        else if h : z - q.1 ≠ 0 then Projectivization.mk ℂ (z - q.1) h
        else Projectivization.mk ℂ d hd
      mem_dir := fun q => by
        by_cases hqp : q = p
        · subst hqp
          simp only [↓reduceIte, Projectivization.submodule_mk, z, chartProj, add_sub_cancel_left]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
        · simp only [hqp, ↓reduceIte]
          by_cases h : z - q.1 ≠ 0
          · simp only [dif_pos h, Projectivization.submodule_mk]
            exact Submodule.mem_span_singleton_self _
          · rw [not_ne_iff.mp h]
            exact Submodule.zero_mem _ }
  source := { x | (∀ q : P, q ≠ p → x.base ≠ q.1) ∧ projCoordNonzero i (x.dir p) }
  target := { u | ∀ q : P, q ≠ p → chartProj p.1 i u ≠ q.1 }
  map_source' x hx := by
    cases x with | mk xb xd xm =>
    rcases hx with ⟨hne, hnz⟩
    have hrep : (xd p).rep i ≠ 0 := by
      have h' : projCoordNonzero i (Projectivization.mk ℂ (xd p).rep
          (Projectivization.rep_nonzero _)) := by
        simpa [Projectivization.mk_rep] using hnz
      exact h'
    have hmem : xb - p.1 ∈ ℂ ∙ (xd p).rep := by
      rw [← Projectivization.submodule_eq]
      exact xm p
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hr : ∀ k, projRatio i (xd p) k = (xd p).rep k / (xd p).rep i := fun k => by
      conv_lhs => rw [← Projectivization.mk_rep (xd p)]
      rfl
    have hproj : chartProj p.1 i
        (Function.update (projRatio i (xd p)) i (xb i - p.1 i)) = xb := by
      funext j
      have hci : xb i - p.1 i = c * (xd p).rep i := by
        simpa [Pi.smul_apply, smul_eq_mul] using (congr_fun hc i).symm
      have hcj : xb j - p.1 j = c * (xd p).rep j := by
        simpa [Pi.smul_apply, smul_eq_mul] using (congr_fun hc j).symm
      by_cases hji : j = i
      · subst hji
        simp [chartProj, dirVec]
      · simp only [chartProj, dirVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Function.update_self, Function.update_of_ne hji, hr]
        rw [hci, mul_assoc, mul_div_cancel₀ _ hrep, ← hcj]
        ring
    intro q hqp
    dsimp only
    rw [hproj]
    exact hne q hqp
  map_target' u hu := by
    refine ⟨hu, ?_⟩
    change projCoordNonzero i (if p = p then _ else _)
    simp only [↓reduceIte]
    change dirVec i u i ≠ 0
    simp [dirVec]
  left_inv' x hx := by
    cases x with | mk xb xd xm =>
    rcases hx with ⟨hne, hnz⟩
    have hrep : (xd p).rep i ≠ 0 := by
      have h' : projCoordNonzero i (Projectivization.mk ℂ (xd p).rep
          (Projectivization.rep_nonzero _)) := by
        simpa [Projectivization.mk_rep] using hnz
      exact h'
    have hr : ∀ k, projRatio i (xd p) k = (xd p).rep k / (xd p).rep i := fun k => by
      conv_lhs => rw [← Projectivization.mk_rep (xd p)]
      rfl
    have hmem : xb - p.1 ∈ ℂ ∙ (xd p).rep := by
      rw [← Projectivization.submodule_eq]
      exact xm p
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hdir : dirVec i (Function.update (projRatio i (xd p)) i (xb i - p.1 i)) =
        ((xd p).rep i)⁻¹ • (xd p).rep := by
      funext j
      by_cases hji : j = i
      · subst hji
        simp [dirVec, inv_mul_cancel₀ hrep]
      · simp [dirVec, Function.update_of_ne hji, hr, div_eq_inv_mul]
    have hproj : chartProj p.1 i
        (Function.update (projRatio i (xd p)) i (xb i - p.1 i)) = xb := by
      funext j
      have hci : xb i - p.1 i = c * (xd p).rep i := by
        simpa [Pi.smul_apply, smul_eq_mul] using (congr_fun hc i).symm
      have hcj : xb j - p.1 j = c * (xd p).rep j := by
        simpa [Pi.smul_apply, smul_eq_mul] using (congr_fun hc j).symm
      simp only [chartProj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self, hdir]
      rw [hci, mul_assoc, mul_inv_cancel_left₀ hrep, ← hcj]
      ring
    dsimp only
    congr 1
    funext q
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte]
      have hEq : Projectivization.mk ℂ
          (dirVec i (Function.update (projRatio i (xd q)) i (xb i - q.1 i)))
          (fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [dirVec] using congr_fun h i)) =
          Projectivization.mk ℂ (xd q).rep (Projectivization.rep_nonzero _) :=
        (Projectivization.mk_eq_mk_iff' ℂ _ _ _ (Projectivization.rep_nonzero _)).2
          ⟨((xd q).rep i)⁻¹, hdir.symm⟩
      exact hEq.trans (Projectivization.mk_rep (xd q))
    · simp only [hqp, ↓reduceIte, hproj]
      have hne' : xb - q.1 ≠ 0 := sub_ne_zero.mpr (hne q hqp)
      simp only [dif_pos hne']
      have hqmem : xb - q.1 ∈ ℂ ∙ (xd q).rep := by
        rw [← Projectivization.submodule_eq]
        exact xm q
      rcases Submodule.mem_span_singleton.mp hqmem with ⟨d, hd⟩
      have hEq : Projectivization.mk ℂ (xb - q.1) hne' =
          Projectivization.mk ℂ (xd q).rep (Projectivization.rep_nonzero _) :=
        (Projectivization.mk_eq_mk_iff' ℂ _ _ hne' (Projectivization.rep_nonzero _)).2 ⟨d, hd⟩
      exact hEq.trans (Projectivization.mk_rep (xd q))
  right_inv' u _ := by
    funext j
    by_cases hji : j = i
    · subst hji
      simp [chartProj, dirVec]
    · simp only [Function.update_of_ne hji, ↓reduceIte]
      change dirVec i u j / dirVec i u i = u j
      simp [dirVec, Function.update_of_ne hji]

/-- The standard complex-analytic atlas on `Bl_P(ℂ^m)` packaged as a `ChartedSpaceCore`. -/
noncomputable def blowUpChartedSpaceCore (m : ℕ) [NeZero m] (P : Finset (Fin m → ℂ)) :
    ChartedSpaceCore (Fin m → ℂ) (BlowUp m P) where
  atlas := {outerChart m P} ∪ Set.range (fun pi : P × Fin m => blowUpChart m P pi.1 pi.2)
  chartAt x :=
    if hx : x.base ∈ P then
      let p : P := ⟨x.base, hx⟩
      let i : Fin m := Classical.choose (Function.ne_iff.mp (x.dir p).rep_nonzero)
      blowUpChart m P p i
    else outerChart m P
  mem_chart_source x := by
    dsimp only
    split_ifs with hx
    · let p : P := ⟨x.base, hx⟩
      have hi : (x.dir p).rep (Classical.choose (Function.ne_iff.mp (x.dir p).rep_nonzero)) ≠ 0 :=
        Classical.choose_spec (Function.ne_iff.mp (x.dir p).rep_nonzero)
      refine ⟨fun q hqp hEq => hqp (Subtype.ext hEq.symm), ?_⟩
      change projCoordNonzero _ (x.dir p)
      rw [← Projectivization.mk_rep (x.dir p)]
      dsimp [projCoordNonzero]
      simpa using hi
    · exact hx
  chart_mem_atlas x := by
    dsimp only
    split_ifs with hx
    · exact Or.inr ⟨(⟨x.base, hx⟩, _), rfl⟩
    · exact Or.inl rfl
  open_source e e' he he' := by
    have hcontProj : ∀ (p : Fin m → ℂ) (i : Fin m), Continuous (chartProj p i) := fun p i => by
      refine continuous_pi fun j => ?_
      by_cases hji : j = i
      · subst hji
        have hEq : (fun u : Fin m → ℂ => chartProj p j u j) = fun u => p j + u j := by
          funext u; simp [chartProj, dirVec]
        rw [hEq]; fun_prop
      · have hEq : (fun u : Fin m → ℂ => chartProj p i u j) = fun u => p j + u i * u j := by
          funext u; simp [chartProj, dirVec, Function.update_of_ne hji]
        rw [hEq]; fun_prop
    have hopenNe : ∀ q : Fin m → ℂ, IsOpen { z : Fin m → ℂ | z ≠ q } := fun q =>
      isClosed_singleton.isOpen_compl
    have hopenNotMem : IsOpen { z : Fin m → ℂ | z ∉ P } := P.finite_toSet.isClosed.isOpen_compl
    rcases he with rfl | ⟨⟨p, i⟩, rfl⟩ <;> rcases he' with rfl | ⟨⟨q, k⟩, rfl⟩
    · have hEq : ((outerChart m P).symm.trans (outerChart m P)).source = { z | z ∉ P } := by
        ext z
        change (z ∉ P ∧ z ∉ P) ↔ z ∉ P
        exact and_self_iff
      rw [hEq]; exact hopenNotMem
    · have hEq : ((outerChart m P).symm.trans (blowUpChart m P q k)).source =
          { z | z ∉ P } ∩ { z | z k - q.1 k ≠ 0 } := by
        ext z
        change (z ∉ P ∧ (∀ r : P, r ≠ q → z ≠ r.1) ∧
          projCoordNonzero k (if h : z - q.1 ≠ 0 then Projectivization.mk ℂ (z - q.1) h else _)) ↔
          (z ∉ P ∧ z k - q.1 k ≠ 0)
        constructor
        · rintro ⟨hz, -, hnz⟩
          have hzq : z - q.1 ≠ 0 := sub_ne_zero.mpr (fun h => hz (h ▸ q.2))
          rw [dif_pos hzq] at hnz
          exact ⟨hz, hnz⟩
        · rintro ⟨hz, hzk⟩
          have hzq : z - q.1 ≠ 0 := sub_ne_zero.mpr (fun h => hz (h ▸ q.2))
          refine ⟨hz, fun r _ hr => hz (hr ▸ r.2), ?_⟩
          rw [dif_pos hzq]
          exact hzk
      rw [hEq]
      exact hopenNotMem.inter
        (isClosed_singleton.isOpen_compl.preimage
          (by fun_prop : Continuous fun z : Fin m → ℂ => z k - q.1 k))
    · have hEq : ((blowUpChart m P p i).symm.trans (outerChart m P)).source =
          chartProj p.1 i ⁻¹' { z | z ∉ P } := by
        ext u
        change ((∀ r : P, r ≠ p → chartProj p.1 i u ≠ r.1) ∧ chartProj p.1 i u ∉ P) ↔
          chartProj p.1 i u ∉ P
        exact ⟨fun h => h.2, fun h => ⟨fun r _ hr => h (hr ▸ r.2), h⟩⟩
      rw [hEq]
      exact hopenNotMem.preimage (hcontProj p.1 i)
    · by_cases hpq : p = q
      · subst hpq
        have hEq : ((blowUpChart m P p i).symm.trans (blowUpChart m P p k)).source =
            (⋂ (r : P) (_ : r ≠ p), chartProj p.1 i ⁻¹' { z | z ≠ r.1 }) ∩
              { u | dirVec i u k ≠ 0 } := by
          ext u
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
          change ((∀ r : P, r ≠ p → chartProj p.1 i u ≠ r.1) ∧
            (∀ r : P, r ≠ p → chartProj p.1 i u ≠ r.1) ∧
            projCoordNonzero k (if p = p then _ else _)) ↔ _
          rw [if_pos rfl]
          exact ⟨fun ⟨hu, _, hnz⟩ => ⟨hu, hnz⟩, fun ⟨hu, hnz⟩ => ⟨hu, hu, hnz⟩⟩
        rw [hEq]
        refine (isOpen_iInter_of_finite fun (r : P) => isOpen_iInter_of_finite fun (_ : r ≠ p) =>
          (hopenNe r.1).preimage (hcontProj p.1 i)).inter ?_
        by_cases hki : k = i
        · subst hki
          have hEq2 : { u : Fin m → ℂ | dirVec k u k ≠ 0 } = Set.univ := by
            ext u; simp [dirVec]
          rw [hEq2]; exact isOpen_univ
        · have hEq2 : { u : Fin m → ℂ | dirVec i u k ≠ 0 } = { u | u k ≠ 0 } := by
            ext u; simp [dirVec, Function.update_of_ne hki]
          rw [hEq2]
          exact isClosed_singleton.isOpen_compl.preimage (continuous_apply k)
      · have hqp : q ≠ p := fun h => hpq h.symm
        have hEq : ((blowUpChart m P p i).symm.trans (blowUpChart m P q k)).source =
            chartProj p.1 i ⁻¹' ({ z | z ∉ P } ∩ { z | z k - q.1 k ≠ 0 }) := by
          ext u
          change ((∀ r : P, r ≠ p → chartProj p.1 i u ≠ r.1) ∧
            (∀ r : P, r ≠ q → chartProj p.1 i u ≠ r.1) ∧
            projCoordNonzero k (if q = p then _ else if h : chartProj p.1 i u - q.1 ≠ 0 then
              Projectivization.mk ℂ (chartProj p.1 i u - q.1) h else _)) ↔
            (chartProj p.1 i u ∉ P ∧ chartProj p.1 i u k - q.1 k ≠ 0)
          rw [if_neg hqp]
          constructor
          · rintro ⟨hu1, hu2, hnz⟩
            have hnotP : chartProj p.1 i u ∉ P := by
              intro hmem
              let r : P := ⟨chartProj p.1 i u, hmem⟩
              by_cases hrp : r = p
              · exact hu2 p (fun h => hpq h) (congr_arg Subtype.val hrp)
              · exact hu1 r hrp rfl
            have hzq : chartProj p.1 i u - q.1 ≠ 0 := sub_ne_zero.mpr (fun h => hnotP (h ▸ q.2))
            rw [dif_pos hzq] at hnz
            exact ⟨hnotP, hnz⟩
          · rintro ⟨hnotP, hzk⟩
            have hzq : chartProj p.1 i u - q.1 ≠ 0 := sub_ne_zero.mpr (fun h => hnotP (h ▸ q.2))
            refine ⟨fun r _ hr => hnotP (hr ▸ r.2), fun r _ hr => hnotP (hr ▸ r.2), ?_⟩
            rw [dif_pos hzq]
            exact hzk
        rw [hEq]
        exact (hopenNotMem.inter
          (isClosed_singleton.isOpen_compl.preimage
            (by fun_prop : Continuous fun z : Fin m → ℂ => z k - q.1 k))).preimage
          (hcontProj p.1 i)
  continuousOn_toFun e e' he he' := by
    have hcontProj : ∀ (p : Fin m → ℂ) (i : Fin m), Continuous (chartProj p i) := fun p i => by
      refine continuous_pi fun j => ?_
      by_cases hji : j = i
      · subst hji
        have hEq : (fun u : Fin m → ℂ => chartProj p j u j) = fun u => p j + u j := by
          funext u; simp [chartProj, dirVec]
        rw [hEq]; fun_prop
      · have hEq : (fun u : Fin m → ℂ => chartProj p i u j) = fun u => p j + u i * u j := by
          funext u; simp [chartProj, dirVec, Function.update_of_ne hji]
        rw [hEq]; fun_prop
    rcases he with rfl | ⟨⟨p, i⟩, rfl⟩ <;> rcases he' with rfl | ⟨⟨q, k⟩, rfl⟩
    · exact continuousOn_id
    · refine continuousOn_pi.mpr fun j => ?_
      by_cases hjk : j = k
      · subst hjk
        refine (by fun_prop : Continuous fun z : Fin m → ℂ => z j - q.1 j).continuousOn.congr
          fun z _ => ?_
        change Function.update (projRatio j _) j (z j - q.1 j) j = z j - q.1 j
        exact Function.update_self j _ _
      · refine ((by fun_prop : Continuous fun z : Fin m → ℂ => z j - q.1 j).continuousOn.div
            (by fun_prop : Continuous fun z : Fin m → ℂ => z k - q.1 k).continuousOn ?_).congr
          fun z hz => ?_
        · intro z hz
          rcases hz with ⟨hzP, -, hnz⟩
          have hzq : z - q.1 ≠ 0 := sub_ne_zero.mpr (fun h => hzP (h ▸ q.2))
          change projCoordNonzero k (if h : z - q.1 ≠ 0 then _ else _) at hnz
          rw [dif_pos hzq] at hnz
          exact hnz
        · rcases hz with ⟨hzP, -, -⟩
          have hzq : z - q.1 ≠ 0 := sub_ne_zero.mpr (fun h => hzP (h ▸ q.2))
          change Function.update (projRatio k (if h : z - q.1 ≠ 0 then
            Projectivization.mk ℂ (z - q.1) h else _)) k _ j = (z j - q.1 j) / (z k - q.1 k)
          rw [Function.update_of_ne hjk, dif_pos hzq]
          rfl
    · exact (hcontProj p.1 i).continuousOn
    · by_cases hpq : p = q
      · subst hpq
        have hcontDir : ∀ j, Continuous (fun u : Fin m → ℂ => dirVec i u j) := fun j => by
          by_cases hji : j = i
          · subst hji
            have hEq : (fun u : Fin m → ℂ => dirVec j u j) = fun _ => 1 := by
              funext u; simp [dirVec]
            rw [hEq]; exact continuous_const
          · have hEq : (fun u : Fin m → ℂ => dirVec i u j) = fun u => u j := by
              funext u; simp [dirVec, Function.update_of_ne hji]
            rw [hEq]; fun_prop
        refine continuousOn_pi.mpr fun j => ?_
        by_cases hjk : j = k
        · subst hjk
          refine ((continuous_apply i).mul (hcontDir j)).continuousOn.congr fun u _ => ?_
          change Function.update (projRatio j _) j (chartProj p.1 i u j - p.1 j) j =
            u i * dirVec i u j
          rw [Function.update_self]
          simp [chartProj]
        · refine ((hcontDir j).continuousOn.div (hcontDir k).continuousOn ?_).congr fun u hu => ?_
          · intro u hu
            rcases hu with ⟨-, -, hnz⟩
            change projCoordNonzero k (if p = p then _ else _) at hnz
            rw [if_pos rfl] at hnz
            exact hnz
          · change Function.update (projRatio k (if p = p then _ else _)) k _ j =
              dirVec i u j / dirVec i u k
            rw [Function.update_of_ne hjk, if_pos rfl]
            rfl
      · have hqp : q ≠ p := fun h => hpq h.symm
        refine continuousOn_pi.mpr fun j => ?_
        by_cases hjk : j = k
        · subst hjk
          refine (((continuous_apply j).comp (hcontProj p.1 i)).sub
              (continuous_const (y := q.1 j))).continuousOn.congr fun u _ => ?_
          change Function.update (projRatio j _) j (chartProj p.1 i u j - q.1 j) j =
            chartProj p.1 i u j - q.1 j
          exact Function.update_self j _ _
        · refine ((((continuous_apply j).comp (hcontProj p.1 i)).sub
              (continuous_const (y := q.1 j))).continuousOn.div
              (((continuous_apply k).comp (hcontProj p.1 i)).sub
                (continuous_const (y := q.1 k))).continuousOn
              ?_).congr fun u hu => ?_
          · intro u hu
            rcases hu with ⟨hu1, hu2, hnz⟩
            have hnotP : chartProj p.1 i u ∉ P := by
              intro hmem
              let r : P := ⟨chartProj p.1 i u, hmem⟩
              by_cases hrp : r = p
              · exact hu2 p hpq (congr_arg Subtype.val hrp)
              · exact hu1 r hrp rfl
            have hzq : chartProj p.1 i u - q.1 ≠ 0 :=
              sub_ne_zero.mpr (fun h => hnotP (h ▸ q.2))
            change projCoordNonzero k (if q = p then _ else if h : chartProj p.1 i u - q.1 ≠ 0 then
              Projectivization.mk ℂ (chartProj p.1 i u - q.1) h else _) at hnz
            rw [if_neg hqp, dif_pos hzq] at hnz
            exact hnz
          · rcases hu with ⟨hu1, hu2, -⟩
            have hnotP : chartProj p.1 i u ∉ P := by
              intro hmem
              let r : P := ⟨chartProj p.1 i u, hmem⟩
              by_cases hrp : r = p
              · exact hu2 p hpq (congr_arg Subtype.val hrp)
              · exact hu1 r hrp rfl
            have hzq : chartProj p.1 i u - q.1 ≠ 0 :=
              sub_ne_zero.mpr (fun h => hnotP (h ▸ q.2))
            change Function.update (projRatio k (if q = p then _ else
              if h : chartProj p.1 i u - q.1 ≠ 0 then
                Projectivization.mk ℂ (chartProj p.1 i u - q.1) h else _)) k _ j =
              (chartProj p.1 i u j - q.1 j) / (chartProj p.1 i u k - q.1 k)
            rw [Function.update_of_ne hjk, if_neg hqp, dif_pos hzq]
            rfl

/-- The manifold topology on `Bl_P(ℂ^m)` generated by the standard blow-up atlas. -/
noncomputable instance instTopologicalSpaceBlowUp (m : ℕ) [NeZero m] (P : Finset (Fin m → ℂ)) :
    TopologicalSpace (BlowUp m P) :=
  (blowUpChartedSpaceCore m P).toTopologicalSpace

/-- The `ChartedSpace` structure on `Bl_P(ℂ^m)` modelled on `ℂ^m`. -/
noncomputable instance instChartedSpaceBlowUp (m : ℕ) [NeZero m] (P : Finset (Fin m → ℂ)) :
    ChartedSpace (Fin m → ℂ) (BlowUp m P) :=
  (blowUpChartedSpaceCore m P).toChartedSpace

/-- `Bl_P(ℂ^m)` is a genuine complex-analytic (`C^ω`) manifold of complex dimension `m`. -/
instance instIsManifoldComplexBlowUp (m : ℕ) [NeZero m] (P : Finset (Fin m → ℂ)) :
    IsManifold 𝓘(ℂ, Fin m → ℂ) ω (BlowUp m P) := by
  have htrans : ∀ e e' : PartialEquiv (BlowUp m P) (Fin m → ℂ),
      e ∈ (blowUpChartedSpaceCore m P).atlas →
      e' ∈ (blowUpChartedSpaceCore m P).atlas →
      ContDiffOn ℂ ω (e.symm.trans e') (e.symm.trans e').source := by
    intro e e' he he'
    have hcdProj : ∀ (p : Fin m → ℂ) (i : Fin m), ContDiff ℂ ω (chartProj p i) := fun p i => by
      refine contDiff_pi.mpr fun j => ?_
      by_cases hji : j = i
      · subst hji
        have hEq : (fun u : Fin m → ℂ => chartProj p j u j) = fun u => p j + u j := by
          funext u; simp [chartProj, dirVec]
        rw [hEq]; exact contDiff_const.add (contDiff_apply ℂ ℂ j)
      · have hEq : (fun u : Fin m → ℂ => chartProj p i u j) = fun u => p j + u i * u j := by
          funext u; simp [chartProj, dirVec, Function.update_of_ne hji]
        rw [hEq]; exact contDiff_const.add ((contDiff_apply ℂ ℂ i).mul (contDiff_apply ℂ ℂ j))
    rcases he with rfl | ⟨⟨p, i⟩, rfl⟩ <;> rcases he' with rfl | ⟨⟨q, k⟩, rfl⟩
    · exact contDiffOn_id
    · refine contDiffOn_pi.mpr fun j => ?_
      by_cases hjk : j = k
      · subst hjk
        refine ((contDiff_apply ℂ ℂ j).sub (contDiff_const (c := q.1 j))).contDiffOn.congr
          fun z _ => ?_
        change Function.update (projRatio j _) j (z j - q.1 j) j = z j - q.1 j
        exact Function.update_self j _ _
      · refine (((contDiff_apply ℂ ℂ j).sub (contDiff_const (c := q.1 j))).contDiffOn.div
            ((contDiff_apply ℂ ℂ k).sub (contDiff_const (c := q.1 k))).contDiffOn ?_).congr
          fun z hz => ?_
        · intro z hz
          rcases hz with ⟨hzP, -, hnz⟩
          have hzq : z - q.1 ≠ 0 := sub_ne_zero.mpr (fun h => hzP (h ▸ q.2))
          change projCoordNonzero k (if h : z - q.1 ≠ 0 then _ else _) at hnz
          rw [dif_pos hzq] at hnz
          exact hnz
        · rcases hz with ⟨hzP, -, -⟩
          have hzq : z - q.1 ≠ 0 := sub_ne_zero.mpr (fun h => hzP (h ▸ q.2))
          change Function.update (projRatio k (if h : z - q.1 ≠ 0 then
            Projectivization.mk ℂ (z - q.1) h else _)) k _ j = (z j - q.1 j) / (z k - q.1 k)
          rw [Function.update_of_ne hjk, dif_pos hzq]
          rfl
    · exact (hcdProj p.1 i).contDiffOn
    · by_cases hpq : p = q
      · subst hpq
        have hcdDir : ∀ j, ContDiff ℂ ω (fun u : Fin m → ℂ => dirVec i u j) := fun j => by
          by_cases hji : j = i
          · subst hji
            have hEq : (fun u : Fin m → ℂ => dirVec j u j) = fun _ => 1 := by
              funext u; simp [dirVec]
            rw [hEq]; exact contDiff_const
          · have hEq : (fun u : Fin m → ℂ => dirVec i u j) = fun u => u j := by
              funext u; simp [dirVec, Function.update_of_ne hji]
            rw [hEq]; exact contDiff_apply ℂ ℂ j
        refine contDiffOn_pi.mpr fun j => ?_
        by_cases hjk : j = k
        · subst hjk
          refine ((contDiff_apply ℂ ℂ i).mul (hcdDir j)).contDiffOn.congr fun u _ => ?_
          change Function.update (projRatio j _) j (chartProj p.1 i u j - p.1 j) j =
            u i * dirVec i u j
          rw [Function.update_self]
          simp [chartProj]
        · refine ((hcdDir j).contDiffOn.div (hcdDir k).contDiffOn ?_).congr fun u hu => ?_
          · intro u hu
            rcases hu with ⟨-, -, hnz⟩
            change projCoordNonzero k (if p = p then _ else _) at hnz
            rw [if_pos rfl] at hnz
            exact hnz
          · change Function.update (projRatio k (if p = p then _ else _)) k _ j =
              dirVec i u j / dirVec i u k
            rw [Function.update_of_ne hjk, if_pos rfl]
            rfl
      · have hqp : q ≠ p := fun h => hpq h.symm
        refine contDiffOn_pi.mpr fun j => ?_
        by_cases hjk : j = k
        · subst hjk
          refine ((((contDiff_apply ℂ ℂ j).comp (hcdProj p.1 i)).sub
              (contDiff_const (c := q.1 j))).contDiffOn).congr fun u _ => ?_
          change Function.update (projRatio j _) j (chartProj p.1 i u j - q.1 j) j =
            chartProj p.1 i u j - q.1 j
          exact Function.update_self j _ _
        · refine ((((contDiff_apply ℂ ℂ j).comp (hcdProj p.1 i)).sub
              (contDiff_const (c := q.1 j))).contDiffOn.div
              (((contDiff_apply ℂ ℂ k).comp (hcdProj p.1 i)).sub
                (contDiff_const (c := q.1 k))).contDiffOn
              ?_).congr fun u hu => ?_
          · intro u hu
            rcases hu with ⟨hu1, hu2, hnz⟩
            have hnotP : chartProj p.1 i u ∉ P := by
              intro hmem
              let r : P := ⟨chartProj p.1 i u, hmem⟩
              by_cases hrp : r = p
              · exact hu2 p hpq (congr_arg Subtype.val hrp)
              · exact hu1 r hrp rfl
            have hzq : chartProj p.1 i u - q.1 ≠ 0 :=
              sub_ne_zero.mpr (fun h => hnotP (h ▸ q.2))
            change projCoordNonzero k (if q = p then _ else if h : chartProj p.1 i u - q.1 ≠ 0 then
              Projectivization.mk ℂ (chartProj p.1 i u - q.1) h else _) at hnz
            rw [if_neg hqp, dif_pos hzq] at hnz
            exact hnz
          · rcases hu with ⟨hu1, hu2, -⟩
            have hnotP : chartProj p.1 i u ∉ P := by
              intro hmem
              let r : P := ⟨chartProj p.1 i u, hmem⟩
              by_cases hrp : r = p
              · exact hu2 p hpq (congr_arg Subtype.val hrp)
              · exact hu1 r hrp rfl
            have hzq : chartProj p.1 i u - q.1 ≠ 0 :=
              sub_ne_zero.mpr (fun h => hnotP (h ▸ q.2))
            change Function.update (projRatio k (if q = p then _ else
              if h : chartProj p.1 i u - q.1 ≠ 0 then
                Projectivization.mk ℂ (chartProj p.1 i u - q.1) h else _)) k _ j =
              (chartProj p.1 i u j - q.1 j) / (chartProj p.1 i u k - q.1 k)
            rw [Function.update_of_ne hjk, if_neg hqp, dif_pos hzq]
            rfl
  have : HasGroupoid (BlowUp m P) (contDiffGroupoid ω 𝓘(ℂ, Fin m → ℂ)) :=
    { compatible := fun {e e'} he he' => by
        rcases Set.mem_iUnion.mp he with ⟨e₀, he₀⟩
        rcases Set.mem_iUnion.mp he₀ with ⟨he₀a, rfl⟩
        rcases Set.mem_iUnion.mp he' with ⟨e₁, he₁⟩
        rcases Set.mem_iUnion.mp he₁ with ⟨he₁a, rfl⟩
        simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
          modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
          Function.id_comp, Set.range_id, Set.preimage_id, Set.inter_univ]
        exact ⟨htrans e₀ e₁ he₀a he₁a, htrans e₁ e₀ he₁a he₀a⟩ }
  exact ⟨⟩

/-- Underlying real `C^∞` manifold structure on `Bl_P(ℂ^m)` obtained by restricting scalars from
`ℂ` to `ℝ`. -/
instance instIsManifoldRealBlowUp (m : ℕ) [NeZero m] (P : Finset (Fin m → ℂ)) :
    IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ (BlowUp m P) := by
  have : HasGroupoid (BlowUp m P) (contDiffGroupoid ∞ 𝓘(ℝ, Fin m → ℂ)) :=
    { compatible := fun {e e'} he he' => by
        have hC := (instIsManifoldComplexBlowUp m P).compatible he he'
        simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
          modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
          Function.id_comp, Set.range_id, Set.preimage_id, Set.inter_univ] at hC ⊢
        exact ⟨(hC.1.restrict_scalars ℝ).of_le le_top, (hC.2.restrict_scalars ℝ).of_le le_top⟩ }
  exact ⟨⟩

/-- The open complex disk `Δ_r = { t ∈ ℂ | ‖t‖ < r }` as an open complex submanifold of `ℂ`. -/
def complexDisk (r : ℝ) : TopologicalSpace.Opens ℂ :=
  ⟨{ t : ℂ | ‖t‖ < r }, isOpen_lt continuous_norm continuous_const⟩

/-- The fiber `{ x ∈ Bl_P(ℂ^m) | (x, t) ∈ 𝒳 }` of an open subset `𝒳 ⊆ Bl_P(ℂ^m) × Δ_r` over
`t ∈ Δ_r`, viewed as an open complex submanifold of `Bl_P(ℂ^m)`. -/
def fiberOpen {m : ℕ} [NeZero m] {P : Finset (Fin m → ℂ)} {r : ℝ}
    (𝒳 : TopologicalSpace.Opens (BlowUp m P × complexDisk r))
    (t : complexDisk r) : TopologicalSpace.Opens (BlowUp m P) :=
  ⟨{ x : BlowUp m P | (x, t) ∈ 𝒳 },
    𝒳.isOpen.preimage (continuous_id.prodMk continuous_const)⟩

/-- Negative resolution of MathOverflow 217821: for every positive dimension `m` and every finite
set of points `P ⊂ ℂ^m` (regardless of cardinality or general position), the blow-up `X = Bl_P(ℂ^m)`
is Hausdorff and non-rigid. Specifically, there exist a radius `r > 0`, an open complex submanifold
`𝒳 ⊆ X × Δ_r`, an open neighborhood `U ⊆ X` of the exceptional locus `π⁻¹(P)`, and a real `C^∞`
diffeomorphism `Φ : X × Δ_r ≃ₘ 𝒳` over `Δ_r` such that:
1. the projection `ϖ : 𝒳 → Δ_r`, `(x, t) ↦ t`, is a surjective holomorphic (`C^ω`) submersion;
2. the central fiber over `0 ∈ Δ_r` is all of `X`, and `Φ (x, 0) = (x, 0)` for all `x ∈ X`;
3. `Φ` commutes with the projections to `Δ_r` and fixes `U × Δ_r` pointwise;
4. for every `t ∈ Δ_r` with `t ≠ 0`, there is no holomorphic surjection `X → 𝒳_t` (in particular,
   no non-central fiber `𝒳_t` is biholomorphic to `X`). -/
theorem main :
    ∀ (m : ℕ) [NeZero m] (P : Finset (Fin m → ℂ)),
      T2Space (BlowUp m P) ∧
      ∃ (r : ℝ) (hr : 0 < r)
        (𝒳 : TopologicalSpace.Opens (BlowUp m P × complexDisk r))
        (U : TopologicalSpace.Opens (BlowUp m P))
        (Φ : (BlowUp m P × complexDisk r) ≃ₘ⟮(𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ)),
              (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ))⟯ 𝒳),
        let t₀ : complexDisk r := ⟨0, by simpa [complexDisk] using hr⟩
        let ϖ : 𝒳 → complexDisk r := fun p => p.1.2
        Function.Surjective ϖ ∧
        Manifold.IsSubmersion (𝓘(ℂ, Fin m → ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω ϖ ∧
        (∀ x : BlowUp m P, (x, t₀) ∈ 𝒳) ∧
        (∀ x : BlowUp m P, blowUpProj x ∈ P → x ∈ U) ∧
        (∀ x : BlowUp m P, ∀ t : complexDisk r, (Φ (x, t)).1.2 = t) ∧
        (∀ x : BlowUp m P, (Φ (x, t₀)).1.1 = x) ∧
        (∀ x : BlowUp m P, x ∈ U → ∀ t : complexDisk r, (Φ (x, t)).1.1 = x) ∧
        (∀ t : complexDisk r, t.1 ≠ 0 →
          ¬ ∃ f : BlowUp m P → fiberOpen 𝒳 t,
            MDifferentiable 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) f ∧
            Function.Surjective f) := by
  sorry

end OMA.S_mo_217821
