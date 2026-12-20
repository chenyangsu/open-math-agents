import OMAStatements.S_mo_217821

/-!
# Proof of MathOverflow 217821: Non-rigidity of blow-ups of complex affine space

We prove `OMA.S_mo_217821.main` for every positive dimension `m` and every finite set
`P ⊂ ℂ^m`:
1. `BlowUp m P` is Hausdorff (`T2Space`) and `blowUpProj : BlowUp m P → (Fin m → ℂ)` is
   complex-analytic (`ContMDiff ω`).
2. Using `expNegInvGlue`, we construct a real `C^∞` diffeomorphism `gFun : ℝ → (-∞, 1)` with
   explicit smooth inverse `hFun v = v + expNegInvGlue (v - 1 / 2) / (1 - v)` satisfying
   `gFun u = u` for all `u ≤ 1 / 2`.
3. Setting `M = (∑ p ∈ P, ‖p 0‖) + 1` and `r = (4 * M)⁻¹`, the open family
   `𝒳 = { (x, t) ∈ Bl_P(ℂ^m) × Δ_r | (t * x.base 0).re < 1 }`
   has surjective holomorphic (`C^ω`) submersion `(x, t) ↦ t`, central fiber `Bl_P(ℂ^m)`, and
   a global real `C^∞` trivialization `Φ : Bl_P(ℂ^m) × Δ_r ≃ₘ 𝒳` over `Δ_r` that equals the
   identity on `U × Δ_r`, where `U = { x | ‖x.base 0‖ < M }` is an open neighborhood of `π⁻¹(P)`.
4. For any `t ∈ Δ_r` with `t ≠ 0`, any holomorphic map `f : Bl_P(ℂ^m) → 𝒳_t` yields a bounded
   holomorphic function `H x = exp (t * (f x).1.base 0)` on `Bl_P(ℂ^m)`. By Liouville's theorem
   applied to lifted complex lines avoiding `P` (using two-line connectivity in dimension `m ≥ 2`
   and the global chart in dimension `m = 1`) together with density of `Bl_P(ℂ^m) \ π⁻¹(P)`,
   `H` is constant on `Bl_P(ℂ^m)`. This contradicts surjectivity of `f` onto `𝒳_t`.
-/

namespace MO217821Proof

open scoped Manifold ContDiff Topology
open OMA.S_mo_217821

/-! ### Section 1: Charts, holomorphicity of `blowUpProj`, and `T2Space` -/

private noncomputable def outerChartHomeo (m : ℕ) [NeZero m] (P : Finset (Fin m → ℂ)) :
    OpenPartialHomeomorph (BlowUp m P) (Fin m → ℂ) :=
  (blowUpChartedSpaceCore m P).openPartialHomeomorph (outerChart m P) (Or.inl rfl)

private lemma outerChartHomeo_mem_atlas (m : ℕ) [NeZero m] (P : Finset (Fin m → ℂ)) :
    outerChartHomeo m P ∈ atlas (Fin m → ℂ) (BlowUp m P) := by
  change outerChartHomeo m P ∈ ⋃ (e : PartialEquiv (BlowUp m P) (Fin m → ℂ))
    (he : e ∈ (blowUpChartedSpaceCore m P).atlas),
    {(blowUpChartedSpaceCore m P).openPartialHomeomorph e he}
  exact Set.mem_iUnion.mpr ⟨outerChart m P, Set.mem_iUnion.mpr ⟨Or.inl rfl, rfl⟩⟩

private noncomputable def blowUpChartHomeo (m : ℕ) [NeZero m] (P : Finset (Fin m → ℂ))
    (p : P) (i : Fin m) : OpenPartialHomeomorph (BlowUp m P) (Fin m → ℂ) :=
  (blowUpChartedSpaceCore m P).openPartialHomeomorph (blowUpChart m P p i)
    (Or.inr ⟨(p, i), rfl⟩)

private lemma blowUpChartHomeo_mem_atlas (m : ℕ) [NeZero m] (P : Finset (Fin m → ℂ))
    (p : P) (i : Fin m) :
    blowUpChartHomeo m P p i ∈ atlas (Fin m → ℂ) (BlowUp m P) := by
  change blowUpChartHomeo m P p i ∈ ⋃ (e : PartialEquiv (BlowUp m P) (Fin m → ℂ))
    (he : e ∈ (blowUpChartedSpaceCore m P).atlas),
    {(blowUpChartedSpaceCore m P).openPartialHomeomorph e he}
  exact Set.mem_iUnion.mpr ⟨blowUpChart m P p i, Set.mem_iUnion.mpr ⟨Or.inr ⟨(p, i), rfl⟩, rfl⟩⟩

private lemma contDiff_chartProj {m : ℕ} (p : Fin m → ℂ) (i : Fin m) :
    ContDiff ℂ ω (chartProj p i) := by
  refine contDiff_pi.mpr fun j => ?_
  by_cases hji : j = i
  · subst hji
    have hEq : (fun u : Fin m → ℂ => chartProj p j u j) = fun u => p j + u j := by
      funext u; simp [chartProj, dirVec]
    rw [hEq]
    exact contDiff_const.add (contDiff_apply ℂ ℂ j)
  · have hEq : (fun u : Fin m → ℂ => chartProj p i u j) = fun u => p j + u i * u j := by
      funext u; simp [chartProj, dirVec, Function.update_of_ne hji]
    rw [hEq]
    exact contDiff_const.add ((contDiff_apply ℂ ℂ i).mul (contDiff_apply ℂ ℂ j))

private lemma contMDiff_blowUpProj {m : ℕ} [NeZero m] {P : Finset (Fin m → ℂ)} :
    ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) ω (blowUpProj (m := m) (P := P)) := by
  intro x
  by_cases hx : x.base ∈ P
  · let p : P := ⟨x.base, hx⟩
    let i : Fin m := Classical.choose (Function.ne_iff.mp (x.dir p).rep_nonzero)
    have hi : (x.dir p).rep i ≠ 0 := Classical.choose_spec (Function.ne_iff.mp (x.dir p).rep_nonzero)
    let e := blowUpChartHomeo m P p i
    have hx_src : x ∈ e.source := by
      refine ⟨fun q hqp hEq => hqp (Subtype.ext hEq.symm), ?_⟩
      rw [← Projectivization.mk_rep (x.dir p)]
      dsimp [projCoordNonzero]
      simpa using hi
    have hmem : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin m → ℂ) ω (BlowUp m P) :=
      IsManifold.subset_maximalAtlas (blowUpChartHomeo_mem_atlas m P p i)
    have he_cd : ContMDiffAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) ω e x :=
      contMDiffAt_of_mem_maximalAtlas hmem hx_src
    have hcomp : ContMDiffAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) ω (chartProj p.1 i ∘ e) x :=
      (contDiff_chartProj p.1 i).contMDiff.contMDiffAt.comp x he_cd
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hx_src] with y hy
    have hleft : e.symm (e y) = y := e.left_inv hy
    have hbase : (e.symm (e y)).base = y.base := congr_arg BlowUp.base hleft
    exact hbase.symm
  · let e := outerChartHomeo m P
    have hx_src : x ∈ e.source := hx
    have hmem : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin m → ℂ) ω (BlowUp m P) :=
      IsManifold.subset_maximalAtlas (outerChartHomeo_mem_atlas m P)
    have he_cd : ContMDiffAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) ω e x :=
      contMDiffAt_of_mem_maximalAtlas hmem hx_src
    exact he_cd

private lemma continuous_blowUpProj {m : ℕ} [NeZero m] {P : Finset (Fin m → ℂ)} :
    Continuous (blowUpProj (m := m) (P := P)) :=
  contMDiff_blowUpProj.continuous

private lemma mdifferentiable_blowUpProj {m : ℕ} [NeZero m] {P : Finset (Fin m → ℂ)} :
    MDifferentiable 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) (blowUpProj (m := m) (P := P)) :=
  contMDiff_blowUpProj.mdifferentiable (by simp)

private lemma t2Space_blowUp (m : ℕ) [NeZero m] (P : Finset (Fin m → ℂ)) :
    T2Space (BlowUp m P) := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases hbase : x.base ≠ y.base
  · obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := t2_separation hbase
    exact ⟨blowUpProj ⁻¹' U, blowUpProj ⁻¹' V,
      hUo.preimage continuous_blowUpProj, hVo.preimage continuous_blowUpProj,
      hxU, hyV, hdisj.preimage blowUpProj⟩
  · push Not at hbase
    have hdir_ne : x.dir ≠ y.dir := by
      intro hdir
      apply hxy
      cases x; cases y
      simp only at hbase hdir
      subst hbase; subst hdir; rfl
    obtain ⟨p, hp⟩ : ∃ p : P, x.dir p ≠ y.dir p := Function.ne_iff.mp hdir_ne
    have hxp : x.base = p.1 := by
      by_contra hne
      have hsub : x.base - p.1 ≠ 0 := sub_ne_zero.mpr hne
      have hxmem : x.base - p.1 ∈ ℂ ∙ (x.dir p).rep := by
        rw [← Projectivization.submodule_eq]; exact x.mem_dir p
      have hymem : x.base - p.1 ∈ ℂ ∙ (y.dir p).rep := by
        rw [← Projectivization.submodule_eq, hbase]; exact y.mem_dir p
      rcases Submodule.mem_span_singleton.mp hxmem with ⟨cx, hcx⟩
      rcases Submodule.mem_span_singleton.mp hymem with ⟨cy, hcy⟩
      have hxmk : Projectivization.mk ℂ (x.base - p.1) hsub = x.dir p := by
        rw [← Projectivization.mk_rep (x.dir p)]
        exact (Projectivization.mk_eq_mk_iff' ℂ _ _ hsub (Projectivization.rep_nonzero _)).2
          ⟨cx, hcx⟩
      have hymk : Projectivization.mk ℂ (x.base - p.1) hsub = y.dir p := by
        rw [← Projectivization.mk_rep (y.dir p)]
        exact (Projectivization.mk_eq_mk_iff' ℂ _ _ hsub (Projectivization.rep_nonzero _)).2
          ⟨cy, hcy⟩
      exact hp (hxmk.symm.trans hymk)
    have hyp : y.base = p.1 := hbase.symm.trans hxp
    obtain ⟨i, hi⟩ : ∃ i : Fin m, (x.dir p).rep i ≠ 0 :=
      Function.ne_iff.mp (x.dir p).rep_nonzero
    obtain ⟨k, hk⟩ : ∃ k : Fin m, (y.dir p).rep k ≠ 0 :=
      Function.ne_iff.mp (y.dir p).rep_nonzero
    have hxi : projCoordNonzero i (x.dir p) := by
      rw [← Projectivization.mk_rep (x.dir p)]; dsimp [projCoordNonzero]; exact hi
    have hyk : projCoordNonzero k (y.dir p) := by
      rw [← Projectivization.mk_rep (y.dir p)]; dsimp [projCoordNonzero]; exact hk
    have hx_src_i : x ∈ (blowUpChartHomeo m P p i).source :=
      ⟨fun q hqp hEq => hqp (Subtype.ext (hEq.symm.trans hxp)), hxi⟩
    have hy_src_k : y ∈ (blowUpChartHomeo m P p k).source :=
      ⟨fun q hqp hEq => hqp (Subtype.ext (hEq.symm.trans hyp)), hyk⟩
    by_cases hyi : (y.dir p).rep i ≠ 0
    · have hy_src_i : y ∈ (blowUpChartHomeo m P p i).source := by
        refine ⟨fun q hqp hEq => hqp (Subtype.ext (hEq.symm.trans hyp)), ?_⟩
        rw [← Projectivization.mk_rep (y.dir p)]; dsimp [projCoordNonzero]; exact hyi
      let e := blowUpChartHomeo m P p i
      have hex_ne : e x ≠ e y := fun h => hxy (e.injOn hx_src_i hy_src_i h)
      obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := t2_separation hex_ne
      refine ⟨e.source ∩ e ⁻¹' U, e.source ∩ e ⁻¹' V,
        e.continuousOn_toFun.isOpen_inter_preimage e.open_source hUo,
        e.continuousOn_toFun.isOpen_inter_preimage e.open_source hVo,
        ⟨hx_src_i, hxU⟩, ⟨hy_src_i, hyV⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro w ⟨-, hwU⟩ ⟨-, hwV⟩
      exact Set.disjoint_left.mp hdisj hwU hwV
    · push Not at hyi
      have hik : i ≠ k := fun h => hk (h ▸ hyi)
      let e₁ := blowUpChartHomeo m P p i
      let e₂ := blowUpChartHomeo m P p k
      let R : ℝ := ‖e₁ x k‖ + 1
      have hRpos : 0 < R := by positivity
      have hopen1 : IsOpen { u : Fin m → ℂ | ‖u k‖ < R } :=
        isOpen_lt (continuous_norm.comp (continuous_apply k)) continuous_const
      have hopen2 : IsOpen { v : Fin m → ℂ | ‖v i‖ < R⁻¹ } :=
        isOpen_lt (continuous_norm.comp (continuous_apply i)) continuous_const
      refine ⟨e₁.source ∩ e₁ ⁻¹' { u | ‖u k‖ < R },
        e₂.source ∩ e₂ ⁻¹' { v | ‖v i‖ < R⁻¹ },
        e₁.continuousOn_toFun.isOpen_inter_preimage e₁.open_source hopen1,
        e₂.continuousOn_toFun.isOpen_inter_preimage e₂.open_source hopen2,
        ⟨hx_src_i, by change ‖e₁ x k‖ < ‖e₁ x k‖ + 1; linarith⟩,
        ⟨hy_src_k, ?_⟩, ?_⟩
      · change ‖Function.update (projRatio k (y.dir p)) k (y.base k - p.1 k) i‖ < R⁻¹
        rw [Function.update_of_ne hik]
        have hratio : projRatio k (y.dir p) i = (y.dir p).rep i / (y.dir p).rep k := by
          conv_lhs => rw [← Projectivization.mk_rep (y.dir p)]
          rfl
        rw [hratio, hyi, zero_div, norm_zero]
        exact inv_pos.mpr hRpos
      · rw [Set.disjoint_left]
        rintro w ⟨hw1, hwk⟩ ⟨hw2, hwi⟩
        have hwi_ne : (w.dir p).rep i ≠ 0 := by
          have h' := hw1.2
          rw [← Projectivization.mk_rep (w.dir p)] at h'
          exact h'
        have hwk_ne : (w.dir p).rep k ≠ 0 := by
          have h' := hw2.2
          rw [← Projectivization.mk_rep (w.dir p)] at h'
          exact h'
        have he1 : e₁ w k = (w.dir p).rep k / (w.dir p).rep i := by
          change Function.update (projRatio i (w.dir p)) i (w.base i - p.1 i) k = _
          rw [Function.update_of_ne hik.symm]
          conv_lhs => rw [← Projectivization.mk_rep (w.dir p)]
          rfl
        have he2 : e₂ w i = (w.dir p).rep i / (w.dir p).rep k := by
          change Function.update (projRatio k (w.dir p)) k (w.base k - p.1 k) i = _
          rw [Function.update_of_ne hik]
          conv_lhs => rw [← Projectivization.mk_rep (w.dir p)]
          rfl
        have hprod : e₁ w k * e₂ w i = 1 := by
          rw [he1, he2]
          field_simp [hwi_ne, hwk_ne]
        have hnorm1 : ‖e₁ w k‖ * ‖e₂ w i‖ = 1 := by
          rw [← norm_mul, hprod, norm_one]
        have hlt : ‖e₁ w k‖ * ‖e₂ w i‖ < R * R⁻¹ :=
          mul_lt_mul'' hwk hwi (norm_nonneg _) (norm_nonneg _)
        rw [hnorm1, mul_inv_cancel₀ hRpos.ne'] at hlt
        exact lt_irrefl 1 hlt

/-! ### Section 2: Smooth strictly increasing bijection `gFun : ℝ → (-∞, 1)` -/

private noncomputable def hFun (v : ℝ) : ℝ :=
  v + expNegInvGlue (v - 1 / 2) / (1 - v)

private lemma hFun_eq_self {v : ℝ} (hv : v ≤ 1 / 2) : hFun v = v := by
  unfold hFun
  rw [expNegInvGlue.zero_of_nonpos (show v - 1 / 2 ≤ 0 by linarith), zero_div, add_zero]

private lemma strictMonoOn_hFun : StrictMonoOn hFun (Set.Iio 1) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  have h1 : 0 < 1 - v₂ := sub_pos.mpr hv₂
  have h2 : 1 - v₂ ≤ 1 - v₁ := by linarith
  have hnum : expNegInvGlue (v₁ - 1 / 2) ≤ expNegInvGlue (v₂ - 1 / 2) :=
    expNegInvGlue.monotone (by linarith)
  have hdiv : expNegInvGlue (v₁ - 1 / 2) / (1 - v₁) ≤
      expNegInvGlue (v₂ - 1 / 2) / (1 - v₂) :=
    div_le_div₀ (expNegInvGlue.nonneg _) hnum h1 h2
  dsimp only [hFun]
  linarith

private lemma contDiffAt_hFun {v : ℝ} (hv : v < 1) : ContDiffAt ℝ ∞ hFun v := by
  have h1 : ContDiffAt ℝ ∞ (fun x : ℝ => expNegInvGlue (x - 1 / 2)) v :=
    expNegInvGlue.contDiff.contDiffAt.comp v (contDiffAt_id.sub contDiffAt_const)
  exact contDiffAt_id.add (h1.div (contDiffAt_const.sub contDiffAt_id) (sub_ne_zero.mpr hv.ne'))

private lemma continuousOn_hFun : ContinuousOn hFun (Set.Iio 1) :=
  fun _ hv => (contDiffAt_hFun hv).continuousAt.continuousWithinAt

private lemma hasDerivAt_hFun {v : ℝ} (hv : v < 1) :
    ∃ d : ℝ, 1 ≤ d ∧ HasDerivAt hFun d v := by
  have hbase := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) (v - 1 / 2)
  have hfeq : (fun x : ℝ => (1 : Polynomial ℝ).eval x⁻¹ * expNegInvGlue x) = expNegInvGlue := by
    funext x; simp
  rw [hfeq] at hbase
  have hd_eq : ((Polynomial.X ^ 2 * (1 - Polynomial.derivative (R := ℝ) 1)).eval (v - 1 / 2)⁻¹ *
      expNegInvGlue (v - 1 / 2)) = ((v - 1 / 2)⁻¹) ^ 2 * expNegInvGlue (v - 1 / 2) := by
    simp
  rw [hd_eq] at hbase
  have hshift : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 v :=
    (hasDerivAt_id v).sub_const (1 / 2 : ℝ)
  have hf : HasDerivAt (fun x : ℝ => expNegInvGlue (x - 1 / 2))
      (((v - 1 / 2)⁻¹) ^ 2 * expNegInvGlue (v - 1 / 2)) v := by
    have hcomp := hbase.comp v hshift
    simpa [Function.comp_def] using hcomp
  have hden : HasDerivAt (fun x : ℝ => 1 - x) (-1) v :=
    (hasDerivAt_id v).const_sub (1 : ℝ)
  have hq := hf.div hden (sub_ne_zero.mpr hv.ne')
  have hsum := (hasDerivAt_id v).add hq
  refine ⟨1 + ((((v - 1 / 2)⁻¹) ^ 2 * expNegInvGlue (v - 1 / 2)) * (1 - v) -
      expNegInvGlue (v - 1 / 2) * (-1)) / (1 - v) ^ 2, ?_, hsum⟩
  have hpos1 : 0 ≤ ((v - 1 / 2)⁻¹) ^ 2 * expNegInvGlue (v - 1 / 2) * (1 - v) := by
    have ha : 0 ≤ ((v - 1 / 2)⁻¹) ^ 2 := sq_nonneg _
    have hb : 0 ≤ expNegInvGlue (v - 1 / 2) := expNegInvGlue.nonneg _
    have hc : 0 ≤ 1 - v := sub_nonneg.mpr hv.le
    positivity
  have hpos2 : 0 ≤ expNegInvGlue (v - 1 / 2) := expNegInvGlue.nonneg _
  have hnum : 0 ≤ ((v - 1 / 2)⁻¹) ^ 2 * expNegInvGlue (v - 1 / 2) * (1 - v) -
      expNegInvGlue (v - 1 / 2) * (-1) := by linarith
  have hfrac : 0 ≤ (((v - 1 / 2)⁻¹) ^ 2 * expNegInvGlue (v - 1 / 2) * (1 - v) -
      expNegInvGlue (v - 1 / 2) * (-1)) / (1 - v) ^ 2 :=
    div_nonneg hnum (sq_nonneg _)
  linarith

private lemma surjOn_hFun : Set.SurjOn hFun (Set.Iio 1) Set.univ := by
  intro u _
  let a : ℝ := min u (1 / 2) - 1
  have ha_le : a ≤ 1 / 2 := by
    have : min u (1 / 2) ≤ 1 / 2 := min_le_right _ _
    linarith
  have ha_lt : hFun a ≤ u := by
    rw [hFun_eq_self ha_le]
    have : min u (1 / 2) ≤ u := min_le_left _ _
    linarith
  let c : ℝ := expNegInvGlue (1 / 4)
  have hc_pos : 0 < c := expNegInvGlue.pos_of_pos (by norm_num)
  let δ : ℝ := min (1 / 8) (c / (|u| + 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hc_pos (by positivity))
  have hδ_le1 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_le2 : δ ≤ c / (|u| + 2) := min_le_right _ _
  let b : ℝ := 1 - δ
  have hb_lt1 : b < 1 := by linarith
  have hab : a ≤ b := by linarith
  have hb_ge : 3 / 4 ≤ b := by linarith
  have hglue : c ≤ expNegInvGlue (b - 1 / 2) :=
    expNegInvGlue.monotone (by linarith)
  have hfrac : |u| + 2 ≤ expNegInvGlue (b - 1 / 2) / (1 - b) := by
    have h1b : 1 - b = δ := by ring
    rw [h1b, le_div_iff₀ hδ_pos]
    have h1 : (|u| + 2) * δ ≤ (|u| + 2) * (c / (|u| + 2)) :=
      mul_le_mul_of_nonneg_left hδ_le2 (by positivity)
    have h2 : (|u| + 2) * (c / (|u| + 2)) = c :=
      mul_div_cancel₀ c (by positivity)
    linarith
  have hu_le_hb : u ≤ hFun b := by
    have hu_abs : u ≤ |u| := le_abs_self u
    dsimp only [hFun]
    linarith
  have hsub : Set.Icc a b ⊆ Set.Iio 1 := fun x hx => lt_of_le_of_lt hx.2 hb_lt1
  have hcont : ContinuousOn hFun (Set.Icc a b) := continuousOn_hFun.mono hsub
  obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc hab hcont ⟨ha_lt, hu_le_hb⟩
  exact ⟨v, hsub hv_mem, hv_eq⟩

private noncomputable def gFun (u : ℝ) : ℝ :=
  Classical.choose (surjOn_hFun (Set.mem_univ u))

private lemma gFun_lt_one (u : ℝ) : gFun u < 1 :=
  (Classical.choose_spec (surjOn_hFun (Set.mem_univ u))).1

private lemma hFun_gFun (u : ℝ) : hFun (gFun u) = u :=
  (Classical.choose_spec (surjOn_hFun (Set.mem_univ u))).2

private lemma gFun_hFun {v : ℝ} (hv : v < 1) : gFun (hFun v) = v :=
  strictMonoOn_hFun.injOn (gFun_lt_one (hFun v)) hv (hFun_gFun (hFun v))

private lemma gFun_eq_self {u : ℝ} (hu : u ≤ 1 / 2) : gFun u = u := by
  have hu1 : u < 1 := by linarith
  calc gFun u = gFun (hFun u) := by rw [hFun_eq_self hu]
    _ = u := gFun_hFun hu1

private lemma strictMono_gFun : StrictMono gFun := by
  intro u₁ u₂ hlt
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with hEq | hgt
  · exact hlt.ne (by rw [← hFun_gFun u₁, ← hFun_gFun u₂, hEq])
  · have h := strictMonoOn_hFun (gFun_lt_one u₂) (gFun_lt_one u₁) hgt
    rw [hFun_gFun, hFun_gFun] at h
    exact lt_asymm hlt h

private lemma continuous_gFun : Continuous gFun := by
  rw [continuous_iff_continuousAt]
  intro u
  have himg : gFun '' Set.univ = Set.Iio 1 := by
    ext v
    constructor
    · rintro ⟨x, -, rfl⟩; exact gFun_lt_one x
    · intro hv; exact ⟨hFun v, Set.mem_univ _, gFun_hFun hv⟩
  refine (strictMono_gFun.strictMonoOn Set.univ).continuousAt_of_image_mem_nhds
    Filter.univ_mem ?_
  rw [himg]
  exact isOpen_Iio.mem_nhds (gFun_lt_one u)

private noncomputable def hOpenPartialHomeomorph : OpenPartialHomeomorph ℝ ℝ where
  toFun := hFun
  invFun := gFun
  source := Set.Iio 1
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' u _ := gFun_lt_one u
  left_inv' _ hv := gFun_hFun hv
  right_inv' u _ := hFun_gFun u
  open_source := isOpen_Iio
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_hFun
  continuousOn_invFun := continuous_gFun.continuousOn

private lemma contDiff_gFun : ContDiff ℝ ∞ gFun := by
  rw [contDiff_iff_contDiffAt]
  intro u
  obtain ⟨d, hd1, hderiv⟩ := hasDerivAt_hFun (gFun_lt_one u)
  have hd0 : d ≠ 0 := by linarith
  exact hOpenPartialHomeomorph.contDiffAt_symm_deriv hd0 (Set.mem_univ u) hderiv
    (contDiffAt_hFun (gFun_lt_one u))

/-! ### Section 3: Smooth coordinate twisting on `ℂ × ℂ` and `(Fin m → ℂ) × ℂ` -/

private noncomputable def psiFun (w t : ℂ) : ℂ :=
  if t = 0 then w
  else w + (((gFun (t * w).re - (t * w).re) / Complex.normSq t : ℝ) : ℂ) * starRingEnd ℂ t

private noncomputable def psiInvFun (w t : ℂ) : ℂ :=
  if t = 0 then w
  else w + (((hFun (t * w).re - (t * w).re) / Complex.normSq t : ℝ) : ℂ) * starRingEnd ℂ t

private lemma mul_psiFun (w t : ℂ) :
    t * psiFun w t = if t = 0 then 0 else t * w + ((gFun (t * w).re - (t * w).re : ℝ) : ℂ) := by
  by_cases ht : t = 0
  · simp [psiFun, ht]
  · simp only [psiFun, ht, ↓reduceIte, mul_add]
    have hns : (Complex.normSq t : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr ht).ne'
    have hmc : t * starRingEnd ℂ t = (Complex.normSq t : ℂ) := Complex.mul_conj t
    have hstep : t * ((((gFun (t * w).re - (t * w).re) / Complex.normSq t : ℝ) : ℂ) *
        starRingEnd ℂ t) = ((gFun (t * w).re - (t * w).re : ℝ) : ℂ) := by
      push_cast
      calc t * ((↑(gFun (t * w).re) - ↑(t * w).re) / ↑(Complex.normSq t) * starRingEnd ℂ t)
          = (↑(gFun (t * w).re) - ↑(t * w).re) * (t * starRingEnd ℂ t) / ↑(Complex.normSq t) := by
            ring
        _ = (↑(gFun (t * w).re) - ↑(t * w).re) * ↑(Complex.normSq t) / ↑(Complex.normSq t) := by
            rw [hmc]
        _ = ↑(gFun (t * w).re) - ↑(t * w).re := mul_div_cancel_right₀ _ hns
    rw [hstep]

private lemma mul_psiFun_re (w t : ℂ) :
    (t * psiFun w t).re = if t = 0 then 0 else gFun (t * w).re := by
  rw [mul_psiFun]
  split_ifs with ht
  · simp
  · simp

private lemma mul_psiFun_re_lt_one (w t : ℂ) : (t * psiFun w t).re < 1 := by
  rw [mul_psiFun_re]
  split_ifs with ht
  · norm_num
  · exact gFun_lt_one _

private lemma mul_psiInvFun (w t : ℂ) :
    t * psiInvFun w t =
      if t = 0 then 0 else t * w + ((hFun (t * w).re - (t * w).re : ℝ) : ℂ) := by
  by_cases ht : t = 0
  · simp [psiInvFun, ht]
  · simp only [psiInvFun, ht, ↓reduceIte, mul_add]
    have hns : (Complex.normSq t : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr ht).ne'
    have hmc : t * starRingEnd ℂ t = (Complex.normSq t : ℂ) := Complex.mul_conj t
    have hstep : t * ((((hFun (t * w).re - (t * w).re) / Complex.normSq t : ℝ) : ℂ) *
        starRingEnd ℂ t) = ((hFun (t * w).re - (t * w).re : ℝ) : ℂ) := by
      push_cast
      calc t * ((↑(hFun (t * w).re) - ↑(t * w).re) / ↑(Complex.normSq t) * starRingEnd ℂ t)
          = (↑(hFun (t * w).re) - ↑(t * w).re) * (t * starRingEnd ℂ t) / ↑(Complex.normSq t) := by
            ring
        _ = (↑(hFun (t * w).re) - ↑(t * w).re) * ↑(Complex.normSq t) / ↑(Complex.normSq t) := by
            rw [hmc]
        _ = ↑(hFun (t * w).re) - ↑(t * w).re := mul_div_cancel_right₀ _ hns
    rw [hstep]

private lemma mul_psiInvFun_re (w t : ℂ) :
    (t * psiInvFun w t).re = if t = 0 then 0 else hFun (t * w).re := by
  rw [mul_psiInvFun]
  split_ifs with ht
  · simp
  · simp

private lemma psiFun_eq_self {w t : ℂ} (h : (t * w).re ≤ 1 / 2) : psiFun w t = w := by
  by_cases ht : t = 0
  · simp [psiFun, ht]
  · unfold psiFun
    rw [if_neg ht, gFun_eq_self h, sub_self, zero_div, Complex.ofReal_zero, zero_mul, add_zero]

private lemma psiInvFun_eq_self {w t : ℂ} (h : (t * w).re ≤ 1 / 2) : psiInvFun w t = w := by
  by_cases ht : t = 0
  · simp [psiInvFun, ht]
  · unfold psiInvFun
    rw [if_neg ht, hFun_eq_self h, sub_self, zero_div, Complex.ofReal_zero, zero_mul, add_zero]

private lemma psiInvFun_psiFun (w t : ℂ) : psiInvFun (psiFun w t) t = w := by
  by_cases ht : t = 0
  · simp [psiFun, psiInvFun, ht]
  · have hre : (t * psiFun w t).re = gFun (t * w).re := by
      rw [mul_psiFun_re, if_neg ht]
    simp only [psiInvFun, ht, ↓reduceIte, hre, hFun_gFun]
    simp only [psiFun, ht, ↓reduceIte]
    push_cast
    ring

private lemma psiFun_psiInvFun {w t : ℂ} (hw : (t * w).re < 1) :
    psiFun (psiInvFun w t) t = w := by
  by_cases ht : t = 0
  · simp [psiFun, psiInvFun, ht]
  · have hre : (t * psiInvFun w t).re = hFun (t * w).re := by
      rw [mul_psiInvFun_re, if_neg ht]
    simp only [psiFun, ht, ↓reduceIte, hre, gFun_hFun hw]
    simp only [psiInvFun, ht, ↓reduceIte]
    push_cast
    ring

private lemma contDiff_normSq_real : ContDiff ℝ ∞ (fun t : ℂ => Complex.normSq t) := by
  have hEq : (fun t : ℂ => Complex.normSq t) = fun t => t.re * t.re + t.im * t.im := by
    funext t; simp [Complex.normSq_apply]
  rw [hEq]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

private lemma contDiff_psiFun : ContDiff ℝ ∞ (fun p : ℂ × ℂ => psiFun p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨w, t⟩
  by_cases ht : t = 0
  · subst ht
    have hopen : IsOpen { p : ℂ × ℂ | (p.2 * p.1).re < 1 / 2 } :=
      isOpen_lt (Complex.reCLM.continuous.comp (continuous_snd.mul continuous_fst)) continuous_const
    have hmem : (w, (0 : ℂ)) ∈ { p : ℂ × ℂ | (p.2 * p.1).re < 1 / 2 } := by
      show ((0 : ℂ) * w).re < 1 / 2
      norm_num
    refine contDiffAt_fst.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact psiFun_eq_self (le_of_lt hp)
  · have hopen : IsOpen { p : ℂ × ℂ | p.2 ≠ 0 } :=
      isClosed_singleton.isOpen_compl.preimage continuous_snd
    have hre_cd : ContDiff ℝ ∞ (fun p : ℂ × ℂ => (p.2 * p.1).re) :=
      Complex.reCLM.contDiff.comp (contDiff_snd.mul contDiff_fst)
    have hns_cd : ContDiff ℝ ∞ (fun p : ℂ × ℂ => Complex.normSq p.2) :=
      contDiff_normSq_real.comp contDiff_snd
    have hquot_cd : ContDiffAt ℝ ∞
        (fun p : ℂ × ℂ => (gFun (p.2 * p.1).re - (p.2 * p.1).re) / Complex.normSq p.2) (w, t) :=
      ((contDiff_gFun.comp hre_cd).sub hre_cd).contDiffAt.div hns_cd.contDiffAt
        (Complex.normSq_pos.mpr ht).ne'
    have hfull_cd : ContDiffAt ℝ ∞
        (fun p : ℂ × ℂ => p.1 +
          (((gFun (p.2 * p.1).re - (p.2 * p.1).re) / Complex.normSq p.2 : ℝ) : ℂ) *
            starRingEnd ℂ p.2) (w, t) :=
      contDiffAt_fst.add ((Complex.ofRealCLM.contDiff.contDiffAt.comp (w, t) hquot_cd).mul
        (Complex.conjCLE.contDiff.comp contDiff_snd).contDiffAt)
    refine hfull_cd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ht] with p hp
    simp [psiFun, hp]

private lemma contDiffAt_psiInvFun {w t : ℂ} (hw : (t * w).re < 1) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => psiInvFun p.1 p.2) (w, t) := by
  by_cases ht : t = 0
  · subst ht
    have hopen : IsOpen { p : ℂ × ℂ | (p.2 * p.1).re < 1 / 2 } :=
      isOpen_lt (Complex.reCLM.continuous.comp (continuous_snd.mul continuous_fst)) continuous_const
    have hmem : (w, (0 : ℂ)) ∈ { p : ℂ × ℂ | (p.2 * p.1).re < 1 / 2 } := by
      show ((0 : ℂ) * w).re < 1 / 2
      norm_num
    refine contDiffAt_fst.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact psiInvFun_eq_self (le_of_lt hp)
  · have hopen : IsOpen { p : ℂ × ℂ | p.2 ≠ 0 } :=
      isClosed_singleton.isOpen_compl.preimage continuous_snd
    have hre_cd : ContDiff ℝ ∞ (fun p : ℂ × ℂ => (p.2 * p.1).re) :=
      Complex.reCLM.contDiff.comp (contDiff_snd.mul contDiff_fst)
    have hns_cd : ContDiff ℝ ∞ (fun p : ℂ × ℂ => Complex.normSq p.2) :=
      contDiff_normSq_real.comp contDiff_snd
    have hh_cd : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => hFun (p.2 * p.1).re) (w, t) := by
      change ContDiffAt ℝ ∞ (hFun ∘ fun p : ℂ × ℂ => (p.2 * p.1).re) (w, t)
      exact (contDiffAt_hFun hw).comp (w, t) hre_cd.contDiffAt
    have hquot_cd : ContDiffAt ℝ ∞
        (fun p : ℂ × ℂ => (hFun (p.2 * p.1).re - (p.2 * p.1).re) / Complex.normSq p.2) (w, t) :=
      (hh_cd.sub hre_cd.contDiffAt).div hns_cd.contDiffAt (Complex.normSq_pos.mpr ht).ne'
    have hfull_cd : ContDiffAt ℝ ∞
        (fun p : ℂ × ℂ => p.1 +
          (((hFun (p.2 * p.1).re - (p.2 * p.1).re) / Complex.normSq p.2 : ℝ) : ℂ) *
            starRingEnd ℂ p.2) (w, t) :=
      contDiffAt_fst.add ((Complex.ofRealCLM.contDiff.contDiffAt.comp (w, t) hquot_cd).mul
        (Complex.conjCLE.contDiff.comp contDiff_snd).contDiffAt)
    refine hfull_cd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ht] with p hp
    simp [psiInvFun, hp]

private noncomputable def PsiFun {m : ℕ} [NeZero m] (z : Fin m → ℂ) (t : ℂ) : Fin m → ℂ :=
  Function.update z 0 (psiFun (z 0) t)

private noncomputable def PsiInvFun {m : ℕ} [NeZero m] (z : Fin m → ℂ) (t : ℂ) : Fin m → ℂ :=
  Function.update z 0 (psiInvFun (z 0) t)

private lemma PsiFun_zero {m : ℕ} [NeZero m] (z : Fin m → ℂ) (t : ℂ) :
    PsiFun z t 0 = psiFun (z 0) t :=
  Function.update_self 0 _ z

private lemma PsiInvFun_zero {m : ℕ} [NeZero m] (z : Fin m → ℂ) (t : ℂ) :
    PsiInvFun z t 0 = psiInvFun (z 0) t :=
  Function.update_self 0 _ z

private lemma PsiFun_eq_self {m : ℕ} [NeZero m] {z : Fin m → ℂ} {t : ℂ}
    (h : (t * z 0).re ≤ 1 / 2) : PsiFun z t = z := by
  funext j
  by_cases hj : j = 0
  · subst hj; simp [PsiFun, psiFun_eq_self h]
  · simp [PsiFun, Function.update_of_ne hj]

private lemma PsiInvFun_eq_self {m : ℕ} [NeZero m] {z : Fin m → ℂ} {t : ℂ}
    (h : (t * z 0).re ≤ 1 / 2) : PsiInvFun z t = z := by
  funext j
  by_cases hj : j = 0
  · subst hj; simp [PsiInvFun, psiInvFun_eq_self h]
  · simp [PsiInvFun, Function.update_of_ne hj]

private lemma PsiInvFun_PsiFun {m : ℕ} [NeZero m] (z : Fin m → ℂ) (t : ℂ) :
    PsiInvFun (PsiFun z t) t = z := by
  funext j
  by_cases hj : j = 0
  · subst hj; simp [PsiFun, PsiInvFun, psiInvFun_psiFun]
  · simp [PsiFun, PsiInvFun, Function.update_of_ne hj]

private lemma PsiFun_PsiInvFun {m : ℕ} [NeZero m] {z : Fin m → ℂ} {t : ℂ}
    (hz : (t * z 0).re < 1) : PsiFun (PsiInvFun z t) t = z := by
  funext j
  by_cases hj : j = 0
  · subst hj; simp [PsiFun, PsiInvFun, psiFun_psiInvFun hz]
  · simp [PsiFun, PsiInvFun, Function.update_of_ne hj]

private lemma contDiff_PsiFun {m : ℕ} [NeZero m] :
    ContDiff ℝ ∞ (fun p : (Fin m → ℂ) × ℂ => PsiFun p.1 p.2) := by
  refine contDiff_pi.mpr fun j => ?_
  by_cases hj : j = 0
  · subst hj
    have hEq : (fun p : (Fin m → ℂ) × ℂ => PsiFun p.1 p.2 0) =
        fun p => psiFun (p.1 0) p.2 := by
      funext p; exact PsiFun_zero p.1 p.2
    rw [hEq]
    exact contDiff_psiFun.comp (((contDiff_apply ℝ ℂ (0 : Fin m)).comp contDiff_fst).prodMk
      contDiff_snd)
  · have hEq : (fun p : (Fin m → ℂ) × ℂ => PsiFun p.1 p.2 j) = fun p => p.1 j := by
      funext p; simp [PsiFun, Function.update_of_ne hj]
    rw [hEq]
    exact (contDiff_apply ℝ ℂ j).comp contDiff_fst

private lemma contDiffAt_PsiInvFun {m : ℕ} [NeZero m] {z : Fin m → ℂ} {t : ℂ}
    (hz : (t * z 0).re < 1) :
    ContDiffAt ℝ ∞ (fun p : (Fin m → ℂ) × ℂ => PsiInvFun p.1 p.2) (z, t) := by
  refine contDiffAt_pi.mpr fun j => ?_
  by_cases hj : j = 0
  · subst hj
    have hEq : (fun p : (Fin m → ℂ) × ℂ => PsiInvFun p.1 p.2 0) =
        fun p => psiInvFun (p.1 0) p.2 := by
      funext p; exact PsiInvFun_zero p.1 p.2
    rw [hEq]
    exact (contDiffAt_psiInvFun hz).comp (z, t)
      ((((contDiff_apply ℝ ℂ (0 : Fin m)).comp contDiff_fst).prodMk contDiff_snd).contDiffAt)
  · have hEq : (fun p : (Fin m → ℂ) × ℂ => PsiInvFun p.1 p.2 j) = fun p => p.1 j := by
      funext p; simp [PsiInvFun, Function.update_of_ne hj]
    rw [hEq]
    exact ((contDiff_apply ℝ ℂ j).comp contDiff_fst).contDiffAt

/-! ### Section 4: The deformation family `𝒳`, trivialization `Φ`, and submersion `ϖ` -/

private noncomputable def boundM {m : ℕ} [NeZero m] (P : Finset (Fin m → ℂ)) : ℝ :=
  (∑ p ∈ P, ‖p 0‖) + 1

private lemma boundM_pos {m : ℕ} [NeZero m] (P : Finset (Fin m → ℂ)) : 0 < boundM P := by
  unfold boundM
  have : 0 ≤ ∑ p ∈ P, ‖p 0‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

private lemma norm_lt_boundM {m : ℕ} [NeZero m] {P : Finset (Fin m → ℂ)} {p : Fin m → ℂ}
    (hp : p ∈ P) : ‖p 0‖ < boundM P := by
  unfold boundM
  have hle : ‖p 0‖ ≤ ∑ q ∈ P, ‖q 0‖ :=
    Finset.single_le_sum (fun q _ => norm_nonneg (q 0)) hp
  linarith

private noncomputable def diskRadius {m : ℕ} [NeZero m] (P : Finset (Fin m → ℂ)) : ℝ :=
  (4 * boundM P)⁻¹

private lemma diskRadius_pos {m : ℕ} [NeZero m] (P : Finset (Fin m → ℂ)) : 0 < diskRadius P :=
  inv_pos.mpr (mul_pos (by norm_num) (boundM_pos P))

private lemma re_mul_lt_quarter {m : ℕ} [NeZero m] {P : Finset (Fin m → ℂ)}
    {z : Fin m → ℂ} (hz : ‖z 0‖ < boundM P) {t : complexDisk (diskRadius P)} :
    (t.1 * z 0).re < 1 / 4 := by
  have hre : (t.1 * z 0).re ≤ ‖t.1 * z 0‖ := Complex.re_le_norm _
  have hmul : ‖t.1 * z 0‖ = ‖t.1‖ * ‖z 0‖ := norm_mul _ _
  have ht : ‖t.1‖ < (4 * boundM P)⁻¹ := t.2
  have hM : 0 < boundM P := boundM_pos P
  have h1 : ‖t.1‖ * ‖z 0‖ < (4 * boundM P)⁻¹ * boundM P := by
    calc ‖t.1‖ * ‖z 0‖ ≤ ‖t.1‖ * boundM P :=
          mul_le_mul_of_nonneg_left hz.le (norm_nonneg _)
      _ < (4 * boundM P)⁻¹ * boundM P := mul_lt_mul_of_pos_right ht hM
  have h2 : (4 * boundM P)⁻¹ * boundM P = 1 / 4 := by
    field_simp [hM.ne']
  linarith

private noncomputable def nbhdU (m : ℕ) [NeZero m] (P : Finset (Fin m → ℂ)) :
    TopologicalSpace.Opens (BlowUp m P) :=
  ⟨{ x : BlowUp m P | ‖x.base 0‖ < boundM P },
    isOpen_lt (continuous_norm.comp ((continuous_apply 0).comp continuous_blowUpProj))
      continuous_const⟩

private noncomputable def familyOpen (m : ℕ) [NeZero m] (P : Finset (Fin m → ℂ)) :
    TopologicalSpace.Opens (BlowUp m P × complexDisk (diskRadius P)) :=
  ⟨{ p | (p.2.1 * p.1.base 0).re < 1 },
    isOpen_lt
      (Complex.reCLM.continuous.comp
        ((continuous_subtype_val.comp continuous_snd).mul
          ((continuous_apply 0).comp (continuous_blowUpProj.comp continuous_fst))))
      continuous_const⟩

private lemma PsiFun_notMem {m : ℕ} [NeZero m] {P : Finset (Fin m → ℂ)}
    {z : Fin m → ℂ} (hz : z ∉ P) (t : complexDisk (diskRadius P)) :
    PsiFun z t.1 ∉ P := by
  intro hmem
  have hlt : (t.1 * (PsiFun z t.1) 0).re < 1 / 4 :=
    re_mul_lt_quarter (norm_lt_boundM hmem)
  have hfix : PsiInvFun (PsiFun z t.1) t.1 = PsiFun z t.1 :=
    PsiInvFun_eq_self (by linarith)
  rw [PsiInvFun_PsiFun] at hfix
  exact hz (hfix ▸ hmem)

private lemma PsiInvFun_notMem {m : ℕ} [NeZero m] {P : Finset (Fin m → ℂ)}
    {z : Fin m → ℂ} (hz : z ∉ P) {t : complexDisk (diskRadius P)}
    (hre : (t.1 * z 0).re < 1) :
    PsiInvFun z t.1 ∉ P := by
  intro hmem
  have hlt : (t.1 * (PsiInvFun z t.1) 0).re < 1 / 4 :=
    re_mul_lt_quarter (norm_lt_boundM hmem)
  have hfix : PsiFun (PsiInvFun z t.1) t.1 = PsiInvFun z t.1 :=
    PsiFun_eq_self (by linarith)
  rw [PsiFun_PsiInvFun hre] at hfix
  exact hz (hfix ▸ hmem)

private noncomputable def phiToFun {m : ℕ} [NeZero m] {P : Finset (Fin m → ℂ)}
    (p : BlowUp m P × complexDisk (diskRadius P)) : familyOpen m P :=
  if hx : p.1.base ∈ P then
    ⟨p, by
      change (p.2.1 * p.1.base 0).re < 1
      have h := re_mul_lt_quarter (norm_lt_boundM hx) (t := p.2)
      linarith⟩
  else
    ⟨((outerChartHomeo m P).symm (PsiFun p.1.base p.2.1), p.2), by
      change (p.2.1 * ((outerChartHomeo m P).symm (PsiFun p.1.base p.2.1)).base 0).re < 1
      have hbase : ((outerChartHomeo m P).symm (PsiFun p.1.base p.2.1)).base =
          PsiFun p.1.base p.2.1 := rfl
      rw [hbase, PsiFun_zero]
      exact mul_psiFun_re_lt_one _ _⟩

private noncomputable def phiInvFun {m : ℕ} [NeZero m] {P : Finset (Fin m → ℂ)}
    (p : familyOpen m P) : BlowUp m P × complexDisk (diskRadius P) :=
  if p.1.1.base ∈ P then p.1
  else ((outerChartHomeo m P).symm (PsiInvFun p.1.1.base p.1.2.1), p.1.2)

private lemma phiToFun_of_mem_nbhdU {m : ℕ} [NeZero m] {P : Finset (Fin m → ℂ)}
    {x : BlowUp m P} (hxU : x ∈ nbhdU m P) (t : complexDisk (diskRadius P)) :
    (phiToFun (x, t)).1 = (x, t) := by
  dsimp only [phiToFun]
  split_ifs with hxP
  · rfl
  · have hlt : (t.1 * x.base 0).re < 1 / 4 := re_mul_lt_quarter hxU
    have hpsi : PsiFun x.base t.1 = x.base := PsiFun_eq_self (by linarith)
    refine Prod.ext ?_ rfl
    change (outerChartHomeo m P).symm (PsiFun x.base t.1) = x
    rw [hpsi]
    exact (outerChartHomeo m P).left_inv hxP

private lemma phiInvFun_of_mem_nbhdU {m : ℕ} [NeZero m] {P : Finset (Fin m → ℂ)}
    {p : familyOpen m P} (hxU : p.1.1 ∈ nbhdU m P) :
    phiInvFun p = p.1 := by
  dsimp only [phiInvFun]
  split_ifs with hxP
  · rfl
  · have hlt : (p.1.2.1 * p.1.1.base 0).re < 1 / 4 := re_mul_lt_quarter hxU
    have hpsi : PsiInvFun p.1.1.base p.1.2.1 = p.1.1.base := PsiInvFun_eq_self (by linarith)
    refine Prod.ext ?_ rfl
    rw [hpsi]
    exact (outerChartHomeo m P).left_inv hxP

private lemma phiInvFun_phiToFun {m : ℕ} [NeZero m] {P : Finset (Fin m → ℂ)}
    (p : BlowUp m P × complexDisk (diskRadius P)) :
    phiInvFun (phiToFun p) = p := by
  rcases p with ⟨x, t⟩
  by_cases hxP : x.base ∈ P
  · simp [phiToFun, phiInvFun, hxP]
  · have hnotP : PsiFun x.base t.1 ∉ P := PsiFun_notMem hxP t
    have hbase : ((outerChartHomeo m P).symm (PsiFun x.base t.1)).base = PsiFun x.base t.1 := rfl
    simp only [phiToFun, phiInvFun, hxP, ↓reduceDIte, hbase, hnotP, ↓reduceIte, PsiInvFun_PsiFun]
    exact Prod.ext ((outerChartHomeo m P).left_inv hxP) rfl

private lemma phiToFun_phiInvFun {m : ℕ} [NeZero m] {P : Finset (Fin m → ℂ)}
    (p : familyOpen m P) :
    phiToFun (phiInvFun p) = p := by
  rcases p with ⟨⟨x, t⟩, hp⟩
  apply Subtype.ext
  by_cases hxP : x.base ∈ P
  · simp [phiToFun, phiInvFun, hxP]
  · have hnotP : PsiInvFun x.base t.1 ∉ P := PsiInvFun_notMem hxP hp
    have hbase : ((outerChartHomeo m P).symm (PsiInvFun x.base t.1)).base =
        PsiInvFun x.base t.1 := rfl
    simp only [phiInvFun, phiToFun, hxP, ↓reduceIte, hbase, hnotP, ↓reduceDIte,
      PsiFun_PsiInvFun hp]
    exact Prod.ext ((outerChartHomeo m P).left_inv hxP) rfl

private lemma contMDiff_phiToFun {m : ℕ} [NeZero m] {P : Finset (Fin m → ℂ)} :
    ContMDiff
      (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ))
      ∞ (phiToFun (m := m) (P := P)) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  intro ⟨x, t⟩
  by_cases hxU : x ∈ nbhdU m P
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    have hopen : IsOpen ((nbhdU m P : Set (BlowUp m P)) ×ˢ (Set.univ : Set (complexDisk (diskRadius P)))) :=
      (nbhdU m P).isOpen.prod isOpen_univ
    filter_upwards [hopen.mem_nhds ⟨hxU, trivial⟩] with q hq
    exact phiToFun_of_mem_nbhdU hq.1 q.2
  · have hxP : x.base ∉ P := fun h => hxU (norm_lt_boundM h)
    let e := outerChartHomeo m P
    have he_mem : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin m → ℂ) ∞ (BlowUp m P) :=
      IsManifold.subset_maximalAtlas (outerChartHomeo_mem_atlas m P)
    have hfst : ContMDiffAt (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin m → ℂ) ∞
        (fun q : BlowUp m P × complexDisk (diskRadius P) => e q.1) (x, t) :=
      (contMDiffAt_of_mem_maximalAtlas he_mem hxP).comp (x, t) contMDiffAt_fst
    have hsnd : ContMDiffAt (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun q : BlowUp m P × complexDisk (diskRadius P) => q.2.1) (x, t) :=
      (contMDiff_subtype_val (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt.comp (x, t) contMDiffAt_snd
    have hpair : ContMDiffAt (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ))
        (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ)) ∞
        (fun q : BlowUp m P × complexDisk (diskRadius P) => (e q.1, q.2.1)) (x, t) :=
      hfst.prodMk hsnd
    have hpsi_map : ContMDiffAt (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin m → ℂ) ∞
        (fun p : (Fin m → ℂ) × ℂ => PsiFun p.1 p.2) (e x, t.1) := by
      rw [contMDiffAt_iff]
      refine ⟨contDiff_PsiFun.continuous.continuousAt, ?_⟩
      change ContDiffWithinAt ℝ ∞ (fun p : (Fin m → ℂ) × ℂ => PsiFun p.1 p.2)
        (Set.range (id : (Fin m → ℂ) × ℂ → (Fin m → ℂ) × ℂ)) (e x, t.1)
      rw [Set.range_id]
      exact (contDiff_PsiFun (m := m)).contDiffAt.contDiffWithinAt
    have hpsi : ContMDiffAt (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin m → ℂ) ∞
        (fun q : BlowUp m P × complexDisk (diskRadius P) => PsiFun (e q.1) q.2.1) (x, t) :=
      hpsi_map.comp (x, t) hpair
    have hsymm : ContMDiffAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ e.symm (PsiFun (e x) t.1) :=
      contMDiffAt_symm_of_mem_maximalAtlas he_mem (PsiFun_notMem hxP t)
    have hcomp : ContMDiffAt (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ))
        (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ)) ∞
        (fun q : BlowUp m P × complexDisk (diskRadius P) =>
          (e.symm (PsiFun (e q.1) q.2.1), q.2)) (x, t) :=
      (hsymm.comp (x, t) hpsi).prodMk contMDiffAt_snd
    refine hcomp.congr_of_eventuallyEq ?_
    have hopen : IsOpen (e.source ×ˢ (Set.univ : Set (complexDisk (diskRadius P)))) :=
      e.open_source.prod isOpen_univ
    filter_upwards [hopen.mem_nhds ⟨hxP, trivial⟩] with q hq
    have hqP : q.1.base ∉ P := hq.1
    change (phiToFun q).1 = (e.symm (PsiFun (e q.1) q.2.1), q.2)
    dsimp only [phiToFun]
    rw [dif_neg hqP]
    rfl

private lemma contMDiff_phiInvFun {m : ℕ} [NeZero m] {P : Finset (Fin m → ℂ)} :
    ContMDiff
      (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ))
      ∞ (phiInvFun (m := m) (P := P)) := by
  intro ⟨⟨x, t⟩, hp⟩
  by_cases hxU : x ∈ nbhdU m P
  · have hval : ContMDiffAt (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ))
        (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ)) ∞
        (Subtype.val : familyOpen m P → BlowUp m P × complexDisk (diskRadius P))
        ⟨(x, t), hp⟩ :=
      contMDiff_subtype_val.contMDiffAt
    refine hval.congr_of_eventuallyEq ?_
    have hopen : IsOpen { q : familyOpen m P | q.1.1 ∈ nbhdU m P } :=
      (nbhdU m P).isOpen.preimage (continuous_fst.comp continuous_subtype_val)
    filter_upwards [hopen.mem_nhds hxU] with q hq
    exact phiInvFun_of_mem_nbhdU hq
  · have hxP : x.base ∉ P := fun h => hxU (norm_lt_boundM h)
    let e := outerChartHomeo m P
    have he_mem : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin m → ℂ) ∞ (BlowUp m P) :=
      IsManifold.subset_maximalAtlas (outerChartHomeo_mem_atlas m P)
    let p₀ : familyOpen m P := ⟨(x, t), hp⟩
    have hval : ContMDiffAt (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ))
        (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ)) ∞
        (Subtype.val : familyOpen m P → BlowUp m P × complexDisk (diskRadius P))
        p₀ :=
      contMDiff_subtype_val.contMDiffAt
    have hfst : ContMDiffAt (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin m → ℂ) ∞
        (fun q : familyOpen m P => e q.1.1) p₀ :=
      (contMDiffAt_of_mem_maximalAtlas he_mem hxP).comp p₀
        (contMDiffAt_fst.comp p₀ hval)
    have hsnd : ContMDiffAt (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun q : familyOpen m P => q.1.2.1) p₀ :=
      (contMDiff_subtype_val (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt.comp p₀
        (contMDiffAt_snd.comp p₀ hval)
    have hpair : ContMDiffAt (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ))
        (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ)) ∞
        (fun q : familyOpen m P => (e q.1.1, q.1.2.1)) p₀ :=
      hfst.prodMk hsnd
    have hpsi_map : ContMDiffAt (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin m → ℂ) ∞
        (fun p : (Fin m → ℂ) × ℂ => PsiInvFun p.1 p.2) (e x, t.1) := by
      rw [contMDiffAt_iff]
      have hcd : ContDiffAt ℝ ∞ (fun p : (Fin m → ℂ) × ℂ => PsiInvFun p.1 p.2) (e x, t.1) :=
        contDiffAt_PsiInvFun hp
      refine ⟨hcd.continuousAt, ?_⟩
      change ContDiffWithinAt ℝ ∞ (fun p : (Fin m → ℂ) × ℂ => PsiInvFun p.1 p.2)
        (Set.range (id : (Fin m → ℂ) × ℂ → (Fin m → ℂ) × ℂ)) (e x, t.1)
      rw [Set.range_id]
      exact hcd.contDiffWithinAt
    have hpsi : ContMDiffAt (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin m → ℂ) ∞
        (fun q : familyOpen m P => PsiInvFun (e q.1.1) q.1.2.1) p₀ :=
      hpsi_map.comp p₀ hpair
    have hsymm : ContMDiffAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ e.symm (PsiInvFun (e x) t.1) :=
      contMDiffAt_symm_of_mem_maximalAtlas he_mem (PsiInvFun_notMem hxP hp)
    have hcomp : ContMDiffAt (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ))
        (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ)) ∞
        (fun q : familyOpen m P => (e.symm (PsiInvFun (e q.1.1) q.1.2.1), q.1.2))
        p₀ :=
      (hsymm.comp p₀ hpsi).prodMk (contMDiffAt_snd.comp p₀ hval)
    refine hcomp.congr_of_eventuallyEq ?_
    have hopen : IsOpen { q : familyOpen m P | q.1.1 ∈ e.source } :=
      e.open_source.preimage (continuous_fst.comp continuous_subtype_val)
    filter_upwards [hopen.mem_nhds hxP] with q hq
    have hqP : q.1.1.base ∉ P := hq
    dsimp only [phiInvFun]
    rw [if_neg hqP]
    rfl

private noncomputable def trivDiffeo (m : ℕ) [NeZero m] (P : Finset (Fin m → ℂ)) :
    (BlowUp m P × complexDisk (diskRadius P)) ≃ₘ⟮(𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ)),
      (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, ℂ))⟯ (familyOpen m P) where
  toFun := phiToFun
  invFun := phiInvFun
  left_inv := phiInvFun_phiToFun
  right_inv := phiToFun_phiInvFun
  contMDiff_toFun := contMDiff_phiToFun
  contMDiff_invFun := contMDiff_phiInvFun

/-! ### Section 5: Holomorphic submersion `ϖ : 𝒳 → Δ_r` -/

private lemma isSubmersion_openProdProj {m : ℕ} [NeZero m] {P : Finset (Fin m → ℂ)} {r : ℝ}
    (s : TopologicalSpace.Opens (BlowUp m P × complexDisk r)) :
    Manifold.IsSubmersion (𝓘(ℂ, Fin m → ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
      (fun p : s => p.1.2) := by
  have hcomp : Manifold.IsSubmersionOfComplement (Fin m → ℂ)
      (𝓘(ℂ, Fin m → ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
      (fun p : s => p.1.2) := by
    intro p
    refine Manifold.IsSubmersionAtOfComplement.mk_of_charts
      (ContinuousLinearEquiv.prodComm ℂ (Fin m → ℂ) ℂ)
      (chartAt (ModelProd (Fin m → ℂ) ℂ) p)
      (chartAt ℂ p.1.2)
      (mem_chart_source _ p)
      (mem_chart_source _ p.1.2)
      (IsManifold.chart_mem_maximalAtlas p)
      (IsManifold.chart_mem_maximalAtlas p.1.2)
      ?_ ?_
    · intro q _
      change q.1.2 ∈ ((OpenPartialHomeomorph.refl ℂ).subtypeRestr ⟨p.1.2⟩).source
      simp
    · intro y hy
      have hy_tgt : (y : ModelProd (Fin m → ℂ) ℂ) ∈ (chartAt (ModelProd (Fin m → ℂ) ℂ) p).target := by
        simpa [OpenPartialHomeomorph.extend, ModelWithCorners.prod] using hy
      have hsymm : ((chartAt (ModelProd (Fin m → ℂ) ℂ) p).symm y).1 =
          (chartAt (ModelProd (Fin m → ℂ) ℂ) p.1).symm y :=
        ((chartAt (ModelProd (Fin m → ℂ) ℂ) p.1).subtypeRestr_symm_eqOn ⟨p⟩ hy_tgt).symm
      have hy2 : y.2 ∈ (chartAt ℂ p.1.2).target := by
        have h1 : (y : ModelProd (Fin m → ℂ) ℂ) ∈
            ((chartAt (ModelProd (Fin m → ℂ) ℂ) p.1).subtypeRestr ⟨p⟩).target := hy_tgt
        have h2 : (y : ModelProd (Fin m → ℂ) ℂ) ∈
            (chartAt (ModelProd (Fin m → ℂ) ℂ) p.1).target :=
          (chartAt (ModelProd (Fin m → ℂ) ℂ) p.1).subtypeRestr_target_subset ⟨p⟩ h1
        exact h2.2
      change (chartAt ℂ p.1.2) ((chartAt (ModelProd (Fin m → ℂ) ℂ) p).symm y).1.2 = y.2
      rw [hsymm]
      change (chartAt ℂ p.1.2) ((chartAt ℂ p.1.2).symm y.2) = y.2
      exact (chartAt ℂ p.1.2).right_inv hy2
  exact hcomp.isSubmersion

private lemma isSubmersion_familyProj (m : ℕ) [NeZero m] (P : Finset (Fin m → ℂ)) :
    Manifold.IsSubmersion (𝓘(ℂ, Fin m → ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
      (fun p : familyOpen m P => p.1.2) :=
  isSubmersion_openProdProj (familyOpen m P)

/-! ### Section 6: Non-triviality — no holomorphic surjection `Bl_P(ℂ^m) → 𝒳_t` for `t ≠ 0` -/

private lemma mdifferentiable_outerChart_inv_line {m : ℕ} [NeZero m] {P : Finset (Fin m → ℂ)}
    {a v : Fin m → ℂ} (havoid : ∀ ζ : ℂ, a + ζ • v ∉ P) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin m → ℂ)
      (fun ζ : ℂ => (outerChartHomeo m P).symm (a + ζ • v)) := by
  intro ζ
  let e := outerChartHomeo m P
  have he_mem : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin m → ℂ) ω (BlowUp m P) :=
    IsManifold.subset_maximalAtlas (outerChartHomeo_mem_atlas m P)
  have hsymm : ContMDiffAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) ω e.symm (a + ζ • v) :=
    contMDiffAt_symm_of_mem_maximalAtlas he_mem (havoid ζ)
  have hline : ContDiff ℂ ω (fun τ : ℂ => a + τ • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  exact (hsymm.comp ζ hline.contMDiff.contMDiffAt).mdifferentiableAt (by simp)

private lemma bounded_holomorphic_const_on_line {m : ℕ} [NeZero m] {P : Finset (Fin m → ℂ)}
    {H : BlowUp m P → ℂ} (hH : MDifferentiable 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ) H)
    (hbdd : Bornology.IsBounded (Set.range H))
    {a v : Fin m → ℂ} (havoid : ∀ ζ : ℂ, a + ζ • v ∉ P) (ζ : ℂ) :
    H ((outerChartHomeo m P).symm (a + ζ • v)) = H ((outerChartHomeo m P).symm a) := by
  let g : ℂ → ℂ := fun τ => H ((outerChartHomeo m P).symm (a + τ • v))
  have hg_diff : Differentiable ℂ g := by
    intro τ
    have hmd := (hH _).comp τ (mdifferentiable_outerChart_inv_line havoid τ)
    exact mdifferentiableAt_iff_differentiableAt.mp hmd
  have hg_bdd : Bornology.IsBounded (Set.range g) :=
    hbdd.subset (Set.range_comp_subset_range _ _)
  have hEq := hg_diff.apply_eq_apply_of_bounded hg_bdd ζ 0
  simpa [g] using hEq

private lemma bounded_holomorphic_const_on_outer_of_dim_one {m : ℕ} [NeZero m]
    (hm : m = 1) {P : Finset (Fin m → ℂ)}
    {H : BlowUp m P → ℂ} (hH : MDifferentiable 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ) H)
    (hbdd : Bornology.IsBounded (Set.range H))
    (z₁ z₂ : Fin m → ℂ) :
    H ((outerChartHomeo m P).symm z₁) = H ((outerChartHomeo m P).symm z₂) := by
  have hfin_sub : ∀ j : Fin m, j = 0 := fun j => Fin.ext (by omega)
  have hproj_sub : Subsingleton (Projectivization ℂ (Fin m → ℂ)) := by
    refine ⟨fun u v => ?_⟩
    induction u using Projectivization.ind with | h u hu =>
    induction v using Projectivization.ind with | h v hv =>
    have hu0 : u 0 ≠ 0 := fun h => hu (funext fun j => by rw [hfin_sub j, h]; rfl)
    have hv0 : v 0 ≠ 0 := fun h => hv (funext fun j => by rw [hfin_sub j, h]; rfl)
    refine (Projectivization.mk_eq_mk_iff' ℂ u v hu hv).2 ⟨u 0 / v 0, ?_⟩
    funext j
    rw [hfin_sub j]
    simp [div_mul_cancel₀ _ hv0]
  let σ : ℂ → BlowUp m P := fun ζ => (outerChartHomeo m P).symm (fun _ => ζ)
  have hσ_diff : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin m → ℂ) σ := by
    intro ζ
    by_cases hζ : (fun _ : Fin m => ζ) ∈ P
    · let p : P := ⟨fun _ => ζ, hζ⟩
      let e := blowUpChartHomeo m P p 0
      have he_mem : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin m → ℂ) ω (BlowUp m P) :=
        IsManifold.subset_maximalAtlas (blowUpChartHomeo_mem_atlas m P p 0)
      have h0_tgt : (0 : Fin m → ℂ) ∈ e.target := by
        intro q hqp hEq
        have hproj0 : chartProj p.1 0 (0 : Fin m → ℂ) = p.1 := by simp [chartProj]
        rw [hproj0] at hEq
        exact hqp (Subtype.ext hEq.symm)
      have hsymm : ContMDiffAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) ω e.symm (0 : Fin m → ℂ) :=
        contMDiffAt_symm_of_mem_maximalAtlas he_mem h0_tgt
      have haff : ContDiff ℂ ω (fun τ : ℂ => fun _ : Fin m => τ - ζ) :=
        contDiff_pi.mpr fun _ => contDiff_id.sub contDiff_const
      have hcomp : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin m → ℂ) ω
          (fun τ : ℂ => e.symm (fun _ => τ - ζ)) ζ := by
        have h0eq : (fun _ : Fin m => ζ - ζ) = 0 := by funext _; simp
        have hsymm' : ContMDiffAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) ω e.symm
            (fun _ : Fin m => ζ - ζ) := by
          rw [h0eq]; exact hsymm
        exact hsymm'.comp ζ (haff.contMDiff.contMDiffAt (x := ζ))
      have hopen : IsOpen { τ : ℂ | ∀ q : P, q ≠ p → (fun _ : Fin m => τ) ≠ q.1 } := by
        have hEq : { τ : ℂ | ∀ q : P, q ≠ p → (fun _ : Fin m => τ) ≠ q.1 } =
            ⋂ (q : P) (_ : q ≠ p), (fun τ : ℂ => fun _ : Fin m => τ) ⁻¹' {q.1}ᶜ := by
          ext τ; simp
        rw [hEq]
        exact isOpen_iInter_of_finite fun q => isOpen_iInter_of_finite fun _ =>
          isClosed_singleton.isOpen_compl.preimage (continuous_pi fun _ => continuous_id)
      have hζ_mem : ∀ q : P, q ≠ p → (fun _ : Fin m => ζ) ≠ q.1 :=
        fun q hqp hEq => hqp (Subtype.ext hEq.symm)
      refine (hcomp.mdifferentiableAt (by simp)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hζ_mem] with τ _
      have hbase_eq : (e.symm (fun _ => τ - ζ)).base = (σ τ).base := by
        funext j
        rw [hfin_sub j]
        change chartProj p.1 0 (fun _ => τ - ζ) 0 = τ
        simp [chartProj, dirVec, p]
      cases h1 : σ τ with | mk b1 d1 m1 =>
      cases h2 : e.symm (fun _ => τ - ζ) with | mk b2 d2 m2 =>
      rw [h1, h2] at hbase_eq
      dsimp only at hbase_eq
      subst hbase_eq
      congr 1
      funext q
      exact Subsingleton.elim _ _
    · let e := outerChartHomeo m P
      have he_mem : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin m → ℂ) ω (BlowUp m P) :=
        IsManifold.subset_maximalAtlas (outerChartHomeo_mem_atlas m P)
      have hsymm : ContMDiffAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) ω e.symm (fun _ => ζ) :=
        contMDiffAt_symm_of_mem_maximalAtlas he_mem hζ
      have haff : ContDiff ℂ ω (fun τ : ℂ => fun _ : Fin m => τ) :=
        contDiff_pi.mpr fun _ => contDiff_id
      exact (hsymm.comp ζ haff.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hg_diff : Differentiable ℂ (H ∘ σ) := fun τ =>
    mdifferentiableAt_iff_differentiableAt.mp ((hH _).comp τ (hσ_diff τ))
  have hg_bdd : Bornology.IsBounded (Set.range (H ∘ σ)) :=
    hbdd.subset (Set.range_comp_subset_range _ _)
  have hEq := hg_diff.apply_eq_apply_of_bounded hg_bdd (z₁ 0) (z₂ 0)
  have hz1 : (fun _ : Fin m => z₁ 0) = z₁ := funext fun j => by rw [hfin_sub j]
  have hz2 : (fun _ : Fin m => z₂ 0) = z₂ := funext fun j => by rw [hfin_sub j]
  simpa [σ, hz1, hz2] using hEq

private lemma bounded_holomorphic_const_on_outer_of_two_le {m : ℕ} [NeZero m]
    (hm : 2 ≤ m) {P : Finset (Fin m → ℂ)}
    {H : BlowUp m P → ℂ} (hH : MDifferentiable 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ) H)
    (hbdd : Bornology.IsBounded (Set.range H))
    {z₁ z₂ : Fin m → ℂ} (hz₁ : z₁ ∉ P) (hz₂ : z₂ ∉ P) :
    H ((outerChartHomeo m P).symm z₁) = H ((outerChartHomeo m P).symm z₂) := by
  let i₀ : Fin m := 0
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h
    have : (0 : ℕ) = 1 := congr_arg Fin.val h
    omega
  let badAlpha : Finset ℂ :=
    P.image (fun p => (p i₁ - z₁ i₁) / (p i₀ - z₁ i₀)) ∪
    P.image (fun p => (p i₁ - z₂ i₁) / (p i₀ - z₂ i₀))
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset badAlpha
  let v : Fin m → ℂ := Pi.single i₀ (1 : ℂ) + α • Pi.single i₁ (1 : ℂ)
  have hv0 : v i₀ = 1 := by simp [v, hi01]
  have hv1 : v i₁ = α := by simp [v, hi01.symm]
  have havoid1 : ∀ τ : ℂ, z₁ + τ • v ∉ P := by
    intro τ hmem
    have h0 : z₁ i₀ + τ = (z₁ + τ • v) i₀ := by simp [hv0]
    have h1 : z₁ i₁ + τ * α = (z₁ + τ • v) i₁ := by simp [hv1]
    have hτ_ne : τ ≠ 0 := by
      intro hτ0
      rw [hτ0, zero_smul, add_zero] at hmem
      exact hz₁ hmem
    have hα_eq : α = ((z₁ + τ • v) i₁ - z₁ i₁) / ((z₁ + τ • v) i₀ - z₁ i₀) := by
      rw [← h0, ← h1]
      field_simp [hτ_ne]
      ring
    apply hα
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z₁ + τ • v, hmem, hα_eq.symm⟩)
  let D : (Fin m → ℂ) → ℂ := fun p => (p i₁ - z₂ i₁) - α * (p i₀ - z₂ i₀)
  let C : (Fin m → ℂ) → ℂ := fun p =>
    (p i₁ - z₂ i₁) * (z₁ i₀ - z₂ i₀) - (p i₀ - z₂ i₀) * (z₁ i₁ - z₂ i₁)
  let badZeta : Finset ℂ :=
    insert (z₂ i₀ - z₁ i₀) (P.image (fun p => -(C p) / (D p)))
  obtain ⟨ζ, hζ⟩ := Infinite.exists_notMem_finset badZeta
  let w : Fin m → ℂ := z₁ + ζ • v
  have havoid2 : ∀ ξ : ℂ, z₂ + ξ • (w - z₂) ∉ P := by
    intro ξ hmem
    let p : Fin m → ℂ := z₂ + ξ • (w - z₂)
    have hξ_ne : ξ ≠ 0 := by
      intro hξ0
      have : p = z₂ := by simp [p, hξ0]
      exact hz₂ (this ▸ hmem)
    have hp0 : p i₀ - z₂ i₀ = ξ * ((z₁ i₀ - z₂ i₀) + ζ) := by
      dsimp only [p, w]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv0]
      ring
    have hp1 : p i₁ - z₂ i₁ = ξ * ((z₁ i₁ - z₂ i₁) + ζ * α) := by
      dsimp only [p, w]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv1]
      ring
    by_cases hDp : D p = 0
    · have h0zero : p i₀ - z₂ i₀ = 0 := by
        by_contra h0ne
        have hα_eq : α = (p i₁ - z₂ i₁) / (p i₀ - z₂ i₀) := by
          have : p i₁ - z₂ i₁ = α * (p i₀ - z₂ i₀) := sub_eq_zero.mp hDp
          rw [this, mul_div_cancel_right₀ _ h0ne]
        apply hα
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hmem, hα_eq.symm⟩)
      rw [h0zero] at hp0
      have hfac : (z₁ i₀ - z₂ i₀) + ζ = 0 := (mul_eq_zero.mp hp0.symm).resolve_left hξ_ne
      have hζ_eq : ζ = z₂ i₀ - z₁ i₀ := by linear_combination hfac
      exact hζ (hζ_eq ▸ Finset.mem_insert_self _ _)
    · have hlin : ξ * (ζ * D p + C p) = 0 := by
        have hdet : (p i₁ - z₂ i₁) * (p i₀ - z₂ i₀) - (p i₀ - z₂ i₀) * (p i₁ - z₂ i₁) = 0 := by
          ring
        have hcalc : (p i₁ - z₂ i₁) * (ξ * ((z₁ i₀ - z₂ i₀) + ζ)) -
            (p i₀ - z₂ i₀) * (ξ * ((z₁ i₁ - z₂ i₁) + ζ * α)) = 0 := by
          rw [← hp0, ← hp1]; exact hdet
        linear_combination hcalc
      have hfac : ζ * D p + C p = 0 := (mul_eq_zero.mp hlin).resolve_left hξ_ne
      have hζ_eq : ζ = -(C p) / (D p) := by
        rw [eq_div_iff hDp]
        linear_combination hfac
      apply hζ
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, hmem, hζ_eq.symm⟩)
  have h1 := bounded_holomorphic_const_on_line hH hbdd havoid1 ζ
  have h2 := bounded_holomorphic_const_on_line hH hbdd havoid2 1
  have hw2 : z₂ + (1 : ℂ) • (w - z₂) = w := by simp
  rw [hw2] at h2
  exact h1.symm.trans h2

private lemma bounded_holomorphic_const {m : ℕ} [NeZero m] {P : Finset (Fin m → ℂ)}
    {H : BlowUp m P → ℂ} (hH : MDifferentiable 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ) H)
    (hbdd : Bornology.IsBounded (Set.range H)) :
    ∃ c : ℂ, ∀ x : BlowUp m P, H x = c := by
  obtain ⟨z₀, hz₀⟩ := Infinite.exists_notMem_finset P
  refine ⟨H ((outerChartHomeo m P).symm z₀), fun x => ?_⟩
  have houter : ∀ z : Fin m → ℂ, z ∉ P →
      H ((outerChartHomeo m P).symm z) = H ((outerChartHomeo m P).symm z₀) := by
    intro z hz
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
    by_cases hm1 : m = 1
    · exact bounded_holomorphic_const_on_outer_of_dim_one hm1 hH hbdd z z₀
    · exact bounded_holomorphic_const_on_outer_of_two_le (by omega) hH hbdd hz hz₀
  by_cases hxP : x.base ∉ P
  · have hleft : (outerChartHomeo m P).symm x.base = x := (outerChartHomeo m P).left_inv hxP
    rw [← hleft]
    exact houter x.base hxP
  · push Not at hxP
    let p : P := ⟨x.base, hxP⟩
    let i : Fin m := Classical.choose (Function.ne_iff.mp (x.dir p).rep_nonzero)
    have hi : (x.dir p).rep i ≠ 0 := Classical.choose_spec (Function.ne_iff.mp (x.dir p).rep_nonzero)
    let e := blowUpChartHomeo m P p i
    have hx_src : x ∈ e.source := by
      refine ⟨fun q hqp hEq => hqp (Subtype.ext hEq.symm), ?_⟩
      rw [← Projectivization.mk_rep (x.dir p)]
      dsimp [projCoordNonzero]
      simpa using hi
    let u : Fin m → ℂ := e x
    have hu_tgt : u ∈ e.target := e.map_source hx_src
    have hui : u i = 0 := by
      change Function.update (projRatio i (x.dir p)) i (x.base i - p.1 i) i = 0
      simp [p]
    let seq : ℕ → (Fin m → ℂ) := fun n => Function.update u i ((1 : ℂ) / ((n : ℂ) + 1))
    have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds u) := by
      rw [tendsto_pi_nhds]
      intro j
      by_cases hji : j = i
      · subst hji
        have hEq : (fun n : ℕ => seq n i) = fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) := by
          funext n; simp [seq]
        rw [hEq, hui]
        have hreal : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
        simpa [Function.comp_def] using hcomp
      · have hEq : (fun n : ℕ => seq n j) = fun _ => u j := by
          funext n; simp [seq, Function.update_of_ne hji]
        rw [hEq]
        exact tendsto_const_nhds
    have hcont_symm : ContinuousAt e.symm u :=
      e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds hu_tgt)
    have hcont_H : ContinuousAt (H ∘ e.symm) u :=
      (hH.continuous.continuousAt (x := e.symm u)).comp hcont_symm
    have htend1 : Filter.Tendsto (fun n => H (e.symm (seq n))) Filter.atTop (nhds (H x)) := by
      have hleft : e.symm u = x := e.left_inv hx_src
      have ht := hcont_H.tendsto.comp hseq_tend
      simpa [Function.comp_def, hleft] using ht
    have hev_tgt : ∀ᶠ n in Filter.atTop, seq n ∈ e.target :=
      hseq_tend.eventually (e.open_target.mem_nhds hu_tgt)
    have htend2 : Filter.Tendsto (fun n => H (e.symm (seq n))) Filter.atTop
        (nhds (H ((outerChartHomeo m P).symm z₀))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_tgt] with n hn
      have hne_p : chartProj p.1 i (seq n) ≠ p.1 := by
        intro hEq
        have hi_eq := congr_fun hEq i
        simp only [chartProj, dirVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Function.update_self, mul_one, seq] at hi_eq
        have hzero : (1 : ℂ) / ((n : ℂ) + 1) = 0 := by linear_combination hi_eq
        have hden : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
        exact one_ne_zero ((div_eq_zero_iff.mp hzero).resolve_right hden)
      have hnotP : (e.symm (seq n)).base ∉ P := by
        intro hmem
        let q : P := ⟨(e.symm (seq n)).base, hmem⟩
        by_cases hqp : q = p
        · exact hne_p (congr_arg Subtype.val hqp)
        · exact hn q hqp rfl
      have hleft : (outerChartHomeo m P).symm (e.symm (seq n)).base = e.symm (seq n) :=
        (outerChartHomeo m P).left_inv hnotP
      rw [← hleft]
      exact (houter _ hnotP).symm
    exact tendsto_nhds_unique htend1 htend2

private lemma no_holomorphic_surjection {m : ℕ} [NeZero m] {P : Finset (Fin m → ℂ)}
    {t : complexDisk (diskRadius P)} (ht : t.1 ≠ 0) :
    ¬ ∃ f : BlowUp m P → fiberOpen (familyOpen m P) t,
      MDifferentiable 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) f ∧
      Function.Surjective f := by
  rintro ⟨f, hf_diff, hf_surj⟩
  let H : BlowUp m P → ℂ := fun x => Complex.exp (t.1 * (f x).1.base 0)
  have hval_diff : MDifferentiable 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ)
      (Subtype.val : fiberOpen (familyOpen m P) t → BlowUp m P) :=
    (contMDiff_subtype_val (I := 𝓘(ℂ, Fin m → ℂ)) (n := 1)).mdifferentiable one_ne_zero
  have hscalar_diff : Differentiable ℂ (fun z : Fin m → ℂ => Complex.exp (t.1 * z 0)) :=
    Complex.differentiable_exp.comp ((differentiable_const t.1).mul (differentiable_apply 0))
  have hH_diff : MDifferentiable 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ) H := by
    have hcomp : MDifferentiable 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ)
        ((fun z : Fin m → ℂ => Complex.exp (t.1 * z 0)) ∘ blowUpProj ∘ Subtype.val ∘ f) :=
      hscalar_diff.mdifferentiable.comp
        (mdifferentiable_blowUpProj.comp (hval_diff.comp hf_diff))
    exact hcomp
  have hH_bdd : Bornology.IsBounded (Set.range H) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨Real.exp 1, ?_⟩
    rintro _ ⟨x, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, H, Complex.norm_exp]
    exact Real.exp_le_exp.mpr (le_of_lt (f x).2)
  obtain ⟨c, hc⟩ := bounded_holomorphic_const hH_diff hH_bdd
  let y₁ : BlowUp m P := (outerChartHomeo m P).symm 0
  have hy₁_mem : y₁ ∈ fiberOpen (familyOpen m P) t := by
    change (t.1 * y₁.base 0).re < 1
    have : y₁.base = 0 := rfl
    rw [this]; simp
  let w₂ : ℂ := -(starRingEnd ℂ t.1 / (Complex.normSq t.1 : ℂ))
  let y₂ : BlowUp m P := (outerChartHomeo m P).symm (Pi.single (0 : Fin m) w₂)
  have htw2 : t.1 * y₂.base 0 = -1 := by
    have hbase : y₂.base 0 = w₂ := by
      change (Pi.single (0 : Fin m) w₂ : Fin m → ℂ) 0 = w₂
      simp
    rw [hbase]
    have hns : (Complex.normSq t.1 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr ht).ne'
    have hmc : t.1 * starRingEnd ℂ t.1 = (Complex.normSq t.1 : ℂ) := Complex.mul_conj t.1
    dsimp only [w₂]
    calc t.1 * -(starRingEnd ℂ t.1 / (Complex.normSq t.1 : ℂ))
        = -(t.1 * starRingEnd ℂ t.1 / (Complex.normSq t.1 : ℂ)) := by ring
      _ = -((Complex.normSq t.1 : ℂ) / (Complex.normSq t.1 : ℂ)) := by rw [hmc]
      _ = -1 := by rw [div_self hns]
  have hy₂_mem : y₂ ∈ fiberOpen (familyOpen m P) t := by
    change (t.1 * y₂.base 0).re < 1
    rw [htw2]; norm_num
  obtain ⟨x₁, hx₁⟩ := hf_surj ⟨y₁, hy₁_mem⟩
  obtain ⟨x₂, hx₂⟩ := hf_surj ⟨y₂, hy₂_mem⟩
  have h1 : Real.exp 0 = ‖c‖ := by
    have hEq := congr_arg norm (hc x₁)
    simp only [H, hx₁, Complex.norm_exp] at hEq
    have : y₁.base = 0 := rfl
    simpa [this] using hEq
  have h2 : Real.exp (-1) = ‖c‖ := by
    have hEq := congr_arg norm (hc x₂)
    simp only [H, hx₂, Complex.norm_exp, htw2, Complex.neg_re, Complex.one_re] at hEq
    exact hEq
  have h01 : (0 : ℝ) = -1 := Real.exp_injective (h1.trans h2.symm)
  norm_num at h01

end MO217821Proof

open scoped Manifold ContDiff Topology
open OMA.S_mo_217821 MO217821Proof

theorem OMA.solution : type_of% @OMA.S_mo_217821.main := by
  intro m _ P
  refine ⟨t2Space_blowUp m P, diskRadius P, diskRadius_pos P, familyOpen m P, nbhdU m P,
    trivDiffeo m P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    let x₀ : BlowUp m P := (outerChartHomeo m P).symm 0
    have hmem : (x₀, t) ∈ familyOpen m P := by
      change (t.1 * x₀.base 0).re < 1
      have : x₀.base = 0 := rfl
      rw [this]; simp
    exact ⟨⟨(x₀, t), hmem⟩, rfl⟩
  · exact isSubmersion_familyProj m P
  · intro x
    change ((0 : ℂ) * x.base 0).re < 1
    simp
  · intro x hx
    exact norm_lt_boundM hx
  · intro x t
    change (phiToFun (x, t)).1.2 = t
    dsimp only [phiToFun]
    split_ifs <;> rfl
  · intro x
    change (phiToFun (x, ⟨0, by simpa [complexDisk] using diskRadius_pos P⟩)).1.1 = x
    dsimp only [phiToFun]
    split_ifs with hxP
    · rfl
    · have hpsi : PsiFun x.base 0 = x.base := PsiFun_eq_self (by norm_num)
      change (outerChartHomeo m P).symm (PsiFun x.base 0) = x
      rw [hpsi]
      exact (outerChartHomeo m P).left_inv hxP
  · intro x hxU t
    exact congr_arg Prod.fst (phiToFun_of_mem_nbhdU hxU t)
  · intro t ht
    exact no_holomorphic_surjection ht
