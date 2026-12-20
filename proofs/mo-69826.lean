import OMAStatements.S_mo_69826

/-!
Proof of non-existence of a second functionally independent real-analytic perturbative
first integral for Arnold's 1964 3-DOF autonomous diffusion Hamiltonian (MathOverflow 69826).

Method (Poincare-Kozlov-Melnikov):
1. Reduce eps < 0 to alpha = -eps > 0 with shift c = -2 via the canonical angle shift
   theta_2 -> theta_2 + pi.
2. Evaluate the exact separatrix Melnikov integral
   int_{-infty}^{infty} (2 / cosh(sqrt(alpha) t)^2) cos(omega t) dt > 0 by contour
   integration on [-R, R] x [0, pi].
3. Construct rotating pendulum orbits for E > 2 * alpha via the monotone time map tau
   and prove convergence of periodic Melnikov integrals to the separatrix integral along
   resonant sequences omega * T(E_k) = 2 * pi * (k + 1) as E_k -> 2 * alpha+.
4. At order mu^0, 2D Fourier analysis along rotating orbits shows F_0 depends only on
   (I_1, h_2, I_3) on U_+. At order mu^1, integrating along resonant periodic orbits and
   applying real-analytic continuation yields dF_0 = (dF_0 / dI_3) dH_0 globally.
5. Inductively subtract mu^n * phi_n(H) to show dF - (dF / dI_3) dH vanishes to infinite
   order at mu = 0, hence vanishes identically on (-mu_0, mu_0), and integrate along
   level-set curves of H to obtain F(x, mu) = Phi(H(x, mu), mu).
-/

open Real Complex MeasureTheory Filter Topology Set intervalIntegral
open OMA.S_mo_69826

namespace Mo69826Proof

private lemma isAnglePeriodic_apply {F : PhaseSpace → ℝ} (h : IsAnglePeriodic F)
    (I θ : Fin 3 → ℝ) (j : Fin 3) :
    F (I, θ + Pi.single j (2 * Real.pi)) = F (I, θ) := h (I, θ) j

/-! ### Section 1: Basic PhaseSpace Calculus, Hamiltonians, and `derivMu` -/

noncomputable def mkVec (a b c : ℝ) : Fin 3 → ℝ :=
  a • Pi.single (0 : Fin 3) (1 : ℝ) +
  b • Pi.single (1 : Fin 3) (1 : ℝ) +
  c • Pi.single (2 : Fin 3) (1 : ℝ)

@[simp] private lemma mkVec_0 (a b c : ℝ) : mkVec a b c 0 = a := by simp [mkVec]
@[simp] private lemma mkVec_1 (a b c : ℝ) : mkVec a b c 1 = b := by simp [mkVec]
@[simp] private lemma mkVec_2 (a b c : ℝ) : mkVec a b c 2 = c := by simp [mkVec]

private lemma mkVec_eta (v : Fin 3 → ℝ) : mkVec (v 0) (v 1) (v 2) = v := by
  ext j; fin_cases j <;> simp

private lemma basis_decomp (v : PhaseSpace) :
    v = ∑ j : Fin 3, v.1 j • (Pi.single j (1 : ℝ), (0 : Fin 3 → ℝ)) +
        ∑ j : Fin 3, v.2 j • ((0 : Fin 3 → ℝ), Pi.single j (1 : ℝ)) := by
  apply Prod.ext
  · ext k; simp [Fin.sum_univ_three]; fin_cases k <;> simp
  · ext k; simp [Fin.sum_univ_three]; fin_cases k <;> simp

private lemma clm_eq_sum (L : PhaseSpace →L[ℝ] ℝ) (v : PhaseSpace) :
    L v = ∑ j : Fin 3, v.1 j * L (Pi.single j 1, 0) +
          ∑ j : Fin 3, v.2 j * L (0, Pi.single j 1) := by
  conv_lhs => rw [basis_decomp v]
  rw [map_add, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul]

private lemma hasDerivAt_comp_phase {F : PhaseSpace → ℝ} {γ : ℝ → PhaseSpace} {γ' : PhaseSpace}
    {t : ℝ} (hF : DifferentiableAt ℝ F (γ t)) (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s => F (γ s))
      (∑ j : Fin 3, γ'.1 j * partialI j F (γ t) +
       ∑ j : Fin 3, γ'.2 j * partialTheta j F (γ t)) t := by
  have h := hF.hasFDerivAt.comp_hasDerivAt t hγ
  refine h.congr_deriv ?_
  exact clm_eq_sum (fderiv ℝ F (γ t)) γ'

private lemma hasDerivAt_mkVec {a b c : ℝ → ℝ} {a' b' c' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s => mkVec (a s) (b s) (c s)) (mkVec a' b' c') t := by
  unfold mkVec
  exact ((ha.smul_const (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ)).fun_add
    (hb.smul_const (Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ))).fun_add
    (hc.smul_const (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ))

private lemma analyticAt_mkVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : E → ℝ} {x : E}
    (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hc : AnalyticAt ℝ c x) :
    AnalyticAt ℝ (fun y => mkVec (a y) (b y) (c y)) x := by
  unfold mkVec
  have h0 : AnalyticAt ℝ (fun _ : E => (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ)) x := analyticAt_const
  have h1 : AnalyticAt ℝ (fun _ : E => (Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ)) x := analyticAt_const
  have h2 : AnalyticAt ℝ (fun _ : E => (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ)) x := analyticAt_const
  exact ((ha.smul h0).add (hb.smul h1)).add (hc.smul h2)

private lemma analyticAt_coordI (j : Fin 3) (x : PhaseSpace) :
    AnalyticAt ℝ (fun y : PhaseSpace => y.1 j) x :=
  ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))).analyticAt x

private lemma analyticAt_coordTheta (j : Fin 3) (x : PhaseSpace) :
    AnalyticAt ℝ (fun y : PhaseSpace => y.2 j) x :=
  ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))).analyticAt x

private lemma hasFDerivAt_coordI (j : Fin 3) (x : PhaseSpace) :
    HasFDerivAt (fun y : PhaseSpace => y.1 j)
      ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))) x :=
  ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))).hasFDerivAt

private lemma hasFDerivAt_coordTheta (j : Fin 3) (x : PhaseSpace) :
    HasFDerivAt (fun y : PhaseSpace => y.2 j)
      ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))) x :=
  ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))).hasFDerivAt

noncomputable def H0 (α : ℝ) (x : PhaseSpace) : ℝ :=
  x.1 2 + (x.1 0) ^ 2 / 2 + (x.1 1) ^ 2 / 2 + α * (1 - Real.cos (x.2 1))

noncomputable def H1 (α c : ℝ) (x : PhaseSpace) : ℝ :=
  α * (1 - Real.cos (x.2 1) + c) * (Real.sin (x.2 0) + Real.sin (x.2 2))

noncomputable def Hfam (α c μ : ℝ) (x : PhaseSpace) : ℝ :=
  H0 α x + μ * H1 α c x

private lemma analyticOnNhd_H0 (α : ℝ) : AnalyticOnNhd ℝ (H0 α) Set.univ := by
  intro x _
  unfold H0
  exact (((analyticAt_coordI 2 x).add (((analyticAt_coordI 0 x).pow 2).div analyticAt_const (by norm_num))).add
    (((analyticAt_coordI 1 x).pow 2).div analyticAt_const (by norm_num))).add
    (analyticAt_const.mul (analyticAt_const.sub (Real.analyticAt_cos.comp (analyticAt_coordTheta 1 x))))

private lemma analyticOnNhd_H1 (α c : ℝ) : AnalyticOnNhd ℝ (H1 α c) Set.univ := by
  intro x _
  unfold H1
  exact (analyticAt_const.mul ((analyticAt_const.sub (Real.analyticAt_cos.comp (analyticAt_coordTheta 1 x))).add
    analyticAt_const)).mul
    ((Real.analyticAt_sin.comp (analyticAt_coordTheta 0 x)).add
      (Real.analyticAt_sin.comp (analyticAt_coordTheta 2 x)))

private lemma analyticOnNhd_Hfam_joint (α c : ℝ) :
    AnalyticOnNhd ℝ (fun p : PhaseSpace × ℝ => Hfam α c p.2 p.1) Set.univ := by
  intro p _
  unfold Hfam
  have hfst : AnalyticAt ℝ (fun q : PhaseSpace × ℝ => q.1) p :=
    (ContinuousLinearMap.fst ℝ PhaseSpace ℝ).analyticAt p
  have hsnd : AnalyticAt ℝ (fun q : PhaseSpace × ℝ => q.2) p :=
    (ContinuousLinearMap.snd ℝ PhaseSpace ℝ).analyticAt p
  exact ((analyticOnNhd_H0 α p.1 (Set.mem_univ _)).comp hfst).add
    (hsnd.mul ((analyticOnNhd_H1 α c p.1 (Set.mem_univ _)).comp hfst))

private lemma analyticOnNhd_Hfam (α c μ : ℝ) : AnalyticOnNhd ℝ (Hfam α c μ) Set.univ :=
  fun x _ => (analyticOnNhd_H0 α x (Set.mem_univ _)).add
    (analyticAt_const.mul (analyticOnNhd_H1 α c x (Set.mem_univ _)))

private lemma partial_H0 (α : ℝ) (x : PhaseSpace) :
    partialI 0 (H0 α) x = x.1 0 ∧
    partialI 1 (H0 α) x = x.1 1 ∧
    partialI 2 (H0 α) x = 1 ∧
    partialTheta 0 (H0 α) x = 0 ∧
    partialTheta 1 (H0 α) x = α * Real.sin (x.2 1) ∧
    partialTheta 2 (H0 α) x = 0 := by
  have hi0 := hasFDerivAt_coordI 0 x
  have hi1 := hasFDerivAt_coordI 1 x
  have hi2 := hasFDerivAt_coordI 2 x
  have ht1 := hasFDerivAt_coordTheta 1 x
  have hsq0 : HasFDerivAt (fun y : PhaseSpace => (y.1 0) ^ 2 / 2)
      ((x.1 0) • ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)))) x := by
    have h1 := ((hi0.pow 2).mul_const (2 : ℝ)⁻¹)
    simp only [← div_eq_mul_inv] at h1
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => by simp; ring)
  have hsq1 : HasFDerivAt (fun y : PhaseSpace => (y.1 1) ^ 2 / 2)
      ((x.1 1) • ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)))) x := by
    have h1 := ((hi1.pow 2).mul_const (2 : ℝ)⁻¹)
    simp only [← div_eq_mul_inv] at h1
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => by simp; ring)
  have hcos : HasFDerivAt (fun y : PhaseSpace => α * (1 - Real.cos (y.2 1)))
      ((α * Real.sin (x.2 1)) • ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)))) x := by
    have h1 := (((Real.hasDerivAt_cos (x.2 1)).comp_hasFDerivAt x ht1).const_sub 1).const_mul α
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => by simp; ring)
  have hF : HasFDerivAt (H0 α) _ x := ((hi2.fun_add hsq0).fun_add hsq1).fun_add hcos
  have hfd := hF.fderiv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [partialI, partialTheta, hfd]

private lemma partial_H1 (α c : ℝ) (x : PhaseSpace) :
    partialI 0 (H1 α c) x = 0 ∧
    partialI 1 (H1 α c) x = 0 ∧
    partialI 2 (H1 α c) x = 0 ∧
    partialTheta 0 (H1 α c) x = α * (1 - Real.cos (x.2 1) + c) * Real.cos (x.2 0) ∧
    partialTheta 1 (H1 α c) x = α * Real.sin (x.2 1) * (Real.sin (x.2 0) + Real.sin (x.2 2)) ∧
    partialTheta 2 (H1 α c) x = α * (1 - Real.cos (x.2 1) + c) * Real.cos (x.2 2) := by
  have ht0 := hasFDerivAt_coordTheta 0 x
  have ht1 := hasFDerivAt_coordTheta 1 x
  have ht2 := hasFDerivAt_coordTheta 2 x
  have hA := ((((Real.hasDerivAt_cos (x.2 1)).comp_hasFDerivAt x ht1).const_sub 1).add_const c).const_mul α
  have hB := ((Real.hasDerivAt_sin (x.2 0)).comp_hasFDerivAt x ht0).fun_add
    ((Real.hasDerivAt_sin (x.2 2)).comp_hasFDerivAt x ht2)
  have hF : HasFDerivAt (H1 α c) _ x := hA.fun_mul hB
  have hfd := hF.fderiv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp [partialI, partialTheta, hfd]; try ring)

private lemma fderiv_Hfam (α c μ : ℝ) (x : PhaseSpace) :
    fderiv ℝ (Hfam α c μ) x = fderiv ℝ (H0 α) x + μ • fderiv ℝ (H1 α c) x := by
  have h0 := (analyticOnNhd_H0 α x (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have h1 := (analyticOnNhd_H1 α c x (Set.mem_univ _)).differentiableAt.hasFDerivAt
  exact (h0.fun_add (h1.const_mul μ)).fderiv

private lemma partialI_two_Hfam (α c μ : ℝ) (x : PhaseSpace) :
    partialI 2 (Hfam α c μ) x = 1 := by
  unfold partialI
  rw [fderiv_Hfam]
  have hp0 := (partial_H0 α x).2.2.1
  have hp1 := (partial_H1 α c x).2.2.1
  simp only [add_apply, smul_apply, smul_eq_mul]
  change partialI 2 (H0 α) x + μ * partialI 2 (H1 α c) x = 1
  rw [hp0, hp1]; ring

private lemma poissonBracket_H0 (α : ℝ) (F : PhaseSpace → ℝ) (x : PhaseSpace) :
    poissonBracket F (H0 α) x =
      x.1 0 * partialTheta 0 F x + x.1 1 * partialTheta 1 F x + partialTheta 2 F x -
      α * Real.sin (x.2 1) * partialI 1 F x := by
  unfold poissonBracket
  rw [Fin.sum_univ_three]
  obtain ⟨hI0, hI1, hI2, hT0, hT1, hT2⟩ := partial_H0 α x
  rw [hI0, hI1, hI2, hT0, hT1, hT2]
  ring

private lemma poissonBracket_H1 (α c : ℝ) (F : PhaseSpace → ℝ) (x : PhaseSpace) :
    poissonBracket F (H1 α c) x =
      -(partialI 0 F x * (α * (1 - Real.cos (x.2 1) + c) * Real.cos (x.2 0)) +
        partialI 1 F x * (α * Real.sin (x.2 1) * (Real.sin (x.2 0) + Real.sin (x.2 2))) +
        partialI 2 F x * (α * (1 - Real.cos (x.2 1) + c) * Real.cos (x.2 2))) := by
  unfold poissonBracket
  rw [Fin.sum_univ_three]
  obtain ⟨hI0, hI1, hI2, hT0, hT1, hT2⟩ := partial_H1 α c x
  rw [hI0, hI1, hI2, hT0, hT1, hT2]
  ring

private lemma poissonBracket_Hfam (α c μ : ℝ) (F : PhaseSpace → ℝ) (x : PhaseSpace) :
    poissonBracket F (Hfam α c μ) x =
      poissonBracket F (H0 α) x + μ * poissonBracket F (H1 α c) x := by
  have hfd := fderiv_Hfam α c μ x
  unfold poissonBracket partialI partialTheta
  simp only [hfd, add_apply, smul_apply, smul_eq_mul,
    Fin.sum_univ_three]
  ring

private lemma poissonBracket_comp_self {G : PhaseSpace → ℝ} {φ : ℝ → ℝ} {x : PhaseSpace}
    (hG : DifferentiableAt ℝ G x) (hφ : DifferentiableAt ℝ φ (G x)) :
    poissonBracket (fun y => φ (G y)) G x = 0 := by
  have hfd : fderiv ℝ (fun y => φ (G y)) x = (deriv φ (G x)) • fderiv ℝ G x :=
    (hφ.hasDerivAt.comp_hasFDerivAt x hG.hasFDerivAt).fderiv
  unfold poissonBracket partialI partialTheta
  simp only [hfd, smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

private lemma poissonBracket_sub_left {F₁ F₂ G : PhaseSpace → ℝ} {x : PhaseSpace}
    (h1 : DifferentiableAt ℝ F₁ x) (h2 : DifferentiableAt ℝ F₂ x) :
    poissonBracket (fun y => F₁ y - F₂ y) G x = poissonBracket F₁ G x - poissonBracket F₂ G x := by
  have hfd : fderiv ℝ (fun y => F₁ y - F₂ y) x = fderiv ℝ F₁ x - fderiv ℝ F₂ x :=
    (h1.hasFDerivAt.fun_sub h2.hasFDerivAt).fderiv
  unfold poissonBracket partialI partialTheta
  simp only [hfd, sub_apply, Fin.sum_univ_three]
  ring

private lemma poissonBracket_const_mul_left {F G : PhaseSpace → ℝ} {a : ℝ} {x : PhaseSpace}
    (hF : DifferentiableAt ℝ F x) :
    poissonBracket (fun y => a * F y) G x = a * poissonBracket F G x := by
  have hfd : fderiv ℝ (fun y => a * F y) x = a • fderiv ℝ F x :=
    (hF.hasFDerivAt.const_mul a).fderiv
  unfold poissonBracket partialI partialTheta
  simp only [hfd, smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

private lemma isAnglePeriodic_H1 (α c : ℝ) : IsAnglePeriodic (H1 α c) := by
  intro x j
  unfold H1
  fin_cases j <;> simp [Real.sin_add_two_pi, Real.cos_add_two_pi]

private lemma isAnglePeriodic_H0 (α : ℝ) : IsAnglePeriodic (H0 α) := by
  intro x j
  unfold H0
  fin_cases j <;> simp [Real.cos_add_two_pi]

private lemma isAnglePeriodic_Hfam (α c μ : ℝ) : IsAnglePeriodic (Hfam α c μ) := by
  intro x j
  unfold Hfam
  rw [isAnglePeriodic_H0 α x j, isAnglePeriodic_H1 α c x j]

noncomputable def derivMu (F : PhaseSpace × ℝ → ℝ) (p : PhaseSpace × ℝ) : ℝ :=
  fderiv ℝ F p (0, 1)

private lemma analyticOnNhd_derivMu {F : PhaseSpace × ℝ → ℝ} {s : Set (PhaseSpace × ℝ)}
    (hF : AnalyticOnNhd ℝ F s) : AnalyticOnNhd ℝ (derivMu F) s := by
  intro p hp
  unfold derivMu
  have hfd := (hF p hp).fderiv
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : PhaseSpace), (1 : ℝ))).analyticAt _).comp hfd

private lemma analyticOnNhd_derivMu_iterate {F : PhaseSpace × ℝ → ℝ} {s : Set (PhaseSpace × ℝ)}
    (hF : AnalyticOnNhd ℝ F s) (n : ℕ) : AnalyticOnNhd ℝ (derivMu^[n] F) s := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact analyticOnNhd_derivMu ih

private lemma fderiv_slice_x {F : PhaseSpace × ℝ → ℝ} {x : PhaseSpace} {μ : ℝ}
    (hF : DifferentiableAt ℝ F (x, μ)) (v : PhaseSpace) :
    fderiv ℝ (fun y => F (y, μ)) x v = fderiv ℝ F (x, μ) (v, 0) := by
  have h1 : HasFDerivAt (fun y : PhaseSpace => (y, μ))
      (ContinuousLinearMap.inl ℝ PhaseSpace ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const μ x)
  have h2 : HasFDerivAt (fun y => F (y, μ))
      ((fderiv ℝ F (x, μ)).comp (ContinuousLinearMap.inl ℝ PhaseSpace ℝ)) x :=
    hF.hasFDerivAt.comp x h1
  rw [h2.fderiv]
  rfl

private lemma hasDerivAt_slice_mu {F : PhaseSpace × ℝ → ℝ} {x : PhaseSpace} {μ : ℝ}
    (hF : DifferentiableAt ℝ F (x, μ)) :
    HasDerivAt (fun t : ℝ => F (x, t)) (derivMu F (x, μ)) μ := by
  have h1 : HasDerivAt (fun t : ℝ => (x, t)) ((0 : PhaseSpace), (1 : ℝ)) μ :=
    (hasDerivAt_const μ x).prodMk (hasDerivAt_id μ)
  exact hF.hasFDerivAt.comp_hasDerivAt μ h1

private lemma derivMu_iterate_eq_iteratedDeriv {F : PhaseSpace × ℝ → ℝ} {μ₀ : ℝ}
    (hF : AnalyticOnNhd ℝ F (Set.univ ×ˢ Set.Ioo (-μ₀) μ₀)) (n : ℕ) :
    ∀ x : PhaseSpace, ∀ μ ∈ Set.Ioo (-μ₀) μ₀,
      derivMu^[n] F (x, μ) = iteratedDeriv n (fun t => F (x, t)) μ := by
  induction n with
  | zero => intro x μ _; simp
  | succ n ih =>
    intro x μ hμ
    rw [Function.iterate_succ_apply', iteratedDeriv_succ]
    have hdiff := (analyticOnNhd_derivMu_iterate hF n (x, μ) ⟨Set.mem_univ _, hμ⟩).differentiableAt
    have hd := (hasDerivAt_slice_mu hdiff).deriv
    rw [← hd]
    have heq : (fun t => derivMu^[n] F (x, t)) =ᶠ[𝓝 μ]
        (fun t => iteratedDeriv n (fun s => F (x, s)) t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hμ] with t ht
      exact ih x t ht
    exact heq.deriv_eq

private lemma deriv_fderiv_slice_x {F : PhaseSpace × ℝ → ℝ} {μ₀ : ℝ}
    (hF : AnalyticOnNhd ℝ F (Set.univ ×ˢ Set.Ioo (-μ₀) μ₀))
    (x v : PhaseSpace) {μ : ℝ} (hμ : μ ∈ Set.Ioo (-μ₀) μ₀) :
    deriv (fun t => fderiv ℝ (fun y => F (y, t)) x v) μ =
      fderiv ℝ (fun y => derivMu F (y, μ)) x v := by
  have hopen : IsOpen (Set.univ ×ˢ Set.Ioo (-μ₀) μ₀) :=
    (isOpen_univ (X := PhaseSpace)).prod isOpen_Ioo
  have hmem : (x, μ) ∈ Set.univ ×ˢ Set.Ioo (-μ₀) μ₀ := ⟨Set.mem_univ _, hμ⟩
  have hF' : AnalyticOnNhd ℝ (fderiv ℝ F) (Set.univ ×ˢ Set.Ioo (-μ₀) μ₀) := hF.fderiv
  have hdiff' : DifferentiableAt ℝ (fderiv ℝ F) (x, μ) := (hF' (x, μ) hmem).differentiableAt
  have hsym : fderiv ℝ (fderiv ℝ F) (x, μ) ((0 : PhaseSpace), (1 : ℝ)) (v, 0) =
      fderiv ℝ (fderiv ℝ F) (x, μ) (v, 0) ((0 : PhaseSpace), (1 : ℝ)) := by
    refine second_derivative_symmetric_of_eventually (f := F) ?_ hdiff'.hasFDerivAt _ _
    filter_upwards [hopen.mem_nhds hmem] with q hq
    exact (hF q hq).differentiableAt.hasFDerivAt
  have heq : (fun t => fderiv ℝ (fun y => F (y, t)) x v) =ᶠ[𝓝 μ]
      (fun t => fderiv ℝ F (x, t) (v, 0)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hμ] with t ht
    exact fderiv_slice_x (hF (x, t) ⟨Set.mem_univ _, ht⟩).differentiableAt v
  rw [heq.deriv_eq]
  have hd1 : HasDerivAt (fun t => fderiv ℝ F (x, t) (v, 0))
      (fderiv ℝ (fderiv ℝ F) (x, μ) ((0 : PhaseSpace), (1 : ℝ)) (v, 0)) μ := by
    have hcurve : HasDerivAt (fun t : ℝ => (x, t)) ((0 : PhaseSpace), (1 : ℝ)) μ :=
      (hasDerivAt_const μ x).prodMk (hasDerivAt_id μ)
    have hc1 := hdiff'.hasFDerivAt.comp_hasDerivAt μ hcurve
    exact ((ContinuousLinearMap.apply ℝ ℝ (v, (0 : ℝ))).hasFDerivAt).comp_hasDerivAt μ hc1
  rw [hd1.deriv, hsym]
  have hd2 : HasFDerivAt (fun y : PhaseSpace => derivMu F (y, μ))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : PhaseSpace), (1 : ℝ))).comp
        ((fderiv ℝ (fderiv ℝ F) (x, μ)).comp (ContinuousLinearMap.inl ℝ PhaseSpace ℝ))) x := by
    have hslice : HasFDerivAt (fun y : PhaseSpace => (y, μ))
        (ContinuousLinearMap.inl ℝ PhaseSpace ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const μ x)
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : PhaseSpace), (1 : ℝ))).hasFDerivAt).comp x
      (hdiff'.hasFDerivAt.comp x hslice)
  rw [hd2.fderiv]
  rfl

private lemma iteratedDeriv_fderiv_slice_x {F : PhaseSpace × ℝ → ℝ} {μ₀ : ℝ}
    (hF : AnalyticOnNhd ℝ F (Set.univ ×ˢ Set.Ioo (-μ₀) μ₀)) (n : ℕ) (x v : PhaseSpace) :
    ∀ μ ∈ Set.Ioo (-μ₀) μ₀,
      iteratedDeriv n (fun t => fderiv ℝ (fun y => F (y, t)) x v) μ =
        fderiv ℝ (fun y => derivMu^[n] F (y, μ)) x v := by
  induction n with
  | zero => intro μ _; simp
  | succ n ih =>
    intro μ hμ
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have heq : (fun t => iteratedDeriv n (fun s => fderiv ℝ (fun y => F (y, s)) x v) t) =ᶠ[𝓝 μ]
        (fun t => fderiv ℝ (fun y => derivMu^[n] F (y, t)) x v) := by
      filter_upwards [isOpen_Ioo.mem_nhds hμ] with t ht
      exact ih t ht
    rw [heq.deriv_eq]
    exact deriv_fderiv_slice_x (analyticOnNhd_derivMu_iterate hF n) x v hμ

private lemma analyticOnNhd_slice_x {F : PhaseSpace × ℝ → ℝ} {μ₀ : ℝ}
    (hF : AnalyticOnNhd ℝ F (Set.univ ×ˢ Set.Ioo (-μ₀) μ₀)) {μ : ℝ} (hμ : μ ∈ Set.Ioo (-μ₀) μ₀) :
    AnalyticOnNhd ℝ (fun y => F (y, μ)) Set.univ := by
  intro y _
  have hslice : AnalyticAt ℝ (fun z : PhaseSpace => (z, μ)) y :=
    analyticAt_id.prod analyticAt_const
  exact (hF (y, μ) ⟨Set.mem_univ _, hμ⟩).comp (f := fun z : PhaseSpace => (z, μ)) hslice

private lemma analyticOnNhd_slice_mu {F : PhaseSpace × ℝ → ℝ} {μ₀ : ℝ}
    (hF : AnalyticOnNhd ℝ F (Set.univ ×ˢ Set.Ioo (-μ₀) μ₀)) (x : PhaseSpace) :
    AnalyticOnNhd ℝ (fun t => F (x, t)) (Set.Ioo (-μ₀) μ₀) := by
  intro μ hμ
  have hslice : AnalyticAt ℝ (fun t : ℝ => (x, t)) μ :=
    analyticAt_const.prod analyticAt_id
  exact (hF (x, μ) ⟨Set.mem_univ _, hμ⟩).comp (f := fun t : ℝ => (x, t)) hslice

private lemma analyticOnNhd_fderiv_slice_x_mu {F : PhaseSpace × ℝ → ℝ} {μ₀ : ℝ}
    (hF : AnalyticOnNhd ℝ F (Set.univ ×ˢ Set.Ioo (-μ₀) μ₀)) (x v : PhaseSpace) :
    AnalyticOnNhd ℝ (fun t => fderiv ℝ (fun y => F (y, t)) x v) (Set.Ioo (-μ₀) μ₀) := by
  intro μ hμ
  have heq : (fun t => fderiv ℝ (fun y => F (y, t)) x v) =ᶠ[𝓝 μ]
      (fun t => fderiv ℝ F (x, t) (v, 0)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hμ] with t ht
    exact fderiv_slice_x (hF (x, t) ⟨Set.mem_univ _, ht⟩).differentiableAt v
  refine AnalyticAt.congr ?_ heq.symm
  have hslice : AnalyticAt ℝ (fun t : ℝ => (x, t)) μ :=
    analyticAt_const.prod analyticAt_id
  exact ((ContinuousLinearMap.apply ℝ ℝ (v, (0 : ℝ))).analyticAt _).comp
    ((hF.fderiv (x, μ) ⟨Set.mem_univ _, hμ⟩).comp hslice)

private lemma isAnglePeriodic_derivMu_iterate {F : PhaseSpace × ℝ → ℝ} {μ₀ : ℝ}
    (hF : AnalyticOnNhd ℝ F (Set.univ ×ˢ Set.Ioo (-μ₀) μ₀))
    (hper : ∀ μ ∈ Set.Ioo (-μ₀) μ₀, IsAnglePeriodic (fun y => F (y, μ)))
    (n : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ioo (-μ₀) μ₀) :
    IsAnglePeriodic (fun y => derivMu^[n] F (y, μ)) := by
  intro x j
  dsimp only
  rw [derivMu_iterate_eq_iteratedDeriv hF n _ μ hμ,
    derivMu_iterate_eq_iteratedDeriv hF n _ μ hμ]
  refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
  filter_upwards [isOpen_Ioo.mem_nhds hμ] with t ht
  exact hper t ht x j

/-! ### Section 3: Exact evaluation of `∫ t : ℝ, cos (β * t) / (cosh t) ^ 2 > 0` -/

private lemma complex_cosh_re_im (z : ℂ) :
    (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im ∧
    (Complex.cosh z).im = Real.sinh z.re * Real.sin z.im := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hc : Complex.cosh z =
      ((Real.cosh z.re * Real.cos z.im : ℝ) : ℂ) +
      ((Real.sinh z.re * Real.sin z.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [hz]
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hc]
  constructor
  · rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]; ring
  · rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.I_re]; ring

private lemma tendsto_exp_sub_one_sub_div_sq :
    Tendsto (fun w : ℂ => (Complex.exp w - 1 - w) / w ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2 : ℂ)) := by
  have hbound : ∀ w : ℂ, ‖w‖ ≤ 1 →
      ‖Complex.exp w - (1 + w + w ^ 2 / 2)‖ ≤ ‖w‖ ^ 3 := by
    intro w hw
    have h := Complex.exp_bound (x := w) (n := 3) hw (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, div_one, zero_add, pow_one] at h
    calc ‖Complex.exp w - (1 + w + w ^ 2 / 2)‖
        ≤ ‖w‖ ^ 3 * (4 * (3⁻¹ * 6⁻¹)) := by
          have h1 : (1 + w + w ^ 2 / 2 : ℂ) = 1 + (w + w ^ 2 / 2) := by ring
          rw [h1]
          simpa [Nat.factorial, add_assoc] using h
      _ ≤ ‖w‖ ^ 3 * 1 := by gcongr; norm_num
      _ = ‖w‖ ^ 3 := mul_one _
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (lt_min one_pos hε))] with w hw0 hwb
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw0
  simp only [Metric.mem_ball, dist_zero_right] at hwb
  have hw1 : ‖w‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hwb (min_le_left _ _))
  have hwε : ‖w‖ < ε := lt_of_lt_of_le hwb (min_le_right _ _)
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
  rw [dist_eq_norm]
  have hsub : (Complex.exp w - 1 - w) / w ^ 2 - 1 / 2 =
      (Complex.exp w - (1 + w + w ^ 2 / 2)) / w ^ 2 := by
    field_simp [hw2]; ring
  rw [hsub, norm_div, norm_pow]
  have hpos : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw0) 2
  calc ‖Complex.exp w - (1 + w + w ^ 2 / 2)‖ / ‖w‖ ^ 2
      ≤ ‖w‖ ^ 3 / ‖w‖ ^ 2 := div_le_div_of_nonneg_right (hbound w hw1) hpos.le
    _ = ‖w‖ := by field_simp [norm_ne_zero_iff.mpr hw0]
    _ < ε := hwε

private lemma tendsto_sinh_div :
    Tendsto (fun w : ℂ => Complex.sinh w / w) (𝓝[≠] 0) (𝓝 (1 : ℂ)) := by
  have hd : HasDerivAt Complex.sinh 1 0 := by simpa using Complex.hasDerivAt_sinh 0
  have ht := hd.tendsto_slope_zero
  simpa [smul_eq_mul, div_eq_inv_mul] using ht

private lemma tendsto_sinh_sub_div_cube :
    Tendsto (fun w : ℂ => (Complex.sinh w - w) / w ^ 3) (𝓝[≠] 0) (𝓝 (1 / 6 : ℂ)) := by
  have hbound : ∀ w : ℂ, ‖w‖ ≤ 1 →
      ‖Complex.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)‖ ≤ ‖w‖ ^ 4 / 12 := by
    intro w hw
    have h := Complex.exp_bound (x := w) (n := 4) hw (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, div_one, zero_add, pow_one] at h
    calc ‖Complex.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)‖
        ≤ ‖w‖ ^ 4 * (5 * (4⁻¹ * 24⁻¹)) := by
          have h1 : (1 + w + w ^ 2 / 2 + w ^ 3 / 6 : ℂ) =
              1 + (w + (w ^ 2 / 2 + w ^ 3 / 6)) := by ring
          rw [h1]
          simpa [Nat.factorial, add_assoc] using h
      _ ≤ ‖w‖ ^ 4 * (1 / 12) := by gcongr; norm_num
      _ = ‖w‖ ^ 4 / 12 := by ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (lt_min one_pos hε))] with w hw0 hwb
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw0
  simp only [Metric.mem_ball, dist_zero_right] at hwb
  have hw1 : ‖w‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hwb (min_le_left _ _))
  have hwε : ‖w‖ < ε := lt_of_lt_of_le hwb (min_le_right _ _)
  have hw3 : w ^ 3 ≠ 0 := pow_ne_zero 3 hw0
  rw [dist_eq_norm]
  have hsub : (Complex.sinh w - w) / w ^ 3 - 1 / 6 =
      ((Complex.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)) -
       (Complex.exp (-w) - (1 + (-w) + (-w) ^ 2 / 2 + (-w) ^ 3 / 6))) / (2 * w ^ 3) := by
    rw [Complex.sinh]
    field_simp [hw3]; ring
  rw [hsub, norm_div]
  have hnw : ‖-w‖ ≤ 1 := by simpa using hw1
  have hnum : ‖(Complex.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)) -
      (Complex.exp (-w) - (1 + (-w) + (-w) ^ 2 / 2 + (-w) ^ 3 / 6))‖ ≤ ‖w‖ ^ 4 / 6 := by
    calc _ ≤ ‖Complex.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)‖ +
          ‖Complex.exp (-w) - (1 + (-w) + (-w) ^ 2 / 2 + (-w) ^ 3 / 6)‖ := norm_sub_le _ _
      _ ≤ ‖w‖ ^ 4 / 12 + ‖-w‖ ^ 4 / 12 := add_le_add (hbound w hw1) (hbound (-w) hnw)
      _ = ‖w‖ ^ 4 / 6 := by simp; ring
  have hden : ‖(2 : ℂ) * w ^ 3‖ = 2 * ‖w‖ ^ 3 := by
    rw [norm_mul, norm_pow]; norm_num
  rw [hden]
  have hpos : 0 < 2 * ‖w‖ ^ 3 := by positivity
  calc _ ≤ (‖w‖ ^ 4 / 6) / (2 * ‖w‖ ^ 3) := div_le_div_of_nonneg_right hnum hpos.le
    _ = ‖w‖ / 12 := by field_simp [norm_ne_zero_iff.mpr hw0]; ring
    _ ≤ ‖w‖ := by linarith [norm_nonneg w]
    _ < ε := hwε

private lemma cosh_ne_zero_of_im_mem {z : ℂ} (h0 : 0 ≤ z.im) (hpi : z.im ≤ Real.pi)
    (hne : z ≠ Complex.I * (Real.pi / 2)) : Complex.cosh z ≠ 0 := by
  intro hc
  have ⟨hre_eq, him_eq⟩ := complex_cosh_re_im z
  have hre : Real.cosh z.re * Real.cos z.im = 0 := by rw [← hre_eq, hc, Complex.zero_re]
  have him : Real.sinh z.re * Real.sin z.im = 0 := by rw [← him_eq, hc, Complex.zero_im]
  have hcos : Real.cos z.im = 0 := by
    rcases mul_eq_zero.mp hre with h | h
    · exact absurd h (ne_of_gt (Real.cosh_pos z.re))
    · exact h
  have hy : z.im = Real.pi / 2 := by
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
    have hk0 : k = 0 := by
      have hlo : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
      have hhi : (k : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
      have h1' : (-1 : ℤ) < k := by exact_mod_cast hlo
      have h2' : k < (1 : ℤ) := by exact_mod_cast hhi
      omega
    subst hk0; linarith
  have hsin : Real.sin z.im = 1 := by rw [hy, Real.sin_pi_div_two]
  have hsinh : Real.sinh z.re = 0 := by rw [hsin, mul_one] at him; exact him
  have hx : z.re = 0 := Real.sinh_eq_zero.mp hsinh
  apply hne
  apply Complex.ext <;> simp [hx, hy]

private lemma norm_cosh_ge_sinh_re (z : ℂ) : |Real.sinh z.re| ≤ ‖Complex.cosh z‖ := by
  have ⟨hre_eq, him_eq⟩ := complex_cosh_re_im z
  have h1 : ‖Complex.cosh z‖ ^ 2 = Real.cosh z.re ^ 2 * Real.cos z.im ^ 2 +
      Real.sinh z.re ^ 2 * Real.sin z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre_eq, him_eq]; ring
  have h2 : Real.sinh z.re ^ 2 ≤ ‖Complex.cosh z‖ ^ 2 := by
    rw [h1]
    have hc : Real.sinh z.re ^ 2 ≤ Real.cosh z.re ^ 2 := by
      have := Real.cosh_sq_sub_sinh_sq z.re; nlinarith
    have hsc : Real.cos z.im ^ 2 + Real.sin z.im ^ 2 = 1 := Real.cos_sq_add_sin_sq z.im
    nlinarith [sq_nonneg (Real.cos z.im)]
  have h3 := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at h3

private lemma integrable_exp_neg_mul_abs_real (a : ℝ) (ha : 0 < a) :
    Integrable (fun t : ℝ => Real.exp (-a * |t|)) volume := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-a * |t|)) (Set.Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0).congr_fun ?_ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [abs_of_pos (Set.mem_Ioi.mp ht)]
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-a * |t|)) (Set.Iic 0) volume := by
    refine (integrableOn_exp_mul_Iic ha 0).congr_fun ?_ measurableSet_Iic
    intro t ht
    dsimp only
    rw [abs_of_nonpos (Set.mem_Iic.mp ht)]; ring_nf
  have hu : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
  rw [← integrableOn_univ, ← hu]
  exact h2.union h1

private lemma integral_cos_div_cosh_sq_eq (β : ℝ) (hβ : 0 < β) :
    ∫ t : ℝ, Real.cos (β * t) / (Real.cosh t) ^ 2 =
      2 * Real.pi * β * Real.exp (-(Real.pi * β / 2)) / (1 - Real.exp (-(Real.pi * β))) := by
  set z₀ : ℂ := Complex.I * (Real.pi / 2)
  set c₀ : ℂ := Complex.exp (-(Real.pi * β / 2 : ℂ))
  set f : ℂ → ℂ := fun z => Complex.exp (Complex.I * β * z) / (Complex.cosh z) ^ 2
  set p : ℂ → ℂ := fun z => c₀ * (1 / (z - z₀) ^ 2 + (Complex.I * β) / (z - z₀))
  set h : ℂ → ℂ := fun z =>
    if z = z₀ then c₀ * ((1 / 3 : ℂ) + (β : ℂ) ^ 2 / 2) else f z + p z
  have hh_cont_z0 : ContinuousAt h z₀ := by
    rw [continuousAt_iff_punctured_nhds,
      show h z₀ = c₀ * ((1 / 3 : ℂ) + (β : ℂ) ^ 2 / 2) by simp [h]]
    have hcomp : Tendsto (fun w : ℂ => h (z₀ + w)) (𝓝[≠] 0)
        (𝓝 (c₀ * ((1 / 3 : ℂ) + (β : ℂ) ^ 2 / 2))) := by
      have hsinh_ne : ∀ᶠ w : ℂ in 𝓝[≠] 0, Complex.sinh w ≠ 0 := by
        have ht := tendsto_sinh_div.eventually (isOpen_ne.mem_nhds one_ne_zero)
        filter_upwards [self_mem_nhdsWithin, ht] with w hw0 hdiv
        intro hs; simp [hs] at hdiv
      have heq : (fun w : ℂ => h (z₀ + w)) =ᶠ[𝓝[≠] 0]
          (fun w : ℂ => c₀ * (
            (1 + Complex.I * β * w) * ((Complex.sinh w - w) / w ^ 3) * ((Complex.sinh w / w) + 1) /
              (Complex.sinh w / w) ^ 2 -
            ((Complex.exp (Complex.I * β * w) - 1 - Complex.I * β * w) / (Complex.I * β * w) ^ 2) *
              (Complex.I * β) ^ 2 / (Complex.sinh w / w) ^ 2)) := by
        filter_upwards [self_mem_nhdsWithin, hsinh_ne] with w hw0 hsw
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw0
        have hz_ne : z₀ + w ≠ z₀ := by simpa using hw0
        simp only [h, hz_ne, ↓reduceIte, f, p, add_sub_cancel_left]
        have hcosh : Complex.cosh (z₀ + w) = Complex.I * Complex.sinh w := by
          rw [Complex.cosh_add]
          have hz0_eq : z₀ = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
            simp only [z₀]; push_cast; ring
          have h1 : Complex.cosh z₀ = 0 := by
            rw [hz0_eq, Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two]
            simp
          have h2 : Complex.sinh z₀ = Complex.I := by
            rw [hz0_eq, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_two]
            simp
          rw [h1, h2]; ring
        have hexp : Complex.exp (Complex.I * β * (z₀ + w)) =
            c₀ * Complex.exp (Complex.I * β * w) := by
          rw [mul_add, Complex.exp_add]
          congr 1; simp only [c₀, z₀]; congr 1
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination (β : ℂ) * (Real.pi / 2 : ℂ) * hI2
        rw [hcosh, hexp]
        have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
        have hIβ : (Complex.I * (β : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero hβc
        have hsw_div : Complex.sinh w / w ≠ 0 := div_ne_zero hsw hw0
        field_simp [hw0, hsw, hIβ, hsw_div, hβc, Complex.I_ne_zero]
        ring_nf; rw [Complex.I_sq]; ring
      refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm heq) ?_
      have h1 : Tendsto (fun w : ℂ => 1 + Complex.I * β * w) (𝓝[≠] 0) (𝓝 1) := by
        have hc : Continuous (fun w : ℂ => 1 + Complex.I * β * w) :=
          continuous_const.add (continuous_const.mul continuous_id)
        simpa using (hc.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
      have h2 := tendsto_sinh_sub_div_cube
      have h3 := tendsto_sinh_div
      have h4 : Tendsto (fun w : ℂ =>
          (Complex.exp (Complex.I * β * w) - 1 - Complex.I * β * w) / (Complex.I * β * w) ^ 2)
          (𝓝[≠] 0) (𝓝 (1 / 2 : ℂ)) := by
        have hmap : Tendsto (fun w : ℂ => Complex.I * (β : ℂ) * w) (𝓝[≠] 0) (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hc : Continuous (fun w : ℂ => Complex.I * (β : ℂ) * w) :=
              continuous_const.mul continuous_id
            simpa using (hc.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with w hw
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw ⊢
            exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hβ.ne')) hw
        exact tendsto_exp_sub_one_sub_div_sq.comp hmap
      have hlim := (((h1.mul h2).mul (h3.add (tendsto_const_nhds (x := (1 : ℂ))))).div
        (h3.pow 2) (by norm_num)).sub
        ((h4.mul (tendsto_const_nhds (x := (Complex.I * (β : ℂ)) ^ 2))).div
          (h3.pow 2) (by norm_num))
      have hlim2 := hlim.const_mul c₀
      simp only [Pi.div_apply] at hlim2
      have hval : c₀ * (1 * (1 / 6) * (1 + 1) / 1 ^ 2 - 1 / 2 * (Complex.I * (β : ℂ)) ^ 2 / 1 ^ 2) =
          c₀ * ((1 / 3 : ℂ) + (β : ℂ) ^ 2 / 2) := by
        ring_nf; rw [Complex.I_sq]; ring
      rwa [hval] at hlim2
    have hshift : Tendsto (fun z : ℂ => z - z₀) (𝓝[≠] z₀) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun z : ℂ => z - z₀) := continuous_id.sub continuous_const
        simpa using (hc.continuousAt (x := z₀)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
        exact sub_ne_zero.mpr hz
    have hcomp2 := hcomp.comp hshift
    have hfun : (fun w => h (z₀ + w)) ∘ (fun z => z - z₀) = h := by
      ext z; simp
    rwa [hfun] at hcomp2
  have hh_diff : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ Real.pi → z ≠ z₀ → DifferentiableAt ℂ h z := by
    intro z h0 hpi hne
    have hopen : ∀ᶠ w in 𝓝 z, h w = f w + p w := by
      filter_upwards [isOpen_ne.mem_nhds hne] with w hw
      simp [h, hw]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hopen
    have hcosh : Complex.cosh z ≠ 0 := cosh_ne_zero_of_im_mem h0 hpi hne
    have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hne
    have hf : DifferentiableAt ℂ f z :=
      ((Complex.differentiableAt_exp.comp z
        (differentiableAt_const _ |>.mul differentiableAt_id)).div
        ((Complex.differentiableAt_cosh).pow 2) (pow_ne_zero 2 hcosh))
    have hp : DifferentiableAt ℂ p z := by
      refine DifferentiableAt.const_mul ?_ c₀
      refine DifferentiableAt.add ?_ ?_
      · exact (differentiableAt_const _).div ((differentiableAt_id.sub_const _).pow 2)
          (pow_ne_zero 2 hsub)
      · exact (differentiableAt_const _).div (differentiableAt_id.sub_const _) hsub
    exact hf.add hp
  have hcauchy : ∀ R : ℝ, 0 < R →
      (∫ x : ℝ in (-R)..R, h x) - (∫ x : ℝ in (-R)..R, h (x + Real.pi * Complex.I)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi, h (R + y * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi, h (-R + y * Complex.I)) = 0 := by
    intro R hR
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      h (-R : ℂ) (R + Real.pi * Complex.I) {z₀} (Set.countable_singleton z₀)
      (by
        intro z hz
        have hzim : z.im ∈ Set.Icc (0 : ℝ) Real.pi := by
          have h2 := hz.2
          simp only [Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.add_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
            Set.uIcc_of_le Real.pi_pos.le] at h2
          exact h2
        by_cases hzz : z = z₀
        · subst hzz; exact hh_cont_z0.continuousWithinAt
        · exact (hh_diff z hzim.1 hzim.2 hzz).continuousAt.continuousWithinAt)
      (by
        intro z hz
        have hzim : z.im ∈ Set.Ioo (0 : ℝ) Real.pi := by
          have h2 := hz.1.2
          simp only [Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.add_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
            min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at h2
          exact h2
        have hne : z ≠ z₀ := hz.2
        exact hh_diff z hzim.1.le hzim.2.le hne)
    simpa [smul_eq_mul] using hrect
  have hf_int : Integrable (fun t : ℝ => f t) volume := by
    have hdom : Integrable (fun t : ℝ => (4 : ℝ) * Real.exp (-2 * |t|)) volume :=
      (integrable_exp_neg_mul_abs_real 2 (by norm_num)).const_mul 4
    refine hdom.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      have hne : ∀ t : ℝ, (Complex.cosh (t : ℂ)) ^ 2 ≠ 0 := fun t => by
        rw [← Complex.ofReal_cosh, ← Complex.ofReal_pow]
        exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (Real.cosh_pos t).ne')
      exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).div
        ((Complex.continuous_cosh.comp Complex.continuous_ofReal).pow 2) hne
    · filter_upwards with t
      simp only [f, norm_div, norm_pow]
      have h1 : ‖Complex.exp (Complex.I * ↑β * ↑t)‖ = 1 := by
        rw [Complex.norm_exp]
        have : (Complex.I * ↑β * ↑t).re = 0 := by simp
        rw [this, Real.exp_zero]
      have h2 : ‖Complex.cosh (t : ℂ)‖ = Real.cosh t := by
        rw [← Complex.ofReal_cosh, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos t).le]
      rw [h1, h2]
      have hcosh_ge : Real.exp |t| / 2 ≤ Real.cosh t := by
        rw [Real.cosh_eq]
        cases le_or_gt 0 t with
        | inl ht => rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-t)]
        | inr ht => rw [abs_of_neg ht]; linarith [Real.exp_pos t]
      have hpos1 : 0 < Real.exp |t| / 2 := by positivity
      have hsq : (Real.exp |t| / 2) ^ 2 ≤ (Real.cosh t) ^ 2 :=
        pow_le_pow_left₀ hpos1.le hcosh_ge 2
      calc 1 / (Real.cosh t) ^ 2
          ≤ 1 / (Real.exp |t| / 2) ^ 2 := one_div_le_one_div_of_le (pow_pos hpos1 2) hsq
        _ = 4 * Real.exp (-2 * |t|) := by
            have hex : Real.exp (-2 * |t|) = (Real.exp |t| ^ 2)⁻¹ := by
              rw [show (-2 : ℝ) * |t| = -(2 * |t|) by ring, Real.exp_neg,
                show (2 : ℝ) * |t| = ((2 : ℕ) : ℝ) * |t| by norm_num, Real.exp_nat_mul]
            rw [hex, div_pow, one_div_div]; ring
  have hf_top : ∀ x : ℝ, f (x + Real.pi * Complex.I) =
      Complex.exp (-(Real.pi * β : ℂ)) * f x := by
    intro x
    simp only [f]
    have hcosh : Complex.cosh (x + Real.pi * Complex.I) = -Complex.cosh x := by
      rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
      simp
    have hexp : Complex.exp (Complex.I * β * (x + Real.pi * Complex.I)) =
        Complex.exp (-(Real.pi * β : ℂ)) * Complex.exp (Complex.I * β * x) := by
      rw [← Complex.exp_add]
      congr 1
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (β : ℂ) * (Real.pi : ℂ) * hI2
    rw [hcosh, neg_sq, hexp, mul_div_assoc]
  have hne_bot : ∀ x : ℝ, (x : ℂ) - z₀ ≠ 0 := fun x heq => by
    have := congr_arg Complex.im heq; simp [z₀] at this
  have hne_top : ∀ x : ℝ, (x : ℂ) + z₀ ≠ 0 := fun x heq => by
    have := congr_arg Complex.im heq; simp [z₀] at this
  have hne_top' : ∀ x : ℝ, (x : ℂ) + Real.pi * Complex.I - z₀ ≠ 0 := fun x heq => by
    have hrew : (x : ℂ) + Real.pi * Complex.I - z₀ = (x : ℂ) + z₀ := by simp only [z₀]; ring
    rw [hrew] at heq; exact hne_top x heq
  have hp_bt : Tendsto (fun R : ℝ =>
      (∫ x : ℝ in (-R)..R, p x) - (∫ x : ℝ in (-R)..R, p (x + Real.pi * Complex.I)))
      atTop (𝓝 (c₀ * (Complex.I * β) * (2 * Real.pi * Complex.I))) := by
    have h1 : ∀ R : ℝ, (∫ x : ℝ in (-R)..R, (1 : ℂ) / ((x : ℂ) - z₀) ^ 2) =
        -(1 / ((R : ℂ) - z₀)) + 1 / ((-R : ℂ) - z₀) := by
      intro R
      have hd : ∀ x ∈ Set.uIcc (-R) R,
          HasDerivAt (fun t : ℝ => -(((t : ℂ) - z₀)⁻¹)) (1 / ((x : ℂ) - z₀) ^ 2) x := by
        intro x _
        have h1' : HasDerivAt (fun t : ℝ => (t : ℂ) - z₀) 1 x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const z₀
        exact (h1'.inv (hne_bot x)).neg.congr_deriv (by rw [neg_div, neg_neg, one_div])
      have hcont : Continuous (fun t : ℝ => (1 : ℂ) / ((t : ℂ) - z₀) ^ 2) :=
        continuous_const.div ((Complex.continuous_ofReal.sub continuous_const).pow 2)
          (fun x => pow_ne_zero 2 (hne_bot x))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
      simp [one_div, sub_neg_eq_add]
    have h2 : ∀ R : ℝ, (∫ x : ℝ in (-R)..R, (1 : ℂ) / ((x : ℂ) + Real.pi * Complex.I - z₀) ^ 2) =
        -(1 / ((R : ℂ) + z₀)) + 1 / ((-R : ℂ) + z₀) := by
      intro R
      have hrew : ∀ t : ℝ, (t : ℂ) + Real.pi * Complex.I - z₀ = (t : ℂ) + z₀ := fun t => by
        simp only [z₀]; ring
      simp_rw [hrew]
      have hd : ∀ x ∈ Set.uIcc (-R) R,
          HasDerivAt (fun t : ℝ => -(((t : ℂ) + z₀)⁻¹)) (1 / ((x : ℂ) + z₀) ^ 2) x := by
        intro x _
        have h1' : HasDerivAt (fun t : ℝ => (t : ℂ) + z₀) 1 x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const z₀
        exact (h1'.inv (hne_top x)).neg.congr_deriv (by rw [neg_div, neg_neg, one_div])
      have hcont : Continuous (fun t : ℝ => (1 : ℂ) / ((t : ℂ) + z₀) ^ 2) :=
        continuous_const.div ((Complex.continuous_ofReal.add continuous_const).pow 2)
          (fun x => pow_ne_zero 2 (hne_top x))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
      simp [one_div, sub_neg_eq_add]
    have h3 : ∀ R : ℝ,
        (∫ x : ℝ in (-R)..R, (1 : ℂ) / ((x : ℂ) - z₀)) -
        (∫ x : ℝ in (-R)..R, (1 : ℂ) / ((x : ℂ) + Real.pi * Complex.I - z₀)) =
        Complex.I * (((2 * Real.arctan (2 * R / Real.pi) : ℝ) : ℂ) * 2) := by
      intro R
      have hcont1 : Continuous (fun x : ℝ => (1 : ℂ) / ((x : ℂ) - z₀)) :=
        continuous_const.div (Complex.continuous_ofReal.sub continuous_const) hne_bot
      have hcont2 : Continuous (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + Real.pi * Complex.I - z₀)) :=
        continuous_const.div ((Complex.continuous_ofReal.add continuous_const).sub continuous_const)
          hne_top'
      rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
      have hdiff : ∀ x : ℝ, (1 : ℂ) / ((x : ℂ) - z₀) - (1 : ℂ) / ((x : ℂ) + Real.pi * Complex.I - z₀) =
          Complex.I * (((Real.pi / (x ^ 2 + (Real.pi / 2) ^ 2) : ℝ) : ℂ)) := by
        intro x
        have hrew : (x : ℂ) + Real.pi * Complex.I - z₀ = (x : ℂ) + z₀ := by simp only [z₀]; ring
        rw [hrew]
        have hprod : ((x : ℂ) - z₀) * ((x : ℂ) + z₀) = (x : ℂ) ^ 2 + (Real.pi / 2 : ℂ) ^ 2 := by
          simp only [z₀]
          linear_combination -((Real.pi / 2 : ℂ) ^ 2) * Complex.I_sq
        push_cast
        rw [div_sub_div _ _ (hne_bot x) (hne_top x), hprod]
        have hnum : (1 : ℂ) * ((x : ℂ) + z₀) - ((x : ℂ) - z₀) * 1 = Complex.I * Real.pi := by
          simp only [z₀]; ring
        rw [hnum, mul_div_assoc]
      simp_rw [hdiff, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      congr 1
      have hreal : ∫ x : ℝ in (-R)..R, Real.pi / (x ^ 2 + (Real.pi / 2) ^ 2) =
          4 * Real.arctan (2 * R / Real.pi) := by
        have hd : ∀ x ∈ Set.uIcc (-R) R,
            HasDerivAt (fun t : ℝ => 2 * Real.arctan (2 * t / Real.pi))
              (Real.pi / (x ^ 2 + (Real.pi / 2) ^ 2)) x := by
          intro x _
          have hlin : HasDerivAt (fun t : ℝ => 2 * t / Real.pi) (2 / Real.pi) x := by
            simpa using ((hasDerivAt_id x).const_mul 2).div_const Real.pi
          have ha := ((Real.hasDerivAt_arctan (2 * x / Real.pi)).comp x hlin).const_mul 2
          refine ha.congr_deriv ?_
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          have hden : x ^ 2 + (Real.pi / 2) ^ 2 ≠ 0 := by positivity
          have hden2 : 1 + (2 * x / Real.pi) ^ 2 ≠ 0 := by positivity
          have hkey : (1 + (2 * x / Real.pi) ^ 2) * (Real.pi / 2) ^ 2 = x ^ 2 + (Real.pi / 2) ^ 2 := by
            field_simp [hpi]; ring
          rw [eq_div_iff hden, ← hkey]
          field_simp [hpi, hden2]
        have hcont : Continuous (fun x : ℝ => Real.pi / (x ^ 2 + (Real.pi / 2) ^ 2)) :=
          continuous_const.div (continuous_pow 2 |>.add continuous_const) (fun x => by positivity)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
        have : 2 * (-R) / Real.pi = -(2 * R / Real.pi) := by ring
        rw [this, Real.arctan_neg]; ring
      rw [hreal]; push_cast; ring
    have hp_eq : ∀ R : ℝ,
        (∫ x : ℝ in (-R)..R, p x) - (∫ x : ℝ in (-R)..R, p (x + Real.pi * Complex.I)) =
        c₀ * ((-(1 / ((R : ℂ) - z₀)) + 1 / ((-R : ℂ) - z₀)) -
              (-(1 / ((R : ℂ) + z₀)) + 1 / ((-R : ℂ) + z₀))) +
        c₀ * (Complex.I * β) * (Complex.I * (((2 * Real.arctan (2 * R / Real.pi) : ℝ) : ℂ) * 2)) := by
      intro R
      have hc1 : Continuous (fun x : ℝ => (1 : ℂ) / ((x : ℂ) - z₀) ^ 2) :=
        continuous_const.div ((Complex.continuous_ofReal.sub continuous_const).pow 2)
          (fun x => pow_ne_zero 2 (hne_bot x))
      have hc2 : Continuous (fun x : ℝ => (Complex.I * β) / ((x : ℂ) - z₀)) :=
        continuous_const.div (Complex.continuous_ofReal.sub continuous_const) hne_bot
      have hc3 : Continuous (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + Real.pi * Complex.I - z₀) ^ 2) :=
        continuous_const.div (((Complex.continuous_ofReal.add continuous_const).sub continuous_const).pow 2)
          (fun x => pow_ne_zero 2 (hne_top' x))
      have hc4 : Continuous (fun x : ℝ => (Complex.I * β) / ((x : ℂ) + Real.pi * Complex.I - z₀)) :=
        continuous_const.div ((Complex.continuous_ofReal.add continuous_const).sub continuous_const)
          hne_top'
      simp only [p]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_add (hc3.intervalIntegrable _ _) (hc4.intervalIntegrable _ _)]
      have hdiv1 : (∫ x : ℝ in (-R)..R, (Complex.I * β) / ((x : ℂ) - z₀)) =
          (Complex.I * β) * ∫ x : ℝ in (-R)..R, (1 : ℂ) / ((x : ℂ) - z₀) := by
        rw [show (fun x : ℝ => (Complex.I * (β : ℂ)) / ((x : ℂ) - z₀)) =
            (fun x : ℝ => (Complex.I * (β : ℂ)) * ((1 : ℂ) / ((x : ℂ) - z₀))) by ext x; ring,
          intervalIntegral.integral_const_mul]
      have hdiv2 : (∫ x : ℝ in (-R)..R, (Complex.I * β) / ((x : ℂ) + Real.pi * Complex.I - z₀)) =
          (Complex.I * β) * ∫ x : ℝ in (-R)..R, (1 : ℂ) / ((x : ℂ) + Real.pi * Complex.I - z₀) := by
        rw [show (fun x : ℝ => (Complex.I * (β : ℂ)) / ((x : ℂ) + Real.pi * Complex.I - z₀)) =
            (fun x : ℝ => (Complex.I * (β : ℂ)) * ((1 : ℂ) / ((x : ℂ) + Real.pi * Complex.I - z₀)))
            by ext x; ring,
          intervalIntegral.integral_const_mul]
      rw [hdiv1, hdiv2, h1 R, h2 R]
      have h3R := h3 R
      linear_combination c₀ * (Complex.I * β) * h3R
    simp_rw [hp_eq]
    have hinv : ∀ a : ℂ, Tendsto (fun R : ℝ => (1 : ℂ) / ((R : ℂ) + a)) atTop (𝓝 0) := by
      intro a
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' (a := fun R : ℝ => (R - ‖a‖)⁻¹) ?_ ?_
      · filter_upwards [eventually_gt_atTop (‖a‖ + 1)] with R hR
        rw [norm_norm, one_div, norm_inv]
        have hpos : 0 < R - ‖a‖ := by linarith
        have hge : R - ‖a‖ ≤ ‖(R : ℂ) + a‖ := by
          have := norm_sub_norm_le (R : ℂ) (-a)
          simp only [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_of_nonneg
            (by linarith [norm_nonneg a] : 0 ≤ R)] at this
          exact this
        exact inv_anti₀ hpos hge
      · exact tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have hinv_neg : ∀ a : ℂ, Tendsto (fun R : ℝ => (1 : ℂ) / ((-R : ℂ) + a)) atTop (𝓝 0) := by
      intro a
      have h := (hinv (-a)).neg
      rw [neg_zero] at h
      convert h using 1
      ext R
      have : (-R : ℂ) + a = -((R : ℂ) + (-a)) := by ring
      rw [this, div_neg]
    have hquad : Tendsto (fun R : ℝ =>
        c₀ * ((-(1 / ((R : ℂ) - z₀)) + 1 / ((-R : ℂ) - z₀)) -
              (-(1 / ((R : ℂ) + z₀)) + 1 / ((-R : ℂ) + z₀)))) atTop (𝓝 0) := by
      have t1 := (hinv (-z₀)).neg
      have t2 := hinv_neg (-z₀)
      have t3 := (hinv z₀).neg
      have t4 := hinv_neg z₀
      simpa [sub_eq_add_neg] using (((t1.add t2).sub (t3.add t4)).const_mul c₀)
    have harctan : Tendsto (fun R : ℝ => Real.arctan (2 * R / Real.pi)) atTop (𝓝 (Real.pi / 2)) := by
      have hlin : Tendsto (fun R : ℝ => 2 * R / Real.pi) atTop atTop := by
        have hpos : 0 < 2 / Real.pi := by positivity
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          tendsto_id.const_mul_atTop hpos
      exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hlin
    have hmain : Tendsto (fun R : ℝ =>
        c₀ * (Complex.I * β) * (Complex.I * (((2 * Real.arctan (2 * R / Real.pi) : ℝ) : ℂ) * 2)))
        atTop (𝓝 (c₀ * (Complex.I * β) * (2 * Real.pi * Complex.I))) := by
      have t1 : Tendsto (fun R : ℝ => ((2 * Real.arctan (2 * R / Real.pi) : ℝ) : ℂ)) atTop
          (𝓝 ((Real.pi : ℝ) : ℂ)) := by
        have := harctan.const_mul 2
        have h2 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
        rw [h2] at this
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp this
      have t2 := ((t1.mul_const (2 : ℂ)).const_mul Complex.I).const_mul (c₀ * (Complex.I * β))
      have hval : c₀ * (Complex.I * ↑β) * (Complex.I * (↑Real.pi * 2)) =
          c₀ * (Complex.I * ↑β) * (2 * ↑Real.pi * Complex.I) := by ring
      rwa [hval] at t2
    simpa using hquad.add hmain
  have hv_zero : ∀ s : ℝ, |s| = 1 →
      Tendsto (fun R : ℝ => ∫ y : ℝ in (0 : ℝ)..Real.pi, h ((s * R : ℝ) + y * Complex.I))
        atTop (𝓝 0) := by
    intro s hs
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun R : ℝ =>
        Real.pi * (1 / (Real.sinh R) ^ 2 + ‖c₀‖ * (1 / R ^ 2 + β / R))) ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
      rw [norm_norm]
      have hbound : ∀ y ∈ Set.uIoc (0 : ℝ) Real.pi,
          ‖h ((s * R : ℝ) + y * Complex.I)‖ ≤
            1 / (Real.sinh R) ^ 2 + ‖c₀‖ * (1 / R ^ 2 + β / R) := by
        intro y hy
        rw [Set.uIoc_of_le Real.pi_pos.le] at hy
        set z : ℂ := (s * R : ℝ) + y * Complex.I
        have hre : z.re = s * R := by simp [z]
        have hne : z ≠ z₀ := by
          intro heq
          have h1 := congr_arg Complex.re heq
          have h2 : z₀.re = 0 := by simp [z₀]
          rw [hre, h2] at h1
          have hs0 : s ≠ 0 := by intro h0; simp [h0] at hs
          rcases mul_eq_zero.mp h1 with h | h
          · exact hs0 h
          · linarith
        simp only [h, hne, ↓reduceIte]
        have hf_bd : ‖f z‖ ≤ 1 / (Real.sinh R) ^ 2 := by
          simp only [f, norm_div, norm_pow]
          have hnum : ‖Complex.exp (Complex.I * β * z)‖ ≤ 1 := by
            rw [Complex.norm_exp]
            have : (Complex.I * β * z).re = -(β * y) := by simp [z]
            rw [this]
            exact Real.exp_le_one_iff.mpr (by nlinarith [hy.1])
          have hden : Real.sinh R ≤ ‖Complex.cosh z‖ := by
            have := norm_cosh_ge_sinh_re z
            rw [hre] at this
            have hsinh_eq : |Real.sinh (s * R)| = Real.sinh R := by
              rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
              · rw [one_mul, abs_of_pos (Real.sinh_pos_iff.mpr (by linarith))]
              · rw [neg_one_mul, Real.sinh_neg, abs_neg,
                  abs_of_pos (Real.sinh_pos_iff.mpr (by linarith))]
            linarith
          have hsh : 0 < Real.sinh R := Real.sinh_pos_iff.mpr (by linarith)
          calc ‖Complex.exp (Complex.I * ↑β * z)‖ / ‖Complex.cosh z‖ ^ 2
              ≤ 1 / ‖Complex.cosh z‖ ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
            _ ≤ 1 / (Real.sinh R) ^ 2 :=
                one_div_le_one_div_of_le (pow_pos hsh 2) (pow_le_pow_left₀ hsh.le hden 2)
        have hp_bd : ‖p z‖ ≤ ‖c₀‖ * (1 / R ^ 2 + β / R) := by
          simp only [p, norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c₀)
          have hdist : R ≤ ‖z - z₀‖ := by
            have h1 := Complex.abs_re_le_norm (z - z₀)
            have h2 : (z - z₀).re = s * R := by simp [z, z₀]
            rw [h2, abs_mul, hs, one_mul, abs_of_pos (by linarith : 0 < R)] at h1
            exact h1
          have hRpos : 0 < R := by linarith
          calc ‖1 / (z - z₀) ^ 2 + Complex.I * ↑β / (z - z₀)‖
              ≤ ‖(1 : ℂ) / (z - z₀) ^ 2‖ + ‖Complex.I * ↑β / (z - z₀)‖ := norm_add_le _ _
            _ = 1 / ‖z - z₀‖ ^ 2 + β / ‖z - z₀‖ := by
                simp [norm_pow, Complex.norm_real, Real.norm_of_nonneg hβ.le]
            _ ≤ 1 / R ^ 2 + β / R := by
                refine add_le_add ?_ ?_
                · exact one_div_le_one_div_of_le (pow_pos hRpos 2)
                    (pow_le_pow_left₀ hRpos.le hdist 2)
                · exact div_le_div_of_nonneg_left hβ.le hRpos hdist
        exact le_trans (norm_add_le _ _) (add_le_add hf_bd hp_bd)
      have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      simpa [sub_zero, abs_of_pos Real.pi_pos, mul_comm] using this
    · have t1 : Tendsto (fun R : ℝ => (1 : ℝ) / (Real.sinh R) ^ 2) atTop (𝓝 0) := by
        have hsh : Tendsto Real.sinh atTop atTop := by
          rw [tendsto_atTop_atTop]
          intro b
          refine ⟨Real.log (2 * max b 0 + 2), fun x hx => ?_⟩
          have hpos : 0 < 2 * max b 0 + 2 := by positivity
          have hex : 2 * max b 0 + 2 ≤ Real.exp x := by
            rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr hx
          have hneg : Real.exp (-x) ≤ 1 := by
            refine Real.exp_le_one_iff.mpr ?_
            have : 0 ≤ Real.log (2 * max b 0 + 2) := Real.log_nonneg (by linarith [le_max_right b 0])
            linarith
          rw [Real.sinh_eq]; linarith [le_max_left b 0]
        have hcomp : Tendsto (fun R : ℝ => (Real.sinh R ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsh)
        simpa [one_div] using hcomp
      have t2 : Tendsto (fun R : ℝ => (1 : ℝ) / R ^ 2) atTop (𝓝 0) := by
        have hcomp : Tendsto (fun R : ℝ => (R ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        simpa [one_div] using hcomp
      have t3 : Tendsto (fun R : ℝ => β / R) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul β)
      have := (t1.add ((t2.add t3).const_mul ‖c₀‖)).const_mul Real.pi
      simpa using this
  have hf_bt : Tendsto (fun R : ℝ =>
      (∫ x : ℝ in (-R)..R, f x) - (∫ x : ℝ in (-R)..R, f (x + Real.pi * Complex.I)))
      atTop (𝓝 ((1 - Complex.exp (-(Real.pi * β : ℂ))) * ∫ t : ℝ, f t)) := by
    have heq : ∀ R : ℝ,
        (∫ x : ℝ in (-R)..R, f x) - (∫ x : ℝ in (-R)..R, f (x + Real.pi * Complex.I)) =
        (1 - Complex.exp (-(Real.pi * β : ℂ))) * (∫ x : ℝ in (-R)..R, f x) := by
      intro R
      simp_rw [hf_top, intervalIntegral.integral_const_mul]; ring
    simp_rw [heq]
    have ht := intervalIntegral_tendsto_integral hf_int tendsto_neg_atTop_atBot tendsto_id
    exact ht.const_mul _
  have hsum_zero : (1 - Complex.exp (-(Real.pi * β : ℂ))) * (∫ t : ℝ, f t) +
      c₀ * (Complex.I * β) * (2 * Real.pi * Complex.I) = 0 := by
    have hlim : Tendsto (fun R : ℝ =>
        (∫ x : ℝ in (-R)..R, h x) - (∫ x : ℝ in (-R)..R, h (x + Real.pi * Complex.I)) +
          Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi, h (R + y * Complex.I)) -
          Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi, h (-R + y * Complex.I)))
        atTop (𝓝 ((1 - Complex.exp (-(Real.pi * β : ℂ))) * (∫ t : ℝ, f t) +
          c₀ * (Complex.I * β) * (2 * Real.pi * Complex.I))) := by
      have hbt_eq : ∀ᶠ R : ℝ in atTop,
          (∫ x : ℝ in (-R)..R, h x) - (∫ x : ℝ in (-R)..R, h (x + Real.pi * Complex.I)) =
          ((∫ x : ℝ in (-R)..R, f x) - (∫ x : ℝ in (-R)..R, f (x + Real.pi * Complex.I))) +
          ((∫ x : ℝ in (-R)..R, p x) - (∫ x : ℝ in (-R)..R, p (x + Real.pi * Complex.I))) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
        have hbot : ∀ x : ℝ, h x = f x + p x := fun x => by
          have hne : (x : ℂ) ≠ z₀ := sub_ne_zero.mp (hne_bot x)
          simp [h, hne]
        have htop : ∀ x : ℝ, h (x + Real.pi * Complex.I) =
            f (x + Real.pi * Complex.I) + p (x + Real.pi * Complex.I) := fun x => by
          have hne : (x : ℂ) + Real.pi * Complex.I ≠ z₀ := sub_ne_zero.mp (hne_top' x)
          simp [h, hne]
        have hcf : Continuous (fun x : ℝ => f x) :=
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).div
            ((Complex.continuous_cosh.comp Complex.continuous_ofReal).pow 2) (fun x => by
              rw [← Complex.ofReal_cosh, ← Complex.ofReal_pow]
              exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (Real.cosh_pos x).ne'))
        have hcp : Continuous (fun x : ℝ => p x) :=
          continuous_const.mul ((continuous_const.div
            ((Complex.continuous_ofReal.sub continuous_const).pow 2)
            (fun x => pow_ne_zero 2 (hne_bot x))).add
            (continuous_const.div (Complex.continuous_ofReal.sub continuous_const) hne_bot))
        have hcf2 : Continuous (fun x : ℝ => f (x + Real.pi * Complex.I)) := by
          simp_rw [hf_top]; exact continuous_const.mul hcf
        have hcp2 : Continuous (fun x : ℝ => p (x + Real.pi * Complex.I)) :=
          continuous_const.mul ((continuous_const.div
            (((Complex.continuous_ofReal.add continuous_const).sub continuous_const).pow 2)
            (fun x => pow_ne_zero 2 (hne_top' x))).add
            (continuous_const.div ((Complex.continuous_ofReal.add continuous_const).sub continuous_const)
              hne_top'))
        simp_rw [hbot, htop]
        rw [intervalIntegral.integral_add (hcf.intervalIntegrable _ _) (hcp.intervalIntegrable _ _),
          intervalIntegral.integral_add (hcf2.intervalIntegrable _ _) (hcp2.intervalIntegrable _ _)]
        ring
      have hv1 : Tendsto (fun R : ℝ => Complex.I * ∫ y : ℝ in (0 : ℝ)..Real.pi, h (R + y * Complex.I))
          atTop (𝓝 0) := by
        simpa using (hv_zero 1 (by norm_num)).const_mul Complex.I
      have hv2 : Tendsto (fun R : ℝ => Complex.I * ∫ y : ℝ in (0 : ℝ)..Real.pi, h (-R + y * Complex.I))
          atTop (𝓝 0) := by
        simpa using (hv_zero (-1) (by norm_num)).const_mul Complex.I
      have htot := ((hf_bt.add hp_bt).add hv1).sub hv2
      rw [add_zero, sub_zero] at htot
      refine htot.congr' ?_
      filter_upwards [hbt_eq] with R hR
      rw [hR]
    have hconst0 : Tendsto (fun R : ℝ =>
        (∫ x : ℝ in (-R)..R, h x) - (∫ x : ℝ in (-R)..R, h (x + Real.pi * Complex.I)) +
          Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi, h (R + y * Complex.I)) -
          Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi, h (-R + y * Complex.I)))
        atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact (hcauchy R hR).symm
    exact tendsto_nhds_unique hlim hconst0
  have hre_int : (∫ t : ℝ, f t).re = ∫ t : ℝ, Real.cos (β * t) / (Real.cosh t) ^ 2 := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hf_int]
    congr 1; ext t
    simp only [Complex.reCLM_apply, f]
    rw [← Complex.ofReal_cosh, ← Complex.ofReal_pow, Complex.div_ofReal_re]
    have hex : Complex.I * (β : ℂ) * (t : ℂ) = ((β * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hex, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]
    ring
  have hreal_eq : (1 - Real.exp (-(Real.pi * β))) * (∫ t : ℝ, f t).re -
      2 * Real.pi * β * Real.exp (-(Real.pi * β / 2)) = 0 := by
    have hre := congr_arg Complex.re hsum_zero
    have he1 : Complex.exp (-(Real.pi * β : ℂ)) = ((Real.exp (-(Real.pi * β)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; push_cast; rfl
    have he2 : c₀ = ((Real.exp (-(Real.pi * β / 2)) : ℝ) : ℂ) := by
      simp only [c₀]; rw [Complex.ofReal_exp]; push_cast; rfl
    have hterm2 : c₀ * (Complex.I * (β : ℂ)) * (2 * Real.pi * Complex.I) =
        ((-(2 * Real.pi * β * Real.exp (-(Real.pi * β / 2))) : ℝ) : ℂ) := by
      rw [he2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [he1, hterm2] at hre
    have h1 : ((1 : ℂ) - ((Real.exp (-(Real.pi * β)) : ℝ) : ℂ)) =
        (((1 - Real.exp (-(Real.pi * β))) : ℝ) : ℂ) := by push_cast; rfl
    rw [h1] at hre
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  rw [hre_int] at hreal_eq
  have hden : 1 - Real.exp (-(Real.pi * β)) ≠ 0 := by
    have : Real.exp (-(Real.pi * β)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    linarith
  exact eq_div_of_mul_eq hden (by linarith)

theorem integral_cos_div_cosh_sq_pos (β : ℝ) (hβ : 0 < β) :
    0 < ∫ t : ℝ, Real.cos (β * t) / (Real.cosh t) ^ 2 := by
  rw [integral_cos_div_cosh_sq_eq β hβ]
  have hnum : 0 < 2 * Real.pi * β * Real.exp (-(Real.pi * β / 2)) := by
    have := Real.pi_pos; positivity
  have hden : 0 < 1 - Real.exp (-(Real.pi * β)) := by
    have : Real.exp (-(Real.pi * β)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    linarith
  exact div_pos hnum hden

theorem integral_two_div_cosh_sq_mul_cos_pos (α ω : ℝ) (hα : 0 < α) (hω : 0 < ω) :
    0 < ∫ t : ℝ, (2 / (Real.cosh (Real.sqrt α * t)) ^ 2) * Real.cos (ω * t) := by
  set a : ℝ := Real.sqrt α
  have ha : 0 < a := Real.sqrt_pos.mpr hα
  have hsub := MeasureTheory.Measure.integral_comp_mul_left (g := fun u : ℝ =>
    (2 / (Real.cosh u) ^ 2) * Real.cos ((ω / a) * u)) a
  have hrew : (fun t : ℝ => (2 / (Real.cosh (a * t)) ^ 2) * Real.cos (ω * t)) =
      (fun t : ℝ => (2 / (Real.cosh (a * t)) ^ 2) * Real.cos ((ω / a) * (a * t))) := by
    ext t; congr 2; field_simp [ha.ne']
  rw [hrew, hsub, abs_of_pos (inv_pos.mpr ha), smul_eq_mul]
  have hrew2 : (fun u : ℝ => (2 / (Real.cosh u) ^ 2) * Real.cos ((ω / a) * u)) =
      (fun u : ℝ => 2 * (Real.cos ((ω / a) * u) / (Real.cosh u) ^ 2)) := by
    ext u; ring
  rw [hrew2, MeasureTheory.integral_const_mul]
  have hpos := integral_cos_div_cosh_sq_pos (ω / a) (div_pos hω ha)
  positivity

/-! ### Section 4: Rotating pendulum orbits and period `T(E)` for `E > 2 * α` -/

noncomputable def pendSpeed (α E φ : ℝ) : ℝ :=
  Real.sqrt (2 * (E - α * (1 - Real.cos φ)))

private lemma pendSpeed_sq_pos {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) (φ : ℝ) :
    0 < 2 * (E - α * (1 - Real.cos φ)) := by
  have hcos : -1 ≤ Real.cos φ := Real.neg_one_le_cos φ
  nlinarith

private lemma pendSpeed_pos {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) (φ : ℝ) :
    0 < pendSpeed α E φ :=
  Real.sqrt_pos.mpr (pendSpeed_sq_pos hα hE φ)

private lemma pendSpeed_le {α E : ℝ} (hα : 0 < α) (φ : ℝ) :
    pendSpeed α E φ ≤ Real.sqrt (2 * E) := by
  apply Real.sqrt_le_sqrt
  have hcos : Real.cos φ ≤ 1 := Real.cos_le_one φ
  nlinarith

private lemma pendSpeed_ge {α E : ℝ} (hα : 0 < α) (φ : ℝ) :
    Real.sqrt (2 * (E - 2 * α)) ≤ pendSpeed α E φ := by
  apply Real.sqrt_le_sqrt
  have hcos : -1 ≤ Real.cos φ := Real.neg_one_le_cos φ
  nlinarith

private lemma pendSpeed_periodic (α E : ℝ) :
    Function.Periodic (pendSpeed α E) (2 * Real.pi) := fun φ => by
  simp [pendSpeed, Real.cos_add_two_pi]

private lemma pendSpeed_even (α E φ : ℝ) : pendSpeed α E (-φ) = pendSpeed α E φ := by
  simp [pendSpeed, Real.cos_neg]

private lemma continuous_pendSpeed (α E : ℝ) : Continuous (pendSpeed α E) :=
  Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub
    (continuous_const.mul (continuous_const.sub Real.continuous_cos))))

private lemma continuous_inv_pendSpeed {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) :
    Continuous (fun φ => (pendSpeed α E φ)⁻¹) :=
  (continuous_pendSpeed α E).inv₀ (fun φ => (pendSpeed_pos hα hE φ).ne')

noncomputable def tau (α E θ : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..θ, (pendSpeed α E φ)⁻¹

noncomputable def pendPeriod (α E : ℝ) : ℝ :=
  tau α E (2 * Real.pi)

private lemma tau_zero (α E : ℝ) : tau α E 0 = 0 := by simp [tau]

private lemma hasDerivAt_tau {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) (θ : ℝ) :
    HasDerivAt (tau α E) (pendSpeed α E θ)⁻¹ θ :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_inv_pendSpeed hα hE).intervalIntegrable _ _)
    ((continuous_inv_pendSpeed hα hE).stronglyMeasurableAtFilter _ _)
    (continuous_inv_pendSpeed hα hE).continuousAt

private lemma strictMono_tau {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) :
    StrictMono (tau α E) :=
  strictMono_of_deriv_pos (fun θ => by
    rw [(hasDerivAt_tau hα hE θ).deriv]
    exact inv_pos.mpr (pendSpeed_pos hα hE θ))

private lemma tau_neg (α E θ : ℝ) :
    tau α E (-θ) = -tau α E θ := by
  unfold tau
  have h1 := intervalIntegral.integral_comp_neg (fun φ => (pendSpeed α E φ)⁻¹) (a := 0) (b := θ)
  simp only [neg_zero, pendSpeed_even] at h1
  rw [intervalIntegral.integral_symm, h1]

private lemma tau_add_two_pi {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) (θ : ℝ) :
    tau α E (θ + 2 * Real.pi) = tau α E θ + pendPeriod α E := by
  unfold tau pendPeriod
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun φ => (pendSpeed α E φ)⁻¹) volume a b :=
    fun a b => (continuous_inv_pendSpeed hα hE).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 θ) (hint θ (θ + 2 * Real.pi))]
  congr 1
  have hper : Function.Periodic (fun φ => (pendSpeed α E φ)⁻¹) (2 * Real.pi) := fun φ => by
    simp [pendSpeed_periodic α E φ]
  unfold tau
  simpa [zero_add] using hper.intervalIntegral_add_eq θ 0

private lemma tau_pi {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) :
    tau α E Real.pi = pendPeriod α E / 2 := by
  have h1 := tau_add_two_pi hα hE (-Real.pi)
  have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [h2, tau_neg α E Real.pi] at h1
  linarith

private lemma tau_neg_pi {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) :
    tau α E (-Real.pi) = -(pendPeriod α E / 2) := by
  rw [tau_neg α E Real.pi, tau_pi hα hE]

private lemma pendPeriod_pos {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) :
    0 < pendPeriod α E := by
  rw [pendPeriod, ← tau_zero α E]
  exact strictMono_tau hα hE (by linarith [Real.pi_pos])

private lemma tau_surjective {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) :
    Function.Surjective (tau α E) := by
  have hcont : Continuous (tau α E) :=
    continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_tau hα hE θ).continuousAt
  have hge : ∀ θ : ℝ, 0 ≤ θ → θ / Real.sqrt (2 * E) ≤ tau α E θ := by
    intro θ hθ
    unfold tau
    have hc : ∀ φ ∈ Set.Icc (0 : ℝ) θ, (Real.sqrt (2 * E))⁻¹ ≤ (pendSpeed α E φ)⁻¹ := fun φ _ =>
      inv_anti₀ (pendSpeed_pos hα hE φ) (pendSpeed_le hα φ)
    have h1 := intervalIntegral.integral_mono_on hθ
      (intervalIntegrable_const (μ := volume))
      ((continuous_inv_pendSpeed hα hE).intervalIntegrable _ _) hc
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
  have htop : Tendsto (tau α E) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨max 0 (b * Real.sqrt (2 * E)), fun θ hθ => ?_⟩
    have h0 : 0 ≤ θ := le_trans (le_max_left _ _) hθ
    have h1 : b * Real.sqrt (2 * E) ≤ θ := le_trans (le_max_right _ _) hθ
    have hsqrt : 0 < Real.sqrt (2 * E) := Real.sqrt_pos.mpr (by linarith)
    calc b = (b * Real.sqrt (2 * E)) / Real.sqrt (2 * E) := by field_simp [hsqrt.ne']
      _ ≤ θ / Real.sqrt (2 * E) := div_le_div_of_nonneg_right h1 hsqrt.le
      _ ≤ tau α E θ := hge θ h0
  have hbot : Tendsto (tau α E) atBot atBot := by
    have h1 : Tendsto (fun θ => -tau α E (-θ)) atBot atBot :=
      tendsto_neg_atTop_atBot.comp (htop.comp tendsto_neg_atBot_atTop)
    refine h1.congr fun θ => ?_
    rw [tau_neg α E, neg_neg]
  intro y
  exact hcont.surjective htop hbot y

noncomputable def thetaOrbit (α E : ℝ) (t : ℝ) : ℝ :=
  if h : 0 < α ∧ 2 * α < E then
    ((strictMono_tau h.1 h.2).orderIsoOfSurjective (tau α E) (tau_surjective h.1 h.2)).symm t
  else 0

noncomputable def actionOrbit (α E t : ℝ) : ℝ :=
  pendSpeed α E (thetaOrbit α E t)

private lemma tau_thetaOrbit {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) (t : ℝ) :
    tau α E (thetaOrbit α E t) = t := by
  simp only [thetaOrbit, hα, hE, and_self, ↓reduceDIte]
  exact ((strictMono_tau hα hE).orderIsoOfSurjective (tau α E) (tau_surjective hα hE)).apply_symm_apply t

private lemma thetaOrbit_tau {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) (θ : ℝ) :
    thetaOrbit α E (tau α E θ) = θ := by
  simp only [thetaOrbit, hα, hE, and_self, ↓reduceDIte]
  exact ((strictMono_tau hα hE).orderIsoOfSurjective (tau α E) (tau_surjective hα hE)).symm_apply_apply θ

private lemma continuous_thetaOrbit {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) :
    Continuous (thetaOrbit α E) := by
  have heq : thetaOrbit α E =
      ((strictMono_tau hα hE).orderIsoOfSurjective (tau α E) (tau_surjective hα hE)).symm := by
    ext t; simp [thetaOrbit, hα, hE]
  rw [heq]
  exact ((strictMono_tau hα hE).orderIsoOfSurjective (tau α E) (tau_surjective hα hE)).symm.continuous

private lemma hasDerivAt_thetaOrbit {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) (t : ℝ) :
    HasDerivAt (thetaOrbit α E) (actionOrbit α E t) t := by
  have h1 := HasDerivAt.of_local_left_inverse
    (f := tau α E) (g := thetaOrbit α E)
    (f' := (actionOrbit α E t)⁻¹)
    (continuous_thetaOrbit hα hE).continuousAt
    (hasDerivAt_tau hα hE (thetaOrbit α E t))
    (inv_ne_zero (pendSpeed_pos hα hE _).ne')
    (Filter.Eventually.of_forall (tau_thetaOrbit hα hE))
  simpa [inv_inv] using h1

private lemma hasDerivAt_actionOrbit {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) (t : ℝ) :
    HasDerivAt (actionOrbit α E) (-α * Real.sin (thetaOrbit α E t)) t := by
  unfold actionOrbit pendSpeed
  have hθ := hasDerivAt_thetaOrbit hα hE t
  have hcos : HasDerivAt (fun s => Real.cos (thetaOrbit α E s))
      (-Real.sin (thetaOrbit α E t) * actionOrbit α E t) t :=
    (Real.hasDerivAt_cos (thetaOrbit α E t)).comp t hθ
  have hrad := ((hcos.const_sub 1).const_mul α |>.const_sub E).const_mul 2
  have hsq := hrad.sqrt (pendSpeed_sq_pos hα hE (thetaOrbit α E t)).ne'
  refine hsq.congr_deriv ?_
  have hpos : actionOrbit α E t ≠ 0 := (pendSpeed_pos hα hE _).ne'
  change (2 * -(α * -(-Real.sin (thetaOrbit α E t) * actionOrbit α E t))) /
      (2 * actionOrbit α E t) = -α * Real.sin (thetaOrbit α E t)
  field_simp [hpos]

private lemma thetaOrbit_zero {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) :
    thetaOrbit α E 0 = 0 := by
  rw [← tau_zero α E, thetaOrbit_tau hα hE, tau_zero]

private lemma thetaOrbit_neg {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) (t : ℝ) :
    thetaOrbit α E (-t) = -thetaOrbit α E t := by
  apply (strictMono_tau hα hE).injective
  rw [tau_thetaOrbit hα hE, tau_neg α E, tau_thetaOrbit hα hE]

private lemma thetaOrbit_half_period {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) :
    thetaOrbit α E (pendPeriod α E / 2) = Real.pi := by
  rw [← tau_pi hα hE, thetaOrbit_tau hα hE]

private lemma thetaOrbit_neg_half_period {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) :
    thetaOrbit α E (-(pendPeriod α E / 2)) = -Real.pi := by
  rw [thetaOrbit_neg hα hE, thetaOrbit_half_period hα hE]

private lemma thetaOrbit_add_period {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) (t : ℝ) :
    thetaOrbit α E (t + pendPeriod α E) = thetaOrbit α E t + 2 * Real.pi := by
  apply (strictMono_tau hα hE).injective
  rw [tau_thetaOrbit hα hE, tau_add_two_pi hα hE, tau_thetaOrbit hα hE]

private lemma actionOrbit_add_period {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) (t : ℝ) :
    actionOrbit α E (t + pendPeriod α E) = actionOrbit α E t := by
  unfold actionOrbit
  rw [thetaOrbit_add_period hα hE, pendSpeed_periodic α E]

private lemma actionOrbit_energy {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) (t : ℝ) :
    (actionOrbit α E t) ^ 2 / 2 + α * (1 - Real.cos (thetaOrbit α E t)) = E := by
  unfold actionOrbit pendSpeed
  rw [Real.sq_sqrt (pendSpeed_sq_pos hα hE _).le]
  ring

private lemma actionOrbit_zero {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) :
    actionOrbit α E 0 = Real.sqrt (2 * E) := by
  unfold actionOrbit pendSpeed
  rw [thetaOrbit_zero hα hE]
  simp

private lemma actionOrbit_pos {α E : ℝ} (hα : 0 < α) (hE : 2 * α < E) (t : ℝ) :
    0 < actionOrbit α E t :=
  pendSpeed_pos hα hE (thetaOrbit α E t)

private lemma strictAntiOn_pendPeriod {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (pendPeriod α) (Set.Ioi (2 * α)) := by
  intro E₁ hE₁ E₂ hE₂ hlt
  unfold pendPeriod tau
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by linarith [Real.pi_pos])
    (continuous_inv_pendSpeed hα hE₂).continuousOn
    (continuous_inv_pendSpeed hα hE₁).continuousOn
    (fun φ _ => ?_)
    ⟨0, ⟨le_rfl, by linarith [Real.pi_pos]⟩, ?_⟩
  · exact inv_anti₀ (pendSpeed_pos hα hE₁ φ)
      (Real.sqrt_le_sqrt (by linarith))
  · exact inv_strictAnti₀ (pendSpeed_pos hα hE₁ 0)
      (Real.sqrt_lt_sqrt (pendSpeed_sq_pos hα hE₁ 0).le (by linarith))

private lemma continuousOn_pendPeriod {α : ℝ} (hα : 0 < α) :
    ContinuousOn (pendPeriod α) (Set.Ioi (2 * α)) := by
  intro E₀ hE₀
  rw [ContinuousWithinAt]
  have hopen : Set.Ioi (2 * α) ∈ 𝓝 E₀ := isOpen_Ioi.mem_nhds hE₀
  let E_lo : ℝ := (2 * α + E₀) / 2
  have hE₀' : 2 * α < E₀ := Set.mem_Ioi.mp hE₀
  have hE_lo : 2 * α < E_lo := by dsimp only [E_lo]; linarith
  have hE_lo_lt : E_lo < E₀ := by dsimp only [E_lo]; linarith
  have hdom : IntervalIntegrable (fun _ : ℝ => (Real.sqrt (2 * (E_lo - 2 * α)))⁻¹)
      volume 0 (2 * Real.pi) := intervalIntegrable_const
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => (Real.sqrt (2 * (E_lo - 2 * α)))⁻¹) ?_ ?_ hdom ?_
  · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hE_lo_lt)] with E hE
    exact (continuous_inv_pendSpeed hα (lt_trans hE_lo hE)).aestronglyMeasurable
  · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hE_lo_lt)] with E hE
    refine Filter.Eventually.of_forall fun φ _ => ?_
    have hE_mem : E_lo < E := Set.mem_Ioi.mp hE
    have hEgt : 2 * α < E := lt_trans hE_lo hE_mem
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (pendSpeed_pos hα hEgt φ).le)]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith))
      (le_trans (Real.sqrt_le_sqrt (by linarith)) (pendSpeed_ge hα φ))
  · refine Filter.Eventually.of_forall fun φ _ => ?_
    have hcont : ContinuousAt (fun E => (pendSpeed α E φ)⁻¹) E₀ := by
      have hpos : 0 < 2 * (E₀ - α * (1 - Real.cos φ)) := pendSpeed_sq_pos hα hE₀ φ
      refine ContinuousAt.inv₀ ?_ (Real.sqrt_pos.mpr hpos).ne'
      exact Real.continuous_sqrt.continuousAt.comp
        ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_pendPeriod_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (pendPeriod α) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_
    (show Tendsto (fun E : ℝ => 2 * Real.pi / Real.sqrt (2 * (E - 2 * α))) atTop (𝓝 0) by
      have h1 : Tendsto (fun E : ℝ => 2 * (E - 2 * α)) atTop atTop :=
        (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
      have h2 : Tendsto (fun E : ℝ => Real.sqrt (2 * (E - 2 * α))) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp h1
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h2).const_mul (2 * Real.pi))
  · filter_upwards [eventually_gt_atTop (2 * α)] with E hE
    exact (pendPeriod_pos hα hE).le
  · filter_upwards [eventually_gt_atTop (2 * α)] with E hE
    unfold pendPeriod tau
    have hle : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        (pendSpeed α E φ)⁻¹ ≤ (Real.sqrt (2 * (E - 2 * α)))⁻¹ := fun φ _ =>
      inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (pendSpeed_ge hα φ)
    have h1 := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((continuous_inv_pendSpeed hα hE).intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume)) hle
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1

/-! ### Section 5: Separatrix limit & nonvanishing of periodic Melnikov integrals -/

noncomputable def thetaSep (α t : ℝ) : ℝ :=
  2 * Real.arcsin (Real.tanh (Real.sqrt α * t))

noncomputable def tauSep (α θ : ℝ) : ℝ :=
  (2 * Real.sqrt α)⁻¹ * Real.log ((1 + Real.sin (θ / 2)) / (1 - Real.sin (θ / 2)))

private lemma abs_tanh_lt_one (u : ℝ) : |Real.tanh u| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos u), div_lt_one (Real.cosh_pos u)]
  have hsq : Real.sinh u ^ 2 < Real.cosh u ^ 2 := by
    have := Real.cosh_sq_sub_sinh_sq u; linarith
  have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (Real.cosh_pos u).le] at this

private lemma one_add_cos_thetaSep (α t : ℝ) :
    1 + Real.cos (thetaSep α t) = 2 / (Real.cosh (Real.sqrt α * t)) ^ 2 := by
  unfold thetaSep
  rw [Real.cos_two_mul, Real.cos_arcsin]
  have h1 : 1 + (2 * (Real.sqrt (1 - Real.tanh (Real.sqrt α * t) ^ 2)) ^ 2 - 1) =
      2 * (1 - Real.tanh (Real.sqrt α * t) ^ 2) := by
    have hlt := abs_tanh_lt_one (Real.sqrt α * t)
    have hnn : 0 ≤ 1 - Real.tanh (Real.sqrt α * t) ^ 2 := by
      have : Real.tanh (Real.sqrt α * t) ^ 2 < 1 := by nlinarith [abs_lt.mp hlt]
      linarith
    rw [Real.sq_sqrt hnn]; ring
  rw [h1, Real.tanh_eq_sinh_div_cosh, div_pow]
  have hch : Real.cosh (Real.sqrt α * t) ≠ 0 := (Real.cosh_pos _).ne'
  have hid := Real.cosh_sq_sub_sinh_sq (Real.sqrt α * t)
  field_simp [hch]
  linarith

private lemma thetaSep_mem_Ioo (α t : ℝ) : thetaSep α t ∈ Set.Ioo (-Real.pi) Real.pi := by
  have hlt := abs_tanh_lt_one (Real.sqrt α * t)
  have h1 := abs_lt.mp hlt
  have hlo : -(Real.pi / 2) < Real.arcsin (Real.tanh (Real.sqrt α * t)) := by
    rw [← Real.arcsin_neg_one]
    exact Real.arcsin_lt_arcsin (by norm_num) h1.1 (by linarith)
  have hhi : Real.arcsin (Real.tanh (Real.sqrt α * t)) < Real.pi / 2 := by
    rw [← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin (by linarith) h1.2 (by norm_num)
  exact ⟨by unfold thetaSep; linarith, by unfold thetaSep; linarith⟩

private lemma thetaSep_nonneg {α t : ℝ} (ht : 0 ≤ t) : 0 ≤ thetaSep α t := by
  unfold thetaSep
  have h1 : 0 ≤ Real.tanh (Real.sqrt α * t) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg α) ht))
      (Real.cosh_pos _).le
  have h2 : 0 ≤ Real.arcsin (Real.tanh (Real.sqrt α * t)) :=
    Real.arcsin_nonneg.mpr h1
  linarith

private lemma tauSep_thetaSep {α : ℝ} (hα : 0 < α) (t : ℝ) :
    tauSep α (thetaSep α t) = t := by
  unfold tauSep thetaSep
  have hlt := abs_tanh_lt_one (Real.sqrt α * t)
  have h1 := abs_lt.mp hlt
  have hdiv : 2 * Real.arcsin (Real.tanh (Real.sqrt α * t)) / 2 =
      Real.arcsin (Real.tanh (Real.sqrt α * t)) := by ring
  rw [hdiv, Real.sin_arcsin h1.1.le h1.2.le]
  set u : ℝ := Real.sqrt α * t
  have hratio : (1 + Real.tanh u) / (1 - Real.tanh u) = Real.exp (2 * u) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp : 0 < Real.exp u := Real.exp_pos u
    have hexpn : 0 < Real.exp (-u) := Real.exp_pos (-u)
    have hch : (Real.exp u + Real.exp (-u)) / 2 ≠ 0 := by positivity
    have hden : 1 - (Real.exp u - Real.exp (-u)) / 2 / ((Real.exp u + Real.exp (-u)) / 2) ≠ 0 := by
      have : (Real.exp u - Real.exp (-u)) / 2 / ((Real.exp u + Real.exp (-u)) / 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      linarith
    rw [show 2 * u = ((2 : ℕ) : ℝ) * u by norm_num, Real.exp_nat_mul, Real.exp_neg]
    field_simp [hexp.ne', hch, hden]
    ring
  rw [hratio, Real.log_exp]
  have hsq : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  simp only [u]
  field_simp [hsq]

private lemma hasDerivAt_tauSep {α θ : ℝ} (hα : 0 < α) (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    HasDerivAt (tauSep α) (1 / (2 * Real.sqrt α * Real.cos (θ / 2))) θ := by
  unfold tauSep
  have hcos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hsin_lt : |Real.sin (θ / 2)| < 1 := by
    have hsq : Real.sin (θ / 2) ^ 2 < 1 := by
      have := Real.sin_sq_add_cos_sq (θ / 2); nlinarith
    have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    simpa [Real.sqrt_sq_eq_abs] using this
  have h1p : 0 < 1 + Real.sin (θ / 2) := by linarith [(abs_lt.mp hsin_lt).1]
  have h1m : 0 < 1 - Real.sin (θ / 2) := by linarith [(abs_lt.mp hsin_lt).2]
  have hs : HasDerivAt (fun φ => Real.sin (φ / 2)) (Real.cos (θ / 2) * (1 / 2)) θ := by
    have hlin : HasDerivAt (fun φ => φ / 2) (1 / 2) θ := by
      simpa using (hasDerivAt_id θ).div_const 2
    exact (Real.hasDerivAt_sin (θ / 2)).comp θ hlin
  have hnum : HasDerivAt (fun φ => 1 + Real.sin (φ / 2)) (Real.cos (θ / 2) * (1 / 2)) θ := by
    simpa using hs.const_add 1
  have hden : HasDerivAt (fun φ => 1 - Real.sin (φ / 2)) (-(Real.cos (θ / 2) * (1 / 2))) θ := by
    simpa using hs.const_sub 1
  have hq := hnum.div hden h1m.ne'
  have hlog := hq.log (div_pos h1p h1m).ne'
  refine (hlog.const_mul (2 * Real.sqrt α)⁻¹).congr_deriv ?_
  simp only [Pi.div_apply]
  have hsq : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hcs : 1 - Real.sin (θ / 2) ^ 2 = Real.cos (θ / 2) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (θ / 2); linarith
  have hprod : (1 + Real.sin (θ / 2)) * (1 - Real.sin (θ / 2)) = Real.cos (θ / 2) ^ 2 := by
    linarith [hcs]
  field_simp [h1p.ne', h1m.ne', hcos.ne', hsq]
  nlinarith [hprod]

private lemma tauSep_eq_integral {α θ : ℝ} (hα : 0 < α) (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    tauSep α θ = ∫ φ in (0 : ℝ)..θ, (2 * Real.sqrt α * Real.cos (φ / 2))⁻¹ := by
  have h0 : tauSep α 0 = 0 := by simp [tauSep]
  have hsub : Set.uIcc (0 : ℝ) θ ⊆ Set.Ioo (-Real.pi) Real.pi := by
    intro φ hφ
    rw [Set.mem_uIcc] at hφ
    rcases hφ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) θ,
      HasDerivAt (tauSep α) (2 * Real.sqrt α * Real.cos (φ / 2))⁻¹ φ := fun φ hφ => by
    simpa [one_div] using hasDerivAt_tauSep hα (hsub hφ)
  have hcont : ContinuousOn (fun φ => (2 * Real.sqrt α * Real.cos (φ / 2))⁻¹) (Set.uIcc 0 θ) := by
    refine ContinuousOn.inv₀ ?_ ?_
    · exact (continuous_const.mul (Real.continuous_cos.comp (continuous_id.div_const 2))).continuousOn
    · intro φ hφ
      have hmem := hsub hφ
      have hc : 0 < Real.cos (φ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
      positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable), h0, sub_zero]

private lemma strictMonoOn_tauSep {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (tauSep α) (Set.Ioo (-Real.pi) Real.pi) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo (-Real.pi) Real.pi)
  · intro θ hθ; exact (hasDerivAt_tauSep hα hθ).continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Ioo] at hθ
    rw [(hasDerivAt_tauSep hα hθ).deriv]
    have hc : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    positivity

private lemma tau_le_tauSep {α E θ : ℝ} (hα : 0 < α) (hE : 2 * α < E)
    (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi) :
    tau α E θ ≤ tauSep α θ := by
  rw [tauSep_eq_integral hα ⟨by linarith [Real.pi_pos], hθpi⟩]
  unfold tau
  have hcont_sep : ContinuousOn (fun φ => (2 * Real.sqrt α * Real.cos (φ / 2))⁻¹) (Set.Icc 0 θ) := by
    refine ContinuousOn.inv₀
      (continuous_const.mul (Real.continuous_cos.comp (continuous_id.div_const 2))).continuousOn ?_
    intro φ hφ
    have hc : 0 < Real.cos (φ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩
    have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    positivity
  refine intervalIntegral.integral_mono_on hθ0
    ((continuous_inv_pendSpeed hα hE).intervalIntegrable _ _)
    (hcont_sep.intervalIntegrable_of_Icc hθ0) ?_
  intro φ hφ
  have hc : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hpos : 0 < 2 * Real.sqrt α * Real.cos (φ / 2) := by positivity
  refine inv_anti₀ hpos ?_
  unfold pendSpeed
  rw [← Real.sqrt_sq hpos.le]
  apply Real.sqrt_le_sqrt
  have hsq : (2 * Real.sqrt α * Real.cos (φ / 2)) ^ 2 = 2 * (2 * α - α * (1 - Real.cos φ)) := by
    have hcos2 : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (φ / 2); ring_nf at this ⊢; exact this
    rw [hcos2, mul_pow, mul_pow, Real.sq_sqrt hα.le]; ring
  rw [hsq]
  linarith

private lemma one_add_cos_thetaOrbit_le {α E t : ℝ} (hα : 0 < α) (hE : 2 * α < E)
    (ht : |t| ≤ pendPeriod α E / 2) :
    1 + Real.cos (thetaOrbit α E t) ≤ 2 / (Real.cosh (Real.sqrt α * t)) ^ 2 := by
  rw [← one_add_cos_thetaSep α t]
  -- By evenness, reduce to t ≥ 0
  suffices hnn : ∀ s : ℝ, 0 ≤ s → s ≤ pendPeriod α E / 2 →
      1 + Real.cos (thetaOrbit α E s) ≤ 1 + Real.cos (thetaSep α s) by
    cases le_or_gt 0 t with
    | inl ht0 => exact hnn t ht0 (by rwa [abs_of_nonneg ht0] at ht)
    | inr ht0 =>
      have hneg : 0 ≤ -t := by linarith
      have hbd : -t ≤ pendPeriod α E / 2 := by rwa [abs_of_neg ht0] at ht
      have hres := hnn (-t) hneg hbd
      have h1 : thetaOrbit α E (-t) = -thetaOrbit α E t := thetaOrbit_neg hα hE t
      have h2 : thetaSep α (-t) = -thetaSep α t := by
        unfold thetaSep
        rw [mul_neg, Real.tanh_neg, Real.arcsin_neg]; ring
      rw [h1, h2, Real.cos_neg, Real.cos_neg] at hres
      exact hres
  intro s hs0 hsle
  by_cases hseq : s = pendPeriod α E / 2
  · rw [hseq, thetaOrbit_half_period hα hE, Real.cos_pi]
    have := Real.neg_one_le_cos (thetaSep α (pendPeriod α E / 2))
    linarith
  have hslt : s < pendPeriod α E / 2 := lt_of_le_of_ne hsle hseq
  have hθ0 : 0 ≤ thetaOrbit α E s := by
    by_contra hlt; push Not at hlt
    have h1 := strictMono_tau hα hE hlt
    rw [tau_zero, tau_thetaOrbit hα hE] at h1
    linarith
  have hθlt : thetaOrbit α E s < Real.pi := by
    by_contra hge; push Not at hge
    have h1 := (strictMono_tau hα hE).monotone hge
    rw [tau_pi hα hE, tau_thetaOrbit hα hE] at h1
    linarith
  have hle_tau : tauSep α (thetaSep α s) ≤ tauSep α (thetaOrbit α E s) := by
    calc tauSep α (thetaSep α s) = s := tauSep_thetaSep hα s
      _ = tau α E (thetaOrbit α E s) := (tau_thetaOrbit hα hE s).symm
      _ ≤ tauSep α (thetaOrbit α E s) := tau_le_tauSep hα hE hθ0 hθlt
  have hθ_ge : thetaSep α s ≤ thetaOrbit α E s := by
    by_contra hlt'; push Not at hlt'
    have h1 := strictMonoOn_tauSep hα (⟨by linarith [Real.pi_pos], hθlt⟩)
      (thetaSep_mem_Ioo α s) hlt'
    linarith
  have hcos : Real.cos (thetaOrbit α E s) ≤ Real.cos (thetaSep α s) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨thetaSep_nonneg hs0, (thetaSep_mem_Ioo α s).2.le⟩
      ⟨hθ0, hθlt.le⟩ hθ_ge
  linarith

private lemma tendsto_tau_separatrix {α θ : ℝ} (hα : 0 < α) (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi) :
    Tendsto (fun E => tau α E θ) (𝓝[>] (2 * α)) (𝓝 (tauSep α θ)) := by
  rw [tauSep_eq_integral hα ⟨by linarith [Real.pi_pos], hθpi⟩]
  unfold tau
  have hcont_sep : ContinuousOn (fun φ => (2 * Real.sqrt α * Real.cos (φ / 2))⁻¹) (Set.Icc 0 θ) := by
    refine ContinuousOn.inv₀
      (continuous_const.mul (Real.continuous_cos.comp (continuous_id.div_const 2))).continuousOn ?_
    intro φ hφ
    have hc : 0 < Real.cos (φ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩
    have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    positivity
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun φ => (2 * Real.sqrt α * Real.cos (φ / 2))⁻¹) ?_ ?_
    (hcont_sep.intervalIntegrable_of_Icc hθ0) ?_
  · filter_upwards [self_mem_nhdsWithin] with E hE
    exact (continuous_inv_pendSpeed hα (Set.mem_Ioi.mp hE)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with E hE
    have hEgt : 2 * α < E := Set.mem_Ioi.mp hE
    refine Filter.Eventually.of_forall fun φ hφ => ?_
    rw [Set.uIoc_of_le hθ0] at hφ
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (pendSpeed_pos hα hEgt φ).le)]
    have hc : 0 < Real.cos (φ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩
    have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    have hpos : 0 < 2 * Real.sqrt α * Real.cos (φ / 2) := by positivity
    refine inv_anti₀ hpos ?_
    unfold pendSpeed
    rw [← Real.sqrt_sq hpos.le]
    apply Real.sqrt_le_sqrt
    have hsq : (2 * Real.sqrt α * Real.cos (φ / 2)) ^ 2 = 2 * (2 * α - α * (1 - Real.cos φ)) := by
      have hcos2 : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
        have := Real.cos_two_mul (φ / 2); ring_nf at this ⊢; exact this
      rw [hcos2, mul_pow, mul_pow, Real.sq_sqrt hα.le]; ring
    rw [hsq]; linarith
  · refine Filter.Eventually.of_forall fun φ hφ => ?_
    rw [Set.uIoc_of_le hθ0] at hφ
    have hc : 0 < Real.cos (φ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩
    have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    have hpos : 0 < 2 * Real.sqrt α * Real.cos (φ / 2) := by positivity
    have hsq : 2 * (2 * α - α * (1 - Real.cos φ)) = (2 * Real.sqrt α * Real.cos (φ / 2)) ^ 2 := by
      have hcos2 : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
        have := Real.cos_two_mul (φ / 2); ring_nf at this ⊢; exact this
      rw [hcos2, mul_pow, mul_pow, Real.sq_sqrt hα.le]; ring
    have hcont : ContinuousAt (fun E => (pendSpeed α E φ)⁻¹) (2 * α) := by
      refine ContinuousAt.inv₀ ?_ ?_
      · exact Real.continuous_sqrt.continuousAt.comp
          ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt)
      · unfold pendSpeed; rw [hsq, Real.sqrt_sq hpos.le]; exact hpos.ne'
    have hval : (pendSpeed α (2 * α) φ)⁻¹ = (2 * Real.sqrt α * Real.cos (φ / 2))⁻¹ := by
      unfold pendSpeed; rw [hsq, Real.sqrt_sq hpos.le]
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_pendPeriod_nhdsGT {α : ℝ} (hα : 0 < α) :
    Tendsto (pendPeriod α) (𝓝[>] (2 * α)) atTop := by
  rw [tendsto_atTop]
  intro M
  let t₀ : ℝ := max M 0 + 1
  set θ₀ : ℝ := thetaSep α t₀
  have hθ0_nn : 0 ≤ θ₀ := thetaSep_nonneg (by dsimp only [t₀]; positivity)
  have hθ0_lt : θ₀ < Real.pi := (thetaSep_mem_Ioo α t₀).2
  have htau : tauSep α θ₀ = t₀ := tauSep_thetaSep hα t₀
  have hlim := tendsto_tau_separatrix hα hθ0_nn hθ0_lt
  rw [htau] at hlim
  have ht0_gt : M / 2 < t₀ := by dsimp only [t₀]; linarith [le_max_left M 0, le_max_right M 0]
  have hev := hlim.eventually (Ioi_mem_nhds ht0_gt)
  filter_upwards [self_mem_nhdsWithin, hev] with E hE htau_gt
  have hEgt : 2 * α < E := Set.mem_Ioi.mp hE
  have h1 : tau α E θ₀ < tau α E Real.pi := strictMono_tau hα hEgt hθ0_lt
  rw [tau_pi hα hEgt] at h1
  linarith

private lemma tendsto_thetaOrbit_separatrix {α : ℝ} (hα : 0 < α) (t : ℝ) :
    Tendsto (fun E => thetaOrbit α E t) (𝓝[>] (2 * α)) (𝓝 (thetaSep α t)) := by
  suffices hnn : ∀ s : ℝ, 0 ≤ s →
      Tendsto (fun E => thetaOrbit α E s) (𝓝[>] (2 * α)) (𝓝 (thetaSep α s)) by
    cases le_or_gt 0 t with
    | inl ht0 => exact hnn t ht0
    | inr ht0 =>
      have hneg := (hnn (-t) (by linarith)).neg
      have hsep : -thetaSep α (-t) = thetaSep α t := by
        unfold thetaSep; rw [mul_neg, Real.tanh_neg, Real.arcsin_neg]; ring
      rw [hsep] at hneg
      refine hneg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with E hE
      rw [thetaOrbit_neg hα (Set.mem_Ioi.mp hE), neg_neg]
  intro s hs
  rw [Metric.tendsto_nhds]
  intro ε hε
  set θ₀ : ℝ := thetaSep α s
  have hθ0_nn : 0 ≤ θ₀ := thetaSep_nonneg hs
  have hθ0_lt : θ₀ < Real.pi := (thetaSep_mem_Ioo α s).2
  set θ₁ : ℝ := min (θ₀ + ε / 2) ((θ₀ + Real.pi) / 2)
  have hθ0_lt1 : θ₀ < θ₁ := lt_min (by linarith) (by linarith)
  have hθ1_lt : θ₁ < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hθ1_nn : 0 ≤ θ₁ := le_trans hθ0_nn hθ0_lt1.le
  have htau1_gt : s < tauSep α θ₁ := by
    rw [← tauSep_thetaSep hα s]
    exact strictMonoOn_tauSep hα (thetaSep_mem_Ioo α s) ⟨by linarith [Real.pi_pos], hθ1_lt⟩ hθ0_lt1
  have hlim := tendsto_tau_separatrix hα hθ1_nn hθ1_lt
  have hev := hlim.eventually (Ioi_mem_nhds htau1_gt)
  filter_upwards [self_mem_nhdsWithin, hev] with E hE htau_gt
  have hEgt : 2 * α < E := Set.mem_Ioi.mp hE
  have hlt1 : thetaOrbit α E s < θ₁ := by
    by_contra hge; push Not at hge
    have h1 := (strictMono_tau hα hEgt).monotone hge
    rw [tau_thetaOrbit hα hEgt] at h1
    linarith
  have hθ_nn : 0 ≤ thetaOrbit α E s := by
    by_contra hlt; push Not at hlt
    have h1 := strictMono_tau hα hEgt hlt
    rw [tau_zero, tau_thetaOrbit hα hEgt] at h1
    linarith
  have hge0 : θ₀ ≤ thetaOrbit α E s := by
    have hθ_lt : thetaOrbit α E s < Real.pi := lt_trans hlt1 hθ1_lt
    by_contra hlt; push Not at hlt
    have h1 := strictMonoOn_tauSep hα ⟨by linarith [Real.pi_pos], hθ_lt⟩ (thetaSep_mem_Ioo α s) hlt
    rw [tauSep_thetaSep hα s] at h1
    have h2 := tau_le_tauSep hα hEgt hθ_nn hθ_lt
    rw [tau_thetaOrbit hα hEgt] at h2
    linarith
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  have h1 : θ₁ ≤ θ₀ + ε / 2 := min_le_left _ _
  linarith

theorem melnikov_eventually_nonzero {α ω c : ℝ} (hα : 0 < α) (hω : 0 < ω) :
    ∃ (E : ℕ → ℝ),
      (∀ k : ℕ, 2 * α < E k) ∧
      Tendsto E atTop (𝓝 (2 * α)) ∧
      (∀ k : ℕ, ω * pendPeriod α (E k) = 2 * Real.pi * ((k : ℝ) + 1)) ∧
      (∃ K : ℕ, ∀ k ≥ K,
        ∫ t in (-(pendPeriod α (E k) / 2))..(pendPeriod α (E k) / 2),
          (1 - Real.cos (thetaOrbit α (E k) t) + c) * Real.cos (ω * t) ≠ 0) := by
  -- 1. Construct E k > 2*α with pendPeriod α (E k) = 2*π*(k+1)/ω via IVT
  have hex : ∀ k : ℕ, ∃ e > 2 * α, ω * pendPeriod α e = 2 * Real.pi * ((k : ℝ) + 1) := by
    intro k
    set target : ℝ := 2 * Real.pi * ((k : ℝ) + 1) / ω
    have ht_pos : 0 < target := by
      have := Real.pi_pos; positivity
    obtain ⟨E_hi, hE_hi_gt, hE_hi_lt⟩ : ∃ E_hi > 2 * α, pendPeriod α E_hi < target := by
      have hev1 := (tendsto_pendPeriod_atTop hα).eventually (Iio_mem_nhds ht_pos)
      have hev2 := eventually_gt_atTop (2 * α)
      obtain ⟨e, he1, he2⟩ := (hev1.and hev2).exists
      exact ⟨e, he2, he1⟩
    obtain ⟨E_lo, hE_lo_gt, hE_lo_lt, hE_lo_gt_t⟩ :
        ∃ E_lo, 2 * α < E_lo ∧ E_lo < E_hi ∧ target < pendPeriod α E_lo := by
      have hev1 := (tendsto_pendPeriod_nhdsGT hα).eventually (eventually_gt_atTop target)
      have hev2 : Set.Ioo (2 * α) E_hi ∈ 𝓝[>] (2 * α) :=
        Ioo_mem_nhdsGT hE_hi_gt
      obtain ⟨e, he1, he2⟩ := (hev1.and hev2).exists
      exact ⟨e, he2.1, he2.2, he1⟩
    have hcont : ContinuousOn (pendPeriod α) (Set.Icc E_lo E_hi) :=
      (continuousOn_pendPeriod hα).mono (fun x hx => lt_of_lt_of_le hE_lo_gt hx.1)
    have hmem : target ∈ Set.Icc (pendPeriod α E_hi) (pendPeriod α E_lo) :=
      ⟨hE_hi_lt.le, hE_lo_gt_t.le⟩
    obtain ⟨e, he_mem, he_eq⟩ := intermediate_value_Icc' hE_lo_lt.le hcont hmem
    refine ⟨e, lt_of_lt_of_le hE_lo_gt he_mem.1, ?_⟩
    rw [he_eq]; simp only [target]; field_simp [hω.ne']
  choose E hE_gt hE_per using hex
  -- 2. Show E k → 2 * α as k → ∞
  have hE_lim : Tendsto E atTop (𝓝[>] (2 * α)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall hE_gt⟩
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let M : ℝ := pendPeriod α (2 * α + δ)
    obtain ⟨N, hN⟩ := exists_nat_gt (ω * M / (2 * Real.pi))
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
    have hlt : M < pendPeriod α (E k) := by
      have h1 : pendPeriod α (E k) = 2 * Real.pi * ((k : ℝ) + 1) / ω := by
        rw [← hE_per k]; field_simp [hω.ne']
      rw [h1]
      have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hpi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
      rw [lt_div_iff₀ hω]
      have h2 : ω * M < 2 * Real.pi * (N : ℝ) := by
        rw [div_lt_iff₀ hpi] at hN; linarith
      nlinarith
    have hE_lt : E k < 2 * α + δ := by
      by_contra hge; push Not at hge
      have h1 := (strictAntiOn_pendPeriod hα).antitoneOn
        (Set.mem_Ioi.mpr (by linarith : 2 * α < 2 * α + δ)) (hE_gt k) hge
      dsimp only [M] at hlt
      linarith
    rw [Real.dist_eq, abs_of_pos (by linarith [hE_gt k])]
    linarith
  -- 3. Dominated convergence for ∫_{-T(E_k)/2}^{T(E_k)/2} (1 + cos(thetaOrbit)) * cos(ω t) dt
  set g_lim : ℝ → ℝ := fun t => (2 / (Real.cosh (Real.sqrt α * t)) ^ 2) * Real.cos (ω * t)
  set bound : ℝ → ℝ := fun t => 2 / (Real.cosh (Real.sqrt α * t)) ^ 2
  have hbound_int : Integrable bound volume := by
    have ha : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    have hdom : Integrable (fun t : ℝ => (8 : ℝ) * Real.exp (-(2 * Real.sqrt α) * |t|)) volume :=
      (integrable_exp_neg_mul_abs_real (2 * Real.sqrt α) (by positivity)).const_mul 8
    refine hdom.mono' ?_ ?_
    · exact (continuous_const.div
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2)
        (fun t => pow_ne_zero 2 (Real.cosh_pos _).ne')).aestronglyMeasurable
    · filter_upwards with t
      simp only [bound]
      rw [Real.norm_of_nonneg (by positivity)]
      have hch : Real.exp |Real.sqrt α * t| / 2 ≤ Real.cosh (Real.sqrt α * t) := by
        rw [Real.cosh_eq]
        cases le_or_gt 0 (Real.sqrt α * t) with
        | inl h => rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(Real.sqrt α * t))]
        | inr h => rw [abs_of_neg h]; linarith [Real.exp_pos (Real.sqrt α * t)]
      have hpos : 0 < Real.exp |Real.sqrt α * t| / 2 := by positivity
      calc 2 / (Real.cosh (Real.sqrt α * t)) ^ 2
          ≤ 2 / (Real.exp |Real.sqrt α * t| / 2) ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) (pow_pos hpos 2)
              (pow_le_pow_left₀ hpos.le hch 2)
        _ = 8 * Real.exp (-(2 * Real.sqrt α) * |t|) := by
            have habs : |Real.sqrt α * t| = Real.sqrt α * |t| := by
              rw [abs_mul, abs_of_pos ha]
            rw [habs, div_pow, div_div_eq_mul_div]
            have hex : Real.exp (-(2 * Real.sqrt α) * |t|) = (Real.exp (Real.sqrt α * |t|) ^ 2)⁻¹ := by
              rw [show -(2 * Real.sqrt α) * |t| = -(2 * (Real.sqrt α * |t|)) by ring, Real.exp_neg,
                show (2 : ℝ) * (Real.sqrt α * |t|) = ((2 : ℕ) : ℝ) * (Real.sqrt α * |t|) by norm_num,
                Real.exp_nat_mul]
            rw [hex]; ring
  set F_seq : ℕ → ℝ → ℝ := fun k t =>
    (Set.Ioc (-(pendPeriod α (E k) / 2)) (pendPeriod α (E k) / 2)).indicator
      (fun t => (1 + Real.cos (thetaOrbit α (E k) t)) * Real.cos (ω * t)) t
  have hlim_int : Tendsto (fun k => ∫ t : ℝ, F_seq k t) atTop (𝓝 (∫ t : ℝ, g_lim t)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro k
      have hcont : Continuous (fun t => (1 + Real.cos (thetaOrbit α (E k) t)) * Real.cos (ω * t)) :=
        (continuous_const.add (Real.continuous_cos.comp (continuous_thetaOrbit hα (hE_gt k)))).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      exact hcont.aestronglyMeasurable.indicator measurableSet_Ioc
    · intro k
      refine Filter.Eventually.of_forall fun t => ?_
      simp only [F_seq]
      by_cases ht : t ∈ Set.Ioc (-(pendPeriod α (E k) / 2)) (pendPeriod α (E k) / 2)
      · rw [Set.indicator_of_mem ht, Real.norm_eq_abs, abs_mul]
        have hnn : 0 ≤ 1 + Real.cos (thetaOrbit α (E k) t) := by
          linarith [Real.neg_one_le_cos (thetaOrbit α (E k) t)]
        rw [abs_of_nonneg hnn]
        have habs_t : |t| ≤ pendPeriod α (E k) / 2 := abs_le.mpr ⟨ht.1.le, ht.2⟩
        calc (1 + Real.cos (thetaOrbit α (E k) t)) * |Real.cos (ω * t)|
            ≤ (1 + Real.cos (thetaOrbit α (E k) t)) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hnn
          _ = 1 + Real.cos (thetaOrbit α (E k) t) := mul_one _
          _ ≤ bound t := one_add_cos_thetaOrbit_le hα (hE_gt k) habs_t
      · rw [Set.indicator_of_notMem ht, norm_zero]
        exact by unfold bound; positivity
    · refine Filter.Eventually.of_forall fun t => ?_
      have hT_top : Tendsto (fun k => pendPeriod α (E k) / 2) atTop atTop :=
        ((tendsto_pendPeriod_nhdsGT hα).comp hE_lim).atTop_div_const (by norm_num)
      have hev_mem : ∀ᶠ k in atTop, t ∈ Set.Ioc (-(pendPeriod α (E k) / 2)) (pendPeriod α (E k) / 2) := by
        filter_upwards [hT_top.eventually (eventually_gt_atTop |t|)] with k hk
        have h1 := abs_lt.mp hk
        exact ⟨h1.1, h1.2.le⟩
      have hθ_lim : Tendsto (fun k => thetaOrbit α (E k) t) atTop (𝓝 (thetaSep α t)) :=
        (tendsto_thetaOrbit_separatrix hα t).comp hE_lim
      have hval_lim : Tendsto (fun k => (1 + Real.cos (thetaOrbit α (E k) t)) * Real.cos (ω * t))
          atTop (𝓝 (g_lim t)) := by
        have h1 := ((Real.continuous_cos.continuousAt.tendsto.comp hθ_lim).const_add 1).mul_const
          (Real.cos (ω * t))
        simpa [g_lim, one_add_cos_thetaSep] using h1
      refine hval_lim.congr' ?_
      filter_upwards [hev_mem] with k hk
      simp [F_seq, Set.indicator_of_mem hk]
  -- 4. Relate ∫ F_seq k to the Melnikov intervalIntegral!
  have hpos := integral_two_div_cosh_sq_mul_cos_pos α ω hα hω
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hlim_int.eventually (Ioi_mem_nhds hpos))
  refine ⟨E, hE_gt, hE_lim.mono_right nhdsWithin_le_nhds, hE_per, K, fun k hk => ?_⟩
  have hTk_pos : 0 < pendPeriod α (E k) := pendPeriod_pos hα (hE_gt k)
  have hle_T : -(pendPeriod α (E k) / 2) ≤ pendPeriod α (E k) / 2 := by linarith
  have hF_eq : ∫ t : ℝ, F_seq k t =
      ∫ t in (-(pendPeriod α (E k) / 2))..(pendPeriod α (E k) / 2),
        (1 + Real.cos (thetaOrbit α (E k) t)) * Real.cos (ω * t) := by
    rw [intervalIntegral.integral_of_le hle_T,
      MeasureTheory.integral_indicator measurableSet_Ioc]
  have hconst_zero :
      ∫ t in (-(pendPeriod α (E k) / 2))..(pendPeriod α (E k) / 2),
        (2 + c) * Real.cos (ω * t) = 0 := by
    have hd : ∀ t ∈ Set.uIcc (-(pendPeriod α (E k) / 2)) (pendPeriod α (E k) / 2),
        HasDerivAt (fun s => (2 + c) / ω * Real.sin (ω * s)) ((2 + c) * Real.cos (ω * t)) t := by
      intro t _
      have h1 := (Real.hasDerivAt_sin (ω * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul ω)
      refine (h1.const_mul ((2 + c) / ω)).congr_deriv ?_
      field_simp [hω.ne']
    have hcont : Continuous (fun t => (2 + c) * Real.cos (ω * t)) :=
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    have harg1 : ω * (pendPeriod α (E k) / 2) = ((k + 1 : ℕ) : ℝ) * Real.pi := by
      have := hE_per k; push_cast; linarith
    have harg2 : ω * (-(pendPeriod α (E k) / 2)) = -(((k + 1 : ℕ) : ℝ) * Real.pi) := by
      have := hE_per k; push_cast; linarith
    rw [harg1, harg2, Real.sin_neg, Real.sin_nat_mul_pi]
    ring
  have hrel :
      (∫ t in (-(pendPeriod α (E k) / 2))..(pendPeriod α (E k) / 2),
        (1 - Real.cos (thetaOrbit α (E k) t) + c) * Real.cos (ω * t)) =
      -(∫ t : ℝ, F_seq k t) := by
    rw [hF_eq]
    have hcont1 : Continuous (fun t => (2 + c) * Real.cos (ω * t)) :=
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hcont2 : Continuous (fun t => (1 + Real.cos (thetaOrbit α (E k) t)) * Real.cos (ω * t)) :=
      (continuous_const.add (Real.continuous_cos.comp (continuous_thetaOrbit hα (hE_gt k)))).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hfun : (fun t => (1 - Real.cos (thetaOrbit α (E k) t) + c) * Real.cos (ω * t)) =
        (fun t => (2 + c) * Real.cos (ω * t) -
          (1 + Real.cos (thetaOrbit α (E k) t)) * Real.cos (ω * t)) := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
      (hcont2.intervalIntegrable _ _), hconst_zero, zero_sub]
  rw [hrel]
  linarith [hK k hk]


/-! ### Section 6: 1D Fourier uniqueness and Order-0 reduction on `U_+` -/

private lemma eq_zero_of_continuous_nonneg_integral_zero {a b : ℝ} (hab : a < b)
    {h : ℝ → ℝ} (hcont : Continuous h) (hnn : ∀ x, 0 ≤ h x)
    (hint : ∫ x in a..b, h x = 0) : ∀ x ∈ Set.Icc a b, h x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hpos : 0 < h x₀ := lt_of_le_of_ne (hnn x₀) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (h x₀ / 2) (by linarith)
  set c : ℝ := max a (x₀ - δ / 2)
  set d : ℝ := min b (x₀ + δ / 2)
  have hcd : c < d := by
    simp only [c, d, max_lt_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith [hx₀.2, hδ]⟩, ⟨by linarith [hx₀.1, hδ], by linarith⟩⟩
  have hac : a ≤ c := le_max_left _ _
  have hdb : d ≤ b := min_le_left _ _
  have hge_half : ∀ x ∈ Set.Icc c d, h x₀ / 2 ≤ h x := by
    intro x hx
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : x₀ - δ / 2 ≤ c := le_max_right _ _
      have h2 : d ≤ x₀ + δ / 2 := min_le_right _ _
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hd := hball hdist
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hi_cd : (d - c) * (h x₀ / 2) ≤ ∫ x in c..d, h x := by
    have h1 := intervalIntegral.integral_mono_on hcd.le
      (intervalIntegrable_const (μ := volume)) (hcont.intervalIntegrable _ _) hge_half
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hi_ac : 0 ≤ ∫ x in a..c, h x :=
    intervalIntegral.integral_nonneg hac (fun x _ => hnn x)
  have hi_db : 0 ≤ ∫ x in d..b, h x :=
    intervalIntegral.integral_nonneg hdb (fun x _ => hnn x)
  have hsplit : ∫ x in a..b, h x =
      (∫ x in a..c, h x) + (∫ x in c..d, h x) + (∫ x in d..b, h x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hstrict : 0 < (d - c) * (h x₀ / 2) := mul_pos (by linarith) (by linarith)
  linarith

private lemma integral_exp_neg_I_mul_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(Complex.I * (n : ℂ) * (t : ℂ))) = 0 := by
  have hne : -(Complex.I * (n : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn))
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s : ℝ => (-(Complex.I * (n : ℂ)))⁻¹ *
        Complex.exp (-(Complex.I * (n : ℂ) * (s : ℂ))))
        (Complex.exp (-(Complex.I * (n : ℂ) * (t : ℂ)))) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => -(Complex.I * (n : ℂ) * (s : ℂ)))
        (-(Complex.I * (n : ℂ))) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      exact ((h1.const_mul (Complex.I * (n : ℂ))).neg).congr_deriv (by ring)
    have he := (Complex.hasDerivAt_exp _).comp t hlin
    refine (he.const_mul (-(Complex.I * (n : ℂ)))⁻¹).congr_deriv ?_
    field_simp [hne]
  have hcont : Continuous (fun s : ℝ => Complex.exp (-(Complex.I * (n : ℂ) * (s : ℂ)))) :=
    Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  have h2pi : Complex.exp (-(Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ))) = 1 := by
    have : -(Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  rw [h2pi]; simp

private lemma eq_zero_of_fourier_eq_zero {f : ℝ → ℂ} (hcont : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi))
    (hcoeff : ∀ n : ℤ, ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
      f t * Complex.exp (-(Complex.I * (n : ℂ) * (t : ℂ))) = 0) :
    ∀ t : ℝ, f t = 0 := by
  have h02pi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
  have hT : Fact (0 < 2 * Real.pi - 0) := ⟨by linarith⟩
  have hfc : ∀ n : ℤ, fourierCoeffOn h02pi f n = 0 := by
    intro n
    rw [fourierCoeffOn_eq_integral]
    have hfun : ∀ x : ℝ,
        fourier (-n) (x : AddCircle (2 * Real.pi - 0)) • f x =
          f x * Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ))) := by
      intro x
      rw [smul_eq_mul, mul_comm, fourier_coe_apply]
      congr 1; congr 1
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (by linarith [Real.pi_pos] : (2 * Real.pi : ℝ) ≠ 0)
      push_cast
      field_simp [hpi]
      ring
    simp_rw [hfun, hcoeff n, smul_zero]
  have hL2 : MemLp f 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcont.continuousOn (s := Set.Icc 0 (2 * Real.pi)))
    exact MemLp.of_bound hcont.aestronglyMeasurable C
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun x hx => hC x (Set.Ioc_subset_Icc_self hx)))
  have hpars := tsum_sq_fourierCoeffOn h02pi hL2
  simp_rw [hfc, norm_zero, zero_pow (by norm_num : 2 ≠ 0), tsum_zero] at hpars
  have hint_zero : ∫ x in (0 : ℝ)..(2 * Real.pi), ‖f x‖ ^ 2 = 0 := by
    rw [sub_zero, smul_eq_mul] at hpars
    rcases mul_eq_zero.mp hpars.symm with h | h
    · exact absurd h (inv_ne_zero h02pi.ne')
    · exact h
  have hzero_Icc : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), f x = 0 := by
    intro x hx
    have hsq := eq_zero_of_continuous_nonneg_integral_zero h02pi
      (hcont.norm.pow 2) (fun y => sq_nonneg _) hint_zero x hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  intro t
  set k : ℤ := ⌊t / (2 * Real.pi)⌋
  have hmem : t - (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have h1 := Int.floor_le (t / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one (t / (2 * Real.pi))
    constructor
    · have := (le_div_iff₀ h02pi).mp h1; linarith
    · have := (div_lt_iff₀ h02pi).mp h2; linarith
  have hper_k : f (t - (k : ℝ) * (2 * Real.pi)) = f t := by
    have := hper.int_mul (-k) t
    simpa [sub_eq_add_neg, mul_comm] using this
  rw [← hper_k]
  exact hzero_Icc _ hmem

private lemma eq_const_of_fourier_ne_zero_eq_zero {f : ℝ → ℂ} (hcont : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi))
    (hcoeff : ∀ n : ℤ, n ≠ 0 → ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
      f t * Complex.exp (-(Complex.I * (n : ℂ) * (t : ℂ))) = 0) :
    ∀ t : ℝ, f t = f 0 := by
  set c : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi), f t
  have hdiff : ∀ t : ℝ, f t - c = 0 := by
    refine eq_zero_of_fourier_eq_zero (hcont.sub continuous_const)
      (fun t => by simp [hper t]) (fun n => ?_)
    have hec : Continuous (fun t : ℝ => Complex.exp (-(Complex.I * (n : ℂ) * (t : ℂ)))) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
    have hfun : (fun t : ℝ => (f t - c) * Complex.exp (-(Complex.I * (n : ℂ) * (t : ℂ)))) =
        (fun t : ℝ => f t * Complex.exp (-(Complex.I * (n : ℂ) * (t : ℂ))) -
          c * Complex.exp (-(Complex.I * (n : ℂ) * (t : ℂ)))) := by ext t; ring
    have hi1 : IntervalIntegrable (fun t : ℝ => f t * Complex.exp (-(Complex.I * (n : ℂ) * (t : ℂ))))
        volume 0 (2 * Real.pi) := (hcont.mul hec).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ => c * Complex.exp (-(Complex.I * (n : ℂ) * (t : ℂ))))
        volume 0 (2 * Real.pi) := (continuous_const.mul hec).intervalIntegrable _ _
    rw [hfun, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
    by_cases hn : n = 0
    · subst hn
      simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one,
        intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      simp only [c]
      have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (by linarith [Real.pi_pos] : (2 * Real.pi : ℝ) ≠ 0)
      field_simp [hpi]
      ring
    · rw [hcoeff n hn, integral_exp_neg_I_mul_zero hn, mul_zero, sub_zero]
  intro t
  have h1 := sub_eq_zero.mp (hdiff t)
  have h2 := sub_eq_zero.mp (hdiff 0)
  rw [h1, h2]

private lemma periodic_integral_mul_exp_shift {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (n : ℤ) (a : ℝ) :
    ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
      f (t + a) * Complex.exp (-(Complex.I * (n : ℂ) * (t : ℂ))) =
    Complex.exp (Complex.I * (n : ℂ) * (a : ℂ)) *
      ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
        f t * Complex.exp (-(Complex.I * (n : ℂ) * (t : ℂ))) := by
  have hfun : (fun t : ℝ => f (t + a) * Complex.exp (-(Complex.I * (n : ℂ) * (t : ℂ)))) =
      (fun t : ℝ => Complex.exp (Complex.I * (n : ℂ) * (a : ℂ)) *
        (f (t + a) * Complex.exp (-(Complex.I * (n : ℂ) * ((t + a : ℝ) : ℂ))))) := by
    ext t
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hfun, intervalIntegral.integral_const_mul]
  congr 1
  set g : ℝ → ℂ := fun t => f t * Complex.exp (-(Complex.I * (n : ℂ) * (t : ℂ)))
  have hper_g : Function.Periodic g (2 * Real.pi) := by
    intro t
    simp only [g, hper t]
    congr 1
    have hrew : -(Complex.I * (n : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ)) =
        -(Complex.I * (n : ℂ) * (t : ℂ)) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hrew, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  change ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi), g (t + a) = ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi), g t
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) a]
  simpa [zero_add] using hper_g.intervalIntegral_add_eq a 0

private lemma order_zero_reduction {α : ℝ} (hα : 0 < α) {F₀ : PhaseSpace → ℝ}
    (hF₀ : AnalyticOnNhd ℝ F₀ Set.univ)
    (hper : IsAnglePeriodic F₀)
    (hpb : ∀ x : PhaseSpace, poissonBracket F₀ (H0 α) x = 0) :
    ∀ x : PhaseSpace, 0 < x.1 1 →
      2 * α < (x.1 1) ^ 2 / 2 + α * (1 - Real.cos (x.2 1)) →
      F₀ x = F₀ (mkVec (x.1 0) (Real.sqrt (2 * ((x.1 1) ^ 2 / 2 + α * (1 - Real.cos (x.2 1)))))
        (x.1 2), 0) := by
  have hF0_cont : Continuous F₀ := continuousOn_univ.mp hF₀.continuousOn
  have horb : ∀ (I₁ E I₃ θ₁ θ₃ t : ℝ), 2 * α < E →
      F₀ (mkVec I₁ (actionOrbit α E t) I₃, mkVec (θ₁ + I₁ * t) (thetaOrbit α E t) (θ₃ + t)) =
      F₀ (mkVec I₁ (Real.sqrt (2 * E)) I₃, mkVec θ₁ 0 θ₃) := by
    intro I₁ E I₃ θ₁ θ₃ t hE
    set γ : ℝ → PhaseSpace := fun s =>
      (mkVec I₁ (actionOrbit α E s) I₃, mkVec (θ₁ + I₁ * s) (thetaOrbit α E s) (θ₃ + s))
    have hderiv : ∀ s : ℝ, HasDerivAt (fun u => F₀ (γ u)) 0 s := by
      intro s
      have h1 : HasDerivAt (fun u : ℝ => θ₁ + I₁ * u) I₁ s := by
        simpa using ((hasDerivAt_id s).const_mul I₁).const_add θ₁
      have h3 : HasDerivAt (fun u : ℝ => θ₃ + u) 1 s :=
        (hasDerivAt_id s).const_add θ₃
      have hγ : HasDerivAt γ
          (mkVec 0 (-α * Real.sin (thetaOrbit α E s)) 0,
           mkVec I₁ (actionOrbit α E s) 1) s :=
        (hasDerivAt_mkVec (hasDerivAt_const s I₁) (hasDerivAt_actionOrbit hα hE s)
          (hasDerivAt_const s I₃)).prodMk
          (hasDerivAt_mkVec h1 (hasDerivAt_thetaOrbit hα hE s) h3)
      have hc := hasDerivAt_comp_phase (hF₀ (γ s) (Set.mem_univ _)).differentiableAt hγ
      refine hc.congr_deriv ?_
      have hpb_s := hpb (γ s)
      rw [poissonBracket_H0] at hpb_s
      simp only [Fin.sum_univ_three, mkVec_0, mkVec_1, mkVec_2] at hpb_s ⊢
      have hγI0 : (γ s).1 0 = I₁ := by simp [γ]
      have hγI1 : (γ s).1 1 = actionOrbit α E s := by simp [γ]
      have hγT1 : (γ s).2 1 = thetaOrbit α E s := by simp [γ]
      rw [hγI0, hγI1, hγT1] at hpb_s
      linarith
    have hconst := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
      (fun s => (hderiv s).deriv) t 0
    simpa [γ, actionOrbit_zero hα hE, thetaOrbit_zero hα hE] using hconst
  have hshift : ∀ (I₁ E I₃ θ₁ θ₃ : ℝ), 2 * α < E →
      F₀ (mkVec I₁ (Real.sqrt (2 * E)) I₃, mkVec (θ₁ + I₁ * pendPeriod α E) 0 (θ₃ + pendPeriod α E)) =
      F₀ (mkVec I₁ (Real.sqrt (2 * E)) I₃, mkVec θ₁ 0 θ₃) := by
    intro I₁ E I₃ θ₁ θ₃ hE
    have h1 := horb I₁ E I₃ θ₁ θ₃ (pendPeriod α E) hE
    have ha : actionOrbit α E (pendPeriod α E) = Real.sqrt (2 * E) := by
      have := actionOrbit_add_period hα hE 0
      rw [zero_add, actionOrbit_zero hα hE] at this; exact this
    have hθ : thetaOrbit α E (pendPeriod α E) = 2 * Real.pi := by
      have := thetaOrbit_add_period hα hE 0
      rw [zero_add, thetaOrbit_zero hα hE, zero_add] at this; exact this
    rw [ha, hθ] at h1
    have hvec : mkVec (θ₁ + I₁ * pendPeriod α E) (2 * Real.pi) (θ₃ + pendPeriod α E) =
        mkVec (θ₁ + I₁ * pendPeriod α E) 0 (θ₃ + pendPeriod α E) + Pi.single 1 (2 * Real.pi) := by
      ext j; fin_cases j <;> simp
    rw [hvec, isAnglePeriodic_apply hper] at h1
    exact h1
  set C : ℤ → ℤ → ℝ → ℝ → ℝ → ℂ := fun m n I₁ E I₃ =>
    ∫ θ₁ : ℝ in (0 : ℝ)..(2 * Real.pi),
      (∫ θ₃ : ℝ in (0 : ℝ)..(2 * Real.pi),
        (F₀ (mkVec I₁ (Real.sqrt (2 * E)) I₃, mkVec θ₁ 0 θ₃) : ℂ) *
          Complex.exp (-(Complex.I * (n : ℂ) * (θ₃ : ℂ)))) *
        Complex.exp (-(Complex.I * (m : ℂ) * (θ₁ : ℂ)))
  have hC_mul : ∀ (m n : ℤ) (I₁ E I₃ : ℝ), 2 * α < E →
      (1 - Complex.exp (Complex.I * ((m : ℂ) * (I₁ : ℂ) + (n : ℂ)) * (pendPeriod α E : ℂ))) *
        C m n I₁ E I₃ = 0 := by
    intro m n I₁ E I₃ hE
    have hper3 : ∀ θ₁ : ℝ, Function.Periodic
        (fun θ₃ : ℝ => (F₀ (mkVec I₁ (Real.sqrt (2 * E)) I₃, mkVec θ₁ 0 θ₃) : ℂ)) (2 * Real.pi) := by
      intro θ₁ θ₃
      dsimp only
      have hvec : mkVec θ₁ 0 (θ₃ + 2 * Real.pi) = mkVec θ₁ 0 θ₃ + Pi.single 2 (2 * Real.pi) := by
        ext j; fin_cases j <;> simp
      rw [hvec, isAnglePeriodic_apply hper]
    have hper1 : Function.Periodic
        (fun θ₁ : ℝ => ∫ θ₃ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (F₀ (mkVec I₁ (Real.sqrt (2 * E)) I₃, mkVec θ₁ 0 θ₃) : ℂ) *
            Complex.exp (-(Complex.I * (n : ℂ) * (θ₃ : ℂ)))) (2 * Real.pi) := by
      intro θ₁
      dsimp only
      refine intervalIntegral.integral_congr fun θ₃ _ => ?_
      have hvec : mkVec (θ₁ + 2 * Real.pi) 0 θ₃ = mkVec θ₁ 0 θ₃ + Pi.single 0 (2 * Real.pi) := by
        ext j; fin_cases j <;> simp
      rw [hvec, isAnglePeriodic_apply hper]
    have hinner : ∀ θ₁ : ℝ,
        (∫ θ₃ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (F₀ (mkVec I₁ (Real.sqrt (2 * E)) I₃, mkVec (θ₁ + I₁ * pendPeriod α E) 0 θ₃) : ℂ) *
            Complex.exp (-(Complex.I * (n : ℂ) * (θ₃ : ℂ)))) =
        Complex.exp (-(Complex.I * (n : ℂ) * (pendPeriod α E : ℂ))) *
          (∫ θ₃ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (F₀ (mkVec I₁ (Real.sqrt (2 * E)) I₃, mkVec θ₁ 0 θ₃) : ℂ) *
              Complex.exp (-(Complex.I * (n : ℂ) * (θ₃ : ℂ)))) := by
      intro θ₁
      have h1 := periodic_integral_mul_exp_shift (hper3 (θ₁ + I₁ * pendPeriod α E)) n (pendPeriod α E)
      have h2 : ∀ θ₃ : ℝ,
          F₀ (mkVec I₁ (Real.sqrt (2 * E)) I₃, mkVec (θ₁ + I₁ * pendPeriod α E) 0 (θ₃ + pendPeriod α E)) =
          F₀ (mkVec I₁ (Real.sqrt (2 * E)) I₃, mkVec θ₁ 0 θ₃) :=
        fun θ₃ => hshift I₁ E I₃ θ₁ θ₃ hE
      simp_rw [h2] at h1
      have hmul := congr_arg (fun z => Complex.exp (-(Complex.I * (n : ℂ) * (pendPeriod α E : ℂ))) * z) h1
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul] at hmul
      exact hmul.symm
    have houter := periodic_integral_mul_exp_shift hper1 m (I₁ * pendPeriod α E)
    simp_rw [hinner, mul_assoc, intervalIntegral.integral_const_mul] at houter
    have hmul := congr_arg (fun z => Complex.exp (Complex.I * (n : ℂ) * (pendPeriod α E : ℂ)) * z) houter
    rw [← mul_assoc, ← Complex.exp_add,
      show Complex.I * (n : ℂ) * (pendPeriod α E : ℂ) + -(Complex.I * ((n : ℂ) * (pendPeriod α E : ℂ))) = 0 by ring,
      Complex.exp_zero, one_mul, ← mul_assoc, ← Complex.exp_add] at hmul
    have hexp : Complex.I * (n : ℂ) * (pendPeriod α E : ℂ) +
        Complex.I * ((m : ℂ) * ((I₁ * pendPeriod α E : ℝ) : ℂ)) =
        Complex.I * ((m : ℂ) * (I₁ : ℂ) + (n : ℂ)) * (pendPeriod α E : ℂ) := by
      push_cast; ring
    rw [hexp] at hmul
    simp only [← mul_assoc] at hmul
    have hsub : C m n I₁ E I₃ -
        Complex.exp (Complex.I * ((m : ℂ) * (I₁ : ℂ) + (n : ℂ)) * (pendPeriod α E : ℂ)) *
          C m n I₁ E I₃ = 0 := sub_eq_zero.mpr (by simpa only [C, ← mul_assoc] using hmul)
    linear_combination hsub
  have hC_cont_I1 : ∀ (m n : ℤ) (E I₃ : ℝ), Continuous (fun I₁ => C m n I₁ E I₃) := by
    intro m n E I₃
    have hcont3 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        (F₀ (mkVec p.1.1 (Real.sqrt (2 * E)) I₃, mkVec p.1.2 0 p.2) : ℂ) *
          Complex.exp (-(Complex.I * (n : ℂ) * (p.2 : ℂ)))) := by
      refine (Complex.continuous_ofReal.comp (hF0_cont.comp ?_)).mul
        (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).neg))
      unfold mkVec
      exact ((((continuous_fst.comp continuous_fst).smul continuous_const).add continuous_const).add continuous_const).prodMk
        ((((continuous_snd.comp continuous_fst).smul continuous_const).add continuous_const).add
          (continuous_snd.smul continuous_const))
    have hinner_cont : Continuous (fun q : ℝ × ℝ =>
        ∫ θ₃ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (F₀ (mkVec q.1 (Real.sqrt (2 * E)) I₃, mkVec q.2 0 θ₃) : ℂ) *
            Complex.exp (-(Complex.I * (n : ℂ) * (θ₃ : ℂ)))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont3 0 (2 * Real.pi)
    have hcont1 : Continuous (fun q : ℝ × ℝ =>
        (∫ θ₃ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (F₀ (mkVec q.1 (Real.sqrt (2 * E)) I₃, mkVec q.2 0 θ₃) : ℂ) *
            Complex.exp (-(Complex.I * (n : ℂ) * (θ₃ : ℂ)))) *
          Complex.exp (-(Complex.I * (m : ℂ) * (q.2 : ℂ)))) :=
      hinner_cont.mul (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).neg))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont1 0 (2 * Real.pi)
  have hC_cont_E : ∀ (m n : ℤ) (I₁ I₃ : ℝ), Continuous (fun E => C m n I₁ E I₃) := by
    intro m n I₁ I₃
    have hcont3 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        (F₀ (mkVec I₁ (Real.sqrt (2 * p.1.1)) I₃, mkVec p.1.2 0 p.2) : ℂ) *
          Complex.exp (-(Complex.I * (n : ℂ) * (p.2 : ℂ)))) := by
      refine (Complex.continuous_ofReal.comp (hF0_cont.comp ?_)).mul
        (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).neg))
      unfold mkVec
      exact ((continuous_const.add ((Real.continuous_sqrt.comp (continuous_const.mul
        (continuous_fst.comp continuous_fst))).smul continuous_const)).add continuous_const).prodMk
        ((((continuous_snd.comp continuous_fst).smul continuous_const).add continuous_const).add
          (continuous_snd.smul continuous_const))
    have hinner_cont : Continuous (fun q : ℝ × ℝ =>
        ∫ θ₃ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (F₀ (mkVec I₁ (Real.sqrt (2 * q.1)) I₃, mkVec q.2 0 θ₃) : ℂ) *
            Complex.exp (-(Complex.I * (n : ℂ) * (θ₃ : ℂ)))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont3 0 (2 * Real.pi)
    have hcont1 : Continuous (fun q : ℝ × ℝ =>
        (∫ θ₃ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (F₀ (mkVec I₁ (Real.sqrt (2 * q.1)) I₃, mkVec q.2 0 θ₃) : ℂ) *
            Complex.exp (-(Complex.I * (n : ℂ) * (θ₃ : ℂ)))) *
          Complex.exp (-(Complex.I * (m : ℂ) * (q.2 : ℂ)))) :=
      hinner_cont.mul (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).neg))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont1 0 (2 * Real.pi)
  have hC_zero : ∀ (m n : ℤ) (I₁ E I₃ : ℝ), 2 * α < E → (m ≠ 0 ∨ n ≠ 0) →
      C m n I₁ E I₃ = 0 := by
    intro m n I₁ E I₃ hE hmn
    by_cases hm : m ≠ 0
    · have hd : Dense {y : ℝ | C m n y E I₃ = 0} := by
        rw [Metric.dense_iff]
        intro y r hr
        have hTpos : 0 < pendPeriod α E := pendPeriod_pos hα hE
        have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
        set step : ℝ := min (r / 2) (Real.pi / (|(m : ℝ)| * pendPeriod α E))
        have hstep_pos : 0 < step := by
          have : 0 < |(m : ℝ)| := abs_pos.mpr hmR
          have := Real.pi_pos
          exact lt_min (by linarith) (by positivity)
        have hchoose : ∃ y' ∈ Metric.ball y r,
            Complex.exp (Complex.I * ((m : ℂ) * (y' : ℂ) + (n : ℂ)) * (pendPeriod α E : ℂ)) ≠ 1 := by
          by_cases h0 : Complex.exp (Complex.I * ((m : ℂ) * (y : ℂ) + (n : ℂ)) * (pendPeriod α E : ℂ)) = 1
          · refine ⟨y + step, ?_, ?_⟩
            · rw [Metric.mem_ball, Real.dist_eq, show y + step - y = step by ring,
                abs_of_pos hstep_pos]
              exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
            · intro h1
              have hdiv : Complex.exp (Complex.I * ((m : ℂ) * (step : ℂ)) * (pendPeriod α E : ℂ)) = 1 := by
                have hadd : Complex.I * ((m : ℂ) * ((y + step : ℝ) : ℂ) + (n : ℂ)) * (pendPeriod α E : ℂ) =
                    Complex.I * ((m : ℂ) * (y : ℂ) + (n : ℂ)) * (pendPeriod α E : ℂ) +
                    Complex.I * ((m : ℂ) * (step : ℂ)) * (pendPeriod α E : ℂ) := by
                  push_cast; ring
                rw [hadd, Complex.exp_add, h0, one_mul] at h1
                exact h1
              obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdiv
              have hre : (m : ℝ) * step * pendPeriod α E = k * (2 * Real.pi) := by
                have hrew : Complex.I * ((m : ℂ) * (step : ℂ)) * (pendPeriod α E : ℂ) =
                    (((m : ℝ) * step * pendPeriod α E : ℝ) : ℂ) * Complex.I := by
                  push_cast; ring
                have hrew2 : (k : ℂ) * (2 * Real.pi * Complex.I) =
                    (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
                  push_cast; ring
                rw [hrew, hrew2] at hk
                have him := congr_arg Complex.im hk
                simpa using him
              have habs_lt : |(m : ℝ) * step * pendPeriod α E| < 2 * Real.pi := by
                rw [abs_mul, abs_mul, abs_of_pos hstep_pos, abs_of_pos hTpos]
                have hle : step ≤ Real.pi / (|(m : ℝ)| * pendPeriod α E) := min_le_right _ _
                have hden : 0 < |(m : ℝ)| * pendPeriod α E := mul_pos (abs_pos.mpr hmR) hTpos
                have hle2 : |(m : ℝ)| * step * pendPeriod α E ≤ Real.pi := by
                  have := mul_le_mul_of_nonneg_left hle hden.le
                  rw [mul_div_cancel₀ _ hden.ne'] at this
                  linarith
                linarith [Real.pi_pos]
              have hk0 : k = 0 := by
                rw [hre, abs_mul, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)] at habs_lt
                have hlt1 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
                have hlt1' : |k| < 1 := by exact_mod_cast hlt1
                exact abs_lt.mp hlt1' |> fun ⟨h1, h2⟩ => by omega
              rw [hk0, Int.cast_zero, zero_mul] at hre
              exact mul_ne_zero (mul_ne_zero hmR hstep_pos.ne') hTpos.ne' hre
          · exact ⟨y, Metric.mem_ball_self hr, h0⟩
        obtain ⟨y', hy'_ball, hy'_ne⟩ := hchoose
        refine ⟨y', hy'_ball, ?_⟩
        have hmul := hC_mul m n y' E I₃ hE
        rcases mul_eq_zero.mp hmul with h | h
        · exact absurd (sub_eq_zero.mp h).symm hy'_ne
        · exact h
      have hclosed : IsClosed {y : ℝ | C m n y E I₃ = 0} :=
        isClosed_eq (hC_cont_I1 m n E I₃) continuous_const
      have huniv : {y : ℝ | C m n y E I₃ = 0} = Set.univ := by
        rw [← hclosed.closure_eq, hd.closure_eq]
      exact Set.eq_univ_iff_forall.mp huniv I₁
    · push Not at hm; subst hm
      have hn : n ≠ 0 := hmn.resolve_left (not_not.mpr rfl)
      have hclosed : IsClosed {e : ℝ | C 0 n I₁ e I₃ = 0} :=
        isClosed_eq (hC_cont_E 0 n I₁ I₃) continuous_const
      have hmem_cl : E ∈ closure {e : ℝ | C 0 n I₁ e I₃ = 0} := by
        rw [Metric.mem_closure_iff]
        intro r hr
        have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
        have hcontT := (continuousOn_pendPeriod hα E hE).continuousAt (isOpen_Ioi.mem_nhds hE)
        obtain ⟨δ, hδ, hballT⟩ := Metric.continuousAt_iff.mp hcontT
          (Real.pi / |(n : ℝ)|) (div_pos Real.pi_pos (abs_pos.mpr hnR))
        set e' : ℝ := E + min (r / 2) (δ / 2)
        have he'_gt : E < e' := by
          have : 0 < min (r / 2) (δ / 2) := lt_min (by linarith) (by linarith)
          linarith
        have he'_mem : 2 * α < e' := lt_trans hE he'_gt
        have hchoose : ∃ e ∈ Metric.ball E r, 2 * α < e ∧
            Complex.exp (Complex.I * ((0 : ℂ) * (I₁ : ℂ) + (n : ℂ)) * (pendPeriod α e : ℂ)) ≠ 1 := by
          by_cases h0 : Complex.exp (Complex.I * ((0 : ℂ) * (I₁ : ℂ) + (n : ℂ)) * (pendPeriod α E : ℂ)) = 1
          · refine ⟨e', ?_, he'_mem, ?_⟩
            · rw [Metric.mem_ball, Real.dist_eq, show e' - E = min (r / 2) (δ / 2) by ring,
                abs_of_pos (lt_min (by linarith) (by linarith))]
              exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
            · intro h1
              have hdiv : Complex.exp (Complex.I * (n : ℂ) * ((pendPeriod α e' - pendPeriod α E : ℝ) : ℂ)) = 1 := by
                have hadd : Complex.I * ((0 : ℂ) * (I₁ : ℂ) + (n : ℂ)) * (pendPeriod α e' : ℂ) =
                    Complex.I * ((0 : ℂ) * (I₁ : ℂ) + (n : ℂ)) * (pendPeriod α E : ℂ) +
                    Complex.I * (n : ℂ) * ((pendPeriod α e' - pendPeriod α E : ℝ) : ℂ) := by
                  push_cast; ring
                rw [hadd, Complex.exp_add, h0, one_mul] at h1
                exact h1
              obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdiv
              have hre : (n : ℝ) * (pendPeriod α e' - pendPeriod α E) = k * (2 * Real.pi) := by
                have hrew : Complex.I * (n : ℂ) * ((pendPeriod α e' - pendPeriod α E : ℝ) : ℂ) =
                    (((n : ℝ) * (pendPeriod α e' - pendPeriod α E) : ℝ) : ℂ) * Complex.I := by
                  push_cast; ring
                have hrew2 : (k : ℂ) * (2 * Real.pi * Complex.I) =
                    (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
                  push_cast; ring
                rw [hrew, hrew2] at hk
                have him := congr_arg Complex.im hk
                simpa using him
              have hdist_e : dist e' E < δ := by
                rw [Real.dist_eq, show e' - E = min (r / 2) (δ / 2) by ring,
                  abs_of_pos (lt_min (by linarith) (by linarith))]
                exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
              have hTdiff := hballT hdist_e
              rw [Real.dist_eq] at hTdiff
              have habs_lt : |(n : ℝ) * (pendPeriod α e' - pendPeriod α E)| < 2 * Real.pi := by
                rw [abs_mul]
                have h1 := mul_lt_mul_of_pos_left hTdiff (abs_pos.mpr hnR)
                rw [mul_div_cancel₀ _ (abs_pos.mpr hnR).ne'] at h1
                linarith [Real.pi_pos]
              have hk0 : k = 0 := by
                rw [hre, abs_mul, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)] at habs_lt
                have hlt1 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
                have hlt1' : |k| < 1 := by exact_mod_cast hlt1
                exact abs_lt.mp hlt1' |> fun ⟨h1, h2⟩ => by omega
              rw [hk0, Int.cast_zero, zero_mul] at hre
              have hTne : pendPeriod α e' - pendPeriod α E ≠ 0 :=
                sub_ne_zero.mpr (strictAntiOn_pendPeriod hα hE he'_mem he'_gt).ne
              exact mul_ne_zero hnR hTne hre
          · exact ⟨E, Metric.mem_ball_self hr, hE, h0⟩
        obtain ⟨e, he_ball, he_gt, he_ne⟩ := hchoose
        refine ⟨e, ?_, by rwa [Metric.mem_ball, dist_comm] at he_ball⟩
        have hmul := hC_mul 0 n I₁ e I₃ he_gt
        rcases mul_eq_zero.mp hmul with h | h
        · exact absurd (sub_eq_zero.mp h).symm (by simpa using he_ne)
        · exact h
      rw [hclosed.closure_eq] at hmem_cl
      exact hmem_cl
  have hindep : ∀ (I₁ E I₃ θ₁ θ₃ : ℝ), 2 * α < E →
      F₀ (mkVec I₁ (Real.sqrt (2 * E)) I₃, mkVec θ₁ 0 θ₃) =
      F₀ (mkVec I₁ (Real.sqrt (2 * E)) I₃, 0) := by
    intro I₁ E I₃ θ₁ θ₃ hE
    have ha_zero : ∀ (n : ℤ), n ≠ 0 → ∀ t₁ : ℝ,
        ∫ θ₃ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (F₀ (mkVec I₁ (Real.sqrt (2 * E)) I₃, mkVec t₁ 0 θ₃) : ℂ) *
            Complex.exp (-(Complex.I * (n : ℂ) * (θ₃ : ℂ))) = 0 := by
      intro n hn t₁
      refine eq_zero_of_fourier_eq_zero ?_ ?_ (fun m => hC_zero m n I₁ E I₃ hE (Or.inr hn)) t₁
      · have hcont3 : Continuous (fun p : ℝ × ℝ =>
            (F₀ (mkVec I₁ (Real.sqrt (2 * E)) I₃, mkVec p.1 0 p.2) : ℂ) *
              Complex.exp (-(Complex.I * (n : ℂ) * (p.2 : ℂ)))) := by
          refine (Complex.continuous_ofReal.comp (hF0_cont.comp ?_)).mul
            (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).neg))
          unfold mkVec
          exact continuous_const.prodMk
            (((continuous_fst.smul continuous_const).add continuous_const).add
              (continuous_snd.smul continuous_const))
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont3 0 (2 * Real.pi)
      · intro s₁
        dsimp only
        refine intervalIntegral.integral_congr fun θ₃ _ => ?_
        have hvec : mkVec (s₁ + 2 * Real.pi) 0 θ₃ = mkVec s₁ 0 θ₃ + Pi.single 0 (2 * Real.pi) := by
          ext j; fin_cases j <;> simp
        rw [hvec, isAnglePeriodic_apply hper]
    have hindep3 : ∀ t₁ t₃ : ℝ,
        F₀ (mkVec I₁ (Real.sqrt (2 * E)) I₃, mkVec t₁ 0 t₃) =
        F₀ (mkVec I₁ (Real.sqrt (2 * E)) I₃, mkVec t₁ 0 0) := by
      intro t₁ t₃
      have hc := eq_const_of_fourier_ne_zero_eq_zero
        (f := fun s₃ => (F₀ (mkVec I₁ (Real.sqrt (2 * E)) I₃, mkVec t₁ 0 s₃) : ℂ))
        (by
          unfold mkVec
          exact Complex.continuous_ofReal.comp (hF0_cont.comp
            (continuous_const.prodMk ((continuous_const.add continuous_const).add
              (continuous_id.smul continuous_const)))))
        (fun s₃ => by
          dsimp only
          have hvec : mkVec t₁ 0 (s₃ + 2 * Real.pi) = mkVec t₁ 0 s₃ + Pi.single 2 (2 * Real.pi) := by
            ext j; fin_cases j <;> simp
          rw [hvec, isAnglePeriodic_apply hper])
        (fun n hn => ha_zero n hn t₁) t₃
      exact Complex.ofReal_injective hc
    have hindep1 : ∀ t₁ : ℝ,
        F₀ (mkVec I₁ (Real.sqrt (2 * E)) I₃, mkVec t₁ 0 0) =
        F₀ (mkVec I₁ (Real.sqrt (2 * E)) I₃, mkVec 0 0 0) := by
      intro t₁
      have hc := eq_const_of_fourier_ne_zero_eq_zero
        (f := fun s₁ => (F₀ (mkVec I₁ (Real.sqrt (2 * E)) I₃, mkVec s₁ 0 0) : ℂ))
        (by
          unfold mkVec
          exact Complex.continuous_ofReal.comp (hF0_cont.comp
            (continuous_const.prodMk (((continuous_id.smul continuous_const).add continuous_const).add
              continuous_const))))
        (fun s₁ => by
          dsimp only
          have hvec : mkVec (s₁ + 2 * Real.pi) 0 0 = mkVec s₁ 0 0 + Pi.single 0 (2 * Real.pi) := by
            ext j; fin_cases j <;> simp
          rw [hvec, isAnglePeriodic_apply hper])
        (fun m hm => by
          have h0 := hC_zero m 0 I₁ E I₃ hE (Or.inl hm)
          dsimp only [C] at h0
          simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at h0
          simp_rw [hindep3] at h0
          simp only [intervalIntegral.integral_const, sub_zero, Complex.real_smul,
            mul_assoc, intervalIntegral.integral_const_mul] at h0
          have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
            exact_mod_cast (by linarith [Real.pi_pos] : (2 * Real.pi : ℝ) ≠ 0)
          have hres := (mul_eq_zero.mp h0).resolve_left hpi
          simpa [mul_assoc] using hres) t₁
      exact Complex.ofReal_injective hc
    rw [hindep3 θ₁ θ₃, hindep1 θ₁]
    have h0vec : mkVec 0 0 0 = (0 : Fin 3 → ℝ) := by ext j; fin_cases j <;> simp
    rw [h0vec]
  intro x hI2 hE
  set E : ℝ := (x.1 1) ^ 2 / 2 + α * (1 - Real.cos (x.2 1))
  set t : ℝ := tau α E (x.2 1)
  have hθt : thetaOrbit α E t = x.2 1 := thetaOrbit_tau hα hE (x.2 1)
  have hIt : actionOrbit α E t = x.1 1 := by
    have he := actionOrbit_energy hα hE t
    rw [hθt] at he
    have hsq : (actionOrbit α E t) ^ 2 = (x.1 1) ^ 2 := by dsimp only [E] at he; linarith
    have hpos1 := actionOrbit_pos hα hE t
    nlinarith
  have h1 := horb (x.1 0) E (x.1 2) (x.2 0 - x.1 0 * t) (x.2 2 - t) t hE
  have hx_eq : (mkVec (x.1 0) (actionOrbit α E t) (x.1 2),
      mkVec (x.2 0 - x.1 0 * t + x.1 0 * t) (thetaOrbit α E t) (x.2 2 - t + t)) = x := by
    rw [hIt, hθt]
    apply Prod.ext
    · exact mkVec_eta x.1
    · convert mkVec_eta x.2 using 2 <;> ring
  rw [hx_eq, hindep (x.1 0) E (x.1 2) (x.2 0 - x.1 0 * t) (x.2 2 - t) hE] at h1
  exact h1

/-! ### Section 7: Core Perturbation Lemma -/

private lemma core_perturbation_lemma {α c : ℝ} (hα : 0 < α) {F₀ F₁ : PhaseSpace → ℝ}
    (hF₀ : AnalyticOnNhd ℝ F₀ Set.univ)
    (hF₁ : AnalyticOnNhd ℝ F₁ Set.univ)
    (hper₀ : IsAnglePeriodic F₀)
    (hper₁ : IsAnglePeriodic F₁)
    (hpb₀ : ∀ x : PhaseSpace, poissonBracket F₀ (H0 α) x = 0)
    (hpb₁ : ∀ x : PhaseSpace, poissonBracket F₁ (H0 α) x + poissonBracket F₀ (H1 α c) x = 0) :
    ∀ x : PhaseSpace, F₀ x = F₀ (mkVec 0 0 (H0 α x), 0) := by
  have hred := order_zero_reduction hα hF₀ hper₀ hpb₀
  have hF1_cont : Continuous F₁ := continuousOn_univ.mp hF₁.continuousOn
  have hH1_cont : Continuous (H1 α c) :=
    continuousOn_univ.mp (analyticOnNhd_H1 α c).continuousOn
  set g1 : ℝ → ℝ → ℝ → ℝ := fun I₁ s I₃ => partialI 0 F₀ (mkVec I₁ s I₃, 0)
  set g2 : ℝ → ℝ → ℝ → ℝ := fun I₁ s I₃ => partialI 1 F₀ (mkVec I₁ s I₃, 0)
  set g3 : ℝ → ℝ → ℝ → ℝ := fun I₁ s I₃ => partialI 2 F₀ (mkVec I₁ s I₃, 0)
  have hU_open : IsOpen {x : PhaseSpace | 0 < x.1 1 ∧
      2 * α < (x.1 1) ^ 2 / 2 + α * (1 - Real.cos (x.2 1))} := by
    have h1 : Continuous (fun x : PhaseSpace => x.1 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).continuous.comp continuous_fst
    have h2 : Continuous (fun x : PhaseSpace => (x.1 1) ^ 2 / 2 + α * (1 - Real.cos (x.2 1))) :=
      ((h1.pow 2).div_const 2).add (continuous_const.mul (continuous_const.sub
        (Real.continuous_cos.comp ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).continuous.comp continuous_snd))))
    exact (isOpen_lt continuous_const h1).inter (isOpen_lt continuous_const h2)
  have hpartials_U : ∀ x : PhaseSpace, 0 < x.1 1 →
      2 * α < (x.1 1) ^ 2 / 2 + α * (1 - Real.cos (x.2 1)) →
      let s := Real.sqrt (2 * ((x.1 1) ^ 2 / 2 + α * (1 - Real.cos (x.2 1))))
      partialI 0 F₀ x = g1 (x.1 0) s (x.1 2) ∧
      partialI 1 F₀ x = (x.1 1 / s) * g2 (x.1 0) s (x.1 2) ∧
      partialI 2 F₀ x = g3 (x.1 0) s (x.1 2) ∧
      partialTheta 0 F₀ x = 0 ∧
      partialTheta 1 F₀ x = (α * Real.sin (x.2 1) / s) * g2 (x.1 0) s (x.1 2) ∧
      partialTheta 2 F₀ x = 0 := by
    intro x hI2 hE
    dsimp only
    set E := (x.1 1) ^ 2 / 2 + α * (1 - Real.cos (x.2 1))
    set s := Real.sqrt (2 * E)
    have h2E_pos : 0 < 2 * E := by linarith
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h2E_pos
    have heq_loc : F₀ =ᶠ[𝓝 x]
        (fun y => F₀ (mkVec (y.1 0) (Real.sqrt (2 * ((y.1 1) ^ 2 / 2 + α * (1 - Real.cos (y.2 1)))))
          (y.1 2), 0)) := by
      filter_upwards [hU_open.mem_nhds ⟨hI2, hE⟩] with y hy
      exact hred y hy.1 hy.2
    set hrad : PhaseSpace → ℝ := fun y => 2 * ((y.1 1) ^ 2 / 2 + α * (1 - Real.cos (y.2 1)))
    have hrad_fd : HasFDerivAt hrad
        ((2 * x.1 1) • ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))) +
         (2 * α * Real.sin (x.2 1)) • ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)))) x := by
      have hi1 := hasFDerivAt_coordI 1 x
      have ht1 := hasFDerivAt_coordTheta 1 x
      have hsq1 := (hi1.pow 2).mul_const (2 : ℝ)⁻¹
      simp only [← div_eq_mul_inv] at hsq1
      have hcos1 := (((Real.hasDerivAt_cos (x.2 1)).comp_hasFDerivAt x ht1).const_sub 1).const_mul α
      refine ((hsq1.fun_add hcos1).const_mul 2).congr_fderiv (ContinuousLinearMap.ext fun v => by simp; ring)
    have hsqrt_fd := (Real.hasDerivAt_sqrt h2E_pos.ne').comp_hasFDerivAt x hrad_fd
    set ψ : PhaseSpace → PhaseSpace := fun y => (mkVec (y.1 0) (Real.sqrt (hrad y)) (y.1 2), 0)
    have hcomp_ψ :=
      ((((hasFDerivAt_coordI 0 x).smul_const (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ)).fun_add
        (hsqrt_fd.smul_const (Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ))).fun_add
        ((hasFDerivAt_coordI 2 x).smul_const (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ))).prodMk
        (hasFDerivAt_const (0 : Fin 3 → ℝ) x)
    have hF₀_comp := (hF₀ (ψ x) (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp x hcomp_ψ
    have hfd_eq : fderiv ℝ F₀ x = fderiv ℝ (F₀ ∘ ψ) x := heq_loc.fderiv_eq
    rw [hF₀_comp.fderiv] at hfd_eq
    have hψx : ψ x = (mkVec (x.1 0) s (x.1 2), 0) := rfl
    have heval : ∀ v : PhaseSpace,
        fderiv ℝ F₀ x v =
          v.1 0 * g1 (x.1 0) s (x.1 2) +
          ((x.1 1 / s) * v.1 1 + (α * Real.sin (x.2 1) / s) * v.2 1) * g2 (x.1 0) s (x.1 2) +
          v.1 2 * g3 (x.1 0) s (x.1 2) := by
      intro v
      rw [hfd_eq, hψx]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        zero_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul]
      have harg : (v.1 0 • (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) +
            (1 / (2 * s) * (2 * x.1 1 * v.1 1 + 2 * α * Real.sin (x.2 1) * v.2 1)) • (Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) +
            v.1 2 • (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ), (0 : Fin 3 → ℝ)) =
          v.1 0 • ((Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ), (0 : Fin 3 → ℝ)) +
          ((x.1 1 / s) * v.1 1 + (α * Real.sin (x.2 1) / s) * v.2 1) • ((Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ), (0 : Fin 3 → ℝ)) +
          v.1 2 • ((Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ), (0 : Fin 3 → ℝ)) := by
        apply Prod.ext
        · ext j
          simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hcoef : 1 / (2 * s) * (2 * x.1 1 * v.1 1 + 2 * α * Real.sin (x.2 1) * v.2 1) =
              x.1 1 / s * v.1 1 + α * Real.sin (x.2 1) / s * v.2 1 := by
            field_simp [hs_pos.ne']
          rw [hcoef]
        · simp
      change fderiv ℝ F₀ (mkVec (x.1 0) s (x.1 2), 0)
        (v.1 0 • (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) +
          (1 / (2 * s) * (2 * x.1 1 * v.1 1 + 2 * α * Real.sin (x.2 1) * v.2 1)) • (Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) +
          v.1 2 • (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ), (0 : Fin 3 → ℝ)) = _
      rw [harg, map_add, map_add, map_smul, map_smul, map_smul]
      simp only [smul_eq_mul, g1, g2, g3, partialI]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [partialI, heval, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), Pi.zero_apply]; ring
    · simp only [partialI, heval, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), Pi.zero_apply]; ring
    · simp only [partialI, heval, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), Pi.zero_apply]; ring
    · simp only [partialTheta, heval, Pi.zero_apply, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0)]; ring
    · simp only [partialTheta, heval, Pi.zero_apply, Pi.single_eq_same]; ring
    · simp only [partialTheta, heval, Pi.zero_apply, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2)]; ring
  have hderiv_v : ∀ (I₁ E I₃ θ₁ θ₃ t : ℝ), 2 * α < E →
      let s := Real.sqrt (2 * E)
      let lam := g2 I₁ s I₃ / s
      let A := g1 I₁ s I₃ - I₁ * lam
      let B := g3 I₁ s I₃ - lam
      let γ : ℝ → PhaseSpace := fun u =>
        (mkVec I₁ (actionOrbit α E u) I₃, mkVec (θ₁ + I₁ * u) (thetaOrbit α E u) (θ₃ + u))
      HasDerivAt (fun u => F₁ (γ u) - lam * H1 α c (γ u))
        (A * (α * (1 - Real.cos (thetaOrbit α E t) + c) * Real.cos (θ₁ + I₁ * t)) +
         B * (α * (1 - Real.cos (thetaOrbit α E t) + c) * Real.cos (θ₃ + t))) t := by
    intro I₁ E I₃ θ₁ θ₃ t hE
    dsimp only
    set s := Real.sqrt (2 * E)
    set lam := g2 I₁ s I₃ / s
    set γ : ℝ → PhaseSpace := fun u =>
      (mkVec I₁ (actionOrbit α E u) I₃, mkVec (θ₁ + I₁ * u) (thetaOrbit α E u) (θ₃ + u))
    have h1 : HasDerivAt (fun u : ℝ => θ₁ + I₁ * u) I₁ t := by
      simpa using ((hasDerivAt_id t).const_mul I₁).const_add θ₁
    have h3 : HasDerivAt (fun u : ℝ => θ₃ + u) 1 t :=
      (hasDerivAt_id t).const_add θ₃
    have hγ : HasDerivAt γ
        (mkVec 0 (-α * Real.sin (thetaOrbit α E t)) 0,
         mkVec I₁ (actionOrbit α E t) 1) t :=
      (hasDerivAt_mkVec (hasDerivAt_const t I₁) (hasDerivAt_actionOrbit hα hE t)
        (hasDerivAt_const t I₃)).prodMk
        (hasDerivAt_mkVec h1 (hasDerivAt_thetaOrbit hα hE t) h3)
    have hd1 := hasDerivAt_comp_phase (hF₁ (γ t) (Set.mem_univ _)).differentiableAt hγ
    have hd2 := hasDerivAt_comp_phase (analyticOnNhd_H1 α c (γ t) (Set.mem_univ _)).differentiableAt hγ
    refine (hd1.fun_sub (hd2.const_mul lam)).congr_deriv ?_
    have h1_pb : ∑ j : Fin 3, (mkVec 0 (-α * Real.sin (thetaOrbit α E t)) 0) j * partialI j F₁ (γ t) +
        ∑ j : Fin 3, (mkVec I₁ (actionOrbit α E t) 1) j * partialTheta j F₁ (γ t) =
        poissonBracket F₁ (H0 α) (γ t) := by
      rw [poissonBracket_H0]
      simp only [Fin.sum_univ_three, γ, mkVec_0, mkVec_1, mkVec_2]; ring
    have h2_pb : ∑ j : Fin 3, (mkVec 0 (-α * Real.sin (thetaOrbit α E t)) 0) j * partialI j (H1 α c) (γ t) +
        ∑ j : Fin 3, (mkVec I₁ (actionOrbit α E t) 1) j * partialTheta j (H1 α c) (γ t) =
        poissonBracket (H1 α c) (H0 α) (γ t) := by
      rw [poissonBracket_H0]
      simp only [Fin.sum_univ_three, γ, mkVec_0, mkVec_1, mkVec_2]; ring
    rw [h1_pb, h2_pb]
    have hpb1_eq : poissonBracket F₁ (H0 α) (γ t) = -poissonBracket F₀ (H1 α c) (γ t) := by
      linarith [hpb₁ (γ t)]
    rw [hpb1_eq, poissonBracket_H1, poissonBracket_H0]
    have hen : (γ t).1 1 ^ 2 / 2 + α * (1 - Real.cos ((γ t).2 1)) = E := by
      simp only [γ, mkVec_1]; exact actionOrbit_energy hα hE t
    have hI2_pos : 0 < (γ t).1 1 := by simp only [γ, mkVec_1]; exact actionOrbit_pos hα hE t
    have hE_gt : 2 * α < (γ t).1 1 ^ 2 / 2 + α * (1 - Real.cos ((γ t).2 1)) := by rwa [hen]
    obtain ⟨hpI0, hpI1, hpI2, _, _, _⟩ := hpartials_U (γ t) hI2_pos hE_gt
    rw [hen] at hpI0 hpI1 hpI2
    obtain ⟨_, hH1I1, _, hH1T0, hH1T1, hH1T2⟩ := partial_H1 α c (γ t)
    rw [hpI0, hpI1, hpI2, hH1I1, hH1T0, hH1T1, hH1T2]
    simp only [γ, mkVec_0, mkVec_1, mkVec_2, lam, s]
    ring
  have hmode01 : ∀ (I₁ s I₃ : ℝ), s * g3 I₁ s I₃ - g2 I₁ s I₃ = 0 := by
    intro I₁ s I₃
    obtain ⟨E, hE_gt, hE_lim, hE_per, K, hK⟩ :=
      melnikov_eventually_nonzero (α := α) (ω := 1) (c := c) hα one_pos
    have hB_zero : ∀ k ≥ K,
        Real.sqrt (2 * E k) * g3 I₁ (Real.sqrt (2 * E k)) I₃ -
          g2 I₁ (Real.sqrt (2 * E k)) I₃ = 0 := by
      intro k hk
      set Ek := E k
      set Tk := pendPeriod α Ek
      set sk := Real.sqrt (2 * Ek)
      set lam := g2 I₁ sk I₃ / sk
      set A := g1 I₁ sk I₃ - I₁ * lam
      set B := g3 I₁ sk I₃ - lam
      have hEk : 2 * α < Ek := hE_gt k
      have hsk_pos : 0 < sk := Real.sqrt_pos.mpr (by linarith)
      set V : ℝ → ℝ → ℝ := fun θ₁ u =>
        F₁ (mkVec I₁ (actionOrbit α Ek u) I₃, mkVec (θ₁ + I₁ * u) (thetaOrbit α Ek u) u) -
        lam * H1 α c (mkVec I₁ (actionOrbit α Ek u) I₃, mkVec (θ₁ + I₁ * u) (thetaOrbit α Ek u) u)
      have hftc : ∀ θ₁ : ℝ,
          V θ₁ (Tk / 2) - V θ₁ (-(Tk / 2)) =
          ∫ u in (-(Tk / 2))..(Tk / 2),
            (A * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (θ₁ + I₁ * u)) +
             B * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos u)) := by
        intro θ₁
        have hd : ∀ u ∈ Set.uIcc (-(Tk / 2)) (Tk / 2),
            HasDerivAt (V θ₁)
              (A * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (θ₁ + I₁ * u)) +
               B * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos u)) u := by
          intro u _
          have := hderiv_v I₁ Ek I₃ θ₁ 0 u hEk
          simpa [V, zero_add, sk, lam, A, B] using this
        have hcont : Continuous (fun u =>
            A * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (θ₁ + I₁ * u)) +
            B * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos u)) := by
          have hcθ := continuous_thetaOrbit hα hEk
          exact (continuous_const.mul ((continuous_const.mul ((continuous_const.sub
            (Real.continuous_cos.comp hcθ)).add continuous_const)).mul
            (Real.continuous_cos.comp (continuous_const.add (continuous_const.mul continuous_id))))).add
            (continuous_const.mul ((continuous_const.mul ((continuous_const.sub
              (Real.continuous_cos.comp hcθ)).add continuous_const)).mul Real.continuous_cos))
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)).symm
      have hlhs : ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), (V θ₁ (Tk / 2) - V θ₁ (-(Tk / 2))) = 0 := by
        have hV_shift : ∀ θ₁ : ℝ, V θ₁ (Tk / 2) = V (θ₁ + I₁ * Tk) (-(Tk / 2)) := by
          intro θ₁
          simp only [V]
          have ha : actionOrbit α Ek (Tk / 2) = actionOrbit α Ek (-(Tk / 2)) := by
            have := actionOrbit_add_period hα hEk (-(Tk / 2))
            have hsum : -(Tk / 2) + Tk = Tk / 2 := by ring
            rw [hsum] at this; exact this
          have hθ1 : θ₁ + I₁ * (Tk / 2) = (θ₁ + I₁ * Tk) + I₁ * (-(Tk / 2)) := by ring
          have hθ2 : thetaOrbit α Ek (Tk / 2) = thetaOrbit α Ek (-(Tk / 2)) + 2 * Real.pi := by
            rw [thetaOrbit_half_period hα hEk, thetaOrbit_neg_half_period hα hEk]; ring
          have hθ3 : Tk / 2 = -(Tk / 2) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
            have := hE_per k; simp only [one_mul] at this; push_cast; linarith
          have hper_z : ∀ (G : PhaseSpace → ℝ), IsAnglePeriodic G → ∀ (m : ℕ) (I : Fin 3 → ℝ)
              (a b d : ℝ), G (I, mkVec a (b + 2 * Real.pi) (d + (m : ℝ) * (2 * Real.pi))) =
              G (I, mkVec a b d) := by
            intro G hG m I a b d
            have hstep1 : mkVec a (b + 2 * Real.pi) (d + (m : ℝ) * (2 * Real.pi)) =
                mkVec a b (d + (m : ℝ) * (2 * Real.pi)) + Pi.single 1 (2 * Real.pi) := by
              ext j; fin_cases j <;> simp
            rw [hstep1, isAnglePeriodic_apply hG]
            clear hstep1
            induction m with
            | zero => simp
            | succ m ih =>
              have hstep2 : mkVec a b (d + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi)) =
                  mkVec a b (d + (m : ℝ) * (2 * Real.pi)) + Pi.single 2 (2 * Real.pi) := by
                ext j; fin_cases j <;> (simp; try ring)
              rw [hstep2, isAnglePeriodic_apply hG, ih]
          have hmk : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}, a₁ = a₂ → b₁ = b₂ → c₁ = c₂ →
              mkVec a₁ b₁ c₁ = mkVec a₂ b₂ c₂ := by
            rintro _ _ _ _ _ _ rfl rfl rfl; rfl
          have heq_arg : (mkVec I₁ (actionOrbit α Ek (Tk / 2)) I₃,
              mkVec (θ₁ + I₁ * (Tk / 2)) (thetaOrbit α Ek (Tk / 2)) (Tk / 2)) =
              (mkVec I₁ (actionOrbit α Ek (-(Tk / 2))) I₃,
              mkVec ((θ₁ + I₁ * Tk) + I₁ * -(Tk / 2))
                (thetaOrbit α Ek (-(Tk / 2)) + 2 * Real.pi)
                (-(Tk / 2) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi))) :=
            Prod.ext (by rw [ha]) (hmk hθ1 hθ2 hθ3)
          rw [heq_arg, hper_z F₁ hper₁ (k + 1), hper_z (H1 α c) (isAnglePeriodic_H1 α c) (k + 1)]
        set W1 : ℝ → ℝ := fun θ₁ => V θ₁ (-(Tk / 2))
        have hV_per : Function.Periodic W1 (2 * Real.pi) := by
          intro θ₁
          dsimp only [W1, V]
          have hvec : mkVec (θ₁ + 2 * Real.pi + I₁ * -(Tk / 2)) (thetaOrbit α Ek (-(Tk / 2))) (-(Tk / 2)) =
              mkVec (θ₁ + I₁ * -(Tk / 2)) (thetaOrbit α Ek (-(Tk / 2))) (-(Tk / 2)) + Pi.single 0 (2 * Real.pi) := by
            ext j; fin_cases j <;> (simp; try ring)
          rw [hvec, isAnglePeriodic_apply hper₁, isAnglePeriodic_apply (isAnglePeriodic_H1 α c)]
        have hV_cont : Continuous W1 := by
          have hmap : Continuous (fun θ₁ : ℝ =>
              (mkVec I₁ (actionOrbit α Ek (-(Tk / 2))) I₃,
               mkVec (θ₁ + I₁ * -(Tk / 2)) (thetaOrbit α Ek (-(Tk / 2))) (-(Tk / 2)))) := by
            unfold mkVec
            exact continuous_const.prodMk
              ((((continuous_id.add continuous_const).smul continuous_const).add continuous_const).add
                continuous_const)
          exact (hF1_cont.comp hmap).sub (continuous_const.mul (hH1_cont.comp hmap))
        simp_rw [hV_shift]
        change ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), (W1 (θ₁ + I₁ * Tk) - W1 θ₁) = 0
        have hi1 : IntervalIntegrable (fun θ₁ => W1 (θ₁ + I₁ * Tk)) volume 0 (2 * Real.pi) :=
          (hV_cont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
        have hi2 : IntervalIntegrable W1 volume 0 (2 * Real.pi) :=
          hV_cont.intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_comp_add_right,
          zero_add, add_comm (2 * Real.pi)]
        have heq := hV_per.intervalIntegral_add_eq (I₁ * Tk) 0
        simp only [zero_add] at heq
        rw [heq, sub_self]
      have hrhs : ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
          (∫ u in (-(Tk / 2))..(Tk / 2),
            (A * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (θ₁ + I₁ * u)) +
             B * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos u))) =
          2 * Real.pi * B * α *
            ∫ u in (-(Tk / 2))..(Tk / 2), (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos u := by
        have hcont2 : Continuous (fun p : ℝ × ℝ =>
            A * (α * (1 - Real.cos (thetaOrbit α Ek p.2) + c) * Real.cos (p.1 + I₁ * p.2)) +
            B * (α * (1 - Real.cos (thetaOrbit α Ek p.2) + c) * Real.cos p.2)) := by
          have hcθ : Continuous (fun p : ℝ × ℝ => thetaOrbit α Ek p.2) :=
            (continuous_thetaOrbit hα hEk).comp continuous_snd
          exact (continuous_const.mul ((continuous_const.mul ((continuous_const.sub
            (Real.continuous_cos.comp hcθ)).add continuous_const)).mul
            (Real.continuous_cos.comp (continuous_fst.add (continuous_const.mul continuous_snd))))).add
            (continuous_const.mul ((continuous_const.mul ((continuous_const.sub
              (Real.continuous_cos.comp hcθ)).add continuous_const)).mul
              (Real.continuous_cos.comp continuous_snd)))
        have hint2 : IntegrableOn (Function.uncurry fun θ₁ u =>
            A * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (θ₁ + I₁ * u)) +
            B * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos u))
            (Set.uIoc 0 (2 * Real.pi) ×ˢ Set.uIoc (-(Tk / 2)) (Tk / 2)) volume := by
          exact (hcont2.continuousOn.integrableOn_compact
            ((isCompact_uIcc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
              (isCompact_uIcc (a := -(Tk / 2)) (b := Tk / 2)))).mono_set
            (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
        rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hint2]
        have hinner : ∀ u : ℝ,
            ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
              (A * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (θ₁ + I₁ * u)) +
               B * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos u)) =
            2 * Real.pi * B * α * ((1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos u) := by
          intro u
          have hc1 : Continuous (fun θ₁ =>
              A * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (θ₁ + I₁ * u))) :=
            continuous_const.mul (continuous_const.mul
              (Real.continuous_cos.comp (continuous_id.add continuous_const)))
          rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
            (intervalIntegrable_const (μ := volume))]
          have hcos0 : ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ₁ + I₁ * u) = 0 := by
            rw [intervalIntegral.integral_comp_add_right, integral_cos, zero_add,
              add_comm (2 * Real.pi), Real.sin_add_two_pi, sub_self]
          have h1 : ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
              A * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (θ₁ + I₁ * u)) = 0 := by
            rw [show (fun θ₁ => A * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (θ₁ + I₁ * u))) =
                (fun θ₁ => (A * (α * (1 - Real.cos (thetaOrbit α Ek u) + c))) * Real.cos (θ₁ + I₁ * u))
                by ext; ring,
              intervalIntegral.integral_const_mul, hcos0, mul_zero]
          rw [h1, zero_add, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          ring
        simp_rw [hinner, intervalIntegral.integral_const_mul]
      simp_rw [hftc] at hlhs
      rw [hrhs] at hlhs
      have hM_ne : ∫ u in (-(Tk / 2))..(Tk / 2),
          (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos u ≠ 0 := by
        simpa [one_mul, Ek, Tk] using hK k hk
      have hB_eq : B = 0 := by
        have h1 := mul_eq_zero.mp hlhs
        rcases h1 with h1 | h1
        · rcases mul_eq_zero.mp h1 with h2 | h2
          · rcases mul_eq_zero.mp h2 with h3 | h3
            · linarith [Real.pi_pos]
            · exact h3
          · exact absurd h2 hα.ne'
        · exact absurd h1 hM_ne
      have hmul := congr_arg (fun z => sk * z) hB_eq
      change sk * (g3 I₁ sk I₃ - g2 I₁ sk I₃ / sk) = sk * 0 at hmul
      rw [mul_sub, mul_div_cancel₀ _ hsk_pos.ne', mul_zero] at hmul
      exact hmul
    set φ : ℝ → ℝ := fun u => u * g3 I₁ u I₃ - g2 I₁ u I₃
    have hφ_an : AnalyticOnNhd ℝ φ Set.univ := by
      intro u _
      have hcurve : AnalyticAt ℝ (fun v : ℝ => (mkVec I₁ v I₃, (0 : Fin 3 → ℝ))) u :=
        (analyticAt_mkVec analyticAt_const analyticAt_id analyticAt_const).prod analyticAt_const
      have hfd := hF₀.fderiv
      have hg3 : AnalyticAt ℝ (fun v : ℝ => g3 I₁ v I₃) u := by
        change AnalyticAt ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single (2 : Fin 3) (1 : ℝ), (0 : Fin 3 → ℝ))) ∘
          (fderiv ℝ F₀ ∘ fun v : ℝ => (mkVec I₁ v I₃, (0 : Fin 3 → ℝ)))) u
        exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single (2 : Fin 3) (1 : ℝ), (0 : Fin 3 → ℝ))).analyticAt _).comp
          ((hfd _ (Set.mem_univ _)).comp hcurve)
      have hg2 : AnalyticAt ℝ (fun v : ℝ => g2 I₁ v I₃) u := by
        change AnalyticAt ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single (1 : Fin 3) (1 : ℝ), (0 : Fin 3 → ℝ))) ∘
          (fderiv ℝ F₀ ∘ fun v : ℝ => (mkVec I₁ v I₃, (0 : Fin 3 → ℝ)))) u
        exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single (1 : Fin 3) (1 : ℝ), (0 : Fin 3 → ℝ))).analyticAt _).comp
          ((hfd _ (Set.mem_univ _)).comp hcurve)
      exact (analyticAt_id.mul hg3).sub hg2
    set s₀ : ℝ := Real.sqrt (2 * (2 * α))
    have hfreq : ∃ᶠ u in 𝓝[≠] s₀, φ u = 0 := by
      have hs_lim : Tendsto (fun k => Real.sqrt (2 * E k)) atTop (𝓝[≠] s₀) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨Real.continuous_sqrt.continuousAt.tendsto.comp (hE_lim.const_mul 2), ?_⟩
        refine Filter.Eventually.of_forall fun k => ?_
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, s₀]
        intro heq
        have hlt : 2 * (2 * α) < 2 * E k := by linarith [hE_gt k]
        exact (Real.sqrt_lt_sqrt (by positivity) hlt).ne' heq
      exact hs_lim.frequently (Filter.Eventually.frequently (Filter.eventually_atTop.mpr ⟨K, hB_zero⟩))
    exact hφ_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ s₀) hfreq (Set.mem_univ s)
  have hmode10 : ∀ (I₁ s I₃ : ℝ), 0 < I₁ → s * g1 I₁ s I₃ - I₁ * g2 I₁ s I₃ = 0 := by
    intro I₁ s I₃ hI₁
    obtain ⟨E, hE_gt, hE_lim, hE_per, K, hK⟩ :=
      melnikov_eventually_nonzero (α := α) (ω := I₁) (c := c) hα hI₁
    have hA_zero : ∀ k ≥ K,
        Real.sqrt (2 * E k) * g1 I₁ (Real.sqrt (2 * E k)) I₃ -
          I₁ * g2 I₁ (Real.sqrt (2 * E k)) I₃ = 0 := by
      intro k hk
      set Ek := E k
      set Tk := pendPeriod α Ek
      set sk := Real.sqrt (2 * Ek)
      set lam := g2 I₁ sk I₃ / sk
      set A := g1 I₁ sk I₃ - I₁ * lam
      set B := g3 I₁ sk I₃ - lam
      have hEk : 2 * α < Ek := hE_gt k
      have hsk_pos : 0 < sk := Real.sqrt_pos.mpr (by linarith)
      set V : ℝ → ℝ → ℝ := fun θ₃ u =>
        F₁ (mkVec I₁ (actionOrbit α Ek u) I₃, mkVec (I₁ * u) (thetaOrbit α Ek u) (θ₃ + u)) -
        lam * H1 α c (mkVec I₁ (actionOrbit α Ek u) I₃, mkVec (I₁ * u) (thetaOrbit α Ek u) (θ₃ + u))
      have hftc : ∀ θ₃ : ℝ,
          V θ₃ (Tk / 2) - V θ₃ (-(Tk / 2)) =
          ∫ u in (-(Tk / 2))..(Tk / 2),
            (A * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (I₁ * u)) +
             B * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (θ₃ + u))) := by
        intro θ₃
        have hd : ∀ u ∈ Set.uIcc (-(Tk / 2)) (Tk / 2),
            HasDerivAt (V θ₃)
              (A * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (I₁ * u)) +
               B * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (θ₃ + u))) u := by
          intro u _
          have := hderiv_v I₁ Ek I₃ 0 θ₃ u hEk
          simpa [V, zero_add, sk, lam, A, B] using this
        have hcont : Continuous (fun u =>
            A * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (I₁ * u)) +
            B * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (θ₃ + u))) := by
          have hcθ := continuous_thetaOrbit hα hEk
          exact (continuous_const.mul ((continuous_const.mul ((continuous_const.sub
            (Real.continuous_cos.comp hcθ)).add continuous_const)).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).add
            (continuous_const.mul ((continuous_const.mul ((continuous_const.sub
              (Real.continuous_cos.comp hcθ)).add continuous_const)).mul
              (Real.continuous_cos.comp (continuous_const.add continuous_id))))
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)).symm
      have hlhs : ∫ θ₃ in (0 : ℝ)..(2 * Real.pi), (V θ₃ (Tk / 2) - V θ₃ (-(Tk / 2))) = 0 := by
        have hV_shift : ∀ θ₃ : ℝ, V θ₃ (Tk / 2) = V (θ₃ + Tk) (-(Tk / 2)) := by
          intro θ₃
          simp only [V]
          have ha : actionOrbit α Ek (Tk / 2) = actionOrbit α Ek (-(Tk / 2)) := by
            have := actionOrbit_add_period hα hEk (-(Tk / 2))
            have hsum : -(Tk / 2) + Tk = Tk / 2 := by ring
            rw [hsum] at this; exact this
          have hθ3 : θ₃ + Tk / 2 = (θ₃ + Tk) + -(Tk / 2) := by ring
          have hθ2 : thetaOrbit α Ek (Tk / 2) = thetaOrbit α Ek (-(Tk / 2)) + 2 * Real.pi := by
            rw [thetaOrbit_half_period hα hEk, thetaOrbit_neg_half_period hα hEk]; ring
          have hθ1 : I₁ * (Tk / 2) = I₁ * -(Tk / 2) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
            have := hE_per k; push_cast; linarith
          have hper_z : ∀ (G : PhaseSpace → ℝ), IsAnglePeriodic G → ∀ (m : ℕ) (I : Fin 3 → ℝ)
              (a b d : ℝ), G (I, mkVec (a + (m : ℝ) * (2 * Real.pi)) (b + 2 * Real.pi) d) =
              G (I, mkVec a b d) := by
            intro G hG m I a b d
            have hstep1 : mkVec (a + (m : ℝ) * (2 * Real.pi)) (b + 2 * Real.pi) d =
                mkVec (a + (m : ℝ) * (2 * Real.pi)) b d + Pi.single 1 (2 * Real.pi) := by
              ext j; fin_cases j <;> simp
            rw [hstep1, isAnglePeriodic_apply hG]
            clear hstep1
            induction m with
            | zero => simp
            | succ m ih =>
              have hstep2 : mkVec (a + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi)) b d =
                  mkVec (a + (m : ℝ) * (2 * Real.pi)) b d + Pi.single 0 (2 * Real.pi) := by
                ext j; fin_cases j <;> (simp; try ring)
              rw [hstep2, isAnglePeriodic_apply hG, ih]
          rw [ha, hθ3, hθ2, hθ1, hper_z F₁ hper₁ (k + 1), hper_z (H1 α c) (isAnglePeriodic_H1 α c) (k + 1)]
        set W3 : ℝ → ℝ := fun θ₃ => V θ₃ (-(Tk / 2))
        have hV_per : Function.Periodic W3 (2 * Real.pi) := by
          intro θ₃
          dsimp only [W3, V]
          have hvec : mkVec (I₁ * -(Tk / 2)) (thetaOrbit α Ek (-(Tk / 2))) (θ₃ + 2 * Real.pi + -(Tk / 2)) =
              mkVec (I₁ * -(Tk / 2)) (thetaOrbit α Ek (-(Tk / 2))) (θ₃ + -(Tk / 2)) + Pi.single 2 (2 * Real.pi) := by
            ext j; fin_cases j <;> (simp; try ring)
          rw [hvec, isAnglePeriodic_apply hper₁, isAnglePeriodic_apply (isAnglePeriodic_H1 α c)]
        have hV_cont : Continuous W3 := by
          have hmap : Continuous (fun θ₃ : ℝ =>
              (mkVec I₁ (actionOrbit α Ek (-(Tk / 2))) I₃,
               mkVec (I₁ * -(Tk / 2)) (thetaOrbit α Ek (-(Tk / 2))) (θ₃ + -(Tk / 2)))) := by
            unfold mkVec
            exact continuous_const.prodMk
              ((continuous_const.add continuous_const).add
                ((continuous_id.add continuous_const).smul continuous_const))
          exact (hF1_cont.comp hmap).sub (continuous_const.mul (hH1_cont.comp hmap))
        simp_rw [hV_shift]
        change ∫ θ₃ in (0 : ℝ)..(2 * Real.pi), (W3 (θ₃ + Tk) - W3 θ₃) = 0
        have hi1 : IntervalIntegrable (fun θ₃ => W3 (θ₃ + Tk)) volume 0 (2 * Real.pi) :=
          (hV_cont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
        have hi2 : IntervalIntegrable W3 volume 0 (2 * Real.pi) :=
          hV_cont.intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_comp_add_right,
          zero_add, add_comm (2 * Real.pi)]
        have heq := hV_per.intervalIntegral_add_eq Tk 0
        simp only [zero_add] at heq
        rw [heq, sub_self]
      have hrhs : ∫ θ₃ in (0 : ℝ)..(2 * Real.pi),
          (∫ u in (-(Tk / 2))..(Tk / 2),
            (A * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (I₁ * u)) +
             B * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (θ₃ + u)))) =
          2 * Real.pi * A * α *
            ∫ u in (-(Tk / 2))..(Tk / 2), (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (I₁ * u) := by
        have hcont2 : Continuous (fun p : ℝ × ℝ =>
            A * (α * (1 - Real.cos (thetaOrbit α Ek p.2) + c) * Real.cos (I₁ * p.2)) +
            B * (α * (1 - Real.cos (thetaOrbit α Ek p.2) + c) * Real.cos (p.1 + p.2))) := by
          have hcθ : Continuous (fun p : ℝ × ℝ => thetaOrbit α Ek p.2) :=
            (continuous_thetaOrbit hα hEk).comp continuous_snd
          exact (continuous_const.mul ((continuous_const.mul ((continuous_const.sub
            (Real.continuous_cos.comp hcθ)).add continuous_const)).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_snd)))).add
            (continuous_const.mul ((continuous_const.mul ((continuous_const.sub
              (Real.continuous_cos.comp hcθ)).add continuous_const)).mul
              (Real.continuous_cos.comp (continuous_fst.add continuous_snd))))
        have hint2 : IntegrableOn (Function.uncurry fun θ₃ u =>
            A * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (I₁ * u)) +
            B * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (θ₃ + u)))
            (Set.uIoc 0 (2 * Real.pi) ×ˢ Set.uIoc (-(Tk / 2)) (Tk / 2)) volume := by
          exact (hcont2.continuousOn.integrableOn_compact
            ((isCompact_uIcc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
              (isCompact_uIcc (a := -(Tk / 2)) (b := Tk / 2)))).mono_set
            (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
        rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hint2]
        have hinner : ∀ u : ℝ,
            ∫ θ₃ in (0 : ℝ)..(2 * Real.pi),
              (A * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (I₁ * u)) +
               B * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (θ₃ + u))) =
            2 * Real.pi * A * α * ((1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (I₁ * u)) := by
          intro u
          have hc2 : Continuous (fun θ₃ =>
              B * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (θ₃ + u))) :=
            continuous_const.mul (continuous_const.mul
              (Real.continuous_cos.comp (continuous_id.add continuous_const)))
          rw [intervalIntegral.integral_add (intervalIntegrable_const (μ := volume))
            (hc2.intervalIntegrable _ _)]
          have hcos0 : ∫ θ₃ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ₃ + u) = 0 := by
            rw [intervalIntegral.integral_comp_add_right, integral_cos, zero_add,
              add_comm (2 * Real.pi), Real.sin_add_two_pi, sub_self]
          have h2 : ∫ θ₃ in (0 : ℝ)..(2 * Real.pi),
              B * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (θ₃ + u)) = 0 := by
            rw [show (fun θ₃ => B * (α * (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (θ₃ + u))) =
                (fun θ₃ => (B * (α * (1 - Real.cos (thetaOrbit α Ek u) + c))) * Real.cos (θ₃ + u))
                by ext; ring,
              intervalIntegral.integral_const_mul, hcos0, mul_zero]
          rw [h2, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          ring
        simp_rw [hinner, intervalIntegral.integral_const_mul]
      simp_rw [hftc] at hlhs
      rw [hrhs] at hlhs
      have hM_ne : ∫ u in (-(Tk / 2))..(Tk / 2),
          (1 - Real.cos (thetaOrbit α Ek u) + c) * Real.cos (I₁ * u) ≠ 0 := hK k hk
      have hA_eq : A = 0 := by
        have h1 := mul_eq_zero.mp hlhs
        rcases h1 with h1 | h1
        · rcases mul_eq_zero.mp h1 with h2 | h2
          · rcases mul_eq_zero.mp h2 with h3 | h3
            · linarith [Real.pi_pos]
            · exact h3
          · exact absurd h2 hα.ne'
        · exact absurd h1 hM_ne
      have hmul := congr_arg (fun z => sk * z) hA_eq
      change sk * (g1 I₁ sk I₃ - I₁ * (g2 I₁ sk I₃ / sk)) = sk * 0 at hmul
      rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ hsk_pos.ne', mul_zero] at hmul
      exact hmul
    set φ : ℝ → ℝ := fun u => u * g1 I₁ u I₃ - I₁ * g2 I₁ u I₃
    have hφ_an : AnalyticOnNhd ℝ φ Set.univ := by
      intro u _
      have hcurve : AnalyticAt ℝ (fun v : ℝ => (mkVec I₁ v I₃, (0 : Fin 3 → ℝ))) u :=
        (analyticAt_mkVec analyticAt_const analyticAt_id analyticAt_const).prod analyticAt_const
      have hfd := hF₀.fderiv
      have hg1 : AnalyticAt ℝ (fun v : ℝ => g1 I₁ v I₃) u := by
        change AnalyticAt ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single (0 : Fin 3) (1 : ℝ), (0 : Fin 3 → ℝ))) ∘
          (fderiv ℝ F₀ ∘ fun v : ℝ => (mkVec I₁ v I₃, (0 : Fin 3 → ℝ)))) u
        exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single (0 : Fin 3) (1 : ℝ), (0 : Fin 3 → ℝ))).analyticAt _).comp
          ((hfd _ (Set.mem_univ _)).comp hcurve)
      have hg2 : AnalyticAt ℝ (fun v : ℝ => g2 I₁ v I₃) u := by
        change AnalyticAt ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single (1 : Fin 3) (1 : ℝ), (0 : Fin 3 → ℝ))) ∘
          (fderiv ℝ F₀ ∘ fun v : ℝ => (mkVec I₁ v I₃, (0 : Fin 3 → ℝ)))) u
        exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single (1 : Fin 3) (1 : ℝ), (0 : Fin 3 → ℝ))).analyticAt _).comp
          ((hfd _ (Set.mem_univ _)).comp hcurve)
      exact (analyticAt_id.mul hg1).sub (analyticAt_const.mul hg2)
    set s₀ : ℝ := Real.sqrt (2 * (2 * α))
    have hfreq : ∃ᶠ u in 𝓝[≠] s₀, φ u = 0 := by
      have hs_lim : Tendsto (fun k => Real.sqrt (2 * E k)) atTop (𝓝[≠] s₀) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨Real.continuous_sqrt.continuousAt.tendsto.comp (hE_lim.const_mul 2), ?_⟩
        refine Filter.Eventually.of_forall fun k => ?_
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, s₀]
        intro heq
        have hlt : 2 * (2 * α) < 2 * E k := by linarith [hE_gt k]
        exact (Real.sqrt_lt_sqrt (by positivity) hlt).ne' heq
      exact hs_lim.frequently (Filter.Eventually.frequently (Filter.eventually_atTop.mpr ⟨K, hA_zero⟩))
    exact hφ_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ s₀) hfreq (Set.mem_univ s)
  have hdep_all : ∀ (x v : PhaseSpace),
      fderiv ℝ F₀ x v - partialI 2 F₀ x * fderiv ℝ (H0 α) x v = 0 := by
    intro x v
    set W : PhaseSpace → ℝ := fun y => fderiv ℝ F₀ y v - partialI 2 F₀ y * fderiv ℝ (H0 α) y v
    have hW_an : AnalyticOnNhd ℝ W Set.univ := by
      intro y _
      have hF0' := hF₀.fderiv y (Set.mem_univ _)
      have hH0' := (analyticOnNhd_H0 α).fderiv y (Set.mem_univ _)
      have h1 : AnalyticAt ℝ (fun z => fderiv ℝ F₀ z v) y := by
        change AnalyticAt ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ F₀) y
        exact ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp hF0'
      have h2 : AnalyticAt ℝ (fun z => partialI 2 F₀ z) y := by
        change AnalyticAt ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single (2 : Fin 3) (1 : ℝ), (0 : Fin 3 → ℝ))) ∘ fderiv ℝ F₀) y
        exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single (2 : Fin 3) (1 : ℝ), (0 : Fin 3 → ℝ))).analyticAt _).comp hF0'
      have h3 : AnalyticAt ℝ (fun z => fderiv ℝ (H0 α) z v) y := by
        change AnalyticAt ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ (H0 α)) y
        exact ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp hH0'
      exact h1.sub (h2.mul h3)
    set x₀ : PhaseSpace := (mkVec 1 (2 * Real.sqrt α + 1) 0, 0)
    have hx0_I1 : 0 < x₀.1 0 := by simp [x₀]
    have hx0_I2 : 0 < x₀.1 1 := by
      change 0 < mkVec 1 (2 * Real.sqrt α + 1) 0 1
      rw [mkVec_1]; positivity
    have hx0_E : 2 * α < (x₀.1 1) ^ 2 / 2 + α * (1 - Real.cos (x₀.2 1)) := by
      simp only [x₀, mkVec_1, Pi.zero_apply, Real.cos_zero, sub_self, mul_zero, add_zero]
      have hsq : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hα.le
      nlinarith [Real.sqrt_pos.mpr hα]
    have hV_open : IsOpen {y : PhaseSpace | 0 < y.1 0 ∧ 0 < y.1 1 ∧
        2 * α < (y.1 1) ^ 2 / 2 + α * (1 - Real.cos (y.2 1))} := by
      have h0 : Continuous (fun y : PhaseSpace => y.1 0) :=
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).continuous.comp continuous_fst
      exact (isOpen_lt continuous_const h0).inter hU_open
    have hev_zero : W =ᶠ[𝓝 x₀] 0 := by
      filter_upwards [hV_open.mem_nhds ⟨hx0_I1, hx0_I2, hx0_E⟩] with y hy
      simp only [Pi.zero_apply, W]
      obtain ⟨hI1y, hI2y, hEy⟩ := hy
      set sy := Real.sqrt (2 * ((y.1 1) ^ 2 / 2 + α * (1 - Real.cos (y.2 1))))
      have hsy_pos : 0 < sy := Real.sqrt_pos.mpr (by linarith)
      obtain ⟨hpI0, hpI1, hpI2, hpT0, hpT1, hpT2⟩ := hpartials_U y hI2y hEy
      have hsy_eq : Real.sqrt (2 * ((y.1 1) ^ 2 / 2 + α * (1 - Real.cos (y.2 1)))) = sy := rfl
      rw [hsy_eq] at hpI0 hpI1 hpI2 hpT1
      obtain ⟨hHI0, hHI1, hHI2, hHT0, hHT1, hHT2⟩ := partial_H0 α y
      have hm01 := hmode01 (y.1 0) sy (y.1 2)
      have hm10 := hmode10 (y.1 0) sy (y.1 2) hI1y
      have hg2_eq : g2 (y.1 0) sy (y.1 2) = sy * g3 (y.1 0) sy (y.1 2) := by linarith
      have hg1_eq : g1 (y.1 0) sy (y.1 2) = y.1 0 * g3 (y.1 0) sy (y.1 2) := by
        have : sy * g1 (y.1 0) sy (y.1 2) = sy * (y.1 0 * g3 (y.1 0) sy (y.1 2)) := by
          rw [hg2_eq] at hm10; linarith
        exact mul_left_cancel₀ hsy_pos.ne' this
      rw [clm_eq_sum (fderiv ℝ F₀ y) v, clm_eq_sum (fderiv ℝ (H0 α) y) v]
      simp only [Fin.sum_univ_three]
      change v.1 0 * partialI 0 F₀ y + v.1 1 * partialI 1 F₀ y + v.1 2 * partialI 2 F₀ y +
          (v.2 0 * partialTheta 0 F₀ y + v.2 1 * partialTheta 1 F₀ y + v.2 2 * partialTheta 2 F₀ y) -
        partialI 2 F₀ y *
          (v.1 0 * partialI 0 (H0 α) y + v.1 1 * partialI 1 (H0 α) y + v.1 2 * partialI 2 (H0 α) y +
          (v.2 0 * partialTheta 0 (H0 α) y + v.2 1 * partialTheta 1 (H0 α) y + v.2 2 * partialTheta 2 (H0 α) y)) = 0
      rw [hpI0, hpI1, hpI2, hpT0, hpT1, hpT2, hHI0, hHI1, hHI2, hHT0, hHT1, hHT2, hg1_eq, hg2_eq]
      field_simp [hsy_pos.ne']
      ring
    exact hW_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ x₀) hev_zero (Set.mem_univ x)
  intro x
  set h := H0 α x
  set γ : ℝ → PhaseSpace := fun s =>
    (mkVec (s * x.1 0) (s * x.1 1)
      (h - (s * x.1 0) ^ 2 / 2 - (s * x.1 1) ^ 2 / 2 - α * (1 - Real.cos (s * x.2 1))),
     mkVec (s * x.2 0) (s * x.2 1) (s * x.2 2))
  have hH_const : ∀ s : ℝ, H0 α (γ s) = h := fun s => by
    simp only [H0, γ, mkVec_0, mkVec_1, mkVec_2]; ring
  have hγ_diff : ∀ s : ℝ, DifferentiableAt ℝ γ s := by
    intro s
    have h1 : DifferentiableAt ℝ (fun u => u * x.1 0) s := differentiableAt_id.mul_const _
    have h2 : DifferentiableAt ℝ (fun u => u * x.1 1) s := differentiableAt_id.mul_const _
    have h3 : DifferentiableAt ℝ (fun u =>
        h - (u * x.1 0) ^ 2 / 2 - (u * x.1 1) ^ 2 / 2 - α * (1 - Real.cos (u * x.2 1))) s :=
      (((differentiableAt_const h).sub ((h1.pow 2).div_const (2 : ℝ))).sub ((h2.pow 2).div_const (2 : ℝ))).sub
        ((differentiableAt_const (1 : ℝ) |>.sub (Real.differentiableAt_cos.comp s (differentiableAt_id.mul_const _))).const_mul α)
    have h4 : DifferentiableAt ℝ (fun u => u * x.2 0) s := differentiableAt_id.mul_const _
    have h5 : DifferentiableAt ℝ (fun u => u * x.2 1) s := differentiableAt_id.mul_const _
    have h6 : DifferentiableAt ℝ (fun u => u * x.2 2) s := differentiableAt_id.mul_const _
    exact ((hasDerivAt_mkVec h1.hasDerivAt h2.hasDerivAt h3.hasDerivAt).prodMk
      (hasDerivAt_mkVec h4.hasDerivAt h5.hasDerivAt h6.hasDerivAt)).differentiableAt
  have hderiv0 : ∀ s : ℝ, HasDerivAt (fun u => F₀ (γ u)) 0 s := by
    intro s
    have hγs := (hγ_diff s).hasDerivAt
    have hdH := (analyticOnNhd_H0 α (γ s) (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt s hγs
    have hH0 : fderiv ℝ (H0 α) (γ s) (deriv γ s) = 0 := by
      have : H0 α ∘ γ = fun _ => h := funext hH_const
      rw [← hdH.deriv, this, deriv_const]
    have hdF := (hF₀ (γ s) (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt s hγs
    refine hdF.congr_deriv ?_
    have hdep := hdep_all (γ s) (deriv γ s)
    rw [hH0, mul_zero, sub_zero] at hdep
    exact hdep
  have hconst := is_const_of_deriv_eq_zero (fun s => (hderiv0 s).differentiableAt)
    (fun s => (hderiv0 s).deriv) 1 0
  have hγ1 : γ 1 = x := by
    apply Prod.ext
    · ext j; fin_cases j <;> (simp [γ, h, H0]; try ring)
    · ext j; fin_cases j <;> simp [γ]
  have hγ0 : γ 0 = (mkVec 0 0 h, 0) := by
    apply Prod.ext
    · ext j; fin_cases j <;> simp [γ]
    · ext j; fin_cases j <;> simp [γ]
  rw [hγ1, hγ0] at hconst
  exact hconst

/-! ### Section 8: Higher-Order Induction in `μ` and Main Theorem for `Hfam` -/

private lemma iteratedDeriv_pow_mul_zero_eq {n : ℕ} {g : ℝ → ℝ} (hg : ContDiffAt ℝ n g 0) :
    iteratedDeriv n (fun μ => μ ^ n * g μ) 0 = (n.factorial : ℝ) * g 0 := by
  have h1 := iteratedDeriv_fun_mul (f := fun μ : ℝ => μ ^ n) (g := g)
    (contDiffAt_id.pow n) hg
  rw [h1, Finset.sum_eq_single n]
  · rw [iteratedDeriv_fun_pow_zero]; simp
  · intro i _ hne
    rw [iteratedDeriv_fun_pow_zero, if_neg hne]; ring
  · intro hmem; exact absurd (Finset.self_mem_range_succ n) hmem

private lemma iteratedDeriv_pow_mul_zero_lt {m n : ℕ} (hlt : n < m) {g : ℝ → ℝ}
    (hg : ContDiffAt ℝ n g 0) :
    iteratedDeriv n (fun μ => μ ^ m * g μ) 0 = 0 := by
  have h1 := iteratedDeriv_fun_mul (f := fun μ : ℝ => μ ^ m) (g := g)
    (contDiffAt_id.pow m) hg
  rw [h1]
  refine Finset.sum_eq_zero fun i hi => ?_
  have him : i ≠ m := by have := Finset.mem_range.mp hi; omega
  rw [iteratedDeriv_fun_pow_zero, if_neg him]; ring

private lemma iteratedDeriv_id_mul_zero {n : ℕ} {g : ℝ → ℝ} (hg : ContDiffAt ℝ (n + 1) g 0) :
    iteratedDeriv (n + 1) (fun μ => μ * g μ) 0 = ((n + 1 : ℕ) : ℝ) * iteratedDeriv n g 0 := by
  have h1 := iteratedDeriv_fun_mul (f := fun μ : ℝ => μ) (g := g) contDiffAt_id hg
  rw [h1, Finset.sum_eq_single 1]
  · simp [iteratedDeriv_fun_id_zero]
  · intro i _ hne
    simp [iteratedDeriv_fun_id_zero, hne]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega : 1 < n + 1 + 1)) hmem

private lemma iteratedDeriv_poissonBracket_const_right {R : PhaseSpace × ℝ → ℝ} {G : PhaseSpace → ℝ}
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hR : AnalyticOnNhd ℝ R (Set.univ ×ˢ Set.Ioo (-μ₀) μ₀)) (n : ℕ) (x : PhaseSpace) :
    iteratedDeriv n (fun t => poissonBracket (fun y => R (y, t)) G x) 0 =
      poissonBracket (fun y => derivMu^[n] R (y, 0)) G x := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-μ₀) μ₀ := ⟨by linarith, hμ₀⟩
  have hfun_eq : (fun t => poissonBracket (fun y => R (y, t)) G x) =
      fun t =>
        ((partialTheta 0 (fun y => R (y, t)) x * partialI 0 G x -
          partialI 0 (fun y => R (y, t)) x * partialTheta 0 G x) +
         (partialTheta 1 (fun y => R (y, t)) x * partialI 1 G x -
          partialI 1 (fun y => R (y, t)) x * partialTheta 1 G x)) +
         (partialTheta 2 (fun y => R (y, t)) x * partialI 2 G x -
          partialI 2 (fun y => R (y, t)) x * partialTheta 2 G x) := by
    ext t; unfold poissonBracket; rw [Fin.sum_univ_three]
  rw [hfun_eq]
  have hterm : ∀ j : Fin 3,
      ContDiffAt ℝ n (fun t => partialTheta j (fun y => R (y, t)) x * partialI j G x -
        partialI j (fun y => R (y, t)) x * partialTheta j G x) 0 ∧
      iteratedDeriv n (fun t => partialTheta j (fun y => R (y, t)) x * partialI j G x -
        partialI j (fun y => R (y, t)) x * partialTheta j G x) 0 =
      partialTheta j (fun y => derivMu^[n] R (y, 0)) x * partialI j G x -
        partialI j (fun y => derivMu^[n] R (y, 0)) x * partialTheta j G x := by
    intro j
    have ha1 : ContDiffAt ℝ n (fun t => partialTheta j (fun y => R (y, t)) x) 0 :=
      (analyticOnNhd_fderiv_slice_x_mu hR x (0, Pi.single j 1) 0 h0).contDiffAt (n := n)
    have ha2 : ContDiffAt ℝ n (fun t => partialI j (fun y => R (y, t)) x) 0 :=
      (analyticOnNhd_fderiv_slice_x_mu hR x (Pi.single j 1, 0) 0 h0).contDiffAt (n := n)
    refine ⟨(ha1.mul contDiffAt_const).sub (ha2.mul contDiffAt_const), ?_⟩
    rw [iteratedDeriv_fun_sub (ha1.mul contDiffAt_const) (ha2.mul contDiffAt_const),
      iteratedDeriv_mul_const_field, iteratedDeriv_mul_const_field]
    have e1 := iteratedDeriv_fderiv_slice_x hR n x (0, Pi.single j 1) 0 h0
    have e2 := iteratedDeriv_fderiv_slice_x hR n x (Pi.single j 1, 0) 0 h0
    simp only [partialTheta, partialI] at *
    rw [e1, e2]
  rw [iteratedDeriv_fun_add ((hterm 0).1.add (hterm 1).1) (hterm 2).1,
    iteratedDeriv_fun_add (hterm 0).1 (hterm 1).1,
    (hterm 0).2, (hterm 1).2, (hterm 2).2]
  unfold poissonBracket
  rw [Fin.sum_univ_three]

private lemma main_for_Hfam {α c μ₀ : ℝ} (hα : 0 < α) (hμ₀ : 0 < μ₀)
    {F : PhaseSpace × ℝ → ℝ}
    (hF : AnalyticOnNhd ℝ F (Set.univ ×ˢ Set.Ioo (-μ₀) μ₀))
    (hper : ∀ μ ∈ Set.Ioo (-μ₀) μ₀, IsAnglePeriodic (fun y => F (y, μ)))
    (hpb : ∀ μ ∈ Set.Ioo (-μ₀) μ₀, ∀ x : PhaseSpace,
      poissonBracket (fun y => F (y, μ)) (Hfam α c μ) x = 0) :
    ∀ μ ∈ Set.Ioo (-μ₀) μ₀, ∀ x : PhaseSpace,
      fderiv ℝ (fun y => F (y, μ)) x =
        partialI 2 (fun y => F (y, μ)) x • fderiv ℝ (Hfam α c μ) x := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-μ₀) μ₀ := ⟨by linarith, hμ₀⟩
  have hind : ∀ n : ℕ, ∃ R : PhaseSpace × ℝ → ℝ,
      AnalyticOnNhd ℝ R (Set.univ ×ˢ Set.Ioo (-μ₀) μ₀) ∧
      (∀ μ ∈ Set.Ioo (-μ₀) μ₀, IsAnglePeriodic (fun y => R (y, μ))) ∧
      (∀ μ ∈ Set.Ioo (-μ₀) μ₀, ∀ x : PhaseSpace,
        poissonBracket (fun y => R (y, μ)) (Hfam α c μ) x = 0) ∧
      (∀ μ ∈ Set.Ioo (-μ₀) μ₀, ∀ x v : PhaseSpace,
        fderiv ℝ (fun y => R (y, μ)) x v -
          partialI 2 (fun y => R (y, μ)) x * fderiv ℝ (Hfam α c μ) x v =
        fderiv ℝ (fun y => F (y, μ)) x v -
          partialI 2 (fun y => F (y, μ)) x * fderiv ℝ (Hfam α c μ) x v) ∧
      (∀ j < n, ∀ x : PhaseSpace, derivMu^[j] R (x, 0) = 0) := by
    intro n
    induction n with
    | zero =>
      exact ⟨F, hF, hper, hpb, fun _ _ _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ n ih =>
      obtain ⟨R, hR_an, hR_per, hR_pb, hR_dep, hR_van⟩ := ih
      have hpb_split : ∀ x : PhaseSpace, ∀ t ∈ Set.Ioo (-μ₀) μ₀,
          poissonBracket (fun y => R (y, t)) (H0 α) x +
            t * poissonBracket (fun y => R (y, t)) (H1 α c) x = 0 := fun x t ht => by
        rw [← poissonBracket_Hfam, hR_pb t ht x]
      have hcont_pb : ∀ (G : PhaseSpace → ℝ) (x : PhaseSpace),
          AnalyticAt ℝ (fun t => poissonBracket (fun y => R (y, t)) G x) 0 := by
        intro G x
        have hfun : (fun t => poissonBracket (fun y => R (y, t)) G x) =
            fun t =>
              ((partialTheta 0 (fun y => R (y, t)) x * partialI 0 G x -
                partialI 0 (fun y => R (y, t)) x * partialTheta 0 G x) +
               (partialTheta 1 (fun y => R (y, t)) x * partialI 1 G x -
                partialI 1 (fun y => R (y, t)) x * partialTheta 1 G x)) +
               (partialTheta 2 (fun y => R (y, t)) x * partialI 2 G x -
                partialI 2 (fun y => R (y, t)) x * partialTheta 2 G x) := by
          ext t; unfold poissonBracket; rw [Fin.sum_univ_three]
        rw [hfun]
        have ht : ∀ j : Fin 3, AnalyticAt ℝ (fun t =>
            partialTheta j (fun y => R (y, t)) x * partialI j G x -
            partialI j (fun y => R (y, t)) x * partialTheta j G x) 0 := fun j =>
          ((analyticOnNhd_fderiv_slice_x_mu hR_an x (0, Pi.single j 1) 0 h0_mem).mul analyticAt_const).sub
            ((analyticOnNhd_fderiv_slice_x_mu hR_an x (Pi.single j 1, 0) 0 h0_mem).mul analyticAt_const)
        exact ((ht 0).add (ht 1)).add (ht 2)
      have hord_n : ∀ x : PhaseSpace, poissonBracket (fun y => derivMu^[n] R (y, 0)) (H0 α) x = 0 := by
        intro x
        have heq0 : iteratedDeriv n (fun t => poissonBracket (fun y => R (y, t)) (H0 α) x +
            t * poissonBracket (fun y => R (y, t)) (H1 α c) x) 0 = 0 := by
          have hev : (fun t => poissonBracket (fun y => R (y, t)) (H0 α) x +
              t * poissonBracket (fun y => R (y, t)) (H1 α c) x) =ᶠ[𝓝 0] 0 := by
            filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with t ht
            exact hpb_split x t ht
          rw [hev.iteratedDeriv_eq n]; simp
        have hc0 : ContDiffAt ℝ n (fun t => poissonBracket (fun y => R (y, t)) (H0 α) x) 0 :=
          (hcont_pb (H0 α) x).contDiffAt (n := n)
        have hc1 : ContDiffAt ℝ n (fun t => t * poissonBracket (fun y => R (y, t)) (H1 α c) x) 0 :=
          (analyticAt_id.mul (hcont_pb (H1 α c) x)).contDiffAt (n := n)
        rw [iteratedDeriv_fun_add hc0 hc1,
          iteratedDeriv_poissonBracket_const_right hμ₀ hR_an n x] at heq0
        cases n with
        | zero =>
          simp only [iteratedDeriv_zero, zero_mul, add_zero] at heq0
          exact heq0
        | succ m =>
          rw [iteratedDeriv_id_mul_zero ((hcont_pb (H1 α c) x).contDiffAt (n := m + 1)),
            iteratedDeriv_poissonBracket_const_right hμ₀ hR_an m x] at heq0
          have hvan_m : (fun y => derivMu^[m] R (y, 0)) = 0 := funext (hR_van m (Nat.lt_succ_self m))
          have hpb_m0 : poissonBracket (fun y => derivMu^[m] R (y, 0)) (H1 α c) x = 0 := by
            rw [hvan_m]; unfold poissonBracket partialI partialTheta
            simp
          rw [hpb_m0, mul_zero, add_zero] at heq0
          exact heq0
      have hord_succ : ∀ x : PhaseSpace,
          poissonBracket (fun y => derivMu^[n + 1] R (y, 0)) (H0 α) x +
            ((n + 1 : ℕ) : ℝ) * poissonBracket (fun y => derivMu^[n] R (y, 0)) (H1 α c) x = 0 := by
        intro x
        have heq0 : iteratedDeriv (n + 1) (fun t => poissonBracket (fun y => R (y, t)) (H0 α) x +
            t * poissonBracket (fun y => R (y, t)) (H1 α c) x) 0 = 0 := by
          have hev : (fun t => poissonBracket (fun y => R (y, t)) (H0 α) x +
              t * poissonBracket (fun y => R (y, t)) (H1 α c) x) =ᶠ[𝓝 0] 0 := by
            filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with t ht
            exact hpb_split x t ht
          rw [hev.iteratedDeriv_eq (n + 1)]; simp
        have hc0 : ContDiffAt ℝ (n + 1) (fun t => poissonBracket (fun y => R (y, t)) (H0 α) x) 0 :=
          (hcont_pb (H0 α) x).contDiffAt (n := n + 1)
        have hc1 : ContDiffAt ℝ (n + 1) (fun t => t * poissonBracket (fun y => R (y, t)) (H1 α c) x) 0 :=
          (analyticAt_id.mul (hcont_pb (H1 α c) x)).contDiffAt (n := n + 1)
        rw [iteratedDeriv_fun_add hc0 hc1,
          iteratedDeriv_poissonBracket_const_right hμ₀ hR_an (n + 1) x,
          iteratedDeriv_id_mul_zero ((hcont_pb (H1 α c) x).contDiffAt (n := n + 1)),
          iteratedDeriv_poissonBracket_const_right hμ₀ hR_an n x] at heq0
        exact heq0
      set F₀ : PhaseSpace → ℝ := fun y => ((n.factorial : ℝ)⁻¹) * derivMu^[n] R (y, 0)
      set F₁ : PhaseSpace → ℝ := fun y => (((n + 1).factorial : ℝ)⁻¹) * derivMu^[n + 1] R (y, 0)
      have hF0_an : AnalyticOnNhd ℝ F₀ Set.univ := fun y _ =>
        analyticAt_const.mul (analyticOnNhd_slice_x (analyticOnNhd_derivMu_iterate hR_an n) h0_mem y (Set.mem_univ _))
      have hF1_an : AnalyticOnNhd ℝ F₁ Set.univ := fun y _ =>
        analyticAt_const.mul (analyticOnNhd_slice_x (analyticOnNhd_derivMu_iterate hR_an (n + 1)) h0_mem y (Set.mem_univ _))
      have hF0_per : IsAnglePeriodic F₀ := fun x j => by
        simp only [F₀, isAnglePeriodic_derivMu_iterate hR_an hR_per n h0_mem x j]
      have hF1_per : IsAnglePeriodic F₁ := fun x j => by
        simp only [F₁, isAnglePeriodic_derivMu_iterate hR_an hR_per (n + 1) h0_mem x j]
      have hF0_pb : ∀ x, poissonBracket F₀ (H0 α) x = 0 := fun x => by
        rw [poissonBracket_const_mul_left
          (analyticOnNhd_slice_x (analyticOnNhd_derivMu_iterate hR_an n) h0_mem x (Set.mem_univ _)).differentiableAt,
          hord_n x, mul_zero]
      have hF1_pb : ∀ x, poissonBracket F₁ (H0 α) x + poissonBracket F₀ (H1 α c) x = 0 := fun x => by
        rw [poissonBracket_const_mul_left
            (analyticOnNhd_slice_x (analyticOnNhd_derivMu_iterate hR_an (n + 1)) h0_mem x (Set.mem_univ _)).differentiableAt,
          poissonBracket_const_mul_left
            (analyticOnNhd_slice_x (analyticOnNhd_derivMu_iterate hR_an n) h0_mem x (Set.mem_univ _)).differentiableAt]
        have hfac : (((n + 1).factorial : ℝ)) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ n
        have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have hfn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hkey := hord_succ x
        have h1 : (((n + 1).factorial : ℝ)⁻¹) *
            (poissonBracket (fun y => derivMu^[n + 1] R (y, 0)) (H0 α) x +
              ((n + 1 : ℕ) : ℝ) * poissonBracket (fun y => derivMu^[n] R (y, 0)) (H1 α c) x) = 0 := by
          rw [hkey, mul_zero]
        rw [mul_add, hfac] at h1
        have hrew : (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ))⁻¹ *
              poissonBracket (fun y => derivMu^[n + 1] R (y, 0)) (H0 α) x +
            (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ))⁻¹ *
              (((n + 1 : ℕ) : ℝ) * poissonBracket (fun y => derivMu^[n] R (y, 0)) (H1 α c) x) =
            ((n + 1).factorial : ℝ)⁻¹ * poissonBracket (fun y => derivMu^[n + 1] R (y, 0)) (H0 α) x +
              (n.factorial : ℝ)⁻¹ * poissonBracket (fun y => derivMu^[n] R (y, 0)) (H1 α c) x := by
          rw [hfac]; field_simp [hn1_ne, hfn_ne]
        rw [← hrew]; exact h1
      have hcore := core_perturbation_lemma hα hF0_an hF1_an hF0_per hF1_per hF0_pb hF1_pb
      set φ : ℝ → ℝ := fun h => F₀ (mkVec 0 0 h, 0)
      have hφ_an : AnalyticOnNhd ℝ φ Set.univ := fun h _ =>
        (hF0_an _ (Set.mem_univ _)).comp
          ((analyticAt_mkVec analyticAt_const analyticAt_const analyticAt_id).prod analyticAt_const)
      set R' : PhaseSpace × ℝ → ℝ := fun p => R p - p.2 ^ n * φ (Hfam α c p.2 p.1)
      have hR'_an : AnalyticOnNhd ℝ R' (Set.univ ×ˢ Set.Ioo (-μ₀) μ₀) := by
        intro p hp
        have hH := analyticOnNhd_Hfam_joint α c p (Set.mem_univ _)
        have hsnd : AnalyticAt ℝ (fun q : PhaseSpace × ℝ => q.2) p :=
          (ContinuousLinearMap.snd ℝ PhaseSpace ℝ).analyticAt p
        exact (hR_an p hp).sub ((hsnd.pow n).mul ((hφ_an _ (Set.mem_univ _)).comp hH))
      refine ⟨R', hR'_an, ?_, ?_, ?_, ?_⟩
      · intro μ hμ x j
        dsimp only [R']
        have hR_eq := hR_per μ hμ x j
        dsimp only at hR_eq
        rw [hR_eq, isAnglePeriodic_Hfam α c μ x j]
      · intro μ hμ x
        have hdR := (analyticOnNhd_slice_x hR_an hμ x (Set.mem_univ _)).differentiableAt
        have hdH := (analyticOnNhd_Hfam α c μ x (Set.mem_univ _)).differentiableAt
        have hdφ := (hφ_an (Hfam α c μ x) (Set.mem_univ _)).differentiableAt
        dsimp only [R']
        have hdφH : DifferentiableAt ℝ (fun y => φ (Hfam α c μ y)) x := hdφ.comp x hdH
        rw [poissonBracket_sub_left hdR (hdφH.const_mul (μ ^ n)),
          hR_pb μ hμ x, poissonBracket_const_mul_left hdφH,
          poissonBracket_comp_self hdH hdφ, mul_zero, sub_zero]
      · intro μ hμ x v
        rw [← hR_dep μ hμ x v]
        have hdR := (analyticOnNhd_slice_x hR_an hμ x (Set.mem_univ _)).differentiableAt
        have hdH := (analyticOnNhd_Hfam α c μ x (Set.mem_univ _)).differentiableAt
        have hdφ := (hφ_an (Hfam α c μ x) (Set.mem_univ _)).differentiableAt
        have hd_sub : fderiv ℝ (fun y => R' (y, μ)) x =
            fderiv ℝ (fun y => R (y, μ)) x - (μ ^ n * deriv φ (Hfam α c μ x)) • fderiv ℝ (Hfam α c μ) x := by
          have hcomp : HasFDerivAt (fun y => μ ^ n * φ (Hfam α c μ y))
              ((μ ^ n * deriv φ (Hfam α c μ x)) • fderiv ℝ (Hfam α c μ) x) x := by
            have h1 := (hdφ.hasDerivAt.comp_hasFDerivAt x hdH.hasFDerivAt).const_mul (μ ^ n)
            simpa [mul_smul] using h1
          exact (hdR.hasFDerivAt.fun_sub hcomp).fderiv
        simp only [partialI, hd_sub, sub_apply, smul_apply, smul_eq_mul]
        have hI2_1 : fderiv ℝ (Hfam α c μ) x (Pi.single 2 1, 0) = 1 := partialI_two_Hfam α c μ x
        rw [hI2_1]
        ring
      · intro j hj x
        rw [derivMu_iterate_eq_iteratedDeriv hR'_an j x 0 h0_mem]
        have hg_an : AnalyticAt ℝ (fun t => φ (Hfam α c t x)) 0 :=
          (hφ_an _ (Set.mem_univ _)).comp
            ((analyticOnNhd_Hfam_joint α c (x, 0) (Set.mem_univ _)).comp
              (analyticAt_const.prod analyticAt_id))
        have hR_t_an := analyticOnNhd_slice_mu hR_an x 0 h0_mem
        have hcR : ContDiffAt ℝ j (fun t => R (x, t)) 0 := hR_t_an.contDiffAt (n := j)
        have hcg : ContDiffAt ℝ j (fun t => t ^ n * φ (Hfam α c t x)) 0 :=
          ((analyticAt_id.pow n).mul hg_an).contDiffAt (n := j)
        rw [iteratedDeriv_fun_sub hcR hcg,
          ← derivMu_iterate_eq_iteratedDeriv hR_an j x 0 h0_mem]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · rw [hR_van j hlt x, iteratedDeriv_pow_mul_zero_lt hlt (hg_an.contDiffAt (n := j)), sub_zero]
        · rw [iteratedDeriv_pow_mul_zero_eq (hg_an.contDiffAt (n := j))]
          have hH0 : Hfam α c 0 x = H0 α x := by simp [Hfam]
          rw [hH0]
          have hφ_eq : φ (H0 α x) = F₀ x := (hcore x).symm
          rw [hφ_eq]
          simp only [F₀]
          have hfn_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          rw [mul_inv_cancel_left₀ hfn_ne, sub_self]
  intro μ hμ x
  apply ContinuousLinearMap.ext
  intro v
  change fderiv ℝ (fun y => F (y, μ)) x v =
    partialI 2 (fun y => F (y, μ)) x * fderiv ℝ (Hfam α c μ) x v
  suffices hW : fderiv ℝ (fun y => F (y, μ)) x v -
      partialI 2 (fun y => F (y, μ)) x * fderiv ℝ (Hfam α c μ) x v = 0 by linarith
  set W : ℝ → ℝ := fun t => fderiv ℝ (fun y => F (y, t)) x v -
      partialI 2 (fun y => F (y, t)) x * fderiv ℝ (Hfam α c t) x v
  have hW_an : AnalyticOnNhd ℝ W (Set.Ioo (-μ₀) μ₀) := by
    intro t ht
    have h1 := analyticOnNhd_fderiv_slice_x_mu hF x v t ht
    have h2 := analyticOnNhd_fderiv_slice_x_mu hF x (Pi.single 2 1, 0) t ht
    have h3 : AnalyticAt ℝ (fun s => fderiv ℝ (Hfam α c s) x v) t :=
      analyticOnNhd_fderiv_slice_x_mu (analyticOnNhd_Hfam_joint α c |>.mono (Set.subset_univ _)) x v t ht
    exact h1.sub (h2.mul h3)
  have hall_deriv : ∀ j : ℕ, iteratedDeriv j W 0 = 0 := by
    intro j
    obtain ⟨R, hR_an, _, _, hR_dep, hR_van⟩ := hind (j + 1)
    have hWeq : W =ᶠ[𝓝 0] (fun t => fderiv ℝ (fun y => R (y, t)) x v -
        partialI 2 (fun y => R (y, t)) x * fderiv ℝ (Hfam α c t) x v) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with t ht
      exact (hR_dep t ht x v).symm
    rw [hWeq.iteratedDeriv_eq j]
    have h1 := analyticOnNhd_fderiv_slice_x_mu hR_an x v 0 h0_mem
    have h2 := analyticOnNhd_fderiv_slice_x_mu hR_an x (Pi.single 2 1, 0) 0 h0_mem
    have h3 : AnalyticAt ℝ (fun s => fderiv ℝ (Hfam α c s) x v) 0 :=
      analyticOnNhd_fderiv_slice_x_mu (analyticOnNhd_Hfam_joint α c |>.mono (Set.subset_univ _)) x v 0 h0_mem
    simp only [partialI]
    have h23 : ContDiffAt ℝ j
        (fun t => fderiv ℝ (fun y => R (y, t)) x (Pi.single 2 1, 0) * fderiv ℝ (Hfam α c t) x v) 0 :=
      (h2.mul h3).contDiffAt (n := j)
    rw [iteratedDeriv_fun_sub (h1.contDiffAt (n := j)) h23,
      iteratedDeriv_fderiv_slice_x hR_an j x v 0 h0_mem,
      iteratedDeriv_fun_mul (h2.contDiffAt (n := j)) (h3.contDiffAt (n := j))]
    have hRj0 : (fun y => derivMu^[j] R (y, 0)) = 0 := funext (hR_van j (Nat.lt_succ_self j))
    have hterm1 : fderiv ℝ (fun y => derivMu^[j] R (y, 0)) x v = 0 := by
      rw [hRj0]; simp
    have hsum0 : ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * iteratedDeriv i (fun t => fderiv ℝ (fun y => R (y, t)) x (Pi.single 2 1, 0)) 0 *
          iteratedDeriv (j - i) (fun t => fderiv ℝ (Hfam α c t) x v) 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hij : i < j + 1 := Finset.mem_range.mp hi
      have hRi0 : (fun y => derivMu^[i] R (y, 0)) = 0 := funext (hR_van i hij)
      have hd_i : iteratedDeriv i (fun t => fderiv ℝ (fun y => R (y, t)) x (Pi.single 2 1, 0)) 0 = 0 := by
        rw [iteratedDeriv_fderiv_slice_x hR_an i x (Pi.single 2 1, 0) 0 h0_mem, hRi0]
        simp
      rw [hd_i, mul_zero, zero_mul]
    rw [hterm1, hsum0, sub_zero]
  have hord_top : analyticOrderAt W 0 = ⊤ := by
    cases h : analyticOrderAt W 0 with
    | top => rfl
    | coe n =>
      have hle : ((n + 1 : ℕ) : ENat) ≤ analyticOrderAt W 0 := by
        rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hW_an 0 h0_mem)]
        intro k _
        exact hall_deriv k
      rw [h] at hle
      exact absurd (Nat.cast_le.mp hle) (Nat.not_succ_le_self n)
  have hev0 : W =ᶠ[𝓝 0] 0 := analyticOrderAt_eq_top.mp hord_top
  exact hW_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo h0_mem hev0 hμ

/-! ### Section 2 & Finale -/

theorem main_proof :
    ∀ (ε μ₀ : ℝ), ε ≠ 0 → 0 < μ₀ →
      ∀ (F : PhaseSpace × ℝ → ℝ),
        AnalyticOnNhd ℝ F (Set.univ ×ˢ Set.Ioo (-μ₀) μ₀) →
        (∀ μ ∈ Set.Ioo (-μ₀) μ₀, IsAnglePeriodic (fun x => F (x, μ))) →
        (∀ μ ∈ Set.Ioo (-μ₀) μ₀, ∀ x : PhaseSpace,
          poissonBracket (fun y => F (y, μ)) (arnoldHamiltonian ε μ) x = 0) →
        (∀ μ ∈ Set.Ioo (-μ₀) μ₀, ∀ x : PhaseSpace,
          ∃ c : ℝ, fderiv ℝ (fun y => F (y, μ)) x = c • fderiv ℝ (arnoldHamiltonian ε μ) x) ∧
        (∃ Φ : ℝ × ℝ → ℝ,
          AnalyticOnNhd ℝ Φ (Set.univ ×ˢ Set.Ioo (-μ₀) μ₀) ∧
          ∀ μ ∈ Set.Ioo (-μ₀) μ₀, ∀ x : PhaseSpace,
            F (x, μ) = Φ (arnoldHamiltonian ε μ x, μ)) := by
  intro ε μ₀ hε hμ₀ F hF hper hpb
  have hdep : ∀ μ ∈ Set.Ioo (-μ₀) μ₀, ∀ x : PhaseSpace,
      fderiv ℝ (fun y => F (y, μ)) x =
        partialI 2 (fun y => F (y, μ)) x • fderiv ℝ (arnoldHamiltonian ε μ) x := by
    rcases lt_or_gt_of_ne hε with hε_neg | hε_pos
    · set α : ℝ := -ε
      have hα : 0 < α := by linarith
      set shift : PhaseSpace → PhaseSpace := fun x => (x.1, x.2 + Pi.single (1 : Fin 3) Real.pi)
      set F' : PhaseSpace × ℝ → ℝ := fun p => F (shift p.1, p.2)
      have hshift_eq : ∀ μ x, arnoldHamiltonian ε μ (shift x) = Hfam α (-2) μ x - 2 * α := by
        intro μ x
        simp only [arnoldHamiltonian, Hfam, H0, H1, shift, Pi.add_apply,
          Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), add_zero, Real.cos_add_pi, α]
        ring
      have hshift_fd : ∀ (G : PhaseSpace → ℝ) (x : PhaseSpace),
          fderiv ℝ (fun y => G (shift y)) x = fderiv ℝ G (shift x) := by
        intro G x
        have h1 : (fun y => G (shift y)) = fun y => G (y + ((0 : Fin 3 → ℝ), Pi.single (1 : Fin 3) Real.pi)) := by
          ext ⟨I, θ⟩; simp [shift]
        rw [h1, fderiv_comp_add_right]
        congr 1; apply Prod.ext <;> simp [shift]
      have hF'_an : AnalyticOnNhd ℝ F' (Set.univ ×ˢ Set.Ioo (-μ₀) μ₀) := by
        intro p hp
        have hmap : AnalyticAt ℝ (fun q : PhaseSpace × ℝ => (shift q.1, q.2)) p := by
          have h1 : AnalyticAt ℝ (fun q : PhaseSpace × ℝ => q.1 + ((0 : Fin 3 → ℝ), Pi.single (1 : Fin 3) Real.pi)) p :=
            ((ContinuousLinearMap.fst ℝ PhaseSpace ℝ).analyticAt p).add analyticAt_const
          have h2 : AnalyticAt ℝ (fun q : PhaseSpace × ℝ => q.2) p :=
            (ContinuousLinearMap.snd ℝ PhaseSpace ℝ).analyticAt p
          have h12 := h1.prod h2
          have heq : (fun q : PhaseSpace × ℝ => (q.1 + ((0 : Fin 3 → ℝ), Pi.single (1 : Fin 3) Real.pi), q.2)) =
              (fun q => (shift q.1, q.2)) := by
            ext ⟨⟨I, θ⟩, t⟩ <;> simp [shift]
          rwa [heq] at h12
        exact (hF (shift p.1, p.2) ⟨Set.mem_univ _, hp.2⟩).comp
          (f := fun q : PhaseSpace × ℝ => (shift q.1, q.2)) hmap
      have hF'_per : ∀ μ ∈ Set.Ioo (-μ₀) μ₀, IsAnglePeriodic (fun y => F' (y, μ)) := by
        intro μ hμ x j
        dsimp only [F', shift]
        have : x.2 + Pi.single j (2 * Real.pi) + Pi.single 1 Real.pi =
            (x.2 + Pi.single 1 Real.pi) + Pi.single j (2 * Real.pi) := by abel
        rw [this]
        exact hper μ hμ (x.1, x.2 + Pi.single 1 Real.pi) j
      have hF'_pb : ∀ μ ∈ Set.Ioo (-μ₀) μ₀, ∀ x : PhaseSpace,
          poissonBracket (fun y => F' (y, μ)) (Hfam α (-2) μ) x = 0 := by
        intro μ hμ x
        have hH_fd : fderiv ℝ (Hfam α (-2) μ) x = fderiv ℝ (arnoldHamiltonian ε μ) (shift x) := by
          have : Hfam α (-2) μ = fun y => arnoldHamiltonian ε μ (shift y) + 2 * α := by
            ext y; linarith [hshift_eq μ y]
          rw [this, fderiv_add_const, hshift_fd]
        have hF_fd : fderiv ℝ (fun y => F' (y, μ)) x = fderiv ℝ (fun y => F (y, μ)) (shift x) :=
          hshift_fd (fun y => F (y, μ)) x
        have h0 := hpb μ hμ (shift x)
        unfold poissonBracket partialI partialTheta at h0 ⊢
        rw [hF_fd, hH_fd]
        exact h0
      have hmain := main_for_Hfam hα hμ₀ hF'_an hF'_per hF'_pb
      intro μ hμ x
      set x' : PhaseSpace := (x.1, x.2 - Pi.single 1 Real.pi)
      have hx_shift : shift x' = x := by simp [shift, x']
      have hH_fd : fderiv ℝ (Hfam α (-2) μ) x' = fderiv ℝ (arnoldHamiltonian ε μ) x := by
        have : Hfam α (-2) μ = fun y => arnoldHamiltonian ε μ (shift y) + 2 * α := by
          ext y; linarith [hshift_eq μ y]
        rw [this, fderiv_add_const, hshift_fd, hx_shift]
      have hF_fd : fderiv ℝ (fun y => F' (y, μ)) x' = fderiv ℝ (fun y => F (y, μ)) x := by
        rw [hshift_fd (fun y => F (y, μ)) x', hx_shift]
      have hres := hmain μ hμ x'
      unfold partialI at hres ⊢
      rw [hF_fd, hH_fd] at hres
      exact hres
    · have heq : ∀ μ, arnoldHamiltonian ε μ = Hfam ε 0 μ := fun μ => by
        ext x; simp only [arnoldHamiltonian, Hfam, H0, H1]; ring
      have hpb' : ∀ μ ∈ Set.Ioo (-μ₀) μ₀, ∀ x,
          poissonBracket (fun y => F (y, μ)) (Hfam ε 0 μ) x = 0 := fun μ hμ x => by
        rw [← heq μ]; exact hpb μ hμ x
      have hmain := main_for_Hfam hε_pos hμ₀ hF hper hpb'
      intro μ hμ x
      rw [heq μ]
      exact hmain μ hμ x
  refine ⟨fun μ hμ x => ⟨partialI 2 (fun y => F (y, μ)) x, hdep μ hμ x⟩, ?_⟩
  set Φ : ℝ × ℝ → ℝ := fun q => F ((mkVec 0 0 q.1, 0), q.2)
  refine ⟨Φ, ?_, ?_⟩
  · intro q hq
    have hmap : AnalyticAt ℝ (fun r : ℝ × ℝ => ((mkVec 0 0 r.1, (0 : Fin 3 → ℝ)), r.2)) q :=
      ((analyticAt_mkVec analyticAt_const analyticAt_const
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt q)).prod analyticAt_const).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt q)
    exact (hF ((mkVec 0 0 q.1, 0), q.2) ⟨Set.mem_univ _, hq.2⟩).comp
      (f := fun r : ℝ × ℝ => ((mkVec 0 0 r.1, (0 : Fin 3 → ℝ)), r.2)) hmap
  · intro μ hμ x
    set h : ℝ := arnoldHamiltonian ε μ x
    set γ : ℝ → PhaseSpace := fun s =>
      (mkVec (s * x.1 0) (s * x.1 1)
        (h - (s * x.1 0) ^ 2 / 2 - (s * x.1 1) ^ 2 / 2 -
          ε * (1 - Real.cos (s * x.2 1)) * (1 + μ * (Real.sin (s * x.2 0) + Real.sin (s * x.2 2)))),
       mkVec (s * x.2 0) (s * x.2 1) (s * x.2 2))
    have hH_const : ∀ s : ℝ, arnoldHamiltonian ε μ (γ s) = h := fun s => by
      simp only [arnoldHamiltonian, γ, mkVec_0, mkVec_1, mkVec_2]; ring
    have hH_diff : ∀ y : PhaseSpace, DifferentiableAt ℝ (arnoldHamiltonian ε μ) y := by
      intro y
      have hH_rw : arnoldHamiltonian ε μ = fun z : PhaseSpace =>
          z.1 2 + (z.1 0) ^ 2 * (2 : ℝ)⁻¹ + (z.1 1) ^ 2 * (2 : ℝ)⁻¹ +
            ε * (1 - Real.cos (z.2 1)) * (1 + μ * (Real.sin (z.2 0) + Real.sin (z.2 2))) :=
        funext fun z => by simp only [arnoldHamiltonian, div_eq_mul_inv]
      rw [hH_rw]
      have hi0 := (hasFDerivAt_coordI 0 y).differentiableAt
      have hi1 := (hasFDerivAt_coordI 1 y).differentiableAt
      have hi2 := (hasFDerivAt_coordI 2 y).differentiableAt
      have ht0 := (hasFDerivAt_coordTheta 0 y).differentiableAt
      have ht1 := (hasFDerivAt_coordTheta 1 y).differentiableAt
      have ht2 := (hasFDerivAt_coordTheta 2 y).differentiableAt
      exact ((hi2.add ((hi0.pow 2).mul_const (2 : ℝ)⁻¹)).add
        ((hi1.pow 2).mul_const (2 : ℝ)⁻¹)).add
        (((differentiableAt_const (1 : ℝ) |>.sub (Real.differentiableAt_cos.comp y ht1)).const_mul ε).mul
          (differentiableAt_const (1 : ℝ) |>.add
            (((Real.differentiableAt_sin.comp y ht0).add (Real.differentiableAt_sin.comp y ht2)).const_mul μ)))
    have hγ_diff : ∀ s : ℝ, DifferentiableAt ℝ γ s := by
      intro s
      have h1 : DifferentiableAt ℝ (fun u => u * x.1 0) s := differentiableAt_id.mul_const _
      have h2 : DifferentiableAt ℝ (fun u => u * x.1 1) s := differentiableAt_id.mul_const _
      have h4 : DifferentiableAt ℝ (fun u => u * x.2 0) s := differentiableAt_id.mul_const _
      have h5 : DifferentiableAt ℝ (fun u => u * x.2 1) s := differentiableAt_id.mul_const _
      have h6 : DifferentiableAt ℝ (fun u => u * x.2 2) s := differentiableAt_id.mul_const _
      have h3 : DifferentiableAt ℝ (fun u =>
          h - (u * x.1 0) ^ 2 / 2 - (u * x.1 1) ^ 2 / 2 -
            ε * (1 - Real.cos (u * x.2 1)) * (1 + μ * (Real.sin (u * x.2 0) + Real.sin (u * x.2 2)))) s :=
        (((differentiableAt_const h).sub ((h1.pow 2).div_const (2 : ℝ))).sub ((h2.pow 2).div_const (2 : ℝ))).sub
          (((differentiableAt_const (1 : ℝ) |>.sub (Real.differentiableAt_cos.comp s h5)).const_mul ε).mul
            (differentiableAt_const (1 : ℝ) |>.add
              (((Real.differentiableAt_sin.comp s h4).add (Real.differentiableAt_sin.comp s h6)).const_mul μ)))
      have hc := (hasDerivAt_mkVec h1.hasDerivAt h2.hasDerivAt h3.hasDerivAt).prodMk
        (hasDerivAt_mkVec h4.hasDerivAt h5.hasDerivAt h6.hasDerivAt)
      exact hc.differentiableAt
    have hderiv0 : ∀ s : ℝ, HasDerivAt (fun u => F (γ u, μ)) 0 s := by
      intro s
      have hγs := (hγ_diff s).hasDerivAt
      have hdH := (hH_diff (γ s)).hasFDerivAt.comp_hasDerivAt s hγs
      have hH0 : fderiv ℝ (arnoldHamiltonian ε μ) (γ s) (deriv γ s) = 0 := by
        have : arnoldHamiltonian ε μ ∘ γ = fun _ => h := funext hH_const
        rw [← hdH.deriv, this, deriv_const]
      have hdF := (analyticOnNhd_slice_x hF hμ (γ s) (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt s hγs
      refine hdF.congr_deriv ?_
      rw [hdep μ hμ (γ s), FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hH0, mul_zero]
    have hconst := is_const_of_deriv_eq_zero (fun s => (hderiv0 s).differentiableAt)
      (fun s => (hderiv0 s).deriv) 1 0
    have hγ1 : γ 1 = x := by
      apply Prod.ext
      · ext j; fin_cases j <;> (simp [γ, h, arnoldHamiltonian]; try ring)
      · ext j; fin_cases j <;> simp [γ]
    have hγ0 : γ 0 = (mkVec 0 0 h, 0) := by
      apply Prod.ext
      · ext j; fin_cases j <;> simp [γ]
      · ext j; fin_cases j <;> simp [γ]
    rw [hγ1, hγ0] at hconst
    exact hconst

end Mo69826Proof

theorem OMA.solution : type_of% @OMA.S_mo_69826.main :=
  Mo69826Proof.main_proof
