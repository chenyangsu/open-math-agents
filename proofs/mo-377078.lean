import OMAStatements.S_mo_377078

/-!
# Proof of MathOverflow 377078: Traces vs. Determinants in Artin L-functions

Formalization and complete proof of `OMA.S_mo_377078.main` (@chenyangsu), building on
discussions and references in Left to Solve notes by @ihor-sokoliuk (Moroz 1982,
Estermann-Kurokawa Euler product meromorphic continuation and natural boundary at Re(s) = 0)
and @samuelmichelich (exact pole order comparison on Re(s) > 1/2 and explicit counterexample
poles for dim >= 2).
-/

namespace OMA.P_mo_377078

open scoped NumberField Pointwise
open IsDedekindDomain OMA.S_mo_377078 Filter Topology Complex

/-! ### Section 1: Frobenius elements, inertia, finiteness of ramification, and m = 1 -/

lemma absNorm_ge_two {K : Type} [Field K] [NumberField K] (P : HeightOneSpectrum (𝓞 K)) :
    2 ≤ Ideal.absNorm P.asIdeal := by
  have h0 : Ideal.absNorm P.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot
  have h1 : Ideal.absNorm P.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr P.isPrime.ne_top
  omega

lemma exists_isFrobeniusAt (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (P : HeightOneSpectrum (𝓞 K)) :
    ∃ Q : Ideal (𝓞 L), ∃ σ : L ≃ₐ[K] L, IsFrobeniusAt K L P Q σ := by
  classical
  have : P.asIdeal.IsMaximal := P.isMaximal
  have : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  have : IsFractionRing (𝓞 L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension (𝓞 K) K L (𝓞 L)
  let : MulSemiringAction (L ≃ₐ[K] L) (𝓞 L) := IsIntegralClosure.MulSemiringAction (𝓞 K) K L (𝓞 L)
  have : IsGaloisGroup (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ K L
  obtain ⟨⟨Q, hQprime, hQover⟩⟩ := (inferInstance : Nonempty (P.asIdeal.primesOver (𝓞 L)))
  have : Q.IsPrime := hQprime
  have : Q.LiesOver P.asIdeal := hQover
  have hQne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot Q
  have : Q.IsMaximal := hQprime.isMaximal hQne
  let : Field (𝓞 K ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
  let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  have : Finite (𝓞 K ⧸ P.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient P.ne_bot
  have : Finite (𝓞 L ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQne
  let : Fintype (𝓞 K ⧸ P.asIdeal) := Fintype.ofFinite _
  let : Fintype (𝓞 L ⧸ Q) := Fintype.ofFinite _
  have : Algebra.IsAlgebraic (𝓞 K ⧸ P.asIdeal) (𝓞 L ⧸ Q) := Algebra.IsAlgebraic.of_finite _ _
  let φ : (𝓞 L ⧸ Q) ≃ₐ[𝓞 K ⧸ P.asIdeal] (𝓞 L ⧸ Q) :=
    FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 K ⧸ P.asIdeal) (𝓞 L ⧸ Q)
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective (L ≃ₐ[K] L) P.asIdeal Q φ
  refine ⟨Q, σ.1, hQprime, hQover, ?_, ?_⟩
  · exact σ.2
  · intro x
    have hq : Fintype.card (𝓞 K ⧸ P.asIdeal) = Ideal.absNorm P.asIdeal := by
      rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    have hmk : Ideal.Quotient.mk Q (galRestrict (𝓞 K) K L (𝓞 L) σ.1 x) =
        Ideal.Quotient.mk Q (x ^ Ideal.absNorm P.asIdeal) := by
      have h1 := congr_arg (fun e => e (Ideal.Quotient.mk Q x)) hσ
      change Ideal.Quotient.mk Q (σ.1 • x) = (Ideal.Quotient.mk Q x) ^ Fintype.card (𝓞 K ⧸ P.asIdeal) at h1
      rw [hq, ← map_pow] at h1
      exact h1
    exact Ideal.Quotient.eq.mp hmk

lemma inertia_eq_bot_of_unramified (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L]
    {P : HeightOneSpectrum (𝓞 K)} (hunr : Algebra.IsUnramifiedIn (𝓞 L) P.asIdeal)
    {Q : Ideal (𝓞 L)} [Q.IsPrime] [Q.LiesOver P.asIdeal]
    {τ : L ≃ₐ[K] L} (hτ : ∀ x : 𝓞 L, galRestrict (𝓞 K) K L (𝓞 L) τ x - x ∈ Q) :
    τ = 1 := by
  classical
  have : P.asIdeal.IsMaximal := P.isMaximal
  have : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  have : IsFractionRing (𝓞 L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension (𝓞 K) K L (𝓞 L)
  let : MulSemiringAction (L ≃ₐ[K] L) (𝓞 L) := IsIntegralClosure.MulSemiringAction (𝓞 K) K L (𝓞 L)
  have : IsGaloisGroup (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ K L
  have : Finite (𝓞 K ⧸ P.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient P.ne_bot
  have : PerfectField P.asIdeal.ResidueField := inferInstance
  have hram : Ideal.ramificationIdxIn P.asIdeal (𝓞 L) = 1 := by
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx P.asIdeal Q (L ≃ₐ[K] L)]
    exact hunr.ramificationIdx_eq_one inferInstance
  have hcard : Nat.card (Q.inertia (L ≃ₐ[K] L)) = 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn P.asIdeal Q, hram]
  have : Subsingleton (Q.inertia (L ≃ₐ[K] L)) := Nat.card_eq_one_iff_unique.mp hcard |>.1
  have hmem : τ ∈ Q.inertia (L ≃ₐ[K] L) := hτ
  exact congr_arg Subtype.val (Subsingleton.elim (⟨τ, hmem⟩ : Q.inertia (L ≃ₐ[K] L)) 1)

lemma isConj_of_isFrobeniusAt (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {P : HeightOneSpectrum (𝓞 K)}
    (hunr : Algebra.IsUnramifiedIn (𝓞 L) P.asIdeal)
    {Q₁ Q₂ : Ideal (𝓞 L)} {σ₁ σ₂ : L ≃ₐ[K] L}
    (h1 : IsFrobeniusAt K L P Q₁ σ₁) (h2 : IsFrobeniusAt K L P Q₂ σ₂) :
    IsConj σ₁ σ₂ := by
  classical
  have : Q₁.IsPrime := h1.1
  have : Q₁.LiesOver P.asIdeal := h1.2.1
  have : Q₂.IsPrime := h2.1
  have : Q₂.LiesOver P.asIdeal := h2.2.1
  have : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  have : IsFractionRing (𝓞 L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension (𝓞 K) K L (𝓞 L)
  let : MulSemiringAction (L ≃ₐ[K] L) (𝓞 L) := IsIntegralClosure.MulSemiringAction (𝓞 K) K L (𝓞 L)
  have : IsGaloisGroup (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ K L
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup P.asIdeal Q₁ Q₂ (L ≃ₐ[K] L)
  let g := galRestrict (𝓞 K) K L (𝓞 L)
  have hτ_map : Ideal.map (g τ) Q₁ = Q₂ := hτ
  have hconj_frob : ∀ x : 𝓞 L,
      g (τ * σ₁ * τ⁻¹) x - x ^ Ideal.absNorm P.asIdeal ∈ Q₂ := by
    intro x
    set y : 𝓞 L := g τ⁻¹ x
    have hy : g τ y = x := by
      simp only [y, map_inv]
      exact (g τ).apply_symm_apply x
    have hmem1 : g σ₁ y - y ^ Ideal.absNorm P.asIdeal ∈ Q₁ := h1.2.2.2 y
    have hmem2 : g τ (g σ₁ y - y ^ Ideal.absNorm P.asIdeal) ∈ Q₂ := by
      rw [← hτ_map]
      exact Ideal.mem_map_of_mem _ hmem1
    have heq : g τ (g σ₁ y - y ^ Ideal.absNorm P.asIdeal) =
        g (τ * σ₁ * τ⁻¹) x - x ^ Ideal.absNorm P.asIdeal := by
      rw [map_sub, map_pow, hy, map_mul, map_mul]
      rfl
    rwa [heq] at hmem2
  have hdiff : ∀ x : 𝓞 L, g ((τ * σ₁ * τ⁻¹)⁻¹ * σ₂) x - x ∈ Q₂ := by
    intro x
    set ρ₀ : L ≃ₐ[K] L := τ * σ₁ * τ⁻¹
    have hstab : Ideal.map (g ρ₀) Q₂ = Q₂ := by
      ext y
      constructor
      · intro hy
        obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (g ρ₀).surjective).mp hy
        have ha1 : (g τ).symm a ∈ Q₁ := by
          have : (g τ) ((g τ).symm a) ∈ Ideal.map (g τ) Q₁ := by
            rw [AlgEquiv.apply_symm_apply, hτ_map]; exact ha
          rwa [← Ideal.mem_comap, Ideal.comap_map_of_bijective _ (g τ).bijective] at this
        have ha2 : (g σ₁) ((g τ).symm a) ∈ Q₁ := by
          rw [← h1.2.2.1]; exact Ideal.mem_map_of_mem _ ha1
        have ha3 : (g τ) ((g σ₁) ((g τ).symm a)) ∈ Q₂ := by
          rw [← hτ_map]; exact Ideal.mem_map_of_mem _ ha2
        convert ha3 using 1
        simp only [ρ₀, map_mul, map_inv]
        rfl
      · intro hy
        have hy1 : (g τ).symm y ∈ Q₁ := by
          have : (g τ) ((g τ).symm y) ∈ Ideal.map (g τ) Q₁ := by
            rw [AlgEquiv.apply_symm_apply, hτ_map]; exact hy
          rwa [← Ideal.mem_comap, Ideal.comap_map_of_bijective _ (g τ).bijective] at this
        have hy2 : (g σ₁).symm ((g τ).symm y) ∈ Q₁ := by
          have : (g σ₁) ((g σ₁).symm ((g τ).symm y)) ∈ Ideal.map (g σ₁) Q₁ := by
            rw [AlgEquiv.apply_symm_apply, h1.2.2.1]; exact hy1
          rwa [← Ideal.mem_comap, Ideal.comap_map_of_bijective _ (g σ₁).bijective] at this
        have hy3 : (g τ) ((g σ₁).symm ((g τ).symm y)) ∈ Q₂ := by
          rw [← hτ_map]; exact Ideal.mem_map_of_mem _ hy2
        have hy4 : g ρ₀ ((g τ) ((g σ₁).symm ((g τ).symm y))) = y := by
          have hm : ρ₀ * (τ * σ₁⁻¹ * τ⁻¹) = 1 := by simp only [ρ₀]; group
          have h2' := congr_arg (fun f => f y) (map_mul g ρ₀ (τ * σ₁⁻¹ * τ⁻¹))
          rw [hm, map_one] at h2'
          simpa [map_mul, map_inv] using h2'.symm
        rw [← hy4]
        exact Ideal.mem_map_of_mem _ hy3
    set z : 𝓞 L := g (ρ₀⁻¹ * σ₂) x - x
    have h1z : g ρ₀ z =
        (g σ₂ x - x ^ Ideal.absNorm P.asIdeal) -
        (g ρ₀ x - x ^ Ideal.absNorm P.asIdeal) := by
      have hcancel : g ρ₀ (g (ρ₀⁻¹ * σ₂) x) = g σ₂ x := by
        have hm : ρ₀ * (ρ₀⁻¹ * σ₂) = σ₂ := by group
        have h2' := congr_arg (fun f => f x) (map_mul g ρ₀ (ρ₀⁻¹ * σ₂))
        rw [hm] at h2'
        exact h2'.symm
      rw [show z = g (ρ₀⁻¹ * σ₂) x - x from rfl, map_sub, hcancel]
      ring
    have hmem : g ρ₀ z ∈ Ideal.map (g ρ₀) Q₂ := by
      rw [hstab, h1z]
      exact Q₂.sub_mem (h2.2.2.2 x) (hconj_frob x)
    have hcomap : z ∈ Ideal.comap (g ρ₀) (Ideal.map (g ρ₀) Q₂) := hmem
    rwa [Ideal.comap_map_of_bijective _ (g ρ₀).bijective] at hcomap
  have heq1 : (τ * σ₁ * τ⁻¹)⁻¹ * σ₂ = 1 := inertia_eq_bot_of_unramified K L hunr hdiff
  have heq2 : τ * σ₁ * τ⁻¹ = σ₂ := inv_mul_eq_one.mp heq1
  rw [isConj_iff]
  exact ⟨τ, heq2⟩

lemma finite_ramified (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] :
    {P : HeightOneSpectrum (𝓞 K) | ¬ Algebra.IsUnramifiedIn (𝓞 L) P.asIdeal}.Finite := by
  classical
  have : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  have : IsFractionRing (𝓞 L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension (𝓞 K) K L (𝓞 L)
  have hdiff_ne : differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  let F := (UniqueFactorizationMonoid.normalizedFactors (differentIdeal (𝓞 K) (𝓞 L))).toFinset
  have hsub : {P : HeightOneSpectrum (𝓞 K) | ¬ Algebra.IsUnramifiedIn (𝓞 L) P.asIdeal} ⊆
      (fun P : HeightOneSpectrum (𝓞 K) => P.asIdeal) ⁻¹'
        ((F : Set (Ideal (𝓞 L))).image (fun Q => Q.comap (algebraMap (𝓞 K) (𝓞 L)))) := by
    intro P hP
    change ¬ Algebra.IsUnramifiedIn (𝓞 L) P.asIdeal at hP
    rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one] at hP
    push Not at hP
    obtain ⟨Q, hQprime, hQover, hne1⟩ := hP
    have : Q.IsPrime := hQprime
    have : Q.LiesOver P.asIdeal := hQover
    have : P.asIdeal.IsMaximal := P.isMaximal
    have hpos : 0 < Q.ramificationIdx (𝓞 K) := Q.ramificationIdx_pos (𝓞 K)
    have hge2 : 2 ≤ Q.ramificationIdx (𝓞 K) := by omega
    have hQne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot Q
    have hQp : Prime Q := Ideal.prime_of_isPrime hQne hQprime
    have hdvd_map : Q ^ Q.ramificationIdx (𝓞 K) ∣ P.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) := by
      have hne : P.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ :=
        (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))).not.mpr P.ne_bot
      rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count P.asIdeal Q hne]
      have hprod : Associated (UniqueFactorizationMonoid.normalizedFactors
          (P.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)))).prod (P.asIdeal.map (algebraMap (𝓞 K) (𝓞 L))) :=
        UniqueFactorizationMonoid.prod_normalizedFactors hne
      have hdvd1 : Q ^ (UniqueFactorizationMonoid.normalizedFactors
          (P.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)))).count Q ∣
          (UniqueFactorizationMonoid.normalizedFactors
            (P.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)))).prod := by
        set M := UniqueFactorizationMonoid.normalizedFactors (P.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)))
        have hle : Multiset.replicate (M.count Q) Q ≤ M := by
          rw [Multiset.le_iff_count]
          intro x
          by_cases hx : x = Q
          · subst hx; simp
          · simp [Multiset.count_replicate, Ne.symm hx]
        simpa [Multiset.prod_replicate] using Multiset.prod_dvd_prod_of_le hle
      exact hdvd1.trans hprod.dvd
    have hdvd_diff : Q ^ (Q.ramificationIdx (𝓞 K) - 1) ∣ differentIdeal (𝓞 K) (𝓞 L) :=
      pow_sub_one_dvd_differentIdeal_aux (𝓞 K) K L Q hpos.ne' P.ne_bot hdvd_map
    have hQdvd : Q ∣ differentIdeal (𝓞 K) (𝓞 L) :=
      (dvd_pow_self Q (by omega : Q.ramificationIdx (𝓞 K) - 1 ≠ 0)).trans hdvd_diff
    have hQmem : Q ∈ F := by
      rw [Multiset.mem_toFinset]
      obtain ⟨Q', hQ'mem, hassoc⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hdiff_ne hQp.irreducible hQdvd
      have hQeq : Q = Q' := associated_iff_eq.mp hassoc
      rwa [hQeq]
    exact ⟨Q, hQmem, (Ideal.over_def Q P.asIdeal).symm⟩
  have hfin_img : ((F : Set (Ideal (𝓞 L))).image (fun Q => Q.comap (algebraMap (𝓞 K) (𝓞 L)))).Finite :=
    F.finite_toSet.image _
  have hinj : Function.Injective (fun P : HeightOneSpectrum (𝓞 K) => P.asIdeal) :=
    fun _ _ h => HeightOneSpectrum.ext h
  exact (hfin_img.preimage hinj.injOn).subset hsub

lemma inertiaFixedSubmodule_eq_top_of_unramified (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {m : ℕ}
    (ρ : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin m) ℂ)
    {P : HeightOneSpectrum (𝓞 K)} (hunr : Algebra.IsUnramifiedIn (𝓞 L) P.asIdeal)
    {Q : Ideal (𝓞 L)} [Q.IsPrime] [Q.LiesOver P.asIdeal] :
    inertiaFixedSubmodule K L ρ Q = ⊤ := by
  ext v
  simp only [Submodule.mem_top, iff_true]
  intro τ hτ
  have h1 : τ = 1 := inertia_eq_bot_of_unramified K L hunr hτ
  subst h1
  simp

lemma artinLocalFactor_eq_unramified (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {m : ℕ}
    (ρ : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin m) ℂ)
    {P : HeightOneSpectrum (𝓞 K)} (hunr : Algebra.IsUnramifiedIn (𝓞 L) P.asIdeal) (s : ℂ) :
    artinLocalFactor K L ρ P s = artinUnramifiedLocalFactor K L ρ P s := by
  classical
  have hex := exists_isFrobeniusAt K L P
  unfold artinLocalFactor artinUnramifiedLocalFactor
  rw [dif_pos hex, dif_pos ⟨hunr, hex⟩]
  set Q := hex.choose
  set σ := hex.choose_spec.choose
  have hFrob := hex.choose_spec.choose_spec
  have : Q.IsPrime := hFrob.1
  have : Q.LiesOver P.asIdeal := hFrob.2.1
  have hVtop : inertiaFixedSubmodule K L ρ Q = ⊤ :=
    inertiaFixedSubmodule_eq_top_of_unramified K L ρ hunr
  dsimp only
  congr 1
  set z : ℂ := ((Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹
  let e : (inertiaFixedSubmodule K L ρ Q) ≃ₗ[ℂ] (Fin m → ℂ) :=
    (LinearEquiv.ofEq _ _ hVtop).trans Submodule.topEquiv
  have hconj : ∀ (hinv : ∀ v ∈ inertiaFixedSubmodule K L ρ Q,
      Matrix.mulVecLin (ρ σ).1 v ∈ inertiaFixedSubmodule K L ρ Q),
      LinearMap.det ((LinearMap.id : (inertiaFixedSubmodule K L ρ Q) →ₗ[ℂ] _) -
        z • LinearMap.restrict (Matrix.mulVecLin (ρ σ).1) hinv) =
      LinearMap.det ((LinearMap.id : (Fin m → ℂ) →ₗ[ℂ] _) - z • Matrix.mulVecLin (ρ σ).1) := by
    intro hinv
    rw [← LinearMap.det_conj _ e]
    congr 1
  refine (hconj _).trans ?_
  rw [← LinearMap.det_toLin' (1 - z • (ρ σ).1)]
  congr 1
  ext v i
  simp [Matrix.toLin'_apply]

lemma dim_one_coincidence (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (ρ : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin 1) ℂ) :
    (∀ (P : HeightOneSpectrum (𝓞 K)) (s : ℂ),
      Algebra.IsUnramifiedIn (𝓞 L) P.asIdeal →
      traceLocalFactor K L ρ P s = artinLocalFactor K L ρ P s) ∧
    (∀ s : ℂ, traceEulerProduct K L ρ s = artinUnramifiedLFunction K L ρ s) := by
  have hloc : ∀ (P : HeightOneSpectrum (𝓞 K)) (s : ℂ),
      traceLocalFactor K L ρ P s = artinUnramifiedLocalFactor K L ρ P s := by
    intro P s
    classical
    by_cases hunr : Algebra.IsUnramifiedIn (𝓞 L) P.asIdeal
    · have hex := exists_isFrobeniusAt K L P
      unfold traceLocalFactor chiPrime artinUnramifiedLocalFactor
      rw [dif_pos ⟨hunr, hex⟩, dif_pos ⟨hunr, hex⟩]
      congr 1
      set A := (ρ hex.choose_spec.choose).1
      set z : ℂ := ((Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹
      rw [Matrix.det_unique, Matrix.trace_fin_one]
      simp [div_eq_mul_inv, mul_comm, z]
    · unfold traceLocalFactor chiPrime artinUnramifiedLocalFactor
      rw [dif_neg (fun h => hunr h.1), dif_neg (fun h => hunr h.1)]
      simp
  refine ⟨fun P s hunr => ?_, fun s => ?_⟩
  · rw [artinLocalFactor_eq_unramified K L ρ hunr s]
    exact hloc P s
  · unfold traceEulerProduct artinUnramifiedLFunction
    exact tprod_congr fun P => hloc P s

/-! ### Section 2: Matrix / eigenvalue bounds & ideal norm summability -/

lemma linearMap_det_sub_smul_ne_zero_of_pow_eq_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {T : V →ₗ[ℂ] V} {d : ℕ} (hd : 0 < d) (hT : T ^ d = 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    LinearMap.det (LinearMap.id - z • T) ≠ 0 := by
  intro hdet
  let f : V →ₗ[ℂ] V := LinearMap.id - z • T
  have hdet' : LinearMap.det f = 0 := hdet
  have hnotinj : LinearMap.ker f ≠ ⊥ := by
    intro hker
    have hlt : ⊥ < LinearMap.ker f := LinearMap.bot_lt_ker_of_det_eq_zero hdet'
    exact hlt.ne' hker
  rw [Submodule.ne_bot_iff] at hnotinj
  obtain ⟨v, hv_ker, hv_ne⟩ := hnotinj
  rw [LinearMap.mem_ker] at hv_ker
  have hv_eq : v = z • T v := by
    simpa [f, sub_eq_zero] using hv_ker
  have hpow : ∀ k : ℕ, v = z ^ k • (T ^ k) v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, mul_smul, ← LinearMap.map_smul, ← ih]
      exact hv_eq
  have hd_eq := hpow d
  rw [hT, Module.End.one_apply] at hd_eq
  have hz_pow : z ^ d = 1 := by
    have hsub : (1 - z ^ d) • v = 0 := by
      rw [sub_smul, one_smul, ← hd_eq, sub_self]
    have h0 := (smul_eq_zero.mp hsub).resolve_right hv_ne
    exact (sub_eq_zero.mp h0).symm
  have hnorm1 : ‖z‖ ^ d = 1 := by
    rw [← norm_pow, hz_pow, norm_one]
  have hnorm_lt : ‖z‖ ^ d < 1 := pow_lt_one₀ (norm_nonneg z) hz hd.ne'
  linarith

lemma norm_root_charpoly_eq_one_of_pow_eq_one {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    {d : ℕ} (hd : 0 < d) (hA : A ^ d = 1) {μ : ℂ} (hμ : μ ∈ A.charpoly.roots) :
    ‖μ‖ = 1 := by
  have hroot : A.charpoly.IsRoot μ := Polynomial.isRoot_of_mem_roots hμ
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hroot
  let f : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) := μ • LinearMap.id - Matrix.mulVecLin A
  have hdet : LinearMap.det f = 0 := by
    have hfeq : f = Matrix.toLin' (Matrix.scalar (Fin m) μ - A) := by
      ext v i
      simp only [f, Matrix.scalar_apply]
      by_cases h : i = v
      · subst h; simp
      · simp [h]
    rw [hfeq, LinearMap.det_toLin', hroot]
  have hnotinj : LinearMap.ker f ≠ ⊥ := by
    intro hker
    have hlt : ⊥ < LinearMap.ker f := LinearMap.bot_lt_ker_of_det_eq_zero hdet
    exact hlt.ne' hker
  rw [Submodule.ne_bot_iff] at hnotinj
  obtain ⟨v, hv_ker, hv_ne⟩ := hnotinj
  rw [LinearMap.mem_ker] at hv_ker
  have heig : A.mulVec v = μ • v := by
    have h0 : μ • v - A.mulVec v = 0 := by simpa [f] using hv_ker
    exact (sub_eq_zero.mp h0).symm
  have hpow : ∀ k : ℕ, (A ^ k).mulVec v = μ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ',
        mul_comm]
  have hd_eq := hpow d
  rw [hA, Matrix.one_mulVec] at hd_eq
  have hμd : μ ^ d = 1 := by
    have hsub : (μ ^ d - 1) • v = 0 := by
      rw [sub_smul, one_smul, ← hd_eq, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)
  have hnd : ‖μ‖ ^ d = 1 := by rw [← norm_pow, hμd, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg μ) hd.ne').mp hnd

lemma det_one_sub_smul_eq_prod_roots {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (z : ℂ) :
    Matrix.det (1 - z • A) = (A.charpoly.roots.map fun μ => 1 - z * μ).prod := by
  have hsplits : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
  have hmonic : A.charpoly.Monic := A.charpoly_monic
  have hcard : A.charpoly.roots.card = m :=
    (Polynomial.splits_iff_card_roots.mp hsplits).trans (by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
  by_cases hz : z = 0
  · subst hz
    simp [Matrix.det_one]
  · have hpoly : A.charpoly = (A.charpoly.roots.map fun μ => Polynomial.X - Polynomial.C μ).prod :=
      (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
        (Polynomial.splits_iff_card_roots.mp hsplits)).symm
    have heval : A.charpoly.eval z⁻¹ = (A.charpoly.roots.map fun μ => z⁻¹ - μ).prod := by
      rw [hpoly, Polynomial.eval_multiset_prod, Multiset.map_map]
      simp
    have hdet1 : Matrix.det (1 - z • A) = z ^ m * Matrix.det (Matrix.scalar (Fin m) z⁻¹ - A) := by
      have hmat : (1 - z • A : Matrix (Fin m) (Fin m) ℂ) = z • (Matrix.scalar (Fin m) z⁻¹ - A) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
            Matrix.scalar_apply, Matrix.diagonal_apply_eq]
          rw [mul_sub, mul_inv_cancel₀ hz]
        · simp [Matrix.scalar_apply, hij]
      rw [hmat, Matrix.det_smul, Fintype.card_fin]
    have hmul : ∀ s : Multiset ℂ,
        z ^ s.card * (s.map fun μ => z⁻¹ - μ).prod = (s.map fun μ => 1 - z * μ).prod := by
      intro s
      induction s using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons,
          Multiset.map_cons, Multiset.prod_cons]
        calc
          z ^ s.card * z * ((z⁻¹ - a) * (s.map fun μ => z⁻¹ - μ).prod)
              = (z * (z⁻¹ - a)) * (z ^ s.card * (s.map fun μ => z⁻¹ - μ).prod) := by ring
          _ = (1 - z * a) * (s.map fun μ => 1 - z * μ).prod := by
              rw [ih, mul_sub, mul_inv_cancel₀ hz]
    rw [hdet1, ← Matrix.eval_charpoly, heval]
    calc z ^ m * (A.charpoly.roots.map fun μ => z⁻¹ - μ).prod
        = z ^ A.charpoly.roots.card * (A.charpoly.roots.map fun μ => z⁻¹ - μ).prod := by rw [hcard]
      _ = (A.charpoly.roots.map fun μ => 1 - z * μ).prod := hmul A.charpoly.roots

lemma norm_multiset_sum_le_card (s : Multiset ℂ) (hs : ∀ μ ∈ s, ‖μ‖ ≤ 1) :
    ‖s.sum‖ ≤ (s.card : ℝ) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    have ha := hs a (Multiset.mem_cons_self a s)
    have ih' := ih fun μ hμ => hs μ (Multiset.mem_cons_of_mem hμ)
    calc ‖a + s.sum‖ ≤ ‖a‖ + ‖s.sum‖ := norm_add_le _ _
      _ ≤ 1 + (s.card : ℝ) := add_le_add ha ih'
      _ = (s.card : ℝ) + 1 := add_comm _ _

lemma multiset_prod_one_sub_approx (s : Multiset ℂ) (hs : ∀ μ ∈ s, ‖μ‖ ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(s.map fun μ => 1 - z * μ).prod - (1 - s.sum * z)‖ ≤ (3 : ℝ) ^ s.card * ‖z‖ ^ 2 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha : ‖a‖ ≤ 1 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ μ ∈ s, ‖μ‖ ≤ 1 := fun μ hμ => hs μ (Multiset.mem_cons_of_mem hμ)
    have ih' := ih hs'
    have hsum_le : ‖s.sum‖ ≤ (s.card : ℝ) := norm_multiset_sum_le_card s hs'
    have h1a : ‖1 - z * a‖ ≤ 2 := by
      calc ‖1 - z * a‖ ≤ ‖(1 : ℂ)‖ + ‖z * a‖ := norm_sub_le _ _
        _ = 1 + ‖z‖ * ‖a‖ := by simp
        _ ≤ 1 + 1 * 1 := by gcongr
        _ = 2 := by norm_num
    have hid : (1 - z * a) * (s.map fun μ => 1 - z * μ).prod - (1 - (a + s.sum) * z) =
        (1 - z * a) * ((s.map fun μ => 1 - z * μ).prod - (1 - s.sum * z)) + a * s.sum * z ^ 2 := by
      ring
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Multiset.card_cons, pow_succ, hid]
    have hcard_le : (s.card : ℝ) ≤ (3 : ℝ) ^ s.card := by
      have hnat : ∀ n : ℕ, n ≤ 3 ^ n := by
        intro n; induction n with
        | zero => norm_num
        | succ n ihn =>
          have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num)
          calc n + 1 ≤ 3 ^ n + 3 ^ n := by omega
            _ ≤ 3 ^ n * 3 := by omega
            _ = 3 ^ (n + 1) := by rw [pow_succ]
      exact_mod_cast hnat s.card
    calc ‖(1 - z * a) * ((s.map fun μ => 1 - z * μ).prod - (1 - s.sum * z)) + a * s.sum * z ^ 2‖
        ≤ ‖(1 - z * a) * ((s.map fun μ => 1 - z * μ).prod - (1 - s.sum * z))‖ + ‖a * s.sum * z ^ 2‖ :=
          norm_add_le _ _
      _ = ‖1 - z * a‖ * ‖(s.map fun μ => 1 - z * μ).prod - (1 - s.sum * z)‖ + ‖a‖ * ‖s.sum‖ * ‖z‖ ^ 2 := by
          simp [norm_pow]
      _ ≤ 2 * ((3 : ℝ) ^ s.card * ‖z‖ ^ 2) + 1 * (s.card : ℝ) * ‖z‖ ^ 2 := by gcongr
      _ = (2 * (3 : ℝ) ^ s.card + (s.card : ℝ)) * ‖z‖ ^ 2 := by ring
      _ ≤ (2 * (3 : ℝ) ^ s.card + (3 : ℝ) ^ s.card) * ‖z‖ ^ 2 := by gcongr
      _ = (3 : ℝ) ^ s.card * 3 * ‖z‖ ^ 2 := by ring

lemma matrix_trace_norm_le_and_det_approx {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    {d : ℕ} (hd : 0 < d) (hA : A ^ d = 1) :
    ‖Matrix.trace A‖ ≤ (m : ℝ) ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 → ‖Matrix.det (1 - z • A) - (1 - Matrix.trace A * z)‖ ≤ (3 : ℝ) ^ m * ‖z‖ ^ 2 := by
  have hsplits : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
  have hcard : A.charpoly.roots.card = m :=
    (Polynomial.splits_iff_card_roots.mp hsplits).trans (by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
  have htrace : Matrix.trace A = A.charpoly.roots.sum :=
    Matrix.trace_eq_sum_roots_charpoly_of_splits hsplits
  have hroots : ∀ μ ∈ A.charpoly.roots, ‖μ‖ ≤ 1 := fun μ hμ =>
    (norm_root_charpoly_eq_one_of_pow_eq_one hd hA hμ).le
  refine ⟨?_, ?_⟩
  · rw [htrace]
    exact (norm_multiset_sum_le_card _ hroots).trans_eq (by rw [hcard])
  · intro z hz
    rw [det_one_sub_smul_eq_prod_roots, htrace]
    exact (multiset_prod_one_sub_approx A.charpoly.roots hroots hz).trans_eq (by rw [hcard])

lemma summable_absNorm_rpow {K : Type} [Field K] [NumberField K] {σ : ℝ} (hσ : 1 < σ) :
    Summable fun P : HeightOneSpectrum (𝓞 K) => ((Ideal.absNorm P.asIdeal : ℝ) ^ (-σ)) := by
  classical
  -- Map each prime ideal P of O_K to its underlying rational prime p : Nat.Primes
  have hmap : ∀ P : HeightOneSpectrum (𝓞 K),
      ∃ p : ℕ, p.Prime ∧ P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) ∧ p ≤ Ideal.absNorm P.asIdeal := by
    intro P
    let q : Ideal ℤ := P.asIdeal.comap (algebraMap ℤ (𝓞 K))
    have : q.IsPrime := Ideal.IsPrime.comap (algebraMap ℤ (𝓞 K))
    have hq_ne : q ≠ ⊥ := by
      have hmem : (Ideal.absNorm P.asIdeal : ℤ) ∈ q := by
        show algebraMap ℤ (𝓞 K) (Ideal.absNorm P.asIdeal : ℤ) ∈ P.asIdeal
        simpa using Ideal.absNorm_mem P.asIdeal
      intro hbot
      rw [hbot, Ideal.mem_bot] at hmem
      have h0 : Ideal.absNorm P.asIdeal = 0 := by exact_mod_cast hmem
      exact (Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot) h0
    obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal q
    have ha_span : q = Ideal.span {a} := ha
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, Ideal.span_singleton_zero] at ha_span
      exact hq_ne ha_span
    have ha_prime : Prime a := by
      rw [← Ideal.span_singleton_prime ha_ne, ← ha_span]
      infer_instance
    have hp : a.natAbs.Prime := Int.prime_iff_natAbs_prime.mp ha_prime
    have hspan : q = Ideal.span {(a.natAbs : ℤ)} := by
      rw [ha_span, Ideal.span_singleton_eq_span_singleton]
      exact Int.associated_natAbs a
    have hlo : P.asIdeal.LiesOver (Ideal.span {(a.natAbs : ℤ)}) := ⟨hspan.symm⟩
    have hnorm : Ideal.absNorm P.asIdeal = a.natAbs ^ ((Ideal.span {(a.natAbs : ℤ)}).inertiaDeg' P.asIdeal) :=
      Ideal.absNorm_eq_pow_inertiaDeg' P.asIdeal hp
    have : (Ideal.span {(a.natAbs : ℤ)}).IsMaximal :=
      (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp) |>.isMaximal
        (by simpa using hp.ne_zero)
    have hdeg_pos : 0 < (Ideal.span {(a.natAbs : ℤ)}).inertiaDeg' P.asIdeal :=
      Ideal.inertiaDeg'_pos _ _
    refine ⟨a.natAbs, hp, hlo, ?_⟩
    rw [hnorm]
    exact Nat.le_self_pow hdeg_pos.ne' a.natAbs
  choose f hf_prime hf_over hf_le using hmap
  have hfiber : ∀ p : ℕ, (f ⁻¹' {p}).Finite ∧ (f ⁻¹' {p}).ncard ≤ Module.finrank ℤ (𝓞 K) := by
    intro p
    by_cases hp : p.Prime
    · have : (Ideal.span {(p : ℤ)}).IsPrime :=
        (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
      have hp_ne : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by simpa using hp.ne_zero
      have : (Ideal.span {(p : ℤ)}).IsMaximal := Ideal.IsPrime.isMaximal inferInstance hp_ne
      have hsub : f ⁻¹' {p} ⊆ (fun P : HeightOneSpectrum (𝓞 K) => P.asIdeal) ⁻¹'
          (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)) := by
        intro P hP
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hP
        exact ⟨P.isPrime, hP ▸ hf_over P⟩
      have hfin_over : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).Finite :=
        Algebra.QuasiFinite.finite_primesOver _
      have hinj : Function.Injective (fun P : HeightOneSpectrum (𝓞 K) => P.asIdeal) :=
        fun _ _ h => HeightOneSpectrum.ext h
      have hfin : (f ⁻¹' {p}).Finite := (hfin_over.preimage hinj.injOn).subset hsub
      have hcard_le : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard ≤ Module.finrank ℤ (𝓞 K) := by
        have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)
        have : Fintype (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)) := hfin_over.fintype
        rw [← Set.fintypeCard_eq_ncard, ← Finset.card_univ]
        calc (Finset.univ : Finset (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K))).card
            = ∑ _ ∈ (Finset.univ : Finset (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K))), (1 : ℕ) := by simp
          _ ≤ ∑ Q ∈ (Finset.univ : Finset (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K))),
                (Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ) := by
              refine Finset.sum_le_sum fun Q _ => ?_
              have : Q.1.IsPrime := Q.2.1
              have : Q.1.LiesOver (Ideal.span {(p : ℤ)}) := Q.2.2
              exact Nat.succ_le_of_lt (Nat.mul_pos (Q.1.ramificationIdx_pos ℤ) (Q.1.inertiaDeg_pos ℤ))
          _ = Module.finrank ℤ (𝓞 K) := by convert hsum
      refine ⟨hfin, ?_⟩
      calc (f ⁻¹' {p}).ncard
          = ((fun P : HeightOneSpectrum (𝓞 K) => P.asIdeal) '' (f ⁻¹' {p})).ncard :=
            (Set.ncard_image_of_injective _ hinj).symm
        _ ≤ (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard :=
            Set.ncard_le_ncard (fun I ⟨P, hP, hI⟩ => hI ▸ hsub hP) hfin_over
        _ ≤ Module.finrank ℤ (𝓞 K) := hcard_le
    · have hempty : f ⁻¹' {p} = ∅ := by
        ext P; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro hP; exact hp (hP ▸ hf_prime P)
      simp [hempty]
  have hsum_nat : Summable fun n : ℕ => (Module.finrank ℤ (𝓞 K) : ℝ) * ((n : ℝ) ^ (-σ)) :=
    ((Real.summable_nat_rpow_inv.mpr hσ).congr fun n => by
      rw [Real.rpow_neg (Nat.cast_nonneg n)]).mul_left _
  refine summable_of_sum_le (fun P => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (c := ∑' n : ℕ, (Module.finrank ℤ (𝓞 K) : ℝ) * ((n : ℝ) ^ (-σ))) fun s => ?_
  calc ∑ P ∈ s, (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ)
      ≤ ∑ P ∈ s, ((f P : ℝ) ^ (-σ)) := by
        refine Finset.sum_le_sum fun P _ => ?_
        have hpos : (0 : ℝ) < (f P : ℝ) := Nat.cast_pos.mpr (hf_prime P).pos
        have hle : (f P : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := Nat.cast_le.mpr (hf_le P)
        exact Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
    _ = ∑ n ∈ s.image f, ∑ P ∈ s.filter (fun P => f P = n), ((f P : ℝ) ^ (-σ)) := by
        rw [Finset.sum_fiberwise_of_maps_to (fun P hP => Finset.mem_image_of_mem f hP)]
    _ ≤ ∑ n ∈ s.image f, (Module.finrank ℤ (𝓞 K) : ℝ) * ((n : ℝ) ^ (-σ)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hcongr : ∑ P ∈ s.filter (fun P => f P = n), ((f P : ℝ) ^ (-σ)) =
            ((s.filter (fun P => f P = n)).card : ℝ) * ((n : ℝ) ^ (-σ)) := by
          rw [Finset.sum_congr rfl (fun P hP => by rw [(Finset.mem_filter.mp hP).2]),
            Finset.sum_const, nsmul_eq_mul]
        rw [hcongr]
        have hcard : (s.filter (fun P => f P = n)).card ≤ Module.finrank ℤ (𝓞 K) := by
          have hsub : ((s.filter (fun P => f P = n) : Set (HeightOneSpectrum (𝓞 K)))) ⊆ f ⁻¹' {n} := by
            intro P hP; exact (Finset.mem_filter.mp hP).2
          have h1 := Set.ncard_le_ncard hsub (hfiber n).1
          rw [Set.ncard_coe_finset] at h1
          exact h1.trans (hfiber n).2
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ ≤ ∑' n : ℕ, (Module.finrank ℤ (𝓞 K) : ℝ) * ((n : ℝ) ^ (-σ)) :=
        hsum_nat.sum_le_tsum (s.image f) (fun n _ =>
          mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))

/-! ### Section 3: Analytic/meromorphic infinite products and proof of Conjunct (3) -/

lemma analyticOnNhd_exp_tsum_log_of_norm_sub_one_le {ι : Type*} {f : ι → ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) {g : ι → ℝ} (hg : Summable g)
    (hdiff : ∀ i, DifferentiableOn ℂ (f i) U)
    (hbnd : ∀ i, ∀ s ∈ U, ‖f i s - 1‖ ≤ g i)
    (hle : ∀ i, g i ≤ 1 / 2) :
    (∀ s ∈ U, HasProd (fun i => f i s) (Complex.exp (∑' i, Complex.log (f i s)))) ∧
    AnalyticOnNhd ℂ (fun s => Complex.exp (∑' i, Complex.log (f i s))) U ∧
    (∀ s ∈ U, Complex.exp (∑' i, Complex.log (f i s)) ≠ 0) := by
  have hslit : ∀ i, ∀ s ∈ U, f i s ∈ Complex.slitPlane := by
    intro i s hs
    left
    have h1 : ‖f i s - 1‖ ≤ 1 / 2 := (hbnd i s hs).trans (hle i)
    have h2 : |(f i s - 1).re| ≤ ‖f i s - 1‖ := Complex.abs_re_le_norm _
    have h3 : (f i s - 1).re = (f i s).re - 1 := by simp
    linarith [neg_abs_le (f i s - 1).re]
  have hne0 : ∀ i, ∀ s ∈ U, f i s ≠ 0 := fun i s hs => Complex.slitPlane_ne_zero (hslit i s hs)
  have hlog_bnd : ∀ i, ∀ s ∈ U, ‖Complex.log (f i s)‖ ≤ (3 / 2 : ℝ) * g i := by
    intro i s hs
    have h1 : ‖f i s - 1‖ ≤ 1 / 2 := (hbnd i s hs).trans (hle i)
    have h2 := Complex.norm_log_one_add_half_le_self h1
    rw [add_sub_cancel] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (hbnd i s hs) (by norm_num))
  have hlog_diff : ∀ i, DifferentiableOn ℂ (fun s => Complex.log (f i s)) U := by
    intro i s hs
    exact ((hdiff i s hs).differentiableAt (hU.mem_nhds hs)).clog (hslit i s hs)
      |>.differentiableWithinAt
  have hsum_diff : DifferentiableOn ℂ (fun s => ∑' i, Complex.log (f i s)) U :=
    differentiableOn_tsum_of_summable_norm (hg.mul_left (3 / 2)) hlog_diff hU hlog_bnd
  refine ⟨fun s hs => ?_, ?_, fun s _ => Complex.exp_ne_zero _⟩
  · have hsum_s : Summable fun i => Complex.log (f i s) :=
      Summable.of_norm_bounded (hg.mul_left (3 / 2)) (fun i => hlog_bnd i s hs)
    exact Complex.hasProd_of_hasSum_log (fun i => hne0 i s hs) hsum_s.hasSum
  · exact (hsum_diff.analyticOnNhd hU).cexp

lemma norm_nat_cpow_eq {n : ℕ} (hn : 0 < n) (s : ℂ) :
    ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm,
    Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]

lemma differentiable_nat_cpow_neg {n : ℕ} (hn : 0 < n) :
    Differentiable ℂ (fun s : ℂ => ((n : ℂ) ^ s)⁻¹) := by
  intro s
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcp : DifferentiableAt ℂ (fun w : ℂ => (n : ℂ) ^ w) s :=
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl hne)
  exact hcp.inv (by rw [Ne, Complex.cpow_eq_zero_iff]; push Not; exact fun h => (hne h).elim)

lemma differentiable_linearMap_det_one_sub_cpow_inv {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) {n : ℕ} (hn : 0 < n) :
    Differentiable ℂ (fun s : ℂ => LinearMap.det (LinearMap.id - ((n : ℂ) ^ s)⁻¹ • T)) := by
  let b := Module.finBasis ℂ V
  let A : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    LinearMap.toMatrix b b T
  have heq : (fun s : ℂ => LinearMap.det (LinearMap.id - ((n : ℂ) ^ s)⁻¹ • T)) =
      fun s : ℂ => Matrix.det (1 - ((n : ℂ) ^ s)⁻¹ • A) := by
    ext s
    rw [← LinearMap.det_toMatrix b]
    congr 1
    simp [A, map_sub, map_smul]
  rw [heq]
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  intro s
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine DifferentiableAt.const_mul ?_ _
  have hprod : ∀ (S : Finset (Fin (Module.finrank ℂ V))),
      DifferentiableAt ℂ (fun w : ℂ => ∏ i ∈ S, (1 - ((n : ℂ) ^ w)⁻¹ • A) (σ i) i) s := by
    intro S
    classical
    induction S using Finset.induction with
    | empty => simp [differentiableAt_const]
    | insert a t ha ih =>
      simp_rw [Finset.prod_insert ha]
      refine DifferentiableAt.mul ?_ ih
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact (differentiableAt_const _).sub
        ((differentiable_nat_cpow_neg hn s).mul (differentiableAt_const _))
  exact hprod Finset.univ

lemma analyticAt_and_ne_zero_artinLocalFactor_inv (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] {m : ℕ}
    (ρ : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin m) ℂ)
    (P : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (fun w => (artinLocalFactor K L ρ P w)⁻¹) s ∧
    (artinLocalFactor K L ρ P s)⁻¹ ≠ 0 := by
  classical
  have hex := exists_isFrobeniusAt K L P
  set Q := hex.choose
  set σ := hex.choose_spec.choose
  have hFrob := hex.choose_spec.choose_spec
  have hinv : ∀ v ∈ inertiaFixedSubmodule K L ρ Q,
      Matrix.mulVecLin (ρ σ).1 v ∈ inertiaFixedSubmodule K L ρ Q := by
    intro v hv τ hτ
    have hτ' : ∀ x : 𝓞 L, galRestrict (𝓞 K) K L (𝓞 L) (σ⁻¹ * τ * σ) x - x ∈ Q := by
      intro x
      have h1 : galRestrict (𝓞 K) K L (𝓞 L) σ
          (galRestrict (𝓞 K) K L (𝓞 L) (σ⁻¹ * τ * σ) x - x) =
          galRestrict (𝓞 K) K L (𝓞 L) τ (galRestrict (𝓞 K) K L (𝓞 L) σ x) -
            galRestrict (𝓞 K) K L (𝓞 L) σ x := by
        simp only [map_sub, map_mul, AlgEquiv.mul_apply, map_inv]
        change ((galRestrict (𝓞 K) K L (𝓞 L) σ)
          ((galRestrict (𝓞 K) K L (𝓞 L) σ).symm
            ((galRestrict (𝓞 K) K L (𝓞 L) τ) ((galRestrict (𝓞 K) K L (𝓞 L) σ) x)))) - _ = _
        rw [AlgEquiv.apply_symm_apply]
      have hmem : galRestrict (𝓞 K) K L (𝓞 L) σ
          (galRestrict (𝓞 K) K L (𝓞 L) (σ⁻¹ * τ * σ) x - x) ∈
          Ideal.map (galRestrict (𝓞 K) K L (𝓞 L) σ) Q := by
        rw [hFrob.2.2.1, h1]; exact hτ _
      have hcomap : galRestrict (𝓞 K) K L (𝓞 L) (σ⁻¹ * τ * σ) x - x ∈
          Ideal.comap (galRestrict (𝓞 K) K L (𝓞 L) σ)
            (Ideal.map (galRestrict (𝓞 K) K L (𝓞 L) σ) Q) := hmem
      rwa [Ideal.comap_map_of_bijective _ (galRestrict (𝓞 K) K L (𝓞 L) σ).bijective] at hcomap
    have hcomm : τ * σ = σ * (σ⁻¹ * τ * σ) := by group
    change Matrix.mulVec (ρ τ).1 (Matrix.mulVec (ρ σ).1 v) = Matrix.mulVec (ρ σ).1 v
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, hcomm, map_mul, Units.val_mul,
      ← Matrix.mulVec_mulVec, hv (σ⁻¹ * τ * σ) hτ']
  let T : (inertiaFixedSubmodule K L ρ Q) →ₗ[ℂ] (inertiaFixedSubmodule K L ρ Q) :=
    LinearMap.restrict (Matrix.mulVecLin (ρ σ).1) hinv
  have heq : (fun w : ℂ => (artinLocalFactor K L ρ P w)⁻¹) = fun w : ℂ =>
      LinearMap.det (LinearMap.id - ((Ideal.absNorm P.asIdeal : ℂ) ^ w)⁻¹ • T) := by
    ext w
    unfold artinLocalFactor
    rw [dif_pos hex, inv_inv]
  have hge2 : 2 ≤ Ideal.absNorm P.asIdeal := absNorm_ge_two P
  have hpos : 0 < Ideal.absNorm P.asIdeal := by omega
  have hdiff : Differentiable ℂ (fun w : ℂ => LinearMap.det (LinearMap.id - ((Ideal.absNorm P.asIdeal : ℂ) ^ w)⁻¹ • T)) :=
    differentiable_linearMap_det_one_sub_cpow_inv T hpos
  have hcard_pos : 0 < Fintype.card (L ≃ₐ[K] L) := Fintype.card_pos
  have hTpow : T ^ Fintype.card (L ≃ₐ[K] L) = 1 := by
    apply LinearMap.ext
    rintro ⟨v, hv⟩
    apply Subtype.ext
    have hpow_apply : ∀ k : ℕ, ((T ^ k) ⟨v, hv⟩ : Fin m → ℂ) = ((ρ (σ ^ k)).1).mulVec v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply]
        change Matrix.mulVec (ρ σ).1 ((T ^ k) ⟨v, hv⟩ : Fin m → ℂ) = _
        rw [ih, pow_succ', map_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
    have h1 := hpow_apply (Fintype.card (L ≃ₐ[K] L))
    rw [pow_card_eq_one, map_one] at h1
    simpa using h1
  have hz_lt : ‖((Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹‖ < 1 := by
    rw [norm_inv, norm_nat_cpow_eq hpos]
    have h1 : (1 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) ^ s.re :=
      Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < Ideal.absNorm P.asIdeal)) hs
    exact inv_lt_one_of_one_lt₀ h1
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact (hdiff.differentiableOn.analyticOnNhd isOpen_univ) s trivial
  · rw [congr_fun heq s]
    exact linearMap_det_sub_smul_ne_zero_of_pow_eq_one hcard_pos hTpow hz_lt

lemma meromorphicOrderAt_one_sub_div_cpow {n : ℕ} (hn : 2 ≤ n) (c : ℂ) (s₀ : ℂ) :
    let d : ℂ → ℂ := fun s => 1 - c / (n : ℂ) ^ s
    AnalyticAt ℂ d s₀ ∧
    (d s₀ ≠ 0 → meromorphicOrderAt d s₀ = 0) ∧
    (d s₀ = 0 → meromorphicOrderAt d s₀ = (1 : ℤ)) := by
  intro d
  have hpos : 0 < n := by omega
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hdiff : Differentiable ℂ d := by
    intro s
    have h1 : d = fun w => 1 - c * ((n : ℂ) ^ w)⁻¹ := by ext w; simp [d, div_eq_mul_inv]
    rw [h1]
    exact (differentiableAt_const _).sub ((differentiableAt_const _).mul (differentiable_nat_cpow_neg hpos s))
  have han : AnalyticAt ℂ d s₀ :=
    (hdiff.differentiableOn.analyticOnNhd isOpen_univ) s₀ trivial
  refine ⟨han, fun hne0 => ?_, fun heq0 => ?_⟩
  · rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hne0]
    rfl
  · have hc_eq : c / (n : ℂ) ^ s₀ = 1 := (sub_eq_zero.mp heq0).symm
    have hderiv : HasDerivAt d (Complex.log (n : ℂ)) s₀ := by
      have hcpow : HasDerivAt (fun w : ℂ => (n : ℂ) ^ w) ((n : ℂ) ^ s₀ * Complex.log (n : ℂ)) s₀ := by
        simpa using HasDerivAt.const_cpow (hasDerivAt_id s₀) (Or.inl hne)
      have hne_pow : (n : ℂ) ^ s₀ ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]; push Not; exact fun h => (hne h).elim
      have hdiv := (hasDerivAt_const s₀ c).div hcpow hne_pow
      have hsub := (hasDerivAt_const s₀ (1 : ℂ)).sub hdiv
      have hval : 0 - (0 * (n : ℂ) ^ s₀ - c * ((n : ℂ) ^ s₀ * Complex.log (n : ℂ))) /
          ((n : ℂ) ^ s₀) ^ 2 = Complex.log (n : ℂ) := by
        have h1 : (0 * (n : ℂ) ^ s₀ - c * ((n : ℂ) ^ s₀ * Complex.log (n : ℂ))) /
            ((n : ℂ) ^ s₀) ^ 2 = -(c / (n : ℂ) ^ s₀) * Complex.log (n : ℂ) := by
          field_simp [hne_pow]
          ring
        rw [h1, hc_eq]
        ring
      rw [hval] at hsub
      exact hsub
    have hlog_ne : Complex.log (n : ℂ) ≠ 0 := by
      have hre : (Complex.log (n : ℂ)).re = Real.log (n : ℝ) := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm,
          ← Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_re]
      intro h0
      have hre0 : Real.log (n : ℝ) = 0 := by rw [← hre, h0, Complex.zero_re]
      have hpos_log : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      linarith
    have hord1 : analyticOrderAt d s₀ = 1 :=
      han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero heq0 (by rw [hderiv.deriv]; exact hlog_ne)
    rw [han.meromorphicOrderAt_eq, hord1]
    rfl

lemma meromorphicAt_finset_prod {ι : Type*} (B : Finset ι) {f : ι → ℂ → ℂ} {s₀ : ℂ}
    (hf : ∀ i ∈ B, MeromorphicAt (f i) s₀) :
    MeromorphicAt (fun s => ∏ i ∈ B, f i s) s₀ := by
  classical
  induction B using Finset.induction with
  | empty => simp [(analyticAt_const (v := (1 : ℂ))).meromorphicAt]
  | insert a s ha ih =>
    have hfun : (fun z => ∏ i ∈ insert a s, f i z) = fun z => f a z * ∏ i ∈ s, f i z := by
      ext z; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma meromorphicOrderAt_finset_prod {ι : Type*} (B : Finset ι) {f : ι → ℂ → ℂ} {s₀ : ℂ}
    (hf : ∀ i ∈ B, MeromorphicAt (f i) s₀) :
    meromorphicOrderAt (fun s => ∏ i ∈ B, f i s) s₀ = ∑ i ∈ B, meromorphicOrderAt (f i) s₀ := by
  classical
  induction B using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    have h1 : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) s₀ := analyticAt_const
    rw [h1.meromorphicOrderAt_eq, h1.analyticOrderAt_eq_zero.mpr one_ne_zero]
    rfl
  | insert a s ha ih =>
    have hfun : (fun z => ∏ i ∈ insert a s, f i z) = fun z => f a z * ∏ i ∈ s, f i z := by
      ext z; exact Finset.prod_insert ha
    have ha_m : MeromorphicAt (f a) s₀ := hf a (Finset.mem_insert_self a s)
    have hs_m : MeromorphicAt (fun z => ∏ i ∈ s, f i z) s₀ :=
      meromorphicAt_finset_prod s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [hfun]
    change meromorphicOrderAt (f a * fun z => ∏ i ∈ s, f i z) s₀ = _
    rw [meromorphicOrderAt_mul ha_m hs_m, Finset.sum_insert ha,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma chiPrime_norm_le (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {m : ℕ}
    (ρ : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin m) ℂ)
    (P : HeightOneSpectrum (𝓞 K)) :
    ‖chiPrime K L ρ P‖ ≤ (m : ℝ) := by
  classical
  unfold chiPrime
  split_ifs with h
  · set σ := h.2.choose_spec.choose
    have hpow : ((ρ σ).1) ^ Fintype.card (L ≃ₐ[K] L) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one]; rfl
    exact (matrix_trace_norm_le_and_det_approx Fintype.card_pos hpow).1
  · simp

set_option maxHeartbeats 600000 in
lemma meromorphic_comparison_half_plane (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (m : ℕ)
    (ρ : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin m) ℂ) :
    ∃ F : ℂ → ℂ,
      MeromorphicOn F {s : ℂ | (1 / 2 : ℝ) < s.re} ∧
      (∀ s : ℂ, (1 / 2 : ℝ) < s.re →
        (∀ P : HeightOneSpectrum (𝓞 K),
          1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ s ≠ 0) →
        HasProd (fun P : HeightOneSpectrum (𝓞 K) =>
          traceLocalFactor K L ρ P s / artinLocalFactor K L ρ P s) (F s) ∧
        F s ≠ 0 ∧ AnalyticAt ℂ F s) ∧
      (∀ s : ℂ, 1 < s.re → (m : ℝ) < (2 : ℝ) ^ s.re →
        Multipliable (fun P : HeightOneSpectrum (𝓞 K) => traceLocalFactor K L ρ P s) ∧
        Multipliable (fun P : HeightOneSpectrum (𝓞 K) => artinLocalFactor K L ρ P s) ∧
        artinLFunction K L ρ s ≠ 0 ∧
        traceEulerProduct K L ρ s / artinLFunction K L ρ s = F s) ∧
      (∀ s₀ : ℂ, (1 / 2 : ℝ) < s₀.re →
        let S := {P : HeightOneSpectrum (𝓞 K) |
          1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ s₀ = 0}
        S.Finite ∧
        meromorphicOrderAt F s₀ = ((-(Nat.card S : ℤ) : ℤ) : WithTop ℤ)) := by
  classical
  let R : HeightOneSpectrum (𝓞 K) → ℂ → ℂ := fun P s =>
    traceLocalFactor K L ρ P s / artinLocalFactor K L ρ P s
  let F : ℂ → ℂ := fun s => ∏' P : HeightOneSpectrum (𝓞 K), R P s
  have hchi_le : ∀ P : HeightOneSpectrum (𝓞 K), ‖chiPrime K L ρ P‖ ≤ (m : ℝ) :=
    chiPrime_norm_le K L ρ
  have hS_fin : ∀ s₀ : ℂ, 0 < s₀.re →
      {P : HeightOneSpectrum (𝓞 K) |
        1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ s₀ = 0}.Finite := by
    intro s₀ hs₀
    let N₀ : ℕ := Nat.ceil (((m : ℝ) + 1) ^ (s₀.re⁻¹)) + 1
    have hsub : {P : HeightOneSpectrum (𝓞 K) |
        1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ s₀ = 0} ⊆
        (fun P : HeightOneSpectrum (𝓞 K) => P.asIdeal) ⁻¹'
          {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ N₀} := by
      intro P hP
      change 1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ s₀ = 0 at hP
      have h1 : chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ s₀ = 1 := (sub_eq_zero.mp hP).symm
      have hnorm : ‖chiPrime K L ρ P‖ / (Ideal.absNorm P.asIdeal : ℝ) ^ s₀.re = 1 := by
        have := congr_arg norm h1
        rw [norm_div, norm_nat_cpow_eq (by linarith [absNorm_ge_two P]), norm_one] at this
        exact this
      have hpow_pos : 0 < (Ideal.absNorm P.asIdeal : ℝ) ^ s₀.re :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by linarith [absNorm_ge_two P])) _
      have hpow_eq : (Ideal.absNorm P.asIdeal : ℝ) ^ s₀.re = ‖chiPrime K L ρ P‖ := by
        exact ((div_eq_one_iff_eq hpow_pos.ne').mp hnorm).symm
      have hpow_le : (Ideal.absNorm P.asIdeal : ℝ) ^ s₀.re ≤ (m : ℝ) + 1 := by
        linarith [hchi_le P]
      have hle_real : (Ideal.absNorm P.asIdeal : ℝ) ≤ ((m : ℝ) + 1) ^ (s₀.re⁻¹) := by
        have := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hpow_le (inv_nonneg.mpr hs₀.le)
        rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hs₀.ne', Real.rpow_one] at this
      have hle_nat : Ideal.absNorm P.asIdeal ≤ N₀ := by
        have hceil := Nat.le_ceil (((m : ℝ) + 1) ^ (s₀.re⁻¹))
        have : (Ideal.absNorm P.asIdeal : ℝ) ≤ (N₀ : ℝ) := by
          simp only [N₀, Nat.cast_add, Nat.cast_one]; linarith
        exact_mod_cast this
      exact hle_nat
    have hinj : Function.Injective (fun P : HeightOneSpectrum (𝓞 K) => P.asIdeal) :=
      fun _ _ h => HeightOneSpectrum.ext h
    exact ((Ideal.finite_setOfPred_absNorm_le N₀).preimage hinj.injOn).subset hsub
  -- Local decomposition on {s | σ₀ < s.re} for any σ₀ > 1/2
  have hdecomp : ∀ σ₀ : ℝ, (1 / 2 : ℝ) < σ₀ →
      ∃ (B : Finset (HeightOneSpectrum (𝓞 K))) (G : ℂ → ℂ),
        AnalyticOnNhd ℂ G {s : ℂ | σ₀ < s.re} ∧
        (∀ s : ℂ, σ₀ < s.re → G s ≠ 0) ∧
        (∀ s : ℂ, σ₀ < s.re →
          HasProd (fun P : {P : HeightOneSpectrum (𝓞 K) // P ∉ B} => R P.1 s) (G s)) ∧
        (∀ P : HeightOneSpectrum (𝓞 K), P ∉ B →
          ∀ s : ℂ, σ₀ < s.re → 1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ s ≠ 0) := by
    intro σ₀ hσ₀
    have hσ₀_pos : 0 < σ₀ := by linarith
    let C₀ : ℝ := 4 * (3 : ℝ) ^ m + 2 * (m : ℝ) + 2
    let N₀ : ℕ := Nat.ceil (C₀ ^ (σ₀⁻¹)) + 1
    have hfin_small : {P : HeightOneSpectrum (𝓞 K) | Ideal.absNorm P.asIdeal ≤ N₀}.Finite := by
      have hinj : Function.Injective (fun P : HeightOneSpectrum (𝓞 K) => P.asIdeal) :=
        fun _ _ h => HeightOneSpectrum.ext h
      exact (Ideal.finite_setOfPred_absNorm_le N₀).preimage hinj.injOn
    let B : Finset (HeightOneSpectrum (𝓞 K)) :=
      (finite_ramified K L).toFinset ∪ hfin_small.toFinset
    let U : Set ℂ := {s : ℂ | σ₀ < s.re}
    have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    let g : {P : HeightOneSpectrum (𝓞 K) // P ∉ B} → ℝ := fun P =>
      2 * (3 : ℝ) ^ m * ((Ideal.absNorm P.1.asIdeal : ℝ) ^ (-2 * σ₀))
    have hg_sum : Summable g := by
      have h1 := (summable_absNorm_rpow (K := K) (σ := 2 * σ₀) (by linarith)).mul_left (2 * (3 : ℝ) ^ m)
      have h2 := h1.subtype {P : HeightOneSpectrum (𝓞 K) | P ∉ B}
      exact h2.congr fun P => by simp [g, neg_mul]
    have hnotB_props : ∀ P : {P : HeightOneSpectrum (𝓞 K) // P ∉ B},
        Algebra.IsUnramifiedIn (𝓞 L) P.1.asIdeal ∧ C₀ < (Ideal.absNorm P.1.asIdeal : ℝ) ^ σ₀ := by
      intro ⟨P, hP⟩
      have hP1 : P ∉ (finite_ramified K L).toFinset := fun h => hP (Finset.mem_union_left _ h)
      have hP2 : P ∉ hfin_small.toFinset := fun h => hP (Finset.mem_union_right _ h)
      rw [Set.Finite.mem_toFinset] at hP1 hP2
      have hunr : Algebra.IsUnramifiedIn (𝓞 L) P.asIdeal := by by_contra h; exact hP1 h
      have hgtN : N₀ < Ideal.absNorm P.asIdeal := by
        change ¬ (Ideal.absNorm P.asIdeal ≤ N₀) at hP2; omega
      have hC0_pos : 0 < C₀ := by positivity
      have hgtC : C₀ ^ (σ₀⁻¹) < (Ideal.absNorm P.asIdeal : ℝ) := by
        have h1 : (N₀ : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := Nat.cast_lt.mpr hgtN
        have h2 : C₀ ^ (σ₀⁻¹) ≤ (Nat.ceil (C₀ ^ (σ₀⁻¹)) : ℝ) := Nat.le_ceil _
        have h3 : (Nat.ceil (C₀ ^ (σ₀⁻¹)) : ℝ) < (N₀ : ℝ) := by
          simp only [N₀, Nat.cast_add, Nat.cast_one]; linarith
        linarith
      have hpow : C₀ < (Ideal.absNorm P.asIdeal : ℝ) ^ σ₀ := by
        have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hC0_pos.le _) hgtC hσ₀_pos
        rwa [← Real.rpow_mul hC0_pos.le, inv_mul_cancel₀ hσ₀_pos.ne', Real.rpow_one] at h1
      exact ⟨hunr, hpow⟩
    have hg_le : ∀ P : {P : HeightOneSpectrum (𝓞 K) // P ∉ B}, g P ≤ 1 / 2 := by
      intro P
      have hpow : C₀ < (Ideal.absNorm P.1.asIdeal : ℝ) ^ σ₀ := (hnotB_props P).2
      have hge1 : (1 : ℝ) ≤ (Ideal.absNorm P.1.asIdeal : ℝ) ^ σ₀ := by
        exact Real.one_le_rpow (by exact_mod_cast (by linarith [absNorm_ge_two P.1] : 1 ≤ Ideal.absNorm P.1.asIdeal)) hσ₀_pos.le
      have hsq : C₀ ≤ (Ideal.absNorm P.1.asIdeal : ℝ) ^ (2 * σ₀) := by
        have : (Ideal.absNorm P.1.asIdeal : ℝ) ^ (2 * σ₀) =
            (Ideal.absNorm P.1.asIdeal : ℝ) ^ σ₀ * (Ideal.absNorm P.1.asIdeal : ℝ) ^ σ₀ := by
          rw [two_mul, Real.rpow_add (Nat.cast_pos.mpr (by linarith [absNorm_ge_two P.1]))]
        rw [this]
        nlinarith [hpow, hge1]
      have hC0_pos : 0 < C₀ := by positivity
      have hinv : (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-2 * σ₀) ≤ C₀⁻¹ := by
        rw [neg_mul, Real.rpow_neg (Nat.cast_nonneg _)]
        exact inv_anti₀ hC0_pos hsq
      have hle_half : 2 * (3 : ℝ) ^ m * C₀⁻¹ ≤ 1 / 2 := by
        rw [mul_inv_le_iff₀ hC0_pos]
        have h3m : (0 : ℝ) ≤ (3 : ℝ) ^ m := by positivity
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        simp only [C₀]; linarith
      calc g P = 2 * (3 : ℝ) ^ m * (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-2 * σ₀) := rfl
        _ ≤ 2 * (3 : ℝ) ^ m * C₀⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ ≤ 1 / 2 := hle_half
    have hdenom_ge : ∀ P : {P : HeightOneSpectrum (𝓞 K) // P ∉ B}, ∀ s ∈ U,
        (1 / 2 : ℝ) ≤ ‖1 - chiPrime K L ρ P.1 / (Ideal.absNorm P.1.asIdeal : ℂ) ^ s‖ := by
      intro P s hs
      have hpow : C₀ < (Ideal.absNorm P.1.asIdeal : ℝ) ^ σ₀ := (hnotB_props P).2
      have hnorm_pow : (Ideal.absNorm P.1.asIdeal : ℝ) ^ σ₀ ≤ ‖(Ideal.absNorm P.1.asIdeal : ℂ) ^ s‖ := by
        rw [norm_nat_cpow_eq (by linarith [absNorm_ge_two P.1])]
        exact Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (by linarith [absNorm_ge_two P.1] : 1 ≤ Ideal.absNorm P.1.asIdeal)) (le_of_lt hs)
      have hdiv_le : ‖chiPrime K L ρ P.1 / (Ideal.absNorm P.1.asIdeal : ℂ) ^ s‖ ≤ 1 / 2 := by
        rw [norm_div]
        have hden_pos : 0 < ‖(Ideal.absNorm P.1.asIdeal : ℂ) ^ s‖ := by
          have : 0 < C₀ := by positivity
          linarith
        rw [div_le_iff₀ hden_pos]
        have h3m : (0 : ℝ) ≤ (3 : ℝ) ^ m := by positivity
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hchi := hchi_le P.1
        have hC0_le : 2 * (m : ℝ) ≤ C₀ := by simp only [C₀]; linarith
        linarith
      have htri := norm_sub_norm_le (1 : ℂ) (chiPrime K L ρ P.1 / (Ideal.absNorm P.1.asIdeal : ℂ) ^ s)
      rw [norm_one] at htri
      linarith
    have hR_diff : ∀ P : {P : HeightOneSpectrum (𝓞 K) // P ∉ B},
        DifferentiableOn ℂ (fun s => R P.1 s) U := by
      intro P s hs
      have h1 : (fun w => R P.1 w) = fun w =>
          (artinLocalFactor K L ρ P.1 w)⁻¹ / (1 - chiPrime K L ρ P.1 / (Ideal.absNorm P.1.asIdeal : ℂ) ^ w) := by
        ext w; simp only [R, traceLocalFactor, div_eq_mul_inv]; ring
      rw [h1]
      have han_num := (analyticAt_and_ne_zero_artinLocalFactor_inv K L ρ P.1 (lt_trans hσ₀_pos hs)).1
      have han_den := (meromorphicOrderAt_one_sub_div_cpow (absNorm_ge_two P.1) (chiPrime K L ρ P.1) s).1
      have hden_ne : 1 - chiPrime K L ρ P.1 / (Ideal.absNorm P.1.asIdeal : ℂ) ^ s ≠ 0 := by
        have := hdenom_ge P s hs
        intro h0; rw [h0, norm_zero] at this; linarith
      exact (han_num.differentiableAt.div han_den.differentiableAt hden_ne).differentiableWithinAt
    have hR_bnd : ∀ P : {P : HeightOneSpectrum (𝓞 K) // P ∉ B}, ∀ s ∈ U,
        ‖R P.1 s - 1‖ ≤ g P := by
      intro P s hs
      have hunr : Algebra.IsUnramifiedIn (𝓞 L) P.1.asIdeal := (hnotB_props P).1
      have hex := exists_isFrobeniusAt K L P.1
      have hR_eq : R P.1 s =
          Matrix.det (1 - ((Ideal.absNorm P.1.asIdeal : ℂ) ^ s)⁻¹ • (ρ hex.choose_spec.choose).1) /
          (1 - Matrix.trace (ρ hex.choose_spec.choose).1 * ((Ideal.absNorm P.1.asIdeal : ℂ) ^ s)⁻¹) := by
        simp only [R, artinLocalFactor_eq_unramified K L ρ hunr s]
        unfold traceLocalFactor chiPrime artinUnramifiedLocalFactor
        rw [dif_pos ⟨hunr, hex⟩, dif_pos ⟨hunr, hex⟩]
        simp only [div_eq_mul_inv, inv_inv]
        ring
      set A := (ρ hex.choose_spec.choose).1
      set z : ℂ := ((Ideal.absNorm P.1.asIdeal : ℂ) ^ s)⁻¹
      have hz_norm : ‖z‖ ≤ (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-σ₀) := by
        rw [norm_inv, norm_nat_cpow_eq (by linarith [absNorm_ge_two P.1]),
          Real.rpow_neg (Nat.cast_nonneg _)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by linarith [absNorm_ge_two P.1])) _)
          (Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (by linarith [absNorm_ge_two P.1] : 1 ≤ Ideal.absNorm P.1.asIdeal)) (le_of_lt hs))
      have hz_le1 : ‖z‖ ≤ 1 := by
        calc ‖z‖ ≤ (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-σ₀) := hz_norm
          _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
              (by exact_mod_cast (by linarith [absNorm_ge_two P.1] : 1 ≤ Ideal.absNorm P.1.asIdeal)) (by linarith)
      have hApow : A ^ Fintype.card (L ≃ₐ[K] L) = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one]; rfl
      have happrox := (matrix_trace_norm_le_and_det_approx Fintype.card_pos hApow).2 z hz_le1
      have hden_ge : (1 / 2 : ℝ) ≤ ‖1 - Matrix.trace A * z‖ := by
        have := hdenom_ge P s hs
        unfold chiPrime at this
        rw [dif_pos ⟨hunr, hex⟩] at this
        simpa [A, z, div_eq_mul_inv] using this
      have hden_ne : 1 - Matrix.trace A * z ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hden_ge; linarith
      rw [hR_eq, div_sub_one hden_ne, norm_div]
      calc ‖Matrix.det (1 - z • A) - (1 - Matrix.trace A * z)‖ / ‖1 - Matrix.trace A * z‖
          ≤ ((3 : ℝ) ^ m * ‖z‖ ^ 2) / (1 / 2) := by gcongr
        _ = 2 * (3 : ℝ) ^ m * ‖z‖ ^ 2 := by ring
        _ ≤ 2 * (3 : ℝ) ^ m * ((Ideal.absNorm P.1.asIdeal : ℝ) ^ (-σ₀)) ^ 2 := by
            gcongr
        _ = g P := by
            simp only [g]
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
            congr 1; push_cast; ring
    obtain ⟨hG_prod, hG_an, hG_ne⟩ :=
      analyticOnNhd_exp_tsum_log_of_norm_sub_one_le hU hg_sum hR_diff hR_bnd hg_le
    refine ⟨B, fun s => Complex.exp (∑' P : {P : HeightOneSpectrum (𝓞 K) // P ∉ B}, Complex.log (R P.1 s)),
      hG_an, hG_ne, hG_prod, fun P hP s hs => ?_⟩
    have := hdenom_ge ⟨P, hP⟩ s hs
    intro h0; rw [h0, norm_zero] at this; linarith
  -- Helper: local meromorphic representation H_B on {s | σ₀ < s.re}
  have hlocal_rep : ∀ (s₀ : ℂ), (1 / 2 : ℝ) < s₀.re →
      ∃ (B : Finset (HeightOneSpectrum (𝓞 K))) (G : ℂ → ℂ),
        AnalyticAt ℂ G s₀ ∧ G s₀ ≠ 0 ∧
        (∀ P : HeightOneSpectrum (𝓞 K), P ∉ B →
          1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ s₀ ≠ 0) ∧
        (F =ᶠ[𝓝[≠] s₀] fun s => (∏ P ∈ B, R P s) * G s) ∧
        ((∀ P : HeightOneSpectrum (𝓞 K),
            1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ s₀ ≠ 0) →
          HasProd (fun P => R P s₀) ((∏ P ∈ B, R P s₀) * G s₀) ∧
          F =ᶠ[𝓝 s₀] fun s => (∏ P ∈ B, R P s) * G s) := by
    intro s₀ hs₀
    let σ₀ : ℝ := (1 / 2 + s₀.re) / 2
    have hσ₀_gt : (1 / 2 : ℝ) < σ₀ := by simp only [σ₀]; linarith
    have hσ₀_lt : σ₀ < s₀.re := by simp only [σ₀]; linarith
    obtain ⟨B, G, hG_an, hG_ne, hG_prod, hnotB_ne⟩ := hdecomp σ₀ hσ₀_gt
    have hU_mem : {s : ℂ | σ₀ < s.re} ∈ 𝓝 s₀ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hσ₀_lt
    have hprod_at : ∀ s : ℂ, σ₀ < s.re →
        HasProd (fun P => R P s) ((∏ P ∈ B, R P s) * G s) := by
      intro s hs
      exact (B.hasProd (fun P => R P s)).mul_compl (hG_prod s hs)
    refine ⟨B, G, hG_an s₀ hσ₀_lt, hG_ne s₀ hσ₀_lt, fun P hP => hnotB_ne P hP s₀ hσ₀_lt, ?_, ?_⟩
    · filter_upwards [nhdsWithin_le_nhds hU_mem] with s hs
      exact (hprod_at s hs).tprod_eq
    · intro _
      refine ⟨hprod_at s₀ hσ₀_lt, ?_⟩
      filter_upwards [hU_mem] with s hs
      exact (hprod_at s hs).tprod_eq
  -- Now prove all 4 parts of Conjunct (3)!
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · -- (3a) MeromorphicOn F {s | 1/2 < s.re}
    intro s₀ hs₀
    have hs₀' : (1 / 2 : ℝ) < s₀.re := hs₀
    obtain ⟨B, G, hG_an, _, _, heq_nhds, _⟩ := hlocal_rep s₀ hs₀'
    have hH_mero : MeromorphicAt (fun s => (∏ P ∈ B, R P s) * G s) s₀ := by
      refine MeromorphicAt.mul ?_ hG_an.meromorphicAt
      refine meromorphicAt_finset_prod B fun P _ => ?_
      have h1 : R P = fun w =>
          (artinLocalFactor K L ρ P w)⁻¹ / (1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ w) := by
        ext w; simp only [R, traceLocalFactor, div_eq_mul_inv]; ring
      rw [h1]
      exact (analyticAt_and_ne_zero_artinLocalFactor_inv K L ρ P (by linarith)).1.meromorphicAt.div
        (meromorphicOrderAt_one_sub_div_cpow (absNorm_ge_two P) (chiPrime K L ρ P) s₀).1.meromorphicAt
    exact hH_mero.congr heq_nhds.symm
  · -- (3b) Agreement, nonvanishing, analyticity when no denominator vanishes
    intro s₀ hs₀ hne_all
    obtain ⟨B, G, hG_an, hG_ne, _, _, hfull⟩ := hlocal_rep s₀ hs₀
    obtain ⟨hprod, heq_nhds⟩ := hfull hne_all
    have hR_an_ne : ∀ P ∈ B, AnalyticAt ℂ (fun s => R P s) s₀ ∧ R P s₀ ≠ 0 := by
      intro P _
      have h1 : (fun w => R P w) = fun w =>
          (artinLocalFactor K L ρ P w)⁻¹ / (1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ w) := by
        ext w; simp only [R, traceLocalFactor, div_eq_mul_inv]; ring
      have h1s : R P s₀ = (artinLocalFactor K L ρ P s₀)⁻¹ /
          (1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ s₀) := congr_fun h1 s₀
      rw [h1, h1s]
      obtain ⟨hnum_an, hnum_ne⟩ := analyticAt_and_ne_zero_artinLocalFactor_inv K L ρ P (by linarith)
      have hden_an := (meromorphicOrderAt_one_sub_div_cpow (absNorm_ge_two P) (chiPrime K L ρ P) s₀).1
      exact ⟨hnum_an.div hden_an (hne_all P), div_ne_zero hnum_ne (hne_all P)⟩
    have hH_an : AnalyticAt ℂ (fun s => (∏ P ∈ B, R P s) * G s) s₀ :=
      (Finset.analyticAt_fun_prod B fun P hP => (hR_an_ne P hP).1).mul hG_an
    have hH_ne : (∏ P ∈ B, R P s₀) * G s₀ ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun P hP => (hR_an_ne P hP).2) hG_ne
    have hFeq : F s₀ = (∏ P ∈ B, R P s₀) * G s₀ := hprod.tprod_eq
    exact ⟨hFeq ▸ hprod, hFeq ▸ hH_ne, hH_an.congr heq_nhds.symm⟩
  · -- (3c) Convergence of M(s, ρ) and L(s, ρ) on {1 < s.re ∧ m < 2 ^ s.re}
    intro s hs1 hsm
    have hs_pos : 0 < s.re := by linarith
    have hchi_div_lt : ∀ P : HeightOneSpectrum (𝓞 K),
        ‖chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ s‖ < 1 := by
      intro P
      rw [norm_div, norm_nat_cpow_eq (by linarith [absNorm_ge_two P])]
      have h2le : (2 : ℝ) ^ s.re ≤ (Ideal.absNorm P.asIdeal : ℝ) ^ s.re :=
        Real.rpow_le_rpow (by norm_num) (by exact_mod_cast absNorm_ge_two P) hs_pos.le
      have hpos : 0 < (Ideal.absNorm P.asIdeal : ℝ) ^ s.re :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by linarith [absNorm_ge_two P])) _
      rw [div_lt_one hpos]
      linarith [hchi_le P]
    -- Show traceLocalFactor is Multipliable
    have hM_mult : Multipliable (fun P : HeightOneSpectrum (𝓞 K) => traceLocalFactor K L ρ P s) := by
      let N₁ : ℕ := Nat.ceil ((4 * (m : ℝ) + 2) ^ (s.re⁻¹)) + 1
      have hfin1 : {P : HeightOneSpectrum (𝓞 K) | Ideal.absNorm P.asIdeal ≤ N₁}.Finite := by
        have hinj : Function.Injective (fun P : HeightOneSpectrum (𝓞 K) => P.asIdeal) :=
          fun _ _ h => HeightOneSpectrum.ext h
        exact (Ideal.finite_setOfPred_absNorm_le N₁).preimage hinj.injOn
      let B₁ : Finset (HeightOneSpectrum (𝓞 K)) := hfin1.toFinset
      have htail_sum : Summable fun P : {P : HeightOneSpectrum (𝓞 K) // P ∉ B₁} =>
          Complex.log (traceLocalFactor K L ρ P.1 s) := by
        have hdom := ((summable_absNorm_rpow (K := K) hs1).mul_left (3 * (m : ℝ))).subtype
          {P : HeightOneSpectrum (𝓞 K) | P ∉ B₁}
        refine Summable.of_norm_bounded hdom fun ⟨P, hP⟩ => ?_
        have hgtN : N₁ < Ideal.absNorm P.asIdeal := by
          rw [Set.Finite.mem_toFinset] at hP; change ¬ (Ideal.absNorm P.asIdeal ≤ N₁) at hP; omega
        have hC_pos : 0 < (4 * (m : ℝ) + 2) := by positivity
        have hpow_gt : 4 * (m : ℝ) + 2 < (Ideal.absNorm P.asIdeal : ℝ) ^ s.re := by
          have h1 : (4 * (m : ℝ) + 2) ^ (s.re⁻¹) < (Ideal.absNorm P.asIdeal : ℝ) := by
            have ha := Nat.le_ceil ((4 * (m : ℝ) + 2) ^ (s.re⁻¹))
            have hb : (N₁ : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := Nat.cast_lt.mpr hgtN
            simp only [N₁, Nat.cast_add, Nat.cast_one] at hb; linarith
          have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hC_pos.le _) h1 hs_pos
          rwa [← Real.rpow_mul hC_pos.le, inv_mul_cancel₀ hs_pos.ne', Real.rpow_one] at h2
        set w : ℂ := chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ s
        have hw4 : ‖w‖ ≤ 1 / 4 := by
          rw [norm_div, norm_nat_cpow_eq (by linarith [absNorm_ge_two P])]
          rw [div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by linarith [absNorm_ge_two P])) _)]
          linarith [hchi_le P]
        have hden_ge : (1 / 2 : ℝ) ≤ ‖1 - w‖ := by
          have := norm_sub_norm_le (1 : ℂ) w; rw [norm_one] at this; linarith
        have hden_ne : 1 - w ≠ 0 := by intro h0; rw [h0, norm_zero] at hden_ge; linarith
        have hsub : traceLocalFactor K L ρ P s - 1 = w / (1 - w) := by
          change (1 - w)⁻¹ - 1 = w / (1 - w)
          field_simp [hden_ne]
          ring
        have hnorm_sub : ‖traceLocalFactor K L ρ P s - 1‖ ≤ 2 * ‖w‖ := by
          rw [hsub, norm_div]
          calc ‖w‖ / ‖1 - w‖ ≤ ‖w‖ / (1 / 2) := by gcongr
            _ = 2 * ‖w‖ := by ring
        have hhalf : ‖traceLocalFactor K L ρ P s - 1‖ ≤ 1 / 2 := by linarith
        have hlog := Complex.norm_log_one_add_half_le_self hhalf
        rw [add_sub_cancel] at hlog
        calc ‖Complex.log (traceLocalFactor K L ρ P s)‖
            ≤ (3 / 2) * ‖traceLocalFactor K L ρ P s - 1‖ := hlog
          _ ≤ (3 / 2) * (2 * ‖w‖) := by gcongr
          _ = 3 * ‖w‖ := by ring
          _ ≤ 3 * ((m : ℝ) * (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re)) := by
              rw [norm_div, norm_nat_cpow_eq (by linarith [absNorm_ge_two P]),
                div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _)]
              gcongr; exact hchi_le P
          _ = 3 * (m : ℝ) * (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re) := by ring
      have htail_ne : ∀ P : {P : HeightOneSpectrum (𝓞 K) // P ∉ B₁},
          traceLocalFactor K L ρ P.1 s ≠ 0 := by
        intro P
        simp only [traceLocalFactor, ne_eq, inv_eq_zero]
        intro h0
        have := hchi_div_lt P.1
        rw [← sub_eq_zero.mp h0, norm_one] at this
        linarith
      exact ((B₁.hasProd (fun P => traceLocalFactor K L ρ P s)).mul_compl
        (Complex.hasProd_of_hasSum_log htail_ne htail_sum.hasSum)).multipliable
    -- Show artinLocalFactor is Multipliable and artinLFunction ≠ 0
    have hL_prod_ne : Multipliable (fun P : HeightOneSpectrum (𝓞 K) => artinLocalFactor K L ρ P s) ∧
        artinLFunction K L ρ s ≠ 0 := by
      let N₂ : ℕ := Nat.ceil ((4 * (m : ℝ) + 4 * (3 : ℝ) ^ m + 4) ^ (s.re⁻¹)) + 1
      have hfin2 : {P : HeightOneSpectrum (𝓞 K) | Ideal.absNorm P.asIdeal ≤ N₂}.Finite := by
        have hinj : Function.Injective (fun P : HeightOneSpectrum (𝓞 K) => P.asIdeal) :=
          fun _ _ h => HeightOneSpectrum.ext h
        exact (Ideal.finite_setOfPred_absNorm_le N₂).preimage hinj.injOn
      let B₂ : Finset (HeightOneSpectrum (𝓞 K)) :=
        (finite_ramified K L).toFinset ∪ hfin2.toFinset
      have htail_sum : Summable fun P : {P : HeightOneSpectrum (𝓞 K) // P ∉ B₂} =>
          Complex.log (artinLocalFactor K L ρ P.1 s) := by
        have hdom := ((summable_absNorm_rpow (K := K) hs1).mul_left
          (3 * ((m : ℝ) + (3 : ℝ) ^ m))).subtype {P : HeightOneSpectrum (𝓞 K) | P ∉ B₂}
        refine Summable.of_norm_bounded hdom fun ⟨P, hP⟩ => ?_
        have hP1 : P ∉ (finite_ramified K L).toFinset := fun h => hP (Finset.mem_union_left _ h)
        have hP2 : P ∉ hfin2.toFinset := fun h => hP (Finset.mem_union_right _ h)
        rw [Set.Finite.mem_toFinset] at hP1 hP2
        have hunr : Algebra.IsUnramifiedIn (𝓞 L) P.asIdeal := by by_contra h; exact hP1 h
        have hgtN : N₂ < Ideal.absNorm P.asIdeal := by
          change ¬ (Ideal.absNorm P.asIdeal ≤ N₂) at hP2; omega
        have hC_pos : 0 < 4 * (m : ℝ) + 4 * (3 : ℝ) ^ m + 4 := by positivity
        have hpow_gt : 4 * (m : ℝ) + 4 * (3 : ℝ) ^ m + 4 < (Ideal.absNorm P.asIdeal : ℝ) ^ s.re := by
          have h1 : (4 * (m : ℝ) + 4 * (3 : ℝ) ^ m + 4) ^ (s.re⁻¹) < (Ideal.absNorm P.asIdeal : ℝ) := by
            have ha := Nat.le_ceil ((4 * (m : ℝ) + 4 * (3 : ℝ) ^ m + 4) ^ (s.re⁻¹))
            have hb : (N₂ : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := Nat.cast_lt.mpr hgtN
            simp only [N₂, Nat.cast_add, Nat.cast_one] at hb; linarith
          have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hC_pos.le _) h1 hs_pos
          rwa [← Real.rpow_mul hC_pos.le, inv_mul_cancel₀ hs_pos.ne', Real.rpow_one] at h2
        have hex := exists_isFrobeniusAt K L P
        rw [artinLocalFactor_eq_unramified K L ρ hunr s]
        unfold artinUnramifiedLocalFactor
        rw [dif_pos ⟨hunr, hex⟩]
        set A := (ρ hex.choose_spec.choose).1
        set z : ℂ := ((Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹
        have hz_norm : ‖z‖ = (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re) := by
          rw [norm_inv, norm_nat_cpow_eq (by linarith [absNorm_ge_two P]),
            Real.rpow_neg (Nat.cast_nonneg _)]
        have hz_le1 : ‖z‖ ≤ 1 := by
          rw [hz_norm]
          exact Real.rpow_le_one_of_one_le_of_nonpos
            (by exact_mod_cast (by linarith [absNorm_ge_two P] : 1 ≤ Ideal.absNorm P.asIdeal))
            (neg_nonpos.mpr hs_pos.le)
        have hApow : A ^ Fintype.card (L ≃ₐ[K] L) = 1 := by
          rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one]; rfl
        have htr := (matrix_trace_norm_le_and_det_approx Fintype.card_pos hApow).1
        have hdet_ap := (matrix_trace_norm_le_and_det_approx Fintype.card_pos hApow).2 z hz_le1
        have hdet_sub : ‖Matrix.det (1 - z • A) - 1‖ ≤ ((m : ℝ) + (3 : ℝ) ^ m) * ‖z‖ := by
          have hid : Matrix.det (1 - z • A) - 1 =
              (Matrix.det (1 - z • A) - (1 - Matrix.trace A * z)) - Matrix.trace A * z := by ring
          rw [hid]
          calc ‖(Matrix.det (1 - z • A) - (1 - Matrix.trace A * z)) - Matrix.trace A * z‖
              ≤ ‖Matrix.det (1 - z • A) - (1 - Matrix.trace A * z)‖ + ‖Matrix.trace A * z‖ := norm_sub_le _ _
            _ ≤ (3 : ℝ) ^ m * ‖z‖ ^ 2 + (m : ℝ) * ‖z‖ := by
                gcongr; rw [norm_mul]; gcongr
            _ ≤ (3 : ℝ) ^ m * ‖z‖ + (m : ℝ) * ‖z‖ := by
                have hsq : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith [norm_nonneg z, hz_le1]
                gcongr
            _ = ((m : ℝ) + (3 : ℝ) ^ m) * ‖z‖ := by ring
        have hdet_quarter : ‖Matrix.det (1 - z • A) - 1‖ ≤ 1 / 4 := by
          have hpos_p : 0 < (Ideal.absNorm P.asIdeal : ℝ) ^ s.re :=
            Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by linarith [absNorm_ge_two P])) _
          have hinv_le : ‖z‖ ≤ (4 * (m : ℝ) + 4 * (3 : ℝ) ^ m + 4)⁻¹ := by
            rw [hz_norm, Real.rpow_neg (Nat.cast_nonneg _)]
            exact inv_anti₀ hC_pos hpow_gt.le
          calc ‖Matrix.det (1 - z • A) - 1‖
              ≤ ((m : ℝ) + (3 : ℝ) ^ m) * (4 * (m : ℝ) + 4 * (3 : ℝ) ^ m + 4)⁻¹ := by
                exact hdet_sub.trans (mul_le_mul_of_nonneg_left hinv_le (by positivity))
            _ ≤ 1 / 4 := by
                rw [mul_inv_le_iff₀ hC_pos]; linarith
        have hdet_ge : (1 / 2 : ℝ) ≤ ‖Matrix.det (1 - z • A)‖ := by
          have := norm_sub_norm_le (1 : ℂ) (1 - Matrix.det (1 - z • A))
          rw [sub_sub_cancel, norm_one, norm_sub_rev] at this
          linarith
        have hdet_ne : Matrix.det (1 - z • A) ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hdet_ge; linarith
        have hinv_sub : ‖(Matrix.det (1 - z • A))⁻¹ - 1‖ ≤ 2 * ‖Matrix.det (1 - z • A) - 1‖ := by
          have h1 : (Matrix.det (1 - z • A))⁻¹ - 1 = -(Matrix.det (1 - z • A) - 1) / Matrix.det (1 - z • A) := by
            field_simp [hdet_ne]; ring
          rw [h1, norm_div, norm_neg]
          calc ‖Matrix.det (1 - z • A) - 1‖ / ‖Matrix.det (1 - z • A)‖
              ≤ ‖Matrix.det (1 - z • A) - 1‖ / (1 / 2) := by gcongr
            _ = 2 * ‖Matrix.det (1 - z • A) - 1‖ := by ring
        have hhalf : ‖(Matrix.det (1 - z • A))⁻¹ - 1‖ ≤ 1 / 2 := by linarith
        have hlog := Complex.norm_log_one_add_half_le_self hhalf
        rw [add_sub_cancel] at hlog
        calc ‖Complex.log (Matrix.det (1 - z • A))⁻¹‖
            ≤ (3 / 2) * ‖(Matrix.det (1 - z • A))⁻¹ - 1‖ := hlog
          _ ≤ (3 / 2) * (2 * (((m : ℝ) + (3 : ℝ) ^ m) * ‖z‖)) := by
              have : ‖(Matrix.det (1 - z • A))⁻¹ - 1‖ ≤ 2 * (((m : ℝ) + (3 : ℝ) ^ m) * ‖z‖) := by linarith
              gcongr
          _ = 3 * ((m : ℝ) + (3 : ℝ) ^ m) * (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re) := by
              rw [hz_norm]; ring
      have hL_ne_all : ∀ P : HeightOneSpectrum (𝓞 K), artinLocalFactor K L ρ P s ≠ 0 := by
        intro P h0
        have h := (analyticAt_and_ne_zero_artinLocalFactor_inv K L ρ P hs_pos).2
        rw [h0, inv_zero] at h
        exact h rfl
      have htail_prod : HasProd ((fun P => artinLocalFactor K L ρ P s) ∘ (Subtype.val : (↑(B₂ : Set (HeightOneSpectrum (𝓞 K)))ᶜ) → _))
          (Complex.exp (∑' P : {P : HeightOneSpectrum (𝓞 K) // P ∉ B₂}, Complex.log (artinLocalFactor K L ρ P.1 s))) :=
        Complex.hasProd_of_hasSum_log (fun P => hL_ne_all P.1) htail_sum.hasSum
      have hfull_prod := (B₂.hasProd (fun P => artinLocalFactor K L ρ P s)).mul_compl htail_prod
      refine ⟨hfull_prod.multipliable, ?_⟩
      rw [artinLFunction, hfull_prod.tprod_eq]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun P _ => hL_ne_all P) (Complex.exp_ne_zero _)
    have hdiv_eq : traceEulerProduct K L ρ s / artinLFunction K L ρ s = F s := by
      unfold traceEulerProduct artinLFunction
      have hL_ne_all : ∀ P : HeightOneSpectrum (𝓞 K), artinLocalFactor K L ρ P s ≠ 0 := by
        intro P h0
        have h := (analyticAt_and_ne_zero_artinLocalFactor_inv K L ρ P hs_pos).2
        rw [h0, inv_zero] at h
        exact h rfl
      exact (hM_mult.hasProd.div₀ hL_prod_ne.1.hasProd hL_prod_ne.2).tprod_eq.symm
    exact ⟨hM_mult, hL_prod_ne.1, hL_prod_ne.2, hdiv_eq⟩
  · -- (3d) Exact pole order formula on {Re(s) > 1/2}
    intro s₀ hs₀
    dsimp only
    refine ⟨hS_fin s₀ (by linarith), ?_⟩
    obtain ⟨B, G, hG_an, hG_ne, hnotB_ne, heq_nhds, _⟩ := hlocal_rep s₀ hs₀
    rw [meromorphicOrderAt_congr heq_nhds]
    have hB_mero : ∀ P ∈ B, MeromorphicAt (fun s => R P s) s₀ := by
      intro P _
      have h1 : R P = fun w =>
          (artinLocalFactor K L ρ P w)⁻¹ / (1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ w) := by
        ext w; simp only [R, traceLocalFactor, div_eq_mul_inv]; ring
      change MeromorphicAt (R P) s₀
      rw [h1]
      exact (analyticAt_and_ne_zero_artinLocalFactor_inv K L ρ P (by linarith)).1.meromorphicAt.div
        (meromorphicOrderAt_one_sub_div_cpow (absNorm_ge_two P) (chiPrime K L ρ P) s₀).1.meromorphicAt
    have hprod_mero : MeromorphicAt (fun s => ∏ P ∈ B, R P s) s₀ :=
      meromorphicAt_finset_prod B hB_mero
    change meromorphicOrderAt ((fun s => ∏ P ∈ B, R P s) * G) s₀ = _
    rw [meromorphicOrderAt_mul hprod_mero hG_an.meromorphicAt]
    have hG_ord : meromorphicOrderAt G s₀ = 0 := by
      rw [hG_an.meromorphicOrderAt_eq, hG_an.analyticOrderAt_eq_zero.mpr hG_ne]; rfl
    rw [hG_ord, add_zero, meromorphicOrderAt_finset_prod B hB_mero]
    have hR_ord : ∀ P ∈ B, meromorphicOrderAt (fun s => R P s) s₀ =
        if 1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ s₀ = 0 then ((-1 : ℤ) : WithTop ℤ) else 0 := by
      intro P _
      have h1 : R P = fun w =>
          (artinLocalFactor K L ρ P w)⁻¹ / (1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ w) := by
        ext w; simp only [R, traceLocalFactor, div_eq_mul_inv]; ring
      change meromorphicOrderAt (R P) s₀ = _
      rw [h1]
      obtain ⟨hnum_an, hnum_ne⟩ := analyticAt_and_ne_zero_artinLocalFactor_inv K L ρ P (by linarith)
      obtain ⟨hden_an, hden_ne0, hden_eq0⟩ :=
        meromorphicOrderAt_one_sub_div_cpow (absNorm_ge_two P) (chiPrime K L ρ P) s₀
      change meromorphicOrderAt ((fun w : ℂ => (artinLocalFactor K L ρ P w)⁻¹) /
        (fun w : ℂ => 1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ w)) s₀ = _
      rw [meromorphicOrderAt_div hnum_an.meromorphicAt hden_an.meromorphicAt]
      have hnum_ord : meromorphicOrderAt (fun w => (artinLocalFactor K L ρ P w)⁻¹) s₀ = 0 := by
        rw [hnum_an.meromorphicOrderAt_eq, hnum_an.analyticOrderAt_eq_zero.mpr hnum_ne]; rfl
      rw [hnum_ord]
      split_ifs with h0
      · rw [hden_eq0 h0]; rfl
      · rw [hden_ne0 h0]; rfl
    rw [Finset.sum_congr rfl hR_ord, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const]
    have hfilter_eq : (B.filter fun P => 1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ s₀ = 0).card =
        Nat.card {P : HeightOneSpectrum (𝓞 K) |
          1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ s₀ = 0} := by
      let Sfin := B.filter fun P => 1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ s₀ = 0
      have hset : (Sfin : Set (HeightOneSpectrum (𝓞 K))) =
          {P : HeightOneSpectrum (𝓞 K) | 1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ s₀ = 0} := by
        ext P
        simp only [Sfin, Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq, and_iff_right_iff_imp]
        intro h0
        by_contra hnot
        exact hnotB_ne P hnot h0
      rw [← hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hfilter_eq]
    have hnsmul : ∀ k : ℕ, k • ((-1 : ℤ) : WithTop ℤ) = ((-(k : ℤ) : ℤ) : WithTop ℤ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [succ_nsmul, ih]
        change ((-(k : ℤ) + (-1 : ℤ) : ℤ) : WithTop ℤ) = ((-(k + 1 : ℕ) : ℤ) : WithTop ℤ)
        congr 1; push_cast; ring
    exact hnsmul _

/-! ### Section 4: Primes of Q, Conjunct (4a), Necklaces, and Meromorphic Continuation to Re(s) > 0 -/

lemma meromorphicOn_eventuallyEq_nhdsNE_of_eqOn_open {U V : Set ℂ} {f g : ℂ → ℂ}
    (_hU : IsOpen U) (hUc : IsConnected U) (hV : IsOpen V) (hVU : V ⊆ U) (hVne : V.Nonempty)
    (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) (heq : Set.EqOn f g V) :
    ∀ s₀ ∈ U, f =ᶠ[𝓝[≠] s₀] g := by
  intro s₀ hs₀
  have hsub : MeromorphicOn (f - g) U := hf.sub hg
  obtain ⟨v, hv⟩ := hVne
  have hv_ord : meromorphicOrderAt (f - g) v = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds hv)] with z hz
    simp [heq hz]
  have hall_top : meromorphicOrderAt (f - g) s₀ = ⊤ := by
    by_contra hne
    have hex : ∃ y ∈ U, meromorphicOrderAt (f - g) y ≠ ⊤ := ⟨s₀, hs₀, hne⟩
    have hv_ne := (hsub.exists_meromorphicOrderAt_ne_top_iff_forall_mem hUc).mp hex v (hVU hv)
    exact hv_ne hv_ord
  rw [meromorphicOrderAt_eq_top_iff] at hall_top
  filter_upwards [hall_top] with z hz
  exact sub_eq_zero.mp hz

noncomputable def ratPrimeEquiv : HeightOneSpectrum (𝓞 ℚ) ≃ Nat.Primes where
  toFun P := by
    classical
    let I : Ideal ℤ := P.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom
    have hIprime : I.IsPrime := Ideal.map_isPrime_of_equiv Rat.ringOfIntegersEquiv
    have hIne : I ≠ ⊥ := by
      intro hbot
      have hcomap : P.asIdeal = ⊥ := by
        have h1 := Ideal.comap_map_of_bijective Rat.ringOfIntegersEquiv.toRingHom
          Rat.ringOfIntegersEquiv.bijective (I := P.asIdeal)
        dsimp only [I] at hbot
        rw [← h1, hbot]
        exact Ideal.comap_bot_of_injective Rat.ringOfIntegersEquiv.toRingHom
          Rat.ringOfIntegersEquiv.injective
      exact P.ne_bot hcomap
    let a : ℤ := Submodule.IsPrincipal.generator I
    have ha_span : I = Ideal.span {a} := (Submodule.IsPrincipal.span_singleton_generator I).symm
    have ha_ne : a ≠ 0 := by
      intro h0; rw [h0, Ideal.span_singleton_zero] at ha_span; exact hIne ha_span
    have ha_prime : Prime a := by
      rw [← Ideal.span_singleton_prime ha_ne, ← ha_span]; exact hIprime
    exact ⟨a.natAbs, Int.prime_iff_natAbs_prime.mp ha_prime⟩
  invFun p :=
    { asIdeal := (Ideal.span {((p : ℕ) : ℤ)}).map Rat.ringOfIntegersEquiv.symm.toRingHom
      isPrime := by
        have : (Ideal.span {((p : ℕ) : ℤ)}).IsPrime :=
          (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr p.2.ne_zero)).mpr
            (Nat.prime_iff_prime_int.mp p.2)
        exact Ideal.map_isPrime_of_equiv Rat.ringOfIntegersEquiv.symm
      ne_bot := by
        intro hbot
        have h1 : (Ideal.span {((p : ℕ) : ℤ)} : Ideal ℤ) = ⊥ := by
          have h2 := Ideal.comap_map_of_bijective Rat.ringOfIntegersEquiv.symm.toRingHom
            Rat.ringOfIntegersEquiv.symm.bijective (I := Ideal.span {((p : ℕ) : ℤ)})
          rw [← h2, hbot]
          exact Ideal.comap_bot_of_injective Rat.ringOfIntegersEquiv.symm.toRingHom
            Rat.ringOfIntegersEquiv.symm.injective
        have hmem : ((p : ℕ) : ℤ) ∈ (⊥ : Ideal ℤ) := h1 ▸ Ideal.subset_span rfl
        rw [Ideal.mem_bot] at hmem
        exact p.2.ne_zero (Int.natCast_eq_zero.mp hmem) }
  left_inv P := by
    classical
    apply HeightOneSpectrum.ext
    dsimp only
    set I : Ideal ℤ := P.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom
    set a : ℤ := Submodule.IsPrincipal.generator I
    have ha_span : I = Ideal.span {a} := (Submodule.IsPrincipal.span_singleton_generator I).symm
    have hspan : Ideal.span {(a.natAbs : ℤ)} = I := by
      rw [ha_span, Ideal.span_singleton_eq_span_singleton]
      exact (Int.associated_natAbs a).symm
    rw [hspan, Ideal.map_map]
    have hcomp : Rat.ringOfIntegersEquiv.symm.toRingHom.comp Rat.ringOfIntegersEquiv.toRingHom =
        RingHom.id (𝓞 ℚ) :=
      RingHom.ext fun x => Rat.ringOfIntegersEquiv.symm_apply_apply x
    rw [hcomp, Ideal.map_id]
  right_inv p := by
    classical
    apply Subtype.ext
    dsimp only
    have hmap : Ideal.map Rat.ringOfIntegersEquiv.toRingHom
        (Ideal.map Rat.ringOfIntegersEquiv.symm.toRingHom (Ideal.span {((p : ℕ) : ℤ)})) =
        Ideal.span {((p : ℕ) : ℤ)} := by
      rw [Ideal.map_map]
      have hcomp : Rat.ringOfIntegersEquiv.toRingHom.comp Rat.ringOfIntegersEquiv.symm.toRingHom =
          RingHom.id ℤ :=
        RingHom.ext fun x => Rat.ringOfIntegersEquiv.apply_symm_apply x
      rw [hcomp, Ideal.map_id]
    set I := Ideal.map Rat.ringOfIntegersEquiv.toRingHom
      (Ideal.map Rat.ringOfIntegersEquiv.symm.toRingHom (Ideal.span {((p : ℕ) : ℤ)}))
    have hspan : Ideal.span {Submodule.IsPrincipal.generator I} = Ideal.span {((p : ℕ) : ℤ)} :=
      (Submodule.IsPrincipal.span_singleton_generator I).trans hmap
    have hassoc : Associated (Submodule.IsPrincipal.generator I) ((p : ℕ) : ℤ) :=
      Ideal.span_singleton_eq_span_singleton.mp hspan
    have hnat := Int.associated_iff_natAbs.mp hassoc
    simpa using hnat

lemma absNorm_ratPrimeEquiv (P : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm P.asIdeal = (ratPrimeEquiv P : ℕ) := by
  classical
  set p := ratPrimeEquiv P
  have hP : P = ratPrimeEquiv.symm p := (ratPrimeEquiv.symm_apply_apply P).symm
  have hP_asIdeal : P.asIdeal =
      (Ideal.span {((p : ℕ) : ℤ)}).map Rat.ringOfIntegersEquiv.symm.toRingHom :=
    congr_arg HeightOneSpectrum.asIdeal hP
  have hmap : P.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom = Ideal.span {((p : ℕ) : ℤ)} := by
    rw [hP_asIdeal, Ideal.map_map]
    have hcomp : Rat.ringOfIntegersEquiv.toRingHom.comp Rat.ringOfIntegersEquiv.symm.toRingHom =
        RingHom.id ℤ :=
      RingHom.ext fun x => Rat.ringOfIntegersEquiv.apply_symm_apply x
    rw [hcomp, Ideal.map_id]
  let e1 : (𝓞 ℚ ⧸ P.asIdeal) ≃+* (ℤ ⧸ Ideal.span {((p : ℕ) : ℤ)}) :=
    Ideal.quotientEquiv P.asIdeal (Ideal.span {((p : ℕ) : ℤ)}) Rat.ringOfIntegersEquiv hmap.symm
  let e2 : (ℤ ⧸ Ideal.span {((p : ℕ) : ℤ)}) ≃+* ZMod (p : ℕ) := Int.quotientSpanNatEquivZMod (p : ℕ)
  have hcard : Nat.card (𝓞 ℚ ⧸ P.asIdeal) = Nat.card (ZMod (p : ℕ)) :=
    Nat.card_congr (e1.trans e2).toEquiv
  have : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, hcard, Nat.card_zmod]

lemma rat_isUnramifiedIn (P : HeightOneSpectrum (𝓞 ℚ)) :
    Algebra.IsUnramifiedIn (𝓞 ℚ) P.asIdeal := by
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro Q hQprime hQover
  have hQeq : Q = P.asIdeal := by
    have h1 := Ideal.over_def Q P.asIdeal
    change P.asIdeal = Q.comap (RingHom.id (𝓞 ℚ)) at h1
    rw [Ideal.comap_id] at h1
    exact h1.symm
  subst hQeq
  have hne : P.asIdeal.map (algebraMap (𝓞 ℚ) (𝓞 ℚ)) ≠ ⊥ := by
    simpa [Ideal.map_id] using P.ne_bot
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count P.asIdeal P.asIdeal hne]
  have hprime : Prime P.asIdeal := Ideal.prime_of_isPrime P.ne_bot P.isPrime
  have hmap : P.asIdeal.map (algebraMap (𝓞 ℚ) (𝓞 ℚ)) = P.asIdeal := Ideal.map_id P.asIdeal
  rw [hmap, UniqueFactorizationMonoid.normalizedFactors_irreducible hprime.irreducible,
    Multiset.count_singleton]
  simp [normalize_eq]

lemma chiPrime_trivialRep (m : ℕ) (P : HeightOneSpectrum (𝓞 ℚ)) :
    chiPrime ℚ ℚ (trivialRep m) P = (m : ℂ) := by
  classical
  have hunr := rat_isUnramifiedIn P
  have hex := exists_isFrobeniusAt ℚ ℚ P
  unfold chiPrime
  rw [dif_pos ⟨hunr, hex⟩]
  simp [trivialRep, Matrix.trace_one]

lemma traceLocalFactor_trivialRep (m : ℕ) (P : HeightOneSpectrum (𝓞 ℚ)) (s : ℂ) :
    traceLocalFactor ℚ ℚ (trivialRep m) P s =
      (1 - (m : ℂ) / ((ratPrimeEquiv P : ℕ) : ℂ) ^ s)⁻¹ := by
  rw [traceLocalFactor, chiPrime_trivialRep, absNorm_ratPrimeEquiv]

lemma traceEulerProduct_trivialRep (m : ℕ) (s : ℂ) :
    traceEulerProduct ℚ ℚ (trivialRep m) s =
      ∏' p : Nat.Primes, (1 - (m : ℂ) / ((p : ℕ) : ℂ) ^ s)⁻¹ := by
  unfold traceEulerProduct
  simp_rw [traceLocalFactor_trivialRep]
  exact ratPrimeEquiv.tprod_eq fun p : Nat.Primes => (1 - (m : ℂ) / ((p : ℕ) : ℂ) ^ s)⁻¹

lemma isConnected_re_gt (c : ℝ) : IsConnected {s : ℂ | c < s.re} := by
  have hconv : Convex ℝ {s : ℂ | c < s.re} := by
    intro x hx y hy a b ha hb hab
    change c < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : c < x.re := hx
    have hy' : c < y.re := hy
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : a * c < a * x.re := mul_lt_mul_of_pos_left hx' ha_pos
      have h2 : b * c ≤ b * y.re := mul_le_mul_of_nonneg_left hy'.le hb
      linarith [show (a + b) * c = c by rw [hab, one_mul]]
  exact ⟨⟨((c + 1 : ℝ) : ℂ), by change c < ((c + 1 : ℝ) : ℂ).re; simp⟩, hconv.isPreconnected⟩

lemma explicit_pole_trivialRep {m : ℕ} (hm : 2 ≤ m) :
    let ρ := trivialRep m
    let s₀ : ℂ := ((Real.log (m : ℝ) / Real.log 2 : ℝ) : ℂ)
    1 ≤ s₀.re ∧ (3 ≤ m → 1 < s₀.re) ∧
    ∀ F : ℂ → ℂ, MeromorphicOn F {s : ℂ | (1 / 2 : ℝ) < s.re} →
      (∀ s : ℂ, 1 < s.re → (m : ℝ) < (2 : ℝ) ^ s.re →
        F s = traceEulerProduct ℚ ℚ ρ s / artinLFunction ℚ ℚ ρ s) →
      meromorphicOrderAt F s₀ = ((-1 : ℤ) : WithTop ℤ) := by
  intro ρ s₀
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs0_re : s₀.re = Real.log (m : ℝ) / Real.log 2 := Complex.ofReal_re _
  have h1le : 1 ≤ s₀.re := by
    rw [hs0_re, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  refine ⟨h1le, fun hm3 => ?_, fun F hF_mero hF_eq => ?_⟩
  · rw [hs0_re, one_lt_div hlog2_pos]
    exact Real.log_lt_log (by norm_num) (by exact_mod_cast (by omega : 2 < m))
  · obtain ⟨F₀, hF₀_mero, _, hF₀_conv, hF₀_ord⟩ := meromorphic_comparison_half_plane ℚ ℚ m ρ
    let U : Set ℂ := {s : ℂ | (1 / 2 : ℝ) < s.re}
    let V : Set ℂ := {s : ℂ | 1 < s.re ∧ (m : ℝ) < (2 : ℝ) ^ s.re}
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hU_conn : IsConnected U := isConnected_re_gt (1 / 2 : ℝ)
    have hV_open : IsOpen V :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const (Continuous.rpow continuous_const Complex.continuous_re (fun _ => Or.inl (by norm_num))))
    have hVU : V ⊆ U := fun s hs => by
      change (1 / 2 : ℝ) < s.re; linarith [hs.1]
    have hVne : V.Nonempty := by
      refine ⟨((m + 2 : ℕ) : ℂ), ?_, ?_⟩
      · simp; linarith
      · rw [Complex.natCast_re, Real.rpow_natCast]
        have : m < 2 ^ (m + 2) := (Nat.lt_two_pow_self).trans
          (Nat.pow_lt_pow_right (by norm_num) (by omega))
        exact_mod_cast this
    have hEqV : Set.EqOn F F₀ V := fun s hs => by
      rw [hF_eq s hs.1 hs.2, (hF₀_conv s hs.1 hs.2).2.2.2]
    have hs₀U : s₀ ∈ U := by change (1 / 2 : ℝ) < s₀.re; linarith
    have hev := meromorphicOn_eventuallyEq_nhdsNE_of_eqOn_open hU_open hU_conn hV_open hVU hVne
      hF_mero hF₀_mero hEqV s₀ hs₀U
    rw [meromorphicOrderAt_congr hev, (hF₀_ord s₀ hs₀U).2]
    have hS_eq : {P : HeightOneSpectrum (𝓞 ℚ) |
        1 - chiPrime ℚ ℚ ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ s₀ = 0} =
        {ratPrimeEquiv.symm ⟨2, Nat.prime_two⟩} := by
      ext P
      dsimp only [ρ]
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, chiPrime_trivialRep, absNorm_ratPrimeEquiv]
      set p := ratPrimeEquiv P
      have hp_pos : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.2.pos
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcpow : ((p : ℕ) : ℂ) ^ s₀ = (((p : ℕ) : ℝ) ^ (Real.log (m : ℝ) / Real.log 2) : ℝ) := by
        rw [show ((p : ℕ) : ℂ) = (((p : ℕ) : ℝ) : ℂ) from (Complex.ofReal_natCast _).symm,
          Complex.ofReal_cpow hp_pos.le]
      rw [hcpow]
      have hpow_ne : ((((p : ℕ) : ℝ) ^ (Real.log (m : ℝ) / Real.log 2) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.rpow_pos_of_pos hp_pos _).ne'
      constructor
      · intro h0
        have h1 : ((m : ℝ) : ℂ) = (((p : ℕ) : ℝ) ^ (Real.log (m : ℝ) / Real.log 2) : ℝ) := by
          have := (div_eq_one_iff_eq hpow_ne).mp (sub_eq_zero.mp h0).symm
          simpa using this
        have h2 : (m : ℝ) = ((p : ℕ) : ℝ) ^ (Real.log (m : ℝ) / Real.log 2) := by exact_mod_cast h1
        have h3 : Real.log (m : ℝ) = Real.log ((p : ℕ) : ℝ) * (Real.log (m : ℝ) / Real.log 2) := by
          conv_lhs => rw [h2]
          rw [Real.log_rpow hp_pos, mul_comm]
        have hlogm_ne : Real.log (m : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
        have hlogp : Real.log ((p : ℕ) : ℝ) = Real.log 2 := by
          have : Real.log ((p : ℕ) : ℝ) / Real.log 2 = 1 := by
            apply mul_left_cancel₀ hlogm_ne
            linarith [show Real.log (m : ℝ) * (Real.log ((p : ℕ) : ℝ) / Real.log 2) =
              Real.log ((p : ℕ) : ℝ) * (Real.log (m : ℝ) / Real.log 2) by ring]
          exact (div_eq_one_iff_eq hlog2_pos.ne').mp this
        have hp2_real : ((p : ℕ) : ℝ) = 2 := Real.log_injOn_pos hp_pos (by norm_num) hlogp
        have hp2 : (p : ℕ) = 2 := by exact_mod_cast hp2_real
        have hpeq : p = ⟨2, Nat.prime_two⟩ := Subtype.ext hp2
        exact (ratPrimeEquiv.eq_symm_apply).mpr hpeq
      · intro hPeq
        have hpeq : p = (⟨2, Nat.prime_two⟩ : Nat.Primes) := by
          have : ratPrimeEquiv P = (⟨2, Nat.prime_two⟩ : Nat.Primes) := by
            rw [hPeq]; exact ratPrimeEquiv.apply_symm_apply (⟨2, Nat.prime_two⟩ : Nat.Primes)
          exact this
        have hp2 : ((p : ℕ) : ℝ) = 2 := by rw [hpeq]; norm_num
        rw [hp2, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          mul_div_cancel₀ _ hlog2_pos.ne', Real.exp_log hm_pos]
        have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Complex.ofReal_natCast, div_self hm_ne, sub_self]
    rw [hS_eq]
    simp

/-- Necklace / Witt exponents: for every `m ≥ 1`, there exists `a : ℕ → ℕ` such that
`∑ d ∈ n.divisors, d * a d = m ^ n` for all `n ≥ 1`. -/
lemma exists_necklace_exponents (m : ℕ) :
    ∃ a : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors, d * a d = m ^ n := by
  classical
  let IsPrim (d : ℕ) (u : Fin d → Fin m) : Prop :=
    ∀ k : ℕ, 0 < k → k < d → ∃ i : Fin d, ∃ h : (i.1 + k) % d < d, u ⟨(i.1 + k) % d, h⟩ ≠ u i
  let primSet (d : ℕ) : Finset (Fin d → Fin m) := Finset.univ.filter (IsPrim d)
  have hd_dvd : ∀ d : ℕ, 1 ≤ d → d ∣ (primSet d).card := by
    intro d hd
    have hd_pos : 0 < d := by omega
    let shift (k : Fin d) (u : Fin d → Fin m) : Fin d → Fin m :=
      fun i => u ⟨(i.1 + k.1) % d, Nat.mod_lt _ hd_pos⟩
    have hshift_prim : ∀ (k : Fin d) {u : Fin d → Fin m}, u ∈ primSet d → shift k u ∈ primSet d := by
      intro k u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, fun r hr0 hrd => ?_⟩
      obtain ⟨i, hi_lt, hi_ne⟩ := hu.2 r hr0 hrd
      let j : Fin d := ⟨(i.1 + (d - k.1)) % d, Nat.mod_lt _ hd_pos⟩
      refine ⟨j, Nat.mod_lt _ hd_pos, ?_⟩
      have h1 : (j.1 + k.1) % d = i.1 := by
        simp only [j]
        rw [Nat.mod_add_mod]
        have hadd : i.1 + (d - k.1) + k.1 = i.1 + d := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      have h2 : ((j.1 + r) % d + k.1) % d = (i.1 + r) % d := by
        rw [Nat.mod_add_mod]
        have : (j.1 + r + k.1) % d = ((j.1 + k.1) % d + r) % d := by
          rw [Nat.mod_add_mod]; congr 1; omega
        rw [this, h1]
      intro heq
      apply hi_ne
      simpa [shift, h1, h2] using heq
    have hshift_inj : ∀ {u : Fin d → Fin m}, u ∈ primSet d → Function.Injective (fun k : Fin d => shift k u) := by
      intro u hu k₁ k₂ heq
      rw [Finset.mem_filter] at hu
      by_contra hne
      wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
      · exact this heq.symm (Ne.symm hne) (by omega)
      have hk_pos : 0 < k₂.1 - k₁.1 := by omega
      have hk_lt : k₂.1 - k₁.1 < d := by omega
      obtain ⟨i, hi_lt, hi_ne⟩ := hu.2 (k₂.1 - k₁.1) hk_pos hk_lt
      let j : Fin d := ⟨(i.1 + (d - k₁.1)) % d, Nat.mod_lt _ hd_pos⟩
      have h1 : (j.1 + k₁.1) % d = i.1 := by
        simp only [j]; rw [Nat.mod_add_mod]
        have hadd : i.1 + (d - k₁.1) + k₁.1 = i.1 + d := by have := k₁.2; omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      have h2 : (j.1 + k₂.1) % d = (i.1 + (k₂.1 - k₁.1)) % d := by
        calc (j.1 + k₂.1) % d
            = (j.1 + k₁.1 + (k₂.1 - k₁.1)) % d := by congr 1; omega
          _ = ((j.1 + k₁.1) % d + (k₂.1 - k₁.1)) % d := (Nat.mod_add_mod _ _ _).symm
          _ = (i.1 + (k₂.1 - k₁.1)) % d := by rw [h1]
      have hval := congr_fun heq j
      apply hi_ne
      simpa [shift, h1, h2] using hval.symm
    let orbit (u : Fin d → Fin m) : Finset (Fin d → Fin m) :=
      Finset.univ.image (fun k : Fin d => shift k u)
    have horbit_card : ∀ u ∈ primSet d, (orbit u).card = d := by
      intro u hu
      rw [Finset.card_image_of_injective _ (hshift_inj hu), Finset.card_fin]
    have horbit_eq : ∀ {u v : Fin d → Fin m}, u ∈ primSet d → v ∈ orbit u → orbit v = orbit u := by
      intro u v hu hv
      obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.mp hv
      ext w
      simp only [orbit, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨⟨(k₀.1 + k.1) % d, Nat.mod_lt _ hd_pos⟩, ?_⟩
        ext i; simp only [shift]
        refine congr_arg (fun x : Fin d => (u x : ℕ)) (Fin.ext ?_)
        dsimp only
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mod_add_mod, add_assoc]
        congr 1; ring
      · rintro ⟨k, rfl⟩
        refine ⟨⟨(k.1 + (d - k₀.1)) % d, Nat.mod_lt _ hd_pos⟩, ?_⟩
        ext i; simp only [shift]
        refine congr_arg (fun x : Fin d => (u x : ℕ)) (Fin.ext ?_)
        dsimp only
        rw [Nat.mod_add_mod]
        have h1 : (i.1 + (k.1 + (d - k₀.1)) % d + k₀.1) % d = (i.1 + k.1 + d) % d := by
          calc (i.1 + (k.1 + (d - k₀.1)) % d + k₀.1) % d
              = ((i.1 + (k.1 + (d - k₀.1)) % d) % d + k₀.1) % d := (Nat.mod_add_mod _ _ _).symm
            _ = ((i.1 + (k.1 + (d - k₀.1))) % d + k₀.1) % d := by rw [Nat.add_mod_mod]
            _ = (i.1 + (k.1 + (d - k₀.1)) + k₀.1) % d := Nat.mod_add_mod _ _ _
            _ = (i.1 + k.1 + d) % d := by congr 1; have := k₀.2; omega
        rw [h1, Nat.add_mod_right]
    have hmem_self : ∀ u : Fin d → Fin m, u ∈ orbit u := by
      intro u
      refine Finset.mem_image.mpr ⟨⟨0, hd_pos⟩, Finset.mem_univ _, ?_⟩
      ext i; simp [shift, Nat.mod_eq_of_lt i.2]
    have hfib : (primSet d).card =
        ∑ O ∈ (primSet d).image orbit, ((primSet d).filter (fun u => orbit u = O)).card :=
      Finset.card_eq_sum_card_fiberwise (fun u hu => Finset.mem_image_of_mem orbit hu)
    rw [hfib]
    have hterm : ∀ O ∈ (primSet d).image orbit,
        ((primSet d).filter (fun u => orbit u = O)).card = d := by
      intro O hO
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hO
      have hfeq : (primSet d).filter (fun v => orbit v = orbit u) = orbit u := by
        ext v
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨_, hveq⟩; rw [← hveq]; exact hmem_self v
        · intro hv
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
          exact ⟨hshift_prim k hu, horbit_eq hu hv⟩
      rw [hfeq, horbit_card u hu]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    exact dvd_mul_left d _
  refine ⟨fun d => if 1 ≤ d then (primSet d).card / d else 0, fun n hn => ?_⟩
  have hn_pos : 0 < n := by omega
  have hsum_eq : ∑ d ∈ n.divisors, d * (if 1 ≤ d then (primSet d).card / d else 0) =
      ∑ d ∈ n.divisors, (primSet d).card := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    rw [if_pos hd_pos, Nat.mul_div_cancel' (hd_dvd d hd_pos)]
  rw [hsum_eq]
  -- Bijection (Fin n -> Fin m) ≃ Σ d : n.divisors, primSet d
  have hper_ex : ∀ w : Fin n → Fin m,
      ∃ k : ℕ, 0 < k ∧ ∀ i : Fin n, w ⟨(i.1 + k) % n, Nat.mod_lt _ hn_pos⟩ = w i := by
    intro w
    refine ⟨n, hn_pos, fun i => ?_⟩
    congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.2]
  let per (w : Fin n → Fin m) : ℕ := Nat.find (hper_ex w)
  have hper_spec : ∀ w : Fin n → Fin m,
      0 < per w ∧ ∀ i : Fin n, w ⟨(i.1 + per w) % n, Nat.mod_lt _ hn_pos⟩ = w i :=
    fun w => Nat.find_spec (hper_ex w)
  have hper_min : ∀ (w : Fin n → Fin m) {k : ℕ}, 0 < k →
      (∀ i : Fin n, w ⟨(i.1 + k) % n, Nat.mod_lt _ hn_pos⟩ = w i) → per w ≤ k :=
    fun w _ hk0 hkw => Nat.find_min' (hper_ex w) ⟨hk0, hkw⟩
  have hper_mul : ∀ (w : Fin n → Fin m) (q : ℕ) (i : Fin n),
      w ⟨(i.1 + q * per w) % n, Nat.mod_lt _ hn_pos⟩ = w i := by
    intro w q
    induction q with
    | zero => intro i; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.2]
    | succ q ih =>
      intro i
      have h1 : (i.1 + (q + 1) * per w) % n = ((i.1 + q * per w) % n + per w) % n := by
        rw [Nat.mod_add_mod]; congr 1; ring
      have h2 := (hper_spec w).2 ⟨(i.1 + q * per w) % n, Nat.mod_lt _ hn_pos⟩
      have h3 : w ⟨(i.1 + (q + 1) * per w) % n, Nat.mod_lt _ hn_pos⟩ =
          w ⟨((i.1 + q * per w) % n + per w) % n, Nat.mod_lt _ hn_pos⟩ := by
        congr 1; exact Fin.ext h1
      rw [h3, h2, ih i]
  have hper_dvd : ∀ w : Fin n → Fin m, per w ∣ n := by
    intro w
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra hr
    have hr_pos : 0 < n % per w := Nat.pos_of_ne_zero hr
    have hr_lt : n % per w < per w := Nat.mod_lt n (hper_spec w).1
    have hrem_per : ∀ i : Fin n, w ⟨(i.1 + n % per w) % n, Nat.mod_lt _ hn_pos⟩ = w i := by
      intro i
      have hdiv := Nat.div_add_mod n (per w)
      have h1 : (i.1 + n % per w + (n / per w) * per w) % n = i.1 := by
        have hadd : i.1 + n % per w + (n / per w) * per w = i.1 + n := by
          rw [mul_comm]; omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      have h2 := hper_mul w (n / per w) ⟨(i.1 + n % per w) % n, Nat.mod_lt _ hn_pos⟩
      have h3 : (((i.1 + n % per w) % n + (n / per w) * per w) % n) = i.1 := by
        rw [Nat.mod_add_mod, h1]
      have h4 : w ⟨((i.1 + n % per w) % n + (n / per w) * per w) % n, Nat.mod_lt _ hn_pos⟩ = w i := by
        congr 1; exact Fin.ext h3
      exact h2.symm.trans h4
    have hle := hper_min w hr_pos hrem_per
    omega
  have hper_mem : ∀ w : Fin n → Fin m, per w ∈ n.divisors := fun w =>
    Nat.mem_divisors.mpr ⟨hper_dvd w, hn_pos.ne'⟩
  have hcard_eq : Fintype.card (Fin n → Fin m) = ∑ d ∈ n.divisors, (primSet d).card := by
    let e : (Fin n → Fin m) ≃ Σ d : {d // d ∈ n.divisors}, {u // u ∈ primSet d.1} :=
      { toFun := fun w =>
          ⟨⟨per w, hper_mem w⟩, ⟨fun i => w ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_dvd hn_pos (hper_dvd w))⟩, by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun k hk0 hkd => ?_⟩
            by_contra hall
            push Not at hall
            have hkper : ∀ i : Fin n, w ⟨(i.1 + k) % n, Nat.mod_lt _ hn_pos⟩ = w i := by
              intro i
              have hd_pos := (hper_spec w).1
              have hmod : ∀ j : Fin n, w j = w ⟨j.1 % per w, lt_of_lt_of_le (Nat.mod_lt _ hd_pos)
                  (Nat.le_of_dvd hn_pos (hper_dvd w))⟩ := by
                intro j
                have hdiv := Nat.div_add_mod j.1 (per w)
                have h1 : ((j.1 % per w) + (j.1 / per w) * per w) % n = j.1 := by
                  have : j.1 % per w + (j.1 / per w) * per w = j.1 := by rw [mul_comm]; omega
                  rw [this, Nat.mod_eq_of_lt j.2]
                have h2 := hper_mul w (j.1 / per w) ⟨j.1 % per w, lt_of_lt_of_le (Nat.mod_lt _ hd_pos)
                  (Nat.le_of_dvd hn_pos (hper_dvd w))⟩
                exact (by congr 1; exact Fin.ext h1.symm : w j = _).trans h2
              rw [hmod ⟨(i.1 + k) % n, Nat.mod_lt _ hn_pos⟩, hmod i]
              have hmod2 : ((i.1 + k) % n) % per w = (i.1 % per w + k) % per w := by
                rw [Nat.mod_mod_of_dvd _ (hper_dvd w), Nat.mod_add_mod]
              have hstep := hall ⟨i.1 % per w, Nat.mod_lt _ hd_pos⟩ (Nat.mod_lt _ hd_pos)
              simpa [hmod2] using hstep
            have hle := hper_min w hk0 hkper
            have hkd' : k < per w := hkd
            omega⟩⟩
        invFun := fun ⟨⟨d, hd⟩, ⟨u, _⟩⟩ =>
          fun i => u ⟨i.1 % d, Nat.mod_lt _ (Nat.pos_of_mem_divisors hd)⟩
        left_inv := fun w => by
          funext i
          dsimp only
          have hd_pos := (hper_spec w).1
          have h1 : (i.1 % per w + (i.1 / per w) * per w) % n = i.1 := by
            have : i.1 % per w + (i.1 / per w) * per w = i.1 := by
              rw [mul_comm, add_comm]; exact Nat.div_add_mod i.1 (per w)
            rw [this, Nat.mod_eq_of_lt i.2]
          have h2 := hper_mul w (i.1 / per w) ⟨i.1 % per w, lt_of_lt_of_le (Nat.mod_lt _ hd_pos)
            (Nat.le_of_dvd hn_pos (hper_dvd w))⟩
          have h3 : w ⟨(i.1 % per w + (i.1 / per w) * per w) % n, Nat.mod_lt _ hn_pos⟩ = w i :=
            congr_arg w (Fin.ext h1)
          exact h2.symm.trans h3
        right_inv := fun ⟨⟨d, hd⟩, ⟨u, hu⟩⟩ => by
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
          have hd_dvd_n : d ∣ n := (Nat.mem_divisors.mp hd).1
          have hper_eq : per (fun i : Fin n => u ⟨i.1 % d, Nat.mod_lt _ hd_pos⟩) = d := by
            let w : Fin n → Fin m := fun i => u ⟨i.1 % d, Nat.mod_lt _ hd_pos⟩
            show per w = d
            apply le_antisymm
            · refine hper_min w hd_pos fun i => ?_
              simp only [w]
              refine congr_arg u (Fin.ext ?_)
              dsimp only
              rw [Nat.mod_mod_of_dvd _ hd_dvd_n, Nat.add_mod_right]
            · by_contra hlt
              push Not at hlt
              rw [Finset.mem_filter] at hu
              obtain ⟨i, hi_lt, hi_ne⟩ := hu.2 (per w) (hper_spec w).1 hlt
              have hi_n : i.1 < n := lt_of_lt_of_le i.2 (Nat.le_of_dvd hn_pos hd_dvd_n)
              have hw_eq := (hper_spec w).2 ⟨i.1, hi_n⟩
              simp only [w] at hw_eq
              have h1 : ((i.1 + per w) % n) % d = (i.1 + per w) % d :=
                Nat.mod_mod_of_dvd _ hd_dvd_n
              have h2 : i.1 % d = i.1 := Nat.mod_eq_of_lt i.2
              have h3 : u ⟨((i.1 + per w) % n) % d, Nat.mod_lt _ hd_pos⟩ = u ⟨(i.1 + per w) % d, hi_lt⟩ :=
                congr_arg u (Fin.ext h1)
              have h4 : u ⟨i.1 % d, Nat.mod_lt _ hd_pos⟩ = u i :=
                congr_arg u (Fin.ext h2)
              exact hi_ne (h3.symm.trans (hw_eq.trans h4))
          have hsig : ∀ (d₁ d₂ : ℕ) (hd₁ : d₁ ∈ n.divisors) (hd₂ : d₂ ∈ n.divisors)
              (u₁ : Fin d₁ → Fin m) (hu₁ : u₁ ∈ primSet d₁)
              (u₂ : Fin d₂ → Fin m) (hu₂ : u₂ ∈ primSet d₂)
              (heq : d₁ = d₂),
              (∀ (k : ℕ) (hk₁ : k < d₁) (hk₂ : k < d₂), u₁ ⟨k, hk₁⟩ = u₂ ⟨k, hk₂⟩) →
              (⟨⟨d₁, hd₁⟩, ⟨u₁, hu₁⟩⟩ : Σ d : {d // d ∈ n.divisors}, {u // u ∈ primSet d.1}) =
                ⟨⟨d₂, hd₂⟩, ⟨u₂, hu₂⟩⟩ := by
            rintro d₁ _ hd₁ hd₂ u₁ hu₁ u₂ hu₂ rfl hfun
            exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i => hfun i.1 i.2 i.2)))
          exact hsig _ _ _ _ _ _ _ _ hper_eq fun k _ hk₂ =>
            congr_arg u (Fin.ext (Nat.mod_eq_of_lt hk₂)) }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp only [Fintype.card_coe]
    exact Finset.sum_coe_sort n.divisors (fun d => (primSet d).card)
  rw [← hcard_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

lemma exp_tail_eq_ratio {m N : ℕ} (hm : 1 ≤ m) (a : ℕ → ℕ)
    (ha : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors, d * a d = m ^ n)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / (2 * (m : ℝ))) :
    let c : ℕ → ℝ := fun n =>
      if n = 0 then 0 else ((m ^ n - ∑ d ∈ n.divisors.filter (· ≤ N), d * a d : ℕ) : ℝ) / (n : ℝ)
    (∀ n : ℕ, n ≤ N → c n = 0) ∧
    (∀ n : ℕ, 0 ≤ c n ∧ c n ≤ (m : ℝ) ^ n) ∧
    Summable (fun n : ℕ => (c n : ℂ) * z ^ n) ∧
    Complex.exp (∑' n : ℕ, (c n : ℂ) * z ^ n) =
      (∏ d ∈ Finset.Icc 1 N, (1 - z ^ d) ^ a d) / (1 - (m : ℂ) * z) ∧
    ‖∑' n : ℕ, (c n : ℂ) * z ^ n‖ ≤ 2 * ((m : ℝ) * ‖z‖) ^ (N + 1) := by
  intro c
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmz_le : (m : ℝ) * ‖z‖ ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hz hm_pos.le
    calc (m : ℝ) * ‖z‖ ≤ (m : ℝ) * (1 / (2 * (m : ℝ))) := this
      _ = 1 / 2 := by field_simp [hm_pos.ne']
  have hmz_lt : ‖(m : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast]; linarith
  have hz_lt : ‖z‖ < 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    nlinarith [norm_nonneg z]
  have hc_zero : ∀ n : ℕ, n ≤ N → c n = 0 := by
    intro n hn
    simp only [c]
    split_ifs with h0
    · rfl
    · have h1 : 1 ≤ n := by omega
      have hfilt : n.divisors.filter (· ≤ N) = n.divisors := by
        rw [Finset.filter_eq_self]
        intro d hd
        exact (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)).trans hn
      rw [hfilt, ha n h1, Nat.sub_self, Nat.cast_zero, zero_div]
  have hc_bnd : ∀ n : ℕ, 0 ≤ c n ∧ c n ≤ (m : ℝ) ^ n := by
    intro n
    simp only [c]
    split_ifs with h0
    · exact ⟨le_rfl, by positivity⟩
    · refine ⟨by positivity, ?_⟩
      have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hsub : (m ^ n - ∑ d ∈ n.divisors.filter (· ≤ N), d * a d : ℕ) ≤ m ^ n := Nat.sub_le _ _
      calc ((m ^ n - ∑ d ∈ n.divisors.filter (· ≤ N), d * a d : ℕ) : ℝ) / (n : ℝ)
          ≤ ((m ^ n : ℕ) : ℝ) / 1 := by gcongr
        _ = (m : ℝ) ^ n := by simp
  have hgeom : Summable fun n : ℕ => ((m : ℝ) * ‖z‖) ^ n :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  have hc_sum : Summable (fun n : ℕ => (c n : ℂ) * z ^ n) := by
    refine Summable.of_norm_bounded hgeom fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_bnd n).1, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (hc_bnd n).2 (pow_nonneg (norm_nonneg z) n)
  -- Express ∑ c n * z^n as (-log(1 - m*z)) - ∑_{d=1}^N a_d * (-log(1 - z^d))
  have hmain_log : HasSum (fun n : ℕ => ((m : ℂ) * z) ^ n / (n : ℂ)) (-Complex.log (1 - (m : ℂ) * z)) :=
    Complex.hasSum_taylorSeries_neg_log hmz_lt
  have hd_log : ∀ d ∈ Finset.Icc 1 N,
      HasSum (fun n : ℕ => if d ∣ n then ((d * a d : ℕ) : ℂ) / (n : ℂ) * z ^ n else 0)
        (-(a d : ℂ) * Complex.log (1 - z ^ d)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hzd_lt : ‖z ^ d‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz_lt (by omega)
    have h1 := (Complex.hasSum_taylorSeries_neg_log hzd_lt).mul_left (a d : ℂ)
    have h2 : (a d : ℂ) * (-Complex.log (1 - z ^ d)) = -(a d : ℂ) * Complex.log (1 - z ^ d) := by ring
    rw [h2] at h1
    have hinj : Function.Injective (fun k : ℕ => d * k) := mul_right_injective₀ (by omega : d ≠ 0)
    have hvan : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ => d * k) →
        (if d ∣ n then ((d * a d : ℕ) : ℂ) / (n : ℂ) * z ^ n else 0) = 0 := by
      intro n hn
      simp only [Set.mem_range, not_exists] at hn
      have hndvd : ¬ d ∣ n := fun ⟨k, hk⟩ => hn k hk.symm
      rw [if_neg hndvd]
    rw [← hinj.hasSum_iff hvan]
    refine h1.congr_fun fun k => ?_
    simp only [Function.comp_apply, if_pos (dvd_mul_right d k)]
    by_cases hk : k = 0
    · subst hk; simp
    · have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      rw [pow_mul, Nat.cast_mul, Nat.cast_mul]
      field_simp [hd_ne, hk_ne]
  have hsum_d : HasSum (fun n : ℕ => ∑ d ∈ Finset.Icc 1 N,
        if d ∣ n then ((d * a d : ℕ) : ℂ) / (n : ℂ) * z ^ n else 0)
      (∑ d ∈ Finset.Icc 1 N, -(a d : ℂ) * Complex.log (1 - z ^ d)) :=
    hasSum_sum hd_log
  have hdiff := hmain_log.sub hsum_d
  have hterm_eq : ∀ n : ℕ, ((m : ℂ) * z) ^ n / (n : ℂ) -
      (∑ d ∈ Finset.Icc 1 N, if d ∣ n then ((d * a d : ℕ) : ℂ) / (n : ℂ) * z ^ n else 0) =
      (c n : ℂ) * z ^ n := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [c]
    · have hn1 : 1 ≤ n := by omega
      have hsum_filt : (∑ d ∈ Finset.Icc 1 N, if d ∣ n then ((d * a d : ℕ) : ℂ) / (n : ℂ) * z ^ n else 0) =
          (((∑ d ∈ n.divisors.filter (· ≤ N), d * a d : ℕ) : ℂ) / (n : ℂ)) * z ^ n := by
        rw [← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_div]
        congr 2
        have hset : (Finset.Icc 1 N).filter (· ∣ n) = n.divisors.filter (· ≤ N) := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨_, hdN⟩, hdvd⟩; exact ⟨⟨hdvd, hn⟩, hdN⟩
          · rintro ⟨⟨hdvd, _⟩, hdN⟩
            exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), hdN⟩, hdvd⟩
        rw [hset, Nat.cast_sum]
      rw [hsum_filt, mul_pow]
      have hle_sum : ∑ d ∈ n.divisors.filter (· ≤ N), d * a d ≤ m ^ n := by
        rw [← ha n hn1]
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      simp only [c, if_neg hn, Complex.ofReal_div, Complex.ofReal_natCast,
        Nat.cast_sub hle_sum, Nat.cast_pow, Complex.ofReal_sub, Complex.ofReal_pow]
      ring
  have hhas_c : HasSum (fun n : ℕ => (c n : ℂ) * z ^ n)
      (-Complex.log (1 - (m : ℂ) * z) - ∑ d ∈ Finset.Icc 1 N, -(a d : ℂ) * Complex.log (1 - z ^ d)) :=
    hdiff.congr_fun fun n => (hterm_eq n).symm
  refine ⟨hc_zero, hc_bnd, hc_sum, ?_, ?_⟩
  · rw [hhas_c.tsum_eq, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg,
      Complex.exp_log (by
        intro h0
        have := congr_arg norm (sub_eq_zero.mp h0)
        rw [norm_one] at this; linarith [hmz_lt]),
      ← Finset.sum_neg_distrib, Complex.exp_sum]
    have hprod_eq : ∏ d ∈ Finset.Icc 1 N, Complex.exp (-(-(a d : ℂ) * Complex.log (1 - z ^ d))) =
        ∏ d ∈ Finset.Icc 1 N, (1 - z ^ d) ^ a d := by
      refine Finset.prod_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hzd_lt : ‖z ^ d‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz_lt (by omega)
      have hne : 1 - z ^ d ≠ 0 := by
        intro h0; have := congr_arg norm (sub_eq_zero.mp h0); rw [norm_one] at this; linarith
      rw [neg_mul, neg_neg, Complex.exp_nat_mul, Complex.exp_log hne]
    rw [hprod_eq, div_eq_mul_inv, mul_comm]
  · have hnorm_le : ‖∑' n : ℕ, (c n : ℂ) * z ^ n‖ ≤
        ∑' n : ℕ, if N + 1 ≤ n then ((m : ℝ) * ‖z‖) ^ n else 0 := by
      have hsum_ite : Summable fun n : ℕ => if N + 1 ≤ n then ((m : ℝ) * ‖z‖) ^ n else 0 :=
        hgeom.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by
          split_ifs
          · exact le_rfl
          · positivity)
      calc ‖∑' n : ℕ, (c n : ℂ) * z ^ n‖
          ≤ ∑' n : ℕ, ‖(c n : ℂ) * z ^ n‖ := norm_tsum_le_tsum_norm hc_sum.norm
        _ ≤ ∑' n : ℕ, if N + 1 ≤ n then ((m : ℝ) * ‖z‖) ^ n else 0 := by
            refine Summable.tsum_le_tsum (fun n => ?_) hc_sum.norm hsum_ite
            by_cases hn : N + 1 ≤ n
            · rw [if_pos hn, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_bnd n).1,
                norm_pow, mul_pow]
              exact mul_le_mul_of_nonneg_right (hc_bnd n).2 (pow_nonneg (norm_nonneg z) n)
            · rw [if_neg hn, hc_zero n (by omega), Complex.ofReal_zero, zero_mul, norm_zero]
    have htail_eq : (∑' n : ℕ, if N + 1 ≤ n then ((m : ℝ) * ‖z‖) ^ n else 0) =
        ((m : ℝ) * ‖z‖) ^ (N + 1) * (1 - (m : ℝ) * ‖z‖)⁻¹ := by
      have hshift : ∀ K : ℕ, (∑' n : ℕ, if K ≤ n then ((m : ℝ) * ‖z‖) ^ n else 0) =
          ∑' k : ℕ, ((m : ℝ) * ‖z‖) ^ (k + K) := by
        intro K
        induction K with
        | zero => simp
        | succ K ih =>
          have hs1 : Summable (fun n : ℕ => if K + 1 ≤ n then ((m : ℝ) * ‖z‖) ^ n else 0) :=
            hgeom.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by
              split_ifs
              · exact le_rfl
              · positivity)
          rw [hs1.tsum_eq_zero_add, if_neg (by omega), zero_add]
          have hs2 : (fun n : ℕ => if K + 1 ≤ n + 1 then ((m : ℝ) * ‖z‖) ^ (n + 1) else 0) =
              fun n : ℕ => ((m : ℝ) * ‖z‖) * (if K ≤ n then ((m : ℝ) * ‖z‖) ^ n else 0) := by
            funext n
            split_ifs with h1 h2
            · rw [pow_succ, mul_comm]
            · omega
            · omega
            · simp
          rw [hs2, tsum_mul_left, ih, ← tsum_mul_left]
          refine tsum_congr fun k => ?_
          rw [show k + (K + 1) = (k + K) + 1 by omega, pow_succ, mul_comm]
      rw [hshift (N + 1)]
      have hfact : (fun k : ℕ => ((m : ℝ) * ‖z‖) ^ (k + (N + 1))) =
          fun k : ℕ => ((m : ℝ) * ‖z‖) ^ (N + 1) * ((m : ℝ) * ‖z‖) ^ k := by
        funext k; rw [pow_add, mul_comm]
      rw [hfact, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
    calc ‖∑' n : ℕ, (c n : ℂ) * z ^ n‖
        ≤ ((m : ℝ) * ‖z‖) ^ (N + 1) * (1 - (m : ℝ) * ‖z‖)⁻¹ := hnorm_le.trans_eq htail_eq
      _ ≤ ((m : ℝ) * ‖z‖) ^ (N + 1) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
      _ = 2 * ((m : ℝ) * ‖z‖) ^ (N + 1) := by ring

/-- The N-th Kurokawa-Estermann tail product G_N(m, a, s) over primes. -/
noncomputable def estermannTail (m N : ℕ) (a : ℕ → ℕ) (s : ℂ) : ℂ :=
  ∏' p : Nat.Primes,
    (∏ d ∈ Finset.Icc 1 N, (1 - (((p : ℕ) : ℂ) ^ s)⁻¹ ^ d) ^ a d) /
      (1 - (m : ℂ) / ((p : ℕ) : ℂ) ^ s)

/-- The N-th meromorphic continuation M_N(m, a, s) on {Re(s) > 1/(N+1)}. -/
noncomputable def estermannApprox (m N : ℕ) (a : ℕ → ℕ) (s : ℂ) : ℂ :=
  (∏ d ∈ Finset.Icc 1 N, (riemannZeta ((d : ℂ) * s)) ^ a d) * estermannTail m N a s

lemma estermannTail_props {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) (a : ℕ → ℕ)
    (ha : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors, d * a d = m ^ n) :
    MeromorphicOn (estermannTail m N a) {s : ℂ | (1 / ((N + 1 : ℕ) : ℝ)) < s.re} ∧
    (∀ s : ℂ, 1 < s.re → (m : ℝ) < (2 : ℝ) ^ s.re →
      estermannApprox m N a s = traceEulerProduct ℚ ℚ (trivialRep m) s) ∧
    (∀ (p₀ : Nat.Primes) (s₀ : ℂ), (1 / ((N + 1 : ℕ) : ℝ)) < s₀.re →
      ((p₀ : ℕ) : ℂ) ^ s₀ = (m : ℂ) →
      meromorphicOrderAt (estermannTail m N a) s₀ = ((-1 : ℤ) : WithTop ℤ)) := by
  classical
  let R : Nat.Primes → ℂ → ℂ := fun p s =>
    (∏ d ∈ Finset.Icc 1 N, (1 - (((p : ℕ) : ℂ) ^ s)⁻¹ ^ d) ^ a d) /
      (1 - (m : ℂ) / ((p : ℕ) : ℂ) ^ s)
  have hnum_an_ne : ∀ (p : Nat.Primes) (s : ℂ), 0 < s.re →
      AnalyticAt ℂ (fun w => ∏ d ∈ Finset.Icc 1 N, (1 - (((p : ℕ) : ℂ) ^ w)⁻¹ ^ d) ^ a d) s ∧
      (∏ d ∈ Finset.Icc 1 N, (1 - (((p : ℕ) : ℂ) ^ s)⁻¹ ^ d) ^ a d) ≠ 0 := by
    intro p s hs
    have hp_pos : 0 < (p : ℕ) := p.2.pos
    have hterm : ∀ d ∈ Finset.Icc 1 N,
        AnalyticAt ℂ (fun w => (1 - (((p : ℕ) : ℂ) ^ w)⁻¹ ^ d) ^ a d) s ∧
        (1 - (((p : ℕ) : ℂ) ^ s)⁻¹ ^ d) ^ a d ≠ 0 := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdiff : Differentiable ℂ (fun w : ℂ => (1 - (((p : ℕ) : ℂ) ^ w)⁻¹ ^ d) ^ a d) :=
        (((differentiable_const _).sub ((differentiable_nat_cpow_neg hp_pos).pow d)).pow (a d))
      refine ⟨(hdiff.differentiableOn.analyticOnNhd isOpen_univ) s trivial, pow_ne_zero _ ?_⟩
      intro h0
      have h1 : (((p : ℕ) : ℂ) ^ s)⁻¹ ^ d = 1 := (sub_eq_zero.mp h0).symm
      have hnorm : (((p : ℕ) : ℝ) ^ s.re)⁻¹ ^ d = 1 := by
        have := congr_arg norm h1
        rw [norm_pow, norm_inv, norm_nat_cpow_eq hp_pos, norm_one] at this
        exact this
      have hlt1 : (((p : ℕ) : ℝ) ^ s.re)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast p.2.one_lt) hs)
      have hpow_lt : (((p : ℕ) : ℝ) ^ s.re)⁻¹ ^ d < 1 :=
        pow_lt_one₀ (by positivity) hlt1 (by omega)
      linarith
    exact ⟨Finset.analyticAt_fun_prod _ fun d hd => (hterm d hd).1,
      Finset.prod_ne_zero_iff.mpr fun d hd => (hterm d hd).2⟩
  have hlocal : ∀ s₀ : ℂ, (1 / ((N + 1 : ℕ) : ℝ)) < s₀.re →
      ∃ (B : Finset Nat.Primes) (G : ℂ → ℂ),
        AnalyticAt ℂ G s₀ ∧ G s₀ ≠ 0 ∧
        (∀ p : Nat.Primes, p ∉ B → 1 - (m : ℂ) / ((p : ℕ) : ℂ) ^ s₀ ≠ 0) ∧
        (estermannTail m N a =ᶠ[𝓝[≠] s₀] fun s => (∏ p ∈ B, R p s) * G s) := by
    intro s₀ hs₀
    let σ₀ : ℝ := (1 / ((N + 1 : ℕ) : ℝ) + s₀.re) / 2
    have hσ₀_gt : (1 / ((N + 1 : ℕ) : ℝ)) < σ₀ := by simp only [σ₀]; linarith
    have hσ₀_lt : σ₀ < s₀.re := by simp only [σ₀]; linarith
    have hσ₀_pos : 0 < σ₀ := lt_trans (by positivity) hσ₀_gt
    have hN1σ : 1 < ((N + 1 : ℕ) : ℝ) * σ₀ := by
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      rwa [div_lt_iff₀ hpos, mul_comm] at hσ₀_gt
    let C₀ : ℝ := 8 * (m : ℝ)
    let P₀ : ℕ := Nat.ceil (C₀ ^ (σ₀⁻¹)) + 1
    let B : Finset Nat.Primes :=
      ((Finset.range (P₀ + 1)).filter Nat.Prime).attach.map
        ⟨fun x : {n // n ∈ (Finset.range (P₀ + 1)).filter Nat.Prime} =>
          (⟨x.1, (Finset.mem_filter.mp x.2).2⟩ : Nat.Primes),
         fun _ _ h => Subtype.ext (congr_arg (fun p : Nat.Primes => (p : ℕ)) h)⟩
    let U : Set ℂ := {s : ℂ | σ₀ < s.re}
    have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    let g : {p : Nat.Primes // p ∉ B} → ℝ := fun p =>
      4 * ((m : ℝ) * ((p.1 : ℕ) : ℝ) ^ (-σ₀)) ^ (N + 1)
    have hg_sum : Summable g := by
      have h1 : Summable fun n : ℕ => ((n : ℝ) ^ (((N + 1 : ℕ) : ℝ) * σ₀))⁻¹ :=
        Real.summable_nat_rpow_inv.mpr hN1σ
      have h2 : Summable fun p : {p : Nat.Primes // p ∉ B} =>
          (((p.1 : ℕ) : ℝ) ^ (((N + 1 : ℕ) : ℝ) * σ₀))⁻¹ :=
        h1.comp_injective (fun x y h => Subtype.ext (Subtype.ext h))
      refine (h2.mul_left (4 * (m : ℝ) ^ (N + 1))).congr fun p => ?_
      simp only [g, mul_pow, mul_assoc]
      congr 2
      have hnonneg : (0 : ℝ) ≤ ((p.1 : ℕ) : ℝ) := Nat.cast_nonneg (p.1 : ℕ)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg,
        show -σ₀ * ((N + 1 : ℕ) : ℝ) = -(((N + 1 : ℕ) : ℝ) * σ₀) by ring,
        Real.rpow_neg hnonneg]
    have hnotB_gt : ∀ p : {p : Nat.Primes // p ∉ B}, C₀ < ((p.1 : ℕ) : ℝ) ^ σ₀ := by
      intro ⟨p, hp⟩
      have hgtP : P₀ < (p : ℕ) := by
        by_contra hle
        push Not at hle
        apply hp
        rw [Finset.mem_map]
        have hmem : (p : ℕ) ∈ (Finset.range (P₀ + 1)).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), p.2⟩
        exact ⟨⟨(p : ℕ), hmem⟩, Finset.mem_attach _ _, rfl⟩
      have hC0_pos : 0 < C₀ := by positivity
      have h1 : C₀ ^ (σ₀⁻¹) < ((p : ℕ) : ℝ) := by
        have ha := Nat.le_ceil (C₀ ^ (σ₀⁻¹))
        have hb : (P₀ : ℝ) < ((p : ℕ) : ℝ) := Nat.cast_lt.mpr hgtP
        simp only [P₀, Nat.cast_add, Nat.cast_one] at hb; linarith
      have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hC0_pos.le _) h1 hσ₀_pos
      rwa [← Real.rpow_mul hC0_pos.le, inv_mul_cancel₀ hσ₀_pos.ne', Real.rpow_one] at h2
    have hg_le : ∀ p : {p : Nat.Primes // p ∉ B}, g p ≤ 1 / 2 := by
      intro p
      have hgt := hnotB_gt p
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hmp : (m : ℝ) * ((p.1 : ℕ) : ℝ) ^ (-σ₀) ≤ 1 / 8 := by
        rw [Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv,
          div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.1.2.pos) _)]
        simp only [C₀] at hgt; linarith
      have hpow_le : ((m : ℝ) * ((p.1 : ℕ) : ℝ) ^ (-σ₀)) ^ (N + 1) ≤ (1 / 8 : ℝ) ^ (N + 1) :=
        pow_le_pow_left₀ (by positivity) hmp (N + 1)
      have h8 : (1 / 8 : ℝ) ^ (N + 1) ≤ (1 / 8 : ℝ) := by
        have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num) (by omega : 1 ≤ N + 1)
        simpa using h
      simp only [g]; linarith
    have hR_bnd : ∀ p : {p : Nat.Primes // p ∉ B}, ∀ s ∈ U, ‖R p.1 s - 1‖ ≤ g p := by
      intro p s hs
      set z : ℂ := (((p.1 : ℕ) : ℂ) ^ s)⁻¹
      have hz_norm : ‖z‖ ≤ ((p.1 : ℕ) : ℝ) ^ (-σ₀) := by
        rw [norm_inv, norm_nat_cpow_eq p.1.2.pos, Real.rpow_neg (Nat.cast_nonneg _)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.1.2.pos) _)
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.1.2.one_lt.le) (le_of_lt hs))
      have hgt := hnotB_gt p
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hz_le : ‖z‖ ≤ 1 / (2 * (m : ℝ)) := by
        calc ‖z‖ ≤ ((p.1 : ℕ) : ℝ) ^ (-σ₀) := hz_norm
          _ = (((p.1 : ℕ) : ℝ) ^ σ₀)⁻¹ := Real.rpow_neg (Nat.cast_nonneg (p.1 : ℕ)) σ₀
          _ ≤ C₀⁻¹ := inv_anti₀ (by positivity) hgt.le
          _ ≤ 1 / (2 * (m : ℝ)) := by
              rw [one_div]; exact inv_anti₀ (by positivity) (by simp only [C₀]; linarith)
      obtain ⟨_, _, _, hexp, hu_bnd⟩ := exp_tail_eq_ratio (N := N) (by omega : 1 ≤ m) a ha hz_le
      set u : ℂ := ∑' n : ℕ,
        (((if n = 0 then (0 : ℝ) else
          ((m ^ n - ∑ d ∈ n.divisors.filter (· ≤ N), d * a d : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) * z ^ n
      have hu_le1 : ‖u‖ ≤ 1 := by
        have hmz : (m : ℝ) * ‖z‖ ≤ 1 / 2 := by
          have := mul_le_mul_of_nonneg_left hz_le hm_pos.le
          calc (m : ℝ) * ‖z‖ ≤ (m : ℝ) * (1 / (2 * (m : ℝ))) := this
            _ = 1 / 2 := by field_simp [hm_pos.ne']
        have hp1 : ((m : ℝ) * ‖z‖) ^ (N + 1) ≤ 1 / 2 := by
          have hstep1 : ((m : ℝ) * ‖z‖) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ (N + 1) :=
            pow_le_pow_left₀ (by positivity) hmz (N + 1)
          have hstep2 : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) := by
            have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) ≤ 1) (by omega : 1 ≤ N + 1)
            simpa using this
          linarith
        have hu_bnd' : ‖u‖ ≤ 2 * ((m : ℝ) * ‖z‖) ^ (N + 1) := hu_bnd
        linarith
      have hReq : R p.1 s = (∏ d ∈ Finset.Icc 1 N, (1 - z ^ d) ^ a d) / (1 - (m : ℂ) * z) := by
        simp [R, z, div_eq_mul_inv]
      have hexp' : Complex.exp u = (∏ d ∈ Finset.Icc 1 N, (1 - z ^ d) ^ a d) / (1 - (m : ℂ) * z) := hexp
      have hu_bnd' : ‖u‖ ≤ 2 * ((m : ℝ) * ‖z‖) ^ (N + 1) := hu_bnd
      rw [hReq, ← hexp']
      calc ‖Complex.exp u - 1‖ ≤ 2 * ‖u‖ := Complex.norm_exp_sub_one_le hu_le1
        _ ≤ 2 * (2 * ((m : ℝ) * ‖z‖) ^ (N + 1)) := by gcongr
        _ = 4 * ((m : ℝ) * ‖z‖) ^ (N + 1) := by ring
        _ ≤ 4 * ((m : ℝ) * ((p.1 : ℕ) : ℝ) ^ (-σ₀)) ^ (N + 1) := by gcongr
    have hR_diff : ∀ p : {p : Nat.Primes // p ∉ B}, DifferentiableOn ℂ (fun s => R p.1 s) U := by
      intro p s hs
      have hnum := (hnum_an_ne p.1 s (lt_trans hσ₀_pos hs)).1
      have hden := (meromorphicOrderAt_one_sub_div_cpow p.1.2.two_le (m : ℂ) s).1
      have hden_ne : 1 - (m : ℂ) / ((p.1 : ℕ) : ℂ) ^ s ≠ 0 := by
        have hgt := hnotB_gt p
        have hnorm_p : ((p.1 : ℕ) : ℝ) ^ σ₀ ≤ ‖((p.1 : ℕ) : ℂ) ^ s‖ := by
          rw [norm_nat_cpow_eq p.1.2.pos]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.1.2.one_lt.le) (le_of_lt hs)
        intro h0
        have h1 := congr_arg norm (sub_eq_zero.mp h0).symm
        have hnorm_pos : 0 < ‖((p.1 : ℕ) : ℂ) ^ s‖ := by
          have : 0 < C₀ := by positivity
          linarith
        rw [norm_div, Complex.norm_natCast, norm_one, div_eq_one_iff_eq hnorm_pos.ne'] at h1
        simp only [C₀] at hgt; linarith
      exact (hnum.differentiableAt.div hden.differentiableAt hden_ne).differentiableWithinAt
    obtain ⟨hG_prod, hG_an, hG_ne⟩ :=
      analyticOnNhd_exp_tsum_log_of_norm_sub_one_le hU hg_sum hR_diff hR_bnd hg_le
    refine ⟨B, fun s => Complex.exp (∑' p : {p : Nat.Primes // p ∉ B}, Complex.log (R p.1 s)),
      hG_an s₀ hσ₀_lt, hG_ne s₀ hσ₀_lt, fun p hp => ?_, ?_⟩
    · have hgt := hnotB_gt ⟨p, hp⟩
      have hnorm_p : ((p : ℕ) : ℝ) ^ σ₀ ≤ ‖((p : ℕ) : ℂ) ^ s₀‖ := by
        rw [norm_nat_cpow_eq p.2.pos]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.2.one_lt.le) hσ₀_lt.le
      intro h0
      have h1 := congr_arg norm (sub_eq_zero.mp h0).symm
      have hnorm_pos : 0 < ‖((p : ℕ) : ℂ) ^ s₀‖ := by
        have : 0 < C₀ := by positivity
        linarith
      rw [norm_div, Complex.norm_natCast, norm_one, div_eq_one_iff_eq hnorm_pos.ne'] at h1
      simp only [C₀] at hgt; linarith
    · filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hσ₀_lt)] with s hs
      have hfull := (B.hasProd (fun p => R p s)).mul_compl (hG_prod s hs)
      exact hfull.tprod_eq
  refine ⟨?_, ?_, ?_⟩
  · -- MeromorphicOn estermannTail {s | 1/(N+1) < s.re}
    intro s₀ hs₀
    have hs₀' : (1 / ((N + 1 : ℕ) : ℝ)) < s₀.re := hs₀
    obtain ⟨B, G, hG_an, _, _, heq_nhds⟩ := hlocal s₀ hs₀'
    have hH : MeromorphicAt (fun s => (∏ p ∈ B, R p s) * G s) s₀ := by
      refine MeromorphicAt.mul ?_ hG_an.meromorphicAt
      refine meromorphicAt_finset_prod B fun p _ => ?_
      have hpos : 0 < s₀.re := lt_trans (by positivity) hs₀'
      exact (hnum_an_ne p s₀ hpos).1.meromorphicAt.div
        (meromorphicOrderAt_one_sub_div_cpow p.2.two_le (m : ℂ) s₀).1.meromorphicAt
    exact hH.congr heq_nhds.symm
  · -- Agreement with traceEulerProduct on {1 < s.re ∧ m < 2 ^ s.re}
    intro s hs1 hsm
    rw [traceEulerProduct_trivialRep]
    unfold estermannApprox estermannTail
    have hs_pos : 0 < s.re := by linarith
    -- For each d ∈ Icc 1 N, riemannZeta (d * s) has Euler product ∏' p, (1 - p^(-d*s))⁻¹
    have hzeta_prod : ∀ d ∈ Finset.Icc 1 N,
        HasProd (fun p : Nat.Primes => ((1 - (((p : ℕ) : ℂ) ^ s)⁻¹ ^ d)⁻¹) ^ a d)
          ((riemannZeta ((d : ℂ) * s)) ^ a d) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hre : 1 < ((d : ℂ) * s).re := by
        simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
        have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
        nlinarith
      have hz := riemannZeta_eulerProduct_hasProd hre
      have hz_pow : HasProd (fun p : Nat.Primes => ((1 - ((p : ℕ) : ℂ) ^ (-((d : ℂ) * s)))⁻¹) ^ a d)
          ((riemannZeta ((d : ℂ) * s)) ^ a d) := by
        have hpow : ∀ k : ℕ, HasProd (fun p : Nat.Primes => ((1 - ((p : ℕ) : ℂ) ^ (-((d : ℂ) * s)))⁻¹) ^ k)
            ((riemannZeta ((d : ℂ) * s)) ^ k) := by
          intro k
          induction k with
          | zero => simp [hasProd_one]
          | succ k ih =>
            simp_rw [pow_succ]
            exact ih.mul hz
        exact hpow (a d)
      refine hz_pow.congr_fun fun p => ?_
      congr 3
      rw [Complex.cpow_neg, inv_pow, ← Complex.cpow_nat_mul]
    -- Product over d ∈ Icc 1 N of those HasProds
    have hZ_prod : HasProd
        (fun p : Nat.Primes => ∏ d ∈ Finset.Icc 1 N, ((1 - (((p : ℕ) : ℂ) ^ s)⁻¹ ^ d)⁻¹) ^ a d)
        (∏ d ∈ Finset.Icc 1 N, (riemannZeta ((d : ℂ) * s)) ^ a d) := by
      have hind : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
          HasProd (fun p : Nat.Primes => ∏ d ∈ S, ((1 - (((p : ℕ) : ℂ) ^ s)⁻¹ ^ d)⁻¹) ^ a d)
            (∏ d ∈ S, (riemannZeta ((d : ℂ) * s)) ^ a d) := by
        intro S hS
        induction S using Finset.induction with
        | empty => simp [hasProd_one]
        | insert d t hdt ih =>
          simp_rw [Finset.prod_insert hdt]
          exact (hzeta_prod d (hS (Finset.mem_insert_self d t))).mul
            (ih (Finset.Subset.trans (Finset.subset_insert d t) hS))
      exact hind _ Finset.Subset.rfl
    have htail_has : HasProd (fun p : Nat.Primes => R p s) (estermannTail m N a s) := by
      have hM_mult : Multipliable (fun p : Nat.Primes => (1 - (m : ℂ) / ((p : ℕ) : ℂ) ^ s)⁻¹) := by
        obtain ⟨_, _, _, hconv, _⟩ := meromorphic_comparison_half_plane ℚ ℚ m (trivialRep m)
        have hm1 := (hconv s hs1 hsm).1
        rw [← ratPrimeEquiv.multipliable_iff]
        exact hm1.congr fun P => traceLocalFactor_trivialRep m P s
      have hZne : (∏ d ∈ Finset.Icc 1 N, (riemannZeta ((d : ℂ) * s)) ^ a d) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun d hd => by
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hre : 1 ≤ ((d : ℂ) * s).re := by
            simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
            have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
            nlinarith
          exact pow_ne_zero _ (riemannZeta_ne_zero_of_one_le_re hre)
      have hR_has : HasProd (fun p : Nat.Primes => R p s)
          ((∏' p : Nat.Primes, (1 - (m : ℂ) / ((p : ℕ) : ℂ) ^ s)⁻¹) /
            (∏ d ∈ Finset.Icc 1 N, (riemannZeta ((d : ℂ) * s)) ^ a d)) := by
        refine (hM_mult.hasProd.div₀ hZ_prod hZne).congr_fun fun p => ?_
        simp only [R, Finset.prod_inv_distrib, inv_pow, div_inv_eq_mul]
        rw [div_eq_mul_inv, mul_comm]
      have hR_eq : estermannTail m N a s = ∏' p : Nat.Primes, R p s := rfl
      rw [hR_eq, hR_has.tprod_eq]
      exact hR_has
    have hmul := hZ_prod.mul htail_has
    have hmul_congr : HasProd (fun p : Nat.Primes => (1 - (m : ℂ) / ((p : ℕ) : ℂ) ^ s)⁻¹)
        ((∏ d ∈ Finset.Icc 1 N, (riemannZeta ((d : ℂ) * s)) ^ a d) * estermannTail m N a s) := by
      refine hmul.congr_fun fun p => ?_
      have hnum_ne := (hnum_an_ne p s hs_pos).2
      have hprod_inv : (∏ d ∈ Finset.Icc 1 N, ((1 - (((p : ℕ) : ℂ) ^ s)⁻¹ ^ d)⁻¹) ^ a d) =
          (∏ d ∈ Finset.Icc 1 N, (1 - (((p : ℕ) : ℂ) ^ s)⁻¹ ^ d) ^ a d)⁻¹ := by
        rw [← Finset.prod_inv_distrib]; refine Finset.prod_congr rfl fun d _ => inv_pow _ _
      have hdiv : (∏ d ∈ Finset.Icc 1 N, (1 - (((p : ℕ) : ℂ) ^ s)⁻¹ ^ d) ^ a d) /
          (1 - (m : ℂ) / ((p : ℕ) : ℂ) ^ s) =
          (∏ d ∈ Finset.Icc 1 N, (1 - (((p : ℕ) : ℂ) ^ s)⁻¹ ^ d) ^ a d) *
            (1 - (m : ℂ) / ((p : ℕ) : ℂ) ^ s)⁻¹ := div_eq_mul_inv _ _
      simp only [R, hprod_inv, hdiv]
      rw [← mul_assoc, inv_mul_cancel₀ hnum_ne, one_mul]
    exact hmul_congr.tprod_eq.symm
  · -- Simple pole of estermannTail at any s₀ with p₀^s₀ = m and Re(s₀) > 1/(N+1)
    intro p₀ s₀ hs₀ hp₀
    have hs₀_pos : 0 < s₀.re := lt_trans (by positivity) hs₀
    obtain ⟨B, G, hG_an, hG_ne, hnotB_ne, heq_nhds⟩ := hlocal s₀ hs₀
    rw [meromorphicOrderAt_congr heq_nhds]
    have hB_mero : ∀ p ∈ B, MeromorphicAt (fun s => R p s) s₀ := fun p _ =>
      (hnum_an_ne p s₀ hs₀_pos).1.meromorphicAt.div
        (meromorphicOrderAt_one_sub_div_cpow p.2.two_le (m : ℂ) s₀).1.meromorphicAt
    have hprod_mero := meromorphicAt_finset_prod B hB_mero
    change meromorphicOrderAt ((fun s => ∏ p ∈ B, R p s) * G) s₀ = _
    rw [meromorphicOrderAt_mul hprod_mero hG_an.meromorphicAt]
    have hG_ord : meromorphicOrderAt G s₀ = 0 := by
      rw [hG_an.meromorphicOrderAt_eq, hG_an.analyticOrderAt_eq_zero.mpr hG_ne]; rfl
    rw [hG_ord, add_zero, meromorphicOrderAt_finset_prod B hB_mero]
    have hp₀_zero : 1 - (m : ℂ) / ((p₀ : ℕ) : ℂ) ^ s₀ = 0 := by
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hp₀, div_self hm_ne, sub_self]
    have hp₀_mem : p₀ ∈ B := by
      by_contra hnot; exact hnotB_ne p₀ hnot hp₀_zero
    have hp_ne : ∀ p : Nat.Primes, p ≠ p₀ → 1 - (m : ℂ) / ((p : ℕ) : ℂ) ^ s₀ ≠ 0 := by
      intro p hne h0
      have hnorm0 : ((p₀ : ℕ) : ℝ) ^ s₀.re = (m : ℝ) := by
        have := congr_arg norm hp₀
        rwa [norm_nat_cpow_eq p₀.2.pos, Complex.norm_natCast] at this
      have hnorm : ((p : ℕ) : ℝ) ^ s₀.re = (m : ℝ) := by
        have h1 := (div_eq_one_iff_eq (by
          rw [Ne, Complex.cpow_eq_zero_iff]; push Not
          exact fun h => (Nat.cast_ne_zero.mpr p.2.ne_zero h).elim)).mp (sub_eq_zero.mp h0).symm
        have h2 := congr_arg norm h1
        rw [norm_nat_cpow_eq p.2.pos, Complex.norm_natCast] at h2
        exact h2.symm
      have heq_r : ((p : ℕ) : ℝ) = ((p₀ : ℕ) : ℝ) := by
        have h3 : ((p : ℕ) : ℝ) ^ s₀.re = ((p₀ : ℕ) : ℝ) ^ s₀.re := hnorm.trans hnorm0.symm
        have h4 := congr_arg (fun x : ℝ => x ^ (s₀.re⁻¹)) h3
        simpa [← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hs₀_pos.ne'] using h4
      exact hne (Subtype.ext (by exact_mod_cast heq_r))
    have hR_ord : ∀ p ∈ B, meromorphicOrderAt (fun s => R p s) s₀ =
        if p = p₀ then ((-1 : ℤ) : WithTop ℤ) else 0 := by
      intro p _
      obtain ⟨hnum_an, hnum_ne⟩ := hnum_an_ne p s₀ hs₀_pos
      obtain ⟨hden_an, hden_ne0, hden_eq0⟩ := meromorphicOrderAt_one_sub_div_cpow p.2.two_le (m : ℂ) s₀
      change meromorphicOrderAt ((fun w : ℂ => ∏ d ∈ Finset.Icc 1 N, (1 - (((p : ℕ) : ℂ) ^ w)⁻¹ ^ d) ^ a d) /
        (fun w : ℂ => 1 - (m : ℂ) / ((p : ℕ) : ℂ) ^ w)) s₀ = _
      rw [meromorphicOrderAt_div hnum_an.meromorphicAt hden_an.meromorphicAt]
      have hnum_ord : meromorphicOrderAt
          (fun w : ℂ => ∏ d ∈ Finset.Icc 1 N, (1 - (((p : ℕ) : ℂ) ^ w)⁻¹ ^ d) ^ a d) s₀ = 0 := by
        rw [hnum_an.meromorphicOrderAt_eq, hnum_an.analyticOrderAt_eq_zero.mpr hnum_ne]; rfl
      rw [hnum_ord]
      split_ifs with heq
      · subst heq; rw [hden_eq0 hp₀_zero]; rfl
      · rw [hden_ne0 (hp_ne p heq)]; rfl
    rw [Finset.sum_congr rfl hR_ord, Finset.sum_ite_eq' B p₀, if_pos hp₀_mem]

lemma meromorphicAt_and_order_riemannZeta_mul {d : ℕ} (hd : 1 ≤ d) (s₀ : ℂ) :
    MeromorphicAt (fun s : ℂ => riemannZeta ((d : ℂ) * s)) s₀ ∧
    (riemannZeta ((d : ℂ) * s₀) ≠ 0 →
      meromorphicOrderAt (fun s : ℂ => riemannZeta ((d : ℂ) * s)) s₀ ≤ 0) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases h1 : (d : ℂ) * s₀ = 1
  · let G : ℂ → ℂ := Function.update (fun z : ℂ => (z - 1) * riemannZeta z) 1 1
    have hG_an : AnalyticAt ℂ G 1 := by
      refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have hdiff : DifferentiableAt ℂ (fun w : ℂ => (w - 1) * riemannZeta w) z :=
          (differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hz)
        have hev : G =ᶠ[𝓝 z] fun w : ℂ => (w - 1) * riemannZeta w := by
          filter_upwards [isOpen_ne.mem_nhds hz] with w hw
          simp [G, hw]
        exact hdiff.congr_of_eventuallyEq hev
      · simpa only [G, continuousAt_update_same] using riemannZeta_residue_one
    have hG_an' : AnalyticAt ℂ G ((d : ℂ) * s₀) := by rwa [h1]
    have hcomp_an : AnalyticAt ℂ (fun s : ℂ => G ((d : ℂ) * s)) s₀ :=
      hG_an'.comp (analyticAt_const.mul analyticAt_id)
    have hlin_an : AnalyticAt ℂ (fun s : ℂ => (d : ℂ) * s - 1) s₀ :=
      (analyticAt_const.mul analyticAt_id).sub analyticAt_const
    have hdiv_eq : (fun s : ℂ => riemannZeta ((d : ℂ) * s)) =ᶠ[𝓝[≠] s₀]
        (fun s : ℂ => G ((d : ℂ) * s) / ((d : ℂ) * s - 1)) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hds_ne : (d : ℂ) * s ≠ 1 := by
        intro h; apply hs
        apply mul_left_cancel₀ hd_ne
        exact h.trans h1.symm
      have hsub_ne : (d : ℂ) * s - 1 ≠ 0 := sub_ne_zero.mpr hds_ne
      simp only [G, Function.update_of_ne hds_ne]
      field_simp [hsub_ne]
    have hmero : MeromorphicAt (fun s : ℂ => riemannZeta ((d : ℂ) * s)) s₀ :=
      (hcomp_an.meromorphicAt.div hlin_an.meromorphicAt).congr hdiv_eq.symm
    refine ⟨hmero, fun _ => ?_⟩
    rw [meromorphicOrderAt_congr hdiv_eq]
    change meromorphicOrderAt ((fun s : ℂ => G ((d : ℂ) * s)) / (fun s : ℂ => (d : ℂ) * s - 1)) s₀ ≤ 0
    rw [meromorphicOrderAt_div hcomp_an.meromorphicAt hlin_an.meromorphicAt]
    have hnum_ord : meromorphicOrderAt (fun s : ℂ => G ((d : ℂ) * s)) s₀ = 0 := by
      rw [hcomp_an.meromorphicOrderAt_eq, hcomp_an.analyticOrderAt_eq_zero.mpr (by
        simp [G, h1])]
      rfl
    have hden_ord : meromorphicOrderAt (fun s : ℂ => (d : ℂ) * s - 1) s₀ = (1 : ℤ) := by
      have hderiv : HasDerivAt (fun s : ℂ => (d : ℂ) * s - 1) (d : ℂ) s₀ := by
        have h1d : HasDerivAt (fun s : ℂ => (d : ℂ) * s) (d : ℂ) s₀ := by
          simpa using (hasDerivAt_id s₀).const_mul (d : ℂ)
        have h2d := h1d.sub (hasDerivAt_const s₀ (1 : ℂ))
        rw [sub_zero] at h2d
        exact h2d
      have ho := hlin_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [h1])
        (by rw [hderiv.deriv]; exact hd_ne)
      rw [hlin_an.meromorphicOrderAt_eq, ho]; rfl
    rw [hnum_ord, hden_ord]
    decide
  · have hdiff : DifferentiableOn ℂ (fun s : ℂ => riemannZeta ((d : ℂ) * s))
        {s : ℂ | (d : ℂ) * s ≠ 1} := fun s hs =>
      ((differentiableAt_riemannZeta hs).comp s
        ((differentiableAt_const (d : ℂ)).mul differentiableAt_id)).differentiableWithinAt
    have hopen : IsOpen {s : ℂ | (d : ℂ) * s ≠ 1} :=
      isOpen_ne.preimage (continuous_const.mul continuous_id)
    have han : AnalyticAt ℂ (fun s : ℂ => riemannZeta ((d : ℂ) * s)) s₀ :=
      (hdiff.analyticOnNhd hopen) s₀ h1
    refine ⟨han.meromorphicAt, fun hne => ?_⟩
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hne]
    exact le_rfl

lemma meromorphicOn_estermannApprox {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) (a : ℕ → ℕ)
    (ha : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors, d * a d = m ^ n) :
    MeromorphicOn (estermannApprox m N a) {s : ℂ | (1 / ((N + 1 : ℕ) : ℝ)) < s.re} := by
  intro s₀ hs₀
  have htail := (estermannTail_props hm hN a ha).1 s₀ hs₀
  have hZ : MeromorphicAt (fun s : ℂ => ∏ d ∈ Finset.Icc 1 N, (riemannZeta ((d : ℂ) * s)) ^ a d) s₀ := by
    refine meromorphicAt_finset_prod (Finset.Icc 1 N) fun d hd => ?_
    exact (meromorphicAt_and_order_riemannZeta_mul (Finset.mem_Icc.mp hd).1 s₀).1.pow (a d)
  exact hZ.mul htail

/-- Glued meromorphic continuation M(s, trivialRep m) on all of {Re(s) > 0}. -/
noncomputable def estermannMeromorphic (m : ℕ) (a : ℕ → ℕ) (s : ℂ) : ℂ :=
  if 0 < s.re then estermannApprox m (Nat.floor (1 / s.re) + 2) a s else 0

lemma estermannMeromorphic_props {m : ℕ} (hm : 2 ≤ m) (a : ℕ → ℕ)
    (ha : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors, d * a d = m ^ n) :
    MeromorphicOn (estermannMeromorphic m a) {s : ℂ | 0 < s.re} ∧
    (∀ s : ℂ, 1 < s.re → (m : ℝ) < (2 : ℝ) ^ s.re →
      estermannMeromorphic m a s = traceEulerProduct ℚ ℚ (trivialRep m) s) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ s₀ : ℂ, (1 / ((N + 1 : ℕ) : ℝ)) < s₀.re →
      estermannMeromorphic m a =ᶠ[𝓝[≠] s₀] estermannApprox m N a) := by
  have hcompat : ∀ (N₁ N₂ : ℕ), 1 ≤ N₁ → 1 ≤ N₂ → N₁ ≤ N₂ →
      ∀ s₀ : ℂ, (1 / ((N₁ + 1 : ℕ) : ℝ)) < s₀.re →
        estermannApprox m N₁ a =ᶠ[𝓝[≠] s₀] estermannApprox m N₂ a := by
    intro N₁ N₂ hN₁ hN₂ hle s₀ hs₀
    let U : Set ℂ := {s : ℂ | (1 / ((N₁ + 1 : ℕ) : ℝ)) < s.re}
    let V : Set ℂ := {s : ℂ | 1 < s.re ∧ (m : ℝ) < (2 : ℝ) ^ s.re}
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hU_conn : IsConnected U := isConnected_re_gt (1 / ((N₁ + 1 : ℕ) : ℝ))
    have hV_open : IsOpen V :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const (Continuous.rpow continuous_const Complex.continuous_re (fun _ => Or.inl (by norm_num))))
    have hVU : V ⊆ U := fun s hs => by
      change (1 / ((N₁ + 1 : ℕ) : ℝ)) < s.re
      have : (1 / ((N₁ + 1 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ N₁ + 1)
      linarith [hs.1]
    have hVne : V.Nonempty := by
      refine ⟨((m + 2 : ℕ) : ℂ), ?_, ?_⟩
      · simp; linarith
      · rw [Complex.natCast_re, Real.rpow_natCast]
        have : m < 2 ^ (m + 2) := (Nat.lt_two_pow_self).trans
          (Nat.pow_lt_pow_right (by norm_num) (by omega))
        exact_mod_cast this
    have hM1 := meromorphicOn_estermannApprox hm hN₁ a ha
    have hM2 : MeromorphicOn (estermannApprox m N₂ a) U := fun s hs =>
      meromorphicOn_estermannApprox hm hN₂ a ha s (by
        change (1 / ((N₂ + 1 : ℕ) : ℝ)) < s.re
        have hle_div : (1 / ((N₂ + 1 : ℕ) : ℝ)) ≤ (1 / ((N₁ + 1 : ℕ) : ℝ)) := by
          gcongr
        exact lt_of_le_of_lt hle_div hs)
    have hEqV : Set.EqOn (estermannApprox m N₁ a) (estermannApprox m N₂ a) V := fun s hs => by
      rw [(estermannTail_props hm hN₁ a ha).2.1 s hs.1 hs.2,
        (estermannTail_props hm hN₂ a ha).2.1 s hs.1 hs.2]
    exact meromorphicOn_eventuallyEq_nhdsNE_of_eqOn_open hU_open hU_conn hV_open hVU hVne
      hM1 hM2 hEqV s₀ hs₀
  have hcompat_any : ∀ (N₁ N₂ : ℕ), 1 ≤ N₁ → 1 ≤ N₂ →
      ∀ s₀ : ℂ, (1 / ((N₁ + 1 : ℕ) : ℝ)) < s₀.re → (1 / ((N₂ + 1 : ℕ) : ℝ)) < s₀.re →
        estermannApprox m N₁ a =ᶠ[𝓝[≠] s₀] estermannApprox m N₂ a := by
    intro N₁ N₂ hN₁ hN₂ s₀ hs₁ hs₂
    rcases le_total N₁ N₂ with h | h
    · exact hcompat N₁ N₂ hN₁ hN₂ h s₀ hs₁
    · exact (hcompat N₂ N₁ hN₂ hN₁ h s₀ hs₂).symm
  have hglue_N : ∀ (N : ℕ), 1 ≤ N → ∀ s₀ : ℂ, (1 / ((N + 1 : ℕ) : ℝ)) < s₀.re →
      estermannMeromorphic m a =ᶠ[𝓝[≠] s₀] estermannApprox m N a := by
    intro N hN s₀ hs₀
    have hs₀_pos : 0 < s₀.re := lt_trans (by positivity) hs₀
    let k : ℕ := Nat.floor (1 / s₀.re)
    -- Near s₀, 1 / s.re lies in (k - 1, k + 1), so ⌊1 / s.re⌋ ∈ {k - 1, k, k + 1} (actually at most 3 values, all ≥ 0)
    have hcont : ContinuousAt (fun s : ℂ => 1 / s.re) s₀ :=
      continuousAt_const.div Complex.continuous_re.continuousAt hs₀_pos.ne'
    have hlt_up : 1 / s₀.re < (k : ℝ) + 1 := Nat.lt_floor_add_one (1 / s₀.re)
    have hgt_lo : (k : ℝ) - 1 < 1 / s₀.re := by
      have := Nat.floor_le (by positivity : 0 ≤ 1 / s₀.re); linarith
    have hev_re : ∀ᶠ s in 𝓝 s₀, 0 < s.re ∧ (k : ℝ) - 1 < 1 / s.re ∧ 1 / s.re < (k : ℝ) + 1 := by
      have h1 : ∀ᶠ s in 𝓝 s₀, 0 < s.re := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀_pos
      have h2 : ∀ᶠ s in 𝓝 s₀, (k : ℝ) - 1 < 1 / s.re := hcont.eventually (Ioi_mem_nhds hgt_lo)
      have h3 : ∀ᶠ s in 𝓝 s₀, 1 / s.re < (k : ℝ) + 1 := hcont.eventually (Iio_mem_nhds hlt_up)
      exact h1.and (h2.and h3)
    have hbound : ∀ j : ℕ, k - 1 ≤ j → (1 / ((j + 2 + 1 : ℕ) : ℝ)) < s₀.re := by
      intro j hj
      rw [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ hs₀_pos]
      have h1 : (k : ℝ) + 1 ≤ ((j + 2 + 1 : ℕ) : ℝ) := by
        have : k + 1 ≤ j + 2 + 1 := by omega
        exact_mod_cast this
      linarith
    have heq_m1 := hcompat_any (k - 1 + 2) N (by omega) hN s₀ (hbound (k - 1) le_rfl) hs₀
    have heq_0 := hcompat_any (k + 2) N (by omega) hN s₀ (hbound k (by omega)) hs₀
    filter_upwards [nhdsWithin_le_nhds hev_re, heq_m1, heq_0] with s ⟨hs_pos, hs_lo, hs_hi⟩ hm1 h0
    simp only [estermannMeromorphic, if_pos hs_pos]
    have hfl_le : Nat.floor (1 / s.re) ≤ k := by
      have : Nat.floor (1 / s.re) < k + 1 := (Nat.floor_lt (by positivity)).mpr (by push_cast; exact hs_hi)
      omega
    have hfl_ge : k - 1 ≤ Nat.floor (1 / s.re) := by
      by_cases hk0 : k = 0
      · simp [hk0]
      · have h1 : ((k - 1 : ℕ) : ℝ) ≤ 1 / s.re := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; linarith
        exact Nat.le_floor h1
    have hcases : Nat.floor (1 / s.re) = k - 1 ∨ Nat.floor (1 / s.re) = k := by omega
    rcases hcases with hc | hc
    · rw [hc]; exact hm1
    · rw [hc]; exact h0
  refine ⟨fun s₀ hs₀ => ?_, fun s hs1 hsm => ?_, hglue_N⟩
  · have hs₀' : 0 < s₀.re := hs₀
    let N : ℕ := Nat.floor (1 / s₀.re) + 1
    have hN : 1 ≤ N := by omega
    have hsN : (1 / ((N + 1 : ℕ) : ℝ)) < s₀.re := by
      rw [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ hs₀']
      have hlt := Nat.lt_floor_add_one (1 / s₀.re)
      have : ((N + 1 : ℕ) : ℝ) = (Nat.floor (1 / s₀.re) : ℝ) + 2 := by
        simp only [N, Nat.cast_add, Nat.cast_one]; ring
      linarith
    exact (meromorphicOn_estermannApprox hm hN a ha s₀ hsN).congr (hglue_N N hN s₀ hsN).symm
  · have hs_pos : 0 < s.re := by linarith
    simp only [estermannMeromorphic, if_pos hs_pos]
    exact (estermannTail_props hm (by omega : 1 ≤ Nat.floor (1 / s.re) + 2) a ha).2.1 s hs1 hsm

/-! ### Section 5: Natural Boundary at Re(s) = 0 via Dirichlet Eta, Jensen, and Chebyshev -/

/-- Alternating Dirichlet eta series `η(w) = ∑_{k ≥ 0} ((2k+1)^{-w} - (2k+2)^{-w})`. -/
noncomputable def dirichletEta (w : ℂ) : ℂ :=
  ∑' k : ℕ, (((2 * k + 1 : ℕ) : ℂ) ^ (-w) - ((2 * k + 2 : ℕ) : ℂ) ^ (-w))

lemma dirichletEta_term_norm_le (k : ℕ) {w : ℂ} (hw : 0 < w.re) :
    ‖((2 * k + 1 : ℕ) : ℂ) ^ (-w) - ((2 * k + 2 : ℕ) : ℂ) ^ (-w)‖ ≤
      ‖w‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(w.re + 1)) := by
  let a : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  let b : ℝ := ((2 * k + 2 : ℕ) : ℝ)
  have ha_pos : 0 < a := by positivity
  have hab : a ≤ b := by simp only [a, b]; push_cast; linarith
  let F : ℝ → ℂ := fun u => Complex.exp (-w * (Real.log u : ℂ))
  have hF_deriv : ∀ u ∈ Set.Icc a b,
      HasDerivWithinAt F (F u * (-w * ((u⁻¹ : ℝ) : ℂ))) (Set.Icc a b) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
    have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
      (Real.hasDerivAt_log hu_pos.ne').ofReal_comp
    have hmul : HasDerivAt (fun x : ℝ => -w * (Real.log x : ℂ)) (-w * ((u⁻¹ : ℝ) : ℂ)) u :=
      hlog.const_mul (-w)
    exact hmul.cexp.hasDerivWithinAt
  have hF_bnd : ∀ u ∈ Set.Icc a b,
      ‖F u * (-w * ((u⁻¹ : ℝ) : ℂ))‖ ≤ ‖w‖ * a ^ (-(w.re + 1)) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
    have hFu : ‖F u‖ = u ^ (-w.re) := by
      simp only [F, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [Real.rpow_def_of_pos hu_pos, mul_comm]
    rw [norm_mul, norm_mul, hFu, norm_neg, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)]
    have hpow : u ^ (-w.re) * u⁻¹ = u ^ (-(w.re + 1)) := by
      rw [← Real.rpow_neg_one u, ← Real.rpow_add hu_pos]
      congr 1; ring
    have hle : u ^ (-(w.re + 1)) ≤ a ^ (-(w.re + 1)) := by
      rw [Real.rpow_neg hu_pos.le, Real.rpow_neg ha_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos ha_pos _)
        (Real.rpow_le_rpow ha_pos.le hu.1 (by linarith))
    calc u ^ (-w.re) * (‖w‖ * u⁻¹) = ‖w‖ * (u ^ (-w.re) * u⁻¹) := by ring
      _ = ‖w‖ * u ^ (-(w.re + 1)) := by rw [hpow]
      _ ≤ ‖w‖ * a ^ (-(w.re + 1)) := mul_le_mul_of_nonneg_left hle (norm_nonneg w)
  have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hF_deriv hF_bnd
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  have hba : ‖b - a‖ = 1 := by
    have : b - a = 1 := by simp only [a, b]; push_cast; ring
    rw [this, norm_one]
  have hFa : F a = ((2 * k + 1 : ℕ) : ℂ) ^ (-w) := by
    have hne : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Complex.cpow_def_of_ne_zero hne]
    simp only [F, a]
    rw [show ((2 * k + 1 : ℕ) : ℂ) = ((((2 * k + 1 : ℕ) : ℝ) : ℂ)) from (Complex.ofReal_natCast _).symm,
      ← Complex.ofReal_log ha_pos.le, mul_comm]
  have hFb : F b = ((2 * k + 2 : ℕ) : ℂ) ^ (-w) := by
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    have hne : ((2 * k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Complex.cpow_def_of_ne_zero hne]
    simp only [F, b]
    rw [show ((2 * k + 2 : ℕ) : ℂ) = ((((2 * k + 2 : ℕ) : ℝ) : ℂ)) from (Complex.ofReal_natCast _).symm,
      ← Complex.ofReal_log hb_pos.le, mul_comm]
  rw [hba, mul_one, norm_sub_rev, hFa, hFb] at hmvt
  exact hmvt

lemma tsum_nat_add_one_rpow_neg_le {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(σ + 1))) ∧
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(σ + 1))) ≤ 1 + 1 / σ := by
  have hsum_nat : Summable (fun n : ℕ => ((n : ℝ) ^ (σ + 1))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(σ + 1))) := by
    have h1 := hsum_nat.comp_injective Nat.succ_injective
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg _)]
  refine ⟨hsum, ?_⟩
  refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun N => ?_
  have hstep : ∀ n : ℕ, 1 ≤ n →
      ((n + 1 : ℕ) : ℝ) ^ (-(σ + 1)) ≤ (((n : ℝ) ^ (-σ)) - (((n + 1 : ℕ) : ℝ) ^ (-σ))) / σ := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn (fun x : ℝ => x ^ (-σ)) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
      fun x hx => (Real.continuousAt_rpow_const x (-σ) (Or.inl (lt_of_lt_of_le hn_pos hx.1).ne')).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivAt (fun y : ℝ => y ^ (-σ)) ((-σ) * x ^ (-σ - 1)) x :=
      fun x hx => Real.hasDerivAt_rpow_const (Or.inl (lt_trans hn_pos hx.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ (-σ))
      (fun x => (-σ) * x ^ (-σ - 1)) hlt hcont hderiv
    have hden : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hden, div_one] at hslope
    have hc_pos : 0 < c := lt_trans hn_pos hc.1
    have hceq : (((n : ℝ) ^ (-σ)) - (((n + 1 : ℕ) : ℝ) ^ (-σ))) / σ = c ^ (-(σ + 1)) := by
      have h1 : (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) = σ * c ^ (-(σ + 1)) := by
        have h2 : -σ - 1 = -(σ + 1) := by ring
        rw [h2] at hslope; linarith
      rw [h1, mul_div_cancel_left₀ _ hσ.ne']
    rw [hceq, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg hc_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos _)
      (Real.rpow_le_rpow hc_pos.le hc.2.le (by linarith))
  cases N with
  | zero => simp; positivity
  | succ M =>
    rw [Finset.sum_range_succ']
    have h0 : ((0 + 1 : ℕ) : ℝ) ^ (-(σ + 1)) = 1 := by simp
    rw [h0]
    have htel : ∑ k ∈ Finset.range M, ((k + 1 + 1 : ℕ) : ℝ) ^ (-(σ + 1)) ≤ 1 / σ := by
      calc ∑ k ∈ Finset.range M, ((k + 1 + 1 : ℕ) : ℝ) ^ (-(σ + 1))
          ≤ ∑ k ∈ Finset.range M, ((((k + 1 : ℕ) : ℝ) ^ (-σ)) - (((k + 1 + 1 : ℕ) : ℝ) ^ (-σ))) / σ :=
            Finset.sum_le_sum fun k _ => hstep (k + 1) (by omega)
        _ = (∑ k ∈ Finset.range M, ((((k + 1 : ℕ) : ℝ) ^ (-σ)) - (((k + 1 + 1 : ℕ) : ℝ) ^ (-σ)))) / σ :=
            (Finset.sum_div _ _ _).symm
        _ = (((0 + 1 : ℕ) : ℝ) ^ (-σ) - (((M + 1 : ℕ) : ℝ) ^ (-σ))) / σ := by
            congr 1
            have hsub := Finset.sum_range_sub' (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-σ)) M
            exact hsub
        _ ≤ 1 / σ := by
            gcongr
            have h1 : ((0 + 1 : ℕ) : ℝ) ^ (-σ) = 1 := by simp
            have hnn : 0 ≤ ((M + 1 : ℕ) : ℝ) ^ (-σ) := by positivity
            linarith
    linarith

lemma dirichletEta_analytic_and_bound :
    AnalyticOnNhd ℂ dirichletEta {w : ℂ | 0 < w.re} ∧
    ∀ {σ : ℝ}, 0 < σ → ∀ {w : ℂ}, σ ≤ w.re →
      ‖dirichletEta w‖ ≤ ‖w‖ * (1 + 1 / σ) := by
  have hodd_sum : ∀ {σ : ℝ}, 0 < σ →
      Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) ^ (-(σ + 1))) ∧
      (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ) ^ (-(σ + 1))) ≤ 1 + 1 / σ := by
    intro σ hσ
    obtain ⟨hsum_all, hle_all⟩ := tsum_nat_add_one_rpow_neg_le hσ
    have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp only at h; omega
    have hsum_odd : Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) ^ (-(σ + 1))) :=
      hsum_all.comp_injective hinj
    refine ⟨hsum_odd, le_trans ?_ hle_all⟩
    refine Real.tsum_le_of_sum_range_le (fun k => by positivity) fun N => ?_
    have hmap : ∑ k ∈ Finset.range N, ((2 * k + 1 : ℕ) : ℝ) ^ (-(σ + 1)) =
        ∑ n ∈ (Finset.range N).map ⟨fun k => 2 * k, hinj⟩, ((n + 1 : ℕ) : ℝ) ^ (-(σ + 1)) := by
      rw [Finset.sum_map]; rfl
    rw [hmap]
    exact hsum_all.sum_le_tsum _ (fun n _ => by positivity)
  refine ⟨?_, ?_⟩
  · intro w₀ hw₀
    have hw₀_pos : 0 < w₀.re := hw₀
    let σ : ℝ := w₀.re / 2
    have hσ : 0 < σ := by simp only [σ]; linarith
    let U : Set ℂ := Metric.ball w₀ σ
    have hU_open : IsOpen U := Metric.isOpen_ball
    obtain ⟨hsum_odd, _⟩ := hodd_sum hσ
    have hdiff : DifferentiableOn ℂ dirichletEta U := by
      refine differentiableOn_tsum_of_summable_norm (hsum_odd.mul_left (‖w₀‖ + σ))
        (fun k w _ => ?_) hU_open fun k w hw => ?_
      · have h1 : Differentiable ℂ (fun z : ℂ => ((2 * k + 1 : ℕ) : ℂ) ^ (-z)) := by
          have heq : (fun z : ℂ => ((2 * k + 1 : ℕ) : ℂ) ^ (-z)) =
              fun z : ℂ => (((2 * k + 1 : ℕ) : ℂ) ^ z)⁻¹ := funext fun z => Complex.cpow_neg _ _
          rw [heq]; exact differentiable_nat_cpow_neg (by omega : 0 < 2 * k + 1)
        have h2 : Differentiable ℂ (fun z : ℂ => ((2 * k + 2 : ℕ) : ℂ) ^ (-z)) := by
          have heq : (fun z : ℂ => ((2 * k + 2 : ℕ) : ℂ) ^ (-z)) =
              fun z : ℂ => (((2 * k + 2 : ℕ) : ℂ) ^ z)⁻¹ := funext fun z => Complex.cpow_neg _ _
          rw [heq]; exact differentiable_nat_cpow_neg (by omega : 0 < 2 * k + 2)
        exact (h1.sub h2).differentiableAt.differentiableWithinAt
      · have hdist : ‖w - w₀‖ < σ := by simpa [U, Metric.mem_ball, dist_eq_norm] using hw
        have hw_re : σ ≤ w.re := by
          have h1 : w₀.re - w.re ≤ ‖w - w₀‖ := by
            have := Complex.re_le_norm (w₀ - w)
            rw [norm_sub_rev] at this
            simpa using this
          simp only [σ] at h1 hdist ⊢; linarith
        have hw_norm : ‖w‖ ≤ ‖w₀‖ + σ := by
          have := norm_add_le (w - w₀) w₀
          rw [sub_add_cancel] at this; linarith
        calc ‖((2 * k + 1 : ℕ) : ℂ) ^ (-w) - ((2 * k + 2 : ℕ) : ℂ) ^ (-w)‖
            ≤ ‖w‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(w.re + 1)) :=
              dirichletEta_term_norm_le k (lt_of_lt_of_le hσ hw_re)
          _ ≤ (‖w₀‖ + σ) * ((2 * k + 1 : ℕ) : ℝ) ^ (-(σ + 1)) := by
              refine mul_le_mul hw_norm ?_ (by positivity) (by positivity)
              rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]
              exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
                (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * k + 1))
                  (by linarith))
    exact (hdiff.analyticOnNhd hU_open) w₀ (Metric.mem_ball_self hσ)
  · intro σ hσ w hw
    obtain ⟨hsum_odd, hle_odd⟩ := hodd_sum hσ
    have hterm_le : ∀ k : ℕ, ‖((2 * k + 1 : ℕ) : ℂ) ^ (-w) - ((2 * k + 2 : ℕ) : ℂ) ^ (-w)‖ ≤
        ‖w‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(σ + 1)) := by
      intro k
      calc ‖((2 * k + 1 : ℕ) : ℂ) ^ (-w) - ((2 * k + 2 : ℕ) : ℂ) ^ (-w)‖
          ≤ ‖w‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(w.re + 1)) :=
            dirichletEta_term_norm_le k (lt_of_lt_of_le hσ hw)
        _ ≤ ‖w‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(σ + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
            rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
              (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * k + 1))
                (by linarith))
    have hsum_w : Summable (fun k : ℕ =>
        ‖((2 * k + 1 : ℕ) : ℂ) ^ (-w) - ((2 * k + 2 : ℕ) : ℂ) ^ (-w)‖) :=
      (hsum_odd.mul_left ‖w‖).of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
    calc ‖dirichletEta w‖
        ≤ ∑' k : ℕ, ‖((2 * k + 1 : ℕ) : ℂ) ^ (-w) - ((2 * k + 2 : ℕ) : ℂ) ^ (-w)‖ :=
          norm_tsum_le_tsum_norm hsum_w
      _ ≤ ∑' k : ℕ, ‖w‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(σ + 1)) :=
          Summable.tsum_le_tsum hterm_le hsum_w (hsum_odd.mul_left ‖w‖)
      _ = ‖w‖ * ∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ) ^ (-(σ + 1)) := tsum_mul_left
      _ ≤ ‖w‖ * (1 + 1 / σ) := mul_le_mul_of_nonneg_left hle_odd (norm_nonneg w)

lemma dirichletEta_eq_mul_riemannZeta {w : ℂ} (hw : 0 < w.re) (hw1 : w ≠ 1) :
    dirichletEta w = (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w := by
  have heq_gt1 : ∀ s : ℂ, 1 < s.re → dirichletEta s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
    intro s hs
    have hsum_all : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
      have h1 : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) := Complex.summable_one_div_nat_cpow.mpr hs
      refine (h1.comp_injective Nat.succ_injective).congr fun n => ?_
      simp [Complex.cpow_neg]
    have hzeta : riemannZeta s = ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
      refine tsum_congr fun n => ?_
      simp [Complex.cpow_neg]
    have hsum_even : Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) :=
      hsum_all.comp_injective
        (show Function.Injective (fun k : ℕ => 2 * k) from fun a b h => by dsimp only at h; omega)
    have hsum_odd : Summable (fun k : ℕ => ((2 * k + 1 + 1 : ℕ) : ℂ) ^ (-s)) :=
      hsum_all.comp_injective
        (show Function.Injective (fun k : ℕ => 2 * k + 1) from fun a b h => by dsimp only at h; omega)
    have hsplit : (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) +
        (∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) = riemannZeta s := by
      rw [hzeta]
      exact tsum_even_add_odd (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) hsum_even hsum_odd
    have hodd_eq : (∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) = (2 : ℂ) ^ (-s) * riemannZeta s := by
      rw [hzeta, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      have hmul_nat : ((2 * k + 2 : ℕ) : ℂ) = (((2 : ℝ) : ℂ) * (((k + 1 : ℕ) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hmul_nat, Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg (k + 1))]
      simp only [Complex.ofReal_ofNat, Complex.ofReal_natCast]
    have heta_eq : dirichletEta s = (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) -
        (∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) :=
      Summable.tsum_sub hsum_even hsum_odd
    have h2pow : (2 : ℂ) ^ (1 - s) = (2 : ℂ) * (2 : ℂ) ^ (-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]
    have heven_eq : (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) =
        riemannZeta s - (2 : ℂ) ^ (-s) * riemannZeta s := by
      rw [← hodd_eq]; exact eq_sub_of_add_eq hsplit
    rw [heta_eq, heven_eq, hodd_eq, h2pow]
    ring
  let U : Set ℂ := {s : ℂ | 0 < s.re}
  let V : Set ℂ := {s : ℂ | 1 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsConnected U := isConnected_re_gt 0
  have hV_open : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hVU : V ⊆ U := fun s hs => by
    change 0 < s.re
    have : 1 < s.re := hs
    linarith
  have hVne : V.Nonempty := ⟨(2 : ℂ), by change 1 < (2 : ℂ).re; norm_num⟩
  have hM1 : MeromorphicOn dirichletEta U := dirichletEta_analytic_and_bound.1.meromorphicOn
  have hM2 : MeromorphicOn (fun s : ℂ => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) U := by
    intro s _
    have h1 : Differentiable ℂ (fun z : ℂ => (1 : ℂ) - (2 : ℂ) ^ (1 - z)) := by
      refine (differentiable_const _).sub ?_
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      have : (fun z : ℂ => (2 : ℂ) ^ (1 - z)) = fun z : ℂ => Complex.exp (Complex.log (2 : ℂ) * (1 - z)) := by
        funext z; exact Complex.cpow_def_of_ne_zero h2ne _
      rw [this]
      exact ((differentiable_const _).mul ((differentiable_const _).sub differentiable_id)).cexp
    have h2 : MeromorphicAt riemannZeta s := by
      have := (meromorphicAt_and_order_riemannZeta_mul (d := 1) le_rfl s).1
      simpa using this
    exact ((h1.differentiableOn.analyticOnNhd isOpen_univ) s trivial).meromorphicAt.mul h2
  have hev := meromorphicOn_eventuallyEq_nhdsNE_of_eqOn_open hU_open hU_conn hV_open hVU hVne
    hM1 hM2 heq_gt1 w hw
  have hc1 : ContinuousAt dirichletEta w := (dirichletEta_analytic_and_bound.1 w hw).continuousAt
  have hc2 : ContinuousAt (fun s : ℂ => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) w := by
    have h1 : ContinuousAt (fun s : ℂ => (1 : ℂ) - (2 : ℂ) ^ (1 - s)) w := by
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      have : (fun s : ℂ => (1 : ℂ) - (2 : ℂ) ^ (1 - s)) =
          fun s : ℂ => (1 : ℂ) - Complex.exp (Complex.log (2 : ℂ) * (1 - s)) :=
        funext fun s => by rw [Complex.cpow_def_of_ne_zero h2ne]
      rw [this]
      exact continuousAt_const.sub
        (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)))
    exact h1.mul (differentiableAt_riemannZeta hw1).continuousAt
  exact tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds)
    ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)

lemma dirichletEta_norm_ge_at_three (y : ℝ) :
    (3 / 8 : ℝ) ≤ ‖dirichletEta ((3 : ℂ) + (y : ℂ) * Complex.I)‖ := by
  let c : ℂ := (3 : ℂ) + (y : ℂ) * Complex.I
  have hc_re : c.re = 3 := by simp [c]
  have hc_gt1 : 1 < c.re := by linarith
  have hc_ne1 : c ≠ 1 := fun h => by have := congr_arg Complex.re h; simp [c] at this
  rw [dirichletEta_eq_mul_riemannZeta (by linarith) hc_ne1, norm_mul]
  have hfac1 : (3 / 4 : ℝ) ≤ ‖(1 : ℂ) - (2 : ℂ) ^ (1 - c)‖ := by
    have hnorm2 : ‖(2 : ℂ) ^ (1 - c)‖ = 1 / 4 := by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, norm_nat_cpow_eq (n := 2) (by norm_num)]
      have hre : (1 - c).re = -2 := by simp [c]; ring
      rw [hre, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    have htri := norm_sub_norm_le (1 : ℂ) ((2 : ℂ) ^ (1 - c))
    rw [norm_one, hnorm2] at htri; linarith
  have hfac2 : (1 / 2 : ℝ) ≤ ‖riemannZeta c‖ := by
    have hsum_all : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ c) := by
      have h1 : Summable (fun n : ℕ => 1 / (n : ℂ) ^ c) := Complex.summable_one_div_nat_cpow.mpr hc_gt1
      exact h1.comp_injective Nat.succ_injective
    have hzeta_split : riemannZeta c = 1 + ∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℂ) ^ c := by
      have hcast : (∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ c) = ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℂ) ^ c :=
        tsum_congr fun n => by push_cast; rfl
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hc_gt1, hcast, hsum_all.tsum_eq_zero_add]
      simp only [zero_add, Nat.cast_one, Complex.one_cpow, div_one]
    have hsum_tail : Summable (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℂ) ^ c) :=
      hsum_all.comp_injective Nat.succ_injective
    have htail_norm : ‖∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℂ) ^ c‖ ≤ 1 / 2 := by
      have hreal_sum : Summable (fun n : ℕ => 1 / (((n + 2 : ℕ) : ℝ) ^ (3 : ℕ))) := by
        have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (3 : ℝ))⁻¹) :=
          Real.summable_nat_rpow_inv.mpr (by norm_num)
        refine (h1.comp_injective (fun a b h => by dsimp only at h; omega : Function.Injective (fun n : ℕ => n + 2))).congr fun n => ?_
        simp
      have hterm_norm : ∀ n : ℕ, ‖1 / ((n + 2 : ℕ) : ℂ) ^ c‖ = 1 / (((n + 2 : ℕ) : ℝ) ^ (3 : ℕ)) := by
        intro n
        rw [norm_div, norm_one, norm_nat_cpow_eq (by omega : 0 < n + 2), hc_re,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have htsum_le : (∑' n : ℕ, 1 / (((n + 2 : ℕ) : ℝ) ^ (3 : ℕ))) ≤ 1 / 2 := by
        refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) fun M => ?_
        have hstep : ∀ n : ℕ, 1 / (((n + 2 : ℕ) : ℝ) ^ (3 : ℕ)) ≤
            (1 / 2 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) := by
          intro n
          have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
          have hsub : 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) =
              1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
            field_simp [h1.ne', h2.ne']
            push_cast; ring
          rw [hsub, one_div_mul_one_div]
          rw [one_div_le_one_div (by positivity) (by positivity)]
          have hpoly : (((n : ℝ) + 2) ^ 3) - 2 * (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
              ((n : ℝ) + 2) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 2) := by ring
          have hnn_n : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have hpos_prod : 0 ≤ ((n : ℝ) + 2) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 2) := by positivity
          push_cast; linarith
        calc ∑ n ∈ Finset.range M, 1 / (((n + 2 : ℕ) : ℝ) ^ (3 : ℕ))
            ≤ ∑ n ∈ Finset.range M, (1 / 2 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun n _ => hstep n
          _ = (1 / 2 : ℝ) * ∑ n ∈ Finset.range M, (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) :=
              (Finset.mul_sum _ _ _).symm
          _ = (1 / 2 : ℝ) * (1 / ((0 + 1 : ℕ) : ℝ) - 1 / ((M + 1 : ℕ) : ℝ)) := by
              congr 1
              exact Finset.sum_range_sub' (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) M
          _ ≤ 1 / 2 := by
              have hnn : 0 ≤ 1 / (((M : ℝ) + 1)) := by positivity
              simp only [Nat.cast_add, Nat.cast_one, zero_add, div_one]
              linarith
      calc ‖∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℂ) ^ c‖
          ≤ ∑' n : ℕ, ‖1 / ((n + 2 : ℕ) : ℂ) ^ c‖ := norm_tsum_le_tsum_norm hsum_tail.norm
        _ = ∑' n : ℕ, 1 / (((n + 2 : ℕ) : ℝ) ^ (3 : ℕ)) := tsum_congr hterm_norm
        _ ≤ 1 / 2 := htsum_le
    rw [hzeta_split]
    have htri := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℂ) ^ c))
    rw [sub_neg_eq_add, norm_one, norm_neg] at htri
    linarith
  nlinarith

lemma card_dirichletEta_zeros_ball_le (y : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (Z : Finset ℂ)
    (hZ_mem : ∀ z ∈ Z, z ∈ Metric.closedBall ((3 : ℂ) + (y : ℂ) * Complex.I) (3 - δ / 2))
    (hZ_zero : ∀ z ∈ Z, dirichletEta z = 0) :
    (Z.card : ℝ) ≤ 168 * (|y| + 6) / δ ^ 2 := by
  let c : ℂ := (3 : ℂ) + (y : ℂ) * Complex.I
  let r : ℝ := 3 - δ / 2
  let R : ℝ := 3 - δ / 4
  let M : ℝ := (|y| + 6) * (5 / δ)
  have hr_pos : 0 < r := by simp only [r]; linarith
  have hR_pos : 0 < R := by simp only [R]; linarith
  have hrR : r < R := by simp only [r, R]; linarith
  have hball_re : ∀ z ∈ Metric.closedBall c R, δ / 4 ≤ z.re := by
    intro z hz
    have hdist : ‖z - c‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have h1 : c.re - z.re ≤ ‖z - c‖ := by
      have := Complex.re_le_norm (c - z)
      rw [norm_sub_rev] at this
      simpa using this
    have hcre : c.re = 3 := by simp [c]
    simp only [R] at hdist; linarith
  have hball_an : AnalyticOnNhd ℂ dirichletEta (Metric.closedBall c |R|) := by
    rw [abs_of_pos hR_pos]
    exact dirichletEta_analytic_and_bound.1.mono fun z hz => lt_of_lt_of_le (by linarith) (hball_re z hz)
  have hc_ge := dirichletEta_norm_ge_at_three y
  have hc_ne : dirichletEta c ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hc_ge; linarith
  have hM_ge1 : 1 ≤ M := by
    have h1 : (6 : ℝ) ≤ |y| + 6 := by linarith [abs_nonneg y]
    have h2 : (10 : ℝ) ≤ 5 / δ := by rw [le_div_iff₀ hδ0]; linarith
    simp only [M]; nlinarith
  have hf_bnd : ∀ z ∈ Metric.sphere c |R|, ‖dirichletEta z‖ ≤ M := by
    intro z hz
    rw [abs_of_pos hR_pos] at hz
    have hz_cb : z ∈ Metric.closedBall c R := Metric.sphere_subset_closedBall hz
    have hz_re : δ / 4 ≤ z.re := hball_re z hz_cb
    have hz_norm : ‖z‖ ≤ |y| + 6 := by
      have hdist : ‖z - c‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz_cb
      have hc_norm : ‖c‖ ≤ 3 + |y| := by
        calc ‖(3 : ℂ) + (y : ℂ) * Complex.I‖
            ≤ ‖(3 : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = 3 + |y| := by simp [Complex.norm_real]
      have htri := norm_add_le (z - c) c
      rw [sub_add_cancel] at htri
      simp only [R] at hdist; linarith
    have h1 := dirichletEta_analytic_and_bound.2 (by linarith : 0 < δ / 4) hz_re
    have h2 : 1 + 1 / (δ / 4) ≤ 5 / δ := by
      have hdiv : 1 / (δ / 4) = 4 / δ := by ring
      rw [hdiv]
      have hle : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
      linarith [show (1 / δ : ℝ) + 4 / δ = 5 / δ by ring]
    calc ‖dirichletEta z‖ ≤ ‖z‖ * (1 + 1 / (δ / 4)) := h1
      _ ≤ (|y| + 6) * (5 / δ) := mul_le_mul hz_norm h2 (by positivity) (by linarith [abs_nonneg y])
  have hjensen := hball_an.sum_divisor_le (abs_pos.mpr hr_pos.ne')
    (by rw [abs_of_pos hr_pos, abs_of_pos hR_pos]; exact hrR) hM_ge1 hc_ne hf_bnd
  have hdiv_ge1 : ∀ z ∈ Z, (1 : ℤ) ≤ MeromorphicOn.divisor dirichletEta (Metric.closedBall c |r|) z := by
    intro z hz
    have hz_cb : z ∈ Metric.closedBall c |r| := by rw [abs_of_pos hr_pos]; exact hZ_mem z hz
    have hr_an : AnalyticOnNhd ℂ dirichletEta (Metric.closedBall c |r|) :=
      hball_an.mono (Metric.closedBall_subset_closedBall (by rw [abs_of_pos hr_pos, abs_of_pos hR_pos]; exact hrR.le))
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hr_an hz_cb]
    have hord_ne_top : analyticOrderAt dirichletEta z ≠ ⊤ := by
      intro htop
      rw [analyticOrderAt_eq_top] at htop
      obtain ⟨ε, hε, hball_zero⟩ := Metric.eventually_nhds_iff.mp htop
      let U : Set ℂ := {s : ℂ | 0 < s.re}
      let V : Set ℂ := Metric.ball z ε ∩ U
      have hz_re : 0 < z.re := lt_of_lt_of_le (by linarith)
        (hball_re z (Metric.closedBall_subset_closedBall hrR.le (hZ_mem z hz)))
      have hV_open : IsOpen V := Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
      have hVne : V.Nonempty := ⟨z, Metric.mem_ball_self hε, hz_re⟩
      have hev := meromorphicOn_eventuallyEq_nhdsNE_of_eqOn_open
        (isOpen_lt continuous_const Complex.continuous_re) (isConnected_re_gt 0) hV_open
        Set.inter_subset_right hVne dirichletEta_analytic_and_bound.1.meromorphicOn
        (fun _ _ => analyticAt_const.meromorphicAt) (fun s hs => hball_zero (by simpa [Metric.mem_ball] using hs.1))
        c (by change 0 < c.re; simp [c])
      have hc_cont := (dirichletEta_analytic_and_bound.1 c (by change 0 < c.re; simp [c])).continuousAt
      have hcz : dirichletEta c = 0 := tendsto_nhds_unique
        (hc_cont.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' hev.symm)
      exact hc_ne hcz
    have hord_ne_zero : analyticOrderAt dirichletEta z ≠ 0 := by
      intro h0
      exact ((hr_an z hz_cb).analyticOrderAt_eq_zero.mp h0) (hZ_zero z hz)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hord_ne_top
    have hn_pos : 1 ≤ n := by
      by_contra hlt
      have hn0 : n = 0 := by omega
      subst hn0; exact hord_ne_zero hn.symm
    rw [← hn]
    simp only [ENat.map_natCast, WithTop.untop₀_coe]
    exact_mod_cast hn_pos
  have hr_an : AnalyticOnNhd ℂ dirichletEta (Metric.closedBall c |r|) :=
    hball_an.mono (Metric.closedBall_subset_closedBall (by rw [abs_of_pos hr_pos, abs_of_pos hR_pos]; exact hrR.le))
  have hfin_supp : (MeromorphicOn.divisor dirichletEta (Metric.closedBall c |r|)).support.Finite :=
    (MeromorphicOn.divisor dirichletEta (Metric.closedBall c |r|)).finiteSupport (isCompact_closedBall _ _)
  have hcard_le_int : (Z.card : ℤ) ≤ ∑ᶠ u, MeromorphicOn.divisor dirichletEta (Metric.closedBall c |r|) u := by
    rw [finsum_eq_sum _ hfin_supp]
    have hsub : Z ⊆ Z ∪ hfin_supp.toFinset := Finset.subset_union_left
    calc (Z.card : ℤ) = ∑ _ ∈ Z, (1 : ℤ) := by simp
      _ ≤ ∑ u ∈ Z, MeromorphicOn.divisor dirichletEta (Metric.closedBall c |r|) u :=
          Finset.sum_le_sum hdiv_ge1
      _ ≤ ∑ u ∈ Z ∪ hfin_supp.toFinset, MeromorphicOn.divisor dirichletEta (Metric.closedBall c |r|) u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ =>
            MeromorphicOn.AnalyticOnNhd.divisor_nonneg hr_an u
      _ = ∑ u ∈ hfin_supp.toFinset, MeromorphicOn.divisor dirichletEta (Metric.closedBall c |r|) u := by
          refine (Finset.sum_subset Finset.subset_union_right fun u _ hu => ?_).symm
          rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hu
          exact hu
  have hcard_le_real : (Z.card : ℝ) ≤ Real.log (M / ‖dirichletEta c‖) / Real.log (R / r) :=
    le_trans (by exact_mod_cast hcard_le_int) hjensen
  have hlog_num : Real.log (M / ‖dirichletEta c‖) ≤ 14 * (|y| + 6) / δ := by
    have hpos : 0 < M / ‖dirichletEta c‖ := div_pos (by linarith) (by linarith)
    have h1 : Real.log (M / ‖dirichletEta c‖) ≤ M / ‖dirichletEta c‖ - 1 :=
      Real.log_le_sub_one_of_pos hpos
    have h2 : M / ‖dirichletEta c‖ ≤ M / (3 / 8) :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hc_ge
    have h3 : M / (3 / 8) ≤ 14 * (|y| + 6) / δ := by
      simp only [M]
      have hnn : 0 ≤ (|y| + 6) / δ := by positivity
      calc (|y| + 6) * (5 / δ) / (3 / 8) = (40 / 3) * ((|y| + 6) / δ) := by ring
        _ ≤ 14 * ((|y| + 6) / δ) := by nlinarith
        _ = 14 * (|y| + 6) / δ := by ring
    linarith
  have hlog_den : δ / 12 ≤ Real.log (R / r) := by
    have hpos : 0 < r / R := div_pos hr_pos hR_pos
    have h1 := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div hr_pos.ne' hR_pos.ne', ← neg_sub (Real.log R), ← Real.log_div hR_pos.ne' hr_pos.ne'] at h1
    have h2 : 1 - r / R = (δ / 4) / R := by
      rw [one_sub_div hR_pos.ne']
      congr 1; simp only [r, R]; ring
    have h3 : δ / 12 ≤ (δ / 4) / R := by
      rw [div_le_div_iff₀ (by norm_num) hR_pos]
      simp only [R]; nlinarith
    linarith
  have hlog_den_pos : 0 < Real.log (R / r) := lt_of_lt_of_le (by positivity) hlog_den
  have hlog_num_nonneg : 0 ≤ Real.log (M / ‖dirichletEta c‖) := by
    refine Real.log_nonneg ?_
    rw [one_le_div (by linarith)]
    have hMc : ‖dirichletEta c‖ ≤ M := by
      have hc_le : ‖dirichletEta c‖ ≤ ‖c‖ * (1 + 1 / 3) :=
        dirichletEta_analytic_and_bound.2 (by norm_num : (0 : ℝ) < 3) (by simp [c])
      have hc_norm : ‖c‖ ≤ 3 + |y| := by
        calc ‖(3 : ℂ) + (y : ℂ) * Complex.I‖
            ≤ ‖(3 : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = 3 + |y| := by simp [Complex.norm_real]
      have h5 : (10 : ℝ) ≤ 5 / δ := by rw [le_div_iff₀ hδ0]; linarith
      simp only [M]; nlinarith [abs_nonneg y]
    exact hMc
  calc (Z.card : ℝ) ≤ Real.log (M / ‖dirichletEta c‖) / Real.log (R / r) := hcard_le_real
    _ ≤ (14 * (|y| + 6) / δ) / (δ / 12) := by
        refine div_le_div₀ (by positivity) hlog_num (by positivity) hlog_den
    _ = 168 * (|y| + 6) / δ ^ 2 := by field_simp [hδ0.ne']; ring

lemma card_dirichletEta_zeros_box_le (K : ℕ) (hK : 10 ≤ K) (t : ℝ) (Z : Finset ℂ)
    (hZ_box : ∀ w ∈ Z,
      (1 / ((2 * K - 1 : ℕ) : ℝ)) ≤ w.re ∧ w.re ≤ 1 ∧
      |w.im| ≤ (2 * K : ℝ) * (|t| + 1))
    (hZ_zero : ∀ w ∈ Z, dirichletEta w = 0) :
    (Z.card : ℝ) ≤ 29568 * (|t| + 1) ^ 2 * (K : ℝ) ^ 5 := by
  classical
  let δ : ℝ := 1 / ((2 * K - 1 : ℕ) : ℝ)
  let T : ℝ := (2 * K : ℝ) * (|t| + 1)
  have h2K1_ge : (19 : ℝ) ≤ ((2 * K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 19 ≤ 2 * K - 1)
  have hδ0 : 0 < δ := by simp only [δ]; positivity
  have hδhalf : δ ≤ 1 / 2 := by
    simp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hδinv : δ⁻¹ = ((2 * K - 1 : ℕ) : ℝ) := by simp [δ]
  have hδinv_le : δ⁻¹ ≤ 2 * (K : ℝ) := by
    rw [hδinv]; have : (2 * K - 1 : ℕ) ≤ 2 * K := by omega
    exact_mod_cast this
  let J : ℕ := Nat.ceil (T / δ) + 1
  let idxSet : Finset ℤ := Finset.Icc (-(J : ℤ)) (J : ℤ)
  let piece (j : ℤ) : Finset ℂ :=
    Z.filter (fun w => w ∈ Metric.closedBall ((3 : ℂ) + (((j : ℝ) * δ : ℝ) : ℂ) * Complex.I) (3 - δ / 2))
  have hcov : Z ⊆ idxSet.biUnion piece := by
    intro w hw
    obtain ⟨hre_lo, hre_hi, him_le⟩ := hZ_box w hw
    let j : ℤ := Int.floor (w.im / δ)
    have hj_lo : (j : ℝ) ≤ w.im / δ := Int.floor_le (w.im / δ)
    have hj_hi : w.im / δ < (j : ℝ) + 1 := Int.lt_floor_add_one (w.im / δ)
    have hT_nonneg : 0 ≤ T := by positivity
    have hceil : T / δ ≤ (Nat.ceil (T / δ) : ℝ) := Nat.le_ceil _
    have hj_mem : j ∈ idxSet := by
      rw [Finset.mem_Icc]
      constructor
      · have h1 : -((J : ℤ) : ℝ) < (j : ℝ) + 1 := by
          have h2 : -(T / δ) ≤ w.im / δ := by
            rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_of_abs_le him_le) hδ0.le
          have hJ_eq : ((J : ℤ) : ℝ) = (Nat.ceil (T / δ) : ℝ) + 1 := by simp [J]
          linarith
        have h2 : -(J : ℤ) < j + 1 := by exact_mod_cast h1
        omega
      · have h1 : (j : ℝ) ≤ ((J : ℤ) : ℝ) := by
          have h2 : w.im / δ ≤ T / δ := div_le_div_of_nonneg_right (le_of_abs_le him_le) hδ0.le
          have hJ_eq : ((J : ℤ) : ℝ) = (Nat.ceil (T / δ) : ℝ) + 1 := by simp [J]
          linarith
        exact_mod_cast h1
    refine Finset.mem_biUnion.mpr ⟨j, hj_mem, Finset.mem_filter.mpr ⟨hw, ?_⟩⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have him_diff : |w.im - (j : ℝ) * δ| ≤ δ := by
      have h1 : (j : ℝ) * δ ≤ w.im := (le_div_iff₀ hδ0).mp hj_lo
      have h2 : w.im < ((j : ℝ) + 1) * δ := (div_lt_iff₀ hδ0).mp hj_hi
      rw [abs_le]; constructor <;> linarith
    have hsq : ‖w - ((3 : ℂ) + (((j : ℝ) * δ : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤ (3 - δ / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.sub_im, Complex.add_im, Complex.im_ofNat, zero_add, Complex.mul_im]
      have hre_sq : (w.re - 3) * (w.re - 3) ≤ (3 - δ) ^ 2 := by
        have h1 : 0 ≤ 3 - w.re := by linarith
        have h2 : 3 - w.re ≤ 3 - δ := by linarith
        nlinarith
      have him_sq : (w.im - (j : ℝ) * δ) * (w.im - (j : ℝ) * δ) ≤ δ ^ 2 := by
        have h1 : |w.im - (j : ℝ) * δ| ^ 2 ≤ δ ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) him_diff 2
        rw [sq_abs, sq] at h1
        exact h1
      nlinarith
    have hr_nn : 0 ≤ 3 - δ / 2 := by linarith
    nlinarith [norm_nonneg (w - ((3 : ℂ) + (((j : ℝ) * δ : ℝ) : ℂ) * Complex.I))]
  have hpiece_bnd : ∀ j ∈ idxSet,
      ((piece j).card : ℝ) ≤ 2688 * (|t| + 1) * (K : ℝ) ^ 3 := by
    intro j hj
    have hball := card_dirichletEta_zeros_ball_le ((j : ℝ) * δ) hδ0 hδhalf (piece j)
      (fun w hw => (Finset.mem_filter.mp hw).2)
      (fun w hw => hZ_zero w (Finset.mem_filter.mp hw).1)
    have hK_real : (10 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have ht_ge1 : (1 : ℝ) ≤ |t| + 1 := by linarith [abs_nonneg t]
    have hj_abs : |(j : ℝ)| ≤ (J : ℝ) := by
      rw [Finset.mem_Icc] at hj
      rw [abs_le]
      exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    have hJ_le : (J : ℝ) ≤ T / δ + 2 := by
      have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ T / δ)
      simp only [J, Nat.cast_add, Nat.cast_one]; linarith
    have hy_le : |(j : ℝ) * δ| + 6 ≤ 4 * (K : ℝ) * (|t| + 1) := by
      rw [abs_mul, abs_of_pos hδ0]
      have h1 : |(j : ℝ)| * δ ≤ (T / δ + 2) * δ :=
        mul_le_mul_of_nonneg_right (hj_abs.trans hJ_le) hδ0.le
      have h2 : (T / δ + 2) * δ = T + 2 * δ := by field_simp [hδ0.ne']
      simp only [T] at h2
      nlinarith
    have hinv_sq : (1 / δ ^ 2 : ℝ) ≤ 4 * (K : ℝ) ^ 2 := by
      rw [one_div, ← inv_pow]
      have h1 : (δ⁻¹) ^ 2 ≤ (2 * (K : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hδinv_le 2
      linarith [show (2 * (K : ℝ)) ^ 2 = 4 * (K : ℝ) ^ 2 by ring]
    calc ((piece j).card : ℝ) ≤ 168 * (|(j : ℝ) * δ| + 6) / δ ^ 2 := hball
      _ = 168 * (|(j : ℝ) * δ| + 6) * (1 / δ ^ 2) := by ring
      _ ≤ 168 * (4 * (K : ℝ) * (|t| + 1)) * (4 * (K : ℝ) ^ 2) := by
          refine mul_le_mul (by linarith) hinv_sq (by positivity) (by positivity)
      _ = 2688 * (|t| + 1) * (K : ℝ) ^ 3 := by ring
  have hcard_le : (Z.card : ℝ) ≤ ∑ j ∈ idxSet, ((piece j).card : ℝ) := by
    have h1 : Z.card ≤ ∑ j ∈ idxSet, (piece j).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    exact_mod_cast h1
  have hidx_card : (idxSet.card : ℝ) ≤ 11 * (K : ℝ) ^ 2 * (|t| + 1) := by
    have h1 : idxSet.card = 2 * J + 1 := by
      simp only [idxSet, Int.card_Icc]; omega
    rw [h1]
    have hK_real : (10 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have ht_ge1 : (1 : ℝ) ≤ |t| + 1 := by linarith [abs_nonneg t]
    have hJ_le : (J : ℝ) ≤ T / δ + 2 := by
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ T / δ)
      simp only [J, Nat.cast_add, Nat.cast_one]; linarith
    have hTdiv : T / δ ≤ 4 * (K : ℝ) ^ 2 * (|t| + 1) := by
      rw [div_eq_mul_inv]
      have hT_nn : 0 ≤ T := by positivity
      calc T * δ⁻¹ ≤ T * (2 * (K : ℝ)) := mul_le_mul_of_nonneg_left hδinv_le hT_nn
        _ = 4 * (K : ℝ) ^ 2 * (|t| + 1) := by simp only [T]; ring
    push_cast
    nlinarith
  calc (Z.card : ℝ) ≤ ∑ j ∈ idxSet, ((piece j).card : ℝ) := hcard_le
    _ ≤ ∑ _ ∈ idxSet, (2688 * (|t| + 1) * (K : ℝ) ^ 3) :=
        Finset.sum_le_sum hpiece_bnd
    _ = (idxSet.card : ℝ) * (2688 * (|t| + 1) * (K : ℝ) ^ 3) := by simp
    _ ≤ (11 * (K : ℝ) ^ 2 * (|t| + 1)) * (2688 * (|t| + 1) * (K : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right hidx_card (by positivity)
    _ = 29568 * (|t| + 1) ^ 2 * (K : ℝ) ^ 5 := by ring

lemma chebyshev_primes_exceed_poly {m : ℕ} (hm : 2 ≤ m) (C K₀ : ℕ) :
    ∃ K : ℕ, max K₀ 10 ≤ K ∧
      C * K ^ 6 < ((Finset.Icc (m ^ K) (m ^ (2 * K - 1))).filter Nat.Prime).card := by
  have h16_lt_pow : ∀ j : ℕ, 7 ≤ j → 16 * j < 2 ^ j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ]; omega
  let A : ℕ := 3 * m * (2 + C)
  let j : ℕ := A + K₀ + 10
  let K : ℕ := 8 * j + 1
  have hK_ge : max K₀ 10 ≤ K := by simp only [K, j]; omega
  have hK10 : 10 ≤ K := le_trans (le_max_right _ _) hK_ge
  refine ⟨K, hK_ge, ?_⟩
  by_contra hle
  push Not at hle
  set P_hi : ℕ := ((Finset.Icc (m ^ K) (m ^ (2 * K - 1))).filter Nat.Prime).card
  let n : ℕ := m ^ (2 * K - 1) / 2
  have hm_pow_ge8 : 8 ≤ m ^ (2 * K - 1) := by
    have h1 : 2 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hm 3
    have h2 : m ^ 3 ≤ m ^ (2 * K - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hn_pos : 0 < n := by simp only [n]; omega
  have h2n_le : 2 * n ≤ m ^ (2 * K - 1) := Nat.mul_div_le _ 2
  have hm_le_2n1 : m ^ (2 * K - 1) ≤ 2 * n + 1 := by simp only [n]; omega
  -- Central binomial upper bound via prime factorization
  have hcb_le : Nat.centralBinom n ≤
      (2 * n) ^ (((Finset.range (2 * n + 1)).filter Nat.Prime).card) := by
    rw [← n.prod_pow_factorization_centralBinom]
    have hprod_filt : (∏ p ∈ Finset.range (2 * n + 1), p ^ (Nat.centralBinom n).factorization p) =
        ∏ p ∈ (Finset.range (2 * n + 1)).filter Nat.Prime, p ^ (Nat.centralBinom n).factorization p := by
      refine (Finset.prod_subset (Finset.filter_subset _ _) fun p _ hp => ?_).symm
      have hnp : ¬ p.Prime := fun hpr => hp (Finset.mem_filter.mpr ⟨‹_›, hpr⟩)
      rw [Nat.factorization_eq_zero_of_not_prime _ hnp, pow_zero]
    rw [hprod_filt]
    calc (∏ p ∈ (Finset.range (2 * n + 1)).filter Nat.Prime, p ^ (Nat.centralBinom n).factorization p)
        ≤ ∏ _ ∈ (Finset.range (2 * n + 1)).filter Nat.Prime, (2 * n) := by
          refine Finset.prod_le_prod' fun p _ => ?_
          rw [Nat.centralBinom_eq_two_mul_choose]
          exact Nat.pow_factorization_choose_le (by omega : 0 < 2 * n)
      _ = (2 * n) ^ (((Finset.range (2 * n + 1)).filter Nat.Prime).card) := by simp
  -- Split primes <= 2n into < m^K and in [m^K, m^(2K-1)]
  have hP_tot_le : ((Finset.range (2 * n + 1)).filter Nat.Prime).card ≤ m ^ K + P_hi := by
    have hsub : (Finset.range (2 * n + 1)).filter Nat.Prime ⊆
        Finset.range (m ^ K) ∪ (Finset.Icc (m ^ K) (m ^ (2 * K - 1))).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      rw [Finset.mem_union]
      by_cases hlt : p < m ^ K
      · exact Or.inl (Finset.mem_range.mpr hlt)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp.2⟩)
    calc ((Finset.range (2 * n + 1)).filter Nat.Prime).card
        ≤ (Finset.range (m ^ K) ∪ (Finset.Icc (m ^ K) (m ^ (2 * K - 1))).filter Nat.Prime).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range (m ^ K)).card + P_hi := Finset.card_union_le _ _
      _ = m ^ K + P_hi := by rw [Finset.card_range]
  -- Compare powers of 2
  have h2n_le_pow2 : 2 * n ≤ 2 ^ (2 * m * K) := by
    calc 2 * n ≤ m ^ (2 * K - 1) := h2n_le
      _ ≤ m ^ (2 * K) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ (2 ^ m) ^ (2 * K) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (2 * m * K) := by rw [← pow_mul]; congr 1; ring
  have hpow2_le : 2 ^ (2 * n) ≤ 2 ^ (2 * m * K * (1 + m ^ K + P_hi)) := by
    have h4 : 2 ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
    rw [h4]
    calc 4 ^ n ≤ 2 * n * Nat.centralBinom n :=
          Nat.four_pow_le_two_mul_self_mul_centralBinom n hn_pos
      _ ≤ 2 * n * (2 * n) ^ (((Finset.range (2 * n + 1)).filter Nat.Prime).card) :=
          Nat.mul_le_mul_left _ hcb_le
      _ ≤ 2 * n * (2 * n) ^ (m ^ K + P_hi) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 1 ≤ 2 * n) hP_tot_le)
      _ ≤ 2 ^ (2 * m * K) * (2 ^ (2 * m * K)) ^ (m ^ K + P_hi) :=
          Nat.mul_le_mul h2n_le_pow2 (Nat.pow_le_pow_left h2n_le_pow2 _)
      _ = 2 ^ (2 * m * K * (1 + m ^ K + P_hi)) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
  have h2n_lin : 2 * n ≤ 2 * m * K * (1 + m ^ K + P_hi) :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow2_le
  have hbig_le : m ^ (2 * K - 1) ≤ A * K ^ 7 * m ^ K := by
    have hmK_pos : 1 ≤ m ^ K := Nat.one_le_pow K m (by omega)
    have hK6_pos : 1 ≤ K ^ 6 := Nat.one_le_pow 6 K (by omega)
    have hinner : 1 + m ^ K + P_hi ≤ (2 + C) * K ^ 6 * m ^ K := by
      have h1 : 1 ≤ K ^ 6 * m ^ K := Nat.mul_pos (by omega) (by omega)
      have h2 : m ^ K ≤ K ^ 6 * m ^ K := Nat.le_mul_of_pos_left _ hK6_pos
      have h3 : P_hi ≤ C * K ^ 6 * m ^ K := le_trans hle (Nat.le_mul_of_pos_right _ hmK_pos)
      calc 1 + m ^ K + P_hi ≤ K ^ 6 * m ^ K + K ^ 6 * m ^ K + C * K ^ 6 * m ^ K := by omega
        _ = (2 + C) * K ^ 6 * m ^ K := by ring
    have hstep1 : 2 * m * K * (1 + m ^ K + P_hi) ≤ 2 * m * (2 + C) * K ^ 7 * m ^ K := by
      calc 2 * m * K * (1 + m ^ K + P_hi)
          ≤ 2 * m * K * ((2 + C) * K ^ 6 * m ^ K) := Nat.mul_le_mul_left _ hinner
        _ = 2 * m * (2 + C) * K ^ 7 * m ^ K := by ring
    have hstep2 : 1 ≤ m * (2 + C) * K ^ 7 * m ^ K := by
      have : 1 ≤ K ^ 7 := Nat.one_le_pow 7 K (by omega)
      nlinarith
    calc m ^ (2 * K - 1) ≤ 2 * n + 1 := hm_le_2n1
      _ ≤ 2 * m * K * (1 + m ^ K + P_hi) + 1 := Nat.add_le_add_right h2n_lin 1
      _ ≤ 2 * m * (2 + C) * K ^ 7 * m ^ K + m * (2 + C) * K ^ 7 * m ^ K :=
          Nat.add_le_add hstep1 hstep2
      _ = A * K ^ 7 * m ^ K := by simp only [A]; ring
  have hsplit_m : m ^ (2 * K - 1) = m ^ (K - 1) * m ^ K := by
    rw [← pow_add]; congr 1; omega
  have h2_le_AK7 : 2 ^ (K - 1) ≤ A * K ^ 7 := by
    have hmK_pos : 0 < m ^ K := Nat.pow_pos (by omega)
    have h1 : m ^ (K - 1) * m ^ K ≤ A * K ^ 7 * m ^ K := hsplit_m ▸ hbig_le
    have h2 : m ^ (K - 1) ≤ A * K ^ 7 := Nat.le_of_mul_le_mul_right h1 hmK_pos
    exact le_trans (Nat.pow_le_pow_left hm (K - 1)) h2
  have hAK7_lt : A * K ^ 7 < 2 ^ (K - 1) := by
    have hj_ge7 : 7 ≤ j := by simp only [j]; omega
    have h2j := h16_lt_pow j hj_ge7
    have hA_lt : A < 2 ^ j := by
      have : A < 16 * j := by simp only [j]; omega
      exact lt_trans this h2j
    have hK_lt : K < 2 ^ j := by
      have : K ≤ 16 * j := by simp only [K, j]; omega
      exact lt_of_le_of_lt this h2j
    have hK7_le : K ^ 7 ≤ (2 ^ j) ^ 7 := Nat.pow_le_pow_left hK_lt.le 7
    have hK7_pos : 0 < (2 ^ j) ^ 7 := by positivity
    calc A * K ^ 7 ≤ A * (2 ^ j) ^ 7 := Nat.mul_le_mul_left A hK7_le
      _ < 2 ^ j * (2 ^ j) ^ 7 := Nat.mul_lt_mul_of_pos_right hA_lt hK7_pos
      _ = 2 ^ (8 * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ = 2 ^ (K - 1) := by rw [show 8 * j = K - 1 by simp only [K]; omega]
  omega

lemma natural_boundary_estermann {m : ℕ} (hm : 2 ≤ m) (a : ℕ → ℕ)
    (ha : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors, d * a d = m ^ n) :
    ∀ t : ℝ, ∀ U : Set ℂ, IsOpen U → (t * Complex.I : ℂ) ∈ U →
      ∀ g : ℂ → ℂ, MeromorphicOn g U →
      ¬ Set.EqOn g (estermannMeromorphic m a) (U ∩ {s : ℂ | 0 < s.re}) := by
  classical
  intro t U hU htU g hg heq
  let M := estermannMeromorphic m a
  -- From MeromorphicOn g U, g is analytic on ball (t*I) ε \ {t*I} for some ε ∈ (0, 1]
  have h1 := hg.eventually_analyticAt htU
  rw [Filter.Eventually, mem_nhdsWithin] at h1
  obtain ⟨W, hW_open, htW, hW_sub⟩ := h1
  obtain ⟨ε₁, hε₁, hW_ball⟩ := Metric.isOpen_iff.mp hW_open _ htW
  obtain ⟨ε₂, hε₂, hU_ball⟩ := Metric.isOpen_iff.mp hU _ htU
  let ε : ℝ := min (min ε₁ ε₂) 1
  have hε_pos : 0 < ε := lt_min (lt_min hε₁ hε₂) zero_lt_one
  have hε_le1 : ε ≤ 1 := min_le_right _ _
  have hM_an_on : ∀ z : ℂ, z ∈ Metric.ball (t * Complex.I : ℂ) ε → 0 < z.re →
      AnalyticAt ℂ M z := by
    intro z hz hre
    have hne : z ≠ (t * Complex.I : ℂ) := by
      intro h0; have := congr_arg Complex.re h0; simp at this; linarith
    have hzW : z ∈ W := hW_ball (Metric.mem_ball.mpr
      (lt_of_lt_of_le (Metric.mem_ball.mp hz) ((min_le_left _ _).trans (min_le_left _ _))))
    have hzU : z ∈ U := hU_ball (Metric.mem_ball.mpr
      (lt_of_lt_of_le (Metric.mem_ball.mp hz) ((min_le_left _ _).trans (min_le_right _ _))))
    have hg_an : AnalyticAt ℂ g z := hW_sub ⟨hzW, hzU, hne⟩
    have hopen_int : IsOpen (Metric.ball (t * Complex.I : ℂ) ε ∩ {s : ℂ | 0 < s.re}) :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hMeq : M =ᶠ[𝓝 z] g := by
      filter_upwards [hopen_int.mem_nhds ⟨hz, hre⟩] with s hs
      have hsU : s ∈ U := hU_ball (Metric.mem_ball.mpr
        (lt_of_lt_of_le (Metric.mem_ball.mp hs.1) ((min_le_left _ _).trans (min_le_right _ _))))
      exact (heq ⟨hsU, hs.2⟩).symm
    exact hg_an.congr hMeq.symm
  -- Choose K via Chebyshev exceeding our Jensen zero-count bound
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  let C_nat : ℕ := Nat.ceil (59136 * (|t| + 1) ^ 2) + 1
  let K₀ : ℕ := Nat.ceil (2 / ε) + Nat.ceil (4 * Real.pi / (ε * Real.log (m : ℝ))) + 10
  obtain ⟨K, hK_ge, hCheb⟩ := chebyshev_primes_exceed_poly hm C_nat K₀
  have hK10 : 10 ≤ K := le_trans (le_max_right _ _) hK_ge
  have hK0 : K₀ ≤ K := le_trans (le_max_left _ _) hK_ge
  let N : ℕ := 2 * K - 1
  have hN1 : 1 ≤ N := by simp only [N]; omega
  let P_set : Finset ℕ := (Finset.Icc (m ^ K) (m ^ N)).filter Nat.Prime
  -- Construct z_p for each prime p ∈ P_set
  let zp : ℕ → ℂ := fun p =>
    let kp : ℤ := Int.floor (t * Real.log (p : ℝ) / (2 * Real.pi))
    ((Real.log (m : ℝ) : ℂ) + (((2 * Real.pi * (kp : ℝ)) : ℝ) : ℂ) * Complex.I) /
      (Real.log (p : ℝ) : ℂ)
  have hzp_props : ∀ p ∈ P_set,
      ((p : ℂ) ^ zp p = (m : ℂ)) ∧
      (1 / ((N : ℕ) : ℝ)) ≤ (zp p).re ∧
      (1 / ((N + 1 : ℕ) : ℝ)) < (zp p).re ∧
      (zp p).re ≤ 1 / (K : ℝ) ∧
      |(zp p).im - t| < ε / 2 ∧
      zp p ∈ Metric.ball (t * Complex.I : ℂ) ε := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨hp_lo, hp_hi⟩, hp_prime⟩ := hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
    have hlogp_lo : (K : ℝ) * Real.log (m : ℝ) ≤ Real.log (p : ℝ) := by
      have h1 : Real.log ((m ^ K : ℕ) : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hp_lo)
      simpa [Nat.cast_pow, Real.log_pow] using h1
    have hlogp_hi : Real.log (p : ℝ) ≤ (N : ℝ) * Real.log (m : ℝ) := by
      have h1 : Real.log (p : ℝ) ≤ Real.log ((m ^ N : ℕ) : ℝ) :=
        Real.log_le_log hp_pos (by exact_mod_cast hp_hi)
      simpa [Nat.cast_pow, Real.log_pow] using h1
    let kp : ℤ := Int.floor (t * Real.log (p : ℝ) / (2 * Real.pi))
    have hzp_re : (zp p).re = Real.log (m : ℝ) / Real.log (p : ℝ) := by
      simp only [zp, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    have hzp_im : (zp p).im = 2 * Real.pi * (kp : ℝ) / Real.log (p : ℝ) := by
      simp only [zp, kp, Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    have hcpow : (p : ℂ) ^ zp p = (m : ℂ) := by
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
      rw [Complex.cpow_def_of_ne_zero hp_ne]
      have hlog_eq : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
        rw [show (p : ℂ) = ((p : ℝ) : ℂ) from (Complex.ofReal_natCast p).symm,
          Complex.ofReal_log hp_pos.le]
      rw [hlog_eq]
      have hlogp_cne : (Real.log (p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogp_pos.ne'
      have hmul : (Real.log (p : ℝ) : ℂ) * zp p =
          (Real.log (m : ℝ) : ℂ) + (kp : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [zp, kp]
        rw [mul_div_cancel₀ _ hlogp_cne]
        push_cast; ring
      rw [hmul, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        ← Complex.ofReal_exp, Real.exp_log (by positivity : (0 : ℝ) < (m : ℝ)),
        Complex.ofReal_natCast]
    have hre_lo : 1 / ((N : ℕ) : ℝ) ≤ (zp p).re := by
      rw [hzp_re, div_le_div_iff₀ (by positivity) hlogp_pos, one_mul]
      linarith
    have hre_N1 : 1 / ((N + 1 : ℕ) : ℝ) < (zp p).re := by
      have hlt : 1 / ((N + 1 : ℕ) : ℝ) < 1 / ((N : ℕ) : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        push_cast; linarith
      exact lt_of_lt_of_le hlt hre_lo
    have hre_hi : (zp p).re ≤ 1 / (K : ℝ) := by
      rw [hzp_re, div_le_div_iff₀ hlogp_pos (by positivity), one_mul]
      linarith
    have hre_eps : (zp p).re < ε / 2 := by
      have hK_gt : 2 / ε < (K : ℝ) := by
        have h1 : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (2 / ε) : ℝ) < (K : ℝ) := by
          have : Nat.ceil (2 / ε) < K := by simp only [K₀] at hK0; omega
          exact_mod_cast this
        linarith
      have h1 : 1 / (K : ℝ) < ε / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε_pos).mp hK_gt
        linarith
      exact lt_of_le_of_lt hre_hi h1
    have him_eps : |(zp p).im - t| < ε / 2 := by
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have h1 : (kp : ℝ) ≤ t * Real.log (p : ℝ) / (2 * Real.pi) := Int.floor_le _
      have h2 : t * Real.log (p : ℝ) / (2 * Real.pi) < (kp : ℝ) + 1 := Int.lt_floor_add_one _
      have h3 : (zp p).im ≤ t := by
        rw [hzp_im, div_le_iff₀ hlogp_pos]
        have := (le_div_iff₀ h2pi_pos).mp h1
        linarith
      have h4 : t - (zp p).im < 2 * Real.pi / Real.log (p : ℝ) := by
        rw [hzp_im]
        have := (div_lt_iff₀ h2pi_pos).mp h2
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hlogp_pos]
        linarith
      have hK_gt2 : 4 * Real.pi / (ε * Real.log (m : ℝ)) < (K : ℝ) := by
        have ha1 : 4 * Real.pi / (ε * Real.log (m : ℝ)) ≤
            (Nat.ceil (4 * Real.pi / (ε * Real.log (m : ℝ))) : ℝ) := Nat.le_ceil _
        have ha2 : (Nat.ceil (4 * Real.pi / (ε * Real.log (m : ℝ))) : ℝ) < (K : ℝ) := by
          have : Nat.ceil (4 * Real.pi / (ε * Real.log (m : ℝ))) < K := by simp only [K₀] at hK0; omega
          exact_mod_cast this
        linarith
      have h5 : 2 * Real.pi / Real.log (p : ℝ) < ε / 2 := by
        calc 2 * Real.pi / Real.log (p : ℝ)
            ≤ 2 * Real.pi / ((K : ℝ) * Real.log (m : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hlogp_lo
          _ < ε / 2 := by
              rw [div_lt_iff₀ (by positivity)]
              have := (div_lt_iff₀ (by positivity : 0 < ε * Real.log (m : ℝ))).mp hK_gt2
              linarith
      rw [abs_lt]; constructor <;> linarith
    have hball : zp p ∈ Metric.ball (t * Complex.I : ℂ) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hle := Complex.norm_le_abs_re_add_abs_im (zp p - (t * Complex.I : ℂ))
      have hre_sub : (zp p - (t * Complex.I : ℂ)).re = (zp p).re := by simp
      have him_sub : (zp p - (t * Complex.I : ℂ)).im = (zp p).im - t := by simp
      rw [hre_sub, him_sub, abs_of_pos (lt_of_lt_of_le (by positivity) hre_lo)] at hle
      linarith
    exact ⟨hcpow, hre_lo, hre_N1, hre_hi, him_eps, hball⟩
  -- For every p ∈ P_set, some d ∈ Icc 1 N must have riemannZeta (d * zp p) = 0
  have hhit : ∀ p ∈ P_set, ∃ d ∈ Finset.Icc 1 N, riemannZeta ((d : ℂ) * zp p) = 0 := by
    intro p hp
    obtain ⟨hcpow, hre_lo, hre_N1, _, _, hball⟩ := hzp_props p hp
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hM_an : AnalyticAt ℂ M (zp p) :=
      hM_an_on (zp p) hball (lt_of_lt_of_le (by positivity) hre_lo)
    have hM_ord_nn : (0 : WithTop ℤ) ≤ meromorphicOrderAt M (zp p) :=
      hM_an.meromorphicOrderAt_nonneg
    by_contra hno
    push Not at hno
    have hev_M := (estermannMeromorphic_props hm a ha).2.2 N hN1 (zp p) hre_N1
    rw [meromorphicOrderAt_congr hev_M] at hM_ord_nn
    have hZ_mero : ∀ d ∈ Finset.Icc 1 N,
        MeromorphicAt (fun s : ℂ => (riemannZeta ((d : ℂ) * s)) ^ a d) (zp p) := fun d hd =>
      (meromorphicAt_and_order_riemannZeta_mul (Finset.mem_Icc.mp hd).1 (zp p)).1.pow (a d)
    have hZ_prod_mero := meromorphicAt_finset_prod (Finset.Icc 1 N) hZ_mero
    have htail_mero : MeromorphicAt (estermannTail m N a) (zp p) :=
      (estermannTail_props hm hN1 a ha).1 (zp p) hre_N1
    have htail_ord : meromorphicOrderAt (estermannTail m N a) (zp p) = ((-1 : ℤ) : WithTop ℤ) :=
      (estermannTail_props hm hN1 a ha).2.2 ⟨p, hp_prime⟩ (zp p) hre_N1 hcpow
    have hZ_ord_le : meromorphicOrderAt
        (fun s : ℂ => ∏ d ∈ Finset.Icc 1 N, (riemannZeta ((d : ℂ) * s)) ^ a d) (zp p) ≤ 0 := by
      rw [meromorphicOrderAt_finset_prod (Finset.Icc 1 N) hZ_mero]
      have hterm_le : ∀ d ∈ Finset.Icc 1 N,
          meromorphicOrderAt (fun s : ℂ => (riemannZeta ((d : ℂ) * s)) ^ a d) (zp p) ≤ 0 := by
        intro d hd
        have h1 := (meromorphicAt_and_order_riemannZeta_mul (Finset.mem_Icc.mp hd).1 (zp p)).1
        have h2 := (meromorphicAt_and_order_riemannZeta_mul (Finset.mem_Icc.mp hd).1 (zp p)).2 (hno d hd)
        have hpow_ord : ∀ k : ℕ,
            meromorphicOrderAt (fun s : ℂ => (riemannZeta ((d : ℂ) * s)) ^ k) (zp p) ≤ 0 := by
          intro k
          induction k with
          | zero =>
            have : (fun s : ℂ => (riemannZeta ((d : ℂ) * s)) ^ 0) = fun _ => (1 : ℂ) := by
              funext _; simp
            rw [this, meromorphicOrderAt_const]
            simp
          | succ k ih =>
            have hpow_mero : MeromorphicAt (fun s : ℂ => (riemannZeta ((d : ℂ) * s)) ^ k) (zp p) := h1.pow k
            have : (fun s : ℂ => (riemannZeta ((d : ℂ) * s)) ^ (k + 1)) =
                (fun s : ℂ => (riemannZeta ((d : ℂ) * s)) ^ k) * (fun s : ℂ => riemannZeta ((d : ℂ) * s)) := by
              funext s; exact pow_succ _ k
            rw [this, meromorphicOrderAt_mul hpow_mero h1]
            exact add_nonpos ih h2
        exact hpow_ord (a d)
      have hind : ∀ S : Finset ℕ, (∀ d ∈ S,
          meromorphicOrderAt (fun s : ℂ => (riemannZeta ((d : ℂ) * s)) ^ a d) (zp p) ≤ 0) →
          ∑ d ∈ S, meromorphicOrderAt (fun s : ℂ => (riemannZeta ((d : ℂ) * s)) ^ a d) (zp p) ≤ 0 := by
        intro S hS
        induction S using Finset.induction with
        | empty => simp
        | insert d s hds ih =>
          rw [Finset.sum_insert hds]
          exact add_nonpos (hS d (Finset.mem_insert_self _ _))
            (ih fun x hx => hS x (Finset.mem_insert_of_mem hx))
      exact hind _ hterm_le
    have happ_eq : estermannApprox m N a =
        (fun s : ℂ => ∏ d ∈ Finset.Icc 1 N, (riemannZeta ((d : ℂ) * s)) ^ a d) *
          estermannTail m N a := rfl
    rw [happ_eq, meromorphicOrderAt_mul hZ_prod_mero htail_mero, htail_ord] at hM_ord_nn
    have hneg : meromorphicOrderAt
        (fun s : ℂ => ∏ d ∈ Finset.Icc 1 N, (riemannZeta ((d : ℂ) * s)) ^ a d) (zp p) +
        ((-1 : ℤ) : WithTop ℤ) ≤ ((-1 : ℤ) : WithTop ℤ) := by
      have hadd := add_le_add hZ_ord_le (le_refl ((-1 : ℤ) : WithTop ℤ))
      rwa [zero_add] at hadd
    have hcontra : (0 : WithTop ℤ) ≤ ((-1 : ℤ) : WithTop ℤ) := le_trans hM_ord_nn hneg
    exact absurd hcontra (by decide)
  -- Injectivity of p ↦ zp p on P_set
  have hzp_inj : Set.InjOn zp P_set := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    have hre_eq : (zp p₁).re = (zp p₂).re := congr_arg Complex.re heq
    have hre1 : (zp p₁).re = Real.log (m : ℝ) / Real.log (p₁ : ℝ) := by
      simp only [zp, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    have hre2 : (zp p₂).re = Real.log (m : ℝ) / Real.log (p₂ : ℝ) := by
      simp only [zp, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    rw [hre1, hre2] at hre_eq
    have hl1 : 0 < Real.log (p₁ : ℝ) := Real.log_pos (by exact_mod_cast h1.one_lt)
    have hl2 : 0 < Real.log (p₂ : ℝ) := Real.log_pos (by exact_mod_cast h2.one_lt)
    have hlog_eq : Real.log (p₁ : ℝ) = Real.log (p₂ : ℝ) := by
      have hmul := (div_eq_div_iff hl1.ne' hl2.ne').mp hre_eq
      exact (mul_left_cancel₀ hlogm_pos.ne' hmul).symm
    have hreal_eq : (p₁ : ℝ) = (p₂ : ℝ) :=
      Real.log_injOn_pos (Set.mem_Ioi.mpr (Nat.cast_pos.mpr h1.pos))
        (Set.mem_Ioi.mpr (Nat.cast_pos.mpr h2.pos)) hlog_eq
    exact_mod_cast hreal_eq
  -- Count primes via Jensen bound on each d ∈ Icc 1 N
  let P_d (d : ℕ) : Finset ℕ := P_set.filter (fun p => riemannZeta ((d : ℂ) * zp p) = 0)
  have hcov_P : P_set ⊆ (Finset.Icc 1 N).biUnion P_d := by
    intro p hp
    obtain ⟨d, hd, hz⟩ := hhit p hp
    exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨hp, hz⟩⟩
  have hPd_le : ∀ d ∈ Finset.Icc 1 N,
      ((P_d d).card : ℝ) ≤ 29568 * (|t| + 1) ^ 2 * (K : ℝ) ^ 5 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let Z_d : Finset ℂ := (P_d d).image (fun p => (d : ℂ) * zp p)
    have hcard_eq : (P_d d).card = Z_d.card := by
      refine (Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ h => ?_).symm
      exact hzp_inj (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1 (mul_left_cancel₀ hd_ne h)
    rw [hcard_eq]
    refine card_dirichletEta_zeros_box_le K hK10 t Z_d (fun w hw => ?_) (fun w hw => ?_)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hp_mem, hzeta0⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hre_lo, _, _, him_eps, _⟩ := hzp_props p hp_mem
      have hw_re : ((d : ℂ) * zp p).re = (d : ℝ) * (zp p).re := by simp
      have hw_im : ((d : ℂ) * zp p).im = (d : ℝ) * (zp p).im := by simp
      have hw_re_lt1 : ((d : ℂ) * zp p).re < 1 := by
        by_contra hge; push Not at hge
        exact riemannZeta_ne_zero_of_one_le_re hge hzeta0
      refine ⟨?_, hw_re_lt1.le, ?_⟩
      · rw [hw_re]
        have hd_r : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
        have hpos : (0 : ℝ) < 1 / ((2 * K - 1 : ℕ) : ℝ) := by positivity
        have hre_lo' : 1 / ((2 * K - 1 : ℕ) : ℝ) ≤ (zp p).re := hre_lo
        nlinarith
      · rw [hw_im, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
        have him_abs : |(zp p).im| ≤ |t| + 1 := by
          have := abs_sub_abs_le_abs_sub (zp p).im t; linarith
        have hd_le : (d : ℝ) ≤ (2 * K : ℝ) := by
          have : d ≤ 2 * K := by simp only [N] at hdN; omega
          exact_mod_cast this
        exact mul_le_mul hd_le him_abs (abs_nonneg _) (by positivity)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hp_mem, hzeta0⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hre_lo, _, _, _, _⟩ := hzp_props p hp_mem
      have hw_re_pos : 0 < ((d : ℂ) * zp p).re := by
        simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        have hzp_pos : 0 < (zp p).re := lt_of_lt_of_le (by positivity) hre_lo
        positivity
      have hw_ne1 : (d : ℂ) * zp p ≠ 1 := by
        intro h1
        have : 1 ≤ ((d : ℂ) * zp p).re := by rw [h1]; simp
        exact riemannZeta_ne_zero_of_one_le_re this hzeta0
      rw [dirichletEta_eq_mul_riemannZeta hw_re_pos hw_ne1, hzeta0, mul_zero]
  have hP_upper : (P_set.card : ℝ) ≤ (C_nat : ℝ) * (K : ℝ) ^ 6 := by
    have h1 : (P_set.card : ℝ) ≤ ∑ d ∈ Finset.Icc 1 N, ((P_d d).card : ℝ) := by
      have : P_set.card ≤ ∑ d ∈ Finset.Icc 1 N, (P_d d).card :=
        (Finset.card_le_card hcov_P).trans Finset.card_biUnion_le
      exact_mod_cast this
    have hN_card : ((Finset.Icc 1 N).card : ℝ) ≤ 2 * (K : ℝ) := by
      have : (Finset.Icc 1 N).card ≤ 2 * K := by simp only [Nat.card_Icc, N]; omega
      exact_mod_cast this
    have hC_ge : 59136 * (|t| + 1) ^ 2 ≤ (C_nat : ℝ) := by
      have := Nat.le_ceil (59136 * (|t| + 1) ^ 2)
      simp only [C_nat, Nat.cast_add, Nat.cast_one]; linarith
    calc (P_set.card : ℝ) ≤ ∑ d ∈ Finset.Icc 1 N, ((P_d d).card : ℝ) := h1
      _ ≤ ∑ _ ∈ Finset.Icc 1 N, (29568 * (|t| + 1) ^ 2 * (K : ℝ) ^ 5) :=
          Finset.sum_le_sum hPd_le
      _ = ((Finset.Icc 1 N).card : ℝ) * (29568 * (|t| + 1) ^ 2 * (K : ℝ) ^ 5) := by simp
      _ ≤ (2 * (K : ℝ)) * (29568 * (|t| + 1) ^ 2 * (K : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_right hN_card (by positivity)
      _ = (59136 * (|t| + 1) ^ 2) * (K : ℝ) ^ 6 := by ring
      _ ≤ (C_nat : ℝ) * (K : ℝ) ^ 6 := mul_le_mul_of_nonneg_right hC_ge (by positivity)
  have hP_upper_nat : P_set.card ≤ C_nat * K ^ 6 := by exact_mod_cast hP_upper
  exact absurd hP_upper_nat (not_le.mpr hCheb)

end OMA.P_mo_377078

theorem OMA.solution : type_of% @OMA.S_mo_377078.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K L _ _ _ _ _ _ P
    exact ⟨OMA.P_mo_377078.exists_isFrobeniusAt K L P,
      fun hunr Q₁ Q₂ σ₁ σ₂ h₁ h₂ => OMA.P_mo_377078.isConj_of_isFrobeniusAt K L hunr h₁ h₂⟩
  · intro K L _ _ _ _ _ _ ρ
    exact OMA.P_mo_377078.dim_one_coincidence K L ρ
  · intro K L _ _ _ _ _ _ m ρ
    exact OMA.P_mo_377078.meromorphic_comparison_half_plane K L m ρ
  · intro m hm
    refine ⟨OMA.P_mo_377078.explicit_pole_trivialRep hm, ?_⟩
    obtain ⟨a, ha⟩ := OMA.P_mo_377078.exists_necklace_exponents m
    obtain ⟨hM_mero, hM_eq, _⟩ := OMA.P_mo_377078.estermannMeromorphic_props hm a ha
    exact ⟨OMA.P_mo_377078.estermannMeromorphic m a, hM_mero, hM_eq,
      OMA.P_mo_377078.natural_boundary_estermann hm a ha⟩
