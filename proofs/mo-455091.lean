import OMAStatements.S_mo_455091

/-!
# Proof of mo-455091: When is the Albanese map an embedding

We prove both parts of `OMA.S_mo_455091.main`:
1. Any nontrivial finitely generated module over a commutative ring admits a nonzero linear map
   into a residue field `B ⧸ m`.
2. For a locally of finite type `K`-scheme `X` and a `K`-morphism `f : X ⟶ Y`, injectivity on
   `Spec (DualNumber (AlgebraicClosure K))`-points forces `FormallyUnramified f.left` (via
   finite Kähler differentials, a simple quotient `B ⧸ m`, and Zariski's Nullstellensatz) and
   `Surjective (pullback.diagonal f.left)` (via openness of the diagonal and closed points of
   the Jacobson space `pullback f.left f.left`), hence `Mono f.left`.
3. Combining this with the universal property of an Albanese morphism `α : S ⟶ A.carrier` and
   Zariski's Main Theorem (`IsClosedImmersion.iff_isProper_and_mono`) yields both the closed
   immersion criterion (for proper `S`) and the locally closed immersion criterion (for general
   locally of finite type `S`).
-/

namespace OMA.P_mo_455091

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_455091

universe u

/-- Every nontrivial finitely generated module over a commutative ring admits a nonzero linear
map into the residue field at some maximal ideal. -/
private lemma exists_nonzero_linearMap_to_field {B : Type u} [CommRing B]
    {M : Type u} [AddCommGroup M] [Module B M] [Module.Finite B M] [Nontrivial M] :
    ∃ (m : Ideal B) (_ : m.IsMaximal) (φ : M →ₗ[B] (B ⧸ m)), φ ≠ 0 := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := B) (M := M)
  have hbot : (⊥ : Submodule B M) ≠ ⊤ := by
    intro h
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M
    have hx : x = 0 := (Submodule.mem_bot B).mp (h ▸ Submodule.mem_top)
    have hy : y = 0 := (Submodule.mem_bot B).mp (h ▸ Submodule.mem_top)
    exact hxy (hx.trans hy.symm)
  obtain ⟨N, _, hNmax⟩ := zorn_le_nonempty₀ { N : Submodule B M | N ≠ ⊤ } (by
    intro c hc hchain y hy
    have hne : c.Nonempty := ⟨y, hy⟩
    refine ⟨sSup c, ?_, fun N hNc => le_sSup hNc⟩
    intro htop
    have hdir : DirectedOn (· ≤ ·) c := hchain.directedOn
    have hmem : ∀ x ∈ s, ∃ N ∈ c, x ∈ N := fun x _ =>
      (Submodule.mem_sSup_of_directed hne hdir).mp (htop ▸ Submodule.mem_top)
    have hex : ∃ N ∈ c, (s : Set M) ⊆ N := by
      classical
      clear hs
      induction s using Finset.induction_on with
      | empty =>
        obtain ⟨N₀, hN₀⟩ := hne
        exact ⟨N₀, hN₀, by simp⟩
      | @insert a t hat ih =>
        obtain ⟨N₁, hN₁, hsub₁⟩ := ih (fun x hx => hmem x (Finset.mem_insert_of_mem hx))
        obtain ⟨N₂, hN₂, ha₂⟩ := hmem a (Finset.mem_insert_self a t)
        rcases hchain.total hN₁ hN₂ with h12 | h21
        · refine ⟨N₂, hN₂, ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxt
          · exact ha₂
          · exact h12 (hsub₁ hxt)
        · refine ⟨N₁, hN₁, ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxt
          · exact h21 ha₂
          · exact hsub₁ hxt
    obtain ⟨N, hNc, hsub⟩ := hex
    have hNtop : N = ⊤ := top_le_iff.mp (hs ▸ Submodule.span_le.mpr hsub)
    exact hc hNc hNtop) ⊥ hbot
  have hN : N ≠ ⊤ := hNmax.prop
  have hNne : ∃ x : M, x ∉ N := by
    by_contra h
    push Not at h
    exact hN (eq_top_iff.mpr fun x _ => h x)
  obtain ⟨x, hxN⟩ := hNne
  let Q := M ⧸ N
  let q : Q := Submodule.Quotient.mk x
  have hq : q ≠ 0 := by
    intro h
    exact hxN ((Submodule.Quotient.mk_eq_zero N).mp h)
  have hspan_top : ∀ y : M, y ∉ N →
      (LinearMap.range (LinearMap.toSpanSingleton B Q (Submodule.Quotient.mk y))).comap
        (Submodule.mkQ N) = ⊤ := by
    intro y hyN
    set P := (LinearMap.range (LinearMap.toSpanSingleton B Q (Submodule.Quotient.mk y))).comap
      (Submodule.mkQ N)
    have hNP : N ≤ P := by
      intro z hz
      show Submodule.Quotient.mk z ∈ LinearMap.range _
      rw [(Submodule.Quotient.mk_eq_zero N).mpr hz]
      exact Submodule.zero_mem _
    have hyP : y ∈ P := by
      refine ⟨1, ?_⟩
      simp [LinearMap.toSpanSingleton_apply]
    by_contra hPne
    have hPN := hNmax.le_of_ge hPne hNP
    exact hyN (hPN hyP)
  let ψ : B →ₗ[B] Q := LinearMap.toSpanSingleton B Q q
  have hψ_surj : Function.Surjective ψ := by
    intro y
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N y
    have hm : m ∈ (LinearMap.range ψ).comap (Submodule.mkQ N) := by
      rw [hspan_top x hxN]
      trivial
    exact hm
  let m : Ideal B := LinearMap.ker ψ
  have hm_max : m.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨?_, ?_⟩
    · intro h1
      have : ψ 1 = 0 := LinearMap.mem_ker.mp h1
      simp [ψ, LinearMap.toSpanSingleton_apply] at this
      exact hq this
    · intro J b hmb hbm hbJ
      have hbx : b • x ∉ N := by
        intro hmem
        apply hbm
        show ψ b = 0
        simp only [ψ, LinearMap.toSpanSingleton_apply, q]
        rw [← Submodule.Quotient.mk_smul]
        exact (Submodule.Quotient.mk_eq_zero N).mpr hmem
      have hxP : x ∈ (LinearMap.range (LinearMap.toSpanSingleton B Q
          (Submodule.Quotient.mk (b • x)))).comap (Submodule.mkQ N) := by
        rw [hspan_top (b • x) hbx]
        trivial
      obtain ⟨c, hc⟩ := hxP
      have h1cb : 1 - c * b ∈ m := by
        show ψ (1 - c * b) = 0
        simp only [ψ, LinearMap.toSpanSingleton_apply, sub_smul, one_smul, mul_smul]
        have hc' : c • (b • q) = q := by
          simpa [LinearMap.toSpanSingleton_apply, q, Submodule.Quotient.mk_smul] using hc
        rw [hc', sub_self]
      have hcbJ : c * b ∈ J := J.mul_mem_left c hbJ
      have h1 : (1 - c * b) + c * b ∈ J := J.add_mem (hmb h1cb) hcbJ
      simpa using h1
  let e : (B ⧸ m) ≃ₗ[B] Q := LinearMap.quotKerEquivOfSurjective ψ hψ_surj
  let φ : M →ₗ[B] (B ⧸ m) := e.symm.toLinearMap.comp (Submodule.mkQ N)
  refine ⟨m, hm_max, φ, ?_⟩
  intro hφ
  have h1 : e (φ x) = q := by
    simp [φ, q]
    rfl
  rw [hφ] at h1
  simp at h1
  exact hq h1.symm

/-- If `A → B` is not formally unramified while `K → A → B` makes `B` of finite type over the
field `K`, then there exist two distinct `K`-algebra homomorphisms `B → DualNumber (AlgebraicClosure K)`
that agree on `A`. -/
private lemma exists_distinct_dualNumber_hom_of_not_formallyUnramified
    {K A B : Type u} [Field K] [CommRing A] [CommRing B]
    (fKA : K →+* A) (fAB : A →+* B)
    (hKB : (fAB.comp fKA).FiniteType) (hnu : ¬ fAB.FormallyUnramified) :
    ∃ (ψ₁ ψ₂ : B →+* DualNumber (AlgebraicClosure K)),
      ψ₁ ≠ ψ₂ ∧
      ψ₁.comp fAB = ψ₂.comp fAB ∧
      ψ₁.comp (fAB.comp fKA) = algebraMap K (DualNumber (AlgebraicClosure K)) ∧
      ψ₂.comp (fAB.comp fKA) = algebraMap K (DualNumber (AlgebraicClosure K)) := by
  have hAB : fAB.FiniteType := RingHom.FiniteType.of_comp_finiteType hKB
  let : Algebra A B := fAB.toAlgebra
  have hAB_alg : Algebra.FiniteType A B := RingHom.finiteType_algebraMap.mp hAB
  have : Algebra.EssFiniteType A B := inferInstance
  have : Module.Finite B Ω[B⁄A] := inferInstance
  have hnot_sub : ¬ Subsingleton Ω[B⁄A] := by
    intro hsub
    apply hnu
    rw [← RingHom.algebraMap_toAlgebra fAB, RingHom.formallyUnramified_algebraMap]
    exact ⟨hsub⟩
  have : Nontrivial Ω[B⁄A] := not_subsingleton_iff_nontrivial.mp hnot_sub
  obtain ⟨m, hm, φ, hφ⟩ := exists_nonzero_linearMap_to_field (B := B) (M := Ω[B⁄A])
  let L := B ⧸ m
  let : Field L := Ideal.Quotient.field m
  let π : B →+* L := Ideal.Quotient.mk m
  have hπ_ft : π.FiniteType := RingHom.FiniteType.of_surjective π Ideal.Quotient.mk_surjective
  have hKL_ft : (π.comp (fAB.comp fKA)).FiniteType := hπ_ft.comp hKB
  have hKL_fin : (π.comp (fAB.comp fKA)).Finite :=
    RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr hKL_ft
  let : Algebra K L := (π.comp (fAB.comp fKA)).toAlgebra
  have : Module.Finite K L := RingHom.finite_algebraMap.mp hKL_fin
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let Ω := AlgebraicClosure K
  let ι : L →ₐ[K] Ω := IsAlgClosed.lift
  let p : B →+* Ω := ι.toRingHom.comp π
  have hp_K : p.comp (fAB.comp fKA) = algebraMap K Ω := by
    ext c
    exact ι.commutes c
  let d : B → Ω := fun b => ι (φ (KaehlerDifferential.D A B b))
  have hd_zero : d 0 = 0 := by simp [d]
  have hd_one : d 1 = 0 := by simp [d]
  have hd_add : ∀ x y : B, d (x + y) = d x + d y := by
    intro x y
    simp [d]
  have hd_mul : ∀ x y : B, d (x * y) = p x * d y + p y * d x := by
    intro x y
    change ι (φ (KaehlerDifferential.D A B (x * y))) = _
    rw [Derivation.leibniz, map_add, map_smul, map_smul]
    change ι (π x * φ (KaehlerDifferential.D A B y) + π y * φ (KaehlerDifferential.D A B x)) = _
    simp [d, p]
  have hd_A : ∀ a : A, d (fAB a) = 0 := by
    intro a
    change ι (φ (KaehlerDifferential.D A B (algebraMap A B a))) = 0
    simp
  have hd_ne : ∃ b : B, d b ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hφ
    ext b
    exact RingHom.injective ι.toRingHom (by simpa [d] using hall b)
  let ψ₁ : B →+* DualNumber Ω := (TrivSqZeroExt.inlHom Ω Ω).comp p
  let ψ₂ : B →+* DualNumber Ω :=
    { toFun := fun b => TrivSqZeroExt.inl (p b) + TrivSqZeroExt.inr (d b)
      map_one' := by
        ext
        · simp [p]
        · simp [hd_one]
      map_mul' := fun x y => by
        ext
        · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
            TrivSqZeroExt.fst_mul, map_mul, add_zero]
        · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, hd_mul, add_zero, zero_add]
          ring
      map_zero' := by
        ext
        · simp [p]
        · simp [hd_zero]
      map_add' := fun x y => by
        ext
        · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
            map_add, add_zero]
        · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            hd_add, zero_add] }
  refine ⟨ψ₁, ψ₂, ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hd_ne
    intro h
    have h' := congrArg (fun f : B →+* DualNumber Ω => TrivSqZeroExt.snd (f b)) h
    simp [ψ₁, ψ₂] at h'
    exact hb h'.symm
  · ext a
    · simp [ψ₁, ψ₂]
    · simp [ψ₁, ψ₂, hd_A a]
  · change ((TrivSqZeroExt.inlHom Ω Ω).comp p).comp (fAB.comp fKA) =
      (TrivSqZeroExt.inlHom Ω Ω).comp (algebraMap K Ω)
    rw [RingHom.comp_assoc, hp_K]
  · ext c
    · change p (fAB (fKA c)) + 0 = algebraMap K Ω c
      rw [add_zero]
      exact RingHom.congr_fun hp_K c
    · change 0 + d (fAB (fKA c)) = 0
      rw [zero_add, hd_A (fKA c)]

private lemma appLE_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens) (e₁ : V ≤ f ⁻¹ᵁ U) (e₂ : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V e₁ = g.appLE U V e₂ := by
  subst h
  rfl

/-- Injectivity on `Spec (DualNumber (AlgebraicClosure K))`-points implies `FormallyUnramified`
for any `K`-morphism from a locally of finite type `K`-scheme. -/
private lemma formallyUnramified_of_injective_geometricDualPoints
    {K : Type u} [Field K] {X Y : Over (Spec (CommRingCat.of K))} [LocallyOfFiniteType X.hom]
    (f : X ⟶ Y)
    (hinj : ∀ x₁ x₂ : geometricDualNumberScheme K ⟶ X, x₁ ≫ f = x₂ ≫ f → x₁ = x₂) :
    FormallyUnramified f.left := by
  rw [formallyUnramified_iff]
  intro U hU V hV e
  by_contra hnu
  let eTopU : U ≤ Y.hom ⁻¹ᵁ ⊤ := fun _ _ => trivial
  let eTopV : V ≤ X.hom ⁻¹ᵁ ⊤ := fun _ _ => trivial
  let fKA_cat : CommRingCat.of K ⟶ Γ(Y.left, U) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ Y.hom.appLE ⊤ U eTopU
  let fAB_cat : Γ(Y.left, U) ⟶ Γ(X.left, V) := f.left.appLE U V e
  have hcomp_cat : fKA_cat ≫ fAB_cat =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ X.hom.appLE ⊤ V eTopV := by
    dsimp [fKA_cat, fAB_cat]
    rw [Category.assoc, Scheme.Hom.appLE_comp_appLE]
    congr 1
    exact appLE_congr f.w ⊤ V (by rw [f.w]; exact eTopV) eTopV
  have hKB : (fAB_cat.hom.comp fKA_cat.hom).FiniteType := by
    change (fKA_cat ≫ fAB_cat).hom.FiniteType
    rw [hcomp_cat, CommRingCat.hom_comp]
    have hft1 : (X.hom.appLE ⊤ V eTopV).hom.FiniteType :=
      X.hom.finiteType_appLE (isAffineOpen_top _) hV eTopV
    have hft2 : ((Scheme.ΓSpecIso (CommRingCat.of K)).inv).hom.FiniteType :=
      RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
    exact hft1.comp hft2
  obtain ⟨ψ₁, ψ₂, hne, hAB_eq, hK1, hK2⟩ :=
    exists_distinct_dualNumber_hom_of_not_formallyUnramified fKA_cat.hom fAB_cat.hom hKB hnu
  have htop_fromSpec :
      Spec.map (X.hom.appLE ⊤ V eTopV) ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv =
        hV.fromSpec ≫ X.hom := by
    have h1 := (isAffineOpen_top (Spec (CommRingCat.of K))).SpecMap_appLE_fromSpec X.hom hV eTopV
    rw [IsAffineOpen.fromSpec_top] at h1
    have h2 : (Spec (CommRingCat.of K)).isoSpec.inv =
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv := by
      rw [← cancel_epi (Spec (CommRingCat.of K)).isoSpec.hom, Iso.hom_inv_id]
      change 𝟙 (Spec (CommRingCat.of K)) =
        (Spec (CommRingCat.of K)).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv
      exact (toSpecΓ_SpecMap_ΓSpecIso_inv (CommRingCat.of K)).symm
    rwa [h2] at h1
  let g₁_left : (geometricDualNumberScheme K).left ⟶ X.left :=
    Spec.map (CommRingCat.ofHom ψ₁) ≫ hV.fromSpec
  let g₂_left : (geometricDualNumberScheme K).left ⟶ X.left :=
    Spec.map (CommRingCat.ofHom ψ₂) ≫ hV.fromSpec
  have hg₁_w : g₁_left ≫ X.hom = (geometricDualNumberScheme K).hom := by
    dsimp [g₁_left, geometricDualNumberScheme]
    rw [Category.assoc, ← htop_fromSpec, ← Spec.map_comp_assoc, ← Spec.map_comp]
    congr 1
    rw [← Category.assoc, ← hcomp_cat]
    exact CommRingCat.hom_ext hK1
  have hg₂_w : g₂_left ≫ X.hom = (geometricDualNumberScheme K).hom := by
    dsimp [g₂_left, geometricDualNumberScheme]
    rw [Category.assoc, ← htop_fromSpec, ← Spec.map_comp_assoc, ← Spec.map_comp]
    congr 1
    rw [← Category.assoc, ← hcomp_cat]
    exact CommRingCat.hom_ext hK2
  let g₁ : geometricDualNumberScheme K ⟶ X := Over.homMk g₁_left hg₁_w
  let g₂ : geometricDualNumberScheme K ⟶ X := Over.homMk g₂_left hg₂_w
  have hgf : g₁ ≫ f = g₂ ≫ f := by
    ext1
    change (Spec.map (CommRingCat.ofHom ψ₁) ≫ hV.fromSpec) ≫ f.left =
      (Spec.map (CommRingCat.ofHom ψ₂) ≫ hV.fromSpec) ≫ f.left
    rw [Category.assoc, Category.assoc, ← hU.SpecMap_appLE_fromSpec f.left hV e,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    congr 2
    exact CommRingCat.hom_ext hAB_eq
  have hg_eq : g₁ = g₂ := hinj g₁ g₂ hgf
  have hg_left : g₁_left = g₂_left := congrArg CommaMorphism.left hg_eq
  have hSpec_eq : Spec.map (CommRingCat.ofHom ψ₁) = Spec.map (CommRingCat.ofHom ψ₂) :=
    (cancel_mono hV.fromSpec).mp hg_left
  have hcat_eq : CommRingCat.ofHom ψ₁ = CommRingCat.ofHom ψ₂ := Spec.map_inj.mp hSpec_eq
  exact hne (congrArg CommRingCat.Hom.hom hcat_eq)

/-- Injectivity on `Spec (DualNumber (AlgebraicClosure K))`-points implies `Mono f.left`
for any `K`-morphism from a locally of finite type `K`-scheme. -/
private lemma mono_of_injective_geometricDualPoints
    {K : Type u} [Field K] {X Y : Over (Spec (CommRingCat.of K))} [LocallyOfFiniteType X.hom]
    (f : X ⟶ Y)
    (hinj : ∀ x₁ x₂ : geometricDualNumberScheme K ⟶ X, x₁ ≫ f = x₂ ≫ f → x₁ = x₂) :
    Mono f.left := by
  have : LocallyOfFiniteType (f.left ≫ Y.hom) := by
    rw [f.w]
    infer_instance
  have : LocallyOfFiniteType f.left := locallyOfFiniteType_of_comp f.left Y.hom
  have : FormallyUnramified f.left := formallyUnramified_of_injective_geometricDualPoints f hinj
  have : IsOpenImmersion (pullback.diagonal f.left) := inferInstance
  let P : Scheme.{u} := pullback f.left f.left
  let diag : X.left ⟶ P := pullback.diagonal f.left
  have hsurj : Surjective (pullback.diagonal f.left) := by
    by_contra hns
    rw [surjective_iff] at hns
    have hZne : (Set.range (diag : ↥X.left → ↥P))ᶜ.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
      exact hns (Set.range_eq_univ.mp hempty)
    have hZclosed : IsClosed (Set.range (diag : ↥X.left → ↥P))ᶜ :=
      diag.isOpenEmbedding.isOpen_range.isClosed_compl
    have : JacobsonSpace P :=
      LocallyOfFiniteType.jacobsonSpace (pullback.fst f.left f.left ≫ X.hom)
    obtain ⟨z, hzZ, hzc⟩ := nonempty_inter_closedPoints hZne hZclosed.isLocallyClosed
    have : IsClosedImmersion (P.fromSpecResidueField z) :=
      isClosed_singleton_iff_isClosedImmersion.mp hzc
    let πz : Spec (P.residueField z) ⟶ Spec (CommRingCat.of K) :=
      P.fromSpecResidueField z ≫ pullback.fst f.left f.left ≫ X.hom
    have : IsFinite πz := (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace (f := πz)).mpr
      inferInstance
    let φz : CommRingCat.of K ⟶ P.residueField z := Spec.preimage πz
    have hφz_spec : Spec.map φz = πz := Spec.map_preimage πz
    have hφz_int : φz.hom.IsIntegral := by
      rw [← IsIntegralHom.SpecMap_iff, hφz_spec]
      infer_instance
    let : Algebra K (P.residueField z) := φz.hom.toAlgebra
    have : Algebra.IsIntegral K (P.residueField z) := ⟨hφz_int⟩
    have : Algebra.IsAlgebraic K (P.residueField z) :=
      Algebra.IsIntegral.isAlgebraic
    let Ω := AlgebraicClosure K
    let ι : P.residueField z →ₐ[K] Ω := IsAlgClosed.lift
    let q : Spec (CommRingCat.of Ω) ⟶ P :=
      Spec.map (CommRingCat.ofHom ι.toRingHom) ≫ P.fromSpecResidueField z
    have hq_K : q ≫ pullback.fst f.left f.left ≫ X.hom =
        Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
      dsimp [q]
      rw [Category.assoc]
      change Spec.map (CommRingCat.ofHom ι.toRingHom) ≫ πz = _
      rw [← hφz_spec, ← Spec.map_comp]
      congr 1
      ext c
      exact ι.commutes c
    let inlCat : CommRingCat.of Ω ⟶ CommRingCat.of (DualNumber Ω) :=
      CommRingCat.ofHom (TrivSqZeroExt.inlHom Ω Ω)
    let fstCat : CommRingCat.of (DualNumber Ω) ⟶ CommRingCat.of Ω :=
      CommRingCat.ofHom (TrivSqZeroExt.fstHom Ω Ω Ω)
    have hsec : Spec.map fstCat ≫ Spec.map inlCat = 𝟙 (Spec (CommRingCat.of Ω)) := by
      rw [← Spec.map_comp]
      have : inlCat ≫ fstCat = 𝟙 (CommRingCat.of Ω) := by
        ext x
        rfl
      rw [this, Spec.map_id]
    have hinl_K : Spec.map inlCat ≫ Spec.map (CommRingCat.ofHom (algebraMap K Ω)) =
        (geometricDualNumberScheme K).hom := by
      rw [← Spec.map_comp]
      rfl
    let p₁ : Spec (CommRingCat.of Ω) ⟶ X.left := q ≫ pullback.fst f.left f.left
    let p₂ : Spec (CommRingCat.of Ω) ⟶ X.left := q ≫ pullback.snd f.left f.left
    have hp₁₂_f : p₁ ≫ f.left = p₂ ≫ f.left := by
      simp only [p₁, p₂, Category.assoc, pullback.condition]
    have hp₁_K : p₁ ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
      dsimp [p₁]
      rw [Category.assoc, hq_K]
    have hp₂_K : p₂ ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
      rw [← f.w, ← Category.assoc, ← hp₁₂_f, Category.assoc, f.w, hp₁_K]
    have hx₁_w : (Spec.map inlCat ≫ p₁) ≫ X.hom = (geometricDualNumberScheme K).hom := by
      rw [Category.assoc, hp₁_K, hinl_K]
    have hx₂_w : (Spec.map inlCat ≫ p₂) ≫ X.hom = (geometricDualNumberScheme K).hom := by
      rw [Category.assoc, hp₂_K, hinl_K]
    let x₁ : geometricDualNumberScheme K ⟶ X := Over.homMk (Spec.map inlCat ≫ p₁) hx₁_w
    let x₂ : geometricDualNumberScheme K ⟶ X := Over.homMk (Spec.map inlCat ≫ p₂) hx₂_w
    have hx_eq : x₁ = x₂ := hinj x₁ x₂ (by
      ext1
      change (Spec.map inlCat ≫ p₁) ≫ f.left = (Spec.map inlCat ≫ p₂) ≫ f.left
      rw [Category.assoc, hp₁₂_f, ← Category.assoc])
    have hp_eq : p₁ = p₂ := by
      have h1 : Spec.map inlCat ≫ p₁ = Spec.map inlCat ≫ p₂ := congrArg CommaMorphism.left hx_eq
      have h2 := congrArg (Spec.map fstCat ≫ ·) h1
      simpa [← Category.assoc, hsec] using h2
    have hq_diag : q = p₁ ≫ diag := by
      apply pullback.hom_ext
      · simp [p₁, diag]
      · simp [p₁, hp_eq, p₂, diag]
    have hz_mem : z ∈ Set.range (diag : ↥X.left → ↥P) := by
      let pt : Spec (CommRingCat.of Ω) := IsLocalRing.closedPoint Ω
      refine ⟨p₁ pt, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← hq_diag]
      change (P.fromSpecResidueField z) ((Spec.map (CommRingCat.ofHom ι.toRingHom)) pt) = z
      exact P.fromSpecResidueField_apply z _
    exact hzZ hz_mem
  have : IsIso (pullback.diagonal f.left) :=
    (isIso_iff_isOpenImmersion_and_surjective (pullback.diagonal f.left)).mpr ⟨inferInstance, hsurj⟩
  exact (pullback.isIso_diagonal_iff f.left).mp inferInstance

/-- For an Albanese morphism `α : S ⟶ A.carrier` of a locally of finite type `K`-scheme `S`,
`α` is a monomorphism if and only if `S` separates geometric dual-number points via
abelian-variety torsors. -/
private lemma mono_iff_separatesGeometricDualPoints
    {K : Type u} [Field K] {S : Over (Spec (CommRingCat.of K))} [LocallyOfFiniteType S.hom]
    {A : AbelianTorsor K} {α : S ⟶ A.carrier} (hAlb : IsAlbaneseMorphism A α) :
    Mono α.left ↔ SeparatesGeometricDualPoints K S := by
  constructor
  · intro hmono x₁ x₂ hne
    refine ⟨A, α, ?_⟩
    intro heq
    apply hne
    ext1
    exact (cancel_mono α.left).mp (congrArg CommaMorphism.left heq)
  · intro hsep
    refine mono_of_injective_geometricDualPoints α ?_
    intro x₁ x₂ heq
    by_contra hne
    obtain ⟨T, g, hne_g⟩ := hsep x₁ x₂ hne
    obtain ⟨h, hαh, -⟩ := hAlb T g
    apply hne_g
    rw [← hαh, ← Category.assoc, ← Category.assoc, heq]

end OMA.P_mo_455091

open AlgebraicGeometry CategoryTheory OMA.S_mo_455091 OMA.P_mo_455091 in
theorem OMA.solution : type_of% @OMA.S_mo_455091.main := by
  constructor
  · intro K _ S _ A α hAlb
    have : IsProper A.carrier.hom := A.carrier_proper
    have : IsProper (α.left ≫ A.carrier.hom) := by
      rw [α.w]
      infer_instance
    have hprop : IsProper α.left := IsProper.of_comp α.left A.carrier.hom
    rw [IsClosedImmersion.iff_isProper_and_mono, and_iff_right hprop]
    exact mono_iff_separatesGeometricDualPoints hAlb
  · intro K _ S _ A α hAlb
    constructor
    · intro hImm
      refine ⟨⟨α.left.coborderRange, α.left.liftCoborder, α.left.liftCoborder_ι, inferInstance⟩,
        (mono_iff_separatesGeometricDualPoints hAlb).mp inferInstance⟩
    · rintro ⟨⟨U, f, hf_eq, hf_proper⟩, hsep⟩
      have : Mono α.left := (mono_iff_separatesGeometricDualPoints hAlb).mpr hsep
      have : Mono f := mono_of_mono_fac hf_eq
      have : IsClosedImmersion f :=
        (IsClosedImmersion.iff_isProper_and_mono f).mpr ⟨hf_proper, inferInstance⟩
      rw [← hf_eq]
      infer_instance
