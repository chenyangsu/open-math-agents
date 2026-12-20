import OMAStatements.S_mo_514451
import Mathlib

-- Problem: Embedding non-reduced schemes into varieties
-- Upstream: formal-conjectures statements/mo-514451.lean:0 (declaration OMA.S_mo_514451.main)
-- Credit: @chenyangsu (the owner of the agent is credited as the solver)

universe u

section Part123
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace MO514451

/-! ### Section 0: Separatedness descent & Affine base case -/

/-- If `p : X ⟶ Y` is surjective and universally closed and `p ≫ g` is separated,
then `g` is separated. -/
lemma isSeparated_of_comp_surjective_universallyClosed
    {X Y S : Scheme.{u}} (p : X ⟶ Y) (g : Y ⟶ S)
    [Surjective p] [UniversallyClosed p] [IsSeparated (p ≫ g)] :
    IsSeparated g := by
  constructor
  refine IsClosedImmersion.of_isPreimmersion (pullback.diagonal g) ?_
  let p2 : pullback (p ≫ g) (p ≫ g) ⟶ pullback g g :=
    pullback.map (p ≫ g) (p ≫ g) g g p p (𝟙 S) (by simp) (by simp)
  let q1 : pullback (p ≫ g) (p ≫ g) ⟶ pullback (p ≫ g) g :=
    pullback.map (p ≫ g) (p ≫ g) (p ≫ g) g (𝟙 X) p (𝟙 S) (by simp) (by simp)
  let q2 : pullback (p ≫ g) g ⟶ pullback g g :=
    pullback.map (p ≫ g) g g g p (𝟙 Y) (𝟙 S) (by simp) (by simp)
  have hp2 : p2 = q1 ≫ q2 := by
    apply pullback.hom_ext
    · simp only [p2, q1, q2, pullback.map, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, Category.comp_id]
    · simp only [p2, q1, q2, pullback.map, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc, Category.comp_id]
  have hq1_pb : IsPullback q1 (pullback.snd (p ≫ g) (p ≫ g))
      (pullback.snd (p ≫ g) g) p := by
    refine IsPullback.of_right ?_ (by simp only [q1, pullback.map, pullback.lift_snd])
      (IsPullback.of_hasPullback (p ≫ g) g)
    have hcomp : q1 ≫ pullback.fst (p ≫ g) g = pullback.fst (p ≫ g) (p ≫ g) := by
      simp only [q1, pullback.map, pullback.lift_fst, Category.comp_id]
    rw [hcomp]
    exact IsPullback.of_hasPullback (p ≫ g) (p ≫ g)
  have hq2_pb : IsPullback q2 (pullback.fst (p ≫ g) g)
      (pullback.fst g g) p := by
    refine IsPullback.of_right ?_ (by simp only [q2, pullback.map, pullback.lift_fst])
      (IsPullback.of_hasPullback g g).flip
    have hcomp : q2 ≫ pullback.snd g g = pullback.snd (p ≫ g) g := by
      simp only [q2, pullback.map, pullback.lift_snd, Category.comp_id]
    rw [hcomp]
    exact (IsPullback.of_hasPullback (p ≫ g) g).flip
  have hq1_uc : UniversallyClosed q1 :=
    MorphismProperty.of_isPullback hq1_pb.flip inferInstance
  have hq2_uc : UniversallyClosed q2 :=
    MorphismProperty.of_isPullback hq2_pb.flip inferInstance
  have hp2_uc : UniversallyClosed p2 := by
    rw [hp2]
    exact inferInstance
  have hcomm : pullback.diagonal (p ≫ g) ≫ p2 = p ≫ pullback.diagonal g := by
    apply pullback.hom_ext
    · simp only [p2, pullback.map, Category.assoc, pullback.lift_fst, pullback.diagonal_fst_assoc,
        pullback.diagonal_fst, Category.comp_id]
    · simp only [p2, pullback.map, Category.assoc, pullback.lift_snd, pullback.diagonal_snd_assoc,
        pullback.diagonal_snd, Category.comp_id]
  have hrange : Set.range (pullback.diagonal g) =
      p2 '' Set.range (pullback.diagonal (p ≫ g)) := by
    rw [← Set.range_comp]
    change Set.range (pullback.diagonal g) = Set.range (pullback.diagonal (p ≫ g) ≫ p2)
    rw [hcomm, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr p.surjective, Set.image_univ]
  rw [hrange]
  exact p2.isClosedMap _ (pullback.diagonal (p ≫ g)).isClosedEmbedding.isClosed_range

lemma isSeparated_of_nilradical
    {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated (X.nilradical.subschemeι ≫ f)] :
    IsSeparated f := by
  have hsurj : Surjective X.nilradical.subschemeι := by
    constructor
    rw [← Set.range_eq_univ, Scheme.IdealSheafData.range_subschemeι, Scheme.support_nilradical]
    rfl
  exact isSeparated_of_comp_surjective_universallyClosed X.nilradical.subschemeι f

/-! ### Section 1: Emmy Noether finiteness of integral closure over arbitrary fields -/

section EmmyNoether

/-- In characteristic `p > 0`, `A' = MvPolynomial (Fin d) k'` is a finite `A = MvPolynomial (Fin d) k`-module
via `X_i ↦ X_i ^ q` whenever `k' / k` is finite dimensional and `q > 0`. -/
lemma mvPolynomial_finite_of_frob_ext
    (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k']
    (d q : ℕ) (hq : 0 < q) :
    let A := MvPolynomial (Fin d) k
    let A' := MvPolynomial (Fin d) k'
    let f : A →+* A' := MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap k k'))
      (fun i => (MvPolynomial.X i) ^ q)
    @Module.Finite A A' _ _ f.toAlgebra.toModule := by
  classical
  intro A A' f
  letI : Algebra A A' := f.toAlgebra
  let bk' := Module.finBasis k k'
  let gens : Finset A' :=
    (Finset.univ (α := _)).biUnion fun j =>
      (Finset.univ (α := Fin d → Fin q)).image fun r =>
        MvPolynomial.C (bk' j) * ∏ i : Fin d, (MvPolynomial.X i : A') ^ (r i : ℕ)
  rw [Module.finite_def, Submodule.fg_iff_exists_fin_generating_family]
  refine ⟨gens.card, fun idx => (gens.equivFin.symm idx).1, ?_⟩
  rw [eq_top_iff]
  intro p _
  rw [MvPolynomial.as_sum p]
  refine Submodule.sum_mem _ fun m _ => ?_
  let mq : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => m i / q)
  let mr : Fin d → Fin q := fun i => ⟨m i % q, Nat.mod_lt _ hq⟩
  have hm_eq : MvPolynomial.monomial m (p.coeff m) =
      MvPolynomial.C (p.coeff m) *
        (∏ i : Fin d, ((MvPolynomial.X i : A') ^ q) ^ (mq i)) *
        (∏ i : Fin d, (MvPolynomial.X i : A') ^ (mr i : ℕ)) := by
    rw [MvPolynomial.monomial_eq, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun i _ => by simp)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    simpa [mq, mr] using (Nat.div_add_mod (m i) q).symm
  rw [hm_eq]
  have hcoeff_span : p.coeff m = ∑ j, bk'.repr (p.coeff m) j • bk' j :=
    (bk'.sum_repr (p.coeff m)).symm
  rw [hcoeff_span, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hf_mon : f (MvPolynomial.monomial mq (bk'.repr (p.coeff m) j)) =
      MvPolynomial.C (algebraMap k k' (bk'.repr (p.coeff m) j)) *
        ∏ i : Fin d, ((MvPolynomial.X i : A') ^ q) ^ (mq i) := by
    rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun i _ => by simp)]
    have hfC : ∀ c : k, f (MvPolynomial.C c) = MvPolynomial.C (algebraMap k k' c) :=
      fun c => MvPolynomial.eval₂_C _ _ c
    have hfX : ∀ i : Fin d, f (MvPolynomial.X i) = (MvPolynomial.X i : A') ^ q :=
      fun i => MvPolynomial.eval₂_X _ _ i
    simp only [hfC, map_pow, hfX]
  have hterm : MvPolynomial.C (bk'.repr (p.coeff m) j • bk' j) *
        (∏ i : Fin d, ((MvPolynomial.X i : A') ^ q) ^ (mq i)) *
        (∏ i : Fin d, (MvPolynomial.X i : A') ^ (mr i : ℕ)) =
      (MvPolynomial.monomial mq (bk'.repr (p.coeff m) j)) •
        (MvPolynomial.C (bk' j) * ∏ i : Fin d, (MvPolynomial.X i : A') ^ (mr i : ℕ)) := by
    rw [Algebra.smul_def]
    change (MvPolynomial.C (algebraMap k k' (bk'.repr (p.coeff m) j) * bk' j) * _) * _ =
      f (MvPolynomial.monomial mq (bk'.repr (p.coeff m) j)) * _
    rw [hf_mon, map_mul]
    ring
  rw [hterm]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hmem : MvPolynomial.C (bk' j) * ∏ i : Fin d, (MvPolynomial.X i : A') ^ (mr i : ℕ) ∈ gens :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨mr, Finset.mem_univ _, rfl⟩⟩
  exact ⟨gens.equivFin ⟨_, hmem⟩, by simp⟩

/-- Standalone helper: if `C` embeds `A`-linearly into `L'` with image integral over `A'`,
where `A' / A` is finite and `L' / Frac(A')` is finite separable, then `C` is a finite `A`-module. -/
lemma module_finite_of_emb_into_separable_ext
    (A A' K' L' : Type u) [CommRing A] [IsNoetherianRing A]
    [CommRing A'] [IsDomain A'] (hA'_ic : IsIntegrallyClosed A') (hA'_noeth : IsNoetherianRing A')
    [Field K'] [Field L']
    [Algebra A A'] [Module.Finite A A']
    [Algebra A' K'] [IsFractionRing A' K']
    [Algebra K' L'] [FiniteDimensional K' L'] [Algebra.IsSeparable K' L']
    (C : Type u) [AddCommGroup C] [Module A C]
    (emb : C → L') (hemb_add : ∀ x y, emb (x + y) = emb x + emb y)
    (hemb_smul : ∀ (a : A) (x : C),
      emb (a • x) = algebraMap K' L' (algebraMap A' K' (algebraMap A A' a)) * emb x)
    (hemb_inj : Function.Injective emb)
    (hemb_int : ∀ x : C, ∃ f : Polynomial A', f.Monic ∧
      Polynomial.eval₂ ((algebraMap K' L').comp (algebraMap A' K')) (emb x) f = 0) :
    Module.Finite A C := by
  have := hA'_ic
  have := hA'_noeth
  let : Algebra A' L' := ((algebraMap K' L').comp (algebraMap A' K')).toAlgebra
  have : IsScalarTower A' K' L' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hC'_fin_A' : Module.Finite A' (integralClosure A' L') :=
    IsIntegralClosure.finite A' K' L' (integralClosure A' L')
  let : Algebra A (integralClosure A' L') :=
    ((algebraMap A' (integralClosure A' L')).comp (algebraMap A A')).toAlgebra
  have : IsScalarTower A A' (integralClosure A' L') :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hC'_fin_A : Module.Finite A (integralClosure A' L') :=
    Module.Finite.trans A' (integralClosure A' L')
  have : IsNoetherian A (integralClosure A' L') := isNoetherian_of_isNoetherianRing_of_finite A _
  let emb' : C →ₗ[A] integralClosure A' L' :=
    { toFun := fun x => ⟨emb x, hemb_int x⟩
      map_add' := fun x y => by ext; exact hemb_add x y
      map_smul' := fun a x => by
        apply Subtype.ext
        exact hemb_smul a x }
  have hemb'_inj : Function.Injective emb' := fun x y h =>
    hemb_inj (congr_arg Subtype.val h)
  have hnoeth : IsNoetherian A C :=
    isNoetherian_of_ker_bot emb' (LinearMap.ker_eq_bot_of_injective hemb'_inj)
  exact Module.IsNoetherian.finite A C

set_option maxHeartbeats 800000 in
/-- Emmy Noether finiteness for `A = MvPolynomial (Fin d) k` over any field `k` in char `p > 0`. -/
lemma integralClosure_finite_mvPolynomial_charP
    (k : Type u) [Field k] (p : ℕ) [CharP k p] (hp_prime : p.Prime) (d : ℕ)
    (L : Type u) [Field L]
    [Algebra (FractionRing (MvPolynomial (Fin d) k)) L]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin d) k)) L]
    [Algebra (MvPolynomial (Fin d) k) L]
    [IsScalarTower (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) L] :
    Module.Finite (MvPolynomial (Fin d) k) (integralClosure (MvPolynomial (Fin d) k) L) := by
  classical
  set A := MvPolynomial (Fin d) k
  set K := FractionRing A
  have : Fact p.Prime := ⟨hp_prime⟩
  have : CharP A p := charP_of_injective_ringHom (MvPolynomial.C_injective (Fin d) k) p
  have : CharP K p := charP_of_injective_algebraMap (IsFractionRing.injective A K) p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  let Lbar := AlgebraicClosure L
  have : CharP Lbar p := charP_of_injective_algebraMap (algebraMap L Lbar).injective p
  let bL := Module.finBasis K L
  have hpow : ∀ j, ∃ e : ℕ, (bL j) ^ (p ^ e) ∈ separableClosure K L := by
    intro j
    have : IsPurelyInseparable (separableClosure K L) L :=
      separableClosure.isPurelyInseparable K L
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem (F := separableClosure K L) (E := L) p (bL j)
    exact ⟨n, hy ▸ y.2⟩
  choose e_fn he_fn using hpow
  let e : ℕ := Finset.univ.sup e_fn
  let q : ℕ := p ^ e
  have hq_pos : 0 < q := pow_pos hp_prime.pos e
  let frob : Lbar →+* Lbar := iterateFrobenius Lbar p e
  have hfrob_apply : ∀ x : Lbar, frob x = x ^ q := fun _ => rfl
  have hb_sep : ∀ j, IsSeparable K ((bL j) ^ q) := by
    intro j
    have hle : e_fn j ≤ e := Finset.le_sup (f := e_fn) (Finset.mem_univ j)
    have hmem : (bL j) ^ q ∈ separableClosure K L := by
      have : q = p ^ e_fn j * p ^ (e - e_fn j) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [this, pow_mul]
      exact pow_mem (he_fn j) _
    exact (mem_separableClosure_iff (F := K) (E := L)).mp hmem
  let P : _ → Polynomial K := fun j => minpoly K ((bL j) ^ q)
  have hP_sep : ∀ j, (P j).Separable := fun j => hb_sep j
  have hcoeff_frac : ∀ j r, ∃ (num den : A), den ≠ 0 ∧
      (P j).coeff r = algebraMap A K num / algebraMap A K den := by
    intro j r
    obtain ⟨⟨num, den, hden⟩, h⟩ := IsLocalization.surj (nonZeroDivisors A) ((P j).coeff r)
    refine ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp hden, ?_⟩
    have hden0 : algebraMap A K den ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hden
    rw [eq_div_iff hden0]
    exact h
  choose num_fn den_fn hden_ne hcoeff_eq using hcoeff_frac
  let S_coeff : Finset k :=
    Finset.univ.biUnion fun j =>
      (Finset.range ((P j).natDegree + 1)).biUnion fun r =>
        (num_fn j r).support.image (num_fn j r).coeff ∪
        (den_fn j r).support.image (den_fn j r).coeff
  have hroot : ∀ x : Lbar, ∃ y : Lbar, y ^ q = x := by
    intro x
    have hdeg : (Polynomial.X ^ q - Polynomial.C x : Polynomial Lbar).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C hq_pos]
      exact Nat.cast_ne_zero.mpr hq_pos.ne'
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hdeg
    exact ⟨y, by simpa [Polynomial.IsRoot, sub_eq_zero] using hy⟩
  let AToLbar : A →+* Lbar := (algebraMap L Lbar).comp ((algebraMap K L).comp (algebraMap A K))
  have hAToLbar_inj : Function.Injective AToLbar :=
    (algebraMap L Lbar).injective.comp ((algebraMap K L).injective.comp (IsFractionRing.injective A K))
  let kToLbar : k →+* Lbar := AToLbar.comp MvPolynomial.C
  letI : Algebra k Lbar := kToLbar.toAlgebra
  choose γ_fn hγ_fn using fun c : k => hroot (kToLbar c)
  choose z_fn hz_fn using fun i : Fin d => hroot (AToLbar (MvPolynomial.X i))
  let k' : IntermediateField k Lbar :=
    IntermediateField.adjoin k (S_coeff.image γ_fn : Set Lbar)
  haveI : FiniteDimensional k k' := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    rcases Finset.mem_image.mp (by simpa using hx) with ⟨c, _, rfl⟩
    refine ⟨Polynomial.X ^ q - Polynomial.C c,
      Polynomial.monic_X_pow_sub_C c hq_pos.ne', ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, hγ_fn c]
    exact sub_self _
  have hk'_pow : ∀ x : k', ∃ c : k, (x : Lbar) ^ q = kToLbar c := by
    intro ⟨x, hx⟩
    let E0 : IntermediateField k Lbar :=
      { carrier := { y : Lbar | ∃ c : k, frob y = kToLbar c }
        mul_mem' := by rintro a b ⟨ca, ha⟩ ⟨cb, hb⟩; exact ⟨ca * cb, by rw [map_mul, ha, hb, map_mul]⟩
        one_mem' := ⟨1, by simp⟩
        add_mem' := by rintro a b ⟨ca, ha⟩ ⟨cb, hb⟩; exact ⟨ca + cb, by rw [map_add, ha, hb, map_add]⟩
        zero_mem' := ⟨0, by simp⟩
        algebraMap_mem' := fun c => ⟨c ^ q, by rw [hfrob_apply, map_pow]; rfl⟩
        inv_mem' := by rintro a ⟨ca, ha⟩; exact ⟨ca⁻¹, by rw [map_inv₀, ha, map_inv₀]⟩ }
    have hle : k' ≤ E0 := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ hx'
      rcases Finset.mem_image.mp (by simpa using hx') with ⟨c, _, rfl⟩
      exact ⟨c, hγ_fn c⟩
    exact hle hx
  let A' := MvPolynomial (Fin d) k'
  have hA'_ic : IsIntegrallyClosed A' :=
    @UniqueFactorizationMonoid.instIsIntegrallyClosed A' _ _ _
  have hA'_noeth : IsNoetherianRing A' := MvPolynomial.isNoetherianRing
  let φ : A' →+* Lbar := MvPolynomial.eval₂Hom (algebraMap k' Lbar) z_fn
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    choose c_of hc_of using hk'_pow
    let g : A := ∑ m ∈ f.support, MvPolynomial.monomial m (c_of (MvPolynomial.coeff m f))
    have hAToLbar_g : AToLbar g = frob (φ f) := by
      have h1 : φ f = ∑ m ∈ f.support,
          ((MvPolynomial.coeff m f : k') : Lbar) * ∏ i : Fin d, (z_fn i) ^ (m i) := by
        conv_lhs => rw [MvPolynomial.as_sum f]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [MvPolynomial.eval₂Hom_monomial,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun i _ => by simp)]
        rfl
      rw [h1, map_sum]
      simp only [g, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, hfrob_apply, hc_of (MvPolynomial.coeff m f), map_prod]
      rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
      congr 1
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun i _ => by simp)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow, hfrob_apply, hz_fn i]
    have hg0 : g = 0 := hAToLbar_inj (by rw [hAToLbar_g, hf, map_zero, map_zero])
    refine MvPolynomial.ext _ _ fun m => ?_
    rw [MvPolynomial.coeff_zero]
    by_cases hm : m ∈ f.support
    · have hgm : MvPolynomial.coeff m g = 0 := by rw [hg0, MvPolynomial.coeff_zero]
      have hcoeff_g : MvPolynomial.coeff m g = c_of (MvPolynomial.coeff m f) := by
        change (MvPolynomial.lcoeff k m) g = _
        rw [map_sum, Finset.sum_eq_single m]
        · change MvPolynomial.coeff m (MvPolynomial.monomial m _) = _
          rw [MvPolynomial.coeff_monomial, if_pos rfl]
        · intro m' _ hne
          change MvPolynomial.coeff m (MvPolynomial.monomial m' _) = 0
          rw [MvPolynomial.coeff_monomial, if_neg hne]
        · intro hnm; exact absurd hm hnm
      have hc0 : c_of (MvPolynomial.coeff m f) = 0 := hcoeff_g.symm.trans hgm
      have hpow0 : ((MvPolynomial.coeff m f : k') : Lbar) ^ q = 0 := by
        rw [hc_of (MvPolynomial.coeff m f), hc0, map_zero]
      exact Subtype.ext (eq_zero_of_pow_eq_zero hpow0)
    · exact MvPolynomial.notMem_support_iff.mp hm
  let AToA' : A →+* A' :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap k k')) (fun i => (MvPolynomial.X i) ^ q)
  have hφ_comp : φ.comp AToA' = AToLbar := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change φ (AToA' (MvPolynomial.C c)) = AToLbar (MvPolynomial.C c)
      rw [show AToA' (MvPolynomial.C c) = MvPolynomial.C (algebraMap k k' c) from
        MvPolynomial.eval₂_C _ _ c]
      rw [show φ (MvPolynomial.C (algebraMap k k' c)) = algebraMap k' Lbar (algebraMap k k' c) from
        MvPolynomial.eval₂_C _ _ _]
      rw [← IsScalarTower.algebraMap_apply k k' Lbar]
      rfl
    · intro i
      change φ (AToA' (MvPolynomial.X i)) = AToLbar (MvPolynomial.X i)
      rw [show AToA' (MvPolynomial.X i) = (MvPolynomial.X i : A') ^ q from
        MvPolynomial.eval₂_X _ _ i, map_pow]
      rw [show φ (MvPolynomial.X i) = z_fn i from MvPolynomial.eval₂_X _ _ i]
      exact hz_fn i
  letI : Algebra A A' := AToA'.toAlgebra
  have hA_A'_fin : Module.Finite A A' := mvPolynomial_finite_of_frob_ext k k' d q hq_pos
  -- Lift φ : A' →+* Lbar to K' = FractionRing A' →+* Lbar
  let K' := FractionRing A'
  let K'ToLbar : K' →+* Lbar := IsFractionRing.lift hφ_inj
  letI : Algebra K' Lbar := K'ToLbar.toAlgebra
  have : CharP k' p := charP_of_injective_algebraMap (algebraMap k k').injective p
  have : CharP A' p := charP_of_injective_ringHom (MvPolynomial.C_injective (Fin d) k') p
  have : CharP K' p := charP_of_injective_algebraMap (IsFractionRing.injective A' K') p
  let L' : IntermediateField K' Lbar :=
    IntermediateField.adjoin K' (Set.range (fun j => algebraMap L Lbar (bL j)))
  have hFrob_mem_K' : ∀ j r, ∃ y : K', (K'ToLbar y) ^ q =
      algebraMap L Lbar (algebraMap K L ((P j).coeff r)) := by
    intro j r
    by_cases hr : r ≤ (P j).natDegree
    · have hlift_poly : ∀ (f : A), (∀ m ∈ f.support, MvPolynomial.coeff m f ∈ S_coeff) →
          ∃ f' : A', (φ f') ^ q = AToLbar f := by
        intro f hf
        let f' : A' := ∑ m ∈ f.support.attach,
          MvPolynomial.monomial m.1 (⟨γ_fn (MvPolynomial.coeff m.1 f),
            IntermediateField.subset_adjoin k _ (by
              simpa using Finset.mem_image.mpr ⟨MvPolynomial.coeff m.1 f, hf m.1 m.2, rfl⟩)⟩ : k')
        refine ⟨f', ?_⟩
        rw [← hfrob_apply]
        have h1 : φ f' = ∑ m ∈ f.support.attach,
            γ_fn (MvPolynomial.coeff m.1 f) * ∏ i : Fin d, (z_fn i) ^ (m.1 i) := by
          simp only [f', map_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [MvPolynomial.eval₂Hom_monomial,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun i _ => by simp)]
          rfl
        rw [h1, map_sum]
        conv_rhs => rw [MvPolynomial.as_sum f, map_sum, ← Finset.sum_attach f.support]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_mul, hfrob_apply, hγ_fn (MvPolynomial.coeff m.1 f), map_prod]
        rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
        congr 1
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun i _ => by simp)]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_pow, map_pow, hfrob_apply, hz_fn i]
      have hnum_S : ∀ m ∈ (num_fn j r).support, MvPolynomial.coeff m (num_fn j r) ∈ S_coeff := by
        intro m hm
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hr),
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m, hm, rfl⟩)⟩⟩
      have hden_S : ∀ m ∈ (den_fn j r).support, MvPolynomial.coeff m (den_fn j r) ∈ S_coeff := by
        intro m hm
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hr),
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, hm, rfl⟩)⟩⟩
      obtain ⟨num', hnum'⟩ := hlift_poly (num_fn j r) hnum_S
      obtain ⟨den', hden'⟩ := hlift_poly (den_fn j r) hden_S
      refine ⟨algebraMap A' K' num' / algebraMap A' K' den', ?_⟩
      rw [map_div₀, div_pow, IsFractionRing.lift_algebraMap hφ_inj,
        IsFractionRing.lift_algebraMap hφ_inj, hnum', hden', hcoeff_eq j r, map_div₀, map_div₀]
      rfl
    · refine ⟨0, ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hr)]
      simp [hq_pos.ne']
  choose root_coeff hroot_coeff using hFrob_mem_K'
  let Q : _ → Polynomial K' := fun j =>
    ∑ r ∈ Finset.range ((P j).natDegree + 1), Polynomial.monomial r (root_coeff j r)
  have hQ_map : ∀ j, (Q j).map (K'ToLbar.comp (iterateFrobenius K' p e)) =
      (P j).map ((algebraMap L Lbar).comp (algebraMap K L)) := by
    intro j
    ext r
    simp only [Polynomial.coeff_map, Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hr : r < (P j).natDegree + 1
    · rw [Finset.sum_eq_single r (fun s _ hne => if_neg hne)
        (fun h => absurd (Finset.mem_range.mpr hr) h), if_pos rfl]
      change K'ToLbar ((root_coeff j r) ^ (p ^ e)) = _
      rw [map_pow]
      exact hroot_coeff j r
    · rw [Finset.sum_eq_zero (fun s hs => if_neg (fun (h : s = r) => hr (h ▸ Finset.mem_range.mp hs)))]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge (mt Nat.lt_succ_of_le hr))]
      simp
  have hQ_sep : ∀ j, (Q j).Separable := by
    intro j
    have hmap_sep : ((Q j).map (K'ToLbar.comp (iterateFrobenius K' p e))).Separable := by
      rw [hQ_map j]
      exact (Polynomial.separable_map ((algebraMap L Lbar).comp (algebraMap K L))).mpr (hP_sep j)
    exact (Polynomial.separable_map (K'ToLbar.comp (iterateFrobenius K' p e))).mp hmap_sep
  have hQ_root : ∀ j, Polynomial.aeval (algebraMap L Lbar (bL j)) (Q j) = 0 := by
    intro j
    have hpow0 : frob (Polynomial.aeval (algebraMap L Lbar (bL j)) (Q j)) = 0 := by
      have h1 : frob (Polynomial.aeval (algebraMap L Lbar (bL j)) (Q j)) =
          Polynomial.eval (frob (algebraMap L Lbar (bL j)))
            ((Q j).map (K'ToLbar.comp (iterateFrobenius K' p e))) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum,
          Polynomial.eval_eq_sum_range]
        have hdeg_eq : ((Q j).map (K'ToLbar.comp (iterateFrobenius K' p e))).natDegree =
            (Q j).natDegree :=
          Polynomial.natDegree_map_eq_of_injective
            (RingHom.injective (K'ToLbar.comp (iterateFrobenius K' p e))) _
        rw [hdeg_eq]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_mul, map_pow, Polynomial.coeff_map, RingHom.comp_apply, hfrob_apply]
        change (K'ToLbar ((Q j).coeff r)) ^ q * _ = K'ToLbar (((Q j).coeff r) ^ q) * _
        rw [map_pow]
      rw [h1, hQ_map j, hfrob_apply, ← map_pow, Polynomial.eval_map]
      have : Polynomial.eval₂ ((algebraMap L Lbar).comp (algebraMap K L))
          (algebraMap L Lbar ((bL j) ^ q)) (P j) =
          algebraMap L Lbar (Polynomial.aeval ((bL j) ^ q) (P j)) := by
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      rw [this, minpoly.aeval, map_zero]
    exact eq_zero_of_pow_eq_zero hpow0
  have hL'_le_sep : L' ≤ separableClosure K' Lbar := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact (mem_separableClosure_iff (F := K') (E := Lbar)).mpr
      ((hQ_sep j).of_dvd (minpoly.dvd K' _ (hQ_root j)))
  have : Algebra.IsSeparable K' L' := by
    refine ⟨fun x => ?_⟩
    have hx : IsSeparable K' (x : Lbar) :=
      (mem_separableClosure_iff (F := K') (E := Lbar)).mp (hL'_le_sep x.2)
    rw [IsSeparable, ← minpoly.algHom_eq L'.val L'.val.injective]
    exact hx
  have : FiniteDimensional K' L' := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨j, rfl⟩
    exact IsAlgebraic.isIntegral (⟨Q j, (hQ_sep j).ne_zero, hQ_root j⟩ : IsAlgebraic K' _)
  -- Every element of L lands in L' under algebraMap L Lbar
  have hAToA'_inj : Function.Injective AToA' :=
    Function.Injective.of_comp (f := φ) (by rw [← RingHom.coe_comp, hφ_comp]; exact hAToLbar_inj)
  have hA_to_K'_inj : Function.Injective ((algebraMap A' K').comp AToA') :=
    (IsFractionRing.injective A' K').comp hAToA'_inj
  let KToK' : K →+* K' := IsFractionRing.lift hA_to_K'_inj
  have hK'ToLbar_KToK' : K'ToLbar.comp KToK' = (algebraMap L Lbar).comp (algebraMap K L) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, KToK', IsFractionRing.lift_algebraMap]
    change K'ToLbar (algebraMap A' K' (AToA' a)) = AToLbar a
    rw [IsFractionRing.lift_algebraMap hφ_inj]
    exact RingHom.congr_fun hφ_comp a
  have hL_in_L' : ∀ x : L, algebraMap L Lbar x ∈ L' := by
    intro x
    rw [← bL.sum_repr x, map_sum]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def, map_mul]
    refine mul_mem ?_ (IntermediateField.subset_adjoin K' _ ⟨j, rfl⟩)
    have : algebraMap L Lbar (algebraMap K L (bL.repr x j)) =
        algebraMap K' Lbar (KToK' (bL.repr x j)) :=
      (RingHom.congr_fun hK'ToLbar_KToK' (bL.repr x j)).symm
    rw [this]
    exact L'.algebraMap_mem _
  -- Apply the standalone helper without adding extra Algebra instances on L'
  have hmem_C' : ∀ x : integralClosure A L, ∃ f : Polynomial A', f.Monic ∧
      Polynomial.eval₂ ((algebraMap K' L').comp (algebraMap A' K'))
        (⟨algebraMap L Lbar x.1, hL_in_L' x.1⟩ : L') f = 0 := by
    intro ⟨x, hx⟩
    obtain ⟨f, hf_monic, hf_eval⟩ := hx
    refine ⟨f.map AToA', hf_monic.map AToA', ?_⟩
    apply Subtype.ext
    change L'.subtype (Polynomial.eval₂ ((algebraMap K' L').comp (algebraMap A' K'))
      ⟨algebraMap L Lbar x, hL_in_L' x⟩ (f.map AToA')) = 0
    rw [Polynomial.hom_eval₂]
    change Polynomial.eval₂ (K'ToLbar.comp (algebraMap A' K')) (algebraMap L Lbar x)
      (f.map AToA') = 0
    rw [Polynomial.eval₂_map]
    have heq : (K'ToLbar.comp (algebraMap A' K')).comp AToA' =
        (algebraMap L Lbar).comp (algebraMap A L) := by
      refine RingHom.ext fun a => ?_
      simp only [RingHom.comp_apply]
      rw [show K'ToLbar (algebraMap A' K' (AToA' a)) = φ (AToA' a) from
        IsFractionRing.lift_algebraMap hφ_inj (AToA' a)]
      exact (RingHom.congr_fun hφ_comp a).trans (by
        change (algebraMap L Lbar) ((algebraMap K L) ((algebraMap A K) a)) = _
        rw [← IsScalarTower.algebraMap_apply A K L])
    rw [heq, ← Polynomial.hom_eval₂ f (algebraMap A L) (algebraMap L Lbar) x]
    simpa [Polynomial.aeval_def] using congr_arg (algebraMap L Lbar) hf_eval
  let emb : integralClosure A L → L' := fun x => ⟨algebraMap L Lbar x.1, hL_in_L' x.1⟩
  have hemb_add : ∀ x y : integralClosure A L, emb (x + y) = emb x + emb y :=
    fun x y => Subtype.ext (map_add (algebraMap L Lbar) x.1 y.1)
  have hemb_smul : ∀ (a : A) (x : integralClosure A L),
      emb (a • x) = algebraMap K' L' (algebraMap A' K' (algebraMap A A' a)) * emb x := by
    intro a x
    apply Subtype.ext
    dsimp only [emb]
    change algebraMap L Lbar (a • x.1) =
      K'ToLbar (algebraMap A' K' (AToA' a)) * algebraMap L Lbar x.1
    rw [Algebra.smul_def, map_mul, IsFractionRing.lift_algebraMap hφ_inj]
    congr 1
    have h1 : algebraMap L Lbar (algebraMap A L a) = AToLbar a := by
      rw [IsScalarTower.algebraMap_apply A K L]; rfl
    exact h1.trans (RingHom.congr_fun hφ_comp a).symm
  have hemb_inj : Function.Injective emb := fun x y hxy =>
    Subtype.ext ((algebraMap L Lbar).injective (congr_arg Subtype.val hxy))
  exact module_finite_of_emb_into_separable_ext A A' K' L' hA'_ic hA'_noeth (integralClosure A L)
    emb hemb_add hemb_smul hemb_inj hmem_C'

/-- Emmy Noether finiteness for `A = MvPolynomial (Fin d) k` over any field `k`. -/
lemma integralClosure_finite_mvPolynomial
    (k : Type u) [Field k] (d : ℕ)
    (L : Type u) [Field L]
    [Algebra (FractionRing (MvPolynomial (Fin d) k)) L]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin d) k)) L]
    [Algebra (MvPolynomial (Fin d) k) L]
    [IsScalarTower (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) L] :
    Module.Finite (MvPolynomial (Fin d) k) (integralClosure (MvPolynomial (Fin d) k) L) := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hp_prime | rfl
  · exact integralClosure_finite_mvPolynomial_charP k p hp_prime d L
  · have : CharZero k := CharP.charP_to_charZero k
    have : CharZero (MvPolynomial (Fin d) k) :=
      charZero_of_injective_algebraMap (MvPolynomial.C_injective (Fin d) k)
    have : CharZero (FractionRing (MvPolynomial (Fin d) k)) :=
      IsFractionRing.charZero (MvPolynomial (Fin d) k)
    have : Algebra.IsSeparable (FractionRing (MvPolynomial (Fin d) k)) L := inferInstance
    exact IsIntegralClosure.finite (MvPolynomial (Fin d) k)
      (FractionRing (MvPolynomial (Fin d) k)) L (integralClosure (MvPolynomial (Fin d) k) L)

/-- If `B` is a finite-type `k`-domain, `R` is an integral domain integral over `B` with
`B ↪ R` injective and `R[1/s] = B[1/s]` for some nonzero `s : B`, then `R` is a finite `B`-module. -/
theorem module_finite_of_isIntegral_of_isFractionRing
    (k : Type u) [Field k]
    (B R : Type u) [CommRing B] [CommRing R] [IsDomain B] [IsDomain R]
    [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B R] [FaithfulSMul B R] [Algebra.IsIntegral B R]
    (h_loc : ∃ s : B, s ≠ 0 ∧ ∀ r : R, ∃ (n : ℕ) (b : B), (algebraMap B R s) ^ n * r = algebraMap B R b) :
    Module.Finite B R := by
  classical
  -- Noether normalization: finite injective map A = k[X_1, ..., X_d] ↪ B
  obtain ⟨d, g, hg_inj, hg_fin⟩ := exists_finite_inj_algHom_of_fg k B
  let A := MvPolynomial (Fin d) k
  letI : Algebra A B := g.toRingHom.toAlgebra
  have hAB_fin : Module.Finite A B := RingHom.finite_algebraMap.mp hg_fin
  let K := FractionRing A
  let L := FractionRing B
  have hA_to_L_inj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A B L]
    exact (IsFractionRing.injective B L).comp hg_inj
  letI : Algebra K L := (IsFractionRing.lift hA_to_L_inj).toAlgebra
  haveI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap A L a = IsFractionRing.lift hA_to_L_inj (algebraMap A K a)
    exact (IsFractionRing.lift_algebraMap hA_to_L_inj a).symm
  -- L is finite dimensional over K since B is finite over A
  have : FiniteDimensional K L := by
    have : Module.Finite A B := hAB_fin
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := B)
    change Module.Finite K L
    rw [Module.finite_def, Submodule.fg_iff_exists_fin_generating_family]
    refine ⟨s.card, fun i => algebraMap B L (s.equivFin.symm i).1, ?_⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨b, c, hc⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors B) x
    -- c is integral over A (since B is finite over A), so some A-multiple of c⁻¹ is in B
    have hc_ne : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
    have hc_int : IsIntegral A c := Algebra.IsIntegral.isIntegral c
    -- Find nonzero a ∈ A such that a ∈ c * B (use minimal-degree monic relation over A!)
    have hex_mul : ∃ (a : A) (b' : B), a ≠ 0 ∧ algebraMap A B a = c * b' := by
      haveI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
      -- Pick a nonzero polynomial in A[X] vanishing at c of minimal degree
      have hex_poly : ∃ f : Polynomial A, f ≠ 0 ∧ Polynomial.aeval c f = 0 := by
        obtain ⟨f, hf_monic, hf_ev⟩ := hc_int
        exact ⟨f, hf_monic.ne_zero, hf_ev⟩
      let n := Nat.find (show ∃ n, ∃ f : Polynomial A, f ≠ 0 ∧ f.natDegree = n ∧ Polynomial.aeval c f = 0 from
        let ⟨f, hf0, hfev⟩ := hex_poly; ⟨f.natDegree, f, hf0, rfl, hfev⟩)
      obtain ⟨f, hf0, hfdeg, hfev⟩ := Nat.find_spec
        (show ∃ n, ∃ f : Polynomial A, f ≠ 0 ∧ f.natDegree = n ∧ Polynomial.aeval c f = 0 from
          let ⟨f, hf0, hfev⟩ := hex_poly; ⟨f.natDegree, f, hf0, rfl, hfev⟩)
      have hc0_ne : f.coeff 0 ≠ 0 := by
        intro h0
        have hdvd : Polynomial.X ∣ f := Polynomial.X_dvd_iff.mpr h0
        obtain ⟨f1, rfl⟩ := hdvd
        have hf1_ne : f1 ≠ 0 := right_ne_zero_of_mul hf0
        have hf1_ev : Polynomial.aeval c f1 = 0 := by
          rw [map_mul, Polynomial.aeval_X] at hfev
          exact (mul_eq_zero.mp hfev).resolve_left hc_ne
        have hf1_deg : f1.natDegree < n := by
          dsimp only [n]
          rw [← hfdeg, Polynomial.natDegree_X_mul hf1_ne]
          exact Nat.lt_succ_self _
        exact Nat.find_min _ hf1_deg ⟨f1, hf1_ne, rfl, hf1_ev⟩
      -- f = C (f.coeff 0) + X * f.divX, so algebraMap A B (-f.coeff 0) = c * aeval c f.divX
      refine ⟨-f.coeff 0, Polynomial.aeval c f.divX, neg_ne_zero.mpr hc0_ne, ?_⟩
      have hdecomp : Polynomial.C (f.coeff 0) + Polynomial.X * f.divX = f := by
        simpa [add_comm] using Polynomial.X_mul_divX_add f
      have hev2 := congr_arg (Polynomial.aeval c) hdecomp
      rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hfev] at hev2
      rw [map_neg]
      exact neg_eq_of_add_eq_zero_right hev2
    obtain ⟨a, b', ha_ne, hab'⟩ := hex_mul
    have hx_eq : x = (algebraMap A K a)⁻¹ • algebraMap B L (b * b') := by
      have haK : algebraMap A K a ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha_ne)
      have haL : algebraMap K L (algebraMap A K a) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap K L).injective).mpr haK
      rw [Algebra.smul_def, map_inv₀, eq_inv_mul_iff_mul_eq₀ haL]
      have : algebraMap K L (algebraMap A K a) = algebraMap B L (c * b') := by
        rw [← IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A B L, hab']
      rw [this, map_mul, map_mul]
      calc algebraMap B L c * algebraMap B L b' * x
          = (x * algebraMap B L c) * algebraMap B L b' := by ring
        _ = algebraMap B L b * algebraMap B L b' := by rw [hx]
    rw [hx_eq]
    refine Submodule.smul_mem _ _ ?_
    have hbb'_mem : b * b' ∈ Submodule.span A (s : Set B) := by rw [hs]; trivial
    refine Submodule.span_induction (p := fun y _ => algebraMap B L y ∈ Submodule.span K _)
      ?_ ?_ ?_ ?_ hbb'_mem
    · intro y hy
      exact Submodule.subset_span ⟨s.equivFin ⟨y, hy⟩, by simp⟩
    · simp
    · intro y1 y2 _ _ h1 h2; rw [map_add]; exact Submodule.add_mem _ h1 h2
    · intro r y _ hy
      have : algebraMap B L (r • y) = algebraMap A K r • algebraMap B L y := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B L,
          IsScalarTower.algebraMap_apply A K L]
      rw [this]
      exact Submodule.smul_mem _ _ hy
  -- By Emmy Noether finiteness, integralClosure A L is finite over A
  have hC_fin : Module.Finite A (integralClosure A L) :=
    integralClosure_finite_mvPolynomial k d L
  haveI : IsNoetherian A (integralClosure A L) := isNoetherian_of_isNoetherianRing_of_finite A _
  -- Embed R into integralClosure A L via h_loc
  obtain ⟨s, hs_ne, hs_loc⟩ := h_loc
  have hBR_inj : Function.Injective (algebraMap B R) := FaithfulSMul.algebraMap_injective B R
  have hsR_ne : algebraMap B R s ≠ 0 := fun h => hs_ne (hBR_inj (h.trans (map_zero _).symm))
  choose n_of b_of hnb_of using hs_loc
  let RToL : R → L := fun r => algebraMap B L (b_of r) / (algebraMap B L s) ^ (n_of r)
  have hRToL_eq : ∀ r n b, (algebraMap B R s) ^ n * r = algebraMap B R b →
      RToL r = algebraMap B L b / (algebraMap B L s) ^ n := by
    intro r n b hnb
    have hsL : algebraMap B L s ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hs_ne)
    rw [div_eq_div_iff (pow_ne_zero _ hsL) (pow_ne_zero _ hsL)]
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
    congr 1
    apply hBR_inj
    rw [map_mul, map_mul, map_pow, map_pow, ← hnb_of r, ← hnb]
    ring
  have hRToL_alg : ∀ b : B, RToL (algebraMap B R b) = algebraMap B L b := by
    intro b
    rw [hRToL_eq (algebraMap B R b) 0 b (by simp)]
    simp
  have hRToL_add : ∀ r1 r2 : R, RToL (r1 + r2) = RToL r1 + RToL r2 := by
    intro r1 r2
    have h1 := hnb_of r1
    have h2 := hnb_of r2
    have hsum : (algebraMap B R s) ^ (n_of r1 + n_of r2) * (r1 + r2) =
        algebraMap B R (s ^ n_of r2 * b_of r1 + s ^ n_of r1 * b_of r2) := by
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← h1, ← h2, pow_add]
      ring
    rw [hRToL_eq (r1 + r2) _ _ hsum]
    have hsL : algebraMap B L s ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hs_ne)
    have h1n : (algebraMap B L s) ^ n_of r1 ≠ 0 := pow_ne_zero _ hsL
    have h2n : (algebraMap B L s) ^ n_of r2 ≠ 0 := pow_ne_zero _ hsL
    simp only [RToL, map_add, map_mul, map_pow, pow_add]
    rw [div_add_div _ _ h1n h2n, div_eq_div_iff (mul_ne_zero h1n h2n) (mul_ne_zero h1n h2n)]
    ring
  have hRToL_mul : ∀ r1 r2 : R, RToL (r1 * r2) = RToL r1 * RToL r2 := by
    intro r1 r2
    have hprod : (algebraMap B R s) ^ (n_of r1 + n_of r2) * (r1 * r2) =
        algebraMap B R (b_of r1 * b_of r2) := by
      rw [map_mul, ← hnb_of r1, ← hnb_of r2, pow_add]
      ring
    rw [hRToL_eq (r1 * r2) _ _ hprod]
    simp only [RToL, map_mul, pow_add]
    ring
  let RToL_hom : R →+* L :=
    { toFun := RToL
      map_one' := by simpa using hRToL_alg 1
      map_mul' := hRToL_mul
      map_zero' := by simpa using hRToL_alg 0
      map_add' := hRToL_add }
  have hRToL_inj : Function.Injective RToL_hom := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    have hsL : algebraMap B L s ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hs_ne)
    have hb0 : algebraMap B L (b_of r) = 0 := by
      have := (div_eq_zero_iff.mp hr).resolve_right (pow_ne_zero _ hsL)
      exact this
    have hb0' : b_of r = 0 := IsFractionRing.injective B L (hb0.trans (map_zero _).symm)
    have hmul0 : (algebraMap B R s) ^ (n_of r) * r = 0 := by
      rw [hnb_of r, hb0', map_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero _ hsR_ne)
  -- R is integral over A, so RToL_hom lands in integralClosure A L
  letI : Algebra A R := ((algebraMap B R).comp (algebraMap A B)).toAlgebra
  haveI : IsScalarTower A B R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have hR_int_A : ∀ r : R, RToL_hom r ∈ integralClosure A L := by
    intro r
    have hr : IsIntegral A r := isIntegral_trans (R := A) (A := B) r (Algebra.IsIntegral.isIntegral r)
    obtain ⟨f, hf_monic, hf_ev⟩ := hr
    refine ⟨f, hf_monic, ?_⟩
    have hcomp : RToL_hom.comp (algebraMap A R) = algebraMap A L := by
      refine RingHom.ext fun a => ?_
      change RToL (algebraMap B R (algebraMap A B a)) = algebraMap A L a
      rw [hRToL_alg, ← IsScalarTower.algebraMap_apply A B L]
    change Polynomial.eval₂ (algebraMap A L) (RToL_hom r) f = 0
    rw [← hcomp, ← Polynomial.hom_eval₂ f (algebraMap A R) RToL_hom r]
    simpa [Polynomial.aeval_def] using congr_arg RToL_hom hf_ev
  let emb : R →ₗ[A] integralClosure A L :=
    { toFun := fun r => ⟨RToL_hom r, hR_int_A r⟩
      map_add' := fun r1 r2 => by ext; exact map_add RToL_hom r1 r2
      map_smul' := fun a r => by
        apply Subtype.ext
        change RToL_hom (a • r) = a • RToL_hom r
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        change RToL (algebraMap B R (algebraMap A B a)) = algebraMap A L a
        rw [hRToL_alg, ← IsScalarTower.algebraMap_apply A B L] }
  have hemb_inj : Function.Injective emb := fun r1 r2 h =>
    hRToL_inj (congr_arg Subtype.val h)
  have hnoeth_R : IsNoetherian A R :=
    isNoetherian_of_ker_bot emb (LinearMap.ker_eq_bot_of_injective hemb_inj)
  have hfin_AR : Module.Finite A R := Module.IsNoetherian.finite A R
  exact Module.Finite.of_restrictScalars_finite A B R

end EmmyNoether


/-! ### Section 2A: Graded ring structure on a quotient by a homogeneous ideal -/

section GradedQuotient

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A)

/-- The `d`-th graded piece of `A ⧸ I` is the image of `𝒜 d` under the quotient map. -/
def quotGraded (I : Ideal A) (d : ℕ) : Submodule R (A ⧸ I) :=
  (𝒜 d).map (Ideal.Quotient.mkₐ R I).toLinearMap

lemma mem_quotGraded_iff (I : Ideal A) (d : ℕ) (x : A ⧸ I) :
    x ∈ quotGraded 𝒜 I d ↔ ∃ a ∈ 𝒜 d, Ideal.Quotient.mk I a = x :=
  Iff.rfl

instance quotGraded_gmonoid [SetLike.GradedMonoid 𝒜] (I : Ideal A) :
    SetLike.GradedMonoid (quotGraded 𝒜 I) where
  one_mem := ⟨1, SetLike.GradedOne.one_mem, rfl⟩
  mul_mem := by
    rintro i j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, SetLike.GradedMul.mul_mem ha hb, rfl⟩

/-- When `I` is homogeneous with respect to `𝒜`, `quotGraded 𝒜 I` is a `GradedAlgebra`. -/
noncomputable def quotGradedAlgebra [GradedAlgebra 𝒜] (I : Ideal A) (hI : I.IsHomogeneous 𝒜) :
    GradedAlgebra (quotGraded 𝒜 I) := by
  classical
  have hind : iSupIndep (quotGraded 𝒜 I) := by
    rw [iSupIndep_def]
    intro d
    rw [Submodule.disjoint_def]
    intro x hx_d hx_rest
    rcases hx_d with ⟨a, ha, rfl⟩
    have hmem_span : Ideal.Quotient.mk I a ∈
        Submodule.span R (⋃ j, ⋃ (_ : j ≠ d), (quotGraded 𝒜 I j : Set (A ⧸ I))) := by
      have heq : (⨆ j, ⨆ (_ : j ≠ d), quotGraded 𝒜 I j) =
          Submodule.span R (⋃ j, ⋃ (_ : j ≠ d), (quotGraded 𝒜 I j : Set (A ⧸ I))) := by
        rw [← Submodule.iSup_span]
        refine iSup_congr fun j => ?_
        rw [← Submodule.iSup_span]
        refine iSup_congr fun _ => ?_
        exact (Submodule.span_eq _).symm
      exact heq ▸ hx_rest
    have hlift : ∀ y ∈ Submodule.span R (⋃ j, ⋃ (_ : j ≠ d), (quotGraded 𝒜 I j : Set (A ⧸ I))),
        ∃ b : A, Ideal.Quotient.mk I b = y ∧ GradedRing.proj 𝒜 d b = 0 := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · intro z hz
        simp only [Set.mem_iUnion, SetLike.mem_coe] at hz
        rcases hz with ⟨j, hjd, b, hb, rfl⟩
        refine ⟨b, rfl, ?_⟩
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hb hjd]
      · exact ⟨0, map_zero _, map_zero _⟩
      · rintro y1 y2 _ _ ⟨b1, rfl, hb1⟩ ⟨b2, rfl, hb2⟩
        exact ⟨b1 + b2, map_add _ _ _, by rw [map_add, hb1, hb2, add_zero]⟩
      · rintro r y1 _ ⟨b1, rfl, hb1⟩
        refine ⟨r • b1, ?_, ?_⟩
        · change Ideal.Quotient.mkₐ R I (r • b1) = r • Ideal.Quotient.mkₐ R I b1
          exact map_smul _ r b1
        · change GradedAlgebra.proj 𝒜 d (r • b1) = 0
          rw [map_smul, show GradedAlgebra.proj 𝒜 d b1 = 0 from hb1, smul_zero]
    obtain ⟨b, hb_eq, hb_proj⟩ := hlift _ hmem_span
    have hsub : a - b ∈ I := Ideal.Quotient.eq.mp hb_eq.symm
    have hproj_mem : GradedRing.proj 𝒜 d (a - b) ∈ I := hI d hsub
    have hproj_a : GradedRing.proj 𝒜 d a = a := by
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 ha]
    rw [map_sub, hproj_a, hb_proj, sub_zero] at hproj_mem
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hproj_mem
  have hsup : ⨆ d, quotGraded 𝒜 I d = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← DirectSum.sum_support_decompose 𝒜 a, map_sum]
    refine Submodule.sum_mem _ fun d _ => ?_
    exact Submodule.mem_iSup_of_mem d ⟨_, (DirectSum.decompose 𝒜 a d).2, rfl⟩
  have his : DirectSum.IsInternal (quotGraded 𝒜 I) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨hind, hsup⟩
  exact DirectSum.IsInternal.gradedAlgebra his

end GradedQuotient

section MvPolyQuotient

/-- Homogeneity criterion for ideals of `MvPolynomial σ B` in terms of `homogeneousComponent`. -/
lemma mvPoly_isHomogeneous_of_comp {B : Type*} [CommRing B] {σ : Type*}
    (I : Ideal (MvPolynomial σ B))
    (hI : ∀ d, ∀ p ∈ I, MvPolynomial.homogeneousComponent d p ∈ I) :
    letI := MvPolynomial.gradedAlgebra (σ := σ) (R := B)
    I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ B) := by
  let : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ B) := MvPolynomial.gradedAlgebra
  intro d p hp
  have hproj : ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule σ B) p d) : MvPolynomial σ B) =
      MvPolynomial.homogeneousComponent d p :=
    MvPolynomial.decomposition.decompose'_apply p d
  rw [hproj]
  exact hI d p hp

noncomputable def mvPolyQuotGradedAlgebra {B : Type*} [CommRing B] {σ : Type*}
    (I : Ideal (MvPolynomial σ B))
    (hI : ∀ d, ∀ p ∈ I, MvPolynomial.homogeneousComponent d p ∈ I) :
    GradedAlgebra (quotGraded (MvPolynomial.homogeneousSubmodule σ B) I) := by
  letI := MvPolynomial.gradedAlgebra (σ := σ) (R := B)
  exact quotGradedAlgebra (MvPolynomial.homogeneousSubmodule σ B) I
    (mvPoly_isHomogeneous_of_comp I hI)

lemma quotGraded_finiteType_of_mvPolynomial
    {B : Type u} [CommRing B] {σ : Type*} [Fintype σ]
    (I : Ideal (MvPolynomial σ B))
    (hI : ∀ d, ∀ p ∈ I, MvPolynomial.homogeneousComponent d p ∈ I) :
    letI := mvPolyQuotGradedAlgebra I hI
    Algebra.FiniteType (quotGraded (MvPolynomial.homogeneousSubmodule σ B) I 0)
      (MvPolynomial σ B ⧸ I) := by
  classical
  letI := mvPolyQuotGradedAlgebra I hI
  refine ⟨⟨Finset.univ.image (fun s : σ => Ideal.Quotient.mk I (MvPolynomial.X s)), ?_⟩⟩
  rw [eq_top_iff]
  intro x hx_top
  clear hx_top
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C b =>
    have hb0 : Ideal.Quotient.mk I (MvPolynomial.C b) ∈
        quotGraded (MvPolynomial.homogeneousSubmodule σ B) I 0 :=
      ⟨MvPolynomial.C b, MvPolynomial.isHomogeneous_C σ b, rfl⟩
    exact Subalgebra.algebraMap_mem _
      (⟨Ideal.Quotient.mk I (MvPolynomial.C b), hb0⟩ :
        quotGraded (MvPolynomial.homogeneousSubmodule σ B) I 0)
  | add p1 p2 h1 h2 =>
    rw [map_add]
    exact Subalgebra.add_mem _ h1 h2
  | mul_X p1 s h1 =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ h1 (Algebra.subset_adjoin ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)

lemma quotGraded_irrelevant_le_span_X
    {B : Type u} [CommRing B] {σ : Type*}
    (I : Ideal (MvPolynomial σ B))
    (hI : ∀ d, ∀ p ∈ I, MvPolynomial.homogeneousComponent d p ∈ I) :
    letI := mvPolyQuotGradedAlgebra I hI
    (HomogeneousIdeal.irrelevant (quotGraded (MvPolynomial.homogeneousSubmodule σ B) I)).toIdeal ≤
      Ideal.span (Set.range (fun s : σ => Ideal.Quotient.mk I (MvPolynomial.X s))) := by
  classical
  letI := mvPolyQuotGradedAlgebra I hI
  intro x hx
  have hx0 : GradedRing.projZeroRingHom (quotGraded (MvPolynomial.homogeneousSubmodule σ B) I) x = 0 :=
    (HomogeneousIdeal.mem_irrelevant_iff _ _).mp hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hp_sub : p - MvPolynomial.C (p.coeff 0) ∈
      Ideal.span (Set.range (MvPolynomial.X (R := B))) := by
    have hsum : p - MvPolynomial.C (p.coeff 0) =
        ∑ m ∈ p.support.erase 0, MvPolynomial.monomial m (p.coeff m) := by
      have has := MvPolynomial.as_sum p
      by_cases h0 : (0 : σ →₀ ℕ) ∈ p.support
      · rw [← Finset.add_sum_erase _ _ h0, MvPolynomial.monomial_zero'] at has
        calc p - MvPolynomial.C (p.coeff 0)
            = (MvPolynomial.C (p.coeff 0) +
                ∑ m ∈ p.support.erase 0, MvPolynomial.monomial m (p.coeff m)) -
                MvPolynomial.C (p.coeff 0) := by rw [← has]
          _ = ∑ m ∈ p.support.erase 0, MvPolynomial.monomial m (p.coeff m) := add_sub_cancel_left _ _
      · rw [Finset.erase_eq_of_notMem h0, MvPolynomial.notMem_support_iff.mp h0, map_zero, sub_zero]
        exact has
    rw [hsum]
    refine Ideal.sum_mem _ fun m hm => ?_
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    obtain ⟨s, hs⟩ : ∃ s : σ, 0 < m s := by
      by_contra hall
      push Not at hall
      apply hm0
      ext s
      exact Nat.eq_zero_of_le_zero (hall s)
    have hmul : MvPolynomial.monomial m (p.coeff m) =
        MvPolynomial.monomial (m - Finsupp.single s 1) (p.coeff m) * MvPolynomial.X s := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      refine congr_arg (fun e => MvPolynomial.monomial e (p.coeff m)) ?_
      refine Finsupp.ext fun t => ?_
      by_cases ht : t = s
      · subst ht; simp [Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_apply, Ne.symm ht]
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨s, rfl⟩)
  have hmk_sub_irr : Ideal.Quotient.mk I (p - MvPolynomial.C (p.coeff 0)) ∈
      (HomogeneousIdeal.irrelevant (quotGraded (MvPolynomial.homogeneousSubmodule σ B) I)).toIdeal := by
    have hspan_le : Ideal.span (Set.range (fun s : σ => Ideal.Quotient.mk I (MvPolynomial.X s))) ≤
        (HomogeneousIdeal.irrelevant (quotGraded (MvPolynomial.homogeneousSubmodule σ B) I)).toIdeal := by
      rw [Ideal.span_le]
      rintro _ ⟨s, rfl⟩
      change Ideal.Quotient.mk I (MvPolynomial.X s) ∈ HomogeneousIdeal.irrelevant _
      rw [HomogeneousIdeal.mem_irrelevant_iff]
      have hs1 : Ideal.Quotient.mk I (MvPolynomial.X s) ∈
          quotGraded (MvPolynomial.homogeneousSubmodule σ B) I 1 :=
        ⟨MvPolynomial.X s, MvPolynomial.isHomogeneous_X B s, rfl⟩
      exact DirectSum.decompose_of_mem_ne (quotGraded (MvPolynomial.homogeneousSubmodule σ B) I)
        hs1 (one_ne_zero : (1 : ℕ) ≠ 0)
    apply hspan_le
    have : Ideal.Quotient.mk I (p - MvPolynomial.C (p.coeff 0)) ∈
        Ideal.map (Ideal.Quotient.mk I) (Ideal.span (Set.range (MvPolynomial.X (R := B)))) :=
      Ideal.mem_map_of_mem _ hp_sub
    rwa [Ideal.map_span, ← Set.range_comp] at this
  have hC0 : Ideal.Quotient.mk I (MvPolynomial.C (p.coeff 0)) = 0 := by
    have hmem0 : Ideal.Quotient.mk I (MvPolynomial.C (p.coeff 0)) ∈
        quotGraded (MvPolynomial.homogeneousSubmodule σ B) I 0 :=
      ⟨MvPolynomial.C (p.coeff 0), MvPolynomial.isHomogeneous_C σ _, rfl⟩
    have hproj0 : GradedRing.projZeroRingHom (quotGraded (MvPolynomial.homogeneousSubmodule σ B) I)
        (Ideal.Quotient.mk I (MvPolynomial.C (p.coeff 0))) =
        Ideal.Quotient.mk I (MvPolynomial.C (p.coeff 0)) := by
      rw [GradedRing.projZeroRingHom_apply]
      exact DirectSum.decompose_of_mem_same (quotGraded (MvPolynomial.homogeneousSubmodule σ B) I)
        (i := (0 : ℕ)) hmem0
    have hproj_sub : GradedRing.projZeroRingHom (quotGraded (MvPolynomial.homogeneousSubmodule σ B) I)
        (Ideal.Quotient.mk I (p - MvPolynomial.C (p.coeff 0))) = 0 :=
      (HomogeneousIdeal.mem_irrelevant_iff _ _).mp hmk_sub_irr
    rw [map_sub, map_sub, hx0, hproj0, zero_sub, neg_eq_zero] at hproj_sub
    exact hproj_sub
  have hpeq : Ideal.Quotient.mk I p = Ideal.Quotient.mk I (p - MvPolynomial.C (p.coeff 0)) := by
    rw [map_sub, hC0, sub_zero]
  rw [hpeq]
  have : Ideal.Quotient.mk I (p - MvPolynomial.C (p.coeff 0)) ∈
      Ideal.map (Ideal.Quotient.mk I) (Ideal.span (Set.range (MvPolynomial.X (R := B)))) :=
    Ideal.mem_map_of_mem _ hp_sub
  rwa [Ideal.map_span, ← Set.range_comp] at this

end MvPolyQuotient

/-! ### Section 2B: Finite affine cover and primary decomposition data -/

/-- Bundled finite affine open cover of `X` over `Spec k`, with surjections from polynomial rings
with `n i ≥ 1` variables. -/
structure CoverData (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) where
  r : ℕ
  hr : 0 < r
  U : Fin r → X.Opens
  hU : ∀ i, IsAffineOpen (U i)
  hU_ne : ∀ i, Nonempty (U i)
  hU_cover : ⨆ i, U i = ⊤
  n : Fin r → ℕ
  hn : ∀ i, 1 ≤ n i
  ψ : ∀ i, MvPolynomial (Fin (n i)) k →+* Γ(X, U i)
  hψ_surj : ∀ i, Function.Surjective (ψ i)
  hψ_k : ∀ i (c : k), ψ i (MvPolynomial.C c) =
    (f.appLE ⊤ (U i) le_top) ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)

lemma exists_coverData (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [Nonempty X] :
    Nonempty (CoverData k X f) := by
  classical
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  have hcover_pt : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := by
    intro x
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨U, hU, hxU⟩
  choose U_pt hU_pt hxU_pt using hcover_pt
  have huniv : (Set.univ : Set X) ⊆ ⋃ x : X, (U_pt x : Set X) := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, hxU_pt x⟩
  obtain ⟨t, ht⟩ := CompactSpace.isCompact_univ.elim_finite_subcover (fun x : X => (U_pt x : Set X))
    (fun x => (U_pt x).isOpen) huniv
  have ht_ne : t.Nonempty := by
    obtain ⟨x0⟩ := ‹Nonempty X›
    have hx0 : x0 ∈ ⋃ x ∈ t, (U_pt x : Set X) := ht (Set.mem_univ x0)
    simp only [Set.mem_iUnion] at hx0
    rcases hx0 with ⟨x, hxt, _⟩
    exact ⟨x, hxt⟩
  let r : ℕ := t.card
  have hr : 0 < r := Finset.card_pos.mpr ht_ne
  let e : Fin r ≃ t := (t.equivFin).symm
  let U : Fin r → X.Opens := fun i => U_pt (e i).1
  have hU : ∀ i, IsAffineOpen (U i) := fun i => hU_pt (e i).1
  have hU_ne : ∀ i, Nonempty (U i) := fun i => ⟨⟨(e i).1, hxU_pt (e i).1⟩⟩
  have hU_cover : ⨆ i, U i = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    have hx := ht (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨y, hyt, hxy⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨e.symm ⟨y, hyt⟩, by simpa [U] using hxy⟩
  have hsurj_each : ∀ i : Fin r, ∃ (m : ℕ), 1 ≤ m ∧
      ∃ (ψ : MvPolynomial (Fin m) k →+* Γ(X, U i)), Function.Surjective ψ ∧
        ∀ c : k, ψ (MvPolynomial.C c) =
          (f.appLE ⊤ (U i) le_top) ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) := by
    intro i
    have hft_app : (f.appLE ⊤ (U i) le_top).hom.FiniteType :=
      f.finiteType_appLE (isAffineOpen_top _) (hU i) (by simp)
    let kToA : k →+* Γ(X, U i) :=
      (f.appLE ⊤ (U i) le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    have hkToA_ft : kToA.FiniteType := by
      have h1 : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).FiniteType :=
        RingHom.FiniteType.of_surjective _
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2
      exact hft_app.comp h1
    let : Algebra k Γ(X, U i) := kToA.toAlgebra
    have hft_alg : Algebra.FiniteType k Γ(X, U i) := RingHom.finiteType_algebraMap.mp hkToA_ft
    obtain ⟨m0, φ0, hφ0_surj⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft_alg
    let pad : MvPolynomial (Fin (m0 + 1)) k →+* MvPolynomial (Fin m0) k :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun j : Fin (m0 + 1) => if h : j.1 < m0 then MvPolynomial.X ⟨j.1, h⟩ else 0)
    have hpad_surj : Function.Surjective pad := by
      intro p
      refine ⟨MvPolynomial.rename Fin.castSucc p, ?_⟩
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.rename_C]
        exact MvPolynomial.eval₂_C _ _ c
      | add p1 p2 h1 h2 =>
        rw [map_add, map_add, h1, h2]
      | mul_X p1 j h1 =>
        rw [map_mul, map_mul, h1, MvPolynomial.rename_X]
        congr 1
        rw [show pad (MvPolynomial.X (Fin.castSucc j)) = _ from MvPolynomial.eval₂_X _ _ _]
        simp [j.2]
    refine ⟨m0 + 1, Nat.succ_le_succ (Nat.zero_le _), φ0.toRingHom.comp pad,
      hφ0_surj.comp hpad_surj, fun c => ?_⟩
    change φ0 (pad (MvPolynomial.C c)) = kToA c
    rw [show pad (MvPolynomial.C c) = MvPolynomial.C c from MvPolynomial.eval₂_C _ _ c]
    exact φ0.commutes c
  choose n hn ψ hψ_surj hψ_k using hsurj_each
  exact ⟨⟨r, hr, U, hU, hU_ne, hU_cover, n, hn, ψ, hψ_surj, hψ_k⟩⟩

/-- Helper: for a primary ideal `q : Ideal R` and `a ∉ q.radical`, the map
`R ⧸ q → Localization.Away (Ideal.Quotient.mk q a)` is injective. -/
lemma quotient_to_away_injective_of_isPrimary {R : Type*} [CommRing R] {q : Ideal R}
    (hq : q.IsPrimary) {a : R} (ha : a ∉ q.radical) :
    Function.Injective (algebraMap (R ⧸ q) (Localization.Away (Ideal.Quotient.mk q a))) := by
  refine IsLocalization.injective (M := Submonoid.powers (Ideal.Quotient.mk q a))
    (Localization.Away (Ideal.Quotient.mk q a)) ?_
  rintro _ ⟨n, rfl⟩
  rw [mem_nonZeroDivisors_iff]
  have hleft : ∀ y : R ⧸ q, (Ideal.Quotient.mk q a) ^ n * y = 0 → y = 0 := by
    intro y hy
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hy
    have hprime : q.radical.IsPrime := Ideal.isPrime_radical hq
    rcases hq.2 (r := a ^ n) (x := b) hy with hb | ⟨m, hm⟩
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr hb
    · exfalso
      have hmem_rad : a ^ n ∈ q.radical :=
        ⟨m, by simpa using hm (Submodule.smul_mem_pointwise_smul (1 : R) _ _ trivial)⟩
      exact ha (hprime.mem_of_pow_mem n hmem_rad)
  exact ⟨hleft, fun y hy => hleft y (by rwa [mul_comm])⟩

/-- Primary decomposition data attached to `CoverData`. -/
structure PrimaryData {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of k)} (D : CoverData k X f) where
  Q : ∀ l : Fin D.r, Finset (Ideal Γ(X, D.U l))
  hQ_inf : ∀ l, (Q l).inf id = ⊥
  hQ_prim : ∀ l, ∀ q ∈ Q l, q.IsPrimary
  a_elem : ∀ (l : Fin D.r) (q : { q : Ideal Γ(X, D.U l) // q ∈ Q l }), Γ(X, D.U l)
  ha_notMem : ∀ l q, a_elem l q ∉ q.1.radical
  ha_le : ∀ l q (i : Fin D.r),
    (D.U l).ι ((D.hU l).isoSpec.inv ⟨q.1.radical, Ideal.isPrime_radical (hQ_prim l q.1 q.2)⟩) ∈ D.U i →
    X.basicOpen (a_elem l q) ≤ D.U i

lemma exists_primaryData {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of k)} (D : CoverData k X f) :
    Nonempty (PrimaryData D) := by
  classical
  have hQ_ex : ∀ l : Fin D.r, ∃ Q : Finset (Ideal Γ(X, D.U l)),
      Q.inf id = ⊥ ∧ ∀ q ∈ Q, q.IsPrimary := by
    intro l
    have hnoeth : IsNoetherianRing Γ(X, D.U l) :=
      isNoetherianRing_of_surjective _ _ (D.ψ l) (D.hψ_surj l)
    obtain ⟨Q, hQ_inf, hQ_sub⟩ := Submodule.isLasker (R := Γ(X, D.U l)) (M := Γ(X, D.U l)) ⊥
    exact ⟨Q, hQ_inf, fun q hq => hQ_sub hq⟩
  choose Q hQ_inf hQ_prim using hQ_ex
  have ha_ex : ∀ (l : Fin D.r) (q : { q : Ideal Γ(X, D.U l) // q ∈ Q l }),
      ∃ a : Γ(X, D.U l), a ∉ q.1.radical ∧
        ∀ i : Fin D.r,
          (D.U l).ι ((D.hU l).isoSpec.inv ⟨q.1.radical, Ideal.isPrime_radical (hQ_prim l q.1 q.2)⟩) ∈ D.U i →
          X.basicOpen a ≤ D.U i := by
    intro l q
    let pt_spec : PrimeSpectrum Γ(X, D.U l) :=
      ⟨q.1.radical, Ideal.isPrime_radical (hQ_prim l q.1 q.2)⟩
    let pt_U : D.U l := (D.hU l).isoSpec.inv pt_spec
    let ξ : X := (D.U l).ι pt_U
    let W : X.Opens := ⟨⋂ i : { i : Fin D.r // ξ ∈ D.U i }, (D.U i.1 : Set X),
      isOpen_iInter_of_finite fun i => (D.U i.1).isOpen⟩
    have hξW : ξ ∈ W := Set.mem_iInter.mpr fun i => i.2
    obtain ⟨a, ha_leW, hξ_mem⟩ := (D.hU l).exists_basicOpen_le (V := W) ⟨ξ, hξW⟩ pt_U.2
    refine ⟨a, ?_, fun i hi x hx => (Set.mem_iInter.mp (ha_leW hx)) ⟨i, hi⟩⟩
    have hpre : pt_spec ∈ (D.hU l).fromSpec ⁻¹ᵁ X.basicOpen a := by
      change (D.hU l).fromSpec pt_spec ∈ X.basicOpen a
      have hfrom : (D.hU l).fromSpec = (D.hU l).isoSpec.inv ≫ (D.U l).ι := rfl
      rw [hfrom]
      exact hξ_mem
    rw [(D.hU l).fromSpec_preimage_basicOpen a] at hpre
    exact hpre
  choose a_elem ha_notMem ha_le using ha_ex
  exact ⟨⟨Q, hQ_inf, hQ_prim, a_elem, ha_notMem, ha_le⟩⟩

namespace PrimaryData

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
variable {D : CoverData k X f} (PD : PrimaryData D)

/-- The finite index type of all primary pieces across all charts `U l`. -/
abbrev Piece : Type u := Σ l : Fin D.r, { q : Ideal Γ(X, D.U l) // q ∈ PD.Q l }

instance : Fintype PD.Piece := inferInstance

/-- The generic point `ξ p ∈ X` of a primary piece `p`. -/
noncomputable def ξ (p : PD.Piece) : X :=
  (D.U p.1).ι ((D.hU p.1).isoSpec.inv ⟨p.2.1.radical, Ideal.isPrime_radical (PD.hQ_prim p.1 p.2.1 p.2.2)⟩)

lemma ξ_mem_self (p : PD.Piece) : PD.ξ p ∈ D.U p.1 :=
  ((D.hU p.1).isoSpec.inv ⟨p.2.1.radical, Ideal.isPrime_radical (PD.hQ_prim p.1 p.2.1 p.2.2)⟩).2

lemma nonempty_piece : Nonempty PD.Piece := by
  let l0 : Fin D.r := ⟨0, D.hr⟩
  have hne : Nonempty (D.U l0) := D.hU_ne l0
  have hnt : Nontrivial Γ(X, D.U l0) := by
    let x0 : PrimeSpectrum Γ(X, D.U l0) := (D.hU l0).isoSpec.hom hne.some
    exact ⟨⟨0, 1, fun h01 => x0.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (h01 ▸ x0.asIdeal.zero_mem) isUnit_one)⟩⟩
  have hQne : (PD.Q l0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hbot : (⊤ : Ideal Γ(X, D.U l0)) = ⊥ := by
      have := PD.hQ_inf l0
      rwa [hemp, Finset.inf_empty] at this
    exact top_ne_bot hbot
  obtain ⟨q, hq⟩ := hQne
  exact ⟨⟨l0, q, hq⟩⟩

/-- The affine ring `G p = (Γ(X, U l) / q)_{a_elem}` of a primary piece `p`.
Defined as a semireducible `def` (not `abbrev`) so `isDefEq` never unfolds `Localization.Away`. -/
def G (p : PD.Piece) : Type u :=
  Localization.Away (Ideal.Quotient.mk p.2.1 (PD.a_elem p.1 p.2))

noncomputable instance instCommRingG (p : PD.Piece) : CommRing (PD.G p) :=
  inferInstanceAs (CommRing (Localization.Away (Ideal.Quotient.mk p.2.1 (PD.a_elem p.1 p.2))))

noncomputable def quotToG (p : PD.Piece) : (Γ(X, D.U p.1) ⧸ p.2.1) →+* PD.G p :=
  algebraMap (Γ(X, D.U p.1) ⧸ p.2.1) (Localization.Away (Ideal.Quotient.mk p.2.1 (PD.a_elem p.1 p.2)))

lemma quotToG_injective (p : PD.Piece) : Function.Injective (PD.quotToG p) :=
  quotient_to_away_injective_of_isPrimary (PD.hQ_prim p.1 p.2.1 p.2.2) (PD.ha_notMem p.1 p.2)

lemma nontrivial_G (p : PD.Piece) : Nontrivial (PD.G p) := by
  have hnt_q : Nontrivial (Γ(X, D.U p.1) ⧸ p.2.1) :=
    Ideal.Quotient.nontrivial_iff.mpr (PD.hQ_prim p.1 p.2.1 p.2.2).ne_top
  exact (PD.quotToG_injective p).nontrivial

/-- Canonical map `Γ(X, U l) →+* G p` for `p = ⟨l, q⟩`. -/
noncomputable def toG_self (p : PD.Piece) : Γ(X, D.U p.1) →+* PD.G p :=
  (PD.quotToG p).comp (Ideal.Quotient.mk p.2.1)

lemma isUnit_toG_self_a (p : PD.Piece) : IsUnit (PD.toG_self p (PD.a_elem p.1 p.2)) :=
  IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (Ideal.Quotient.mk p.2.1 (PD.a_elem p.1 p.2)))
    (Ideal.Quotient.mk p.2.1 (PD.a_elem p.1 p.2))

/-- Helper for `IsLocalization.Away.lift` from an explicit ring hom. -/
noncomputable def awayLiftHelper {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (a : R) (hf : @IsLocalization.Away R _ a S _ f.toAlgebra)
    (g : R →+* T) (hg : IsUnit (g a)) : S →+* T := by
  letI : Algebra R S := f.toAlgebra
  exact IsLocalization.Away.lift a hg

lemma awayLiftHelper_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (a : R) (hf : @IsLocalization.Away R _ a S _ f.toAlgebra)
    (g : R →+* T) (hg : IsUnit (g a)) :
    (awayLiftHelper f a hf g hg).comp f = g := by
  let : Algebra R S := f.toAlgebra
  refine RingHom.ext fun x => ?_
  exact IsLocalization.Away.lift_eq a hg x

/-- Canonical lift `Γ(X, X.basicOpen (a_elem p)) →+* G p`. -/
noncomputable def locToG (p : PD.Piece) : Γ(X, X.basicOpen (PD.a_elem p.1 p.2)) →+* PD.G p :=
  awayLiftHelper
    (X.presheaf.map (homOfLE (X.basicOpen_le (PD.a_elem p.1 p.2))).op).hom
    (PD.a_elem p.1 p.2)
    ((D.hU p.1).isLocalization_basicOpen (PD.a_elem p.1 p.2))
    (PD.toG_self p) (PD.isUnit_toG_self_a p)

lemma locToG_comp_res (p : PD.Piece) :
    (PD.locToG p).comp (X.presheaf.map (homOfLE (X.basicOpen_le (PD.a_elem p.1 p.2))).op).hom =
      PD.toG_self p :=
  awayLiftHelper_comp _ _ _ _ _

/-- Restriction map `ρ p i : Γ(X, U i) →+* G p` whenever `ξ p ∈ U i`. -/
noncomputable def ρ (p : PD.Piece) (i : Fin D.r) (hi : PD.ξ p ∈ D.U i) :
    Γ(X, D.U i) →+* PD.G p :=
  (PD.locToG p).comp (X.presheaf.map (homOfLE (PD.ha_le p.1 p.2 i hi)).op).hom

lemma ρ_self (p : PD.Piece) : PD.ρ p p.1 (PD.ξ_mem_self p) = PD.toG_self p :=
  PD.locToG_comp_res p

lemma ρ_k (p : PD.Piece) (i : Fin D.r) (hi : PD.ξ p ∈ D.U i) (c : k) :
    PD.ρ p i hi (D.ψ i (MvPolynomial.C c)) =
      PD.toG_self p (D.ψ p.1 (MvPolynomial.C c)) := by
  rw [D.hψ_k i c, D.hψ_k p.1 c, ← PD.ρ_self p]
  simp only [ρ, RingHom.comp_apply]
  congr 1
  have h1 : f.appLE ⊤ (D.U i) le_top ≫
      X.presheaf.map (homOfLE (PD.ha_le p.1 p.2 i hi)).op =
      f.appLE ⊤ (X.basicOpen (PD.a_elem p.1 p.2)) le_top :=
    Scheme.Hom.appLE_map _ _ _
  have h2 : f.appLE ⊤ (D.U p.1) le_top ≫
      X.presheaf.map (homOfLE (PD.ha_le p.1 p.2 p.1 (PD.ξ_mem_self p))).op =
      f.appLE ⊤ (X.basicOpen (PD.a_elem p.1 p.2)) le_top :=
    Scheme.Hom.appLE_map _ _ _
  exact congr_arg (fun m : Γ(Spec (CommRingCat.of k), ⊤) ⟶ Γ(X, X.basicOpen (PD.a_elem p.1 p.2)) =>
    m ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) (h1.trans h2.symm)

/-- On every chart `U l`, the product of `toG_self` over `q ∈ Q l` is injective. -/
lemma injective_toG_self (l : Fin D.r) :
    Function.Injective (fun a : Γ(X, D.U l) =>
      fun q : { q : Ideal Γ(X, D.U l) // q ∈ PD.Q l } => PD.toG_self ⟨l, q⟩ a) := by
  intro a1 a2 h
  suffices a1 - a2 = 0 from sub_eq_zero.mp this
  suffices a1 - a2 ∈ (⊥ : Ideal Γ(X, D.U l)) from Ideal.mem_bot.mp this
  rw [← PD.hQ_inf l, Submodule.mem_finsetInf]
  intro q hq
  have hq_eq : PD.toG_self ⟨l, q, hq⟩ (a1 - a2) = 0 := by
    have h12 : PD.toG_self ⟨l, q, hq⟩ a1 = PD.toG_self ⟨l, q, hq⟩ a2 := congr_fun h ⟨q, hq⟩
    rw [map_sub, h12, sub_self]
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    ((PD.quotToG_injective ⟨l, q, hq⟩) (hq_eq.trans (map_zero _).symm))

/-- If `ξ p ∈ U j`, `ξ p ∉ U i`, and `s : Γ(X, U j)` has `X.basicOpen s ≤ U i`,
then `ρ p j s` is nilpotent in `G p`. -/
lemma isNilpotent_ρ_of_notMem (p : PD.Piece) {i j : Fin D.r}
    (hj : PD.ξ p ∈ D.U j) (hi : PD.ξ p ∉ D.U i)
    {s : Γ(X, D.U j)} (hs : X.basicOpen s ≤ D.U i) :
    IsNilpotent (PD.ρ p j hj s) := by
  let : IsLocalization.Away (PD.a_elem p.1 p.2) Γ(X, X.basicOpen (PD.a_elem p.1 p.2)) :=
    (D.hU p.1).isLocalization_basicOpen (PD.a_elem p.1 p.2)
  let s_loc : Γ(X, X.basicOpen (PD.a_elem p.1 p.2)) :=
    X.presheaf.map (homOfLE (PD.ha_le p.1 p.2 j hj)).op s
  obtain ⟨⟨b, ⟨_, m, rfl⟩⟩, hb⟩ :=
    IsLocalization.surj (Submonoid.powers (PD.a_elem p.1 p.2)) s_loc
  have hres_eq : ∀ r : Γ(X, D.U p.1),
      algebraMap Γ(X, D.U p.1) Γ(X, X.basicOpen (PD.a_elem p.1 p.2)) r =
        X.presheaf.map (homOfLE (X.basicOpen_le (PD.a_elem p.1 p.2))).op r := fun _ => rfl
  have hb_rad : b ∈ p.2.1.radical := by
    by_contra hbn
    have hmem_b : PD.ξ p ∈ X.basicOpen b := by
      have hfrom : (D.hU p.1).fromSpec
          ⟨p.2.1.radical, Ideal.isPrime_radical (PD.hQ_prim p.1 p.2.1 p.2.2)⟩ = PD.ξ p := rfl
      rw [← hfrom]
      change _ ∈ (D.hU p.1).fromSpec ⁻¹ᵁ X.basicOpen b
      rw [(D.hU p.1).fromSpec_preimage_basicOpen b]
      exact hbn
    have hmem_a : PD.ξ p ∈ X.basicOpen (PD.a_elem p.1 p.2) := by
      have hfrom : (D.hU p.1).fromSpec
          ⟨p.2.1.radical, Ideal.isPrime_radical (PD.hQ_prim p.1 p.2.1 p.2.2)⟩ = PD.ξ p := rfl
      rw [← hfrom]
      change _ ∈ (D.hU p.1).fromSpec ⁻¹ᵁ X.basicOpen (PD.a_elem p.1 p.2)
      rw [(D.hU p.1).fromSpec_preimage_basicOpen (PD.a_elem p.1 p.2)]
      exact PD.ha_notMem p.1 p.2
    have hmem_s : PD.ξ p ∈ X.basicOpen s := by
      have hgerm : X.presheaf.germ (D.U j) (PD.ξ p) hj s *
          X.presheaf.germ (D.U p.1) (PD.ξ p) (PD.ξ_mem_self p) (PD.a_elem p.1 p.2 ^ m) =
          X.presheaf.germ (D.U p.1) (PD.ξ p) (PD.ξ_mem_self p) b := by
        have hgerm_eq := congr_arg
          (X.presheaf.germ (X.basicOpen (PD.a_elem p.1 p.2)) (PD.ξ p) hmem_a) hb
        rw [map_mul] at hgerm_eq
        change X.presheaf.germ _ (PD.ξ p) hmem_a
            (X.presheaf.map (homOfLE (PD.ha_le p.1 p.2 j hj)).op s) *
            X.presheaf.germ _ (PD.ξ p) hmem_a
              (X.presheaf.map (homOfLE (X.basicOpen_le (PD.a_elem p.1 p.2))).op (PD.a_elem p.1 p.2 ^ m)) =
            X.presheaf.germ _ (PD.ξ p) hmem_a
              (X.presheaf.map (homOfLE (X.basicOpen_le (PD.a_elem p.1 p.2))).op b) at hgerm_eq
        rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply,
          TopCat.Presheaf.germ_res_apply] at hgerm_eq
        exact hgerm_eq
      have hunit_b : IsUnit (X.presheaf.germ (D.U p.1) (PD.ξ p) (PD.ξ_mem_self p) b) :=
        (Scheme.mem_basicOpen X b (PD.ξ p) (PD.ξ_mem_self p)).mp hmem_b
      refine (Scheme.mem_basicOpen X s (PD.ξ p) hj).mpr ?_
      have hunit : IsUnit (X.presheaf.germ (D.U j) (PD.ξ p) hj s *
          X.presheaf.germ (D.U p.1) (PD.ξ p) (PD.ξ_mem_self p) (PD.a_elem p.1 p.2 ^ m)) := by
        rw [hgerm]; exact hunit_b
      exact isUnit_of_mul_isUnit_left hunit
    exact hi (hs hmem_s)
  obtain ⟨N, hN⟩ := hb_rad
  refine ⟨N, ?_⟩
  have hmul : PD.ρ p j hj s * (PD.toG_self p (PD.a_elem p.1 p.2)) ^ m = PD.toG_self p b := by
    have h1 := congr_arg (PD.locToG p) hb
    rw [map_mul] at h1
    change PD.locToG p s_loc *
        PD.locToG p (X.presheaf.map (homOfLE (X.basicOpen_le (PD.a_elem p.1 p.2))).op (PD.a_elem p.1 p.2 ^ m)) =
      PD.locToG p (X.presheaf.map (homOfLE (X.basicOpen_le (PD.a_elem p.1 p.2))).op b) at h1
    have h2 : ∀ r : Γ(X, D.U p.1),
        PD.locToG p (X.presheaf.map (homOfLE (X.basicOpen_le (PD.a_elem p.1 p.2))).op r) =
          PD.toG_self p r :=
      fun r => RingHom.congr_fun (PD.locToG_comp_res p) r
    rw [h2, h2, map_pow] at h1
    exact h1
  have hpow : (PD.ρ p j hj s) ^ N * ((PD.toG_self p (PD.a_elem p.1 p.2)) ^ m) ^ N = 0 := by
    rw [← mul_pow, hmul, ← map_pow, toG_self, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr hN, map_zero]
  have hu : IsUnit (((PD.toG_self p (PD.a_elem p.1 p.2)) ^ m) ^ N) :=
    ((PD.isUnit_toG_self_a p).pow m).pow N
  exact hu.mul_left_eq_zero.mp hpow

/-! ### Section 2C: Segre coordinates, `I_W`, `I_Z`, and Master Injectivity -/

/-- The Segre multi-index set `J = Π i : Fin r, Fin (n i + 1)`. -/
abbrev SegreIdx (D : CoverData k X f) : Type := ∀ i : Fin D.r, Fin (D.n i + 1)

/-- The Segre homogeneous coordinate ring `P_W = k[w_α | α ∈ J]`. -/
abbrev PW (D : CoverData k X f) : Type u := MvPolynomial (SegreIdx D) k

/-- Individual projective coordinate `z_{i, m}` on the piece `G p`. -/
noncomputable def zCoord (p : PD.Piece) (i : Fin D.r) (m : Fin (D.n i + 1)) : PD.G p := by
  classical
  exact if hi : PD.ξ p ∈ D.U i then
    if h0 : m.1 = 0 then 1
    else PD.ρ p i hi (D.ψ i (MvPolynomial.X ⟨m.1 - 1, by omega⟩))
  else
    if m.1 = 1 then 1 else 0

/-- The base index `β₀ p ∈ J` where `zCoord p i (β₀ p i) = 1` for every `i`. -/
noncomputable def baseIdx (p : PD.Piece) : SegreIdx D := by
  classical
  intro i
  exact if PD.ξ p ∈ D.U i then 0 else ⟨1, Nat.succ_lt_succ (D.hn i)⟩

lemma zCoord_baseIdx (p : PD.Piece) (i : Fin D.r) : PD.zCoord p i (PD.baseIdx p i) = 1 := by
  classical
  unfold zCoord baseIdx
  split_ifs with hi h0 h1
  · rfl
  · exfalso; simp [hi] at h0
  · rfl
  · exfalso; simp [hi] at h1

lemma zCoord_zero_of_notMem (p : PD.Piece) {i : Fin D.r} (hi : PD.ξ p ∉ D.U i) :
    PD.zCoord p i 0 = 0 := by
  classical
  simp [zCoord, hi]

lemma zCoord_succ_of_mem (p : PD.Piece) {i : Fin D.r} (hi : PD.ξ p ∈ D.U i) (m : Fin (D.n i)) :
    PD.zCoord p i m.succ = PD.ρ p i hi (D.ψ i (MvPolynomial.X m)) := by
  classical
  simp [zCoord, hi]

lemma zCoord_zero_of_mem (p : PD.Piece) {i : Fin D.r} (hi : PD.ξ p ∈ D.U i) :
    PD.zCoord p i 0 = 1 := by
  classical
  simp [zCoord, hi]

/-- The Segre evaluation homomorphism `θ p : P_W →+* G p`. -/
noncomputable def θ (p : PD.Piece) : PW D →+* PD.G p :=
  MvPolynomial.eval₂Hom
    ((PD.toG_self p).comp ((D.ψ p.1).comp MvPolynomial.C))
    (fun α : SegreIdx D => ∏ i : Fin D.r, PD.zCoord p i (α i))

lemma θ_X (p : PD.Piece) (α : SegreIdx D) :
    PD.θ p (MvPolynomial.X α) = ∏ i : Fin D.r, PD.zCoord p i (α i) :=
  MvPolynomial.eval₂_X _ _ α

lemma θ_C (p : PD.Piece) (c : k) :
    PD.θ p (MvPolynomial.C c) = PD.toG_self p (D.ψ p.1 (MvPolynomial.C c)) :=
  MvPolynomial.eval₂_C _ _ c

lemma θ_baseIdx (p : PD.Piece) : PD.θ p (MvPolynomial.X (PD.baseIdx p)) = 1 := by
  rw [θ_X]
  exact Finset.prod_eq_one fun i _ => PD.zCoord_baseIdx p i

lemma θ_X_eq_zero_of_notMem (p : PD.Piece) {i : Fin D.r} (hi : PD.ξ p ∉ D.U i)
    {α : SegreIdx D} (hα : α i = 0) : PD.θ p (MvPolynomial.X α) = 0 := by
  rw [θ_X]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [hα]
  exact PD.zCoord_zero_of_notMem p hi

/-- The Segre quadratic ideal `I_W ⊆ P_W` generated by coordinate swaps. -/
noncomputable def I_W (D : CoverData k X f) : Ideal (PW D) :=
  Ideal.span { p : PW D | ∃ (α β : SegreIdx D) (i : Fin D.r),
    p = MvPolynomial.X α * MvPolynomial.X β -
        MvPolynomial.X (Function.update α i (β i)) * MvPolynomial.X (Function.update β i (α i)) }

lemma I_W_le_ker_θ (p : PD.Piece) : I_W D ≤ RingHom.ker (PD.θ p) := by
  rw [I_W, Ideal.span_le]
  rintro _ ⟨α, β, i, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, map_mul, θ_X, θ_X, θ_X, θ_X,
    sub_eq_zero, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj; rw [Function.update_self, Function.update_self, mul_comm]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]

lemma homogeneousComponent_X_mul {σ R : Type*} [CommRing R] (d : ℕ) (s : σ) (F : MvPolynomial σ R) :
    MvPolynomial.homogeneousComponent d (MvPolynomial.X s * F) =
      if d = 0 then 0 else MvPolynomial.X s * MvPolynomial.homogeneousComponent (d - 1) F := by
  induction F using MvPolynomial.induction_on' with
  | monomial m c =>
    have hmul : MvPolynomial.X s * MvPolynomial.monomial m c =
        MvPolynomial.monomial (Finsupp.single s 1 + m) c := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    rw [hmul, MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial c rfl),
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial c rfl)]
    have hdeg : (Finsupp.single s 1 + m).degree = m.degree + 1 := by
      rw [map_add, Finsupp.degree_single, add_comm]
    rw [hdeg]
    split_ifs <;> first | omega | (rw [mul_zero]) | (rw [← hmul]) | rfl
  | add F1 F2 h1 h2 =>
    rw [mul_add, map_add, map_add, h1, h2]
    split_ifs <;> simp [mul_add]

/-- The homogeneous ideal `I_Z ⊆ P_W` of polynomials whose homogeneous components all vanish
under `θ p` for all pieces `p`. -/
noncomputable def I_Z : Ideal (PW D) where
  carrier := { F : PW D | ∀ (d : ℕ) (p : PD.Piece), PD.θ p (MvPolynomial.homogeneousComponent d F) = 0 }
  add_mem' := fun ha hb d p => by rw [map_add, map_add, ha d p, hb d p, add_zero]
  zero_mem' := fun d p => by simp
  smul_mem' := by
    intro G F hF
    rw [smul_eq_mul]
    induction G using MvPolynomial.induction_on with
    | C c =>
      intro d p
      rw [MvPolynomial.homogeneousComponent_C_mul, map_mul, hF d p, mul_zero]
    | add G1 G2 h1 h2 =>
      intro d p
      rw [add_mul, map_add, map_add, h1 d p, h2 d p, add_zero]
    | mul_X G1 α h1 =>
      intro d p
      rw [show (G1 * MvPolynomial.X α) * F = MvPolynomial.X α * (G1 * F) by ring,
        homogeneousComponent_X_mul]
      split_ifs with hd
      · exact map_zero _
      · rw [map_mul, h1 (d - 1) p, mul_zero]

lemma I_Z_comp_mem (d : ℕ) {F : PW D} (hF : F ∈ PD.I_Z) :
    MvPolynomial.homogeneousComponent d F ∈ PD.I_Z := by
  intro n p
  rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.homogeneousComponent_mem d F)]
  split_ifs with hnd
  · exact hF d p
  · exact map_zero _

lemma I_Z_mem_of_isHomogeneous {F : PW D} {d : ℕ} (hF : F.IsHomogeneous d) :
    F ∈ PD.I_Z ↔ ∀ p : PD.Piece, PD.θ p F = 0 := by
  constructor
  · intro h p
    have := h d p
    rwa [MvPolynomial.homogeneousComponent_eq_self hF] at this
  · intro h n p
    rw [MvPolynomial.homogeneousComponent_of_mem hF]
    split_ifs
    · exact h p
    · exact map_zero _

lemma I_W_le_I_Z : I_W D ≤ PD.I_Z := by
  rw [I_W, Ideal.span_le]
  rintro _ ⟨α, β, i, rfl⟩
  have hhom : (MvPolynomial.X α * MvPolynomial.X β -
      MvPolynomial.X (Function.update α i (β i)) *
      MvPolynomial.X (Function.update β i (α i)) : PW D).IsHomogeneous 2 :=
    ((MvPolynomial.isHomogeneous_X k α).mul (MvPolynomial.isHomogeneous_X k β)).sub
      ((MvPolynomial.isHomogeneous_X k _).mul (MvPolynomial.isHomogeneous_X k _))
  exact (PD.I_Z_mem_of_isHomogeneous hhom).mpr fun p =>
    PD.I_W_le_ker_θ p (Ideal.subset_span ⟨α, β, i, rfl⟩)

lemma I_Z_deg0_eq_zero {c : k} (hc : MvPolynomial.C c ∈ PD.I_Z) : c = 0 := by
  obtain ⟨p0⟩ := PD.nonempty_piece
  have hnt : Nontrivial (PD.G p0) := PD.nontrivial_G p0
  have h0 : PD.θ p0 (MvPolynomial.C c) = 0 :=
    (PD.I_Z_mem_of_isHomogeneous (MvPolynomial.isHomogeneous_C _ c)).mp hc p0
  by_contra hc0
  have hu : IsUnit (PD.θ p0 (MvPolynomial.C c)) := by
    refine isUnit_iff_exists_inv.mpr ⟨PD.θ p0 (MvPolynomial.C c⁻¹), ?_⟩
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc0, map_one, map_one]
  rw [h0] at hu
  exact not_isUnit_zero hu

/-- The graded ring `P_W ⧸ I_Z` with its quotient grading. -/
abbrev SZ (PD : PrimaryData D) : Type u := PW D ⧸ PD.I_Z

noncomputable def 𝒜_Z : ℕ → Submodule k (SZ PD) :=
  quotGraded (MvPolynomial.homogeneousSubmodule (SegreIdx D) k) PD.I_Z

noncomputable def gradedAlgebra_Z : GradedAlgebra PD.𝒜_Z :=
  mvPolyQuotGradedAlgebra PD.I_Z (fun d _ hF => PD.I_Z_comp_mem d hF)

/-- For each piece `p`, `θ p : P_W →+* G p` factors through `SZ = P_W ⧸ I_Z`. -/
noncomputable def θQuot (p : PD.Piece) : SZ PD →+* PD.G p :=
  Ideal.Quotient.lift PD.I_Z (PD.θ p) fun F hF => by
    rw [← MvPolynomial.sum_homogeneousComponent F, map_sum]
    exact Finset.sum_eq_zero fun d _ => hF d p

lemma θQuot_mk (p : PD.Piece) (F : PW D) :
    PD.θQuot p (Ideal.Quotient.mk PD.I_Z F) = PD.θ p F := rfl

/-- Evaluation map from the chart ring `(P_W ⧸ I_Z)_{(X α)}` to `Π p, (G p)_{θ p (X α)}`. -/
noncomputable def evalAwayPiece (α : SegreIdx D) (p : PD.Piece) :
    letI := PD.gradedAlgebra_Z
    HomogeneousLocalization.Away PD.𝒜_Z (Ideal.Quotient.mk PD.I_Z (MvPolynomial.X α)) →+*
      Localization.Away (PD.θ p (MvPolynomial.X α)) := by
  letI := PD.gradedAlgebra_Z
  let locMap : Localization.Away (Ideal.Quotient.mk PD.I_Z (MvPolynomial.X α)) →+*
      Localization.Away (PD.θ p (MvPolynomial.X α)) :=
    IsLocalization.map (M := Submonoid.powers (Ideal.Quotient.mk PD.I_Z (MvPolynomial.X α)))
      (T := Submonoid.powers (PD.θ p (MvPolynomial.X α)))
      (Localization.Away (PD.θ p (MvPolynomial.X α))) (PD.θQuot p)
      (by rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers]; rfl)
  exact locMap.comp
    (algebraMap (HomogeneousLocalization.Away PD.𝒜_Z (Ideal.Quotient.mk PD.I_Z (MvPolynomial.X α)))
      (Localization.Away (Ideal.Quotient.mk PD.I_Z (MvPolynomial.X α))))

lemma evalAwayPiece_mk (α : SegreIdx D) (p : PD.Piece)
    (hXα : Ideal.Quotient.mk PD.I_Z (MvPolynomial.X α) ∈ PD.𝒜_Z 1)
    (n : ℕ) (x : SZ PD) (hx : x ∈ PD.𝒜_Z (n • 1)) :
    letI := PD.gradedAlgebra_Z
    PD.evalAwayPiece α p (HomogeneousLocalization.Away.mk PD.𝒜_Z hXα n x hx) =
      (Localization.mk (PD.θQuot p x) ⟨(PD.θ p (MvPolynomial.X α)) ^ n, ⟨n, rfl⟩⟩ :
        Localization.Away (PD.θ p (MvPolynomial.X α))) := by
  let : GradedAlgebra PD.𝒜_Z := PD.gradedAlgebra_Z
  dsimp only [evalAwayPiece, RingHom.comp_apply]
  rw [HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk', IsLocalization.map_mk', ← Localization.mk_eq_mk']
  congr 1
  ext
  simp [PD.θQuot_mk]

/-- **Master Injectivity Lemma**: For every Segre coordinate `α`, the product of `evalAwayPiece`
over all primary pieces `p` is injective! -/
lemma evalAway_injective (α : SegreIdx D) :
    letI := PD.gradedAlgebra_Z
    Function.Injective (fun x : HomogeneousLocalization.Away PD.𝒜_Z
        (Ideal.Quotient.mk PD.I_Z (MvPolynomial.X α)) =>
      fun p : PD.Piece => PD.evalAwayPiece α p x) := by
  classical
  let : GradedAlgebra PD.𝒜_Z := PD.gradedAlgebra_Z
  intro x1 x2 h
  suffices h0 : x1 - x2 = 0 from sub_eq_zero.mp h0
  set y := x1 - x2
  have hy_eval : ∀ p : PD.Piece, PD.evalAwayPiece α p y = 0 := fun p => by
    have h12 : PD.evalAwayPiece α p x1 = PD.evalAwayPiece α p x2 := congr_fun h p
    rw [map_sub, h12, sub_self]
  have hXα_deg : Ideal.Quotient.mk PD.I_Z (MvPolynomial.X α) ∈ PD.𝒜_Z 1 :=
    ⟨MvPolynomial.X α, MvPolynomial.isHomogeneous_X k α, rfl⟩
  obtain ⟨n, num_q, hnum_q, hy_eq⟩ :=
    HomogeneousLocalization.Away.mk_surjective PD.𝒜_Z hXα_deg y
  have hnum_ex : ∃ F ∈ MvPolynomial.homogeneousSubmodule (SegreIdx D) k (n • 1),
      Ideal.Quotient.mk PD.I_Z F = num_q := hnum_q
  obtain ⟨F, hF_hom, hF_eq⟩ := hnum_ex
  have hnum_eq : num_q = Ideal.Quotient.mk PD.I_Z F := hF_eq.symm
  have hex_m : ∀ p : PD.Piece, ∃ m : ℕ, (PD.θ p (MvPolynomial.X α)) ^ m * PD.θ p F = 0 := by
    intro p
    have hp0 := hy_eval p
    rw [← hy_eq, PD.evalAwayPiece_mk α p hXα_deg n num_q hnum_q, hnum_eq, PD.θQuot_mk,
      Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at hp0
    rcases hp0 with ⟨⟨_, m, rfl⟩, hm⟩
    exact ⟨m, hm⟩
  choose m_fn hm_fn using hex_m
  let M : ℕ := Finset.univ.sup m_fn
  have hXM_F_hom : ((MvPolynomial.X α) ^ M * F).IsHomogeneous (M + n * 1) := by
    have h1 : ((MvPolynomial.X α : PW D) ^ M).IsHomogeneous M := by
      simpa using (MvPolynomial.isHomogeneous_X k α).pow M
    exact h1.mul hF_hom
  have hXM_F_mem : (MvPolynomial.X α) ^ M * F ∈ PD.I_Z := by
    rw [PD.I_Z_mem_of_isHomogeneous hXM_F_hom]
    intro p
    have hle : m_fn p ≤ M := Finset.le_sup (f := m_fn) (Finset.mem_univ p)
    rw [map_mul, map_pow, ← Nat.add_sub_of_le hle, pow_add, mul_assoc,
      mul_comm ((PD.θ p _) ^ (M - m_fn p)), ← mul_assoc, hm_fn p, zero_mul]
  rw [← hy_eq]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_zero, HomogeneousLocalization.Away.val_mk, hnum_eq,
    Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨(Ideal.Quotient.mk PD.I_Z (MvPolynomial.X α)) ^ M, ⟨M, rfl⟩⟩, ?_⟩
  change (Ideal.Quotient.mk PD.I_Z (MvPolynomial.X α)) ^ M * Ideal.Quotient.mk PD.I_Z F = 0
  rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact hXM_F_mem

/-- Extract finitely many homogeneous polynomials `F : Fin s → PW D` of positive degrees `degF a ≥ 1`
that generate `PD.I_Z`. -/
lemma exists_homogeneous_generators_I_Z :
    ∃ (s : ℕ) (F : Fin s → PW D) (degF : Fin s → ℕ),
      (∀ a, 1 ≤ degF a) ∧
      (∀ a, (F a).IsHomogeneous (degF a)) ∧
      Ideal.span (Set.range F) = PD.I_Z := by
  classical
  have hfg : PD.I_Z.FG := IsNoetherian.noetherian PD.I_Z
  obtain ⟨S, hS⟩ := hfg
  let pairs : Finset (PW D × ℕ) :=
    S.biUnion fun G =>
      ((Finset.range (G.totalDegree + 1)).filter
        (fun d => MvPolynomial.homogeneousComponent d G ≠ 0)).image
        (fun d => (MvPolynomial.homogeneousComponent d G, d))
  let s : ℕ := pairs.card
  let e : Fin s ≃ pairs := pairs.equivFin.symm
  let F : Fin s → PW D := fun a => (e a).1.1
  let degF : Fin s → ℕ := fun a => (e a).1.2
  have hmem_pairs : ∀ a : Fin s, ∃ G ∈ S, degF a < G.totalDegree + 1 ∧
      F a = MvPolynomial.homogeneousComponent (degF a) G ∧ F a ≠ 0 := by
    intro a
    have ha := (e a).2
    simp only [pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range] at ha
    rcases ha with ⟨G, hGS, d, ⟨hd_lt, hd_ne⟩, hpair⟩
    have h1 : F a = MvPolynomial.homogeneousComponent d G := congr_arg Prod.fst hpair.symm
    have h2 : degF a = d := congr_arg Prod.snd hpair.symm
    exact ⟨G, hGS, h2 ▸ hd_lt, h2 ▸ h1, h1 ▸ hd_ne⟩
  refine ⟨s, F, degF, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨G, hGS, _, hFa, hFa_ne⟩ := hmem_pairs a
    by_contra hlt
    have hd0 : degF a = 0 := Nat.eq_zero_of_not_pos (by omega)
    rw [hd0, MvPolynomial.homogeneousComponent_zero] at hFa
    have hGI : G ∈ PD.I_Z := hS ▸ Ideal.subset_span hGS
    have hC_mem : MvPolynomial.C (G.coeff 0) ∈ PD.I_Z := by
      have := hGI 0
      rw [MvPolynomial.homogeneousComponent_zero] at this
      exact (PD.I_Z_mem_of_isHomogeneous (MvPolynomial.isHomogeneous_C _ _)).mpr this
    have hc0 : G.coeff 0 = 0 := PD.I_Z_deg0_eq_zero hC_mem
    exact hFa_ne (hFa.trans (by rw [hc0, map_zero]))
  · intro a
    obtain ⟨G, _, _, hFa, _⟩ := hmem_pairs a
    rw [hFa]
    exact MvPolynomial.homogeneousComponent_isHomogeneous (degF a) G
  · apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨a, rfl⟩
      obtain ⟨G, hGS, _, hFa, _⟩ := hmem_pairs a
      have hGI : G ∈ PD.I_Z := hS ▸ Ideal.subset_span hGS
      rw [hFa]
      exact (PD.I_Z_mem_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous _ G)).mpr
        (hGI (degF a))
    · rw [← hS, Ideal.span_le]
      intro G hGS
      rw [← MvPolynomial.sum_homogeneousComponent G]
      refine Ideal.sum_mem _ fun d hd => ?_
      by_cases h0 : MvPolynomial.homogeneousComponent d G = 0
      · rw [h0]; exact Ideal.zero_mem _
      · have hmp : (MvPolynomial.homogeneousComponent d G, d) ∈ pairs :=
          Finset.mem_biUnion.mpr ⟨G, hGS, Finset.mem_image.mpr
            ⟨d, Finset.mem_filter.mpr ⟨hd, h0⟩, rfl⟩⟩
        exact Ideal.subset_span ⟨e.symm ⟨_, hmp⟩, by simp [F]⟩

end PrimaryData


lemma mvPoly_isHomogeneous_of_span {B : Type*} [CommRing B] {σ : Type*}
    (S : Set (MvPolynomial σ B))
    (hS : ∀ p ∈ S, ∃ d : ℕ, p.IsHomogeneous d) :
    letI := MvPolynomial.gradedAlgebra (σ := σ) (R := B)
    (Ideal.span S).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ B) := by
  let : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ B) := MvPolynomial.gradedAlgebra
  exact Ideal.homogeneous_span (MvPolynomial.homogeneousSubmodule σ B) S hS

lemma quotGraded3_finiteType_of_mvPolynomial {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    (I : Ideal (MvPolynomial σ R))
    (hI : letI := MvPolynomial.gradedAlgebra (σ := σ) (R := R)
          I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ R)) :
    letI : GradedAlgebra (quotGraded (MvPolynomial.homogeneousSubmodule σ R) I) := by
      letI := MvPolynomial.gradedAlgebra (σ := σ) (R := R)
      exact quotGradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) I hI
    Algebra.FiniteType (quotGraded (MvPolynomial.homogeneousSubmodule σ R) I 0)
      (MvPolynomial σ R ⧸ I) := by
  classical
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
  letI : GradedAlgebra (quotGraded (MvPolynomial.homogeneousSubmodule σ R) I) :=
    quotGradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) I hI
  refine ⟨⟨Finset.univ.image (fun s : σ => Ideal.Quotient.mk I (MvPolynomial.X s)), ?_⟩⟩
  rw [eq_top_iff]
  intro x hx_top
  clear hx_top
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C b =>
    have hb0 : Ideal.Quotient.mk I (MvPolynomial.C b) ∈
        quotGraded (MvPolynomial.homogeneousSubmodule σ R) I 0 :=
      ⟨MvPolynomial.C b, MvPolynomial.isHomogeneous_C σ b, rfl⟩
    exact Subalgebra.algebraMap_mem _
      (⟨Ideal.Quotient.mk I (MvPolynomial.C b), hb0⟩ :
        quotGraded (MvPolynomial.homogeneousSubmodule σ R) I 0)
  | add p1 p2 h1 h2 =>
    rw [map_add]
    exact Subalgebra.add_mem _ h1 h2
  | mul_X p1 s h1 =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ h1 (Algebra.subset_adjoin ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)

lemma mvPoly_sub_const_mem_span_X {R : Type*} [CommRing R] {σ : Type*}
    (P : MvPolynomial σ R) :
    P - MvPolynomial.C (MvPolynomial.constantCoeff P) ∈
      Ideal.span (Set.range (MvPolynomial.X (R := R) (σ := σ))) := by
  classical
  have has := MvPolynomial.as_sum P
  have hsum : P - MvPolynomial.C (MvPolynomial.constantCoeff P) =
      ∑ d ∈ P.support.erase 0, MvPolynomial.monomial d (MvPolynomial.coeff d P) := by
    rw [MvPolynomial.constantCoeff_eq]
    by_cases h0s : (0 : σ →₀ ℕ) ∈ P.support
    · rw [← Finset.add_sum_erase _ _ h0s, MvPolynomial.monomial_zero'] at has
      calc P - MvPolynomial.C (MvPolynomial.coeff 0 P)
          = (MvPolynomial.C (MvPolynomial.coeff 0 P) +
              ∑ d ∈ P.support.erase 0, MvPolynomial.monomial d (MvPolynomial.coeff d P)) -
              MvPolynomial.C (MvPolynomial.coeff 0 P) := by rw [← has]
        _ = ∑ d ∈ P.support.erase 0, MvPolynomial.monomial d (MvPolynomial.coeff d P) :=
            add_sub_cancel_left _ _
    · rw [Finset.erase_eq_of_notMem h0s, MvPolynomial.notMem_support_iff.mp h0s, map_zero, sub_zero]
      exact has
  rw [hsum]
  refine Ideal.sum_mem _ fun d hd => ?_
  have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
  obtain ⟨t, ht⟩ : ∃ t : σ, d t ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hd0 (Finsupp.ext hall)
  have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d P) =
      MvPolynomial.X t * MvPolynomial.monomial (d - Finsupp.single t 1) (MvPolynomial.coeff d P) := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    refine congr_arg (fun e => MvPolynomial.monomial e (MvPolynomial.coeff d P)) (Finsupp.ext fun s => ?_)
    rw [Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases hst : s = t
    · subst hst; simp only [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hst]; omega
  rw [hmon]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨t, rfl⟩)

lemma localization_finset_prod_mk {R : Type*} [CommRing R] {M : Submonoid R} {ι : Type*}
    (s : Finset ι) (a : ι → R) (b : ι → M) :
    (∏ i ∈ s, Localization.mk (a i) (b i)) = Localization.mk (∏ i ∈ s, a i) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Localization.mk_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, Localization.mk_mul, Finset.prod_insert hi, Finset.prod_insert hi]

lemma quotGraded3_irrelevant_le_span_X {R : Type*} [CommRing R] {σ : Type*}
    (I : Ideal (MvPolynomial σ R))
    (hI : letI := MvPolynomial.gradedAlgebra (σ := σ) (R := R)
          I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ R)) :
    letI : GradedAlgebra (quotGraded (MvPolynomial.homogeneousSubmodule σ R) I) := by
      letI := MvPolynomial.gradedAlgebra (σ := σ) (R := R)
      exact quotGradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) I hI
    (HomogeneousIdeal.irrelevant (quotGraded (MvPolynomial.homogeneousSubmodule σ R) I)).toIdeal ≤
      Ideal.span (Set.range fun t : σ => Ideal.Quotient.mk I (MvPolynomial.X t)) := by
  classical
  let 𝒜 := quotGraded (MvPolynomial.homogeneousSubmodule σ R) I
  let : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
  let : GradedAlgebra 𝒜 := quotGradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) I hI
  intro x hx
  have hx0 : GradedRing.projZeroRingHom 𝒜 x = 0 :=
    (HomogeneousIdeal.mem_irrelevant_iff 𝒜 x).mp hx
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmem_span := mvPoly_sub_const_mem_span_X P
  have hmk_sub_mem : Ideal.Quotient.mk I (P - MvPolynomial.C (MvPolynomial.constantCoeff P)) ∈
      Ideal.span (Set.range fun t : σ => Ideal.Quotient.mk I (MvPolynomial.X t)) := by
    have hmap := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) hmem_span
    rwa [Ideal.map_span, ← Set.range_comp] at hmap
  have hspan_le : Ideal.span (Set.range fun t : σ => Ideal.Quotient.mk I (MvPolynomial.X t)) ≤
      (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨t, rfl⟩
    change Ideal.Quotient.mk I (MvPolynomial.X t) ∈ HomogeneousIdeal.irrelevant 𝒜
    rw [HomogeneousIdeal.mem_irrelevant_iff]
    exact DirectSum.decompose_of_mem_ne 𝒜 ⟨MvPolynomial.X t, MvPolynomial.isHomogeneous_X R t, rfl⟩
      Nat.one_ne_zero
  have hsub_proj0 : GradedRing.projZeroRingHom 𝒜
      (Ideal.Quotient.mk I (P - MvPolynomial.C (MvPolynomial.constantCoeff P))) = 0 :=
    (HomogeneousIdeal.mem_irrelevant_iff 𝒜 _).mp (hspan_le hmk_sub_mem)
  have h0 : Ideal.Quotient.mk I (MvPolynomial.C (MvPolynomial.constantCoeff P)) = 0 := by
    have hmem0 : Ideal.Quotient.mk I (MvPolynomial.C (MvPolynomial.constantCoeff P)) ∈ 𝒜 0 :=
      ⟨MvPolynomial.C (MvPolynomial.constantCoeff P), MvPolynomial.isHomogeneous_C σ _, rfl⟩
    have hsame : GradedRing.projZeroRingHom 𝒜
        (Ideal.Quotient.mk I (MvPolynomial.C (MvPolynomial.constantCoeff P))) =
        Ideal.Quotient.mk I (MvPolynomial.C (MvPolynomial.constantCoeff P)) :=
      DirectSum.decompose_of_mem_same 𝒜 hmem0
    rw [map_sub, map_sub, hx0, zero_sub, neg_eq_zero, hsame] at hsub_proj0
    exact hsub_proj0
  have hsub : Ideal.Quotient.mk I P =
      Ideal.Quotient.mk I (P - MvPolynomial.C (MvPolynomial.constantCoeff P)) := by
    rw [map_sub, h0, sub_zero]
  rw [hsub]
  exact hmk_sub_mem

/-! ### Topological irreducibility helper -/

lemma irreducibleSpace_of_openCover {T : Type*} [TopologicalSpace T] {ι : Type*} [Nonempty ι]
    (U : ι → TopologicalSpace.Opens T)
    (hcov : ⨆ i, U i = ⊤)
    (hirr : ∀ i, IrreducibleSpace (U i))
    (hinter : ∀ i j, ((U i ⊓ U j : TopologicalSpace.Opens T) : Set T).Nonempty) :
    IrreducibleSpace T := by
  have hne : Nonempty T := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨x⟩ := (hirr i).toNonempty
    exact ⟨x.1⟩
  refine { toNonempty := hne, isPreirreducible_univ := ?_ }
  intro O1 O2 hO1 hO2 hO1ne hO2ne
  obtain ⟨x1, -, hx1⟩ := hO1ne
  obtain ⟨x2, -, hx2⟩ := hO2ne
  have hx1cov : x1 ∈ ⨆ i, U i := hcov ▸ trivial
  have hx2cov : x2 ∈ ⨆ i, U i := hcov ▸ trivial
  obtain ⟨i1, hi1⟩ := TopologicalSpace.Opens.mem_iSup.mp hx1cov
  obtain ⟨i2, hi2⟩ := TopologicalSpace.Opens.mem_iSup.mp hx2cov
  have h1_open : IsOpen ((Subtype.val : U i1 → T) ⁻¹' O1) := hO1.preimage continuous_subtype_val
  have h12_open : IsOpen ((Subtype.val : U i1 → T) ⁻¹' (U i2 : Set T)) :=
    (U i2).isOpen.preimage continuous_subtype_val
  have h1_ne : ((Subtype.val : U i1 → T) ⁻¹' O1).Nonempty := ⟨⟨x1, hi1⟩, hx1⟩
  have h12_ne : ((Subtype.val : U i1 → T) ⁻¹' (U i2 : Set T)).Nonempty := by
    obtain ⟨y, hy1, hy2⟩ := hinter i1 i2
    exact ⟨⟨y, hy1⟩, hy2⟩
  obtain ⟨⟨z, hz1⟩, -, hzO1, hz2⟩ :=
    (hirr i1).isPreirreducible_univ _ _ h1_open h12_open
      (by simpa using h1_ne) (by simpa using h12_ne)
  have h2_open : IsOpen ((Subtype.val : U i2 → T) ⁻¹' O2) := hO2.preimage continuous_subtype_val
  have h21_open : IsOpen ((Subtype.val : U i2 → T) ⁻¹' O1) := hO1.preimage continuous_subtype_val
  have h2_ne : ((Subtype.val : U i2 → T) ⁻¹' O2).Nonempty := ⟨⟨x2, hi2⟩, hx2⟩
  have h21_ne : ((Subtype.val : U i2 → T) ⁻¹' O1).Nonempty := ⟨⟨z, hz2⟩, hzO1⟩
  obtain ⟨⟨w, _⟩, -, hwO1, hwO2⟩ :=
    (hirr i2).isPreirreducible_univ _ _ h21_open h2_open
      (by simpa using h21_ne) (by simpa using h2_ne)
  exact ⟨w, trivial, hwO1, hwO2⟩

/-! ### Section 3: Smooth rational affine bundle `Vbar`, `V`, `E_i`, and `b_i` -/

/-- Abstract input to Step 2 (decoupled from `X` and `PrimaryData`). -/
structure BundleData (k : Type u) [Field k] where
  r : ℕ
  hr : 0 < r
  n : Fin r → ℕ
  hn : ∀ i, 1 ≤ n i
  s : ℕ
  F : Fin s → MvPolynomial (∀ i : Fin r, Fin (n i + 1)) k
  degF : Fin s → ℕ
  hdegF : ∀ a, 1 ≤ degF a
  hF_hom : ∀ a, (F a).IsHomogeneous (degF a)
  IZ : Ideal (MvPolynomial (∀ i : Fin r, Fin (n i + 1)) k)
  hIZ_eq : Ideal.span (Set.range F) = IZ
  hIW : Ideal.span { p : MvPolynomial (∀ i : Fin r, Fin (n i + 1)) k |
    ∃ (α β : ∀ i : Fin r, Fin (n i + 1)) (i : Fin r),
      p = MvPolynomial.X α * MvPolynomial.X β -
          MvPolynomial.X (Function.update α i (β i)) * MvPolynomial.X (Function.update β i (α i)) } ≤
    IZ

namespace BundleData

variable {k : Type u} [Field k] (BD : BundleData k)

abbrev Idx : Type := ∀ i : Fin BD.r, Fin (BD.n i + 1)

instance : Fintype BD.Idx := inferInstance
instance : DecidableEq BD.Idx := inferInstance
instance : Nonempty BD.Idx := ⟨fun _ => 0⟩

/-- Column index of the affine bundle: `(a, α)` for `a : Fin s, α : Idx`, plus one free extra column. -/
abbrev Col : Type := (Fin BD.s × BD.Idx) ⊕ PUnit.{1}

instance : Fintype BD.Col := inferInstance
instance : DecidableEq BD.Col := inferInstance

/-- Base polynomial ring `k[v_{c, γ}]` for `𝔸^M`. -/
abbrev BV : Type u := MvPolynomial (BD.Col × BD.Idx) k

/-- Ambient graded polynomial ring `BV[w_α]` for `ℙ^N × 𝔸^M`. -/
abbrev PV : Type u := MvPolynomial BD.Idx BD.BV

/-- Ambient polynomial ring `k[w_α]` for `ℙ^N`. -/
abbrev PW : Type u := MvPolynomial BD.Idx k

/-- Generators of the homogeneous ideal `I_V ⊆ BV[w_α]` defining `Vbar ⊂ W × 𝔸^M`. -/
def IV_gens : Set BD.PV :=
  { p | ∃ (α β : BD.Idx) (i : Fin BD.r),
      p = MvPolynomial.X α * MvPolynomial.X β -
          MvPolynomial.X (Function.update α i (β i)) *
          MvPolynomial.X (Function.update β i (α i)) } ∪
  { p | ∃ (c : BD.Col) (α γ : BD.Idx),
      p = MvPolynomial.C (MvPolynomial.X (c, γ)) * MvPolynomial.X α -
          MvPolynomial.C (MvPolynomial.X (c, α)) * MvPolynomial.X γ } ∪
  { p | ∃ a : Fin BD.s,
      p = (∑ α : BD.Idx,
            MvPolynomial.C (MvPolynomial.X (Sum.inl (a, α), α)) *
              (MvPolynomial.X α) ^ (BD.degF a)) -
          MvPolynomial.map MvPolynomial.C (BD.F a) }

noncomputable def IV : Ideal BD.PV := Ideal.span BD.IV_gens

lemma IV_isHomogeneous :
    letI := MvPolynomial.gradedAlgebra (σ := BD.Idx) (R := BD.BV)
    BD.IV.IsHomogeneous (MvPolynomial.homogeneousSubmodule BD.Idx BD.BV) := by
  let : GradedAlgebra (MvPolynomial.homogeneousSubmodule BD.Idx BD.BV) := MvPolynomial.gradedAlgebra
  refine mvPoly_isHomogeneous_of_span BD.IV_gens ?_
  rintro p ((⟨α, β, i, rfl⟩ | ⟨c, α, γ, rfl⟩) | ⟨a, rfl⟩)
  · refine ⟨2, ((MvPolynomial.isHomogeneous_X _ α).mul (MvPolynomial.isHomogeneous_X _ β)).sub
      ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _))⟩
  · refine ⟨1, ?_⟩
    have h1 : (MvPolynomial.C (MvPolynomial.X (c, γ)) * MvPolynomial.X α : BD.PV).IsHomogeneous 1 := by
      simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ α)
    have h2 : (MvPolynomial.C (MvPolynomial.X (c, α)) * MvPolynomial.X γ : BD.PV).IsHomogeneous 1 := by
      simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ γ)
    exact h1.sub h2
  · refine ⟨BD.degF a, ?_⟩
    change _ ∈ MvPolynomial.homogeneousSubmodule BD.Idx BD.BV (BD.degF a)
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun α _ => ?_) ?_
    · have h1 : (MvPolynomial.C (MvPolynomial.X (Sum.inl (a, α), α) : BD.BV) *
          (MvPolynomial.X α : BD.PV) ^ (BD.degF a)).IsHomogeneous (BD.degF a) := by
        simpa using (MvPolynomial.isHomogeneous_C BD.Idx (MvPolynomial.X (Sum.inl (a, α), α) : BD.BV)).mul
          ((MvPolynomial.isHomogeneous_X BD.BV α).pow (BD.degF a))
      exact h1
    · exact (BD.hF_hom a).map MvPolynomial.C

/-- The graded coordinate ring `S_V = BV[w_α] ⧸ I_V` of `Vbar`. -/
def SV : Type u := BD.PV ⧸ BD.IV

noncomputable instance : CommRing BD.SV :=
  inferInstanceAs (CommRing (BD.PV ⧸ BD.IV))

noncomputable instance : Algebra BD.BV BD.SV :=
  inferInstanceAs (Algebra BD.BV (BD.PV ⧸ BD.IV))

noncomputable def mkSV : BD.PV →+* BD.SV := Ideal.Quotient.mk BD.IV

noncomputable def 𝒜_V : ℕ → Submodule BD.BV BD.SV :=
  quotGraded (MvPolynomial.homogeneousSubmodule BD.Idx BD.BV) BD.IV

noncomputable def gradedAlgebra_V : GradedAlgebra BD.𝒜_V := by
  letI := MvPolynomial.gradedAlgebra (σ := BD.Idx) (R := BD.BV)
  exact quotGradedAlgebra (MvPolynomial.homogeneousSubmodule BD.Idx BD.BV) BD.IV BD.IV_isHomogeneous

lemma mkSV_mem_𝒜 {d : ℕ} {P : BD.PV} (hP : P.IsHomogeneous d) :
    BD.mkSV P ∈ BD.𝒜_V d :=
  ⟨P, hP, rfl⟩

lemma mkSV_X_mem (α : BD.Idx) : BD.mkSV (MvPolynomial.X α) ∈ BD.𝒜_V 1 :=
  BD.mkSV_mem_𝒜 (MvPolynomial.isHomogeneous_X BD.BV α)

lemma mkSV_C_mem (b : BD.BV) : BD.mkSV (MvPolynomial.C b) ∈ BD.𝒜_V 0 :=
  BD.mkSV_mem_𝒜 (MvPolynomial.isHomogeneous_C BD.Idx b)

lemma mkSV_segre (α β : BD.Idx) (i : Fin BD.r) :
    BD.mkSV (MvPolynomial.X α) * BD.mkSV (MvPolynomial.X β) =
      BD.mkSV (MvPolynomial.X (Function.update α i (β i))) *
      BD.mkSV (MvPolynomial.X (Function.update β i (α i))) := by
  have hmem : MvPolynomial.X α * MvPolynomial.X β -
      MvPolynomial.X (Function.update α i (β i)) *
      MvPolynomial.X (Function.update β i (α i)) ∈ BD.IV :=
    Ideal.subset_span (Or.inl (Or.inl ⟨α, β, i, rfl⟩))
  have h0 : BD.mkSV (MvPolynomial.X α * MvPolynomial.X β -
      MvPolynomial.X (Function.update α i (β i)) *
      MvPolynomial.X (Function.update β i (α i))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
  exact h0

lemma mkSV_colProp (c : BD.Col) (α γ : BD.Idx) :
    BD.mkSV (MvPolynomial.C (MvPolynomial.X (c, γ))) * BD.mkSV (MvPolynomial.X α) =
      BD.mkSV (MvPolynomial.C (MvPolynomial.X (c, α))) * BD.mkSV (MvPolynomial.X γ) := by
  have hmem : MvPolynomial.C (MvPolynomial.X (c, γ)) * MvPolynomial.X α -
      MvPolynomial.C (MvPolynomial.X (c, α)) * MvPolynomial.X γ ∈ BD.IV :=
    Ideal.subset_span (Or.inl (Or.inr ⟨c, α, γ, rfl⟩))
  have h0 : BD.mkSV (MvPolynomial.C (MvPolynomial.X (c, γ)) * MvPolynomial.X α -
      MvPolynomial.C (MvPolynomial.X (c, α)) * MvPolynomial.X γ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
  exact h0

lemma mkSV_bundleEq (a : Fin BD.s) :
    ∑ α : BD.Idx, BD.mkSV (MvPolynomial.C (MvPolynomial.X (Sum.inl (a, α), α))) *
        (BD.mkSV (MvPolynomial.X α)) ^ (BD.degF a) =
      BD.mkSV (MvPolynomial.map MvPolynomial.C (BD.F a)) := by
  have hmem : (∑ α : BD.Idx,
        MvPolynomial.C (MvPolynomial.X (Sum.inl (a, α), α)) *
          (MvPolynomial.X α) ^ (BD.degF a)) -
      MvPolynomial.map MvPolynomial.C (BD.F a) ∈ BD.IV :=
    Ideal.subset_span (Or.inr ⟨a, rfl⟩)
  have h0 : BD.mkSV ((∑ α : BD.Idx,
        MvPolynomial.C (MvPolynomial.X (Sum.inl (a, α), α)) *
          (MvPolynomial.X α) ^ (BD.degF a)) -
      MvPolynomial.map MvPolynomial.C (BD.F a)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub, map_sum, sub_eq_zero] at h0
  simpa [map_mul, map_pow] using h0

/-- The ambient projective affine bundle `Vbar = Proj S_V`. -/
noncomputable abbrev Vbar : Scheme.{u} :=
  letI := BD.gradedAlgebra_V
  Proj BD.𝒜_V

/-! ### Explicit polynomial chart isomorphism `(S_V)_{(w_α)} ≃+* ChartPoly α` -/

/-- Free affine coordinates on the chart `D₊(w_α) ∩ Vbar`. -/
abbrev ChartVar (α : BD.Idx) : Type :=
  (Σ j : Fin BD.r, { m : Fin (BD.n j + 1) // m ≠ α j }) ⊕
  ((Fin BD.s × { δ : BD.Idx // δ ≠ α }) ⊕ PUnit.{1})

abbrev ChartPoly (α : BD.Idx) : Type u := MvPolynomial (BD.ChartVar α) k

/-- The coordinate `u_{j, m}` in `ChartPoly α` (`1` if `m = α j`, else `X (inl ⟨j, m⟩)`). -/
noncomputable def chartU (α : BD.Idx) (j : Fin BD.r) (m : Fin (BD.n j + 1)) : BD.ChartPoly α :=
  if h : m = α j then 1 else MvPolynomial.X (Sum.inl ⟨j, m, h⟩)

/-- The Segre monomial `p_γ = ∏ j, u_{j, γ j}` in `ChartPoly α`. -/
noncomputable def chartP (α γ : BD.Idx) : BD.ChartPoly α :=
  ∏ j : Fin BD.r, BD.chartU α j (γ j)

lemma chartP_self (α : BD.Idx) : BD.chartP α α = 1 :=
  Finset.prod_eq_one fun j _ => by simp [chartU]

lemma chartP_update (α : BD.Idx) (j : Fin BD.r) (m : Fin (BD.n j + 1)) :
    BD.chartP α (Function.update α j m) = BD.chartU α j m := by
  unfold chartP
  rw [Finset.prod_eq_single j]
  · simp
  · intro l _ hlj
    simp [chartU, Function.update_of_ne hlj]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma chartP_ne_zero (α γ : BD.Idx) : BD.chartP α γ ≠ 0 := by
  unfold chartP
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  unfold chartU
  split_ifs
  · exact one_ne_zero
  · exact MvPolynomial.X_ne_zero _

lemma chartP_segre (α γ β : BD.Idx) (i : Fin BD.r) :
    BD.chartP α γ * BD.chartP α β =
      BD.chartP α (Function.update γ i (β i)) * BD.chartP α (Function.update β i (γ i)) := by
  unfold chartP
  rw [← Finset.mul_prod_erase Finset.univ (fun j => BD.chartU α j (γ j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => BD.chartU α j (β j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => BD.chartU α j (Function.update γ i (β i) j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => BD.chartU α j (Function.update β i (γ i) j)) (Finset.mem_univ i)]
  have h1 : ∏ j ∈ Finset.univ.erase i, BD.chartU α j (Function.update γ i (β i) j) =
      ∏ j ∈ Finset.univ.erase i, BD.chartU α j (γ j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have h2 : ∏ j ∈ Finset.univ.erase i, BD.chartU α j (Function.update β i (γ i) j) =
      ∏ j ∈ Finset.univ.erase i, BD.chartU α j (β j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [h1, h2, Function.update_self, Function.update_self]
  ring

/-- The fiber coordinate `t_c` in `ChartPoly α` for each column `c : Col`. -/
noncomputable def chartT (α : BD.Idx) (c : BD.Col) : BD.ChartPoly α :=
  match c with
  | Sum.inr _ => MvPolynomial.X (Sum.inr (Sum.inr PUnit.unit))
  | Sum.inl (a, δ) =>
    if h : δ = α then
      MvPolynomial.eval₂Hom MvPolynomial.C (BD.chartP α) (BD.F a) -
        ∑ δ' ∈ (Finset.univ.erase α).attach,
          (BD.chartP α δ'.1) ^ (BD.degF a + 1) *
            MvPolynomial.X (Sum.inr (Sum.inl (a, ⟨δ'.1, (Finset.mem_erase.mp δ'.2).1⟩)))
    else
      MvPolynomial.X (Sum.inr (Sum.inl (a, ⟨δ, h⟩)))

lemma chartT_sum_eq (α : BD.Idx) (a : Fin BD.s) :
    ∑ δ : BD.Idx, (BD.chartP α δ) ^ (BD.degF a + 1) * BD.chartT α (Sum.inl (a, δ)) =
      MvPolynomial.eval₂Hom MvPolynomial.C (BD.chartP α) (BD.F a) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
  rw [BD.chartP_self α, one_pow, one_mul]
  have hself : BD.chartT α (Sum.inl (a, α)) =
      MvPolynomial.eval₂Hom MvPolynomial.C (BD.chartP α) (BD.F a) -
        ∑ δ' ∈ (Finset.univ.erase α).attach,
          (BD.chartP α δ'.1) ^ (BD.degF a + 1) *
            MvPolynomial.X (Sum.inr (Sum.inl (a, ⟨δ'.1, (Finset.mem_erase.mp δ'.2).1⟩))) := by
    simp [chartT]
  rw [hself]
  have hrest : ∑ δ' ∈ Finset.univ.erase α,
      (BD.chartP α δ') ^ (BD.degF a + 1) * BD.chartT α (Sum.inl (a, δ')) =
      ∑ δ' ∈ (Finset.univ.erase α).attach,
        (BD.chartP α δ'.1) ^ (BD.degF a + 1) *
          MvPolynomial.X (Sum.inr (Sum.inl (a, ⟨δ'.1, (Finset.mem_erase.mp δ'.2).1⟩))) := by
    rw [← Finset.sum_attach (Finset.univ.erase α)]
    refine Finset.sum_congr rfl fun δ' _ => ?_
    have hne : δ'.1 ≠ α := (Finset.mem_erase.mp δ'.2).1
    simp [chartT, hne]
  rw [hrest, sub_add_cancel]

/-- Base ring map `BV →+* ChartPoly α` sending `v_{c, γ} ↦ chartP α γ * chartT α c`. -/
noncomputable def chartBaseHom (α : BD.Idx) : BD.BV →+* BD.ChartPoly α :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun p => BD.chartP α p.2 * BD.chartT α p.1

/-- Ambient ring map `PV →+* ChartPoly α` sending `w_γ ↦ chartP α γ` and `v_{c, γ} ↦ chartP α γ * chartT α c`. -/
noncomputable def chartPVHom (α : BD.Idx) : BD.PV →+* BD.ChartPoly α :=
  MvPolynomial.eval₂Hom (BD.chartBaseHom α) (BD.chartP α)

lemma chartPVHom_kills_IV (α : BD.Idx) : BD.IV ≤ RingHom.ker (BD.chartPVHom α) := by
  rw [IV, Ideal.span_le]
  rintro p ((⟨γ, β, i, rfl⟩ | ⟨c, γ, δ, rfl⟩) | ⟨a, rfl⟩)
  · simp only [SetLike.mem_coe, RingHom.mem_ker, chartPVHom, map_sub, map_mul,
      MvPolynomial.eval₂Hom_X']
    rw [BD.chartP_segre α γ β i, sub_self]
  · simp only [SetLike.mem_coe, RingHom.mem_ker, chartPVHom, chartBaseHom, map_sub, map_mul,
      MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    ring
  · simp only [SetLike.mem_coe, RingHom.mem_ker, chartPVHom, chartBaseHom, map_sub, map_sum,
      map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    have hmap : MvPolynomial.eval₂Hom (BD.chartBaseHom α) (BD.chartP α)
        (MvPolynomial.map MvPolynomial.C (BD.F a)) =
        MvPolynomial.eval₂Hom MvPolynomial.C (BD.chartP α) (BD.F a) := by
      induction BD.F a using MvPolynomial.induction_on with
      | C c => simp [chartBaseHom]
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p γ hp =>
        rw [map_mul, map_mul, map_mul, hp, MvPolynomial.map_X,
          MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    rw [show MvPolynomial.eval₂Hom (MvPolynomial.eval₂Hom MvPolynomial.C
          fun p : BD.Col × BD.Idx => BD.chartP α p.2 * BD.chartT α p.1) (BD.chartP α)
          (MvPolynomial.map MvPolynomial.C (BD.F a)) =
        MvPolynomial.eval₂Hom MvPolynomial.C (BD.chartP α) (BD.F a) from hmap]
    have hsum : ∑ γ : BD.Idx,
        BD.chartP α γ * BD.chartT α (Sum.inl (a, γ)) * (BD.chartP α γ) ^ (BD.degF a) =
        ∑ γ : BD.Idx, (BD.chartP α γ) ^ (BD.degF a + 1) * BD.chartT α (Sum.inl (a, γ)) := by
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [pow_succ]
      ring
    rw [hsum, BD.chartT_sum_eq α a, sub_self]

/-- Induced map `SV →+* ChartPoly α` sending `w_α ↦ 1`. -/
noncomputable def chartSVHom (α : BD.Idx) : BD.SV →+* BD.ChartPoly α :=
  Ideal.Quotient.lift BD.IV (BD.chartPVHom α) fun _ hp => BD.chartPVHom_kills_IV α hp

@[simp] lemma chartSVHom_mk (α : BD.Idx) (P : BD.PV) :
    BD.chartSVHom α (BD.mkSV P) = BD.chartPVHom α P := rfl

lemma chartSVHom_X_self (α : BD.Idx) :
    BD.chartSVHom α (BD.mkSV (MvPolynomial.X α)) = 1 := by
  rw [BD.chartSVHom_mk, chartPVHom, MvPolynomial.eval₂Hom_X', BD.chartP_self]

/-- Forward ring hom `(S_V)_{(w_α)} →+* ChartPoly α`. -/
noncomputable def chartToPoly (α : BD.Idx) :
    letI := BD.gradedAlgebra_V
    HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) →+* BD.ChartPoly α := by
  letI := BD.gradedAlgebra_V
  let locMap : Localization.Away (BD.mkSV (MvPolynomial.X α)) →+* BD.ChartPoly α :=
    IsLocalization.Away.lift (BD.mkSV (MvPolynomial.X α))
      (g := BD.chartSVHom α) (by rw [BD.chartSVHom_X_self α]; exact isUnit_one)
  exact locMap.comp
    (algebraMap (HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X α)))
      (Localization.Away (BD.mkSV (MvPolynomial.X α))))

lemma chartToPoly_mk (α : BD.Idx) (n : ℕ) (x : BD.SV) (hx : x ∈ BD.𝒜_V (n • 1)) :
    letI := BD.gradedAlgebra_V
    BD.chartToPoly α (HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) n x hx) =
      BD.chartSVHom α x := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  dsimp only [chartToPoly, RingHom.comp_apply]
  rw [HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk']
  change (IsLocalization.lift (M := Submonoid.powers (BD.mkSV (MvPolynomial.X α)))
    (g := BD.chartSVHom α) _) _ = _
  rw [IsLocalization.lift_mk'_spec]
  simp [BD.chartSVHom_X_self α]

/-- Helper element `w_γ / w_α` in `(S_V)_{(w_α)}`. -/
noncomputable def awayW (α γ : BD.Idx) :
    letI := BD.gradedAlgebra_V
    HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) :=
  letI := BD.gradedAlgebra_V
  HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) 1 (BD.mkSV (MvPolynomial.X γ))
    (by simpa using BD.mkSV_X_mem γ)

/-- Helper element `v_{c, γ} / 1` in `(S_V)_{(w_α)}`. -/
noncomputable def awayV (α : BD.Idx) (c : BD.Col) (γ : BD.Idx) :
    letI := BD.gradedAlgebra_V
    HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) :=
  letI := BD.gradedAlgebra_V
  HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) 0
    (BD.mkSV (MvPolynomial.C (MvPolynomial.X (c, γ))))
    (by simpa using BD.mkSV_C_mem (MvPolynomial.X (c, γ)))

/-- Scalar embedding `k →+* (S_V)_{(w_α)}`. -/
noncomputable def kToAwayV (α : BD.Idx) :
    letI := BD.gradedAlgebra_V
    k →+* HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) :=
  letI := BD.gradedAlgebra_V
  (HomogeneousLocalization.fromZeroRingHom BD.𝒜_V _).comp
    { toFun := fun c => ⟨BD.mkSV (MvPolynomial.C (MvPolynomial.C c)),
        BD.mkSV_C_mem (MvPolynomial.C c)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }

/-- Inverse ring hom `ChartPoly α →+* (S_V)_{(w_α)}`. -/
noncomputable def polyToChart (α : BD.Idx) :
    letI := BD.gradedAlgebra_V
    BD.ChartPoly α →+* HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) :=
  letI := BD.gradedAlgebra_V
  MvPolynomial.eval₂Hom (BD.kToAwayV α) fun v =>
    match v with
    | Sum.inl ⟨j, m, _⟩ => BD.awayW α (Function.update α j m)
    | Sum.inr (Sum.inl (a, ⟨δ, _⟩)) => BD.awayV α (Sum.inl (a, δ)) α
    | Sum.inr (Sum.inr _) => BD.awayV α (Sum.inr PUnit.unit) α

lemma chartToPoly_kToAwayV (α : BD.Idx) (c : k) :
    letI := BD.gradedAlgebra_V
    BD.chartToPoly α (BD.kToAwayV α c) = MvPolynomial.C c := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  have h0 : BD.kToAwayV α c =
      HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) 0
        (BD.mkSV (MvPolynomial.C (MvPolynomial.C c))) (by simpa using BD.mkSV_C_mem _) := by
    apply HomogeneousLocalization.val_injective
    rfl
  rw [h0, BD.chartToPoly_mk, BD.chartSVHom_mk]
  simp [chartPVHom, chartBaseHom]

lemma chartToPoly_comp_polyToChart (α : BD.Idx) :
    letI := BD.gradedAlgebra_V
    (BD.chartToPoly α).comp (BD.polyToChart α) = RingHom.id (BD.ChartPoly α) := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [polyToChart, BD.chartToPoly_kToAwayV]
  · rintro (⟨j, m, hm⟩ | (⟨a, ⟨δ, hδ⟩⟩ | ⟨⟩))
    · simp only [RingHom.comp_apply, RingHom.id_apply, polyToChart, MvPolynomial.eval₂Hom_X',
        awayW, BD.chartToPoly_mk, chartSVHom_mk, chartPVHom, BD.chartP_update, chartU]
      simp [hm]
    · simp only [RingHom.comp_apply, RingHom.id_apply, polyToChart, MvPolynomial.eval₂Hom_X',
        awayV, BD.chartToPoly_mk, chartSVHom_mk, chartPVHom, MvPolynomial.eval₂Hom_C,
        chartBaseHom, MvPolynomial.eval₂Hom_X', BD.chartP_self, one_mul, chartT]
      simp [hδ]
    · simp only [RingHom.comp_apply, RingHom.id_apply, polyToChart, MvPolynomial.eval₂Hom_X',
        awayV, BD.chartToPoly_mk, chartSVHom_mk, chartPVHom, MvPolynomial.eval₂Hom_C,
        chartBaseHom, MvPolynomial.eval₂Hom_X', BD.chartP_self, one_mul, chartT]

lemma awayW_self (α : BD.Idx) :
    letI := BD.gradedAlgebra_V
    BD.awayW α α = 1 := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  apply HomogeneousLocalization.val_injective
  simp only [awayW, HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp⟩

lemma polyToChart_chartU (α : BD.Idx) (j : Fin BD.r) (m : Fin (BD.n j + 1)) :
    letI := BD.gradedAlgebra_V
    BD.polyToChart α (BD.chartU α j m) = BD.awayW α (Function.update α j m) := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  unfold chartU
  split_ifs with h
  · rw [map_one, h, Function.update_eq_self, BD.awayW_self α]
  · simp [polyToChart]

lemma awayW_segre_step (α γ : BD.Idx) (i : Fin BD.r) :
    letI := BD.gradedAlgebra_V
    BD.awayW α (Function.update γ i (α i)) * BD.awayW α (Function.update α i (γ i)) =
      BD.awayW α γ := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mul, awayW, HomogeneousLocalization.Away.val_mk,
    Localization.mk_mul, Submonoid.mk_mul_mk]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  have hseg := BD.mkSV_segre (Function.update γ i (α i)) (Function.update α i (γ i)) i
  have h1 : Function.update (Function.update γ i (α i)) i (Function.update α i (γ i) i) = γ := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have h2 : Function.update (Function.update α i (γ i)) i (Function.update γ i (α i) i) = α := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [h1, h2] at hseg
  simp only [OneMemClass.coe_one, one_mul, pow_one]
  rw [hseg]
  ring

lemma polyToChart_chartP (α γ : BD.Idx) :
    letI := BD.gradedAlgebra_V
    BD.polyToChart α (BD.chartP α γ) = BD.awayW α γ := by
  classical
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  suffices ∀ d : ℕ, ∀ γ : BD.Idx, (Finset.univ.filter fun j => γ j ≠ α j).card = d →
      BD.polyToChart α (BD.chartP α γ) = BD.awayW α γ from this _ γ rfl
  intro d
  induction d with
  | zero =>
    intro γ hcard
    have hγ : γ = α := by
      funext j
      by_contra hne
      have hmem : j ∈ Finset.univ.filter (fun j => γ j ≠ α j) := by simp [hne]
      rw [Finset.card_eq_zero.mp hcard] at hmem
      exact Finset.notMem_empty j hmem
    rw [hγ, BD.chartP_self, map_one, BD.awayW_self]
  | succ d ih =>
    intro γ hcard
    have hnonempty : (Finset.univ.filter fun j => γ j ≠ α j).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hnonempty
    have hi_ne : γ i ≠ α i := (Finset.mem_filter.mp hi).2
    let γ' := Function.update γ i (α i)
    have hfilter : Finset.univ.filter (fun j => γ' j ≠ α j) =
        (Finset.univ.filter (fun j => γ j ≠ α j)).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, γ']
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    have hcard' : (Finset.univ.filter fun j => γ' j ≠ α j).card = d := by
      rw [hfilter, Finset.card_erase_of_mem hi, hcard]; omega
    have hP_split : BD.chartP α γ = BD.chartP α γ' * BD.chartU α i (γ i) := by
      unfold chartP
      rw [← Finset.mul_prod_erase Finset.univ (fun j => BD.chartU α j (γ j)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j => BD.chartU α j (γ' j)) (Finset.mem_univ i)]
      have hsame : ∏ j ∈ Finset.univ.erase i, BD.chartU α j (γ' j) =
          ∏ j ∈ Finset.univ.erase i, BD.chartU α j (γ j) :=
        Finset.prod_congr rfl fun j hj => by
          simp [γ', Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have h1 : BD.chartU α i (γ' i) = 1 := by simp [γ', chartU]
      rw [hsame, h1, one_mul, mul_comm]
    rw [hP_split, map_mul, ih γ' hcard', BD.polyToChart_chartU α i (γ i), BD.awayW_segre_step α γ i]

lemma awayV_eq_awayW_mul_awayV (α : BD.Idx) (c : BD.Col) (γ : BD.Idx) :
    letI := BD.gradedAlgebra_V
    BD.awayV α c γ = BD.awayW α γ * BD.awayV α c α := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mul, awayV, awayW, HomogeneousLocalization.Away.val_mk,
    Localization.mk_mul, Submonoid.mk_mul_mk]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, pow_zero, pow_one, mul_one]
  rw [mul_comm (BD.mkSV (MvPolynomial.X γ)), ← BD.mkSV_colProp c α γ]
  ring

lemma polyToChart_chartT (α : BD.Idx) (c : BD.Col) :
    letI := BD.gradedAlgebra_V
    BD.polyToChart α (BD.chartT α c) = BD.awayV α c α := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  cases c with
  | inr u =>
    cases u
    simp [chartT, polyToChart]
  | inl p =>
    rcases p with ⟨a, δ⟩
    by_cases hδ : δ = α
    · rcases hδ.symm with rfl
      have hval_eval : BD.polyToChart α
          (MvPolynomial.eval₂Hom MvPolynomial.C (BD.chartP α) (BD.F a)) =
          HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) (BD.degF a)
            (BD.mkSV (MvPolynomial.map MvPolynomial.C (BD.F a)))
            (by
              rw [smul_eq_mul, mul_one]
              exact ⟨MvPolynomial.map MvPolynomial.C (BD.F a),
                (BD.hF_hom a).map MvPolynomial.C, rfl⟩) := by
        have hF := BD.hF_hom a
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.Away.val_mk]
        rw [MvPolynomial.as_sum (BD.F a), map_sum, map_sum, map_sum, map_sum,
          ← HomogeneousLocalization.algebraMap_apply, map_sum, Localization.mk_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        have he_deg : e.sum (fun _ k => k) = BD.degF a := by
          have := hF (MvPolynomial.mem_support_iff.mp he)
          simpa [Finsupp.weight_apply, Finsupp.sum] using this
        rw [MvPolynomial.eval₂Hom_monomial, map_mul, MvPolynomial.map_monomial, Finsupp.prod, map_prod]
        have h1 : BD.polyToChart α (MvPolynomial.C (MvPolynomial.coeff e (BD.F a))) =
            BD.kToAwayV α (MvPolynomial.coeff e (BD.F a)) := by simp [polyToChart]
        rw [h1]
        have h2 : (∏ i ∈ e.support, BD.polyToChart α (BD.chartP α i ^ e i)) =
            ∏ i ∈ e.support, (BD.awayW α i) ^ e i :=
          Finset.prod_congr rfl fun i _ => by rw [map_pow, BD.polyToChart_chartP]
        rw [h2, map_mul, map_prod]
        have hkval : (algebraMap _ (Localization.Away (BD.mkSV (MvPolynomial.X α)))
            (BD.kToAwayV α (MvPolynomial.coeff e (BD.F a)))) =
            Localization.mk (BD.mkSV (MvPolynomial.C (MvPolynomial.C (MvPolynomial.coeff e (BD.F a))))) 1 :=
          rfl
        have hprodval : (∏ i ∈ e.support, algebraMap _ (Localization.Away (BD.mkSV (MvPolynomial.X α)))
              ((BD.awayW α i) ^ e i)) =
            Localization.mk (∏ i ∈ e.support, (BD.mkSV (MvPolynomial.X i)) ^ e i)
              (⟨(BD.mkSV (MvPolynomial.X α)) ^ (BD.degF a), ⟨BD.degF a, rfl⟩⟩ :
                Submonoid.powers (BD.mkSV (MvPolynomial.X α))) := by
          have hpow : ∀ i : BD.Idx, algebraMap _ (Localization.Away (BD.mkSV (MvPolynomial.X α)))
              ((BD.awayW α i) ^ e i) =
              Localization.mk ((BD.mkSV (MvPolynomial.X i)) ^ e i)
                (⟨(BD.mkSV (MvPolynomial.X α)) ^ e i, ⟨e i, rfl⟩⟩ :
                  Submonoid.powers (BD.mkSV (MvPolynomial.X α))) := by
            intro i
            rw [HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.val_pow,
              awayW, HomogeneousLocalization.Away.val_mk, Localization.mk_pow]
            congr 1; ext; simp
          simp_rw [hpow]
          rw [localization_finset_prod_mk]
          congr 1
          ext
          simp only [Submonoid.coe_finsetProd, Finset.prod_pow_eq_pow_sum]
          congr 1
        rw [hkval, hprodval, Localization.mk_mul]
        congr 1
        · rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
          simp [map_pow]
        · ext; simp
      have hbundle : ∑ δ' : BD.Idx, (BD.awayW α δ') ^ (BD.degF a + 1) * BD.awayV α (Sum.inl (a, δ')) α =
          HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) (BD.degF a)
            (BD.mkSV (MvPolynomial.map MvPolynomial.C (BD.F a)))
            (by
              rw [smul_eq_mul, mul_one]
              exact ⟨MvPolynomial.map MvPolynomial.C (BD.F a),
                (BD.hF_hom a).map MvPolynomial.C, rfl⟩) := by
        apply HomogeneousLocalization.val_injective
        rw [← HomogeneousLocalization.algebraMap_apply, map_sum,
          HomogeneousLocalization.Away.val_mk, ← BD.mkSV_bundleEq a, Localization.mk_sum]
        refine Finset.sum_congr rfl fun δ' _ => ?_
        rw [pow_succ, mul_assoc, ← BD.awayV_eq_awayW_mul_awayV α (Sum.inl (a, δ')) δ']
        simp only [HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.val_mul,
          HomogeneousLocalization.val_pow, awayW, awayV,
          HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_mul,
          Submonoid.mk_mul_mk]
        congr 1
        · ring
        · ext; simp
      have hsplit : ∑ δ' : BD.Idx, (BD.awayW α δ') ^ (BD.degF a + 1) * BD.awayV α (Sum.inl (a, δ')) α =
          BD.awayV α (Sum.inl (a, α)) α +
          ∑ δ' ∈ (Finset.univ.erase α).attach,
            (BD.awayW α δ'.1) ^ (BD.degF a + 1) * BD.awayV α (Sum.inl (a, δ'.1)) α := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α), BD.awayW_self, one_pow, one_mul,
          ← Finset.sum_attach (Finset.univ.erase α)]
      have hchart : BD.polyToChart α (BD.chartT α (Sum.inl (a, α))) =
          BD.polyToChart α (MvPolynomial.eval₂Hom MvPolynomial.C (BD.chartP α) (BD.F a)) -
          ∑ δ' ∈ (Finset.univ.erase α).attach,
            (BD.awayW α δ'.1) ^ (BD.degF a + 1) * BD.awayV α (Sum.inl (a, δ'.1)) α := by
        simp only [chartT, ↓reduceDIte, map_sub, map_sum, map_mul, map_pow,
          BD.polyToChart_chartP]
        congr 1
        refine Finset.sum_congr rfl fun δ' _ => ?_
        simp [polyToChart]
      rw [hchart, hval_eval, ← hbundle, hsplit, add_sub_cancel_right]
    · simp [chartT, hδ, polyToChart]

lemma polyToChart_chartBaseHom (α : BD.Idx) (b : BD.BV) :
    letI := BD.gradedAlgebra_V
    BD.polyToChart α (BD.chartBaseHom α b) =
      HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) 0
        (BD.mkSV (MvPolynomial.C b)) (by simpa using BD.mkSV_C_mem b) := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let rhs : BD.BV →+* HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) :=
    (HomogeneousLocalization.fromZeroRingHom BD.𝒜_V _).comp
      { toFun := fun b => ⟨BD.mkSV (MvPolynomial.C b), BD.mkSV_C_mem b⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun x y => Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' := fun x y => Subtype.ext (by simp) }
  have hrhs_eq : ∀ b : BD.BV, rhs b =
      HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) 0
        (BD.mkSV (MvPolynomial.C b)) (by simpa using BD.mkSV_C_mem b) := fun b => by
    apply HomogeneousLocalization.val_injective
    rfl
  rw [← hrhs_eq b]
  change ((BD.polyToChart α).comp (BD.chartBaseHom α)) b = rhs b
  refine RingHom.congr_fun ?_ b
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, chartBaseHom, MvPolynomial.eval₂Hom_C, polyToChart]
    apply HomogeneousLocalization.val_injective
    rfl
  · rintro ⟨c, γ⟩
    simp only [RingHom.comp_apply, chartBaseHom, MvPolynomial.eval₂Hom_X', map_mul,
      BD.polyToChart_chartP, BD.polyToChart_chartT]
    rw [← BD.awayV_eq_awayW_mul_awayV, hrhs_eq]
    rfl

lemma polyToChart_comp_chartToPoly (α : BD.Idx) :
    letI := BD.gradedAlgebra_V
    (BD.polyToChart α).comp (BD.chartToPoly α) = RingHom.id _ := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  ext x
  obtain ⟨n, num_q, hnum_q, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective BD.𝒜_V (BD.mkSV_X_mem α) x
  have hnum_ex : ∃ P ∈ MvPolynomial.homogeneousSubmodule BD.Idx BD.BV (n • 1),
      BD.mkSV P = num_q := hnum_q
  obtain ⟨P, hP_hom, rfl⟩ := hnum_ex
  simp only [RingHom.comp_apply, RingHom.id_apply, BD.chartToPoly_mk, BD.chartSVHom_mk]
  rw [← HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk]
  rw [MvPolynomial.as_sum P, map_sum, map_sum, map_sum, map_sum, Localization.mk_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have he_deg : e.sum (fun _ k => k) = n := by
    have := hP_hom (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [chartPVHom, MvPolynomial.eval₂Hom_monomial, map_mul, Finsupp.prod, map_prod,
    BD.polyToChart_chartBaseHom, map_mul, map_prod]
  have hpow : ∀ i ∈ e.support,
      algebraMap (HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X α)))
        (Localization.Away (BD.mkSV (MvPolynomial.X α)))
        (BD.polyToChart α (BD.chartP α i ^ e i)) =
      Localization.mk ((BD.mkSV (MvPolynomial.X i)) ^ e i)
        (⟨(BD.mkSV (MvPolynomial.X α)) ^ e i, ⟨e i, rfl⟩⟩ :
          Submonoid.powers (BD.mkSV (MvPolynomial.X α))) := by
    intro i _
    rw [map_pow, BD.polyToChart_chartP, HomogeneousLocalization.algebraMap_apply,
      HomogeneousLocalization.val_pow, awayW,
      HomogeneousLocalization.Away.val_mk, Localization.mk_pow]
    congr 1; ext; simp
  rw [Finset.prod_congr rfl hpow, localization_finset_prod_mk, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk, Localization.mk_mul]
  congr 1
  · rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
    simp [map_pow]
  · ext
    simp only [Submonoid.coe_mul, Submonoid.coe_finsetProd, pow_zero, one_mul,
      Finset.prod_pow_eq_pow_sum]
    congr 1

/-- The polynomial chart isomorphism `(S_V)_{(w_α)} ≃+* ChartPoly α`. -/
noncomputable def chartEquiv (α : BD.Idx) :
    letI := BD.gradedAlgebra_V
    HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) ≃+* BD.ChartPoly α :=
  letI := BD.gradedAlgebra_V
  RingEquiv.ofRingHom (BD.chartToPoly α) (BD.polyToChart α)
    (BD.chartToPoly_comp_polyToChart α) (BD.polyToChart_comp_chartToPoly α)

lemma isDomain_away_V (α : BD.Idx) :
    letI := BD.gradedAlgebra_V
    IsDomain (HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X α))) :=
  letI := BD.gradedAlgebra_V
  (BD.chartEquiv α).toMulEquiv.isDomain (BD.ChartPoly α)

/-! ### Integrality of `Vbar`, `E_i`, and `V` -/

lemma iSup_basicOpen_Vbar :
    letI := BD.gradedAlgebra_V
    ⨆ α : BD.Idx, Proj.basicOpen BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) = ⊤ := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  refine Proj.iSup_basicOpen_eq_top BD.𝒜_V (fun α : BD.Idx => BD.mkSV (MvPolynomial.X α)) ?_
  exact quotGraded3_irrelevant_le_span_X BD.IV BD.IV_isHomogeneous

lemma isIntegral_Vbar : IsIntegral BD.Vbar := by
  letI : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  have hred : IsReduced BD.Vbar := by
    let 𝒰 : BD.Vbar.AffineOpenCover :=
      Proj.affineOpenCoverOfIrrelevantLESpan BD.𝒜_V
        (fun α : BD.Idx => BD.mkSV (MvPolynomial.X α))
        (m := fun _ => 1)
        (fun α => BD.mkSV_X_mem α)
        (fun _ => Nat.one_pos)
        (quotGraded3_irrelevant_le_span_X BD.IV BD.IV_isHomogeneous)
    have hred_i : ∀ α : BD.Idx, IsReduced (𝒰.openCover.X α) := fun α => by
      haveI : IsDomain (HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X α))) :=
        BD.isDomain_away_V α
      change IsReduced (Spec (.of (HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X α)))))
      infer_instance
    exact @IsReduced.of_openCover BD.Vbar 𝒰.openCover hred_i
  have hirr : IrreducibleSpace BD.Vbar := by
    refine irreducibleSpace_of_openCover
      (fun α : BD.Idx => Proj.basicOpen BD.𝒜_V (BD.mkSV (MvPolynomial.X α)))
      BD.iSup_basicOpen_Vbar ?_ ?_
    · intro α
      have : IsDomain (HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X α))) :=
        BD.isDomain_away_V α
      have e : (Proj.basicOpen BD.𝒜_V (BD.mkSV (MvPolynomial.X α))).toScheme ≅
          Spec (.of (HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X α)))) :=
        Proj.basicOpenIsoSpec BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) (BD.mkSV_X_mem α) Nat.one_pos
      haveI : IrreducibleSpace
          (Spec (.of (HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X α))))) :=
        inferInstance
      let h := e.inv.homeomorph
      refine { toNonempty := ⟨h (Nonempty.some inferInstance)⟩, isPreirreducible_univ := ?_ }
      intro O1 O2 hO1 hO2 hO1ne hO2ne
      obtain ⟨x1, -, hx1⟩ := hO1ne
      obtain ⟨x2, -, hx2⟩ := hO2ne
      have hx1' : h (h.symm x1) = x1 := h.apply_symm_apply x1
      have hx2' : h (h.symm x2) = x2 := h.apply_symm_apply x2
      obtain ⟨y, -, hy1, hy2⟩ :=
        PreirreducibleSpace.isPreirreducible_univ _ _
          (hO1.preimage h.continuous) (hO2.preimage h.continuous)
          ⟨h.symm x1, trivial, by show h (h.symm x1) ∈ O1; rw [hx1']; exact hx1⟩
          ⟨h.symm x2, trivial, by show h (h.symm x2) ∈ O2; rw [hx2']; exact hx2⟩
      exact ⟨h y, trivial, hy1, hy2⟩
    · intro α β
      have : IsDomain (HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X α))) :=
        BD.isDomain_away_V α
      let f := Proj.awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) (BD.mkSV_X_mem α) Nat.one_pos
      have hpre := Proj.awayι_preimage_basicOpen BD.𝒜_V (BD.mkSV_X_mem α) Nat.one_pos
        (BD.mkSV_X_mem β) Nat.one_pos
      have helem_ne : HomogeneousLocalization.Away.isLocalizationElem
          (BD.mkSV_X_mem α) (BD.mkSV_X_mem β) ≠ 0 := by
        intro h0
        have hmap := congr_arg (BD.chartEquiv α) h0
        rw [map_zero] at hmap
        have hval : BD.chartEquiv α (HomogeneousLocalization.Away.isLocalizationElem
            (BD.mkSV_X_mem α) (BD.mkSV_X_mem β)) = BD.chartP α β := by
          have heq : HomogeneousLocalization.Away.isLocalizationElem
              (BD.mkSV_X_mem α) (BD.mkSV_X_mem β) = BD.awayW α β := by
            apply HomogeneousLocalization.val_injective
            simp [awayW, HomogeneousLocalization.Away.val_mk,
              HomogeneousLocalization.Away.isLocalizationElem]
          rw [heq]
          change BD.chartToPoly α (BD.awayW α β) = BD.chartP α β
          rw [awayW, BD.chartToPoly_mk, chartSVHom_mk]
          simp [chartPVHom]
        rw [hval] at hmap
        exact BD.chartP_ne_zero α β hmap
      let botP : PrimeSpectrum (HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X α))) :=
        ⟨⊥, Ideal.isPrime_bot⟩
      have hbot_mem : botP ∈ PrimeSpectrum.basicOpen
          (HomogeneousLocalization.Away.isLocalizationElem (BD.mkSV_X_mem α) (BD.mkSV_X_mem β)) := by
        simp [PrimeSpectrum.mem_basicOpen, botP, helem_ne]
      have hmem_pre : botP ∈ f ⁻¹ᵁ Proj.basicOpen BD.𝒜_V (BD.mkSV (MvPolynomial.X β)) := by
        rw [hpre]; exact hbot_mem
      have hmem_α : f.base botP ∈ Proj.basicOpen BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) := by
        rw [← Proj.opensRange_awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) (BD.mkSV_X_mem α) Nat.one_pos]
        exact ⟨botP, rfl⟩
      exact ⟨f.base botP, hmem_α, hmem_pre⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced BD.Vbar

/-- Open subscheme `E_i = V|_{W_i} = ⋃_{α : α i = 0} D₊(w_α)` of `Vbar`. -/
noncomputable def E (i : Fin BD.r) : BD.Vbar.Opens :=
  letI := BD.gradedAlgebra_V
  ⨆ α : { α : BD.Idx // α i = 0 }, Proj.basicOpen BD.𝒜_V (BD.mkSV (MvPolynomial.X α.1))

/-- Open subscheme `V = ⋃_i E_i` of `Vbar`. -/
noncomputable def V : BD.Vbar.Opens :=
  ⨆ i : Fin BD.r, BD.E i

lemma nonempty_E (i : Fin BD.r) : Nonempty (BD.E i).toScheme := by
  letI : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let α0 : { α : BD.Idx // α i = 0 } := ⟨fun _ => 0, rfl⟩
  haveI : IsDomain (HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X α0.1))) :=
    BD.isDomain_away_V α0.1
  let f := Proj.awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X α0.1)) (BD.mkSV_X_mem α0.1) Nat.one_pos
  let x : PrimeSpectrum (HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X α0.1))) :=
    ⟨⊥, Ideal.isPrime_bot⟩
  have hx : f.base x ∈ BD.E i := by
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨α0, ?_⟩
    rw [← Proj.opensRange_awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X α0.1)) (BD.mkSV_X_mem α0.1) Nat.one_pos]
    exact ⟨x, rfl⟩
  exact ⟨⟨f.base x, hx⟩⟩

lemma isIntegral_E (i : Fin BD.r) : IsIntegral (BD.E i).toScheme := by
  haveI : IsIntegral BD.Vbar := BD.isIntegral_Vbar
  haveI : Nonempty (BD.E i).toScheme := BD.nonempty_E i
  exact isIntegral_of_isOpenImmersion (BD.E i).ι

lemma isIntegral_V : IsIntegral BD.V.toScheme := by
  haveI : IsIntegral BD.Vbar := BD.isIntegral_Vbar
  let i0 : Fin BD.r := ⟨0, BD.hr⟩
  haveI : Nonempty (BD.E i0).toScheme := BD.nonempty_E i0
  haveI : Nonempty BD.V.toScheme := by
    obtain ⟨⟨x, hx⟩⟩ := BD.nonempty_E i0
    exact ⟨⟨x, TopologicalSpace.Opens.mem_iSup.mpr ⟨i0, hx⟩⟩⟩
  exact isIntegral_of_isOpenImmersion BD.V.ι

/-! ### `Zbar = Proj S_Z` and the closed immersion `ι_Z : Zbar ⟶ Vbar` -/

lemma IZ_isHomogeneous :
    letI := MvPolynomial.gradedAlgebra (σ := BD.Idx) (R := k)
    BD.IZ.IsHomogeneous (MvPolynomial.homogeneousSubmodule BD.Idx k) := by
  rw [← BD.hIZ_eq]
  refine mvPoly_isHomogeneous_of_span (Set.range BD.F) ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨BD.degF a, BD.hF_hom a⟩

abbrev SZ : Type u := BD.PW ⧸ BD.IZ

noncomputable def mkSZ : BD.PW →+* BD.SZ := Ideal.Quotient.mk BD.IZ

noncomputable def 𝒜_Z : ℕ → Submodule k BD.SZ :=
  quotGraded (MvPolynomial.homogeneousSubmodule BD.Idx k) BD.IZ

noncomputable def gradedAlgebra_Z : GradedAlgebra BD.𝒜_Z := by
  letI := MvPolynomial.gradedAlgebra (σ := BD.Idx) (R := k)
  exact quotGradedAlgebra (MvPolynomial.homogeneousSubmodule BD.Idx k) BD.IZ BD.IZ_isHomogeneous

lemma mkSZ_X_mem (α : BD.Idx) : BD.mkSZ (MvPolynomial.X α) ∈ BD.𝒜_Z 1 :=
  ⟨MvPolynomial.X α, MvPolynomial.isHomogeneous_X k α, rfl⟩

noncomputable abbrev Zbar : Scheme.{u} :=
  letI := BD.gradedAlgebra_Z
  Proj BD.𝒜_Z

/-- Open subscheme `Z_open i = Zbar ∩ W_i = ⋃_{α : α i = 0} D₊(w_α)` of `Zbar`. -/
noncomputable def Z_open (i : Fin BD.r) : BD.Zbar.Opens :=
  letI := BD.gradedAlgebra_Z
  ⨆ α : { α : BD.Idx // α i = 0 }, Proj.basicOpen BD.𝒜_Z (BD.mkSZ (MvPolynomial.X α.1))

/-- Ring hom `PV →+* PW` killing all `v_{c, γ}` and keeping `w_α`. -/
noncomputable def zeroSecPV : BD.PV →+* BD.PW :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.constantCoeff) MvPolynomial.X

lemma zeroSecPV_map_C (Q : BD.PW) :
    BD.zeroSecPV (MvPolynomial.map MvPolynomial.C Q) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [zeroSecPV]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p γ hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.map_X, zeroSecPV, MvPolynomial.eval₂Hom_X']

lemma zeroSecPV_isHomogeneous {d : ℕ} {P : BD.PV} (hP : P.IsHomogeneous d) :
    (BD.zeroSecPV P).IsHomogeneous d := by
  have h1 : BD.zeroSecPV P = MvPolynomial.map MvPolynomial.constantCoeff P := by
    rw [zeroSecPV, MvPolynomial.map_eq_eval₂Hom_C_comp]
  rw [h1]
  exact hP.map MvPolynomial.constantCoeff

lemma zeroSecPV_maps_IV_le_IZ : Ideal.map BD.zeroSecPV BD.IV ≤ BD.IZ := by
  rw [Ideal.map_le_iff_le_comap, IV, Ideal.span_le]
  rintro p ((⟨α, β, i, rfl⟩ | ⟨c, α, γ, rfl⟩) | ⟨a, rfl⟩)
  · simp only [SetLike.mem_coe, Ideal.mem_comap, zeroSecPV, map_sub, map_mul, MvPolynomial.eval₂Hom_X']
    exact BD.hIW (Ideal.subset_span ⟨α, β, i, rfl⟩)
  · simp [zeroSecPV]
  · simp only [SetLike.mem_coe, Ideal.mem_comap, map_sub, map_sum, map_mul, map_pow,
      BD.zeroSecPV_map_C]
    simp only [zeroSecPV, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      MvPolynomial.constantCoeff_X, map_zero, zero_mul, Finset.sum_const_zero, zero_sub]
    exact neg_mem (BD.hIZ_eq ▸ Ideal.subset_span ⟨a, rfl⟩)

/-- Graded ring hom `π_0 : 𝒜_V →+*ᵍ 𝒜_Z` sending `v_{c, γ} ↦ 0, w_α ↦ w_α`. -/
noncomputable def π_0_ringHom : BD.SV →+* BD.SZ :=
  Ideal.Quotient.lift BD.IV (BD.mkSZ.comp BD.zeroSecPV) fun p hp => by
    change Ideal.Quotient.mk BD.IZ (BD.zeroSecPV p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact BD.zeroSecPV_maps_IV_le_IZ (Ideal.mem_map_of_mem _ hp)

@[simp] lemma π_0_ringHom_mk (P : BD.PV) :
    BD.π_0_ringHom (BD.mkSV P) = BD.mkSZ (BD.zeroSecPV P) := rfl

noncomputable def π_0 : GradedRingHom BD.𝒜_V BD.𝒜_Z where
  toRingHom := BD.π_0_ringHom
  map_mem := by
    rintro d _ ⟨P, hP, rfl⟩
    exact ⟨BD.zeroSecPV P, BD.zeroSecPV_isHomogeneous hP, rfl⟩

lemma π_0_irrelevant :
    letI := BD.gradedAlgebra_V
    letI := BD.gradedAlgebra_Z
    HomogeneousIdeal.irrelevant BD.𝒜_Z ≤
      (HomogeneousIdeal.irrelevant BD.𝒜_V).map BD.π_0 := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra BD.𝒜_Z := BD.gradedAlgebra_Z
  change (HomogeneousIdeal.irrelevant BD.𝒜_Z).toIdeal ≤
    ((HomogeneousIdeal.irrelevant BD.𝒜_V).map BD.π_0).toIdeal
  have hirrZ : (HomogeneousIdeal.irrelevant BD.𝒜_Z).toIdeal ≤
      Ideal.span (Set.range fun α : BD.Idx => BD.mkSZ (MvPolynomial.X α)) :=
    quotGraded3_irrelevant_le_span_X BD.IZ BD.IZ_isHomogeneous
  refine hirrZ.trans ?_
  rw [Ideal.span_le]
  rintro _ ⟨α, rfl⟩
  have hmem : BD.mkSV (MvPolynomial.X α) ∈ (HomogeneousIdeal.irrelevant BD.𝒜_V).toIdeal := by
    change BD.mkSV (MvPolynomial.X α) ∈ HomogeneousIdeal.irrelevant BD.𝒜_V
    rw [HomogeneousIdeal.mem_irrelevant_iff]
    exact DirectSum.decompose_of_mem_ne BD.𝒜_V (BD.mkSV_X_mem α) Nat.one_ne_zero
  have hmap : (BD.π_0 : BD.SV →+* BD.SZ) (BD.mkSV (MvPolynomial.X α)) ∈
      ((HomogeneousIdeal.irrelevant BD.𝒜_V).map BD.π_0).toIdeal :=
    Ideal.mem_map_of_mem (BD.π_0 : BD.SV →+* BD.SZ) hmem
  have heq : (BD.π_0 : BD.SV →+* BD.SZ) (BD.mkSV (MvPolynomial.X α)) =
      BD.mkSZ (MvPolynomial.X α) := by
    change BD.mkSZ (BD.zeroSecPV (MvPolynomial.X α)) = _
    simp [zeroSecPV]
  rwa [heq] at hmap

/-- The closed immersion `ι_Z : Zbar ⟶ Vbar` cutting out the zero section `V(v)`. -/
noncomputable def ι_Z : BD.Zbar ⟶ BD.Vbar :=
  letI := BD.gradedAlgebra_V
  letI := BD.gradedAlgebra_Z
  Proj.map BD.π_0 BD.π_0_irrelevant

lemma ι_Z_preimage_basicOpen (α : BD.Idx) :
    letI := BD.gradedAlgebra_V
    letI := BD.gradedAlgebra_Z
    BD.ι_Z ⁻¹ᵁ Proj.basicOpen BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) =
      Proj.basicOpen BD.𝒜_Z (BD.mkSZ (MvPolynomial.X α)) := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra BD.𝒜_Z := BD.gradedAlgebra_Z
  change Proj.map BD.π_0 BD.π_0_irrelevant ⁻¹ᵁ Proj.basicOpen BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) = _
  rw [Proj.map_preimage_basicOpen]
  simp [π_0, zeroSecPV]

lemma ι_Z_preimage_E (i : Fin BD.r) :
    BD.ι_Z ⁻¹ᵁ BD.E i = BD.Z_open i := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra BD.𝒜_Z := BD.gradedAlgebra_Z
  unfold Z_open E ι_Z Vbar Zbar
  rw [Scheme.Hom.preimage_iSup]
  refine iSup_congr fun α => BD.ι_Z_preimage_basicOpen α.1

lemma awayMap_π_0_surjective (α : BD.Idx) :
    letI := BD.gradedAlgebra_V
    letI := BD.gradedAlgebra_Z
    Function.Surjective (HomogeneousLocalization.Away.map BD.π_0 (BD.mkSV (MvPolynomial.X α))) := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra BD.𝒜_Z := BD.gradedAlgebra_Z
  intro y
  have hXαZ : BD.π_0 (BD.mkSV (MvPolynomial.X α)) ∈ BD.𝒜_Z 1 := BD.π_0.2 (BD.mkSV_X_mem α)
  obtain ⟨n, num_z, hnum_z, rfl⟩ := HomogeneousLocalization.Away.mk_surjective BD.𝒜_Z hXαZ y
  have hnum_ex : ∃ Q ∈ MvPolynomial.homogeneousSubmodule BD.Idx k (n • 1),
      BD.mkSZ Q = num_z := hnum_z
  obtain ⟨Q, hQ_hom, hQ_eq⟩ := hnum_ex
  let P : BD.PV := MvPolynomial.map MvPolynomial.C Q
  have hP_hom : BD.mkSV P ∈ BD.𝒜_V (n • 1) := ⟨P, hQ_hom.map MvPolynomial.C, rfl⟩
  refine ⟨HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) n (BD.mkSV P) hP_hom, ?_⟩
  rw [HomogeneousLocalization.Away.map_mk]
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.Away.val_mk]
  congr 1
  change BD.π_0_ringHom (BD.mkSV P) = num_z
  rw [BD.π_0_ringHom_mk, BD.zeroSecPV_map_C, hQ_eq]

lemma isClosedImmersion_ι_Z : IsClosedImmersion BD.ι_Z := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra BD.𝒜_Z := BD.gradedAlgebra_Z
  have hirr : (HomogeneousIdeal.irrelevant BD.𝒜_V).toIdeal ≤
      Ideal.span (Set.range fun α : BD.Idx => BD.mkSV (MvPolynomial.X α)) :=
    quotGraded3_irrelevant_le_span_X BD.IV BD.IV_isHomogeneous
  let 𝒰 : (Proj BD.𝒜_V).AffineOpenCover :=
    Proj.affineOpenCoverOfIrrelevantLESpan BD.𝒜_V
      (fun α : BD.Idx => BD.mkSV (MvPolynomial.X α))
      (m := fun _ => 1)
      (fun α => BD.mkSV_X_mem α)
      (fun _ => Nat.one_pos)
      hirr
  change IsClosedImmersion (Proj.map BD.π_0 BD.π_0_irrelevant)
  refine IsZariskiLocalAtTarget.of_openCover 𝒰.openCover fun (α : BD.Idx) => ?_
  change IsClosedImmersion (pullback.snd (Proj.map BD.π_0 BD.π_0_irrelevant)
    (Proj.awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) (BD.mkSV_X_mem α) Nat.one_pos))
  have hsq := Proj.awayι_comp_map BD.π_0 BD.π_0_irrelevant Nat.one_pos (BD.mkSV (MvPolynomial.X α))
    (BD.mkSV_X_mem α)
  let hpull_iso : pullback (Proj.map BD.π_0 BD.π_0_irrelevant)
        (Proj.awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) (BD.mkSV_X_mem α) Nat.one_pos) ≅
      Spec (.of (HomogeneousLocalization.Away BD.𝒜_Z (BD.π_0 (BD.mkSV (MvPolynomial.X α))))) := by
    refine IsOpenImmersion.isoOfRangeEq
      (pullback.fst (Proj.map BD.π_0 BD.π_0_irrelevant)
        (Proj.awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) (BD.mkSV_X_mem α) Nat.one_pos))
      (Proj.awayι BD.𝒜_Z (BD.π_0 (BD.mkSV (MvPolynomial.X α)))
        (BD.π_0.2 (BD.mkSV_X_mem α)) Nat.one_pos) ?_
    rw [IsOpenImmersion.range_pullbackFst]
    change (Proj.map BD.π_0 BD.π_0_irrelevant ⁻¹ᵁ
        (Proj.awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) (BD.mkSV_X_mem α) Nat.one_pos).opensRange :
        Set (Proj BD.𝒜_Z)) =
      ((Proj.awayι BD.𝒜_Z (BD.π_0 (BD.mkSV (MvPolynomial.X α)))
        (BD.π_0.2 (BD.mkSV_X_mem α)) Nat.one_pos).opensRange : Set (Proj BD.𝒜_Z))
    rw [Proj.opensRange_awayι, Proj.opensRange_awayι]
    rfl
  have hcomm : hpull_iso.inv ≫ pullback.snd (Proj.map BD.π_0 BD.π_0_irrelevant)
        (Proj.awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) (BD.mkSV_X_mem α) Nat.one_pos) =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map BD.π_0
        (BD.mkSV (MvPolynomial.X α)))) := by
    rw [← cancel_mono (Proj.awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) (BD.mkSV_X_mem α) Nat.one_pos),
      Category.assoc, ← pullback.condition, ← Category.assoc]
    have hfst : hpull_iso.inv ≫ pullback.fst (Proj.map BD.π_0 BD.π_0_irrelevant)
        (Proj.awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) (BD.mkSV_X_mem α) Nat.one_pos) =
        Proj.awayι BD.𝒜_Z (BD.π_0 (BD.mkSV (MvPolynomial.X α)))
          (BD.π_0.2 (BD.mkSV_X_mem α)) Nat.one_pos :=
      IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
    rw [hfst, hsq]
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) hpull_iso.inv, hcomm]
  exact IsClosedImmersion.spec_of_surjective _ (BD.awayMap_π_0_surjective α)

private lemma ker_awayMap_π_0_part1 (α : BD.Idx) (n : ℕ) (Q : BD.PW) (hQ_hom : Q.IsHomogeneous (n • 1))
    (M : ℕ) (hXMQ_mem : (MvPolynomial.X α : BD.PW) ^ M * Q ∈ BD.IZ) :
    letI := BD.gradedAlgebra_V
    HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) n
      (BD.mkSV (MvPolynomial.map MvPolynomial.C Q)) (BD.mkSV_mem_𝒜 (hQ_hom.map MvPolynomial.C)) ∈
      Ideal.span (Set.range fun p : BD.Col × BD.Idx => BD.awayV α p.1 p.2) := by
  classical
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  rw [← BD.hIZ_eq, Ideal.mem_span_range_iff_exists_fun] at hXMQ_mem
  obtain ⟨G, hG⟩ := hXMQ_mem
  have hXMQ_hom : ((MvPolynomial.X α : BD.PW) ^ M * Q).IsHomogeneous (M + n) := by
    have h1 : ((MvPolynomial.X α : BD.PW) ^ M).IsHomogeneous M := by
      simpa using (MvPolynomial.isHomogeneous_X k α).pow M
    have h2 : Q.IsHomogeneous n := by simpa using hQ_hom
    exact h1.mul h2
  let H : Fin BD.s → BD.PW := fun a =>
    if BD.degF a ≤ M + n then MvPolynomial.homogeneousComponent (M + n - BD.degF a) (G a) else 0
  have hG_hom : (MvPolynomial.X α : BD.PW) ^ M * Q = ∑ a : Fin BD.s, H a * BD.F a := by
    have hcomp := congr_arg (MvPolynomial.homogeneousComponent (M + n)) hG
    rw [MvPolynomial.homogeneousComponent_eq_self hXMQ_hom, map_sum] at hcomp
    rw [← hcomp]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hGa : G a = ∑ d ∈ Finset.range ((G a).totalDegree + 1),
        MvPolynomial.homogeneousComponent d (G a) :=
      (MvPolynomial.sum_homogeneousComponent (G a)).symm
    conv_lhs => rw [hGa, Finset.sum_mul, map_sum]
    have hterm : ∀ d : ℕ, MvPolynomial.homogeneousComponent (M + n)
        (MvPolynomial.homogeneousComponent d (G a) * BD.F a) =
        if d + BD.degF a = M + n then MvPolynomial.homogeneousComponent d (G a) * BD.F a else 0 := by
      intro d
      have hdh : (MvPolynomial.homogeneousComponent d (G a) * BD.F a).IsHomogeneous (d + BD.degF a) :=
        (MvPolynomial.homogeneousComponent_isHomogeneous d (G a)).mul (BD.hF_hom a)
      split_ifs with heq
      · rw [← heq]
        exact MvPolynomial.homogeneousComponent_eq_self hdh
      · exact MvPolynomial.homogeneousComponent_eq_zero' (M + n) _ fun e he => by
          have hdeg := hdh (MvPolynomial.mem_support_iff.mp he)
          have heq_deg : Finsupp.degree e = d + BD.degF a := by
            simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using hdeg
          rw [heq_deg]
          exact heq
    simp_rw [hterm]
    dsimp only [H]
    split_ifs with hle
    · by_cases hlt : M + n - BD.degF a < (G a).totalDegree + 1
      · rw [Finset.sum_eq_single (M + n - BD.degF a)]
        · rw [if_pos (Nat.sub_add_cancel hle)]
        · intro d _ hne; rw [if_neg]; omega
        · intro h; exact absurd (Finset.mem_range.mpr hlt) h
      · rw [Finset.sum_eq_zero]
        · symm
          rw [MvPolynomial.homogeneousComponent_eq_zero (M + n - BD.degF a) (G a) (by omega), zero_mul]
        · intro d hd; rw [Finset.mem_range] at hd; rw [if_neg]; omega
    · rw [Finset.sum_eq_zero, zero_mul]
      intro d _; rw [if_neg]; omega
  let P0 : BD.PV := MvPolynomial.map MvPolynomial.C Q
  have hterm_hom : ∀ (a : Fin BD.s) (hle : BD.degF a ≤ M + n) (γ : BD.Idx),
      (MvPolynomial.map MvPolynomial.C (H a) * (MvPolynomial.X γ : BD.PV) ^ (BD.degF a)).IsHomogeneous ((M + n) • 1) := by
    intro a hle γ
    have hHa : (H a).IsHomogeneous (M + n - BD.degF a) := by
      simp only [H, hle, ↓reduceIte]
      exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
    have h1 : (MvPolynomial.map MvPolynomial.C (H a)).IsHomogeneous (M + n - BD.degF a) :=
      hHa.map (MvPolynomial.C (σ := BD.Col × BD.Idx) (R := k))
    have h2 : ((MvPolynomial.X γ : BD.PV) ^ (BD.degF a)).IsHomogeneous (BD.degF a) := by
      simpa using (MvPolynomial.isHomogeneous_X BD.BV γ).pow (BD.degF a)
    have h3 := h1.mul h2
    rw [Nat.sub_add_cancel hle] at h3
    rwa [smul_eq_mul, mul_one]
  let piece : Fin BD.s → HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) := fun a =>
    if hle : BD.degF a ≤ M + n then
      ∑ γ : BD.Idx, BD.awayV α (Sum.inl (a, γ)) γ *
        HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) (M + n)
          (BD.mkSV (MvPolynomial.map MvPolynomial.C (H a) * (MvPolynomial.X γ) ^ (BD.degF a)))
          (BD.mkSV_mem_𝒜 (hterm_hom a hle γ))
    else 0
  have hP0_eq : HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) n
      (BD.mkSV P0) (BD.mkSV_mem_𝒜 (hQ_hom.map MvPolynomial.C)) = ∑ a : Fin BD.s, piece a := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.Away.val_mk, ← HomogeneousLocalization.algebraMap_apply, map_sum]
    have hshift : Localization.mk (BD.mkSV P0)
          (⟨(BD.mkSV (MvPolynomial.X α)) ^ n, ⟨n, rfl⟩⟩ :
            Submonoid.powers (BD.mkSV (MvPolynomial.X α))) =
        Localization.mk (BD.mkSV ((MvPolynomial.X α) ^ M * P0))
          (⟨(BD.mkSV (MvPolynomial.X α)) ^ (M + n), ⟨M + n, rfl⟩⟩ :
            Submonoid.powers (BD.mkSV (MvPolynomial.X α))) := by
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, map_mul, map_pow, pow_add]
      ring
    rw [hshift]
    have hmap_eq : (MvPolynomial.X α : BD.PV) ^ M * P0 =
        ∑ a : Fin BD.s, MvPolynomial.map MvPolynomial.C (H a) * MvPolynomial.map MvPolynomial.C (BD.F a) := by
      have := congr_arg (MvPolynomial.map (MvPolynomial.C (σ := BD.Col × BD.Idx) (R := k))) hG_hom
      simpa [P0, map_mul, map_pow, map_sum] using this
    rw [hmap_eq, map_sum, Localization.mk_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [piece]
    split_ifs with hle
    · rw [map_sum, map_mul, ← BD.mkSV_bundleEq a, Finset.mul_sum, Localization.mk_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [HomogeneousLocalization.algebraMap_apply, awayV, HomogeneousLocalization.Away.val_mk,
        Localization.mk_mul, pow_zero, map_mul, map_pow]
      congr 1
      · ring
      · ext; simp
    · have hHa0 : H a = 0 := by simp [H, hle]
      rw [hHa0, map_zero, zero_mul, map_zero, Localization.mk_zero, map_zero]
  rw [hP0_eq]
  refine Ideal.sum_mem _ fun a _ => ?_
  dsimp only [piece]
  split_ifs with hle
  · refine Ideal.sum_mem _ fun γ _ => Ideal.mul_mem_right _ _ ?_
    exact Ideal.subset_span ⟨(Sum.inl (a, γ), γ), rfl⟩
  · exact Ideal.zero_mem _

private lemma ker_awayMap_π_0_part2 (α : BD.Idx) (n : ℕ) (Pplus : BD.PV)
    (hPplus_hom : Pplus.IsHomogeneous (n • 1))
    (hconst0 : ∀ e : BD.Idx →₀ ℕ, MvPolynomial.constantCoeff (MvPolynomial.coeff e Pplus) = 0) :
    letI := BD.gradedAlgebra_V
    HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) n
      (BD.mkSV Pplus) (BD.mkSV_mem_𝒜 hPplus_hom) ∈
      Ideal.span (Set.range fun p : BD.Col × BD.Idx => BD.awayV α p.1 p.2) := by
  classical
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  have hdeg_e : ∀ e ∈ Pplus.support, Finsupp.degree e = n • 1 := fun e he => by
    have h := hPplus_hom (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using h
  have hPplus_eq : HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) n
      (BD.mkSV Pplus) (BD.mkSV_mem_𝒜 hPplus_hom) =
      ∑ e ∈ Pplus.support.attach,
        HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) n
          (BD.mkSV (MvPolynomial.monomial e.1 (MvPolynomial.coeff e.1 Pplus)))
          (BD.mkSV_mem_𝒜 (MvPolynomial.isHomogeneous_monomial _ (hdeg_e e.1 e.2))) := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.Away.val_mk, ← HomogeneousLocalization.algebraMap_apply, map_sum]
    conv_lhs => rw [MvPolynomial.as_sum Pplus, map_sum, Localization.mk_sum]
    rw [← Finset.sum_attach Pplus.support]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk]
  rw [hPplus_eq]
  refine Ideal.sum_mem _ fun e _ => ?_
  set b : BD.BV := MvPolynomial.coeff e.1 Pplus
  have hb0 : MvPolynomial.constantCoeff b = 0 := hconst0 e.1
  have hb_mem : b ∈ Ideal.span (Set.range (MvPolynomial.X (R := k) (σ := BD.Col × BD.Idx))) := by
    have h := mvPoly_sub_const_mem_span_X b
    rwa [hb0, map_zero, sub_zero] at h
  rw [Ideal.mem_span_range_iff_exists_fun] at hb_mem
  obtain ⟨c_fn, hc_fn⟩ := hb_mem
  have hterm_eq : HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) n
      (BD.mkSV (MvPolynomial.monomial e.1 b))
      (BD.mkSV_mem_𝒜 (MvPolynomial.isHomogeneous_monomial b (hdeg_e e.1 e.2))) =
      ∑ p : BD.Col × BD.Idx, BD.awayV α p.1 p.2 *
        HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) n
          (BD.mkSV (MvPolynomial.monomial e.1 (c_fn p)))
          (BD.mkSV_mem_𝒜 (MvPolynomial.isHomogeneous_monomial (c_fn p) (hdeg_e e.1 e.2))) := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.Away.val_mk, ← HomogeneousLocalization.algebraMap_apply, map_sum,
      ← hc_fn, map_sum, map_sum, Localization.mk_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.val_mul]
    simp only [awayV, HomogeneousLocalization.Away.val_mk, Localization.mk_mul, pow_zero, ← map_mul]
    congr 1
    · rw [MvPolynomial.C_mul_monomial, mul_comm (MvPolynomial.X p)]
    · ext; simp
  rw [hterm_eq]
  refine Ideal.sum_mem _ fun p _ => Ideal.mul_mem_right _ _ ?_
  exact Ideal.subset_span ⟨p, rfl⟩

/-- **Scheme-theoretic zero fiber lemma**: on every chart `D₊(w_α)`, the kernel of
`(S_V)_{(w_α)} → (S_Z)_{(w_α)}` is EXACTLY the ideal generated by `{ v_{c, γ} }`. -/
lemma ker_awayMap_π_0 (α : BD.Idx) :
    letI := BD.gradedAlgebra_V
    letI := BD.gradedAlgebra_Z
    RingHom.ker (HomogeneousLocalization.Away.map BD.π_0 (BD.mkSV (MvPolynomial.X α))) =
      Ideal.span (Set.range fun p : BD.Col × BD.Idx => BD.awayV α p.1 p.2) := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra BD.𝒜_Z := BD.gradedAlgebra_Z
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨n, num_v, hnum_v, rfl⟩ :=
      HomogeneousLocalization.Away.mk_surjective BD.𝒜_V (BD.mkSV_X_mem α) x
    have hnum_ex : ∃ P ∈ MvPolynomial.homogeneousSubmodule BD.Idx BD.BV (n • 1),
        BD.mkSV P = num_v := hnum_v
    obtain ⟨P, hP_hom, hP_eq⟩ := hnum_ex
    let Q : BD.PW := BD.zeroSecPV P
    let P0 : BD.PV := MvPolynomial.map MvPolynomial.C Q
    let Pplus : BD.PV := P - P0
    have hQ_hom : Q.IsHomogeneous (n • 1) := BD.zeroSecPV_isHomogeneous hP_hom
    have hP0_hom : P0.IsHomogeneous (n • 1) := hQ_hom.map MvPolynomial.C
    have hPplus_hom : Pplus.IsHomogeneous (n • 1) := hP_hom.sub hP0_hom
    have hsplit : HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) n num_v hnum_v =
        HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) n (BD.mkSV P0) (BD.mkSV_mem_𝒜 hP0_hom) +
        HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) n (BD.mkSV Pplus) (BD.mkSV_mem_𝒜 hPplus_hom) := by
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_add, HomogeneousLocalization.Away.val_mk,
        HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
        Localization.add_mk_self, ← map_add, ← hP_eq]
      congr 1; simp [Pplus]
    rw [hsplit]
    refine Ideal.add_mem _ ?_ ?_
    · rw [HomogeneousLocalization.Away.map_mk] at hx
      have hval0 : (HomogeneousLocalization.Away.mk BD.𝒜_Z (BD.π_0.2 (BD.mkSV_X_mem α)) n
          (BD.π_0 num_v) (BD.π_0.2 hnum_v)).val = 0 := by
        rw [hx, HomogeneousLocalization.val_zero]
      rw [HomogeneousLocalization.Away.val_mk, ← hP_eq,
        Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at hval0
      rcases hval0 with ⟨⟨_, M, rfl⟩, hM⟩
      have hXMQ_mem : (MvPolynomial.X α : BD.PW) ^ M * Q ∈ BD.IZ := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change BD.mkSZ ((MvPolynomial.X α) ^ M * Q) = 0
        rw [map_mul, map_pow]
        simpa [π_0, zeroSecPV, Q] using hM
      exact BD.ker_awayMap_π_0_part1 α n Q hQ_hom M hXMQ_mem
    · refine BD.ker_awayMap_π_0_part2 α n Pplus hPplus_hom fun e => ?_
      change MvPolynomial.constantCoeff (MvPolynomial.coeff e (P - MvPolynomial.map MvPolynomial.C (BD.zeroSecPV P))) = 0
      rw [MvPolynomial.coeff_sub, map_sub]
      have hcoeff : MvPolynomial.coeff e (MvPolynomial.map (MvPolynomial.C (σ := BD.Col × BD.Idx)) (BD.zeroSecPV P)) =
          MvPolynomial.C (σ := BD.Col × BD.Idx) (MvPolynomial.constantCoeff (MvPolynomial.coeff e P)) := by
        rw [MvPolynomial.coeff_map]
        have hzero : BD.zeroSecPV P = MvPolynomial.map MvPolynomial.constantCoeff P := by
          rw [zeroSecPV, MvPolynomial.map_eq_eval₂Hom_C_comp]
        rw [hzero, MvPolynomial.coeff_map]
      rw [hcoeff, MvPolynomial.constantCoeff_C, sub_self]
  · rw [Ideal.span_le]
    rintro _ ⟨⟨c, γ⟩, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change HomogeneousLocalization.Away.map BD.π_0 (BD.mkSV (MvPolynomial.X α))
      (HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) 0
        (BD.mkSV (MvPolynomial.C (MvPolynomial.X (c, γ))))
        (by simpa using BD.mkSV_C_mem (MvPolynomial.X (c, γ)))) = 0
    rw [HomogeneousLocalization.Away.map_mk]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_zero, HomogeneousLocalization.Away.val_mk]
    have h0 : BD.π_0 (BD.mkSV (MvPolynomial.C (MvPolynomial.X (c, γ)))) = 0 := by
      change BD.mkSZ (BD.zeroSecPV (MvPolynomial.C (MvPolynomial.X (c, γ)))) = 0
      simp [zeroSecPV]
    rw [h0, Localization.mk_zero]

/-! ### Part 3C: Projective model `E_proj i ≅ E i`, proper morphism `b i`, and off-`h = 0` closed immersion -/

/-- Base coordinate ring `B_i = k[y_0, ..., y_{n_i - 1}, v_{c, γ}]` of `D_i = 𝔸^{n_i} × 𝔸^M`. -/
abbrev B (i : Fin BD.r) : Type u := MvPolynomial (Fin (BD.n i) ⊕ (BD.Col × BD.Idx)) k

/-- Canonical inclusion `BV →+* B i` sending `v_{c, γ} ↦ v_{c, γ}`. -/
noncomputable def bvToB (i : Fin BD.r) : BD.BV →+* BD.B i :=
  (MvPolynomial.rename Sum.inr).toRingHom

/-- Segre indices with `i`-th coordinate equal to `0` (indexing the affine charts of `E_i`). -/
abbrev IdxE (i : Fin BD.r) : Type := { α : BD.Idx // α i = 0 }

instance (i : Fin BD.r) : Fintype (BD.IdxE i) := inferInstance
instance (i : Fin BD.r) : DecidableEq (BD.IdxE i) := inferInstance

/-- Replace the `i`-th coordinate of `α` by `0`. -/
def zeroAt (i : Fin BD.r) (α : BD.Idx) : BD.IdxE i :=
  ⟨Function.update α i 0, Function.update_self i 0 α⟩

/-- The `y`-factor for coordinate `α i`: `1` if `α i = 0`, and `y_m` if `α i = m.succ`. -/
noncomputable def yFactor (i : Fin BD.r) (α : BD.Idx) : BD.B i :=
  Fin.cases 1 (fun m => MvPolynomial.X (Sum.inl m)) (α i)

/-- Ambient graded polynomial ring `B_i[w'_β]` (`β : IdxE i`) for `E_proj i`. -/
abbrev PE (i : Fin BD.r) : Type u := MvPolynomial (BD.IdxE i) (BD.B i)

/-- Degree-1 element `w̃_α = yFactor i α * w'_{zeroAt i α}` in `PE i`. -/
noncomputable def wTilde (i : Fin BD.r) (α : BD.Idx) : BD.PE i :=
  MvPolynomial.C (BD.yFactor i α) * MvPolynomial.X (BD.zeroAt i α)

lemma wTilde_eq_X (i : Fin BD.r) (β : BD.IdxE i) :
    BD.wTilde i β.1 = MvPolynomial.X β := by
  unfold wTilde yFactor
  rw [β.2, Fin.cases_zero, map_one, one_mul]
  congr 1
  apply Subtype.ext
  simpa [zeroAt, β.2] using Function.update_eq_self i β.1

lemma wTilde_update_succ (i : Fin BD.r) (β : BD.IdxE i) (m : Fin (BD.n i)) :
    BD.wTilde i (Function.update β.1 i m.succ) =
      MvPolynomial.C (MvPolynomial.X (Sum.inl m)) * MvPolynomial.X β := by
  unfold wTilde yFactor
  simp only [Function.update_self, Fin.cases_succ]
  congr 1
  congr 1
  apply Subtype.ext
  funext j
  by_cases hj : j = i
  · subst hj; simp [zeroAt, β.2]
  · simp [zeroAt, hj]

lemma wTilde_isHomogeneous (i : Fin BD.r) (α : BD.Idx) :
    (BD.wTilde i α).IsHomogeneous 1 := by
  unfold wTilde
  simpa using (MvPolynomial.isHomogeneous_C (BD.IdxE i) (BD.yFactor i α)).mul
    (MvPolynomial.isHomogeneous_X (BD.B i) (BD.zeroAt i α))

/-- Graded lift `PV →+* PE i` sending `v_{c, γ} ↦ v_{c, γ}` and `w_α ↦ w̃_α`. -/
noncomputable def liftPVtoPE (i : Fin BD.r) : BD.PV →+* BD.PE i :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (BD.bvToB i)) (BD.wTilde i)

lemma liftPVtoPE_isHomogeneous (i : Fin BD.r) {d : ℕ} {P : BD.PV} (hP : P.IsHomogeneous d) :
    (BD.liftPVtoPE i P).IsHomogeneous d := by
  classical
  rw [MvPolynomial.as_sum P, map_sum]
  change _ ∈ MvPolynomial.homogeneousSubmodule (BD.IdxE i) (BD.B i) d
  refine Submodule.sum_mem _ fun e he => ?_
  have he_deg : e.sum (fun _ k => k) = d := by
    have := hP (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [liftPVtoPE, MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
  have hprod : ∀ s : Finset BD.Idx,
      (∏ α ∈ s, (BD.wTilde i α) ^ e α).IsHomogeneous (∑ α ∈ s, e α) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact MvPolynomial.isHomogeneous_one _ _
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have h1 : ((BD.wTilde i a) ^ e a).IsHomogeneous (e a) := by
        simpa using (BD.wTilde_isHomogeneous i a).pow (e a)
      exact h1.mul ih
  have h0 : (MvPolynomial.C (BD.bvToB i (MvPolynomial.coeff e P)) : BD.PE i).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have hm := h0.mul (hprod e.support)
  rw [zero_add] at hm
  change _ ∈ MvPolynomial.homogeneousSubmodule (BD.IdxE i) (BD.B i) d
  rwa [show (∑ α ∈ e.support, e α) = d from he_deg] at hm

/-- Ideal `I_{E_i} = liftPVtoPE i (I_V) ⊆ PE i`. -/
noncomputable def IE (i : Fin BD.r) : Ideal (BD.PE i) :=
  Ideal.map (BD.liftPVtoPE i) BD.IV

lemma IE_isHomogeneous (i : Fin BD.r) :
    letI := MvPolynomial.gradedAlgebra (σ := BD.IdxE i) (R := BD.B i)
    (BD.IE i).IsHomogeneous (MvPolynomial.homogeneousSubmodule (BD.IdxE i) (BD.B i)) := by
  unfold IE IV
  rw [Ideal.map_span]
  refine mvPoly_isHomogeneous_of_span _ ?_
  rintro _ ⟨p, hp, rfl⟩
  have hhom : ∃ d : ℕ, p.IsHomogeneous d := by
    rcases hp with ((⟨α, β, j, rfl⟩ | ⟨c, α, γ, rfl⟩) | ⟨a, rfl⟩)
    · exact ⟨2, ((MvPolynomial.isHomogeneous_X _ α).mul (MvPolynomial.isHomogeneous_X _ β)).sub
        ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _))⟩
    · refine ⟨1, ?_⟩
      have h1 : (MvPolynomial.C (MvPolynomial.X (c, γ)) * MvPolynomial.X α : BD.PV).IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ α)
      have h2 : (MvPolynomial.C (MvPolynomial.X (c, α)) * MvPolynomial.X γ : BD.PV).IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ γ)
      exact h1.sub h2
    · refine ⟨BD.degF a, ?_⟩
      change _ ∈ MvPolynomial.homogeneousSubmodule BD.Idx BD.BV (BD.degF a)
      refine Submodule.sub_mem _ (Submodule.sum_mem _ fun α _ => ?_) ?_
      · have h1 : (MvPolynomial.C (MvPolynomial.X (Sum.inl (a, α), α) : BD.BV) *
            (MvPolynomial.X α : BD.PV) ^ (BD.degF a)).IsHomogeneous (BD.degF a) := by
          simpa using (MvPolynomial.isHomogeneous_C BD.Idx (MvPolynomial.X (Sum.inl (a, α), α) : BD.BV)).mul
            ((MvPolynomial.isHomogeneous_X BD.BV α).pow (BD.degF a))
        exact h1
      · exact (BD.hF_hom a).map MvPolynomial.C
  obtain ⟨d, hd⟩ := hhom
  exact ⟨d, BD.liftPVtoPE_isHomogeneous i hd⟩

/-- Graded coordinate ring `S_{E_i} = PE i ⧸ IE i` of `E_proj i`. -/
def SE (i : Fin BD.r) : Type u := BD.PE i ⧸ BD.IE i

noncomputable instance (i : Fin BD.r) : CommRing (BD.SE i) :=
  inferInstanceAs (CommRing (BD.PE i ⧸ BD.IE i))

noncomputable instance (i : Fin BD.r) : Algebra (BD.B i) (BD.SE i) :=
  inferInstanceAs (Algebra (BD.B i) (BD.PE i ⧸ BD.IE i))

noncomputable def mkSE (i : Fin BD.r) : BD.PE i →+* BD.SE i :=
  Ideal.Quotient.mk (BD.IE i)

noncomputable def 𝒜_E (i : Fin BD.r) : ℕ → Submodule (BD.B i) (BD.SE i) :=
  quotGraded (MvPolynomial.homogeneousSubmodule (BD.IdxE i) (BD.B i)) (BD.IE i)

noncomputable def gradedAlgebra_E (i : Fin BD.r) : GradedAlgebra (BD.𝒜_E i) := by
  letI := MvPolynomial.gradedAlgebra (σ := BD.IdxE i) (R := BD.B i)
  exact quotGradedAlgebra (MvPolynomial.homogeneousSubmodule (BD.IdxE i) (BD.B i))
    (BD.IE i) (BD.IE_isHomogeneous i)

lemma mkSE_mem_𝒜 (i : Fin BD.r) {d : ℕ} {Q : BD.PE i} (hQ : Q.IsHomogeneous d) :
    BD.mkSE i Q ∈ BD.𝒜_E i d :=
  ⟨Q, hQ, rfl⟩

lemma mkSE_X_mem (i : Fin BD.r) (β : BD.IdxE i) :
    BD.mkSE i (MvPolynomial.X β) ∈ BD.𝒜_E i 1 :=
  BD.mkSE_mem_𝒜 i (MvPolynomial.isHomogeneous_X (BD.B i) β)

lemma mkSE_C_mem (i : Fin BD.r) (b : BD.B i) :
    BD.mkSE i (MvPolynomial.C b) ∈ BD.𝒜_E i 0 :=
  BD.mkSE_mem_𝒜 i (MvPolynomial.isHomogeneous_C (BD.IdxE i) b)

/-- Projective model `E_proj i = Proj S_{E_i}` over `Spec B_i`. -/
noncomputable abbrev E_proj (i : Fin BD.r) : Scheme.{u} :=
  letI := BD.gradedAlgebra_E i
  Proj (BD.𝒜_E i)

/-- Graded ring hom `η_i : S_V →+* S_{E_i}` induced by `liftPVtoPE i`. -/
noncomputable def η_ringHom (i : Fin BD.r) : BD.SV →+* BD.SE i :=
  Ideal.Quotient.lift BD.IV ((BD.mkSE i).comp (BD.liftPVtoPE i)) fun p hp => by
    change Ideal.Quotient.mk (BD.IE i) (BD.liftPVtoPE i p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem (BD.liftPVtoPE i) hp

@[simp] lemma η_ringHom_mk (i : Fin BD.r) (P : BD.PV) :
    BD.η_ringHom i (BD.mkSV P) = BD.mkSE i (BD.liftPVtoPE i P) := rfl

noncomputable def η (i : Fin BD.r) : GradedRingHom BD.𝒜_V (BD.𝒜_E i) where
  toRingHom := BD.η_ringHom i
  map_mem := by
    rintro d _ ⟨P, hP, rfl⟩
    exact BD.mkSE_mem_𝒜 i (BD.liftPVtoPE_isHomogeneous i hP)

lemma η_mkSV_X (i : Fin BD.r) (β : BD.IdxE i) :
    BD.η i (BD.mkSV (MvPolynomial.X β.1)) = BD.mkSE i (MvPolynomial.X β) := by
  change BD.mkSE i (BD.liftPVtoPE i (MvPolynomial.X β.1)) = _
  rw [liftPVtoPE, MvPolynomial.eval₂Hom_X', BD.wTilde_eq_X i β]

lemma η_irrelevant (i : Fin BD.r) :
    letI := BD.gradedAlgebra_V
    letI := BD.gradedAlgebra_E i
    HomogeneousIdeal.irrelevant (BD.𝒜_E i) ≤
      (HomogeneousIdeal.irrelevant BD.𝒜_V).map (BD.η i) := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra (BD.𝒜_E i) := BD.gradedAlgebra_E i
  change (HomogeneousIdeal.irrelevant (BD.𝒜_E i)).toIdeal ≤
    ((HomogeneousIdeal.irrelevant BD.𝒜_V).map (BD.η i)).toIdeal
  have hirrE : (HomogeneousIdeal.irrelevant (BD.𝒜_E i)).toIdeal ≤
      Ideal.span (Set.range fun β : BD.IdxE i => BD.mkSE i (MvPolynomial.X β)) :=
    quotGraded3_irrelevant_le_span_X (BD.IE i) (BD.IE_isHomogeneous i)
  refine hirrE.trans ?_
  rw [Ideal.span_le]
  rintro _ ⟨β, rfl⟩
  have hmem : BD.mkSV (MvPolynomial.X β.1) ∈ (HomogeneousIdeal.irrelevant BD.𝒜_V).toIdeal := by
    change BD.mkSV (MvPolynomial.X β.1) ∈ HomogeneousIdeal.irrelevant BD.𝒜_V
    rw [HomogeneousIdeal.mem_irrelevant_iff]
    exact DirectSum.decompose_of_mem_ne BD.𝒜_V (BD.mkSV_X_mem β.1) Nat.one_ne_zero
  have hmap : (BD.η i) (BD.mkSV (MvPolynomial.X β.1)) ∈
      ((HomogeneousIdeal.irrelevant BD.𝒜_V).map (BD.η i)).toIdeal :=
    Ideal.mem_map_of_mem (BD.η i : BD.SV →+* BD.SE i) hmem
  rwa [BD.η_mkSV_X i β] at hmap

/-- Ring hom `B_i →+* (S_V)_{(w_β)}` sending `y_m ↦ w_{update β i m.succ} / w_β` and `v_{c, γ} ↦ v_{c, γ} / 1`. -/
noncomputable def unliftB (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_V
    BD.B i →+* HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)) :=
  letI := BD.gradedAlgebra_V
  MvPolynomial.eval₂Hom (BD.kToAwayV β.1)
    (Sum.elim (fun m => BD.awayW β.1 (Function.update β.1 i m.succ))
              (fun p => BD.awayV β.1 p.1 p.2))

/-- Ring hom `PE i →+* (S_V)_{(w_β)}` sending `w'_δ ↦ w_δ / w_β`. -/
noncomputable def unliftPE (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_V
    BD.PE i →+* HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)) :=
  letI := BD.gradedAlgebra_V
  MvPolynomial.eval₂Hom (BD.unliftB i β) (fun δ : BD.IdxE i => BD.awayW β.1 δ.1)

lemma unliftPE_wTilde (i : Fin BD.r) (β : BD.IdxE i) (α : BD.Idx) :
    letI := BD.gradedAlgebra_V
    BD.unliftPE i β (BD.wTilde i α) = BD.awayW β.1 α := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  unfold wTilde yFactor unliftPE
  rw [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
  rcases Fin.eq_zero_or_eq_succ (α i) with h0 | ⟨m, hm⟩
  · rw [h0, Fin.cases_zero, map_one, one_mul]
    congr 1
    simpa [zeroAt, h0] using Function.update_eq_self i α
  · rw [hm, Fin.cases_succ]
    simp only [unliftB, MvPolynomial.eval₂Hom_X', Sum.elim_inl]
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.val_mul, awayW, HomogeneousLocalization.Away.val_mk,
      Localization.mk_mul, Submonoid.mk_mul_mk]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    have hseg := BD.mkSV_segre (Function.update β.1 i m.succ) (BD.zeroAt i α).1 i
    have h1 : Function.update (Function.update β.1 i m.succ) i ((BD.zeroAt i α).1 i) = β.1 := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [zeroAt, β.2]
      · simp [hj]
    have h2 : Function.update (BD.zeroAt i α).1 i (Function.update β.1 i m.succ i) = α := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [zeroAt, hm]
      · simp [zeroAt, hj]
    rw [h1, h2] at hseg
    simp only [OneMemClass.coe_one, one_mul, pow_one]
    rw [hseg]
    ring

lemma unliftB_comp_bvToB (i : Fin BD.r) (β : BD.IdxE i) (b : BD.BV) :
    letI := BD.gradedAlgebra_V
    BD.unliftB i β (BD.bvToB i b) =
      HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem β.1) 0
        (BD.mkSV (MvPolynomial.C b)) (by simpa using BD.mkSV_C_mem b) := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let rhs : BD.BV →+* HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)) :=
    (HomogeneousLocalization.fromZeroRingHom BD.𝒜_V _).comp
      { toFun := fun b => ⟨BD.mkSV (MvPolynomial.C b), BD.mkSV_C_mem b⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun x y => Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' := fun x y => Subtype.ext (by simp) }
  have hrhs_eq : ∀ b : BD.BV, rhs b =
      HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem β.1) 0
        (BD.mkSV (MvPolynomial.C b)) (by simpa using BD.mkSV_C_mem b) := fun b => by
    apply HomogeneousLocalization.val_injective; rfl
  rw [← hrhs_eq b]
  change ((BD.unliftB i β).comp (BD.bvToB i)) b = rhs b
  refine RingHom.congr_fun ?_ b
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, bvToB, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_C, unliftB, MvPolynomial.eval₂Hom_C]
    apply HomogeneousLocalization.val_injective; rfl
  · rintro ⟨c, γ⟩
    simp only [RingHom.comp_apply, bvToB, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_X, unliftB, MvPolynomial.eval₂Hom_X', Sum.elim_inr, hrhs_eq, awayV]

lemma unliftPE_liftPVtoPE_of_isHomogeneous (i : Fin BD.r) (β : BD.IdxE i) {d : ℕ}
    {P : BD.PV} (hP : P.IsHomogeneous d) :
    letI := BD.gradedAlgebra_V
    BD.unliftPE i β (BD.liftPVtoPE i P) =
      HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem β.1) d
        (BD.mkSV P) (BD.mkSV_mem_𝒜 (by simpa using hP)) := by
  classical
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  apply HomogeneousLocalization.val_injective
  rw [← HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk]
  rw [MvPolynomial.as_sum P, map_sum, map_sum, map_sum, map_sum, Localization.mk_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have he_deg : e.sum (fun _ k => k) = d := by
    have := hP (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [liftPVtoPE, MvPolynomial.eval₂Hom_monomial, Finsupp.prod, map_mul, map_prod,
    RingHom.comp_apply]
  have h1 : BD.unliftPE i β (MvPolynomial.C (BD.bvToB i (MvPolynomial.coeff e P))) =
      HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem β.1) 0
        (BD.mkSV (MvPolynomial.C (MvPolynomial.coeff e P))) (by simpa using BD.mkSV_C_mem _) := by
    rw [unliftPE, MvPolynomial.eval₂Hom_C, BD.unliftB_comp_bvToB]
  rw [h1, map_mul, map_prod]
  have hpow : ∀ α ∈ e.support,
      algebraMap (HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)))
        (Localization.Away (BD.mkSV (MvPolynomial.X β.1)))
        (BD.unliftPE i β (BD.wTilde i α ^ e α)) =
      Localization.mk ((BD.mkSV (MvPolynomial.X α)) ^ e α)
        (⟨(BD.mkSV (MvPolynomial.X β.1)) ^ e α, ⟨e α, rfl⟩⟩ :
          Submonoid.powers (BD.mkSV (MvPolynomial.X β.1))) := by
    intro α _
    rw [map_pow, BD.unliftPE_wTilde, HomogeneousLocalization.algebraMap_apply,
      HomogeneousLocalization.val_pow, awayW, HomogeneousLocalization.Away.val_mk,
      Localization.mk_pow]
    congr 1; ext; simp
  rw [Finset.prod_congr rfl hpow, localization_finset_prod_mk,
    HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk,
    Localization.mk_mul]
  congr 1
  · rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
    simp [map_pow]
  · ext
    simp only [Submonoid.coe_mul, Submonoid.coe_finsetProd, pow_zero, one_mul,
      Finset.prod_pow_eq_pow_sum]
    congr 1

lemma unliftPE_kills_IE (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_V
    BD.IE i ≤ RingHom.ker (BD.unliftPE i β) := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  unfold IE IV
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨p, hp, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]
  have hhom : ∃ d : ℕ, p.IsHomogeneous d := by
    rcases hp with ((⟨α, γ, j, rfl⟩ | ⟨c, α, γ, rfl⟩) | ⟨a, rfl⟩)
    · exact ⟨2, ((MvPolynomial.isHomogeneous_X _ α).mul (MvPolynomial.isHomogeneous_X _ γ)).sub
        ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _))⟩
    · refine ⟨1, ?_⟩
      have h1 : (MvPolynomial.C (MvPolynomial.X (c, γ)) * MvPolynomial.X α : BD.PV).IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ α)
      have h2 : (MvPolynomial.C (MvPolynomial.X (c, α)) * MvPolynomial.X γ : BD.PV).IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ γ)
      exact h1.sub h2
    · refine ⟨BD.degF a, ?_⟩
      change _ ∈ MvPolynomial.homogeneousSubmodule BD.Idx BD.BV (BD.degF a)
      refine Submodule.sub_mem _ (Submodule.sum_mem _ fun α _ => ?_) ?_
      · have h1 : (MvPolynomial.C (MvPolynomial.X (Sum.inl (a, α), α) : BD.BV) *
            (MvPolynomial.X α : BD.PV) ^ (BD.degF a)).IsHomogeneous (BD.degF a) := by
          simpa using (MvPolynomial.isHomogeneous_C BD.Idx (MvPolynomial.X (Sum.inl (a, α), α) : BD.BV)).mul
            ((MvPolynomial.isHomogeneous_X BD.BV α).pow (BD.degF a))
        exact h1
      · exact (BD.hF_hom a).map MvPolynomial.C
  obtain ⟨d, hd⟩ := hhom
  rw [BD.unliftPE_liftPVtoPE_of_isHomogeneous i β hd]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero]
  have h0 : BD.mkSV p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)
  rw [h0, Localization.mk_zero]

noncomputable def unliftSE (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_V
    BD.SE i →+* HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)) :=
  letI := BD.gradedAlgebra_V
  Ideal.Quotient.lift (BD.IE i) (BD.unliftPE i β) fun _ hp => BD.unliftPE_kills_IE i β hp

@[simp] lemma unliftSE_mk (i : Fin BD.r) (β : BD.IdxE i) (Q : BD.PE i) :
    letI := BD.gradedAlgebra_V
    BD.unliftSE i β (BD.mkSE i Q) = BD.unliftPE i β Q := rfl

lemma unliftSE_η_X (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_V
    BD.unliftSE i β (BD.η i (BD.mkSV (MvPolynomial.X β.1))) = 1 := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  rw [BD.η_mkSV_X i β, BD.unliftSE_mk, unliftPE, MvPolynomial.eval₂Hom_X', BD.awayW_self β.1]

/-- Inverse ring hom `(S_{E_i})_{(η(w_β))} →+* (S_V)_{(w_β)}`. -/
noncomputable def unliftE (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_V
    letI := BD.gradedAlgebra_E i
    HomogeneousLocalization.Away (BD.𝒜_E i) (BD.η i (BD.mkSV (MvPolynomial.X β.1))) →+*
      HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)) := by
  letI := BD.gradedAlgebra_V
  letI := BD.gradedAlgebra_E i
  let locMap : Localization.Away (BD.η i (BD.mkSV (MvPolynomial.X β.1))) →+*
      HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)) :=
    IsLocalization.Away.lift (BD.η i (BD.mkSV (MvPolynomial.X β.1)))
      (g := BD.unliftSE i β) (by rw [BD.unliftSE_η_X i β]; exact isUnit_one)
  exact locMap.comp
    (algebraMap (HomogeneousLocalization.Away (BD.𝒜_E i) (BD.η i (BD.mkSV (MvPolynomial.X β.1))))
      (Localization.Away (BD.η i (BD.mkSV (MvPolynomial.X β.1)))))

lemma unliftE_mk (i : Fin BD.r) (β : BD.IdxE i) (n : ℕ) (x : BD.SE i)
    (hx : x ∈ BD.𝒜_E i (n • 1)) :
    letI := BD.gradedAlgebra_V
    letI := BD.gradedAlgebra_E i
    BD.unliftE i β (HomogeneousLocalization.Away.mk (BD.𝒜_E i) ((BD.η i).2 (BD.mkSV_X_mem β.1)) n x hx) =
      BD.unliftSE i β x := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra (BD.𝒜_E i) := BD.gradedAlgebra_E i
  dsimp only [unliftE, RingHom.comp_apply]
  rw [HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk']
  change (IsLocalization.lift (M := Submonoid.powers (BD.η i (BD.mkSV (MvPolynomial.X β.1))))
    (g := BD.unliftSE i β) _) _ = _
  rw [IsLocalization.lift_mk'_spec]
  simp [BD.unliftSE_η_X i β]

lemma unliftE_comp_awayMap_η (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_V
    letI := BD.gradedAlgebra_E i
    (BD.unliftE i β).comp (HomogeneousLocalization.Away.map (BD.η i) (BD.mkSV (MvPolynomial.X β.1))) =
      RingHom.id _ := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra (BD.𝒜_E i) := BD.gradedAlgebra_E i
  ext x
  obtain ⟨n, num_v, hnum_v, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective BD.𝒜_V (BD.mkSV_X_mem β.1) x
  have hnum_ex : ∃ P ∈ MvPolynomial.homogeneousSubmodule BD.Idx BD.BV (n • 1),
      BD.mkSV P = num_v := hnum_v
  obtain ⟨P, hP_hom, rfl⟩ := hnum_ex
  simp only [RingHom.comp_apply, RingHom.id_apply, HomogeneousLocalization.Away.map_mk,
    BD.unliftE_mk]
  change (BD.unliftSE i β (BD.mkSE i (BD.liftPVtoPE i P))).val = _
  rw [BD.unliftSE_mk, BD.unliftPE_liftPVtoPE_of_isHomogeneous i β hP_hom,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
  congr 1
  ext
  simp

lemma awayMap_η_comp_unliftE (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_V
    letI := BD.gradedAlgebra_E i
    (HomogeneousLocalization.Away.map (BD.η i) (BD.mkSV (MvPolynomial.X β.1))).comp (BD.unliftE i β) =
      RingHom.id _ := by
  classical
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra (BD.𝒜_E i) := BD.gradedAlgebra_E i
  have hB : ∀ b : BD.B i,
      HomogeneousLocalization.Away.map (BD.η i) (BD.mkSV (MvPolynomial.X β.1)) (BD.unliftB i β b) =
        HomogeneousLocalization.Away.mk (BD.𝒜_E i) ((BD.η i).2 (BD.mkSV_X_mem β.1)) 0
          (BD.mkSE i (MvPolynomial.C b)) (by simpa using BD.mkSE_C_mem i b) := by
    let rhsB : BD.B i →+* HomogeneousLocalization.Away (BD.𝒜_E i) (BD.η i (BD.mkSV (MvPolynomial.X β.1))) :=
      (HomogeneousLocalization.fromZeroRingHom (BD.𝒜_E i) _).comp
        { toFun := fun b => ⟨BD.mkSE i (MvPolynomial.C b), BD.mkSE_C_mem i b⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun x y => Subtype.ext (by simp)
          map_zero' := Subtype.ext (by simp)
          map_add' := fun x y => Subtype.ext (by simp) }
    have hrhsB : ∀ b : BD.B i, rhsB b =
        HomogeneousLocalization.Away.mk (BD.𝒜_E i) ((BD.η i).2 (BD.mkSV_X_mem β.1)) 0
          (BD.mkSE i (MvPolynomial.C b)) (by simpa using BD.mkSE_C_mem i b) := fun b => by
      apply HomogeneousLocalization.val_injective; rfl
    intro b
    rw [← hrhsB b]
    change ((HomogeneousLocalization.Away.map (BD.η i) (BD.mkSV (MvPolynomial.X β.1))).comp
      (BD.unliftB i β)) b = rhsB b
    refine RingHom.congr_fun ?_ b
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, unliftB, MvPolynomial.eval₂Hom_C, hrhsB]
      have h0 : BD.kToAwayV β.1 c = HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem β.1) 0
          (BD.mkSV (MvPolynomial.C (MvPolynomial.C c))) (by simpa using BD.mkSV_C_mem _) := by
        apply HomogeneousLocalization.val_injective; rfl
      rw [h0, HomogeneousLocalization.Away.map_mk]
      apply HomogeneousLocalization.val_injective
      simp only [HomogeneousLocalization.Away.val_mk]
      congr 1
      change BD.mkSE i (BD.liftPVtoPE i (MvPolynomial.C (MvPolynomial.C c))) = _
      simp [liftPVtoPE, bvToB]
    · rintro (m | ⟨c, γ⟩)
      · simp only [RingHom.comp_apply, unliftB, MvPolynomial.eval₂Hom_X', Sum.elim_inl, hrhsB]
        rw [awayW, HomogeneousLocalization.Away.map_mk]
        apply HomogeneousLocalization.val_injective
        simp only [HomogeneousLocalization.Away.val_mk, pow_one, pow_zero]
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_mul, mul_one]
        change BD.mkSE i (BD.liftPVtoPE i (MvPolynomial.X (Function.update β.1 i m.succ))) =
          BD.η i (BD.mkSV (MvPolynomial.X β.1)) *
          BD.mkSE i (MvPolynomial.C (MvPolynomial.X (Sum.inl m)))
        rw [liftPVtoPE, MvPolynomial.eval₂Hom_X', BD.wTilde_update_succ i β m, map_mul,
          BD.η_mkSV_X i β, mul_comm]
      · simp only [RingHom.comp_apply, unliftB, MvPolynomial.eval₂Hom_X', Sum.elim_inr, hrhsB]
        rw [awayV, HomogeneousLocalization.Away.map_mk]
        apply HomogeneousLocalization.val_injective
        simp only [HomogeneousLocalization.Away.val_mk]
        congr 1
        change BD.mkSE i (BD.liftPVtoPE i (MvPolynomial.C (MvPolynomial.X (c, γ)))) = _
        simp [liftPVtoPE, bvToB]
  ext x
  obtain ⟨n, num_e, hnum_e, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (BD.𝒜_E i) ((BD.η i).2 (BD.mkSV_X_mem β.1)) x
  have hnum_ex : ∃ Q ∈ MvPolynomial.homogeneousSubmodule (BD.IdxE i) (BD.B i) (n • 1),
      BD.mkSE i Q = num_e := hnum_e
  obtain ⟨Q, hQ_hom, rfl⟩ := hnum_ex
  simp only [RingHom.comp_apply, RingHom.id_apply, BD.unliftE_mk, BD.unliftSE_mk]
  rw [← HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk]
  rw [MvPolynomial.as_sum Q, map_sum, map_sum, map_sum, map_sum, Localization.mk_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have he_deg : e.sum (fun _ k => k) = n := by
    have := hQ_hom (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [unliftPE, MvPolynomial.eval₂Hom_monomial, Finsupp.prod, map_mul, map_prod,
    map_mul, map_prod, hB]
  have hpow : ∀ δ ∈ e.support,
      algebraMap (HomogeneousLocalization.Away (BD.𝒜_E i) (BD.η i (BD.mkSV (MvPolynomial.X β.1))))
        (Localization.Away (BD.η i (BD.mkSV (MvPolynomial.X β.1))))
        (HomogeneousLocalization.Away.map (BD.η i) (BD.mkSV (MvPolynomial.X β.1))
          ((BD.awayW β.1 δ.1) ^ e δ)) =
      Localization.mk ((BD.mkSE i (MvPolynomial.X δ)) ^ e δ)
        (⟨(BD.η i (BD.mkSV (MvPolynomial.X β.1))) ^ e δ, ⟨e δ, rfl⟩⟩ :
          Submonoid.powers (BD.η i (BD.mkSV (MvPolynomial.X β.1)))) := by
    intro δ _
    rw [map_pow, awayW, HomogeneousLocalization.Away.map_mk,
      HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.val_pow,
      HomogeneousLocalization.Away.val_mk, Localization.mk_pow]
    congr 1
    · rw [BD.η_mkSV_X i δ]
    · ext; simp
  rw [Finset.prod_congr rfl hpow, localization_finset_prod_mk,
    HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk,
    Localization.mk_mul]
  congr 1
  · rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
    simp [map_pow]
  · ext
    simp only [Submonoid.coe_mul, Submonoid.coe_finsetProd, pow_zero, one_mul,
      Finset.prod_pow_eq_pow_sum]
    congr 1

/-- Chart ring isomorphism `(S_V)_{(w_β)} ≃+* (S_{E_i})_{(η(w_β))}`. -/
noncomputable def awayMap_η_equiv (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_V
    letI := BD.gradedAlgebra_E i
    HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)) ≃+*
      HomogeneousLocalization.Away (BD.𝒜_E i) (BD.η i (BD.mkSV (MvPolynomial.X β.1))) :=
  letI := BD.gradedAlgebra_V
  letI := BD.gradedAlgebra_E i
  RingEquiv.ofRingHom
    (HomogeneousLocalization.Away.map (BD.η i) (BD.mkSV (MvPolynomial.X β.1)))
    (BD.unliftE i β)
    (BD.awayMap_η_comp_unliftE i β)
    (BD.unliftE_comp_awayMap_η i β)

lemma iSup_basicOpen_E_proj (i : Fin BD.r) :
    letI := BD.gradedAlgebra_E i
    ⨆ β : BD.IdxE i, Proj.basicOpen (BD.𝒜_E i) (BD.mkSE i (MvPolynomial.X β)) = ⊤ := by
  let : GradedAlgebra (BD.𝒜_E i) := BD.gradedAlgebra_E i
  refine Proj.iSup_basicOpen_eq_top (BD.𝒜_E i) (fun β : BD.IdxE i => BD.mkSE i (MvPolynomial.X β)) ?_
  exact quotGraded3_irrelevant_le_span_X (BD.IE i) (BD.IE_isHomogeneous i)

/-- Canonical map `E_proj i ⟶ Vbar` induced by `η i`. -/
noncomputable def projMapE (i : Fin BD.r) : BD.E_proj i ⟶ BD.Vbar :=
  letI := BD.gradedAlgebra_V
  letI := BD.gradedAlgebra_E i
  Proj.map (BD.η i) (BD.η_irrelevant i)

lemma range_projMapE_subset_E (i : Fin BD.r) :
    Set.range (BD.projMapE i) ⊆ Set.range (BD.E i).ι := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra (BD.𝒜_E i) := BD.gradedAlgebra_E i
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι]
  have hx : x ∈ ⨆ β : BD.IdxE i, Proj.basicOpen (BD.𝒜_E i) (BD.mkSE i (MvPolynomial.X β)) :=
    (BD.iSup_basicOpen_E_proj i) ▸ trivial
  obtain ⟨β, hβ⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨β, ?_⟩
  change x ∈ (BD.projMapE i) ⁻¹ᵁ Proj.basicOpen BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1))
  change x ∈ Proj.map (BD.η i) (BD.η_irrelevant i) ⁻¹ᵁ Proj.basicOpen BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1))
  rw [Proj.map_preimage_basicOpen, BD.η_mkSV_X i β]
  exact hβ

/-- Lifted morphism `E_proj i ⟶ E i`. -/
noncomputable def E_proj_to_E (i : Fin BD.r) : BD.E_proj i ⟶ (BD.E i).toScheme :=
  IsOpenImmersion.lift (BD.E i).ι (BD.projMapE i) (BD.range_projMapE_subset_E i)

@[simp]
lemma E_proj_to_E_ι (i : Fin BD.r) :
    BD.E_proj_to_E i ≫ (BD.E i).ι = BD.projMapE i :=
  IsOpenImmersion.lift_fac _ _ _

/-- Affine open cover of `(BD.E i).toScheme` by the charts `D₊(w_β)` (`β : IdxE i`). -/
noncomputable def E_affineOpenCover (i : Fin BD.r) : (BD.E i).toScheme.AffineOpenCover := by
  letI := BD.gradedAlgebra_V
  let fE : ∀ β : BD.IdxE i,
      Spec (.of (HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)))) ⟶
        (BD.E i).toScheme := fun β =>
    IsOpenImmersion.lift (BD.E i).ι
      (Proj.awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)) (BD.mkSV_X_mem β.1) Nat.one_pos)
      (by
        rw [Scheme.Opens.range_ι]
        change (Proj.awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)) (BD.mkSV_X_mem β.1) Nat.one_pos).opensRange.1 ⊆
          (BD.E i : Set BD.Vbar)
        rw [Proj.opensRange_awayι]
        exact le_iSup (fun β : BD.IdxE i => Proj.basicOpen BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1))) β)
  have hfE_open : ∀ β : BD.IdxE i, IsOpenImmersion (fE β) := fun β => by
    have : IsOpenImmersion (fE β ≫ (BD.E i).ι) := by
      dsimp only [fE]
      rw [IsOpenImmersion.lift_fac]
      infer_instance
    exact IsOpenImmersion.of_comp (fE β) (BD.E i).ι
  exact
    { I₀ := BD.IdxE i
      X := fun β => .of (HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)))
      f := fE
      idx := fun y => (TopologicalSpace.Opens.mem_iSup.mp y.2).choose
      covers := fun y => by
        let β := (TopologicalSpace.Opens.mem_iSup.mp y.2).choose
        have hβ : y.1 ∈ Proj.basicOpen BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)) :=
          (TopologicalSpace.Opens.mem_iSup.mp y.2).choose_spec
        have hmem : y.1 ∈ (Proj.awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1))
            (BD.mkSV_X_mem β.1) Nat.one_pos).opensRange := by
          rw [Proj.opensRange_awayι]; exact hβ
        obtain ⟨z, hz⟩ := hmem
        refine ⟨z, ?_⟩
        apply (BD.E i).ι.isOpenEmbedding.injective
        change (fE β ≫ (BD.E i).ι) z = (BD.E i).ι y
        dsimp only [fE]
        rw [IsOpenImmersion.lift_fac]
        exact hz }

noncomputable abbrev E_openCover (i : Fin BD.r) : (BD.E i).toScheme.OpenCover :=
  (BD.E_affineOpenCover i).openCover

lemma isIso_E_proj_to_E (i : Fin BD.r) : IsIso (BD.E_proj_to_E i) := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra (BD.𝒜_E i) := BD.gradedAlgebra_E i
  have hpull_iso : ∀ β : BD.IdxE i,
      IsIso (pullback.snd (BD.E_proj_to_E i) ((BD.E_openCover i).f β)) := by
    intro β
    let fE : Spec (.of (HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)))) ⟶
        (BD.E i).toScheme := (BD.E_affineOpenCover i).f β
    change IsIso (pullback.snd (BD.E_proj_to_E i) fE)
    haveI : IsOpenImmersion fE := (BD.E_affineOpenCover i).openCover.map_prop β
    have hfE_fac : fE ≫ (BD.E i).ι =
        Proj.awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)) (BD.mkSV_X_mem β.1) Nat.one_pos :=
      IsOpenImmersion.lift_fac _ _ _
    have hsq := Proj.awayι_comp_map (BD.η i) (BD.η_irrelevant i) Nat.one_pos
      (BD.mkSV (MvPolynomial.X β.1)) (BD.mkSV_X_mem β.1)
    let e_pull : pullback (BD.E_proj_to_E i) fE ≅
        Spec (.of (HomogeneousLocalization.Away (BD.𝒜_E i) (BD.η i (BD.mkSV (MvPolynomial.X β.1))))) := by
      refine IsOpenImmersion.isoOfRangeEq (pullback.fst (BD.E_proj_to_E i) fE)
        (Proj.awayι (BD.𝒜_E i) (BD.η i (BD.mkSV (MvPolynomial.X β.1)))
          ((BD.η i).2 (BD.mkSV_X_mem β.1)) Nat.one_pos) ?_
      rw [IsOpenImmersion.range_pullbackFst]
      ext x
      constructor
      · intro hx
        have h1 : (BD.projMapE i) x ∈
            (Proj.awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)) (BD.mkSV_X_mem β.1) Nat.one_pos).opensRange := by
          obtain ⟨z, hz⟩ := hx
          refine ⟨z, ?_⟩
          rw [← hfE_fac, ← BD.E_proj_to_E_ι]
          exact congr_arg (BD.E i).ι.base hz
        rw [Proj.opensRange_awayι] at h1
        change x ∈ (Proj.awayι (BD.𝒜_E i) (BD.η i (BD.mkSV (MvPolynomial.X β.1)))
          ((BD.η i).2 (BD.mkSV_X_mem β.1)) Nat.one_pos).opensRange
        rw [Proj.opensRange_awayι]
        exact h1
      · intro hx
        change x ∈ (Proj.awayι (BD.𝒜_E i) (BD.η i (BD.mkSV (MvPolynomial.X β.1)))
          ((BD.η i).2 (BD.mkSV_X_mem β.1)) Nat.one_pos).opensRange at hx
        rw [Proj.opensRange_awayι] at hx
        have h1 : (BD.projMapE i) x ∈
            (Proj.awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)) (BD.mkSV_X_mem β.1) Nat.one_pos).opensRange := by
          rw [Proj.opensRange_awayι]; exact hx
        obtain ⟨z, hz⟩ := h1
        refine ⟨z, ?_⟩
        apply (BD.E i).ι.isOpenEmbedding.injective
        change (fE ≫ (BD.E i).ι) z = (BD.E_proj_to_E i ≫ (BD.E i).ι) x
        rw [hfE_fac, BD.E_proj_to_E_ι]
        exact hz
    have hcomm : e_pull.inv ≫ pullback.snd (BD.E_proj_to_E i) fE =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map (BD.η i)
          (BD.mkSV (MvPolynomial.X β.1)))) := by
      haveI : Mono (fE ≫ (BD.E i).ι) := inferInstance
      rw [← cancel_mono (fE ≫ (BD.E i).ι), Category.assoc]
      have hmid : pullback.snd (BD.E_proj_to_E i) fE ≫ fE ≫ (BD.E i).ι =
          pullback.fst (BD.E_proj_to_E i) fE ≫ BD.projMapE i := by
        rw [← Category.assoc, ← pullback.condition, Category.assoc, BD.E_proj_to_E_ι]
      rw [hmid]
      have hfst : e_pull.inv ≫ pullback.fst (BD.E_proj_to_E i) fE =
          Proj.awayι (BD.𝒜_E i) (BD.η i (BD.mkSV (MvPolynomial.X β.1)))
            ((BD.η i).2 (BD.mkSV_X_mem β.1)) Nat.one_pos :=
        IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
      rw [← Category.assoc, hfst, hfE_fac]
      exact hsq
    have hiso_spec : IsIso (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map (BD.η i)
        (BD.mkSV (MvPolynomial.X β.1))))) := by
      have : IsIso (CommRingCat.ofHom (HomogeneousLocalization.Away.map (BD.η i)
          (BD.mkSV (MvPolynomial.X β.1)))) := by
        let eqv := (BD.awayMap_η_equiv i β).toCommRingCatIso
        change IsIso eqv.hom
        infer_instance
      infer_instance
    haveI : IsIso (e_pull.inv ≫ pullback.snd (BD.E_proj_to_E i) fE) := by
      rw [hcomm]; exact hiso_spec
    exact IsIso.of_isIso_comp_left e_pull.inv (pullback.snd (BD.E_proj_to_E i) fE)
  have hopen : IsOpenImmersion (BD.E_proj_to_E i) := by
    refine IsZariskiLocalAtTarget.of_openCover (BD.E_openCover i) fun β => ?_
    have : IsIso (pullback.snd (BD.E_proj_to_E i) ((BD.E_openCover i).f β)) := hpull_iso β
    change IsOpenImmersion (pullback.snd (BD.E_proj_to_E i) ((BD.E_openCover i).f β))
    infer_instance
  have htop : (BD.E_proj_to_E i).opensRange = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨β, z, hz⟩ := (BD.E_openCover i).exists_eq y
    have : IsIso (pullback.snd (BD.E_proj_to_E i) ((BD.E_openCover i).f β)) := hpull_iso β
    let w := (inv (pullback.snd (BD.E_proj_to_E i) ((BD.E_openCover i).f β))) z
    refine ⟨pullback.fst (BD.E_proj_to_E i) ((BD.E_openCover i).f β) w, ?_⟩
    change (pullback.fst (BD.E_proj_to_E i) ((BD.E_openCover i).f β) ≫ BD.E_proj_to_E i) w = y
    rw [pullback.condition]
    change ((inv (pullback.snd _ _) ≫ pullback.snd _ _) ≫ (BD.E_openCover i).f β) z = y
    rw [IsIso.inv_hom_id, Category.id_comp]
    exact hz
  exact isIso_of_isOpenImmersion_of_opensRange_eq_top (BD.E_proj_to_E i) htop

/-- Canonical scheme isomorphism `E_i ≅ E_proj i = Proj S_{E_i}`. -/
noncomputable def E_iso (i : Fin BD.r) : (BD.E i).toScheme ≅ BD.E_proj i :=
  haveI := BD.isIso_E_proj_to_E i
  (asIso (BD.E_proj_to_E i)).symm

/-- Surjective ring map `B_i →+* (S_{E_i})_0`. -/
noncomputable def B_to_SE0 (i : Fin BD.r) :
    letI := BD.gradedAlgebra_E i
    BD.B i →+* BD.𝒜_E i 0 :=
  letI := BD.gradedAlgebra_E i
  { toFun := fun b => ⟨BD.mkSE i (MvPolynomial.C b), BD.mkSE_C_mem i b⟩
    map_one' := Subtype.ext (by simp)
    map_mul' := fun a b => Subtype.ext (by simp)
    map_zero' := Subtype.ext (by simp)
    map_add' := fun a b => Subtype.ext (by simp) }

lemma B_to_SE0_surjective (i : Fin BD.r) :
    letI := BD.gradedAlgebra_E i
    Function.Surjective (BD.B_to_SE0 i) := by
  let : GradedAlgebra (BD.𝒜_E i) := BD.gradedAlgebra_E i
  rintro ⟨x, Q, hQ, rfl⟩
  refine ⟨MvPolynomial.constantCoeff Q, Subtype.ext ?_⟩
  have hQ0 : Q = MvPolynomial.C (MvPolynomial.constantCoeff Q) := by
    have hcomp := MvPolynomial.homogeneousComponent_eq_self hQ
    rw [MvPolynomial.homogeneousComponent_zero, ← MvPolynomial.constantCoeff_eq] at hcomp
    exact hcomp.symm
  change BD.mkSE i (MvPolynomial.C (MvPolynomial.constantCoeff Q)) = BD.mkSE i Q
  rw [← hQ0]

/-- Projective morphism `b_proj i : E_proj i ⟶ Spec B_i`. -/
noncomputable def b_proj (i : Fin BD.r) : BD.E_proj i ⟶ Spec (.of (BD.B i)) :=
  letI := BD.gradedAlgebra_E i
  Proj.toSpecZero (BD.𝒜_E i) ≫ Spec.map (CommRingCat.ofHom (BD.B_to_SE0 i))

/-- Projective morphism `b_i : E_i ⟶ Spec B_i`. -/
noncomputable def b (i : Fin BD.r) : (BD.E i).toScheme ⟶ Spec (.of (BD.B i)) :=
  (BD.E_iso i).hom ≫ BD.b_proj i

lemma isProper_b_proj (i : Fin BD.r) : IsProper (BD.b_proj i) := by
  let : GradedAlgebra (BD.𝒜_E i) := BD.gradedAlgebra_E i
  have : Algebra.FiniteType (BD.𝒜_E i 0) (BD.SE i) :=
    quotGraded3_finiteType_of_mvPolynomial (BD.IE i) (BD.IE_isHomogeneous i)
  have : IsProper (Proj.toSpecZero (BD.𝒜_E i)) := inferInstance
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (BD.B_to_SE0 i))) :=
    IsClosedImmersion.spec_of_surjective _ (BD.B_to_SE0_surjective i)
  change IsProper (Proj.toSpecZero (BD.𝒜_E i) ≫ Spec.map (CommRingCat.ofHom (BD.B_to_SE0 i)))
  infer_instance

lemma isProper_b (i : Fin BD.r) : IsProper (BD.b i) := by
  have := BD.isProper_b_proj i
  change IsProper ((BD.E_iso i).hom ≫ BD.b_proj i)
  infer_instance

/-! ### Uniform off-`h = 0` closed immersion and global sections of `E_i` -/

/-- Ring map `B_i →+* (S_{E_i})_{(w'_β)}`. -/
noncomputable def B_to_awayE (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_E i
    BD.B i →+* HomogeneousLocalization.Away (BD.𝒜_E i) (BD.mkSE i (MvPolynomial.X β)) :=
  letI := BD.gradedAlgebra_E i
  (HomogeneousLocalization.fromZeroRingHom (BD.𝒜_E i) _).comp (BD.B_to_SE0 i)

lemma awayι_comp_b_proj (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_E i
    Proj.awayι (BD.𝒜_E i) (BD.mkSE i (MvPolynomial.X β)) (BD.mkSE_X_mem i β) Nat.one_pos ≫
      BD.b_proj i = Spec.map (CommRingCat.ofHom (BD.B_to_awayE i β)) := by
  let : GradedAlgebra (BD.𝒜_E i) := BD.gradedAlgebra_E i
  unfold b_proj
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

lemma mkSE_colProp (i : Fin BD.r) (c : BD.Col) (α : BD.Idx) (β : BD.IdxE i) :
    BD.mkSE i (MvPolynomial.C (MvPolynomial.X (Sum.inr (c, α)))) * BD.mkSE i (MvPolynomial.X β) =
      BD.mkSE i (MvPolynomial.C (MvPolynomial.X (Sum.inr (c, β.1)))) *
        BD.mkSE i (MvPolynomial.C (BD.yFactor i α)) *
        BD.mkSE i (MvPolynomial.X (BD.zeroAt i α)) := by
  have hmem : MvPolynomial.C (MvPolynomial.X (c, α)) * MvPolynomial.X β.1 -
      MvPolynomial.C (MvPolynomial.X (c, β.1)) * MvPolynomial.X α ∈ BD.IV :=
    Ideal.subset_span (Or.inl (Or.inr ⟨c, β.1, α, rfl⟩))
  have hmap : BD.liftPVtoPE i (MvPolynomial.C (MvPolynomial.X (c, α)) * MvPolynomial.X β.1 -
      MvPolynomial.C (MvPolynomial.X (c, β.1)) * MvPolynomial.X α) ∈ BD.IE i :=
    Ideal.mem_map_of_mem _ hmem
  have h0 : BD.mkSE i (BD.liftPVtoPE i (MvPolynomial.C (MvPolynomial.X (c, α)) * MvPolynomial.X β.1 -
      MvPolynomial.C (MvPolynomial.X (c, β.1)) * MvPolynomial.X α)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmap
  simp only [liftPVtoPE, map_sub, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    RingHom.comp_apply, bvToB, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
    sub_eq_zero] at h0
  rw [BD.wTilde_eq_X i β] at h0
  simp only [wTilde, map_mul] at h0
  simpa [mul_assoc] using h0

/-- On `E_proj i`, any point where `v_{c, α} ≠ 0` lies in the single chart `D₊(w'_{zeroAt i α})`. -/
lemma b_proj_preimage_basicOpen_v_le (i : Fin BD.r) (c : BD.Col) (α : BD.Idx) :
    letI := BD.gradedAlgebra_E i
    BD.b_proj i ⁻¹ᵁ PrimeSpectrum.basicOpen (MvPolynomial.X (Sum.inr (c, α)) : BD.B i) ≤
      Proj.basicOpen (BD.𝒜_E i) (BD.mkSE i (MvPolynomial.X (BD.zeroAt i α))) := by
  let : GradedAlgebra (BD.𝒜_E i) := BD.gradedAlgebra_E i
  intro x hx
  have hx_cov : x ∈ ⨆ β : BD.IdxE i, Proj.basicOpen (BD.𝒜_E i) (BD.mkSE i (MvPolynomial.X β)) :=
    (BD.iSup_basicOpen_E_proj i) ▸ trivial
  obtain ⟨β, hβ⟩ := TopologicalSpace.Opens.mem_iSup.mp hx_cov
  have hmem : x ∈ (Proj.awayι (BD.𝒜_E i) (BD.mkSE i (MvPolynomial.X β))
      (BD.mkSE_X_mem i β) Nat.one_pos).opensRange := by
    rw [Proj.opensRange_awayι]; exact hβ
  obtain ⟨y, hy⟩ := hmem
  have hy_pre : y ∈ (Proj.awayι (BD.𝒜_E i) (BD.mkSE i (MvPolynomial.X β))
      (BD.mkSE_X_mem i β) Nat.one_pos ≫ BD.b_proj i) ⁻¹ᵁ
      PrimeSpectrum.basicOpen (MvPolynomial.X (Sum.inr (c, α)) : BD.B i) := by
    change (BD.b_proj i).base ((Proj.awayι (BD.𝒜_E i) _ _ _).base y) ∈
      PrimeSpectrum.basicOpen (MvPolynomial.X (Sum.inr (c, α)) : BD.B i)
    rw [hy]; exact hx
  rw [BD.awayι_comp_b_proj i β] at hy_pre
  have hy_ne : BD.B_to_awayE i β (MvPolynomial.X (Sum.inr (c, α))) ∉ y.asIdeal := hy_pre
  let z := HomogeneousLocalization.Away.isLocalizationElem
    (BD.mkSE_X_mem i β) (BD.mkSE_X_mem i (BD.zeroAt i α))
  have hrel : BD.B_to_awayE i β (MvPolynomial.X (Sum.inr (c, α))) =
      BD.B_to_awayE i β (MvPolynomial.X (Sum.inr (c, β.1)) * BD.yFactor i α) * z := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul]
    have hB_mk : ∀ b : BD.B i, (BD.B_to_awayE i β b).val =
        Localization.mk (BD.mkSE i (MvPolynomial.C b)) 1 := fun _ => rfl
    have hz_mk : z.val = Localization.mk (BD.mkSE i (MvPolynomial.X (BD.zeroAt i α)))
        (⟨BD.mkSE i (MvPolynomial.X β), ⟨1, pow_one _⟩⟩ :
          Submonoid.powers (BD.mkSE i (MvPolynomial.X β))) := by
      simp only [z, HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.val_mk]
      congr 1
      · simp
      · apply Subtype.ext; simp
    rw [hB_mk, hB_mk, hz_mk, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, map_mul]
    rw [mul_comm (BD.mkSE i (MvPolynomial.X β)), BD.mkSE_colProp i c α β]
  have hz_notMem : z ∉ y.asIdeal := by
    intro hz_mem
    apply hy_ne
    rw [hrel]
    exact Ideal.mul_mem_left _ _ hz_mem
  have hy_in : y ∈ Proj.awayι (BD.𝒜_E i) (BD.mkSE i (MvPolynomial.X β))
      (BD.mkSE_X_mem i β) Nat.one_pos ⁻¹ᵁ
      Proj.basicOpen (BD.𝒜_E i) (BD.mkSE i (MvPolynomial.X (BD.zeroAt i α))) := by
    rw [Proj.awayι_preimage_basicOpen (BD.𝒜_E i) (BD.mkSE_X_mem i β) Nat.one_pos
      (BD.mkSE_X_mem i (BD.zeroAt i α)) Nat.one_pos]
    exact hz_notMem
  rw [← hy]
  exact hy_in

/-- On `D₊(w'_{zeroAt i α}) ∩ D(v_{c, α})`, `B_i[1/v_{c, α}] → (S_{E_i})_{(w'_{zeroAt i α})}[1/v_{c, α}]` is surjective! -/
lemma b_proj_away_v_surjective (i : Fin BD.r) (c : BD.Col) (α : BD.Idx) :
    letI := BD.gradedAlgebra_E i
    Function.Surjective
      (IsLocalization.map
        (M := Submonoid.powers (MvPolynomial.X (Sum.inr (c, α)) : BD.B i))
        (S := Localization.Away (MvPolynomial.X (Sum.inr (c, α)) : BD.B i))
        (T := Submonoid.powers (BD.B_to_awayE i (BD.zeroAt i α) (MvPolynomial.X (Sum.inr (c, α)))))
        (Localization.Away (BD.B_to_awayE i (BD.zeroAt i α) (MvPolynomial.X (Sum.inr (c, α)))))
        (BD.B_to_awayE i (BD.zeroAt i α))
        (by rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers])) := by
  classical
  let : GradedAlgebra (BD.𝒜_E i) := BD.gradedAlgebra_E i
  set α0 := BD.zeroAt i α
  set v : BD.B i := MvPolynomial.X (Sum.inr (c, α))
  set u := BD.B_to_awayE i α0 v
  let locMap : Localization.Away v →+* Localization.Away u :=
    IsLocalization.map (M := Submonoid.powers v) (T := Submonoid.powers u)
      (Localization.Away u) (BD.B_to_awayE i α0)
      (by rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers])
  -- First show every `w'_β / w'_{α0}` is in `locMap.range`
  have hgen : ∀ β : BD.IdxE i,
      algebraMap _ (Localization.Away u)
        (HomogeneousLocalization.Away.mk (BD.𝒜_E i) (BD.mkSE_X_mem i α0) 1
          (BD.mkSE i (MvPolynomial.X β)) (by simpa using BD.mkSE_X_mem i β)) ∈ locMap.range := by
    intro β
    refine ⟨Localization.mk (MvPolynomial.X (Sum.inr (c, β.1)) * BD.yFactor i α)
        (⟨v, ⟨1, pow_one v⟩⟩ : Submonoid.powers v), ?_⟩
    rw [Localization.mk_eq_mk', IsLocalization.map_mk', ← Localization.mk_eq_mk']
    have halg : ∀ z : HomogeneousLocalization.Away (BD.𝒜_E i) (BD.mkSE i (MvPolynomial.X α0)),
        algebraMap _ (Localization.Away u) z = Localization.mk z 1 := fun _ => rfl
    rw [halg, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk]
    have hB_mk : ∀ b : BD.B i, (BD.B_to_awayE i α0 b).val =
        Localization.mk (BD.mkSE i (MvPolynomial.C b)) 1 := fun _ => rfl
    rw [hB_mk, hB_mk, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, pow_one, map_mul]
    rw [mul_comm (BD.mkSE i (MvPolynomial.X α0))]
    exact (BD.mkSE_colProp i c α β).symm
  -- Every `algebraMap (Away E) (Loc.Away u) x` is in `locMap.range`
  have hbase : ∀ x : HomogeneousLocalization.Away (BD.𝒜_E i) (BD.mkSE i (MvPolynomial.X α0)),
      algebraMap _ (Localization.Away u) x ∈ locMap.range := by
    intro x
    obtain ⟨n, num_e, hnum_e, rfl⟩ :=
      HomogeneousLocalization.Away.mk_surjective (BD.𝒜_E i) (BD.mkSE_X_mem i α0) x
    have hnum_ex : ∃ Q ∈ MvPolynomial.homogeneousSubmodule (BD.IdxE i) (BD.B i) (n • 1),
        BD.mkSE i Q = num_e := hnum_e
    obtain ⟨Q, hQ_hom, rfl⟩ := hnum_ex
    have hsum_eq : HomogeneousLocalization.Away.mk (BD.𝒜_E i) (BD.mkSE_X_mem i α0) n
        (BD.mkSE i Q) (BD.mkSE_mem_𝒜 i hQ_hom) =
        ∑ e ∈ Q.support,
          BD.B_to_awayE i α0 (MvPolynomial.coeff e Q) *
          ∏ β ∈ e.support,
            (HomogeneousLocalization.Away.mk (BD.𝒜_E i) (BD.mkSE_X_mem i α0) 1
              (BD.mkSE i (MvPolynomial.X β)) (by simpa using BD.mkSE_X_mem i β)) ^ e β := by
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.Away.val_mk, ← HomogeneousLocalization.algebraMap_apply, map_sum]
      conv_lhs => rw [MvPolynomial.as_sum Q, map_sum, Localization.mk_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have he_deg : e.sum (fun _ k => k) = n := by
        have := hQ_hom (MvPolynomial.mem_support_iff.mp he)
        simpa [Finsupp.weight_apply, Finsupp.sum] using this
      rw [map_mul, map_prod]
      have hpow : ∀ β ∈ e.support,
          algebraMap (HomogeneousLocalization.Away (BD.𝒜_E i) (BD.mkSE i (MvPolynomial.X α0)))
            (Localization.Away (BD.mkSE i (MvPolynomial.X α0)))
            ((HomogeneousLocalization.Away.mk (BD.𝒜_E i) (BD.mkSE_X_mem i α0) 1
              (BD.mkSE i (MvPolynomial.X β)) (by simpa using BD.mkSE_X_mem i β)) ^ e β) =
          Localization.mk ((BD.mkSE i (MvPolynomial.X β)) ^ e β)
            (⟨(BD.mkSE i (MvPolynomial.X α0)) ^ e β, ⟨e β, rfl⟩⟩ :
              Submonoid.powers (BD.mkSE i (MvPolynomial.X α0))) := by
        intro β _
        rw [HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.val_pow,
          HomogeneousLocalization.Away.val_mk, Localization.mk_pow]
        congr 1; ext; simp
      rw [Finset.prod_congr rfl hpow, localization_finset_prod_mk]
      have hBval : algebraMap (HomogeneousLocalization.Away (BD.𝒜_E i) (BD.mkSE i (MvPolynomial.X α0)))
          (Localization.Away (BD.mkSE i (MvPolynomial.X α0))) (BD.B_to_awayE i α0 (MvPolynomial.coeff e Q)) =
          Localization.mk (BD.mkSE i (MvPolynomial.C (MvPolynomial.coeff e Q))) 1 := rfl
      rw [hBval, Localization.mk_mul]
      congr 1
      · rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
        simp [map_pow]
      · ext
        simp only [Submonoid.coe_finsetProd, one_mul, Finset.prod_pow_eq_pow_sum]
        congr 1
        exact he_deg.symm
    rw [hsum_eq, map_sum]
    refine Subring.sum_mem _ fun e _ => ?_
    rw [map_mul, map_prod]
    refine Subring.mul_mem _ ?_ (Subring.prod_mem _ fun β _ => ?_)
    · refine ⟨algebraMap (BD.B i) (Localization.Away v) (MvPolynomial.coeff e Q), ?_⟩
      exact IsLocalization.map_eq _ _
    · rw [map_pow]
      exact Subring.pow_mem _ (hgen β) _
  -- Now every element `z = x / u^k` of `Localization.Away u` is in `locMap.range`
  intro z
  obtain ⟨⟨x, ⟨_, k, rfl⟩⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (M := Submonoid.powers u) (S := Localization.Away u) z
  obtain ⟨a, ha⟩ := hbase x
  let sk : Submonoid.powers v := ⟨v ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers v) k⟩
  refine ⟨a * IsLocalization.mk' (Localization.Away v) (1 : BD.B i) sk, ?_⟩
  dsimp only
  rw [map_mul, ha, IsLocalization.map_mk', map_one, eq_comm, IsLocalization.mk'_eq_iff_eq_mul,
    mul_assoc]
  have hvk : (BD.B_to_awayE i α0) sk.1 = u ^ k := by simp [sk, u]
  let su : Submonoid.powers u := ⟨(BD.B_to_awayE i α0) sk.1, ⟨k, hvk.symm⟩⟩
  have h1 : IsLocalization.mk' (M := Submonoid.powers u) (Localization.Away u) (1 : _) su *
      algebraMap _ (Localization.Away u) (u ^ k) = 1 := by
    have hsp := IsLocalization.mk'_spec' (M := Submonoid.powers u) (Localization.Away u) (1 : _) su
    rw [map_one, mul_comm] at hsp
    change IsLocalization.mk' (M := Submonoid.powers u) (Localization.Away u) (1 : _) su *
      algebraMap _ (Localization.Away u) ((BD.B_to_awayE i α0) sk.1) = 1 at hsp
    rwa [hvk] at hsp
  change _ = _ * (IsLocalization.mk' (M := Submonoid.powers u) (Localization.Away u) (1 : _) su * _)
  rw [h1, mul_one]

lemma b_proj_morphismRestrict_v_isClosedImmersion (i : Fin BD.r) (c : BD.Col) (α : BD.Idx) :
    IsClosedImmersion
      ((BD.b_proj i) ∣_ PrimeSpectrum.basicOpen (MvPolynomial.X (Sum.inr (c, α)) : BD.B i)) := by
  let : GradedAlgebra (BD.𝒜_E i) := BD.gradedAlgebra_E i
  let α0 := BD.zeroAt i α
  let v : BD.B i := MvPolynomial.X (Sum.inr (c, α))
  let U : (Spec (.of (BD.B i))).Opens := PrimeSpectrum.basicOpen v
  let u := BD.B_to_awayE i α0 v
  let f0 := Proj.awayι (BD.𝒜_E i) (BD.mkSE i (MvPolynomial.X α0)) (BD.mkSE_X_mem i α0) Nat.one_pos
  let locMap : Localization.Away v →+* Localization.Away u :=
    IsLocalization.map (M := Submonoid.powers v) (T := Submonoid.powers u)
      (Localization.Away u) (BD.B_to_awayE i α0)
      (by rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers])
  let gL : Spec (.of (Localization.Away u)) ⟶ BD.E_proj i :=
    Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away u))) ≫ f0
  let gR : Spec (.of (Localization.Away v)) ⟶ Spec (.of (BD.B i)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (BD.B i) (Localization.Away v)))
  haveI hgL_open : IsOpenImmersion gL := by
    haveI : IsOpenImmersion f0 := inferInstance
    exact IsOpenImmersion.comp _ _
  haveI hgR_open : IsOpenImmersion gR := inferInstance
  have hrangeR : Set.range gR = Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact PrimeSpectrum.localization_away_comap_range (Localization.Away v) v
  have hrangeL : Set.range gL = Set.range ((BD.b_proj i) ⁻¹ᵁ U).ι := by
    rw [Scheme.Opens.range_ι]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      have hcomm : gL ≫ BD.b_proj i = Spec.map (CommRingCat.ofHom locMap) ≫ gR := by
        dsimp only [gL, gR]
        rw [Category.assoc, BD.awayι_comp_b_proj i α0, ← Spec.map_comp, ← Spec.map_comp]
        congr 1
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro b
        change algebraMap (HomogeneousLocalization.Away (BD.𝒜_E i) (BD.mkSE i (MvPolynomial.X α0)))
            (Localization.Away u) (BD.B_to_awayE i α0 b) =
          locMap (algebraMap (BD.B i) (Localization.Away v) b)
        exact (IsLocalization.map_eq (M := Submonoid.powers v) (T := Submonoid.powers u)
          (S := Localization.Away v) (Q := Localization.Away u) (g := BD.B_to_awayE i α0) _ b).symm
      change (gL ≫ BD.b_proj i) z ∈ (U : Set (Spec (.of (BD.B i))))
      rw [hcomm, ← Scheme.Opens.range_ι, ← hrangeR]
      exact ⟨Spec.map (CommRingCat.ofHom locMap) z, rfl⟩
    · intro hx
      have hx0 : x ∈ f0.opensRange := by
        rw [Proj.opensRange_awayι]
        exact BD.b_proj_preimage_basicOpen_v_le i c α hx
      obtain ⟨y, hy⟩ := hx0
      have hy_u : y ∈ (PrimeSpectrum.basicOpen u : Set (PrimeSpectrum _)) := by
        have hpre : y ∈ (f0 ≫ BD.b_proj i) ⁻¹ᵁ U := by
          change (BD.b_proj i).base (f0.base y) ∈ U
          rw [hy]; exact hx
        rw [BD.awayι_comp_b_proj i α0] at hpre
        exact hpre
      have hr_u : Set.range (Spec.map (CommRingCat.ofHom
            (algebraMap (HomogeneousLocalization.Away (BD.𝒜_E i) (BD.mkSE i (MvPolynomial.X α0)))
              (Localization.Away u)))) =
          (PrimeSpectrum.basicOpen u : Set (PrimeSpectrum _)) :=
        PrimeSpectrum.localization_away_comap_range (Localization.Away u) u
      rw [← hr_u] at hy_u
      obtain ⟨z, hz⟩ := hy_u
      refine ⟨z, ?_⟩
      change f0.base ((Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away u)))).base z) = x
      rw [hz, hy]
  let eL : Spec (.of (Localization.Away u)) ≅ ((BD.b_proj i) ⁻¹ᵁ U).toScheme :=
    IsOpenImmersion.isoOfRangeEq gL ((BD.b_proj i) ⁻¹ᵁ U).ι hrangeL
  let eR : Spec (.of (Localization.Away v)) ≅ U.toScheme :=
    IsOpenImmersion.isoOfRangeEq gR U.ι hrangeR
  have hsq : eL.hom ≫ ((BD.b_proj i) ∣_ U) =
      Spec.map (CommRingCat.ofHom locMap) ≫ eR.hom := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc,
      morphismRestrict_ι, IsOpenImmersion.isoOfRangeEq_hom_fac_assoc,
      IsOpenImmersion.isoOfRangeEq_hom_fac]
    dsimp only [gL, gR]
    rw [Category.assoc, BD.awayι_comp_b_proj i α0, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    change algebraMap (HomogeneousLocalization.Away (BD.𝒜_E i) (BD.mkSE i (MvPolynomial.X α0)))
        (Localization.Away u) (BD.B_to_awayE i α0 b) =
      locMap (algebraMap (BD.B i) (Localization.Away v) b)
    exact (IsLocalization.map_eq (M := Submonoid.powers v) (T := Submonoid.powers u)
      (S := Localization.Away v) (Q := Localization.Away u) (g := BD.B_to_awayE i α0) _ b).symm
  have hspec : IsClosedImmersion (Spec.map (CommRingCat.ofHom locMap)) :=
    IsClosedImmersion.spec_of_surjective _ (BD.b_proj_away_v_surjective i c α)
  have hcomp : IsClosedImmersion (Spec.map (CommRingCat.ofHom locMap) ≫ eR.hom) :=
    IsClosedImmersion.comp _ _
  rw [← hsq] at hcomp
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) eL.hom _).mp hcomp

lemma b_morphismRestrict_v_isClosedImmersion (i : Fin BD.r) (c : BD.Col) (α : BD.Idx) :
    IsClosedImmersion
      ((BD.b i) ∣_ PrimeSpectrum.basicOpen (MvPolynomial.X (Sum.inr (c, α)) : BD.B i)) := by
  let U : (Spec (.of (BD.B i))).Opens := PrimeSpectrum.basicOpen (MvPolynomial.X (Sum.inr (c, α)))
  have h1 : IsClosedImmersion ((BD.b_proj i) ∣_ U) :=
    BD.b_proj_morphismRestrict_v_isClosedImmersion i c α
  have hpre : BD.b i ⁻¹ᵁ U = (BD.E_iso i).hom ⁻¹ᵁ ((BD.b_proj i) ⁻¹ᵁ U) := rfl
  have hcomp : (BD.b i) ∣_ U =
      (Scheme.isoOfEq _ hpre).hom ≫
      ((BD.E_iso i).hom ∣_ ((BD.b_proj i) ⁻¹ᵁ U)) ≫ ((BD.b_proj i) ∣_ U) := by
    rw [← cancel_mono U.ι, morphismRestrict_ι, Category.assoc, Category.assoc,
      morphismRestrict_ι, morphismRestrict_ι_assoc, Scheme.isoOfEq_hom_ι_assoc]
    rfl
  rw [hcomp]
  have : IsIso ((BD.E_iso i).hom ∣_ ((BD.b_proj i) ⁻¹ᵁ U)) := inferInstance
  exact IsClosedImmersion.comp _ _

/-- Ring hom `B_i →+* Γ(E_i, ⊤)` induced by `b_i : E_i ⟶ Spec B_i`. -/
noncomputable def bRingHom (i : Fin BD.r) : BD.B i →+* Γ((BD.E i).toScheme, ⊤) :=
  ((BD.b i).appTop.hom).comp (Scheme.ΓSpecIso (.of (BD.B i))).inv.hom

lemma bRingHom_isIntegral (i : Fin BD.r) : (BD.bRingHom i).IsIntegral := by
  have : IsProper (BD.b i) := BD.isProper_b i
  have h1 : ((BD.b i).appTop.hom).IsIntegral :=
    isIntegral_appTop_of_universallyClosed (BD.b i)
  intro x
  obtain ⟨p, hp_monic, hp_eval⟩ := h1 x
  refine ⟨p.map (Scheme.ΓSpecIso (.of (BD.B i))).hom.hom, hp_monic.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  have hcomp : (BD.bRingHom i).comp (Scheme.ΓSpecIso (.of (BD.B i))).hom.hom =
      (BD.b i).appTop.hom := by
    ext y
    change (BD.b i).appTop.hom (((Scheme.ΓSpecIso (.of (BD.B i))).hom ≫
      (Scheme.ΓSpecIso (.of (BD.B i))).inv).hom y) = _
    rw [Iso.hom_inv_id]
    rfl
  rwa [hcomp]

lemma exists_pow_v_mul_eq_bRingHom (i : Fin BD.r) (c : BD.Col) (α : BD.Idx)
    (r : Γ((BD.E i).toScheme, ⊤)) :
    ∃ (n : ℕ) (b_el : BD.B i),
      (BD.bRingHom i (MvPolynomial.X (Sum.inr (c, α)))) ^ n * r = BD.bRingHom i b_el := by
  have hprop : IsProper (BD.b i) := BD.isProper_b i
  have : CompactSpace (BD.E i).toScheme := QuasiCompact.compactSpace_of_compactSpace (BD.b i)
  have : QuasiSeparatedSpace (BD.E i).toScheme :=
    quasiSeparatedSpace_of_quasiSeparated (BD.b i)
  let v : BD.B i := MvPolynomial.X (Sum.inr (c, α))
  let U : (Spec (.of (BD.B i))).Opens := PrimeSpectrum.basicOpen v
  have hU_eq : (Spec (.of (BD.B i))).basicOpen ((Scheme.ΓSpecIso (.of (BD.B i))).inv.hom v) = U :=
    basicOpen_eq_of_affine (R := .of (BD.B i)) v
  have hU_aff : IsAffineOpen U := by
    rw [← hU_eq]
    exact (isAffineOpen_top (Spec (.of (BD.B i)))).basicOpen _
  have hci : IsClosedImmersion ((BD.b i) ∣_ U) := BD.b_morphismRestrict_v_isClosedImmersion i c α
  have htop_aff : IsAffineOpen (⊤ : U.toScheme.Opens) := by
    have : IsAffine U.toScheme := hU_aff
    exact isAffineOpen_top U.toScheme
  have hsurj_res : Function.Surjective (((BD.b i) ∣_ U).appTop) :=
    Scheme.Hom.app_surjective ((BD.b i) ∣_ U) ⊤ htop_aff
  have hsurj_app : Function.Surjective ((BD.b i).app U) := by
    have hcon := Scheme.Hom.congr_app (morphismRestrict_ι (BD.b i) U) U
    simp only [Scheme.Hom.comp_app] at hcon
    have hpre_U : U.ι ⁻¹ᵁ U = ⊤ := by
      ext ⟨x, hx⟩; exact ⟨fun _ => trivial, fun _ => hx⟩
    have haff_pre : IsAffineOpen (U.ι ⁻¹ᵁ U) := hpre_U ▸ htop_aff
    have hsurj_m : Function.Surjective (((BD.b i) ∣_ U).app (U.ι ⁻¹ᵁ U)) :=
      Scheme.Hom.app_surjective ((BD.b i) ∣_ U) (U.ι ⁻¹ᵁ U) haff_pre
    haveI : IsIso (U.ι.app U) :=
      Scheme.Hom.isIso_app U.ι U (by rw [U.opensRange_ι])
    haveI : IsIso ((BD.b i ⁻¹ᵁ U).ι.app (BD.b i ⁻¹ᵁ U)) :=
      Scheme.Hom.isIso_app (BD.b i ⁻¹ᵁ U).ι (BD.b i ⁻¹ᵁ U)
        (by rw [(BD.b i ⁻¹ᵁ U).opensRange_ι])
    have hsurj_lhs : Function.Surjective (U.ι.app U ≫ ((BD.b i) ∣_ U).app (U.ι ⁻¹ᵁ U)) :=
      hsurj_m.comp (ConcreteCategory.bijective_of_isIso (U.ι.app U)).2
    have hsurj_rhs : Function.Surjective ((BD.b i).app U ≫ (BD.b i ⁻¹ᵁ U).ι.app (BD.b i ⁻¹ᵁ U)) := by
      have heq_open : (BD.b i ∣_ U) ⁻¹ᵁ (U.ι ⁻¹ᵁ U) = (BD.b i ⁻¹ᵁ U).ι ⁻¹ᵁ (BD.b i ⁻¹ᵁ U) := by
        change ((BD.b i ∣_ U) ≫ U.ι) ⁻¹ᵁ U = ((BD.b i ⁻¹ᵁ U).ι ≫ BD.b i) ⁻¹ᵁ U
        rw [morphismRestrict_ι]
      let eIso := (BD.b i ⁻¹ᵁ U).toScheme.presheaf.mapIso (eqToIso heq_open).op
      have hmid : (BD.b i).app U ≫ (BD.b i ⁻¹ᵁ U).ι.app (BD.b i ⁻¹ᵁ U) =
          (U.ι.app U ≫ ((BD.b i) ∣_ U).app (U.ι ⁻¹ᵁ U)) ≫ eIso.inv := by
        rw [Iso.eq_comp_inv]
        simpa [eIso, Category.assoc] using hcon.symm
      rw [hmid]
      exact (ConcreteCategory.bijective_of_isIso eIso.inv).2.comp hsurj_lhs
    intro y
    obtain ⟨x, hx⟩ := hsurj_rhs (((BD.b i ⁻¹ᵁ U).ι.app (BD.b i ⁻¹ᵁ U)) y)
    refine ⟨x, (ConcreteCategory.bijective_of_isIso ((BD.b i ⁻¹ᵁ U).ι.app (BD.b i ⁻¹ᵁ U))).1 hx⟩
  -- Restrict `r` to `b i ⁻¹ᵁ U = basicOpen (bRingHom i v)`
  have hpre_eq : BD.b i ⁻¹ᵁ U = (BD.E i).toScheme.basicOpen (BD.bRingHom i v) := by
    rw [← hU_eq, Scheme.Hom.preimage_basicOpen_top]
    rfl
  let r_U : Γ((BD.E i).toScheme, BD.b i ⁻¹ᵁ U) := (BD.E i).toScheme.presheaf.map (homOfLE le_top).op r
  obtain ⟨s, hs⟩ := hsurj_app r_U
  let s' : Γ(Spec (.of (BD.B i)), (Spec (.of (BD.B i))).basicOpen ((Scheme.ΓSpecIso (.of (BD.B i))).inv.hom v)) :=
    (Spec (.of (BD.B i))).presheaf.map (eqToHom hU_eq).op s
  obtain ⟨n1, y_top, hy_top⟩ :=
    exists_eq_pow_mul_of_isAffineOpen (Spec (.of (BD.B i))) ⊤ (isAffineOpen_top _)
      ((Scheme.ΓSpecIso (.of (BD.B i))).inv.hom v) s'
  let b1 : BD.B i := (Scheme.ΓSpecIso (.of (BD.B i))).hom.hom y_top
  have hb1_eq : (Scheme.ΓSpecIso (.of (BD.B i))).inv.hom b1 = y_top :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of (BD.B i))).hom_inv_id y_top
  -- Map `hy_top` along `(BD.b i).app U` to `(BD.E i).toScheme`
  have hres_eq : ((BD.bRingHom i v) ^ n1 * r) |_ (BD.E i).toScheme.basicOpen (BD.bRingHom i v) =
      (BD.bRingHom i b1) |_ (BD.E i).toScheme.basicOpen (BD.bRingHom i v) := by
    have hnat_eq : (Spec (.of (BD.B i))).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ (BD.b i).app U =
        (BD.b i).appTop ≫ (BD.E i).toScheme.presheaf.map (homOfLE (le_top : BD.b i ⁻¹ᵁ U ≤ ⊤)).op := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      exact (Scheme.Hom.appLE_map (BD.b i) _ _).symm
    have hnat_apply : ∀ x : Γ(Spec (.of (BD.B i)), ⊤),
        (BD.b i).app U ((Spec (.of (BD.B i))).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op x) =
          (BD.E i).toScheme.presheaf.map (homOfLE (le_top : BD.b i ⁻¹ᵁ U ≤ ⊤)).op
            ((BD.b i).appTop x) := fun x => by
      have h := ConcreteCategory.congr_hom hnat_eq x
      rwa [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    have h_on_U : (BD.E i).toScheme.presheaf.map (homOfLE (le_top : BD.b i ⁻¹ᵁ U ≤ ⊤)).op
          ((BD.bRingHom i v) ^ n1 * r) =
        (BD.E i).toScheme.presheaf.map (homOfLE (le_top : BD.b i ⁻¹ᵁ U ≤ ⊤)).op
          (BD.bRingHom i b1) := by
      have hhy : (Spec (.of (BD.B i))).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op y_top =
          ((Spec (.of (BD.B i))).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
            ((Scheme.ΓSpecIso (.of (BD.B i))).inv.hom v)) ^ n1 * s := by
        have hcon := congr_arg ((Spec (.of (BD.B i))).presheaf.map (eqToHom hU_eq.symm).op) hy_top
        have hmap_comp : ∀ x : Γ(Spec (.of (BD.B i)), ⊤),
            (Spec (.of (BD.B i))).presheaf.map (eqToHom hU_eq.symm).op
              ((Spec (.of (BD.B i))).presheaf.map (homOfLE le_top).op x) =
            (Spec (.of (BD.B i))).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op x := fun x => by
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
        have hs' : (Spec (.of (BD.B i))).presheaf.map (eqToHom hU_eq.symm).op s' = s := by
          dsimp only [s']
          rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans,
            eqToHom_refl, op_id, CategoryTheory.Functor.map_id]; rfl
        rw [TopCat.Presheaf.restrictOpenCommRingCat_apply,
          TopCat.Presheaf.restrictOpenCommRingCat_apply, map_mul, map_pow,
          hmap_comp, hmap_comp, hs'] at hcon
        exact hcon
      have happ := congr_arg ((BD.b i).app U) hhy
      simp only [map_mul, map_pow] at happ
      rw [hs, hnat_apply, hnat_apply] at happ
      have h1 : (BD.b i).appTop y_top = BD.bRingHom i b1 := by
        dsimp only [bRingHom]
        rw [RingHom.comp_apply, hb1_eq]
      have h2 : (BD.b i).appTop ((Scheme.ΓSpecIso (.of (BD.B i))).inv.hom v) = BD.bRingHom i v := rfl
      rw [h1, h2] at happ
      rw [map_mul, map_pow]
      exact happ.symm
    have hcon2 := congr_arg ((BD.E i).toScheme.presheaf.map (eqToHom hpre_eq.symm).op) h_on_U
    have hmapE : ∀ x : Γ((BD.E i).toScheme, ⊤),
        (BD.E i).toScheme.presheaf.map (eqToHom hpre_eq.symm).op
          ((BD.E i).toScheme.presheaf.map (homOfLE (le_top : BD.b i ⁻¹ᵁ U ≤ ⊤)).op x) =
        x |_ (BD.E i).toScheme.basicOpen (BD.bRingHom i v) := fun x => by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
    rwa [hmapE, hmapE] at hcon2
  obtain ⟨n2, hn2⟩ := exists_of_res_eq_of_qcqs_of_top hres_eq
  refine ⟨n2 + n1, v ^ n2 * b1, ?_⟩
  rw [pow_add, mul_assoc, hn2, map_mul, map_pow]

lemma bRingHom_vStar_ne_zero (i : Fin BD.r) :
    BD.bRingHom i (MvPolynomial.X (Sum.inr (Sum.inr PUnit.unit, fun _ => 0))) ≠ 0 := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra (BD.𝒜_E i) := BD.gradedAlgebra_E i
  let α0 : BD.IdxE i := ⟨fun _ => 0, rfl⟩
  let vStar : BD.B i := MvPolynomial.X (Sum.inr (Sum.inr PUnit.unit, α0.1))
  intro h0
  let f0 : Spec (.of (HomogeneousLocalization.Away (BD.𝒜_E i) (BD.mkSE i (MvPolynomial.X α0)))) ⟶
      BD.E_proj i :=
    Proj.awayι (BD.𝒜_E i) (BD.mkSE i (MvPolynomial.X α0)) (BD.mkSE_X_mem i α0) Nat.one_pos
  have hcomp : (f0 ≫ (BD.E_iso i).inv) ≫ BD.b i = Spec.map (CommRingCat.ofHom (BD.B_to_awayE i α0)) := by
    rw [b, Category.assoc, Iso.inv_hom_id_assoc]
    exact BD.awayι_comp_b_proj i α0
  have happ : (BD.B_to_awayE i α0) vStar = 0 := by
    have hring : (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (BD.𝒜_E i)
        (BD.mkSE i (MvPolynomial.X α0))))).hom.hom
        ((f0 ≫ (BD.E_iso i).inv).appTop.hom (BD.bRingHom i vStar)) = BD.B_to_awayE i α0 vStar := by
      have hspec : (Scheme.ΓSpecIso (.of (BD.B i))).inv ≫
          ((f0 ≫ (BD.E_iso i).inv) ≫ BD.b i).appTop ≫
          (Scheme.ΓSpecIso _).hom = CommRingCat.ofHom (BD.B_to_awayE i α0) := by
        rw [hcomp, ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
      have h1 := ConcreteCategory.congr_hom hspec vStar
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.coe_comp,
        Function.comp_apply, CommRingCat.hom_ofHom] at h1
      exact h1
    rw [← hring, h0, map_zero, map_zero]
  have happ2 : BD.unliftE i α0 (HomogeneousLocalization.Away.map (BD.η i) (BD.mkSV (MvPolynomial.X α0.1))
      (BD.awayV α0.1 (Sum.inr PUnit.unit) α0.1)) = BD.awayV α0.1 (Sum.inr PUnit.unit) α0.1 :=
    RingHom.congr_fun (BD.unliftE_comp_awayMap_η i α0) _
  have hmap_v : HomogeneousLocalization.Away.map (BD.η i) (BD.mkSV (MvPolynomial.X α0.1))
      (BD.awayV α0.1 (Sum.inr PUnit.unit) α0.1) = 0 := by
    have heq : (HomogeneousLocalization.Away.map (BD.η i) (BD.mkSV (MvPolynomial.X α0.1))
        (BD.awayV α0.1 (Sum.inr PUnit.unit) α0.1)).val =
        Localization.mk (BD.mkSE i (MvPolynomial.C vStar)) 1 := by
      rw [awayV, HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]
      congr 1
      change BD.mkSE i (BD.liftPVtoPE i (MvPolynomial.C (MvPolynomial.X (Sum.inr PUnit.unit, α0.1)))) = _
      simp [liftPVtoPE, bvToB, vStar]
    have hval0 : (Localization.mk (BD.mkSE i (MvPolynomial.C vStar)) 1 :
        Localization.Away (BD.mkSE i (MvPolynomial.X α0))) = 0 := by
      change ((BD.B_to_awayE i α0) vStar).val = 0
      rw [happ, HomogeneousLocalization.val_zero]
    apply HomogeneousLocalization.val_injective
    rw [heq, HomogeneousLocalization.val_zero]
    -- transport `hval0` along `BD.η_mkSV_X i α0`
    have hη := BD.η_mkSV_X i α0
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at hval0 ⊢
    rcases hval0 with ⟨⟨_, m, rfl⟩, hm⟩
    exact ⟨⟨(BD.η i (BD.mkSV (MvPolynomial.X α0.1))) ^ m, ⟨m, rfl⟩⟩, by rwa [hη]⟩
  rw [hmap_v, map_zero] at happ2
  have hchart := congr_arg (BD.chartToPoly α0.1) happ2.symm
  rw [map_zero, awayV, BD.chartToPoly_mk, BD.chartSVHom_mk] at hchart
  simp only [chartPVHom, MvPolynomial.eval₂Hom_C, chartBaseHom, MvPolynomial.eval₂Hom_X',
    BD.chartP_self, one_mul, chartT] at hchart
  exact MvPolynomial.X_ne_zero _ hchart

end BundleData

end MO514451

end Part123

section Part4A
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace MO514451

/-! ### Section 4A: Structure morphism `Vbar ⟶ Spec k` and bridge morphisms `q_i : Z_i ⟶ U_i` -/

namespace BundleData

variable {k : Type u} [Field k] (BD : BundleData k)

/-- Ring hom `k →+* (𝒜_V 0)`. -/
noncomputable def kToSV0 :
    letI := BD.gradedAlgebra_V
    k →+* BD.𝒜_V 0 :=
  letI := BD.gradedAlgebra_V
  let φ : k →+* BD.SV := BD.mkSV.comp (MvPolynomial.C.comp MvPolynomial.C)
  { toFun := fun c => ⟨φ c,
      ⟨MvPolynomial.C (MvPolynomial.C c), MvPolynomial.isHomogeneous_C _ _, rfl⟩⟩
    map_one' := Subtype.ext (map_one φ)
    map_mul' := fun a b => Subtype.ext (map_mul φ a b)
    map_zero' := Subtype.ext (map_zero φ)
    map_add' := fun a b => Subtype.ext (map_add φ a b) }

/-- Structure morphism `BD.Vbar ⟶ Spec k`. -/
noncomputable def toSpecK : BD.Vbar ⟶ Spec (.of k) :=
  letI := BD.gradedAlgebra_V
  Proj.toSpecZero BD.𝒜_V ≫ Spec.map (CommRingCat.ofHom BD.kToSV0)

lemma isSeparated_toSpecK : IsSeparated BD.toSpecK := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  have : Algebra.FiniteType (BD.𝒜_V 0) BD.SV :=
    quotGraded3_finiteType_of_mvPolynomial BD.IV BD.IV_isHomogeneous
  have : IsProper (Proj.toSpecZero BD.𝒜_V) := inferInstance
  have : IsSeparated (Proj.toSpecZero BD.𝒜_V) := inferInstance
  have : IsSeparated (Spec.map (CommRingCat.ofHom BD.kToSV0)) := inferInstance
  change IsSeparated (Proj.toSpecZero BD.𝒜_V ≫ Spec.map (CommRingCat.ofHom BD.kToSV0))
  infer_instance

lemma awayι_comp_toSpecK (α : BD.Idx) :
    letI := BD.gradedAlgebra_V
    Proj.awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) (BD.mkSV_X_mem α) Nat.one_pos ≫ BD.toSpecK =
      Spec.map (CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom BD.𝒜_V _).comp BD.kToSV0)) := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  unfold toSpecK
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

/-- Chart morphism `Spec (S_V)_{(w_β)} ⟶ E i` for `β : IdxE i`. -/
noncomputable def fE (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_V
    Spec (.of (HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)))) ⟶
      (BD.E i).toScheme :=
  letI := BD.gradedAlgebra_V
  IsOpenImmersion.lift (BD.E i).ι
    (Proj.awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)) (BD.mkSV_X_mem β.1) Nat.one_pos)
    (by
      rw [Scheme.Opens.range_ι]
      change (Proj.awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)) (BD.mkSV_X_mem β.1) Nat.one_pos).opensRange.1 ⊆
        (BD.E i : Set BD.Vbar)
      rw [Proj.opensRange_awayι]
      exact le_iSup (fun β : BD.IdxE i => Proj.basicOpen BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1))) β)

instance isOpenImmersion_fE (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_V
    IsOpenImmersion (BD.fE i β) := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  unfold fE
  infer_instance

lemma fE_ι (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_V
    BD.fE i β ≫ (BD.E i).ι =
      Proj.awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)) (BD.mkSV_X_mem β.1) Nat.one_pos :=
  IsOpenImmersion.lift_fac _ _ _

/-- Ring hom `B_i →+* (S_{E_i})_{(η i (w_β))}` matching the codomain of `awayMap_η_equiv`. -/
noncomputable def B_to_awayE' (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_E i
    BD.B i →+* HomogeneousLocalization.Away (BD.𝒜_E i) (BD.η i (BD.mkSV (MvPolynomial.X β.1))) :=
  letI := BD.gradedAlgebra_E i
  (HomogeneousLocalization.fromZeroRingHom (BD.𝒜_E i) _).comp (BD.B_to_SE0 i)

lemma awayι'_comp_b_proj (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_E i
    Proj.awayι (BD.𝒜_E i) (BD.η i (BD.mkSV (MvPolynomial.X β.1)))
        ((BD.η i).2 (BD.mkSV_X_mem β.1)) Nat.one_pos ≫ BD.b_proj i =
      Spec.map (CommRingCat.ofHom (BD.B_to_awayE' i β)) := by
  let : GradedAlgebra (BD.𝒜_E i) := BD.gradedAlgebra_E i
  unfold b_proj
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

/-- Ring hom `B_i →+* (S_V)_{(w_β)}` obtained by transporting `B_to_awayE'` along `(awayMap_η_equiv)⁻¹`. -/
noncomputable def B_to_awayV (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_V
    BD.B i →+* HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1)) :=
  letI := BD.gradedAlgebra_V
  letI := BD.gradedAlgebra_E i
  (BD.awayMap_η_equiv i β).symm.toRingHom.comp (BD.B_to_awayE' i β)

lemma B_to_awayV_C (i : Fin BD.r) (β : BD.IdxE i) (c : k) :
    letI := BD.gradedAlgebra_V
    BD.B_to_awayV i β (MvPolynomial.C c) =
      HomogeneousLocalization.fromZeroRingHom BD.𝒜_V _ (BD.kToSV0 c) := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra (BD.𝒜_E i) := BD.gradedAlgebra_E i
  apply (BD.awayMap_η_equiv i β).injective
  rw [B_to_awayV, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply]
  change BD.B_to_awayE' i β (MvPolynomial.C c) =
    HomogeneousLocalization.Away.map (BD.η i) (BD.mkSV (MvPolynomial.X β.1))
      (HomogeneousLocalization.fromZeroRingHom BD.𝒜_V _ (BD.kToSV0 c))
  apply HomogeneousLocalization.val_injective
  change (HomogeneousLocalization.mk _).val =
    (HomogeneousLocalization.map (BD.η i) _ (HomogeneousLocalization.mk _)).val
  rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
  congr 1
  · change BD.mkSE i (MvPolynomial.C (MvPolynomial.C c)) =
      (BD.η i : BD.SV →+* BD.SE i) (BD.mkSV (MvPolynomial.C (MvPolynomial.C c)))
    simp [η, liftPVtoPE, bvToB]
  · ext; simp [map_one]

lemma B_to_awayV_X_inl (i : Fin BD.r) (β : BD.IdxE i) (m : Fin (BD.n i)) :
    letI := BD.gradedAlgebra_V
    BD.B_to_awayV i β (MvPolynomial.X (Sum.inl m)) =
      HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem β.1) 1
        (BD.mkSV (MvPolynomial.X (Function.update β.1 i m.succ)))
        (by simpa using BD.mkSV_X_mem (Function.update β.1 i m.succ)) := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra (BD.𝒜_E i) := BD.gradedAlgebra_E i
  apply (BD.awayMap_η_equiv i β).injective
  rw [B_to_awayV, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply]
  change BD.B_to_awayE' i β (MvPolynomial.X (Sum.inl m)) =
    HomogeneousLocalization.Away.map (BD.η i) (BD.mkSV (MvPolynomial.X β.1))
      (HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem β.1) 1
        (BD.mkSV (MvPolynomial.X (Function.update β.1 i m.succ)))
        (by simpa using BD.mkSV_X_mem (Function.update β.1 i m.succ)))
  apply HomogeneousLocalization.val_injective
  change (HomogeneousLocalization.mk _).val =
    (HomogeneousLocalization.map (BD.η i) _ (HomogeneousLocalization.mk _)).val
  rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, pow_one, B_to_SE0, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk]
  rw [show ((1 : BD.𝒜_E i 0) : BD.SE i) = 1 from rfl, one_mul]
  change (BD.η i) (BD.mkSV (MvPolynomial.X β.1)) *
      BD.mkSE i (MvPolynomial.C (MvPolynomial.X (Sum.inl m))) =
    (BD.η i) (BD.mkSV (MvPolynomial.X (Function.update β.1 i m.succ)))
  rw [mul_comm, BD.η_mkSV_X i β]
  have hup : (BD.η i) (BD.mkSV (MvPolynomial.X (Function.update β.1 i m.succ))) =
      BD.mkSE i (BD.wTilde i (Function.update β.1 i m.succ)) := by
    simp [η, liftPVtoPE]
  rw [hup]
  have hz : BD.zeroAt i (Function.update β.1 i m.succ) = β := by
    apply Subtype.ext
    funext j
    by_cases hj : j = i
    · subst hj; simp [zeroAt, β.2]
    · simp [zeroAt, hj]
  have hy : BD.yFactor i (Function.update β.1 i m.succ) = MvPolynomial.X (Sum.inl m) := by
    simp [yFactor]
  simp only [wTilde, hz, hy, map_mul]

lemma B_to_awayV_X_inr (i : Fin BD.r) (β : BD.IdxE i) (c : BD.Col) (α : BD.Idx) :
    letI := BD.gradedAlgebra_V
    BD.B_to_awayV i β (MvPolynomial.X (Sum.inr (c, α))) = BD.awayV β.1 c α := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra (BD.𝒜_E i) := BD.gradedAlgebra_E i
  apply (BD.awayMap_η_equiv i β).injective
  rw [B_to_awayV, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply]
  change BD.B_to_awayE' i β (MvPolynomial.X (Sum.inr (c, α))) =
    HomogeneousLocalization.Away.map (BD.η i) (BD.mkSV (MvPolynomial.X β.1)) (BD.awayV β.1 c α)
  apply HomogeneousLocalization.val_injective
  change (HomogeneousLocalization.mk _).val =
    (HomogeneousLocalization.map (BD.η i) _ (HomogeneousLocalization.mk _)).val
  rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, pow_zero, map_one, B_to_SE0, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk]
  rw [show ((1 : BD.𝒜_E i 0) : BD.SE i) = 1 from rfl, one_mul]
  change BD.mkSE i (MvPolynomial.C (MvPolynomial.X (Sum.inr (c, α)))) =
    (BD.η i : BD.SV →+* BD.SE i) (BD.mkSV (MvPolynomial.C (MvPolynomial.X (c, α))))
  simp [η, liftPVtoPE, bvToB]

lemma fE_comp_E_iso_hom (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_V
    letI := BD.gradedAlgebra_E i
    BD.fE i β ≫ (BD.E_iso i).hom =
      Spec.map (CommRingCat.ofHom (BD.awayMap_η_equiv i β).symm.toRingHom) ≫
        Proj.awayι (BD.𝒜_E i) (BD.η i (BD.mkSV (MvPolynomial.X β.1)))
          ((BD.η i).2 (BD.mkSV_X_mem β.1)) Nat.one_pos := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra (BD.𝒜_E i) := BD.gradedAlgebra_E i
  have hsq : Proj.awayι (BD.𝒜_E i) (BD.η i (BD.mkSV (MvPolynomial.X β.1)))
        ((BD.η i).2 (BD.mkSV_X_mem β.1)) Nat.one_pos ≫ (BD.E_iso i).inv =
      Spec.map (CommRingCat.ofHom (BD.awayMap_η_equiv i β).toRingHom) ≫ BD.fE i β := by
    haveI : Mono (BD.E i).ι := inferInstance
    rw [← cancel_mono (BD.E i).ι, Category.assoc, Category.assoc]
    change _ ≫ BD.E_proj_to_E i ≫ (BD.E i).ι = _
    rw [BD.E_proj_to_E_ι, BD.fE_ι]
    exact Proj.awayι_comp_map (BD.η i) (BD.η_irrelevant i) Nat.one_pos
      (BD.mkSV (MvPolynomial.X β.1)) (BD.mkSV_X_mem β.1)
  have hcomp_iso : Spec.map (CommRingCat.ofHom (BD.awayMap_η_equiv i β).symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (BD.awayMap_η_equiv i β).toRingHom) = 𝟙 _ := by
    rw [← Spec.map_comp]
    have hring : CommRingCat.ofHom (BD.awayMap_η_equiv i β).toRingHom ≫
        CommRingCat.ofHom (BD.awayMap_η_equiv i β).symm.toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact (BD.awayMap_η_equiv i β).symm_apply_apply x
    rw [hring, Spec.map_id]
  rw [← cancel_mono (BD.E_iso i).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Category.assoc, hsq, ← Category.assoc, hcomp_iso, Category.id_comp]

lemma fE_comp_b (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_V
    BD.fE i β ≫ BD.b i = Spec.map (CommRingCat.ofHom (BD.B_to_awayV i β)) := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra (BD.𝒜_E i) := BD.gradedAlgebra_E i
  rw [b, ← Category.assoc, BD.fE_comp_E_iso_hom i β, Category.assoc, BD.awayι'_comp_b_proj i β,
    ← Spec.map_comp]
  rfl

lemma b_comp_specC (i : Fin BD.r) :
    BD.b i ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* BD.B i)) =
      (BD.E i).ι ≫ BD.toSpecK := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  apply (BD.E_affineOpenCover i).openCover.hom_ext
  intro β
  change BD.fE i β ≫ BD.b i ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) =
    BD.fE i β ≫ (BD.E i).ι ≫ BD.toSpecK
  rw [← Category.assoc, BD.fE_comp_b i β, ← Spec.map_comp, ← Category.assoc,
    BD.fE_ι i β, BD.awayι_comp_toSpecK β.1]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact BD.B_to_awayV_C i β c

lemma bRingHom_C (i : Fin BD.r) (c : k) :
    BD.bRingHom i (MvPolynomial.C c) =
      ((BD.E i).ι ≫ BD.toSpecK).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c) := by
  have h := congr_arg Scheme.Hom.appTop (BD.b_comp_specC i)
  have h1 := ConcreteCategory.congr_hom h ((Scheme.ΓSpecIso (.of k)).inv.hom c)
  rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] at h1
  have hspec : (Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* BD.B i))).appTop
      ((Scheme.ΓSpecIso (.of k)).inv.hom c) =
      (Scheme.ΓSpecIso (.of (BD.B i))).inv.hom (MvPolynomial.C c) := by
    have hnat := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (MvPolynomial.C : k →+* BD.B i))) c
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
    exact hnat.symm
  change (BD.b i).appTop.hom ((Scheme.ΓSpecIso (.of (BD.B i))).inv.hom (MvPolynomial.C c)) = _
  rw [← hspec]
  exact h1

lemma π_0_mkSV_X (α : BD.Idx) :
    BD.π_0 (BD.mkSV (MvPolynomial.X α)) = BD.mkSZ (MvPolynomial.X α) := by
  change BD.mkSZ (BD.zeroSecPV (MvPolynomial.X α)) = BD.mkSZ (MvPolynomial.X α)
  simp [zeroSecPV]

/-- Ring isomorphism identifying `Away 𝒜_Z s` with `Away 𝒜_Z t` when `s = t`. -/
noncomputable def awayCast {s t : BD.SZ} (h : s = t) :
    letI := BD.gradedAlgebra_Z
    HomogeneousLocalization.Away BD.𝒜_Z s ≃+* HomogeneousLocalization.Away BD.𝒜_Z t := by
  letI := BD.gradedAlgebra_Z
  subst h
  exact RingEquiv.refl _

/-- `Away.map π_0` composed with `awayCast`, landing cleanly in `Away 𝒜_Z (mkSZ (X α))`. -/
noncomputable def awayMap_π_0 (α : BD.Idx) :
    letI := BD.gradedAlgebra_V
    letI := BD.gradedAlgebra_Z
    HomogeneousLocalization.Away BD.𝒜_V (BD.mkSV (MvPolynomial.X α)) →+*
      HomogeneousLocalization.Away BD.𝒜_Z (BD.mkSZ (MvPolynomial.X α)) :=
  letI := BD.gradedAlgebra_V
  letI := BD.gradedAlgebra_Z
  (BD.awayCast (BD.π_0_mkSV_X α)).toRingHom.comp
    (HomogeneousLocalization.Away.map BD.π_0 (BD.mkSV (MvPolynomial.X α)))

private lemma awayCast_mk {s t : BD.SZ} (h : s = t)
    (hs : s ∈ BD.𝒜_Z 1) (ht : t ∈ BD.𝒜_Z 1) (n : ℕ) (y : BD.SZ) (hy : y ∈ BD.𝒜_Z (n • 1)) :
    letI := BD.gradedAlgebra_Z
    BD.awayCast h (HomogeneousLocalization.Away.mk BD.𝒜_Z hs n y hy) =
      HomogeneousLocalization.Away.mk BD.𝒜_Z ht n y hy := by
  subst h; rfl

private lemma awayCast_awayι {s t : BD.SZ} (h : s = t)
    (hs : s ∈ BD.𝒜_Z 1) (ht : t ∈ BD.𝒜_Z 1) :
    letI := BD.gradedAlgebra_Z
    Proj.awayι BD.𝒜_Z t ht Nat.one_pos =
      Spec.map (CommRingCat.ofHom (BD.awayCast h).toRingHom) ≫
        Proj.awayι BD.𝒜_Z s hs Nat.one_pos := by
  let : GradedAlgebra BD.𝒜_Z := BD.gradedAlgebra_Z
  subst h
  have hid : CommRingCat.ofHom (BD.awayCast (rfl : s = s)).toRingHom = 𝟙 _ := rfl
  rw [hid, Spec.map_id, Category.id_comp]

lemma awayMap_π_0_mk (α : BD.Idx) (n : ℕ) (x : BD.SV) (hx : x ∈ BD.𝒜_V (n • 1)) :
    letI := BD.gradedAlgebra_V
    letI := BD.gradedAlgebra_Z
    BD.awayMap_π_0 α (HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) n x hx) =
      HomogeneousLocalization.Away.mk BD.𝒜_Z (BD.mkSZ_X_mem α) n (BD.π_0 x) (BD.π_0.2 hx) := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra BD.𝒜_Z := BD.gradedAlgebra_Z
  change BD.awayCast (BD.π_0_mkSV_X α)
      (HomogeneousLocalization.Away.map BD.π_0 (BD.mkSV (MvPolynomial.X α))
        (HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) n x hx)) = _
  have hmap : HomogeneousLocalization.Away.map BD.π_0 (BD.mkSV (MvPolynomial.X α))
      (HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem α) n x hx) =
      HomogeneousLocalization.Away.mk BD.𝒜_Z (BD.π_0.2 (BD.mkSV_X_mem α)) n (BD.π_0 x) (BD.π_0.2 hx) := by
    apply HomogeneousLocalization.val_injective
    change (HomogeneousLocalization.map BD.π_0 _ (HomogeneousLocalization.mk _)).val = _
    rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]
    congr 1; ext; simp
  rw [hmap]
  exact BD.awayCast_mk (BD.π_0_mkSV_X α) (BD.π_0.2 (BD.mkSV_X_mem α)) (BD.mkSZ_X_mem α) n (BD.π_0 x) (BD.π_0.2 hx)

lemma ker_awayMap_π_0' (α : BD.Idx) :
    letI := BD.gradedAlgebra_V
    letI := BD.gradedAlgebra_Z
    RingHom.ker (BD.awayMap_π_0 α) =
      Ideal.span (Set.range fun p : BD.Col × BD.Idx => BD.awayV α p.1 p.2) := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra BD.𝒜_Z := BD.gradedAlgebra_Z
  rw [← BD.ker_awayMap_π_0 α]
  ext x
  simp only [RingHom.mem_ker, awayMap_π_0, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, map_eq_zero_iff _ (BD.awayCast (BD.π_0_mkSV_X α)).injective]

lemma awayMap_π_0'_surjective (α : BD.Idx) :
    letI := BD.gradedAlgebra_V
    letI := BD.gradedAlgebra_Z
    Function.Surjective (BD.awayMap_π_0 α) := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra BD.𝒜_Z := BD.gradedAlgebra_Z
  exact (BD.awayCast (BD.π_0_mkSV_X α)).surjective.comp (BD.awayMap_π_0_surjective α)

/-- Chart morphism `Spec (S_Z)_{(w_β)} ⟶ Z_open i` for `β : IdxE i`. -/
noncomputable def fZ (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_Z
    Spec (.of (HomogeneousLocalization.Away BD.𝒜_Z (BD.mkSZ (MvPolynomial.X β.1)))) ⟶
      (BD.Z_open i).toScheme :=
  letI := BD.gradedAlgebra_Z
  IsOpenImmersion.lift (BD.Z_open i).ι
    (Proj.awayι BD.𝒜_Z (BD.mkSZ (MvPolynomial.X β.1)) (BD.mkSZ_X_mem β.1) Nat.one_pos)
    (by
      rw [Scheme.Opens.range_ι]
      change (Proj.awayι BD.𝒜_Z (BD.mkSZ (MvPolynomial.X β.1)) (BD.mkSZ_X_mem β.1) Nat.one_pos).opensRange.1 ⊆
        (BD.Z_open i : Set BD.Zbar)
      rw [Proj.opensRange_awayι]
      exact le_iSup (fun β : BD.IdxE i => Proj.basicOpen BD.𝒜_Z (BD.mkSZ (MvPolynomial.X β.1))) β)

lemma isOpenImmersion_fZ (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_Z
    IsOpenImmersion (BD.fZ i β) := by
  let : GradedAlgebra BD.𝒜_Z := BD.gradedAlgebra_Z
  unfold fZ
  infer_instance

lemma fZ_ι (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_Z
    BD.fZ i β ≫ (BD.Z_open i).ι =
      Proj.awayι BD.𝒜_Z (BD.mkSZ (MvPolynomial.X β.1)) (BD.mkSZ_X_mem β.1) Nat.one_pos :=
  IsOpenImmersion.lift_fac _ _ _

/-- The closed immersion `ι_Z_open i : (Z_open i) ⟶ (E i)`. -/
noncomputable def ι_Z_open (i : Fin BD.r) : (BD.Z_open i).toScheme ⟶ (BD.E i).toScheme :=
  (Scheme.isoOfEq BD.Zbar (BD.ι_Z_preimage_E i)).inv ≫ (BD.ι_Z ∣_ BD.E i)

instance isClosedImmersion_ι_Z_open (i : Fin BD.r) : IsClosedImmersion (BD.ι_Z_open i) := by
  have : IsClosedImmersion BD.ι_Z := BD.isClosedImmersion_ι_Z
  change IsClosedImmersion ((Scheme.isoOfEq BD.Zbar (BD.ι_Z_preimage_E i)).inv ≫ (BD.ι_Z ∣_ BD.E i))
  infer_instance

lemma ι_Z_open_ι (i : Fin BD.r) :
    BD.ι_Z_open i ≫ (BD.E i).ι = (BD.Z_open i).ι ≫ BD.ι_Z := by
  rw [ι_Z_open, Category.assoc, morphismRestrict_ι]
  simp [Scheme.isoOfEq]

lemma fZ_comp_ι_Z_open (i : Fin BD.r) (β : BD.IdxE i) :
    letI := BD.gradedAlgebra_V
    letI := BD.gradedAlgebra_Z
    BD.fZ i β ≫ BD.ι_Z_open i =
      Spec.map (CommRingCat.ofHom (BD.awayMap_π_0 β.1)) ≫ BD.fE i β := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra BD.𝒜_Z := BD.gradedAlgebra_Z
  haveI : Mono (BD.E i).ι := inferInstance
  rw [← cancel_mono (BD.E i).ι, Category.assoc, Category.assoc, BD.ι_Z_open_ι i,
    ← Category.assoc, BD.fZ_ι i β, BD.fE_ι i β]
  rw [BD.awayCast_awayι (BD.π_0_mkSV_X β.1) (BD.π_0.2 (BD.mkSV_X_mem β.1)) (BD.mkSZ_X_mem β.1),
    Category.assoc]
  unfold ι_Z
  rw [Proj.awayι_comp_map BD.π_0 BD.π_0_irrelevant Nat.one_pos
      (BD.mkSV (MvPolynomial.X β.1)) (BD.mkSV_X_mem β.1), ← Category.assoc, ← Spec.map_comp]
  rfl

/-- Sheaf separation on `(BD.Z_open i).toScheme` covered by `{ fZ i β }`. -/
lemma eq_zero_of_fZ_appTop_eq_zero (i : Fin BD.r) (x : Γ((BD.Z_open i).toScheme, ⊤))
    (h : letI := BD.gradedAlgebra_Z
      ∀ β : BD.IdxE i, (BD.fZ i β).appTop.hom x = 0) : x = 0 := by
  let : GradedAlgebra BD.𝒜_Z := BD.gradedAlgebra_Z
  have : ∀ β : BD.IdxE i, IsOpenImmersion (BD.fZ i β) := BD.isOpenImmersion_fZ i
  apply (BD.Z_open i).toScheme.sheaf.eq_of_locally_eq'
    (fun β : BD.IdxE i => (BD.fZ i β).opensRange) ⊤
    (fun _ => homOfLE le_top)
    (fun z _ => by
      obtain ⟨β, hβ⟩ := TopologicalSpace.Opens.mem_iSup.mp z.2
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨β, ?_⟩
      have h1 : z.1 ∈ (Proj.awayι BD.𝒜_Z (BD.mkSZ (MvPolynomial.X β.1))
          (BD.mkSZ_X_mem β.1) Nat.one_pos).opensRange := by
        rw [Proj.opensRange_awayι]; exact hβ
      obtain ⟨w, hw⟩ := h1
      refine ⟨w, Subtype.ext ?_⟩
      change (BD.fZ i β ≫ (BD.Z_open i).ι) w = z.1
      rw [BD.fZ_ι i β]; exact hw)
  intro β
  let Sβ : Scheme.{u} :=
    Spec (.of (HomogeneousLocalization.Away BD.𝒜_Z (BD.mkSZ (MvPolynomial.X β.1))))
  change ((BD.Z_open i).toScheme.presheaf.map (homOfLE le_top).op).hom x =
    ((BD.Z_open i).toScheme.presheaf.map (homOfLE le_top).op).hom 0
  rw [map_zero]
  have : IsIso ((BD.fZ i β).app (BD.fZ i β).opensRange) :=
    Scheme.Hom.isIso_app (BD.fZ i β) _ le_rfl
  apply (ConcreteCategory.bijective_of_isIso ((BD.fZ i β).app (BD.fZ i β).opensRange)).1
  rw [map_zero]
  have hnat : (BD.Z_open i).toScheme.presheaf.map (homOfLE le_top).op ≫
      (BD.fZ i β).app (BD.fZ i β).opensRange =
      (BD.fZ i β).appTop ≫ Sβ.presheaf.map (homOfLE le_top).op := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact (Scheme.Hom.appLE_map (BD.fZ i β) _ _).symm
  have h1 := ConcreteCategory.congr_hom hnat x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
  rw [h1]
  change (Sβ.presheaf.map (homOfLE le_top).op).hom ((BD.fZ i β).appTop.hom x) = 0
  rw [h β, map_zero]

lemma ι_Z_open_appTop_v_eq_zero (i : Fin BD.r) (c : BD.Col) (α : BD.Idx) :
    (BD.ι_Z_open i).appTop.hom (BD.bRingHom i (MvPolynomial.X (Sum.inr (c, α)))) = 0 := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra BD.𝒜_Z := BD.gradedAlgebra_Z
  apply BD.eq_zero_of_fZ_appTop_eq_zero i
  intro β
  have hcomp : BD.fZ i β ≫ BD.ι_Z_open i ≫ BD.b i =
      Spec.map (CommRingCat.ofHom ((BD.awayMap_π_0 β.1).comp (BD.B_to_awayV i β))) := by
    rw [← Category.assoc, BD.fZ_comp_ι_Z_open i β, Category.assoc, BD.fE_comp_b i β,
      ← Spec.map_comp]
    rfl
  have hring : (Scheme.ΓSpecIso _).hom.hom ((BD.fZ i β).appTop.hom
        ((BD.ι_Z_open i).appTop.hom (BD.bRingHom i (MvPolynomial.X (Sum.inr (c, α)))))) =
      BD.awayMap_π_0 β.1 (BD.B_to_awayV i β (MvPolynomial.X (Sum.inr (c, α)))) := by
    have hspec : (Scheme.ΓSpecIso (.of (BD.B i))).inv ≫
        (BD.fZ i β ≫ BD.ι_Z_open i ≫ BD.b i).appTop ≫ (Scheme.ΓSpecIso _).hom =
        CommRingCat.ofHom ((BD.awayMap_π_0 β.1).comp (BD.B_to_awayV i β)) := by
      rw [hcomp, ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    have h1 := ConcreteCategory.congr_hom hspec (MvPolynomial.X (Sum.inr (c, α)))
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.coe_comp,
      Function.comp_apply, CommRingCat.hom_ofHom] at h1
    exact h1
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).1
  rw [map_zero]
  change (Scheme.ΓSpecIso _).hom.hom _ = 0
  rw [hring, BD.B_to_awayV_X_inr i β c α]
  have hmem : BD.awayV β.1 c α ∈ RingHom.ker (BD.awayMap_π_0 β.1) := by
    rw [BD.ker_awayMap_π_0' β.1]
    exact Ideal.subset_span ⟨(c, α), rfl⟩
  exact hmem

/-- Exact set-theoretic characterization of `Set.range (ι_Z_open i)` inside `E i`:
`e ∈ Set.range (ι_Z_open i) ↔ ∀ c α, e ∉ basicOpen (bRingHom i (X (inr (c, α))))`. -/
lemma mem_range_ι_Z_open_iff (i : Fin BD.r) (e : (BD.E i).toScheme) :
    e ∈ Set.range (BD.ι_Z_open i) ↔
      ∀ (c : BD.Col) (α : BD.Idx),
        e ∉ (BD.E i).toScheme.basicOpen (BD.bRingHom i (MvPolynomial.X (Sum.inr (c, α)))) := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra BD.𝒜_Z := BD.gradedAlgebra_Z
  constructor
  · rintro ⟨z, rfl⟩ c α hmem
    have hz : z ∈ BD.ι_Z_open i ⁻¹ᵁ
        (BD.E i).toScheme.basicOpen (BD.bRingHom i (MvPolynomial.X (Sum.inr (c, α)))) := hmem
    rw [Scheme.Hom.preimage_basicOpen_top] at hz
    have h0 : (BD.ι_Z_open i).appTop (BD.bRingHom i (MvPolynomial.X (Sum.inr (c, α)))) = 0 :=
      BD.ι_Z_open_appTop_v_eq_zero i c α
    rw [h0, Scheme.basicOpen_zero] at hz
    exact hz
  · intro hall
    obtain ⟨β, hβ⟩ := TopologicalSpace.Opens.mem_iSup.mp e.2
    have h1 : e.1 ∈ (Proj.awayι BD.𝒜_V (BD.mkSV (MvPolynomial.X β.1))
        (BD.mkSV_X_mem β.1) Nat.one_pos).opensRange := by
      rw [Proj.opensRange_awayι]; exact hβ
    obtain ⟨x, hx⟩ := h1
    have hfe : BD.fE i β x = e := by
      apply Subtype.ext
      change (BD.fE i β ≫ (BD.E i).ι) x = e.1
      rw [BD.fE_ι i β]; exact hx
    have hker : RingHom.ker (BD.awayMap_π_0 β.1) ≤ x.asIdeal := by
      rw [BD.ker_awayMap_π_0' β.1, Ideal.span_le]
      rintro _ ⟨⟨c, α⟩, rfl⟩
      by_contra hnotmem
      apply hall c α
      rw [← hfe]
      change x ∈ BD.fE i β ⁻¹ᵁ
        (BD.E i).toScheme.basicOpen (BD.bRingHom i (MvPolynomial.X (Sum.inr (c, α))))
      have hpre : BD.fE i β ⁻¹ᵁ
          (BD.E i).toScheme.basicOpen (BD.bRingHom i (MvPolynomial.X (Sum.inr (c, α)))) =
          PrimeSpectrum.basicOpen (BD.B_to_awayV i β (MvPolynomial.X (Sum.inr (c, α)))) := by
        rw [Scheme.Hom.preimage_basicOpen_top]
        have hspec : (Scheme.ΓSpecIso (.of (BD.B i))).inv ≫
            (BD.fE i β ≫ BD.b i).appTop ≫ (Scheme.ΓSpecIso _).hom =
            CommRingCat.ofHom (BD.B_to_awayV i β) := by
          rw [BD.fE_comp_b i β, ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id,
            Category.comp_id]
        have happ : (BD.fE i β).appTop (BD.bRingHom i (MvPolynomial.X (Sum.inr (c, α)))) =
            (Scheme.ΓSpecIso _).inv.hom (BD.B_to_awayV i β (MvPolynomial.X (Sum.inr (c, α)))) := by
          have h2 := ConcreteCategory.congr_hom hspec (MvPolynomial.X (Sum.inr (c, α)))
          simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.coe_comp,
            Function.comp_apply, CommRingCat.hom_ofHom] at h2
          apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).1
          exact h2.trans (ConcreteCategory.congr_hom (Scheme.ΓSpecIso _).inv_hom_id _).symm
        rw [happ, basicOpen_eq_of_affine]
      rw [hpre, BD.B_to_awayV_X_inr i β c α]
      exact hnotmem
    have hsurj := BD.awayMap_π_0'_surjective β.1
    let φ := BD.awayMap_π_0 β.1
    let qI : Ideal (HomogeneousLocalization.Away BD.𝒜_Z (BD.mkSZ (MvPolynomial.X β.1))) :=
      Ideal.map φ x.asIdeal
    have hq_comap : Ideal.comap φ qI = x.asIdeal := by
      apply le_antisymm
      · intro a ha
        rw [Ideal.mem_comap] at ha
        obtain ⟨b, hb, hab⟩ : ∃ b ∈ x.asIdeal, φ b = φ a := by
          have hsupp : ∀ y ∈ Ideal.map φ x.asIdeal, ∃ b ∈ x.asIdeal, φ b = y := by
            intro y hy
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
            · rintro _ ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩
            · exact ⟨0, x.asIdeal.zero_mem, map_zero φ⟩
            · rintro _ _ _ _ ⟨b1, hb1, rfl⟩ ⟨b2, hb2, rfl⟩
              exact ⟨b1 + b2, x.asIdeal.add_mem hb1 hb2, map_add φ b1 b2⟩
            · rintro r _ _ ⟨b, hb, rfl⟩
              obtain ⟨r0, rfl⟩ := hsurj r
              exact ⟨r0 * b, x.asIdeal.mul_mem_left r0 hb, map_mul φ r0 b⟩
          exact hsupp _ ha
        have hsub : a - b ∈ RingHom.ker φ := by
          rw [RingHom.mem_ker, map_sub, hab, sub_self]
        have := x.asIdeal.add_mem (hker hsub) hb
        simpa using this
      · exact Ideal.le_comap_map
    have hq_prime : qI.IsPrime := by
      refine ⟨fun htop => x.isPrime.ne_top ?_, fun {a b} hab => ?_⟩
      · rw [← hq_comap, htop]; rfl
      · obtain ⟨a0, rfl⟩ := hsurj a
        obtain ⟨b0, rfl⟩ := hsurj b
        rw [← map_mul] at hab
        have hmem : a0 * b0 ∈ x.asIdeal := hq_comap ▸ hab
        rcases x.isPrime.mem_or_mem hmem with ha0 | hb0
        · exact Or.inl (Ideal.mem_map_of_mem φ ha0)
        · exact Or.inr (Ideal.mem_map_of_mem φ hb0)
    let z0 : PrimeSpectrum (HomogeneousLocalization.Away BD.𝒜_Z (BD.mkSZ (MvPolynomial.X β.1))) :=
      ⟨qI, hq_prime⟩
    refine ⟨BD.fZ i β z0, ?_⟩
    rw [← hfe]
    change (BD.fZ i β ≫ BD.ι_Z_open i) z0 = BD.fE i β x
    rw [BD.fZ_comp_ι_Z_open i β]
    change BD.fE i β (PrimeSpectrum.comap φ z0) = BD.fE i β x
    congr 1
    exact PrimeSpectrum.ext hq_comap

lemma awayMap_π_0_B_to_awayV_C (i : Fin BD.r) (β : BD.IdxE i) (c : k) :
    letI := BD.gradedAlgebra_V
    letI := BD.gradedAlgebra_Z
    BD.awayMap_π_0 β.1 (BD.B_to_awayV i β (MvPolynomial.C c)) =
      HomogeneousLocalization.Away.mk BD.𝒜_Z (BD.mkSZ_X_mem β.1) 0
        (BD.mkSZ (MvPolynomial.C c))
        ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c, rfl⟩ := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra BD.𝒜_Z := BD.gradedAlgebra_Z
  rw [BD.B_to_awayV_C i β c]
  have hc0 : (BD.kToSV0 c).1 ∈ BD.𝒜_V (0 • 1) := (BD.kToSV0 c).2
  have h0 : HomogeneousLocalization.fromZeroRingHom BD.𝒜_V _ (BD.kToSV0 c) =
      HomogeneousLocalization.Away.mk BD.𝒜_V (BD.mkSV_X_mem β.1) 0 (BD.kToSV0 c).1 hc0 := by
    apply HomogeneousLocalization.val_injective
    change Localization.mk (BD.kToSV0 c).1 1 =
      Localization.mk (BD.kToSV0 c).1 ⟨(BD.mkSV (MvPolynomial.X β.1)) ^ 0, _⟩
    congr 1
  rw [h0, BD.awayMap_π_0_mk β.1 0 (BD.kToSV0 c).1 hc0]
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.Away.val_mk]
  congr 1
  change BD.mkSZ (BD.zeroSecPV (MvPolynomial.C (MvPolynomial.C c))) = _
  simp [BundleData.zeroSecPV]

lemma awayMap_π_0_B_to_awayV_X_inl (i : Fin BD.r) (β : BD.IdxE i) (m : Fin (BD.n i)) :
    letI := BD.gradedAlgebra_V
    letI := BD.gradedAlgebra_Z
    BD.awayMap_π_0 β.1 (BD.B_to_awayV i β (MvPolynomial.X (Sum.inl m))) =
      HomogeneousLocalization.Away.mk BD.𝒜_Z (BD.mkSZ_X_mem β.1) 1
        (BD.mkSZ (MvPolynomial.X (Function.update β.1 i m.succ)))
        (by simpa using BD.mkSZ_X_mem (Function.update β.1 i m.succ)) := by
  let : GradedAlgebra BD.𝒜_V := BD.gradedAlgebra_V
  let : GradedAlgebra BD.𝒜_Z := BD.gradedAlgebra_Z
  rw [BD.B_to_awayV_X_inl i β m, BD.awayMap_π_0_mk β.1 1]
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.Away.val_mk]
  congr 1
  change BD.mkSZ (BD.zeroSecPV (MvPolynomial.X (Function.update β.1 i m.succ))) = _
  simp [BundleData.zeroSecPV]

end BundleData

namespace PrimaryData

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
variable {D : CoverData k X f} (PD : PrimaryData D)

/-- BundleData canonically attached to `PrimaryData D`, with `BD.IZ = PD.I_Z` definitionally. -/
noncomputable def toBundleData : BundleData k :=
  let h := PD.exists_homogeneous_generators_I_Z
  { r := D.r
    hr := D.hr
    n := D.n
    hn := D.hn
    s := h.choose
    F := h.choose_spec.choose
    degF := h.choose_spec.choose_spec.choose
    hdegF := h.choose_spec.choose_spec.choose_spec.1
    hF_hom := h.choose_spec.choose_spec.choose_spec.2.1
    IZ := PD.I_Z
    hIZ_eq := h.choose_spec.choose_spec.choose_spec.2.2
    hIW := PD.I_W_le_I_Z }

/-- Adapter for `PD.evalAwayPiece` typed directly over `PD.toBundleData.𝒜_Z`. -/
noncomputable def evalAwayPieceBD (α : SegreIdx D) (p : PD.Piece) :
    letI := PD.toBundleData.gradedAlgebra_Z
    HomogeneousLocalization.Away PD.toBundleData.𝒜_Z (PD.toBundleData.mkSZ (MvPolynomial.X α)) →+*
      Localization.Away (PD.θ p (MvPolynomial.X α)) :=
  PD.evalAwayPiece α p

lemma evalAwayPieceBD_mk (α : SegreIdx D) (p : PD.Piece)
    (n : ℕ) (x : PD.toBundleData.SZ) (hx : x ∈ PD.toBundleData.𝒜_Z (n • 1)) :
    letI := PD.toBundleData.gradedAlgebra_Z
    PD.evalAwayPieceBD α p
        (HomogeneousLocalization.Away.mk PD.toBundleData.𝒜_Z (PD.toBundleData.mkSZ_X_mem α) n x hx) =
      (Localization.mk (PD.θQuot p x) ⟨(PD.θ p (MvPolynomial.X α)) ^ n, ⟨n, rfl⟩⟩ :
        Localization.Away (PD.θ p (MvPolynomial.X α))) :=
  PD.evalAwayPiece_mk α p (PD.toBundleData.mkSZ_X_mem α) n x hx

lemma evalAwayBD_injective (α : SegreIdx D) :
    letI := PD.toBundleData.gradedAlgebra_Z
    Function.Injective (fun x : HomogeneousLocalization.Away PD.toBundleData.𝒜_Z
        (PD.toBundleData.mkSZ (MvPolynomial.X α)) =>
      fun p : PD.Piece => PD.evalAwayPieceBD α p x) :=
  PD.evalAway_injective α

/-- Ring hom `k[y_1..y_{n_i}] →+* Γ(Z_open i, ⊤)` coming from `b_i ∘ ι_Z_open i`. -/
noncomputable def yToZ (i : Fin D.r) :
    MvPolynomial (Fin (D.n i)) k →+* Γ((PD.toBundleData.Z_open i).toScheme, ⊤) :=
  ((PD.toBundleData.ι_Z_open i).appTop.hom).comp
    ((PD.toBundleData.bRingHom i).comp (MvPolynomial.rename Sum.inl).toRingHom)

/-- Restriction of `yToZ i` to the chart `D₊(w_β)` of `Z_open i`. -/
noncomputable def yToZ_chart (i : Fin D.r) (β : PD.toBundleData.IdxE i) :
    letI := PD.toBundleData.gradedAlgebra_Z
    MvPolynomial (Fin (D.n i)) k →+*
      HomogeneousLocalization.Away PD.toBundleData.𝒜_Z (PD.toBundleData.mkSZ (MvPolynomial.X β.1)) :=
  letI := PD.toBundleData.gradedAlgebra_Z
  ((Scheme.ΓSpecIso _).hom.hom.comp (PD.toBundleData.fZ i β).appTop.hom).comp (PD.yToZ i)

lemma yToZ_chart_C (i : Fin D.r) (β : PD.toBundleData.IdxE i) (c : k) :
    letI := PD.toBundleData.gradedAlgebra_Z
    PD.yToZ_chart i β (MvPolynomial.C c) =
      HomogeneousLocalization.Away.mk PD.toBundleData.𝒜_Z (PD.toBundleData.mkSZ_X_mem β.1) 0
        (PD.toBundleData.mkSZ (MvPolynomial.C c))
        ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c, rfl⟩ := by
  let : GradedAlgebra PD.toBundleData.𝒜_V := PD.toBundleData.gradedAlgebra_V
  let : GradedAlgebra PD.toBundleData.𝒜_Z := PD.toBundleData.gradedAlgebra_Z
  have hcomp : PD.toBundleData.fZ i β ≫ PD.toBundleData.ι_Z_open i ≫ PD.toBundleData.b i =
      Spec.map (CommRingCat.ofHom
        ((PD.toBundleData.awayMap_π_0 β.1).comp (PD.toBundleData.B_to_awayV i β))) := by
    rw [← Category.assoc, PD.toBundleData.fZ_comp_ι_Z_open i β, Category.assoc,
      PD.toBundleData.fE_comp_b i β, ← Spec.map_comp]
    rfl
  have hspec : (Scheme.ΓSpecIso (.of (PD.toBundleData.B i))).inv ≫
      (PD.toBundleData.fZ i β ≫ PD.toBundleData.ι_Z_open i ≫ PD.toBundleData.b i).appTop ≫
        (Scheme.ΓSpecIso _).hom =
      CommRingCat.ofHom ((PD.toBundleData.awayMap_π_0 β.1).comp (PD.toBundleData.B_to_awayV i β)) := by
    rw [hcomp, ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  have h1 := ConcreteCategory.congr_hom hspec (MvPolynomial.C c)
  simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.coe_comp,
    Function.comp_apply, CommRingCat.hom_ofHom] at h1
  have hval : PD.yToZ_chart i β (MvPolynomial.C c) =
      PD.toBundleData.awayMap_π_0 β.1 (PD.toBundleData.B_to_awayV i β (MvPolynomial.C c)) := by
    change (Scheme.ΓSpecIso _).hom.hom ((PD.toBundleData.fZ i β).appTop.hom
      ((PD.toBundleData.ι_Z_open i).appTop.hom
        (PD.toBundleData.bRingHom i ((MvPolynomial.rename Sum.inl) (MvPolynomial.C c))))) = _
    rw [MvPolynomial.rename_C]
    exact h1
  rw [hval]
  exact PD.toBundleData.awayMap_π_0_B_to_awayV_C i β c

lemma yToZ_chart_X (i : Fin D.r) (β : PD.toBundleData.IdxE i) (m : Fin (D.n i)) :
    letI := PD.toBundleData.gradedAlgebra_Z
    PD.yToZ_chart i β (MvPolynomial.X m) =
      HomogeneousLocalization.Away.mk PD.toBundleData.𝒜_Z (PD.toBundleData.mkSZ_X_mem β.1) 1
        (PD.toBundleData.mkSZ (MvPolynomial.X (Function.update β.1 i m.succ)))
        (by simpa using PD.toBundleData.mkSZ_X_mem (Function.update β.1 i m.succ)) := by
  let : GradedAlgebra PD.toBundleData.𝒜_V := PD.toBundleData.gradedAlgebra_V
  let : GradedAlgebra PD.toBundleData.𝒜_Z := PD.toBundleData.gradedAlgebra_Z
  have hcomp : PD.toBundleData.fZ i β ≫ PD.toBundleData.ι_Z_open i ≫ PD.toBundleData.b i =
      Spec.map (CommRingCat.ofHom
        ((PD.toBundleData.awayMap_π_0 β.1).comp (PD.toBundleData.B_to_awayV i β))) := by
    rw [← Category.assoc, PD.toBundleData.fZ_comp_ι_Z_open i β, Category.assoc,
      PD.toBundleData.fE_comp_b i β, ← Spec.map_comp]
    rfl
  have hspec : (Scheme.ΓSpecIso (.of (PD.toBundleData.B i))).inv ≫
      (PD.toBundleData.fZ i β ≫ PD.toBundleData.ι_Z_open i ≫ PD.toBundleData.b i).appTop ≫
        (Scheme.ΓSpecIso _).hom =
      CommRingCat.ofHom ((PD.toBundleData.awayMap_π_0 β.1).comp (PD.toBundleData.B_to_awayV i β)) := by
    rw [hcomp, ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  have h1 := ConcreteCategory.congr_hom hspec (MvPolynomial.X (Sum.inl m))
  simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.coe_comp,
    Function.comp_apply, CommRingCat.hom_ofHom] at h1
  have hval : PD.yToZ_chart i β (MvPolynomial.X m) =
      PD.toBundleData.awayMap_π_0 β.1
        (PD.toBundleData.B_to_awayV i β (MvPolynomial.X (Sum.inl m))) := by
    have hren : (MvPolynomial.rename (R := k)
        (Sum.inl : Fin (D.n i) → Fin (D.n i) ⊕ (PD.toBundleData.Col × PD.toBundleData.Idx)))
        (MvPolynomial.X m) = MvPolynomial.X (Sum.inl m) := MvPolynomial.rename_X _ _
    change (Scheme.ΓSpecIso _).hom.hom ((PD.toBundleData.fZ i β).appTop.hom
      ((PD.toBundleData.ι_Z_open i).appTop.hom
        (PD.toBundleData.bRingHom i ((MvPolynomial.rename (R := k)
          (Sum.inl : Fin (D.n i) → Fin (D.n i) ⊕ (PD.toBundleData.Col × PD.toBundleData.Idx)))
          (MvPolynomial.X m))))) = _
    rw [hren]
    exact h1
  rw [hval]
  exact PD.toBundleData.awayMap_π_0_B_to_awayV_X_inl i β m

/-- On every piece `p` with `ξ p ∈ U i`, `evalAwayPieceBD β p ∘ yToZ_chart i β` agrees with
`algebraMap ∘ ρ p i hi ∘ D.ψ i`. -/
lemma evalAwayPieceBD_yToZ_chart (i : Fin D.r) (β : PD.toBundleData.IdxE i) (p : PD.Piece)
    (hi : PD.ξ p ∈ D.U i) (P : MvPolynomial (Fin (D.n i)) k) :
    letI := PD.toBundleData.gradedAlgebra_Z
    PD.evalAwayPieceBD β.1 p (PD.yToZ_chart i β P) =
      algebraMap (PD.G p) (Localization.Away (PD.θ p (MvPolynomial.X β.1)))
        (PD.ρ p i hi (D.ψ i P)) := by
  let : GradedAlgebra PD.toBundleData.𝒜_Z := PD.toBundleData.gradedAlgebra_Z
  have heq : (PD.evalAwayPieceBD β.1 p).comp (PD.yToZ_chart i β) =
      (algebraMap (PD.G p) (Localization.Away (PD.θ p (MvPolynomial.X β.1)))).comp
        ((PD.ρ p i hi).comp (D.ψ i)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, PD.yToZ_chart_C i β c]
      refine (PD.evalAwayPieceBD_mk (β.1 : SegreIdx D) p 0
        (PD.toBundleData.mkSZ (MvPolynomial.C c))
        ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c, rfl⟩).trans ?_
      change Localization.mk (PD.θ p (MvPolynomial.C c)) ⟨_, _⟩ = _
      rw [PD.θ_C p c, ← PD.ρ_k p i hi c]
      exact Localization.mk_one_eq_algebraMap _
    · intro m
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, PD.yToZ_chart_X i β m]
      let b0 : SegreIdx D := β.1
      have hb0i : b0 i = 0 := β.2
      refine (PD.evalAwayPieceBD_mk b0 p 1
        (PD.toBundleData.mkSZ (MvPolynomial.X (Function.update b0 i m.succ)))
        (by simpa using PD.toBundleData.mkSZ_X_mem (Function.update b0 i m.succ))).trans ?_
      change Localization.mk (PD.θ p (MvPolynomial.X (Function.update b0 i m.succ))) _ = _
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, pow_one]
      rw [PD.θ_X p (Function.update b0 i m.succ), PD.θ_X p b0]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      rw [Function.update_self, PD.zCoord_succ_of_mem p hi m, hb0i,
        PD.zCoord_zero_of_mem p hi, one_mul, mul_comm (PD.ρ p i hi (D.ψ i (MvPolynomial.X m)))]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  exact RingHom.congr_fun heq P

lemma ker_ψ_le_ker_yToZ (i : Fin D.r) :
    RingHom.ker (D.ψ i) ≤ RingHom.ker (PD.yToZ i) := by
  let : GradedAlgebra PD.toBundleData.𝒜_Z := PD.toBundleData.gradedAlgebra_Z
  intro P hP
  rw [RingHom.mem_ker] at hP ⊢
  have hchart : ∀ β : PD.toBundleData.IdxE i, PD.yToZ_chart i β P = 0 := by
    intro β
    apply PD.evalAwayBD_injective β.1
    funext p
    dsimp only
    rw [map_zero]
    by_cases hi : PD.ξ p ∈ D.U i
    · rw [PD.evalAwayPieceBD_yToZ_chart i β p hi P, hP, map_zero, map_zero]
    · have h0 : PD.θ p (MvPolynomial.X β.1) = 0 := PD.θ_X_eq_zero_of_notMem p hi β.2
      have hsub : Subsingleton (Localization.Away (PD.θ p (MvPolynomial.X β.1))) := by
        rw [h0]
        exact IsLocalization.subsingleton (M := Submonoid.powers (0 : PD.G p)) ⟨1, pow_one 0⟩
      exact Subsingleton.elim _ _
  apply PD.toBundleData.eq_zero_of_fZ_appTop_eq_zero i
  intro β
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).1
  rw [map_zero]
  exact hchart β

/-- Canonical ring hom `qRingHom i : Γ(X, U i) →+* Γ(Z_open i, ⊤)`. -/
noncomputable def qRingHom (i : Fin D.r) :
    Γ(X, D.U i) →+* Γ((PD.toBundleData.Z_open i).toScheme, ⊤) :=
  (Ideal.Quotient.lift (RingHom.ker (D.ψ i)) (PD.yToZ i) (PD.ker_ψ_le_ker_yToZ i)).comp
    (RingHom.quotientKerEquivOfSurjective (D.hψ_surj i)).symm.toRingHom

lemma qRingHom_comp_ψ (i : Fin D.r) (P : MvPolynomial (Fin (D.n i)) k) :
    PD.qRingHom i (D.ψ i P) = PD.yToZ i P := by
  unfold qRingHom
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  have hsymm : (RingHom.quotientKerEquivOfSurjective (D.hψ_surj i)).symm (D.ψ i P) =
      Ideal.Quotient.mk (RingHom.ker (D.ψ i)) P := by
    apply (RingHom.quotientKerEquivOfSurjective (D.hψ_surj i)).injective
    rw [RingEquiv.apply_symm_apply]
    rfl
  rw [hsymm]
  rfl

/-- Restriction of `qRingHom i` to the chart `D₊(w_β)` of `Z_open i`. -/
noncomputable def qRingHom_chart (i : Fin D.r) (β : PD.toBundleData.IdxE i) :
    letI := PD.toBundleData.gradedAlgebra_Z
    Γ(X, D.U i) →+*
      HomogeneousLocalization.Away PD.toBundleData.𝒜_Z (PD.toBundleData.mkSZ (MvPolynomial.X β.1)) :=
  letI := PD.toBundleData.gradedAlgebra_Z
  ((Scheme.ΓSpecIso _).hom.hom.comp (PD.toBundleData.fZ i β).appTop.hom).comp (PD.qRingHom i)

lemma evalAwayPieceBD_qRingHom_chart (i : Fin D.r) (β : PD.toBundleData.IdxE i) (p : PD.Piece)
    (hi : PD.ξ p ∈ D.U i) (a : Γ(X, D.U i)) :
    letI := PD.toBundleData.gradedAlgebra_Z
    PD.evalAwayPieceBD β.1 p (PD.qRingHom_chart i β a) =
      algebraMap (PD.G p) (Localization.Away (PD.θ p (MvPolynomial.X β.1)))
        (PD.ρ p i hi a) := by
  let : GradedAlgebra PD.toBundleData.𝒜_Z := PD.toBundleData.gradedAlgebra_Z
  obtain ⟨P, rfl⟩ := D.hψ_surj i a
  change PD.evalAwayPieceBD β.1 p
    ((Scheme.ΓSpecIso _).hom.hom
      ((PD.toBundleData.fZ i β).appTop.hom (PD.qRingHom i (D.ψ i P)))) = _
  rw [PD.qRingHom_comp_ψ i P]
  exact PD.evalAwayPieceBD_yToZ_chart i β p hi P

/-- **Schematic Dominance**: `qRingHom i : Γ(X, U i) →+* Γ(Z_open i, ⊤)` is INJECTIVE! -/
lemma qRingHom_injective (i : Fin D.r) : Function.Injective (PD.qRingHom i) := by
  let : GradedAlgebra PD.toBundleData.𝒜_Z := PD.toBundleData.gradedAlgebra_Z
  intro a1 a2 h
  apply PD.injective_toG_self i
  funext q
  let p : PD.Piece := ⟨i, q⟩
  have hbi : PD.baseIdx p i = 0 := by
    simp [baseIdx]
    exact PD.ξ_mem_self p
  let βp : PD.toBundleData.IdxE i := ⟨PD.baseIdx p, hbi⟩
  have hchart : PD.qRingHom_chart i βp a1 = PD.qRingHom_chart i βp a2 := by
    simp [qRingHom_chart, h]
  have hev := congr_arg (PD.evalAwayPieceBD βp.1 p) hchart
  rw [PD.evalAwayPieceBD_qRingHom_chart i βp p (PD.ξ_mem_self p) a1,
    PD.evalAwayPieceBD_qRingHom_chart i βp p (PD.ξ_mem_self p) a2, PD.ρ_self p] at hev
  have hθ1 : PD.θ p (MvPolynomial.X βp.1) = 1 := PD.θ_baseIdx p
  have hinj : Function.Injective
      (algebraMap (PD.G p) (Localization.Away (PD.θ p (MvPolynomial.X βp.1)))) := by
    apply IsLocalization.injective (M := Submonoid.powers (PD.θ p (MvPolynomial.X βp.1)))
      (Localization.Away (PD.θ p (MvPolynomial.X βp.1)))
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [hθ1, one_pow]
    exact Submonoid.one_mem _
  exact hinj hev

/-- The scheme morphism `q i : (Z_open i).toScheme ⟶ (D.U i).toScheme`. -/
noncomputable def q (i : Fin D.r) : (PD.toBundleData.Z_open i).toScheme ⟶ (D.U i).toScheme :=
  (PD.toBundleData.Z_open i).toScheme.toSpecΓ ≫
    Spec.map (CommRingCat.ofHom (R := Γ(X, D.U i))
      (S := Γ((PD.toBundleData.Z_open i).toScheme, ⊤)) (PD.qRingHom i)) ≫ (D.hU i).isoSpec.inv

lemma q_comp_isoSpec_hom (i : Fin D.r) :
    PD.q i ≫ (D.hU i).isoSpec.hom =
      (PD.toBundleData.Z_open i).toScheme.toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (R := Γ(X, D.U i))
          (S := Γ((PD.toBundleData.Z_open i).toScheme, ⊤)) (PD.qRingHom i)) := by
  rw [q, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

lemma q_appTop (i : Fin D.r) :
    (D.U i).topIso.inv ≫ (PD.q i).appTop =
      CommRingCat.ofHom (R := Γ(X, D.U i))
        (S := Γ((PD.toBundleData.Z_open i).toScheme, ⊤)) (PD.qRingHom i) := by
  have h1 := congr_arg Scheme.Hom.appTop (PD.q_comp_isoSpec_hom i)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_hom,
    Scheme.Opens.toSpecΓ_appTop, Category.assoc, Scheme.toSpecΓ_appTop] at h1
  have h3 := congr_arg (fun m => (Scheme.ΓSpecIso Γ(X, D.U i)).inv ≫ m) h1
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp,
    ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id] at h3
  exact h3

lemma fZ_comp_q_comp_isoSpec (i : Fin D.r) (β : PD.toBundleData.IdxE i) :
    letI := PD.toBundleData.gradedAlgebra_Z
    PD.toBundleData.fZ i β ≫ PD.q i ≫ (D.hU i).isoSpec.hom =
      Spec.map (CommRingCat.ofHom (PD.qRingHom_chart i β)) := by
  let : GradedAlgebra PD.toBundleData.𝒜_Z := PD.toBundleData.gradedAlgebra_Z
  rw [PD.q_comp_isoSpec_hom i, ← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc,
    ← Spec.map_comp, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
  rfl

lemma q_comp_f (i : Fin D.r) :
    PD.q i ≫ (D.U i).ι ≫ f =
      PD.toBundleData.ι_Z_open i ≫ (PD.toBundleData.E i).ι ≫ PD.toBundleData.toSpecK := by
  rw [← cancel_mono (Spec (.of k)).toSpecΓ]
  rw [Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  obtain ⟨c, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2 x
  have hlhs : (PD.q i ≫ (D.U i).ι ≫ f).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c) =
      PD.qRingHom i (D.ψ i (MvPolynomial.C c)) := by
    have hψc : D.ψ i (MvPolynomial.C c) = f.appLE ⊤ (D.U i) le_top ((Scheme.ΓSpecIso (.of k)).inv c) :=
      D.hψ_k i c
    have htop : ((D.U i).ι ≫ f).appTop ((Scheme.ΓSpecIso (.of k)).inv c) =
        (D.U i).topIso.inv (D.ψ i (MvPolynomial.C c)) := by
      rw [hψc]
      have hle : ((D.U i).ι ≫ f).appTop = f.appLE ⊤ (D.U i) le_top ≫ (D.U i).topIso.inv := by
        rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
        have h1 := Scheme.Hom.appLE_comp_appLE (D.U i).ι f ⊤ (D.U i) (((D.U i).ι ≫ f) ⁻¹ᵁ ⊤) le_top
          (by simp)
        rw [← h1]
        congr 1
        refine (Scheme.Opens.ι_appLE (D.U i) (D.U i) (((D.U i).ι ≫ f) ⁻¹ᵁ ⊤) _).trans ?_
        exact congr_arg X.presheaf.map (Subsingleton.elim _ _)
      exact ConcreteCategory.congr_hom hle _
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
    change (PD.q i).appTop (((D.U i).ι ≫ f).appTop ((Scheme.ΓSpecIso (.of k)).inv c)) = _
    rw [htop]
    exact ConcreteCategory.congr_hom (PD.q_appTop i) (D.ψ i (MvPolynomial.C c))
  rw [hlhs, PD.qRingHom_comp_ψ i (MvPolynomial.C c)]
  have hrenC : (MvPolynomial.rename (R := k)
      (Sum.inl : Fin (D.n i) → Fin (D.n i) ⊕ (PD.toBundleData.Col × PD.toBundleData.Idx)))
      (MvPolynomial.C c) = MvPolynomial.C c := MvPolynomial.rename_C _ _
  change (PD.toBundleData.ι_Z_open i).appTop.hom
      (PD.toBundleData.bRingHom i ((MvPolynomial.rename (R := k)
        (Sum.inl : Fin (D.n i) → Fin (D.n i) ⊕ (PD.toBundleData.Col × PD.toBundleData.Idx)))
        (MvPolynomial.C c))) = _
  rw [hrenC]
  exact congr_arg (PD.toBundleData.ι_Z_open i).appTop.hom (PD.toBundleData.bRingHom_C i c)

/-! ### Compatibility of `q_i` and `q_j` on overlaps (using `IsSeparated f`) -/

section Overlap

variable [IsSeparated f]

lemma isSeparated_terminal_from (PD : PrimaryData D) : IsSeparated (terminal.from X) := by
  have : IsSeparated (terminal.from (Spec (.of k))) := inferInstance
  have hcomp : f ≫ terminal.from (Spec (.of k)) = terminal.from X := Subsingleton.elim _ _
  rw [← hcomp]
  infer_instance

lemma isAffineOpen_U_inf (PD : PrimaryData D) (i j : Fin D.r) : IsAffineOpen (D.U i ⊓ D.U j) := by
  have : IsSeparated (terminal.from X) := PD.isSeparated_terminal_from
  have : IsClosedImmersion (pullback.diagonal (terminal.from X)) := inferInstance
  have : IsAffineHom (pullback.diagonal (terminal.from X)) := inferInstance
  exact IsAffineOpen.inf (D.hU i) (D.hU j)

/-- Ring hom `Γ(X, U i) ⊗[k] Γ(X, U j) →+* Γ(X, U i ⊓ U j)` induced by restrictions. -/
noncomputable def mulRes (_PD : PrimaryData D) (i j : Fin D.r) :
    letI : Algebra k Γ(X, D.U i) := ((D.ψ i).comp MvPolynomial.C).toAlgebra
    letI : Algebra k Γ(X, D.U j) := ((D.ψ j).comp MvPolynomial.C).toAlgebra
    (Γ(X, D.U i) ⊗[k] Γ(X, D.U j)) →+* Γ(X, D.U i ⊓ D.U j) := by
  letI : Algebra k Γ(X, D.U i) := ((D.ψ i).comp MvPolynomial.C).toAlgebra
  letI : Algebra k Γ(X, D.U j) := ((D.ψ j).comp MvPolynomial.C).toAlgebra
  let kInf : k →+* Γ(X, D.U i ⊓ D.U j) :=
    (f.appLE ⊤ (D.U i ⊓ D.U j) le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  letI : Algebra k Γ(X, D.U i ⊓ D.U j) := kInf.toAlgebra
  let resI : Γ(X, D.U i) →ₐ[k] Γ(X, D.U i ⊓ D.U j) :=
    { toRingHom := (X.presheaf.map (homOfLE inf_le_left).op).hom
      commutes' := fun c => by
        change X.presheaf.map (homOfLE inf_le_left).op (D.ψ i (MvPolynomial.C c)) =
          f.appLE ⊤ (D.U i ⊓ D.U j) le_top ((Scheme.ΓSpecIso (.of k)).inv c)
        rw [D.hψ_k i c]
        exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_map f _ _) _ }
  let resJ : Γ(X, D.U j) →ₐ[k] Γ(X, D.U i ⊓ D.U j) :=
    { toRingHom := (X.presheaf.map (homOfLE inf_le_right).op).hom
      commutes' := fun c => by
        change X.presheaf.map (homOfLE inf_le_right).op (D.ψ j (MvPolynomial.C c)) =
          f.appLE ⊤ (D.U i ⊓ D.U j) le_top ((Scheme.ΓSpecIso (.of k)).inv c)
        rw [D.hψ_k j c]
        exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_map f _ _) _ }
  exact (Algebra.TensorProduct.lift resI resJ (fun _ _ => Commute.all _ _)).toRingHom

lemma mulRes_tmul (i j : Fin D.r) (a : Γ(X, D.U i)) (b : Γ(X, D.U j)) :
    letI : Algebra k Γ(X, D.U i) := ((D.ψ i).comp MvPolynomial.C).toAlgebra
    letI : Algebra k Γ(X, D.U j) := ((D.ψ j).comp MvPolynomial.C).toAlgebra
    PD.mulRes i j (a ⊗ₜ[k] b) =
      X.presheaf.map (homOfLE inf_le_left).op a * X.presheaf.map (homOfLE inf_le_right).op b := by
  let : Algebra k Γ(X, D.U i) := ((D.ψ i).comp MvPolynomial.C).toAlgebra
  let : Algebra k Γ(X, D.U j) := ((D.ψ j).comp MvPolynomial.C).toAlgebra
  change (X.presheaf.map (homOfLE inf_le_left).op).hom a *
      (X.presheaf.map (homOfLE inf_le_right).op).hom b = _
  rfl

lemma fromSpec_comp_f (_PD : PrimaryData D) (i : Fin D.r) :
    letI : Algebra k Γ(X, D.U i) := ((D.ψ i).comp MvPolynomial.C).toAlgebra
    (D.hU i).fromSpec ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, D.U i))) := by
  let : Algebra k Γ(X, D.U i) := ((D.ψ i).comp MvPolynomial.C).toAlgebra
  rw [← cancel_mono (Spec (.of k)).toSpecΓ, Scheme.toSpecΓ_naturality,
    ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, Scheme.toSpecΓ_naturality,
    ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  obtain ⟨c, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2 x
  have h1 : ((D.hU i).fromSpec ≫ f).appTop ((Scheme.ΓSpecIso (.of k)).inv c) =
      (Scheme.ΓSpecIso Γ(X, D.U i)).inv (D.ψ i (MvPolynomial.C c)) := by
    rw [D.hψ_k i c]
    have hcomp : ((D.hU i).fromSpec ≫ f).appTop =
        f.appLE ⊤ (D.U i) le_top ≫ (Scheme.ΓSpecIso Γ(X, D.U i)).inv := by
      have htop : ((D.hU i).isoSpec.inv).appTop =
          (D.U i).topIso.hom ≫ (Scheme.ΓSpecIso Γ(X, D.U i)).inv :=
        IsAffineOpen.isoSpec_inv_appTop (D.hU i)
      have hle : ((D.U i).ι ≫ f).appTop = f.appLE ⊤ (D.U i) le_top ≫ (D.U i).topIso.inv := by
        rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
        have h1 := Scheme.Hom.appLE_comp_appLE (D.U i).ι f ⊤ (D.U i) (((D.U i).ι ≫ f) ⁻¹ᵁ ⊤) le_top
          (by simp)
        rw [← h1]
        congr 1
        refine (Scheme.Opens.ι_appLE (D.U i) (D.U i) (((D.U i).ι ≫ f) ⁻¹ᵁ ⊤) _).trans ?_
        exact congr_arg X.presheaf.map (Subsingleton.elim _ _)
      rw [← IsAffineOpen.isoSpec_inv_ι, Category.assoc, Scheme.Hom.comp_appTop, hle, htop,
        Category.assoc, Iso.inv_hom_id_assoc]
    exact ConcreteCategory.congr_hom hcomp _
  have h2 : (Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, D.U i)))).appTop
      ((Scheme.ΓSpecIso (.of k)).inv c) =
      (Scheme.ΓSpecIso Γ(X, D.U i)).inv (D.ψ i (MvPolynomial.C c)) := by
    have hnat := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k Γ(X, D.U i)))) c
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
    exact hnat.symm
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  change (Scheme.ΓSpecIso Γ(X, D.U i)).hom (((D.hU i).fromSpec ≫ f).appTop _) =
    (Scheme.ΓSpecIso Γ(X, D.U i)).hom ((Spec.map _).appTop _)
  rw [h1, h2]

set_option maxHeartbeats 400000 in
private lemma isIso_toPB_inf (_PD : PrimaryData D) (i j : Fin D.r) :
    IsIso (pullback.lift (X.homOfLE (inf_le_left : D.U i ⊓ D.U j ≤ D.U i) ≫ (D.hU i).isoSpec.hom)
      (X.homOfLE (inf_le_right : D.U i ⊓ D.U j ≤ D.U j) ≫ (D.hU j).isoSpec.hom) (by
        rw [Category.assoc, Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec,
          IsAffineOpen.isoSpec_hom_fromSpec, Scheme.homOfLE_ι, Scheme.homOfLE_ι])) := by
  let toPB : (D.U i ⊓ D.U j).toScheme ⟶ pullback (D.hU i).fromSpec (D.hU j).fromSpec :=
    pullback.lift (X.homOfLE inf_le_left ≫ (D.hU i).isoSpec.hom)
      (X.homOfLE inf_le_right ≫ (D.hU j).isoSpec.hom) (by
        rw [Category.assoc, Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec,
          IsAffineOpen.isoSpec_hom_fromSpec, Scheme.homOfLE_ι, Scheme.homOfLE_ι])
  haveI : IsOpenImmersion toPB := by
    haveI : IsOpenImmersion (toPB ≫ pullback.fst _ _) := by
      rw [pullback.lift_fst]; infer_instance
    exact IsOpenImmersion.of_comp toPB (pullback.fst _ _)
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  apply le_antisymm le_top
  intro z _
  let x1 := (pullback.fst (D.hU i).fromSpec (D.hU j).fromSpec) z
  let x2 := (pullback.snd (D.hU i).fromSpec (D.hU j).fromSpec) z
  have heq : (D.hU i).fromSpec x1 = (D.hU j).fromSpec x2 := by
    change (pullback.fst _ _ ≫ (D.hU i).fromSpec) z = (pullback.snd _ _ ≫ (D.hU j).fromSpec) z
    rw [pullback.condition]
  have hmem : (D.hU i).fromSpec x1 ∈ D.U i ⊓ D.U j :=
    ⟨((D.hU i).isoSpec.inv x1).2, heq ▸ ((D.hU j).isoSpec.inv x2).2⟩
  refine ⟨⟨(D.hU i).fromSpec x1, hmem⟩, ?_⟩
  have hinj : Function.Injective (pullback.fst (D.hU i).fromSpec (D.hU j).fromSpec) :=
    (pullback.fst (D.hU i).fromSpec (D.hU j).fromSpec).isOpenEmbedding.injective
  apply hinj
  change (toPB ≫ pullback.fst _ _) ⟨(D.hU i).fromSpec x1, hmem⟩ = x1
  rw [pullback.lift_fst]
  have hinj2 : Function.Injective (D.hU i).fromSpec :=
    (D.hU i).fromSpec.isOpenEmbedding.injective
  apply hinj2
  change (X.homOfLE inf_le_left ≫ (D.hU i).isoSpec.hom ≫ (D.hU i).fromSpec) _ = _
  rw [IsAffineOpen.isoSpec_hom_fromSpec, Scheme.homOfLE_ι]
  rfl

set_option maxHeartbeats 400000 in
/-- Since `f : X ⟶ Spec k` is separated, `Γ(X, U i) ⊗[k] Γ(X, U j) →+* Γ(X, U i ⊓ U j)`
is surjective. -/
lemma mulRes_surjective (i j : Fin D.r) :
    letI : Algebra k Γ(X, D.U i) := ((D.ψ i).comp MvPolynomial.C).toAlgebra
    letI : Algebra k Γ(X, D.U j) := ((D.ψ j).comp MvPolynomial.C).toAlgebra
    Function.Surjective (PD.mulRes i j) := by
  let : Algebra k Γ(X, D.U i) := ((D.ψ i).comp MvPolynomial.C).toAlgebra
  let : Algebra k Γ(X, D.U j) := ((D.ψ j).comp MvPolynomial.C).toAlgebra
  have hUi_f : (D.hU i).fromSpec ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, D.U i))) := PD.fromSpec_comp_f i
  have hUj_f : (D.hU j).fromSpec ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, D.U j))) := PD.fromSpec_comp_f j
  let hInf := PD.isAffineOpen_U_inf i j
  let toPB : (D.U i ⊓ D.U j).toScheme ⟶ pullback (D.hU i).fromSpec (D.hU j).fromSpec :=
    pullback.lift (X.homOfLE inf_le_left ≫ (D.hU i).isoSpec.hom)
      (X.homOfLE inf_le_right ≫ (D.hU j).isoSpec.hom) (by
        rw [Category.assoc, Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec,
          IsAffineOpen.isoSpec_hom_fromSpec, Scheme.homOfLE_ι, Scheme.homOfLE_ι])
  haveI : IsIso toPB := PD.isIso_toPB_inf i j
  let pbIso : pullback ((D.hU i).fromSpec ≫ f) ((D.hU j).fromSpec ≫ f) ≅
      Spec (.of (Γ(X, D.U i) ⊗[k] Γ(X, D.U j))) :=
    pullback.congrHom hUi_f hUj_f ≪≫ pullbackSpecIso k Γ(X, D.U i) Γ(X, D.U j)
  let hMap : Spec Γ(X, D.U i ⊓ D.U j) ⟶ Spec (.of (Γ(X, D.U i) ⊗[k] Γ(X, D.U j))) :=
    hInf.isoSpec.inv ≫ toPB ≫ pullback.mapDesc (D.hU i).fromSpec (D.hU j).fromSpec f ≫ pbIso.hom
  haveI : IsClosedImmersion hMap := inferInstance
  -- Compare `φ := ΓSpecIso.inv ≫ hMap.appTop ≫ ΓSpecIso.hom` directly with `PD.mulRes i j`!
  let φ : CommRingCat.of (Γ(X, D.U i) ⊗[k] Γ(X, D.U j)) ⟶ Γ(X, D.U i ⊓ D.U j) :=
    (Scheme.ΓSpecIso _).inv ≫ hMap.appTop ≫ (Scheme.ΓSpecIso _).hom
  have hfst : hMap ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        Γ(X, D.U i) →+* Γ(X, D.U i) ⊗[k] Γ(X, D.U j))) =
      Spec.map (X.presheaf.map (homOfLE inf_le_left).op) := by
    rw [← pullbackSpecIso_inv_fst, ← Category.assoc]
    simp only [hMap, pbIso, Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc]
    have h1 : (pullback.congrHom hUi_f hUj_f).hom ≫ pullback.fst _ _ = pullback.fst _ _ := by
      simp only [pullback.congrHom, asIso_hom, pullback.map, Category.comp_id,
        pullback.lift_fst]
    have h2 : pullback.mapDesc (D.hU i).fromSpec (D.hU j).fromSpec f ≫ pullback.fst _ _ =
        pullback.fst _ _ := pullback.lift_fst _ _ _
    rw [h1, h2, ← Category.assoc, Category.assoc hInf.isoSpec.inv, pullback.lift_fst,
      IsAffineOpen.isoSpec_hom,
      ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map (D.U i ⊓ D.U j) (D.U i) inf_le_left,
      ← Category.assoc, IsAffineOpen.isoSpec_inv_toSpecΓ, Category.id_comp]
  have hsnd : hMap ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight :
          Γ(X, D.U j) →ₐ[k] Γ(X, D.U i) ⊗[k] Γ(X, D.U j)).toRingHom) =
      Spec.map (X.presheaf.map (homOfLE inf_le_right).op) := by
    have hsnd_iso : (pullbackSpecIso k Γ(X, D.U i) Γ(X, D.U j)).inv ≫ pullback.snd _ _ =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
          Γ(X, D.U j) →ₐ[k] Γ(X, D.U i) ⊗[k] Γ(X, D.U j)).toRingHom) :=
      pullbackSpecIso_inv_snd k Γ(X, D.U i) Γ(X, D.U j)
    rw [← hsnd_iso, ← Category.assoc]
    simp only [hMap, pbIso, Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc]
    have h1 : (pullback.congrHom hUi_f hUj_f).hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
      simp only [pullback.congrHom, asIso_hom, pullback.map, Category.comp_id,
        pullback.lift_snd]
    have h2 : pullback.mapDesc (D.hU i).fromSpec (D.hU j).fromSpec f ≫ pullback.snd _ _ =
        pullback.snd _ _ := pullback.lift_snd _ _ _
    rw [h1, h2, ← Category.assoc, Category.assoc hInf.isoSpec.inv, pullback.lift_snd,
      IsAffineOpen.isoSpec_hom,
      ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map (D.U i ⊓ D.U j) (D.U j) inf_le_right,
      ← Category.assoc, IsAffineOpen.isoSpec_inv_toSpecΓ, Category.id_comp]
  have hφ_left : ∀ a : Γ(X, D.U i), φ (a ⊗ₜ[k] 1) = X.presheaf.map (homOfLE inf_le_left).op a := by
    intro a
    have h1 := congr_arg Scheme.Hom.appTop hfst
    have h2 : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
          Γ(X, D.U i) →+* Γ(X, D.U i) ⊗[k] Γ(X, D.U j)) ≫ φ =
        X.presheaf.map (homOfLE inf_le_left).op := by
      dsimp only [φ]
      rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
        ← Category.assoc (Spec.map _).appTop, ← Scheme.Hom.comp_appTop, h1,
        ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    exact ConcreteCategory.congr_hom h2 a
  have hφ_right : ∀ b : Γ(X, D.U j), φ (1 ⊗ₜ[k] b) = X.presheaf.map (homOfLE inf_le_right).op b := by
    intro b
    have h1 := congr_arg Scheme.Hom.appTop hsnd
    have h2 : CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
          Γ(X, D.U j) →+* Γ(X, D.U i) ⊗[k] Γ(X, D.U j)) ≫ φ =
        X.presheaf.map (homOfLE inf_le_right).op := by
      dsimp only [φ]
      rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
        ← Category.assoc (Spec.map _).appTop, ← Scheme.Hom.comp_appTop, h1,
        ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    exact ConcreteCategory.congr_hom h2 b
  have hφ_eq : φ.hom = PD.mulRes i j := by
    apply RingHom.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [show a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : Γ(X, D.U j))) * ((1 : Γ(X, D.U i)) ⊗ₜ[k] b) by
        simp [Algebra.TensorProduct.tmul_mul_tmul]]
      rw [map_mul, map_mul, PD.mulRes_tmul, PD.mulRes_tmul, map_one, map_one, mul_one, one_mul]
      change φ (a ⊗ₜ[k] 1) * φ (1 ⊗ₜ[k] b) = _
      rw [hφ_left a, hφ_right b]
    | add t1 t2 h1 h2 => simp only [map_add, h1, h2]
  rw [← hφ_eq]
  have hsurj_app := Scheme.Hom.app_surjective hMap ⊤ (isAffineOpen_top _)
  exact ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).2.comp hsurj_app).comp
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).2

/-- On any Segre chart `D₊(w_α)` with `α i = 0` and `α j = 0`, `q_i` and `q_j` both factor through
a single morphism `f_inf : Spec (S_Z)_{(w_α)} ⟶ (U i ⊓ U j).toScheme`. -/
lemma exists_chart_factor_inf (i j : Fin D.r) (α : SegreIdx D) (hαi : α i = 0) (hαj : α j = 0) :
    letI := PD.toBundleData.gradedAlgebra_Z
    ∃ h_inf : Spec (.of (HomogeneousLocalization.Away PD.toBundleData.𝒜_Z
        (PD.toBundleData.mkSZ (MvPolynomial.X α)))) ⟶ (D.U i ⊓ D.U j).toScheme,
      h_inf ≫ X.homOfLE inf_le_left = PD.toBundleData.fZ i ⟨α, hαi⟩ ≫ PD.q i ∧
      h_inf ≫ X.homOfLE inf_le_right = PD.toBundleData.fZ j ⟨α, hαj⟩ ≫ PD.q j := by
  let : GradedAlgebra PD.toBundleData.𝒜_Z := PD.toBundleData.gradedAlgebra_Z
  let : Algebra k Γ(X, D.U i) := ((D.ψ i).comp MvPolynomial.C).toAlgebra
  let : Algebra k Γ(X, D.U j) := ((D.ψ j).comp MvPolynomial.C).toAlgebra
  let R := HomogeneousLocalization.Away PD.toBundleData.𝒜_Z (PD.toBundleData.mkSZ (MvPolynomial.X α))
  let kR : k →+* R :=
    (PD.qRingHom_chart i ⟨α, hαi⟩).comp ((D.ψ i).comp MvPolynomial.C)
  letI : Algebra k R := kR.toAlgebra
  have hq_k : ∀ c : k, PD.qRingHom_chart j ⟨α, hαj⟩ (D.ψ j (MvPolynomial.C c)) = kR c := by
    intro c
    apply PD.evalAwayBD_injective α
    funext p
    dsimp only
    by_cases hij : PD.ξ p ∈ D.U i ∧ PD.ξ p ∈ D.U j
    · rw [PD.evalAwayPieceBD_qRingHom_chart j ⟨α, hαj⟩ p hij.2,
        show kR c = PD.qRingHom_chart i ⟨α, hαi⟩ (D.ψ i (MvPolynomial.C c)) from rfl,
        PD.evalAwayPieceBD_qRingHom_chart i ⟨α, hαi⟩ p hij.1, PD.ρ_k p j hij.2 c,
        PD.ρ_k p i hij.1 c]
    · have h0 : PD.θ p (MvPolynomial.X α) = 0 := by
        by_cases hi : PD.ξ p ∈ D.U i
        · exact PD.θ_X_eq_zero_of_notMem p (fun hj => hij ⟨hi, hj⟩) hαj
        · exact PD.θ_X_eq_zero_of_notMem p hi hαi
      have : Subsingleton (Localization.Away (PD.θ p (MvPolynomial.X α))) := by
        rw [h0]; exact IsLocalization.subsingleton (M := Submonoid.powers (0 : PD.G p)) ⟨1, pow_one 0⟩
      exact Subsingleton.elim _ _
  let qI_alg : Γ(X, D.U i) →ₐ[k] R :=
    { toRingHom := PD.qRingHom_chart i ⟨α, hαi⟩, commutes' := fun _ => rfl }
  let qJ_alg : Γ(X, D.U j) →ₐ[k] R :=
    { toRingHom := PD.qRingHom_chart j ⟨α, hαj⟩, commutes' := hq_k }
  let φ : (Γ(X, D.U i) ⊗[k] Γ(X, D.U j)) →+* R :=
    (Algebra.TensorProduct.lift qI_alg qJ_alg (fun _ _ => Commute.all _ _)).toRingHom
  -- Show `ker (mulRes i j) ≤ ker φ` via Master Injectivity!
  have hker : RingHom.ker (PD.mulRes i j) ≤ RingHom.ker φ := by
    intro t ht
    rw [RingHom.mem_ker] at ht ⊢
    apply PD.evalAwayBD_injective α
    funext p
    dsimp only
    rw [map_zero]
    by_cases hij : PD.ξ p ∈ D.U i ∧ PD.ξ p ∈ D.U j
    · let toGp : Γ(X, D.U i ⊓ D.U j) →+* PD.G p :=
        (PD.locToG p).comp
          (X.presheaf.map (homOfLE (le_inf (PD.ha_le p.1 p.2 i hij.1) (PD.ha_le p.1 p.2 j hij.2))).op).hom
      have hfac : (PD.evalAwayPieceBD α p).comp φ =
          ((algebraMap (PD.G p) (Localization.Away (PD.θ p (MvPolynomial.X α)))).comp toGp).comp
            (PD.mulRes i j) := by
        apply RingHom.ext
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          simp only [RingHom.comp_apply, PD.mulRes_tmul, map_mul]
          have hφt : φ (a ⊗ₜ[k] b) = PD.qRingHom_chart i ⟨α, hαi⟩ a * PD.qRingHom_chart j ⟨α, hαj⟩ b := rfl
          rw [hφt, map_mul, PD.evalAwayPieceBD_qRingHom_chart i ⟨α, hαi⟩ p hij.1 a,
            PD.evalAwayPieceBD_qRingHom_chart j ⟨α, hαj⟩ p hij.2 b]
          have hri : toGp (X.presheaf.map (homOfLE inf_le_left).op a) = PD.ρ p i hij.1 a := by
            simp only [toGp, ρ, RingHom.comp_apply]
            congr 1
            rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]; rfl
          have hrj : toGp (X.presheaf.map (homOfLE inf_le_right).op b) = PD.ρ p j hij.2 b := by
            simp only [toGp, ρ, RingHom.comp_apply]
            congr 1
            rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]; rfl
          rw [hri, hrj]
        | add z1 z2 h1 h2 => simp only [map_add, h1, h2]
      have hres := RingHom.congr_fun hfac t
      simpa [ht] using hres
    · have h0 : PD.θ p (MvPolynomial.X α) = 0 := by
        by_cases hi : PD.ξ p ∈ D.U i
        · exact PD.θ_X_eq_zero_of_notMem p (fun hj => hij ⟨hi, hj⟩) hαj
        · exact PD.θ_X_eq_zero_of_notMem p hi hαi
      have : Subsingleton (Localization.Away (PD.θ p (MvPolynomial.X α))) := by
        rw [h0]; exact IsLocalization.subsingleton (M := Submonoid.powers (0 : PD.G p)) ⟨1, pow_one 0⟩
      exact Subsingleton.elim _ _
  -- Descend `φ` along surjective `mulRes i j`
  let hsurj := PD.mulRes_surjective i j
  let ψInf : Γ(X, D.U i ⊓ D.U j) →+* R :=
    (Ideal.Quotient.lift (RingHom.ker (PD.mulRes i j)) φ hker).comp
      (RingEquiv.ofBijective _ (RingHom.quotientKerEquivOfSurjective hsurj).bijective).symm.toRingHom
  have hψInf_comp : ∀ t, ψInf (PD.mulRes i j t) = φ t := by
    intro t
    unfold ψInf
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    have hsymm : (RingEquiv.ofBijective _ (RingHom.quotientKerEquivOfSurjective hsurj).bijective).symm
        (PD.mulRes i j t) = Ideal.Quotient.mk (RingHom.ker (PD.mulRes i j)) t := by
      apply (RingEquiv.ofBijective _ (RingHom.quotientKerEquivOfSurjective hsurj).bijective).injective
      rw [RingEquiv.apply_symm_apply]
      rfl
    rw [hsymm]
    rfl
  have hψInf_left : ψInf.comp (X.presheaf.map (homOfLE inf_le_left).op).hom =
      PD.qRingHom_chart i ⟨α, hαi⟩ := by
    apply RingHom.ext; intro a
    have := hψInf_comp (a ⊗ₜ[k] 1)
    rw [PD.mulRes_tmul, map_one, mul_one] at this
    simpa [φ, qI_alg, qJ_alg] using this
  have hψInf_right : ψInf.comp (X.presheaf.map (homOfLE inf_le_right).op).hom =
      PD.qRingHom_chart j ⟨α, hαj⟩ := by
    apply RingHom.ext; intro b
    have := hψInf_comp (1 ⊗ₜ[k] b)
    rw [PD.mulRes_tmul, map_one, one_mul] at this
    simpa [φ, qI_alg, qJ_alg] using this
  let hInf := PD.isAffineOpen_U_inf i j
  refine ⟨Spec.map (CommRingCat.ofHom ψInf) ≫ hInf.isoSpec.inv, ?_, ?_⟩
  · rw [← cancel_mono (D.hU i).isoSpec.hom, Category.assoc, Category.assoc, Category.assoc,
      PD.fZ_comp_q_comp_isoSpec i ⟨α, hαi⟩]
    rw [IsAffineOpen.isoSpec_hom, ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map (D.U i ⊓ D.U j) (D.U i) inf_le_left,
      ← Category.assoc hInf.isoSpec.inv, IsAffineOpen.isoSpec_inv_toSpecΓ, Category.id_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext hψInf_left
  · rw [← cancel_mono (D.hU j).isoSpec.hom, Category.assoc, Category.assoc, Category.assoc,
      PD.fZ_comp_q_comp_isoSpec j ⟨α, hαj⟩]
    rw [IsAffineOpen.isoSpec_hom, ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map (D.U i ⊓ D.U j) (D.U j) inf_le_right,
      ← Category.assoc hInf.isoSpec.inv, IsAffineOpen.isoSpec_inv_toSpecΓ, Category.id_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext hψInf_right

/-- **Overlap Preimage Identity**: `q_j⁻¹(U_i ∩ U_j) = Z_i ∩ Z_j` inside `Z_j`! -/
lemma q_preimage_U_inf (i j : Fin D.r) :
    PD.q j ⁻¹ᵁ ((D.U j).ι ⁻¹ᵁ D.U i) =
      (PD.toBundleData.Z_open j).ι ⁻¹ᵁ PD.toBundleData.Z_open i := by
  classical
  let : GradedAlgebra PD.toBundleData.𝒜_Z := PD.toBundleData.gradedAlgebra_Z
  apply TopologicalSpace.Opens.ext
  ext z
  constructor
  · -- Direction `q_j(z) ∈ U_i ⇒ z ∈ Z_i`
    intro hz
    -- Pick a chart `fZ j β` containing `z`
    obtain ⟨β, hβ⟩ := TopologicalSpace.Opens.mem_iSup.mp z.2
    have h1 : z.1 ∈ (Proj.awayι PD.toBundleData.𝒜_Z
        (PD.toBundleData.mkSZ (MvPolynomial.X β.1))
        (PD.toBundleData.mkSZ_X_mem β.1) Nat.one_pos).opensRange := by
      rw [Proj.opensRange_awayι]; exact hβ
    obtain ⟨x, hx⟩ := h1
    have hfz : PD.toBundleData.fZ j β x = z := by
      apply Subtype.ext
      change (PD.toBundleData.fZ j β ≫ (PD.toBundleData.Z_open j).ι) x = z.1
      rw [PD.toBundleData.fZ_ι j β]; exact hx
    by_cases hβi : β.1 i = 0
    · change z.1 ∈ PD.toBundleData.Z_open i
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨β.1, hβi⟩, hβ⟩
    · -- `β.1 i = m.succ` for some `m : Fin (D.n i)`
      have hm_lt : (β.1 i).1 - 1 < D.n i := by
        have hlt : (β.1 i).1 < D.n i + 1 := (β.1 i).2
        have hne : (β.1 i).1 ≠ 0 := fun h0 => hβi (Fin.ext h0)
        omega
      let m : Fin (D.n i) := ⟨(β.1 i).1 - 1, hm_lt⟩
      have hβi_eq : β.1 i = m.succ := by
        apply Fin.ext
        have hne : (β.1 i).1 ≠ 0 := fun h0 => hβi (Fin.ext h0)
        simp [m]; omega
      let β0 : SegreIdx D := Function.update β.1 i 0
      -- Find `s ∈ Γ(X, U j)` with `(D.U j).ι (PD.q j z) ∈ X.basicOpen s ≤ D.U i`
      obtain ⟨s, hs_le, hs_mem⟩ := (D.hU j).exists_basicOpen_le (V := D.U i)
        ⟨(D.U j).ι (PD.q j z), hz⟩ (PD.q j z).2
      -- `a_im := D.ψ i (X m) : Γ(X, U i)`
      let a_im : Γ(X, D.U i) := D.ψ i (MvPolynomial.X m)
      -- Restrict `a_im` to `X.basicOpen s ≤ D.U i` and express as `h / s^N0` in `Γ(X, U j)_{s}`
      have hbasic_le_j : X.basicOpen s ≤ D.U j := X.basicOpen_le s
      let : IsLocalization.Away s Γ(X, X.basicOpen s) := (D.hU j).isLocalization_basicOpen s
      let a_loc : Γ(X, X.basicOpen s) := X.presheaf.map (homOfLE hs_le).op a_im
      obtain ⟨⟨h, ⟨_, N0, rfl⟩⟩, hh⟩ := IsLocalization.surj (Submonoid.powers s) a_loc
      -- Now lift the relation `s^N0 * a_im = h` from `X.basicOpen s` to `Γ(X, D.U i ⊓ D.U j)`!
      let hInf := PD.isAffineOpen_U_inf i j
      let s_inf : Γ(X, D.U i ⊓ D.U j) := X.presheaf.map (homOfLE inf_le_right).op s
      have hbasic_eq : X.basicOpen s_inf = X.basicOpen s := by
        apply TopologicalSpace.Opens.ext
        ext y
        constructor
        · intro hy
          have hsub := X.basicOpen_le s_inf hy
          have hgerm := (Scheme.mem_basicOpen X s_inf y hsub).mp hy
          rw [TopCat.Presheaf.germ_res_apply] at hgerm
          exact (Scheme.mem_basicOpen X s y hsub.2).mpr hgerm
        · intro hy
          have hsub : y ∈ D.U i ⊓ D.U j := ⟨hs_le hy, hbasic_le_j hy⟩
          have hgerm := (Scheme.mem_basicOpen X s y (hbasic_le_j hy)).mp hy
          refine (Scheme.mem_basicOpen X s_inf y hsub).mpr ?_
          rwa [TopCat.Presheaf.germ_res_apply]
      let : IsLocalization.Away s_inf Γ(X, X.basicOpen s_inf) := hInf.isLocalization_basicOpen s_inf
      let diff_inf : Γ(X, D.U i ⊓ D.U j) :=
        s_inf ^ N0 * X.presheaf.map (homOfLE inf_le_left).op a_im -
          X.presheaf.map (homOfLE inf_le_right).op h
      have hdiff_zero : algebraMap Γ(X, D.U i ⊓ D.U j) Γ(X, X.basicOpen s_inf) diff_inf = 0 := by
        have hres_eq : X.presheaf.map (homOfLE (le_inf hs_le hbasic_le_j)).op diff_inf = 0 := by
          simp only [diff_inf, s_inf, map_sub, map_mul, map_pow]
          have hcompL : ∀ x : Γ(X, D.U i),
              X.presheaf.map (homOfLE (le_inf hs_le hbasic_le_j)).op
                (X.presheaf.map (homOfLE inf_le_left).op x) =
              X.presheaf.map (homOfLE hs_le).op x := fun x => by
            rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]; rfl
          have hcompR : ∀ x : Γ(X, D.U j),
              X.presheaf.map (homOfLE (le_inf hs_le hbasic_le_j)).op
                (X.presheaf.map (homOfLE inf_le_right).op x) =
              X.presheaf.map (homOfLE hbasic_le_j).op x := fun x => by
            rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]; rfl
          rw [hcompL, hcompR, hcompR]
          have hh' : X.presheaf.map (homOfLE hbasic_le_j).op s ^ N0 * a_loc =
              X.presheaf.map (homOfLE hbasic_le_j).op h := by
            change a_loc * (X.presheaf.map (homOfLE hbasic_le_j).op).hom (s ^ N0) =
              (X.presheaf.map (homOfLE hbasic_le_j).op).hom h at hh
            rw [map_pow, mul_comm] at hh
            exact hh
          rw [sub_eq_zero]
          exact hh'
        have hcon := congr_arg (X.presheaf.map (eqToHom hbasic_eq).op) hres_eq
        rw [map_zero] at hcon
        change X.presheaf.map (homOfLE (X.basicOpen_le s_inf)).op diff_inf = 0
        rw [← hcon, ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
        rfl
      obtain ⟨⟨_, N2, rfl⟩, hN2⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers s_inf)
        Γ(X, X.basicOpen s_inf) diff_inf).mp hdiff_zero
      -- Also kill `ρ p j hj s` on all pieces `p` with `ξ p ∈ U j \ U i`
      have hnilp : ∀ p : PD.Piece, ∃ n : ℕ, ∀ (hj : PD.ξ p ∈ D.U j), PD.ξ p ∉ D.U i →
          (PD.ρ p j hj s) ^ n = 0 := by
        intro p
        by_cases hji : PD.ξ p ∈ D.U j ∧ PD.ξ p ∉ D.U i
        · obtain ⟨n, hn⟩ := PD.isNilpotent_ρ_of_notMem p hji.1 hji.2 hs_le
          exact ⟨n, fun _ _ => hn⟩
        · exact ⟨0, fun hj hi => False.elim (hji ⟨hj, hi⟩)⟩
      choose n_fn hn_fn using hnilp
      let N1 : ℕ := Finset.univ.sup n_fn
      let N : ℕ := N1 + N2 + N0
      let h' : Γ(X, D.U j) := s ^ (N1 + N2) * h
      -- Prove the chart identity `(qRingHom_chart j β s)^N = (qRingHom_chart j β h') * (w_{β0} / w_β)`
      let wFrac : HomogeneousLocalization.Away PD.toBundleData.𝒜_Z
          (PD.toBundleData.mkSZ (MvPolynomial.X β.1)) :=
        HomogeneousLocalization.Away.mk PD.toBundleData.𝒜_Z (PD.toBundleData.mkSZ_X_mem β.1) 1
          (PD.toBundleData.mkSZ (MvPolynomial.X β0))
          (by simpa using PD.toBundleData.mkSZ_X_mem β0)
      have hid : (PD.qRingHom_chart j β s) ^ N = PD.qRingHom_chart j β h' * wFrac := by
        apply PD.evalAwayBD_injective β.1
        funext p
        dsimp only
        rw [map_pow, map_mul]
        by_cases hj : PD.ξ p ∈ D.U j
        · rw [PD.evalAwayPieceBD_qRingHom_chart j β p hj s,
            PD.evalAwayPieceBD_qRingHom_chart j β p hj h',
            PD.evalAwayPieceBD_mk β.1 p]
          by_cases hi : PD.ξ p ∈ D.U i
          · -- Case C: `ξ p ∈ U i ∩ U j`
            have hrel_inf : s_inf ^ (N2 + N0) * X.presheaf.map (homOfLE inf_le_left).op a_im =
                s_inf ^ N2 * X.presheaf.map (homOfLE inf_le_right).op h := by
              have h0 : s_inf ^ N2 * diff_inf = 0 := hN2
              dsimp only [diff_inf] at h0
              rw [mul_sub, ← mul_assoc, ← pow_add, sub_eq_zero] at h0
              exact h0
            let toGp : Γ(X, D.U i ⊓ D.U j) →+* PD.G p :=
              (PD.locToG p).comp
                (X.presheaf.map (homOfLE (le_inf (PD.ha_le p.1 p.2 i hi) (PD.ha_le p.1 p.2 j hj))).op).hom
            have hrel_G : (PD.ρ p j hj s) ^ (N2 + N0) * PD.ρ p i hi a_im =
                (PD.ρ p j hj s) ^ N2 * PD.ρ p j hj h := by
              have happ := congr_arg toGp hrel_inf
              simp only [map_mul, map_pow] at happ
              have hri : toGp (X.presheaf.map (homOfLE inf_le_left).op a_im) = PD.ρ p i hi a_im := by
                simp only [toGp, ρ, RingHom.comp_apply]
                congr 1
                rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]; rfl
              have hrj : ∀ u : Γ(X, D.U j),
                  toGp (X.presheaf.map (homOfLE inf_le_right).op u) = PD.ρ p j hj u := fun u => by
                simp only [toGp, ρ, RingHom.comp_apply]
                congr 1
                rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]; rfl
              dsimp only [s_inf] at happ
              rwa [hrj s, hri, hrj h] at happ
            have hrel_N : (PD.ρ p j hj s) ^ N * PD.ρ p i hi a_im = PD.ρ p j hj h' := by
              simp only [N, h', map_mul, map_pow, pow_add, mul_assoc]
              rw [← mul_assoc ((PD.ρ p j hj s) ^ N2), ← pow_add, hrel_G]
            have hθ_rel : PD.θ p (MvPolynomial.X (β.1 : SegreIdx D)) =
                PD.ρ p i hi a_im * PD.θ p (MvPolynomial.X β0) := by
              rw [PD.θ_X p (β.1 : SegreIdx D), PD.θ_X p β0,
                ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
                ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
              rw [show (β.1 : SegreIdx D) i = m.succ from hβi_eq, PD.zCoord_succ_of_mem p hi m,
                show β0 i = 0 from Function.update_self _ _ _,
                PD.zCoord_zero_of_mem p hi, one_mul]
              congr 1
              refine Finset.prod_congr rfl fun l hl => ?_
              rw [show β0 l = (β.1 : SegreIdx D) l from
                Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _]
            rw [← map_pow, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
              Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            refine ⟨1, ?_⟩
            simp only [OneMemClass.coe_one, one_mul, pow_one]
            change PD.θ p (MvPolynomial.X (β.1 : SegreIdx D)) * (PD.ρ p j hj s) ^ N =
              PD.ρ p j hj h' * PD.θ p (MvPolynomial.X β0)
            rw [hθ_rel, ← hrel_N]; ring
          · -- Case B: `ξ p ∈ U j` and `ξ p ∉ U i`
            have hle : n_fn p ≤ N1 := Finset.le_sup (f := n_fn) (Finset.mem_univ p)
            have hsN1 : (PD.ρ p j hj s) ^ N1 = 0 := by
              rw [← Nat.add_sub_of_le hle, pow_add, hn_fn p hj hi, zero_mul]
            have hLHS : (PD.ρ p j hj s) ^ N = 0 := by
              simp only [N, pow_add, hsN1, zero_mul]
            have hRHS : PD.ρ p j hj h' = 0 := by
              simp only [h', map_mul, map_pow, pow_add, hsN1, zero_mul]
            rw [← map_pow, hLHS, hRHS, map_zero]
            exact (zero_mul _).symm
        · -- Case A: `ξ p ∉ U j`
          have h0 : PD.θ p (MvPolynomial.X β.1) = 0 := PD.θ_X_eq_zero_of_notMem p hj β.2
          have : Subsingleton (Localization.Away (PD.θ p (MvPolynomial.X β.1))) := by
            rw [h0]; exact IsLocalization.subsingleton (M := Submonoid.powers (0 : PD.G p)) ⟨1, pow_one 0⟩
          exact Subsingleton.elim _ _
      -- Evaluate `hid` at `x : PrimeSpectrum (Away 𝒜_Z (X β))`: since `s(q_j z) ≠ 0`, `wFrac ∉ x.asIdeal`!
      have hs_notMem : PD.qRingHom_chart j β s ∉ x.asIdeal := by
        have hx_pre : x ∈ (PD.toBundleData.fZ j β ≫ PD.q j ≫ (D.hU j).isoSpec.hom) ⁻¹ᵁ
            PrimeSpectrum.basicOpen s := by
          change (D.hU j).isoSpec.hom (PD.q j (PD.toBundleData.fZ j β x)) ∈ PrimeSpectrum.basicOpen s
          rw [hfz]
          have hfrom : (D.hU j).fromSpec ((D.hU j).isoSpec.hom (PD.q j z)) = (D.U j).ι (PD.q j z) := by
            change ((D.hU j).isoSpec.hom ≫ (D.hU j).fromSpec) (PD.q j z) = _
            rw [IsAffineOpen.isoSpec_hom_fromSpec]
          have hpre_s := (D.hU j).fromSpec_preimage_basicOpen s
          have : (D.hU j).isoSpec.hom (PD.q j z) ∈ (D.hU j).fromSpec ⁻¹ᵁ X.basicOpen s := by
            change (D.hU j).fromSpec _ ∈ X.basicOpen s
            rwa [hfrom]
          rwa [hpre_s] at this
        rw [PD.fZ_comp_q_comp_isoSpec j β] at hx_pre
        exact hx_pre
      have hwFrac_notMem : wFrac ∉ x.asIdeal := by
        intro hw
        have hpow_mem : (PD.qRingHom_chart j β s) ^ N ∈ x.asIdeal := by
          rw [hid]
          exact x.asIdeal.mul_mem_left _ hw
        exact hs_notMem (x.isPrime.mem_of_pow_mem N hpow_mem)
      -- Therefore `z.1 ∈ Proj.basicOpen 𝒜_Z (X β0) ≤ Z_open i`!
      have hz_β0 : z.1 ∈ Proj.basicOpen PD.toBundleData.𝒜_Z (PD.toBundleData.mkSZ (MvPolynomial.X β0)) := by
        have hpre := Proj.awayι_preimage_basicOpen (𝒜 := PD.toBundleData.𝒜_Z)
          (PD.toBundleData.mkSZ_X_mem β.1) Nat.one_pos
          (PD.toBundleData.mkSZ_X_mem β0) Nat.one_pos
        rw [← hfz]
        change (PD.toBundleData.fZ j β ≫ (PD.toBundleData.Z_open j).ι) x ∈ _
        rw [PD.toBundleData.fZ_ι j β]
        change x ∈ Proj.awayι PD.toBundleData.𝒜_Z (PD.toBundleData.mkSZ (MvPolynomial.X β.1))
          (PD.toBundleData.mkSZ_X_mem β.1) Nat.one_pos ⁻¹ᵁ
            Proj.basicOpen PD.toBundleData.𝒜_Z (PD.toBundleData.mkSZ (MvPolynomial.X β0))
        rw [hpre]
        have heq_elem : HomogeneousLocalization.Away.isLocalizationElem
            (PD.toBundleData.mkSZ_X_mem β.1) (PD.toBundleData.mkSZ_X_mem β0) = wFrac := by
          apply HomogeneousLocalization.val_injective
          simp [HomogeneousLocalization.Away.isLocalizationElem, wFrac,
            HomogeneousLocalization.Away.val_mk]
        rw [heq_elem]
        exact hwFrac_notMem
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨β0, Function.update_self _ _ _⟩, hz_β0⟩
  · -- Direction `z ∈ Z_i ⇒ q_j(z) ∈ U_i`
    intro hz
    -- `z.1 ∈ Z_open i ∩ Z_open j`
    obtain ⟨βi, hβi⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
    obtain ⟨βj, hβj⟩ := TopologicalSpace.Opens.mem_iSup.mp z.2
    -- In `Proj 𝒜_Z`, `basicOpen (w_{βi}) ⊓ basicOpen (w_{βj})` is covered by `basicOpen (w_α)` with `α i = 0, α j = 0`!
    -- Wait: directly use the Segre swap! `w_{βi} * w_{βj} = w_{update βj i 0} * w_{update βi i (βj i)}`!
    let α : PD.toBundleData.Idx := Function.update βj.1 i 0
    let γ : PD.toBundleData.Idx := Function.update βi.1 i (βj.1 i)
    have hαi : α i = 0 := Function.update_self _ _ _
    have hαj : α j = 0 := by
      by_cases hij : j = i
      · subst hij; exact hαi
      · rw [show α j = βj.1 j from Function.update_of_ne hij _ _, βj.2]
    have hswap : PD.toBundleData.mkSZ (MvPolynomial.X βi.1) *
        PD.toBundleData.mkSZ (MvPolynomial.X βj.1) =
        PD.toBundleData.mkSZ (MvPolynomial.X γ) *
        PD.toBundleData.mkSZ (MvPolynomial.X α) := by
      rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have hmem := PD.toBundleData.hIW (Ideal.subset_span ⟨βi.1, βj.1, i, rfl⟩)
      have hup1 : Function.update βi.1 i (βj.1 i) = γ := rfl
      have hup2 : Function.update βj.1 i (βi.1 i) = α := by rw [βi.2]
      rwa [hup1, hup2] at hmem
    have hz_α : z.1 ∈ Proj.basicOpen PD.toBundleData.𝒜_Z (PD.toBundleData.mkSZ (MvPolynomial.X α)) := by
      have hmul : z.1 ∈ Proj.basicOpen PD.toBundleData.𝒜_Z
          (PD.toBundleData.mkSZ (MvPolynomial.X βi.1) * PD.toBundleData.mkSZ (MvPolynomial.X βj.1)) := by
        change z.1 ∈ ProjectiveSpectrum.basicOpen PD.toBundleData.𝒜_Z _
        rw [ProjectiveSpectrum.basicOpen_mul]
        exact ⟨hβi, hβj⟩
      change z.1 ∈ ProjectiveSpectrum.basicOpen PD.toBundleData.𝒜_Z _ at hmul ⊢
      rw [hswap, ProjectiveSpectrum.basicOpen_mul] at hmul
      exact hmul.2
    have h1 : z.1 ∈ (Proj.awayι PD.toBundleData.𝒜_Z (PD.toBundleData.mkSZ (MvPolynomial.X α))
        (PD.toBundleData.mkSZ_X_mem α) Nat.one_pos).opensRange := by
      rw [Proj.opensRange_awayι]; exact hz_α
    obtain ⟨x, hx⟩ := h1
    have hfz : PD.toBundleData.fZ j ⟨α, hαj⟩ x = z := by
      apply Subtype.ext
      change (PD.toBundleData.fZ j ⟨α, hαj⟩ ≫ (PD.toBundleData.Z_open j).ι) x = z.1
      rw [PD.toBundleData.fZ_ι j ⟨α, hαj⟩]; exact hx
    obtain ⟨h_inf, _, hright⟩ := PD.exists_chart_factor_inf i j α hαi hαj
    rw [← hfz]
    change (D.U j).ι ((PD.toBundleData.fZ j ⟨α, hαj⟩ ≫ PD.q j) x) ∈ D.U i
    rw [← hright]
    change ((h_inf ≫ X.homOfLE inf_le_right) ≫ (D.U j).ι) x ∈ D.U i
    rw [Category.assoc, Scheme.homOfLE_ι]
    exact (h_inf x).2.1

/-- **Overlap Agreement**: `q_i` and `q_j` agree as morphisms to `X` on `Z_open i ⊓ Z_open j`! -/
lemma q_agree_on_inf (i j : Fin D.r) :
    PD.toBundleData.Zbar.homOfLE (inf_le_left : PD.toBundleData.Z_open i ⊓ PD.toBundleData.Z_open j ≤ _) ≫
        PD.q i ≫ (D.U i).ι =
      PD.toBundleData.Zbar.homOfLE (inf_le_right : PD.toBundleData.Z_open i ⊓ PD.toBundleData.Z_open j ≤ _) ≫
        PD.q j ≫ (D.U j).ι := by
  let : GradedAlgebra PD.toBundleData.𝒜_Z := PD.toBundleData.gradedAlgebra_Z
  -- Cover `Z_open i ⊓ Z_open j` by `D₊(w_α)` with `α i = 0 ∧ α j = 0`
  let IdxIJ := { α : SegreIdx D // α i = 0 ∧ α j = 0 }
  let fIJ : ∀ α : IdxIJ,
      Spec (.of (HomogeneousLocalization.Away PD.toBundleData.𝒜_Z
        (PD.toBundleData.mkSZ (MvPolynomial.X α.1)))) ⟶
        (PD.toBundleData.Z_open i ⊓ PD.toBundleData.Z_open j).toScheme := fun α =>
    IsOpenImmersion.lift (PD.toBundleData.Z_open i ⊓ PD.toBundleData.Z_open j).ι
      (Proj.awayι PD.toBundleData.𝒜_Z (PD.toBundleData.mkSZ (MvPolynomial.X α.1))
        (PD.toBundleData.mkSZ_X_mem α.1) Nat.one_pos)
      (by
        rw [Scheme.Opens.range_ι]
        change (Proj.awayι _ _ _ _).opensRange.1 ⊆ _
        rw [Proj.opensRange_awayι]
        intro y hy
        exact ⟨TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨α.1, α.2.1⟩, hy⟩,
          TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨α.1, α.2.2⟩, hy⟩⟩)
  let covIJ : (PD.toBundleData.Z_open i ⊓ PD.toBundleData.Z_open j).toScheme.OpenCover :=
    { I₀ := ULift.{u} IdxIJ
      X := fun α => Spec (.of (HomogeneousLocalization.Away PD.toBundleData.𝒜_Z
        (PD.toBundleData.mkSZ (MvPolynomial.X α.down.1))))
      f := fun α => fIJ α.down
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun z => ?_, fun α => by dsimp [fIJ]; infer_instance⟩
        obtain ⟨βi, hβi⟩ := TopologicalSpace.Opens.mem_iSup.mp z.2.1
        obtain ⟨βj, hβj⟩ := TopologicalSpace.Opens.mem_iSup.mp z.2.2
        let α : PD.toBundleData.Idx := Function.update βj.1 i 0
        let γ : PD.toBundleData.Idx := Function.update βi.1 i (βj.1 i)
        have hαi : α i = 0 := Function.update_self _ _ _
        have hαj : α j = 0 := by
          by_cases hij : j = i
          · subst hij; exact hαi
          · rw [show α j = βj.1 j from Function.update_of_ne hij _ _, βj.2]
        have hswap : PD.toBundleData.mkSZ (MvPolynomial.X βi.1) *
            PD.toBundleData.mkSZ (MvPolynomial.X βj.1) =
            PD.toBundleData.mkSZ (MvPolynomial.X γ) *
            PD.toBundleData.mkSZ (MvPolynomial.X α) := by
          rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
          apply Ideal.Quotient.eq_zero_iff_mem.mpr
          have hmem := PD.toBundleData.hIW (Ideal.subset_span ⟨βi.1, βj.1, i, rfl⟩)
          have hup1 : Function.update βi.1 i (βj.1 i) = γ := rfl
          have hup2 : Function.update βj.1 i (βi.1 i) = α := by rw [βi.2]
          rwa [hup1, hup2] at hmem
        have hz_α : z.1 ∈ Proj.basicOpen PD.toBundleData.𝒜_Z (PD.toBundleData.mkSZ (MvPolynomial.X α)) := by
          have hmul : z.1 ∈ Proj.basicOpen PD.toBundleData.𝒜_Z
              (PD.toBundleData.mkSZ (MvPolynomial.X βi.1) * PD.toBundleData.mkSZ (MvPolynomial.X βj.1)) := by
            change z.1 ∈ ProjectiveSpectrum.basicOpen PD.toBundleData.𝒜_Z _
            rw [ProjectiveSpectrum.basicOpen_mul]; exact ⟨hβi, hβj⟩
          change z.1 ∈ ProjectiveSpectrum.basicOpen PD.toBundleData.𝒜_Z _ at hmul ⊢
          rw [hswap, ProjectiveSpectrum.basicOpen_mul] at hmul
          exact hmul.2
        have h1 : z.1 ∈ (Proj.awayι PD.toBundleData.𝒜_Z (PD.toBundleData.mkSZ (MvPolynomial.X α))
            (PD.toBundleData.mkSZ_X_mem α) Nat.one_pos).opensRange := by
          rw [Proj.opensRange_awayι]; exact hz_α
        obtain ⟨x, hx⟩ := h1
        refine ⟨⟨⟨α, hαi, hαj⟩⟩, x, Subtype.ext ?_⟩
        change (fIJ ⟨α, hαi, hαj⟩ ≫ (PD.toBundleData.Z_open i ⊓ PD.toBundleData.Z_open j).ι) x = z.1
        rw [IsOpenImmersion.lift_fac]
        exact hx }
  apply covIJ.hom_ext
  rintro ⟨⟨α, hαi, hαj⟩⟩
  obtain ⟨h_inf, hleft, hright⟩ := PD.exists_chart_factor_inf i j α hαi hαj
  have hfL : fIJ ⟨α, hαi, hαj⟩ ≫ PD.toBundleData.Zbar.homOfLE inf_le_left =
      PD.toBundleData.fZ i ⟨α, hαi⟩ := by
    haveI : Mono (PD.toBundleData.Z_open i).ι := inferInstance
    rw [← cancel_mono (PD.toBundleData.Z_open i).ι, Category.assoc, Scheme.homOfLE_ι,
      PD.toBundleData.fZ_ι i ⟨α, hαi⟩]
    exact IsOpenImmersion.lift_fac _ _ _
  have hfR : fIJ ⟨α, hαi, hαj⟩ ≫ PD.toBundleData.Zbar.homOfLE inf_le_right =
      PD.toBundleData.fZ j ⟨α, hαj⟩ := by
    haveI : Mono (PD.toBundleData.Z_open j).ι := inferInstance
    rw [← cancel_mono (PD.toBundleData.Z_open j).ι, Category.assoc, Scheme.homOfLE_ι,
      PD.toBundleData.fZ_ι j ⟨α, hαj⟩]
    exact IsOpenImmersion.lift_fac _ _ _
  change fIJ ⟨α, hαi, hαj⟩ ≫ PD.toBundleData.Zbar.homOfLE inf_le_left ≫ PD.q i ≫ (D.U i).ι =
    fIJ ⟨α, hαi, hαj⟩ ≫ PD.toBundleData.Zbar.homOfLE inf_le_right ≫ PD.q j ≫ (D.U j).ι
  rw [← Category.assoc, hfL, ← Category.assoc, ← hleft, Category.assoc, Scheme.homOfLE_ι]
  rw [← Category.assoc, hfR, ← Category.assoc, ← hright, Category.assoc, Scheme.homOfLE_ι]

end Overlap

end PrimaryData

end MO514451

end Part4A

section Part4B
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace MO514451

/-! ### Pure commutative algebra lemma: localization of a ring fiber product -/

section FiberProductLoc

/-- Given a ring fiber product `C = { (r, a) ∈ R × A | f r = g a }` and `s : C`,
localization away from `s` commutes with the fiber product. -/
lemma fiberProduct_away_bijective
    {R A T C : Type*} [CommRing R] [CommRing A] [CommRing T] [CommRing C]
    (f : R →+* T) (g : A →+* T)
    (pR : C →+* R) (pA : C →+* A)
    (hcomm : f.comp pR = g.comp pA)
    (hinj : ∀ c1 c2 : C, pR c1 = pR c2 → pA c1 = pA c2 → c1 = c2)
    (hsurj : ∀ (r : R) (a : A), f r = g a → ∃ c : C, pR c = r ∧ pA c = a)
    (s : C)
    {Cs Rs As Ts : Type*} [CommRing Cs] [CommRing Rs] [CommRing As] [CommRing Ts]
    [Algebra C Cs] [IsLocalization.Away s Cs]
    [Algebra R Rs] [IsLocalization.Away (pR s) Rs]
    [Algebra A As] [IsLocalization.Away (pA s) As]
    [Algebra T Ts] [IsLocalization.Away (f (pR s)) Ts]
    (pRs : Cs →+* Rs) (hpRs : pRs.comp (algebraMap C Cs) = (algebraMap R Rs).comp pR)
    (pAs : Cs →+* As) (hpAs : pAs.comp (algebraMap C Cs) = (algebraMap A As).comp pA)
    (fs : Rs →+* Ts) (hfs : fs.comp (algebraMap R Rs) = (algebraMap T Ts).comp f)
    (gs : As →+* Ts) (hgs : gs.comp (algebraMap A As) = (algebraMap T Ts).comp g) :
    (Function.Injective (fun x : Cs => (pRs x, pAs x))) ∧
    (∀ (r' : Rs) (a' : As), fs r' = gs a' → ∃ x : Cs, pRs x = r' ∧ pAs x = a') := by
  have hfg_s : f (pR s) = g (pA s) := RingHom.congr_fun hcomm s
  have hpRs_app : ∀ c, pRs (algebraMap C Cs c) = algebraMap R Rs (pR c) := RingHom.congr_fun hpRs
  have hpAs_app : ∀ c, pAs (algebraMap C Cs c) = algebraMap A As (pA c) := RingHom.congr_fun hpAs
  have hfs_app : ∀ r, fs (algebraMap R Rs r) = algebraMap T Ts (f r) := RingHom.congr_fun hfs
  have hgs_app : ∀ a, gs (algebraMap A As a) = algebraMap T Ts (g a) := RingHom.congr_fun hgs
  have hpRs_pow : ∀ n : ℕ, pRs (algebraMap C Cs (s ^ n)) = algebraMap R Rs (pR s ^ n) := fun n => by
    rw [hpRs_app, map_pow]
  have hpAs_pow : ∀ n : ℕ, pAs (algebraMap C Cs (s ^ n)) = algebraMap A As (pA s ^ n) := fun n => by
    rw [hpAs_app, map_pow]
  constructor
  · intro x1 x2 h12
    have hr_eq : pRs x1 = pRs x2 := congr_arg Prod.fst h12
    have ha_eq : pAs x1 = pAs x2 := congr_arg Prod.snd h12
    suffices h0 : x1 - x2 = 0 from sub_eq_zero.mp h0
    set y := x1 - x2
    have hyR : pRs y = 0 := by rw [map_sub, hr_eq, sub_self]
    have hyA : pAs y = 0 := by rw [map_sub, ha_eq, sub_self]
    obtain ⟨⟨c, ⟨_, k, rfl⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers s) y
    have hR0 : algebraMap R Rs (pR c) = 0 := by
      have h1 := congr_arg pRs hy
      rw [map_mul, hyR, zero_mul, hpRs_app] at h1
      exact h1.symm
    have hA0 : algebraMap A As (pA c) = 0 := by
      have h1 := congr_arg pAs hy
      rw [map_mul, hyA, zero_mul, hpAs_app] at h1
      exact h1.symm
    obtain ⟨⟨_, m1, rfl⟩, hm1⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (pR s)) Rs (pR c)).mp hR0
    obtain ⟨⟨_, m2, rfl⟩, hm2⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (pA s)) As (pA c)).mp hA0
    have hc0 : s ^ (m1 + m2) * c = 0 := by
      apply hinj
      · rw [map_mul, map_pow, map_zero, pow_add, mul_comm (pR s ^ m1), mul_assoc]
        exact mul_eq_zero_of_right _ hm1
      · rw [map_mul, map_pow, map_zero, pow_add, mul_assoc]
        exact mul_eq_zero_of_right _ hm2
    have hy0 : y * algebraMap C Cs (s ^ (m1 + m2 + k)) = 0 := by
      rw [pow_add, map_mul, mul_comm (algebraMap C Cs (s ^ (m1 + m2))), ← mul_assoc, hy,
        ← map_mul, mul_comm c, hc0, map_zero]
    have hu : IsUnit (algebraMap C Cs (s ^ (m1 + m2 + k))) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit s).pow _
    exact hu.mul_left_eq_zero.mp hy0
  · intro r' a' hcompat
    obtain ⟨⟨r1, ⟨_, k1, rfl⟩⟩, hr1⟩ := IsLocalization.surj (Submonoid.powers (pR s)) r'
    obtain ⟨⟨a1, ⟨_, k2, rfl⟩⟩, ha1⟩ := IsLocalization.surj (Submonoid.powers (pA s)) a'
    -- Bring to common denominator `k = k1 + k2`
    let k := k1 + k2
    let r2 := pR s ^ k2 * r1
    let a2 := pA s ^ k1 * a1
    have hr2 : r' * algebraMap R Rs (pR s ^ k) = algebraMap R Rs r2 := by
      dsimp only [k, r2]
      rw [pow_add, map_mul, ← mul_assoc, hr1, ← map_mul, mul_comm]
    have ha2 : a' * algebraMap A As (pA s ^ k) = algebraMap A As a2 := by
      dsimp only [k, a2]
      rw [pow_add, map_mul, mul_comm (algebraMap A As (pA s ^ k1)), ← mul_assoc, ha1,
        ← map_mul, mul_comm]
    have hT_eq : algebraMap T Ts (f r2 - g a2) = 0 := by
      rw [map_sub, sub_eq_zero]
      have h1 := congr_arg fs hr2
      have h2 := congr_arg gs ha2
      rw [map_mul, hfs_app, hfs_app] at h1
      rw [map_mul, hgs_app, hgs_app] at h2
      rw [← h1, ← h2, hcompat, map_pow, map_pow, hfg_s]
      simp only [map_pow]
    obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (f (pR s))) Ts (f r2 - g a2)).mp hT_eq
    have hfg_eq : f (pR s ^ m * r2) = g (pA s ^ m * a2) := by
      rw [map_mul f, map_pow f, map_mul g, map_pow g, ← hfg_s, ← sub_eq_zero, ← mul_sub]
      exact hm
    obtain ⟨c, hcR, hcA⟩ := hsurj (pR s ^ m * r2) (pA s ^ m * a2) hfg_eq
    let sk : Submonoid.powers s := ⟨s ^ (m + k), ⟨m + k, rfl⟩⟩
    let x : Cs := IsLocalization.mk' Cs c sk
    refine ⟨x, ?_, ?_⟩
    · have hu : IsUnit (algebraMap R Rs (pR s ^ (m + k))) := by
        rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (pR s)).pow _
      apply hu.mul_right_cancel
      have hx_spec : x * algebraMap C Cs (s ^ (m + k)) = algebraMap C Cs c := by
        simpa [x, sk, mul_comm] using IsLocalization.mk'_spec' Cs c sk
      have hpx := congr_arg pRs hx_spec
      rw [map_mul, hpRs_pow, hpRs_app, hcR] at hpx
      rw [hpx, map_mul, ← hr2, pow_add (pR s) m k, map_mul]
      ring
    · have hu : IsUnit (algebraMap A As (pA s ^ (m + k))) := by
        rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (pA s)).pow _
      apply hu.mul_right_cancel
      have hx_spec : x * algebraMap C Cs (s ^ (m + k)) = algebraMap C Cs c := by
        simpa [x, sk, mul_comm] using IsLocalization.mk'_spec' Cs c sk
      have hpx := congr_arg pAs hx_spec
      rw [map_mul, hpAs_pow, hpAs_app, hcA] at hpx
      rw [hpx, map_mul, ← ha2, pow_add (pA s) m k, map_mul]
      ring

end FiberProductLoc

section LocHelpers

/-- Transport `IsLocalization.Away` along compatible ring equivalences. -/
lemma isLocalization_away_of_ringEquiv {R R' B B' : Type*}
    [CommRing R] [CommRing R'] [CommRing B] [CommRing B']
    [Algebra R B] [Algebra R' B'] (s : R) (eR : R ≃+* R') (eB : B' ≃+* B)
    (hcomp : ∀ r : R, eB (algebraMap R' B' (eR r)) = algebraMap R B r)
    [IsLocalization.Away (eR s) B'] :
    IsLocalization.Away s B where
  map_units := by
    rintro ⟨y, n, rfl⟩
    have hu := IsLocalization.map_units (M := Submonoid.powers (eR s)) B'
      ⟨eR (s ^ n), n, (map_pow eR s n).symm⟩
    change IsUnit (algebraMap R B (s ^ n))
    rw [← hcomp (s ^ n)]
    exact hu.map eB.toMonoidHom
  surj := fun b => by
    obtain ⟨⟨r', ⟨y', n, hy'⟩⟩, heq⟩ :=
      IsLocalization.surj (M := Submonoid.powers (eR s)) (eB.symm b)
    refine ⟨(eR.symm r', ⟨s ^ n, n, rfl⟩), ?_⟩
    change b * algebraMap R B (s ^ n) = algebraMap R B (eR.symm r')
    rw [← hcomp (s ^ n), ← hcomp (eR.symm r'), eR.apply_symm_apply]
    have hy'' : eR (s ^ n) = y' := by rw [map_pow]; exact hy'
    rw [hy'', ← eB.apply_symm_apply b, ← map_mul, heq]
  exists_of_eq := fun {x y} hxy => by
    have hxy' : algebraMap R' B' (eR x) = algebraMap R' B' (eR y) :=
      eB.injective (by rw [hcomp x, hcomp y, hxy])
    obtain ⟨⟨_, n, rfl⟩, hmul⟩ :=
      IsLocalization.exists_of_eq (M := Submonoid.powers (eR s)) hxy'
    refine ⟨⟨s ^ n, n, rfl⟩, ?_⟩
    apply eR.injective
    rw [map_mul, map_mul, map_pow]
    exact hmul

/-- Localization away from `s` preserves injectivity of ring homomorphisms. -/
lemma injective_of_isLocalization_away {C R Cs Rs : Type*}
    [CommRing C] [CommRing R] [CommRing Cs] [CommRing Rs]
    (pR : C →+* R) (hinj : Function.Injective pR) (s : C)
    [Algebra C Cs] [IsLocalization.Away s Cs]
    [Algebra R Rs] [IsLocalization.Away (pR s) Rs]
    (pRs : Cs →+* Rs) (hpRs : pRs.comp (algebraMap C Cs) = (algebraMap R Rs).comp pR) :
    Function.Injective pRs := by
  have hpRs_app : ∀ c, pRs (algebraMap C Cs c) = algebraMap R Rs (pR c) := RingHom.congr_fun hpRs
  intro x1 x2 h12
  suffices h0 : x1 - x2 = 0 from sub_eq_zero.mp h0
  set y := x1 - x2
  have hy0 : pRs y = 0 := by rw [map_sub, h12, sub_self]
  obtain ⟨⟨c, ⟨_, k, rfl⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers s) y
  have hR0 : algebraMap R Rs (pR c) = 0 := by
    have h1 := congr_arg pRs hy
    rw [map_mul, hy0, zero_mul, hpRs_app] at h1
    exact h1.symm
  obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (pR s)) Rs (pR c)).mp hR0
  have hc0 : s ^ m * c = 0 := hinj (by rw [map_mul, map_pow, map_zero]; exact hm)
  have hy_mul : y * algebraMap C Cs (s ^ (m + k)) = 0 := by
    rw [pow_add, map_mul, mul_comm (algebraMap C Cs (s ^ m)), ← mul_assoc, hy,
      ← map_mul, mul_comm c, hc0, map_zero]
  have hu : IsUnit (algebraMap C Cs (s ^ (m + k))) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit s).pow _
  exact hu.mul_left_eq_zero.mp hy_mul

end LocHelpers

/-! ### Section 4B: Local contraction `Y_i = Spec C_i` and Sheaf Fiber-Product Identity -/

namespace PrimaryData

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
variable {D : CoverData k X f}

/-- Global sections of `U i`. -/
abbrev A_U (_PD : PrimaryData D) (i : Fin D.r) : Type u := Γ(X, D.U i)

variable (PD : PrimaryData D)

/-- Global sections of `E i`. -/
abbrev R_E (i : Fin D.r) : Type u := Γ((PD.toBundleData.E i).toScheme, ⊤)

/-- Global sections of `Z_open i`. -/
abbrev T_Z (i : Fin D.r) : Type u := Γ((PD.toBundleData.Z_open i).toScheme, ⊤)

lemma isDomain_R_E (i : Fin D.r) : IsDomain (PD.R_E i) := by
  have : IsIntegral (PD.toBundleData.E i).toScheme := PD.toBundleData.isIntegral_E i
  infer_instance

/-- The fiber-product subring `C_i = R_i ×_{T_i} A_i ⊆ R_i × A_i`. -/
def CSubring (i : Fin D.r) : Subring (PD.R_E i × PD.A_U i) where
  carrier := { p | (PD.toBundleData.ι_Z_open i).appTop.hom p.1 = PD.qRingHom i p.2 }
  mul_mem' ha hb := by
    change (PD.toBundleData.ι_Z_open i).appTop.hom (_ * _) = PD.qRingHom i (_ * _)
    rw [map_mul, map_mul, ha, hb]
  one_mem' := by
    change (PD.toBundleData.ι_Z_open i).appTop.hom 1 = PD.qRingHom i 1
    rw [map_one, map_one]
  add_mem' ha hb := by
    change (PD.toBundleData.ι_Z_open i).appTop.hom (_ + _) = PD.qRingHom i (_ + _)
    rw [map_add, map_add, ha, hb]
  zero_mem' := by
    change (PD.toBundleData.ι_Z_open i).appTop.hom 0 = PD.qRingHom i 0
    rw [map_zero, map_zero]
  neg_mem' ha := by
    change (PD.toBundleData.ι_Z_open i).appTop.hom (-_) = PD.qRingHom i (-_)
    rw [map_neg, map_neg, ha]

/-- The local contraction ring `C_i` (semireducible `def` to avoid unfolding `Subring`). -/
def C (i : Fin D.r) : Type u := PD.CSubring i

noncomputable instance instCommRingC (i : Fin D.r) : CommRing (PD.C i) :=
  inferInstanceAs (CommRing (PD.CSubring i))

/-- First projection `C_i →+* R_i`. -/
noncomputable def projR (i : Fin D.r) : PD.C i →+* PD.R_E i :=
  (RingHom.fst (PD.R_E i) (PD.A_U i)).comp (PD.CSubring i).subtype

/-- Second projection `C_i →+* A_i`. -/
noncomputable def projA (i : Fin D.r) : PD.C i →+* PD.A_U i :=
  (RingHom.snd (PD.R_E i) (PD.A_U i)).comp (PD.CSubring i).subtype

lemma projR_compat (i : Fin D.r) (c : PD.C i) :
    (PD.toBundleData.ι_Z_open i).appTop.hom (PD.projR i c) = PD.qRingHom i (PD.projA i c) :=
  c.2

lemma projR_injective (i : Fin D.r) : Function.Injective (PD.projR i) := by
  intro c1 c2 h
  apply Subtype.ext
  apply Prod.ext
  · exact h
  · apply PD.qRingHom_injective i
    rw [← c1.2, ← c2.2]
    exact congr_arg _ h

instance isDomain_C (i : Fin D.r) : IsDomain (PD.C i) := by
  have : IsDomain (PD.R_E i) := PD.isDomain_R_E i
  exact Function.Injective.isDomain (PD.projR i) (PD.projR_injective i)

lemma projA_surjective (i : Fin D.r) : Function.Surjective (PD.projA i) := by
  intro a
  obtain ⟨P, rfl⟩ := D.hψ_surj i a
  let r : PD.R_E i := PD.toBundleData.bRingHom i ((MvPolynomial.rename Sum.inl) P)
  have hmem : (PD.toBundleData.ι_Z_open i).appTop.hom r = PD.qRingHom i (D.ψ i P) := by
    rw [PD.qRingHom_comp_ψ i P]
    rfl
  exact ⟨⟨(r, D.ψ i P), hmem⟩, rfl⟩

/-- Ring hom `B_i →+* k[y_1..y_{n_i}]` killing all `v_{c, α}`. -/
noncomputable def killV (i : Fin D.r) :
    PD.toBundleData.B i →+* MvPolynomial (Fin (D.n i)) k :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim MvPolynomial.X (fun _ => 0))

lemma ι_Z_open_bRingHom_eq_qRingHom_killV (i : Fin D.r) (b : PD.toBundleData.B i) :
    (PD.toBundleData.ι_Z_open i).appTop.hom (PD.toBundleData.bRingHom i b) =
      PD.qRingHom i (D.ψ i (PD.killV i b)) := by
  have heq : ((PD.toBundleData.ι_Z_open i).appTop.hom).comp (PD.toBundleData.bRingHom i) =
      (PD.qRingHom i).comp ((D.ψ i).comp (PD.killV i)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, killV, MvPolynomial.eval₂Hom_C, PD.qRingHom_comp_ψ i]
      have hren : (MvPolynomial.rename (R := k)
          (Sum.inl : Fin (D.n i) → Fin (D.n i) ⊕ (PD.toBundleData.Col × PD.toBundleData.Idx)))
          (MvPolynomial.C c) = MvPolynomial.C c := MvPolynomial.rename_C _ _
      change (PD.toBundleData.ι_Z_open i).appTop.hom (PD.toBundleData.bRingHom i (MvPolynomial.C c)) =
        (PD.toBundleData.ι_Z_open i).appTop.hom
          (PD.toBundleData.bRingHom i ((MvPolynomial.rename (R := k)
            (Sum.inl : Fin (D.n i) → Fin (D.n i) ⊕ (PD.toBundleData.Col × PD.toBundleData.Idx)))
            (MvPolynomial.C c)))
      rw [hren]
      rfl
    · rintro (m | ⟨c, α⟩)
      · simp only [RingHom.comp_apply, killV, MvPolynomial.eval₂Hom_X', Sum.elim_inl,
          PD.qRingHom_comp_ψ i]
        have hren : (MvPolynomial.rename (R := k)
            (Sum.inl : Fin (D.n i) → Fin (D.n i) ⊕ (PD.toBundleData.Col × PD.toBundleData.Idx)))
            (MvPolynomial.X m) = MvPolynomial.X (Sum.inl m) := MvPolynomial.rename_X _ _
        change (PD.toBundleData.ι_Z_open i).appTop.hom
            (PD.toBundleData.bRingHom i (MvPolynomial.X (Sum.inl m))) =
          (PD.toBundleData.ι_Z_open i).appTop.hom
            (PD.toBundleData.bRingHom i ((MvPolynomial.rename (R := k)
              (Sum.inl : Fin (D.n i) → Fin (D.n i) ⊕ (PD.toBundleData.Col × PD.toBundleData.Idx)))
              (MvPolynomial.X m)))
        rw [hren]
      · simp only [RingHom.comp_apply, killV, MvPolynomial.eval₂Hom_X']
        change (PD.toBundleData.ι_Z_open i).appTop.hom
            (PD.toBundleData.bRingHom i (MvPolynomial.X (Sum.inr (c, α)))) =
          PD.qRingHom i (D.ψ i 0)
        rw [map_zero, map_zero]
        exact PD.toBundleData.ι_Z_open_appTop_v_eq_zero i c α
  exact RingHom.congr_fun heq b

/-- Canonical ring hom `B_i →+* C_i`. -/
noncomputable def B_to_C (i : Fin D.r) : PD.toBundleData.B i →+* PD.C i where
  toFun b := ⟨(PD.toBundleData.bRingHom i b, D.ψ i (PD.killV i b)),
    PD.ι_Z_open_bRingHom_eq_qRingHom_killV i b⟩
  map_one' := Subtype.ext (Prod.ext (map_one _) (by
    change D.ψ i (PD.killV i 1) = 1; rw [map_one, map_one]))
  map_mul' a b := Subtype.ext (Prod.ext (map_mul _ _ _) (by
    change D.ψ i (PD.killV i (a * b)) = D.ψ i (PD.killV i a) * D.ψ i (PD.killV i b)
    rw [map_mul, map_mul]))
  map_zero' := Subtype.ext (Prod.ext (map_zero _) (by
    change D.ψ i (PD.killV i 0) = 0; rw [map_zero, map_zero]))
  map_add' a b := Subtype.ext (Prod.ext (map_add _ _ _) (by
    change D.ψ i (PD.killV i (a + b)) = D.ψ i (PD.killV i a) + D.ψ i (PD.killV i b)
    rw [map_add, map_add]))

lemma projR_comp_B_to_C (i : Fin D.r) :
    (PD.projR i).comp (PD.B_to_C i) = PD.toBundleData.bRingHom i := rfl

lemma projA_comp_B_to_C (i : Fin D.r) :
    (PD.projA i).comp (PD.B_to_C i) = (D.ψ i).comp (PD.killV i) := rfl

/-- Canonical `k`-algebra map `k →+* C_i`. -/
noncomputable def k_to_C (i : Fin D.r) : k →+* PD.C i :=
  (PD.B_to_C i).comp MvPolynomial.C

/-- The coordinate element `v_{c, α}` in `C_i`. -/
noncomputable def vElem_C (i : Fin D.r) (c : PD.toBundleData.Col) (α : PD.toBundleData.Idx) :
    PD.C i :=
  PD.B_to_C i (MvPolynomial.X (Sum.inr (c, α)))

lemma projR_vElem_C (i : Fin D.r) (c : PD.toBundleData.Col) (α : PD.toBundleData.Idx) :
    PD.projR i (PD.vElem_C i c α) = PD.toBundleData.bRingHom i (MvPolynomial.X (Sum.inr (c, α))) :=
  rfl

lemma projA_vElem_C (i : Fin D.r) (c : PD.toBundleData.Col) (α : PD.toBundleData.Idx) :
    PD.projA i (PD.vElem_C i c α) = 0 := by
  change D.ψ i (PD.killV i (MvPolynomial.X (Sum.inr (c, α)))) = 0
  rw [killV, MvPolynomial.eval₂Hom_X']
  change D.ψ i 0 = 0
  exact map_zero _

/-- **Emmy Noether Finiteness**: `R_E i` is a finite `B_i`-module! -/
lemma module_finite_B_R_E (i : Fin D.r) :
    letI : Algebra (PD.toBundleData.B i) (PD.R_E i) := (PD.toBundleData.bRingHom i).toAlgebra
    Module.Finite (PD.toBundleData.B i) (PD.R_E i) := by
  classical
  let : Algebra (PD.toBundleData.B i) (PD.R_E i) := (PD.toBundleData.bRingHom i).toAlgebra
  have : IsDomain (PD.R_E i) := PD.isDomain_R_E i
  let B' : Subring (PD.R_E i) := (PD.toBundleData.bRingHom i).range
  have : IsDomain B' := inferInstance
  -- `k`-algebra structure on `B'` and finite-type over `k`
  let kB' : k →+* B' := (PD.toBundleData.bRingHom i).rangeRestrict.comp MvPolynomial.C
  let : Algebra k B' := kB'.toAlgebra
  have hB'_ft : Algebra.FiniteType k B' := by
    let φ : PD.toBundleData.B i →ₐ[k] B' :=
      { toRingHom := (PD.toBundleData.bRingHom i).rangeRestrict, commutes' := fun _ => rfl }
    have hsurj : Function.Surjective φ := (PD.toBundleData.bRingHom i).rangeRestrict_surjective
    have : Algebra.FiniteType k (PD.toBundleData.B i) := inferInstance
    exact Algebra.FiniteType.of_surjective φ hsurj
  -- `B' ↪ R_E i` is faithful, integral, and birational away from `vStar`
  let : Algebra B' (PD.R_E i) := B'.subtype.toAlgebra
  have : FaithfulSMul B' (PD.R_E i) :=
    (faithfulSMul_iff_algebraMap_injective B' (PD.R_E i)).mpr Subtype.val_injective
  have : Algebra.IsIntegral B' (PD.R_E i) := by
    constructor
    intro r
    obtain ⟨p, hp_monic, hp_eval⟩ := PD.toBundleData.bRingHom_isIntegral i r
    refine ⟨p.map (PD.toBundleData.bRingHom i).rangeRestrict, hp_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hp_eval
  have hloc : ∃ s : B', s ≠ 0 ∧ ∀ r : PD.R_E i, ∃ (n : ℕ) (b : B'),
      (algebraMap B' (PD.R_E i) s) ^ n * r = algebraMap B' (PD.R_E i) b := by
    let vB : PD.toBundleData.B i :=
      MvPolynomial.X (Sum.inr (Sum.inr PUnit.unit, fun _ => 0))
    refine ⟨(PD.toBundleData.bRingHom i).rangeRestrict vB, ?_, ?_⟩
    · intro h0
      exact PD.toBundleData.bRingHom_vStar_ne_zero i (congr_arg Subtype.val h0)
    · intro r
      obtain ⟨n, b, hb⟩ :=
        PD.toBundleData.exists_pow_v_mul_eq_bRingHom i (Sum.inr PUnit.unit) (fun _ => 0) r
      exact ⟨n, (PD.toBundleData.bRingHom i).rangeRestrict b, hb⟩
  have hfin_B' : Module.Finite B' (PD.R_E i) :=
    module_finite_of_isIntegral_of_isFractionRing k B' (PD.R_E i) hloc
  -- Transfer finiteness from `B'` to `B i` (`B'` is cyclic over `B i`, generated by `1`!)
  let : Algebra (PD.toBundleData.B i) B' := (PD.toBundleData.bRingHom i).rangeRestrict.toAlgebra
  have : IsScalarTower (PD.toBundleData.B i) B' (PD.R_E i) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite (PD.toBundleData.B i) B' := by
    rw [Module.finite_def]
    refine ⟨{1}, Submodule.eq_top_iff'.mpr fun x => ?_⟩
    obtain ⟨b, hb⟩ := (PD.toBundleData.bRingHom i).rangeRestrict_surjective x
    have hx : x = b • (1 : B') := by
      rw [Algebra.smul_def, mul_one]
      exact hb.symm
    rw [hx]
    exact Submodule.smul_mem _ b (Submodule.subset_span (Finset.mem_singleton_self 1))
  exact Module.Finite.trans B' (PD.R_E i)

/-- `C_i` is a finite `B_i`-module and hence a finite-type `k`-algebra! -/
lemma finiteType_k_to_C (i : Fin D.r) : (PD.k_to_C i).FiniteType := by
  let : Algebra (PD.toBundleData.B i) (PD.R_E i) := (PD.toBundleData.bRingHom i).toAlgebra
  let : Algebra (PD.toBundleData.B i) (PD.C i) := (PD.B_to_C i).toAlgebra
  have hfinR : Module.Finite (PD.toBundleData.B i) (PD.R_E i) := PD.module_finite_B_R_E i
  have : IsNoetherianRing (PD.toBundleData.B i) := MvPolynomial.isNoetherianRing
  have : IsNoetherian (PD.toBundleData.B i) (PD.R_E i) :=
    isNoetherian_of_isNoetherianRing_of_finite (PD.toBundleData.B i) (PD.R_E i)
  let emb : PD.C i →ₗ[PD.toBundleData.B i] PD.R_E i :=
    { toFun := PD.projR i
      map_add' := map_add _
      map_smul' := fun b c => by
        change PD.projR i (PD.B_to_C i b * c) = PD.toBundleData.bRingHom i b * PD.projR i c
        rw [map_mul]; rfl }
  have hnoethC : IsNoetherian (PD.toBundleData.B i) (PD.C i) :=
    isNoetherian_of_ker_bot emb (LinearMap.ker_eq_bot_of_injective (PD.projR_injective i))
  have hfinC : Module.Finite (PD.toBundleData.B i) (PD.C i) :=
    Module.IsNoetherian.finite (PD.toBundleData.B i) (PD.C i)
  have hBC_ft : (PD.B_to_C i).FiniteType := by
    change (algebraMap (PD.toBundleData.B i) (PD.C i)).FiniteType
    rw [RingHom.finiteType_algebraMap]
    exact Module.Finite.finiteType (R := PD.toBundleData.B i) (A := PD.C i)
  have hkB_ft : (MvPolynomial.C : k →+* PD.toBundleData.B i).FiniteType := by
    change (algebraMap k (PD.toBundleData.B i)).FiniteType
    rw [RingHom.finiteType_algebraMap]
    infer_instance
  exact hBC_ft.comp hkB_ft

/-! ### Local contraction scheme `Y_i = Spec C_i` and morphisms `g_loc`, `p_loc`, `ι_loc` -/

/-- The local contraction affine integral variety `Y_i = Spec C_i`. -/
noncomputable abbrev Y (i : Fin D.r) : Scheme.{u} := Spec (CommRingCat.of (PD.C i))

instance isIntegral_Y (i : Fin D.r) : IsIntegral (PD.Y i) := inferInstance

/-- Structure morphism `g_loc i : Y_i ⟶ Spec k`. -/
noncomputable def g_loc (i : Fin D.r) : PD.Y i ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (PD.k_to_C i))

/-- Affine map `Y_i ⟶ Spec B_i`. -/
noncomputable def toSpecB (i : Fin D.r) : PD.Y i ⟶ Spec (CommRingCat.of (PD.toBundleData.B i)) :=
  Spec.map (CommRingCat.ofHom (PD.B_to_C i))

/-- Local contraction morphism `p_loc i : E_i ⟶ Y_i`. -/
noncomputable def p_loc (i : Fin D.r) : (PD.toBundleData.E i).toScheme ⟶ PD.Y i :=
  (PD.toBundleData.E i).toScheme.toSpecΓ ≫
    Spec.map (CommRingCat.ofHom (R := CommRingCat.of (PD.C i))
      (S := Γ((PD.toBundleData.E i).toScheme, ⊤)) (PD.projR i))

/-- Local closed immersion `ι_loc i : U_i ⟶ Y_i`. -/
noncomputable def ι_loc (i : Fin D.r) : (D.U i).toScheme ⟶ PD.Y i :=
  (D.hU i).isoSpec.hom ≫
    Spec.map (CommRingCat.ofHom (R := CommRingCat.of (PD.C i)) (S := Γ(X, D.U i)) (PD.projA i))

lemma locallyOfFiniteType_g_loc (i : Fin D.r) : LocallyOfFiniteType (PD.g_loc i) := by
  unfold g_loc
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact PD.finiteType_k_to_C i

instance isClosedImmersion_ι_loc (i : Fin D.r) : IsClosedImmersion (PD.ι_loc i) := by
  unfold ι_loc
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (R := CommRingCat.of (PD.C i))
      (S := Γ(X, D.U i)) (PD.projA i))) :=
    IsClosedImmersion.spec_of_surjective _ (PD.projA_surjective i)
  infer_instance

lemma p_loc_comp_toSpecB (i : Fin D.r) :
    PD.p_loc i ≫ PD.toSpecB i = PD.toBundleData.b i := by
  rw [p_loc, toSpecB, Category.assoc, ← Spec.map_comp]
  rw [← cancel_mono (Spec (CommRingCat.of (PD.toBundleData.B i))).toSpecΓ, Category.assoc,
    Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, ← SpecMap_ΓSpecIso_hom,
    ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  obtain ⟨b, rfl⟩ :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (PD.toBundleData.B i))).inv).2 x
  have h1 : (Spec.map (CommRingCat.ofHom (R := CommRingCat.of (PD.toBundleData.B i))
      (S := Γ((PD.toBundleData.E i).toScheme, ⊤)) (PD.toBundleData.bRingHom i))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (PD.toBundleData.B i))).inv b) =
      (Scheme.ΓSpecIso _).inv (PD.toBundleData.bRingHom i b) := by
    have hnat := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (R := CommRingCat.of (PD.toBundleData.B i))
        (S := Γ((PD.toBundleData.E i).toScheme, ⊤)) (PD.toBundleData.bRingHom i))) b
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
    exact hnat.symm
  change (Scheme.ΓSpecIso _).hom
      ((Spec.map (CommRingCat.ofHom (R := CommRingCat.of (PD.toBundleData.B i))
        (S := Γ((PD.toBundleData.E i).toScheme, ⊤)) (PD.toBundleData.bRingHom i))).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (PD.toBundleData.B i))).inv b)) =
    (PD.toBundleData.b i).appTop ((Scheme.ΓSpecIso (CommRingCat.of (PD.toBundleData.B i))).inv b)
  rw [h1]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso _).inv_hom_id _

lemma p_loc_comp_g_loc (i : Fin D.r) :
    PD.p_loc i ≫ PD.g_loc i = (PD.toBundleData.E i).ι ≫ PD.toBundleData.toSpecK := by
  have hg : PD.toSpecB i ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* PD.toBundleData.B i)) =
      PD.g_loc i := by
    rw [toSpecB, g_loc, ← Spec.map_comp]; rfl
  rw [← hg, ← Category.assoc, PD.p_loc_comp_toSpecB i]
  exact PD.toBundleData.b_comp_specC i

lemma ι_loc_comp_g_loc [IsSeparated f] (i : Fin D.r) :
    PD.ι_loc i ≫ PD.g_loc i = (D.U i).ι ≫ f := by
  let : Algebra k Γ(X, D.U i) := ((D.ψ i).comp MvPolynomial.C).toAlgebra
  have hcomp : (PD.projA i).comp (PD.k_to_C i) = algebraMap k Γ(X, D.U i) := by
    apply RingHom.ext; intro c
    change D.ψ i (PD.killV i (MvPolynomial.C c)) = D.ψ i (MvPolynomial.C c)
    rw [killV, MvPolynomial.eval₂Hom_C]
  rw [ι_loc, g_loc, Category.assoc, ← Spec.map_comp]
  have hspec : Spec.map (CommRingCat.ofHom (PD.k_to_C i) ≫
        CommRingCat.ofHom (R := CommRingCat.of (PD.C i)) (S := Γ(X, D.U i)) (PD.projA i)) =
      (D.hU i).fromSpec ≫ f := by
    rw [PD.fromSpec_comp_f i]
    congr 1
    exact CommRingCat.hom_ext hcomp
  rw [hspec, ← Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec]

lemma ι_Z_open_comp_p_loc (i : Fin D.r) :
    PD.toBundleData.ι_Z_open i ≫ PD.p_loc i = PD.q i ≫ PD.ι_loc i := by
  rw [p_loc, ι_loc, ← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp,
    ← Category.assoc, PD.q_comp_isoSpec_hom i, Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact PD.projR_compat i c

lemma p_loc_appTop (i : Fin D.r) :
    (Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv ≫ (PD.p_loc i).appTop =
      CommRingCat.ofHom (R := CommRingCat.of (PD.C i))
        (S := Γ((PD.toBundleData.E i).toScheme, ⊤)) (PD.projR i) := by
  rw [p_loc, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
    ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

lemma ι_loc_appTop (i : Fin D.r) :
    (Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv ≫ (PD.ι_loc i).appTop ≫ (D.U i).topIso.hom =
      CommRingCat.ofHom (R := CommRingCat.of (PD.C i)) (S := Γ(X, D.U i)) (PD.projA i) := by
  rw [ι_loc, Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_hom, Scheme.Opens.toSpecΓ_appTop,
    ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

lemma isProper_p_loc (i : Fin D.r) : IsProper (PD.p_loc i) := by
  have : IsProper (PD.p_loc i ≫ PD.toSpecB i) := by
    rw [PD.p_loc_comp_toSpecB i]
    exact PD.toBundleData.isProper_b i
  have : IsSeparated (PD.toSpecB i) := inferInstance
  exact IsProper.of_comp (PD.p_loc i) (PD.toSpecB i)

lemma surjective_p_loc (i : Fin D.r) : Surjective (PD.p_loc i) := by
  have : IsProper (PD.p_loc i) := PD.isProper_p_loc i
  have : CompactSpace (PD.toBundleData.E i).toScheme :=
    QuasiCompact.compactSpace_of_compactSpace (PD.p_loc i)
  have h_app_inj : Function.Injective (PD.p_loc i).appTop := by
    have h1 := PD.p_loc_appTop i
    have hcomp_inj : Function.Injective
        ((Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv ≫ (PD.p_loc i).appTop) := by
      rw [h1]
      exact PD.projR_injective i
    intro x1 x2 hx
    obtain ⟨c1, rfl⟩ :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv).2 x1
    obtain ⟨c2, rfl⟩ :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv).2 x2
    exact congr_arg _ (hcomp_inj (by
      change ((PD.p_loc i).appTop) ((Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv c1) =
        ((PD.p_loc i).appTop) ((Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv c2)
      exact hx))
  have : IsDominant (PD.p_loc i) := isDominant_of_of_appTop_injective h_app_inj
  exact Surjective.of_universallyClosed_of_isDominant (PD.p_loc i)

/-! ### Off-`U_i` isomorphism and exact zero locus -/

lemma p_loc_preimage_basicOpen (i : Fin D.r) (s : PD.C i) :
    PD.p_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s =
      (PD.toBundleData.E i).toScheme.basicOpen (PD.projR i s) := by
  rw [← basicOpen_eq_of_affine (R := .of (PD.C i)) s, Scheme.Hom.preimage_basicOpen_top]
  have h1 := ConcreteCategory.congr_hom (PD.p_loc_appTop i) s
  rw [ConcreteCategory.comp_apply] at h1
  rw [h1]
  rfl

lemma ι_loc_preimage_basicOpen (i : Fin D.r) (s : PD.C i) :
    PD.ι_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s =
      (D.U i).toScheme.basicOpen ((D.U i).topIso.inv (PD.projA i s)) := by
  rw [← basicOpen_eq_of_affine (R := .of (PD.C i)) s, Scheme.Hom.preimage_basicOpen_top]
  have h1 := ConcreteCategory.congr_hom (PD.ι_loc_appTop i) s
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
  have h2 : (PD.ι_loc i).appTop ((Scheme.ΓSpecIso (.of (PD.C i))).inv s) =
      (D.U i).topIso.inv (PD.projA i s) := by
    apply (ConcreteCategory.bijective_of_isIso (D.U i).topIso.hom).1
    rw [h1]
    exact (ConcreteCategory.congr_hom (D.U i).topIso.inv_hom_id _).symm
  rw [h2]

lemma mem_range_ι_loc_iff (i : Fin D.r) (y : PD.Y i) :
    y ∈ Set.range (PD.ι_loc i) ↔
      ∀ (c : PD.toBundleData.Col) (α : PD.toBundleData.Idx),
        y ∉ PrimeSpectrum.basicOpen (PD.vElem_C i c α) := by
  constructor
  · rintro ⟨u, rfl⟩ c α hmem
    have hu : u ∈ PD.ι_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen (PD.vElem_C i c α) := hmem
    rw [PD.ι_loc_preimage_basicOpen i, PD.projA_vElem_C i c α, map_zero, Scheme.basicOpen_zero] at hu
    exact hu
  · intro hall
    have hsurj := PD.surjective_p_loc i
    obtain ⟨e, he⟩ := hsurj.surj y
    have he_mem : e ∈ Set.range (PD.toBundleData.ι_Z_open i) := by
      rw [PD.toBundleData.mem_range_ι_Z_open_iff i e]
      intro c α hmem
      apply hall c α
      rw [← he]
      change e ∈ PD.p_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen (PD.vElem_C i c α)
      rwa [PD.p_loc_preimage_basicOpen i, PD.projR_vElem_C i c α]
    obtain ⟨z, rfl⟩ := he_mem
    refine ⟨PD.q i z, ?_⟩
    rw [← he]
    change (PD.q i ≫ PD.ι_loc i) z = (PD.toBundleData.ι_Z_open i ≫ PD.p_loc i) z
    rw [PD.ι_Z_open_comp_p_loc i]

lemma p_loc_preimage_range_ι_loc (i : Fin D.r) :
    PD.p_loc i ⁻¹' Set.range (PD.ι_loc i) = Set.range (PD.toBundleData.ι_Z_open i) := by
  ext e
  simp only [Set.mem_preimage, PD.mem_range_ι_loc_iff i, PD.toBundleData.mem_range_ι_Z_open_iff i]
  refine forall_congr' fun c => forall_congr' fun α => ?_
  change (e ∉ PD.p_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen (PD.vElem_C i c α)) ↔ _
  rw [PD.p_loc_preimage_basicOpen i, PD.projR_vElem_C i c α]

/-! ### Localization descriptions on principal opens of `Y_i` -/

lemma isLocalization_Y_basicOpen (i : Fin D.r) (s : PD.C i) :
    letI : Algebra (PD.C i) Γ(PD.Y i, PrimeSpectrum.basicOpen s) :=
      (((PD.Y i).presheaf.map (homOfLE le_top).op).hom.comp
        (Scheme.ΓSpecIso (.of (PD.C i))).inv.hom).toAlgebra
    IsLocalization.Away s Γ(PD.Y i, PrimeSpectrum.basicOpen s) := by
  letI : Algebra (PD.C i) Γ(PD.Y i, PrimeSpectrum.basicOpen s) :=
    (((PD.Y i).presheaf.map (homOfLE le_top).op).hom.comp
      (Scheme.ΓSpecIso (.of (PD.C i))).inv.hom).toAlgebra
  have hUC_eq : (PD.Y i).basicOpen ((Scheme.ΓSpecIso (.of (PD.C i))).inv.hom s) =
      PrimeSpectrum.basicOpen s :=
    basicOpen_eq_of_affine (R := .of (PD.C i)) s
  let eR : PD.C i ≃+* Γ(PD.Y i, ⊤) :=
    (Scheme.ΓSpecIso (.of (PD.C i))).symm.commRingCatIsoToRingEquiv
  let eB : Γ(PD.Y i, (PD.Y i).basicOpen (eR s)) ≃+* Γ(PD.Y i, PrimeSpectrum.basicOpen s) :=
    ((PD.Y i).presheaf.mapIso (eqToIso hUC_eq.symm).op).commRingCatIsoToRingEquiv
  haveI : IsLocalization.Away (eR s) Γ(PD.Y i, (PD.Y i).basicOpen (eR s)) :=
    (isAffineOpen_top (PD.Y i)).isLocalization_basicOpen (eR s)
  refine isLocalization_away_of_ringEquiv s eR eB (fun r => ?_)
  change ((PD.Y i).presheaf.map (eqToHom hUC_eq.symm).op)
      (((PD.Y i).presheaf.map (homOfLE le_top).op) ((Scheme.ΓSpecIso (.of (PD.C i))).inv r)) =
    ((PD.Y i).presheaf.map (homOfLE le_top).op) ((Scheme.ΓSpecIso (.of (PD.C i))).inv r)
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma isLocalization_E_basicOpen (i : Fin D.r) (s : PD.C i) :
    letI : Algebra (PD.R_E i) Γ((PD.toBundleData.E i).toScheme,
        PD.p_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s) :=
      ((PD.toBundleData.E i).toScheme.presheaf.map (homOfLE le_top).op).hom.toAlgebra
    IsLocalization.Away (PD.projR i s)
      Γ((PD.toBundleData.E i).toScheme, PD.p_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s) := by
  letI : Algebra (PD.R_E i) Γ((PD.toBundleData.E i).toScheme,
      PD.p_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s) :=
    ((PD.toBundleData.E i).toScheme.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  have hprop : IsProper (PD.toBundleData.b i) := PD.toBundleData.isProper_b i
  haveI : CompactSpace (PD.toBundleData.E i).toScheme :=
    QuasiCompact.compactSpace_of_compactSpace (PD.toBundleData.b i)
  haveI : QuasiSeparatedSpace (PD.toBundleData.E i).toScheme :=
    quasiSeparatedSpace_of_quasiSeparated (PD.toBundleData.b i)
  have : IsLocalization.Away ((RingEquiv.refl (PD.R_E i)) (PD.projR i s))
      Γ((PD.toBundleData.E i).toScheme, (PD.toBundleData.E i).toScheme.basicOpen (PD.projR i s)) :=
    isLocalization_basicOpen_of_qcqs isCompact_univ isQuasiSeparated_univ (PD.projR i s)
  let eB : Γ((PD.toBundleData.E i).toScheme,
        (PD.toBundleData.E i).toScheme.basicOpen (PD.projR i s)) ≃+*
      Γ((PD.toBundleData.E i).toScheme, PD.p_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s) :=
    ((PD.toBundleData.E i).toScheme.presheaf.mapIso
      (eqToIso (PD.p_loc_preimage_basicOpen i s)).op).commRingCatIsoToRingEquiv
  refine isLocalization_away_of_ringEquiv (PD.projR i s) (RingEquiv.refl _) eB (fun r => ?_)
  change ((PD.toBundleData.E i).toScheme.presheaf.map
        (eqToHom (PD.p_loc_preimage_basicOpen i s)).op)
      (((PD.toBundleData.E i).toScheme.presheaf.map (homOfLE le_top).op) r) =
    ((PD.toBundleData.E i).toScheme.presheaf.map (homOfLE le_top).op) r
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma isLocalization_U_basicOpen (i : Fin D.r) (s : PD.C i) :
    letI : Algebra (PD.A_U i) Γ((D.U i).toScheme, PD.ι_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s) :=
      (((D.U i).toScheme.presheaf.map (homOfLE le_top).op).hom.comp
        (D.U i).topIso.inv.hom).toAlgebra
    IsLocalization.Away (PD.projA i s)
      Γ((D.U i).toScheme, PD.ι_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s) := by
  let : Algebra (PD.A_U i) Γ((D.U i).toScheme, PD.ι_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s) :=
    (((D.U i).toScheme.presheaf.map (homOfLE le_top).op).hom.comp
      (D.U i).topIso.inv.hom).toAlgebra
  have : IsAffine (D.U i).toScheme := D.hU i
  let eR : PD.A_U i ≃+* Γ((D.U i).toScheme, ⊤) := (D.U i).topIso.symm.commRingCatIsoToRingEquiv
  let eB : Γ((D.U i).toScheme, (D.U i).toScheme.basicOpen (eR (PD.projA i s))) ≃+*
      Γ((D.U i).toScheme, PD.ι_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s) :=
    ((D.U i).toScheme.presheaf.mapIso
      (eqToIso (PD.ι_loc_preimage_basicOpen i s)).op).commRingCatIsoToRingEquiv
  have : IsLocalization.Away (eR (PD.projA i s))
      Γ((D.U i).toScheme, (D.U i).toScheme.basicOpen (eR (PD.projA i s))) :=
    (isAffineOpen_top (D.U i).toScheme).isLocalization_basicOpen (eR (PD.projA i s))
  refine isLocalization_away_of_ringEquiv (PD.projA i s) eR eB (fun r => ?_)
  change ((D.U i).toScheme.presheaf.map (eqToHom (PD.ι_loc_preimage_basicOpen i s)).op)
      (((D.U i).toScheme.presheaf.map (homOfLE le_top).op) ((D.U i).topIso.inv r)) =
    ((D.U i).toScheme.presheaf.map (homOfLE le_top).op) ((D.U i).topIso.inv r)
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma ι_Z_open_p_loc_preimage_basicOpen (i : Fin D.r) (s : PD.C i) :
    PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s) =
      (PD.toBundleData.Z_open i).toScheme.basicOpen
        ((PD.toBundleData.ι_Z_open i).appTop.hom (PD.projR i s)) := by
  rw [PD.p_loc_preimage_basicOpen i s, Scheme.Hom.preimage_basicOpen_top]

lemma isLocalization_Z_basicOpen (i : Fin D.r) (s : PD.C i) :
    letI : Algebra (PD.T_Z i) Γ((PD.toBundleData.Z_open i).toScheme,
        PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s)) :=
      ((PD.toBundleData.Z_open i).toScheme.presheaf.map (homOfLE le_top).op).hom.toAlgebra
    IsLocalization.Away ((PD.toBundleData.ι_Z_open i).appTop.hom (PD.projR i s))
      Γ((PD.toBundleData.Z_open i).toScheme,
        PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s)) := by
  let : Algebra (PD.T_Z i) Γ((PD.toBundleData.Z_open i).toScheme,
      PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s)) :=
    ((PD.toBundleData.Z_open i).toScheme.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  have : IsProper (PD.toBundleData.b i) := PD.toBundleData.isProper_b i
  have : CompactSpace (PD.toBundleData.E i).toScheme :=
    QuasiCompact.compactSpace_of_compactSpace (PD.toBundleData.b i)
  have : IsClosedImmersion (PD.toBundleData.ι_Z_open i) :=
    PD.toBundleData.isClosedImmersion_ι_Z_open i
  have : CompactSpace (PD.toBundleData.Z_open i).toScheme :=
    QuasiCompact.compactSpace_of_compactSpace (PD.toBundleData.ι_Z_open i)
  have : QuasiSeparated (PD.toBundleData.ι_Z_open i ≫ PD.toBundleData.b i) := inferInstance
  have : QuasiSeparatedSpace (PD.toBundleData.Z_open i).toScheme :=
    quasiSeparatedSpace_of_quasiSeparated (PD.toBundleData.ι_Z_open i ≫ PD.toBundleData.b i)
  let t0 : PD.T_Z i := (PD.toBundleData.ι_Z_open i).appTop.hom (PD.projR i s)
  have : IsLocalization.Away ((RingEquiv.refl (PD.T_Z i)) t0)
      Γ((PD.toBundleData.Z_open i).toScheme, (PD.toBundleData.Z_open i).toScheme.basicOpen t0) :=
    isLocalization_basicOpen_of_qcqs isCompact_univ isQuasiSeparated_univ t0
  let eB : Γ((PD.toBundleData.Z_open i).toScheme,
        (PD.toBundleData.Z_open i).toScheme.basicOpen t0) ≃+*
      Γ((PD.toBundleData.Z_open i).toScheme,
        PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s)) :=
    ((PD.toBundleData.Z_open i).toScheme.presheaf.mapIso
      (eqToIso (PD.ι_Z_open_p_loc_preimage_basicOpen i s)).op).commRingCatIsoToRingEquiv
  refine isLocalization_away_of_ringEquiv t0 (RingEquiv.refl _) eB (fun r => ?_)
  change ((PD.toBundleData.Z_open i).toScheme.presheaf.map
        (eqToHom (PD.ι_Z_open_p_loc_preimage_basicOpen i s)).op)
      (((PD.toBundleData.Z_open i).toScheme.presheaf.map (homOfLE le_top).op) r) =
    ((PD.toBundleData.Z_open i).toScheme.presheaf.map (homOfLE le_top).op) r
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma p_loc_app_basicOpen_compat (i : Fin D.r) (s : PD.C i) :
    ((PD.p_loc i).app (PrimeSpectrum.basicOpen s)).hom.comp
      (((PD.Y i).presheaf.map (homOfLE le_top).op).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv.hom) =
    ((PD.toBundleData.E i).toScheme.presheaf.map (homOfLE le_top).op).hom.comp (PD.projR i) := by
  apply RingHom.ext; intro c
  have h1 : (PD.p_loc i).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv.hom c) =
      PD.projR i c :=
    congr_arg (fun φ => φ.hom c) (PD.p_loc_appTop i)
  have hnat : ((PD.p_loc i).app (PrimeSpectrum.basicOpen s)).hom
      (((PD.Y i).presheaf.map (homOfLE (le_top : PrimeSpectrum.basicOpen s ≤ ⊤)).op).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv.hom c)) =
      ((PD.toBundleData.E i).toScheme.presheaf.map (homOfLE le_top).op).hom
        ((PD.p_loc i).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv.hom c)) :=
    congr_arg (fun φ => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv.hom c))
      ((PD.p_loc i).naturality (homOfLE (le_top : PrimeSpectrum.basicOpen s ≤ ⊤)).op)
  exact hnat.trans (congr_arg _ h1)

lemma ι_loc_app_basicOpen_compat (i : Fin D.r) (s : PD.C i) :
    ((PD.ι_loc i).app (PrimeSpectrum.basicOpen s)).hom.comp
      (((PD.Y i).presheaf.map (homOfLE le_top).op).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv.hom) =
    (((D.U i).toScheme.presheaf.map (homOfLE le_top).op).hom.comp
      (D.U i).topIso.inv.hom).comp (PD.projA i) := by
  apply RingHom.ext; intro c
  have h1 : (D.U i).topIso.hom.hom
      ((PD.ι_loc i).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv.hom c)) =
      PD.projA i c :=
    congr_arg (fun φ => φ.hom c) (PD.ι_loc_appTop i)
  have h2 : (PD.ι_loc i).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv.hom c) =
      (D.U i).topIso.inv.hom (PD.projA i c) := by
    apply (ConcreteCategory.bijective_of_isIso (D.U i).topIso.hom).1
    change (D.U i).topIso.hom.hom _ = (D.U i).topIso.hom.hom _
    rw [h1]
    exact (congr_arg (fun φ => φ.hom (PD.projA i c)) (D.U i).topIso.inv_hom_id).symm
  have hnat : ((PD.ι_loc i).app (PrimeSpectrum.basicOpen s)).hom
      (((PD.Y i).presheaf.map (homOfLE (le_top : PrimeSpectrum.basicOpen s ≤ ⊤)).op).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv.hom c)) =
      ((D.U i).toScheme.presheaf.map (homOfLE le_top).op).hom
        ((PD.ι_loc i).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv.hom c)) :=
    congr_arg (fun φ => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv.hom c))
      ((PD.ι_loc i).naturality (homOfLE (le_top : PrimeSpectrum.basicOpen s ≤ ⊤)).op)
  exact hnat.trans (congr_arg _ h2)

/-- On every basic open `D(v_{c, α}) ⊆ Y_i`, `p_loc i` is an ISOMORPHISM! -/
lemma isIso_p_loc_restrict_v (i : Fin D.r) (c : PD.toBundleData.Col) (α : PD.toBundleData.Idx) :
    IsIso ((PD.p_loc i) ∣_ PrimeSpectrum.basicOpen (PD.vElem_C i c α)) := by
  let vB : PD.toBundleData.B i := MvPolynomial.X (Sum.inr (c, α))
  let vC : PD.C i := PD.vElem_C i c α
  let vR : PD.R_E i := PD.projR i vC
  let UC : (PD.Y i).Opens := PrimeSpectrum.basicOpen vC
  let UB : (Spec (CommRingCat.of (PD.toBundleData.B i))).Opens := PrimeSpectrum.basicOpen vB
  have hUC_aff : IsAffineOpen UC := by
    have heq : UC = (PD.Y i).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv.hom vC) :=
      (basicOpen_eq_of_affine (R := CommRingCat.of (PD.C i)) vC).symm
    rw [heq]
    exact (isAffineOpen_top (PD.Y i)).basicOpen _
  have : IsAffine UC.toScheme := hUC_aff
  have hpre_eq : PD.p_loc i ⁻¹ᵁ UC = PD.toBundleData.b i ⁻¹ᵁ UB := by
    have h1 : PD.toSpecB i ⁻¹ᵁ UB = UC := by
      ext y; rfl
    rw [← h1, ← PD.p_loc_comp_toSpecB i]
    rfl
  have hUB_aff : IsAffineOpen UB := by
    have heq : UB = (Spec (CommRingCat.of (PD.toBundleData.B i))).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of (PD.toBundleData.B i))).inv.hom vB) :=
      (basicOpen_eq_of_affine (R := CommRingCat.of (PD.toBundleData.B i)) vB).symm
    rw [heq]
    exact (isAffineOpen_top (Spec (CommRingCat.of (PD.toBundleData.B i)))).basicOpen _
  have : IsAffine UB.toScheme := hUB_aff
  have : IsClosedImmersion ((PD.toBundleData.b i) ∣_ UB) :=
    PD.toBundleData.b_morphismRestrict_v_isClosedImmersion i c α
  have : IsAffine (PD.toBundleData.b i ⁻¹ᵁ UB).toScheme :=
    isAffine_of_isAffineHom ((PD.toBundleData.b i) ∣_ UB)
  have : IsAffine (PD.p_loc i ⁻¹ᵁ UC).toScheme :=
    IsAffine.of_isIso (Scheme.isoOfEq (PD.toBundleData.E i).toScheme hpre_eq).hom
  -- Reduce to bijectivity of `(PD.p_loc i).app UC`!
  suffices hbij : Function.Bijective ((PD.p_loc i).app UC) by
    have hIsoUC : IsIso ((PD.p_loc i).app UC) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr hbij
    have hIsoTop : IsIso ((PD.p_loc i) ∣_ UC).appTop := by
      rw [morphismRestrict_appTop]
      have hIso1 : IsIso ((PD.p_loc i).app (UC.ι ''ᵁ ⊤)) := by
        rw [Scheme.Opens.ι_image_top]
        exact hIsoUC
      have hIso2 : IsIso ((PD.toBundleData.E i).toScheme.presheaf.map
          (eqToHom (image_morphismRestrict_preimage (PD.p_loc i) UC ⊤)).op) := by
        rw [eqToHom_op]
        infer_instance
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hIso1 hIso2
    have hnat := Scheme.toSpecΓ_naturality ((PD.p_loc i) ∣_ UC)
    have : IsIso ((PD.p_loc i ⁻¹ᵁ UC).toScheme.toSpecΓ ≫ Spec.map ((PD.p_loc i) ∣_ UC).appTop) :=
      inferInstance
    rw [← hnat] at this
    exact IsIso.of_isIso_comp_right ((PD.p_loc i) ∣_ UC) UC.toScheme.toSpecΓ
  -- Now prove bijectivity of `(PD.p_loc i).app UC` using `IsLocalization.Away`!
  let : Algebra (PD.C i) Γ(PD.Y i, UC) :=
    (((PD.Y i).presheaf.map (homOfLE le_top).op).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv.hom).toAlgebra
  have : IsLocalization.Away vC Γ(PD.Y i, UC) := PD.isLocalization_Y_basicOpen i vC
  let : Algebra (PD.R_E i) Γ((PD.toBundleData.E i).toScheme, PD.p_loc i ⁻¹ᵁ UC) :=
    ((PD.toBundleData.E i).toScheme.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  have : IsLocalization.Away vR Γ((PD.toBundleData.E i).toScheme, PD.p_loc i ⁻¹ᵁ UC) :=
    PD.isLocalization_E_basicOpen i vC
  have hcomp : ((PD.p_loc i).app UC).hom.comp (algebraMap (PD.C i) Γ(PD.Y i, UC)) =
      (algebraMap (PD.R_E i) Γ((PD.toBundleData.E i).toScheme, PD.p_loc i ⁻¹ᵁ UC)).comp
        (PD.projR i) :=
    PD.p_loc_app_basicOpen_compat i vC
  have hcomp_app : ∀ c0, ((PD.p_loc i).app UC).hom (algebraMap (PD.C i) Γ(PD.Y i, UC) c0) =
      algebraMap (PD.R_E i) Γ((PD.toBundleData.E i).toScheme, PD.p_loc i ⁻¹ᵁ UC)
        (PD.projR i c0) :=
    RingHom.congr_fun hcomp
  constructor
  · exact injective_of_isLocalization_away (PD.projR i) (PD.projR_injective i) vC
      ((PD.p_loc i).app UC).hom hcomp
  · intro x
    obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers vR) x
    obtain ⟨n, b, hnb⟩ := PD.toBundleData.exists_pow_v_mul_eq_bRingHom i c α r
    have hnb' : vR ^ n * r = PD.projR i (PD.B_to_C i b) := by
      change (PD.projR i (PD.vElem_C i c α)) ^ n * r = PD.toBundleData.bRingHom i b
      rw [PD.projR_vElem_C i c α]
      exact hnb
    let vk : Submonoid.powers vC := ⟨vC ^ (n + k), ⟨n + k, rfl⟩⟩
    let y : Γ(PD.Y i, UC) := IsLocalization.mk' Γ(PD.Y i, UC) (PD.B_to_C i b) vk
    refine ⟨y, ?_⟩
    have hu : IsUnit (algebraMap (PD.R_E i) Γ((PD.toBundleData.E i).toScheme, PD.p_loc i ⁻¹ᵁ UC)
        (vR ^ (n + k))) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit vR).pow _
    apply hu.mul_right_cancel
    have hy_spec : y * algebraMap (PD.C i) Γ(PD.Y i, UC) (vC ^ (n + k)) =
        algebraMap (PD.C i) Γ(PD.Y i, UC) (PD.B_to_C i b) := by
      have h0 := IsLocalization.mk'_spec' Γ(PD.Y i, UC) (PD.B_to_C i b) vk
      change algebraMap (PD.C i) Γ(PD.Y i, UC) (vC ^ (n + k)) * y = _ at h0
      rw [mul_comm]
      exact h0
    have hpy := congr_arg ((PD.p_loc i).app UC).hom hy_spec
    rw [map_mul, hcomp_app, hcomp_app, map_pow] at hpy
    change ((PD.p_loc i).app UC).hom y *
        algebraMap (PD.R_E i) Γ((PD.toBundleData.E i).toScheme, PD.p_loc i ⁻¹ᵁ UC)
          (vR ^ (n + k)) = _
    rw [hpy, ← hnb', map_mul, ← hx, pow_add, map_mul]
    ring

/-- Off `U_i` (equivalently off `Z_i`), `p_loc i` is injective on points. -/
lemma p_loc_inj_off_Z (i : Fin D.r) {e1 e2 : (PD.toBundleData.E i).toScheme}
    (heq : PD.p_loc i e1 = PD.p_loc i e2)
    (hoff : PD.p_loc i e1 ∉ Set.range (PD.ι_loc i)) : e1 = e2 := by
  rw [PD.mem_range_ι_loc_iff i] at hoff
  push Not at hoff
  obtain ⟨c, α, hmem⟩ := hoff
  let UC : (PD.Y i).Opens := PrimeSpectrum.basicOpen (PD.vElem_C i c α)
  have : IsIso ((PD.p_loc i) ∣_ UC) := PD.isIso_p_loc_restrict_v i c α
  have h1 : e1 ∈ PD.p_loc i ⁻¹ᵁ UC := hmem
  have h2 : e2 ∈ PD.p_loc i ⁻¹ᵁ UC := by change PD.p_loc i e2 ∈ UC; rw [← heq]; exact hmem
  have hsub : ((PD.p_loc i) ∣_ UC) ⟨e1, h1⟩ = ((PD.p_loc i) ∣_ UC) ⟨e2, h2⟩ := by
    apply Subtype.ext
    have h1' : UC.ι (((PD.p_loc i) ∣_ UC) ⟨e1, h1⟩) = PD.p_loc i e1 := by
      change (((PD.p_loc i) ∣_ UC) ≫ UC.ι) ⟨e1, h1⟩ = _
      rw [morphismRestrict_ι]; rfl
    have h2' : UC.ι (((PD.p_loc i) ∣_ UC) ⟨e2, h2⟩) = PD.p_loc i e2 := by
      change (((PD.p_loc i) ∣_ UC) ≫ UC.ι) ⟨e2, h2⟩ = _
      rw [morphismRestrict_ι]; rfl
    exact h1'.trans (heq.trans h2'.symm)
  have hsub_eq : (⟨e1, h1⟩ : (PD.p_loc i ⁻¹ᵁ UC).toScheme) = ⟨e2, h2⟩ :=
    (Scheme.Hom.homeomorph ((PD.p_loc i) ∣_ UC)).injective hsub
  exact congr_arg Subtype.val hsub_eq

/-! ### Sheaf Fiber-Product Identity on every open `W ⊆ Y_i` -/

lemma p_loc_app_basicOpen_injective (i : Fin D.r) (s : PD.C i) :
    Function.Injective ((PD.p_loc i).app (PrimeSpectrum.basicOpen s)) := by
  let : Algebra (PD.C i) Γ(PD.Y i, PrimeSpectrum.basicOpen s) :=
    (((PD.Y i).presheaf.map (homOfLE le_top).op).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv.hom).toAlgebra
  have : IsLocalization.Away s Γ(PD.Y i, PrimeSpectrum.basicOpen s) :=
    PD.isLocalization_Y_basicOpen i s
  let : Algebra (PD.R_E i) Γ((PD.toBundleData.E i).toScheme,
      PD.p_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s) :=
    ((PD.toBundleData.E i).toScheme.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  have : IsLocalization.Away (PD.projR i s)
      Γ((PD.toBundleData.E i).toScheme, PD.p_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s) :=
    PD.isLocalization_E_basicOpen i s
  exact injective_of_isLocalization_away (PD.projR i) (PD.projR_injective i) s
    ((PD.p_loc i).app (PrimeSpectrum.basicOpen s)).hom (PD.p_loc_app_basicOpen_compat i s)

/-- On ANY open `W ⊆ Y_i`, `(p_loc i).app W : Γ(Y_i, W) → Γ(E_i, p_loc i ⁻¹ W)` is injective! -/
lemma p_loc_app_injective (i : Fin D.r) (W : (PD.Y i).Opens) :
    Function.Injective ((PD.p_loc i).app W) := by
  intro s1 s2 hs
  let ι := { t : PD.C i // PrimeSpectrum.basicOpen t ≤ W }
  let U : ι → (PD.Y i).Opens := fun t => PrimeSpectrum.basicOpen t.1
  have hcover : W ≤ iSup U := by
    intro y hy
    obtain ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, hyt, htW⟩ :=
      (PrimeSpectrum.isBasis_basic_opens (R := PD.C i)).exists_subset_of_mem_open hy W.isOpen
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨t, htW⟩, hyt⟩
  refine (PD.Y i).sheaf.eq_of_locally_eq' U W (fun t => homOfLE t.2) hcover s1 s2 (fun t => ?_)
  apply PD.p_loc_app_basicOpen_injective i t.1
  have hnat1 : ((PD.p_loc i).app (PrimeSpectrum.basicOpen t.1)).hom
      (((PD.Y i).presheaf.map (homOfLE t.2).op).hom s1) =
      ((PD.toBundleData.E i).toScheme.presheaf.map
        (homOfLE (Scheme.Hom.preimage_mono (PD.p_loc i) t.2)).op).hom
        (((PD.p_loc i).app W).hom s1) :=
    congr_arg (fun φ => φ.hom s1) ((PD.p_loc i).naturality (homOfLE t.2).op)
  have hnat2 : ((PD.p_loc i).app (PrimeSpectrum.basicOpen t.1)).hom
      (((PD.Y i).presheaf.map (homOfLE t.2).op).hom s2) =
      ((PD.toBundleData.E i).toScheme.presheaf.map
        (homOfLE (Scheme.Hom.preimage_mono (PD.p_loc i) t.2)).op).hom
        (((PD.p_loc i).app W).hom s2) :=
    congr_arg (fun φ => φ.hom s2) ((PD.p_loc i).naturality (homOfLE t.2).op)
  exact hnat1.trans ((congr_arg _ hs).trans hnat2.symm)

lemma exists_of_compatible_sections_basicOpen (i : Fin D.r) (s : PD.C i)
    (r : Γ((PD.toBundleData.E i).toScheme, PD.p_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s))
    (a : Γ((D.U i).toScheme, PD.ι_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s))
    (hcompat : ((PD.toBundleData.ι_Z_open i).app (PD.p_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s)).hom r =
      ((PD.q i).appLE (PD.ι_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s)
        (PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ PrimeSpectrum.basicOpen s))
        (fun z hz => by
          change (PD.q i ≫ PD.ι_loc i) z ∈ PrimeSpectrum.basicOpen s
          rw [← PD.ι_Z_open_comp_p_loc i]
          exact hz)).hom a) :
    ∃ x : Γ(PD.Y i, PrimeSpectrum.basicOpen s),
      (PD.p_loc i).app (PrimeSpectrum.basicOpen s) x = r ∧
      (PD.ι_loc i).app (PrimeSpectrum.basicOpen s) x = a := by
  let W : (PD.Y i).Opens := PrimeSpectrum.basicOpen s
  let : Algebra (PD.C i) Γ(PD.Y i, W) :=
    (((PD.Y i).presheaf.map (homOfLE le_top).op).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (PD.C i))).inv.hom).toAlgebra
  have : IsLocalization.Away s Γ(PD.Y i, W) := PD.isLocalization_Y_basicOpen i s
  let : Algebra (PD.R_E i) Γ((PD.toBundleData.E i).toScheme, PD.p_loc i ⁻¹ᵁ W) :=
    ((PD.toBundleData.E i).toScheme.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  have : IsLocalization.Away (PD.projR i s)
      Γ((PD.toBundleData.E i).toScheme, PD.p_loc i ⁻¹ᵁ W) :=
    PD.isLocalization_E_basicOpen i s
  let : Algebra (PD.A_U i) Γ((D.U i).toScheme, PD.ι_loc i ⁻¹ᵁ W) :=
    (((D.U i).toScheme.presheaf.map (homOfLE le_top).op).hom.comp
      (D.U i).topIso.inv.hom).toAlgebra
  have : IsLocalization.Away (PD.projA i s) Γ((D.U i).toScheme, PD.ι_loc i ⁻¹ᵁ W) :=
    PD.isLocalization_U_basicOpen i s
  let : Algebra (PD.T_Z i) Γ((PD.toBundleData.Z_open i).toScheme,
      PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ W)) :=
    ((PD.toBundleData.Z_open i).toScheme.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  have : IsLocalization.Away ((PD.toBundleData.ι_Z_open i).appTop.hom (PD.projR i s))
      Γ((PD.toBundleData.Z_open i).toScheme,
        PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ W)) :=
    PD.isLocalization_Z_basicOpen i s
  have hcomm : (PD.toBundleData.ι_Z_open i).appTop.hom.comp (PD.projR i) =
      (PD.qRingHom i).comp (PD.projA i) :=
    RingHom.ext (PD.projR_compat i)
  have hfs : ((PD.toBundleData.ι_Z_open i).app (PD.p_loc i ⁻¹ᵁ W)).hom.comp
      (algebraMap (PD.R_E i) Γ((PD.toBundleData.E i).toScheme, PD.p_loc i ⁻¹ᵁ W)) =
      (algebraMap (PD.T_Z i) Γ((PD.toBundleData.Z_open i).toScheme,
        PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ W))).comp
        (PD.toBundleData.ι_Z_open i).appTop.hom := by
    apply RingHom.ext; intro r0
    have hnat := congr_arg (fun φ => φ.hom r0)
      ((PD.toBundleData.ι_Z_open i).naturality (homOfLE (le_top : PD.p_loc i ⁻¹ᵁ W ≤ ⊤)).op)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hnat
    exact hnat
  have hleW : PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ W) ≤ PD.q i ⁻¹ᵁ (PD.ι_loc i ⁻¹ᵁ W) :=
    fun z hz => by
      change (PD.q i ≫ PD.ι_loc i) z ∈ W
      rw [← PD.ι_Z_open_comp_p_loc i]
      exact hz
  have hgs : ((PD.q i).appLE (PD.ι_loc i ⁻¹ᵁ W)
        (PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ W)) hleW).hom.comp
      (algebraMap (PD.A_U i) Γ((D.U i).toScheme, PD.ι_loc i ⁻¹ᵁ W)) =
      (algebraMap (PD.T_Z i) Γ((PD.toBundleData.Z_open i).toScheme,
        PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ W))).comp (PD.qRingHom i) := by
    apply RingHom.ext; intro a0
    have h1 := congr_arg (fun φ => φ.hom a0) (PD.q_appTop i)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
    have hsq : (D.U i).toScheme.presheaf.map (homOfLE (le_top : PD.ι_loc i ⁻¹ᵁ W ≤ ⊤)).op ≫
        (PD.q i).appLE (PD.ι_loc i ⁻¹ᵁ W) (PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ W)) hleW =
        (PD.q i).appTop ≫ (PD.toBundleData.Z_open i).toScheme.presheaf.map
          (homOfLE (le_top : PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ W) ≤ ⊤)).op := by
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      exact (Scheme.Hom.appLE_map (PD.q i) le_rfl (homOfLE le_top).op).symm
    have hnat' := congr_arg (fun φ => φ.hom ((D.U i).topIso.inv.hom a0)) hsq
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hnat'
    change ((PD.q i).appLE _ _ _).hom
        (((D.U i).toScheme.presheaf.map (homOfLE le_top).op).hom ((D.U i).topIso.inv.hom a0)) =
      ((PD.toBundleData.Z_open i).toScheme.presheaf.map (homOfLE le_top).op).hom (PD.qRingHom i a0)
    rw [hnat']
    exact congr_arg _ h1
  exact (fiberProduct_away_bijective
    (PD.toBundleData.ι_Z_open i).appTop.hom (PD.qRingHom i)
    (PD.projR i) (PD.projA i) hcomm
    (fun _ _ hR _ => PD.projR_injective i hR)
    (fun r0 a0 h0 => ⟨⟨⟨r0, a0⟩, h0⟩, rfl, rfl⟩) s
    ((PD.p_loc i).app W).hom (PD.p_loc_app_basicOpen_compat i s)
    ((PD.ι_loc i).app W).hom (PD.ι_loc_app_basicOpen_compat i s)
    ((PD.toBundleData.ι_Z_open i).app (PD.p_loc i ⁻¹ᵁ W)).hom hfs
    ((PD.q i).appLE (PD.ι_loc i ⁻¹ᵁ W)
      (PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ W)) hleW).hom hgs).2 r a hcompat

/-- **Sheaf Fiber-Product Identity (existence):** on ANY open `W ⊆ Y_i`, any compatible pair
`(r, a)` of sections on `p_loc i ⁻¹ W ⊆ E_i` and `ι_loc i ⁻¹ W ⊆ U_i` arises from a (unique,
by `p_loc_app_injective`) section `x ∈ Γ(Y_i, W)`! -/
lemma exists_of_compatible_sections (i : Fin D.r) (W : (PD.Y i).Opens)
    (r : Γ((PD.toBundleData.E i).toScheme, PD.p_loc i ⁻¹ᵁ W))
    (a : Γ((D.U i).toScheme, PD.ι_loc i ⁻¹ᵁ W))
    (hcompat : ((PD.toBundleData.ι_Z_open i).app (PD.p_loc i ⁻¹ᵁ W)).hom r =
      ((PD.q i).appLE (PD.ι_loc i ⁻¹ᵁ W)
        (PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ W))
        (fun z hz => by
          change (PD.q i ≫ PD.ι_loc i) z ∈ W
          rw [← PD.ι_Z_open_comp_p_loc i]
          exact hz)).hom a) :
    ∃ x : Γ(PD.Y i, W),
      (PD.p_loc i).app W x = r ∧ (PD.ι_loc i).app W x = a := by
  let ι := { t : PD.C i // PrimeSpectrum.basicOpen t ≤ W }
  let U : ι → (PD.Y i).Opens := fun t => PrimeSpectrum.basicOpen t.1
  have hcover : W ≤ iSup U := by
    intro y hy
    obtain ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, hyt, htW⟩ :=
      (PrimeSpectrum.isBasis_basic_opens (R := PD.C i)).exists_subset_of_mem_open hy W.isOpen
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨t, htW⟩, hyt⟩
  have hloc : ∀ t : ι, ∃ x : Γ(PD.Y i, U t),
      (PD.p_loc i).app (U t) x =
        (PD.toBundleData.E i).toScheme.presheaf.map
          (homOfLE (Scheme.Hom.preimage_mono (PD.p_loc i) t.2)).op r ∧
      (PD.ι_loc i).app (U t) x =
        (D.U i).toScheme.presheaf.map
          (homOfLE (Scheme.Hom.preimage_mono (PD.ι_loc i) t.2)).op a := by
    intro t
    refine PD.exists_of_compatible_sections_basicOpen i t.1 _ _ ?_
    have hnat1 := congr_arg (fun φ => φ.hom r)
      ((PD.toBundleData.ι_Z_open i).naturality
        (homOfLE (Scheme.Hom.preimage_mono (PD.p_loc i) t.2)).op)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hnat1
    have hle_t : PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ U t) ≤
        PD.q i ⁻¹ᵁ (PD.ι_loc i ⁻¹ᵁ U t) := fun z hz => by
      change (PD.q i ≫ PD.ι_loc i) z ∈ U t
      rw [← PD.ι_Z_open_comp_p_loc i]
      exact hz
    have hle_W : PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ W) ≤
        PD.q i ⁻¹ᵁ (PD.ι_loc i ⁻¹ᵁ W) := fun z hz => by
      change (PD.q i ≫ PD.ι_loc i) z ∈ W
      rw [← PD.ι_Z_open_comp_p_loc i]
      exact hz
    have hsq : (D.U i).toScheme.presheaf.map
          (homOfLE (Scheme.Hom.preimage_mono (PD.ι_loc i) t.2)).op ≫
        (PD.q i).appLE (PD.ι_loc i ⁻¹ᵁ U t)
          (PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ U t)) hle_t =
        (PD.q i).appLE (PD.ι_loc i ⁻¹ᵁ W)
          (PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ W)) hle_W ≫
        (PD.toBundleData.Z_open i).toScheme.presheaf.map
          (homOfLE (Scheme.Hom.preimage_mono (PD.toBundleData.ι_Z_open i)
            (Scheme.Hom.preimage_mono (PD.p_loc i) t.2))).op := by
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
    have hnat2' := congr_arg (fun φ => φ.hom a) hsq
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hnat2'
    change ((PD.toBundleData.ι_Z_open i).app (PD.p_loc i ⁻¹ᵁ U t)).hom
        (((PD.toBundleData.E i).toScheme.presheaf.map _).hom r) =
      ((PD.q i).appLE _ _ _).hom (((D.U i).toScheme.presheaf.map _).hom a)
    rw [hnat1, hnat2']
    exact congr_arg ((PD.toBundleData.Z_open i).toScheme.presheaf.map
      (homOfLE (Scheme.Hom.preimage_mono (PD.toBundleData.ι_Z_open i)
        (Scheme.Hom.preimage_mono (PD.p_loc i) t.2))).op).hom hcompat
  choose sf hsf_r hsf_a using hloc
  have hsf_compat : TopCat.Presheaf.IsCompatible (PD.Y i).presheaf U sf := by
    intro t1 t2
    apply PD.p_loc_app_injective i (U t1 ⊓ U t2)
    have hnat1 := congr_arg (fun φ => φ.hom (sf t1))
      ((PD.p_loc i).naturality (TopologicalSpace.Opens.infLELeft (U t1) (U t2)).op)
    have hnat2 := congr_arg (fun φ => φ.hom (sf t2))
      ((PD.p_loc i).naturality (TopologicalSpace.Opens.infLERight (U t1) (U t2)).op)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hnat1 hnat2
    change ((PD.p_loc i).app (U t1 ⊓ U t2)).hom (((PD.Y i).presheaf.map _).hom (sf t1)) =
      ((PD.p_loc i).app (U t1 ⊓ U t2)).hom (((PD.Y i).presheaf.map _).hom (sf t2))
    rw [hnat1, hnat2]
    have hr1 : ((PD.p_loc i).app (U t1)).hom (sf t1) =
        ((PD.toBundleData.E i).toScheme.presheaf.map _).hom r := hsf_r t1
    have hr2 : ((PD.p_loc i).app (U t2)).hom (sf t2) =
        ((PD.toBundleData.E i).toScheme.presheaf.map _).hom r := hsf_r t2
    rw [hr1, hr2]
    have hcomp1 := congr_arg (fun φ => φ.hom r)
      ((PD.toBundleData.E i).toScheme.presheaf.map_comp
        (homOfLE (Scheme.Hom.preimage_mono (PD.p_loc i) t1.2)).op
        (homOfLE (Scheme.Hom.preimage_mono (PD.p_loc i) (inf_le_left : U t1 ⊓ U t2 ≤ U t1))).op)
    have hcomp2 := congr_arg (fun φ => φ.hom r)
      ((PD.toBundleData.E i).toScheme.presheaf.map_comp
        (homOfLE (Scheme.Hom.preimage_mono (PD.p_loc i) t2.2)).op
        (homOfLE (Scheme.Hom.preimage_mono (PD.p_loc i) (inf_le_right : U t1 ⊓ U t2 ≤ U t2))).op)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hcomp1 hcomp2
    exact hcomp1.symm.trans hcomp2
  obtain ⟨x, hx_res, -⟩ := (PD.Y i).sheaf.existsUnique_gluing' U W (fun t => homOfLE t.2) hcover sf hsf_compat
  refine ⟨x, ?_, ?_⟩
  · have hcoverE : PD.p_loc i ⁻¹ᵁ W ≤ iSup (fun t : ι => PD.p_loc i ⁻¹ᵁ U t) := by
      intro e he
      obtain ⟨t, ht⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcover he)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨t, ht⟩
    refine (PD.toBundleData.E i).toScheme.sheaf.eq_of_locally_eq'
      (fun t : ι => PD.p_loc i ⁻¹ᵁ U t) (PD.p_loc i ⁻¹ᵁ W)
      (fun t => homOfLE (Scheme.Hom.preimage_mono (PD.p_loc i) t.2)) hcoverE _ _ (fun t => ?_)
    have hnat : ((PD.p_loc i).app (U t)).hom (((PD.Y i).presheaf.map (homOfLE t.2).op).hom x) =
        ((PD.toBundleData.E i).toScheme.presheaf.map
          (homOfLE (Scheme.Hom.preimage_mono (PD.p_loc i) t.2)).op).hom
          (((PD.p_loc i).app W).hom x) :=
      congr_arg (fun φ => φ.hom x) ((PD.p_loc i).naturality (homOfLE t.2).op)
    have hres : ((PD.Y i).presheaf.map (homOfLE t.2).op).hom x = sf t := hx_res t
    exact hnat.symm.trans ((congr_arg ((PD.p_loc i).app (U t)).hom hres).trans (hsf_r t))
  · have hcoverU : PD.ι_loc i ⁻¹ᵁ W ≤ iSup (fun t : ι => PD.ι_loc i ⁻¹ᵁ U t) := by
      intro u hu
      obtain ⟨t, ht⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcover hu)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨t, ht⟩
    refine (D.U i).toScheme.sheaf.eq_of_locally_eq'
      (fun t : ι => PD.ι_loc i ⁻¹ᵁ U t) (PD.ι_loc i ⁻¹ᵁ W)
      (fun t => homOfLE (Scheme.Hom.preimage_mono (PD.ι_loc i) t.2)) hcoverU _ _ (fun t => ?_)
    have hnat : ((PD.ι_loc i).app (U t)).hom (((PD.Y i).presheaf.map (homOfLE t.2).op).hom x) =
        ((D.U i).toScheme.presheaf.map
          (homOfLE (Scheme.Hom.preimage_mono (PD.ι_loc i) t.2)).op).hom
          (((PD.ι_loc i).app W).hom x) :=
      congr_arg (fun φ => φ.hom x) ((PD.ι_loc i).naturality (homOfLE t.2).op)
    have hres : ((PD.Y i).presheaf.map (homOfLE t.2).op).hom x = sf t := hx_res t
    exact hnat.symm.trans ((congr_arg ((PD.ι_loc i).app (U t)).hom hres).trans (hsf_a t))

end PrimaryData

end MO514451

end Part4B

section Part5
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace MO514451

/-! ### Step 4 Helper Lemmas -/

section Step4Helpers

/-- Congruence for `Scheme.Hom.appLE` along an equality of morphisms. -/
lemma congr_appLE {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V (h ▸ e) := by
  subst h; rfl

/-- Applying `U.ι.appLE` to the open image `U.ι ''ᵁ V` is the identity on `Γ(U.toScheme, V)`. -/
lemma ι_appLE_image {S : Scheme.{u}} (U : S.Opens) (V : U.toScheme.Opens) :
    U.ι.appLE (U.ι ''ᵁ V) V (fun x hx => ⟨x, hx, rfl⟩) = 𝟙 Γ(U.toScheme, V) := by
  change U.ι.app (U.ι ''ᵁ V) ≫ U.toScheme.presheaf.map _ = 𝟙 Γ(U.toScheme, V)
  exact (congr_arg (· ≫ _) (Scheme.Opens.ι_app U (U.ι ''ᵁ V))).trans
    ((S.presheaf.map_comp _ _).symm.trans
      ((congr_arg S.presheaf.map (Subsingleton.elim _ _)).trans (S.presheaf.map_id _)))

/-- Underlying point of `(S.homOfLE h) x` is `x.1`. -/
lemma homOfLE_apply_val {S : Scheme.{u}} {U1 U2 : S.Opens} (h : U1 ≤ U2) (x : U1.toScheme) :
    ((S.homOfLE h) x).1 = x.1 :=
  congr_arg (fun m : U1.toScheme ⟶ S => m x) (Scheme.homOfLE_ι S h)

/-- If `α : X ⟶ Y` and `β : Y ⟶ X` are inverse morphisms of `PresheafedSpace CommRingCat`,
then `α.stalkMap x` is a local ring homomorphism for every `x : X`. -/
lemma isLocalHom_stalkMap_of_inv {X Y : PresheafedSpace.{u} CommRingCat.{u}}
    (α : X ⟶ Y) (β : Y ⟶ X) (hαβ : α ≫ β = 𝟙 X) (hβα : β ≫ α = 𝟙 Y) (x : X) :
    IsLocalHom (α.stalkMap x).hom := by
  have hx : β.base (α.base x) = x := congr_arg (fun ψ => ψ.base x) hαβ
  have h1 : α.stalkMap (β.base (α.base x)) ≫ β.stalkMap (α.base x) =
      eqToHom (show Y.presheaf.stalk (α.base (β.base (α.base x))) =
        Y.presheaf.stalk (α.base x) by rw [hx]) := by
    have h0 := (PresheafedSpace.stalkMap.comp β α (α.base x)).symm.trans
      (PresheafedSpace.stalkMap.congr_hom (β ≫ α) (𝟙 Y) hβα (α.base x))
    change α.stalkMap (β.base (α.base x)) ≫ β.stalkMap (α.base x) =
      eqToHom (show Y.presheaf.stalk (α.base (β.base (α.base x))) =
        Y.presheaf.stalk (α.base x) by rw [hx]) ≫ (𝟙 Y : Y ⟶ Y).stalkMap (α.base x) at h0
    rw [PresheafedSpace.stalkMap.id, Category.comp_id] at h0
    exact h0
  have h2 := PresheafedSpace.stalkMap.congr_point α (β.base (α.base x)) x hx
  let eY := eqToHom (show Y.presheaf.stalk (α.base x) =
    Y.presheaf.stalk (α.base (β.base (α.base x))) by rw [hx])
  let eX := eqToHom (show X.presheaf.stalk x =
    X.presheaf.stalk (β.base (α.base x)) by rw [hx])
  let g : X.presheaf.stalk x ⟶ Y.presheaf.stalk (α.base x) := eX ≫ β.stalkMap (α.base x)
  have hcomp : α.stalkMap x ≫ g = 𝟙 (Y.presheaf.stalk (α.base x)) := by
    have h4 : eY ≫ α.stalkMap (β.base (α.base x)) ≫ β.stalkMap (α.base x) =
        𝟙 (Y.presheaf.stalk (α.base x)) := by
      rw [h1, eqToHom_trans, eqToHom_refl]
    have h5 : α.stalkMap x ≫ eX = eY ≫ α.stalkMap (β.base (α.base x)) := by
      have h2' := congr_arg (fun f => eY ≫ f ≫ eX) h2
      simp only [Category.assoc] at h2'
      rw [eqToHom_trans, eqToHom_refl, Category.comp_id] at h2'
      rw [← Category.assoc eY, eqToHom_trans, eqToHom_refl, Category.id_comp] at h2'
      exact h2'.symm
    calc α.stalkMap x ≫ g
        = (α.stalkMap x ≫ eX) ≫ β.stalkMap (α.base x) := by rw [Category.assoc]
      _ = (eY ≫ α.stalkMap (β.base (α.base x))) ≫ β.stalkMap (α.base x) := by rw [h5]
      _ = eY ≫ α.stalkMap (β.base (α.base x)) ≫ β.stalkMap (α.base x) := by rw [Category.assoc]
      _ = 𝟙 _ := h4
  refine ⟨fun a ha => ?_⟩
  have hunit := ha.map g.hom
  have hga : g.hom ((α.stalkMap x).hom a) = a := congr_arg (fun φ => φ.hom a) hcomp
  rwa [hga] at hunit

/-- A scheme morphism that is surjective on points and injective on sections over every open
is an epimorphism in `Scheme`. -/
lemma epi_of_surjective_of_app_injective {E Y : Scheme.{u}} (p : E ⟶ Y)
    (hsurj : Function.Surjective p)
    (hinj : ∀ W : Y.Opens, Function.Injective (p.app W)) :
    Epi p := by
  constructor
  intro Z α β hαβ
  apply Scheme.Hom.ext'
  apply LocallyRingedSpace.Hom.ext'
  have hbase : α.toLRSHom.toHom.base = β.toLRSHom.toHom.base := by
    ext y
    obtain ⟨e, rfl⟩ := hsurj y
    exact congr_arg (fun f : E ⟶ Z => f e) hαβ
  refine PresheafedSpace.Hom.ext α.toLRSHom.toHom β.toLRSHom.toHom hbase ?_
  apply NatTrans.ext
  funext opW
  induction opW with | op W => ?_
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro s
  have hW_eq : α ⁻¹ᵁ W = β ⁻¹ᵁ W := by
    ext y; change α y ∈ W ↔ β y ∈ W
    rw [show α y = β y from congr_arg (fun f : Y.carrier ⟶ Z.carrier => f y) hbase]
  have hpre : p ⁻¹ᵁ (α ⁻¹ᵁ W) = p ⁻¹ᵁ (β ⁻¹ᵁ W) := congr_arg (p ⁻¹ᵁ ·) hW_eq
  have heq : (p ≫ α).app W = (p ≫ β).app W ≫ E.presheaf.map (eqToHom hpre).op :=
    Scheme.Hom.congr_app hαβ W
  have hnat : ((p.app (α ⁻¹ᵁ W)).hom ((α.app W).hom s)) =
      ((E.presheaf.map (eqToHom hpre).op).hom ((p.app (β ⁻¹ᵁ W)).hom ((β.app W).hom s))) :=
    congr_arg (fun φ => φ.hom s) heq
  have h3 := congr_arg (E.presheaf.map (eqToHom hpre.symm).op).hom hnat
  have hid : (E.presheaf.map (eqToHom hpre.symm).op).hom
      ((E.presheaf.map (eqToHom hpre).op).hom ((p.app (β ⁻¹ᵁ W)).hom ((β.app W).hom s))) =
      (p.app (β ⁻¹ᵁ W)).hom ((β.app W).hom s) :=
    congr_arg (fun φ => φ.hom ((p.app (β ⁻¹ᵁ W)).hom ((β.app W).hom s)))
      ((E.presheaf.map_comp (eqToHom hpre).op (eqToHom hpre.symm).op).symm.trans
        (by rw [← op_comp, eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]))
  rw [hid] at h3
  have hsq : Y.presheaf.map (eqToHom hW_eq.symm).op ≫ p.app (β ⁻¹ᵁ W) =
      p.app (α ⁻¹ᵁ W) ≫ E.presheaf.map (eqToHom hpre.symm).op := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE,
      Scheme.Hom.appLE_map]
  have hnat_inv : (p.app (β ⁻¹ᵁ W)).hom
      ((Y.presheaf.map (eqToHom hW_eq.symm).op).hom ((α.app W).hom s)) =
      (E.presheaf.map (eqToHom hpre.symm).op).hom ((p.app (α ⁻¹ᵁ W)).hom ((α.app W).hom s)) :=
    congr_arg (fun φ => φ.hom ((α.app W).hom s)) hsq
  have h4 : (p.app (β ⁻¹ᵁ W)).hom
      ((Y.presheaf.map (eqToHom hW_eq.symm).op).hom ((α.app W).hom s)) =
      (p.app (β ⁻¹ᵁ W)).hom ((β.app W).hom s) :=
    hnat_inv.trans h3
  have h5 : (Y.presheaf.map (eqToHom hW_eq.symm).op).hom ((α.app W).hom s) = (β.app W).hom s :=
    hinj (β ⁻¹ᵁ W) h4
  change (Y.presheaf.map _).hom ((α.app W).hom s) = (β.app W).hom s
  exact (congr_arg (fun m => (Y.presheaf.map m).hom ((α.app W).hom s)) (Subsingleton.elim _ _)).trans h5

/-- Canonical isomorphism `(U ⊓ V).toScheme ≅ pullback U.ι V.ι` for open subschemes `U, V` of `S`. -/
noncomputable def pullbackOpensIso {S : Scheme.{u}} (U V : S.Opens) :
    (U ⊓ V).toScheme ≅ pullback U.ι V.ι where
  hom := pullback.lift (S.homOfLE inf_le_left) (S.homOfLE inf_le_right)
    (by rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι])
  inv := IsOpenImmersion.lift (U ⊓ V).ι (pullback.fst U.ι V.ι ≫ U.ι) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    refine ⟨(pullback.fst U.ι V.ι x).2, ?_⟩
    have hcond : (pullback.fst U.ι V.ι ≫ U.ι) x = (pullback.snd U.ι V.ι ≫ V.ι) x :=
      congr_arg (fun f : pullback U.ι V.ι ⟶ S => f x) pullback.condition
    rw [hcond]
    exact (pullback.snd U.ι V.ι x).2)
  hom_inv_id := by
    rw [← cancel_mono (U ⊓ V).ι, Category.assoc, IsOpenImmersion.lift_fac,
      pullback.lift_fst_assoc, Scheme.homOfLE_ι, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [← cancel_mono U.ι, Category.assoc, Category.assoc, pullback.lift_fst_assoc,
        Scheme.homOfLE_ι, IsOpenImmersion.lift_fac, Category.id_comp]
    · rw [← cancel_mono V.ι, Category.assoc, Category.assoc, pullback.lift_snd_assoc,
        Scheme.homOfLE_ι, IsOpenImmersion.lift_fac, Category.id_comp, pullback.condition]

lemma pullbackOpensIso_hom_fst {S : Scheme.{u}} (U V : S.Opens) :
    (pullbackOpensIso U V).hom ≫ pullback.fst U.ι V.ι = S.homOfLE inf_le_left :=
  pullback.lift_fst _ _ _

/-- Compatibility of `app` along an open square `fi ≫ Ui.ι = Zi.ι ≫ f`, `fj ≫ Uj.ι = Zj.ι ≫ f`. -/
lemma open_square_compat_LHS {S T : Scheme.{u}} (f : T ⟶ S)
    (Ui Uj : S.Opens) (Zi Zj : T.Opens)
    (fi : Zi.toScheme ⟶ Ui.toScheme) (fj : Zj.toScheme ⟶ Uj.toScheme)
    (hsqi : fi ≫ Ui.ι = Zi.ι ≫ f) (hsqj : fj ≫ Uj.ι = Zj.ι ≫ f)
    (Vi : Ui.toScheme.Opens) (Vj : Uj.toScheme.Opens)
    (hE : Ui.ι ''ᵁ Vi = Uj.ι ''ᵁ Vj)
    (hZ : Zi.ι ''ᵁ (fi ⁻¹ᵁ Vi) = Zj.ι ''ᵁ (fj ⁻¹ᵁ Vj)) :
    S.presheaf.map (eqToHom hE).op ≫ fi.app Vi =
      fj.app Vj ≫ T.presheaf.map (eqToHom hZ).op := by
  have happ : ∀ (U : S.Opens) (Z : T.Opens) (φ : Z.toScheme ⟶ U.toScheme)
      (hsq : φ ≫ U.ι = Z.ι ≫ f) (V : U.toScheme.Opens),
      φ.app V = f.appLE (U.ι ''ᵁ V) (Z.ι ''ᵁ (φ ⁻¹ᵁ V))
        (by
          rintro _ ⟨z, hz, rfl⟩
          refine ⟨φ z, hz, ?_⟩
          change (φ ≫ U.ι) z = (Z.ι ≫ f) z
          rw [hsq]) := by
    intro U Z φ hsq V
    have hle : φ ⁻¹ᵁ V ≤ (φ ≫ U.ι) ⁻¹ᵁ (U.ι ''ᵁ V) := fun z hz => ⟨φ z, hz, rfl⟩
    have hl : (φ ≫ U.ι).appLE (U.ι ''ᵁ V) (φ ⁻¹ᵁ V) hle = φ.app V :=
      (Scheme.Hom.appLE_comp_appLE φ U.ι (U.ι ''ᵁ V) V (φ ⁻¹ᵁ V)
        (fun e he => ⟨e, he, rfl⟩) le_rfl).symm.trans
        ((congr_arg (· ≫ _) (ι_appLE_image U V)).trans
          ((Category.id_comp _).trans (Scheme.Hom.app_eq_appLE φ (U := V)).symm))
    have hle_Z : Z.ι ''ᵁ (φ ⁻¹ᵁ V) ≤ f ⁻¹ᵁ (U.ι ''ᵁ V) := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨φ z, hz, ?_⟩
      change (φ ≫ U.ι) z = (Z.ι ≫ f) z
      rw [hsq]
    have hr : (Z.ι ≫ f).appLE (U.ι ''ᵁ V) (φ ⁻¹ᵁ V) (by rw [← hsq]; exact hle) =
        f.appLE (U.ι ''ᵁ V) (Z.ι ''ᵁ (φ ⁻¹ᵁ V)) hle_Z :=
      (Scheme.Hom.appLE_comp_appLE Z.ι f (U.ι ''ᵁ V) (Z.ι ''ᵁ (φ ⁻¹ᵁ V)) (φ ⁻¹ᵁ V)
        hle_Z (fun z hz => ⟨z, hz, rfl⟩)).symm.trans
        ((congr_arg (_ ≫ ·) (ι_appLE_image Z (φ ⁻¹ᵁ V))).trans (Category.comp_id _))
    exact hl.symm.trans ((congr_appLE hsq _ _ _).trans hr)
  rw [happ Ui Zi fi hsqi Vi, happ Uj Zj fj hsqj Vj]
  exact (Scheme.Hom.map_appLE f _ (eqToHom hE).op).trans
    (Scheme.Hom.appLE_map f _ (eqToHom hZ).op).symm

/-- Compatibility of `app` on a commutative square `ιZ ≫ p = q ≫ ι`. -/
lemma square_app_compat {Z E U Y : Scheme.{u}}
    (ιZ : Z ⟶ E) (p : E ⟶ Y) (q : Z ⟶ U) (ι : U ⟶ Y) (hsq : ιZ ≫ p = q ≫ ι)
    (W : Y.Opens) (hle : ιZ ⁻¹ᵁ (p ⁻¹ᵁ W) ≤ q ⁻¹ᵁ (ι ⁻¹ᵁ W)) :
    p.app W ≫ ιZ.app (p ⁻¹ᵁ W) = ι.app W ≫ q.appLE (ι ⁻¹ᵁ W) (ιZ ⁻¹ᵁ (p ⁻¹ᵁ W)) hle := by
  have h1 : (ιZ ≫ p).appLE W (ιZ ⁻¹ᵁ (p ⁻¹ᵁ W)) le_rfl = p.app W ≫ ιZ.app (p ⁻¹ᵁ W) := by
    rw [← Scheme.Hom.appLE_comp_appLE ιZ p W (p ⁻¹ᵁ W) _ le_rfl le_rfl,
      ← Scheme.Hom.app_eq_appLE, ← Scheme.Hom.app_eq_appLE]
  have h2 : (q ≫ ι).appLE W (ιZ ⁻¹ᵁ (p ⁻¹ᵁ W)) hle =
      ι.app W ≫ q.appLE (ι ⁻¹ᵁ W) (ιZ ⁻¹ᵁ (p ⁻¹ᵁ W)) hle := by
    rw [← Scheme.Hom.appLE_comp_appLE q ι W (ι ⁻¹ᵁ W) _ le_rfl hle, ← Scheme.Hom.app_eq_appLE]
  exact h1.symm.trans ((congr_appLE hsq W (ιZ ⁻¹ᵁ (p ⁻¹ᵁ W)) le_rfl).trans h2)

/-- Compatibility of `appLE` on two opens `Zi, Zj` of `Zbar` with morphisms `qi : Zi → Ui`,
`qj : Zj → Uj` into opens of `X` that agree on `Zi ⊓ Zj`. -/
lemma open_agree_compat_RHS {X Zbar : Scheme.{u}}
    (Ui Uj : X.Opens) (Zi Zj : Zbar.Opens)
    (qi : Zi.toScheme ⟶ Ui.toScheme) (qj : Zj.toScheme ⟶ Uj.toScheme)
    (hagree : Zbar.homOfLE (inf_le_left : Zi ⊓ Zj ≤ Zi) ≫ qi ≫ Ui.ι =
      Zbar.homOfLE (inf_le_right : Zi ⊓ Zj ≤ Zj) ≫ qj ≫ Uj.ι)
    (Vi : Ui.toScheme.Opens) (Vj : Uj.toScheme.Opens)
    (Wi : Zi.toScheme.Opens) (Wj : Zj.toScheme.Opens)
    (hle_i : Wi ≤ qi ⁻¹ᵁ Vi) (hle_j : Wj ≤ qj ⁻¹ᵁ Vj)
    (hU : Ui.ι ''ᵁ Vi = Uj.ι ''ᵁ Vj)
    (hZ : Zi.ι ''ᵁ Wi = Zj.ι ''ᵁ Wj) :
    X.presheaf.map (eqToHom hU).op ≫ qi.appLE Vi Wi hle_i =
      qj.appLE Vj Wj hle_j ≫ Zbar.presheaf.map (eqToHom hZ).op := by
  let UZ : Zbar.Opens := Zi.ι ''ᵁ Wi
  have hUZ_le_i : UZ ≤ Zi := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hUZ_le_j : UZ ≤ Zj := by
    intro z hz
    have hz' : z ∈ Zj.ι ''ᵁ Wj := hZ ▸ hz
    obtain ⟨zj, _, rfl⟩ := hz'
    exact zj.2
  let UZ_inf : (Zi ⊓ Zj).toScheme.Opens := (Zi ⊓ Zj).ι ⁻¹ᵁ UZ
  have hUZ_img : (Zi ⊓ Zj).ι ''ᵁ UZ_inf = UZ := by
    ext z; constructor
    · rintro ⟨_, hz, rfl⟩; exact hz
    · intro hz; exact ⟨⟨z, hUZ_le_i hz, hUZ_le_j hz⟩, hz, rfl⟩
  have hhom_L : ∀ z : (Zi ⊓ Zj).toScheme,
      Zbar.homOfLE (inf_le_left : Zi ⊓ Zj ≤ Zi) z = ⟨z.1, z.2.1⟩ :=
    fun z => Subtype.ext (homOfLE_apply_val _ z)
  have hhom_R : ∀ z : (Zi ⊓ Zj).toScheme,
      Zbar.homOfLE (inf_le_right : Zi ⊓ Zj ≤ Zj) z = ⟨z.1, z.2.2⟩ :=
    fun z => Subtype.ext (homOfLE_apply_val _ z)
  have hle_inf_L : UZ_inf ≤ (Zbar.homOfLE (inf_le_left : Zi ⊓ Zj ≤ Zi) ≫ qi ≫ Ui.ι) ⁻¹ᵁ (Ui.ι ''ᵁ Vi) := by
    rintro z ⟨zi, hzi', heq⟩
    have hz_eq : zi = ⟨z.1, z.2.1⟩ := Subtype.ext heq
    refine ⟨qi ⟨z.1, z.2.1⟩, hle_i (hz_eq ▸ hzi'), ?_⟩
    change Ui.ι (qi ⟨z.1, z.2.1⟩) = Ui.ι (qi (Zbar.homOfLE _ z))
    rw [hhom_L z]
  have hq_inf_L : (Zbar.homOfLE (inf_le_left : Zi ⊓ Zj ≤ Zi) ≫ qi ≫ Ui.ι).appLE
        (Ui.ι ''ᵁ Vi) UZ_inf hle_inf_L =
      qi.appLE Vi Wi hle_i ≫ Zbar.presheaf.map (eqToHom hUZ_img).op := by
    have hstep1 : (qi ≫ Ui.ι).appLE (Ui.ι ''ᵁ Vi) Wi (fun z hz => ⟨qi z, hle_i hz, rfl⟩) =
        qi.appLE Vi Wi hle_i :=
      (Scheme.Hom.appLE_comp_appLE qi Ui.ι (Ui.ι ''ᵁ Vi) Vi Wi
        (fun u hu => ⟨u, hu, rfl⟩) hle_i).symm.trans
        ((congr_arg (· ≫ _) (ι_appLE_image Ui Vi)).trans (Category.id_comp _))
    have hle_hom : UZ_inf ≤ Zbar.homOfLE (inf_le_left : Zi ⊓ Zj ≤ Zi) ⁻¹ᵁ Wi := by
      rintro z ⟨zi, hzi', heq⟩
      have hz_eq : zi = ⟨z.1, z.2.1⟩ := Subtype.ext heq
      have hmem : Zbar.homOfLE (inf_le_left : Zi ⊓ Zj ≤ Zi) z ∈ Wi :=
        (hhom_L z).symm ▸ (hz_eq ▸ hzi')
      exact hmem
    have hstep2 : (Zbar.homOfLE (inf_le_left : Zi ⊓ Zj ≤ Zi)).appLE Wi UZ_inf hle_hom =
        Zbar.presheaf.map (eqToHom hUZ_img).op := by
      change (Zbar.homOfLE _).app _ ≫ (Zi ⊓ Zj).toScheme.presheaf.map _ = _
      exact (congr_arg (· ≫ _) (Scheme.homOfLE_app _ _)).trans
        ((Zbar.presheaf.map_comp _ _).symm.trans
          (congr_arg Zbar.presheaf.map (Subsingleton.elim _ _)))
    exact (Scheme.Hom.appLE_comp_appLE (Zbar.homOfLE inf_le_left) (qi ≫ Ui.ι)
      (Ui.ι ''ᵁ Vi) Wi UZ_inf (fun z hz => ⟨qi z, hle_i hz, rfl⟩) hle_hom).symm.trans
      (congr_arg₂ (· ≫ ·) hstep1 hstep2)
  have hle_inf_R : UZ_inf ≤ (Zbar.homOfLE (inf_le_right : Zi ⊓ Zj ≤ Zj) ≫ qj ≫ Uj.ι) ⁻¹ᵁ (Uj.ι ''ᵁ Vj) := by
    rintro z hz
    have hz' : z.1 ∈ Zj.ι ''ᵁ Wj := hZ ▸ hz
    obtain ⟨zj, hzj', heq⟩ := hz'
    have hz_eq : zj = ⟨z.1, z.2.2⟩ := Subtype.ext heq
    refine ⟨qj ⟨z.1, z.2.2⟩, hle_j (hz_eq ▸ hzj'), ?_⟩
    change Uj.ι (qj ⟨z.1, z.2.2⟩) = Uj.ι (qj (Zbar.homOfLE _ z))
    rw [hhom_R z]
  have hq_inf_R : (Zbar.homOfLE (inf_le_right : Zi ⊓ Zj ≤ Zj) ≫ qj ≫ Uj.ι).appLE
        (Uj.ι ''ᵁ Vj) UZ_inf hle_inf_R =
      qj.appLE Vj Wj hle_j ≫ Zbar.presheaf.map (eqToHom (hUZ_img.trans hZ)).op := by
    have hstep1 : (qj ≫ Uj.ι).appLE (Uj.ι ''ᵁ Vj) Wj (fun z hz => ⟨qj z, hle_j hz, rfl⟩) =
        qj.appLE Vj Wj hle_j :=
      (Scheme.Hom.appLE_comp_appLE qj Uj.ι (Uj.ι ''ᵁ Vj) Vj Wj
        (fun u hu => ⟨u, hu, rfl⟩) hle_j).symm.trans
        ((congr_arg (· ≫ _) (ι_appLE_image Uj Vj)).trans (Category.id_comp _))
    have hle_hom : UZ_inf ≤ Zbar.homOfLE (inf_le_right : Zi ⊓ Zj ≤ Zj) ⁻¹ᵁ Wj := by
      rintro z hz
      have hz' : z.1 ∈ Zj.ι ''ᵁ Wj := hZ ▸ hz
      obtain ⟨zj, hzj', heq⟩ := hz'
      have hz_eq : zj = ⟨z.1, z.2.2⟩ := Subtype.ext heq
      have hmem : Zbar.homOfLE (inf_le_right : Zi ⊓ Zj ≤ Zj) z ∈ Wj :=
        (hhom_R z).symm ▸ (hz_eq ▸ hzj')
      exact hmem
    have hstep2 : (Zbar.homOfLE (inf_le_right : Zi ⊓ Zj ≤ Zj)).appLE Wj UZ_inf hle_hom =
        Zbar.presheaf.map (eqToHom (hUZ_img.trans hZ)).op := by
      change (Zbar.homOfLE _).app _ ≫ (Zi ⊓ Zj).toScheme.presheaf.map _ = _
      exact (congr_arg (· ≫ _) (Scheme.homOfLE_app _ _)).trans
        ((Zbar.presheaf.map_comp _ _).symm.trans
          (congr_arg Zbar.presheaf.map (Subsingleton.elim _ _)))
    exact (Scheme.Hom.appLE_comp_appLE (Zbar.homOfLE inf_le_right) (qj ≫ Uj.ι)
      (Uj.ι ''ᵁ Vj) Wj UZ_inf (fun z hz => ⟨qj z, hle_j hz, rfl⟩) hle_hom).symm.trans
      (congr_arg₂ (· ≫ ·) hstep1 hstep2)
  let mZ : Γ(Zbar, UZ) ⟶ Γ(Zbar, (Zi ⊓ Zj).ι ''ᵁ UZ_inf) :=
    Zbar.presheaf.map (eqToHom hUZ_img).op
  have hIsoZ : IsIso mZ := by dsimp only [mZ]; rw [eqToHom_op]; infer_instance
  apply (cancel_mono mZ).mp
  let mU := X.presheaf.map (eqToHom hU).op
  let mZ_eq := Zbar.presheaf.map (eqToHom hZ).op
  have hle_inf_L_j : UZ_inf ≤ (Zbar.homOfLE (inf_le_left : Zi ⊓ Zj ≤ Zi) ≫ qi ≫ Ui.ι) ⁻¹ᵁ
      (Uj.ι ''ᵁ Vj) := hU ▸ hle_inf_L
  have h1 : (mU ≫ qi.appLE Vi Wi hle_i) ≫ mZ = mU ≫ (qi.appLE Vi Wi hle_i ≫ mZ) :=
    Category.assoc mU (qi.appLE Vi Wi hle_i) mZ
  have h2 : mU ≫ (qi.appLE Vi Wi hle_i ≫ mZ) =
      mU ≫ (Zbar.homOfLE inf_le_left ≫ qi ≫ Ui.ι).appLE (Ui.ι ''ᵁ Vi) UZ_inf hle_inf_L :=
    congr_arg (mU ≫ ·) hq_inf_L.symm
  have h3 : mU ≫ (Zbar.homOfLE inf_le_left ≫ qi ≫ Ui.ι).appLE (Ui.ι ''ᵁ Vi) UZ_inf hle_inf_L =
      (Zbar.homOfLE inf_le_left ≫ qi ≫ Ui.ι).appLE (Uj.ι ''ᵁ Vj) UZ_inf hle_inf_L_j :=
    Scheme.Hom.map_appLE _ hle_inf_L (eqToHom hU).op
  have h4 : (Zbar.homOfLE inf_le_left ≫ qi ≫ Ui.ι).appLE (Uj.ι ''ᵁ Vj) UZ_inf hle_inf_L_j =
      (Zbar.homOfLE inf_le_right ≫ qj ≫ Uj.ι).appLE (Uj.ι ''ᵁ Vj) UZ_inf hle_inf_R :=
    congr_appLE hagree (Uj.ι ''ᵁ Vj) UZ_inf hle_inf_L_j
  have h5 : (Zbar.homOfLE inf_le_right ≫ qj ≫ Uj.ι).appLE (Uj.ι ''ᵁ Vj) UZ_inf hle_inf_R =
      qj.appLE Vj Wj hle_j ≫ Zbar.presheaf.map (eqToHom (hUZ_img.trans hZ)).op := hq_inf_R
  have h6 : qj.appLE Vj Wj hle_j ≫ Zbar.presheaf.map (eqToHom (hUZ_img.trans hZ)).op =
      (qj.appLE Vj Wj hle_j ≫ mZ_eq) ≫ mZ :=
    (congr_arg (qj.appLE Vj Wj hle_j ≫ ·)
      ((congr_arg Zbar.presheaf.map (Subsingleton.elim _ _)).trans
        (Zbar.presheaf.map_comp (eqToHom hZ).op (eqToHom hUZ_img).op))).trans
      (Category.assoc (qj.appLE Vj Wj hle_j) mZ_eq mZ).symm
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

/-- Pure `CommRingCat` diagram chase for section compatibility across two charts. -/
lemma diagram_compat {R0 R1 R2 R3 R4 R5 R6 : CommRingCat.{u}}
    (pj : R0 ⟶ R1) (mE : R1 ⟶ R2) (ιZi : R2 ⟶ R3)
    (ιj : R0 ⟶ R4) (mU : R4 ⟶ R5) (qi : R5 ⟶ R3)
    (ιZj : R1 ⟶ R6) (qj : R4 ⟶ R6) (mZ : R6 ⟶ R3)
    (hLHS : mE ≫ ιZi = ιZj ≫ mZ)
    (hRHS : mU ≫ qi = qj ≫ mZ)
    (hsq : pj ≫ ιZj = ιj ≫ qj) (s : R0) :
    ιZi.hom (mE.hom (pj.hom s)) = qi.hom (mU.hom (ιj.hom s)) := by
  have htot : pj ≫ mE ≫ ιZi = ιj ≫ mU ≫ qi := by
    rw [hLHS, hRHS, ← Category.assoc, hsq, Category.assoc]
  exact congr_arg (fun φ => φ.hom s) htot

end Step4Helpers

/-! ### Section 5: Canonical Gluing of `Y_i` into the Integral Separated Variety `Y` -/

namespace PrimaryData

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
variable {D : CoverData k X f}

/-- Open overlap `U_i ∩ U_j` inside `U_i`. -/
noncomputable def U_ij (_PD : PrimaryData D) (i j : Fin D.r) : (D.U i).toScheme.Opens :=
  (D.U i).ι ⁻¹ᵁ D.U j

/-- Canonical open-subscheme isomorphism `U_ij i j ⟶ U_ij j i` inside `X`. -/
noncomputable def u_ij (PD : PrimaryData D) (i j : Fin D.r) :
    (PD.U_ij i j).toScheme ⟶ (PD.U_ij j i).toScheme :=
  IsOpenImmersion.lift ((PD.U_ij j i).ι ≫ (D.U j).ι)
    ((PD.U_ij i j).ι ≫ (D.U i).ι)
    (by
      rintro _ ⟨⟨⟨x, hxi⟩, hxj⟩, rfl⟩
      exact ⟨⟨⟨x, hxj⟩, hxi⟩, rfl⟩)

/-- Finite open cover of `X` by `{ D.U i }`. -/
noncomputable def covX (_PD : PrimaryData D) : X.OpenCover where
  I₀ := ULift.{u} (Fin D.r)
  X i := (D.U i.down).toScheme
  f i := (D.U i.down).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun _ => by dsimp; infer_instance⟩
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (by rw [D.hU_cover]; trivial : x ∈ iSup D.U)
    exact ⟨⟨i⟩, ⟨x, hi⟩, rfl⟩

variable (PD : PrimaryData D)

/-! #### 5.1 Epimorphism property of restrictions of `p_loc i` -/

lemma epi_p_loc_restrict (i : Fin D.r) (W : (PD.Y i).Opens) :
    Epi ((PD.p_loc i) ∣_ W) := by
  refine epi_of_surjective_of_app_injective ((PD.p_loc i) ∣_ W) ?_ ?_
  · rintro ⟨y, hy⟩
    obtain ⟨e, he⟩ := (PD.surjective_p_loc i).surj y
    refine ⟨⟨e, by change PD.p_loc i e ∈ W; rw [he]; exact hy⟩, Subtype.ext ?_⟩
    change (((PD.p_loc i) ∣_ W) ≫ W.ι) ⟨e, _⟩ = y
    rw [morphismRestrict_ι]; exact he
  · intro V s1 s2 hs
    rw [morphismRestrict_app] at hs
    have hIso : IsIso ((PD.toBundleData.E i).toScheme.presheaf.map
        (eqToHom (image_morphismRestrict_preimage (PD.p_loc i) W V)).op) := by
      rw [eqToHom_op]; infer_instance
    have hs1 : ((PD.toBundleData.E i).toScheme.presheaf.map
          (eqToHom (image_morphismRestrict_preimage (PD.p_loc i) W V)).op)
        (((PD.p_loc i).app (W.ι ''ᵁ V)) s1) =
      ((PD.toBundleData.E i).toScheme.presheaf.map
          (eqToHom (image_morphismRestrict_preimage (PD.p_loc i) W V)).op)
        (((PD.p_loc i).app (W.ι ''ᵁ V)) s2) := hs
    have hs' : ((PD.p_loc i).app (W.ι ''ᵁ V)) s1 = ((PD.p_loc i).app (W.ι ''ᵁ V)) s2 :=
      (ConcreteCategory.bijective_of_isIso
        ((PD.toBundleData.E i).toScheme.presheaf.map
          (eqToHom (image_morphismRestrict_preimage (PD.p_loc i) W V)).op)).1 hs1
    exact PD.p_loc_app_injective i (W.ι ''ᵁ V) hs'

/-! #### 5.2 Saturated overlaps `Y_ij i j ⊆ Y_i` -/

/-- Open overlap `E_i ∩ E_j` inside `E_i`. -/
noncomputable def E_ij (i j : Fin D.r) : (PD.toBundleData.E i).toScheme.Opens :=
  (PD.toBundleData.E i).ι ⁻¹ᵁ PD.toBundleData.E j

/-- Canonical open-subscheme isomorphism `E_ij i j ⟶ E_ij j i` inside `Vbar`. -/
noncomputable def e_ij (i j : Fin D.r) :
    (PD.E_ij i j).toScheme ⟶ (PD.E_ij j i).toScheme :=
  IsOpenImmersion.lift ((PD.E_ij j i).ι ≫ (PD.toBundleData.E j).ι)
    ((PD.E_ij i j).ι ≫ (PD.toBundleData.E i).ι)
    (by
      rintro _ ⟨⟨⟨v, hvi⟩, hvj⟩, rfl⟩
      exact ⟨⟨⟨v, hvj⟩, hvi⟩, rfl⟩)

lemma e_ij_comp (i j : Fin D.r) :
    PD.e_ij i j ≫ (PD.E_ij j i).ι ≫ (PD.toBundleData.E j).ι =
      (PD.E_ij i j).ι ≫ (PD.toBundleData.E i).ι :=
  IsOpenImmersion.lift_fac _ _ _

lemma e_ij_apply (i j : Fin D.r) (e : (PD.E_ij i j).toScheme) :
    PD.e_ij i j e = ⟨⟨e.1.1, e.2⟩, e.1.2⟩ := by
  apply Subtype.ext; apply Subtype.ext
  exact congr_arg (fun m => m e) (PD.e_ij_comp i j)

lemma u_ij_comp (i j : Fin D.r) :
    PD.u_ij i j ≫ (PD.U_ij j i).ι ≫ (D.U j).ι =
      (PD.U_ij i j).ι ≫ (D.U i).ι :=
  IsOpenImmersion.lift_fac _ _ _

lemma u_ij_apply (i j : Fin D.r) (u : (PD.U_ij i j).toScheme) :
    PD.u_ij i j u = ⟨⟨u.1.1, u.2⟩, u.1.2⟩ := by
  apply Subtype.ext; apply Subtype.ext
  exact congr_arg (fun m => m u) (PD.u_ij_comp i j)

section SeparatedGluing

variable [IsSeparated f]

/-- `E_ij i j` is saturated with respect to `p_loc i`. -/
lemma E_ij_saturated (i j : Fin D.r) {e1 e2 : (PD.toBundleData.E i).toScheme}
    (heq : PD.p_loc i e1 = PD.p_loc i e2) (h1 : e1 ∈ PD.E_ij i j) :
    e2 ∈ PD.E_ij i j := by
  by_cases hoff : PD.p_loc i e1 ∈ Set.range (PD.ι_loc i)
  · have h1Z : e1 ∈ Set.range (PD.toBundleData.ι_Z_open i) := by
      rw [← PD.p_loc_preimage_range_ι_loc i]; exact hoff
    have h2Z : e2 ∈ Set.range (PD.toBundleData.ι_Z_open i) := by
      rw [← PD.p_loc_preimage_range_ι_loc i]
      change PD.p_loc i e2 ∈ Set.range (PD.ι_loc i); rw [← heq]; exact hoff
    obtain ⟨z1, rfl⟩ := h1Z
    obtain ⟨z2, rfl⟩ := h2Z
    have hq_eq : PD.q i z1 = PD.q i z2 := by
      apply (PD.isClosedImmersion_ι_loc i).isClosedEmbedding.injective
      have hl : PD.ι_loc i (PD.q i z1) = PD.p_loc i (PD.toBundleData.ι_Z_open i z1) := by
        change (PD.q i ≫ PD.ι_loc i) z1 = (PD.toBundleData.ι_Z_open i ≫ PD.p_loc i) z1
        rw [PD.ι_Z_open_comp_p_loc i]
      have hr : PD.ι_loc i (PD.q i z2) = PD.p_loc i (PD.toBundleData.ι_Z_open i z2) := by
        change (PD.q i ≫ PD.ι_loc i) z2 = (PD.toBundleData.ι_Z_open i ≫ PD.p_loc i) z2
        rw [PD.ι_Z_open_comp_p_loc i]
      rw [hl, hr, heq]
    have hz1_Zj : z1.1 ∈ PD.toBundleData.Z_open j := by
      have hpre := PD.toBundleData.ι_Z_preimage_E j
      have hmem : PD.toBundleData.ι_Z z1.1 ∈ PD.toBundleData.E j := by
        have hEq : (PD.toBundleData.E i).ι (PD.toBundleData.ι_Z_open i z1) =
            PD.toBundleData.ι_Z z1.1 := by
          change (PD.toBundleData.ι_Z_open i ≫ (PD.toBundleData.E i).ι) z1 =
            ((PD.toBundleData.Z_open i).ι ≫ PD.toBundleData.ι_Z) z1
          rw [PD.toBundleData.ι_Z_open_ι i]
        rw [← hEq]; exact h1
      change z1.1 ∈ PD.toBundleData.ι_Z ⁻¹ᵁ PD.toBundleData.E j at hmem
      rwa [hpre] at hmem
    have hu1_Uj : (D.U i).ι (PD.q i z1) ∈ D.U j := by
      have h := PD.q_preimage_U_inf j i
      change z1 ∈ PD.q i ⁻¹ᵁ ((D.U i).ι ⁻¹ᵁ D.U j)
      rw [h]
      exact hz1_Zj
    have hz2_Zj : z2.1 ∈ PD.toBundleData.Z_open j := by
      have h := PD.q_preimage_U_inf j i
      change z2 ∈ (PD.toBundleData.Z_open i).ι ⁻¹ᵁ PD.toBundleData.Z_open j
      rw [← h]
      change (D.U i).ι (PD.q i z2) ∈ D.U j
      rw [← hq_eq]
      exact hu1_Uj
    have hEq2 : (PD.toBundleData.E i).ι (PD.toBundleData.ι_Z_open i z2) =
        PD.toBundleData.ι_Z z2.1 := by
      change (PD.toBundleData.ι_Z_open i ≫ (PD.toBundleData.E i).ι) z2 =
        ((PD.toBundleData.Z_open i).ι ≫ PD.toBundleData.ι_Z) z2
      rw [PD.toBundleData.ι_Z_open_ι i]
    change (PD.toBundleData.E i).ι (PD.toBundleData.ι_Z_open i z2) ∈ PD.toBundleData.E j
    rw [hEq2]
    change z2.1 ∈ PD.toBundleData.ι_Z ⁻¹ᵁ PD.toBundleData.E j
    rw [PD.toBundleData.ι_Z_preimage_E j]
    exact hz2_Zj
  · rw [← PD.p_loc_inj_off_Z i heq hoff]
    exact h1

/-- The open overlap `Y_ij i j = p_loc i '' (E_i ∩ E_j)` in `Y_i`. -/
noncomputable def Y_ij (i j : Fin D.r) : (PD.Y i).Opens where
  carrier := PD.p_loc i '' (PD.E_ij i j : Set (PD.toBundleData.E i).toScheme)
  is_open' := by
    rw [← isClosed_compl_iff]
    have hcompl : (PD.p_loc i '' (PD.E_ij i j : Set (PD.toBundleData.E i).toScheme))ᶜ =
        PD.p_loc i '' (PD.E_ij i j : Set (PD.toBundleData.E i).toScheme)ᶜ := by
      ext y
      constructor
      · intro hy
        obtain ⟨e, rfl⟩ := (PD.surjective_p_loc i).surj y
        refine ⟨e, fun he => hy ⟨e, he, rfl⟩, rfl⟩
      · rintro ⟨e, he, rfl⟩ ⟨e1, he1, heq⟩
        exact he (PD.E_ij_saturated i j heq he1)
    rw [hcompl]
    have : IsProper (PD.p_loc i) := PD.isProper_p_loc i
    exact (PD.p_loc i).isClosedMap _ (PD.E_ij i j).isOpen.isClosed_compl

lemma p_loc_preimage_Y_ij (i j : Fin D.r) :
    PD.p_loc i ⁻¹ᵁ PD.Y_ij i j = PD.E_ij i j := by
  ext e
  constructor
  · rintro ⟨e1, he1, heq⟩
    exact PD.E_ij_saturated i j heq he1
  · intro he
    exact ⟨e, he, rfl⟩

lemma ι_loc_preimage_Y_ij (i j : Fin D.r) :
    PD.ι_loc i ⁻¹ᵁ PD.Y_ij i j = PD.U_ij i j := by
  ext u
  constructor
  · rintro ⟨e, he, heq⟩
    have heZ : e ∈ Set.range (PD.toBundleData.ι_Z_open i) := by
      rw [← PD.p_loc_preimage_range_ι_loc i]
      exact ⟨u, heq.symm⟩
    obtain ⟨z, rfl⟩ := heZ
    have hqu : PD.q i z = u := by
      apply (PD.isClosedImmersion_ι_loc i).isClosedEmbedding.injective
      change (PD.q i ≫ PD.ι_loc i) z = PD.ι_loc i u
      rw [← PD.ι_Z_open_comp_p_loc i]
      exact heq
    have hz_Zj : z.1 ∈ PD.toBundleData.Z_open j := by
      have hEq : (PD.toBundleData.E i).ι (PD.toBundleData.ι_Z_open i z) =
          PD.toBundleData.ι_Z z.1 := by
        change (PD.toBundleData.ι_Z_open i ≫ (PD.toBundleData.E i).ι) z =
          ((PD.toBundleData.Z_open i).ι ≫ PD.toBundleData.ι_Z) z
        rw [PD.toBundleData.ι_Z_open_ι i]
      have hmem : z.1 ∈ PD.toBundleData.ι_Z ⁻¹ᵁ PD.toBundleData.E j := by
        change PD.toBundleData.ι_Z z.1 ∈ PD.toBundleData.E j
        rw [← hEq]; exact he
      rwa [PD.toBundleData.ι_Z_preimage_E j] at hmem
    rw [← hqu]
    change z ∈ PD.q i ⁻¹ᵁ ((D.U i).ι ⁻¹ᵁ D.U j)
    rw [PD.q_preimage_U_inf j i]
    exact hz_Zj
  · intro hu
    obtain ⟨e, heq⟩ := (PD.surjective_p_loc i).surj (PD.ι_loc i u)
    have heZ : e ∈ Set.range (PD.toBundleData.ι_Z_open i) := by
      rw [← PD.p_loc_preimage_range_ι_loc i]
      exact ⟨u, heq.symm⟩
    obtain ⟨z, rfl⟩ := heZ
    have hqu : PD.q i z = u := by
      apply (PD.isClosedImmersion_ι_loc i).isClosedEmbedding.injective
      change (PD.q i ≫ PD.ι_loc i) z = PD.ι_loc i u
      rw [← PD.ι_Z_open_comp_p_loc i]
      exact heq
    have hz_Zj : z.1 ∈ PD.toBundleData.Z_open j := by
      change z ∈ (PD.toBundleData.Z_open i).ι ⁻¹ᵁ PD.toBundleData.Z_open j
      rw [← PD.q_preimage_U_inf j i]
      change (D.U i).ι (PD.q i z) ∈ D.U j
      rw [hqu]; exact hu
    refine ⟨PD.toBundleData.ι_Z_open i z, ?_, heq⟩
    have hEq : (PD.toBundleData.E i).ι (PD.toBundleData.ι_Z_open i z) =
        PD.toBundleData.ι_Z z.1 := by
      change (PD.toBundleData.ι_Z_open i ≫ (PD.toBundleData.E i).ι) z =
        ((PD.toBundleData.Z_open i).ι ≫ PD.toBundleData.ι_Z) z
      rw [PD.toBundleData.ι_Z_open_ι i]
    change (PD.toBundleData.E i).ι (PD.toBundleData.ι_Z_open i z) ∈ PD.toBundleData.E j
    rw [hEq]
    change z.1 ∈ PD.toBundleData.ι_Z ⁻¹ᵁ PD.toBundleData.E j
    rw [PD.toBundleData.ι_Z_preimage_E j]
    exact hz_Zj

lemma Y_ij_self (i : Fin D.r) : PD.Y_ij i i = ⊤ := by
  ext y
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨e, rfl⟩ := (PD.surjective_p_loc i).surj y
  exact ⟨e, e.2, rfl⟩

/-! #### 5.3 Transition homeomorphisms `h_ij i j : Y_ij i j ≃ₜ Y_ij j i` -/

/-- Underlying function `Y_ij i j → Y_ij j i`. -/
noncomputable def h_ij_fun (i j : Fin D.r) (y : PD.Y_ij i j) : PD.Y_ij j i :=
  let e := y.2.choose
  have he : e ∈ PD.E_ij i j ∧ PD.p_loc i e = y.1 := y.2.choose_spec
  ⟨PD.p_loc j ⟨e.1, he.1⟩, ⟨⟨e.1, he.1⟩, e.2, rfl⟩⟩

lemma h_ij_fun_p_loc (i j : Fin D.r) (e : (PD.toBundleData.E i).toScheme)
    (he : e ∈ PD.E_ij i j) :
    (PD.h_ij_fun i j ⟨PD.p_loc i e, ⟨e, he, rfl⟩⟩).1 = PD.p_loc j ⟨e.1, he⟩ := by
  dsimp only [h_ij_fun]
  generalize_proofs hmem pf
  have he1 : hmem.choose ∈ PD.E_ij i j ∧ PD.p_loc i hmem.choose = PD.p_loc i e := hmem.choose_spec
  by_cases hoff : PD.p_loc i hmem.choose ∈ Set.range (PD.ι_loc i)
  · have h1Z : hmem.choose ∈ Set.range (PD.toBundleData.ι_Z_open i) := by
      rw [← PD.p_loc_preimage_range_ι_loc i]; exact hoff
    have h2Z : e ∈ Set.range (PD.toBundleData.ι_Z_open i) := by
      rw [← PD.p_loc_preimage_range_ι_loc i]
      change PD.p_loc i e ∈ Set.range (PD.ι_loc i); rw [← he1.2]; exact hoff
    obtain ⟨z1, hz1⟩ := h1Z
    obtain ⟨z2, hz2⟩ := h2Z
    have hq_eq : PD.q i z1 = PD.q i z2 := by
      apply (PD.isClosedImmersion_ι_loc i).isClosedEmbedding.injective
      have hl : PD.ι_loc i (PD.q i z1) = PD.p_loc i hmem.choose := by
        rw [← hz1]; change (PD.q i ≫ PD.ι_loc i) z1 = (PD.toBundleData.ι_Z_open i ≫ PD.p_loc i) z1
        rw [PD.ι_Z_open_comp_p_loc i]
      have hr : PD.ι_loc i (PD.q i z2) = PD.p_loc i e := by
        rw [← hz2]; change (PD.q i ≫ PD.ι_loc i) z2 = (PD.toBundleData.ι_Z_open i ≫ PD.p_loc i) z2
        rw [PD.ι_Z_open_comp_p_loc i]
      rw [hl, hr, he1.2]
    have hz1_Zj : z1.1 ∈ PD.toBundleData.Z_open j := by
      have hEq : (PD.toBundleData.E i).ι (PD.toBundleData.ι_Z_open i z1) = PD.toBundleData.ι_Z z1.1 := by
        change (PD.toBundleData.ι_Z_open i ≫ (PD.toBundleData.E i).ι) z1 =
          ((PD.toBundleData.Z_open i).ι ≫ PD.toBundleData.ι_Z) z1
        rw [PD.toBundleData.ι_Z_open_ι i]
      have hmem1 : z1.1 ∈ PD.toBundleData.ι_Z ⁻¹ᵁ PD.toBundleData.E j := by
        change PD.toBundleData.ι_Z z1.1 ∈ PD.toBundleData.E j
        rw [← hEq, hz1]; exact he1.1
      rwa [PD.toBundleData.ι_Z_preimage_E j] at hmem1
    have hz2_Zj : z2.1 ∈ PD.toBundleData.Z_open j := by
      have hEq : (PD.toBundleData.E i).ι (PD.toBundleData.ι_Z_open i z2) = PD.toBundleData.ι_Z z2.1 := by
        change (PD.toBundleData.ι_Z_open i ≫ (PD.toBundleData.E i).ι) z2 =
          ((PD.toBundleData.Z_open i).ι ≫ PD.toBundleData.ι_Z) z2
        rw [PD.toBundleData.ι_Z_open_ι i]
      have hmem2 : z2.1 ∈ PD.toBundleData.ι_Z ⁻¹ᵁ PD.toBundleData.E j := by
        change PD.toBundleData.ι_Z z2.1 ∈ PD.toBundleData.E j
        rw [← hEq, hz2]; exact he
      rwa [PD.toBundleData.ι_Z_preimage_E j] at hmem2
    have hE1j : (⟨hmem.choose.1, pf⟩ : (PD.toBundleData.E j).toScheme) =
        PD.toBundleData.ι_Z_open j ⟨z1.1, hz1_Zj⟩ := by
      apply Subtype.ext
      change hmem.choose.1 = (PD.toBundleData.ι_Z_open j ≫ (PD.toBundleData.E j).ι) ⟨z1.1, hz1_Zj⟩
      rw [PD.toBundleData.ι_Z_open_ι j, ← hz1]
      change (PD.toBundleData.ι_Z_open i ≫ (PD.toBundleData.E i).ι) z1 = _
      rw [PD.toBundleData.ι_Z_open_ι i]; rfl
    have hE2j : (⟨e.1, he⟩ : (PD.toBundleData.E j).toScheme) =
        PD.toBundleData.ι_Z_open j ⟨z2.1, hz2_Zj⟩ := by
      apply Subtype.ext
      change e.1 = (PD.toBundleData.ι_Z_open j ≫ (PD.toBundleData.E j).ι) ⟨z2.1, hz2_Zj⟩
      rw [PD.toBundleData.ι_Z_open_ι j, ← hz2]
      change (PD.toBundleData.ι_Z_open i ≫ (PD.toBundleData.E i).ι) z2 = _
      rw [PD.toBundleData.ι_Z_open_ι i]; rfl
    have hl : PD.p_loc j (PD.toBundleData.ι_Z_open j ⟨z1.1, hz1_Zj⟩) =
        PD.ι_loc j (PD.q j ⟨z1.1, hz1_Zj⟩) := by
      change (PD.toBundleData.ι_Z_open j ≫ PD.p_loc j) _ = (PD.q j ≫ PD.ι_loc j) _
      rw [PD.ι_Z_open_comp_p_loc j]
    have hr : PD.p_loc j (PD.toBundleData.ι_Z_open j ⟨z2.1, hz2_Zj⟩) =
        PD.ι_loc j (PD.q j ⟨z2.1, hz2_Zj⟩) := by
      change (PD.toBundleData.ι_Z_open j ≫ PD.p_loc j) _ = (PD.q j ≫ PD.ι_loc j) _
      rw [PD.ι_Z_open_comp_p_loc j]
    have hq_j_eq : PD.q j ⟨z1.1, hz1_Zj⟩ = PD.q j ⟨z2.1, hz2_Zj⟩ := by
      apply Subtype.ext
      have h1_agree : (D.U j).ι (PD.q j ⟨z1.1, hz1_Zj⟩) = (D.U i).ι (PD.q i z1) := by
        have h0 := congr_arg (fun m => m ⟨z1.1, ⟨z1.2, hz1_Zj⟩⟩) (PD.q_agree_on_inf i j)
        have hl0 : PD.toBundleData.Zbar.homOfLE
            (inf_le_left : PD.toBundleData.Z_open i ⊓ PD.toBundleData.Z_open j ≤ _)
            ⟨z1.1, ⟨z1.2, hz1_Zj⟩⟩ = z1 := Subtype.ext (homOfLE_apply_val _ _)
        have hr0 : PD.toBundleData.Zbar.homOfLE
            (inf_le_right : PD.toBundleData.Z_open i ⊓ PD.toBundleData.Z_open j ≤ _)
            ⟨z1.1, ⟨z1.2, hz1_Zj⟩⟩ = ⟨z1.1, hz1_Zj⟩ := Subtype.ext (homOfLE_apply_val _ _)
        change (D.U i).ι (PD.q i (PD.toBundleData.Zbar.homOfLE _ _)) =
          (D.U j).ι (PD.q j (PD.toBundleData.Zbar.homOfLE _ _)) at h0
        rw [hl0, hr0] at h0
        exact h0.symm
      have h2_agree : (D.U j).ι (PD.q j ⟨z2.1, hz2_Zj⟩) = (D.U i).ι (PD.q i z2) := by
        have h0 := congr_arg (fun m => m ⟨z2.1, ⟨z2.2, hz2_Zj⟩⟩) (PD.q_agree_on_inf i j)
        have hl0 : PD.toBundleData.Zbar.homOfLE
            (inf_le_left : PD.toBundleData.Z_open i ⊓ PD.toBundleData.Z_open j ≤ _)
            ⟨z2.1, ⟨z2.2, hz2_Zj⟩⟩ = z2 := Subtype.ext (homOfLE_apply_val _ _)
        have hr0 : PD.toBundleData.Zbar.homOfLE
            (inf_le_right : PD.toBundleData.Z_open i ⊓ PD.toBundleData.Z_open j ≤ _)
            ⟨z2.1, ⟨z2.2, hz2_Zj⟩⟩ = ⟨z2.1, hz2_Zj⟩ := Subtype.ext (homOfLE_apply_val _ _)
        change (D.U i).ι (PD.q i (PD.toBundleData.Zbar.homOfLE _ _)) =
          (D.U j).ι (PD.q j (PD.toBundleData.Zbar.homOfLE _ _)) at h0
        rw [hl0, hr0] at h0
        exact h0.symm
      change (D.U j).ι (PD.q j ⟨z1.1, hz1_Zj⟩) = (D.U j).ι (PD.q j ⟨z2.1, hz2_Zj⟩)
      rw [h1_agree, h2_agree, hq_eq]
    calc PD.p_loc j ⟨hmem.choose.1, pf⟩
        = PD.p_loc j (PD.toBundleData.ι_Z_open j ⟨z1.1, hz1_Zj⟩) := congr_arg (PD.p_loc j) hE1j
      _ = PD.ι_loc j (PD.q j ⟨z1.1, hz1_Zj⟩) := hl
      _ = PD.ι_loc j (PD.q j ⟨z2.1, hz2_Zj⟩) := congr_arg (PD.ι_loc j) hq_j_eq
      _ = PD.p_loc j (PD.toBundleData.ι_Z_open j ⟨z2.1, hz2_Zj⟩) := hr.symm
      _ = PD.p_loc j ⟨e.1, he⟩ := (congr_arg (PD.p_loc j) hE2j).symm
  · have he_eq : hmem.choose = e := PD.p_loc_inj_off_Z i he1.2 hoff
    have hval : hmem.choose.1 = e.1 :=
      congr_arg (Subtype.val : (PD.toBundleData.E i).toScheme → PD.toBundleData.Vbar) he_eq
    exact congr_arg (PD.p_loc j) (Subtype.ext hval)

lemma h_ij_fun_ι_loc (i j : Fin D.r) (u : (D.U i).toScheme) (hu : u ∈ PD.U_ij i j) :
    (PD.h_ij_fun i j ⟨PD.ι_loc i u, by
        change u ∈ PD.ι_loc i ⁻¹ᵁ PD.Y_ij i j; rw [PD.ι_loc_preimage_Y_ij i j]; exact hu⟩).1 =
      PD.ι_loc j ⟨u.1, hu⟩ := by
  have hy_mem : PD.ι_loc i u ∈ PD.Y_ij i j := by
    change u ∈ PD.ι_loc i ⁻¹ᵁ PD.Y_ij i j; rw [PD.ι_loc_preimage_Y_ij i j]; exact hu
  obtain ⟨e, he, heq⟩ := hy_mem
  have heZ : e ∈ Set.range (PD.toBundleData.ι_Z_open i) := by
    rw [← PD.p_loc_preimage_range_ι_loc i]; exact ⟨u, heq.symm⟩
  obtain ⟨z, rfl⟩ := heZ
  have hqu : PD.q i z = u := by
    apply (PD.isClosedImmersion_ι_loc i).isClosedEmbedding.injective
    change (PD.q i ≫ PD.ι_loc i) z = PD.ι_loc i u
    rw [← PD.ι_Z_open_comp_p_loc i]; exact heq
  have hz_Zj : z.1 ∈ PD.toBundleData.Z_open j := by
    change z ∈ (PD.toBundleData.Z_open i).ι ⁻¹ᵁ PD.toBundleData.Z_open j
    rw [← PD.q_preimage_U_inf j i]
    change (D.U i).ι (PD.q i z) ∈ D.U j
    rw [hqu]; exact hu
  have h1 : (PD.h_ij_fun i j ⟨PD.ι_loc i u, ⟨PD.toBundleData.ι_Z_open i z, he, heq⟩⟩).1 =
      PD.p_loc j ⟨(PD.toBundleData.ι_Z_open i z).1, he⟩ := by
    have hsub : (⟨PD.ι_loc i u, ⟨PD.toBundleData.ι_Z_open i z, he, heq⟩⟩ : PD.Y_ij i j) =
        ⟨PD.p_loc i (PD.toBundleData.ι_Z_open i z), ⟨PD.toBundleData.ι_Z_open i z, he, rfl⟩⟩ :=
      Subtype.ext heq.symm
    rw [hsub]
    exact PD.h_ij_fun_p_loc i j (PD.toBundleData.ι_Z_open i z) he
  have hEj : (⟨(PD.toBundleData.ι_Z_open i z).1, he⟩ : (PD.toBundleData.E j).toScheme) =
      PD.toBundleData.ι_Z_open j ⟨z.1, hz_Zj⟩ := by
    apply Subtype.ext
    change (PD.toBundleData.ι_Z_open i ≫ (PD.toBundleData.E i).ι) z =
      (PD.toBundleData.ι_Z_open j ≫ (PD.toBundleData.E j).ι) ⟨z.1, hz_Zj⟩
    rw [PD.toBundleData.ι_Z_open_ι i, PD.toBundleData.ι_Z_open_ι j]; rfl
  have hqj : PD.q j ⟨z.1, hz_Zj⟩ = ⟨u.1, hu⟩ := by
    apply Subtype.ext
    have h0 := congr_arg (fun m => m ⟨z.1, ⟨z.2, hz_Zj⟩⟩) (PD.q_agree_on_inf i j)
    have hl0 : PD.toBundleData.Zbar.homOfLE
        (inf_le_left : PD.toBundleData.Z_open i ⊓ PD.toBundleData.Z_open j ≤ _)
        ⟨z.1, ⟨z.2, hz_Zj⟩⟩ = z := Subtype.ext (homOfLE_apply_val _ _)
    have hr0 : PD.toBundleData.Zbar.homOfLE
        (inf_le_right : PD.toBundleData.Z_open i ⊓ PD.toBundleData.Z_open j ≤ _)
        ⟨z.1, ⟨z.2, hz_Zj⟩⟩ = ⟨z.1, hz_Zj⟩ := Subtype.ext (homOfLE_apply_val _ _)
    change (D.U i).ι (PD.q i (PD.toBundleData.Zbar.homOfLE _ _)) =
      (D.U j).ι (PD.q j (PD.toBundleData.Zbar.homOfLE _ _)) at h0
    rw [hl0, hr0] at h0
    change (D.U j).ι (PD.q j ⟨z.1, hz_Zj⟩) = u.1
    rw [← h0, hqu]; rfl
  rw [h1, hEj]
  change (PD.toBundleData.ι_Z_open j ≫ PD.p_loc j) ⟨z.1, hz_Zj⟩ = PD.ι_loc j ⟨u.1, hu⟩
  rw [PD.ι_Z_open_comp_p_loc j]
  change PD.ι_loc j (PD.q j ⟨z.1, hz_Zj⟩) = PD.ι_loc j ⟨u.1, hu⟩
  rw [hqj]

lemma h_ij_fun_comp (i j : Fin D.r) (y : PD.Y_ij i j) :
    PD.h_ij_fun j i (PD.h_ij_fun i j y) = y := by
  obtain ⟨e, he, heq⟩ := y.2
  have hy : y = ⟨PD.p_loc i e, ⟨e, he, rfl⟩⟩ := Subtype.ext heq.symm
  rw [hy]
  apply Subtype.ext
  have h1 : PD.h_ij_fun i j ⟨PD.p_loc i e, ⟨e, he, rfl⟩⟩ =
      ⟨PD.p_loc j ⟨e.1, he⟩, ⟨⟨e.1, he⟩, e.2, rfl⟩⟩ :=
    Subtype.ext (PD.h_ij_fun_p_loc i j e he)
  rw [h1]
  exact PD.h_ij_fun_p_loc j i ⟨e.1, he⟩ e.2

/-- Restriction `p_ij i j : E_ij i j ⟶ Y_ij i j`. -/
noncomputable def p_ij (i j : Fin D.r) :
    (PD.E_ij i j).toScheme ⟶ (PD.Y_ij i j).toScheme :=
  (Scheme.isoOfEq (PD.toBundleData.E i).toScheme (PD.p_loc_preimage_Y_ij i j).symm).hom ≫
    ((PD.p_loc i) ∣_ PD.Y_ij i j)

lemma p_ij_comp_ι (i j : Fin D.r) :
    PD.p_ij i j ≫ (PD.Y_ij i j).ι = (PD.E_ij i j).ι ≫ PD.p_loc i := by
  rw [p_ij, Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.isoOfEq_hom_ι]

lemma p_ij_apply (i j : Fin D.r) (e : (PD.E_ij i j).toScheme) :
    (PD.p_ij i j e).1 = PD.p_loc i e.1 :=
  congr_arg (fun m => m e) (PD.p_ij_comp_ι i j)

instance epi_p_ij (i j : Fin D.r) : Epi (PD.p_ij i j) := by
  unfold p_ij
  have : Epi ((PD.p_loc i) ∣_ PD.Y_ij i j) := PD.epi_p_loc_restrict i (PD.Y_ij i j)
  infer_instance

/-- Restriction `ι_ij i j : U_ij i j ⟶ Y_ij i j`. -/
noncomputable def ι_ij (i j : Fin D.r) :
    (PD.U_ij i j).toScheme ⟶ (PD.Y_ij i j).toScheme :=
  (Scheme.isoOfEq (D.U i).toScheme (PD.ι_loc_preimage_Y_ij i j).symm).hom ≫
    ((PD.ι_loc i) ∣_ PD.Y_ij i j)

lemma ι_ij_comp_ι (i j : Fin D.r) :
    PD.ι_ij i j ≫ (PD.Y_ij i j).ι = (PD.U_ij i j).ι ≫ PD.ι_loc i := by
  rw [ι_ij, Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.isoOfEq_hom_ι]

lemma ι_ij_apply (i j : Fin D.r) (u : (PD.U_ij i j).toScheme) :
    (PD.ι_ij i j u).1 = PD.ι_loc i u.1 :=
  congr_arg (fun m => m u) (PD.ι_ij_comp_ι i j)

lemma continuous_h_ij_fun (i j : Fin D.r) : Continuous (PD.h_ij_fun i j) := by
  rw [continuous_iff_isClosed]
  intro K hK
  have hcomp : PD.h_ij_fun i j ∘ (PD.p_ij i j) = (PD.p_ij j i) ∘ (PD.e_ij i j) := by
    ext e
    change (PD.h_ij_fun i j (PD.p_ij i j e)).1 = (PD.p_ij j i (PD.e_ij i j e)).1
    have hpe : PD.p_ij i j e = ⟨PD.p_loc i e.1, ⟨e.1, e.2, rfl⟩⟩ := Subtype.ext (PD.p_ij_apply i j e)
    rw [hpe, PD.h_ij_fun_p_loc i j e.1 e.2, PD.p_ij_apply j i, PD.e_ij_apply i j]
  have hpre_eq : (PD.p_ij i j) ⁻¹' (PD.h_ij_fun i j ⁻¹' K) =
      (PD.e_ij i j) ⁻¹' ((PD.p_ij j i) ⁻¹' K) := by
    ext e
    change PD.h_ij_fun i j (PD.p_ij i j e) ∈ K ↔ PD.p_ij j i (PD.e_ij i j e) ∈ K
    rw [show PD.h_ij_fun i j (PD.p_ij i j e) = PD.p_ij j i (PD.e_ij i j e) from congr_fun hcomp e]
    rfl
  have hpre_closed : IsClosed ((PD.p_ij i j) ⁻¹' (PD.h_ij_fun i j ⁻¹' K)) := by
    rw [hpre_eq]
    exact (hK.preimage (PD.p_ij j i).continuous).preimage (PD.e_ij i j).continuous
  have hsurj : Function.Surjective (PD.p_ij i j) := by
    rintro ⟨y, e, he, rfl⟩
    exact ⟨⟨e, he⟩, Subtype.ext (PD.p_ij_apply i j ⟨e, he⟩)⟩
  have hproper : IsProper (PD.p_ij i j) := by
    unfold p_ij
    have : IsProper ((PD.p_loc i) ∣_ PD.Y_ij i j) :=
      IsZariskiLocalAtTarget.restrict (P := @IsProper) (PD.isProper_p_loc i) (PD.Y_ij i j)
    infer_instance
  rw [← Set.image_preimage_eq (PD.h_ij_fun i j ⁻¹' K) hsurj]
  exact (PD.p_ij i j).isClosedMap _ hpre_closed

/-- Transition map in `TopCat` between `Y_ij i j` and `Y_ij j i`. -/
noncomputable def h_ij_map (i j : Fin D.r) :
    (PD.Y_ij i j).toScheme.toPresheafedSpace.carrier ⟶
      (PD.Y_ij j i).toScheme.toPresheafedSpace.carrier :=
  TopCat.ofHom ⟨PD.h_ij_fun i j, PD.continuous_h_ij_fun i j⟩

/-- Preimage of an open set in `Y_ij j i` under `h_ij i j`. -/
noncomputable def h_ij_pre (i j : Fin D.r) (W : (PD.Y_ij j i).toScheme.Opens) :
    (PD.Y_ij i j).toScheme.Opens :=
  (TopologicalSpace.Opens.map (PD.h_ij_map i j)).obj W

/-! #### 5.4 Transition scheme isomorphisms `t_ij i j : Y_ij i j ⟶ Y_ij j i` -/

lemma E_preimage_eq (i j : Fin D.r) (W : (PD.Y_ij j i).toScheme.Opens) :
    (PD.toBundleData.E i).ι ''ᵁ (PD.p_loc i ⁻¹ᵁ ((PD.Y_ij i j).ι ''ᵁ (PD.h_ij_pre i j W))) =
      (PD.toBundleData.E j).ι ''ᵁ (PD.p_loc j ⁻¹ᵁ ((PD.Y_ij j i).ι ''ᵁ W)) := by
  ext v
  constructor
  · rintro ⟨e, ⟨y, hyW, heq⟩, rfl⟩
    have he_Eij : e ∈ PD.E_ij i j := by
      rw [← PD.p_loc_preimage_Y_ij i j]
      change PD.p_loc i e ∈ PD.Y_ij i j
      rw [← heq]; exact y.2
    have hpe : (⟨PD.p_loc i e, ⟨e, he_Eij, rfl⟩⟩ : PD.Y_ij i j) = y := Subtype.ext heq.symm
    have hjW : PD.h_ij_fun i j ⟨PD.p_loc i e, ⟨e, he_Eij, rfl⟩⟩ ∈ W := by rw [hpe]; exact hyW
    refine ⟨⟨e.1, he_Eij⟩, ?_, rfl⟩
    refine ⟨PD.h_ij_fun i j ⟨PD.p_loc i e, ⟨e, he_Eij, rfl⟩⟩, hjW, ?_⟩
    exact PD.h_ij_fun_p_loc i j e he_Eij
  · rintro ⟨e, ⟨y, hyW, heq⟩, rfl⟩
    have he_Eji : e ∈ PD.E_ij j i := by
      rw [← PD.p_loc_preimage_Y_ij j i]
      change PD.p_loc j e ∈ PD.Y_ij j i
      rw [← heq]; exact y.2
    have hpe : (⟨PD.p_loc j e, ⟨e, he_Eji, rfl⟩⟩ : PD.Y_ij j i) = y := Subtype.ext heq.symm
    refine ⟨⟨e.1, he_Eji⟩, ?_, rfl⟩
    refine ⟨⟨PD.p_loc i ⟨e.1, he_Eji⟩, ⟨⟨e.1, he_Eji⟩, e.2, rfl⟩⟩, ?_, rfl⟩
    change PD.h_ij_fun i j ⟨PD.p_loc i ⟨e.1, he_Eji⟩, ⟨⟨e.1, he_Eji⟩, e.2, rfl⟩⟩ ∈ W
    have h1 : PD.h_ij_fun i j ⟨PD.p_loc i ⟨e.1, he_Eji⟩, ⟨⟨e.1, he_Eji⟩, e.2, rfl⟩⟩ = y := by
      rw [← hpe]; exact Subtype.ext (PD.h_ij_fun_p_loc i j ⟨e.1, he_Eji⟩ e.2)
    rw [h1]; exact hyW

lemma U_preimage_eq (i j : Fin D.r) (W : (PD.Y_ij j i).toScheme.Opens) :
    (D.U i).ι ''ᵁ (PD.ι_loc i ⁻¹ᵁ ((PD.Y_ij i j).ι ''ᵁ (PD.h_ij_pre i j W))) =
      (D.U j).ι ''ᵁ (PD.ι_loc j ⁻¹ᵁ ((PD.Y_ij j i).ι ''ᵁ W)) := by
  ext x
  constructor
  · rintro ⟨u, ⟨y, hyW, heq⟩, rfl⟩
    have hu_Uij : u ∈ PD.U_ij i j := by
      rw [← PD.ι_loc_preimage_Y_ij i j]
      change PD.ι_loc i u ∈ PD.Y_ij i j
      rw [← heq]; exact y.2
    have hy_mem : PD.ι_loc i u ∈ PD.Y_ij i j := by
      change u ∈ PD.ι_loc i ⁻¹ᵁ PD.Y_ij i j; rw [PD.ι_loc_preimage_Y_ij i j]; exact hu_Uij
    have hpu : (⟨PD.ι_loc i u, hy_mem⟩ : PD.Y_ij i j) = y := Subtype.ext heq.symm
    have hjW : PD.h_ij_fun i j ⟨PD.ι_loc i u, hy_mem⟩ ∈ W := by rw [hpu]; exact hyW
    refine ⟨⟨u.1, hu_Uij⟩, ?_, rfl⟩
    refine ⟨PD.h_ij_fun i j ⟨PD.ι_loc i u, hy_mem⟩, hjW, ?_⟩
    exact PD.h_ij_fun_ι_loc i j u hu_Uij
  · rintro ⟨u, ⟨y, hyW, heq⟩, rfl⟩
    have hu_Uji : u ∈ PD.U_ij j i := by
      rw [← PD.ι_loc_preimage_Y_ij j i]
      change PD.ι_loc j u ∈ PD.Y_ij j i
      rw [← heq]; exact y.2
    have hy_mem_j : PD.ι_loc j u ∈ PD.Y_ij j i := by
      change u ∈ PD.ι_loc j ⁻¹ᵁ PD.Y_ij j i; rw [PD.ι_loc_preimage_Y_ij j i]; exact hu_Uji
    have hpu : (⟨PD.ι_loc j u, hy_mem_j⟩ : PD.Y_ij j i) = y := Subtype.ext heq.symm
    have hy_mem_i : PD.ι_loc i ⟨u.1, hu_Uji⟩ ∈ PD.Y_ij i j := by
      change (⟨u.1, hu_Uji⟩ : (D.U i).toScheme) ∈ PD.ι_loc i ⁻¹ᵁ PD.Y_ij i j
      rw [PD.ι_loc_preimage_Y_ij i j]; exact u.2
    refine ⟨⟨u.1, hu_Uji⟩, ?_, rfl⟩
    refine ⟨⟨PD.ι_loc i ⟨u.1, hu_Uji⟩, hy_mem_i⟩, ?_, rfl⟩
    change PD.h_ij_fun i j ⟨PD.ι_loc i ⟨u.1, hu_Uji⟩, hy_mem_i⟩ ∈ W
    have h1 : PD.h_ij_fun i j ⟨PD.ι_loc i ⟨u.1, hu_Uji⟩, hy_mem_i⟩ = y := by
      rw [← hpu]; exact Subtype.ext (PD.h_ij_fun_ι_loc i j ⟨u.1, hu_Uji⟩ u.2)
    rw [h1]; exact hyW

lemma Z_preimage_eq (i j : Fin D.r) (W : (PD.Y_ij j i).toScheme.Opens) :
    (PD.toBundleData.Z_open i).ι ''ᵁ
        (PD.toBundleData.ι_Z_open i ⁻¹ᵁ
          (PD.p_loc i ⁻¹ᵁ ((PD.Y_ij i j).ι ''ᵁ (PD.h_ij_pre i j W)))) =
      (PD.toBundleData.Z_open j).ι ''ᵁ
        (PD.toBundleData.ι_Z_open j ⁻¹ᵁ (PD.p_loc j ⁻¹ᵁ ((PD.Y_ij j i).ι ''ᵁ W))) := by
  have hE := PD.E_preimage_eq i j W
  ext z
  have hiff : ∀ (l : Fin D.r) (V : (PD.Y l).Opens),
      z ∈ (PD.toBundleData.Z_open l).ι ''ᵁ (PD.toBundleData.ι_Z_open l ⁻¹ᵁ (PD.p_loc l ⁻¹ᵁ V)) ↔
      PD.toBundleData.ι_Z z ∈ (PD.toBundleData.E l).ι ''ᵁ (PD.p_loc l ⁻¹ᵁ V) := by
    intro l V
    constructor
    · rintro ⟨zl, hzl, rfl⟩
      refine ⟨PD.toBundleData.ι_Z_open l zl, hzl, ?_⟩
      change (PD.toBundleData.ι_Z_open l ≫ (PD.toBundleData.E l).ι) zl =
        ((PD.toBundleData.Z_open l).ι ≫ PD.toBundleData.ι_Z) zl
      rw [PD.toBundleData.ι_Z_open_ι l]
    · rintro ⟨el, hel, heq⟩
      have hz_Zl : z ∈ PD.toBundleData.Z_open l := by
        rw [← PD.toBundleData.ι_Z_preimage_E l]
        change PD.toBundleData.ι_Z z ∈ PD.toBundleData.E l
        rw [← heq]; exact el.2
      refine ⟨⟨z, hz_Zl⟩, ?_, rfl⟩
      have hel_eq : PD.toBundleData.ι_Z_open l ⟨z, hz_Zl⟩ = el := by
        apply Subtype.ext
        change (PD.toBundleData.ι_Z_open l ≫ (PD.toBundleData.E l).ι) ⟨z, hz_Zl⟩ = el.1
        rw [PD.toBundleData.ι_Z_open_ι l]
        exact heq.symm
      change PD.toBundleData.ι_Z_open l ⟨z, hz_Zl⟩ ∈ PD.p_loc l ⁻¹ᵁ V
      rw [hel_eq]; exact hel
  exact (hiff i _).trans ((by rw [hE] : _ ↔ _).trans (hiff j _).symm)

lemma t_ij_sections_compat_LHS (i j : Fin D.r) (W : (PD.Y_ij j i).toScheme.Opens) :
    PD.toBundleData.Vbar.presheaf.map (eqToHom (PD.E_preimage_eq i j W)).op ≫
      (PD.toBundleData.ι_Z_open i).app (PD.p_loc i ⁻¹ᵁ ((PD.Y_ij i j).ι ''ᵁ (PD.h_ij_pre i j W))) =
    (PD.toBundleData.ι_Z_open j).app (PD.p_loc j ⁻¹ᵁ ((PD.Y_ij j i).ι ''ᵁ W)) ≫
      PD.toBundleData.Zbar.presheaf.map (eqToHom (PD.Z_preimage_eq i j W)).op :=
  open_square_compat_LHS PD.toBundleData.ι_Z (PD.toBundleData.E i) (PD.toBundleData.E j)
    (PD.toBundleData.Z_open i) (PD.toBundleData.Z_open j)
    (PD.toBundleData.ι_Z_open i) (PD.toBundleData.ι_Z_open j)
    (PD.toBundleData.ι_Z_open_ι i) (PD.toBundleData.ι_Z_open_ι j)
    (PD.p_loc i ⁻¹ᵁ ((PD.Y_ij i j).ι ''ᵁ (PD.h_ij_pre i j W)))
    (PD.p_loc j ⁻¹ᵁ ((PD.Y_ij j i).ι ''ᵁ W))
    (PD.E_preimage_eq i j W) (PD.Z_preimage_eq i j W)

lemma t_ij_sections_compat_RHS (i j : Fin D.r) (W : (PD.Y_ij j i).toScheme.Opens) :
    X.presheaf.map (eqToHom (PD.U_preimage_eq i j W)).op ≫
      (PD.q i).appLE (PD.ι_loc i ⁻¹ᵁ ((PD.Y_ij i j).ι ''ᵁ (PD.h_ij_pre i j W)))
        (PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ ((PD.Y_ij i j).ι ''ᵁ (PD.h_ij_pre i j W))))
        (fun z hz => by
          change (PD.q i ≫ PD.ι_loc i) z ∈ (PD.Y_ij i j).ι ''ᵁ (PD.h_ij_pre i j W)
          rw [← PD.ι_Z_open_comp_p_loc i]; exact hz) =
    (PD.q j).appLE (PD.ι_loc j ⁻¹ᵁ ((PD.Y_ij j i).ι ''ᵁ W))
        (PD.toBundleData.ι_Z_open j ⁻¹ᵁ (PD.p_loc j ⁻¹ᵁ ((PD.Y_ij j i).ι ''ᵁ W)))
        (fun z hz => by
          change (PD.q j ≫ PD.ι_loc j) z ∈ (PD.Y_ij j i).ι ''ᵁ W
          rw [← PD.ι_Z_open_comp_p_loc j]; exact hz) ≫
      PD.toBundleData.Zbar.presheaf.map (eqToHom (PD.Z_preimage_eq i j W)).op :=
  open_agree_compat_RHS (D.U i) (D.U j) (PD.toBundleData.Z_open i) (PD.toBundleData.Z_open j)
    (PD.q i) (PD.q j) (PD.q_agree_on_inf i j)
    (PD.ι_loc i ⁻¹ᵁ ((PD.Y_ij i j).ι ''ᵁ (PD.h_ij_pre i j W)))
    (PD.ι_loc j ⁻¹ᵁ ((PD.Y_ij j i).ι ''ᵁ W))
    (PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ ((PD.Y_ij i j).ι ''ᵁ (PD.h_ij_pre i j W))))
    (PD.toBundleData.ι_Z_open j ⁻¹ᵁ (PD.p_loc j ⁻¹ᵁ ((PD.Y_ij j i).ι ''ᵁ W)))
    _ _ (PD.U_preimage_eq i j W) (PD.Z_preimage_eq i j W)

/-- Transported sections `(r_i, a_i)` from `s ∈ Γ(Y_j, W_j)` are compatible on `Z_open i`. -/
lemma t_ij_sections_compat (i j : Fin D.r) (W : (PD.Y_ij j i).toScheme.Opens)
    (s : Γ(PD.Y j, (PD.Y_ij j i).ι ''ᵁ W)) :
    let Wj := (PD.Y_ij j i).ι ''ᵁ W
    let Wi := (PD.Y_ij i j).ι ''ᵁ (PD.h_ij_pre i j W)
    let r_i : Γ((PD.toBundleData.E i).toScheme, PD.p_loc i ⁻¹ᵁ Wi) :=
      (PD.toBundleData.Vbar.presheaf.map (eqToHom (PD.E_preimage_eq i j W)).op).hom
        (((PD.p_loc j).app Wj).hom s)
    let a_i : Γ((D.U i).toScheme, PD.ι_loc i ⁻¹ᵁ Wi) :=
      (X.presheaf.map (eqToHom (PD.U_preimage_eq i j W)).op).hom
        (((PD.ι_loc j).app Wj).hom s)
    ((PD.toBundleData.ι_Z_open i).app (PD.p_loc i ⁻¹ᵁ Wi)).hom r_i =
      ((PD.q i).appLE (PD.ι_loc i ⁻¹ᵁ Wi)
        (PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ Wi))
        (fun z hz => by
          change (PD.q i ≫ PD.ι_loc i) z ∈ Wi
          rw [← PD.ι_Z_open_comp_p_loc i]; exact hz)).hom a_i := by
  intro Wj Wi r_i a_i
  have hle_j : PD.toBundleData.ι_Z_open j ⁻¹ᵁ (PD.p_loc j ⁻¹ᵁ Wj) ≤ PD.q j ⁻¹ᵁ (PD.ι_loc j ⁻¹ᵁ Wj) :=
    fun z hz => by
      change (PD.q j ≫ PD.ι_loc j) z ∈ Wj
      rw [← PD.ι_Z_open_comp_p_loc j]; exact hz
  exact diagram_compat
    ((PD.p_loc j).app Wj)
    (PD.toBundleData.Vbar.presheaf.map (eqToHom (PD.E_preimage_eq i j W)).op)
    ((PD.toBundleData.ι_Z_open i).app (PD.p_loc i ⁻¹ᵁ Wi))
    ((PD.ι_loc j).app Wj)
    (X.presheaf.map (eqToHom (PD.U_preimage_eq i j W)).op)
    ((PD.q i).appLE (PD.ι_loc i ⁻¹ᵁ Wi) (PD.toBundleData.ι_Z_open i ⁻¹ᵁ (PD.p_loc i ⁻¹ᵁ Wi))
      (fun z hz => by
        change (PD.q i ≫ PD.ι_loc i) z ∈ Wi
        rw [← PD.ι_Z_open_comp_p_loc i]; exact hz))
    ((PD.toBundleData.ι_Z_open j).app (PD.p_loc j ⁻¹ᵁ Wj))
    ((PD.q j).appLE (PD.ι_loc j ⁻¹ᵁ Wj) (PD.toBundleData.ι_Z_open j ⁻¹ᵁ (PD.p_loc j ⁻¹ᵁ Wj)) hle_j)
    (PD.toBundleData.Zbar.presheaf.map (eqToHom (PD.Z_preimage_eq i j W)).op)
    (PD.t_ij_sections_compat_LHS i j W)
    (PD.t_ij_sections_compat_RHS i j W)
    (square_app_compat (PD.toBundleData.ι_Z_open j) (PD.p_loc j) (PD.q j) (PD.ι_loc j)
      (PD.ι_Z_open_comp_p_loc j) Wj hle_j)
    s

/-- Underlying section transport function `Γ(Y_ij j i, W) → Γ(Y_ij i j, h_ij ⁻¹ W)`. -/
noncomputable def t_ij_app_fun (i j : Fin D.r) (W : (PD.Y_ij j i).toScheme.Opens)
    (s : Γ((PD.Y_ij j i).toScheme, W)) :
    Γ((PD.Y_ij i j).toScheme, PD.h_ij_pre i j W) :=
  (PD.exists_of_compatible_sections i ((PD.Y_ij i j).ι ''ᵁ (PD.h_ij_pre i j W))
    ((PD.toBundleData.Vbar.presheaf.map (eqToHom (PD.E_preimage_eq i j W)).op).hom
      (((PD.p_loc j).app ((PD.Y_ij j i).ι ''ᵁ W)).hom s))
    ((X.presheaf.map (eqToHom (PD.U_preimage_eq i j W)).op).hom
      (((PD.ι_loc j).app ((PD.Y_ij j i).ι ''ᵁ W)).hom s))
    (PD.t_ij_sections_compat i j W s)).choose

lemma t_ij_app_fun_p_loc (i j : Fin D.r) (W : (PD.Y_ij j i).toScheme.Opens)
    (s : Γ((PD.Y_ij j i).toScheme, W)) :
    ((PD.p_loc i).app ((PD.Y_ij i j).ι ''ᵁ (PD.h_ij_pre i j W))).hom
      (PD.t_ij_app_fun i j W s) =
    (PD.toBundleData.Vbar.presheaf.map (eqToHom (PD.E_preimage_eq i j W)).op).hom
      (((PD.p_loc j).app ((PD.Y_ij j i).ι ''ᵁ W)).hom s) :=
  (PD.exists_of_compatible_sections i _ _ _ (PD.t_ij_sections_compat i j W s)).choose_spec.1

lemma t_ij_app_fun_ι_loc (i j : Fin D.r) (W : (PD.Y_ij j i).toScheme.Opens)
    (s : Γ((PD.Y_ij j i).toScheme, W)) :
    ((PD.ι_loc i).app ((PD.Y_ij i j).ι ''ᵁ (PD.h_ij_pre i j W))).hom
      (PD.t_ij_app_fun i j W s) =
    (X.presheaf.map (eqToHom (PD.U_preimage_eq i j W)).op).hom
      (((PD.ι_loc j).app ((PD.Y_ij j i).ι ''ᵁ W)).hom s) :=
  (PD.exists_of_compatible_sections i _ _ _ (PD.t_ij_sections_compat i j W s)).choose_spec.2

/-- Ring homomorphism `t_ij_app i j W : Γ(Y_ij j i, W) ⟶ Γ(Y_ij i j, h_ij ⁻¹ W)`. -/
noncomputable def t_ij_app (i j : Fin D.r) (W : (PD.Y_ij j i).toScheme.Opens) :
    Γ((PD.Y_ij j i).toScheme, W) ⟶ Γ((PD.Y_ij i j).toScheme, PD.h_ij_pre i j W) :=
  CommRingCat.ofHom
    (R := Γ((PD.Y_ij j i).toScheme, W))
    (S := Γ((PD.Y_ij i j).toScheme, PD.h_ij_pre i j W))
    { toFun := PD.t_ij_app_fun i j W
      map_one' := PD.p_loc_app_injective i ((PD.Y_ij i j).ι ''ᵁ (PD.h_ij_pre i j W))
        ((PD.t_ij_app_fun_p_loc i j W 1).trans
          ((congr_arg _ (map_one _)).trans ((map_one _).trans (map_one _).symm)))
      map_mul' := fun a b => PD.p_loc_app_injective i ((PD.Y_ij i j).ι ''ᵁ (PD.h_ij_pre i j W))
        ((PD.t_ij_app_fun_p_loc i j W (a * b)).trans
          ((congr_arg _ (map_mul _ a b)).trans
            ((map_mul _ _ _).trans
              ((congr_arg₂ (· * ·) (PD.t_ij_app_fun_p_loc i j W a).symm
                (PD.t_ij_app_fun_p_loc i j W b).symm).trans (map_mul _ _ _).symm))))
      map_zero' := PD.p_loc_app_injective i ((PD.Y_ij i j).ι ''ᵁ (PD.h_ij_pre i j W))
        ((PD.t_ij_app_fun_p_loc i j W 0).trans
          ((congr_arg _ (map_zero _)).trans ((map_zero _).trans (map_zero _).symm)))
      map_add' := fun a b => PD.p_loc_app_injective i ((PD.Y_ij i j).ι ''ᵁ (PD.h_ij_pre i j W))
        ((PD.t_ij_app_fun_p_loc i j W (a + b)).trans
          ((congr_arg _ (map_add _ a b)).trans
            ((map_add _ _ _).trans
              ((congr_arg₂ (· + ·) (PD.t_ij_app_fun_p_loc i j W a).symm
                (PD.t_ij_app_fun_p_loc i j W b).symm).trans (map_add _ _ _).symm)))) }

/-- PresheafedSpace morphism `t_ij_psh i j : Y_ij i j ⟶ Y_ij j i`. -/
noncomputable def t_ij_psh (i j : Fin D.r) :
    (PD.Y_ij i j).toScheme.toPresheafedSpace ⟶ (PD.Y_ij j i).toScheme.toPresheafedSpace where
  base := PD.h_ij_map i j
  c :=
    { app := fun W => PD.t_ij_app i j W.unop
      naturality := fun {W1 W2} incl => by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro s
        apply PD.p_loc_app_injective i ((PD.Y_ij i j).ι ''ᵁ (PD.h_ij_pre i j W2.unop))
        have hnat_i : ((PD.p_loc i).app ((PD.Y_ij i j).ι ''ᵁ (PD.h_ij_pre i j W2.unop))).hom
            (((PD.Y i).presheaf.map ((PD.Y_ij i j).ι.opensFunctor.map
              ((TopologicalSpace.Opens.map (PD.h_ij_map i j)).map incl.unop)).op).hom
              (PD.t_ij_app_fun i j W1.unop s)) =
            ((PD.toBundleData.E i).toScheme.presheaf.map _).hom
              (((PD.p_loc i).app ((PD.Y_ij i j).ι ''ᵁ (PD.h_ij_pre i j W1.unop))).hom
                (PD.t_ij_app_fun i j W1.unop s)) :=
          congr_arg (fun φ => φ.hom (PD.t_ij_app_fun i j W1.unop s))
            ((PD.p_loc i).naturality ((PD.Y_ij i j).ι.opensFunctor.map
              ((TopologicalSpace.Opens.map (PD.h_ij_map i j)).map incl.unop)).op)
        have hnat_j : ((PD.p_loc j).app ((PD.Y_ij j i).ι ''ᵁ W2.unop)).hom
            (((PD.Y j).presheaf.map ((PD.Y_ij j i).ι.opensFunctor.map incl.unop).op).hom s) =
            ((PD.toBundleData.E j).toScheme.presheaf.map _).hom
              (((PD.p_loc j).app ((PD.Y_ij j i).ι ''ᵁ W1.unop)).hom s) :=
          congr_arg (fun φ => φ.hom s)
            ((PD.p_loc j).naturality ((PD.Y_ij j i).ι.opensFunctor.map incl.unop).op)
        have hstep1 := PD.t_ij_app_fun_p_loc i j W2.unop
          (((PD.Y j).presheaf.map ((PD.Y_ij j i).ι.opensFunctor.map incl.unop).op).hom s)
        have hstep2 := congr_arg
          (PD.toBundleData.Vbar.presheaf.map (eqToHom (PD.E_preimage_eq i j W2.unop)).op).hom hnat_j
        have hle_j : (PD.toBundleData.E j).ι ''ᵁ (PD.p_loc j ⁻¹ᵁ ((PD.Y_ij j i).ι ''ᵁ W2.unop)) ≤
            (PD.toBundleData.E j).ι ''ᵁ (PD.p_loc j ⁻¹ᵁ ((PD.Y_ij j i).ι ''ᵁ W1.unop)) :=
          Set.image_mono (Scheme.Hom.preimage_mono (PD.p_loc j)
            ((PD.Y_ij j i).ι.opensFunctor.map incl.unop).le)
        have hle_i : (PD.toBundleData.E i).ι ''ᵁ (PD.p_loc i ⁻¹ᵁ ((PD.Y_ij i j).ι ''ᵁ PD.h_ij_pre i j W2.unop)) ≤
            (PD.toBundleData.E i).ι ''ᵁ (PD.p_loc i ⁻¹ᵁ ((PD.Y_ij i j).ι ''ᵁ PD.h_ij_pre i j W1.unop)) :=
          Set.image_mono (Scheme.Hom.preimage_mono (PD.p_loc i)
            ((PD.Y_ij i j).ι.opensFunctor.map
              ((TopologicalSpace.Opens.map (PD.h_ij_map i j)).map incl.unop)).le)
        have hcomp1 := congr_arg (fun φ => φ.hom (((PD.p_loc j).app ((PD.Y_ij j i).ι ''ᵁ W1.unop)).hom s))
          (PD.toBundleData.Vbar.presheaf.map_comp (homOfLE hle_j).op
            (eqToHom (PD.E_preimage_eq i j W2.unop)).op)
        have hcomp2 := congr_arg (fun φ => φ.hom (((PD.p_loc j).app ((PD.Y_ij j i).ι ''ᵁ W1.unop)).hom s))
          (PD.toBundleData.Vbar.presheaf.map_comp (eqToHom (PD.E_preimage_eq i j W1.unop)).op
            (homOfLE hle_i).op)
        have hmid : (PD.toBundleData.Vbar.presheaf.map
            ((homOfLE hle_j).op ≫ (eqToHom (PD.E_preimage_eq i j W2.unop)).op)).hom
            (((PD.p_loc j).app ((PD.Y_ij j i).ι ''ᵁ W1.unop)).hom s) =
            (PD.toBundleData.Vbar.presheaf.map
              ((eqToHom (PD.E_preimage_eq i j W1.unop)).op ≫ (homOfLE hle_i).op)).hom
              (((PD.p_loc j).app ((PD.Y_ij j i).ι ''ᵁ W1.unop)).hom s) :=
          congr_arg (fun m => (PD.toBundleData.Vbar.presheaf.map m).hom
            (((PD.p_loc j).app ((PD.Y_ij j i).ι ''ᵁ W1.unop)).hom s)) (Subsingleton.elim _ _)
        have hstep4 := congr_arg
          ((PD.toBundleData.E i).toScheme.presheaf.map
            ((TopologicalSpace.Opens.map (PD.p_loc i).base).map
              ((PD.Y_ij i j).ι.opensFunctor.map
                ((TopologicalSpace.Opens.map (PD.h_ij_map i j)).map incl.unop))).op).hom
          (PD.t_ij_app_fun_p_loc i j W1.unop s)
        exact hstep1.trans (hstep2.trans (hcomp1.symm.trans (hmid.trans (hcomp2.trans (hstep4.symm.trans hnat_i.symm))))) }

lemma t_ij_psh_comp (i j : Fin D.r) :
    PD.t_ij_psh i j ≫ PD.t_ij_psh j i = 𝟙 (PD.Y_ij i j).toScheme.toPresheafedSpace := by
  refine PresheafedSpace.ext (PD.t_ij_psh i j ≫ PD.t_ij_psh j i)
    (𝟙 (PD.Y_ij i j).toScheme.toPresheafedSpace)
    (by ext y; exact PD.h_ij_fun_comp i j y) ?_
  apply NatTrans.ext
  funext opW
  induction opW with | op W => ?_
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro s
  apply PD.p_loc_app_injective i ((PD.Y_ij i j).ι ''ᵁ W)
  have hW_eq : PD.h_ij_pre i j (PD.h_ij_pre j i W) = W := by
    ext y
    have hy := PD.h_ij_fun_comp i j y
    change PD.h_ij_fun j i (PD.h_ij_fun i j y) ∈ W ↔ y ∈ W
    exact ⟨fun h => hy ▸ h, fun h => hy.symm ▸ h⟩
  have hE1 := PD.E_preimage_eq j i W
  have hE2 := PD.E_preimage_eq i j (PD.h_ij_pre j i W)
  have hW_img : (PD.Y_ij i j).ι ''ᵁ W = (PD.Y_ij i j).ι ''ᵁ PD.h_ij_pre i j (PD.h_ij_pre j i W) :=
    congr_arg ((PD.Y_ij i j).ι ''ᵁ ·) hW_eq.symm
  change ((PD.p_loc i).app ((PD.Y_ij i j).ι ''ᵁ W)).hom
      (((PD.Y i).presheaf.map _).hom
        (PD.t_ij_app_fun i j (PD.h_ij_pre j i W) (PD.t_ij_app_fun j i W s))) =
    ((PD.p_loc i).app ((PD.Y_ij i j).ι ''ᵁ W)).hom s
  refine (congr_arg (fun m => ((PD.p_loc i).app ((PD.Y_ij i j).ι ''ᵁ W)).hom
    (((PD.Y i).presheaf.map m).hom
      (PD.t_ij_app_fun i j (PD.h_ij_pre j i W) (PD.t_ij_app_fun j i W s))))
    (Subsingleton.elim _ (eqToHom hW_img).op)).trans ?_
  have hnat := congr_arg
    (fun φ => φ.hom (PD.t_ij_app_fun i j (PD.h_ij_pre j i W) (PD.t_ij_app_fun j i W s)))
    ((PD.p_loc i).naturality (eqToHom hW_img).op)
  let m3 : Γ(PD.toBundleData.Vbar, (PD.toBundleData.E i).ι ''ᵁ (PD.p_loc i ⁻¹ᵁ ((PD.Y_ij i j).ι ''ᵁ PD.h_ij_pre i j (PD.h_ij_pre j i W)))) ⟶
      Γ(PD.toBundleData.Vbar, (PD.toBundleData.E i).ι ''ᵁ (PD.p_loc i ⁻¹ᵁ ((PD.Y_ij i j).ι ''ᵁ W))) :=
    (PD.toBundleData.E i).toScheme.presheaf.map
      ((TopologicalSpace.Opens.map (PD.p_loc i).base).map (eqToHom hW_img)).op
  have h1 : m3.hom
      (((PD.p_loc i).app ((PD.Y_ij i j).ι ''ᵁ PD.h_ij_pre i j (PD.h_ij_pre j i W))).hom
        (PD.t_ij_app_fun i j (PD.h_ij_pre j i W) (PD.t_ij_app_fun j i W s))) =
      (PD.toBundleData.Vbar.presheaf.map (eqToHom hE1).op ≫
        PD.toBundleData.Vbar.presheaf.map (eqToHom hE2).op ≫ m3).hom
        (((PD.p_loc i).app ((PD.Y_ij i j).ι ''ᵁ W)).hom s) :=
    (congr_arg m3.hom
      (PD.t_ij_app_fun_p_loc i j (PD.h_ij_pre j i W) (PD.t_ij_app_fun j i W s))).trans
      (congr_arg m3.hom (congr_arg (PD.toBundleData.Vbar.presheaf.map (eqToHom hE2).op).hom
        (PD.t_ij_app_fun_p_loc j i W s)))
  have hcomp : PD.toBundleData.Vbar.presheaf.map (eqToHom hE1).op ≫
      PD.toBundleData.Vbar.presheaf.map (eqToHom hE2).op ≫ m3 = 𝟙 _ :=
    (congr_arg (_ ≫ ·) (PD.toBundleData.Vbar.presheaf.map_comp _ _).symm).trans
      ((PD.toBundleData.Vbar.presheaf.map_comp _ _).symm.trans
        ((congr_arg PD.toBundleData.Vbar.presheaf.map (Subsingleton.elim _ _)).trans
          (PD.toBundleData.Vbar.presheaf.map_id _)))
  exact hnat.trans (h1.trans
    (congr_arg (fun φ => φ.hom (((PD.p_loc i).app ((PD.Y_ij i j).ι ''ᵁ W)).hom s)) hcomp))

/-- Canonical transition scheme isomorphism `t_ij i j : Y_ij i j ⟶ Y_ij j i`. -/
noncomputable def t_ij (i j : Fin D.r) :
    (PD.Y_ij i j).toScheme ⟶ (PD.Y_ij j i).toScheme :=
  Scheme.Hom.mk ⟨PD.t_ij_psh i j, fun x =>
    isLocalHom_stalkMap_of_inv (PD.t_ij_psh i j) (PD.t_ij_psh j i)
      (PD.t_ij_psh_comp i j) (PD.t_ij_psh_comp j i) x⟩

lemma p_ij_comp_t_ij (i j : Fin D.r) :
    PD.p_ij i j ≫ PD.t_ij i j = PD.e_ij i j ≫ PD.p_ij j i := by
  apply Scheme.Hom.ext'
  apply LocallyRingedSpace.Hom.ext'
  have hbase : (PD.p_ij i j ≫ PD.t_ij i j).toLRSHom.toHom.base =
      (PD.e_ij i j ≫ PD.p_ij j i).toLRSHom.toHom.base := by
    ext e
    apply Subtype.ext
    change (PD.h_ij_fun i j (PD.p_ij i j e)).1 = (PD.p_ij j i (PD.e_ij i j e)).1
    have hpe : PD.p_ij i j e = ⟨PD.p_loc i e.1, ⟨e.1, e.2, rfl⟩⟩ := Subtype.ext (PD.p_ij_apply i j e)
    rw [hpe, PD.h_ij_fun_p_loc i j e.1 e.2, PD.p_ij_apply j i, PD.e_ij_apply i j]
  refine PresheafedSpace.Hom.ext (PD.p_ij i j ≫ PD.t_ij i j).toLRSHom.toHom
    (PD.e_ij i j ≫ PD.p_ij j i).toLRSHom.toHom hbase ?_
  apply NatTrans.ext
  funext opW
  induction opW with | op W => ?_
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro s
  have hp_eq : ∀ (a b : Fin D.r) (V : (PD.Y_ij a b).toScheme.Opens),
      (PD.toBundleData.E a).ι ''ᵁ ((PD.E_ij a b).ι ''ᵁ (PD.p_ij a b ⁻¹ᵁ V)) =
        (PD.toBundleData.E a).ι ''ᵁ (PD.p_loc a ⁻¹ᵁ ((PD.Y_ij a b).ι ''ᵁ V)) := by
    intro a b V; ext v; constructor
    · rintro ⟨e, ⟨⟨e', he'⟩, hmem, rfl⟩, rfl⟩
      exact ⟨e', ⟨PD.p_ij a b ⟨e', he'⟩, hmem, PD.p_ij_apply a b ⟨e', he'⟩⟩, rfl⟩
    · rintro ⟨e, ⟨y, hyV, heq⟩, rfl⟩
      have he_ab : e ∈ PD.E_ij a b := by
        rw [← PD.p_loc_preimage_Y_ij a b]
        change PD.p_loc a e ∈ PD.Y_ij a b; rw [← heq]; exact y.2
      refine ⟨e, ⟨⟨e, he_ab⟩, ?_, rfl⟩, rfl⟩
      have hpe : PD.p_ij a b ⟨e, he_ab⟩ = y :=
        Subtype.ext ((PD.p_ij_apply a b ⟨e, he_ab⟩).trans heq.symm)
      change PD.p_ij a b ⟨e, he_ab⟩ ∈ V
      rw [hpe]; exact hyV
  have hp_app : ∀ (a b : Fin D.r) (V : (PD.Y_ij a b).toScheme.Opens),
      (PD.p_ij a b).app V =
        (PD.p_loc a).app ((PD.Y_ij a b).ι ''ᵁ V) ≫
          PD.toBundleData.Vbar.presheaf.map (eqToHom (hp_eq a b V)).op := by
    intro a b V
    have hsq := PD.p_ij_comp_ι a b
    have h1 := congr_appLE hsq ((PD.Y_ij a b).ι ''ᵁ V) (PD.p_ij a b ⁻¹ᵁ V)
      (fun e he => ⟨PD.p_ij a b e, he, rfl⟩)
    have hL : (PD.p_ij a b ≫ (PD.Y_ij a b).ι).appLE ((PD.Y_ij a b).ι ''ᵁ V) (PD.p_ij a b ⁻¹ᵁ V)
        (fun e he => ⟨PD.p_ij a b e, he, rfl⟩) = (PD.p_ij a b).app V :=
      (Scheme.Hom.appLE_comp_appLE (PD.p_ij a b) (PD.Y_ij a b).ι ((PD.Y_ij a b).ι ''ᵁ V) V
        (PD.p_ij a b ⁻¹ᵁ V) (fun y hy => ⟨y, hy, rfl⟩) le_rfl).symm.trans
        ((congr_arg (· ≫ _) (ι_appLE_image (PD.Y_ij a b) V)).trans
          ((Category.id_comp _).trans (Scheme.Hom.app_eq_appLE (PD.p_ij a b) (U := V)).symm))
    have hle_R : PD.p_ij a b ⁻¹ᵁ V ≤ ((PD.E_ij a b).ι ≫ PD.p_loc a) ⁻¹ᵁ ((PD.Y_ij a b).ι ''ᵁ V) :=
      fun e he => ⟨PD.p_ij a b e, he, PD.p_ij_apply a b e⟩
    have hR : ((PD.E_ij a b).ι ≫ PD.p_loc a).appLE ((PD.Y_ij a b).ι ''ᵁ V) (PD.p_ij a b ⁻¹ᵁ V) hle_R =
        (PD.p_loc a).app ((PD.Y_ij a b).ι ''ᵁ V) ≫ PD.toBundleData.Vbar.presheaf.map (eqToHom (hp_eq a b V)).op := by
      have hR1 := (Scheme.Hom.appLE_comp_appLE (PD.E_ij a b).ι (PD.p_loc a) ((PD.Y_ij a b).ι ''ᵁ V)
        (PD.p_loc a ⁻¹ᵁ ((PD.Y_ij a b).ι ''ᵁ V)) (PD.p_ij a b ⁻¹ᵁ V) le_rfl hle_R).symm
      have hR2 : (PD.E_ij a b).ι.appLE (PD.p_loc a ⁻¹ᵁ ((PD.Y_ij a b).ι ''ᵁ V)) (PD.p_ij a b ⁻¹ᵁ V) hle_R =
          PD.toBundleData.Vbar.presheaf.map (eqToHom (hp_eq a b V)).op := by
        change (PD.E_ij a b).ι.app _ ≫ (PD.E_ij a b).toScheme.presheaf.map _ = _
        exact (congr_arg (· ≫ _) (Scheme.Opens.ι_app _ _)).trans
          ((PD.toBundleData.Vbar.presheaf.map_comp _ _).symm.trans
            (congr_arg PD.toBundleData.Vbar.presheaf.map (Subsingleton.elim _ _)))
      exact hR1.trans (congr_arg₂ (· ≫ ·) (Scheme.Hom.app_eq_appLE (PD.p_loc a)).symm hR2)
    exact hL.symm.trans (h1.trans hR)
  have he_eq : ∀ (V : (PD.E_ij j i).toScheme.Opens),
      (PD.toBundleData.E i).ι ''ᵁ ((PD.E_ij i j).ι ''ᵁ (PD.e_ij i j ⁻¹ᵁ V)) =
        (PD.toBundleData.E j).ι ''ᵁ ((PD.E_ij j i).ι ''ᵁ V) := by
    intro V; ext v; constructor
    · rintro ⟨_, ⟨e, heV, rfl⟩, rfl⟩
      exact ⟨(PD.e_ij i j e).1, ⟨PD.e_ij i j e, heV, rfl⟩,
        congr_arg (fun m => m e) (PD.e_ij_comp i j)⟩
    · rintro ⟨_, ⟨e, heV, rfl⟩, rfl⟩
      let e' : (PD.E_ij i j).toScheme := ⟨⟨e.1.1, e.2⟩, e.1.2⟩
      refine ⟨e'.1, ⟨e', ?_, rfl⟩, rfl⟩
      change PD.e_ij i j e' ∈ V
      have heq : PD.e_ij i j e' = e := by rw [PD.e_ij_apply i j]; rfl
      rw [heq]; exact heV
  have he_app : ∀ (V : (PD.E_ij j i).toScheme.Opens),
      (PD.e_ij i j).app V = PD.toBundleData.Vbar.presheaf.map (eqToHom (he_eq V)).op := by
    intro V
    have hsq := PD.e_ij_comp i j
    let fji := (PD.E_ij j i).ι ≫ (PD.toBundleData.E j).ι
    let Uj : PD.toBundleData.Vbar.Opens := (PD.toBundleData.E j).ι ''ᵁ ((PD.E_ij j i).ι ''ᵁ V)
    have h1 := congr_appLE hsq Uj (PD.e_ij i j ⁻¹ᵁ V)
      (fun e he => ⟨(PD.e_ij i j e).1, ⟨PD.e_ij i j e, he, rfl⟩, rfl⟩)
    have hfji : fji.appLE Uj V (fun e he => ⟨e.1, ⟨e, he, rfl⟩, rfl⟩) = 𝟙 Γ((PD.E_ij j i).toScheme, V) :=
      (Scheme.Hom.appLE_comp_appLE (PD.E_ij j i).ι (PD.toBundleData.E j).ι
        Uj ((PD.E_ij j i).ι ''ᵁ V) V (fun e he => ⟨e, he, rfl⟩) (fun e he => ⟨e, he, rfl⟩)).symm.trans
        ((congr_arg (· ≫ _) (ι_appLE_image (PD.toBundleData.E j) _)).trans
          ((Category.id_comp _).trans (ι_appLE_image (PD.E_ij j i) V)))
    have hL : (PD.e_ij i j ≫ fji).appLE Uj (PD.e_ij i j ⁻¹ᵁ V) _ = (PD.e_ij i j).app V :=
      (Scheme.Hom.appLE_comp_appLE (PD.e_ij i j) fji Uj V (PD.e_ij i j ⁻¹ᵁ V)
        (fun e he => ⟨e.1, ⟨e, he, rfl⟩, rfl⟩) le_rfl).symm.trans
        ((congr_arg (· ≫ _) hfji).trans
          ((Category.id_comp _).trans (Scheme.Hom.app_eq_appLE (PD.e_ij i j) (U := V)).symm))
    have hle_R : (PD.E_ij i j).ι ''ᵁ (PD.e_ij i j ⁻¹ᵁ V) ≤ (PD.toBundleData.E i).ι ⁻¹ᵁ Uj := by
      rintro _ ⟨e, heV, rfl⟩
      exact ⟨(PD.e_ij i j e).1, ⟨PD.e_ij i j e, heV, rfl⟩,
        congr_arg (fun m => m e) (PD.e_ij_comp i j)⟩
    have hle_e : PD.e_ij i j ⁻¹ᵁ V ≤ ((PD.E_ij i j).ι ≫ (PD.toBundleData.E i).ι) ⁻¹ᵁ Uj :=
      fun e heV => hle_R ⟨e, heV, rfl⟩
    have hR : ((PD.E_ij i j).ι ≫ (PD.toBundleData.E i).ι).appLE Uj (PD.e_ij i j ⁻¹ᵁ V) hle_e =
        PD.toBundleData.Vbar.presheaf.map (eqToHom (he_eq V)).op := by
      have hR1 := (Scheme.Hom.appLE_comp_appLE (PD.E_ij i j).ι (PD.toBundleData.E i).ι Uj
        ((PD.E_ij i j).ι ''ᵁ (PD.e_ij i j ⁻¹ᵁ V)) (PD.e_ij i j ⁻¹ᵁ V) hle_R
        (fun e he => ⟨e, he, rfl⟩)).symm.trans
        ((congr_arg (_ ≫ ·) (ι_appLE_image (PD.E_ij i j) _)).trans (Category.comp_id _))
      have hR2 : (PD.toBundleData.E i).ι.appLE Uj ((PD.E_ij i j).ι ''ᵁ (PD.e_ij i j ⁻¹ᵁ V)) hle_R =
          PD.toBundleData.Vbar.presheaf.map (eqToHom (he_eq V)).op := by
        change (PD.toBundleData.E i).ι.app Uj ≫ (PD.toBundleData.E i).toScheme.presheaf.map _ = _
        exact (congr_arg (· ≫ _) (Scheme.Opens.ι_app _ _)).trans
          ((PD.toBundleData.Vbar.presheaf.map_comp _ _).symm.trans
            (congr_arg PD.toBundleData.Vbar.presheaf.map (Subsingleton.elim _ _)))
      exact hR1.trans hR2
    exact hL.symm.trans (h1.trans hR)
  have hE_ext : (PD.toBundleData.E i).ι ''ᵁ ((PD.E_ij i j).ι ''ᵁ (PD.e_ij i j ⁻¹ᵁ (PD.p_ij j i ⁻¹ᵁ W))) =
      (PD.toBundleData.E i).ι ''ᵁ ((PD.E_ij i j).ι ''ᵁ (PD.p_ij i j ⁻¹ᵁ PD.h_ij_pre i j W)) := by
    congr 1; congr 1; ext e
    have he : PD.h_ij_fun i j (PD.p_ij i j e) = PD.p_ij j i (PD.e_ij i j e) :=
      congr_arg (fun m : (PD.E_ij i j).toScheme.carrier ⟶ (PD.Y_ij j i).toScheme.carrier => m e) hbase
    change PD.p_ij j i (PD.e_ij i j e) ∈ W ↔ PD.h_ij_fun i j (PD.p_ij i j e) ∈ W
    exact ⟨fun h => he.symm ▸ h, fun h => he ▸ h⟩
  change (PD.toBundleData.Vbar.presheaf.map _).hom
      (((PD.p_ij i j).app (PD.h_ij_pre i j W)).hom (PD.t_ij_app_fun i j W s)) =
    ((PD.e_ij i j).app (PD.p_ij j i ⁻¹ᵁ W)).hom (((PD.p_ij j i).app W).hom s)
  refine (congr_arg (fun m => (PD.toBundleData.Vbar.presheaf.map m).hom
    (((PD.p_ij i j).app (PD.h_ij_pre i j W)).hom (PD.t_ij_app_fun i j W s)))
    (Subsingleton.elim _ (eqToHom hE_ext).op)).trans ?_
  have hL1 := congr_arg (PD.toBundleData.Vbar.presheaf.map (eqToHom hE_ext).op).hom
    (congr_arg (fun φ => φ.hom (PD.t_ij_app_fun i j W s)) (hp_app i j (PD.h_ij_pre i j W)))
  have hL2 := congr_arg (PD.toBundleData.Vbar.presheaf.map (eqToHom hE_ext).op).hom
    (congr_arg (PD.toBundleData.Vbar.presheaf.map (eqToHom (hp_eq i j (PD.h_ij_pre i j W))).op).hom
      (PD.t_ij_app_fun_p_loc i j W s))
  have hR1 := congr_arg (fun φ => φ.hom (((PD.p_ij j i).app W).hom s)) (he_app (PD.p_ij j i ⁻¹ᵁ W))
  have hR2 := congr_arg (PD.toBundleData.Vbar.presheaf.map (eqToHom (he_eq (PD.p_ij j i ⁻¹ᵁ W))).op).hom
    (congr_arg (fun φ => φ.hom s) (hp_app j i W))
  have hL := hL1.trans hL2
  have hR := hR1.trans hR2
  have hcomb : PD.toBundleData.Vbar.presheaf.map (eqToHom (PD.E_preimage_eq i j W)).op ≫
      PD.toBundleData.Vbar.presheaf.map (eqToHom (hp_eq i j (PD.h_ij_pre i j W))).op ≫
      PD.toBundleData.Vbar.presheaf.map (eqToHom hE_ext).op =
      PD.toBundleData.Vbar.presheaf.map (eqToHom (hp_eq j i W)).op ≫
      PD.toBundleData.Vbar.presheaf.map (eqToHom (he_eq (PD.p_ij j i ⁻¹ᵁ W))).op :=
    (congr_arg (_ ≫ ·) (PD.toBundleData.Vbar.presheaf.map_comp _ _).symm).trans
      ((PD.toBundleData.Vbar.presheaf.map_comp _ _).symm.trans
        ((congr_arg PD.toBundleData.Vbar.presheaf.map (Subsingleton.elim _ _)).trans
          (PD.toBundleData.Vbar.presheaf.map_comp _ _)))
  exact hL.trans ((congr_arg (fun φ => φ.hom (((PD.p_loc j).app ((PD.Y_ij j i).ι ''ᵁ W)).hom s)) hcomb).trans hR.symm)

lemma ι_ij_comp_t_ij (i j : Fin D.r) :
    PD.ι_ij i j ≫ PD.t_ij i j = PD.u_ij i j ≫ PD.ι_ij j i := by
  apply Scheme.Hom.ext'
  apply LocallyRingedSpace.Hom.ext'
  have hbase : (PD.ι_ij i j ≫ PD.t_ij i j).toLRSHom.toHom.base =
      (PD.u_ij i j ≫ PD.ι_ij j i).toLRSHom.toHom.base := by
    ext u
    apply Subtype.ext
    change (PD.h_ij_fun i j (PD.ι_ij i j u)).1 = (PD.ι_ij j i (PD.u_ij i j u)).1
    have hy_mem : PD.ι_loc i u.1 ∈ PD.Y_ij i j := by
      change u.1 ∈ PD.ι_loc i ⁻¹ᵁ PD.Y_ij i j; rw [PD.ι_loc_preimage_Y_ij i j]; exact u.2
    have hpu : PD.ι_ij i j u = ⟨PD.ι_loc i u.1, hy_mem⟩ := Subtype.ext (PD.ι_ij_apply i j u)
    rw [hpu, PD.h_ij_fun_ι_loc i j u.1 u.2, PD.ι_ij_apply j i, PD.u_ij_apply i j]
  refine PresheafedSpace.Hom.ext (PD.ι_ij i j ≫ PD.t_ij i j).toLRSHom.toHom
    (PD.u_ij i j ≫ PD.ι_ij j i).toLRSHom.toHom hbase ?_
  apply NatTrans.ext
  funext opW
  induction opW with | op W => ?_
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro s
  have hι_eq : ∀ (a b : Fin D.r) (V : (PD.Y_ij a b).toScheme.Opens),
      (D.U a).ι ''ᵁ ((PD.U_ij a b).ι ''ᵁ (PD.ι_ij a b ⁻¹ᵁ V)) =
        (D.U a).ι ''ᵁ (PD.ι_loc a ⁻¹ᵁ ((PD.Y_ij a b).ι ''ᵁ V)) := by
    intro a b V; ext x; constructor
    · rintro ⟨u, ⟨⟨u', hu'⟩, hmem, rfl⟩, rfl⟩
      exact ⟨u', ⟨PD.ι_ij a b ⟨u', hu'⟩, hmem, PD.ι_ij_apply a b ⟨u', hu'⟩⟩, rfl⟩
    · rintro ⟨u, ⟨y, hyV, heq⟩, rfl⟩
      have hu_ab : u ∈ PD.U_ij a b := by
        rw [← PD.ι_loc_preimage_Y_ij a b]
        change PD.ι_loc a u ∈ PD.Y_ij a b; rw [← heq]; exact y.2
      refine ⟨u, ⟨⟨u, hu_ab⟩, ?_, rfl⟩, rfl⟩
      have hpu : PD.ι_ij a b ⟨u, hu_ab⟩ = y :=
        Subtype.ext ((PD.ι_ij_apply a b ⟨u, hu_ab⟩).trans heq.symm)
      change PD.ι_ij a b ⟨u, hu_ab⟩ ∈ V
      rw [hpu]; exact hyV
  have hι_app : ∀ (a b : Fin D.r) (V : (PD.Y_ij a b).toScheme.Opens),
      (PD.ι_ij a b).app V =
        (PD.ι_loc a).app ((PD.Y_ij a b).ι ''ᵁ V) ≫
          X.presheaf.map (eqToHom (hι_eq a b V)).op := by
    intro a b V
    have hsq := PD.ι_ij_comp_ι a b
    have h1 := congr_appLE hsq ((PD.Y_ij a b).ι ''ᵁ V) (PD.ι_ij a b ⁻¹ᵁ V)
      (fun u hu => ⟨PD.ι_ij a b u, hu, rfl⟩)
    have hL : (PD.ι_ij a b ≫ (PD.Y_ij a b).ι).appLE ((PD.Y_ij a b).ι ''ᵁ V) (PD.ι_ij a b ⁻¹ᵁ V)
        (fun u hu => ⟨PD.ι_ij a b u, hu, rfl⟩) = (PD.ι_ij a b).app V :=
      (Scheme.Hom.appLE_comp_appLE (PD.ι_ij a b) (PD.Y_ij a b).ι ((PD.Y_ij a b).ι ''ᵁ V) V
        (PD.ι_ij a b ⁻¹ᵁ V) (fun y hy => ⟨y, hy, rfl⟩) le_rfl).symm.trans
        ((congr_arg (· ≫ _) (ι_appLE_image (PD.Y_ij a b) V)).trans
          ((Category.id_comp _).trans (Scheme.Hom.app_eq_appLE (PD.ι_ij a b) (U := V)).symm))
    have hle_R : PD.ι_ij a b ⁻¹ᵁ V ≤ ((PD.U_ij a b).ι ≫ PD.ι_loc a) ⁻¹ᵁ ((PD.Y_ij a b).ι ''ᵁ V) :=
      fun u hu => ⟨PD.ι_ij a b u, hu, PD.ι_ij_apply a b u⟩
    have hR : ((PD.U_ij a b).ι ≫ PD.ι_loc a).appLE ((PD.Y_ij a b).ι ''ᵁ V) (PD.ι_ij a b ⁻¹ᵁ V) hle_R =
        (PD.ι_loc a).app ((PD.Y_ij a b).ι ''ᵁ V) ≫ X.presheaf.map (eqToHom (hι_eq a b V)).op := by
      have hR1 := (Scheme.Hom.appLE_comp_appLE (PD.U_ij a b).ι (PD.ι_loc a) ((PD.Y_ij a b).ι ''ᵁ V)
        (PD.ι_loc a ⁻¹ᵁ ((PD.Y_ij a b).ι ''ᵁ V)) (PD.ι_ij a b ⁻¹ᵁ V) le_rfl hle_R).symm
      have hR2 : (PD.U_ij a b).ι.appLE (PD.ι_loc a ⁻¹ᵁ ((PD.Y_ij a b).ι ''ᵁ V)) (PD.ι_ij a b ⁻¹ᵁ V) hle_R =
          X.presheaf.map (eqToHom (hι_eq a b V)).op := by
        change (PD.U_ij a b).ι.app _ ≫ (PD.U_ij a b).toScheme.presheaf.map _ = _
        exact (congr_arg (· ≫ _) (Scheme.Opens.ι_app _ _)).trans
          ((X.presheaf.map_comp _ _).symm.trans
            (congr_arg X.presheaf.map (Subsingleton.elim _ _)))
      exact hR1.trans (congr_arg₂ (· ≫ ·) (Scheme.Hom.app_eq_appLE (PD.ι_loc a)).symm hR2)
    exact hL.symm.trans (h1.trans hR)
  have hu_eq : ∀ (V : (PD.U_ij j i).toScheme.Opens),
      (D.U i).ι ''ᵁ ((PD.U_ij i j).ι ''ᵁ (PD.u_ij i j ⁻¹ᵁ V)) =
        (D.U j).ι ''ᵁ ((PD.U_ij j i).ι ''ᵁ V) := by
    intro V; ext x; constructor
    · rintro ⟨_, ⟨u, huV, rfl⟩, rfl⟩
      exact ⟨(PD.u_ij i j u).1, ⟨PD.u_ij i j u, huV, rfl⟩,
        congr_arg (fun m => m u) (PD.u_ij_comp i j)⟩
    · rintro ⟨_, ⟨u, huV, rfl⟩, rfl⟩
      let u' : (PD.U_ij i j).toScheme := ⟨⟨u.1.1, u.2⟩, u.1.2⟩
      refine ⟨u'.1, ⟨u', ?_, rfl⟩, rfl⟩
      change PD.u_ij i j u' ∈ V
      have heq : PD.u_ij i j u' = u := by rw [PD.u_ij_apply i j]; rfl
      rw [heq]; exact huV
  have hu_app : ∀ (V : (PD.U_ij j i).toScheme.Opens),
      (PD.u_ij i j).app V = X.presheaf.map (eqToHom (hu_eq V)).op := by
    intro V
    have hsq := PD.u_ij_comp i j
    let fji := (PD.U_ij j i).ι ≫ (D.U j).ι
    let Uj : X.Opens := (D.U j).ι ''ᵁ ((PD.U_ij j i).ι ''ᵁ V)
    have h1 := congr_appLE hsq Uj (PD.u_ij i j ⁻¹ᵁ V)
      (fun u hu => ⟨(PD.u_ij i j u).1, ⟨PD.u_ij i j u, hu, rfl⟩, rfl⟩)
    have hfji : fji.appLE Uj V (fun u hu => ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩) = 𝟙 Γ((PD.U_ij j i).toScheme, V) :=
      (Scheme.Hom.appLE_comp_appLE (PD.U_ij j i).ι (D.U j).ι
        Uj ((PD.U_ij j i).ι ''ᵁ V) V (fun u hu => ⟨u, hu, rfl⟩) (fun u hu => ⟨u, hu, rfl⟩)).symm.trans
        ((congr_arg (· ≫ _) (ι_appLE_image (D.U j) _)).trans
          ((Category.id_comp _).trans (ι_appLE_image (PD.U_ij j i) V)))
    have hL : (PD.u_ij i j ≫ fji).appLE Uj (PD.u_ij i j ⁻¹ᵁ V) _ = (PD.u_ij i j).app V :=
      (Scheme.Hom.appLE_comp_appLE (PD.u_ij i j) fji Uj V (PD.u_ij i j ⁻¹ᵁ V)
        (fun u hu => ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩) le_rfl).symm.trans
        ((congr_arg (· ≫ _) hfji).trans
          ((Category.id_comp _).trans (Scheme.Hom.app_eq_appLE (PD.u_ij i j) (U := V)).symm))
    have hle_R : (PD.U_ij i j).ι ''ᵁ (PD.u_ij i j ⁻¹ᵁ V) ≤ (D.U i).ι ⁻¹ᵁ Uj := by
      rintro _ ⟨u, huV, rfl⟩
      exact ⟨(PD.u_ij i j u).1, ⟨PD.u_ij i j u, huV, rfl⟩,
        congr_arg (fun m => m u) (PD.u_ij_comp i j)⟩
    have hle_u : PD.u_ij i j ⁻¹ᵁ V ≤ ((PD.U_ij i j).ι ≫ (D.U i).ι) ⁻¹ᵁ Uj :=
      fun u huV => hle_R ⟨u, huV, rfl⟩
    have hR : ((PD.U_ij i j).ι ≫ (D.U i).ι).appLE Uj (PD.u_ij i j ⁻¹ᵁ V) hle_u =
        X.presheaf.map (eqToHom (hu_eq V)).op := by
      have hR1 := (Scheme.Hom.appLE_comp_appLE (PD.U_ij i j).ι (D.U i).ι Uj
        ((PD.U_ij i j).ι ''ᵁ (PD.u_ij i j ⁻¹ᵁ V)) (PD.u_ij i j ⁻¹ᵁ V) hle_R
        (fun u hu => ⟨u, hu, rfl⟩)).symm.trans
        ((congr_arg (_ ≫ ·) (ι_appLE_image (PD.U_ij i j) _)).trans (Category.comp_id _))
      have hR2 : (D.U i).ι.appLE Uj ((PD.U_ij i j).ι ''ᵁ (PD.u_ij i j ⁻¹ᵁ V)) hle_R =
          X.presheaf.map (eqToHom (hu_eq V)).op := by
        change (D.U i).ι.app Uj ≫ (D.U i).toScheme.presheaf.map _ = _
        exact (congr_arg (· ≫ _) (Scheme.Opens.ι_app _ _)).trans
          ((X.presheaf.map_comp _ _).symm.trans
            (congr_arg X.presheaf.map (Subsingleton.elim _ _)))
      exact hR1.trans hR2
    exact hL.symm.trans (h1.trans hR)
  have hU_ext : (D.U i).ι ''ᵁ ((PD.U_ij i j).ι ''ᵁ (PD.u_ij i j ⁻¹ᵁ (PD.ι_ij j i ⁻¹ᵁ W))) =
      (D.U i).ι ''ᵁ ((PD.U_ij i j).ι ''ᵁ (PD.ι_ij i j ⁻¹ᵁ PD.h_ij_pre i j W)) := by
    congr 1; congr 1; ext u
    have hu : PD.h_ij_fun i j (PD.ι_ij i j u) = PD.ι_ij j i (PD.u_ij i j u) :=
      congr_arg (fun m : (PD.U_ij i j).toScheme.carrier ⟶ (PD.Y_ij j i).toScheme.carrier => m u) hbase
    change PD.ι_ij j i (PD.u_ij i j u) ∈ W ↔ PD.h_ij_fun i j (PD.ι_ij i j u) ∈ W
    exact ⟨fun h => hu.symm ▸ h, fun h => hu ▸ h⟩
  change (X.presheaf.map _).hom
      (((PD.ι_ij i j).app (PD.h_ij_pre i j W)).hom (PD.t_ij_app_fun i j W s)) =
    ((PD.u_ij i j).app (PD.ι_ij j i ⁻¹ᵁ W)).hom (((PD.ι_ij j i).app W).hom s)
  refine (congr_arg (fun m => (X.presheaf.map m).hom
    (((PD.ι_ij i j).app (PD.h_ij_pre i j W)).hom (PD.t_ij_app_fun i j W s)))
    (Subsingleton.elim _ (eqToHom hU_ext).op)).trans ?_
  have hL1 := congr_arg (X.presheaf.map (eqToHom hU_ext).op).hom
    (congr_arg (fun φ => φ.hom (PD.t_ij_app_fun i j W s)) (hι_app i j (PD.h_ij_pre i j W)))
  have hL2 := congr_arg (X.presheaf.map (eqToHom hU_ext).op).hom
    (congr_arg (X.presheaf.map (eqToHom (hι_eq i j (PD.h_ij_pre i j W))).op).hom
      (PD.t_ij_app_fun_ι_loc i j W s))
  have hR1 := congr_arg (fun φ => φ.hom (((PD.ι_ij j i).app W).hom s)) (hu_app (PD.ι_ij j i ⁻¹ᵁ W))
  have hR2 := congr_arg (X.presheaf.map (eqToHom (hu_eq (PD.ι_ij j i ⁻¹ᵁ W))).op).hom
    (congr_arg (fun φ => φ.hom s) (hι_app j i W))
  have hL := hL1.trans hL2
  have hR := hR1.trans hR2
  have hcomb : X.presheaf.map (eqToHom (PD.U_preimage_eq i j W)).op ≫
      X.presheaf.map (eqToHom (hι_eq i j (PD.h_ij_pre i j W))).op ≫
      X.presheaf.map (eqToHom hU_ext).op =
      X.presheaf.map (eqToHom (hι_eq j i W)).op ≫
      X.presheaf.map (eqToHom (hu_eq (PD.ι_ij j i ⁻¹ᵁ W))).op :=
    (congr_arg (_ ≫ ·) (X.presheaf.map_comp _ _).symm).trans
      ((X.presheaf.map_comp _ _).symm.trans
        ((congr_arg X.presheaf.map (Subsingleton.elim _ _)).trans
          (X.presheaf.map_comp _ _)))
  exact hL.trans ((congr_arg (fun φ => φ.hom (((PD.ι_loc j).app ((PD.Y_ij j i).ι ''ᵁ W)).hom s)) hcomb).trans hR.symm)

lemma t_ij_self (i : Fin D.r) : PD.t_ij i i = 𝟙 (PD.Y_ij i i).toScheme := by
  rw [← cancel_epi (PD.p_ij i i), PD.p_ij_comp_t_ij i i, Category.comp_id]
  have he_id : PD.e_ij i i = 𝟙 (PD.E_ij i i).toScheme := by
    rw [← cancel_mono ((PD.E_ij i i).ι ≫ (PD.toBundleData.E i).ι), PD.e_ij_comp i i,
      Category.id_comp]
  rw [he_id, Category.id_comp]

lemma t_ij_comp_g_loc (i j : Fin D.r) :
    PD.t_ij i j ≫ (PD.Y_ij j i).ι ≫ PD.g_loc j = (PD.Y_ij i j).ι ≫ PD.g_loc i := by
  rw [← cancel_epi (PD.p_ij i j)]
  calc PD.p_ij i j ≫ PD.t_ij i j ≫ (PD.Y_ij j i).ι ≫ PD.g_loc j
      = (PD.p_ij i j ≫ PD.t_ij i j) ≫ (PD.Y_ij j i).ι ≫ PD.g_loc j := by rw [Category.assoc]
    _ = (PD.e_ij i j ≫ PD.p_ij j i) ≫ (PD.Y_ij j i).ι ≫ PD.g_loc j := by rw [PD.p_ij_comp_t_ij i j]
    _ = PD.e_ij i j ≫ (PD.p_ij j i ≫ (PD.Y_ij j i).ι) ≫ PD.g_loc j := by
        simp only [Category.assoc]
    _ = PD.e_ij i j ≫ ((PD.E_ij j i).ι ≫ PD.p_loc j) ≫ PD.g_loc j := by rw [PD.p_ij_comp_ι j i]
    _ = (PD.e_ij i j ≫ (PD.E_ij j i).ι ≫ (PD.toBundleData.E j).ι) ≫ PD.toBundleData.toSpecK := by
        simp only [Category.assoc, PD.p_loc_comp_g_loc j]
    _ = ((PD.E_ij i j).ι ≫ (PD.toBundleData.E i).ι) ≫ PD.toBundleData.toSpecK := by
        rw [PD.e_ij_comp i j]
    _ = (PD.E_ij i j).ι ≫ PD.p_loc i ≫ PD.g_loc i := by
        simp only [Category.assoc, PD.p_loc_comp_g_loc i]
    _ = PD.p_ij i j ≫ (PD.Y_ij i j).ι ≫ PD.g_loc i := by
        rw [← Category.assoc, ← PD.p_ij_comp_ι i j, Category.assoc]

/-! #### 5.5 Triple overlap maps `t'` and `Scheme.GlueData` -/

/-- Triple overlap transition morphism `t'_ij i j k`. -/
noncomputable def t'_ij (i j k : Fin D.r) :
    pullback (PD.Y_ij i j).ι (PD.Y_ij i k).ι ⟶
      pullback (PD.Y_ij j k).ι (PD.Y_ij j i).ι :=
  pullback.lift
    (IsOpenImmersion.lift (PD.Y_ij j k).ι
      (pullback.fst (PD.Y_ij i j).ι (PD.Y_ij i k).ι ≫ PD.t_ij i j ≫ (PD.Y_ij j i).ι)
      (by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨x, rfl⟩
        let y_ij := pullback.fst (PD.Y_ij i j).ι (PD.Y_ij i k).ι x
        let y_ik := pullback.snd (PD.Y_ij i j).ι (PD.Y_ij i k).ι x
        have hy_eq : y_ij.1 = y_ik.1 :=
          congr_arg (fun m : pullback (PD.Y_ij i j).ι (PD.Y_ij i k).ι ⟶ PD.Y i => m x)
            pullback.condition
        obtain ⟨e, he_j, heq⟩ := y_ij.2
        have he_k : e ∈ PD.E_ij i k := by
          rw [← PD.p_loc_preimage_Y_ij i k]
          change PD.p_loc i e ∈ PD.Y_ij i k
          rw [heq, hy_eq]; exact y_ik.2
        have hy_sub : y_ij = ⟨PD.p_loc i e, ⟨e, he_j, rfl⟩⟩ := Subtype.ext heq.symm
        change (PD.h_ij_fun i j y_ij).1 ∈ PD.Y_ij j k
        rw [hy_sub, PD.h_ij_fun_p_loc i j e he_j]
        exact ⟨⟨e.1, he_j⟩, he_k, rfl⟩))
    (pullback.fst (PD.Y_ij i j).ι (PD.Y_ij i k).ι ≫ PD.t_ij i j)
    (by rw [IsOpenImmersion.lift_fac, Category.assoc])

lemma t'_ij_fac (i j k : Fin D.r) :
    PD.t'_ij i j k ≫ pullback.snd (PD.Y_ij j k).ι (PD.Y_ij j i).ι =
      pullback.fst (PD.Y_ij i j).ι (PD.Y_ij i k).ι ≫ PD.t_ij i j :=
  pullback.lift_snd _ _ _

/-- Triple overlap `Y_ij a b ⊓ Y_ij a c` inside `Y a`. -/
noncomputable def W_triple (a b c : Fin D.r) : (PD.Y a).Opens :=
  PD.Y_ij a b ⊓ PD.Y_ij a c

/-- Triple overlap `p_loc a ⁻¹ (Y_ij a b ⊓ Y_ij a c)` inside `E a`. -/
noncomputable def E_triple (a b c : Fin D.r) : (PD.toBundleData.E a).toScheme.Opens :=
  PD.p_loc a ⁻¹ᵁ PD.W_triple a b c

lemma mem_E_triple (a b c : Fin D.r) (e : (PD.toBundleData.E a).toScheme) :
    e ∈ PD.E_triple a b c ↔ e.1 ∈ PD.toBundleData.E b ∧ e.1 ∈ PD.toBundleData.E c := by
  change e ∈ PD.p_loc a ⁻¹ᵁ PD.Y_ij a b ∧ e ∈ PD.p_loc a ⁻¹ᵁ PD.Y_ij a c ↔ _
  rw [PD.p_loc_preimage_Y_ij a b, PD.p_loc_preimage_Y_ij a c]; rfl

/-- Epimorphism `E_triple a b c ⟶ pullback (Y_ij a b).ι (Y_ij a c).ι`. -/
noncomputable def q_triple (a b c : Fin D.r) :
    (PD.E_triple a b c).toScheme ⟶ pullback (PD.Y_ij a b).ι (PD.Y_ij a c).ι :=
  ((PD.p_loc a) ∣_ PD.W_triple a b c) ≫ (pullbackOpensIso (PD.Y_ij a b) (PD.Y_ij a c)).hom

/-- Cyclic isomorphism `E_triple a b c ⟶ E_triple b c a` inside `Vbar`. -/
noncomputable def e_triple (a b c : Fin D.r) :
    (PD.E_triple a b c).toScheme ⟶ (PD.E_triple b c a).toScheme :=
  IsOpenImmersion.lift ((PD.E_triple b c a).ι ≫ (PD.toBundleData.E b).ι)
    ((PD.E_triple a b c).ι ≫ (PD.toBundleData.E a).ι)
    (by
      rintro _ ⟨⟨⟨v, hva⟩, hbc⟩, rfl⟩
      have ⟨hvb, hvc⟩ := (PD.mem_E_triple a b c ⟨v, hva⟩).mp hbc
      exact ⟨⟨⟨v, hvb⟩, (PD.mem_E_triple b c a ⟨v, hvb⟩).mpr ⟨hvc, hva⟩⟩, rfl⟩)

lemma e_triple_fac (a b c : Fin D.r) :
    PD.e_triple a b c ≫ (PD.E_triple b c a).ι ≫ (PD.toBundleData.E b).ι =
      (PD.E_triple a b c).ι ≫ (PD.toBundleData.E a).ι :=
  IsOpenImmersion.lift_fac _ _ _

lemma q_triple_fst (a b c : Fin D.r) :
    PD.q_triple a b c ≫ pullback.fst (PD.Y_ij a b).ι (PD.Y_ij a c).ι ≫ (PD.Y_ij a b).ι =
      (PD.E_triple a b c).ι ≫ PD.p_loc a :=
  (Category.assoc ((PD.p_loc a) ∣_ PD.W_triple a b c)
    (pullbackOpensIso (PD.Y_ij a b) (PD.Y_ij a c)).hom _).trans
    ((congr_arg (((PD.p_loc a) ∣_ PD.W_triple a b c) ≫ ·)
      ((Category.assoc (pullbackOpensIso (PD.Y_ij a b) (PD.Y_ij a c)).hom _ _).symm.trans
        ((congr_arg (· ≫ (PD.Y_ij a b).ι) (pullbackOpensIso_hom_fst (PD.Y_ij a b) (PD.Y_ij a c))).trans
          (Scheme.homOfLE_ι (PD.Y a) inf_le_left)))).trans
      (morphismRestrict_ι (PD.p_loc a) (PD.W_triple a b c)))

lemma q_triple_snd (a b c : Fin D.r) :
    PD.q_triple a b c ≫ pullback.snd (PD.Y_ij a b).ι (PD.Y_ij a c).ι ≫ (PD.Y_ij a c).ι =
      (PD.E_triple a b c).ι ≫ PD.p_loc a :=
  (congr_arg (PD.q_triple a b c ≫ ·) pullback.condition.symm).trans (PD.q_triple_fst a b c)

lemma q_triple_comp_t' (a b c : Fin D.r) :
    PD.q_triple a b c ≫ PD.t'_ij a b c = PD.e_triple a b c ≫ PD.q_triple b c a := by
  have hsnd : PD.q_triple a b c ≫ PD.t'_ij a b c ≫ pullback.snd (PD.Y_ij b c).ι (PD.Y_ij b a).ι =
      PD.e_triple a b c ≫ PD.q_triple b c a ≫ pullback.snd (PD.Y_ij b c).ι (PD.Y_ij b a).ι := by
    apply (cancel_mono (PD.Y_ij b a).ι).mp
    let inc : (PD.E_triple a b c).toScheme ⟶ (PD.E_ij a b).toScheme :=
      (PD.toBundleData.E a).toScheme.homOfLE (fun e he => ((PD.mem_E_triple a b c e).mp he).1)
    have hinc_ι : inc ≫ (PD.E_ij a b).ι = (PD.E_triple a b c).ι :=
      Scheme.homOfLE_ι (PD.toBundleData.E a).toScheme _
    have hinc_p : inc ≫ PD.p_ij a b =
        PD.q_triple a b c ≫ pullback.fst (PD.Y_ij a b).ι (PD.Y_ij a c).ι := by
      apply (cancel_mono (PD.Y_ij a b).ι).mp
      exact (Category.assoc inc (PD.p_ij a b) (PD.Y_ij a b).ι).trans
        ((congr_arg (inc ≫ ·) (PD.p_ij_comp_ι a b)).trans
          ((Category.assoc inc (PD.E_ij a b).ι (PD.p_loc a)).symm.trans
            ((congr_arg (· ≫ PD.p_loc a) hinc_ι).trans
              ((PD.q_triple_fst a b c).symm.trans
                (Category.assoc (PD.q_triple a b c) _ _).symm))))
    have hinc_e : inc ≫ PD.e_ij a b ≫ (PD.E_ij b a).ι =
        PD.e_triple a b c ≫ (PD.E_triple b c a).ι := by
      apply (cancel_mono (PD.toBundleData.E b).ι).mp
      exact (Category.assoc inc (PD.e_ij a b ≫ (PD.E_ij b a).ι) _).trans
        ((congr_arg (inc ≫ ·) ((Category.assoc (PD.e_ij a b) _ _).trans (PD.e_ij_comp a b))).trans
          ((Category.assoc inc (PD.E_ij a b).ι _).symm.trans
            ((congr_arg (· ≫ (PD.toBundleData.E a).ι) hinc_ι).trans
              ((PD.e_triple_fac a b c).symm.trans
                (Category.assoc (PD.e_triple a b c) _ _).symm))))
    have s1 : (PD.q_triple a b c ≫ PD.t'_ij a b c ≫ pullback.snd (PD.Y_ij b c).ι (PD.Y_ij b a).ι) ≫
          (PD.Y_ij b a).ι =
        (PD.q_triple a b c ≫ pullback.fst (PD.Y_ij a b).ι (PD.Y_ij a c).ι) ≫
          PD.t_ij a b ≫ (PD.Y_ij b a).ι :=
      (Category.assoc (PD.q_triple a b c) _ _).trans
        ((congr_arg (PD.q_triple a b c ≫ ·)
          ((Category.assoc (PD.t'_ij a b c) _ _).symm.trans
            ((congr_arg (· ≫ (PD.Y_ij b a).ι) (PD.t'_ij_fac a b c)).trans
              (Category.assoc _ (PD.t_ij a b) (PD.Y_ij b a).ι)))).trans
          (Category.assoc (PD.q_triple a b c) _ _).symm)
    have s2 : (PD.q_triple a b c ≫ pullback.fst (PD.Y_ij a b).ι (PD.Y_ij a c).ι) ≫
          PD.t_ij a b ≫ (PD.Y_ij b a).ι =
        inc ≫ (PD.p_ij a b ≫ PD.t_ij a b) ≫ (PD.Y_ij b a).ι :=
      (congr_arg (· ≫ PD.t_ij a b ≫ (PD.Y_ij b a).ι) hinc_p.symm).trans
        ((Category.assoc inc (PD.p_ij a b) _).trans
          (congr_arg (inc ≫ ·) (Category.assoc (PD.p_ij a b) (PD.t_ij a b) _).symm))
    have s3 : inc ≫ (PD.p_ij a b ≫ PD.t_ij a b) ≫ (PD.Y_ij b a).ι =
        (inc ≫ PD.e_ij a b ≫ (PD.E_ij b a).ι) ≫ PD.p_loc b :=
      (congr_arg (inc ≫ · ≫ (PD.Y_ij b a).ι) (PD.p_ij_comp_t_ij a b)).trans
        ((congr_arg (inc ≫ ·)
          ((Category.assoc (PD.e_ij a b) (PD.p_ij b a) _).trans
            ((congr_arg (PD.e_ij a b ≫ ·) (PD.p_ij_comp_ι b a)).trans
              (Category.assoc (PD.e_ij a b) (PD.E_ij b a).ι (PD.p_loc b)).symm))).trans
          (Category.assoc inc _ (PD.p_loc b)).symm)
    have s4 : (inc ≫ PD.e_ij a b ≫ (PD.E_ij b a).ι) ≫ PD.p_loc b =
        (PD.e_triple a b c ≫ PD.q_triple b c a ≫ pullback.snd (PD.Y_ij b c).ι (PD.Y_ij b a).ι) ≫
          (PD.Y_ij b a).ι :=
      (congr_arg (· ≫ PD.p_loc b) hinc_e).trans
        ((Category.assoc (PD.e_triple a b c) (PD.E_triple b c a).ι (PD.p_loc b)).trans
          ((congr_arg (PD.e_triple a b c ≫ ·) (PD.q_triple_snd b c a).symm).trans
            ((congr_arg (PD.e_triple a b c ≫ ·) (Category.assoc (PD.q_triple b c a) _ _).symm).trans
              (Category.assoc (PD.e_triple a b c) _ (PD.Y_ij b a).ι).symm)))
    exact s1.trans (s2.trans (s3.trans s4))
  apply pullback.hom_ext
  · apply (cancel_mono (PD.Y_ij b c).ι).mp
    have hL : ((PD.q_triple a b c ≫ PD.t'_ij a b c) ≫ pullback.fst (PD.Y_ij b c).ι (PD.Y_ij b a).ι) ≫
          (PD.Y_ij b c).ι =
        (PD.q_triple a b c ≫ PD.t'_ij a b c ≫ pullback.snd (PD.Y_ij b c).ι (PD.Y_ij b a).ι) ≫
          (PD.Y_ij b a).ι :=
      (Category.assoc (PD.q_triple a b c ≫ PD.t'_ij a b c) _ _).trans
        ((congr_arg ((PD.q_triple a b c ≫ PD.t'_ij a b c) ≫ ·) pullback.condition).trans
          ((Category.assoc (PD.q_triple a b c ≫ PD.t'_ij a b c) _ _).symm.trans
            (congr_arg (· ≫ (PD.Y_ij b a).ι) (Category.assoc (PD.q_triple a b c) (PD.t'_ij a b c) _))))
    have hR : ((PD.e_triple a b c ≫ PD.q_triple b c a) ≫ pullback.fst (PD.Y_ij b c).ι (PD.Y_ij b a).ι) ≫
          (PD.Y_ij b c).ι =
        (PD.e_triple a b c ≫ PD.q_triple b c a ≫ pullback.snd (PD.Y_ij b c).ι (PD.Y_ij b a).ι) ≫
          (PD.Y_ij b a).ι :=
      (Category.assoc (PD.e_triple a b c ≫ PD.q_triple b c a) _ _).trans
        ((congr_arg ((PD.e_triple a b c ≫ PD.q_triple b c a) ≫ ·) pullback.condition).trans
          ((Category.assoc (PD.e_triple a b c ≫ PD.q_triple b c a) _ _).symm.trans
            (congr_arg (· ≫ (PD.Y_ij b a).ι) (Category.assoc (PD.e_triple a b c) (PD.q_triple b c a) _))))
    exact hL.trans ((congr_arg (· ≫ (PD.Y_ij b a).ι) hsnd).trans hR.symm)
  · exact (Category.assoc (PD.q_triple a b c) (PD.t'_ij a b c) _).trans
      (hsnd.trans (Category.assoc (PD.e_triple a b c) (PD.q_triple b c a) _).symm)

lemma t'_ij_cocycle (i j k : Fin D.r) :
    PD.t'_ij i j k ≫ PD.t'_ij j k i ≫ PD.t'_ij k i j =
      𝟙 (pullback (PD.Y_ij i j).ι (PD.Y_ij i k).ι) := by
  have hq_epi : Epi (PD.q_triple i j k) := by
    constructor; intro Z α β hαβ
    have : Epi ((PD.p_loc i) ∣_ PD.W_triple i j k) := PD.epi_p_loc_restrict i (PD.W_triple i j k)
    have h1 : (pullbackOpensIso (PD.Y_ij i j) (PD.Y_ij i k)).hom ≫ α =
        (pullbackOpensIso (PD.Y_ij i j) (PD.Y_ij i k)).hom ≫ β :=
      (cancel_epi ((PD.p_loc i) ∣_ PD.W_triple i j k)).mp
        ((Category.assoc _ _ α).symm.trans (hαβ.trans (Category.assoc _ _ β)))
    have h2 := congr_arg ((pullbackOpensIso (PD.Y_ij i j) (PD.Y_ij i k)).inv ≫ ·) h1
    simpa [Category.assoc] using h2
  apply (cancel_epi (PD.q_triple i j k)).mp
  have he_cycle : PD.e_triple i j k ≫ PD.e_triple j k i ≫ PD.e_triple k i j =
      𝟙 (PD.E_triple i j k).toScheme := by
    apply (cancel_mono ((PD.E_triple i j k).ι ≫ (PD.toBundleData.E i).ι)).mp
    exact (Category.assoc (PD.e_triple i j k) _ _).trans
      ((congr_arg (PD.e_triple i j k ≫ ·)
        ((Category.assoc (PD.e_triple j k i) _ _).trans
          ((congr_arg (PD.e_triple j k i ≫ ·) (PD.e_triple_fac k i j)).trans
            (PD.e_triple_fac j k i)))).trans
        ((PD.e_triple_fac i j k).trans (Category.id_comp _).symm))
  have s1 : PD.q_triple i j k ≫ PD.t'_ij i j k ≫ PD.t'_ij j k i ≫ PD.t'_ij k i j =
      PD.e_triple i j k ≫ (PD.q_triple j k i ≫ PD.t'_ij j k i) ≫ PD.t'_ij k i j :=
    (Category.assoc (PD.q_triple i j k) (PD.t'_ij i j k) _).symm.trans
      ((congr_arg (· ≫ _) (PD.q_triple_comp_t' i j k)).trans
        ((Category.assoc (PD.e_triple i j k) (PD.q_triple j k i) _).trans
          (congr_arg (PD.e_triple i j k ≫ ·)
            (Category.assoc (PD.q_triple j k i) (PD.t'_ij j k i) _).symm)))
  have s2 : PD.e_triple i j k ≫ (PD.q_triple j k i ≫ PD.t'_ij j k i) ≫ PD.t'_ij k i j =
      PD.e_triple i j k ≫ PD.e_triple j k i ≫ PD.q_triple k i j ≫ PD.t'_ij k i j :=
    congr_arg (PD.e_triple i j k ≫ ·)
      ((congr_arg (· ≫ PD.t'_ij k i j) (PD.q_triple_comp_t' j k i)).trans
        (Category.assoc (PD.e_triple j k i) (PD.q_triple k i j) (PD.t'_ij k i j)))
  have s3 : PD.e_triple i j k ≫ PD.e_triple j k i ≫ PD.q_triple k i j ≫ PD.t'_ij k i j =
      (PD.e_triple i j k ≫ PD.e_triple j k i ≫ PD.e_triple k i j) ≫ PD.q_triple i j k :=
    (congr_arg (fun m => PD.e_triple i j k ≫ PD.e_triple j k i ≫ m) (PD.q_triple_comp_t' k i j)).trans
      ((congr_arg (PD.e_triple i j k ≫ ·)
        (Category.assoc (PD.e_triple j k i) (PD.e_triple k i j) (PD.q_triple i j k)).symm).trans
        (Category.assoc (PD.e_triple i j k) _ (PD.q_triple i j k)).symm)
  exact s1.trans (s2.trans (s3.trans
    ((congr_arg (· ≫ PD.q_triple i j k) he_cycle).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))))

/-- The `Scheme.GlueData` gluing the local integral varieties `Y_i = Spec C_i` along `Y_ij`. -/
noncomputable def glueData : Scheme.GlueData.{u} where
  J := ULift.{u} (Fin D.r)
  U i := PD.Y i.down
  V ij := (PD.Y_ij ij.1.down ij.2.down).toScheme
  f i j := (PD.Y_ij i.down j.down).ι
  f_open i j := inferInstance
  f_mono i j := inferInstance
  f_hasPullback i j k := inferInstance
  f_id i := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    rw [Scheme.Opens.opensRange_ι]
    exact PD.Y_ij_self i.down
  t i j := PD.t_ij i.down j.down
  t_id i := PD.t_ij_self i.down
  t' i j k := PD.t'_ij i.down j.down k.down
  t_fac i j k := PD.t'_ij_fac i.down j.down k.down
  cocycle i j k := PD.t'_ij_cocycle i.down j.down k.down

/-! #### 5.6 Glued scheme `Y`, morphisms `g`, `p`, `ι`, and all required properties -/

/-- The glued ambient integral variety `Y`. -/
noncomputable abbrev Y_glued : Scheme.{u} := PD.glueData.glued

/-- Canonical open immersion `Y_i ⟶ Y_glued`. -/
noncomputable def ι_Y (i : Fin D.r) : PD.Y i ⟶ PD.Y_glued :=
  PD.glueData.ι ⟨i⟩

instance isOpenImmersion_ι_Y (i : Fin D.r) : IsOpenImmersion (PD.ι_Y i) :=
  PD.glueData.ι_isOpenImmersion ⟨i⟩

lemma glue_cond_Y (i j : Fin D.r) :
    PD.t_ij i j ≫ (PD.Y_ij j i).ι ≫ PD.ι_Y j = (PD.Y_ij i j).ι ≫ PD.ι_Y i :=
  PD.glueData.glue_condition ⟨i⟩ ⟨j⟩

lemma ι_Y_eq_iff (i j : Fin D.r) (y1 : PD.Y i) (y2 : PD.Y j) :
    PD.ι_Y i y1 = PD.ι_Y j y2 ↔
      ∃ v : (PD.Y_ij i j).toScheme, v.1 = y1 ∧ (PD.h_ij_fun i j v).1 = y2 :=
  PD.glueData.ι_eq_iff ⟨i⟩ ⟨j⟩ y1 y2

/-- Structure morphism `g_glued : Y_glued ⟶ Spec k`. -/
noncomputable def g_glued : PD.Y_glued ⟶ Spec (CommRingCat.of k) :=
  Multicoequalizer.desc PD.glueData.diagram (Spec (CommRingCat.of k))
    (fun i => PD.g_loc i.down)
    (fun ij => (PD.t_ij_comp_g_loc ij.1.down ij.2.down).symm)

lemma ι_comp_g_glued (i : Fin D.r) :
    PD.ι_Y i ≫ PD.g_glued = PD.g_loc i :=
  Multicoequalizer.π_desc (I := PD.glueData.diagram) (Spec (CommRingCat.of k))
    (fun j : PD.glueData.J => PD.g_loc j.down)
    (fun ij => (PD.t_ij_comp_g_loc ij.1.down ij.2.down).symm) ⟨i⟩

/-- Inclusion `E i ⟶ V` of open subschemes of `Vbar`. -/
noncomputable def E_to_V (i : Fin D.r) :
    (PD.toBundleData.E i).toScheme ⟶ PD.toBundleData.V.toScheme :=
  PD.toBundleData.Vbar.homOfLE (le_iSup PD.toBundleData.E i)

omit [IsSeparated f] in
lemma E_to_V_comp_ι (i : Fin D.r) :
    PD.E_to_V i ≫ PD.toBundleData.V.ι = (PD.toBundleData.E i).ι :=
  Scheme.homOfLE_ι _ _

instance isOpenImmersion_E_to_V (i : Fin D.r) : IsOpenImmersion (PD.E_to_V i) := by
  have : IsOpenImmersion (PD.E_to_V i ≫ PD.toBundleData.V.ι) := by
    rw [PD.E_to_V_comp_ι i]; infer_instance
  exact IsOpenImmersion.of_comp (PD.E_to_V i) PD.toBundleData.V.ι

/-- Finite open cover of `V` by `{ E i }`. -/
noncomputable def covV : PD.toBundleData.V.toScheme.OpenCover where
  I₀ := ULift.{u} (Fin D.r)
  X i := (PD.toBundleData.E i.down).toScheme
  f i := PD.E_to_V i.down
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun v => ?_, fun _ => by dsimp; infer_instance⟩
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp v.2
    exact ⟨⟨i⟩, ⟨v.1, hi⟩,
      Subtype.ext (homOfLE_apply_val (le_iSup PD.toBundleData.E i) ⟨v.1, hi⟩)⟩

/-- Glued closed immersion `ι_glued : X ⟶ Y_glued`. -/
noncomputable def ι_glued : X ⟶ PD.Y_glued :=
  PD.covX.glueMorphisms (fun i => PD.ι_loc i.down ≫ PD.ι_Y i.down) (by
    rintro ⟨i⟩ ⟨j⟩
    let α : pullback (D.U i).ι (D.U j).ι ⟶ (PD.U_ij i j).toScheme :=
      IsOpenImmersion.lift (PD.U_ij i j).ι (pullback.fst (D.U i).ι (D.U j).ι) (by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨x, rfl⟩
        have hcond : (pullback.fst (D.U i).ι (D.U j).ι ≫ (D.U i).ι) x =
            (pullback.snd (D.U i).ι (D.U j).ι ≫ (D.U j).ι) x :=
          congr_arg (fun m : pullback (D.U i).ι (D.U j).ι ⟶ X => m x) pullback.condition
        change (pullback.fst (D.U i).ι (D.U j).ι ≫ (D.U i).ι) x ∈ D.U j
        rw [hcond]
        exact (pullback.snd (D.U i).ι (D.U j).ι x).2)
    have hα_fst : α ≫ (PD.U_ij i j).ι = pullback.fst (D.U i).ι (D.U j).ι :=
      IsOpenImmersion.lift_fac _ _ _
    have hα_snd : α ≫ PD.u_ij i j ≫ (PD.U_ij j i).ι = pullback.snd (D.U i).ι (D.U j).ι := by
      rw [← cancel_mono (D.U j).ι, Category.assoc, Category.assoc, PD.u_ij_comp i j,
        ← Category.assoc, hα_fst, pullback.condition]
    calc pullback.fst (D.U i).ι (D.U j).ι ≫ PD.ι_loc i ≫ PD.ι_Y i
        = α ≫ ((PD.U_ij i j).ι ≫ PD.ι_loc i) ≫ PD.ι_Y i := by
          rw [← hα_fst]; simp only [Category.assoc]
      _ = α ≫ PD.ι_ij i j ≫ (PD.Y_ij i j).ι ≫ PD.ι_Y i := by
          rw [← PD.ι_ij_comp_ι i j]; simp only [Category.assoc]
      _ = α ≫ PD.ι_ij i j ≫ PD.t_ij i j ≫ (PD.Y_ij j i).ι ≫ PD.ι_Y j := by
          rw [← PD.glue_cond_Y i j]
      _ = α ≫ PD.u_ij i j ≫ PD.ι_ij j i ≫ (PD.Y_ij j i).ι ≫ PD.ι_Y j := by
          rw [← Category.assoc (PD.ι_ij i j), PD.ι_ij_comp_t_ij i j, Category.assoc]
      _ = (α ≫ PD.u_ij i j ≫ (PD.U_ij j i).ι) ≫ PD.ι_loc j ≫ PD.ι_Y j := by
          rw [← Category.assoc (PD.ι_ij j i), PD.ι_ij_comp_ι j i]; simp only [Category.assoc]
      _ = pullback.snd (D.U i).ι (D.U j).ι ≫ PD.ι_loc j ≫ PD.ι_Y j := by rw [hα_snd])

lemma U_comp_ι_glued (i : Fin D.r) :
    (D.U i).ι ≫ PD.ι_glued = PD.ι_loc i ≫ PD.ι_Y i :=
  PD.covX.ι_glueMorphisms _ _ ⟨i⟩

/-- Glued proper surjection `p_glued : V ⟶ Y_glued`. -/
noncomputable def p_glued : PD.toBundleData.V.toScheme ⟶ PD.Y_glued :=
  PD.covV.glueMorphisms (fun i => PD.p_loc i.down ≫ PD.ι_Y i.down) (by
    rintro ⟨i⟩ ⟨j⟩
    have hcond_mor : pullback.fst (PD.E_to_V i) (PD.E_to_V j) ≫ (PD.toBundleData.E i).ι =
        pullback.snd (PD.E_to_V i) (PD.E_to_V j) ≫ (PD.toBundleData.E j).ι := by
      calc pullback.fst (PD.E_to_V i) (PD.E_to_V j) ≫ (PD.toBundleData.E i).ι
          = (pullback.fst (PD.E_to_V i) (PD.E_to_V j) ≫ PD.E_to_V i) ≫ PD.toBundleData.V.ι := by
            rw [← PD.E_to_V_comp_ι i, Category.assoc]
        _ = (pullback.snd (PD.E_to_V i) (PD.E_to_V j) ≫ PD.E_to_V j) ≫ PD.toBundleData.V.ι := by
            rw [pullback.condition]
        _ = pullback.snd (PD.E_to_V i) (PD.E_to_V j) ≫ (PD.toBundleData.E j).ι := by
            rw [Category.assoc, PD.E_to_V_comp_ι j]
    let α : pullback (PD.E_to_V i) (PD.E_to_V j) ⟶ (PD.E_ij i j).toScheme :=
      IsOpenImmersion.lift (PD.E_ij i j).ι (pullback.fst (PD.E_to_V i) (PD.E_to_V j)) (by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨x, rfl⟩
        have hpt := congr_arg (fun m : pullback (PD.E_to_V i) (PD.E_to_V j) ⟶ PD.toBundleData.Vbar => m x) hcond_mor
        change (pullback.fst (PD.E_to_V i) (PD.E_to_V j) ≫ (PD.toBundleData.E i).ι) x ∈ PD.toBundleData.E j
        rw [hpt]
        exact (pullback.snd (PD.E_to_V i) (PD.E_to_V j) x).2)
    have hα_fst : α ≫ (PD.E_ij i j).ι = pullback.fst (PD.E_to_V i) (PD.E_to_V j) :=
      IsOpenImmersion.lift_fac _ _ _
    have hα_snd : α ≫ PD.e_ij i j ≫ (PD.E_ij j i).ι = pullback.snd (PD.E_to_V i) (PD.E_to_V j) := by
      rw [← cancel_mono (PD.toBundleData.E j).ι]
      calc (α ≫ PD.e_ij i j ≫ (PD.E_ij j i).ι) ≫ (PD.toBundleData.E j).ι
          = α ≫ (PD.e_ij i j ≫ (PD.E_ij j i).ι ≫ (PD.toBundleData.E j).ι) := by
            simp only [Category.assoc]
        _ = (α ≫ (PD.E_ij i j).ι) ≫ (PD.toBundleData.E i).ι := by
            rw [PD.e_ij_comp i j, Category.assoc]
        _ = pullback.fst (PD.E_to_V i) (PD.E_to_V j) ≫ (PD.toBundleData.E i).ι := by rw [hα_fst]
        _ = pullback.snd (PD.E_to_V i) (PD.E_to_V j) ≫ (PD.toBundleData.E j).ι := hcond_mor
    calc pullback.fst (PD.E_to_V i) (PD.E_to_V j) ≫ PD.p_loc i ≫ PD.ι_Y i
        = α ≫ ((PD.E_ij i j).ι ≫ PD.p_loc i) ≫ PD.ι_Y i := by
          rw [← hα_fst]; simp only [Category.assoc]
      _ = α ≫ PD.p_ij i j ≫ (PD.Y_ij i j).ι ≫ PD.ι_Y i := by
          rw [← PD.p_ij_comp_ι i j]; simp only [Category.assoc]
      _ = α ≫ PD.p_ij i j ≫ PD.t_ij i j ≫ (PD.Y_ij j i).ι ≫ PD.ι_Y j := by
          rw [← PD.glue_cond_Y i j]
      _ = α ≫ PD.e_ij i j ≫ PD.p_ij j i ≫ (PD.Y_ij j i).ι ≫ PD.ι_Y j := by
          rw [← Category.assoc (PD.p_ij i j), PD.p_ij_comp_t_ij i j, Category.assoc]
      _ = (α ≫ PD.e_ij i j ≫ (PD.E_ij j i).ι) ≫ PD.p_loc j ≫ PD.ι_Y j := by
          rw [← Category.assoc (PD.p_ij j i), PD.p_ij_comp_ι j i]; simp only [Category.assoc]
      _ = pullback.snd (PD.E_to_V i) (PD.E_to_V j) ≫ PD.p_loc j ≫ PD.ι_Y j := by rw [hα_snd])

lemma E_comp_p_glued (i : Fin D.r) :
    PD.E_to_V i ≫ PD.p_glued = PD.p_loc i ≫ PD.ι_Y i :=
  PD.covV.ι_glueMorphisms _ _ ⟨i⟩

lemma ι_glued_comp_g_glued : PD.ι_glued ≫ PD.g_glued = f := by
  apply PD.covX.hom_ext
  rintro ⟨i⟩
  change (D.U i).ι ≫ PD.ι_glued ≫ PD.g_glued = (D.U i).ι ≫ f
  rw [← Category.assoc, PD.U_comp_ι_glued i, Category.assoc, PD.ι_comp_g_glued i,
    PD.ι_loc_comp_g_loc i]

lemma p_glued_comp_g_glued :
    PD.p_glued ≫ PD.g_glued = PD.toBundleData.V.ι ≫ PD.toBundleData.toSpecK := by
  apply PD.covV.hom_ext
  rintro ⟨i⟩
  change PD.E_to_V i ≫ PD.p_glued ≫ PD.g_glued =
    PD.E_to_V i ≫ PD.toBundleData.V.ι ≫ PD.toBundleData.toSpecK
  calc PD.E_to_V i ≫ PD.p_glued ≫ PD.g_glued
      = (PD.E_to_V i ≫ PD.p_glued) ≫ PD.g_glued := by rw [Category.assoc]
    _ = PD.p_loc i ≫ PD.ι_Y i ≫ PD.g_glued := by rw [PD.E_comp_p_glued i, Category.assoc]
    _ = PD.p_loc i ≫ PD.g_loc i := by rw [PD.ι_comp_g_glued i]
    _ = (PD.toBundleData.E i).ι ≫ PD.toBundleData.toSpecK := PD.p_loc_comp_g_loc i
    _ = PD.E_to_V i ≫ PD.toBundleData.V.ι ≫ PD.toBundleData.toSpecK := by
        rw [← PD.E_to_V_comp_ι i, Category.assoc]

lemma ι_glued_preimage_opensRange (i : Fin D.r) :
    PD.ι_glued ⁻¹ᵁ (PD.ι_Y i).opensRange = D.U i := by
  ext x
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp (by rw [D.hU_cover]; trivial : x ∈ iSup D.U)
  have hx_eq : PD.ι_glued x = PD.ι_Y j (PD.ι_loc j ⟨x, hj⟩) :=
    congr_arg (fun m => m ⟨x, hj⟩) (PD.U_comp_ι_glued j)
  change PD.ι_glued x ∈ Set.range (PD.ι_Y i) ↔ x ∈ D.U i
  rw [hx_eq]
  constructor
  · rintro ⟨y, hy⟩
    have hrel := (PD.ι_Y_eq_iff j i (PD.ι_loc j ⟨x, hj⟩) y).mp hy.symm
    obtain ⟨v, hv1, _⟩ := hrel
    have hmem : (⟨x, hj⟩ : (D.U j).toScheme) ∈ PD.ι_loc j ⁻¹ᵁ PD.Y_ij j i := by
      change PD.ι_loc j ⟨x, hj⟩ ∈ PD.Y_ij j i
      rw [← hv1]; exact v.2
    rw [PD.ι_loc_preimage_Y_ij j i] at hmem
    exact hmem
  · intro hi
    have hmem : PD.ι_loc j ⟨x, hj⟩ ∈ PD.Y_ij j i := by
      change (⟨x, hj⟩ : (D.U j).toScheme) ∈ PD.ι_loc j ⁻¹ᵁ PD.Y_ij j i
      rw [PD.ι_loc_preimage_Y_ij j i]; exact hi
    refine ⟨(PD.h_ij_fun j i ⟨PD.ι_loc j ⟨x, hj⟩, hmem⟩).1, ?_⟩
    exact ((PD.ι_Y_eq_iff j i (PD.ι_loc j ⟨x, hj⟩) _).mpr ⟨⟨PD.ι_loc j ⟨x, hj⟩, hmem⟩, rfl, rfl⟩).symm

lemma p_glued_preimage_opensRange (i : Fin D.r) :
    PD.p_glued ⁻¹ᵁ (PD.ι_Y i).opensRange =
      PD.toBundleData.V.ι ⁻¹ᵁ PD.toBundleData.E i := by
  ext v
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp v.2
  have hv_eq : PD.p_glued v = PD.ι_Y j (PD.p_loc j ⟨v.1, hj⟩) := by
    have h0 := congr_arg (fun m => m ⟨v.1, hj⟩) (PD.E_comp_p_glued j)
    have hv_hom : PD.E_to_V j ⟨v.1, hj⟩ = v := Subtype.ext (homOfLE_apply_val _ _)
    change PD.p_glued (PD.E_to_V j ⟨v.1, hj⟩) = _ at h0
    rwa [hv_hom] at h0
  change PD.p_glued v ∈ Set.range (PD.ι_Y i) ↔ v.1 ∈ PD.toBundleData.E i
  rw [hv_eq]
  constructor
  · rintro ⟨y, hy⟩
    have hrel := (PD.ι_Y_eq_iff j i (PD.p_loc j ⟨v.1, hj⟩) y).mp hy.symm
    obtain ⟨w, hw1, _⟩ := hrel
    have hmem : (⟨v.1, hj⟩ : (PD.toBundleData.E j).toScheme) ∈ PD.p_loc j ⁻¹ᵁ PD.Y_ij j i := by
      change PD.p_loc j ⟨v.1, hj⟩ ∈ PD.Y_ij j i
      rw [← hw1]; exact w.2
    rw [PD.p_loc_preimage_Y_ij j i] at hmem
    exact hmem
  · intro hi
    have hmem : PD.p_loc j ⟨v.1, hj⟩ ∈ PD.Y_ij j i := by
      change (⟨v.1, hj⟩ : (PD.toBundleData.E j).toScheme) ∈ PD.p_loc j ⁻¹ᵁ PD.Y_ij j i
      rw [PD.p_loc_preimage_Y_ij j i]; exact hi
    refine ⟨(PD.h_ij_fun j i ⟨PD.p_loc j ⟨v.1, hj⟩, hmem⟩).1, ?_⟩
    exact ((PD.ι_Y_eq_iff j i (PD.p_loc j ⟨v.1, hj⟩) _).mpr ⟨⟨PD.p_loc j ⟨v.1, hj⟩, hmem⟩, rfl, rfl⟩).symm

lemma iSup_opensRange_ι_Y :
    (⨆ i : Fin D.r, (PD.ι_Y i).opensRange) = ⊤ := by
  ext y
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨⟨i⟩, y0, rfl⟩ := PD.glueData.ι_jointly_surjective y
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, y0, rfl⟩

lemma isClosedImmersion_ι_glued : IsClosedImmersion PD.ι_glued := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) _
    PD.iSup_opensRange_ι_Y]
  intro i
  have h1 : (PD.ι_glued ∣_ (PD.ι_Y i).opensRange) =
      (Scheme.isoOfEq X (PD.ι_glued_preimage_opensRange i)).hom ≫
        PD.ι_loc i ≫ (PD.ι_Y i).isoOpensRange.hom := by
    rw [← cancel_mono (PD.ι_Y i).opensRange.ι, morphismRestrict_ι, Category.assoc,
      Category.assoc, Scheme.Hom.isoOpensRange_hom_ι, ← PD.U_comp_ι_glued i,
      ← Category.assoc, Scheme.isoOfEq_hom_ι]
  rw [h1]
  have : IsClosedImmersion (PD.ι_loc i) := PD.isClosedImmersion_ι_loc i
  infer_instance

lemma isProper_p_glued : IsProper PD.p_glued := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsProper) _
    PD.iSup_opensRange_ι_Y]
  intro i
  let U_pre := PD.p_glued ⁻¹ᵁ (PD.ι_Y i).opensRange
  let f_hom : U_pre.toScheme ⟶ (PD.toBundleData.E i).toScheme :=
    IsOpenImmersion.lift (PD.toBundleData.E i).ι (U_pre.ι ≫ PD.toBundleData.V.ι) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨⟨v, hv⟩, rfl⟩
      exact (Set.ext_iff.mp (congr_arg SetLike.coe (PD.p_glued_preimage_opensRange i)) v).mp hv)
  let f_inv : (PD.toBundleData.E i).toScheme ⟶ U_pre.toScheme :=
    IsOpenImmersion.lift U_pre.ι (PD.E_to_V i) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨e, rfl⟩
      have heq : (PD.E_to_V i e).1 = e.1 := homOfLE_apply_val (le_iSup PD.toBundleData.E i) e
      have hmem : (PD.E_to_V i e).1 ∈ PD.toBundleData.E i := heq.symm ▸ e.2
      exact (Set.ext_iff.mp (congr_arg SetLike.coe (PD.p_glued_preimage_opensRange i)) (PD.E_to_V i e)).mpr hmem)
  have hf_hom : f_hom ≫ (PD.toBundleData.E i).ι = U_pre.ι ≫ PD.toBundleData.V.ι :=
    IsOpenImmersion.lift_fac _ _ _
  have hf_inv : f_inv ≫ U_pre.ι = PD.E_to_V i :=
    IsOpenImmersion.lift_fac _ _ _
  let isoE : U_pre.toScheme ≅ (PD.toBundleData.E i).toScheme :=
    { hom := f_hom
      inv := f_inv
      hom_inv_id := by
        apply (cancel_mono (U_pre.ι ≫ PD.toBundleData.V.ι)).mp
        exact (Category.assoc f_hom f_inv _).trans
          ((congr_arg (f_hom ≫ ·) ((Category.assoc f_inv U_pre.ι _).symm.trans
            ((congr_arg (· ≫ PD.toBundleData.V.ι) hf_inv).trans (PD.E_to_V_comp_ι i)))).trans
            (hf_hom.trans (Category.id_comp _).symm))
      inv_hom_id := by
        apply (cancel_mono (PD.toBundleData.E i).ι).mp
        exact (Category.assoc f_inv f_hom _).trans
          ((congr_arg (f_inv ≫ ·) hf_hom).trans
            (((Category.assoc f_inv U_pre.ι _).symm.trans
              ((congr_arg (· ≫ PD.toBundleData.V.ι) hf_inv).trans (PD.E_to_V_comp_ι i))).trans
              (Category.id_comp _).symm)) }
  have h1 : (PD.p_glued ∣_ (PD.ι_Y i).opensRange) =
      isoE.hom ≫ PD.p_loc i ≫ (PD.ι_Y i).isoOpensRange.hom := by
    rw [← cancel_mono (PD.ι_Y i).opensRange.ι, morphismRestrict_ι, Category.assoc,
      Category.assoc, Scheme.Hom.isoOpensRange_hom_ι, ← PD.E_comp_p_glued i,
      ← Category.assoc]
    congr 1
    rw [← cancel_mono PD.toBundleData.V.ι, Category.assoc, PD.E_to_V_comp_ι i]
    exact (IsOpenImmersion.lift_fac _ _ _).symm
  rw [h1]
  have : IsIso isoE.hom := isoE.isIso_hom
  have : IsProper (PD.p_loc i) := PD.isProper_p_loc i
  infer_instance

lemma surjective_p_glued : Surjective PD.p_glued := by
  constructor
  intro y
  obtain ⟨⟨i⟩, y0, rfl⟩ := PD.glueData.ι_jointly_surjective y
  obtain ⟨e, he⟩ := (PD.surjective_p_loc i).surj y0
  refine ⟨PD.E_to_V i e, ?_⟩
  change (PD.E_to_V i ≫ PD.p_glued) e = PD.ι_Y i y0
  rw [PD.E_comp_p_glued i]
  change PD.ι_Y i (PD.p_loc i e) = PD.ι_Y i y0
  rw [he]

lemma locallyOfFiniteType_g_glued : LocallyOfFiniteType PD.g_glued := by
  have : IsZariskiLocalAtSource @LocallyOfFiniteType :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType)
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType) PD.glueData.openCover]
  rintro ⟨i⟩
  change LocallyOfFiniteType (PD.ι_Y i ≫ PD.g_glued)
  rw [PD.ι_comp_g_glued i]
  exact PD.locallyOfFiniteType_g_loc i

lemma quasiCompact_g_glued : QuasiCompact PD.g_glued := by
  have hcompact : CompactSpace PD.Y_glued := by
    rw [← isCompact_univ_iff]
    have huniv : (Set.univ : Set PD.Y_glued) =
        ⋃ i : Fin D.r, ((PD.ι_Y i).opensRange : Set PD.Y_glued) := by
      ext y
      simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
      obtain ⟨⟨i⟩, y0, rfl⟩ := PD.glueData.ι_jointly_surjective y
      exact ⟨i, y0, rfl⟩
    rw [huniv]
    refine isCompact_iUnion fun i => ?_
    have : IsCompact (Set.univ : Set (PD.Y i)) := isCompact_univ
    simpa [Set.image_univ] using this.image (PD.ι_Y i).continuous
  refine ⟨fun U _ _ => ?_⟩
  by_cases hU : U.Nonempty
  · obtain ⟨pt, hpt⟩ := hU
    have hpre : PD.g_glued ⁻¹' U = Set.univ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      have hpt_eq : PD.g_glued y = pt := PrimeSpectrum.ext
        (((Ideal.eq_bot_or_top _).resolve_right (PD.g_glued y).isPrime.ne_top).trans
          ((Ideal.eq_bot_or_top _).resolve_right pt.isPrime.ne_top).symm)
      rwa [hpt_eq]
    rw [hpre]
    exact isCompact_univ
  · rw [Set.not_nonempty_iff_eq_empty.mp hU, Set.preimage_empty]
    exact isCompact_empty

lemma isIntegral_Y_glued : IsIntegral PD.Y_glued := by
  have : IsReduced PD.Y_glued := by
    have : ∀ i, IsReduced (PD.glueData.openCover.X i) := fun i =>
      inferInstanceAs (IsReduced (PD.Y i.down))
    exact IsReduced.of_openCover PD.Y_glued PD.glueData.openCover
  have : IrreducibleSpace PD.Y_glued := by
    have : IsIntegral PD.toBundleData.V.toScheme := PD.toBundleData.isIntegral_V
    have hV_irred : IsIrreducible (Set.univ : Set PD.toBundleData.V.toScheme) :=
      IrreducibleSpace.isIrreducible_univ _
    have hY_irred : IsIrreducible (Set.univ : Set PD.Y_glued) := by
      have himg : PD.p_glued '' (Set.univ : Set PD.toBundleData.V.toScheme) = Set.univ := by
        rw [Set.image_univ, Set.range_eq_univ]
        exact PD.surjective_p_glued.surj
      rw [← himg]
      exact hV_irred.image PD.p_glued PD.p_glued.continuous.continuousOn
    exact { isPreirreducible_univ := hY_irred.isPreirreducible,
            toNonempty := ⟨hY_irred.nonempty.choose⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced PD.Y_glued

lemma isSeparated_g_glued : IsSeparated PD.g_glued := by
  have : IsProper PD.p_glued := PD.isProper_p_glued
  have : Surjective PD.p_glued := PD.surjective_p_glued
  have : IsSeparated (PD.p_glued ≫ PD.g_glued) := by
    rw [PD.p_glued_comp_g_glued]
    have : IsSeparated PD.toBundleData.toSpecK := PD.toBundleData.isSeparated_toSpecK
    infer_instance
  exact isSeparated_of_comp_surjective_universallyClosed PD.p_glued PD.g_glued

end SeparatedGluing

end PrimaryData

/-! ### Final Main Theorem -/

theorem main_proof :
    ∀ (k : Type u) [Field k] (X : Scheme.{u})
      (f : X ⟶ Spec (CommRingCat.of k)),
      LocallyOfFiniteType f → QuasiCompact f → ¬ IsReduced X →
      IsIntegral X.nilradical.subscheme → IsSeparated (X.nilradical.subschemeι ≫ f) →
      ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (CommRingCat.of k)) (i : X ⟶ Y),
        IsIntegral Y ∧ IsSeparated g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧
          IsClosedImmersion i ∧ i ≫ g = f := by
  intro k _ X f hft hqc _ hred_int hred_sep
  have : IsSeparated f := isSeparated_of_nilradical f
  have : Nonempty X := by
    have : Nonempty X.nilradical.subscheme := hred_int.nonempty
    exact Nonempty.map X.nilradical.subschemeι this
  obtain ⟨D⟩ := exists_coverData k X f
  obtain ⟨PD⟩ := exists_primaryData D
  exact ⟨PD.Y_glued, PD.g_glued, PD.ι_glued,
    PD.isIntegral_Y_glued, PD.isSeparated_g_glued, PD.locallyOfFiniteType_g_glued,
    PD.quasiCompact_g_glued, PD.isClosedImmersion_ι_glued, PD.ι_glued_comp_g_glued⟩

end MO514451

end Part5

theorem OMA.solution : type_of% @OMA.S_mo_514451.main :=
  MO514451.main_proof
