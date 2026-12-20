import OMAStatements.S_mo_321635

/-!
Complete proof of `OMA.S_mo_321635.main` (MathOverflow 321635: Hilbert schemes of points on toric
surfaces).
-/

namespace OMA.P_mo_321635

open OMA.S_mo_321635

noncomputable section

private lemma ama_algHom_ext {k M B : Type} [CommSemiring k] [AddMonoid M] [Semiring B]
    [Algebra k B] {φ₁ φ₂ : AddMonoidAlgebra k M →ₐ[k] B}
    (h : ∀ m : M, φ₁ (AddMonoidAlgebra.single m 1) = φ₂ (AddMonoidAlgebra.single m 1)) :
    φ₁ = φ₂ :=
  (AddMonoidAlgebra.lift k B M).symm.injective (MonoidHom.ext fun m => by
    simpa [AddMonoidAlgebra.of_apply] using h (Multiplicative.toAdd m))

private lemma ama_as_sum {k M : Type} [Semiring k] [AddMonoid M] (x : AddMonoidAlgebra k M) :
    x = ∑ m ∈ x.coeff.support, AddMonoidAlgebra.single m (x.coeff m) := by
  apply AddMonoidAlgebra.ext
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [AddMonoidAlgebra.coeff_single]
  exact (Finsupp.sum_single x.coeff).symm

private lemma ama_mapDomain_injective {k M N : Type} [Semiring k] {f : M → N}
    (hf : Function.Injective f) :
    Function.Injective (AddMonoidAlgebra.mapDomain (R := k) f) :=
  fun _ _ hxy => AddMonoidAlgebra.coeff_injective
    (Finsupp.mapDomain_injective hf (congr_arg AddMonoidAlgebra.coeff hxy))

private lemma ama_single_pow {k M : Type} [CommSemiring k] [AddCommMonoid M] (m : M) (n : ℕ) :
    (AddMonoidAlgebra.single m (1 : k)) ^ n = AddMonoidAlgebra.single (n • m) 1 := by
  induction n with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ n ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]

private lemma ama_prod_single {k M ι : Type} [CommSemiring k] [AddCommMonoid M]
    (s : Finset ι) (f : ι → M) :
    (∏ i ∈ s, AddMonoidAlgebra.single (f i) (1 : k)) = AddMonoidAlgebra.single (∑ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, AddMonoidAlgebra.single_mul_single, one_mul, Finset.sum_insert ha]

private lemma ama_mapDomain_finsetSum {k M N ι : Type} [CommSemiring k] [AddMonoid M] [AddMonoid N]
    (f : M →+ N) (s : Finset ι) (g : ι → AddMonoidAlgebra k M) :
    AddMonoidAlgebra.mapDomain f (∑ i ∈ s, g i) = ∑ i ∈ s, AddMonoidAlgebra.mapDomain f (g i) :=
  map_sum (AddMonoidAlgebra.mapDomainAlgHom k k f) g s

private lemma derivation_finsetSum_apply {k A M ι : Type} [CommSemiring k] [CommSemiring A]
    [Algebra k A] [AddCommMonoid M] [Module A M] [Module k M] [IsScalarTower k A M]
    (s : Finset ι) (f : ι → Derivation k A M) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, ih]

/-! ## Section 1: Complete Classification of Finite Smooth Toric Surface Fans -/

private def gl2OfBasis (v w : Fin 2 → ℤ) (hdet : |det2 v w| = 1) :
    Matrix.GeneralLinearGroup (Fin 2) ℤ := by
  set ε : ℤ := det2 v w
  have hε2 : ε * ε = 1 := by
    have h1 : ε = 1 ∨ ε = -1 := abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdet
    rcases h1 with h | h <;> simp [h]
  have hεdet : ε * (v 0 * w 1 - v 1 * w 0) = 1 := hε2
  refine
    { val := !![v 0, w 0; v 1, w 1]
      inv := !![ε * w 1, -ε * w 0; -ε * v 1, ε * v 0]
      val_inv := ?_
      inv_val := ?_ }
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hεdet
    · ring
    · ring
    · linear_combination hεdet
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hεdet
    · ring
    · ring
    · linear_combination hεdet

private lemma gl2OfBasis_e2_0 (v w : Fin 2 → ℤ) (hdet : |det2 v w| = 1) :
    ((gl2OfBasis v w hdet : Matrix (Fin 2) (Fin 2) ℤ).mulVec e2_0) = v := by
  ext i
  fin_cases i <;>
    simp [gl2OfBasis, e2_0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma gl2OfBasis_e2_1 (v w : Fin 2 → ℤ) (hdet : |det2 v w| = 1) :
    ((gl2OfBasis v w hdet : Matrix (Fin 2) (Fin 2) ℤ).mulVec e2_1) = w := by
  ext i
  fin_cases i <;>
    simp [gl2OfBasis, e2_1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma gl2_mulVec_injective (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    Function.Injective (g : Matrix (Fin 2) (Fin 2) ℤ).mulVec := by
  intro x y hxy
  have hinv : (g⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    exact_mod_cast g.inv_mul
  have := congr_arg (g⁻¹ : Matrix (Fin 2) (Fin 2) ℤ).mulVec hxy
  simpa only [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] using this

private lemma surfaceFan_ext {F₁ F₂ : SmoothSurfaceFan}
    (hr : F₁.rays = F₂.rays) (hc : F₁.cones2 = F₂.cones2) : F₁ = F₂ := by
  cases F₁; cases F₂
  simp only at hr hc
  subst hr; subst hc; rfl

private lemma ray_ne_zero (F : SmoothSurfaceFan) {v : Fin 2 → ℤ} (hv : v ∈ F.rays) : v ≠ 0 := by
  intro h0
  have hg := F.rays_primitive v hv
  simp [h0] at hg

private lemma fin2_card_eq_of_bijective_divMap (F : SmoothSurfaceFan)
    (hinj : Function.Injective (divMap F)) (hsurj : Function.Surjective (divMap F)) :
    F.rays.card = 2 := by
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] (F.rays → ℤ) :=
    LinearEquiv.ofBijective
      { toFun := divMap F
        map_add' := (divMap F).map_add
        map_smul' := fun c x => by
          ext ρ
          simp only [divMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pair2, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply]
          ring }
      ⟨hinj, hsurj⟩
  have hr := LinearEquiv.finrank_eq e
  simp only [Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hr
  exact hr.symm

private lemma det2_abs_eq_one_of_surj_two (v w : Fin 2 → ℤ) (hne : v ≠ w)
    (hsurj : Function.Surjective (fun m : Fin 2 → ℤ => (pair2 m v, pair2 m w))) :
    |det2 v w| = 1 := by
  obtain ⟨m₀, hm₀⟩ := hsurj (1, 0)
  obtain ⟨m₁, hm₁⟩ := hsurj (0, 1)
  have hm₀v : m₀ 0 * v 0 + m₀ 1 * v 1 = 1 := (Prod.mk.inj hm₀).1
  have hm₀w : m₀ 0 * w 0 + m₀ 1 * w 1 = 0 := (Prod.mk.inj hm₀).2
  have hm₁v : m₁ 0 * v 0 + m₁ 1 * v 1 = 0 := (Prod.mk.inj hm₁).1
  have hm₁w : m₁ 0 * w 0 + m₁ 1 * w 1 = 1 := (Prod.mk.inj hm₁).2
  have hprod : (m₀ 0 * m₁ 1 - m₀ 1 * m₁ 0) * det2 v w = 1 := by
    simp only [det2]
    calc (m₀ 0 * m₁ 1 - m₀ 1 * m₁ 0) * (v 0 * w 1 - v 1 * w 0)
        = (m₀ 0 * v 0 + m₀ 1 * v 1) * (m₁ 0 * w 0 + m₁ 1 * w 1) -
          (m₀ 0 * w 0 + m₀ 1 * w 1) * (m₁ 0 * v 0 + m₁ 1 * v 1) := by ring
      _ = 1 * 1 - 0 * 0 := by rw [hm₀v, hm₁w, hm₀w, hm₁v]
      _ = 1 := by ring
  have hu : IsUnit (det2 v w) := isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact hprod⟩
  rcases Int.isUnit_iff.mp hu with h | h <;> simp [h]

private lemma part1_fan_classification (F : SmoothSurfaceFan) :
    (IsAffinePlaneFan F ↔
      ∃ g : Matrix.GeneralLinearGroup (Fin 2) ℤ, fanMapGL2 g affinePlaneFan = F) ∧
    (UnitLattice F ≠ ⊥ ∨
      (UnitLattice F = ⊥ ∧ Nontrivial (PicGroup F)) ∨
      (UnitLattice F = ⊥ ∧ Subsingleton (PicGroup F) ∧ F.cones2 = ∅ ∧
        ∃ g : Matrix.GeneralLinearGroup (Fin 2) ℤ, fanMapGL2 g puncturedPlaneFan = F) ∨
      IsAffinePlaneFan F) := by
  constructor
  · constructor
    · intro ⟨hr, hc⟩
      obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp (by omega : 0 < F.cones2.card)
      induction c using Sym2.ind with
      | _ v w =>
        have hv : v ∈ F.rays := F.cones2_rays s(v, w) hc_mem v (by simp)
        have hw : w ∈ F.rays := F.cones2_rays s(v, w) hc_mem w (by simp)
        have hdet : |det2 v w| = 1 := F.cones2_smooth s(v, w) hc_mem v w rfl
        have hne : v ≠ w := by
          intro h; subst h; simp [det2, mul_comm] at hdet
        have hrays : F.rays = {v, w} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · rw [hr, Finset.card_pair hne]
        have hcones : F.cones2 = {s(v, w)} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; exact hc_mem
          · rw [hc, Finset.card_singleton]
        refine ⟨gl2OfBasis v w hdet, surfaceFan_ext ?_ ?_⟩
        · change (affinePlaneFan.rays.image _ ) = F.rays
          rw [hrays]
          simp only [affinePlaneFan, Finset.image_insert, Finset.image_singleton,
            gl2OfBasis_e2_0, gl2OfBasis_e2_1]
        · change (affinePlaneFan.cones2.image _) = F.cones2
          rw [hcones]
          simp only [affinePlaneFan, Finset.image_singleton, Sym2.map_pair_eq,
            gl2OfBasis_e2_0, gl2OfBasis_e2_1]
    · rintro ⟨g, rfl⟩
      refine ⟨?_, ?_⟩
      · change (affinePlaneFan.rays.image (g : Matrix (Fin 2) (Fin 2) ℤ).mulVec).card = 2
        rw [Finset.card_image_of_injective _ (gl2_mulVec_injective g)]
        decide
      · change (affinePlaneFan.cones2.image
          (Sym2.map (g : Matrix (Fin 2) (Fin 2) ℤ).mulVec)).card = 1
        simp [affinePlaneFan]
  · by_cases hu : UnitLattice F = ⊥
    · by_cases hp : Subsingleton (PicGroup F)
      · have hinj : Function.Injective (divMap F) := by
          rw [← AddMonoidHom.ker_eq_bot_iff]
          exact hu
        have hsurj : Function.Surjective (divMap F) := by
          intro y
          have h0 : (QuotientAddGroup.mk y : PicGroup F) = 0 := Subsingleton.elim _ _
          rw [QuotientAddGroup.eq_zero_iff] at h0
          exact h0
        have hcard : F.rays.card = 2 := fin2_card_eq_of_bijective_divMap F hinj hsurj
        obtain ⟨v, w, hne, hrays⟩ := Finset.card_eq_two.mp hcard
        have hv : v ∈ F.rays := by rw [hrays]; simp
        have hw : w ∈ F.rays := by rw [hrays]; simp
        have hpair_surj : Function.Surjective (fun m : Fin 2 → ℤ => (pair2 m v, pair2 m w)) := by
          intro ⟨a, b⟩
          obtain ⟨m, hm⟩ := hsurj (fun ρ => if ρ.1 = v then a else b)
          refine ⟨m, Prod.ext ?_ ?_⟩
          · have := congr_fun hm ⟨v, hv⟩
            simpa [divMap] using this
          · have := congr_fun hm ⟨w, hw⟩
            simpa [divMap, hne.symm] using this
        have hdet : |det2 v w| = 1 := det2_abs_eq_one_of_surj_two v w hne hpair_surj
        by_cases hc : F.cones2 = ∅
        · right; right; left
          refine ⟨hu, hp, hc, gl2OfBasis v w hdet, surfaceFan_ext ?_ ?_⟩
          · change (puncturedPlaneFan.rays.image _) = F.rays
            rw [hrays]
            simp only [puncturedPlaneFan, Finset.image_insert, Finset.image_singleton,
              gl2OfBasis_e2_0, gl2OfBasis_e2_1]
          · change (puncturedPlaneFan.cones2.image _) = F.cones2
            rw [hc]
            simp [puncturedPlaneFan]
        · right; right; right
          refine ⟨hcard, ?_⟩
          obtain ⟨c₀, hc₀⟩ := Finset.nonempty_iff_ne_empty.mpr hc
          have hcones_eq : F.cones2 = {s(v, w)} := by
            ext c
            simp only [Finset.mem_singleton]
            constructor
            · intro hcm
              induction c using Sym2.ind with
              | _ x y =>
                have hx := F.cones2_rays s(x, y) hcm x (by simp)
                have hy := F.cones2_rays s(x, y) hcm y (by simp)
                have hxy_det := F.cones2_smooth s(x, y) hcm x y rfl
                have hxy_ne : x ≠ y := by intro h; subst h; simp [det2, mul_comm] at hxy_det
                rw [hrays] at hx hy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
                rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
                · exact absurd rfl hxy_ne
                · rfl
                · exact Sym2.eq_swap
                · exact absurd rfl hxy_ne
            · rintro rfl
              induction c₀ using Sym2.ind with
              | _ x y =>
                have hx := F.cones2_rays s(x, y) hc₀ x (by simp)
                have hy := F.cones2_rays s(x, y) hc₀ y (by simp)
                have hxy_det := F.cones2_smooth s(x, y) hc₀ x y rfl
                have hxy_ne : x ≠ y := by intro h; subst h; simp [det2, mul_comm] at hxy_det
                rw [hrays] at hx hy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
                rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
                · exact absurd rfl hxy_ne
                · exact hc₀
                · rwa [Sym2.eq_swap]
                · exact absurd rfl hxy_ne
          rw [hcones_eq, Finset.card_singleton]
      · right; left
        exact ⟨hu, not_subsingleton_iff_nontrivial.mp hp⟩
    · left; exact hu

/-! ## Section 3: Positive Direction of the Main Classification (`IsAffinePlaneFan`, `n = 2`, `2 ≠ 0`) -/

/-- The open smooth 4-dimensional fan `hilb2A2Fan \ {ρ_E}` modeling `U_2(𝔸²) = Hilb^2(𝔸²) \ E`. -/
private def hilb2A2OpenFan : SmoothFan 4 where
  rays := {h2Ray0, h2Ray1, h2Ray2, h2Ray3}
  cones :=
    ({h2Ray0, h2Ray1, h2Ray2} : Finset (Fin 4 → ℤ)).powerset ∪
      ({h2Ray0, h2Ray1, h2Ray3} : Finset (Fin 4 → ℤ)).powerset
  rays_primitive := fun v hv => hilb2A2Fan.rays_primitive v (by
    simp only [hilb2A2Fan, Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto)
  empty_mem := by simp
  cones_subset_rays := by
    intro σ hσ v hv
    simp only [Finset.mem_union, Finset.mem_powerset] at hσ
    rcases hσ with h | h <;> have hm := h hv <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢ <;> tauto
  cones_face_closed := by
    intro σ hσ τ hτ
    simp only [Finset.mem_union, Finset.mem_powerset] at hσ ⊢
    rcases hσ with h | h
    · exact Or.inl (hτ.trans h)
    · exact Or.inr (hτ.trans h)
  rays_mem_cones := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [Finset.mem_union, Finset.mem_powerset, Finset.singleton_subset_iff,
      Finset.mem_insert, Finset.mem_singleton]
    rcases hv with rfl | rfl | rfl | rfl <;> tauto
  cones_smooth := fun σ hσ => hilb2A2Fan.cones_smooth σ (by
    simp only [hilb2A2Fan, Finset.mem_union, Finset.mem_powerset] at hσ ⊢
    rcases hσ with h | h
    · left; exact h.trans (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
    · right; exact h.trans (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto))
  cones_inter := fun σ₁ hσ₁ σ₂ hσ₂ f₁ f₂ heq =>
    hilb2A2Fan.cones_inter σ₁ (by
      simp only [hilb2A2Fan, Finset.mem_union, Finset.mem_powerset] at hσ₁ ⊢
      rcases hσ₁ with h | h
      · left; exact h.trans (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
      · right; exact h.trans (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto))
    σ₂ (by
      simp only [hilb2A2Fan, Finset.mem_union, Finset.mem_powerset] at hσ₂ ⊢
      rcases hσ₂ with h | h
      · left; exact h.trans (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
      · right; exact h.trans (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto))
    f₁ f₂ heq

private lemma fanUnitLattice_hilb2A2OpenFan : fanUnitLattice hilb2A2OpenFan = ⊥ := by
  ext m
  simp only [fanUnitLattice, AddMonoidHom.mem_ker, AddSubgroup.mem_bot]
  constructor
  · intro hm
    have h0 := congr_fun hm ⟨h2Ray0, by simp [hilb2A2OpenFan]⟩
    have h1 := congr_fun hm ⟨h2Ray1, by simp [hilb2A2OpenFan]⟩
    have h2 := congr_fun hm ⟨h2Ray2, by simp [hilb2A2OpenFan]⟩
    have h3 := congr_fun hm ⟨h2Ray3, by simp [hilb2A2OpenFan]⟩
    simp [fanDivMap, pairD, Fin.sum_univ_four, h2Ray0, h2Ray1, h2Ray2, h2Ray3] at h0 h1 h2 h3
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · change m 3 = 0; omega
  · rintro rfl; simp

private lemma alternatingGroup_fin2_eq_bot : alternatingGroup (Fin 2) = ⊥ := by
  ext σ
  simp only [Equiv.Perm.mem_alternatingGroup, Subgroup.mem_bot]
  constructor
  · intro h
    have h0 : σ 0 = 0 ∨ σ 0 = 1 := by have := (σ 0).2; omega
    have h1 : σ 1 = 0 ∨ σ 1 = 1 := by have := (σ 1).2; omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
    · exact Equiv.ext fun i => by fin_cases i <;> simp [h0, h1]
    · exfalso
      have hsw : σ = Equiv.swap (0 : Fin 2) 1 := Equiv.ext fun i => by fin_cases i <;> simp [h0, h1]
      rw [hsw, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at h
      exact absurd h (by decide)
    · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
  · rintro rfl; simp

private def mvPolyEquivAddMonoidAlgebra (k : Type) [CommRing k] (ι : Type) [Fintype ι]
    [DecidableEq ι] :
    MvPolynomial ι k ≃ₐ[k] AddMonoidAlgebra k (ι → ℕ) :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i : ι => AddMonoidAlgebra.single (Pi.single i 1) (1 : k))
    (AddMonoidAlgebra.lift k (MvPolynomial ι k) (ι → ℕ)
      { toFun := fun f => ∏ i : ι, (MvPolynomial.X i : MvPolynomial ι k) ^ (Multiplicative.toAdd f i)
        map_one' := by simp
        map_mul' := fun f g => by
          simp only [toAdd_mul, Pi.add_apply, pow_add, Finset.prod_mul_distrib] })
    (by
      apply ama_algHom_ext
      intro f
      simp only [AlgHom.comp_apply, AlgHom.id_apply, AddMonoidAlgebra.lift_single, one_smul,
        MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, map_prod, map_pow, MvPolynomial.aeval_X,
        ama_single_pow, ama_prod_single]
      congr 1; ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro h; exact absurd (Finset.mem_univ j) h)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X]
      change AddMonoidAlgebra.lift k (MvPolynomial ι k) (ι → ℕ) _
        (AddMonoidAlgebra.single (Pi.single i 1) (1 : k)) = MvPolynomial.X i
      rw [AddMonoidAlgebra.lift_single]
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, one_smul]
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi)

private def fanCoxRing_equiv_mvPoly_of_unitBot (k : Type) [CommRing k] {d : ℕ}
    (Δ : SmoothFan d) (hu : fanUnitLattice Δ = ⊥) :
    FanCoxRing k Δ ≃ₐ[k] MvPolynomial Δ.rays k := by
  let eM : FanCoxMonoid Δ ≃+ (Δ.rays → ℕ) :=
    { toFun := Prod.fst
      invFun := fun f => (f, 0)
      left_inv := fun ⟨f, u⟩ => by
        refine Prod.ext rfl ?_
        apply Subtype.ext
        have : u.1 ∈ (⊥ : AddSubgroup (Fin d → ℤ)) := hu ▸ u.2
        exact (AddSubgroup.mem_bot.mp this).symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact (AddMonoidAlgebra.domCongr k k eM).trans (mvPolyEquivAddMonoidAlgebra k Δ.rays).symm

private lemma fanCoxRing_equiv_mvPoly_rayVar (k : Type) [CommRing k] {d : ℕ}
    (Δ : SmoothFan d) (hu : fanUnitLattice Δ = ⊥) (ρ : Δ.rays) :
    fanCoxRing_equiv_mvPoly_of_unitBot k Δ hu (fanRayVar k Δ ρ) = MvPolynomial.X ρ := by
  apply (mvPolyEquivAddMonoidAlgebra k Δ.rays).injective
  simp only [fanCoxRing_equiv_mvPoly_of_unitBot, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  change AddMonoidAlgebra.domCongr k k _ (AddMonoidAlgebra.single (Pi.single ρ 1, 0) (1 : k)) =
    MvPolynomial.aeval (fun i : Δ.rays => AddMonoidAlgebra.single (Pi.single i 1) (1 : k))
      (MvPolynomial.X ρ)
  rw [AddMonoidAlgebra.domCongr_single, MvPolynomial.aeval_X]
  rfl

private lemma fanIrrelevantIdeal_hilb2A2OpenFan (k : Type) [CommRing k] :
    fanIrrelevantIdeal k hilb2A2OpenFan =
      Ideal.span {fanRayVar k hilb2A2OpenFan ⟨h2Ray2, by simp [hilb2A2OpenFan]⟩,
                  fanRayVar k hilb2A2OpenFan ⟨h2Ray3, by simp [hilb2A2OpenFan]⟩} := by
  set r2 : hilb2A2OpenFan.rays := ⟨h2Ray2, by simp [hilb2A2OpenFan]⟩
  set r3 : hilb2A2OpenFan.rays := ⟨h2Ray3, by simp [hilb2A2OpenFan]⟩
  apply le_antisymm
  · rw [fanIrrelevantIdeal, Ideal.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    simp only [hilb2A2OpenFan, Finset.mem_coe, Finset.mem_union, Finset.mem_powerset] at hσ
    rcases hσ with h | h
    · have hr3_not : r3.1 ∉ σ := fun hm => by
        have := h hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        have hne : h2Ray3 ≠ h2Ray0 ∧ h2Ray3 ≠ h2Ray1 ∧ h2Ray3 ≠ h2Ray2 := by decide
        tauto
      have hdvd : fanRayVar k hilb2A2OpenFan r3 ∣
          ∏ ρ : hilb2A2OpenFan.rays,
            if ρ.1 ∈ σ then (1 : FanCoxRing k hilb2A2OpenFan) else fanRayVar k hilb2A2OpenFan ρ := by
        have hfac := Finset.dvd_prod_of_mem
          (fun ρ : hilb2A2OpenFan.rays =>
            if ρ.1 ∈ σ then (1 : FanCoxRing k hilb2A2OpenFan) else fanRayVar k hilb2A2OpenFan ρ)
          (Finset.mem_univ r3)
        simpa [hr3_not] using hfac
      rcases hdvd with ⟨q, hq⟩
      dsimp only
      rw [hq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · have hr2_not : r2.1 ∉ σ := fun hm => by
        have := h hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        have hne : h2Ray2 ≠ h2Ray0 ∧ h2Ray2 ≠ h2Ray1 ∧ h2Ray2 ≠ h2Ray3 := by decide
        tauto
      have hdvd : fanRayVar k hilb2A2OpenFan r2 ∣
          ∏ ρ : hilb2A2OpenFan.rays,
            if ρ.1 ∈ σ then (1 : FanCoxRing k hilb2A2OpenFan) else fanRayVar k hilb2A2OpenFan ρ := by
        have hfac := Finset.dvd_prod_of_mem
          (fun ρ : hilb2A2OpenFan.rays =>
            if ρ.1 ∈ σ then (1 : FanCoxRing k hilb2A2OpenFan) else fanRayVar k hilb2A2OpenFan ρ)
          (Finset.mem_univ r2)
        simpa [hr2_not] using hfac
      rcases hdvd with ⟨q, hq⟩
      dsimp only
      rw [hq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · have hmem : ({h2Ray0, h2Ray1, h2Ray3} : Finset (Fin 4 → ℤ)) ∈ hilb2A2OpenFan.cones := by
        simp [hilb2A2OpenFan]
      have hprod : (∏ ρ : hilb2A2OpenFan.rays,
          if ρ.1 ∈ ({h2Ray0, h2Ray1, h2Ray3} : Finset (Fin 4 → ℤ))
          then (1 : FanCoxRing k hilb2A2OpenFan) else fanRayVar k hilb2A2OpenFan ρ) =
          fanRayVar k hilb2A2OpenFan r2 := by
        rw [Finset.prod_eq_single r2]
        · have : h2Ray2 ∉ ({h2Ray0, h2Ray1, h2Ray3} : Finset (Fin 4 → ℤ)) := by decide
          simp [r2, this]
        · intro ρ _ hρne
          have hmem' : ρ.1 ∈ ({h2Ray0, h2Ray1, h2Ray3} : Finset (Fin 4 → ℤ)) := by
            have hp := ρ.2
            simp only [hilb2A2OpenFan, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
            rcases hp with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exfalso; exact hρne (Subtype.ext h)
            · exact Or.inr (Or.inr h)
          simp [hmem']
        · intro h; exact absurd (Finset.mem_univ r2) h
      rw [← hprod]
      exact Ideal.subset_span ⟨_, hmem, rfl⟩
    · have hmem : ({h2Ray0, h2Ray1, h2Ray2} : Finset (Fin 4 → ℤ)) ∈ hilb2A2OpenFan.cones := by
        simp [hilb2A2OpenFan]
      have hprod : (∏ ρ : hilb2A2OpenFan.rays,
          if ρ.1 ∈ ({h2Ray0, h2Ray1, h2Ray2} : Finset (Fin 4 → ℤ))
          then (1 : FanCoxRing k hilb2A2OpenFan) else fanRayVar k hilb2A2OpenFan ρ) =
          fanRayVar k hilb2A2OpenFan r3 := by
        rw [Finset.prod_eq_single r3]
        · have : h2Ray3 ∉ ({h2Ray0, h2Ray1, h2Ray2} : Finset (Fin 4 → ℤ)) := by decide
          simp [r3, this]
        · intro ρ _ hρne
          have hmem' : ρ.1 ∈ ({h2Ray0, h2Ray1, h2Ray2} : Finset (Fin 4 → ℤ)) := by
            have hp := ρ.2
            simp only [hilb2A2OpenFan, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
            rcases hp with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · exfalso; exact hρne (Subtype.ext h)
          simp [hmem']
        · intro h; exact absurd (Finset.mem_univ r3) h
      rw [← hprod]
      exact Ideal.subset_span ⟨_, hmem, rfl⟩

private def hilbOpenCoxRing_fin2_charNe2_equiv (k : Type) [Field k] (h2 : (2 : k) ≠ 0)
    (F : SmoothSurfaceFan) :
    HilbOpenCoxRing k F 2 ≃ₐ[k] DiagCoxRing k F 2 :=
  AlgEquiv.ofBijective (HilbOpenCoxRing k F 2).val
    ⟨Subtype.val_injective, fun x => ⟨⟨x, fun σ hσ => by
      classical
      simp only [DeckGroup, h2, ↓reduceIte, alternatingGroup_fin2_eq_bot, Subgroup.mem_bot] at hσ
      subst hσ
      apply AddMonoidAlgebra.ext
      ext m
      simp only [permDiagRing, AddMonoidAlgebra.coeff_domCongr]
      congr 1⟩, rfl⟩⟩

private lemma affinePlane_invariants (k : Type) [Field k] (F : SmoothSurfaceFan)
    (haff : IsAffinePlaneFan F) :
    ∃ v0 v1 : Fin 2 → ℤ,
      F.rays = {v0, v1} ∧ v0 ≠ v1 ∧
      UnitLattice F = ⊥ ∧ Subsingleton (PicGroup F) ∧ surfIrrelevantIdeal k F = ⊤ := by
  obtain ⟨g, hg⟩ := (part1_fan_classification F).1.mp haff
  have hrays : F.rays = {((g : Matrix (Fin 2) (Fin 2) ℤ).mulVec e2_0),
      ((g : Matrix (Fin 2) (Fin 2) ℤ).mulVec e2_1)} := by
    rw [← hg]; simp [fanMapGL2, affinePlaneFan]
  set v0 : Fin 2 → ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ).mulVec e2_0
  set v1 : Fin 2 → ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ).mulVec e2_1
  have hv01 : v0 ≠ v1 := fun h => by
    have := gl2_mulVec_injective g h; exact absurd this (by decide)
  have hc2 : s(v0, v1) ∈ F.cones2 := by
    rw [← hg]
    exact Finset.mem_image.mpr ⟨s(e2_0, e2_1), by simp [affinePlaneFan], rfl⟩
  have hdet : |det2 v0 v1| = 1 := F.cones2_smooth s(v0, v1) hc2 v0 v1 rfl
  have hUnitF : UnitLattice F = ⊥ := by
    ext m
    simp only [UnitLattice, AddMonoidHom.mem_ker, AddSubgroup.mem_bot]
    constructor
    · intro hm
      have h0 := congr_fun hm ⟨v0, by rw [hrays]; simp⟩
      have h1 := congr_fun hm ⟨v1, by rw [hrays]; simp⟩
      simp only [divMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pair2, Pi.zero_apply] at h0 h1
      have hdm : det2 v0 v1 * m 0 = 0 := by
        calc det2 v0 v1 * m 0 = (m 0 * v0 0 + m 1 * v0 1) * v1 1 -
            (m 0 * v1 0 + m 1 * v1 1) * v0 1 := by simp only [det2]; ring
          _ = 0 := by rw [h0, h1]; ring
      have hdm1 : det2 v0 v1 * m 1 = 0 := by
        calc det2 v0 v1 * m 1 = (m 0 * v1 0 + m 1 * v1 1) * v0 0 -
            (m 0 * v0 0 + m 1 * v0 1) * v1 0 := by simp only [det2]; ring
          _ = 0 := by rw [h0, h1]; ring
      have hdne : det2 v0 v1 ≠ 0 := by intro hd; simp [hd] at hdet
      ext i; fin_cases i
      · exact (mul_eq_zero.mp hdm).resolve_left hdne
      · exact (mul_eq_zero.mp hdm1).resolve_left hdne
    · rintro rfl; simp
  have hPicF : Subsingleton (PicGroup F) := by
    have hsurj : Function.Surjective (divMap F) := by
      intro f
      set ε : ℤ := det2 v0 v1
      have hε2 : ε * ε = 1 := by
        rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hdet with h | h <;> simp [ε, h]
      set a0 : ℤ := f ⟨v0, by rw [hrays]; simp⟩
      set a1 : ℤ := f ⟨v1, by rw [hrays]; simp⟩
      refine ⟨![ε * (a0 * v1 1 - a1 * v0 1), ε * (a1 * v0 0 - a0 * v1 0)], ?_⟩
      ext ⟨ρ, hρ⟩
      have hρ' := hρ; rw [hrays] at hρ'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hρ'
      rcases hρ' with rfl | rfl
      · simp only [divMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pair2, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        calc ε * (a0 * v1 1 - a1 * v0 1) * v0 0 + ε * (a1 * v0 0 - a0 * v1 0) * v0 1
            = a0 * (ε * det2 v0 v1) := by simp only [det2]; ring
          _ = a0 * (ε * ε) := rfl
          _ = a0 := by rw [hε2, mul_one]
      · simp only [divMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pair2, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        calc ε * (a0 * v1 1 - a1 * v0 1) * v1 0 + ε * (a1 * v0 0 - a0 * v1 0) * v1 1
            = a1 * (ε * det2 v0 v1) := by simp only [det2]; ring
          _ = a1 * (ε * ε) := rfl
          _ = a1 := by rw [hε2, mul_one]
    exact ⟨fun x y => by
      obtain ⟨fx, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨fy, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [QuotientAddGroup.eq]
      obtain ⟨m, hm⟩ := hsurj (-fx + fy)
      exact ⟨m, hm⟩⟩
  have hSurfIrrel : surfIrrelevantIdeal k F = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hcone : F.rays ∈ surfCones F := by
      have hfilt : F.rays.filter (fun v => v ∈ s(v0, v1)) = F.rays := by
        ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hx; rw [hrays] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp
      rw [← hfilt]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc2)
    have hprod : (∏ ρ : F.rays, if ρ.1 ∈ F.rays then (1 : ToricCoxRing k F) else surfRayVar k F ρ) = 1 := by
      simp
    rw [← hprod]
    exact Ideal.subset_span ⟨F.rays, hcone, rfl⟩
  exact ⟨v0, v1, hrays, hv01, hUnitF, hPicF, hSurfIrrel⟩

private lemma part2_hilb_open_equiv (k : Type) [Field k] (F : SmoothSurfaceFan)
    (h2 : (2 : k) ≠ 0) (v0 v1 : Fin 2 → ℤ) (hrays : F.rays = {v0, v1}) (hv01 : v0 ≠ v1)
    (hUnitF : UnitLattice F = ⊥) (hPicF : Subsingleton (PicGroup F))
    (hSurfIrrel : surfIrrelevantIdeal k F = ⊤) :
    ∃ eOpenMv : HilbOpenCoxRing k F 2 ≃ₐ[k] MvPolynomial (Fin 4) k,
      (∀ j : Fin 4,
        eOpenMv (deckAction k F 2 (Equiv.swap 0 1) (eOpenMv.symm (MvPolynomial.X j))) =
          MvPolynomial.X (![2, 3, 0, 1] j)) ∧
      hilbOpenIrrelevantIdeal k F 2 =
        Ideal.comap eOpenMv.toRingHom
          (Ideal.span {MvPolynomial.X 0 - MvPolynomial.X 2,
                       MvPolynomial.X 1 - MvPolynomial.X 3}) := by
  have : Subsingleton (PicGroup F) := hPicF
  let rv0 : F.rays := ⟨v0, by rw [hrays]; simp⟩
  let rv1 : F.rays := ⟨v1, by rw [hrays]; simp⟩
  let eRaysF : F.rays ≃ Fin 2 :=
    { toFun := fun ρ => if ρ = rv0 then 0 else 1
      invFun := ![rv0, rv1]
      left_inv := fun ⟨ρ, hρ⟩ => by
        have hρ' := hρ; rw [hrays] at hρ'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hρ'
        rcases hρ' with rfl | rfl
        · simp [rv0]
        · have hne : (⟨ρ, hρ⟩ : F.rays) ≠ rv0 := fun h => hv01 (congr_arg Subtype.val h).symm
          simp [hne, rv1]
      right_inv := fun i => by
        fin_cases i
        · simp [rv0]
        · have hne : rv1 ≠ rv0 := fun h => hv01 (congr_arg Subtype.val h).symm
          simp [hne] }
  let eIdx4 : (Fin 2 × F.rays) ≃ Fin 4 :=
    { toFun := fun ⟨i, ρ⟩ =>
        if i = 0 then (if eRaysF ρ = 0 then 0 else 1) else (if eRaysF ρ = 0 then 2 else 3)
      invFun := ![(0, rv0), (0, rv1), (1, rv0), (1, rv1)]
      left_inv := fun ⟨i, ⟨ρ, hρ⟩⟩ => by
        have hρ' := hρ; rw [hrays] at hρ'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hρ'
        rcases hρ' with rfl | rfl
        · fin_cases i <;> simp [eRaysF, rv0]
        · have hne : (⟨ρ, hρ⟩ : F.rays) ≠ rv0 := fun h => hv01 (congr_arg Subtype.val h).symm
          fin_cases i <;> simp [eRaysF, rv1, hne]
      right_inv := fun j => by
        fin_cases j <;> simp [eRaysF, rv0, rv1, hv01.symm] }
  let eDiagMon : DiagCoxMonoid F 2 ≃+ (Fin 4 → ℕ) :=
    { toFun := fun f j => (f.1 (eIdx4.symm j).1).1 (eIdx4.symm j).2
      invFun := fun g =>
        ⟨fun i => (fun ρ => g (eIdx4 (i, ρ)), 0), fun _ _ => Subsingleton.elim _ _⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext; funext i
        refine Prod.ext (funext fun ρ => by simp [eIdx4.symm_apply_apply]) (Subtype.ext ?_)
        exact (AddSubgroup.mem_bot.mp (hUnitF ▸ (f i).2.2)).symm
      right_inv := fun g => by
        ext j; simp [eIdx4.apply_symm_apply]
      map_add' := fun _ _ => rfl }
  let eOpenMv : HilbOpenCoxRing k F 2 ≃ₐ[k] MvPolynomial (Fin 4) k :=
    ((hilbOpenCoxRing_fin2_charNe2_equiv k h2 F).trans
      (AddMonoidAlgebra.domCongr k k eDiagMon)).trans
      (mvPolyEquivAddMonoidAlgebra k (Fin 4)).symm
  refine ⟨eOpenMv, ?_, ?_⟩
  · intro j'
    apply (mvPolyEquivAddMonoidAlgebra k (Fin 4)).injective
    have hmvX : ∀ a : Fin 4, mvPolyEquivAddMonoidAlgebra k (Fin 4) (MvPolynomial.X a) =
        AddMonoidAlgebra.single (Pi.single a 1) (1 : k) := fun a => by
      simp [mvPolyEquivAddMonoidAlgebra]
    have hdeck_val : ∀ y : DiagCoxRing k F 2,
        hilbOpenCoxRing_fin2_charNe2_equiv k h2 F
          (deckAction k F 2 (Equiv.swap 0 1) ((hilbOpenCoxRing_fin2_charNe2_equiv k h2 F).symm y)) =
        permDiagRing k F 2 (Equiv.swap 0 1) y := fun y => by
      change permDiagRing k F 2 (Equiv.swap 0 1)
        ((hilbOpenCoxRing_fin2_charNe2_equiv k h2 F)
          ((hilbOpenCoxRing_fin2_charNe2_equiv k h2 F).symm y)) = _
      rw [AlgEquiv.apply_symm_apply]
    simp only [eOpenMv, AlgEquiv.trans_apply, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm,
      AlgEquiv.apply_symm_apply, hdeck_val, hmvX]
    rw [AddMonoidAlgebra.domCongr_symm, AddMonoidAlgebra.domCongr_single,
      permDiagRing, AddMonoidAlgebra.domCongr_single, AddMonoidAlgebra.domCongr_single]
    have hsw_idx : ∀ l : Fin 4,
        eIdx4 ((Equiv.swap (0 : Fin 2) 1)⁻¹ (eIdx4.symm l).1, (eIdx4.symm l).2) =
          ![2, 3, 0, 1] l := fun l => by
      have hne10 : rv1 ≠ rv0 := fun h => hv01 (congr_arg Subtype.val h).symm
      fin_cases l <;> simp [eIdx4, eRaysF, rv0, rv1, hne10]
    congr 1; funext l
    change (Pi.single j' (1 : ℕ) : Fin 4 → ℕ)
      (eIdx4 ((Equiv.swap (0 : Fin 2) 1)⁻¹ (eIdx4.symm l).1, (eIdx4.symm l).2)) =
      (Pi.single (![2, 3, 0, 1] j') (1 : ℕ) : Fin 4 → ℕ) l
    rw [hsw_idx l]
    have hinv : ∀ a : Fin 4, ![2, 3, 0, 1] (![2, 3, 0, 1] a) = a := by decide
    by_cases h : ![2, 3, 0, 1] l = j'
    · have hl : l = ![2, 3, 0, 1] j' := by rw [← h, hinv]
      rw [h, hl, Pi.single_eq_same, Pi.single_eq_same]
    · have hl : l ≠ ![2, 3, 0, 1] j' := fun heq => h (by rw [heq, hinv])
      rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hl]
  · have hfactor_top : (⨅ i : Fin 2, Ideal.map (slotEmbed k F 2 i).toRingHom (surfIrrelevantIdeal k F)) = ⊤ := by
      rw [iInf_eq_top]
      intro i
      rw [hSurfIrrel, Ideal.eq_top_iff_one]
      rw [← map_one (slotEmbed k F 2 i).toRingHom]
      exact Ideal.mem_map_of_mem _ Submodule.mem_top
    have hord_diag : (⨅ (i : Fin 2) (j : Fin 2) (_ : i ≠ j), orderedDiagIdeal k F 2 i j) =
        orderedDiagIdeal k F 2 0 1 := by
      apply le_antisymm
      · exact iInf_le_of_le 0 (iInf_le_of_le 1 (iInf_le _ (by decide)))
      · refine le_iInf fun i => le_iInf fun j => le_iInf fun hij => ?_
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact le_rfl
        · rw [orderedDiagIdeal, Ideal.span_le]
          rintro _ (⟨ρ, rfl⟩ | ⟨u, rfl⟩)
          · have hmem : slotEmbed k F 2 1 (surfRayVar k F ρ) - slotEmbed k F 2 0 (surfRayVar k F ρ) ∈
                orderedDiagIdeal k F 2 1 0 := Ideal.subset_span (Or.inl ⟨ρ, rfl⟩)
            simpa using Submodule.neg_mem _ hmem
          · have hmem : slotEmbed k F 2 1 (AddMonoidAlgebra.single (0, u) 1) -
                slotEmbed k F 2 0 (AddMonoidAlgebra.single (0, u) 1) ∈
                orderedDiagIdeal k F 2 1 0 := Ideal.subset_span (Or.inr ⟨u, rfl⟩)
            simpa using Submodule.neg_mem _ hmem
        · exact absurd rfl hij
    let eBi : HilbOpenCoxRing k F 2 ≃ₐ[k] OrderedCoxRing k F 2 :=
      AlgEquiv.ofBijective (hilbOpenToOrdered k F 2)
        ⟨by
          intro a b hab
          apply Subtype.ext
          exact ama_mapDomain_injective Subtype.val_injective hab,
        by
          intro y
          have hbi : Function.Bijective (DiagCoxMonoid F 2).subtype :=
            ⟨Subtype.val_injective, fun f => ⟨⟨f, fun _ _ => Subsingleton.elim _ _⟩, rfl⟩⟩
          let eSub : DiagCoxMonoid F 2 ≃+ OrderedCoxMonoid F 2 :=
            AddEquiv.ofBijective (DiagCoxMonoid F 2).subtype hbi
          let x := (AddMonoidAlgebra.domCongr k k eSub).symm y
          refine ⟨(hilbOpenCoxRing_fin2_charNe2_equiv k h2 F).symm x, ?_⟩
          have hval : (HilbOpenCoxRing k F 2).val
              ((hilbOpenCoxRing_fin2_charNe2_equiv k h2 F).symm x) = x :=
            (hilbOpenCoxRing_fin2_charNe2_equiv k h2 F).apply_symm_apply x
          change AddMonoidAlgebra.mapDomainAlgHom k k (DiagCoxMonoid F 2).subtype
            ((HilbOpenCoxRing k F 2).val ((hilbOpenCoxRing_fin2_charNe2_equiv k h2 F).symm x)) = y
          rw [hval]
          change AddMonoidAlgebra.domCongr k k eSub x = y
          exact (AddMonoidAlgebra.domCongr k k eSub).apply_symm_apply y⟩
    let eOrdMv : OrderedCoxRing k F 2 ≃ₐ[k] MvPolynomial (Fin 4) k :=
      eBi.symm.trans eOpenMv
    have hcomm : eOrdMv.toRingHom.comp (hilbOpenToOrdered k F 2).toRingHom = eOpenMv.toRingHom :=
      RingHom.ext fun x => by
        change eOpenMv (eBi.symm (eBi x)) = eOpenMv x
        rw [AlgEquiv.symm_apply_apply]
    have hmap_diag : Ideal.map eOrdMv.toRingHom (orderedDiagIdeal k F 2 0 1) =
        Ideal.span {MvPolynomial.X 0 - MvPolynomial.X 2, MvPolynomial.X 1 - MvPolynomial.X 3} := by
      have hslot : ∀ (i : Fin 2) (ρ : F.rays),
          eOrdMv.toRingHom (slotEmbed k F 2 i (surfRayVar k F ρ)) = MvPolynomial.X (eIdx4 (i, ρ)) := by
        intro i ρ
        apply (mvPolyEquivAddMonoidAlgebra k (Fin 4)).injective
        have h1 : hilbOpenToOrdered k F 2 (eOpenMv.symm (MvPolynomial.X (eIdx4 (i, ρ)))) =
            slotEmbed k F 2 i (surfRayVar k F ρ) := by
          simp only [hilbOpenToOrdered, AlgHom.comp_apply, eOpenMv, AlgEquiv.symm_trans_apply,
            AlgEquiv.symm_symm]
          have hval : (HilbOpenCoxRing k F 2).val
              ((hilbOpenCoxRing_fin2_charNe2_equiv k h2 F).symm
                ((AddMonoidAlgebra.domCongr k k eDiagMon).symm
                  (mvPolyEquivAddMonoidAlgebra k (Fin 4) (MvPolynomial.X (eIdx4 (i, ρ)))))) =
              (AddMonoidAlgebra.domCongr k k eDiagMon).symm
                (mvPolyEquivAddMonoidAlgebra k (Fin 4) (MvPolynomial.X (eIdx4 (i, ρ)))) :=
            (hilbOpenCoxRing_fin2_charNe2_equiv k h2 F).apply_symm_apply _
          rw [hval]
          have hmv : mvPolyEquivAddMonoidAlgebra k (Fin 4) (MvPolynomial.X (eIdx4 (i, ρ))) =
              AddMonoidAlgebra.single (Pi.single (eIdx4 (i, ρ)) 1) (1 : k) := by
            simp [mvPolyEquivAddMonoidAlgebra]
          rw [hmv, AddMonoidAlgebra.domCongr_symm, AddMonoidAlgebra.domCongr_single,
            AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
          change AddMonoidAlgebra.single _ (1 : k) =
            AddMonoidAlgebra.mapDomain (AddMonoidHom.single (fun _ : Fin 2 => SurfCoxMonoid F) i)
              (AddMonoidAlgebra.single (Pi.single ρ 1, 0) (1 : k))
          rw [AddMonoidAlgebra.mapDomain_single]
          have heDiag_symm : ∀ (g : Fin 4 → ℕ) (j : Fin 2),
              (eDiagMon.symm g).1 j = (fun ρ' => g (eIdx4 (j, ρ')), (0 : UnitLattice F)) :=
            fun _ _ => rfl
          congr 1
          funext j
          change (eDiagMon.symm (Pi.single (eIdx4 (i, ρ)) 1)).1 j =
            (Pi.single i ((Pi.single ρ 1, (0 : UnitLattice F)) : SurfCoxMonoid F) : Fin 2 → SurfCoxMonoid F) j
          rw [heDiag_symm]
          by_cases hj : j = i
          · subst hj
            rw [Pi.single_eq_same]
            refine Prod.ext (funext fun ρ' => ?_) rfl
            dsimp only
            by_cases hρ' : ρ' = ρ
            · subst hρ'; rw [Pi.single_eq_same, Pi.single_eq_same]
            · have hne : eIdx4 (j, ρ') ≠ eIdx4 (j, ρ) := fun h => hρ' (Prod.mk.inj (eIdx4.injective h)).2
              rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hρ']
          · rw [Pi.single_eq_of_ne hj]
            refine Prod.ext (funext fun ρ' => ?_) rfl
            dsimp only
            have hne : eIdx4 (j, ρ') ≠ eIdx4 (i, ρ) := fun h => hj (Prod.mk.inj (eIdx4.injective h)).1
            rw [Pi.single_eq_of_ne hne]; rfl
        rw [← h1]
        have h2' : eOrdMv.toRingHom (hilbOpenToOrdered k F 2 (eOpenMv.symm (MvPolynomial.X (eIdx4 (i, ρ))))) =
            eOpenMv (eOpenMv.symm (MvPolynomial.X (eIdx4 (i, ρ)))) :=
          RingHom.congr_fun hcomm _
        rw [h2', AlgEquiv.apply_symm_apply]
      have hu_zero : ∀ (i : Fin 2) (u : UnitLattice F),
          slotEmbed k F 2 i (AddMonoidAlgebra.single (0, u) (1 : k)) = 1 := by
        intro i ⟨u, hu⟩
        have hu0 : u = 0 := AddSubgroup.mem_bot.mp (hUnitF ▸ hu)
        subst hu0
        rw [show AddMonoidAlgebra.single (0, (⟨0, hu⟩ : UnitLattice F)) (1 : k) =
          (1 : ToricCoxRing k F) from AddMonoidAlgebra.one_def.symm, map_one]
      rw [orderedDiagIdeal, Ideal.map_span]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨x, (⟨ρ, rfl⟩ | ⟨u, rfl⟩), rfl⟩
        · dsimp only
          rw [map_sub, hslot, hslot]
          have hρ' : ρ.1 ∈ ({v0, v1} : Finset (Fin 2 → ℤ)) := hrays ▸ ρ.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hρ'
          rcases hρ' with h | h
          · have : ρ = rv0 := Subtype.ext h; subst this
            have h0 : eIdx4 (0, rv0) = 0 := by simp [eIdx4, eRaysF]
            have h1 : eIdx4 (1, rv0) = 2 := by simp [eIdx4, eRaysF]
            rw [h0, h1]; exact Ideal.subset_span (by simp)
          · have : ρ = rv1 := Subtype.ext h; subst this
            have hne : rv1 ≠ rv0 := fun h => hv01 (congr_arg Subtype.val h).symm
            have h0 : eIdx4 (0, rv1) = 1 := by simp [eIdx4, eRaysF, hne]
            have h1 : eIdx4 (1, rv1) = 3 := by simp [eIdx4, eRaysF, hne]
            rw [h0, h1]; exact Ideal.subset_span (by simp)
        · dsimp only
          rw [hu_zero 0 u, hu_zero 1 u, sub_self, map_zero]
          exact Ideal.zero_mem _
      · rw [Ideal.span_le]
        rintro _ (rfl | rfl)
        · have h0 : eIdx4 (0, rv0) = 0 := by simp [eIdx4, eRaysF]
          have h1 : eIdx4 (1, rv0) = 2 := by simp [eIdx4, eRaysF]
          rw [← h0, ← h1, ← hslot 0 rv0, ← hslot 1 rv0, ← map_sub]
          exact Ideal.subset_span ⟨_, Or.inl ⟨rv0, rfl⟩, rfl⟩
        · have hne : rv1 ≠ rv0 := fun h => hv01 (congr_arg Subtype.val h).symm
          have h0 : eIdx4 (0, rv1) = 1 := by simp [eIdx4, eRaysF, hne]
          have h1 : eIdx4 (1, rv1) = 3 := by simp [eIdx4, eRaysF, hne]
          rw [← h0, ← h1, ← hslot 0 rv1, ← hslot 1 rv1, ← map_sub]
          exact Ideal.subset_span ⟨_, Or.inl ⟨rv1, rfl⟩, rfl⟩
    have hcomap_ord : orderedDiagIdeal k F 2 0 1 =
        Ideal.comap eOrdMv.toRingHom
          (Ideal.span {MvPolynomial.X 0 - MvPolynomial.X 2, MvPolynomial.X 1 - MvPolynomial.X 3}) := by
      rw [← hmap_diag]
      exact (Ideal.comap_map_of_bijective eOrdMv.toRingHom eOrdMv.bijective).symm
    rw [hilbOpenIrrelevantIdeal, hfactor_top, top_inf_eq, hord_diag, hcomap_ord,
      Ideal.comap_comap, hcomm]

private lemma part2_lin_fan_equiv (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ (eMid : MvPolynomial (Fin 4) k ≃ₐ[k] FanCoxRing k hilb2A2OpenFan)
      (χ : Multiplicative (FanCoxMonoid hilb2A2OpenFan) →* kˣ),
      (∀ j : Fin 4,
        eMid (MvPolynomial.X (![2, 3, 0, 1] j)) = monoidCharAut k χ (eMid (MvPolynomial.X j))) ∧
      Ideal.map eMid.toRingHom
        (Ideal.span {MvPolynomial.X 0 - MvPolynomial.X 2,
                     MvPolynomial.X 1 - MvPolynomial.X 3}) =
        fanIrrelevantIdeal k hilb2A2OpenFan := by
  let r0 : hilb2A2OpenFan.rays := ⟨h2Ray0, by simp [hilb2A2OpenFan]⟩
  let r1 : hilb2A2OpenFan.rays := ⟨h2Ray1, by simp [hilb2A2OpenFan]⟩
  let r2 : hilb2A2OpenFan.rays := ⟨h2Ray2, by simp [hilb2A2OpenFan]⟩
  let r3 : hilb2A2OpenFan.rays := ⟨h2Ray3, by simp [hilb2A2OpenFan]⟩
  have hne : r1 ≠ r0 ∧ r2 ≠ r0 ∧ r2 ≠ r1 ∧ r3 ≠ r0 ∧ r3 ≠ r1 ∧ r3 ≠ r2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> exact absurd (congr_arg Subtype.val h) (by decide)
  let eFanRays : hilb2A2OpenFan.rays ≃ Fin 4 :=
    { toFun := fun ρ =>
        if ρ = r0 then 0 else if ρ = r1 then 1 else if ρ = r2 then 2 else 3
      invFun := ![r0, r1, r2, r3]
      left_inv := fun ⟨ρ, hρ⟩ => by
        have hρ' := hρ; simp only [hilb2A2OpenFan, Finset.mem_insert, Finset.mem_singleton] at hρ'
        rcases hρ' with rfl | rfl | rfl | rfl
        · simp [r0]
        · have : (⟨h2Ray1, hρ⟩ : hilb2A2OpenFan.rays) ≠ r0 := hne.1
          simp [this, r1]
        · have h0 : (⟨h2Ray2, hρ⟩ : hilb2A2OpenFan.rays) ≠ r0 := hne.2.1
          have h1 : (⟨h2Ray2, hρ⟩ : hilb2A2OpenFan.rays) ≠ r1 := hne.2.2.1
          simp [h0, h1, r2]
        · have h0 : (⟨h2Ray3, hρ⟩ : hilb2A2OpenFan.rays) ≠ r0 := hne.2.2.2.1
          have h1 : (⟨h2Ray3, hρ⟩ : hilb2A2OpenFan.rays) ≠ r1 := hne.2.2.2.2.1
          have h2' : (⟨h2Ray3, hρ⟩ : hilb2A2OpenFan.rays) ≠ r2 := hne.2.2.2.2.2
          simp [h0, h1, h2', r3]
      right_inv := fun i => by fin_cases i <;> simp [hne] }
  let eFanMv : FanCoxRing k hilb2A2OpenFan ≃ₐ[k] MvPolynomial (Fin 4) k :=
    (fanCoxRing_equiv_mvPoly_of_unitBot k hilb2A2OpenFan fanUnitLattice_hilb2A2OpenFan).trans
      (MvPolynomial.renameEquiv k eFanRays)
  let c2 : k := (2 : k)⁻¹
  have hc2 : (2 : k) * c2 = 1 := mul_inv_cancel₀ h2
  let linFwd : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 4) k :=
    MvPolynomial.aeval
      ![MvPolynomial.X 0 + MvPolynomial.X 2, MvPolynomial.X 1 + MvPolynomial.X 3,
        MvPolynomial.X 0 - MvPolynomial.X 2, MvPolynomial.X 1 - MvPolynomial.X 3]
  let linBwd : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 4) k :=
    MvPolynomial.aeval
      ![MvPolynomial.C c2 * (MvPolynomial.X 0 + MvPolynomial.X 2),
        MvPolynomial.C c2 * (MvPolynomial.X 1 + MvPolynomial.X 3),
        MvPolynomial.C c2 * (MvPolynomial.X 0 - MvPolynomial.X 2),
        MvPolynomial.C c2 * (MvPolynomial.X 1 - MvPolynomial.X 3)]
  have hC2 : (2 : MvPolynomial (Fin 4) k) * MvPolynomial.C c2 = 1 := by
    rw [show (2 : MvPolynomial (Fin 4) k) = MvPolynomial.C 2 from (map_ofNat MvPolynomial.C 2).symm,
      ← map_mul, hc2, map_one]
  have hFwd0 : linFwd (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.X 2 := MvPolynomial.aeval_X _ 0
  have hFwd1 : linFwd (MvPolynomial.X 1) = MvPolynomial.X 1 + MvPolynomial.X 3 := MvPolynomial.aeval_X _ 1
  have hFwd2 : linFwd (MvPolynomial.X 2) = MvPolynomial.X 0 - MvPolynomial.X 2 := MvPolynomial.aeval_X _ 2
  have hFwd3 : linFwd (MvPolynomial.X 3) = MvPolynomial.X 1 - MvPolynomial.X 3 := MvPolynomial.aeval_X _ 3
  have hBwd0 : linBwd (MvPolynomial.X 0) = MvPolynomial.C c2 * (MvPolynomial.X 0 + MvPolynomial.X 2) := MvPolynomial.aeval_X _ 0
  have hBwd1 : linBwd (MvPolynomial.X 1) = MvPolynomial.C c2 * (MvPolynomial.X 1 + MvPolynomial.X 3) := MvPolynomial.aeval_X _ 1
  have hBwd2 : linBwd (MvPolynomial.X 2) = MvPolynomial.C c2 * (MvPolynomial.X 0 - MvPolynomial.X 2) := MvPolynomial.aeval_X _ 2
  have hBwd3 : linBwd (MvPolynomial.X 3) = MvPolynomial.C c2 * (MvPolynomial.X 1 - MvPolynomial.X 3) := MvPolynomial.aeval_X _ 3
  have hFwdC : ∀ r : k, linFwd (MvPolynomial.C r) = MvPolynomial.C r := fun r => by
    simp [linFwd]
  let eLin : MvPolynomial (Fin 4) k ≃ₐ[k] MvPolynomial (Fin 4) k :=
    AlgEquiv.ofAlgHom linFwd linBwd
      (by
        apply MvPolynomial.algHom_ext; intro i
        fin_cases i
        · change linFwd (linBwd (MvPolynomial.X 0)) = MvPolynomial.X 0
          rw [hBwd0, map_mul, map_add, hFwdC, hFwd0, hFwd2]; linear_combination MvPolynomial.X 0 * hC2
        · change linFwd (linBwd (MvPolynomial.X 1)) = MvPolynomial.X 1
          rw [hBwd1, map_mul, map_add, hFwdC, hFwd1, hFwd3]; linear_combination MvPolynomial.X 1 * hC2
        · change linFwd (linBwd (MvPolynomial.X 2)) = MvPolynomial.X 2
          rw [hBwd2, map_mul, map_sub, hFwdC, hFwd0, hFwd2]; linear_combination MvPolynomial.X 2 * hC2
        · change linFwd (linBwd (MvPolynomial.X 3)) = MvPolynomial.X 3
          rw [hBwd3, map_mul, map_sub, hFwdC, hFwd1, hFwd3]; linear_combination MvPolynomial.X 3 * hC2)
      (by
        apply MvPolynomial.algHom_ext; intro i
        fin_cases i
        · change linBwd (linFwd (MvPolynomial.X 0)) = MvPolynomial.X 0
          rw [hFwd0, map_add, hBwd0, hBwd2]; linear_combination MvPolynomial.X 0 * hC2
        · change linBwd (linFwd (MvPolynomial.X 1)) = MvPolynomial.X 1
          rw [hFwd1, map_add, hBwd1, hBwd3]; linear_combination MvPolynomial.X 1 * hC2
        · change linBwd (linFwd (MvPolynomial.X 2)) = MvPolynomial.X 2
          rw [hFwd2, map_sub, hBwd0, hBwd2]; linear_combination MvPolynomial.X 2 * hC2
        · change linBwd (linFwd (MvPolynomial.X 3)) = MvPolynomial.X 3
          rw [hFwd3, map_sub, hBwd1, hBwd3]; linear_combination MvPolynomial.X 3 * hC2)
  let χ : Multiplicative (FanCoxMonoid hilb2A2OpenFan) →* kˣ :=
    { toFun := fun m =>
        ((-1 : kˣ) ^ ((Multiplicative.toAdd m).1 r2 + (Multiplicative.toAdd m).1 r3))
      map_one' := by simp
      map_mul' := fun m₁ m₂ => by
        simp only [toAdd_mul, Prod.fst_add, Pi.add_apply, ← pow_add]
        congr 1; ring }
  refine ⟨eLin.trans eFanMv.symm, χ, ?_, ?_⟩
  · intro j
    have hchar_X : ∀ l : Fin 4,
        eFanMv (monoidCharAut k χ (eFanMv.symm (MvPolynomial.X l))) =
          ((if l = 0 ∨ l = 1 then (1 : k) else -1) • MvPolynomial.X l) := by
      intro l
      have hX : eFanMv.symm (MvPolynomial.X l) = fanRayVar k hilb2A2OpenFan (eFanRays.symm l) := by
        apply eFanMv.injective
        simp only [AlgEquiv.apply_symm_apply, eFanMv, AlgEquiv.trans_apply,
          fanCoxRing_equiv_mvPoly_rayVar, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
          eFanRays.apply_symm_apply]
      rw [hX]
      have hmc : monoidCharAut k χ (fanRayVar k hilb2A2OpenFan (eFanRays.symm l)) =
          (χ (Multiplicative.ofAdd (Pi.single (eFanRays.symm l) 1, 0)) : k) •
            fanRayVar k hilb2A2OpenFan (eFanRays.symm l) := by
        simp [monoidCharAut, fanRayVar]
      rw [hmc, map_smul, ← hX, AlgEquiv.apply_symm_apply]
      congr 1
      fin_cases l <;> simp [χ, eFanRays, hne]
    apply eFanMv.injective
    simp only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
    fin_cases j
    · change linFwd (MvPolynomial.X 2) = eFanMv (monoidCharAut k χ (eFanMv.symm (linFwd (MvPolynomial.X 0))))
      rw [hFwd2, hFwd0, map_add, map_add, map_add, hchar_X 0, hchar_X 2]; simp [sub_eq_add_neg]
    · change linFwd (MvPolynomial.X 3) = eFanMv (monoidCharAut k χ (eFanMv.symm (linFwd (MvPolynomial.X 1))))
      rw [hFwd3, hFwd1, map_add, map_add, map_add, hchar_X 1, hchar_X 3]; simp [sub_eq_add_neg]
    · change linFwd (MvPolynomial.X 0) = eFanMv (monoidCharAut k χ (eFanMv.symm (linFwd (MvPolynomial.X 2))))
      rw [hFwd0, hFwd2, map_sub, map_sub, map_sub, hchar_X 0, hchar_X 2]; simp
    · change linFwd (MvPolynomial.X 1) = eFanMv (monoidCharAut k χ (eFanMv.symm (linFwd (MvPolynomial.X 3))))
      rw [hFwd1, hFwd3, map_sub, map_sub, map_sub, hchar_X 1, hchar_X 3]; simp
  · have hlin02 : eLin.toRingHom (MvPolynomial.X 0 - MvPolynomial.X 2) = 2 * MvPolynomial.X 2 := by
      change linFwd (MvPolynomial.X 0 - MvPolynomial.X 2) = 2 * MvPolynomial.X 2
      rw [map_sub, hFwd0, hFwd2]; ring
    have hlin13 : eLin.toRingHom (MvPolynomial.X 1 - MvPolynomial.X 3) = 2 * MvPolynomial.X 3 := by
      change linFwd (MvPolynomial.X 1 - MvPolynomial.X 3) = 2 * MvPolynomial.X 3
      rw [map_sub, hFwd1, hFwd3]; ring
    have h2' : Ideal.map eLin.toRingHom
        (Ideal.span {MvPolynomial.X 0 - MvPolynomial.X 2,
                     MvPolynomial.X 1 - MvPolynomial.X 3}) =
        Ideal.span {MvPolynomial.X 2, MvPolynomial.X 3} := by
      rw [Ideal.map_span]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨x, rfl | rfl, rfl⟩
        · rw [hlin02]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
        · rw [hlin13]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · set J : Ideal (MvPolynomial (Fin 4) k) :=
          Ideal.span (eLin.toRingHom '' {MvPolynomial.X 0 - MvPolynomial.X 2,
            MvPolynomial.X 1 - MvPolynomial.X 3})
        rw [Ideal.span_le]
        rintro _ (rfl | rfl)
        · have hmem : eLin.toRingHom (MvPolynomial.X 0 - MvPolynomial.X 2) ∈ J :=
            Ideal.subset_span ⟨_, Or.inl rfl, rfl⟩
          have h3 : MvPolynomial.C c2 * eLin.toRingHom (MvPolynomial.X 0 - MvPolynomial.X 2) =
              MvPolynomial.X 2 := by
            rw [hlin02]; linear_combination MvPolynomial.X 2 * hC2
          rw [SetLike.mem_coe, ← h3]
          exact Ideal.mul_mem_left J (MvPolynomial.C c2) hmem
        · have hmem : eLin.toRingHom (MvPolynomial.X 1 - MvPolynomial.X 3) ∈ J :=
            Ideal.subset_span ⟨_, Or.inr rfl, rfl⟩
          have h3 : MvPolynomial.C c2 * eLin.toRingHom (MvPolynomial.X 1 - MvPolynomial.X 3) =
              MvPolynomial.X 3 := by
            rw [hlin13]; linear_combination MvPolynomial.X 3 * hC2
          rw [SetLike.mem_coe, ← h3]
          exact Ideal.mul_mem_left J (MvPolynomial.C c2) hmem
    have h3 : Ideal.map eFanMv.symm.toRingHom (Ideal.span {MvPolynomial.X 2, MvPolynomial.X 3}) =
        fanIrrelevantIdeal k hilb2A2OpenFan := by
      rw [fanIrrelevantIdeal_hilb2A2OpenFan, Ideal.map_span]
      have hX2 : eFanMv.symm (MvPolynomial.X 2) = fanRayVar k hilb2A2OpenFan r2 := by
        apply eFanMv.injective
        simp [eFanMv, fanCoxRing_equiv_mvPoly_rayVar, eFanRays, hne]
      have hX3 : eFanMv.symm (MvPolynomial.X 3) = fanRayVar k hilb2A2OpenFan r3 := by
        apply eFanMv.injective
        simp [eFanMv, fanCoxRing_equiv_mvPoly_rayVar, eFanRays, hne]
      congr 1; ext x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, rfl | rfl, rfl⟩
        · exact Or.inl hX2
        · exact Or.inr hX3
      · rintro (rfl | rfl)
        · exact ⟨_, Or.inl rfl, hX2⟩
        · exact ⟨_, Or.inr rfl, hX3⟩
    rw [show (eLin.trans eFanMv.symm).toRingHom = eFanMv.symm.toRingHom.comp eLin.toRingHom from rfl,
      ← Ideal.map_map, h2', h3]

private lemma part2_positive (k : Type) [Field k] (F : SmoothSurfaceFan)
    (haff : IsAffinePlaneFan F) (h2 : (2 : k) ≠ 0) :
    HasToricHilbOpenCoxModel k F 2 := by
  obtain ⟨v0, v1, hrays, hv01, hUnitF, hPicF, hSurfIrrel⟩ := affinePlane_invariants k F haff
  obtain ⟨eOpenMv, hopen_swap, hdiag_eq⟩ :=
    part2_hilb_open_equiv k F h2 v0 v1 hrays hv01 hUnitF hPicF hSurfIrrel
  obtain ⟨eMid, χ, hmid_swap, hmid_ideal⟩ := part2_lin_fan_equiv k h2
  let eMain : HilbOpenCoxRing k F 2 ≃ₐ[k] FanCoxRing k hilb2A2OpenFan :=
    eOpenMv.trans eMid
  refine ⟨hilb2A2OpenFan, ⟨{
      toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext; rw [fanUnitLattice_hilb2A2OpenFan] at hx; exact (AddSubgroup.mem_bot.mp hx).symm
      right_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext; rw [hUnitF] at hx; exact (AddSubgroup.mem_bot.mp hx).symm
      map_add' := fun _ _ => rfl }⟩, eMain, ?_, ?_⟩
  · intro σ
    by_cases hσ : σ = 1
    · subst hσ
      refine ⟨1, fun f => ?_⟩
      have hid : deckAction k F 2 1 f = f := by
        apply Subtype.ext
        apply AddMonoidAlgebra.ext; ext m
        simp only [deckAction, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          permDiagRing, AddMonoidAlgebra.coeff_domCongr]
        congr 1
      have hchar1 : monoidCharAut k (1 : Multiplicative (FanCoxMonoid hilb2A2OpenFan) →* kˣ) (eMain f) =
          eMain f := by
        change (monoidCharAut k 1) (eMain f) = (AlgHom.id k _) (eMain f)
        refine AlgHom.congr_fun ?_ (eMain f)
        apply ama_algHom_ext; intro m
        simp [monoidCharAut]
      rw [hid, hchar1]
    · have hsw : σ = Equiv.swap (0 : Fin 2) 1 := by
        by_contra hne
        have h0 : σ 0 = 0 ∨ σ 0 = 1 := by have := (σ 0).2; omega
        have h1 : σ 1 = 0 ∨ σ 1 = 1 := by have := (σ 1).2; omega
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
        · exact hσ (Equiv.ext fun i => by fin_cases i <;> simp [h0, h1])
        · exact hne (Equiv.ext fun i => by fin_cases i <;> simp [h0, h1])
        · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
      subst hsw
      refine ⟨χ, fun f => ?_⟩
      have hgen : ∀ g : MvPolynomial (Fin 4) k,
          eMain (deckAction k F 2 (Equiv.swap 0 1) (eOpenMv.symm g)) =
            monoidCharAut k χ (eMain (eOpenMv.symm g)) := by
        intro g
        change ((eMain.toAlgHom.comp (deckAction k F 2 (Equiv.swap 0 1))).comp eOpenMv.symm.toAlgHom) g =
          ((monoidCharAut k χ).comp (eMain.toAlgHom.comp eOpenMv.symm.toAlgHom)) g
        refine AlgHom.congr_fun ?_ g
        apply MvPolynomial.algHom_ext
        intro j
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, eMain, AlgEquiv.trans_apply,
          AlgEquiv.apply_symm_apply, hopen_swap]
        exact hmid_swap j
      simpa using hgen (eOpenMv f)
  · have hmap_main : Ideal.map eMain.toRingHom (hilbOpenIrrelevantIdeal k F 2) =
        fanIrrelevantIdeal k hilb2A2OpenFan := by
      have h1 : Ideal.map eOpenMv.toRingHom
          (Ideal.comap eOpenMv.toRingHom
            (Ideal.span {MvPolynomial.X 0 - MvPolynomial.X 2,
                         MvPolynomial.X 1 - MvPolynomial.X 3})) =
          Ideal.span {MvPolynomial.X 0 - MvPolynomial.X 2,
                      MvPolynomial.X 1 - MvPolynomial.X 3} :=
        Ideal.map_comap_of_surjective _ eOpenMv.surjective _
      rw [hdiag_eq, show eMain.toRingHom = eMid.toRingHom.comp eOpenMv.toRingHom from rfl,
        ← Ideal.map_map, h1, hmid_ideal]
    rw [← hmap_main]
    ext y
    constructor
    · rintro hy
      obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective eMain.toRingHom eMain.surjective).mp hy
      rcases hx with ⟨m, hm⟩
      exact ⟨m, by rw [← map_pow]; exact Ideal.mem_map_of_mem _ hm⟩
    · rintro ⟨m, hm⟩
      obtain ⟨x, rfl⟩ := eMain.surjective y
      have hxm : x ^ m ∈ hilbOpenIrrelevantIdeal k F 2 := by
        rw [← map_pow] at hm
        have := (Ideal.mem_map_iff_of_surjective eMain.toRingHom eMain.surjective).mp hm
        rcases this with ⟨z, hz, hze⟩
        have : z = x ^ m := eMain.injective hze
        rwa [← this]
      exact Ideal.mem_map_of_mem _ ⟨m, hxm⟩

/-! ## Section 4: Constant Derivation Dimension on Toric Cox Rings & Localization Extension -/

/-- Point-derivation space `Der_k(A, k_φ)` of a `k`-algebra `A` at a `k`-point `φ : A →ₐ[k] k`. -/
private abbrev PointDer {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (φ : A →ₐ[k] k) : Type :=
  letI : Algebra A k := φ.toRingHom.toAlgebra
  letI : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = φ (algebraMap k A r); rw [AlgHom.commutes]; rfl)
  Derivation k A k

private def pointDerEquivOfAlgEquiv {k A B : Type} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (φ : B →ₐ[k] k) :
    letI : Algebra B k := φ.toRingHom.toAlgebra
    letI : IsScalarTower k B k := IsScalarTower.of_algebraMap_eq (fun r => by
      change r = φ (algebraMap k B r); rw [AlgHom.commutes]; rfl)
    letI : Algebra A k := (φ.comp e.toAlgHom).toRingHom.toAlgebra
    letI : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq (fun r => by
      change r = φ (e (algebraMap k A r)); rw [AlgEquiv.commutes, AlgHom.commutes]; rfl)
    Derivation k B k ≃ₗ[k] Derivation k A k := by
  letI : Algebra B k := φ.toRingHom.toAlgebra
  letI : IsScalarTower k B k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = φ (algebraMap k B r); rw [AlgHom.commutes]; rfl)
  letI : Algebra A k := (φ.comp e.toAlgHom).toRingHom.toAlgebra
  letI : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = φ (e (algebraMap k A r)); rw [AlgEquiv.commutes, AlgHom.commutes]; rfl)
  refine
    { toFun := fun D =>
        { toFun := fun a => D (e a)
          map_add' := fun a₁ a₂ => by simp [map_add]
          map_smul' := fun r a => by simp [map_smul]
          map_one_eq_zero' := by simp [map_one]
          leibniz' := fun a₁ a₂ => by
            change D (e (a₁ * a₂)) = φ (e a₁) * D (e a₂) + φ (e a₂) * D (e a₁)
            rw [map_mul, D.leibniz]; rfl }
      invFun := fun D =>
        { toFun := fun b => D (e.symm b)
          map_add' := fun b₁ b₂ => by simp [map_add]
          map_smul' := fun r b => by simp [map_smul]
          map_one_eq_zero' := by simp [map_one]
          leibniz' := fun b₁ b₂ => by
            change D (e.symm (b₁ * b₂)) = φ b₁ * D (e.symm b₂) + φ b₂ * D (e.symm b₁)
            rw [map_mul, D.leibniz]
            change φ (e (e.symm b₁)) * D (e.symm b₂) + φ (e (e.symm b₂)) * D (e.symm b₁) = _
            simp }
      map_add' := fun _ _ => by ext a; rfl
      map_smul' := fun _ _ => by ext a; rfl
      left_inv := fun D => by ext b; simp
      right_inv := fun D => by ext a; simp }

private def pointDerEquivAwayAlg {k A B : Type} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (ι : A →ₐ[k] B) (s : A)
    (hloc : letI : Algebra A B := ι.toRingHom.toAlgebra; IsLocalization.Away s B)
    (φB : B →ₐ[k] k) :
    letI : Algebra B k := φB.toRingHom.toAlgebra
    letI : IsScalarTower k B k := IsScalarTower.of_algebraMap_eq (fun r => by
      change r = φB (algebraMap k B r); rw [AlgHom.commutes]; rfl)
    letI : Algebra A k := (φB.comp ι).toRingHom.toAlgebra
    letI : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq (fun r => by
      change r = (φB.comp ι) (algebraMap k A r); rw [AlgHom.commutes]; rfl)
    Derivation k B k ≃ₗ[k] Derivation k A k := by
  letI : Algebra A B := ι.toRingHom.toAlgebra
  haveI : IsLocalization.Away s B := hloc
  letI : Algebra B k := φB.toRingHom.toAlgebra
  letI : IsScalarTower k B k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = φB (algebraMap k B r); rw [AlgHom.commutes]; rfl)
  let φA : A →ₐ[k] k := φB.comp ι
  letI : Algebra A k := φA.toRingHom.toAlgebra
  letI : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = φA (algebraMap k A r); rw [AlgHom.commutes]; rfl)
  have hs : φA s ≠ 0 := by
    have hu : IsUnit (ι s) := IsLocalization.Away.algebraMap_isUnit (S := B) s
    exact (hu.map φB).ne_zero
  let toFun : Derivation k B k →ₗ[k] Derivation k A k :=
    { toFun := fun D =>
        { toFun := fun a => D (ι a)
          map_add' := fun a₁ a₂ => by simp [map_add]
          map_smul' := fun r a => by rw [map_smul, D.map_smul]; rfl
          map_one_eq_zero' := by change D (ι 1) = 0; rw [map_one, D.map_one_eq_zero]
          leibniz' := fun a₁ a₂ => by
            change D (ι (a₁ * a₂)) = φA a₁ * D (ι a₂) + φA a₂ * D (ι a₁)
            rw [map_mul, D.leibniz]; rfl }
      map_add' := fun _ _ => by ext a; rfl
      map_smul' := fun _ _ => by ext a; rfl }
  let liftDer : Derivation k A k → Derivation k B k := fun D =>
    let fD : A →+* DualNumber k :=
      { toFun := fun a => TrivSqZeroExt.inl (φA a) + TrivSqZeroExt.inr (D a)
        map_one' := by ext <;> simp [D.map_one_eq_zero]
        map_mul' := fun a₁ a₂ => by
          ext
          · simp [map_mul]
          · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
              TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
              TrivSqZeroExt.snd_inr, zero_add, D.leibniz, Algebra.smul_def, op_smul_eq_mul]
            change φA a₁ * D a₂ + φA a₂ * D a₁ = φA a₁ * D a₂ + D a₁ * φA a₂
            ring
        map_zero' := by simp
        map_add' := fun a₁ a₂ => by ext <;> simp [map_add] }
    have hu : IsUnit (fD s) := by
      refine isUnit_iff_exists_inv.mpr ⟨TrivSqZeroExt.inl (φA s)⁻¹ - TrivSqZeroExt.inr ((φA s)⁻¹ ^ 2 * D s), ?_⟩
      ext
      · simp [fD, mul_inv_cancel₀ hs]
      · simp only [fD, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.fst_sub, sub_zero, TrivSqZeroExt.snd_sub,
          zero_sub, TrivSqZeroExt.snd_one, smul_eq_mul, op_smul_eq_mul]
        field_simp [hs]; ring
    let fDB : B →+* DualNumber k := IsLocalization.Away.lift s hu
    have hfst : ∀ x : B, TrivSqZeroExt.fst (fDB x) = φB x := by
      have hcomp : (TrivSqZeroExt.fstHom k k k).toRingHom.comp fDB = φB.toRingHom := by
        apply IsLocalization.ringHom_ext (Submonoid.powers s)
        ext a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fDB,
          IsLocalization.Away.lift_eq, TrivSqZeroExt.fstHom_apply, fD, RingHom.coe_mk,
          MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero]
        rfl
      exact fun x => congr_fun (congr_arg DFunLike.coe hcomp) x
    { toFun := fun x => TrivSqZeroExt.snd (fDB x)
      map_add' := fun x₁ x₂ => by rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun r x => by
        have hr : fDB (algebraMap k B r) = TrivSqZeroExt.inl r := by
          have : algebraMap k B r = algebraMap A B (algebraMap k A r) := (ι.commutes r).symm
          rw [this]
          simp [fDB, IsLocalization.Away.lift_eq, fD, D.map_algebraMap]
        change TrivSqZeroExt.snd (fDB (r • x)) = r • TrivSqZeroExt.snd (fDB x)
        rw [Algebra.smul_def, map_mul, hr]; simp
      map_one_eq_zero' := by change TrivSqZeroExt.snd (fDB 1) = 0; rw [map_one, TrivSqZeroExt.snd_one]
      leibniz' := fun x₁ x₂ => by
        change TrivSqZeroExt.snd (fDB (x₁ * x₂)) =
          φB x₁ * TrivSqZeroExt.snd (fDB x₂) + φB x₂ * TrivSqZeroExt.snd (fDB x₁)
        rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, smul_eq_mul, op_smul_eq_mul]; ring }
  refine LinearEquiv.ofBijective toFun ⟨?_, ?_⟩
  · intro D₁ D₂ h12
    ext x
    obtain ⟨⟨a, ⟨m, n, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers s) x
    have hD : ∀ D : Derivation k B k,
        φA s ^ n * D x + D (ι (s ^ n)) * φB x = D (ι a) := by
      intro D
      have h1 := congr_arg D hx
      rw [D.leibniz] at h1
      change φB x * D (ι (s ^ n)) + φB (ι (s ^ n)) * D x = D (ι a) at h1
      have hm : φB (ι (s ^ n)) = φA s ^ n := by change φA (s ^ n) = _; rw [map_pow]
      rw [hm] at h1; linear_combination h1
    have h1 := hD D₁
    have h2 := hD D₂
    have heq_a : D₁ (ι a) = D₂ (ι a) := congr_fun (congr_arg DFunLike.coe h12) a
    have heq_s : D₁ (ι (s ^ n)) = D₂ (ι (s ^ n)) := congr_fun (congr_arg DFunLike.coe h12) (s ^ n)
    rw [heq_a, heq_s] at h1
    have hsm : φA s ^ n * (D₁ x - D₂ x) = 0 := by linear_combination h1 - h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsm).resolve_left (pow_ne_zero n hs))
  · intro D
    refine ⟨liftDer D, ?_⟩
    ext a
    change TrivSqZeroExt.snd (IsLocalization.Away.lift s _ (algebraMap A B a)) = D a
    rw [IsLocalization.Away.lift_eq]; simp

private lemma finrank_pointDer_stdMonoidAlgebra (k : Type) [Field k] (a b : ℕ)
    (φ : AddMonoidAlgebra k ((Fin a → ℕ) × (Fin b → ℤ)) →ₐ[k] k) :
    letI : Algebra (AddMonoidAlgebra k ((Fin a → ℕ) × (Fin b → ℤ))) k := φ.toRingHom.toAlgebra
    letI : IsScalarTower k (AddMonoidAlgebra k ((Fin a → ℕ) × (Fin b → ℤ))) k :=
      IsScalarTower.of_algebraMap_eq (fun r => by
        change r = φ (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
    Module.Finite k (Derivation k (AddMonoidAlgebra k ((Fin a → ℕ) × (Fin b → ℤ))) k) ∧
      Module.finrank k (Derivation k (AddMonoidAlgebra k ((Fin a → ℕ) × (Fin b → ℤ))) k) = a + b := by
  let : Algebra (AddMonoidAlgebra k ((Fin a → ℕ) × (Fin b → ℤ))) k := φ.toRingHom.toAlgebra
  let : IsScalarTower k (AddMonoidAlgebra k ((Fin a → ℕ) × (Fin b → ℤ))) k :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change r = φ (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
  let z : Fin a → AddMonoidAlgebra k ((Fin a → ℕ) × (Fin b → ℤ)) :=
    fun i => AddMonoidAlgebra.single (Pi.single i 1, 0) 1
  let t : Fin b → AddMonoidAlgebra k ((Fin a → ℕ) × (Fin b → ℤ)) :=
    fun j => AddMonoidAlgebra.single (0, Pi.single j 1) 1
  let tInv : Fin b → AddMonoidAlgebra k ((Fin a → ℕ) × (Fin b → ℤ)) :=
    fun j => AddMonoidAlgebra.single (0, Pi.single j (-1)) 1
  have ht_mul : ∀ j, t j * tInv j = 1 := fun j => by
    simp only [t, tInv, AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.one_def]
    congr 1; apply Prod.ext (by simp)
    ext l; by_cases hl : l = j <;> simp [hl]
  have hmf : ∀ m : (Fin a → ℕ) × (Fin b → ℤ),
      (AddMonoidAlgebra.single m (1 : k) : AddMonoidAlgebra k ((Fin a → ℕ) × (Fin b → ℤ))) =
      (∏ i : Fin a, (z i) ^ (m.1 i)) *
      (∏ j : Fin b, (if 0 ≤ m.2 j then (t j) ^ (m.2 j).toNat else (tInv j) ^ (-m.2 j).toNat)) := by
    intro m
    have h1 : (∏ i : Fin a, (z i) ^ (m.1 i)) = AddMonoidAlgebra.single (m.1, 0) (1 : k) := by
      simp only [z, ama_single_pow, ama_prod_single]
      congr 1; refine Prod.ext (funext fun l => ?_) (by rw [Prod.snd_sum]; simp)
      rw [Prod.fst_sum, Finset.sum_apply, Finset.sum_eq_single l]
      · simp
      · intro i _ hil; simp [Pi.single_eq_of_ne (Ne.symm hil)]
      · intro h; exact absurd (Finset.mem_univ l) h
    have h2 : (∏ j : Fin b, (if 0 ≤ m.2 j then (t j) ^ (m.2 j).toNat else (tInv j) ^ (-m.2 j).toNat)) =
        AddMonoidAlgebra.single (0, m.2) (1 : k) := by
      have hterm : ∀ j : Fin b,
          (if 0 ≤ m.2 j then (t j) ^ (m.2 j).toNat else (tInv j) ^ (-m.2 j).toNat) =
            AddMonoidAlgebra.single (0, Pi.single j (m.2 j)) (1 : k) := fun j => by
        split_ifs with hpos
        · simp only [t, ama_single_pow]
          congr 1; refine Prod.ext (by simp) (funext fun l => ?_)
          by_cases hl : l = j <;> simp [hl, Int.toNat_of_nonneg hpos]
        · simp only [tInv, ama_single_pow]
          congr 1; refine Prod.ext (by simp) (funext fun l => ?_)
          by_cases hl : l = j <;> simp [hl]; omega
      simp_rw [hterm]
      rw [ama_prod_single]
      congr 1; refine Prod.ext (by rw [Prod.fst_sum]; simp) (funext fun l => ?_)
      rw [Prod.snd_sum, Finset.sum_apply, Finset.sum_eq_single l]
      · simp
      · intro j _ hjl; simp [Pi.single_eq_of_ne (Ne.symm hjl)]
      · intro h; exact absurd (Finset.mem_univ l) h
    rw [h1, h2, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1; exact Prod.ext (by simp) (by simp)
  have hφt_ne : ∀ j, φ (t j) ≠ 0 := fun j h0 => by
    have := congr_arg φ (ht_mul j)
    rw [map_mul, map_one, h0, zero_mul] at this
    exact zero_ne_one this
  let ev : Derivation k (AddMonoidAlgebra k ((Fin a → ℕ) × (Fin b → ℤ))) k →ₗ[k] ((Fin a → k) × (Fin b → k)) :=
    { toFun := fun D => (fun i => D (z i), fun j => D (t j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hDualUnit : ∀ (c d : k), c ≠ 0 → IsUnit (TrivSqZeroExt.inl c + TrivSqZeroExt.inr d : DualNumber k) := by
    intro c d hc
    refine isUnit_iff_exists_inv.mpr ⟨TrivSqZeroExt.inl c⁻¹ - TrivSqZeroExt.inr (c⁻¹ ^ 2 * d), ?_⟩
    ext
    · simp [mul_inv_cancel₀ hc]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.fst_sub, sub_zero, TrivSqZeroExt.snd_sub,
        zero_sub, TrivSqZeroExt.snd_one, smul_eq_mul, op_smul_eq_mul]
      field_simp [hc]; ring
  let mkDer : ((Fin a → k) × (Fin b → k)) → Derivation k (AddMonoidAlgebra k ((Fin a → ℕ) × (Fin b → ℤ))) k := fun ⟨u, v⟩ =>
    let unitT : Fin b → (DualNumber k)ˣ := fun j =>
      (hDualUnit (φ (t j)) (v j) (hφt_ne j)).unit
    let ψ : Multiplicative ((Fin a → ℕ) × (Fin b → ℤ)) →* DualNumber k :=
      { toFun := fun m =>
          (∏ i : Fin a, (TrivSqZeroExt.inl (φ (z i)) + TrivSqZeroExt.inr (u i)) ^ ((Multiplicative.toAdd m).1 i)) *
          (∏ j : Fin b, (((unitT j) ^ ((Multiplicative.toAdd m).2 j) : (DualNumber k)ˣ) : DualNumber k))
        map_one' := by simp
        map_mul' := fun m₁ m₂ => by
          simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Pi.add_apply, pow_add, zpow_add,
            Units.val_mul, Finset.prod_mul_distrib]
          ring }
    let F : AddMonoidAlgebra k ((Fin a → ℕ) × (Fin b → ℤ)) →ₐ[k] DualNumber k :=
      AddMonoidAlgebra.lift k (DualNumber k) ((Fin a → ℕ) × (Fin b → ℤ)) ψ
    have hfst : ∀ x : AddMonoidAlgebra k ((Fin a → ℕ) × (Fin b → ℤ)), TrivSqZeroExt.fst (F x) = φ x := by
      have hAlg : (TrivSqZeroExt.fstHom k k k).comp F = φ := by
        apply ama_algHom_ext
        intro m
        simp only [AlgHom.comp_apply, F, AddMonoidAlgebra.lift_single, one_smul, ψ,
          MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
        rw [map_mul, map_prod, map_prod, hmf m, map_mul, map_prod, map_prod]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_
          simp [map_pow, TrivSqZeroExt.fstHom_apply]
        · refine Finset.prod_congr rfl fun j _ => ?_
          rw [TrivSqZeroExt.fstHom_apply]
          have hfst_u : TrivSqZeroExt.fst (unitT j : DualNumber k) = φ (t j) := by
            simp [unitT]
          have hφ_inv : φ (tInv j) = (φ (t j))⁻¹ := by
            apply mul_left_cancel₀ (hφt_ne j)
            rw [← map_mul, ht_mul, map_one, mul_inv_cancel₀ (hφt_ne j)]
          have hzpow : TrivSqZeroExt.fst (((unitT j) ^ m.2 j : (DualNumber k)ˣ) : DualNumber k) =
              (φ (t j)) ^ m.2 j := by
            let fU : (DualNumber k)ˣ →* kˣ := Units.map (TrivSqZeroExt.fstHom k k k).toMonoidHom
            have hhom : (fU ((unitT j) ^ m.2 j) : k) = ((fU (unitT j) : kˣ) : k) ^ m.2 j := by
              rw [map_zpow, Units.val_zpow_eq_zpow_val]
            change (fU ((unitT j) ^ m.2 j) : k) = (φ (t j)) ^ m.2 j
            rw [hhom]
            have hf : (fU (unitT j) : k) = φ (t j) := hfst_u
            rw [hf]
          rw [hzpow]
          split_ifs with hpos
          · rw [map_pow, ← zpow_natCast, Int.toNat_of_nonneg hpos]
          · rw [map_pow, hφ_inv, ← zpow_natCast, inv_zpow, ← zpow_neg]
            congr 1; omega
      exact fun x => AlgHom.congr_fun hAlg x
    { toFun := fun x => TrivSqZeroExt.snd (F x)
      map_add' := fun x₁ x₂ => by rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun r x => by rw [map_smul, TrivSqZeroExt.snd_smul]; rfl
      map_one_eq_zero' := by change TrivSqZeroExt.snd (F 1) = 0; rw [map_one, TrivSqZeroExt.snd_one]
      leibniz' := fun x₁ x₂ => by
        change TrivSqZeroExt.snd (F (x₁ * x₂)) =
          φ x₁ * TrivSqZeroExt.snd (F x₂) + φ x₂ * TrivSqZeroExt.snd (F x₁)
        rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, smul_eq_mul, op_smul_eq_mul]; ring }
  have hbij : Function.Bijective ev := by
    refine ⟨?_, ?_⟩
    · intro D₁ D₂ h12
      have hz : ∀ i, D₁ (z i) = D₂ (z i) := fun i => congr_fun (Prod.mk.inj h12).1 i
      have ht : ∀ j, D₁ (t j) = D₂ (t j) := fun j => congr_fun (Prod.mk.inj h12).2 j
      have htInv : ∀ j, D₁ (tInv j) = D₂ (tInv j) := fun j => by
        have h0 : ∀ D : Derivation k (AddMonoidAlgebra k ((Fin a → ℕ) × (Fin b → ℤ))) k,
            φ (t j) * D (tInv j) + φ (tInv j) * D (t j) = 0 := fun D => by
          have := congr_arg D (ht_mul j)
          rw [D.leibniz, D.map_one_eq_zero, Algebra.smul_def, Algebra.smul_def] at this
          exact this
        have hsub : φ (t j) * (D₁ (tInv j) - D₂ (tInv j)) = 0 := by
          linear_combination h0 D₁ - h0 D₂ - φ (tInv j) * ht j
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (hφt_ne j))
      have hpow : ∀ (x : AddMonoidAlgebra k ((Fin a → ℕ) × (Fin b → ℤ))) (n : ℕ),
          D₁ x = D₂ x → D₁ (x ^ n) = D₂ (x ^ n) := by
        intro x n hx
        induction n with
        | zero => simp [D₁.map_one_eq_zero, D₂.map_one_eq_zero]
        | succ n ihn =>
          rw [pow_succ, D₁.leibniz, D₂.leibniz, ihn, hx]
      have hprod : ∀ {ι : Type} (s : Finset ι) (f : ι → AddMonoidAlgebra k ((Fin a → ℕ) × (Fin b → ℤ))),
          (∀ i ∈ s, D₁ (f i) = D₂ (f i)) → D₁ (∏ i ∈ s, f i) = D₂ (∏ i ∈ s, f i) := by
        intro ι s f hf
        classical
        induction s using Finset.induction_on with
        | empty => simp [D₁.map_one_eq_zero, D₂.map_one_eq_zero]
        | @insert x s hx ih =>
          rw [Finset.prod_insert hx, D₁.leibniz, D₂.leibniz, hf x (Finset.mem_insert_self x s),
            ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
      ext x
      refine AddMonoidAlgebra.induction_on (motive := fun x => D₁ x = D₂ x) x ?_ ?_ ?_
      · intro m
        rw [AddMonoidAlgebra.of_apply, toAdd_ofAdd, hmf m, D₁.leibniz, D₂.leibniz]
        have hp1 := hprod Finset.univ (fun i => (z i) ^ m.1 i) (fun i _ => hpow _ _ (hz i))
        have hp2 := hprod Finset.univ
          (fun j => if 0 ≤ m.2 j then (t j) ^ (m.2 j).toNat else (tInv j) ^ (-m.2 j).toNat)
          (fun j _ => by split_ifs <;> exact hpow _ _ (by first | exact ht j | exact htInv j))
        rw [hp1, hp2]
      · intro x₁ x₂ h₁ h₂; rw [map_add, map_add, h₁, h₂]
      · intro r x₁ h₁; rw [D₁.map_smul, D₂.map_smul, h₁]
    · intro ⟨u, v⟩
      refine ⟨mkDer (u, v), Prod.ext (funext fun i => ?_) (funext fun j => ?_)⟩
      · change TrivSqZeroExt.snd (AddMonoidAlgebra.lift k (DualNumber k) ((Fin a → ℕ) × (Fin b → ℤ)) _ (z i)) = u i
        simp only [z, AddMonoidAlgebra.lift_single, one_smul, MonoidHom.coe_mk,
          OneHom.coe_mk, toAdd_ofAdd]
        rw [Finset.prod_eq_single i]
        · simp
        · intro l _ hli; simp [Pi.single_eq_of_ne hli]
        · intro h; exact absurd (Finset.mem_univ i) h
      · change TrivSqZeroExt.snd (AddMonoidAlgebra.lift k (DualNumber k) ((Fin a → ℕ) × (Fin b → ℤ)) _ (t j)) = v j
        simp only [t, AddMonoidAlgebra.lift_single, one_smul, MonoidHom.coe_mk,
          OneHom.coe_mk, toAdd_ofAdd, Pi.zero_apply]
        have h1 : (∏ i : Fin a, (TrivSqZeroExt.inl (φ (z i)) + TrivSqZeroExt.inr (u i)) ^ (0 : ℕ)) = 1 := by
          simp
        rw [h1, one_mul, Finset.prod_eq_single j]
        · simp
        · intro l _ hlj; simp [Pi.single_eq_of_ne hlj]
        · intro h; exact absurd (Finset.mem_univ j) h
  let eDer := LinearEquiv.ofBijective ev hbij
  refine ⟨Module.Finite.equiv eDer.symm, ?_⟩
  have hr := LinearEquiv.finrank_eq eDer
  rw [hr, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin]

private lemma addSubgroup_fin_int_equiv (d : ℕ) (H : AddSubgroup (Fin d → ℤ)) :
    ∃ m : ℕ, Nonempty (H ≃+ (Fin m → ℤ)) := by
  let S : Submodule ℤ (Fin d → ℤ) := H.toIntSubmodule
  obtain ⟨m, b⟩ := S.basisOfPid (Pi.basisFun ℤ (Fin d))
  refine ⟨m, ⟨{
    toFun := fun x => b.repr ⟨x.1, x.2⟩
    invFun := fun v => ⟨(b.repr.symm (Finsupp.equivFunOnFinite.symm v)).1,
      (b.repr.symm (Finsupp.equivFunOnFinite.symm v)).2⟩
    left_inv := fun x => Subtype.ext (by
      change (b.repr.symm (Finsupp.equivFunOnFinite.symm (b.repr ⟨x.1, x.2⟩))).1 = x.1
      simp)
    right_inv := fun v => by simp
    map_add' := fun x y => by
      change (b.repr (⟨x.1, x.2⟩ + ⟨y.1, y.2⟩) : Fin m → ℤ) =
        b.repr ⟨x.1, x.2⟩ + b.repr ⟨y.1, y.2⟩
      rw [map_add]; rfl }⟩⟩

private lemma constant_pointDer_finrank_fanCoxRing (k : Type) [Field k] {d : ℕ}
    (Δ : SmoothFan d) (φ₁ φ₂ : FanCoxRing k Δ →ₐ[k] k) :
    letI : Algebra (FanCoxRing k Δ) k := φ₁.toRingHom.toAlgebra
    letI : IsScalarTower k (FanCoxRing k Δ) k := IsScalarTower.of_algebraMap_eq (fun r => by
      change r = φ₁ (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
    let f1 := Module.Finite k (Derivation k (FanCoxRing k Δ) k)
    let r1 := Module.finrank k (Derivation k (FanCoxRing k Δ) k)
    letI : Algebra (FanCoxRing k Δ) k := φ₂.toRingHom.toAlgebra
    letI : IsScalarTower k (FanCoxRing k Δ) k := IsScalarTower.of_algebraMap_eq (fun r => by
      change r = φ₂ (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
    let f2 := Module.Finite k (Derivation k (FanCoxRing k Δ) k)
    let r2 := Module.finrank k (Derivation k (FanCoxRing k Δ) k)
    f1 ∧ f2 ∧ r1 = r2 := by
  obtain ⟨u, ⟨eU⟩⟩ := addSubgroup_fin_int_equiv d (fanUnitLattice Δ)
  let eR : Δ.rays ≃ Fin Δ.rays.card := Fintype.equivFinOfCardEq (Fintype.card_coe Δ.rays)
  let eM : FanCoxMonoid Δ ≃+ ((Fin Δ.rays.card → ℕ) × (Fin u → ℤ)) :=
    { toFun := fun ⟨f, w⟩ => (f ∘ eR.symm, eU w)
      invFun := fun ⟨g, v⟩ => (g ∘ eR, eU.symm v)
      left_inv := fun ⟨f, w⟩ => by
        refine Prod.ext (funext fun ρ => by simp) (eU.symm_apply_apply w)
      right_inv := fun ⟨g, v⟩ => by
        refine Prod.ext (funext fun i => by simp) (eU.apply_symm_apply v)
      map_add' := fun ⟨f₁, w₁⟩ ⟨f₂, w₂⟩ => by
        refine Prod.ext (funext fun i => rfl) (eU.map_add w₁ w₂) }
  let eA : FanCoxRing k Δ ≃ₐ[k] AddMonoidAlgebra k ((Fin Δ.rays.card → ℕ) × (Fin u → ℤ)) :=
    AddMonoidAlgebra.domCongr k k eM
  have hcalc : ∀ φ : FanCoxRing k Δ →ₐ[k] k,
      (letI : Algebra (FanCoxRing k Δ) k := φ.toRingHom.toAlgebra
       letI : IsScalarTower k (FanCoxRing k Δ) k := IsScalarTower.of_algebraMap_eq (fun r => by
         change r = φ (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
       Module.Finite k (Derivation k (FanCoxRing k Δ) k) ∧
         Module.finrank k (Derivation k (FanCoxRing k Δ) k) = Δ.rays.card + u) := by
    intro φ
    obtain ⟨hfin, hrank⟩ := finrank_pointDer_stdMonoidAlgebra k Δ.rays.card u (φ.comp eA.symm.toAlgHom)
    let : Algebra (FanCoxRing k Δ) k := φ.toRingHom.toAlgebra
    let : IsScalarTower k (FanCoxRing k Δ) k := IsScalarTower.of_algebraMap_eq (fun r => by
      change r = φ (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
    let : Algebra (AddMonoidAlgebra k ((Fin Δ.rays.card → ℕ) × (Fin u → ℤ))) k :=
      (φ.comp eA.symm.toAlgHom).toRingHom.toAlgebra
    let : IsScalarTower k (AddMonoidAlgebra k ((Fin Δ.rays.card → ℕ) × (Fin u → ℤ))) k :=
      IsScalarTower.of_algebraMap_eq (fun r => by
        change r = (φ.comp eA.symm.toAlgHom) (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
    have := hfin
    let eD := pointDerEquivOfAlgEquiv eA.symm φ
    refine ⟨Module.Finite.equiv eD.symm, ?_⟩
    rw [← hrank]
    exact LinearEquiv.finrank_eq eD
  exact ⟨(hcalc φ₁).1, (hcalc φ₂).1, (hcalc φ₁).2.trans (hcalc φ₂).2.symm⟩

/-! ## Section 5: Obstruction 1 — Modular Characteristic (`2 = 0`) and Higher Length (`n ≥ 3`) -/

/-- The Vandermonde determinant `∏_{i < j} (X j - X i)` in `MvPolynomial (Fin n) k`. -/
private def vandermondePoly (k : Type) [CommRing k] (n : ℕ) : MvPolynomial (Fin n) k :=
  (Matrix.vandermonde (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) k))).det

private lemma vandermondePoly_rename (k : Type) [CommRing k] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ (vandermondePoly k n) =
      (Equiv.Perm.sign σ : ℤ) • vandermondePoly k n := by
  rw [vandermondePoly, AlgHom.map_det]
  have hmat : (MvPolynomial.rename σ).toRingHom.mapMatrix
      (Matrix.vandermonde (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) k))) =
      (Matrix.vandermonde (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) k))).submatrix
        σ id := by
    ext i j
    simp [Matrix.vandermonde, Matrix.submatrix_apply]
  change ((MvPolynomial.rename σ).toRingHom.mapMatrix _).det = _
  rw [hmat, Matrix.det_permute]
  simp [zsmul_eq_mul]

private lemma vandermondePoly_sq_isSymmetric (k : Type) [CommRing k] (n : ℕ) :
    MvPolynomial.IsSymmetric (vandermondePoly k n ^ 2) := by
  intro σ
  rw [map_pow, vandermondePoly_rename]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma sub_X_dvd_of_eval_eq {k : Type} [CommRing k] {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (p : MvPolynomial (Fin n) k)
    (h0 : MvPolynomial.aeval (fun l : Fin n => if l = j then (MvPolynomial.X i : MvPolynomial (Fin n) k) else MvPolynomial.X l) p = 0) :
    (MvPolynomial.X j - MvPolynomial.X i) ∣ p := by
  let e : MvPolynomial (Fin n) k ≃ₐ[k] Polynomial (MvPolynomial {l : Fin n // l ≠ j} k) :=
    (MvPolynomial.renameEquiv k (Equiv.optionSubtypeNe j).symm).trans (MvPolynomial.optionEquivLeft k _)
  have hX_j : e (MvPolynomial.X j) = Polynomial.X := by
    simp [e, MvPolynomial.renameEquiv_apply, MvPolynomial.optionEquivLeft_X_none]
  have hX_ne : ∀ l : Fin n, (hl : l ≠ j) →
      e (MvPolynomial.X l) = Polynomial.C (MvPolynomial.X ⟨l, hl⟩) := by
    intro l hl
    have hsym : (Equiv.optionSubtypeNe j).symm l = some ⟨l, hl⟩ := by
      apply (Equiv.optionSubtypeNe j).injective
      simp [Equiv.optionSubtypeNe]
    simp [e, MvPolynomial.renameEquiv_apply, hsym, MvPolynomial.optionEquivLeft_X_some]
  let root : MvPolynomial {l : Fin n // l ≠ j} k := MvPolynomial.X ⟨i, hij⟩
  have heval : Polynomial.eval root (e p) = 0 := by
    let incl : MvPolynomial {l : Fin n // l ≠ j} k →ₐ[k] MvPolynomial (Fin n) k :=
      MvPolynomial.rename Subtype.val
    have hinj : Function.Injective incl := MvPolynomial.rename_injective _ Subtype.val_injective
    apply hinj
    rw [map_zero, ← h0]
    have hcomp : ∀ q : MvPolynomial (Fin n) k,
        incl (Polynomial.eval root (e q)) =
          MvPolynomial.aeval (fun l : Fin n => if l = j then (MvPolynomial.X i : MvPolynomial (Fin n) k) else MvPolynomial.X l) q := by
      intro q
      let lhs : MvPolynomial (Fin n) k →+* MvPolynomial (Fin n) k :=
        incl.toRingHom.comp ((Polynomial.evalRingHom root).comp e.toRingHom)
      change lhs q = (MvPolynomial.aeval (R := k) _).toRingHom q
      refine RingHom.congr_fun ?_ q
      apply MvPolynomial.ringHom_ext'
      · apply RingHom.ext; intro r
        change incl (Polynomial.eval root (e (algebraMap k (MvPolynomial (Fin n) k) r))) =
          MvPolynomial.aeval _ (algebraMap k (MvPolynomial (Fin n) k) r)
        rw [AlgEquiv.commutes, AlgHom.commutes,
          IsScalarTower.algebraMap_apply k (MvPolynomial {l : Fin n // l ≠ j} k)
            (Polynomial (MvPolynomial {l : Fin n // l ≠ j} k)),
          Polynomial.algebraMap_apply, Polynomial.eval_C,
          Algebra.algebraMap_self, RingHom.id_apply, AlgHom.commutes]
      · intro l
        simp only [lhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.coe_evalRingHom, MvPolynomial.aeval_X]
        by_cases hl : l = j
        · subst hl; simp [hX_j, root, incl]
        · simp [hX_ne l hl, hl, incl]
    exact hcomp p
  have hdvd : (Polynomial.X - Polynomial.C root) ∣ e p := Polynomial.dvd_iff_isRoot.mpr heval
  rcases hdvd with ⟨q, hq⟩
  refine ⟨e.symm q, ?_⟩
  apply e.injective
  rw [map_mul, map_sub, hX_j, hX_ne i hij, AlgEquiv.apply_symm_apply]
  exact hq

private lemma vandermondePoly_dvd_alternating {k : Type} [Field k] (h2 : (2 : k) ≠ 0) {n : ℕ}
    (p : MvPolynomial (Fin n) k)
    (halt : ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ p = (Equiv.Perm.sign σ : ℤ) • p) :
    vandermondePoly k n ∣ p := by
  have hpair : ∀ (i j : Fin n), i < j → (MvPolynomial.X j - MvPolynomial.X i) ∣ p := by
    intro i j hij
    apply sub_X_dvd_of_eval_eq (ne_of_lt hij) p
    let ev := MvPolynomial.aeval (R := k) (fun l : Fin n => if l = j then (MvPolynomial.X i : MvPolynomial (Fin n) k) else MvPolynomial.X l)
    have hsw : ev (MvPolynomial.rename (Equiv.swap i j) p) = ev p := by
      change (ev.comp (MvPolynomial.rename (Equiv.swap i j))) p = ev p
      refine AlgHom.congr_fun ?_ p
      apply MvPolynomial.algHom_ext
      intro l
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, ev, MvPolynomial.aeval_X]
      by_cases hli : l = i
      · subst hli; simp [Equiv.swap_apply_left, ne_of_lt hij]
      · by_cases hlj : l = j
        · subst hlj; simp [Equiv.swap_apply_right, ne_of_lt hij]
        · simp [Equiv.swap_apply_of_ne_of_ne hli hlj, hlj]
    have hneg : ev (MvPolynomial.rename (Equiv.swap i j) p) = -ev p := by
      rw [halt (Equiv.swap i j), Equiv.Perm.sign_swap (ne_of_lt hij)]
      simp
    have h2e : (2 : k) • ev p = 0 := by
      rw [two_smul]
      linear_combination hneg - hsw
    have : MvPolynomial.C (2 : k) * ev p = 0 := by simpa [MvPolynomial.C_eq_smul_one] using h2e
    exact (mul_eq_zero.mp this).resolve_left (by simp [h2])
  have hprime : ∀ (i j : Fin n), i < j → Prime (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin n) k) := by
    intro i j hij
    let e : MvPolynomial (Fin n) k ≃ₐ[k] Polynomial (MvPolynomial {l : Fin n // l ≠ j} k) :=
      (MvPolynomial.renameEquiv k (Equiv.optionSubtypeNe j).symm).trans (MvPolynomial.optionEquivLeft k _)
    have hX_j : e (MvPolynomial.X j) = Polynomial.X := by
      simp [e, MvPolynomial.renameEquiv_apply, MvPolynomial.optionEquivLeft_X_none]
    have hX_i : e (MvPolynomial.X i) = Polynomial.C (MvPolynomial.X ⟨i, ne_of_lt hij⟩) := by
      have hsym : (Equiv.optionSubtypeNe j).symm i = some ⟨i, ne_of_lt hij⟩ := by
        apply (Equiv.optionSubtypeNe j).injective; simp [Equiv.optionSubtypeNe]
      simp [e, MvPolynomial.renameEquiv_apply, hsym, MvPolynomial.optionEquivLeft_X_some]
    have hp : Prime (Polynomial.X - Polynomial.C (MvPolynomial.X ⟨i, ne_of_lt hij⟩) :
        Polynomial (MvPolynomial {l : Fin n // l ≠ j} k)) := by
      exact Polynomial.prime_X_sub_C _
    rw [← hX_j, ← hX_i, ← map_sub] at hp
    change Prime (e.toMulEquiv (MvPolynomial.X j - MvPolynomial.X i)) at hp
    exact (MulEquiv.prime_iff e.toMulEquiv).mp hp
  have hnot_dvd : ∀ (i₁ j₁ i₂ j₂ : Fin n), i₁ < j₁ → i₂ < j₂ → (i₁, j₁) ≠ (i₂, j₂) →
      ¬ ((MvPolynomial.X j₁ - MvPolynomial.X i₁ : MvPolynomial (Fin n) k) ∣
          (MvPolynomial.X j₂ - MvPolynomial.X i₂)) := by
    intro i₁ j₁ i₂ j₂ h₁ h₂ hne ⟨q, hq⟩
    have hex : ∃ w : Fin n, (w = i₂ ∨ w = j₂) ∧ w ≠ i₁ ∧ w ≠ j₁ := by
      by_cases hi : i₂ = i₁ ∨ i₂ = j₁
      · by_cases hj : j₂ = i₁ ∨ j₂ = j₁
        · exfalso
          rcases hi with rfl | rfl <;> rcases hj with h | h
          · exact lt_irrefl _ (h ▸ h₂)
          · exact hne (Prod.ext rfl h.symm)
          · exact lt_asymm h₁ (h ▸ h₂)
          · exact lt_irrefl _ (h ▸ h₂)
        · exact ⟨j₂, Or.inr rfl, not_or.mp hj⟩
      · exact ⟨i₂, Or.inl rfl, not_or.mp hi⟩
    obtain ⟨w, hw12, hwi, hwj⟩ := hex
    let ev := MvPolynomial.aeval (R := k) (fun l : Fin n => if l = w then (1 : k) else 0)
    have hev := congr_arg ev hq
    simp only [ev, map_mul, map_sub, MvPolynomial.aeval_X, if_neg hwi.symm, if_neg hwj.symm,
      sub_self, zero_mul] at hev
    rcases hw12 with rfl | rfl
    · simp [ne_of_gt h₂] at hev
    · simp [ne_of_lt h₂] at hev
  let allPairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  have hprod_dvd : ∀ S : Finset (Fin n × Fin n), S ⊆ allPairs →
      (∏ e ∈ S, (MvPolynomial.X e.2 - MvPolynomial.X e.1)) ∣ p := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert e S he ih =>
      have he_mem : e ∈ allPairs := hS (Finset.mem_insert_self e S)
      have he_lt : e.1 < e.2 := (Finset.mem_filter.mp he_mem).2
      have hS_sub : S ⊆ allPairs := fun x hx => hS (Finset.mem_insert_of_mem hx)
      obtain ⟨r, hr⟩ := ih hS_sub
      have hdiv_e : (MvPolynomial.X e.2 - MvPolynomial.X e.1) ∣
          (∏ x ∈ S, (MvPolynomial.X x.2 - MvPolynomial.X x.1)) * r := hr ▸ hpair e.1 e.2 he_lt
      have hprime_e := hprime e.1 e.2 he_lt
      have hnot_prod : ¬ ((MvPolynomial.X e.2 - MvPolynomial.X e.1 : MvPolynomial (Fin n) k) ∣
          ∏ x ∈ S, (MvPolynomial.X x.2 - MvPolynomial.X x.1)) := by
        intro hdiv
        obtain ⟨x, hxS, hdiv_x⟩ := (hprime_e.dvd_finsetProd_iff _).mp hdiv
        have hx_lt : x.1 < x.2 := (Finset.mem_filter.mp (hS_sub hxS)).2
        have hxne : (e.1, e.2) ≠ (x.1, x.2) := fun h => he (by
          have : e = x := Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
          rwa [this])
        exact hnot_dvd e.1 e.2 x.1 x.2 he_lt hx_lt hxne hdiv_x
      have hdiv_r : (MvPolynomial.X e.2 - MvPolynomial.X e.1) ∣ r :=
        (hprime_e.dvd_or_dvd hdiv_e).resolve_left hnot_prod
      rcases hdiv_r with ⟨r', rfl⟩
      refine ⟨r', ?_⟩
      rw [Finset.prod_insert he, hr]
      ring
  have hvan_eq : vandermondePoly k n = ∏ e ∈ allPairs, (MvPolynomial.X e.2 - MvPolynomial.X e.1) := by
    rw [vandermondePoly, Matrix.det_vandermonde]
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      cases h; rfl
    · intro ⟨i, j⟩ hij
      have hlt : i < j := (Finset.mem_filter.mp hij).2
      exact ⟨⟨i, j⟩, by simp [hlt], rfl⟩
    · intro _ _; rfl
  rw [hvan_eq]
  exact hprod_dvd allPairs (Finset.Subset.refl _)

private lemma vandermondePoly_ne_zero (k : Type) [Field k] (n : ℕ) :
    vandermondePoly k n ≠ 0 := by
  intro h0
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (fun i j h => MvPolynomial.X_injective h) h0

private lemma alt_decomp {k : Type} [Field k] (h2 : (2 : k) ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (p : MvPolynomial (Fin n) k)
    (hinv : ∀ σ ∈ alternatingGroup (Fin n), MvPolynomial.rename σ p = p) :
    ∃ (pPos pNeg : MvPolynomial.symmetricSubalgebra (Fin n) k),
      p = pPos.1 + vandermondePoly k n * pNeg.1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let τ : Equiv.Perm (Fin n) := Equiv.swap i0 i1
  have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap h01
  have hτ2 : τ * τ = 1 := Equiv.swap_mul_self i0 i1
  let c2 : k := (2 : k)⁻¹
  have hc2 : (2 : k) * c2 = 1 := mul_inv_cancel₀ h2
  let p_even : MvPolynomial (Fin n) k := c2 • (p + MvPolynomial.rename τ p)
  let p_odd : MvPolynomial (Fin n) k := c2 • (p - MvPolynomial.rename τ p)
  have hsum : p = p_even + p_odd := by
    simp only [p_even, p_odd, ← smul_add]
    have : p + MvPolynomial.rename τ p + (p - MvPolynomial.rename τ p) = (2 : k) • p := by
      rw [two_smul]; abel
    rw [this, smul_smul, mul_comm, hc2, one_smul]
  have hren_comp : ∀ σ₁ σ₂ : Equiv.Perm (Fin n),
      MvPolynomial.rename σ₁ (MvPolynomial.rename σ₂ p) = MvPolynomial.rename (σ₁ * σ₂) p := by
    intro σ₁ σ₂
    change (MvPolynomial.rename σ₁).comp (MvPolynomial.rename σ₂) p = _
    rw [MvPolynomial.rename_comp_rename]
    rfl
  have heven_symm : MvPolynomial.IsSymmetric p_even := by
    intro σ
    rw [map_smul, map_add, hren_comp]
    by_cases hσ : σ ∈ alternatingGroup (Fin n)
    · have hconj : τ * σ * τ ∈ alternatingGroup (Fin n) := by
        rw [Equiv.Perm.mem_alternatingGroup] at hσ ⊢
        simp [map_mul, hτ_sign, hσ]
      have h1 : MvPolynomial.rename σ p = p := hinv σ hσ
      have h2' : MvPolynomial.rename (σ * τ) p = MvPolynomial.rename τ p := by
        have hmul : σ * τ = τ * (τ * σ * τ) := by
          rw [← mul_assoc, ← mul_assoc, hτ2, one_mul]
        rw [hmul, ← hren_comp, hinv _ hconj]
      rw [h1, h2']
    · have hσ_sign : Equiv.Perm.sign σ = -1 := by
        rw [Equiv.Perm.mem_alternatingGroup] at hσ
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · exact absurd h hσ
        · exact h
      have hστ : σ * τ ∈ alternatingGroup (Fin n) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, hσ_sign, hτ_sign]; decide
      have hτσ : τ * σ ∈ alternatingGroup (Fin n) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, hτ_sign, hσ_sign]; decide
      have h1 : MvPolynomial.rename σ p = MvPolynomial.rename τ p := by
        have : σ = τ * (τ * σ) := by rw [← mul_assoc, hτ2, one_mul]
        rw [this, ← hren_comp, hinv _ hτσ]
      rw [h1, hinv _ hστ, add_comm]
  have hodd_alt : ∀ σ : Equiv.Perm (Fin n),
      MvPolynomial.rename σ p_odd = (Equiv.Perm.sign σ : ℤ) • p_odd := by
    intro σ
    rw [map_smul, map_sub, hren_comp]
    by_cases hσ : σ ∈ alternatingGroup (Fin n)
    · have hσ_sign : Equiv.Perm.sign σ = 1 := Equiv.Perm.mem_alternatingGroup.mp hσ
      have hconj : τ * σ * τ ∈ alternatingGroup (Fin n) := by
        rw [Equiv.Perm.mem_alternatingGroup] at hσ ⊢
        simp [map_mul, hτ_sign, hσ]
      have h2' : MvPolynomial.rename (σ * τ) p = MvPolynomial.rename τ p := by
        have hmul : σ * τ = τ * (τ * σ * τ) := by
          rw [← mul_assoc, ← mul_assoc, hτ2, one_mul]
        rw [hmul, ← hren_comp, hinv _ hconj]
      rw [hinv σ hσ, h2', hσ_sign]
      simp [p_odd]
    · have hσ_sign : Equiv.Perm.sign σ = -1 := by
        rw [Equiv.Perm.mem_alternatingGroup] at hσ
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · exact absurd h hσ
        · exact h
      have hστ : σ * τ ∈ alternatingGroup (Fin n) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, hσ_sign, hτ_sign]; decide
      have hτσ : τ * σ ∈ alternatingGroup (Fin n) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, hτ_sign, hσ_sign]; decide
      have h1 : MvPolynomial.rename σ p = MvPolynomial.rename τ p := by
        have : σ = τ * (τ * σ) := by rw [← mul_assoc, hτ2, one_mul]
        rw [this, ← hren_comp, hinv _ hτσ]
      rw [h1, hinv _ hστ, hσ_sign]
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, p_odd, ← smul_neg, neg_sub]
  obtain ⟨q, hq⟩ := vandermondePoly_dvd_alternating h2 p_odd hodd_alt
  have hq_symm : MvPolynomial.IsSymmetric q := by
    intro σ
    have h1 := hodd_alt σ
    rw [hq, map_mul, vandermondePoly_rename] at h1
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simp only [hs, Units.val_one, one_smul] at h1
      exact mul_left_cancel₀ (vandermondePoly_ne_zero k n) h1
    · simp only [hs, Units.val_neg, Units.val_one, neg_smul, one_smul, neg_mul] at h1
      exact mul_left_cancel₀ (vandermondePoly_ne_zero k n) (neg_injective h1)
  exact ⟨⟨p_even, heven_symm⟩, ⟨q, hq_symm⟩, by rw [hsum, hq]⟩

/-- The ring `R_0 = k[x_1^±1, y_1^±1, ..., x_n^±1, y_n^±1]^{DeckGroup k n}` with exponent group
`Fin n → Fin 2 → ℤ`. -/
private def permTorusRing (k : Type) [CommRing k] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    AddMonoidAlgebra k (Fin n → Fin 2 → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → Fin 2 → ℤ) :=
  AddMonoidAlgebra.domCongr k k
    { toFun := fun f i => f (σ⁻¹ i)
      invFun := fun f i => f (σ i)
      left_inv := fun f => funext fun i => by simp
      right_inv := fun f => funext fun i => by simp
      map_add' := fun _ _ => rfl }

private def InvTorusSubalg (k : Type) [CommRing k] (n : ℕ) :
    Subalgebra k (AddMonoidAlgebra k (Fin n → Fin 2 → ℤ)) where
  carrier := {f | ∀ σ ∈ DeckGroup k n, permTorusRing k n σ f = f}
  mul_mem' := fun ha hb σ hσ => by rw [map_mul, ha σ hσ, hb σ hσ]
  one_mem' := fun σ _ => map_one _
  add_mem' := fun ha hb σ hσ => by rw [map_add, ha σ hσ, hb σ hσ]
  zero_mem' := fun σ _ => map_zero _
  algebraMap_mem' := fun c σ _ => AlgEquiv.commutes _ c

private def permPolyRing (k : Type) [CommRing k] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin n × Fin 2) k ≃ₐ[k] MvPolynomial (Fin n × Fin 2) k :=
  MvPolynomial.renameEquiv k (Equiv.prodCongr σ (Equiv.refl (Fin 2)))

private def InvPolySubalg (k : Type) [CommRing k] (n : ℕ) :
    Subalgebra k (MvPolynomial (Fin n × Fin 2) k) where
  carrier := {f | ∀ σ ∈ DeckGroup k n, permPolyRing k n σ f = f}
  mul_mem' := fun ha hb σ hσ => by rw [map_mul, ha σ hσ, hb σ hσ]
  one_mem' := fun σ _ => map_one _
  add_mem' := fun ha hb σ hσ => by rw [map_add, ha σ hσ, hb σ hσ]
  zero_mem' := fun σ _ => map_zero _
  algebraMap_mem' := fun c σ _ => AlgEquiv.commutes _ c

/-- Evaluation `k`-point of `AddMonoidAlgebra k (Fin n → Fin 2 → ℤ)` at `(x_i, y_i) = (a i, b i)`. -/
private def torusEval (k : Type) [Field k] {n : ℕ} (a b : Fin n → kˣ) :
    AddMonoidAlgebra k (Fin n → Fin 2 → ℤ) →ₐ[k] k :=
  AddMonoidAlgebra.lift k k (Fin n → Fin 2 → ℤ)
    { toFun := fun m =>
        ∏ i : Fin n, ((a i : k) ^ (Multiplicative.toAdd m i 0)) *
          ((b i : k) ^ (Multiplicative.toAdd m i 1))
      map_one' := by simp
      map_mul' := fun m₁ m₂ => by
        simp only [toAdd_mul, Pi.add_apply, zpow_add₀ (Units.ne_zero _), Finset.prod_mul_distrib]
        ring }

private def polyToTorus (k : Type) [CommRing k] (n : ℕ) :
    MvPolynomial (Fin n × Fin 2) k →ₐ[k] AddMonoidAlgebra k (Fin n → Fin 2 → ℤ) :=
  MvPolynomial.aeval fun p =>
    AddMonoidAlgebra.single (Pi.single p.1 (Pi.single p.2 (1 : ℤ))) (1 : k)

private lemma polyToTorus_equivariant (k : Type) [CommRing k] (n : ℕ) (σ : Equiv.Perm (Fin n))
    (f : MvPolynomial (Fin n × Fin 2) k) :
    polyToTorus k n (permPolyRing k n σ f) = permTorusRing k n σ (polyToTorus k n f) := by
  change ((polyToTorus k n).comp (permPolyRing k n σ).toAlgHom) f =
    ((permTorusRing k n σ).toAlgHom.comp (polyToTorus k n)) f
  refine AlgHom.congr_fun ?_ f
  apply MvPolynomial.algHom_ext
  intro ⟨i, j⟩
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, permPolyRing, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, Equiv.prodCongr_apply, polyToTorus,
    MvPolynomial.aeval_X, permTorusRing, AddMonoidAlgebra.domCongr_single]
  congr 1
  ext l c
  change (Pi.single (σ i) (Pi.single j (1 : ℤ)) : Fin n → Fin 2 → ℤ) l c =
    (Pi.single i (Pi.single j (1 : ℤ)) : Fin n → Fin 2 → ℤ) (σ⁻¹ l) c
  by_cases hl : l = σ i
  · subst hl; simp
  · have hli : σ.symm l ≠ i := fun h => hl (by rw [← h, Equiv.apply_symm_apply])
    change (Pi.single (σ i) (Pi.single j (1 : ℤ)) : Fin n → Fin 2 → ℤ) l c =
      (Pi.single i (Pi.single j (1 : ℤ)) : Fin n → Fin 2 → ℤ) (σ.symm l) c
    simp [hl, hli]

private lemma invTorus_isLocalization_away (k : Type) [Field k] (n : ℕ) :
    let s : InvPolySubalg k n := ⟨∏ p : Fin n × Fin 2, MvPolynomial.X p, fun σ _ => by
      simp only [permPolyRing, MvPolynomial.renameEquiv_apply, map_prod, MvPolynomial.rename_X]
      exact Fintype.prod_equiv (Equiv.prodCongr σ (Equiv.refl (Fin 2))) _ _ (fun _ => rfl)⟩
    let ι : InvPolySubalg k n →ₐ[k] InvTorusSubalg k n :=
      { toFun := fun f => ⟨polyToTorus k n f.1, fun σ hσ => by
          rw [← polyToTorus_equivariant, f.2 σ hσ]⟩
        map_one' := by ext1; exact map_one _
        map_mul' := fun _ _ => by ext1; exact map_mul _ _ _
        map_zero' := by ext1; exact map_zero _
        map_add' := fun _ _ => by ext1; exact map_add _ _ _
        commutes' := fun c => by ext1; exact AlgHom.commutes _ c }
    let : Algebra (InvPolySubalg k n) (InvTorusSubalg k n) := ι.toRingHom.toAlgebra
    IsLocalization.Away s (InvTorusSubalg k n) := by
  intro s ι
  let : Algebra (InvPolySubalg k n) (InvTorusSubalg k n) := ι.toRingHom.toAlgebra
  have hpoly_inj : Function.Injective (polyToTorus k n) := by
    let eCast : (Fin n × Fin 2 → ℕ) →+ (Fin n → Fin 2 → ℤ) :=
      { toFun := fun f i j => (f (i, j) : ℤ)
        map_zero' := by ext i j; simp
        map_add' := fun f g => by ext i j; simp }
    have hcast_inj : Function.Injective eCast := by
      intro f g hfg
      ext ⟨i, j⟩
      exact Int.ofNat.inj (congr_fun (congr_fun hfg i) j)
    have hcomp : polyToTorus k n =
        (AddMonoidAlgebra.mapDomainAlgHom k k eCast).comp
          (mvPolyEquivAddMonoidAlgebra k (Fin n × Fin 2)).toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro ⟨i, j⟩
      have hmv : mvPolyEquivAddMonoidAlgebra k (Fin n × Fin 2) (MvPolynomial.X (i, j)) =
          AddMonoidAlgebra.single (Pi.single (i, j) 1) (1 : k) := by
        simp [mvPolyEquivAddMonoidAlgebra]
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hmv, polyToTorus, MvPolynomial.aeval_X,
        AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
      congr 1; ext l c
      by_cases hl : l = i
      · subst hl; by_cases hc : c = j
        · subst hc; simp [eCast]
        · have hne : (l, c) ≠ (l, j) := fun h => hc (Prod.mk.inj h).2
          simp [eCast, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hc]
      · have hne : (l, c) ≠ (i, j) := fun h => hl (Prod.mk.inj h).1
        simp [eCast, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hl]
    rw [hcomp]
    exact (ama_mapDomain_injective hcast_inj).comp
      (mvPolyEquivAddMonoidAlgebra k (Fin n × Fin 2)).injective
  have hι_inj : Function.Injective ι := fun a b hab =>
    Subtype.ext (hpoly_inj (congr_arg Subtype.val hab))
  have hι_s : (ι s).1 = AddMonoidAlgebra.single (fun _ _ => (1 : ℤ)) (1 : k) := by
    change polyToTorus k n (∏ p : Fin n × Fin 2, MvPolynomial.X p) = _
    simp only [map_prod, polyToTorus, MvPolynomial.aeval_X, ama_prod_single]
    congr 1; ext i j
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single (i, j)]
    · simp
    · intro p _ hp
      by_cases h1 : i = p.1
      · subst h1; have h2 : j ≠ p.2 := fun h2 => hp (Prod.ext rfl h2.symm)
        simp [Pi.single_eq_of_ne h2]
      · simp [Pi.single_eq_of_ne h1]
    · intro h; exact absurd (Finset.mem_univ (i, j)) h
  have hs_unit : IsUnit (ι s) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨AddMonoidAlgebra.single (fun _ _ => (-1 : ℤ)) (1 : k), fun σ _ => by
      simp only [permTorusRing, AddMonoidAlgebra.domCongr_single]; rfl⟩, ?_⟩
    apply Subtype.ext
    change (ι s).1 * AddMonoidAlgebra.single (fun _ _ => (-1 : ℤ)) (1 : k) = 1
    rw [hι_s, AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.one_def]
    congr 1
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, m, rfl⟩
    change IsUnit (ι (s ^ m))
    rw [map_pow]
    exact hs_unit.pow m
  · intro x
    let M : ℕ := x.1.coeff.support.sup fun f =>
      Finset.univ.sup fun i : Fin n => Finset.univ.sup fun j : Fin 2 => (-f i j).toNat
    have hshift_nonneg : ∀ f ∈ x.1.coeff.support, ∀ i j, 0 ≤ f i j + (M : ℤ) := by
      intro f hf i j
      have h1 : (-f i j).toNat ≤ Finset.univ.sup (fun j' : Fin 2 => (-f i j').toNat) :=
        Finset.le_sup (f := fun j' : Fin 2 => (-f i j').toNat) (Finset.mem_univ j)
      have h2 : Finset.univ.sup (fun j' : Fin 2 => (-f i j').toNat) ≤
          Finset.univ.sup (fun i' : Fin n => Finset.univ.sup fun j' : Fin 2 => (-f i' j').toNat) :=
        Finset.le_sup (f := fun i' : Fin n => Finset.univ.sup fun j' : Fin 2 => (-f i' j').toNat) (Finset.mem_univ i)
      have h3 : Finset.univ.sup (fun i' : Fin n => Finset.univ.sup fun j' : Fin 2 => (-f i' j').toNat) ≤ M :=
        Finset.le_sup (f := fun g => Finset.univ.sup fun i' : Fin n => Finset.univ.sup fun j' : Fin 2 => (-g i' j').toNat) hf
      omega
    have hsm : ((ι s) ^ M).1 = AddMonoidAlgebra.single (fun _ _ => (M : ℤ)) (1 : k) := by
      change ((ι s).1) ^ M = _
      rw [hι_s, ama_single_pow]
      congr 1; ext i j; simp
    let y_poly : MvPolynomial (Fin n × Fin 2) k :=
      ∑ f ∈ x.1.coeff.support,
        MvPolynomial.C (x.1.coeff f) *
          ∏ p : Fin n × Fin 2, (MvPolynomial.X p) ^ (f p.1 p.2 + (M : ℤ)).toNat
    have hy_map : polyToTorus k n y_poly = ((ι s) ^ M).1 * x.1 := by
      simp only [y_poly, map_sum, map_mul, map_prod, map_pow, polyToTorus, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, hsm]
      have hx_sum : x.1 = ∑ f ∈ x.1.coeff.support, AddMonoidAlgebra.single f (x.1.coeff f) :=
        ama_as_sum x.1
      conv_rhs => rw [hx_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f hf => ?_
      have hterm : (∏ p : Fin n × Fin 2,
          (AddMonoidAlgebra.single (Pi.single p.1 (Pi.single p.2 (1 : ℤ))) (1 : k)) ^
            (f p.1 p.2 + (M : ℤ)).toNat) =
          AddMonoidAlgebra.single (fun i j => f i j + (M : ℤ)) (1 : k) := by
        simp only [ama_single_pow, ama_prod_single]
        congr 1; ext i j
        rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single (i, j)]
        · simp [Int.toNat_of_nonneg (hshift_nonneg f hf i j)]
        · intro p _ hp
          by_cases h1 : i = p.1
          · subst h1; have h2 : j ≠ p.2 := fun h2 => hp (Prod.ext rfl h2.symm)
            simp [Pi.single_eq_of_ne h2]
          · simp [Pi.single_eq_of_ne h1]
        · intro h; exact absurd (Finset.mem_univ (i, j)) h
      rw [hterm, AddMonoidAlgebra.single_mul_single, one_mul, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      congr 1; ext i j; simp [add_comm]
    have hy_inv : y_poly ∈ InvPolySubalg k n := by
      intro σ hσ
      apply hpoly_inj
      rw [polyToTorus_equivariant, hy_map, map_mul, x.2 σ hσ]
      congr 1
      rw [hsm, permTorusRing, AddMonoidAlgebra.domCongr_single]
      rfl
    refine ⟨(⟨y_poly, hy_inv⟩, ⟨s ^ M, M, rfl⟩), ?_⟩
    apply Subtype.ext
    change x.1 * (ι (s ^ M)).1 = polyToTorus k n y_poly
    rw [map_pow, mul_comm, hy_map]
  · intro a b hab
    exact ⟨1, by simp [hι_inj hab]⟩

/-- Smooth point derivation upper bound: at distinct points `a : Fin n → kˣ`, `y_i = 1`,
`finrank Der_k(InvTorusSubalg k n, k_{φ_sm}) ≤ 2 * n`. -/
private lemma finrank_pointDer_invTorus_sm_le (k : Type) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → kˣ) (ha : Function.Injective a) :
    let φ : InvTorusSubalg k n →ₐ[k] k := (torusEval k a (fun _ => 1)).comp (InvTorusSubalg k n).val
    letI : Algebra (InvTorusSubalg k n) k := φ.toRingHom.toAlgebra
    letI : IsScalarTower k (InvTorusSubalg k n) k := IsScalarTower.of_algebraMap_eq (fun r => by
      change r = φ (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
    Module.Finite k (Derivation k (InvTorusSubalg k n) k) ∧
      Module.finrank k (Derivation k (InvTorusSubalg k n) k) ≤ 2 * n := by
  intro φ
  classical
  let : Algebra (InvTorusSubalg k n) k := φ.toRingHom.toAlgebra
  let : IsScalarTower k (InvTorusSubalg k n) k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = φ (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
  let s : InvPolySubalg k n := ⟨∏ p : Fin n × Fin 2, MvPolynomial.X p, fun σ _ => by
    simp only [permPolyRing, MvPolynomial.renameEquiv_apply, map_prod, MvPolynomial.rename_X]
    exact Fintype.prod_equiv (Equiv.prodCongr σ (Equiv.refl (Fin 2))) _ _ (fun _ => rfl)⟩
  let ι : InvPolySubalg k n →ₐ[k] InvTorusSubalg k n :=
    { toFun := fun f => ⟨polyToTorus k n f.1, fun σ hσ => by
        rw [← polyToTorus_equivariant, f.2 σ hσ]⟩
      map_one' := by ext1; exact map_one _
      map_mul' := fun _ _ => by ext1; exact map_mul _ _ _
      map_zero' := by ext1; exact map_zero _
      map_add' := fun _ _ => by ext1; exact map_add _ _ _
      commutes' := fun c => by ext1; exact AlgHom.commutes _ c }
  let φP : InvPolySubalg k n →ₐ[k] k := φ.comp ι
  have hφP_eval : ∀ f : InvPolySubalg k n,
      φP f = MvPolynomial.aeval (fun p : Fin n × Fin 2 => if p.2 = 0 then (a p.1 : k) else 1) f.1 := by
    intro f
    change (torusEval k a (fun _ => 1)).comp (polyToTorus k n) f.1 = _
    refine AlgHom.congr_fun ?_ f.1
    apply MvPolynomial.algHom_ext
    intro ⟨i, j⟩
    simp only [AlgHom.comp_apply, polyToTorus, MvPolynomial.aeval_X, torusEval,
      AddMonoidAlgebra.lift_single, one_smul, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [Finset.prod_eq_single i]
    · fin_cases j <;> simp
    · intro l _ hli; simp [Pi.single_eq_of_ne hli]
    · intro h; exact absurd (Finset.mem_univ i) h
  let : Algebra (InvPolySubalg k n) k := φP.toRingHom.toAlgebra
  let : IsScalarTower k (InvPolySubalg k n) k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = φP (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
  let eToPoly : Derivation k (InvTorusSubalg k n) k ≃ₗ[k] Derivation k (InvPolySubalg k n) k :=
    pointDerEquivAwayAlg ι s (invTorus_isLocalization_away k n) φ
  suffices hsuff : Module.Finite k (Derivation k (InvPolySubalg k n) k) ∧
      Module.finrank k (Derivation k (InvPolySubalg k n) k) ≤ 2 * n by
    have := hsuff.1
    refine ⟨Module.Finite.equiv eToPoly.symm, ?_⟩
    rw [LinearEquiv.finrank_eq eToPoly]
    exact hsuff.2
  let xEmbed : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n × Fin 2) k :=
    MvPolynomial.rename fun i => (i, 0)
  let ePoly : Fin n → InvPolySubalg k n := fun r =>
    ⟨xEmbed (MvPolynomial.esymm (Fin n) k (r.1 + 1)), fun σ _ => by
      change (permPolyRing k n σ).toAlgHom (xEmbed _) = _
      have hcomm : (permPolyRing k n σ).toAlgHom.comp xEmbed = xEmbed.comp (MvPolynomial.rename σ) := by
        apply MvPolynomial.algHom_ext; intro i
        simp [permPolyRing, xEmbed, MvPolynomial.renameEquiv_apply]
      rw [← AlgHom.comp_apply, hcomm, AlgHom.comp_apply, MvPolynomial.esymm_isSymmetric (Fin n) k (r.1 + 1) σ]⟩
  let sPoly : Fin n → InvPolySubalg k n := fun r =>
    ⟨∑ i : Fin n, (MvPolynomial.X (i, 0) : MvPolynomial (Fin n × Fin 2) k) ^ r.1 *
        MvPolynomial.X (i, 1), fun σ _ => by
      simp only [permPolyRing, MvPolynomial.renameEquiv_apply, map_sum, map_mul, map_pow,
        MvPolynomial.rename_X, Equiv.prodCongr_apply]
      exact Fintype.sum_equiv σ _ _ (fun _ => rfl)⟩
  let evalTest : Derivation k (InvPolySubalg k n) k →ₗ[k] ((Fin n → k) × (Fin n → k)) :=
    { toFun := fun D => (fun r => D (ePoly r), fun r => D (sPoly r))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective evalTest := by
    rw [injective_iff_map_eq_zero]
    intro D hD
    have hDe : ∀ r : Fin n, D (ePoly r) = 0 := fun r => congr_fun (Prod.mk.inj hD).1 r
    have hDs : ∀ r : Fin n, D (sPoly r) = 0 := fun r => congr_fun (Prod.mk.inj hD).2 r
    have hD_symm : ∀ (p : MvPolynomial.symmetricSubalgebra (Fin n) k)
        (hp : xEmbed p.1 ∈ InvPolySubalg k n), D ⟨xEmbed p.1, hp⟩ = 0 := by
      intro p hp
      let q : MvPolynomial (Fin n) k := (MvPolynomial.esymmAlgEquiv (Fin n) k (Fintype.card_fin n)).symm p
      have hqp : p = MvPolynomial.esymmAlgEquiv (Fin n) k (Fintype.card_fin n) q :=
        ((MvPolynomial.esymmAlgEquiv (Fin n) k (Fintype.card_fin n)).apply_symm_apply p).symm
      have hx_eq : (⟨xEmbed p.1, hp⟩ : InvPolySubalg k n) = MvPolynomial.aeval ePoly q := by
        apply Subtype.ext
        change xEmbed p.1 = (InvPolySubalg k n).val (MvPolynomial.aeval ePoly q)
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        have heq_f : ((InvPolySubalg k n).val ∘ ePoly) =
            fun r : Fin n => xEmbed (MvPolynomial.esymm (Fin n) k (r.1 + 1)) := rfl
        change xEmbed p.1 = MvPolynomial.aeval ((InvPolySubalg k n).val ∘ ePoly) q
        rw [heq_f]
        have hcomp : MvPolynomial.aeval (fun r : Fin n => xEmbed (MvPolynomial.esymm (Fin n) k (r.1 + 1))) =
            xEmbed.comp (MvPolynomial.aeval (fun r : Fin n => MvPolynomial.esymm (Fin n) k (r.1 + 1))) := by
          apply MvPolynomial.algHom_ext; intro r; simp
        rw [hcomp, AlgHom.comp_apply]
        congr 1
        have h1 : (MvPolynomial.esymmAlgEquiv (Fin n) k (Fintype.card_fin n) q).1 =
            MvPolynomial.aeval (fun r : Fin n => MvPolynomial.esymm (Fin n) k (r.1 + 1)) q := by
          change (MvPolynomial.symmetricSubalgebra (Fin n) k).val
            (MvPolynomial.esymmAlgHom (Fin n) k n q) = _
          rw [MvPolynomial.esymmAlgHom, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
          rfl
        rw [← h1, ← hqp]
      rw [hx_eq]
      induction q using MvPolynomial.induction_on with
      | C r => rw [MvPolynomial.aeval_C]; exact D.map_algebraMap r
      | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
      | mul_X q₁ r h₁ => rw [map_mul, MvPolynomial.aeval_X, D.leibniz, h₁, hDe r]; simp
    let Δx : MvPolynomial (Fin n) k := vandermondePoly k n
    have hΔsq_mem : xEmbed (Δx ^ 2) ∈ InvPolySubalg k n := fun σ _ => by
      have hcomm : (permPolyRing k n σ).toAlgHom.comp xEmbed = xEmbed.comp (MvPolynomial.rename σ) := by
        apply MvPolynomial.algHom_ext; intro i; simp [permPolyRing, xEmbed, MvPolynomial.renameEquiv_apply]
      change ((permPolyRing k n σ).toAlgHom.comp xEmbed) (Δx ^ 2) = _
      rw [hcomm, AlgHom.comp_apply, vandermondePoly_sq_isSymmetric k n σ]
    have hD_Δsq : D ⟨xEmbed (Δx ^ 2), hΔsq_mem⟩ = 0 :=
      hD_symm ⟨Δx ^ 2, vandermondePoly_sq_isSymmetric k n⟩ hΔsq_mem
    have hφ_Δ_ne : MvPolynomial.aeval (fun i : Fin n => (a i : k)) Δx ≠ 0 := by
      dsimp only [Δx]
      rw [vandermondePoly, AlgHom.map_det]
      have hmat : (MvPolynomial.aeval (fun i : Fin n => (a i : k))).toRingHom.mapMatrix
          (Matrix.vandermonde (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) k))) =
          Matrix.vandermonde (fun i : Fin n => (a i : k)) := by
        ext i j; simp [Matrix.vandermonde]
      change ((MvPolynomial.aeval (fun i : Fin n => (a i : k))).toRingHom.mapMatrix _).det ≠ 0
      rw [hmat]
      exact Matrix.det_vandermonde_ne_zero_iff.mpr fun i j hij => ha (Units.ext hij)
    have hφ_xEmbed : ∀ p : MvPolynomial (Fin n) k, (hp : xEmbed p ∈ InvPolySubalg k n) →
        φP ⟨xEmbed p, hp⟩ = MvPolynomial.aeval (fun i : Fin n => (a i : k)) p := by
      intro p hp
      rw [hφP_eval]
      change (MvPolynomial.aeval _ |>.comp xEmbed) p = _
      refine AlgHom.congr_fun ?_ p
      apply MvPolynomial.algHom_ext; intro i; simp [xEmbed]
    have hD_deckX : ∀ (p : MvPolynomial (Fin n) k) (hp : xEmbed p ∈ InvPolySubalg k n),
        D ⟨xEmbed p, hp⟩ = 0 := by
      intro p hp
      by_cases h2 : (2 : k) = 0
      · have hp_symm : MvPolynomial.IsSymmetric p := by
          intro σ
          have hσ_mem : σ ∈ DeckGroup k n := by classical simp [DeckGroup, h2]
          have h1 := hp σ hσ_mem
          have hcomm : (permPolyRing k n σ).toAlgHom.comp xEmbed = xEmbed.comp (MvPolynomial.rename σ) := by
            apply MvPolynomial.algHom_ext; intro i; simp [permPolyRing, xEmbed, MvPolynomial.renameEquiv_apply]
          have h2' : xEmbed (MvPolynomial.rename σ p) = xEmbed p := by
            rw [← AlgHom.comp_apply, ← hcomm]; exact h1
          exact MvPolynomial.rename_injective (fun i => (i, (0 : Fin 2)))
            (fun i j h => (Prod.mk.inj h).1) h2'
        exact hD_symm ⟨p, hp_symm⟩ hp
      · have hp_alt : ∀ σ ∈ alternatingGroup (Fin n), MvPolynomial.rename σ p = p := by
          intro σ hσ
          have hσ_mem : σ ∈ DeckGroup k n := by classical simp [DeckGroup, h2, hσ]
          have h1 := hp σ hσ_mem
          have hcomm : (permPolyRing k n σ).toAlgHom.comp xEmbed = xEmbed.comp (MvPolynomial.rename σ) := by
            apply MvPolynomial.algHom_ext; intro i; simp [permPolyRing, xEmbed, MvPolynomial.renameEquiv_apply]
          have h2' : xEmbed (MvPolynomial.rename σ p) = xEmbed p := by
            rw [← AlgHom.comp_apply, ← hcomm]; exact h1
          exact MvPolynomial.rename_injective (fun i => (i, (0 : Fin 2)))
            (fun i j h => (Prod.mk.inj h).1) h2'
        obtain ⟨pPos, pNeg, hdecomp⟩ := alt_decomp h2 hn p hp_alt
        have hΔ_mem : xEmbed Δx ∈ InvPolySubalg k n := by
          intro σ hσ
          have hσA : σ ∈ alternatingGroup (Fin n) := by classical simpa [DeckGroup, h2] using hσ
          have hsign : Equiv.Perm.sign σ = 1 := Equiv.Perm.mem_alternatingGroup.mp hσA
          have hcomm : (permPolyRing k n σ).toAlgHom.comp xEmbed = xEmbed.comp (MvPolynomial.rename σ) := by
            apply MvPolynomial.algHom_ext; intro i; simp [permPolyRing, xEmbed, MvPolynomial.renameEquiv_apply]
          change ((permPolyRing k n σ).toAlgHom.comp xEmbed) Δx = _
          rw [hcomm, AlgHom.comp_apply, vandermondePoly_rename, hsign]; simp [Δx]
        have hD_Δ : D ⟨xEmbed Δx, hΔ_mem⟩ = 0 := by
          have hsq_eq : (⟨xEmbed (Δx ^ 2), hΔsq_mem⟩ : InvPolySubalg k n) =
              ⟨xEmbed Δx, hΔ_mem⟩ * ⟨xEmbed Δx, hΔ_mem⟩ := by
            apply Subtype.ext; simp [pow_two, map_mul]
          have h1 := hD_Δsq
          rw [hsq_eq, D.leibniz] at h1
          simp only [Algebra.smul_def] at h1
          have h2D : ((2 : k) * φP ⟨xEmbed Δx, hΔ_mem⟩) * D ⟨xEmbed Δx, hΔ_mem⟩ = 0 := by
            linear_combination h1
          have hne : (2 : k) * φP ⟨xEmbed Δx, hΔ_mem⟩ ≠ 0 := by
            rw [hφ_xEmbed Δx hΔ_mem]
            exact mul_ne_zero h2 hφ_Δ_ne
          exact (mul_eq_zero.mp h2D).resolve_left hne
        have hpPos_mem : xEmbed pPos.1 ∈ InvPolySubalg k n := fun σ _ => by
          have hcomm : (permPolyRing k n σ).toAlgHom.comp xEmbed = xEmbed.comp (MvPolynomial.rename σ) := by
            apply MvPolynomial.algHom_ext; intro i; simp [permPolyRing, xEmbed, MvPolynomial.renameEquiv_apply]
          change ((permPolyRing k n σ).toAlgHom.comp xEmbed) pPos.1 = _
          rw [hcomm, AlgHom.comp_apply, pPos.2 σ]
        have hpNeg_mem : xEmbed pNeg.1 ∈ InvPolySubalg k n := fun σ _ => by
          have hcomm : (permPolyRing k n σ).toAlgHom.comp xEmbed = xEmbed.comp (MvPolynomial.rename σ) := by
            apply MvPolynomial.algHom_ext; intro i; simp [permPolyRing, xEmbed, MvPolynomial.renameEquiv_apply]
          change ((permPolyRing k n σ).toAlgHom.comp xEmbed) pNeg.1 = _
          rw [hcomm, AlgHom.comp_apply, pNeg.2 σ]
        have heq_sub : (⟨xEmbed p, hp⟩ : InvPolySubalg k n) =
            ⟨xEmbed pPos.1, hpPos_mem⟩ + ⟨xEmbed Δx, hΔ_mem⟩ * ⟨xEmbed pNeg.1, hpNeg_mem⟩ := by
          apply Subtype.ext; simp [hdecomp, map_add, map_mul, Δx]
        rw [heq_sub, map_add, D.leibniz, hD_symm pPos hpPos_mem, hD_Δ, hD_symm pNeg hpNeg_mem]
        simp
    ext f
    let eXY : MvPolynomial (Fin n × Fin 2) k ≃ₐ[k] MvPolynomial (Fin n) (MvPolynomial (Fin n) k) :=
      (MvPolynomial.renameEquiv k
        { toFun := fun p => if p.2 = 0 then Sum.inr p.1 else Sum.inl p.1
          invFun := fun s => match s with | Sum.inl i => (i, 1) | Sum.inr i => (i, 0)
          left_inv := fun ⟨i, j⟩ => by fin_cases j <;> simp
          right_inv := fun s => by cases s <;> simp }).trans
        (MvPolynomial.sumAlgEquiv k (Fin n) (Fin n))
    let V : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) k) :=
      Matrix.vandermonde (fun i : Fin n => MvPolynomial.X i)
    let adjV : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) k) := V.transpose.adjugate
    have hadj_mul : adjV * V.transpose = Δx • (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) k)) := by
      simpa [adjV, Δx, vandermondePoly, Matrix.det_transpose] using Matrix.adjugate_mul V.transpose
    have hmul_adj : V.transpose * adjV = Δx • (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) k)) := by
      simpa [adjV, Δx, vandermondePoly, Matrix.det_transpose] using Matrix.mul_adjugate V.transpose
    let P : MvPolynomial (Fin n) (MvPolynomial (Fin n) k) := eXY f.1
    let d : ℕ := P.totalDegree
    let Q_S : MvPolynomial (Fin n) (MvPolynomial (Fin n) k) :=
      ∑ α ∈ P.support,
        MvPolynomial.C (P.coeff α * (Δx ^ 2) ^ (d - α.sum fun _ m => m)) *
          ∏ i : Fin n, (∑ r : Fin n, MvPolynomial.C (Δx * adjV i r) * MvPolynomial.X r) ^ (α i)
    let evalS : MvPolynomial (Fin n) (MvPolynomial (Fin n) k) →ₐ[k] MvPolynomial (Fin n × Fin 2) k :=
      { toRingHom := MvPolynomial.eval₂Hom xEmbed.toRingHom (fun r => (sPoly r).1)
        commutes' := fun c => by
          change MvPolynomial.eval₂Hom xEmbed.toRingHom _ (MvPolynomial.C (MvPolynomial.C c)) = _
          simp [xEmbed, MvPolynomial.algebraMap_eq] }
    have hevalS_C : ∀ p : MvPolynomial (Fin n) k, evalS (MvPolynomial.C p) = xEmbed p := by
      intro p; change MvPolynomial.eval₂Hom xEmbed.toRingHom _ (MvPolynomial.C p) = _; simp
    have hevalS_X : ∀ r : Fin n, evalS (MvPolynomial.X r) = (sPoly r).1 := by
      intro r; change MvPolynomial.eval₂Hom xEmbed.toRingHom _ (MvPolynomial.X r) = _; simp
    have hrow_id : ∀ i : Fin n,
        evalS (∑ r : Fin n, MvPolynomial.C (Δx * adjV i r) * MvPolynomial.X r) =
          xEmbed (Δx ^ 2) * MvPolynomial.X (i, 1) := by
      intro i
      simp only [map_sum, map_mul, hevalS_C, hevalS_X, sPoly, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin n,
          (∑ r : Fin n, xEmbed Δx * xEmbed (adjV i r) *
            ((MvPolynomial.X (j, 0) : MvPolynomial (Fin n × Fin 2) k) ^ r.1 * MvPolynomial.X (j, 1))) =
          xEmbed (Δx * (adjV * V.transpose) i j) * MvPolynomial.X (j, 1) := by
        intro j
        rw [Matrix.mul_apply, Finset.mul_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Matrix.transpose_apply, V, Matrix.vandermonde, Matrix.of_apply, map_mul,
          map_pow, xEmbed, MvPolynomial.rename_X]
        ring
      trans ∑ j : Fin n, xEmbed (Δx * (Δx • (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) k))) i j) *
          MvPolynomial.X (j, 1)
      · exact Finset.sum_congr rfl fun j _ => by rw [hterm j, hadj_mul]
      · rw [Finset.sum_eq_single i]
        · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, pow_two, map_mul]
        · intro j _ hji
          simp only [Matrix.smul_apply, Matrix.one_apply_ne hji.symm, smul_zero, mul_zero,
            map_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
    have hevalS_Q : evalS Q_S = xEmbed ((Δx ^ 2) ^ d) * f.1 := by
      have hQ_eval : evalS Q_S = ∑ α ∈ P.support,
          xEmbed (P.coeff α * (Δx ^ 2) ^ (d - α.sum fun _ m => m)) *
            ∏ i : Fin n, (xEmbed (Δx ^ 2) * MvPolynomial.X (i, 1)) ^ (α i) := by
        simp only [Q_S, map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_mul, hevalS_C, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_pow, hrow_id i]
      rw [hQ_eval]
      have hf_eq : f.1 = ∑ α ∈ P.support,
          xEmbed (P.coeff α) * ∏ i : Fin n, (MvPolynomial.X (i, 1) : MvPolynomial (Fin n × Fin 2) k) ^ (α i) := by
        have hP : P = ∑ α ∈ P.support, MvPolynomial.monomial α (P.coeff α) := (MvPolynomial.as_sum P)
        have hsymm : ∀ q : MvPolynomial (Fin n) (MvPolynomial (Fin n) k),
            eXY.symm q = MvPolynomial.eval₂Hom xEmbed.toRingHom (fun i => MvPolynomial.X (i, 1)) q := by
          intro q
          change eXY.symm.toRingHom q = MvPolynomial.eval₂Hom xEmbed.toRingHom (fun i => MvPolynomial.X (i, 1)) q
          refine RingHom.congr_fun ?_ q
          apply MvPolynomial.ringHom_ext'
          · apply MvPolynomial.ringHom_ext'
            · apply RingHom.ext; intro c
              change eXY.symm (MvPolynomial.C (MvPolynomial.C c)) =
                MvPolynomial.eval₂Hom xEmbed.toRingHom _ (MvPolynomial.C (MvPolynomial.C c))
              simp [eXY, xEmbed]
            · intro i
              change eXY.symm (MvPolynomial.C (MvPolynomial.X i)) =
                MvPolynomial.eval₂Hom xEmbed.toRingHom _ (MvPolynomial.C (MvPolynomial.X i))
              simp [eXY, xEmbed, MvPolynomial.renameEquiv_apply]
          · intro i
            change eXY.symm (MvPolynomial.X i) =
              MvPolynomial.eval₂Hom xEmbed.toRingHom _ (MvPolynomial.X i)
            simp [eXY, MvPolynomial.renameEquiv_apply]
        have h1 : f.1 = eXY.symm P := (eXY.symm_apply_apply f.1).symm
        conv_lhs => rw [h1, hsymm, hP, map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, map_finsuppProd]
        simp only [map_pow, MvPolynomial.eval₂Hom_X']
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        rfl
      conv_rhs => rw [hf_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      have hdeg_le : (α.sum fun _ m => m) ≤ d :=
        Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ m => m) hα
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hpow_add : (Δx ^ 2) ^ (d - α.sum fun _ m => m) * (Δx ^ 2) ^ (∑ i : Fin n, α i) =
          (Δx ^ 2) ^ d := by
        rw [← pow_add]
        congr 1
        have hsum_eq : (∑ i : Fin n, α i) = α.sum fun _ m => m := by
          rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => rfl)]
        rw [hsum_eq]
        exact Nat.sub_add_cancel hdeg_le
      rw [map_mul, ← map_pow, mul_assoc, ← mul_assoc (xEmbed ((Δx ^ 2) ^ (d - α.sum fun _ m => m))),
        ← map_mul, hpow_add, mul_left_comm]
    have hevalS_inj : Function.Injective evalS := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      let back : MvPolynomial (Fin n × Fin 2) k →ₐ[k] MvPolynomial (Fin n) (MvPolynomial (Fin n) k) :=
        MvPolynomial.aeval fun p =>
          if p.2 = 0 then MvPolynomial.C (MvPolynomial.X p.1)
          else ∑ r : Fin n, MvPolynomial.C (adjV p.1 r) * MvPolynomial.X r
      have hcomp_C : ∀ p : MvPolynomial (Fin n) k, back (xEmbed p) = MvPolynomial.C p := by
        intro p
        let rhs : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) (MvPolynomial (Fin n) k) :=
          MvPolynomial.aeval fun i => MvPolynomial.C (MvPolynomial.X i)
        have hrhs : ∀ p, rhs p = MvPolynomial.C p := fun p => by
          induction p using MvPolynomial.induction_on with
          | C c =>
            simp only [rhs, MvPolynomial.aeval_C]
            rfl
          | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
          | mul_X p₁ i h₁ => rw [map_mul, map_mul, h₁]; simp [rhs]
        rw [← hrhs p]
        change (back.comp xEmbed) p = rhs p
        refine AlgHom.congr_fun ?_ p
        apply MvPolynomial.algHom_ext; intro i; simp [back, xEmbed, rhs]
      have hcomp_S : ∀ r : Fin n, back ((sPoly r).1) = MvPolynomial.C Δx * MvPolynomial.X r := by
        intro r
        simp only [sPoly, map_sum, map_mul, map_pow, back, MvPolynomial.aeval_X, ↓reduceIte,
          Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hterm : ∀ j : Fin n,
            (∑ i : Fin n, MvPolynomial.C (MvPolynomial.X i) ^ r.1 *
              (MvPolynomial.C (adjV i j) * MvPolynomial.X j)) =
            MvPolynomial.C ((V.transpose * adjV) r j) * MvPolynomial.X j := by
          intro j
          rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.transpose_apply, V, Matrix.vandermonde, Matrix.of_apply, map_mul,
            map_pow]
          ring
        simp_rw [hterm, hmul_adj]
        rw [Finset.sum_eq_single r]
        · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        · intro j _ hjr
          simp only [Matrix.smul_apply, Matrix.one_apply_ne hjr.symm, smul_zero, map_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ r) h
      have hback_all : ∀ q' : MvPolynomial (Fin n) (MvPolynomial (Fin n) k),
          back (evalS q') =
            MvPolynomial.aeval (fun r : Fin n => MvPolynomial.C Δx * MvPolynomial.X r) q' := by
        intro q'
        induction q' using MvPolynomial.induction_on with
        | C p => rw [hevalS_C, hcomp_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
        | mul_X q₁ r h₁ => rw [map_mul, map_mul, map_mul, hevalS_X, hcomp_S, h₁, MvPolynomial.aeval_X]
      have hback_q := hback_all q
      have h0 : MvPolynomial.aeval (fun r : Fin n => MvPolynomial.C Δx * MvPolynomial.X r) q = 0 := by
        rw [← hback_q, hq, map_zero]
      apply MvPolynomial.ext; intro α
      have hcoeff : MvPolynomial.coeff α
          (MvPolynomial.aeval (fun r : Fin n => MvPolynomial.C Δx * MvPolynomial.X r) q) =
          Δx ^ (α.sum fun _ m => m) * q.coeff α := by
        conv_lhs => rw [MvPolynomial.as_sum q]
        rw [map_sum, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single α]
        · rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
            map_finsuppProd]
          simp only [map_pow, MvPolynomial.aeval_X]
          have hprod : (α.prod fun r m => (MvPolynomial.C Δx * MvPolynomial.X r) ^ m) =
              MvPolynomial.C (Δx ^ (α.sum fun _ m => m)) * MvPolynomial.monomial α 1 := by
            simp only [mul_pow, Finsupp.prod_mul, ← map_pow]
            congr 1
            · rw [Finsupp.prod, Finsupp.sum, ← map_prod, Finset.prod_pow_eq_pow_sum]
            · rw [MvPolynomial.monomial_eq, map_one, one_mul]
          rw [hprod, ← mul_assoc, ← map_mul, mul_comm (q.coeff α), MvPolynomial.coeff_C_mul,
            MvPolynomial.coeff_monomial, if_pos rfl, mul_one]
        · intro β _ hβα
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
            map_finsuppProd]
          simp only [map_pow, MvPolynomial.aeval_X]
          have hprod : (β.prod fun r m => (MvPolynomial.C Δx * MvPolynomial.X r) ^ m) =
              MvPolynomial.C (Δx ^ (β.sum fun _ m => m)) * MvPolynomial.monomial β 1 := by
            simp only [mul_pow, Finsupp.prod_mul, ← map_pow]
            congr 1
            · rw [Finsupp.prod, Finsupp.sum, ← map_prod, Finset.prod_pow_eq_pow_sum]
            · rw [MvPolynomial.monomial_eq, map_one, one_mul]
          rw [hprod, ← mul_assoc, ← map_mul, MvPolynomial.coeff_C_mul,
            MvPolynomial.coeff_monomial, if_neg hβα, mul_zero]
        · intro hα
          have h0c : q.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
          simp [h0c]
      rw [h0, MvPolynomial.coeff_zero] at hcoeff
      exact (mul_eq_zero.mp hcoeff.symm).resolve_left (pow_ne_zero _ (vandermondePoly_ne_zero k n))
    have hQ_coeff_inv : ∀ α : Fin n →₀ ℕ, xEmbed (Q_S.coeff α) ∈ InvPolySubalg k n := by
      intro α σ hσ
      have hcomm : (permPolyRing k n σ).toAlgHom.comp xEmbed = xEmbed.comp (MvPolynomial.rename σ) := by
        apply MvPolynomial.algHom_ext; intro i; simp [permPolyRing, xEmbed, MvPolynomial.renameEquiv_apply]
      have hmap_eval_all : ∀ q' : MvPolynomial (Fin n) (MvPolynomial (Fin n) k),
          evalS (MvPolynomial.map (MvPolynomial.rename σ).toRingHom q') =
          permPolyRing k n σ (evalS q') := by
        intro q'
        induction q' using MvPolynomial.induction_on with
        | C p =>
          simp only [MvPolynomial.map_C, hevalS_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          exact (AlgHom.congr_fun hcomm p).symm
        | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
        | mul_X q₁ r h₁ =>
          rw [map_mul, map_mul, map_mul, map_mul, MvPolynomial.map_X, hevalS_X, h₁, (sPoly r).2 σ hσ]
      have hmap_eval := hmap_eval_all Q_S
      have hinv_QS : permPolyRing k n σ (evalS Q_S) = evalS Q_S := by
        rw [hevalS_Q, map_mul, f.2 σ hσ]
        congr 1
        have hpow_mem : xEmbed ((Δx ^ 2) ^ d) ∈ InvPolySubalg k n := by
          rw [map_pow]; exact Subalgebra.pow_mem _ hΔsq_mem d
        exact hpow_mem σ hσ
      have hQ_eq : MvPolynomial.map (MvPolynomial.rename σ).toRingHom Q_S = Q_S :=
        hevalS_inj (hmap_eval.trans hinv_QS)
      have hcoeff := congr_arg (MvPolynomial.coeff α) hQ_eq
      rw [MvPolynomial.coeff_map] at hcoeff
      change ((permPolyRing k n σ).toAlgHom.comp xEmbed) (Q_S.coeff α) = _
      rw [hcomm, AlgHom.comp_apply]
      exact congr_arg xEmbed hcoeff
    have hpow_mem : xEmbed ((Δx ^ 2) ^ d) ∈ InvPolySubalg k n := by
      rw [map_pow]; exact Subalgebra.pow_mem _ hΔsq_mem d
    have hprod_eq : (⟨xEmbed ((Δx ^ 2) ^ d), hpow_mem⟩ : InvPolySubalg k n) * f =
        ∑ α ∈ Q_S.support,
          (⟨xEmbed (Q_S.coeff α), hQ_coeff_inv α⟩ : InvPolySubalg k n) *
            ∏ r : Fin n, (sPoly r) ^ (α r) := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum,
        SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
      rw [← hevalS_Q]
      conv_lhs => rw [MvPolynomial.as_sum Q_S]
      rw [map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul, hevalS_C, map_finsuppProd]
      simp only [map_pow, hevalS_X]
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    have hD_rhs : D ((⟨xEmbed ((Δx ^ 2) ^ d), hpow_mem⟩ : InvPolySubalg k n) * f) = 0 := by
      rw [hprod_eq, map_sum]
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [D.leibniz, hD_deckX (Q_S.coeff α) (hQ_coeff_inv α)]
      have hD_prod : D (∏ r : Fin n, (sPoly r) ^ (α r)) = 0 := by
        have hsub : ∀ S : Finset (Fin n), D (∏ r ∈ S, (sPoly r) ^ (α r)) = 0 := by
          intro S; induction S using Finset.induction_on with
          | empty => simp [D.map_one_eq_zero]
          | @insert r S hr ih =>
            rw [Finset.prod_insert hr, D.leibniz, ih]
            have hpw : ∀ m : ℕ, D ((sPoly r) ^ m) = 0 := by
              intro m; induction m with
              | zero => simp [D.map_one_eq_zero]
              | succ m ihm => rw [pow_succ, D.leibniz, ihm, hDs r]; simp
            rw [hpw]; simp
        exact hsub Finset.univ
      rw [hD_prod]; simp
    rw [D.leibniz, hD_deckX ((Δx ^ 2) ^ d) hpow_mem] at hD_rhs
    simp only [Algebra.smul_def, mul_zero, add_zero] at hD_rhs
    have hφ_pow_ne : φP ⟨xEmbed ((Δx ^ 2) ^ d), hpow_mem⟩ ≠ 0 := by
      rw [hφ_xEmbed ((Δx ^ 2) ^ d) hpow_mem, map_pow, map_pow]
      exact pow_ne_zero d (pow_ne_zero 2 hφ_Δ_ne)
    exact (mul_eq_zero.mp hD_rhs).resolve_left hφ_pow_ne
  refine ⟨Module.Finite.of_injective evalTest hinj, ?_⟩
  calc Module.finrank k (Derivation k (InvPolySubalg k n) k)
      ≤ Module.finrank k ((Fin n → k) × (Fin n → k)) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = 2 * n := by
        rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
        omega

/-- Construct a `k`-derivation at a `k`-point `φ : A →ₐ[k] k` from a `k`-linear functional `L`
vanishing on `1` and on products of elements in `ker φ`. -/
private def derAtPointOfLinear {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (φ : A →ₐ[k] k)
    (L : A →ₗ[k] k) (h1 : L 1 = 0)
    (hker : ∀ a b : A, φ a = 0 → φ b = 0 → L (a * b) = 0) :
    letI : Algebra A k := φ.toRingHom.toAlgebra
    letI : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq (fun r => by
      change r = φ (algebraMap k A r); rw [AlgHom.commutes]; rfl)
    Derivation k A k :=
  letI : Algebra A k := φ.toRingHom.toAlgebra
  letI : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = φ (algebraMap k A r); rw [AlgHom.commutes]; rfl)
  { toLinearMap := L
    map_one_eq_zero' := h1
    leibniz' := fun a b => by
      have ha0 : φ (a - algebraMap k A (φ a)) = 0 := by simp [map_sub, AlgHom.commutes]
      have hb0 : φ (b - algebraMap k A (φ b)) = 0 := by simp [map_sub, AlgHom.commutes]
      have h0 := hker _ _ ha0 hb0
      have hLalg : ∀ c : k, L (algebraMap k A c) = 0 := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
      have hprod : (a - algebraMap k A (φ a)) * (b - algebraMap k A (φ b)) =
          a * b - φ a • b - φ b • a + algebraMap k A (φ a * φ b) := by
        simp only [Algebra.smul_def, map_mul]; ring
      rw [hprod, map_add, map_sub, map_sub, map_smul, map_smul, hLalg, add_zero] at h0
      change L (a * b) = φ a * L b + φ b * L a
      linear_combination h0 }

/-- `MvPolynomial.esymm (Fin m) R r` is homogeneous of degree `r`. -/
private lemma esymm_isHomogeneous_fin {R : Type} [CommRing R] (m r : ℕ) :
    (MvPolynomial.esymm (Fin m) R r).IsHomogeneous r := by
  intro d hd
  rw [MvPolynomial.esymm, MvPolynomial.coeff_sum] at hd
  obtain ⟨s, hs, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [Finset.mem_powersetCard] at hs
  have hprod : ∀ t : Finset (Fin m), (∏ i ∈ t, (MvPolynomial.X i : MvPolynomial (Fin m) R)) =
      MvPolynomial.monomial (∑ i ∈ t, Finsupp.single i 1) 1 := by
    intro t; induction t using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, MvPolynomial.X,
        MvPolynomial.monomial_mul, one_mul]
  rw [hprod s, MvPolynomial.coeff_monomial] at hne
  have hd_eq : ∑ i ∈ s, Finsupp.single i 1 = d := by
    by_contra h
    exact hne (if_neg h)
  rw [← hd_eq, map_sum]
  simp [Finsupp.weight_single, hs.2]

/-- The Vandermonde polynomial `vandermondePoly k n` is homogeneous of degree `∑ i : Fin n, i.1`. -/
private lemma vandermondePoly_isHomogeneous (k : Type) [CommRing k] (n : ℕ) :
    (vandermondePoly k n).IsHomogeneous (∑ i : Fin n, i.1) := by
  intro d hd
  rw [vandermondePoly, Matrix.det_apply, MvPolynomial.coeff_sum] at hd
  obtain ⟨σ, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hprod : (∏ i : Fin n,
      (Matrix.vandermonde (fun j : Fin n => (MvPolynomial.X j : MvPolynomial (Fin n) k)) (σ i) i)) =
      MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (σ i) i.1) 1 := by
    have hsub : ∀ S : Finset (Fin n),
        (∏ i ∈ S, (MvPolynomial.X (σ i) : MvPolynomial (Fin n) k) ^ i.1) =
        MvPolynomial.monomial (∑ i ∈ S, Finsupp.single (σ i) i.1) 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul, one_mul]
    simpa [Matrix.vandermonde] using hsub Finset.univ
  rw [hprod, Units.smul_def, MvPolynomial.smul_monomial, MvPolynomial.coeff_monomial] at hne
  have hd_eq : ∑ i : Fin n, Finsupp.single (σ i) i.1 = d := by
    by_contra h
    exact hne (if_neg h)
  rw [← hd_eq, map_sum]
  simp [Finsupp.weight_single]

/-- If a polynomial `p` is homogeneous of degree `D`, then every monomial in `p * q` has
total degree at least `D`. -/
private lemma coeff_mul_eq_zero_of_isHomogeneous {k ι : Type} [CommRing k] [Fintype ι]
    [DecidableEq ι]
    {p q : MvPolynomial ι k} {D : ℕ} (hp : p.IsHomogeneous D)
    {d : ι →₀ ℕ} (hd : d.sum (fun _ e => e) < D) :
    (p * q).coeff d = 0 := by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab => ?_
  have hab' : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  by_cases hp0 : p.coeff ab.1 = 0
  · simp [hp0]
  · exfalso
    have hdeg1 : Finsupp.weight (1 : ι → ℕ) ab.1 = D := hp hp0
    have hsum_add : Finsupp.weight (1 : ι → ℕ) d =
        Finsupp.weight (1 : ι → ℕ) ab.1 + Finsupp.weight (1 : ι → ℕ) ab.2 := by
      rw [← hab', map_add]
    have hwd : Finsupp.weight (1 : ι → ℕ) d = d.sum (fun _ e => e) := by
      simp [Finsupp.weight_apply]
    omega

private lemma mvPoly_rename_comp_apply {k : Type} [CommRing k] {α : Type}
    (σ₁ σ₂ : Equiv.Perm α) (p : MvPolynomial α k) :
    MvPolynomial.rename σ₁ (MvPolynomial.rename σ₂ p) = MvPolynomial.rename (σ₁ * σ₂) p := by
  change ((MvPolynomial.rename σ₁).comp (MvPolynomial.rename σ₂)) p = _
  rw [MvPolynomial.rename_comp_rename]; rfl

private def singOriginPoint (k : Type) [Field k] (n : ℕ) : InvPolySubalg k n →ₐ[k] k :=
  (MvPolynomial.aeval (fun _ : Fin n × Fin 2 => (0 : k))).comp (InvPolySubalg k n).val

private lemma singOriginPoint_coeff (k : Type) [Field k] (n : ℕ) (f : InvPolySubalg k n) :
    singOriginPoint k n f = f.1.coeff 0 := by
  change MvPolynomial.aeval (fun _ : Fin n × Fin 2 => (0 : k)) f.1 = MvPolynomial.coeff 0 f.1
  rw [← MvPolynomial.constantCoeff_eq]
  change (MvPolynomial.aeval (fun _ : Fin n × Fin 2 => (0 : k))) f.1 =
    (MvPolynomial.constantCoeff : MvPolynomial (Fin n × Fin 2) k →+* k) f.1
  induction f.1 using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp => simp [map_mul, hp]

private def singXEmbed (k : Type) [Field k] (n : ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n × Fin 2) k :=
  MvPolynomial.rename fun i => (i, 0)

private def singYEmbed (k : Type) [Field k] (n : ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n × Fin 2) k :=
  MvPolynomial.rename fun i => (i, 1)

private def singEvalY0 (k : Type) [Field k] (n : ℕ) :
    MvPolynomial (Fin n × Fin 2) k →ₐ[k] MvPolynomial (Fin n) k :=
  MvPolynomial.aeval fun p => if p.2 = 0 then MvPolynomial.X p.1 else 0

private lemma singEvalY0_comm (k : Type) [Field k] (n : ℕ) (σ : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n × Fin 2) k) :
    MvPolynomial.rename σ (singEvalY0 k n p) = singEvalY0 k n (permPolyRing k n σ p) := by
  change ((MvPolynomial.rename σ).comp (singEvalY0 k n)) p =
    ((singEvalY0 k n).comp (permPolyRing k n σ).toAlgHom) p
  refine AlgHom.congr_fun ?_ p
  apply MvPolynomial.algHom_ext; intro ⟨i, j⟩
  fin_cases j <;> simp [singEvalY0, permPolyRing, MvPolynomial.renameEquiv_apply]

private lemma singEvalY0_xEmbed (k : Type) [Field k] (n : ℕ) (p : MvPolynomial (Fin n) k) :
    singEvalY0 k n (singXEmbed k n p) = p := by
  change ((singEvalY0 k n).comp (singXEmbed k n)) p = AlgHom.id k _ p
  refine AlgHom.congr_fun ?_ p
  apply MvPolynomial.algHom_ext; intro i; simp [singEvalY0, singXEmbed]

private lemma singEvalY0_const (k : Type) [Field k] (n : ℕ) (p : MvPolynomial (Fin n × Fin 2) k) :
    (singEvalY0 k n p).coeff 0 = p.coeff 0 := by
  have h1 : ∀ q : MvPolynomial (Fin n) k, q.coeff 0 = MvPolynomial.aeval (fun _ => (0 : k)) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X q₁ i _ => rw [map_mul, MvPolynomial.aeval_X, mul_zero, MvPolynomial.coeff_mul_X']; simp
  have h2 : ∀ q : MvPolynomial (Fin n × Fin 2) k,
      q.coeff 0 = MvPolynomial.aeval (fun _ => (0 : k)) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X q₁ v _ => rw [map_mul, MvPolynomial.aeval_X, mul_zero, MvPolynomial.coeff_mul_X']; simp
  rw [h1, h2]
  change ((MvPolynomial.aeval (fun _ => (0 : k))).comp (singEvalY0 k n)) p = _
  refine AlgHom.congr_fun ?_ p
  apply MvPolynomial.algHom_ext; intro ⟨i, j⟩
  fin_cases j <;> simp [singEvalY0]

private def singEPoly (k : Type) [Field k] (n : ℕ) (r : Fin n) : InvPolySubalg k n :=
  ⟨singXEmbed k n (MvPolynomial.esymm (Fin n) k (r.1 + 1)), fun σ _ => by
    change ((permPolyRing k n σ).toAlgHom.comp (singXEmbed k n)) _ = _
    have hc : (permPolyRing k n σ).toAlgHom.comp (singXEmbed k n) =
        (singXEmbed k n).comp (MvPolynomial.rename σ) := by
      apply MvPolynomial.algHom_ext; intro i; simp [permPolyRing, singXEmbed, MvPolynomial.renameEquiv_apply]
    rw [hc, AlgHom.comp_apply, MvPolynomial.esymm_isSymmetric _ _ _ σ]⟩

private def singSPoly (k : Type) [Field k] (n : ℕ) (r : Fin n) : InvPolySubalg k n :=
  ⟨∑ i : Fin n, (MvPolynomial.X (i, 0) : MvPolynomial (Fin n × Fin 2) k) ^ r.1 *
      MvPolynomial.X (i, 1), fun σ _ => by
    simp only [permPolyRing, MvPolynomial.renameEquiv_apply, map_sum, map_mul, map_pow,
      MvPolynomial.rename_X, Equiv.prodCongr_apply]
    exact Fintype.sum_equiv σ _ _ (fun _ => rfl)⟩

private def singE2Y (k : Type) [Field k] (n : ℕ) : InvPolySubalg k n :=
  ⟨singYEmbed k n (MvPolynomial.esymm (Fin n) k 2), fun σ _ => by
    change ((permPolyRing k n σ).toAlgHom.comp (singYEmbed k n)) _ = _
    have hc : (permPolyRing k n σ).toAlgHom.comp (singYEmbed k n) =
        (singYEmbed k n).comp (MvPolynomial.rename σ) := by
      apply MvPolynomial.algHom_ext; intro i; simp [permPolyRing, singYEmbed, MvPolynomial.renameEquiv_apply]
    rw [hc, AlgHom.comp_apply, MvPolynomial.esymm_isSymmetric _ _ _ σ]⟩

private lemma esymm_coeff_zero_of_min_deg {k : Type} [Field k] {m : ℕ}
    (q : MvPolynomial (Fin (m + 1)) k) (D : ℕ)
    (hD : ∀ d : Fin (m + 1) →₀ ℕ, d.sum (fun _ e => e) < D →
      ((MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1)) q).1).coeff d = 0)
    (α : Fin (m + 1) →₀ ℕ) (hα : (∑ r : Fin (m + 1), (r.1 + 1) * α r) < D) :
    q.coeff α = 0 := by
  let w : ℕ := ∑ r : Fin (m + 1), (r.1 + 1) * α r
  let q_w : MvPolynomial (Fin (m + 1)) k :=
    ∑ β ∈ q.support.filter (fun β => (∑ r : Fin (m + 1), (r.1 + 1) * β r) = w),
      MvPolynomial.monomial β (q.coeff β)
  let q_ne : MvPolynomial (Fin (m + 1)) k :=
    ∑ β ∈ q.support.filter (fun β => (∑ r : Fin (m + 1), (r.1 + 1) * β r) ≠ w),
      MvPolynomial.monomial β (q.coeff β)
  have hq_split : q = q_w + q_ne := by
    conv_lhs => rw [MvPolynomial.as_sum q]
    exact (Finset.sum_filter_add_sum_filter_not q.support
      (fun β => (∑ r : Fin (m + 1), (r.1 + 1) * β r) = w) _).symm
  have hmono_hom : ∀ (β : Fin (m + 1) →₀ ℕ) (c : k),
      ((MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))
        (MvPolynomial.monomial β c)).1).IsHomogeneous (∑ r : Fin (m + 1), (r.1 + 1) * β r) := by
    intro β c
    have heval : (MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))
        (MvPolynomial.monomial β c)).1 =
        MvPolynomial.C c * ∏ r : Fin (m + 1), (MvPolynomial.esymm (Fin (m + 1)) k (r.1 + 1)) ^ (β r) := by
      change (MvPolynomial.symmetricSubalgebra (Fin (m + 1)) k).val
        (MvPolynomial.esymmAlgHom (Fin (m + 1)) k (m + 1) (MvPolynomial.monomial β c)) = _
      rw [MvPolynomial.esymmAlgHom, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd]
      simp only [MvPolynomial.algebraMap_eq, map_pow, MvPolynomial.aeval_X]
      congr 1
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      rfl
    rw [heval]
    have hC : (MvPolynomial.C c : MvPolynomial (Fin (m + 1)) k).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C _ c
    have hP : (∏ r : Fin (m + 1), (MvPolynomial.esymm (Fin (m + 1)) k (r.1 + 1)) ^ (β r)).IsHomogeneous
        (∑ r : Fin (m + 1), (r.1 + 1) * β r) := by
      have hsub : ∀ S : Finset (Fin (m + 1)),
          (∏ r ∈ S, (MvPolynomial.esymm (Fin (m + 1)) k (r.1 + 1)) ^ (β r)).IsHomogeneous
            (∑ r ∈ S, (r.1 + 1) * β r) := by
        intro S; induction S using Finset.induction_on with
        | empty => simp [MvPolynomial.isHomogeneous_one]
        | @insert r S hr ih =>
          rw [Finset.prod_insert hr, Finset.sum_insert hr]
          exact ((esymm_isHomogeneous_fin (m + 1) (r.1 + 1)).pow (β r)).mul ih
      exact hsub Finset.univ
    simpa using hC.mul hP
  have hqw_hom : ((MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1)) q_w).1).IsHomogeneous w := by
    have hsum : (MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1)) q_w).1 =
        ∑ β ∈ q.support.filter (fun β => (∑ r : Fin (m + 1), (r.1 + 1) * β r) = w),
          (MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))
            (MvPolynomial.monomial β (q.coeff β))).1 := by
      simp [q_w, map_sum]
    rw [hsum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun β hβ => ?_
    rw [Finset.mem_filter] at hβ
    rw [← hβ.2]
    exact hmono_hom β (q.coeff β)
  have hqw_zero : (MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1)) q_w).1 = 0 := by
    ext d
    rw [MvPolynomial.coeff_zero]
    have hwd : Finsupp.weight (1 : Fin (m + 1) → ℕ) d = d.sum (fun _ e => e) := by
      simp [Finsupp.weight_apply]
    by_cases hd : Finsupp.weight (1 : Fin (m + 1) → ℕ) d = w
    · have hqne_d : ((MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1)) q_ne).1).coeff d = 0 := by
        have hsum : (MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1)) q_ne).1 =
            ∑ β ∈ q.support.filter (fun β => (∑ r : Fin (m + 1), (r.1 + 1) * β r) ≠ w),
              (MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))
                (MvPolynomial.monomial β (q.coeff β))).1 := by
          simp [q_ne, map_sum]
        rw [hsum, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun β hβ => ?_
        rw [Finset.mem_filter] at hβ
        by_contra hne
        have hdeg := hmono_hom β (q.coeff β) hne
        omega
      have htot : ((MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1)) q).1).coeff d = 0 :=
        hD d (by omega)
      rw [hq_split, map_add, Subalgebra.coe_add, MvPolynomial.coeff_add, hqne_d, add_zero] at htot
      exact htot
    · by_contra hne
      exact hd (hqw_hom hne)
  have hqw_eq0 : q_w = 0 := by
    apply (MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).injective
    apply Subtype.ext
    rw [hqw_zero, map_zero, ZeroMemClass.coe_zero]
  have hc := congr_arg (MvPolynomial.coeff α) hqw_eq0
  rw [MvPolynomial.coeff_zero] at hc
  simp only [q_w, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
  by_cases hmem : α ∈ q.support
  · rw [Finset.sum_eq_single α] at hc
    · simpa using hc
    · intro β _ hβα; simp [hβα]
    · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hmem, rfl⟩)).elim
  · exact MvPolynomial.notMem_support_iff.mp hmem

private lemma sing_der_D1_exists (k : Type) [Field k] {m : ℕ} (hn : 2 ≤ m + 1)
    (hcase : (2 : k) = 0 ∨ 3 ≤ m + 1) :
    ∃ D1 : Fin (m + 1) → PointDer (singOriginPoint k (m + 1)),
      (∀ r s, D1 r (singEPoly k (m + 1) s) = if r = s then 1 else 0) ∧
      (∀ r s, D1 r (singSPoly k (m + 1) s) = 0) ∧
      (∀ r, D1 r (singE2Y k (m + 1)) = 0) := by
  let : Decidable ((2 : k) = 0) := Classical.dec _
  let φ0 := singOriginPoint k (m + 1)
  let evalY0 := singEvalY0 k (m + 1)
  have hφ0_coeff := singOriginPoint_coeff k (m + 1)
  have hevalY0_comm := singEvalY0_comm k (m + 1)
  have hevalY0_xEmbed := singEvalY0_xEmbed k (m + 1)
  have hevalY0_const := singEvalY0_const k (m + 1)
  let symmProj : MvPolynomial (Fin (m + 1)) k →ₗ[k] MvPolynomial (Fin (m + 1)) k :=
    if h2 : (2 : k) = 0 then LinearMap.id
    else
      let τ01 : Equiv.Perm (Fin (m + 1)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      ((2 : k)⁻¹) • (LinearMap.id + (MvPolynomial.rename τ01).toLinearMap)
  have hsymmProj_isSymm : ∀ f : InvPolySubalg k (m + 1),
      MvPolynomial.IsSymmetric (symmProj (evalY0 f.1)) := by
    intro f σ
    by_cases h2 : (2 : k) = 0
    · simp only [symmProj, dif_pos h2, LinearMap.id_apply]
      rw [hevalY0_comm]
      have hσ : σ ∈ DeckGroup k (m + 1) := by classical simp [DeckGroup, h2]
      rw [f.2 σ hσ]
    · simp only [symmProj, dif_neg h2, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.id_apply, AlgHom.toLinearMap_apply]
      set τ01 : Equiv.Perm (Fin (m + 1)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      have hτ_odd : Equiv.Perm.sign τ01 = -1 := Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
      have hτ_sq : τ01 * τ01 = 1 := Equiv.swap_mul_self _ _
      have heven : ∀ π : Equiv.Perm (Fin (m + 1)), Equiv.Perm.sign π = 1 →
          MvPolynomial.rename π (evalY0 f.1) = evalY0 f.1 := by
        intro π hπ
        rw [hevalY0_comm]
        have hπ_mem : π ∈ DeckGroup k (m + 1) := by
          classical simp [DeckGroup, h2, Equiv.Perm.mem_alternatingGroup, hπ]
        rw [f.2 π hπ_mem]
      rw [map_smul, map_add, mvPoly_rename_comp_apply]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
      · have hconj : Equiv.Perm.sign (τ01 * (σ * τ01)) = 1 := by
          rw [map_mul, map_mul, hτ_odd, hs]; decide
        have h1 : MvPolynomial.rename (σ * τ01) (evalY0 f.1) =
            MvPolynomial.rename τ01 (evalY0 f.1) := by
          have hstep := heven _ hconj
          have hcomp : MvPolynomial.rename τ01 (MvPolynomial.rename (τ01 * (σ * τ01)) (evalY0 f.1)) =
              MvPolynomial.rename (σ * τ01) (evalY0 f.1) := by
            rw [mvPoly_rename_comp_apply, ← mul_assoc, hτ_sq, one_mul]
          rw [← hcomp, hstep]
        rw [heven σ hs, h1]
      · have h1_sign : Equiv.Perm.sign (τ01 * σ) = 1 := by rw [map_mul, hτ_odd, hs]; decide
        have h2_sign : Equiv.Perm.sign (σ * τ01) = 1 := by rw [map_mul, hτ_odd, hs]; decide
        have h1 : MvPolynomial.rename σ (evalY0 f.1) = MvPolynomial.rename τ01 (evalY0 f.1) := by
          have hstep := heven _ h1_sign
          have hcomp : MvPolynomial.rename τ01 (MvPolynomial.rename (τ01 * σ) (evalY0 f.1)) =
              MvPolynomial.rename σ (evalY0 f.1) := by
            rw [mvPoly_rename_comp_apply, ← mul_assoc, hτ_sq, one_mul]
          rw [← hcomp, hstep]
        rw [h1, heven _ h2_sign]
        congr 1; exact add_comm _ _
  let L1 : Fin (m + 1) → (InvPolySubalg k (m + 1) →ₗ[k] k) := fun r =>
    { toFun := fun f =>
        ((MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).symm
          ⟨symmProj (evalY0 f.1), hsymmProj_isSymm f⟩).coeff (Finsupp.single r 1)
      map_add' := fun f g => by
        have hsub : (⟨symmProj (evalY0 (f + g).1), hsymmProj_isSymm (f + g)⟩ :
            MvPolynomial.symmetricSubalgebra (Fin (m + 1)) k) =
            ⟨symmProj (evalY0 f.1), hsymmProj_isSymm f⟩ +
            ⟨symmProj (evalY0 g.1), hsymmProj_isSymm g⟩ := by
          apply Subtype.ext; simp [map_add]
        rw [hsub, map_add, MvPolynomial.coeff_add]
      map_smul' := fun c f => by
        have hsub : (⟨symmProj (evalY0 (c • f).1), hsymmProj_isSymm (c • f)⟩ :
            MvPolynomial.symmetricSubalgebra (Fin (m + 1)) k) =
            c • ⟨symmProj (evalY0 f.1), hsymmProj_isSymm f⟩ := by
          apply Subtype.ext; simp [map_smul]
        rw [hsub, map_smul, MvPolynomial.coeff_smul, RingHom.id_apply] }
  let D1 : Fin (m + 1) → PointDer (singOriginPoint k (m + 1)) := fun r =>
    derAtPointOfLinear φ0 (L1 r) (by
      change ((MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).symm
        ⟨symmProj (evalY0 1), hsymmProj_isSymm 1⟩).coeff (Finsupp.single r 1) = 0
      have h1 : (⟨symmProj (evalY0 1), hsymmProj_isSymm 1⟩ :
          MvPolynomial.symmetricSubalgebra (Fin (m + 1)) k) = 1 := by
        apply Subtype.ext
        by_cases h2 : (2 : k) = 0
        · simp [symmProj, dif_pos h2]
        · simp only [symmProj, dif_neg h2, map_one, LinearMap.smul_apply, LinearMap.add_apply,
            LinearMap.id_apply, AlgHom.toLinearMap_apply, OneMemClass.coe_one]
          rw [← two_smul k (1 : MvPolynomial (Fin (m + 1)) k), smul_smul, inv_mul_cancel₀ h2, one_smul]
      rw [h1, map_one, MvPolynomial.coeff_one]
      exact if_neg (Finsupp.single_ne_zero.mpr one_ne_zero).symm)
    (by
      intro a b ha hb
      rw [hφ0_coeff] at ha hb
      have ha0 : (evalY0 a.1).coeff 0 = 0 := (hevalY0_const a.1).trans ha
      have hb0 : (evalY0 b.1).coeff 0 = 0 := (hevalY0_const b.1).trans hb
      have heval_mul : evalY0 (a * b).1 = evalY0 a.1 * evalY0 b.1 := map_mul evalY0 a.1 b.1
      by_cases h2 : (2 : k) = 0
      · have hprod : (⟨symmProj (evalY0 (a * b).1), hsymmProj_isSymm (a * b)⟩ :
            MvPolynomial.symmetricSubalgebra (Fin (m + 1)) k) =
            ⟨symmProj (evalY0 a.1), hsymmProj_isSymm a⟩ *
            ⟨symmProj (evalY0 b.1), hsymmProj_isSymm b⟩ := by
          apply Subtype.ext; simp [symmProj, dif_pos h2]
        change ((MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).symm _).coeff _ = 0
        rw [hprod, map_mul, MvPolynomial.coeff_mul]
        have hconst_symm : ∀ (x : InvPolySubalg k (m + 1)),
            (evalY0 x.1).coeff 0 = 0 →
            ((MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).symm
              ⟨symmProj (evalY0 x.1), hsymmProj_isSymm x⟩).coeff 0 = 0 := by
          intro x hx0
          exact esymm_coeff_zero_of_min_deg _ 1 (fun d hd => by
            have hd0 : d = 0 := by
              ext i
              have hle : d i ≤ d.sum (fun _ e => e) := by
                rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => rfl)]
                exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
            rw [hd0, (MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).apply_symm_apply]
            simpa [symmProj, dif_pos h2] using hx0) 0 (by simp)
        refine Finset.sum_eq_zero fun uv huv => ?_
        have huv := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
        have hcases : uv.1 = 0 ∨ uv.2 = 0 := by
          have hr1 : uv.1 r + uv.2 r = 1 := by
            have := congr_arg (fun f : Fin (m + 1) →₀ ℕ => f r) huv
            simpa using this
          have hne : ∀ j ≠ r, uv.1 j = 0 ∧ uv.2 j = 0 := by
            intro j hj
            have := congr_arg (fun f : Fin (m + 1) →₀ ℕ => f j) huv
            simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hj] at this
            omega
          by_cases h0 : uv.1 r = 0
          · left; ext j; simp only [Finsupp.coe_zero, Pi.zero_apply]
            by_cases hj : j = r
            · subst hj; exact h0
            · exact (hne j hj).1
          · right; ext j; simp only [Finsupp.coe_zero, Pi.zero_apply]
            by_cases hj : j = r
            · subst hj; omega
            · exact (hne j hj).2
        rcases hcases with h0 | h0
        · rw [h0, hconst_symm a ha0, zero_mul]
        · rw [h0, hconst_symm b hb0, mul_zero]
      · have hm2 : 3 ≤ m + 1 := hcase.resolve_left h2
        have halt : ∀ x : InvPolySubalg k (m + 1), ∀ σ ∈ alternatingGroup (Fin (m + 1)),
            MvPolynomial.rename σ (evalY0 x.1) = evalY0 x.1 := by
          intro x σ hσ
          rw [hevalY0_comm]
          have hσ_mem : σ ∈ DeckGroup k (m + 1) := by classical simp [DeckGroup, h2, hσ]
          rw [x.2 σ hσ_mem]
        obtain ⟨aPos, aNeg, ha_dec⟩ := alt_decomp h2 hn (evalY0 a.1) (halt a)
        obtain ⟨bPos, bNeg, hb_dec⟩ := alt_decomp h2 hn (evalY0 b.1) (halt b)
        let Δ : MvPolynomial (Fin (m + 1)) k := vandermondePoly k (m + 1)
        have hsymm_apply : ∀ (pPos pNeg : MvPolynomial.symmetricSubalgebra (Fin (m + 1)) k),
            symmProj (pPos.1 + Δ * pNeg.1) = pPos.1 := by
          intro pPos pNeg
          simp only [symmProj, dif_neg h2, LinearMap.smul_apply, LinearMap.add_apply,
            LinearMap.id_apply, AlgHom.toLinearMap_apply, map_add, map_mul]
          set τ01 : Equiv.Perm (Fin (m + 1)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
          have hτ_odd : Equiv.Perm.sign τ01 = -1 := Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
          rw [pPos.2 τ01, pNeg.2 τ01, vandermondePoly_rename, hτ_odd]
          have hneg : ((-1 : ℤˣ) : ℤ) • Δ = -Δ := by simp
          rw [hneg, neg_mul, add_neg_cancel, smul_zero, add_zero, ← two_smul k pPos.1,
            smul_smul, inv_mul_cancel₀ h2, one_smul]
        have hab_eq : symmProj (evalY0 (a * b).1) =
            aPos.1 * bPos.1 + (Δ ^ 2) * (aNeg.1 * bNeg.1) := by
          rw [heval_mul, ha_dec, hb_dec]
          have hexp : (aPos.1 + Δ * aNeg.1) * (bPos.1 + Δ * bNeg.1) =
              (aPos.1 * bPos.1 + Δ ^ 2 * (aNeg.1 * bNeg.1)) + Δ * (aPos.1 * bNeg.1 + aNeg.1 * bPos.1) := by ring
          rw [hexp]
          have h1s : MvPolynomial.IsSymmetric (aPos.1 * bPos.1 + Δ ^ 2 * (aNeg.1 * bNeg.1)) := by
            intro σ; rw [map_add, map_mul, map_mul, map_mul, aPos.2 σ, bPos.2 σ, aNeg.2 σ, bNeg.2 σ,
              vandermondePoly_sq_isSymmetric k (m + 1) σ]
          have h2s : MvPolynomial.IsSymmetric (aPos.1 * bNeg.1 + aNeg.1 * bPos.1) := by
            intro σ; rw [map_add, map_mul, map_mul, aPos.2 σ, bPos.2 σ, aNeg.2 σ, bNeg.2 σ]
          exact hsymm_apply ⟨_, h1s⟩ ⟨_, h2s⟩
        let sΔ : MvPolynomial.symmetricSubalgebra (Fin (m + 1)) k :=
          ⟨Δ ^ 2 * (aNeg.1 * bNeg.1), fun σ => by
            rw [map_mul, map_mul, vandermondePoly_sq_isSymmetric k (m + 1) σ, aNeg.2 σ, bNeg.2 σ]⟩
        have hsub : (⟨symmProj (evalY0 (a * b).1), hsymmProj_isSymm (a * b)⟩ :
            MvPolynomial.symmetricSubalgebra (Fin (m + 1)) k) = aPos * bPos + sΔ := by
          apply Subtype.ext; exact hab_eq
        change ((MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).symm _).coeff _ = 0
        rw [hsub, map_add, map_mul, MvPolynomial.coeff_add]
        have hΔ0 : Δ.coeff 0 = 0 := by
          by_contra hne
          have hdeg := vandermondePoly_isHomogeneous k (m + 1) hne
          simp only [map_zero] at hdeg
          have hpos : 0 < ∑ i : Fin (m + 1), i.1 := by
            have h1le : (1 : ℕ) ≤ ∑ i : Fin (m + 1), i.1 :=
              Finset.single_le_sum (f := fun i : Fin (m + 1) => i.1) (fun _ _ => Nat.zero_le _)
                (Finset.mem_univ (⟨1, by omega⟩ : Fin (m + 1)))
            omega
          omega
        have haPos0 : aPos.1.coeff 0 = 0 := by
          have h0 := ha0
          rw [ha_dec, MvPolynomial.coeff_add, coeff_mul_eq_zero_of_isHomogeneous
            (vandermondePoly_isHomogeneous k (m + 1)) (by
              simp only [Finsupp.sum_zero_index]
              have h1le : (1 : ℕ) ≤ ∑ i : Fin (m + 1), i.1 :=
                Finset.single_le_sum (f := fun i : Fin (m + 1) => i.1) (fun _ _ => Nat.zero_le _)
                  (Finset.mem_univ (⟨1, by omega⟩ : Fin (m + 1)))
              omega), add_zero] at h0
          exact h0
        have hbPos0 : bPos.1.coeff 0 = 0 := by
          have h0 := hb0
          rw [hb_dec, MvPolynomial.coeff_add, coeff_mul_eq_zero_of_isHomogeneous
            (vandermondePoly_isHomogeneous k (m + 1)) (by
              simp only [Finsupp.sum_zero_index]
              have h1le : (1 : ℕ) ≤ ∑ i : Fin (m + 1), i.1 :=
                Finset.single_le_sum (f := fun i : Fin (m + 1) => i.1) (fun _ _ => Nat.zero_le _)
                  (Finset.mem_univ (⟨1, by omega⟩ : Fin (m + 1)))
              omega), add_zero] at h0
          exact h0
        have hconst0 : ∀ p : MvPolynomial.symmetricSubalgebra (Fin (m + 1)) k, p.1.coeff 0 = 0 →
            ((MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).symm p).coeff 0 = 0 := by
          intro p hp0
          exact esymm_coeff_zero_of_min_deg _ 1 (fun d hd => by
            have hd0 : d = 0 := by
              ext i
              have hle : d i ≤ d.sum (fun _ e => e) := by
                rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => rfl)]
                exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
            rw [hd0, (MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).apply_symm_apply]
            exact hp0) 0 (by simp)
        have hterm1 : (((MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).symm aPos) *
            ((MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).symm bPos)).coeff
            (Finsupp.single r 1) = 0 := by
          rw [MvPolynomial.coeff_mul]
          refine Finset.sum_eq_zero fun uv huv => ?_
          have huv := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
          have hcases : uv.1 = 0 ∨ uv.2 = 0 := by
            have hr1 : uv.1 r + uv.2 r = 1 := by
              have := congr_arg (fun f : Fin (m + 1) →₀ ℕ => f r) huv; simpa using this
            have hne : ∀ j ≠ r, uv.1 j = 0 ∧ uv.2 j = 0 := by
              intro j hj
              have := congr_arg (fun f : Fin (m + 1) →₀ ℕ => f j) huv
              simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hj] at this; omega
            by_cases h0 : uv.1 r = 0
            · left; ext j; simp only [Finsupp.coe_zero, Pi.zero_apply]
              by_cases hj : j = r
              · subst hj; exact h0
              · exact (hne j hj).1
            · right; ext j; simp only [Finsupp.coe_zero, Pi.zero_apply]
              by_cases hj : j = r
              · subst hj; omega
              · exact (hne j hj).2
          rcases hcases with h0 | h0
          · rw [h0, hconst0 aPos haPos0, zero_mul]
          · rw [h0, hconst0 bPos hbPos0, mul_zero]
        have hdeg_gt : m + 1 < 2 * (∑ i : Fin (m + 1), i.1) := by
          have hsum_id : 2 * (∑ i : Fin (m + 1), i.1) = (m + 1) * m := by
            have hfin : ∀ N : ℕ, 2 * (∑ i : Fin N, i.1) = N * (N - 1) := by
              intro N; induction N with
              | zero => simp
              | succ N ih =>
                rw [Fin.sum_univ_castSucc, mul_add]
                simp only [Fin.val_castSucc, Fin.val_last]
                rw [ih]
                cases N <;> simp <;> ring
            simpa using hfin (m + 1)
          rw [hsum_id]
          nlinarith
        have hterm2 : ((MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).symm sΔ).coeff
            (Finsupp.single r 1) = 0 := by
          refine esymm_coeff_zero_of_min_deg _ (2 * ∑ i : Fin (m + 1), i.1) (fun d hd => ?_)
            (Finsupp.single r 1) (by
              rw [Finset.sum_eq_single r]
              · simp; omega
              · intro j _ hjr; simp [Finsupp.single_eq_of_ne hjr]
              · intro h; exact absurd (Finset.mem_univ r) h)
          rw [(MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).apply_symm_apply]
          have hΔ2_hom : (Δ ^ 2).IsHomogeneous (2 * ∑ i : Fin (m + 1), i.1) := by
            simpa [mul_comm] using (vandermondePoly_isHomogeneous k (m + 1)).pow 2
          exact coeff_mul_eq_zero_of_isHomogeneous hΔ2_hom hd
        rw [hterm1, hterm2, add_zero])
  refine ⟨D1, ?_, ?_, ?_⟩
  · intro r s
    change ((MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).symm
      ⟨symmProj (evalY0 (singEPoly k (m + 1) s).1), hsymmProj_isSymm (singEPoly k (m + 1) s)⟩).coeff (Finsupp.single r 1) = _
    have hev : evalY0 (singEPoly k (m + 1) s).1 = MvPolynomial.esymm (Fin (m + 1)) k (s.1 + 1) :=
      hevalY0_xEmbed _
    have hsp : symmProj (evalY0 (singEPoly k (m + 1) s).1) = MvPolynomial.esymm (Fin (m + 1)) k (s.1 + 1) := by
      rw [hev]
      by_cases h2 : (2 : k) = 0
      · simp [symmProj, dif_pos h2]
      · simp only [symmProj, dif_neg h2, LinearMap.smul_apply, LinearMap.add_apply,
          LinearMap.id_apply, AlgHom.toLinearMap_apply]
        rw [MvPolynomial.esymm_isSymmetric (Fin (m + 1)) k (s.1 + 1) _,
          ← two_smul k, smul_smul, inv_mul_cancel₀ h2, one_smul]
    have hpre : (MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).symm
        ⟨symmProj (evalY0 (singEPoly k (m + 1) s).1), hsymmProj_isSymm (singEPoly k (m + 1) s)⟩ = MvPolynomial.X s := by
      apply (MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).injective
      rw [(MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).apply_symm_apply]
      apply Subtype.ext
      change symmProj (evalY0 (singEPoly k (m + 1) s).1) =
        (MvPolynomial.symmetricSubalgebra (Fin (m + 1)) k).val
          (MvPolynomial.esymmAlgHom (Fin (m + 1)) k (m + 1) (MvPolynomial.X s))
      rw [hsp, MvPolynomial.esymmAlgHom, MvPolynomial.aeval_X]; rfl
    rw [hpre, MvPolynomial.coeff_X]
    by_cases hrs : r = s
    · subst hrs; simp
    · have hne : Finsupp.single s 1 ≠ Finsupp.single r 1 := by
        intro h; have := congr_arg (fun f => f s) h
        simp [Finsupp.single_eq_of_ne (Ne.symm hrs)] at this
      simp [hrs, hne]
  · intro r s
    change ((MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).symm
      ⟨symmProj (evalY0 (singSPoly k (m + 1) s).1), hsymmProj_isSymm (singSPoly k (m + 1) s)⟩).coeff (Finsupp.single r 1) = 0
    have hev : evalY0 (singSPoly k (m + 1) s).1 = 0 := by
      simp [singSPoly, evalY0, singEvalY0, map_sum, map_mul]
    have hsub : (⟨symmProj (evalY0 (singSPoly k (m + 1) s).1), hsymmProj_isSymm (singSPoly k (m + 1) s)⟩ :
        MvPolynomial.symmetricSubalgebra (Fin (m + 1)) k) = 0 := by
      apply Subtype.ext; simp [hev]
    rw [hsub, map_zero, MvPolynomial.coeff_zero]
  · intro r
    change ((MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).symm
      ⟨symmProj (evalY0 (singE2Y k (m + 1)).1), hsymmProj_isSymm (singE2Y k (m + 1))⟩).coeff (Finsupp.single r 1) = 0
    have hev : evalY0 (singE2Y k (m + 1)).1 = 0 := by
      simp only [singE2Y, singYEmbed, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.rename_X,
        evalY0, singEvalY0, MvPolynomial.aeval_X]
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [Finset.mem_powersetCard] at ht
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
      exact Finset.prod_eq_zero hi (by simp)
    have hsub : (⟨symmProj (evalY0 (singE2Y k (m + 1)).1), hsymmProj_isSymm (singE2Y k (m + 1))⟩ :
        MvPolynomial.symmetricSubalgebra (Fin (m + 1)) k) = 0 := by
      apply Subtype.ext; simp [hev]
    rw [hsub, map_zero, MvPolynomial.coeff_zero]

private def singFinOpt (m : ℕ) : Fin (m + 1) ≃ Option (Fin m) where
  toFun := Fin.cases none some
  invFun := Option.elim' 0 Fin.succ
  left_inv i := by refine Fin.cases ?_ ?_ i <;> simp
  right_inv o := by cases o <;> simp

private def singESplit (k : Type) [Field k] (m : ℕ) :
    MvPolynomial (Fin (m + 1)) k ≃ₐ[k] MvPolynomial (Fin m) (Polynomial k) :=
  (MvPolynomial.renameEquiv k (singFinOpt m)).trans (MvPolynomial.optionEquivRight k (Fin m))

private lemma singESplit_X0 (k : Type) [Field k] (m : ℕ) :
    singESplit k m (MvPolynomial.X 0) = MvPolynomial.C Polynomial.X := by
  simp [singESplit, singFinOpt, MvPolynomial.renameEquiv_apply]

private lemma singESplit_Xsucc (k : Type) [Field k] (m : ℕ) (j : Fin m) :
    singESplit k m (MvPolynomial.X j.succ) = MvPolynomial.X j := by
  simp [singESplit, singFinOpt, MvPolynomial.renameEquiv_apply]

private def singLiftTailPerm (m : ℕ) : Equiv.Perm (Fin m) →* Equiv.Perm (Fin (m + 1)) where
  toFun τ := (singFinOpt m).trans ((Equiv.optionCongr τ).trans (singFinOpt m).symm)
  map_one' := by ext i; refine Fin.cases ?_ ?_ i <;> simp [singFinOpt]
  map_mul' _ _ := by ext i; refine Fin.cases ?_ ?_ i <;> simp [singFinOpt]

private lemma singLiftTailPerm_0 (m : ℕ) (τ : Equiv.Perm (Fin m)) :
    singLiftTailPerm m τ 0 = 0 := by simp [singLiftTailPerm, singFinOpt]

private lemma singLiftTailPerm_succ (m : ℕ) (τ : Equiv.Perm (Fin m)) (j : Fin m) :
    singLiftTailPerm m τ j.succ = (τ j).succ := by simp [singLiftTailPerm, singFinOpt]

private lemma singESplit_rename (k : Type) [Field k] (m : ℕ) (τ : Equiv.Perm (Fin m))
    (p : MvPolynomial (Fin (m + 1)) k) :
    MvPolynomial.rename τ (singESplit k m p) = singESplit k m (MvPolynomial.rename (singLiftTailPerm m τ) p) := by
  have hcomp : ((MvPolynomial.rename τ).restrictScalars k).comp (singESplit k m).toAlgHom =
      (singESplit k m).toAlgHom.comp (MvPolynomial.rename (singLiftTailPerm m τ)) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ ?_ i
    · simp [singESplit_X0, singLiftTailPerm_0]
    · intro j; simp [singESplit_Xsucc, singLiftTailPerm_succ]
  exact AlgHom.congr_fun hcomp p

private def singPhiPoly (k : Type) [Field k] (m : ℕ) :
    MvPolynomial (Fin m) (Polynomial k) →ₐ[Polynomial k] Polynomial k :=
  MvPolynomial.aeval fun j : Fin m => (-Polynomial.X) ^ (j.1 + 1)

private lemma sing_phiPoly_coeff_zero_of_min_deg (k : Type) [Field k] (m : ℕ)
    (q : MvPolynomial (Fin m) (Polynomial k))
    (hD : ∀ d : Fin (m + 1) →₀ ℕ, d.sum (fun _ e => e) < m + 1 →
      ((singESplit k m).symm (MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m) q).1).coeff d = 0)
    (r : Fin (m + 1)) : (singPhiPoly k m q).coeff r.1 = 0 := by
  let eSplit := singESplit k m
  let Φpoly := singPhiPoly k m
  have heSplit_X0 : eSplit (MvPolynomial.X 0) = MvPolynomial.C Polynomial.X := singESplit_X0 k m
  have heSplit_Xsucc : ∀ j : Fin m, eSplit (MvPolynomial.X j.succ) = MvPolynomial.X j := singESplit_Xsucc k m
  let q_lt : MvPolynomial (Fin m) (Polynomial k) :=
    ∑ α ∈ q.support,
      MvPolynomial.monomial α
        (∑ d ∈ (q.coeff α).support.filter (fun d => d + ∑ j : Fin m, (j.1 + 1) * α j < m + 1),
          Polynomial.monomial d ((q.coeff α).coeff d))
  let q_ge : MvPolynomial (Fin m) (Polynomial k) :=
    ∑ α ∈ q.support,
      MvPolynomial.monomial α
        (∑ d ∈ (q.coeff α).support.filter (fun d => ¬ (d + ∑ j : Fin m, (j.1 + 1) * α j < m + 1)),
          Polynomial.monomial d ((q.coeff α).coeff d))
  have hq_split : q = q_lt + q_ge := by
    conv_lhs => rw [MvPolynomial.as_sum q]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_add]
    congr 1
    conv_lhs => rw [(q.coeff α).as_sum_support]
    exact (Finset.sum_filter_add_sum_filter_not (q.coeff α).support _ _).symm
  have hterm_hom : ∀ (α : Fin m →₀ ℕ) (d : ℕ) (c : k),
      (eSplit.symm (MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)
        (MvPolynomial.monomial α (Polynomial.monomial d c))).1).IsHomogeneous
        (d + ∑ j : Fin m, (j.1 + 1) * α j) := by
    intro α d c
    have h1 : (MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)
        (MvPolynomial.monomial α (Polynomial.monomial d c))).1 =
        MvPolynomial.C (Polynomial.monomial d c) *
          ∏ j : Fin m, (MvPolynomial.esymm (Fin m) (Polynomial k) (j.1 + 1)) ^ (α j) := by
      change (MvPolynomial.symmetricSubalgebra (Fin m) (Polynomial k)).val
        (MvPolynomial.esymmAlgHom (Fin m) (Polynomial k) m
          (MvPolynomial.monomial α (Polynomial.monomial d c))) = _
      rw [MvPolynomial.esymmAlgHom, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd]
      simp only [MvPolynomial.algebraMap_eq, map_pow, MvPolynomial.aeval_X]
      congr 1
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      rfl
    have hC_symm : eSplit.symm (MvPolynomial.C (Polynomial.monomial d c)) =
        MvPolynomial.C c * (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) k) ^ d := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hCc : eSplit.symm (MvPolynomial.C (Polynomial.C c)) = MvPolynomial.C c := by
        apply eSplit.injective
        rw [eSplit.apply_symm_apply]
        simp [eSplit, singESplit]
      have hCX : eSplit.symm (MvPolynomial.C Polynomial.X) = MvPolynomial.X 0 := by
        apply eSplit.injective
        rw [eSplit.apply_symm_apply, heSplit_X0]
      rw [map_mul, map_pow, hCc, hCX]
    have hes_symm : ∀ j : Fin m,
        eSplit.symm (MvPolynomial.esymm (Fin m) (Polynomial k) (j.1 + 1)) =
          MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) k (j.1 + 1)) := by
      intro j
      apply eSplit.injective
      rw [eSplit.apply_symm_apply]
      simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.rename_X, heSplit_Xsucc]
    rw [h1, map_mul, map_prod, hC_symm]
    simp_rw [map_pow, hes_symm]
    have h0 : (MvPolynomial.C c * (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) k) ^ d).IsHomogeneous d := by
      simpa using (MvPolynomial.isHomogeneous_C _ c).mul ((MvPolynomial.isHomogeneous_X k (0 : Fin (m + 1))).pow d)
    have hP : (∏ j : Fin m, (MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) k (j.1 + 1))) ^ (α j)).IsHomogeneous
        (∑ j : Fin m, (j.1 + 1) * α j) := by
      have hsub : ∀ S : Finset (Fin m),
          (∏ j ∈ S, (MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) k (j.1 + 1))) ^ (α j)).IsHomogeneous
            (∑ j ∈ S, (j.1 + 1) * α j) := by
        intro S; induction S using Finset.induction_on with
        | empty => simp [MvPolynomial.isHomogeneous_one]
        | @insert j S hj ih =>
          rw [Finset.prod_insert hj, Finset.sum_insert hj]
          have hren : (MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin m) k (j.1 + 1))).IsHomogeneous (j.1 + 1) :=
            (esymm_isHomogeneous_fin m (j.1 + 1)).rename_isHomogeneous
          exact (hren.pow (α j)).mul ih
      exact hsub Finset.univ
    exact h0.mul hP
  have hq_lt_zero : q_lt = 0 := by
    apply (MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).injective
    apply Subtype.ext
    apply eSplit.symm.injective
    rw [map_zero, ZeroMemClass.coe_zero, map_zero]
    ext μ
    rw [MvPolynomial.coeff_zero]
    by_cases hμ : μ.sum (fun _ e => e) < m + 1
    · have hge_μ : (eSplit.symm (MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m) q_ge).1).coeff μ = 0 := by
        have hexp : eSplit.symm (MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m) q_ge).1 =
            ∑ α ∈ q.support,
              ∑ d ∈ (q.coeff α).support.filter (fun d => ¬ (d + ∑ j : Fin m, (j.1 + 1) * α j < m + 1)),
                eSplit.symm (MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)
                  (MvPolynomial.monomial α (Polynomial.monomial d ((q.coeff α).coeff d)))).1 := by
          simp only [q_ge, map_sum, AddSubmonoidClass.coe_finsetSum]
        rw [hexp, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun α _ => ?_
        rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun d hd => ?_
        rw [Finset.mem_filter] at hd
        by_contra hne
        have hdeg := hterm_hom α d ((q.coeff α).coeff d) hne
        have hwμ : Finsupp.weight (1 : Fin (m + 1) → ℕ) μ = μ.sum (fun _ e => e) := by
          simp [Finsupp.weight_apply]
        omega
      have htot := hD μ hμ
      rw [hq_split, map_add, Subalgebra.coe_add, map_add, MvPolynomial.coeff_add, hge_μ, add_zero] at htot
      exact htot
    · have hexp : eSplit.symm (MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m) q_lt).1 =
          ∑ α ∈ q.support,
            ∑ d ∈ (q.coeff α).support.filter (fun d => d + ∑ j : Fin m, (j.1 + 1) * α j < m + 1),
              eSplit.symm (MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)
                (MvPolynomial.monomial α (Polynomial.monomial d ((q.coeff α).coeff d)))).1 := by
        simp only [q_lt, map_sum, AddSubmonoidClass.coe_finsetSum]
      rw [hexp, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [Finset.mem_filter] at hd
      by_contra hne
      have hdeg := hterm_hom α d ((q.coeff α).coeff d) hne
      have hwμ : Finsupp.weight (1 : Fin (m + 1) → ℕ) μ = μ.sum (fun _ e => e) := by
        simp [Finsupp.weight_apply]
      omega
  rw [hq_split, hq_lt_zero, zero_add]
  have hexp : Φpoly q_ge =
      ∑ α ∈ q.support,
        ∑ d ∈ (q.coeff α).support.filter (fun d => ¬ (d + ∑ j : Fin m, (j.1 + 1) * α j < m + 1)),
          Φpoly (MvPolynomial.monomial α (Polynomial.monomial d ((q.coeff α).coeff d))) := by
    simp only [q_ge, map_sum]
  change (Φpoly q_ge).coeff r.1 = 0
  rw [hexp, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [Finset.mem_filter] at hd
  have hmono : Φpoly (MvPolynomial.monomial α (Polynomial.monomial d ((q.coeff α).coeff d))) =
      Polynomial.monomial d ((q.coeff α).coeff d) *
        ∏ j : Fin m, ((-Polynomial.X : Polynomial k) ^ (j.1 + 1)) ^ (α j) := by
    simp only [Φpoly, singPhiPoly]
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, map_pow, MvPolynomial.aeval_X]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  rw [hmono]
  have hprod_X : ∏ j : Fin m, ((-Polynomial.X : Polynomial k) ^ (j.1 + 1)) ^ (α j) =
      Polynomial.C (∏ j : Fin m, ((-1 : k) ^ (j.1 + 1)) ^ (α j)) *
        Polynomial.X ^ (∑ j : Fin m, (j.1 + 1) * α j) := by
    have hterm : ∀ j : Fin m,
        ((-Polynomial.X : Polynomial k) ^ (j.1 + 1)) ^ (α j) =
        Polynomial.C (((-1 : k) ^ (j.1 + 1)) ^ (α j)) * Polynomial.X ^ ((j.1 + 1) * α j) := by
      intro j
      rw [show (-Polynomial.X : Polynomial k) = Polynomial.C (-1 : k) * Polynomial.X by simp]
      rw [mul_pow, mul_pow, ← map_pow, ← map_pow, ← pow_mul, ← pow_mul]
    simp_rw [hterm, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [hprod_X, ← Polynomial.C_mul_X_pow_eq_monomial]
  have hmul : Polynomial.C ((q.coeff α).coeff d) * Polynomial.X ^ d *
      (Polynomial.C (∏ j : Fin m, ((-1 : k) ^ (j.1 + 1)) ^ (α j)) *
        Polynomial.X ^ (∑ j : Fin m, (j.1 + 1) * α j)) =
      Polynomial.C ((q.coeff α).coeff d * ∏ j : Fin m, ((-1 : k) ^ (j.1 + 1)) ^ (α j)) *
        Polynomial.X ^ (d + ∑ j : Fin m, (j.1 + 1) * α j) := by
    rw [map_mul, pow_add]; ring
  rw [hmul, Polynomial.coeff_C_mul_X_pow]
  exact if_neg (by omega)

private lemma sing_phiPoly_symm_dvd (k : Type) [Field k] (m : ℕ) (hm : 1 ≤ m)
    (p : MvPolynomial.symmetricSubalgebra (Fin (m + 1)) k) (hp0 : p.1.coeff 0 = 0) :
    ∃ q : Polynomial k,
      singPhiPoly k m ((MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).symm
        ⟨singESplit k m p.1, fun τ => by rw [singESplit_rename, p.2 (singLiftTailPerm m τ)]⟩) =
      Polynomial.X ^ (m + 1) * q := by
  let eSplit := singESplit k m
  let Φpoly := singPhiPoly k m
  let liftTailPerm := singLiftTailPerm m
  have heSplit_X0 : eSplit (MvPolynomial.X 0) = MvPolynomial.C Polynomial.X := singESplit_X0 k m
  have heSplit_Xsucc : ∀ j : Fin m, eSplit (MvPolynomial.X j.succ) = MvPolynomial.X j := singESplit_Xsucc k m
  have heSplit_rename : ∀ (τ : Equiv.Perm (Fin m)) (p : MvPolynomial (Fin (m + 1)) k),
      MvPolynomial.rename τ (eSplit p) =
      eSplit (MvPolynomial.rename (liftTailPerm τ) p) := singESplit_rename k m
  have hesymm_eSplit : ∀ j : Fin (m + 1),
      ∃ p : Polynomial k,
        Φpoly ((MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).symm
          ⟨eSplit (MvPolynomial.esymm (Fin (m + 1)) k (j.1 + 1)), fun τ => by
            rw [heSplit_rename, MvPolynomial.esymm_isSymmetric]⟩) =
        Polynomial.X ^ (m + 1) * p := by
    intro j
    have hsplit_es : eSplit (MvPolynomial.esymm (Fin (m + 1)) k (j.1 + 1)) =
        MvPolynomial.esymm (Fin m) (Polynomial k) (j.1 + 1) +
        MvPolynomial.C Polynomial.X * MvPolynomial.esymm (Fin m) (Polynomial k) j.1 := by
      simp only [MvPolynomial.esymm, map_sum, map_prod]
      have hpart := Finset.sum_filter_add_sum_filter_not
        ((Finset.univ : Finset (Fin (m + 1))).powersetCard (j.1 + 1)) (fun s => (0 : Fin (m + 1)) ∉ s)
        (fun s => ∏ i ∈ s, eSplit (MvPolynomial.X i))
      have himg_not0 : ∀ s : Finset (Fin (m + 1)), (0 : Fin (m + 1)) ∉ s →
          (s.preimage Fin.succ (Fin.succ_injective m).injOn).image Fin.succ = s := by
        intro s h0
        ext i; simp only [Finset.mem_image, Finset.mem_preimage]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · refine Fin.cases (fun hi => absurd hi h0) (fun a hi => ⟨a, hi, rfl⟩) i
      have himg_mem0 : ∀ s : Finset (Fin (m + 1)), (0 : Fin (m + 1)) ∈ s →
          insert (0 : Fin (m + 1)) ((s.preimage Fin.succ (Fin.succ_injective m).injOn).image Fin.succ) = s := by
        intro s h0
        ext i; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_preimage]
        constructor
        · rintro (rfl | ⟨a, ha, rfl⟩)
          · exact h0
          · exact ha
        · refine Fin.cases (fun _ => Or.inl rfl) (fun a hi => Or.inr ⟨a, hi, rfl⟩) i
      rw [← hpart]
      congr 1
      · refine Finset.sum_bij (fun s hs => s.preimage Fin.succ (Fin.succ_injective m).injOn) ?_ ?_ ?_ ?_
        · intro s hs
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          have hcard := congr_arg Finset.card (himg_not0 s hs.2)
          rw [Finset.card_image_of_injective _ (Fin.succ_injective m), hs.1.2] at hcard
          exact hcard
        · intro s₁ hs₁ s₂ hs₂ heq
          rw [Finset.mem_filter] at hs₁ hs₂
          ext i
          refine Fin.cases (by simp [hs₁.2, hs₂.2]) (fun a => ?_) i
          have := Finset.ext_iff.mp heq a
          simpa using this
        · intro t ht
          rw [Finset.mem_powersetCard] at ht
          refine ⟨t.image Fin.succ, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
            · rw [Finset.card_image_of_injective _ (Fin.succ_injective m), ht.2]
            · simp
          · ext a; simp
        · intro s hs
          rw [Finset.mem_filter] at hs
          conv_lhs => rw [← himg_not0 s hs.2]
          rw [Finset.prod_image (fun a _ b _ h => Fin.succ_injective m h)]
          refine Finset.prod_congr rfl fun a _ => heSplit_Xsucc a
      · rw [Finset.mul_sum]
        refine Finset.sum_bij (fun s hs => s.preimage Fin.succ (Fin.succ_injective m).injOn) ?_ ?_ ?_ ?_
        · intro s hs
          rw [Finset.mem_filter, not_not, Finset.mem_powersetCard] at hs
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          have h0not : (0 : Fin (m + 1)) ∉ (s.preimage Fin.succ (Fin.succ_injective m).injOn).image Fin.succ := by
            simp
          have hcard := congr_arg Finset.card (himg_mem0 s hs.2)
          rw [Finset.card_insert_of_notMem h0not, Finset.card_image_of_injective _ (Fin.succ_injective m), hs.1.2] at hcard
          omega
        · intro s₁ hs₁ s₂ hs₂ heq
          rw [Finset.mem_filter, not_not] at hs₁ hs₂
          ext i
          refine Fin.cases (by simp [hs₁.2, hs₂.2]) (fun a => ?_) i
          have := Finset.ext_iff.mp heq a
          simpa using this
        · intro t ht
          rw [Finset.mem_powersetCard] at ht
          refine ⟨insert 0 (t.image Fin.succ), ?_, ?_⟩
          · rw [Finset.mem_filter, not_not, Finset.mem_powersetCard]
            refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
            rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (Fin.succ_injective m), ht.2]
          · ext a; simp
        · intro s hs
          rw [Finset.mem_filter, not_not] at hs
          conv_lhs => rw [← himg_mem0 s hs.2]
          rw [Finset.prod_insert (by simp), heSplit_X0,
            Finset.prod_image (fun a _ b _ h => Fin.succ_injective m h)]
          congr 1
          refine Finset.prod_congr rfl fun a _ => heSplit_Xsucc a
    have hsymm_X : ∀ r : Fin m,
        (MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).symm
          ⟨MvPolynomial.esymm (Fin m) (Polynomial k) (r.1 + 1),
            MvPolynomial.esymm_isSymmetric _ _ _⟩ = MvPolynomial.X r := by
      intro r
      apply (MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).injective
      rw [(MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).apply_symm_apply]
      apply Subtype.ext
      change _ = (MvPolynomial.symmetricSubalgebra (Fin m) (Polynomial k)).val
        (MvPolynomial.esymmAlgHom (Fin m) (Polynomial k) m (MvPolynomial.X r))
      rw [MvPolynomial.esymmAlgHom, MvPolynomial.aeval_X]
      rfl
    by_cases hj0 : j.1 = 0
    · refine ⟨0, ?_⟩
      rw [mul_zero]
      have hsub : (⟨eSplit (MvPolynomial.esymm (Fin (m + 1)) k (j.1 + 1)), fun τ => by
            rw [heSplit_rename, MvPolynomial.esymm_isSymmetric]⟩ :
          MvPolynomial.symmetricSubalgebra (Fin m) (Polynomial k)) =
          ⟨MvPolynomial.esymm (Fin m) (Polynomial k) 1, MvPolynomial.esymm_isSymmetric _ _ _⟩ +
          algebraMap (Polynomial k) _ Polynomial.X := by
        apply Subtype.ext
        change eSplit (MvPolynomial.esymm (Fin (m + 1)) k (j.1 + 1)) = _
        rw [hsplit_es, hj0, MvPolynomial.esymm_zero, mul_one]
        rfl
      rw [hsub, map_add, hsymm_X ⟨0, by omega⟩, AlgEquiv.commutes, map_add, AlgHom.commutes]
      simp [Φpoly, singPhiPoly]
    · by_cases hjm : j.1 < m
      · refine ⟨0, ?_⟩
        rw [mul_zero]
        have hsub : (⟨eSplit (MvPolynomial.esymm (Fin (m + 1)) k (j.1 + 1)), fun τ => by
              rw [heSplit_rename, MvPolynomial.esymm_isSymmetric]⟩ :
            MvPolynomial.symmetricSubalgebra (Fin m) (Polynomial k)) =
            ⟨MvPolynomial.esymm (Fin m) (Polynomial k) (j.1 + 1), MvPolynomial.esymm_isSymmetric _ _ _⟩ +
            algebraMap (Polynomial k) _ Polynomial.X *
              ⟨MvPolynomial.esymm (Fin m) (Polynomial k) ((j.1 - 1) + 1), MvPolynomial.esymm_isSymmetric _ _ _⟩ := by
          apply Subtype.ext
          change eSplit (MvPolynomial.esymm (Fin (m + 1)) k (j.1 + 1)) = _
          rw [hsplit_es, Nat.sub_add_cancel (by omega : 1 ≤ j.1)]
          rfl
        rw [hsub, map_add, map_mul, hsymm_X ⟨j.1, hjm⟩, hsymm_X ⟨j.1 - 1, by omega⟩,
          AlgEquiv.commutes, map_add, map_mul, AlgHom.commutes]
        simp only [Φpoly, singPhiPoly, MvPolynomial.aeval_X, Algebra.algebraMap_self,
          RingHom.id_apply, Nat.sub_add_cancel (by omega : 1 ≤ j.1)]
        rw [pow_succ']
        ring
      · have hj_eq : j.1 = m := by omega
        refine ⟨Polynomial.C ((-1 : k) ^ m), ?_⟩
        have hes_zero : MvPolynomial.esymm (Fin m) (Polynomial k) (m + 1) = 0 := by
          rw [MvPolynomial.esymm]
          have hempty : ((Finset.univ : Finset (Fin m)).powersetCard (m + 1)) = ∅ := by
            rw [Finset.powersetCard_eq_empty]
            simp
          rw [hempty, Finset.sum_empty]
        have hsub : (⟨eSplit (MvPolynomial.esymm (Fin (m + 1)) k (j.1 + 1)), fun τ => by
              rw [heSplit_rename, MvPolynomial.esymm_isSymmetric]⟩ :
            MvPolynomial.symmetricSubalgebra (Fin m) (Polynomial k)) =
            algebraMap (Polynomial k) _ Polynomial.X *
              ⟨MvPolynomial.esymm (Fin m) (Polynomial k) ((m - 1) + 1), MvPolynomial.esymm_isSymmetric _ _ _⟩ := by
          apply Subtype.ext
          change eSplit (MvPolynomial.esymm (Fin (m + 1)) k (j.1 + 1)) = _
          rw [hsplit_es, hj_eq, hes_zero, zero_add, Nat.sub_add_cancel (by omega : 1 ≤ m)]
          rfl
        rw [hsub, map_mul, hsymm_X ⟨m - 1, by omega⟩, AlgEquiv.commutes, map_mul, AlgHom.commutes]
        simp only [Φpoly, singPhiPoly, MvPolynomial.aeval_X, Algebra.algebraMap_self,
          RingHom.id_apply, Nat.sub_add_cancel (by omega : 1 ≤ m)]
        rw [show (-Polynomial.X : Polynomial k) = Polynomial.C (-1 : k) * Polynomial.X by simp]
        rw [mul_pow, ← map_pow, pow_succ']
        ring
  let Q := (MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).symm p
  have hQ0 : Q.coeff 0 = 0 := by
    refine esymm_coeff_zero_of_min_deg Q 1 (fun d hd => ?_) 0 (by simp)
    have hd0 : d = 0 := by
      ext i
      have hle : d i ≤ d.sum (fun _ e => e) := by
        rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => rfl)]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
    rw [hd0, (MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).apply_symm_apply]
    exact hp0
  let evalTail : MvPolynomial (Fin (m + 1)) k →ₐ[k] Polynomial k :=
    (Φpoly.restrictScalars k).comp
      (((MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).symm.toAlgHom.restrictScalars k).comp
        { toFun := fun g => ⟨eSplit g.1, fun τ => by rw [heSplit_rename, g.2]⟩
          map_one' := by ext1; exact map_one _
          map_mul' := fun _ _ => by ext1; exact map_mul _ _ _
          map_zero' := by ext1; exact map_zero _
          map_add' := fun _ _ => by ext1; exact map_add _ _ _
          commutes' := fun c => by ext1; exact AlgEquiv.commutes eSplit c } |>.comp
        (MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).toAlgHom)
  have hevalTail : ∀ q : MvPolynomial (Fin (m + 1)) k,
      evalTail q = Φpoly ((MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).symm
        ⟨eSplit ((MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1)) q).1),
          fun τ => by rw [heSplit_rename, (MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1)) q).2]⟩) :=
    fun _ => rfl
  have hgoal : evalTail Q = Φpoly ((MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).symm
      ⟨eSplit p.1, fun τ => by rw [heSplit_rename, p.2 (liftTailPerm τ)]⟩) := by
    rw [hevalTail Q]
    exact congr_arg (fun x => Φpoly ((MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).symm x))
      (Subtype.ext (congr_arg (fun g : MvPolynomial.symmetricSubalgebra (Fin (m + 1)) k => eSplit g.1)
        ((MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1))).apply_symm_apply p)))
  rw [← hgoal]
  have hX_dvd : ∀ j : Fin (m + 1), Polynomial.X ^ (m + 1) ∣ evalTail (MvPolynomial.X j) := by
    intro j
    obtain ⟨q_j, hq_j⟩ := hesymm_eSplit j
    refine ⟨q_j, ?_⟩
    rw [hevalTail, ← hq_j]
    have hX_es : (MvPolynomial.esymmAlgEquiv (Fin (m + 1)) k (Fintype.card_fin (m + 1)) (MvPolynomial.X j)).1 =
        MvPolynomial.esymm (Fin (m + 1)) k (j.1 + 1) := by
      change (MvPolynomial.symmetricSubalgebra (Fin (m + 1)) k).val
        (MvPolynomial.esymmAlgHom (Fin (m + 1)) k (m + 1) (MvPolynomial.X j)) = _
      rw [MvPolynomial.esymmAlgHom, MvPolynomial.aeval_X]; rfl
    exact congr_arg (fun x => Φpoly ((MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).symm x))
      (Subtype.ext (congr_arg eSplit hX_es))
  show Polynomial.X ^ (m + 1) ∣ evalTail Q
  rw [show evalTail Q = evalTail (∑ α ∈ Q.support, MvPolynomial.monomial α (Q.coeff α)) by
      rw [← MvPolynomial.as_sum Q], map_sum]
  refine Finset.dvd_sum fun α hα => ?_
  have hα_ne : α ≠ 0 := by
    intro h0; subst h0; exact MvPolynomial.mem_support_iff.mp hα hQ0
  obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), 0 < α j := by
    by_contra hall; push Not at hall
    exact hα_ne (Finsupp.ext fun j => Nat.eq_zero_of_le_zero (hall j))
  rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
  refine dvd_mul_of_dvd_right ?_ _
  have hmem_supp : j ∈ α.support := Finsupp.mem_support_iff.mpr (by omega)
  rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hmem_supp]
  refine dvd_mul_of_dvd_left ?_ _
  rw [map_pow]
  exact dvd_pow (hX_dvd j) (by omega)

private lemma singLiftTailPerm_sign (m : ℕ) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (singLiftTailPerm m τ) = Equiv.Perm.sign τ := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one => simp [singLiftTailPerm]
  | swap_mul f a b hab ih =>
    rw [map_mul, map_mul, map_mul, ih]
    congr 1
    have hsw : singLiftTailPerm m (Equiv.swap a b) = Equiv.swap a.succ b.succ := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [singLiftTailPerm_0, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm]
      · intro j
        rw [singLiftTailPerm_succ]
        by_cases hja : j = a
        · subst hja; simp
        · by_cases hjb : j = b
          · subst hjb; simp
          · rw [Equiv.swap_apply_of_ne_of_ne hja hjb,
              Equiv.swap_apply_of_ne_of_ne (fun h => hja (Fin.succ_injective _ h))
                (fun h => hjb (Fin.succ_injective _ h))]
    rw [hsw, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap (fun h => hab (Fin.succ_injective _ h))]

private def singEta0Coeff (k : Type) [Field k] (m : ℕ) :
    MvPolynomial (Fin (m + 1) × Fin 2) k →ₗ[k] MvPolynomial (Fin (m + 1)) k where
  toFun p := singEvalY0 k (m + 1) (MvPolynomial.pderiv (0, 1) p)
  map_add' _ _ := by simp [map_add]
  map_smul' _ _ := by simp [map_smul]

private lemma singEta0Coeff_mul (k : Type) [Field k] (m : ℕ)
    (p q : MvPolynomial (Fin (m + 1) × Fin 2) k) :
    singEta0Coeff k m (p * q) =
      singEvalY0 k (m + 1) p * singEta0Coeff k m q + singEvalY0 k (m + 1) q * singEta0Coeff k m p := by
  simp only [singEta0Coeff, LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, map_add, map_mul,
    smul_eq_mul]

private lemma singEta0Coeff_comm (k : Type) [Field k] (m : ℕ) (σ : Equiv.Perm (Fin (m + 1)))
    (hσ0 : σ 0 = 0) (p : MvPolynomial (Fin (m + 1) × Fin 2) k) :
    MvPolynomial.rename σ (singEta0Coeff k m p) = singEta0Coeff k m (permPolyRing k (m + 1) σ p) := by
  have hpderiv : MvPolynomial.pderiv (0, (1 : Fin 2)) (permPolyRing k (m + 1) σ p) =
      permPolyRing k (m + 1) σ (MvPolynomial.pderiv (0, 1) p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [permPolyRing, MvPolynomial.renameEquiv_apply]
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X p₁ v h₁ =>
      rcases v with ⟨v1, v2⟩
      rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, map_mul, map_mul, h₁]
      simp only [permPolyRing, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
        MvPolynomial.pderiv_X, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
      by_cases hv : (v1, v2) = (0, 1)
      · rcases Prod.mk.inj hv with ⟨rfl, rfl⟩; simp [hσ0]
      · have hv' : (σ v1, v2) ≠ (0, 1) := by
          intro heq
          exact hv (Prod.ext (σ.injective ((Prod.mk.inj heq).1.trans hσ0.symm)) (Prod.mk.inj heq).2)
        simp [Pi.single_eq_of_ne hv, Pi.single_eq_of_ne hv']
  simp only [singEta0Coeff, LinearMap.coe_mk, AddHom.coe_mk, hpderiv]
  exact singEvalY0_comm k (m + 1) σ (MvPolynomial.pderiv (0, 1) p)

private def singSymmTail (k : Type) [Field k] (m : ℕ) :
    MvPolynomial (Fin (m + 1)) k →ₗ[k] MvPolynomial (Fin (m + 1)) k :=
  letI : Decidable ((2 : k) = 0) := Classical.dec _
  if (2 : k) = 0 then LinearMap.id
  else if hm2 : 3 ≤ m + 1 then
    let τ12 : Equiv.Perm (Fin (m + 1)) := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
    ((2 : k)⁻¹) • (LinearMap.id + (MvPolynomial.rename τ12).toLinearMap)
  else LinearMap.id

private lemma singSymmTail_isSymm (k : Type) [Field k] {m : ℕ}
    (hcase : (2 : k) = 0 ∨ 3 ≤ m + 1) (f : InvPolySubalg k (m + 1)) :
    MvPolynomial.IsSymmetric (singESplit k m (singSymmTail k m (singEta0Coeff k m f.1))) := by
  intro τ
  rw [singESplit_rename]; congr 1
  by_cases h2 : (2 : k) = 0
  · simp only [singSymmTail, if_pos h2, LinearMap.id_apply]
    rw [singEta0Coeff_comm k m (singLiftTailPerm m τ) (singLiftTailPerm_0 m τ),
      f.2 _ (by classical simp [DeckGroup, h2])]
  · have hm2 : 3 ≤ m + 1 := hcase.resolve_left h2
    simp only [singSymmTail, if_neg h2, dif_pos hm2, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, AlgHom.toLinearMap_apply]
    set τ12 : Equiv.Perm (Fin (m + 1)) := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
    have hτ12_0 : τ12 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have hτ12_odd : Equiv.Perm.sign τ12 = -1 := Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
    have hτ12_sq : τ12 * τ12 = 1 := Equiv.swap_mul_self _ _
    set σ := singLiftTailPerm m τ
    have hσ0 : σ 0 = 0 := singLiftTailPerm_0 m τ
    have heven : ∀ π : Equiv.Perm (Fin (m + 1)), π 0 = 0 → Equiv.Perm.sign π = 1 →
        MvPolynomial.rename π (singEta0Coeff k m f.1) = singEta0Coeff k m f.1 := by
      intro π hπ0 hπs
      rw [singEta0Coeff_comm k m π hπ0, f.2 π (by classical simp [DeckGroup, h2, Equiv.Perm.mem_alternatingGroup, hπs])]
    rw [map_smul, map_add, mvPoly_rename_comp_apply]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · have hconj_s : Equiv.Perm.sign (τ12 * (σ * τ12)) = 1 := by
        rw [map_mul, map_mul, hτ12_odd, hs]; decide
      have hconj_0 : (τ12 * (σ * τ12)) 0 = 0 := by simp [hτ12_0, hσ0]
      have h1 : MvPolynomial.rename (σ * τ12) (singEta0Coeff k m f.1) =
          MvPolynomial.rename τ12 (singEta0Coeff k m f.1) := by
        have hstep := heven _ hconj_0 hconj_s
        have hcomp : MvPolynomial.rename τ12 (MvPolynomial.rename (τ12 * (σ * τ12)) (singEta0Coeff k m f.1)) =
            MvPolynomial.rename (σ * τ12) (singEta0Coeff k m f.1) := by
          rw [mvPoly_rename_comp_apply, ← mul_assoc, hτ12_sq, one_mul]
        rw [← hcomp, hstep]
      rw [heven σ hσ0 hs, h1]
    · have h1_s : Equiv.Perm.sign (τ12 * σ) = 1 := by rw [map_mul, hτ12_odd, hs]; decide
      have h2_s : Equiv.Perm.sign (σ * τ12) = 1 := by rw [map_mul, hτ12_odd, hs]; decide
      have h1_0 : (τ12 * σ) 0 = 0 := by simp [hτ12_0, hσ0]
      have h2_0 : (σ * τ12) 0 = 0 := by simp [hτ12_0, hσ0]
      have h1 : MvPolynomial.rename σ (singEta0Coeff k m f.1) = MvPolynomial.rename τ12 (singEta0Coeff k m f.1) := by
        have hstep := heven _ h1_0 h1_s
        have hcomp : MvPolynomial.rename τ12 (MvPolynomial.rename (τ12 * σ) (singEta0Coeff k m f.1)) =
            MvPolynomial.rename σ (singEta0Coeff k m f.1) := by
          rw [mvPoly_rename_comp_apply, ← mul_assoc, hτ12_sq, one_mul]
        rw [← hcomp, hstep]
      rw [h1, heven _ h2_0 h2_s]
      congr 1; exact add_comm _ _

private def singDerD2 (k : Type) [Field k] {m : ℕ} (hn : 2 ≤ m + 1)
    (hcase : (2 : k) = 0 ∨ 3 ≤ m + 1) (r : Fin (m + 1)) :
    PointDer (singOriginPoint k (m + 1)) := by
  let φ0 := singOriginPoint k (m + 1)
  let evalY0 := singEvalY0 k (m + 1)
  let eSplit := singESplit k m
  let Φpoly := singPhiPoly k m
  let liftTailPerm := singLiftTailPerm m
  let eta0Coeff := singEta0Coeff k m
  let symmTail := singSymmTail k m
  have hφ0_coeff : ∀ f, φ0 f = f.1.coeff 0 := singOriginPoint_coeff k (m + 1)
  have hevalY0_comm : ∀ (σ : Equiv.Perm (Fin (m + 1))) (p : MvPolynomial (Fin (m + 1) × Fin 2) k),
      MvPolynomial.rename σ (evalY0 p) = evalY0 (permPolyRing k (m + 1) σ p) :=
    singEvalY0_comm k (m + 1)
  have hevalY0_const : ∀ p, (evalY0 p).coeff 0 = p.coeff 0 := singEvalY0_const k (m + 1)
  have heSplit_rename : ∀ (τ : Equiv.Perm (Fin m)) (p : MvPolynomial (Fin (m + 1)) k),
      MvPolynomial.rename τ (eSplit p) =
      eSplit (MvPolynomial.rename (liftTailPerm τ) p) := singESplit_rename k m
  have hliftTail_0 : ∀ τ, liftTailPerm τ 0 = 0 := singLiftTailPerm_0 m
  have hliftTail_sign : ∀ τ : Equiv.Perm (Fin m), Equiv.Perm.sign (liftTailPerm τ) = Equiv.Perm.sign τ :=
    singLiftTailPerm_sign m
  have heta0_mul : ∀ p q, eta0Coeff (p * q) = evalY0 p * eta0Coeff q + evalY0 q * eta0Coeff p :=
    singEta0Coeff_mul k m
  have heta0_comm : ∀ (σ : Equiv.Perm (Fin (m + 1))), σ 0 = 0 →
      ∀ p, MvPolynomial.rename σ (eta0Coeff p) = eta0Coeff (permPolyRing k (m + 1) σ p) :=
    singEta0Coeff_comm k m
  have hsymmTail_isSymm : ∀ f : InvPolySubalg k (m + 1),
      MvPolynomial.IsSymmetric (eSplit (symmTail (eta0Coeff f.1))) := singSymmTail_isSymm k hcase
  let L2 : InvPolySubalg k (m + 1) →ₗ[k] k :=
    { toFun := fun f =>
        (Φpoly ((MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).symm
          ⟨eSplit (symmTail (eta0Coeff f.1)), hsymmTail_isSymm f⟩)).coeff r.1
      map_add' := fun f g => by
        have hsub : (⟨eSplit (symmTail (eta0Coeff (f + g).1)), hsymmTail_isSymm (f + g)⟩ :
            MvPolynomial.symmetricSubalgebra (Fin m) (Polynomial k)) =
            ⟨eSplit (symmTail (eta0Coeff f.1)), hsymmTail_isSymm f⟩ +
            ⟨eSplit (symmTail (eta0Coeff g.1)), hsymmTail_isSymm g⟩ := by
          apply Subtype.ext
          change eSplit (symmTail (eta0Coeff (f.1 + g.1))) =
            eSplit (symmTail (eta0Coeff f.1)) + eSplit (symmTail (eta0Coeff g.1))
          rw [map_add, map_add, map_add]
        rw [hsub, map_add, map_add, Polynomial.coeff_add]
      map_smul' := fun c f => by
        have hsub : (⟨eSplit (symmTail (eta0Coeff (c • f).1)), hsymmTail_isSymm (c • f)⟩ :
            MvPolynomial.symmetricSubalgebra (Fin m) (Polynomial k)) =
            Polynomial.C c • ⟨eSplit (symmTail (eta0Coeff f.1)), hsymmTail_isSymm f⟩ := by
          apply Subtype.ext
          change eSplit (symmTail (eta0Coeff (c • f.1))) =
            Polynomial.C c • eSplit (symmTail (eta0Coeff f.1))
          rw [map_smul, map_smul, map_smul, Polynomial.C_eq_algebraMap,
            algebraMap_smul (Polynomial k) c]
        rw [hsub, map_smul, map_smul, smul_eq_mul, Polynomial.coeff_C_mul,
          RingHom.id_apply, smul_eq_mul] }
  exact derAtPointOfLinear φ0 L2 (by
      change (Φpoly ((MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).symm
        ⟨eSplit (symmTail (eta0Coeff 1)), hsymmTail_isSymm 1⟩)).coeff r.1 = 0
      have h0 : eta0Coeff 1 = 0 := by simp [eta0Coeff, singEta0Coeff, Derivation.map_one_eq_zero]
      have hsub : (⟨eSplit (symmTail (eta0Coeff 1)), hsymmTail_isSymm 1⟩ :
          MvPolynomial.symmetricSubalgebra (Fin m) (Polynomial k)) = 0 := by
        apply Subtype.ext; simp [h0]
      rw [hsub, map_zero, map_zero, Polynomial.coeff_zero])
    (by
      intro a b ha hb
      rw [hφ0_coeff] at ha hb
      have ha0 : (evalY0 a.1).coeff 0 = 0 := (hevalY0_const a.1).trans ha
      have hb0 : (evalY0 b.1).coeff 0 = 0 := (hevalY0_const b.1).trans hb
      have hhalf : ∀ (x y : InvPolySubalg k (m + 1)), (evalY0 x.1).coeff 0 = 0 →
          ∃ hS : MvPolynomial.IsSymmetric (eSplit (symmTail (evalY0 x.1 * eta0Coeff y.1))),
            (Φpoly ((MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).symm
              ⟨eSplit (symmTail (evalY0 x.1 * eta0Coeff y.1)), hS⟩)).coeff r.1 = 0 := by
        intro x y hx0
        by_cases h2 : (2 : k) = 0
        · have hx_symm : MvPolynomial.IsSymmetric (evalY0 x.1) := by
            intro σ; rw [hevalY0_comm, x.2 σ (by classical simp [DeckGroup, h2])]
          have hy_symm : MvPolynomial.IsSymmetric (eSplit (eta0Coeff y.1)) := by
            simpa [symmTail, singSymmTail, if_pos h2] using hsymmTail_isSymm y
          have hS : MvPolynomial.IsSymmetric (eSplit (symmTail (evalY0 x.1 * eta0Coeff y.1))) := by
            intro τ
            simp only [symmTail, singSymmTail, if_pos h2, LinearMap.id_apply, map_mul]
            rw [heSplit_rename, hx_symm (liftTailPerm τ), hy_symm τ]
          refine ⟨hS, ?_⟩
          have hprod : (⟨eSplit (symmTail (evalY0 x.1 * eta0Coeff y.1)), hS⟩ :
              MvPolynomial.symmetricSubalgebra (Fin m) (Polynomial k)) =
              ⟨eSplit (evalY0 x.1), fun τ => by rw [heSplit_rename, hx_symm (liftTailPerm τ)]⟩ *
              ⟨eSplit (eta0Coeff y.1), hy_symm⟩ := by
            apply Subtype.ext; simp [symmTail, singSymmTail, if_pos h2, map_mul]
          rw [hprod, map_mul, map_mul]
          obtain ⟨q_x, hqx⟩ := sing_phiPoly_symm_dvd k m (by omega) ⟨evalY0 x.1, hx_symm⟩ hx0
          rw [hqx, mul_assoc, Polynomial.coeff_X_pow_mul']
          exact if_neg (by omega)
        · have hm2 : 3 ≤ m + 1 := hcase.resolve_left h2
          have hx_alt : ∀ σ ∈ alternatingGroup (Fin (m + 1)),
              MvPolynomial.rename σ (evalY0 x.1) = evalY0 x.1 := by
            intro σ hσ; rw [hevalY0_comm, x.2 σ (by classical simp [DeckGroup, h2, hσ])]
          obtain ⟨xPos, xNeg, hx_dec⟩ := alt_decomp h2 hn (evalY0 x.1) hx_alt
          set Δ : MvPolynomial (Fin (m + 1)) k := vandermondePoly k (m + 1)
          set τ12 : Equiv.Perm (Fin (m + 1)) := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
          have hτ12_0 : τ12 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          have hτ12_odd : Equiv.Perm.sign τ12 = -1 := Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
          have hτ12_sq : τ12 * τ12 = 1 := Equiv.swap_mul_self _ _
          let y_even : MvPolynomial (Fin (m + 1)) k := symmTail (eta0Coeff y.1)
          let y_odd : MvPolynomial (Fin (m + 1)) k :=
            (2 : k)⁻¹ • (eta0Coeff y.1 - MvPolynomial.rename τ12 (eta0Coeff y.1))
          have hsplit_symm : symmTail (evalY0 x.1 * eta0Coeff y.1) =
              xPos.1 * y_even + Δ * (xNeg.1 * y_odd) := by
            rw [hx_dec]
            simp only [symmTail, singSymmTail, if_neg h2, dif_pos hm2, y_even, y_odd,
              LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply,
              map_mul, map_add]
            change (2 : k)⁻¹ • ((xPos.1 + Δ * xNeg.1) * eta0Coeff y.1 +
                (MvPolynomial.rename τ12 xPos.1 + MvPolynomial.rename τ12 Δ * MvPolynomial.rename τ12 xNeg.1) *
                  MvPolynomial.rename τ12 (eta0Coeff y.1)) =
              xPos.1 * ((2 : k)⁻¹ • (eta0Coeff y.1 + MvPolynomial.rename τ12 (eta0Coeff y.1))) +
              Δ * (xNeg.1 * ((2 : k)⁻¹ • (eta0Coeff y.1 - MvPolynomial.rename τ12 (eta0Coeff y.1))))
            rw [xPos.2 τ12, xNeg.2 τ12, vandermondePoly_rename, hτ12_odd]
            have hneg : ((-1 : ℤˣ) : ℤ) • Δ = -Δ := by simp
            rw [hneg, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
            ring
          have hy_even_S : MvPolynomial.IsSymmetric (eSplit y_even) := hsymmTail_isSymm y
          have hy_odd_anti : ∀ τ : Equiv.Perm (Fin m),
              MvPolynomial.rename (liftTailPerm τ) y_odd = (Equiv.Perm.sign τ : ℤ) • y_odd := by
            intro τ
            set σ := liftTailPerm τ
            have hσ0 : σ 0 = 0 := hliftTail_0 τ
            have hσs : Equiv.Perm.sign σ = Equiv.Perm.sign τ := hliftTail_sign τ
            have heven : ∀ π : Equiv.Perm (Fin (m + 1)), π 0 = 0 → Equiv.Perm.sign π = 1 →
                MvPolynomial.rename π (eta0Coeff y.1) = eta0Coeff y.1 := by
              intro π hπ0 hπs
              rw [heta0_comm π hπ0]
              have hmem : π ∈ DeckGroup k (m + 1) := by
                classical simp [DeckGroup, h2, Equiv.Perm.mem_alternatingGroup, hπs]
              rw [y.2 π hmem]
            simp only [y_odd, map_smul, map_sub, mvPoly_rename_comp_apply]
            rw [← hσs]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
            · rw [hs, Units.val_one, one_smul]
              have hconj_s : Equiv.Perm.sign (τ12 * (σ * τ12)) = 1 := by
                rw [map_mul, map_mul, hτ12_odd, hs]; decide
              have hconj_0 : (τ12 * (σ * τ12)) 0 = 0 := by simp [hτ12_0, hσ0]
              have h1 : MvPolynomial.rename (σ * τ12) (eta0Coeff y.1) =
                  MvPolynomial.rename τ12 (eta0Coeff y.1) := by
                have hstep := heven _ hconj_0 hconj_s
                have hcomp : MvPolynomial.rename τ12 (MvPolynomial.rename (τ12 * (σ * τ12)) (eta0Coeff y.1)) =
                    MvPolynomial.rename (σ * τ12) (eta0Coeff y.1) := by
                  rw [mvPoly_rename_comp_apply, ← mul_assoc, hτ12_sq, one_mul]
                rw [← hcomp, hstep]
              rw [heven σ hσ0 hs, h1]
            · rw [hs]
              have h1_s : Equiv.Perm.sign (τ12 * σ) = 1 := by rw [map_mul, hτ12_odd, hs]; decide
              have h2_s : Equiv.Perm.sign (σ * τ12) = 1 := by rw [map_mul, hτ12_odd, hs]; decide
              have h1_0 : (τ12 * σ) 0 = 0 := by simp [hτ12_0, hσ0]
              have h2_0 : (σ * τ12) 0 = 0 := by simp [hτ12_0, hσ0]
              have h1 : MvPolynomial.rename σ (eta0Coeff y.1) = MvPolynomial.rename τ12 (eta0Coeff y.1) := by
                have hstep := heven _ h1_0 h1_s
                have hcomp : MvPolynomial.rename τ12 (MvPolynomial.rename (τ12 * σ) (eta0Coeff y.1)) =
                    MvPolynomial.rename σ (eta0Coeff y.1) := by
                  rw [mvPoly_rename_comp_apply, ← mul_assoc, hτ12_sq, one_mul]
                rw [← hcomp, hstep]
              rw [h1, heven _ h2_0 h2_s]
              simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, ← smul_neg, neg_sub]
          have hΔterm_S : MvPolynomial.IsSymmetric (eSplit (Δ * (xNeg.1 * y_odd))) := by
            intro τ
            rw [heSplit_rename]
            congr 1
            rw [map_mul, map_mul, vandermondePoly_rename, hliftTail_sign, xNeg.2 (liftTailPerm τ),
              hy_odd_anti τ]
            rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs, Δ]
          have hxPos_S : MvPolynomial.IsSymmetric (eSplit (xPos.1 * y_even)) := by
            intro τ; rw [map_mul, map_mul, heSplit_rename, xPos.2 (liftTailPerm τ), hy_even_S τ]
          have hS : MvPolynomial.IsSymmetric (eSplit (symmTail (evalY0 x.1 * eta0Coeff y.1))) := by
            rw [hsplit_symm, map_add]; intro τ; rw [map_add, hxPos_S τ, hΔterm_S τ]
          refine ⟨hS, ?_⟩
          have hsub : (⟨eSplit (symmTail (evalY0 x.1 * eta0Coeff y.1)), hS⟩ :
              MvPolynomial.symmetricSubalgebra (Fin m) (Polynomial k)) =
              ⟨eSplit xPos.1, fun τ => by rw [heSplit_rename, xPos.2 (liftTailPerm τ)]⟩ *
                ⟨eSplit y_even, hy_even_S⟩ +
              ⟨eSplit (Δ * (xNeg.1 * y_odd)), hΔterm_S⟩ := by
            apply Subtype.ext; simp [hsplit_symm, map_add, map_mul]
          rw [hsub, map_add, map_mul, map_add, map_mul, Polynomial.coeff_add]
          have hxPos0 : xPos.1.coeff 0 = 0 := by
            have h0 := hx0
            rw [hx_dec, MvPolynomial.coeff_add, coeff_mul_eq_zero_of_isHomogeneous
              (vandermondePoly_isHomogeneous k (m + 1)) (by
                simp only [Finsupp.sum_zero_index]
                have h1le : (1 : ℕ) ≤ ∑ i : Fin (m + 1), i.1 :=
                  Finset.single_le_sum (f := fun i : Fin (m + 1) => i.1) (fun _ _ => Nat.zero_le _)
                    (Finset.mem_univ (⟨1, by omega⟩ : Fin (m + 1)))
                omega), add_zero] at h0
            exact h0
          obtain ⟨q_x, hqx⟩ := sing_phiPoly_symm_dvd k m (by omega) xPos hxPos0
          have ht1 : (Φpoly ((MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).symm
              ⟨eSplit xPos.1, fun τ => by rw [heSplit_rename, xPos.2 (liftTailPerm τ)]⟩) *
              Φpoly ((MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).symm
              ⟨eSplit y_even, hy_even_S⟩)).coeff r.1 = 0 := by
            rw [hqx, mul_assoc, Polynomial.coeff_X_pow_mul']
            exact if_neg (by omega)
          have hdeg_ge : m + 1 ≤ ∑ i : Fin (m + 1), i.1 := by
            have hfin : ∀ N : ℕ, 2 * (∑ i : Fin N, i.1) = N * (N - 1) := by
              intro N; induction N with
              | zero => simp
              | succ N ih =>
                rw [Fin.sum_univ_castSucc, mul_add]
                simp only [Fin.val_castSucc, Fin.val_last]
                rw [ih]
                cases N <;> simp <;> ring
            have h2s := hfin (m + 1)
            simp only [Nat.add_sub_cancel] at h2s
            nlinarith
          have ht2 : (Φpoly ((MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).symm
              ⟨eSplit (Δ * (xNeg.1 * y_odd)), hΔterm_S⟩)).coeff r.1 = 0 := by
            refine sing_phiPoly_coeff_zero_of_min_deg k m _ (fun d hd => ?_) r
            rw [(MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).apply_symm_apply]
            change ((singESplit k m).symm (singESplit k m (Δ * (xNeg.1 * y_odd)))).coeff d = 0
            rw [(singESplit k m).symm_apply_apply]
            exact coeff_mul_eq_zero_of_isHomogeneous (vandermondePoly_isHomogeneous k (m + 1)) (by omega)
          rw [ht1, ht2, add_zero]
      obtain ⟨hSa, hza⟩ := hhalf a b ha0
      obtain ⟨hSb, hzb⟩ := hhalf b a hb0
      have hsub : (⟨eSplit (symmTail (eta0Coeff (a * b).1)), hsymmTail_isSymm (a * b)⟩ :
          MvPolynomial.symmetricSubalgebra (Fin m) (Polynomial k)) =
          ⟨eSplit (symmTail (evalY0 a.1 * eta0Coeff b.1)), hSa⟩ +
          ⟨eSplit (symmTail (evalY0 b.1 * eta0Coeff a.1)), hSb⟩ := by
        apply Subtype.ext
        change eSplit (symmTail (eta0Coeff (a.1 * b.1))) = _
        rw [heta0_mul, map_add, map_add]; rfl
      change (Φpoly ((MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).symm _)).coeff r.1 = 0
      rw [hsub, map_add, map_add, Polynomial.coeff_add, hza, hzb, add_zero])

private lemma sing_der_D2_exists (k : Type) [Field k] {m : ℕ} (hn : 2 ≤ m + 1)
    (hcase : (2 : k) = 0 ∨ 3 ≤ m + 1) :
    ∃ D2 : Fin (m + 1) → PointDer (singOriginPoint k (m + 1)),
      (∀ r s, D2 r (singEPoly k (m + 1) s) = 0) ∧
      (∀ r s, D2 r (singSPoly k (m + 1) s) = if r = s then 1 else 0) ∧
      (∀ r, D2 r (singE2Y k (m + 1)) = 0) := by
  let evalY0 := singEvalY0 k (m + 1)
  let eSplit := singESplit k m
  let Φpoly := singPhiPoly k m
  let eta0Coeff := singEta0Coeff k m
  let symmTail := singSymmTail k m
  have heSplit_X0 : eSplit (MvPolynomial.X 0) = MvPolynomial.C Polynomial.X := singESplit_X0 k m
  have hsymmTail_isSymm : ∀ f : InvPolySubalg k (m + 1),
      MvPolynomial.IsSymmetric (eSplit (symmTail (eta0Coeff f.1))) := singSymmTail_isSymm k hcase
  refine ⟨singDerD2 k hn hcase, ?_, ?_, ?_⟩
  · intro r s
    change (Φpoly ((MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).symm
      ⟨eSplit (symmTail (eta0Coeff (singEPoly k (m + 1) s).1)), hsymmTail_isSymm (singEPoly k (m + 1) s)⟩)).coeff r.1 = 0
    have heta : eta0Coeff (singEPoly k (m + 1) s).1 = 0 := by
      simp only [eta0Coeff, singEta0Coeff, LinearMap.coe_mk, AddHom.coe_mk, singEPoly]
      have hp0 : ∀ p : MvPolynomial (Fin (m + 1)) k, MvPolynomial.pderiv (0, 1) (singXEmbed k (m + 1) p) = 0 := by
        intro p; induction p using MvPolynomial.induction_on with
        | C c => simp [singXEmbed]
        | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | mul_X p₁ i h₁ =>
          rw [map_mul, Derivation.leibniz, h₁, singXEmbed, MvPolynomial.rename_X, MvPolynomial.pderiv_X]
          simp
      rw [hp0, map_zero]
    have hsub : (⟨eSplit (symmTail (eta0Coeff (singEPoly k (m + 1) s).1)), hsymmTail_isSymm (singEPoly k (m + 1) s)⟩ :
        MvPolynomial.symmetricSubalgebra (Fin m) (Polynomial k)) = 0 := by
      apply Subtype.ext; simp [heta]
    rw [hsub, map_zero, map_zero, Polynomial.coeff_zero]
  · intro r s
    change (Φpoly ((MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).symm
      ⟨eSplit (symmTail (eta0Coeff (singSPoly k (m + 1) s).1)), hsymmTail_isSymm (singSPoly k (m + 1) s)⟩)).coeff r.1 = _
    have heta : eta0Coeff (singSPoly k (m + 1) s).1 = (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) k) ^ s.1 := by
      simp only [eta0Coeff, singEta0Coeff, LinearMap.coe_mk, AddHom.coe_mk, singSPoly, map_sum]
      rw [Finset.sum_eq_single 0]
      · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_X,
          Pi.single_eq_same, mul_one, map_add, map_mul, map_pow]
        simp [singEvalY0]
      · intro i _ hi0
        have hpX : MvPolynomial.pderiv (0, (1 : Fin 2))
            ((MvPolynomial.X (i, (0 : Fin 2)) : MvPolynomial (Fin (m + 1) × Fin 2) k) ^ s.1) = 0 := by
          rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X]
          simp
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpX, MvPolynomial.pderiv_X]
        have hne : (i, (1 : Fin 2)) ≠ (0, 1) := fun h => hi0 (Prod.mk.inj h).1
        simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hst : symmTail (eta0Coeff (singSPoly k (m + 1) s).1) = (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) k) ^ s.1 := by
      rw [heta]
      by_cases h2 : (2 : k) = 0
      · simp [symmTail, singSymmTail, if_pos h2]
      · have hm2 : 3 ≤ m + 1 := hcase.resolve_left h2
        simp only [symmTail, singSymmTail, if_neg h2, dif_pos hm2, LinearMap.smul_apply,
          LinearMap.add_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply, map_pow,
          MvPolynomial.rename_X]
        rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          ← two_smul k, smul_smul, inv_mul_cancel₀ h2, one_smul]
    have hsub : (⟨eSplit (symmTail (eta0Coeff (singSPoly k (m + 1) s).1)), hsymmTail_isSymm (singSPoly k (m + 1) s)⟩ :
        MvPolynomial.symmetricSubalgebra (Fin m) (Polynomial k)) =
        algebraMap (Polynomial k) _ (Polynomial.X ^ s.1) := by
      apply Subtype.ext
      change eSplit (symmTail (eta0Coeff (singSPoly k (m + 1) s).1)) = _
      rw [hst, map_pow, heSplit_X0, ← map_pow]
      rfl
    rw [hsub, AlgEquiv.commutes, AlgHom.commutes]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Polynomial.coeff_X_pow]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs, show r.1 ≠ s.1 from fun h => hrs (Fin.ext h)]
  · intro r
    change (Φpoly ((MvPolynomial.esymmAlgEquiv (Fin m) (Polynomial k) (Fintype.card_fin m)).symm
      ⟨eSplit (symmTail (eta0Coeff (singE2Y k (m + 1)).1)), hsymmTail_isSymm (singE2Y k (m + 1))⟩)).coeff r.1 = 0
    have heta : eta0Coeff (singE2Y k (m + 1)).1 = 0 := by
      simp only [eta0Coeff, singEta0Coeff, LinearMap.coe_mk, AddHom.coe_mk, singE2Y, singYEmbed,
        MvPolynomial.esymm, map_sum]
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [Finset.mem_powersetCard] at ht
      obtain ⟨a, b, hab, htab⟩ := Finset.card_eq_two.mp ht.2
      rw [htab, Finset.prod_pair hab, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      simp [singEvalY0]
    have hsub : (⟨eSplit (symmTail (eta0Coeff (singE2Y k (m + 1)).1)), hsymmTail_isSymm (singE2Y k (m + 1))⟩ :
        MvPolynomial.symmetricSubalgebra (Fin m) (Polynomial k)) = 0 := by
      apply Subtype.ext; simp [heta]
    rw [hsub, map_zero, map_zero, Polynomial.coeff_zero]

private lemma sing_der_D3_exists (k : Type) [Field k] {m : ℕ} (hn : 2 ≤ m + 1)
    (hcase : (2 : k) = 0 ∨ 3 ≤ m + 1) :
    ∃ D3 : PointDer (singOriginPoint k (m + 1)),
      (∀ s, D3 (singEPoly k (m + 1) s) = 0) ∧
      (∀ s, D3 (singSPoly k (m + 1) s) = 0) ∧
      D3 (singE2Y k (m + 1)) = -1 := by
  let φ0 := singOriginPoint k (m + 1)
  have hφ0_coeff := singOriginPoint_coeff k (m + 1)
  let μ00 : Fin (m + 1) × Fin 2 →₀ ℕ := Finsupp.single (0, 1) 2
  let μ01 : Fin (m + 1) × Fin 2 →₀ ℕ := Finsupp.single (0, 1) 1 + Finsupp.single (⟨1, by omega⟩, 1) 1
  let L3 : InvPolySubalg k (m + 1) →ₗ[k] k :=
    { toFun := fun f => (2 : k) * f.1.coeff μ00 - f.1.coeff μ01
      map_add' := fun f g => by simp [MvPolynomial.coeff_add]; ring
      map_smul' := fun c f => by simp [MvPolynomial.coeff_smul]; ring }
  let D3 : PointDer (singOriginPoint k (m + 1)) :=
    derAtPointOfLinear φ0 L3 (by
      change (2 : k) * (1 : MvPolynomial (Fin (m + 1) × Fin 2) k).coeff μ00 -
        (1 : MvPolynomial (Fin (m + 1) × Fin 2) k).coeff μ01 = 0
      have hne0 : (0 : Fin (m + 1) × Fin 2 →₀ ℕ) ≠ μ00 := by
        intro h; have := congr_arg (fun f => f (0, 1)) h; simp [μ00] at this
      have hne1 : (0 : Fin (m + 1) × Fin 2 →₀ ℕ) ≠ μ01 := by
        intro h; have := congr_arg (fun f => f (0, 1)) h; simp [μ01] at this
      simp [MvPolynomial.coeff_one, hne0, hne1])
    (by
      intro a b ha hb
      rw [hφ0_coeff] at ha hb
      have hσ01 : ∃ σ : Equiv.Perm (Fin (m + 1)), σ ∈ DeckGroup k (m + 1) ∧ σ 0 = ⟨1, by omega⟩ := by
        by_cases h2 : (2 : k) = 0
        · refine ⟨Equiv.swap 0 ⟨1, by omega⟩, by classical simp [DeckGroup, h2], by simp⟩
        · have hm2 : 3 ≤ m + 1 := hcase.resolve_left h2
          let σ := Equiv.swap (0 : Fin (m + 1)) ⟨1, by omega⟩ *
            Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
          refine ⟨σ, ?_, ?_⟩
          · classical
            simp only [DeckGroup, if_neg h2, Equiv.Perm.mem_alternatingGroup, σ, map_mul,
              Equiv.Perm.sign_swap (by simp [Fin.ext_iff] : (0 : Fin (m + 1)) ≠ ⟨1, by omega⟩),
              Equiv.Perm.sign_swap (by simp [Fin.ext_iff] : (⟨1, by omega⟩ : Fin (m + 1)) ≠ ⟨2, by omega⟩)]
            decide
          · have h0 : Equiv.swap (⟨1, by omega⟩ : Fin (m + 1)) ⟨2, by omega⟩ 0 = 0 :=
              Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            simp only [σ, Equiv.Perm.mul_apply, h0, Equiv.swap_apply_left]
      obtain ⟨σ, hσ_mem, hσ0⟩ := hσ01
      have hlin_eq : ∀ f : InvPolySubalg k (m + 1),
          f.1.coeff (Finsupp.single (⟨1, by omega⟩, 1) 1) = f.1.coeff (Finsupp.single (0, 1) 1) := by
        intro f
        have hinv := congr_arg (MvPolynomial.coeff (Finsupp.single (⟨1, by omega⟩, 1) 1)) (f.2 σ hσ_mem)
        have hren : (permPolyRing k (m + 1) σ f.1).coeff (Finsupp.single (⟨1, by omega⟩, 1) 1) =
            f.1.coeff (Finsupp.single (0, 1) 1) := by
          simp only [permPolyRing, MvPolynomial.renameEquiv_apply]
          have hpre : Finsupp.single (⟨1, by omega⟩, (1 : Fin 2)) 1 =
              Finsupp.mapDomain (Equiv.prodCongr σ (Equiv.refl (Fin 2))) (Finsupp.single (0, 1) 1) := by
            rw [Finsupp.mapDomain_single]; simp [hσ0]
          rw [hpre, MvPolynomial.coeff_rename_mapDomain _ (Equiv.prodCongr σ (Equiv.refl (Fin 2))).injective]
        rw [hren] at hinv
        exact hinv.symm
      have hcoeff00 : (a.1 * b.1).coeff μ00 =
          a.1.coeff (Finsupp.single (0, 1) 1) * b.1.coeff (Finsupp.single (0, 1) 1) := by
        rw [MvPolynomial.coeff_mul]
        rw [Finset.sum_eq_single (Finsupp.single (0, 1) 1, Finsupp.single (0, 1) 1)]
        · intro uv huv hne
          have huv := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
          have hother : ∀ v ≠ (0, (1 : Fin 2)), uv.1 v = 0 ∧ uv.2 v = 0 := by
            intro v hv
            have := congr_arg (fun f => f v) huv
            simp only [Finsupp.add_apply, μ00, Finsupp.single_eq_of_ne hv] at this; omega
          have h01 : uv.1 (0, 1) + uv.2 (0, 1) = 2 := by
            have := congr_arg (fun f => f (0, 1)) huv; simpa [μ00] using this
          have hcases : uv.1 (0, 1) = 0 ∨ uv.2 (0, 1) = 0 := by
            by_contra hc; push Not at hc
            have h11 : uv.1 (0, 1) = 1 ∧ uv.2 (0, 1) = 1 := by omega
            apply hne; apply Prod.ext <;> ext v <;> by_cases hv : v = (0, 1)
            · subst hv; simp [h11.1]
            · simp [Finsupp.single_eq_of_ne hv, (hother v hv).1]
            · subst hv; simp [h11.2]
            · simp [Finsupp.single_eq_of_ne hv, (hother v hv).2]
          rcases hcases with h0 | h0
          · have : uv.1 = 0 := by
              ext v; simp only [Finsupp.coe_zero, Pi.zero_apply]
              by_cases hv : v = (0, 1)
              · subst hv; exact h0
              · exact (hother v hv).1
            rw [this, ha, zero_mul]
          · have : uv.2 = 0 := by
              ext v; simp only [Finsupp.coe_zero, Pi.zero_apply]
              by_cases hv : v = (0, 1)
              · subst hv; exact h0
              · exact (hother v hv).2
            rw [this, hb, mul_zero]
        · intro hnot
          exfalso; apply hnot
          rw [Finset.HasAntidiagonal.mem_antidiagonal]
          ext v; by_cases hv : v = (0, 1) <;> simp [μ00, hv]
      have hcoeff01 : (a.1 * b.1).coeff μ01 =
          a.1.coeff (Finsupp.single (0, 1) 1) * b.1.coeff (Finsupp.single (⟨1, by omega⟩, 1) 1) +
          a.1.coeff (Finsupp.single (⟨1, by omega⟩, 1) 1) * b.1.coeff (Finsupp.single (0, 1) 1) := by
        rw [MvPolynomial.coeff_mul]
        let pA : (Fin (m + 1) × Fin 2 →₀ ℕ) × (Fin (m + 1) × Fin 2 →₀ ℕ) :=
          (Finsupp.single (0, 1) 1, Finsupp.single (⟨1, by omega⟩, 1) 1)
        let pB : (Fin (m + 1) × Fin 2 →₀ ℕ) × (Fin (m + 1) × Fin 2 →₀ ℕ) :=
          (Finsupp.single (⟨1, by omega⟩, 1) 1, Finsupp.single (0, 1) 1)
        have hpAB : pA ≠ pB := by
          intro h
          have h1 := congr_arg (fun p => p.1 (0, 1)) h
          simp [pA, pB, Fin.ext_iff] at h1
        have hpA_mem : pA ∈ Finset.HasAntidiagonal.antidiagonal μ01 := by
          rw [Finset.HasAntidiagonal.mem_antidiagonal]
        have hpB_mem : pB ∈ Finset.HasAntidiagonal.antidiagonal μ01 := by
          rw [Finset.HasAntidiagonal.mem_antidiagonal]; exact add_comm _ _
        have hsub : ({pA, pB} : Finset _) ⊆ Finset.HasAntidiagonal.antidiagonal μ01 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hpA_mem
          · exact hpB_mem
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hpAB]
        · intro uv huv hnot
          have huv := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have h0 : uv.1 (0, 1) + uv.2 (0, 1) = 1 := by
            have := congr_arg (fun f => f (0, 1)) huv
            simp [μ01, Fin.ext_iff] at this; exact this
          have h1 : uv.1 (⟨1, by omega⟩, 1) + uv.2 (⟨1, by omega⟩, 1) = 1 := by
            have := congr_arg (fun f => f (⟨1, by omega⟩, 1)) huv
            simp [μ01, Fin.ext_iff] at this; exact this
          have hother : ∀ v, v ≠ (0, (1 : Fin 2)) → v ≠ (⟨1, by omega⟩, (1 : Fin 2)) →
              uv.1 v = 0 ∧ uv.2 v = 0 := by
            intro v hv0 hv1
            have := congr_arg (fun f => f v) huv
            simp only [Finsupp.add_apply, μ01, Finsupp.single_eq_of_ne hv0,
              Finsupp.single_eq_of_ne hv1, add_zero] at this; omega
          have hcases : (uv.1 (0, 1) = 0 ∧ uv.1 (⟨1, by omega⟩, 1) = 0) ∨
              (uv.2 (0, 1) = 0 ∧ uv.2 (⟨1, by omega⟩, 1) = 0) := by
            by_contra hc; push Not at hc
            by_cases h10 : uv.1 (0, 1) = 1
            · have h20 : uv.2 (0, 1) = 0 := by omega
              have h11 : uv.1 (⟨1, by omega⟩, 1) = 0 := by
                by_contra hne; have : uv.2 (⟨1, by omega⟩, 1) = 0 := by omega
                exact hc.2 h20 this
              have h21 : uv.2 (⟨1, by omega⟩, 1) = 1 := by omega
              apply hnot.1; apply Prod.ext <;> ext v
              · by_cases hv0 : v = (0, 1)
                · subst hv0; simp [pA, h10]
                · by_cases hv1 : v = (⟨1, by omega⟩, 1)
                  · subst hv1; simp [pA, h11, Fin.ext_iff]
                  · simp [pA, Finsupp.single_eq_of_ne hv0, (hother v hv0 hv1).1]
              · by_cases hv1 : v = (⟨1, by omega⟩, 1)
                · subst hv1; simp [pA, h21]
                · by_cases hv0 : v = (0, 1)
                  · subst hv0; simp [pA, h20, Fin.ext_iff]
                  · simp [pA, Finsupp.single_eq_of_ne hv1, (hother v hv0 hv1).2]
            · have h10' : uv.1 (0, 1) = 0 := by omega
              have h20 : uv.2 (0, 1) = 1 := by omega
              have h11 : uv.1 (⟨1, by omega⟩, 1) = 1 := by
                have := hc.1 h10'; omega
              have h21 : uv.2 (⟨1, by omega⟩, 1) = 0 := by omega
              apply hnot.2; apply Prod.ext <;> ext v
              · by_cases hv1 : v = (⟨1, by omega⟩, 1)
                · subst hv1; simp [pB, h11]
                · by_cases hv0 : v = (0, 1)
                  · subst hv0; simp [pB, h10', Fin.ext_iff]
                  · simp [pB, Finsupp.single_eq_of_ne hv1, (hother v hv0 hv1).1]
              · by_cases hv0 : v = (0, 1)
                · subst hv0; simp [pB, h20]
                · by_cases hv1 : v = (⟨1, by omega⟩, 1)
                  · subst hv1; simp [pB, h21, Fin.ext_iff]
                  · simp [pB, Finsupp.single_eq_of_ne hv0, (hother v hv0 hv1).2]
          rcases hcases with ⟨c0, c1⟩ | ⟨c0, c1⟩
          · have : uv.1 = 0 := by
              ext v; simp only [Finsupp.coe_zero, Pi.zero_apply]
              by_cases hv0 : v = (0, 1)
              · subst hv0; exact c0
              · by_cases hv1 : v = (⟨1, by omega⟩, 1)
                · subst hv1; exact c1
                · exact (hother v hv0 hv1).1
            rw [this, ha, zero_mul]
          · have : uv.2 = 0 := by
              ext v; simp only [Finsupp.coe_zero, Pi.zero_apply]
              by_cases hv0 : v = (0, 1)
              · subst hv0; exact c0
              · by_cases hv1 : v = (⟨1, by omega⟩, 1)
                · subst hv1; exact c1
                · exact (hother v hv0 hv1).2
            rw [this, hb, mul_zero]
      change (2 : k) * (a.1 * b.1).coeff μ00 - (a.1 * b.1).coeff μ01 = 0
      rw [hcoeff00, hcoeff01, hlin_eq a, hlin_eq b]
      ring)
  refine ⟨D3, ⟨?_, ⟨?_, ?_⟩⟩⟩
  · intro s
    change (2 : k) * (singEPoly k (m + 1) s).1.coeff μ00 - (singEPoly k (m + 1) s).1.coeff μ01 = 0
    have hzero : ∀ (μ : Fin (m + 1) × Fin 2 →₀ ℕ), μ (0, 1) ≠ 0 → (singEPoly k (m + 1) s).1.coeff μ = 0 := by
      intro μ hμ
      simp only [singEPoly, singXEmbed]
      by_contra hne
      obtain ⟨d, hd, _⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hne
      have h0 : (Finsupp.mapDomain (fun i : Fin (m + 1) => (i, (0 : Fin 2))) d) (0, 1) = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by
          rintro ⟨i, hi⟩; exact absurd (Prod.mk.inj hi).2 (by decide))
      rw [hd] at h0
      exact hμ h0
    rw [hzero μ00 (by simp [μ00]), hzero μ01 (by simp [μ01, Fin.ext_iff])]
    ring
  · intro s
    change (2 : k) * (singSPoly k (m + 1) s).1.coeff μ00 - (singSPoly k (m + 1) s).1.coeff μ01 = 0
    have hzero : ∀ (μ : Fin (m + 1) × Fin 2 →₀ ℕ),
        (∑ i : Fin (m + 1), μ (i, 1)) = 2 → (singSPoly k (m + 1) s).1.coeff μ = 0 := by
      intro μ hμ
      simp only [singSPoly, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
        MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        have hsum1 : (∑ j : Fin (m + 1), (Finsupp.single (i, (0 : Fin 2)) s.1 +
            Finsupp.single (i, (1 : Fin 2)) 1 : Fin (m + 1) × Fin 2 →₀ ℕ) (j, 1)) = 1 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Finsupp.single_eq_of_ne, hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [heq] at hsum1; omega
      · rfl
    have hsum00 : (∑ i : Fin (m + 1), μ00 (i, 1)) = 2 := by
      rw [Finset.sum_eq_single 0]
      · simp [μ00]
      · intro i _ hi0; simp [μ00, Finsupp.single_eq_of_ne, hi0]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hsum01 : (∑ i : Fin (m + 1), μ01 (i, 1)) = 2 := by
      have hsub : ({(0 : Fin (m + 1)), ⟨1, by omega⟩} : Finset (Fin (m + 1))) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by simp [Fin.ext_iff])]
        simp [μ01, Fin.ext_iff]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [μ01, Finsupp.single_eq_of_ne, hi.1, hi.2]
    rw [hzero μ00 hsum00, hzero μ01 hsum01]
    ring
  · change (2 : k) * (singE2Y k (m + 1)).1.coeff μ00 - (singE2Y k (m + 1)).1.coeff μ01 = -1
    have h00 : (singE2Y k (m + 1)).1.coeff μ00 = 0 := by
      simp only [singE2Y, singYEmbed, MvPolynomial.esymm, map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [Finset.mem_powersetCard] at ht
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht.2
      rw [Finset.prod_pair hab, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X,
        MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
        MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        have hval := congr_arg (fun f => f (0, (1 : Fin 2))) heq
        simp only [Finsupp.add_apply, Finsupp.single_apply, μ00] at hval
        by_cases ha : a = 0 <;> by_cases hb : b = 0
        · exact hab (ha.trans hb.symm)
        · simp [ha, hb] at hval
        · simp [ha, hb] at hval
        · simp [ha, hb] at hval
      · rfl
    have h01 : (singE2Y k (m + 1)).1.coeff μ01 = 1 := by
      simp only [singE2Y, singYEmbed, MvPolynomial.esymm, map_sum, MvPolynomial.coeff_sum]
      have h01_ne : (0 : Fin (m + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      rw [Finset.sum_eq_single ({(0 : Fin (m + 1)), ⟨1, by omega⟩} : Finset (Fin (m + 1)))]
      · rw [Finset.prod_pair h01_ne, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X,
          MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
          MvPolynomial.coeff_monomial, if_pos rfl]
      · intro t ht hne
        rw [Finset.mem_powersetCard] at ht
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht.2
        rw [Finset.prod_pair hab, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X,
          MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
          MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exfalso; apply hne
          have hmem : ∀ i : Fin (m + 1), i ∈ ({a, b} : Finset (Fin (m + 1))) ↔
              i ∈ ({(0 : Fin (m + 1)), ⟨1, by omega⟩} : Finset (Fin (m + 1))) := by
            intro i
            have hv := congr_arg (fun f => f (i, (1 : Fin 2))) heq
            have h1 : (if a = i then (1 : ℕ) else 0) + (if b = i then 1 else 0) =
                (if (0 : Fin (m + 1)) = i then 1 else 0) + (if (⟨1, by omega⟩ : Fin (m + 1)) = i then 1 else 0) := by
              simpa [Finsupp.add_apply, μ01, Finsupp.single_apply] using hv
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl)
              · by_contra hc; simp only [not_or] at hc
                simp [Ne.symm hc.1, Ne.symm hc.2] at h1; try omega
              · by_contra hc; simp only [not_or] at hc
                simp [Ne.symm hc.1, Ne.symm hc.2] at h1; try omega
            · rintro (rfl | rfl)
              · by_contra hc; simp only [not_or] at hc
                simp [Ne.symm hc.1, Ne.symm hc.2] at h1; try omega
              · by_contra hc; simp only [not_or] at hc
                simp [Ne.symm hc.1, Ne.symm hc.2] at h1; try omega
          exact Finset.ext hmem
        · rfl
      · intro hnot; exfalso; apply hnot
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair h01_ne⟩
    rw [h00, h01]; ring

private def pointDerEquivOfEq {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    {φ₁ φ₂ : A →ₐ[k] k} (h : φ₁ = φ₂) : PointDer φ₁ ≃ₗ[k] PointDer φ₂ := by
  subst h; exact LinearEquiv.refl k _

private lemma pointDer_exists_inj_of_diag {k A ι : Type} [Field k] [CommRing A] [Algebra k A]
    [Fintype ι] [DecidableEq ι] {N : ℕ} (hcard : Fintype.card ι = N)
    (φ : A →ₐ[k] k) (D : ι → PointDer φ) (el : ι → A)
    (hdiag : ∀ i j, D j (el i) = if j = i then D i (el i) else 0)
    (hne : ∀ i, D i (el i) ≠ 0) :
    ∃ f : (Fin N → k) →ₗ[k] PointDer φ, Function.Injective f := by
  let : Algebra A k := φ.toRingHom.toAlgebra
  let : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = φ (algebraMap k A r); rw [AlgHom.commutes]; rfl)
  have hli : LinearIndependent k D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let evalAt : Derivation k A k →ₗ[k] k :=
      { toFun := fun d => d (el i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hev := congr_arg evalAt hc
    simp only [map_sum, map_smul, map_zero, evalAt, LinearMap.coe_mk, AddHom.coe_mk,
      smul_eq_mul] at hev
    rw [Finset.sum_eq_single i] at hev
    · exact (mul_eq_zero.mp hev).resolve_right (hne i)
    · intro j _ hji; simp [hdiag i j, hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  let eIdx : Fin N ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let linComb : (Fin N → k) →ₗ[k] Derivation k A k :=
    { toFun := fun c => ∑ i : Fin N, c i • D (eIdx i)
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
  refine ⟨linComb, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro c hc
  have hsum0 : ∑ j : ι, c (eIdx.symm j) • D j = 0 := by
    have hre := Fintype.sum_equiv eIdx (fun i => c i • D (eIdx i))
      (fun j => c (eIdx.symm j) • D j) (fun i => by simp)
    rw [← hre]; exact hc
  have hzero := (Fintype.linearIndependent_iff.mp hli) (fun j => c (eIdx.symm j)) hsum0
  ext i; simpa using hzero (eIdx i)

private lemma pointDer_invTorus_sing_inj (k : Type) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (hcase : (2 : k) = 0 ∨ 3 ≤ n) :
    let φ : InvTorusSubalg k n →ₐ[k] k :=
      (torusEval k (fun _ => 1) (fun _ => 1)).comp (InvTorusSubalg k n).val
    letI : Algebra (InvTorusSubalg k n) k := φ.toRingHom.toAlgebra
    letI : IsScalarTower k (InvTorusSubalg k n) k := IsScalarTower.of_algebraMap_eq (fun r => by
      change r = φ (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
    ∃ ι : (Fin (2 * n + 1) → k) →ₗ[k] Derivation k (InvTorusSubalg k n) k,
      Function.Injective ι := by
  let φ : InvTorusSubalg k n →ₐ[k] k :=
    (torusEval k (fun _ => 1) (fun _ => 1)).comp (InvTorusSubalg k n).val
  let s : InvPolySubalg k n := ⟨∏ p : Fin n × Fin 2, MvPolynomial.X p, fun σ _ => by
    simp only [permPolyRing, MvPolynomial.renameEquiv_apply, map_prod, MvPolynomial.rename_X]
    exact Fintype.prod_equiv (Equiv.prodCongr σ (Equiv.refl (Fin 2))) _ _ (fun _ => rfl)⟩
  let ιLoc : InvPolySubalg k n →ₐ[k] InvTorusSubalg k n :=
    { toFun := fun f => ⟨polyToTorus k n f.1, fun σ hσ => by
        rw [← polyToTorus_equivariant, f.2 σ hσ]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      commutes' := fun c => Subtype.ext (AlgHom.commutes _ c) }
  let eLoc := pointDerEquivAwayAlg ιLoc s (invTorus_isLocalization_away k n) φ
  let shiftFwd : MvPolynomial (Fin n × Fin 2) k →ₐ[k] MvPolynomial (Fin n × Fin 2) k :=
    MvPolynomial.aeval fun p => MvPolynomial.X p - 1
  let shiftBwd : MvPolynomial (Fin n × Fin 2) k →ₐ[k] MvPolynomial (Fin n × Fin 2) k :=
    MvPolynomial.aeval fun p => MvPolynomial.X p + 1
  have hshift_lr : shiftBwd.comp shiftFwd = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext; intro p; simp [shiftFwd, shiftBwd]
  have hshift_rl : shiftFwd.comp shiftBwd = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext; intro p; simp [shiftFwd, shiftBwd]
  have hshift_comm : ∀ σ : Equiv.Perm (Fin n),
      (permPolyRing k n σ).toAlgHom.comp shiftFwd = shiftFwd.comp (permPolyRing k n σ).toAlgHom := by
    intro σ; apply MvPolynomial.algHom_ext; intro p
    simp [permPolyRing, shiftFwd, MvPolynomial.renameEquiv_apply]
  have hshiftB_comm : ∀ σ : Equiv.Perm (Fin n),
      (permPolyRing k n σ).toAlgHom.comp shiftBwd = shiftBwd.comp (permPolyRing k n σ).toAlgHom := by
    intro σ; apply MvPolynomial.algHom_ext; intro p
    simp [permPolyRing, shiftBwd, MvPolynomial.renameEquiv_apply]
  let shiftInv : InvPolySubalg k n ≃ₐ[k] InvPolySubalg k n :=
    { toFun := fun f => ⟨shiftFwd f.1, fun σ hσ => by
        change ((permPolyRing k n σ).toAlgHom.comp shiftFwd) f.1 = shiftFwd f.1
        rw [hshift_comm, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, f.2 σ hσ]⟩
      invFun := fun f => ⟨shiftBwd f.1, fun σ hσ => by
        change ((permPolyRing k n σ).toAlgHom.comp shiftBwd) f.1 = shiftBwd f.1
        rw [hshiftB_comm, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, f.2 σ hσ]⟩
      left_inv := fun f => Subtype.ext (AlgHom.congr_fun hshift_lr f.1)
      right_inv := fun f => Subtype.ext (AlgHom.congr_fun hshift_rl f.1)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      commutes' := fun c => Subtype.ext (AlgHom.commutes _ c) }
  let eShift := pointDerEquivOfAlgEquiv shiftInv (φ.comp ιLoc)
  have hpt : (φ.comp ιLoc).comp shiftInv.toAlgHom = singOriginPoint k n := by
    ext f
    change (((torusEval k (fun _ => 1) (fun _ => 1)).comp (polyToTorus k n)).comp shiftFwd) f.1 =
      MvPolynomial.aeval (fun _ : Fin n × Fin 2 => (0 : k)) f.1
    refine AlgHom.congr_fun ?_ f.1
    apply MvPolynomial.algHom_ext; intro ⟨i, j⟩
    fin_cases j <;> simp [shiftFwd, polyToTorus, torusEval]
  let eToTorus : PointDer (singOriginPoint k n) ≃ₗ[k] PointDer φ :=
    (pointDerEquivOfEq hpt.symm).trans (eShift.symm.trans eLoc.symm)
  rcases n with _ | m
  · omega
  obtain ⟨D1, hD1_ePoly, hD1_sPoly, hD1_e2Y⟩ := sing_der_D1_exists k hn hcase
  obtain ⟨D2, hD2_ePoly, hD2_sPoly, hD2_e2Y⟩ := sing_der_D2_exists k hn hcase
  obtain ⟨D3, hD3_ePoly, hD3_sPoly, hD3_e2Y⟩ := sing_der_D3_exists k hn hcase
  let idxType := Fin (m + 1) ⊕ Fin (m + 1) ⊕ Unit
  let testDers : idxType → PointDer (singOriginPoint k (m + 1)) :=
    Sum.elim D1 (Sum.elim D2 (fun _ => D3))
  let testElts : idxType → InvPolySubalg k (m + 1) :=
    Sum.elim (singEPoly k (m + 1)) (Sum.elim (singSPoly k (m + 1)) (fun _ => singE2Y k (m + 1)))
  have hcard_idx : Fintype.card idxType = 2 * (m + 1) + 1 := by
    simp only [idxType, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
  obtain ⟨linComb0, hlin0_inj⟩ := pointDer_exists_inj_of_diag hcard_idx (singOriginPoint k (m + 1))
    testDers testElts
    (fun i j => by
      rcases i with r | (r | ⟨⟩) <;> rcases j with s | (s | ⟨⟩) <;>
        simp [testDers, testElts, hD1_ePoly, hD1_sPoly, hD1_e2Y, hD2_ePoly, hD2_sPoly, hD2_e2Y,
          hD3_ePoly, hD3_sPoly, hD3_e2Y] <;>
        first
        | (intro h; cases h)
        | (by_cases h : s = r <;> simp [h] <;> (intro heq; cases heq; exact h rfl)))
    (fun i => by
      rcases i with r | (r | ⟨⟩) <;>
        simp [testDers, testElts, hD1_ePoly, hD2_sPoly, hD3_e2Y])
  exact ⟨eToTorus.toLinearMap.comp linComb0, eToTorus.injective.comp hlin0_inj⟩

/-- The Laurent groupification of `DiagCoxMonoid F n`: tuples `g : Fin n → (F.rays → ℤ) × UnitLattice F`
whose ray exponents agree modulo `(divMap F).range`. -/
private def DiagGroup (F : SmoothSurfaceFan) (n : ℕ) :
    AddSubgroup (Fin n → (F.rays → ℤ) × UnitLattice F) where
  carrier := {g | ∀ i j : Fin n, (g i).1 - (g j).1 ∈ (divMap F).range}
  zero_mem' := by intro i j; simp
  add_mem' := by
    intro g₁ g₂ h₁ h₂ i j
    have : (g₁ i).1 + (g₂ i).1 - ((g₁ j).1 + (g₂ j).1) =
        ((g₁ i).1 - (g₁ j).1) + ((g₂ i).1 - (g₂ j).1) := by abel
    rw [Pi.add_apply, Pi.add_apply, Prod.fst_add, Prod.fst_add, this]
    exact AddSubgroup.add_mem _ (h₁ i j) (h₂ i j)
  neg_mem' := by
    intro g hg i j
    have : -(g i).1 - -(g j).1 = -((g i).1 - (g j).1) := by abel
    rw [Pi.neg_apply, Pi.neg_apply, Prod.fst_neg, Prod.fst_neg, this]
    exact AddSubgroup.neg_mem _ (hg i j)

private def permDiagGroup (F : SmoothSurfaceFan) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    DiagGroup F n ≃+ DiagGroup F n where
  toFun g := ⟨fun i => g.1 (σ⁻¹ i), fun i j => g.2 (σ⁻¹ i) (σ⁻¹ j)⟩
  invFun g := ⟨fun i => g.1 (σ i), fun i j => g.2 (σ i) (σ j)⟩
  left_inv g := Subtype.ext (funext fun i => by simp)
  right_inv g := Subtype.ext (funext fun i => by simp)
  map_add' _ _ := Subtype.ext (funext fun _ => rfl)

private def permDiagGroupRing (k : Type) [CommRing k] (F : SmoothSurfaceFan) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    AddMonoidAlgebra k (DiagGroup F n) ≃ₐ[k] AddMonoidAlgebra k (DiagGroup F n) :=
  AddMonoidAlgebra.domCongr k k (permDiagGroup F n σ)

private def LocOpenCox (k : Type) [CommRing k] (F : SmoothSurfaceFan) (n : ℕ) :
    Subalgebra k (AddMonoidAlgebra k (DiagGroup F n)) where
  carrier := {f | ∀ σ ∈ DeckGroup k n, permDiagGroupRing k F n σ f = f}
  mul_mem' ha hb σ hσ := by rw [map_mul, ha σ hσ, hb σ hσ]
  one_mem' σ _ := map_one _
  add_mem' ha hb σ hσ := by rw [map_add, ha σ hσ, hb σ hσ]
  zero_mem' σ _ := map_zero _
  algebraMap_mem' c σ _ := AlgEquiv.commutes _ c

private def diagCoxToGroup (F : SmoothSurfaceFan) (n : ℕ) :
    DiagCoxMonoid F n →+ DiagGroup F n where
  toFun f := ⟨fun i => (fun ρ => ((f.1 i).1 ρ : ℤ), (f.1 i).2), fun i j => by
    have hq : QuotientAddGroup.mk (s := (divMap F).range) (fun ρ => ((f.1 i).1 ρ : ℤ)) =
        QuotientAddGroup.mk (s := (divMap F).range) (fun ρ => ((f.1 j).1 ρ : ℤ)) := f.2 i j
    have hmem := QuotientAddGroup.eq.mp hq
    have hsub : (fun ρ => ((f.1 i).1 ρ : ℤ)) - (fun ρ => ((f.1 j).1 ρ : ℤ)) =
        -(-(fun ρ => ((f.1 i).1 ρ : ℤ)) + (fun ρ => ((f.1 j).1 ρ : ℤ))) := by abel
    rw [hsub]
    exact AddSubgroup.neg_mem _ hmem⟩
  map_zero' := Subtype.ext (funext fun _ => Prod.ext (funext fun _ => rfl) rfl)
  map_add' _ _ := Subtype.ext (funext fun _ => Prod.ext (funext fun _ => Nat.cast_add _ _) rfl)

private lemma diagCoxToGroup_injective (F : SmoothSurfaceFan) (n : ℕ) :
    Function.Injective (diagCoxToGroup F n) := by
  intro a b hab
  apply Subtype.ext; funext i
  refine Prod.ext (funext fun ρ => ?_) ?_
  · have := congr_fun (congr_arg Prod.fst (congr_fun (congr_arg Subtype.val hab) i)) ρ
    exact Nat.cast_injective this
  · simpa [diagCoxToGroup] using congr_arg Prod.snd (congr_fun (congr_arg Subtype.val hab) i)

/-- The canonical element `s_rays = ∏_{i, ρ} z_{ρ, i}` in `HilbOpenCoxRing k F n` whose localization
is `LocOpenCox k F n`. -/
private def allRaysElt (k : Type) [CommRing k] (F : SmoothSurfaceFan) (n : ℕ) :
    HilbOpenCoxRing k F n :=
  ⟨AddMonoidAlgebra.single ⟨fun _ => (fun _ => 1, 0), fun _ _ => rfl⟩ 1, fun σ _ => by
    simp only [permDiagRing, AddMonoidAlgebra.domCongr_single]
    congr 1⟩

private def hilbOpenToLoc (k : Type) [CommRing k] (F : SmoothSurfaceFan) (n : ℕ) :
    HilbOpenCoxRing k F n →ₐ[k] LocOpenCox k F n where
  toFun f := ⟨AddMonoidAlgebra.mapDomainAlgHom k k (diagCoxToGroup F n) f.1, fun σ hσ => by
    have hcomm : (permDiagGroupRing k F n σ).toAlgHom.comp
        (AddMonoidAlgebra.mapDomainAlgHom k k (diagCoxToGroup F n)) =
        (AddMonoidAlgebra.mapDomainAlgHom k k (diagCoxToGroup F n)).comp
        (permDiagRing k F n σ).toAlgHom := by
      apply ama_algHom_ext; intro m
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single, permDiagGroupRing, permDiagRing,
        AddMonoidAlgebra.domCongr_single]
      rfl
    change ((permDiagGroupRing k F n σ).toAlgHom.comp (AddMonoidAlgebra.mapDomainAlgHom k k (diagCoxToGroup F n))) f.1 = _
    rw [hcomm, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, f.2 σ hσ]⟩
  map_one' := by ext1; exact map_one _
  map_mul' _ _ := by ext1; exact map_mul _ _ _
  map_zero' := by ext1; exact map_zero _
  map_add' _ _ := by ext1; exact map_add _ _ _
  commutes' _ := by ext1; exact AlgHom.commutes _ _

private lemma locOpenCox_isLocalization_away (k : Type) [Field k] (F : SmoothSurfaceFan) (n : ℕ) :
    letI : Algebra (HilbOpenCoxRing k F n) (LocOpenCox k F n) :=
      (hilbOpenToLoc k F n).toRingHom.toAlgebra
    IsLocalization.Away (allRaysElt k F n) (LocOpenCox k F n) := by
  let : Algebra (HilbOpenCoxRing k F n) (LocOpenCox k F n) :=
    (hilbOpenToLoc k F n).toRingHom.toAlgebra
  have hinj : Function.Injective (hilbOpenToLoc k F n) := by
    intro a b hab
    apply Subtype.ext
    have hv := congr_arg Subtype.val hab
    simp only [hilbOpenToLoc, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      AddMonoidAlgebra.mapDomainAlgHom_apply] at hv
    exact ama_mapDomain_injective (diagCoxToGroup_injective F n) hv
  let sInv : LocOpenCox k F n :=
    ⟨AddMonoidAlgebra.single ⟨fun _ => (fun _ => -1, 0), fun _ _ => by simp⟩ 1, fun σ _ => by
      simp only [permDiagGroupRing, AddMonoidAlgebra.domCongr_single]
      congr 1⟩
  have hs_unit : IsUnit (hilbOpenToLoc k F n (allRaysElt k F n)) := by
    refine isUnit_iff_exists_inv.mpr ⟨sInv, ?_⟩
    apply Subtype.ext
    change (AddMonoidAlgebra.mapDomainAlgHom k k (diagCoxToGroup F n)) (allRaysElt k F n).1 * sInv.1 = 1
    simp only [allRaysElt, sInv, AddMonoidAlgebra.mapDomainAlgHom_apply,
      AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, one_mul,
      AddMonoidAlgebra.one_def]
    congr 1
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, m, rfl⟩
    change IsUnit (hilbOpenToLoc k F n ((allRaysElt k F n) ^ m))
    rw [map_pow]; exact hs_unit.pow m
  · intro x
    obtain ⟨negBound, hle⟩ : ∃ N : ℕ, ∀ g ∈ x.1.coeff.support, ∀ (i : Fin n) (ρ : F.rays),
        0 ≤ (g.1 i).1 ρ + (N : ℤ) := by
      refine ⟨x.1.coeff.support.sup fun g =>
          Finset.univ.sup fun i : Fin n =>
            Finset.univ.sup fun ρ : F.rays => (-(g.1 i).1 ρ).toNat, fun g hg i ρ => ?_⟩
      have h1 : (-(g.1 i).1 ρ).toNat ≤ Finset.univ.sup (fun ρ' : F.rays => (-(g.1 i).1 ρ').toNat) :=
        Finset.le_sup (f := fun ρ' : F.rays => (-(g.1 i).1 ρ').toNat) (Finset.mem_univ ρ)
      have h2 : Finset.univ.sup (fun ρ' : F.rays => (-(g.1 i).1 ρ').toNat) ≤
          Finset.univ.sup (fun i' : Fin n => Finset.univ.sup fun ρ' : F.rays => (-(g.1 i').1 ρ').toNat) :=
        Finset.le_sup (f := fun i' : Fin n => Finset.univ.sup fun ρ' : F.rays => (-(g.1 i').1 ρ').toNat) (Finset.mem_univ i)
      have h3 : Finset.univ.sup (fun i' : Fin n => Finset.univ.sup fun ρ' : F.rays => (-(g.1 i').1 ρ').toNat) ≤
          x.1.coeff.support.sup (fun g' => Finset.univ.sup fun i' : Fin n => Finset.univ.sup fun ρ' : F.rays => (-(g'.1 i').1 ρ').toNat) :=
        Finset.le_sup (f := fun g' => Finset.univ.sup fun i' : Fin n => Finset.univ.sup fun ρ' : F.rays => (-(g'.1 i').1 ρ').toNat) hg
      omega
    let shift : DiagGroup F n := ⟨fun _ => (fun _ => (negBound : ℤ), 0), fun _ _ => by simp⟩
    have hs_pow : ((hilbOpenToLoc k F n (allRaysElt k F n)) ^ negBound).1 =
        AddMonoidAlgebra.single shift 1 := by
      have hsub : ∀ N : ℕ, ((hilbOpenToLoc k F n (allRaysElt k F n)) ^ N).1 =
          AddMonoidAlgebra.single ⟨fun _ => (fun _ => (N : ℤ), 0), fun _ _ => by simp⟩ 1 := by
        intro N; induction N with
        | zero =>
          simp only [pow_zero, OneMemClass.coe_one, AddMonoidAlgebra.one_def]
          exact congr_arg (fun d => AddMonoidAlgebra.single d (1 : k))
            (Subtype.ext (funext fun _ => Prod.ext (funext fun _ => rfl) rfl))
        | succ N ih =>
          rw [pow_succ, Subalgebra.coe_mul, ih]
          change AddMonoidAlgebra.single _ (1 : k) *
            (AddMonoidAlgebra.mapDomainAlgHom k k (diagCoxToGroup F n)) (allRaysElt k F n).1 = _
          simp only [allRaysElt, AddMonoidAlgebra.mapDomainAlgHom_apply,
            AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, one_mul]
          refine congr_arg (fun d => AddMonoidAlgebra.single d (1 : k)) ?_
          apply Subtype.ext; funext i
          exact Prod.ext (funext fun ρ => by simp [diagCoxToGroup, Nat.cast_succ])
            (by simp [diagCoxToGroup])
      exact hsub negBound
    have hy_deg : ∀ (g : {g // g ∈ x.1.coeff.support}) (i j : Fin n),
        surfDeg F (fun ρ => ((g.1.1 i).1 ρ + (negBound : ℤ)).toNat, (g.1.1 i).2) =
        surfDeg F (fun ρ => ((g.1.1 j).1 ρ + (negBound : ℤ)).toNat, (g.1.1 j).2) := fun g i j => by
      rw [surfDeg, surfDeg, QuotientAddGroup.eq]
      have hcast : ∀ l : Fin n, (fun ρ => ((((g.1.1 l).1 ρ + (negBound : ℤ)).toNat : ℕ) : ℤ)) =
          (g.1.1 l).1 + fun _ => (negBound : ℤ) := by
        intro l; ext ρ; exact Int.toNat_of_nonneg (hle g.1 g.2 l ρ)
      rw [hcast i, hcast j]
      have hdiff : -((g.1.1 i).1 + fun _ => (negBound : ℤ)) + ((g.1.1 j).1 + fun _ => (negBound : ℤ)) =
          (g.1.1 j).1 - (g.1.1 i).1 := by abel
      rw [hdiff]; exact g.1.2 j i
    let y_raw : DiagCoxRing k F n :=
      ∑ g ∈ x.1.coeff.support.attach,
        AddMonoidAlgebra.single
          ⟨fun i => (fun ρ => ((g.1.1 i).1 ρ + (negBound : ℤ)).toNat, (g.1.1 i).2), hy_deg g⟩
          (x.1.coeff g.1)
    have hy_map : AddMonoidAlgebra.mapDomain (diagCoxToGroup F n) y_raw =
        x.1 * AddMonoidAlgebra.single shift 1 := by
      change (AddMonoidAlgebra.mapDomainAlgHom k k (diagCoxToGroup F n)) y_raw = _
      simp only [y_raw, map_sum, AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single]
      conv_rhs => rw [ama_as_sum x.1, Finset.sum_mul]
      rw [← Finset.sum_attach x.1.coeff.support (fun g => AddMonoidAlgebra.single g (x.1.coeff g) * AddMonoidAlgebra.single shift 1)]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
      refine congr_arg (fun d => AddMonoidAlgebra.single d (x.1.coeff g.1)) ?_
      apply Subtype.ext; funext i
      exact Prod.ext (funext fun ρ => Int.toNat_of_nonneg (hle g.1 g.2 i ρ))
        (by change (g.1.1 i).2 = (g.1.1 i).2 + 0; simp)
    have hy_inv : ∀ σ ∈ DeckGroup k n, permDiagRing k F n σ y_raw = y_raw := by
      intro σ hσ
      apply ama_mapDomain_injective (diagCoxToGroup_injective F n)
      have hcomm : AddMonoidAlgebra.mapDomain (diagCoxToGroup F n) (permDiagRing k F n σ y_raw) =
          permDiagGroupRing k F n σ (AddMonoidAlgebra.mapDomain (diagCoxToGroup F n) y_raw) := by
        change ((AddMonoidAlgebra.mapDomainAlgHom k k (diagCoxToGroup F n)).comp
          (permDiagRing k F n σ).toAlgHom) y_raw =
          ((permDiagGroupRing k F n σ).toAlgHom.comp
          (AddMonoidAlgebra.mapDomainAlgHom k k (diagCoxToGroup F n))) y_raw
        refine AlgHom.congr_fun ?_ y_raw
        apply ama_algHom_ext; intro m
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AddMonoidAlgebra.mapDomainAlgHom_apply,
          AddMonoidAlgebra.mapDomain_single, permDiagRing, permDiagGroupRing,
          AddMonoidAlgebra.domCongr_single]
        rfl
      rw [hcomm, hy_map, map_mul, x.2 σ hσ]
      refine congr_arg (x.1 * ·) ?_
      simp only [permDiagGroupRing, AddMonoidAlgebra.domCongr_single]
      exact congr_arg (fun d => AddMonoidAlgebra.single d (1 : k)) (Subtype.ext rfl)
    refine ⟨(⟨y_raw, hy_inv⟩, ⟨(allRaysElt k F n) ^ negBound, negBound, rfl⟩), ?_⟩
    apply Subtype.ext
    change x.1 * (hilbOpenToLoc k F n ((allRaysElt k F n) ^ negBound)).1 =
      (AddMonoidAlgebra.mapDomainAlgHom k k (diagCoxToGroup F n)) y_raw
    rw [map_pow, hs_pow, AddMonoidAlgebra.mapDomainAlgHom_apply]
    exact hy_map.symm
  · intro a b hab
    exact ⟨1, by simp [hinj hab]⟩

/-- The `S_n`-equivariant torsion-shift group `{(w : Fin n → Fin m → ℤ) | ∀ i₁ i₂ j, a j ∣ w i₁ j - w i₂ j}`. -/
private def TorsionShift (m : ℕ) (a : Fin m → ℤ) (n : ℕ) :
    AddSubgroup (Fin n → Fin m → ℤ) where
  carrier := {w | ∀ (i₁ i₂ : Fin n) (j : Fin m), a j ∣ (w i₁ j - w i₂ j)}
  zero_mem' := by intro _ _ _; simp
  add_mem' := by
    intro w₁ w₂ h₁ h₂ i₁ i₂ j
    have : w₁ i₁ j + w₂ i₁ j - (w₁ i₂ j + w₂ i₂ j) = (w₁ i₁ j - w₁ i₂ j) + (w₂ i₁ j - w₂ i₂ j) := by ring
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, this]
    exact dvd_add (h₁ i₁ i₂ j) (h₂ i₁ i₂ j)
  neg_mem' := by
    intro w hw i₁ i₂ j
    have : -w i₁ j - -w i₂ j = -(w i₁ j - w i₂ j) := by ring
    rw [Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, this]
    exact dvd_neg.mpr (hw i₁ i₂ j)

private def InvGrpSubalg (k G0 : Type) [CommRing k] [AddCommGroup G0] (n : ℕ)
    (permG0 : Equiv.Perm (Fin n) → (G0 ≃+ G0)) : Subalgebra k (AddMonoidAlgebra k G0) where
  carrier := {f | ∀ σ ∈ DeckGroup k n, AddMonoidAlgebra.domCongr k k (permG0 σ) f = f}
  mul_mem' := fun ha hb σ hσ => by rw [map_mul, ha σ hσ, hb σ hσ]
  one_mem' := fun σ _ => map_one _
  add_mem' := fun ha hb σ hσ => by rw [map_add, ha σ hσ, hb σ hσ]
  zero_mem' := fun σ _ => map_zero _
  algebraMap_mem' := fun c σ _ => AlgEquiv.commutes _ c

private def InvGrpProdSubalg (k G0 compIdx : Type) [CommRing k] [AddCommGroup G0] (n : ℕ)
    (permG0 : Equiv.Perm (Fin n) → (G0 ≃+ G0)) :
    Subalgebra k (AddMonoidAlgebra k (G0 × (compIdx → ℤ))) where
  carrier := {f | ∀ σ ∈ DeckGroup k n,
    AddMonoidAlgebra.domCongr k k ((permG0 σ).prodCongr (AddEquiv.refl (compIdx → ℤ))) f = f}
  mul_mem' := fun ha hb σ hσ => by rw [map_mul, ha σ hσ, hb σ hσ]
  one_mem' := fun σ _ => map_one _
  add_mem' := fun ha hb σ hσ => by rw [map_add, ha σ hσ, hb σ hσ]
  zero_mem' := fun σ _ => map_zero _
  algebraMap_mem' := fun c σ _ => AlgEquiv.commutes _ c

private def invGrpEval {k G0 : Type} [CommRing k] [AddCommGroup G0] {n : ℕ}
    (permG0 : Equiv.Perm (Fin n) → (G0 ≃+ G0)) (χ : Multiplicative G0 →* kˣ) :
    InvGrpSubalg k G0 n permG0 →ₐ[k] k :=
  (AddMonoidAlgebra.lift k k G0 (Units.coeHom k |>.comp χ)).comp (InvGrpSubalg k G0 n permG0).val

private def invGrpProdEval {k G0 : Type} (compIdx : Type) [CommRing k] [AddCommGroup G0] {n : ℕ}
    (permG0 : Equiv.Perm (Fin n) → (G0 ≃+ G0)) (χ : Multiplicative G0 →* kˣ) :
    InvGrpProdSubalg k G0 compIdx n permG0 →ₐ[k] k :=
  (AddMonoidAlgebra.lift k k (G0 × (compIdx → ℤ))
    ((Units.coeHom k |>.comp χ).comp
      (AddMonoidHom.fst G0 (compIdx → ℤ)).toMultiplicative)).comp
    (InvGrpProdSubalg k G0 compIdx n permG0).val

private def invGrpProdZ {k G0 : Type} (compIdx : Type) [CommRing k] [AddCommGroup G0] {n : ℕ}
    (permG0 : Equiv.Perm (Fin n) → (G0 ≃+ G0)) (h : compIdx → ℤ) :
    InvGrpProdSubalg k G0 compIdx n permG0 :=
  ⟨AddMonoidAlgebra.single ((0 : G0), h) (1 : k), fun σ _ => by
    simp only [AddMonoidAlgebra.domCongr_single]
    exact congr_arg (fun d => AddMonoidAlgebra.single d (1 : k)) (Prod.ext (map_zero (permG0 σ)) rfl)⟩

private lemma invGrpProdEval_Z {k G0 : Type} (compIdx : Type) [CommRing k] [AddCommGroup G0] {n : ℕ}
    (permG0 : Equiv.Perm (Fin n) → (G0 ≃+ G0)) (χ : Multiplicative G0 →* kˣ) (h : compIdx → ℤ) :
    invGrpProdEval compIdx permG0 χ (invGrpProdZ compIdx permG0 h) = 1 := by
  simp [invGrpProdEval, invGrpProdZ, AddMonoidHom.toMultiplicative]

private def invGrpProd_ιB0 {k G0 : Type} (compIdx : Type) [CommRing k] [AddCommGroup G0] {n : ℕ}
    (permG0 : Equiv.Perm (Fin n) → (G0 ≃+ G0)) :
    InvGrpSubalg k G0 n permG0 →ₐ[k] InvGrpProdSubalg k G0 compIdx n permG0 where
  toFun := fun f => ⟨AddMonoidAlgebra.mapDomainAlgHom k k
        (AddMonoidHom.inl G0 (compIdx → ℤ)) f.1, fun σ hσ => by
      have hcomm : (AddMonoidAlgebra.domCongr k k ((permG0 σ).prodCongr (AddEquiv.refl (compIdx → ℤ)))).toAlgHom.comp
          (AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.inl G0 (compIdx → ℤ))) =
          (AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.inl G0 (compIdx → ℤ))).comp
          (AddMonoidAlgebra.domCongr k k (permG0 σ)).toAlgHom := by
        apply ama_algHom_ext; intro g
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AddMonoidAlgebra.mapDomainAlgHom_apply,
          AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.domCongr_single]
        rfl
      change ((AddMonoidAlgebra.domCongr k k ((permG0 σ).prodCongr (AddEquiv.refl (compIdx → ℤ)))).toAlgHom.comp
        (AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.inl G0 (compIdx → ℤ)))) f.1 = _
      rw [hcomm, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, f.2 σ hσ]⟩
  map_one' := by ext1; exact map_one _
  map_mul' := fun _ _ => by ext1; exact map_mul _ _ _
  map_zero' := by ext1; exact map_zero _
  map_add' := fun _ _ => by ext1; exact map_add _ _ _
  commutes' := fun c => by ext1; exact AlgHom.commutes _ c

private lemma invGrpProdEval_ιB0 {k G0 : Type} (compIdx : Type) [CommRing k] [AddCommGroup G0] {n : ℕ}
    (permG0 : Equiv.Perm (Fin n) → (G0 ≃+ G0)) (χ : Multiplicative G0 →* kˣ)
    (a : InvGrpSubalg k G0 n permG0) :
    invGrpProdEval compIdx permG0 χ (invGrpProd_ιB0 compIdx permG0 a) = invGrpEval permG0 χ a := by
  change ((AddMonoidAlgebra.lift k k _ _).comp
    (AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.inl G0 (compIdx → ℤ)))) a.1 =
    AddMonoidAlgebra.lift k k G0 (Units.coeHom k |>.comp χ) a.1
  refine AlgHom.congr_fun ?_ a.1
  apply ama_algHom_ext; intro g; simp [AddMonoidHom.toMultiplicative]

private def invGrpProd_slice {k G0 compIdx : Type} [CommRing k] [AddCommGroup G0] {n : ℕ}
    (permG0 : Equiv.Perm (Fin n) → (G0 ≃+ G0))
    (f : InvGrpProdSubalg k G0 compIdx n permG0) (h : compIdx → ℤ) :
    InvGrpSubalg k G0 n permG0 :=
  ⟨AddMonoidAlgebra.ofCoeff
      (Finsupp.comapDomain (fun g : G0 => (g, h)) f.1.coeff (fun _ _ _ _ heq => (Prod.mk.inj heq).1)),
    fun σ hσ => by
      apply AddMonoidAlgebra.ext; ext g
      rw [AddMonoidAlgebra.coeff_domCongr]
      change f.1.coeff ((permG0 σ).symm g, h) = f.1.coeff (g, h)
      have := congr_arg (fun p : AddMonoidAlgebra k (G0 × (compIdx → ℤ)) => p.coeff (g, h)) (f.2 σ hσ)
      rw [AddMonoidAlgebra.coeff_domCongr] at this
      exact this⟩

private def invGrpProd_hSupp {k G0 compIdx : Type} [CommRing k] [AddCommGroup G0]
    [Fintype compIdx] [DecidableEq compIdx] {n : ℕ}
    {permG0 : Equiv.Perm (Fin n) → (G0 ≃+ G0)}
    (f : InvGrpProdSubalg k G0 compIdx n permG0) : Finset (compIdx → ℤ) :=
  f.1.coeff.support.image Prod.snd

private lemma invGrpProd_slice_zero {k G0 compIdx : Type} [CommRing k] [AddCommGroup G0]
    [Fintype compIdx] [DecidableEq compIdx] {n : ℕ}
    (permG0 : Equiv.Perm (Fin n) → (G0 ≃+ G0))
    (f : InvGrpProdSubalg k G0 compIdx n permG0) (h : compIdx → ℤ) (hh : h ∉ invGrpProd_hSupp f) :
    invGrpProd_slice permG0 f h = 0 := by
  apply Subtype.ext; apply AddMonoidAlgebra.ext; ext g
  change f.1.coeff (g, h) = 0
  by_contra hne
  exact hh (Finset.mem_image.mpr ⟨(g, h), Finsupp.mem_support_iff.mpr hne, rfl⟩)

private lemma invGrpProd_decomp {k G0 compIdx : Type} [Field k] [AddCommGroup G0]
    [Fintype compIdx] [DecidableEq compIdx] {n : ℕ}
    (permG0 : Equiv.Perm (Fin n) → (G0 ≃+ G0))
    (f : InvGrpProdSubalg k G0 compIdx n permG0) :
    f = ∑ h ∈ invGrpProd_hSupp f,
      invGrpProd_ιB0 compIdx permG0 (invGrpProd_slice permG0 f h) * invGrpProdZ compIdx permG0 h := by
  let := Classical.decEq G0
  apply Subtype.ext; apply AddMonoidAlgebra.ext; ext ⟨g, h⟩
  rw [AddSubmonoidClass.coe_finsetSum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ h' : compIdx → ℤ,
      (invGrpProd_ιB0 compIdx permG0 (invGrpProd_slice permG0 f h') *
        invGrpProdZ compIdx permG0 h').1.coeff (g, h) =
      if h' = h then f.1.coeff (g, h) else 0 := by
    intro h'
    change (AddMonoidAlgebra.mapDomain (AddMonoidHom.inl G0 (compIdx → ℤ))
      (invGrpProd_slice permG0 f h').1 * AddMonoidAlgebra.single (0, h') 1).coeff (g, h) = _
    conv_lhs => rw [ama_as_sum (invGrpProd_slice permG0 f h').1, ama_mapDomain_finsetSum, Finset.sum_mul]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    have hsing : ∀ g' ∈ (invGrpProd_slice permG0 f h').1.coeff.support,
        (AddMonoidAlgebra.mapDomain (AddMonoidHom.inl G0 (compIdx → ℤ))
          (AddMonoidAlgebra.single g' ((invGrpProd_slice permG0 f h').1.coeff g')) *
          AddMonoidAlgebra.single (0, h') 1).coeff (g, h) =
        if g' = g ∧ h' = h then (invGrpProd_slice permG0 f h').1.coeff g' else 0 := by
      intro g' _
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one]
      change (AddMonoidAlgebra.single (g' + 0, (0 : compIdx → ℤ) + h')
        ((invGrpProd_slice permG0 f h').1.coeff g')).coeff (g, h) = _
      simp only [add_zero, zero_add, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.mk.injEq]
    rw [Finset.sum_congr rfl hsing]
    by_cases hh' : h' = h
    · subst hh'; simp only [and_true, ↓reduceIte]
      by_cases hg : g ∈ (invGrpProd_slice permG0 f h').1.coeff.support
      · rw [Finset.sum_eq_single g]
        · rw [if_pos rfl]; rfl
        · intro g' _ hne; simp [hne]
        · intro hnot; exact absurd hg hnot
      · rw [Finset.sum_eq_zero (fun g' hg' => if_neg (fun heq => by subst heq; exact hg hg'))]
        exact (Finsupp.notMem_support_iff.mp hg).symm
    · simp [hh']
  simp_rw [hterm]
  by_cases hh : h ∈ invGrpProd_hSupp f
  · rw [Finset.sum_eq_single h]
    · simp
    · intro h' _ hne; simp [hne]
    · intro hnot; exact absurd hh hnot
  · rw [Finset.sum_eq_zero (fun h' hh' => if_neg (fun heq => by subst heq; exact hh hh'))]
    by_contra hne
    exact hh (Finset.mem_image.mpr ⟨(g, h), Finsupp.mem_support_iff.mpr hne, rfl⟩)

private def invGrpProd_L {k G0 compIdx : Type} [Field k] [AddCommGroup G0]
    [Fintype compIdx] [DecidableEq compIdx] {n : ℕ}
    (permG0 : Equiv.Perm (Fin n) → (G0 ≃+ G0)) (χ : Multiplicative G0 →* kˣ)
    (D0 : PointDer (invGrpEval permG0 χ)) (c : compIdx → k) :
    InvGrpProdSubalg k G0 compIdx n permG0 →ₗ[k] k :=
  letI : Algebra (InvGrpSubalg k G0 n permG0) k := (invGrpEval permG0 χ).toRingHom.toAlgebra
  letI : IsScalarTower k (InvGrpSubalg k G0 n permG0) k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = invGrpEval permG0 χ (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
  { toFun := fun f =>
      ∑ h ∈ invGrpProd_hSupp f,
        (D0 (invGrpProd_slice permG0 f h) +
          invGrpEval permG0 χ (invGrpProd_slice permG0 f h) * ∑ ρ : compIdx, (h ρ : k) * c ρ)
    map_add' := fun g₁ g₂ => by
      let B := InvGrpProdSubalg k G0 compIdx n permG0
      have hslice_add : ∀ (f₁ f₂ : B) (h : compIdx → ℤ),
          invGrpProd_slice permG0 (f₁ + f₂) h = invGrpProd_slice permG0 f₁ h + invGrpProd_slice permG0 f₂ h := by
        intro f₁ f₂ h; apply Subtype.ext; apply AddMonoidAlgebra.ext; ext g; rfl
      let U := invGrpProd_hSupp (g₁ + g₂) ∪ invGrpProd_hSupp g₁ ∪ invGrpProd_hSupp g₂
      have hsum_eq : ∀ f : B, invGrpProd_hSupp f ⊆ U →
          (∑ h ∈ invGrpProd_hSupp f, (D0 (invGrpProd_slice permG0 f h) +
            invGrpEval permG0 χ (invGrpProd_slice permG0 f h) * ∑ ρ : compIdx, (h ρ : k) * c ρ)) =
          ∑ h ∈ U, (D0 (invGrpProd_slice permG0 f h) +
            invGrpEval permG0 χ (invGrpProd_slice permG0 f h) * ∑ ρ : compIdx, (h ρ : k) * c ρ) :=
        fun f hf => Finset.sum_subset hf fun h _ hh => by
          rw [invGrpProd_slice_zero permG0 f h hh, map_zero, map_zero, zero_mul, add_zero]
      rw [hsum_eq (g₁ + g₂) (Finset.subset_union_left.trans Finset.subset_union_left),
        hsum_eq g₁ (Finset.subset_union_right.trans Finset.subset_union_left),
        hsum_eq g₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [hslice_add, map_add, map_add]; ring
    map_smul' := fun r f => by
      let B := InvGrpProdSubalg k G0 compIdx n permG0
      have hslice_smul : ∀ (r : k) (f : B) (h : compIdx → ℤ),
          invGrpProd_slice permG0 (r • f) h = r • invGrpProd_slice permG0 f h := by
        intro r f h; apply Subtype.ext; apply AddMonoidAlgebra.ext; ext g; rfl
      have hsub : invGrpProd_hSupp (r • f) ⊆ invGrpProd_hSupp f := by
        intro h hh
        rcases Finset.mem_image.mp hh with ⟨p, hp, rfl⟩
        exact Finset.mem_image.mpr ⟨p, Finsupp.support_smul hp, rfl⟩
      rw [Finset.sum_subset hsub (fun h _ hh => by
        rw [invGrpProd_slice_zero permG0 (r • f) h hh, map_zero, map_zero, zero_mul, add_zero]),
        RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [hslice_smul, D0.map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring }

private lemma invGrpProd_L_apply {k G0 compIdx : Type} [Field k] [AddCommGroup G0]
    [Fintype compIdx] [DecidableEq compIdx] {n : ℕ}
    (permG0 : Equiv.Perm (Fin n) → (G0 ≃+ G0)) (χ : Multiplicative G0 →* kˣ)
    (D0 : PointDer (invGrpEval permG0 χ)) (c : compIdx → k)
    (f : InvGrpProdSubalg k G0 compIdx n permG0) :
    invGrpProd_L permG0 χ D0 c f =
      ∑ h ∈ invGrpProd_hSupp f,
        (D0 (invGrpProd_slice permG0 f h) +
          invGrpEval permG0 χ (invGrpProd_slice permG0 f h) * ∑ ρ : compIdx, (h ρ : k) * c ρ) := rfl

private lemma invGrpProd_L_one {k G0 compIdx : Type} [Field k] [AddCommGroup G0]
    [Fintype compIdx] [DecidableEq compIdx] {n : ℕ}
    (permG0 : Equiv.Perm (Fin n) → (G0 ≃+ G0)) (χ : Multiplicative G0 →* kˣ)
    (D0 : PointDer (invGrpEval permG0 χ)) (c : compIdx → k) :
    invGrpProd_L permG0 χ D0 c 1 = 0 := by
  let := Classical.decEq G0
  let B0 := InvGrpSubalg k G0 n permG0
  let B := InvGrpProdSubalg k G0 compIdx n permG0
  let : Algebra B0 k := (invGrpEval permG0 χ).toRingHom.toAlgebra
  let : IsScalarTower k B0 k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = invGrpEval permG0 χ (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
  rw [invGrpProd_L_apply]
  have h1 : invGrpProd_hSupp (1 : B) ⊆ {0} := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨⟨g, h'⟩, hp, rfl⟩
    simp only [OneMemClass.coe_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hp
    have := Finsupp.support_single_subset hp
    simp only [Finset.mem_singleton] at this
    simpa using congr_arg Prod.snd this
  rw [Finset.sum_subset h1 (fun h _ hh => by
    rw [invGrpProd_slice_zero permG0 1 h hh, map_zero, map_zero, zero_mul, add_zero])]
  simp only [Finset.sum_singleton, Pi.zero_apply, Int.cast_zero, zero_mul,
    Finset.sum_const_zero, mul_zero, add_zero]
  have hs1 : invGrpProd_slice permG0 (1 : B) 0 = 1 := by
    apply Subtype.ext; apply AddMonoidAlgebra.ext; ext g
    change (1 : AddMonoidAlgebra k (G0 × (compIdx → ℤ))).coeff (g, 0) =
      (1 : AddMonoidAlgebra k G0).coeff g
    by_cases hg : g = 0 <;> simp [hg, AddMonoidAlgebra.one_def, Finsupp.single_apply, Prod.ext_iff]
  rw [hs1, D0.map_one_eq_zero]

private lemma invGrpProd_L_leibniz {k G0 compIdx : Type} [Field k] [AddCommGroup G0]
    [Fintype compIdx] [DecidableEq compIdx] {n : ℕ}
    (permG0 : Equiv.Perm (Fin n) → (G0 ≃+ G0)) (χ : Multiplicative G0 →* kˣ)
    (D0 : PointDer (invGrpEval permG0 χ)) (c : compIdx → k)
    (f₁ f₂ : InvGrpProdSubalg k G0 compIdx n permG0) :
    invGrpProd_L permG0 χ D0 c (f₁ * f₂) =
      invGrpProdEval compIdx permG0 χ f₁ * invGrpProd_L permG0 χ D0 c f₂ +
      invGrpProdEval compIdx permG0 χ f₂ * invGrpProd_L permG0 χ D0 c f₁ := by
  let := Classical.decEq G0
  let B0 := InvGrpSubalg k G0 n permG0
  let ψ0 : B0 →ₐ[k] k := invGrpEval permG0 χ
  let ψ := invGrpProdEval compIdx permG0 χ
  let : Algebra B0 k := ψ0.toRingHom.toAlgebra
  let : IsScalarTower k B0 k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = ψ0 (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
  have hval_single : ∀ (a : B0) (h : compIdx → ℤ),
      invGrpProd_L permG0 χ D0 c (invGrpProd_ιB0 compIdx permG0 a * invGrpProdZ compIdx permG0 h) =
        D0 a + ψ0 a * ∑ ρ : compIdx, (h ρ : k) * c ρ := by
    intro a h
    rw [invGrpProd_L_apply]
    have hsupp : invGrpProd_hSupp (invGrpProd_ιB0 compIdx permG0 a * invGrpProdZ compIdx permG0 h) ⊆ {h} := by
      intro h' hh'
      rcases Finset.mem_image.mp hh' with ⟨⟨g, h''⟩, hp, rfl⟩
      simp only [Finset.mem_singleton]
      by_contra hne
      apply Finsupp.mem_support_iff.mp hp
      change (AddMonoidAlgebra.mapDomain (AddMonoidHom.inl G0 (compIdx → ℤ)) a.1 *
        AddMonoidAlgebra.single (0, h) 1).coeff (g, h'') = 0
      conv_lhs => rw [ama_as_sum a.1, ama_mapDomain_finsetSum, Finset.sum_mul]
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun g' _ => ?_
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one]
      change (AddMonoidAlgebra.single (g' + 0, (0 : compIdx → ℤ) + h) (a.1.coeff g')).coeff (g, h'') = 0
      simp only [add_zero, zero_add, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.mk.injEq]
      exact if_neg fun ⟨_, heq⟩ => hne heq.symm
    rw [Finset.sum_subset hsupp (fun h' _ hh' => by
      rw [invGrpProd_slice_zero permG0 _ h' hh', map_zero, map_zero, zero_mul, add_zero]),
      Finset.sum_singleton]
    have hsl : invGrpProd_slice permG0 (invGrpProd_ιB0 compIdx permG0 a * invGrpProdZ compIdx permG0 h) h = a := by
      apply Subtype.ext; apply AddMonoidAlgebra.ext; ext g
      change (AddMonoidAlgebra.mapDomain (AddMonoidHom.inl G0 (compIdx → ℤ)) a.1 *
        AddMonoidAlgebra.single (0, h) 1).coeff (g, h) = a.1.coeff g
      conv_lhs => rw [ama_as_sum a.1, ama_mapDomain_finsetSum, Finset.sum_mul]
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      by_cases hg : g ∈ a.1.coeff.support
      · rw [Finset.sum_eq_single g]
        · rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one]
          change (AddMonoidAlgebra.single (g + 0, (0 : compIdx → ℤ) + h) (a.1.coeff g)).coeff (g, h) = a.1.coeff g
          simp
        · intro g' _ hne
          rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one]
          change (AddMonoidAlgebra.single (g' + 0, (0 : compIdx → ℤ) + h) (a.1.coeff g')).coeff (g, h) = 0
          simp only [add_zero, zero_add, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.mk.injEq]
          exact if_neg fun ⟨heq, _⟩ => hne heq
        · intro hnot; exact absurd hg hnot
      · rw [Finset.sum_eq_zero fun g' hg' => ?_, Finsupp.notMem_support_iff.mp hg]
        rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one]
        change (AddMonoidAlgebra.single (g' + 0, (0 : compIdx → ℤ) + h) (a.1.coeff g')).coeff (g, h) = 0
        simp only [add_zero, zero_add, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.mk.injEq]
        exact if_neg fun ⟨heq, _⟩ => by subst heq; exact hg hg'
    rw [hsl]
  have hψ_single : ∀ (a : B0) (h : compIdx → ℤ),
      ψ (invGrpProd_ιB0 compIdx permG0 a * invGrpProdZ compIdx permG0 h) = ψ0 a := fun a h => by
    rw [map_mul, invGrpProdEval_ιB0, invGrpProdEval_Z, mul_one]
  conv_lhs => rw [invGrpProd_decomp permG0 f₁, invGrpProd_decomp permG0 f₂, Finset.sum_mul]
  rw [map_sum]
  have hψ1 : ψ f₁ = ∑ h₁ ∈ invGrpProd_hSupp f₁, ψ0 (invGrpProd_slice permG0 f₁ h₁) := by
    conv_lhs => rw [invGrpProd_decomp permG0 f₁]; rw [map_sum]
    exact Finset.sum_congr rfl fun h₁ _ => hψ_single _ _
  have hψ2 : ψ f₂ = ∑ h₂ ∈ invGrpProd_hSupp f₂, ψ0 (invGrpProd_slice permG0 f₂ h₂) := by
    conv_lhs => rw [invGrpProd_decomp permG0 f₂]; rw [map_sum]
    exact Finset.sum_congr rfl fun h₂ _ => hψ_single _ _
  have hL1 : invGrpProd_L permG0 χ D0 c f₁ = ∑ h₁ ∈ invGrpProd_hSupp f₁,
      (D0 (invGrpProd_slice permG0 f₁ h₁) +
        ψ0 (invGrpProd_slice permG0 f₁ h₁) * ∑ ρ : compIdx, (h₁ ρ : k) * c ρ) := rfl
  have hL2 : invGrpProd_L permG0 χ D0 c f₂ = ∑ h₂ ∈ invGrpProd_hSupp f₂,
      (D0 (invGrpProd_slice permG0 f₂ h₂) +
        ψ0 (invGrpProd_slice permG0 f₂ h₂) * ∑ ρ : compIdx, (h₂ ρ : k) * c ρ) := rfl
  rw [hψ1, hψ2, hL1, hL2, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [Finset.mul_sum, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  have hprod : (invGrpProd_ιB0 compIdx permG0 (invGrpProd_slice permG0 f₁ h₁) * invGrpProdZ compIdx permG0 h₁) *
      (invGrpProd_ιB0 compIdx permG0 (invGrpProd_slice permG0 f₂ h₂) * invGrpProdZ compIdx permG0 h₂) =
      invGrpProd_ιB0 compIdx permG0 (invGrpProd_slice permG0 f₁ h₁ * invGrpProd_slice permG0 f₂ h₂) *
      invGrpProdZ compIdx permG0 (h₁ + h₂) := by
    rw [mul_assoc, mul_left_comm (invGrpProdZ compIdx permG0 h₁), ← mul_assoc, ← map_mul]
    congr 1; apply Subtype.ext
    change AddMonoidAlgebra.single (0, h₁) 1 * AddMonoidAlgebra.single (0, h₂) 1 =
      AddMonoidAlgebra.single (0, h₁ + h₂) 1
    rw [AddMonoidAlgebra.single_mul_single, one_mul]; simp
  rw [hprod, hval_single (invGrpProd_slice permG0 f₁ h₁ * invGrpProd_slice permG0 f₂ h₂) (h₁ + h₂),
    D0.leibniz, map_mul]
  have hsum_add : (∑ ρ : compIdx, (((h₁ + h₂) ρ : ℤ) : k) * c ρ) =
      (∑ ρ : compIdx, (h₁ ρ : k) * c ρ) + (∑ ρ : compIdx, (h₂ ρ : k) * c ρ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp [Pi.add_apply, add_mul]
  rw [hsum_add]
  change (ψ0 (invGrpProd_slice permG0 f₁ h₁) * D0 (invGrpProd_slice permG0 f₂ h₂) +
    ψ0 (invGrpProd_slice permG0 f₂ h₂) * D0 (invGrpProd_slice permG0 f₁ h₁)) +
    ψ0 (invGrpProd_slice permG0 f₁ h₁) * ψ0 (invGrpProd_slice permG0 f₂ h₂) * _ = _
  ring

private def invGrpProd_fromPair {k G0 compIdx : Type} [Field k] [AddCommGroup G0]
    [Fintype compIdx] [DecidableEq compIdx] {n : ℕ}
    (permG0 : Equiv.Perm (Fin n) → (G0 ≃+ G0)) (χ : Multiplicative G0 →* kˣ) :
    (PointDer (invGrpEval permG0 χ) × (compIdx → k)) →ₗ[k]
      PointDer (invGrpProdEval compIdx permG0 χ) :=
  letI : Algebra (InvGrpSubalg k G0 n permG0) k := (invGrpEval permG0 χ).toRingHom.toAlgebra
  letI : IsScalarTower k (InvGrpSubalg k G0 n permG0) k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = invGrpEval permG0 χ (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
  letI : Algebra (InvGrpProdSubalg k G0 compIdx n permG0) k :=
    (invGrpProdEval compIdx permG0 χ).toRingHom.toAlgebra
  letI : IsScalarTower k (InvGrpProdSubalg k G0 compIdx n permG0) k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = invGrpProdEval compIdx permG0 χ (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
  { toFun := fun ⟨D0, c⟩ =>
      { toFun := fun f => invGrpProd_L permG0 χ D0 c f
        map_add' := (invGrpProd_L permG0 χ D0 c).map_add
        map_smul' := (invGrpProd_L permG0 χ D0 c).map_smul
        map_one_eq_zero' := invGrpProd_L_one permG0 χ D0 c
        leibniz' := fun f₁ f₂ => invGrpProd_L_leibniz permG0 χ D0 c f₁ f₂ }
    map_add' := fun ⟨D₁, c₁⟩ ⟨D₂, c₂⟩ => by
      ext f
      change invGrpProd_L permG0 χ (D₁ + D₂) (c₁ + c₂) f =
        invGrpProd_L permG0 χ D₁ c₁ f + invGrpProd_L permG0 χ D₂ c₂ f
      rw [invGrpProd_L_apply, invGrpProd_L_apply, invGrpProd_L_apply]
      simp only [Derivation.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp_rw [mul_add, Finset.sum_add_distrib]; ring
    map_smul' := fun r ⟨D, c⟩ => by
      ext f
      change invGrpProd_L permG0 χ (r • D) (r • c) f = r * invGrpProd_L permG0 χ D c f
      rw [invGrpProd_L_apply, invGrpProd_L_apply]
      simp only [Derivation.smul_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hsm : ∑ ρ : compIdx, (h ρ : k) * (r * c ρ) = r * ∑ ρ : compIdx, (h ρ : k) * c ρ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hsm]; ring }

private lemma invGrpProd_fromPair_apply {k G0 compIdx : Type} [Field k] [AddCommGroup G0]
    [Fintype compIdx] [DecidableEq compIdx] {n : ℕ}
    (permG0 : Equiv.Perm (Fin n) → (G0 ≃+ G0)) (χ : Multiplicative G0 →* kˣ)
    (p : PointDer (invGrpEval permG0 χ) × (compIdx → k))
    (f : InvGrpProdSubalg k G0 compIdx n permG0) :
    invGrpProd_fromPair permG0 χ p f = invGrpProd_L permG0 χ p.1 p.2 f := rfl

private lemma invGrpProd_der_Z {k G0 compIdx : Type} [Field k] [AddCommGroup G0]
    [Fintype compIdx] [DecidableEq compIdx] {n : ℕ}
    (permG0 : Equiv.Perm (Fin n) → (G0 ≃+ G0)) (χ : Multiplicative G0 →* kˣ)
    (D : PointDer (invGrpProdEval compIdx permG0 χ)) (h : compIdx → ℤ) :
    D (invGrpProdZ compIdx permG0 h) =
      ∑ ρ : compIdx, (h ρ : k) * D (invGrpProdZ compIdx permG0 (Pi.single ρ 1)) := by
  let B := InvGrpProdSubalg k G0 compIdx n permG0
  let ψ : B →ₐ[k] k := invGrpProdEval compIdx permG0 χ
  let : Algebra B k := ψ.toRingHom.toAlgebra
  let : IsScalarTower k B k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = ψ (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
  let zComp : compIdx → B := fun ρ => invGrpProdZ compIdx permG0 (Pi.single ρ 1)
  let zCompInv : compIdx → B := fun ρ => invGrpProdZ compIdx permG0 (Pi.single ρ (-1))
  have hZ_eq : invGrpProdZ compIdx permG0 h = ∏ ρ : compIdx,
      if 0 ≤ h ρ then (zComp ρ) ^ (h ρ).toNat else (zCompInv ρ) ^ (-h ρ).toNat := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_finsetProd]
    have hterm : ∀ ρ : compIdx,
        (if 0 ≤ h ρ then (zComp ρ) ^ (h ρ).toNat else (zCompInv ρ) ^ (-h ρ).toNat).1 =
        AddMonoidAlgebra.single ((0 : G0), Pi.single ρ (h ρ)) (1 : k) := fun ρ => by
      split_ifs with hpos
      · rw [SubmonoidClass.coe_pow]; simp only [zComp, invGrpProdZ, ama_single_pow]
        congr 1; refine Prod.ext (by simp) (funext fun ρ' => ?_)
        by_cases h' : ρ' = ρ <;> simp [h', Int.toNat_of_nonneg hpos]
      · rw [SubmonoidClass.coe_pow]; simp only [zCompInv, invGrpProdZ, ama_single_pow]
        congr 1; refine Prod.ext (by simp) (funext fun ρ' => ?_)
        by_cases h' : ρ' = ρ
        · subst h'; simp; omega
        · simp [h']
    simp_rw [hterm]
    rw [ama_prod_single]
    refine congr_arg (fun d => AddMonoidAlgebra.single d (1 : k)) ?_
    apply Prod.ext
    · change (0 : G0) = (∑ ρ : compIdx, ((0 : G0), Pi.single ρ (h ρ))).1
      rw [Prod.fst_sum]; simp
    · ext ρ
      change h ρ = (∑ ρ' : compIdx, ((0 : G0), Pi.single ρ' (h ρ'))).2 ρ
      rw [Prod.snd_sum, Finset.sum_apply, Finset.sum_eq_single ρ]
      · simp
      · intro ρ' _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro hnot; exact absurd (Finset.mem_univ ρ) hnot
  have hD_zInv : ∀ ρ : compIdx, D (zCompInv ρ) = -D (zComp ρ) := by
    intro ρ
    have h1 : zComp ρ * zCompInv ρ = 1 := by
      apply Subtype.ext
      change AddMonoidAlgebra.single (0, Pi.single ρ 1) 1 *
        AddMonoidAlgebra.single (0, Pi.single ρ (-1)) 1 = 1
      rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.one_def]
      congr 1; apply Prod.ext (by simp)
      ext ρ'; by_cases h' : ρ' = ρ <;> simp [h']
    have h0 := congr_arg D h1
    rw [D.map_one_eq_zero, D.leibniz] at h0
    have hψz1 : ψ (zComp ρ) = 1 := invGrpProdEval_Z compIdx permG0 χ _
    have hψz2 : ψ (zCompInv ρ) = 1 := invGrpProdEval_Z compIdx permG0 χ _
    change ψ (zComp ρ) * D (zCompInv ρ) + ψ (zCompInv ρ) * D (zComp ρ) = 0 at h0
    rw [hψz1, hψz2, one_mul, one_mul] at h0
    linear_combination h0
  rw [hZ_eq]
  have hsub : ∀ S : Finset compIdx,
      D (∏ ρ ∈ S, if 0 ≤ h ρ then (zComp ρ) ^ (h ρ).toNat else (zCompInv ρ) ^ (-h ρ).toNat) =
      ∑ ρ ∈ S, (h ρ : k) * D (zComp ρ) := by
    intro S; induction S using Finset.induction_on with
    | empty => simp [D.map_one_eq_zero]
    | @insert ρ S hρ ih =>
      rw [Finset.prod_insert hρ, Finset.sum_insert hρ, D.leibniz, ih]
      have hψ_fac : ∀ ρ' : compIdx,
          ψ (if 0 ≤ h ρ' then (zComp ρ') ^ (h ρ').toNat else (zCompInv ρ') ^ (-h ρ').toNat) = 1 := by
        intro ρ'; split_ifs <;> rw [map_pow, invGrpProdEval_Z, one_pow]
      have hψ_prod : ψ (∏ ρ' ∈ S, if 0 ≤ h ρ' then (zComp ρ') ^ (h ρ').toNat else (zCompInv ρ') ^ (-h ρ').toNat) = 1 := by
        rw [map_prod]; exact Finset.prod_eq_one fun ρ' _ => hψ_fac ρ'
      have hD_pow : ∀ (x : B) (N : ℕ), ψ x = 1 → D (x ^ N) = (N : k) * D x := by
        intro x N hx; induction N with
        | zero => simp [D.map_one_eq_zero]
        | succ N ihN =>
          rw [pow_succ, D.leibniz, ihN]
          change ψ (x ^ N) * D x + ψ x * ((N : k) * D x) = _
          rw [map_pow, hx, one_pow, one_mul, one_mul, Nat.cast_succ]; ring
      change ψ _ * (∑ ρ' ∈ S, (h ρ' : k) * D (zComp ρ')) + ψ _ * D _ = _
      rw [hψ_fac ρ, hψ_prod, one_mul, one_mul, add_comm]
      congr 1
      by_cases hpos : 0 ≤ h ρ
      · rw [if_pos hpos, hD_pow (zComp ρ) (h ρ).toNat (invGrpProdEval_Z _ _ _ _)]
        have hc : ((h ρ).toNat : k) = (h ρ : k) := by
          rw [← Int.cast_natCast (h ρ).toNat, Int.toNat_of_nonneg hpos]
        rw [hc]
      · rw [if_neg hpos, hD_pow (zCompInv ρ) (-h ρ).toNat (invGrpProdEval_Z _ _ _ _), hD_zInv ρ]
        have hneg : 0 ≤ -h ρ := by omega
        have hc : ((-h ρ).toNat : k) = -(h ρ : k) := by
          rw [← Int.cast_natCast (-h ρ).toNat, Int.toNat_of_nonneg hneg, Int.cast_neg]
        rw [hc]; ring
  exact hsub Finset.univ

private lemma pointDer_invGrpProd_equiv (k G0 compIdx : Type) [Field k] [AddCommGroup G0]
    [Fintype compIdx] [DecidableEq compIdx] (n : ℕ)
    (permG0 : Equiv.Perm (Fin n) → (G0 ≃+ G0)) (χ : Multiplicative G0 →* kˣ) :
    Nonempty (PointDer (invGrpProdEval compIdx permG0 χ) ≃ₗ[k]
      (PointDer (invGrpEval permG0 χ) × (compIdx → k))) := by
  let := Classical.decEq G0
  let B0 := InvGrpSubalg k G0 n permG0
  let B := InvGrpProdSubalg k G0 compIdx n permG0
  let ψ0 : B0 →ₐ[k] k := invGrpEval permG0 χ
  let ψ : B →ₐ[k] k := invGrpProdEval compIdx permG0 χ
  let : Algebra B0 k := ψ0.toRingHom.toAlgebra
  let : IsScalarTower k B0 k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = ψ0 (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
  let : Algebra B k := ψ.toRingHom.toAlgebra
  let : IsScalarTower k B k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = ψ (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
  let ιB0 := invGrpProd_ιB0 (k := k) compIdx permG0
  let zComp : compIdx → B := fun ρ => invGrpProdZ compIdx permG0 (Pi.single ρ 1)
  let toPair : Derivation k B k →ₗ[k] (Derivation k B0 k × (compIdx → k)) :=
    { toFun := fun D =>
        ({ toFun := fun a => D (ιB0 a)
           map_add' := fun a₁ a₂ => by simp [map_add]
           map_smul' := fun c a => by simp [map_smul]
           map_one_eq_zero' := by change D (ιB0 1) = 0; rw [map_one, D.map_one_eq_zero]
           leibniz' := fun a₁ a₂ => by
             change D (ιB0 (a₁ * a₂)) = ψ0 a₁ * D (ιB0 a₂) + ψ0 a₂ * D (ιB0 a₁)
             rw [map_mul, D.leibniz]
             change ψ (ιB0 a₁) * D (ιB0 a₂) + ψ (ιB0 a₂) * D (ιB0 a₁) = _
             rw [invGrpProdEval_ιB0, invGrpProdEval_ιB0] },
         fun ρ => D (zComp ρ))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let fromPair : (Derivation k B0 k × (compIdx → k)) →ₗ[k] Derivation k B k :=
    invGrpProd_fromPair permG0 χ
  have hleft : Function.LeftInverse fromPair toPair := by
    intro D; ext f
    refine (invGrpProd_fromPair_apply permG0 χ (toPair D) f).trans ?_
    rw [invGrpProd_L_apply]
    conv_rhs => rw [invGrpProd_decomp permG0 f]
    rw [map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    let a : B0 := invGrpProd_slice permG0 f h
    let Z : B := invGrpProdZ compIdx permG0 h
    have hleib : D (ιB0 a * Z) = ψ (ιB0 a) * D Z + ψ Z * D (ιB0 a) := D.leibniz (ιB0 a) Z
    have hψι : ψ (ιB0 a) = ψ0 a := invGrpProdEval_ιB0 compIdx permG0 χ a
    have hψZ : ψ Z = 1 := invGrpProdEval_Z compIdx permG0 χ h
    have hD_Z : D Z = ∑ ρ : compIdx, (h ρ : k) * D (zComp ρ) := invGrpProd_der_Z permG0 χ D h
    change D (ιB0 a) + ψ0 a * ∑ ρ : compIdx, (h ρ : k) * D (zComp ρ) = D (ιB0 a * Z)
    rw [hleib, hψι, hψZ, hD_Z, one_mul]; ring
  have hright : Function.RightInverse fromPair toPair := by
    rintro ⟨D0, c⟩
    apply Prod.ext
    · ext a
      refine (invGrpProd_fromPair_apply permG0 χ (D0, c) (ιB0 a)).trans ?_
      rw [invGrpProd_L_apply]
      have hsupp : invGrpProd_hSupp (ιB0 a) ⊆ {0} := by
        intro h hh
        rcases Finset.mem_image.mp hh with ⟨⟨g, h'⟩, hp, rfl⟩
        simp only [Finset.mem_singleton]
        by_contra hne
        apply Finsupp.mem_support_iff.mp hp
        change (AddMonoidAlgebra.mapDomain (AddMonoidHom.inl G0 (compIdx → ℤ)) a.1).coeff (g, h') = 0
        conv_lhs => rw [ama_as_sum a.1, ama_mapDomain_finsetSum]
        rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun g' _ => ?_
        rw [AddMonoidAlgebra.mapDomain_single]
        change (AddMonoidAlgebra.single (g', (0 : compIdx → ℤ)) (a.1.coeff g')).coeff (g, h') = 0
        simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.mk.injEq]
        exact if_neg fun ⟨_, heq⟩ => hne heq.symm
      rw [Finset.sum_subset hsupp (fun h _ hh => by
        rw [invGrpProd_slice_zero permG0 _ h hh, map_zero, map_zero, zero_mul, add_zero]),
        Finset.sum_singleton]
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
      have hs0 : invGrpProd_slice permG0 (ιB0 a) 0 = a := by
        apply Subtype.ext; apply AddMonoidAlgebra.ext; ext g
        change (AddMonoidAlgebra.mapDomain (AddMonoidHom.inl G0 (compIdx → ℤ)) a.1).coeff (g, 0) = a.1.coeff g
        conv_lhs => rw [ama_as_sum a.1, ama_mapDomain_finsetSum]
        rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        by_cases hg : g ∈ a.1.coeff.support
        · rw [Finset.sum_eq_single g]
          · rw [AddMonoidAlgebra.mapDomain_single]; simp
          · intro g' _ hne
            rw [AddMonoidAlgebra.mapDomain_single]
            change (AddMonoidAlgebra.single (g', (0 : compIdx → ℤ)) (a.1.coeff g')).coeff (g, 0) = 0
            simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.mk.injEq]
            exact if_neg fun ⟨heq, _⟩ => hne heq
          · intro hnot; exact absurd hg hnot
        · rw [Finset.sum_eq_zero fun g' hg' => ?_, Finsupp.notMem_support_iff.mp hg]
          rw [AddMonoidAlgebra.mapDomain_single]
          change (AddMonoidAlgebra.single (g', (0 : compIdx → ℤ)) (a.1.coeff g')).coeff (g, 0) = 0
          simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.mk.injEq]
          exact if_neg fun ⟨heq, _⟩ => by subst heq; exact hg hg'
      rw [hs0]
    · ext ρ
      refine (invGrpProd_fromPair_apply permG0 χ (D0, c) (zComp ρ)).trans ?_
      rw [invGrpProd_L_apply]
      have hsupp : invGrpProd_hSupp (zComp ρ) ⊆ {Pi.single ρ 1} := by
        intro h hh
        rcases Finset.mem_image.mp hh with ⟨p, hp, rfl⟩
        simp only [zComp, invGrpProdZ, AddMonoidAlgebra.coeff_single] at hp
        have := Finsupp.support_single_subset hp
        simp only [Finset.mem_singleton] at this ⊢
        rw [this]
      rw [Finset.sum_subset hsupp (fun h _ hh => by
        rw [invGrpProd_slice_zero permG0 _ h hh, map_zero, map_zero, zero_mul, add_zero]),
        Finset.sum_singleton]
      have hs1 : invGrpProd_slice permG0 (zComp ρ) (Pi.single ρ 1) = 1 := by
        apply Subtype.ext; apply AddMonoidAlgebra.ext; ext g
        change (AddMonoidAlgebra.single (0, Pi.single ρ 1) (1 : k)).coeff (g, Pi.single ρ 1) =
          (1 : AddMonoidAlgebra k G0).coeff g
        by_cases hg : g = 0 <;> simp [hg, AddMonoidAlgebra.one_def, Prod.ext_iff]
      rw [hs1, D0.map_one_eq_zero, map_one, zero_add, one_mul, Finset.sum_eq_single ρ]
      · simp
      · intro ρ' _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact absurd (Finset.mem_univ ρ) hnot
  exact ⟨LinearEquiv.ofLinear toPair fromPair
    (LinearMap.ext fun x => hright x) (LinearMap.ext fun D => hleft D)⟩

private def pointDerFinrank {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (φ : A →ₐ[k] k) : ℕ :=
  letI : Algebra A k := φ.toRingHom.toAlgebra
  letI : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = φ (algebraMap k A r); rw [AlgHom.commutes]; rfl)
  Module.finrank k (Derivation k A k)

private def pointDerFinite {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (φ : A →ₐ[k] k) : Prop :=
  letI : Algebra A k := φ.toRingHom.toAlgebra
  letI : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = φ (algebraMap k A r); rw [AlgHom.commutes]; rfl)
  Module.Finite k (Derivation k A k)

private lemma pointDerFinrank_of_algEquiv {k A B : Type} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (φ : B →ₐ[k] k) :
    (pointDerFinite (φ.comp e.toAlgHom) → pointDerFinite φ) ∧
      pointDerFinrank φ = pointDerFinrank (φ.comp e.toAlgHom) := by
  let : Algebra B k := φ.toRingHom.toAlgebra
  let : IsScalarTower k B k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = φ (algebraMap k B r); rw [AlgHom.commutes]; rfl)
  let : Algebra A k := (φ.comp e.toAlgHom).toRingHom.toAlgebra
  let : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = (φ.comp e.toAlgHom) (algebraMap k A r); rw [AlgHom.commutes]; rfl)
  let eqv := pointDerEquivOfAlgEquiv e φ
  exact ⟨fun h => by have : Module.Finite k (Derivation k A k) := h; exact Module.Finite.equiv eqv.symm,
    LinearEquiv.finrank_eq eqv⟩

private lemma pointDerFinrank_of_awayAlg {k A B : Type} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (ι : A →ₐ[k] B) (s : A)
    (hloc : letI : Algebra A B := ι.toRingHom.toAlgebra; IsLocalization.Away s B)
    (φB : B →ₐ[k] k) :
    (pointDerFinite (φB.comp ι) → pointDerFinite φB) ∧
      pointDerFinrank φB = pointDerFinrank (φB.comp ι) := by
  let : Algebra B k := φB.toRingHom.toAlgebra
  let : IsScalarTower k B k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = φB (algebraMap k B r); rw [AlgHom.commutes]; rfl)
  let : Algebra A k := (φB.comp ι).toRingHom.toAlgebra
  let : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = (φB.comp ι) (algebraMap k A r); rw [AlgHom.commutes]; rfl)
  let eqv := pointDerEquivAwayAlg ι s hloc φB
  exact ⟨fun h => by have : Module.Finite k (Derivation k A k) := h; exact Module.Finite.equiv eqv.symm,
    LinearEquiv.finrank_eq eqv⟩

private lemma pointDerFinrank_le_of_prod_ker {k A M V : Type} [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module.Finite k M] [AddCommGroup V] [Module k V] [Module.Finite k V]
    (φ : A →ₐ[k] k) (f : M × V → V)
    (hf_add : ∀ x y, f (x + y) = f x + f y) (hf_smul : ∀ (r : k) x, f (r • x) = r • f x)
    (hf_surj : Function.Surjective f)
    (g : (letI : Algebra A k := φ.toRingHom.toAlgebra
          letI : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq (fun r => by
            change r = φ (algebraMap k A r); rw [AlgHom.commutes]; rfl)
          Derivation k A k) → M × V)
    (hg_add : ∀ x y, g (x + y) = g x + g y) (hg_smul : ∀ (r : k) x, g (r • x) = r • g x)
    (hg_inj : Function.Injective g) (hg_ker : ∀ D, f (g D) = 0) :
    pointDerFinrank φ ≤ Module.finrank k M := by
  let : Algebra A k := φ.toRingHom.toAlgebra
  let : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = φ (algebraMap k A r); rw [AlgHom.commutes]; rfl)
  let L : M × V →ₗ[k] V := { toFun := f, map_add' := hf_add, map_smul' := hf_smul }
  let G : Derivation k A k →ₗ[k] LinearMap.ker L :=
    { toFun := fun D => ⟨g D, LinearMap.mem_ker.mpr (hg_ker D)⟩
      map_add' := fun x y => Subtype.ext (hg_add x y)
      map_smul' := fun r x => Subtype.ext (hg_smul r x) }
  have hG_inj : Function.Injective G := fun x y h => hg_inj (congr_arg Subtype.val h)
  have hker := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top k V, Module.finrank_prod] at hker
  have hle : Module.finrank k (LinearMap.ker L) = Module.finrank k M := by omega
  rw [← hle]
  exact LinearMap.finrank_le_finrank_of_injective hG_inj

private lemma pointDerFinrank_of_equiv_prod_pi {k A₁ A₂ ι : Type} [Field k]
    [CommRing A₁] [Algebra k A₁] [CommRing A₂] [Algebra k A₂] [Fintype ι]
    (φ₁ : A₁ →ₐ[k] k) (φ₂ : A₂ →ₐ[k] k)
    (e : PointDer φ₁ ≃ₗ[k] (PointDer φ₂ × (ι → k)))
    (hfin : pointDerFinite φ₁) :
    pointDerFinite φ₂ ∧ pointDerFinrank φ₁ = pointDerFinrank φ₂ + Fintype.card ι := by
  have : Module.Finite k (PointDer φ₁) := hfin
  have : Module.Finite k (PointDer φ₂ × (ι → k)) := Module.Finite.equiv e
  have hfin2 : Module.Finite k (PointDer φ₂) :=
    Module.Finite.of_surjective (LinearMap.fst k (PointDer φ₂) (ι → k)) Prod.fst_surjective
  refine ⟨hfin2, ?_⟩
  change Module.finrank k (PointDer φ₁) = Module.finrank k (PointDer φ₂) + Fintype.card ι
  exact (LinearEquiv.finrank_eq e).trans (by rw [Module.finrank_prod, Module.finrank_pi])

private lemma pointDerFinrank_invGrpProd (k G0 compIdx : Type) [Field k] [AddCommGroup G0]
    [Fintype compIdx] [DecidableEq compIdx] (n : ℕ)
    (permG0 : Equiv.Perm (Fin n) → (G0 ≃+ G0)) (χ : Multiplicative G0 →* kˣ)
    (hfin : pointDerFinite (invGrpProdEval compIdx permG0 χ)) :
    pointDerFinite (invGrpEval permG0 χ) ∧
      pointDerFinrank (invGrpProdEval compIdx permG0 χ) =
        pointDerFinrank (invGrpEval permG0 χ) + Fintype.card compIdx := by
  obtain ⟨e⟩ := pointDer_invGrpProd_equiv k G0 compIdx n permG0 χ
  exact pointDerFinrank_of_equiv_prod_pi _ _ e hfin

private abbrev G0Type (m u : ℕ) (a : Fin m → ℤ) (n : ℕ) : Type :=
  TorsionShift m a n × (Fin n → Fin u → ℤ)

private def permG0Type (m u : ℕ) (a : Fin m → ℤ) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    G0Type m u a n ≃+ G0Type m u a n where
  toFun := fun p => (⟨fun i => p.1.1 (σ⁻¹ i), fun i₁ i₂ j => p.1.2 (σ⁻¹ i₁) (σ⁻¹ i₂) j⟩,
    fun i => p.2 (σ⁻¹ i))
  invFun := fun p => (⟨fun i => p.1.1 (σ i), fun i₁ i₂ j => p.1.2 (σ i₁) (σ i₂) j⟩,
    fun i => p.2 (σ i))
  left_inv := fun ⟨⟨_, _⟩, _⟩ => Prod.ext (Subtype.ext (funext fun _ => by simp)) (funext fun _ => by simp)
  right_inv := fun ⟨⟨_, _⟩, _⟩ => Prod.ext (Subtype.ext (funext fun _ => by simp)) (funext fun _ => by simp)
  map_add' := fun _ _ => rfl

private abbrev B0Alg (k : Type) [CommRing k] (m u : ℕ) (a : Fin m → ℤ) (n : ℕ) :
    Subalgebra k (AddMonoidAlgebra k (G0Type m u a n)) :=
  InvGrpSubalg k (G0Type m u a n) n (permG0Type m u a n)

private def b0_e2 (m u : ℕ) (hmu : m + u = 2) : Fin m ⊕ Fin u ≃ Fin 2 :=
  (Equiv.sumCongr (Equiv.refl (Fin m)) (Equiv.refl (Fin u))).trans
    (Fintype.equivFinOfCardEq (by simp [hmu]))

private def b0_embTorus (m u : ℕ) (hmu : m + u = 2) (a : Fin m → ℤ) (n : ℕ) :
    (Fin n → Fin 2 → ℤ) →+ G0Type m u a n where
  toFun := fun x =>
    (⟨fun i j => a j * x i (b0_e2 m u hmu (Sum.inl j)), fun i₁ i₂ j =>
        ⟨x i₁ (b0_e2 m u hmu (Sum.inl j)) - x i₂ (b0_e2 m u hmu (Sum.inl j)), by ring⟩⟩,
     fun i l => x i (b0_e2 m u hmu (Sum.inr l)))
  map_zero' := Prod.ext (Subtype.ext (funext fun _ => funext fun _ => by simp))
    (funext fun _ => funext fun _ => rfl)
  map_add' := fun x y => Prod.ext (Subtype.ext (funext fun i => funext fun j => by
    simp [mul_add])) (funext fun _ => funext fun _ => rfl)

private lemma b0_embTorus_inj (m u : ℕ) (hmu : m + u = 2) (a : Fin m → ℤ)
    (ha_ne : ∀ j, a j ≠ 0) (n : ℕ) : Function.Injective (b0_embTorus m u hmu a n) := by
  intro x y hxy
  ext i q
  cases hq : (b0_e2 m u hmu).symm q with
  | inl j =>
    have hq' : q = b0_e2 m u hmu (Sum.inl j) := by rw [← hq, (b0_e2 m u hmu).apply_symm_apply]
    rw [hq']
    have h1 := congr_fun (congr_fun (congr_arg Subtype.val (congr_arg Prod.fst hxy)) i) j
    exact mul_left_cancel₀ (ha_ne j) h1
  | inr l =>
    have hq' : q = b0_e2 m u hmu (Sum.inr l) := by rw [← hq, (b0_e2 m u hmu).apply_symm_apply]
    rw [hq']
    exact congr_fun (congr_fun (congr_arg Prod.snd hxy) i) l

private def b0_ιR0 (k : Type) [CommRing k] (m u : ℕ) (hmu : m + u = 2) (a : Fin m → ℤ) (n : ℕ) :
    InvTorusSubalg k n →ₐ[k] B0Alg k m u a n where
  toFun := fun f => ⟨AddMonoidAlgebra.mapDomainAlgHom k k (b0_embTorus m u hmu a n) f.1, fun σ hσ => by
    have hcomm : (AddMonoidAlgebra.domCongr k k (permG0Type m u a n σ)).toAlgHom.comp
        (AddMonoidAlgebra.mapDomainAlgHom k k (b0_embTorus m u hmu a n)) =
        (AddMonoidAlgebra.mapDomainAlgHom k k (b0_embTorus m u hmu a n)).comp
        (permTorusRing k n σ).toAlgHom := by
      apply ama_algHom_ext; intro x
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single, permTorusRing, AddMonoidAlgebra.domCongr_single]
      rfl
    change ((AddMonoidAlgebra.domCongr k k (permG0Type m u a n σ)).toAlgHom.comp
      (AddMonoidAlgebra.mapDomainAlgHom k k (b0_embTorus m u hmu a n))) f.1 = _
    rw [hcomm, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, f.2 σ hσ]⟩
  map_one' := by ext1; exact map_one _
  map_mul' := fun _ _ => by ext1; exact map_mul _ _ _
  map_zero' := by ext1; exact map_zero _
  map_add' := fun _ _ => by ext1; exact map_add _ _ _
  commutes' := fun c => by ext1; exact AlgHom.commutes _ c

private def b0_Y_vec (m u : ℕ) (a : Fin m → ℤ) (n : ℕ) (j : Fin m) : G0Type m u a n :=
  (⟨fun _ => Pi.single j 1, fun _ _ _ => by simp⟩, 0)

private def b0_Y_gen (k : Type) [CommRing k] (m u : ℕ) (a : Fin m → ℤ) (n : ℕ) (j : Fin m) :
    B0Alg k m u a n :=
  ⟨AddMonoidAlgebra.single (b0_Y_vec m u a n j) 1, fun σ _ => by
    simp only [AddMonoidAlgebra.domCongr_single]
    exact congr_arg (fun d => AddMonoidAlgebra.single d (1 : k)) rfl⟩

private def b0_u_vec (m u : ℕ) (hmu : m + u = 2) (a : Fin m → ℤ) (n : ℕ) (j : Fin m) :
    Fin n → Fin 2 → ℤ :=
  fun _ => Pi.single (b0_e2 m u hmu (Sum.inl j)) (a j).sign

private def b0_u_elt (k : Type) [CommRing k] (m u : ℕ) (hmu : m + u = 2) (a : Fin m → ℤ) (n : ℕ)
    (j : Fin m) : InvTorusSubalg k n :=
  ⟨AddMonoidAlgebra.single (b0_u_vec m u hmu a n j) 1, fun σ _ => by
    simp only [permTorusRing, AddMonoidAlgebra.domCongr_single]
    exact congr_arg (fun d => AddMonoidAlgebra.single d (1 : k)) rfl⟩

private lemma b0_sign_sq {z : ℤ} (hz : z ≠ 0) : z.sign * z.sign = 1 := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact absurd rfl hz
    | succ n => simp [Int.sign]
  | negSucc n => simp [Int.sign]

private lemma b0_Y_pow (k : Type) [CommRing k] (m u : ℕ) (hmu : m + u = 2) (a : Fin m → ℤ)
    (ha_ne : ∀ j, a j ≠ 0) (n : ℕ) (j : Fin m) :
    (b0_Y_gen k m u a n j) ^ (a j).natAbs = b0_ιR0 k m u hmu a n (b0_u_elt k m u hmu a n j) := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  change (AddMonoidAlgebra.single (b0_Y_vec m u a n j) (1 : k)) ^ (a j).natAbs =
    AddMonoidAlgebra.mapDomain (b0_embTorus m u hmu a n)
      (AddMonoidAlgebra.single (b0_u_vec m u hmu a n j) 1)
  rw [ama_single_pow, AddMonoidAlgebra.mapDomain_single]
  refine congr_arg (fun d => AddMonoidAlgebra.single d (1 : k)) ?_
  apply Prod.ext
  · apply Subtype.ext; ext i j'
    change ((a j).natAbs : ℤ) * ((Pi.single j (1 : ℤ) : Fin m → ℤ) j') =
      a j' * ((Pi.single (b0_e2 m u hmu (Sum.inl j)) (a j).sign : Fin 2 → ℤ) (b0_e2 m u hmu (Sum.inl j')))
    by_cases hjj : j' = j
    · subst hjj
      simp only [Pi.single_eq_same, mul_one]
      have hsign := b0_sign_sq (ha_ne j')
      have h1 : a j' * (a j').sign = ((a j').natAbs : ℤ) := by
        conv_lhs => arg 1; rw [← Int.sign_mul_natAbs (a j')]
        linear_combination ((a j').natAbs : ℤ) * hsign
      exact h1.symm
    · have hne : b0_e2 m u hmu (Sum.inl j') ≠ b0_e2 m u hmu (Sum.inl j) :=
        fun h => hjj (Sum.inl.inj ((b0_e2 m u hmu).injective h))
      simp [Pi.single_eq_of_ne hjj, Pi.single_eq_of_ne hne]
  · ext i l
    have hne : b0_e2 m u hmu (Sum.inr l) ≠ b0_e2 m u hmu (Sum.inl j) :=
      fun h => by cases (b0_e2 m u hmu).injective h
    simp [b0_Y_vec, b0_embTorus, b0_u_vec]

private lemma b0_sum_Y_vec_fst {m u n : ℕ} {a : Fin m → ℤ} (r : Fin m → ℕ) (i : Fin n) (j : Fin m) :
    (∑ j' : Fin m, r j' • b0_Y_vec m u a n j').1.1 i j = (r j : ℤ) := by
  have hsub : ∀ S : Finset (Fin m),
      (∑ j' ∈ S, r j' • b0_Y_vec m u a n j').1.1 i j = if j ∈ S then (r j : ℤ) else 0 := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | @insert j' S hj' ih =>
      rw [Finset.sum_insert hj']
      change (r j' : ℤ) * ((Pi.single j' (1 : ℤ) : Fin m → ℤ) j) +
        (∑ j'' ∈ S, r j'' • b0_Y_vec m u a n j'').1.1 i j = _
      rw [ih]
      by_cases hjj : j = j'
      · subst hjj; simp [hj']
      · simp [hjj]
  simpa using hsub Finset.univ

private lemma b0_sum_Y_vec_snd {m u n : ℕ} {a : Fin m → ℤ} (r : Fin m → ℕ) :
    (∑ j' : Fin m, r j' • b0_Y_vec m u a n j').2 = 0 := by
  have hsub : ∀ S : Finset (Fin m), (∑ j' ∈ S, r j' • b0_Y_vec m u a n j').2 = 0 := by
    intro S; induction S using Finset.induction_on with
    | empty => rfl
    | @insert j' S hj' ih =>
      rw [Finset.sum_insert hj', Prod.snd_add, ih, add_zero]; rfl
  exact hsub Finset.univ

private lemma b0_prod_Y_gen {k : Type} [CommRing k] {m u n : ℕ} {a : Fin m → ℤ} (r : Fin m → ℕ) :
    (∏ j : Fin m, (b0_Y_gen k m u a n j) ^ (r j)).1 =
      AddMonoidAlgebra.single (∑ j : Fin m, r j • b0_Y_vec m u a n j) 1 := by
  rw [SubmonoidClass.coe_finsetProd]
  simp only [SubmonoidClass.coe_pow, b0_Y_gen, ama_single_pow, ama_prod_single]

private lemma b0_decomp (k : Type) [CommRing k] (m u n : ℕ) (hmu : m + u = 2)
    (a : Fin m → ℤ) (ha_ne : ∀ j, a j ≠ 0) (hn : 2 ≤ n) (f : B0Alg k m u a n) :
    ∃ c : (∀ j : Fin m, Fin (a j).natAbs) → InvTorusSubalg k n,
      f = ∑ r : (∀ j : Fin m, Fin (a j).natAbs),
        b0_ιR0 k m u hmu a n (c r) * ∏ j : Fin m, (b0_Y_gen k m u a n j) ^ (r j).1 := by
  have hd_pos : ∀ j : Fin m, 0 < (a j).natAbs := fun j => Int.natAbs_pos.mpr (ha_ne j)
  let i0 : Fin n := ⟨0, by omega⟩
  let cosetR : G0Type m u a n → (∀ j : Fin m, Fin (a j).natAbs) := fun g j =>
    ⟨(g.1.1 i0 j % ((a j).natAbs : ℤ)).toNat, by
      have hpos : (0 : ℤ) < ((a j).natAbs : ℤ) := Int.natCast_pos.mpr (hd_pos j)
      have h1 := Int.emod_nonneg (g.1.1 i0 j) (ne_of_gt hpos)
      have h2 := Int.emod_lt_of_pos (g.1.1 i0 j) hpos
      omega⟩
  have hg_decomp : ∀ g : G0Type m u a n, ∃ x : Fin n → Fin 2 → ℤ,
      g = b0_embTorus m u hmu a n x + ∑ j : Fin m, (cosetR g j).1 • b0_Y_vec m u a n j := by
    intro g
    have hdvd_all : ∀ (i : Fin n) (j : Fin m), a j ∣ (g.1.1 i j - ((cosetR g j).1 : ℤ)) := by
      intro i j
      have hpos : (0 : ℤ) < ((a j).natAbs : ℤ) := Int.natCast_pos.mpr (hd_pos j)
      have hcast : ((cosetR g j).1 : ℤ) = g.1.1 i0 j % ((a j).natAbs : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpos))
      have hd1 : ((a j).natAbs : ℤ) ∣ (g.1.1 i0 j - ((cosetR g j).1 : ℤ)) := by
        rw [hcast]
        exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod])
      have hd2 : ((a j).natAbs : ℤ) ∣ (g.1.1 i j - g.1.1 i0 j) := by
        have h1 := g.1.2 i i0 j
        rw [(Int.sign_mul_natAbs (a j)).symm] at h1
        exact dvd_of_mul_left_dvd h1
      have hd3 : ((a j).natAbs : ℤ) ∣ (g.1.1 i j - ((cosetR g j).1 : ℤ)) := by
        have : g.1.1 i j - ((cosetR g j).1 : ℤ) =
            (g.1.1 i j - g.1.1 i0 j) + (g.1.1 i0 j - ((cosetR g j).1 : ℤ)) := by ring
        rw [this]; exact dvd_add hd2 hd1
      rcases hd3 with ⟨q, hq⟩
      refine ⟨(a j).sign * q, ?_⟩
      rw [hq]
      have hsq := b0_sign_sq (ha_ne j)
      conv_rhs => arg 1; rw [← Int.sign_mul_natAbs (a j)]
      linear_combination -q * ((a j).natAbs : ℤ) * hsq
    choose q hq using hdvd_all
    let x : Fin n → Fin 2 → ℤ := fun i p =>
      match (b0_e2 m u hmu).symm p with
      | Sum.inl j => q i j
      | Sum.inr l => g.2 i l
    refine ⟨x, Prod.ext (Subtype.ext (funext fun i => funext fun j => ?_)) (funext fun i => funext fun l => ?_)⟩
    · change g.1.1 i j = a j * x i (b0_e2 m u hmu (Sum.inl j)) +
        (∑ j' : Fin m, (cosetR g j').1 • b0_Y_vec m u a n j').1.1 i j
      rw [b0_sum_Y_vec_fst (fun j' => (cosetR g j').1) i j]
      simp only [x, Equiv.symm_apply_apply]
      linarith [hq i j]
    · change g.2 i l = x i (b0_e2 m u hmu (Sum.inr l)) +
        (∑ j' : Fin m, (cosetR g j').1 • b0_Y_vec m u a n j').2 i l
      rw [b0_sum_Y_vec_snd (fun j' => (cosetR g j').1)]
      simp [x]
  let c_raw : (∀ j : Fin m, Fin (a j).natAbs) → AddMonoidAlgebra k (Fin n → Fin 2 → ℤ) := fun r =>
    AddMonoidAlgebra.ofCoeff
      (Finsupp.comapDomain (fun x => b0_embTorus m u hmu a n x + ∑ j : Fin m, (r j).1 • b0_Y_vec m u a n j)
        f.1.coeff (fun _ _ _ _ heq => b0_embTorus_inj m u hmu a ha_ne n (add_right_cancel heq)))
  have hc_inv : ∀ (r : ∀ j : Fin m, Fin (a j).natAbs), ∀ σ ∈ DeckGroup k n,
      permTorusRing k n σ (c_raw r) = c_raw r := by
    intro r σ hσ
    apply AddMonoidAlgebra.ext; ext x
    rw [permTorusRing, AddMonoidAlgebra.coeff_domCongr]
    change f.1.coeff (b0_embTorus m u hmu a n (fun i => x (σ i)) + ∑ j : Fin m, (r j).1 • b0_Y_vec m u a n j) =
      f.1.coeff (b0_embTorus m u hmu a n x + ∑ j : Fin m, (r j).1 • b0_Y_vec m u a n j)
    have h1 := congr_arg
      (fun p : AddMonoidAlgebra k (G0Type m u a n) =>
        p.coeff (b0_embTorus m u hmu a n x + ∑ j : Fin m, (r j).1 • b0_Y_vec m u a n j))
      (f.2 σ hσ)
    rw [AddMonoidAlgebra.coeff_domCongr] at h1
    have harg : (permG0Type m u a n σ).symm
          (b0_embTorus m u hmu a n x + ∑ j : Fin m, (r j).1 • b0_Y_vec m u a n j) =
        b0_embTorus m u hmu a n (fun i => x (σ i)) + ∑ j : Fin m, (r j).1 • b0_Y_vec m u a n j := by
      rw [map_add, map_sum]
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => map_nsmul _ _ _)
    rw [harg] at h1
    exact h1
  refine ⟨fun r => ⟨c_raw r, hc_inv r⟩, ?_⟩
  apply Subtype.ext; apply AddMonoidAlgebra.ext; ext g
  rw [AddSubmonoidClass.coe_finsetSum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  obtain ⟨x_g, hxg⟩ := hg_decomp g
  rw [Finset.sum_eq_single (cosetR g)]
  · rw [Subalgebra.coe_mul, b0_prod_Y_gen (fun j => (cosetR g j).1)]
    change f.1.coeff g = (AddMonoidAlgebra.mapDomain (b0_embTorus m u hmu a n) (c_raw (cosetR g)) *
      AddMonoidAlgebra.single (∑ j : Fin m, (cosetR g j).1 • b0_Y_vec m u a n j) 1).coeff g
    conv_rhs => rw [ama_as_sum (c_raw (cosetR g)), ama_mapDomain_finsetSum, Finset.sum_mul]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hx : x_g ∈ (c_raw (cosetR g)).coeff.support
    · rw [Finset.sum_eq_single x_g]
      · rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one, ← hxg,
          AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
        change f.1.coeff g = f.1.coeff (b0_embTorus m u hmu a n x_g + ∑ j : Fin m, (cosetR g j).1 • b0_Y_vec m u a n j)
        rw [← hxg]
      · intro x' _ hne
        rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        exact if_neg fun heq => hne (b0_embTorus_inj m u hmu a ha_ne n (add_right_cancel (heq.trans hxg)))
      · intro hnot; exact absurd hx hnot
    · rw [Finset.sum_eq_zero fun x' hx' => ?_]
      · have h0 : (c_raw (cosetR g)).coeff x_g = 0 := Finsupp.notMem_support_iff.mp hx
        change f.1.coeff (b0_embTorus m u hmu a n x_g + ∑ j : Fin m, (cosetR g j).1 • b0_Y_vec m u a n j) = 0 at h0
        rw [← hxg] at h0; exact h0
      · rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        exact if_neg fun heq => by
          have := b0_embTorus_inj m u hmu a ha_ne n (add_right_cancel (heq.trans hxg))
          subst this; exact hx hx'
  · intro r _ hr
    rw [Subalgebra.coe_mul, b0_prod_Y_gen (fun j => (r j).1)]
    change (AddMonoidAlgebra.mapDomain (b0_embTorus m u hmu a n) (c_raw r) *
      AddMonoidAlgebra.single (∑ j : Fin m, (r j).1 • b0_Y_vec m u a n j) 1).coeff g = 0
    conv_lhs => rw [ama_as_sum (c_raw r), ama_mapDomain_finsetSum, Finset.sum_mul]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun x' _ => ?_
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with heq
    · exfalso; apply hr; ext j
      have hval := congr_fun (congr_fun (congr_arg Subtype.val (congr_arg Prod.fst heq)) i0) j
      change a j * x' i0 (b0_e2 m u hmu (Sum.inl j)) +
        (∑ j' : Fin m, (r j').1 • b0_Y_vec m u a n j').1.1 i0 j = g.1.1 i0 j at hval
      rw [b0_sum_Y_vec_fst (fun j' => (r j').1) i0 j] at hval
      have hmod : g.1.1 i0 j % ((a j).natAbs : ℤ) = ((r j).1 : ℤ) := by
        have h1 : g.1.1 i0 j = ((r j).1 : ℤ) + ((a j).natAbs : ℤ) * ((a j).sign * x' i0 (b0_e2 m u hmu (Sum.inl j))) := by
          linear_combination -hval - x' i0 (b0_e2 m u hmu (Sum.inl j)) * (Int.sign_mul_natAbs (a j))
        rw [h1, Int.add_emod, Int.mul_emod_right, add_zero, Int.emod_emod]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (r j).2)
      have hcast : ((cosetR g j).1 : ℤ) = g.1.1 i0 j % ((a j).natAbs : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt (Int.natCast_pos.mpr (hd_pos j))))
      omega
    · rfl
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma b0_sm_exists_char (k : Type) [Field k] [IsAlgClosed k]
    (m u n : ℕ) (hmu : m + u = 2) (a : Fin m → ℤ) (ha_ne : ∀ j, a j ≠ 0) :
    ∃ (a_sm : Fin n → kˣ) (χ_sm : Multiplicative (G0Type m u a n) →* kˣ),
      Function.Injective a_sm ∧
      ∀ x : Fin n → Fin 2 → ℤ,
        (χ_sm (Multiplicative.ofAdd (b0_embTorus m u hmu a n x)) : k) =
          ∏ i : Fin n, ((a_sm i : kˣ) : k) ^ (x i 0) := by
  have hd_pos : ∀ j : Fin m, 0 < (a j).natAbs := fun j => Int.natAbs_pos.mpr (ha_ne j)
  have : Infinite k := IsAlgClosed.instInfinite
  have : Infinite kˣ := by
    rw [← not_finite_iff_infinite]
    intro hfin
    have : Finite {c : k // c ≠ 0} :=
      Finite.of_injective (fun x : {c : k // c ≠ 0} => Units.mk0 x.1 x.2)
        (fun _ _ h => Subtype.ext (congr_arg Units.val h))
    have : Finite k := by
      refine Finite.of_surjective (fun x : Option {c : k // c ≠ 0} => x.elim 0 Subtype.val) (fun c => ?_)
      by_cases hc : c = 0
      · exact ⟨none, hc.symm⟩
      · exact ⟨some ⟨c, hc⟩, rfl⟩
    exact not_finite k
  let a_sm : Fin n → kˣ := fun i => Infinite.natEmbedding kˣ i.1
  have ha_sm_inj : Function.Injective a_sm := fun _ _ h =>
    Fin.ext ((Infinite.natEmbedding kˣ).injective h)
  cases h0 : (b0_e2 m u hmu).symm 0 with
  | inr l₀ =>
    refine ⟨a_sm,
      { toFun := fun g => ∏ i : Fin n, (a_sm i) ^ ((Multiplicative.toAdd g).2 i l₀)
        map_one' := by simp
        map_mul' := fun g₁ g₂ => by
          simp only [toAdd_mul, Prod.snd_add, Pi.add_apply, zpow_add, Finset.prod_mul_distrib] },
      ha_sm_inj, fun x => ?_⟩
    change (Units.coeHom k) (∏ i : Fin n, (a_sm i) ^ (x i (b0_e2 m u hmu (Sum.inr l₀)))) = _
    have h0' : b0_e2 m u hmu (Sum.inr l₀) = 0 := by rw [← h0, (b0_e2 m u hmu).apply_symm_apply]
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h0', map_zpow, Units.coeHom_apply]
  | inl j₀ =>
    have hex_root : ∀ i : Fin n, ∃ r : kˣ, r ^ (a j₀).natAbs = (a_sm i) ^ (a j₀).sign := by
      intro i
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (((a_sm i) ^ (a j₀).sign : kˣ) : k) (hd_pos j₀)
      have hr_ne : r ≠ 0 := by
        intro h0r; rw [h0r, zero_pow (Nat.ne_of_gt (hd_pos j₀))] at hr
        exact Units.ne_zero _ hr.symm
      exact ⟨Units.mk0 r hr_ne, Units.ext (by simpa using hr)⟩
    choose r_root hr_root using hex_root
    refine ⟨a_sm,
      { toFun := fun g => ∏ i : Fin n, (r_root i) ^ ((Multiplicative.toAdd g).1.1 i j₀)
        map_one' := by simp
        map_mul' := fun g₁ g₂ => by
          simp only [toAdd_mul, Prod.fst_add, AddSubgroup.coe_add, Pi.add_apply, zpow_add,
            Finset.prod_mul_distrib] },
      ha_sm_inj, fun x => ?_⟩
    change (Units.coeHom k) (∏ i : Fin n, (r_root i) ^ (a j₀ * x i (b0_e2 m u hmu (Sum.inl j₀)))) = _
    have h0' : b0_e2 m u hmu (Sum.inl j₀) = 0 := by rw [← h0, (b0_e2 m u hmu).apply_symm_apply]
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h0', map_zpow, Units.coeHom_apply, (Int.sign_mul_natAbs (a j₀)).symm]
    have hpow : (r_root i) ^ ((a j₀).sign * ((a j₀).natAbs : ℤ) * x i 0) = (a_sm i) ^ (x i 0) := by
      have h1 : (a j₀).sign * ((a j₀).natAbs : ℤ) * x i 0 = ((a j₀).natAbs : ℤ) * ((a j₀).sign * x i 0) := by ring
      rw [h1, zpow_mul, zpow_natCast, hr_root i, ← zpow_mul, ← mul_assoc, b0_sign_sq (ha_ne j₀), one_mul]
    have := congr_arg (Units.coeHom k) hpow
    simpa [map_zpow] using this

private lemma b0_sm_coord_ders (k : Type) [Field k] {n : ℕ} (hn : 2 ≤ n) (a_sm : Fin n → kˣ) :
    let φR : InvTorusSubalg k n →ₐ[k] k :=
      (torusEval k a_sm (fun _ => 1)).comp (InvTorusSubalg k n).val
    ∃ D_coord : Fin 2 → PointDer φR,
      ∀ (l : Fin 2) (x : Fin n → Fin 2 → ℤ) (hx : AddMonoidAlgebra.single x (1 : k) ∈ InvTorusSubalg k n),
        D_coord l ⟨AddMonoidAlgebra.single x 1, hx⟩ =
          (x ⟨0, by omega⟩ l : k) * φR ⟨AddMonoidAlgebra.single x 1, hx⟩ := by
  intro φR
  let i0 : Fin n := ⟨0, by omega⟩
  let ev := torusEval k a_sm (fun _ => 1)
  let : Algebra (InvTorusSubalg k n) k := φR.toRingHom.toAlgebra
  let : IsScalarTower k (InvTorusSubalg k n) k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = φR (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
  let Lc : Fin 2 → (AddMonoidAlgebra k (Fin n → Fin 2 → ℤ) →ₗ[k] k) := fun l =>
    { toFun := fun f => ∑ x ∈ f.coeff.support, f.coeff x * (x i0 l : k) * ev (AddMonoidAlgebra.single x 1)
      map_add' := fun g₁ g₂ => by
        let U := (g₁ + g₂).coeff.support ∪ g₁.coeff.support ∪ g₂.coeff.support
        have hs : ∀ g : AddMonoidAlgebra k (Fin n → Fin 2 → ℤ), g.coeff.support ⊆ U →
            (∑ x ∈ g.coeff.support, g.coeff x * (x i0 l : k) * ev (AddMonoidAlgebra.single x 1)) =
            ∑ x ∈ U, g.coeff x * (x i0 l : k) * ev (AddMonoidAlgebra.single x 1) :=
          fun g hg => Finset.sum_subset hg fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx]
        rw [hs (g₁ + g₂) (Finset.subset_union_left.trans Finset.subset_union_left),
          hs g₁ (Finset.subset_union_right.trans Finset.subset_union_left),
          hs g₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_; simp [add_mul]
      map_smul' := fun r g => by
        have hsub : (r • g).coeff.support ⊆ g.coeff.support := by
          rw [AddMonoidAlgebra.coeff_smul]; exact Finsupp.support_smul
        rw [Finset.sum_subset hsub (fun x _ hx => by
          rw [Finsupp.notMem_support_iff.mp hx, zero_mul, zero_mul]), RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_; simp [mul_assoc] }
  have hLc_sing : ∀ (l : Fin 2) (x : Fin n → Fin 2 → ℤ) (c : k),
      Lc l (AddMonoidAlgebra.single x c) = c * (x i0 l : k) * ev (AddMonoidAlgebra.single x 1) := by
    intro l x c
    by_cases hc : c = 0
    · subst hc; simp [Lc]
    · simp [Lc, Finsupp.support_single x hc]
  refine ⟨fun l =>
    { toFun := fun f => Lc l f.1
      map_add' := fun f₁ f₂ => (Lc l).map_add f₁.1 f₂.1
      map_smul' := fun r f => (Lc l).map_smul r f.1
      map_one_eq_zero' := by
        change Lc l 1 = 0
        rw [AddMonoidAlgebra.one_def, hLc_sing]; simp
      leibniz' := fun f₁ f₂ => by
        change Lc l (f₁.1 * f₂.1) = ev f₁.1 * Lc l f₂.1 + ev f₂.1 * Lc l f₁.1
        conv_lhs => rw [ama_as_sum f₁.1, ama_as_sum f₂.1, Finset.sum_mul]
        rw [map_sum]
        conv_rhs =>
          rw [ama_as_sum f₁.1, ama_as_sum f₂.1, map_sum, map_sum, map_sum, map_sum]
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.mul_sum, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [AddMonoidAlgebra.single_mul_single, hLc_sing, hLc_sing, hLc_sing]
        have hev_add : ev (AddMonoidAlgebra.single (x₁ + x₂) 1) =
            ev (AddMonoidAlgebra.single x₁ 1) * ev (AddMonoidAlgebra.single x₂ 1) := by
          rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]
        have hev_c : ∀ x c, ev (AddMonoidAlgebra.single x c) = c * ev (AddMonoidAlgebra.single x 1) := by
          intro x c
          have hsc : AddMonoidAlgebra.single x c = c • AddMonoidAlgebra.single x (1 : k) := by
            rw [AddMonoidAlgebra.smul_single', mul_one]
          rw [hsc, map_smul, smul_eq_mul]
        rw [hev_add, hev_c x₁ (f₁.1.coeff x₁), hev_c x₂ (f₂.1.coeff x₂)]
        simp only [Pi.add_apply, Int.cast_add]
        ring }, fun l x hx => ?_⟩
  change Lc l (AddMonoidAlgebra.single x 1) = _
  rw [hLc_sing, one_mul]; rfl

private lemma der_mul_eq_zero {k A : Type} [CommSemiring k] [CommSemiring A] [Algebra k A]
    [Algebra A k] [IsScalarTower k A k] (D : Derivation k A k) {x y : A}
    (hx : D x = 0) (hy : D y = 0) : D (x * y) = 0 := by
  rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

private lemma der_pow_eq {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    [Algebra A k] [IsScalarTower k A k] (φ : A →ₐ[k] k)
    (hφ : ∀ (a : A) (r : k), a • r = φ a * r) (D : Derivation k A k)
    (x : A) (N : ℕ) (hN : 1 ≤ N) :
    D (x ^ N) = (N : k) * (φ x) ^ (N - 1) * D x := by
  induction N with
  | zero => omega
  | succ N ih =>
    cases N with
    | zero => simp
    | succ N' =>
      rw [pow_succ, D.leibniz, ih (by omega), hφ, hφ, map_pow, Nat.add_sub_cancel, pow_succ (φ x) N']
      push_cast; ring

private lemma b0_sm_u_surj (k : Type) [Field k] (m u n : ℕ) (hmu : m + u = 2)
    (a : Fin m → ℤ) (ha_ne : ∀ j, a j ≠ 0) (hn : 2 ≤ n) (a_sm : Fin n → kˣ) (v : Fin m → k) :
    let φR_sm : InvTorusSubalg k n →ₐ[k] k :=
      (torusEval k a_sm (fun _ => 1)).comp (InvTorusSubalg k n).val
    letI : Algebra (InvTorusSubalg k n) k := φR_sm.toRingHom.toAlgebra
    letI : IsScalarTower k (InvTorusSubalg k n) k := IsScalarTower.of_algebraMap_eq (fun r => by
      change r = φR_sm (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
    ∃ D0 : Derivation k (InvTorusSubalg k n) k,
      ∀ j : Fin m, -D0 (b0_u_elt k m u hmu a n j) = v j := by
  let φR_sm : InvTorusSubalg k n →ₐ[k] k :=
    (torusEval k a_sm (fun _ => 1)).comp (InvTorusSubalg k n).val
  let : Algebra (InvTorusSubalg k n) k := φR_sm.toRingHom.toAlgebra
  let : IsScalarTower k (InvTorusSubalg k n) k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = φR_sm (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
  obtain ⟨D_coord, hD_coord⟩ := b0_sm_coord_ders k hn a_sm
  have hDc_u : ∀ (l : Fin 2) (j : Fin m),
      D_coord l (b0_u_elt k m u hmu a n j) =
        (if l = b0_e2 m u hmu (Sum.inl j) then ((a j).sign : k) else 0) * φR_sm (b0_u_elt k m u hmu a n j) := by
    intro l j
    have h1 := hD_coord l (b0_u_vec m u hmu a n j) (b0_u_elt k m u hmu a n j).2
    change D_coord l (b0_u_elt k m u hmu a n j) = _ at h1
    rw [h1]
    change (((Pi.single (b0_e2 m u hmu (Sum.inl j)) (a j).sign : Fin 2 → ℤ) l : ℤ) : k) *
      φR_sm (b0_u_elt k m u hmu a n j) = _
    by_cases hle : l = b0_e2 m u hmu (Sum.inl j)
    · subst hle; simp
    · simp [hle]
  have hφ_u_ne : ∀ j : Fin m, φR_sm (b0_u_elt k m u hmu a n j) ≠ 0 := by
    intro j
    have hu : IsUnit (AddMonoidAlgebra.single (b0_u_vec m u hmu a n j) (1 : k)) :=
      isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single (-b0_u_vec m u hmu a n j) 1, by
        rw [AddMonoidAlgebra.single_mul_single, one_mul, add_neg_cancel, AddMonoidAlgebra.one_def]⟩
    exact (hu.map (torusEval k a_sm (fun _ => 1))).ne_zero
  have heps_ne : ∀ j : Fin m, ((a j).sign : k) ≠ 0 := by
    intro j
    have h1 : ((a j).sign : k) * ((a j).sign : k) = 1 := by
      rw [← Int.cast_mul, b0_sign_sq (ha_ne j), Int.cast_one]
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  let D0 : Derivation k (InvTorusSubalg k n) k :=
    ∑ j : Fin m, (-(v j) * (((a j).sign : k) * φR_sm (b0_u_elt k m u hmu a n j))⁻¹) •
      D_coord (b0_e2 m u hmu (Sum.inl j))
  refine ⟨D0, fun j => ?_⟩
  simp only [D0, derivation_finsetSum_apply, Derivation.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [hDc_u, if_pos rfl]
    have hne : ((a j).sign : k) * φR_sm (b0_u_elt k m u hmu a n j) ≠ 0 := mul_ne_zero (heps_ne j) (hφ_u_ne j)
    rw [neg_mul, neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  · intro j' _ hj'
    have hne : b0_e2 m u hmu (Sum.inl j') ≠ b0_e2 m u hmu (Sum.inl j) :=
      fun h => hj' (Sum.inl.inj ((b0_e2 m u hmu).injective h))
    rw [hDc_u, if_neg hne, zero_mul, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ j) hnot

private lemma b0_sm_finrank_le (k : Type) [Field k] [IsAlgClosed k]
    (m u n : ℕ) (hmu : m + u = 2) (a : Fin m → ℤ) (ha_ne : ∀ j, a j ≠ 0) (hn : 2 ≤ n) :
    ∃ χ_sm : Multiplicative (G0Type m u a n) →* kˣ,
      pointDerFinrank (invGrpEval (permG0Type m u a n) χ_sm) ≤ 2 * n := by
  have hd_pos : ∀ j : Fin m, 0 < (a j).natAbs := fun j => Int.natAbs_pos.mpr (ha_ne j)
  obtain ⟨a_sm, χ_sm, ha_sm_inj, hχ_sm⟩ := b0_sm_exists_char k m u n hmu a ha_ne
  refine ⟨χ_sm, ?_⟩
  let B0 := B0Alg k m u a n
  let ψ0_sm : B0 →ₐ[k] k := invGrpEval (permG0Type m u a n) χ_sm
  let : Algebra B0 k := ψ0_sm.toRingHom.toAlgebra
  let : IsScalarTower k B0 k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = ψ0_sm (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
  let φR_sm : InvTorusSubalg k n →ₐ[k] k :=
    (torusEval k a_sm (fun _ => 1)).comp (InvTorusSubalg k n).val
  have hcomp_sm : ψ0_sm.comp (b0_ιR0 k m u hmu a n) = φR_sm := by
    ext f
    change ((AddMonoidAlgebra.lift k k (G0Type m u a n) (Units.coeHom k |>.comp χ_sm)).comp
      (AddMonoidAlgebra.mapDomainAlgHom k k (b0_embTorus m u hmu a n))) f.1 = torusEval k a_sm (fun _ => 1) f.1
    refine AlgHom.congr_fun ?_ f.1
    apply ama_algHom_ext; intro x
    simp only [AlgHom.comp_apply, AddMonoidAlgebra.mapDomainAlgHom_apply,
      AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.lift_single, one_smul,
      MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply, torusEval, MonoidHom.coe_mk,
      OneHom.coe_mk, toAdd_ofAdd, hχ_sm x]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  let : Algebra (InvTorusSubalg k n) k := φR_sm.toRingHom.toAlgebra
  let : IsScalarTower k (InvTorusSubalg k n) k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = φR_sm (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
  obtain ⟨hfin_Rsm, hrank_Rsm⟩ := finrank_pointDer_invTorus_sm_le k hn a_sm ha_sm_inj
  let : Module.Finite k (Derivation k (InvTorusSubalg k n) k) := hfin_Rsm
  let L_fn : Derivation k (InvTorusSubalg k n) k × (Fin m → k) → (Fin m → k) := fun ⟨D0, c⟩ j =>
    ((a j).natAbs : k) * (ψ0_sm (b0_Y_gen k m u a n j)) ^ ((a j).natAbs - 1) * c j -
      D0 (b0_u_elt k m u hmu a n j)
  let g_fn : Derivation k B0 k → Derivation k (InvTorusSubalg k n) k × (Fin m → k) := fun D =>
    ({ toFun := fun x => D (b0_ιR0 k m u hmu a n x)
       map_add' := fun a₁ a₂ => by simp [map_add]
       map_smul' := fun r x => by simp [map_smul]
       map_one_eq_zero' := by change D (b0_ιR0 k m u hmu a n 1) = 0; rw [map_one, D.map_one_eq_zero]
       leibniz' := fun a₁ a₂ => by
         change D (b0_ιR0 k m u hmu a n (a₁ * a₂)) =
           φR_sm a₁ * D (b0_ιR0 k m u hmu a n a₂) + φR_sm a₂ * D (b0_ιR0 k m u hmu a n a₁)
         rw [map_mul, D.leibniz]
         change ψ0_sm (b0_ιR0 k m u hmu a n a₁) * D (b0_ιR0 k m u hmu a n a₂) +
           ψ0_sm (b0_ιR0 k m u hmu a n a₂) * D (b0_ιR0 k m u hmu a n a₁) = _
         have h1 : ψ0_sm (b0_ιR0 k m u hmu a n a₁) = φR_sm a₁ := AlgHom.congr_fun hcomp_sm a₁
         have h2 : ψ0_sm (b0_ιR0 k m u hmu a n a₂) = φR_sm a₂ := AlgHom.congr_fun hcomp_sm a₂
         rw [h1, h2] },
     fun j => D (b0_Y_gen k m u a n j))
  have hg_inj : Function.Injective g_fn := by
    intro D₁ D₂ h12
    have hD_R0 : ∀ x : InvTorusSubalg k n, (D₁ - D₂) (b0_ιR0 k m u hmu a n x) = 0 := fun x =>
      sub_eq_zero.mpr (congr_arg (fun z : Derivation k (InvTorusSubalg k n) k × (Fin m → k) => z.1 x) h12)
    have hD_Y : ∀ j : Fin m, (D₁ - D₂) (b0_Y_gen k m u a n j) = 0 := fun j =>
      sub_eq_zero.mpr (congr_arg (fun z : Derivation k (InvTorusSubalg k n) k × (Fin m → k) => z.2 j) h12)
    apply sub_eq_zero.mp; ext f
    obtain ⟨c, rfl⟩ := b0_decomp k m u n hmu a ha_ne hn f
    rw [map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    refine der_mul_eq_zero (D₁ - D₂) (hD_R0 (c r)) ?_
    generalize (Finset.univ : Finset (Fin m)) = S
    induction S using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact (D₁ - D₂).map_one_eq_zero
    | @insert j S hj ih =>
      rw [Finset.prod_insert hj]
      refine der_mul_eq_zero (D₁ - D₂) ?_ ih
      generalize (r j).1 = N
      induction N with
      | zero => rw [pow_zero]; exact (D₁ - D₂).map_one_eq_zero
      | succ N ihN => rw [pow_succ]; exact der_mul_eq_zero (D₁ - D₂) ihN (hD_Y j)
  refine le_trans (pointDerFinrank_le_of_prod_ker ψ0_sm L_fn
    (fun _ _ => by ext j; simp [L_fn]; ring) (fun r _ => by ext j; simp [L_fn]; ring)
    (fun v => by
      obtain ⟨D0, hD0⟩ := b0_sm_u_surj k m u n hmu a ha_ne hn a_sm v
      exact ⟨(D0, 0), funext fun j => by simp [L_fn, hD0 j]⟩)
    g_fn (fun _ _ => rfl) (fun _ _ => rfl) hg_inj (fun D => by
      ext j
      change ((a j).natAbs : k) * (ψ0_sm (b0_Y_gen k m u a n j)) ^ ((a j).natAbs - 1) *
        D (b0_Y_gen k m u a n j) - D (b0_ιR0 k m u hmu a n (b0_u_elt k m u hmu a n j)) = 0
      have h1 := congr_arg D (b0_Y_pow k m u hmu a ha_ne n j)
      rw [der_pow_eq ψ0_sm (fun _ _ => rfl) D (b0_Y_gen k m u a n j) (a j).natAbs (hd_pos j)] at h1
      exact sub_eq_zero.mpr h1)) hrank_Rsm

private def b0_π (k : Type) [Field k] (m u : ℕ) (hmu : m + u = 2) (a : Fin m → ℤ) (n : ℕ) :
    MvPolynomial (Fin m) (InvTorusSubalg k n) →ₐ[k] B0Alg k m u a n where
  toRingHom := MvPolynomial.eval₂Hom (b0_ιR0 k m u hmu a n).toRingHom (b0_Y_gen k m u a n)
  commutes' := fun c => by
    change MvPolynomial.eval₂Hom (b0_ιR0 k m u hmu a n).toRingHom (b0_Y_gen k m u a n)
      (MvPolynomial.C (algebraMap k _ c)) = _
    simp [AlgHom.commutes]

private lemma mvPoly_reduce_mod_pow {R : Type} [CommRing R] {m : ℕ}
    (d : Fin m → ℕ) (hd : ∀ j, 0 < d j) (u : Fin m → R) (p : MvPolynomial (Fin m) R) :
    ∃ c : (∀ j : Fin m, Fin (d j)) → R,
      p - ∑ r : (∀ j : Fin m, Fin (d j)),
        MvPolynomial.C (c r) * ∏ j : Fin m, (MvPolynomial.X j) ^ (r j).1 ∈
      Ideal.span (Set.range fun j : Fin m =>
        (MvPolynomial.X j : MvPolynomial (Fin m) R) ^ (d j) - MvPolynomial.C (u j)) := by
  set I_rel := Ideal.span (Set.range fun j : Fin m =>
    (MvPolynomial.X j : MvPolynomial (Fin m) R) ^ (d j) - MvPolynomial.C (u j))
  have hred_mono : ∀ (α : Fin m →₀ ℕ),
      ∃ (x : R) (r : ∀ j : Fin m, Fin (d j)),
        (∏ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) R) ^ (α j)) -
          MvPolynomial.C x * ∏ j : Fin m, (MvPolynomial.X j) ^ (r j).1 ∈ I_rel := by
    intro α
    have h1 : ∀ j : Fin m,
        (MvPolynomial.X j : MvPolynomial (Fin m) R) ^ (α j) -
          MvPolynomial.C ((u j) ^ (α j / d j)) * (MvPolynomial.X j) ^ (α j % d j) ∈ I_rel := by
      intro j
      have hpow_eq : (MvPolynomial.X j : MvPolynomial (Fin m) R) ^ (α j) =
          ((MvPolynomial.X j) ^ (d j)) ^ (α j / d j) * (MvPolynomial.X j) ^ (α j % d j) := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [hpow_eq]
      have hsub : ((MvPolynomial.X j : MvPolynomial (Fin m) R) ^ (d j)) ^ (α j / d j) -
          MvPolynomial.C ((u j) ^ (α j / d j)) ∈ I_rel := by
        rw [map_pow]
        have hgen : (MvPolynomial.X j : MvPolynomial (Fin m) R) ^ (d j) -
            MvPolynomial.C (u j) ∈ I_rel := Ideal.subset_span ⟨j, rfl⟩
        rcases sub_dvd_pow_sub_pow ((MvPolynomial.X j : MvPolynomial (Fin m) R) ^ (d j))
            (MvPolynomial.C (u j)) (α j / d j) with ⟨q, hq⟩
        rw [hq]; exact I_rel.mul_mem_right q hgen
      have hmul := I_rel.mul_mem_right ((MvPolynomial.X j) ^ (α j % d j)) hsub
      simpa [sub_mul] using hmul
    refine ⟨∏ j : Fin m, (u j) ^ (α j / d j), fun j => ⟨α j % d j, Nat.mod_lt _ (hd j)⟩, ?_⟩
    rw [map_prod, ← Finset.prod_mul_distrib]
    have hprod_sub : ∀ (S : Finset (Fin m)) (f g : Fin m → MvPolynomial (Fin m) R),
        (∀ j ∈ S, f j - g j ∈ I_rel) → (∏ j ∈ S, f j) - (∏ j ∈ S, g j) ∈ I_rel := by
      intro S f g hfg; induction S using Finset.induction_on with
      | empty => simp
      | @insert j S hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj]
        have heq : f j * ∏ i ∈ S, f i - g j * ∏ i ∈ S, g i =
            (f j - g j) * (∏ i ∈ S, f i) + g j * ((∏ i ∈ S, f i) - (∏ i ∈ S, g i)) := by ring
        rw [heq]
        exact I_rel.add_mem (I_rel.mul_mem_right _ (hfg j (Finset.mem_insert_self j S)))
          (I_rel.mul_mem_left _ (ih fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
    exact hprod_sub Finset.univ _ _ (fun j _ => h1 j)
  choose a_m r_m hred using hred_mono
  let c_red : (∀ j : Fin m, Fin (d j)) → R := fun r =>
    ∑ α ∈ p.support.filter (fun α => r_m α = r), p.coeff α * a_m α
  refine ⟨c_red, ?_⟩
  have hp_sum : p = ∑ α ∈ p.support, MvPolynomial.C (p.coeff α) * ∏ j : Fin m, (MvPolynomial.X j) ^ (α j) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.monomial_eq]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  have hpred_sum : (∑ r : (∀ j : Fin m, Fin (d j)),
        MvPolynomial.C (c_red r) * ∏ j : Fin m, (MvPolynomial.X j) ^ (r j).1) =
      ∑ α ∈ p.support, MvPolynomial.C (p.coeff α) *
        (MvPolynomial.C (a_m α) * ∏ j : Fin m, (MvPolynomial.X j) ^ (r_m α j).1) := by
    simp only [c_red, map_sum, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := r_m) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun α hα => ?_
    rw [Finset.mem_filter] at hα
    rw [hα.2, map_mul, mul_assoc]
  rw [hp_sum, hpred_sum, ← Finset.sum_sub_distrib]
  refine I_rel.sum_mem fun α _ => ?_
  rw [← mul_sub]
  exact I_rel.mul_mem_left _ (hred α)

private lemma b0_ker_π (k : Type) [Field k] (m u n : ℕ) (hmu : m + u = 2)
    (a : Fin m → ℤ) (ha_ne : ∀ j, a j ≠ 0) (hn : 2 ≤ n)
    (p : MvPolynomial (Fin m) (InvTorusSubalg k n)) (hp : b0_π k m u hmu a n p = 0) :
    p ∈ Ideal.span (Set.range fun j : Fin m =>
      (MvPolynomial.X j : MvPolynomial (Fin m) (InvTorusSubalg k n)) ^ (a j).natAbs -
        MvPolynomial.C (b0_u_elt k m u hmu a n j)) := by
  have hd_pos : ∀ j : Fin m, 0 < (a j).natAbs := fun j => Int.natAbs_pos.mpr (ha_ne j)
  let i0 : Fin n := ⟨0, by omega⟩
  let π := b0_π k m u hmu a n
  have hπ_C : ∀ x : InvTorusSubalg k n, π (MvPolynomial.C x) = b0_ιR0 k m u hmu a n x := fun x => by
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C x) = _; simp
  have hπ_X : ∀ j : Fin m, π (MvPolynomial.X j) = b0_Y_gen k m u a n j := fun j => by
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X j) = _; simp
  set I_rel := Ideal.span (Set.range fun j : Fin m =>
    (MvPolynomial.X j : MvPolynomial (Fin m) (InvTorusSubalg k n)) ^ (a j).natAbs -
      MvPolynomial.C (b0_u_elt k m u hmu a n j))
  have hπ_I : ∀ q ∈ I_rel, π q = 0 := by
    intro q hq
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
      (fun b _ _ h => by rw [smul_eq_mul, map_mul, h, mul_zero]) hq
    rintro _ ⟨j, rfl⟩
    simp [π, hπ_X, hπ_C, map_sub, map_pow, b0_Y_pow k m u hmu a ha_ne n j]
  obtain ⟨c_red, hdiff_mem⟩ :=
    mvPoly_reduce_mod_pow (fun j => (a j).natAbs) hd_pos (b0_u_elt k m u hmu a n) p
  let p_red : MvPolynomial (Fin m) (InvTorusSubalg k n) :=
    ∑ r : (∀ j : Fin m, Fin (a j).natAbs),
      MvPolynomial.C (c_red r) * ∏ j : Fin m, (MvPolynomial.X j) ^ (r j).1
  have hπ_red : π p_red = 0 := by
    have h0 := hπ_I _ hdiff_mem
    rw [map_sub, show π p = 0 from hp, zero_sub, neg_eq_zero] at h0
    exact h0
  have hc_zero : ∀ r : (∀ j : Fin m, Fin (a j).natAbs), c_red r = 0 := by
    intro r; apply Subtype.ext; apply AddMonoidAlgebra.ext; ext x
    have h0 := congr_arg
      (fun f : B0Alg k m u a n => f.1.coeff (b0_embTorus m u hmu a n x + ∑ j : Fin m, (r j).1 • b0_Y_vec m u a n j))
      hπ_red
    simp only [p_red, map_sum, map_mul, map_prod, map_pow, hπ_C, hπ_X,
      ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, AddSubmonoidClass.coe_finsetSum, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply] at h0
    rw [Finset.sum_eq_single r] at h0
    · rw [Subalgebra.coe_mul, b0_prod_Y_gen (fun j => (r j).1)] at h0
      change (AddMonoidAlgebra.mapDomain (b0_embTorus m u hmu a n) (c_red r).1 *
        AddMonoidAlgebra.single (∑ j : Fin m, (r j).1 • b0_Y_vec m u a n j) 1).coeff
        (b0_embTorus m u hmu a n x + ∑ j : Fin m, (r j).1 • b0_Y_vec m u a n j) = 0 at h0
      conv_lhs at h0 => rw [ama_as_sum (c_red r).1, ama_mapDomain_finsetSum, Finset.sum_mul]
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h0
      by_cases hx : x ∈ (c_red r).1.coeff.support
      · rw [Finset.sum_eq_single x] at h0
        · rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one,
            AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h0
          exact h0
        · intro x' _ hne
          rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one,
            AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          exact if_neg fun heq => hne (b0_embTorus_inj m u hmu a ha_ne n (add_right_cancel heq))
        · intro hnot; exact absurd hx hnot
      · exact Finsupp.notMem_support_iff.mp hx
    · intro r' _ hr'
      rw [Subalgebra.coe_mul, b0_prod_Y_gen (fun j => (r' j).1)]
      change (AddMonoidAlgebra.mapDomain (b0_embTorus m u hmu a n) (c_red r').1 *
        AddMonoidAlgebra.single (∑ j : Fin m, (r' j).1 • b0_Y_vec m u a n j) 1).coeff
        (b0_embTorus m u hmu a n x + ∑ j : Fin m, (r j).1 • b0_Y_vec m u a n j) = 0
      conv_lhs => rw [ama_as_sum (c_red r').1, ama_mapDomain_finsetSum, Finset.sum_mul]
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun x' _ => ?_
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with heq
      · exfalso; apply hr'; ext j
        have hval := congr_fun (congr_fun (congr_arg Subtype.val (congr_arg Prod.fst heq)) i0) j
        change a j * x' i0 (b0_e2 m u hmu (Sum.inl j)) +
          (∑ j' : Fin m, (r' j').1 • b0_Y_vec m u a n j').1.1 i0 j =
          a j * x i0 (b0_e2 m u hmu (Sum.inl j)) +
          (∑ j' : Fin m, (r j').1 • b0_Y_vec m u a n j').1.1 i0 j at hval
        rw [b0_sum_Y_vec_fst (fun j' => (r' j').1) i0 j, b0_sum_Y_vec_fst (fun j' => (r j').1) i0 j] at hval
        have hdvd : ((a j).natAbs : ℤ) ∣ (((r' j).1 : ℤ) - ((r j).1 : ℤ)) := by
          refine ⟨(a j).sign * (x i0 (b0_e2 m u hmu (Sum.inl j)) - x' i0 (b0_e2 m u hmu (Sum.inl j))), ?_⟩
          linear_combination hval - (x i0 (b0_e2 m u hmu (Sum.inl j)) - x' i0 (b0_e2 m u hmu (Sum.inl j))) *
            (Int.sign_mul_natAbs (a j))
        rcases hdvd with ⟨q, hq⟩
        have hr1 : ((r' j).1 : ℤ) < ((a j).natAbs : ℤ) := Nat.cast_lt.mpr (r' j).2
        have hr2 : ((r j).1 : ℤ) < ((a j).natAbs : ℤ) := Nat.cast_lt.mpr (r j).2
        have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hq
        omega
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ r) hnot
  simpa [hc_zero] using hdiff_mem

private def mvPoly_liftDer {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    [Algebra R k] [IsScalarTower k R k] {m : ℕ}
    (φR : R →ₐ[k] k) (D0 : Derivation k R k) (c : Fin m → k) :
    MvPolynomial (Fin m) R →ₗ[k] k where
  toFun := fun p => ∑ α ∈ p.support, (D0 (p.coeff α) + φR (p.coeff α) * ∑ j : Fin m, (α j : k) * c j)
  map_add' := fun p₁ p₂ => by
    let U := (p₁ + p₂).support ∪ p₁.support ∪ p₂.support
    have hs : ∀ p : MvPolynomial (Fin m) R, p.support ⊆ U →
        (∑ α ∈ p.support, (D0 (p.coeff α) + φR (p.coeff α) * ∑ j : Fin m, (α j : k) * c j)) =
        ∑ α ∈ U, (D0 (p.coeff α) + φR (p.coeff α) * ∑ j : Fin m, (α j : k) * c j) :=
      fun p hp => Finset.sum_subset hp fun α _ hα => by
        rw [MvPolynomial.notMem_support_iff.mp hα, map_zero, map_zero, zero_mul, add_zero]
    rw [hs (p₁ + p₂) (Finset.subset_union_left.trans Finset.subset_union_left),
      hs p₁ (Finset.subset_union_right.trans Finset.subset_union_left),
      hs p₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.coeff_add, map_add, map_add]; ring
  map_smul' := fun r p => by
    have hsub : (r • p).support ⊆ p.support := by
      intro α hα
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul] at hα
      rw [MvPolynomial.mem_support_iff]
      intro h0; rw [h0, smul_zero] at hα; exact hα rfl
    rw [Finset.sum_subset hsub (fun α _ hα => by
      rw [MvPolynomial.notMem_support_iff.mp hα, map_zero, map_zero, zero_mul, add_zero]),
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.coeff_smul, D0.map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

private lemma mvPoly_liftDer_apply {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    [Algebra R k] [IsScalarTower k R k] {m : ℕ}
    (φR : R →ₐ[k] k) (D0 : Derivation k R k) (c : Fin m → k) (p : MvPolynomial (Fin m) R) :
    mvPoly_liftDer φR D0 c p =
      ∑ α ∈ p.support, (D0 (p.coeff α) + φR (p.coeff α) * ∑ j : Fin m, (α j : k) * c j) := rfl

private lemma mvPoly_liftDer_mono {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    [Algebra R k] [IsScalarTower k R k] {m : ℕ}
    (φR : R →ₐ[k] k) (D0 : Derivation k R k) (c : Fin m → k) (α : Fin m →₀ ℕ) (x : R) :
    mvPoly_liftDer φR D0 c (MvPolynomial.monomial α x) =
      D0 x + φR x * ∑ j : Fin m, (α j : k) * c j := by
  classical
  by_cases hx : x = 0
  · subst hx; simp only [map_zero, zero_mul, add_zero]
  · rw [mvPoly_liftDer_apply, MvPolynomial.support_monomial, if_neg hx, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

private lemma mvPoly_liftDer_leibniz {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    [Algebra R k] [IsScalarTower k R k] {m : ℕ}
    (φR : R →ₐ[k] k) (hφ : ∀ (a : R) (r : k), a • r = φR a * r)
    (D0 : Derivation k R k) (c : Fin m → k) (p q : MvPolynomial (Fin m) R) :
    mvPoly_liftDer φR D0 c (p * q) =
      (∑ α ∈ p.support, φR (p.coeff α)) * mvPoly_liftDer φR D0 c q +
      (∑ β ∈ q.support, φR (q.coeff β)) * mvPoly_liftDer φR D0 c p := by
  conv_lhs => rw [MvPolynomial.as_sum p, MvPolynomial.as_sum q, Finset.sum_mul]
  rw [map_sum]
  have hL_p : mvPoly_liftDer φR D0 c p = ∑ α ∈ p.support, mvPoly_liftDer φR D0 c (MvPolynomial.monomial α (p.coeff α)) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum]
  have hL_q : mvPoly_liftDer φR D0 c q = ∑ β ∈ q.support, mvPoly_liftDer φR D0 c (MvPolynomial.monomial β (q.coeff β)) := by
    conv_lhs => rw [MvPolynomial.as_sum q]
    rw [map_sum]
  rw [hL_p, hL_q, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [MvPolynomial.monomial_mul, mvPoly_liftDer_mono, mvPoly_liftDer_mono, mvPoly_liftDer_mono,
    D0.leibniz, hφ, hφ, map_mul]
  have hsum_add : (∑ j : Fin m, (((α + β) j : ℕ) : k) * c j) =
      (∑ j : Fin m, (α j : k) * c j) + (∑ j : Fin m, (β j : k) * c j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_; simp [add_mul]
  rw [hsum_add]; ring

private lemma le_pointDerFinrank_of_quot {k P B V : Type} [Field k] [CommRing B]
    [Algebra k B] [Add P] [Mul P] [One P] [SMul k P] [AddCommGroup V] [Module k V]
    (π : P → B) (hπ_add : ∀ p q, π (p + q) = π p + π q)
    (hπ_mul : ∀ p q, π (p * q) = π p * π q)
    (hπ_smul : ∀ (r : k) p, π (r • p) = r • π p)
    (hπ_one : π 1 = 1) (hπ_surj : Function.Surjective π)
    (ψ : B →ₐ[k] k) (hfin : pointDerFinite ψ)
    (L : V → P → k)
    (hL_add_p : ∀ v p q, L v (p + q) = L v p + L v q)
    (hL_smul_p : ∀ v (r : k) p, L v (r • p) = r * L v p)
    (hL_one : ∀ v, L v 1 = 0)
    (hL_leib : ∀ v p q, L v (p * q) = ψ (π p) * L v q + ψ (π q) * L v p)
    (hL_eq : ∀ v p q, π p = π q → L v p = L v q)
    (hL_add_v : ∀ v₁ v₂ p, L (v₁ + v₂) p = L v₁ p + L v₂ p)
    (hL_smul_v : ∀ (r : k) v p, L (r • v) p = r * L v p)
    (hL_inj : ∀ v, (∀ p, L v p = 0) → v = 0) :
    Module.finrank k V ≤ pointDerFinrank ψ := by
  let : Algebra B k := ψ.toRingHom.toAlgebra
  let : IsScalarTower k B k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = ψ (algebraMap k B r); rw [AlgHom.commutes]; rfl)
  have : Module.Finite k (Derivation k B k) := hfin
  let G : V →ₗ[k] Derivation k B k :=
    { toFun := fun v =>
        { toFun := fun f => L v (Classical.choose (hπ_surj f))
          map_add' := fun f₁ f₂ => by
            have heq := hL_eq v (Classical.choose (hπ_surj (f₁ + f₂)))
              (Classical.choose (hπ_surj f₁) + Classical.choose (hπ_surj f₂))
              (by rw [hπ_add, Classical.choose_spec (hπ_surj (f₁ + f₂)),
                Classical.choose_spec (hπ_surj f₁), Classical.choose_spec (hπ_surj f₂)])
            rw [heq, hL_add_p]
          map_smul' := fun r f => by
            have heq := hL_eq v (Classical.choose (hπ_surj (r • f)))
              (r • Classical.choose (hπ_surj f))
              (by rw [hπ_smul, Classical.choose_spec (hπ_surj (r • f)), Classical.choose_spec (hπ_surj f)])
            rw [heq, hL_smul_p]; rfl
          map_one_eq_zero' := by
            have heq := hL_eq v (Classical.choose (hπ_surj 1)) 1
              (by rw [hπ_one, Classical.choose_spec (hπ_surj 1)])
            exact heq.trans (hL_one v)
          leibniz' := fun f₁ f₂ => by
            let p₁ := Classical.choose (hπ_surj f₁)
            let p₂ := Classical.choose (hπ_surj f₂)
            have hp₁ : π p₁ = f₁ := Classical.choose_spec (hπ_surj f₁)
            have hp₂ : π p₂ = f₂ := Classical.choose_spec (hπ_surj f₂)
            have heq := hL_eq v (Classical.choose (hπ_surj (f₁ * f₂))) (p₁ * p₂)
              (by rw [hπ_mul, Classical.choose_spec (hπ_surj (f₁ * f₂)), hp₁, hp₂])
            change L v (Classical.choose (hπ_surj (f₁ * f₂))) = ψ f₁ * L v p₂ + ψ f₂ * L v p₁
            rw [heq, hL_leib, hp₁, hp₂] }
      map_add' := fun v₁ v₂ => by ext f; exact hL_add_v v₁ v₂ (Classical.choose (hπ_surj f))
      map_smul' := fun r v => by ext f; exact hL_smul_v r v (Classical.choose (hπ_surj f)) }
  have hG_inj : Function.Injective G := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    refine hL_inj v fun p => ?_
    have heq := hL_eq v p (Classical.choose (hπ_surj (π p))) (Classical.choose_spec (hπ_surj (π p))).symm
    exact heq.trans (congr_arg (fun D : Derivation k B k => D (π p)) hv)
  exact LinearMap.finrank_le_finrank_of_injective hG_inj

private lemma b0_π_surj_and_eval (k : Type) [Field k]
    (m u n : ℕ) (hmu : m + u = 2) (a : Fin m → ℤ) (ha_ne : ∀ j, a j ≠ 0) (hn : 2 ≤ n) :
    let ψ0_sing : B0Alg k m u a n →ₐ[k] k :=
      invGrpEval (permG0Type m u a n) (1 : Multiplicative (G0Type m u a n) →* kˣ)
    let φR_sing : InvTorusSubalg k n →ₐ[k] k :=
      (torusEval k (fun _ => 1) (fun _ => 1)).comp (InvTorusSubalg k n).val
    Function.Surjective (b0_π k m u hmu a n) ∧
      ∀ p : MvPolynomial (Fin m) (InvTorusSubalg k n),
        ψ0_sing (b0_π k m u hmu a n p) = ∑ α ∈ p.support, φR_sing (p.coeff α) := by
  let ψ0_sing : B0Alg k m u a n →ₐ[k] k :=
    invGrpEval (permG0Type m u a n) (1 : Multiplicative (G0Type m u a n) →* kˣ)
  let φR_sing : InvTorusSubalg k n →ₐ[k] k :=
    (torusEval k (fun _ => 1) (fun _ => 1)).comp (InvTorusSubalg k n).val
  have hcomp_sing : ψ0_sing.comp (b0_ιR0 k m u hmu a n) = φR_sing := by
    ext f
    change ((AddMonoidAlgebra.lift k k (G0Type m u a n) (Units.coeHom k |>.comp (1 : Multiplicative (G0Type m u a n) →* kˣ))).comp
      (AddMonoidAlgebra.mapDomainAlgHom k k (b0_embTorus m u hmu a n))) f.1 =
      torusEval k (fun _ => 1) (fun _ => 1) f.1
    refine AlgHom.congr_fun ?_ f.1
    apply ama_algHom_ext; intro x
    simp [torusEval]
  have hπ_C : ∀ x : InvTorusSubalg k n, b0_π k m u hmu a n (MvPolynomial.C x) = b0_ιR0 k m u hmu a n x := fun x => by
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C x) = _; simp
  have hπ_X : ∀ j : Fin m, b0_π k m u hmu a n (MvPolynomial.X j) = b0_Y_gen k m u a n j := fun j => by
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X j) = _; simp
  refine ⟨fun f => ?_, fun p => ?_⟩
  · obtain ⟨c, rfl⟩ := b0_decomp k m u n hmu a ha_ne hn f
    refine ⟨∑ r : (∀ j : Fin m, Fin (a j).natAbs),
      MvPolynomial.C (c r) * ∏ j : Fin m, (MvPolynomial.X j) ^ (r j).1, ?_⟩
    simp [map_sum, map_mul, map_prod, map_pow, hπ_C, hπ_X]
  · conv_lhs => rw [MvPolynomial.as_sum p, map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_mul]
    have hC : ψ0_sing (b0_π k m u hmu a n (MvPolynomial.C (p.coeff α))) = φR_sing (p.coeff α) := by
      rw [hπ_C]; exact AlgHom.congr_fun hcomp_sing (p.coeff α)
    have hX : ψ0_sing (b0_π k m u hmu a n (α.prod fun j e => MvPolynomial.X j ^ e)) = 1 := by
      rw [map_finsuppProd, map_finsuppProd, Finsupp.prod]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [map_pow, map_pow, hπ_X]
      have hY1 : ψ0_sing (b0_Y_gen k m u a n j) = 1 := by
        simp [ψ0_sing, invGrpEval, b0_Y_gen, AddMonoidAlgebra.lift_single]
      simp [hY1]
    rw [hC, hX, mul_one]

private lemma ideal_span_induction_lift {k P B : Type} [CommSemiring k] [Semiring P] [Semiring B]
    [Algebra k P] [Algebra k B] {m : ℕ}
    (π : P →ₐ[k] B) (ψ : B →ₐ[k] k) (L : P →ₗ[k] k)
    (hL_leib : ∀ p q, L (p * q) = ψ (π p) * L q + ψ (π q) * L p)
    (gen : Fin m → P) (hπ_gen : ∀ j, π (gen j) = 0) (hL_gen : ∀ j, L (gen j) = 0)
    {p : P} (hp : p ∈ Ideal.span (Set.range gen)) : L p = 0 := by
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
    (fun b q hq h => by
      rw [smul_eq_mul, hL_leib, h, mul_zero, zero_add]
      have hπq : π q = 0 := Submodule.span_induction
        (fun _ ⟨j, hj⟩ => by rw [← hj]; exact hπ_gen j) (by simp)
        (fun _ _ _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
        (fun c _ _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hq
      rw [hπq, map_zero, zero_mul]) hp
  rintro _ ⟨j, rfl⟩; exact hL_gen j

private lemma b0_sing_finrank_ge (k : Type) [Field k]
    (m u n : ℕ) (hmu : m + u = 2) (a : Fin m → ℤ) (ha_ne : ∀ j, a j ≠ 0) (hn : 2 ≤ n)
    (hcase : (2 : k) = 0 ∨ 3 ≤ n)
    (hfin : pointDerFinite (invGrpEval (permG0Type m u a n) (1 : Multiplicative (G0Type m u a n) →* kˣ))) :
    2 * n + 1 ≤ pointDerFinrank (invGrpEval (permG0Type m u a n) (1 : Multiplicative (G0Type m u a n) →* kˣ)) := by
  let ψ0_sing : B0Alg k m u a n →ₐ[k] k :=
    invGrpEval (permG0Type m u a n) (1 : Multiplicative (G0Type m u a n) →* kˣ)
  let φR_sing : InvTorusSubalg k n →ₐ[k] k :=
    (torusEval k (fun _ => 1) (fun _ => 1)).comp (InvTorusSubalg k n).val
  let : Algebra (InvTorusSubalg k n) k := φR_sing.toRingHom.toAlgebra
  let : IsScalarTower k (InvTorusSubalg k n) k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = φR_sing (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
  obtain ⟨ι_sing, hι_sing_inj⟩ := pointDer_invTorus_sing_inj k hn hcase
  let L' : ((Fin (2 * n + 1) → k) × (Fin m → k)) →ₗ[k] (Fin m → k) :=
    { toFun := fun ⟨v, c⟩ j => ((a j).natAbs : k) * c j - (ι_sing v) (b0_u_elt k m u hmu a n j)
      map_add' := fun _ _ => by ext j; simp; ring
      map_smul' := fun r _ => by ext j; simp; ring }
  let π := b0_π k m u hmu a n
  have hπ_C : ∀ x : InvTorusSubalg k n, π (MvPolynomial.C x) = b0_ιR0 k m u hmu a n x := fun x => by
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C x) = _; simp
  have hπ_X : ∀ j : Fin m, π (MvPolynomial.X j) = b0_Y_gen k m u a n j := fun j => by
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X j) = _; simp
  obtain ⟨hπ_surj, hψ_π⟩ := b0_π_surj_and_eval k m u n hmu a ha_ne hn
  let liftDer : LinearMap.ker L' → (MvPolynomial (Fin m) (InvTorusSubalg k n) →ₗ[k] k) :=
    fun z => mvPoly_liftDer φR_sing (ι_sing z.1.1) z.1.2
  have hlift_mono : ∀ (z : LinearMap.ker L') (α : Fin m →₀ ℕ) (x : InvTorusSubalg k n),
      liftDer z (MvPolynomial.monomial α x) =
        (ι_sing z.1.1) x + φR_sing x * ∑ j : Fin m, (α j : k) * z.1.2 j :=
    fun z α x => mvPoly_liftDer_mono φR_sing (ι_sing z.1.1) z.1.2 α x
  have hlift_leibniz : ∀ (z : LinearMap.ker L') (p q : MvPolynomial (Fin m) (InvTorusSubalg k n)),
      liftDer z (p * q) = ψ0_sing (π p) * liftDer z q + ψ0_sing (π q) * liftDer z p := fun z p q => by
    rw [hψ_π p, hψ_π q]
    exact mvPoly_liftDer_leibniz φR_sing (fun _ _ => rfl) (ι_sing z.1.1) z.1.2 p q
  have hlift_ker : ∀ (z : LinearMap.ker L') (p : MvPolynomial (Fin m) (InvTorusSubalg k n)),
      π p = 0 → liftDer z p = 0 := by
    intro z p hp
    refine ideal_span_induction_lift π ψ0_sing (liftDer z) (hlift_leibniz z)
      (fun j : Fin m => (MvPolynomial.X j : MvPolynomial (Fin m) (InvTorusSubalg k n)) ^ (a j).natAbs -
        MvPolynomial.C (b0_u_elt k m u hmu a n j))
      (fun j => by simp [π, hπ_X, hπ_C, map_sub, map_pow, b0_Y_pow k m u hmu a ha_ne n j])
      (fun j => by
        rw [map_sub, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply, hlift_mono, hlift_mono]
        have hz := congr_fun (LinearMap.mem_ker.mp z.2) j
        simp only [L', LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hz
        rw [(ι_sing z.1.1).map_one_eq_zero, map_one, zero_add, one_mul, Finset.sum_eq_single j]
        · simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero,
            zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
          exact hz
        · intro j' _ hj'; simp [Finsupp.single_eq_of_ne hj']
        · intro hnot; exact absurd (Finset.mem_univ j) hnot)
      (b0_ker_π k m u n hmu a ha_ne hn p hp)
  have hker_rk := LinearMap.finrank_range_add_finrank_ker L'
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hker_rk
  have hrange_le : Module.finrank k (LinearMap.range L') ≤ m := by
    calc Module.finrank k (LinearMap.range L')
        ≤ Module.finrank k (Fin m → k) := Submodule.finrank_le _
      _ = m := by rw [Module.finrank_pi, Fintype.card_fin]
  have hker_ge : 2 * n + 1 ≤ Module.finrank k (LinearMap.ker L') := by omega
  have hL_one : ∀ z : LinearMap.ker L', liftDer z 1 = 0 := fun z => by
    have h1 : (1 : MvPolynomial (Fin m) (InvTorusSubalg k n)) = MvPolynomial.monomial 0 1 := by
      rw [← MvPolynomial.C_apply, map_one]
    rw [h1, hlift_mono, (ι_sing z.1.1).map_one_eq_zero]; simp
  have hL_add : ∀ (z₁ z₂ : LinearMap.ker L') (p : MvPolynomial (Fin m) (InvTorusSubalg k n)),
      liftDer (z₁ + z₂) p = liftDer z₁ p + liftDer z₂ p := fun z₁ z₂ p => by
    simp only [liftDer, mvPoly_liftDer_apply, Submodule.coe_add, Prod.fst_add,
      Prod.snd_add, map_add, Derivation.add_apply, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp_rw [mul_add, Finset.sum_add_distrib]; ring
  have hL_smul : ∀ (r : k) (z : LinearMap.ker L') (p : MvPolynomial (Fin m) (InvTorusSubalg k n)),
      liftDer (r • z) p = r * liftDer z p := fun r z p => by
    simp only [liftDer, mvPoly_liftDer_apply, Submodule.coe_smul, Prod.smul_fst,
      Prod.smul_snd, map_smul, Derivation.smul_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hsm : ∑ j : Fin m, (α j : k) * (r * z.1.2 j) = r * ∑ j : Fin m, (α j : k) * z.1.2 j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsm]; ring
  have hL_inj : ∀ z : LinearMap.ker L',
      (∀ p : MvPolynomial (Fin m) (InvTorusSubalg k n), liftDer z p = 0) → z = 0 := fun z hval => by
    have hv0 : z.1.1 = 0 := by
      apply hι_sing_inj
      rw [map_zero]; ext x
      have h1 := hval (MvPolynomial.C x)
      rw [MvPolynomial.C_apply, hlift_mono] at h1
      simpa using h1
    have hc0 : z.1.2 = 0 := by
      ext j
      have h1 := hval (MvPolynomial.X j)
      rw [MvPolynomial.X, hlift_mono, (ι_sing z.1.1).map_one_eq_zero, map_one, zero_add, one_mul,
        Finset.sum_eq_single j] at h1
      · simpa using h1
      · intro j' _ hj'; simp [Finsupp.single_eq_of_ne hj']
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    exact Subtype.ext (Prod.ext hv0 hc0)
  have hL_eq : ∀ (z : LinearMap.ker L') (p q : MvPolynomial (Fin m) (InvTorusSubalg k n)),
      π p = π q → liftDer z p = liftDer z q := fun z p q hpq => by
    have h0 := hlift_ker z (p - q) (by rw [map_sub, hpq, sub_self])
    rw [map_sub, sub_eq_zero] at h0; exact h0
  exact le_trans hker_ge (le_pointDerFinrank_of_quot (fun p => π p) (fun p q => map_add π p q)
    (fun p q => map_mul π p q) (fun r p => map_smul π r p) (map_one π) hπ_surj ψ0_sing hfin
    (fun z p => liftDer z p) (fun z p q => map_add (liftDer z) p q)
    (fun z r p => by rw [map_smul, smul_eq_mul]) hL_one hlift_leibniz hL_eq
    hL_add hL_smul hL_inj)

private def subalgEquivOfDomCongr {k G₁ G₂ : Type} [Field k] [AddCommGroup G₁] [AddCommGroup G₂]
    (A₁ : Subalgebra k (AddMonoidAlgebra k G₁)) (A₂ : Subalgebra k (AddMonoidAlgebra k G₂))
    (e : G₁ ≃+ G₂)
    (h₁ : ∀ f ∈ A₁, AddMonoidAlgebra.domCongr k k e f ∈ A₂)
    (h₂ : ∀ f ∈ A₂, AddMonoidAlgebra.domCongr k k e.symm f ∈ A₁) :
    A₁ ≃ₐ[k] A₂ :=
  AlgEquiv.ofAlgHom
    { toFun := fun f => ⟨AddMonoidAlgebra.domCongr k k e f.1, h₁ f.1 f.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      commutes' := fun c => Subtype.ext (AlgEquiv.commutes _ c) }
    { toFun := fun f => ⟨AddMonoidAlgebra.domCongr k k e.symm f.1, h₂ f.1 f.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      commutes' := fun c => Subtype.ext (AlgEquiv.commutes _ c) }
    (AlgHom.ext fun f => Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun p => by
      change (AddMonoidAlgebra.domCongr k k e (AddMonoidAlgebra.domCongr k k e.symm f.1)).coeff p = f.1.coeff p
      simp [AddMonoidAlgebra.coeff_domCongr])))
    (AlgHom.ext fun f => Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun g => by
      change (AddMonoidAlgebra.domCongr k k e.symm (AddMonoidAlgebra.domCongr k k e f.1)).coeff g = f.1.coeff g
      simp [AddMonoidAlgebra.coeff_domCongr])))

private lemma diagGroup_loc_equiv (k : Type) [Field k] (F : SmoothSurfaceFan) (n : ℕ) (hn : 2 ≤ n) :
    ∃ (m u : ℕ) (_ : m + u = 2) (a : Fin m → ℤ) (_ : ∀ j, a j ≠ 0)
      (compIdx : Type) (_ : Fintype compIdx) (_ : DecidableEq compIdx),
      Nonempty (LocOpenCox k F n ≃ₐ[k] InvGrpProdSubalg k (G0Type m u a n) compIdx n (permG0Type m u a n)) := by
  let N : Submodule ℤ (F.rays → ℤ) := (divMap F).range.toIntSubmodule
  let ⟨m, snf⟩ := N.smithNormalForm (Pi.basisFun ℤ F.rays)
  have ha_ne : ∀ j : Fin m, snf.a j ≠ 0 := by
    intro j h0
    have hbn : (snf.bN j : F.rays → ℤ) = 0 := by rw [snf.snf j, h0, zero_smul]
    exact snf.bN.ne_zero j (Subtype.ext hbn)
  have hmem_N : ∀ x : F.rays → ℤ, x ∈ (divMap F).range ↔
      (∀ ρ : F.rays, ρ ∉ Set.range snf.f → snf.bM.repr x ρ = 0) ∧
      (∀ j : Fin m, snf.a j ∣ snf.bM.repr x (snf.f j)) := by
    intro x
    constructor
    · intro hx
      refine ⟨fun ρ hρ => snf.repr_eq_zero_of_notMem_range ⟨x, hx⟩ hρ, fun j => ?_⟩
      refine ⟨snf.bN.repr ⟨x, hx⟩ j, ?_⟩
      have h1 := snf.repr_apply_embedding_eq_repr_smul (m := ⟨x, hx⟩) (i := j)
      simpa [map_smul, smul_eq_mul] using h1
    · rintro ⟨hzero, hdvd⟩
      choose c hc using hdvd
      have hx_eq : x = ∑ j : Fin m, c j • (snf.bN j : F.rays → ℤ) := by
        rw [← snf.bM.sum_repr x]
        have hsub : Finset.image snf.f Finset.univ ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image (fun j₁ _ j₂ _ h => snf.f.injective h)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [snf.snf j, smul_smul, mul_comm, ← hc j]
        · intro ρ _ hρ
          have hnot : ρ ∉ Set.range snf.f := by
            rintro ⟨j, rfl⟩
            exact hρ (Finset.mem_image_of_mem snf.f (Finset.mem_univ j))
          rw [hzero ρ hnot, zero_smul]
      rw [hx_eq]
      exact Submodule.sum_mem N fun j _ => N.smul_mem (c j) (snf.bN j).2
  obtain ⟨u, ⟨eU⟩⟩ := addSubgroup_fin_int_equiv 2 (UnitLattice F)
  have hmu : m + u = 2 := by
    have hex : ∀ j : Fin m, ∃ v : Fin 2 → ℤ, divMap F v = (snf.bN j : F.rays → ℤ) :=
      fun j => (snf.bN j).2
    choose liftN hliftN using hex
    let toFin2 : (Fin m → ℤ) × (Fin u → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
      { toFun := fun p => (∑ j : Fin m, p.1 j • liftN j) + (eU.symm p.2).1
        map_add' := fun p q => by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib,
            map_add, AddSubgroup.coe_add]
          abel
        map_smul' := fun r p => by
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
            Finset.smul_sum, RingHom.id_apply, smul_add]
          congr 1
          exact congr_arg Subtype.val (map_zsmul eU.symm r p.2) }
    have hbij : Function.Bijective toFin2 := by
      constructor
      · intro p q hpq
        have hdiff : toFin2 (p - q) = 0 := by rw [map_sub, hpq, sub_self]
        have hdiv : divMap F (toFin2 (p - q)) = 0 := by rw [hdiff, map_zero]
        have hdiv_eval : divMap F (toFin2 (p - q)) =
            ∑ j : Fin m, (p.1 j - q.1 j) • (snf.bN j : F.rays → ℤ) := by
          simp only [toFin2, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sub, Prod.snd_sub,
            Pi.sub_apply, map_add, map_sum, map_zsmul, hliftN]
          have hu0 : divMap F (eU.symm (p.2 - q.2)).1 = 0 := (eU.symm (p.2 - q.2)).2
          rw [hu0, add_zero]
        rw [hdiv_eval] at hdiv
        have hp1 : p.1 = q.1 := by
          ext j
          have hlin := Fintype.linearIndependent_iff.mp snf.bN.linearIndependent
            (fun l => p.1 l - q.1 l) (Subtype.ext (by simpa using hdiv)) j
          omega
        have hp2 : p.2 = q.2 := by
          have h0 : (eU.symm (p.2 - q.2)).1 = 0 := by simpa [toFin2, hp1] using hdiff
          have h0' : p.2 - q.2 = 0 := eU.symm.injective (Subtype.ext (by simpa using h0))
          exact sub_eq_zero.mp h0'
        exact Prod.ext hp1 hp2
      · intro v
        let c : Fin m → ℤ := fun j => snf.bN.repr ⟨divMap F v, ⟨v, rfl⟩⟩ j
        let rem : Fin 2 → ℤ := v - ∑ j : Fin m, c j • liftN j
        have hrem : rem ∈ UnitLattice F := by
          change divMap F rem = 0
          simp only [rem, map_sub, map_sum, map_zsmul, hliftN]
          have hrep : ∑ j : Fin m, c j • (snf.bN j : F.rays → ℤ) = divMap F v := by
            have h1 := snf.bN.sum_repr ⟨divMap F v, ⟨v, rfl⟩⟩
            have h2 := congr_arg (fun z : N => (z : F.rays → ℤ)) h1
            rw [AddSubmonoidClass.coe_finsetSum] at h2
            simpa [c] using h2
          rw [hrep, sub_self]
        refine ⟨(c, eU ⟨rem, hrem⟩), ?_⟩
        simp only [toFin2, LinearMap.coe_mk, AddHom.coe_mk, eU.symm_apply_apply, rem]
        abel
    let eZ : ((Fin m → ℤ) × (Fin u → ℤ)) ≃ₗ[ℤ] (Fin 2 → ℤ) := LinearEquiv.ofBijective toFin2 hbij
    have hr := LinearEquiv.finrank_eq eZ
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hr
    exact hr
  let : DecidablePred (· ∈ Set.range snf.f) := fun ρ =>
    decidable_of_iff (ρ ∈ Finset.image snf.f Finset.univ) (by simp [Set.mem_range])
  let compIdx := {ρ : F.rays // ρ ∉ Set.range snf.f}
  let G0 := G0Type m u snf.a n
  let permG0 := permG0Type m u snf.a n
  let i0 : Fin n := ⟨0, by omega⟩
  let eDiag : DiagGroup F n ≃+ (G0 × (compIdx → ℤ)) :=
    { toFun := fun g =>
        ((⟨fun i j => snf.bM.repr (g.1 i).1 (snf.f j), fun i₁ i₂ j => by
            have hd := ((hmem_N ((g.1 i₁).1 - (g.1 i₂).1)).mp (g.2 i₁ i₂)).2 j
            simpa [map_sub] using hd⟩,
          fun i => eU (g.1 i).2),
         fun ρ => snf.bM.repr (g.1 i0).1 ρ.1)
      invFun := fun p =>
        ⟨fun i =>
          (snf.bM.repr.symm (Finsupp.equivFunOnFinite.symm fun ρ =>
              if h : ρ ∈ Set.range snf.f then p.1.1.1 i (Classical.choose h)
              else p.2 ⟨ρ, h⟩),
           eU.symm (p.1.2 i)),
         fun i₁ i₂ => by
           rw [hmem_N]
           constructor
           · intro ρ hρ
             simp only [map_sub, Finsupp.coe_sub, Pi.sub_apply, LinearEquiv.apply_symm_apply,
               Finsupp.equivFunOnFinite_symm_apply_apply, dif_neg hρ, sub_self]
           · intro j
             have hmem : snf.f j ∈ Set.range snf.f := ⟨j, rfl⟩
             have hch : Classical.choose hmem = j := snf.f.injective (Classical.choose_spec hmem)
             simp only [map_sub, Finsupp.coe_sub, Pi.sub_apply, LinearEquiv.apply_symm_apply,
               Finsupp.equivFunOnFinite_symm_apply_apply, dif_pos hmem, hch]
             exact p.1.1.2 i₁ i₂ j⟩
      left_inv := fun g => by
        apply Subtype.ext; funext i; apply Prod.ext
        · apply snf.bM.repr.injective
          ext ρ
          simp only [LinearEquiv.apply_symm_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
          split_ifs with h
          · rw [Classical.choose_spec h]
          · have h0 := ((hmem_N ((g.1 i0).1 - (g.1 i).1)).mp (g.2 i0 i)).1 ρ h
            rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, sub_eq_zero] at h0
            exact h0
        · exact eU.symm_apply_apply (g.1 i).2
      right_inv := fun ⟨⟨w, z⟩, c⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · apply Subtype.ext; ext i j
          have hmem : snf.f j ∈ Set.range snf.f := ⟨j, rfl⟩
          have hch : Classical.choose hmem = j := snf.f.injective (Classical.choose_spec hmem)
          simp only [LinearEquiv.apply_symm_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
            dif_pos hmem, hch]
        · ext i l; exact congr_fun (eU.apply_symm_apply (z i)) l
        · ext ⟨ρ, hρ⟩
          simp only [LinearEquiv.apply_symm_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
            dif_neg hρ]
      map_add' := fun g₁ g₂ => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · apply Subtype.ext; ext i j
          change snf.bM.repr ((g₁.1 i).1 + (g₂.1 i).1) (snf.f j) =
            snf.bM.repr (g₁.1 i).1 (snf.f j) + snf.bM.repr (g₂.1 i).1 (snf.f j)
          simp [map_add]
        · ext i l
          change eU ((g₁.1 i).2 + (g₂.1 i).2) l = eU (g₁.1 i).2 l + eU (g₂.1 i).2 l
          simp [map_add]
        · ext ⟨ρ, hρ⟩
          change snf.bM.repr ((g₁.1 i0).1 + (g₂.1 i0).1) ρ =
            snf.bM.repr (g₁.1 i0).1 ρ + snf.bM.repr (g₂.1 i0).1 ρ
          simp [map_add] }
  have heDiag_equiv : ∀ (σ : Equiv.Perm (Fin n)) (g : DiagGroup F n),
      eDiag (permDiagGroup F n σ g) = (permG0 σ (eDiag g).1, (eDiag g).2) := by
    intro σ g
    refine Prod.ext (Prod.ext (Subtype.ext (funext fun i => funext fun j => rfl))
      (funext fun i => rfl)) (funext fun ⟨ρ, hρ⟩ => ?_)
    have h0 := ((hmem_N ((g.1 (σ⁻¹ i0)).1 - (g.1 i0).1)).mp (g.2 (σ⁻¹ i0) i0)).1 ρ hρ
    rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, sub_eq_zero] at h0
    exact h0
  let B := InvGrpProdSubalg k G0 compIdx n permG0
  let eLocB : LocOpenCox k F n ≃ₐ[k] B :=
    subalgEquivOfDomCongr (LocOpenCox k F n) B eDiag
      (fun f hf σ hσ => by
        have hcomm : AddMonoidAlgebra.domCongr k k ((permG0 σ).prodCongr (AddEquiv.refl (compIdx → ℤ)))
            (AddMonoidAlgebra.domCongr k k eDiag f) =
            AddMonoidAlgebra.domCongr k k eDiag (permDiagGroupRing k F n σ f) := by
          apply AddMonoidAlgebra.ext; ext ⟨g0, c⟩
          simp only [permDiagGroupRing, AddMonoidAlgebra.coeff_domCongr]
          congr 1
        rw [hcomm, hf σ hσ])
      (fun f hf σ hσ => by
        have hcomm : permDiagGroupRing k F n σ (AddMonoidAlgebra.domCongr k k eDiag.symm f) =
            AddMonoidAlgebra.domCongr k k eDiag.symm
              (AddMonoidAlgebra.domCongr k k ((permG0 σ).prodCongr (AddEquiv.refl (compIdx → ℤ))) f) := by
          apply AddMonoidAlgebra.ext; ext g
          simp only [permDiagGroupRing, AddMonoidAlgebra.coeff_domCongr, AddEquiv.symm_symm]
          congr 1
          have h1 : ∀ y : DiagGroup F n, (permDiagGroup F n σ).symm y = permDiagGroup F n σ⁻¹ y := fun y =>
            Subtype.ext (funext fun i => by change y.1 (σ i) = y.1 (σ⁻¹⁻¹ i); rw [inv_inv])
          have h2 : ∀ p : G0 × (compIdx → ℤ),
              ((permG0 σ).prodCongr (AddEquiv.refl (compIdx → ℤ))).symm p = (permG0 σ⁻¹ p.1, p.2) := fun ⟨g0, c⟩ =>
            Prod.ext (Prod.ext
              (Subtype.ext (funext fun i => funext fun j => by change g0.1.1 (σ i) j = g0.1.1 (σ⁻¹⁻¹ i) j; rw [inv_inv]))
              (funext fun i => funext fun l => by change g0.2 (σ i) l = g0.2 (σ⁻¹⁻¹ i) l; rw [inv_inv])) rfl
          rw [h1, h2, heDiag_equiv]
        rw [hcomm, hf σ hσ])
  exact ⟨m, u, hmu, snf.a, ha_ne, compIdx, inferInstance, inferInstance, ⟨eLocB⟩⟩

/-- Obstruction 1: Over an algebraically closed field `k`, if `(2 : k) = 0` or `3 ≤ n` (with
`2 ≤ n`), then NO smooth toric surface fan `F` admits `HasToricHilbOpenCoxModel k F n`. -/
private lemma obstruction_modular_or_ge3 (k : Type) [Field k] [IsAlgClosed k]
    (F : SmoothSurfaceFan) (n : ℕ) (hn : 2 ≤ n) (hcase : (2 : k) = 0 ∨ 3 ≤ n) :
    ¬ HasToricHilbOpenCoxModel k F n := by
  rintro ⟨Δ', _, e, _, _⟩
  obtain ⟨m, u, hmu, a, ha_ne, compIdx, _, _, ⟨eLocB⟩⟩ := diagGroup_loc_equiv k F n hn
  let G0 := G0Type m u a n
  let permG0 := permG0Type m u a n
  let B := InvGrpProdSubalg k G0 compIdx n permG0
  have hB_to_Fan : ∀ (χ : Multiplicative G0 →* kˣ),
      let ψ : B →ₐ[k] k := invGrpProdEval compIdx permG0 χ
      let φ_Fan : FanCoxRing k Δ' →ₐ[k] k :=
        ((ψ.comp eLocB.toAlgHom).comp (hilbOpenToLoc k F n)).comp e.symm.toAlgHom
      (pointDerFinite φ_Fan → pointDerFinite ψ) ∧ pointDerFinrank ψ = pointDerFinrank φ_Fan := by
    intro χ ψ φ_Fan
    let ψLoc : LocOpenCox k F n →ₐ[k] k := ψ.comp eLocB.toAlgHom
    let φH : HilbOpenCoxRing k F n →ₐ[k] k := ψLoc.comp (hilbOpenToLoc k F n)
    obtain ⟨hf1, hr1⟩ := pointDerFinrank_of_algEquiv eLocB ψ
    obtain ⟨hf2, hr2⟩ := pointDerFinrank_of_awayAlg (hilbOpenToLoc k F n) (allRaysElt k F n)
      (locOpenCox_isLocalization_away k F n) ψLoc
    obtain ⟨hf3, hr3⟩ := pointDerFinrank_of_algEquiv e.symm φH
    exact ⟨fun h => hf1 (hf2 (hf3 h)), hr1.trans (hr2.trans hr3)⟩
  obtain ⟨χ_sm, hsm_le⟩ := b0_sm_finrank_le k m u n hmu a ha_ne hn
  let χ_sing : Multiplicative G0 →* kˣ := 1
  let ψ_sm : B →ₐ[k] k := invGrpProdEval compIdx permG0 χ_sm
  let ψ_sing : B →ₐ[k] k := invGrpProdEval compIdx permG0 χ_sing
  let φ_Fan_sm : FanCoxRing k Δ' →ₐ[k] k :=
    ((ψ_sm.comp eLocB.toAlgHom).comp (hilbOpenToLoc k F n)).comp e.symm.toAlgHom
  let φ_Fan_sing : FanCoxRing k Δ' →ₐ[k] k :=
    ((ψ_sing.comp eLocB.toAlgHom).comp (hilbOpenToLoc k F n)).comp e.symm.toAlgHom
  obtain ⟨hFan_fin_sm, hFan_fin_sing, hFan_eq⟩ :=
    constant_pointDer_finrank_fanCoxRing k Δ' φ_Fan_sm φ_Fan_sing
  obtain ⟨hf_sm, hr_sm⟩ := hB_to_Fan χ_sm
  obtain ⟨hf_sing, hr_sing⟩ := hB_to_Fan χ_sing
  obtain ⟨_, hB_sm⟩ := pointDerFinrank_invGrpProd k G0 compIdx n permG0 χ_sm (hf_sm hFan_fin_sm)
  obtain ⟨hfin_B0_sing, hB_sing⟩ := pointDerFinrank_invGrpProd k G0 compIdx n permG0 χ_sing (hf_sing hFan_fin_sing)
  have hsing_ge := b0_sing_finrank_ge k m u n hmu a ha_ne hn hcase hfin_B0_sing
  have hB_eq : pointDerFinrank ψ_sm = pointDerFinrank ψ_sing := hr_sm.trans (hFan_eq.trans hr_sing.symm)
  rw [hB_sm, hB_sing] at hB_eq
  change pointDerFinrank (invGrpEval (permG0Type m u a n) χ_sm) + Fintype.card compIdx =
    pointDerFinrank (invGrpEval (permG0Type m u a n) 1) + Fintype.card compIdx at hB_eq
  omega

/-! ## Section 6: Obstructions 2 and 3 — Global Units and Nontrivial Picard Group (`n = 2`) -/

/-- Over a field `k`, if an `AddCommMonoid M` embeds additively into `Fin N → ℤ`, then every
unit of `AddMonoidAlgebra k M` is a nonzero scalar multiple of a single invertible monomial. -/
private lemma monomial_unit_eq_single {k M : Type} [Field k] [AddCommMonoid M]
    {N : ℕ} (ι : M →+ (Fin N → ℤ)) (hι : Function.Injective ι)
    (u : (AddMonoidAlgebra k M)ˣ) :
    ∃ (m : AddUnits M) (c : kˣ), (u : AddMonoidAlgebra k M) = AddMonoidAlgebra.single m.val (c : k) := by
  classical
  have hlex_lt_add : ∀ {a b c d : Fin N → ℤ},
      toLex a < toLex b → toLex c ≤ toLex d → toLex (a + c) < toLex (b + d) := by
    intro a b c d hab hcd
    rcases lt_or_eq_of_le hcd with hlt | heq
    · rcases hab with ⟨i, hi_eq, hi_lt⟩
      rcases hlt with ⟨j, hj_eq, hj_lt⟩
      by_cases hij : i ≤ j
      · refine ⟨i, fun l hl => ?_, ?_⟩
        · have h1 : a l = b l := hi_eq l hl
          have h2 : c l = d l := hj_eq l (lt_of_lt_of_le hl hij)
          change a l + c l = b l + d l; rw [h1, h2]
        · have h1 : a i < b i := hi_lt
          rcases lt_or_eq_of_le hij with hlt' | rfl
          · have h2 : c i = d i := hj_eq i hlt'
            change a i + c i < b i + d i; omega
          · have h2 : c i < d i := hj_lt
            change a i + c i < b i + d i; omega
      · refine ⟨j, fun l hl => ?_, ?_⟩
        · have h1 : a l = b l := hi_eq l (lt_trans hl (not_le.mp hij))
          have h2 : c l = d l := hj_eq l hl
          change a l + c l = b l + d l; rw [h1, h2]
        · have h1 : a j = b j := hi_eq j (not_le.mp hij)
          have h2 : c j < d j := hj_lt
          change a j + c j < b j + d j; omega
    · have hc : c = d := toLex.injective heq
      subst hc
      rcases hab with ⟨i, hi_eq, hi_lt⟩
      refine ⟨i, fun l hl => ?_, ?_⟩
      · have h1 : a l = b l := hi_eq l hl
        change a l + c l = b l + c l; rw [h1]
      · have h1 : a i < b i := hi_lt
        change a i + c i < b i + c i; omega
  let f : AddMonoidAlgebra k M := (u : AddMonoidAlgebra k M)
  let g : AddMonoidAlgebra k M := ((u⁻¹ : (AddMonoidAlgebra k M)ˣ) : AddMonoidAlgebra k M)
  have hmul1 : f * g = 1 := u.mul_inv
  have hf_ne : f.coeff.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    have hf0 : f = 0 := AddMonoidAlgebra.ext (by rw [AddMonoidAlgebra.coeff_zero]; exact Finsupp.support_eq_empty.mp h)
    rw [hf0, zero_mul] at hmul1; exact zero_ne_one hmul1
  have hg_ne : g.coeff.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    have hg0 : g = 0 := AddMonoidAlgebra.ext (by rw [AddMonoidAlgebra.coeff_zero]; exact Finsupp.support_eq_empty.mp h)
    rw [hg0, mul_zero] at hmul1; exact zero_ne_one hmul1
  obtain ⟨m_max, hm_max_mem, hm_max⟩ :=
    Finset.exists_max_image f.coeff.support (fun m => toLex (ι m)) hf_ne
  obtain ⟨m_min, hm_min_mem, hm_min⟩ :=
    Finset.exists_min_image f.coeff.support (fun m => toLex (ι m)) hf_ne
  obtain ⟨n_max, hn_max_mem, hn_max⟩ :=
    Finset.exists_max_image g.coeff.support (fun m => toLex (ι m)) hg_ne
  obtain ⟨n_min, hn_min_mem, hn_min⟩ :=
    Finset.exists_min_image g.coeff.support (fun m => toLex (ι m)) hg_ne
  have hmax_sum : m_max + n_max = 0 := by
    have hcoeff : (f * g).coeff (m_max + n_max) = f.coeff m_max * g.coeff n_max := by
      rw [AddMonoidAlgebra.coeff_mul]
      rw [Finsupp.sum, Finset.sum_eq_single m_max]
      · rw [Finsupp.sum, Finset.sum_eq_single n_max]
        · simp
        · intro n' hn' hne
          split_ifs with hsum
          · exfalso
            have hlt := hlex_lt_add (lt_of_le_of_ne (hn_max n' hn') (fun heq => hne (hι (toLex.injective heq))))
              (le_refl (toLex (ι m_max)))
            have h1 : ι (n' + m_max) = ι (n_max + m_max) := by rw [add_comm n', add_comm n_max, hsum]
            rw [map_add, map_add] at h1
            exact ne_of_lt hlt (congr_arg toLex h1)
          · rfl
        · intro hnot; exact absurd hn_max_mem hnot
      · intro m' hm' hne
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun n' hn' => ?_
        split_ifs with hsum
        · exfalso
          have hlt := hlex_lt_add (lt_of_le_of_ne (hm_max m' hm') (fun heq => hne (hι (toLex.injective heq))))
            (hn_max n' hn')
          have h1 : ι (m' + n') = ι (m_max + n_max) := congr_arg ι hsum
          rw [map_add, map_add] at h1
          exact ne_of_lt hlt (congr_arg toLex h1)
        · rfl
      · intro hnot; exact absurd hm_max_mem hnot
    have hne : (f * g).coeff (m_max + n_max) ≠ 0 := by
      rw [hcoeff]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hm_max_mem) (Finsupp.mem_support_iff.mp hn_max_mem)
    rw [hmul1, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
    by_contra h0
    exact hne (if_neg (Ne.symm h0))
  have hmin_sum : m_min + n_min = 0 := by
    have hcoeff : (f * g).coeff (m_min + n_min) = f.coeff m_min * g.coeff n_min := by
      rw [AddMonoidAlgebra.coeff_mul]
      rw [Finsupp.sum, Finset.sum_eq_single m_min]
      · rw [Finsupp.sum, Finset.sum_eq_single n_min]
        · simp
        · intro n' hn' hne
          split_ifs with hsum
          · exfalso
            have hlt := hlex_lt_add (lt_of_le_of_ne (hn_min n' hn') (fun heq => hne (hι (toLex.injective heq)).symm))
              (le_refl (toLex (ι m_min)))
            have h1 : ι (n_min + m_min) = ι (n' + m_min) := by rw [add_comm n_min, add_comm n', hsum]
            rw [map_add, map_add] at h1
            exact ne_of_lt hlt (congr_arg toLex h1)
          · rfl
        · intro hnot; exact absurd hn_min_mem hnot
      · intro m' hm' hne
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun n' hn' => ?_
        split_ifs with hsum
        · exfalso
          have hlt := hlex_lt_add (lt_of_le_of_ne (hm_min m' hm') (fun heq => hne (hι (toLex.injective heq)).symm))
            (hn_min n' hn')
          have h1 : ι (m_min + n_min) = ι (m' + n') := congr_arg ι hsum.symm
          rw [map_add, map_add] at h1
          exact ne_of_lt hlt (congr_arg toLex h1)
        · rfl
      · intro hnot; exact absurd hm_min_mem hnot
    have hne : (f * g).coeff (m_min + n_min) ≠ 0 := by
      rw [hcoeff]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hm_min_mem) (Finsupp.mem_support_iff.mp hn_min_mem)
    rw [hmul1, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
    by_contra h0
    exact hne (if_neg (Ne.symm h0))
  have hm_eq : m_min = m_max := by
    by_contra hne
    have hlt := hlex_lt_add (lt_of_le_of_ne (hm_min m_max hm_max_mem) (fun heq => hne (hι (toLex.injective heq))))
      (hn_min n_max hn_max_mem)
    have h1 : ι (m_min + n_min) = ι (m_max + n_max) := by rw [hmin_sum, hmax_sum]
    rw [map_add, map_add] at h1
    exact ne_of_lt hlt (congr_arg toLex h1)
  have hsupp : f.coeff.support = {m_max} := by
    ext m
    simp only [Finset.mem_singleton]
    constructor
    · intro hm
      have hle1 : toLex (ι m) ≤ toLex (ι m_max) := hm_max m hm
      have hle2 : toLex (ι m_max) ≤ toLex (ι m) := by rw [← hm_eq]; exact hm_min m hm
      exact hι (toLex.injective (le_antisymm hle1 hle2))
    · rintro rfl; exact hm_max_mem
  have hf_eq : f = AddMonoidAlgebra.single m_max (f.coeff m_max) := by
    apply AddMonoidAlgebra.ext; ext m
    by_cases hm : m = m_max
    · subst hm; simp
    · simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hm)]
      exact Finsupp.notMem_support_iff.mp (by rw [hsupp]; simp [hm])
  refine ⟨⟨m_max, n_max, hmax_sum, by rw [add_comm]; exact hmax_sum⟩,
    Units.mk0 (f.coeff m_max) (Finsupp.mem_support_iff.mp hm_max_mem), hf_eq⟩

/-- Obstruction 2: When `n = 2`, `(2 : k) ≠ 0`, and `UnitLattice F ≠ ⊥`, the unit group modulo
scalars has rank `2 u` on `HilbOpenCoxRing k F 2` versus rank `u` on `FanCoxRing k Δ'`. -/
private lemma obstruction_units (k : Type) [Field k] (F : SmoothSurfaceFan)
    (h2 : (2 : k) ≠ 0) (hu : UnitLattice F ≠ ⊥) :
    ¬ HasToricHilbOpenCoxModel k F 2 := by
  rintro ⟨Δ', ⟨eU⟩, e, _, _⟩
  let eH : DiagCoxRing k F 2 ≃ₐ[k] FanCoxRing k Δ' :=
    (hilbOpenCoxRing_fin2_charNe2_equiv k h2 F).symm.trans e
  let eF_idx : (Fin 2 × (F.rays ⊕ Fin 2)) ≃ Fin (2 * (F.rays.card + 2)) :=
    Fintype.equivFinOfCardEq (by simp)
  let ιD : DiagCoxMonoid F 2 →+ (Fin (2 * (F.rays.card + 2)) → ℤ) :=
    { toFun := fun g p =>
        match (eF_idx.symm p).2 with
        | Sum.inl ρ => ((g.1 (eF_idx.symm p).1).1 ρ : ℤ)
        | Sum.inr j => (g.1 (eF_idx.symm p).1).2.1 j
      map_zero' := by ext p; cases h : (eF_idx.symm p).2 <;> simp
      map_add' := fun a b => by ext p; cases h : (eF_idx.symm p).2 <;> simp [h] }
  have hιD_inj : Function.Injective ιD := by
    intro a b hab; apply Subtype.ext; funext i; apply Prod.ext
    · ext ρ
      have h1 := congr_fun hab (eF_idx (i, Sum.inl ρ))
      simp only [ιD, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Equiv.symm_apply_apply] at h1
      exact Nat.cast_injective h1
    · apply Subtype.ext; ext j
      have h1 := congr_fun hab (eF_idx (i, Sum.inr j))
      simp only [ιD, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Equiv.symm_apply_apply] at h1
      exact h1
  let eΔ_idx : (Δ'.rays ⊕ Fin 4) ≃ Fin (Δ'.rays.card + 4) :=
    Fintype.equivFinOfCardEq (by simp)
  let ιΔ : FanCoxMonoid Δ' →+ (Fin (Δ'.rays.card + 4) → ℤ) :=
    { toFun := fun g p =>
        match eΔ_idx.symm p with
        | Sum.inl ρ => (g.1 ρ : ℤ)
        | Sum.inr j => g.2.1 j
      map_zero' := by ext p; cases h : eΔ_idx.symm p <;> simp
      map_add' := fun a b => by ext p; cases h : eΔ_idx.symm p <;> simp [h] }
  have hιΔ_inj : Function.Injective ιΔ := by
    intro a b hab; apply Prod.ext
    · ext ρ
      have h1 := congr_fun hab (eΔ_idx (Sum.inl ρ))
      simp only [ιΔ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Equiv.symm_apply_apply] at h1
      exact Nat.cast_injective h1
    · apply Subtype.ext; ext j
      have h1 := congr_fun hab (eΔ_idx (Sum.inr j))
      simp only [ιΔ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Equiv.symm_apply_apply] at h1
      exact h1
  have hunit_map : ∀ v : Fin 2 → UnitLattice F,
      ∃ (w : fanUnitLattice Δ') (c : kˣ),
        eH (AddMonoidAlgebra.single ⟨fun i => (0, v i), fun _ _ => rfl⟩ 1) =
          AddMonoidAlgebra.single (0, w) (c : k) := by
    intro v
    let uD : (DiagCoxRing k F 2)ˣ :=
      { val := AddMonoidAlgebra.single ⟨fun i => (0, v i), fun _ _ => rfl⟩ 1
        inv := AddMonoidAlgebra.single ⟨fun i => (0, -v i), fun _ _ => rfl⟩ 1
        val_inv := by
          rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.one_def]
          congr 1; apply Subtype.ext; ext i <;> simp
        inv_val := by
          rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.one_def]
          congr 1; apply Subtype.ext; ext i <;> simp }
    obtain ⟨m, c, hm⟩ := monomial_unit_eq_single ιΔ hιΔ_inj (Units.map eH.toRingHom.toMonoidHom uD)
    have hm1 : m.val.1 = 0 := by
      ext ρ
      have h0 := congr_fun (congr_arg Prod.fst m.val_neg) ρ
      change m.val.1 ρ + m.neg.1 ρ = 0 at h0
      change m.val.1 ρ = 0; omega
    have hmv : m.val = (0, m.val.2) := Prod.ext hm1 rfl
    rw [hmv] at hm
    exact ⟨m.val.2, c, hm⟩
  choose Φ cΦ hΦ using hunit_map
  have hΦ_add : ∀ v₁ v₂, Φ (v₁ + v₂) = Φ v₁ + Φ v₂ := by
    intro v₁ v₂
    have hm1 := hΦ (v₁ + v₂)
    have hprod : AddMonoidAlgebra.single (⟨fun i => (0, (v₁ + v₂) i), fun _ _ => rfl⟩ : DiagCoxMonoid F 2) (1 : k) =
        AddMonoidAlgebra.single ⟨fun i => (0, v₁ i), fun _ _ => rfl⟩ 1 *
        AddMonoidAlgebra.single ⟨fun i => (0, v₂ i), fun _ _ => rfl⟩ 1 := by
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1
    rw [hprod, map_mul, hΦ v₁, hΦ v₂, AddMonoidAlgebra.single_mul_single] at hm1
    have h0 := congr_arg (fun f : FanCoxRing k Δ' => f.coeff (0, Φ (v₁ + v₂))) hm1
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, Finsupp.single_apply, Prod.mk_add_mk, add_zero] at h0
    by_contra hne
    have hne' : ((0 : Δ'.rays → ℕ), Φ v₁ + Φ v₂) ≠ (0, Φ (v₁ + v₂)) := fun h => hne (Prod.mk.inj h).2.symm
    rw [if_neg hne'] at h0
    exact Units.ne_zero (cΦ (v₁ + v₂)) h0.symm
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · intro v₁ v₂ hv
      have h1 : eH (AddMonoidAlgebra.single ⟨fun i => (0, (v₁ - v₂) i), fun _ _ => rfl⟩ 1) =
          AddMonoidAlgebra.single (0, 0) ((cΦ (v₁ - v₂) : kˣ) : k) := by
        have hsub : Φ (v₁ - v₂) = 0 := by
          have := hΦ_add (v₁ - v₂) v₂
          rw [sub_add_cancel, hv] at this
          exact add_right_cancel (this.symm.trans (zero_add _).symm)
        simpa [hsub] using hΦ (v₁ - v₂)
      have hsc : eH (algebraMap k _ (cΦ (v₁ - v₂) : k)) =
          AddMonoidAlgebra.single (0, 0) ((cΦ (v₁ - v₂) : kˣ) : k) := by
        rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
          AddMonoidAlgebra.smul_single', mul_one]
        rfl
      have heq := eH.injective (h1.trans hsc.symm)
      rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.smul_single', mul_one] at heq
      have hval := congr_arg (fun f : DiagCoxRing k F 2 => f.coeff ⟨fun i => (0, (v₁ - v₂) i), fun _ _ => rfl⟩) heq
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, Finsupp.single_apply] at hval
      by_contra hne
      have hne0 : (0 : DiagCoxMonoid F 2) ≠ ⟨fun i => (0, (v₁ - v₂) i), fun _ _ => rfl⟩ := by
        intro h0; apply hne; funext i
        have := congr_arg Prod.snd (congr_fun (congr_arg Subtype.val h0) i)
        change (0 : UnitLattice F) = v₁ i - v₂ i at this
        exact sub_eq_zero.mp this.symm
      rw [if_neg hne0] at hval; exact one_ne_zero hval
    · intro w
      let uΔ : (FanCoxRing k Δ')ˣ :=
        { val := AddMonoidAlgebra.single (0, w) 1
          inv := AddMonoidAlgebra.single (0, -w) 1
          val_inv := by
            rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.one_def]
            congr 1; apply Prod.ext <;> simp
          inv_val := by
            rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.one_def]
            congr 1; apply Prod.ext <;> simp }
      obtain ⟨m, c, hm⟩ := monomial_unit_eq_single ιD hιD_inj (Units.map eH.symm.toRingHom.toMonoidHom uΔ)
      have hm1 : ∀ i : Fin 2, (m.val.1 i).1 = 0 := by
        intro i; ext ρ
        have h0 := congr_fun (congr_arg Prod.fst (congr_fun (congr_arg Subtype.val m.val_neg) i)) ρ
        change (m.val.1 i).1 ρ + (m.neg.1 i).1 ρ = 0 at h0
        change (m.val.1 i).1 ρ = 0; omega
      let v : Fin 2 → UnitLattice F := fun i => (m.val.1 i).2
      have hmv : m.val = ⟨fun i => (0, v i), fun _ _ => rfl⟩ :=
        Subtype.ext (funext fun i => Prod.ext (hm1 i) rfl)
      have hm' : eH.symm (AddMonoidAlgebra.single (0, w) 1) = AddMonoidAlgebra.single m.val (c : k) := hm
      have h1 : eH (AddMonoidAlgebra.single ⟨fun i => (0, v i), fun _ _ => rfl⟩ (c : k)) =
          AddMonoidAlgebra.single (0, w) 1 := by
        rw [← hmv, ← hm']; exact eH.apply_symm_apply _
      have h2 : AddMonoidAlgebra.single (⟨fun i => (0, v i), fun _ _ => rfl⟩ : DiagCoxMonoid F 2) (c : k) =
          (c : k) • AddMonoidAlgebra.single ⟨fun i => (0, v i), fun _ _ => rfl⟩ 1 := by
        simp
      rw [h2, map_smul, hΦ v, AddMonoidAlgebra.smul_single'] at h1
      have hval := congr_arg (fun f : FanCoxRing k Δ' => f.coeff (0, w)) h1
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, Finsupp.single_apply] at hval
      refine ⟨v, ?_⟩
      by_contra hne
      have hne' : ((0 : Δ'.rays → ℕ), Φ v) ≠ (0, w) := fun h => hne (Prod.mk.inj h).2
      rw [if_neg hne'] at hval; exact zero_ne_one hval
  let eΦ : (Fin 2 → UnitLattice F) ≃+ fanUnitLattice Δ' :=
    AddEquiv.ofBijective
      ({ toFun := Φ
         map_zero' := by
           have := hΦ_add 0 0; rw [add_zero] at this
           exact add_left_cancel (this.symm.trans (add_zero _).symm)
         map_add' := hΦ_add } : (Fin 2 → UnitLattice F) →+ fanUnitLattice Δ') hΦ_bij
  obtain ⟨u, ⟨eU_fin⟩⟩ := addSubgroup_fin_int_equiv 2 (UnitLattice F)
  have hu_pos : 0 < u := by
    by_contra hu0; push Not at hu0
    have hu_eq : u = 0 := Nat.eq_zero_of_le_zero hu0
    apply hu; rw [eq_bot_iff]; intro x hx
    have h0 : eU_fin ⟨x, hx⟩ = 0 := by ext i; exact absurd i.isLt (by omega)
    have h2 : (⟨x, hx⟩ : UnitLattice F) = 0 := eU_fin.injective (h0.trans (map_zero eU_fin).symm)
    exact congr_arg Subtype.val h2
  let eProd2 : ((Fin u → ℤ) × (Fin u → ℤ)) ≃+ (Fin 2 → UnitLattice F) :=
    { toFun := fun p i => if i = 0 then eU_fin.symm p.1 else eU_fin.symm p.2
      invFun := fun f => (eU_fin (f 0), eU_fin (f 1))
      left_inv := fun ⟨a, b⟩ => Prod.ext (eU_fin.apply_symm_apply a) (eU_fin.apply_symm_apply b)
      right_inv := fun f => funext fun i => by fin_cases i <;> simp
      map_add' := fun _ _ => funext fun i => by fin_cases i <;> simp [map_add] }
  let eLin : ((Fin u → ℤ) × (Fin u → ℤ)) ≃ₗ[ℤ] (Fin u → ℤ) :=
    (((eProd2.trans eΦ).trans eU).trans eU_fin).toIntLinearEquiv
  have hr := LinearEquiv.finrank_eq eLin
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at hr
  omega

private def PicQF (F : SmoothSurfaceFan) : AddSubmonoid ((F.rays → ℕ) × (F.rays → ℕ)) where
  carrier := {p | (fun ρ => (p.1 ρ : ℤ) - (p.2 ρ : ℤ)) ∈ (divMap F).range}
  zero_mem' := ⟨0, by ext ρ; simp⟩
  add_mem' := fun {a b} ha hb => by
    have : (fun ρ => ((a.1 ρ + b.1 ρ : ℕ) : ℤ) - ((a.2 ρ + b.2 ρ : ℕ) : ℤ)) =
        (fun ρ => (a.1 ρ : ℤ) - (a.2 ρ : ℤ)) + (fun ρ => (b.1 ρ : ℤ) - (b.2 ρ : ℤ)) := by
      ext ρ; simp; ring
    change (fun ρ => ((a.1 ρ + b.1 ρ : ℕ) : ℤ) - ((a.2 ρ + b.2 ρ : ℕ) : ℤ)) ∈ (divMap F).range
    rw [this]; exact AddSubgroup.add_mem _ ha hb

private lemma picQF_rank_at_one (k : Type) [Field k] (F : SmoothSurfaceFan) (hu : UnitLattice F = ⊥) :
    pointDerFinrank (AddMonoidAlgebra.lift k k (PicQF F) (1 : Multiplicative (PicQF F) →* k)) =
      F.rays.card + 2 := by
  let QF := PicQF F
  let s_all : AddMonoidAlgebra k QF :=
    AddMonoidAlgebra.single ⟨(fun _ => 1, fun _ => 1), ⟨0, by ext ρ; simp⟩⟩ 1
  let qToG : QF →+ ((F.rays → ℤ) × (Fin 2 → ℤ)) :=
    { toFun := fun q => (fun ρ => (q.1.2 ρ : ℤ), Classical.choose q.2)
      map_zero' := by
        refine Prod.ext (funext fun _ => by simp) ?_
        have hspec : divMap F (Classical.choose (PicQF F).zero_mem') = 0 := by
          ext ρ; simpa using congr_fun (Classical.choose_spec (PicQF F).zero_mem') ρ
        have hker : Classical.choose (PicQF F).zero_mem' ∈ UnitLattice F := hspec
        rw [hu] at hker; exact hker
      map_add' := fun a b => by
        refine Prod.ext (funext fun ρ => by simp) ?_
        have hdiv_inj : Function.Injective (divMap F) := by
          rw [injective_iff_map_eq_zero]
          intro m hm; have : m ∈ UnitLattice F := hm; rw [hu] at this; exact this
        apply hdiv_inj
        change divMap F (Classical.choose (a + b).2) = divMap F (Classical.choose a.2 + Classical.choose b.2)
        rw [Classical.choose_spec (a + b).2, map_add, Classical.choose_spec a.2, Classical.choose_spec b.2]
        ext ρ
        change ((a.1.1 ρ + b.1.1 ρ : ℕ) : ℤ) - ((a.1.2 ρ + b.1.2 ρ : ℕ) : ℤ) =
          ((a.1.1 ρ : ℤ) - (a.1.2 ρ : ℤ)) + ((b.1.1 ρ : ℤ) - (b.1.2 ρ : ℤ))
        push_cast; ring }
  have hqToG_inj : Function.Injective qToG := by
    intro a b hab
    have h2_eq : a.1.2 = b.1.2 := by
      ext ρ; exact Nat.cast_injective (congr_fun (congr_arg Prod.fst hab) ρ)
    have hm_eq : Classical.choose a.2 = Classical.choose b.2 := congr_arg Prod.snd hab
    have h1_eq : a.1.1 = b.1.1 := by
      have ha := Classical.choose_spec a.2
      have hb := Classical.choose_spec b.2
      rw [hm_eq] at ha
      ext ρ
      have hρ := congr_fun (ha.symm.trans hb) ρ
      have h2ρ := congr_fun h2_eq ρ
      omega
    exact Subtype.ext (Prod.ext h1_eq h2_eq)
  let ιG : AddMonoidAlgebra k QF →ₐ[k] AddMonoidAlgebra k ((F.rays → ℤ) × (Fin 2 → ℤ)) :=
    AddMonoidAlgebra.mapDomainAlgHom k k qToG
  have hLocG : letI : Algebra (AddMonoidAlgebra k QF) (AddMonoidAlgebra k ((F.rays → ℤ) × (Fin 2 → ℤ))) :=
      ιG.toRingHom.toAlgebra
      IsLocalization.Away s_all (AddMonoidAlgebra k ((F.rays → ℤ) × (Fin 2 → ℤ))) := by
    let : Algebra (AddMonoidAlgebra k QF) (AddMonoidAlgebra k ((F.rays → ℤ) × (Fin 2 → ℤ))) :=
      ιG.toRingHom.toAlgebra
    have hιG_inj : Function.Injective ιG := ama_mapDomain_injective hqToG_inj
    have hs_map : ιG s_all = AddMonoidAlgebra.single (fun _ => 1, (0 : Fin 2 → ℤ)) 1 := by
      simp only [ιG, s_all, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
      congr 1; refine Prod.ext (funext fun _ => rfl) ?_
      have hspec : divMap F (Classical.choose (show (fun _ : F.rays => (1 : ℤ) - 1) ∈ (divMap F).range from ⟨0, by ext ρ; simp⟩)) = 0 := by
        ext ρ; simpa using congr_fun (Classical.choose_spec (show (fun _ : F.rays => (1 : ℤ) - 1) ∈ (divMap F).range from ⟨0, by ext ρ; simp⟩)) ρ
      have hker : _ ∈ UnitLattice F := hspec; rw [hu] at hker; exact hker
    have hs_unit : IsUnit (ιG s_all) := by
      rw [hs_map]
      refine isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single (fun _ => -1, 0) 1, ?_⟩
      rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.one_def]
      congr 1
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · rintro ⟨_, m, rfl⟩
      change IsUnit (ιG (s_all ^ m))
      rw [map_pow]; exact hs_unit.pow m
    · intro x
      obtain ⟨M, hM_ge⟩ : ∃ M : ℕ, ∀ bm ∈ x.coeff.support, ∀ ρ : F.rays,
          0 ≤ bm.1 ρ + (M : ℤ) ∧ 0 ≤ bm.1 ρ + divMap F bm.2 ρ + (M : ℤ) := by
        refine ⟨x.coeff.support.sup fun bm =>
            Finset.univ.sup fun ρ : F.rays => max (-bm.1 ρ).toNat (-(bm.1 ρ + divMap F bm.2 ρ)).toNat,
          fun bm hbm ρ => ?_⟩
        have h1 : max (-bm.1 ρ).toNat (-(bm.1 ρ + divMap F bm.2 ρ)).toNat ≤
            Finset.univ.sup (fun ρ' : F.rays => max (-bm.1 ρ').toNat (-(bm.1 ρ' + divMap F bm.2 ρ')).toNat) :=
          Finset.le_sup (f := fun ρ' : F.rays => max (-bm.1 ρ').toNat (-(bm.1 ρ' + divMap F bm.2 ρ')).toNat) (Finset.mem_univ ρ)
        have h2 : Finset.univ.sup (fun ρ' : F.rays => max (-bm.1 ρ').toNat (-(bm.1 ρ' + divMap F bm.2 ρ')).toNat) ≤
            x.coeff.support.sup (fun bm' => Finset.univ.sup fun ρ' : F.rays => max (-bm'.1 ρ').toNat (-(bm'.1 ρ' + divMap F bm'.2 ρ')).toNat) :=
          Finset.le_sup (f := fun bm' => Finset.univ.sup fun ρ' : F.rays => max (-bm'.1 ρ').toNat (-(bm'.1 ρ' + divMap F bm'.2 ρ')).toNat) hbm
        omega
      have hy_mem : ∀ bm : {bm // bm ∈ x.coeff.support},
          (fun ρ => (((bm.1.1 ρ + divMap F bm.1.2 ρ + (M : ℤ)).toNat : ℕ) : ℤ) -
            (((bm.1.1 ρ + (M : ℤ)).toNat : ℕ) : ℤ)) ∈ (divMap F).range := fun bm => by
        refine ⟨bm.1.2, ?_⟩
        ext ρ
        have h1 := Int.toNat_of_nonneg (hM_ge bm.1 bm.2 ρ).2
        have h2 := Int.toNat_of_nonneg (hM_ge bm.1 bm.2 ρ).1
        omega
      let y : AddMonoidAlgebra k QF :=
        ∑ bm ∈ x.coeff.support.attach,
          AddMonoidAlgebra.single
            ⟨(fun ρ => (bm.1.1 ρ + divMap F bm.1.2 ρ + (M : ℤ)).toNat,
              fun ρ => (bm.1.1 ρ + (M : ℤ)).toNat), hy_mem bm⟩
            (x.coeff bm.1)
      have hs_pow : (ιG s_all) ^ M = AddMonoidAlgebra.single (fun _ => (M : ℤ), (0 : Fin 2 → ℤ)) 1 := by
        rw [hs_map, ama_single_pow]
        exact congr_arg (fun d => AddMonoidAlgebra.single d (1 : k))
          (Prod.ext (funext fun _ => by change M • (1 : ℤ) = (M : ℤ); simp) (by simp))
      refine ⟨(y, ⟨s_all ^ M, M, rfl⟩), ?_⟩
      change x * ιG (s_all ^ M) = ιG y
      rw [map_pow, hs_pow]
      simp only [y, ιG, map_sum, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
      conv_lhs => rw [ama_as_sum x, Finset.sum_mul]
      rw [← Finset.sum_attach x.coeff.support (fun bm => AddMonoidAlgebra.single bm (x.coeff bm) *
        AddMonoidAlgebra.single (fun _ => (M : ℤ), (0 : Fin 2 → ℤ)) 1)]
      refine Finset.sum_congr rfl fun bm _ => ?_
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
      refine congr_arg (fun d => AddMonoidAlgebra.single d (x.coeff bm.1)) ?_
      apply Prod.ext
      · ext ρ; exact (Int.toNat_of_nonneg (hM_ge bm.1 bm.2 ρ).1).symm
      · have hdiv_inj : Function.Injective (divMap F) := by
          rw [injective_iff_map_eq_zero]
          intro m hm; have : m ∈ UnitLattice F := hm; rw [hu] at this; exact this
        apply hdiv_inj
        change divMap F (bm.1.2 + 0) = divMap F (Classical.choose (hy_mem bm))
        rw [add_zero, Classical.choose_spec (hy_mem bm)]
        ext ρ
        have h1 := Int.toNat_of_nonneg (hM_ge bm.1 bm.2 ρ).2
        have h2 := Int.toNat_of_nonneg (hM_ge bm.1 bm.2 ρ).1
        omega
    · intro a b hab; exact ⟨1, by simp [hιG_inj hab]⟩
  let φG : AddMonoidAlgebra k ((F.rays → ℤ) × (Fin 2 → ℤ)) →ₐ[k] k :=
    AddMonoidAlgebra.lift k k ((F.rays → ℤ) × (Fin 2 → ℤ)) 1
  have hcomp1 : φG.comp ιG = AddMonoidAlgebra.lift k k QF (1 : Multiplicative QF →* k) := by
    apply ama_algHom_ext; intro q
    simp [φG, ιG, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.lift_single]
  let eR : (F.rays ⊕ Fin 2) ≃ Fin (F.rays.card + 2) := Fintype.equivFinOfCardEq (by simp)
  let eGStd : ((F.rays → ℤ) × (Fin 2 → ℤ)) ≃+ ((Fin 0 → ℕ) × (Fin (F.rays.card + 2) → ℤ)) :=
    { toFun := fun p => (Fin.elim0, fun i => Sum.elim p.1 p.2 (eR.symm i))
      invFun := fun q => (fun ρ => q.2 (eR (Sum.inl ρ)), fun j => q.2 (eR (Sum.inr j)))
      left_inv := fun ⟨a, b⟩ => Prod.ext (funext fun ρ => by simp) (funext fun j => by simp)
      right_inv := fun ⟨z, w⟩ => Prod.ext (funext fun i => i.elim0) (funext fun i => by
        dsimp only
        cases h : eR.symm i with
        | inl ρ => exact congrArg w (by rw [← h, Equiv.apply_symm_apply])
        | inr j => exact congrArg w (by rw [← h, Equiv.apply_symm_apply]))
      map_add' := fun _ _ => Prod.ext (funext fun i => i.elim0) (funext fun i => by
        dsimp only; simp only [Prod.snd_add, Pi.add_apply]; cases eR.symm i <;> rfl) }
  let eAlgStd := AddMonoidAlgebra.domCongr k k eGStd
  have hstd := (finrank_pointDer_stdMonoidAlgebra k 0 (F.rays.card + 2) (φG.comp eAlgStd.symm.toAlgHom)).2
  have h1 := (pointDerFinrank_of_algEquiv eAlgStd.symm φG).2
  have hloc := (pointDerFinrank_of_awayAlg ιG s_all hLocG φG).2
  rw [← hcomp1, ← hloc, h1]
  exact hstd.trans (zero_add _)

private lemma picQF_exists_atoms (F : SmoothSurfaceFan) (hu : UnitLattice F = ⊥)
    (hpic : Nontrivial (PicGroup F)) :
    ∃ S_atoms : Finset (PicQF F), F.rays.card + 3 ≤ S_atoms.card ∧
      ∀ q ∈ S_atoms, q ≠ 0 ∧ ∀ a b : PicQF F, a + b = q → a = 0 ∨ b = 0 := by
  let QF := PicQF F
  let IsAtomQ : QF → Prop := fun q => q ≠ 0 ∧ ∀ a b : QF, a + b = q → a = 0 ∨ b = 0
  have hdiv_inj : Function.Injective (divMap F) := by
    rw [injective_iff_map_eq_zero]
    intro m hm; have : m ∈ UnitLattice F := hm; rw [hu] at this; exact this
  let splitVec : (Fin 2 → ℤ) → QF := fun m =>
    ⟨(fun ρ => (max (pair2 m ρ.1) 0).toNat, fun ρ => (max (-pair2 m ρ.1) 0).toNat),
      ⟨m, by
        ext ρ
        change pair2 m ρ.1 = ((max (pair2 m ρ.1) 0).toNat : ℤ) - ((max (-pair2 m ρ.1) 0).toNat : ℤ)
        omega⟩⟩
  have hsplit_inj : Function.Injective splitVec := by
    intro m₁ m₂ hm
    apply hdiv_inj; ext ρ
    have h1 := congr_fun (congr_arg Prod.fst (congr_arg Subtype.val hm)) ρ
    have h2 := congr_fun (congr_arg Prod.snd (congr_arg Subtype.val hm)) ρ
    simp only [splitVec] at h1 h2
    change pair2 m₁ ρ.1 = pair2 m₂ ρ.1
    omega
  have hnorm_atom : ∀ (ρ : F.rays) (ε : ℤ), ε = 1 ∨ ε = -1 →
      IsAtomQ (splitVec (ε • ![-ρ.1 1, ρ.1 0])) := by
    intro ρ ε hε
    set m0 : Fin 2 → ℤ := ε • ![-ρ.1 1, ρ.1 0]
    have hm0_ne : m0 ≠ 0 := by
      intro h0
      have hv_ne := ray_ne_zero F ρ.2
      apply hv_ne; ext i
      have h00 := congr_fun h0 0; have h01 := congr_fun h0 1
      rcases hε with rfl | rfl
      · simp [m0] at h00 h01; fin_cases i <;> simp [h00, h01]
      · simp [m0] at h00 h01; fin_cases i <;> simp [h00, h01]
    have hdiv_ne : divMap F m0 ≠ 0 := fun h => hm0_ne (hdiv_inj (h.trans (map_zero _).symm))
    have hq_ne : splitVec m0 ≠ 0 := fun h0 => hdiv_ne (by
      ext ρ'
      have h1 := congr_fun (congr_arg Prod.fst (congr_arg Subtype.val h0)) ρ'
      have h2 := congr_fun (congr_arg Prod.snd (congr_arg Subtype.val h0)) ρ'
      simp only [splitVec, ZeroMemClass.coe_zero, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at h1 h2
      change pair2 m0 ρ'.1 = 0; omega)
    refine ⟨hq_ne, fun a b hab => ?_⟩
    obtain ⟨ma, hma⟩ := a.2
    obtain ⟨mb, hmb⟩ := b.2
    have hpair0 : pair2 m0 ρ.1 = 0 := by
      simp only [m0, pair2, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have ha_ρ : a.1.1 ρ = 0 ∧ a.1.2 ρ = 0 := by
      have h1 := congr_fun (congr_arg Prod.fst (congr_arg Subtype.val hab)) ρ
      have h2 := congr_fun (congr_arg Prod.snd (congr_arg Subtype.val hab)) ρ
      simp only [AddSubmonoid.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, splitVec,
        hpair0, neg_zero, max_self, Int.toNat_zero] at h1 h2
      omega
    have hb_ρ : b.1.1 ρ = 0 ∧ b.1.2 ρ = 0 := by
      have h1 := congr_fun (congr_arg Prod.fst (congr_arg Subtype.val hab)) ρ
      have h2 := congr_fun (congr_arg Prod.snd (congr_arg Subtype.val hab)) ρ
      simp only [AddSubmonoid.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, splitVec,
        hpair0, neg_zero, max_self, Int.toNat_zero] at h1 h2
      omega
    have hma_perp : pair2 ma ρ.1 = 0 := by
      have := congr_fun hma ρ; simp [divMap, ha_ρ.1, ha_ρ.2] at this; exact this
    have hmb_perp : pair2 mb ρ.1 = 0 := by
      have := congr_fun hmb ρ; simp [divMap, hb_ρ.1, hb_ρ.2] at this; exact this
    have hgcd1 : Int.gcd (ρ.1 0) (ρ.1 1) = 1 := F.rays_primitive ρ.1 ρ.2
    have hmult_m0' : ∀ m : Fin 2 → ℤ, pair2 m ρ.1 = 0 → ∃ c : ℤ, m = c • m0 := by
      intro m hm
      obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd1
      let t : ℤ := x * m 1 - y * m 0
      refine ⟨ε * t, ?_⟩
      simp only [pair2] at hm
      ext i; fin_cases i
      · change m 0 = ε * t * (ε * -ρ.1 1)
        have heq : m 0 = -(t * ρ.1 1) := by
          have : m 0 * (x * ρ.1 0 + y * ρ.1 1) = -(t * ρ.1 1) := by
            simp only [t]; linear_combination x * hm
          rw [hxy, mul_one] at this; exact this
        rw [heq]; rcases hε with rfl | rfl <;> ring
      · change m 1 = ε * t * (ε * ρ.1 0)
        have heq : m 1 = t * ρ.1 0 := by
          have : m 1 * (x * ρ.1 0 + y * ρ.1 1) = t * ρ.1 0 := by
            simp only [t]; linear_combination y * hm
          rw [hxy, mul_one] at this; exact this
        rw [heq]; rcases hε with rfl | rfl <;> ring
    obtain ⟨ca, rfl⟩ := hmult_m0' ma hma_perp
    obtain ⟨cb, rfl⟩ := hmult_m0' mb hmb_perp
    have hsum_m : ca + cb = 1 := by
      have hdiv_sum : divMap F ((ca + cb) • m0) = divMap F m0 := by
        rw [add_smul, map_add, hma, hmb]
        ext ρ'
        have h1 := congr_fun (congr_arg Prod.fst (congr_arg Subtype.val hab)) ρ'
        have h2 := congr_fun (congr_arg Prod.snd (congr_arg Subtype.val hab)) ρ'
        simp only [AddSubmonoid.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, splitVec] at h1 h2
        change ((a.1.1 ρ' : ℤ) - (a.1.2 ρ' : ℤ)) + ((b.1.1 ρ' : ℤ) - (b.1.2 ρ' : ℤ)) = pair2 m0 ρ'.1
        omega
      have hvec : (ca + cb) • m0 = m0 := hdiv_inj hdiv_sum
      have hsub : (ca + cb - 1) • m0 = 0 := by rw [sub_smul, one_smul, hvec, sub_self]
      by_contra hne
      apply hm0_ne; ext i
      have hi := congr_fun hsub i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (sub_ne_zero.mpr hne)
    obtain ⟨ρ', hρ'⟩ : ∃ ρ' : F.rays, pair2 m0 ρ'.1 ≠ 0 := by
      by_contra hall; push Not at hall; exact hdiv_ne (funext hall)
    have h1ρ' := congr_fun (congr_arg Prod.fst (congr_arg Subtype.val hab)) ρ'
    have h2ρ' := congr_fun (congr_arg Prod.snd (congr_arg Subtype.val hab)) ρ'
    simp only [AddSubmonoid.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, splitVec] at h1ρ' h2ρ'
    have hma_ρ' := congr_fun hma ρ'
    have hmb_ρ' := congr_fun hmb ρ'
    simp only [divMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pair2, Pi.smul_apply, smul_eq_mul] at hma_ρ' hmb_ρ'
    have hca_nonneg : 0 ≤ ca ∧ 0 ≤ cb := by
      have hpa : ca * pair2 m0 ρ'.1 = (a.1.1 ρ' : ℤ) - (a.1.2 ρ' : ℤ) := by
        simp only [pair2]; linarith
      have hpb : cb * pair2 m0 ρ'.1 = (b.1.1 ρ' : ℤ) - (b.1.2 ρ' : ℤ) := by
        simp only [pair2]; linarith
      by_cases hpos : 0 < pair2 m0 ρ'.1
      · have ha2 : a.1.2 ρ' = 0 := by omega
        have hb2 : b.1.2 ρ' = 0 := by omega
        rw [ha2, Nat.cast_zero, sub_zero] at hpa
        rw [hb2, Nat.cast_zero, sub_zero] at hpb
        exact ⟨by nlinarith, by nlinarith⟩
      · have hneg : pair2 m0 ρ'.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hρ'
        have ha1 : a.1.1 ρ' = 0 := by omega
        have hb1 : b.1.1 ρ' = 0 := by omega
        rw [ha1, Nat.cast_zero, zero_sub] at hpa
        rw [hb1, Nat.cast_zero, zero_sub] at hpb
        exact ⟨by nlinarith, by nlinarith⟩
    have hcases : ca = 0 ∨ cb = 0 := by omega
    have hzero_of : ∀ (x y : QF), x + y = splitVec m0 →
        (fun ρ'' => (x.1.1 ρ'' : ℤ) - (x.1.2 ρ'' : ℤ)) = 0 → x = 0 := by
      intro x y hxy hx0
      apply Subtype.ext; apply Prod.ext <;> (ext ρ''; change _ = 0)
      · have h1 := congr_fun (congr_arg Prod.fst (congr_arg Subtype.val hxy)) ρ''
        have h2 := congr_fun (congr_arg Prod.snd (congr_arg Subtype.val hxy)) ρ''
        have heq := congr_fun hx0 ρ''
        simp only [Pi.zero_apply] at heq
        simp only [AddSubmonoid.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, splitVec] at h1 h2
        omega
      · have h1 := congr_fun (congr_arg Prod.fst (congr_arg Subtype.val hxy)) ρ''
        have h2 := congr_fun (congr_arg Prod.snd (congr_arg Subtype.val hxy)) ρ''
        have heq := congr_fun hx0 ρ''
        simp only [Pi.zero_apply] at heq
        simp only [AddSubmonoid.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, splitVec] at h1 h2
        omega
    rcases hcases with rfl | rfl
    · exact Or.inl (hzero_of a b hab (by simpa [zero_smul] using hma.symm))
    · exact Or.inr (hzero_of b a (by rw [add_comm]; exact hab) (by simpa [zero_smul] using hmb.symm))
  have hex_two : ∃ ρ₁ ρ₂ : F.rays, det2 ρ₁.1 ρ₂.1 ≠ 0 := by
    have hnonempty : F.rays.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h1 : (![1, 0] : Fin 2 → ℤ) ∈ UnitLattice F := by
        change divMap F ![1, 0] = 0; ext ⟨v, hv⟩; simp [hempty] at hv
      rw [hu] at h1; exact (by decide : (![1, 0] : Fin 2 → ℤ) ≠ 0) h1
    obtain ⟨v₁, hv₁⟩ := hnonempty
    let m₁ : Fin 2 → ℤ := ![-v₁ 1, v₁ 0]
    have hm₁_ne : m₁ ≠ 0 := by
      intro h0; apply ray_ne_zero F hv₁; ext i
      have h00 := congr_fun h0 0; have h01 := congr_fun h0 1
      simp [m₁] at h00 h01
      fin_cases i
      · exact h01
      · exact h00
    have hnot : m₁ ∉ UnitLattice F := by rw [hu]; exact hm₁_ne
    change ¬ (divMap F m₁ = 0) at hnot
    obtain ⟨ρ₂, hρ₂⟩ : ∃ ρ₂ : F.rays, pair2 m₁ ρ₂.1 ≠ 0 := by
      by_contra hall; push Not at hall; exact hnot (funext hall)
    refine ⟨⟨v₁, hv₁⟩, ρ₂, ?_⟩
    intro hd; apply hρ₂
    simp only [pair2, m₁, det2, Matrix.cons_val_zero, Matrix.cons_val_one] at hd ⊢
    linarith
  obtain ⟨ρ₁, ρ₂, hdet12⟩ := hex_two
  let diagVec : F.rays → QF := fun ρ => ⟨(Pi.single ρ 1, Pi.single ρ 1), ⟨0, by ext ρ'; simp⟩⟩
  have hdiag_atom : ∀ ρ : F.rays, Pi.single ρ (1 : ℤ) ∉ (divMap F).range → IsAtomQ (diagVec ρ) := by
    intro ρ hiso
    refine ⟨fun h0 => by
      have := congr_fun (congr_arg Prod.fst (congr_arg Subtype.val h0)) ρ
      simp [diagVec] at this, fun a b hab => ?_⟩
    have hother : ∀ ρ' ≠ ρ, a.1.1 ρ' = 0 ∧ b.1.1 ρ' = 0 ∧ a.1.2 ρ' = 0 ∧ b.1.2 ρ' = 0 := by
      intro ρ' hne
      have h1 := congr_fun (congr_arg Prod.fst (congr_arg Subtype.val hab)) ρ'
      have h2 := congr_fun (congr_arg Prod.snd (congr_arg Subtype.val hab)) ρ'
      simp only [AddSubmonoid.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, diagVec,
        Pi.single_eq_of_ne hne] at h1 h2; omega
    have h1 := congr_fun (congr_arg Prod.fst (congr_arg Subtype.val hab)) ρ
    have h2 := congr_fun (congr_arg Prod.snd (congr_arg Subtype.val hab)) ρ
    simp only [AddSubmonoid.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, diagVec,
      Pi.single_eq_same] at h1 h2
    have hnot10 : ¬ (a.1.1 ρ = 1 ∧ a.1.2 ρ = 0) := by
      rintro ⟨ha1, ha2⟩
      apply hiso
      have heq : (fun ρ' => (a.1.1 ρ' : ℤ) - (a.1.2 ρ' : ℤ)) = Pi.single ρ (1 : ℤ) := by
        ext ρ'; by_cases hρ' : ρ' = ρ
        · subst hρ'; simp [ha1, ha2]
        · simp [Pi.single_eq_of_ne hρ', (hother ρ' hρ').1, (hother ρ' hρ').2.2.1]
      rw [← heq]; exact a.2
    have hnot01 : ¬ (a.1.1 ρ = 0 ∧ a.1.2 ρ = 1) := by
      rintro ⟨ha1, ha2⟩
      apply hiso
      have heq : (fun ρ' => (a.1.1 ρ' : ℤ) - (a.1.2 ρ' : ℤ)) = -Pi.single ρ (1 : ℤ) := by
        ext ρ'; by_cases hρ' : ρ' = ρ
        · subst hρ'; simp [ha1, ha2]
        · simp [Pi.single_eq_of_ne hρ', (hother ρ' hρ').1, (hother ρ' hρ').2.2.1]
      have hmem : -Pi.single ρ (1 : ℤ) ∈ (divMap F).range := heq ▸ a.2
      simpa using AddSubgroup.neg_mem _ hmem
    by_cases ha0 : a.1.1 ρ = 0 ∧ a.1.2 ρ = 0
    · left; apply Subtype.ext; apply Prod.ext <;> ext ρ' <;>
        by_cases hρ' : ρ' = ρ
      · subst hρ'; exact ha0.1
      · exact (hother ρ' hρ').1
      · subst hρ'; exact ha0.2
      · exact (hother ρ' hρ').2.2.1
    · right; have hb0 : b.1.1 ρ = 0 ∧ b.1.2 ρ = 0 := by omega
      apply Subtype.ext; apply Prod.ext <;> ext ρ' <;>
        by_cases hρ' : ρ' = ρ
      · subst hρ'; exact hb0.1
      · exact (hother ρ' hρ').2.1
      · subst hρ'; exact hb0.2
      · exact (hother ρ' hρ').2.2.2
  have hat_most_one_iso : ∀ ρa ρb : F.rays,
      Pi.single ρa (1 : ℤ) ∈ (divMap F).range →
      Pi.single ρb (1 : ℤ) ∈ (divMap F).range → ρa = ρb := by
    intro ρa ρb ⟨ma, hma⟩ ⟨mb, hmb⟩
    by_contra hne
    by_cases hex3 : ∃ ρc : F.rays, ρc ≠ ρa ∧ ρc ≠ ρb
    · obtain ⟨ρc, hca, hcb⟩ := hex3
      have hma_a : pair2 ma ρa.1 = 1 := by simpa [divMap] using congr_fun hma ρa
      have hma_b : pair2 ma ρb.1 = 0 := by simpa [divMap, Pi.single_eq_of_ne (Ne.symm hne)] using congr_fun hma ρb
      have hma_c : pair2 ma ρc.1 = 0 := by simpa [divMap, Pi.single_eq_of_ne hca] using congr_fun hma ρc
      have hmb_a : pair2 mb ρa.1 = 0 := by simpa [divMap, Pi.single_eq_of_ne hne] using congr_fun hmb ρa
      have hmb_b : pair2 mb ρb.1 = 1 := by simpa [divMap] using congr_fun hmb ρb
      have hmb_c : pair2 mb ρc.1 = 0 := by simpa [divMap, Pi.single_eq_of_ne hcb] using congr_fun hmb ρc
      have hma_ne : ma ≠ 0 := fun h0 => by simp [h0, pair2] at hma_a
      have hmb_ne : mb ≠ 0 := fun h0 => by simp [h0, pair2] at hmb_b
      have hdet_bc : det2 ρb.1 ρc.1 = 0 := by
        have h1 : ma 0 * det2 ρb.1 ρc.1 = 0 := by simp only [pair2, det2] at hma_b hma_c ⊢; linear_combination ρc.1 1 * hma_b - ρb.1 1 * hma_c
        have h2 : ma 1 * det2 ρb.1 ρc.1 = 0 := by simp only [pair2, det2] at hma_b hma_c ⊢; linear_combination ρb.1 0 * hma_c - ρc.1 0 * hma_b
        by_cases h0 : ma 0 = 0
        · have h1ne : ma 1 ≠ 0 := fun h1' => hma_ne (funext fun i => by fin_cases i <;> assumption)
          exact (mul_eq_zero.mp h2).resolve_left h1ne
        · exact (mul_eq_zero.mp h1).resolve_left h0
      have hdet_ac : det2 ρa.1 ρc.1 = 0 := by
        have h1 : mb 0 * det2 ρa.1 ρc.1 = 0 := by simp only [pair2, det2] at hmb_a hmb_c ⊢; linear_combination ρc.1 1 * hmb_a - ρa.1 1 * hmb_c
        have h2 : mb 1 * det2 ρa.1 ρc.1 = 0 := by simp only [pair2, det2] at hmb_a hmb_c ⊢; linear_combination ρa.1 0 * hmb_c - ρc.1 0 * hmb_a
        by_cases h0 : mb 0 = 0
        · have h1ne : mb 1 ≠ 0 := fun h1' => hmb_ne (funext fun i => by fin_cases i <;> assumption)
          exact (mul_eq_zero.mp h2).resolve_left h1ne
        · exact (mul_eq_zero.mp h1).resolve_left h0
      have hdet_ab : det2 ρa.1 ρb.1 = 0 := by
        have h1 : ρc.1 0 * det2 ρa.1 ρb.1 = 0 := by simp only [det2] at hdet_bc hdet_ac ⊢; linear_combination ρb.1 0 * hdet_ac - ρa.1 0 * hdet_bc
        have h2 : ρc.1 1 * det2 ρa.1 ρb.1 = 0 := by simp only [det2] at hdet_bc hdet_ac ⊢; linear_combination ρb.1 1 * hdet_ac - ρa.1 1 * hdet_bc
        by_cases h0 : ρc.1 0 = 0
        · have h1ne : ρc.1 1 ≠ 0 := fun h1' => ray_ne_zero F ρc.2 (funext fun i => by fin_cases i <;> assumption)
          exact (mul_eq_zero.mp h2).resolve_left h1ne
        · exact (mul_eq_zero.mp h1).resolve_left h0
      have h0 : ma 0 * det2 ρa.1 ρb.1 = ρb.1 1 := by simp only [pair2, det2] at hma_a hma_b ⊢; linear_combination ρb.1 1 * hma_a - ρa.1 1 * hma_b
      have h1 : ma 1 * det2 ρa.1 ρb.1 = -ρb.1 0 := by simp only [pair2, det2] at hma_a hma_b ⊢; linear_combination ρa.1 0 * hma_b - ρb.1 0 * hma_a
      rw [hdet_ab, mul_zero] at h0 h1
      exact ray_ne_zero F ρb.2 (funext fun i => by
        fin_cases i
        · change ρb.1 0 = 0; omega
        · change ρb.1 1 = 0; omega)
    · push Not at hex3
      have hsurj : Function.Surjective (divMap F) := by
        intro f
        refine ⟨f ρa • ma + f ρb • mb, ?_⟩
        ext ρ; rw [map_add, map_zsmul, map_zsmul, hma, hmb]
        by_cases ha : ρ = ρa
        · subst ha; simp [Pi.single_eq_of_ne hne]
        · have hb : ρ = ρb := hex3 ρ ha
          subst hb; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      have hsub : Subsingleton (PicGroup F) := by
        refine ⟨fun x y => ?_⟩
        obtain ⟨fx, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨fy, rfl⟩ := QuotientAddGroup.mk_surjective y
        rw [QuotientAddGroup.eq]
        exact hsurj (-fx + fy)
      exact not_subsingleton (PicGroup F) hsub
  classical
  let nonIso : Finset F.rays := Finset.univ.filter fun ρ => Pi.single ρ (1 : ℤ) ∉ (divMap F).range
  have hnonIso_card : F.rays.card - 1 ≤ nonIso.card := by
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset F.rays)) (fun ρ => Pi.single ρ (1 : ℤ) ∈ (divMap F).range)
    have hiso_le : (Finset.univ.filter fun ρ : F.rays => Pi.single ρ (1 : ℤ) ∈ (divMap F).range).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      exact hat_most_one_iso a b ha.2 hb.2
    have hcard_univ : (Finset.univ : Finset F.rays).card = F.rays.card := Fintype.card_coe F.rays
    change F.rays.card - 1 ≤ (Finset.univ.filter fun ρ : F.rays => Pi.single ρ (1 : ℤ) ∉ (divMap F).range).card
    omega
  let n1p : Fin 2 → ℤ := (1 : ℤ) • ![-ρ₁.1 1, ρ₁.1 0]
  let n1m : Fin 2 → ℤ := (-1 : ℤ) • ![-ρ₁.1 1, ρ₁.1 0]
  let n2p : Fin 2 → ℤ := (1 : ℤ) • ![-ρ₂.1 1, ρ₂.1 0]
  let n2m : Fin 2 → ℤ := (-1 : ℤ) • ![-ρ₂.1 1, ρ₂.1 0]
  let S_norm : Finset QF := {splitVec n1p, splitVec n1m, splitVec n2p, splitVec n2m}
  have hS_norm_card : S_norm.card = 4 := by
    have hne : ∀ m₁ m₂ : Fin 2 → ℤ, m₁ ≠ m₂ → splitVec m₁ ≠ splitVec m₂ :=
      fun _ _ h h' => h (hsplit_inj h')
    have hn1_ne : n1p ≠ n1m := by
      intro h; apply ray_ne_zero F ρ₁.2; ext i
      have h0 := congr_fun h 0; have h1 := congr_fun h 1
      simp [n1p, n1m] at h0 h1
      fin_cases i
      · change ρ₁.1 0 = 0; omega
      · change ρ₁.1 1 = 0; omega
    have hn2_ne : n2p ≠ n2m := by
      intro h; apply ray_ne_zero F ρ₂.2; ext i
      have h0 := congr_fun h 0; have h1 := congr_fun h 1
      simp [n2p, n2m] at h0 h1
      fin_cases i
      · change ρ₂.1 0 = 0; omega
      · change ρ₂.1 1 = 0; omega
    have hcross : ∀ ε₁ ε₂ : ℤ, (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
        ε₁ • ![-ρ₁.1 1, ρ₁.1 0] ≠ ε₂ • ![-ρ₂.1 1, ρ₂.1 0] := by
      intro ε₁ ε₂ h1 h2 heq
      have h0 := congr_fun heq 0; have h1' := congr_fun heq 1
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1'
      apply hdet12; simp only [det2]
      rcases h1 with rfl | rfl
      · linear_combination ρ₂.1 1 * h1' + ρ₂.1 0 * h0
      · linear_combination -(ρ₂.1 1) * h1' - ρ₂.1 0 * h0
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [hne _ _ hn2_ne]
    · simp [hne _ _ (show n1m ≠ n2p from hcross (-1) 1 (Or.inr rfl) (Or.inl rfl)),
        hne _ _ (show n1m ≠ n2m from hcross (-1) (-1) (Or.inr rfl) (Or.inr rfl))]
    · simp [hne _ _ hn1_ne,
        hne _ _ (show n1p ≠ n2p from hcross 1 1 (Or.inl rfl) (Or.inl rfl)),
        hne _ _ (show n1p ≠ n2m from hcross 1 (-1) (Or.inl rfl) (Or.inr rfl))]
  let S_diag : Finset QF := nonIso.image diagVec
  have hS_diag_card : S_diag.card = nonIso.card := by
    rw [Finset.card_image_of_injective]
    intro a b hab
    have h1 := congr_fun (congr_arg Prod.fst (congr_arg Subtype.val hab)) a
    by_contra hne
    simp [diagVec, Pi.single_eq_of_ne hne] at h1
  have hdisj : Disjoint S_diag S_norm := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rcases Finset.mem_image.mp hq1 with ⟨ρ, _, rfl⟩
    simp only [S_norm, Finset.mem_insert, Finset.mem_singleton] at hq2
    have hsplit_disj : ∀ m : Fin 2 → ℤ, diagVec ρ ≠ splitVec m := by
      intro m heq
      have h1 := congr_fun (congr_arg Prod.fst (congr_arg Subtype.val heq)) ρ
      have h2 := congr_fun (congr_arg Prod.snd (congr_arg Subtype.val heq)) ρ
      simp only [diagVec, Pi.single_eq_same, splitVec] at h1 h2; omega
    rcases hq2 with h | h | h | h <;> exact hsplit_disj _ h
  let S_atoms : Finset QF := S_diag ∪ S_norm
  have hS_atoms_mem : ∀ q ∈ S_atoms, IsAtomQ q := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨ρ, hρ, rfl⟩
      rw [Finset.mem_filter] at hρ
      exact hdiag_atom ρ hρ.2
    · simp only [S_norm, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl | rfl
      · exact hnorm_atom ρ₁ 1 (Or.inl rfl)
      · exact hnorm_atom ρ₁ (-1) (Or.inr rfl)
      · exact hnorm_atom ρ₂ 1 (Or.inl rfl)
      · exact hnorm_atom ρ₂ (-1) (Or.inr rfl)
  have hS_card : F.rays.card + 3 ≤ S_atoms.card := by
    rw [Finset.card_union_of_disjoint hdisj, hS_diag_card, hS_norm_card]
    have hpos : 1 ≤ F.rays.card := Finset.card_pos.mpr ⟨ρ₁.1, ρ₁.2⟩
    omega
  exact ⟨S_atoms, hS_card, hS_atoms_mem⟩

/-- Obstruction 3: When `n = 2`, `(2 : k) ≠ 0`, `UnitLattice F = ⊥`, and `Nontrivial (PicGroup F)`,
the monoid algebra `DiagCoxRing k F 2 = k[Q_F]` has derivation dimension `r + 2` at the all-ones
point but at least `r + 3` linearly independent atom derivations at the origin `0`. -/
private lemma obstruction_picard (k : Type) [Field k] (F : SmoothSurfaceFan)
    (h2 : (2 : k) ≠ 0) (hu : UnitLattice F = ⊥) (hpic : Nontrivial (PicGroup F)) :
    ¬ HasToricHilbOpenCoxModel k F 2 := by
  classical
  rintro ⟨Δ', _, e, _, _⟩
  let QF := PicQF F
  let eH : DiagCoxRing k F 2 ≃ₐ[k] FanCoxRing k Δ' :=
    (hilbOpenCoxRing_fin2_charNe2_equiv k h2 F).symm.trans e
  have hu_zero : ∀ w : UnitLattice F, w = 0 := fun w => Subtype.ext (by
    have hw : w.1 ∈ (⊥ : AddSubgroup (Fin 2 → ℤ)) := by rw [← hu]; exact w.2
    exact hw)
  let eDQ : DiagCoxMonoid F 2 ≃+ QF :=
    { toFun := fun g => ⟨((g.1 0).1, (g.1 1).1), by
        have hq : QuotientAddGroup.mk (s := (divMap F).range) (fun ρ => ((g.1 0).1 ρ : ℤ)) =
            QuotientAddGroup.mk (s := (divMap F).range) (fun ρ => ((g.1 1).1 ρ : ℤ)) := g.2 0 1
        have hmem := QuotientAddGroup.eq.mp hq
        have hneg : (fun ρ => ((g.1 0).1 ρ : ℤ) - ((g.1 1).1 ρ : ℤ)) =
            -(-(fun ρ => ((g.1 0).1 ρ : ℤ)) + (fun ρ => ((g.1 1).1 ρ : ℤ))) := by
          ext ρ; simp only [Pi.neg_apply, Pi.add_apply]; ring
        change (fun ρ => ((g.1 0).1 ρ : ℤ) - ((g.1 1).1 ρ : ℤ)) ∈ (divMap F).range
        rw [hneg]; exact AddSubgroup.neg_mem _ hmem⟩
      invFun := fun p => ⟨fun i => match i with | 0 => (p.1.1, 0) | 1 => (p.1.2, 0), fun i j => by
        fin_cases i <;> fin_cases j <;> try rfl
        · change QuotientAddGroup.mk (s := (divMap F).range) (fun ρ => (p.1.1 ρ : ℤ)) =
            QuotientAddGroup.mk (s := (divMap F).range) (fun ρ => (p.1.2 ρ : ℤ))
          rw [QuotientAddGroup.eq]
          have hneg : -(fun ρ => (p.1.1 ρ : ℤ)) + (fun ρ => (p.1.2 ρ : ℤ)) =
              -(fun ρ => (p.1.1 ρ : ℤ) - (p.1.2 ρ : ℤ)) := by
            ext ρ; simp only [Pi.neg_apply, Pi.add_apply]; ring
          rw [hneg]; exact AddSubgroup.neg_mem _ p.2
        · change QuotientAddGroup.mk (s := (divMap F).range) (fun ρ => (p.1.2 ρ : ℤ)) =
            QuotientAddGroup.mk (s := (divMap F).range) (fun ρ => (p.1.1 ρ : ℤ))
          rw [QuotientAddGroup.eq]
          have hpos : -(fun ρ => (p.1.2 ρ : ℤ)) + (fun ρ => (p.1.1 ρ : ℤ)) =
              (fun ρ => (p.1.1 ρ : ℤ) - (p.1.2 ρ : ℤ)) := by
            ext ρ; simp only [Pi.neg_apply, Pi.add_apply]; ring
          rw [hpos]; exact p.2⟩
      left_inv := fun g => by
        apply Subtype.ext; funext i; apply Prod.ext
        · fin_cases i <;> rfl
        · fin_cases i <;> exact (hu_zero _).symm
      right_inv := fun p => by apply Subtype.ext; rfl
      map_add' := fun _ _ => rfl }
  let eQF : AddMonoidAlgebra k QF ≃ₐ[k] FanCoxRing k Δ' :=
    (AddMonoidAlgebra.domCongr k k eDQ.symm).trans eH
  let φ1 : AddMonoidAlgebra k QF →ₐ[k] k :=
    AddMonoidAlgebra.lift k k QF (1 : Multiplicative QF →* k)
  let φ0 : AddMonoidAlgebra k QF →ₐ[k] k :=
    { toFun := fun f => f.coeff 0
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' := fun f g => by
        rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
        have hsum0 : ∀ a b : QF, a + b = 0 → a = 0 := fun a b h0 =>
          Subtype.ext (Prod.ext
            (funext fun ρ => by
              have := congr_fun (congr_arg Prod.fst (congr_arg Subtype.val h0)) ρ
              change a.1.1 ρ + b.1.1 ρ = 0 at this; change a.1.1 ρ = 0; omega)
            (funext fun ρ => by
              have := congr_fun (congr_arg Prod.snd (congr_arg Subtype.val h0)) ρ
              change a.1.2 ρ + b.1.2 ρ = 0 at this; change a.1.2 ρ = 0; omega))
        by_cases hf : (0 : QF) ∈ f.coeff.support
        · rw [Finset.sum_eq_single 0]
          · rw [Finsupp.sum]
            by_cases hg : (0 : QF) ∈ g.coeff.support
            · rw [Finset.sum_eq_single 0]
              · simp
              · intro b _ hb; rw [zero_add]; exact if_neg hb
              · intro hnot; exact absurd hg hnot
            · rw [Finset.sum_eq_zero (fun b hb => by
                rw [zero_add]; exact if_neg (fun h0 => by subst h0; exact hg hb)),
                Finsupp.notMem_support_iff.mp hg, mul_zero]
          · intro a _ ha
            rw [Finsupp.sum]
            refine Finset.sum_eq_zero fun b _ => ?_
            exact if_neg fun h0 => ha (hsum0 a b h0)
          · intro hnot; exact absurd hf hnot
        · rw [Finset.sum_eq_zero (fun a ha => ?_), Finsupp.notMem_support_iff.mp hf, zero_mul]
          rw [Finsupp.sum]
          refine Finset.sum_eq_zero fun b _ => ?_
          exact if_neg fun h0 => by have ha0 := hsum0 a b h0; subst ha0; exact hf ha
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun c => by
        simp [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def] }
  obtain ⟨hfin0_Fan, _, hrank_Fan⟩ :=
    constant_pointDer_finrank_fanCoxRing k Δ' (φ0.comp eQF.symm.toAlgHom) (φ1.comp eQF.symm.toAlgHom)
  let : Algebra (AddMonoidAlgebra k QF) k := φ0.toRingHom.toAlgebra
  let : IsScalarTower k (AddMonoidAlgebra k QF) k := IsScalarTower.of_algebraMap_eq (fun r => by
    change r = φ0 (algebraMap k _ r); rw [AlgHom.commutes]; rfl)
  obtain ⟨hfin0_fn, hr0⟩ := pointDerFinrank_of_algEquiv eQF.symm φ0
  obtain ⟨_, hr1⟩ := pointDerFinrank_of_algEquiv eQF.symm φ1
  have : Module.Finite k (Derivation k (AddMonoidAlgebra k QF) k) := hfin0_fn hfin0_Fan
  have hrank0 : Module.finrank k (Derivation k (AddMonoidAlgebra k QF) k) = F.rays.card + 2 := by
    change pointDerFinrank φ0 = F.rays.card + 2
    rw [hr0]
    have hfan : pointDerFinrank (φ0.comp eQF.symm.toAlgHom) = pointDerFinrank (φ1.comp eQF.symm.toAlgHom) :=
      hrank_Fan
    rw [hfan, ← hr1]
    exact picQF_rank_at_one k F hu
  obtain ⟨S_atoms, hS_card, hS_atoms_mem⟩ := picQF_exists_atoms F hu hpic
  let atomDer : ∀ q : QF, (q ≠ 0 ∧ ∀ a b : QF, a + b = q → a = 0 ∨ b = 0) →
      Derivation k (AddMonoidAlgebra k QF) k := fun q hq =>
    { toFun := fun f => f.coeff q
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_one_eq_zero' := by
        change (1 : AddMonoidAlgebra k QF).coeff q = 0
        simp [AddMonoidAlgebra.one_def, hq.1.symm]
      leibniz' := fun f g => by
        change (f * g).coeff q = f.coeff 0 * g.coeff q + g.coeff 0 * f.coeff q
        rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
        have h0q : (0 : QF) ≠ q := hq.1.symm
        have hcancel_q : ∀ b : QF, q + b = q → b = 0 := fun b h =>
          Subtype.ext (Prod.ext
            (funext fun ρ => by
              have := congr_fun (congr_arg Prod.fst (congr_arg Subtype.val h)) ρ
              change q.1.1 ρ + b.1.1 ρ = q.1.1 ρ at this; change b.1.1 ρ = 0; omega)
            (funext fun ρ => by
              have := congr_fun (congr_arg Prod.snd (congr_arg Subtype.val h)) ρ
              change q.1.2 ρ + b.1.2 ρ = q.1.2 ρ at this; change b.1.2 ρ = 0; omega))
        have hsum_split : ∀ (a : QF),
            (g.coeff.sum fun b c₂ => if a + b = q then f.coeff a * c₂ else 0) =
            if a = 0 then f.coeff 0 * g.coeff q else if a = q then f.coeff q * g.coeff 0 else 0 := by
          intro a
          by_cases ha0 : a = 0
          · subst ha0; rw [if_pos rfl, Finsupp.sum]
            by_cases hgq : q ∈ g.coeff.support
            · rw [Finset.sum_eq_single q]
              · simp
              · intro b _ hb; rw [zero_add]; exact if_neg hb
              · intro hnot; exact absurd hgq hnot
            · rw [Finset.sum_eq_zero (fun b hb => by rw [zero_add]; exact if_neg (fun h => by subst h; exact hgq hb)),
                Finsupp.notMem_support_iff.mp hgq, mul_zero]
          · rw [if_neg ha0]
            by_cases haq : a = q
            · subst haq; rw [if_pos rfl, Finsupp.sum]
              by_cases hg0 : (0 : QF) ∈ g.coeff.support
              · rw [Finset.sum_eq_single 0]
                · simp
                · intro b _ hb; exact if_neg fun h => hb (hcancel_q b h)
                · intro hnot; exact absurd hg0 hnot
              · rw [Finset.sum_eq_zero (fun b hb => if_neg fun h => by have hb0 := hcancel_q b h; subst hb0; exact hg0 hb),
                  Finsupp.notMem_support_iff.mp hg0, mul_zero]
            · rw [if_neg haq, Finsupp.sum]
              refine Finset.sum_eq_zero fun b _ => ?_
              exact if_neg fun hab => by
                rcases hq.2 a b hab with rfl | rfl
                · exact ha0 rfl
                · rw [add_zero] at hab; exact haq hab
        simp_rw [hsum_split]
        have hsub : f.coeff.support ⊆ f.coeff.support ∪ {0, q} := Finset.subset_union_left
        rw [Finset.sum_subset hsub (fun a _ ha => by
          have ha0 : f.coeff a = 0 := Finsupp.notMem_support_iff.mp ha
          split_ifs with h1 h2
          · subst h1; simp [ha0]
          · subst h2; simp [ha0]
          · rfl)]
        rw [← Finset.sum_subset (Finset.subset_union_right : ({0, q} : Finset QF) ⊆ f.coeff.support ∪ {0, q})
          (fun a _ ha => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
            rw [if_neg ha.1, if_neg ha.2])]
        rw [Finset.sum_pair h0q, if_pos rfl, if_neg hq.1, if_pos rfl, mul_comm (f.coeff q)] }
  let fam : S_atoms → Derivation k (AddMonoidAlgebra k QF) k := fun q => atomDer q.1 (hS_atoms_mem q.1 q.2)
  have hli : LinearIndependent k fam := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    have hev := congr_arg (fun D : Derivation k (AddMonoidAlgebra k QF) k =>
      D (AddMonoidAlgebra.single q.1 1)) hc
    simp only [derivation_finsetSum_apply, Derivation.smul_apply, smul_eq_mul,
      Derivation.zero_apply] at hev
    rw [Finset.sum_eq_single q] at hev
    · change c q * (AddMonoidAlgebra.single q.1 (1 : k)).coeff q.1 = 0 at hev
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, mul_one] at hev
      exact hev
    · intro q' _ hne
      have hne1 : q'.1 ≠ q.1 := fun h => hne (Subtype.ext h)
      change c q' * (AddMonoidAlgebra.single q.1 (1 : k)).coeff q'.1 = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne1, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ q) hnot
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, hrank0] at hle
  omega

/-! ## Section 7: Obstruction 4 (Punctured Plane) and Assembly of `OMA.solution` -/

/-- Every minimal prime `Q` over the radical of a squarefree monomial ideal `I = span {∏_{i ∈ T} X i}`
in `MvPolynomial ι k` is generated by the variables `X i ∈ Q`. -/
private lemma minimal_prime_over_monomial_ideal {k ι : Type} [Field k] [Fintype ι]
    (Ts : Set (Finset ι)) (Q : Ideal (MvPolynomial ι k))
    (hQp : Q.IsPrime)
    (hI_le : (Ideal.span ((fun T : Finset ι => ∏ i ∈ T, (MvPolynomial.X i : MvPolynomial ι k)) '' Ts)).radical ≤ Q)
    (hmin : ∀ P : Ideal (MvPolynomial ι k), P.IsPrime →
      (Ideal.span ((fun T : Finset ι => ∏ i ∈ T, (MvPolynomial.X i : MvPolynomial ι k)) '' Ts)).radical ≤ P →
      P ≤ Q → P = Q) :
    Q = Ideal.span {p : MvPolynomial ι k | ∃ i : ι, p = MvPolynomial.X i ∧ MvPolynomial.X i ∈ Q} := by
  classical
  let Q' : Ideal (MvPolynomial ι k) :=
    Ideal.span {p : MvPolynomial ι k | ∃ i : ι, p = MvPolynomial.X i ∧ MvPolynomial.X i ∈ Q}
  let killQ : MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
    MvPolynomial.aeval fun i => if MvPolynomial.X i ∈ Q then 0 else MvPolynomial.X i
  have hQ'_eq_ker : Q' = RingHom.ker killQ.toRingHom := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl, hi⟩
      change killQ (MvPolynomial.X i) = 0
      simp [killQ, hi]
    · intro p hp
      change killQ p = 0 at hp
      let p1 : MvPolynomial ι k :=
        ∑ α ∈ p.support.filter (fun α => ∃ i : ι, 0 < α i ∧ MvPolynomial.X i ∈ Q),
          MvPolynomial.monomial α (MvPolynomial.coeff α p)
      let p2 : MvPolynomial ι k :=
        ∑ α ∈ p.support.filter (fun α => ¬ ∃ i : ι, 0 < α i ∧ MvPolynomial.X i ∈ Q),
          MvPolynomial.monomial α (MvPolynomial.coeff α p)
      have hp_split : p = p1 + p2 := by
        conv_lhs => rw [MvPolynomial.as_sum p]
        exact (Finset.sum_filter_add_sum_filter_not p.support _ _).symm
      have hp1_mem : p1 ∈ Q' := by
        refine Q'.sum_mem fun α hα => ?_
        rw [Finset.mem_filter] at hα
        obtain ⟨i, hi_pos, hiQ⟩ := hα.2
        have hX_mem : MvPolynomial.X i ∈ Q' := Ideal.subset_span ⟨i, rfl, hiQ⟩
        have hdiv : MvPolynomial.X i ∣ MvPolynomial.monomial α (MvPolynomial.coeff α p) := by
          rw [MvPolynomial.monomial_eq]
          refine dvd_mul_of_dvd_right ?_ _
          have hi_supp : i ∈ α.support := Finsupp.mem_support_iff.mpr (by omega)
          rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hi_supp]
          exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
        rcases hdiv with ⟨q, hq⟩
        rw [hq]; exact Q'.mul_mem_right q hX_mem
      have hkill_p1 : killQ p1 = 0 := by
        have hle : Q' ≤ RingHom.ker killQ.toRingHom := by
          rw [Ideal.span_le]; rintro _ ⟨i, rfl, hi⟩; change killQ (MvPolynomial.X i) = 0; simp [killQ, hi]
        exact hle hp1_mem
      have hkill_p2 : killQ p2 = p2 := by
        simp only [p2, map_sum]
        refine Finset.sum_congr rfl fun α hα => ?_
        rw [Finset.mem_filter] at hα
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          map_finsuppProd]
        congr 1
        refine Finsupp.prod_congr fun i hi => ?_
        have hpos : 0 < α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hnotQ : MvPolynomial.X i ∉ Q := fun hQ => hα.2 ⟨i, hpos, hQ⟩
        simp [killQ, hnotQ]
      have hp2_0 : p2 = 0 := by
        rw [← hkill_p2]
        have h0 := hp
        rw [hp_split, map_add, hkill_p1, zero_add] at h0
        exact h0
      rw [hp_split, hp2_0, add_zero]; exact hp1_mem
  have hQ'_prime : Q'.IsPrime := by
    rw [hQ'_eq_ker]
    exact RingHom.ker_isPrime killQ.toRingHom
  have hQ'_le : Q' ≤ Q := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl, hi⟩; exact hi
  have hI_le_Q' : (Ideal.span ((fun T : Finset ι => ∏ i ∈ T, (MvPolynomial.X i : MvPolynomial ι k)) '' Ts)).radical ≤ Q' := by
    have hspan : Ideal.span ((fun T : Finset ι => ∏ i ∈ T, (MvPolynomial.X i : MvPolynomial ι k)) '' Ts) ≤ Q' := by
      rw [Ideal.span_le]
      rintro _ ⟨T, hT, rfl⟩
      have hprodQ : (∏ i ∈ T, (MvPolynomial.X i : MvPolynomial ι k)) ∈ Q :=
        hI_le (Ideal.le_radical (Ideal.subset_span ⟨T, hT, rfl⟩))
      have hprod_prime : ∀ (S : Finset ι),
          (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial ι k)) ∈ Q → ∃ i ∈ S, MvPolynomial.X i ∈ Q := by
        intro S; induction S using Finset.induction_on with
        | empty =>
          intro h1; simp only [Finset.prod_empty] at h1
          exact absurd ((Ideal.eq_top_iff_one Q).mpr h1) hQp.ne_top
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha]; intro hmem
          rcases hQp.mem_or_mem hmem with h1 | h2
          · exact ⟨a, Finset.mem_insert_self a S, h1⟩
          · obtain ⟨i, hiS, hiQ⟩ := ih h2
            exact ⟨i, Finset.mem_insert_of_mem hiS, hiQ⟩
      obtain ⟨i, hiT, hiQ⟩ := hprod_prime T hprodQ
      have hXi : MvPolynomial.X i ∈ Q' := Ideal.subset_span ⟨i, rfl, hiQ⟩
      dsimp only
      rw [← Finset.mul_prod_erase T _ hiT]
      exact Q'.mul_mem_right _ hXi
    rintro x ⟨n, hn⟩
    exact hQ'_prime.mem_of_pow_mem n (hspan hn)
  exact (hmin Q' hQ'_prime hI_le_Q' hQ'_le).symm

private lemma algEquiv_map_radical {k A B : Type} [CommSemiring k] [CommSemiring A] [CommSemiring B]
    [Algebra k A] [Algebra k B] (f : A ≃ₐ[k] B) (I : Ideal A) :
    Ideal.map f.toRingHom I.radical = (Ideal.map f.toRingHom I).radical := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    rintro a ⟨m, hm⟩
    exact ⟨m, by rw [← map_pow]; exact Ideal.mem_map_of_mem _ hm⟩
  · rintro b ⟨m, hm⟩
    have hpre : f.symm b ∈ I.radical := by
      refine ⟨m, ?_⟩
      have h1 := Ideal.mem_map_of_mem f.symm.toRingHom hm
      rw [Ideal.map_map] at h1
      have hid : f.symm.toRingHom.comp f.toRingHom = RingHom.id A :=
        RingHom.ext fun a => by simp
      rw [hid, Ideal.map_id] at h1
      simpa [map_pow] using h1
    rw [← f.apply_symm_apply b]; exact Ideal.mem_map_of_mem _ hpre

private lemma punctured_P0_min {k ι : Type} [Field k] [Fintype ι] (ρ0 ρ1 : ι)
    (hρ_all : ∀ ρ : ι, ρ = ρ0 ∨ ρ = ρ1) :
    let P0 : Ideal (MvPolynomial (Fin 2 × ι) k) :=
      Ideal.span {MvPolynomial.X (0, ρ0), MvPolynomial.X (0, ρ1)}
    let P1 : Ideal (MvPolynomial (Fin 2 × ι) k) :=
      Ideal.span {MvPolynomial.X (1, ρ0), MvPolynomial.X (1, ρ1)}
    let PΔ : Ideal (MvPolynomial (Fin 2 × ι) k) :=
      Ideal.span {MvPolynomial.X (0, ρ0) - MvPolynomial.X (1, ρ0),
        MvPolynomial.X (0, ρ1) - MvPolynomial.X (1, ρ1)}
    P0.IsPrime ∧
      (P0 ⊓ P1 ⊓ PΔ).radical ≤ P0 ∧
      (∀ Q : Ideal (MvPolynomial (Fin 2 × ι) k), Q.IsPrime →
        (P0 ⊓ P1 ⊓ PΔ).radical ≤ Q → Q ≤ P0 → Q = P0) ∧
      MvPolynomial.X (1, ρ0) ∉ P0 := by
  classical
  dsimp only
  set P0 : Ideal (MvPolynomial (Fin 2 × ι) k) :=
    Ideal.span {MvPolynomial.X (0, ρ0), MvPolynomial.X (0, ρ1)}
  set P1 : Ideal (MvPolynomial (Fin 2 × ι) k) :=
    Ideal.span {MvPolynomial.X (1, ρ0), MvPolynomial.X (1, ρ1)}
  set PΔ : Ideal (MvPolynomial (Fin 2 × ι) k) :=
    Ideal.span {MvPolynomial.X (0, ρ0) - MvPolynomial.X (1, ρ0),
      MvPolynomial.X (0, ρ1) - MvPolynomial.X (1, ρ1)}
  let kill0 : MvPolynomial (Fin 2 × ι) k →ₐ[k] MvPolynomial ι k :=
    MvPolynomial.aeval fun p => if p.1 = 0 then 0 else MvPolynomial.X p.2
  have hP0_eq_ker : P0 = RingHom.ker kill0.toRingHom := by
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ (rfl | rfl) <;> (change kill0 _ = 0; simp [kill0])
    · intro p hp; change kill0 p = 0 at hp
      let p1 : MvPolynomial (Fin 2 × ι) k :=
        ∑ α ∈ p.support.filter (fun α => 0 < α (0, ρ0) ∨ 0 < α (0, ρ1)),
          MvPolynomial.monomial α (MvPolynomial.coeff α p)
      let p2 : MvPolynomial (Fin 2 × ι) k :=
        ∑ α ∈ p.support.filter (fun α => ¬ (0 < α (0, ρ0) ∨ 0 < α (0, ρ1))),
          MvPolynomial.monomial α (MvPolynomial.coeff α p)
      have hp_sp : p = p1 + p2 := by
        conv_lhs => rw [MvPolynomial.as_sum p]
        exact (Finset.sum_filter_add_sum_filter_not p.support _ _).symm
      have hp1_mem : p1 ∈ P0 := by
        refine P0.sum_mem fun α hα => ?_
        rw [Finset.mem_filter] at hα
        have hdiv : ∀ v : Fin 2 × ι, 0 < α v → MvPolynomial.X v ∈ P0 →
            MvPolynomial.monomial α (MvPolynomial.coeff α p) ∈ P0 := by
          intro v hv hXv
          rw [MvPolynomial.monomial_eq]
          refine P0.mul_mem_left _ ?_
          have hv_supp : v ∈ α.support := Finsupp.mem_support_iff.mpr (by omega)
          rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hv_supp]
          exact P0.mul_mem_right _ (P0.pow_mem_of_mem hXv (α v) hv)
        rcases hα.2 with h0 | h1
        · exact hdiv (0, ρ0) h0 (Ideal.subset_span (Set.mem_insert _ _))
        · exact hdiv (0, ρ1) h1 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      have hkill1 : kill0 p1 = 0 := by
        have hle : P0 ≤ RingHom.ker kill0.toRingHom := by
          rw [Ideal.span_le]; rintro _ (rfl | rfl) <;> (change kill0 _ = 0; simp [kill0])
        exact hle hp1_mem
      have hp2_0 : p2 = 0 := by
        have hkill2 : kill0 p2 = 0 := by rw [hp_sp, map_add, hkill1, zero_add] at hp; exact hp
        have hemb : p2 = MvPolynomial.rename (fun ρ : ι => ((1 : Fin 2), ρ)) (kill0 p2) := by
          simp only [p2, map_sum]
          refine Finset.sum_congr rfl fun α hα => ?_
          rw [Finset.mem_filter] at hα
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
            map_finsuppProd, map_mul, MvPolynomial.rename_C, map_finsuppProd]
          congr 1
          refine Finsupp.prod_congr fun ⟨i, ρ⟩ hi => ?_
          have hpos : 0 < α (i, ρ) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
          have hi1 : i = 1 := by
            fin_cases i
            · exfalso; rcases hρ_all ρ with rfl | rfl
              · exact hα.2 (Or.inl hpos)
              · exact hα.2 (Or.inr hpos)
            · rfl
          subst hi1; simp [kill0]
        rw [hemb, hkill2, map_zero]
      rw [hp_sp, hp2_0, add_zero]; exact hp1_mem
  have hP0_prime : P0.IsPrime := hP0_eq_ker ▸ RingHom.ker_isPrime kill0.toRingHom
  refine ⟨hP0_prime, fun x ⟨m, hm⟩ => hP0_prime.mem_of_pow_mem m hm.1.1, fun Q hQp hIQ hQP => ?_, ?_⟩
  · apply le_antisymm hQP
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · have hprod : MvPolynomial.X (0, ρ0) * MvPolynomial.X (1, ρ0) *
          (MvPolynomial.X (0, ρ0) - MvPolynomial.X (1, ρ0)) ∈ P0 ⊓ P1 ⊓ PΔ :=
        ⟨⟨Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))),
          Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))⟩,
         Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))⟩
      have hQ := hIQ (Ideal.le_radical hprod)
      rcases hQp.mem_or_mem hQ with h12 | h3
      · rcases hQp.mem_or_mem h12 with h0 | h1
        · exact h0
        · exfalso
          have h1P := hQP h1; rw [hP0_eq_ker] at h1P
          change kill0 (MvPolynomial.X (1, ρ0)) = 0 at h1P
          simp [kill0] at h1P
      · exfalso
        have h3P := hQP h3; rw [hP0_eq_ker] at h3P
        change kill0 (MvPolynomial.X (0, ρ0) - MvPolynomial.X (1, ρ0)) = 0 at h3P
        simp [kill0] at h3P
    · have hprod : MvPolynomial.X (0, ρ1) * MvPolynomial.X (1, ρ1) *
          (MvPolynomial.X (0, ρ1) - MvPolynomial.X (1, ρ1)) ∈ P0 ⊓ P1 ⊓ PΔ :=
        ⟨⟨Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))),
          Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))⟩,
         Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩
      have hQ := hIQ (Ideal.le_radical hprod)
      rcases hQp.mem_or_mem hQ with h12 | h3
      · rcases hQp.mem_or_mem h12 with h0 | h1
        · exact h0
        · exfalso
          have h1P := hQP h1; rw [hP0_eq_ker] at h1P
          change kill0 (MvPolynomial.X (1, ρ1)) = 0 at h1P
          simp [kill0] at h1P
      · exfalso
        have h3P := hQP h3; rw [hP0_eq_ker] at h3P
        change kill0 (MvPolynomial.X (0, ρ1) - MvPolynomial.X (1, ρ1)) = 0 at h3P
        simp [kill0] at h3P
  · intro hX1
    rw [hP0_eq_ker] at hX1
    change kill0 (MvPolynomial.X (1, ρ0)) = 0 at hX1
    simp [kill0] at hX1

private lemma punctured_hilb_ideal (k : Type) [Field k] (F : SmoothSurfaceFan)
    (h2 : (2 : k) ≠ 0) (hu : UnitLattice F = ⊥) (hpic : Subsingleton (PicGroup F))
    (hcones : F.cones2 = ∅) (ρ0 ρ1 : F.rays) (hρ01 : ρ0 ≠ ρ1)
    (hF_rays : F.rays = {ρ0.1, ρ1.1})
    (hρ_all : ∀ ρ : F.rays, ρ = ρ0 ∨ ρ = ρ1) :
    ∃ ePolyF : HilbOpenCoxRing k F 2 ≃ₐ[k] MvPolynomial (Fin 2 × F.rays) k,
      Ideal.map ePolyF.toRingHom (hilbOpenIrrelevantIdeal k F 2) =
        Ideal.span {MvPolynomial.X (0, ρ0), MvPolynomial.X (0, ρ1)} ⊓
        Ideal.span {MvPolynomial.X (1, ρ0), MvPolynomial.X (1, ρ1)} ⊓
        Ideal.span {MvPolynomial.X (0, ρ0) - MvPolynomial.X (1, ρ0),
          MvPolynomial.X (0, ρ1) - MvPolynomial.X (1, ρ1)} ∧
      deckAction k F 2 (Equiv.swap 0 1) (ePolyF.symm (MvPolynomial.X (0, ρ0))) =
        ePolyF.symm (MvPolynomial.X (1, ρ0)) := by
  classical
  have hρ01_val : ρ0.1 ≠ ρ1.1 := fun h => hρ01 (Subtype.ext h)
  have hu_zero : ∀ w : UnitLattice F, w = 0 := fun w => Subtype.ext (by
    have : w.1 ∈ (⊥ : AddSubgroup (Fin 2 → ℤ)) := by rw [← hu]; exact w.2
    exact this)
  let eMon : DiagCoxMonoid F 2 ≃+ (Fin 2 × F.rays → ℕ) :=
    { toFun := fun f p => (f.1 p.1).1 p.2
      invFun := fun h => ⟨fun i => (fun ρ => h (i, ρ), 0), fun i j => Subsingleton.elim _ _⟩
      left_inv := fun f => Subtype.ext (funext fun i => Prod.ext rfl (hu_zero _).symm)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let ePolyF : HilbOpenCoxRing k F 2 ≃ₐ[k] MvPolynomial (Fin 2 × F.rays) k :=
    ((hilbOpenCoxRing_fin2_charNe2_equiv k h2 F).trans
      (AddMonoidAlgebra.domCongr k k eMon)).trans (mvPolyEquivAddMonoidAlgebra k (Fin 2 × F.rays)).symm
  let eOrdMon : (Fin 2 → SurfCoxMonoid F) ≃+ (Fin 2 × F.rays → ℕ) :=
    { toFun := fun f p => (f p.1).1 p.2
      invFun := fun h i => (fun ρ => h (i, ρ), 0)
      left_inv := fun f => funext fun i => Prod.ext rfl (hu_zero _).symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let eOrd : OrderedCoxRing k F 2 ≃ₐ[k] MvPolynomial (Fin 2 × F.rays) k :=
    (AddMonoidAlgebra.domCongr k k eOrdMon).trans (mvPolyEquivAddMonoidAlgebra k (Fin 2 × F.rays)).symm
  have hcomp_ord : eOrd.toAlgHom.comp (hilbOpenToOrdered k F 2) = ePolyF.toAlgHom := by
    apply AlgHom.ext; intro f
    change (mvPolyEquivAddMonoidAlgebra k _).symm
      (AddMonoidAlgebra.domCongr k k eOrdMon
        (AddMonoidAlgebra.mapDomainAlgHom k k (DiagCoxMonoid F 2).subtype f.1)) =
      (mvPolyEquivAddMonoidAlgebra k _).symm (AddMonoidAlgebra.domCongr k k eMon f.1)
    congr 1
    change ((AddMonoidAlgebra.domCongr k k eOrdMon).toAlgHom.comp
      (AddMonoidAlgebra.mapDomainAlgHom k k (DiagCoxMonoid F 2).subtype)) f.1 =
      (AddMonoidAlgebra.domCongr k k eMon).toAlgHom f.1
    refine congr_fun (congr_arg DFunLike.coe ?_) f.1
    apply ama_algHom_ext; intro d
    simp [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.domCongr_single, eMon, eOrdMon]
  let P0 : Ideal (MvPolynomial (Fin 2 × F.rays) k) :=
    Ideal.span {MvPolynomial.X (0, ρ0), MvPolynomial.X (0, ρ1)}
  let P1 : Ideal (MvPolynomial (Fin 2 × F.rays) k) :=
    Ideal.span {MvPolynomial.X (1, ρ0), MvPolynomial.X (1, ρ1)}
  let PΔ : Ideal (MvPolynomial (Fin 2 × F.rays) k) :=
    Ideal.span {MvPolynomial.X (0, ρ0) - MvPolynomial.X (1, ρ0),
      MvPolynomial.X (0, ρ1) - MvPolynomial.X (1, ρ1)}
  have hmap_slot_ray : ∀ (i : Fin 2) (ρ : F.rays),
      eOrd (slotEmbed k F 2 i (surfRayVar k F ρ)) = MvPolynomial.X (i, ρ) := by
    intro i ρ
    apply (mvPolyEquivAddMonoidAlgebra k (Fin 2 × F.rays)).injective
    simp only [eOrd, eOrdMon, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
      slotEmbed, surfRayVar, AddMonoidAlgebra.mapDomainAlgHom_apply,
      AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.domCongr_single,
      mvPolyEquivAddMonoidAlgebra, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X]
    congr 1; ext ⟨i', ρ'⟩
    by_cases hi : i' = i
    · subst hi; simp [Pi.single_apply]
    · simp [hi]
  have hmap_irrel : ∀ i : Fin 2,
      Ideal.map eOrd.toRingHom (Ideal.map (slotEmbed k F 2 i).toRingHom (surfIrrelevantIdeal k F)) =
      Ideal.span {MvPolynomial.X (i, ρ0), MvPolynomial.X (i, ρ1)} := by
    intro i
    rw [Ideal.map_map]
    simp only [surfIrrelevantIdeal, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      have hsc : σ = ∅ ∨ σ = {ρ0.1} ∨ σ = {ρ1.1} := by
        simp only [Finset.mem_coe, surfCones, hcones, Finset.image_empty, Finset.union_empty,
          Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hσ
        rcases hσ with rfl | ⟨v, hv, rfl⟩
        · exact Or.inl rfl
        · rw [hF_rays, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      have hprod : (eOrd.toRingHom.comp (slotEmbed k F 2 i).toRingHom)
          (∏ ρ : F.rays, if ρ.1 ∈ σ then (1 : ToricCoxRing k F) else surfRayVar k F ρ) =
          (if ρ0.1 ∈ σ then 1 else MvPolynomial.X (i, ρ0)) *
          (if ρ1.1 ∈ σ then 1 else MvPolynomial.X (i, ρ1)) := by
        rw [map_prod]
        have huniv : (Finset.univ : Finset F.rays) = {ρ0, ρ1} := by
          ext ρ; simp [hρ_all ρ]
        rw [huniv, Finset.prod_pair hρ01]
        congr 1 <;> (split_ifs <;> simp [hmap_slot_ray])
      dsimp only
      rw [hprod]
      rcases hsc with rfl | rfl | rfl
      · simp only [Finset.notMem_empty, ↓reduceIte]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
      · simp only [Finset.mem_singleton, ↓reduceIte, hρ01_val.symm, one_mul]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      · simp only [Finset.mem_singleton, hρ01_val, ↓reduceIte, mul_one]
        exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [Ideal.span_le]
      rintro p (rfl | rfl)
      · refine Ideal.subset_span ⟨_, ⟨{ρ1.1}, ?_, rfl⟩, ?_⟩
        · simp only [Finset.mem_coe, surfCones, hcones, Finset.image_empty, Finset.union_empty,
            Finset.mem_union, Finset.mem_image]
          exact Or.inr ⟨ρ1.1, ρ1.2, rfl⟩
        · dsimp only
          rw [map_prod, show (Finset.univ : Finset F.rays) = {ρ0, ρ1} by ext ρ; simp [hρ_all ρ],
            Finset.prod_pair hρ01]
          simp [hρ01_val, hmap_slot_ray]
      · refine Ideal.subset_span ⟨_, ⟨{ρ0.1}, ?_, rfl⟩, ?_⟩
        · simp only [Finset.mem_coe, surfCones, hcones, Finset.image_empty, Finset.union_empty,
            Finset.mem_union, Finset.mem_image]
          exact Or.inr ⟨ρ0.1, ρ0.2, rfl⟩
        · dsimp only
          rw [map_prod, show (Finset.univ : Finset F.rays) = {ρ0, ρ1} by ext ρ; simp [hρ_all ρ],
            Finset.prod_pair hρ01]
          simp [hρ01_val.symm, hmap_slot_ray]
  have hmap_diag : ∀ i j : Fin 2, i ≠ j →
      Ideal.map eOrd.toRingHom (orderedDiagIdeal k F 2 i j) = PΔ := by
    intro i j hij
    simp only [orderedDiagIdeal, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨_, (⟨ρ, rfl⟩ | ⟨u, rfl⟩), rfl⟩
      · change eOrd (slotEmbed k F 2 i (surfRayVar k F ρ) - slotEmbed k F 2 j (surfRayVar k F ρ)) ∈ PΔ
        rw [map_sub, hmap_slot_ray, hmap_slot_ray]
        fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
        · rcases hρ_all ρ with rfl | rfl
          · exact Ideal.subset_span (Set.mem_insert _ _)
          · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
        · rcases hρ_all ρ with rfl | rfl
          · rw [← neg_sub]; exact Submodule.neg_mem _ (Ideal.subset_span (Set.mem_insert _ _))
          · rw [← neg_sub]; exact Submodule.neg_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      · dsimp only
        rw [hu_zero u]
        change eOrd (slotEmbed k F 2 i 1 - slotEmbed k F 2 j 1) ∈ PΔ
        rw [map_one, map_one, sub_self, map_zero]; exact Ideal.zero_mem _
    · rw [Ideal.span_le]
      rintro p (rfl | rfl)
      · fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
        · refine Ideal.subset_span ⟨_, Or.inl ⟨ρ0, rfl⟩, ?_⟩
          change eOrd _ = _; rw [map_sub, hmap_slot_ray, hmap_slot_ray]; rfl
        · rw [← neg_sub]; refine Submodule.neg_mem _ (Ideal.subset_span ⟨_, Or.inl ⟨ρ0, rfl⟩, ?_⟩)
          change eOrd _ = _; rw [map_sub, hmap_slot_ray, hmap_slot_ray]; rfl
      · fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
        · refine Ideal.subset_span ⟨_, Or.inl ⟨ρ1, rfl⟩, ?_⟩
          change eOrd _ = _; rw [map_sub, hmap_slot_ray, hmap_slot_ray]; rfl
        · rw [← neg_sub]; refine Submodule.neg_mem _ (Ideal.subset_span ⟨_, Or.inl ⟨ρ1, rfl⟩, ?_⟩)
          change eOrd _ = _; rw [map_sub, hmap_slot_ray, hmap_slot_ray]; rfl
  have hI_poly : Ideal.map ePolyF.toRingHom (hilbOpenIrrelevantIdeal k F 2) = P0 ⊓ P1 ⊓ PΔ := by
    have hcomap : hilbOpenIrrelevantIdeal k F 2 =
        Ideal.comap ePolyF.toRingHom (P0 ⊓ P1 ⊓ PΔ) := by
      rw [hilbOpenIrrelevantIdeal]
      have hord_eq : (⨅ i : Fin 2, Ideal.map (slotEmbed k F 2 i).toRingHom (surfIrrelevantIdeal k F)) ⊓
          (⨅ (i : Fin 2) (j : Fin 2) (_ : i ≠ j), orderedDiagIdeal k F 2 i j) =
          Ideal.comap eOrd.toRingHom (P0 ⊓ P1 ⊓ PΔ) := by
        have hmap_inf : ∀ I J : Ideal (OrderedCoxRing k F 2),
            Ideal.map eOrd.toRingHom (I ⊓ J) = Ideal.map eOrd.toRingHom I ⊓ Ideal.map eOrd.toRingHom J := by
          intro I J; ext x
          simp only [Ideal.mem_inf]
          constructor
          · intro hx; exact ⟨Ideal.map_mono inf_le_left hx, Ideal.map_mono inf_le_right hx⟩
          · rintro ⟨h1, h2⟩
            have hmem' : ∀ K : Ideal (OrderedCoxRing k F 2),
                x ∈ Ideal.map eOrd.toRingHom K → eOrd.symm x ∈ K := by
              intro K hx
              have hsub : Ideal.map eOrd.symm.toRingHom (Ideal.map eOrd.toRingHom K) = K := by
                have hid : eOrd.symm.toRingHom.comp eOrd.toRingHom = RingHom.id _ :=
                  RingHom.ext fun a => by simp
                rw [Ideal.map_map, hid, Ideal.map_id]
              rw [← hsub]; exact Ideal.mem_map_of_mem _ hx
            rw [← eOrd.apply_symm_apply x]
            exact Ideal.mem_map_of_mem _ ⟨hmem' I h1, hmem' J h2⟩
        have hmap_eq : Ideal.map eOrd.toRingHom
            ((⨅ i : Fin 2, Ideal.map (slotEmbed k F 2 i).toRingHom (surfIrrelevantIdeal k F)) ⊓
              (⨅ (i : Fin 2) (j : Fin 2) (_ : i ≠ j), orderedDiagIdeal k F 2 i j)) = P0 ⊓ P1 ⊓ PΔ := by
          rw [hmap_inf]
          have h1 : (⨅ i : Fin 2, Ideal.map (slotEmbed k F 2 i).toRingHom (surfIrrelevantIdeal k F)) =
              Ideal.map (slotEmbed k F 2 0).toRingHom (surfIrrelevantIdeal k F) ⊓
              Ideal.map (slotEmbed k F 2 1).toRingHom (surfIrrelevantIdeal k F) := by
            apply le_antisymm
            · exact le_inf (iInf_le _ 0) (iInf_le _ 1)
            · refine le_iInf fun i => ?_
              fin_cases i
              · exact inf_le_left
              · exact inf_le_right
          have h2' : (⨅ (i : Fin 2) (j : Fin 2) (_ : i ≠ j), orderedDiagIdeal k F 2 i j) =
              orderedDiagIdeal k F 2 0 1 ⊓ orderedDiagIdeal k F 2 1 0 := by
            apply le_antisymm
            · exact le_inf (iInf_le_of_le 0 (iInf_le_of_le 1 (iInf_le _ (by decide))))
                (iInf_le_of_le 1 (iInf_le_of_le 0 (iInf_le _ (by decide))))
            · refine le_iInf fun i => le_iInf fun j => le_iInf fun hij => ?_
              fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
              · exact inf_le_left
              · exact inf_le_right
          rw [h1, h2', hmap_inf, hmap_inf, hmap_irrel 0, hmap_irrel 1, hmap_diag 0 1 (by decide),
            hmap_diag 1 0 (by decide), inf_idem]
        rw [← hmap_eq]; ext a; constructor
        · intro ha; exact Ideal.mem_map_of_mem _ ha
        · intro ha
          have h1 := Ideal.mem_map_of_mem eOrd.symm.toRingHom (Ideal.mem_comap.mp ha)
          rw [Ideal.map_map] at h1
          have hid : eOrd.symm.toRingHom.comp eOrd.toRingHom = RingHom.id _ :=
            RingHom.ext fun x => by simp
          rw [hid, Ideal.map_id] at h1; simpa using h1
      rw [hord_eq, Ideal.comap_comap]
      have hring : eOrd.toRingHom.comp (hilbOpenToOrdered k F 2).toRingHom = ePolyF.toRingHom :=
        RingHom.ext fun x => congr_fun (congr_arg DFunLike.coe hcomp_ord) x
      rw [hring]
    rw [hcomap, Ideal.map_comap_of_surjective ePolyF.toRingHom ePolyF.surjective]
  have hdeck_X : deckAction k F 2 (Equiv.swap 0 1) (ePolyF.symm (MvPolynomial.X (0, ρ0))) =
      ePolyF.symm (MvPolynomial.X (1, ρ0)) := by
    apply Subtype.ext
    have hX_val : ∀ i : Fin 2, (ePolyF.symm (MvPolynomial.X (i, ρ0))).1 =
        AddMonoidAlgebra.single (eMon.symm (Pi.single (i, ρ0) 1)) 1 := by
      intro i
      change (hilbOpenCoxRing_fin2_charNe2_equiv k h2 F) (ePolyF.symm (MvPolynomial.X (i, ρ0))) = _
      simp only [ePolyF, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm,
        AlgEquiv.apply_symm_apply, mvPolyEquivAddMonoidAlgebra, AlgEquiv.ofAlgHom_apply,
        MvPolynomial.aeval_X, AddMonoidAlgebra.domCongr_symm, AddMonoidAlgebra.domCongr_single]
    change permDiagRing k F 2 (Equiv.swap 0 1) (ePolyF.symm (MvPolynomial.X (0, ρ0))).1 =
      (ePolyF.symm (MvPolynomial.X (1, ρ0))).1
    rw [hX_val 0, hX_val 1, permDiagRing, AddMonoidAlgebra.domCongr_single]
    have hsw0 : (Equiv.swap (0 : Fin 2) 1)⁻¹ 0 = 1 := by decide
    have hsw1 : (Equiv.swap (0 : Fin 2) 1)⁻¹ 1 = 0 := by decide
    congr 1; apply Subtype.ext; funext i; apply Prod.ext
    · funext ρ; fin_cases i
      · change (Pi.single ((0 : Fin 2), ρ0) 1 : Fin 2 × F.rays → ℕ) ((Equiv.swap 0 1)⁻¹ 0, ρ) =
          (Pi.single ((1 : Fin 2), ρ0) 1 : Fin 2 × F.rays → ℕ) (0, ρ)
        rw [hsw0]; simp
      · change (Pi.single ((0 : Fin 2), ρ0) 1 : Fin 2 × F.rays → ℕ) ((Equiv.swap 0 1)⁻¹ 1, ρ) =
          (Pi.single ((1 : Fin 2), ρ0) 1 : Fin 2 × F.rays → ℕ) (1, ρ)
        rw [hsw1]; simp [Pi.single_apply]
    · rfl
  exact ⟨ePolyF, hI_poly, hdeck_X⟩

/-- Obstruction 4: When `n = 2`, `(2 : k) ≠ 0`, `UnitLattice F = ⊥`, `Subsingleton (PicGroup F)`,
and `F.cones2 = ∅` (the punctured affine plane `𝔸² \ {0}`), the deck swap `Equiv.swap 0 1` moves a
minimal prime `P₀` of the radical missing ideal to `P₁ ≠ P₀`, contradicting torus-character invariance. -/
private lemma obstruction_punctured (k : Type) [Field k] (F : SmoothSurfaceFan)
    (h2 : (2 : k) ≠ 0) (hu : UnitLattice F = ⊥) (hpic : Subsingleton (PicGroup F))
    (hcones : F.cones2 = ∅) (hg : ∃ g : Matrix.GeneralLinearGroup (Fin 2) ℤ, fanMapGL2 g puncturedPlaneFan = F) :
    ¬ HasToricHilbOpenCoxModel k F 2 := by
  classical
  rintro ⟨Δ', ⟨eU⟩, e, hDeck, hRad⟩
  obtain ⟨g, hg⟩ := hg
  have hF_rays : F.rays = {g.1.mulVec e2_0, g.1.mulVec e2_1} := by
    rw [← hg]; simp [fanMapGL2, puncturedPlaneFan]
  have hr01_ne : g.1.mulVec e2_0 ≠ g.1.mulVec e2_1 :=
    fun h => (by decide : e2_0 ≠ e2_1) (gl2_mulVec_injective g h)
  let ρ0 : F.rays := ⟨g.1.mulVec e2_0, by rw [hF_rays]; simp⟩
  let ρ1 : F.rays := ⟨g.1.mulVec e2_1, by rw [hF_rays]; simp⟩
  have hρ01 : ρ0 ≠ ρ1 := fun h => hr01_ne (congr_arg Subtype.val h)
  have hρ_all : ∀ ρ : F.rays, ρ = ρ0 ∨ ρ = ρ1 := by
    intro ⟨v, hv⟩; rw [hF_rays, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hu_zero : ∀ w : UnitLattice F, w = 0 := fun w => Subtype.ext (by
    have : w.1 ∈ (⊥ : AddSubgroup (Fin 2 → ℤ)) := by rw [← hu]; exact w.2
    exact this)
  obtain ⟨ePolyF, hI_poly, hdeck_X⟩ :=
    punctured_hilb_ideal k F h2 hu hpic hcones ρ0 ρ1 hρ01 hF_rays hρ_all
  let P0 : Ideal (MvPolynomial (Fin 2 × F.rays) k) :=
    Ideal.span {MvPolynomial.X (0, ρ0), MvPolynomial.X (0, ρ1)}
  let P1 : Ideal (MvPolynomial (Fin 2 × F.rays) k) :=
    Ideal.span {MvPolynomial.X (1, ρ0), MvPolynomial.X (1, ρ1)}
  let PΔ : Ideal (MvPolynomial (Fin 2 × F.rays) k) :=
    Ideal.span {MvPolynomial.X (0, ρ0) - MvPolynomial.X (1, ρ0),
      MvPolynomial.X (0, ρ1) - MvPolynomial.X (1, ρ1)}
  obtain ⟨hP0_prime, hP0_rad_le, hP0_min_q, hX1_not_P0⟩ := punctured_P0_min (k := k) ρ0 ρ1 hρ_all
  have huΔ : fanUnitLattice Δ' = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    have h0 : eU ⟨x, hx⟩ = 0 := hu_zero _
    exact congr_arg Subtype.val (eU.injective (h0.trans (map_zero eU).symm))
  let eΔ : FanCoxRing k Δ' ≃ₐ[k] MvPolynomial Δ'.rays k := fanCoxRing_equiv_mvPoly_of_unitBot k Δ' huΔ
  have heΔ_ray : ∀ ρ : Δ'.rays, eΔ (fanRayVar k Δ' ρ) = MvPolynomial.X ρ :=
    fanCoxRing_equiv_mvPoly_rayVar k Δ' huΔ
  let Φ : MvPolynomial (Fin 2 × F.rays) k ≃ₐ[k] MvPolynomial Δ'.rays k :=
    (ePolyF.symm.trans e).trans eΔ
  let QΔ : Ideal (MvPolynomial Δ'.rays k) := Ideal.map Φ.toRingHom P0
  let Ts : Set (Finset Δ'.rays) :=
    (fun σ : Finset (Fin 4 → ℤ) => Finset.univ.filter fun ρ : Δ'.rays => ρ.1 ∉ σ) ''
      (Δ'.cones : Set (Finset (Fin 4 → ℤ)))
  have hfan_mon : Ideal.map eΔ.toRingHom (fanIrrelevantIdeal k Δ') =
      Ideal.span ((fun T : Finset Δ'.rays => ∏ ρ ∈ T, (MvPolynomial.X ρ : MvPolynomial Δ'.rays k)) '' Ts) := by
    have hσ_eq : ∀ σ : Finset (Fin 4 → ℤ),
        eΔ (∏ ρ : Δ'.rays, if ρ.1 ∈ σ then 1 else fanRayVar k Δ' ρ) =
        ∏ ρ ∈ Finset.univ.filter (fun ρ : Δ'.rays => ρ.1 ∉ σ), MvPolynomial.X ρ := by
      intro σ
      rw [map_prod]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ρ : Δ'.rays => ρ.1 ∉ σ)]
      have h1 : (∏ ρ ∈ Finset.univ.filter (fun ρ : Δ'.rays => ρ.1 ∉ σ),
          eΔ (if ρ.1 ∈ σ then 1 else fanRayVar k Δ' ρ)) =
          ∏ ρ ∈ Finset.univ.filter (fun ρ : Δ'.rays => ρ.1 ∉ σ), MvPolynomial.X ρ := by
        refine Finset.prod_congr rfl fun ρ hρ => ?_
        rw [Finset.mem_filter] at hρ; rw [if_neg hρ.2, heΔ_ray]
      have h2' : (∏ ρ ∈ Finset.univ.filter (fun ρ : Δ'.rays => ¬ ρ.1 ∉ σ),
          eΔ (if ρ.1 ∈ σ then 1 else fanRayVar k Δ' ρ)) = 1 := by
        refine Finset.prod_eq_one fun ρ hρ => ?_
        rw [Finset.mem_filter, not_not] at hρ; rw [if_pos hρ.2, map_one]
      rw [h1, h2', mul_one]
    simp only [fanIrrelevantIdeal, Ideal.map_span]
    congr 1; ext p; constructor
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨Finset.univ.filter (fun ρ : Δ'.rays => ρ.1 ∉ σ), ⟨σ, hσ, rfl⟩, (hσ_eq σ).symm⟩
    · rintro ⟨T, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨∏ ρ : Δ'.rays, if ρ.1 ∈ σ then 1 else fanRayVar k Δ' ρ, ⟨σ, hσ, rfl⟩, hσ_eq σ⟩
  have hRad_Φ : Ideal.map Φ.toRingHom (P0 ⊓ P1 ⊓ PΔ).radical =
      (Ideal.span ((fun T : Finset Δ'.rays => ∏ ρ ∈ T, (MvPolynomial.X ρ : MvPolynomial Δ'.rays k)) '' Ts)).radical := by
    have h1 : (P0 ⊓ P1 ⊓ PΔ).radical = Ideal.map ePolyF.toRingHom (hilbOpenIrrelevantIdeal k F 2).radical := by
      rw [← hI_poly, algEquiv_map_radical ePolyF]
    have h2' : (Ideal.span ((fun T : Finset Δ'.rays => ∏ ρ ∈ T, (MvPolynomial.X ρ : MvPolynomial Δ'.rays k)) '' Ts)).radical =
        Ideal.map eΔ.toRingHom (fanIrrelevantIdeal k Δ').radical := by
      rw [← hfan_mon, algEquiv_map_radical eΔ]
    rw [h1, h2', ← hRad]
    have hcomp : Φ.toRingHom.comp ePolyF.toRingHom = eΔ.toRingHom.comp e.toRingHom :=
      RingHom.ext fun x => by simp [Φ]
    rw [Ideal.map_map, hcomp, ← Ideal.map_map]
  have hQΔ_prime : QΔ.IsPrime := by
    have heq : QΔ = Ideal.comap Φ.symm.toRingHom P0 := by
      ext y; constructor
      · intro hy
        have h1 := Ideal.mem_map_of_mem Φ.symm.toRingHom hy
        rw [Ideal.map_map] at h1
        have hid : Φ.symm.toRingHom.comp Φ.toRingHom = RingHom.id _ :=
          RingHom.ext fun a => by simp
        rw [hid, Ideal.map_id] at h1; exact h1
      · intro hy; rw [← Φ.apply_symm_apply y]; exact Ideal.mem_map_of_mem _ hy
    rw [heq]; exact hP0_prime.comap Φ.symm.toRingHom
  have hQΔ_mon := minimal_prime_over_monomial_ideal Ts QΔ hQΔ_prime
    (by rw [← hRad_Φ]; exact Ideal.map_mono hP0_rad_le)
    (fun P hPp hIP hPQ => by
      let P_back := Ideal.comap Φ.toRingHom P
      have hPb_p : P_back.IsPrime := hPp.comap Φ.toRingHom
      have hPb_I : (P0 ⊓ P1 ⊓ PΔ).radical ≤ P_back := by
        intro x hx; exact hIP (by rw [← hRad_Φ]; exact Ideal.mem_map_of_mem _ hx)
      have hPb_le : P_back ≤ P0 := by
        intro x hx
        have h1 := Ideal.mem_map_of_mem Φ.symm.toRingHom (hPQ hx)
        rw [Ideal.map_map] at h1
        have hid : Φ.symm.toRingHom.comp Φ.toRingHom = RingHom.id _ :=
          RingHom.ext fun a => by simp
        rw [hid, Ideal.map_id] at h1; simpa using h1
      have heq := hP0_min_q P_back hPb_p hPb_I hPb_le
      rw [← Ideal.map_comap_of_surjective Φ.toRingHom Φ.surjective P]; exact congr_arg (Ideal.map Φ.toRingHom) heq)
  obtain ⟨χ, hχ⟩ := hDeck (Equiv.swap 0 1)
  have hchar_QΔ : ∀ p ∈ QΔ, eΔ (monoidCharAut k χ (eΔ.symm p)) ∈ QΔ := by
    intro p hp
    rw [hQΔ_mon] at hp ⊢
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ => by rw [map_add, map_add, map_add]; exact Ideal.add_mem _ h₁ h₂)
      (fun a _ _ hb => by rw [smul_eq_mul, map_mul, map_mul, map_mul]; exact Ideal.mul_mem_left _ _ hb) hp
    rintro _ ⟨ρ, rfl, hρQ⟩
    have hray : eΔ.symm (MvPolynomial.X ρ) = fanRayVar k Δ' ρ := by
      apply eΔ.injective; rw [eΔ.apply_symm_apply, heΔ_ray]
    rw [hray]
    have hact : monoidCharAut k χ (fanRayVar k Δ' ρ) =
        (χ (Multiplicative.ofAdd (Pi.single ρ 1, 0)) : k) • fanRayVar k Δ' ρ := by
      simp [monoidCharAut, fanRayVar]
    rw [hact, map_smul, heΔ_ray, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨ρ, rfl, hρQ⟩)
  have hX0_mem : Φ (MvPolynomial.X (0, ρ0)) ∈ QΔ :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _))
  have hact_mem := hchar_QΔ _ hX0_mem
  have hswap_eq : eΔ (monoidCharAut k χ (eΔ.symm (Φ (MvPolynomial.X (0, ρ0))))) =
      Φ (MvPolynomial.X (1, ρ0)) := by
    have h1 : eΔ.symm (Φ (MvPolynomial.X (0, ρ0))) = e (ePolyF.symm (MvPolynomial.X (0, ρ0))) := by
      simp [Φ]
    rw [h1, ← hχ, hdeck_X]; simp [Φ]
  rw [hswap_eq] at hact_mem
  have hX1_P0 : MvPolynomial.X (1, ρ0) ∈ P0 := by
    have h1 := Ideal.mem_map_of_mem Φ.symm.toRingHom hact_mem
    rw [Ideal.map_map] at h1
    have hid : Φ.symm.toRingHom.comp Φ.toRingHom = RingHom.id _ :=
      RingHom.ext fun a => by simp
    rw [hid, Ideal.map_id] at h1; simpa using h1
  exact hX1_not_P0 hX1_P0

/-- Main classification of MathOverflow 321635 (Part 2 of `OMA.S_mo_321635.main`). -/
private lemma part2_classification (k : Type) [Field k] [IsAlgClosed k]
    (F : SmoothSurfaceFan) (n : ℕ) (hn : 2 ≤ n) :
    HasToricHilbOpenCoxModel k F n ↔ IsAffinePlaneFan F ∧ n = 2 ∧ (2 : k) ≠ 0 := by
  constructor
  · intro hModel
    by_cases h2 : (2 : k) = 0
    · exact absurd hModel (obstruction_modular_or_ge3 k F n hn (Or.inl h2))
    · by_cases hn2 : n = 2
      · subst hn2
        rcases (part1_fan_classification F).2 with hu | ⟨hu, hpic⟩ | ⟨hu, hpic, hcones, hg⟩ | hA2
        · exact absurd hModel (obstruction_units k F h2 hu)
        · exact absurd hModel (obstruction_picard k F h2 hu hpic)
        · exact absurd hModel (obstruction_punctured k F h2 hu hpic hcones hg)
        · exact ⟨hA2, rfl, h2⟩
      · exact absurd hModel (obstruction_modular_or_ge3 k F n hn (Or.inr (by omega)))
  · rintro ⟨hA2, rfl, h2⟩
    exact part2_positive k F hA2 h2

/-! ## Section 2: Universal Cyclic-Matrix Atlas for `Hilb^2(𝔸²)` and Monomial Toric Structure -/

private def compMatX {R : Type} [CommRing R] (t d : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, -d; 1, t]

private lemma compMatX_sq {R : Type} [CommRing R] (t d : R) :
    compMatX t d ^ 2 - t • compMatX t d + d • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [compMatX, pow_two]; try ring)

private def evalChartXAlg {R : Type} [CommRing R] (t d a b : R) :
    MvPolynomial (Fin 2) R →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  (Polynomial.aeval (compMatX t d)).comp
    (MvPolynomial.aeval ![Polynomial.X, Polynomial.C a + Polynomial.C b * Polynomial.X])

private lemma evalChartXAlg_X0 {R : Type} [CommRing R] (t d a b : R) :
    evalChartXAlg t d a b (MvPolynomial.X 0) = compMatX t d := by
  simp [evalChartXAlg]

private lemma evalChartXAlg_X1 {R : Type} [CommRing R] (t d a b : R) :
    evalChartXAlg t d a b (MvPolynomial.X 1) =
      a • (1 : Matrix (Fin 2) (Fin 2) R) + b • compMatX t d := by
  simp [evalChartXAlg, Algebra.algebraMap_eq_smul_one]

private lemma evalChartXAlg_C {R : Type} [CommRing R] (t d a b r : R) :
    evalChartXAlg t d a b (MvPolynomial.C r) = r • (1 : Matrix (Fin 2) (Fin 2) R) := by
  simp [evalChartXAlg, Algebra.algebraMap_eq_smul_one]

private lemma evalChartXAlg_ker {R : Type} [CommRing R] (t d a b : R) :
    chartXIdeal R t d a b ≤ RingHom.ker (evalChartXAlg t d a b).toRingHom := by
  rw [chartXIdeal, Ideal.span_le]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rcases hp with rfl | rfl
  · simp only [map_add, map_sub, map_pow, map_mul, evalChartXAlg_X0, evalChartXAlg_C,
      smul_mul_assoc, one_mul]
    exact compMatX_sq t d
  · simp only [map_sub, map_mul, evalChartXAlg_X0, evalChartXAlg_X1, evalChartXAlg_C,
      smul_mul_assoc, one_mul]
    abel

private lemma chartX_exists_lincomb {R : Type} [CommRing R] (t d a b : R)
    (p : MvPolynomial (Fin 2) R) :
    ∃ c₀ c₁ : R, Ideal.Quotient.mk (chartXIdeal R t d a b) p =
      c₀ • Ideal.Quotient.mk (chartXIdeal R t d a b) 1 +
      c₁ • Ideal.Quotient.mk (chartXIdeal R t d a b) (MvPolynomial.X 0) := by
  set I := chartXIdeal R t d a b
  have hmkC : ∀ r : R,
      Ideal.Quotient.mk I (MvPolynomial.C r) = algebraMap R (MvPolynomial (Fin 2) R ⧸ I) r :=
    fun r => by rw [← MvPolynomial.algebraMap_eq]; rfl
  have hsmul : ∀ (r : R) (q : MvPolynomial (Fin 2) R ⧸ I),
      r • q = algebraMap R (MvPolynomial (Fin 2) R ⧸ I) r * q :=
    fun r q => Algebra.smul_def r q
  have hx2 : Ideal.Quotient.mk I (MvPolynomial.X 0 ^ 2) =
      t • Ideal.Quotient.mk I (MvPolynomial.X 0) - d • Ideal.Quotient.mk I 1 := by
    have hmem : MvPolynomial.X 0 ^ 2 - MvPolynomial.C t * MvPolynomial.X 0 + MvPolynomial.C d ∈ I :=
      Ideal.subset_span (by simp)
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simp only [map_add, map_sub, map_mul, hmkC, hsmul, map_one, mul_one] at h0 ⊢
    linear_combination h0
  have hy : Ideal.Quotient.mk I (MvPolynomial.X 1) =
      a • Ideal.Quotient.mk I 1 + b • Ideal.Quotient.mk I (MvPolynomial.X 0) := by
    have hmem : MvPolynomial.X 1 - MvPolynomial.C a - MvPolynomial.C b * MvPolynomial.X 0 ∈ I :=
      Ideal.subset_span (by simp)
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simp only [map_sub, map_mul, hmkC, hsmul, map_one, mul_one] at h0 ⊢
    linear_combination h0
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨r, 0, ?_⟩
    rw [zero_smul, add_zero, hsmul, map_one, mul_one]
    exact hmkC r
  | add p₁ p₂ h₁ h₂ =>
    rcases h₁ with ⟨c₀, c₁, hp₁⟩
    rcases h₂ with ⟨e₀, e₁, hp₂⟩
    refine ⟨c₀ + e₀, c₁ + e₁, ?_⟩
    rw [map_add, hp₁, hp₂, add_smul, add_smul]
    abel
  | mul_X p₁ i hp₁ =>
    rcases hp₁ with ⟨c₀, c₁, h1⟩
    have hx2' : Ideal.Quotient.mk I (MvPolynomial.X 0) ^ 2 =
        algebraMap R (MvPolynomial (Fin 2) R ⧸ I) t * Ideal.Quotient.mk I (MvPolynomial.X 0) -
        algebraMap R (MvPolynomial (Fin 2) R ⧸ I) d := by
      simpa only [map_pow, hsmul, map_one, mul_one] using hx2
    fin_cases i
    · refine ⟨-d * c₁, c₀ + t * c₁, ?_⟩
      change Ideal.Quotient.mk I (p₁ * MvPolynomial.X 0) = _
      rw [map_mul, h1]
      simp only [hsmul, map_add, map_mul, map_neg, map_one, mul_one]
      linear_combination algebraMap R (MvPolynomial (Fin 2) R ⧸ I) c₁ * hx2'
    · refine ⟨a * c₀ - b * d * c₁, b * c₀ + (a + b * t) * c₁, ?_⟩
      change Ideal.Quotient.mk I (p₁ * MvPolynomial.X 1) = _
      rw [map_mul, h1, hy]
      simp only [hsmul, map_add, map_sub, map_mul, map_one, mul_one]
      linear_combination algebraMap R (MvPolynomial (Fin 2) R ⧸ I) c₁ *
        algebraMap R (MvPolynomial (Fin 2) R ⧸ I) b * hx2'

private lemma chartX_basis (R : Type) [CommRing R] (t d a b : R) :
    ∃ bx : Module.Basis (Fin 2) R (MvPolynomial (Fin 2) R ⧸ chartXIdeal R t d a b),
      bx 0 = Ideal.Quotient.mk _ 1 ∧ bx 1 = Ideal.Quotient.mk _ (MvPolynomial.X 0) := by
  set I := chartXIdeal R t d a b
  let evalQ : (MvPolynomial (Fin 2) R ⧸ I) →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
    Ideal.Quotient.liftₐ I (evalChartXAlg t d a b)
      (fun p hp => RingHom.mem_ker.mp (evalChartXAlg_ker t d a b hp))
  let φ : (MvPolynomial (Fin 2) R ⧸ I) →ₗ[R] (Fin 2 → R) :=
    { toFun := fun q => (evalQ q).mulVec ![1, 0]
      map_add' := fun q₁ q₂ => by simp [map_add, Matrix.add_mulVec]
      map_smul' := fun r q => by simp [map_smul, Matrix.smul_mulVec] }
  have hφ1 : φ (Ideal.Quotient.mk I 1) = ![1, 0] := by
    change (evalChartXAlg t d a b 1).mulVec ![1, 0] = ![1, 0]
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hφx : φ (Ideal.Quotient.mk I (MvPolynomial.X 0)) = ![0, 1] := by
    change (evalChartXAlg t d a b (MvPolynomial.X 0)).mulVec ![1, 0] = ![0, 1]
    ext i; fin_cases i <;>
      simp [evalChartXAlg_X0, compMatX, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  let ψ : (Fin 2 → R) →ₗ[R] (MvPolynomial (Fin 2) R ⧸ I) :=
    { toFun := fun v => v 0 • Ideal.Quotient.mk I 1 + v 1 • Ideal.Quotient.mk I (MvPolynomial.X 0)
      map_add' := fun u v => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  let e : (MvPolynomial (Fin 2) R ⧸ I) ≃ₗ[R] (Fin 2 → R) :=
    LinearEquiv.ofLinear φ ψ
      (by
        ext v i
        simp only [LinearMap.comp_apply, LinearMap.id_apply, ψ, LinearMap.coe_mk, AddHom.coe_mk,
          map_add, map_smul, hφ1, hφx]
        fin_cases i <;> simp)
      (by
        apply LinearMap.ext
        intro q
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
        obtain ⟨c₀, c₁, hcomb⟩ := chartX_exists_lincomb t d a b p
        change Ideal.Quotient.mk I p =
          c₀ • Ideal.Quotient.mk I 1 + c₁ • Ideal.Quotient.mk I (MvPolynomial.X 0) at hcomb
        simp only [LinearMap.comp_apply, LinearMap.id_apply, hcomb, map_add, map_smul, hφ1, hφx,
          ψ, LinearMap.coe_mk, AddHom.coe_mk]
        simp)
  refine ⟨(Pi.basisFun R (Fin 2)).map e.symm, ?_, ?_⟩
  · simp [Module.Basis.map_apply, e, ψ]
  · simp [Module.Basis.map_apply, e, ψ]

private def swapXYAlg (R : Type) [CommRing R] :
    MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)

private lemma swapXYAlg_chartXIdeal (R : Type) [CommRing R] (t' d' a' b' : R) :
    Ideal.map (swapXYAlg R).toRingHom (chartXIdeal R t' d' a' b') = chartYIdeal R t' d' a' b' := by
  rw [chartXIdeal, chartYIdeal, Ideal.map_span]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, rfl | rfl, rfl⟩
    · left
      simp [swapXYAlg, MvPolynomial.renameEquiv_apply]
    · right
      simp [swapXYAlg, MvPolynomial.renameEquiv_apply]
  · rintro (rfl | rfl)
    · exact ⟨_, Or.inl rfl, by simp [swapXYAlg, MvPolynomial.renameEquiv_apply]⟩
    · exact ⟨_, Or.inr rfl, by simp [swapXYAlg, MvPolynomial.renameEquiv_apply]⟩

private lemma chartY_basis (R : Type) [CommRing R] (t' d' a' b' : R) :
    ∃ by_ : Module.Basis (Fin 2) R (MvPolynomial (Fin 2) R ⧸ chartYIdeal R t' d' a' b'),
      by_ 0 = Ideal.Quotient.mk _ 1 ∧ by_ 1 = Ideal.Quotient.mk _ (MvPolynomial.X 1) := by
  obtain ⟨bx, h0, h1⟩ := chartX_basis R t' d' a' b'
  let eQ : (MvPolynomial (Fin 2) R ⧸ chartXIdeal R t' d' a' b') ≃ₗ[R]
      (MvPolynomial (Fin 2) R ⧸ chartYIdeal R t' d' a' b') :=
    (Ideal.quotientEquivAlg (chartXIdeal R t' d' a' b') (chartYIdeal R t' d' a' b')
      (swapXYAlg R) (swapXYAlg_chartXIdeal R t' d' a' b').symm).toLinearEquiv
  refine ⟨bx.map eQ, ?_, ?_⟩
  · simp only [Module.Basis.map_apply, h0]
    change Ideal.Quotient.mk (chartYIdeal R t' d' a' b') (swapXYAlg R 1) =
      Ideal.Quotient.mk (chartYIdeal R t' d' a' b') 1
    rw [map_one]
  · simp only [Module.Basis.map_apply, h1]
    change Ideal.Quotient.mk (chartYIdeal R t' d' a' b') (swapXYAlg R (MvPolynomial.X 0)) =
      Ideal.Quotient.mk (chartYIdeal R t' d' a' b') (MvPolynomial.X 1)
    simp [swapXYAlg, MvPolynomial.renameEquiv_apply]

private lemma glueXY_ideal_eq_and_inv (R : Type) [CommRing R] (t d a : R) (b : Rˣ) :
    let q := glueXY R t d a b
    chartXIdeal R t d a (b : R) = chartYIdeal R q.1 q.2.1 q.2.2.1 (q.2.2.2 : R) ∧
    glueXY R q.1 q.2.1 q.2.2.1 q.2.2.2 = (t, d, a, b) := by
  dsimp only [glueXY]
  set b' : R := ((b⁻¹ : Rˣ) : R)
  have hbb' : (b : R) * b' = 1 := Units.mul_inv b
  have hb'b : b' * (b : R) = 1 := Units.inv_mul b
  set t' : R := 2 * a + (b : R) * t
  set d' : R := a ^ 2 + a * (b : R) * t + (b : R) ^ 2 * d
  set a' : R := -a * b'
  constructor
  · apply le_antisymm
    · rw [chartXIdeal, Ideal.span_le]
      set fy : MvPolynomial (Fin 2) R :=
        MvPolynomial.X 1 ^ 2 - MvPolynomial.C t' * MvPolynomial.X 1 + MvPolynomial.C d'
      set lx : MvPolynomial (Fin 2) R :=
        MvPolynomial.X 0 - MvPolynomial.C a' - MvPolynomial.C b' * MvPolynomial.X 1
      have hfy : fy ∈ chartYIdeal R t' d' a' b' := Ideal.subset_span (by simp [fy])
      have hlx : lx ∈ chartYIdeal R t' d' a' b' := Ideal.subset_span (by simp [lx])
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · have hid : MvPolynomial.X 0 ^ 2 - MvPolynomial.C t * MvPolynomial.X 0 + MvPolynomial.C d =
            MvPolynomial.C (b' ^ 2) * fy +
            (MvPolynomial.X 0 + MvPolynomial.C a' + MvPolynomial.C b' * MvPolynomial.X 1 -
              MvPolynomial.C t) * lx := by
          simp only [fy, lx, t', d', a', map_add, map_mul, map_neg, map_pow, map_ofNat]
          have hc1 : MvPolynomial.C (b : R) * MvPolynomial.C b' = (1 : MvPolynomial (Fin 2) R) := by
            rw [← map_mul, hbb', map_one]
          linear_combination
            (-(MvPolynomial.C (b : R) * MvPolynomial.C b' + 1) * MvPolynomial.C d -
              MvPolynomial.C a * MvPolynomial.C b' * MvPolynomial.C t +
              MvPolynomial.C b' * MvPolynomial.C t * MvPolynomial.X 1) * hc1
        rw [hid]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hfy) (Ideal.mul_mem_left _ _ hlx)
      · have hid : MvPolynomial.X 1 - MvPolynomial.C a - MvPolynomial.C (b : R) * MvPolynomial.X 0 =
            (-MvPolynomial.C (b : R)) * lx := by
          simp only [lx, a', map_mul, map_neg]
          have hc1 : MvPolynomial.C (b : R) * MvPolynomial.C b' = (1 : MvPolynomial (Fin 2) R) := by
            rw [← map_mul, hbb', map_one]
          linear_combination (MvPolynomial.X 1 - MvPolynomial.C a) * hc1.symm
        rw [hid]
        exact Ideal.mul_mem_left _ _ hlx
    · rw [chartYIdeal, Ideal.span_le]
      set fx : MvPolynomial (Fin 2) R :=
        MvPolynomial.X 0 ^ 2 - MvPolynomial.C t * MvPolynomial.X 0 + MvPolynomial.C d
      set ly : MvPolynomial (Fin 2) R :=
        MvPolynomial.X 1 - MvPolynomial.C a - MvPolynomial.C (b : R) * MvPolynomial.X 0
      have hfx : fx ∈ chartXIdeal R t d a (b : R) := Ideal.subset_span (by simp [fx])
      have hly : ly ∈ chartXIdeal R t d a (b : R) := Ideal.subset_span (by simp [ly])
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · have hid : MvPolynomial.X 1 ^ 2 - MvPolynomial.C t' * MvPolynomial.X 1 + MvPolynomial.C d' =
            MvPolynomial.C ((b : R) ^ 2) * fx +
            (MvPolynomial.X 1 + MvPolynomial.C a + MvPolynomial.C (b : R) * MvPolynomial.X 0 -
              MvPolynomial.C t') * ly := by
          simp only [fx, ly, t', d', map_add, map_mul, map_pow, map_ofNat]
          ring
        rw [hid]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hfx) (Ideal.mul_mem_left _ _ hly)
      · have hid : MvPolynomial.X 0 - MvPolynomial.C a' - MvPolynomial.C b' * MvPolynomial.X 1 =
            (-MvPolynomial.C b') * ly := by
          simp only [ly, a', map_mul, map_neg]
          have hc1 : MvPolynomial.C b' * MvPolynomial.C (b : R) = (1 : MvPolynomial (Fin 2) R) := by
            rw [← map_mul, hb'b, map_one]
          linear_combination MvPolynomial.X 0 * hc1.symm
        rw [hid]
        exact Ideal.mul_mem_left _ _ hly
  · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · change 2 * a' + b' * t' = t
      simp only [a', t']
      linear_combination t * hb'b
    · change a' ^ 2 + a' * b' * t' + b' ^ 2 * d' = d
      simp only [a', t', d']
      linear_combination (b' * (b : R) * d + d) * hb'b
    · change -a' * (b : R) = a
      simp only [a']
      linear_combination a * hb'b
    · exact inv_inv b

private lemma part3b_chartX_unique (k : Type) [Field k] (t₁ d₁ a₁ b₁ t₂ d₂ a₂ b₂ : k)
    (heq : chartXIdeal k t₁ d₁ a₁ b₁ = chartXIdeal k t₂ d₂ a₂ b₂) :
    t₁ = t₂ ∧ d₁ = d₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 : MvPolynomial.X 0 ^ 2 - MvPolynomial.C t₂ * MvPolynomial.X 0 + MvPolynomial.C d₂ ∈
      chartXIdeal k t₁ d₁ a₁ b₁ := by
    rw [heq]; exact Ideal.subset_span (by simp)
  have h2 : MvPolynomial.X 1 - MvPolynomial.C a₂ - MvPolynomial.C b₂ * MvPolynomial.X 0 ∈
      chartXIdeal k t₁ d₁ a₁ b₁ := by
    rw [heq]; exact Ideal.subset_span (by simp)
  have hv1 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) k => M.mulVec ![1, 0])
    (RingHom.mem_ker.mp (evalChartXAlg_ker t₁ d₁ a₁ b₁ h1))
  have hv2 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) k => M.mulVec ![1, 0])
    (RingHom.mem_ker.mp (evalChartXAlg_ker t₁ d₁ a₁ b₁ h2))
  have c10 := congr_fun hv1 0
  have c11 := congr_fun hv1 1
  have c20 := congr_fun hv2 0
  have c21 := congr_fun hv2 1
  simp [evalChartXAlg_X0, evalChartXAlg_X1, Algebra.algebraMap_eq_smul_one, compMatX, pow_two,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two] at c10 c11 c20 c21
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination c11
  · linear_combination -c10
  · linear_combination c20
  · linear_combination c21

private lemma part3b_chartY_unique (k : Type) [Field k] (t₁ d₁ a₁ b₁ t₂ d₂ a₂ b₂ : k)
    (heq : chartYIdeal k t₁ d₁ a₁ b₁ = chartYIdeal k t₂ d₂ a₂ b₂) :
    t₁ = t₂ ∧ d₁ = d₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  apply part3b_chartX_unique k t₁ d₁ a₁ b₁ t₂ d₂ a₂ b₂
  have h1 := swapXYAlg_chartXIdeal k t₁ d₁ a₁ b₁
  have h2 := swapXYAlg_chartXIdeal k t₂ d₂ a₂ b₂
  have hm : Ideal.map (swapXYAlg k).toRingHom (chartXIdeal k t₁ d₁ a₁ b₁) =
      Ideal.map (swapXYAlg k).toRingHom (chartXIdeal k t₂ d₂ a₂ b₂) := h1.trans (heq.trans h2.symm)
  have hinv := congr_arg (Ideal.map (swapXYAlg k).symm.toRingHom) hm
  have hid : (swapXYAlg k).symm.toRingHom.comp (swapXYAlg k).toRingHom = RingHom.id _ :=
    RingHom.ext fun p => by simp
  rw [Ideal.map_map, Ideal.map_map, hid, Ideal.map_id, Ideal.map_id] at hinv
  exact hinv

private lemma part3c_hilb2A2Fan :
    hilb2A2Fan.rays.card = 5 ∧ fanUnitLattice hilb2A2Fan = ⊥ ∧
    h2Ray2 + h2Ray3 = (2 : ℤ) • h2Ray4 := by
  refine ⟨by decide, ?_, by decide⟩
  ext m
  simp only [fanUnitLattice, AddMonoidHom.mem_ker, AddSubgroup.mem_bot]
  constructor
  · intro hm
    have h0 := congr_fun hm ⟨h2Ray0, by simp [hilb2A2Fan]⟩
    have h1 := congr_fun hm ⟨h2Ray1, by simp [hilb2A2Fan]⟩
    have h2 := congr_fun hm ⟨h2Ray2, by simp [hilb2A2Fan]⟩
    have h4 := congr_fun hm ⟨h2Ray4, by simp [hilb2A2Fan]⟩
    simp [fanDivMap, pairD, Fin.sum_univ_four, h2Ray0, h2Ray1, h2Ray2, h2Ray4] at h0 h1 h2 h4
    ext i
    fin_cases i <;> simp_all
  · rintro rfl; simp

private lemma part3c_toric_atlas (R : Type) [CommRing R] (h2 : IsUnit (2 : R)) :
    (∀ t d a b : R,
      let p := toToricX R h2 t d a b
      fromToricX R p.1 p.2.1 p.2.2.1 p.2.2.2 = (t, d, a, b)) ∧
    (∀ u v b Δ : R,
      let q := fromToricX R u v b Δ
      toToricX R h2 q.1 q.2.1 q.2.2.1 q.2.2.2 = (u, v, b, Δ)) ∧
    (∀ t' d' a' b' : R,
      let p := toToricY R h2 t' d' a' b'
      fromToricY R p.1 p.2.1 p.2.2.1 p.2.2.2 = (t', d', a', b')) ∧
    (∀ u v b' Δ' : R,
      let q := fromToricY R u v b' Δ'
      toToricY R h2 q.1 q.2.1 q.2.2.1 q.2.2.2 = (u, v, b', Δ')) ∧
    (∀ (t d a : R) (b : Rˣ),
      let p := toToricX R h2 t d a (b : R)
      let q := glueXY R t d a b
      let py := toToricY R h2 q.1 q.2.1 q.2.2.1 (q.2.2.2 : R)
      let mg := monomialGlueXY R p.1 p.2.1 b p.2.2.2
      py = (mg.1, mg.2.1, (mg.2.2.1 : R), mg.2.2.2)) ∧
    (∀ (γ μ : Fin 4 → Rˣ) (u v b Δ : R),
      let p := torusActX R μ u v b Δ
      torusActX R γ p.1 p.2.1 p.2.2.1 p.2.2.2 =
        torusActX R (fun i => γ i * μ i) u v b Δ ∧
      torusActX R (fun _ => 1) u v b Δ = (u, v, b, Δ)) ∧
    (∀ (γ : Fin 4 → Rˣ) (u v : R) (b : Rˣ) (Δ : R),
      let p := torusActX R γ u v (b : R) Δ
      let mg := monomialGlueXY R u v b Δ
      let q := torusActY R γ mg.1 mg.2.1 (mg.2.2.1 : R) mg.2.2.2
      let mg' := monomialGlueXY R p.1 p.2.1 (γ 2 * b) p.2.2.2
      q = (mg'.1, mg'.2.1, (mg'.2.2.1 : R), mg'.2.2.2)) ∧
    (∀ u v b Δ : Rˣ,
      ∃! γ : Fin 4 → Rˣ, torusActX R γ 1 1 1 1 = ((u : R), (v : R), (b : R), (Δ : R))) := by
  set i2 : R := ((h2.unit⁻¹ : Rˣ) : R)
  have h2i2 : (2 : R) * i2 = 1 := by
    change (h2.unit : R) * ((h2.unit⁻¹ : Rˣ) : R) = 1
    exact Units.mul_inv h2.unit
  have hi22 : i2 * (2 : R) = 1 := by rw [mul_comm]; exact h2i2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t d a b
    dsimp only [toToricX, fromToricX]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
    · linear_combination t * h2i2
    · ring
    · ring
  · intro u v b Δ
    dsimp only [toToricX, fromToricX]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))
    · linear_combination u * hi22
    · linear_combination b * u * hi22
    · linear_combination (i2 * (2 * u) + u) * u * hi22
  · intro t' d' a' b'
    dsimp only [toToricY, fromToricY]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
    · linear_combination t' * h2i2
    · ring
    · ring
  · intro u v b' Δ'
    dsimp only [toToricY, fromToricY]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))
    · linear_combination b' * v * hi22
    · linear_combination v * hi22
    · linear_combination (i2 * (2 * v) + v) * v * hi22
  · intro t d a b
    dsimp only [toToricX, toToricY, glueXY, monomialGlueXY]
    have hbb' : (b : R) * ((b⁻¹ : Rˣ) : R) = 1 := Units.mul_inv b
    have hb'b : ((b⁻¹ : Rˣ) : R) * (b : R) = 1 := Units.inv_mul b
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))
    · linear_combination a * ((b⁻¹ : Rˣ) : R) * hi22 + i2 * t * hb'b
    · linear_combination a * hi22
    · linear_combination (2 * i2 + 1) * (a ^ 2 + a * (b : R) * t) * hi22
  · intro γ μ u v b Δ
    dsimp only [torusActX]
    constructor
    · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [mul_assoc]
    · simp
  · intro γ u v b Δ
    dsimp only [torusActX, torusActY, monomialGlueXY]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · simp [mul_inv_rev, mul_comm]
    · simp only [Units.val_mul]
      ring
  · intro u v b Δ
    refine ⟨![u, v, b, Δ], by simp [torusActX], fun γ hγ => ?_⟩
    simp only [torusActX, mul_one, Prod.mk.injEq] at hγ
    ext i
    fin_cases i
    · exact hγ.1
    · exact hγ.2.1
    · exact hγ.2.2.1
    · exact hγ.2.2.2

private lemma part3d_char2 (R : Type) [CommRing R] (h2 : (2 : R) = 0) (t d a : R) (b : Rˣ) :
    let q := glueXY R t d a b
    let t' := q.1
    let d' := q.2.1
    let a' := q.2.2.1
    let b' : R := q.2.2.2
    t' = (b : R) * t ∧
    a' = a * ((b⁻¹ : Rˣ) : R) ∧
    d' = a ^ 2 + a * (b : R) * t + (b : R) ^ 2 * d ∧
    (let Tx := t; let Ty := (b : R) * t; let Dx := d; let Dy := d'; let Mxy := a * t
     Tx = b' * t' ∧ Ty = t' ∧
     Dx = a' ^ 2 + a' * b' * t' + b' ^ 2 * d' ∧ Mxy = a' * t' ∧
     Mxy ^ 2 + Mxy * Tx * Ty + Tx ^ 2 * Dy + Ty ^ 2 * Dx = 0) := by
  have hneg : ∀ x : R, -x = x := fun x => by
    have : x + x = 0 := by linear_combination x * h2
    exact neg_eq_iff_add_eq_zero.mpr this
  have hbb' : (b : R) * ((b⁻¹ : Rˣ) : R) = 1 := Units.mul_inv b
  have hb'b : ((b⁻¹ : Rˣ) : R) * (b : R) = 1 := Units.inv_mul b
  dsimp only [glueXY]
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination a * h2
  · rw [hneg a]
  · linear_combination -t * hb'b - a * ((b⁻¹ : Rˣ) : R) * h2
  · linear_combination -a * h2
  · rw [hneg a]
    linear_combination
      -(((b⁻¹ : Rˣ) : R) * (b : R) + 1) * d * hb'b -
      (2 * a ^ 2 * ((b⁻¹ : Rˣ) : R) ^ 2 + a * ((b⁻¹ : Rˣ) : R) ^ 2 * (b : R) * t) * h2
  · rw [hneg a]
    linear_combination -a * t * hb'b - a ^ 2 * ((b⁻¹ : Rˣ) : R) * h2
  · linear_combination (a ^ 2 * t ^ 2 + a * (b : R) * t ^ 3 + (b : R) ^ 2 * t ^ 2 * d) * h2

private lemma part3b_field_cover (k : Type) [Field k] (I : Ideal (MvPolynomial (Fin 2) k))
    (hdim : Module.finrank k (MvPolynomial (Fin 2) k ⧸ I) = 2) :
    (∃ t d a b : k, I = chartXIdeal k t d a b) ∨
    (∃ t' d' a' b' : k, I = chartYIdeal k t' d' a' b') := by
  set Q := MvPolynomial (Fin 2) k ⧸ I
  have hdimQ : Module.finrank k Q = 2 := hdim
  let π : MvPolynomial (Fin 2) k →ₐ[k] Q := Ideal.Quotient.mkₐ k I
  have : Module.Finite k Q := Module.finite_of_finrank_pos (by omega)
  have h1ne : (1 : Q) ≠ 0 := by
    intro h0
    have : Subsingleton Q := subsingleton_of_zero_eq_one h0.symm
    have : Module.finrank k Q = 0 := Module.finrank_zero_of_subsingleton
    omega
  have hC : ∀ r : k, π (MvPolynomial.C r) = r • (1 : Q) := fun r => by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  by_cases hx : ∃ c : k, π (MvPolynomial.X 0) = c • (1 : Q)
  · by_cases hy : ∃ c : k, π (MvPolynomial.X 1) = c • (1 : Q)
    · exfalso
      rcases hx with ⟨cx, hcx⟩
      rcases hy with ⟨cy, hcy⟩
      have hspan : ∀ p : MvPolynomial (Fin 2) k, ∃ r : k, π p = r • (1 : Q) := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C r => exact ⟨r, by rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]⟩
        | add p₁ p₂ h₁ h₂ =>
          rcases h₁ with ⟨r₁, hr₁⟩; rcases h₂ with ⟨r₂, hr₂⟩
          exact ⟨r₁ + r₂, by rw [map_add, hr₁, hr₂, add_smul]⟩
        | mul_X p₁ i h₁ =>
          rcases h₁ with ⟨r₁, hr₁⟩
          fin_cases i
          · exact ⟨r₁ * cx, by change π (p₁ * MvPolynomial.X 0) = _; rw [map_mul, hr₁, hcx, smul_mul_smul_comm, mul_one]⟩
          · exact ⟨r₁ * cy, by change π (p₁ * MvPolynomial.X 1) = _; rw [map_mul, hr₁, hcy, smul_mul_smul_comm, mul_one]⟩
      have hle : Module.finrank k Q ≤ 1 := by
        have htop : (⊤ : Submodule k Q) ≤ Submodule.span k {(1 : Q)} := by
          intro q _
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
          obtain ⟨r, hr⟩ := hspan p
          rw [show Ideal.Quotient.mk I p = π p from rfl, hr]
          exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
        calc Module.finrank k Q = Module.finrank k (⊤ : Submodule k Q) := (finrank_top k Q).symm
          _ ≤ Module.finrank k (Submodule.span k {(1 : Q)}) := Submodule.finrank_mono htop
          _ ≤ 1 := by
            have := finrank_span_le_card (R := k) ({(1 : Q)} : Set Q)
            simpa using this
      omega
    · right
      have hli : LinearIndependent k ![(1 : Q), π (MvPolynomial.X 1)] := by
        rw [linearIndependent_fin2]
        refine ⟨fun h0 => hy ⟨0, by change π (MvPolynomial.X 1) = 0 at h0; simp [h0]⟩, fun a ha => ?_⟩
        change a • π (MvPolynomial.X 1) = (1 : Q) at ha
        have ha0 : a ≠ 0 := fun h0 => h1ne (by simpa [h0] using ha.symm)
        exact hy ⟨a⁻¹, by rw [← ha, inv_smul_smul₀ ha0]⟩
      have hsp : Submodule.span k (Set.range ![(1 : Q), π (MvPolynomial.X 1)]) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
      let b : Module.Basis (Fin 2) k Q := Module.Basis.mk hli hsp.ge
      have hb0 : b 0 = (1 : Q) := by simp [b]
      have hb1 : b 1 = π (MvPolynomial.X 1) := by simp [b]
      let t' : k := b.repr (π (MvPolynomial.X 1) ^ 2) 1
      let d' : k := -(b.repr (π (MvPolynomial.X 1) ^ 2) 0)
      let a' : k := b.repr (π (MvPolynomial.X 0)) 0
      let b' : k := b.repr (π (MvPolynomial.X 0)) 1
      have hle : chartYIdeal k t' d' a' b' ≤ I := by
        rw [chartYIdeal, Ideal.span_le]
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rw [SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem]
        change π p = 0
        rcases hp with rfl | rfl
        · have hrep := b.sum_repr (π (MvPolynomial.X 1) ^ 2)
          simp only [Fin.sum_univ_two, hb0, hb1] at hrep
          rw [show (b.repr (π (MvPolynomial.X 1) ^ 2)) 0 = -d' from (neg_neg _).symm,
            show (b.repr (π (MvPolynomial.X 1) ^ 2)) 1 = t' from rfl] at hrep
          rw [map_add, map_sub, map_pow, map_mul, hC t', hC d', smul_mul_assoc, one_mul,
            ← hrep, neg_smul]
          abel
        · have hrep := b.sum_repr (π (MvPolynomial.X 0))
          simp only [Fin.sum_univ_two, hb0, hb1] at hrep
          rw [show (b.repr (π (MvPolynomial.X 0))) 0 = a' from rfl,
            show (b.repr (π (MvPolynomial.X 0))) 1 = b' from rfl] at hrep
          rw [map_sub, map_sub, map_mul, hC a', hC b', smul_mul_assoc, one_mul, ← hrep]
          abel
      obtain ⟨by_, _, _⟩ := chartY_basis k t' d' a' b'
      have hdimY : Module.finrank k (MvPolynomial (Fin 2) k ⧸ chartYIdeal k t' d' a' b') = 2 := by
        rw [Module.finrank_eq_card_basis by_, Fintype.card_fin]
      have : Module.Finite k (MvPolynomial (Fin 2) k ⧸ chartYIdeal k t' d' a' b') :=
        Module.Finite.of_basis by_
      let fQ : (MvPolynomial (Fin 2) k ⧸ chartYIdeal k t' d' a' b') →ₐ[k] Q :=
        Ideal.Quotient.liftₐ (chartYIdeal k t' d' a' b') π (fun p hp =>
          Ideal.Quotient.eq_zero_iff_mem.mpr (hle hp))
      have hsurj : Function.Surjective fQ.toLinearMap := fun q => by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact ⟨Ideal.Quotient.mk _ p, rfl⟩
      have hinj : Function.Injective fQ.toLinearMap :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdimY.trans hdim.symm)).mpr hsurj
      refine ⟨t', d', a', b', le_antisymm ?_ hle⟩
      intro p hp
      have h0 : fQ.toLinearMap (Ideal.Quotient.mk _ p) = 0 := by
        change π p = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
      have h1 : Ideal.Quotient.mk (chartYIdeal k t' d' a' b') p = 0 :=
        hinj (h0.trans (map_zero fQ.toLinearMap).symm)
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  · left
    have hli : LinearIndependent k ![(1 : Q), π (MvPolynomial.X 0)] := by
      rw [linearIndependent_fin2]
      refine ⟨fun h0 => hx ⟨0, by change π (MvPolynomial.X 0) = 0 at h0; simp [h0]⟩, fun a ha => ?_⟩
      change a • π (MvPolynomial.X 0) = (1 : Q) at ha
      have ha0 : a ≠ 0 := fun h0 => h1ne (by simpa [h0] using ha.symm)
      exact hx ⟨a⁻¹, by rw [← ha, inv_smul_smul₀ ha0]⟩
    have hsp : Submodule.span k (Set.range ![(1 : Q), π (MvPolynomial.X 0)]) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
    let b : Module.Basis (Fin 2) k Q := Module.Basis.mk hli hsp.ge
    have hb0 : b 0 = (1 : Q) := by simp [b]
    have hb1 : b 1 = π (MvPolynomial.X 0) := by simp [b]
    let t : k := b.repr (π (MvPolynomial.X 0) ^ 2) 1
    let d : k := -(b.repr (π (MvPolynomial.X 0) ^ 2) 0)
    let a : k := b.repr (π (MvPolynomial.X 1)) 0
    let b0 : k := b.repr (π (MvPolynomial.X 1)) 1
    have hle : chartXIdeal k t d a b0 ≤ I := by
      rw [chartXIdeal, Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rw [SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem]
      change π p = 0
      rcases hp with rfl | rfl
      · have hrep := b.sum_repr (π (MvPolynomial.X 0) ^ 2)
        simp only [Fin.sum_univ_two, hb0, hb1] at hrep
        rw [show (b.repr (π (MvPolynomial.X 0) ^ 2)) 0 = -d from (neg_neg _).symm,
          show (b.repr (π (MvPolynomial.X 0) ^ 2)) 1 = t from rfl] at hrep
        rw [map_add, map_sub, map_pow, map_mul, hC t, hC d, smul_mul_assoc, one_mul,
          ← hrep, neg_smul]
        abel
      · have hrep := b.sum_repr (π (MvPolynomial.X 1))
        simp only [Fin.sum_univ_two, hb0, hb1] at hrep
        rw [show (b.repr (π (MvPolynomial.X 1))) 0 = a from rfl,
          show (b.repr (π (MvPolynomial.X 1))) 1 = b0 from rfl] at hrep
        rw [map_sub, map_sub, map_mul, hC a, hC b0, smul_mul_assoc, one_mul, ← hrep]
        abel
    obtain ⟨bx, _, _⟩ := chartX_basis k t d a b0
    have hdimX : Module.finrank k (MvPolynomial (Fin 2) k ⧸ chartXIdeal k t d a b0) = 2 := by
      rw [Module.finrank_eq_card_basis bx, Fintype.card_fin]
    have : Module.Finite k (MvPolynomial (Fin 2) k ⧸ chartXIdeal k t d a b0) :=
      Module.Finite.of_basis bx
    let fQ : (MvPolynomial (Fin 2) k ⧸ chartXIdeal k t d a b0) →ₐ[k] Q :=
      Ideal.Quotient.liftₐ (chartXIdeal k t d a b0) π (fun p hp =>
        Ideal.Quotient.eq_zero_iff_mem.mpr (hle hp))
    have hsurj : Function.Surjective fQ.toLinearMap := fun q => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨Ideal.Quotient.mk _ p, rfl⟩
    have hinj : Function.Injective fQ.toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdimX.trans hdim.symm)).mpr hsurj
    refine ⟨t, d, a, b0, le_antisymm ?_ hle⟩
    intro p hp
    have h0 : fQ.toLinearMap (Ideal.Quotient.mk _ p) = 0 := by
      change π p = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
    have h1 : Ideal.Quotient.mk (chartXIdeal k t d a b0) p = 0 :=
      hinj (h0.trans (map_zero fQ.toLinearMap).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1

private lemma main_proof : type_of% @OMA.S_mo_321635.main :=
  ⟨part1_fan_classification,
   part2_classification,
   fun R _ => ⟨chartX_basis R, chartY_basis R, glueXY_ideal_eq_and_inv R⟩,
   part3b_field_cover,
   fun k _ t₁ d₁ a₁ b₁ t₂ d₂ a₂ b₂ =>
     ⟨part3b_chartX_unique k t₁ d₁ a₁ b₁ t₂ d₂ a₂ b₂,
      part3b_chartY_unique k t₁ d₁ a₁ b₁ t₂ d₂ a₂ b₂⟩,
   part3c_hilb2A2Fan,
   part3c_toric_atlas,
   part3d_char2⟩

end

end OMA.P_mo_321635

theorem OMA.solution : type_of% @OMA.S_mo_321635.main :=
  OMA.P_mo_321635.main_proof






