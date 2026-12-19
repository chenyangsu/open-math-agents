import OMAStatements.S_mo_497354

-- Problem: Notes on absolute Hodge cohomology Lemma 1.7 (Beilinson), MathOverflow 497354
-- Credit: @chenyangsu
--
-- Proof outline. For a filtered colimit of modules, `colimMap α` is bijective as soon as every element of
-- the target is hit after some transition map, and every element killed by `α` dies after some transition
-- map (`isIso_colimMap_of`). We check both for `Hⁿ(Ker φ_i) ⟶ Hⁿ(Cone(φ_i)[-1])`, where an element of
-- `Cone(φ_i)[-1]` in degree `p` is a pair `(a, b)` with `a` in `A_i^p` and `b` in `B_i^(p-1)`, and
-- `d (a, b) = (d a, -φ a - d b)` (`fst_d`, `snd_d`).
-- * Onto: a cocycle `(a, b)` has `φ a = -d b`. Choose `f : i ⟶ j` with `B(f) b = φ(a')`. Then
--   `(A(f) a + d a', 0)` is a cocycle in the image of `Ker φ_j` and differs from the image of `(a, b)`
--   by the coboundary `d (a', 0)`.
-- * One to one: if `(a, 0) = d (a', b')` with `a` in `Ker φ_i`, choose `f : i ⟶ j` with
--   `B(f) b' = φ(a'')`. Then `A(f) a' + d a''` lies in `Ker φ_j` and its differential is `A(f) a`.

namespace OMA.P_mo_497354

open CategoryTheory Limits HomologicalComplex CochainComplex HomComplex

universe u
variable {R : Type u} [Ring R]

section cocone
variable {K L : CochainComplex (ModuleCat.{u} R) ℤ} (ψ : K ⟶ L)

lemma delta_snd : δ (-1) 0 (mappingCocone.snd ψ) + Cochain.ofHom (mappingCocone.fst ψ ≫ ψ) = 0 := by
  have h1 : mappingCocone.liftCochain ψ
      (Cochain.ofHom (mappingCocone.fst ψ)) (mappingCocone.snd ψ)
      (neg_add_cancel 1) = Cochain.ofHom (𝟙 _) := by
    refine Cochain.ext _ _ (fun p q hpq => ?_)
    obtain rfl : p = q := by lia
    rw [Cochain.ofHom_v, ← Category.comp_id ((mappingCocone.liftCochain _ _ _ _).v p p _),
      ← mappingCocone.id_X ψ p (p + -1) rfl]
    simp only [Preadditive.comp_add, mappingCocone.liftCochain_v_fst_f_assoc,
      mappingCocone.liftCochain_v_snd_v_assoc, Cochain.ofHom_v, HomologicalComplex.id_f]
    exact mappingCocone.id_X _ p (p + -1) rfl
  have h2 := mappingCocone.δ_liftCochain ψ
    (Cochain.ofHom (mappingCocone.fst ψ)) (mappingCocone.snd ψ)
    (neg_add_cancel 1) 1 (zero_add 1)
  rw [h1, δ_ofHom, δ_ofHom, Cochain.zero_comp, zero_sub, eq_comm, neg_eq_zero] at h2
  refine Cochain.ext _ _ (fun p q hpq => ?_)
  obtain rfl : p = q := by lia
  have h3 := congrArg (fun z => z.v p (p + 1) rfl ≫
    (mappingCocone.snd ψ).v (p + 1) p (by lia)) h2
  simpa [Cochain.comp_v _ _ (add_zero 1) p p (p + 1) (add_zero p) rfl] using h3

lemma snd_d (p q r : ℤ) (hpq : p + 1 = q) (hqp : q + -1 = p) (hpr : p + -1 = r)
    (z : (mappingCocone ψ).X p) :
    (mappingCocone.snd ψ).v q p hqp ((mappingCocone ψ).d p q z) =
      -(ψ.f p ((mappingCocone.fst ψ).f p z)) - L.d r p ((mappingCocone.snd ψ).v p r hpr z) := by
  have h := congrArg (fun c => c.v p p (add_zero p)) (delta_snd ψ)
  simp only [Cochain.add_v, Cochain.zero_v, Cochain.ofHom_v] at h
  rw [δ_v (-1) 0 (neg_add_cancel 1) _ p p (add_zero p) r q (by lia) hpq] at h
  have h' := ConcreteCategory.congr_hom h z
  simp only [Int.negOnePow_zero, one_smul, ModuleCat.hom_add, LinearMap.add_apply,
    HomologicalComplex.comp_f, ConcreteCategory.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at h'
  rw [← sub_eq_zero, ← h']
  abel

lemma fst_d (p q : ℤ) (z : (mappingCocone ψ).X p) :
    (mappingCocone.fst ψ).f q ((mappingCocone ψ).d p q z) = K.d p q ((mappingCocone.fst ψ).f p z) := by
  have := ConcreteCategory.congr_hom ((mappingCocone.fst ψ).comm p q) z
  simp only [ConcreteCategory.comp_apply] at this
  exact this.symm

lemma cocone_ext (p r : ℤ) (hpr : p + -1 = r) (z z' : (mappingCocone ψ).X p)
    (h1 : (mappingCocone.fst ψ).f p z = (mappingCocone.fst ψ).f p z')
    (h2 : (mappingCocone.snd ψ).v p r hpr z = (mappingCocone.snd ψ).v p r hpr z') : z = z' := by
  have := ConcreteCategory.congr_hom (mappingCocone.id_X ψ p r hpr) z
  have h' := ConcreteCategory.congr_hom (mappingCocone.id_X ψ p r hpr) z'
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_add,
    LinearMap.add_apply, ModuleCat.id_apply] at this h'
  rw [← this, ← h', h1, h2]

lemma cocone_mk (p r : ℤ) (hpr : p + -1 = r) (a : K.X p) (b : L.X r) :
    ∃ z : (mappingCocone ψ).X p, (mappingCocone.fst ψ).f p z = a ∧
      (mappingCocone.snd ψ).v p r hpr z = b := by
  refine ⟨(mappingCocone.inl ψ).v p p (add_zero p) a + (mappingCocone.inr ψ).1.v r p (by lia) b, ?_, ?_⟩
  · rw [map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
    simp
  · rw [map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
    simp

end cocone

section homology
variable (K : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ)

lemma pi_surj : Function.Surjective (K.homologyπ n) := by
  rw [← ModuleCat.epi_iff_surjective]; infer_instance

lemma iCycles_inj : Function.Injective (K.iCycles n) := by
  rw [← ModuleCat.mono_iff_injective]; infer_instance

lemma exists_cycle (j : ℤ) (hj : n + 1 = j) (x : K.X n) (hx : K.d n j x = 0) :
    ∃ c : K.cycles n, K.iCycles n c = x := by
  obtain rfl : j = (ComplexShape.up ℤ).next n := by simp [CochainComplex.next]; lia
  let S := K.sc n
  refine ⟨S.moduleCatCyclesIso.inv ⟨x, hx⟩, ?_⟩
  exact ShortComplex.moduleCatCyclesIso_inv_iCycles_apply S ⟨x, hx⟩

lemma pi_eq_zero_iff (c : K.cycles n) :
    K.homologyπ n c = 0 ↔ ∃ (m : ℤ) (_ : m + 1 = n) (y : K.X m), K.d m n y = K.iCycles n c := by
  have h1 := ShortComplex.π_moduleCatCyclesIso_hom_apply (K.sc n) c
  have h2 := ShortComplex.moduleCatCyclesIso_hom_i_apply (K.sc n) c
  generalize (K.sc n).moduleCatCyclesIso.hom c = x at h1 h2
  obtain ⟨x, hx⟩ := x
  change x = K.iCycles n c at h2
  change _ = Submodule.Quotient.mk (p := LinearMap.range (K.sc n).moduleCatToCycles) ⟨x, hx⟩ at h1
  have e0 : K.homologyπ n c = 0 ↔ (K.sc n).moduleCatHomologyIso.hom ((K.sc n).homologyπ c) = 0 := by
    constructor
    · intro h; erw [h, map_zero]
    · intro h
      have := congrArg (K.sc n).moduleCatHomologyIso.inv h
      rwa [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply, map_zero] at this
  rw [e0, h1]
  change (Submodule.Quotient.mk (p := LinearMap.range (K.sc n).moduleCatToCycles) ⟨x, hx⟩) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(ComplexShape.up ℤ).prev n, by simp [CochainComplex.prev], y, ?_⟩
    have := congrArg Subtype.val hy
    exact this.trans h2
  · rintro ⟨m, hm, y, hy⟩
    obtain rfl : m = (ComplexShape.up ℤ).prev n := by simp [CochainComplex.prev]; lia
    exact ⟨y, Subtype.ext (hy.trans h2.symm)⟩

end homology

section colim
variable {I : Type u} [SmallCategory I] [IsFiltered I]

lemma isIso_colimMap_of {P Q : I ⥤ ModuleCat.{u} R} (α : P ⟶ Q)
    (hs : ∀ (i : I) (q : Q.obj i), ∃ (j : I) (f : i ⟶ j) (p : P.obj j), α.app j p = Q.map f q)
    (hi : ∀ (i : I) (p : P.obj i), α.app i p = 0 → ∃ (j : I) (f : i ⟶ j), P.map f p = 0) :
    IsIso (colimMap α) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨i, p, rfl⟩ := Concrete.colimit_exists_rep P x
    rw [← ConcreteCategory.comp_apply, ι_colimMap, ConcreteCategory.comp_apply] at hx
    obtain ⟨k, g, hg⟩ := Concrete.colimit_rep_eq_zero R Q i (α.app i p) hx
    rw [← ConcreteCategory.comp_apply, ← α.naturality, ConcreteCategory.comp_apply] at hg
    obtain ⟨l, h, hh⟩ := hi k _ hg
    rw [← colimit.w P (g ≫ h), ConcreteCategory.comp_apply, P.map_comp, ConcreteCategory.comp_apply, hh, map_zero]
  · intro y
    obtain ⟨i, q, rfl⟩ := Concrete.colimit_exists_rep Q y
    obtain ⟨j, f, p, hp⟩ := hs i q
    refine ⟨colimit.ι P j p, ?_⟩
    rw [← ConcreteCategory.comp_apply, ι_colimMap, ConcreteCategory.comp_apply, hp,
      ← ConcreteCategory.comp_apply, colimit.w]

end colim

section kernel
variable {I : Type u} [SmallCategory I] {A B : I ⥤ CochainComplex (ModuleCat.{u} R) ℤ} (φ : A ⟶ B)

lemma ker_inj (i : I) (p : ℤ) : Function.Injective (((kernel.ι φ).app i).f p) := by
  rw [← ModuleCat.mono_iff_injective]; infer_instance

lemma ker_exact (i : I) (p : ℤ) (a : (A.obj i).X p) (ha : (φ.app i).f p a = 0) :
    ∃ e, ((kernel.ι φ).app i).f p e = a := by
  have hS := ShortComplex.exact_of_f_is_kernel (ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ))
    (kernelIsKernel φ)
  have hS' := (hS.map ((evaluation I _).obj i)).map (HomologicalComplex.eval _ _ p)
  rw [ShortComplex.moduleCat_exact_iff] at hS'
  exact hS' a ha

end kernel

section misc
variable {K L : CochainComplex (ModuleCat.{u} R) ℤ}

lemma hmap_pi (g : K ⟶ L) (n : ℤ) (c : K.cycles n) :
    homologyMap g n (K.homologyπ n c) = L.homologyπ n (cyclesMap g n c) := by
  rw [← ConcreteCategory.comp_apply, homologyπ_naturality, ConcreteCategory.comp_apply]

lemma i_cmap (g : K ⟶ L) (n : ℤ) (c : K.cycles n) :
    L.iCycles n (cyclesMap g n c) = g.f n (K.iCycles n c) := by
  rw [← ConcreteCategory.comp_apply, cyclesMap_i, ConcreteCategory.comp_apply]

lemma chain_apply (g : K ⟶ L) (p q : ℤ) (x : K.X p) : L.d p q (g.f p x) = g.f q (K.d p q x) := by
  rw [← ConcreteCategory.comp_apply, g.comm, ConcreteCategory.comp_apply]

lemma dd_apply (p q r : ℤ) (x : K.X p) : K.d q r (K.d p q x) = 0 := by
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]; rfl

lemma iCycles_d_apply' (n j : ℤ) (c : K.cycles n) : K.d n j (K.iCycles n c) = 0 := by
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.iCycles_d]; rfl

end misc

section comps
open OMA.S_mo_497354
variable {I : Type u} [SmallCategory I] {A B : I ⥤ CochainComplex (ModuleCat.{u} R) ℤ} (φ : A ⟶ B)

lemma tg_fst {i j : I} (f : i ⟶ j) (p : ℤ) (z : (mappingCocone (φ.app i)).X p) :
    (mappingCocone.fst (φ.app j)).f p ((tildeGammaMap φ f).f p z) =
      (A.map f).f p ((mappingCocone.fst (φ.app i)).f p z) := by
  rw [← ConcreteCategory.comp_apply, tildeGammaMap, mappingCocone.lift_f_fst_f,
    HomologicalComplex.comp_f, ConcreteCategory.comp_apply]

lemma tg_snd {i j : I} (f : i ⟶ j) (p r : ℤ) (hpr : p + -1 = r)
    (z : (mappingCocone (φ.app i)).X p) :
    (mappingCocone.snd (φ.app j)).v p r hpr ((tildeGammaMap φ f).f p z) =
      (B.map f).f r ((mappingCocone.snd (φ.app i)).v p r hpr z) := by
  rw [← ConcreteCategory.comp_apply, tildeGammaMap, mappingCocone.lift_f_snd_v]
  simp

lemma hk (i : I) : δ (-1) 0 (0 : Cochain ((kernel φ).obj i) (B.obj i) (-1)) +
    Cochain.ofHom ((kernel.ι φ).app i ≫ φ.app i) = 0 := by
  rw [δ_zero, zero_add, ← NatTrans.comp_app, kernel.condition, NatTrans.app_zero,
    Cochain.ofHom_zero]

lemma kappa_fst (i : I) (p : ℤ) (e : ((kernel φ).obj i).X p) :
    (mappingCocone.fst (φ.app i)).f p
      ((mappingCocone.lift (φ.app i) ((kernel.ι φ).app i) 0 (hk φ i)).f p e) =
      ((kernel.ι φ).app i).f p e :=
  ConcreteCategory.congr_hom (mappingCocone.lift_f_fst_f (φ.app i) ((kernel.ι φ).app i) 0
    (hk φ i) p) e

lemma kappa_snd (i : I) (p r : ℤ) (hpr : p + -1 = r) (e : ((kernel φ).obj i).X p) :
    (mappingCocone.snd (φ.app i)).v p r hpr
      ((mappingCocone.lift (φ.app i) ((kernel.ι φ).app i) 0 (hk φ i)).f p e) = 0 := by
  have h := ConcreteCategory.congr_hom
    (mappingCocone.lift_f_snd_v (φ.app i) ((kernel.ι φ).app i) 0 (hk φ i) p r hpr) e
  rw [Cochain.zero_v] at h
  exact h

lemma ker_nat {i j : I} (f : i ⟶ j) (p : ℤ) (e : ((kernel φ).obj i).X p) :
    ((kernel.ι φ).app j).f p (((kernel φ).map f).f p e) =
      (A.map f).f p (((kernel.ι φ).app i).f p e) := by
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, (kernel.ι φ).naturality f,
    HomologicalComplex.comp_f, ConcreteCategory.comp_apply]

lemma phi_nat {i j : I} (f : i ⟶ j) (p : ℤ) (a : (A.obj i).X p) :
    (φ.app j).f p ((A.map f).f p a) = (B.map f).f p ((φ.app i).f p a) := by
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, φ.naturality f,
    HomologicalComplex.comp_f, ConcreteCategory.comp_apply]

lemma tg_map {i j : I} (f : i ⟶ j) : (tildeGamma φ).map f = tildeGammaMap φ f := rfl

end comps

end OMA.P_mo_497354

open OMA.P_mo_497354 OMA.S_mo_497354 CategoryTheory Limits HomologicalComplex CochainComplex in
theorem OMA.solution : type_of% @OMA.S_mo_497354.main := by
  intro R _ I _ A B _ φ hφ n
  apply isIso_colimMap_of
  · intro i q
    obtain ⟨c, rfl⟩ := pi_surj (mappingCocone (φ.app i)) n q
    have hz : (mappingCocone (φ.app i)).d n (n + 1) ((mappingCocone (φ.app i)).iCycles n c) = 0 :=
      iCycles_d_apply' _ _ c
    obtain ⟨j, f, a', ha'⟩ := hφ i (n + -1)
      ((mappingCocone.snd (φ.app i)).v n (n + -1) rfl ((mappingCocone (φ.app i)).iCycles n c))
    obtain ⟨w, hw1, hw2⟩ := cocone_mk (φ.app j) (n + -1) (n + -1 + -1) rfl a' 0
    have hdw1 := fst_d (φ.app j) (n + -1) n w
    rw [hw1] at hdw1
    have hdw2 := snd_d (φ.app j) (n + -1) n (n + -1 + -1) (by lia) (by lia) rfl w
    rw [hw1, hw2, map_zero, sub_zero] at hdw2
    have hs1 : (mappingCocone.fst (φ.app j)).f n ((tildeGammaMap φ f).f n
        ((mappingCocone (φ.app i)).iCycles n c) + (mappingCocone (φ.app j)).d (n + -1) n w) =
        (A.map f).f n ((mappingCocone.fst (φ.app i)).f n ((mappingCocone (φ.app i)).iCycles n c)) +
          (A.obj j).d (n + -1) n a' := by
      rw [map_add, tg_fst, hdw1]
    have hs2 : (mappingCocone.snd (φ.app j)).v n (n + -1) rfl ((tildeGammaMap φ f).f n
        ((mappingCocone (φ.app i)).iCycles n c) + (mappingCocone (φ.app j)).d (n + -1) n w) = 0 := by
      rw [map_add, tg_snd, hdw2, ← ha', add_neg_cancel]
    have hd0 : (mappingCocone (φ.app j)).d n (n + 1) ((tildeGammaMap φ f).f n
        ((mappingCocone (φ.app i)).iCycles n c) + (mappingCocone (φ.app j)).d (n + -1) n w) = 0 := by
      rw [map_add, dd_apply, add_zero, chain_apply, hz, map_zero]
    have hfa : (A.obj j).d n (n + 1) ((A.map f).f n ((mappingCocone.fst (φ.app i)).f n
        ((mappingCocone (φ.app i)).iCycles n c)) + (A.obj j).d (n + -1) n a') = 0 := by
      rw [← hs1, ← fst_d, hd0, map_zero]
    have hφa : (φ.app j).f n ((A.map f).f n ((mappingCocone.fst (φ.app i)).f n
        ((mappingCocone (φ.app i)).iCycles n c)) + (A.obj j).d (n + -1) n a') = 0 := by
      have h := snd_d (φ.app j) n (n + 1) (n + -1) rfl (by lia) rfl ((tildeGammaMap φ f).f n
        ((mappingCocone (φ.app i)).iCycles n c) + (mappingCocone (φ.app j)).d (n + -1) n w)
      rw [hd0, map_zero, hs1, hs2, map_zero, sub_zero, eq_comm, neg_eq_zero] at h
      exact h
    obtain ⟨e, he⟩ := ker_exact φ j n _ hφa
    have hde : ((kernel φ).obj j).d n (n + 1) e = 0 := by
      apply ker_inj φ j (n + 1)
      rw [map_zero, ← chain_apply, he, hfa]
    obtain ⟨ce, hce⟩ := exists_cycle _ n (n + 1) rfl e hde
    refine ⟨j, f, ((kernel φ).obj j).homologyπ n ce, ?_⟩
    change homologyMap (mappingCocone.lift (φ.app j) ((kernel.ι φ).app j) 0 (hk φ j)) n
      (((kernel φ).obj j).homologyπ n ce) =
      homologyMap (tildeGammaMap φ f) n ((mappingCocone (φ.app i)).homologyπ n c)
    rw [hmap_pi, hmap_pi, ← sub_eq_zero, ← map_sub, pi_eq_zero_iff]
    refine ⟨n + -1, by lia, w, ?_⟩
    rw [map_sub, i_cmap, i_cmap, hce]
    apply cocone_ext (φ.app j) n (n + -1) rfl
    · rw [map_sub, kappa_fst, he, hdw1, tg_fst]
      abel
    · rw [map_sub, kappa_snd, hdw2, tg_snd, ha', zero_sub]
  · intro i p hp
    obtain ⟨ce, rfl⟩ := pi_surj ((kernel φ).obj i) n p
    change homologyMap (mappingCocone.lift (φ.app i) ((kernel.ι φ).app i) 0 (hk φ i)) n
      (((kernel φ).obj i).homologyπ n ce) = 0 at hp
    rw [hmap_pi, pi_eq_zero_iff] at hp
    obtain ⟨m, hm, w, hw⟩ := hp
    rw [i_cmap] at hw
    have hw1 := fst_d (φ.app i) m n w
    rw [hw, kappa_fst] at hw1
    have hw2 := snd_d (φ.app i) m n (m + -1) hm (by lia) rfl w
    rw [hw, kappa_snd, eq_comm, sub_eq_zero] at hw2
    obtain ⟨j, f, a'', ha''⟩ := hφ i (m + -1) ((mappingCocone.snd (φ.app i)).v m (m + -1) rfl w)
    have hφ3 : (φ.app j).f m ((A.map f).f m ((mappingCocone.fst (φ.app i)).f m w) +
        (A.obj j).d (m + -1) m a'') = 0 := by
      rw [map_add, phi_nat, ← chain_apply (φ.app j), ha'', chain_apply (B.map f), ← hw2, map_neg,
        add_neg_cancel]
    obtain ⟨e', he'⟩ := ker_exact φ j m _ hφ3
    refine ⟨j, f, ?_⟩
    change homologyMap ((kernel φ).map f) n (((kernel φ).obj i).homologyπ n ce) = 0
    rw [hmap_pi, pi_eq_zero_iff]
    refine ⟨m, hm, e', ?_⟩
    rw [i_cmap]
    apply ker_inj φ j n
    rw [← chain_apply, he', map_add, dd_apply, add_zero, chain_apply, ← hw1, ker_nat]
