import Mathlib

/-!
# Beilinson, Notes on absolute Hodge cohomology: why Lemma 1.9 gives Lemma 1.7

Source: https://mathoverflow.net/questions/497354
Credit: @chenyangsu

The question. For complexes `F` (bounded below) and `G` (bounded) of mixed Hodge structures, Beilinson
puts `RHom(G, F) := colim_S Hom(G, F')`, where `S` is the (filtered) category of quasi-isomorphisms
`F ⟶ F'`. For each `F'` there are complexes `Γ̃⁰ = Γ̃⁰_H Hom(G, F')` and `Γ̃¹ = Γ̃¹_H Hom(G, F')`
(functorial in `F'`) and a morphism `φ = φ₁ - φ₂ : Γ̃⁰ ⟶ Γ̃¹` with
`Hom(G, F') = Ker φ`, `Γ¹_H = Coker φ` and `Γ̃_H = Cone(φ)[-1]`, giving the triangle
`Hom(G, F') ⟶ Γ̃_H Hom(G, F') ⟶ Γ¹_H Hom(G, F')[-1] ⟶ +1`.
Lemma 1.9 says: for every degree `j` and every `x ∈ Γ̃¹ Hom(G, F)^j` there is a quasi-isomorphism
`α : F ⟶ F'` with `α(x) ∈ φ(Γ̃⁰ Hom(G, F')^j)`. The asker wants to know why this implies
`RHom(G, F) = Γ̃_H RHom(G, F)`, that is, why the first arrow of the triangle becomes a
quasi-isomorphism after passing to the colimit over `S`.

Formalization. Only homological algebra is used in this step, so we state it for an arbitrary
filtered index category `I` (playing the role of `S`), arbitrary functors
`A B : I ⥤ CochainComplex (ModuleCat R) ℤ` (playing `Γ̃⁰ Hom(G, -)` and `Γ̃¹ Hom(G, -)`) and an arbitrary
natural transformation `φ : A ⟶ B` (playing `φ₁ - φ₂`). The mixed Hodge case is the instance
`R = ℤ` (or `ℚ`), `I = S`.
* `Hom(G, F')` is `kernel φ`, the kernel in the abelian category `I ⥤ CochainComplex (ModuleCat R) ℤ`
  (so its value at `i` is the termwise kernel of `φ.app i`).
* `Γ̃_H Hom(G, F') = Cone(φ)[-1]` is Mathlib's `CochainComplex.mappingCocone (φ.app i)`, which is by
  definition `(mappingCone (φ.app i))⟦-1⟧`. `tildeGamma φ` makes it a functor of `i`: a transition
  map acts by `A.map f` on the first component and `B.map f` on the second.
* `toTildeGamma φ` is the first arrow of the triangle, `a ↦ (a, 0)`, built with
  `mappingCocone.lift` from the inclusion `kernel.ι φ` and the zero cochain.
* The hypothesis on `φ` is the conclusion of Lemma 1.9, applied at every object `i` of `I`: every element
  `x` of `B_i` in any degree `n` is sent by some transition map `B.map f` into the image of
  `φ_j` in degree `n`.
* The conclusion: for every `n`, the canonical map
  `colim_i Hⁿ(Ker φ_i) ⟶ colim_i Hⁿ(Cone(φ_i)[-1])` is an isomorphism. Here `Hⁿ` is Mathlib's
  `homologyFunctor` and the colimit is Mathlib's `colimit` in `ModuleCat R`. Since
  `Hⁿ RHom(G, F) = Hom_D(G, F[n]) = colim_S Hⁿ Hom(G, F')` (calculus of fractions, as in the question)
  and filtered colimits of modules are exact, this is the statement `RHom(G, F) ≅ colim_S Γ̃_H Hom(G, F')`,
  i.e. `RHom(G, F) = Γ̃_H RHom(G, F)`.
-/

namespace OMA.S_mo_497354

open CategoryTheory Limits HomologicalComplex CochainComplex HomComplex

universe u

variable {R : Type u} [Ring R] {I : Type u} [SmallCategory I]
  {A B : I ⥤ CochainComplex (ModuleCat.{u} R) ℤ}

/-- The map `Cone(φ_i)[-1] ⟶ Cone(φ_j)[-1]` induced by `f : i ⟶ j`: it is `A.map f` on the
first component and `B.map f` on the second. -/
noncomputable def tildeGammaMap (φ : A ⟶ B) {i j : I} (f : i ⟶ j) :
    mappingCocone (φ.app i) ⟶ mappingCocone (φ.app j) :=
  mappingCocone.lift (φ.app j) (mappingCocone.fst (φ.app i) ≫ A.map f)
    ((mappingCocone.snd (φ.app i)).comp (Cochain.ofHom (B.map f)) (add_zero _)) (by
      have key : δ (-1) 0 (mappingCocone.snd (φ.app i)) +
          Cochain.ofHom (mappingCocone.fst (φ.app i) ≫ φ.app i) = 0 := by
        have h1 : mappingCocone.liftCochain (φ.app i)
            (Cochain.ofHom (mappingCocone.fst (φ.app i))) (mappingCocone.snd (φ.app i))
            (neg_add_cancel 1) = Cochain.ofHom (𝟙 _) := by
          refine Cochain.ext _ _ (fun p q hpq => ?_)
          obtain rfl : p = q := by lia
          rw [Cochain.ofHom_v, ← Category.comp_id ((mappingCocone.liftCochain _ _ _ _).v p p _),
            ← mappingCocone.id_X (φ.app i) p (p + -1) rfl]
          simp only [Preadditive.comp_add, mappingCocone.liftCochain_v_fst_f_assoc,
            mappingCocone.liftCochain_v_snd_v_assoc, Cochain.ofHom_v, HomologicalComplex.id_f]
          exact mappingCocone.id_X _ p (p + -1) rfl
        have h2 := mappingCocone.δ_liftCochain (φ.app i)
          (Cochain.ofHom (mappingCocone.fst (φ.app i))) (mappingCocone.snd (φ.app i))
          (neg_add_cancel 1) 1 (zero_add 1)
        rw [h1, δ_ofHom, δ_ofHom, Cochain.zero_comp, zero_sub, eq_comm, neg_eq_zero] at h2
        refine Cochain.ext _ _ (fun p q hpq => ?_)
        obtain rfl : p = q := by lia
        have h3 := congrArg (fun z => z.v p (p + 1) rfl ≫
          (mappingCocone.snd (φ.app i)).v (p + 1) p (by lia)) h2
        simpa [Cochain.comp_v _ _ (add_zero 1) p p (p + 1) (add_zero p) rfl] using h3
      rw [δ_comp_ofHom, eq_neg_of_add_eq_zero_left key]
      refine Cochain.ext _ _ (fun p q hpq => ?_)
      obtain rfl : p = q := by lia
      simp [φ.naturality f])

/-- Beilinson's `Γ̃_H Hom(G, -) = Cone(φ₁ - φ₂)[-1]`, as a functor on the index category. -/
noncomputable def tildeGamma (φ : A ⟶ B) : I ⥤ CochainComplex (ModuleCat.{u} R) ℤ where
  obj i := mappingCocone (φ.app i)
  map f := tildeGammaMap φ f
  map_id i := by
    refine HomologicalComplex.hom_ext _ _ (fun p => ?_)
    rw [HomologicalComplex.id_f, ← Category.comp_id ((tildeGammaMap φ (𝟙 i)).f p),
      ← mappingCocone.id_X (φ.app i) p (p + -1) rfl]
    simp [tildeGammaMap, Preadditive.comp_add]
  map_comp f g := by
    refine HomologicalComplex.hom_ext _ _ (fun p => ?_)
    rw [← Category.comp_id ((tildeGammaMap φ (f ≫ g)).f p),
      ← Category.comp_id ((tildeGammaMap φ f ≫ tildeGammaMap φ g).f p),
      ← mappingCocone.id_X _ p (p + -1) rfl]
    simp [tildeGammaMap, Preadditive.comp_add, Cochain.comp_v _ _ (add_zero (-1)) p (p + -1) (p + -1) rfl (add_zero _)]

/-- The first arrow `Hom(G, F') = Ker φ ⟶ Cone(φ)[-1]` of the triangle, `a ↦ (a, 0)`. -/
noncomputable def toTildeGamma (φ : A ⟶ B) : kernel φ ⟶ tildeGamma φ where
  app i := mappingCocone.lift (φ.app i) ((kernel.ι φ).app i) 0 (by
    rw [δ_zero, zero_add, ← NatTrans.comp_app, kernel.condition, NatTrans.app_zero,
      Cochain.ofHom_zero])
  naturality i j f := by
    dsimp only [tildeGamma]
    refine HomologicalComplex.hom_ext _ _ (fun p => ?_)
    conv_lhs => rw [← Category.comp_id (HomologicalComplex.Hom.f _ p)]
    conv_rhs => rw [← Category.comp_id (HomologicalComplex.Hom.f _ p)]
    rw [← mappingCocone.id_X (φ.app j) p (p + -1) rfl]
    have hn := congrArg (fun g => HomologicalComplex.Hom.f g p) ((kernel.ι φ).naturality f)
    simp only [HomologicalComplex.comp_f] at hn
    simp only [tildeGammaMap, HomologicalComplex.comp_f, Category.assoc, Preadditive.comp_add,
      mappingCocone.lift_f_fst_f_assoc, mappingCocone.lift_f_snd_v_assoc,
      Cochain.comp_v _ _ (add_zero (-1)) p (p + -1) (p + -1) rfl (add_zero _),
      Cochain.zero_v, Limits.comp_zero, Limits.zero_comp, add_zero, Cochain.ofHom_v]
    rw [reassoc_of% hn]

/-- If every element of `Γ̃¹` is pushed into the image of `φ` by some transition map (Lemma 1.9),
then `Ker φ ⟶ Cone(φ)[-1]` induces isomorphisms on the filtered colimits of all cohomology groups. -/
theorem main : ∀ [IsFiltered I] (φ : A ⟶ B),
    (∀ (i : I) (n : ℤ) (x : (B.obj i).X n), ∃ (j : I) (f : i ⟶ j) (y : (A.obj j).X n),
      (φ.app j).f n y = (B.map f).f n x) →
    ∀ n : ℤ, IsIso (colimMap (Functor.whiskerRight (toTildeGamma φ)
      (homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) n))) := by
  sorry

end OMA.S_mo_497354
