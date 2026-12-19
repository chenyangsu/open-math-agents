import Mathlib

/-!
# Derived tensor product by a perfect complex in the singularity category

Source: https://mathoverflow.net/questions/479363
Credit: @chenyangsu

Let R be a commutative Noetherian ring and let D_sg(R) be the singularity category of R,
defined as the Verdier localization of D^b(mod R) by the thick triangulated subcategory
Perf(R) of perfect complexes. MathOverflow 479363 asks whether, for any perfect complex G
and any exact (distinguished) triangle X -> Y -> Z -> X[1] in D_sg(R), there is an induced
exact (distinguished) triangle X ⊗^L_R G -> Y ⊗^L_R G -> Z ⊗^L_R G -> (X ⊗^L_R G)[1]
in D_sg(R).

The answer is affirmative and non-trivial:
1. For every commutative Noetherian ring R and every strictly bounded complex G of finitely
   generated projective R-modules, the total tensor product functor - ⊗_R G on cochain
   complexes descends to a triangulated functor F_D on D(Mod R), restricts to a triangulated
   functor F_Db on D^b(mod R) preserving Perf(R), and therefore descends by the universal
   property of Verdier localization to a triangulated functor F_sg on D_sg(R) sending every
   distinguished triangle in D_sg(R) to a distinguished triangle in D_sg(R).
2. Although every perfect complex becomes zero in D_sg(R), the induced derived tensor
   functor on D_sg(R) is not identically zero: for R = ℚ[X]/(X^2) and G = R[0], the residue
   module k = R/(X) placed in degree 0 defines a non-zero object of D_sg(R) whose image
   under any functor representing - ⊗^L_R G on D_sg(R) remains non-zero in D_sg(R).
-/

open CategoryTheory Limits MonoidalCategory Pretriangulated ZeroObject

namespace OMA.S_mo_479363

/-- The standard derived category structure on `ModuleCat.{0} R`. -/
noncomputable instance instHasDerivedCategoryModuleCat (R : Type) [CommRing R] :
    HasDerivedCategory.{1} (ModuleCat.{0} R) :=
  HasDerivedCategory.standard (ModuleCat.{0} R)

/-- The full subcategory `D^b(mod R)` of `D(Mod R)` consisting of complexes with bounded,
finitely generated cohomology. -/
def dbMod (R : Type) [CommRing R] :
    ObjectProperty (DerivedCategory (ModuleCat.{0} R)) :=
  fun X =>
    (∀ n : ℤ, Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) n).obj X)) ∧
    (∃ a b : ℤ, ∀ n : ℤ, (n < a ∨ b < n) →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) n).obj X))

instance instIsClosedUnderIsomorphismsDbMod (R : Type) [CommRing R] :
    (dbMod R).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    refine ⟨fun n => ?_, ?_⟩
    · have := hX.1 n
      exact Module.Finite.equiv
        (((DerivedCategory.homologyFunctor (ModuleCat.{0} R) n).mapIso e).toLinearEquiv)
    · rcases hX.2 with ⟨a, b, hab⟩
      exact ⟨a, b, fun n hn => (hab n hn).of_iso
        ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) n).mapIso e).symm⟩

instance instIsTriangulatedDbMod (R : Type) [CommRing R] [IsNoetherianRing R] :
    (dbMod R).IsTriangulated where
  exists_zero := by
    refine ⟨0, isZero_zero _, fun n => ?_, 0, -1, fun n _ => ?_⟩
    · have hz : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) n).obj 0) :=
        (DerivedCategory.homologyFunctor (ModuleCat.{0} R) n).map_isZero (isZero_zero _)
      have : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) n).obj 0) :=
        ModuleCat.isZero_iff_subsingleton.mp hz
      infer_instance
    · exact (DerivedCategory.homologyFunctor (ModuleCat.{0} R) n).map_isZero (isZero_zero _)
  isStableUnderShiftBy k :=
    { le_shift := fun X hX => by
        refine ⟨fun n => ?_, ?_⟩
        · have : Module.Finite R
              (((DerivedCategory.homologyFunctor (ModuleCat.{0} R) 0).shift (k + n)).obj X) :=
            hX.1 (k + n)
          have iso :=
            ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) 0).shiftIso k n (k + n) rfl).app X
          exact Module.Finite.equiv iso.symm.toLinearEquiv
        · rcases hX.2 with ⟨a, b, hab⟩
          refine ⟨a - k, b - k, fun n hn => ?_⟩
          have iso :=
            ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) 0).shiftIso k n (k + n) rfl).app X
          exact (hab (k + n) (by omega)).of_iso iso }
  toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ => by
    refine ⟨fun n => ?_, ?_⟩
    · have hex := DerivedCategory.HomologySequence.exact₂ T hT n
      have hfn := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hex
      have := h₁.1 n
      have := h₃.1 n
      set f := ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) n).map T.mor₁).hom
      set g := ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) n).map T.mor₂).hom
      have hker : LinearMap.ker g = LinearMap.range f := by
        ext x
        exact (LinearMap.exact_iff.mp hfn) ▸ Iff.rfl
      have : Module.Finite R (LinearMap.ker g) := by
        rw [hker]
        exact Module.Finite.range f
      have : Module.Finite R (LinearMap.range g) :=
        Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range g))
      have : Module.Finite R (_ ⧸ LinearMap.ker g) :=
        Module.Finite.equiv g.quotKerEquivRange.symm
      exact Module.Finite.of_submodule_quotient (LinearMap.ker g)
    · rcases h₁.2 with ⟨a₁, b₁, hab₁⟩
      rcases h₃.2 with ⟨a₃, b₃, hab₃⟩
      refine ⟨min a₁ a₃, max b₁ b₃, fun n hn => ?_⟩
      have hex := DerivedCategory.HomologySequence.exact₂ T hT n
      have hz₁ := hab₁ n (by rcases hn with h | h <;> [left; right] <;> omega)
      have hz₃ := hab₃ n (by rcases hn with h | h <;> [left; right] <;> omega)
      exact hex.isZero_X₂ (hz₁.eq_of_src _ _) (hz₃.eq_of_tgt _ _)

/-- The bounded derived category `D^b(mod R)` of finitely generated `R`-modules. -/
abbrev DbMod (R : Type) [CommRing R] [IsNoetherianRing R] :=
  (dbMod R).FullSubcategory

/-- A cochain complex of `R`-modules is strictly bounded finitely generated projective if it
vanishes outside a finite range of degrees and each term is finitely generated projective. -/
def IsStrictlyBoundedFGProj {R : Type} [CommRing R]
    (K : CochainComplex (ModuleCat.{0} R) ℤ) : Prop :=
  (∃ a b : ℤ, ∀ n : ℤ, (n < a ∨ b < n) → IsZero (K.X n)) ∧
  (∀ n : ℤ, Module.Finite R (K.X n) ∧ Module.Projective R (K.X n))

/-- The thick triangulated subcategory `Perf(R)` of perfect complexes in `D(Mod R)`, consisting
of objects isomorphic in `D(Mod R)` to a strictly bounded complex of finitely generated
projective `R`-modules. -/
def perf (R : Type) [CommRing R] :
    ObjectProperty (DerivedCategory (ModuleCat.{0} R)) :=
  fun X =>
    ∃ K : CochainComplex (ModuleCat.{0} R) ℤ,
      IsStrictlyBoundedFGProj K ∧ Nonempty (DerivedCategory.Q.obj K ≅ X)

instance instIsClosedUnderIsomorphismsPerf (R : Type) [CommRing R] :
    (perf R).IsClosedUnderIsomorphisms where
  of_iso {X Y} e := by
    rintro ⟨K, hK, ⟨i⟩⟩
    exact ⟨K, hK, ⟨i ≪≫ e⟩⟩

instance instIsTriangulatedPerf (R : Type) [CommRing R] :
    (perf R).IsTriangulated where
  exists_zero := by
    refine ⟨0, isZero_zero _, 0,
      ⟨⟨0, -1, fun n _ => (HomologicalComplex.eval _ _ n).map_isZero (isZero_zero _)⟩,
        fun n => ?_⟩,
      ⟨DerivedCategory.Q.mapZeroObject⟩⟩
    have : Subsingleton ((0 : CochainComplex (ModuleCat.{0} R) ℤ).X n) :=
      ModuleCat.isZero_iff_subsingleton.mp
        ((HomologicalComplex.eval _ _ n).map_isZero (isZero_zero _))
    exact ⟨inferInstance, inferInstance⟩
  isStableUnderShiftBy k :=
    { le_shift := fun X => by
        rintro ⟨K, ⟨⟨a, b, hab⟩, hfp⟩, ⟨e⟩⟩
        refine ⟨K⟦k⟧, ⟨⟨a - k, b - k, fun n hn => ?_⟩, fun n => ?_⟩,
          ⟨(DerivedCategory.Q.commShiftIso k).app K ≪≫ (shiftFunctor _ k).mapIso e⟩⟩
        · exact (hab (n + k) (by omega)).of_iso (K.shiftFunctorObjXIso k n (n + k) rfl).symm
        · have := (hfp (n + k)).1
          have := (hfp (n + k)).2
          have eX := (K.shiftFunctorObjXIso k n (n + k) rfl).toLinearEquiv
          exact ⟨Module.Finite.equiv eX.symm, Module.Projective.of_equiv eX.symm⟩ }
  toIsTriangulatedClosed₂ :=
    have : (perf R).IsStableUnderShift ℤ :=
      { isStableUnderShiftBy := fun k =>
          { le_shift := fun X => by
              rintro ⟨K, ⟨⟨a, b, hab⟩, hfp⟩, ⟨e⟩⟩
              refine ⟨K⟦k⟧, ⟨⟨a - k, b - k, fun n hn => ?_⟩, fun n => ?_⟩,
                ⟨(DerivedCategory.Q.commShiftIso k).app K ≪≫ (shiftFunctor _ k).mapIso e⟩⟩
              · exact (hab (n + k) (by omega)).of_iso (K.shiftFunctorObjXIso k n (n + k) rfl).symm
              · have := (hfp (n + k)).1
                have := (hfp (n + k)).2
                have eX := (K.shiftFunctorObjXIso k n (n + k) rfl).toLinearEquiv
                exact ⟨Module.Finite.equiv eX.symm, Module.Projective.of_equiv eX.symm⟩ } }
    have : (perf R).IsTriangulatedClosed₃ :=
      ObjectProperty.IsTriangulatedClosed₃.mk' fun T hT h₁ h₂ => by
        rcases h₁ with ⟨K₁, ⟨⟨a₁, b₁, hab₁⟩, hfp₁⟩, ⟨e₁⟩⟩
        rcases h₂ with ⟨K₂, ⟨⟨a₂, b₂, hab₂⟩, hfp₂⟩, ⟨e₂⟩⟩
        have : K₁.IsStrictlyLE b₁ :=
          (K₁.isStrictlyLE_iff b₁).mpr fun n hn => hab₁ n (Or.inr hn)
        have : ∀ n : ℤ, Projective (K₁.X n) := fun n => by
          have := (hfp₁ n).2
          infer_instance
        have : K₁.IsKProjective := CochainComplex.isKProjective_of_projective K₁ b₁
        let φ : DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj K₁) ⟶
            DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj K₂) :=
          (DerivedCategory.quotientCompQhIso _).hom.app K₁ ≫ e₁.hom ≫ T.mor₁ ≫ e₂.inv ≫
            (DerivedCategory.quotientCompQhIso _).inv.app K₂
        obtain ⟨fh, hfh⟩ :=
          (CochainComplex.IsKProjective.Qh_map_bijective
            K₁ ((HomotopyCategory.quotient _ _).obj K₂)).surjective φ
        obtain ⟨f, hf⟩ := (HomotopyCategory.quotient _ _).map_surjective fh
        have hQf : DerivedCategory.Q.map f = e₁.hom ≫ T.mor₁ ≫ e₂.inv := by
          have h1 : DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map f) = φ := by
            rw [hf, hfh]
          have hnat := DerivedCategory.quotientCompQhIso_hom_naturality f
          rw [h1] at hnat
          dsimp [φ] at hnat
          simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] at hnat
          exact (cancel_epi ((DerivedCategory.quotientCompQhIso _).hom.app K₁)).mp hnat.symm
        have hTcone := DerivedCategory.mappingCone_triangle_distinguished f
        have hiso := Pretriangulated.isoTriangleOfIso₁₂
          (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle f)) T
          hTcone hT e₁ e₂ (by
            change DerivedCategory.Q.map f ≫ e₂.hom = e₁.hom ≫ T.mor₁
            rw [hQf, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
        refine ⟨CochainComplex.mappingCone f,
          ⟨⟨min (a₁ - 1) a₂, max (b₁ - 1) b₂, fun n hn => ?_⟩, fun n => ?_⟩,
          ⟨Triangle.π₃.mapIso hiso⟩⟩
        · rw [CochainComplex.mappingCone.isZero_X_iff]
          exact ⟨hab₁ (n + 1) (by rcases hn with h | h <;> [left; right] <;> omega),
            hab₂ n (by rcases hn with h | h <;> [left; right] <;> omega)⟩
        · have eB := HomologicalComplex.homotopyCofiber.XIsoBiprod f n (n + 1) rfl
          have := (hfp₁ (n + 1)).1
          have := (hfp₁ (n + 1)).2
          have := (hfp₂ n).1
          have := (hfp₂ n).2
          have eProd := (eB ≪≫ ModuleCat.biprodIsoProd (K₁.X (n + 1)) (K₂.X n)).toLinearEquiv
          exact ⟨Module.Finite.equiv eProd.symm, Module.Projective.of_equiv eProd.symm⟩
    ObjectProperty.IsTriangulatedClosed₂.of_isTriangulatedClosed₃

/-- Perfect complexes viewed as a triangulated subcategory of `D^b(mod R)`. -/
abbrev perfInDb (R : Type) [CommRing R] [IsNoetherianRing R] :
    ObjectProperty (DbMod R) :=
  (perf R).inverseImage (dbMod R).ι

/-- The singularity category `D_sg(R)`, defined as the Verdier localization of `D^b(mod R)`
by `Perf(R)`. -/
abbrev Dsg (R : Type) [CommRing R] [IsNoetherianRing R] :=
  (perfInDb R).trW.Localization

/-- The Verdier quotient functor `D^b(mod R) ⥤ D_sg(R)`. -/
noncomputable abbrev qSg (R : Type) [CommRing R] [IsNoetherianRing R] :
    DbMod R ⥤ Dsg R :=
  (perfInDb R).trW.Q

noncomputable instance instPreadditiveDsg (R : Type) [CommRing R] [IsNoetherianRing R] :
    Preadditive (Dsg R) :=
  Localization.preadditive (qSg R) (perfInDb R).trW

instance instAdditiveQSg (R : Type) [CommRing R] [IsNoetherianRing R] :
    (qSg R).Additive :=
  Localization.functor_additive (qSg R) (perfInDb R).trW

instance instHasZeroObjectDsg (R : Type) [CommRing R] [IsNoetherianRing R] :
    HasZeroObject (Dsg R) :=
  (qSg R).hasZeroObject_of_additive

/-- The total tensor product functor `- ⊗_R G` on cochain complexes of `R`-modules. -/
noncomputable abbrev tensorComplexRight {R : Type} [CommRing R]
    (G : CochainComplex (ModuleCat.{0} R) ℤ) :
    CochainComplex (ModuleCat.{0} R) ℤ ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  (curriedTensor (ModuleCat.{0} R)).map₂CochainComplex.flip.obj G

/-- The ring of dual numbers `ℚ[X] / (X^2)`. -/
abbrev DualNumbersRat : Type :=
  Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}

/-- The ideal `(X)` in `ℚ[X] / (X^2)`. -/
noncomputable def dualNumbersMaxIdeal : Ideal DualNumbersRat :=
  Ideal.span {Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) Polynomial.X}

/-- The residue module `k = R / (X)` over `R = ℚ[X] / (X^2)`. -/
noncomputable def residueModule : ModuleCat.{0} DualNumbersRat :=
  ModuleCat.of DualNumbersRat (DualNumbersRat ⧸ dualNumbersMaxIdeal)

/-- The free rank-one complex `R[0]` concentrated in degree `0`. -/
noncomputable def unitComplex (R : Type) [CommRing R] :
    CochainComplex (ModuleCat.{0} R) ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj (ModuleCat.of R R)

theorem main :
    (∀ (R : Type) [CommRing R] [IsNoetherianRing R]
      (G : CochainComplex (ModuleCat.{0} R) ℤ),
      IsStrictlyBoundedFGProj G →
      ∃ (F_D : DerivedCategory (ModuleCat.{0} R) ⥤ DerivedCategory (ModuleCat.{0} R))
        (hShiftD : F_D.CommShift ℤ)
        (e_D : DerivedCategory.Q ⋙ F_D ≅ tensorComplexRight G ⋙ DerivedCategory.Q)
        (F_Db : DbMod R ⥤ DbMod R)
        (hShiftDb : F_Db.CommShift ℤ)
        (e_Db : F_Db ⋙ (dbMod R).ι ≅ (dbMod R).ι ⋙ F_D)
        (F_sg : Dsg R ⥤ Dsg R)
        (hShiftSg : F_sg.CommShift ℤ)
        (e_sg : qSg R ⋙ F_sg ≅ F_Db ⋙ qSg R),
        letI := hShiftD
        letI := hShiftDb
        letI := hShiftSg
        F_D.IsTriangulated ∧
        NatTrans.CommShift e_D.hom ℤ ∧
        F_Db.IsTriangulated ∧
        NatTrans.CommShift e_Db.hom ℤ ∧
        F_sg.IsTriangulated ∧
        NatTrans.CommShift e_sg.hom ℤ ∧
        (∀ T : Triangle (Dsg R), T ∈ distTriang (Dsg R) →
          F_sg.mapTriangle.obj T ∈ distTriang (Dsg R))) ∧
    (IsStrictlyBoundedFGProj (unitComplex DualNumbersRat) ∧
      ∃ X : DbMod DualNumbersRat,
        Nonempty (X.obj ≅
          (DerivedCategory.singleFunctor (ModuleCat.{0} DualNumbersRat) 0).obj residueModule) ∧
        ¬ IsZero ((qSg DualNumbersRat).obj X) ∧
        ∀ (F_D : DerivedCategory (ModuleCat.{0} DualNumbersRat) ⥤
            DerivedCategory (ModuleCat.{0} DualNumbersRat))
          (F_Db : DbMod DualNumbersRat ⥤ DbMod DualNumbersRat)
          (F_sg : Dsg DualNumbersRat ⥤ Dsg DualNumbersRat),
          Nonempty (DerivedCategory.Q ⋙ F_D ≅
            tensorComplexRight (unitComplex DualNumbersRat) ⋙ DerivedCategory.Q) →
          Nonempty (F_Db ⋙ (dbMod DualNumbersRat).ι ≅ (dbMod DualNumbersRat).ι ⋙ F_D) →
          Nonempty (qSg DualNumbersRat ⋙ F_sg ≅ F_Db ⋙ qSg DualNumbersRat) →
          ¬ IsZero (F_sg.obj ((qSg DualNumbersRat).obj X))) := by
  sorry

end OMA.S_mo_479363
