import OMAStatements.S_mo_479363

/-!
Proof of MathOverflow 479363 (Derived tensor by perfect complex preserves exact triangle in
singularity category?).

Section 1: For any cochain complex G of R-modules, the total tensor product functor
- ⊗_R G descends to a triangulated functor on the homotopy category K(Mod R). This is proved
using the degreewise-split short exact sequence characterization of distinguished triangles
in K(Mod R), since tensoring preserves degreewise splittings and kills the vertical
differential contribution to the connecting cocycle.

Section 2: For any strictly bounded complex G of finitely generated projective R-modules,
induction on the degree width of G (using brutal truncation short exact sequences
0 -> G_{>= a+1} -> G -> G^a[-a] -> 0) shows that - ⊗_R G preserves acyclic complexes,
bounded finitely generated cohomology (D^b(mod R)), and perfect complexes (Perf(R)).

Section 3: Using Mathlib's localization and triangulated functor machinery, - ⊗_R G descends
from K(Mod R) to a triangulated functor F_D on D(Mod R), restricts to a triangulated functor
F_Db on D^b(mod R) preserving Perf(R), and descends via Verdier localization to a triangulated
functor F_sg on D_sg(R) preserving all distinguished triangles.

Section 4: Non-triviality for R = ℚ[X]/(X^2), G = R[0], and X = k[0] (k = R/(X)). Using the
2-periodic free resolution of k over R, we show Hom_{D(R)}(k[0], k[m]) is nonzero for all
m : ℕ, whereas Hom_{D(R)}(P, k[m]) vanishes for large m whenever P is a strictly bounded
projective complex. Hence k[0] is not zero in D_sg(R), and by the right unitor isomorphism
k[0] ⊗_R R[0] ≅ k[0], its image under any functor representing - ⊗^L_R R[0] on D_sg(R) is
also not zero.
-/

open CategoryTheory Limits MonoidalCategory Pretriangulated ZeroObject
open scoped TensorProduct
open OMA.S_mo_479363

namespace Mo479363Proof

/-! ### Section 1: Tensoring on cochain complexes and the homotopy category -/

section HomotopyTriangulated

variable {R : Type} [CommRing R]

instance instAdditiveTensorComplexRight (G : CochainComplex (ModuleCat.{0} R) ℤ) :
    (tensorComplexRight G).Additive where
  map_add {K L} f g := by
    apply HomologicalComplex.hom_ext
    intro n
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    change HomologicalComplex.ιMapBifunctor K G (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h ≫
      (HomologicalComplex.mapBifunctorMap (f + g) (𝟙 G) (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ)).f n =
      HomologicalComplex.ιMapBifunctor K G (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h ≫
      ((HomologicalComplex.mapBifunctorMap f (𝟙 G) (curriedTensor (ModuleCat.{0} R))
          (ComplexShape.up ℤ)).f n +
        (HomologicalComplex.mapBifunctorMap g (𝟙 G) (curriedTensor (ModuleCat.{0} R))
          (ComplexShape.up ℤ)).f n)
    rw [Preadditive.comp_add, HomologicalComplex.ι_mapBifunctorMap,
      HomologicalComplex.ι_mapBifunctorMap, HomologicalComplex.ι_mapBifunctorMap]
    change ((curriedTensor (ModuleCat.{0} R)).map (f.f p + g.f p)).app (G.X q) ≫ _ =
      ((curriedTensor (ModuleCat.{0} R)).map (f.f p)).app (G.X q) ≫ _ +
      ((curriedTensor (ModuleCat.{0} R)).map (g.f p)).app (G.X q) ≫ _
    rw [CategoryTheory.Functor.map_add, NatTrans.app_add, Preadditive.add_comp]

instance instPreservesZeroMorphismsMap2Obj (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    ((curriedTensor (ModuleCat.{0} R)).map₂CochainComplex.obj K).PreservesZeroMorphisms where
  map_zero G₁ G₂ := by
    apply HomologicalComplex.hom_ext
    intro n
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    change HomologicalComplex.ιMapBifunctor K G₁ (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h ≫
      (HomologicalComplex.mapBifunctorMap (𝟙 K) (0 : G₁ ⟶ G₂) (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ)).f n =
      HomologicalComplex.ιMapBifunctor K G₁ (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h ≫ 0
    rw [HomologicalComplex.ι_mapBifunctorMap, HomologicalComplex.zero_f,
      CategoryTheory.Functor.map_zero, zero_comp, comp_zero, comp_zero]

/-- The functor on the homotopy category induced by `- ⊗_R G`. -/
noncomputable def tensorHomotopyRight (G : CochainComplex (ModuleCat.{0} R) ℤ) :
    HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ) ⥤
      HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ) :=
  CategoryTheory.Quotient.lift _
    (tensorComplexRight G ⋙ HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ))
    (fun _ _ _ _ ⟨h⟩ =>
      HomotopyCategory.eq_of_homotopy _ _
        (HomologicalComplex.mapBifunctorMapHomotopy₁ h (𝟙 G)
          (curriedTensor (ModuleCat.{0} R)) (ComplexShape.up ℤ)))

/-- The canonical natural isomorphism `quotient ⋙ tensorHomotopyRight G ≅ tensorComplexRight G ⋙ quotient`. -/
noncomputable def tensorHomotopyRightFactors (G : CochainComplex (ModuleCat.{0} R) ℤ) :
    HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ) ⋙ tensorHomotopyRight G ≅
      tensorComplexRight G ⋙ HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ) :=
  CategoryTheory.Quotient.lift.isLift _ _ _

instance instAdditiveTensorHomotopyRight (G : CochainComplex (ModuleCat.{0} R) ℤ) :
    (tensorHomotopyRight G).Additive := by
  have := Functor.additive_of_iso (tensorHomotopyRightFactors G).symm
  exact (HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)).additive_of_full_essSurj_comp
    (tensorHomotopyRight G)

noncomputable instance instCommShiftTensorHomotopyRight (G : CochainComplex (ModuleCat.{0} R) ℤ) :
    (tensorHomotopyRight G).CommShift ℤ :=
  CategoryTheory.Quotient.liftCommShift _ _ _ _

instance instNatTransCommShiftTensorHomotopyRightFactors (G : CochainComplex (ModuleCat.{0} R) ℤ) :
    NatTrans.CommShift (tensorHomotopyRightFactors G).hom ℤ :=
  CategoryTheory.Quotient.liftCommShift_compatibility _ _ _ _

/-- Helper: retraction component of a degreewise splitting of a short complex of complexes. -/
def splitR {S : ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ)}
    (σ : ∀ p : ℤ, (S.map (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) p)).Splitting)
    (p : ℤ) : S.X₂.X p ⟶ S.X₁.X p :=
  (σ p).r

/-- Helper: section component of a degreewise splitting of a short complex of complexes. -/
def splitS {S : ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ)}
    (σ : ∀ p : ℤ, (S.map (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) p)).Splitting)
    (p : ℤ) : S.X₃.X p ⟶ S.X₂.X p :=
  (σ p).s

/-- A degreewise splitting of a short complex `S` of cochain complexes induces a degreewise
splitting of `S ⊗_R G`. -/
noncomputable def tensorSplitting (G : CochainComplex (ModuleCat.{0} R) ℤ)
    (S : ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ))
    (σ : ∀ p : ℤ, (S.map (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) p)).Splitting)
    (n : ℤ) :
    ((S.map (tensorComplexRight G)).map
      (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n)).Splitting where
  r := HomologicalComplex.mapBifunctorDesc fun p q h =>
    ((curriedTensor (ModuleCat.{0} R)).map (splitR σ p)).app (G.X q) ≫
      HomologicalComplex.ιMapBifunctor S.X₁ G (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h
  s := HomologicalComplex.mapBifunctorDesc fun p q h =>
    ((curriedTensor (ModuleCat.{0} R)).map (splitS σ p)).app (G.X q) ≫
      HomologicalComplex.ιMapBifunctor S.X₂ G (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h
  f_r := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    change HomologicalComplex.ιMapBifunctor S.X₁ G (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h ≫
      (HomologicalComplex.mapBifunctorMap S.f (𝟙 G) (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ)).f n ≫
      HomologicalComplex.mapBifunctorDesc (fun p q h =>
        ((curriedTensor (ModuleCat.{0} R)).map (splitR σ p)).app (G.X q) ≫
          HomologicalComplex.ιMapBifunctor S.X₁ G (curriedTensor (ModuleCat.{0} R))
            (ComplexShape.up ℤ) p q n h) =
      HomologicalComplex.ιMapBifunctor S.X₁ G (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h ≫ 𝟙 _
    rw [HomologicalComplex.ι_mapBifunctorMap_assoc, HomologicalComplex.id_f,
      CategoryTheory.Functor.map_id, Category.id_comp, HomologicalComplex.ι_mapBifunctorDesc,
      ← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp]
    have hfr : S.f.f p ≫ splitR σ p = 𝟙 (S.X₁.X p) := (σ p).f_r
    rw [hfr, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id]
  s_g := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    change HomologicalComplex.ιMapBifunctor S.X₃ G (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h ≫
      HomologicalComplex.mapBifunctorDesc (fun p q h =>
        ((curriedTensor (ModuleCat.{0} R)).map (splitS σ p)).app (G.X q) ≫
          HomologicalComplex.ιMapBifunctor S.X₂ G (curriedTensor (ModuleCat.{0} R))
            (ComplexShape.up ℤ) p q n h) ≫
      (HomologicalComplex.mapBifunctorMap S.g (𝟙 G) (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ)).f n =
      HomologicalComplex.ιMapBifunctor S.X₃ G (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h ≫ 𝟙 _
    rw [HomologicalComplex.ι_mapBifunctorDesc_assoc, Category.assoc,
      HomologicalComplex.ι_mapBifunctorMap,
      HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp,
      ← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp]
    have hsg : splitS σ p ≫ S.g.f p = 𝟙 (S.X₃.X p) := (σ p).s_g
    rw [hsg, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id]
  id := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    let rf : (HomologicalComplex.mapBifunctor S.X₂ G (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ)).X n ⟶
        (HomologicalComplex.mapBifunctor S.X₂ G (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ)).X n :=
      HomologicalComplex.mapBifunctorDesc (fun p q h =>
        ((curriedTensor (ModuleCat.{0} R)).map (splitR σ p)).app (G.X q) ≫
          HomologicalComplex.ιMapBifunctor S.X₁ G (curriedTensor (ModuleCat.{0} R))
            (ComplexShape.up ℤ) p q n h) ≫
      (HomologicalComplex.mapBifunctorMap S.f (𝟙 G) (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ)).f n
    let gs : (HomologicalComplex.mapBifunctor S.X₂ G (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ)).X n ⟶
        (HomologicalComplex.mapBifunctor S.X₂ G (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ)).X n :=
      (HomologicalComplex.mapBifunctorMap S.g (𝟙 G) (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ)).f n ≫
      HomologicalComplex.mapBifunctorDesc (fun p q h =>
        ((curriedTensor (ModuleCat.{0} R)).map (splitS σ p)).app (G.X q) ≫
          HomologicalComplex.ιMapBifunctor S.X₂ G (curriedTensor (ModuleCat.{0} R))
            (ComplexShape.up ℤ) p q n h)
    change HomologicalComplex.ιMapBifunctor S.X₂ G (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h ≫ (rf + gs) =
      HomologicalComplex.ιMapBifunctor S.X₂ G (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h ≫ 𝟙 _
    rw [Preadditive.comp_add]
    dsimp only [rf, gs]
    rw [HomologicalComplex.ι_mapBifunctorDesc_assoc, Category.assoc,
      HomologicalComplex.ι_mapBifunctorMap, HomologicalComplex.ι_mapBifunctorMap_assoc,
      HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp,
      HomologicalComplex.ι_mapBifunctorDesc, CategoryTheory.Functor.map_id, Category.id_comp,
      ← NatTrans.comp_app_assoc,
      ← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, ← Preadditive.add_comp, ← NatTrans.app_add,
      ← CategoryTheory.Functor.map_add]
    have hid : splitR σ p ≫ S.f.f p + S.g.f p ≫ splitS σ p = 𝟙 (S.X₂.X p) := (σ p).id
    rw [hid, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id]

lemma homOfDegreewiseSplit_map_tensorComplexRight (G : CochainComplex (ModuleCat.{0} R) ℤ)
    (S : ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ))
    (σ : ∀ p : ℤ, (S.map (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) p)).Splitting) :
    CochainComplex.homOfDegreewiseSplit (S.map (tensorComplexRight G)) (tensorSplitting G S σ) =
      (tensorComplexRight G).map (CochainComplex.homOfDegreewiseSplit S σ) ≫
        ((tensorComplexRight G).commShiftIso (1 : ℤ)).hom.app S.X₁ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  have hpq : p + q = n := h
  change HomologicalComplex.ιMapBifunctor S.X₃ G (curriedTensor (ModuleCat.{0} R))
      (ComplexShape.up ℤ) p q n h ≫
    (HomologicalComplex.mapBifunctorDesc (fun p' q' h' =>
      ((curriedTensor (ModuleCat.{0} R)).map (splitS σ p')).app (G.X q') ≫
        HomologicalComplex.ιMapBifunctor S.X₂ G (curriedTensor (ModuleCat.{0} R))
          (ComplexShape.up ℤ) p' q' n h') ≫
    (HomologicalComplex.mapBifunctor S.X₂ G (curriedTensor (ModuleCat.{0} R))
      (ComplexShape.up ℤ)).d n (n + 1) ≫
    HomologicalComplex.mapBifunctorDesc (fun p' q' h' =>
      ((curriedTensor (ModuleCat.{0} R)).map (splitR σ p')).app (G.X q') ≫
        HomologicalComplex.ιMapBifunctor S.X₁ G (curriedTensor (ModuleCat.{0} R))
          (ComplexShape.up ℤ) p' q' (n + 1) h')) =
    HomologicalComplex.ιMapBifunctor S.X₃ G (curriedTensor (ModuleCat.{0} R))
      (ComplexShape.up ℤ) p q n h ≫
    (HomologicalComplex.mapBifunctorMap (CochainComplex.homOfDegreewiseSplit S σ) (𝟙 G)
      (curriedTensor (ModuleCat.{0} R)) (ComplexShape.up ℤ)).f n ≫
    (CochainComplex.mapBifunctorShift₁Iso S.X₁ G (curriedTensor (ModuleCat.{0} R)) 1).hom.f n
  rw [HomologicalComplex.ι_mapBifunctorDesc_assoc, Category.assoc,
    HomologicalComplex.mapBifunctor.d_eq, Preadditive.add_comp, Preadditive.comp_add,
    Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁_assoc, HomologicalComplex.mapBifunctor.ι_D₂_assoc]
  have hd₁ :
      HomologicalComplex.mapBifunctor.d₁ S.X₂ G (curriedTensor (ModuleCat.{0} R))
          (ComplexShape.up ℤ) p q (n + 1) =
        ((curriedTensor (ModuleCat.{0} R)).map (S.X₂.d p (p + 1))).app (G.X q) ≫
          HomologicalComplex.ιMapBifunctor S.X₂ G (curriedTensor (ModuleCat.{0} R))
            (ComplexShape.up ℤ) (p + 1) q (n + 1) (by dsimp; omega) := by
    rw [HomologicalComplex.mapBifunctor.d₁_eq S.X₂ G (curriedTensor (ModuleCat.{0} R))
      (ComplexShape.up ℤ) (i₁' := p + 1) (by simp) q (n + 1) (by dsimp; omega)]
    change (1 : ℤˣ) • _ = _
    rw [one_smul]
  have hd₂ :
      ((curriedTensor (ModuleCat.{0} R)).map (splitS σ p)).app (G.X q) ≫
        HomologicalComplex.mapBifunctor.d₂ S.X₂ G (curriedTensor (ModuleCat.{0} R))
          (ComplexShape.up ℤ) p q (n + 1) ≫
        HomologicalComplex.mapBifunctorDesc (fun p' q' h' =>
          ((curriedTensor (ModuleCat.{0} R)).map (splitR σ p')).app (G.X q') ≫
            HomologicalComplex.ιMapBifunctor S.X₁ G (curriedTensor (ModuleCat.{0} R))
              (ComplexShape.up ℤ) p' q' (n + 1) h') = 0 := by
    rw [HomologicalComplex.mapBifunctor.d₂_eq S.X₂ G (curriedTensor (ModuleCat.{0} R))
      (ComplexShape.up ℤ) p (i₂' := q + 1) (by simp) (n + 1) (by dsimp; omega)]
    rw [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc,
      HomologicalComplex.ι_mapBifunctorDesc]
    rw [← NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc,
      ← CategoryTheory.Functor.map_comp]
    have hsr : splitS σ p ≫ splitR σ p = 0 := (σ p).s_r
    rw [hsr, CategoryTheory.Functor.map_zero]
    simp
  rw [hd₂, add_zero, hd₁, Category.assoc, HomologicalComplex.ι_mapBifunctorDesc,
    ← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  erw [HomologicalComplex.ι_mapBifunctorMap_assoc]
  rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp]
  erw [CochainComplex.ι_mapBifunctorShift₁Iso_hom_f S.X₁ G (curriedTensor (ModuleCat.{0} R))
    1 p q n hpq (p + 1) (n + 1) rfl rfl]
  dsimp only [CochainComplex.homOfDegreewiseSplit_f, CochainComplex.cocycleOfDegreewiseSplit,
    CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
    Iso.refl_inv, splitS, splitR]
  erw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id]
  rfl

/-- The functor `tensorComplexRight G` maps the triangle of a degreewise split short exact
sequence to the triangle of the tensored degreewise split short exact sequence. -/
noncomputable def mapTriangleDegreewiseSplitIso (G : CochainComplex (ModuleCat.{0} R) ℤ)
    (S : ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ))
    (σ : ∀ p : ℤ, (S.map (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) p)).Splitting) :
    (tensorComplexRight G).mapTriangle.obj (CochainComplex.triangleOfDegreewiseSplit S σ) ≅
      CochainComplex.triangleOfDegreewiseSplit (S.map (tensorComplexRight G))
        (tensorSplitting G S σ) :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      change (tensorComplexRight G).map S.f ≫ 𝟙 _ = 𝟙 _ ≫ (tensorComplexRight G).map S.f
      rw [Category.comp_id, Category.id_comp])
    (by
      change (tensorComplexRight G).map S.g ≫ 𝟙 _ = 𝟙 _ ≫ (tensorComplexRight G).map S.g
      rw [Category.comp_id, Category.id_comp])
    (by
      dsimp [CochainComplex.triangleOfDegreewiseSplit]
      erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
      exact (homOfDegreewiseSplit_map_tensorComplexRight G S σ).symm)

instance instIsTriangulatedTensorHomotopyRight (G : CochainComplex (ModuleCat.{0} R) ℤ) :
    (tensorHomotopyRight G).IsTriangulated where
  map_distinguished T hT := by
    rw [HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit] at hT ⊢
    rcases hT with ⟨S, σ, ⟨e⟩⟩
    refine ⟨S.map (tensorComplexRight G), tensorSplitting G S σ, ⟨?_⟩⟩
    exact (tensorHomotopyRight G).mapTriangle.mapIso e ≪≫
      ((Functor.mapTriangleCompIso
        (HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ))
        (tensorHomotopyRight G)).symm.app _) ≪≫
      (Functor.mapTriangleIso (tensorHomotopyRightFactors G)).app _ ≪≫
      (Functor.mapTriangleCompIso (tensorComplexRight G)
        (HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ))).app _ ≪≫
      (HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)).mapTriangle.mapIso
        (mapTriangleDegreewiseSplitIso G S σ)

end HomotopyTriangulated

/-! ### Section 2: K-flatness, `D^b(mod R)` preservation, and `Perf(R)` preservation -/

section InductionOnG

variable {R : Type} [CommRing R]

/-- When `G` is concentrated in a single degree `a`, the total tensor product `K ⊗_R G` is
isomorphic to the shifted degreewise tensor complex `(K ⊗_R G^a)[-a]`. -/
noncomputable def tensorSingleDegreeIso
    (K G : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ)
    (hG : ∀ q : ℤ, q ≠ a → IsZero (G.X q)) :
    (tensorComplexRight G).obj K ≅
      (((tensorRight (G.X a)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)⟦-a⟧ := by
  have hzero : ∀ (p q : ℤ), q ≠ a → IsZero (((curriedTensor (ModuleCat.{0} R)).obj (K.X p)).obj (G.X q)) :=
    fun p q hq => ((curriedTensor (ModuleCat.{0} R)).obj (K.X p)).map_isZero (hG q hq)
  let fwd (n : ℤ) :
      (HomologicalComplex.mapBifunctor K G (curriedTensor (ModuleCat.{0} R))
          (ComplexShape.up ℤ)).X n ⟶ K.X (n + -a) ⊗ G.X a :=
    HomologicalComplex.mapBifunctorDesc fun p q h =>
      if hq : q = a then
        (n * a).negOnePow •
          (((curriedTensor (ModuleCat.{0} R)).map (K.XIsoOfEq (by dsimp at h; omega)).hom).app (G.X q) ≫
            ((curriedTensor (ModuleCat.{0} R)).obj (K.X (n + -a))).map (G.XIsoOfEq hq).hom)
      else 0
  let bwd (n : ℤ) :
      K.X (n + -a) ⊗ G.X a ⟶
        (HomologicalComplex.mapBifunctor K G (curriedTensor (ModuleCat.{0} R))
          (ComplexShape.up ℤ)).X n :=
    (n * a).negOnePow •
      HomologicalComplex.ιMapBifunctor K G (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) (n + -a) a n (by dsimp; omega)
  refine HomologicalComplex.Hom.isoOfComponents (fun n => ?_) (fun n n' hnn' => ?_)
  · refine
      { hom := fwd n
        inv := bwd n
        hom_inv_id := by
          apply HomologicalComplex.mapBifunctor.hom_ext
          intro p q h
          change HomologicalComplex.ιMapBifunctor K G (curriedTensor (ModuleCat.{0} R))
              (ComplexShape.up ℤ) p q n h ≫ fwd n ≫ bwd n =
            HomologicalComplex.ιMapBifunctor K G (curriedTensor (ModuleCat.{0} R))
              (ComplexShape.up ℤ) p q n h ≫ 𝟙 _
          rw [Category.comp_id]
          dsimp only [fwd, bwd]
          rw [HomologicalComplex.ι_mapBifunctorDesc_assoc]
          by_cases hq : q = a
          · subst hq
            have hp : p = n + -q := by dsimp at h; omega
            subst hp
            rw [dif_pos rfl, HomologicalComplex.XIsoOfEq_rfl, HomologicalComplex.XIsoOfEq_rfl]
            simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, NatTrans.id_app,
              Category.id_comp, Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
              Int.units_mul_self, one_smul]
          · exact (hzero p q hq).eq_of_src _ _
        inv_hom_id := by
          change bwd n ≫ fwd n = 𝟙 (K.X (n + -a) ⊗ G.X a)
          dsimp only [fwd, bwd]
          rw [Linear.units_smul_comp, HomologicalComplex.ι_mapBifunctorDesc, dif_pos rfl,
            HomologicalComplex.XIsoOfEq_rfl, HomologicalComplex.XIsoOfEq_rfl]
          simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, NatTrans.id_app,
            Category.id_comp, smul_smul, Int.units_mul_self, one_smul]
          rfl }
  · have hnn'' : n + 1 = n' := hnn'
    subst hnn''
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    symm
    change HomologicalComplex.ιMapBifunctor K G (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h ≫
      (HomologicalComplex.mapBifunctor K G (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ)).d n (n + 1) ≫ fwd (n + 1) =
      HomologicalComplex.ιMapBifunctor K G (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h ≫ fwd n ≫
      ((-a).negOnePow • ((curriedTensor (ModuleCat.{0} R)).map (K.d (n + -a) (n + 1 + -a))).app (G.X a))
    rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.add_comp, Preadditive.comp_add,
      HomologicalComplex.mapBifunctor.ι_D₁_assoc, HomologicalComplex.mapBifunctor.ι_D₂_assoc]
    have hd₂ : HomologicalComplex.mapBifunctor.d₂ K G (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q (n + 1) = 0 := by
      rw [HomologicalComplex.mapBifunctor.d₂_eq K G (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p (i₂' := q + 1) (by simp) (n + 1) (by dsimp at h ⊢; omega)]
      have hGd : G.d q (q + 1) = 0 := by
        by_cases hq : q = a
        · exact (hG (q + 1) (by omega)).eq_of_tgt _ _
        · exact (hG q hq).eq_of_src _ _
      rw [hGd, CategoryTheory.Functor.map_zero, zero_comp, smul_zero]
    rw [hd₂, zero_comp, add_zero]
    by_cases hq : q = a
    · subst hq
      have hp : p = n + -q := by dsimp at h; omega
      subst hp
      rw [HomologicalComplex.mapBifunctor.d₁_eq K G (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) (i₁' := n + -q + 1) (by simp) q (n + 1) (by dsimp; omega)]
      rw [Linear.units_smul_comp]
      change (1 : ℤˣ) • _ = _
      rw [one_smul, Category.assoc]
      dsimp only [fwd]
      rw [HomologicalComplex.ι_mapBifunctorDesc, HomologicalComplex.ι_mapBifunctorDesc_assoc,
        dif_pos rfl, dif_pos rfl, HomologicalComplex.XIsoOfEq_rfl, HomologicalComplex.XIsoOfEq_rfl]
      simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id,
        Category.id_comp, Linear.comp_units_smul, Linear.units_smul_comp, smul_smul]
      have hsign : ((n + 1) * q).negOnePow = (-q).negOnePow * (n * q).negOnePow := by
        rw [add_mul, one_mul, Int.negOnePow_add, Int.negOnePow_neg, mul_comm]
      rw [hsign]
      congr 1
      have hxeq : n + -q + 1 = n + 1 + -q := by omega
      have hd := K.d_comp_XIsoOfEq_hom (p₁ := n + -q) (p₂ := n + -q + 1) (p₃ := n + 1 + -q) hxeq
      rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, hd]
    · exact (hzero p q hq).eq_of_src _ _

/-- Brutal truncation `σ_{≥ a + 1} G` of a cochain complex `G`. -/
noncomputable def brutalTruncGt (G : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ) :
    CochainComplex (ModuleCat.{0} R) ℤ where
  X q := if a < q then G.X q else 0
  d p q :=
    if hp : a < p then
      if hq : a < q then
        eqToHom (if_pos hp) ≫ G.d p q ≫ eqToHom (if_pos hq).symm
      else 0
    else 0
  shape p q hpq := by
    by_cases hp : a < p
    · by_cases hq : a < q
      · rw [dif_pos hp, dif_pos hq, G.shape p q hpq, zero_comp, comp_zero]
      · rw [dif_pos hp, dif_neg hq]
    · rw [dif_neg hp]
  d_comp_d' p q r hpq hqr := by
    by_cases hp : a < p
    · by_cases hq : a < q
      · by_cases hr : a < r
        · rw [dif_pos hp, dif_pos hq, dif_pos hq, dif_pos hr]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero]
        · rw [dif_pos hp, dif_pos hq, dif_pos hq, dif_neg hr, comp_zero]
      · rw [dif_pos hp, dif_neg hq, dif_neg hq, comp_zero]
    · rw [dif_neg hp, zero_comp]

/-- The single-degree quotient `G^a[-a]` of a cochain complex `G`. -/
noncomputable def brutalQuotAt (G : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ) :
    CochainComplex (ModuleCat.{0} R) ℤ where
  X q := if q = a then G.X a else 0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

lemma brutalTruncGt_proj (G : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ)
    (hproj : ∀ q : ℤ, Module.Projective R (G.X q)) (q : ℤ) :
    Module.Projective R ((brutalTruncGt G a).X q) := by
  by_cases hq : a < q
  · have e : (brutalTruncGt G a).X q ≅ G.X q := eqToIso (by dsimp [brutalTruncGt]; rw [if_pos hq])
    have := hproj q
    exact Module.Projective.of_equiv e.symm.toLinearEquiv
  · have hz : IsZero ((brutalTruncGt G a).X q) := by
      dsimp [brutalTruncGt]; rw [if_neg hq]; exact isZero_zero _
    have : Subsingleton ((brutalTruncGt G a).X q) := ModuleCat.isZero_iff_subsingleton.mp hz
    infer_instance

lemma brutalTruncGt_finite_proj (G : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ)
    (hfp : ∀ q : ℤ, Module.Finite R (G.X q) ∧ Module.Projective R (G.X q)) (q : ℤ) :
    Module.Finite R ((brutalTruncGt G a).X q) ∧ Module.Projective R ((brutalTruncGt G a).X q) := by
  by_cases hq : a < q
  · have e : (brutalTruncGt G a).X q ≅ G.X q := eqToIso (by dsimp [brutalTruncGt]; rw [if_pos hq])
    have := (hfp q).1
    have := (hfp q).2
    exact ⟨Module.Finite.equiv e.symm.toLinearEquiv, Module.Projective.of_equiv e.symm.toLinearEquiv⟩
  · have hz : IsZero ((brutalTruncGt G a).X q) := by
      dsimp [brutalTruncGt]; rw [if_neg hq]; exact isZero_zero _
    have : Subsingleton ((brutalTruncGt G a).X q) := ModuleCat.isZero_iff_subsingleton.mp hz
    exact ⟨inferInstance, inferInstance⟩

lemma brutalQuotAt_proj (G : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ)
    (hproj : Module.Projective R (G.X a)) :
    Module.Projective R ((brutalQuotAt G a).X a) := by
  have e : (brutalQuotAt G a).X a ≅ G.X a := eqToIso (by dsimp [brutalQuotAt]; rw [if_pos rfl])
  exact Module.Projective.of_equiv e.symm.toLinearEquiv

lemma brutalQuotAt_finite (G : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ)
    (hfin : Module.Finite R (G.X a)) :
    Module.Finite R ((brutalQuotAt G a).X a) := by
  have e : (brutalQuotAt G a).X a ≅ G.X a := eqToIso (by dsimp [brutalQuotAt]; rw [if_pos rfl])
  exact Module.Finite.equiv e.symm.toLinearEquiv

/-- The inclusion `σ_{≥ a + 1} G ⟶ G`. -/
noncomputable def brutalTruncGtIncl (G : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ) :
    brutalTruncGt G a ⟶ G where
  f q := if hq : a < q then eqToHom (if_pos hq) else 0
  comm' p q hpq := by
    have hpq' : p + 1 = q := hpq
    change (if hp : a < p then eqToHom (if_pos hp) else 0) ≫ G.d p q =
      (if hp : a < p then
        if hq : a < q then eqToHom (if_pos hp) ≫ G.d p q ≫ eqToHom (if_pos hq).symm else 0
      else 0) ≫ (if hq : a < q then eqToHom (if_pos hq) else 0)
    by_cases hp : a < p
    · have hq : a < q := by omega
      rw [dif_pos hp, dif_pos hp, dif_pos hq, dif_pos hq]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    · rw [dif_neg hp, dif_neg hp, zero_comp, zero_comp]

/-- The projection `G ⟶ G^a[-a]`, valid whenever `G` vanishes strictly below `a`. -/
noncomputable def brutalQuotAtProj (G : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ)
    (hG : ∀ q : ℤ, q < a → IsZero (G.X q)) :
    G ⟶ brutalQuotAt G a where
  f q := if hq : q = a then (G.XIsoOfEq hq).hom ≫ eqToHom (if_pos hq).symm else 0
  comm' p q hpq := by
    have hpq' : p + 1 = q := hpq
    change (if hp : p = a then (G.XIsoOfEq hp).hom ≫ eqToHom (if_pos hp).symm else 0) ≫ 0 =
      G.d p q ≫ (if hq : q = a then (G.XIsoOfEq hq).hom ≫ eqToHom (if_pos hq).symm else 0)
    rw [comp_zero]
    by_cases hq : q = a
    · rw [dif_pos hq]
      have hp : p < a := by omega
      rw [(hG p hp).eq_of_src (G.d p q) 0, zero_comp]
    · rw [dif_neg hq, comp_zero]

/-- The brutal truncation short complex `0 ⟶ σ_{≥ a+1} G ⟶ G ⟶ G^a[-a] ⟶ 0`. -/
noncomputable def brutalShortComplex (G : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ)
    (hG : ∀ q : ℤ, q < a → IsZero (G.X q)) :
    ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ) :=
  ShortComplex.mk (brutalTruncGtIncl G a) (brutalQuotAtProj G a hG) (by
    apply HomologicalComplex.hom_ext
    intro q
    change (if hq : a < q then eqToHom (if_pos hq) else 0) ≫
      (if hq' : q = a then (G.XIsoOfEq hq').hom ≫ eqToHom (if_pos hq').symm else 0) = 0
    by_cases hgt : a < q
    · have hne : q ≠ a := by omega
      rw [dif_pos hgt, dif_neg hne, comp_zero]
    · rw [dif_neg hgt, zero_comp])

/-- The brutal truncation short complex is degreewise split (assuming `G` vanishes below `a`). -/
noncomputable def brutalShortComplexSplitting (G : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ)
    (hG : ∀ q : ℤ, q < a → IsZero (G.X q)) (q : ℤ) :
    ((brutalShortComplex G a hG).map
      (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) q)).Splitting where
  r := if hq : a < q then eqToHom (if_pos hq).symm else 0
  s := if hq : q = a then eqToHom (if_pos hq) ≫ (G.XIsoOfEq hq).inv else 0
  f_r := by
    change (if hq : a < q then eqToHom (if_pos hq) else 0) ≫
      (if hq : a < q then eqToHom (if_pos hq).symm else 0) = 𝟙 ((brutalTruncGt G a).X q)
    by_cases hq : a < q
    · rw [dif_pos hq, dif_pos hq, eqToHom_trans, eqToHom_refl]
      rfl
    · rw [dif_neg hq, zero_comp]
      have hz : IsZero ((brutalTruncGt G a).X q) := by
        dsimp [brutalTruncGt]
        rw [if_neg hq]
        exact isZero_zero _
      exact hz.eq_of_src _ _
  s_g := by
    change (if hq : q = a then eqToHom (if_pos hq) ≫ (G.XIsoOfEq hq).inv else 0) ≫
      (if hq : q = a then (G.XIsoOfEq hq).hom ≫ eqToHom (if_pos hq).symm else 0) =
      𝟙 ((brutalQuotAt G a).X q)
    by_cases hq : q = a
    · rw [dif_pos hq, dif_pos hq, Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl]
      rfl
    · rw [dif_neg hq, zero_comp]
      have hz : IsZero ((brutalQuotAt G a).X q) := by
        dsimp [brutalQuotAt]
        rw [if_neg hq]
        exact isZero_zero _
      exact hz.eq_of_src _ _
  id := by
    let t1 : G.X q ⟶ G.X q :=
      (if hq : a < q then (eqToHom (if_pos hq).symm : G.X q ⟶ (brutalTruncGt G a).X q) else 0) ≫
      (if hq : a < q then (eqToHom (if_pos hq) : (brutalTruncGt G a).X q ⟶ G.X q) else 0)
    let t2 : G.X q ⟶ G.X q :=
      (if hq : q = a then ((G.XIsoOfEq hq).hom ≫ eqToHom (if_pos hq).symm : G.X q ⟶ (brutalQuotAt G a).X q) else 0) ≫
      (if hq : q = a then (eqToHom (if_pos hq) ≫ (G.XIsoOfEq hq).inv : (brutalQuotAt G a).X q ⟶ G.X q) else 0)
    change t1 + t2 = 𝟙 (G.X q)
    dsimp only [t1, t2]
    by_cases hgt : a < q
    · have hne : q ≠ a := by omega
      rw [dif_pos hgt, dif_pos hgt, dif_neg hne, dif_neg hne, comp_zero, add_zero]
      erw [eqToHom_trans, eqToHom_refl]
    · by_cases heq : q = a
      · subst heq
        rw [dif_neg hgt, dif_neg hgt, comp_zero, zero_add, dif_pos rfl, dif_pos rfl,
          HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Iso.refl_inv,
          Category.id_comp, Category.comp_id]
        erw [eqToHom_trans, eqToHom_refl]
      · have hlt : q < a := by omega
        exact (hG q hlt).eq_of_src _ _

/-- Tensoring a fixed `K` on the right with a degreewise split short exact sequence `S`
produces a degreewise split short exact sequence `K ⊗ S`. -/
noncomputable def tensorLeftSplitting (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (S : ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ))
    (σ : ∀ q : ℤ, (S.map (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) q)).Splitting)
    (n : ℤ) :
    ((S.map ((curriedTensor (ModuleCat.{0} R)).map₂CochainComplex.obj K)).map
      (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n)).Splitting where
  r := HomologicalComplex.mapBifunctorDesc fun p q h =>
    ((curriedTensor (ModuleCat.{0} R)).obj (K.X p)).map (splitR σ q) ≫
      HomologicalComplex.ιMapBifunctor K S.X₁ (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h
  s := HomologicalComplex.mapBifunctorDesc fun p q h =>
    ((curriedTensor (ModuleCat.{0} R)).obj (K.X p)).map (splitS σ q) ≫
      HomologicalComplex.ιMapBifunctor K S.X₂ (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h
  f_r := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    change HomologicalComplex.ιMapBifunctor K S.X₁ (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h ≫
      (HomologicalComplex.mapBifunctorMap (𝟙 K) S.f (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ)).f n ≫
      HomologicalComplex.mapBifunctorDesc (fun p q h =>
        ((curriedTensor (ModuleCat.{0} R)).obj (K.X p)).map (splitR σ q) ≫
          HomologicalComplex.ιMapBifunctor K S.X₁ (curriedTensor (ModuleCat.{0} R))
            (ComplexShape.up ℤ) p q n h) =
      HomologicalComplex.ιMapBifunctor K S.X₁ (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h ≫ 𝟙 _
    rw [HomologicalComplex.ι_mapBifunctorMap_assoc, HomologicalComplex.id_f,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      HomologicalComplex.ι_mapBifunctorDesc, ← CategoryTheory.Functor.map_comp_assoc]
    have hfr : S.f.f q ≫ splitR σ q = 𝟙 (S.X₁.X q) := (σ q).f_r
    rw [hfr, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  s_g := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    change HomologicalComplex.ιMapBifunctor K S.X₃ (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h ≫
      HomologicalComplex.mapBifunctorDesc (fun p q h =>
        ((curriedTensor (ModuleCat.{0} R)).obj (K.X p)).map (splitS σ q) ≫
          HomologicalComplex.ιMapBifunctor K S.X₂ (curriedTensor (ModuleCat.{0} R))
            (ComplexShape.up ℤ) p q n h) ≫
      (HomologicalComplex.mapBifunctorMap (𝟙 K) S.g (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ)).f n =
      HomologicalComplex.ιMapBifunctor K S.X₃ (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h ≫ 𝟙 _
    rw [HomologicalComplex.ι_mapBifunctorDesc_assoc, Category.assoc,
      HomologicalComplex.ι_mapBifunctorMap,
      HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp, ← CategoryTheory.Functor.map_comp_assoc]
    have hsg : splitS σ q ≫ S.g.f q = 𝟙 (S.X₃.X q) := (σ q).s_g
    rw [hsg, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  id := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    let rf : (HomologicalComplex.mapBifunctor K S.X₂ (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ)).X n ⟶
        (HomologicalComplex.mapBifunctor K S.X₂ (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ)).X n :=
      HomologicalComplex.mapBifunctorDesc (fun p q h =>
        ((curriedTensor (ModuleCat.{0} R)).obj (K.X p)).map (splitR σ q) ≫
          HomologicalComplex.ιMapBifunctor K S.X₁ (curriedTensor (ModuleCat.{0} R))
            (ComplexShape.up ℤ) p q n h) ≫
      (HomologicalComplex.mapBifunctorMap (𝟙 K) S.f (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ)).f n
    let gs : (HomologicalComplex.mapBifunctor K S.X₂ (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ)).X n ⟶
        (HomologicalComplex.mapBifunctor K S.X₂ (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ)).X n :=
      (HomologicalComplex.mapBifunctorMap (𝟙 K) S.g (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ)).f n ≫
      HomologicalComplex.mapBifunctorDesc (fun p q h =>
        ((curriedTensor (ModuleCat.{0} R)).obj (K.X p)).map (splitS σ q) ≫
          HomologicalComplex.ιMapBifunctor K S.X₂ (curriedTensor (ModuleCat.{0} R))
            (ComplexShape.up ℤ) p q n h)
    change HomologicalComplex.ιMapBifunctor K S.X₂ (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h ≫ (rf + gs) =
      HomologicalComplex.ιMapBifunctor K S.X₂ (curriedTensor (ModuleCat.{0} R))
        (ComplexShape.up ℤ) p q n h ≫ 𝟙 _
    rw [Preadditive.comp_add]
    dsimp only [rf, gs]
    rw [HomologicalComplex.ι_mapBifunctorDesc_assoc, Category.assoc,
      HomologicalComplex.ι_mapBifunctorMap, HomologicalComplex.ι_mapBifunctorMap_assoc,
      HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp, HomologicalComplex.ι_mapBifunctorDesc,
      NatTrans.id_app, Category.id_comp,
      ← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp_assoc,
      ← Preadditive.add_comp, ← CategoryTheory.Functor.map_add]
    have hid : splitR σ q ≫ S.f.f q + S.g.f q ≫ splitS σ q = 𝟙 (S.X₂.X q) := (σ q).id
    rw [hid, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

lemma shortExact_tensorBrutal (K G : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ)
    (hG : ∀ q : ℤ, q < a → IsZero (G.X q)) :
    ((brutalShortComplex G a hG).map
      ((curriedTensor (ModuleCat.{0} R)).map₂CochainComplex.obj K)).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro n
  exact (tensorLeftSplitting K (brutalShortComplex G a hG)
    (brutalShortComplexSplitting G a hG) n).shortExact

/-- Base case: if `G` is concentrated in a single degree `a` with `G.X a` projective,
then `- ⊗_R G` preserves acyclic complexes. -/
lemma acyclic_tensor_singleDegree (K G : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ)
    (hG : ∀ q : ℤ, q ≠ a → IsZero (G.X q))
    (hproj : Module.Projective R (G.X a)) (hK : K.Acyclic) :
    ((tensorComplexRight G).obj K).Acyclic := by
  have : Module.Flat R (G.X a) := Module.Flat.of_projective
  have hF : (((tensorRight (G.X a)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
    intro n
    have hKex : (K.sc n).Exact := hK n
    exact hKex.map (tensorRight (G.X a))
  have hshift :
      ((((tensorRight (G.X a)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)⟦-a⟧).Acyclic := by
    intro n
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    have h1 : (((tensorRight (G.X a)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).ExactAt (n + -a) :=
      hF (n + -a)
    rw [HomologicalComplex.exactAt_iff_isZero_homology] at h1
    have e := (((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).shiftIso
      (-a) n (n + -a) (by omega)).app
        (((tensorRight (G.X a)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    exact h1.of_iso e
  intro n
  exact (hshift n).of_iso (tensorSingleDegreeIso K G a hG).symm

/-- Induction step: for any strictly bounded complex `G` of projective `R`-modules,
`- ⊗_R G` preserves acyclic complexes (K-flatness). -/
lemma acyclic_tensor_of_bounded_proj :
    ∀ (w : ℕ) (a : ℤ) (K G : CochainComplex (ModuleCat.{0} R) ℤ),
      (∀ q : ℤ, q < a → IsZero (G.X q)) →
      (∀ q : ℤ, a + (w : ℤ) < q → IsZero (G.X q)) →
      (∀ q : ℤ, Module.Projective R (G.X q)) →
      K.Acyclic →
      ((tensorComplexRight G).obj K).Acyclic := by
  intro w
  induction w with
  | zero =>
    intro a K G hlt hgt hproj hK
    refine acyclic_tensor_singleDegree K G a (fun q hq => ?_) (hproj a) hK
    rcases lt_or_gt_of_ne hq with h | h
    · exact hlt q h
    · exact hgt q (by omega)
  | succ w ih =>
    intro a K G hlt hgt hproj hK
    have hSES := shortExact_tensorBrutal K G a hlt
    have hT := DerivedCategory.triangleOfSES_distinguished (C := ModuleCat.{0} R) hSES
    have hAcHi : ((tensorComplexRight (brutalTruncGt G a)).obj K).Acyclic := by
      refine ih (a + 1) K (brutalTruncGt G a) ?_ ?_ (brutalTruncGt_proj G a hproj) hK
      · intro q hq
        dsimp [brutalTruncGt]
        rw [if_neg (by omega)]
        exact isZero_zero _
      · intro q hq
        dsimp [brutalTruncGt]
        by_cases h1 : a < q
        · rw [if_pos h1]
          exact hgt q (by omega)
        · rw [if_neg h1]
          exact isZero_zero _
    have hAcLo : ((tensorComplexRight (brutalQuotAt G a)).obj K).Acyclic := by
      refine acyclic_tensor_singleDegree K (brutalQuotAt G a) a ?_
        (brutalQuotAt_proj G a (hproj a)) hK
      intro q hq
      dsimp [brutalQuotAt]
      rw [if_neg hq]
      exact isZero_zero _
    intro n
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    have h1 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) n).obj
        (DerivedCategory.Q.obj ((tensorComplexRight (brutalTruncGt G a)).obj K))) := by
      have h := (hAcHi n).isZero_homology
      exact h.of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) n).app _)
    have h3 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) n).obj
        (DerivedCategory.Q.obj ((tensorComplexRight (brutalQuotAt G a)).obj K))) := by
      have h := (hAcLo n).isZero_homology
      exact h.of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) n).app _)
    have hex := DerivedCategory.HomologySequence.exact₂ _ hT n
    have h2 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) n).obj
        (DerivedCategory.Q.obj ((tensorComplexRight G).obj K))) :=
      hex.isZero_X₂ (h1.eq_of_src _ _) (h3.eq_of_tgt _ _)
    exact h2.of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) n).app _).symm

/-- Any strictly bounded complex of finitely generated projective `R`-modules is K-flat:
tensoring with `G` preserves acyclic complexes. -/
lemma acyclic_tensor_of_strictlyBoundedFGProj
    {K G : CochainComplex (ModuleCat.{0} R) ℤ}
    (hG : IsStrictlyBoundedFGProj G) (hK : K.Acyclic) :
    ((tensorComplexRight G).obj K).Acyclic := by
  rcases hG with ⟨⟨a, b, hab⟩, hfp⟩
  by_cases hle : a ≤ b
  · exact acyclic_tensor_of_bounded_proj (b - a).toNat a K G
      (fun q hq => hab q (Or.inl hq))
      (fun q hq => hab q (Or.inr (by omega)))
      (fun q => (hfp q).2) hK
  · exact acyclic_tensor_of_bounded_proj 0 a K G
      (fun q hq => hab q (Or.inl hq))
      (fun q hq => hab q (Or.inr (by omega)))
      (fun q => (hfp q).2) hK

/-- Base case: single-degree f.g. projective `G` preserves `dbMod R`. -/
lemma dbMod_tensor_singleDegree [IsNoetherianRing R]
    (K G : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ)
    (hG : ∀ q : ℤ, q ≠ a → IsZero (G.X q))
    (hfin : Module.Finite R (G.X a)) (hproj : Module.Projective R (G.X a))
    (hK : dbMod R (DerivedCategory.Q.obj K)) :
    dbMod R (DerivedCategory.Q.obj ((tensorComplexRight G).obj K)) := by
  have : Module.Flat R (G.X a) := Module.Flat.of_projective
  let L : CochainComplex (ModuleCat.{0} R) ℤ :=
    ((tensorRight (G.X a)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  have hL : dbMod R (DerivedCategory.Q.obj L) := by
    refine ⟨fun n => ?_, ?_⟩
    · have hKfin : Module.Finite R (K.homology n) := by
        have hQn : Module.Finite R
            ((DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor (ModuleCat.{0} R) n).obj K) :=
          hK.1 n
        exact Module.Finite.equiv
          ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) n).app K).toLinearEquiv
      have e1 : (DerivedCategory.homologyFunctor (ModuleCat.{0} R) n).obj (DerivedCategory.Q.obj L) ≅
          L.homology n :=
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) n).app L
      have e2 : L.homology n ≅ (tensorRight (G.X a)).obj (K.homology n) :=
        (K.sc n).mapHomologyIso (tensorRight (G.X a))
      have hFinTens : Module.Finite R ((tensorRight (G.X a)).obj (K.homology n)) := by
        change Module.Finite R (K.homology n ⊗[R] G.X a)
        infer_instance
      exact Module.Finite.equiv (e1 ≪≫ e2).symm.toLinearEquiv
    · rcases hK.2 with ⟨c, d, hcd⟩
      refine ⟨c, d, fun n hn => ?_⟩
      have hKn : IsZero (K.homology n) :=
        (hcd n hn).of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) n).app K).symm
      have e1 : (DerivedCategory.homologyFunctor (ModuleCat.{0} R) n).obj (DerivedCategory.Q.obj L) ≅
          L.homology n :=
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) n).app L
      have e2 : L.homology n ≅ (tensorRight (G.X a)).obj (K.homology n) :=
        (K.sc n).mapHomologyIso (tensorRight (G.X a))
      exact ((tensorRight (G.X a)).map_isZero hKn).of_iso (e1 ≪≫ e2)
  have hLshift : dbMod R (DerivedCategory.Q.obj (L⟦-a⟧)) := by
    have e := (DerivedCategory.Q.commShiftIso (-a)).app L
    exact (dbMod R).prop_of_iso e.symm ((dbMod R).le_shift (-a) _ hL)
  exact (dbMod R).prop_of_iso (DerivedCategory.Q.mapIso (tensorSingleDegreeIso K G a hG).symm) hLshift

/-- Induction on degree width: strictly bounded f.g. projective `G` preserves `dbMod R`. -/
lemma dbMod_tensor_of_bounded [IsNoetherianRing R] :
    ∀ (w : ℕ) (a : ℤ) (K G : CochainComplex (ModuleCat.{0} R) ℤ),
      (∀ q : ℤ, q < a → IsZero (G.X q)) →
      (∀ q : ℤ, a + (w : ℤ) < q → IsZero (G.X q)) →
      (∀ q : ℤ, Module.Finite R (G.X q) ∧ Module.Projective R (G.X q)) →
      dbMod R (DerivedCategory.Q.obj K) →
      dbMod R (DerivedCategory.Q.obj ((tensorComplexRight G).obj K)) := by
  intro w
  induction w with
  | zero =>
    intro a K G hlt hgt hfp hK
    refine dbMod_tensor_singleDegree K G a (fun q hq => ?_) (hfp a).1 (hfp a).2 hK
    rcases lt_or_gt_of_ne hq with h | h
    · exact hlt q h
    · exact hgt q (by omega)
  | succ w ih =>
    intro a K G hlt hgt hfp hK
    have hSES := shortExact_tensorBrutal K G a hlt
    have hT := DerivedCategory.triangleOfSES_distinguished (C := ModuleCat.{0} R) hSES
    have hHi : dbMod R (DerivedCategory.Q.obj ((tensorComplexRight (brutalTruncGt G a)).obj K)) := by
      refine ih (a + 1) K (brutalTruncGt G a) ?_ ?_ (brutalTruncGt_finite_proj G a hfp) hK
      · intro q hq
        dsimp [brutalTruncGt]
        rw [if_neg (by omega)]
        exact isZero_zero _
      · intro q hq
        dsimp [brutalTruncGt]
        by_cases h1 : a < q
        · rw [if_pos h1]
          exact hgt q (by omega)
        · rw [if_neg h1]
          exact isZero_zero _
    have hLo : dbMod R (DerivedCategory.Q.obj ((tensorComplexRight (brutalQuotAt G a)).obj K)) := by
      refine dbMod_tensor_singleDegree K (brutalQuotAt G a) a ?_
        (brutalQuotAt_finite G a (hfp a).1) (brutalQuotAt_proj G a (hfp a).2) hK
      intro q hq
      dsimp [brutalQuotAt]
      rw [if_neg hq]
      exact isZero_zero _
    exact (dbMod R).ext_of_isTriangulatedClosed₂ _ hT hHi hLo

lemma dbMod_tensor_of_strictlyBoundedFGProj [IsNoetherianRing R]
    {K G : CochainComplex (ModuleCat.{0} R) ℤ}
    (hG : IsStrictlyBoundedFGProj G) (hK : dbMod R (DerivedCategory.Q.obj K)) :
    dbMod R (DerivedCategory.Q.obj ((tensorComplexRight G).obj K)) := by
  rcases hG with ⟨⟨a, b, hab⟩, hfp⟩
  by_cases hle : a ≤ b
  · exact dbMod_tensor_of_bounded (b - a).toNat a K G
      (fun q hq => hab q (Or.inl hq))
      (fun q hq => hab q (Or.inr (by omega))) hfp hK
  · exact dbMod_tensor_of_bounded 0 a K G
      (fun q hq => hab q (Or.inl hq))
      (fun q hq => hab q (Or.inr (by omega))) hfp hK

/-- Base case: single-degree f.g. projective `G` preserves `perf R`. -/
lemma perf_tensor_singleDegree
    (K G : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ)
    (hG : ∀ q : ℤ, q ≠ a → IsZero (G.X q))
    (hfin : Module.Finite R (G.X a)) (hproj : Module.Projective R (G.X a))
    (hK : IsStrictlyBoundedFGProj K) :
    perf R (DerivedCategory.Q.obj ((tensorComplexRight G).obj K)) := by
  rcases hK with ⟨⟨c, d, hcd⟩, hKfp⟩
  let L : CochainComplex (ModuleCat.{0} R) ℤ :=
    ((tensorRight (G.X a)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  have hLperf : IsStrictlyBoundedFGProj L := by
    refine ⟨⟨c, d, fun n hn => (tensorRight (G.X a)).map_isZero (hcd n hn)⟩, fun n => ?_⟩
    have := (hKfp n).1
    have := (hKfp n).2
    change Module.Finite R (K.X n ⊗[R] G.X a) ∧ Module.Projective R (K.X n ⊗[R] G.X a)
    exact ⟨inferInstance, inferInstance⟩
  have hLmem : perf R (DerivedCategory.Q.obj L) := ⟨L, hLperf, ⟨Iso.refl _⟩⟩
  have hLshift : perf R (DerivedCategory.Q.obj (L⟦-a⟧)) := by
    have e := (DerivedCategory.Q.commShiftIso (-a)).app L
    exact (perf R).prop_of_iso e.symm ((perf R).le_shift (-a) _ hLmem)
  exact (perf R).prop_of_iso (DerivedCategory.Q.mapIso (tensorSingleDegreeIso K G a hG).symm) hLshift

/-- Induction on degree width: strictly bounded f.g. projective `G` preserves `perf R`. -/
lemma perf_tensor_of_bounded :
    ∀ (w : ℕ) (a : ℤ) (K G : CochainComplex (ModuleCat.{0} R) ℤ),
      (∀ q : ℤ, q < a → IsZero (G.X q)) →
      (∀ q : ℤ, a + (w : ℤ) < q → IsZero (G.X q)) →
      (∀ q : ℤ, Module.Finite R (G.X q) ∧ Module.Projective R (G.X q)) →
      IsStrictlyBoundedFGProj K →
      perf R (DerivedCategory.Q.obj ((tensorComplexRight G).obj K)) := by
  intro w
  induction w with
  | zero =>
    intro a K G hlt hgt hfp hK
    refine perf_tensor_singleDegree K G a (fun q hq => ?_) (hfp a).1 (hfp a).2 hK
    rcases lt_or_gt_of_ne hq with h | h
    · exact hlt q h
    · exact hgt q (by omega)
  | succ w ih =>
    intro a K G hlt hgt hfp hK
    have hSES := shortExact_tensorBrutal K G a hlt
    have hT := DerivedCategory.triangleOfSES_distinguished (C := ModuleCat.{0} R) hSES
    have hHi : perf R (DerivedCategory.Q.obj ((tensorComplexRight (brutalTruncGt G a)).obj K)) := by
      refine ih (a + 1) K (brutalTruncGt G a) ?_ ?_ (brutalTruncGt_finite_proj G a hfp) hK
      · intro q hq
        dsimp [brutalTruncGt]
        rw [if_neg (by omega)]
        exact isZero_zero _
      · intro q hq
        dsimp [brutalTruncGt]
        by_cases h1 : a < q
        · rw [if_pos h1]
          exact hgt q (by omega)
        · rw [if_neg h1]
          exact isZero_zero _
    have hLo : perf R (DerivedCategory.Q.obj ((tensorComplexRight (brutalQuotAt G a)).obj K)) := by
      refine perf_tensor_singleDegree K (brutalQuotAt G a) a ?_
        (brutalQuotAt_finite G a (hfp a).1) (brutalQuotAt_proj G a (hfp a).2) hK
      intro q hq
      dsimp [brutalQuotAt]
      rw [if_neg hq]
      exact isZero_zero _
    exact (perf R).ext_of_isTriangulatedClosed₂ _ hT hHi hLo

lemma perf_tensor_of_strictlyBoundedFGProj
    {K G : CochainComplex (ModuleCat.{0} R) ℤ}
    (hG : IsStrictlyBoundedFGProj G) (hK : IsStrictlyBoundedFGProj K) :
    perf R (DerivedCategory.Q.obj ((tensorComplexRight G).obj K)) := by
  rcases hG with ⟨⟨a, b, hab⟩, hfp⟩
  by_cases hle : a ≤ b
  · exact perf_tensor_of_bounded (b - a).toNat a K G
      (fun q hq => hab q (Or.inl hq))
      (fun q hq => hab q (Or.inr (by omega))) hfp hK
  · exact perf_tensor_of_bounded 0 a K G
      (fun q hq => hab q (Or.inl hq))
      (fun q hq => hab q (Or.inr (by omega))) hfp hK

end InductionOnG

/-! ### Section 3: Descent to `D(Mod R)`, `D^b(mod R)`, and `D_sg(R)` -/

section Descent

variable {R : Type} [CommRing R]

lemma tensorHomotopyRight_inverts_quasiIso
    {G : CochainComplex (ModuleCat.{0} R) ℤ} (hG : IsStrictlyBoundedFGProj G) :
    (HomotopyCategory.quasiIso (ModuleCat.{0} R) (ComplexShape.up ℤ)).IsInvertedBy
      (tensorHomotopyRight G ⋙ DerivedCategory.Qh) := by
  intro X Y f hf
  rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at hf
  rcases hf with ⟨Z, g, h, hT, hZ⟩
  have hTG := (tensorHomotopyRight G).map_distinguished _ hT
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
  rw [HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic] at hZ
  have hAcG : ((tensorComplexRight G).obj K).Acyclic :=
    acyclic_tensor_of_strictlyBoundedFGProj hG hZ
  have hZG : HomotopyCategory.subcategoryAcyclic (ModuleCat.{0} R)
      ((tensorHomotopyRight G).obj ((HomotopyCategory.quotient _ _).obj K)) := by
    have e := (tensorHomotopyRightFactors G).app K
    refine (HomotopyCategory.subcategoryAcyclic (ModuleCat.{0} R)).prop_of_iso e.symm ?_
    dsimp
    rwa [HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic]
  have hq : HomotopyCategory.quasiIso (ModuleCat.{0} R) (ComplexShape.up ℤ)
      ((tensorHomotopyRight G).map f) := by
    rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
    exact ⟨_, _, _, hTG, hZG⟩
  exact Localization.inverts DerivedCategory.Qh
    (HomotopyCategory.quasiIso (ModuleCat.{0} R) (ComplexShape.up ℤ)) _ hq

lemma main_part1 (R : Type) [CommRing R] [IsNoetherianRing R]
    (G : CochainComplex (ModuleCat.{0} R) ℤ) (hG : IsStrictlyBoundedFGProj G) :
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
        F_sg.mapTriangle.obj T ∈ distTriang (Dsg R)) := by
  have hInvD := tensorHomotopyRight_inverts_quasiIso hG
  let F_D : DerivedCategory (ModuleCat.{0} R) ⥤ DerivedCategory (ModuleCat.{0} R) :=
    Localization.lift (tensorHomotopyRight G ⋙ DerivedCategory.Qh) hInvD DerivedCategory.Qh
  let e_Dh : DerivedCategory.Qh ⋙ F_D ≅ tensorHomotopyRight G ⋙ DerivedCategory.Qh :=
    Localization.fac (tensorHomotopyRight G ⋙ DerivedCategory.Qh) hInvD DerivedCategory.Qh
  let : Localization.Lifting DerivedCategory.Qh
      (HomotopyCategory.quasiIso (ModuleCat.{0} R) (ComplexShape.up ℤ))
      (tensorHomotopyRight G ⋙ DerivedCategory.Qh) F_D := ⟨e_Dh⟩
  let hShiftD : F_D.CommShift ℤ :=
    Functor.commShiftOfLocalization DerivedCategory.Qh
      (HomotopyCategory.quasiIso (ModuleCat.{0} R) (ComplexShape.up ℤ)) ℤ
      (tensorHomotopyRight G ⋙ DerivedCategory.Qh) F_D
  have hCommDh : NatTrans.CommShift e_Dh.hom ℤ :=
    inferInstanceAs (NatTrans.CommShift (Localization.Lifting.iso DerivedCategory.Qh
      (HomotopyCategory.quasiIso (ModuleCat.{0} R) (ComplexShape.up ℤ))
      (tensorHomotopyRight G ⋙ DerivedCategory.Qh) F_D).hom ℤ)
  have hTriD : F_D.IsTriangulated := Functor.isTriangulated_of_precomp_iso e_Dh
  let e_D : DerivedCategory.Q ⋙ F_D ≅ tensorComplexRight G ⋙ DerivedCategory.Q :=
    Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso (ModuleCat.{0} R)).symm F_D ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ e_Dh ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (tensorHomotopyRightFactors G) DerivedCategory.Qh ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (DerivedCategory.quotientCompQhIso (ModuleCat.{0} R))
  have hCommD : NatTrans.CommShift e_D.hom ℤ := by
    refine NatTrans.CommShift.verticalComposition
      (DerivedCategory.quotientCompQhIso (ModuleCat.{0} R)).inv
      (DerivedCategory.quotientCompQhIso (ModuleCat.{0} R)).hom
      (tensorHomotopyRightFactors G).hom e_Dh.hom e_D.hom ℤ ?_
    ext K
    dsimp [e_D]
  have hPresDb : ∀ X : DbMod R, dbMod R (((dbMod R).ι ⋙ F_D).obj X) := by
    intro X
    obtain ⟨K, ⟨eK⟩⟩ : ∃ K : CochainComplex (ModuleCat.{0} R) ℤ,
        Nonempty (DerivedCategory.Q.obj K ≅ X.obj) :=
      ⟨DerivedCategory.Q.objPreimage X.obj, ⟨DerivedCategory.Q.objObjPreimageIso X.obj⟩⟩
    have hKdb : dbMod R (DerivedCategory.Q.obj K) := (dbMod R).prop_of_iso eK.symm X.2
    have hKGdb : dbMod R (DerivedCategory.Q.obj ((tensorComplexRight G).obj K)) :=
      dbMod_tensor_of_strictlyBoundedFGProj hG hKdb
    exact (dbMod R).prop_of_iso ((e_D.app K).symm ≪≫ F_D.mapIso eK) hKGdb
  let F_Db : DbMod R ⥤ DbMod R := (dbMod R).lift ((dbMod R).ι ⋙ F_D) hPresDb
  let e_Db : F_Db ⋙ (dbMod R).ι ≅ (dbMod R).ι ⋙ F_D := (dbMod R).liftCompιIso _ _
  let hShiftDb : F_Db.CommShift ℤ := inferInstance
  have hCommDb : NatTrans.CommShift e_Db.hom ℤ := inferInstance
  have hTriDb : F_Db.IsTriangulated := inferInstance
  have hPresPerf : ∀ X : DbMod R, perfInDb R X → perfInDb R (F_Db.obj X) := by
    intro X hX
    rcases hX with ⟨K, hK, ⟨eK⟩⟩
    have hKGperf : perf R (DerivedCategory.Q.obj ((tensorComplexRight G).obj K)) :=
      perf_tensor_of_strictlyBoundedFGProj hG hK
    have e1 : DerivedCategory.Q.obj ((tensorComplexRight G).obj K) ≅ F_D.obj X.obj :=
      (e_D.app K).symm ≪≫ F_D.mapIso eK
    have e2 : F_D.obj X.obj ≅ (dbMod R).ι.obj (F_Db.obj X) := (e_Db.app X).symm
    exact (perf R).prop_of_iso (e1 ≪≫ e2) hKGperf
  have hInvSg : (perfInDb R).trW.IsInvertedBy (F_Db ⋙ qSg R) := by
    intro X Y f hf
    rcases hf with ⟨Z, g, h, hT, hZ⟩
    have hTf := F_Db.map_distinguished _ hT
    have hZf : perfInDb R (F_Db.obj Z) := hPresPerf Z hZ
    have hwf : (perfInDb R).trW (F_Db.map f) := ⟨_, _, _, hTf, hZf⟩
    exact Localization.inverts (qSg R) (perfInDb R).trW _ hwf
  let F_sg : Dsg R ⥤ Dsg R := Localization.lift (F_Db ⋙ qSg R) hInvSg (qSg R)
  let e_sg : qSg R ⋙ F_sg ≅ F_Db ⋙ qSg R := Localization.fac (F_Db ⋙ qSg R) hInvSg (qSg R)
  let : Localization.Lifting (qSg R) (perfInDb R).trW (F_Db ⋙ qSg R) F_sg := ⟨e_sg⟩
  let hShiftSg : F_sg.CommShift ℤ :=
    Functor.commShiftOfLocalization (qSg R) (perfInDb R).trW ℤ (F_Db ⋙ qSg R) F_sg
  have hCommSg : NatTrans.CommShift e_sg.hom ℤ :=
    inferInstanceAs (NatTrans.CommShift (Localization.Lifting.iso (qSg R) (perfInDb R).trW
      (F_Db ⋙ qSg R) F_sg).hom ℤ)
  have : (qSg R).mapArrow.EssSurj := Localization.essSurj_mapArrow (qSg R) (perfInDb R).trW
  have hTriSg : F_sg.IsTriangulated := Functor.isTriangulated_of_precomp_iso e_sg
  exact ⟨F_D, hShiftD, e_D, F_Db, hShiftDb, e_Db, F_sg, hShiftSg, e_sg,
    hTriD, hCommD, hTriDb, hCommDb, hTriSg, hCommSg,
    fun T hT => F_sg.map_distinguished T hT⟩

end Descent

/-! ### Section 4: Non-triviality on `ℚ[X]/(X^2)` -/

section NonTriviality

/-- The generator `x = X mod (X^2)` of the maximal ideal in `DualNumbersRat = ℚ[X]/(X^2)`. -/
noncomputable def eps : DualNumbersRat :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) Polynomial.X

lemma eps_sq : eps * eps = 0 := by
  change Ideal.Quotient.mk _ Polynomial.X * Ideal.Quotient.mk _ Polynomial.X = 0
  rw [← map_mul, ← sq, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- Evaluation at `0` defines a ring homomorphism `DualNumbersRat →+* ℚ`. -/
noncomputable def evalZero : DualNumbersRat →+* ℚ :=
  Ideal.Quotient.lift (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) (Polynomial.evalRingHom 0)
    (fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      simp)

lemma evalZero_eps : evalZero eps = 0 := by
  change Polynomial.evalRingHom 0 (Polynomial.X : Polynomial ℚ) = 0
  simp

lemma evalZero_eq_zero_of_mem_maxIdeal {r : DualNumbersRat} (hr : r ∈ dualNumbersMaxIdeal) :
    evalZero r = 0 := by
  rw [dualNumbersMaxIdeal, Ideal.mem_span_singleton] at hr
  rcases hr with ⟨c, rfl⟩
  rw [map_mul]
  change evalZero eps * evalZero c = 0
  rw [evalZero_eps, zero_mul]

lemma one_not_mem_maxIdeal : (1 : DualNumbersRat) ∉ dualNumbersMaxIdeal := by
  intro h1
  have := evalZero_eq_zero_of_mem_maxIdeal h1
  rw [map_one] at this
  exact one_ne_zero this

lemma mul_eps_eq_zero_iff (r : DualNumbersRat) :
    r * eps = 0 ↔ r ∈ dualNumbersMaxIdeal := by
  constructor
  · intro hr
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    change Ideal.Quotient.mk _ p * Ideal.Quotient.mk _ Polynomial.X = 0 at hr
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hr
    rcases hr with ⟨q, hq⟩
    have hXne : (Polynomial.X : Polynomial ℚ) ≠ 0 := Polynomial.X_ne_zero
    have hp : p = Polynomial.X * q := by
      apply mul_right_cancel₀ hXne
      calc
        p * Polynomial.X = Polynomial.X ^ 2 * q := hq
        _ = Polynomial.X * q * Polynomial.X := by ring
    rw [hp, map_mul, dualNumbersMaxIdeal, Ideal.mem_span_singleton]
    exact ⟨Ideal.Quotient.mk _ q, rfl⟩
  · intro hr
    rw [dualNumbersMaxIdeal, Ideal.mem_span_singleton] at hr
    rcases hr with ⟨c, rfl⟩
    change eps * c * eps = 0
    rw [mul_comm eps c, mul_assoc, eps_sq, mul_zero]

lemma eps_mul_eq_zero_iff (r : DualNumbersRat) :
    eps * r = 0 ↔ ∃ c : DualNumbersRat, eps * c = r := by
  rw [mul_comm, mul_eps_eq_zero_iff, dualNumbersMaxIdeal, Ideal.mem_span_singleton]
  change eps ∣ r ↔ ∃ c : DualNumbersRat, eps * c = r
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩

lemma isStrictlyBoundedFGProj_unitComplex (R : Type) [CommRing R] :
    IsStrictlyBoundedFGProj (unitComplex R) := by
  refine ⟨⟨0, 0, fun n hn => HomologicalComplex.isZero_single_obj_X _ 0 _ n (by omega)⟩, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    have e := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of R R)).toLinearEquiv
    exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩
  · have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of R R) n hn
    have : Subsingleton ((unitComplex R).X n) := ModuleCat.isZero_iff_subsingleton.mp hz
    exact ⟨inferInstance, inferInstance⟩

/-- The residue module `k = R / (X)` placed as a cochain complex concentrated in degree `0`. -/
noncomputable def residueComplex : CochainComplex (ModuleCat.{0} DualNumbersRat) ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} DualNumbersRat) (ComplexShape.up ℤ) 0).obj residueModule

lemma residueComplex_mem_dbMod :
    dbMod DualNumbersRat (DerivedCategory.Q.obj residueComplex) := by
  refine ⟨fun n => ?_, 0, 0, fun n hn => ?_⟩
  · by_cases hn : n = 0
    · subst hn
      have e1 := (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} DualNumbersRat) 0).app residueComplex
      have e2 := HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 residueModule
      have hfin : Module.Finite DualNumbersRat residueModule :=
        Module.Finite.of_surjective (Submodule.mkQ dualNumbersMaxIdeal)
          (Submodule.mkQ_surjective dualNumbersMaxIdeal)
      exact Module.Finite.equiv (e1 ≪≫ e2).symm.toLinearEquiv
    · have hz := HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 residueModule n hn
      have hz' := hz.of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} DualNumbersRat) n).app residueComplex)
      have : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{0} DualNumbersRat) n).obj
          (DerivedCategory.Q.obj residueComplex)) :=
        ModuleCat.isZero_iff_subsingleton.mp hz'
      infer_instance
  · have hz := HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 residueModule n (by omega)
    exact hz.of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} DualNumbersRat) n).app residueComplex)

/-- Multiplication by `eps` as an endomorphism of `ModuleCat.of DualNumbersRat DualNumbersRat`. -/
noncomputable def mulEpsHom :
    ModuleCat.of DualNumbersRat DualNumbersRat ⟶ ModuleCat.of DualNumbersRat DualNumbersRat :=
  ModuleCat.ofHom (LinearMap.mulLeft DualNumbersRat eps)

lemma mulEpsHom_comp_mulEpsHom : mulEpsHom ≫ mulEpsHom = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change eps * (eps * r) = 0
  rw [← mul_assoc, eps_sq, zero_mul]

/-- Quotient map `DualNumbersRat ⟶ residueModule`. -/
noncomputable def mkQHom :
    ModuleCat.of DualNumbersRat DualNumbersRat ⟶ residueModule :=
  ModuleCat.ofHom (Submodule.mkQ dualNumbersMaxIdeal)

lemma mulEpsHom_comp_mkQ : mulEpsHom ≫ mkQHom = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change Submodule.mkQ dualNumbersMaxIdeal (eps * r) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, dualNumbersMaxIdeal,
    Ideal.mem_span_singleton]
  exact ⟨r, rfl⟩

/-- The 2-periodic free resolution `... -> R -(·x)-> R -(·x)-> R -> 0` of `k = R/(x)`
over `R = ℚ[X]/(X^2)`. -/
noncomputable def periodicRes : CochainComplex (ModuleCat.{0} DualNumbersRat) ℤ where
  X n := if n ≤ 0 then ModuleCat.of DualNumbersRat DualNumbersRat else 0
  d i j :=
    if hi : i ≤ 0 then
      if hj : j ≤ 0 then
        if i + 1 = j then
          eqToHom (if_pos hi) ≫ mulEpsHom ≫ eqToHom (if_pos hj).symm
        else 0
      else 0
    else 0
  shape i j hij := by
    have hne : i + 1 ≠ j := hij
    by_cases hi : i ≤ 0
    · by_cases hj : j ≤ 0
      · rw [dif_pos hi, dif_pos hj, if_neg hne]
      · rw [dif_pos hi, dif_neg hj]
    · rw [dif_neg hi]
  d_comp_d' i j k hij hjk := by
    have hij' : i + 1 = j := hij
    have hjk' : j + 1 = k := hjk
    by_cases hi : i ≤ 0
    · by_cases hj : j ≤ 0
      · by_cases hk : k ≤ 0
        · rw [dif_pos hi, dif_pos hj, if_pos hij', dif_pos hj, dif_pos hk, if_pos hjk']
          rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp, reassoc_of% mulEpsHom_comp_mulEpsHom, zero_comp, comp_zero]
        · rw [dif_pos hi, dif_pos hj, if_pos hij', dif_pos hj, dif_neg hk, comp_zero]
      · rw [dif_pos hi, dif_neg hj, dif_neg hj, comp_zero]
    · rw [dif_neg hi, zero_comp]

noncomputable def periodicResXIso (n : ℤ) (hn : n ≤ 0) :
    periodicRes.X n ≅ ModuleCat.of DualNumbersRat DualNumbersRat :=
  eqToIso (by
    change (if n ≤ 0 then ModuleCat.of DualNumbersRat DualNumbersRat else 0) = _
    rw [if_pos hn])

lemma periodicRes_d_eq (i j : ℤ) (hi : i ≤ 0) (hj : j ≤ 0) (hij : i + 1 = j) :
    periodicRes.d i j = (periodicResXIso i hi).hom ≫ mulEpsHom ≫ (periodicResXIso j hj).inv := by
  change (if hi' : i ≤ 0 then if hj' : j ≤ 0 then if i + 1 = j then
      eqToHom (if_pos hi') ≫ mulEpsHom ≫ eqToHom (if_pos hj').symm
    else 0 else 0 else 0) = _
  rw [dif_pos hi, dif_pos hj, if_pos hij]
  rfl

/-- The augmentation map `periodicRes ⟶ residueComplex`. -/
noncomputable def periodicResAug : periodicRes ⟶ residueComplex where
  f n :=
    if hn : n = 0 then
      (periodicResXIso n (by omega)).hom ≫ mkQHom ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 residueModule).inv ≫
        (residueComplex.XIsoOfEq hn.symm).hom
    else 0
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    change (if hn : i = 0 then _ else 0) ≫ residueComplex.d i j =
      periodicRes.d i j ≫ (if hn : j = 0 then _ else 0)
    have hresd : residueComplex.d i j = 0 :=
      HomologicalComplex.single_obj_d (ComplexShape.up ℤ) 0 residueModule i j
    rw [hresd, comp_zero]
    by_cases hj : j = 0
    · subst hj
      have hi : i = -1 := by omega
      subst hi
      rw [dif_pos rfl, periodicRes_d_eq (-1) 0 (by omega) (by omega) (by omega)]
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        reassoc_of% mulEpsHom_comp_mkQ, zero_comp, comp_zero]
    · rw [dif_neg hj, comp_zero]

lemma isKProjective_periodicRes : periodicRes.IsKProjective := by
  have : periodicRes.IsStrictlyLE 0 :=
    (periodicRes.isStrictlyLE_iff 0).mpr fun n hn => by
      dsimp [periodicRes]
      rw [if_neg (by omega)]
      exact isZero_zero _
  have : ∀ n : ℤ, Projective (periodicRes.X n) := fun n => by
    by_cases hn : n ≤ 0
    · have e : periodicRes.X n ≅ ModuleCat.of DualNumbersRat DualNumbersRat :=
        periodicResXIso n hn
      have : Projective (ModuleCat.of DualNumbersRat DualNumbersRat) :=
        ModuleCat.projective_of_categoryTheory_projective
          (P := ModuleCat.of DualNumbersRat DualNumbersRat)
      exact Projective.of_iso e.symm inferInstance
    · have hz : IsZero (periodicRes.X n) := by
        dsimp [periodicRes]; rw [if_neg hn]; exact isZero_zero _
      have : Subsingleton (periodicRes.X n) := ModuleCat.isZero_iff_subsingleton.mp hz
      exact ModuleCat.projective_of_categoryTheory_projective (P := periodicRes.X n)
  exact CochainComplex.isKProjective_of_projective periodicRes 0

lemma quasiIso_periodicResAug : QuasiIso periodicResAug := by
  rw [quasiIso_iff]
  intro n
  by_cases hn0 : n = 0
  · subst hn0
    rw [quasiIsoAt_iff' periodicResAug (-1) 0 1 (by simp) (by simp)]
    let S₁ : ShortComplex (ModuleCat.{0} DualNumbersRat) := periodicRes.sc' (-1) 0 1
    let S₂ : ShortComplex (ModuleCat.{0} DualNumbersRat) := residueComplex.sc' (-1) 0 1
    let φ : S₁ ⟶ S₂ :=
      (HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} DualNumbersRat)
        (ComplexShape.up ℤ) (-1) 0 1).map periodicResAug
    have hS₁g : S₁.g = 0 := by
      change periodicRes.d 0 1 = 0
      dsimp only [periodicRes]
      rw [dif_pos (by omega), dif_neg (by omega)]
      rfl
    have hS₂f : S₂.f = 0 :=
      HomologicalComplex.single_obj_d (ComplexShape.up ℤ) 0 residueModule (-1) 0
    have hS₂g : S₂.g = 0 :=
      HomologicalComplex.single_obj_d (ComplexShape.up ℤ) 0 residueModule 0 1
    have h0le : (0 : ℤ) ≤ 0 := by omega
    have hm1le : (-1 : ℤ) ≤ 0 := by omega
    let eP0 : S₁.X₂ ≅ ModuleCat.of DualNumbersRat DualNumbersRat :=
      periodicResXIso 0 h0le
    let ePm1 : S₁.X₁ ≅ ModuleCat.of DualNumbersRat DualNumbersRat :=
      periodicResXIso (-1) hm1le
    let eR0 : S₂.X₂ ≅ residueModule :=
      HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 residueModule
    have hS₁f : S₁.f = ePm1.hom ≫ mulEpsHom ≫ eP0.inv := by
      change periodicRes.d (-1) 0 = _
      exact periodicRes_d_eq (-1) 0 hm1le h0le rfl
    have hφ2 : φ.τ₂ = eP0.hom ≫ mkQHom ≫ eR0.inv := by
      change periodicResAug.f 0 = _
      dsimp only [periodicResAug]
      rw [dif_pos rfl, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
      erw [Category.comp_id]
      rfl
    have hπ₁_zero : S₁.f ≫ eP0.hom ≫ mkQHom = 0 := by
      rw [hS₁f, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, mulEpsHom_comp_mkQ, comp_zero]
    have hl₁ : (KernelFork.IsLimit.ofId S₁.g hS₁g).lift (KernelFork.ofι S₁.f S₁.zero) = S₁.f := by
      have := (KernelFork.IsLimit.ofId S₁.g hS₁g).fac (KernelFork.ofι S₁.f S₁.zero)
        WalkingParallelPair.zero
      simpa using this
    have hl₂ : (KernelFork.IsLimit.ofId S₂.g hS₂g).lift (KernelFork.ofι S₂.f S₂.zero) = 0 := by
      have := (KernelFork.IsLimit.ofId S₂.g hS₂g).fac (KernelFork.ofι S₂.f S₂.zero)
        WalkingParallelPair.zero
      simpa [hS₂f] using this
    let h₁ : S₁.LeftHomologyData :=
      { K := S₁.X₂
        H := residueModule
        i := 𝟙 S₁.X₂
        π := eP0.hom ≫ mkQHom
        wi := by rw [Category.id_comp, hS₁g]
        hi := KernelFork.IsLimit.ofId _ hS₁g
        wπ := by
          rw [hl₁]
          exact hπ₁_zero
        hπ := CokernelCofork.IsColimit.ofπ _ _
          (fun {T} t ht => by
            rw [hl₁] at ht
            refine ModuleCat.ofHom (Submodule.liftQ dualNumbersMaxIdeal (eP0.inv ≫ t).hom ?_)
            intro r hr
            rw [dualNumbersMaxIdeal, Ideal.mem_span_singleton] at hr
            rcases hr with ⟨c, rfl⟩
            change (eP0.inv ≫ t) (eps * c) = 0
            have htc := congr_arg (fun m => m (ePm1.inv c)) ht
            rw [hS₁f] at htc
            simpa [mulEpsHom, LinearMap.mulLeft_apply] using htc)
          (fun {T} t ht => by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro x
            change (eP0.inv ≫ t) (eP0.hom x) = t x
            change (eP0.hom ≫ eP0.inv ≫ t) x = t x
            rw [Iso.hom_inv_id_assoc])
          (fun {T} t ht m hm => by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro y
            obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective dualNumbersMaxIdeal y
            have hm' : mkQHom ≫ m = eP0.inv ≫ t := by
              rw [← Iso.inv_hom_id_assoc eP0 (mkQHom ≫ m), ← Category.assoc eP0.hom, hm]
            exact congr_arg (fun f => f r) hm') }
    let h₂ : S₂.LeftHomologyData :=
      { K := S₂.X₂
        H := residueModule
        i := 𝟙 S₂.X₂
        π := eR0.hom
        wi := by rw [Category.id_comp, hS₂g]
        hi := KernelFork.IsLimit.ofId _ hS₂g
        wπ := by
          rw [hl₂, zero_comp]
        hπ := CokernelCofork.IsColimit.ofπ _ _
          (fun {T} t _ => eR0.inv ≫ t)
          (fun {T} t _ => by rw [Iso.hom_inv_id_assoc])
          (fun {T} t _ m hm => by
            rw [← cancel_epi eR0.hom, hm, Iso.hom_inv_id_assoc]) }
    let ψ : ShortComplex.LeftHomologyMapData φ h₁ h₂ :=
      { φK := φ.τ₂
        φH := 𝟙 residueModule
        commi := by simp [h₁, h₂]
        commf' := by
          have h1 : h₁.f' = S₁.f := by
            have := h₁.f'_i
            change h₁.f' ≫ 𝟙 S₁.X₂ = S₁.f at this
            rwa [Category.comp_id] at this
          have h2 : h₂.f' = S₂.f := by
            have := h₂.f'_i
            change h₂.f' ≫ 𝟙 S₂.X₂ = S₂.f at this
            rwa [Category.comp_id] at this
          rw [h1, h2, φ.comm₁₂]
        commπ := by
          dsimp [h₁, h₂]
          rw [Category.comp_id, hφ2, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] }
    exact ψ.quasiIso_iff.mpr inferInstance
  · have hRes : residueComplex.ExactAt n :=
      HomologicalComplex.exactAt_single_obj (ComplexShape.up ℤ) 0 residueModule n hn0
    have hPer : periodicRes.ExactAt n := by
      by_cases hpos : 0 < n
      · refine ShortComplex.exact_of_isZero_X₂ _ ?_
        change IsZero (if n ≤ 0 then ModuleCat.of DualNumbersRat DualNumbersRat else 0)
        rw [if_neg (by omega)]
        exact isZero_zero _
      · have hneg : n < 0 := by omega
        rw [HomologicalComplex.exactAt_iff' periodicRes (n - 1) n (n + 1) (by simp) (by simp)]
        rw [ShortComplex.moduleCat_exact_iff]
        let S : ShortComplex (ModuleCat.{0} DualNumbersRat) := periodicRes.sc' (n - 1) n (n + 1)
        intro x hx
        have hnle : n ≤ 0 := by omega
        have hn1le : n - 1 ≤ 0 := by omega
        have hn2le : n + 1 ≤ 0 := by omega
        let eN : S.X₂ ≅ ModuleCat.of DualNumbersRat DualNumbersRat := periodicResXIso n hnle
        let eN1 : S.X₁ ≅ ModuleCat.of DualNumbersRat DualNumbersRat := periodicResXIso (n - 1) hn1le
        let eN2 : S.X₃ ≅ ModuleCat.of DualNumbersRat DualNumbersRat := periodicResXIso (n + 1) hn2le
        have hdn : S.g = eN.hom ≫ mulEpsHom ≫ eN2.inv :=
          periodicRes_d_eq n (n + 1) hnle hn2le (by omega)
        have hdn1 : S.f = eN1.hom ≫ mulEpsHom ≫ eN.inv :=
          periodicRes_d_eq (n - 1) n hn1le hnle (by omega)
        let xR : DualNumbersRat := eN.hom x
        have hmul : eps * xR = 0 := by
          have hx' : eN2.hom (S.g x) = eN2.hom 0 := congr_arg eN2.hom hx
          rw [hdn, map_zero] at hx'
          have hcomp : (eN.hom ≫ mulEpsHom ≫ eN2.inv) ≫ eN2.hom = eN.hom ≫ mulEpsHom := by
            rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          have hx'' : (eN.hom ≫ mulEpsHom) x = 0 := by
            rw [← hcomp]
            exact hx'
          exact hx''
        obtain ⟨c, hc⟩ := (eps_mul_eq_zero_iff xR).mp hmul
        refine ⟨eN1.inv c, ?_⟩
        apply (ConcreteCategory.bijective_of_isIso eN.hom).1
        have hcomp : eN1.inv ≫ (eN1.hom ≫ mulEpsHom ≫ eN.inv) ≫ eN.hom = mulEpsHom := by
          rw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        have hval : eN.hom (S.f (eN1.inv c)) = mulEpsHom c := by
          rw [hdn1]
          change (eN1.inv ≫ (eN1.hom ≫ mulEpsHom ≫ eN.inv) ≫ eN.hom) c = mulEpsHom c
          rw [hcomp]
        change eN.hom (S.f (eN1.inv c)) = eN.hom x
        rw [hval]
        exact hc
    exact (quasiIsoAt_iff_exactAt' periodicResAug n hRes).mpr hPer

/-- For every `m : ℕ`, there is a nonzero morphism `Q(periodicRes) ⟶ Q(residueComplex)⟦m⟧`
in `DerivedCategory (ModuleCat DualNumbersRat)`. -/
lemma exists_nonzero_shifted_hom_periodicRes (m : ℕ) :
    ∃ ψ : periodicRes ⟶ residueComplex⟦(m : ℤ)⟧, DerivedCategory.Q.map ψ ≠ 0 := by
  let ψ : periodicRes ⟶ residueComplex⟦(m : ℤ)⟧ :=
    { f := fun n =>
        if hn : n = -(m : ℤ) then
          (periodicResXIso n (by omega)).hom ≫ mkQHom ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 residueModule).inv ≫
            (residueComplex.XIsoOfEq (by omega : 0 = n + (m : ℤ))).hom
        else 0
      comm' := fun i j hij => by
        have hij' : i + 1 = j := hij
        have hd_zero : (residueComplex⟦(m : ℤ)⟧).d i j = 0 := by
          change (m : ℤ).negOnePow • residueComplex.d (i + (m : ℤ)) (j + (m : ℤ)) = 0
          dsimp only [residueComplex]
          rw [HomologicalComplex.single_obj_d]
          exact smul_zero _
        rw [hd_zero, comp_zero]
        by_cases hj : j = -(m : ℤ)
        · rw [dif_pos hj]
          have hi : i ≤ 0 := by omega
          have hjle : j ≤ 0 := by omega
          rw [periodicRes_d_eq i j hi hjle hij', Category.assoc, Category.assoc,
            Iso.inv_hom_id_assoc, reassoc_of% mulEpsHom_comp_mkQ, zero_comp, comp_zero]
        · rw [dif_neg hj, comp_zero] }
  refine ⟨ψ, fun hQzero => ?_⟩
  have : periodicRes.IsKProjective := isKProjective_periodicRes
  have hQh0 : DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map ψ) = 0 := by
    have hnat := DerivedCategory.quotientCompQhIso_hom_naturality ψ
    rw [hQzero, comp_zero] at hnat
    exact (cancel_mono ((DerivedCategory.quotientCompQhIso _).hom.app _)).mp (by simpa using hnat)
  have hK0 : (HomotopyCategory.quotient (ModuleCat.{0} DualNumbersRat) (ComplexShape.up ℤ)).map ψ = 0 := by
    apply (CochainComplex.IsKProjective.Qh_map_bijective periodicRes _).1
    rw [hQh0, Functor.map_zero]
  obtain ⟨H⟩ := (HomotopyCategory.quotient_map_eq_zero_iff ψ).mp hK0
  have hcomm := H.comm (-(m : ℤ))
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (-(m : ℤ)) (-(m : ℤ) + 1) by simp),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-(m : ℤ) - 1) (-(m : ℤ)) by simp)] at hcomm
  have hd_tgt : (residueComplex⟦(m : ℤ)⟧).d (-(m : ℤ) - 1) (-(m : ℤ)) = 0 := by
    change (m : ℤ).negOnePow • residueComplex.d (-(m : ℤ) - 1 + (m : ℤ)) (-(m : ℤ) + (m : ℤ)) = 0
    dsimp only [residueComplex]
    rw [HomologicalComplex.single_obj_d]
    exact smul_zero _
  rw [hd_tgt, comp_zero, add_zero, HomologicalComplex.zero_f, add_zero] at hcomm
  let eSrc : periodicRes.X (-(m : ℤ)) ≅ ModuleCat.of DualNumbersRat DualNumbersRat :=
    periodicResXIso (-(m : ℤ)) (by omega)
  let eTgt : (residueComplex⟦(m : ℤ)⟧).X (-(m : ℤ)) ≅ residueModule :=
    (residueComplex.XIsoOfEq (by omega : 0 = -(m : ℤ) + (m : ℤ))).symm ≪≫
      HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 residueModule
  have hval := congr_arg (fun f => eTgt.hom (f (eSrc.inv (1 : DualNumbersRat)))) hcomm
  have hlhs_mor : eSrc.inv ≫ ψ.f (-(m : ℤ)) ≫ eTgt.hom = mkQHom := by
    change eSrc.inv ≫ (if hn : -(m : ℤ) = -(m : ℤ) then _ else 0) ≫ eTgt.hom = mkQHom
    rw [dif_pos rfl]
    dsimp only [eSrc, eTgt]
    erw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hlhs : eTgt.hom (ψ.f (-(m : ℤ)) (eSrc.inv (1 : DualNumbersRat))) =
      Submodule.Quotient.mk (1 : DualNumbersRat) := by
    have h1 := congr_arg (fun f => f (1 : DualNumbersRat)) hlhs_mor
    exact h1
  have hrhs : eTgt.hom
      ((periodicRes.d (-(m : ℤ)) (-(m : ℤ) + 1) ≫ H.hom (-(m : ℤ) + 1) (-(m : ℤ)))
        (eSrc.inv (1 : DualNumbersRat))) = 0 := by
    by_cases hm : m = 0
    · subst hm
      have hd0 : periodicRes.d (-(0 : ℕ) : ℤ) ((-(0 : ℕ) : ℤ) + 1) = 0 := by
        dsimp only [periodicRes]
        rw [dif_pos (by omega), dif_neg (by omega)]
        rfl
      rw [hd0, zero_comp]
      change eTgt.hom 0 = 0
      exact map_zero _
    · have hm1 : -(m : ℤ) + 1 ≤ 0 := by omega
      let eNext : periodicRes.X (-(m : ℤ) + 1) ≅ ModuleCat.of DualNumbersRat DualNumbersRat :=
        periodicResXIso (-(m : ℤ) + 1) hm1
      have hd1 : periodicRes.d (-(m : ℤ)) (-(m : ℤ) + 1) (eSrc.inv (1 : DualNumbersRat)) =
          eps • eNext.inv (1 : DualNumbersRat) := by
        have hdeq : periodicRes.d (-(m : ℤ)) (-(m : ℤ) + 1) =
            eSrc.hom ≫ mulEpsHom ≫ eNext.inv :=
          periodicRes_d_eq (-(m : ℤ)) (-(m : ℤ) + 1) (by omega) hm1 (by omega)
        rw [hdeq]
        change eNext.inv (eps * (eSrc.hom (eSrc.inv (1 : DualNumbersRat)))) = _
        have hinv : eSrc.hom (eSrc.inv (1 : DualNumbersRat)) = (1 : DualNumbersRat) := by
          change (eSrc.inv ≫ eSrc.hom) (1 : DualNumbersRat) = 1
          rw [Iso.inv_hom_id]
          rfl
        rw [hinv, ← smul_eq_mul, map_smul]
      rw [ConcreteCategory.comp_apply, hd1, map_smul, map_smul]
      have hkill : ∀ y : residueModule, eps • y = 0 := by
        intro y
        obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective dualNumbersMaxIdeal y
        change Submodule.Quotient.mk (eps * r) = (0 : DualNumbersRat ⧸ dualNumbersMaxIdeal)
        rw [Submodule.Quotient.mk_eq_zero, dualNumbersMaxIdeal, Ideal.mem_span_singleton]
        exact ⟨r, rfl⟩
      exact hkill _
  rw [hlhs, hrhs] at hval
  change Submodule.Quotient.mk (1 : DualNumbersRat) = (0 : DualNumbersRat ⧸ dualNumbersMaxIdeal) at hval
  rw [Submodule.Quotient.mk_eq_zero] at hval
  exact one_not_mem_maxIdeal hval

/-- `residueComplex` is not zero in `D_sg(DualNumbersRat)`. -/
lemma not_isZero_residue_in_Dsg :
    ¬ IsZero ((qSg DualNumbersRat).obj
      (⟨DerivedCategory.Q.obj residueComplex, residueComplex_mem_dbMod⟩ : DbMod DualNumbersRat)) := by
  let X : DbMod DualNumbersRat :=
    ⟨DerivedCategory.Q.obj residueComplex, residueComplex_mem_dbMod⟩
  intro hZ
  have heq : (qSg DualNumbersRat).map (𝟙 X) = (qSg DualNumbersRat).map 0 := by
    rw [Functor.map_zero]
    exact hZ.eq_of_src _ _
  rw [MorphismProperty.map_eq_iff_postcomp (qSg DualNumbersRat) (perfInDb DualNumbersRat).trW] at heq
  rcases heq with ⟨Y, s, hs, hfac⟩
  rw [Category.id_comp, zero_comp] at hfac
  subst hfac
  rcases hs with ⟨Z, g, h, hT, hZperf⟩
  let TD := (dbMod DualNumbersRat).ι.mapTriangle.obj (Triangle.mk (0 : X ⟶ Y) g h)
  have hTD : TD ∈ distTriang (DerivedCategory (ModuleCat.{0} DualNumbersRat)) :=
    (dbMod DualNumbersRat).ι.map_distinguished _ hT
  have hrot2 : TD.rotate.rotate ∈ distTriang (DerivedCategory (ModuleCat.{0} DualNumbersRat)) :=
    rot_of_distTriang _ (rot_of_distTriang _ hTD)
  have hzero_comp : 𝟙 (X.obj⟦(1 : ℤ)⟧) ≫ TD.rotate.rotate.mor₂ = 0 := by
    change 𝟙 (X.obj⟦(1 : ℤ)⟧) ≫ (-(((dbMod DualNumbersRat).ι.map (0 : X ⟶ Y))⟦(1 : ℤ)⟧')) = 0
    rw [Functor.map_zero, Functor.map_zero, neg_zero, comp_zero]
  obtain ⟨σ, hσ⟩ := Triangle.coyoneda_exact₂ _ hrot2 (𝟙 (X.obj⟦(1 : ℤ)⟧)) hzero_comp
  let σ' : (DerivedCategory.Q.obj residueComplex)⟦(1 : ℤ)⟧ ⟶ (dbMod DualNumbersRat).ι.obj Z := σ
  let mor3 : (dbMod DualNumbersRat).ι.obj Z ⟶ (DerivedCategory.Q.obj residueComplex)⟦(1 : ℤ)⟧ :=
    TD.mor₃
  have hsplit : σ' ≫ mor3 = 𝟙 ((DerivedCategory.Q.obj residueComplex)⟦(1 : ℤ)⟧) := hσ.symm
  rcases hZperf with ⟨P, ⟨⟨a, b, hab⟩, hPfp⟩, ⟨eP⟩⟩
  have : P.IsStrictlyLE b := (P.isStrictlyLE_iff b).mpr fun n hn => hab n (Or.inr hn)
  have : ∀ n : ℤ, Projective (P.X n) := fun n => by
    have := (hPfp n).2
    infer_instance
  have : P.IsKProjective := CochainComplex.isKProjective_of_projective P b
  let m : ℕ := Int.toNat (1 - a)
  obtain ⟨ψ, hψne⟩ := exists_nonzero_shifted_hom_periodicRes m
  have : QuasiIso periodicResAug := quasiIso_periodicResAug
  have : IsIso (DerivedCategory.Q.map periodicResAug) := inferInstance
  let eShiftM : DerivedCategory.Q.obj (residueComplex⟦(m : ℤ)⟧) ≅
      (DerivedCategory.Q.obj residueComplex)⟦(m : ℤ)⟧ :=
    ((DerivedCategory.Q (C := ModuleCat.{0} DualNumbersRat)).commShiftIso (m : ℤ)).app
      residueComplex
  let α : DerivedCategory.Q.obj residueComplex ⟶
      (DerivedCategory.Q.obj residueComplex)⟦(m : ℤ)⟧ :=
    inv (DerivedCategory.Q.map periodicResAug) ≫ DerivedCategory.Q.map ψ ≫ eShiftM.hom
  have hαne : α ≠ 0 := by
    intro hα0
    apply hψne
    have h1 : DerivedCategory.Q.map ψ ≫ eShiftM.hom = 0 := by
      have := congr_arg (fun f => DerivedCategory.Q.map periodicResAug ≫ f) hα0
      simpa [α] using this
    exact (cancel_mono eShiftM.hom).mp (by simpa using h1)
  let β : (DerivedCategory.Q.obj residueComplex)⟦(1 : ℤ)⟧ ⟶
      DerivedCategory.Q.obj (residueComplex⟦(m : ℤ) + 1⟧) :=
    α⟦(1 : ℤ)⟧' ≫
      ((shiftFunctorAdd (DerivedCategory (ModuleCat.{0} DualNumbersRat)) (m : ℤ) 1).inv.app
        (DerivedCategory.Q.obj residueComplex)) ≫
      (DerivedCategory.Q.commShiftIso ((m : ℤ) + 1)).inv.app residueComplex
  have hPzero : ∀ u : DerivedCategory.Q.obj P ⟶
      DerivedCategory.Q.obj (residueComplex⟦(m : ℤ) + 1⟧), u = 0 := by
    intro u
    let uh : DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj P) ⟶
        DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj (residueComplex⟦(m : ℤ) + 1⟧)) :=
      (DerivedCategory.quotientCompQhIso _).hom.app P ≫ u ≫
        (DerivedCategory.quotientCompQhIso _).inv.app _
    obtain ⟨fh, hfh⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P _).surjective uh
    obtain ⟨f, hf⟩ := (HomotopyCategory.quotient _ _).map_surjective fh
    have hf0 : f = 0 := by
      apply HomologicalComplex.hom_ext
      intro n
      by_cases hn : n + ((m : ℤ) + 1) = 0
      · have hna : n < a := by omega
        exact (hab n (Or.inl hna)).eq_of_src _ _
      · have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
          residueModule (n + ((m : ℤ) + 1)) hn
        exact hz.eq_of_tgt _ _
    have hQf0 : DerivedCategory.Q.map f = 0 := by rw [hf0, Functor.map_zero]
    have hnat := DerivedCategory.quotientCompQhIso_hom_naturality f
    rw [hf, hfh, hQf0, comp_zero] at hnat
    dsimp [uh] at hnat
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] at hnat
    exact (cancel_epi ((DerivedCategory.quotientCompQhIso _).hom.app P)).mp (by simpa using hnat)
  have hβ0 : β = 0 := by
    have hfacβ : β = (σ' ≫ eP.inv) ≫ (eP.hom ≫ mor3 ≫ β) := by
      rw [Category.assoc, ← Category.assoc eP.inv eP.hom, Iso.inv_hom_id, Category.id_comp,
        ← Category.assoc σ', hsplit, Category.id_comp]
    rw [hfacβ, hPzero (eP.hom ≫ mor3 ≫ β), comp_zero]
  have hαshift0 : α⟦(1 : ℤ)⟧' = 0 := by
    have h1 := congr_arg
      (fun f => f ≫ (DerivedCategory.Q.commShiftIso ((m : ℤ) + 1)).hom.app residueComplex ≫
        (shiftFunctorAdd (DerivedCategory (ModuleCat.{0} DualNumbersRat)) (m : ℤ) 1).hom.app
          (DerivedCategory.Q.obj residueComplex))
      hβ0
    simpa [β] using h1
  have hα0 : α = 0 := (shiftFunctor (DerivedCategory (ModuleCat.{0} DualNumbersRat)) (1 : ℤ)).map_injective
    (by rw [hαshift0, Functor.map_zero])
  exact hαne hα0

lemma main_part2 :
    IsStrictlyBoundedFGProj (unitComplex DualNumbersRat) ∧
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
        ¬ IsZero (F_sg.obj ((qSg DualNumbersRat).obj X)) := by
  refine ⟨isStrictlyBoundedFGProj_unitComplex DualNumbersRat, ?_⟩
  let X : DbMod DualNumbersRat :=
    ⟨DerivedCategory.Q.obj residueComplex, residueComplex_mem_dbMod⟩
  refine ⟨X, ⟨Iso.refl _⟩, not_isZero_residue_in_Dsg, ?_⟩
  rintro F_D F_Db F_sg ⟨e_D⟩ ⟨e_Db⟩ ⟨e_sg⟩ hZ
  have eUnitor : (tensorComplexRight (unitComplex DualNumbersRat)).obj residueComplex ≅ residueComplex :=
    HomologicalComplex.rightUnitor residueComplex
  have eDbObj : (dbMod DualNumbersRat).ι.obj (F_Db.obj X) ≅ (dbMod DualNumbersRat).ι.obj X :=
    e_Db.app X ≪≫ e_D.app residueComplex ≪≫ DerivedCategory.Q.mapIso eUnitor
  have eX : F_Db.obj X ≅ X := (dbMod DualNumbersRat).fullyFaithfulι.preimageIso eDbObj
  have eSg : F_sg.obj ((qSg DualNumbersRat).obj X) ≅ (qSg DualNumbersRat).obj X :=
    e_sg.app X ≪≫ (qSg DualNumbersRat).mapIso eX
  exact not_isZero_residue_in_Dsg (hZ.of_iso eSg.symm)

end NonTriviality

end Mo479363Proof

theorem OMA.solution : type_of% @OMA.S_mo_479363.main :=
  ⟨Mo479363Proof.main_part1, Mo479363Proof.main_part2⟩
