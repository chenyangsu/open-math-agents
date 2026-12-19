import Mathlib

/-!
# Can Rep(G) tell us whether G is discrete?

Source: https://mathoverflow.net/questions/457815
Posed by Andre Henriques.
Formalized by @chenyangsu.

Given a Hausdorff locally compact topological group `G`, let `Rep(G)` be its symmetric monoidal
dagger-category of strongly continuous unitary representations on complex Hilbert spaces, with
`G`-equivariant bounded linear maps as morphisms, the completed Hilbert space tensor product as
the symmetric monoidal product, and the Hilbert-space adjoint as the dagger operation.

The question asks whether there exists a property of symmetric monoidal dagger-categories
(invariant under equivalence of symmetric monoidal dagger-categories) that holds for `Rep(G)`
if and only if `G` is discrete.
-/

namespace OMA.S_mo_457815

open scoped TensorProduct CategoryTheory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.BraidedCategory

universe u v

/-- A dagger category: a category equipped with an involutive contravariant identity-on-objects
endofunctor `dagger`. -/
class DaggerCategory (C : Type u) [CategoryTheory.Category.{v} C] where
  dagger : ∀ {X Y : C}, (X ⟶ Y) → (Y ⟶ X)
  dagger_id : ∀ X : C, dagger (𝟙 X) = 𝟙 X
  dagger_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    dagger (f ≫ g) = dagger g ≫ dagger f
  dagger_dagger : ∀ {X Y : C} (f : X ⟶ Y), dagger (dagger f) = f

/-- A symmetric monoidal dagger category: a symmetric monoidal category with a dagger structure
compatible with the tensor product and for which the structural isomorphisms are unitary. -/
class SymmetricMonoidalDaggerCategory (C : Type u)
    [CategoryTheory.Category.{v} C]
    [CategoryTheory.MonoidalCategory C]
    [CategoryTheory.SymmetricCategory C]
    [DaggerCategory C] : Prop where
  dagger_tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
    DaggerCategory.dagger (f ⊗ₘ g) = DaggerCategory.dagger f ⊗ₘ DaggerCategory.dagger g
  dagger_associator : ∀ X Y Z : C,
    DaggerCategory.dagger (α_ X Y Z).hom = (α_ X Y Z).inv
  dagger_leftUnitor : ∀ X : C,
    DaggerCategory.dagger (λ_ X).hom = (λ_ X).inv
  dagger_rightUnitor : ∀ X : C,
    DaggerCategory.dagger (ρ_ X).hom = (ρ_ X).inv
  dagger_braiding : ∀ X Y : C,
    DaggerCategory.dagger (β_ X Y).hom = (β_ X Y).inv

/-- A bundled symmetric monoidal dagger category. -/
structure SymMonDaggerCat.{v', u'} where
  Obj : Type u'
  cat : CategoryTheory.Category.{v'} Obj
  mon : @CategoryTheory.MonoidalCategory Obj cat
  sym : @CategoryTheory.SymmetricCategory Obj cat mon
  dag : @DaggerCategory Obj cat
  smd : @SymmetricMonoidalDaggerCategory Obj cat mon sym dag

instance (C : SymMonDaggerCat.{v, u}) : CategoryTheory.Category.{v} C.Obj := C.cat
instance (C : SymMonDaggerCat.{v, u}) : CategoryTheory.MonoidalCategory C.Obj := C.mon
instance (C : SymMonDaggerCat.{v, u}) : CategoryTheory.SymmetricCategory C.Obj := C.sym
instance (C : SymMonDaggerCat.{v, u}) : DaggerCategory C.Obj := C.dag
instance (C : SymMonDaggerCat.{v, u}) : SymmetricMonoidalDaggerCategory C.Obj := C.smd

/-- A symmetric monoidal dagger equivalence between two symmetric monoidal dagger categories:
an equivalence of categories whose functor is a strong symmetric monoidal dagger functor with
unitary monoidal structure maps and unitary unit and counit natural isomorphisms. -/
structure SymMonDaggerEquiv (C D : SymMonDaggerCat.{v, u}) where
  equiv : C.Obj ≌ D.Obj
  functorBraided : equiv.functor.Braided
  functor_dagger : ∀ {X Y : C.Obj} (f : X ⟶ Y),
    equiv.functor.map (DaggerCategory.dagger f) =
      DaggerCategory.dagger (equiv.functor.map f)
  dagger_μ : ∀ X Y : C.Obj,
    DaggerCategory.dagger
      (@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ equiv.functor
        functorBraided.toMonoidal.toLaxMonoidal X Y) =
      @CategoryTheory.Functor.OplaxMonoidal.δ _ _ _ _ _ _ equiv.functor
        functorBraided.toMonoidal.toOplaxMonoidal X Y
  dagger_ε :
    DaggerCategory.dagger
      (@CategoryTheory.Functor.LaxMonoidal.ε _ _ _ _ _ _ equiv.functor
        functorBraided.toMonoidal.toLaxMonoidal) =
      @CategoryTheory.Functor.OplaxMonoidal.η _ _ _ _ _ _ equiv.functor
        functorBraided.toMonoidal.toOplaxMonoidal
  dagger_unitIso : ∀ X : C.Obj,
    DaggerCategory.dagger (equiv.unitIso.app X).hom = (equiv.unitIso.app X).inv
  dagger_counitIso : ∀ Y : D.Obj,
    DaggerCategory.dagger (equiv.counitIso.app Y).hom = (equiv.counitIso.app Y).inv

/-- Inner product on `ULift ℂ`, lifting the standard complex inner product to universe `u`. -/
noncomputable instance instInnerULiftComplex : Inner ℂ (ULift.{u} ℂ) where
  inner x y := inner ℂ x.down y.down

/-- Complex Hilbert space structure on `ULift ℂ`. -/
noncomputable instance instInnerProductSpaceULiftComplex :
    InnerProductSpace ℂ (ULift.{u} ℂ) where
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.down y.down
  add_left x y z := InnerProductSpace.add_left x.down y.down z.down
  smul_left x y r := InnerProductSpace.smul_left x.down y.down r

/-- Canonical unitary equivalence between `ULift ℂ` and `ℂ`. -/
noncomputable def uliftComplexEquiv : ULift.{u} ℂ ≃ₗᵢ[ℂ] ℂ :=
  { (ULift.moduleEquiv : ULift.{u} ℂ ≃ₗ[ℂ] ℂ) with
    norm_map' := fun _ => rfl }

/-- The completed Hilbert space tensor product of two complex inner product spaces, defined as
the uniform completion of their algebraic tensor product with the tensor inner product. -/
abbrev HilbertTensor (E F : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] : Type u :=
  UniformSpace.Completion (E ⊗[ℂ] F)

/-- Pure tensor in the completed Hilbert space tensor product. -/
noncomputable def htmul {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (x : E) (y : F) : HilbertTensor E F :=
  (x ⊗ₜ[ℂ] y : E ⊗[ℂ] F)

/-- Tensor product of bounded linear maps on completed Hilbert space tensor products. -/
noncomputable def hilbertTensorMap {E E' F F' : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (f : E →L[ℂ] E') (g : F →L[ℂ] F') :
    HilbertTensor E F →L[ℂ] HilbertTensor E' F' :=
  (UniformSpace.Completion.toComplL.comp (TensorProduct.mapL f g)).extend
    (UniformSpace.Completion.toComplL : (E ⊗[ℂ] F) →L[ℂ] HilbertTensor E F)

/-- Tensor product of unitary operators on completed Hilbert space tensor products. -/
noncomputable def hilbertTensorCongr {E E' F F' : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (f : E ≃ₗᵢ[ℂ] E') (g : F ≃ₗᵢ[ℂ] F') :
    HilbertTensor E F ≃ₗᵢ[ℂ] HilbertTensor E' F' :=
  (TensorProduct.congrIsometry f g).toLinearEquiv.extendOfIsometry
    (UniformSpace.Completion.toComplₗᵢ : (E ⊗[ℂ] F) →ₗᵢ[ℂ] HilbertTensor E F).toLinearMap
    (UniformSpace.Completion.toComplₗᵢ : (E' ⊗[ℂ] F') →ₗᵢ[ℂ] HilbertTensor E' F').toLinearMap
    UniformSpace.Completion.denseRange_coe
    UniformSpace.Completion.denseRange_coe
    (fun x => by
      change ‖((TensorProduct.congrIsometry f g x : E' ⊗[ℂ] F') : HilbertTensor E' F')‖ =
        ‖(x : HilbertTensor E F)‖
      rw [UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
        (TensorProduct.congrIsometry f g).norm_map])

/-- Unitary braiding on completed Hilbert space tensor products. -/
noncomputable def hilbertTensorBraiding (E F : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    HilbertTensor E F ≃ₗᵢ[ℂ] HilbertTensor F E :=
  (TensorProduct.commIsometry ℂ E F).toLinearEquiv.extendOfIsometry
    (UniformSpace.Completion.toComplₗᵢ : (E ⊗[ℂ] F) →ₗᵢ[ℂ] HilbertTensor E F).toLinearMap
    (UniformSpace.Completion.toComplₗᵢ : (F ⊗[ℂ] E) →ₗᵢ[ℂ] HilbertTensor F E).toLinearMap
    UniformSpace.Completion.denseRange_coe
    UniformSpace.Completion.denseRange_coe
    (fun x => by
      change ‖((TensorProduct.commIsometry ℂ E F x : F ⊗[ℂ] E) : HilbertTensor F E)‖ =
        ‖(x : HilbertTensor E F)‖
      rw [UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
        (TensorProduct.commIsometry ℂ E F).norm_map])

/-- Unitary left unitor on completed Hilbert space tensor products. -/
noncomputable def hilbertTensorLeftUnitor (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    HilbertTensor (ULift.{u} ℂ) E ≃ₗᵢ[ℂ] E :=
  let e : (ULift.{u} ℂ ⊗[ℂ] E) ≃ₗᵢ[ℂ] E :=
    (TensorProduct.congrIsometry (uliftComplexEquiv.{u}) (LinearIsometryEquiv.refl ℂ E)).trans
      (TensorProduct.lidIsometry ℂ E)
  e.toLinearEquiv.extendOfIsometry
    (UniformSpace.Completion.toComplₗᵢ :
      (ULift.{u} ℂ ⊗[ℂ] E) →ₗᵢ[ℂ] HilbertTensor (ULift.{u} ℂ) E).toLinearMap
    LinearMap.id
    UniformSpace.Completion.denseRange_coe
    denseRange_id
    (fun x => by
      change ‖e x‖ = ‖(x : HilbertTensor (ULift.{u} ℂ) E)‖
      rw [UniformSpace.Completion.norm_coe, e.norm_map])

/-- Unitary right unitor on completed Hilbert space tensor products. -/
noncomputable def hilbertTensorRightUnitor (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    HilbertTensor E (ULift.{u} ℂ) ≃ₗᵢ[ℂ] E :=
  let e : (E ⊗[ℂ] ULift.{u} ℂ) ≃ₗᵢ[ℂ] E :=
    (TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ E) (uliftComplexEquiv.{u})).trans
      (TensorProduct.ridIsometry ℂ E)
  e.toLinearEquiv.extendOfIsometry
    (UniformSpace.Completion.toComplₗᵢ :
      (E ⊗[ℂ] ULift.{u} ℂ) →ₗᵢ[ℂ] HilbertTensor E (ULift.{u} ℂ)).toLinearMap
    LinearMap.id
    UniformSpace.Completion.denseRange_coe
    denseRange_id
    (fun x => by
      change ‖e x‖ = ‖(x : HilbertTensor E (ULift.{u} ℂ))‖
      rw [UniformSpace.Completion.norm_coe, e.norm_map])

/-- Unitary associator on completed Hilbert space tensor products. -/
noncomputable def hilbertTensorAssoc (E F H : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    HilbertTensor (HilbertTensor E F) H ≃ₗᵢ[ℂ] HilbertTensor E (HilbertTensor F H) :=
  let eL : ((E ⊗[ℂ] F) ⊗[ℂ] H) →ₗᵢ[ℂ] HilbertTensor (HilbertTensor E F) H :=
    (UniformSpace.Completion.toComplₗᵢ).comp
      (TensorProduct.mapIsometry (UniformSpace.Completion.toComplₗᵢ :
        (E ⊗[ℂ] F) →ₗᵢ[ℂ] HilbertTensor E F) (LinearIsometry.id : H →ₗᵢ[ℂ] H))
  let eR : (E ⊗[ℂ] (F ⊗[ℂ] H)) →ₗᵢ[ℂ] HilbertTensor E (HilbertTensor F H) :=
    (UniformSpace.Completion.toComplₗᵢ).comp
      (TensorProduct.mapIsometry (LinearIsometry.id : E →ₗᵢ[ℂ] E)
        (UniformSpace.Completion.toComplₗᵢ : (F ⊗[ℂ] H) →ₗᵢ[ℂ] HilbertTensor F H))
  have hdL : DenseRange eL.toLinearMap := by
    have h1 : DenseRange (TensorProduct.mapIsometry
        (UniformSpace.Completion.toComplₗᵢ : (E ⊗[ℂ] F) →ₗᵢ[ℂ] HilbertTensor E F)
        (LinearIsometry.id : H →ₗᵢ[ℂ] H)) := by
      intro w
      change w ∈ (LinearMap.range (TensorProduct.mapIsometry
        (UniformSpace.Completion.toComplₗᵢ : (E ⊗[ℂ] F) →ₗᵢ[ℂ] HilbertTensor E F)
        (LinearIsometry.id : H →ₗᵢ[ℂ] H)).toLinearMap).topologicalClosure
      refine TensorProduct.induction_on w (zero_mem _) (fun u z => ?_)
        (fun _ _ h₁ h₂ => add_mem h₁ h₂)
      refine UniformSpace.Completion.induction_on u ?_ (fun x => subset_closure ⟨x ⊗ₜ[ℂ] z, rfl⟩)
      exact (Submodule.isClosed_topologicalClosure _).preimage
        (TensorProduct.continuous_tmul.comp (continuous_id.prodMk continuous_const))
    exact UniformSpace.Completion.denseRange_coe.comp h1 (UniformSpace.Completion.continuous_coe _)
  have hdR : DenseRange eR.toLinearMap := by
    have h1 : DenseRange (TensorProduct.mapIsometry
        (LinearIsometry.id : E →ₗᵢ[ℂ] E)
        (UniformSpace.Completion.toComplₗᵢ : (F ⊗[ℂ] H) →ₗᵢ[ℂ] HilbertTensor F H)) := by
      intro w
      change w ∈ (LinearMap.range (TensorProduct.mapIsometry
        (LinearIsometry.id : E →ₗᵢ[ℂ] E)
        (UniformSpace.Completion.toComplₗᵢ : (F ⊗[ℂ] H) →ₗᵢ[ℂ] HilbertTensor F H)).toLinearMap).topologicalClosure
      refine TensorProduct.induction_on w (zero_mem _) (fun x v => ?_)
        (fun _ _ h₁ h₂ => add_mem h₁ h₂)
      refine UniformSpace.Completion.induction_on v ?_ (fun y => subset_closure ⟨x ⊗ₜ[ℂ] y, rfl⟩)
      exact (Submodule.isClosed_topologicalClosure _).preimage
        (TensorProduct.continuous_tmul.comp (continuous_const.prodMk continuous_id))
    exact UniformSpace.Completion.denseRange_coe.comp h1 (UniformSpace.Completion.continuous_coe _)
  (TensorProduct.assocIsometry ℂ E F H).toLinearEquiv.extendOfIsometry
    eL.toLinearMap eR.toLinearMap hdL hdR
    (fun x => by
      change ‖eR (TensorProduct.assocIsometry ℂ E F H x)‖ = ‖eL x‖
      rw [eR.norm_map, eL.norm_map, (TensorProduct.assocIsometry ℂ E F H).norm_map])

/-- A strongly continuous unitary representation of a topological group `G` on a complex Hilbert
space. -/
structure UnitaryRep (G : Type u) [Group G] [TopologicalSpace G] where
  H : Type u
  instNormed : NormedAddCommGroup H
  instInner : @InnerProductSpace ℂ H _ instNormed.toSeminormedAddCommGroup
  instComplete : @CompleteSpace H instNormed.toUniformSpace
  act : G → (@LinearIsometryEquiv ℂ ℂ _ _ (RingHom.id ℂ) (RingHom.id ℂ) _ _ H H
    instNormed.toSeminormedAddCommGroup instNormed.toSeminormedAddCommGroup
    instInner.toModule instInner.toModule)
  act_one : ∀ v : H, act 1 v = v
  act_mul : ∀ (g h : G) (v : H), act (g * h) v = act g (act h v)
  stronglyContinuous : ∀ v : H, Continuous (fun g => act g v)

instance {G : Type u} [Group G] [TopologicalSpace G] (X : UnitaryRep G) :
    NormedAddCommGroup X.H := X.instNormed
instance {G : Type u} [Group G] [TopologicalSpace G] (X : UnitaryRep G) :
    InnerProductSpace ℂ X.H := X.instInner
instance {G : Type u} [Group G] [TopologicalSpace G] (X : UnitaryRep G) :
    CompleteSpace X.H := X.instComplete

/-- A `G`-equivariant bounded linear map between unitary representations of `G`. -/
structure UnitaryRepHom {G : Type u} [Group G] [TopologicalSpace G]
    (X Y : UnitaryRep G) where
  toCLM : X.H →L[ℂ] Y.H
  equivariant : ∀ (g : G) (v : X.H), toCLM (X.act g v) = Y.act g (toCLM v)

/-- The trivial one-dimensional unitary representation of `G` on `ULift ℂ`. -/
noncomputable def trivialUnitaryRep (G : Type u) [Group G] [TopologicalSpace G] :
    UnitaryRep G where
  H := ULift.{u} ℂ
  instNormed := inferInstance
  instInner := inferInstance
  instComplete := inferInstance
  act _ := LinearIsometryEquiv.refl ℂ (ULift.{u} ℂ)
  act_one _ := rfl
  act_mul _ _ _ := rfl
  stronglyContinuous _ := continuous_const

/-- The tensor product of two strongly continuous unitary representations of `G`. -/
noncomputable def tensorUnitaryRep {G : Type u} [Group G] [TopologicalSpace G]
    (X Y : UnitaryRep G) : UnitaryRep G where
  H := HilbertTensor X.H Y.H
  instNormed := inferInstance
  instInner := inferInstance
  instComplete := inferInstance
  act g := hilbertTensorCongr (X.act g) (Y.act g)
  act_one z := by
    have hCongr (g : G) (w : X.H ⊗[ℂ] Y.H) :
        hilbertTensorCongr (X.act g) (Y.act g) (w : HilbertTensor X.H Y.H) =
        ((TensorProduct.congrIsometry (X.act g) (Y.act g) w : X.H ⊗[ℂ] Y.H) :
          HilbertTensor X.H Y.H) :=
      LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ w
    refine UniformSpace.Completion.induction_on z
      (isClosed_eq (hilbertTensorCongr (X.act 1) (Y.act 1)).continuous continuous_id) ?_
    intro w
    rw [hCongr]
    congr 1
    refine TensorProduct.induction_on w (by simp) (fun x y => ?_) (fun w₁ w₂ h₁ h₂ => by
      simp only [map_add, h₁, h₂])
    simp [X.act_one, Y.act_one]
  act_mul g h z := by
    have hCongr (a : G) (w : X.H ⊗[ℂ] Y.H) :
        hilbertTensorCongr (X.act a) (Y.act a) (w : HilbertTensor X.H Y.H) =
        ((TensorProduct.congrIsometry (X.act a) (Y.act a) w : X.H ⊗[ℂ] Y.H) :
          HilbertTensor X.H Y.H) :=
      LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ w
    refine UniformSpace.Completion.induction_on z
      (isClosed_eq (hilbertTensorCongr (X.act (g * h)) (Y.act (g * h))).continuous
        ((hilbertTensorCongr (X.act g) (Y.act g)).continuous.comp
          (hilbertTensorCongr (X.act h) (Y.act h)).continuous)) ?_
    intro w
    rw [hCongr, hCongr, hCongr]
    congr 1
    refine TensorProduct.induction_on w (by simp) (fun x y => ?_) (fun w₁ w₂ h₁ h₂ => by
      simp only [map_add, h₁, h₂])
    simp [X.act_mul, Y.act_mul]
  stronglyContinuous z := by
    rw [continuous_iff_continuousAt]
    intro g₀
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hdense := Metric.denseRange_iff.mp
      (UniformSpace.Completion.denseRange_coe :
        DenseRange ((↑) : X.H ⊗[ℂ] Y.H → HilbertTensor X.H Y.H))
    obtain ⟨w, hw⟩ := hdense z (ε / 3) (by linarith)
    have hw_cont : Continuous (fun g =>
        hilbertTensorCongr (X.act g) (Y.act g) (w : HilbertTensor X.H Y.H)) := by
      have heq : (fun g => hilbertTensorCongr (X.act g) (Y.act g) (w : HilbertTensor X.H Y.H)) =
          fun g => ((TensorProduct.congrIsometry (X.act g) (Y.act g) w : X.H ⊗[ℂ] Y.H) :
            HilbertTensor X.H Y.H) := by
        ext g
        exact LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ w
      rw [heq]
      refine (UniformSpace.Completion.continuous_coe _).comp ?_
      refine TensorProduct.induction_on w (by simp [continuous_const]) (fun x y => ?_)
        (fun w₁ w₂ h₁ h₂ => ?_)
      · convert TensorProduct.continuous_tmul.comp
          ((X.stronglyContinuous x).prodMk (Y.stronglyContinuous y)) using 1
        ext g
        rfl
      · convert Continuous.add h₁ h₂ using 1
        ext g
        exact map_add _ _ _
    filter_upwards [Metric.continuousAt_iff'.mp hw_cont.continuousAt (ε / 3) (by linarith)] with g hg
    have h1 : dist (hilbertTensorCongr (X.act g) (Y.act g) z)
        (hilbertTensorCongr (X.act g) (Y.act g) (w : HilbertTensor X.H Y.H)) =
        dist z (w : HilbertTensor X.H Y.H) :=
      (hilbertTensorCongr (X.act g) (Y.act g)).isometry.dist_eq z w
    have h2 : dist (hilbertTensorCongr (X.act g₀) (Y.act g₀) (w : HilbertTensor X.H Y.H))
        (hilbertTensorCongr (X.act g₀) (Y.act g₀) z) =
        dist (w : HilbertTensor X.H Y.H) z :=
      (hilbertTensorCongr (X.act g₀) (Y.act g₀)).isometry.dist_eq w z
    calc
      dist (hilbertTensorCongr (X.act g) (Y.act g) z)
          (hilbertTensorCongr (X.act g₀) (Y.act g₀) z)
        ≤ dist (hilbertTensorCongr (X.act g) (Y.act g) z)
            (hilbertTensorCongr (X.act g) (Y.act g) (w : HilbertTensor X.H Y.H)) +
          dist (hilbertTensorCongr (X.act g) (Y.act g) (w : HilbertTensor X.H Y.H))
            (hilbertTensorCongr (X.act g₀) (Y.act g₀) z) := dist_triangle _ _ _
      _ ≤ dist (hilbertTensorCongr (X.act g) (Y.act g) z)
            (hilbertTensorCongr (X.act g) (Y.act g) (w : HilbertTensor X.H Y.H)) +
          (dist (hilbertTensorCongr (X.act g) (Y.act g) (w : HilbertTensor X.H Y.H))
            (hilbertTensorCongr (X.act g₀) (Y.act g₀) (w : HilbertTensor X.H Y.H)) +
          dist (hilbertTensorCongr (X.act g₀) (Y.act g₀) (w : HilbertTensor X.H Y.H))
            (hilbertTensorCongr (X.act g₀) (Y.act g₀) z)) := by
            gcongr; exact dist_triangle _ _ _
      _ = dist z (w : HilbertTensor X.H Y.H) +
          (dist (hilbertTensorCongr (X.act g) (Y.act g) (w : HilbertTensor X.H Y.H))
            (hilbertTensorCongr (X.act g₀) (Y.act g₀) (w : HilbertTensor X.H Y.H)) +
          dist (w : HilbertTensor X.H Y.H) z) := by rw [h1, h2]
      _ < ε / 3 + (ε / 3 + ε / 3) := by
          rw [dist_comm (w : HilbertTensor X.H Y.H) z]
          linarith
      _ = ε := by ring

noncomputable instance instCategoryUnitaryRep (G : Type u) [Group G] [TopologicalSpace G] :
    CategoryTheory.Category.{u} (UnitaryRep G) where
  Hom X Y := UnitaryRepHom X Y
  id X := ⟨ContinuousLinearMap.id ℂ X.H, fun _ _ => rfl⟩
  comp f g := ⟨g.toCLM.comp f.toCLM, fun a v => by
    change g.toCLM (f.toCLM _) = _
    rw [f.equivariant, g.equivariant]
    rfl⟩
  id_comp _ := by cases ‹UnitaryRepHom _ _›; rfl
  comp_id _ := by cases ‹UnitaryRepHom _ _›; rfl
  assoc _ _ _ := by cases ‹UnitaryRepHom _ _›; cases ‹UnitaryRepHom _ _›; cases ‹UnitaryRepHom _ _›; rfl

noncomputable instance instDaggerCategoryUnitaryRep (G : Type u) [Group G] [TopologicalSpace G] :
    DaggerCategory (UnitaryRep G) where
  dagger {X Y} f :=
    { toCLM := f.toCLM.adjoint
      equivariant := fun g w => by
        refine ext_inner_right ℂ fun v => ?_
        have hY : Y.act g (Y.act g⁻¹ (f.toCLM v)) = f.toCLM v := by
          rw [← Y.act_mul, mul_inv_cancel, Y.act_one]
        have hX : X.act g (X.act g⁻¹ v) = v := by
          rw [← X.act_mul, mul_inv_cancel, X.act_one]
        calc
          inner ℂ (f.toCLM.adjoint (Y.act g w)) v
            = inner ℂ (Y.act g w) (f.toCLM v) := ContinuousLinearMap.adjoint_inner_left _ _ _
          _ = inner ℂ (Y.act g w) (Y.act g (Y.act g⁻¹ (f.toCLM v))) := by rw [hY]
          _ = inner ℂ w (Y.act g⁻¹ (f.toCLM v)) := (Y.act g).inner_map_map _ _
          _ = inner ℂ w (f.toCLM (X.act g⁻¹ v)) := by rw [f.equivariant]
          _ = inner ℂ (f.toCLM.adjoint w) (X.act g⁻¹ v) :=
                (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
          _ = inner ℂ (X.act g (f.toCLM.adjoint w)) (X.act g (X.act g⁻¹ v)) :=
                ((X.act g).inner_map_map _ _).symm
          _ = inner ℂ (X.act g (f.toCLM.adjoint w)) v := by rw [hX] }
  dagger_id X := by
    change UnitaryRepHom.mk (ContinuousLinearMap.id ℂ X.H).adjoint _ =
      UnitaryRepHom.mk (ContinuousLinearMap.id ℂ X.H) _
    congr 1
    exact ContinuousLinearMap.adjoint_id
  dagger_comp f g := by
    change UnitaryRepHom.mk (g.toCLM.comp f.toCLM).adjoint _ =
      UnitaryRepHom.mk (f.toCLM.adjoint.comp g.toCLM.adjoint) _
    congr 1
    exact ContinuousLinearMap.adjoint_comp g.toCLM f.toCLM
  dagger_dagger {X Y} f := by
    rcases f with ⟨t, eqv⟩
    change UnitaryRepHom.mk t.adjoint.adjoint _ = UnitaryRepHom.mk t eqv
    congr 1
    exact ContinuousLinearMap.adjoint_adjoint t

set_option maxHeartbeats 800000 in
noncomputable instance instMonoidalCategoryStructUnitaryRep (G : Type u)
    [Group G] [TopologicalSpace G] :
    CategoryTheory.MonoidalCategoryStruct (UnitaryRep G) :=
  have hMap : ∀ {E E' F F' : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
      [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
      (f : E →L[ℂ] E') (g : F →L[ℂ] F') (w : E ⊗[ℂ] F),
      hilbertTensorMap f g (w : HilbertTensor E F) =
      ((TensorProduct.mapL f g w : E' ⊗[ℂ] F') : HilbertTensor E' F') := fun f g w =>
    ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
      (UniformSpace.Completion.isUniformInducing_coe _) w
  have hCongr : ∀ {E E' F F' : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
      [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
      (f : E ≃ₗᵢ[ℂ] E') (g : F ≃ₗᵢ[ℂ] F') (w : E ⊗[ℂ] F),
      hilbertTensorCongr f g (w : HilbertTensor E F) =
      ((TensorProduct.congrIsometry f g w : E' ⊗[ℂ] F') : HilbertTensor E' F') := fun f g w =>
    LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ w
  have hAssocEq : ∀ {E F H : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (x : E) (y : F) (z : H),
      hilbertTensorAssoc E F H
        ((((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : HilbertTensor E F) ⊗ₜ[ℂ] z :
          HilbertTensor E F ⊗[ℂ] H) : HilbertTensor (HilbertTensor E F) H) =
        ((x ⊗ₜ[ℂ] ((y ⊗ₜ[ℂ] z : F ⊗[ℂ] H) : HilbertTensor F H) :
          E ⊗[ℂ] HilbertTensor F H) : HilbertTensor E (HilbertTensor F H)) := fun x y z =>
    LinearEquiv.extendOfIsometry_eq _ _ _ _ _
      (fun w => by
        change ‖(UniformSpace.Completion.toComplₗᵢ.comp
          (TensorProduct.mapIsometry LinearIsometry.id UniformSpace.Completion.toComplₗᵢ))
            (TensorProduct.assocIsometry ℂ _ _ _ w)‖ =
          ‖(UniformSpace.Completion.toComplₗᵢ.comp
            (TensorProduct.mapIsometry UniformSpace.Completion.toComplₗᵢ LinearIsometry.id)) w‖
        rw [LinearIsometry.norm_map, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map])
      ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)
  have hLeftEq : ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (c : ULift.{u} ℂ) (x : E),
      hilbertTensorLeftUnitor E ((c ⊗ₜ[ℂ] x : ULift.{u} ℂ ⊗[ℂ] E) : HilbertTensor (ULift.{u} ℂ) E) =
        c.down • x := fun {E} _ _ _ c x => by
    have h := LinearEquiv.extendOfIsometry_eq
      (((TensorProduct.congrIsometry (uliftComplexEquiv.{u}) (LinearIsometryEquiv.refl ℂ E)).trans
        (TensorProduct.lidIsometry ℂ E)).toLinearEquiv)
      (UniformSpace.Completion.toComplₗᵢ :
        (ULift.{u} ℂ ⊗[ℂ] E) →ₗᵢ[ℂ] HilbertTensor (ULift.{u} ℂ) E).toLinearMap
      LinearMap.id UniformSpace.Completion.denseRange_coe denseRange_id
      (fun w => by
        change ‖(TensorProduct.lidIsometry ℂ E)
          ((TensorProduct.congrIsometry uliftComplexEquiv (LinearIsometryEquiv.refl ℂ E)) w)‖ =
          ‖(w : HilbertTensor (ULift.{u} ℂ) E)‖
        rw [UniformSpace.Completion.norm_coe, LinearIsometryEquiv.norm_map,
          LinearIsometryEquiv.norm_map])
      (c ⊗ₜ[ℂ] x)
    simpa [hilbertTensorLeftUnitor, uliftComplexEquiv] using h
  have hRightEq : ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (x : E) (c : ULift.{u} ℂ),
      hilbertTensorRightUnitor E ((x ⊗ₜ[ℂ] c : E ⊗[ℂ] ULift.{u} ℂ) : HilbertTensor E (ULift.{u} ℂ)) =
        c.down • x := fun {E} _ _ _ x c => by
    have h := LinearEquiv.extendOfIsometry_eq
      (((TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ E) (uliftComplexEquiv.{u})).trans
        (TensorProduct.ridIsometry ℂ E)).toLinearEquiv)
      (UniformSpace.Completion.toComplₗᵢ :
        (E ⊗[ℂ] ULift.{u} ℂ) →ₗᵢ[ℂ] HilbertTensor E (ULift.{u} ℂ)).toLinearMap
      LinearMap.id UniformSpace.Completion.denseRange_coe denseRange_id
      (fun w => by
        change ‖(TensorProduct.ridIsometry ℂ E)
          ((TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ E) uliftComplexEquiv) w)‖ =
          ‖(w : HilbertTensor E (ULift.{u} ℂ))‖
        rw [UniformSpace.Completion.norm_coe, LinearIsometryEquiv.norm_map,
          LinearIsometryEquiv.norm_map])
      (x ⊗ₜ[ℂ] c)
    simpa [hilbertTensorRightUnitor, uliftComplexEquiv] using h
  let htMap {X₁ Y₁ X₂ Y₂ : UnitaryRep G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
      tensorUnitaryRep X₁ X₂ ⟶ tensorUnitaryRep Y₁ Y₂ :=
    { toCLM := hilbertTensorMap f.toCLM g.toCLM
      equivariant := fun a => by
        intro (z : HilbertTensor X₁.H X₂.H)
        change hilbertTensorMap f.toCLM g.toCLM (hilbertTensorCongr (X₁.act a) (X₂.act a) z) =
          hilbertTensorCongr (Y₁.act a) (Y₂.act a) (hilbertTensorMap f.toCLM g.toCLM z)
        refine UniformSpace.Completion.induction_on z
          (isClosed_eq ((hilbertTensorMap f.toCLM g.toCLM).continuous.comp
              (hilbertTensorCongr (X₁.act a) (X₂.act a)).continuous)
            ((hilbertTensorCongr (Y₁.act a) (Y₂.act a)).continuous.comp
              (hilbertTensorMap f.toCLM g.toCLM).continuous)) ?_
        intro w
        rw [hCongr, hMap, hMap, hCongr]
        congr 1
        refine TensorProduct.induction_on w (by simp) (fun x y => ?_) (fun w₁ w₂ h₁ h₂ => by
          simp only [map_add, h₁, h₂])
        simp [f.equivariant, g.equivariant] }
  let hAssoc (X Y Z : UnitaryRep G) :
      tensorUnitaryRep (tensorUnitaryRep X Y) Z ≅ tensorUnitaryRep X (tensorUnitaryRep Y Z) :=
    let homMap : tensorUnitaryRep (tensorUnitaryRep X Y) Z ⟶
        tensorUnitaryRep X (tensorUnitaryRep Y Z) :=
      { toCLM := (hilbertTensorAssoc X.H Y.H Z.H).toLinearIsometry.toContinuousLinearMap
        equivariant := fun a => by
          let eL : ((X.H ⊗[ℂ] Y.H) ⊗[ℂ] Z.H) →ₗᵢ[ℂ] HilbertTensor (HilbertTensor X.H Y.H) Z.H :=
            (UniformSpace.Completion.toComplₗᵢ).comp
              (TensorProduct.mapIsometry (UniformSpace.Completion.toComplₗᵢ :
                (X.H ⊗[ℂ] Y.H) →ₗᵢ[ℂ] HilbertTensor X.H Y.H) (LinearIsometry.id : Z.H →ₗᵢ[ℂ] Z.H))
          have hdL : DenseRange eL := by
            have h1 : DenseRange (TensorProduct.mapIsometry
                (UniformSpace.Completion.toComplₗᵢ : (X.H ⊗[ℂ] Y.H) →ₗᵢ[ℂ] HilbertTensor X.H Y.H)
                (LinearIsometry.id : Z.H →ₗᵢ[ℂ] Z.H)) := by
              intro w
              change w ∈ (LinearMap.range (TensorProduct.mapIsometry
                (UniformSpace.Completion.toComplₗᵢ : (X.H ⊗[ℂ] Y.H) →ₗᵢ[ℂ] HilbertTensor X.H Y.H)
                (LinearIsometry.id : Z.H →ₗᵢ[ℂ] Z.H)).toLinearMap).topologicalClosure
              refine TensorProduct.induction_on w (zero_mem _) (fun u z => ?_)
                (fun _ _ h₁ h₂ => add_mem h₁ h₂)
              refine UniformSpace.Completion.induction_on u ?_
                (fun x => subset_closure ⟨x ⊗ₜ[ℂ] z, rfl⟩)
              exact (Submodule.isClosed_topologicalClosure _).preimage
                (TensorProduct.continuous_tmul.comp (continuous_id.prodMk continuous_const))
            exact UniformSpace.Completion.denseRange_coe.comp h1
              (UniformSpace.Completion.continuous_coe _)
          let lhs : HilbertTensor (HilbertTensor X.H Y.H) Z.H →L[ℂ]
              HilbertTensor X.H (HilbertTensor Y.H Z.H) :=
            (hilbertTensorAssoc X.H Y.H Z.H).toLinearIsometry.toContinuousLinearMap.comp
              (hilbertTensorCongr (hilbertTensorCongr (X.act a) (Y.act a))
                (Z.act a)).toLinearIsometry.toContinuousLinearMap
          let rhs : HilbertTensor (HilbertTensor X.H Y.H) Z.H →L[ℂ]
              HilbertTensor X.H (HilbertTensor Y.H Z.H) :=
            (hilbertTensorCongr (X.act a) (hilbertTensorCongr (Y.act a)
                (Z.act a))).toLinearIsometry.toContinuousLinearMap.comp
              (hilbertTensorAssoc X.H Y.H Z.H).toLinearIsometry.toContinuousLinearMap
          have hlin : lhs.toLinearMap.comp eL.toLinearMap = rhs.toLinearMap.comp eL.toLinearMap := by
            refine TensorProduct.ext_threefold fun x y z => ?_
            change hilbertTensorAssoc X.H Y.H Z.H
                (hilbertTensorCongr (hilbertTensorCongr (X.act a) (Y.act a)) (Z.act a)
                  ((((x ⊗ₜ[ℂ] y : X.H ⊗[ℂ] Y.H) : HilbertTensor X.H Y.H) ⊗ₜ[ℂ] z :
                    HilbertTensor X.H Y.H ⊗[ℂ] Z.H) : HilbertTensor (HilbertTensor X.H Y.H) Z.H)) =
              hilbertTensorCongr (X.act a) (hilbertTensorCongr (Y.act a) (Z.act a))
                (hilbertTensorAssoc X.H Y.H Z.H
                  ((((x ⊗ₜ[ℂ] y : X.H ⊗[ℂ] Y.H) : HilbertTensor X.H Y.H) ⊗ₜ[ℂ] z :
                    HilbertTensor X.H Y.H ⊗[ℂ] Z.H) : HilbertTensor (HilbertTensor X.H Y.H) Z.H))
            simp only [hCongr, TensorProduct.congrIsometry_apply, TensorProduct.congr_tmul,
              hAssocEq]
            change hilbertTensorAssoc X.H Y.H Z.H
                (((hilbertTensorCongr (X.act a) (Y.act a)
                    ((x ⊗ₜ[ℂ] y : X.H ⊗[ℂ] Y.H) : HilbertTensor X.H Y.H)) ⊗ₜ[ℂ]
                  (Z.act a z) : HilbertTensor X.H Y.H ⊗[ℂ] Z.H) :
                  HilbertTensor (HilbertTensor X.H Y.H) Z.H) =
              ((X.act a x ⊗ₜ[ℂ]
                (hilbertTensorCongr (Y.act a) (Z.act a)
                  ((y ⊗ₜ[ℂ] z : Y.H ⊗[ℂ] Z.H) : HilbertTensor Y.H Z.H)) :
                X.H ⊗[ℂ] HilbertTensor Y.H Z.H) : HilbertTensor X.H (HilbertTensor Y.H Z.H))
            rw [hCongr, hCongr, TensorProduct.congrIsometry_apply,
              TensorProduct.congrIsometry_apply, TensorProduct.congr_tmul,
              TensorProduct.congr_tmul, hAssocEq]
            rfl
          have hfun : (lhs : HilbertTensor (HilbertTensor X.H Y.H) Z.H → _) = rhs :=
            hdL.equalizer lhs.continuous rhs.continuous (funext (LinearMap.congr_fun hlin))
          intro z
          dsimp only [tensorUnitaryRep]
          exact congr_fun hfun z }
    let invMap : tensorUnitaryRep X (tensorUnitaryRep Y Z) ⟶
        tensorUnitaryRep (tensorUnitaryRep X Y) Z :=
      { toCLM := (hilbertTensorAssoc X.H Y.H Z.H).symm.toLinearIsometry.toContinuousLinearMap
        equivariant := fun a z => by
          apply (hilbertTensorAssoc X.H Y.H Z.H).injective
          dsimp only [tensorUnitaryRep] at z ⊢
          have h1 : (hilbertTensorAssoc X.H Y.H Z.H)
              ((hilbertTensorAssoc X.H Y.H Z.H).symm
                (hilbertTensorCongr (X.act a) (hilbertTensorCongr (Y.act a) (Z.act a)) z)) =
              hilbertTensorCongr (X.act a) (hilbertTensorCongr (Y.act a) (Z.act a)) z :=
            (hilbertTensorAssoc X.H Y.H Z.H).apply_symm_apply _
          have h2 : (hilbertTensorAssoc X.H Y.H Z.H)
              (hilbertTensorCongr (hilbertTensorCongr (X.act a) (Y.act a)) (Z.act a)
                ((hilbertTensorAssoc X.H Y.H Z.H).symm z)) =
              hilbertTensorCongr (X.act a) (hilbertTensorCongr (Y.act a) (Z.act a))
                ((hilbertTensorAssoc X.H Y.H Z.H) ((hilbertTensorAssoc X.H Y.H Z.H).symm z)) :=
            homMap.equivariant a ((hilbertTensorAssoc X.H Y.H Z.H).symm z)
          change (hilbertTensorAssoc X.H Y.H Z.H)
              ((hilbertTensorAssoc X.H Y.H Z.H).symm
                (hilbertTensorCongr (X.act a) (hilbertTensorCongr (Y.act a) (Z.act a)) z)) =
            (hilbertTensorAssoc X.H Y.H Z.H)
              (hilbertTensorCongr (hilbertTensorCongr (X.act a) (Y.act a)) (Z.act a)
                ((hilbertTensorAssoc X.H Y.H Z.H).symm z))
          rw [h1, h2, (hilbertTensorAssoc X.H Y.H Z.H).apply_symm_apply] }
    { hom := homMap
      inv := invMap
      hom_inv_id := by
        change UnitaryRepHom.mk (invMap.toCLM.comp homMap.toCLM) _ =
          UnitaryRepHom.mk (ContinuousLinearMap.id ℂ _) _
        congr 1; ext z; exact (hilbertTensorAssoc X.H Y.H Z.H).symm_apply_apply z
      inv_hom_id := by
        change UnitaryRepHom.mk (homMap.toCLM.comp invMap.toCLM) _ =
          UnitaryRepHom.mk (ContinuousLinearMap.id ℂ _) _
        congr 1; ext z; exact (hilbertTensorAssoc X.H Y.H Z.H).apply_symm_apply z }
  let hLeftUnitor (X : UnitaryRep G) :
      tensorUnitaryRep (trivialUnitaryRep G) X ≅ X :=
    let homMap : tensorUnitaryRep (trivialUnitaryRep G) X ⟶ X :=
      { toCLM := (hilbertTensorLeftUnitor X.H).toLinearIsometry.toContinuousLinearMap
        equivariant := fun a => by
          intro (z : HilbertTensor (ULift.{u} ℂ) X.H)
          change hilbertTensorLeftUnitor X.H
              (hilbertTensorCongr (LinearIsometryEquiv.refl ℂ (ULift.{u} ℂ)) (X.act a) z) =
            X.act a (hilbertTensorLeftUnitor X.H z)
          refine UniformSpace.Completion.induction_on z
            (isClosed_eq ((hilbertTensorLeftUnitor X.H).continuous.comp
                (hilbertTensorCongr (LinearIsometryEquiv.refl ℂ (ULift.{u} ℂ)) (X.act a)).continuous)
              ((X.act a).continuous.comp (hilbertTensorLeftUnitor X.H).continuous)) ?_
          intro w
          refine TensorProduct.induction_on w
            (by simp only [UniformSpace.Completion.coe_zero, map_zero]) (fun c x => ?_) (fun w₁ w₂ h₁ h₂ => by
            simp only [UniformSpace.Completion.coe_add, map_add, h₁, h₂])
          rw [hCongr, TensorProduct.congrIsometry_apply, TensorProduct.congr_tmul,
            hLeftEq, hLeftEq, map_smul]
          rfl }
    let invMap : X ⟶ tensorUnitaryRep (trivialUnitaryRep G) X :=
      { toCLM := (hilbertTensorLeftUnitor X.H).symm.toLinearIsometry.toContinuousLinearMap
        equivariant := fun a v => by
          apply (hilbertTensorLeftUnitor X.H).injective
          dsimp only [tensorUnitaryRep, trivialUnitaryRep]
          have h1 : (hilbertTensorLeftUnitor X.H)
              ((hilbertTensorLeftUnitor X.H).symm (X.act a v)) = X.act a v :=
            (hilbertTensorLeftUnitor X.H).apply_symm_apply _
          have h2 : (hilbertTensorLeftUnitor X.H)
              (hilbertTensorCongr (LinearIsometryEquiv.refl ℂ (ULift.{u} ℂ)) (X.act a)
                ((hilbertTensorLeftUnitor X.H).symm v)) =
              X.act a ((hilbertTensorLeftUnitor X.H) ((hilbertTensorLeftUnitor X.H).symm v)) :=
            homMap.equivariant a ((hilbertTensorLeftUnitor X.H).symm v)
          change (hilbertTensorLeftUnitor X.H) ((hilbertTensorLeftUnitor X.H).symm (X.act a v)) =
            (hilbertTensorLeftUnitor X.H)
              (hilbertTensorCongr (LinearIsometryEquiv.refl ℂ (ULift.{u} ℂ)) (X.act a)
                ((hilbertTensorLeftUnitor X.H).symm v))
          rw [h1, h2, (hilbertTensorLeftUnitor X.H).apply_symm_apply] }
    { hom := homMap
      inv := invMap
      hom_inv_id := by
        change UnitaryRepHom.mk (invMap.toCLM.comp homMap.toCLM) _ =
          UnitaryRepHom.mk (ContinuousLinearMap.id ℂ _) _
        congr 1; ext z; exact (hilbertTensorLeftUnitor X.H).symm_apply_apply z
      inv_hom_id := by
        change UnitaryRepHom.mk (homMap.toCLM.comp invMap.toCLM) _ =
          UnitaryRepHom.mk (ContinuousLinearMap.id ℂ _) _
        congr 1; ext z; exact (hilbertTensorLeftUnitor X.H).apply_symm_apply z }
  let hRightUnitor (X : UnitaryRep G) :
      tensorUnitaryRep X (trivialUnitaryRep G) ≅ X :=
    let homMap : tensorUnitaryRep X (trivialUnitaryRep G) ⟶ X :=
      { toCLM := (hilbertTensorRightUnitor X.H).toLinearIsometry.toContinuousLinearMap
        equivariant := fun a => by
          intro (z : HilbertTensor X.H (ULift.{u} ℂ))
          change hilbertTensorRightUnitor X.H
              (hilbertTensorCongr (X.act a) (LinearIsometryEquiv.refl ℂ (ULift.{u} ℂ)) z) =
            X.act a (hilbertTensorRightUnitor X.H z)
          refine UniformSpace.Completion.induction_on z
            (isClosed_eq ((hilbertTensorRightUnitor X.H).continuous.comp
                (hilbertTensorCongr (X.act a) (LinearIsometryEquiv.refl ℂ (ULift.{u} ℂ))).continuous)
              ((X.act a).continuous.comp (hilbertTensorRightUnitor X.H).continuous)) ?_
          intro w
          refine TensorProduct.induction_on w
            (by simp only [UniformSpace.Completion.coe_zero, map_zero]) (fun x c => ?_) (fun w₁ w₂ h₁ h₂ => by
            simp only [UniformSpace.Completion.coe_add, map_add, h₁, h₂])
          rw [hCongr, TensorProduct.congrIsometry_apply, TensorProduct.congr_tmul,
            hRightEq, hRightEq, map_smul]
          rfl }
    let invMap : X ⟶ tensorUnitaryRep X (trivialUnitaryRep G) :=
      { toCLM := (hilbertTensorRightUnitor X.H).symm.toLinearIsometry.toContinuousLinearMap
        equivariant := fun a v => by
          apply (hilbertTensorRightUnitor X.H).injective
          dsimp only [tensorUnitaryRep, trivialUnitaryRep]
          have h1 : (hilbertTensorRightUnitor X.H)
              ((hilbertTensorRightUnitor X.H).symm (X.act a v)) = X.act a v :=
            (hilbertTensorRightUnitor X.H).apply_symm_apply _
          have h2 : (hilbertTensorRightUnitor X.H)
              (hilbertTensorCongr (X.act a) (LinearIsometryEquiv.refl ℂ (ULift.{u} ℂ))
                ((hilbertTensorRightUnitor X.H).symm v)) =
              X.act a ((hilbertTensorRightUnitor X.H) ((hilbertTensorRightUnitor X.H).symm v)) :=
            homMap.equivariant a ((hilbertTensorRightUnitor X.H).symm v)
          change (hilbertTensorRightUnitor X.H) ((hilbertTensorRightUnitor X.H).symm (X.act a v)) =
            (hilbertTensorRightUnitor X.H)
              (hilbertTensorCongr (X.act a) (LinearIsometryEquiv.refl ℂ (ULift.{u} ℂ))
                ((hilbertTensorRightUnitor X.H).symm v))
          rw [h1, h2, (hilbertTensorRightUnitor X.H).apply_symm_apply] }
    { hom := homMap
      inv := invMap
      hom_inv_id := by
        change UnitaryRepHom.mk (invMap.toCLM.comp homMap.toCLM) _ =
          UnitaryRepHom.mk (ContinuousLinearMap.id ℂ _) _
        congr 1; ext z; exact (hilbertTensorRightUnitor X.H).symm_apply_apply z
      inv_hom_id := by
        change UnitaryRepHom.mk (homMap.toCLM.comp invMap.toCLM) _ =
          UnitaryRepHom.mk (ContinuousLinearMap.id ℂ _) _
        congr 1; ext z; exact (hilbertTensorRightUnitor X.H).apply_symm_apply z }
  { tensorObj := tensorUnitaryRep
    tensorHom := fun {X₁ Y₁ X₂ Y₂} f g => htMap f g
    whiskerLeft := fun X {Y₁ Y₂} f => htMap (𝟙 X) f
    whiskerRight := fun {X₁ X₂} f Y => htMap f (𝟙 Y)
    tensorUnit := trivialUnitaryRep G
    associator := hAssoc
    leftUnitor := hLeftUnitor
    rightUnitor := hRightUnitor }

set_option maxHeartbeats 2000000 in
noncomputable instance instMonoidalCategoryUnitaryRep (G : Type u) [Group G] [TopologicalSpace G] :
    CategoryTheory.MonoidalCategory (UnitaryRep G) :=
  have hMap : ∀ {E E' F F' : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
      [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
      (f : E →L[ℂ] E') (g : F →L[ℂ] F') (w : E ⊗[ℂ] F),
      hilbertTensorMap f g (w : HilbertTensor E F) =
      ((TensorProduct.mapL f g w : E' ⊗[ℂ] F') : HilbertTensor E' F') := fun f g w =>
    ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
      (UniformSpace.Completion.isUniformInducing_coe _) w
  have hAssocEq : ∀ {E F H : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (x : E) (y : F) (z : H),
      hilbertTensorAssoc E F H
        ((((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : HilbertTensor E F) ⊗ₜ[ℂ] z :
          HilbertTensor E F ⊗[ℂ] H) : HilbertTensor (HilbertTensor E F) H) =
        ((x ⊗ₜ[ℂ] ((y ⊗ₜ[ℂ] z : F ⊗[ℂ] H) : HilbertTensor F H) :
          E ⊗[ℂ] HilbertTensor F H) : HilbertTensor E (HilbertTensor F H)) := fun x y z =>
    LinearEquiv.extendOfIsometry_eq _ _ _ _ _
      (fun w => by
        change ‖(UniformSpace.Completion.toComplₗᵢ.comp
          (TensorProduct.mapIsometry LinearIsometry.id UniformSpace.Completion.toComplₗᵢ))
            (TensorProduct.assocIsometry ℂ _ _ _ w)‖ =
          ‖(UniformSpace.Completion.toComplₗᵢ.comp
            (TensorProduct.mapIsometry UniformSpace.Completion.toComplₗᵢ LinearIsometry.id)) w‖
        rw [LinearIsometry.norm_map, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map])
      ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)
  have hLeftEq : ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (c : ULift.{u} ℂ) (x : E),
      hilbertTensorLeftUnitor E ((c ⊗ₜ[ℂ] x : ULift.{u} ℂ ⊗[ℂ] E) : HilbertTensor (ULift.{u} ℂ) E) =
        c.down • x := fun {E} _ _ _ c x => by
    have h := LinearEquiv.extendOfIsometry_eq
      (((TensorProduct.congrIsometry (uliftComplexEquiv.{u}) (LinearIsometryEquiv.refl ℂ E)).trans
        (TensorProduct.lidIsometry ℂ E)).toLinearEquiv)
      (UniformSpace.Completion.toComplₗᵢ :
        (ULift.{u} ℂ ⊗[ℂ] E) →ₗᵢ[ℂ] HilbertTensor (ULift.{u} ℂ) E).toLinearMap
      LinearMap.id UniformSpace.Completion.denseRange_coe denseRange_id
      (fun w => by
        change ‖(TensorProduct.lidIsometry ℂ E)
          ((TensorProduct.congrIsometry uliftComplexEquiv (LinearIsometryEquiv.refl ℂ E)) w)‖ =
          ‖(w : HilbertTensor (ULift.{u} ℂ) E)‖
        rw [UniformSpace.Completion.norm_coe, LinearIsometryEquiv.norm_map,
          LinearIsometryEquiv.norm_map])
      (c ⊗ₜ[ℂ] x)
    simpa [hilbertTensorLeftUnitor, uliftComplexEquiv] using h
  have hRightEq : ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (x : E) (c : ULift.{u} ℂ),
      hilbertTensorRightUnitor E ((x ⊗ₜ[ℂ] c : E ⊗[ℂ] ULift.{u} ℂ) : HilbertTensor E (ULift.{u} ℂ)) =
        c.down • x := fun {E} _ _ _ x c => by
    have h := LinearEquiv.extendOfIsometry_eq
      (((TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ E) (uliftComplexEquiv.{u})).trans
        (TensorProduct.ridIsometry ℂ E)).toLinearEquiv)
      (UniformSpace.Completion.toComplₗᵢ :
        (E ⊗[ℂ] ULift.{u} ℂ) →ₗᵢ[ℂ] HilbertTensor E (ULift.{u} ℂ)).toLinearMap
      LinearMap.id UniformSpace.Completion.denseRange_coe denseRange_id
      (fun w => by
        change ‖(TensorProduct.ridIsometry ℂ E)
          ((TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ E) uliftComplexEquiv) w)‖ =
          ‖(w : HilbertTensor E (ULift.{u} ℂ))‖
        rw [UniformSpace.Completion.norm_coe, LinearIsometryEquiv.norm_map,
          LinearIsometryEquiv.norm_map])
      (x ⊗ₜ[ℂ] c)
    simpa [hilbertTensorRightUnitor, uliftComplexEquiv] using h
  have hExt : ∀ {A B : UnitaryRep G} {u v : A ⟶ B}, u.toCLM = v.toCLM → u = v := by
    intro A B ⟨t₁, _⟩ ⟨t₂, _⟩ h; subst h; rfl
  have hDenseMap : ∀ {A A' B B' : Type u} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
      [NormedAddCommGroup A'] [InnerProductSpace ℂ A']
      [NormedAddCommGroup B] [InnerProductSpace ℂ B]
      [NormedAddCommGroup B'] [InnerProductSpace ℂ B']
      (f : A →ₗᵢ[ℂ] A') (g : B →ₗᵢ[ℂ] B'),
      DenseRange f → DenseRange g → DenseRange (TensorProduct.mapIsometry f g) := by
    intro A A' B B' _ _ _ _ _ _ _ _ f g hf hg w
    change w ∈ (LinearMap.range (TensorProduct.mapIsometry f g).toLinearMap).topologicalClosure
    refine TensorProduct.induction_on w (zero_mem _) (fun a' b' => ?_)
      (fun _ _ h₁ h₂ => add_mem h₁ h₂)
    refine hf.induction_on a' ?_ (fun a => ?_)
    · exact (Submodule.isClosed_topologicalClosure _).preimage
        (TensorProduct.continuous_tmul.comp (continuous_id.prodMk continuous_const))
    · refine hg.induction_on b' ?_ (fun b => subset_closure ⟨a ⊗ₜ[ℂ] b, rfl⟩)
      exact (Submodule.isClosed_topologicalClosure _).preimage
        (TensorProduct.continuous_tmul.comp (continuous_const.prodMk continuous_id))
  CategoryTheory.MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => by
      apply hExt
      change hilbertTensorMap (ContinuousLinearMap.id ℂ X.H) (ContinuousLinearMap.id ℂ Y.H) =
        ContinuousLinearMap.id ℂ (HilbertTensor X.H Y.H)
      apply ContinuousLinearMap.coeFn_injective
      refine UniformSpace.Completion.denseRange_coe.equalizer (by fun_prop) continuous_id ?_
      have hlin : (hilbertTensorMap (ContinuousLinearMap.id ℂ X.H)
            (ContinuousLinearMap.id ℂ Y.H)).toLinearMap.comp
            (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap =
          (ContinuousLinearMap.id ℂ (HilbertTensor X.H Y.H)).toLinearMap.comp
            (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap :=
        TensorProduct.ext' fun x y => by
          change hilbertTensorMap (ContinuousLinearMap.id ℂ X.H) (ContinuousLinearMap.id ℂ Y.H)
              ((x ⊗ₜ[ℂ] y : X.H ⊗[ℂ] Y.H) : HilbertTensor X.H Y.H) =
            ((x ⊗ₜ[ℂ] y : X.H ⊗[ℂ] Y.H) : HilbertTensor X.H Y.H)
          rw [hMap]; simp
      exact funext (LinearMap.congr_fun hlin))
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun {_ _} _ _ => rfl)
    (tensorHom_comp_tensorHom := fun {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ => by
      apply hExt
      change (hilbertTensorMap g₁.toCLM g₂.toCLM).comp (hilbertTensorMap f₁.toCLM f₂.toCLM) =
        hilbertTensorMap (g₁.toCLM.comp f₁.toCLM) (g₂.toCLM.comp f₂.toCLM)
      apply ContinuousLinearMap.coeFn_injective
      refine UniformSpace.Completion.denseRange_coe.equalizer (by fun_prop) (by fun_prop) ?_
      have hlin : ((hilbertTensorMap g₁.toCLM g₂.toCLM).comp
            (hilbertTensorMap f₁.toCLM f₂.toCLM)).toLinearMap.comp
            (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap =
          (hilbertTensorMap (g₁.toCLM.comp f₁.toCLM)
            (g₂.toCLM.comp f₂.toCLM)).toLinearMap.comp
            (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap :=
        TensorProduct.ext' fun x y => by
          change hilbertTensorMap g₁.toCLM g₂.toCLM (hilbertTensorMap f₁.toCLM f₂.toCLM ↑(x ⊗ₜ[ℂ] y)) =
            hilbertTensorMap (g₁.toCLM.comp f₁.toCLM) (g₂.toCLM.comp f₂.toCLM) ↑(x ⊗ₜ[ℂ] y)
          rw [hMap, hMap, hMap]; simp
      exact funext (LinearMap.congr_fun hlin))
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ => by
      apply hExt
      let eL : ((X₁.H ⊗[ℂ] X₂.H) ⊗[ℂ] X₃.H) →ₗᵢ[ℂ] HilbertTensor (HilbertTensor X₁.H X₂.H) X₃.H :=
        UniformSpace.Completion.toComplₗᵢ.comp
          (TensorProduct.mapIsometry UniformSpace.Completion.toComplₗᵢ LinearIsometry.id)
      have hdL : DenseRange eL :=
        UniformSpace.Completion.denseRange_coe.comp
          (hDenseMap _ _ UniformSpace.Completion.denseRange_coe denseRange_id)
          (UniformSpace.Completion.continuous_coe _)
      let lhs : HilbertTensor (HilbertTensor X₁.H X₂.H) X₃.H →L[ℂ]
          HilbertTensor Y₁.H (HilbertTensor Y₂.H Y₃.H) :=
        (hilbertTensorAssoc Y₁.H Y₂.H Y₃.H).toLinearIsometry.toContinuousLinearMap.comp
          (hilbertTensorMap (hilbertTensorMap f₁.toCLM f₂.toCLM) f₃.toCLM)
      let rhs : HilbertTensor (HilbertTensor X₁.H X₂.H) X₃.H →L[ℂ]
          HilbertTensor Y₁.H (HilbertTensor Y₂.H Y₃.H) :=
        (hilbertTensorMap f₁.toCLM (hilbertTensorMap f₂.toCLM f₃.toCLM)).comp
          (hilbertTensorAssoc X₁.H X₂.H X₃.H).toLinearIsometry.toContinuousLinearMap
      change lhs = rhs
      apply ContinuousLinearMap.coeFn_injective
      refine hdL.equalizer lhs.continuous rhs.continuous ?_
      have hlin : lhs.toLinearMap.comp eL.toLinearMap = rhs.toLinearMap.comp eL.toLinearMap :=
        TensorProduct.ext_threefold fun x y z => by
          change hilbertTensorAssoc Y₁.H Y₂.H Y₃.H
              (hilbertTensorMap (hilbertTensorMap f₁.toCLM f₂.toCLM) f₃.toCLM
                ((((x ⊗ₜ[ℂ] y : X₁.H ⊗[ℂ] X₂.H) : HilbertTensor X₁.H X₂.H) ⊗ₜ[ℂ] z :
                  HilbertTensor X₁.H X₂.H ⊗[ℂ] X₃.H) :
                  HilbertTensor (HilbertTensor X₁.H X₂.H) X₃.H)) =
            hilbertTensorMap f₁.toCLM (hilbertTensorMap f₂.toCLM f₃.toCLM)
              (hilbertTensorAssoc X₁.H X₂.H X₃.H
                ((((x ⊗ₜ[ℂ] y : X₁.H ⊗[ℂ] X₂.H) : HilbertTensor X₁.H X₂.H) ⊗ₜ[ℂ] z :
                  HilbertTensor X₁.H X₂.H ⊗[ℂ] X₃.H) :
                  HilbertTensor (HilbertTensor X₁.H X₂.H) X₃.H))
          rw [hMap, TensorProduct.mapL_tmul, hMap, TensorProduct.mapL_tmul, hAssocEq, hAssocEq,
            hMap, TensorProduct.mapL_tmul, hMap, TensorProduct.mapL_tmul]
      exact funext (LinearMap.congr_fun hlin))
    (leftUnitor_naturality := fun {X Y} f => by
      apply hExt
      let lhs : HilbertTensor (ULift.{u} ℂ) X.H →L[ℂ] Y.H :=
        (hilbertTensorLeftUnitor Y.H).toLinearIsometry.toContinuousLinearMap.comp
          (hilbertTensorMap (ContinuousLinearMap.id ℂ (ULift.{u} ℂ)) f.toCLM)
      let rhs : HilbertTensor (ULift.{u} ℂ) X.H →L[ℂ] Y.H :=
        f.toCLM.comp (hilbertTensorLeftUnitor X.H).toLinearIsometry.toContinuousLinearMap
      change lhs = rhs
      apply ContinuousLinearMap.coeFn_injective
      refine UniformSpace.Completion.denseRange_coe.equalizer lhs.continuous rhs.continuous ?_
      have hlin : lhs.toLinearMap.comp (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap =
          rhs.toLinearMap.comp (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap :=
        TensorProduct.ext' fun c x => by
          change hilbertTensorLeftUnitor Y.H
              (hilbertTensorMap (ContinuousLinearMap.id ℂ (ULift.{u} ℂ)) f.toCLM ↑(c ⊗ₜ[ℂ] x)) =
            f.toCLM (hilbertTensorLeftUnitor X.H ↑(c ⊗ₜ[ℂ] x))
          rw [hMap, TensorProduct.mapL_tmul, ContinuousLinearMap.id_apply, hLeftEq, hLeftEq, map_smul]
      exact funext (LinearMap.congr_fun hlin))
    (rightUnitor_naturality := fun {X Y} f => by
      apply hExt
      let lhs : HilbertTensor X.H (ULift.{u} ℂ) →L[ℂ] Y.H :=
        (hilbertTensorRightUnitor Y.H).toLinearIsometry.toContinuousLinearMap.comp
          (hilbertTensorMap f.toCLM (ContinuousLinearMap.id ℂ (ULift.{u} ℂ)))
      let rhs : HilbertTensor X.H (ULift.{u} ℂ) →L[ℂ] Y.H :=
        f.toCLM.comp (hilbertTensorRightUnitor X.H).toLinearIsometry.toContinuousLinearMap
      change lhs = rhs
      apply ContinuousLinearMap.coeFn_injective
      refine UniformSpace.Completion.denseRange_coe.equalizer lhs.continuous rhs.continuous ?_
      have hlin : lhs.toLinearMap.comp (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap =
          rhs.toLinearMap.comp (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap :=
        TensorProduct.ext' fun x c => by
          change hilbertTensorRightUnitor Y.H
              (hilbertTensorMap f.toCLM (ContinuousLinearMap.id ℂ (ULift.{u} ℂ)) ↑(x ⊗ₜ[ℂ] c)) =
            f.toCLM (hilbertTensorRightUnitor X.H ↑(x ⊗ₜ[ℂ] c))
          rw [hMap, TensorProduct.mapL_tmul, ContinuousLinearMap.id_apply, hRightEq, hRightEq, map_smul]
      exact funext (LinearMap.congr_fun hlin))
    (pentagon := fun W X Y Z => by
      apply hExt
      let eL3 : ((W.H ⊗[ℂ] X.H) ⊗[ℂ] Y.H) →ₗᵢ[ℂ] HilbertTensor (HilbertTensor W.H X.H) Y.H :=
        UniformSpace.Completion.toComplₗᵢ.comp
          (TensorProduct.mapIsometry UniformSpace.Completion.toComplₗᵢ LinearIsometry.id)
      have hdL3 : DenseRange eL3 :=
        UniformSpace.Completion.denseRange_coe.comp
          (hDenseMap _ _ UniformSpace.Completion.denseRange_coe denseRange_id)
          (UniformSpace.Completion.continuous_coe _)
      letI : NormedAddCommGroup ((W.H ⊗[ℂ] X.H) ⊗[ℂ] Y.H) := inferInstance
      letI : InnerProductSpace ℂ ((W.H ⊗[ℂ] X.H) ⊗[ℂ] Y.H) := inferInstance
      let eL4 : (((W.H ⊗[ℂ] X.H) ⊗[ℂ] Y.H) ⊗[ℂ] Z.H) →ₗᵢ[ℂ]
          HilbertTensor (HilbertTensor (HilbertTensor W.H X.H) Y.H) Z.H :=
        UniformSpace.Completion.toComplₗᵢ.comp (TensorProduct.mapIsometry eL3 LinearIsometry.id)
      have hdL4 : DenseRange eL4 :=
        UniformSpace.Completion.denseRange_coe.comp
          (hDenseMap _ _ hdL3 denseRange_id) (UniformSpace.Completion.continuous_coe _)
      let lhs : HilbertTensor (HilbertTensor (HilbertTensor W.H X.H) Y.H) Z.H →L[ℂ]
          HilbertTensor W.H (HilbertTensor X.H (HilbertTensor Y.H Z.H)) :=
        (hilbertTensorMap (ContinuousLinearMap.id ℂ W.H)
            (hilbertTensorAssoc X.H Y.H Z.H).toLinearIsometry.toContinuousLinearMap).comp
          ((hilbertTensorAssoc W.H (HilbertTensor X.H Y.H) Z.H).toLinearIsometry.toContinuousLinearMap.comp
            (hilbertTensorMap (hilbertTensorAssoc W.H X.H Y.H).toLinearIsometry.toContinuousLinearMap
              (ContinuousLinearMap.id ℂ Z.H)))
      let rhs : HilbertTensor (HilbertTensor (HilbertTensor W.H X.H) Y.H) Z.H →L[ℂ]
          HilbertTensor W.H (HilbertTensor X.H (HilbertTensor Y.H Z.H)) :=
        (hilbertTensorAssoc W.H X.H (HilbertTensor Y.H Z.H)).toLinearIsometry.toContinuousLinearMap.comp
          (hilbertTensorAssoc (HilbertTensor W.H X.H) Y.H Z.H).toLinearIsometry.toContinuousLinearMap
      change lhs = rhs
      apply ContinuousLinearMap.coeFn_injective
      refine hdL4.equalizer lhs.continuous rhs.continuous ?_
      have hlin : lhs.toLinearMap.comp eL4.toLinearMap = rhs.toLinearMap.comp eL4.toLinearMap := by
        refine TensorProduct.ext' fun t z => ?_
        refine TensorProduct.induction_on t (by simp) (fun s y => ?_)
          (fun a b ha hb => by simp only [TensorProduct.add_tmul, map_add, ha, hb])
        refine TensorProduct.induction_on s (by simp) (fun w x => ?_)
          (fun a b ha hb => by simp only [TensorProduct.add_tmul, map_add, ha, hb])
        change hilbertTensorMap (ContinuousLinearMap.id ℂ W.H)
            (hilbertTensorAssoc X.H Y.H Z.H).toLinearIsometry.toContinuousLinearMap
            (hilbertTensorAssoc W.H (HilbertTensor X.H Y.H) Z.H
              (hilbertTensorMap (hilbertTensorAssoc W.H X.H Y.H).toLinearIsometry.toContinuousLinearMap
                (ContinuousLinearMap.id ℂ Z.H)
                ((((((w ⊗ₜ[ℂ] x : W.H ⊗[ℂ] X.H) : HilbertTensor W.H X.H) ⊗ₜ[ℂ] y :
                  HilbertTensor W.H X.H ⊗[ℂ] Y.H) : HilbertTensor (HilbertTensor W.H X.H) Y.H) ⊗ₜ[ℂ] z :
                  HilbertTensor (HilbertTensor W.H X.H) Y.H ⊗[ℂ] Z.H) :
                  HilbertTensor (HilbertTensor (HilbertTensor W.H X.H) Y.H) Z.H))) =
          hilbertTensorAssoc W.H X.H (HilbertTensor Y.H Z.H)
            (hilbertTensorAssoc (HilbertTensor W.H X.H) Y.H Z.H
              ((((((w ⊗ₜ[ℂ] x : W.H ⊗[ℂ] X.H) : HilbertTensor W.H X.H) ⊗ₜ[ℂ] y :
                HilbertTensor W.H X.H ⊗[ℂ] Y.H) : HilbertTensor (HilbertTensor W.H X.H) Y.H) ⊗ₜ[ℂ] z :
                HilbertTensor (HilbertTensor W.H X.H) Y.H ⊗[ℂ] Z.H) :
                HilbertTensor (HilbertTensor (HilbertTensor W.H X.H) Y.H) Z.H))
        have hs1 : hilbertTensorMap (hilbertTensorAssoc W.H X.H Y.H).toLinearIsometry.toContinuousLinearMap
            (ContinuousLinearMap.id ℂ Z.H)
            ((((((w ⊗ₜ[ℂ] x : W.H ⊗[ℂ] X.H) : HilbertTensor W.H X.H) ⊗ₜ[ℂ] y :
              HilbertTensor W.H X.H ⊗[ℂ] Y.H) : HilbertTensor (HilbertTensor W.H X.H) Y.H) ⊗ₜ[ℂ] z :
              HilbertTensor (HilbertTensor W.H X.H) Y.H ⊗[ℂ] Z.H) :
              HilbertTensor (HilbertTensor (HilbertTensor W.H X.H) Y.H) Z.H) =
            ((((w ⊗ₜ[ℂ] ((x ⊗ₜ[ℂ] y : X.H ⊗[ℂ] Y.H) : HilbertTensor X.H Y.H) :
              W.H ⊗[ℂ] HilbertTensor X.H Y.H) : HilbertTensor W.H (HilbertTensor X.H Y.H)) ⊗ₜ[ℂ] z :
              HilbertTensor W.H (HilbertTensor X.H Y.H) ⊗[ℂ] Z.H) :
              HilbertTensor (HilbertTensor W.H (HilbertTensor X.H Y.H)) Z.H) := by
          rw [hMap, TensorProduct.mapL_tmul, ContinuousLinearMap.id_apply]
          congr 2
          exact hAssocEq w x y
        have hs2 : hilbertTensorAssoc W.H (HilbertTensor X.H Y.H) Z.H
            ((((w ⊗ₜ[ℂ] ((x ⊗ₜ[ℂ] y : X.H ⊗[ℂ] Y.H) : HilbertTensor X.H Y.H) :
              W.H ⊗[ℂ] HilbertTensor X.H Y.H) : HilbertTensor W.H (HilbertTensor X.H Y.H)) ⊗ₜ[ℂ] z :
              HilbertTensor W.H (HilbertTensor X.H Y.H) ⊗[ℂ] Z.H) :
              HilbertTensor (HilbertTensor W.H (HilbertTensor X.H Y.H)) Z.H) =
            ((w ⊗ₜ[ℂ] ((((x ⊗ₜ[ℂ] y : X.H ⊗[ℂ] Y.H) : HilbertTensor X.H Y.H) ⊗ₜ[ℂ] z :
              HilbertTensor X.H Y.H ⊗[ℂ] Z.H) : HilbertTensor (HilbertTensor X.H Y.H) Z.H) :
              W.H ⊗[ℂ] HilbertTensor (HilbertTensor X.H Y.H) Z.H) :
              HilbertTensor W.H (HilbertTensor (HilbertTensor X.H Y.H) Z.H)) :=
          hAssocEq w ((x ⊗ₜ[ℂ] y : X.H ⊗[ℂ] Y.H) : HilbertTensor X.H Y.H) z
        have hs3 : hilbertTensorMap (ContinuousLinearMap.id ℂ W.H)
            (hilbertTensorAssoc X.H Y.H Z.H).toLinearIsometry.toContinuousLinearMap
            ((w ⊗ₜ[ℂ] ((((x ⊗ₜ[ℂ] y : X.H ⊗[ℂ] Y.H) : HilbertTensor X.H Y.H) ⊗ₜ[ℂ] z :
              HilbertTensor X.H Y.H ⊗[ℂ] Z.H) : HilbertTensor (HilbertTensor X.H Y.H) Z.H) :
              W.H ⊗[ℂ] HilbertTensor (HilbertTensor X.H Y.H) Z.H) :
              HilbertTensor W.H (HilbertTensor (HilbertTensor X.H Y.H) Z.H)) =
            ((w ⊗ₜ[ℂ] ((x ⊗ₜ[ℂ] ((y ⊗ₜ[ℂ] z : Y.H ⊗[ℂ] Z.H) : HilbertTensor Y.H Z.H) :
              X.H ⊗[ℂ] HilbertTensor Y.H Z.H) : HilbertTensor X.H (HilbertTensor Y.H Z.H)) :
              W.H ⊗[ℂ] HilbertTensor X.H (HilbertTensor Y.H Z.H)) :
              HilbertTensor W.H (HilbertTensor X.H (HilbertTensor Y.H Z.H))) := by
          rw [hMap, TensorProduct.mapL_tmul, ContinuousLinearMap.id_apply]
          congr 2
          exact hAssocEq x y z
        have hs4 : hilbertTensorAssoc (HilbertTensor W.H X.H) Y.H Z.H
            ((((((w ⊗ₜ[ℂ] x : W.H ⊗[ℂ] X.H) : HilbertTensor W.H X.H) ⊗ₜ[ℂ] y :
              HilbertTensor W.H X.H ⊗[ℂ] Y.H) : HilbertTensor (HilbertTensor W.H X.H) Y.H) ⊗ₜ[ℂ] z :
              HilbertTensor (HilbertTensor W.H X.H) Y.H ⊗[ℂ] Z.H) :
              HilbertTensor (HilbertTensor (HilbertTensor W.H X.H) Y.H) Z.H) =
            ((((w ⊗ₜ[ℂ] x : W.H ⊗[ℂ] X.H) : HilbertTensor W.H X.H) ⊗ₜ[ℂ]
              ((y ⊗ₜ[ℂ] z : Y.H ⊗[ℂ] Z.H) : HilbertTensor Y.H Z.H) :
              HilbertTensor W.H X.H ⊗[ℂ] HilbertTensor Y.H Z.H) :
              HilbertTensor (HilbertTensor W.H X.H) (HilbertTensor Y.H Z.H)) :=
          hAssocEq ((w ⊗ₜ[ℂ] x : W.H ⊗[ℂ] X.H) : HilbertTensor W.H X.H) y z
        have hs5 : hilbertTensorAssoc W.H X.H (HilbertTensor Y.H Z.H)
            ((((w ⊗ₜ[ℂ] x : W.H ⊗[ℂ] X.H) : HilbertTensor W.H X.H) ⊗ₜ[ℂ]
              ((y ⊗ₜ[ℂ] z : Y.H ⊗[ℂ] Z.H) : HilbertTensor Y.H Z.H) :
              HilbertTensor W.H X.H ⊗[ℂ] HilbertTensor Y.H Z.H) :
              HilbertTensor (HilbertTensor W.H X.H) (HilbertTensor Y.H Z.H)) =
            ((w ⊗ₜ[ℂ] ((x ⊗ₜ[ℂ] ((y ⊗ₜ[ℂ] z : Y.H ⊗[ℂ] Z.H) : HilbertTensor Y.H Z.H) :
              X.H ⊗[ℂ] HilbertTensor Y.H Z.H) : HilbertTensor X.H (HilbertTensor Y.H Z.H)) :
              W.H ⊗[ℂ] HilbertTensor X.H (HilbertTensor Y.H Z.H)) :
              HilbertTensor W.H (HilbertTensor X.H (HilbertTensor Y.H Z.H))) :=
          hAssocEq w x ((y ⊗ₜ[ℂ] z : Y.H ⊗[ℂ] Z.H) : HilbertTensor Y.H Z.H)
        rw [hs1, hs2, hs3, hs4, hs5]
      exact funext (LinearMap.congr_fun hlin))
    (triangle := fun X Y => by
      apply hExt
      let eL : ((X.H ⊗[ℂ] ULift.{u} ℂ) ⊗[ℂ] Y.H) →ₗᵢ[ℂ]
          HilbertTensor (HilbertTensor X.H (ULift.{u} ℂ)) Y.H :=
        UniformSpace.Completion.toComplₗᵢ.comp
          (TensorProduct.mapIsometry UniformSpace.Completion.toComplₗᵢ LinearIsometry.id)
      have hdL : DenseRange eL :=
        UniformSpace.Completion.denseRange_coe.comp
          (hDenseMap _ _ UniformSpace.Completion.denseRange_coe denseRange_id)
          (UniformSpace.Completion.continuous_coe _)
      let lhs : HilbertTensor (HilbertTensor X.H (ULift.{u} ℂ)) Y.H →L[ℂ] HilbertTensor X.H Y.H :=
        (hilbertTensorMap (ContinuousLinearMap.id ℂ X.H)
            (hilbertTensorLeftUnitor Y.H).toLinearIsometry.toContinuousLinearMap).comp
          (hilbertTensorAssoc X.H (ULift.{u} ℂ) Y.H).toLinearIsometry.toContinuousLinearMap
      let rhs : HilbertTensor (HilbertTensor X.H (ULift.{u} ℂ)) Y.H →L[ℂ] HilbertTensor X.H Y.H :=
        hilbertTensorMap (hilbertTensorRightUnitor X.H).toLinearIsometry.toContinuousLinearMap
          (ContinuousLinearMap.id ℂ Y.H)
      change lhs = rhs
      apply ContinuousLinearMap.coeFn_injective
      refine hdL.equalizer lhs.continuous rhs.continuous ?_
      have hlin : lhs.toLinearMap.comp eL.toLinearMap = rhs.toLinearMap.comp eL.toLinearMap :=
        TensorProduct.ext_threefold fun x c y => by
          change hilbertTensorMap (ContinuousLinearMap.id ℂ X.H)
              (hilbertTensorLeftUnitor Y.H).toLinearIsometry.toContinuousLinearMap
              (hilbertTensorAssoc X.H (ULift.{u} ℂ) Y.H
                ((((x ⊗ₜ[ℂ] c : X.H ⊗[ℂ] ULift.{u} ℂ) : HilbertTensor X.H (ULift.{u} ℂ)) ⊗ₜ[ℂ] y :
                  HilbertTensor X.H (ULift.{u} ℂ) ⊗[ℂ] Y.H) :
                  HilbertTensor (HilbertTensor X.H (ULift.{u} ℂ)) Y.H)) =
            hilbertTensorMap (hilbertTensorRightUnitor X.H).toLinearIsometry.toContinuousLinearMap
              (ContinuousLinearMap.id ℂ Y.H)
              ((((x ⊗ₜ[ℂ] c : X.H ⊗[ℂ] ULift.{u} ℂ) : HilbertTensor X.H (ULift.{u} ℂ)) ⊗ₜ[ℂ] y :
                HilbertTensor X.H (ULift.{u} ℂ) ⊗[ℂ] Y.H) :
                HilbertTensor (HilbertTensor X.H (ULift.{u} ℂ)) Y.H)
          rw [hAssocEq, hMap, hMap, TensorProduct.mapL_tmul, TensorProduct.mapL_tmul,
            ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
            LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
            LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
            hLeftEq, hRightEq, TensorProduct.smul_tmul]
      exact funext (LinearMap.congr_fun hlin))

set_option maxHeartbeats 1600000 in
noncomputable instance instBraidedCategoryUnitaryRep (G : Type u) [Group G] [TopologicalSpace G] :
    CategoryTheory.BraidedCategory (UnitaryRep G) :=
  have hExt : ∀ {A B : UnitaryRep G} {u v : A ⟶ B}, u.toCLM = v.toCLM → u = v := by
    intro A B ⟨t₁, _⟩ ⟨t₂, _⟩ h; subst h; rfl
  have hDenseMap : ∀ {A A' B B' : Type u} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
      [NormedAddCommGroup A'] [InnerProductSpace ℂ A']
      [NormedAddCommGroup B] [InnerProductSpace ℂ B]
      [NormedAddCommGroup B'] [InnerProductSpace ℂ B']
      (f : A →ₗᵢ[ℂ] A') (g : B →ₗᵢ[ℂ] B'),
      DenseRange f → DenseRange g → DenseRange (TensorProduct.mapIsometry f g) := by
    intro A A' B B' _ _ _ _ _ _ _ _ f g hf hg w
    change w ∈ (LinearMap.range (TensorProduct.mapIsometry f g).toLinearMap).topologicalClosure
    refine TensorProduct.induction_on w (zero_mem _) (fun a' b' => ?_)
      (fun _ _ h₁ h₂ => add_mem h₁ h₂)
    refine hf.induction_on a' ?_ (fun a => ?_)
    · exact (Submodule.isClosed_topologicalClosure _).preimage
        (TensorProduct.continuous_tmul.comp (continuous_id.prodMk continuous_const))
    · refine hg.induction_on b' ?_ (fun b => subset_closure ⟨a ⊗ₜ[ℂ] b, rfl⟩)
      exact (Submodule.isClosed_topologicalClosure _).preimage
        (TensorProduct.continuous_tmul.comp (continuous_const.prodMk continuous_id))
  have hMap : ∀ {E E' F F' : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
      [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
      (f : E →L[ℂ] E') (g : F →L[ℂ] F') (w : E ⊗[ℂ] F),
      hilbertTensorMap f g (w : HilbertTensor E F) =
      ((TensorProduct.mapL f g w : E' ⊗[ℂ] F') : HilbertTensor E' F') := fun f g w =>
    ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
      (UniformSpace.Completion.isUniformInducing_coe _) w
  have hCongr : ∀ {E E' F F' : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
      [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
      (f : E ≃ₗᵢ[ℂ] E') (g : F ≃ₗᵢ[ℂ] F') (w : E ⊗[ℂ] F),
      hilbertTensorCongr f g (w : HilbertTensor E F) =
      ((TensorProduct.congrIsometry f g w : E' ⊗[ℂ] F') : HilbertTensor E' F') := fun f g w =>
    LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ w
  have hBraidEq : ∀ {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      (w : E ⊗[ℂ] F),
      hilbertTensorBraiding E F (w : HilbertTensor E F) =
      ((TensorProduct.commIsometry ℂ E F w : F ⊗[ℂ] E) : HilbertTensor F E) := fun w =>
    LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ w
  have hAssocEq : ∀ {E F H : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (x : E) (y : F) (z : H),
      hilbertTensorAssoc E F H
        ((((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : HilbertTensor E F) ⊗ₜ[ℂ] z :
          HilbertTensor E F ⊗[ℂ] H) : HilbertTensor (HilbertTensor E F) H) =
        ((x ⊗ₜ[ℂ] ((y ⊗ₜ[ℂ] z : F ⊗[ℂ] H) : HilbertTensor F H) :
          E ⊗[ℂ] HilbertTensor F H) : HilbertTensor E (HilbertTensor F H)) := fun x y z =>
    LinearEquiv.extendOfIsometry_eq _ _ _ _ _
      (fun w => by
        change ‖(UniformSpace.Completion.toComplₗᵢ.comp
          (TensorProduct.mapIsometry LinearIsometry.id UniformSpace.Completion.toComplₗᵢ))
            (TensorProduct.assocIsometry ℂ _ _ _ w)‖ =
          ‖(UniformSpace.Completion.toComplₗᵢ.comp
            (TensorProduct.mapIsometry UniformSpace.Completion.toComplₗᵢ LinearIsometry.id)) w‖
        rw [LinearIsometry.norm_map, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map])
      ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)
  have hAssocSymmEq : ∀ {E F H : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (x : E) (y : F) (z : H),
      (hilbertTensorAssoc E F H).symm
        ((x ⊗ₜ[ℂ] ((y ⊗ₜ[ℂ] z : F ⊗[ℂ] H) : HilbertTensor F H) :
          E ⊗[ℂ] HilbertTensor F H) : HilbertTensor E (HilbertTensor F H)) =
        ((((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : HilbertTensor E F) ⊗ₜ[ℂ] z :
          HilbertTensor E F ⊗[ℂ] H) : HilbertTensor (HilbertTensor E F) H) := fun x y z =>
    LinearEquiv.extendOfIsometry_symm_eq _ _ _ _ _
      (fun w => by
        change ‖(UniformSpace.Completion.toComplₗᵢ.comp
          (TensorProduct.mapIsometry LinearIsometry.id UniformSpace.Completion.toComplₗᵢ))
            (TensorProduct.assocIsometry ℂ _ _ _ w)‖ =
          ‖(UniformSpace.Completion.toComplₗᵢ.comp
            (TensorProduct.mapIsometry UniformSpace.Completion.toComplₗᵢ LinearIsometry.id)) w‖
        rw [LinearIsometry.norm_map, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map])
      (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z))
  let hBraid (X Y : UnitaryRep G) : X ⊗ Y ≅ Y ⊗ X :=
    let homMap : X ⊗ Y ⟶ Y ⊗ X :=
      { toCLM := (hilbertTensorBraiding X.H Y.H).toLinearIsometry.toContinuousLinearMap
        equivariant := fun a => by
          intro (z : HilbertTensor X.H Y.H)
          change hilbertTensorBraiding X.H Y.H (hilbertTensorCongr (X.act a) (Y.act a) z) =
            hilbertTensorCongr (Y.act a) (X.act a) (hilbertTensorBraiding X.H Y.H z)
          refine UniformSpace.Completion.induction_on z
            (isClosed_eq ((hilbertTensorBraiding X.H Y.H).continuous.comp
                (hilbertTensorCongr (X.act a) (Y.act a)).continuous)
              ((hilbertTensorCongr (Y.act a) (X.act a)).continuous.comp
                (hilbertTensorBraiding X.H Y.H).continuous)) ?_
          intro w
          rw [hCongr, hBraidEq, hBraidEq, hCongr]
          congr 1
          refine TensorProduct.induction_on w (by simp) (fun x y => by simp) (fun w₁ w₂ h₁ h₂ => by
            simp only [map_add, h₁, h₂]) }
    let invMap : Y ⊗ X ⟶ X ⊗ Y :=
      { toCLM := (hilbertTensorBraiding X.H Y.H).symm.toLinearIsometry.toContinuousLinearMap
        equivariant := fun a z => by
          apply (hilbertTensorBraiding X.H Y.H).injective
          dsimp only [CategoryTheory.MonoidalCategoryStruct.tensorObj, tensorUnitaryRep] at z ⊢
          have h1 : (hilbertTensorBraiding X.H Y.H)
              ((hilbertTensorBraiding X.H Y.H).symm (hilbertTensorCongr (Y.act a) (X.act a) z)) =
              hilbertTensorCongr (Y.act a) (X.act a) z :=
            (hilbertTensorBraiding X.H Y.H).apply_symm_apply _
          have h2 : (hilbertTensorBraiding X.H Y.H)
              (hilbertTensorCongr (X.act a) (Y.act a) ((hilbertTensorBraiding X.H Y.H).symm z)) =
              hilbertTensorCongr (Y.act a) (X.act a)
                ((hilbertTensorBraiding X.H Y.H) ((hilbertTensorBraiding X.H Y.H).symm z)) :=
            homMap.equivariant a ((hilbertTensorBraiding X.H Y.H).symm z)
          change (hilbertTensorBraiding X.H Y.H)
              ((hilbertTensorBraiding X.H Y.H).symm (hilbertTensorCongr (Y.act a) (X.act a) z)) =
            (hilbertTensorBraiding X.H Y.H)
              (hilbertTensorCongr (X.act a) (Y.act a) ((hilbertTensorBraiding X.H Y.H).symm z))
          rw [h1, h2, (hilbertTensorBraiding X.H Y.H).apply_symm_apply] }
    { hom := homMap
      inv := invMap
      hom_inv_id := by
        apply hExt; ext z; exact (hilbertTensorBraiding X.H Y.H).symm_apply_apply z
      inv_hom_id := by
        apply hExt; ext z; exact (hilbertTensorBraiding X.H Y.H).apply_symm_apply z }
  { braiding := hBraid
    braiding_naturality_right := fun X {Y Z} f => by
      apply hExt
      let lhs : HilbertTensor X.H Y.H →L[ℂ] HilbertTensor Z.H X.H :=
        (hilbertTensorBraiding X.H Z.H).toLinearIsometry.toContinuousLinearMap.comp
          (hilbertTensorMap (ContinuousLinearMap.id ℂ X.H) f.toCLM)
      let rhs : HilbertTensor X.H Y.H →L[ℂ] HilbertTensor Z.H X.H :=
        (hilbertTensorMap f.toCLM (ContinuousLinearMap.id ℂ X.H)).comp
          (hilbertTensorBraiding X.H Y.H).toLinearIsometry.toContinuousLinearMap
      change lhs = rhs
      apply ContinuousLinearMap.coeFn_injective
      refine UniformSpace.Completion.denseRange_coe.equalizer lhs.continuous rhs.continuous ?_
      have hlin : lhs.toLinearMap.comp (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap =
          rhs.toLinearMap.comp (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap :=
        TensorProduct.ext' fun x y => by
          change hilbertTensorBraiding X.H Z.H
              (hilbertTensorMap (ContinuousLinearMap.id ℂ X.H) f.toCLM ↑(x ⊗ₜ[ℂ] y)) =
            hilbertTensorMap f.toCLM (ContinuousLinearMap.id ℂ X.H)
              (hilbertTensorBraiding X.H Y.H ↑(x ⊗ₜ[ℂ] y))
          rw [hMap, hBraidEq, hBraidEq, hMap]; simp
      exact funext (LinearMap.congr_fun hlin)
    braiding_naturality_left := fun {X Y} f Z => by
      apply hExt
      let lhs : HilbertTensor X.H Z.H →L[ℂ] HilbertTensor Z.H Y.H :=
        (hilbertTensorBraiding Y.H Z.H).toLinearIsometry.toContinuousLinearMap.comp
          (hilbertTensorMap f.toCLM (ContinuousLinearMap.id ℂ Z.H))
      let rhs : HilbertTensor X.H Z.H →L[ℂ] HilbertTensor Z.H Y.H :=
        (hilbertTensorMap (ContinuousLinearMap.id ℂ Z.H) f.toCLM).comp
          (hilbertTensorBraiding X.H Z.H).toLinearIsometry.toContinuousLinearMap
      change lhs = rhs
      apply ContinuousLinearMap.coeFn_injective
      refine UniformSpace.Completion.denseRange_coe.equalizer lhs.continuous rhs.continuous ?_
      have hlin : lhs.toLinearMap.comp (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap =
          rhs.toLinearMap.comp (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap :=
        TensorProduct.ext' fun x z => by
          change hilbertTensorBraiding Y.H Z.H
              (hilbertTensorMap f.toCLM (ContinuousLinearMap.id ℂ Z.H) ↑(x ⊗ₜ[ℂ] z)) =
            hilbertTensorMap (ContinuousLinearMap.id ℂ Z.H) f.toCLM
              (hilbertTensorBraiding X.H Z.H ↑(x ⊗ₜ[ℂ] z))
          rw [hMap, hBraidEq, hBraidEq, hMap]; simp
      exact funext (LinearMap.congr_fun hlin)
    hexagon_forward := fun X Y Z => by
      apply hExt
      let eL : ((X.H ⊗[ℂ] Y.H) ⊗[ℂ] Z.H) →ₗᵢ[ℂ] HilbertTensor (HilbertTensor X.H Y.H) Z.H :=
        UniformSpace.Completion.toComplₗᵢ.comp
          (TensorProduct.mapIsometry UniformSpace.Completion.toComplₗᵢ LinearIsometry.id)
      have hdL : DenseRange eL :=
        UniformSpace.Completion.denseRange_coe.comp
          (hDenseMap _ _ UniformSpace.Completion.denseRange_coe denseRange_id)
          (UniformSpace.Completion.continuous_coe _)
      let lhs : HilbertTensor (HilbertTensor X.H Y.H) Z.H →L[ℂ]
          HilbertTensor Y.H (HilbertTensor Z.H X.H) :=
        (hilbertTensorAssoc Y.H Z.H X.H).toLinearIsometry.toContinuousLinearMap.comp
          ((hilbertTensorBraiding X.H (HilbertTensor Y.H Z.H)).toLinearIsometry.toContinuousLinearMap.comp
            (hilbertTensorAssoc X.H Y.H Z.H).toLinearIsometry.toContinuousLinearMap)
      let rhs : HilbertTensor (HilbertTensor X.H Y.H) Z.H →L[ℂ]
          HilbertTensor Y.H (HilbertTensor Z.H X.H) :=
        (hilbertTensorMap (ContinuousLinearMap.id ℂ Y.H)
            (hilbertTensorBraiding X.H Z.H).toLinearIsometry.toContinuousLinearMap).comp
          ((hilbertTensorAssoc Y.H X.H Z.H).toLinearIsometry.toContinuousLinearMap.comp
            (hilbertTensorMap (hilbertTensorBraiding X.H Y.H).toLinearIsometry.toContinuousLinearMap
              (ContinuousLinearMap.id ℂ Z.H)))
      change lhs = rhs
      apply ContinuousLinearMap.coeFn_injective
      refine hdL.equalizer lhs.continuous rhs.continuous ?_
      have hlin : lhs.toLinearMap.comp eL.toLinearMap = rhs.toLinearMap.comp eL.toLinearMap :=
        TensorProduct.ext_threefold fun x y z => by
          change hilbertTensorAssoc Y.H Z.H X.H
              (hilbertTensorBraiding X.H (HilbertTensor Y.H Z.H)
                (hilbertTensorAssoc X.H Y.H Z.H
                  ((((x ⊗ₜ[ℂ] y : X.H ⊗[ℂ] Y.H) : HilbertTensor X.H Y.H) ⊗ₜ[ℂ] z :
                    HilbertTensor X.H Y.H ⊗[ℂ] Z.H) : HilbertTensor (HilbertTensor X.H Y.H) Z.H))) =
            hilbertTensorMap (ContinuousLinearMap.id ℂ Y.H)
              (hilbertTensorBraiding X.H Z.H).toLinearIsometry.toContinuousLinearMap
              (hilbertTensorAssoc Y.H X.H Z.H
                (hilbertTensorMap (hilbertTensorBraiding X.H Y.H).toLinearIsometry.toContinuousLinearMap
                  (ContinuousLinearMap.id ℂ Z.H)
                  ((((x ⊗ₜ[ℂ] y : X.H ⊗[ℂ] Y.H) : HilbertTensor X.H Y.H) ⊗ₜ[ℂ] z :
                    HilbertTensor X.H Y.H ⊗[ℂ] Z.H) : HilbertTensor (HilbertTensor X.H Y.H) Z.H)))
          rw [hAssocEq, hBraidEq, TensorProduct.commIsometry_apply, TensorProduct.comm_tmul, hAssocEq,
            hMap, TensorProduct.mapL_tmul, ContinuousLinearMap.id_apply,
            LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
            hBraidEq, TensorProduct.commIsometry_apply, TensorProduct.comm_tmul, hAssocEq,
            hMap, TensorProduct.mapL_tmul, ContinuousLinearMap.id_apply,
            LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
            hBraidEq, TensorProduct.commIsometry_apply, TensorProduct.comm_tmul]
      exact funext (LinearMap.congr_fun hlin)
    hexagon_reverse := fun X Y Z => by
      apply hExt
      let eR : (X.H ⊗[ℂ] (Y.H ⊗[ℂ] Z.H)) →ₗᵢ[ℂ] HilbertTensor X.H (HilbertTensor Y.H Z.H) :=
        UniformSpace.Completion.toComplₗᵢ.comp
          (TensorProduct.mapIsometry LinearIsometry.id UniformSpace.Completion.toComplₗᵢ)
      have hdR : DenseRange eR :=
        UniformSpace.Completion.denseRange_coe.comp
          (hDenseMap _ _ denseRange_id UniformSpace.Completion.denseRange_coe)
          (UniformSpace.Completion.continuous_coe _)
      let lhs : HilbertTensor X.H (HilbertTensor Y.H Z.H) →L[ℂ]
          HilbertTensor (HilbertTensor Z.H X.H) Y.H :=
        (hilbertTensorAssoc Z.H X.H Y.H).symm.toLinearIsometry.toContinuousLinearMap.comp
          ((hilbertTensorBraiding (HilbertTensor X.H Y.H) Z.H).toLinearIsometry.toContinuousLinearMap.comp
            (hilbertTensorAssoc X.H Y.H Z.H).symm.toLinearIsometry.toContinuousLinearMap)
      let rhs : HilbertTensor X.H (HilbertTensor Y.H Z.H) →L[ℂ]
          HilbertTensor (HilbertTensor Z.H X.H) Y.H :=
        (hilbertTensorMap (hilbertTensorBraiding X.H Z.H).toLinearIsometry.toContinuousLinearMap
            (ContinuousLinearMap.id ℂ Y.H)).comp
          ((hilbertTensorAssoc X.H Z.H Y.H).symm.toLinearIsometry.toContinuousLinearMap.comp
            (hilbertTensorMap (ContinuousLinearMap.id ℂ X.H)
              (hilbertTensorBraiding Y.H Z.H).toLinearIsometry.toContinuousLinearMap))
      change lhs = rhs
      apply ContinuousLinearMap.coeFn_injective
      refine hdR.equalizer lhs.continuous rhs.continuous ?_
      have hlin : lhs.toLinearMap.comp eR.toLinearMap = rhs.toLinearMap.comp eR.toLinearMap :=
        TensorProduct.ext_threefold' fun x y z => by
          change (hilbertTensorAssoc Z.H X.H Y.H).symm
              (hilbertTensorBraiding (HilbertTensor X.H Y.H) Z.H
                ((hilbertTensorAssoc X.H Y.H Z.H).symm
                  ((x ⊗ₜ[ℂ] ((y ⊗ₜ[ℂ] z : Y.H ⊗[ℂ] Z.H) : HilbertTensor Y.H Z.H) :
                    X.H ⊗[ℂ] HilbertTensor Y.H Z.H) : HilbertTensor X.H (HilbertTensor Y.H Z.H)))) =
            hilbertTensorMap (hilbertTensorBraiding X.H Z.H).toLinearIsometry.toContinuousLinearMap
              (ContinuousLinearMap.id ℂ Y.H)
              ((hilbertTensorAssoc X.H Z.H Y.H).symm
                (hilbertTensorMap (ContinuousLinearMap.id ℂ X.H)
                  (hilbertTensorBraiding Y.H Z.H).toLinearIsometry.toContinuousLinearMap
                  ((x ⊗ₜ[ℂ] ((y ⊗ₜ[ℂ] z : Y.H ⊗[ℂ] Z.H) : HilbertTensor Y.H Z.H) :
                    X.H ⊗[ℂ] HilbertTensor Y.H Z.H) : HilbertTensor X.H (HilbertTensor Y.H Z.H))))
          rw [hAssocSymmEq, hBraidEq, TensorProduct.commIsometry_apply, TensorProduct.comm_tmul,
            hAssocSymmEq, hMap, TensorProduct.mapL_tmul, ContinuousLinearMap.id_apply,
            LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
            hBraidEq, TensorProduct.commIsometry_apply, TensorProduct.comm_tmul, hAssocSymmEq,
            hMap, TensorProduct.mapL_tmul, ContinuousLinearMap.id_apply,
            LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
            hBraidEq, TensorProduct.commIsometry_apply, TensorProduct.comm_tmul]
      exact funext (LinearMap.congr_fun hlin) }

noncomputable instance instSymmetricCategoryUnitaryRep (G : Type u) [Group G] [TopologicalSpace G] :
    CategoryTheory.SymmetricCategory (UnitaryRep G) where
  symmetry X Y := by
    have hExt : ∀ {A B : UnitaryRep G} {u v : A ⟶ B}, u.toCLM = v.toCLM → u = v := by
      intro A B ⟨t₁, _⟩ ⟨t₂, _⟩ h; subst h; rfl
    have hBraidEq : ∀ {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        [NormedAddCommGroup F] [InnerProductSpace ℂ F] (w : E ⊗[ℂ] F),
        hilbertTensorBraiding E F (w : HilbertTensor E F) =
        ((TensorProduct.commIsometry ℂ E F w : F ⊗[ℂ] E) : HilbertTensor F E) := fun w =>
      LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ w
    apply hExt
    let lhs : HilbertTensor X.H Y.H →L[ℂ] HilbertTensor X.H Y.H :=
      (hilbertTensorBraiding Y.H X.H).toLinearIsometry.toContinuousLinearMap.comp
        (hilbertTensorBraiding X.H Y.H).toLinearIsometry.toContinuousLinearMap
    let rhs : HilbertTensor X.H Y.H →L[ℂ] HilbertTensor X.H Y.H :=
      ContinuousLinearMap.id ℂ (HilbertTensor X.H Y.H)
    change lhs = rhs
    apply ContinuousLinearMap.coeFn_injective
    refine UniformSpace.Completion.denseRange_coe.equalizer lhs.continuous rhs.continuous ?_
    have hlin : lhs.toLinearMap.comp (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap =
        rhs.toLinearMap.comp (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap :=
      TensorProduct.ext' fun x y => by
        change hilbertTensorBraiding Y.H X.H (hilbertTensorBraiding X.H Y.H ↑(x ⊗ₜ[ℂ] y)) =
          ↑(x ⊗ₜ[ℂ] y)
        rw [hBraidEq, hBraidEq]; simp
    exact funext (LinearMap.congr_fun hlin)

noncomputable instance instSymmetricMonoidalDaggerCategoryUnitaryRep
    (G : Type u) [Group G] [TopologicalSpace G] :
    SymmetricMonoidalDaggerCategory (UnitaryRep G) where
  dagger_tensorHom {X₁ Y₁ X₂ Y₂} f g := by
    have hExt : ∀ {A B : UnitaryRep G} {u v : A ⟶ B}, u.toCLM = v.toCLM → u = v := by
      intro A B ⟨t₁, _⟩ ⟨t₂, _⟩ h; subst h; rfl
    have hMap : ∀ {E E' F F' : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
        [NormedAddCommGroup F] [InnerProductSpace ℂ F]
        [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
        (p : E →L[ℂ] E') (q : F →L[ℂ] F') (w : E ⊗[ℂ] F),
        hilbertTensorMap p q (w : HilbertTensor E F) =
        ((TensorProduct.mapL p q w : E' ⊗[ℂ] F') : HilbertTensor E' F') := fun p q w =>
      ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
        (UniformSpace.Completion.isUniformInducing_coe _) w
    apply hExt
    change (hilbertTensorMap f.toCLM g.toCLM).adjoint =
      hilbertTensorMap f.toCLM.adjoint g.toCLM.adjoint
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    refine UniformSpace.Completion.induction_on₂ u v
      (isClosed_eq (Continuous.inner (by fun_prop) continuous_snd)
        (Continuous.inner continuous_fst (by fun_prop))) ?_
    intro w₁ w₂
    rw [hMap, hMap, UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe]
    refine TensorProduct.induction_on w₁ (by simp) (fun y₁ y₂ => ?_) (fun a b ha hb => by
      simp only [map_add, inner_add_left, ha, hb])
    refine TensorProduct.induction_on w₂ (by simp) (fun x₁ x₂ => ?_) (fun a b ha hb => by
      simp only [map_add, inner_add_right, ha, hb])
    simp [ContinuousLinearMap.adjoint_inner_left]
  dagger_associator X Y Z := by
    have hExt : ∀ {A B : UnitaryRep G} {u v : A ⟶ B}, u.toCLM = v.toCLM → u = v := by
      intro A B ⟨t₁, _⟩ ⟨t₂, _⟩ h; subst h; rfl
    apply hExt
    change (hilbertTensorAssoc X.H Y.H Z.H).toLinearIsometry.toContinuousLinearMap.adjoint =
      (hilbertTensorAssoc X.H Y.H Z.H).symm.toLinearIsometry.toContinuousLinearMap
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    calc
      inner ℂ ((hilbertTensorAssoc X.H Y.H Z.H).symm u) v
        = inner ℂ (hilbertTensorAssoc X.H Y.H Z.H ((hilbertTensorAssoc X.H Y.H Z.H).symm u))
            (hilbertTensorAssoc X.H Y.H Z.H v) :=
              ((hilbertTensorAssoc X.H Y.H Z.H).inner_map_map _ _).symm
      _ = inner ℂ u (hilbertTensorAssoc X.H Y.H Z.H v) := by
            rw [LinearIsometryEquiv.apply_symm_apply]
  dagger_leftUnitor X := by
    have hExt : ∀ {A B : UnitaryRep G} {u v : A ⟶ B}, u.toCLM = v.toCLM → u = v := by
      intro A B ⟨t₁, _⟩ ⟨t₂, _⟩ h; subst h; rfl
    apply hExt
    change (hilbertTensorLeftUnitor X.H).toLinearIsometry.toContinuousLinearMap.adjoint =
      (hilbertTensorLeftUnitor X.H).symm.toLinearIsometry.toContinuousLinearMap
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    calc
      inner ℂ ((hilbertTensorLeftUnitor X.H).symm u) v
        = inner ℂ (hilbertTensorLeftUnitor X.H ((hilbertTensorLeftUnitor X.H).symm u))
            (hilbertTensorLeftUnitor X.H v) :=
              ((hilbertTensorLeftUnitor X.H).inner_map_map _ _).symm
      _ = inner ℂ u (hilbertTensorLeftUnitor X.H v) := by
            rw [LinearIsometryEquiv.apply_symm_apply]
  dagger_rightUnitor X := by
    have hExt : ∀ {A B : UnitaryRep G} {u v : A ⟶ B}, u.toCLM = v.toCLM → u = v := by
      intro A B ⟨t₁, _⟩ ⟨t₂, _⟩ h; subst h; rfl
    apply hExt
    change (hilbertTensorRightUnitor X.H).toLinearIsometry.toContinuousLinearMap.adjoint =
      (hilbertTensorRightUnitor X.H).symm.toLinearIsometry.toContinuousLinearMap
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    calc
      inner ℂ ((hilbertTensorRightUnitor X.H).symm u) v
        = inner ℂ (hilbertTensorRightUnitor X.H ((hilbertTensorRightUnitor X.H).symm u))
            (hilbertTensorRightUnitor X.H v) :=
              ((hilbertTensorRightUnitor X.H).inner_map_map _ _).symm
      _ = inner ℂ u (hilbertTensorRightUnitor X.H v) := by
            rw [LinearIsometryEquiv.apply_symm_apply]
  dagger_braiding X Y := by
    have hExt : ∀ {A B : UnitaryRep G} {u v : A ⟶ B}, u.toCLM = v.toCLM → u = v := by
      intro A B ⟨t₁, _⟩ ⟨t₂, _⟩ h; subst h; rfl
    apply hExt
    change (hilbertTensorBraiding X.H Y.H).toLinearIsometry.toContinuousLinearMap.adjoint =
      (hilbertTensorBraiding X.H Y.H).symm.toLinearIsometry.toContinuousLinearMap
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    calc
      inner ℂ ((hilbertTensorBraiding X.H Y.H).symm u) v
        = inner ℂ (hilbertTensorBraiding X.H Y.H ((hilbertTensorBraiding X.H Y.H).symm u))
            (hilbertTensorBraiding X.H Y.H v) :=
              ((hilbertTensorBraiding X.H Y.H).inner_map_map _ _).symm
      _ = inner ℂ u (hilbertTensorBraiding X.H Y.H v) := by
            rw [LinearIsometryEquiv.apply_symm_apply]

/-- The symmetric monoidal dagger category `Rep(G)` of strongly continuous unitary representations
of a topological group `G`. -/
noncomputable def RepCat (G : Type u) [Group G] [TopologicalSpace G] :
    SymMonDaggerCat.{u, u + 1} where
  Obj := UnitaryRep G
  cat := inferInstance
  mon := inferInstance
  sym := inferInstance
  dag := inferInstance
  smd := inferInstance

/-- MathOverflow 457815: There exists a property of symmetric monoidal dagger categories,
invariant under symmetric monoidal dagger equivalence, that holds for `Rep(G)` if and only if
the Hausdorff locally compact topological group `G` is discrete. -/
theorem main :
    ∃ P : SymMonDaggerCat.{u, u + 1} → Prop,
      (∀ C D : SymMonDaggerCat.{u, u + 1},
        Nonempty (SymMonDaggerEquiv C D) → (P C ↔ P D)) ∧
      ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [T2Space G] [LocallyCompactSpace G],
        DiscreteTopology G ↔ P (RepCat G) := by
  sorry

end OMA.S_mo_457815
