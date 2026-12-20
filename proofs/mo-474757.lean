import OMAStatements.S_mo_474757

/-!
# Proof of mo-474757: Faithfully flat refinement effective descent and non-flat square-zero extensions

Follows the blueprint of @alecdibble (note #1691514) and Ivan Zelich (arXiv:2405.08124).
-/

universe u v w

namespace OMA.P_mo_474757

noncomputable section

open scoped TensorProduct ChangeOfRings
open CategoryTheory Limits OMA.S_mo_474757

/-! ## Section 1: Bridge Between `ModuleCat.extendScalars` / `restrictScalars` and `TensorProduct` -/

section Bridge

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- `IsScalarTower A B ((restrictScalars (algebraMap A B)).obj N)` for any `B`-module `N`. -/
private instance instIsScalarTowerRestrict (N : ModuleCat.{u} B) :
    IsScalarTower A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj N) where
  smul_assoc a b n := by
    change (a • b) • n = algebraMap A B a • (b • n)
    rw [Algebra.smul_def, mul_smul]

/-- The identity map identifies `(restrictScalars (algebraMap A B)).obj (of B N)` with `N`
as `A`-modules whenever `[IsScalarTower A B N]`. -/
def resEquiv (N : Type u) [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] :
    ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj (ModuleCat.of B N)) ≃ₗ[A] N where
  toFun n := n
  invFun n := n
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a n := by
    rw [ModuleCat.restrictScalars.smul_def, RingHom.id_apply, algebraMap_smul]

/-- For any `A`-module `M`, `(extendScalars (algebraMap A B)).obj M` is `B`-linearly equivalent
to `B ⊗[A] M`. -/
def extEquiv (M : ModuleCat.{u} A) :
    (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj M ≃ₗ[B] B ⊗[A] M :=
  let eA :
      ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj (ModuleCat.of B B) ⊗[A] M) ≃ₗ[A]
        B ⊗[A] M :=
    TensorProduct.congr (resEquiv A B B) (LinearEquiv.refl A M)
  { eA.toAddEquiv with
    map_smul' := fun b x => by
      change eA (b • x) = b • eA x
      have hx : ∀ y : (ModuleCat.restrictScalars.{u} (algebraMap A B)).obj (ModuleCat.of B B) ⊗[A] M,
          eA ((b : B) • (y : (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj M)) =
            b • eA y := fun y => by
        refine TensorProduct.induction_on y
          (by
            change eA (b • (0 : (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj M)) =
              b • eA 0
            rw [smul_zero, map_zero, smul_zero]
            exact map_zero eA)
          (fun b₁ m => ?_)
          (fun y₁ y₂ h₁ h₂ => by
            rw [smul_add, map_add, h₁, h₂, map_add, smul_add])
        change eA (b • ((b₁ ⊗ₜ[A] m :
            ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj (ModuleCat.of B B)) ⊗[A] M) :
            (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj M)) =
          b • (resEquiv A B B b₁ ⊗ₜ[A] m)
        have hsmul :
            (b : B) • ((b₁ ⊗ₜ[A] m :
              ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj (ModuleCat.of B B)) ⊗[A] M) :
              (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj M) =
            ((resEquiv A B B).symm (b * resEquiv A B B b₁) ⊗ₜ[A] m :
              ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj (ModuleCat.of B B)) ⊗[A] M) :=
          rfl
        rw [hsmul]
        change (b * resEquiv A B B b₁) ⊗ₜ[A] m = b • (resEquiv A B B b₁ ⊗ₜ[A] m)
        rw [TensorProduct.smul_tmul', smul_eq_mul]
      exact hx x }

/-- `A`-linear version of `extEquiv`:
`(restrictScalars f).obj ((extendScalars f).obj M) ≃ₗ[A] B ⊗[A] M`. -/
def extEquivA (M : ModuleCat.{u} A) :
    ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj
      ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj M)) ≃ₗ[A] B ⊗[A] M where
  toEquiv := (extEquiv A B M).toEquiv
  map_add' := (extEquiv A B M).map_add'
  map_smul' a x := by
    let y : (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj M := x
    change extEquiv A B M (algebraMap A B a • y) = a • extEquiv A B M y
    rw [map_smul, algebraMap_smul]

lemma extEquiv_naturality {M N : ModuleCat.{u} A} (g : M ⟶ N)
    (x : (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj M) :
    extEquiv A B N ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map g x) =
      g.hom.baseChange B (extEquiv A B M x) := by
  obtain ⟨z, rfl⟩ := (extEquiv A B M).symm.surjective x
  refine TensorProduct.induction_on z (by simp) (fun b m => ?_) (fun z₁ z₂ h₁ h₂ => by
    simp only [map_add, h₁, h₂])
  rfl

lemma extEquivA_naturality {M N : ModuleCat.{u} A} (g : M ⟶ N)
    (x : (ModuleCat.restrictScalars.{u} (algebraMap A B)).obj
      ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj M)) :
    extEquivA A B N
      (((ModuleCat.restrictScalars.{u} (algebraMap A B)).map
        ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map g)) x) =
      g.hom.lTensor B (extEquivA A B M x) := by
  have h : ∀ z : B ⊗[A] M, g.hom.baseChange B z = g.hom.lTensor B z := fun z =>
    TensorProduct.induction_on z (by simp) (fun _ _ => rfl) (fun _ _ h₁ h₂ => by
      rw [map_add, map_add, h₁, h₂])
  exact (extEquiv_naturality A B g x).trans (h _)

/-- For a `B`-module `N` with `[IsScalarTower A B N]`, the comonad object
`(extendScalars f).obj ((restrictScalars f).obj (of B N))` is `B`-linearly equivalent to `B ⊗[A] N`. -/
def comonadObjEquiv (N : Type u) [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] :
    (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj
      ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj (ModuleCat.of B N)) ≃ₗ[B]
      B ⊗[A] N :=
  (extEquiv A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj (ModuleCat.of B N))).trans
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) (resEquiv A B N))

/-- `A`-linear version of `comonadObjEquiv`. -/
def comonadObjEquivA (N : Type u) [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] :
    ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj
      ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj
        ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj (ModuleCat.of B N)))) ≃ₗ[A]
      B ⊗[A] N :=
  (extEquivA A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj (ModuleCat.of B N))).trans
    (TensorProduct.congr (LinearEquiv.refl A B) (resEquiv A B N))

/-- Double comonad object equivalence `T(T(N)) ≃ₗ[B] B ⊗[A] (B ⊗[A] N)`. -/
def doubleComonadObjEquiv (N : Type u) [AddCommGroup N] [Module A N] [Module B N]
    [IsScalarTower A B N] :
    (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj
      ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj
        ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj
          ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj (ModuleCat.of B N)))) ≃ₗ[B]
      B ⊗[A] (B ⊗[A] N) :=
  (extEquiv A B _).trans
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) (comonadObjEquivA A B N))

/-- Double comonad object equivalence for a bundled `X : ModuleCat.{u} B`. -/
def doubleExtEquiv (X : ModuleCat.{u} B) :
    (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj
      ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj
        ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj
          ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X))) ≃ₗ[B]
      B ⊗[A] (B ⊗[A] ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X)) :=
  (extEquiv A B _).trans
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
      (extEquivA A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X)))

/-- Scalar action multiplication `B ⊗[A] N →ₗ[B] N`, `b ⊗ₜ n ↦ b • n`. -/
def mulLeftB (N : Type u) [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] :
    B ⊗[A] N →ₗ[B] N :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun b =>
        { toFun := fun n => b • n
          map_add' := fun _ _ => smul_add _ _ _
          map_smul' := fun a n => by
            simp only [RingHom.id_apply]
            rw [← algebraMap_smul B a, ← algebraMap_smul B a, smul_comm] }
      map_add' := fun b₁ b₂ => by
        ext n
        exact add_smul b₁ b₂ n
      map_smul' := fun b₁ b₂ => by
        ext n
        exact mul_smul b₁ b₂ n }

lemma mulLeftB_tmul (N : Type u) [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    (b : B) (n : N) : mulLeftB A B N (b ⊗ₜ[A] n) = b • n :=
  rfl

/-- Scalar action multiplication `N ⊗[A] B →ₗ[A] N`, `n ⊗ₜ b ↦ b • n`. -/
def mulRightA (N : Type u) [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] :
    N ⊗[A] B →ₗ[A] N :=
  (mulLeftB A B N).restrictScalars A ∘ₗ (TensorProduct.comm A N B).toLinearMap

lemma mulRightA_tmul (N : Type u) [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    (n : N) (b : B) : mulRightA A B N (n ⊗ₜ[A] b) = b • n :=
  rfl

/-- Comultiplication map `B ⊗[A] N →ₗ[B] B ⊗[A] (B ⊗[A] N)`, `b ⊗ₜ n ↦ b ⊗ₜ (1 ⊗ₜ n)`. -/
def comulB (N : Type u) [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] :
    B ⊗[A] N →ₗ[B] B ⊗[A] (B ⊗[A] N) :=
  (TensorProduct.mk A B N 1).baseChange B

lemma comulB_tmul (N : Type u) [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    (b : B) (n : N) : comulB A B N (b ⊗ₜ[A] n) = b ⊗ₜ[A] ((1 : B) ⊗ₜ[A] n) :=
  rfl

lemma counit_comp_extEquiv_symm (X : ModuleCat.{u} B)
    (x : B ⊗[A] ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X)) :
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).counit.app X
      ((extEquiv A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X)).symm x) =
      mulLeftB A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X) x := by
  refine TensorProduct.induction_on x (by simp; rfl) (fun b n => ?_) (fun x₁ x₂ h₁ h₂ => by
    simp only [map_add, h₁, h₂]; rfl)
  rw [mulLeftB_tmul]
  have hbn : (b ⊗ₜ[A] n : B ⊗[A] ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X)) =
      b • ((1 : B) ⊗ₜ[A] n) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hbn, map_smul]
  have h1 : (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).counit.app X
      ((extEquiv A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X)).symm
        ((1 : B) ⊗ₜ[A] n)) = n :=
    ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul (algebraMap A B) X n
  have hsm :
      (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).counit.app X
        (b • (extEquiv A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X)).symm
          ((1 : B) ⊗ₜ[A] n)) =
      b • (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).counit.app X
        ((extEquiv A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X)).symm
          ((1 : B) ⊗ₜ[A] n)) :=
    map_smul _ _ _
  change (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).counit.app X
      (b • (extEquiv A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X)).symm
        ((1 : B) ⊗ₜ[A] n)) = b • (n : X)
  rw [hsm, h1]
  rfl

lemma counit_comp_comonadObjEquiv_symm (N : Type u) [AddCommGroup N] [Module A N] [Module B N]
    [IsScalarTower A B N] (x : B ⊗[A] N) :
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).counit.app (ModuleCat.of B N)
      ((comonadObjEquiv A B N).symm x) = mulLeftB A B N x := by
  refine TensorProduct.induction_on x (by simp) (fun b n => ?_) (fun x₁ x₂ h₁ h₂ => by
    simp only [map_add, h₁, h₂])
  let n' : (ModuleCat.restrictScalars.{u} (algebraMap A B)).obj (ModuleCat.of B N) := n
  exact counit_comp_extEquiv_symm A B (ModuleCat.of B N) (b ⊗ₜ[A] n')

lemma doubleExtEquiv_map_comonad (X : ModuleCat.{u} B)
    (g : X ⟶ (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj
      ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X))
    (x : B ⊗[A] ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X)) :
    doubleExtEquiv A B X
      ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map
        ((ModuleCat.restrictScalars.{u} (algebraMap A B)).map g)
        ((extEquiv A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X)).symm x)) =
      ((extEquivA A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X)).toLinearMap.comp
        ((ModuleCat.restrictScalars.{u} (algebraMap A B)).map g).hom).lTensor B x := by
  refine TensorProduct.induction_on x (by simp) (fun b n => ?_) (fun x₁ x₂ h₁ h₂ => by
    simp only [map_add, h₁, h₂])
  rfl

lemma doubleExtEquiv_comul (X : ModuleCat.{u} B)
    (x : B ⊗[A] ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X)) :
    doubleExtEquiv A B X
      ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map
        ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).unit.app
          ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X))
        ((extEquiv A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X)).symm x)) =
      comulB A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X) x := by
  refine TensorProduct.induction_on x (by simp) (fun b n => ?_) (fun x₁ x₂ h₁ h₂ => by
    simp only [map_add, h₁, h₂])
  rfl

lemma doubleComonadObjEquiv_map_comonad (N : Type u) [AddCommGroup N] [Module A N] [Module B N]
    [IsScalarTower A B N]
    (g : ModuleCat.of B N ⟶
      (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj
        ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj (ModuleCat.of B N)))
    (x : B ⊗[A] N) :
    doubleComonadObjEquiv A B N
      ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map
        ((ModuleCat.restrictScalars.{u} (algebraMap A B)).map g)
        ((comonadObjEquiv A B N).symm x)) =
      (((comonadObjEquiv A B N).toLinearMap.comp g.hom).restrictScalars A).lTensor B x := by
  refine TensorProduct.induction_on x (by simp) (fun b n => ?_) (fun x₁ x₂ h₁ h₂ => by
    simp only [map_add, h₁, h₂])
  rfl

lemma doubleComonadObjEquiv_comul (N : Type u) [AddCommGroup N] [Module A N] [Module B N]
    [IsScalarTower A B N] (x : B ⊗[A] N) :
    doubleComonadObjEquiv A B N
      ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map
        ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).unit.app
          ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj (ModuleCat.of B N)))
        ((comonadObjEquiv A B N).symm x)) =
      comulB A B N x := by
  refine TensorProduct.induction_on x (by simp) (fun b n => ?_) (fun x₁ x₂ h₁ h₂ => by
    simp only [map_add, h₁, h₂])
  rfl

lemma comonadObjEquiv_naturality {N₁ N₂ : Type u}
    [AddCommGroup N₁] [Module A N₁] [Module B N₁] [IsScalarTower A B N₁]
    [AddCommGroup N₂] [Module A N₂] [Module B N₂] [IsScalarTower A B N₂]
    (h : N₁ →ₗ[B] N₂) (x : B ⊗[A] N₁) :
    comonadObjEquiv A B N₂
      ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map
        ((ModuleCat.restrictScalars.{u} (algebraMap A B)).map (ModuleCat.ofHom h))
        ((comonadObjEquiv A B N₁).symm x)) =
      (h.restrictScalars A).lTensor B x := by
  refine TensorProduct.induction_on x (by simp) (fun b n => ?_) (fun x₁ x₂ h₁ h₂ => by
    simp only [map_add, h₁, h₂])
  rfl

end Bridge

/-! ## Section 2: Basic Descent Hierarchy -/

section BasicHierarchy

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

lemma isDescentMorphism_of_isEffective (h : IsEffectiveDescentMorphism A B) :
    IsDescentMorphism A B := by
  have : (comparisonFunctor A B).IsEquivalence := h
  exact ⟨Functor.FullyFaithful.ofFullyFaithful _⟩

lemma isPureAlgebra_of_isDescentMorphism (h : IsDescentMorphism A B) :
    IsPureAlgebra A B := by
  rcases h with ⟨hFF⟩
  intro M _ _ m₁ m₂ hm
  set m : M := m₁ - m₂
  have hm0 : (1 : B) ⊗ₜ[A] m = 0 := by
    dsimp only [m]
    rw [TensorProduct.tmul_sub, sub_eq_zero]
    exact hm
  let f : ModuleCat.of A A ⟶ ModuleCat.of A M :=
    ModuleCat.ofHom ((LinearMap.lsmul A M).flip m)
  have hf : (comparisonFunctor A B).map f =
      (comparisonFunctor A B).map (0 : ModuleCat.of A A ⟶ ModuleCat.of A M) := by
    change DescentData.Hom.mk _ _ = DescentData.Hom.mk _ _
    congr 1
    apply LinearMap.ext
    intro x
    refine TensorProduct.induction_on x (by simp) (fun b a => ?_) (fun x₁ x₂ h₁ h₂ => by
      simp only [map_add, h₁, h₂])
    simp only [LinearMap.baseChange_tmul]
    change b ⊗ₜ[A] (a • m) = b ⊗ₜ[A] (0 : M)
    rw [TensorProduct.tmul_zero, TensorProduct.tmul_smul, ← mul_one b, ← smul_eq_mul,
      ← TensorProduct.smul_tmul', hm0, smul_zero, smul_zero]
  have hf0 : f = 0 := hFF.map_injective hf
  have h1 : f (1 : A) = 0 := by rw [hf0]; rfl
  have hm_zero : m = 0 := by simpa [f] using h1
  exact sub_eq_zero.mp hm_zero

lemma reflectsIsomorphisms_extendScalars_of_isPure (h : IsPureAlgebra A B) :
    (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).ReflectsIsomorphisms := by
  refine ⟨fun {M N} g hg => ?_⟩
  rw [ConcreteCategory.isIso_iff_bijective] at hg ⊢
  have hbij : Function.Bijective (g.hom.baseChange B) := by
    have hcomp :
        ⇑(g.hom.baseChange B) =
          ⇑(extEquiv A B N) ∘ ⇑((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map g) ∘
            ⇑(extEquiv A B M).symm := by
      ext x
      simp [extEquiv_naturality]
    rw [hcomp]
    exact (extEquiv A B N).bijective.comp (hg.comp (extEquiv A B M).symm.bijective)
  constructor
  · intro m₁ m₂ hm
    apply h M
    apply hbij.1
    change (1 : B) ⊗ₜ[A] g.hom m₁ = (1 : B) ⊗ₜ[A] g.hom m₂
    rw [hm]
  · intro y
    let q : N →ₗ[A] N ⧸ LinearMap.range g.hom := Submodule.mkQ (LinearMap.range g.hom)
    have hq0 : q.baseChange B = 0 := by
      apply LinearMap.ext
      intro z
      obtain ⟨w, rfl⟩ := hbij.2 z
      have hcomp : (q.baseChange B) (g.hom.baseChange B w) = (q.comp g.hom).baseChange B w := by
        rw [LinearMap.baseChange_comp]
        rfl
      rw [hcomp]
      have hqg : q.comp g.hom = 0 := by
        ext m
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, rfl⟩
      rw [hqg]
      simp
    have h1 : (1 : B) ⊗ₜ[A] q y = (1 : B) ⊗ₜ[A] (0 : N ⧸ LinearMap.range g.hom) := by
      have := LinearMap.congr_fun hq0 ((1 : B) ⊗ₜ[A] y)
      simpa using this
    have hqy : q y = 0 := h (N ⧸ LinearMap.range g.hom) h1
    exact (Submodule.Quotient.mk_eq_zero _).mp hqy

end BasicHierarchy

/-! ## Section 3: Equivalence Between `DescentData A B` and Comonad Coalgebras -/

section DescentCoalgebraEquiv

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

lemma descent_equiv_symm_right_smul (D : DescentData A B) (b : B) (y : D.carrier ⊗[A] B) :
    D.equiv.symm (LinearMap.lTensor D.carrier (Algebra.lmul A B b) y) =
      LinearMap.lTensor B (Algebra.lsmul A A D.carrier b) (D.equiv.symm y) := by
  apply D.equiv.injective
  rw [D.equiv.apply_symm_apply, D.map_right_smul, D.equiv.apply_symm_apply]

/-- Raw coaction `a_D : D.carrier →ₗ[B] B ⊗[A] D.carrier`, `n ↦ D.equiv.symm (n ⊗ₜ 1)`. -/
def descentRawCoaction (D : DescentData A B) : D.carrier →ₗ[B] B ⊗[A] D.carrier :=
  let ins : D.carrier →ₗ[B] D.carrier ⊗[A] B :=
    { toFun := fun n => n ⊗ₜ[A] (1 : B)
      map_add' := fun _ _ => TensorProduct.add_tmul _ _ _
      map_smul' := fun _ _ => rfl }
  D.equiv.symm.toLinearMap.comp ins

lemma descentRawCoaction_apply (D : DescentData A B) (n : D.carrier) :
    descentRawCoaction A B D n = D.equiv.symm (n ⊗ₜ[A] (1 : B)) :=
  rfl

lemma descentRawCoaction_counit (D : DescentData A B) (n : D.carrier) :
    mulLeftB A B D.carrier (descentRawCoaction A B D n) = n := by
  let α : D.carrier →ₗ[A] D.carrier :=
    mulRightA A B D.carrier ∘ₗ (D.equiv.toLinearMap.restrictScalars A) ∘ₗ
      TensorProduct.mk A B D.carrier 1
  let β : D.carrier →ₗ[A] D.carrier :=
    (mulLeftB A B D.carrier).restrictScalars A ∘ₗ
      (descentRawCoaction A B D).restrictScalars A
  have hα_smul : ∀ (b : B) (m : D.carrier), α (b • m) = b • α m := fun b m => by
    change mulRightA A B D.carrier (D.equiv ((1 : B) ⊗ₜ[A] (b • m))) =
      b • mulRightA A B D.carrier (D.equiv ((1 : B) ⊗ₜ[A] m))
    have h1 : (1 : B) ⊗ₜ[A] (b • m) =
        LinearMap.lTensor B (Algebra.lsmul A A D.carrier b) ((1 : B) ⊗ₜ[A] m) := rfl
    rw [h1, D.map_right_smul]
    generalize D.equiv ((1 : B) ⊗ₜ[A] m) = z
    refine TensorProduct.induction_on z (by simp) (fun m' c => ?_) (fun z₁ z₂ h₁ h₂ => by
      rw [map_add, map_add, map_add, smul_add, h₁, h₂])
    rw [LinearMap.lTensor_tmul]
    change mulRightA A B D.carrier (m' ⊗ₜ[A] (b * c)) = b • mulRightA A B D.carrier (m' ⊗ₜ[A] c)
    rw [mulRightA_tmul, mulRightA_tmul, mul_smul]
  have hβ_smul : ∀ (b : B) (m : D.carrier), β (b • m) = b • β m := fun b m => by
    change mulLeftB A B D.carrier (descentRawCoaction A B D (b • m)) =
      b • mulLeftB A B D.carrier (descentRawCoaction A B D m)
    rw [map_smul, map_smul]
  have hμL_rsmul : ∀ (b : B) (x : B ⊗[A] D.carrier),
      mulLeftB A B D.carrier (LinearMap.lTensor B (Algebra.lsmul A A D.carrier b) x) =
        b • mulLeftB A B D.carrier x := fun b x => by
    refine TensorProduct.induction_on x (by simp) (fun c m => ?_) (fun x₁ x₂ h₁ h₂ => by
      rw [map_add, map_add, map_add, smul_add, h₁, h₂])
    rw [LinearMap.lTensor_tmul, Algebra.lsmul_coe, mulLeftB_tmul, mulLeftB_tmul, smul_comm]
  have hμL_eq : ∀ y : D.carrier ⊗[A] B,
      mulLeftB A B D.carrier (D.equiv.symm y) = β (mulRightA A B D.carrier y) := fun y => by
    refine TensorProduct.induction_on y (by simp) (fun m b => ?_) (fun y₁ y₂ h₁ h₂ => by
      rw [map_add, map_add, map_add, map_add, h₁, h₂])
    have hb : m ⊗ₜ[A] b = LinearMap.lTensor D.carrier (Algebra.lmul A B b) (m ⊗ₜ[A] (1 : B)) := by
      simp
    conv_lhs => rw [hb]
    rw [descent_equiv_symm_right_smul, hμL_rsmul, mulRightA_tmul, hβ_smul]
    rfl
  have hβα : ∀ m : D.carrier, β (α m) = m := fun m => by
    calc β (α m)
        = β (mulRightA A B D.carrier (D.equiv ((1 : B) ⊗ₜ[A] m))) := rfl
      _ = mulLeftB A B D.carrier (D.equiv.symm (D.equiv ((1 : B) ⊗ₜ[A] m))) := (hμL_eq _).symm
      _ = mulLeftB A B D.carrier ((1 : B) ⊗ₜ[A] m) := by rw [D.equiv.symm_apply_apply]
      _ = m := by rw [mulLeftB_tmul, one_smul]
  let μ₃ : (D.carrier ⊗[A] B) ⊗[A] B →ₗ[A] D.carrier :=
    mulRightA A B D.carrier ∘ₗ (mulRightA A B D.carrier).rTensor B
  have hcoc := LinearMap.congr_fun D.cocycle ((1 : B) ⊗ₜ[A] ((1 : B) ⊗ₜ[A] n))
  have hμ₃ := congrArg μ₃ hcoc
  have hLHS : μ₃ (cocycleLHS A B D.carrier (D.equiv.toLinearMap.restrictScalars A)
      ((1 : B) ⊗ₜ[A] ((1 : B) ⊗ₜ[A] n))) = α (α n) := by
    change μ₃ (((D.equiv.toLinearMap.restrictScalars A).rTensor B)
        ((TensorProduct.assoc A B D.carrier B).symm ((1 : B) ⊗ₜ[A] D.equiv ((1 : B) ⊗ₜ[A] n)))) =
      α (mulRightA A B D.carrier (D.equiv ((1 : B) ⊗ₜ[A] n)))
    generalize D.equiv ((1 : B) ⊗ₜ[A] n) = z
    refine TensorProduct.induction_on z (by simp) (fun m c => ?_) (fun z₁ z₂ h₁ h₂ => by
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, map_add, h₁, h₂])
    simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
      LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, μ₃, LinearMap.comp_apply,
      mulRightA_tmul]
    change c • α m = α (c • m)
    exact (hα_smul c m).symm
  have hRHS : μ₃ (cocycleRHS A B D.carrier (D.equiv.toLinearMap.restrictScalars A)
      ((1 : B) ⊗ₜ[A] ((1 : B) ⊗ₜ[A] n))) = α n := by
    change μ₃ (((TensorProduct.comm A B D.carrier).toLinearMap.rTensor B)
        ((TensorProduct.assoc A B D.carrier B).symm ((1 : B) ⊗ₜ[A] D.equiv ((1 : B) ⊗ₜ[A] n)))) =
      mulRightA A B D.carrier (D.equiv ((1 : B) ⊗ₜ[A] n))
    generalize D.equiv ((1 : B) ⊗ₜ[A] n) = z
    refine TensorProduct.induction_on z (by simp) (fun m c => ?_) (fun z₁ z₂ h₁ h₂ => by
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, h₁, h₂])
    simp [μ₃, mulRightA_tmul]
  rw [hLHS, hRHS] at hμ₃
  have hα_id : α n = n := by
    have := congrArg β hμ₃
    rwa [hβα, hβα] at this
  calc mulLeftB A B D.carrier (descentRawCoaction A B D n)
      = β n := rfl
    _ = β (α n) := by rw [hα_id]
    _ = n := hβα n

lemma descentRawCoaction_coassoc (D : DescentData A B) (n : D.carrier) :
    ((descentRawCoaction A B D).restrictScalars A).lTensor B (descentRawCoaction A B D n) =
      comulB A B D.carrier (descentRawCoaction A B D n) := by
  let eA : B ⊗[A] D.carrier →ₗ[A] D.carrier ⊗[A] B := D.equiv.toLinearMap.restrictScalars A
  let L_equiv : B ⊗[A] (B ⊗[A] D.carrier) ≃ₗ[A] (D.carrier ⊗[A] B) ⊗[A] B :=
    (TensorProduct.congr (LinearEquiv.refl A B) (D.equiv.restrictScalars A)).trans
      ((TensorProduct.assoc A B D.carrier B).symm.trans
        (TensorProduct.congr (D.equiv.restrictScalars A) (LinearEquiv.refl A B)))
  have hL_eq : L_equiv.toLinearMap = cocycleLHS A B D.carrier eA := by
    apply TensorProduct.ext'
    intro b y
    refine TensorProduct.induction_on y (by simp) (fun b' m => ?_) (fun y₁ y₂ h₁ h₂ => by
      simpa [TensorProduct.tmul_add] using congrArg₂ (· + ·) h₁ h₂)
    rfl
  apply L_equiv.injective
  change L_equiv.toLinearMap _ = L_equiv.toLinearMap _
  rw [hL_eq]
  have hleft : ∀ z : B ⊗[A] D.carrier,
      cocycleLHS A B D.carrier eA (((descentRawCoaction A B D).restrictScalars A).lTensor B z) =
        eA z ⊗ₜ[A] (1 : B) := fun z => by
    refine TensorProduct.induction_on z (by simp) (fun b m => ?_) (fun z₁ z₂ h₁ h₂ => by
      rw [map_add, map_add, map_add, TensorProduct.add_tmul, h₁, h₂])
    simp only [cocycleLHS, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      LinearMap.restrictScalars_apply, descentRawCoaction_apply]
    change (eA.rTensor B) ((TensorProduct.assoc A B D.carrier B).symm
      (b ⊗ₜ[A] D.equiv (D.equiv.symm (m ⊗ₜ[A] (1 : B))))) = eA (b ⊗ₜ[A] m) ⊗ₜ[A] (1 : B)
    rw [D.equiv.apply_symm_apply, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul]
  let insMid : D.carrier ⊗[A] B →ₗ[A] (D.carrier ⊗[A] B) ⊗[A] B :=
    (TensorProduct.comm A B D.carrier).toLinearMap.rTensor B ∘ₗ
      (TensorProduct.assoc A B D.carrier B).symm.toLinearMap ∘ₗ
      TensorProduct.mk A B (D.carrier ⊗[A] B) 1
  have hright : ∀ z : B ⊗[A] D.carrier,
      cocycleRHS A B D.carrier eA (comulB A B D.carrier z) = insMid (eA z) := fun z => by
    refine TensorProduct.induction_on z (by simp) (fun b m => ?_) (fun z₁ z₂ h₁ h₂ => by
      rw [map_add, map_add, map_add, map_add, h₁, h₂])
    simp [cocycleRHS, comulB_tmul, insMid]
  rw [hleft, D.cocycle, hright]
  have he : eA (descentRawCoaction A B D n) = n ⊗ₜ[A] (1 : B) := by
    dsimp only [eA, descentRawCoaction_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe]
    exact D.equiv.apply_symm_apply _
  rw [he]
  simp [insMid]

/-- Functor `DescentData A B ⥤ Coalgebra (extendRestrictScalarsAdj (algebraMap A B)).toComonad`. -/
def descentToCoalgebra :
    DescentData A B ⥤
      (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).toComonad.Coalgebra where
  obj D :=
    { A := ModuleCat.of B D.carrier
      a := ModuleCat.ofHom ((comonadObjEquiv A B D.carrier).symm.toLinearMap.comp
        (descentRawCoaction A B D))
      counit := by
        ext n
        change (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).counit.app
          (ModuleCat.of B D.carrier)
          ((comonadObjEquiv A B D.carrier).symm (descentRawCoaction A B D n)) = n
        rw [counit_comp_comonadObjEquiv_symm, descentRawCoaction_counit]
      coassoc := by
        ext n
        apply (doubleComonadObjEquiv A B D.carrier).injective
        let aD_hom : ModuleCat.of B D.carrier ⟶
            (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj
              ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj (ModuleCat.of B D.carrier)) :=
          ModuleCat.ofHom ((comonadObjEquiv A B D.carrier).symm.toLinearMap.comp
            (descentRawCoaction A B D))
        have h1 := doubleComonadObjEquiv_map_comonad A B D.carrier aD_hom
          (descentRawCoaction A B D n)
        have h2 := doubleComonadObjEquiv_comul A B D.carrier (descentRawCoaction A B D n)
        have hcomp :
            (comonadObjEquiv A B D.carrier).toLinearMap.comp aD_hom.hom =
              descentRawCoaction A B D := by
          ext m
          exact (comonadObjEquiv A B D.carrier).apply_symm_apply _
        rw [hcomp] at h1
        change doubleComonadObjEquiv A B D.carrier
            ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map
              ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).unit.app _)
              ((comonadObjEquiv A B D.carrier).symm (descentRawCoaction A B D n))) =
          doubleComonadObjEquiv A B D.carrier
            ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map
              ((ModuleCat.restrictScalars.{u} (algebraMap A B)).map aD_hom)
              ((comonadObjEquiv A B D.carrier).symm (descentRawCoaction A B D n)))
        rw [h1, h2]
        exact (descentRawCoaction_coassoc A B D n).symm }
  map {D₁ D₂} φ :=
    { f := ModuleCat.ofHom φ.toLinearMap
      h := by
        ext n
        apply (comonadObjEquiv A B D₂.carrier).injective
        change (comonadObjEquiv A B D₂.carrier)
            ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map
              ((ModuleCat.restrictScalars.{u} (algebraMap A B)).map (ModuleCat.ofHom φ.toLinearMap))
              ((comonadObjEquiv A B D₁.carrier).symm (descentRawCoaction A B D₁ n))) =
          (comonadObjEquiv A B D₂.carrier)
            ((comonadObjEquiv A B D₂.carrier).symm (descentRawCoaction A B D₂ (φ.toLinearMap n)))
        rw [(comonadObjEquiv A B D₂.carrier).apply_symm_apply, comonadObjEquiv_naturality]
        apply D₂.equiv.injective
        rw [descentRawCoaction_apply, descentRawCoaction_apply, φ.comm,
          D₁.equiv.apply_symm_apply, D₂.equiv.apply_symm_apply]
        rfl }
  map_id _ := by
    ext x
    rfl
  map_comp _ _ := by
    ext x
    rfl

section CoalgebraToDescentAux

variable {N : Type u} [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]

/-- Forward map `B ⊗[A] N →ₗ[B] N ⊗[A] B` reconstructed from a coaction `a : N →ₗ[B] B ⊗[A] N`:
`b ⊗ₜ n ↦ b • comm (a n)`. -/
def coactionToDescentFwd (a : N →ₗ[B] B ⊗[A] N) : B ⊗[A] N →ₗ[B] N ⊗[A] B :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun b =>
        { toFun := fun n => b • TensorProduct.comm A B N (a n)
          map_add' := fun n₁ n₂ => by simp [map_add, smul_add]
          map_smul' := fun r n => by
            simp only [RingHom.id_apply]
            have ha : a (r • n) = r • a n := by
              rw [← algebraMap_smul B r n, map_smul, algebraMap_smul]
            rw [ha, map_smul, smul_comm] }
      map_add' := fun b₁ b₂ => by
        ext n
        exact add_smul b₁ b₂ _
      map_smul' := fun b₁ b₂ => by
        ext n
        exact mul_smul b₁ b₂ _ }

lemma coactionToDescentFwd_tmul (a : N →ₗ[B] B ⊗[A] N) (b : B) (n : N) :
    coactionToDescentFwd A B a (b ⊗ₜ[A] n) = b • TensorProduct.comm A B N (a n) :=
  rfl

/-- Inverse map `N ⊗[A] B →ₗ[B] B ⊗[A] N` reconstructed from a coaction `a : N →ₗ[B] B ⊗[A] N`:
`n ⊗ₜ b ↦ (id_B ⊗ lsmul b) (a n)`. -/
def coactionToDescentInv (a : N →ₗ[B] B ⊗[A] N) : N ⊗[A] B →ₗ[B] B ⊗[A] N :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun n =>
        { toFun := fun b => LinearMap.lTensor B (Algebra.lsmul A A N b) (a n)
          map_add' := fun b₁ b₂ => by
            generalize a n = z
            refine TensorProduct.induction_on z (by simp) (fun c m => ?_) (fun z₁ z₂ h₁ h₂ => by
              rw [LinearMap.map_add (LinearMap.lTensor B _),
                LinearMap.map_add (LinearMap.lTensor B _),
                LinearMap.map_add (LinearMap.lTensor B _), h₁, h₂]
              abel)
            simp
          map_smul' := fun r b => by
            simp only [RingHom.id_apply]
            generalize a n = z
            refine TensorProduct.induction_on z (by simp) (fun c m => ?_) (fun z₁ z₂ h₁ h₂ => by
              rw [map_add, map_add, smul_add, h₁, h₂])
            simp }
      map_add' := fun n₁ n₂ => by
        ext b
        simp [map_add]
      map_smul' := fun b₁ n => by
        ext b₂
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul]
        generalize a n = z
        refine TensorProduct.induction_on z (by simp) (fun c m => ?_) (fun z₁ z₂ h₁ h₂ => by
          rw [smul_add, map_add, map_add, smul_add, h₁, h₂])
        simp [TensorProduct.smul_tmul'] }

lemma coactionToDescentInv_tmul (a : N →ₗ[B] B ⊗[A] N) (n : N) (b : B) :
    coactionToDescentInv A B a (n ⊗ₜ[A] b) =
      LinearMap.lTensor B (Algebra.lsmul A A N b) (a n) :=
  rfl

lemma coactionToDescentFwd_right_smul (a : N →ₗ[B] B ⊗[A] N) (b : B) (x : B ⊗[A] N) :
    coactionToDescentFwd A B a (LinearMap.lTensor B (Algebra.lsmul A A N b) x) =
      LinearMap.lTensor N (Algebra.lmul A B b) (coactionToDescentFwd A B a x) := by
  refine TensorProduct.induction_on x (by simp) (fun c n => ?_) (fun x₁ x₂ h₁ h₂ => by
    rw [map_add, map_add, map_add, map_add, h₁, h₂])
  simp only [LinearMap.lTensor_tmul, Algebra.lsmul_coe, coactionToDescentFwd_tmul, map_smul]
  generalize a n = z
  refine TensorProduct.induction_on z (by simp) (fun d m => ?_) (fun z₁ z₂ h₁ h₂ => by
    rw [smul_add, map_add, smul_add, map_add, smul_add, map_add, h₁, h₂])
  change c • (m ⊗ₜ[A] (b * d)) = LinearMap.lTensor N (Algebra.lmul A B b) (c • (m ⊗ₜ[A] d))
  simp [TensorProduct.smul_tmul']

lemma coactionToDescent_right_inv (a : N →ₗ[B] B ⊗[A] N)
    (hcounit : ∀ n, mulLeftB A B N (a n) = n)
    (hcoassoc : ∀ n, (a.restrictScalars A).lTensor B (a n) = comulB A B N (a n))
    (y : N ⊗[A] B) :
    coactionToDescentFwd A B a (coactionToDescentInv A B a y) = y := by
  let Φ : B ⊗[A] (B ⊗[A] N) →ₗ[A] N ⊗[A] B :=
    TensorProduct.lift
      { toFun := fun x =>
          TensorProduct.lift
            { toFun := fun y =>
                { toFun := fun m => (x • m) ⊗ₜ[A] y
                  map_add' := fun _ _ => by simp [smul_add, TensorProduct.add_tmul]
                  map_smul' := fun r m => by
                    simp only [RingHom.id_apply]
                    rw [← algebraMap_smul B r m, smul_comm, algebraMap_smul,
                      TensorProduct.smul_tmul'] }
              map_add' := fun _ _ => by ext m; simp [TensorProduct.tmul_add]
              map_smul' := fun r y => by ext m; simp [TensorProduct.tmul_smul] }
        map_add' := fun x₁ x₂ => by
          apply TensorProduct.ext'
          intro y m
          simp [add_smul, TensorProduct.add_tmul]
        map_smul' := fun r x => by
          apply TensorProduct.ext'
          intro y m
          simp [smul_assoc, TensorProduct.smul_tmul'] }
  have hΦ_tmul : ∀ (x y : B) (m : N), Φ (x ⊗ₜ[A] (y ⊗ₜ[A] m)) = (x • m) ⊗ₜ[A] y := fun _ _ _ => rfl
  have hΦ_lTensor : ∀ z : B ⊗[A] N,
      Φ ((a.restrictScalars A).lTensor B z) = coactionToDescentFwd A B a z := fun z => by
    refine TensorProduct.induction_on z (by simp) (fun c m => ?_) (fun z₁ z₂ h₁ h₂ => by
      rw [map_add, map_add, map_add, h₁, h₂])
    simp only [LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply, coactionToDescentFwd_tmul]
    generalize a m = w
    refine TensorProduct.induction_on w (by simp) (fun d m' => ?_) (fun w₁ w₂ h₁ h₂ => by
      rw [TensorProduct.tmul_add, map_add, map_add, smul_add, h₁, h₂])
    simp [hΦ_tmul, TensorProduct.smul_tmul']
  have hΦ_comul : ∀ z : B ⊗[A] N,
      Φ (comulB A B N z) = mulLeftB A B N z ⊗ₜ[A] (1 : B) := fun z => by
    refine TensorProduct.induction_on z (by simp) (fun c m => ?_) (fun z₁ z₂ h₁ h₂ => by
      rw [map_add, map_add, map_add, TensorProduct.add_tmul, h₁, h₂])
    simp [comulB_tmul, hΦ_tmul, mulLeftB_tmul]
  have h1 : ∀ n : N, coactionToDescentFwd A B a (a n) = n ⊗ₜ[A] (1 : B) := fun n => by
    rw [← hΦ_lTensor, hcoassoc n, hΦ_comul, hcounit n]
  refine TensorProduct.induction_on y (by simp) (fun n b => ?_) (fun y₁ y₂ h₁ h₂ => by
    rw [map_add, map_add, h₁, h₂])
  rw [coactionToDescentInv_tmul, coactionToDescentFwd_right_smul, h1 n]
  simp

lemma coactionToDescent_left_inv (a : N →ₗ[B] B ⊗[A] N)
    (hcounit : ∀ n, mulLeftB A B N (a n) = n)
    (hcoassoc : ∀ n, (a.restrictScalars A).lTensor B (a n) = comulB A B N (a n))
    (x : B ⊗[A] N) :
    coactionToDescentInv A B a (coactionToDescentFwd A B a x) = x := by
  let Ψ : B ⊗[A] (B ⊗[A] N) →ₗ[A] B ⊗[A] N :=
    TensorProduct.lift
      { toFun := fun x =>
          TensorProduct.lift
            { toFun := fun y =>
                { toFun := fun m => y ⊗ₜ[A] (x • m)
                  map_add' := fun _ _ => by simp [smul_add, TensorProduct.tmul_add]
                  map_smul' := fun r m => by
                    simp only [RingHom.id_apply]
                    rw [← algebraMap_smul B r m, smul_comm, algebraMap_smul,
                      TensorProduct.tmul_smul] }
              map_add' := fun _ _ => by ext m; simp [TensorProduct.add_tmul]
              map_smul' := fun r y => by ext m; simp [TensorProduct.smul_tmul'] }
        map_add' := fun x₁ x₂ => by
          apply TensorProduct.ext'
          intro y m
          simp [add_smul, TensorProduct.tmul_add]
        map_smul' := fun r x => by
          apply TensorProduct.ext'
          intro y m
          simp [smul_assoc, TensorProduct.tmul_smul] }
  have hΨ_tmul : ∀ (x y : B) (m : N), Ψ (x ⊗ₜ[A] (y ⊗ₜ[A] m)) = y ⊗ₜ[A] (x • m) := fun _ _ _ => rfl
  have hΨ_lTensor : ∀ z : B ⊗[A] N,
      Ψ ((a.restrictScalars A).lTensor B z) =
        coactionToDescentInv A B a (TensorProduct.comm A B N z) := fun z => by
    refine TensorProduct.induction_on z (by simp) (fun c m => ?_) (fun z₁ z₂ h₁ h₂ => by
      rw [map_add, map_add, map_add, map_add, h₁, h₂])
    simp only [LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply,
      TensorProduct.comm_tmul, coactionToDescentInv_tmul]
    generalize a m = w
    refine TensorProduct.induction_on w (by simp) (fun d m' => ?_) (fun w₁ w₂ h₁ h₂ => by
      rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂])
    simp [hΨ_tmul]
  have hΨ_comul : ∀ z : B ⊗[A] N,
      Ψ (comulB A B N z) = (1 : B) ⊗ₜ[A] mulLeftB A B N z := fun z => by
    refine TensorProduct.induction_on z (by simp) (fun c m => ?_) (fun z₁ z₂ h₁ h₂ => by
      rw [map_add, map_add, map_add, TensorProduct.tmul_add, h₁, h₂])
    simp [comulB_tmul, hΨ_tmul, mulLeftB_tmul]
  refine TensorProduct.induction_on x (by simp) (fun b n => ?_) (fun x₁ x₂ h₁ h₂ => by
    rw [map_add, map_add, h₁, h₂])
  rw [coactionToDescentFwd_tmul, map_smul, ← hΨ_lTensor, hcoassoc n, hΨ_comul, hcounit n]
  simp [TensorProduct.smul_tmul']

lemma coactionToDescent_cocycle (a : N →ₗ[B] B ⊗[A] N)
    (hcoassoc : ∀ n, (a.restrictScalars A).lTensor B (a n) = comulB A B N (a n)) :
    cocycleLHS A B N ((coactionToDescentFwd A B a).restrictScalars A) =
      cocycleRHS A B N ((coactionToDescentFwd A B a).restrictScalars A) := by
  apply TensorProduct.ext'
  intro b₁ y
  refine TensorProduct.induction_on y (by simp) (fun b₂ n => ?_) (fun y₁ y₂ h₁ h₂ => by
    simpa [TensorProduct.tmul_add] using congrArg₂ (· + ·) h₁ h₂)
  let Θ : B ⊗[A] (B ⊗[A] N) →ₗ[A] (N ⊗[A] B) ⊗[A] B :=
    TensorProduct.lift
      { toFun := fun x =>
          TensorProduct.lift
            { toFun := fun y =>
                { toFun := fun m => ((b₁ • m) ⊗ₜ[A] (b₂ * y)) ⊗ₜ[A] x
                  map_add' := fun _ _ => by simp [smul_add, TensorProduct.add_tmul]
                  map_smul' := fun r m => by
                    simp only [RingHom.id_apply]
                    rw [← algebraMap_smul B r m, smul_comm, algebraMap_smul,
                      TensorProduct.smul_tmul', TensorProduct.smul_tmul'] }
              map_add' := fun _ _ => by
                ext m
                simp [mul_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
              map_smul' := fun r y => by
                ext m
                simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
                rw [mul_smul_comm, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul'] }
        map_add' := fun x₁ x₂ => by
          apply TensorProduct.ext'
          intro y m
          simp [TensorProduct.tmul_add]
        map_smul' := fun r x => by
          apply TensorProduct.ext'
          intro y m
          simp [TensorProduct.tmul_smul] }
  have hΘ_tmul : ∀ (x y : B) (m : N),
      Θ (x ⊗ₜ[A] (y ⊗ₜ[A] m)) = ((b₁ • m) ⊗ₜ[A] (b₂ * y)) ⊗ₜ[A] x := fun _ _ _ => rfl
  have hLHS : cocycleLHS A B N ((coactionToDescentFwd A B a).restrictScalars A)
      (b₁ ⊗ₜ[A] (b₂ ⊗ₜ[A] n)) = Θ ((a.restrictScalars A).lTensor B (a n)) := by
    change (((coactionToDescentFwd A B a).restrictScalars A).rTensor B)
        ((TensorProduct.assoc A B N B).symm
          (b₁ ⊗ₜ[A] (b₂ • TensorProduct.comm A B N (a n)))) =
      Θ ((a.restrictScalars A).lTensor B (a n))
    generalize a n = z
    refine TensorProduct.induction_on z (by simp) (fun c m => ?_) (fun z₁ z₂ h₁ h₂ => by
      rw [map_add, smul_add, TensorProduct.tmul_add, map_add, map_add, map_add, map_add, h₁, h₂])
    simp only [TensorProduct.comm_tmul, TensorProduct.smul_tmul', TensorProduct.assoc_symm_tmul,
      LinearMap.rTensor_tmul, LinearMap.restrictScalars_apply, coactionToDescentFwd_tmul,
      LinearMap.lTensor_tmul, map_smul]
    generalize a m = w
    refine TensorProduct.induction_on w (by simp) (fun d m' => ?_) (fun w₁ w₂ h₁ h₂ => by
      rw [smul_add, map_add, smul_add, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
        h₁, h₂])
    simp [hΘ_tmul, TensorProduct.smul_tmul']
  have hRHS : cocycleRHS A B N ((coactionToDescentFwd A B a).restrictScalars A)
      (b₁ ⊗ₜ[A] (b₂ ⊗ₜ[A] n)) = Θ (comulB A B N (a n)) := by
    change ((TensorProduct.comm A B N).toLinearMap.rTensor B)
        ((TensorProduct.assoc A B N B).symm
          (b₂ ⊗ₜ[A] (b₁ • TensorProduct.comm A B N (a n)))) =
      Θ (comulB A B N (a n))
    generalize a n = z
    refine TensorProduct.induction_on z (by simp) (fun c m => ?_) (fun z₁ z₂ h₁ h₂ => by
      rw [map_add, smul_add, TensorProduct.tmul_add, map_add, map_add, map_add, map_add, h₁, h₂])
    simp [comulB_tmul, hΘ_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.smul_tmul']
  rw [hLHS, hRHS, hcoassoc n]

end CoalgebraToDescentAux

/-- Raw coaction extracted from a comonad coalgebra `X`. -/
def coalgebraRawCoaction
    (X : (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).toComonad.Coalgebra) :
    ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X.A) →ₗ[B]
      B ⊗[A] ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X.A) :=
  (extEquiv A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X.A)).toLinearMap.comp X.a.hom

lemma coalgebraRawCoaction_counit
    (X : (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).toComonad.Coalgebra)
    (n : (ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X.A) :
    mulLeftB A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X.A)
      (coalgebraRawCoaction A B X n) = n := by
  have hc := ConcreteCategory.congr_hom X.counit n
  have hsymm :
      (extEquiv A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X.A)).symm
        (coalgebraRawCoaction A B X n) = X.a n :=
    (extEquiv A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X.A)).symm_apply_apply _
  change (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).counit.app X.A (X.a n) =
    n at hc
  rw [← hsymm, counit_comp_extEquiv_symm] at hc
  exact hc

lemma coalgebraRawCoaction_coassoc
    (X : (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).toComonad.Coalgebra)
    (n : (ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X.A) :
    ((coalgebraRawCoaction A B X).restrictScalars A).lTensor B (coalgebraRawCoaction A B X n) =
      comulB A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X.A)
        (coalgebraRawCoaction A B X n) := by
  let g : X.A ⟶ (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj
      ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X.A) := X.a
  have hc : (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map
        ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).unit.app
          ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X.A)) (g n) =
      (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map
        ((ModuleCat.restrictScalars.{u} (algebraMap A B)).map g) (g n) :=
    ConcreteCategory.congr_hom X.coassoc n
  have hc' := congrArg (doubleExtEquiv A B X.A) hc
  have hsymm :
      (extEquiv A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X.A)).symm
        (coalgebraRawCoaction A B X n) = g n :=
    (extEquiv A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X.A)).symm_apply_apply _
  have h1 := doubleExtEquiv_map_comonad A B X.A g (coalgebraRawCoaction A B X n)
  have h2 := doubleExtEquiv_comul A B X.A (coalgebraRawCoaction A B X n)
  have hmap :
      (extEquivA A B ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X.A)).toLinearMap.comp
        ((ModuleCat.restrictScalars.{u} (algebraMap A B)).map g).hom =
        (coalgebraRawCoaction A B X).restrictScalars A :=
    LinearMap.ext fun _ => rfl
  rw [hmap] at h1
  rw [← hsymm, h1, h2] at hc'
  exact hc'.symm

/-- Functor `Coalgebra (extendRestrictScalarsAdj (algebraMap A B)).toComonad ⥤ DescentData A B`. -/
def coalgebraToDescent :
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).toComonad.Coalgebra ⥤
      DescentData A B where
  obj X :=
    let N := (ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X.A
    let a := coalgebraRawCoaction A B X
    { carrier := N
      equiv :=
        LinearEquiv.ofLinearMap (coactionToDescentFwd A B a) (coactionToDescentInv A B a)
          (LinearMap.ext (coactionToDescent_right_inv A B a
            (coalgebraRawCoaction_counit A B X) (coalgebraRawCoaction_coassoc A B X)))
          (LinearMap.ext (coactionToDescent_left_inv A B a
            (coalgebraRawCoaction_counit A B X) (coalgebraRawCoaction_coassoc A B X)))
      map_right_smul := coactionToDescentFwd_right_smul A B a
      cocycle := coactionToDescent_cocycle A B a (coalgebraRawCoaction_coassoc A B X) }
  map {X Y} φ :=
    { toLinearMap := (φ.f.hom :
        ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X.A) →ₗ[B]
        ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj Y.A))
      comm := fun x => by
        let NX := (ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X.A
        let NY := (ModuleCat.restrictScalars.{u} (algebraMap A B)).obj Y.A
        let fB : NX →ₗ[B] NY := φ.f.hom
        have ha : ∀ n : NX,
            coalgebraRawCoaction A B Y (fB n) =
              (fB.restrictScalars A).lTensor B (coalgebraRawCoaction A B X n) := fun n => by
          let xA : (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj NX := X.a n
          let yA : (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj NY := Y.a (fB n)
          have hh : (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map
              ((ModuleCat.restrictScalars.{u} (algebraMap A B)).map φ.f) xA = yA :=
            ConcreteCategory.congr_hom φ.h n
          have hh' := congrArg (extEquiv A B NY) hh
          have hnat := extEquiv_naturality A B
            ((ModuleCat.restrictScalars.{u} (algebraMap A B)).map φ.f) xA
          rw [hnat] at hh'
          change ((fB.restrictScalars A).baseChange B) (coalgebraRawCoaction A B X n) =
            coalgebraRawCoaction A B Y (fB n) at hh'
          have hbl : ∀ z : B ⊗[A] NX,
              (fB.restrictScalars A).baseChange B z = (fB.restrictScalars A).lTensor B z := fun z =>
            TensorProduct.induction_on z (by simp) (fun _ _ => rfl) (fun _ _ h₁ h₂ => by
              rw [map_add, map_add, h₁, h₂])
          rw [hbl] at hh'
          exact hh'.symm
        change coactionToDescentFwd A B (coalgebraRawCoaction A B Y)
            ((fB.restrictScalars A).lTensor B x) =
          (fB.restrictScalars A).rTensor B
            (coactionToDescentFwd A B (coalgebraRawCoaction A B X) x)
        refine TensorProduct.induction_on x (by simp) (fun b n => ?_) (fun x₁ x₂ h₁ h₂ => by
          rw [map_add, map_add, map_add, map_add, h₁, h₂])
        simp only [LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply,
          coactionToDescentFwd_tmul, ha n]
        generalize coalgebraRawCoaction A B X n = z
        refine TensorProduct.induction_on z (by simp) (fun c m => ?_) (fun z₁ z₂ h₁ h₂ => by
          rw [map_add, map_add, smul_add, map_add, smul_add, map_add, h₁, h₂])
        simp [TensorProduct.smul_tmul'] }
  map_id _ := by
    change DescentData.Hom.mk _ _ = DescentData.Hom.mk _ _
    congr 1
  map_comp _ _ := by
    change DescentData.Hom.mk _ _ = DescentData.Hom.mk _ _
    congr 1

/-- Identity `B`-linear map `D.carrier →ₗ[B] ((coalgebraToDescent (descentToCoalgebra D)).carrier)`. -/
def roundTripIdB (D : DescentData A B) :
    D.carrier →ₗ[B] ((coalgebraToDescent A B).obj ((descentToCoalgebra A B).obj D)).carrier where
  toFun n := n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Inverse identity `B`-linear map `((coalgebraToDescent (descentToCoalgebra D)).carrier) →ₗ[B] D.carrier`. -/
def roundTripIdBInv (D : DescentData A B) :
    ((coalgebraToDescent A B).obj ((descentToCoalgebra A B).obj D)).carrier →ₗ[B] D.carrier where
  toFun n := n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma roundTrip_equiv_comm (D : DescentData A B) (x : B ⊗[A] D.carrier) :
    ((coalgebraToDescent A B).obj ((descentToCoalgebra A B).obj D)).equiv
      (LinearMap.lTensor B ((roundTripIdB A B D).restrictScalars A) x) =
    LinearMap.rTensor B ((roundTripIdB A B D).restrictScalars A) (D.equiv x) := by
  let N' := (ModuleCat.restrictScalars.{u} (algebraMap A B)).obj ((descentToCoalgebra A B).obj D).A
  let eRes : N' ≃ₗ[A] D.carrier := resEquiv A B D.carrier
  let aD := coalgebraRawCoaction A B ((descentToCoalgebra A B).obj D)
  let D' := (coalgebraToDescent A B).obj ((descentToCoalgebra A B).obj D)
  have hres_aD : ∀ n : D.carrier,
      (eRes.toLinearMap).lTensor B (aD (eRes.symm n)) = descentRawCoaction A B D n := fun n => by
    change (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) eRes)
        (extEquiv A B N' ((comonadObjEquiv A B D.carrier).symm (descentRawCoaction A B D n))) =
      descentRawCoaction A B D n
    exact (comonadObjEquiv A B D.carrier).apply_symm_apply _
  have hinv_comm : ∀ y : D.carrier ⊗[A] B,
      coactionToDescentInv A B aD ((eRes.symm.toLinearMap).rTensor B y) =
        (eRes.symm.toLinearMap).lTensor B (D.equiv.symm y) := fun y => by
    refine TensorProduct.induction_on y (by simp) (fun n b => ?_) (fun y₁ y₂ h₁ h₂ => by
      rw [map_add, map_add, map_add, map_add, h₁, h₂])
    change coactionToDescentInv A B aD (eRes.symm n ⊗ₜ[A] b) =
      (eRes.symm.toLinearMap).lTensor B (D.equiv.symm (n ⊗ₜ[A] b))
    rw [coactionToDescentInv_tmul]
    have hnb : n ⊗ₜ[A] b = LinearMap.lTensor D.carrier (Algebra.lmul A B b) (n ⊗ₜ[A] (1 : B)) := by
      simp
    rw [hnb, descent_equiv_symm_right_smul]
    have ha : aD (eRes.symm n) = (eRes.symm.toLinearMap).lTensor B (descentRawCoaction A B D n) := by
      apply (TensorProduct.congr (LinearEquiv.refl A B) eRes).injective
      change (eRes.toLinearMap).lTensor B (aD (eRes.symm n)) =
        (eRes.toLinearMap).lTensor B ((eRes.symm.toLinearMap).lTensor B (descentRawCoaction A B D n))
      rw [hres_aD, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      have hre : eRes.toLinearMap.comp eRes.symm.toLinearMap = LinearMap.id := by
        ext m; exact eRes.apply_symm_apply m
      rw [hre, LinearMap.lTensor_id, LinearMap.id_apply]
    rw [ha, descentRawCoaction_apply]
    generalize D.equiv.symm (n ⊗ₜ[A] (1 : B)) = z
    refine TensorProduct.induction_on z (by simp) (fun c m => ?_) (fun z₁ z₂ h₁ h₂ => by
      rw [map_add, map_add, map_add, map_add, h₁, h₂])
    rfl
  apply D'.equiv.symm.injective
  rw [D'.equiv.symm_apply_apply]
  change (eRes.symm.toLinearMap).lTensor B x =
    coactionToDescentInv A B aD ((eRes.symm.toLinearMap).rTensor B (D.equiv x))
  rw [hinv_comm, D.equiv.symm_apply_apply]

/-- Equivalence of categories `DescentData A B ≌ Coalgebra (extendRestrictScalarsAdj (algebraMap A B)).toComonad`. -/
def descentDataEquivCoalgebra :
    DescentData A B ≌
      (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).toComonad.Coalgebra where
  functor := descentToCoalgebra A B
  inverse := coalgebraToDescent A B
  unitIso := NatIso.ofComponents
    (fun D =>
      { hom :=
          { toLinearMap := roundTripIdB A B D
            comm := roundTrip_equiv_comm A B D }
        inv :=
          { toLinearMap := roundTripIdBInv A B D
            comm := fun x => by
              let D' := (coalgebraToDescent A B).obj ((descentToCoalgebra A B).obj D)
              let eRes : D'.carrier ≃ₗ[A] D.carrier := resEquiv A B D.carrier
              let x₀ : B ⊗[A] D.carrier := (eRes.toLinearMap).lTensor B x
              have hx : LinearMap.lTensor B ((roundTripIdB A B D).restrictScalars A) x₀ = x := by
                change ((eRes.symm.toLinearMap).lTensor B ∘ₗ (eRes.toLinearMap).lTensor B) x = x
                rw [← LinearMap.lTensor_comp]
                have hid : eRes.symm.toLinearMap.comp eRes.toLinearMap = LinearMap.id := by
                  ext m; exact eRes.symm_apply_apply m
                rw [hid, LinearMap.lTensor_id, LinearMap.id_apply]
              have hcomm := roundTrip_equiv_comm A B D x₀
              rw [hx] at hcomm
              change D.equiv x₀ = (eRes.toLinearMap).rTensor B (D'.equiv x)
              rw [hcomm]
              change D.equiv x₀ =
                ((eRes.toLinearMap).rTensor B ∘ₗ (eRes.symm.toLinearMap).rTensor B) (D.equiv x₀)
              rw [← LinearMap.rTensor_comp]
              have hid : eRes.toLinearMap.comp eRes.symm.toLinearMap = LinearMap.id := by
                ext m; exact eRes.apply_symm_apply m
              rw [hid, LinearMap.rTensor_id, LinearMap.id_apply] }
        hom_inv_id := by
          change DescentData.Hom.mk _ _ = DescentData.Hom.mk _ _
          congr 1
        inv_hom_id := by
          change DescentData.Hom.mk _ _ = DescentData.Hom.mk _ _
          congr 1 })
    (fun _ => by
      change DescentData.Hom.mk _ _ = DescentData.Hom.mk _ _
      congr 1)
  counitIso := NatIso.ofComponents
    (fun X =>
      let NX := (ModuleCat.restrictScalars.{u} (algebraMap A B)).obj X.A
      { hom :=
          { f := 𝟙 X.A
            h := by
              let a₁ : X.A ⟶ (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).toComonad.obj X.A :=
                ((coalgebraToDescent A B ⋙ descentToCoalgebra A B).obj X).a
              change a₁ ≫ (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).toComonad.map (𝟙 X.A) =
                𝟙 X.A ≫ X.a
              rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
              ext n
              let m : NX := n
              let aX : (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj NX := X.a m
              have hceq : ∀ w : B ⊗[A] NX,
                  ((comonadObjEquiv A B NX).symm w :
                    (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj NX) =
                  (extEquiv A B NX).symm w := fun w => by
                refine TensorProduct.induction_on w (by simp; rfl) (fun b y => rfl)
                  (fun w₁ w₂ h₁ h₂ => by
                    rw [map_add, map_add]
                    exact congrArg₂ (· + ·) h₁ h₂)
              change ((comonadObjEquiv A B NX).symm
                  (coactionToDescentInv A B (coalgebraRawCoaction A B X) (m ⊗ₜ[A] (1 : B))) :
                  (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj NX) = aX
              rw [hceq, coactionToDescentInv_tmul]
              have h1 : LinearMap.lTensor B (Algebra.lsmul A A NX (1 : B))
                  (coalgebraRawCoaction A B X m) = coalgebraRawCoaction A B X m := by
                have hl : Algebra.lsmul A A NX (1 : B) = LinearMap.id := by
                  ext z; simp
                rw [hl, LinearMap.lTensor_id, LinearMap.id_apply]
              rw [h1]
              exact (extEquiv A B NX).symm_apply_apply aX }
        inv :=
          { f := 𝟙 X.A
            h := by
              let a₁ : X.A ⟶ (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).toComonad.obj X.A :=
                ((coalgebraToDescent A B ⋙ descentToCoalgebra A B).obj X).a
              change X.a ≫ (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).toComonad.map (𝟙 X.A) =
                𝟙 X.A ≫ a₁
              rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
              ext n
              let m : NX := n
              let aX : (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj NX := X.a m
              have hceq : ∀ w : B ⊗[A] NX,
                  ((comonadObjEquiv A B NX).symm w :
                    (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj NX) =
                  (extEquiv A B NX).symm w := fun w => by
                refine TensorProduct.induction_on w (by simp; rfl) (fun b y => rfl)
                  (fun w₁ w₂ h₁ h₂ => by
                    rw [map_add, map_add]
                    exact congrArg₂ (· + ·) h₁ h₂)
              change aX =
                ((comonadObjEquiv A B NX).symm
                  (coactionToDescentInv A B (coalgebraRawCoaction A B X) (m ⊗ₜ[A] (1 : B))) :
                  (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj NX)
              rw [hceq, coactionToDescentInv_tmul]
              have h1 : LinearMap.lTensor B (Algebra.lsmul A A NX (1 : B))
                  (coalgebraRawCoaction A B X m) = coalgebraRawCoaction A B X m := by
                have hl : Algebra.lsmul A A NX (1 : B) = LinearMap.id := by
                  ext z; simp
                rw [hl, LinearMap.lTensor_id, LinearMap.id_apply]
              rw [h1]
              exact ((extEquiv A B NX).symm_apply_apply aX).symm }
        hom_inv_id := by ext x; rfl
        inv_hom_id := by ext x; rfl })
    (fun _ => by ext x; rfl)

/-- The equivalence `descentDataEquivCoalgebra` identifies `comparisonFunctor A B` with
`Comonad.comparison (extendRestrictScalarsAdj (algebraMap A B))`. -/
def comparisonCompEquivIso :
    comparisonFunctor A B ⋙ (descentDataEquivCoalgebra A B).functor ≅
      Comonad.comparison (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)) :=
  NatIso.ofComponents
    (fun M =>
      let aM : B ⊗[A] M →ₗ[B] B ⊗[A] (B ⊗[A] M) :=
        descentRawCoaction A B ((comparisonFunctor A B).obj M)
      have haM_tmul : ∀ (b : B) (m : M), aM (b ⊗ₜ[A] m) = b ⊗ₜ[A] ((1 : B) ⊗ₜ[A] m) := by
        intro b m
        apply (canonicalDescentEquiv A B M).injective
        change canonicalDescentEquiv A B M
          ((canonicalDescentEquiv A B M).symm ((b ⊗ₜ[A] m) ⊗ₜ[A] (1 : B))) =
          canonicalDescentEquiv A B M (b ⊗ₜ[A] ((1 : B) ⊗ₜ[A] m))
        rw [(canonicalDescentEquiv A B M).apply_symm_apply]
        rfl
      { hom :=
          { f := ModuleCat.ofHom (extEquiv A B M).symm.toLinearMap
            h := by
              ext x
              change (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map
                  ((ModuleCat.restrictScalars.{u} (algebraMap A B)).map
                    (ModuleCat.ofHom (extEquiv A B M).symm.toLinearMap))
                  ((comonadObjEquiv A B (B ⊗[A] M)).symm (aM x)) =
                (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map
                  ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).unit.app M)
                  ((extEquiv A B M).symm x)
              refine TensorProduct.induction_on x (by simp) (fun b m => ?_) (fun x₁ x₂ h₁ h₂ => by
                simp only [map_add, h₁, h₂])
              rw [haM_tmul]
              rfl }
        inv :=
          { f := ModuleCat.ofHom (extEquiv A B M).toLinearMap
            h := by
              ext y
              obtain ⟨x, rfl⟩ := (extEquiv A B M).symm.surjective y
              change (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map
                  ((ModuleCat.restrictScalars.{u} (algebraMap A B)).map
                    (ModuleCat.ofHom (extEquiv A B M).toLinearMap))
                  ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map
                    ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).unit.app M)
                    ((extEquiv A B M).symm x)) =
                (comonadObjEquiv A B (B ⊗[A] M)).symm
                  (aM ((extEquiv A B M) ((extEquiv A B M).symm x)))
              rw [(extEquiv A B M).apply_symm_apply]
              refine TensorProduct.induction_on x (by simp) (fun b m => ?_) (fun x₁ x₂ h₁ h₂ => by
                simp only [map_add, h₁, h₂])
              rw [haM_tmul]
              rfl }
        hom_inv_id := by
          ext x
          exact (extEquiv A B M).apply_symm_apply x
        inv_hom_id := by
          ext x
          exact (extEquiv A B M).symm_apply_apply x })
    (fun {M N} g => by
      ext x
      let z : B ⊗[A] M := x
      apply (extEquiv A B N).injective
      change (extEquiv A B N) ((extEquiv A B N).symm (g.hom.baseChange B z)) =
        (extEquiv A B N)
          ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map g ((extEquiv A B M).symm z))
      rw [extEquiv_naturality, (extEquiv A B M).apply_symm_apply,
        (extEquiv A B N).apply_symm_apply])

lemma isEffectiveDescent_of_comonadic
    (h : (Comonad.comparison
      (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B))).IsEquivalence) :
    IsEffectiveDescentMorphism A B := by
  have hcomp : (comparisonFunctor A B ⋙ (descentDataEquivCoalgebra A B).functor).IsEquivalence :=
    (Functor.isEquivalence_iff_of_iso (comparisonCompEquivIso A B)).mpr h
  exact Functor.isEquivalence_of_comp_right (comparisonFunctor A B)
    (descentDataEquivCoalgebra A B).functor

end DescentCoalgebraEquiv

/-! ## Section 4: Faithfully Flat Refinement Gives Comonadicity and Effective Descent -/

section FaithfullyFlatRefinement

/-- Transfer a split equalizer across an isomorphism of parallel pairs. -/
def isSplitEqualizerOfIso {𝒞 : Type*} [Category 𝒞]
    {W X Y X' Y' : 𝒞} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} {ι : W ⟶ X}
    (s : IsSplitEqualizer f g ι) (eX : X ≅ X') (eY : Y ≅ Y')
    (hf : f ≫ eY.hom = eX.hom ≫ f') (hg : g ≫ eY.hom = eX.hom ≫ g') :
    IsSplitEqualizer f' g' (ι ≫ eX.hom) where
  leftRetraction := eX.inv ≫ s.leftRetraction
  rightRetraction := eY.inv ≫ s.rightRetraction ≫ eX.hom
  condition := by
    rw [Category.assoc, ← hf, ← Category.assoc, s.condition, Category.assoc, hg, ← Category.assoc]
  ι_leftRetraction := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, s.ι_leftRetraction]
  bottom_rightRetraction := by
    have hg' : g' ≫ eY.inv = eX.inv ≫ g := by
      rw [Iso.comp_inv_eq, Category.assoc, hg, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, hg', Category.assoc, s.bottom_rightRetraction_assoc, Iso.inv_hom_id]
  top_rightRetraction := by
    have hf' : f' ≫ eY.inv = eX.inv ≫ f := by
      rw [Iso.comp_inv_eq, Category.assoc, hf, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, hf', Category.assoc, s.top_rightRetraction_assoc, Category.assoc]

/-- Transfer a split equalizer across an isomorphism of its equalizer object. -/
def isSplitEqualizerOfConeIso {𝒞 : Type*} [Category 𝒞]
    {W W' X Y : 𝒞} {f g : X ⟶ Y} {ι : W ⟶ X} {ι' : W' ⟶ X}
    (s : IsSplitEqualizer f g ι) (eW : W' ≅ W) (hι : eW.hom ≫ ι = ι') :
    IsSplitEqualizer f g ι' where
  leftRetraction := s.leftRetraction ≫ eW.inv
  rightRetraction := s.rightRetraction
  condition := by rw [← hι, Category.assoc, s.condition, Category.assoc]
  ι_leftRetraction := by rw [← hι, Category.assoc, s.ι_leftRetraction_assoc, Iso.hom_inv_id]
  bottom_rightRetraction := s.bottom_rightRetraction
  top_rightRetraction := by
    rw [s.top_rightRetraction, ← hι, Category.assoc, Iso.inv_hom_id_assoc]

/-- Natural symmetry isomorphism `(C ⊗[A] -) ⋙ (B ⊗[A] -) ≅ (B ⊗[A] -) ⋙ (C ⊗[A] -)` on `ModuleCat A`. -/
def tensorSwapNatIso (A B C : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [CommRing C] [Algebra A C] :
    ModuleCat.extendScalars.{u, u, u} (algebraMap A C) ⋙
      ModuleCat.restrictScalars.{u} (algebraMap A C) ⋙
      ModuleCat.extendScalars.{u, u, u} (algebraMap A B) ⋙
      ModuleCat.restrictScalars.{u} (algebraMap A B) ≅
    ModuleCat.extendScalars.{u, u, u} (algebraMap A B) ⋙
      ModuleCat.restrictScalars.{u} (algebraMap A B) ⋙
      ModuleCat.extendScalars.{u, u, u} (algebraMap A C) ⋙
      ModuleCat.restrictScalars.{u} (algebraMap A C) :=
  let eBC (M : ModuleCat.{u} A) :
      ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj
        ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj
          ((ModuleCat.restrictScalars.{u} (algebraMap A C)).obj
            ((ModuleCat.extendScalars.{u, u, u} (algebraMap A C)).obj M)))) ≃ₗ[A]
        B ⊗[A] (C ⊗[A] M) :=
    (extEquivA A B _).trans (TensorProduct.congr (LinearEquiv.refl A B) (extEquivA A C M))
  let eCB (M : ModuleCat.{u} A) :
      ((ModuleCat.restrictScalars.{u} (algebraMap A C)).obj
        ((ModuleCat.extendScalars.{u, u, u} (algebraMap A C)).obj
          ((ModuleCat.restrictScalars.{u} (algebraMap A B)).obj
            ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj M)))) ≃ₗ[A]
        C ⊗[A] (B ⊗[A] M) :=
    (extEquivA A C _).trans (TensorProduct.congr (LinearEquiv.refl A C) (extEquivA A B M))
  NatIso.ofComponents
    (fun M => LinearEquiv.toModuleIso ((eBC M).trans ((TensorProduct.leftComm A B C M).trans (eCB M).symm)))
    (fun {M N} g => by
      ext y
      apply (eCB N).injective
      change eCB N ((eCB N).symm (TensorProduct.leftComm A B C N
          (eBC N (((ModuleCat.restrictScalars.{u} (algebraMap A B)).map
            ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map
              ((ModuleCat.restrictScalars.{u} (algebraMap A C)).map
                ((ModuleCat.extendScalars.{u, u, u} (algebraMap A C)).map g)))) y)))) =
        eCB N (((ModuleCat.restrictScalars.{u} (algebraMap A C)).map
          ((ModuleCat.extendScalars.{u, u, u} (algebraMap A C)).map
            ((ModuleCat.restrictScalars.{u} (algebraMap A B)).map
              ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map g))))
          ((eCB M).symm (TensorProduct.leftComm A B C M (eBC M y))))
      rw [(eCB N).apply_symm_apply]
      have hBC : ∀ w, eBC N (((ModuleCat.restrictScalars.{u} (algebraMap A B)).map
            ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map
              ((ModuleCat.restrictScalars.{u} (algebraMap A C)).map
                ((ModuleCat.extendScalars.{u, u, u} (algebraMap A C)).map g)))) w) =
          (g.hom.lTensor C).lTensor B (eBC M w) := fun w => by
        dsimp only [eBC, LinearEquiv.trans_apply]
        rw [extEquivA_naturality A B]
        change (LinearMap.lTensor B (extEquivA A C N).toLinearMap)
            ((LinearMap.lTensor B ((ModuleCat.restrictScalars.{u} (algebraMap A C)).map
              ((ModuleCat.extendScalars.{u, u, u} (algebraMap A C)).map g)).hom)
              (extEquivA A B _ w)) =
          (LinearMap.lTensor B (g.hom.lTensor C))
            ((LinearMap.lTensor B (extEquivA A C M).toLinearMap) (extEquivA A B _ w))
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
          ← LinearMap.lTensor_comp]
        congr 2
        ext z
        exact extEquivA_naturality A C g z
      have hCB : ∀ w, eCB N (((ModuleCat.restrictScalars.{u} (algebraMap A C)).map
            ((ModuleCat.extendScalars.{u, u, u} (algebraMap A C)).map
              ((ModuleCat.restrictScalars.{u} (algebraMap A B)).map
                ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map g)))) w) =
          (g.hom.lTensor B).lTensor C (eCB M w) := fun w => by
        dsimp only [eCB, LinearEquiv.trans_apply]
        rw [extEquivA_naturality A C]
        change (LinearMap.lTensor C (extEquivA A B N).toLinearMap)
            ((LinearMap.lTensor C ((ModuleCat.restrictScalars.{u} (algebraMap A B)).map
              ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map g)).hom)
              (extEquivA A C _ w)) =
          (LinearMap.lTensor C (g.hom.lTensor B))
            ((LinearMap.lTensor C (extEquivA A B M).toLinearMap) (extEquivA A C _ w))
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
          ← LinearMap.lTensor_comp]
        congr 2
        ext z
        exact extEquivA_naturality A B g z
      rw [hBC, hCB, (eCB M).apply_symm_apply]
      generalize eBC M y = x
      refine TensorProduct.induction_on x (by simp) (fun b z => ?_) (fun x₁ x₂ h₁ h₂ => by
        rw [map_add, map_add, map_add, map_add, h₁, h₂])
      refine TensorProduct.induction_on z (by simp) (fun c m => ?_) (fun z₁ z₂ h₁ h₂ => by
        rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, h₁, h₂])
      simp)

/-- Natural isomorphism `extendScalars (algebraMap A B) ⋙ extendScalars ψ ≅ extendScalars (algebraMap A C)`. -/
def extendScalarsRefinementIso (A B C : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [CommRing C] [Algebra A C] (ψ : B →ₐ[A] C) :
    ModuleCat.extendScalars.{u, u, u} (algebraMap A B) ⋙
      ModuleCat.extendScalars.{u, u, u} ψ.toRingHom ≅
    ModuleCat.extendScalars.{u, u, u} (algebraMap A C) :=
  (ModuleCat.extendScalarsComp (algebraMap A B) ψ.toRingHom).symm ≪≫
    eqToIso (congrArg ModuleCat.extendScalars.{u, u, u} ψ.comp_algebraMap)

lemma reflectsIsomorphisms_of_refinement (A B C : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [CommRing C] [Algebra A C] [Module.FaithfullyFlat A C] (ψ : B →ₐ[A] C) :
    (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).ReflectsIsomorphisms := by
  have hff : (algebraMap A C).FaithfullyFlat := by
    rwa [RingHom.faithfullyFlat_algebraMap_iff]
  have : (ModuleCat.extendScalars.{u, u, u} (algebraMap A C)).ReflectsIsomorphisms :=
    ModuleCat.reflectsIsomorphisms_extendScalars_of_faithfullyFlat hff
  refine ⟨fun {M N} g hg => ?_⟩
  have hgP : IsIso ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B) ⋙
      ModuleCat.extendScalars.{u, u, u} ψ.toRingHom).map g) := by
    change IsIso ((ModuleCat.extendScalars.{u, u, u} ψ.toRingHom).map
      ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).map g))
    infer_instance
  have hgH : IsIso ((ModuleCat.extendScalars.{u, u, u} (algebraMap A C)).map g) := by
    have hnat := (extendScalarsRefinementIso A B C ψ).hom.naturality g
    have hEq : (ModuleCat.extendScalars.{u, u, u} (algebraMap A C)).map g =
        (extendScalarsRefinementIso A B C ψ).inv.app M ≫
          (ModuleCat.extendScalars.{u, u, u} (algebraMap A B) ⋙
            ModuleCat.extendScalars.{u, u, u} ψ.toRingHom).map g ≫
          (extendScalarsRefinementIso A B C ψ).hom.app N := by
      rw [hnat, Iso.inv_hom_id_app_assoc]
    rw [hEq]
    infer_instance
  exact isIso_of_reflects_iso g (ModuleCat.extendScalars.{u, u, u} (algebraMap A C))

/-- Key Beck comonadicity step: if `A → B` admits a faithfully flat refinement `ψ : B →ₐ[A] C`,
then `extendScalars (algebraMap A B)` preserves all `F`-cosplit equalizers. -/
private lemma preservesCosplitEqualizers_of_refinement (A B C : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [CommRing C] [Algebra A C] [Module.FaithfullyFlat A C] (ψ : B →ₐ[A] C)
    {X Y : ModuleCat.{u} A} (f g : X ⟶ Y)
    [(ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).IsCosplitPair f g] :
    PreservesLimit (parallelPair f g) (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)) := by
    let F := ModuleCat.extendScalars.{u, u, u} (algebraMap A B)
    let G := ModuleCat.restrictScalars.{u} (algebraMap A B)
    let H := ModuleCat.extendScalars.{u, u, u} (algebraMap A C)
    let P := ModuleCat.extendScalars.{u, u, u} ψ.toRingHom
    let RC := ModuleCat.restrictScalars.{u} (algebraMap A C)
    let eFP : F ⋙ P ≅ H := extendScalarsRefinementIso A B C ψ
    have hff : (algebraMap A C).FaithfullyFlat := by
      rwa [RingHom.faithfullyFlat_algebraMap_iff]
    have : PreservesFiniteLimits H :=
      ModuleCat.preservesFiniteLimits_extendScalars_of_flat hff.flat
    have : H.ReflectsIsomorphisms :=
      ModuleCat.reflectsIsomorphisms_extendScalars_of_faithfullyFlat hff
    -- Unpack the F-split equalizer `i_B : E_B ⟶ F.obj X` of `F.map f, F.map g`.
    let E_B : ModuleCat.{u} B := HasSplitEqualizer.equalizerOfSplit (F.map f) (F.map g)
    let i_B : E_B ⟶ F.obj X := HasSplitEqualizer.equalizerι (F.map f) (F.map g)
    let s_B : IsSplitEqualizer (F.map f) (F.map g) i_B :=
      HasSplitEqualizer.isSplitEqualizer (F.map f) (F.map g)
    -- Step 1: Apply `P` and transport via `eFP` to get a split equalizer of `H.map f, H.map g`.
    let s_C : IsSplitEqualizer (H.map f) (H.map g) (P.map i_B ≫ eFP.hom.app X) :=
      isSplitEqualizerOfIso (s_B.map P) (eFP.app X) (eFP.app Y)
        (eFP.hom.naturality f) (eFP.hom.naturality g)
    -- Step 2: Since `H` is flat, `H.map (equalizer.ι f g)` is ALSO an equalizer of `H.map f, H.map g`.
    let hcH := isLimitOfHasEqualizerOfPreservesLimit H f g
    let wH : H.obj (equalizer f g) ≅ P.obj E_B :=
      IsLimit.conePointUniqueUpToIso hcH s_C.isEqualizer
    have hwH : wH.hom ≫ (P.map i_B ≫ eFP.hom.app X) = H.map (equalizer.ι f g) :=
      IsLimit.conePointUniqueUpToIso_hom_comp hcH s_C.isEqualizer WalkingParallelPair.zero
    -- Therefore `H.map (equalizer.ι f g)` is itself a split equalizer in `ModuleCat C`.
    let s_H : IsSplitEqualizer (H.map f) (H.map g) (H.map (equalizer.ι f g)) :=
      isSplitEqualizerOfConeIso s_C wH hwH
    -- Step 3: Apply `RC ⋙ F ⋙ G` (any functor preserves split equalizers) and swap `C` and `B`.
    let s_BC : IsSplitEqualizer
        ((H ⋙ RC ⋙ F ⋙ G).map f) ((H ⋙ RC ⋙ F ⋙ G).map g)
        ((H ⋙ RC ⋙ F ⋙ G).map (equalizer.ι f g)) :=
      s_H.map (RC ⋙ F ⋙ G)
    let sw := tensorSwapNatIso A B C
    let s_CB : IsSplitEqualizer
        ((F ⋙ G ⋙ H ⋙ RC).map f) ((F ⋙ G ⋙ H ⋙ RC).map g)
        ((H ⋙ RC ⋙ F ⋙ G).map (equalizer.ι f g) ≫ sw.hom.app X) :=
      isSplitEqualizerOfIso s_BC (sw.app X) (sw.app Y) (sw.hom.naturality f) (sw.hom.naturality g)
    have hsw : sw.hom.app (equalizer f g) ≫ (F ⋙ G ⋙ H ⋙ RC).map (equalizer.ι f g) =
        (H ⋙ RC ⋙ F ⋙ G).map (equalizer.ι f g) ≫ sw.hom.app X :=
      (sw.hom.naturality (equalizer.ι f g)).symm
    let s_CB' : IsSplitEqualizer
        ((F ⋙ G ⋙ H ⋙ RC).map f) ((F ⋙ G ⋙ H ⋙ RC).map g)
        ((F ⋙ G ⋙ H ⋙ RC).map (equalizer.ι f g)) :=
      isSplitEqualizerOfConeIso s_CB (sw.app (equalizer f g)).symm (by
        rw [← hsw]
        exact (sw.app (equalizer f g)).inv_hom_id_assoc _)
    -- Step 4: Compare `F.obj (equalizer f g)` with `E_B` via `k : F.obj (equalizer f g) ⟶ E_B`.
    let forkF : Fork (F.map f) (F.map g) :=
      Fork.ofι (F.map (equalizer.ι f g)) (by rw [← F.map_comp, equalizer.condition, F.map_comp])
    let k : F.obj (equalizer f g) ⟶ E_B := s_B.isEqualizer.lift forkF
    have hk : k ≫ i_B = F.map (equalizer.ι f g) := s_B.isEqualizer.fac forkF WalkingParallelPair.zero
    -- Apply `G ⋙ H ⋙ RC` to `s_B` to get another limit fork for `(F ⋙ G ⋙ H ⋙ RC).map f, g`.
    let s_EB : IsSplitEqualizer
        ((F ⋙ G ⋙ H ⋙ RC).map f) ((F ⋙ G ⋙ H ⋙ RC).map g)
        ((G ⋙ H ⋙ RC).map i_B) :=
      s_B.map (G ⋙ H ⋙ RC)
    -- `((G ⋙ H ⋙ RC).map k)` is the unique comparison between two limit cones, hence an isomorphism.
    let uIso := IsLimit.conePointUniqueUpToIso s_CB'.isEqualizer s_EB.isEqualizer
    have hk_eq : RC.map (H.map (G.map k)) = uIso.hom := by
      apply Fork.IsLimit.hom_ext s_EB.isEqualizer
      change (G ⋙ H ⋙ RC).map k ≫ (G ⋙ H ⋙ RC).map i_B = _
      rw [← (G ⋙ H ⋙ RC).map_comp, hk]
      exact (IsLimit.conePointUniqueUpToIso_hom_comp s_CB'.isEqualizer s_EB.isEqualizer
        WalkingParallelPair.zero).symm
    have : IsIso (RC.map (H.map (G.map k))) := by
      rw [hk_eq]
      exact Iso.isIso_hom uIso
    -- Step 5: Reflect isomorphisms through `RC`, `H`, and `G`.
    have : IsIso (H.map (G.map k)) := isIso_of_reflects_iso (H.map (G.map k)) RC
    have : IsIso (G.map k) := isIso_of_reflects_iso (G.map k) H
    have : IsIso k := isIso_of_reflects_iso k G
    -- Step 6: Since `k : F.obj (equalizer f g) ≅ E_B` intertwines `F.map (equalizer.ι f g)` and `i_B`,
    -- `F.map (equalizer.ι f g)` is a limit fork for `F.map f, F.map g`.
    let s_F : IsSplitEqualizer (F.map f) (F.map g) (F.map (equalizer.ι f g)) :=
      isSplitEqualizerOfConeIso s_B (asIso k) hk
    exact preservesLimit_of_preserves_limit_cone (equalizerIsEqualizer f g)
      ((isLimitMapConeForkEquiv F (equalizer.condition f g)).symm s_F.isEqualizer)

lemma isEffectiveDescent_of_refinement (A B C : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [CommRing C] [Algebra A C] [Module.FaithfullyFlat A C] (ψ : B →ₐ[A] C) :
    IsEffectiveDescentMorphism A B := by
  have : (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_refinement A B C ψ
  have : Comonad.HasEqualizerOfIsCosplitPair
      (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)) :=
    ⟨fun _ _ => inferInstance⟩
  have : Comonad.PreservesLimitOfIsCosplitPair
      (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)) :=
    ⟨fun f g _ => preservesCosplitEqualizers_of_refinement A B C ψ f g⟩
  let hcom := Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B))
  exact isEffectiveDescent_of_comonadic A B hcom.eqv

/-- Split base change along `C`: `C ⊗[A] B →ₐ[C] C`, `c ⊗ₜ b ↦ c * ψ b`. -/
def splitBaseChangeRetract (A B C : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [CommRing C] [Algebra A C] (ψ : B →ₐ[A] C) : (C ⊗[A] B) →ₐ[C] C :=
  let gA : C ⊗[A] B →ₐ[A] C :=
    Algebra.TensorProduct.lift (AlgHom.id A C) ψ (fun _ _ => Commute.all _ _)
  { gA with
    commutes' := fun c => by
      change Algebra.TensorProduct.lift (AlgHom.id A C) ψ (fun _ _ => Commute.all _ _)
        (c ⊗ₜ[A] (1 : B)) = c
      rw [Algebra.TensorProduct.lift_tmul]
      simp }

lemma isPure_of_refinement (A B C : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [CommRing C] [Algebra A C] [Module.FaithfullyFlat A C] (ψ : B →ₐ[A] C) :
    IsPureAlgebra A B := by
  intro M _ _ m₁ m₂ hm
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := C) M
  have := congrArg (ψ.toLinearMap.rTensor M) hm
  simpa using this

/-- Base-change permanence of `HasFaithfullyFlatRefinement`. -/
lemma hasFaithfullyFlatRefinement_baseChange (A B C : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [CommRing C] [Algebra A C] [Module.FaithfullyFlat A C] (ψ : B →ₐ[A] C)
    (A' : Type u) [CommRing A'] [Algebra A A'] :
    HasFaithfullyFlatRefinement A' (A' ⊗[A] B) := by
  refine ⟨A' ⊗[A] C, inferInstance, inferInstance, inferInstance, ?_⟩
  let gA : A' ⊗[A] B →ₐ[A] A' ⊗[A] C := Algebra.TensorProduct.map (AlgHom.id A A') ψ
  refine ⟨{ gA with
    commutes' := fun a' => by
      change gA (a' ⊗ₜ[A] (1 : B)) = a' ⊗ₜ[A] (1 : C)
      simp [gA] }⟩

end FaithfullyFlatRefinement

/-! ## Section 5: Full Acyclicity of the Augmented Amitsur Cochain Complex -/

section AmitsurComplex

variable (A B M : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M]

def amitsurTmul (n : ℕ) (b : B) (x : AmitsurMod A B M n) : AmitsurMod A B M (n + 1) :=
  b ⊗ₜ[A] x

lemma amitsurTmul_zero (n : ℕ) (b : B) : amitsurTmul A B M n b 0 = 0 :=
  TensorProduct.tmul_zero (AmitsurMod A B M n) b

lemma amitsurTmul_sub (n : ℕ) (b : B) (x y : AmitsurMod A B M n) :
    amitsurTmul A B M n b (x - y) = amitsurTmul A B M n b x - amitsurTmul A B M n b y :=
  TensorProduct.tmul_sub b x y

lemma amitsurDiff_succ_tmul (n : ℕ) (b : B) (x : AmitsurMod A B M n) :
    amitsurDiff A B M (n + 1) (amitsurTmul A B M n b x) =
      amitsurTmul A B M (n + 1) 1 (amitsurTmul A B M n b x) -
        amitsurTmul A B M (n + 1) b (amitsurDiff A B M n x) :=
  rfl

lemma amitsurDiff_comp_amitsurDiff :
    ∀ n : ℕ, (amitsurDiff A B M (n + 1)).comp (amitsurDiff A B M n) = 0
  | 0 => by
    apply LinearMap.ext
    intro m
    change amitsurDiff A B M 1 (amitsurTmul A B M 0 1 m) = 0
    rw [amitsurDiff_succ_tmul]
    exact sub_self _
  | n + 1 => by
    have ih := amitsurDiff_comp_amitsurDiff n
    apply TensorProduct.ext'
    intro b x
    change amitsurDiff A B M (n + 2) (amitsurDiff A B M (n + 1) (amitsurTmul A B M n b x)) = 0
    rw [amitsurDiff_succ_tmul, map_sub, amitsurDiff_succ_tmul, amitsurDiff_succ_tmul,
      amitsurDiff_succ_tmul]
    have h0 : amitsurDiff A B M (n + 1) (amitsurDiff A B M n x) = 0 :=
      LinearMap.congr_fun ih x
    rw [h0, amitsurTmul_zero, sub_zero, amitsurTmul_sub, sub_sub_cancel, sub_self]

/-- Explicit contracting homotopy on `C ⊗[A] AmitsurMod A B M (n + 1) →ₗ[A] C ⊗[A] AmitsurMod A B M n`,
sending `c ⊗ₜ (b ⊗ₜ x) ↦ (c * ψ b) ⊗ₜ x`. -/
def amitsurHomotopy (C : Type u) [CommRing C] [Algebra A C] (ψ : B →ₐ[A] C) (n : ℕ) :
    C ⊗[A] AmitsurMod A B M (n + 1) →ₗ[A] C ⊗[A] AmitsurMod A B M n :=
  TensorProduct.lift
    { toFun := fun c =>
        TensorProduct.lift
          { toFun := fun b =>
              { toFun := fun x => (c * ψ b) ⊗ₜ[A] x
                map_add' := fun _ _ => TensorProduct.tmul_add _ _ _
                map_smul' := fun a x => by simp [TensorProduct.tmul_smul] }
            map_add' := fun b₁ b₂ => by
              ext x
              simp [map_add, mul_add, TensorProduct.add_tmul]
            map_smul' := fun a b => by
              ext x
              simp [Algebra.smul_def, mul_left_comm, TensorProduct.smul_tmul'] }
      map_add' := fun c₁ c₂ => by
        apply TensorProduct.ext'
        intro b x
        change ((c₁ + c₂) * ψ b) ⊗ₜ[A] x = (c₁ * ψ b) ⊗ₜ[A] x + (c₂ * ψ b) ⊗ₜ[A] x
        rw [add_mul, TensorProduct.add_tmul]
      map_smul' := fun a c => by
        apply TensorProduct.ext'
        intro b x
        change ((a • c) * ψ b) ⊗ₜ[A] x = a • ((c * ψ b) ⊗ₜ[A] x)
        rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def, TensorProduct.smul_tmul'] }

lemma amitsurHomotopy_tmul (C : Type u) [CommRing C] [Algebra A C] (ψ : B →ₐ[A] C) (n : ℕ)
    (c : C) (b : B) (x : AmitsurMod A B M n) :
    amitsurHomotopy A B M C ψ n (c ⊗ₜ[A] amitsurTmul A B M n b x) =
      (c * ψ b) ⊗ₜ[A] x :=
  rfl

lemma isAmitsurExact_of_refinement (C : Type u) [CommRing C] [Algebra A C]
    [Module.FaithfullyFlat A C] (ψ : B →ₐ[A] C) :
    IsAmitsurExact A B M := by
  constructor
  · exact isPure_of_refinement A B C ψ M
  · intro n
    apply Module.FaithfullyFlat.lTensor_reflects_exact A C
    rw [LinearMap.exact_iff]
    refine le_antisymm ?_ ?_
    · intro y hy
      rw [LinearMap.mem_ker] at hy
      let Hmap : C ⊗[A] AmitsurMod A B M (n + 1) →ₗ[A] C ⊗[A] AmitsurMod A B M (n + 1) :=
        (amitsurHomotopy A B M C ψ (n + 1)).comp ((amitsurDiff A B M (n + 1)).lTensor C) +
          ((amitsurDiff A B M n).lTensor C).comp (amitsurHomotopy A B M C ψ n)
      have hhom_map : Hmap = LinearMap.id := by
        apply TensorProduct.ext'
        intro c
        change ∀ w : B ⊗[A] AmitsurMod A B M n,
          Hmap (c ⊗ₜ[A] (w : AmitsurMod A B M (n + 1))) =
            LinearMap.id (c ⊗ₜ[A] (w : AmitsurMod A B M (n + 1)))
        let lhs : B ⊗[A] AmitsurMod A B M n →ₗ[A] C ⊗[A] AmitsurMod A B M (n + 1) :=
          Hmap.comp (TensorProduct.mk A C (AmitsurMod A B M (n + 1)) c)
        let rhs : B ⊗[A] AmitsurMod A B M n →ₗ[A] C ⊗[A] AmitsurMod A B M (n + 1) :=
          TensorProduct.mk A C (AmitsurMod A B M (n + 1)) c
        suffices lhs = rhs by
          intro w
          exact LinearMap.congr_fun this w
        apply TensorProduct.ext'
        intro b x
        change amitsurHomotopy A B M C ψ (n + 1)
            (c ⊗ₜ[A] amitsurDiff A B M (n + 1) (amitsurTmul A B M n b x)) +
          (amitsurDiff A B M n).lTensor C
            (amitsurHomotopy A B M C ψ n (c ⊗ₜ[A] amitsurTmul A B M n b x)) =
          c ⊗ₜ[A] amitsurTmul A B M n b x
        rw [amitsurDiff_succ_tmul, amitsurHomotopy_tmul, LinearMap.lTensor_tmul,
          TensorProduct.tmul_sub, map_sub, amitsurHomotopy_tmul, amitsurHomotopy_tmul,
          map_one, mul_one, sub_add_cancel]
      refine ⟨amitsurHomotopy A B M C ψ n y, ?_⟩
      have h := LinearMap.congr_fun hhom_map y
      simp only [Hmap, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hy, map_zero,
        zero_add] at h
      exact h
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
        amitsurDiff_comp_amitsurDiff A B M n, LinearMap.lTensor_zero, LinearMap.zero_apply]

end AmitsurComplex

/-! ## Section 6: Non-Flat Trivial Square-Zero Extension Family and Thick Tensor Ideals -/

section SqZeroFamily

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (x : R)

lemma hasFaithfullyFlatRefinement_sqZeroExt [Module.FaithfullyFlat R S] :
    HasFaithfullyFlatRefinement R (SqZeroExtAlg R S x) :=
  ⟨S, inferInstance, inferInstance, inferInstance,
    ⟨TrivSqZeroExt.fstHom R S (SqZeroMod R S x)⟩⟩

lemma not_flat_sqZeroExt [Module.FaithfullyFlat R S]
    (hx_nzd : x ∈ nonZeroDivisors R) (hx_nu : ¬ IsUnit x) :
    ¬ Module.Flat R (SqZeroExtAlg R S x) := by
  intro hflat
  -- Step 1: `1 mod xS` is nonzero in `S / xS` by faithful flatness of `R → S` and `¬ IsUnit x`.
  let q₁ : SqZeroMod R S x := Ideal.Quotient.mk (Ideal.span ({algebraMap R S x} : Set S)) (1 : S)
  have hq₁_ne : q₁ ≠ 0 := by
    intro h0
    have hmem : (1 : S) ∈ Ideal.span ({algebraMap R S x} : Set S) :=
      (Ideal.Quotient.eq_zero_iff_mem).mp h0
    have hmap : (Ideal.span ({x} : Set R)).map (algebraMap R S) =
        Ideal.span ({algebraMap R S x} : Set S) := by
      rw [Ideal.map_span, Set.image_singleton]
    have hcomap : (1 : R) ∈ ((Ideal.span ({x} : Set R)).map (algebraMap R S)).comap (algebraMap R S) := by
      rw [Ideal.mem_comap, map_one, hmap]
      exact hmem
    rw [Ideal.comap_map_eq_self_of_faithfullyFlat] at hcomap
    exact hx_nu ((Ideal.span_singleton_eq_top).mp ((Ideal.eq_top_iff_one _).mpr hcomap))
  -- Step 2: Multiplication by `x` on `R` is injective since `x ∈ nonZeroDivisors R`.
  let mulX : R →ₗ[R] R := Algebra.lmul R R x
  have hmulX_inj : Function.Injective mulX := by
    intro r₁ r₂ hr
    have hsub : (r₁ - r₂) * x = 0 := by
      have : x * r₁ = x * r₂ := hr
      rw [mul_comm, mul_sub, sub_eq_zero]
      exact this
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hx_nzd).2 (r₁ - r₂) hsub)
  -- Step 3: Flatness of `B = SqZeroExtAlg R S x` makes `id_B ⊗ mulX` injective,
  -- contradicting `x • inr q₁ = 0`.
  have hlt_inj : Function.Injective (mulX.lTensor (SqZeroExtAlg R S x)) :=
    Module.Flat.lTensor_preserves_injective_linearMap mulX hmulX_inj
  let b₀ : SqZeroExtAlg R S x := TrivSqZeroExt.inr q₁
  have hxb₀ : x • b₀ = 0 := by
    apply TrivSqZeroExt.ext
    · simp [b₀]
    · simp only [b₀, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero]
      rw [← algebraMap_smul S x q₁]
      change Ideal.Quotient.mk (Ideal.span ({algebraMap R S x} : Set S))
          (algebraMap R S x * 1) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
  have hzero : mulX.lTensor (SqZeroExtAlg R S x) (b₀ ⊗ₜ[R] (1 : R)) =
      mulX.lTensor (SqZeroExtAlg R S x) 0 := by
    rw [map_zero, LinearMap.lTensor_tmul]
    change b₀ ⊗ₜ[R] (x * (1 : R)) = 0
    have hx1 : x * (1 : R) = x • (1 : R) := by simp
    rw [hx1, TensorProduct.tmul_smul, TensorProduct.smul_tmul', hxb₀, TensorProduct.zero_tmul]
  have htmul0 : b₀ ⊗ₜ[R] (1 : R) = 0 := hlt_inj hzero
  have hb₀0 : b₀ = 0 := by
    have := congrArg (TensorProduct.rid R (SqZeroExtAlg R S x)) htmul0
    simpa using this
  have hq0 : q₁ = 0 := by
    have := congrArg TrivSqZeroExt.snd hb₀0
    simpa [b₀] using this
  exact hq₁_ne hq0

/-- Explicit `R`-module retraction of `B = SqZeroExtAlg R S x` off `S ⊗[R] B`. -/
def retractSqZeroExt :
    Retract
      (ModuleCat.of R (SqZeroExtAlg R S x))
      (MonoidalCategory.tensorObj
        (ModuleCat.of R S) (ModuleCat.of R (SqZeroExtAlg R S x))) where
  i := ModuleCat.ofHom (TensorProduct.mk R S (SqZeroExtAlg R S x) 1)
  r := ModuleCat.ofHom (TensorProduct.lift
    { toFun := fun s =>
        { toFun := fun b => s • b
          map_add' := fun _ _ => smul_add _ _ _
          map_smul' := fun r b => by
            simp only [RingHom.id_apply]
            rw [← algebraMap_smul S r b, smul_comm, algebraMap_smul] }
      map_add' := fun s₁ s₂ => LinearMap.ext fun b => add_smul s₁ s₂ b
      map_smul' := fun r s => LinearMap.ext fun b => smul_assoc r s b })
  retract := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    exact one_smul S b

lemma derived_retract_and_tensor_iso [Module.FaithfullyFlat R S]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    Nonempty (Retract
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of R (SqZeroExtAlg R S x)))
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
        (MonoidalCategory.tensorObj
          (ModuleCat.of R S) (ModuleCat.of R (SqZeroExtAlg R S x))))) ∧
    Nonempty (((MonoidalCategory.tensorLeft (ModuleCat.of R S)).mapDerivedCategory).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of R (SqZeroExtAlg R S x))) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
        (MonoidalCategory.tensorObj
          (ModuleCat.of R S) (ModuleCat.of R (SqZeroExtAlg R S x)))) :=
  ⟨⟨(retractSqZeroExt R S x).map (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0)⟩,
   ⟨((MonoidalCategory.tensorLeft (ModuleCat.of R S)).mapDerivedCategorySingleFunctor 0).app _⟩⟩

lemma inThickTensorIdealMod_transfer :
    InThickTensorIdealMod R (ModuleCat.of R (SqZeroExtAlg R S x)) (ModuleCat.of R R) →
      InThickTensorIdealMod R (ModuleCat.of R S) (ModuleCat.of R R) := by
  intro hB I hI hS
  have : I.IsStableUnderRetracts := hI.2.1
  have hSB : I (MonoidalCategory.tensorObj (ModuleCat.of R S)
      (ModuleCat.of R (SqZeroExtAlg R S x))) :=
    hI.2.2.2 (ModuleCat.of R S) (ModuleCat.of R (SqZeroExtAlg R S x)) hS
  have hBmem : I (ModuleCat.of R (SqZeroExtAlg R S x)) :=
    ObjectProperty.prop_of_retract I (retractSqZeroExt R S x) hSB
  exact hB I hI hBmem

lemma thickTriangulated_transfer
    {𝒯 : Type v} [Category.{w} 𝒯]
    [Preadditive 𝒯] [HasZeroObject 𝒯] [HasShift 𝒯 ℤ]
    [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] [MonoidalCategory 𝒯]
    (L : ModuleCat.{u} R ⥤ 𝒯)
    (he : Nonempty (L.obj (MonoidalCategory.tensorObj
        (ModuleCat.of R S) (ModuleCat.of R (SqZeroExtAlg R S x))) ≅
      MonoidalCategory.tensorObj
        (L.obj (ModuleCat.of R S)) (L.obj (ModuleCat.of R (SqZeroExtAlg R S x))))) :
    (∀ I : ObjectProperty 𝒯,
      IsThickTriangulatedTensorIdeal I →
      I (L.obj (ModuleCat.of R S)) →
      I (L.obj (ModuleCat.of R (SqZeroExtAlg R S x)))) ∧
    (InThickTriangulatedTensorIdeal (L.obj (ModuleCat.of R (SqZeroExtAlg R S x)))
        (L.obj (ModuleCat.of R R)) →
      InThickTriangulatedTensorIdeal (L.obj (ModuleCat.of R S))
        (L.obj (ModuleCat.of R R))) := by
  rcases he with ⟨e⟩
  have hstep : ∀ I : ObjectProperty 𝒯,
      IsThickTriangulatedTensorIdeal I →
      I (L.obj (ModuleCat.of R S)) →
      I (L.obj (ModuleCat.of R (SqZeroExtAlg R S x))) := fun I hI hS => by
    have : I.IsStableUnderRetracts := hI.2.1
    have hT : I (MonoidalCategory.tensorObj
        (L.obj (ModuleCat.of R S)) (L.obj (ModuleCat.of R (SqZeroExtAlg R S x)))) :=
      hI.2.2 _ _ hS
    have hL : I (L.obj (MonoidalCategory.tensorObj
        (ModuleCat.of R S) (ModuleCat.of R (SqZeroExtAlg R S x)))) :=
      ObjectProperty.prop_of_retract I e.retract hT
    exact ObjectProperty.prop_of_retract I ((retractSqZeroExt R S x).map L) hL
  exact ⟨hstep, fun hB I hI hS => hB I hI (hstep I hI hS)⟩

end SqZeroFamily

/-! ## Section 7: Concrete Polynomial Witnesses -/

section ConcreteWitnesses

lemma polynomial_X_nzd : (Polynomial.X : Polynomial ℤ) ∈ nonZeroDivisors (Polynomial ℤ) :=
  mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero

lemma polynomial_X_not_unit : ¬ IsUnit (Polynomial.X : Polynomial ℤ) := by
  intro hu
  have h0 : Polynomial.eval (0 : ℤ) (Polynomial.X : Polynomial ℤ) = 0 := by simp
  have hu0 : IsUnit (0 : ℤ) := by
    rw [← h0]
    exact hu.map (Polynomial.evalRingHom (0 : ℤ))
  exact not_isUnit_zero hu0

lemma mvPolynomial_X0_nzd (k : Type u) [CommRing k] [IsDomain k] :
    (MvPolynomial.X 0 : MvPolynomial ℕ k) ∈ nonZeroDivisors (MvPolynomial ℕ k) :=
  mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 0)

lemma mvPolynomial_X0_not_unit (k : Type u) [CommRing k] [IsDomain k] :
    ¬ IsUnit (MvPolynomial.X 0 : MvPolynomial ℕ k) := by
  intro hu
  have h0 : MvPolynomial.eval (fun _ : ℕ => (0 : k)) (MvPolynomial.X 0 : MvPolynomial ℕ k) = 0 := by
    simp
  have hu0 : IsUnit (0 : k) := by
    rw [← h0]
    exact hu.map (MvPolynomial.eval (fun _ : ℕ => (0 : k)))
  exact not_isUnit_zero hu0

end ConcreteWitnesses

end

end OMA.P_mo_474757

/-! ## Main Solution Theorem -/

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_474757.main := by
  open OMA.S_mo_474757 OMA.P_mo_474757 CategoryTheory in
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Descent hierarchy and faithfully flat refinement theorem
    intro A B _ _ _
    refine ⟨isDescentMorphism_of_isEffective, isPureAlgebra_of_isDescentMorphism,
      reflectsIsomorphisms_extendScalars_of_isPure, ?_⟩
    rintro ⟨C, _, _, _, ⟨ψ⟩⟩
    refine ⟨isEffectiveDescent_of_refinement A B C ψ,
      isDescentMorphism_of_isEffective (isEffectiveDescent_of_refinement A B C ψ),
      isPure_of_refinement A B C ψ,
      reflectsIsomorphisms_of_refinement A B C ψ,
      ⟨C, inferInstance, inferInstance, inferInstance, ⟨splitBaseChangeRetract A B C ψ⟩⟩,
      fun M _ _ => isAmitsurExact_of_refinement A B M C ψ, ?_⟩
    intro A' _ _
    have href' := hasFaithfullyFlatRefinement_baseChange A B C ψ A'
    rcases href' with ⟨C', _, _, _, ⟨ψ'⟩⟩
    exact ⟨⟨C', inferInstance, inferInstance, inferInstance, ⟨ψ'⟩⟩,
      isEffectiveDescent_of_refinement A' (A' ⊗[A] B) C' ψ',
      isPure_of_refinement A' (A' ⊗[A] B) C' ψ',
      reflectsIsomorphisms_of_refinement A' (A' ⊗[A] B) C' ψ',
      fun M' _ _ => isAmitsurExact_of_refinement A' (A' ⊗[A] B) M' C' ψ'⟩
  · -- Part 2: Non-flat square-zero extension family
    intro R S _ _ _ _ x hx_nzd hx_nu
    have href := hasFaithfullyFlatRefinement_sqZeroExt R S x
    have heff : IsEffectiveDescentMorphism R (SqZeroExtAlg R S x) :=
      isEffectiveDescent_of_refinement R (SqZeroExtAlg R S x) S
        (TrivSqZeroExt.fstHom R S (SqZeroMod R S x))
    have hpure : IsPureAlgebra R (SqZeroExtAlg R S x) :=
      isPure_of_refinement R (SqZeroExtAlg R S x) S
        (TrivSqZeroExt.fstHom R S (SqZeroMod R S x))
    refine ⟨href, heff, hpure, not_flat_sqZeroExt R S x hx_nzd hx_nu,
      ⟨retractSqZeroExt R S x⟩, derived_retract_and_tensor_iso R S x,
      inThickTensorIdealMod_transfer R S x, ?_⟩
    intro 𝒯 _ _ _ _ _ _ _ L he
    exact thickTriangulated_transfer R S x L he
  · -- Part 3(i): Concrete witness over Polynomial ℤ
    refine ⟨hasFaithfullyFlatRefinement_sqZeroExt (Polynomial ℤ) (Polynomial ℤ) Polynomial.X,
      isEffectiveDescent_of_refinement (Polynomial ℤ)
        (SqZeroExtAlg (Polynomial ℤ) (Polynomial ℤ) Polynomial.X) (Polynomial ℤ)
        (TrivSqZeroExt.fstHom (Polynomial ℤ) (Polynomial ℤ)
          (SqZeroMod (Polynomial ℤ) (Polynomial ℤ) Polynomial.X)),
      isPure_of_refinement (Polynomial ℤ)
        (SqZeroExtAlg (Polynomial ℤ) (Polynomial ℤ) Polynomial.X) (Polynomial ℤ)
        (TrivSqZeroExt.fstHom (Polynomial ℤ) (Polynomial ℤ)
          (SqZeroMod (Polynomial ℤ) (Polynomial ℤ) Polynomial.X)),
      not_flat_sqZeroExt (Polynomial ℤ) (Polynomial ℤ) Polynomial.X
        polynomial_X_nzd polynomial_X_not_unit⟩
  · -- Part 3(ii): Universal Zelich-base family over MvPolynomial ℕ k
    intro k _ _ S _ _ _
    exact ⟨isEffectiveDescent_of_refinement (MvPolynomial ℕ k)
        (SqZeroExtAlg (MvPolynomial ℕ k) S (MvPolynomial.X 0)) S
        (TrivSqZeroExt.fstHom (MvPolynomial ℕ k) S
          (SqZeroMod (MvPolynomial ℕ k) S (MvPolynomial.X 0))),
      not_flat_sqZeroExt (MvPolynomial ℕ k) S (MvPolynomial.X 0)
        (mvPolynomial_X0_nzd k) (mvPolynomial_X0_not_unit k),
      inThickTensorIdealMod_transfer (MvPolynomial ℕ k) S (MvPolynomial.X 0)⟩
