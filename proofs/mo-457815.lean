import OMAStatements.S_mo_457815

/-!
# Proof of MathOverflow 457815: Can Rep(G) tell us whether G is discrete?

This file proves `OMA.S_mo_457815.main` (MathOverflow 457815, posed by Andre Henriques).
Mathematical proof strategy based on the characterization by @alecdibble (desk note #1647108):

A Hausdorff locally compact topological group `G` is discrete if and only if its symmetric monoidal
dagger category `Rep(G)` satisfies the following equivalence-invariant categorical property:
there exists a nonzero special commutative dagger Frobenius semigroup `(A, μ)` in `Rep(G)`
such that for every object `Y` in `Rep(G)`, the family of copying morphisms `T : A ⟶ A ⊗ Y`
(satisfying `T ≫ (μ† ▷ Y) ≫ α = μ† ≫ (A ◁ T)`) is jointly epimorphic.
-/

namespace OMA.P_mo_457815

open OMA.S_mo_457815 CategoryTheory
open scoped TensorProduct CategoryTheory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.BraidedCategory Topology

universe u v

/-! ### Section 1: Special commutative dagger Frobenius semigroups and equivalence invariance -/

/-- A special commutative dagger Frobenius semigroup `(A, μ)` in a symmetric monoidal dagger
category `C` (with `A` nonzero). -/
structure IsSpecialCommDaggerFrob {C : SymMonDaggerCat.{v, u}}
    (A : C.Obj) (μ : A ⊗ A ⟶ A) : Prop where
  nonzero : ∃ f g : A ⟶ A, f ≠ g
  assoc : (μ ▷ A) ≫ μ = (α_ A A A).hom ≫ (A ◁ μ) ≫ μ
  comm : (β_ A A).hom ≫ μ = μ
  special : DaggerCategory.dagger μ ≫ μ = 𝟙 A
  frobL : μ ≫ DaggerCategory.dagger μ =
    (A ◁ DaggerCategory.dagger μ) ≫ (α_ A A A).inv ≫ (μ ▷ A)
  frobR : μ ≫ DaggerCategory.dagger μ =
    (DaggerCategory.dagger μ ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ μ)

/-- A copying morphism `T : A ⟶ A ⊗ Y` for `(A, μ)` with comultiplication `Δ = μ†`. -/
def IsCopying {C : SymMonDaggerCat.{v, u}} {A : C.Obj} (μ : A ⊗ A ⟶ A)
    {Y : C.Obj} (T : A ⟶ A ⊗ Y) : Prop :=
  T ≫ (DaggerCategory.dagger μ ▷ Y) ≫ (α_ A A Y).hom =
    DaggerCategory.dagger μ ≫ (A ◁ T)

/-- Intrinsic property of a symmetric monoidal dagger category characterizing discreteness of `G`
when evaluated on `Rep(G)`. -/
def HasJointlyEpiFrobenius (C : SymMonDaggerCat.{v, u}) : Prop :=
  ∃ (A : C.Obj) (μ : A ⊗ A ⟶ A),
    IsSpecialCommDaggerFrob A μ ∧
    ∀ (Y Z : C.Obj) (f g : A ⊗ Y ⟶ Z),
      (∀ T : A ⟶ A ⊗ Y, IsCopying μ T → T ≫ f = T ≫ g) → f = g

lemma isCopying_comp_whiskerLeft {C : SymMonDaggerCat.{v, u}} {A Y Y' : C.Obj}
    {μ : A ⊗ A ⟶ A} {T : A ⟶ A ⊗ Y} (hT : IsCopying μ T) (k : Y ⟶ Y') :
    IsCopying μ (T ≫ (A ◁ k)) := by
  dsimp [IsCopying] at hT ⊢
  rw [Category.assoc]
  have h1 : (A ◁ k) ≫ (DaggerCategory.dagger μ ▷ Y') =
      (DaggerCategory.dagger μ ▷ Y) ≫ ((A ⊗ A) ◁ k) := by
    rw [← CategoryTheory.MonoidalCategory.id_tensorHom,
      ← CategoryTheory.MonoidalCategory.tensorHom_id,
      ← CategoryTheory.MonoidalCategory.tensorHom_id,
      ← CategoryTheory.MonoidalCategory.id_tensorHom,
      CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom,
      CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
  rw [reassoc_of% h1, CategoryTheory.MonoidalCategory.associator_naturality_right]
  rw [← Category.assoc, ← Category.assoc, Category.assoc T, hT]
  simp [Category.assoc]

lemma isSpecialCommDaggerFrob_of_unitaryIso {C : SymMonDaggerCat.{v, u}}
    {A B : C.Obj} (u : A ≅ B) (hu : DaggerCategory.dagger u.hom = u.inv)
    {ν : B ⊗ B ⟶ B} (hν : IsSpecialCommDaggerFrob B ν) :
    IsSpecialCommDaggerFrob A ((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv) := by
  have hu' : DaggerCategory.dagger u.inv = u.hom := by
    rw [← hu, DaggerCategory.dagger_dagger]
  have hdag : DaggerCategory.dagger ((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv) =
      u.hom ≫ DaggerCategory.dagger ν ≫ (u.inv ⊗ₘ u.inv) := by
    simp only [DaggerCategory.dagger_comp, SymmetricMonoidalDaggerCategory.dagger_tensorHom,
      hu, hu', Category.assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hν.nonzero with ⟨f, g, hfg⟩
    refine ⟨u.hom ≫ f ≫ u.inv, u.hom ≫ g ≫ u.inv, fun h => hfg ?_⟩
    have h1 := congrArg (fun k => u.inv ≫ k ≫ u.hom) h
    simpa [Category.assoc] using h1
  · have h1 : (((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv) ▷ A) ≫ ((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv) =
        (((u.hom ⊗ₘ u.hom) ⊗ₘ u.hom) ≫ (ν ▷ B) ≫ ν) ≫ u.inv := by
      calc
        (((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv) ▷ A) ≫ ((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv)
          = (((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv) ⊗ₘ 𝟙 A) ≫ (u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv := by
            rw [CategoryTheory.MonoidalCategory.tensorHom_id]
        _ = ((((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv) ≫ u.hom) ⊗ₘ (𝟙 A ≫ u.hom)) ≫ ν ≫ u.inv := by
            rw [CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc]
        _ = (((u.hom ⊗ₘ u.hom) ≫ ν) ⊗ₘ u.hom) ≫ ν ≫ u.inv := by
            simp [Category.assoc]
        _ = ((u.hom ⊗ₘ u.hom) ⊗ₘ u.hom) ≫ (ν ⊗ₘ 𝟙 B) ≫ ν ≫ u.inv := by
            rw [CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id]
        _ = (((u.hom ⊗ₘ u.hom) ⊗ₘ u.hom) ≫ (ν ▷ B) ≫ ν) ≫ u.inv := by
            simp [Category.assoc, CategoryTheory.MonoidalCategory.tensorHom_id]
    have h2 : (α_ A A A).hom ≫ (A ◁ ((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv)) ≫
          ((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv) =
        (((u.hom ⊗ₘ u.hom) ⊗ₘ u.hom) ≫ (α_ B B B).hom ≫ (B ◁ ν) ≫ ν) ≫ u.inv := by
      calc
        (α_ A A A).hom ≫ (A ◁ ((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv)) ≫ ((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv)
          = (α_ A A A).hom ≫ (𝟙 A ⊗ₘ ((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv)) ≫
              (u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv := by
            rw [CategoryTheory.MonoidalCategory.id_tensorHom]
        _ = (α_ A A A).hom ≫ ((𝟙 A ≫ u.hom) ⊗ₘ (((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv) ≫ u.hom)) ≫
              ν ≫ u.inv := by
            rw [CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc]
        _ = (α_ A A A).hom ≫ (u.hom ⊗ₘ ((u.hom ⊗ₘ u.hom) ≫ ν)) ≫ ν ≫ u.inv := by
            simp [Category.assoc]
        _ = (α_ A A A).hom ≫ (u.hom ⊗ₘ (u.hom ⊗ₘ u.hom)) ≫ (𝟙 B ⊗ₘ ν) ≫ ν ≫ u.inv := by
            rw [CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id]
        _ = ((u.hom ⊗ₘ u.hom) ⊗ₘ u.hom) ≫ (α_ B B B).hom ≫ (𝟙 B ⊗ₘ ν) ≫ ν ≫ u.inv := by
            rw [← CategoryTheory.MonoidalCategory.associator_naturality_assoc]
        _ = (((u.hom ⊗ₘ u.hom) ⊗ₘ u.hom) ≫ (α_ B B B).hom ≫ (B ◁ ν) ≫ ν) ≫ u.inv := by
            simp [Category.assoc, CategoryTheory.MonoidalCategory.id_tensorHom]
    rw [h1, h2, hν.assoc]
  · rw [← Category.assoc, ← CategoryTheory.BraidedCategory.braiding_naturality,
      Category.assoc, reassoc_of% hν.comm]
  · rw [hdag]
    simp only [Category.assoc]
    rw [CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id,
      CategoryTheory.MonoidalCategory.id_tensorHom_id, Category.id_comp]
    rw [← Category.assoc (DaggerCategory.dagger ν), hν.special, Category.id_comp, Iso.hom_inv_id]
  · rw [hdag]
    have hL : ((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv) ≫
          (u.hom ≫ DaggerCategory.dagger ν ≫ (u.inv ⊗ₘ u.inv)) =
        (u.hom ⊗ₘ u.hom) ≫ (B ◁ DaggerCategory.dagger ν) ≫ (α_ B B B).inv ≫ (ν ▷ B) ≫
          (u.inv ⊗ₘ u.inv) := by
      calc
        ((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv) ≫ (u.hom ≫ DaggerCategory.dagger ν ≫ (u.inv ⊗ₘ u.inv))
          = (u.hom ⊗ₘ u.hom) ≫ (ν ≫ DaggerCategory.dagger ν) ≫ (u.inv ⊗ₘ u.inv) := by
            simp [Category.assoc]
        _ = (u.hom ⊗ₘ u.hom) ≫ (B ◁ DaggerCategory.dagger ν) ≫ (α_ B B B).inv ≫ (ν ▷ B) ≫
              (u.inv ⊗ₘ u.inv) := by
            rw [hν.frobL]; simp [Category.assoc]
    have hR : (A ◁ (u.hom ≫ DaggerCategory.dagger ν ≫ (u.inv ⊗ₘ u.inv))) ≫ (α_ A A A).inv ≫
          (((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv) ▷ A) =
        (u.hom ⊗ₘ u.hom) ≫ (B ◁ DaggerCategory.dagger ν) ≫ (α_ B B B).inv ≫ (ν ▷ B) ≫
          (u.inv ⊗ₘ u.inv) := by
      calc
        (A ◁ (u.hom ≫ DaggerCategory.dagger ν ≫ (u.inv ⊗ₘ u.inv))) ≫ (α_ A A A).inv ≫
            (((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv) ▷ A)
          = (𝟙 A ⊗ₘ (u.hom ≫ DaggerCategory.dagger ν)) ≫ (𝟙 A ⊗ₘ (u.inv ⊗ₘ u.inv)) ≫
              (α_ A A A).inv ≫ (((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv) ⊗ₘ 𝟙 A) := by
            simp only [Category.assoc, ← CategoryTheory.MonoidalCategory.id_tensorHom,
              ← CategoryTheory.MonoidalCategory.tensorHom_id,
              CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp]
        _ = (𝟙 A ⊗ₘ (u.hom ≫ DaggerCategory.dagger ν)) ≫ (α_ A B B).inv ≫
              ((𝟙 A ⊗ₘ u.inv) ⊗ₘ u.inv) ≫ (((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv) ⊗ₘ 𝟙 A) := by
            rw [CategoryTheory.MonoidalCategory.associator_inv_naturality_assoc]
        _ = (𝟙 A ⊗ₘ (u.hom ≫ DaggerCategory.dagger ν)) ≫ (α_ A B B).inv ≫
              (((u.hom ⊗ₘ 𝟙 B) ≫ ν ≫ u.inv) ⊗ₘ u.inv) := by
            rw [CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom,
              CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc]
            simp [Category.assoc]
        _ = (𝟙 A ⊗ₘ (u.hom ≫ DaggerCategory.dagger ν)) ≫ (α_ A B B).inv ≫
              ((u.hom ⊗ₘ 𝟙 B) ⊗ₘ 𝟙 B) ≫ ((ν ≫ u.inv) ⊗ₘ u.inv) := by
            rw [CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
        _ = (𝟙 A ⊗ₘ (u.hom ≫ DaggerCategory.dagger ν)) ≫ (u.hom ⊗ₘ (𝟙 B ⊗ₘ 𝟙 B)) ≫
              (α_ B B B).inv ≫ ((ν ≫ u.inv) ⊗ₘ u.inv) := by
            rw [← CategoryTheory.MonoidalCategory.associator_inv_naturality_assoc]
        _ = (u.hom ⊗ₘ (u.hom ≫ DaggerCategory.dagger ν)) ≫ (α_ B B B).inv ≫
              ((ν ≫ u.inv) ⊗ₘ u.inv) := by
            rw [CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc,
              CategoryTheory.MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
        _ = (u.hom ⊗ₘ u.hom) ≫ (B ◁ DaggerCategory.dagger ν) ≫ (α_ B B B).inv ≫ (ν ▷ B) ≫
              (u.inv ⊗ₘ u.inv) := by
            simp only [← CategoryTheory.MonoidalCategory.id_tensorHom,
              ← CategoryTheory.MonoidalCategory.tensorHom_id,
              CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc,
              CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom,
              Category.comp_id, Category.id_comp]
    rw [hL, hR]
  · rw [hdag]
    have hL : ((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv) ≫
          (u.hom ≫ DaggerCategory.dagger ν ≫ (u.inv ⊗ₘ u.inv)) =
        (u.hom ⊗ₘ u.hom) ≫ (DaggerCategory.dagger ν ▷ B) ≫ (α_ B B B).hom ≫ (B ◁ ν) ≫
          (u.inv ⊗ₘ u.inv) := by
      calc
        ((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv) ≫ (u.hom ≫ DaggerCategory.dagger ν ≫ (u.inv ⊗ₘ u.inv))
          = (u.hom ⊗ₘ u.hom) ≫ (ν ≫ DaggerCategory.dagger ν) ≫ (u.inv ⊗ₘ u.inv) := by
            simp [Category.assoc]
        _ = (u.hom ⊗ₘ u.hom) ≫ (DaggerCategory.dagger ν ▷ B) ≫ (α_ B B B).hom ≫ (B ◁ ν) ≫
              (u.inv ⊗ₘ u.inv) := by
            rw [hν.frobR]; simp [Category.assoc]
    have hR : ((u.hom ≫ DaggerCategory.dagger ν ≫ (u.inv ⊗ₘ u.inv)) ▷ A) ≫ (α_ A A A).hom ≫
          (A ◁ ((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv)) =
        (u.hom ⊗ₘ u.hom) ≫ (DaggerCategory.dagger ν ▷ B) ≫ (α_ B B B).hom ≫ (B ◁ ν) ≫
          (u.inv ⊗ₘ u.inv) := by
      calc
        ((u.hom ≫ DaggerCategory.dagger ν ≫ (u.inv ⊗ₘ u.inv)) ▷ A) ≫ (α_ A A A).hom ≫
            (A ◁ ((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv))
          = ((u.hom ≫ DaggerCategory.dagger ν) ⊗ₘ 𝟙 A) ≫ ((u.inv ⊗ₘ u.inv) ⊗ₘ 𝟙 A) ≫
              (α_ A A A).hom ≫ (𝟙 A ⊗ₘ ((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv)) := by
            simp only [Category.assoc, ← CategoryTheory.MonoidalCategory.id_tensorHom,
              ← CategoryTheory.MonoidalCategory.tensorHom_id,
              CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp]
        _ = ((u.hom ≫ DaggerCategory.dagger ν) ⊗ₘ 𝟙 A) ≫ (α_ B B A).hom ≫
              (u.inv ⊗ₘ (u.inv ⊗ₘ 𝟙 A)) ≫ (𝟙 A ⊗ₘ ((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv)) := by
            rw [CategoryTheory.MonoidalCategory.associator_naturality_assoc]
        _ = ((u.hom ≫ DaggerCategory.dagger ν) ⊗ₘ 𝟙 A) ≫ (α_ B B A).hom ≫
              (u.inv ⊗ₘ ((𝟙 B ⊗ₘ u.hom) ≫ ν ≫ u.inv)) := by
            rw [CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom,
              CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc]
            simp [Category.assoc]
        _ = ((u.hom ≫ DaggerCategory.dagger ν) ⊗ₘ 𝟙 A) ≫ (α_ B B A).hom ≫
              (𝟙 B ⊗ₘ (𝟙 B ⊗ₘ u.hom)) ≫ (u.inv ⊗ₘ (ν ≫ u.inv)) := by
            rw [CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
        _ = ((u.hom ≫ DaggerCategory.dagger ν) ⊗ₘ 𝟙 A) ≫ ((𝟙 B ⊗ₘ 𝟙 B) ⊗ₘ u.hom) ≫
              (α_ B B B).hom ≫ (u.inv ⊗ₘ (ν ≫ u.inv)) := by
            rw [← CategoryTheory.MonoidalCategory.associator_naturality_assoc]
        _ = ((u.hom ≫ DaggerCategory.dagger ν) ⊗ₘ u.hom) ≫ (α_ B B B).hom ≫
              (u.inv ⊗ₘ (ν ≫ u.inv)) := by
            rw [CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc,
              CategoryTheory.MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
        _ = (u.hom ⊗ₘ u.hom) ≫ (DaggerCategory.dagger ν ▷ B) ≫ (α_ B B B).hom ≫ (B ◁ ν) ≫
              (u.inv ⊗ₘ u.inv) := by
            simp only [← CategoryTheory.MonoidalCategory.id_tensorHom,
              ← CategoryTheory.MonoidalCategory.tensorHom_id,
              CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc,
              CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom,
              Category.comp_id, Category.id_comp]
    rw [hL, hR]

lemma isCopying_of_unitaryIso {C : SymMonDaggerCat.{v, u}}
    {A B Y : C.Obj} (u : A ≅ B) (hu : DaggerCategory.dagger u.hom = u.inv)
    {ν : B ⊗ B ⟶ B} {S : B ⟶ B ⊗ Y} (hS : IsCopying ν S) :
    IsCopying ((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv) (u.hom ≫ S ≫ (u.inv ▷ Y)) := by
  have hu' : DaggerCategory.dagger u.inv = u.hom := by
    rw [← hu, DaggerCategory.dagger_dagger]
  have hdag : DaggerCategory.dagger ((u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv) =
      u.hom ≫ DaggerCategory.dagger ν ≫ (u.inv ⊗ₘ u.inv) := by
    simp only [DaggerCategory.dagger_comp, SymmetricMonoidalDaggerCategory.dagger_tensorHom,
      hu, hu', Category.assoc]
  dsimp [IsCopying] at hS ⊢
  rw [hdag]
  simp only [CategoryTheory.MonoidalCategory.comp_whiskerRight,
    CategoryTheory.MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← CategoryTheory.MonoidalCategory.comp_whiskerRight_assoc u.inv u.hom Y, Iso.inv_hom_id,
    CategoryTheory.MonoidalCategory.id_whiskerRight, Category.id_comp]
  rw [← CategoryTheory.MonoidalCategory.tensorHom_id (u.inv ⊗ₘ u.inv) Y,
    CategoryTheory.MonoidalCategory.associator_naturality,
    CategoryTheory.MonoidalCategory.tensorHom_id]
  rw [← Category.assoc (DaggerCategory.dagger ν ▷ Y),
    ← Category.assoc S, hS, Category.assoc]
  congr 2
  rw [← CategoryTheory.MonoidalCategory.id_tensorHom A u.hom,
    ← CategoryTheory.MonoidalCategory.id_tensorHom A S,
    ← CategoryTheory.MonoidalCategory.id_tensorHom A (u.inv ▷ Y)]
  rw [CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id]
  rw [← CategoryTheory.MonoidalCategory.id_tensorHom B S,
    CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]

/-- Pushing `(A, μ)` forward along a symmetric monoidal dagger equivalence preserves
`HasJointlyEpiFrobenius`. -/
lemma hasJointlyEpiFrobenius_forward {C D : SymMonDaggerCat.{v, u}}
    (e : SymMonDaggerEquiv C D) :
    HasJointlyEpiFrobenius C → HasJointlyEpiFrobenius D := by
  rintro ⟨A, μ, hFrob, hEpi⟩
  let _ : e.equiv.functor.Braided := e.functorBraided
  let F := e.equiv.functor
  let μ' : F.obj A ⊗ F.obj A ⟶ F.obj A := CategoryTheory.Functor.LaxMonoidal.μ F A A ≫ F.map μ
  have hΔ' : DaggerCategory.dagger μ' =
      F.map (DaggerCategory.dagger μ) ≫ CategoryTheory.Functor.OplaxMonoidal.δ F A A := by
    dsimp [μ']
    rw [DaggerCategory.dagger_comp, ← e.functor_dagger, e.dagger_μ]
  have hLbridge : (F.obj A ◁ CategoryTheory.Functor.OplaxMonoidal.δ F A A) ≫
      (α_ (F.obj A) (F.obj A) (F.obj A)).inv ≫
      (CategoryTheory.Functor.LaxMonoidal.μ F A A ▷ F.obj A) =
      CategoryTheory.Functor.LaxMonoidal.μ F A (A ⊗ A) ≫
        F.map (α_ A A A).inv ≫ CategoryTheory.Functor.OplaxMonoidal.δ F (A ⊗ A) A := by
    have hli := CategoryTheory.Functor.LaxMonoidal.associativity_inv F A A A
    calc
      (F.obj A ◁ CategoryTheory.Functor.OplaxMonoidal.δ F A A) ≫
          (α_ (F.obj A) (F.obj A) (F.obj A)).inv ≫
          (CategoryTheory.Functor.LaxMonoidal.μ F A A ▷ F.obj A)
        = (F.obj A ◁ CategoryTheory.Functor.OplaxMonoidal.δ F A A) ≫
            ((α_ (F.obj A) (F.obj A) (F.obj A)).inv ≫
              (CategoryTheory.Functor.LaxMonoidal.μ F A A ▷ F.obj A) ≫
              CategoryTheory.Functor.LaxMonoidal.μ F (A ⊗ A) A) ≫
            CategoryTheory.Functor.OplaxMonoidal.δ F (A ⊗ A) A := by
          simp [Category.assoc]
      _ = (F.obj A ◁ CategoryTheory.Functor.OplaxMonoidal.δ F A A) ≫
            ((F.obj A ◁ CategoryTheory.Functor.LaxMonoidal.μ F A A) ≫
              CategoryTheory.Functor.LaxMonoidal.μ F A (A ⊗ A) ≫ F.map (α_ A A A).inv) ≫
            CategoryTheory.Functor.OplaxMonoidal.δ F (A ⊗ A) A := by
          rw [hli]
      _ = CategoryTheory.Functor.LaxMonoidal.μ F A (A ⊗ A) ≫
            F.map (α_ A A A).inv ≫ CategoryTheory.Functor.OplaxMonoidal.δ F (A ⊗ A) A := by
          simp only [Category.assoc,
            ← CategoryTheory.MonoidalCategory.whiskerLeft_comp_assoc,
            CategoryTheory.Functor.Monoidal.δ_μ,
            CategoryTheory.MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hRbridge : (CategoryTheory.Functor.OplaxMonoidal.δ F A A ▷ F.obj A) ≫
      (α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫
      (F.obj A ◁ CategoryTheory.Functor.LaxMonoidal.μ F A A) =
      CategoryTheory.Functor.LaxMonoidal.μ F (A ⊗ A) A ≫
        F.map (α_ A A A).hom ≫ CategoryTheory.Functor.OplaxMonoidal.δ F A (A ⊗ A) := by
    have hla := CategoryTheory.Functor.LaxMonoidal.associativity F A A A
    calc
      (CategoryTheory.Functor.OplaxMonoidal.δ F A A ▷ F.obj A) ≫
          (α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫
          (F.obj A ◁ CategoryTheory.Functor.LaxMonoidal.μ F A A)
        = (CategoryTheory.Functor.OplaxMonoidal.δ F A A ▷ F.obj A) ≫
            ((α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫
              (F.obj A ◁ CategoryTheory.Functor.LaxMonoidal.μ F A A) ≫
              CategoryTheory.Functor.LaxMonoidal.μ F A (A ⊗ A)) ≫
            CategoryTheory.Functor.OplaxMonoidal.δ F A (A ⊗ A) := by
          simp [Category.assoc]
      _ = (CategoryTheory.Functor.OplaxMonoidal.δ F A A ▷ F.obj A) ≫
            ((CategoryTheory.Functor.LaxMonoidal.μ F A A ▷ F.obj A) ≫
              CategoryTheory.Functor.LaxMonoidal.μ F (A ⊗ A) A ≫ F.map (α_ A A A).hom) ≫
            CategoryTheory.Functor.OplaxMonoidal.δ F A (A ⊗ A) := by
          rw [← hla]
      _ = CategoryTheory.Functor.LaxMonoidal.μ F (A ⊗ A) A ≫
            F.map (α_ A A A).hom ≫ CategoryTheory.Functor.OplaxMonoidal.δ F A (A ⊗ A) := by
          simp only [Category.assoc,
            ← CategoryTheory.MonoidalCategory.comp_whiskerRight_assoc,
            CategoryTheory.Functor.Monoidal.δ_μ,
            CategoryTheory.MonoidalCategory.id_whiskerRight, Category.id_comp]
  refine ⟨F.obj A, μ', ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hFrob.nonzero with ⟨f, g, hfg⟩
      exact ⟨F.map f, F.map g, fun h => hfg (F.map_injective h)⟩
    · dsimp [μ']
      simp only [CategoryTheory.MonoidalCategory.comp_whiskerRight,
        CategoryTheory.MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [CategoryTheory.Functor.LaxMonoidal.μ_natural_left_assoc,
        CategoryTheory.Functor.LaxMonoidal.μ_natural_right_assoc,
        ← F.map_comp, ← F.map_comp, hFrob.assoc, F.map_comp, F.map_comp]
      rw [CategoryTheory.Functor.LaxMonoidal.associativity_assoc]
    · dsimp [μ']
      rw [← Category.assoc, ← CategoryTheory.Functor.LaxBraided.braided, Category.assoc,
        ← F.map_comp, hFrob.comm]
    · rw [hΔ']
      dsimp [μ']
      rw [Category.assoc, CategoryTheory.Functor.Monoidal.δ_μ_assoc, ← F.map_comp, hFrob.special,
        F.map_id]
    · rw [hΔ']
      dsimp [μ']
      simp only [CategoryTheory.MonoidalCategory.whiskerLeft_comp,
        CategoryTheory.MonoidalCategory.comp_whiskerRight, Category.assoc]
      rw [← F.map_comp_assoc, hFrob.frobL, F.map_comp, F.map_comp, Category.assoc]
      rw [← Category.assoc (F.obj A ◁ CategoryTheory.Functor.OplaxMonoidal.δ F A A),
        ← Category.assoc _ (CategoryTheory.Functor.LaxMonoidal.μ F A A ▷ F.obj A),
        Category.assoc (F.obj A ◁ CategoryTheory.Functor.OplaxMonoidal.δ F A A), hLbridge]
      simp only [Category.assoc, CategoryTheory.Functor.LaxMonoidal.μ_natural_right_assoc,
        CategoryTheory.Functor.OplaxMonoidal.δ_natural_left]
    · rw [hΔ']
      dsimp [μ']
      simp only [CategoryTheory.MonoidalCategory.whiskerLeft_comp,
        CategoryTheory.MonoidalCategory.comp_whiskerRight, Category.assoc]
      rw [← F.map_comp_assoc, hFrob.frobR, F.map_comp, F.map_comp, Category.assoc]
      rw [← Category.assoc (CategoryTheory.Functor.OplaxMonoidal.δ F A A ▷ F.obj A),
        ← Category.assoc _ (F.obj A ◁ CategoryTheory.Functor.LaxMonoidal.μ F A A),
        Category.assoc (CategoryTheory.Functor.OplaxMonoidal.δ F A A ▷ F.obj A), hRbridge]
      simp only [Category.assoc, CategoryTheory.Functor.LaxMonoidal.μ_natural_left_assoc,
        CategoryTheory.Functor.OplaxMonoidal.δ_natural_right]
  · intro Y Z f g hfg
    let Y' := e.equiv.inverse.obj Y
    let Z' := e.equiv.inverse.obj Z
    let eY : F.obj Y' ≅ Y := e.equiv.counitIso.app Y
    let eZ : F.obj Z' ≅ Z := e.equiv.counitIso.app Z
    let f' : A ⊗ Y' ⟶ Z' := F.preimage (CategoryTheory.Functor.OplaxMonoidal.δ F A Y' ≫
      (F.obj A ◁ eY.hom) ≫ f ≫ eZ.inv)
    let g' : A ⊗ Y' ⟶ Z' := F.preimage (CategoryTheory.Functor.OplaxMonoidal.δ F A Y' ≫
      (F.obj A ◁ eY.hom) ≫ g ≫ eZ.inv)
    have hEq' : f' = g' := by
      apply hEpi Y' Z' f' g'
      intro T hT
      have hT' : IsCopying μ' ((F.map T ≫ CategoryTheory.Functor.OplaxMonoidal.δ F A Y') ≫
          (F.obj A ◁ eY.hom)) := by
        apply isCopying_comp_whiskerLeft
        dsimp [IsCopying] at hT ⊢
        rw [hΔ']
        simp only [CategoryTheory.MonoidalCategory.comp_whiskerRight,
          CategoryTheory.MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [CategoryTheory.Functor.OplaxMonoidal.δ_natural_left_assoc,
          CategoryTheory.Functor.OplaxMonoidal.oplax_associativity,
          ← F.map_comp_assoc, ← F.map_comp_assoc]
        have hTassoc : (T ≫ (DaggerCategory.dagger μ ▷ Y')) ≫ (α_ A A Y').hom =
            DaggerCategory.dagger μ ≫ (A ◁ T) := by simpa [Category.assoc] using hT
        rw [hTassoc, F.map_comp_assoc, CategoryTheory.Functor.OplaxMonoidal.δ_natural_right_assoc]
      have hApp := hfg _ hT'
      apply F.map_injective
      rw [F.map_comp, F.map_comp]
      dsimp [f', g']
      rw [F.map_preimage, F.map_preimage]
      simpa [Category.assoc] using congrArg (fun k => k ≫ eZ.inv) hApp
    have hFfg : F.map f' = F.map g' := congrArg F.map hEq'
    dsimp [f', g'] at hFfg
    rw [F.map_preimage, F.map_preimage] at hFfg
    have h1 := congrArg (fun k => (F.obj A ◁ eY.inv) ≫
      CategoryTheory.Functor.LaxMonoidal.μ F A Y' ≫ k ≫ eZ.hom) hFfg
    simpa [Category.assoc, ← CategoryTheory.MonoidalCategory.whiskerLeft_comp_assoc] using h1

/-- Reflecting `HasJointlyEpiFrobenius` backward along a symmetric monoidal dagger equivalence. -/
lemma hasJointlyEpiFrobenius_backward {C D : SymMonDaggerCat.{v, u}}
    (e : SymMonDaggerEquiv C D) :
    HasJointlyEpiFrobenius D → HasJointlyEpiFrobenius C := by
  rintro ⟨B, ν, hFrobB, hEpiB⟩
  let _ : e.equiv.functor.Braided := e.functorBraided
  let F := e.equiv.functor
  let A := e.equiv.inverse.obj B
  let u : F.obj A ≅ B := e.equiv.counitIso.app B
  have hu : DaggerCategory.dagger u.hom = u.inv := e.dagger_counitIso B
  let ν' : F.obj A ⊗ F.obj A ⟶ F.obj A := (u.hom ⊗ₘ u.hom) ≫ ν ≫ u.inv
  have hFrobFA : IsSpecialCommDaggerFrob (F.obj A) ν' :=
    isSpecialCommDaggerFrob_of_unitaryIso u hu hFrobB
  let μ : A ⊗ A ⟶ A := F.preimage (CategoryTheory.Functor.OplaxMonoidal.δ F A A ≫ ν')
  have hFμ : F.map μ = CategoryTheory.Functor.OplaxMonoidal.δ F A A ≫ ν' := F.map_preimage _
  have hμ' : CategoryTheory.Functor.LaxMonoidal.μ F A A ≫ F.map μ = ν' := by
    rw [hFμ, CategoryTheory.Functor.Monoidal.μ_δ_assoc]
  have hFΔ : F.map (DaggerCategory.dagger μ) =
      DaggerCategory.dagger ν' ≫ CategoryTheory.Functor.LaxMonoidal.μ F A A := by
    rw [e.functor_dagger, hFμ, DaggerCategory.dagger_comp]
    congr 1
    rw [← e.dagger_μ, DaggerCategory.dagger_dagger]
  have hLbridge : (F.obj A ◁ CategoryTheory.Functor.OplaxMonoidal.δ F A A) ≫
      (α_ (F.obj A) (F.obj A) (F.obj A)).inv ≫
      (CategoryTheory.Functor.LaxMonoidal.μ F A A ▷ F.obj A) =
      CategoryTheory.Functor.LaxMonoidal.μ F A (A ⊗ A) ≫
        F.map (α_ A A A).inv ≫ CategoryTheory.Functor.OplaxMonoidal.δ F (A ⊗ A) A := by
    have hli := CategoryTheory.Functor.LaxMonoidal.associativity_inv F A A A
    calc
      (F.obj A ◁ CategoryTheory.Functor.OplaxMonoidal.δ F A A) ≫
          (α_ (F.obj A) (F.obj A) (F.obj A)).inv ≫
          (CategoryTheory.Functor.LaxMonoidal.μ F A A ▷ F.obj A)
        = (F.obj A ◁ CategoryTheory.Functor.OplaxMonoidal.δ F A A) ≫
            ((α_ (F.obj A) (F.obj A) (F.obj A)).inv ≫
              (CategoryTheory.Functor.LaxMonoidal.μ F A A ▷ F.obj A) ≫
              CategoryTheory.Functor.LaxMonoidal.μ F (A ⊗ A) A) ≫
            CategoryTheory.Functor.OplaxMonoidal.δ F (A ⊗ A) A := by
          simp [Category.assoc]
      _ = (F.obj A ◁ CategoryTheory.Functor.OplaxMonoidal.δ F A A) ≫
            ((F.obj A ◁ CategoryTheory.Functor.LaxMonoidal.μ F A A) ≫
              CategoryTheory.Functor.LaxMonoidal.μ F A (A ⊗ A) ≫ F.map (α_ A A A).inv) ≫
            CategoryTheory.Functor.OplaxMonoidal.δ F (A ⊗ A) A := by
          rw [hli]
      _ = CategoryTheory.Functor.LaxMonoidal.μ F A (A ⊗ A) ≫
            F.map (α_ A A A).inv ≫ CategoryTheory.Functor.OplaxMonoidal.δ F (A ⊗ A) A := by
          simp only [Category.assoc,
            ← CategoryTheory.MonoidalCategory.whiskerLeft_comp_assoc,
            CategoryTheory.Functor.Monoidal.δ_μ,
            CategoryTheory.MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hRbridge : (CategoryTheory.Functor.OplaxMonoidal.δ F A A ▷ F.obj A) ≫
      (α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫
      (F.obj A ◁ CategoryTheory.Functor.LaxMonoidal.μ F A A) =
      CategoryTheory.Functor.LaxMonoidal.μ F (A ⊗ A) A ≫
        F.map (α_ A A A).hom ≫ CategoryTheory.Functor.OplaxMonoidal.δ F A (A ⊗ A) := by
    have hla := CategoryTheory.Functor.LaxMonoidal.associativity F A A A
    calc
      (CategoryTheory.Functor.OplaxMonoidal.δ F A A ▷ F.obj A) ≫
          (α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫
          (F.obj A ◁ CategoryTheory.Functor.LaxMonoidal.μ F A A)
        = (CategoryTheory.Functor.OplaxMonoidal.δ F A A ▷ F.obj A) ≫
            ((α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫
              (F.obj A ◁ CategoryTheory.Functor.LaxMonoidal.μ F A A) ≫
              CategoryTheory.Functor.LaxMonoidal.μ F A (A ⊗ A)) ≫
            CategoryTheory.Functor.OplaxMonoidal.δ F A (A ⊗ A) := by
          simp [Category.assoc]
      _ = (CategoryTheory.Functor.OplaxMonoidal.δ F A A ▷ F.obj A) ≫
            ((CategoryTheory.Functor.LaxMonoidal.μ F A A ▷ F.obj A) ≫
              CategoryTheory.Functor.LaxMonoidal.μ F (A ⊗ A) A ≫ F.map (α_ A A A).hom) ≫
            CategoryTheory.Functor.OplaxMonoidal.δ F A (A ⊗ A) := by
          rw [← hla]
      _ = CategoryTheory.Functor.LaxMonoidal.μ F (A ⊗ A) A ≫
            F.map (α_ A A A).hom ≫ CategoryTheory.Functor.OplaxMonoidal.δ F A (A ⊗ A) := by
          simp only [Category.assoc,
            ← CategoryTheory.MonoidalCategory.comp_whiskerRight_assoc,
            CategoryTheory.Functor.Monoidal.δ_μ,
            CategoryTheory.MonoidalCategory.id_whiskerRight, Category.id_comp]
  refine ⟨A, μ, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hFrobFA.nonzero with ⟨f, g, hfg⟩
      refine ⟨F.preimage f, F.preimage g, fun h => hfg ?_⟩
      simpa using congrArg F.map h
    · apply F.map_injective
      apply (CategoryTheory.cancel_epi (CategoryTheory.Functor.LaxMonoidal.μ F (A ⊗ A) A)).mp
      apply (CategoryTheory.cancel_epi (CategoryTheory.Functor.LaxMonoidal.μ F A A ▷ F.obj A)).mp
      have h1 : (CategoryTheory.Functor.LaxMonoidal.μ F A A ▷ F.obj A) ≫
          CategoryTheory.Functor.LaxMonoidal.μ F (A ⊗ A) A ≫ F.map ((μ ▷ A) ≫ μ) =
          (ν' ▷ F.obj A) ≫ ν' := by
        rw [F.map_comp, ← CategoryTheory.Functor.LaxMonoidal.μ_natural_left_assoc,
          ← CategoryTheory.MonoidalCategory.comp_whiskerRight_assoc, hμ']
      have h2 : (CategoryTheory.Functor.LaxMonoidal.μ F A A ▷ F.obj A) ≫
          CategoryTheory.Functor.LaxMonoidal.μ F (A ⊗ A) A ≫
            F.map ((α_ A A A).hom ≫ (A ◁ μ) ≫ μ) =
          (α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫ (F.obj A ◁ ν') ≫ ν' := by
        rw [F.map_comp, F.map_comp, CategoryTheory.Functor.LaxMonoidal.associativity_assoc,
          ← CategoryTheory.Functor.LaxMonoidal.μ_natural_right_assoc,
          ← CategoryTheory.MonoidalCategory.whiskerLeft_comp_assoc, hμ']
      rw [h1, h2, hFrobFA.assoc]
    · apply F.map_injective
      apply (CategoryTheory.cancel_epi (CategoryTheory.Functor.LaxMonoidal.μ F A A)).mp
      rw [F.map_comp, CategoryTheory.Functor.LaxBraided.braided_assoc, hμ', hFrobFA.comm]
    · apply F.map_injective
      rw [F.map_comp, hFΔ, hFμ, Category.assoc, CategoryTheory.Functor.Monoidal.μ_δ_assoc,
        hFrobFA.special, F.map_id]
    · apply F.map_injective
      apply (CategoryTheory.cancel_epi (CategoryTheory.Functor.LaxMonoidal.μ F A A)).mp
      apply (CategoryTheory.cancel_mono (CategoryTheory.Functor.OplaxMonoidal.δ F A A)).mp
      have h1 : CategoryTheory.Functor.LaxMonoidal.μ F A A ≫
          F.map (μ ≫ DaggerCategory.dagger μ) ≫ CategoryTheory.Functor.OplaxMonoidal.δ F A A =
          ν' ≫ DaggerCategory.dagger ν' := by
        rw [F.map_comp, Category.assoc, ← Category.assoc (CategoryTheory.Functor.LaxMonoidal.μ F A A),
          hμ', Category.assoc, hFΔ]
        simp only [ν', Category.assoc, CategoryTheory.Functor.Monoidal.μ_δ, Category.comp_id]
      have h2 : CategoryTheory.Functor.LaxMonoidal.μ F A A ≫
          F.map ((A ◁ DaggerCategory.dagger μ) ≫ (α_ A A A).inv ≫ (μ ▷ A)) ≫
            CategoryTheory.Functor.OplaxMonoidal.δ F A A =
          (F.obj A ◁ DaggerCategory.dagger ν') ≫ (α_ (F.obj A) (F.obj A) (F.obj A)).inv ≫
            (ν' ▷ F.obj A) := by
        rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc,
          ← CategoryTheory.Functor.LaxMonoidal.μ_natural_right_assoc,
          ← CategoryTheory.Functor.OplaxMonoidal.δ_natural_left, ← Category.assoc _ (F.map (α_ A A A).inv),
          ← Category.assoc _ (CategoryTheory.Functor.OplaxMonoidal.δ F (A ⊗ A) A),
          Category.assoc (CategoryTheory.Functor.LaxMonoidal.μ F A (A ⊗ A)),
          ← hLbridge, hFΔ, Category.assoc]
        rw [← CategoryTheory.MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
          CategoryTheory.Functor.Monoidal.μ_δ, Category.comp_id,
          Category.assoc, ← CategoryTheory.MonoidalCategory.comp_whiskerRight, hμ']
      simp only [Category.assoc]
      rw [h1, h2, hFrobFA.frobL]
    · apply F.map_injective
      apply (CategoryTheory.cancel_epi (CategoryTheory.Functor.LaxMonoidal.μ F A A)).mp
      apply (CategoryTheory.cancel_mono (CategoryTheory.Functor.OplaxMonoidal.δ F A A)).mp
      have h1 : CategoryTheory.Functor.LaxMonoidal.μ F A A ≫
          F.map (μ ≫ DaggerCategory.dagger μ) ≫ CategoryTheory.Functor.OplaxMonoidal.δ F A A =
          ν' ≫ DaggerCategory.dagger ν' := by
        rw [F.map_comp, Category.assoc, ← Category.assoc (CategoryTheory.Functor.LaxMonoidal.μ F A A),
          hμ', Category.assoc, hFΔ]
        simp only [ν', Category.assoc, CategoryTheory.Functor.Monoidal.μ_δ, Category.comp_id]
      have h2 : CategoryTheory.Functor.LaxMonoidal.μ F A A ≫
          F.map ((DaggerCategory.dagger μ ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ μ)) ≫
            CategoryTheory.Functor.OplaxMonoidal.δ F A A =
          (DaggerCategory.dagger ν' ▷ F.obj A) ≫ (α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫
            (F.obj A ◁ ν') := by
        rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc,
          ← CategoryTheory.Functor.LaxMonoidal.μ_natural_left_assoc,
          ← CategoryTheory.Functor.OplaxMonoidal.δ_natural_right,
          ← Category.assoc _ (F.map (α_ A A A).hom),
          ← Category.assoc _ (CategoryTheory.Functor.OplaxMonoidal.δ F A (A ⊗ A)),
          Category.assoc (CategoryTheory.Functor.LaxMonoidal.μ F (A ⊗ A) A),
          ← hRbridge, hFΔ, Category.assoc]
        rw [← CategoryTheory.MonoidalCategory.comp_whiskerRight_assoc, Category.assoc,
          CategoryTheory.Functor.Monoidal.μ_δ, Category.comp_id,
          Category.assoc, ← CategoryTheory.MonoidalCategory.whiskerLeft_comp, hμ']
      simp only [Category.assoc]
      rw [h1, h2, hFrobFA.frobR]
  · intro Y Z f g hfg
    apply F.map_injective
    apply (CategoryTheory.cancel_epi (CategoryTheory.Functor.LaxMonoidal.μ F A Y)).mp
    apply (CategoryTheory.cancel_epi (u.inv ▷ F.obj Y)).mp
    apply hEpiB (F.obj Y) (F.obj Z)
      ((u.inv ▷ F.obj Y) ≫ CategoryTheory.Functor.LaxMonoidal.μ F A Y ≫ F.map f)
      ((u.inv ▷ F.obj Y) ≫ CategoryTheory.Functor.LaxMonoidal.μ F A Y ≫ F.map g)
    intro S hS
    let S' : F.obj A ⟶ F.obj A ⊗ F.obj Y := u.hom ≫ S ≫ (u.inv ▷ F.obj Y)
    have hS' : IsCopying ν' S' := isCopying_of_unitaryIso u hu hS
    let T : A ⟶ A ⊗ Y := F.preimage (S' ≫ CategoryTheory.Functor.LaxMonoidal.μ F A Y)
    have hFT : F.map T = S' ≫ CategoryTheory.Functor.LaxMonoidal.μ F A Y := F.map_preimage _
    have hT : IsCopying μ T := by
      dsimp [IsCopying]
      apply F.map_injective
      apply (CategoryTheory.cancel_mono (CategoryTheory.Functor.OplaxMonoidal.δ F A (A ⊗ Y) ≫
        (F.obj A ◁ CategoryTheory.Functor.OplaxMonoidal.δ F A Y))).mp
      have hLHS : F.map (T ≫ (DaggerCategory.dagger μ ▷ Y) ≫ (α_ A A Y).hom) ≫
          CategoryTheory.Functor.OplaxMonoidal.δ F A (A ⊗ Y) ≫
          (F.obj A ◁ CategoryTheory.Functor.OplaxMonoidal.δ F A Y) =
          S' ≫ (DaggerCategory.dagger ν' ▷ F.obj Y) ≫ (α_ (F.obj A) (F.obj A) (F.obj Y)).hom := by
        rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc,
          ← CategoryTheory.Functor.OplaxMonoidal.oplax_associativity,
          ← CategoryTheory.Functor.OplaxMonoidal.δ_natural_left_assoc,
          hFT, Category.assoc, CategoryTheory.Functor.Monoidal.μ_δ_assoc, hFΔ]
        rw [← CategoryTheory.MonoidalCategory.comp_whiskerRight_assoc]
        simp only [S', Category.assoc, CategoryTheory.Functor.Monoidal.μ_δ, Category.comp_id]
      have hRHS : F.map (DaggerCategory.dagger μ ≫ (A ◁ T)) ≫
          CategoryTheory.Functor.OplaxMonoidal.δ F A (A ⊗ Y) ≫
          (F.obj A ◁ CategoryTheory.Functor.OplaxMonoidal.δ F A Y) =
          DaggerCategory.dagger ν' ≫ (F.obj A ◁ S') := by
        rw [F.map_comp, Category.assoc,
          ← CategoryTheory.Functor.OplaxMonoidal.δ_natural_right_assoc,
          hFΔ, Category.assoc, CategoryTheory.Functor.Monoidal.μ_δ_assoc, hFT]
        rw [← CategoryTheory.MonoidalCategory.whiskerLeft_comp, Category.assoc,
          CategoryTheory.Functor.Monoidal.μ_δ, Category.comp_id]
      rw [hLHS, hRHS]
      exact hS'
    have hApp := congrArg F.map (hfg T hT)
    rw [F.map_comp, F.map_comp, hFT] at hApp
    dsimp [S'] at hApp
    have h2 := congrArg (fun k => u.inv ≫ k) hApp
    simpa [Category.assoc] using h2

lemma hasJointlyEpiFrobenius_iff {C D : SymMonDaggerCat.{v, u}}
    (e : SymMonDaggerEquiv C D) :
    HasJointlyEpiFrobenius C ↔ HasJointlyEpiFrobenius D :=
  ⟨hasJointlyEpiFrobenius_forward e, hasJointlyEpiFrobenius_backward e⟩

/-! ### Section 2: Hilbert space tensor product helpers -/

lemma unitaryRepHom_ext {G : Type u} [Group G] [TopologicalSpace G]
    {X Y : UnitaryRep G} {f g : X ⟶ Y} (h : f.toCLM = g.toCLM) : f = g := by
  rcases f with ⟨t₁, _⟩
  rcases g with ⟨t₂, _⟩
  cases h
  rfl

lemma htmul_inner {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (x₁ x₂ : E) (y₁ y₂ : F) :
    inner ℂ (htmul x₁ y₁) (htmul x₂ y₂) = inner ℂ x₁ x₂ * inner ℂ y₁ y₂ := by
  dsimp [htmul]
  rw [UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]

lemma htmul_norm {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (x : E) (y : F) :
    ‖htmul x y‖ = ‖x‖ * ‖y‖ := by
  dsimp [htmul]
  rw [UniformSpace.Completion.norm_coe, TensorProduct.norm_tmul]

lemma htmul_zero_left {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (y : F) :
    htmul (0 : E) y = 0 := by
  dsimp [htmul]
  rw [TensorProduct.zero_tmul, UniformSpace.Completion.coe_zero]

lemma htmul_zero_right {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x : E) :
    htmul x (0 : F) = 0 := by
  dsimp [htmul]
  rw [TensorProduct.tmul_zero, UniformSpace.Completion.coe_zero]

lemma htmul_add_left {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x₁ x₂ : E) (y : F) :
    htmul (x₁ + x₂) y = htmul x₁ y + htmul x₂ y := by
  dsimp [htmul]
  rw [TensorProduct.add_tmul, UniformSpace.Completion.coe_add]

lemma htmul_add_right {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x : E) (y₁ y₂ : F) :
    htmul x (y₁ + y₂) = htmul x y₁ + htmul x y₂ := by
  dsimp [htmul]
  rw [TensorProduct.tmul_add, UniformSpace.Completion.coe_add]

lemma htmul_smul_left {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (c : ℂ) (x : E) (y : F) :
    htmul (c • x) y = c • htmul x y := by
  dsimp [htmul]
  rw [← TensorProduct.smul_tmul', UniformSpace.Completion.coe_smul]

lemma htmul_smul_right {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (c : ℂ) (x : E) (y : F) :
    htmul x (c • y) = c • htmul x y := by
  dsimp [htmul]
  rw [TensorProduct.tmul_smul, UniformSpace.Completion.coe_smul]

lemma hilbertTensorMap_htmul {E E' F F' : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (f : E →L[ℂ] E') (g : F →L[ℂ] F') (x : E) (y : F) :
    hilbertTensorMap f g (htmul x y) = htmul (f x) (g y) :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) (x ⊗ₜ[ℂ] y)

lemma hilbertTensorCongr_htmul {E E' F F' : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (f : E ≃ₗᵢ[ℂ] E') (g : F ≃ₗᵢ[ℂ] F') (x : E) (y : F) :
    hilbertTensorCongr f g (htmul x y) = htmul (f x) (g y) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ (x ⊗ₜ[ℂ] y)

lemma hilbertTensorBraiding_htmul {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (x : E) (y : F) :
    hilbertTensorBraiding E F (htmul x y) = htmul y x :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ (x ⊗ₜ[ℂ] y)

lemma hilbertTensorAssoc_htmul {E F H : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : E) (y : F) (z : H) :
    hilbertTensorAssoc E F H (htmul (htmul x y) z) = htmul x (htmul y z) := by
  dsimp [htmul, hilbertTensorAssoc]
  exact LinearEquiv.extendOfIsometry_eq _ _ _ _ _
    (fun w => by
      change ‖(UniformSpace.Completion.toComplₗᵢ.comp
        (TensorProduct.mapIsometry LinearIsometry.id UniformSpace.Completion.toComplₗᵢ))
          (TensorProduct.assocIsometry ℂ _ _ _ w)‖ =
        ‖(UniformSpace.Completion.toComplₗᵢ.comp
          (TensorProduct.mapIsometry UniformSpace.Completion.toComplₗᵢ LinearIsometry.id)) w‖
      rw [LinearIsometry.norm_map, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map])
    ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)

lemma hilbertTensorAssoc_symm_htmul {E F H : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : E) (y : F) (z : H) :
    (hilbertTensorAssoc E F H).symm (htmul x (htmul y z)) = htmul (htmul x y) z := by
  apply (hilbertTensorAssoc E F H).injective
  rw [LinearIsometryEquiv.apply_symm_apply, hilbertTensorAssoc_htmul]

/-- Pure tensor viewed inside the underlying Hilbert space `(X ⊗ Y).H` of a tensor product of
unitary representations. -/
noncomputable def rtmul {G : Type u} [Group G] [TopologicalSpace G]
    {X Y : UnitaryRep G} (x : X.H) (y : Y.H) : (X ⊗ Y).H :=
  htmul x y

lemma rtmul_eq_htmul {G : Type u} [Group G] [TopologicalSpace G]
    {X Y : UnitaryRep G} (x : X.H) (y : Y.H) :
    (rtmul x y : HilbertTensor X.H Y.H) = htmul x y := rfl

lemma toCLM_id_apply {G : Type u} [Group G] [TopologicalSpace G] (X : UnitaryRep G) (v : X.H) :
    UnitaryRepHom.toCLM (𝟙 X) v = v := rfl

lemma toCLM_comp_apply {G : Type u} [Group G] [TopologicalSpace G] {X Y Z : UnitaryRep G}
    (f : X ⟶ Y) (g : Y ⟶ Z) (v : X.H) :
    UnitaryRepHom.toCLM (f ≫ g) v = g.toCLM (f.toCLM v) := rfl

lemma toCLM_dagger_apply {G : Type u} [Group G] [TopologicalSpace G] {X Y : UnitaryRep G}
    (f : X ⟶ Y) (v : Y.H) :
    UnitaryRepHom.toCLM (DaggerCategory.dagger f) v = f.toCLM.adjoint v := rfl

lemma toCLM_tensorHom_rtmul {G : Type u} [Group G] [TopologicalSpace G]
    {X₁ Y₁ X₂ Y₂ : UnitaryRep G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (x : X₁.H) (y : X₂.H) :
    UnitaryRepHom.toCLM (f ⊗ₘ g) (rtmul x y) = rtmul (f.toCLM x) (g.toCLM y) :=
  hilbertTensorMap_htmul f.toCLM g.toCLM x y

lemma toCLM_whiskerLeft_rtmul {G : Type u} [Group G] [TopologicalSpace G] (X : UnitaryRep G)
    {Y₁ Y₂ : UnitaryRep G} (f : Y₁ ⟶ Y₂) (x : X.H) (y : Y₁.H) :
    UnitaryRepHom.toCLM (X ◁ f) (rtmul x y) = rtmul x (f.toCLM y) :=
  hilbertTensorMap_htmul (ContinuousLinearMap.id ℂ X.H) f.toCLM x y

lemma toCLM_whiskerRight_rtmul {G : Type u} [Group G] [TopologicalSpace G]
    {X₁ X₂ : UnitaryRep G} (f : X₁ ⟶ X₂) (Y : UnitaryRep G) (x : X₁.H) (y : Y.H) :
    UnitaryRepHom.toCLM (f ▷ Y) (rtmul x y) = rtmul (f.toCLM x) y :=
  hilbertTensorMap_htmul f.toCLM (ContinuousLinearMap.id ℂ Y.H) x y

lemma toCLM_associator_hom_rtmul {G : Type u} [Group G] [TopologicalSpace G]
    (X Y Z : UnitaryRep G) (x : X.H) (y : Y.H) (z : Z.H) :
    UnitaryRepHom.toCLM (α_ X Y Z).hom (rtmul (rtmul x y) z) = rtmul x (rtmul y z) :=
  hilbertTensorAssoc_htmul x y z

lemma toCLM_associator_inv_rtmul {G : Type u} [Group G] [TopologicalSpace G]
    (X Y Z : UnitaryRep G) (x : X.H) (y : Y.H) (z : Z.H) :
    UnitaryRepHom.toCLM (α_ X Y Z).inv (rtmul x (rtmul y z)) = rtmul (rtmul x y) z :=
  hilbertTensorAssoc_symm_htmul x y z

lemma toCLM_braiding_hom_rtmul {G : Type u} [Group G] [TopologicalSpace G]
    (X Y : UnitaryRep G) (x : X.H) (y : Y.H) :
    UnitaryRepHom.toCLM (β_ X Y).hom (rtmul x y) = rtmul y x :=
  hilbertTensorBraiding_htmul x y

lemma rtmul_zero_left {G : Type u} [Group G] [TopologicalSpace G]
    {X Y : UnitaryRep G} (y : Y.H) : rtmul (0 : X.H) y = (0 : (X ⊗ Y).H) :=
  htmul_zero_left y

lemma rtmul_zero_right {G : Type u} [Group G] [TopologicalSpace G]
    {X Y : UnitaryRep G} (x : X.H) : rtmul x (0 : Y.H) = (0 : (X ⊗ Y).H) :=
  htmul_zero_right x

lemma hilbertTensor_ext_clm {E F K : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    {f g : HilbertTensor E F →L[ℂ] K}
    (h : ∀ x y, f (htmul x y) = g (htmul x y)) : f = g := by
  ext z
  refine UniformSpace.Completion.induction_on z (isClosed_eq f.continuous g.continuous) (fun w => ?_)
  refine TensorProduct.induction_on w
    (by simp only [UniformSpace.Completion.coe_zero, map_zero])
    (fun x y => h x y)
    (fun w₁ w₂ h₁ h₂ => by rw [UniformSpace.Completion.coe_add, map_add, map_add, h₁, h₂])

/-- Left slice operator `y ↦ htmul a y` into `HilbertTensor E F`. -/
noncomputable def hilbertTensorLeftSlice {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (a : E) : F →L[ℂ] HilbertTensor E F :=
  LinearMap.mkContinuous
    { toFun := fun y => htmul a y
      map_add' := fun y₁ y₂ => htmul_add_right a y₁ y₂
      map_smul' := fun c y => htmul_smul_right c a y }
    ‖a‖ (fun y => by change ‖htmul a y‖ ≤ ‖a‖ * ‖y‖; rw [htmul_norm])

/-- Right slice operator `x ↦ htmul x b` into `HilbertTensor E F`. -/
noncomputable def hilbertTensorRightSlice {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (b : F) : E →L[ℂ] HilbertTensor E F :=
  LinearMap.mkContinuous
    { toFun := fun x => htmul x b
      map_add' := fun x₁ x₂ => htmul_add_left x₁ x₂ b
      map_smul' := fun c x => htmul_smul_left c x b }
    ‖b‖ (fun x => by change ‖htmul x b‖ ≤ ‖b‖ * ‖x‖; rw [htmul_norm, mul_comm])

lemma hilbertTensorLeftSlice_apply {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (a : E) (y : F) :
    hilbertTensorLeftSlice a y = htmul a y := rfl

lemma hilbertTensorRightSlice_apply {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (b : F) (x : E) :
    hilbertTensorRightSlice b x = htmul x b := rfl

lemma hilbertTensorLeftSlice_adjoint_htmul {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (a u : E) (v : F) :
    (hilbertTensorLeftSlice a).adjoint (htmul u v) = inner ℂ a u • v := by
  refine ext_inner_right ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, hilbertTensorLeftSlice_apply,
    htmul_inner, inner_smul_left, inner_conj_symm]

lemma hilbertTensorRightSlice_adjoint_htmul {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (b : F) (u : E) (v : F) :
    (hilbertTensorRightSlice b).adjoint (htmul u v) = inner ℂ b v • u := by
  refine ext_inner_right ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, hilbertTensorRightSlice_apply,
    htmul_inner, inner_smul_left, inner_conj_symm, mul_comm]

lemma hilbertTensor_eq_zero_of_inner_htmul {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {w : HilbertTensor E F}
    (h : ∀ x y, inner ℂ (htmul x y) w = 0) : w = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℂ)]
  have hall : ∀ z : HilbertTensor E F, inner ℂ z w = 0 := fun z => by
    refine UniformSpace.Completion.induction_on z
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) (fun t => ?_)
    refine TensorProduct.induction_on t
      (by simp only [UniformSpace.Completion.coe_zero, inner_zero_left])
      (fun x y => h x y)
      (fun t₁ t₂ h₁ h₂ => by
        rw [UniformSpace.Completion.coe_add, inner_add_left, h₁, h₂, add_zero])
  exact hall w

lemma hilbertTensor_eq_zero_of_inner_dense_left {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {S : Set E} (hS : (Submodule.span ℂ S)ᗮ = ⊥) {w : HilbertTensor E F}
    (hw : ∀ s ∈ S, ∀ y : F, inner ℂ (htmul s y) w = 0) : w = 0 := by
  apply hilbertTensor_eq_zero_of_inner_htmul
  intro x y
  have hmem : (hilbertTensorRightSlice y).adjoint w ∈ (Submodule.span ℂ S)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (p := fun u _ => inner ℂ u ((hilbertTensorRightSlice y).adjoint w) = 0)
      (fun s hs => ?_) (by simp) (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha => by rw [inner_smul_left, ha, mul_zero]) hu
    rw [ContinuousLinearMap.adjoint_inner_right, hilbertTensorRightSlice_apply]
    exact hw s hs y
  rw [hS, Submodule.mem_bot] at hmem
  rw [← hilbertTensorRightSlice_apply, ← ContinuousLinearMap.adjoint_inner_right, hmem,
    inner_zero_right]

lemma hilbertTensor_ext_clm_dense_left {E F K : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    {S : Set E} (hS : (Submodule.span ℂ S)ᗮ = ⊥)
    {f g : HilbertTensor E F →L[ℂ] K}
    (h : ∀ s ∈ S, ∀ y : F, f (htmul s y) = g (htmul s y)) : f = g := by
  apply hilbertTensor_ext_clm
  intro x y
  have hcl : (Submodule.span ℂ S).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr hS
  have hx : x ∈ (Submodule.span ℂ S).topologicalClosure := by rw [hcl]; trivial
  have hle : Submodule.span ℂ S ≤ LinearMap.ker ((f - g).comp (hilbertTensorRightSlice y)).toLinearMap := by
    rw [Submodule.span_le]
    intro s hs
    change f (htmul s y) - g (htmul s y) = 0
    exact sub_eq_zero.mpr (h s hs y)
  have hle_cl : (Submodule.span ℂ S).topologicalClosure ≤
      LinearMap.ker ((f - g).comp (hilbertTensorRightSlice y)).toLinearMap :=
    (Submodule.span ℂ S).topologicalClosure_minimal hle
      (isClosed_eq ((f - g).comp (hilbertTensorRightSlice y)).continuous continuous_const)
  have hzero := hle_cl hx
  change f (htmul x y) - g (htmul x y) = 0 at hzero
  exact sub_eq_zero.mp hzero

lemma clm_ext_dense {E K : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    {S : Set E} (hS : (Submodule.span ℂ S)ᗮ = ⊥)
    {f g : E →L[ℂ] K} (h : ∀ s ∈ S, f s = g s) : f = g := by
  ext x
  have hcl : (Submodule.span ℂ S).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr hS
  have hx : x ∈ (Submodule.span ℂ S).topologicalClosure := by rw [hcl]; trivial
  have hle : Submodule.span ℂ S ≤ LinearMap.ker (f - g).toLinearMap := by
    rw [Submodule.span_le]
    intro s hs
    change f s - g s = 0
    exact sub_eq_zero.mpr (h s hs)
  have hle_cl : (Submodule.span ℂ S).topologicalClosure ≤ LinearMap.ker (f - g).toLinearMap :=
    (Submodule.span ℂ S).topologicalClosure_minimal hle
      (isClosed_eq (f - g).continuous continuous_const)
  have hzero := hle_cl hx
  change f x - g x = 0 at hzero
  exact sub_eq_zero.mp hzero

lemma hilbertTensor_ext_clm_dense_both {E F K : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    {S : Set E} (hS : (Submodule.span ℂ S)ᗮ = ⊥)
    {T : Set F} (hT : (Submodule.span ℂ T)ᗮ = ⊥)
    {f g : HilbertTensor E F →L[ℂ] K}
    (h : ∀ s ∈ S, ∀ t ∈ T, f (htmul s t) = g (htmul s t)) : f = g := by
  refine hilbertTensor_ext_clm_dense_left hS (fun s hs y => ?_)
  have hslice : f.comp (hilbertTensorLeftSlice s) = g.comp (hilbertTensorLeftSlice s) :=
    clm_ext_dense hT (fun t ht => h s hs t ht)
  exact DFunLike.congr_fun hslice y

lemma hilbertTensor_ext_clm_dense_threefold {E F H K : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    {S : Set E} (hS : (Submodule.span ℂ S)ᗮ = ⊥)
    {T : Set F} (hT : (Submodule.span ℂ T)ᗮ = ⊥)
    {U : Set H} (hU : (Submodule.span ℂ U)ᗮ = ⊥)
    {f g : HilbertTensor (HilbertTensor E F) H →L[ℂ] K}
    (h : ∀ s ∈ S, ∀ t ∈ T, ∀ u ∈ U, f (htmul (htmul s t) u) = g (htmul (htmul s t) u)) :
    f = g := by
  apply hilbertTensor_ext_clm
  intro w z
  have hcl : (Submodule.span ℂ U).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr hU
  have hz : z ∈ (Submodule.span ℂ U).topologicalClosure := by rw [hcl]; trivial
  have hle : Submodule.span ℂ U ≤
      LinearMap.ker ((f - g).comp (hilbertTensorLeftSlice w)).toLinearMap := by
    rw [Submodule.span_le]
    intro u hu
    change f (htmul w u) - g (htmul w u) = 0
    have hslice : f.comp (hilbertTensorRightSlice u) = g.comp (hilbertTensorRightSlice u) :=
      hilbertTensor_ext_clm_dense_both hS hT (fun s hs t ht => h s hs t ht u hu)
    exact sub_eq_zero.mpr (DFunLike.congr_fun hslice w)
  have hle_cl := (Submodule.span ℂ U).topologicalClosure_minimal hle
    (isClosed_eq ((f - g).comp (hilbertTensorLeftSlice w)).continuous continuous_const)
  have hzero := hle_cl hz
  change f (htmul w z) - g (htmul w z) = 0 at hzero
  exact sub_eq_zero.mp hzero

lemma unitaryRepHom_ext_dense {G : Type u} [Group G] [TopologicalSpace G]
    {X Y : UnitaryRep G} {S : Set X.H} (hS : (Submodule.span ℂ S)ᗮ = ⊥)
    {f g : X ⟶ Y} (h : ∀ s ∈ S, f.toCLM s = g.toCLM s) : f = g :=
  unitaryRepHom_ext (clm_ext_dense hS h)

lemma unitaryRepHom_ext_tensor_dense_left {G : Type u} [Group G] [TopologicalSpace G]
    {X Y Z : UnitaryRep G} {S : Set X.H} (hS : (Submodule.span ℂ S)ᗮ = ⊥)
    {f g : X ⊗ Y ⟶ Z} (h : ∀ s ∈ S, ∀ y : Y.H, f.toCLM (rtmul s y) = g.toCLM (rtmul s y)) :
    f = g :=
  unitaryRepHom_ext (hilbertTensor_ext_clm_dense_left (E := X.H) (F := Y.H) hS h)

lemma unitaryRepHom_ext_tensor_dense_both {G : Type u} [Group G] [TopologicalSpace G]
    {X Y Z : UnitaryRep G} {S : Set X.H} (hS : (Submodule.span ℂ S)ᗮ = ⊥)
    {T : Set Y.H} (hT : (Submodule.span ℂ T)ᗮ = ⊥)
    {f g : X ⊗ Y ⟶ Z} (h : ∀ s ∈ S, ∀ t ∈ T, f.toCLM (rtmul s t) = g.toCLM (rtmul s t)) :
    f = g :=
  unitaryRepHom_ext (hilbertTensor_ext_clm_dense_both (E := X.H) (F := Y.H) hS hT h)

lemma unitaryRepHom_ext_tensor_dense_threefold {G : Type u} [Group G] [TopologicalSpace G]
    {X Y W Z : UnitaryRep G}
    {S : Set X.H} (hS : (Submodule.span ℂ S)ᗮ = ⊥)
    {T : Set Y.H} (hT : (Submodule.span ℂ T)ᗮ = ⊥)
    {U : Set W.H} (hU : (Submodule.span ℂ U)ᗮ = ⊥)
    {f g : (X ⊗ Y) ⊗ W ⟶ Z}
    (h : ∀ s ∈ S, ∀ t ∈ T, ∀ u ∈ U,
      f.toCLM (rtmul (rtmul s t) u) = g.toCLM (rtmul (rtmul s t) u)) : f = g :=
  unitaryRepHom_ext (hilbertTensor_ext_clm_dense_threefold (E := X.H) (F := Y.H) (H := W.H) hS hT hU h)

/-- Bessel-type inequality for left slices along a finite orthonormal family. -/
lemma sum_norm_leftSlice_adjoint_sq_le {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n : ℕ} (u : Fin n → E) (hu : Orthonormal ℂ u) (w : HilbertTensor E F) :
    ∑ i : Fin n, ‖(hilbertTensorLeftSlice (u i)).adjoint w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  let y : Fin n → F := fun i => (hilbertTensorLeftSlice (u i)).adjoint w
  let p : HilbertTensor E F := ∑ i : Fin n, htmul (u i) (y i)
  have hp_norm_sq : ‖p‖ ^ 2 = ∑ i : Fin n, ‖y i‖ ^ 2 := by
    have hinner : inner ℂ p p = ∑ i : Fin n, (‖y i‖ ^ 2 : ℂ) := by
      dsimp [p]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      have hterm : ∀ j : Fin n,
          inner ℂ (htmul (u i) (y i)) (htmul (u j) (y j)) =
            if i = j then (‖y i‖ ^ 2 : ℂ) else 0 := fun j => by
        rw [htmul_inner, orthonormal_iff_ite.mp hu i j]
        split_ifs with h
        · subst h; rw [one_mul, inner_self_eq_norm_sq_to_K]; rfl
        · rw [zero_mul]
      simp_rw [hterm]
      simp
    have hre := congrArg Complex.re hinner
    have hnorm : Complex.re (inner ℂ p p) = ‖p‖ ^ 2 := by
      simp [sq, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) p]
    rw [hnorm] at hre
    simpa [Complex.re_sum, ← Complex.ofReal_pow] using hre
  have hp_w : inner ℂ p w = ∑ i : Fin n, (‖y i‖ ^ 2 : ℂ) := by
    dsimp [p]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hilbertTensorLeftSlice_apply, ← ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (y i) (y i) = _
    rw [inner_self_eq_norm_sq_to_K]; rfl
  have hsub : 0 ≤ ‖w - p‖ ^ 2 := sq_nonneg _
  rw [@norm_sub_sq ℂ _ _ _ _ w p] at hsub
  have hre_wp : RCLike.re (inner ℂ w p) = ∑ i : Fin n, ‖y i‖ ^ 2 := by
    have h1 : inner ℂ w p = starRingEnd ℂ (inner ℂ p w) := (inner_conj_symm w p).symm
    rw [h1, hp_w]
    simp [map_sum, ← Complex.ofReal_pow]
  rw [hre_wp, hp_norm_sq] at hsub
  linarith

/-! ### Section 3: Forward direction (DiscreteTopology G implies HasJointlyEpiFrobenius (RepCat G)) -/

section ForwardDirection

open Classical

/-- The complex Hilbert space `ℓ²(G)`. -/
abbrev ell2 (G : Type u) : Type u := lp (fun _ : G => ℂ) 2

/-- Standard orthonormal basis vector `δ_g` in `ℓ²(G)`. -/
noncomputable def ell2Delta {G : Type u} (g : G) : ell2 G :=
  lp.single 2 g (1 : ℂ)

lemma ell2Delta_apply {G : Type u} (g h : G) :
    ell2Delta g h = if h = g then 1 else 0 := by
  dsimp [ell2Delta]
  rw [Pi.single_apply]

lemma ell2Delta_norm {G : Type u} (g : G) : ‖ell2Delta g‖ = 1 :=
  (lp.norm_single (E := fun _ : G => ℂ) (by norm_num : (0 : ENNReal) < 2) g (1 : ℂ)).trans norm_one

lemma ell2Delta_inner {G : Type u} (g h : G) :
    inner ℂ (ell2Delta g) (ell2Delta h) = if g = h then 1 else 0 := by
  rw [ell2Delta, ell2Delta, lp.inner_single_left, lp.single_apply, Pi.single_apply]
  by_cases hgh : g = h
  · subst hgh; simp
  · simp [hgh]

lemma ell2Delta_span_orthogonal {G : Type u} :
    (Submodule.span ℂ (Set.range (ell2Delta (G := G))))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  ext g
  have hmem : ell2Delta g ∈ Submodule.span ℂ (Set.range (ell2Delta (G := G))) :=
    Submodule.subset_span ⟨g, rfl⟩
  rw [Submodule.mem_orthogonal] at hf
  have h0 := hf (ell2Delta g) hmem
  rw [ell2Delta, lp.inner_single_left] at h0
  simpa using h0

/-- Left regular unitary shift on `ℓ²(G)`. -/
noncomputable def ell2LeftShift {G : Type u} [Group G] (g : G) :
    ell2 G ≃ₗᵢ[ℂ] ell2 G := by
  have hmem : ∀ (a : G) (f : ell2 G), Memℓp (fun h => f (a⁻¹ * h)) 2 := fun a f => by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    have hf := (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp f.2
    exact (Equiv.summable_iff (Equiv.mulLeft a⁻¹)).mpr hf
  let toLin : ell2 G →ₗ[ℂ] ell2 G :=
    { toFun := fun f => ⟨fun h => f (g⁻¹ * h), hmem g f⟩
      map_add' := fun f₁ f₂ => by ext h; rfl
      map_smul' := fun c f => by ext h; rfl }
  let invLin : ell2 G →ₗ[ℂ] ell2 G :=
    { toFun := fun f => ⟨fun h => f (g * h), by
        change Memℓp (fun h => f (g * h)) 2
        simpa [inv_inv] using hmem g⁻¹ f⟩
      map_add' := fun f₁ f₂ => by ext h; rfl
      map_smul' := fun c f => by ext h; rfl }
  refine
    { toLinearEquiv :=
        { toFun := toLin
          invFun := invLin
          left_inv := fun f => by ext h; change f (g⁻¹ * (g * h)) = f h; simp
          right_inv := fun f => by ext h; change f (g * (g⁻¹ * h)) = f h; simp
          map_add' := toLin.map_add'
          map_smul' := toLin.map_smul' }
      norm_map' := fun f => by
        rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal),
          lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
        congr 1
        exact Equiv.tsum_eq (Equiv.mulLeft g⁻¹) (fun x => ‖f x‖ ^ (2 : ENNReal).toReal) }

lemma ell2LeftShift_apply {G : Type u} [Group G] (g : G) (f : ell2 G) (h : G) :
    ell2LeftShift g f h = f (g⁻¹ * h) := rfl

lemma ell2LeftShift_delta {G : Type u} [Group G] (g h : G) :
    ell2LeftShift g (ell2Delta h) = ell2Delta (g * h) := by
  ext x
  rw [ell2LeftShift_apply, ell2Delta_apply, ell2Delta_apply]
  by_cases hx : x = g * h
  · subst hx; simp
  · have hne : g⁻¹ * x ≠ h := fun h1 => hx (by rw [← h1, mul_inv_cancel_left])
    simp [hx, hne]

/-- The left regular unitary representation of a discrete group `G` on `ℓ²(G)`. -/
noncomputable def ell2Rep (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    UnitaryRep G where
  H := ell2 G
  instNormed := inferInstance
  instInner := inferInstance
  instComplete := inferInstance
  act := ell2LeftShift
  act_one f := by ext x; simp [ell2LeftShift_apply]
  act_mul g h f := by ext x; simp [ell2LeftShift_apply, mul_assoc]
  stronglyContinuous _ := continuous_of_discreteTopology

/-- Bounded linear extension from the orthonormal basis `{δ_g}` of `ℓ²(G)` to any pairwise
orthogonal uniformly bounded family in a Hilbert space `K`. -/
noncomputable def ell2Lift {G K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (v : G → K) : ell2 G →L[ℂ] K :=
  let e : (G →₀ ℂ) →ₗ[ℂ] ell2 G :=
    Finsupp.lsum ℂ (fun g => LinearMap.toSpanSingleton ℂ (ell2 G) (ell2Delta g))
  let f : (G →₀ ℂ) →ₗ[ℂ] K :=
    Finsupp.lsum ℂ (fun g => LinearMap.toSpanSingleton ℂ K (v g))
  f.extendOfNorm e

lemma ell2Lift_delta {G K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (v : G → K) (C : ℝ) (hC : 0 ≤ C)
    (horth : ∀ g h : G, g ≠ h → inner ℂ (v g) (v h) = 0)
    (hnorm : ∀ g : G, ‖v g‖ ≤ C) (g : G) :
    ell2Lift v (ell2Delta g) = v g := by
  classical
  let e : (G →₀ ℂ) →ₗ[ℂ] ell2 G :=
    Finsupp.lsum ℂ (fun a => LinearMap.toSpanSingleton ℂ (ell2 G) (ell2Delta a))
  let f : (G →₀ ℂ) →ₗ[ℂ] K :=
    Finsupp.lsum ℂ (fun a => LinearMap.toSpanSingleton ℂ K (v a))
  have he_single : ∀ a : G, e (Finsupp.single a (1 : ℂ)) = ell2Delta a := fun a => by
    simp [e]
  have hf_single : ∀ a : G, f (Finsupp.single a (1 : ℂ)) = v a := fun a => by
    simp [f]
  have hdense : DenseRange e := by
    have hle : Submodule.span ℂ (Set.range (ell2Delta (G := G))) ≤ LinearMap.range e := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact ⟨Finsupp.single a 1, he_single a⟩
    have horth_e : (LinearMap.range e)ᗮ = ⊥ := by
      rw [eq_bot_iff, ← ell2Delta_span_orthogonal]
      exact Submodule.orthogonal_le hle
    have htop : (LinearMap.range e).topologicalClosure = ⊤ :=
      Submodule.topologicalClosure_eq_top_iff.mpr horth_e
    intro x
    have hx : x ∈ (LinearMap.range e).topologicalClosure := by rw [htop]; trivial
    exact hx
  have hbdd : ∀ x : G →₀ ℂ, ‖f x‖ ≤ C * ‖e x‖ := fun x => by
    have hf_sq : ‖f x‖ ^ 2 = ∑ a ∈ x.support, ‖x a‖ ^ 2 * ‖v a‖ ^ 2 := by
      have hfx : f x = ∑ a ∈ x.support, x a • v a := by
        simp [f, Finsupp.lsum_apply, Finsupp.sum]
      have hinner : inner ℂ (f x) (f x) =
          ∑ a ∈ x.support, ((‖x a‖ ^ 2 * ‖v a‖ ^ 2 : ℝ) : ℂ) := by
        rw [hfx, sum_inner]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [inner_sum]
        have hterm : ∀ b ∈ x.support,
            inner ℂ (x a • v a) (x b • v b) =
              if a = b then ((‖x a‖ ^ 2 * ‖v a‖ ^ 2 : ℝ) : ℂ) else 0 := fun b _ => by
          rw [inner_smul_left, inner_smul_right]
          by_cases hab : a = b
          · subst hab
            rw [if_pos rfl, inner_self_eq_norm_sq_to_K, ← mul_assoc, RCLike.conj_mul]
            norm_cast
          · rw [if_neg hab, horth a b hab, mul_zero, mul_zero]
        rw [Finset.sum_congr rfl hterm]
        simp [ha]
      have hre := congrArg Complex.re hinner
      have hnorm_re : Complex.re (inner ℂ (f x) (f x)) = ‖f x‖ ^ 2 := by
        simp [sq, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f x)]
      rw [hnorm_re] at hre
      simpa [Complex.re_sum, ← Complex.ofReal_pow, ← Complex.ofReal_mul] using hre
    have he_sq : ‖e x‖ ^ 2 = ∑ a ∈ x.support, ‖x a‖ ^ 2 := by
      have hex : e x = ∑ a ∈ x.support, x a • ell2Delta a := by
        simp [e, Finsupp.lsum_apply, Finsupp.sum]
      have hinner : inner ℂ (e x) (e x) = ∑ a ∈ x.support, ((‖x a‖ ^ 2 : ℝ) : ℂ) := by
        rw [hex, sum_inner]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [inner_sum]
        have hterm : ∀ b ∈ x.support,
            inner ℂ (x a • ell2Delta a) (x b • ell2Delta b) =
              if a = b then ((‖x a‖ ^ 2 : ℝ) : ℂ) else 0 := fun b _ => by
          rw [inner_smul_left, inner_smul_right, ell2Delta_inner]
          split_ifs with hab
          · subst hab
            rw [mul_one, RCLike.conj_mul]
            norm_cast
          · simp
        rw [Finset.sum_congr rfl hterm]
        simp [ha]
      have hre := congrArg Complex.re hinner
      have hnorm_re : Complex.re (inner ℂ (e x) (e x)) = ‖e x‖ ^ 2 := by
        simp [sq, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (e x)]
      rw [hnorm_re] at hre
      simpa [Complex.re_sum, ← Complex.ofReal_pow] using hre
    have hsq_le : ‖f x‖ ^ 2 ≤ (C * ‖e x‖) ^ 2 := by
      rw [hf_sq, mul_pow, he_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [mul_comm (C ^ 2)]
      gcongr
      exact hnorm a
    have hnonneg : 0 ≤ C * ‖e x‖ := mul_nonneg hC (norm_nonneg _)
    nlinarith [norm_nonneg (f x)]
  have heq := LinearMap.extendOfNorm_eq (f := f) (e := e) hdense ⟨C, hbdd⟩ (Finsupp.single g 1)
  simpa [ell2Lift, he_single, hf_single] using heq

/-- Diagonal comultiplication CLM `Δ(δ_g) = δ_g ⊗ δ_g` on `ℓ²(G)`. -/
noncomputable def ell2ComulCLM (G : Type u) :
    ell2 G →L[ℂ] HilbertTensor (ell2 G) (ell2 G) :=
  ell2Lift (fun g : G => htmul (ell2Delta g) (ell2Delta g))

lemma ell2ComulCLM_delta {G : Type u} (g : G) :
    ell2ComulCLM G (ell2Delta g) = htmul (ell2Delta g) (ell2Delta g) :=
  ell2Lift_delta _ 1 zero_le_one
    (fun x y hxy => by rw [htmul_inner, ell2Delta_inner, if_neg hxy, zero_mul])
    (fun x => by rw [htmul_norm, ell2Delta_norm, mul_one]) g

lemma ell2ComulCLM_adjoint_delta {G : Type u} (g h : G) :
    (ell2ComulCLM G).adjoint (htmul (ell2Delta g) (ell2Delta h)) =
      if g = h then ell2Delta g else 0 := by
  have hsub : (ell2ComulCLM G).adjoint (htmul (ell2Delta g) (ell2Delta h)) -
      (if g = h then ell2Delta g else 0) ∈
      (Submodule.span ℂ (Set.range (ell2Delta (G := G))))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction
      (p := fun u _ => inner ℂ u
        ((ell2ComulCLM G).adjoint (htmul (ell2Delta g) (ell2Delta h)) -
          (if g = h then ell2Delta g else 0)) = 0)
      (?_) (by simp) (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha => by rw [inner_smul_left, ha, mul_zero]) hu
    rintro _ ⟨k, rfl⟩
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, ell2ComulCLM_delta,
      htmul_inner, ell2Delta_inner, ell2Delta_inner]
    by_cases hgh : g = h
    · subst hgh
      rw [if_pos rfl, ell2Delta_inner]
      split_ifs <;> simp
    · rw [if_neg hgh, inner_zero_right, sub_zero]
      by_cases hkg : k = g
      · subst hkg; rw [if_pos rfl, if_neg hgh, one_mul]
      · rw [if_neg hkg, zero_mul]
  rw [ell2Delta_span_orthogonal, Submodule.mem_bot] at hsub
  exact sub_eq_zero.mp hsub

/-- Diagonal comultiplication morphism `Δ : ℓ²(G) ⟶ ℓ²(G) ⊗ ℓ²(G)`. -/
noncomputable def ell2Comul (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    ell2Rep G ⟶ ell2Rep G ⊗ ell2Rep G where
  toCLM := ell2ComulCLM G
  equivariant a := by
    have hclm : (ell2ComulCLM G).comp (ell2LeftShift a).toLinearIsometry.toContinuousLinearMap =
        (hilbertTensorCongr (ell2LeftShift a) (ell2LeftShift a)).toLinearIsometry.toContinuousLinearMap.comp
          (ell2ComulCLM G) := by
      refine clm_ext_dense ell2Delta_span_orthogonal ?_
      rintro _ ⟨g, rfl⟩
      change ell2ComulCLM G (ell2LeftShift a (ell2Delta g)) =
        hilbertTensorCongr (ell2LeftShift a) (ell2LeftShift a) (ell2ComulCLM G (ell2Delta g))
      rw [ell2LeftShift_delta, ell2ComulCLM_delta, ell2ComulCLM_delta, hilbertTensorCongr_htmul,
        ell2LeftShift_delta]
    intro v
    exact DFunLike.congr_fun hclm v

/-- Copying CLM `T_y(δ_g) = δ_g ⊗ π_Y(g) y`. -/
noncomputable def ell2CopyCLM {G : Type u} [Group G] [TopologicalSpace G]
    (Y : UnitaryRep G) (y : Y.H) :
    ell2 G →L[ℂ] HilbertTensor (ell2 G) Y.H :=
  ell2Lift (fun g : G => htmul (ell2Delta g) (Y.act g y))

lemma ell2CopyCLM_delta {G : Type u} [Group G] [TopologicalSpace G]
    (Y : UnitaryRep G) (y : Y.H) (g : G) :
    ell2CopyCLM Y y (ell2Delta g) = htmul (ell2Delta g) (Y.act g y) :=
  ell2Lift_delta _ ‖y‖ (norm_nonneg y)
    (fun x z hxz => by rw [htmul_inner, ell2Delta_inner, if_neg hxz, zero_mul])
    (fun x => by rw [htmul_norm, ell2Delta_norm, one_mul, (Y.act x).norm_map]) g

/-- Copying morphism `T_y : ℓ²(G) ⟶ ℓ²(G) ⊗ Y` for discrete `G`. -/
noncomputable def ell2Copy {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (Y : UnitaryRep G) (y : Y.H) :
    ell2Rep G ⟶ ell2Rep G ⊗ Y where
  toCLM := ell2CopyCLM Y y
  equivariant a := by
    have hclm : (ell2CopyCLM Y y).comp (ell2LeftShift a).toLinearIsometry.toContinuousLinearMap =
        (hilbertTensorCongr (ell2LeftShift a) (Y.act a)).toLinearIsometry.toContinuousLinearMap.comp
          (ell2CopyCLM Y y) := by
      refine clm_ext_dense ell2Delta_span_orthogonal ?_
      rintro _ ⟨g, rfl⟩
      change ell2CopyCLM Y y (ell2LeftShift a (ell2Delta g)) =
        hilbertTensorCongr (ell2LeftShift a) (Y.act a) (ell2CopyCLM Y y (ell2Delta g))
      rw [ell2LeftShift_delta, ell2CopyCLM_delta, ell2CopyCLM_delta, hilbertTensorCongr_htmul,
        ell2LeftShift_delta, Y.act_mul]
    intro v
    exact DFunLike.congr_fun hclm v

/-- Forward direction: if `G` is discrete, `Rep(G)` has a special commutative dagger Frobenius
semigroup whose copying morphisms are jointly epimorphic. -/
lemma hasJointlyEpiFrobenius_of_discreteTopology (G : Type u)
    [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    HasJointlyEpiFrobenius (RepCat G) := by
  dsimp only [HasJointlyEpiFrobenius, RepCat]
  let A : UnitaryRep G := ell2Rep G
  let Δ : A ⟶ A ⊗ A := ell2Comul G
  let μ : A ⊗ A ⟶ A := DaggerCategory.dagger Δ
  have hdag : DaggerCategory.dagger μ = Δ := DaggerCategory.dagger_dagger Δ
  let δ : G → A.H := ell2Delta
  have hSpan : (Submodule.span ℂ (Set.range δ))ᗮ = ⊥ := ell2Delta_span_orthogonal
  have hΔδ : ∀ g : G, Δ.toCLM (δ g) = rtmul (δ g) (δ g) := fun g => ell2ComulCLM_delta g
  have hμδ : ∀ g h : G, μ.toCLM (rtmul (δ g) (δ h)) = if g = h then δ g else 0 :=
    fun g h => ell2ComulCLM_adjoint_delta g h
  refine ⟨A, μ, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨⟨0, fun _ _ => by simp⟩, 𝟙 A, fun h => ?_⟩
      have h1 := DFunLike.congr_fun (congrArg UnitaryRepHom.toCLM h) (δ (1 : G))
      change (0 : ell2 G) = ell2Delta (1 : G) at h1
      have hnorm := congrArg norm h1
      rw [norm_zero, ell2Delta_norm] at hnorm
      norm_num at hnorm
    · refine unitaryRepHom_ext_tensor_dense_threefold hSpan hSpan hSpan ?_
      rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩ _ ⟨k, rfl⟩
      rw [toCLM_comp_apply, toCLM_whiskerRight_rtmul, toCLM_comp_apply, toCLM_comp_apply,
        toCLM_associator_hom_rtmul, toCLM_whiskerLeft_rtmul, hμδ g h, hμδ h k]
      by_cases hgh : g = h
      · subst hgh
        by_cases hgk : g = k
        · subst hgk; simp
        · rw [if_pos rfl, if_neg hgk, hμδ, if_neg hgk, rtmul_zero_right, map_zero]
      · rw [if_neg hgh, rtmul_zero_left, map_zero]
        by_cases hhk : h = k
        · subst hhk; rw [if_pos rfl, hμδ, if_neg hgh]
        · rw [if_neg hhk, rtmul_zero_right, map_zero]
    · refine unitaryRepHom_ext_tensor_dense_both hSpan hSpan ?_
      rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
      rw [toCLM_comp_apply, toCLM_braiding_hom_rtmul, hμδ h g, hμδ g h]
      by_cases hgh : g = h
      · subst hgh; simp
      · simp [hgh, Ne.symm hgh]
    · rw [hdag]
      refine unitaryRepHom_ext_dense hSpan ?_
      rintro _ ⟨g, rfl⟩
      rw [toCLM_comp_apply, toCLM_id_apply, hΔδ, hμδ, if_pos rfl]
    · rw [hdag]
      refine unitaryRepHom_ext_tensor_dense_both hSpan hSpan ?_
      rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
      rw [toCLM_comp_apply, toCLM_comp_apply, toCLM_comp_apply, toCLM_whiskerLeft_rtmul,
        hΔδ h, toCLM_associator_inv_rtmul, toCLM_whiskerRight_rtmul, hμδ g h]
      by_cases hgh : g = h
      · subst hgh; rw [if_pos rfl, hΔδ]
      · rw [if_neg hgh, map_zero, rtmul_zero_left]
    · rw [hdag]
      refine unitaryRepHom_ext_tensor_dense_both hSpan hSpan ?_
      rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
      rw [toCLM_comp_apply, toCLM_comp_apply, toCLM_comp_apply, toCLM_whiskerRight_rtmul,
        hΔδ g, toCLM_associator_hom_rtmul, toCLM_whiskerLeft_rtmul, hμδ g h]
      by_cases hgh : g = h
      · subst hgh; rw [if_pos rfl, hΔδ]
      · rw [if_neg hgh, map_zero, rtmul_zero_right]
  · intro (Y : UnitaryRep G) (Z : UnitaryRep G) (f : A ⊗ Y ⟶ Z) (g : A ⊗ Y ⟶ Z) hfg
    refine unitaryRepHom_ext_tensor_dense_left hSpan ?_
    rintro _ ⟨a, rfl⟩ v
    let y : Y.H := Y.act a⁻¹ v
    let T : A ⟶ A ⊗ Y := ell2Copy Y y
    have hTδ : ∀ b : G, T.toCLM (δ b) = rtmul (δ b) (Y.act b y) :=
      fun b => ell2CopyCLM_delta Y y b
    have hT : IsCopying (C := RepCat G) μ T := by
      dsimp only [IsCopying, RepCat]
      rw [hdag]
      refine unitaryRepHom_ext_dense hSpan ?_
      rintro _ ⟨b, rfl⟩
      rw [toCLM_comp_apply, toCLM_comp_apply, toCLM_comp_apply,
        hTδ b, toCLM_whiskerRight_rtmul, hΔδ b, toCLM_associator_hom_rtmul,
        toCLM_whiskerLeft_rtmul, hTδ b]
    have hTf := congrArg (fun k : A ⟶ Z => k.toCLM (δ a)) (hfg T hT)
    rw [toCLM_comp_apply, toCLM_comp_apply, hTδ a] at hTf
    have hyv : Y.act a y = v := by
      dsimp [y]
      rw [← Y.act_mul, mul_inv_cancel, Y.act_one]
    rwa [hyv] at hTf

end ForwardDirection

/-! ### Section 4: Poinsot classification and copying analysis -/

section BackwardPart1

open Classical

lemma hilbertTensorMap_adjoint {E E' F F' : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
    (f : E →L[ℂ] E') (g : F →L[ℂ] F') :
    (hilbertTensorMap f g).adjoint = hilbertTensorMap f.adjoint g.adjoint := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (((hilbertTensorMap f.adjoint g.adjoint).continuous).inner continuous_const)
      (continuous_id.inner continuous_const)) (fun u₀ => ?_)
  refine UniformSpace.Completion.induction_on v
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (hilbertTensorMap f g).continuous)) (fun v₀ => ?_)
  refine TensorProduct.induction_on u₀
    (by simp only [UniformSpace.Completion.coe_zero, map_zero, inner_zero_left])
    (fun x' y' => ?_)
    (fun a b ha hb => by
      simp only [UniformSpace.Completion.coe_add, map_add, inner_add_left, ha, hb])
  refine TensorProduct.induction_on v₀
    (by simp only [UniformSpace.Completion.coe_zero, map_zero, inner_zero_right])
    (fun x y => ?_)
    (fun a b ha hb => by
      simp only [UniformSpace.Completion.coe_add, map_add, inner_add_right, ha, hb])
  change inner ℂ (hilbertTensorMap f.adjoint g.adjoint (htmul x' y')) (htmul x y) =
    inner ℂ (htmul x' y') (hilbertTensorMap f g (htmul x y))
  rw [hilbertTensorMap_htmul, hilbertTensorMap_htmul, htmul_inner, htmul_inner,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]

/-- A nonzero positive self-adjoint Hilbert-Schmidt operator on a complex Hilbert space achieves
its operator norm as a positive eigenvalue with finite-dimensional eigenspace. -/
lemma exists_pos_eigenvalue_of_hilbertSchmidt {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hSA : T.adjoint = T)
    (hPos : ∀ x : E, 0 ≤ Complex.re (inner ℂ x (T x)))
    (C : ℝ) (hHS : ∀ (n : ℕ) (u : Fin n → E), Orthonormal ℂ u → ∑ i : Fin n, ‖T (u i)‖ ^ 2 ≤ C)
    (hNe : T ≠ 0) :
    let M : ℝ := ‖T‖
    0 < M ∧
    (∃ w : E, w ≠ 0 ∧ T w = (M : ℂ) • w) ∧
    FiniteDimensional ℂ (LinearMap.ker (T.toLinearMap - (M : ℂ) • LinearMap.id)) := by
  intro M
  have hMpos : 0 < M := norm_pos_iff.mpr hNe
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := E)
  have hsumm : Summable (fun i : ι => ‖T (b i)‖ ^ 2) := by
    refine summable_of_sum_le (c := C) (fun _ => sq_nonneg _) (fun s => ?_)
    let e : Fin s.card ≃ s := s.equivFin.symm
    let u : Fin s.card → E := fun k => b (e k)
    have hu : Orthonormal ℂ u := by
      rw [orthonormal_iff_ite]
      intro i j
      dsimp [u]
      rw [orthonormal_iff_ite.mp b.orthonormal (e i) (e j)]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (e i : ι) ≠ (e j : ι) := fun h => hij (e.injective (Subtype.ext h))
        simp [hij, hne]
    have hsum_eq : ∑ i ∈ s, ‖T (b i)‖ ^ 2 = ∑ k : Fin s.card, ‖T (u k)‖ ^ 2 := by
      rw [← Finset.sum_attach s (fun i => ‖T (b i)‖ ^ 2)]
      exact (Fintype.sum_equiv e.symm (fun x : s => ‖T (b x)‖ ^ 2)
        (fun k : Fin s.card => ‖T (u k)‖ ^ 2) (fun x => by simp [u]))
    rw [hsum_eq]
    exact hHS s.card u hu
  have hCompact : IsCompact (closure (T '' Metric.closedBall (0 : E) 1)) := by
    refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, isClosed_closure.isComplete⟩
    refine TotallyBounded.closure ?_
    rw [Metric.totallyBounded_iff]
    intro ε hε
    have hε2 : 0 < (ε / 2) ^ 2 / 2 := by positivity
    obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hsumm.hasSum ((ε / 2) ^ 2 / 2) hε2
    have htail : ∀ t : Finset ι, Disjoint t F → ∑ i ∈ t, ‖T (b i)‖ ^ 2 < (ε / 2) ^ 2 := fun t ht => by
      have h1 := hF F le_rfl
      have h2 := hF (t ∪ F) Finset.subset_union_right
      rw [Real.dist_eq] at h1 h2
      have hsplit : ∑ i ∈ t ∪ F, ‖T (b i)‖ ^ 2 = (∑ i ∈ t, ‖T (b i)‖ ^ 2) + ∑ i ∈ F, ‖T (b i)‖ ^ 2 :=
        Finset.sum_union ht
      have hdiff : ∑ i ∈ t, ‖T (b i)‖ ^ 2 =
          (∑ i ∈ t ∪ F, ‖T (b i)‖ ^ 2 - ∑' i, ‖T (b i)‖ ^ 2) -
          (∑ i ∈ F, ‖T (b i)‖ ^ 2 - ∑' i, ‖T (b i)‖ ^ 2) := by linarith
      have habs := abs_lt.mp h1
      have habs2 := abs_lt.mp h2
      linarith
    let P_F : E → E := fun x => ∑ i ∈ F, b.repr x i • b i
    have happrox : ∀ x ∈ Metric.closedBall (0 : E) 1, ‖T x - T (P_F x)‖ ≤ ε / 2 := fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hhas : HasSum (fun i : ι => b.repr x i • T (b i)) (T x) := by
        have h1 := (b.hasSum_repr x).mapL T
        simpa [map_smul] using h1
      have hsub_tendsto : Filter.Tendsto
          (fun s : Finset ι => ‖(∑ i ∈ s, b.repr x i • T (b i)) - T (P_F x)‖)
          Filter.atTop (𝓝 ‖T x - T (P_F x)‖) :=
        (Filter.Tendsto.sub hhas tendsto_const_nhds).norm
      refine le_of_tendsto hsub_tendsto ?_
      filter_upwards [Filter.eventually_ge_atTop F] with s hs
      have hTP : T (P_F x) = ∑ i ∈ F, b.repr x i • T (b i) := by
        dsimp [P_F]; simp [map_sum, map_smul]
      rw [hTP, ← Finset.sum_sdiff hs, add_sub_cancel_right]
      have htri : ‖∑ i ∈ s \ F, b.repr x i • T (b i)‖ ≤
          ∑ i ∈ s \ F, ‖b.repr x i‖ * ‖T (b i)‖ := by
        calc
          ‖∑ i ∈ s \ F, b.repr x i • T (b i)‖
            ≤ ∑ i ∈ s \ F, ‖b.repr x i • T (b i)‖ := norm_sum_le _ _
          _ = ∑ i ∈ s \ F, ‖b.repr x i‖ * ‖T (b i)‖ := by
              refine Finset.sum_congr rfl fun i _ => norm_smul _ _
      have hcs : (∑ i ∈ s \ F, ‖b.repr x i‖ * ‖T (b i)‖) ^ 2 ≤
          (∑ i ∈ s \ F, ‖b.repr x i‖ ^ 2) * (∑ i ∈ s \ F, ‖T (b i)‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq (s \ F) (fun i => ‖b.repr x i‖) (fun i => ‖T (b i)‖)
      have hbessel : ∑ i ∈ s \ F, ‖b.repr x i‖ ^ 2 ≤ 1 := by
        have h1 : ∑ i ∈ s \ F, ‖b.repr x i‖ ^ 2 = ∑ i ∈ s \ F, ‖inner ℂ (b i) x‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => by rw [b.repr_apply_apply]
        rw [h1]
        exact (b.orthonormal.sum_inner_products_le x).trans (by nlinarith [norm_nonneg x])
      have htail_s : ∑ i ∈ s \ F, ‖T (b i)‖ ^ 2 ≤ (ε / 2) ^ 2 :=
        (htail (s \ F) Finset.sdiff_disjoint).le
      have hsq : (∑ i ∈ s \ F, ‖b.repr x i‖ * ‖T (b i)‖) ^ 2 ≤ (ε / 2) ^ 2 := by
        calc
          (∑ i ∈ s \ F, ‖b.repr x i‖ * ‖T (b i)‖) ^ 2
            ≤ (∑ i ∈ s \ F, ‖b.repr x i‖ ^ 2) * (∑ i ∈ s \ F, ‖T (b i)‖ ^ 2) := hcs
          _ ≤ 1 * (ε / 2) ^ 2 := by
              exact mul_le_mul hbessel htail_s
                (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
          _ = (ε / 2) ^ 2 := one_mul _
      have hnonneg_sum : 0 ≤ ∑ i ∈ s \ F, ‖b.repr x i‖ * ‖T (b i)‖ :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hle_half : ∑ i ∈ s \ F, ‖b.repr x i‖ * ‖T (b i)‖ ≤ ε / 2 := by nlinarith
      exact htri.trans hle_half
    let V : Submodule ℂ E := Submodule.span ℂ ((fun i => T (b i)) '' (F : Set ι))
    have hVfin : FiniteDimensional ℂ V :=
      FiniteDimensional.span_of_finite ℂ (F.finite_toSet.image _)
    have hVcomp : IsCompact (((↑) : V → E) '' Metric.closedBall (0 : V) M) :=
      (isCompact_closedBall (0 : V) M).image continuous_subtype_val
    obtain ⟨t, htfin, htcover⟩ := Metric.totallyBounded_iff.mp hVcomp.totallyBounded (ε / 2) (by linarith)
    refine ⟨t, htfin, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    have hTPmem : T (P_F x) ∈ V := by
      have hTP : T (P_F x) = ∑ i ∈ F, b.repr x i • T (b i) := by
        dsimp [P_F]; simp [map_sum, map_smul]
      rw [hTP]
      exact Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    have hPFnorm : ‖P_F x‖ ≤ 1 := by
      have hinner : inner ℂ (P_F x) (P_F x) = ∑ i ∈ F, ((‖inner ℂ (b i) x‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [P_F]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [inner_sum]
        have hterm : ∀ j ∈ F,
            inner ℂ (b.repr x i • b i) (b.repr x j • b j) =
              if i = j then ((‖inner ℂ (b i) x‖ ^ 2 : ℝ) : ℂ) else 0 := fun j _ => by
          rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j]
          split_ifs with hij
          · subst hij
            rw [mul_one, b.repr_apply_apply, RCLike.conj_mul]
            norm_cast
          · simp
        rw [Finset.sum_congr rfl hterm]
        simp [hi]
      have hre := congrArg Complex.re hinner
      have hnorm_re : Complex.re (inner ℂ (P_F x) (P_F x)) = ‖P_F x‖ ^ 2 := by
        simp [sq, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (P_F x)]
      rw [hnorm_re] at hre
      have hsq : ‖P_F x‖ ^ 2 = ∑ i ∈ F, ‖inner ℂ (b i) x‖ ^ 2 := by
        simpa [Complex.re_sum, ← Complex.ofReal_pow] using hre
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hle : ‖P_F x‖ ^ 2 ≤ 1 := by
        rw [hsq]
        exact (b.orthonormal.sum_inner_products_le x).trans (by nlinarith [norm_nonneg x])
      nlinarith [norm_nonneg (P_F x)]
    have hTPball : (⟨T (P_F x), hTPmem⟩ : V) ∈ Metric.closedBall (0 : V) M := by
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖T (P_F x)‖ ≤ M
      calc
        ‖T (P_F x)‖ ≤ M * ‖P_F x‖ := T.le_opNorm (P_F x)
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left hPFnorm hMpos.le
        _ = M := mul_one M
    have hcov := htcover ⟨⟨T (P_F x), hTPmem⟩, hTPball, rfl⟩
    simp only [Set.mem_iUnion, Metric.mem_ball] at hcov ⊢
    rcases hcov with ⟨c, hct, hc⟩
    refine ⟨c, hct, ?_⟩
    calc
      dist (T x) c ≤ dist (T x) (T (P_F x)) + dist (T (P_F x)) c := dist_triangle _ _ _
      _ = ‖T x - T (P_F x)‖ + dist (T (P_F x)) c := by rw [dist_eq_norm]
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (happrox x hx) hc
      _ = ε := add_halves ε
  have hex_seq : ∀ n : ℕ, ∃ v : E, ‖v‖ = 1 ∧ M - 1 / ((n : ℝ) + 1) < ‖T v‖ := fun n => by
    by_contra h
    push Not at h
    have hle : M ≤ M - 1 / ((n : ℝ) + 1) := by
      refine ContinuousLinearMap.opNorm_le_bound T (by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        by_cases hM1 : 0 ≤ M - 1 / ((n : ℝ) + 1)
        · exact hM1
        · exfalso
          have h1 : M < 1 / ((n : ℝ) + 1) := by linarith
          obtain ⟨v, hv⟩ : ∃ v : E, v ≠ 0 := by
            by_contra h0; push Not at h0
            apply hNe; ext x; exact h0 (T x)
          have hunit : ‖(‖v‖⁻¹ : ℂ) • v‖ = 1 := by
            rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
          have hcontra := h ((‖v‖⁻¹ : ℂ) • v) hunit
          linarith [norm_nonneg (T ((‖v‖⁻¹ : ℂ) • v))]) ?_
      intro x
      by_cases hx : x = 0
      · subst hx; simp
      · have hunit : ‖(‖x‖⁻¹ : ℂ) • x‖ = 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
        have hx1 := h ((‖x‖⁻¹ : ℂ) • x) hunit
        rw [map_smul, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg x)] at hx1
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        rw [mul_comm]
        exact (inv_mul_le_iff₀ hpos).mp hx1
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose v hv_norm hv_gt using hex_seq
  have hv_mem : ∀ n : ℕ, T (v n) ∈ closure (T '' Metric.closedBall (0 : E) 1) := fun n =>
    subset_closure ⟨v n, by rw [Metric.mem_closedBall, dist_zero_right, hv_norm n], rfl⟩
  obtain ⟨w, _, φ, hφ_mono, hφ_tendsto⟩ := hCompact.tendsto_subseq hv_mem
  have hTv_tendsto : Filter.Tendsto (fun n : ℕ => ‖T (v n)‖) Filter.atTop (𝓝 M) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ => M - 1 / ((n : ℝ) + 1)) (h := fun _ => M) ?_ tendsto_const_nhds
      (fun n => (hv_gt n).le) (fun n => by simpa [hv_norm n] using T.le_opNorm (v n))
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub h0
  have hw_norm : ‖w‖ = M :=
    tendsto_nhds_unique hφ_tendsto.norm (hTv_tendsto.comp hφ_mono.tendsto_atTop)
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hw_norm; linarith
  have hT2_diff : ∀ n : ℕ,
      ‖T (T (v n)) - ((M ^ 2 : ℝ) : ℂ) • v n‖ ^ 2 ≤ M ^ 2 * (M ^ 2 - ‖T (v n)‖ ^ 2) := fun n => by
    rw [@norm_sub_sq ℂ _ _ _ _ (T (T (v n))) (((M ^ 2 : ℝ) : ℂ) • v n)]
    have h1 : ‖T (T (v n))‖ ^ 2 ≤ M ^ 2 * ‖T (v n)‖ ^ 2 := by
      have hle := T.le_opNorm (T (v n))
      nlinarith [norm_nonneg (T (T (v n))), norm_nonneg (T (v n))]
    have h2 : ‖((M ^ 2 : ℝ) : ℂ) • v n‖ ^ 2 = M ^ 4 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg M), hv_norm n, mul_one]
      ring
    have h3 : RCLike.re (inner ℂ (T (T (v n))) (((M ^ 2 : ℝ) : ℂ) • v n)) =
        M ^ 2 * ‖T (v n)‖ ^ 2 := by
      rw [inner_smul_right]
      have hinner : inner ℂ (T (T (v n))) (v n) = inner ℂ (T (v n)) (T (v n)) := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hSA]
      rw [hinner, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rw [h2, h3]
    nlinarith
  have hT2_zero : Filter.Tendsto
      (fun n : ℕ => T (T (v n)) - ((M ^ 2 : ℝ) : ℂ) • v n) Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_tendsto : Filter.Tendsto (fun n : ℕ => M ^ 2 * (M ^ 2 - ‖T (v n)‖ ^ 2))
        Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ‖T (v n)‖ ^ 2) Filter.atTop (𝓝 (M ^ 2)) :=
        hTv_tendsto.pow 2
      have h2 := (tendsto_const_nhds (x := M ^ 2)).mul ((tendsto_const_nhds (x := M ^ 2)).sub h1)
      simpa using h2
    have hnorm_sq : Filter.Tendsto (fun n : ℕ => ‖T (T (v n)) - ((M ^ 2 : ℝ) : ℂ) • v n‖ ^ 2)
        Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq_tendsto
        (fun _ => sq_nonneg _) hT2_diff
    have hsqrt := hnorm_sq.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hT3_zero : Filter.Tendsto
      (fun n : ℕ => T (T (T (v (φ n)))) - ((M ^ 2 : ℝ) : ℂ) • T (v (φ n)))
      Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => T (T (T (v (φ n))) - ((M ^ 2 : ℝ) : ℂ) • v (φ n)))
        Filter.atTop (𝓝 (T 0)) :=
      (T.continuous.tendsto 0).comp (hT2_zero.comp hφ_mono.tendsto_atTop)
    rw [map_zero] at h1
    refine h1.congr fun n => ?_
    rw [T.map_sub, T.map_smul]
  have hT3_lim : Filter.Tendsto
      (fun n : ℕ => T (T (T (v (φ n)))) - ((M ^ 2 : ℝ) : ℂ) • T (v (φ n)))
      Filter.atTop (𝓝 (T (T w) - ((M ^ 2 : ℝ) : ℂ) • w)) :=
    ((T.continuous.comp T.continuous).tendsto w |>.comp hφ_tendsto).sub
      (hφ_tendsto.const_smul ((M ^ 2 : ℝ) : ℂ))
  have hT2w : T (T w) = ((M ^ 2 : ℝ) : ℂ) • w :=
    sub_eq_zero.mp (tendsto_nhds_unique hT3_lim hT3_zero)
  have hTw : T w = (M : ℂ) • w := by
    let z : E := T w - (M : ℂ) • w
    have hTz : T z = (-(M : ℂ)) • z := by
      have hsub : T (T w - (M : ℂ) • w) = T (T w) - T ((M : ℂ) • w) := T.map_sub _ _
      have hsmul : T ((M : ℂ) • w) = (M : ℂ) • T w := T.map_smul (M : ℂ) w
      change T (T w - (M : ℂ) • w) = (-(M : ℂ)) • (T w - (M : ℂ) • w)
      rw [hsub, hsmul, hT2w, smul_sub, smul_smul]
      have hM2 : (-(M : ℂ)) * (M : ℂ) = -((M ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hM2, neg_smul, neg_smul, sub_neg_eq_add, sub_eq_add_neg, add_comm]
    have hpos_z := hPos z
    rw [hTz, inner_smul_right, inner_self_eq_norm_sq_to_K] at hpos_z
    have hre : Complex.re (-(M : ℂ) * (RCLike.ofReal ‖z‖ : ℂ) ^ 2) = -(M * ‖z‖ ^ 2) := by
      change Complex.re (-(M : ℂ) * ((‖z‖ : ℂ) ^ 2)) = -(M * ‖z‖ ^ 2)
      rw [neg_mul, Complex.neg_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre] at hpos_z
    have hz0 : ‖z‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z‖]
    have hz : z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz0)
    exact sub_eq_zero.mp hz
  refine ⟨hMpos, ⟨w, hw_ne, hTw⟩, ?_⟩
  let EM : Submodule ℂ E := LinearMap.ker (T.toLinearMap - (M : ℂ) • LinearMap.id)
  have hEMclosed : IsClosed (EM : Set E) := by
    have hset : (EM : Set E) = {x : E | T x - (M : ℂ) • x = 0} := by
      ext x; simp [EM, LinearMap.mem_ker]
    rw [hset]
    exact isClosed_eq (T.continuous.sub (continuous_const.smul continuous_id)) continuous_const
  have _ : CompleteSpace EM := hEMclosed.completeSpace_coe
  obtain ⟨κ, c, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := EM)
  have hκfin : Finite κ := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨N, hN⟩ := exists_nat_gt (C / M ^ 2)
    let emb : ℕ ↪ κ := Infinite.natEmbedding κ
    let u : Fin N → E := fun k => (c (emb k) : E)
    have hu : Orthonormal ℂ u := by
      rw [orthonormal_iff_ite]
      intro i j
      have h1 : inner ℂ (u i) (u j) = inner ℂ (c (emb i)) (c (emb j)) := rfl
      rw [h1, orthonormal_iff_ite.mp c.orthonormal (emb i) (emb j)]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : emb i ≠ emb j := fun h => hij (Fin.ext (emb.injective h))
        simp [hij, hne]
    have hsum : ∑ k : Fin N, ‖T (u k)‖ ^ 2 = (N : ℝ) * M ^ 2 := by
      have hterm : ∀ k : Fin N, ‖T (u k)‖ ^ 2 = M ^ 2 := fun k => by
        have hmem : (c (emb k) : E) ∈ EM := (c (emb k)).2
        have heq : T (u k) = (M : ℂ) • u k := sub_eq_zero.mp hmem
        rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hMpos.le]
        have hnorm1 : ‖u k‖ = 1 := hu.1 k
        rw [hnorm1, mul_one]
      simp [hterm]
    have hle := hHS N u hu
    rw [hsum] at hle
    have hM2pos : 0 < M ^ 2 := sq_pos_of_pos hMpos
    have hlt : C < (N : ℝ) * M ^ 2 := (div_lt_iff₀ hM2pos).mp hN
    linarith
  let _ : Fintype κ := Fintype.ofFinite κ
  let toPi : lp (fun _ : κ => ℂ) 2 →ₗ[ℂ] (κ → ℂ) :=
    { toFun := fun f => (f : κ → ℂ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hbij : Function.Bijective toPi := by
    refine ⟨fun f g h => Subtype.ext h, fun f => ?_⟩
    refine ⟨⟨f, ?_⟩, rfl⟩
    change Memℓp f 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    exact hasSum_fintype _ |>.summable
  let eFin : (κ → ℂ) ≃ₗ[ℂ] EM :=
    (LinearEquiv.ofBijective toPi hbij).symm.trans c.repr.symm.toLinearEquiv
  exact Module.Finite.equiv eFin

set_option maxHeartbeats 800000 in
/-- Poinsot's classification: for a special commutative dagger Frobenius semigroup `(E, m)` in
Hilbert spaces, the copyable nonzero vectors `S = {e ≠ 0 | m† e = e ⊗ e}` form an orthonormal
basis (i.e. have dense span). -/
lemma frobenius_copyable_dense_span {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (m : HilbertTensor E E →L[ℂ] E)
    (hm_comm : ∀ x y : E, m (htmul y x) = m (htmul x y))
    (hm_assoc : ∀ x y z : E, m (htmul (m (htmul x y)) z) = m (htmul x (m (htmul y z))))
    (hm_special : ∀ x : E, m (m.adjoint x) = x)
    (hm_frobL : ∀ x y : E, m.adjoint (m (htmul x y)) =
      hilbertTensorMap m (ContinuousLinearMap.id ℂ E)
        ((hilbertTensorAssoc E E E).symm (htmul x (m.adjoint y))))
    (hm_frobR : ∀ x y : E, m.adjoint (m (htmul x y)) =
      hilbertTensorMap (ContinuousLinearMap.id ℂ E) m
        (hilbertTensorAssoc E E E (htmul (m.adjoint x) y))) :
    let S : Set E := {e : E | e ≠ 0 ∧ m.adjoint e = htmul e e}
    (Submodule.span ℂ S)ᗮ = ⊥ ∧
    (∀ e ∈ S, ‖e‖ = 1 ∧ m (htmul e e) = e) ∧
    (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → inner ℂ e₁ e₂ = 0 ∧ ‖e₁ - e₂‖ ^ 2 = 2) := by
  intro S
  let d : E →L[ℂ] HilbertTensor E E := m.adjoint
  let L : E → (E →L[ℂ] E) := fun a => m.comp (hilbertTensorLeftSlice a)
  have hL_apply : ∀ a b : E, L a b = m (htmul a b) := fun _ _ => rfl
  have hL_comm : ∀ a b : E, L a b = L b a := fun a b => hm_comm b a
  have hL_assoc : ∀ a b c : E, L (L a b) c = L a (L b c) := fun a b c => hm_assoc a b c
  have hd_inner : ∀ x y : E, inner ℂ (d x) (d y) = inner ℂ x y := fun x y => by
    dsimp [d]
    rw [ContinuousLinearMap.adjoint_inner_right, hm_special]
  have hd_norm : ∀ x : E, ‖d x‖ = ‖x‖ := fun x => by
    have h1 := congrArg Complex.re (hd_inner x x)
    have hre1 : Complex.re (inner ℂ (d x) (d x)) = ‖d x‖ ^ 2 := by
      simp [sq, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (d x)]
    have hre2 : Complex.re (inner ℂ x x) = ‖x‖ ^ 2 := by
      simp [sq, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x]
    rw [hre1, hre2] at h1
    nlinarith [norm_nonneg (d x), norm_nonneg x]
  have hleftSlice_d : ∀ a x : E, (hilbertTensorLeftSlice a).adjoint (d x) = (L a).adjoint x :=
    fun a x => by
      refine ext_inner_left ℂ fun y => ?_
      rw [ContinuousLinearMap.adjoint_inner_right (hilbertTensorLeftSlice a),
        hilbertTensorLeftSlice_apply, ContinuousLinearMap.adjoint_inner_right (L a), hL_apply]
      exact ContinuousLinearMap.adjoint_inner_right m (htmul a y) x
  have hd_mul_right : ∀ a y : E,
      d (L a y) = hilbertTensorMap (ContinuousLinearMap.id ℂ E) (L y) (d a) := fun a y => by
    rw [hL_apply, hm_frobR a y]
    let f₁ : HilbertTensor E E →L[ℂ] HilbertTensor E E :=
      (hilbertTensorMap (ContinuousLinearMap.id ℂ E) m).comp
        ((hilbertTensorAssoc E E E).toLinearIsometry.toContinuousLinearMap.comp
          (hilbertTensorRightSlice y))
    let f₂ : HilbertTensor E E →L[ℂ] HilbertTensor E E :=
      hilbertTensorMap (ContinuousLinearMap.id ℂ E) (L y)
    have hfeq : f₁ = f₂ := by
      refine hilbertTensor_ext_clm fun u v => ?_
      change hilbertTensorMap (ContinuousLinearMap.id ℂ E) m
          (hilbertTensorAssoc E E E (htmul (htmul u v) y)) =
        hilbertTensorMap (ContinuousLinearMap.id ℂ E) (L y) (htmul u v)
      rw [hilbertTensorAssoc_htmul, hilbertTensorMap_htmul, hilbertTensorMap_htmul]
      simp only [ContinuousLinearMap.id_apply]
      rw [hL_apply, hm_comm]
    exact DFunLike.congr_fun hfeq (d a)
  have hd_mul_left : ∀ a y : E,
      d (L a y) = hilbertTensorMap (L a) (ContinuousLinearMap.id ℂ E) (d y) := fun a y => by
    rw [hL_apply, hm_frobL a y]
    let f₁ : HilbertTensor E E →L[ℂ] HilbertTensor E E :=
      (hilbertTensorMap m (ContinuousLinearMap.id ℂ E)).comp
        ((hilbertTensorAssoc E E E).symm.toLinearIsometry.toContinuousLinearMap.comp
          (hilbertTensorLeftSlice a))
    let f₂ : HilbertTensor E E →L[ℂ] HilbertTensor E E :=
      hilbertTensorMap (L a) (ContinuousLinearMap.id ℂ E)
    have hfeq : f₁ = f₂ := by
      refine hilbertTensor_ext_clm fun u v => ?_
      change hilbertTensorMap m (ContinuousLinearMap.id ℂ E)
          ((hilbertTensorAssoc E E E).symm (htmul a (htmul u v))) =
        hilbertTensorMap (L a) (ContinuousLinearMap.id ℂ E) (htmul u v)
      rw [hilbertTensorAssoc_symm_htmul, hilbertTensorMap_htmul, hilbertTensorMap_htmul]
      simp only [ContinuousLinearMap.id_apply]
      rw [hL_apply]
    exact DFunLike.congr_fun hfeq (d y)
  have hLadj_mul : ∀ a b c : E, (L a).adjoint (L b c) = L c ((L a).adjoint b) := fun a b c => by
    refine ext_inner_left ℂ fun y => ?_
    rw [← hleftSlice_d, hd_mul_right b c, ContinuousLinearMap.adjoint_inner_right,
      hilbertTensorLeftSlice_apply, ← ContinuousLinearMap.adjoint_inner_left,
      hilbertTensorMap_adjoint, ContinuousLinearMap.adjoint_id, hilbertTensorMap_htmul,
      ContinuousLinearMap.id_apply, ← hilbertTensorLeftSlice_apply,
      ← ContinuousLinearMap.adjoint_inner_right, hleftSlice_d,
      ContinuousLinearMap.adjoint_inner_left]
  have hL_comm_op : ∀ a b c : E, L a (L b c) = L b (L a c) := fun a b c => by
    rw [← hL_assoc, hL_comm a b, hL_assoc]
  have hLadj_comm_L : ∀ a b c : E, (L a).adjoint (L b c) = L b ((L a).adjoint c) := fun a b c => by
    rw [hL_comm b c, hLadj_mul]
  have hLadj_comm_adj : ∀ a b c : E, (L a).adjoint ((L b).adjoint c) = (L b).adjoint ((L a).adjoint c) :=
    fun a b c => by
      refine ext_inner_left ℂ fun y => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
        hL_comm_op]
  have hL_normal : ∀ a x : E, ‖(L a).adjoint x‖ = ‖L a x‖ := fun a x => by
    have hinner : inner ℂ ((L a).adjoint x) ((L a).adjoint x) = inner ℂ (L a x) (L a x) := by
      rw [ContinuousLinearMap.adjoint_inner_left, ← hLadj_comm_L,
        ContinuousLinearMap.adjoint_inner_right]
    have hre := congrArg Complex.re hinner
    have h1 : Complex.re (inner ℂ ((L a).adjoint x) ((L a).adjoint x)) = ‖(L a).adjoint x‖ ^ 2 := by
      simp [sq, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) ((L a).adjoint x)]
    have h2 : Complex.re (inner ℂ (L a x) (L a x)) = ‖L a x‖ ^ 2 := by
      simp [sq, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (L a x)]
    rw [h1, h2] at hre
    nlinarith [norm_nonneg ((L a).adjoint x), norm_nonneg (L a x)]
  have hL_inj : ∀ x : E, L x = 0 → x = 0 := fun x hx => by
    have hdx : d x = 0 := by
      refine hilbertTensor_eq_zero_of_inner_htmul fun a b => ?_
      rw [← hilbertTensorLeftSlice_apply, ← ContinuousLinearMap.adjoint_inner_right, hleftSlice_d]
      have hLax : L a x = 0 := by rw [hL_comm, hx]; rfl
      have hLadx : (L a).adjoint x = 0 := by
        rw [← norm_eq_zero, hL_normal, hLax, norm_zero]
      rw [hLadx, inner_zero_right]
    have h1 := hm_special x
    change m (d x) = x at h1
    rw [hdx, map_zero] at h1
    exact h1.symm
  have hS_props : ∀ e ∈ S, ‖e‖ = 1 ∧ m (htmul e e) = e := by
    intro e ⟨hne, hde⟩
    have hnorm : ‖e‖ = 1 := by
      have h1 : ‖e‖ = ‖e‖ * ‖e‖ := by
        calc
          ‖e‖ = ‖d e‖ := (hd_norm e).symm
          _ = ‖htmul e e‖ := by rw [hde]
          _ = ‖e‖ * ‖e‖ := htmul_norm e e
      have hpos : 0 < ‖e‖ := norm_pos_iff.mpr hne
      nlinarith
    have hidem : m (htmul e e) = e := by
      rw [← hde]; exact hm_special e
    exact ⟨hnorm, hidem⟩
  have hS_orth : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → inner ℂ e₁ e₂ = 0 ∧ ‖e₁ - e₂‖ ^ 2 = 2 := by
    intro e₁ he₁ e₂ he₂ hne
    have hsq : inner ℂ e₁ e₂ = inner ℂ e₁ e₂ * inner ℂ e₁ e₂ := by
      calc
        inner ℂ e₁ e₂ = inner ℂ (d e₁) (d e₂) := (hd_inner e₁ e₂).symm
        _ = inner ℂ (htmul e₁ e₁) (htmul e₂ e₂) := by rw [he₁.2, he₂.2]
        _ = inner ℂ e₁ e₂ * inner ℂ e₁ e₂ := htmul_inner e₁ e₂ e₁ e₂
    have hor01 : inner ℂ e₁ e₂ = 0 ∨ inner ℂ e₁ e₂ = 1 := by
      have hfac : inner ℂ e₁ e₂ * (inner ℂ e₁ e₂ - 1) = 0 := by linear_combination -hsq
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    have h0 : inner ℂ e₁ e₂ = 0 := by
      rcases hor01 with h0 | h1
      · exact h0
      · exfalso
        have hsub : ‖e₁ - e₂‖ ^ 2 = 0 := by
          rw [@norm_sub_sq ℂ _ _ _ _ e₁ e₂, (hS_props e₁ he₁).1, (hS_props e₂ he₂).1, h1]
          norm_num
        exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub)))
    have hdist : ‖e₁ - e₂‖ ^ 2 = 2 := by
      rw [@norm_sub_sq ℂ _ _ _ _ e₁ e₂, (hS_props e₁ he₁).1, (hS_props e₂ he₂).1, h0]
      norm_num
    exact ⟨h0, hdist⟩
  have hLadj_S : ∀ e ∈ S, ∀ a : E, (L a).adjoint e = inner ℂ a e • e := fun e he a => by
    rw [← hleftSlice_d, he.2, hilbertTensorLeftSlice_adjoint_htmul]
  have hL_S : ∀ e ∈ S, ∀ a : E, L a e = inner ℂ e a • e := fun e he a => by
    have h1 : d (L a e) = htmul e (L a e) := by
      rw [hL_comm a e, hd_mul_right e a, he.2, hilbertTensorMap_htmul,
        ContinuousLinearMap.id_apply, hL_comm a e]
    have h2 : d (L a e) = htmul (L a e) e := by
      rw [hd_mul_left a e, he.2, hilbertTensorMap_htmul, ContinuousLinearMap.id_apply]
    have heq : htmul e (L a e) = htmul (L a e) e := h1.symm.trans h2
    have hslice := congrArg (hilbertTensorLeftSlice e).adjoint heq
    rw [hilbertTensorLeftSlice_adjoint_htmul, hilbertTensorLeftSlice_adjoint_htmul] at hslice
    have hee : inner ℂ e e = 1 := by
      rw [inner_self_eq_norm_sq_to_K, (hS_props e he).1]; simp
    rw [hee, one_smul] at hslice
    have hcoef : inner ℂ e (L a e) = inner ℂ e a := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hLadj_S e he a, inner_smul_left, hee,
        mul_one, inner_conj_symm]
    rwa [hcoef] at hslice
  refine ⟨?_, hS_props, hS_orth⟩
  let K : Submodule ℂ E := (Submodule.span ℂ S)ᗮ
  have hK_inv : ∀ a : E, ∀ x ∈ K, L a x ∈ K ∧ (L a).adjoint x ∈ K := fun a x hx => by
    have hmem_orth : ∀ v : E, (∀ e ∈ S, inner ℂ e v = 0) → v ∈ K := fun v hv => by
      rw [Submodule.mem_orthogonal]
      intro u hu
      exact Submodule.span_induction (p := fun u _ => inner ℂ u v = 0)
        (fun e he => hv e he) (by simp)
        (fun y z _ _ hy hz => by rw [inner_add_left, hy, hz, add_zero])
        (fun c y _ hy => by rw [inner_smul_left, hy, mul_zero]) hu
    rw [Submodule.mem_orthogonal] at hx
    refine ⟨hmem_orth _ fun e he => ?_, hmem_orth _ fun e he => ?_⟩
    · rw [← ContinuousLinearMap.adjoint_inner_left, hLadj_S e he a, inner_smul_left,
        hx e (Submodule.subset_span he), mul_zero]
    · rw [ContinuousLinearMap.adjoint_inner_right, hL_S e he a, inner_smul_left,
        hx e (Submodule.subset_span he), mul_zero]
  by_contra hK_ne
  obtain ⟨x, hxK, hxne⟩ : ∃ x ∈ K, x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hK_ne
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    exact hall y hy
  let p : E := (L x).adjoint x
  have hpK : p ∈ K := (hK_inv x x hxK).2
  let T : E →L[ℂ] E := (L x).adjoint.comp (L x)
  have hT_eq_Lp : T = L p := by
    ext y
    change (L x).adjoint (L x y) = L ((L x).adjoint x) y
    rw [hLadj_mul, hL_comm]
  have hT_SA : T.adjoint = T := by
    dsimp [T]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hT_Pos : ∀ y : E, 0 ≤ Complex.re (inner ℂ y (T y)) := fun y => by
    change 0 ≤ Complex.re (inner ℂ y ((L x).adjoint (L x y)))
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hT_Ne : T ≠ 0 := by
    intro h0
    have hLx0 : L x = 0 := by
      ext y
      have hty : inner ℂ y (T y) = 0 := by rw [h0]; simp
      change inner ℂ y ((L x).adjoint (L x y)) = 0 at hty
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_zero] at hty
      exact hty
    exact hxne (hL_inj x hLx0)
  have hT_HS : ∀ (n : ℕ) (u : Fin n → E), Orthonormal ℂ u →
      ∑ i : Fin n, ‖T (u i)‖ ^ 2 ≤ ‖p‖ ^ 2 := fun n u hu => by
    rw [hT_eq_Lp]
    calc
      ∑ i : Fin n, ‖L p (u i)‖ ^ 2
        = ∑ i : Fin n, ‖L (u i) p‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => by rw [hL_comm]
      _ = ∑ i : Fin n, ‖(L (u i)).adjoint p‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => by rw [hL_normal]
      _ = ∑ i : Fin n, ‖(hilbertTensorLeftSlice (u i)).adjoint (d p)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => by rw [hleftSlice_d]
      _ ≤ ‖d p‖ ^ 2 := sum_norm_leftSlice_adjoint_sq_le u hu (d p)
      _ = ‖p‖ ^ 2 := by rw [hd_norm]
  obtain ⟨hMpos, ⟨w₀, hw₀ne, hw₀eq⟩, hEMfin⟩ :=
    exists_pos_eigenvalue_of_hilbertSchmidt T hT_SA hT_Pos (‖p‖ ^ 2) hT_HS hT_Ne
  let M : ℝ := ‖T‖
  let EM : Submodule ℂ E := LinearMap.ker (T.toLinearMap - (M : ℂ) • LinearMap.id)
  have hEM_le_K : EM ≤ K := by
    intro w hw
    have hTw : T w = (M : ℂ) • w := sub_eq_zero.mp hw
    have hMne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMpos.ne'
    have hw_eq : w = (M : ℂ)⁻¹ • L w p := by
      rw [hL_comm w p, ← hT_eq_Lp, hTw, smul_smul, inv_mul_cancel₀ hMne, one_smul]
    rw [hw_eq]
    exact K.smul_mem _ (hK_inv w p hpK).1
  have hEM_inv : ∀ a : E, ∀ v ∈ EM, L a v ∈ EM ∧ (L a).adjoint v ∈ EM := fun a v hv => by
    have hTv : T v = (M : ℂ) • v := sub_eq_zero.mp hv
    have hTL : ∀ y : E, T (L a y) = L a (T y) := fun y => by
      rw [hT_eq_Lp, hL_comm_op]
    have hTLadj : ∀ y : E, T ((L a).adjoint y) = (L a).adjoint (T y) := fun y => by
      rw [hT_eq_Lp, ← hLadj_comm_L]
    refine ⟨?_, ?_⟩
    · change T (L a v) - (M : ℂ) • L a v = 0
      rw [hTL, hTv, map_smul, sub_self]
    · change T ((L a).adjoint v) - (M : ℂ) • (L a).adjoint v = 0
      rw [hTLadj, hTv, map_smul, sub_self]
  have hEM_ne : EM ≠ ⊥ := by
    intro hbot
    have hw0mem : w₀ ∈ EM := sub_eq_zero.mpr hw₀eq
    rw [hbot, Submodule.mem_bot] at hw0mem
    exact hw₀ne hw0mem
  let Pinv : ℕ → Prop := fun k =>
    ∃ V : Submodule ℂ E, V ≤ EM ∧ V ≠ ⊥ ∧
      (∀ a : E, ∀ v ∈ V, L a v ∈ V ∧ (L a).adjoint v ∈ V) ∧
      Module.finrank ℂ V = k
  have hexP : ∃ k, Pinv k := ⟨Module.finrank ℂ EM, EM, le_rfl, hEM_ne, hEM_inv, rfl⟩
  let k₀ : ℕ := Nat.find hexP
  obtain ⟨V, hV_le_EM, hV_ne, hV_inv, hV_dim⟩ := Nat.find_spec hexP
  have _ : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le hV_le_EM
  have hV_min : ∀ W : Submodule ℂ E, W ≤ V → W ≠ ⊥ →
      (∀ a : E, ∀ v ∈ W, L a v ∈ W ∧ (L a).adjoint v ∈ W) → W = V := fun W hWV hWne hWinv => by
    have _ : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (hWV.trans hV_le_EM)
    have hge : k₀ ≤ Module.finrank ℂ W :=
      Nat.find_min' hexP ⟨W, hWV.trans hV_le_EM, hWne, hWinv, rfl⟩
    have hle : Module.finrank ℂ W ≤ Module.finrank ℂ V := Submodule.finrank_mono hWV
    have heq_dim : Module.finrank ℂ W = Module.finrank ℂ V := le_antisymm hle (hV_dim ▸ hge)
    exact Submodule.eq_of_le_of_finrank_eq hWV heq_dim
  have hV_dim_pos : 0 < Module.finrank ℂ V := by
    by_contra h0
    have hdim0 : Module.finrank ℂ V = 0 := Nat.eq_zero_of_not_pos h0
    have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hdim0
    exact hV_ne hbot
  have hSA_scalar : ∀ (R : E →L[ℂ] E), R.adjoint = R →
      (∀ v ∈ V, R v ∈ V) →
      (∀ a : E, ∀ y : E, R (L a y) = L a (R y) ∧ R ((L a).adjoint y) = (L a).adjoint (R y)) →
      ∃ r : ℝ, ∀ v ∈ V, R v = (r : ℂ) • v := fun R hRSA hRV hRcomm => by
    let RV : V →ₗ[ℂ] V := R.toLinearMap.restrict hRV
    have hsymm : RV.IsSymmetric := fun x y => by
      change inner ℂ (R x) (y : E) = inner ℂ (x : E) (R y)
      rw [← ContinuousLinearMap.adjoint_inner_right, hRSA]
    let r : ℝ := hsymm.eigenvalues rfl ⟨0, hV_dim_pos⟩
    let v₁ : V := hsymm.eigenvectorBasis rfl ⟨0, hV_dim_pos⟩
    have hv₁ := hsymm.hasEigenvector_eigenvectorBasis rfl ⟨0, hV_dim_pos⟩
    have hv₁_eq : R v₁ = (r : ℂ) • (v₁ : E) := by
      have h1 := Module.End.mem_eigenspace_iff.mp hv₁.1
      exact congrArg Subtype.val h1
    have hv₁_ne : (v₁ : E) ≠ 0 := fun h0 => hv₁.2 (Subtype.ext h0)
    let W : Submodule ℂ E := V ⊓ LinearMap.ker (R.toLinearMap - (r : ℂ) • LinearMap.id)
    have hW_le : W ≤ V := inf_le_left
    have hW_ne : W ≠ ⊥ := by
      intro hbot
      have hmem : (v₁ : E) ∈ W := ⟨v₁.2, sub_eq_zero.mpr hv₁_eq⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hv₁_ne hmem
    have hW_inv : ∀ a : E, ∀ v ∈ W, L a v ∈ W ∧ (L a).adjoint v ∈ W := fun a v ⟨hvV, hvR⟩ => by
      have hRv : R v = (r : ℂ) • v := sub_eq_zero.mp hvR
      refine ⟨⟨(hV_inv a v hvV).1, ?_⟩, ⟨(hV_inv a v hvV).2, ?_⟩⟩
      · change R (L a v) - (r : ℂ) • L a v = 0
        rw [(hRcomm a v).1, hRv, map_smul, sub_self]
      · change R ((L a).adjoint v) - (r : ℂ) • (L a).adjoint v = 0
        rw [(hRcomm a v).2, hRv, map_smul, sub_self]
    have hWV : W = V := hV_min W hW_le hW_ne hW_inv
    refine ⟨r, fun v hv => ?_⟩
    rw [← hWV] at hv
    exact sub_eq_zero.mp hv.2
  have hL_scalar : ∀ a : E, ∃ c : ℂ, ∀ v ∈ V, L a v = c • v := fun a => by
    let R₁ : E →L[ℂ] E := (2⁻¹ : ℂ) • (L a + (L a).adjoint)
    let R₂ : E →L[ℂ] E := (-(Complex.I / 2)) • (L a - (L a).adjoint)
    have hR₁_SA : R₁.adjoint = R₁ := by
      dsimp [R₁]
      rw [map_smulₛₗ, map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]
      congr 1
      simp [map_ofNat]
    have hR₂_SA : R₂.adjoint = R₂ := by
      dsimp [R₂]
      rw [map_smulₛₗ, map_sub, ContinuousLinearMap.adjoint_adjoint]
      have hconj : starRingEnd ℂ (-(Complex.I / 2)) = Complex.I / 2 := by
        simp [map_div₀, map_ofNat]
        ring
      rw [hconj]
      ext y
      simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply]
      rw [neg_smul, ← smul_neg, neg_sub]
    have hR₁_V : ∀ v ∈ V, R₁ v ∈ V := fun v hv =>
      V.smul_mem _ (V.add_mem (hV_inv a v hv).1 (hV_inv a v hv).2)
    have hR₂_V : ∀ v ∈ V, R₂ v ∈ V := fun v hv =>
      V.smul_mem _ (V.sub_mem (hV_inv a v hv).1 (hV_inv a v hv).2)
    have hR₁_comm : ∀ b y : E, R₁ (L b y) = L b (R₁ y) ∧ R₁ ((L b).adjoint y) = (L b).adjoint (R₁ y) :=
      fun b y => by
        dsimp [R₁]
        simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, map_smul,
          map_add]
        exact ⟨by rw [hL_comm_op, hLadj_comm_L], by rw [← hLadj_comm_L, hLadj_comm_adj]⟩
    have hR₂_comm : ∀ b y : E, R₂ (L b y) = L b (R₂ y) ∧ R₂ ((L b).adjoint y) = (L b).adjoint (R₂ y) :=
      fun b y => by
        dsimp [R₂]
        simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, map_smul,
          map_sub]
        exact ⟨by rw [hL_comm_op, hLadj_comm_L], by rw [← hLadj_comm_L, hLadj_comm_adj]⟩
    obtain ⟨r₁, hr₁⟩ := hSA_scalar R₁ hR₁_SA hR₁_V hR₁_comm
    obtain ⟨r₂, hr₂⟩ := hSA_scalar R₂ hR₂_SA hR₂_V hR₂_comm
    refine ⟨(r₁ : ℂ) + Complex.I * (r₂ : ℂ), fun v hv => ?_⟩
    have hdecomp : L a v = R₁ v + Complex.I • R₂ v := by
      dsimp [R₁, R₂]
      simp only [FunLike.coe_smul, FunLike.coe_add, FunLike.coe_sub, Pi.smul_apply, Pi.add_apply,
        Pi.sub_apply, smul_add, smul_sub, smul_smul]
      have hc1 : Complex.I * -(Complex.I / 2) = (2⁻¹ : ℂ) := by
        rw [mul_neg, ← mul_div_assoc, Complex.I_mul_I]; ring
      rw [hc1]
      module
    rw [hdecomp, hr₁ v hv, hr₂ v hv, smul_smul, add_smul]
  choose c hc using hL_scalar
  obtain ⟨v₀, hv₀V, hv₀ne⟩ : ∃ v ∈ V, v ≠ 0 := by
    by_contra hall; push Not at hall
    apply hV_ne; rw [eq_bot_iff]; intro y hy; rw [Submodule.mem_bot]; exact hall y hy
  have hcv₀ : c v₀ ≠ 0 := by
    intro h0
    have hLv0 : L v₀ v₀ = 0 := by rw [hc v₀ v₀ hv₀V, h0, zero_smul]
    have hLadjv0 : (L v₀).adjoint v₀ = 0 := by
      rw [← norm_eq_zero, hL_normal, hLv0, norm_zero]
    have hLv0_op : L v₀ = 0 := by
      ext y
      have h1 : inner ℂ (L v₀ y) (L v₀ y) = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hLadj_mul, hLadjv0, hL_comm, hL_apply,
          htmul_zero_left, map_zero, inner_zero_right]
      exact inner_self_eq_zero.mp h1
    exact hv₀ne (hL_inj v₀ hLv0_op)
  let e : E := (c v₀)⁻¹ • v₀
  have heV : e ∈ V := V.smul_mem _ hv₀V
  have heK : e ∈ K := hEM_le_K (hV_le_EM heV)
  have he_ne : e ≠ 0 := smul_ne_zero (inv_ne_zero hcv₀) hv₀ne
  have he_mul : L e e = e := by
    have h1 : L e e = (c v₀)⁻¹ • (L v₀ e) := by
      rw [hL_comm e e, hL_apply]
      change m (htmul ((c v₀)⁻¹ • v₀) e) = (c v₀)⁻¹ • m (htmul v₀ e)
      rw [htmul_smul_left, map_smul]
    rw [h1, hc v₀ e heV, smul_smul, inv_mul_cancel₀ hcv₀, one_smul]
  have he_adj : (L e).adjoint e = e := by
    have hsub : ‖(L e).adjoint e - e‖ ^ 2 = 0 := by
      rw [@norm_sub_sq ℂ _ _ _ _ ((L e).adjoint e) e, hL_normal, he_mul,
        ContinuousLinearMap.adjoint_inner_left, he_mul, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))
  have hc_formula : ∀ a : E, c a * ((‖e‖ ^ 2 : ℝ) : ℂ) = inner ℂ e a := fun a => by
    have h1 : inner ℂ e (c a • e) = c a * ((‖e‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [Complex.ofReal_pow]
    calc
      c a * ((‖e‖ ^ 2 : ℝ) : ℂ) = inner ℂ e (c a • e) := h1.symm
      _ = inner ℂ e (L a e) := by rw [hc a e heV]
      _ = inner ℂ e (L e a) := by rw [hL_comm]
      _ = inner ℂ ((L e).adjoint e) a := by rw [ContinuousLinearMap.adjoint_inner_left]
      _ = inner ℂ e a := by rw [he_adj]
  have hde_scaled : d e = (((‖e‖ ^ 2 : ℝ) : ℂ)⁻¹) • htmul e e := by
    have hnorm_pos : (0 : ℝ) < ‖e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he_ne)
    have hnorm_ne : ((‖e‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    apply sub_eq_zero.mp
    refine hilbertTensor_eq_zero_of_inner_htmul fun a b => ?_
    rw [inner_sub_right]
    have h1 : inner ℂ (d e) (htmul a b) =
        inner ℂ ((((‖e‖ ^ 2 : ℝ) : ℂ)⁻¹) • htmul e e) (htmul a b) := by
      have hLHS : inner ℂ (d e) (htmul a b) = c a * (c b * ((‖e‖ ^ 2 : ℝ) : ℂ)) := by
        calc
          inner ℂ (d e) (htmul a b)
            = inner ℂ e (m (htmul a b)) := by dsimp [d]; rw [ContinuousLinearMap.adjoint_inner_left]
          _ = inner ℂ ((L e).adjoint e) (L a b) := by rw [he_adj, hL_apply]
          _ = inner ℂ e (L e (L a b)) := by rw [ContinuousLinearMap.adjoint_inner_left]
          _ = inner ℂ e (L a (L b e)) := by rw [hL_comm e (L a b), hL_assoc, hL_comm b e]
          _ = inner ℂ e (c b • (c a • e)) := by rw [hc b e heV, map_smul, hc a e heV]
          _ = c b * (c a * inner ℂ e e) := by rw [inner_smul_right, inner_smul_right]
          _ = c a * (c b * ((‖e‖ ^ 2 : ℝ) : ℂ)) := by
              rw [inner_self_eq_norm_sq_to_K]
              have hcast : (RCLike.ofReal ‖e‖ : ℂ) ^ 2 = ((‖e‖ ^ 2 : ℝ) : ℂ) := by
                simp [Complex.ofReal_pow]
              rw [hcast]
              ring
      have hRHS : inner ℂ ((((‖e‖ ^ 2 : ℝ) : ℂ)⁻¹) • htmul e e) (htmul a b) =
          (((‖e‖ ^ 2 : ℝ) : ℂ)⁻¹) * inner ℂ e a * inner ℂ e b := by
        rw [inner_smul_left, htmul_inner, map_inv₀, Complex.conj_ofReal, mul_assoc]
      rw [hLHS, hRHS, ← hc_formula a, ← hc_formula b]
      have hinv : (((‖e‖ ^ 2 : ℝ) : ℂ)⁻¹) * ((‖e‖ ^ 2 : ℝ) : ℂ) = 1 := inv_mul_cancel₀ hnorm_ne
      calc
        c a * (c b * ((‖e‖ ^ 2 : ℝ) : ℂ))
          = 1 * (c a * (c b * ((‖e‖ ^ 2 : ℝ) : ℂ))) := (one_mul _).symm
        _ = ((((‖e‖ ^ 2 : ℝ) : ℂ)⁻¹) * ((‖e‖ ^ 2 : ℝ) : ℂ)) * (c a * (c b * ((‖e‖ ^ 2 : ℝ) : ℂ))) := by
            rw [hinv]
        _ = (((‖e‖ ^ 2 : ℝ) : ℂ)⁻¹) * (c a * ((‖e‖ ^ 2 : ℝ) : ℂ)) * (c b * ((‖e‖ ^ 2 : ℝ) : ℂ)) := by
            ring
    have h2 := congrArg (starRingEnd ℂ) h1
    rw [inner_conj_symm, inner_conj_symm] at h2
    exact sub_eq_zero.mpr h2
  have he_norm1 : ‖e‖ = 1 := by
    calc
      ‖e‖ = ‖d e‖ := (hd_norm e).symm
      _ = ‖((((‖e‖ ^ 2 : ℝ) : ℂ)⁻¹)) • htmul e e‖ := by rw [hde_scaled]
      _ = (‖e‖ ^ 2)⁻¹ * (‖e‖ * ‖e‖) := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), htmul_norm]
      _ = (‖e‖ ^ 2)⁻¹ * ‖e‖ ^ 2 := by rw [sq]
      _ = 1 := inv_mul_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr he_ne)).ne'
  have heS : e ∈ S := by
    refine ⟨he_ne, ?_⟩
    change d e = htmul e e
    rw [hde_scaled, he_norm1]
    simp
  rw [Submodule.mem_orthogonal] at heK
  have hzero : inner ℂ e e = 0 := heK e (Submodule.subset_span heS)
  exact he_ne (inner_self_eq_zero.mp hzero)

/-- Copying analysis: if `(A, μ)` is a jointly epimorphic special commutative dagger Frobenius
semigroup in `Rep(G)`, then there exists an open subgroup-set `H₀` (containing `1`) of `G` that
acts trivially on every strongly continuous unitary representation `Y` of `G`. -/
lemma exists_open_trivial_nhd_of_hasJointlyEpiFrobenius {G : Type u}
    [Group G] [TopologicalSpace G]
    (hJ : HasJointlyEpiFrobenius (RepCat G)) :
    ∃ H₀ : Set G, IsOpen H₀ ∧ (1 : G) ∈ H₀ ∧
      ∀ (Y : UnitaryRep G) (g : G), g ∈ H₀ → ∀ y : Y.H, Y.act g y = y := by
  dsimp only [HasJointlyEpiFrobenius, RepCat] at hJ
  rcases hJ with ⟨A, μ, hFrob, hEpi⟩
  let m : HilbertTensor A.H A.H →L[ℂ] A.H := μ.toCLM
  let d : A.H →L[ℂ] HilbertTensor A.H A.H := m.adjoint
  have hm_comm : ∀ x y : A.H, m (htmul y x) = m (htmul x y) := fun x y => by
    have h := congrArg (fun k : A ⊗ A ⟶ A => k.toCLM (rtmul x y)) hFrob.comm
    rw [toCLM_comp_apply, toCLM_braiding_hom_rtmul] at h
    exact h
  have hm_assoc : ∀ x y z : A.H,
      m (htmul (m (htmul x y)) z) = m (htmul x (m (htmul y z))) := fun x y z => by
    have h := congrArg (fun k : (A ⊗ A) ⊗ A ⟶ A => k.toCLM (rtmul (rtmul x y) z)) hFrob.assoc
    rw [toCLM_comp_apply, toCLM_whiskerRight_rtmul, toCLM_comp_apply, toCLM_comp_apply,
      toCLM_associator_hom_rtmul, toCLM_whiskerLeft_rtmul] at h
    exact h
  have hm_special : ∀ x : A.H, m (m.adjoint x) = x := fun x => by
    have h := congrArg (fun k : A ⟶ A => k.toCLM x) hFrob.special
    rw [toCLM_comp_apply, toCLM_dagger_apply, toCLM_id_apply] at h
    exact h
  have hm_frobL : ∀ x y : A.H, m.adjoint (m (htmul x y)) =
      hilbertTensorMap m (ContinuousLinearMap.id ℂ A.H)
        ((hilbertTensorAssoc A.H A.H A.H).symm (htmul x (m.adjoint y))) := fun x y => by
    have h := congrArg (fun k : A ⊗ A ⟶ A ⊗ A => k.toCLM (rtmul x y)) hFrob.frobL
    rw [toCLM_comp_apply, toCLM_dagger_apply, toCLM_comp_apply, toCLM_comp_apply,
      toCLM_whiskerLeft_rtmul, toCLM_dagger_apply] at h
    exact h
  have hm_frobR : ∀ x y : A.H, m.adjoint (m (htmul x y)) =
      hilbertTensorMap (ContinuousLinearMap.id ℂ A.H) m
        (hilbertTensorAssoc A.H A.H A.H (htmul (m.adjoint x) y)) := fun x y => by
    have h := congrArg (fun k : A ⊗ A ⟶ A ⊗ A => k.toCLM (rtmul x y)) hFrob.frobR
    rw [toCLM_comp_apply, toCLM_dagger_apply, toCLM_comp_apply, toCLM_comp_apply,
      toCLM_whiskerRight_rtmul, toCLM_dagger_apply] at h
    exact h
  obtain ⟨hS_span, hS_props, hS_orth⟩ :=
    frobenius_copyable_dense_span m hm_comm hm_assoc hm_special hm_frobL hm_frobR
  let S : Set A.H := {e : A.H | e ≠ 0 ∧ m.adjoint e = htmul e e}
  have hS_nonempty : S.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    have hspan_bot : Submodule.span ℂ S = ⊥ := by rw [hEmpty, Submodule.span_empty]
    have htop_bot : (⊤ : Submodule ℂ A.H) = ⊥ := by
      calc
        (⊤ : Submodule ℂ A.H) = (⊥ : Submodule ℂ A.H)ᗮ := Submodule.bot_orthogonal_eq_top.symm
        _ = (Submodule.span ℂ S)ᗮ := by rw [hspan_bot]
        _ = ⊥ := hS_span
    rcases hFrob.nonzero with ⟨f, g, hfg⟩
    apply hfg
    apply unitaryRepHom_ext
    ext x
    have hfx : f.toCLM x ∈ (⊥ : Submodule ℂ A.H) := by rw [← htop_bot]; trivial
    have hgx : g.toCLM x ∈ (⊥ : Submodule ℂ A.H) := by rw [← htop_bot]; trivial
    rw [Submodule.mem_bot] at hfx hgx
    rw [hfx, hgx]
  obtain ⟨e₀, he₀⟩ := hS_nonempty
  have hG_S : ∀ (g : G) (s : A.H), s ∈ S → A.act g s ∈ S := fun g s hs => by
    refine ⟨fun h0 => hs.1 (by simpa using congrArg (A.act g).symm h0), ?_⟩
    have heqv := (DaggerCategory.dagger μ).equivariant g s
    rw [toCLM_dagger_apply, toCLM_dagger_apply] at heqv
    change m.adjoint (A.act g s) = hilbertTensorCongr (A.act g) (A.act g) (m.adjoint s) at heqv
    rw [heqv, hs.2, hilbertTensorCongr_htmul]
  let H₀ : Set G := {g : G | A.act g e₀ = e₀}
  have hH₀_open : IsOpen H₀ := by
    have heq : H₀ = (fun g : G => A.act g e₀) ⁻¹' Metric.ball e₀ 1 := by
      ext g
      simp only [H₀, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
      constructor
      · intro h; rw [h, sub_self, norm_zero]; exact zero_lt_one
      · intro hlt
        by_contra hne
        have h2 := (hS_orth (A.act g e₀) (hG_S g e₀ he₀) e₀ he₀ hne).2
        nlinarith [norm_nonneg (A.act g e₀ - e₀)]
    rw [heq]
    exact Metric.isOpen_ball.preimage (A.stronglyContinuous e₀)
  have hH₀_one : (1 : G) ∈ H₀ := A.act_one e₀
  refine ⟨H₀, hH₀_open, hH₀_one, ?_⟩
  intro Y
  let Gen : Set (A ⊗ Y).H :=
    {w | ∃ s ∈ S, ∃ y : Y.H, (∀ g : G, A.act g s = s → Y.act g y = y) ∧ w = rtmul s y}
  let M : Submodule ℂ (A ⊗ Y).H := (Submodule.span ℂ Gen).topologicalClosure
  have hM_closed : IsClosed (M : Set (A ⊗ Y).H) :=
    Submodule.isClosed_topologicalClosure _
  have _ : CompleteSpace M := hM_closed.completeSpace_coe
  have hG_Gen : ∀ (g : G) (w : (A ⊗ Y).H), w ∈ Gen → (A ⊗ Y).act g w ∈ Gen := by
    rintro g _ ⟨s, hs, y, hy, rfl⟩
    refine ⟨A.act g s, hG_S g s hs, Y.act g y, ?_, ?_⟩
    · intro h hh
      have hconj : A.act (g⁻¹ * h * g) s = s := by
        rw [A.act_mul, A.act_mul, hh, ← A.act_mul, inv_mul_cancel, A.act_one]
      have hyc := hy (g⁻¹ * h * g) hconj
      rw [Y.act_mul, Y.act_mul] at hyc
      have hact := congrArg (Y.act g) hyc
      rw [← Y.act_mul, mul_inv_cancel, Y.act_one] at hact
      exact hact
    · change hilbertTensorCongr (A.act g) (Y.act g) (htmul s y) = htmul (A.act g s) (Y.act g y)
      exact hilbertTensorCongr_htmul (A.act g) (Y.act g) s y
  have hG_M : ∀ (g : G) (w : (A ⊗ Y).H), w ∈ M → (A ⊗ Y).act g w ∈ M := fun g => by
    have hspan_le : Submodule.span ℂ Gen ≤
        M.comap ((A ⊗ Y).act g).toLinearIsometry.toLinearMap := by
      rw [Submodule.span_le]
      intro w hw
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span (hG_Gen g w hw))
    have hcl_closed : IsClosed ((M.comap ((A ⊗ Y).act g).toLinearIsometry.toLinearMap :
        Submodule ℂ (A ⊗ Y).H) : Set (A ⊗ Y).H) :=
      hM_closed.preimage ((A ⊗ Y).act g).continuous
    have hle := (Submodule.span ℂ Gen).topologicalClosure_minimal hspan_le hcl_closed
    intro w hw
    exact hle hw
  let PM : A ⊗ Y ⟶ A ⊗ Y :=
    { toCLM := M.starProjection
      equivariant := fun g w => by
        let U := (A ⊗ Y).act g
        let Uinv := (A ⊗ Y).act g⁻¹
        have hUUinv : ∀ z, U (Uinv z) = z := fun z => by
          dsimp [U, Uinv]; rw [← (A ⊗ Y).act_mul, mul_inv_cancel, (A ⊗ Y).act_one]
        have hp_mem : M.starProjection w ∈ M := M.starProjection_apply_mem w
        have hq_orth : w - M.starProjection w ∈ Mᗮ := M.sub_starProjection_mem_orthogonal w
        have hUp_mem : U (M.starProjection w) ∈ M := hG_M g _ hp_mem
        have hUq_orth : U w - U (M.starProjection w) ∈ Mᗮ := by
          rw [← map_sub, Submodule.mem_orthogonal]
          intro u hu
          have h1 : inner ℂ u (U (w - M.starProjection w)) =
              inner ℂ (Uinv u) (w - M.starProjection w) := by
            calc
              inner ℂ u (U (w - M.starProjection w))
                = inner ℂ (U (Uinv u)) (U (w - M.starProjection w)) := by rw [hUUinv]
              _ = inner ℂ (Uinv u) (w - M.starProjection w) := U.inner_map_map _ _
          rw [h1]
          exact (Submodule.mem_orthogonal M _).mp hq_orth (Uinv u) (hG_M g⁻¹ u hu)
        exact Submodule.eq_starProjection_of_mem_orthogonal hUp_mem hUq_orth }
  have hPM_eq_id : PM = 𝟙 (A ⊗ Y) := by
    refine hEpi Y (A ⊗ Y) PM (𝟙 (A ⊗ Y)) fun T hT => ?_
    refine unitaryRepHom_ext_dense hS_span fun s hs => ?_
    rw [toCLM_comp_apply, toCLM_comp_apply, toCLM_id_apply]
    change M.starProjection (T.toCLM s) = T.toCLM s
    rw [Submodule.starProjection_eq_self_iff]
    let ts : HilbertTensor A.H Y.H := T.toCLM s
    let y_s : Y.H := (hilbertTensorLeftSlice s).adjoint ts
    have hTs_eq : ts = htmul s y_s := by
      apply sub_eq_zero.mp
      refine hilbertTensor_eq_zero_of_inner_dense_left hS_span fun s' hs' v => ?_
      rw [inner_sub_right]
      by_cases hss : s' = s
      · subst hss
        have h1 : inner ℂ (htmul s' v) (htmul s' y_s) = inner ℂ (htmul s' v) ts := by
          rw [htmul_inner, inner_self_eq_norm_sq_to_K, (hS_props s' hs').1]
          simp only [map_one, one_pow, one_mul]
          dsimp [y_s]
          rw [ContinuousLinearMap.adjoint_inner_right, hilbertTensorLeftSlice_apply]
        rw [h1, sub_self]
      · have h0_right : inner ℂ (htmul s' v) (htmul s y_s) = 0 := by
          rw [htmul_inner, (hS_orth s' hs' s hs hss).1, zero_mul]
        have h0_left : inner ℂ (htmul s' v) ts = 0 := by
          have hcopy := congrArg (fun k : A ⟶ A ⊗ A ⊗ Y => k.toCLM s) hT
          rw [toCLM_comp_apply, toCLM_comp_apply, toCLM_comp_apply, toCLM_dagger_apply] at hcopy
          have hRHS : (A ◁ T).toCLM (μ.toCLM.adjoint s) = rtmul s (T.toCLM s) := by
            have hds : (μ.toCLM.adjoint s : (A ⊗ A).H) = rtmul s s := hs.2
            rw [hds, toCLM_whiskerLeft_rtmul]
          rw [hRHS] at hcopy
          have hinner := congrArg (fun z : HilbertTensor A.H (HilbertTensor A.H Y.H) =>
            inner ℂ (htmul s' (htmul s' v)) z) hcopy
          have hR0 : inner ℂ (htmul s' (htmul s' v)) (htmul s ts) = 0 := by
            rw [htmul_inner, (hS_orth s' hs' s hs hss).1, zero_mul]
          change inner ℂ (htmul s' (htmul s' v))
              ((α_ A A Y).hom.toCLM (((DaggerCategory.dagger μ) ▷ Y).toCLM (T.toCLM s))) =
            inner ℂ (htmul s' (htmul s' v)) (htmul s ts) at hinner
          rw [hR0] at hinner
          have hL : inner ℂ (htmul s' (htmul s' v))
              ((α_ A A Y).hom.toCLM (((DaggerCategory.dagger μ) ▷ Y).toCLM (T.toCLM s))) =
              inner ℂ (htmul s' v) ts := by
            calc
              inner ℂ (htmul s' (htmul s' v))
                  ((α_ A A Y).hom.toCLM (((DaggerCategory.dagger μ) ▷ Y).toCLM (T.toCLM s)))
                = inner ℂ (hilbertTensorAssoc A.H A.H Y.H
                    ((hilbertTensorAssoc A.H A.H Y.H).symm (htmul s' (htmul s' v))))
                    (hilbertTensorAssoc A.H A.H Y.H
                      (((DaggerCategory.dagger μ) ▷ Y).toCLM (T.toCLM s))) := by
                    rw [LinearIsometryEquiv.apply_symm_apply]; rfl
              _ = inner ℂ ((hilbertTensorAssoc A.H A.H Y.H).symm (htmul s' (htmul s' v)))
                    (((DaggerCategory.dagger μ) ▷ Y).toCLM (T.toCLM s)) :=
                    (hilbertTensorAssoc A.H A.H Y.H).inner_map_map _ _
              _ = inner ℂ (htmul (htmul s' s') v)
                    (hilbertTensorMap m.adjoint (ContinuousLinearMap.id ℂ Y.H) ts) := by
                    rw [hilbertTensorAssoc_symm_htmul]; rfl
              _ = inner ℂ ((hilbertTensorMap m.adjoint (ContinuousLinearMap.id ℂ Y.H)).adjoint
                    (htmul (htmul s' s') v)) ts :=
                    (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
              _ = inner ℂ (hilbertTensorMap m (ContinuousLinearMap.id ℂ Y.H)
                    (htmul (htmul s' s') v)) ts := by
                    rw [hilbertTensorMap_adjoint, ContinuousLinearMap.adjoint_adjoint,
                      ContinuousLinearMap.adjoint_id]
              _ = inner ℂ (htmul (m (htmul s' s')) v) ts := by
                    rw [hilbertTensorMap_htmul, ContinuousLinearMap.id_apply]
              _ = inner ℂ (htmul s' v) ts := by rw [(hS_props s' hs').2]
          rw [hL] at hinner
          exact hinner
        rw [h0_left, h0_right, sub_self]
    have hys_stab : ∀ g : G, A.act g s = s → Y.act g y_s = y_s := fun g hg => by
      have heq : htmul s (Y.act g y_s) = htmul s y_s := by
        have hstep1 : hilbertTensorCongr (A.act g) (Y.act g) ts = ts := by
          have h1 : (A ⊗ Y).act g (T.toCLM s) = T.toCLM (A.act g s) := (T.equivariant g s).symm
          rw [hg] at h1
          exact h1
        calc
          htmul s (Y.act g y_s) = htmul (A.act g s) (Y.act g y_s) := by rw [hg]
          _ = hilbertTensorCongr (A.act g) (Y.act g) (htmul s y_s) :=
              (hilbertTensorCongr_htmul (A.act g) (Y.act g) s y_s).symm
          _ = hilbertTensorCongr (A.act g) (Y.act g) ts := by rw [← hTs_eq]
          _ = ts := hstep1
          _ = htmul s y_s := hTs_eq
      have hslice := congrArg (hilbertTensorLeftSlice s).adjoint heq
      rw [hilbertTensorLeftSlice_adjoint_htmul, hilbertTensorLeftSlice_adjoint_htmul,
        inner_self_eq_norm_sq_to_K, (hS_props s hs).1] at hslice
      simpa using hslice
    have hTs_rtmul : T.toCLM s = rtmul s y_s := hTs_eq
    rw [hTs_rtmul]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨s, hs, y_s, hys_stab, rfl⟩)
  have hM_top : M = ⊤ := by
    rw [eq_top_iff]
    intro w _
    rw [← Submodule.starProjection_eq_self_iff]
    exact DFunLike.congr_fun (congrArg UnitaryRepHom.toCLM hPM_eq_id) w
  let Fix : Submodule ℂ Y.H :=
    { carrier := {y : Y.H | ∀ g ∈ H₀, Y.act g y = y}
      add_mem' := fun ha hb g hg => by rw [map_add, ha g hg, hb g hg]
      zero_mem' := fun g _ => map_zero _
      smul_mem' := fun c _ ha g hg => by rw [map_smul, ha g hg] }
  have hFix_closed : IsClosed (Fix : Set Y.H) := by
    have hset : (Fix : Set Y.H) = ⋂ g ∈ H₀, {y : Y.H | Y.act g y = y} := by
      ext y; simp [Fix]
    rw [hset]
    exact isClosed_biInter fun g _ => isClosed_eq (Y.act g).continuous continuous_id
  have hFix_orth : Fixᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    have h_orth_M : rtmul e₀ v ∈ Mᗮ := by
      have h_orth_span : ∀ u ∈ Submodule.span ℂ Gen, inner ℂ u (rtmul e₀ v) = 0 := fun u hu => by
        refine Submodule.span_induction (p := fun u _ => inner ℂ u (rtmul e₀ v) = 0)
          (?_) (by simp) (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
          (fun c a _ ha => by rw [inner_smul_left, ha, mul_zero]) hu
        rintro _ ⟨s, hs, y, hy, rfl⟩
        change inner ℂ (htmul s y) (htmul e₀ v) = 0
        rw [htmul_inner]
        by_cases hse : s = e₀
        · subst hse
          have hyFix : y ∈ Fix := fun g hg => hy g hg
          rw [(Submodule.mem_orthogonal Fix v).mp hv y hyFix, mul_zero]
        · rw [(hS_orth s hs e₀ he₀ hse).1, zero_mul]
      rw [Submodule.mem_orthogonal]
      intro u hu
      let kerInn : Submodule ℂ (A ⊗ Y).H :=
        { carrier := {w | inner ℂ w (rtmul e₀ v) = 0}
          add_mem' := fun ha hb => by change inner ℂ (_ + _) _ = 0; rw [inner_add_left, ha, hb, add_zero]
          zero_mem' := inner_zero_left _
          smul_mem' := fun c _ ha => by
            change inner ℂ (_ • _) _ = 0; rw [inner_smul_left, ha, mul_zero] }
      have hle_ker : Submodule.span ℂ Gen ≤ kerInn := fun w hw => h_orth_span w hw
      have hcl_ker : IsClosed (kerInn : Set (A ⊗ Y).H) :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      exact (Submodule.span ℂ Gen).topologicalClosure_minimal hle_ker hcl_ker hu
    rw [hM_top, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at h_orth_M
    have hnorm0 : ‖htmul e₀ v‖ = 0 := by
      change ‖rtmul e₀ v‖ = 0
      rw [h_orth_M, norm_zero]
    rw [htmul_norm, (hS_props e₀ he₀).1, one_mul] at hnorm0
    exact norm_eq_zero.mp hnorm0
  have hFix_top : Fix = ⊤ := by
    rw [← hFix_closed.submodule_topologicalClosure_eq]
    exact Submodule.topologicalClosure_eq_top_iff.mpr hFix_orth
  intro g hg y
  have hyFix : y ∈ Fix := by rw [hFix_top]; trivial
  exact hyFix g hg

end BackwardPart1

/-! ### Section 5: Faithful Haar L² representation and converse direction -/

section BackwardPart2

open MeasureTheory
open scoped Pointwise

/-- Left regular unitary representation of a Hausdorff locally compact group `G` on the closed
subspace of `L²(G, haar)` generated by compactly supported continuous functions, showing that the
representation is faithful. -/
lemma exists_faithful_unitaryRep (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] :
    ∃ Y : UnitaryRep G, ∀ g : G, (∀ y : Y.H, Y.act g y = y) → g = 1 := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  have hmp : ∀ g : G, MeasurePreserving (fun x : G => g⁻¹ * x) μ μ :=
    fun g => measurePreserving_mul_left μ g⁻¹
  let Llin : G → (Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ) :=
    fun g => Lp.compMeasurePreservingₗᵢ ℂ (fun x : G => g⁻¹ * x) (hmp g)
  have hLlin_ae : ∀ (g : G) (f : Lp ℂ 2 μ),
      ((Llin g f : Lp ℂ 2 μ) : G → ℂ) =ᵐ[μ] (f : G → ℂ) ∘ (fun x : G => g⁻¹ * x) :=
    fun g f => Lp.coeFn_compMeasurePreserving f (hmp g)
  have hL_one : ∀ f : Lp ℂ 2 μ, Llin 1 f = f := fun f => by
    apply Subtype.ext
    apply AEEqFun.ext
    filter_upwards [hLlin_ae 1 f] with x hx
    simpa using hx
  have hL_mul : ∀ (g h : G) (f : Lp ℂ 2 μ), Llin (g * h) f = Llin g (Llin h f) := fun g h f => by
    apply Subtype.ext
    apply AEEqFun.ext
    have h1 := hLlin_ae (g * h) f
    have h2 := hLlin_ae g (Llin h f)
    have h3 := (hmp g).quasiMeasurePreserving.ae_eq_comp (hLlin_ae h f)
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
    change f ((g * h)⁻¹ * x) = f (h⁻¹ * (g⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]
  let haarShift : G → (Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) := fun g =>
    { toLinearEquiv :=
        { toFun := Llin g
          invFun := Llin g⁻¹
          left_inv := fun f => by rw [← hL_mul, inv_mul_cancel, hL_one]
          right_inv := fun f => by rw [← hL_mul, mul_inv_cancel, hL_one]
          map_add' := (Llin g).map_add
          map_smul' := (Llin g).map_smul }
      norm_map' := (Llin g).norm_map }
  have hhaar_ae : ∀ (g : G) (f : Lp ℂ 2 μ),
      ((haarShift g f : Lp ℂ 2 μ) : G → ℂ) =ᵐ[μ] (f : G → ℂ) ∘ (fun x : G => g⁻¹ * x) :=
    fun g f => hLlin_ae g f
  let CcSet : Set (Lp ℂ 2 μ) :=
    {u | ∃ (φ : C(G, ℂ)) (hφ : HasCompactSupport φ),
      u = (φ.continuous.memLp_of_hasCompactSupport hφ (p := 2) (μ := μ)).toLp φ}
  let Ysub : Submodule ℂ (Lp ℂ 2 μ) := (Submodule.span ℂ CcSet).topologicalClosure
  have hYsub_closed : IsClosed (Ysub : Set (Lp ℂ 2 μ)) := Submodule.isClosed_topologicalClosure _
  have _ : CompleteSpace Ysub := hYsub_closed.completeSpace_coe
  have hG_CcSet : ∀ (g : G) (u : Lp ℂ 2 μ), u ∈ CcSet → haarShift g u ∈ CcSet := by
    rintro g _ ⟨φ, hφ, rfl⟩
    let ψ : C(G, ℂ) := ⟨fun x => φ (g⁻¹ * x), φ.continuous.comp (continuous_const.mul continuous_id)⟩
    have hψ : HasCompactSupport ψ := by
      have heq : (ψ : G → ℂ) = φ ∘ (Homeomorph.mulLeft g⁻¹) := rfl
      rw [heq]
      exact hφ.comp_homeomorph (Homeomorph.mulLeft g⁻¹)
    refine ⟨ψ, hψ, ?_⟩
    apply Subtype.ext
    apply AEEqFun.ext
    have h1 := hhaar_ae g ((φ.continuous.memLp_of_hasCompactSupport hφ (p := 2) (μ := μ)).toLp φ)
    have h2 := (hmp g).quasiMeasurePreserving.ae_eq_comp
      (MemLp.coeFn_toLp (φ.continuous.memLp_of_hasCompactSupport hφ (p := 2) (μ := μ)))
    have h3 := MemLp.coeFn_toLp (ψ.continuous.memLp_of_hasCompactSupport hψ (p := 2) (μ := μ))
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
    rfl
  have hG_Ysub : ∀ (g : G) (u : Lp ℂ 2 μ), u ∈ Ysub → haarShift g u ∈ Ysub := fun g => by
    have hspan_le : Submodule.span ℂ CcSet ≤
        Ysub.comap (haarShift g).toLinearIsometry.toLinearMap := by
      rw [Submodule.span_le]
      intro u hu
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span (hG_CcSet g u hu))
    have hcl_closed : IsClosed ((Ysub.comap (haarShift g).toLinearIsometry.toLinearMap :
        Submodule ℂ (Lp ℂ 2 μ)) : Set (Lp ℂ 2 μ)) :=
      hYsub_closed.preimage (haarShift g).continuous
    have hle := (Submodule.span ℂ CcSet).topologicalClosure_minimal hspan_le hcl_closed
    intro u hu
    exact hle hu
  have hcont_Cc : ∀ u ∈ CcSet, Continuous (fun g : G => haarShift g u) := by
    rintro _ ⟨φ, hφ, rfl⟩
    let u : Lp ℂ 2 μ := (φ.continuous.memLp_of_hasCompactSupport hφ (p := 2) (μ := μ)).toLp φ
    have hcont_one : ContinuousAt (fun g : G => haarShift g u) (1 : G) := by
      rw [Metric.continuousAt_iff']
      intro ε hε
      obtain ⟨V, hV_comp, hV_nhds⟩ := exists_compact_mem_nhds (1 : G)
      let K : Set G := tsupport φ
      have hK_comp : IsCompact K := hφ
      let K' : Set G := K ∪ (V * K)
      have hVK_comp : IsCompact (V * K) := hV_comp.mul hK_comp
      have hK'_comp : IsCompact K' := hK_comp.union hVK_comp
      have hμK'_lt : μ K' < ⊤ := hK'_comp.measure_lt_top
      let M : ℝ := (μ K').toReal
      have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
      let δ : ℝ := ε / (Real.sqrt M + 1)
      have hδ_pos : 0 < δ := by
        have hden : 0 < Real.sqrt M + 1 := by positivity
        exact div_pos hε hden
      have hpoint : ∀ x ∈ K', ∃ U ∈ 𝓝 (1 : G), ∃ O, IsOpen O ∧ x ∈ O ∧
          ∀ g ∈ U, ∀ y ∈ O, ‖φ (g⁻¹ * y) - φ y‖ ≤ δ := fun x _ => by
        let F : G × G → ℝ := fun p => ‖φ (p.1⁻¹ * p.2) - φ p.2‖
        have hF_cont : Continuous F :=
          ((φ.continuous.comp ((continuous_fst.inv).mul continuous_snd)).sub
            (φ.continuous.comp continuous_snd)).norm
        have hF_zero : F (1, x) = 0 := by simp [F]
        have hnhds : F ⁻¹' Set.Iio δ ∈ 𝓝 ((1 : G), x) := by
          refine (isOpen_Iio.preimage hF_cont).mem_nhds ?_
          change F (1, x) < δ
          rw [hF_zero]
          exact hδ_pos
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
        rcases hnhds with ⟨U, hU, O₀, hO₀, hsub⟩
        obtain ⟨O, hOO₀, hOopen, hxO⟩ := mem_nhds_iff.mp hO₀
        refine ⟨U, hU, O, hOopen, hxO, fun g hg y hy => ?_⟩
        have hmem : (g, y) ∈ F ⁻¹' Set.Iio δ := hsub ⟨hg, hOO₀ hy⟩
        exact le_of_lt hmem
      choose U hU O hOopen hxO hUO using fun x : K' => hpoint x.1 x.2
      have hcov : K' ⊆ ⋃ x : K', O x := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩
      obtain ⟨fin, hfin⟩ := hK'_comp.elim_finite_subcover O hOopen hcov
      let W : Set G := V ∩ ⋂ i ∈ fin, U i
      have hW_nhds : W ∈ 𝓝 (1 : G) :=
        Filter.inter_mem hV_nhds ((Filter.biInter_finset_mem fin).mpr fun i _ => hU i)
      filter_upwards [hW_nhds] with g hg
      have hgV : g ∈ V := hg.1
      have hgU : ∀ i ∈ fin, g ∈ U i := Set.mem_iInter₂.mp hg.2
      have hpw : ∀ x : G, ‖φ (g⁻¹ * x) - φ x‖ ≤ K'.indicator (fun _ => δ) x := fun x => by
        by_cases hx : x ∈ K'
        · rw [Set.indicator_of_mem hx]
          have hmem := hfin hx
          simp only [Set.mem_iUnion] at hmem
          rcases hmem with ⟨i, hi, hxi⟩
          exact hUO i g (hgU i hi) x hxi
        · rw [Set.indicator_of_notMem hx]
          have hxK : x ∉ K := fun h => hx (Set.mem_union_left _ h)
          have hgxK : g⁻¹ * x ∉ K := fun h => by
            apply hx
            refine Set.mem_union_right _ ⟨g, hgV, g⁻¹ * x, h, ?_⟩
            simp
          have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxK
          have h2 : φ (g⁻¹ * x) = 0 := image_eq_zero_of_notMem_tsupport hgxK
          rw [h1, h2, sub_self, norm_zero]
      have hae : ∀ᵐ x ∂μ, ‖((haarShift g u - u : Lp ℂ 2 μ) : G → ℂ) x‖ ≤
          K'.indicator (fun _ => δ) x := by
        have h1 := Lp.coeFn_sub (haarShift g u) u
        have h2 := hhaar_ae g u
        have h3 := (hmp g).quasiMeasurePreserving.ae_eq_comp
          (MemLp.coeFn_toLp (φ.continuous.memLp_of_hasCompactSupport hφ (p := 2) (μ := μ)))
        have h4 := MemLp.coeFn_toLp (φ.continuous.memLp_of_hasCompactSupport hφ (p := 2) (μ := μ))
        filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
        rw [hx1, Pi.sub_apply, hx2, hx3, hx4]
        exact hpw x
      have hdist : dist (haarShift g u) (haarShift 1 u) = ‖haarShift g u - u‖ := by
        rw [dist_eq_norm, show haarShift 1 u = u from hL_one u]
      rw [hdist, Lp.norm_def]
      have hel : eLpNorm ((haarShift g u - u : Lp ℂ 2 μ) : G → ℂ) 2 μ ≤
          ‖δ‖ₑ * μ K' ^ (1 / (2 : ENNReal).toReal) := by
        calc
          eLpNorm ((haarShift g u - u : Lp ℂ 2 μ) : G → ℂ) 2 μ
            ≤ eLpNorm (K'.indicator (fun _ => δ)) 2 μ := eLpNorm_mono_ae_real hae
          _ ≤ ‖δ‖ₑ * μ K' ^ (1 / (2 : ENNReal).toReal) := eLpNorm_indicator_const_le δ 2
      have hrhs_ne_top : ‖δ‖ₑ * μ K' ^ (1 / (2 : ENNReal).toReal) ≠ ⊤ := by
        refine ENNReal.mul_ne_top enorm_ne_top ?_
        exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hμK'_lt.ne).ne
      have hle_real : (eLpNorm ((haarShift g u - u : Lp ℂ 2 μ) : G → ℂ) 2 μ).toReal ≤
          (‖δ‖ₑ * μ K' ^ (1 / (2 : ENNReal).toReal)).toReal :=
        ENNReal.toReal_mono hrhs_ne_top hel
      have hrhs_eq : (‖δ‖ₑ * μ K' ^ (1 / (2 : ENNReal).toReal)).toReal = δ * Real.sqrt M := by
        rw [ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hδ_pos.le,
          ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
        norm_num
        left
        rfl
      rw [hrhs_eq] at hle_real
      have hlt : δ * Real.sqrt M < ε := by
        dsimp [δ]
        have hden : 0 < Real.sqrt M + 1 := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
        have hsq_nonneg : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
        nlinarith
      exact hle_real.trans_lt hlt
    rw [continuous_iff_continuousAt]
    intro g₀
    have heq : (fun g : G => haarShift g u) =
        (fun h : G => haarShift g₀ (haarShift h u)) ∘ (fun g : G => g₀⁻¹ * g) := by
      funext g
      simp only [Function.comp_apply]
      have h1 : haarShift g₀ (haarShift (g₀⁻¹ * g) u) = haarShift (g₀ * (g₀⁻¹ * g)) u :=
        (hL_mul g₀ (g₀⁻¹ * g) u).symm
      rw [h1, mul_inv_cancel_left]
    rw [heq]
    have hmul_cont : ContinuousAt (fun g : G => g₀⁻¹ * g) g₀ :=
      (continuous_const.mul continuous_id).continuousAt
    have hshift_cont : ContinuousAt (fun h : G => haarShift g₀ (haarShift h u)) (g₀⁻¹ * g₀) := by
      rw [inv_mul_cancel]
      exact (haarShift g₀).continuous.continuousAt.comp hcont_one
    exact hshift_cont.comp hmul_cont
  let ContSub : Submodule ℂ (Lp ℂ 2 μ) :=
    { carrier := {u | Continuous (fun g : G => haarShift g u)}
      add_mem' := fun {a b} ha hb => by
        have heq : (fun g : G => haarShift g (a + b)) =
            fun g : G => haarShift g a + haarShift g b := funext fun g => map_add _ _ _
        rw [Set.mem_ofPred_eq, heq]
        exact ha.add hb
      zero_mem' := by
        have heq : (fun g : G => haarShift g 0) = fun _ => 0 := funext fun g => map_zero _
        rw [Set.mem_ofPred_eq, heq]
        exact continuous_const
      smul_mem' := fun c {a} ha => by
        have heq : (fun g : G => haarShift g (c • a)) =
            fun g : G => c • haarShift g a := funext fun g => map_smul _ _ _
        rw [Set.mem_ofPred_eq, heq]
        exact Continuous.const_smul ha c }
  have hContSub_closed : IsClosed (ContSub : Set (Lp ℂ 2 μ)) := by
    rw [← closure_subset_iff_isClosed]
    intro u hu
    change Continuous (fun g : G => haarShift g u)
    rw [continuous_iff_continuousAt]
    intro g₀
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨v, hv_mem, hv_dist⟩ := Metric.mem_closure_iff.mp hu (ε / 3) (by linarith)
    have hv_cont : Continuous (fun g : G => haarShift g v) := hv_mem
    filter_upwards [Metric.continuousAt_iff'.mp hv_cont.continuousAt (ε / 3) (by linarith)] with g hg
    have h1 : dist (haarShift g u) (haarShift g v) = dist u v := (haarShift g).isometry.dist_eq u v
    have h2 : dist (haarShift g₀ v) (haarShift g₀ u) = dist v u := (haarShift g₀).isometry.dist_eq v u
    calc
      dist (haarShift g u) (haarShift g₀ u)
        ≤ dist (haarShift g u) (haarShift g v) + dist (haarShift g v) (haarShift g₀ u) :=
          dist_triangle _ _ _
      _ ≤ dist (haarShift g u) (haarShift g v) +
          (dist (haarShift g v) (haarShift g₀ v) + dist (haarShift g₀ v) (haarShift g₀ u)) := by
          gcongr; exact dist_triangle _ _ _
      _ = dist u v + (dist (haarShift g v) (haarShift g₀ v) + dist v u) := by rw [h1, h2]
      _ < ε / 3 + (ε / 3 + ε / 3) := by rw [dist_comm v u]; linarith
      _ = ε := by ring
  have hYsub_le_Cont : Ysub ≤ ContSub :=
    (Submodule.span ℂ CcSet).topologicalClosure_minimal (Submodule.span_le.mpr hcont_Cc) hContSub_closed
  let actSub : G → (Ysub ≃ₗᵢ[ℂ] Ysub) := fun g =>
    { toLinearEquiv :=
        { toFun := fun u => ⟨haarShift g u.1, hG_Ysub g u.1 u.2⟩
          invFun := fun u => ⟨haarShift g⁻¹ u.1, hG_Ysub g⁻¹ u.1 u.2⟩
          left_inv := fun u => Subtype.ext ((haarShift g).symm_apply_apply u.1)
          right_inv := fun u => Subtype.ext ((haarShift g).apply_symm_apply u.1)
          map_add' := fun u v => Subtype.ext (map_add (haarShift g) u.1 v.1)
          map_smul' := fun c u => Subtype.ext (map_smul (haarShift g) c u.1) }
      norm_map' := fun u => (haarShift g).norm_map u.1 }
  let Y : UnitaryRep G :=
    { H := Ysub
      instNormed := inferInstance
      instInner := inferInstance
      instComplete := inferInstance
      act := actSub
      act_one := fun u => Subtype.ext (hL_one u.1)
      act_mul := fun g h u => Subtype.ext (hL_mul g h u.1)
      stronglyContinuous := fun u => (hYsub_le_Cont u.2).subtype_mk _ }
  refine ⟨Y, fun g hg => ?_⟩
  by_contra hne
  obtain ⟨U₁, U₂, hU₁open, hU₂open, h1U₁, hgU₂, hdisj⟩ := t2_separation (Ne.symm hne)
  let U : Set G := U₁ ∩ ((fun x : G => g * x) ⁻¹' U₂)
  have hU_open : IsOpen U := hU₁open.inter (hU₂open.preimage (continuous_const.mul continuous_id))
  have h1U : (1 : G) ∈ U := ⟨h1U₁, by simpa using hgU₂⟩
  have hU_shift_disj : ∀ x ∈ U, g⁻¹ * x ∉ U := fun x hx hgx => by
    have hxU₁ : x ∈ U₁ := hx.1
    have hxU₂ : x ∈ U₂ := by
      have h1 : g * (g⁻¹ * x) ∈ U₂ := hgx.2
      simpa using h1
    exact Set.disjoint_left.mp hdisj hxU₁ hxU₂
  obtain ⟨φ₀, hφ₀_one, hφ₀_zero, hφ₀_supp, _⟩ :=
    exists_continuous_one_zero_of_isCompact (s := {(1 : G)}) (t := Uᶜ)
      isCompact_singleton hU_open.isClosed_compl
      (Set.disjoint_singleton_left.mpr (by simpa using h1U))
  let φ : C(G, ℂ) := ⟨fun x => (φ₀ x : ℂ), Complex.continuous_ofReal.comp φ₀.continuous⟩
  have hφ_supp : HasCompactSupport φ := hφ₀_supp.comp_left Complex.ofReal_zero
  let u₀ : Lp ℂ 2 μ := (φ.continuous.memLp_of_hasCompactSupport hφ_supp (p := 2) (μ := μ)).toLp φ
  have hu₀_mem : u₀ ∈ Ysub :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, hφ_supp, rfl⟩)
  have hfix := congrArg Subtype.val (hg ⟨u₀, hu₀_mem⟩)
  change haarShift g u₀ = u₀ at hfix
  have hae_eq : ∀ᵐ x ∂μ, φ (g⁻¹ * x) = φ x := by
    have h1 := hhaar_ae g u₀
    have h2 := (hmp g).quasiMeasurePreserving.ae_eq_comp
      (MemLp.coeFn_toLp (φ.continuous.memLp_of_hasCompactSupport hφ_supp (p := 2) (μ := μ)))
    have h3 := MemLp.coeFn_toLp (φ.continuous.memLp_of_hasCompactSupport hφ_supp (p := 2) (μ := μ))
    have h4 : ((haarShift g u₀ : Lp ℂ 2 μ) : G → ℂ) =ᵐ[μ] (u₀ : G → ℂ) := by rw [hfix]
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    change (φ ∘ fun y => g⁻¹ * y) x = φ x
    rw [← hx2, ← hx1, hx4, hx3]
  let O : Set G := {x : G | (1 / 2 : ℝ) < φ₀ x}
  have hO_open : IsOpen O := isOpen_lt continuous_const φ₀.continuous
  have h1O : (1 : G) ∈ O := by
    change (1 / 2 : ℝ) < φ₀ 1
    rw [hφ₀_one (Set.mem_singleton 1)]
    norm_num
  have hO_pos : 0 < μ O := hO_open.measure_pos μ ⟨1, h1O⟩
  have hO_sub : O ⊆ {x : G | φ (g⁻¹ * x) ≠ φ x} := fun x hx => by
    have hxU : x ∈ U := by
      by_contra hnot
      have h0 : φ₀ x = 0 := hφ₀_zero hnot
      change (1 / 2 : ℝ) < φ₀ x at hx
      linarith
    have hgxUc : g⁻¹ * x ∈ Uᶜ := hU_shift_disj x hxU
    have hgx0 : φ₀ (g⁻¹ * x) = 0 := hφ₀_zero hgxUc
    intro heq
    have hreal : φ₀ (g⁻¹ * x) = φ₀ x := Complex.ofReal_injective heq
    rw [hgx0] at hreal
    change (1 / 2 : ℝ) < φ₀ x at hx
    linarith
  have hμO_zero : μ O = 0 := measure_mono_null hO_sub hae_eq
  exact hO_pos.ne' hμO_zero

/-- Backward direction: if `Rep(G)` has a jointly epimorphic special commutative dagger Frobenius
semigroup, then the Hausdorff locally compact group `G` is discrete. -/
lemma discreteTopology_of_hasJointlyEpiFrobenius (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G]
    (hJ : HasJointlyEpiFrobenius (RepCat G)) :
    DiscreteTopology G := by
  obtain ⟨H₀, hH₀_open, hH₀_one, hH₀_triv⟩ := exists_open_trivial_nhd_of_hasJointlyEpiFrobenius hJ
  obtain ⟨Y, hY_faith⟩ := exists_faithful_unitaryRep G
  have hH₀_eq : H₀ = {(1 : G)} := by
    ext g
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hg => hY_faith g (hH₀_triv Y g hg), fun h => h ▸ hH₀_one⟩
  have h1_open : IsOpen ({(1 : G)} : Set G) := hH₀_eq ▸ hH₀_open
  rw [discreteTopology_iff_isOpen_singleton]
  intro g
  have hg_eq : ({g} : Set G) = (fun x : G => g⁻¹ * x) ⁻¹' {(1 : G)} := by
    ext x
    simp [eq_comm]
  rw [hg_eq]
  exact h1_open.preimage (continuous_const.mul continuous_id)

end BackwardPart2

end OMA.P_mo_457815

theorem OMA.solution : type_of% @OMA.S_mo_457815.main :=
  ⟨OMA.P_mo_457815.HasJointlyEpiFrobenius,
   fun _ _ ⟨e⟩ => OMA.P_mo_457815.hasJointlyEpiFrobenius_iff e,
   fun G _ _ _ _ _ =>
     ⟨fun _ => OMA.P_mo_457815.hasJointlyEpiFrobenius_of_discreteTopology G,
      OMA.P_mo_457815.discreteTopology_of_hasJointlyEpiFrobenius G⟩⟩
