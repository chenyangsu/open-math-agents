import Mathlib

/-!
# Descent vs effective descent: faithfully flat refinement and non-flat square-zero extensions

Source: https://mathoverflow.net/questions/474757
Credit: @chenyangsu (formalization and proof following the blueprint of @alecdibble, note #1691514)

MathOverflow question 474757 (posed by Brendan Murphy) asks whether every descent morphism of
commutative E_infty ring spectra is an effective descent morphism, recalling that for discrete
commutative rings a homomorphism phi : A -> B is a descent morphism (comparison functor from
Mod_A to descent data is fully faithful) iff it is an effective descent morphism (comparison
functor is an equivalence) iff it is pure, and noting the characterization of descent via
Amitsur / nilpotent completeness and the role of trivial square-zero extensions.

Following @alecdibble (#1691514) and Ivan Zelich (arXiv:2405.08124), this file formalizes
using 100% native Mathlib commutative algebra, category theory, homological algebra, and
triangulated categories:

1. Grothendieck descent data DescentData A B (a B-module N equipped with a B-otimes_A-B-linear
   isomorphism B otimes_A N ~= N otimes_A B satisfying the triple-tensor cocycle identity) and
   the canonical comparison functor comparisonFunctor A B : ModuleCat A -> DescentData A B,
   together with the full Amitsur cochain complex 0 -> M -> B otimes_A M -> B^{otimes 2} otimes_A M -> ...
   We state that:
   - Every effective descent morphism is a descent morphism; every descent morphism is pure;
     every pure morphism has conservative base change (extendScalars reflects isomorphisms).
   - Every morphism A -> B admitting a faithfully flat refinement (an A-algebra map B -> C with
     C faithfully flat over A) is an effective descent morphism, is pure, splits after faithfully
     flat base change along C, has conservative base change, has an exact Amitsur cochain complex
     in all degrees n : Nat for every A-module M, and retains all of these properties after
     arbitrary base change A -> A'.

2. The explicit non-flat trivial square-zero extension family of @alecdibble (#1691514):
   for any commutative ring R, any non-zero-divisor non-unit x in R, and any faithfully flat
   R-algebra S, let B = TrivSqZeroExt S (S / (xS)). Then:
   - R -> B admits the faithfully flat refinement fstHom : B -> S, hence is an effective descent
     morphism and is pure (with exact Amitsur complex preserved under all base changes).
   - B is NOT flat as an R-module (the square-zero summand contains a nonzero x-torsion element).
   - B is an R-module retract of S otimes_R B (both in ModuleCat R and via singleFunctor 0 in
     DerivedCategory (ModuleCat R), where S otimes_R^L B ~= (S otimes_R B)[0] by flatness of S).
   - Consequently, in ModuleCat R and in any monoidal pretriangulated category T receiving
     ModuleCat R compatibly on S otimes_R B, every thick tensor ideal containing S contains B;
     hence Mathew descendability of R -> B implies descendability of R -> S (turning any
     faithfully flat non-descendable algebra S, as in Zelich arXiv:2405.08124, into a non-flat,
     non-descendable effective descent morphism).

3. Explicit instantiations:
   - Concrete witness over R = Polynomial Int with x = X and S = R, giving an explicit non-flat
     effective descent morphism Int[X] -> TrivSqZeroExt Int[X] (Int[X] / (X)).
   - Universal Zelich-base family over R = MvPolynomial Nat k (for any integral domain k) with
     x = MvPolynomial.X 0 and any faithfully flat R-algebra S.

Scope note (following @alecdibble #1691514): the full infinity-categorical question of whether
every descent morphism of E_infty ring spectra is an effective descent morphism remains open in
general and is beyond Mathlib v4.33.1 (which does not define infinity-categories of E_infty
ring spectra). This theorem formalizes the exact discrete, Amitsur-homological, and
thick-tensor-ideal results of @alecdibble (#1691514) with complete native Mathlib definitions.
-/

universe u v w

namespace OMA.S_mo_474757

noncomputable section

open scoped TensorProduct
open CategoryTheory Limits

/-! ## Section 1: Grothendieck Descent Data and Comparison Functor -/

/-- Left-hand side of the Grothendieck cocycle condition on `B ⊗[A] (B ⊗[A] N)`:
`(e ⊗ id_B) ∘ assoc⁻¹ ∘ (id_B ⊗ e) : B ⊗[A] (B ⊗[A] N) →ₗ[A] (N ⊗[A] B) ⊗[A] B`. -/
def cocycleLHS (A B N : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    (e : B ⊗[A] N →ₗ[A] N ⊗[A] B) :
    B ⊗[A] (B ⊗[A] N) →ₗ[A] (N ⊗[A] B) ⊗[A] B :=
  e.rTensor B ∘ₗ (TensorProduct.assoc A B N B).symm.toLinearMap ∘ₗ e.lTensor B

/-- Right-hand side (`p₁₃*(e)`) of the Grothendieck cocycle condition on `B ⊗[A] (B ⊗[A] N)`:
`(comm_{B,N} ⊗ id_B) ∘ assoc⁻¹ ∘ (id_B ⊗ e) ∘ leftComm_{B,B,N}`. -/
def cocycleRHS (A B N : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    (e : B ⊗[A] N →ₗ[A] N ⊗[A] B) :
    B ⊗[A] (B ⊗[A] N) →ₗ[A] (N ⊗[A] B) ⊗[A] B :=
  (TensorProduct.comm A B N).toLinearMap.rTensor B ∘ₗ
    (TensorProduct.assoc A B N B).symm.toLinearMap ∘ₗ
    e.lTensor B ∘ₗ (TensorProduct.leftComm A B B N).toLinearMap

/-- A Grothendieck descent datum for a commutative `A`-algebra `B`: a `B`-module `carrier`
(with compatible `A`-module tower) equipped with a `(B ⊗[A] B)`-linear isomorphism
`equiv : B ⊗[A] carrier ≃ₗ[B] carrier ⊗[A] B` (linear for the first `B`-factor via `≃ₗ[B]`
and for the second `B`-factor via `map_right_smul`) satisfying the triple-tensor cocycle
identity `cocycle`. -/
structure DescentData (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [moduleA : Module A carrier]
  [moduleB : Module B carrier]
  [isScalarTower : IsScalarTower A B carrier]
  equiv : B ⊗[A] carrier ≃ₗ[B] carrier ⊗[A] B
  map_right_smul : ∀ (b : B) (x : B ⊗[A] carrier),
    equiv (LinearMap.lTensor B (Algebra.lsmul A A carrier b) x) =
      LinearMap.lTensor carrier (Algebra.lmul A B b) (equiv x)
  cocycle :
    cocycleLHS A B carrier (equiv.toLinearMap.restrictScalars A) =
      cocycleRHS A B carrier (equiv.toLinearMap.restrictScalars A)

instance instAddCommGroupDescentData {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (D : DescentData A B) : AddCommGroup D.carrier :=
  D.addCommGroup

instance instModuleADescentData {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (D : DescentData A B) : Module A D.carrier :=
  D.moduleA

instance instModuleBDescentData {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (D : DescentData A B) : Module B D.carrier :=
  D.moduleB

instance instIsScalarTowerDescentData {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (D : DescentData A B) : IsScalarTower A B D.carrier :=
  D.isScalarTower

/-- Morphisms of descent data: `B`-linear maps intertwining the descent isomorphisms. -/
structure DescentData.Hom {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (D₁ D₂ : DescentData A B) where
  toLinearMap : D₁.carrier →ₗ[B] D₂.carrier
  comm : ∀ x : B ⊗[A] D₁.carrier,
    D₂.equiv (LinearMap.lTensor B (toLinearMap.restrictScalars A) x) =
      LinearMap.rTensor B (toLinearMap.restrictScalars A) (D₁.equiv x)

instance instCategoryDescentData (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    Category (DescentData A B) where
  Hom D₁ D₂ := DescentData.Hom D₁ D₂
  id D :=
    { toLinearMap := LinearMap.id
      comm := fun x => by
        change D.equiv (LinearMap.lTensor B LinearMap.id x) =
          LinearMap.rTensor B LinearMap.id (D.equiv x)
        simp }
  comp f g :=
    { toLinearMap := g.toLinearMap.comp f.toLinearMap
      comm := fun x => by
        have hcomp : (g.toLinearMap.comp f.toLinearMap).restrictScalars A =
            (g.toLinearMap.restrictScalars A).comp (f.toLinearMap.restrictScalars A) := rfl
        rw [hcomp, LinearMap.lTensor_comp, LinearMap.rTensor_comp,
          LinearMap.comp_apply, LinearMap.comp_apply, g.comm, f.comm] }
  id_comp f := by
    cases f
    congr 1
  comp_id f := by
    cases f
    congr 1
  assoc f g h := by
    cases f
    cases g
    cases h
    congr 1

/-- The canonical descent isomorphism `B ⊗[A] (B ⊗[A] M) ≃ₗ[B] (B ⊗[A] M) ⊗[A] B`
sending `b₁ ⊗ₜ (b₂ ⊗ₜ m) ↦ (b₁ ⊗ₜ m) ⊗ₜ b₂`. -/
def canonicalDescentEquiv (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (M : ModuleCat.{u} A) :
    B ⊗[A] (B ⊗[A] M) ≃ₗ[B] (B ⊗[A] M) ⊗[A] B :=
  let eA : B ⊗[A] (B ⊗[A] M) ≃ₗ[A] (B ⊗[A] M) ⊗[A] B :=
    (TensorProduct.leftComm A B B M).trans (TensorProduct.comm A B (B ⊗[A] M))
  { eA.toAddEquiv with
    map_smul' := fun b x => by
      change eA (b • x) = b • eA x
      refine TensorProduct.induction_on x (by simp) (fun b₁ y => ?_) (fun u v hu hv => by
        simp [smul_add, hu, hv])
      refine TensorProduct.induction_on y (by simp) (fun b₂ m => ?_) (fun u v hu hv => by
        simp [TensorProduct.tmul_add, smul_add, hu, hv])
      simp [eA, TensorProduct.smul_tmul'] }

/-- The comparison functor `Mod_A ⥤ DescentData A B` sending an `A`-module `M` to `B ⊗[A] M`
equipped with its canonical descent datum. -/
def comparisonFunctor (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    ModuleCat.{u} A ⥤ DescentData A B where
  obj M :=
    { carrier := B ⊗[A] M
      equiv := canonicalDescentEquiv A B M
      map_right_smul := fun b x => by
        change ((canonicalDescentEquiv A B M).toLinearMap.restrictScalars A ∘ₗ
          LinearMap.lTensor B (Algebra.lsmul A A (B ⊗[A] M) b)) x =
          (LinearMap.lTensor (B ⊗[A] M) (Algebra.lmul A B b) ∘ₗ
            (canonicalDescentEquiv A B M).toLinearMap.restrictScalars A) x
        refine LinearMap.congr_fun ?_ x
        apply TensorProduct.ext'
        intro b₁ y
        refine TensorProduct.induction_on y (by simp) (fun b₂ m => ?_) (fun u v hu hv => by
          simpa [TensorProduct.tmul_add] using congrArg₂ (· + ·) hu hv)
        simp [canonicalDescentEquiv, TensorProduct.smul_tmul']
      cocycle := by
        apply TensorProduct.ext'
        intro b₁ y
        refine TensorProduct.induction_on y (by simp) (fun b₂ z => ?_) (fun u v hu hv => by
          simpa [TensorProduct.tmul_add] using congrArg₂ (· + ·) hu hv)
        refine TensorProduct.induction_on z (by simp) (fun b₃ m => ?_) (fun u v hu hv => by
          simpa [TensorProduct.tmul_add] using congrArg₂ (· + ·) hu hv)
        simp [cocycleLHS, cocycleRHS, canonicalDescentEquiv] }
  map f :=
    { toLinearMap := f.hom.baseChange B
      comm := fun x => by
        change ((canonicalDescentEquiv A B _).toLinearMap.restrictScalars A ∘ₗ
          LinearMap.lTensor B ((f.hom.baseChange B).restrictScalars A)) x =
          (LinearMap.rTensor B ((f.hom.baseChange B).restrictScalars A) ∘ₗ
            (canonicalDescentEquiv A B _).toLinearMap.restrictScalars A) x
        refine LinearMap.congr_fun ?_ x
        apply TensorProduct.ext'
        intro b₁ y
        refine TensorProduct.induction_on y (by simp) (fun b₂ m => ?_) (fun u v hu hv => by
          simpa [TensorProduct.tmul_add] using congrArg₂ (· + ·) hu hv)
        simp [canonicalDescentEquiv] }
  map_id M := by
    change DescentData.Hom.mk _ _ = DescentData.Hom.mk _ _
    congr 1
    exact LinearMap.baseChange_id
  map_comp f g := by
    change DescentData.Hom.mk _ _ = DescentData.Hom.mk _ _
    congr 1
    exact LinearMap.baseChange_comp f.hom g.hom

/-- `A → B` is a descent morphism if the comparison functor `Mod_A ⥤ DescentData A B`
is fully faithful. -/
def IsDescentMorphism (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  Nonempty (comparisonFunctor A B).FullyFaithful

/-- `A → B` is an effective descent morphism if the comparison functor `Mod_A ⥤ DescentData A B`
is an equivalence of categories. -/
def IsEffectiveDescentMorphism (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  (comparisonFunctor A B).IsEquivalence

/-- `A → B` is pure (universally injective) if `M → B ⊗[A] M`, `m ↦ 1 ⊗ₜ m`, is injective
for every `A`-module `M`. -/
def IsPureAlgebra (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module A M], Function.Injective (TensorProduct.mk A B M 1)

/-- `A → B` admits a faithfully flat refinement if there exists a faithfully flat commutative
`A`-algebra `C` and an `A`-algebra homomorphism `B →ₐ[A] C`. -/
def HasFaithfullyFlatRefinement (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (_ : Module.FaithfullyFlat A C),
    Nonempty (B →ₐ[A] C)

/-! ## Section 2: Augmented Amitsur Cochain Complex -/

/-- The `n`-th term of the augmented Amitsur cochain complex `B^{⊗n} ⊗[A] M` (`n = 0` is `M`),
bundled as an object of `ModuleCat.{u} A`. -/
def AmitsurMod (A B M : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] : ℕ → ModuleCat.{u} A
  | 0 => ModuleCat.of A M
  | n + 1 => ModuleCat.of A (B ⊗[A] AmitsurMod A B M n)

/-- The `n`-th coboundary map `δⁿ : B^{⊗n} ⊗[A] M →ₗ[A] B^{⊗(n+1)} ⊗[A] M` of the augmented
Amitsur cochain complex (`δ⁰(m) = 1 ⊗ m`, `δⁿ⁺¹ = (1 ⊗ ·) - id_B ⊗ δⁿ`, which equals the
alternating sum `∑_{i=0}^n (-1)^i d_i` of cosimplicial coface maps). -/
def amitsurDiff (A B M : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] :
    ∀ n : ℕ, AmitsurMod A B M n →ₗ[A] AmitsurMod A B M (n + 1)
  | 0 => TensorProduct.mk A B M 1
  | n + 1 =>
    let d₀ : B ⊗[A] AmitsurMod A B M n →ₗ[A] B ⊗[A] AmitsurMod A B M (n + 1) :=
      TensorProduct.mk A B (AmitsurMod A B M (n + 1)) 1
    let d₁ : B ⊗[A] AmitsurMod A B M n →ₗ[A] B ⊗[A] AmitsurMod A B M (n + 1) :=
      (amitsurDiff A B M n).lTensor B
    d₀ - d₁

/-- Exactness (acyclicity) of the full augmented Amitsur cochain complex
`0 → M → B ⊗[A] M → B^{⊗2} ⊗[A] M → ...` in all degrees `n : ℕ`. -/
def IsAmitsurExact (A B M : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] : Prop :=
  Function.Injective (amitsurDiff A B M 0) ∧
    ∀ n : ℕ, Function.Exact (amitsurDiff A B M n) (amitsurDiff A B M (n + 1))

/-! ## Section 3: Non-Flat Trivial Square-Zero Extension Family and Thick Tensor Ideals -/

/-- The quotient `S`-module `S / xS` attached to an element `x ∈ R` and an `R`-algebra `S`. -/
abbrev SqZeroMod (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (x : R) : Type u :=
  S ⧸ Ideal.span ({algebraMap R S x} : Set S)

/-- The trivial square-zero extension `B = TrivSqZeroExt S (S / xS)` of `@alecdibble` (#1691514). -/
abbrev SqZeroExtAlg (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (x : R) : Type u :=
  TrivSqZeroExt S (SqZeroMod R S x)

/-- A thick tensor ideal of `ModuleCat.{u} R`: an object property containing zero, closed under
retracts, extensions (short exact sequences), and tensoring with arbitrary `R`-modules. -/
def IsThickTensorIdealMod (R : Type u) [CommRing R]
    (I : ObjectProperty (ModuleCat.{u} R)) : Prop :=
  I.ContainsZero ∧
  I.IsStableUnderRetracts ∧
  (∀ (T : ShortComplex (ModuleCat.{u} R)), T.ShortExact → I T.X₁ → I T.X₃ → I T.X₂) ∧
  (∀ (M N : ModuleCat.{u} R), I M → I (MonoidalCategory.tensorObj M N))

/-- Membership `X ∈ thick_⊗(G)` in the thick tensor ideal of `ModuleCat.{u} R` generated by `G`. -/
def InThickTensorIdealMod (R : Type u) [CommRing R] (G X : ModuleCat.{u} R) : Prop :=
  ∀ (I : ObjectProperty (ModuleCat.{u} R)), IsThickTensorIdealMod R I → I G → I X

/-- A thick triangulated tensor ideal of a monoidal pretriangulated category `𝒯`: an object
property that is triangulated (zero, shifts, distinguished triangles), closed under retracts,
and closed under tensoring with arbitrary objects of `𝒯`. -/
def IsThickTriangulatedTensorIdeal {𝒯 : Type v} [Category.{w} 𝒯]
    [Preadditive 𝒯] [HasZeroObject 𝒯] [HasShift 𝒯 ℤ]
    [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] [MonoidalCategory 𝒯]
    (I : ObjectProperty 𝒯) : Prop :=
  I.IsTriangulated ∧
  I.IsStableUnderRetracts ∧
  (∀ (X Y : 𝒯), I X → I (MonoidalCategory.tensorObj X Y))

/-- Membership `X ∈ thick_⊗(G)` in the thick triangulated tensor ideal generated by `G`
(Mathew descendability of `R → B` is the case `G = B`, `X = R`). -/
def InThickTriangulatedTensorIdeal {𝒯 : Type v} [Category.{w} 𝒯]
    [Preadditive 𝒯] [HasZeroObject 𝒯] [HasShift 𝒯 ℤ]
    [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] [MonoidalCategory 𝒯]
    (G X : 𝒯) : Prop :=
  ∀ (I : ObjectProperty 𝒯), IsThickTriangulatedTensorIdeal I → I G → I X

/-! ## Section 4: Main Theorem -/

theorem main :
    -- Part 1: Basic descent hierarchy and faithfully flat refinement theorem
    --         (effective descent, purity, split base change, conservativity, full Amitsur
    --         exactness, and permanence under arbitrary base change A -> A').
    (∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B],
      (IsEffectiveDescentMorphism A B → IsDescentMorphism A B) ∧
      (IsDescentMorphism A B → IsPureAlgebra A B) ∧
      (IsPureAlgebra A B →
        (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).ReflectsIsomorphisms) ∧
      (HasFaithfullyFlatRefinement A B →
        IsEffectiveDescentMorphism A B ∧
        IsDescentMorphism A B ∧
        IsPureAlgebra A B ∧
        (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).ReflectsIsomorphisms ∧
        (∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (_ : Module.FaithfullyFlat A C),
          Nonempty ((C ⊗[A] B) →ₐ[C] C)) ∧
        (∀ (M : Type u) [AddCommGroup M] [Module A M], IsAmitsurExact A B M) ∧
        (∀ (A' : Type u) [CommRing A'] [Algebra A A'],
          HasFaithfullyFlatRefinement A' (A' ⊗[A] B) ∧
          IsEffectiveDescentMorphism A' (A' ⊗[A] B) ∧
          IsPureAlgebra A' (A' ⊗[A] B) ∧
          (ModuleCat.extendScalars.{u, u, u} (algebraMap A' (A' ⊗[A] B))).ReflectsIsomorphisms ∧
          (∀ (M' : Type u) [AddCommGroup M'] [Module A' M'],
            IsAmitsurExact A' (A' ⊗[A] B) M')))) ∧
    -- Part 2: Non-flat trivial square-zero extension family B = S ⊕ (S / xS) for any
    --         non-zero-divisor non-unit x ∈ R and faithfully flat R-algebra S.
    (∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
      (x : R), x ∈ nonZeroDivisors R → ¬ IsUnit x →
        HasFaithfullyFlatRefinement R (SqZeroExtAlg R S x) ∧
        IsEffectiveDescentMorphism R (SqZeroExtAlg R S x) ∧
        IsPureAlgebra R (SqZeroExtAlg R S x) ∧
        ¬ Module.Flat R (SqZeroExtAlg R S x) ∧
        Nonempty (Retract
          (ModuleCat.of R (SqZeroExtAlg R S x))
          (MonoidalCategory.tensorObj
            (ModuleCat.of R S) (ModuleCat.of R (SqZeroExtAlg R S x)))) ∧
        (∀ [HasDerivedCategory.{w} (ModuleCat.{u} R)],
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
                (ModuleCat.of R S) (ModuleCat.of R (SqZeroExtAlg R S x))))) ∧
        (InThickTensorIdealMod R (ModuleCat.of R (SqZeroExtAlg R S x)) (ModuleCat.of R R) →
          InThickTensorIdealMod R (ModuleCat.of R S) (ModuleCat.of R R)) ∧
        (∀ (𝒯 : Type v) [Category.{w} 𝒯]
          [Preadditive 𝒯] [HasZeroObject 𝒯] [HasShift 𝒯 ℤ]
          [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] [MonoidalCategory 𝒯]
          (L : ModuleCat.{u} R ⥤ 𝒯),
          Nonempty (L.obj (MonoidalCategory.tensorObj
              (ModuleCat.of R S) (ModuleCat.of R (SqZeroExtAlg R S x))) ≅
            MonoidalCategory.tensorObj
              (L.obj (ModuleCat.of R S)) (L.obj (ModuleCat.of R (SqZeroExtAlg R S x)))) →
          (∀ I : ObjectProperty 𝒯,
            IsThickTriangulatedTensorIdeal I →
            I (L.obj (ModuleCat.of R S)) →
            I (L.obj (ModuleCat.of R (SqZeroExtAlg R S x)))) ∧
          (InThickTriangulatedTensorIdeal (L.obj (ModuleCat.of R (SqZeroExtAlg R S x)))
              (L.obj (ModuleCat.of R R)) →
            InThickTriangulatedTensorIdeal (L.obj (ModuleCat.of R S))
              (L.obj (ModuleCat.of R R))))) ∧
    -- Part 3: Concrete witnesses: Int[X] with x = X, S = Int[X], and universal Zelich-base
    --         family over MvPolynomial Nat k (any integral domain k) with x = X 0.
    (HasFaithfullyFlatRefinement (Polynomial ℤ)
        (SqZeroExtAlg (Polynomial ℤ) (Polynomial ℤ) Polynomial.X) ∧
      IsEffectiveDescentMorphism (Polynomial ℤ)
        (SqZeroExtAlg (Polynomial ℤ) (Polynomial ℤ) Polynomial.X) ∧
      IsPureAlgebra (Polynomial ℤ)
        (SqZeroExtAlg (Polynomial ℤ) (Polynomial ℤ) Polynomial.X) ∧
      ¬ Module.Flat (Polynomial ℤ)
        (SqZeroExtAlg (Polynomial ℤ) (Polynomial ℤ) Polynomial.X)) ∧
    (∀ (k : Type u) [CommRing k] [IsDomain k]
      (S : Type u) [CommRing S] [Algebra (MvPolynomial ℕ k) S]
      [Module.FaithfullyFlat (MvPolynomial ℕ k) S],
      IsEffectiveDescentMorphism (MvPolynomial ℕ k)
        (SqZeroExtAlg (MvPolynomial ℕ k) S (MvPolynomial.X 0)) ∧
      ¬ Module.Flat (MvPolynomial ℕ k)
        (SqZeroExtAlg (MvPolynomial ℕ k) S (MvPolynomial.X 0)) ∧
      (InThickTensorIdealMod (MvPolynomial ℕ k)
          (ModuleCat.of (MvPolynomial ℕ k) (SqZeroExtAlg (MvPolynomial ℕ k) S (MvPolynomial.X 0)))
          (ModuleCat.of (MvPolynomial ℕ k) (MvPolynomial ℕ k)) →
        InThickTensorIdealMod (MvPolynomial ℕ k)
          (ModuleCat.of (MvPolynomial ℕ k) S)
          (ModuleCat.of (MvPolynomial ℕ k) (MvPolynomial ℕ k)))) := by
  sorry

end

end OMA.S_mo_474757
