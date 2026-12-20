import Mathlib

/-!
# When is the albanese map an embedding

Source: https://mathoverflow.net/questions/455091
Credit: @chenyangsu (building on the intrinsic scheme-theoretic plan of @Cameron-Lyons)

Let `S` be a surface (more generally, a proper or locally of finite type scheme) over a field `K`.
We formalize the intrinsic scheme-theoretic criterion characterizing when the Albanese morphism
`α : S ⟶ A` into the Albanese torsor `A` is a closed immersion (for proper `S`) or a locally
closed immersion (for locally of finite type `S`):

1. An abelian-variety torsor (`AbelianTorsor K`) over `K` is a proper, geometrically integral
   `K`-scheme `T` equipped with a simply transitive action of a proper, geometrically integral
   `K`-group scheme `G` (automatically commutative and smooth by Mathlib's
   `isCommMonObj_of_isProper_of_geometricallyIntegral` and `smooth_of_grpObj`).
2. An Albanese morphism (`IsAlbaneseMorphism A α`) is a `K`-morphism `α : S ⟶ A.carrier` into an
   abelian-variety torsor `A` that is initial among all `K`-morphisms from `S` into
   abelian-variety torsors over `K`.
3. A `K`-scheme `S` separates geometric dual-number points (`SeparatesGeometricDualPoints K S`)
   if every pair of distinct `K`-morphisms `Spec (DualNumber (AlgebraicClosure K)) ⟶ S`
   (encoding pairs of geometric points and geometric tangent vectors) is separated by some
   `K`-morphism from `S` into an abelian-variety torsor over `K`.

The main theorem establishes:
- For any proper `K`-scheme `S` (in particular any proper surface over `K`), an Albanese morphism
  `α : S ⟶ A.carrier` is a closed immersion if and only if `S` satisfies the purely intrinsic
  condition `SeparatesGeometricDualPoints K S`.
- For any locally of finite type `K`-scheme `S`, an Albanese morphism `α : S ⟶ A.carrier` is a
  locally closed immersion (`IsImmersion`) if and only if `α` factors as a proper morphism into
  some open subscheme of `A` and `S` satisfies `SeparatesGeometricDualPoints K S`.
-/

namespace OMA.S_mo_455091

open AlgebraicGeometry CategoryTheory

universe u

/-- A torsor under an abelian variety (a proper, geometrically integral group scheme) over `K`.
The acting group scheme is automatically commutative and smooth over `K`. -/
structure AbelianTorsor (K : Type u) [Field K] where
  /-- The underlying `K`-scheme of the torsor. -/
  carrier : Over (Spec (CommRingCat.of K))
  /-- The acting abelian variety over `K`. -/
  group : Over (Spec (CommRingCat.of K))
  /-- The group scheme structure on `group`. -/
  grpObj : GrpObj group
  /-- `group` is proper over `K`. -/
  group_proper : IsProper group.hom
  /-- `group` is geometrically integral over `K`. -/
  group_geometricallyIntegral : GeometricallyIntegral group.hom
  /-- The action of `group` on `carrier`. -/
  action : letI := grpObj; ModObj group carrier
  /-- The action is simply transitive: `(g, t) ↦ (g • t, t)` is an isomorphism. -/
  isIso_leftSMul : letI := grpObj; letI := action; IsIso (ModObj.leftSMul group carrier)
  /-- `carrier` is proper over `K`. -/
  carrier_proper : IsProper carrier.hom
  /-- `carrier` is geometrically integral over `K`. -/
  carrier_geometricallyIntegral : GeometricallyIntegral carrier.hom

/-- A `K`-morphism `α : S ⟶ A.carrier` into an abelian-variety torsor `A` is an Albanese morphism
if every `K`-morphism from `S` into any abelian-variety torsor `T` over `K` factors uniquely
through `α`. -/
def IsAlbaneseMorphism {K : Type u} [Field K] {S : Over (Spec (CommRingCat.of K))}
    (A : AbelianTorsor K) (α : S ⟶ A.carrier) : Prop :=
  ∀ (T : AbelianTorsor K) (g : S ⟶ T.carrier), ∃! h : A.carrier ⟶ T.carrier, α ≫ h = g

/-- The `K`-scheme `Spec (K̄[ε]/(ε²))` of geometric dual numbers over `K`. -/
noncomputable def geometricDualNumberScheme (K : Type u) [Field K] :
    Over (Spec (CommRingCat.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber (AlgebraicClosure K)))))

/-- A `K`-scheme `S` separates geometric dual-number points via abelian-variety torsors if any
two distinct `K`-morphisms `Spec (K̄[ε]/(ε²)) ⟶ S` are separated by some `K`-morphism from `S`
into an abelian-variety torsor over `K`. -/
def SeparatesGeometricDualPoints (K : Type u) [Field K] (S : Over (Spec (CommRingCat.of K))) :
    Prop :=
  ∀ x₁ x₂ : geometricDualNumberScheme K ⟶ S,
    x₁ ≠ x₂ → ∃ (T : AbelianTorsor K) (g : S ⟶ T.carrier), x₁ ≫ g ≠ x₂ ≫ g

theorem main :
    (∀ (K : Type u) [Field K] (S : Over (Spec (CommRingCat.of K))) [IsProper S.hom]
        (A : AbelianTorsor K) (α : S ⟶ A.carrier),
        IsAlbaneseMorphism A α →
          (IsClosedImmersion α.left ↔ SeparatesGeometricDualPoints K S)) ∧
    (∀ (K : Type u) [Field K] (S : Over (Spec (CommRingCat.of K))) [LocallyOfFiniteType S.hom]
        (A : AbelianTorsor K) (α : S ⟶ A.carrier),
        IsAlbaneseMorphism A α →
          (IsImmersion α.left ↔
            (∃ (U : A.carrier.left.Opens) (f : S.left ⟶ U), f ≫ U.ι = α.left ∧ IsProper f) ∧
            SeparatesGeometricDualPoints K S)) := by
  sorry

end OMA.S_mo_455091
