import Mathlib

/-!
# General construction of enveloping C*-algebra, left/right-regular representation, etc

Source: https://mathoverflow.net/questions/361249
Asker: Cameron Zwarich
Credit: @chenyangsu (incorporating the relative C*-envelope blueprint from @PianothShaveck)

Formalization of the general relative enveloping C*-algebra construction for an arbitrary
nonunital complex *-algebra `A` and an arbitrary pointwise norm-bounded family of *-homomorphisms
`Φ i : A →⋆ₙₐ[ℂ] B i` into nonunital C*-algebras `B i` (covering groups, crossed products,
groupoids, and Fell bundles uniformly, without requiring a Haar system or trace).

The theorem establishes the existence and uniqueness up to isometric *-isomorphism of the
relative enveloping C*-algebra `(E, j)` together with:
1. Density of `j(A)` in `E`, the exact norm formula `‖j a‖ = ⨆ i, ‖Φ i a‖`, and unique
   factorization of every generating homomorphism `Φ i`.
2. The full characterization and uniqueness for extending dominated *-homomorphisms into any
   nonunital C*-algebra and dominated linear maps into any complex Banach space.
3. Commuting isometric left and right regular representations of `E` and `Eᵐᵒᵖ` on the standard
   `E`-`E`-bimodule `E`, satisfying both bimodule adjoint laws.
4. Persistence by density of all Hilbert-space representation data named in the question:
   intertwining operators, closed invariant subspaces and restricted subrepresentations, cyclic
   vectors and cyclic/essential subspaces, and matrix coefficient functions (with unique
   continuous linear extension, norm bound, Hermitian symmetry, and positive-definiteness).
-/

namespace OMA.S_mo_361249

open scoped InnerProductSpace

universe u v w z

/-- The relative enveloping C*-seminorm on a nonunital complex *-algebra `A` induced by a family
`Φ` of *-homomorphisms into nonunital C*-algebras. -/
noncomputable def envelopingSeminorm
    {A : Type u} [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]
    {ι : Type v} {B : ι → Type w} [∀ i, NonUnitalCStarAlgebra (B i)]
    (Φ : ∀ i, A →⋆ₙₐ[ℂ] B i) (a : A) : ℝ :=
  ⨆ i : ι, ‖Φ i a‖

/-- A family of *-homomorphisms into C*-algebras is pointwise norm-bounded if for every element
`a : A` the set of norms `{‖Φ i a‖ | i : ι}` is bounded above. -/
def IsPointwiseNormBounded
    {A : Type u} [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]
    {ι : Type v} {B : ι → Type w} [∀ i, NonUnitalCStarAlgebra (B i)]
    (Φ : ∀ i, A →⋆ₙₐ[ℂ] B i) : Prop :=
  ∀ a : A, BddAbove (Set.range fun i : ι => ‖Φ i a‖)

/-- A bounded linear operator `T : H →L[ℂ] K` intertwines Hilbert-space *-representations `π`
and `ρ`. -/
def IsIntertwiner
    {R : Type*} [NonUnitalRing R] [StarRing R] [Module ℂ R]
    [SMulCommClass ℂ R R] [IsScalarTower ℂ R R] [StarModule ℂ R]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : R →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : R →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (T : H →L[ℂ] K) : Prop :=
  ∀ a : R, T.comp (π a) = (ρ a).comp T

/-- A subspace `W` of `H` is invariant under a Hilbert-space *-representation `π`. -/
def IsInvariantSubspace
    {R : Type*} [NonUnitalRing R] [StarRing R] [Module ℂ R]
    [SMulCommClass ℂ R R] [IsScalarTower ℂ R R] [StarModule ℂ R]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : R →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (W : Submodule ℂ H) : Prop :=
  ∀ a : R, ∀ w ∈ W, π a w ∈ W

/-- A vector `ξ : H` is cyclic for a Hilbert-space *-representation `π` if its orbit
`{π a ξ | a : R}` is dense in `H`. -/
def IsCyclicVector
    {R : Type*} [NonUnitalRing R] [StarRing R] [Module ℂ R]
    [SMulCommClass ℂ R R] [IsScalarTower ℂ R R] [StarModule ℂ R]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : R →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H) : Prop :=
  DenseRange fun a : R => π a ξ

/-- The matrix coefficient function `a ↦ ⟪ξ, π a η⟫_ℂ` of a Hilbert-space *-representation `π`
at vectors `ξ, η : H`. -/
noncomputable def matrixCoeff
    {R : Type*} [NonUnitalRing R] [StarRing R] [Module ℂ R]
    [SMulCommClass ℂ R R] [IsScalarTower ℂ R R] [StarModule ℂ R]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : R →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ η : H) (a : R) : ℂ :=
  ⟪ξ, π a η⟫_ℂ

theorem main :
    ∀ (A : Type u) [NonUnitalRing A] [StarRing A] [Module ℂ A]
      [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]
      (ι : Type v) (B : ι → Type w) [∀ i, NonUnitalCStarAlgebra (B i)]
      (Φ : ∀ i, A →⋆ₙₐ[ℂ] B i),
      IsPointwiseNormBounded Φ →
      ∃ (E : Type (max v w)) (_ : NonUnitalCStarAlgebra E) (j : A →⋆ₙₐ[ℂ] E),
        DenseRange j ∧
        (∀ a : A, ‖j a‖ = envelopingSeminorm Φ a) ∧
        (∀ i : ι, ∃! ΦE : E →⋆ₙₐ[ℂ] B i, ΦE.comp j = Φ i) ∧
        (∀ (C : Type z) [NonUnitalCStarAlgebra C] (ψ : A →⋆ₙₐ[ℂ] C),
          ((∃ ψE : E →⋆ₙₐ[ℂ] C, ψE.comp j = ψ) ↔
            ∀ a : A, ‖ψ a‖ ≤ envelopingSeminorm Φ a) ∧
          (∀ ψ₁ ψ₂ : E →⋆ₙₐ[ℂ] C,
            ψ₁.comp j = ψ → ψ₂.comp j = ψ → ψ₁ = ψ₂) ∧
          (∀ ψE : E →⋆ₙₐ[ℂ] C, ∀ x : E, ‖ψE x‖ ≤ ‖x‖)) ∧
        (∀ (V : Type z) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
          (f : A →ₗ[ℂ] V),
          ((∃ fE : E →L[ℂ] V, ∀ a : A, fE (j a) = f a) ↔
            ∃ M : ℝ, 0 ≤ M ∧ ∀ a : A, ‖f a‖ ≤ M * envelopingSeminorm Φ a) ∧
          (∀ M : ℝ, 0 ≤ M → (∀ a : A, ‖f a‖ ≤ M * envelopingSeminorm Φ a) →
            ∃ fE : E →L[ℂ] V, (∀ a : A, fE (j a) = f a) ∧ ‖fE‖ ≤ M) ∧
          (∀ f₁ f₂ : E →L[ℂ] V,
            (∀ a : A, f₁ (j a) = f a) → (∀ a : A, f₂ (j a) = f a) → f₁ = f₂)) ∧
        (∀ (E' : Type z) [NonUnitalCStarAlgebra E'] (j' : A →⋆ₙₐ[ℂ] E'),
          DenseRange j' → (∀ a : A, ‖j' a‖ = envelopingSeminorm Φ a) →
            ∃ e : E ≃⋆ₐ[ℂ] E',
              e.toNonUnitalStarAlgHom.comp j = j' ∧
              (∀ x : E, ‖e x‖ = ‖x‖) ∧
              ∀ e' : E ≃⋆ₐ[ℂ] E', e'.toNonUnitalStarAlgHom.comp j = j' → e' = e) ∧
        (∃ (L : E →ₙₐ[ℂ] (E →L[ℂ] E)) (R : Eᵐᵒᵖ →ₙₐ[ℂ] (E →L[ℂ] E)),
          (∀ a x : E, L a x = a * x) ∧
          (∀ (b : Eᵐᵒᵖ) (x : E), R b x = x * MulOpposite.unop b) ∧
          (∀ (a : E) (b : Eᵐᵒᵖ), (L a).comp (R b) = (R b).comp (L a)) ∧
          (∀ a : E, ‖L a‖ = ‖a‖) ∧
          (∀ b : Eᵐᵒᵖ, ‖R b‖ = ‖b‖) ∧
          (∀ a x y : E, star (L a x) * y = star x * L (star a) y) ∧
          (∀ (b : Eᵐᵒᵖ) (x y : E), R b x * star y = x * star (R (star b) y))) ∧
        (∀ (H : Type z) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (K : Type z) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
          (πE : E →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρE : E →⋆ₙₐ[ℂ] (K →L[ℂ] K)),
          (∀ T : H →L[ℂ] K,
            IsIntertwiner πE ρE T ↔ IsIntertwiner (πE.comp j) (ρE.comp j) T) ∧
          (∀ W : Submodule ℂ H, IsClosed (W : Set H) →
            (IsInvariantSubspace πE W ↔ IsInvariantSubspace (πE.comp j) W)) ∧
          (∀ (W : Submodule ℂ H) [CompleteSpace W],
            IsInvariantSubspace (πE.comp j) W →
              ∃ πW : E →⋆ₙₐ[ℂ] (W →L[ℂ] W),
                IsIntertwiner πW πE W.subtypeL ∧
                ∀ πW' : E →⋆ₙₐ[ℂ] (W →L[ℂ] W),
                  IsIntertwiner (πW'.comp j) (πE.comp j) W.subtypeL → πW' = πW) ∧
          (∀ ξ : H,
            closure (Set.range fun x : E => πE x ξ) =
              closure (Set.range fun a : A => πE (j a) ξ)) ∧
          (∀ ξ : H, IsCyclicVector πE ξ ↔ IsCyclicVector (πE.comp j) ξ) ∧
          ((Submodule.span ℂ {v : H | ∃ x : E, ∃ ξ : H, πE x ξ = v}).topologicalClosure =
            (Submodule.span ℂ {v : H | ∃ a : A, ∃ ξ : H, πE (j a) ξ = v}).topologicalClosure) ∧
          (∀ ξ η : H,
            (∃ φ : E →L[ℂ] ℂ,
              (∀ x : E, φ x = matrixCoeff πE ξ η x) ∧
              ‖φ‖ ≤ ‖ξ‖ * ‖η‖ ∧
              ∀ ψ : E →L[ℂ] ℂ,
                (∀ a : A, ψ (j a) = matrixCoeff (πE.comp j) ξ η a) → ψ = φ) ∧
            (∀ x : E, matrixCoeff πE ξ η (star x) = star (matrixCoeff πE η ξ x)) ∧
            (∀ x : E, matrixCoeff πE ξ ξ (star x * x) = ((‖πE x ξ‖ ^ 2 : ℝ) : ℂ))) ∧
          (∀ (πE' : E →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ η : H),
            (∀ x : E, matrixCoeff πE ξ η x = matrixCoeff πE' ξ η x) ↔
              (∀ a : A, matrixCoeff (πE.comp j) ξ η a = matrixCoeff (πE'.comp j) ξ η a))) := by
  sorry

end OMA.S_mo_361249
