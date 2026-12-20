import Mathlib

/-!
# The number of minimal components of a dynamical system via invariants of the crossed product C*-algebra

Source: https://mathoverflow.net/questions/338093
Credit: @chenyangsu

For a compact Hausdorff space `X` and a homeomorphism `α : X ≃ₜ X`, the induced action of `ℤ` on
`C(X, ℂ)` generates the full crossed product C*-algebra `C*(X, α)`. The MathOverflow post by
Ali Taghavi asks two questions: first, an informal question about dynamical systems whose
minimality is hard to prove directly while simplicity of `C*(X, α)` is accessible to establish;
and second (matching the title), whether there are concrete dynamical systems with a finite
number of minimal components such that this number can be precisely observed in `C*(X, α)`.

We formalize the mathematical content of the second question for every finite `n ≥ 1`: there
exists a connected compact Hausdorff dynamical system `(X, α)` with an infinite orbit and
exact count `n` of minimal components, such that a full crossed product `C*(X, α)` exists and
every realization `A` of `C*(X, α)` is noncommutative and has character space
`WeakDual.characterSpace ℂ A` with exact count `n` of connected components.
Requiring `ConnectedSpace X` and noncommutativity of `A` excludes trivial finite or
disconnected constructions.

Conventions:
- A minimal component (`IsMinimalComponent`) is a nonempty closed `α`-invariant subset `M ⊆ X`
  with no proper nonempty closed `α`-invariant subset.
- A covariant pair (`IsCovariantPair`) in a unital C*-algebra `B` is a unital *-algebra
  homomorphism `π : C(X, ℂ) →⋆ₐ[ℂ] B` and a unitary `u : unitary B` satisfying
  `u * π f * u* = π (f ∘ α⁻¹)` for all `f : C(X, ℂ)`.
- A full crossed product (`IsFullCrossedProduct`) is a unital C*-algebra `A` with a covariant
  pair `(ι, u)` satisfying the universal property for covariant pairs into unital C*-algebras.
-/

namespace OMA.S_mo_338093

/-- A minimal component (minimal closed invariant nonempty subset) of a topological dynamical
system `(X, α)`. -/
def IsMinimalComponent {X : Type} [TopologicalSpace X] (α : X ≃ₜ X) (M : Set X) : Prop :=
  M.Nonempty ∧ IsClosed M ∧ α '' M = M ∧
    ∀ K : Set X, K.Nonempty → IsClosed K → α '' K = K → K ⊆ M → K = M

/-- A covariant pair for the dynamical system `(X, α)` in a unital complex C*-algebra `B`:
a unital *-homomorphism `π : C(X, ℂ) →⋆ₐ[ℂ] B` and a unitary `u` implementing `f ↦ f ∘ α⁻¹`. -/
def IsCovariantPair {X : Type} [TopologicalSpace X] [CompactSpace X] (α : X ≃ₜ X)
    {B : Type} [CStarAlgebra B] (π : C(X, ℂ) →⋆ₐ[ℂ] B) (u : unitary B) : Prop :=
  ∀ f : C(X, ℂ), (u : B) * π f * star (u : B) = π (f.comp (α.symm : C(X, X)))

/-- The universal property characterizing the full crossed product C*-algebra `C*(X, α)`. -/
def IsFullCrossedProduct {X : Type} [TopologicalSpace X] [CompactSpace X] (α : X ≃ₜ X)
    (A : Type) [CStarAlgebra A] (ι : C(X, ℂ) →⋆ₐ[ℂ] A) (u : unitary A) : Prop :=
  IsCovariantPair α ι u ∧
    ∀ (B : Type) [CStarAlgebra B] (π : C(X, ℂ) →⋆ₐ[ℂ] B) (v : unitary B),
      IsCovariantPair α π v →
        ∃! Φ : A →⋆ₐ[ℂ] B, Φ.comp ι = π ∧ Φ (u : A) = (v : B)

/-- For every `n ≥ 1`, there is a connected compact Hausdorff dynamical system `(X, α)` with
an infinite orbit and exactly `n` minimal components such that its full crossed product
C*-algebra `A = C*(X, α)` exists, is noncommutative, and has character space with exactly `n`
connected components. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
        (_ : ConnectedSpace X) (α : X ≃ₜ X),
        (∃ x : X, Set.Infinite (Set.range (fun k : ℕ => α^[k] x))) ∧
        Nonempty ({M : Set X | IsMinimalComponent α M} ≃ Fin n) ∧
        (∃ (A : Type) (_ : CStarAlgebra A) (ι : C(X, ℂ) →⋆ₐ[ℂ] A) (u : unitary A),
          IsFullCrossedProduct α A ι u) ∧
        (∀ (A : Type) [CStarAlgebra A] (ι : C(X, ℂ) →⋆ₐ[ℂ] A) (u : unitary A),
          IsFullCrossedProduct α A ι u →
            (¬ ∀ a b : A, a * b = b * a) ∧
            Nonempty (ConnectedComponents (WeakDual.characterSpace ℂ A) ≃ Fin n)) := by
  sorry

end OMA.S_mo_338093
