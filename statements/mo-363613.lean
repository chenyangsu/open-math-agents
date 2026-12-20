import Mathlib

/-!
# Infinite-dimensional torsion-free $F_\infty$-group not containing $F$

Source: https://mathoverflow.net/questions/363613
Credit: @chenyangsu

Stefan Witzel asks whether there is a group `G` such that
1. the cohomological dimension of `G` is infinite, `cd(G) = ∞`;
2. `G` is torsion-free;
3. `G` is of type `F_∞`;
4. `G` does not contain an isomorphic copy of Thompson's group `F`.
The question has no answers on MathOverflow. The same question appears as Kourovka Notebook
Problem 21.140 (Witzel, Zaremsky), phrased negatively: must every torsion-free group of type
`F_∞` of infinite cohomological dimension contain a copy of `F`? The source also offers a
stronger variant 4' (no free abelian subgroup of infinite rank); only the main question with
condition 4 is stated here.

Conventions (standard, following Brown, Cohomology of Groups, VIII.2 and VIII.7):
* `cd(G)` is the projective dimension of the trivial left `ℤ[G]`-module `ℤ`, computed with
  Mathlib's `CategoryTheory.projectiveDimension` in `ModuleCat (MonoidAlgebra ℤ G)`; the value
  `⊤` means that no finite bound exists, i.e. `cd(G) = ∞`. This is the same convention as the
  accepted statement `wp-eilenberg-ganea-conjecture`.
* torsion-free means that the only element of finite order is the identity.
* type `F_∞` means that `G` admits an Eilenberg–MacLane space `K(G, 1)` which is a CW complex
  with finitely many cells in each dimension. A `K(G, 1)` is encoded, as in
  `wp-eilenberg-ganea-conjecture`, as a path-connected Hausdorff CW complex with fundamental
  group isomorphic to `G` that has a contractible covering space (its universal cover), so all
  higher homotopy groups vanish.
* Thompson's group `F` is given by its standard infinite presentation
  `⟨x₀, x₁, x₂, … | xᵢ⁻¹ xₙ xᵢ = xₙ₊₁ for i < n⟩`
  (Cannon–Floyd–Parry, Introductory notes on Richard Thompson's groups, Enseign. Math. 42
  (1996), §3, which also gives the equivalent finite presentation
  `⟨A, B | [AB⁻¹, A⁻¹BA], [AB⁻¹, A⁻²BA²]⟩`), as a `PresentedGroup` on `FreeGroup ℕ`.
* `G` contains a copy of `F` iff there is an injective group homomorphism `F →* G`.
* groups and spaces live in `Type`; a group of type `F_∞` is finitely generated, hence
  countable, so this loses no generality.

The question asks for the existence of such a group, so `main` asserts existence.
-/

namespace OMA.S_mo_363613

noncomputable section

open Topology

/-- Cohomological dimension: projective dimension of the trivial integral left
group-ring module `ℤ`. -/
def cohomologicalDimension (G : Type) [Group G] : WithBot ℕ∞ :=
  CategoryTheory.projectiveDimension
    (ModuleCat.of (MonoidAlgebra ℤ G) (Representation.trivial ℤ G ℤ).asModule)

/-- `G` is of type `F_∞`: it has a CW Eilenberg–MacLane space `K(G, 1)` with finitely many
cells in every dimension. -/
def IsTypeFInfty (G : Type) [Group G] : Prop :=
  ∃ (Space : Type) (_ : TopologicalSpace Space) (_ : T2Space Space)
    (_ : Topology.CWComplex (Set.univ : Set Space)),
    (∀ degree : ℕ, Finite (Topology.CWComplex.cell (Set.univ : Set Space) degree)) ∧
    PathConnectedSpace Space ∧
    ∃ basepoint : Space, Nonempty (FundamentalGroup Space basepoint ≃* G) ∧
    ∃ (Cover : Type) (_ : TopologicalSpace Cover), ContractibleSpace Cover ∧
    ∃ projection : Cover → Space, IsCoveringMap projection ∧ Function.Surjective projection

/-- The defining relators `xᵢ⁻¹ xₙ xᵢ xₙ₊₁⁻¹` (for `i < n`) of Thompson's group `F`. -/
def thompsonRels : Set (FreeGroup ℕ) :=
  {r | ∃ i n : ℕ, i < n ∧
    r = (FreeGroup.of i)⁻¹ * FreeGroup.of n * FreeGroup.of i * (FreeGroup.of (n + 1))⁻¹}

/-- Thompson's group `F = ⟨x₀, x₁, … | xᵢ⁻¹ xₙ xᵢ = xₙ₊₁ (i < n)⟩`. -/
abbrev ThompsonF : Type := PresentedGroup thompsonRels

/-- MathOverflow 363613: there is a torsion-free group of type `F_∞` with infinite
cohomological dimension that contains no subgroup isomorphic to Thompson's group `F`. -/
theorem main :
    ∃ (G : Type) (_ : Group G),
      cohomologicalDimension G = ⊤ ∧
      (∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) ∧
      IsTypeFInfty G ∧
      ¬ ∃ f : ThompsonF →* G, Function.Injective f := by
  sorry

end

end OMA.S_mo_363613
