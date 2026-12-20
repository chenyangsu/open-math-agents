import Mathlib

/-!
# Infinite dimensional homology theory for submanifolds of Hilbert and Banach spaces

Source: https://mathoverflow.net/questions/453654
Credit: @chenyangsu (blueprint notes by @PianothShaveck)

The question (posed by 0x11111, no answers or comments as of 2026-12-20) asks whether there is a sensible
`Hilbert homology theory` for spaces such as zero sets of polynomials on `l_2`, with infinite dimensional cells,
in which the homology groups are Hilbert spaces and the boundary maps are operators between Hilbert spaces.

The question itself is open ended. This file states one precise, checkable obstruction for the most direct
reading: an ordinary covariant functorial theory defined on all topological spaces. The degree `n` part `H_n` of
such a theory assigns to each topological space `X` a complex Hilbert space `H X` and to each continuous map
`f : X ⟶ Y` a bounded linear operator `H f : H X →L[ℂ] H Y`, with `H (𝟙 X) = id` and `H (f ≫ g) = H g ∘ H f`.

`main` asserts that every such assignment identifies all parallel maps: `H f = H g` for any two continuous maps
`f g : X ⟶ Y`. So no theory of this kind, in any single degree, can tell two maps apart, and in particular it
cannot have the usual degree zero behaviour on discrete spaces. Applying `main` to each degree separately covers
a whole family `H_n`.

Conventions.
* Spaces are objects of Mathlib's `TopCat.{u}` (any universe); maps are its morphisms (continuous maps).
* Hilbert spaces are types with `NormedAddCommGroup`, `InnerProductSpace ℂ` and `CompleteSpace` instances,
  living in any universe `v`; operators are Mathlib's bounded linear maps `→L[ℂ]`.
* The hypotheses are exactly the functor laws (identities and composition); nothing else is assumed.

The Hilbert structure matters: the Banach-valued functor `X ↦ l^1(π₀ X)` (pushforward of point masses) is a
functor to Banach spaces with contractions that does tell maps between discrete spaces apart. The intended proof
uses the countable disjoint union `Σ (_ : ℕ), X`: a diagonal reindexing map bounds the orbit of a vector under the
inclusions of the copies, greedy signs keep a signed sum of `N` such vectors of size `O(√N)` by the parallelogram
law, and two piecewise maps (using `f` and `g` on opposite copies) send that sum to `N • (H f v - H g v)`.
-/

namespace OMA.S_mo_453654

open CategoryTheory

universe u v

/-- Every functor from topological spaces to complex Hilbert spaces and bounded linear operators sends any two
parallel continuous maps to the same operator. -/
theorem main :
    ∀ (H : TopCat.{u} → Type v)
      [∀ X, NormedAddCommGroup (H X)] [∀ X, InnerProductSpace ℂ (H X)] [∀ X, CompleteSpace (H X)]
      (Hmap : ∀ {X Y : TopCat.{u}}, (X ⟶ Y) → (H X →L[ℂ] H Y)),
      (∀ X : TopCat.{u}, Hmap (𝟙 X) = ContinuousLinearMap.id ℂ (H X)) →
      (∀ {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z), Hmap (f ≫ g) = (Hmap g).comp (Hmap f)) →
      ∀ {X Y : TopCat.{u}} (f g : X ⟶ Y), Hmap f = Hmap g := by
  sorry

end OMA.S_mo_453654
