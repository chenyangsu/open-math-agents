import Mathlib

/-!
# Betti numbers of threefolds with trivial canonical class

Source: https://mathoverflow.net/questions/438436
Credit: @chenyangsu

The question: let `M` be a simply-connected compact complex manifold of complex dimension
three with trivial canonical class. Its independent Betti numbers are `b₂` and `b₃`.
For `b₂ = 0`, Lu and Tian construct examples with `b₃ = 4, 6, 8, …`. Is there a known
example with `b₂ = 1` and `b₃ = 2`? We state the existence of such a threefold.

Conventions.
* A compact complex threefold is a compact Hausdorff, second countable topological space
  with an atlas of charts to `ℂ³` whose transition maps are holomorphic
  (`IsManifold 𝓘(ℂ, ℂ³) ω`, i.e. complex analytic). No Kähler condition is imposed:
  the source allows non-Kähler threefolds (Kähler ones are Calabi-Yau threefolds).
* Simply connected is Mathlib's `SimplyConnectedSpace` (nonempty, path connected,
  trivial fundamental groupoid); in particular the threefold is connected.
* Trivial canonical class means the canonical bundle `K = Λ³ T*^{1,0}` is holomorphically
  trivial, i.e. there is a nowhere-vanishing holomorphic `3`-form. It is encoded in charts:
  for every chart a holomorphic map to complex-trilinear alternating forms on `ℂ³`, the
  local forms agree under pullback by the holomorphic transition maps, and none vanishes.
  This is the reading of the source: its comments rule out the Calabi-Eckmann structure on
  `S³ × S³` because its canonical class is not trivial, although there `H²(S³ × S³; ℤ) = 0`
  forces `c₁ = 0`.
* The Betti number `bᵢ` is the dimension of rational singular homology `Hᵢ(X; ℚ)`.

Status: no answer on MathOverflow. In the comments Joel Fine notes `b₃ ≥ 2` always (real and
imaginary parts of the holomorphic volume form) and cites Fine and Panov (arXiv:0905.3237),
who give complex structures with trivial canonical bundle on `2(S³ × S³) # (S² × S⁴)`,
with `b₂ = 1` and `b₃ = 4`. A Kähler example would be a rigid Calabi-Yau threefold with
`h¹'¹ = 1`; none is known.
-/

namespace OMA.S_mo_438436

open AlgebraicTopology
open scoped ContDiff Manifold

/-- Complex coordinates `ℂ³`. -/
abbrev C3 := Fin 3 → ℂ

/-- A compact complex manifold of complex dimension three. -/
structure CompactComplexThreefold where
  carrier : Type
  [topology : TopologicalSpace carrier]
  [charted : ChartedSpace C3 carrier]
  [analytic : IsManifold 𝓘(ℂ, C3) ω carrier]
  [compact : CompactSpace carrier]
  [hausdorff : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]

instance (X : CompactComplexThreefold) : TopologicalSpace X.carrier := X.topology
instance (X : CompactComplexThreefold) : ChartedSpace C3 X.carrier := X.charted
instance (X : CompactComplexThreefold) : IsManifold 𝓘(ℂ, C3) ω X.carrier := X.analytic
instance (X : CompactComplexThreefold) : CompactSpace X.carrier := X.compact
instance (X : CompactComplexThreefold) : T2Space X.carrier := X.hausdorff
instance (X : CompactComplexThreefold) : SecondCountableTopology X.carrier :=
  X.secondCountable

/-- The charts of the atlas of `X`. -/
abbrev Chart (X : CompactComplexThreefold) := {e // e ∈ atlas C3 X.carrier}

/-- A nowhere-vanishing holomorphic `3`-form on `X` (a trivialisation of the canonical
bundle), given in charts and compatible under pullback by the transition maps. -/
structure HolomorphicVolumeForm (X : CompactComplexThreefold) where
  form : Chart X → C3 → C3 [⋀^Fin 3]→L[ℂ] ℂ
  holomorphic : ∀ e, AnalyticOnNhd ℂ (form e) e.val.target
  compatible : ∀ (e e' : Chart X) (z : C3),
    z ∈ e.val.target → e.val.symm z ∈ e'.val.source →
    let transition := fun w : C3 => e'.val (e.val.symm w)
    (form e' (transition z)).compContinuousLinearMap (fderiv ℂ transition z) = form e z
  nowhere_zero : ∀ e z, z ∈ e.val.target → form e z ≠ 0

/-- The `i`-th Betti number: the dimension of rational singular homology in degree `i`. -/
noncomputable def bettiNumber (X : CompactComplexThreefold) (i : ℕ) : ℕ :=
  Module.finrank ℚ
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of X.carrier))

theorem main : ∃ X : CompactComplexThreefold,
    SimplyConnectedSpace X.carrier ∧ Nonempty (HolomorphicVolumeForm X) ∧
      bettiNumber X 2 = 1 ∧ bettiNumber X 3 = 2 := by
  sorry

end OMA.S_mo_438436
