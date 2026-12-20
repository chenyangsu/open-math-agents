import Mathlib

/-!
# Minimal Betti numbers of simply-connected threefolds with trivial canonical class

Source: https://mathoverflow.net/questions/438252
Credit: @chenyangsu

The question: a threefold is a compact complex manifold of complex dimension three.
For a simply-connected threefold with trivial canonical class one has `b₂ ≥ 0` and
`b₃ ≥ 2`. Is there a simply-connected threefold with trivial canonical class and
Betti numbers `b₂ = 0`, `b₃ = 2`?

Conventions.
* A compact complex threefold is a compact Hausdorff, second countable topological space
  with an atlas of charts to `ℂ³` whose transition maps are holomorphic
  (`IsManifold 𝓘(ℂ, ℂ³) ω`, i.e. complex analytic).
* Simply connected is Mathlib's `SimplyConnectedSpace` (nonempty, path connected,
  trivial fundamental groupoid); in particular the threefold is connected.
* Trivial canonical class means the canonical bundle `K = Λ³ T*^{1,0}` is holomorphically
  trivial, i.e. there is a nowhere-vanishing holomorphic `3`-form. It is encoded in charts:
  for every chart a holomorphic map to complex-trilinear alternating forms on `ℂ³`, the
  local forms agree under pullback by the holomorphic transition maps, and none vanishes.
  (The weaker reading `c₁ = 0` would make the question trivial: for simply-connected `X`
  with `b₂ = 0` one has `H²(X; ℤ) = 0`, and the Calabi-Eckmann structure on `S³ × S³`
  would answer it. The source remarks that such a threefold cannot be projective, and the
  comments discuss holomorphic triviality, so the holomorphic reading is the intended one.)
* The Betti number `bᵢ` is the dimension of rational singular homology `Hᵢ(X; ℚ)`.

Status: no answer on MathOverflow. Lu and Tian, and Friedman, construct such complex
structures with trivial canonical bundle on connected sums of `k ≥ 2` copies of `S³ × S³`
(`b₃ = 2k ≥ 4`); the case `b₃ = 2` is the open one.
-/

namespace OMA.S_mo_438252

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
      bettiNumber X 2 = 0 ∧ bettiNumber X 3 = 2 := by
  sorry

end OMA.S_mo_438252
