import Mathlib

/-!
# Reversibility vs geodesic reversibility for Finsler metrics on the two-sphere

Source: https://mathoverflow.net/questions/118672
Credit: @chenyangsu

Problem (J.C. Álvarez Paiva): give a geodesically reversible Finsler metric on the two-sphere
that is not just the sum of a reversible Finsler metric and an exact `1`-form. We formalize the
mathematical content: such a metric exists. As of the 2021 update to the question and
J.C. Álvarez Paiva, *Rigidity results for geodesically reversible Finsler metrics*
(arXiv:2106.10095), no example is known; the question has no answers.

## Conventions (extrinsic model)

* `S²` is the unit sphere of `E = ℝ³` (`EuclideanSpace ℝ (Fin 3)`). The tangent bundle is
  `TS² = {(x, v) | ‖x‖ = 1, ⟪x, v⟫ = 0}` (predicate `IsTangent`).
* A function on `TS²` is given as `F : E → E → ℝ`; only its values on `TS²` enter the
  geodesic and decomposition conditions. Smoothness of `F` outside the zero section is
  expressed by asking `F` to be `C^∞` on the open set `{(x, v) | v ≠ 0}` of `E × E`. Since
  `TS² ∖ 0` is a closed embedded submanifold of that open set, every function that is smooth on
  `TS² ∖ 0` has such an extension, so nothing is lost.
* `IsFinsler F` is the standard notion: `F(x, 0) = 0`, `F(x, v) > 0` for `v ≠ 0`,
  `F(x, t v) = t F(x, v)` for `t > 0`, and strong convexity: for tangent `v ≠ 0`, `w ≠ 0` at `x`,
  the second derivative of `t ↦ F(x, v + t w)²` at `t = 0` is positive.
* Extremals (geodesics up to orientation-preserving reparametrization, as in the source) are
  smooth regular curves `γ : ℝ → S²` such that on every interval `[a, b]` the first variation
  of the length `∫_a^b F(γ, γ')` vanishes along every smooth variation through curves in `S²`
  with fixed endpoints (`IsExtremal`). `F` is geodesically reversible when the reversed curve
  `t ↦ γ(-t)` of every extremal is again an extremal.
* A smooth function `f` on `S²` is represented by a smooth `f : E → ℝ` (every smooth function on
  `S²` extends to `E`); the exact `1`-form `df` acts on a tangent vector `v` at `x` as
  `fderiv ℝ f x v`. On `S²` closed and exact `1`-forms coincide.
-/

namespace OMA.S_mo_118672

open scoped ContDiff

/-- The ambient Euclidean space `ℝ³`. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- `v` is a tangent vector to the unit sphere at the point `x` of the unit sphere. -/
def IsTangent (x v : E) : Prop :=
  ‖x‖ = 1 ∧ inner ℝ x v = 0

/-- `F` (restricted to the tangent bundle of the unit sphere) is a smooth Finsler metric on `S²`:
smooth outside the zero section, vanishing on the zero section, positive on nonzero vectors,
positively homogeneous of degree one, and strongly convex. -/
def IsFinsler (F : E → E → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun p : E × E => F p.1 p.2) {p : E × E | p.2 ≠ 0} ∧
  (∀ x : E, ‖x‖ = 1 → F x 0 = 0) ∧
  (∀ x v : E, IsTangent x v → v ≠ 0 → 0 < F x v) ∧
  (∀ x v : E, IsTangent x v → ∀ t : ℝ, 0 < t → F x (t • v) = t * F x v) ∧
  (∀ x v w : E, IsTangent x v → IsTangent x w → v ≠ 0 → w ≠ 0 →
    0 < deriv (deriv (fun t : ℝ => F x (v + t • w) ^ 2)) 0)

/-- `γ` is an extremal of the length functional `γ ↦ ∫ F(γ, γ')` of `F` on the unit sphere:
a smooth regular curve in `S²` whose length on every compact interval `[a, b]` has vanishing
first variation along every smooth variation through curves in `S²` fixing the endpoints. -/
def IsExtremal (F : E → E → ℝ) (γ : ℝ → E) : Prop :=
  ContDiff ℝ ∞ γ ∧ (∀ t : ℝ, ‖γ t‖ = 1) ∧ (∀ t : ℝ, deriv γ t ≠ 0) ∧
  ∀ a b : ℝ, a < b → ∀ H : ℝ → ℝ → E,
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => H p.1 p.2) →
    (∀ s t : ℝ, ‖H s t‖ = 1) →
    (∀ t : ℝ, H 0 t = γ t) →
    (∀ s : ℝ, H s a = γ a ∧ H s b = γ b) →
    HasDerivAt (fun s : ℝ => ∫ t in a..b, F (H s t) (deriv (H s) t)) 0 0

/-- `F` is geodesically reversible: reversing the orientation of any extremal yields an
extremal. -/
def GeodesicallyReversible (F : E → E → ℝ) : Prop :=
  ∀ γ : ℝ → E, IsExtremal F γ → IsExtremal F (fun t => γ (-t))

/-- There is a geodesically reversible smooth Finsler metric `F` on the two-sphere that is not
the sum of a reversible Finsler metric `F₀` and an exact `1`-form `df`. -/
theorem main :
    ∃ F : E → E → ℝ, IsFinsler F ∧ GeodesicallyReversible F ∧
      ¬ ∃ (F₀ : E → E → ℝ) (f : E → ℝ),
          IsFinsler F₀ ∧
          (∀ x v : E, IsTangent x v → F₀ x (-v) = F₀ x v) ∧
          ContDiff ℝ ∞ f ∧
          ∀ x v : E, IsTangent x v → F x v = F₀ x v + fderiv ℝ f x v := by
  sorry

end OMA.S_mo_118672
