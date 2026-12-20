import Mathlib

/-!
# Some rational functions on genus two curves

Source: https://mathoverflow.net/questions/293768
Credit: @chenyangsu, following the blueprint of @samuelmichelich

The question (user105346, with the extra condition the author added in the comments):
do all complex curves of genus two admit a holomorphic map to the projective line of
degree `16` with `5` points of ramification index `3`, all with the same image in `ℙ¹`,
and `6` points of ramification index `5`?

The author confirms in the comments that the ramification index of an unramified point is
`1` (simple ramification has index `2`). The comment reads: I actually need an extra
condition: all 5 points with ramification index 3 being mapped to the same point in P^1.
We formalize the question with this condition. The follow-up request for an explicit
description of the curves that do admit such a map (if not all do) is not formalized.

Conventions.
* A complex curve of genus two is a compact connected Riemann surface of genus two: a
  compact, connected, Hausdorff space with an atlas of charts to `ℂ` whose transition maps
  are holomorphic (`IsManifold 𝓘(ℂ, ℂ) ω`), and whose first Betti number (dimension of
  rational singular homology `H₁(X; ℚ)`) is `4`. A compact connected Riemann surface is a
  closed orientable surface, so `b₁ = 2g`, and `b₁ = 4` means genus `2`.
* `ℙ¹(ℂ)` is the one-point compactification `OnePoint ℂ = ℂ ∪ {∞}`, with the affine
  coordinate `w` on `ℂ` and the coordinate `1 / w` near `∞`.
* By GAGA, maps of complex projective curves to `ℙ¹` are the same as holomorphic maps of
  the associated compact Riemann surfaces, so we work with holomorphic maps.
* A holomorphic map `f : X → ℙ¹` is a continuous map whose local expressions are
  holomorphic: for every `x`, in the chart of `X` at `x` and the coordinate of `ℙ¹`
  centred at `f x` (that is `w - f x` if `f x ∈ ℂ`, and `1 / w` if `f x = ∞`), the
  composite is complex analytic at the image of `x`.
* The ramification index of `f` at `x` is the order of vanishing (`analyticOrderAt`) of
  this centred local expression at the image of `x`. It is `1` at unramified points.
* `f` has degree `d` if every fibre `f⁻¹(q)` is finite and the ramification indices over
  it sum to `d`. For a nonconstant holomorphic map between compact connected Riemann
  surfaces this sum does not depend on `q` and equals the usual degree. (A constant map
  has every ramification index equal to `⊤`, so it has no finite degree.)

By Riemann-Hurwitz, a degree `16` map from a genus two curve has total ramification
`Σ (e_x - 1) = 2·2 - 2 + 2·16 = 34 = 5·2 + 6·4`, so the `11` listed points are all the
ramification points. Hence it does not matter whether one reads 5 points and 6 points as
exactly or as at least; we use exactly.

Status: no answer on MathOverflow. Jason Starr's comment gives a parameter count that
suggests such maps exist without the extra condition, but no proof is given.
-/

namespace OMA.S_mo_293768

open AlgebraicTopology OnePoint
open scoped ContDiff Manifold

/-- The first Betti number of a space: the dimension of rational singular homology in
degree `1`. -/
noncomputable def firstBettiNumber (X : Type) [TopologicalSpace X] : ℕ :=
  Module.finrank ℚ
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of X))

/-- The coordinate of `ℙ¹` centred at `q`: `p ↦ p - q` if `q ∈ ℂ`, and `p ↦ 1 / p` if
`q = ∞` (with value `0` at `∞`). Values away from a neighbourhood of `q` are irrelevant. -/
noncomputable def centredCoord (q p : OnePoint ℂ) : ℂ :=
  q.elim (p.elim 0 fun w => w⁻¹) fun c => p.elim 0 fun w => w - c

/-- The local expression of `f : X → ℙ¹` near `x`: the chart of `X` at `x`, followed by
`f`, followed by the coordinate of `ℙ¹` centred at `f x`. -/
noncomputable def localExpr {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    (f : X → OnePoint ℂ) (x : X) : ℂ → ℂ :=
  fun z => centredCoord (f x) (f ((chartAt ℂ x).symm z))

/-- A holomorphic map from a Riemann surface to `ℙ¹`: continuous, with complex analytic
local expressions at every point. -/
def IsHolomorphicMap {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    (f : X → OnePoint ℂ) : Prop :=
  Continuous f ∧ ∀ x : X, AnalyticAt ℂ (localExpr f x) (chartAt ℂ x x)

/-- The ramification index of `f` at `x`: the order of vanishing of the centred local
expression at the image of `x` in the chart. -/
noncomputable def ramificationIndex {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    (f : X → OnePoint ℂ) (x : X) : ℕ∞ :=
  analyticOrderAt (localExpr f x) (chartAt ℂ x x)

/-- `f` has degree `d`: every fibre is finite and the ramification indices over it sum
to `d`. -/
def HasDegree {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    (f : X → OnePoint ℂ) (d : ℕ∞) : Prop :=
  ∀ q : OnePoint ℂ, (f ⁻¹' {q}).Finite ∧ ∑ᶠ x ∈ f ⁻¹' {q}, ramificationIndex f x = d

/-- Every compact connected Riemann surface of genus two admits a holomorphic map to `ℙ¹`
of degree `16` with exactly `5` points of ramification index `3`, all with the same image,
and exactly `6` points of ramification index `5`. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
      [CompactSpace X] [T2Space X] [ConnectedSpace X],
      firstBettiNumber X = 4 →
      ∃ f : X → OnePoint ℂ, IsHolomorphicMap f ∧ HasDegree f 16 ∧
        {x | ramificationIndex f x = 3}.encard = 5 ∧
        (∀ x y, ramificationIndex f x = 3 → ramificationIndex f y = 3 → f x = f y) ∧
        {x | ramificationIndex f x = 5}.encard = 6 := by
  sorry

end OMA.S_mo_293768
