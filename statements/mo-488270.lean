import Mathlib

/-!
# About the existence of a map related to locally conformally flat manifolds equipped with a constant scalar curvature metric

Source: https://mathoverflow.net/questions/488270
Credit: @chenyangsu

Question (Pedro Roitman).  Let `M` be a simply connected `n`-dimensional locally conformally flat
Riemannian manifold with metric `g`, and let `Φ : M → Sⁿ` be its developing map, a conformal map
to the unit sphere with its round metric `ds₀²` (unique up to Möbius transformations).  Write
`g = ρ⁻² Φ*(ds₀²)` with `ρ` a positive smooth function on `M`.  Suppose that `g` has constant
scalar curvature `n(n-1)`.  Is there a map `Ψ : M → Sⁿ` such that the metric
`h = ρ² Ψ*(ds₀²)` (with the same function `ρ`) also has constant scalar curvature `n(n-1)`?
The asker remarks that for `n = 2` such a `Ψ` exists, and that for `n > 2` it is not clear.
The question has no answers and no comments.

We state the affirmative answer, for every dimension `n ≥ 2` (the case `n = 2` is the asker's
easy case: there `g` has constant curvature `1`, so a local isometry `Ψ` of `(M, g)` into `S²`
gives `h = Φ*(ds₀²)`).

## Conventions

* `M` is a Hausdorff, second countable smooth (`C^∞`) manifold without boundary modelled on
  `E n = EuclideanSpace ℝ (Fin n)`, and it is simply connected (Mathlib's `SimplyConnectedSpace`,
  which includes nonempty and path connected).  Its tangent space at `x` is `E n`, read in the
  preferred chart at `x`.
* A metric is a `C^∞` Riemannian metric on the tangent bundle (Mathlib's
  `ContMDiffRiemannianMetric` with smoothness `∞`); `g.inner x v w` is `g(v, w)` at `x`.
* The unit sphere `Sⁿ` is the set of unit vectors of `E (n+1) = EuclideanSpace ℝ (Fin (n+1))`,
  and its round metric `ds₀²` is the metric induced by the Euclidean inner product.  So a smooth
  map `F : M → Sⁿ` is a smooth map `F : M → E (n+1)` with `‖F x‖ = 1` for all `x`
  (`IsSphereMap`; `Sⁿ` is an embedded submanifold), and the pulled back round metric is
  `F*(ds₀²)(v, w) = ⟪dF v, dF w⟫` (`pullbackRound`).
* Locally conformally flat and the developing map: the theorem quantifies over every smooth map
  `Φ : M → Sⁿ` and every smooth positive `ρ : M → ℝ` with `g = ρ⁻² Φ*(ds₀²)`, i.e. over every
  conformal immersion `Φ` of `(M, g)` into the round sphere together with its conformal factor.
  The existence of such a `Φ` makes `(M, g)` locally conformally flat, and conversely a simply
  connected locally conformally flat manifold has a developing map (Kuiper for `n ≥ 3`;
  uniformization for `n = 2`).  For `n ≥ 3` every such `Φ` is a developing map (Liouville), so
  this is exactly the set of data of the question, with no restriction on which developing map is
  used to define `ρ`.
* Levi-Civita connection: an arbitrary Mathlib `CovariantDerivative` on the tangent bundle which
  is torsion free (`cov.torsion = 0`) and compatible with the metric (`cov.IsMetricCompatible`,
  for the metric in question).  Such a connection exists, and its values on sections that are
  differentiable at a point are uniquely determined there (Koszul formula), so it computes the
  Levi-Civita covariant derivative of the smooth sections used below.
* Curvature: `R(u,v)w = ∇_U ∇_V W - ∇_V ∇_U W - ∇_[U,V] W` at `x`, evaluated on the extensions
  `U, V, W` of `u, v, w` given by `FiberBundle.extend` (smooth near `x`, so by locality and
  tensoriality this is the curvature tensor at `x`).  Mathlib writes `cov σ x v` for `(∇_v σ)(x)`.
* Scalar curvature at `x`: `scal = Σ_{i,j} g(R(e_i, e_j) e_j, e_i)` for a `g`-orthonormal family
  `e_1, …, e_n` of tangent vectors at `x` (a basis, since `dim = n`; the value does not depend on
  the choice).  With these signs the round metric on `Sⁿ`, where `R(u,v)w = g(v,w)u - g(u,w)v`,
  has scalar curvature `n(n-1)`.
* A metric has constant scalar curvature `c` (`HasConstScal`) when, for a Levi-Civita connection,
  the scalar curvature equals `c` at every point, computed in every orthonormal frame.
* `h = ρ² Ψ*(ds₀²)` is required to be a smooth Riemannian metric, i.e. there is a
  `ContMDiffRiemannianMetric` whose value is `ρ² ⟪dΨ v, dΨ w⟫` (this forces `Ψ` to be an
  immersion, which is needed for `h` to be a metric at all).
-/

open Bundle Manifold FiberBundle VectorField
open scoped ContDiff Topology

namespace OMA.S_mo_488270

/-- The model space `ℝⁿ`. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

variable (n M) in
/-- Smooth Riemannian metrics on the tangent bundle of `M`. -/
abbrev SmoothMetric : Type :=
  ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (fun x : M ↦ TangentSpace 𝓘(ℝ, E n) x)

variable (n M) in
/-- Connections (covariant derivatives) on the tangent bundle of `M`. -/
abbrev Conn : Type :=
  CovariantDerivative 𝓘(ℝ, E n) (E n) (fun x : M ↦ TangentSpace 𝓘(ℝ, E n) x)

/-- The curvature `R(u,v)w = ∇_U ∇_V W - ∇_V ∇_U W - ∇_[U,V] W` at `x`, where `U, V, W` are the
extensions of `u, v, w` given by `FiberBundle.extend`. -/
noncomputable def curv (cov : Conn n M) (x : M) (u v w : TangentSpace 𝓘(ℝ, E n) x) :
    TangentSpace 𝓘(ℝ, E n) x :=
  cov (fun y ↦ cov (extend (E n) w) y (extend (E n) v y)) x u
    - cov (fun y ↦ cov (extend (E n) w) y (extend (E n) u y)) x v
    - cov (extend (E n) w) x (mlieBracket 𝓘(ℝ, E n) (extend (E n) u) (extend (E n) v) x)

/-- `cov` is the Levi-Civita connection of `g`: torsion free and compatible with `g`. -/
def IsLeviCivita (g : SmoothMetric n M) (cov : Conn n M) : Prop :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E n) x) := ⟨g.toRiemannianMetric⟩
  haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, E n) 1 (E n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, E n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  cov.torsion = 0 ∧ cov.IsMetricCompatible

/-- `e` is a `g`-orthonormal family of `n` tangent vectors at `x` (an orthonormal basis). -/
def IsOrthonormalFrame (g : SmoothMetric n M) (x : M) (e : Fin n → TangentSpace 𝓘(ℝ, E n) x) :
    Prop :=
  ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then 1 else 0

/-- The scalar curvature `Σ_{i,j} g(R(e_i, e_j) e_j, e_i)` at `x`, computed with the connection
`cov` in the frame `e`. -/
noncomputable def scalAt (g : SmoothMetric n M) (cov : Conn n M) (x : M)
    (e : Fin n → TangentSpace 𝓘(ℝ, E n) x) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, g.inner x (curv cov x (e i) (e j) (e j)) (e i)

/-- The metric `g` has constant scalar curvature `c`: for a Levi-Civita connection of `g`, the
scalar curvature equals `c` at every point, in every orthonormal frame. -/
def HasConstScal (g : SmoothMetric n M) (c : ℝ) : Prop :=
  ∃ cov : Conn n M, IsLeviCivita g cov ∧
    ∀ (x : M) (e : Fin n → TangentSpace 𝓘(ℝ, E n) x), IsOrthonormalFrame g x e →
      scalAt g cov x e = c

/-- `F` is a smooth map from `M` to the unit sphere `Sⁿ ⊆ E (n+1)`. -/
def IsSphereMap (F : M → E (n + 1)) : Prop :=
  ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) ∞ F ∧ ∀ x : M, ‖F x‖ = 1

/-- The pull back `F*(ds₀²)` of the round metric of `Sⁿ` (induced by the Euclidean inner product
of `E (n+1)`): `F*(ds₀²)(v, w) = ⟪dF v, dF w⟫`. -/
noncomputable def pullbackRound (F : M → E (n + 1)) (x : M) (v w : TangentSpace 𝓘(ℝ, E n) x) :
    ℝ :=
  inner ℝ (show E (n + 1) from mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) F x v)
    (show E (n + 1) from mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) F x w)

/-- MathOverflow 488270 (affirmative answer): let `M` be a simply connected `n`-manifold
(`n ≥ 2`) with a metric `g` of constant scalar curvature `n(n-1)`, conformal to the round sphere
via `g = ρ⁻² Φ*(ds₀²)` for a map `Φ : M → Sⁿ` and a smooth positive `ρ`.  Then there is a map
`Ψ : M → Sⁿ` such that `h = ρ² Ψ*(ds₀²)` is a metric of constant scalar curvature `n(n-1)`. -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [SimplyConnectedSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
        (g : SmoothMetric n M) (Φ : M → E (n + 1)) (ρ : M → ℝ),
        IsSphereMap Φ → ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ ρ → (∀ x : M, 0 < ρ x) →
        (∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E n) x),
          g.inner x v w = (ρ x ^ 2)⁻¹ * pullbackRound Φ x v w) →
        HasConstScal g ((n : ℝ) * ((n : ℝ) - 1)) →
        ∃ Ψ : M → E (n + 1), IsSphereMap Ψ ∧
          ∃ h : SmoothMetric n M,
            (∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E n) x),
              h.inner x v w = ρ x ^ 2 * pullbackRound Ψ x v w) ∧
            HasConstScal h ((n : ℝ) * ((n : ℝ) - 1)) := by
  sorry

end OMA.S_mo_488270
