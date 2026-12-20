import Mathlib

/-!
# Metric of negative holomorphic sectional curvature

Source: https://mathoverflow.net/questions/377751
Credit: @chenyangsu

Question (user105074). Let `X` be a Kähler manifold which admits a Hermitian metric of negative
holomorphic sectional curvature. Does `X` admit a Kähler metric with negative holomorphic sectional
curvature?  The question has no answers.  A comment by YangMills notes that the problem is open
already when `X` is compact (a Kähler metric with negative holomorphic sectional curvature forces
an ample canonical bundle by Wu-Yau and Tosatti-Yang, and this consequence is itself a conjecture
for Hermitian metrics, see arXiv:1610.07165, Conjecture 1.1).  The question does not assume that
`X` is compact (the asker's follow-up comment considers Zariski open subsets of compact Kähler
manifolds), so neither do we.

We state the affirmative answer: every complex manifold that admits a Kähler metric and a
Hermitian metric of negative holomorphic sectional curvature admits a Kähler metric of negative
holomorphic sectional curvature.

## Conventions

* `X` is a Hausdorff, second countable complex manifold of complex dimension `n`, without
  boundary: a charted space modelled on `EC n = EuclideanSpace ℂ (Fin n)` whose atlas is
  holomorphic (`IsManifold 𝓘(ℂ, EC n) ∞ X`).  The same atlas is then a real `C^∞` atlas
  (`IsManifold 𝓘(ℝ, EC n) ∞ X`, which follows from the previous assumption and is listed only so
  that the real tangent bundle is available).  The real tangent space at `x` is `EC n`, read in
  the preferred chart at `x`.  The complex structure `J` of `X` is multiplication by `Complex.I`
  in these coordinates (`cplxJ`); it does not depend on the chart because the transition maps are
  holomorphic, so have complex linear derivatives.
* A metric is a `C^∞` Riemannian metric on the real tangent bundle (Mathlib's
  `ContMDiffRiemannianMetric`, with smoothness `∞`).  It is Hermitian when it is `J`-invariant,
  `g(Jv, Jw) = g(v, w)` (`IsHermitian`).
* Connections are Mathlib `CovariantDerivative`s on the real tangent bundle.  Mathlib writes
  `cov σ x v` for `(∇_v σ)(x)`, and `cov.torsion x u v = ∇_u V - ∇_v U - [U, V]` at `x`.  `J` is
  parallel when `∇_v (J W) = J (∇_v W)` with `W = FiberBundle.extend w`, a section that is smooth
  near `x` with `W x = w`; since `(∇_v J) w = ∇_v (J W) - J (∇_v W)` is tensorial, this is
  `∇J = 0` (`JParallel`).
* The Chern connection of a Hermitian metric `g` is the unique connection on the real tangent
  bundle with `∇g = 0` (`cov.IsMetricCompatible` for `g`), `∇J = 0`, and torsion with vanishing
  `(1,1)` part, `T(Ju, Jv) = -T(u, v)` (equivalently `T(Z, W̄) = 0` for `Z, W` of type `(1,0)`;
  Gauduchon 1997) (`IsChernConnection`).  Its values on sections differentiable at a point are
  uniquely determined there, so asking for some such `cov` is the same as using the Chern
  connection.  A Hermitian metric is Kähler exactly when it has a torsion free metric connection
  with `∇J = 0` (the Levi-Civita connection is then parallel for `J`, equivalently the Kähler form
  is closed); this connection is both the Levi-Civita and the Chern connection (`IsKahlerConnection`).
* Curvature: `R(u,v)w = ∇_U ∇_V W - ∇_V ∇_U W - ∇_[U,V] W` at `x`, evaluated on the extensions
  `U, V, W` of `u, v, w` given by `FiberBundle.extend` (tensorial for any connection).
* Holomorphic sectional curvature of the Chern connection at a nonzero `u ∈ T_x X`:
  `H(u) = g(R(u, Ju) Ju, u) / |u|^4`.  In complex notation this is a positive multiple of
  `R(ξ, ξ̄, ξ, ξ̄) / |ξ|^4` for `ξ = u - iJu`, and for a Kähler metric it is the sectional
  curvature of the plane spanned by `u, Ju` (positive on the Fubini-Study metric).  Negative
  holomorphic sectional curvature means `H(u) < 0` for every nonzero `u` at every point, i.e.
  `g(R(u, Ju) Ju, u) < 0` (`NegHolSectional`).  For a Kähler metric the Chern connection is the
  Levi-Civita connection, so this is the usual notion in both cases.
-/

open Bundle Manifold FiberBundle VectorField
open scoped ContDiff Topology

namespace OMA.S_mo_377751

/-- The model space `ℂ^n` of an `n`-dimensional complex manifold. -/
abbrev EC (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EC n) X]
  [IsManifold 𝓘(ℝ, EC n) ∞ X]

variable (n X) in
/-- Smooth Riemannian metrics on the real tangent bundle of `X`. -/
abbrev SmoothMetric : Type :=
  ContMDiffRiemannianMetric 𝓘(ℝ, EC n) ∞ (EC n) (fun x : X ↦ TangentSpace 𝓘(ℝ, EC n) x)

variable (n X) in
/-- Connections (covariant derivatives) on the real tangent bundle of `X`. -/
abbrev Conn : Type :=
  CovariantDerivative 𝓘(ℝ, EC n) (EC n) (fun x : X ↦ TangentSpace 𝓘(ℝ, EC n) x)

/-- The complex structure `J` of a complex manifold modelled on `ℂ^n`: multiplication by
`Complex.I` on the tangent space, read in the preferred (holomorphic) chart. -/
noncomputable def cplxJ (x : X) (v : TangentSpace 𝓘(ℝ, EC n) x) : TangentSpace 𝓘(ℝ, EC n) x :=
  let z : EC n := v
  show EC n from Complex.I • z

/-- The curvature `R(u,v)w = ∇_U ∇_V W - ∇_V ∇_U W - ∇_[U,V] W` at `x`, where `U, V, W` are the
extensions of `u, v, w` given by `FiberBundle.extend`. -/
noncomputable def curv (cov : Conn n X) (x : X) (u v w : TangentSpace 𝓘(ℝ, EC n) x) :
    TangentSpace 𝓘(ℝ, EC n) x :=
  cov (fun y ↦ cov (extend (EC n) w) y (extend (EC n) v y)) x u
    - cov (fun y ↦ cov (extend (EC n) w) y (extend (EC n) u y)) x v
    - cov (extend (EC n) w) x (mlieBracket 𝓘(ℝ, EC n) (extend (EC n) u) (extend (EC n) v) x)

/-- The metric `g` is Hermitian: `g(Jv, Jw) = g(v, w)`. -/
def IsHermitian (g : SmoothMetric n X) : Prop :=
  ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, EC n) x), g.inner x (cplxJ x v) (cplxJ x w) = g.inner x v w

/-- The connection `cov` is compatible with the metric `g`: `∇g = 0`. -/
def IsMetricConn (g : SmoothMetric n X) (cov : Conn n X) : Prop :=
  letI : RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, EC n) x) := ⟨g.toRiemannianMetric⟩
  haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, EC n) 1 (EC n)
      (fun x : X ↦ TangentSpace 𝓘(ℝ, EC n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  cov.IsMetricCompatible

/-- The complex structure is parallel for `cov`: `∇_v (J W) = J (∇_v W)`, i.e. `∇J = 0`. -/
def JParallel (cov : Conn n X) : Prop :=
  ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, EC n) x),
    cov (fun y ↦ cplxJ y (extend (EC n) w y)) x v = cplxJ x (cov (extend (EC n) w) x v)

/-- `cov` is the Chern connection of the Hermitian metric `g`: `∇g = 0`, `∇J = 0`, and the
torsion has vanishing `(1,1)` part, `T(Ju, Jv) = -T(u, v)`. -/
def IsChernConnection (g : SmoothMetric n X) (cov : Conn n X) : Prop :=
  IsMetricConn g cov ∧ JParallel cov ∧
    ∀ (x : X) (u v : TangentSpace 𝓘(ℝ, EC n) x),
      cov.torsion x (cplxJ x u) (cplxJ x v) = - cov.torsion x u v

/-- `cov` is the Levi-Civita connection of `g` (torsion free and metric) and `J` is parallel for
it; a Hermitian metric admitting such a connection is Kähler, and `cov` is then also its Chern
connection. -/
def IsKahlerConnection (g : SmoothMetric n X) (cov : Conn n X) : Prop :=
  IsMetricConn g cov ∧ cov.torsion = 0 ∧ JParallel cov

/-- Negative holomorphic sectional curvature of `g` computed with the connection `cov`:
`g(R(u, Ju) Ju, u) < 0` for every nonzero tangent vector `u` at every point. -/
def NegHolSectional (g : SmoothMetric n X) (cov : Conn n X) : Prop :=
  ∀ (x : X) (u : TangentSpace 𝓘(ℝ, EC n) x), u ≠ 0 →
    g.inner x (curv cov x u (cplxJ x u) (cplxJ x u)) u < 0

/-- MathOverflow 377751 (affirmative answer): a Kähler manifold admitting a Hermitian metric of
negative holomorphic sectional curvature (for its Chern connection) admits a Kähler metric of
negative holomorphic sectional curvature. -/
theorem main :
    ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ChartedSpace (EC n) X] [IsManifold 𝓘(ℂ, EC n) ∞ X] [IsManifold 𝓘(ℝ, EC n) ∞ X],
      (∃ g₀ : SmoothMetric n X, IsHermitian g₀ ∧ ∃ cov : Conn n X, IsKahlerConnection g₀ cov) →
      (∃ g₁ : SmoothMetric n X, IsHermitian g₁ ∧
        ∃ cov : Conn n X, IsChernConnection g₁ cov ∧ NegHolSectional g₁ cov) →
      ∃ g : SmoothMetric n X, IsHermitian g ∧
        ∃ cov : Conn n X, IsKahlerConnection g cov ∧ NegHolSectional g cov := by
  sorry

end OMA.S_mo_377751
