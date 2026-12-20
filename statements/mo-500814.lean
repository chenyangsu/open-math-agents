import Mathlib

/-!
# Generalization of fundamental theorem of projective geometry

Source: https://mathoverflow.net/questions/500814
Credit: @chenyangsu

Question (subrosar). Let `M` and `N` be complete, simply connected, nonpositively curved
Riemannian (i.e. Hadamard) manifolds of dimension greater than `1`. Is a bijection from `M` to
`N` taking lines of `M` to lines of `N` (and whose inverse does the same) necessarily a
diffeomorphism?

We state the affirmative answer. Conventions:

* An `m`-dimensional smooth manifold is a type `M` with a `C^∞` atlas modelled on
  `EuclideanSpace ℝ (Fin m)` (no boundary). The dimensions `m` and `n` of `M` and `N` are
  independent, both at least `2`.
* `M` is a `C^∞` Riemannian manifold in the standard Mathlib sense (see
  `Mathlib.Geometry.Manifold.Riemannian.Basic`): a `C^∞` inner product on the tangent bundle
  (`RiemannianBundle` with `IsContMDiffRiemannianBundle … ∞ …`), and the extended distance of
  `M` is the Riemannian distance, i.e. the infimum of lengths of paths (`IsRiemannianManifold`).
* Complete: `CompleteSpace M` for this Riemannian distance (by Hopf-Rinow this is the same as
  geodesic completeness). Simply connected: Mathlib's `SimplyConnectedSpace`.
* Nonpositively curved: all sectional curvatures are `≤ 0`. We use the Levi-Civita connection,
  i.e. a `C^∞` covariant derivative `∇` on the tangent bundle with zero torsion
  (`CovariantDerivative.torsion`) that is compatible with the metric
  (`CovariantDerivative.IsMetricCompatible`); on differentiable vector fields such a `∇` is
  unique (Koszul formula). With the curvature
  `R(X,Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`, the sectional curvature of the plane spanned by
  `X x, Y x` is `⟪R(X,Y)Y, X⟫ x / (|X x|^2 |Y x|^2 - ⟪X x, Y x⟫^2)` (positive on round spheres).
  So `K ≤ 0` everywhere means `⟪R(X,Y)Y, X⟫ x ≤ 0` for all smooth vector fields `X, Y` and all
  points `x`; every pair of tangent vectors at `x` extends to smooth vector fields, and the
  quantity is tensorial. Caution: Mathlib writes `cov σ x (X x)` for `(∇_X σ)(x)`.
* Lines: in a Hadamard manifold every complete geodesic is globally minimizing, and a curve
  `γ : ℝ → M` with `dist (γ s) (γ t) = |s - t|` is a unit speed geodesic. So the lines of `M`
  (images of complete geodesics) are exactly the images of isometric embeddings `ℝ → M`.
* Taking lines to lines: the image of every line is a line. Since a line contained in another
  line equals it, this is equivalent (for a bijection whose inverse also has the property) to
  asking that images of lines lie inside lines.
* Diffeomorphism: `f` and `f.symm` are both `C^∞`.
-/

open Bundle Manifold VectorField
open scoped ContDiff Topology

namespace OMA.S_mo_500814

/-- The model space `ℝ^m` of an `m`-dimensional manifold. -/
abbrev Euc (m : ℕ) : Type := EuclideanSpace ℝ (Fin m)

/-- The Riemann curvature `R(X,Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z` at the point `x`,
for a covariant derivative `cov` on the tangent bundle (Mathlib's `cov σ x (X x)` is
`(∇_X σ)(x)`). -/
noncomputable def curvature {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc m) M]
    [IsManifold 𝓘(ℝ, Euc m) ∞ M]
    (cov : CovariantDerivative 𝓘(ℝ, Euc m) (Euc m) (TangentSpace 𝓘(ℝ, Euc m) : M → Type))
    (X Y Z : Π x : M, TangentSpace 𝓘(ℝ, Euc m) x) (x : M) : TangentSpace 𝓘(ℝ, Euc m) x :=
  cov (fun y ↦ cov Z y (Y y)) x (X x) - cov (fun y ↦ cov Z y (X y)) x (Y x)
    - cov Z x (mlieBracket 𝓘(ℝ, Euc m) X Y x)

set_option synthInstance.maxHeartbeats 400000 in
/-- A smooth Riemannian manifold has nonpositive sectional curvature: its Levi-Civita
connection (the smooth, torsion-free, metric-compatible covariant derivative on the tangent
bundle) satisfies `⟪R(X,Y)Y, X⟫ ≤ 0` for all smooth vector fields `X, Y` at every point. -/
def IsNonpositivelyCurved (m : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc m) M]
    [IsManifold 𝓘(ℝ, Euc m) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Euc m) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc m) ∞ (Euc m)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Euc m) x)] : Prop :=
  ∃ cov : CovariantDerivative 𝓘(ℝ, Euc m) (Euc m) (TangentSpace 𝓘(ℝ, Euc m) : M → Type),
    CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧ cov.torsion = 0 ∧ cov.IsMetricCompatible ∧
    ∀ X Y : Π x : M, TangentSpace 𝓘(ℝ, Euc m) x,
      ContMDiff 𝓘(ℝ, Euc m) 𝓘(ℝ, Euc m).tangent ∞
        (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, Euc m) M)) →
      ContMDiff 𝓘(ℝ, Euc m) 𝓘(ℝ, Euc m).tangent ∞
        (fun x ↦ (⟨x, Y x⟩ : TangentBundle 𝓘(ℝ, Euc m) M)) →
      ∀ x : M, inner ℝ (curvature cov X Y Y x) (X x) ≤ 0

/-- A line in a (Hadamard) manifold: the image of an isometric embedding of `ℝ`. -/
def IsLine {M : Type} [EMetricSpace M] (L : Set M) : Prop :=
  ∃ γ : ℝ → M, Isometry γ ∧ Set.range γ = L

theorem main :
    ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n →
    ∀ (M : Type) [EMetricSpace M] [ChartedSpace (Euc m) M] [IsManifold 𝓘(ℝ, Euc m) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Euc m) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc m) ∞ (Euc m)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, Euc m) x)]
      [IsRiemannianManifold 𝓘(ℝ, Euc m) M] [CompleteSpace M] [SimplyConnectedSpace M],
      IsNonpositivelyCurved m M →
    ∀ (N : Type) [EMetricSpace N] [ChartedSpace (Euc n) N] [IsManifold 𝓘(ℝ, Euc n) ∞ N]
      [RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, Euc n) y)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc n) ∞ (Euc n)
        (fun y : N ↦ TangentSpace 𝓘(ℝ, Euc n) y)]
      [IsRiemannianManifold 𝓘(ℝ, Euc n) N] [CompleteSpace N] [SimplyConnectedSpace N],
      IsNonpositivelyCurved n N →
    ∀ f : M ≃ N,
      (∀ L : Set M, IsLine L → IsLine (f '' L)) →
      (∀ L : Set N, IsLine L → IsLine (f.symm '' L)) →
      ContMDiff 𝓘(ℝ, Euc m) 𝓘(ℝ, Euc n) ∞ f ∧ ContMDiff 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc m) ∞ f.symm := by
  sorry

end OMA.S_mo_500814
