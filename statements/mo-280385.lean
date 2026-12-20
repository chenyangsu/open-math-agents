import Mathlib

/-!
# Approximating manifolds with boundary by closed ones

Source: https://mathoverflow.net/questions/280385
Credit: @chenyangsu

Fix numbers n in N, d > 0, k in R. Do there exist numbers N in N, K in R depending on n, d, k only
with the following property:
For any compact smooth Riemannian n-dimensional manifold X^n of sectional curvature at least k and
diameter at most d with geodesically locally convex boundary, there exists a sequence {M_i} of
closed (i.e. compact without boundary) smooth Riemannian manifolds of dimension at most N and
sectional curvature at least K, which converges to X in the Gromov-Hausdorff metric.
-/

namespace OMA.S_mo_280385

open scoped Bundle Manifold ContDiff Topology

/-- Model topological space for an `n`-dimensional manifold with boundary:
`EuclideanSpace ℝ (Fin 0)` (a point) when `n = 0`, and `EuclideanHalfSpace n` when `n ≥ 1`. -/
abbrev HalfSpaceModel : ℕ → Type
  | 0 => EuclideanSpace ℝ (Fin 0)
  | n + 1 => EuclideanHalfSpace (n + 1)

instance instTopologicalSpaceHalfSpaceModel : (n : ℕ) → TopologicalSpace (HalfSpaceModel n)
  | 0 => inferInstanceAs (TopologicalSpace (EuclideanSpace ℝ (Fin 0)))
  | n + 1 => inferInstanceAs (TopologicalSpace (EuclideanHalfSpace (n + 1)))

/-- Model with corners for an `n`-dimensional manifold with boundary:
`𝓡 0` when `n = 0`, and `𝓡∂ n` (`modelWithCornersEuclideanHalfSpace n`) when `n ≥ 1`. -/
noncomputable def halfSpaceModel :
    (n : ℕ) → ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (HalfSpaceModel n)
  | 0 => 𝓡 0
  | n + 1 => 𝓡∂ (n + 1)

section Curvature

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Coordinate tangent frame vector `∂_i` at `(extChartAt I p).symm u` in the extended chart
at `p`, obtained via the inverse tangent bundle trivialization at `p`. -/
noncomputable def chartFrame (p : M) (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    TangentSpace I ((extChartAt I p).symm u) :=
  (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) p).symmL ℝ
    ((extChartAt I p).symm u) (EuclideanSpace.single i (1 : ℝ))

/-- Components `g_{ij}(u)` of the Riemannian metric tensor in the extended chart `extChartAt I p`. -/
noncomputable def chartMetric (p : M) (u : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    inner ℝ (chartFrame I p u i) (chartFrame I p u j)

/-- Inverse metric matrix `g^{ij}(u)` in the extended chart `extChartAt I p`. -/
noncomputable def chartInvMetric (p : M) (u : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (chartMetric I p u)⁻¹

/-- Partial derivative along the `k`-th coordinate direction within `Set.range I`. -/
noncomputable def partialDeriv (k : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderivWithin ℝ f (Set.range I) u (EuclideanSpace.single k (1 : ℝ))

/-- Christoffel symbols `Γ^m_{ij}(u) = (1/2) ∑_l g^{ml} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`
of the Levi-Civita connection in the extended chart `extChartAt I p`. -/
noncomputable def christoffel (p : M) (u : EuclideanSpace ℝ (Fin n))
    (m i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin n,
    chartInvMetric I p u m l *
      (partialDeriv I i (fun v ↦ chartMetric I p v j l) u +
       partialDeriv I j (fun v ↦ chartMetric I p v i l) u -
       partialDeriv I l (fun v ↦ chartMetric I p v i j) u)

/-- Coordinate components of the Riemann curvature tensor
`R^l_{kij} = ∂_i Γ^l_{jk} - ∂_j Γ^l_{ik} + ∑_m (Γ^m_{jk} Γ^l_{im} - Γ^m_{ik} Γ^l_{jm})`,
corresponding to `R(∂_i, ∂_j) ∂_k = ∑_l R^l_{kij} ∂_l` where
`R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_{[X, Y]} Z`. -/
noncomputable def riemannTensor (p : M) (u : EuclideanSpace ℝ (Fin n))
    (l k i j : Fin n) : ℝ :=
  partialDeriv I i (fun v ↦ christoffel I p v l j k) u -
  partialDeriv I j (fun v ↦ christoffel I p v l i k) u +
  ∑ m : Fin n,
    (christoffel I p u m j k * christoffel I p u l i m -
     christoffel I p u m i k * christoffel I p u l j m)

/-- Inner product `g_p(v, w)` of coordinate tangent vectors at `p`. -/
noncomputable def chartInner (p : M) (v w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, v i * w j * chartMetric I p (extChartAt I p p) i j

/-- Sectional curvature numerator `⟨R(v, w) w, v⟩` at `p` in the extended chart `extChartAt I p`.
With this sign convention, the round unit sphere has `⟨R(v, w) w, v⟩ = +(g(v,v)g(w,w) - g(v,w)^2)`
(sectional curvature `+1`). -/
noncomputable def riemannQuadratic (p : M) (v w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ r : Fin n,
    v i * w j * w k * v r *
      chartMetric I p (extChartAt I p p) r l *
      riemannTensor I p (extChartAt I p p) l k i j

/-- Every 2-plane in every tangent space of `M` has sectional curvature at least `κ`, written
without division as `κ * (g(v,v) g(w,w) - g(v,w)^2) ≤ ⟨R(v,w)w, v⟩` for all `v, w`. -/
def HasSectionalCurvatureGE (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (κ : ℝ) : Prop :=
  ∀ (p : M) (v w : EuclideanSpace ℝ (Fin n)),
    κ * (chartInner I p v v * chartInner I p w w - (chartInner I p v w) ^ 2) ≤
      riemannQuadratic I p v w

end Curvature

section BoundaryConvexity

/-- Second fundamental form `II_p(v, w) = ⟨∇_v w, ν⟩` at a boundary point `p` with respect to the
inward-pointing unit normal `ν = (g^{00})^{-1/2} ∑_m g^{m0} ∂_m` in the half-space chart
`extChartAt (halfSpaceModel n) p`, evaluated on boundary tangent vectors `v, w` (`v 0 = w 0 = 0`).
Since `⟨∂_m, ν⟩ = δ^0_m / √(g^{00})`, this simplifies to
`(g^{00})^{-1/2} ∑_{i,j} v_i w_j Γ^0_{ij}`. -/
noncomputable def boundarySecondFundamentalForm {n : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (HalfSpaceModel n) X]
    [IsManifold (halfSpaceModel n) ∞ X]
    [Bundle.RiemannianBundle (fun x : X ↦ TangentSpace (halfSpaceModel n) x)]
    (h : 0 < n) (p : X) (v w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / Real.sqrt (chartInvMetric (halfSpaceModel n) p
      (extChartAt (halfSpaceModel n) p p) ⟨0, h⟩ ⟨0, h⟩)) *
    ∑ i : Fin n, ∑ j : Fin n,
      v i * w j * christoffel (halfSpaceModel n) p
        (extChartAt (halfSpaceModel n) p p) ⟨0, h⟩ i j

/-- Local geodesic convexity of the boundary of a smooth Riemannian `n`-manifold with boundary,
characterized via Bishop's theorem (1974) as positive semidefiniteness of the second fundamental
form with respect to the inward-pointing unit normal at every boundary point. -/
def HasLocallyGeodesicallyConvexBoundary (n : ℕ) (X : Type*)
    [TopologicalSpace X] [ChartedSpace (HalfSpaceModel n) X]
    [IsManifold (halfSpaceModel n) ∞ X]
    [Bundle.RiemannianBundle (fun x : X ↦ TangentSpace (halfSpaceModel n) x)] : Prop :=
  ∀ (h : 0 < n) (p : X),
    (halfSpaceModel n).IsBoundaryPoint p →
    ∀ v : EuclideanSpace ℝ (Fin n), v ⟨0, h⟩ = 0 →
      0 ≤ boundarySecondFundamentalForm h p v v

end BoundaryConvexity

/-- A compact, nonempty, connected smooth Riemannian `n`-dimensional manifold with (possibly empty)
boundary, endowed with its intrinsic Riemannian length metric. -/
structure CompactRiemannianManifoldWithBoundary (n : ℕ) where
  Carrier : Type
  [instMetric : MetricSpace Carrier]
  [instCompact : CompactSpace Carrier]
  [instNonempty : Nonempty Carrier]
  [instCharted : ChartedSpace (HalfSpaceModel n) Carrier]
  [instManifold : IsManifold (halfSpaceModel n) ∞ Carrier]
  [instRiemannianBundle :
    Bundle.RiemannianBundle (fun x : Carrier ↦ TangentSpace (halfSpaceModel n) x)]
  [instSmoothRiemannian :
    IsContMDiffRiemannianBundle (halfSpaceModel n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : Carrier ↦ TangentSpace (halfSpaceModel n) x)]
  [instIsRiemannian : IsRiemannianManifold (halfSpaceModel n) Carrier]

instance {n : ℕ} (X : CompactRiemannianManifoldWithBoundary n) :
    MetricSpace X.Carrier := X.instMetric

instance {n : ℕ} (X : CompactRiemannianManifoldWithBoundary n) :
    CompactSpace X.Carrier := X.instCompact

instance {n : ℕ} (X : CompactRiemannianManifoldWithBoundary n) :
    Nonempty X.Carrier := X.instNonempty

instance {n : ℕ} (X : CompactRiemannianManifoldWithBoundary n) :
    ChartedSpace (HalfSpaceModel n) X.Carrier := X.instCharted

instance {n : ℕ} (X : CompactRiemannianManifoldWithBoundary n) :
    IsManifold (halfSpaceModel n) ∞ X.Carrier := X.instManifold

instance {n : ℕ} (X : CompactRiemannianManifoldWithBoundary n) :
    Bundle.RiemannianBundle (fun x : X.Carrier ↦ TangentSpace (halfSpaceModel n) x) :=
  X.instRiemannianBundle

instance {n : ℕ} (X : CompactRiemannianManifoldWithBoundary n) :
    IsContMDiffRiemannianBundle (halfSpaceModel n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : X.Carrier ↦ TangentSpace (halfSpaceModel n) x) :=
  X.instSmoothRiemannian

instance {n : ℕ} (X : CompactRiemannianManifoldWithBoundary n) :
    IsRiemannianManifold (halfSpaceModel n) X.Carrier := X.instIsRiemannian

/-- A closed (compact, nonempty, connected, boundaryless) smooth Riemannian manifold of dimension
`dim`, endowed with its intrinsic Riemannian length metric. -/
structure ClosedRiemannianManifold where
  dim : ℕ
  Carrier : Type
  [instMetric : MetricSpace Carrier]
  [instCompact : CompactSpace Carrier]
  [instNonempty : Nonempty Carrier]
  [instCharted : ChartedSpace (EuclideanSpace ℝ (Fin dim)) Carrier]
  [instManifold : IsManifold (𝓡 dim) ∞ Carrier]
  [instRiemannianBundle :
    Bundle.RiemannianBundle (fun x : Carrier ↦ TangentSpace (𝓡 dim) x)]
  [instSmoothRiemannian :
    IsContMDiffRiemannianBundle (𝓡 dim) ∞ (EuclideanSpace ℝ (Fin dim))
      (fun x : Carrier ↦ TangentSpace (𝓡 dim) x)]
  [instIsRiemannian : IsRiemannianManifold (𝓡 dim) Carrier]

instance (M : ClosedRiemannianManifold) :
    MetricSpace M.Carrier := M.instMetric

instance (M : ClosedRiemannianManifold) :
    CompactSpace M.Carrier := M.instCompact

instance (M : ClosedRiemannianManifold) :
    Nonempty M.Carrier := M.instNonempty

instance (M : ClosedRiemannianManifold) :
    ChartedSpace (EuclideanSpace ℝ (Fin M.dim)) M.Carrier := M.instCharted

instance (M : ClosedRiemannianManifold) :
    IsManifold (𝓡 M.dim) ∞ M.Carrier := M.instManifold

instance (M : ClosedRiemannianManifold) :
    Bundle.RiemannianBundle (fun x : M.Carrier ↦ TangentSpace (𝓡 M.dim) x) :=
  M.instRiemannianBundle

instance (M : ClosedRiemannianManifold) :
    IsContMDiffRiemannianBundle (𝓡 M.dim) ∞ (EuclideanSpace ℝ (Fin M.dim))
      (fun x : M.Carrier ↦ TangentSpace (𝓡 M.dim) x) :=
  M.instSmoothRiemannian

instance (M : ClosedRiemannianManifold) :
    IsRiemannianManifold (𝓡 M.dim) M.Carrier := M.instIsRiemannian

theorem main :
    ∀ (n : ℕ) (d : ℝ), 0 < d → ∀ (k : ℝ),
      ∃ (N : ℕ) (K : ℝ),
        ∀ (X : CompactRiemannianManifoldWithBoundary n),
          HasSectionalCurvatureGE (halfSpaceModel n) X.Carrier k →
          Metric.diam (Set.univ : Set X.Carrier) ≤ d →
          HasLocallyGeodesicallyConvexBoundary n X.Carrier →
          ∃ (M : ℕ → ClosedRiemannianManifold),
            (∀ i, (M i).dim ≤ N) ∧
            (∀ i, HasSectionalCurvatureGE (𝓡 (M i).dim) (M i).Carrier K) ∧
            Filter.Tendsto
              (fun i ↦ GromovHausdorff.ghDist (M i).Carrier X.Carrier)
              Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_280385
