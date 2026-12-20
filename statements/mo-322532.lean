import Mathlib

/-!
# Compact, incomplete semi-Riemannian manifold of constant curvature

Source: https://mathoverflow.net/questions/322532
Credit: @chenyangsu

Question (MathOverflow 322532): are there compact semi-Riemannian manifolds of constant
curvature which are not (geodesically) complete? Connectedness is always assumed and
`dim M ≥ 2`. (Such an example must have signature `(p, q)` with `p, q ≥ 2`, by Hopf-Rinow in
the Riemannian case and by Klingler, Math. Ann. 306 (1996), in the Lorentzian case; this is a
consequence, not a hypothesis, so it is not imposed below.) The question has no answers. A
comment on it notes that already the flat case is open, as a special case of the Markus
conjecture. We state the existence of such a manifold, as asked.

Conventions.
- An `n`-dimensional smooth manifold is a Hausdorff topological space `M` with a
  `ChartedSpace (EuclideanSpace ℝ (Fin n)) M` structure and `IsManifold 𝓘(ℝ, ℝ^n) ∞ M`
  (smooth, without boundary). Compact connected manifolds embed in some `ℝ^N`, so taking
  `M : Type` loses nothing.
- Mathlib identifies `TangentSpace 𝓘(ℝ, ℝ^n) x` with `ℝ^n` through the chart `chartAt x`.
  A semi-Riemannian metric is a field `g x` of bilinear forms on the tangent spaces that is
  symmetric, nondegenerate at every point, and smooth: its coordinate matrix
  `g_ij(y) = g(d(e⁻¹)_y ∂_i, d(e⁻¹)_y ∂_j)` in every chart `e = extChartAt p` is `C^∞` on the
  chart target. Any signature is allowed (the Riemannian case is included; it has no
  incomplete compact examples).
- Christoffel symbols of the Levi-Civita connection, in a chart:
  `Γ^k_ij = (1/2) Σ_l g^kl (∂_i g_jl + ∂_j g_il - ∂_l g_ij)`.
- Riemann tensor `R(X,Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`, in a chart
  `R(∂_i, ∂_j) ∂_k = Σ_l R^l_ijk ∂_l` with
  `R^l_ijk = ∂_i Γ^l_jk - ∂_j Γ^l_ik + Σ_m (Γ^l_im Γ^m_jk - Γ^l_jm Γ^m_ik)`.
- Constant curvature `K`: `R(X,Y)Z = K (g(Y,Z) X - g(X,Z) Y)`, i.e.
  `R^l_ijk = K (g_jk δ^l_i - g_ik δ^l_j)` (O'Neill, Semi-Riemannian Geometry, Cor. 3.43;
  equivalent to constant sectional curvature `K` on all nondegenerate planes). Being tensorial,
  it is checked at the centre `extChartAt p p` of the chart of every point `p`. The sign
  convention for `K` is irrelevant since `K` is existentially quantified.
- A geodesic `γ : ℝ → M` is a smooth curve whose coordinate expression `c = e ∘ γ` in the
  chart `e = extChartAt (γ t)` satisfies `c''^k + Σ_ij Γ^k_ij(c) c'^i c'^j = 0` at `t`, for
  every `t`. (Geodesics of a smooth metric are automatically smooth.)
- Geodesic completeness: for every point `x` and tangent vector `v ∈ T_x M` there is a
  geodesic `γ : ℝ → M`, defined on the whole line, with `γ 0 = x` and `γ'(0) = v`
  (`mfderiv`). By uniqueness of geodesics this is the same as asking that every maximal
  geodesic be defined on all of `ℝ`, i.e. that `exp` be defined on all of `TM`.
-/

namespace OMA.S_mo_322532

open scoped ContDiff Manifold

/-- The model space `ℝ^n`. -/
abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The standard coordinate basis vector `∂_i` of `ℝ^n`. -/
noncomputable def basisVec {n : ℕ} (i : Fin n) : Model n :=
  EuclideanSpace.single i (1 : ℝ)

/-- Coordinate partial derivative `∂_i φ (y)` on `ℝ^n`. -/
noncomputable def partialDeriv {n : ℕ} (φ : Model n → ℝ) (i : Fin n) (y : Model n) : ℝ :=
  fderiv ℝ φ y (basisVec i)

/-- A field of bilinear forms on the tangent spaces of `M`. -/
abbrev BilinField (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Model n) M] :=
  ∀ x : M, TangentSpace 𝓘(ℝ, Model n) x →L[ℝ] TangentSpace 𝓘(ℝ, Model n) x →L[ℝ] ℝ

section Geometry

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]

/-- The coordinate matrix `g_ij(y)` of `g` in the chart `extChartAt p`, at the point `y` of
the chart target: `g_ij(y) = g_q (d(e⁻¹)_y ∂_i, d(e⁻¹)_y ∂_j)` with `q = e⁻¹ y`. -/
noncomputable def metricInChart (g : BilinField n M) (p : M) (y : Model n) :
    Matrix (Fin n) (Fin n) ℝ :=
  let e := extChartAt 𝓘(ℝ, Model n) p
  let d := mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) e.symm y
  Matrix.of fun i j => g (e.symm y) (d (basisVec i)) (d (basisVec j))

/-- Christoffel symbols `Γ^k_ij(y)` of the Levi-Civita connection in the chart around `p`. -/
noncomputable def christoffelInChart (g : BilinField n M) (p : M) (k i j : Fin n)
    (y : Model n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin n, (metricInChart g p y)⁻¹ k l *
    (partialDeriv (fun z => metricInChart g p z j l) i y +
     partialDeriv (fun z => metricInChart g p z i l) j y -
     partialDeriv (fun z => metricInChart g p z i j) l y)

/-- Components `R^l_ijk(y)` of the Riemann curvature tensor in the chart around `p`, where
`R(∂_i, ∂_j) ∂_k = Σ_l R^l_ijk ∂_l` and `R(X,Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`. -/
noncomputable def riemannInChart (g : BilinField n M) (p : M) (l i j k : Fin n)
    (y : Model n) : ℝ :=
  partialDeriv (christoffelInChart g p l j k) i y -
    partialDeriv (christoffelInChart g p l i k) j y +
    ∑ m : Fin n,
      (christoffelInChart g p l i m y * christoffelInChart g p m j k y -
        christoffelInChart g p l j m y * christoffelInChart g p m i k y)

/-- `g` is a (smooth) semi-Riemannian metric: symmetric, nondegenerate at every point, and
with `C^∞` coordinate matrix in every chart `extChartAt p`. -/
def IsSemiRiemannianMetric (g : BilinField n M) : Prop :=
  (∀ (x : M) (v w : TangentSpace 𝓘(ℝ, Model n) x), g x v w = g x w v) ∧
  (∀ (x : M) (v : TangentSpace 𝓘(ℝ, Model n) x), (∀ w, g x v w = 0) → v = 0) ∧
  (∀ (p : M) (i j : Fin n),
    ContDiffOn ℝ ∞ (fun y => metricInChart g p y i j) (extChartAt 𝓘(ℝ, Model n) p).target)

/-- `g` has constant curvature `K`: `R(X,Y)Z = K (g(Y,Z) X - g(X,Z) Y)` at every point,
checked in the chart of each point `p` at its centre `extChartAt p p`. -/
def HasConstantCurvature (g : BilinField n M) (K : ℝ) : Prop :=
  ∀ (p : M) (l i j k : Fin n),
    let y := extChartAt 𝓘(ℝ, Model n) p p
    riemannInChart g p l i j k y =
      K * (metricInChart g p y j k * (if l = i then 1 else 0) -
        metricInChart g p y i k * (if l = j then 1 else 0))

/-- `γ : ℝ → M` is a geodesic of `g`: it is smooth, and for every `t`, in the chart
`e = extChartAt (γ t)` the curve `c = e ∘ γ` satisfies `c''^k + Σ_ij Γ^k_ij(c) c'^i c'^j = 0`
at `t`. -/
def IsGeodesic (g : BilinField n M) (γ : ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) ∞ γ ∧
  ∀ (t : ℝ) (k : Fin n),
    let c : ℝ → Model n := extChartAt 𝓘(ℝ, Model n) (γ t) ∘ γ
    deriv (deriv c) t k +
      ∑ i : Fin n, ∑ j : Fin n,
        christoffelInChart g (γ t) k i j (c t) * deriv c t i * deriv c t j = 0

/-- `g` is geodesically complete: for every `x ∈ M` and `v ∈ T_x M` there is a geodesic
`γ : ℝ → M`, defined on all of `ℝ`, with `γ 0 = x` and initial velocity `γ'(0) = v`. -/
def IsGeodesicallyComplete (g : BilinField n M) : Prop :=
  ∀ (x : M) (v : TangentSpace 𝓘(ℝ, Model n) x),
    ∃ γ : ℝ → M, IsGeodesic g γ ∧ γ 0 = x ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) γ 0 (1 : ℝ) = v

end Geometry

/-- MathOverflow 322532: there is a compact connected smooth manifold of dimension `n ≥ 2`
carrying a semi-Riemannian metric of constant curvature that is not geodesically complete. -/
theorem main :
    ∃ (n : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (Model n) M),
      2 ≤ n ∧ T2Space M ∧ CompactSpace M ∧ ConnectedSpace M ∧
      IsManifold 𝓘(ℝ, Model n) ∞ M ∧
      ∃ (g : BilinField n M) (K : ℝ),
        IsSemiRiemannianMetric g ∧ HasConstantCurvature g K ∧
        ¬ IsGeodesicallyComplete g := by
  sorry

end OMA.S_mo_322532
