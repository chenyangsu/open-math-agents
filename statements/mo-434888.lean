import Mathlib

/-!
# Representing homotopy classes of Kähler manifolds by harmonic maps

Source: https://mathoverflow.net/questions/434888
Credit: @chenyangsu

Question (user105103). Let `(M, g_M)` be a compact Kähler manifold with negative (holomorphic)
bisectional curvature and let `α : (S, g_S) → M` be a continuous map from a compact Riemannian
manifold `(S, g_S)`. Is `α` homotopic to a harmonic map?  (For `g_M` of nonpositive sectional
curvature this is the theorem of Eells and Sampson; the question asks whether sectional curvature
can be replaced by bisectional curvature.)  The question has no answers or comments.

We state the affirmative answer: for every such `M`, `S` and `α`, the map `α` is homotopic to a
smooth harmonic map.

## Conventions

* `S` is a compact Hausdorff `C^∞` manifold without boundary modelled on
  `EuclideanSpace ℝ (Fin k)` (any `k`), with a `C^∞` Riemannian metric on its tangent bundle
  (Mathlib's `RiemannianBundle` and `IsContMDiffRiemannianBundle`).
* `M` is a compact Hausdorff complex manifold of complex dimension `n`: a charted space modelled on
  `EC n = EuclideanSpace ℂ (Fin n)` whose atlas is holomorphic (`IsManifold 𝓘(ℂ, EC n) ∞ M`).  The
  same atlas is then a real `C^∞` atlas (`IsManifold 𝓘(ℝ, EC n) ∞ M`, which follows from the
  previous assumption and is listed only so that the real tangent bundle is available), and the
  real tangent space at `x` is `EC n`, read in the preferred chart at `x`.  The complex structure
  `J` of `M` is multiplication by `Complex.I` in these coordinates (`cplxJ`); it does not depend
  on the chart because the transition maps are holomorphic, so have complex linear derivatives.
* `g_M` is a `C^∞` Riemannian metric on the real tangent bundle of `M`.  It is Kähler when it is
  `J`-invariant, `g(Jv, Jw) = g(v, w)`, and `J` is parallel for the Levi-Civita connection,
  `∇J = 0` (equivalent to the closedness of the Kähler form).  We test `∇J = 0` at `x` as
  `∇_v (J W) = J (∇_v W)` with `W = FiberBundle.extend w`, a section that is smooth near `x` with
  `W x = w`; since `(∇_v J) w = ∇_v (J W) - J (∇_v W)` is tensorial, this is the same condition.
* The Levi-Civita connection of a smooth Riemannian manifold is encoded as an arbitrary Mathlib
  `CovariantDerivative` on the tangent bundle that is torsion free (`cov.torsion = 0`) and metric
  compatible (`cov.IsMetricCompatible`).  Such a connection exists, and its values on sections
  differentiable at a point are uniquely determined there (Koszul formula), so quantifying over all
  of them is the same as using the Levi-Civita connection.  Mathlib writes `cov σ x v` for
  `(∇_v σ)(x)`; we only ever apply `cov` to sections that are smooth near the point.
* Curvature: `R(u,v)w = ∇_U ∇_V W - ∇_V ∇_U W - ∇_[U,V] W` at `x`, evaluated on the extensions
  `U, V, W` of `u, v, w` given by `FiberBundle.extend`, and `Rm(X,Y,Z,T) = ⟪R(X,Y)Z, T⟫`.  With
  these signs the sectional curvature of the plane spanned by `u, v` has the sign of
  `Rm(u,v,v,u)` (positive on round spheres).
* Holomorphic bisectional curvature of nonzero `u, v ∈ T_x M`:
  `B(u,v) = Rm(u, Ju, Jv, v) / (|u|^2 |v|^2)`.  By the Bianchi identity this equals
  `Rm(u,v,v,u) + Rm(u,Jv,Jv,u)` up to the positive factor, i.e. the sum of two (unnormalized)
  sectional curvatures, and `B(u,u)` is the holomorphic sectional curvature.  Negative
  bisectional curvature means `Rm(u, Ju, Jv, v) < 0` for all nonzero `u, v` at every point.
* Hessian of a function: `Hess h (v, w) = v (W h) - (∇_v W) h` with `W = FiberBundle.extend w`.
  The Laplacian is its trace `Δ u (x) = Σ_i Hess u (e_i, e_i)` over an orthonormal basis `e` of
  `T_x S` (independent of `e`).
* Harmonic map: a smooth `f : S → M` with vanishing tension field `τ(f) = tr ∇df`.  We use the
  composition formula `Δ_S (h ∘ f) = Σ_i Hess_M h (df e_i, df e_i) + dh (τ(f))`, valid for every
  smooth `h : M → ℝ`.  As every covector at a point of `M` is `dh` of some smooth function `h`,
  `τ(f) = 0` everywhere if and only if `Δ_S (h ∘ f) (x) = Σ_i Hess_M h (df_x e_i, df_x e_i)` for
  all smooth `h : M → ℝ`, all `x ∈ S` and all orthonormal bases `e` of `T_x S`; this is
  `IsHarmonic`.  A `C^2` harmonic map is `C^∞` by elliptic regularity, so asking for a smooth
  harmonic map loses nothing.
* Homotopic: Mathlib's `ContinuousMap.Homotopic`.
-/

open Bundle Manifold FiberBundle VectorField
open scoped ContDiff Topology

namespace OMA.S_mo_434888

/-- The model space `ℂ^n` of an `n`-dimensional complex manifold. -/
abbrev EC (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

/-- The model space `ℝ^k` of a `k`-dimensional real manifold. -/
abbrev ER (k : ℕ) : Type := EuclideanSpace ℝ (Fin k)

section generic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The curvature `R(u,v)w = ∇_U ∇_V W - ∇_V ∇_U W - ∇_[U,V] W` at `x`, where `U, V, W` are the
extensions of `u, v, w` given by `FiberBundle.extend`. -/
noncomputable def curv
    (cov : CovariantDerivative 𝓘(ℝ, E) E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (x : M) (u v w : TangentSpace 𝓘(ℝ, E) x) : TangentSpace 𝓘(ℝ, E) x :=
  cov (fun y ↦ cov (extend E w) y (extend E v y)) x u
    - cov (fun y ↦ cov (extend E w) y (extend E u y)) x v
    - cov (extend E w) x (mlieBracket 𝓘(ℝ, E) (extend E u) (extend E v) x)

/-- The Hessian `Hess h (v, w) = v (W h) - (∇_v W) h` of `h : M → ℝ` at `p`, where `W` is the
extension of `w` given by `FiberBundle.extend`. -/
noncomputable def hess
    (cov : CovariantDerivative 𝓘(ℝ, E) E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (h : M → ℝ) (p : M) (v w : TangentSpace 𝓘(ℝ, E) p) : ℝ :=
  let first : ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
    (fun q ↦ (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h q (extend E w q))) p v
  let second : ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h p (cov (extend E w) p v)
  first - second

/-- The covariant derivative `cov` is the Levi-Civita connection of the (smooth) metric: it is
torsion free and compatible with the metric. -/
def IsLeviCivita [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (cov : CovariantDerivative 𝓘(ℝ, E) E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)) : Prop :=
  haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  cov.torsion = 0 ∧ cov.IsMetricCompatible

end generic

section kahler

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EC n) M]
  [IsManifold 𝓘(ℝ, EC n) ∞ M]

/-- The complex structure `J` of a complex manifold modelled on `ℂ^n`: multiplication by
`Complex.I` on the tangent space, read in the preferred (holomorphic) chart. -/
noncomputable def cplxJ (x : M) (v : TangentSpace 𝓘(ℝ, EC n) x) : TangentSpace 𝓘(ℝ, EC n) x :=
  let z : EC n := v
  show EC n from Complex.I • z

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, EC n) x)]

/-- The metric is Kähler for the Levi-Civita connection `cov`: it is `J`-invariant and `J` is
parallel, `∇_v (J W) = J (∇_v W)`. -/
def IsKahler
    (cov : CovariantDerivative 𝓘(ℝ, EC n) (EC n) (fun x : M ↦ TangentSpace 𝓘(ℝ, EC n) x)) :
    Prop :=
  (∀ (x : M) (v w : TangentSpace 𝓘(ℝ, EC n) x),
      inner ℝ (cplxJ x v) (cplxJ x w) = inner ℝ v w) ∧
  ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, EC n) x),
    cov (fun y ↦ cplxJ y (extend (EC n) w y)) x v = cplxJ x (cov (extend (EC n) w) x v)

/-- Negative holomorphic bisectional curvature: `Rm(u, Ju, Jv, v) = ⟪R(u, Ju) Jv, v⟫ < 0` for all
nonzero tangent vectors `u, v` at every point. -/
def HasNegBisectionalCurvature
    (cov : CovariantDerivative 𝓘(ℝ, EC n) (EC n) (fun x : M ↦ TangentSpace 𝓘(ℝ, EC n) x)) :
    Prop :=
  ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, EC n) x), u ≠ 0 → v ≠ 0 →
    inner ℝ (curv cov x u (cplxJ x u) (cplxJ x v)) v < 0

end kahler

/-- A smooth map `f : S → N` between Riemannian manifolds (with Levi-Civita connections `covS`
and `covN`) is harmonic: for every smooth `h : N → ℝ`, every `x ∈ S` and every orthonormal basis
`e` of `T_x S`, `Δ_S (h ∘ f) (x) = Σ_i Hess_N h (df_x e_i, df_x e_i)`, i.e. `dh (τ(f)) = 0`. -/
def IsHarmonic {k : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (ER k) S]
    [IsManifold 𝓘(ℝ, ER k) ∞ S] [RiemannianBundle (fun x : S ↦ TangentSpace 𝓘(ℝ, ER k) x)]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Type} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    (covS : CovariantDerivative 𝓘(ℝ, ER k) (ER k) (fun x : S ↦ TangentSpace 𝓘(ℝ, ER k) x))
    (covN : CovariantDerivative 𝓘(ℝ, E) E (fun x : N ↦ TangentSpace 𝓘(ℝ, E) x))
    (f : S → N) : Prop :=
  ∀ h : N → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h →
    ∀ (x : S) (e : OrthonormalBasis (Fin k) ℝ (TangentSpace 𝓘(ℝ, ER k) x)),
      ∑ i, hess covS (h ∘ f) x (e i) (e i) =
        ∑ i, hess covN h (f x) (mfderiv 𝓘(ℝ, ER k) 𝓘(ℝ, E) f x (e i))
          (mfderiv 𝓘(ℝ, ER k) 𝓘(ℝ, E) f x (e i))

set_option synthInstance.maxHeartbeats 400000 in
/-- MathOverflow 434888 (affirmative answer): every continuous map from a compact Riemannian
manifold to a compact Kähler manifold of negative bisectional curvature is homotopic to a smooth
harmonic map. -/
theorem main :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (EC n) M] [IsManifold 𝓘(ℂ, EC n) ∞ M] [IsManifold 𝓘(ℝ, EC n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, EC n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, EC n) ∞ (EC n)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, EC n) x)]
      (covM : CovariantDerivative 𝓘(ℝ, EC n) (EC n) (fun x : M ↦ TangentSpace 𝓘(ℝ, EC n) x)),
      IsLeviCivita covM → IsKahler covM → HasNegBisectionalCurvature covM →
    ∀ (k : ℕ) (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S]
      [ChartedSpace (ER k) S] [IsManifold 𝓘(ℝ, ER k) ∞ S]
      [RiemannianBundle (fun x : S ↦ TangentSpace 𝓘(ℝ, ER k) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, ER k) ∞ (ER k)
        (fun x : S ↦ TangentSpace 𝓘(ℝ, ER k) x)]
      (covS : CovariantDerivative 𝓘(ℝ, ER k) (ER k) (fun x : S ↦ TangentSpace 𝓘(ℝ, ER k) x)),
      IsLeviCivita covS →
    ∀ α : C(S, M), ∃ f : C(S, M),
      ContMDiff 𝓘(ℝ, ER k) 𝓘(ℝ, EC n) ∞ f ∧ IsHarmonic covS covM f ∧ α.Homotopic f := by
  sorry

end OMA.S_mo_434888
