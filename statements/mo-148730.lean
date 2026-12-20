import Mathlib

/-!
# Compact self-dual Einstein metrics of negative scalar curvature

Source: https://mathoverflow.net/questions/148730
Credit: @chenyangsu

Question (Shinichiroh Matsuo): does a compact four-dimensional self-dual Einstein manifold with
negative scalar curvature have negative sectional curvature?  (It would follow from the folklore
conjecture that such a manifold is real-hyperbolic or complex-hyperbolic.)  As of the comments on
the question (Joel Fine) this is open; the question has no answers.

## Conventions

* `M` is a compact Hausdorff smooth (`C^∞`) manifold without boundary modelled on
  `E4 = EuclideanSpace ℝ (Fin 4)`, with a smooth Riemannian metric on its tangent bundle
  (Mathlib's `RiemannianBundle` / `IsContMDiffRiemannianBundle`); `⟪u, v⟫` is the metric.
* The Levi-Civita connection is encoded as an arbitrary Mathlib `CovariantDerivative` on the
  tangent bundle that is torsion free (`cov.torsion = 0`) and metric compatible
  (`cov.IsMetricCompatible`).  Such a connection exists and its values on sections that are
  differentiable at a point are uniquely determined there (Koszul formula), so quantifying over all
  of them is the same as speaking about the Levi-Civita connection.
* Curvature: `R(X,Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`, evaluated at `x` on the extensions
  `FiberBundle.extend` of tangent vectors (these are smooth on a neighbourhood of `x`, so by
  locality and tensoriality the value is the curvature tensor at `x`).  Mathlib writes `cov σ x v`
  for `(∇_v σ)(x)`.
* `Rm(X,Y,Z,T) = ⟪R(X,Y)Z, T⟫`, `Ric(Y,Z) = Σ_i Rm(e_i,Y,Z,e_i)` and `scal = Σ_i Ric(e_i,e_i)` for
  an orthonormal basis `e` of the tangent space (these do not depend on `e`); with these signs the
  round sphere has positive Ricci and sectional curvature.
* Sectional curvature of the plane spanned by linearly independent `u, v` has the sign of
  `Rm(u,v,v,u)`; negative sectional curvature means `Rm(u,v,v,u) < 0` for all such `u, v` at
  every point.
* Einstein with negative scalar curvature: `Ric = λ g` for a constant `λ < 0` (then
  `scal = 4 λ < 0`).
* Weyl tensor in dimension 4: `W = Rm - (1/2) Ric ⊙ g + (scal/12) g ⊙ g`, with the
  Kulkarni-Nomizu product
  `(h ⊙ k)(X,Y,Z,T) = h(X,T) k(Y,Z) + h(Y,Z) k(X,T) - h(X,Z) k(Y,T) - h(Y,T) k(X,Z)`.
* Orientation: a choice `o x` of orientation of every tangent space which is locally constant in
  the local trivializations of the tangent bundle (a continuous orientation).
* Self-dual means `W⁻ = 0`.  For a positively oriented orthonormal basis `e₀, e₁, e₂, e₃` the
  anti-self-dual 2-vectors are spanned by `e₀∧e₁ - e₂∧e₃`, `e₀∧e₂ - e₃∧e₁`, `e₀∧e₃ - e₁∧e₂`, and
  `W⁻ = 0` means that `W`, viewed as a bilinear form on 2-vectors via
  `W(X∧Y, Z∧T) = W(X,Y,Z,T)`, vanishes on all pairs of these.  The theorem quantifies over all
  continuous orientations, so it does not matter whether self-dual is read as `W⁻ = 0` or
  `W⁺ = 0` (reversing the orientation swaps them).
-/

open Bundle Manifold FiberBundle VectorField
open scoped ContDiff Topology

namespace OMA.S_mo_148730

/-- The model space `ℝ⁴`. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

section defs

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold 𝓘(ℝ, E4) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]

/-- The curvature `R(u,v)w = ∇_u ∇_V W - ∇_v ∇_U W - ∇_[U,V] W` at `x`, where `U, V, W` are the
extensions of `u, v, w` given by `FiberBundle.extend`. -/
noncomputable def curv
    (cov : CovariantDerivative 𝓘(ℝ, E4) E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x))
    (x : M) (u v w : TangentSpace 𝓘(ℝ, E4) x) : TangentSpace 𝓘(ℝ, E4) x :=
  cov (fun y ↦ cov (extend E4 w) y (extend E4 v y)) x u
    - cov (fun y ↦ cov (extend E4 w) y (extend E4 u y)) x v
    - cov (extend E4 w) x (mlieBracket 𝓘(ℝ, E4) (extend E4 u) (extend E4 v) x)

/-- The Riemann tensor `Rm(X,Y,Z,T) = ⟪R(X,Y)Z, T⟫`. -/
noncomputable def rm
    (cov : CovariantDerivative 𝓘(ℝ, E4) E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x))
    (x : M) (X Y Z T : TangentSpace 𝓘(ℝ, E4) x) : ℝ :=
  inner ℝ (curv cov x X Y Z) T

/-- The Ricci tensor `Ric(Y,Z) = Σ_i Rm(e_i,Y,Z,e_i)`, computed in an orthonormal basis `e`. -/
noncomputable def ric
    (cov : CovariantDerivative 𝓘(ℝ, E4) E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x))
    (x : M) (e : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) x))
    (Y Z : TangentSpace 𝓘(ℝ, E4) x) : ℝ :=
  ∑ i, rm cov x (e i) Y Z (e i)

/-- The scalar curvature `Σ_i Ric(e_i,e_i)`, computed in an orthonormal basis `e`. -/
noncomputable def scal
    (cov : CovariantDerivative 𝓘(ℝ, E4) E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x))
    (x : M) (e : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) x)) : ℝ :=
  ∑ i, ric cov x e (e i) (e i)

/-- The Kulkarni-Nomizu product of two bilinear forms. -/
def kn {V : Type*} (h k : V → V → ℝ) (X Y Z T : V) : ℝ :=
  h X T * k Y Z + h Y Z * k X T - h X Z * k Y T - h Y T * k X Z

/-- The Weyl tensor in dimension 4: `W = Rm - (1/2) Ric ⊙ g + (scal/12) g ⊙ g`. -/
noncomputable def weyl
    (cov : CovariantDerivative 𝓘(ℝ, E4) E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x))
    (x : M) (e : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) x))
    (X Y Z T : TangentSpace 𝓘(ℝ, E4) x) : ℝ :=
  rm cov x X Y Z T - (1 / 2) * kn (ric cov x e) (fun a b ↦ inner ℝ a b) X Y Z T
    + (scal cov x e / 12) * kn (fun a b ↦ inner ℝ a b) (fun a b ↦ inner ℝ a b) X Y Z T

/-- The index pairs `((a, b), (c, d))` of the anti-self-dual 2-vectors `e_a∧e_b - e_c∧e_d`:
`e₀∧e₁ - e₂∧e₃`, `e₀∧e₂ - e₃∧e₁`, `e₀∧e₃ - e₁∧e₂`. -/
def asdIdx : Fin 3 → (Fin 4 × Fin 4) × (Fin 4 × Fin 4)
  | 0 => ((0, 1), (2, 3))
  | 1 => ((0, 2), (3, 1))
  | 2 => ((0, 3), (1, 2))

/-- The Weyl tensor evaluated on the anti-self-dual 2-vectors number `k` and `l`, i.e.
`W(e_a∧e_b - e_c∧e_d, e_p∧e_q - e_r∧e_s)`. -/
noncomputable def weylASD
    (cov : CovariantDerivative 𝓘(ℝ, E4) E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x))
    (x : M) (e : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) x)) (k l : Fin 3) : ℝ :=
  let a := (asdIdx k).1.1
  let b := (asdIdx k).1.2
  let c := (asdIdx k).2.1
  let d := (asdIdx k).2.2
  let p := (asdIdx l).1.1
  let q := (asdIdx l).1.2
  let r := (asdIdx l).2.1
  let s := (asdIdx l).2.2
  weyl cov x e (e a) (e b) (e p) (e q) - weyl cov x e (e a) (e b) (e r) (e s)
    - weyl cov x e (e c) (e d) (e p) (e q) + weyl cov x e (e c) (e d) (e r) (e s)

/-- A continuous orientation of `M`: an orientation of each tangent space which is locally
constant when read in the local trivializations of the tangent bundle. -/
def IsContinuousOrientation
    (o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E4) x) (Fin 4)) : Prop :=
  ∀ x : M, ∀ᶠ y in 𝓝 x,
    ∃ hy : y ∈ (trivializationAt E4 (fun z : M ↦ TangentSpace 𝓘(ℝ, E4) z) x).baseSet,
      Orientation.map (Fin 4)
          ((trivializationAt E4 (fun z : M ↦ TangentSpace 𝓘(ℝ, E4) z) x).continuousLinearEquivAt
            ℝ y hy).toLinearEquiv (o y) =
        Orientation.map (Fin 4)
          ((trivializationAt E4 (fun z : M ↦ TangentSpace 𝓘(ℝ, E4) z) x).continuousLinearEquivAt
            ℝ x (mem_baseSet_trivializationAt E4 _ x)).toLinearEquiv (o x)

/-- Self-duality `W⁻ = 0` with respect to the orientation `o`: in every positively oriented
orthonormal basis, the Weyl tensor vanishes on pairs of anti-self-dual 2-vectors. -/
def IsSelfDual
    (cov : CovariantDerivative 𝓘(ℝ, E4) E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x))
    (o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E4) x) (Fin 4)) : Prop :=
  ∀ x : M, ∀ e : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) x),
    e.toBasis.orientation = o x → ∀ k l : Fin 3, weylASD cov x e k l = 0

/-- Einstein with Einstein constant `λ`: `Ric = λ g` at every point. -/
def IsEinstein
    (cov : CovariantDerivative 𝓘(ℝ, E4) E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x))
    (einsteinConst : ℝ) : Prop :=
  ∀ x : M, ∀ e : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) x),
    ∀ Y Z : TangentSpace 𝓘(ℝ, E4) x, ric cov x e Y Z = einsteinConst * inner ℝ Y Z

/-- The covariant derivative `cov` is the Levi-Civita connection of the (smooth) metric: it is
torsion free and compatible with the metric. -/
def IsLeviCivita
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E4) ∞ E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]
    (cov : CovariantDerivative 𝓘(ℝ, E4) E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)) : Prop :=
  haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, E4) 1 E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  cov.torsion = 0 ∧ cov.IsMetricCompatible

/-- Negative sectional curvature: `Rm(u,v,v,u) < 0` for all linearly independent `u, v`. -/
def HasNegSectionalCurvature
    (cov : CovariantDerivative 𝓘(ℝ, E4) E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)) : Prop :=
  ∀ x : M, ∀ u v : TangentSpace 𝓘(ℝ, E4) x, LinearIndependent ℝ ![u, v] →
    rm cov x u v v u < 0

end defs

/-- MathOverflow 148730: every compact oriented four-dimensional self-dual Einstein manifold with
negative scalar curvature has negative sectional curvature. -/
theorem main :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E4 M]
      [IsManifold 𝓘(ℝ, E4) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, E4) ∞ E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]
      (cov : CovariantDerivative 𝓘(ℝ, E4) E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)),
      IsLeviCivita cov →
      ∀ o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E4) x) (Fin 4),
        IsContinuousOrientation o → IsSelfDual cov o →
        (∃ einsteinConst : ℝ, einsteinConst < 0 ∧ IsEinstein cov einsteinConst) →
        HasNegSectionalCurvature cov := by
  sorry

end OMA.S_mo_148730
