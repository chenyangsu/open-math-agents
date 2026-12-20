import Mathlib

/-!
# Is this family of minimal tori compact?

Source: https://mathoverflow.net/questions/376529
Credit: @chenyangsu

Question (Eduardo Longa, 2020; no answers or comments on MathOverflow as of 2026-12-20).
Let `Σ` be a smooth 2-sphere and `M = Σ × S¹`. Fix an integer `n ≥ 0`. Is there a generic set `𝒮` of
Riemannian metrics on `Σ` such that, for every `g ∈ 𝒮`, there is a simple closed geodesic `C ⊂ (Σ, g)` for
which the family `𝓕ₙ(g)` of all embedded minimal tori in `M` whose intersection with the (totally
geodesic) torus `T = C × S¹` has exactly `n` connected components is compact with respect to smooth
convergence? The asker suspects the answer is yes, and `main` states the positive answer.

## Conventions (all concrete, in ambient coordinates)

* `Σ` is the unit sphere of `ℝ³ = EuclideanSpace ℝ (Fin 3)` (every smooth 2-sphere is diffeomorphic to it),
  and `S¹` is the unit circle of `ℂ`, so `M` is the subset `{(x, w) | ‖x‖ = 1, ‖w‖ = 1}` of `ℝ³ × ℂ`.
  `M` carries the product metric `g + dθ²`, with `dθ²` the metric induced on the unit circle by the
  Euclidean (real) inner product of `ℂ`; this is the product structure under which `C × S¹` is totally
  geodesic, as the question says.
* A smooth Riemannian metric `g` on `Σ` is encoded, bijectively, by the field `G : ℝ³ → (ℝ³ →L ℝ³ →L ℝ)`
  with `G x (v, w) = g_{x/‖x‖}(π v, π w)` for `x ≠ 0` (`π` the orthogonal projection onto `x^⊥`) and
  `G 0 = 0`. The fields arising this way are exactly those of `IsMetricField`: smooth on `ℝ³ ∖ {0}`,
  invariant under `x ↦ x / ‖x‖`, symmetric, killing the normal direction at unit points, positive definite
  on tangent planes, and zero at `0`. The metric is recovered by restricting `G p` to `T_pΣ = p^⊥`.
* The space `Met` of all smooth metrics carries the usual `C^∞` topology: the coarsest topology making each
  map `G ↦ (p ↦ D^m G p)` (the `m`-th ambient derivative, `m = 0, 1, 2, …`, restricted to the unit sphere)
  continuous into the space of functions with uniform convergence. Since `G` is constant along rays, these
  sup-seminorms are the standard Fréchet seminorms of `C^∞(Σ, Sym² T*Σ)`.
* Generic means Baire generic: `𝒮` belongs to the filter `residual Met`, i.e. contains a countable
  intersection of open dense subsets of `Met`. This is the meaning of generic metric in minimal surface
  theory (e.g. White's bumpy metrics theorem).
* A closed geodesic is a nonconstant smooth `1`-periodic curve `γ : ℝ → Σ` that is a critical point of the
  energy `∫₀¹ g(γ', γ') dt` for every smooth `1`-periodic variation through curves in `Σ`; these are exactly
  the closed geodesics parametrized proportionally to arc length. It is simple when `γ s = γ t` forces
  `s - t ∈ ℤ`. Then `C = range γ` and `T = C × S¹`.
* An embedded torus in `M` is the image of a smooth map `φ : ℝ × ℝ → ℝ³ × ℂ` with values in `M`, periodic
  under `ℤ²`, with injective differential everywhere, and injective modulo `ℤ²` (an injective immersion of
  the compact torus `ℝ² / ℤ²`, hence an embedding). Its area is `∫_{[0,1]²} √(EG - F²)` for the first
  fundamental form `E, F, G` of `φ` in the product metric. It is minimal when every smooth variation of
  `φ` through `ℤ²`-periodic maps into `M` has zero first variation of area; by the first variation
  formula this is vanishing mean curvature.
* The number of connected components of `S ∩ T` is counted with `ENat.card` (infinitely many components
  give `⊤`, never a natural number).
* A family `𝓕` of embedded tori is compact with respect to smooth convergence when every sequence in `𝓕`
  has a subsequence converging smoothly to a member of `𝓕`: after reparametrization by torus embeddings,
  every derivative (of every order `m`, including `m = 0`) converges uniformly. This is smooth
  convergence of surfaces with multiplicity one, i.e. normal graphs over the limit with graph functions
  tending to zero in `C^∞`.
-/

open scoped ContDiff UniformConvergence
open MeasureTheory

namespace OMA.S_mo_376529

/-- Ambient Euclidean space `ℝ³`; the sphere `Σ` is its unit sphere. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Real bilinear forms on `ℝ³`. -/
abbrev Bil : Type := E3 →L[ℝ] E3 →L[ℝ] ℝ

/-- Ambient space `ℝ³ × ℂ` containing `M = Σ × S¹`. -/
abbrev P : Type := E3 × ℂ

/-- `G` is the ambient encoding of a smooth Riemannian metric on the unit sphere of `ℝ³`
(see the module docstring). -/
def IsMetricField (G : E3 → Bil) : Prop :=
  ContDiffOn ℝ ∞ G {x | x ≠ 0} ∧
  G 0 = 0 ∧
  (∀ x : E3, x ≠ 0 → G x = G (‖x‖⁻¹ • x)) ∧
  (∀ x v w : E3, G x v w = G x w v) ∧
  (∀ x w : E3, ‖x‖ = 1 → G x x w = 0) ∧
  (∀ x v : E3, ‖x‖ = 1 → inner ℝ x v = 0 → v ≠ 0 → 0 < G x v v)

/-- The space of all smooth Riemannian metrics on the 2-sphere. -/
def Met : Type := {G : E3 → Bil // IsMetricField G}

/-- The `m`-th ambient derivative of `G` on the unit sphere, as a function with the uniform structure. -/
noncomputable def jet (G : E3 → Bil) (m : ℕ) :=
  UniformFun.ofFun (fun p : Metric.sphere (0 : E3) 1 => iteratedFDeriv ℝ m G p)

/-- The `C^∞` topology on smooth metrics: uniform convergence on the sphere of all derivatives. -/
noncomputable instance : TopologicalSpace Met :=
  TopologicalSpace.induced (fun g : Met => fun m : ℕ => jet g.1 m) inferInstance

/-- The product metric `g + dθ²` on `M ⊂ ℝ³ × ℂ`, evaluated at `q` on the vectors `u`, `v`. -/
noncomputable def prodMetric (G : E3 → Bil) (q u v : P) : ℝ :=
  G q.1 u.1 v.1 + inner ℝ u.2 v.2

/-- Energy `∫₀¹ g(γ', γ') dt` of a `1`-periodic curve in the sphere. -/
noncomputable def energy (G : E3 → Bil) (γ : ℝ → E3) : ℝ :=
  ∫ t in (0 : ℝ)..1, G (γ t) (deriv γ t) (deriv γ t)

/-- `Γ` is a smooth variation of the loop `γ` through `1`-periodic curves in the sphere. -/
def IsLoopVariation (γ : ℝ → E3) (Γ : ℝ → ℝ → E3) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry Γ) ∧
  (∀ s t : ℝ, ‖Γ s t‖ = 1) ∧
  (∀ s t : ℝ, Γ s (t + 1) = Γ s t) ∧
  Γ 0 = γ

/-- `γ` is a simple closed geodesic of the metric encoded by `G`, parametrized with period `1`. -/
def IsSimpleClosedGeodesic (G : E3 → Bil) (γ : ℝ → E3) : Prop :=
  ContDiff ℝ ∞ γ ∧
  (∀ t : ℝ, ‖γ t‖ = 1) ∧
  (∀ t : ℝ, γ (t + 1) = γ t) ∧
  (∃ s t : ℝ, γ s ≠ γ t) ∧
  (∀ Γ : ℝ → ℝ → E3, IsLoopVariation γ Γ → HasDerivAt (fun s => energy G (Γ s)) 0 0) ∧
  (∀ s t : ℝ, γ s = γ t → ∃ k : ℤ, s - t = k)

/-- `φ` is a `ℤ²`-periodic parametrization of an embedded torus in `M = Σ × S¹`. -/
def IsTorusParam (φ : ℝ × ℝ → P) : Prop :=
  ContDiff ℝ ∞ φ ∧
  (∀ z : ℝ × ℝ, ‖(φ z).1‖ = 1 ∧ ‖(φ z).2‖ = 1) ∧
  (∀ z : ℝ × ℝ, φ (z + (1, 0)) = φ z ∧ φ (z + (0, 1)) = φ z) ∧
  (∀ z : ℝ × ℝ, Function.Injective (fderiv ℝ φ z)) ∧
  (∀ z w : ℝ × ℝ, φ z = φ w → ∃ a b : ℤ, z.1 - w.1 = a ∧ z.2 - w.2 = b)

/-- The area element `√(EG - F²)` of `φ` at `z` in the product metric. -/
noncomputable def areaDensity (G : E3 → Bil) (φ : ℝ × ℝ → P) (z : ℝ × ℝ) : ℝ :=
  Real.sqrt (prodMetric G (φ z) (fderiv ℝ φ z (1, 0)) (fderiv ℝ φ z (1, 0)) *
      prodMetric G (φ z) (fderiv ℝ φ z (0, 1)) (fderiv ℝ φ z (0, 1)) -
    prodMetric G (φ z) (fderiv ℝ φ z (1, 0)) (fderiv ℝ φ z (0, 1)) ^ 2)

/-- Area of the torus parametrized by `φ` (integral over the fundamental domain `[0,1]²`). -/
noncomputable def area (G : E3 → Bil) (φ : ℝ × ℝ → P) : ℝ :=
  ∫ z in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, areaDensity G φ z

/-- `H` is a smooth variation of `φ` through `ℤ²`-periodic maps into `M`. -/
def IsTorusVariation (φ : ℝ × ℝ → P) (H : ℝ → ℝ × ℝ → P) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => H p.1 p.2) ∧
  (∀ (s : ℝ) (z : ℝ × ℝ), ‖(H s z).1‖ = 1 ∧ ‖(H s z).2‖ = 1) ∧
  (∀ (s : ℝ) (z : ℝ × ℝ), H s (z + (1, 0)) = H s z ∧ H s (z + (0, 1)) = H s z) ∧
  H 0 = φ

/-- `φ` parametrizes an embedded minimal torus in `(M, g + dθ²)`. -/
def IsMinimalTorusParam (G : E3 → Bil) (φ : ℝ × ℝ → P) : Prop :=
  IsTorusParam φ ∧
  ∀ H : ℝ → ℝ × ℝ → P, IsTorusVariation φ H → HasDerivAt (fun s => area G (H s)) 0 0

/-- The torus `T = C × S¹` with `C = range γ`. -/
def torusT (γ : ℝ → E3) : Set P :=
  {q | q.1 ∈ Set.range γ ∧ ‖q.2‖ = 1}

/-- The family `𝓕ₙ(g)`: embedded minimal tori `S ⊂ M` such that `S ∩ T` has exactly `n` connected
components. -/
def family (G : E3 → Bil) (γ : ℝ → E3) (n : ℕ) : Set (Set P) :=
  {S | (∃ φ : ℝ × ℝ → P, IsMinimalTorusParam G φ ∧ Set.range φ = S) ∧
    ENat.card (ConnectedComponents ↥(S ∩ torusT γ)) = n}

/-- `ψ k → ψlim` in `C^∞`: every derivative converges uniformly. -/
def SmoothlyConverges (ψ : ℕ → ℝ × ℝ → P) (ψlim : ℝ × ℝ → P) : Prop :=
  ∀ m : ℕ, TendstoUniformly (fun k z => iteratedFDeriv ℝ m (ψ k) z)
    (fun z => iteratedFDeriv ℝ m ψlim z) Filter.atTop

/-- A family of embedded tori in `M` is compact with respect to smooth convergence. -/
def IsSmoothlyCompact (𝓕 : Set (Set P)) : Prop :=
  ∀ S : ℕ → Set P, (∀ k, S k ∈ 𝓕) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Slim ∈ 𝓕, ∃ ψ : ℕ → ℝ × ℝ → P, ∃ ψlim : ℝ × ℝ → P,
      (∀ k, IsTorusParam (ψ k) ∧ Set.range (ψ k) = S (σ k)) ∧
      IsTorusParam ψlim ∧ Set.range ψlim = Slim ∧ SmoothlyConverges ψ ψlim

/-- MO 376529, positive answer: for every `n ≥ 0` there is a generic set `𝒮` of smooth metrics on `S²`
such that every `g ∈ 𝒮` has a simple closed geodesic `C` with `𝓕ₙ(g)` compact in the smooth topology. -/
theorem main : ∀ n : ℕ, ∃ 𝒮 : Set Met, 𝒮 ∈ residual Met ∧
    ∀ g ∈ 𝒮, ∃ γ : ℝ → E3, IsSimpleClosedGeodesic g.1 γ ∧ IsSmoothlyCompact (family g.1 γ n) := by
  sorry

end OMA.S_mo_376529
