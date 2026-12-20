import Mathlib

/-!
# Polyhedral approximation of Fubini--Study metric

Source: https://mathoverflow.net/questions/495435
Credit: @chenyangsu

Question (Anton Petrunin, MathOverflow 495435; also Problem 8, `Faceting Fubini–Study`, in his
`A gallery of open problems in geometry that keep me puzzled and amused`, arXiv:2510.11908).
A polyhedral metric on `ℂP²` is a length metric such that, for some triangulation, each
simplex is isometric to a simplex in Euclidean space. Such a metric is nonnegatively curved if
the total angle around each codimension-two simplex is at most `2π` (the MathOverflow text says
`codimension-one`, a slip: the arXiv version says `codimension-two`); the source states that this
is equivalent to nonnegative curvature in the sense of Alexandrov. Let `d` be the Fubini–Study
metric. Is there a sequence of nonnegatively curved polyhedral metrics `dₙ` on `ℂP²` converging
to `d`? The question has no answers or comments. We state the existence, as asked; a disproof
of `main` answers `no`.

Conventions.
- `ℂP² = ℙ ℂ (EuclideanSpace ℂ (Fin 3))` (Mathlib's projectivization of `ℂ³`), with its usual
  topology: the quotient topology from `ℂ³ ∖ {0}`. Mathlib has no topology on
  `Projectivization`, so it is defined below.
- Fubini–Study distance: `d([u],[v]) = arccos (|⟪u, v⟫| / (‖u‖ ‖v‖))` (holomorphic sectional
  curvature `4`, diameter `π/2`). It does not depend on the representatives. Rescaling `d` does
  not change the question, since a positive multiple of a nonnegatively curved polyhedral metric
  is again one.
- A metric on `ℂP²` is a function `ρ : ℂP² → ℂP² → ℝ` satisfying the metric axioms whose metric
  topology is the topology of `ℂP²`.
- Length metric: `ρ(x, y)` is the infimum of the `ρ`-lengths of continuous curves from `x` to
  `y`. The length of `γ` on `[0, 1]` is the supremum over partitions `0 = t₀ ≤ ⋯ ≤ t_k = 1` of
  `∑ ρ(γ tᵢ, γ tᵢ₊₁)`. (Every length is at least `ρ(x, y)`, so only the reverse bound is
  imposed. A continuous curve on `[0, 1]` extends continuously to `ℝ`, so curves are taken on
  `ℝ`.)
- Triangulation: a finite geometric simplicial complex `K` in some `ℝ^N` (Mathlib's
  `Geometry.SimplicialComplex`; every finite simplicial complex has such a realization) together
  with a homeomorphism `φ : |K| ≃ₜ ℂP²`. Polyhedral: for every face `s` of `K` (of every
  dimension), the set `φ(conv s)` with the restriction of `ρ` is isometric to a Euclidean simplex,
  i.e. to the convex hull of an affinely independent finite set in some `ℝ^m`.
- Nonnegative curvature in the sense of Alexandrov, for a compact length space: the
  `(1+3)`-point comparison holds for all quadruples, i.e. for all `p, x₁, x₂, x₃` with `p ≠ xᵢ`,
  `∠̃(p; x₁, x₂) + ∠̃(p; x₂, x₃) + ∠̃(p; x₃, x₁) ≤ 2π`, where `∠̃(p; x, y)` is the angle at `p̃` of
  a Euclidean triangle with side lengths `ρ(p, x)`, `ρ(p, y)`, `ρ(x, y)` (Alexander–Kapovitch–
  Petrunin, `Alexandrov geometry: foundations`, Chapter 8; by the globalization theorem the
  local and global versions agree for complete length spaces). The source states this is
  equivalent to the angle condition around codimension-two simplices, so we use it directly.
- Convergence: `dₙ → d` uniformly on `ℂP² × ℂP²`. This is equivalent to Gromov–Hausdorff
  convergence of `(ℂP², dₙ)` to `(ℂP², d)`: uniform convergence implies it, and conversely, by
  Perelman's stability theorem (the limit is a non-collapsed Alexandrov space) there are
  homeomorphisms `hₙ` of `ℂP²` that are `εₙ`-isometries with `εₙ → 0`, and the pull-backs
  `dₙ(hₙ ·, hₙ ·)` are again nonnegatively curved polyhedral metrics on `ℂP²` and converge
  uniformly to `d`.
-/

namespace OMA.S_mo_495435

open scoped Real

/-- The ambient space `ℂ³` with its Hermitian inner product. -/
abbrev V := EuclideanSpace ℂ (Fin 3)

/-- The complex projective plane `ℂP² = ℙ(ℂ³)`. -/
abbrev CP2 := Projectivization ℂ V

/-- The usual topology on `ℂP²`: the quotient topology from `ℂ³ ∖ {0}`. -/
instance : TopologicalSpace CP2 :=
  inferInstanceAs (TopologicalSpace (Quotient (projectivizationSetoid ℂ V)))

/-- The Fubini–Study distance `arccos (|⟪u, v⟫| / (‖u‖ ‖v‖))` between `[u]` and `[v]`. -/
noncomputable def fubiniStudy (p q : CP2) : ℝ :=
  Real.arccos (‖inner ℂ p.rep q.rep‖ / (‖p.rep‖ * ‖q.rep‖))

/-- `ρ` satisfies the axioms of a metric. -/
def IsMetricFn (ρ : CP2 → CP2 → ℝ) : Prop :=
  (∀ x, ρ x x = 0) ∧ (∀ x y, ρ x y = ρ y x) ∧ (∀ x y z, ρ x z ≤ ρ x y + ρ y z) ∧
    (∀ x y, ρ x y = 0 → x = y)

/-- The metric topology of `ρ` is the topology of `ℂP²`. -/
def InducesTopology (ρ : CP2 → CP2 → ℝ) : Prop :=
  ∀ U : Set CP2, IsOpen U ↔ ∀ x ∈ U, ∃ ε > 0, ∀ y, ρ x y < ε → y ∈ U

/-- The `ρ`-length of the curve `γ` on `[0, 1]`: the supremum over partitions
`0 = t₀ ≤ t₁ ≤ ⋯ ≤ t_k = 1` of `∑ ρ (γ tᵢ) (γ tᵢ₊₁)`. -/
noncomputable def curveLength (ρ : CP2 → CP2 → ℝ) (γ : ℝ → CP2) : ENNReal :=
  ⨆ (k : ℕ) (t : Fin (k + 1) → ℝ) (_ : Monotone t) (_ : t 0 = 0) (_ : t (Fin.last k) = 1),
    ENNReal.ofReal (∑ i : Fin k, ρ (γ (t i.castSucc)) (γ (t i.succ)))

/-- `ρ` is a length metric: `ρ x y` is the infimum of lengths of continuous curves from `x`
to `y`. -/
def IsLengthMetric (ρ : CP2 → CP2 → ℝ) : Prop :=
  ∀ x y : CP2, ∀ ε > 0, ∃ γ : ℝ → CP2, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
    curveLength ρ γ ≤ ENNReal.ofReal (ρ x y + ε)

/-- A simplex in Euclidean space `ℝ^m`: the convex hull of an affinely independent finite set. -/
def IsEuclideanSimplex {m : ℕ} (S : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∃ T : Finset (EuclideanSpace ℝ (Fin m)),
    AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin m)) ∧ S = convexHull ℝ (T : Set _)

/-- The set `A ⊆ ℂP²`, with the restriction of `ρ`, is isometric to a Euclidean simplex. -/
def IsometricToEuclideanSimplex (ρ : CP2 → CP2 → ℝ) (A : Set CP2) : Prop :=
  ∃ (m : ℕ) (ι : CP2 → EuclideanSpace ℝ (Fin m)),
    IsEuclideanSimplex (ι '' A) ∧ ∀ a ∈ A, ∀ b ∈ A, dist (ι a) (ι b) = ρ a b

/-- `ρ` is a polyhedral metric on `ℂP²`: a length metric (inducing the topology of `ℂP²`) such
that, for some triangulation `φ : |K| ≃ₜ ℂP²` by a finite simplicial complex `K`, the image of
every simplex of `K` is isometric to a simplex in Euclidean space. -/
def IsPolyhedralMetric (ρ : CP2 → CP2 → ℝ) : Prop :=
  IsMetricFn ρ ∧ InducesTopology ρ ∧ IsLengthMetric ρ ∧
    ∃ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
      (φ : K.space ≃ₜ CP2), K.faces.Finite ∧
      ∀ s ∈ K.faces, IsometricToEuclideanSimplex ρ
        (φ '' {x : K.space | (x : EuclideanSpace ℝ (Fin N)) ∈ convexHull ℝ (s : Set _)})

/-- The Euclidean comparison angle `∠̃(p; x, y)`: the angle at `p̃` of a Euclidean triangle with
side lengths `ρ p x`, `ρ p y`, `ρ x y` (used only when `p ≠ x` and `p ≠ y`). -/
noncomputable def cmpAngle (ρ : CP2 → CP2 → ℝ) (p x y : CP2) : ℝ :=
  Real.arccos ((ρ p x ^ 2 + ρ p y ^ 2 - ρ x y ^ 2) / (2 * ρ p x * ρ p y))

/-- Nonnegative curvature in the sense of Alexandrov: the `(1+3)`-point comparison
`∠̃(p; x₁, x₂) + ∠̃(p; x₂, x₃) + ∠̃(p; x₃, x₁) ≤ 2π` for all `p, x₁, x₂, x₃` with `p ≠ xᵢ`. -/
def IsNonnegCurved (ρ : CP2 → CP2 → ℝ) : Prop :=
  ∀ p x₁ x₂ x₃ : CP2, p ≠ x₁ → p ≠ x₂ → p ≠ x₃ →
    cmpAngle ρ p x₁ x₂ + cmpAngle ρ p x₂ x₃ + cmpAngle ρ p x₃ x₁ ≤ 2 * π

/-- MathOverflow 495435: there is a sequence of nonnegatively curved polyhedral metrics `dₙ` on
`ℂP²` converging (uniformly on `ℂP² × ℂP²`) to the Fubini–Study metric. -/
theorem main :
    ∃ d : ℕ → CP2 → CP2 → ℝ, (∀ n, IsPolyhedralMetric (d n) ∧ IsNonnegCurved (d n)) ∧
      TendstoUniformly (fun n (q : CP2 × CP2) => d n q.1 q.2)
        (fun q : CP2 × CP2 => fubiniStudy q.1 q.2) Filter.atTop := by
  sorry

end OMA.S_mo_495435
