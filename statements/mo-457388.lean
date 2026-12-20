import Mathlib

/-!
# Elliptic regularity and Sobolev spaces

Source: https://mathoverflow.net/questions/457388
Credit: @chenyangsu

Consider a linear partial differential operator D : C^infinity(R^d) -> C^infinity(R^d)
of order m with smooth complex coefficients,
  D u = sum_{|alpha| <= m} a_alpha(x) partial_x^alpha u,
which is elliptic in the sense that its principal symbol
  sigma_m(D)(x, xi) = sum_{|alpha| = m} a_alpha(x) (i * xi)^alpha
is nonzero for all x in R^d and all xi in R^d \ {0}.
Restrict D to C_c^infinity(R^d) -> C_c^infinity(R^d) and let overline(D) be its
functional-analytic graph closure in the Sobolev space H^s(R^d) for s in R.
If f in D(overline(D)) subset H^s(R^d) satisfies overline(D) f in C^infinity(R^d),
must f belong to C^infinity(R^d)?
-/

namespace OMA.S_mo_457388

open MeasureTheory TemperedDistribution
open scoped SchwartzMap ContDiff

/-- Ambient d-dimensional Euclidean space R^d. -/
abbrev Rn (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- First-order partial derivative in the i-th coordinate direction on R^d. -/
noncomputable def coordDeriv {d : ℕ} (i : Fin d) (φ : Rn d → ℂ) : Rn d → ℂ :=
  fun x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- Iterated partial derivative partial_x^alpha for a multi-index alpha : Fin d -> N. -/
noncomputable def partialDeriv {d : ℕ} (α : Fin d → ℕ) (φ : Rn d → ℂ) : Rn d → ℂ :=
  (List.finRange d).foldr (fun i f ↦ (coordDeriv i)^[α i] f) φ

/-- Finite set of all multi-indices alpha : Fin d -> N with |alpha| <= m. -/
def multiIndexFinset (d m : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic m).filter fun α ↦ ∑ i, α i ≤ m

/-- Finite set of all multi-indices alpha : Fin d -> N with |alpha| = m. -/
def principalMultiIndexFinset (d m : ℕ) : Finset (Fin d → ℕ) :=
  (multiIndexFinset d m).filter fun α ↦ ∑ i, α i = m

/-- A linear partial differential operator of order m on R^d with smooth coefficients. -/
structure DiffOp (d m : ℕ) where
  coeff : (Fin d → ℕ) → Rn d → ℂ
  smooth_coeff : ∀ α, ∑ i, α i ≤ m → ContDiff ℝ ∞ (coeff α)

/-- Action of a linear partial differential operator on functions R^d -> C. -/
noncomputable def DiffOp.apply {d m : ℕ} (D : DiffOp d m) (φ : Rn d → ℂ) : Rn d → ℂ :=
  fun x ↦ ∑ α ∈ multiIndexFinset d m, D.coeff α x * partialDeriv α φ x

/-- Principal symbol sigma_m(D)(x, xi) = sum_{|alpha| = m} a_alpha(x) * (I * xi)^alpha. -/
noncomputable def DiffOp.principalSymbol {d m : ℕ} (D : DiffOp d m) (x ξ : Rn d) : ℂ :=
  ∑ α ∈ principalMultiIndexFinset d m,
    D.coeff α x * ∏ i : Fin d, (Complex.I * (ξ i : ℂ)) ^ (α i)

/-- Ellipticity: the principal symbol is invertible (nonzero) at every (x, xi) with xi != 0. -/
def DiffOp.IsElliptic {d m : ℕ} (D : DiffOp d m) : Prop :=
  ∀ (x ξ : Rn d), ξ ≠ 0 → D.principalSymbol x ξ ≠ 0

/-- Convergence of a sequence of tempered distributions to f in the Sobolev space H^s(R^d),
defined via L^2 convergence of the Bessel potential (1 - (2 * pi)^(-2) * Delta)^(s/2). -/
def TendstoInSobolev {d : ℕ} (s : ℝ) (u : ℕ → 𝓢'(Rn d, ℂ)) (f : 𝓢'(Rn d, ℂ)) : Prop :=
  ∃ (u' : ℕ → Lp ℂ 2 (volume : Measure (Rn d))) (f' : Lp ℂ 2 (volume : Measure (Rn d))),
    (∀ n, besselPotential (Rn d) ℂ s (u n) = (u' n : 𝓢'(Rn d, ℂ))) ∧
    besselPotential (Rn d) ℂ s f = (f' : 𝓢'(Rn d, ℂ)) ∧
    Filter.Tendsto u' Filter.atTop (nhds f')

/-- Membership of (f, g) in the graph closure of D : C_c^infinity(R^d) -> C_c^infinity(R^d)
in H^s(R^d) x H^s(R^d). -/
def InGraphClosure {d m : ℕ} (D : DiffOp d m) (s : ℝ)
    (f g : 𝓢'(Rn d, ℂ)) : Prop :=
  ∃ (φ ψ : ℕ → 𝓢(Rn d, ℂ)),
    (∀ n, HasCompactSupport (φ n : Rn d → ℂ)) ∧
    (∀ n, (ψ n : Rn d → ℂ) = D.apply (φ n)) ∧
    TendstoInSobolev s (fun n ↦ (φ n : 𝓢'(Rn d, ℂ))) f ∧
    TendstoInSobolev s (fun n ↦ (ψ n : 𝓢'(Rn d, ℂ))) g

/-- A tempered distribution T belongs to C^infinity(R^d) if it is represented on compactly
supported smooth test functions by integration against a smooth function F : R^d -> C. -/
def IsSmoothDistribution {d : ℕ} (T : 𝓢'(Rn d, ℂ)) : Prop :=
  ∃ F : Rn d → ℂ, ContDiff ℝ ∞ F ∧
    ∀ (φ : 𝓢(Rn d, ℂ)), HasCompactSupport (φ : Rn d → ℂ) →
      T φ = ∫ x, φ x * F x

theorem main :
    ∀ (d : ℕ), 0 < d →
    ∀ (m : ℕ) (s : ℝ) (D : DiffOp d m), D.IsElliptic →
    ∀ (f g : 𝓢'(Rn d, ℂ)),
      InGraphClosure D s f g →
      IsSmoothDistribution g →
      IsSmoothDistribution f := by
  sorry

end OMA.S_mo_457388
