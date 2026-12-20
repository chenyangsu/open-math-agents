import Mathlib

/-!
# Extensions of Hilb's and Laplace's formulas to Jacobi polynomials for arbitrary real parameters

Source: https://mathoverflow.net/questions/358951
Credit: @chenyangsu

Szego's Orthogonal Polynomials states generalizations of Hilb's formula (Theorem 8.21.12, p. 197)
for alpha > -1 and arbitrary real beta, and of Laplace's formula (Theorem 8.21.13, p. 197) for
alpha > -1 and beta > -1. MathOverflow 358951 asks whether these asymptotic formulas extend to
Jacobi polynomials with alpha, beta <= -1 (and more generally arbitrary real parameters).

We formalize Jacobi polynomials via their standard explicit polynomial formula (Szego 4.3.2),
which is valid for all real alpha, beta without poles, and the Bessel function of the first kind
via its regularized power series (which automatically gives J_{-k}(z) = (-1)^k J_k(z) for
negative integers -k because Real.Gamma vanishes at nonpositive integers in Mathlib).
-/

namespace OMA.S_mo_358951

/-- Generalized binomial coefficient binom(a, m) = a (a - 1) ... (a - m + 1) / m!. -/
noncomputable def realBinom (a : ℝ) (m : ℕ) : ℝ :=
  (∏ j ∈ Finset.range m, (a - (j : ℝ))) / (m.factorial : ℝ)

/-- Jacobi polynomial P_n^{(α, β)}(x) for arbitrary real parameters α, β (Szego 4.3.2). -/
noncomputable def jacobiP (n : ℕ) (α β x : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∑ k ∈ Finset.range (n + 1),
    realBinom ((n : ℝ) + α) (n - k) * realBinom ((n : ℝ) + β) k *
      (x - 1) ^ k * (x + 1) ^ (n - k)

/-- Bessel function of the first kind J_α(z) for real order α and z > 0.
At negative integers α = -k, terms with m < k vanish since Real.Gamma (-j) = 0,
recovering J_{-k}(z) = (-1)^k J_k(z). -/
noncomputable def besselJ (α z : ℝ) : ℝ :=
  ∑' m : ℕ, ((-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + α + 1))) *
    (z / 2) ^ (2 * (m : ℝ) + α)

/-- Shifted degree parameter N = n + (α + β + 1) / 2 in Szego Theorems 8.21.12 and 8.21.13. -/
noncomputable def hilbN (n : ℕ) (α β : ℝ) : ℝ :=
  (n : ℝ) + (α + β + 1) / 2

/-- Amplitude factor k(θ) = π^{-1/2} (sin(θ/2))^{-α - 1/2} (cos(θ/2))^{-β - 1/2} in Szego 8.21.13. -/
noncomputable def laplaceK (α β θ : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * (Real.sin (θ / 2)) ^ (-α - 1 / 2) * (Real.cos (θ / 2)) ^ (-β - 1 / 2)

/-- Phase shift γ = -(α + 1/2) π / 2 in Szego Theorem 8.21.13. -/
noncomputable def laplaceGamma (α : ℝ) : ℝ :=
  -(α + 1 / 2) * (Real.pi / 2)

/-- Both Hilb's asymptotic formula (Szego Theorem 8.21.12) and Laplace's asymptotic formula
(Szego Theorem 8.21.13) for Jacobi polynomials extend verbatim to all real parameters α, β,
including α, β <= -1. -/
theorem main :
    (∀ (α β c ε : ℝ), 0 < c → 0 < ε →
      ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ), n₀ ≤ n →
        (∀ θ : ℝ, c / (n : ℝ) ≤ θ → θ ≤ Real.pi - ε →
          |(Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ β * jacobiP n α β (Real.cos θ) -
            (hilbN n α β) ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
              Real.sqrt (θ / Real.sin θ) * besselJ α (hilbN n α β * θ)|
            ≤ C * Real.sqrt θ * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
        (∀ θ : ℝ, 0 < θ → θ ≤ c / (n : ℝ) →
          |(Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ β * jacobiP n α β (Real.cos θ) -
            (hilbN n α β) ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
              Real.sqrt (θ / Real.sin θ) * besselJ α (hilbN n α β * θ)|
            ≤ C * θ ^ (α + 2) * (n : ℝ) ^ α)) ∧
    (∀ (α β c : ℝ), 0 < c →
      ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ), n₀ ≤ n →
        ∀ θ : ℝ, c / (n : ℝ) ≤ θ → θ ≤ Real.pi - c / (n : ℝ) →
          |jacobiP n α β (Real.cos θ) -
            (Real.sqrt (n : ℝ))⁻¹ * laplaceK α β θ *
              Real.cos (hilbN n α β * θ + laplaceGamma α)|
            ≤ C * (Real.sqrt (n : ℝ))⁻¹ * laplaceK α β θ * ((n : ℝ) * Real.sin θ)⁻¹) := by
  sorry

end OMA.S_mo_358951
