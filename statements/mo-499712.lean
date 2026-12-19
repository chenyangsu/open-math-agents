import Mathlib

/-!
# Rigorous analysis of an elliptic integration arising from physics

Source: https://mathoverflow.net/questions/499712
Credit: @chenyangsu

MathOverflow 499712 asks for a rigorous derivation of the small-parameter asymptotic expansion
of the SU(3) Seiberg-Witten period integral from Klemm, Lerche, and Theisen
(Nonperturbative Effective Actions of N=2 Supersymmetric Gauge Theories, pp. 47-48):

  I(δ₊, δ₋) = (1 / √3) ∫_{e₁}^{e₂} (3 x³ - u x) / √(∏_{i=1}^6 (x - eᵢ)) dx,

where u = 3 - (δ₊ + δ₋) / 2 and e₁, ..., e₆ are the six branch points satisfying
e₁ + e₄ + e₅ = 0 and e₂ + e₃ + e₆ = 0 (note that the MO post contained a transcription typo
swapping 12 and 36 in e₆; here e₆ = 2 (1 - δ₊ / 36 - δ₋ / 12) is the symmetric KLT root).

Under the exact singularity-free parametrization x(t) = e₁ + (e₂ - e₁) sin² t for t ∈ [0, π/2],
the endpoint factors √((x - e₁)(e₂ - x)) cancel identically against dx = 2 (e₂ - e₁) sin t cos t dt,
yielding a smooth, branch-cut-free complex integrand on [0, π/2] with principal square root
Q(x(t))^(1/2) where Q(x) = (x - e₃)(x - e₄)(x - e₅)(x - e₆) has strictly negative imaginary part
for small positive δ₊, δ₋.

We prove the full complex asymptotic expansion as δ₊, δ₋ → 0⁺:

  I(δ₊, δ₋) = -3 - (δ₊ / 12) (log δ₊ - i π - 2 log 2 - 3 log 3 - 1) + (log 2 / 6) δ₋
              + O((δ₊ + δ₋)^(3/2) (1 + |log δ₊|)).

In particular, its real part reproduces the Klemm-Lerche-Theisen formula
-3 - (δ₊ / 12) (log δ₊ - 2 log 2 - 3 log 3 - 1) + (log 2 / 6) δ₋ up to O((δ₊ + δ₋)^(3/2) (1 + |log δ₊|)).
-/

namespace OMA.S_mo_499712

/-- First branch point e₁ = -2 (1 - δ₊ / 12 - δ₋ / 36). -/
noncomputable def e1 (δp δm : ℝ) : ℂ :=
  -2 * (1 - (δp : ℂ) / 12 - (δm : ℂ) / 36)

/-- Second branch point e₂ = -(1 - i √(δ₊ / 3) - δ₊ / 36 - δ₋ / 12). -/
noncomputable def e2 (δp δm : ℝ) : ℂ :=
  -(1 - Complex.I * (Real.sqrt (δp / 3) : ℂ) - (δp : ℂ) / 36 - (δm : ℂ) / 12)

/-- Third branch point e₃ = -(1 + i √(δ₊ / 3) - δ₊ / 36 - δ₋ / 12). -/
noncomputable def e3 (δp δm : ℝ) : ℂ :=
  -(1 + Complex.I * (Real.sqrt (δp / 3) : ℂ) - (δp : ℂ) / 36 - (δm : ℂ) / 12)

/-- Fourth branch point e₄ = 1 + i √(δ₋ / 3) - δ₊ / 12 - δ₋ / 36. -/
noncomputable def e4 (δp δm : ℝ) : ℂ :=
  1 + Complex.I * (Real.sqrt (δm / 3) : ℂ) - (δp : ℂ) / 12 - (δm : ℂ) / 36

/-- Fifth branch point e₅ = 1 - i √(δ₋ / 3) - δ₊ / 12 - δ₋ / 36. -/
noncomputable def e5 (δp δm : ℝ) : ℂ :=
  1 - Complex.I * (Real.sqrt (δm / 3) : ℂ) - (δp : ℂ) / 12 - (δm : ℂ) / 36

/-- Sixth branch point e₆ = 2 (1 - δ₊ / 36 - δ₋ / 12), satisfying e₂ + e₃ + e₆ = 0. -/
noncomputable def e6 (δp δm : ℝ) : ℂ :=
  2 * (1 - (δp : ℂ) / 36 - (δm : ℂ) / 12)

/-- The Seiberg-Witten Coulomb-branch parameter u = 3 - (δ₊ + δ₋) / 2. -/
noncomputable def uParam (δp δm : ℝ) : ℂ :=
  3 - ((δp : ℂ) + (δm : ℂ)) / 2

/-- The singularity-free trigonometric parametrization x(t) = e₁ + (e₂ - e₁) sin² t on [0, π/2]. -/
noncomputable def xParam (δp δm t : ℝ) : ℂ :=
  e1 δp δm + (e2 δp δm - e1 δp δm) * (Real.sin t : ℂ) ^ 2

/-- The remaining quartic factor Q(x(t)) = (x(t) - e₃)(x(t) - e₄)(x(t) - e₅)(x(t) - e₆). -/
noncomputable def kltPoly (δp δm t : ℝ) : ℂ :=
  (xParam δp δm t - e3 δp δm) * (xParam δp δm t - e4 δp δm) *
    (xParam δp δm t - e5 δp δm) * (xParam δp δm t - e6 δp δm)

/-- The transformed integrand (2 / √3) (3 x(t)³ - u x(t)) / Q(x(t))^(1/2) on [0, π/2]. -/
noncomputable def kltIntegrand (δp δm t : ℝ) : ℂ :=
  (2 / (Real.sqrt 3 : ℂ)) * (3 * (xParam δp δm t) ^ 3 - uParam δp δm * xParam δp δm t) /
    (kltPoly δp δm t) ^ ((1 : ℂ) / 2)

/-- The Klemm-Lerche-Theisen SU(3) Seiberg-Witten period integral on [0, π/2]. -/
noncomputable def kltIntegral (δp δm : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..(Real.pi / 2), kltIntegrand δp δm t

theorem main :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ δp δm : ℝ, 0 < δp → δp ≤ ε₀ → 0 < δm → δm ≤ ε₀ →
        ‖kltIntegral δp δm -
          (-3 - (δp : ℂ) / 12 *
            ((Real.log δp : ℂ) - Complex.I * (Real.pi : ℂ) -
              2 * (Real.log 2 : ℂ) - 3 * (Real.log 3 : ℂ) - 1) +
            (Real.log 2 : ℂ) / 6 * (δm : ℂ))‖ ≤
          C * (δp + δm) ^ ((3 : ℝ) / 2) * (1 + |Real.log δp|) := by
  sorry

end OMA.S_mo_499712
