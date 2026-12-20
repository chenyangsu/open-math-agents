import Mathlib

/-!
# Unusual generalization of the law of large numbers

Source: https://mathoverflow.net/questions/203935
Credit: @chenyangsu (mathematical blueprint from @seionwon, Left to Solve desk note #2320576)

In Gauge Fields and Strings (section 9.1), A. Polyakov evaluates a path integral by dividing
[0, T] into N = T / eps subintervals of length eps > 0 and considering, for small c > 0 and
real R, the N-dimensional complex-weighted integral

  I(T, N, c, R) = int_{R^N} (prod_{t=1}^N (gamma_t - i c)^{-2} exp(i eps (gamma_t - i c)))
                    * Phi(R, -i eps sum_{t=1}^N (gamma_t - i c)^{-1}) dgamma_1 ... dgamma_N,

where Phi(R, x) = x^{-2} exp(-R^2 / x). Normalizing by the N-th power of the one-dimensional
total mass Z_1(eps, c) = int_R (gamma - i c)^{-2} exp(i eps (gamma - i c)) dgamma gives
normalizedPolyakov(T, N, c, R). MathOverflow question 203935 asks how legitimate it is to
apply a formal complex law of large numbers as eps -> 0 (N -> infty), replacing the sum
S_N = -i eps sum_{t=1}^N (gamma_t - i c)^{-1} inside Phi by its formal complex expectation
N * E[-i eps (gamma - i c)^{-1}] = T^2 / (2 N).

Theorem `main` gives a complete rigorous resolution:
1. Exact 1D complex moments: Z_1(eps, c) = -2 pi eps (independent of c > 0) and the normalized
   complex expectation of -i eps (gamma - i c)^{-1} is eps^2 / 2, yielding the LLN mean
   T^2 / (2 N).
2. Exact c-independent 4D Fourier / semicircle representation for all N >= 5 (the sharp
   threshold for joint absolute integrability of the Polyakov-Gaussian double integral; the
   original Lebesgue integral diverges for N <= 2 for all R and for N = 3 at R = 0), together
   with exact compact support: normalizedPolyakov(T, N, c, R) = 0 whenever |R| >= T.
3. Failure of the naive complex LLN at every fixed nonzero R: for all T > 0, c > 0, and R != 0,
   normalizedPolyakov(T, N, c, R) / Phi(R, T^2 / (2 N)) -> 0 as N -> infty.
4. Validity of the complex LLN in the diffusive regime R = r T / sqrt(N) (including R = 0):
   the ratio converges to 1 as N -> infty.
5. Exact moderate-deviation transition at R = a T / N^{1/4}: the ratio converges to
   exp(-2 a^4 / 3) as N -> infty, pinpointing the exact scale where the complex LLN breaks down.
-/

namespace OMA.S_mo_203935

open MeasureTheory Complex Filter

/-- Polyakov kernel `Phi(R, x) = x^{-2} exp(-R^2 / x)`. -/
noncomputable def Phi (R : ℝ) (x : ℂ) : ℂ :=
  (x ^ 2)⁻¹ * Complex.exp (-(R : ℂ) ^ 2 / x)

/-- One-dimensional complex weight `(gamma - i c)^{-2} exp(i eps (gamma - i c))`. -/
noncomputable def weight (ε c γ : ℝ) : ℂ :=
  (((γ : ℂ) - Complex.I * (c : ℂ)) ^ 2)⁻¹ *
    Complex.exp (Complex.I * (ε : ℂ) * ((γ : ℂ) - Complex.I * (c : ℂ)))

/-- One-dimensional total mass `Z_1(eps, c) = int_R weight(eps, c, gamma) dgamma`. -/
noncomputable def totalMass (ε c : ℝ) : ℂ :=
  ∫ γ : ℝ, weight ε c γ

/-- Scaled sum `S_N(gamma) = -i (T / N) sum_{t : Fin N} (gamma_t - i c)^{-1}`. -/
noncomputable def polyakovSum (T : ℝ) (N : ℕ) (c : ℝ) (γ : Fin N → ℝ) : ℂ :=
  -Complex.I * ((T / (N : ℝ) : ℝ) : ℂ) *
    ∑ t : Fin N, ((γ t : ℂ) - Complex.I * (c : ℂ))⁻¹

/-- Unnormalized N-dimensional Polyakov integral over `R^N`. -/
noncomputable def polyakovIntegral (T : ℝ) (N : ℕ) (c R : ℝ) : ℂ :=
  ∫ γ : Fin N → ℝ,
    (∏ t : Fin N, weight (T / (N : ℝ)) c (γ t)) * Phi R (polyakovSum T N c γ)

/-- Normalized Polyakov integral `I(T, N, c, R) / Z_1(T / N, c)^N`. -/
noncomputable def normalizedPolyakov (T : ℝ) (N : ℕ) (c R : ℝ) : ℂ :=
  polyakovIntegral T N c R / (totalMass (T / (N : ℝ)) c) ^ N

/-- Wigner semicircle characteristic function `(2/pi) int_{-1}^1 cos(2 r t) sqrt(1 - t^2) dt`,
which equals `J_1(2 r) / r` for `r != 0` and `1` at `r = 0`. -/
noncomputable def semicircleChar (r : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ t in (-1 : ℝ)..(1 : ℝ), Real.cos (2 * r * t) * Real.sqrt (1 - t ^ 2)

theorem main :
    (∀ ε c : ℝ, 0 < ε → 0 < c →
      totalMass ε c = -((2 * Real.pi * ε : ℝ) : ℂ) ∧
      (∫ γ : ℝ, (-Complex.I * (ε : ℂ) * ((γ : ℂ) - Complex.I * (c : ℂ))⁻¹) * weight ε c γ) /
        totalMass ε c = ((ε ^ 2 / 2 : ℝ) : ℂ)) ∧
    (∀ T c R : ℝ, 0 < T → 0 < c → ∀ N : ℕ, 5 ≤ N →
      normalizedPolyakov T N c R =
        (((Real.pi ^ 2 : ℝ) : ℂ)⁻¹) *
          ∫ u : Fin 4 → ℝ,
            ((semicircleChar ((T / (N : ℝ)) * Real.sqrt (∑ j : Fin 4, (u j) ^ 2)) : ℂ) ^ N) *
              Complex.exp (2 * Complex.I * (R : ℂ) * (u 0 : ℂ)) ∧
      (T ≤ |R| → normalizedPolyakov T N c R = 0)) ∧
    (∀ T c R : ℝ, 0 < T → 0 < c → R ≠ 0 →
      Tendsto (fun N : ℕ =>
        normalizedPolyakov T N c R / Phi R ((T ^ 2 / (2 * (N : ℝ)) : ℝ) : ℂ))
        atTop (nhds 0)) ∧
    (∀ T c r : ℝ, 0 < T → 0 < c →
      Tendsto (fun N : ℕ =>
        normalizedPolyakov T N c (r * T / Real.sqrt (N : ℝ)) /
          Phi (r * T / Real.sqrt (N : ℝ)) ((T ^ 2 / (2 * (N : ℝ)) : ℝ) : ℂ))
        atTop (nhds 1)) ∧
    (∀ T c a : ℝ, 0 < T → 0 < c →
      Tendsto (fun N : ℕ =>
        normalizedPolyakov T N c (a * T / (N : ℝ) ^ ((1 : ℝ) / 4)) /
          Phi (a * T / (N : ℝ) ^ ((1 : ℝ) / 4)) ((T ^ 2 / (2 * (N : ℝ)) : ℝ) : ℂ))
        atTop (nhds ((Real.exp (-(2 / 3 : ℝ) * a ^ 4) : ℝ) : ℂ))) := by
  sorry

end OMA.S_mo_203935
