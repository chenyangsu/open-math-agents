import Mathlib

/-!
# Is the Fourier Transform of $e^{i(zR\arctan(k/R))} \frac{1}{\sqrt{1 + k^2/R^2}}$ a nascent delta function?

Source: https://mathoverflow.net/questions/481206
Credit: @chenyangsu

The question. Let `R > 0`, `h = 1/R`, and `G ∈ C^∞(ℝ) ∩ L^∞(ℝ)` (real valued). The operator
`K_R : L²(ℝ) → ℓ²(hℤ)` has integral kernel

  `k_R(z, x) = (G(x) - G(z)) ∫_ℝ exp(-i (x k - z R arctan(k / R))) (1 + k² / R²)^(-1/2) dk`,

so `(K_R f)(z) = ∫_ℝ k_R(z, x) f(x) dx` for `z ∈ hℤ`. The asker wants to show
`‖K_R‖_{L²(ℝ) → ℓ²(hℤ)} → 0` as `R → ∞`. The Schur test is mentioned only as one possible
method, so the formal claim is the operator norm statement itself.

Conventions used below.
* `kIntegral R z x` is the inner `k`-integral. Its integrand has modulus `(1 + k²/R²)^(-1/2)`,
  which is not Lebesgue integrable, so the integral is read as the improper integral
  `lim_{L → ∞} ∫_{-L}^{L} … dk` (`limUnder atTop` of interval integrals). For `x ≠ 0` this
  limit exists, and it equals the two-sided improper integral; `x = 0` is a null set and does
  not affect the `x`-integral.
* `Kop R G f z = ∫ (G x - G z) * kIntegral R z x * f x dx` (Bochner integral over `x`).
* `z ∈ hℤ` is written `z = m / R` with `m : ℤ`.
* `ℓ²(hℤ)` carries the weighted norm `‖u‖² = h ∑_{m ∈ ℤ} |u(m h)|²`, the discretisation of
  the `L²` norm. For `R ≥ 1` the unweighted norm is `R^(1/2)` times larger, so the unweighted
  claim implies the weighted one; the claim stated here is the weaker of the two readings.
* `‖K_R‖ → 0` is written in its defining form: for every `ε > 0`, for all large `R`,
  `‖K_R f‖ ≤ ε ‖f‖` for every `f ∈ L²(ℝ)`. Both sides are squared and taken in `ℝ≥0∞`, so no
  junk value of a real `tsum` or `sup` can enter.
* `G ∈ C^∞ ∩ L^∞` is `ContDiff ℝ ∞ G` together with a uniform bound. The source allows
  further restrictions on `G`; the statement uses the class named in the source.
-/

namespace OMA.S_mo_481206

open MeasureTheory Filter Complex

open scoped ContDiff

/-- The inner `k`-integral `∫_ℝ exp(-i (x k - z R arctan(k/R))) (1 + k²/R²)^(-1/2) dk`,
taken as the improper integral `lim_{L → ∞} ∫_{-L}^{L}`. -/
noncomputable def kIntegral (R z x : ℝ) : ℂ :=
  limUnder atTop (fun L : ℝ => ∫ k in (-L)..L,
    cexp (-I * ((x * k - z * R * Real.arctan (k / R) : ℝ) : ℂ)) *
      ((1 / Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ))

/-- `(K_R f)(z) = ∫_ℝ (G(x) - G(z)) kIntegral R z x f(x) dx`. -/
noncomputable def Kop (R : ℝ) (G : ℝ → ℝ) (f : ℝ → ℂ) (z : ℝ) : ℂ :=
  ∫ x : ℝ, ((G x : ℂ) - (G z : ℂ)) * kIntegral R z x * f x

/-- The claim `‖K_R‖_{L²(ℝ) → ℓ²(hℤ)} → 0` as `R → ∞`, for every smooth bounded real `G`.
Squared form: `h ∑_{m ∈ ℤ} |(K_R f)(m h)|² ≤ ε² ∫ |f|²` with `h = 1/R`. -/
theorem main : ∀ G : ℝ → ℝ, ContDiff ℝ ∞ G → (∃ C : ℝ, ∀ x, |G x| ≤ C) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ f : ℝ → ℂ, MemLp f 2 volume →
      ENNReal.ofReal (1 / R) * ∑' m : ℤ, ‖Kop R G f ((m : ℝ) / R)‖ₑ ^ 2
        ≤ ENNReal.ofReal (ε ^ 2) * ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 := by
  sorry

end OMA.S_mo_481206
