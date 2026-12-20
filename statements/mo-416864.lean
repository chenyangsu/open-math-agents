import Mathlib

/-!
# Semi-stable elliptic curves and Szpiro ratios

Source: https://mathoverflow.net/questions/416864
Credit: @chenyangsu

Question (Stanley Yao Xiao). For an elliptic curve `E / ℚ` with minimal discriminant
`Δ_min(E)` and conductor `N(E)`, the Szpiro ratio is
`β_E = log |Δ_min(E)| / log N(E)`. Is `β_E` dense over the interval `[1, 6]` as `E` varies over
semi-stable elliptic curves over `ℚ` (curves with no additive bad reduction)?
(The predecessor question, for all curves over `ℚ`, was answered affirmatively by Mike Bennett
using quadratic twists. On MathOverflow the present question has no answer; a comment of
Mike Bennett sketches a possible approach via Mordell curves.) We state the affirmative answer.

Conventions.
* Every elliptic curve over `ℚ` has a global minimal Weierstrass model over `ℤ`
  (Silverman, AEC, Cor. VIII.8.3, since `ℤ` is a PID). We let `E` range over such models:
  `W : WeierstrassCurve ℤ` with `W.Δ ≠ 0` (so `W` defines an elliptic curve over `ℚ`) and
  `IsGlobalMinimal W`, meaning `|W.Δ| ≤ |W'.Δ|` for every integral model `W'` that is
  isomorphic to `W` over `ℚ`, i.e. obtained from `W` by an admissible change of variables
  `C : VariableChange ℚ` (Mathlib's notion of isomorphism of Weierstrass curves). Then
  `Δ_min(E) = W.Δ`. The phrase 'given in short Weierstrass model, say' in the source only
  describes how curves are presented; `β_E` depends only on the isomorphism class over `ℚ`.
* For a minimal Weierstrass equation, reduction at `p` is additive iff `p ∣ Δ` and `p ∣ c₄`
  (Silverman, AEC, Prop. VII.5.1, valid for every prime including `2` and `3`; this is exactly
  Mathlib's `WeierstrassCurve.HasAdditiveReduction` for a minimal equation). So `E` is
  semi-stable iff no prime divides both `W.Δ` and `W.c₄` (`IsSemistable`).
* For a semi-stable curve the conductor exponent is `1` at multiplicative primes and `0` at good
  primes, so `N(E)` is the product of the primes dividing `Δ_min(E)` (`semistableConductor`).
* Density over `[1, 6]`: every `t ∈ [1, 6]` is a limit of Szpiro ratios of semi-stable curves,
  i.e. for every `ε > 0` some semi-stable `E` has `|β_E - t| < ε`.
-/

namespace OMA.S_mo_416864

open WeierstrassCurve

/-- An integral Weierstrass model `W` is a global minimal model: its discriminant has the least
absolute value among all integral Weierstrass models isomorphic to it over `ℚ`. -/
def IsGlobalMinimal (W : WeierstrassCurve ℤ) : Prop :=
  ∀ (W' : WeierstrassCurve ℤ) (C : VariableChange ℚ),
    C • (W.baseChange ℚ) = W'.baseChange ℚ → W.Δ.natAbs ≤ W'.Δ.natAbs

/-- For a minimal model `W`: no additive reduction at any prime `p`, i.e. no prime divides both
the discriminant and `c₄`. -/
def IsSemistable (W : WeierstrassCurve ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.Δ ∧ (p : ℤ) ∣ W.c₄)

/-- The conductor of a semi-stable curve with minimal model `W`: the product of the primes of bad
(multiplicative) reduction, i.e. of the primes dividing the minimal discriminant. -/
def semistableConductor (W : WeierstrassCurve ℤ) : ℕ :=
  ∏ p ∈ W.Δ.natAbs.primeFactors, p

/-- The Szpiro ratio `log |Δ_min| / log N` of a semi-stable curve with minimal model `W`. -/
noncomputable def szpiroRatio (W : WeierstrassCurve ℤ) : ℝ :=
  Real.log (W.Δ.natAbs : ℝ) / Real.log (semistableConductor W : ℝ)

/-- Szpiro ratios of semi-stable elliptic curves over `ℚ` are dense in `[1, 6]`. -/
theorem main :
    ∀ t ∈ Set.Icc (1 : ℝ) 6, ∀ ε : ℝ, 0 < ε →
      ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ IsGlobalMinimal W ∧ IsSemistable W ∧
        |szpiroRatio W - t| < ε := by
  sorry

end OMA.S_mo_416864
