import Mathlib

/-!
# Average size of class groups of cyclotomic fields: three perspectives

Source: https://mathoverflow.net/questions/383573
Credit: @chenyangsu

For a number field `K` write `h(K)` for its class number, `R(K)` for its regulator and `Δ_K` for its
discriminant. For a family `F` of number fields, `F(X)` is the set of `K ∈ F` with `|Δ_K| ≤ X`
(finite by Hermite-Minkowski). For the imaginary (resp. real) quadratic fields the
Gauss-Mertens-Siegel theorem gives

  (1)  `∑_{K ∈ F(X)} h(K) R(K) ~ c X^(3/2)` as `X → ∞`, for a constant `c > 0`.

The question asks for a formula similar to (1) for three families of cyclotomic fields:

* `𝒦`: all cyclotomic fields;
* `𝒦'`: the fields `ℚ(ζ_p)`, where `p` runs over all primes;
* `𝒦_p`: the fields `ℚ(ζ_{p^n})`, where `p` is a fixed odd prime and `n` runs over the natural numbers;

and asks: is (1) known for `𝒦`, `𝒦'`, or `𝒦_p` for any odd prime `p`?

Conventions.
* `ℚ(ζ_m)` is `CyclotomicField m ℚ`; `h`, `R`, `Δ` are Mathlib's `NumberField.classNumber`,
  `NumberField.Units.regulator` and `NumberField.discr`.
* `F(X)` is a set of fields, so each field is counted once. Every cyclotomic field is `ℚ(ζ_n)` for
  exactly one `n ≥ 1` with `n ≢ 2 (mod 4)` (because `ℚ(ζ_n) = ℚ(ζ_{2n})` for odd `n`, and the fields
  `ℚ(ζ_n)` with `n ≢ 2 (mod 4)` are pairwise non-isomorphic), so `𝒦` is indexed by these `n`.
  `𝒦'` is indexed by the primes `p` (for `p = 2` the field is `ℚ`) and `𝒦_p` by `n ≥ 1`; the members
  for distinct indices are distinct fields. Adding or removing finitely many fields (such as `n = 0`
  in `𝒦_p`) does not change whether an asymptotic `~ c X^α` holds.
* `F(X)` is finite, so the sum over it is a `finsum` with finite support.
* A formula similar to (1) is read as `∑_{K ∈ F(X)} h(K) R(K) ~ c X^α` as `X → ∞` for some constants
  `c > 0` and `α > 0`; (1) itself is the case `α = 3/2`. (With `α ≤ 0` the sum would stay bounded,
  whereas `h(K) R(K) → ∞` along each family by Brauer-Siegel.)

`main` asserts that such a formula holds for at least one of `𝒦`, `𝒦'`, `𝒦_p` (`p` some odd prime).
-/

namespace OMA.S_mo_383573

open NumberField Filter Asymptotics

/-- `h(K) R(K)` for `K = ℚ(ζ_n)`. -/
noncomputable def hR (n : ℕ) : ℝ :=
  (classNumber (CyclotomicField n ℚ) : ℝ) * Units.regulator (CyclotomicField n ℚ)

/-- `|Δ_K|` for `K = ℚ(ζ_n)`, as a real number. -/
noncomputable def absDisc (n : ℕ) : ℝ :=
  |(discr (CyclotomicField n ℚ) : ℝ)|

/-- `∑_{K ∈ 𝒦(X)} h(K) R(K)`: all cyclotomic fields, written as `ℚ(ζ_n)` with `n ≥ 1`,
`n ≢ 2 (mod 4)`. -/
noncomputable def sumAll (X : ℝ) : ℝ :=
  ∑ᶠ (n : ℕ) (_ : 0 < n ∧ n % 4 ≠ 2 ∧ absDisc n ≤ X), hR n

/-- `∑_{K ∈ 𝒦'(X)} h(K) R(K)`: the fields `ℚ(ζ_p)`, `p` prime. -/
noncomputable def sumPrime (X : ℝ) : ℝ :=
  ∑ᶠ (p : ℕ) (_ : p.Prime ∧ absDisc p ≤ X), hR p

/-- `∑_{K ∈ 𝒦_p(X)} h(K) R(K)`: the fields `ℚ(ζ_{p^n})`, `n ≥ 1`. -/
noncomputable def sumPrimePow (p : ℕ) (X : ℝ) : ℝ :=
  ∑ᶠ (n : ℕ) (_ : 0 < n ∧ absDisc (p ^ n) ≤ X), hR (p ^ n)

/-- A formula similar to (1): `S(X) ~ c X^α` as `X → ∞`, with constants `c > 0` and `α > 0`. -/
def HasFormulaLike1 (S : ℝ → ℝ) : Prop :=
  ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ S ~[atTop] fun X => c * X ^ α

/-- Is (1) (or a formula similar to it) true for `𝒦`, `𝒦'`, or `𝒦_p` for some odd prime `p`? -/
theorem main :
    HasFormulaLike1 sumAll ∨ HasFormulaLike1 sumPrime ∨
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ HasFormulaLike1 (sumPrimePow p) := by
  sorry

end OMA.S_mo_383573
