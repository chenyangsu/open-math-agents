import Mathlib

/-!
# Coefficients of noncongruence modular cuspforms

Source: https://mathoverflow.net/questions/486488
Credit: @chenyangsu

The question (David Lowry-Duda, 2025). Let `f` be a weight `k` holomorphic cusp form on a
noncongruence subgroup of `SL(2, ℤ)`, with Fourier expansion at the cusp infinity
`f(z) = ∑_{n ≥ 1} a(n) e((n - α) z / q)`, where `e(w) = exp(2 π i w)`, `q > 0` is the cusp width
and `0 ≤ α < 1` is the cusp parameter. (The post writes `exp((n - α) z / q)`; the factor `2 π i`
is the standard normalisation of Selberg 1965, without which the series is not a Fourier series.)
Selberg proved `|a(n)| ≪ n ^ (k/2 - 1/5)`. For congruence groups the Rankin-Selberg asymptotic
`∑_{n ≤ X} |a(n)|^2 = A X^k + O(X^(k - 2/5))` shows that `|a(n)| ≪ n ^ ((k-1)/2)` on average,
and Deligne proved `|a(n)| ≪_ε n ^ ((k-1)/2 + ε)` pointwise. The post asks:

1. Do the coefficients of noncongruence cusp forms also satisfy a Deligne-type bound?
2. Can we show that this happens on average?

Formalisation.
* `Γ : Subgroup SL(2, ℤ)` has finite index and is not a congruence subgroup
  (`CongruenceSubgroup.IsCongruenceSubgroup Γ` means `Gamma N ≤ Γ` for some `N ≠ 0`).
* `f : CuspForm Γ k` is a Mathlib cusp form of integer weight `k` for `Γ` (holomorphic on the
  upper half plane, invariant under the weight `k` slash action of `Γ`, vanishing at every cusp).
  No weight is excluded; for `k ≤ 0` every cusp form is zero.
* The Fourier expansion at infinity is taken in exactly the shape of the post: any real `q > 0`,
  any `α ∈ [0, 1)` and any coefficients `a : ℕ → ℂ` (only `a n` with `n ≥ 1` are used) with
  `f z = ∑_{n ≥ 1} a n * exp (2 π i (n - α) z / q)` for every `z` in the upper half plane.
  The genuine expansion at the cusp infinity (cusp width `q`, `α ∈ {0, 1/2}`) is one such
  choice, so the hypothesis is satisfiable. Any other admissible choice of `q, α` gives the same
  nonzero coefficients reindexed by `n ↦ n'` with `n' ≍ n`, so it gives no extra strength.
* Part 1 is the Deligne-type bound: for every `ε > 0` there is `C` with
  `‖a n‖ ≤ C * n ^ ((k - 1)/2 + ε)` for all `n ≥ 1`.
* Part 2 is the on-average version that the post reads off from the mean square: there is `C`
  with `∑_{1 ≤ n ≤ N} ‖a n‖ ^ 2 ≤ C * N ^ k` for all `N ≥ 1`.

The theorem `main` asserts both parts for every such `Γ`, `k`, `f`, `q`, `α`, `a`.
-/

namespace OMA.S_mo_486488

open Complex UpperHalfPlane

theorem main :
    ∀ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) [Γ.FiniteIndex],
      ¬ CongruenceSubgroup.IsCongruenceSubgroup Γ →
      ∀ (k : ℤ) (f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k)
        (q α : ℝ) (a : ℕ → ℂ), 0 < q → 0 ≤ α → α < 1 →
        (∀ z : ℍ, HasSum (fun n : ℕ => a (n + 1) *
            Complex.exp (2 * Real.pi * Complex.I * (((n + 1 : ℕ) : ℂ) - α) * (z : ℂ) / q))
            (f z)) →
        (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
            ‖a n‖ ≤ C * (n : ℝ) ^ (((k : ℝ) - 1) / 2 + ε)) ∧
        (∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
            ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 ≤ C * (N : ℝ) ^ k) := by
  sorry

end OMA.S_mo_486488
