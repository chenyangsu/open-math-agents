import Mathlib

/-!
# Joint mean values of arithmetic functions in sequences and families of sequences

Source: https://mathoverflow.net/questions/401032
Credit: @chenyangsu

MathOverflow 401032 asks an open-ended question about asymptotic formulas and upper or lower
bounds for joint mean values `∑_{n ≤ X} f(a_1(n)) f(a_2(n))` along pairs of structured integer
sequences and families of sequences, motivated by Beatty-sequence sums of the von Mangoldt
function, the divisor function, and Euler's totient function.

Building on the desk blueprints of @ihor-sokoliuk and @davidNbreslauer, we formalize three
concrete theorems answering three aspects of the question:
1. Family-averaged joint means over independent slopes in `[1, 2]`: for any arithmetic functions
   `f, g : ℕ → ℝ` with ordinary Cesaro means `u, v` and any real shifts `β₁, β₂`, the
   slope-averaged joint mean converges to `u * v`.
2. Fixed rationally independent positive slopes `α₁, α₂` (with `1, α₁, α₂` linearly independent
   over `ℚ`) and arbitrary real shifts `β₁, β₂`: the joint normalized Euler totient mean along
   the Beatty sequences `⌊α₁ n + β₁⌋₊, ⌊α₂ n + β₂⌋₊` converges to `(6 / π²)² = 1 / ζ(2)²`, and
   the unnormalized joint Euler totient sum divided by `X³` converges to
   `α₁ * α₂ / 3 * (6 / π²)²`.
3. Dependent irrational slopes obstruction for the motivating von Mangoldt sum: for the distinct
   positive irrational slopes `√2` and `4 - √2`, the joint von Mangoldt sum up to `X` is bounded
   by `C * (log X)²` for all `X ≥ 2`, showing that distinctness and irrationality alone do not
   imply a linear lower bound.
-/

namespace OMA.S_mo_401032

/-- The normalized Euler totient function `φ(m) / m`, defined to be `0` at `m = 0`. -/
noncomputable def normalizedTotient (m : ℕ) : ℝ :=
  if m = 0 then 0 else (Nat.totient m : ℝ) / (m : ℝ)

theorem main :
    (∀ (f g : ℕ → ℝ) (u v β₁ β₂ : ℝ),
      Filter.Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, f k)
        Filter.atTop (nhds u) →
      Filter.Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, g k)
        Filter.atTop (nhds v) →
      Filter.Tendsto
        (fun X : ℕ =>
          ∫ a₁ in (1 : ℝ)..2, ∫ a₂ in (1 : ℝ)..2,
            (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
              f ⌊a₁ * (n : ℝ) + β₁⌋₊ * g ⌊a₂ * (n : ℝ) + β₂⌋₊)
        Filter.atTop (nhds (u * v))) ∧
    (∀ (α₁ α₂ β₁ β₂ : ℝ),
      0 < α₁ → 0 < α₂ →
      LinearIndependent ℚ ![(1 : ℝ), α₁, α₂] →
      Filter.Tendsto
        (fun X : ℕ =>
          (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
            normalizedTotient ⌊α₁ * (n : ℝ) + β₁⌋₊ *
            normalizedTotient ⌊α₂ * (n : ℝ) + β₂⌋₊)
        Filter.atTop (nhds ((6 / Real.pi ^ 2) ^ 2)) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          ((X : ℝ) ^ 3)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
            (Nat.totient ⌊α₁ * (n : ℝ) + β₁⌋₊ : ℝ) *
            (Nat.totient ⌊α₂ * (n : ℝ) + β₂⌋₊ : ℝ))
        Filter.atTop (nhds (α₁ * α₂ / 3 * (6 / Real.pi ^ 2) ^ 2))) ∧
    (Irrational (Real.sqrt 2) ∧ Irrational (4 - Real.sqrt 2) ∧
      Real.sqrt 2 ≠ 4 - Real.sqrt 2 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
        ∑ n ∈ Finset.Icc 1 X,
          ArithmeticFunction.vonMangoldt ⌊Real.sqrt 2 * (n : ℝ)⌋₊ *
          ArithmeticFunction.vonMangoldt ⌊(4 - Real.sqrt 2) * (n : ℝ)⌋₊
          ≤ C * (Real.log (X : ℝ)) ^ 2) := by
  sorry

end OMA.S_mo_401032
