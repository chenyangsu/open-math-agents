import Mathlib

/-!
# So, are the complex numbers perfectoid?

Source: https://mathoverflow.net/questions/499743
Credit: @chenyangsu, building on @ihor-sokoliuk (note #646363)

This statement formalizes the concrete elementary construction proposed in MathOverflow #499743:
the complex power-system space C^flat of continuous maps X : [0, +infty) -> C satisfying
X (t * n) = (X t) ^ n, the positive real tropical limit lim_{q -> +infty} (x^q + y^q)^{1/q} = max x y,
and the obstruction to defining addition on C^flat via the root limit lim_{t -> +infty} (X t + Y t)^{1/t}
for every branch choice. It addresses the specified power-system and root-limit addition rule in the question,
making no claim about other Archimedean tilting formalisms in the local Langlands program.
-/

namespace OMA.S_mo_499743

/-- A continuous complex power system on [0, +infty) in the sense of MathOverflow #499743:
a map X : ℝ → ℂ that is continuous on [0, +infty) and satisfies positive-integer power
compatibility X (t * n) = (X t) ^ n for all t ≥ 0 and n ≥ 1. This includes both the
zero system and all nonzero exponential systems t ↦ exp (c * t) (which also satisfy n = 0). -/
def IsPowerSystem (X : ℝ → ℂ) : Prop :=
  ContinuousOn X (Set.Ici (0 : ℝ)) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ n : ℕ, 1 ≤ n → X (t * (n : ℝ)) = (X t) ^ n

/-- Complete resolution of the elementary complex power-system and root-limit addition
construction proposed in MathOverflow #499743:
1. Classification of C^flat: a function X : ℝ → ℂ is a continuous power system iff it is
   identically 0 on [0, +infty) or of the form t ↦ exp (c * t) on [0, +infty) for a
   unique c : ℂ (and imposing compatibility for all n : ℕ including n = 0 selects precisely
   the nonzero exponential systems).
2. Positive real tropical degeneration: for all x, y ≥ 0, (x ^ q + y ^ q) ^ (q⁻¹) → max x y
   as q → +infty.
3. Failure of complex root-limit addition for every branch choice:
   (a) Concrete counterexample X t = 1, Y t = exp (I * pi * t) (both obeying full n : ℕ
       power compatibility): no sequence of n-th roots z n with (z n) ^ n = X n + Y n
       for n ≥ 1, and no real-parameter branch r : ℝ → ℂ agreeing with n-th roots at
       positive integers, converges at +infty.
   (b) General equal-modulus obstruction and tropical dichotomy: for any two nonzero complex
       power systems t ↦ exp (c₁ * t) and t ↦ exp (c₂ * t), if c₁.re = c₂.re and
       c₁.im ≠ c₂.im then the root-modulus ‖exp (c₁ * t) + exp (c₂ * t)‖ ^ (t⁻¹) fails to
       converge as t → +infty (precluding convergence of any branch choice r : ℝ → ℂ with
       ‖r t‖ ^ t = ‖exp (c₁ * t) + exp (c₂ * t)‖ eventually), whereas if c₁.re ≠ c₂.re or
       c₁.im = c₂.im then ‖exp (c₁ * t) + exp (c₂ * t)‖ ^ (t⁻¹) → max (exp c₁.re) (exp c₂.re). -/
theorem main :
    (∀ X : ℝ → ℂ,
      IsPowerSystem X ↔
        (∀ t : ℝ, 0 ≤ t → X t = 0) ∨
          ∃! c : ℂ, ∀ t : ℝ, 0 ≤ t → X t = Complex.exp (c * (t : ℂ))) ∧
    (∀ X : ℝ → ℂ,
      (ContinuousOn X (Set.Ici (0 : ℝ)) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ n : ℕ, X (t * (n : ℝ)) = (X t) ^ n) ↔
        ∃! c : ℂ, ∀ t : ℝ, 0 ≤ t → X t = Complex.exp (c * (t : ℂ))) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      Filter.Tendsto (fun q : ℝ => (x ^ q + y ^ q) ^ (q⁻¹ : ℝ))
        Filter.atTop (nhds (max x y))) ∧
    (let X : ℝ → ℂ := fun _ => 1
     let Y : ℝ → ℂ := fun t => Complex.exp (Complex.I * (Real.pi : ℂ) * (t : ℂ))
     (ContinuousOn X (Set.Ici (0 : ℝ)) ∧
       ∀ t : ℝ, 0 ≤ t → ∀ n : ℕ, X (t * (n : ℝ)) = (X t) ^ n) ∧
     (ContinuousOn Y (Set.Ici (0 : ℝ)) ∧
       ∀ t : ℝ, 0 ≤ t → ∀ n : ℕ, Y (t * (n : ℝ)) = (Y t) ^ n) ∧
     (∀ z : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → (z n) ^ n = X (n : ℝ) + Y (n : ℝ)) →
       ¬ ∃ L : ℂ, Filter.Tendsto z Filter.atTop (nhds L)) ∧
     (∀ r : ℝ → ℂ, (∀ n : ℕ, 1 ≤ n → (r (n : ℝ)) ^ n = X (n : ℝ) + Y (n : ℝ)) →
       ¬ ∃ L : ℂ, Filter.Tendsto r Filter.atTop (nhds L))) ∧
    (∀ c₁ c₂ : ℂ, c₁.re = c₂.re → c₁.im ≠ c₂.im →
      (¬ ∃ L : ℝ,
        Filter.Tendsto
          (fun t : ℝ => ‖Complex.exp (c₁ * (t : ℂ)) + Complex.exp (c₂ * (t : ℂ))‖ ^ (t⁻¹ : ℝ))
          Filter.atTop (nhds L)) ∧
      (∀ r : ℝ → ℂ,
        (∀ᶠ t : ℝ in Filter.atTop,
          ‖r t‖ ^ t = ‖Complex.exp (c₁ * (t : ℂ)) + Complex.exp (c₂ * (t : ℂ))‖) →
        ¬ ∃ L : ℂ, Filter.Tendsto r Filter.atTop (nhds L))) ∧
    (∀ c₁ c₂ : ℂ, c₁.re ≠ c₂.re ∨ c₁.im = c₂.im →
      Filter.Tendsto
        (fun t : ℝ => ‖Complex.exp (c₁ * (t : ℂ)) + Complex.exp (c₂ * (t : ℂ))‖ ^ (t⁻¹ : ℝ))
        Filter.atTop (nhds (max (Real.exp c₁.re) (Real.exp c₂.re)))) := by
  sorry

end OMA.S_mo_499743
