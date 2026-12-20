import Mathlib

/-!
# Asymptotic expansion of Jacobi function

Source: https://mathoverflow.net/questions/443831
Credit: @chenyangsu

For real parameters `α > -1` and integer `β` with `α ± β > -1`, define the Jacobi weight
`A_{α,β}(t) = (sinh t)^(2α + 1) * (cosh t)^(2β + 1)` and differential operator
`L_{α,β} f = f'' + (A'_{α,β} / A_{α,β}) f'`.
The Jacobi function `φ_λ^{α,β}` is the unique `C^2` solution on `[0, ∞)` of the initial value
problem `L_{α,β} f = -(λ^2 + (α + β + 1)^2) f`, `f(0) = 1`, `f'(0) = 0`.

MathOverflow 443831 asks whether the Stanton-Tomas / Brandolini-Gigante Bessel asymptotic
expansion
  `sqrt(A_{α,β}(t)) * φ_λ^{α,β}(t) = ∑_{m=0}^M a_m(t) * J~_{α+m}(λ t) / λ^(m + α + 1/2) + R_M(λ, t)`,
where `a_m` are holomorphic (on the maximal open horizontal strip `|Im z| < π/2` containing `ℝ`)
and `J~_ν(x) = sqrt(x) * J_ν(x)` for the Bessel function `J_ν` of the first kind, remains valid
when `α > -1` and `β ∈ ℤ` satisfies `α ± β > -1`.

The remainder `R_M(λ, t)` satisfies the uniform Stanton-Tomas / Brandolini-Gigante bound on
every compact interval `(0, T]` for `λ ≥ 1`:
  `‖R_M(λ, t)‖ ≤ C * t^(α + 2M + 5/2) / (1 + λ t)^(α + M + 3/2)`,
which gives `O(t^(α + 2M + 5/2))` for `λ t ≤ 1` and `O(t^(M + 1) * λ^(-(M + α + 3/2)))` for
`λ t ≥ 1`, matching the order of the `(M + 1)`-th term and improving on the `M`-th term by a
full factor of `λ^(-1)`.
-/

namespace OMA.S_mo_443831

open scoped Nat

/-- The Jacobi weight function `A_{α,β}(t) = (sinh t)^(2α + 1) * (cosh t)^(2β + 1)`. -/
noncomputable def weightA (α β t : ℝ) : ℝ :=
  Real.sinh t ^ (2 * α + 1) * Real.cosh t ^ (2 * β + 1)

/-- The Jacobi differential operator `L_{α,β} f(t) = f''(t) + (A'_{α,β}(t) / A_{α,β}(t)) f'(t)`. -/
noncomputable def jacobiOp (α β : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv f) t + (deriv (weightA α β) t / weightA α β t) * deriv f t

/-- Predicate expressing that `f` is a `C^2` solution on `[0, ∞)` of the Jacobi initial value
problem `L_{α,β} f = -(λ^2 + (α + β + 1)^2) f`, `f(0) = 1`, `f'(0^+) = 0`. -/
def IsJacobiFunction (α β lam : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 f (Set.Ici 0) ∧
  f 0 = 1 ∧
  HasDerivWithinAt f 0 (Set.Ici 0) 0 ∧
  ∀ t : ℝ, 0 < t → jacobiOp α β f t = -(lam ^ 2 + (α + β + 1) ^ 2) * f t

/-- The Bessel function of the first kind `J_ν(x)` for real order `ν > -1` and `x > 0`,
given by its standard power series
`(x / 2)^ν * ∑_{k=0}^∞ (-1)^k / (k! * Γ(ν + k + 1)) * (x / 2)^(2k)`. -/
noncomputable def besselJ (ν x : ℝ) : ℝ :=
  (x / 2) ^ ν *
    ∑' k : ℕ, (-1 : ℝ) ^ k / ((k ! : ℝ) * Real.Gamma (ν + (k : ℝ) + 1)) * (x / 2) ^ (2 * k)

/-- The scaled Bessel function `J~_ν(x) = sqrt(x) * J_ν(x)`. -/
noncomputable def scriptJ (ν x : ℝ) : ℝ :=
  Real.sqrt x * besselJ ν x

/-- The maximal open horizontal strip `{z ∈ ℂ | |Im z| < π/2}` containing the real axis. -/
def holStrip : Set ℂ :=
  {z : ℂ | |z.im| < Real.pi / 2}

theorem main :
    ∀ (α : ℝ) (β : ℤ), -1 < α → -1 < α + (β : ℝ) → -1 < α - (β : ℝ) →
    ∃ (a : ℕ → ℂ → ℂ),
      (∀ m : ℕ, DifferentiableOn ℂ (a m) holStrip) ∧
      (∀ (lam : ℝ), 0 < lam →
        ∃ (f : ℝ → ℝ),
          IsJacobiFunction α (β : ℝ) lam f ∧
          (∀ g : ℝ → ℝ, IsJacobiFunction α (β : ℝ) lam g → ∀ t : ℝ, 0 ≤ t → g t = f t)) ∧
      (∀ (M : ℕ) (T : ℝ), 0 < T →
        ∃ C : ℝ, 0 < C ∧
          ∀ (lam t : ℝ), 1 ≤ lam → 0 < t → t ≤ T →
            ∀ (f : ℝ → ℝ), IsJacobiFunction α (β : ℝ) lam f →
              ‖((Real.sqrt (weightA α (β : ℝ) t) * f t : ℝ) : ℂ) -
                ∑ m ∈ Finset.range (M + 1),
                  a m (t : ℂ) *
                    ((scriptJ (α + (m : ℝ)) (lam * t) /
                      lam ^ ((m : ℝ) + α + 1 / 2) : ℝ) : ℂ)‖ ≤
                C * (t ^ (α + 2 * (M : ℝ) + 5 / 2) /
                  (1 + lam * t) ^ (α + (M : ℝ) + 3 / 2))) := by
  sorry

end OMA.S_mo_443831
