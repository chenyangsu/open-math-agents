import Mathlib

/-!
# Can we make a hierarchy of complex numbers by repeatedly iterating the construction that produces periods?

Source: https://mathoverflow.net/questions/435350
Credit: @chenyangsu

Given a subset $S \subseteq \mathbb{C}$, let $S_F$ denote the smallest subfield of $\mathbb{C}$
containing $S$, and let $A(S)$ denote the algebraic closure of $S_F$ inside $\mathbb{C}$.

Given a subfield $F \subseteq \mathbb{C}$, a real number $p \in \mathbb{R}$ is a real $F$-period
if there exist $n \ge 1$ and multivariate polynomials $P, A, B \in \mathbb{R}[x_1, \dots, x_n]$
with coefficients in $F \cap \mathbb{R}$ and $B \neq 0$ such that the rational function
$Q(x) = A(x) / B(x)$ is absolutely (Lebesgue) integrable on
$D = \{x \in \mathbb{R}^n \mid P(x) \ge 0\}$ and
$$p = \int_{D} \frac{A(x)}{B(x)} \, dx_1 \cdots dx_n.$$
A complex number $z \in \mathbb{C}$ is an $F$-period (written $z \in P_F$) if both $\operatorname{Re}(z)$
and $\operatorname{Im}(z)$ are real $F$-periods.

Define a sequence of subfields $T_n \subseteq \mathbb{C}$ recursively by
$T_0 = \mathbb{Q}$ (the prime subfield $\bot$ of $\mathbb{C}$) and
$T_{n+1} = A(P_{T_n})$.
The question asks whether $T_n$ is strictly contained in $T_{n+1}$ for every $n \in \mathbb{N}$.
-/

namespace OMA.S_mo_435350

open MeasureTheory

/-- For a subset `S ⊆ ℂ`, `algClosureSubfield S` (denoted `A(S)`) is the algebraic closure in `ℂ`
of the smallest subfield `S_F = Subfield.closure S` of `ℂ` containing `S`. -/
noncomputable def algClosureSubfield (S : Set ℂ) : Subfield ℂ :=
  (algebraicClosure (Subfield.closure S) ℂ).toSubfield

/-- A real multivariate polynomial `P` has coefficients in `F ∩ ℝ`. -/
def coeffsIn (F : Subfield ℂ) {n : ℕ} (P : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ m : Fin n →₀ ℕ, Complex.ofReal (MvPolynomial.coeff m P) ∈ F

/-- A real number `p` is a real `F`-period if there exist `n ≥ 1` and multivariate polynomials
`P, A, B ∈ ℝ[x_1, ..., x_n]` with coefficients in `F ∩ ℝ` and `B ≠ 0` such that
`x ↦ A(x) / B(x)` is Lebesgue integrable on `{x ∈ ℝ^n | 0 ≤ P(x)}` with integral `p`. -/
def realPeriods (F : Subfield ℂ) : Set ℝ :=
  {p : ℝ | ∃ (n : ℕ), 0 < n ∧
    ∃ (P A B : MvPolynomial (Fin n) ℝ),
      coeffsIn F P ∧ coeffsIn F A ∧ coeffsIn F B ∧ B ≠ 0 ∧
      IntegrableOn
        (fun x : Fin n → ℝ => MvPolynomial.eval x A / MvPolynomial.eval x B)
        {x : Fin n → ℝ | 0 ≤ MvPolynomial.eval x P}
        volume ∧
      p = ∫ x in {x : Fin n → ℝ | 0 ≤ MvPolynomial.eval x P},
        MvPolynomial.eval x A / MvPolynomial.eval x B}

/-- A complex number is an `F`-period if both its real and imaginary parts are real `F`-periods. -/
def periods (F : Subfield ℂ) : Set ℂ :=
  {z : ℂ | z.re ∈ realPeriods F ∧ z.im ∈ realPeriods F}

/-- The iterated period hierarchy of subfields of `ℂ`:
`T 0 = ⊥` (the prime subfield `ℚ ⊆ ℂ`), and `T (n + 1) = A(P_{T n})`. -/
noncomputable def T : ℕ → Subfield ℂ
  | 0 => ⊥
  | n + 1 => algClosureSubfield (periods (T n))

/-- Every step of the iterated period hierarchy is a strict inclusion of subfields of `ℂ`. -/
theorem main : ∀ n : ℕ, T n < T (n + 1) := by
  sorry

end OMA.S_mo_435350
