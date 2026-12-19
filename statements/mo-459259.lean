import Mathlib

/-!
# How to write the division values of sn(u; k) as rational functions of theta functions with zero argument?

Source: https://mathoverflow.net/questions/459259
Credit: @chenyangsu

Faithful formalization of the conjecture posed in MathOverflow 459259:
Define the thetanulls (theta functions with zero argument) by the infinite products
  theta00(w) = prod_{n >= 1} (1 - w^(2n)) (1 + w^(2n-1))^2,
  theta01(w) = prod_{n >= 1} (1 - w^(2n)) (1 - w^(2n-1))^2,
the complete and incomplete elliptic integrals of the first kind by
  K(k) = integral_0^(pi/2) dx / sqrt(1 - k^2 sin^2 x),
  F(phi; k) = integral_0^phi dx / sqrt(1 - k^2 sin^2 x),
the elliptic nome by
  q(k) = exp(-pi K(sqrt(1 - k^2)) / K(k)),
and the Jacobian elliptic function sn(u; k) on [0, K(k)] as sin(phi) where phi in [0, pi/2]
satisfies F(phi; k) = u.

The question asks whether for every rational division value a/b (specifically when the
denominator b is an odd prime and 0 < a < b), sn(a K(k) / b; k) can be written as a rational
function of finitely many thetanulls theta00(q^(m_j)), theta01(q^(m_j)) for positive integers
m_1, ..., m_r.
-/

namespace OMA.S_mo_459259

/-- Thetanull theta_{00}(w) = prod_{n >= 1} (1 - w^(2n)) (1 + w^(2n-1))^2. -/
noncomputable def theta00 (w : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - w ^ (2 * (n + 1))) * (1 + w ^ (2 * n + 1)) ^ 2

/-- Thetanull theta_{01}(w) = prod_{n >= 1} (1 - w^(2n)) (1 - w^(2n-1))^2. -/
noncomputable def theta01 (w : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - w ^ (2 * (n + 1))) * (1 - w ^ (2 * n + 1)) ^ 2

/-- Incomplete elliptic integral of the first kind F(phi; k). -/
noncomputable def ellipticF (φ k : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..φ, 1 / Real.sqrt (1 - k ^ 2 * Real.sin x ^ 2)

/-- Complete elliptic integral of the first kind K(k) = F(pi / 2; k). -/
noncomputable def ellipticK (k : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - k ^ 2 * Real.sin x ^ 2)

/-- The elliptic nome q(k) = exp(-pi * K(sqrt(1 - k^2)) / K(k)). -/
noncomputable def ellipticNome (k : ℝ) : ℝ :=
  Real.exp (-Real.pi * ellipticK (Real.sqrt (1 - k ^ 2)) / ellipticK k)

/-- The Jacobian elliptic function sn(u; k) on [0, K(k)], defined as sin(phi) where
phi in [0, pi / 2] is the unique amplitude with F(phi; k) = u. -/
noncomputable def jacobiSn (u k : ℝ) : ℝ :=
  Real.sin (Classical.epsilon fun φ : ℝ => 0 ≤ φ ∧ φ ≤ Real.pi / 2 ∧ ellipticF φ k = u)

/-- Conjecture from MathOverflow 459259: for every odd prime b and integer a with 0 < a < b,
sn(a K(k) / b; k) is a complex rational function of finitely many thetanulls
theta00(q(k)^(m_j)) and theta01(q(k)^(m_j)) (with positive integer exponents m_j)
valid for all elliptic moduli k in (0, 1). -/
theorem main :
    ∀ (b a : ℕ), Nat.Prime b → Odd b → 0 < a → a < b →
      ∃ (r : ℕ) (m : Fin r → ℕ) (P Q : MvPolynomial (Fin r ⊕ Fin r) ℂ),
        (∀ j : Fin r, 0 < m j) ∧
        ∀ (k : ℝ), 0 < k → k < 1 →
          let q : ℂ := (ellipticNome k : ℂ)
          let vals : Fin r ⊕ Fin r → ℂ :=
            Sum.elim (fun j => theta00 (q ^ m j)) (fun j => theta01 (q ^ m j))
          MvPolynomial.eval vals Q ≠ 0 ∧
          (jacobiSn ((a : ℝ) * ellipticK k / (b : ℝ)) k : ℂ) =
            MvPolynomial.eval vals P / MvPolynomial.eval vals Q := by
  sorry

end OMA.S_mo_459259
