import Mathlib

/-!
# Find a second integral for Arnold's example

Source: https://mathoverflow.net/questions/69826
Credit: @chenyangsu

Consider Arnold's 1964 Hamiltonian for Arnold diffusion,
  H(I_1, I_2, theta_1, theta_2, t) =
    I_1^2 / 2 + I_2^2 / 2 + eps * (1 - cos theta_2) * (1 + mu * (sin theta_1 + sin t)),
extended to an autonomous Hamiltonian system of three degrees of freedom on
(I_1, I_2, I_3, theta_1, theta_2, theta_3) in R^3 x T^3 (with theta_3 = t and conjugate
momentum I_3):
  H_aut(I, theta; eps, mu) =
    I_3 + I_1^2 / 2 + I_2^2 / 2
      + eps * (1 - cos theta_2) * (1 + mu * (sin theta_1 + sin theta_3)).

Following Poincare (Les Methodes Nouvelles de la Mecanique Celeste, Ch. V), Kozlov
(Integrability and non-integrability in Hamiltonian mechanics, Russian Math. Surveys 38:1,
1983), and Arnold-Kozlov-Neishtadt (Mathematical Aspects of Classical and Celestial
Mechanics, Ch. 5, Section 5.1), MathOverflow 69826 asks whether this 3-DOF autonomous
system admits a second functionally independent first integral besides H_aut, conjecturing
that the answer is no.

The theorem states that for every eps != 0 and every mu_0 > 0, no second functionally
independent real-analytic perturbative first integral exists: every real-analytic function
F(I, theta, mu) on R^3 x R^3 x (-mu_0, mu_0) that is 2*pi-periodic in the angle variables
(theta_1, theta_2, theta_3) and Poisson-commutes with H_aut(.; eps, mu) for all
mu in (-mu_0, mu_0) is functionally dependent on H_aut everywhere (d_x F is everywhere a
scalar multiple of d_x H_aut) and factors globally as F(x, mu) = Phi(H_aut(x; eps, mu), mu)
for a real-analytic function Phi on R x (-mu_0, mu_0).
-/

namespace OMA.S_mo_69826

/-- Extended 3-DOF action-angle phase space `R^3 x R^3`, with actions `(I_1, I_2, I_3)` in
the first factor and angles `(theta_1, theta_2, theta_3)` (with `theta_3 = t`) in the
second factor. -/
abbrev PhaseSpace : Type := (Fin 3 → ℝ) × (Fin 3 → ℝ)

/-- Autonomous 3-DOF extension of Arnold's 1964 diffusion Hamiltonian:
`H_aut(I, theta; eps, mu) = I_3 + I_1^2 / 2 + I_2^2 / 2 + eps * (1 - cos theta_2) *
(1 + mu * (sin theta_1 + sin theta_3))`. -/
noncomputable def arnoldHamiltonian (ε μ : ℝ) (x : PhaseSpace) : ℝ :=
  x.1 2 + (x.1 0) ^ 2 / 2 + (x.1 1) ^ 2 / 2 +
    ε * (1 - Real.cos (x.2 1)) * (1 + μ * (Real.sin (x.2 0) + Real.sin (x.2 2)))

/-- Partial derivative with respect to the `j`-th action variable `I_j`. -/
noncomputable def partialI (j : Fin 3) (F : PhaseSpace → ℝ) (x : PhaseSpace) : ℝ :=
  fderiv ℝ F x (Pi.single j 1, 0)

/-- Partial derivative with respect to the `j`-th angle variable `theta_j`. -/
noncomputable def partialTheta (j : Fin 3) (F : PhaseSpace → ℝ) (x : PhaseSpace) : ℝ :=
  fderiv ℝ F x (0, Pi.single j 1)

/-- Canonical Poisson bracket `{F, G} = sum_j (dF/dtheta_j * dG/dI_j - dF/dI_j * dG/dtheta_j)`
on the 3-DOF action-angle phase space. -/
noncomputable def poissonBracket (F G : PhaseSpace → ℝ) (x : PhaseSpace) : ℝ :=
  ∑ j : Fin 3, (partialTheta j F x * partialI j G x - partialI j F x * partialTheta j G x)

/-- Periodicity of period `2 * pi` in each of the three angle variables
`(theta_1, theta_2, theta_3)`, i.e., descent to `R^3 x (R / 2*pi*Z)^3`. -/
def IsAnglePeriodic (F : PhaseSpace → ℝ) : Prop :=
  ∀ (x : PhaseSpace) (j : Fin 3),
    F (x.1, x.2 + Pi.single j (2 * Real.pi)) = F x

/-- Non-existence of a second functionally independent real-analytic perturbative first
integral for Arnold's 1964 3-DOF autonomous Hamiltonian system. -/
theorem main :
    ∀ (ε μ₀ : ℝ), ε ≠ 0 → 0 < μ₀ →
      ∀ (F : PhaseSpace × ℝ → ℝ),
        AnalyticOnNhd ℝ F (Set.univ ×ˢ Set.Ioo (-μ₀) μ₀) →
        (∀ μ ∈ Set.Ioo (-μ₀) μ₀, IsAnglePeriodic (fun x => F (x, μ))) →
        (∀ μ ∈ Set.Ioo (-μ₀) μ₀, ∀ x : PhaseSpace,
          poissonBracket (fun y => F (y, μ)) (arnoldHamiltonian ε μ) x = 0) →
        (∀ μ ∈ Set.Ioo (-μ₀) μ₀, ∀ x : PhaseSpace,
          ∃ c : ℝ, fderiv ℝ (fun y => F (y, μ)) x = c • fderiv ℝ (arnoldHamiltonian ε μ) x) ∧
        (∃ Φ : ℝ × ℝ → ℝ,
          AnalyticOnNhd ℝ Φ (Set.univ ×ˢ Set.Ioo (-μ₀) μ₀) ∧
          ∀ μ ∈ Set.Ioo (-μ₀) μ₀, ∀ x : PhaseSpace,
            F (x, μ) = Φ (arnoldHamiltonian ε μ x, μ)) := by
  sorry

end OMA.S_mo_69826
