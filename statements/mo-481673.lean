import Mathlib

/-!
# Two new formulas to solve the Bring quintic using only Jacobi theta_3(q) and theta_4(q)?

Source: https://mathoverflow.net/questions/481673
Credit: @chenyangsu

Faithful formalization of the two Bring quintic solution formulas via Jacobi theta functions
theta_3(q) and theta_4(q) from MathOverflow 481673 (posed by Tito Piezas III, based on formulas
of Emil Jann Fiedler), together with the structural relation via tau |-> tau + 1 explaining why
the theta_3 formula uses an octic for the elliptic modulus k while the theta_4 formula uses a
quartic.

Conventions:
- For tau in the upper half-plane, q = exp(pi * i * tau), q^(1/5) = exp(pi * i * tau / 5),
  zeta = exp(2 * pi * i / 5).
- theta_3(z) = sum_{m in Z} z^(m^2), theta_4(z) = sum_{m in Z} (-1)^m z^(m^2),
  theta_2(tau) = sum_{m in Z} exp(pi * i * (m + 1/2)^2 * tau).
- Elliptic modulus k(tau) = theta_2(tau)^2 / theta_3(q)^2.
- Formula I (theta_3): for x^5 + 5 x + c = 0 with octic
  256 k^8 - 512 k^6 + (384 + c^4) k^4 - (128 + c^4) k^2 + 16 = 0,
  x_n = -c * (5 u_n^3 - 5 u_n^2 + u_n) / (10 u_n^2 - 6 u_n + 1).
- Formula II (theta_4): for x^5 - 5 x + c = 0 with quartic
  k^4 + (c / 2)^2 k^3 + 2 k^2 - (c / 2)^2 k + 1 = 0,
  x_n = c * (5 v_n^3 - 5 v_n^2 + v_n) / (10 v_n^2 - 6 v_n + 1).
-/

namespace OMA.S_mo_481673

open Complex UpperHalfPlane

/-- Jacobi theta_3 as a power series in the nome z: sum_{m in Z} z^(m^2). -/
noncomputable def theta3 (z : ℂ) : ℂ :=
  ∑' m : ℤ, z ^ (m.natAbs ^ 2)

/-- Jacobi theta_4 as a power series in the nome z: sum_{m in Z} (-1)^m z^(m^2). -/
noncomputable def theta4 (z : ℂ) : ℂ :=
  ∑' m : ℤ, (-1 : ℂ) ^ m * z ^ (m.natAbs ^ 2)

/-- Jacobi theta_2 as a function on the upper half-plane: sum_{m in Z} exp(pi i (m+1/2)^2 tau). -/
noncomputable def theta2 (τ : UpperHalfPlane) : ℂ :=
  ∑' m : ℤ, Complex.exp (Real.pi * Complex.I * ((m : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))

/-- The nome q = exp(pi * i * tau). -/
noncomputable def nome (τ : UpperHalfPlane) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (τ : ℂ))

/-- The fifth root of the nome q^(1/5) = exp(pi * i * tau / 5). -/
noncomputable def nomeFifth (τ : UpperHalfPlane) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 5)

/-- The primitive fifth root of unity zeta = exp(2 * pi * i / 5). -/
noncomputable def zeta5 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 5)

/-- The elliptic modulus k(tau) = theta_2(tau)^2 / theta_3(q)^2. -/
noncomputable def ellipticModulus (τ : UpperHalfPlane) : ℂ :=
  theta2 τ ^ 2 / theta3 (nome τ) ^ 2

/-- Denominator of the theta_3 parameter u_n. -/
noncomputable def uDen (τ : UpperHalfPlane) (n : Fin 5) : ℂ :=
  theta3 (zeta5 ^ (n : ℕ) * nomeFifth τ) ^ 2 - 4 * theta3 (nome τ) ^ 2 +
    5 * theta3 (nome τ ^ 5) ^ 2

/-- The theta_3 parameter u_n in Formula I. -/
noncomputable def uParam (τ : UpperHalfPlane) (n : Fin 5) : ℂ :=
  (theta3 (zeta5 ^ (n : ℕ) * nomeFifth τ) * theta3 (nome τ ^ 5) - theta3 (nome τ) ^ 2) /
    uDen τ n

/-- Denominator of the theta_4 parameter v_n. -/
noncomputable def vDen (τ : UpperHalfPlane) (n : Fin 5) : ℂ :=
  theta4 (zeta5 ^ (n : ℕ) * nomeFifth τ) ^ 2 - 4 * theta4 (nome τ) ^ 2 +
    5 * theta4 (nome τ ^ 5) ^ 2

/-- The theta_4 parameter v_n in Formula II. -/
noncomputable def vParam (τ : UpperHalfPlane) (n : Fin 5) : ℂ :=
  (theta4 (zeta5 ^ (n : ℕ) * nomeFifth τ) * theta4 (nome τ ^ 5) - theta4 (nome τ) ^ 2) /
    vDen τ n

/-- The common rational function r(u) = (5 u^3 - 5 u^2 + u) / (10 u^2 - 6 u + 1). -/
noncomputable def bringRat (u : ℂ) : ℂ :=
  (5 * u ^ 3 - 5 * u ^ 2 + u) / (10 * u ^ 2 - 6 * u + 1)

/-- The n-th root in Formula I (using theta_3). -/
noncomputable def rootTheta3 (τ : UpperHalfPlane) (c : ℂ) (n : Fin 5) : ℂ :=
  -c * bringRat (uParam τ n)

/-- The n-th root in Formula II (using theta_4). -/
noncomputable def rootTheta4 (τ : UpperHalfPlane) (c : ℂ) (n : Fin 5) : ℂ :=
  c * bringRat (vParam τ n)

/-- The octic equation for k in Formula I. -/
def octic (c k : ℂ) : ℂ :=
  256 * k ^ 8 - 512 * k ^ 6 + (384 + c ^ 4) * k ^ 4 - (128 + c ^ 4) * k ^ 2 + 16

/-- The quartic equation for k in Formula II. -/
noncomputable def quartic (c k : ℂ) : ℂ :=
  k ^ 4 + (c / 2) ^ 2 * k ^ 3 + 2 * k ^ 2 - (c / 2) ^ 2 * k + 1

/-- Both Bring quintic formulas from MathOverflow 481673 (general upper half-plane, unconditional
on the positive imaginary axis, and their exact structural relation under tau |-> tau + 1). -/
theorem main :
    (∀ (τ : UpperHalfPlane) (c : ℂ),
      octic c (ellipticModulus τ) = 0 →
      (∀ n : Fin 5, uDen τ n ≠ 0 ∧ 10 * uParam τ n ^ 2 - 6 * uParam τ n + 1 ≠ 0) →
      ∀ X : ℂ, ∏ n : Fin 5, (X - rootTheta3 τ c n) = X ^ 5 + 5 * X + c) ∧
    (∀ (τ : UpperHalfPlane) (c : ℂ),
      quartic c (ellipticModulus τ) = 0 →
      (∀ n : Fin 5, vDen τ n ≠ 0 ∧ 10 * vParam τ n ^ 2 - 6 * vParam τ n + 1 ≠ 0) →
      ∀ X : ℂ, ∏ n : Fin 5, (X - rootTheta4 τ c n) = X ^ 5 - 5 * X + c) ∧
    (∀ (y : ℝ) (hy : 0 < y) (c : ℂ),
      let τ : UpperHalfPlane := ⟨Complex.I * y, by simpa using hy⟩
      (octic c (ellipticModulus τ) = 0 → c ≠ 0 →
        ∀ X : ℂ, ∏ n : Fin 5, (X - rootTheta3 τ c n) = X ^ 5 + 5 * X + c) ∧
      (quartic c (ellipticModulus τ) = 0 →
        ∀ X : ℂ, ∏ n : Fin 5, (X - rootTheta4 τ c n) = X ^ 5 - 5 * X + c)) ∧
    (∀ (τ : UpperHalfPlane),
      let τ' : UpperHalfPlane := (1 : ℝ) +ᵥ τ
      (∀ n : Fin 5, vParam τ n = uParam τ' (n + 2)) ∧
      ellipticModulus τ' ^ 2 * (ellipticModulus τ ^ 2 - 1) = ellipticModulus τ ^ 2 ∧
      ∀ c α : ℂ, α ^ 4 = -1 →
        (ellipticModulus τ ^ 2 - 1) ^ 4 * octic (α * c) (ellipticModulus τ') =
          16 * quartic c (ellipticModulus τ) * quartic (Complex.I * c) (ellipticModulus τ)) := by
  sorry

end OMA.S_mo_481673
