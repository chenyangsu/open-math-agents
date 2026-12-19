import Mathlib

/-!
# Can this nonlinear vector equation be solved analytically?

Source: https://mathoverflow.net/questions/264738
Credit: @chenyangsu

Consider the nonlinear vector equation for x ∈ (ℝ \ {0})ⁿ:

  A x + b + C x^{\circ -1} = 0

where A, C ∈ ℝⁿˣⁿ with C = diag(c) diagonal, b ∈ ℝⁿ, and (x^{\circ -1})ᵢ = xᵢ⁻¹ is the
entrywise reciprocal. MathOverflow 264738 asks whether this equation can be solved analytically
(in closed form / by radicals), noting that one may assume A and C have non-negative entries
and are invertible.

The answer is a sharp dichotomy in the dimension n:
1. For n = 1, the equation reduces to a single quadratic equation, solved explicitly by the
   quadratic formula (and every real solution of a rational system lies in solvableByRad ℚ ℝ).
2. For n = 2, every finite-solution rational system with invertible A and nonzero diagonal C
   eliminates to a nonzero polynomial of degree at most 4, so every coordinate of every real
   solution is solvable by complex radicals over ℚ (lies in solvableByRad ℚ ℂ; complex radicals
   are needed because degree-3 casus irreducibilis occurs at n = 2).
3. For every n ≥ 3, there is NO general solution by radicals: there exist a rational matrix A
   with non-negative entries and det A ≠ 0, a rational vector b, and a strictly positive rational
   vector c (so C = diag(c) is non-negative and invertible) such that a real solution exists, yet
   for every real solution x, its first coordinate x₀ is not solvable by radicals over ℚ
   (neither in ℝ nor in ℂ), by the Abel-Ruffini theorem.
-/

namespace OMA.S_mo_264738

/-- A vector `x : Fin n → ℝ` solves the nonlinear vector equation
`A x + b + diag(c) x^{\circ -1} = 0` if every coordinate `x i` is nonzero and
`A *ᵥ x + b + Matrix.diagonal c *ᵥ (fun i => (x i)⁻¹) = 0`. -/
def IsNonlinearVecSol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b c x : Fin n → ℝ) : Prop :=
  (∀ i, x i ≠ 0) ∧ A.mulVec x + b + (Matrix.diagonal c).mulVec (fun i => (x i)⁻¹) = 0

theorem main :
    (∀ (A : Matrix (Fin 1) (Fin 1) ℝ) (b c x : Fin 1 → ℝ),
      A 0 0 ≠ 0 → c 0 ≠ 0 →
      (IsNonlinearVecSol A b c x ↔
        0 ≤ (b 0) ^ 2 - 4 * A 0 0 * c 0 ∧
          (x 0 = (-b 0 + Real.sqrt ((b 0) ^ 2 - 4 * A 0 0 * c 0)) / (2 * A 0 0) ∨
           x 0 = (-b 0 - Real.sqrt ((b 0) ^ 2 - 4 * A 0 0 * c 0)) / (2 * A 0 0)))) ∧
    (∀ (A : Matrix (Fin 1) (Fin 1) ℚ) (b c : Fin 1 → ℚ) (x : Fin 1 → ℝ),
      A.det ≠ 0 →
      IsNonlinearVecSol (A.map (Rat.cast : ℚ → ℝ)) (fun i => (b i : ℝ)) (fun i => (c i : ℝ)) x →
      x 0 ∈ solvableByRad ℚ ℝ) ∧
    (∀ (A : Matrix (Fin 2) (Fin 2) ℚ) (b c : Fin 2 → ℚ),
      A.det ≠ 0 →
      (∀ i, c i ≠ 0) →
      {x : Fin 2 → ℝ |
        IsNonlinearVecSol (A.map (Rat.cast : ℚ → ℝ))
          (fun i => (b i : ℝ)) (fun i => (c i : ℝ)) x}.Finite →
      ∀ x : Fin 2 → ℝ,
        IsNonlinearVecSol (A.map (Rat.cast : ℚ → ℝ))
          (fun i => (b i : ℝ)) (fun i => (c i : ℝ)) x →
        ∀ i, (x i : ℂ) ∈ solvableByRad ℚ ℂ) ∧
    (∀ n : ℕ, (hn : 3 ≤ n) →
      ∃ (A : Matrix (Fin n) (Fin n) ℚ) (b c : Fin n → ℚ),
        (∀ i j, 0 ≤ A i j) ∧
        A.det ≠ 0 ∧
        (∀ i, 0 < c i) ∧
        (∃ x : Fin n → ℝ,
          IsNonlinearVecSol (A.map (Rat.cast : ℚ → ℝ))
            (fun i => (b i : ℝ)) (fun i => (c i : ℝ)) x) ∧
        (∀ x : Fin n → ℝ,
          IsNonlinearVecSol (A.map (Rat.cast : ℚ → ℝ))
            (fun i => (b i : ℝ)) (fun i => (c i : ℝ)) x →
          x ⟨0, by omega⟩ ∉ solvableByRad ℚ ℝ ∧
            (x ⟨0, by omega⟩ : ℂ) ∉ solvableByRad ℚ ℂ)) := by
  sorry

end OMA.S_mo_264738
