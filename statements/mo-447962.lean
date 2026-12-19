import Mathlib

/-!
# Measure of subsets in S^d defined by multiplicities of real roots

For an element x = (x_0, ..., x_d) of the real unit sphere S^d in R^{d+1}, let mu(x)
be the number of real roots (counted with multiplicity) of the polynomial
sum_{i=0}^d x_i t^i in R[t].

This formalization states the exact integral formula (Zaporozhets 2004;
Goetze-Koleda-Zaporozhets, Adv. Math., Theorem 5.6 / Corollary 5.4) for the uniform
probability measure on S^d of the preimage mu^{-1}(n) for all d, n in N, together
with the exact characterization of when this measure is strictly positive
(if and only if n <= d and n has the same parity as d).

Source: https://mathoverflow.net/questions/447962
-/

namespace OMA.S_mo_447962

open MeasureTheory

/-- The uniform probability measure on the unit sphere S^d in R^{d+1}, obtained by
normalizing the canonical spherical surface measure `Measure.toSphere` of Lebesgue volume. -/
noncomputable def uniformSphereMeasure (d : ℕ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere

/-- The real polynomial sum_{i=0}^d x_i t^i associated to x in S^d. -/
noncomputable def polyOfSphere {d : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) : Polynomial ℝ :=
  ∑ i : Fin (d + 1), Polynomial.C (x.1 i) * Polynomial.X ^ (i : ℕ)

/-- The number mu(x) of real roots (counted with multiplicity) of sum_{i=0}^d x_i t^i. -/
noncomputable def realRootCount (d : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) : ℕ :=
  (polyOfSphere x).roots.card

/-- Tuple of all n + 2l complex roots (r_1, ..., r_n, z_1, conj z_1, ..., z_l, conj z_l). -/
def rootTuple {n l : ℕ} (r : Fin n → ℝ) (z : Fin l → ℂ) : Fin (n + 2 * l) → ℂ :=
  fun i =>
    if h : (i : ℕ) < n then
      ((r ⟨i, h⟩ : ℝ) : ℂ)
    else
      let j : ℕ := (i : ℕ) - n
      if j % 2 = 0 then
        z ⟨j / 2, by omega⟩
      else
        starRingEnd ℂ (z ⟨j / 2, by omega⟩)

/-- The monic real polynomial with real roots r_1, ..., r_n and complex conjugate root pairs
z_1, conj z_1, ..., z_l, conj z_l. -/
noncomputable def monicPolyFromRoots {n l : ℕ} (r : Fin n → ℝ) (z : Fin l → ℂ) :
    Polynomial ℝ :=
  (∏ a : Fin n, (Polynomial.X - Polynomial.C (r a))) *
    ∏ b : Fin l, (Polynomial.X ^ 2 - Polynomial.C (2 * (z b).re) * Polynomial.X +
      Polynomial.C (Complex.normSq (z b)))

/-- The absolute value of the Vandermonde determinant prod_{i < j} |w_j - w_i|. -/
noncomputable def vandermondeAbs {m : ℕ} (w : Fin m → ℂ) : ℝ :=
  ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖w j - w i‖

/-- The integrand |Delta(r, z, conj z)| / ||c(r, z)||_2^{d+1} in the root-space integral
for d = n + 2l. -/
noncomputable def rootDensity {n l : ℕ} (p : (Fin n → ℝ) × (Fin l → ℂ)) : ℝ :=
  vandermondeAbs (rootTuple p.1 p.2) /
    (Real.sqrt (∑ i : Fin (n + 2 * l + 1),
      ((monicPolyFromRoots p.1 p.2).coeff (i : ℕ)) ^ 2)) ^ (n + 2 * l + 1)

theorem main :
    (∀ n l : ℕ,
      uniformSphereMeasure (n + 2 * l) {x | realRootCount (n + 2 * l) x = n} =
        ENNReal.ofReal
          ((2 : ℝ) ^ l * Real.Gamma (((n + 2 * l + 1 : ℕ) : ℝ) / 2) /
            ((Nat.factorial n : ℝ) * (Nat.factorial l : ℝ) *
              Real.pi ^ (((n + 2 * l + 1 : ℕ) : ℝ) / 2)) *
          ∫ p in (Set.univ : Set (Fin n → ℝ)) ×ˢ {z : Fin l → ℂ | ∀ j, 0 < (z j).im},
            rootDensity p)) ∧
    (∀ d n : ℕ, ¬ (n ≤ d ∧ n % 2 = d % 2) →
      uniformSphereMeasure d {x | realRootCount d x = n} = 0) ∧
    (∀ d n : ℕ,
      0 < uniformSphereMeasure d {x | realRootCount d x = n} ↔ n ≤ d ∧ n % 2 = d % 2) := by
  sorry

end OMA.S_mo_447962
