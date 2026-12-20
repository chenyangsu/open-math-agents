import Mathlib

/-!
# Bounding h_3(D) by number of points on an elliptic curve

Source: https://mathoverflow.net/questions/468422
Credit: @chenyangsu

Following Section 4 and Theorem 4.2 of Helfgott and Venkatesh (Integral points on elliptic
curves and 3-torsion in class groups, J. Amer. Math. Soc. 19 (2006), 527-550), for an
imaginary quadratic field K of discriminant D < 0, let h_3(K) denote the cardinality of the
3-torsion subgroup of the ideal class group of K, and for any integer k let E_k denote the
Mordell elliptic curve y^2 = x^3 + k.

The question asks whether the upper bound on h_3(K) in terms of the number of integral points
on the curves E_{D * delta^2} with 1 <= delta << |D|^(1/4) can be made completely explicit,
with delta <= C * |D|^(1/4) for an absolute constant C > 0.

Note: The trivial ideal class (delta = 0) contributes 1 to h_3(K), while every nontrivial
3-torsion ideal class corresponds to an integral point on E_{D * delta^2} for some positive
integer delta <= C * |D|^(1/4). We count integral points via Set.encard (values in ENat) so
that the statement captures the exact cardinality without requiring a separate formalization
of the finiteness theorem of Siegel for integral points on Mordell curves.
-/

namespace OMA.S_mo_468422

/-- The Mordell elliptic curve y^2 = x^3 + k over the integers. -/
def mordellCurve (k : ℤ) : WeierstrassCurve ℤ :=
  ⟨0, 0, 0, 0, k⟩

/-- The set of affine integral points (x, y) on the Mordell curve y^2 = x^3 + k. -/
def integralPoints (k : ℤ) : Set (ℤ × ℤ) :=
  {p | (mordellCurve k).toAffine.Equation p.1 p.2}

/-- The size of the 3-torsion subgroup of the ideal class group of a number field K. -/
noncomputable def h3 (K : Type) [Field K] [NumberField K] : ℕ :=
  Nat.card {c : ClassGroup (NumberField.RingOfIntegers K) // c ^ 3 = 1}

/-- There exists an absolute constant C > 0 such that for every imaginary quadratic field K
(degree 2 over Q and negative discriminant D = discr K < 0), the size h_3(K) of the 3-torsion
subgroup of the ideal class group of K is bounded above by 1 plus the total number of affine
integral points on the Mordell elliptic curves E_{D * delta^2} : y^2 = x^3 + D * delta^2
over all integers 1 <= delta <= C * |D|^(1/4). -/
theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K = 2 → NumberField.discr K < 0 →
        (h3 K : ℕ∞) ≤ 1 + ∑ δ ∈ Finset.Icc 1 ⌊C * |(NumberField.discr K : ℝ)| ^ (1 / 4 : ℝ)⌋₊,
          (integralPoints (NumberField.discr K * (δ : ℤ) ^ 2)).encard := by
  sorry

end OMA.S_mo_468422
