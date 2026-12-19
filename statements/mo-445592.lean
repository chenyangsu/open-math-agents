import Mathlib

/-!
# Naive definition of a measure on a fractal

Source: https://mathoverflow.net/questions/445592
Credit: @chenyangsu

Given a compact fractal K ⊆ ℝ² of Hausdorff dimension 1 < d < 2, MathOverflow 445592 asks
whether there is any relation between the weak-star accumulation points of the normalized
Lebesgue measures μ_ε(dx) = (1_{K_ε}(x) / |K_ε|) dx on the closed ε-neighborhood
K_ε = {z ∈ ℝ² : dist(z, K) ≤ ε} as ε → 0⁺ and the d-dimensional Hausdorff measure ℋ^d on K.

The answer is negative: for every d ∈ (1, 2), there exists a compact set K ⊆ ℝ² with
Hausdorff dimension d and 0 < ℋ^d(K) < ∞ whose normalized ε-neighborhood measures μ_ε
converge weakly (for all continuous functions f : ℝ² → ℝ) as ε → 0⁺ to a unique probability
measure μ supported on K that is mutually singular with respect to ℋ^d restricted to K.
-/

open Filter MeasureTheory Topology

open scoped MeasureTheory ENNReal Topology

namespace OMA.S_mo_445592

/-- The closed ε-neighborhood K_ε = {z ∈ ℝ² : dist(z, K) ≤ ε} of a set K ⊆ ℝ². -/
def closedNeighborhood (K : Set (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | Metric.infDist z K ≤ ε}

/-- The normalized Lebesgue measure μ_ε(dx) = (1_{K_ε}(x) / |K_ε|) dx on the closed
ε-neighborhood of K in ℝ². -/
noncomputable def normalizedNeighborhoodMeasure
    (K : Set (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume (closedNeighborhood K ε))⁻¹ • volume.restrict (closedNeighborhood K ε)

theorem main :
    ∀ d : ℝ, 1 < d → d < 2 →
      ∃ (K : Set (EuclideanSpace ℝ (Fin 2))) (μ : Measure (EuclideanSpace ℝ (Fin 2))),
        IsCompact K ∧
        dimH K = ENNReal.ofReal d ∧
        0 < μH[d] K ∧
        μH[d] K < ⊤ ∧
        IsProbabilityMeasure μ ∧
        μ Kᶜ = 0 ∧
        (∀ ε : ℝ, 0 < ε →
          0 < volume (closedNeighborhood K ε) ∧ volume (closedNeighborhood K ε) < ⊤) ∧
        (∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, Continuous f →
          Tendsto (fun ε => ∫ x, f x ∂normalizedNeighborhoodMeasure K ε)
            (𝓝[>] 0) (𝓝 (∫ x, f x ∂μ))) ∧
        μ ⟂ₘ (μH[d]).restrict K := by
  sorry

end OMA.S_mo_445592
