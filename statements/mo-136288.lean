import Mathlib

/-!
# Can you tell if a subfactor is finite depth by the growth rate of the standard invariant?

Source: https://mathoverflow.net/questions/136288
Credit: @chenyangsu

For a finite-index inclusion `N ⊂ M` of `II_1` factors with Jones index `δ^2 = [M : N] ≥ 1`,
the tower of higher relative commutants `ℂ = N' ∩ N ⊂ N' ∩ M ⊂ N' ∩ M_1 ⊂ ...` is governed
by the principal Bratteli graph `Γ`: a locally finite, connected, bipartite, symmetric
multigraph rooted at `star`, with Perron-Frobenius quantum dimension vector `dim : V → ℝ`
satisfying `dim star = 1`, `1 ≤ dim v`, and `(A dim)(u) = δ * dim u`.

At level `k`, the simple factors of `N' ∩ M_{k-1}` correspond to vertices `v` reachable from
`star` in `k` steps, with matrix block size `walkCount Γ k Γ.star v`, so
`dim(N' ∩ M_{k-1}) = commutantDim Γ k = ∑' v, (walkCount Γ k Γ.star v) ^ 2`
(which equals `walkCount Γ (2 * k) Γ.star Γ.star`). The subfactor has finite depth when the
Bratteli width `{v | 0 < walkCount Γ k Γ.star v}.ncard` is uniformly bounded in `k`.

We formalize the complete answer to MathOverflow 136288 (including both the asymptotic and
finite-step interpretations discussed in the comments):
1. Universal index bound and monotone convergence: `commutantDim Γ (k + 1) ≤ Γ.δ ^ 2 * commutantDim Γ k`,
   `commutantDim Γ k ≤ (Γ.δ ^ 2) ^ k`, and the normalized ratio `commutantDim Γ k / (Γ.δ ^ 2) ^ k`
   is antitone and converges to a limit `L ∈ [0, 1]`.
2. Exact characterization of finite depth: `IsFiniteDepth Γ` holds if and only if the normalized
   ratio converges to a strictly positive limit `L > 0`, in which case
   `L = (∑' v : {v : Γ.V // Γ.parity v = false}, Γ.dim v.1 ^ 2)⁻¹`, while for infinite depth the
   normalized ratio converges to `0`. Moreover, attaining the one-step index bound at a finite `k`
   (`commutantDim Γ (k + 1) = Γ.δ ^ 2 * commutantDim Γ k`) does imply `IsFiniteDepth Γ`.
3. Negative answer for asymptotic attainment of the index bound: the Temperley-Lieb `A_∞`
   principal graph at index `4` has infinite depth yet `commutantDim Γ k = catalan k`, and both
   the exponential growth rate `commutantDim Γ k ^ (1 / k)` and the one-step dimension ratio
   `commutantDim Γ (k + 1) / commutantDim Γ k` converge to `4 = Γ.δ ^ 2`.
-/

namespace OMA.S_mo_136288

/-- Principal graph data of a finite-index inclusion of `II_1` factors of Jones index `δ ^ 2`:
a locally finite, connected, bipartite, symmetric multigraph rooted at `star`, equipped with
a Perron-Frobenius quantum dimension vector `dim` normalized by `dim star = 1` and `1 ≤ dim v`. -/
structure PrincipalGraph where
  V : Type
  star : V
  parity : V → Bool
  parity_star : parity star = false
  mult : V → V → ℕ
  mult_symm : ∀ u v, mult u v = mult v u
  mult_bipartite : ∀ u v, mult u v ≠ 0 → parity u ≠ parity v
  locally_finite : ∀ u, {v : V | mult u v ≠ 0}.Finite
  connected : ∀ v, Relation.ReflTransGen (fun x y => 0 < mult x y) star v
  δ : ℝ
  one_le_δ : 1 ≤ δ
  dim : V → ℝ
  dim_star : dim star = 1
  one_le_dim : ∀ v, 1 ≤ dim v
  pf_eq : ∀ u, ∑' v, (mult u v : ℝ) * dim v = δ * dim u

/-- Number of edge-multiplicity weighted walks of length `n` from `u` to `v` in `Γ`. -/
noncomputable def walkCount (Γ : PrincipalGraph) : ℕ → Γ.V → Γ.V → ℕ
  | 0, u, v => @ite ℕ (u = v) (Classical.propDecidable _) 1 0
  | n + 1, u, v => ∑' w, Γ.mult u w * walkCount Γ n w v

/-- Dimension of the `k`-th higher relative commutant `N' ∩ M_{k-1}` (with `M_{-1} = N`,
`M_0 = M`): the sum of squares of path counts of length `k` from `star` to each vertex `v`
at level `k` of the Bratteli diagram. -/
noncomputable def commutantDim (Γ : PrincipalGraph) (k : ℕ) : ℕ :=
  ∑' v, (walkCount Γ k Γ.star v) ^ 2

/-- Finite depth: the Bratteli diagram of the tower of higher relative commutants has
uniformly bounded width, i.e. the number of simple factors (vertices reachable from `star`
in `k` steps) is finite and uniformly bounded in `k`. -/
def IsFiniteDepth (Γ : PrincipalGraph) : Prop :=
  ∃ W : ℕ, ∀ k : ℕ,
    {v : Γ.V | 0 < walkCount Γ k Γ.star v}.Finite ∧
      {v : Γ.V | 0 < walkCount Γ k Γ.star v}.ncard ≤ W

/-- Characterization of finite depth of a subfactor principal graph by the normalized
asymptotic dimension ratio and finite-step index attainment, together with the `A_∞`
counterexample showing that asymptotic attainment of the index growth rate `δ ^ 2` does
not imply finite depth. -/
theorem main :
    (∀ Γ : PrincipalGraph,
      (∀ k : ℕ, (commutantDim Γ (k + 1) : ℝ) ≤ Γ.δ ^ 2 * (commutantDim Γ k : ℝ)) ∧
      (∀ k : ℕ, (commutantDim Γ k : ℝ) ≤ (Γ.δ ^ 2) ^ k) ∧
      Antitone (fun k : ℕ => (commutantDim Γ k : ℝ) / (Γ.δ ^ 2) ^ k) ∧
      (∃ L : ℝ, 0 ≤ L ∧ L ≤ 1 ∧
        Filter.Tendsto (fun k : ℕ => (commutantDim Γ k : ℝ) / (Γ.δ ^ 2) ^ k)
          Filter.atTop (nhds L))) ∧
    (∀ Γ : PrincipalGraph,
      (IsFiniteDepth Γ ↔
        ∃ L : ℝ, 0 < L ∧
          Filter.Tendsto (fun k : ℕ => (commutantDim Γ k : ℝ) / (Γ.δ ^ 2) ^ k)
            Filter.atTop (nhds L)) ∧
      (IsFiniteDepth Γ →
        0 < (∑' v : {v : Γ.V // Γ.parity v = false}, Γ.dim v.1 ^ 2)⁻¹ ∧
        Filter.Tendsto (fun k : ℕ => (commutantDim Γ k : ℝ) / (Γ.δ ^ 2) ^ k)
          Filter.atTop
          (nhds ((∑' v : {v : Γ.V // Γ.parity v = false}, Γ.dim v.1 ^ 2)⁻¹))) ∧
      (¬ IsFiniteDepth Γ →
        Filter.Tendsto (fun k : ℕ => (commutantDim Γ k : ℝ) / (Γ.δ ^ 2) ^ k)
          Filter.atTop (nhds 0)) ∧
      ((∃ k : ℕ, (commutantDim Γ (k + 1) : ℝ) = Γ.δ ^ 2 * (commutantDim Γ k : ℝ)) →
        IsFiniteDepth Γ)) ∧
    (∃ Γ : PrincipalGraph,
      Γ.δ ^ 2 = 4 ∧
      ¬ IsFiniteDepth Γ ∧
      (∀ k : ℕ, commutantDim Γ k = catalan k) ∧
      Filter.Tendsto (fun k : ℕ => ((commutantDim Γ k : ℝ)) ^ ((k : ℝ)⁻¹))
        Filter.atTop (nhds (Γ.δ ^ 2)) ∧
      Filter.Tendsto (fun k : ℕ => (commutantDim Γ (k + 1) : ℝ) / (commutantDim Γ k : ℝ))
        Filter.atTop (nhds (Γ.δ ^ 2))) := by
  sorry

end OMA.S_mo_136288
