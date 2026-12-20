import Mathlib

/-!
# Finite dimensionality of Galois cohomology

Source: https://mathoverflow.net/questions/469884
Credit: @chenyangsu

Question (MathOverflow 469884, kindasorta):
Let K_S denote the maximal extension of Q unramified outside a finite set of primes S, and let
G_S = Gal(K_S / Q). It is known that for any finitely generated G_S-module M over a finite field,
H^i(G_S, M) is finite dimensional. Is the same true when M is replaced by a finite dimensional
G_S-representation over Q_p?

As noted in the MathOverflow discussion (citing Bellaiche, An introduction to the conjecture of
Bloch and Kato, Prop. 2.1, and Rubin, Euler Systems, Appendix B), this implication holds for
every profinite group G: in any degree i, if H^i_cont(G, M) is finite-dimensional over F_p for
every finite-dimensional discrete continuous F_p-representation M of G, then H^i_cont(G, V) is
finite-dimensional over Q_p for every finite-dimensional continuous Q_p-representation V of G.

Conventions:
- Profinite group G: a compact, totally disconnected, Hausdorff topological group.
- Continuous cohomology: Mathlib's `continuousCohomology i A` for `A : TopRep k G`.
- Continuous finite-dimensional F_p-representation: `M : TopRep (ZMod p) G` with discrete
  topology on `M`, `Module.Finite (ZMod p) M`, and jointly continuous action `G × M → M`.
- Continuous finite-dimensional Q_p-representation: `V : TopRep ℚ_[p] G` with Hausdorff
  topological vector space topology on `V` (which is uniquely the p-adic module topology),
  `Module.Finite ℚ_[p] V`, and jointly continuous action `G × V → V`.
-/

universe u

namespace OMA.S_mo_469884

theorem main :
    ∀ (p : ℕ) [Fact p.Prime]
      (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] (i : ℕ),
      (∀ (M : TopRep.{u} (ZMod p) G) [DiscreteTopology M] [Module.Finite (ZMod p) M],
        Continuous (fun x : G × M ↦ M.ρ x.1 x.2) →
        Module.Finite (ZMod p) (continuousCohomology i M)) →
      ∀ (V : TopRep.{u} ℚ_[p] G) [T2Space V] [Module.Finite ℚ_[p] V],
        Continuous (fun x : G × V ↦ V.ρ x.1 x.2) →
        Module.Finite ℚ_[p] (continuousCohomology i V) := by
  sorry

end OMA.S_mo_469884
