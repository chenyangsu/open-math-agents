import OMAReductions.R_Erdos159_erdos_159_R2_H1_R1
import Mathlib

/-!
# Large radius-two ball extraction in girth-five graphs without large independent sets

We prove `OMA.R_Erdos159_erdos_159_R2_H1_R1.H1`:
in a nonempty `m`-vertex graph `G` with no `C_4`, no `K_3`, and independence number `< n`,
setting `d = (m - 1) / (n - 1)` and iteratively deleting vertices of degree `< d` together with
their neighborhoods (at most `n - 1` times) leaves a nonempty subgraph `U` of minimum degree `≥ d`.
For any `center ∈ U`, girth at least five ensures the radius-two ball `B ⊆ U` around `center` has
size at least `1 + d + d(d - 1) = d^2 + 1 ≥ d^2`, so `d ≤ √|B|` and
`m ≤ (n - 1)(d + 1) ≤ 2 n (√|B| + 1)`.
-/

namespace OMA.Erdos159R2H1R1H1

open Finset SimpleGraph
open scoped Classical

private lemma indep_card_lt {n m : ℕ} {G : SimpleGraph (Fin m)}
    (hind : ¬ (completeGraph (Fin n)).IsContained Gᶜ)
    {I : Finset (Fin m)} (hI : G.IsIndepSet (I : Set (Fin m))) :
    I.card < n := by
  by_contra hge
  have hle : n ≤ I.card := by omega
  let e : Fin I.card ≃ ↥I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let f : Fin n → Fin m := fun i => (e ⟨i.val, lt_of_lt_of_le i.isLt hle⟩).val
  have hf : Function.Injective f := by
    intro i j hij
    have hsub : e ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ = e ⟨j.val, lt_of_lt_of_le j.isLt hle⟩ :=
      Subtype.ext hij
    have hfin : (⟨i.val, lt_of_lt_of_le i.isLt hle⟩ : Fin I.card) =
        ⟨j.val, lt_of_lt_of_le j.isLt hle⟩ := e.injective hsub
    exact Fin.ext (congrArg (Fin.val : Fin I.card → ℕ) hfin)
  apply hind
  refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
  intro i j hij
  have hne : i ≠ j := by simpa [SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj] using hij
  have hfne : f i ≠ f j := hf.ne hne
  have hiI : f i ∈ (I : Set (Fin m)) := (e ⟨i.val, lt_of_lt_of_le i.isLt hle⟩).property
  have hjI : f j ∈ (I : Set (Fin m)) := (e ⟨j.val, lt_of_lt_of_le j.isLt hle⟩).property
  rw [SimpleGraph.compl_adj]
  exact ⟨hfne, hI hiI hjI hfne⟩

private lemma indep_budget_step {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {r : ℕ} {S : Finset V} {x : V} (hx : x ∈ S)
    (hind : ∀ I ⊆ S, G.IsIndepSet (I : Set V) → I.card ≤ r + 1)
    (I : Finset V) (hIR : I ⊆ S \ insert x (S.filter (G.Adj x)))
    (hI : G.IsIndepSet (I : Set V)) : I.card ≤ r := by
  have hRsub : S \ insert x (S.filter (G.Adj x)) ⊆ S := Finset.sdiff_subset
  have hxN : x ∈ insert x (S.filter (G.Adj x)) := Finset.mem_insert_self _ _
  have hxI : x ∉ I := fun h => (Finset.mem_sdiff.mp (hIR h)).2 hxN
  have hi : G.IsIndepSet (↑(insert x I) : Set V) := by
    rw [Finset.coe_insert, isIndepSet_iff, Set.pairwise_insert_of_notMem hxI]
    refine ⟨hI, ?_⟩
    intro y hy
    have hyR := Finset.mem_sdiff.mp (hIR hy)
    have hxy : ¬ G.Adj x y := fun h =>
      hyR.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyR.1, h⟩))
    exact ⟨hxy, fun hyx => hxy hyx.symm⟩
  have hiBound := hind (insert x I) (Finset.insert_subset hx (hIR.trans hRsub)) hi
  rw [Finset.card_insert_of_notMem hxI] at hiBound
  omega

private lemma min_degree_core {V : Type*} [DecidableEq V] (G : SimpleGraph V) (d r : ℕ)
    (S : Finset V) (hind : ∀ I ⊆ S, G.IsIndepSet (I : Set V) → I.card ≤ r) :
    ∃ U ⊆ S, S.card ≤ U.card + r * d ∧ ∀ x ∈ U, d ≤ (U.filter (G.Adj x)).card := by
  induction r generalizing S with
  | zero =>
    have hempty : S = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      intro hs
      obtain ⟨x, hx⟩ := hs
      have hc := hind {x} (Finset.singleton_subset_iff.mpr hx) (by simp)
      simp at hc
    subst S
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ r ih =>
    by_cases hmin : ∀ x ∈ S, d ≤ (S.filter (G.Adj x)).card
    · exact ⟨S, le_rfl, Nat.le_add_right _ _, hmin⟩
    push Not at hmin
    obtain ⟨x, hx, hdeg⟩ := hmin
    let N := insert x (S.filter (G.Adj x))
    let R := S \ N
    have hR : ∀ I ⊆ R, G.IsIndepSet (I : Set V) → I.card ≤ r :=
      indep_budget_step G hx hind
    obtain ⟨U, hUR, hcard, hU⟩ := ih R hR
    have hN : N.card ≤ d := (Finset.card_insert_le _ _).trans (by omega)
    have hS : S.card ≤ R.card + N.card := Finset.card_le_card_sdiff_add_card
    refine ⟨U, hUR.trans Finset.sdiff_subset, ?_, hU⟩
    rw [Nat.succ_mul]
    omega

theorem main_solution : OMA.R_Erdos159_erdos_159_R2_H1_R1.H1 := by
  intro n m G hn hm hC4 hC3 hind
  let v₀ : Fin m := ⟨0, hm⟩
  have hn2 : 2 ≤ n := by
    have h1 : ({v₀} : Finset (Fin m)).card < n := indep_card_lt hind (by simp)
    rw [Finset.card_singleton] at h1
    omega
  let d : ℕ := (m - 1) / (n - 1)
  by_cases hd0 : d = 0
  · have hmlt : m - 1 < n - 1 := by
      have h := Nat.lt_mul_div_succ (m - 1) (show 0 < n - 1 by omega)
      change m - 1 < (n - 1) * (d + 1) at h
      rw [hd0] at h
      omega
    refine ⟨{v₀}, v₀, ⟨Finset.mem_singleton_self v₀, fun z hz => Or.inl (Finset.mem_singleton.mp hz)⟩, ?_⟩
    rw [Finset.card_singleton]
    have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    simp only [Nat.cast_one, Real.sqrt_one]
    linarith
  · have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hind_all : ∀ I ⊆ (Finset.univ : Finset (Fin m)), G.IsIndepSet (I : Set (Fin m)) → I.card ≤ n - 1 := by
      intro I _ hI
      have hlt := indep_card_lt hind hI
      omega
    obtain ⟨U, _, hUcard, hUdeg⟩ := min_degree_core G d (n - 1) Finset.univ hind_all
    rw [Finset.card_univ, Fintype.card_fin] at hUcard
    have hmul_le : (n - 1) * d ≤ m - 1 := Nat.mul_div_le (m - 1) (n - 1)
    have hUpos : 0 < U.card := by omega
    obtain ⟨center, hcenterU⟩ := Finset.card_pos.mp hUpos
    let N1 : Finset (Fin m) := U.filter (G.Adj center)
    let N2 : Finset (Fin m) := N1.biUnion (fun u => (U.filter (G.Adj u)).erase center)
    let B : Finset (Fin m) := insert center (N1 ∪ N2)
    have hcenter_not_N1 : center ∉ N1 := fun h => G.loopless.irrefl center (Finset.mem_filter.mp h).2
    have hcenter_not_N2 : center ∉ N2 := by
      intro h
      obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_erase.mp hu).1 rfl
    have hdisj12 : Disjoint N1 N2 := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨u, hu1, hzu⟩ := Finset.mem_biUnion.mp hz2
      have hcz : G.Adj center z := (Finset.mem_filter.mp hz1).2
      have hcu : G.Adj center u := (Finset.mem_filter.mp hu1).2
      have huz : G.Adj u z := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hzu)).2
      have htri : G.IsNClique 3 ({center, u, z} : Finset (Fin m)) := by
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact hcu
          · exact hcz
          · exact hcu.symm
          · exact (hab rfl).elim
          · exact huz
          · exact hcz.symm
          · exact huz.symm
          · exact (hab rfl).elim
        · rw [Finset.card_insert_of_notMem (by simp [hcu.ne, hcz.ne]), Finset.card_pair huz.ne]
      exact hC3 _ htri
    have hpw : (N1 : Set (Fin m)).PairwiseDisjoint (fun u => (U.filter (G.Adj u)).erase center) := by
      intro u₁ hu₁ u₂ hu₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hz_ne : z ≠ center := (Finset.mem_erase.mp hz1).1
      have hcu1 : G.Adj center u₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2
      have hcu2 : G.Adj center u₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).2
      have hu1z : G.Adj u₁ z := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz1)).2
      have hu2z : G.Adj u₂ z := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz2)).2
      exact hne (OMA.R_Erdos159_erdos_159_R2.common_neighbor_unique G hC4
        hz_ne.symm hcu1 hu1z.symm hcu2 hu2z.symm)
    have hN1_ge : d ≤ N1.card := hUdeg center hcenterU
    have hN2_ge : N1.card * (d - 1) ≤ N2.card := by
      calc
        N1.card * (d - 1) = ∑ _u ∈ N1, (d - 1) := by simp
        _ ≤ ∑ u ∈ N1, ((U.filter (G.Adj u)).erase center).card := by
            apply Finset.sum_le_sum
            intro u hu
            have huU : u ∈ U := (Finset.mem_filter.mp hu).1
            have hcu : G.Adj center u := (Finset.mem_filter.mp hu).2
            have hc_mem : center ∈ U.filter (G.Adj u) :=
              Finset.mem_filter.mpr ⟨hcenterU, hcu.symm⟩
            rw [Finset.card_erase_of_mem hc_mem]
            have hdu := hUdeg u huU
            omega
        _ = N2.card := (Finset.card_biUnion hpw).symm
    have hB_card : d * d ≤ B.card := by
      have hB_eq : B.card = 1 + N1.card + N2.card := by
        dsimp only [B]
        rw [Finset.card_insert_of_notMem (by simp [hcenter_not_N1, hcenter_not_N2]),
          Finset.card_union_of_disjoint hdisj12]
        omega
      have hprod : d * d ≤ N1.card + N1.card * (d - 1) := by
        have hrew : N1.card + N1.card * (d - 1) = N1.card * d := by
          have h1 : d = (d - 1) + 1 := by omega
          conv_rhs => rw [h1]
          ring
        rw [hrew]
        exact Nat.mul_le_mul_right d hN1_ge
      omega
    have hB_ball : center ∈ B ∧ ∀ z ∈ B, z = center ∨ G.Adj center z ∨
        ∃ u ∈ B, G.Adj center u ∧ G.Adj u z := by
      refine ⟨Finset.mem_insert_self center _, fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz12
      · exact Or.inl rfl
      · rcases Finset.mem_union.mp hz12 with hz1 | hz2
        · exact Or.inr (Or.inl (Finset.mem_filter.mp hz1).2)
        · obtain ⟨u, hu1, hzu⟩ := Finset.mem_biUnion.mp hz2
          exact Or.inr (Or.inr ⟨u,
            Finset.mem_insert_of_mem (Finset.mem_union_left N2 hu1),
            (Finset.mem_filter.mp hu1).2,
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hzu)).2⟩)
    refine ⟨B, center, hB_ball, ?_⟩
    have hm_le : m ≤ n * (d + 1) := by
      have hlt : m - 1 < (n - 1) * (d + 1) := Nat.lt_mul_div_succ (m - 1) (show 0 < n - 1 by omega)
      have h1 : (n - 1) * (d + 1) ≤ n * (d + 1) := Nat.mul_le_mul_right (d + 1) (by omega)
      omega
    have hmR : (m : ℝ) ≤ (n : ℝ) * ((d : ℝ) + 1) := by exact_mod_cast hm_le
    have hd_sq : (d : ℝ) ^ 2 ≤ (B.card : ℝ) := by
      rw [sq]
      exact_mod_cast hB_card
    have hd_le_sqrt : (d : ℝ) ≤ Real.sqrt (B.card : ℝ) := Real.le_sqrt_of_sq_le hd_sq
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hsq0 : (0 : ℝ) ≤ Real.sqrt (B.card : ℝ) := Real.sqrt_nonneg _
    nlinarith

end OMA.Erdos159R2H1R1H1

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R2_H1_R1.H1 := OMA.Erdos159R2H1R1H1.main_solution
