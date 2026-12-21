import OMAReductions.R_arxiv_2303_16512_R1

open scoped BigOperators Real Topology
open Filter MeasureTheory

namespace OMA.P_arxiv_2303_16512_R1_H1

/-!
## Module 1: Self-conjugate Young diagrams, Maya coordinates, and exact hook-count recurrences
-/

/-- Finite sets of odd positive integers summing to `n`. -/
def oddFinsets (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (n + 1)).powerset.filter (fun S => (∀ u ∈ S, Odd u) ∧ (∑ u ∈ S, u) = n)

lemma mem_oddFinsets {n : ℕ} {S : Finset ℕ} :
    S ∈ oddFinsets n ↔ (∀ u ∈ S, Odd u) ∧ (∑ u ∈ S, u) = n := by
  simp only [oddFinsets, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  intro h u hu
  rw [Finset.mem_range]
  have hle : u ≤ ∑ x ∈ S, x := Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hu
  omega

/-- Number of self-conjugate partitions of `n`, counted via distinct odd parts. -/
def scOdd (n : ℕ) : ℕ := (oddFinsets n).card

/-- Number of odd-part sets of `n` containing `r`. -/
def countIn (n r : ℕ) : ℕ := ((oddFinsets n).filter (fun S => r ∈ S)).card

/-- Number of odd-part sets of `n` omitting all `2 * k + 1` for `k ∈ E`. -/
def scExcl (E : Finset ℕ) (n : ℕ) : ℕ :=
  ((oddFinsets n).filter (fun S => ∀ k ∈ E, 2 * k + 1 ∉ S)).card

lemma scExcl_empty (n : ℕ) : scExcl ∅ n = scOdd n := by
  simp [scExcl, scOdd]

lemma countIn_add_odd_eq_scExcl (k₀ n : ℕ) :
    countIn (n + (2 * k₀ + 1)) (2 * k₀ + 1) = scExcl {k₀} n := by
  unfold countIn scExcl
  refine Finset.card_bij (fun S _ => S.erase (2 * k₀ + 1)) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, mem_oddFinsets, Finset.mem_singleton, forall_eq] at hS ⊢
    rcases hS with ⟨⟨hodd, hsum⟩, hmem⟩
    refine ⟨⟨fun u hu => hodd u (Finset.mem_of_mem_erase hu), ?_⟩, Finset.notMem_erase _ _⟩
    have hadd := Finset.add_sum_erase S (fun x => x) hmem
    omega
  · intro S₁ hS₁ S₂ hS₂ heq
    simp only [Finset.mem_filter] at hS₁ hS₂
    have h1 := Finset.insert_erase hS₁.2
    have h2 := Finset.insert_erase hS₂.2
    rw [← h1, ← h2, heq]
  · intro T hT
    simp only [Finset.mem_filter, mem_oddFinsets, Finset.mem_singleton, forall_eq] at hT
    rcases hT with ⟨⟨hodd, hsum⟩, hnot⟩
    refine ⟨insert (2 * k₀ + 1) T, ?_, Finset.erase_insert hnot⟩
    simp only [Finset.mem_filter, mem_oddFinsets, Finset.mem_insert, true_or, and_true]
    refine ⟨?_, ?_⟩
    · intro u hu
      rcases hu with rfl | huT
      · exact ⟨k₀, rfl⟩
      · exact hodd u huT
    · rw [Finset.sum_insert hnot]
      omega

/-- Principal diagonal hook lengths of a Young diagram. -/
def ydToOdd (μ : YoungDiagram) : Finset ℕ :=
  ((Finset.range (μ.colLen 0)).filter (fun i => i < μ.rowLen i)).image
    (fun i => 2 * (μ.rowLen i - i) - 1)

lemma ydToOdd_odd (μ : YoungDiagram) : ∀ u ∈ ydToOdd μ, Odd u := by
  intro u hu
  simp only [ydToOdd, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hu
  rcases hu with ⟨i, ⟨_, hi⟩, rfl⟩
  refine ⟨μ.rowLen i - i - 1, ?_⟩
  omega

lemma ydToOdd_sum_eq_card {μ : YoungDiagram} (hμ : μ.transpose = μ) :
    (∑ u ∈ ydToOdd μ, u) = μ.card := by
  have hcol : ∀ j, μ.colLen j = μ.rowLen j := fun j => by
    rw [← YoungDiagram.rowLen_transpose, hμ]
  set D := (Finset.range (μ.colLen 0)).filter (fun i => i < μ.rowLen i)
  have hinj : Set.InjOn (fun i => 2 * (μ.rowLen i - i) - 1) (D : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_coe, D, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
    dsimp only at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hanti : μ.rowLen i₂ ≤ μ.rowLen i₁ := μ.rowLen_anti i₁ i₂ (le_of_lt hlt)
      omega
    · have hanti : μ.rowLen i₁ ≤ μ.rowLen i₂ := μ.rowLen_anti i₂ i₁ (le_of_lt hgt)
      omega
  have hsum1 : (∑ u ∈ ydToOdd μ, u) = ∑ i ∈ D, (2 * (μ.rowLen i - i) - 1) := by
    unfold ydToOdd
    rw [Finset.sum_image (fun i₁ hi₁ i₂ hi₂ h => hinj hi₁ hi₂ h)]
  rw [hsum1]
  have hfib : μ.card = ∑ i ∈ D, (μ.cells.filter (fun c => min c.1 c.2 = i)).card := by
    unfold YoungDiagram.card
    rw [← Finset.card_biUnion]
    · congr 1
      ext c
      simp only [Finset.mem_biUnion, Finset.mem_filter, YoungDiagram.mem_cells]
      constructor
      · intro hc
        refine ⟨min c.1 c.2, ?_, hc, rfl⟩
        have hdiag : (min c.1 c.2, min c.1 c.2) ∈ μ :=
          μ.up_left_mem (min_le_left _ _) (min_le_right _ _) hc
        have hcol0 : (min c.1 c.2, 0) ∈ μ :=
          μ.up_left_mem le_rfl (Nat.zero_le _) hdiag
        simp only [D, Finset.mem_filter, Finset.mem_range]
        exact ⟨YoungDiagram.mem_iff_lt_colLen.mp hcol0, YoungDiagram.mem_iff_lt_rowLen.mp hdiag⟩
      · rintro ⟨_, _, hc, _⟩
        exact hc
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      simp only [Finset.mem_filter] at hc1 hc2
      exact hij (hc1.2.symm.trans hc2.2)
  rw [hfib]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [D, Finset.mem_filter, Finset.mem_range] at hi
  have hset : μ.cells.filter (fun c => min c.1 c.2 = i) =
      ({i} ×ˢ Finset.Ico i (μ.rowLen i)) ∪ (Finset.Ioo i (μ.rowLen i) ×ˢ {i}) := by
    ext ⟨r, c⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_union, Finset.mem_product,
      Finset.mem_singleton, Finset.mem_Ico, Finset.mem_Ioo]
    constructor
    · rintro ⟨hmem, hmin⟩
      by_cases hrc : r ≤ c
      · have hr : r = i := by omega
        subst hr
        left
        exact ⟨rfl, by omega, YoungDiagram.mem_iff_lt_rowLen.mp hmem⟩
      · have hc : c = i := by omega
        rw [hc] at hmem ⊢
        right
        have hlt : r < μ.colLen i := YoungDiagram.mem_iff_lt_colLen.mp hmem
        rw [hcol] at hlt
        exact ⟨⟨by omega, hlt⟩, rfl⟩
    · rintro (⟨hr, h1, h2⟩ | ⟨⟨h1, h2⟩, hc⟩)
      · rw [hr]
        exact ⟨YoungDiagram.mem_iff_lt_rowLen.mpr h2, by omega⟩
      · rw [hc]
        have hlt : r < μ.colLen i := by rw [hcol]; exact h2
        exact ⟨YoungDiagram.mem_iff_lt_colLen.mpr hlt, by omega⟩
  rw [hset, Finset.card_union_of_disjoint]
  · simp only [Finset.card_product, Finset.card_singleton, one_mul, mul_one,
      Nat.card_Ico, Nat.card_Ioo]
    omega
  · rw [Finset.disjoint_left]
    intro ⟨r, c⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Ioo] at h1 h2
    omega

/-- Auxiliary decreasing list of odd parts of `S`. -/
lemma sort_odd_antitone_arm {S : Finset ℕ} (hS : ∀ u ∈ S, Odd u) :
    let L := S.sort (· ≥ ·)
    ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i ≤ j →
      j + (L[j] + 1) / 2 ≤ i + (L[i] + 1) / 2 := by
  intro L i j hi hj hij
  have hsorted : L.SortedGT := Finset.sortedGT_sort S
  have hoddL : ∀ k (hk : k < L.length), Odd (L[k]) := fun k hk =>
    hS _ ((Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hk))
  suffices ∀ d, ∀ k (hk : k + d < L.length),
      (k + d) + (L[k + d] + 1) / 2 ≤ k + (L[k] + 1) / 2 by
    have := this (j - i) i (by omega)
    simpa [Nat.add_sub_of_le hij] using this
  intro d
  induction d with
  | zero => intro k hk; simp
  | succ d ih =>
    intro k hk
    have h1 : k + d < L.length := by omega
    have hstep : L[k + (d + 1)] < L[k + d] := by
      have := hsorted.pairwise
      exact List.pairwise_iff_getElem.mp this (k + d) (k + (d + 1)) h1 hk (by omega)
    obtain ⟨a, ha⟩ := hoddL (k + d) h1
    obtain ⟨b, hb⟩ := hoddL (k + (d + 1)) hk
    have hih := ih k h1
    omega

/-- Construct the self-conjugate Young diagram from a finite set of odd integers. -/
def oddToYd (S : Finset ℕ) (hS : ∀ u ∈ S, Odd u) : YoungDiagram where
  cells :=
    let L := S.sort (· ≥ ·)
    let B := (∑ u ∈ S, u) + 1
    (Finset.range B ×ˢ Finset.range B).filter (fun c =>
      ∃ h : min c.1 c.2 < L.length, max c.1 c.2 < min c.1 c.2 + (L[min c.1 c.2] + 1) / 2)
  isLowerSet := by
    intro ⟨r₂, c₂⟩ ⟨r₁, c₁⟩ hle hmem
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem ⊢
    rcases hmem with ⟨⟨hr₂, hc₂⟩, hm₂, hM₂⟩
    have hr : r₁ ≤ r₂ := hle.1
    have hc : c₁ ≤ c₂ := hle.2
    have hmin_le : min r₁ c₁ ≤ min r₂ c₂ := min_le_min hr hc
    have hmax_le : max r₁ c₁ ≤ max r₂ c₂ := max_le_max hr hc
    have hm₁ : min r₁ c₁ < (S.sort (· ≥ ·)).length := lt_of_le_of_lt hmin_le hm₂
    refine ⟨⟨by omega, by omega⟩, hm₁, ?_⟩
    have hanti := sort_odd_antitone_arm hS hm₁ hm₂ hmin_le
    omega

lemma mem_oddToYd {S : Finset ℕ} (hS : ∀ u ∈ S, Odd u) {c : ℕ × ℕ} :
    c ∈ oddToYd S hS ↔
      ∃ h : min c.1 c.2 < (S.sort (· ≥ ·)).length,
        max c.1 c.2 < min c.1 c.2 + ((S.sort (· ≥ ·))[min c.1 c.2] + 1) / 2 := by
  change c ∈ (oddToYd S hS).cells ↔ _
  simp only [oddToYd, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    and_iff_right_iff_imp]
  rintro ⟨hm, hM⟩
  set L := S.sort (· ≥ ·) with hL_def
  have hsumL : L.sum = ∑ u ∈ S, u := by
    rw [← Multiset.sum_coe, Finset.sort_eq]
    unfold Finset.sum
    simp only [Multiset.map_id']
  have hbound : ∀ k (hk : k < L.length), k + (L[k] + 1) / 2 ≤ L.sum := by
    intro k hk
    have htake : (L.take (k + 1)).sum ≤ L.sum := by
      have := congrArg List.sum (List.take_append_drop (k + 1) L)
      rw [List.sum_append] at this
      omega
    have hsplit : L.take (k + 1) = L.take k ++ [L[k]] :=
      List.take_succ_eq_append_getElem hk
    have hlen_le_sum : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        intro ha
        simp only [List.length_cons, List.sum_cons]
        have h1 := ha a (by simp)
        have h2 := ih (fun x hx => ha x (by simp [hx]))
        omega
    have hsum_take_k : k ≤ (L.take k).sum := by
      have hlenk : (L.take k).length = k := by simp [Nat.min_eq_left (le_of_lt hk)]
      have hge1 : ∀ x ∈ L.take k, 1 ≤ x := by
        intro x hx
        have hxL : x ∈ L := List.mem_of_mem_take hx
        obtain ⟨a, ha⟩ := hS x ((Finset.mem_sort (· ≥ ·)).mp hxL)
        omega
      have := hlen_le_sum (L.take k) hge1
      omega
    rw [hsplit, List.sum_append, List.sum_singleton] at htake
    obtain ⟨a, ha⟩ := hS _ ((Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hk))
    omega
  have hb := hbound (min c.1 c.2) hm
  rw [hsumL] at hb
  have hM' : max c.1 c.2 < min c.1 c.2 + (L[min c.1 c.2] + 1) / 2 := hM
  have h1 : c.1 ≤ max c.1 c.2 := le_max_left _ _
  have h2 : c.2 ≤ max c.1 c.2 := le_max_right _ _
  omega

lemma oddToYd_transpose (S : Finset ℕ) (hS : ∀ u ∈ S, Odd u) :
    (oddToYd S hS).transpose = oddToYd S hS := by
  ext ⟨r, c⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
    Prod.swap_prod_mk, mem_oddToYd, mem_oddToYd]
  simp only [min_comm, max_comm]

lemma oddToYd_rowLen_of_lt {S : Finset ℕ} (hS : ∀ u ∈ S, Odd u) {i : ℕ}
    (hi : i < (S.sort (· ≥ ·)).length) :
    (oddToYd S hS).rowLen i = i + ((S.sort (· ≥ ·))[i] + 1) / 2 := by
  set L := S.sort (· ≥ ·)
  have hmem : ∀ j, (i, j) ∈ oddToYd S hS ↔ j < i + (L[i] + 1) / 2 := by
    intro j
    rw [mem_oddToYd]
    constructor
    · rintro ⟨hm, hM⟩
      by_cases hij : i ≤ j
      · have hmin : min i j = i := min_eq_left hij
        have hmax : max i j = j := max_eq_right hij
        simpa [L, hmin, hmax] using hM
      · omega
    · intro hj
      by_cases hij : i ≤ j
      · have hm : min i j < (S.sort (· ≥ ·)).length := by rw [min_eq_left hij]; exact hi
        refine ⟨hm, ?_⟩
        dsimp only
        simp only [min_eq_left hij, max_eq_right hij]
        exact hj
      · have hji : j ≤ i := le_of_not_ge hij
        have hmin : min i j = j := min_eq_right hji
        have hmax : max i j = i := max_eq_left hji
        have hm : min i j < (S.sort (· ≥ ·)).length := by rw [hmin]; omega
        refine ⟨hm, ?_⟩
        have hanti := sort_odd_antitone_arm hS hm hi (by rw [hmin]; exact hji)
        obtain ⟨a, ha⟩ := hS _ ((Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi))
        dsimp only
        rw [hmax]
        have ha' : (S.sort (· ≥ ·))[i] = 2 * a + 1 := ha
        omega
  have hlt : ∀ j, j < (oddToYd S hS).rowLen i ↔ j < i + (L[i] + 1) / 2 := fun j =>
    (YoungDiagram.mem_iff_lt_rowLen).symm.trans (hmem j)
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h2
  · exact (lt_irrefl _) ((hlt _).mpr h1)
  · exact (lt_irrefl _) ((hlt _).mp h2)

lemma oddToYd_rowLen_le_of_ge {S : Finset ℕ} (hS : ∀ u ∈ S, Odd u) {i : ℕ}
    (hi : (S.sort (· ≥ ·)).length ≤ i) :
    (oddToYd S hS).rowLen i ≤ i := by
  by_contra hgt
  have hmem : (i, i) ∈ oddToYd S hS := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  rw [mem_oddToYd] at hmem
  rcases hmem with ⟨hm, _⟩
  simp only [min_self] at hm
  omega

lemma ydToOdd_oddToYd (S : Finset ℕ) (hS : ∀ u ∈ S, Odd u) :
    ydToOdd (oddToYd S hS) = S := by
  ext u
  simp only [ydToOdd, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i, ⟨_, hi_lt⟩, rfl⟩
    have hiL : i < (S.sort (· ≥ ·)).length := by
      by_contra hge
      have := oddToYd_rowLen_le_of_ge hS (le_of_not_gt hge)
      omega
    have hrl := oddToYd_rowLen_of_lt hS hiL
    obtain ⟨a, ha⟩ := hS _ ((Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hiL))
    have heq : 2 * ((oddToYd S hS).rowLen i - i) - 1 = (S.sort (· ≥ ·))[i] := by rw [hrl]; omega
    rw [heq]
    exact (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hiL)
  · intro hu
    have huL : u ∈ S.sort (· ≥ ·) := (Finset.mem_sort (· ≥ ·)).mpr hu
    obtain ⟨i, hiL, rfl⟩ := List.mem_iff_getElem.mp huL
    have hrl := oddToYd_rowLen_of_lt hS hiL
    obtain ⟨a, ha⟩ := hS _ hu
    have hi_lt : i < (oddToYd S hS).rowLen i := by rw [hrl]; omega
    have hcol0 : i < (oddToYd S hS).colLen 0 := by
      apply YoungDiagram.mem_iff_lt_colLen.mp
      exact (oddToYd S hS).up_left_mem le_rfl (Nat.zero_le i) (YoungDiagram.mem_iff_lt_rowLen.mpr hi_lt)
    refine ⟨i, ⟨hcol0, hi_lt⟩, ?_⟩
    rw [hrl]
    omega

lemma oddToYd_ydToOdd {μ : YoungDiagram} (hμ : μ.transpose = μ) :
    oddToYd (ydToOdd μ) (ydToOdd_odd μ) = μ := by
  set S := ydToOdd μ
  set L := S.sort (· ≥ ·)
  have hcol : ∀ j, μ.colLen j = μ.rowLen j := fun j => by
    rw [← YoungDiagram.rowLen_transpose, hμ]
  set D := (Finset.range (μ.colLen 0)).filter (fun i => i < μ.rowLen i)
  have hD_eq : ∀ i, i ∈ D ↔ i < μ.rowLen i := by
    intro i
    simp only [D, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hi
    exact YoungDiagram.mem_iff_lt_colLen.mp
      (μ.up_left_mem le_rfl (Nat.zero_le i) (YoungDiagram.mem_iff_lt_rowLen.mpr hi))
  have hD_range : ∃ d, D = Finset.range d := by
    refine ⟨D.card, ?_⟩
    have hdown : ∀ i j, j ∈ D → i ≤ j → i ∈ D := by
      intro i j hj hij
      rw [hD_eq] at hj ⊢
      have := μ.rowLen_anti i j hij
      omega
    ext i
    simp only [Finset.mem_range]
    constructor
    · intro hi
      have hsub : Finset.range (i + 1) ⊆ D := fun k hk => hdown k i hi (by simpa using hk)
      have hcard := Finset.card_le_card hsub
      simp only [Finset.card_range] at hcard
      omega
    · intro hi
      by_contra hnot
      have hsub : D ⊆ Finset.range i := by
        intro k hk
        simp only [Finset.mem_range]
        by_contra hge
        exact hnot (hdown i k hk (le_of_not_gt hge))
      have hcard := Finset.card_le_card hsub
      simp only [Finset.card_range] at hcard
      omega
  obtain ⟨d, hd⟩ := hD_range
  have hL_eq : (ydToOdd μ).sort (· ≥ ·) = (List.range d).map (fun i => 2 * (μ.rowLen i - i) - 1) := by
    have hpw_gt : List.Pairwise (· > ·) ((List.range d).map (fun i => 2 * (μ.rowLen i - i) - 1)) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_map, List.length_range] at hi hj
      simp only [List.getElem_map, List.getElem_range]
      have hjD : j < μ.rowLen j := (hD_eq j).mp (by rw [hd]; exact Finset.mem_range.mpr hj)
      have hanti := μ.rowLen_anti i j (le_of_lt hij)
      omega
    have hpw_ge : List.Pairwise (· ≥ ·) ((List.range d).map (fun i => 2 * (μ.rowLen i - i) - 1)) :=
      hpw_gt.imp (fun h => le_of_lt h)
    have hnodup_rhs : ((List.range d).map (fun i => 2 * (μ.rowLen i - i) - 1)).Nodup :=
      hpw_gt.imp (fun h => ne_of_gt h)
    have hperm : ((ydToOdd μ).sort (· ≥ ·)).Perm ((List.range d).map (fun i => 2 * (μ.rowLen i - i) - 1)) := by
      refine (List.perm_ext_iff_of_nodup ((ydToOdd μ).sort_nodup (· ≥ ·)) hnodup_rhs).mpr ?_
      intro x
      rw [Finset.mem_sort]
      simp only [ydToOdd, Finset.mem_image, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hiD : i ∈ D := hi
        rw [hd] at hiD
        exact ⟨i, Finset.mem_range.mp hiD, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have hiD : i ∈ D := by rw [hd]; exact Finset.mem_range.mpr hi
        exact ⟨i, hiD, rfl⟩
    exact hperm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1)
      (Finset.pairwise_sort (ydToOdd μ) (· ≥ ·)) hpw_ge
  ext ⟨r, c⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_oddToYd]
  simp only [hL_eq, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  constructor
  · rintro ⟨hm, hM⟩
    have hmD : min r c < μ.rowLen (min r c) :=
      (hD_eq (min r c)).mp (by rw [hd]; exact Finset.mem_range.mpr hm)
    have hM' : max r c < μ.rowLen (min r c) := by omega
    by_cases hrc : r ≤ c
    · rw [min_eq_left hrc, max_eq_right hrc] at hM'
      exact YoungDiagram.mem_iff_lt_rowLen.mpr hM'
    · rw [min_eq_right (le_of_not_ge hrc), max_eq_left (le_of_not_ge hrc)] at hM'
      rw [← hcol] at hM'
      exact YoungDiagram.mem_iff_lt_colLen.mpr hM'
  · intro hmem
    have hdiag : (min r c, min r c) ∈ μ := μ.up_left_mem (min_le_left _ _) (min_le_right _ _) hmem
    have hmD : min r c < μ.rowLen (min r c) := YoungDiagram.mem_iff_lt_rowLen.mp hdiag
    have hm : min r c < d := by
      have : min r c ∈ D := (hD_eq (min r c)).mpr hmD
      rw [hd] at this
      exact Finset.mem_range.mp this
    refine ⟨hm, ?_⟩
    by_cases hrc : r ≤ c
    · have hlt : c < μ.rowLen r := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      rw [min_eq_left hrc, max_eq_right hrc]
      omega
    · have hlt : r < μ.colLen c := YoungDiagram.mem_iff_lt_colLen.mp hmem
      rw [hcol] at hlt
      rw [min_eq_right (le_of_not_ge hrc), max_eq_left (le_of_not_ge hrc)]
      omega

/-- Bijection between self-conjugate Young diagrams of size `n` and `oddFinsets n`. -/
noncomputable def scEquivOddFinsets (n : ℕ) :
    {μ : YoungDiagram // μ.card = n ∧ μ.transpose = μ} ≃ {S : Finset ℕ // S ∈ oddFinsets n} where
  toFun μ := ⟨ydToOdd μ.1, mem_oddFinsets.mpr ⟨ydToOdd_odd μ.1, by rw [ydToOdd_sum_eq_card μ.2.2, μ.2.1]⟩⟩
  invFun S :=
    ⟨oddToYd S.1 (mem_oddFinsets.mp S.2).1,
      ⟨by rw [← ydToOdd_sum_eq_card (oddToYd_transpose S.1 _), ydToOdd_oddToYd, (mem_oddFinsets.mp S.2).2],
       oddToYd_transpose S.1 _⟩⟩
  left_inv μ := Subtype.ext (oddToYd_ydToOdd μ.2.2)
  right_inv S := Subtype.ext (ydToOdd_oddToYd S.1 (mem_oddFinsets.mp S.2).1)

lemma card_sc_eq_scOdd (n : ℕ) :
    Nat.card {μ : YoungDiagram // μ.card = n ∧ μ.transpose = μ} = scOdd n := by
  rw [Nat.card_congr (scEquivOddFinsets n), Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

/-! ### Maya coordinates and exact hook counts -/

def betaRow (μ : YoungDiagram) (i : ℕ) : ℤ := (μ.rowLen i : ℤ) - i
def betaCol (μ : YoungDiagram) (j : ℕ) : ℤ := (j : ℤ) - μ.colLen j + 1

lemma betaRow_strictAnti (μ : YoungDiagram) : StrictAnti (betaRow μ) := by
  intro i₁ i₂ hlt
  have hanti := μ.rowLen_anti i₁ i₂ (le_of_lt hlt)
  simp only [betaRow]
  omega

lemma betaCol_strictMono (μ : YoungDiagram) : StrictMono (betaCol μ) := by
  intro j₁ j₂ hlt
  have hanti := μ.colLen_anti j₁ j₂ (le_of_lt hlt)
  simp only [betaCol]
  omega

lemma mem_iff_betaCol_lt_betaRow (μ : YoungDiagram) (i j : ℕ) :
    (i, j) ∈ μ ↔ betaCol μ j < betaRow μ i := by
  simp only [betaRow, betaCol]
  constructor
  · intro h
    have h1 := YoungDiagram.mem_iff_lt_rowLen.mp h
    have h2 := YoungDiagram.mem_iff_lt_colLen.mp h
    omega
  · intro h
    by_contra hnot
    have h1 : μ.rowLen i ≤ j := not_lt.mp (fun hx => hnot (YoungDiagram.mem_iff_lt_rowLen.mpr hx))
    have h2 : μ.colLen j ≤ i := not_lt.mp (fun hx => hnot (YoungDiagram.mem_iff_lt_colLen.mpr hx))
    omega

lemma hook_eq_beta_sub {μ : YoungDiagram} {i j : ℕ} (h : (i, j) ∈ μ) :
    (OMA.S_arxiv_2303_16512.hook μ (i, j) : ℤ) = betaRow μ i - betaCol μ j := by
  have h1 := YoungDiagram.mem_iff_lt_rowLen.mp h
  have h2 := YoungDiagram.mem_iff_lt_colLen.mp h
  simp only [OMA.S_arxiv_2303_16512.hook, betaRow, betaCol]
  omega

lemma betaRow_betaCol_disjoint (μ : YoungDiagram) :
    Disjoint (Set.range (betaRow μ)) (Set.range (betaCol μ)) := by
  rw [Set.disjoint_left]
  rintro x ⟨i, rfl⟩ ⟨j, hj⟩
  by_cases h : (i, j) ∈ μ
  · have h1 := YoungDiagram.mem_iff_lt_rowLen.mp h
    have h2 := YoungDiagram.mem_iff_lt_colLen.mp h
    simp only [betaRow, betaCol] at hj
    omega
  · have h1 : μ.rowLen i ≤ j := not_lt.mp (fun hx => h (YoungDiagram.mem_iff_lt_rowLen.mpr hx))
    have h2 : μ.colLen j ≤ i := not_lt.mp (fun hx => h (YoungDiagram.mem_iff_lt_colLen.mpr hx))
    simp only [betaRow, betaCol] at hj
    omega

lemma betaRow_union_betaCol (μ : YoungDiagram) (k : ℤ) :
    k ∈ Set.range (betaRow μ) ∨ k ∈ Set.range (betaCol μ) := by
  have hex : ∃ i : ℕ, betaRow μ i ≤ k := by
    refine ⟨(max (μ.rowLen 0 - k) 0).toNat, ?_⟩
    have h0 : μ.rowLen (max (μ.rowLen 0 - k) 0).toNat ≤ μ.rowLen 0 :=
      μ.rowLen_anti 0 _ (Nat.zero_le _)
    simp only [betaRow]
    omega
  classical
  let i := Nat.find hex
  have hi : betaRow μ i ≤ k := Nat.find_spec hex
  by_cases heq : betaRow μ i = k
  · left; exact ⟨i, heq⟩
  · right
    have hlt : betaRow μ i < k := lt_of_le_of_ne hi heq
    have hnonneg : (0 : ℤ) ≤ (i : ℤ) + k - 1 := by
      simp only [betaRow] at hlt
      omega
    let j : ℕ := ((i : ℤ) + k - 1).toNat
    have hj_eq : (j : ℤ) = (i : ℤ) + k - 1 := Int.toNat_of_nonneg hnonneg
    have hcol_le : μ.colLen j ≤ i := by
      by_contra hgt
      have hmem : (i, j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      have hrl := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      simp only [betaRow] at hlt
      omega
    have hcol_ge : i ≤ μ.colLen j := by
      rcases Nat.eq_zero_or_pos i with hi0 | hipos
      · omega
      · have hmin : ¬ betaRow μ (i - 1) ≤ k := Nat.find_min hex (by omega)
        have hgt : k < betaRow μ (i - 1) := not_le.mp hmin
        have hrl : j < μ.rowLen (i - 1) := by
          simp only [betaRow] at hgt
          omega
        have hmem : (i - 1, j) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hrl
        have hcl := YoungDiagram.mem_iff_lt_colLen.mp hmem
        omega
    have hcol_eq : μ.colLen j = i := le_antisymm hcol_le hcol_ge
    refine ⟨j, ?_⟩
    simp only [betaCol, hcol_eq, hj_eq]
    omega

lemma betaCol_eq_one_sub_betaRow {μ : YoungDiagram} (hμ : μ.transpose = μ) (j : ℕ) :
    betaCol μ j = 1 - betaRow μ j := by
  have hcol : μ.colLen j = μ.rowLen j := by rw [← YoungDiagram.rowLen_transpose, hμ]
  simp only [betaCol, betaRow, hcol]
  omega

lemma mem_range_betaRow_pos {μ : YoungDiagram} {x : ℤ} (hx : 1 ≤ x) :
    x ∈ Set.range (betaRow μ) ↔ (2 * x - 1).toNat ∈ ydToOdd μ := by
  simp only [Set.mem_range, ydToOdd, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    have hrl : i < μ.rowLen i := by simp only [betaRow] at hi; omega
    have hcol0 : i < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
      (μ.up_left_mem le_rfl (Nat.zero_le i) (YoungDiagram.mem_iff_lt_rowLen.mpr hrl))
    refine ⟨i, ⟨hcol0, hrl⟩, ?_⟩
    simp only [betaRow] at hi
    omega
  · rintro ⟨i, ⟨_, hrl⟩, heq⟩
    refine ⟨i, ?_⟩
    simp only [betaRow]
    omega

lemma mem_range_betaRow_nonpos {μ : YoungDiagram} (hμ : μ.transpose = μ) {x : ℤ} (hx : x ≤ 0) :
    x ∈ Set.range (betaRow μ) ↔ (1 - 2 * x).toNat ∉ ydToOdd μ := by
  have hdisj := betaRow_betaCol_disjoint μ
  have hunion := betaRow_union_betaCol μ x
  have hiff : x ∈ Set.range (betaRow μ) ↔ x ∉ Set.range (betaCol μ) := by
    constructor
    · intro h1 h2; exact Set.disjoint_left.mp hdisj h1 h2
    · intro h; rcases hunion with h1 | h2; exact h1; exact absurd h2 h
  rw [hiff]
  have hcol_iff : x ∈ Set.range (betaCol μ) ↔ (1 - x) ∈ Set.range (betaRow μ) := by
    simp only [Set.mem_range, betaCol_eq_one_sub_betaRow hμ]
    constructor <;> rintro ⟨j, hj⟩ <;> exact ⟨j, by omega⟩
  rw [hcol_iff, mem_range_betaRow_pos (by omega)]
  have : 2 * (1 - x) - 1 = 1 - 2 * x := by omega
  rw [this]

/-- Hook count formula on a Finset of odd positive integers. -/
def hooksOfSet (t : ℕ) (S : Finset ℕ) : ℕ :=
  2 * (S.filter (fun u => 2 * t < u ∧ u - 2 * t ∉ S)).card +
    (S.filter (fun u => u < 2 * t ∧ 2 * t - u ∈ S)).card

lemma card_hooks_eq_hooksOfSet {μ : YoungDiagram} (hμ : μ.transpose = μ) {t : ℕ} (ht : 1 ≤ t) :
    (μ.cells.filter (fun c => OMA.S_arxiv_2303_16512.hook μ c = t)).card =
      hooksOfSet t (ydToOdd μ) := by
  set S := ydToOdd μ
  set A := S.filter (fun u => 2 * t < u ∧ u - 2 * t ∉ S)
  set B := S.filter (fun u => u < 2 * t ∧ 2 * t - u ∈ S)
  set C := μ.cells.filter (fun c => OMA.S_arxiv_2303_16512.hook μ c = t)
  have hpart : C = (C.filter (fun c => (t : ℤ) < betaRow μ c.1)) ∪
      (C.filter (fun c => betaRow μ c.1 ≤ 0)) ∪
      (C.filter (fun c => 1 ≤ betaRow μ c.1 ∧ betaRow μ c.1 ≤ t)) := by
    ext c
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hc
      by_cases h1 : (t : ℤ) < betaRow μ c.1
      · exact Or.inl (Or.inl ⟨hc, h1⟩)
      · by_cases h2 : betaRow μ c.1 ≤ 0
        · exact Or.inl (Or.inr ⟨hc, h2⟩)
        · exact Or.inr ⟨hc, by omega, by omega⟩
    · rintro ((⟨hc, _⟩ | ⟨hc, _⟩) | ⟨hc, _⟩) <;> exact hc
  have hd12 : Disjoint (C.filter (fun c => (t : ℤ) < betaRow μ c.1))
      (C.filter (fun c => betaRow μ c.1 ≤ 0)) := by
    rw [Finset.disjoint_left]; intro c h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  have hd123 : Disjoint ((C.filter (fun c => (t : ℤ) < betaRow μ c.1)) ∪
      (C.filter (fun c => betaRow μ c.1 ≤ 0)))
      (C.filter (fun c => 1 ≤ betaRow μ c.1 ∧ betaRow μ c.1 ≤ t)) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  rw [hpart, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  have hcell_iff : ∀ i j, (i, j) ∈ C ↔ betaRow μ i - betaCol μ j = t := by
    intro i j
    simp only [C, Finset.mem_filter, YoungDiagram.mem_cells]
    constructor
    · rintro ⟨hmem, hhk⟩
      rw [← hook_eq_beta_sub hmem, hhk]
    · intro hsub
      have hlt : betaCol μ j < betaRow μ i := by omega
      have hmem : (i, j) ∈ μ := (mem_iff_betaCol_lt_betaRow μ i j).mpr hlt
      refine ⟨hmem, ?_⟩
      have := hook_eq_beta_sub hmem
      omega
  have hrange_col_iff : ∀ y : ℤ, y ∈ Set.range (betaCol μ) ↔ y ∉ Set.range (betaRow μ) := by
    intro y
    constructor
    · intro h1 h2; exact Set.disjoint_left.mp (betaRow_betaCol_disjoint μ) h2 h1
    · intro h; rcases betaRow_union_betaCol μ y with h1 | h2; exact absurd h1 h; exact h2
  have hc1 : (C.filter (fun c => (t : ℤ) < betaRow μ c.1)).card = A.card := by
    refine Finset.card_bij (fun c _ => (2 * betaRow μ c.1 - 1).toNat) ?_ ?_ ?_
    · intro ⟨i, j⟩ hc
      simp only [Finset.mem_filter] at hc
      have hsub := (hcell_iff i j).mp hc.1
      have hpos : 1 ≤ betaRow μ i := by omega
      have hpos2 : 1 ≤ betaRow μ i - t := by omega
      have huS : (2 * betaRow μ i - 1).toNat ∈ S :=
        (mem_range_betaRow_pos hpos).mp ⟨i, rfl⟩
      have hcol_mem : betaRow μ i - t ∈ Set.range (betaCol μ) := ⟨j, by omega⟩
      have hnotS : (2 * (betaRow μ i - t) - 1).toNat ∉ S := by
        rw [← mem_range_betaRow_pos hpos2]
        exact (hrange_col_iff _).mp hcol_mem
      simp only [A, Finset.mem_filter]
      refine ⟨huS, by omega, ?_⟩
      have heq : (2 * betaRow μ i - 1).toNat - 2 * t = (2 * (betaRow μ i - t) - 1).toNat := by omega
      rw [heq]; exact hnotS
    · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
      simp only [Finset.mem_filter] at h1 h2
      dsimp only at heq
      have hb1 := (hcell_iff i₁ j₁).mp h1.1
      have hb2 := (hcell_iff i₂ j₂).mp h2.1
      have hi : betaRow μ i₁ = betaRow μ i₂ := by omega
      have hi_eq : i₁ = i₂ := (betaRow_strictAnti μ).injective hi
      have hj : betaCol μ j₁ = betaCol μ j₂ := by omega
      have hj_eq : j₁ = j₂ := (betaCol_strictMono μ).injective hj
      exact Prod.ext hi_eq hj_eq
    · intro u hu
      simp only [A, Finset.mem_filter] at hu
      rcases hu with ⟨huS, hgt, hnotS⟩
      obtain ⟨k, hk⟩ := ydToOdd_odd μ u huS
      let x : ℤ := (k : ℤ) + 1
      have hx1 : 1 ≤ x := by omega
      have hx_eq : (2 * x - 1).toNat = u := by omega
      have hx_mem : x ∈ Set.range (betaRow μ) := (mem_range_betaRow_pos hx1).mpr (by rw [hx_eq]; exact huS)
      obtain ⟨i, hi⟩ := hx_mem
      have hxt_pos : 1 ≤ x - t := by omega
      have hxt_eq : (2 * (x - t) - 1).toNat = u - 2 * t := by omega
      have hxt_not : x - t ∉ Set.range (betaRow μ) := by
        rw [mem_range_betaRow_pos hxt_pos, hxt_eq]; exact hnotS
      obtain ⟨j, hj⟩ := (hrange_col_iff _).mpr hxt_not
      refine ⟨(i, j), ?_, ?_⟩
      · simp only [Finset.mem_filter]
        refine ⟨(hcell_iff i j).mpr (by omega), by omega⟩
      · dsimp; omega
  have hc2 : (C.filter (fun c => betaRow μ c.1 ≤ 0)).card = A.card := by
    refine Finset.card_bij (fun c _ => (1 - 2 * betaCol μ c.2).toNat) ?_ ?_ ?_
    · intro ⟨i, j⟩ hc
      simp only [Finset.mem_filter] at hc
      have hsub := (hcell_iff i j).mp hc.1
      have hcol_nonpos : betaCol μ j ≤ 0 := by omega
      have hcol_not_row : betaCol μ j ∉ Set.range (betaRow μ) := (hrange_col_iff _).mp ⟨j, rfl⟩
      have huS : (1 - 2 * betaCol μ j).toNat ∈ S := by
        by_contra hnot
        exact hcol_not_row ((mem_range_betaRow_nonpos hμ hcol_nonpos).mpr hnot)
      have hnotS : (1 - 2 * betaRow μ i).toNat ∉ S :=
        (mem_range_betaRow_nonpos hμ hc.2).mp ⟨i, rfl⟩
      simp only [A, Finset.mem_filter]
      refine ⟨huS, by omega, ?_⟩
      have heq : (1 - 2 * betaCol μ j).toNat - 2 * t = (1 - 2 * betaRow μ i).toNat := by omega
      rw [heq]; exact hnotS
    · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
      simp only [Finset.mem_filter] at h1 h2
      dsimp only at heq
      have hb1 := (hcell_iff i₁ j₁).mp h1.1
      have hb2 := (hcell_iff i₂ j₂).mp h2.1
      have hj : betaCol μ j₁ = betaCol μ j₂ := by omega
      have hj_eq : j₁ = j₂ := (betaCol_strictMono μ).injective hj
      have hi : betaRow μ i₁ = betaRow μ i₂ := by omega
      have hi_eq : i₁ = i₂ := (betaRow_strictAnti μ).injective hi
      exact Prod.ext hi_eq hj_eq
    · intro u hu
      simp only [A, Finset.mem_filter] at hu
      rcases hu with ⟨huS, hgt, hnotS⟩
      obtain ⟨k, hk⟩ := ydToOdd_odd μ u huS
      let y : ℤ := -(k : ℤ)
      have hy_nonpos : y ≤ 0 := by omega
      have hy_eq : (1 - 2 * y).toNat = u := by omega
      have hy_not_row : y ∉ Set.range (betaRow μ) := by
        rw [mem_range_betaRow_nonpos hμ hy_nonpos, hy_eq]; exact not_not.mpr huS
      obtain ⟨j, hj⟩ := (hrange_col_iff _).mpr hy_not_row
      have hyt_nonpos : y + t ≤ 0 := by omega
      have hyt_eq : (1 - 2 * (y + t)).toNat = u - 2 * t := by omega
      have hyt_row : y + t ∈ Set.range (betaRow μ) := by
        rw [mem_range_betaRow_nonpos hμ hyt_nonpos, hyt_eq]; exact hnotS
      obtain ⟨i, hi⟩ := hyt_row
      refine ⟨(i, j), ?_, ?_⟩
      · simp only [Finset.mem_filter]
        exact ⟨(hcell_iff i j).mpr (by omega), by omega⟩
      · dsimp; omega
  have hc3 : (C.filter (fun c => 1 ≤ betaRow μ c.1 ∧ betaRow μ c.1 ≤ t)).card = B.card := by
    refine Finset.card_bij (fun c _ => (2 * betaRow μ c.1 - 1).toNat) ?_ ?_ ?_
    · intro ⟨i, j⟩ hc
      simp only [Finset.mem_filter] at hc
      have hsub := (hcell_iff i j).mp hc.1
      have huS : (2 * betaRow μ i - 1).toNat ∈ S :=
        (mem_range_betaRow_pos hc.2.1).mp ⟨i, rfl⟩
      have hcol_nonpos : betaCol μ j ≤ 0 := by omega
      have hcol_not_row : betaCol μ j ∉ Set.range (betaRow μ) := (hrange_col_iff _).mp ⟨j, rfl⟩
      have hvS : (1 - 2 * betaCol μ j).toNat ∈ S := by
        by_contra hnot
        exact hcol_not_row ((mem_range_betaRow_nonpos hμ hcol_nonpos).mpr hnot)
      simp only [B, Finset.mem_filter]
      refine ⟨huS, by omega, ?_⟩
      have heq : 2 * t - (2 * betaRow μ i - 1).toNat = (1 - 2 * betaCol μ j).toNat := by omega
      rw [heq]; exact hvS
    · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
      simp only [Finset.mem_filter] at h1 h2
      dsimp only at heq
      have hb1 := (hcell_iff i₁ j₁).mp h1.1
      have hb2 := (hcell_iff i₂ j₂).mp h2.1
      have hi : betaRow μ i₁ = betaRow μ i₂ := by omega
      have hi_eq : i₁ = i₂ := (betaRow_strictAnti μ).injective hi
      have hj : betaCol μ j₁ = betaCol μ j₂ := by omega
      have hj_eq : j₁ = j₂ := (betaCol_strictMono μ).injective hj
      exact Prod.ext hi_eq hj_eq
    · intro u hu
      simp only [B, Finset.mem_filter] at hu
      rcases hu with ⟨huS, hlt, hvS⟩
      obtain ⟨k, hk⟩ := ydToOdd_odd μ u huS
      let x : ℤ := (k : ℤ) + 1
      have hx1 : 1 ≤ x := by omega
      have hx_eq : (2 * x - 1).toNat = u := by omega
      obtain ⟨i, hi⟩ := (mem_range_betaRow_pos hx1).mpr (by rw [hx_eq]; exact huS)
      let y : ℤ := x - t
      have hy_nonpos : y ≤ 0 := by omega
      have hy_eq : (1 - 2 * y).toNat = 2 * t - u := by omega
      have hy_not_row : y ∉ Set.range (betaRow μ) := by
        rw [mem_range_betaRow_nonpos hμ hy_nonpos, hy_eq]; exact not_not.mpr hvS
      obtain ⟨j, hj⟩ := (hrange_col_iff _).mpr hy_not_row
      refine ⟨(i, j), ?_, ?_⟩
      · simp only [Finset.mem_filter]
        exact ⟨(hcell_iff i j).mpr (by omega), ⟨by omega, by omega⟩⟩
      · dsimp; omega
  rw [hc1, hc2, hc3]
  unfold hooksOfSet
  dsimp only [A, B]
  omega

lemma aStar_eq_sum_hooksOfSet {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    OMA.S_arxiv_2303_16512.aStar t n = ∑ S ∈ oddFinsets n, hooksOfSet t S := by
  unfold OMA.S_arxiv_2303_16512.aStar
  let e1 : {p : YoungDiagram × (ℕ × ℕ) //
      p.1.card = n ∧ p.1.transpose = p.1 ∧ p.2 ∈ p.1 ∧ OMA.S_arxiv_2303_16512.hook p.1 p.2 = t} ≃
      Σ μ : {μ : YoungDiagram // μ.card = n ∧ μ.transpose = μ},
        {c : ℕ × ℕ // c ∈ μ.1.cells.filter (fun c => OMA.S_arxiv_2303_16512.hook μ.1 c = t)} :=
    { toFun := fun ⟨⟨μ, c⟩, h1, h2, h3, h4⟩ =>
        ⟨⟨μ, h1, h2⟩, ⟨c, Finset.mem_filter.mpr ⟨h3, h4⟩⟩⟩
      invFun := fun ⟨⟨μ, h1, h2⟩, ⟨c, hc⟩⟩ =>
        ⟨⟨μ, c⟩, h1, h2, (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2⟩
      left_inv := fun ⟨⟨_, _⟩, _, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl }
  have hfin : Finite {μ : YoungDiagram // μ.card = n ∧ μ.transpose = μ} :=
    Finite.of_equiv _ (scEquivOddFinsets n).symm
  let _ : Fintype {μ : YoungDiagram // μ.card = n ∧ μ.transpose = μ} := Fintype.ofFinite _
  rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hre :
      (∑ μ : {μ : YoungDiagram // μ.card = n ∧ μ.transpose = μ},
        Fintype.card {c : ℕ × ℕ // c ∈ μ.1.cells.filter (fun c => OMA.S_arxiv_2303_16512.hook μ.1 c = t)}) =
      ∑ S : {S : Finset ℕ // S ∈ oddFinsets n}, hooksOfSet t S.1 := by
    refine Fintype.sum_equiv (scEquivOddFinsets n) _ _ fun μ => ?_
    rw [Fintype.card_coe]
    exact card_hooks_eq_hooksOfSet μ.2.2 ht
  rw [hre, Finset.sum_coe_sort]

/-! ### Pure Finset-counting recurrences and exact convolution formulas -/

def T1 (t n : ℕ) : ℕ :=
  ∑ S ∈ oddFinsets n, (S.filter (fun u => 2 * t < u ∧ u - 2 * t ∉ S)).card

def T2 (t n : ℕ) : ℕ :=
  ∑ S ∈ oddFinsets n, (S.filter (fun u => u < 2 * t ∧ 2 * t - u ∈ S)).card

lemma aStar_eq_two_T1_add_T2 {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    OMA.S_arxiv_2303_16512.aStar t n = 2 * T1 t n + T2 t n := by
  rw [aStar_eq_sum_hooksOfSet ht n]
  unfold hooksOfSet T1 T2
  rw [Finset.sum_add_distrib, Finset.mul_sum]

lemma T1_step (t n : ℕ) :
    T1 t (n + 2 * t) = T1 t n + ∑ r ∈ (Finset.range (2 * t)).filter Odd, countIn n r := by
  have hT1_swap : ∀ k N, k ≤ N →
      T1 t k = ∑ v ∈ (Finset.range (N + 1)).filter Odd,
        ((oddFinsets k).filter (fun S => v + 2 * t ∈ S ∧ v ∉ S)).card := by
    intro k N hkN
    unfold T1
    have hinner : ∀ S ∈ oddFinsets k,
        (S.filter (fun u => 2 * t < u ∧ u - 2 * t ∉ S)).card =
        ∑ v ∈ (Finset.range (N + 1)).filter Odd,
          if v + 2 * t ∈ S ∧ v ∉ S then 1 else 0 := by
      intro S hS
      rw [Finset.sum_boole, Nat.cast_id]
      refine Finset.card_bij (fun u _ => u - 2 * t) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
        rcases hu with ⟨huS, hgt, hnot⟩
        have hodd := (mem_oddFinsets.mp hS).1 u huS
        have hsum := (mem_oddFinsets.mp hS).2
        have hle : u ≤ k := hsum ▸ Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) huS
        refine ⟨⟨by omega, ?_⟩, by rw [Nat.sub_add_cancel (by omega)]; exact huS, hnot⟩
        obtain ⟨a, ha⟩ := hodd
        exact ⟨a - t, by omega⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        simp only [Finset.mem_filter] at hu₁ hu₂
        omega
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_range] at hv
        obtain ⟨a, ha⟩ := hv.1.2
        refine ⟨v + 2 * t, ?_, by omega⟩
        simp only [Finset.mem_filter]
        exact ⟨hv.2.1, by omega, by simpa using hv.2.2⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
  have hshift : ∀ v, Odd v →
      ((oddFinsets (n + 2 * t)).filter (fun S => v + 2 * t ∈ S ∧ v ∉ S)).card =
      ((oddFinsets n).filter (fun S => v ∈ S ∧ v + 2 * t ∉ S)).card := by
    intro v hv
    refine Finset.card_bij (fun S _ => insert v (S.erase (v + 2 * t))) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, mem_oddFinsets] at hS ⊢
      rcases hS with ⟨⟨hodd, hsum⟩, hmem, hnot⟩
      have hne : v ≠ v + 2 * t := by
        by_cases ht0 : t = 0
        · subst ht0; exact absurd hmem (by simpa using hnot)
        · omega
      have hnot' : v ∉ S.erase (v + 2 * t) := fun h => hnot (Finset.mem_of_mem_erase h)
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hv
        · exact hodd u (Finset.mem_of_mem_erase hu')
      · rw [Finset.sum_insert hnot']
        have hadd := Finset.add_sum_erase S (fun x => x) hmem
        omega
      · simp only [Finset.mem_insert, not_or]
        exact ⟨hne.symm, Finset.notMem_erase _ _⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      have hnot1 : v ∉ S₁.erase (v + 2 * t) := fun h => hS₁.2.2 (Finset.mem_of_mem_erase h)
      have hnot2 : v ∉ S₂.erase (v + 2 * t) := fun h => hS₂.2.2 (Finset.mem_of_mem_erase h)
      have her1 : S₁.erase (v + 2 * t) = (insert v (S₁.erase (v + 2 * t))).erase v :=
        (Finset.erase_insert hnot1).symm
      have her2 : S₂.erase (v + 2 * t) = (insert v (S₂.erase (v + 2 * t))).erase v :=
        (Finset.erase_insert hnot2).symm
      have her : S₁.erase (v + 2 * t) = S₂.erase (v + 2 * t) := by rw [her1, her2, heq]
      rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, her]
    · intro T hT
      simp only [Finset.mem_filter, mem_oddFinsets] at hT
      rcases hT with ⟨⟨hodd, hsum⟩, hmem, hnot⟩
      have hne : v ≠ v + 2 * t := by
        by_cases ht0 : t = 0
        · subst ht0; exact absurd hmem (by simpa using hnot)
        · omega
      have hnot' : v + 2 * t ∉ T.erase v := fun h => hnot (Finset.mem_of_mem_erase h)
      refine ⟨insert (v + 2 * t) (T.erase v), ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_oddFinsets]
        refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _, ?_⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · obtain ⟨a, ha⟩ := hv; exact ⟨a + t, by omega⟩
          · exact hodd u (Finset.mem_of_mem_erase hu')
        · rw [Finset.sum_insert hnot']
          have hadd := Finset.add_sum_erase T (fun x => x) hmem
          omega
        · simp only [Finset.mem_insert, not_or]
          exact ⟨hne, Finset.notMem_erase _ _⟩
      · rw [Finset.erase_insert hnot', Finset.insert_erase hmem]
  have hbal : ∀ v,
      ((oddFinsets n).filter (fun S => v ∈ S ∧ v + 2 * t ∉ S)).card + countIn n (v + 2 * t) =
      ((oddFinsets n).filter (fun S => v + 2 * t ∈ S ∧ v ∉ S)).card + countIn n v := by
    intro v
    have h1 : countIn n v =
        ((oddFinsets n).filter (fun S => v ∈ S ∧ v + 2 * t ∉ S)).card +
        ((oddFinsets n).filter (fun S => v ∈ S ∧ v + 2 * t ∈ S)).card := by
      unfold countIn
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext S; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro S h1 h2; simp only [Finset.mem_filter] at h1 h2; tauto
    have h2 : countIn n (v + 2 * t) =
        ((oddFinsets n).filter (fun S => v + 2 * t ∈ S ∧ v ∉ S)).card +
        ((oddFinsets n).filter (fun S => v ∈ S ∧ v + 2 * t ∈ S)).card := by
      unfold countIn
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext S; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro S h1 h2; simp only [Finset.mem_filter] at h1 h2; tauto
    omega
  let N := n + 2 * t
  have hS1 := hT1_swap (n + 2 * t) N le_rfl
  have hS2 := hT1_swap n N (by omega)
  have hsum_bal :
      T1 t (n + 2 * t) + ∑ v ∈ (Finset.range (N + 1)).filter Odd, countIn n (v + 2 * t) =
      T1 t n + ∑ v ∈ (Finset.range (N + 1)).filter Odd, countIn n v := by
    rw [hS1, hS2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [hshift v (Finset.mem_filter.mp hv).2]
    exact hbal v
  have hcount_zero : ∀ u, n < u → countIn n u = 0 := by
    intro u hu
    unfold countIn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS huS
    have hle : u ≤ ∑ x ∈ S, x := Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) huS
    have hsum := (mem_oddFinsets.mp hS).2
    omega
  have htele :
      (∑ v ∈ (Finset.range (N + 1)).filter Odd, countIn n v) =
      (∑ r ∈ (Finset.range (2 * t)).filter Odd, countIn n r) +
      (∑ v ∈ (Finset.range (N + 1)).filter Odd, countIn n (v + 2 * t)) := by
    have hsplit : (Finset.range (N + 1)).filter Odd =
        (Finset.range (2 * t)).filter Odd ∪
        ((Finset.range (n + 1)).filter Odd).image (fun v => v + 2 * t) := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨huN, hodd⟩
        by_cases hlt : u < 2 * t
        · left; exact ⟨hlt, hodd⟩
        · right
          refine ⟨u - 2 * t, ⟨by omega, ?_⟩, by omega⟩
          obtain ⟨a, ha⟩ := hodd
          exact ⟨a - t, by omega⟩
      · rintro (⟨hlt, hodd⟩ | ⟨v, ⟨hvn, hodd⟩, rfl⟩)
        · exact ⟨by omega, hodd⟩
        · refine ⟨by omega, ?_⟩
          obtain ⟨a, ha⟩ := hodd
          exact ⟨a + t, by omega⟩
    have hdisj : Disjoint ((Finset.range (2 * t)).filter Odd)
        (((Finset.range (n + 1)).filter Odd).image (fun v => v + 2 * t)) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at h1 h2
      rcases h2 with ⟨v, _, rfl⟩
      omega
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => by omega)]
    congr 1
    refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.range_mono (show n + 1 ≤ N + 1 by omega))) ?_
    intro v hv hnot
    simp only [Finset.mem_filter, Finset.mem_range] at hv hnot
    have hvn : n < v := by
      by_contra hle
      exact hnot ⟨by omega, hv.2⟩
    exact hcount_zero (v + 2 * t) (by omega)
  rw [htele] at hsum_bal
  omega

lemma pair_step_distinct {t n r s : ℕ} (hrs : r + s = 2 * t) (hne : r ≠ s)
    (hr : Odd r) (hs : Odd s) :
    ((oddFinsets (n + 2 * t)).filter (fun S => r ∈ S ∧ s ∈ S)).card +
      countIn n r + countIn n s =
    scOdd n + ((oddFinsets n).filter (fun S => r ∈ S ∧ s ∈ S)).card := by
  have hbij :
      ((oddFinsets (n + 2 * t)).filter (fun S => r ∈ S ∧ s ∈ S)).card =
      ((oddFinsets n).filter (fun S => r ∉ S ∧ s ∉ S)).card := by
    refine Finset.card_bij (fun S _ => (S.erase r).erase s) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, mem_oddFinsets] at hS ⊢
      rcases hS with ⟨⟨hodd, hsum⟩, hrS, hsS⟩
      have hsEr : s ∈ S.erase r := Finset.mem_erase.mpr ⟨hne.symm, hsS⟩
      refine ⟨⟨fun u hu => hodd u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)), ?_⟩,
        fun h => Finset.notMem_erase r S (Finset.mem_of_mem_erase h), Finset.notMem_erase s _⟩
      have h1 := Finset.add_sum_erase S (fun x => x) hrS
      have h2 := Finset.add_sum_erase (S.erase r) (fun x => x) hsEr
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      have hs1 : s ∈ S₁.erase r := Finset.mem_erase.mpr ⟨hne.symm, hS₁.2.2⟩
      have hs2 : s ∈ S₂.erase r := Finset.mem_erase.mpr ⟨hne.symm, hS₂.2.2⟩
      have h1 : S₁.erase r = S₂.erase r := by
        rw [← Finset.insert_erase hs1, ← Finset.insert_erase hs2, heq]
      rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, h1]
    · intro T hT
      simp only [Finset.mem_filter, mem_oddFinsets] at hT
      rcases hT with ⟨⟨hodd, hsum⟩, hrT, hsT⟩
      have hs_ins : s ∉ insert r T := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hne.symm, hsT⟩
      refine ⟨insert s (insert r T), ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_oddFinsets]
        refine ⟨⟨?_, ?_⟩, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          Finset.mem_insert_self _ _⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu1
          · exact hs
          · rcases Finset.mem_insert.mp hu1 with rfl | hu2
            · exact hr
            · exact hodd u hu2
        · rw [Finset.sum_insert hs_ins, Finset.sum_insert hrT]
          omega
      · ext u
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hus, hur, rfl | rfl | huT⟩ <;> tauto
        · intro huT
          exact ⟨fun h => hsT (h ▸ huT), fun h => hrT (h ▸ huT), Or.inr (Or.inr huT)⟩
  rw [hbij]
  have h1 : (oddFinsets n).card = ((oddFinsets n).filter (fun S => r ∉ S ∧ s ∉ S)).card +
      ((oddFinsets n).filter (fun S => r ∈ S ∨ s ∈ S)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext S; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro S h1 h2; simp only [Finset.mem_filter] at h1 h2; tauto
  have h2 : ((oddFinsets n).filter (fun S => r ∈ S ∨ s ∈ S)).card +
      ((oddFinsets n).filter (fun S => r ∈ S ∧ s ∈ S)).card =
      ((oddFinsets n).filter (fun S => r ∈ S)).card + ((oddFinsets n).filter (fun S => s ∈ S)).card := by
    have hu : (oddFinsets n).filter (fun S => r ∈ S ∨ s ∈ S) =
        (oddFinsets n).filter (fun S => r ∈ S) ∪ (oddFinsets n).filter (fun S => s ∈ S) := by
      ext S; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hi : (oddFinsets n).filter (fun S => r ∈ S ∧ s ∈ S) =
        (oddFinsets n).filter (fun S => r ∈ S) ∩ (oddFinsets n).filter (fun S => s ∈ S) := by
      ext S; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
    rw [hu, hi]
    exact Finset.card_union_add_card_inter _ _
  unfold scOdd countIn
  omega

lemma T2_eq_sum_pairs (t n : ℕ) :
    T2 t n = ∑ r ∈ (Finset.range (2 * t)).filter Odd,
      ((oddFinsets n).filter (fun S => r ∈ S ∧ 2 * t - r ∈ S)).card := by
  unfold T2
  have hinner : ∀ S ∈ oddFinsets n,
      (S.filter (fun u => u < 2 * t ∧ 2 * t - u ∈ S)).card =
      ∑ r ∈ (Finset.range (2 * t)).filter Odd, if r ∈ S ∧ 2 * t - r ∈ S then 1 else 0 := by
    intro S hS
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hrS, hlt, hsub⟩
      exact ⟨⟨hlt, (mem_oddFinsets.mp hS).1 r hrS⟩, hrS, hsub⟩
    · rintro ⟨⟨hlt, _⟩, hrS, hsub⟩
      exact ⟨hrS, hlt, hsub⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_boole, Nat.cast_id]

lemma card_range_two_mul_filter_odd (t : ℕ) :
    ((Finset.range (2 * t)).filter Odd).card = t := by
  have hbij : ((Finset.range (2 * t)).filter Odd) = (Finset.range t).image (fun k => 2 * k + 1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hlt, ⟨k, rfl⟩⟩; exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨by omega, ⟨k, rfl⟩⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]

lemma sum_odd_pair_involution (t : ℕ) (f : ℕ → ℕ) :
    ∑ r ∈ (Finset.range (2 * t)).filter Odd, f (2 * t - r) =
    ∑ r ∈ (Finset.range (2 * t)).filter Odd, f r := by
  refine Finset.sum_bij (fun r _ => 2 * t - r) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    rcases hr with ⟨hlt, ⟨k, rfl⟩⟩
    exact ⟨by omega, ⟨t - 1 - k, by omega⟩⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    omega
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    rcases hs with ⟨hlt, ⟨k, rfl⟩⟩
    exact ⟨2 * t - (2 * k + 1), Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ⟨t - 1 - k, by omega⟩⟩, by omega⟩

lemma aStar_even_step (m n : ℕ) (hm : 1 ≤ m) :
    OMA.S_arxiv_2303_16512.aStar (2 * m) (n + 4 * m) =
      OMA.S_arxiv_2303_16512.aStar (2 * m) n + 2 * m * scOdd n := by
  have h2m : 1 ≤ 2 * m := by omega
  rw [aStar_eq_two_T1_add_T2 h2m, aStar_eq_two_T1_add_T2 h2m]
  have h1 := T1_step (2 * m) n
  have h4 : 2 * (2 * m) = 4 * m := by ring
  rw [h4] at h1
  have h2 : T2 (2 * m) (n + 4 * m) +
      2 * ∑ r ∈ (Finset.range (4 * m)).filter Odd, countIn n r =
      2 * m * scOdd n + T2 (2 * m) n := by
    rw [T2_eq_sum_pairs (2 * m) (n + 4 * m), T2_eq_sum_pairs (2 * m) n, h4]
    have hsum_inv := sum_odd_pair_involution (2 * m) (countIn n)
    rw [h4] at hsum_inv
    have h2sum : 2 * ∑ r ∈ (Finset.range (4 * m)).filter Odd, countIn n r =
        ∑ r ∈ (Finset.range (4 * m)).filter Odd, (countIn n r + countIn n (4 * m - r)) := by
      rw [Finset.sum_add_distrib, hsum_inv, two_mul]
    rw [h2sum, ← Finset.sum_add_distrib]
    have hconst : 2 * m * scOdd n =
        ∑ _r ∈ (Finset.range (4 * m)).filter Odd, scOdd n := by
      rw [Finset.sum_const, smul_eq_mul, ← h4, card_range_two_mul_filter_odd]
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    rcases hr with ⟨hlt, ⟨k, rfl⟩⟩
    have hne : 2 * k + 1 ≠ 4 * m - (2 * k + 1) := by omega
    have hs : Odd (4 * m - (2 * k + 1)) := ⟨2 * m - 1 - k, by omega⟩
    have hp := pair_step_distinct (t := 2 * m) (n := n) (r := 2 * k + 1)
      (s := 4 * m - (2 * k + 1)) (by omega) hne ⟨k, rfl⟩ hs
    rw [h4] at hp
    omega
  omega

lemma aStar_even_of_lt {m n : ℕ} (hm : 1 ≤ m) (h : n < 4 * m) :
    OMA.S_arxiv_2303_16512.aStar (2 * m) n = 0 := by
  rw [aStar_eq_two_T1_add_T2 (by omega)]
  have hT1 : T1 (2 * m) n = 0 := by
    unfold T1
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu ⟨hgt, _⟩
    have hle : u ≤ ∑ x ∈ S, x := Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hu
    have hsum := (mem_oddFinsets.mp hS).2
    omega
  have hT2 : T2 (2 * m) n = 0 := by
    unfold T2
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu ⟨hlt, hsub⟩
    have hodd := (mem_oddFinsets.mp hS).1 u hu
    have hne : u ≠ 2 * (2 * m) - u := by obtain ⟨k, rfl⟩ := hodd; omega
    have hpair : ({u, 2 * (2 * m) - u} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => x) hpair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hne] at hle
    have hsum := (mem_oddFinsets.mp hS).2
    omega
  omega

/-- Part 2 of `H1` (AAOS 2024 Theorem 1.2(1)): exact even-hook convolution identity. -/
theorem aStar_even_conv (n m : ℕ) (hm : 1 ≤ m) :
    OMA.S_arxiv_2303_16512.aStar (2 * m) n =
      2 * m * ∑ j ∈ Finset.Icc 1 (n / (4 * m)),
        Nat.card {μ : YoungDiagram // μ.card = n - 4 * m * j ∧ μ.transpose = μ} := by
  simp_rw [card_sc_eq_scOdd]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 4 * m
    · have hdiv : n / (4 * m) = 0 := Nat.div_eq_of_lt hlt
      rw [hdiv, aStar_even_of_lt hm hlt]
      simp
    · set k := n - 4 * m
      have hn : n = k + 4 * m := by omega
      rw [hn, aStar_even_step m k hm, ih k (by omega)]
      have hdiv : (k + 4 * m) / (4 * m) = k / (4 * m) + 1 :=
        Nat.add_div_right k (by omega)
      rw [hdiv]
      set q := k / (4 * m)
      have hIcc : Finset.Icc 1 (q + 1) =
          insert 1 ((Finset.Icc 1 q).image (· + 1)) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hj : j = 1
          · left; exact hj
          · right; exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨j', ⟨h1, h2⟩, rfl⟩)
          · exact ⟨le_rfl, Nat.succ_le_succ (Nat.zero_le _)⟩
          · exact ⟨by omega, by omega⟩
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_image (fun a _ b _ h => by omega)]
      have h1 : k + 4 * m - 4 * m * 1 = k := by omega
      rw [h1]
      have hcongr : ∑ j ∈ Finset.Icc 1 q, scOdd (k + 4 * m - 4 * m * (j + 1)) =
          ∑ j ∈ Finset.Icc 1 q, scOdd (k - 4 * m * j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        rw [Nat.mul_add, mul_one]
        omega
      rw [hcongr]
      ring

lemma aStar_odd_step {t : ℕ} (ht : Odd t) (n : ℕ) :
    OMA.S_arxiv_2303_16512.aStar t (n + 2 * t) =
      OMA.S_arxiv_2303_16512.aStar t n + (t - 1) * scOdd n +
        countIn (n + 2 * t) t + countIn n t := by
  have ht1 : 1 ≤ t := by obtain ⟨k, rfl⟩ := ht; omega
  rw [aStar_eq_two_T1_add_T2 ht1, aStar_eq_two_T1_add_T2 ht1]
  have h1 := T1_step t n
  set R := (Finset.range (2 * t)).filter Odd
  have htR : t ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht⟩
  set R' := R.erase t
  have hR'_card : R'.card = t - 1 := by
    rw [Finset.card_erase_of_mem htR, card_range_two_mul_filter_odd]
  have hR_sum : ∀ f : ℕ → ℕ, ∑ r ∈ R, f r = f t + ∑ r ∈ R', f r :=
    fun f => (Finset.add_sum_erase R f htR).symm
  have hR'_inv : ∑ r ∈ R', countIn n (2 * t - r) = ∑ r ∈ R', countIn n r := by
    have hfull : ∑ r ∈ R, countIn n (2 * t - r) = ∑ r ∈ R, countIn n r :=
      sum_odd_pair_involution t (countIn n)
    have h1' := hR_sum (fun r => countIn n (2 * t - r))
    have h2' := hR_sum (countIn n)
    have hsub : 2 * t - t = t := by omega
    rw [hsub] at h1'
    omega
  have hT2_step' :
      T2 t (n + 2 * t) + countIn n t + 2 * ∑ r ∈ R', countIn n r =
      (t - 1) * scOdd n + T2 t n + countIn (n + 2 * t) t := by
    rw [T2_eq_sum_pairs t (n + 2 * t), T2_eq_sum_pairs t n,
      hR_sum (fun r => ((oddFinsets (n + 2 * t)).filter (fun S => r ∈ S ∧ 2 * t - r ∈ S)).card),
      hR_sum (fun r => ((oddFinsets n).filter (fun S => r ∈ S ∧ 2 * t - r ∈ S)).card)]
    have hself : ∀ k, ((oddFinsets k).filter (fun S => t ∈ S ∧ 2 * t - t ∈ S)).card = countIn k t := by
      intro k
      unfold countIn
      congr 1; ext S
      have hsub : 2 * t - t = t := by omega
      simp only [Finset.mem_filter, hsub, and_self]
    rw [hself (n + 2 * t), hself n]
    have h2sum : 2 * ∑ r ∈ R', countIn n r =
        ∑ r ∈ R', (countIn n r + countIn n (2 * t - r)) := by
      rw [Finset.sum_add_distrib, hR'_inv, two_mul]
    have hconst : (t - 1) * scOdd n = ∑ _r ∈ R', scOdd n := by
      rw [Finset.sum_const, smul_eq_mul, hR'_card]
    have hsum_eq :
        (∑ r ∈ R', ((oddFinsets (n + 2 * t)).filter (fun S => r ∈ S ∧ 2 * t - r ∈ S)).card) +
        (∑ r ∈ R', (countIn n r + countIn n (2 * t - r))) =
        (∑ _r ∈ R', scOdd n) +
        (∑ r ∈ R', ((oddFinsets n).filter (fun S => r ∈ S ∧ 2 * t - r ∈ S)).card) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hne : r ≠ t := (Finset.mem_erase.mp hr).1
      have hrR := Finset.mem_filter.mp (Finset.mem_erase.mp hr).2
      have hlt : r < 2 * t := Finset.mem_range.mp hrR.1
      have hrodd : Odd r := hrR.2
      have hsodd : Odd (2 * t - r) := by
        obtain ⟨a, rfl⟩ := ht
        obtain ⟨b, rfl⟩ := hrodd
        exact ⟨2 * a - b, by omega⟩
      have hp := pair_step_distinct (t := t) (n := n) (r := r) (s := 2 * t - r)
        (by omega) (by omega) hrodd hsodd
      omega
    rw [h2sum, hconst]
    omega
  have hR_count := hR_sum (countIn n)
  omega

lemma aStar_odd_of_lt {t n : ℕ} (ht : Odd t) (h : n < 2 * t) :
    OMA.S_arxiv_2303_16512.aStar t n = countIn n t := by
  have ht1 : 1 ≤ t := by obtain ⟨k, rfl⟩ := ht; omega
  rw [aStar_eq_two_T1_add_T2 ht1]
  have hT1 : T1 t n = 0 := by
    unfold T1
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu ⟨hgt, _⟩
    have hle : u ≤ ∑ x ∈ S, x := Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hu
    have hsum := (mem_oddFinsets.mp hS).2
    omega
  have hT2 : T2 t n = countIn n t := by
    rw [T2_eq_sum_pairs]
    set R := (Finset.range (2 * t)).filter Odd
    have htR : t ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht⟩
    rw [← Finset.add_sum_erase _ _ htR]
    have hzero : ∑ r ∈ R.erase t,
        ((oddFinsets n).filter (fun S => r ∈ S ∧ 2 * t - r ∈ S)).card = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hne : r ≠ t := (Finset.mem_erase.mp hr).1
      have hlt : r < 2 * t := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).1
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS ⟨hrS, hsS⟩
      have hne' : r ≠ 2 * t - r := by omega
      have hpair : ({r, 2 * t - r} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => x) hpair (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair hne'] at hle
      have hsum := (mem_oddFinsets.mp hS).2
      omega
    rw [hzero, add_zero]
    unfold countIn
    congr 1; ext S
    have hsub : 2 * t - t = t := by omega
    simp only [Finset.mem_filter, hsub, and_self]
  omega

/-- Exact positive convolution formula for odd `t`. -/
theorem aStar_odd_conv {t : ℕ} (ht : Odd t) (n : ℕ) :
    OMA.S_arxiv_2303_16512.aStar t n =
      (t - 1) * (∑ j ∈ Finset.Icc 1 (n / (2 * t)), scOdd (n - 2 * t * j)) +
        countIn n t +
        2 * ∑ j ∈ Finset.Icc 1 (n / (2 * t)), countIn (n - 2 * t * j) t := by
  have ht1 : 1 ≤ t := by obtain ⟨k, rfl⟩ := ht; omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 2 * t
    · have hdiv : n / (2 * t) = 0 := Nat.div_eq_of_lt hlt
      rw [hdiv, aStar_odd_of_lt ht hlt]
      simp
    · set k := n - 2 * t
      have hn : n = k + 2 * t := by omega
      rw [hn, aStar_odd_step ht k, ih k (by omega)]
      have hdiv : (k + 2 * t) / (2 * t) = k / (2 * t) + 1 :=
        Nat.add_div_right k (by omega)
      rw [hdiv]
      set q := k / (2 * t)
      have hIcc : Finset.Icc 1 (q + 1) =
          insert 1 ((Finset.Icc 1 q).image (· + 1)) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hj : j = 1
          · left; exact hj
          · right; exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨j', ⟨h1, h2⟩, rfl⟩)
          · exact ⟨le_rfl, Nat.succ_le_succ (Nat.zero_le _)⟩
          · exact ⟨by omega, by omega⟩
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_image (fun a _ b _ h => by omega),
        Finset.sum_insert (by simp), Finset.sum_image (fun a _ b _ h => by omega)]
      have h1 : k + 2 * t - 2 * t * 1 = k := by omega
      rw [h1]
      have hcongr1 : ∑ j ∈ Finset.Icc 1 q, scOdd (k + 2 * t - 2 * t * (j + 1)) =
          ∑ j ∈ Finset.Icc 1 q, scOdd (k - 2 * t * j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; rw [Nat.mul_add, mul_one]; omega
      have hcongr2 : ∑ j ∈ Finset.Icc 1 q, countIn (k + 2 * t - 2 * t * (j + 1)) t =
          ∑ j ∈ Finset.Icc 1 q, countIn (k - 2 * t * j) t := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; rw [Nat.mul_add, mul_one]; omega
      rw [hcongr1, hcongr2]
      ring

/-!
## Module 2: Generating functions, Fourier coefficient integral, and modular self-duality
-/

/-- Generating function `F(q) = ∏_{k ≥ 0} (1 + q^(2k+1))` of self-conjugate partitions. -/
noncomputable def F (q : ℂ) : ℂ :=
  ∏' k : ℕ, (1 + q ^ (2 * k + 1))

/-- Generating function omitting indices in `E`. -/
noncomputable def FExcl (E : Finset ℕ) (q : ℂ) : ℂ :=
  ∏' k : ℕ, if k ∈ E then (1 : ℂ) else (1 + q ^ (2 * k + 1))

lemma summable_norm_odd_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ => ‖q ^ (2 * k + 1)‖) := by
  have hq2 : ‖q‖ ^ 2 < 1 := by
    have h0 : 0 ≤ ‖q‖ := norm_nonneg q
    nlinarith
  have hgeom : Summable (fun k : ℕ => ‖q‖ * (‖q‖ ^ 2) ^ k) :=
    (summable_geometric_of_lt_one (sq_nonneg _) hq2).mul_left ‖q‖
  refine hgeom.congr fun k => ?_
  rw [norm_pow, pow_add, pow_one, pow_mul, mul_comm]

lemma multipliable_one_add_odd_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun k : ℕ => (1 : ℂ) + q ^ (2 * k + 1)) :=
  multipliable_one_add_of_summable (summable_norm_odd_pow hq)

lemma multipliable_FExcl (E : Finset ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun k : ℕ => if k ∈ E then (1 : ℂ) else 1 + q ^ (2 * k + 1)) := by
  have heq : (fun k : ℕ => if k ∈ E then (1 : ℂ) else 1 + q ^ (2 * k + 1)) =
      fun k => 1 + (if k ∈ E then (0 : ℂ) else q ^ (2 * k + 1)) := by
    ext k; split_ifs <;> simp
  rw [heq]
  apply multipliable_one_add_of_summable
  refine (summable_norm_odd_pow hq).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  split_ifs
  · simp [norm_nonneg]
  · exact le_rfl

lemma FExcl_mul_prod (E : Finset ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    FExcl E q * (∏ k ∈ E, (1 + q ^ (2 * k + 1))) = F q := by
  let g₁ : ℕ → ℂ := fun k => if k ∈ E then 1 else 1 + q ^ (2 * k + 1)
  let g₂ : ℕ → ℂ := fun k => if k ∈ E then 1 + q ^ (2 * k + 1) else 1
  have hm1 : Multipliable g₁ := multipliable_FExcl E hq
  have hsupp : Function.mulSupport g₂ ⊆ (E : Set ℕ) := by
    intro k hk
    rw [Finset.mem_coe]
    by_contra hnot
    exact hk (by simp [g₂, hnot])
  have hm2 : Multipliable g₂ := multipliable_of_ne_finset_one (s := E) (fun k hk => by simp [g₂, hk])
  have hp2 : ∏' k, g₂ k = ∏ k ∈ E, (1 + q ^ (2 * k + 1)) := by
    rw [tprod_eq_prod' hsupp]
    refine Finset.prod_congr rfl fun k hk => by simp [g₂, hk]
  have hmul : (∏' k, g₁ k) * (∏' k, g₂ k) = ∏' k, (g₁ k * g₂ k) := (hm1.tprod_mul hm2).symm
  have hfg : (fun k => g₁ k * g₂ k) = fun k => 1 + q ^ (2 * k + 1) := by
    ext k; dsimp only [g₁, g₂]; split_ifs <;> ring
  rw [← hp2]
  change (∏' k, g₁ k) * (∏' k, g₂ k) = F q
  rw [hmul, hfg]
  rfl

lemma scExcl_le_scOdd (E : Finset ℕ) (n : ℕ) : scExcl E n ≤ scOdd n :=
  Finset.card_le_card (Finset.filter_subset _ _)

lemma summable_scExcl_mul_pow (E : Finset ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (scExcl E n : ℝ) * r ^ n) := by
  refine summable_of_sum_range_le (c := Real.exp (1 / (1 - r))) (fun n => by positivity) fun N => ?_
  calc
    ∑ n ∈ Finset.range N, (scExcl E n : ℝ) * r ^ n
        ≤ ∑ n ∈ Finset.range N, (scOdd n : ℝ) * r ^ n := by
          refine Finset.sum_le_sum fun n _ => ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast scExcl_le_scOdd E n) (pow_nonneg hr0 n)
    _ ≤ ∑ T ∈ (Finset.range N).powerset, ∏ k ∈ T, r ^ (2 * k + 1) := by
          -- Map each `S ∈ oddFinsets n` (for `n < N`) injectively to `{k < N | 2*k+1 ∈ S}`.
          have hsum_odd : ∑ n ∈ Finset.range N, (scOdd n : ℝ) * r ^ n =
              ∑ n ∈ Finset.range N, ∑ S ∈ oddFinsets n, r ^ (∑ u ∈ S, u) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            have hcongr : ∑ S ∈ oddFinsets n, r ^ (∑ u ∈ S, u) = ∑ _S ∈ oddFinsets n, r ^ n :=
              Finset.sum_congr rfl fun S hS => by rw [(mem_oddFinsets.mp hS).2]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul]
            rfl
          rw [hsum_odd, ← Finset.sum_biUnion]
          · let f : Finset ℕ → Finset ℕ := fun S => S.image (fun u => u / 2)
            have hinj : Set.InjOn f ((Finset.range N).biUnion oddFinsets : Set (Finset ℕ)) := by
              intro S₁ hS₁ S₂ hS₂ heq
              simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, mem_oddFinsets] at hS₁ hS₂
              rcases hS₁ with ⟨n₁, _, hodd₁, _⟩
              rcases hS₂ with ⟨n₂, _, hodd₂, _⟩
              ext u
              constructor
              · intro hu
                have hmem : u / 2 ∈ f S₂ := heq ▸ Finset.mem_image_of_mem _ hu
                obtain ⟨v, hv, hdiv⟩ := Finset.mem_image.mp hmem
                obtain ⟨a, rfl⟩ := hodd₁ u hu
                obtain ⟨b, rfl⟩ := hodd₂ v hv
                have : a = b := by omega
                subst this; exact hv
              · intro hu
                have hmem : u / 2 ∈ f S₁ := heq.symm ▸ Finset.mem_image_of_mem _ hu
                obtain ⟨v, hv, hdiv⟩ := Finset.mem_image.mp hmem
                obtain ⟨a, rfl⟩ := hodd₂ u hu
                obtain ⟨b, rfl⟩ := hodd₁ v hv
                have : a = b := by omega
                subst this; exact hv
            have hsub : ((Finset.range N).biUnion oddFinsets).image f ⊆ (Finset.range N).powerset := by
              intro T hT
              obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
              simp only [Finset.mem_biUnion, Finset.mem_range, mem_oddFinsets] at hS
              rcases hS with ⟨n, hn, hodd, hsum⟩
              rw [Finset.mem_powerset]
              intro k hk
              obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hk
              have hle : u ≤ ∑ x ∈ S, x := Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) huS
              rw [Finset.mem_range]
              omega
            have hterm : ∀ S ∈ (Finset.range N).biUnion oddFinsets,
                r ^ (∑ u ∈ S, u) = ∏ k ∈ f S, r ^ (2 * k + 1) := by
              intro S hS
              simp only [Finset.mem_biUnion, Finset.mem_range, mem_oddFinsets] at hS
              rcases hS with ⟨n, _, hodd, _⟩
              rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_image]
              · refine Finset.prod_congr rfl fun u hu => ?_
                obtain ⟨a, rfl⟩ := hodd u hu
                congr 1; omega
              · intro u₁ hu₁ u₂ hu₂ heq
                obtain ⟨a, rfl⟩ := hodd u₁ hu₁
                obtain ⟨b, rfl⟩ := hodd u₂ hu₂
                dsimp only at heq
                omega
            rw [Finset.sum_congr rfl hterm, ← Finset.sum_image (f := fun T : Finset ℕ => ∏ k ∈ T, r ^ (2 * k + 1)) (fun a ha b hb h => hinj ha hb h)]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun T _ _ => Finset.prod_nonneg fun _ _ => pow_nonneg hr0 _)
          · intro n₁ _ n₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro S h1 h2
            exact hne ((mem_oddFinsets.mp h1).2.symm.trans (mem_oddFinsets.mp h2).2)
    _ = ∏ k ∈ Finset.range N, (1 + r ^ (2 * k + 1)) := by
          rw [Finset.prod_one_add]
    _ ≤ ∏ k ∈ Finset.range N, Real.exp (r ^ (2 * k + 1)) := by
          refine Finset.prod_le_prod (fun k _ => by positivity) fun k _ => ?_
          linarith [Real.add_one_le_exp (r ^ (2 * k + 1))]
    _ = Real.exp (∑ k ∈ Finset.range N, r ^ (2 * k + 1)) := by
          rw [Real.exp_sum]
    _ ≤ Real.exp (1 / (1 - r)) := by
          apply Real.exp_le_exp.mpr
          have hsub : (Finset.range N).image (fun k => 2 * k + 1) ⊆ Finset.range (2 * N) := by
            intro u hu
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
            rw [Finset.mem_range] at hk ⊢; omega
          calc
            ∑ k ∈ Finset.range N, r ^ (2 * k + 1)
                = ∑ u ∈ (Finset.range N).image (fun k => 2 * k + 1), r ^ u := by
                  rw [Finset.sum_image (fun a _ b _ h => by omega)]
            _ ≤ ∑ u ∈ Finset.range (2 * N), r ^ u :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hr0 _)
            _ ≤ ∑' u : ℕ, r ^ u :=
                  (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun _ _ => pow_nonneg hr0 _)
            _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
            _ = 1 / (1 - r) := by rw [one_div]

lemma FExcl_eq_tsum (E : Finset ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    FExcl E q = ∑' n : ℕ, (scExcl E n : ℂ) * q ^ n := by
  have hsum_norm : Summable (fun n : ℕ => ‖(scExcl E n : ℂ) * q ^ n‖) := by
    refine (summable_scExcl_mul_pow E (norm_nonneg q) hq).congr fun n => ?_
    rw [norm_mul, Complex.norm_natCast, norm_pow]
  have hsum_c : Summable (fun n : ℕ => (scExcl E n : ℂ) * q ^ n) := hsum_norm.of_norm
  -- Compare partial products `P N` with partial sums `∑ n < 2 * N, scExcl E n * q^n`.
  let P : ℕ → ℂ := fun N => ∏ k ∈ Finset.range N, if k ∈ E then (1 : ℂ) else 1 + q ^ (2 * k + 1)
  have hP_tendsto : Tendsto P atTop (𝓝 (FExcl E q)) :=
    (multipliable_FExcl E hq).hasProd.tendsto_prod_nat
  have hS_tendsto : Tendsto (fun N => ∑ n ∈ Finset.range (2 * N), (scExcl E n : ℂ) * q ^ n)
      atTop (𝓝 (∑' n : ℕ, (scExcl E n : ℂ) * q ^ n)) :=
    hsum_c.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega)
      (fun b => ⟨b, by omega⟩))
  have hdiff_zero : Tendsto (fun N => P N - ∑ n ∈ Finset.range (2 * N), (scExcl E n : ℂ) * q ^ n)
      atTop (𝓝 0) := by
    have htail : Tendsto (fun N : ℕ => ∑' m : ℕ, (scExcl E (m + 2 * N) : ℝ) * ‖q‖ ^ (m + 2 * N))
        atTop (𝓝 0) :=
      (tendsto_sum_nat_add (fun n => (scExcl E n : ℝ) * ‖q‖ ^ n)).comp
        (tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun b => ⟨b, by omega⟩))
    refine squeeze_zero_norm (a := fun N => ∑' m : ℕ, (scExcl E (m + 2 * N) : ℝ) * ‖q‖ ^ (m + 2 * N))
      ?_ htail
    intro N
    -- Expand `P N` as a sum over subsets of `(Finset.range N).filter (· ∉ E)`.
    have hP_exp : P N = ∑ T ∈ ((Finset.range N).filter (· ∉ E)).powerset,
        q ^ (∑ k ∈ T, (2 * k + 1)) := by
      have h1 : P N = ∏ k ∈ (Finset.range N).filter (· ∉ E), (1 + q ^ (2 * k + 1)) := by
        dsimp only [P]
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range N) (fun k => k ∉ E)]
        have h1a : ∏ k ∈ (Finset.range N).filter (· ∉ E), (if k ∈ E then (1 : ℂ) else 1 + q ^ (2 * k + 1)) =
            ∏ k ∈ (Finset.range N).filter (· ∉ E), (1 + q ^ (2 * k + 1)) :=
          Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_filter.mp hk).2]
        have h1b : ∏ k ∈ (Finset.range N).filter (fun k => ¬ k ∉ E),
            (if k ∈ E then (1 : ℂ) else 1 + q ^ (2 * k + 1)) = 1 :=
          Finset.prod_eq_one fun k hk => by simp [not_not.mp (Finset.mem_filter.mp hk).2]
        rw [h1a, h1b, mul_one]
      rw [h1, Finset.prod_one_add]
      refine Finset.sum_congr rfl fun T _ => Finset.prod_pow_eq_pow_sum _ _ _
    -- Map `T ↦ T.image (fun k => 2*k+1)` to a subset of odd-part sets.
    let img : Finset ℕ → Finset ℕ := fun T => T.image (fun k => 2 * k + 1)
    set A := (((Finset.range N).filter (· ∉ E)).powerset).image img
    have hA_eq : P N = ∑ S ∈ A, q ^ (∑ u ∈ S, u) := by
      rw [hP_exp, Finset.sum_image (f := fun S : Finset ℕ => q ^ (∑ u ∈ S, u)) (g := img)]
      · refine Finset.sum_congr rfl fun T _ => ?_
        congr 1
        exact (Finset.sum_image (f := fun x : ℕ => x) (fun a _ b _ h => by omega)).symm
      · intro T₁ _ T₂ _ heq
        ext k
        have h1 : 2 * k + 1 ∈ img T₁ ↔ 2 * k + 1 ∈ img T₂ := by rw [heq]
        simp only [img, Finset.mem_image] at h1
        constructor
        · intro hk
          obtain ⟨k', hk', hkk⟩ := h1.mp ⟨k, hk, rfl⟩
          have hkeq : k' = k := by omega
          rw [← hkeq]
          exact hk'
        · intro hk
          obtain ⟨k', hk', hkk⟩ := h1.mpr ⟨k, hk, rfl⟩
          have hkeq : k' = k := by omega
          rw [← hkeq]
          exact hk'
    have hmemA : ∀ S, S ∈ A ↔ (∀ u ∈ S, Odd u) ∧ (∀ u ∈ S, u < 2 * N) ∧ (∀ k ∈ E, 2 * k + 1 ∉ S) := by
      intro S
      simp only [A, Finset.mem_image, Finset.mem_powerset, Finset.subset_iff, Finset.mem_filter,
        Finset.mem_range, img]
      constructor
      · rintro ⟨T, hT, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · intro u hu; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu; exact ⟨k, rfl⟩
        · intro u hu; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu; have := (hT hk).1; omega
        · intro k hk hmem
          obtain ⟨k', hk', heq⟩ := Finset.mem_image.mp hmem
          have : k' = k := by omega
          subst this; exact (hT hk').2 hk
      · rintro ⟨hodd, hlt, hexcl⟩
        refine ⟨S.image (· / 2), ?_, ?_⟩
        · intro k hk
          obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hk
          obtain ⟨a, rfl⟩ := hodd u huS
          have h1 : 2 * a + 1 < 2 * N := hlt _ huS
          have hdiv : (2 * a + 1) / 2 = a := by omega
          rw [hdiv]
          exact ⟨by omega, fun haE => hexcl a haE huS⟩
        · ext u
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨k, ⟨v, hvS, rfl⟩, rfl⟩
            obtain ⟨a, rfl⟩ := hodd v hvS
            have : 2 * ((2 * a + 1) / 2) + 1 = 2 * a + 1 := by omega
            rw [this]; exact hvS
          · intro huS
            obtain ⟨a, rfl⟩ := hodd u huS
            refine ⟨(2 * a + 1) / 2, ⟨2 * a + 1, huS, rfl⟩, ?_⟩
            omega
    -- Split `A` into `sum < 2 * N` (equals the partial sum!) and `sum ≥ 2 * N`.
    have hsplitA : P N =
        (∑ S ∈ A.filter (fun S => (∑ u ∈ S, u) < 2 * N), q ^ (∑ u ∈ S, u)) +
        (∑ S ∈ A.filter (fun S => 2 * N ≤ ∑ u ∈ S, u), q ^ (∑ u ∈ S, u)) := by
      rw [hA_eq, ← Finset.sum_union]
      · congr 1; ext S; simp only [Finset.mem_union, Finset.mem_filter]
        by_cases hlt : (∑ u ∈ S, u) < 2 * N
        · have hnot : ¬ (2 * N ≤ ∑ u ∈ S, u) := by omega
          simp [hlt, hnot]
        · have hge : 2 * N ≤ ∑ u ∈ S, u := by omega
          simp [hlt, hge]
      · rw [Finset.disjoint_left]; intro S h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    have hlow : (∑ S ∈ A.filter (fun S => (∑ u ∈ S, u) < 2 * N), q ^ (∑ u ∈ S, u)) =
        ∑ n ∈ Finset.range (2 * N), (scExcl E n : ℂ) * q ^ n := by
      have hbi : A.filter (fun S => (∑ u ∈ S, u) < 2 * N) =
          (Finset.range (2 * N)).biUnion (fun n => (oddFinsets n).filter (fun S => ∀ k ∈ E, 2 * k + 1 ∉ S)) := by
        ext S
        simp only [Finset.mem_filter, hmemA, Finset.mem_biUnion, Finset.mem_range, mem_oddFinsets]
        constructor
        · rintro ⟨⟨hodd, _, hexcl⟩, hsumlt⟩
          exact ⟨∑ u ∈ S, u, hsumlt, ⟨hodd, rfl⟩, hexcl⟩
        · rintro ⟨n, hn, ⟨hodd, hsum⟩, hexcl⟩
          refine ⟨⟨hodd, ?_, hexcl⟩, by omega⟩
          intro u hu
          have hle : u ≤ ∑ x ∈ S, x := Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hu
          omega
      rw [hbi, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun n _ => ?_
        have hcongr : ∑ S ∈ (oddFinsets n).filter (fun S => ∀ k ∈ E, 2 * k + 1 ∉ S), q ^ (∑ u ∈ S, u) =
            ∑ _S ∈ (oddFinsets n).filter (fun S => ∀ k ∈ E, 2 * k + 1 ∉ S), q ^ n :=
          Finset.sum_congr rfl fun S hS => by rw [(mem_oddFinsets.mp (Finset.mem_filter.mp hS).1).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        rfl
      · intro n₁ _ n₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro S h1 h2
        exact hne ((mem_oddFinsets.mp (Finset.mem_filter.mp h1).1).2.symm.trans
          (mem_oddFinsets.mp (Finset.mem_filter.mp h2).1).2)
    rw [hsplitA, hlow, add_sub_cancel_left]
    -- Bound the tail `∑ S ∈ A.filter (2*N ≤ sum), q^(sum S)`.
    set M := (A.sup (fun S => ∑ u ∈ S, u)) + 1
    have hhi_sub : A.filter (fun S => 2 * N ≤ ∑ u ∈ S, u) ⊆
        (Finset.Ico (2 * N) M).biUnion (fun n => (oddFinsets n).filter (fun S => ∀ k ∈ E, 2 * k + 1 ∉ S)) := by
      intro S hS
      simp only [Finset.mem_filter] at hS
      have hSA := (hmemA S).mp hS.1
      simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, mem_oddFinsets]
      refine ⟨∑ u ∈ S, u, ⟨hS.2, ?_⟩, ⟨hSA.1, rfl⟩, hSA.2.2⟩
      have hle : (∑ u ∈ S, u) ≤ A.sup (fun S => ∑ u ∈ S, u) := Finset.le_sup (f := fun S => ∑ u ∈ S, u) hS.1
      omega
    calc
      ‖∑ S ∈ A.filter (fun S => 2 * N ≤ ∑ u ∈ S, u), q ^ (∑ u ∈ S, u)‖
          ≤ ∑ S ∈ A.filter (fun S => 2 * N ≤ ∑ u ∈ S, u), ‖q‖ ^ (∑ u ∈ S, u) := by
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun S _ => norm_pow q _
      _ ≤ ∑ S ∈ (Finset.Ico (2 * N) M).biUnion
            (fun n => (oddFinsets n).filter (fun S => ∀ k ∈ E, 2 * k + 1 ∉ S)), ‖q‖ ^ (∑ u ∈ S, u) :=
            Finset.sum_le_sum_of_subset_of_nonneg hhi_sub (fun _ _ _ => pow_nonneg (norm_nonneg q) _)
      _ = ∑ n ∈ Finset.Ico (2 * N) M, (scExcl E n : ℝ) * ‖q‖ ^ n := by
            rw [Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun n _ => ?_
              have hcongr : ∑ S ∈ (oddFinsets n).filter (fun S => ∀ k ∈ E, 2 * k + 1 ∉ S), ‖q‖ ^ (∑ u ∈ S, u) =
                  ∑ _S ∈ (oddFinsets n).filter (fun S => ∀ k ∈ E, 2 * k + 1 ∉ S), ‖q‖ ^ n :=
                Finset.sum_congr rfl fun S hS => by rw [(mem_oddFinsets.mp (Finset.mem_filter.mp hS).1).2]
              rw [hcongr, Finset.sum_const, nsmul_eq_mul]
              rfl
            · intro n₁ _ n₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro S h1 h2
              exact hne ((mem_oddFinsets.mp (Finset.mem_filter.mp h1).1).2.symm.trans
                (mem_oddFinsets.mp (Finset.mem_filter.mp h2).1).2)
      _ = ∑ m ∈ Finset.range (M - 2 * N), (scExcl E (m + 2 * N) : ℝ) * ‖q‖ ^ (m + 2 * N) := by
            refine Finset.sum_bij (fun n _ => n - 2 * N) ?_ ?_ ?_ ?_
            · intro n hn; simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega
            · intro n₁ hn₁ n₂ hn₂ heq; simp only [Finset.mem_Ico] at hn₁ hn₂; omega
            · intro m hm; simp only [Finset.mem_range] at hm
              exact ⟨m + 2 * N, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro n hn; simp only [Finset.mem_Ico] at hn
              have hsub : n - 2 * N + 2 * N = n := by omega
              rw [hsub]
      _ ≤ ∑' m : ℕ, (scExcl E (m + 2 * N) : ℝ) * ‖q‖ ^ (m + 2 * N) := by
            have hs : Summable (fun m : ℕ => (scExcl E (m + 2 * N) : ℝ) * ‖q‖ ^ (m + 2 * N)) :=
              (summable_scExcl_mul_pow E (norm_nonneg q) hq).comp_injective (fun a b h => by omega)
            exact hs.sum_le_tsum _ (fun _ _ => by positivity)
  have hdiff_lim : Tendsto (fun N => P N - ∑ n ∈ Finset.range (2 * N), (scExcl E n : ℂ) * q ^ n)
      atTop (𝓝 (FExcl E q - ∑' n : ℕ, (scExcl E n : ℂ) * q ^ n)) :=
    hP_tendsto.sub hS_tendsto
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hdiff_zero)

lemma integral_cexp_int_mul_I (k : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul]
    push_cast
    ring
  · rw [if_neg hk]
    have hne : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let G : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) / (Complex.I * (k : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt G (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => Complex.I * (k : ℂ) * (x : ℂ)) (Complex.I * (k : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (k : ℂ))
      have h2 := (h1.cexp).div_const (Complex.I * (k : ℂ))
      simpa [G, mul_div_cancel_right₀ _ hne] using h2
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) volume (-Real.pi) Real.pi :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [G]
    have hper : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : Complex.I * (k : ℂ) * (Real.pi : ℂ) =
          Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

/-- Fourier integral representation of `scExcl E n` for any `x > 0`. -/
lemma scExcl_eq_fourier_integral (E : Finset ℕ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (scExcl E n : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ θ in (-Real.pi)..Real.pi,
          FExcl E (Complex.exp (-(x : ℂ) + Complex.I * (θ : ℂ))) *
            Complex.exp ((n : ℂ) * ((x : ℂ) - Complex.I * (θ : ℂ))) := by
  have hpi : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  have hr0 : 0 ≤ Real.exp (-x) := le_of_lt (Real.exp_pos _)
  have hr1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnorm_q : ∀ θ : ℝ, ‖Complex.exp (-(x : ℂ) + Complex.I * (θ : ℂ))‖ = Real.exp (-x) := by
    intro θ
    rw [Complex.norm_exp]
    simp
  have hterm_eq : ∀ θ : ℝ,
      FExcl E (Complex.exp (-(x : ℂ) + Complex.I * (θ : ℂ))) *
          Complex.exp ((n : ℂ) * ((x : ℂ) - Complex.I * (θ : ℂ))) =
      ∑' m : ℕ,
        ((scExcl E m : ℂ) * Complex.exp (((n : ℂ) - (m : ℂ)) * (x : ℂ))) *
          Complex.exp (Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
    intro θ
    rw [FExcl_eq_tsum E (by rw [hnorm_q θ]; exact hr1), ← tsum_mul_right]
    refine tsum_congr fun m => ?_
    rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hterm_eq]
  rw [intervalIntegral.integral_of_le hpi]
  let f : ℕ → ℝ → ℂ := fun m θ =>
    ((scExcl E m : ℂ) * Complex.exp (((n : ℂ) - (m : ℂ)) * (x : ℂ))) *
      Complex.exp (Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ))
  have hmeas : ∀ m, AEStronglyMeasurable (f m) (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := fun m =>
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  have hnorm_f : ∀ m θ, ‖f m θ‖ = ((scExcl E m : ℝ) * Real.exp (-x) ^ m) * Real.exp (n * x) := by
    intro m θ
    dsimp only [f]
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (((n : ℂ) - (m : ℂ)) * (x : ℂ)).re = (n : ℝ) * x + (m : ℝ) * (-x) := by
      simp; ring
    have hre2 : (Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)).re = 0 := by
      simp
    rw [hre1, hre2, Real.exp_zero, mul_one, Real.exp_add, ← Real.exp_nat_mul]
    ring
  have hsum_int : (∑' m : ℕ, ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, ‖f m θ‖ₑ) ≠ ⊤ := by
    have hconst : ∀ m, ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, ‖f m θ‖ₑ =
        ENNReal.ofReal (((scExcl E m : ℝ) * Real.exp (-x) ^ m) * Real.exp (n * x)) *
          ENNReal.ofReal (2 * Real.pi) := by
      intro m
      have hfn : (fun θ => ‖f m θ‖ₑ) = fun _ => ENNReal.ofReal (((scExcl E m : ℝ) * Real.exp (-x) ^ m) * Real.exp (n * x)) := by
        ext θ; rw [← ofReal_norm, hnorm_f m θ]
      rw [hfn, setLIntegral_const, Real.volume_Ioc]
      congr 2; ring
    simp_rw [hconst]
    rw [ENNReal.tsum_mul_right]
    have hs : Summable (fun m : ℕ => ((scExcl E m : ℝ) * Real.exp (-x) ^ m) * Real.exp (n * x)) :=
      (summable_scExcl_mul_pow E hr0 hr1).mul_right _
    have hfin1 : (∑' m : ℕ, ENNReal.ofReal (((scExcl E m : ℝ) * Real.exp (-x) ^ m) * Real.exp (n * x))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hs]
      exact ENNReal.ofReal_ne_top
    exact ENNReal.mul_ne_top hfin1 ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum hmeas hsum_int]
  have heval : ∀ m : ℕ, ∫ θ in Set.Ioc (-Real.pi) Real.pi, f m θ =
      if m = n then (scExcl E n : ℂ) * (2 * (Real.pi : ℂ)) else 0 := by
    intro m
    rw [← intervalIntegral.integral_of_le hpi]
    dsimp only [f]
    rw [intervalIntegral.integral_const_mul, integral_cexp_int_mul_I]
    by_cases hmn : m = n
    · subst hmn
      simp
    · have hne : ((m : ℤ) - (n : ℤ)) ≠ 0 := by omega
      simp [hne, hmn]
  simp_rw [heval]
  rw [tsum_ite_eq]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))
  field_simp [h2pi]

/-! ### Modular self-duality of `F(exp(-w))` via Dedekind `eta` -/

lemma multipliable_one_sub_pow_mul (a : ℕ) (ha : 1 ≤ a) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun n : ℕ => (1 : ℂ) - q ^ (a * (n + 1))) := by
  have heq : (fun n : ℕ => (1 : ℂ) - q ^ (a * (n + 1))) = fun n => 1 + (-q ^ (a * (n + 1))) := by
    ext n; ring
  rw [heq]
  apply multipliable_one_add_of_summable
  have hqa : ‖q‖ ^ a < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hgeom : Summable (fun n : ℕ => ‖q‖ ^ a * (‖q‖ ^ a) ^ n) :=
    (summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) a) hqa).mul_left _
  refine hgeom.congr fun n => ?_
  rw [norm_neg, norm_pow, mul_add, mul_one, pow_add, pow_mul, mul_comm]

lemma multipliable_one_sub_odd_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun k : ℕ => (1 : ℂ) - q ^ (2 * k + 1)) := by
  have heq : (fun k : ℕ => (1 : ℂ) - q ^ (2 * k + 1)) = fun k => 1 + (-q ^ (2 * k + 1)) := by
    ext k; ring
  rw [heq]
  apply multipliable_one_add_of_summable
  exact (summable_norm_odd_pow hq).congr fun k => by rw [norm_neg]

lemma tprod_one_sub_split_even_odd {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, ((1 : ℂ) - q ^ (n + 1))) =
      (∏' k : ℕ, ((1 : ℂ) - q ^ (2 * k + 1))) * (∏' k : ℕ, ((1 : ℂ) - q ^ (2 * (k + 1)))) := by
  have he : Multipliable (fun k : ℕ => (1 : ℂ) - q ^ (2 * k + 1)) := multipliable_one_sub_odd_pow hq
  have ho : Multipliable (fun k : ℕ => (1 : ℂ) - q ^ (2 * k + 1 + 1)) := by
    refine (multipliable_one_sub_pow_mul 2 (by omega) hq).congr fun k => ?_
    congr 2
  have h := tprod_even_mul_odd (f := fun n : ℕ => (1 : ℂ) - q ^ (n + 1)) he ho
  rw [← h]
  congr 1

lemma F_euler_prod {q : ℂ} (hq : ‖q‖ < 1) :
    F q * (∏' n : ℕ, ((1 : ℂ) - q ^ (n + 1))) * (∏' n : ℕ, ((1 : ℂ) - q ^ (4 * (n + 1)))) =
      (∏' n : ℕ, ((1 : ℂ) - q ^ (2 * (n + 1)))) ^ 2 := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hsplit1 := tprod_one_sub_split_even_odd hq
  have hsplit2 := tprod_one_sub_split_even_odd hq2
  have hm_add : Multipliable (fun k : ℕ => (1 : ℂ) + q ^ (2 * k + 1)) :=
    multipliable_one_add_odd_pow hq
  have hm_sub : Multipliable (fun k : ℕ => (1 : ℂ) - q ^ (2 * k + 1)) :=
    multipliable_one_sub_odd_pow hq
  have hdiff_sq : F q * (∏' k : ℕ, ((1 : ℂ) - q ^ (2 * k + 1))) =
      ∏' k : ℕ, ((1 : ℂ) - (q ^ 2) ^ (2 * k + 1)) := by
    unfold F
    rw [← hm_add.tprod_mul hm_sub]
    refine tprod_congr fun k => ?_
    rw [← pow_mul, mul_comm 2 (2 * k + 1), pow_mul]
    ring
  have hp2 : (∏' n : ℕ, ((1 : ℂ) - (q ^ 2) ^ (n + 1))) = ∏' n : ℕ, ((1 : ℂ) - q ^ (2 * (n + 1))) :=
    tprod_congr fun n => by rw [← pow_mul]
  have hp4 : (∏' k : ℕ, ((1 : ℂ) - (q ^ 2) ^ (2 * (k + 1)))) = ∏' k : ℕ, ((1 : ℂ) - q ^ (4 * (k + 1))) :=
    tprod_congr fun k => by rw [← pow_mul]; congr 2; ring
  rw [hp2, hp4] at hsplit2
  calc
    F q * (∏' n : ℕ, ((1 : ℂ) - q ^ (n + 1))) * (∏' n : ℕ, ((1 : ℂ) - q ^ (4 * (n + 1))))
        = (F q * (∏' k : ℕ, ((1 : ℂ) - q ^ (2 * k + 1)))) *
            (∏' n : ℕ, ((1 : ℂ) - q ^ (4 * (n + 1)))) *
            (∏' k : ℕ, ((1 : ℂ) - q ^ (2 * (k + 1)))) := by
          rw [hsplit1]; ring
    _ = ((∏' k : ℕ, ((1 : ℂ) - (q ^ 2) ^ (2 * k + 1))) *
            (∏' n : ℕ, ((1 : ℂ) - q ^ (4 * (n + 1))))) *
            (∏' k : ℕ, ((1 : ℂ) - q ^ (2 * (k + 1)))) := by
          rw [hdiff_sq]
    _ = (∏' n : ℕ, ((1 : ℂ) - q ^ (2 * (n + 1)))) * (∏' k : ℕ, ((1 : ℂ) - q ^ (2 * (k + 1)))) := by
          rw [← hsplit2]
    _ = (∏' n : ℕ, ((1 : ℂ) - q ^ (2 * (n + 1)))) ^ 2 := by ring

lemma eta_ratio_eq_exp_mul_F {w : ℂ} (hw : 0 < w.re) :
    let z : ℂ := Complex.I * w / (2 * (Real.pi : ℂ))
    ModularForm.eta (2 * z) ^ 2 / (ModularForm.eta z * ModularForm.eta (4 * z)) =
      Complex.exp (w / 24) * F (Complex.exp (-w)) := by
  intro z
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))
  have h2piz : 2 * (Real.pi : ℂ) * Complex.I * z = -w := by
    dsimp only [z]
    field_simp [hpi]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination w * hI2
  have hzim : 0 < z.im := by
    have hz_eq : z = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (Complex.I * w) := by
      dsimp only [z]; rw [div_eq_mul_inv, mul_comm]; push_cast; rfl
    rw [hz_eq, Complex.im_ofReal_mul]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
    exact mul_pos (inv_pos.mpr (by positivity)) hw
  have hz2im : 0 < (2 * z).im := by simp [hzim]
  have hz4im : 0 < (4 * z).im := by simp [hzim]
  have hne1 : ModularForm.eta z ≠ 0 := ModularForm.eta_ne_zero hzim
  have hne4 : ModularForm.eta (4 * z) ≠ 0 := ModularForm.eta_ne_zero hz4im
  have hq : ‖Complex.exp (-w)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have heta_eq : ∀ (a : ℕ), ModularForm.eta ((a : ℂ) * z) =
      Complex.exp (-(a : ℂ) * w / 24) * ∏' n : ℕ, ((1 : ℂ) - Complex.exp (-w) ^ (a * (n + 1))) := by
    intro a
    unfold ModularForm.eta Function.Periodic.qParam
    congr 1
    · congr 1
      have : 2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * z) = (a : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * z) := by ring
      rw [this, h2piz]; push_cast; ring
    · refine tprod_congr fun n => ?_
      rw [ModularForm.eta_q_eq_pow]
      have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * z) = (a : ℂ) * (-w) := by
        calc
          2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * z)
              = (a : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * z) := by ring
          _ = (a : ℂ) * (-w) := by rw [h2piz]
      rw [h1, Complex.exp_nat_mul, ← pow_mul]
  have he1 : ModularForm.eta z =
      Complex.exp (-w / 24) * ∏' n : ℕ, ((1 : ℂ) - Complex.exp (-w) ^ (n + 1)) := by
    simpa using heta_eq 1
  have he2 : ModularForm.eta (2 * z) =
      Complex.exp (-(2 : ℂ) * w / 24) * ∏' n : ℕ, ((1 : ℂ) - Complex.exp (-w) ^ (2 * (n + 1))) := by
    simpa using heta_eq 2
  have he4 : ModularForm.eta (4 * z) =
      Complex.exp (-(4 : ℂ) * w / 24) * ∏' n : ℕ, ((1 : ℂ) - Complex.exp (-w) ^ (4 * (n + 1))) := by
    simpa using heta_eq 4
  have hprod_ne : (∏' n : ℕ, ((1 : ℂ) - Complex.exp (-w) ^ (n + 1))) *
      (∏' n : ℕ, ((1 : ℂ) - Complex.exp (-w) ^ (4 * (n + 1)))) ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp h0 with h1 | h4
    · exact hne1 (by rw [he1, h1, mul_zero])
    · exact hne4 (by rw [he4, h4, mul_zero])
  have heuler := F_euler_prod hq
  rw [div_eq_iff (mul_ne_zero hne1 hne4)]
  rw [he1, he2, he4]
  calc
    (Complex.exp (-(2 : ℂ) * w / 24) * ∏' n : ℕ, ((1 : ℂ) - Complex.exp (-w) ^ (2 * (n + 1)))) ^ 2
        = Complex.exp (-(2 : ℂ) * w / 24) ^ 2 *
            (∏' n : ℕ, ((1 : ℂ) - Complex.exp (-w) ^ (2 * (n + 1)))) ^ 2 := by ring
    _ = Complex.exp (-(2 : ℂ) * w / 24) ^ 2 *
            (F (Complex.exp (-w)) * (∏' n : ℕ, ((1 : ℂ) - Complex.exp (-w) ^ (n + 1))) *
              (∏' n : ℕ, ((1 : ℂ) - Complex.exp (-w) ^ (4 * (n + 1))))) := by rw [← heuler]
    _ = Complex.exp (w / 24) * F (Complex.exp (-w)) *
          ((Complex.exp (-w / 24) * ∏' n : ℕ, ((1 : ℂ) - Complex.exp (-w) ^ (n + 1))) *
            (Complex.exp (-(4 : ℂ) * w / 24) * ∏' n : ℕ, ((1 : ℂ) - Complex.exp (-w) ^ (4 * (n + 1))))) := by
          have hexp : Complex.exp (-(2 : ℂ) * w / 24) ^ 2 =
              Complex.exp (w / 24) * Complex.exp (-w / 24) * Complex.exp (-(4 : ℂ) * w / 24) := by
            rw [sq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
            congr 1; ring
          rw [hexp]; ring

lemma csqrt_ratio_eq {z : ℂ} (hz : z ≠ 0) :
    Complex.sqrt (2 * z) ^ 2 = Complex.sqrt z * Complex.sqrt (4 * z) := by
  have hz2 : (2 : ℂ) * z ≠ 0 := mul_ne_zero two_ne_zero hz
  have hz4 : (4 : ℂ) * z ≠ 0 := mul_ne_zero (by norm_num) hz
  rw [_root_.sqrt_eq_exp hz2, _root_.sqrt_eq_exp hz, _root_.sqrt_eq_exp hz4]
  have hlog2 : Complex.log ((2 : ℝ) * z) = ((Real.log 2 : ℝ) : ℂ) + Complex.log z :=
    Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 2) hz
  have hlog4 : Complex.log ((4 : ℝ) * z) = ((Real.log 4 : ℝ) : ℂ) + Complex.log z :=
    Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 4) hz
  have hlog4_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [sq, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hlog2' : Complex.log (2 * z) = ((Real.log 2 : ℝ) : ℂ) + Complex.log z := by simpa using hlog2
  have hlog4' : Complex.log (4 * z) = ((Real.log 4 : ℝ) : ℂ) + Complex.log z := by simpa using hlog4
  rw [hlog2', hlog4', hlog4_eq]
  push_cast
  ring

/-- Exact modular self-duality of `F(exp(-w))` for all `w` with `Re w > 0`. -/
theorem F_modular_self_dual {w : ℂ} (hw : 0 < w.re) :
    F (Complex.exp (-w)) =
      Complex.exp (-w / 24 + (Real.pi : ℂ) ^ 2 / (24 * w)) *
        F (Complex.exp (-(Real.pi : ℂ) ^ 2 / w)) := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))
  let z : ℂ := Complex.I * w / (2 * (Real.pi : ℂ))
  let w' : ℂ := (Real.pi : ℂ) ^ 2 / w
  let z' : ℂ := Complex.I * w' / (2 * (Real.pi : ℂ))
  have hw' : 0 < w'.re := by
    dsimp only [w']
    have : ((Real.pi : ℂ) ^ 2 / w).re = Real.pi ^ 2 * (w.re / Complex.normSq w) := by
      rw [div_eq_mul_inv, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.inv_re]
    rw [this]
    exact mul_pos (sq_pos_of_pos Real.pi_pos) (div_pos hw (Complex.normSq_pos.mpr hw0))
  have hzim : 0 < z.im := by
    have hz_eq : z = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (Complex.I * w) := by
      dsimp only [z]; rw [div_eq_mul_inv, mul_comm]; push_cast; rfl
    rw [hz_eq, Complex.im_ofReal_mul]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
    exact mul_pos (inv_pos.mpr (by positivity)) hw
  have hz0 : z ≠ 0 := fun h => by rw [h] at hzim; simp at hzim
  have hz2im : 0 < (2 * z).im := by simp [hzim]
  have hz4im : 0 < (4 * z).im := by simp [hzim]
  have hS1 : ModularForm.eta (-1 / z) = (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt z * ModularForm.eta z) := by
    simpa using ModularForm.eta_comp_eq_csqrt_I_inv hzim
  have hS2 : ModularForm.eta (-1 / (2 * z)) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (2 * z) * ModularForm.eta (2 * z)) := by
    simpa using ModularForm.eta_comp_eq_csqrt_I_inv hz2im
  have hS4 : ModularForm.eta (-1 / (4 * z)) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (4 * z) * ModularForm.eta (4 * z)) := by
    simpa using ModularForm.eta_comp_eq_csqrt_I_inv hz4im
  have hmap1 : -1 / z = 4 * z' := by
    dsimp only [z, z', w']
    field_simp [hpi, hw0]
    rw [Complex.I_sq]; ring
  have hmap2 : -1 / (2 * z) = 2 * z' := by
    dsimp only [z, z', w']
    field_simp [hpi, hw0]
    rw [Complex.I_sq]
  have hmap4 : -1 / (4 * z) = z' := by
    dsimp only [z, z', w']
    field_simp [hpi, hw0]
    rw [Complex.I_sq]; ring
  have hratio_eq :
      ModularForm.eta (2 * z') ^ 2 / (ModularForm.eta z' * ModularForm.eta (4 * z')) =
      ModularForm.eta (2 * z) ^ 2 / (ModularForm.eta z * ModularForm.eta (4 * z)) := by
    rw [← hmap1, ← hmap2, ← hmap4, hS1, hS2, hS4]
    have hsqI : (Complex.sqrt Complex.I)⁻¹ ≠ 0 :=
      inv_ne_zero (by rw [_root_.sqrt_eq_exp Complex.I_ne_zero]; exact Complex.exp_ne_zero _)
    have hsqz : Complex.sqrt z ≠ 0 := by rw [_root_.sqrt_eq_exp hz0]; exact Complex.exp_ne_zero _
    have hsq4z : Complex.sqrt (4 * z) ≠ 0 := by
      rw [_root_.sqrt_eq_exp (mul_ne_zero (by norm_num) hz0)]; exact Complex.exp_ne_zero _
    have hne1 : ModularForm.eta z ≠ 0 := ModularForm.eta_ne_zero hzim
    have hne4 : ModularForm.eta (4 * z) ≠ 0 := ModularForm.eta_ne_zero hz4im
    have hsqrt := csqrt_ratio_eq hz0
    calc
      ((Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (2 * z) * ModularForm.eta (2 * z))) ^ 2 /
          (((Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (4 * z) * ModularForm.eta (4 * z))) *
            ((Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt z * ModularForm.eta z)))
          = ((Complex.sqrt Complex.I)⁻¹ ^ 2 * (Complex.sqrt (2 * z) ^ 2) * ModularForm.eta (2 * z) ^ 2) /
            ((Complex.sqrt Complex.I)⁻¹ ^ 2 * (Complex.sqrt z * Complex.sqrt (4 * z)) *
              (ModularForm.eta z * ModularForm.eta (4 * z))) := by ring
      _ = ((Complex.sqrt Complex.I)⁻¹ ^ 2 * (Complex.sqrt z * Complex.sqrt (4 * z)) *
            ModularForm.eta (2 * z) ^ 2) /
            ((Complex.sqrt Complex.I)⁻¹ ^ 2 * (Complex.sqrt z * Complex.sqrt (4 * z)) *
              (ModularForm.eta z * ModularForm.eta (4 * z))) := by rw [hsqrt]
      _ = ModularForm.eta (2 * z) ^ 2 / (ModularForm.eta z * ModularForm.eta (4 * z)) := by
            rw [mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero 2 hsqI) (mul_ne_zero hsqz hsq4z))]
  have h1 := eta_ratio_eq_exp_mul_F hw
  have h2 := eta_ratio_eq_exp_mul_F hw'
  have heq : Complex.exp (w / 24) * F (Complex.exp (-w)) =
      Complex.exp (w' / 24) * F (Complex.exp (-w')) := by
    rw [← h1, ← h2, hratio_eq]
  have hmul := congrArg (fun u => Complex.exp (-w / 24) * u) heq
  rw [← mul_assoc, ← Complex.exp_add, show -w / 24 + w / 24 = 0 by ring, Complex.exp_zero, one_mul,
    ← mul_assoc, ← Complex.exp_add] at hmul
  rw [hmul]
  congr 2
  · dsimp only [w']; ring
  · dsimp only [w']; ring

/-!
## Module 3: Saddle-point asymptotic `scExcl E n / S_fn n → 1 / 2 ^ E.card`
-/

/-- The Wright circle method main term `M(n)` from `H1`. -/
noncomputable def M_fn (n : ℕ) : ℝ :=
  (3 : ℝ) ^ ((1 : ℝ) / 4) /
    (2 * Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) *
    Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6))

/-- Saddle point `x(n) = π / √(24 n)`. -/
noncomputable def x_pt (n : ℕ) : ℝ :=
  Real.pi / Real.sqrt (24 * (n : ℝ))

/-- Main asymptotic scale `S(n) = 2 * x(n) * M(n)` for `sc(n)`. -/
noncomputable def S_fn (n : ℕ) : ℝ :=
  2 * x_pt n * M_fn n

/-- Gaussian rescaling width `σ(n) = (√12 / π) * x(n)^(3/2)`. -/
noncomputable def sigma (n : ℕ) : ℝ :=
  (Real.sqrt 12 / Real.pi) * (x_pt n * Real.sqrt (x_pt n))

lemma x_pt_pos {n : ℕ} (hn : 1 ≤ n) : 0 < x_pt n := by
  unfold x_pt
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

lemma x_pt_sq {n : ℕ} (hn : 1 ≤ n) : x_pt n ^ 2 = Real.pi ^ 2 / (24 * (n : ℝ)) := by
  unfold x_pt
  rw [div_pow, Real.sq_sqrt (by positivity)]

lemma sigma_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sigma n := by
  unfold sigma
  have hx := x_pt_pos hn
  positivity

lemma sigma_sq {n : ℕ} (hn : 1 ≤ n) :
    sigma n ^ 2 = (12 / Real.pi ^ 2) * x_pt n ^ 3 := by
  unfold sigma
  have hx := le_of_lt (x_pt_pos hn)
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12), Real.sq_sqrt hx]
  ring

lemma M_fn_pos {n : ℕ} (hn : 1 ≤ n) : 0 < M_fn n := by
  unfold M_fn
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

lemma S_fn_pos {n : ℕ} (hn : 1 ≤ n) : 0 < S_fn n := by
  unfold S_fn
  have hx := x_pt_pos hn
  have hM := M_fn_pos hn
  positivity

lemma S_fn_eq_sigma_mul_exp {n : ℕ} (hn : 1 ≤ n) :
    S_fn n = (sigma n / Real.sqrt (2 * Real.pi)) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) := by
  unfold S_fn M_fn
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpref :
      2 * x_pt n * ((3 : ℝ) ^ ((1 : ℝ) / 4) /
        (2 * Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4))) =
      sigma n / Real.sqrt (2 * Real.pi) := by
    have hLpos : 0 < 2 * x_pt n * ((3 : ℝ) ^ ((1 : ℝ) / 4) /
        (2 * Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4))) := by
      have := x_pt_pos hn; positivity
    have hRpos : 0 < sigma n / Real.sqrt (2 * Real.pi) := by
      have := sigma_pos hn; positivity
    have hpow4 : ∀ a : ℝ, 0 ≤ a → (a ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = a := fun a ha => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    have h4 :
        (2 * x_pt n * ((3 : ℝ) ^ ((1 : ℝ) / 4) /
          (2 * Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)))) ^ (4 : ℕ) =
        (sigma n / Real.sqrt (2 * Real.pi)) ^ (4 : ℕ) := by
      have hx2 := x_pt_sq hn
      have hs2 := sigma_sq hn
      have hLHS :
          (2 * x_pt n * ((3 : ℝ) ^ ((1 : ℝ) / 4) /
            (2 * Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)))) ^ (4 : ℕ) =
          1 / (384 * (n : ℝ) ^ 3) := by
        have hrew :
            (2 * x_pt n * ((3 : ℝ) ^ ((1 : ℝ) / 4) /
              (2 * Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)))) ^ (4 : ℕ) =
            (2 ^ 4 * (x_pt n ^ 2) ^ 2 * ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4) /
            (2 ^ 4 * Real.pi ^ 4 * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 * ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4) := by
          ring
        rw [hrew, hx2, hpow4 3 (by norm_num), hpow4 2 (by norm_num), hpow4 (n : ℝ) (le_of_lt hn')]
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn'
        field_simp [hpi, hn0]
        ring
      have hRHS : (sigma n / Real.sqrt (2 * Real.pi)) ^ (4 : ℕ) = 1 / (384 * (n : ℝ) ^ 3) := by
        have hrew : (sigma n / Real.sqrt (2 * Real.pi)) ^ (4 : ℕ) =
            (sigma n ^ 2) ^ 2 / (Real.sqrt (2 * Real.pi) ^ 2) ^ 2 := by ring
        rw [hrew, hs2, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        have hrew2 : ((12 / Real.pi ^ 2) * x_pt n ^ 3) ^ 2 = (144 / Real.pi ^ 4) * (x_pt n ^ 2) ^ 3 := by ring
        rw [hrew2, hx2]
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn'
        field_simp [hpi, hn0]
        ring
      rw [hLHS, hRHS]
    exact (pow_left_inj₀ (le_of_lt hLpos) (le_of_lt hRpos) (by norm_num : (4 : ℕ) ≠ 0)).mp h4
  rw [← mul_assoc, hpref]

lemma S_fn_explicit {n : ℕ} (hn : 1 ≤ n) :
    S_fn n = (1 / (2 * (24 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4))) *
      Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) := by
  rw [S_fn_eq_sigma_mul_exp hn]
  congr 1
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hLpos : 0 < sigma n / Real.sqrt (2 * Real.pi) := by have := sigma_pos hn; positivity
  have hRpos : 0 < 1 / (2 * (24 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4)) := by positivity
  have h4 : (sigma n / Real.sqrt (2 * Real.pi)) ^ (4 : ℕ) =
      (1 / (2 * (24 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4))) ^ (4 : ℕ) := by
    have hx2 := x_pt_sq hn
    have hs2 := sigma_sq hn
    have hL : (sigma n / Real.sqrt (2 * Real.pi)) ^ (4 : ℕ) = 1 / (384 * (n : ℝ) ^ 3) := by
      have hrew : (sigma n / Real.sqrt (2 * Real.pi)) ^ (4 : ℕ) =
          (sigma n ^ 2) ^ 2 / (Real.sqrt (2 * Real.pi) ^ 2) ^ 2 := by ring
      rw [hrew, hs2, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hrew2 : ((12 / Real.pi ^ 2) * x_pt n ^ 3) ^ 2 = (144 / Real.pi ^ 4) * (x_pt n ^ 2) ^ 3 := by ring
      rw [hrew2, hx2]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn'
      field_simp [hpi, hn0]
      ring
    have hR : (1 / (2 * (24 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4))) ^ (4 : ℕ) =
        1 / (384 * (n : ℝ) ^ 3) := by
      have h24 : ((24 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 24 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hn3 : ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = (n : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn')]; norm_num
      rw [div_pow, one_pow, mul_pow, mul_pow, h24, hn3]
      ring
    rw [hL, hR]
  exact (pow_left_inj₀ (le_of_lt hLpos) (le_of_lt hRpos) (by norm_num : (4 : ℕ) ≠ 0)).mp h4

lemma pi_sq_div_24_x_pt_add {n : ℕ} (hn : 1 ≤ n) :
    Real.pi ^ 2 / (24 * x_pt n) + (n : ℝ) * x_pt n = Real.pi * Real.sqrt ((n : ℝ) / 6) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq : Real.sqrt (24 * (n : ℝ)) = 12 * Real.sqrt ((n : ℝ) / 6) := by
    have h1 : (24 : ℝ) * (n : ℝ) = (12 : ℝ) ^ 2 * ((n : ℝ) / 6) := by ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  unfold x_pt
  rw [hsq]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hsqn : Real.sqrt ((n : ℝ) / 6) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp [hpi, hsqn]
  have hsq2 : Real.sqrt ((n : ℝ) / 6) ^ 2 = (n : ℝ) / 6 := Real.sq_sqrt (by positivity)
  nlinarith [hsq2]

lemma exponent_saddle_identity {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    let x := x_pt n
    let σ := sigma n
    let w : ℂ := (x : ℂ) - Complex.I * ((σ * u : ℝ) : ℂ)
    (Real.pi : ℂ) ^ 2 / (24 * w) + (n : ℂ) * w - ((Real.pi * Real.sqrt ((n : ℝ) / 6) : ℝ) : ℂ) =
      -((u : ℂ) ^ 2 / (2 * (1 - Complex.I * (((σ * u / x : ℝ) : ℂ))))) := by
  intro x σ w
  have hxpos : 0 < x := x_pt_pos hn
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hxpos)
  have hwre : w.re = x := by simp [w]
  have hw0 : w ≠ 0 := fun h => by rw [h] at hwre; simp at hwre; linarith
  have h1m : (1 : ℂ) - Complex.I * (((σ * u / x : ℝ) : ℂ)) = w / (x : ℂ) := by
    dsimp only [w]
    push_cast
    field_simp [hx0]
  have h1m0 : (1 : ℂ) - Complex.I * (((σ * u / x : ℝ) : ℂ)) ≠ 0 := by
    rw [h1m]; exact div_ne_zero hw0 hx0
  have hn_eq : (n : ℂ) = (Real.pi : ℂ) ^ 2 / (24 * (x : ℂ) ^ 2) := by
    have hx2 := x_pt_sq hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hr : (n : ℝ) = Real.pi ^ 2 / (24 * x ^ 2) := by
      dsimp only [x]; rw [hx2]; field_simp [hn0]
    exact_mod_cast hr
  have hS_eq : ((Real.pi * Real.sqrt ((n : ℝ) / 6) : ℝ) : ℂ) =
      (Real.pi : ℂ) ^ 2 / (24 * (x : ℂ)) + (n : ℂ) * (x : ℂ) := by
    have h := pi_sq_div_24_x_pt_add hn
    exact_mod_cast h.symm
  have hsig2 : (σ : ℂ) ^ 2 = (12 / (Real.pi : ℂ) ^ 2) * (x : ℂ) ^ 3 := by
    have hs := sigma_sq hn
    exact_mod_cast hs
  rw [hS_eq, hn_eq, h1m]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hdiff : w - (x : ℂ) = -Complex.I * ((σ : ℂ) * (u : ℂ)) := by
    dsimp only [w]; push_cast; ring
  have hLHS :
      (Real.pi : ℂ) ^ 2 / (24 * w) + (Real.pi : ℂ) ^ 2 / (24 * (x : ℂ) ^ 2) * w -
        ((Real.pi : ℂ) ^ 2 / (24 * (x : ℂ)) + (Real.pi : ℂ) ^ 2 / (24 * (x : ℂ) ^ 2) * (x : ℂ)) =
      (Real.pi : ℂ) ^ 2 * (w - (x : ℂ)) ^ 2 / (24 * (x : ℂ) ^ 2 * w) := by
    field_simp [hx0, hw0]
    ring
  rw [hLHS, hdiff]
  have hsq : (-Complex.I * ((σ : ℂ) * (u : ℂ))) ^ 2 = -((σ : ℂ) ^ 2 * (u : ℂ) ^ 2) := by
    calc
      (-Complex.I * ((σ : ℂ) * (u : ℂ))) ^ 2 = Complex.I ^ 2 * ((σ : ℂ) ^ 2 * (u : ℂ) ^ 2) := by ring
      _ = -((σ : ℂ) ^ 2 * (u : ℂ) ^ 2) := by rw [hI2]; ring
  rw [hsq, hsig2]
  field_simp [hx0, hw0, hpi]
  ring

lemma F_real_le_two {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ Real.exp (-Real.pi ^ 2)) :
    ‖F (r : ℂ)‖ ≤ 2 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hexp9 : (10 : ℝ) ≤ Real.exp 9 := by linarith [Real.add_one_le_exp (9 : ℝ)]
  have hr10 : r ≤ 1 / 10 := by
    have h1 : Real.exp (-Real.pi ^ 2) ≤ Real.exp (-9) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-9) = (Real.exp 9)⁻¹ := Real.exp_neg 9
    have h3 : (Real.exp 9)⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp9
    linarith
  have hq : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0]; linarith
  have htend : Tendsto (fun N => ‖∏ k ∈ Finset.range N, ((1 : ℂ) + (r : ℂ) ^ (2 * k + 1))‖)
      atTop (𝓝 ‖F (r : ℂ)‖) :=
    ((multipliable_one_add_odd_pow hq).hasProd.tendsto_prod_nat).norm
  refine le_of_tendsto htend (Eventually.of_forall fun N => ?_)
  have hnorm_prod : ‖∏ k ∈ Finset.range N, ((1 : ℂ) + (r : ℂ) ^ (2 * k + 1))‖ =
      ∏ k ∈ Finset.range N, (1 + r ^ (2 * k + 1)) := by
    rw [norm_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm_prod]
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hsum_le : ∑ k ∈ Finset.range N, r ^ (2 * k + 1) ≤ 1 / 2 := by
    calc
      ∑ k ∈ Finset.range N, r ^ (2 * k + 1)
          = r * ∑ k ∈ Finset.range N, (r ^ 2) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by rw [pow_add, pow_one, pow_mul]; ring
      _ ≤ r * ∑' k : ℕ, (r ^ 2) ^ k :=
            mul_le_mul_of_nonneg_left
              ((summable_geometric_of_lt_one (sq_nonneg r) hr2).sum_le_tsum _ (fun _ _ => by positivity)) hr0
      _ = r * (1 - r ^ 2)⁻¹ := by rw [tsum_geometric_of_lt_one (sq_nonneg r) hr2]
      _ ≤ (1 / 10) * (1 - (1 / 10 : ℝ) ^ 2)⁻¹ := by
            have h1 : 1 - (1 / 10 : ℝ) ^ 2 ≤ 1 - r ^ 2 := by nlinarith
            have hinv : (1 - r ^ 2)⁻¹ ≤ (1 - (1 / 10 : ℝ) ^ 2)⁻¹ := inv_anti₀ (by norm_num) h1
            exact mul_le_mul hr10 hinv (by positivity) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have hsq : Real.exp (1 / 2) ^ (2 : ℕ) ≤ 2 ^ (2 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    exact (pow_le_pow_iff_left₀ (le_of_lt (Real.exp_pos _)) (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)).mp hsq
  calc
    ∏ k ∈ Finset.range N, (1 + r ^ (2 * k + 1))
        ≤ ∏ k ∈ Finset.range N, Real.exp (r ^ (2 * k + 1)) :=
          Finset.prod_le_prod (fun _ _ => by positivity) fun k _ => by linarith [Real.add_one_le_exp (r ^ (2 * k + 1))]
    _ = Real.exp (∑ k ∈ Finset.range N, r ^ (2 * k + 1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hsum_le
    _ ≤ 2 := hexp_half

lemma F_at_x_bound {n : ℕ} (hn : 1 ≤ n) :
    ‖F (Complex.exp (-(x_pt n : ℂ)))‖ *
      Real.exp ((n : ℝ) * x_pt n - Real.pi * Real.sqrt ((n : ℝ) / 6)) ≤ 2 := by
  have hxpos : 0 < x_pt n := x_pt_pos hn
  have hmod := F_modular_self_dual (w := (x_pt n : ℂ)) (by simpa using hxpos)
  rw [hmod, norm_mul, Complex.norm_exp]
  have hre : (-(x_pt n : ℂ) / 24 + (Real.pi : ℂ) ^ 2 / (24 * (x_pt n : ℂ))).re =
      -x_pt n / 24 + Real.pi ^ 2 / (24 * x_pt n) := by
    have : -(x_pt n : ℂ) / 24 + (Real.pi : ℂ) ^ 2 / (24 * (x_pt n : ℂ)) =
        ((-x_pt n / 24 + Real.pi ^ 2 / (24 * x_pt n) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [hre]
  have hmul : Real.exp (-x_pt n / 24 + Real.pi ^ 2 / (24 * x_pt n)) *
      ‖F (Complex.exp (-(Real.pi : ℂ) ^ 2 / (x_pt n : ℂ)))‖ *
      Real.exp ((n : ℝ) * x_pt n - Real.pi * Real.sqrt ((n : ℝ) / 6)) =
      Real.exp (-x_pt n / 24) * ‖F (Complex.exp (-(Real.pi : ℂ) ^ 2 / (x_pt n : ℂ)))‖ := by
    have hsum := pi_sq_div_24_x_pt_add hn
    calc
      Real.exp (-x_pt n / 24 + Real.pi ^ 2 / (24 * x_pt n)) *
          ‖F (Complex.exp (-(Real.pi : ℂ) ^ 2 / (x_pt n : ℂ)))‖ *
          Real.exp ((n : ℝ) * x_pt n - Real.pi * Real.sqrt ((n : ℝ) / 6))
          = (Real.exp (-x_pt n / 24 + Real.pi ^ 2 / (24 * x_pt n)) *
              Real.exp ((n : ℝ) * x_pt n - Real.pi * Real.sqrt ((n : ℝ) / 6))) *
            ‖F (Complex.exp (-(Real.pi : ℂ) ^ 2 / (x_pt n : ℂ)))‖ := by ring
      _ = Real.exp (-x_pt n / 24) * ‖F (Complex.exp (-(Real.pi : ℂ) ^ 2 / (x_pt n : ℂ)))‖ := by
            rw [← Real.exp_add]
            congr 2; linarith
  rw [hmul]
  have hx1 : x_pt n ≤ 1 := by
    have hx2 := x_pt_sq hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hxsq1 : x_pt n ^ 2 ≤ 1 := by
      rw [hx2, div_le_one (by positivity)]
      have hpi0 : 0 < Real.pi := Real.pi_pos
      nlinarith
    nlinarith [sq_nonneg (x_pt n - 1)]
  have hqreal : Complex.exp (-(Real.pi : ℂ) ^ 2 / (x_pt n : ℂ)) =
      ((Real.exp (-Real.pi ^ 2 / x_pt n) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; rfl
  rw [hqreal]
  have hF2 : ‖F ((Real.exp (-Real.pi ^ 2 / x_pt n) : ℝ) : ℂ)‖ ≤ 2 := by
    apply F_real_le_two (le_of_lt (Real.exp_pos _))
    apply Real.exp_le_exp.mpr
    have h1 : Real.pi ^ 2 ≤ Real.pi ^ 2 / x_pt n := by
      rw [le_div_iff₀ hxpos]
      nlinarith [sq_nonneg Real.pi]
    rw [neg_div]
    linarith
  have he1 : Real.exp (-x_pt n / 24) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc
    Real.exp (-x_pt n / 24) * ‖F ((Real.exp (-Real.pi ^ 2 / x_pt n) : ℝ) : ℂ)‖
        ≤ 1 * 2 := mul_le_mul he1 hF2 (norm_nonneg _) zero_le_one
    _ = 2 := one_mul 2

lemma F_tendsto_one_at_zero : Tendsto F (𝓝 (0 : ℂ)) (𝓝 1) := by
  have hsum : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (2 * k + 1)) := by
    have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ k)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine hgeom.congr fun k => ?_
    rw [pow_add, pow_one, pow_mul]; norm_num; ring
  have h := tendsto_tprod_one_add_of_dominated_convergence (𝓕 := 𝓝 (0 : ℂ))
    (f := fun (q : ℂ) (k : ℕ) => q ^ (2 * k + 1))
    (g := fun _ => (0 : ℂ))
    (bound := fun k => (1 / 2 : ℝ) ^ (2 * k + 1))
    hsum
    (fun k => by simpa using (continuous_pow (2 * k + 1)).tendsto (0 : ℂ))
    ?_
  · unfold F
    simpa using h
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq k
    rw [Metric.mem_ball, dist_zero_right] at hq
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg q) (le_of_lt hq) _

lemma continuousAt_FExcl (E : Finset ℕ) {q₀ : ℂ} (hq₀ : ‖q₀‖ < 1) :
    ContinuousAt (FExcl E) q₀ := by
  let ρ : ℝ := (‖q₀‖ + 1) / 2
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith [norm_nonneg q₀]
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hδ : 0 < (1 - ‖q₀‖) / 2 := by linarith
  have hsum : Summable (fun k : ℕ => ρ ^ (2 * k + 1)) := by
    have hρ2 : ρ ^ 2 < 1 := by nlinarith
    have hgeom : Summable (fun k : ℕ => ρ * (ρ ^ 2) ^ k) :=
      (summable_geometric_of_lt_one (sq_nonneg ρ) hρ2).mul_left ρ
    refine hgeom.congr fun k => ?_
    rw [pow_add, pow_one, pow_mul, mul_comm]
  have h := tendsto_tprod_one_add_of_dominated_convergence (𝓕 := 𝓝 q₀)
    (f := fun (q : ℂ) (k : ℕ) => if k ∈ E then (0 : ℂ) else q ^ (2 * k + 1))
    (g := fun k => if k ∈ E then (0 : ℂ) else q₀ ^ (2 * k + 1))
    (bound := fun k => ρ ^ (2 * k + 1))
    hsum
    (fun k => by
      by_cases hk : k ∈ E
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        exact (continuous_pow (2 * k + 1)).continuousAt.tendsto)
    ?_
  · have hrew : (fun q : ℂ => ∏' k : ℕ, (1 + if k ∈ E then (0 : ℂ) else q ^ (2 * k + 1))) = FExcl E := by
      ext q; unfold FExcl; refine tprod_congr fun k => ?_; split_ifs <;> simp
    have hval : (∏' k : ℕ, (1 + if k ∈ E then (0 : ℂ) else q₀ ^ (2 * k + 1))) = FExcl E q₀ :=
      congrFun hrew q₀
    rw [ContinuousAt]
    rw [hrew, hval] at h
    exact h
  · filter_upwards [Metric.ball_mem_nhds q₀ hδ] with q hq k
    rw [Metric.mem_ball, dist_eq_norm] at hq
    have hqρ : ‖q‖ ≤ ρ := by
      have htri : ‖q‖ ≤ ‖q - q₀‖ + ‖q₀‖ := by simpa [sub_add_cancel] using norm_add_le (q - q₀) q₀
      dsimp only [ρ]; linarith
    by_cases hk : k ∈ E
    · simp only [hk, ↓reduceIte, norm_zero]; positivity
    · simp only [hk, ↓reduceIte, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg q) hqρ _

lemma norm_one_add_exp_sq (a φ : ℝ) :
    ‖(1 : ℂ) + (a : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 =
      (1 + a) ^ 2 - 4 * a * Real.sin (φ / 2) ^ 2 := by
  have hre : ((1 : ℂ) + (a : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).re = 1 + a * Real.cos φ := by
    rw [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have him : ((1 : ℂ) + (a : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).im = a * Real.sin φ := by
    rw [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, zero_add, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hcos : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (φ / 2)
    have hhalf : 2 * (φ / 2) = φ := by ring
    rw [hhalf] at h2
    linarith [Real.cos_sq_add_sin_sq (φ / 2)]
  linear_combination a ^ 2 * hcs + 2 * a * hcos

/-- Elementary product comparison bounding `‖FExcl E (e^{-x + i θ})‖ / ‖F(e^{-x})‖` via `∑ sin²`. -/
lemma norm_FExcl_le_norm_F_mul_exp (E : Finset ℕ) {x : ℝ} (hx : 0 < x) (θ : ℝ)
    {K : ℕ} (_hK0 : (E.sup id) + 1 ≤ K) (hKx : 2 * (K : ℝ) * x ≤ 1) :
    ‖FExcl E (Complex.exp (-(x : ℂ) + Complex.I * (θ : ℂ)))‖ ≤
      ‖F (Complex.exp (-(x : ℂ)))‖ *
        Real.exp (-(1 / (2 * Real.exp 1)) *
          ∑ k ∈ Finset.Ico ((E.sup id) + 1) K, Real.sin ((2 * (k : ℝ) + 1) * θ / 2) ^ 2) := by
  set K₀ := (E.sup id) + 1
  set r : ℝ := Real.exp (-x)
  set q : ℂ := Complex.exp (-(x : ℂ) + Complex.I * (θ : ℂ))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq_norm : ‖q‖ = r := by
    dsimp only [q, r]; rw [Complex.norm_exp]; simp
  have hq1 : ‖q‖ < 1 := by rw [hq_norm]; exact hr1
  have hqr1 : ‖Complex.exp (-(x : ℂ))‖ < 1 := by rw [Complex.norm_exp]; simpa using hx
  have hnotE : ∀ k, K₀ ≤ k → k ∉ E := by
    intro k hk hmem
    have hle : k ≤ E.sup id := Finset.le_sup (f := id) hmem
    omega
  have hterm_le : ∀ k : ℕ, ‖if k ∈ E then (1 : ℂ) else 1 + q ^ (2 * k + 1)‖ ≤ 1 + r ^ (2 * k + 1) := by
    intro k
    by_cases hk : k ∈ E
    · simp only [hk, ↓reduceIte, norm_one]; linarith [pow_nonneg (le_of_lt hr0) (2 * k + 1)]
    · simp only [hk, ↓reduceIte]
      calc
        ‖(1 : ℂ) + q ^ (2 * k + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (2 * k + 1)‖ := norm_add_le _ _
        _ = 1 + r ^ (2 * k + 1) := by rw [norm_one, norm_pow, hq_norm]
  have hterm_tight : ∀ k ∈ Finset.Ico K₀ K,
      ‖if k ∈ E then (1 : ℂ) else 1 + q ^ (2 * k + 1)‖ ≤
        (1 + r ^ (2 * k + 1)) *
          Real.exp (-(1 / (2 * Real.exp 1)) * Real.sin ((2 * (k : ℝ) + 1) * θ / 2) ^ 2) := by
    intro k hk
    have hk_ge : K₀ ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_lt : k < K := (Finset.mem_Ico.mp hk).2
    have hkn : k ∉ E := hnotE k hk_ge
    simp only [hkn, ↓reduceIte]
    have hqpow : q ^ (2 * k + 1) =
        ((r ^ (2 * k + 1) : ℝ) : ℂ) * Complex.exp (Complex.I * (((2 * (k : ℝ) + 1) * θ : ℝ) : ℂ)) := by
      dsimp only [q, r]
      rw [← Complex.exp_nat_mul, Complex.ofReal_pow, Complex.ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hqpow]
    set a : ℝ := r ^ (2 * k + 1)
    set s2 : ℝ := Real.sin ((2 * (k : ℝ) + 1) * θ / 2) ^ 2
    have ha0 : 0 < a := pow_pos hr0 _
    have ha1 : a ≤ 1 := pow_le_one₀ (le_of_lt hr0) (le_of_lt hr1)
    have ha_lo : (Real.exp 1)⁻¹ ≤ a := by
      dsimp only [a, r]
      rw [← Real.exp_neg, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hk1 : (2 * (k : ℝ) + 1) ≤ 2 * (K : ℝ) := by
        have : 2 * k + 1 ≤ 2 * K := by omega
        exact_mod_cast this
      have : (2 * (k : ℝ) + 1) * x ≤ 1 := (mul_le_mul_of_nonneg_right hk1 (le_of_lt hx)).trans hKx
      push_cast; linarith
    have hsq_le : ‖(1 : ℂ) + (a : ℂ) * Complex.exp (Complex.I * (((2 * (k : ℝ) + 1) * θ : ℝ) : ℂ))‖ ^ 2 ≤
        ((1 + a) * Real.exp (-(1 / (2 * Real.exp 1)) * s2)) ^ 2 := by
      rw [norm_one_add_exp_sq a ((2 * (k : ℝ) + 1) * θ), mul_pow, ← Real.exp_nat_mul]
      have h4a : (Real.exp 1)⁻¹ * (1 + a) ^ 2 ≤ 4 * a := by
        have h1a : (1 + a) ^ 2 ≤ 4 := by nlinarith
        have h2 : (Real.exp 1)⁻¹ * (1 + a) ^ 2 ≤ (Real.exp 1)⁻¹ * 4 :=
          mul_le_mul_of_nonneg_left h1a (by positivity)
        linarith
      have h1sub : (1 + a) ^ 2 - 4 * a * s2 ≤ (1 + a) ^ 2 * (1 - (Real.exp 1)⁻¹ * s2) := by
        have hs0 : 0 ≤ s2 := sq_nonneg _
        nlinarith
      have hexp_ge : 1 - (Real.exp 1)⁻¹ * s2 ≤ Real.exp (-((Real.exp 1)⁻¹ * s2)) := by
        linarith [Real.add_one_le_exp (-((Real.exp 1)⁻¹ * s2))]
      have hrew : (2 : ℕ) * (-(1 / (2 * Real.exp 1)) * s2) = -((Real.exp 1)⁻¹ * s2) := by
        push_cast; field_simp [ne_of_gt (Real.exp_pos 1)]
      rw [hrew]
      exact h1sub.trans (mul_le_mul_of_nonneg_left hexp_ge (sq_nonneg _))
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp hsq_le
  -- Take limits of finite partial products over `Finset.range N` as `N → ∞`.
  have hL_tend : Tendsto (fun N => ‖∏ k ∈ Finset.range N, if k ∈ E then (1 : ℂ) else 1 + q ^ (2 * k + 1)‖)
      atTop (𝓝 ‖FExcl E q‖) :=
    ((multipliable_FExcl E hq1).hasProd.tendsto_prod_nat).norm
  have hR_tend : Tendsto (fun N => ‖∏ k ∈ Finset.range N, ((1 : ℂ) + (Complex.exp (-(x : ℂ))) ^ (2 * k + 1))‖ *
      Real.exp (-(1 / (2 * Real.exp 1)) *
        ∑ k ∈ Finset.Ico K₀ K, Real.sin ((2 * (k : ℝ) + 1) * θ / 2) ^ 2))
      atTop (𝓝 (‖F (Complex.exp (-(x : ℂ)))‖ *
        Real.exp (-(1 / (2 * Real.exp 1)) *
          ∑ k ∈ Finset.Ico K₀ K, Real.sin ((2 * (k : ℝ) + 1) * θ / 2) ^ 2))) :=
    (((multipliable_one_add_odd_pow hqr1).hasProd.tendsto_prod_nat).norm).mul_const _
  refine le_of_tendsto_of_tendsto hL_tend hR_tend ?_
  filter_upwards [eventually_ge_atTop K] with N hNK
  have hsub : Finset.Ico K₀ K ⊆ Finset.range N := fun k hk => by
    rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
  rw [norm_prod, norm_prod]
  have hRnorm : ∀ k, ‖(1 : ℂ) + (Complex.exp (-(x : ℂ))) ^ (2 * k + 1)‖ = 1 + r ^ (2 * k + 1) := by
    intro k
    have : (1 : ℂ) + (Complex.exp (-(x : ℂ))) ^ (2 * k + 1) = ((1 + r ^ (2 * k + 1) : ℝ) : ℂ) := by
      dsimp only [r]; rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_exp]; push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp_rw [hRnorm]
  rw [← Finset.prod_sdiff hsub, ← Finset.prod_sdiff hsub]
  have h1 : ∏ k ∈ Finset.range N \ Finset.Ico K₀ K, ‖if k ∈ E then (1 : ℂ) else 1 + q ^ (2 * k + 1)‖ ≤
      ∏ k ∈ Finset.range N \ Finset.Ico K₀ K, (1 + r ^ (2 * k + 1)) :=
    Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => hterm_le k
  have h2 : ∏ k ∈ Finset.Ico K₀ K, ‖if k ∈ E then (1 : ℂ) else 1 + q ^ (2 * k + 1)‖ ≤
      (∏ k ∈ Finset.Ico K₀ K, (1 + r ^ (2 * k + 1))) *
        Real.exp (-(1 / (2 * Real.exp 1)) *
          ∑ k ∈ Finset.Ico K₀ K, Real.sin ((2 * (k : ℝ) + 1) * θ / 2) ^ 2) := by
    calc
      ∏ k ∈ Finset.Ico K₀ K, ‖if k ∈ E then (1 : ℂ) else 1 + q ^ (2 * k + 1)‖
          ≤ ∏ k ∈ Finset.Ico K₀ K, ((1 + r ^ (2 * k + 1)) *
              Real.exp (-(1 / (2 * Real.exp 1)) * Real.sin ((2 * (k : ℝ) + 1) * θ / 2) ^ 2)) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) hterm_tight
      _ = (∏ k ∈ Finset.Ico K₀ K, (1 + r ^ (2 * k + 1))) *
            ∏ k ∈ Finset.Ico K₀ K,
              Real.exp (-(1 / (2 * Real.exp 1)) * Real.sin ((2 * (k : ℝ) + 1) * θ / 2) ^ 2) :=
            Finset.prod_mul_distrib
      _ = (∏ k ∈ Finset.Ico K₀ K, (1 + r ^ (2 * k + 1))) *
            Real.exp (-(1 / (2 * Real.exp 1)) *
              ∑ k ∈ Finset.Ico K₀ K, Real.sin ((2 * (k : ℝ) + 1) * θ / 2) ^ 2) := by
            rw [← Real.exp_sum, Finset.mul_sum]
  calc
    (∏ k ∈ Finset.range N \ Finset.Ico K₀ K, ‖if k ∈ E then (1 : ℂ) else 1 + q ^ (2 * k + 1)‖) *
        (∏ k ∈ Finset.Ico K₀ K, ‖if k ∈ E then (1 : ℂ) else 1 + q ^ (2 * k + 1)‖)
        ≤ (∏ k ∈ Finset.range N \ Finset.Ico K₀ K, (1 + r ^ (2 * k + 1))) *
            ((∏ k ∈ Finset.Ico K₀ K, (1 + r ^ (2 * k + 1))) *
              Real.exp (-(1 / (2 * Real.exp 1)) *
                ∑ k ∈ Finset.Ico K₀ K, Real.sin ((2 * (k : ℝ) + 1) * θ / 2) ^ 2)) :=
          mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            (Finset.prod_nonneg fun _ _ => by positivity)
    _ = (∏ k ∈ Finset.range N \ Finset.Ico K₀ K, (1 + r ^ (2 * k + 1))) *
          (∏ k ∈ Finset.Ico K₀ K, (1 + r ^ (2 * k + 1))) *
          Real.exp (-(1 / (2 * Real.exp 1)) *
            ∑ k ∈ Finset.Ico K₀ K, Real.sin ((2 * (k : ℝ) + 1) * θ / 2) ^ 2) := by ring

/-! ### Trigonometric lower bounds on `∑ sin²((2k+1) θ / 2)` -/

lemma sum_sin_sq_small {K₀ K : ℕ} (hK : 2 * K₀ ≤ K) (hK1 : 1 ≤ K) {θ : ℝ}
    (hθ : |θ| ≤ Real.pi / (2 * (K : ℝ))) :
    (K : ℝ) ^ 3 * θ ^ 2 / (2 * Real.pi ^ 2) ≤
      ∑ k ∈ Finset.Ico K₀ K, Real.sin ((2 * (k : ℝ) + 1) * θ / 2) ^ 2 := by
  have heven : ∀ k, Real.sin ((2 * (k : ℝ) + 1) * θ / 2) ^ 2 =
      Real.sin ((2 * (k : ℝ) + 1) * |θ| / 2) ^ 2 := fun k => by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, show (2 * (k : ℝ) + 1) * (-θ) / 2 = -((2 * (k : ℝ) + 1) * θ / 2) by ring,
        Real.sin_neg, neg_sq]
  simp_rw [heven]
  have hsub : Finset.Ico (K / 2) K ⊆ Finset.Ico K₀ K := by
    intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
  have h1 : ∑ k ∈ Finset.Ico (K / 2) K, Real.sin ((2 * (k : ℝ) + 1) * |θ| / 2) ^ 2 ≤
      ∑ k ∈ Finset.Ico K₀ K, Real.sin ((2 * (k : ℝ) + 1) * |θ| / 2) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have h2 : ∑ k ∈ Finset.Ico (K / 2) K, ((K : ℝ) * |θ| / Real.pi) ^ 2 ≤
      ∑ k ∈ Finset.Ico (K / 2) K, Real.sin ((2 * (k : ℝ) + 1) * |θ| / 2) ^ 2 := by
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    have hy0 : 0 ≤ (2 * (k : ℝ) + 1) * |θ| / 2 := by positivity
    have hy_le : (2 * (k : ℝ) + 1) * |θ| / 2 ≤ Real.pi / 2 := by
      have hk2 : 2 * (k : ℝ) + 1 ≤ 2 * (K : ℝ) := by
        have : 2 * k + 1 ≤ 2 * K := by omega
        exact_mod_cast this
      calc
        (2 * (k : ℝ) + 1) * |θ| / 2 ≤ (2 * (K : ℝ)) * (Real.pi / (2 * (K : ℝ))) / 2 := by
          gcongr
        _ = Real.pi / 2 := by field_simp [ne_of_gt hKpos]
    have hsin : (2 / Real.pi) * ((2 * (k : ℝ) + 1) * |θ| / 2) ≤ Real.sin ((2 * (k : ℝ) + 1) * |θ| / 2) :=
      Real.mul_le_sin hy0 hy_le
    have hgeK : (K : ℝ) ≤ 2 * (k : ℝ) + 1 := by
      have : K ≤ 2 * k + 1 := by omega
      exact_mod_cast this
    have hlb : (K : ℝ) * |θ| / Real.pi ≤ Real.sin ((2 * (k : ℝ) + 1) * |θ| / 2) := by
      have hrew : (2 / Real.pi) * ((2 * (k : ℝ) + 1) * |θ| / 2) = (2 * (k : ℝ) + 1) * |θ| / Real.pi := by ring
      rw [hrew] at hsin
      have : (K : ℝ) * |θ| / Real.pi ≤ (2 * (k : ℝ) + 1) * |θ| / Real.pi := by gcongr
      exact this.trans hsin
    exact pow_le_pow_left₀ (by positivity) hlb 2
  have hcard : (K : ℝ) / 2 ≤ ((Finset.Ico (K / 2) K).card : ℝ) := by
    rw [Nat.card_Ico]
    have : K ≤ 2 * (K - K / 2) := by omega
    have hR : (K : ℝ) ≤ 2 * ((K - K / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h3 : (K : ℝ) ^ 3 * θ ^ 2 / (2 * Real.pi ^ 2) ≤
      ∑ k ∈ Finset.Ico (K / 2) K, ((K : ℝ) * |θ| / Real.pi) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hsq : ((K : ℝ) * |θ| / Real.pi) ^ 2 = (K : ℝ) ^ 2 * θ ^ 2 / Real.pi ^ 2 := by
      rw [div_pow, mul_pow, sq_abs]
    rw [hsq]
    calc
      (K : ℝ) ^ 3 * θ ^ 2 / (2 * Real.pi ^ 2)
          = ((K : ℝ) / 2) * ((K : ℝ) ^ 2 * θ ^ 2 / Real.pi ^ 2) := by ring
      _ ≤ ((Finset.Ico (K / 2) K).card : ℝ) * ((K : ℝ) ^ 2 * θ ^ 2 / Real.pi ^ 2) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
  exact (h3.trans h2).trans h1

lemma two_sin_mul_sum_cos_odd (K : ℕ) (φ : ℝ) :
    2 * Real.sin φ * ∑ k ∈ Finset.range K, Real.cos ((2 * (k : ℝ) + 1) * φ) =
      Real.sin (2 * (K : ℝ) * φ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hadd : 2 * ((K + 1 : ℕ) : ℝ) * φ = (2 * (K : ℝ) + 1) * φ + φ := by push_cast; ring
    have hsub : 2 * (K : ℝ) * φ = (2 * (K : ℝ) + 1) * φ - φ := by ring
    rw [hadd, hsub, Real.sin_add, Real.sin_sub]
    ring

lemma sum_sin_sq_large {K : ℕ} (hK1 : 1 ≤ K) {θ : ℝ}
    (hlo : Real.pi / (2 * (K : ℝ)) ≤ |θ|) (hhi : |θ| ≤ Real.pi) :
    (K : ℝ) / 4 ≤ ∑ k ∈ Finset.range K, Real.sin ((2 * (k : ℝ) + 1) * θ / 2) ^ 2 := by
  have heven : ∀ k, Real.sin ((2 * (k : ℝ) + 1) * θ / 2) ^ 2 =
      Real.sin ((2 * (k : ℝ) + 1) * |θ| / 2) ^ 2 := fun k => by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, show (2 * (k : ℝ) + 1) * (-θ) / 2 = -((2 * (k : ℝ) + 1) * θ / 2) by ring,
        Real.sin_neg, neg_sq]
  simp_rw [heven]
  set α := |θ|
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hlo
  have hhalf_id : ∀ k : ℕ, Real.sin ((2 * (k : ℝ) + 1) * α / 2) ^ 2 =
      (1 - Real.cos ((2 * (k : ℝ) + 1) * α)) / 2 := fun k => by
    have h2 := Real.cos_two_mul' ((2 * (k : ℝ) + 1) * α / 2)
    have hmul : 2 * ((2 * (k : ℝ) + 1) * α / 2) = (2 * (k : ℝ) + 1) * α := by ring
    rw [hmul] at h2
    linarith [Real.cos_sq_add_sin_sq ((2 * (k : ℝ) + 1) * α / 2)]
  simp_rw [hhalf_id]
  have hsum_rew :
      ∑ k ∈ Finset.range K, (1 - Real.cos ((2 * (k : ℝ) + 1) * α)) / 2 =
      (K : ℝ) / 2 - (∑ k ∈ Finset.range K, Real.cos ((2 * (k : ℝ) + 1) * α)) / 2 := by
    simp_rw [sub_div]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_div]
    ring
  rw [hsum_rew]
  by_cases hle : α ≤ Real.pi / 2
  · have hsin_lb : (2 / Real.pi) * α ≤ Real.sin α := Real.mul_le_sin (le_of_lt hα_pos) hle
    have hsin_pos : 0 < Real.sin α := lt_of_lt_of_le (by positivity) hsin_lb
    have htele := two_sin_mul_sum_cos_odd K α
    have hcos_eq : (∑ k ∈ Finset.range K, Real.cos ((2 * (k : ℝ) + 1) * α)) / 2 =
        Real.sin (2 * (K : ℝ) * α) / (4 * Real.sin α) := by
      rw [← htele, show 4 * Real.sin α = (2 * Real.sin α) * 2 by ring,
        mul_div_mul_left _ _ (by positivity)]
    rw [hcos_eq]
    have habs : Real.sin (2 * (K : ℝ) * α) / (4 * Real.sin α) ≤ (K : ℝ) / 4 := by
      have h1 : Real.sin (2 * (K : ℝ) * α) ≤ 1 := Real.sin_le_one _
      have h2 : Real.sin (2 * (K : ℝ) * α) / (4 * Real.sin α) ≤ 1 / (4 * ((2 / Real.pi) * α)) :=
        div_le_div₀ zero_le_one h1 (by positivity) (by linarith)
      have h3 : 1 / (4 * ((2 / Real.pi) * α)) ≤ (K : ℝ) / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hlo' : Real.pi ≤ 2 * (K : ℝ) * α := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (K : ℝ))).mp hlo
          linarith
        have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp [hpi0]
        linarith
      exact h2.trans h3
    linarith
  · -- `π / 2 < α ≤ π`: set `φ = π - α ∈ [0, π / 2)`.
    set φ := Real.pi - α
    have hφ0 : 0 ≤ φ := by dsimp only [φ]; linarith
    have hφ_le : φ ≤ Real.pi / 2 := by dsimp only [φ]; linarith
    have hcos_neg : ∀ k : ℕ, Real.cos ((2 * (k : ℝ) + 1) * α) = -Real.cos ((2 * (k : ℝ) + 1) * φ) := by
      intro k
      have harg : (2 * (k : ℝ) + 1) * α = Real.pi + (k : ℕ) * (2 * Real.pi) - (2 * (k : ℝ) + 1) * φ := by
        dsimp only [φ]; ring
      rw [harg, show Real.pi + (k : ℕ) * (2 * Real.pi) - (2 * (k : ℝ) + 1) * φ =
          (Real.pi - (2 * (k : ℝ) + 1) * φ) + (k : ℕ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]
    simp_rw [hcos_neg, Finset.sum_neg_distrib, neg_div, sub_neg_eq_add]
    by_cases hφ_eq : φ = 0
    · rw [hφ_eq]
      simp only [mul_zero, Real.cos_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      linarith
    · have hφ_pos : 0 < φ := lt_of_le_of_ne hφ0 (Ne.symm hφ_eq)
      have hsin_lb : (2 / Real.pi) * φ ≤ Real.sin φ := Real.mul_le_sin hφ0 hφ_le
      have hsin_pos : 0 < Real.sin φ := lt_of_lt_of_le (by positivity) hsin_lb
      have htele := two_sin_mul_sum_cos_odd K φ
      have hcos_eq : (∑ k ∈ Finset.range K, Real.cos ((2 * (k : ℝ) + 1) * φ)) / 2 =
          Real.sin (2 * (K : ℝ) * φ) / (4 * Real.sin φ) := by
        rw [← htele, show 4 * Real.sin φ = (2 * Real.sin φ) * 2 by ring,
          mul_div_mul_left _ _ (by positivity)]
      rw [hcos_eq]
      by_cases hsmall : 2 * (K : ℝ) * φ ≤ Real.pi
      · have hsn : 0 ≤ Real.sin (2 * (K : ℝ) * φ) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hsmall
        have hpos : 0 ≤ Real.sin (2 * (K : ℝ) * φ) / (4 * Real.sin φ) := div_nonneg hsn (by positivity)
        linarith
      · have hgt : Real.pi < 2 * (K : ℝ) * φ := lt_of_not_ge hsmall
        have hlb : -(K : ℝ) / 4 ≤ Real.sin (2 * (K : ℝ) * φ) / (4 * Real.sin φ) := by
          have h1 : -1 ≤ Real.sin (2 * (K : ℝ) * φ) := Real.neg_one_le_sin _
          have h2 : -(1 / (4 * ((2 / Real.pi) * φ))) ≤ Real.sin (2 * (K : ℝ) * φ) / (4 * Real.sin φ) := by
            have hneg : -(Real.sin (2 * (K : ℝ) * φ) / (4 * Real.sin φ)) ≤ 1 / (4 * ((2 / Real.pi) * φ)) := by
              rw [← neg_div]
              exact div_le_div₀ zero_le_one (by linarith) (by positivity) (by linarith)
            linarith
          have h3' : 1 / (4 * ((2 / Real.pi) * φ)) ≤ (K : ℝ) / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
            field_simp [hpi0]
            linarith
          rw [neg_div]
          linarith
        linarith

lemma tendsto_x_pt_zero : Tendsto x_pt atTop (𝓝 0) := by
  unfold x_pt
  have h1 : Tendsto (fun n : ℕ => Real.sqrt (24 * (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 24))
  simpa using tendsto_const_nhds.div_atTop h1

lemma tendsto_sigma_div_x_pt_zero : Tendsto (fun n : ℕ => sigma n / x_pt n) atTop (𝓝 0) := by
  have heq : ∀ᶠ n : ℕ in atTop, sigma n / x_pt n = (Real.sqrt 12 / Real.pi) * Real.sqrt (x_pt n) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    unfold sigma
    have hx : x_pt n ≠ 0 := ne_of_gt (x_pt_pos hn)
    field_simp [hx]
  refine (Tendsto.congr' (EventuallyEq.symm heq)) ?_
  have hsq : Tendsto (fun n : ℕ => Real.sqrt (x_pt n)) atTop (𝓝 0) := by
    have h0 : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by simpa [Real.sqrt_zero] using Real.continuous_sqrt.tendsto 0
    exact h0.comp tendsto_x_pt_zero
  simpa using tendsto_const_nhds.mul hsq

/-- Main saddle-point asymptotic: `scExcl E n / S_fn n → 1 / 2 ^ E.card` as `n → ∞`. -/
theorem tendsto_scExcl_div_S (E : Finset ℕ) :
    Tendsto (fun n : ℕ => (scExcl E n : ℝ) / S_fn n) atTop (𝓝 (((2 : ℝ) ^ E.card)⁻¹)) := by
  set K₀ : ℕ := (E.sup id) + 1
  let K : ℕ → ℕ := fun n => Nat.floor (1 / (2 * x_pt n))
  let u₀ : ℕ → ℝ := fun n => Real.pi / (2 * (K n : ℝ) * sigma n)
  let H : ℕ → ℝ → ℂ := fun n u =>
    FExcl E (Complex.exp (-(x_pt n : ℂ) + Complex.I * ((sigma n * u : ℝ) : ℂ))) *
      Complex.exp ((n : ℂ) * ((x_pt n : ℂ) - Complex.I * ((sigma n * u : ℝ) : ℂ)) -
        ((Real.pi * Real.sqrt ((n : ℝ) / 6) : ℝ) : ℂ))
  -- Asymptotic facts about `K n` and `u₀ n`:
  have hinv_x : Tendsto (fun n : ℕ => (x_pt n)⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_x_pt_zero (by filter_upwards [eventually_ge_atTop 1] with n hn; exact x_pt_pos hn))
  have hK_ge : ∀ᶠ n : ℕ in atTop, 1 / (3 * x_pt n) ≤ (K n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, (tendsto_atTop.mp hinv_x) 6] with n hn h6
    have hx := x_pt_pos hn
    have h1 : 1 ≤ 1 / (6 * x_pt n) := by
      have : (6 : ℝ) ≤ (x_pt n)⁻¹ := h6
      rw [le_inv_comm₀ (by norm_num) hx] at this
      rw [one_le_div (by positivity)]
      linarith
    have h2 : 1 / (2 * x_pt n) - 1 < (K n : ℝ) := Nat.sub_one_lt_floor _
    have h3 : 1 / (3 * x_pt n) = 1 / (2 * x_pt n) - 1 / (6 * x_pt n) := by
      field_simp [ne_of_gt hx]; ring
    linarith
  have hK_atTop : Tendsto (fun n : ℕ => (K n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop hK_ge ?_
    have : Tendsto (fun n : ℕ => (1 / 3 : ℝ) * (x_pt n)⁻¹) atTop atTop :=
      hinv_x.const_mul_atTop (by norm_num)
    exact this.congr fun n => by ring
  have hK_le : ∀ n : ℕ, 1 ≤ n → 2 * (K n : ℝ) * x_pt n ≤ 1 := by
    intro n hn
    have hx := x_pt_pos hn
    have hfl : (K n : ℝ) ≤ 1 / (2 * x_pt n) := Nat.floor_le (by positivity)
    calc
      2 * (K n : ℝ) * x_pt n = (K n : ℝ) * (2 * x_pt n) := by ring
      _ ≤ (1 / (2 * x_pt n)) * (2 * x_pt n) := mul_le_mul_of_nonneg_right hfl (by positivity)
      _ = 1 := by field_simp [ne_of_gt hx]
  have hK_big : ∀ᶠ n : ℕ in atTop, max 1 (8 * K₀) ≤ K n := by
    filter_upwards [(tendsto_atTop.mp hK_atTop) ((max 1 (8 * K₀) : ℕ) : ℝ)] with n hn
    exact_mod_cast hn
  have hu₀_atTop : Tendsto u₀ atTop atTop := by
    have hprod_zero : Tendsto (fun n : ℕ => 2 * (K n : ℝ) * sigma n) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ tendsto_sigma_div_x_pt_zero
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have := sigma_pos hn; positivity
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hx := x_pt_pos hn
        have hfl := hK_le n hn
        have hs := sigma_pos hn
        have h1 : 2 * (K n : ℝ) * sigma n = (2 * (K n : ℝ) * x_pt n) * (sigma n / x_pt n) := by
          field_simp [ne_of_gt hx]
        rw [h1]
        exact (mul_le_mul_of_nonneg_right hfl (by positivity)).trans (by rw [one_mul])
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < 2 * (K n : ℝ) * sigma n := by
      filter_upwards [eventually_ge_atTop 1, hK_big] with n hn hKb
      have hK1 : (0 : ℝ) < (K n : ℝ) := by
        have : 1 ≤ K n := le_trans (le_max_left _ _) hKb
        exact_mod_cast this
      have := sigma_pos hn
      positivity
    have hinv : Tendsto (fun n : ℕ => (2 * (K n : ℝ) * sigma n)⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hprod_zero hpos)
    simpa [u₀, div_eq_mul_inv] using hinv.const_mul_atTop Real.pi_pos
  have hu₀_le : ∀ᶠ n : ℕ in atTop, 0 < u₀ n ∧ u₀ n ≤ Real.pi / sigma n := by
    filter_upwards [eventually_ge_atTop 1, hK_big] with n hn hKb
    have hK1 : 1 ≤ K n := le_trans (le_max_left _ _) hKb
    have hK1R : (1 : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hK1
    have hs := sigma_pos hn
    refine ⟨by unfold u₀; positivity, ?_⟩
    unfold u₀
    apply div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) hs
    nlinarith
  -- Step 1: Continuity of `H n` for all `n ≥ 1`.
  have hH_cont : ∀ n : ℕ, 1 ≤ n → Continuous (H n) := by
    intro n hn
    have hq_cont : Continuous (fun u : ℝ => Complex.exp (-(x_pt n : ℂ) + Complex.I * ((sigma n * u : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.add (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
    have hF_cont : Continuous (fun u : ℝ =>
        FExcl E (Complex.exp (-(x_pt n : ℂ) + Complex.I * ((sigma n * u : ℝ) : ℂ)))) := by
      rw [continuous_iff_continuousAt]
      intro u
      have hnorm : ‖Complex.exp (-(x_pt n : ℂ) + Complex.I * ((sigma n * u : ℝ) : ℂ))‖ < 1 := by
        rw [Complex.norm_exp]; simp [Real.exp_lt_one_iff, x_pt_pos hn]
      exact ContinuousAt.comp (g := FExcl E)
        (f := fun u : ℝ => Complex.exp (-(x_pt n : ℂ) + Complex.I * ((sigma n * u : ℝ) : ℂ)))
        (continuousAt_FExcl E hnorm) hq_cont.continuousAt
    have he_cont : Continuous (fun u : ℝ =>
        Complex.exp ((n : ℂ) * ((x_pt n : ℂ) - Complex.I * ((sigma n * u : ℝ) : ℂ)) -
          ((Real.pi * Real.sqrt ((n : ℝ) / 6) : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp ((continuous_const.mul (continuous_const.sub
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))).sub
        continuous_const)
    exact hF_cont.mul he_cont
  -- Step 2: Rescaled integral identity for `(scExcl E n : ℂ) / (S_fn n : ℂ)`.
  have hint_eq : ∀ᶠ n : ℕ in atTop,
      ((scExcl E n : ℂ) / (S_fn n : ℂ)) =
        ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ((∫ u in (-u₀ n)..(u₀ n), H n u) +
           (∫ u in (-Real.pi / sigma n)..(-u₀ n), H n u) +
           (∫ u in (u₀ n)..(Real.pi / sigma n), H n u)) := by
    filter_upwards [eventually_ge_atTop 1, hu₀_le] with n hn ⟨hu0_pos, hu0_le⟩
    have hx := x_pt_pos hn
    have hs := sigma_pos hn
    have hSpos := S_fn_pos hn
    have hfour := scExcl_eq_fourier_integral E n hx
    -- Change of variable `θ = σ * u` in `∫ θ in (-π)..π`.
    let G : ℝ → ℂ := fun θ =>
      FExcl E (Complex.exp (-(x_pt n : ℂ) + Complex.I * (θ : ℂ))) *
        Complex.exp ((n : ℂ) * ((x_pt n : ℂ) - Complex.I * (θ : ℂ)))
    have hchg : ∫ u in (-Real.pi / sigma n)..(Real.pi / sigma n), G (sigma n * u) =
        (sigma n)⁻¹ • ∫ θ in (-Real.pi)..Real.pi, G θ := by
      have hcomp := intervalIntegral.integral_comp_mul_left G (a := -Real.pi / sigma n) (b := Real.pi / sigma n) (ne_of_gt hs)
      have h1 : sigma n * (-Real.pi / sigma n) = -Real.pi := by field_simp [ne_of_gt hs]
      have h2 : sigma n * (Real.pi / sigma n) = Real.pi := by field_simp [ne_of_gt hs]
      rw [h1, h2] at hcomp
      exact hcomp
    have hH_rel : ∀ u, H n u =
        Complex.exp (-((Real.pi * Real.sqrt ((n : ℝ) / 6) : ℝ) : ℂ)) * G (sigma n * u) := by
      intro u
      dsimp only [H, G]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; ring
    have hfull :
        ∫ u in (-Real.pi / sigma n)..(Real.pi / sigma n), H n u =
        Complex.exp (-((Real.pi * Real.sqrt ((n : ℝ) / 6) : ℝ) : ℂ)) *
          ((sigma n : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, G θ) := by
      simp_rw [hH_rel]
      rw [intervalIntegral.integral_const_mul, hchg, Complex.real_smul, Complex.ofReal_inv]
    have hsplit :
        ∫ u in (-Real.pi / sigma n)..(Real.pi / sigma n), H n u =
        (∫ u in (-u₀ n)..(u₀ n), H n u) +
        (∫ u in (-Real.pi / sigma n)..(-u₀ n), H n u) +
        (∫ u in (u₀ n)..(Real.pi / sigma n), H n u) := by
      have hci : ∀ a b, IntervalIntegrable (H n) volume a b := fun a b =>
        (hH_cont n hn).intervalIntegrable a b
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hci (-Real.pi / sigma n) (-u₀ n)) (hci (-u₀ n) (u₀ n))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hci (-Real.pi / sigma n) (u₀ n)) (hci (u₀ n) (Real.pi / sigma n))
      rw [← h2, ← h1]
      ring
    rw [← hsplit, hfull, hfour, S_fn_eq_sigma_mul_exp hn]
    set sq2pi : ℂ := (Real.sqrt (2 * Real.pi) : ℂ)
    set expn : ℂ := Complex.exp ((Real.pi * Real.sqrt ((n : ℝ) / 6) : ℝ) : ℂ)
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
    have hsq0 : sq2pi ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    have hs0 : (sigma n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
    have hexp0 : expn ≠ 0 := Complex.exp_ne_zero _
    have hsq_sq : sq2pi * sq2pi = 2 * (Real.pi : ℂ) := by
      dsimp only [sq2pi]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
    have hexp_inv : Complex.exp (-((Real.pi * Real.sqrt ((n : ℝ) / 6) : ℝ) : ℂ)) = expn⁻¹ :=
      Complex.exp_neg _
    rw [hexp_inv]
    have hcastS : (((sigma n / Real.sqrt (2 * Real.pi)) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) : ℝ) : ℂ) =
        ((sigma n : ℂ) / sq2pi) * expn := by
      dsimp only [sq2pi, expn]
      rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_exp]
    rw [hcastS, Complex.ofReal_div, Complex.ofReal_one]
    change (1 / (2 * (Real.pi : ℂ)) * ∫ θ in (-Real.pi)..Real.pi, G θ) / (((sigma n : ℂ) / sq2pi) * expn) =
      (1 / sq2pi) * (expn⁻¹ * ((sigma n : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, G θ))
    field_simp [hpi0, hsq0, hs0, hexp0]
    linear_combination (∫ θ in (-Real.pi)..Real.pi, G θ) * hsq_sq
  -- Step 3: Main integral converges to `(2^E.card)⁻¹ * √(2π)` via Dominated Convergence.
  set c₁ : ℝ := 1 / (9 * Real.exp 1 * Real.pi ^ 4)
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  have hmain_tendsto :
      Tendsto (fun n : ℕ => ∫ u in (-u₀ n)..(u₀ n), H n u)
        atTop (𝓝 ((((2 : ℝ) ^ E.card)⁻¹ * Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) := by
    let F_ind : ℕ → ℝ → ℂ := fun n => (Set.Ioc (-u₀ n) (u₀ n)).indicator (H n)
    have hEq_ind : ∀ᶠ n : ℕ in atTop,
        (∫ u in (-u₀ n)..(u₀ n), H n u) = ∫ u : ℝ, F_ind n u := by
      filter_upwards [hu₀_le] with n ⟨hu0_pos, _⟩
      rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_indicator measurableSet_Ioc]
    refine (Tendsto.congr' (EventuallyEq.symm hEq_ind)) ?_
    have hlim_val : (∫ u : ℝ, (((2 : ℝ) ^ E.card)⁻¹ : ℂ) * Complex.exp (-(((u ^ 2 / 2 : ℝ) : ℂ)))) =
        ((((2 : ℝ) ^ E.card)⁻¹ * Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
      rw [MeasureTheory.integral_const_mul]
      have hgauss : ∫ u : ℝ, Complex.exp (-(((u ^ 2 / 2 : ℝ) : ℂ))) = (Real.sqrt (2 * Real.pi) : ℂ) := by
        have hrew : (fun u : ℝ => Complex.exp (-(((u ^ 2 / 2 : ℝ) : ℂ)))) =
            fun u : ℝ => Complex.ofRealCLM (Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by
          ext u; simp only [Complex.ofRealCLM_apply]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [hrew, Complex.ofRealCLM.integral_comp_comm (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)),
          integral_gaussian (1 / 2 : ℝ)]
        simp only [Complex.ofRealCLM_apply]
        congr 1; ring_nf
      rw [hgauss]
      push_cast; ring
    rw [← hlim_val]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ => 2 * Real.exp (-c₁ * u ^ 2)) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (hH_cont n hn).aestronglyMeasurable.indicator measurableSet_Ioc
    · filter_upwards [eventually_ge_atTop 1, hK_big, hK_ge] with n hn hKb hKg
      refine ae_of_all _ fun u => ?_
      dsimp only [F_ind]
      by_cases hu : u ∈ Set.Ioc (-u₀ n) (u₀ n)
      · rw [Set.indicator_of_mem hu]
        have hu_abs : |u| ≤ u₀ n := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
        have hθ_abs : |sigma n * u| ≤ Real.pi / (2 * (K n : ℝ)) := by
          have hs := sigma_pos hn
          rw [abs_mul, abs_of_pos hs]
          have hK1 : (0 : ℝ) < (K n : ℝ) := by
            have : 1 ≤ K n := le_trans (le_max_left _ _) hKb
            exact_mod_cast this
          have h1 : sigma n * |u| ≤ sigma n * u₀ n := mul_le_mul_of_nonneg_left hu_abs (le_of_lt hs)
          have h2 : sigma n * u₀ n = Real.pi / (2 * (K n : ℝ)) := by
            dsimp only [u₀]; field_simp [ne_of_gt hs, ne_of_gt hK1]
          linarith
        have hK20 : 2 * K₀ ≤ K n := by have := le_trans (le_max_right 1 (8 * K₀)) hKb; omega
        have hK1 : 1 ≤ K n := le_trans (le_max_left _ _) hKb
        have hF_bd := norm_FExcl_le_norm_F_mul_exp E (x_pt_pos hn) (sigma n * u)
          (by omega) (hK_le n hn)
        have hsin_bd := sum_sin_sq_small hK20 hK1 hθ_abs
        have hnorm_H : ‖H n u‖ =
            ‖FExcl E (Complex.exp (-(x_pt n : ℂ) + Complex.I * ((sigma n * u : ℝ) : ℂ)))‖ *
            Real.exp ((n : ℝ) * x_pt n - Real.pi * Real.sqrt ((n : ℝ) / 6)) := by
          dsimp only [H]
          rw [norm_mul, Complex.norm_exp]
          congr 2
          simp
        rw [hnorm_H]
        have hAx := F_at_x_bound hn
        have hexp_c1 : c₁ * u ^ 2 ≤
            (1 / (2 * Real.exp 1)) *
              ∑ k ∈ Finset.Ico K₀ (K n), Real.sin ((2 * (k : ℝ) + 1) * (sigma n * u) / 2) ^ 2 := by
          have hKs : (K n : ℝ) ^ 3 * (sigma n * u) ^ 2 / (2 * Real.pi ^ 2) ≥
              (2 / (9 * Real.pi ^ 4)) * u ^ 2 := by
            have hx := x_pt_pos hn
            have hs2 := sigma_sq hn
            have hK3 : (1 / (3 * x_pt n)) ^ 3 ≤ (K n : ℝ) ^ 3 :=
              pow_le_pow_left₀ (by positivity) hKg 3
            calc
              (2 / (9 * Real.pi ^ 4)) * u ^ 2
                  = (1 / (3 * x_pt n)) ^ 3 * ((12 / Real.pi ^ 2) * x_pt n ^ 3 * u ^ 2) / (2 * Real.pi ^ 2) := by
                    field_simp [ne_of_gt hx, ne_of_gt Real.pi_pos]; ring
              _ = (1 / (3 * x_pt n)) ^ 3 * (sigma n * u) ^ 2 / (2 * Real.pi ^ 2) := by
                    rw [mul_pow, hs2]
              _ ≤ (K n : ℝ) ^ 3 * (sigma n * u) ^ 2 / (2 * Real.pi ^ 2) := by gcongr
          calc
            c₁ * u ^ 2 = (1 / (2 * Real.exp 1)) * ((2 / (9 * Real.pi ^ 4)) * u ^ 2) := by
              dsimp only [c₁]; ring
            _ ≤ (1 / (2 * Real.exp 1)) * ((K n : ℝ) ^ 3 * (sigma n * u) ^ 2 / (2 * Real.pi ^ 2)) :=
              mul_le_mul_of_nonneg_left hKs (by positivity)
            _ ≤ (1 / (2 * Real.exp 1)) *
                ∑ k ∈ Finset.Ico K₀ (K n), Real.sin ((2 * (k : ℝ) + 1) * (sigma n * u) / 2) ^ 2 :=
              mul_le_mul_of_nonneg_left hsin_bd (by positivity)
        calc
          ‖FExcl E (Complex.exp (-(x_pt n : ℂ) + Complex.I * ((sigma n * u : ℝ) : ℂ)))‖ *
              Real.exp ((n : ℝ) * x_pt n - Real.pi * Real.sqrt ((n : ℝ) / 6))
              ≤ (‖F (Complex.exp (-(x_pt n : ℂ)))‖ *
                  Real.exp (-(1 / (2 * Real.exp 1)) *
                    ∑ k ∈ Finset.Ico K₀ (K n), Real.sin ((2 * (k : ℝ) + 1) * (sigma n * u) / 2) ^ 2)) *
                Real.exp ((n : ℝ) * x_pt n - Real.pi * Real.sqrt ((n : ℝ) / 6)) :=
              mul_le_mul_of_nonneg_right hF_bd (le_of_lt (Real.exp_pos _))
          _ = (‖F (Complex.exp (-(x_pt n : ℂ)))‖ *
                Real.exp ((n : ℝ) * x_pt n - Real.pi * Real.sqrt ((n : ℝ) / 6))) *
              Real.exp (-(1 / (2 * Real.exp 1)) *
                ∑ k ∈ Finset.Ico K₀ (K n), Real.sin ((2 * (k : ℝ) + 1) * (sigma n * u) / 2) ^ 2) := by ring
          _ ≤ 2 * Real.exp (-c₁ * u ^ 2) :=
              mul_le_mul hAx (Real.exp_le_exp.mpr (by linarith)) (le_of_lt (Real.exp_pos _)) (by norm_num)
      · rw [Set.indicator_of_notMem hu, norm_zero]
        positivity
    · exact (integrable_exp_neg_mul_sq hc₁).const_mul 2
    · refine ae_of_all _ fun u => ?_
      -- Pointwise limit: `F_ind n u → (2^E.card)⁻¹ * exp(-u²/2)`.
      have hw_zero : Tendsto (fun n : ℕ => ((x_pt n : ℂ) - Complex.I * ((sigma n * u : ℝ) : ℂ)))
          atTop (𝓝 (0 : ℂ)) := by
        have h1 : Tendsto (fun n : ℕ => (x_pt n : ℂ)) atTop (𝓝 0) :=
          (show Tendsto Complex.ofReal (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) by simpa using Complex.continuous_ofReal.tendsto 0).comp
            tendsto_x_pt_zero
        have hsig_zero : Tendsto sigma atTop (𝓝 0) := by
          have : Tendsto (fun n : ℕ => (sigma n / x_pt n) * x_pt n) atTop (𝓝 (0 * 0)) :=
            tendsto_sigma_div_x_pt_zero.mul tendsto_x_pt_zero
          rw [mul_zero] at this
          refine this.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          exact div_mul_cancel₀ _ (ne_of_gt (x_pt_pos hn))
        have h2 : Tendsto (fun n : ℕ => Complex.I * ((sigma n * u : ℝ) : ℂ)) atTop (𝓝 0) := by
          have hsu : Tendsto (fun n : ℕ => sigma n * u) atTop (𝓝 0) := by
            simpa using hsig_zero.mul_const u
          have hsuC : Tendsto (fun n : ℕ => ((sigma n * u : ℝ) : ℂ)) atTop (𝓝 0) :=
            (show Tendsto Complex.ofReal (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) by simpa using Complex.continuous_ofReal.tendsto 0).comp hsu
          simpa using (tendsto_const_nhds (x := Complex.I)).mul hsuC
        simpa using h1.sub h2
      have hrat_zero : Tendsto (fun n : ℕ => sigma n * u / x_pt n) atTop (𝓝 0) := by
        have h := tendsto_sigma_div_x_pt_zero.mul_const u
        rw [zero_mul] at h
        exact h.congr fun n => by ring
      have hprod_E : Tendsto (fun n : ℕ =>
          ∏ k ∈ E, ((1 : ℂ) + Complex.exp (-((x_pt n : ℂ) - Complex.I * ((sigma n * u : ℝ) : ℂ))) ^ (2 * k + 1)))
          atTop (𝓝 ((2 : ℂ) ^ E.card)) := by
        have hterm : ∀ k ∈ E, Tendsto (fun n : ℕ =>
            (1 : ℂ) + Complex.exp (-((x_pt n : ℂ) - Complex.I * ((sigma n * u : ℝ) : ℂ))) ^ (2 * k + 1))
            atTop (𝓝 (2 : ℂ)) := by
          intro k _
          have hneg : Tendsto (fun n : ℕ => -((x_pt n : ℂ) - Complex.I * ((sigma n * u : ℝ) : ℂ))) atTop (𝓝 0) := by
            simpa using hw_zero.neg
          have hexp1 : Tendsto (fun n : ℕ =>
              Complex.exp (-((x_pt n : ℂ) - Complex.I * ((sigma n * u : ℝ) : ℂ)))) atTop (𝓝 1) :=
            (show Tendsto Complex.exp (𝓝 (0 : ℂ)) (𝓝 (1 : ℂ)) by simpa using Complex.continuous_exp.tendsto 0).comp hneg
          have hpow1 : Tendsto (fun n : ℕ =>
              Complex.exp (-((x_pt n : ℂ) - Complex.I * ((sigma n * u : ℝ) : ℂ))) ^ (2 * k + 1))
              atTop (𝓝 1) := by
            simpa using hexp1.pow (2 * k + 1)
          have hadd := (tendsto_const_nhds (x := (1 : ℂ))).add hpow1
          simpa [one_add_one_eq_two] using hadd
        simpa [Finset.prod_const] using tendsto_finsetProd E hterm
      have hFdual_one : Tendsto (fun n : ℕ =>
          F (Complex.exp (-(Real.pi : ℂ) ^ 2 / ((x_pt n : ℂ) - Complex.I * ((sigma n * u : ℝ) : ℂ)))))
          atTop (𝓝 1) := by
        refine F_tendsto_one_at_zero.comp ?_
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hre_atTop : Tendsto (fun n : ℕ =>
            Real.pi ^ 2 * x_pt n / (x_pt n ^ 2 + (sigma n * u) ^ 2)) atTop atTop := by
          have heq : ∀ᶠ n : ℕ in atTop,
              Real.pi ^ 2 * x_pt n / (x_pt n ^ 2 + (sigma n * u) ^ 2) =
              (Real.pi ^ 2 / (1 + (sigma n * u / x_pt n) ^ 2)) * (x_pt n)⁻¹ := by
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hx := ne_of_gt (x_pt_pos hn)
            field_simp [hx]
          refine (Tendsto.congr' (EventuallyEq.symm heq)) ?_
          have hcoef : Tendsto (fun n : ℕ => Real.pi ^ 2 / (1 + (sigma n * u / x_pt n) ^ 2))
              atTop (𝓝 (Real.pi ^ 2)) := by
            have hden : Tendsto (fun n : ℕ => 1 + (sigma n * u / x_pt n) ^ 2) atTop (𝓝 1) := by
              simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hrat_zero.pow 2)
            have hdiv := (tendsto_const_nhds (x := Real.pi ^ 2)).div hden one_ne_zero
            rw [div_one] at hdiv
            exact hdiv
          exact Filter.Tendsto.pos_mul_atTop (sq_pos_of_pos Real.pi_pos) hcoef hinv_x
        have hnorm_eq : ∀ᶠ n : ℕ in atTop,
            ‖Complex.exp (-(Real.pi : ℂ) ^ 2 / ((x_pt n : ℂ) - Complex.I * ((sigma n * u : ℝ) : ℂ)))‖ =
            Real.exp (-(Real.pi ^ 2 * x_pt n / (x_pt n ^ 2 + (sigma n * u) ^ 2))) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          rw [Complex.norm_exp]
          congr 1
          set w : ℂ := (x_pt n : ℂ) - Complex.I * ((sigma n * u : ℝ) : ℂ)
          have hrew : -(Real.pi : ℂ) ^ 2 / w = ((-Real.pi ^ 2 : ℝ) : ℂ) * w⁻¹ := by
            rw [div_eq_mul_inv]; push_cast; rfl
          rw [hrew, Complex.re_ofReal_mul, Complex.inv_re]
          have hwre : w.re = x_pt n := by simp [w]
          have hwnorm : Complex.normSq w = x_pt n ^ 2 + (sigma n * u) ^ 2 := by
            rw [Complex.normSq_apply]; simp [w]; ring
          rw [hwre, hwnorm]; ring
        refine (Tendsto.congr' (EventuallyEq.symm hnorm_eq)) ?_
        exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hre_atTop)
      have hexp_w24 : Tendsto (fun n : ℕ =>
          Complex.exp (-((x_pt n : ℂ) - Complex.I * ((sigma n * u : ℝ) : ℂ)) / 24)) atTop (𝓝 1) := by
        have harg : Tendsto (fun n : ℕ => -((x_pt n : ℂ) - Complex.I * ((sigma n * u : ℝ) : ℂ)) / 24) atTop (𝓝 0) := by
          simpa using hw_zero.neg.div_const (24 : ℂ)
        exact (show Tendsto Complex.exp (𝓝 (0 : ℂ)) (𝓝 (1 : ℂ)) by simpa using Complex.continuous_exp.tendsto 0).comp harg
      have hexp_gauss : Tendsto (fun n : ℕ =>
          Complex.exp (-((u : ℂ) ^ 2 / (2 * (1 - Complex.I * (((sigma n * u / x_pt n : ℝ) : ℂ)))))))
          atTop (𝓝 (Complex.exp (-(((u ^ 2 / 2 : ℝ) : ℂ))))) := by
        have hden : Tendsto (fun n : ℕ => 2 * (1 - Complex.I * (((sigma n * u / x_pt n : ℝ) : ℂ))))
            atTop (𝓝 (2 : ℂ)) := by
          have hratC : Tendsto (fun n : ℕ => (((sigma n * u / x_pt n : ℝ) : ℂ))) atTop (𝓝 0) :=
            (show Tendsto Complex.ofReal (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) by simpa using Complex.continuous_ofReal.tendsto 0).comp hrat_zero
          have h1 : Tendsto (fun n : ℕ => Complex.I * (((sigma n * u / x_pt n : ℝ) : ℂ))) atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds (x := Complex.I)).mul hratC
          have h2 : Tendsto (fun n : ℕ => (1 : ℂ) - Complex.I * (((sigma n * u / x_pt n : ℝ) : ℂ))) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub h1
          simpa using (tendsto_const_nhds (x := (2 : ℂ))).mul h2
        have harg : Tendsto (fun n : ℕ => -((u : ℂ) ^ 2 / (2 * (1 - Complex.I * (((sigma n * u / x_pt n : ℝ) : ℂ))))))
            atTop (𝓝 (-(((u ^ 2 / 2 : ℝ) : ℂ)))) := by
          have := ((tendsto_const_nhds (x := (u : ℂ) ^ 2)).div hden two_ne_zero).neg
          simpa using this
        exact (Complex.continuous_exp.tendsto _).comp harg
      have hH_lim : Tendsto (fun n : ℕ => H n u) atTop
          (𝓝 ((((2 : ℝ) ^ E.card)⁻¹ : ℂ) * Complex.exp (-(((u ^ 2 / 2 : ℝ) : ℂ))))) := by
        have hprod_ne : ∀ᶠ n : ℕ in atTop,
            (∏ k ∈ E, ((1 : ℂ) + Complex.exp (-((x_pt n : ℂ) - Complex.I * ((sigma n * u : ℝ) : ℂ))) ^ (2 * k + 1))) ≠ 0 := by
          have hne0 : (2 : ℂ) ^ E.card ≠ 0 := pow_ne_zero _ two_ne_zero
          exact hprod_E.eventually_ne hne0
        have hH_fac : ∀ᶠ n : ℕ in atTop,
            H n u =
              (∏ k ∈ E, ((1 : ℂ) + Complex.exp (-((x_pt n : ℂ) - Complex.I * ((sigma n * u : ℝ) : ℂ))) ^ (2 * k + 1)))⁻¹ *
              Complex.exp (-((x_pt n : ℂ) - Complex.I * ((sigma n * u : ℝ) : ℂ)) / 24) *
              F (Complex.exp (-(Real.pi : ℂ) ^ 2 / ((x_pt n : ℂ) - Complex.I * ((sigma n * u : ℝ) : ℂ)))) *
              Complex.exp (-((u : ℂ) ^ 2 / (2 * (1 - Complex.I * (((sigma n * u / x_pt n : ℝ) : ℂ)))))) := by
          filter_upwards [eventually_ge_atTop 1, hprod_ne] with n hn hpne
          set w : ℂ := (x_pt n : ℂ) - Complex.I * ((sigma n * u : ℝ) : ℂ)
          have hwre : 0 < w.re := by simp [w, x_pt_pos hn]
          have hq1 : ‖Complex.exp (-w)‖ < 1 := by
            rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_lt_one_iff.mpr (by linarith)
          have hnegw : -(x_pt n : ℂ) + Complex.I * ((sigma n * u : ℝ) : ℂ) = -w := by dsimp only [w]; ring
          have hFE := FExcl_mul_prod E hq1
          have hFExcl_eq : FExcl E (Complex.exp (-w)) =
              (∏ k ∈ E, ((1 : ℂ) + Complex.exp (-w) ^ (2 * k + 1)))⁻¹ * F (Complex.exp (-w)) := by
            rw [← hFE]; field_simp [hpne]
          dsimp only [H]
          rw [hnegw, hFExcl_eq, F_modular_self_dual hwre]
          have hcomb : Complex.exp (-w / 24 + (Real.pi : ℂ) ^ 2 / (24 * w)) *
              F (Complex.exp (-(Real.pi : ℂ) ^ 2 / w)) *
              Complex.exp ((n : ℂ) * w - ((Real.pi * Real.sqrt ((n : ℝ) / 6) : ℝ) : ℂ)) =
              Complex.exp (-w / 24) * F (Complex.exp (-(Real.pi : ℂ) ^ 2 / w)) *
              Complex.exp ((Real.pi : ℂ) ^ 2 / (24 * w) + (n : ℂ) * w - ((Real.pi * Real.sqrt ((n : ℝ) / 6) : ℝ) : ℂ)) := by
            rw [Complex.exp_add]
            have : Complex.exp ((Real.pi : ℂ) ^ 2 / (24 * w)) *
                Complex.exp ((n : ℂ) * w - ((Real.pi * Real.sqrt ((n : ℝ) / 6) : ℝ) : ℂ)) =
                Complex.exp ((Real.pi : ℂ) ^ 2 / (24 * w) + (n : ℂ) * w - ((Real.pi * Real.sqrt ((n : ℝ) / 6) : ℝ) : ℂ)) := by
              rw [← Complex.exp_add]; congr 1; ring
            rw [← this]; ring
          rw [mul_assoc, hcomb, exponent_saddle_identity hn u]
          ring
        refine (Tendsto.congr' (EventuallyEq.symm hH_fac)) ?_
        have hcomb_lim := ((hprod_E.inv₀ (pow_ne_zero _ two_ne_zero)).mul hexp_w24).mul hFdual_one |>.mul hexp_gauss
        simpa using hcomb_lim
      refine hH_lim.congr' ?_
      filter_upwards [(tendsto_atTop.mp hu₀_atTop) (|u| + 1)] with n hn
      have hmem : u ∈ Set.Ioc (-u₀ n) (u₀ n) := by
        have h1 := neg_abs_le u
        have h2 := le_abs_self u
        exact ⟨by linarith, by linarith⟩
      exact (Set.indicator_of_mem hmem (H n)).symm
  -- Step 4: Tail integrals vanish exponentially as `n → ∞`.
  have htail_bound : ∀ᶠ n : ℕ in atTop,
      ∀ u : ℝ, u₀ n ≤ |u| → |u| ≤ Real.pi / sigma n →
        ‖H n u‖ ≤ 2 * Real.exp (-(K n : ℝ) / (16 * Real.exp 1)) := by
    filter_upwards [eventually_ge_atTop 1, hK_big] with n hn hKb u hlo hhi
    have hs := sigma_pos hn
    have hK1 : 1 ≤ K n := le_trans (le_max_left _ _) hKb
    have hK8 : 8 * K₀ ≤ K n := le_trans (le_max_right _ _) hKb
    have hK1R : (0 : ℝ) < (K n : ℝ) := by exact_mod_cast hK1
    have hθ_lo : Real.pi / (2 * (K n : ℝ)) ≤ |sigma n * u| := by
      rw [abs_mul, abs_of_pos hs]
      have h1 : sigma n * u₀ n ≤ sigma n * |u| := mul_le_mul_of_nonneg_left hlo (le_of_lt hs)
      have h2 : sigma n * u₀ n = Real.pi / (2 * (K n : ℝ)) := by
        dsimp only [u₀]; field_simp [ne_of_gt hs, ne_of_gt hK1R]
      linarith
    have hθ_hi : |sigma n * u| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos hs]
      have h1 : sigma n * |u| ≤ sigma n * (Real.pi / sigma n) := mul_le_mul_of_nonneg_left hhi (le_of_lt hs)
      have h2 : sigma n * (Real.pi / sigma n) = Real.pi := mul_div_cancel₀ _ (ne_of_gt hs)
      linarith
    have hF_bd := norm_FExcl_le_norm_F_mul_exp E (x_pt_pos hn) (sigma n * u)
      (by omega) (hK_le n hn)
    have hdir := sum_sin_sq_large hK1 hθ_lo hθ_hi
    have hdrop : ∑ k ∈ Finset.range K₀, Real.sin ((2 * (k : ℝ) + 1) * (sigma n * u) / 2) ^ 2 ≤ (K₀ : ℝ) := by
      calc
        ∑ k ∈ Finset.range K₀, Real.sin ((2 * (k : ℝ) + 1) * (sigma n * u) / 2) ^ 2
            ≤ ∑ _k ∈ Finset.range K₀, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
              have := Real.sin_sq_le_one ((2 * (k : ℝ) + 1) * (sigma n * u) / 2); linarith
        _ = (K₀ : ℝ) := by simp
    have hsplit_sum :
        (∑ k ∈ Finset.range (K n), Real.sin ((2 * (k : ℝ) + 1) * (sigma n * u) / 2) ^ 2) =
        (∑ k ∈ Finset.range K₀, Real.sin ((2 * (k : ℝ) + 1) * (sigma n * u) / 2) ^ 2) +
        (∑ k ∈ Finset.Ico K₀ (K n), Real.sin ((2 * (k : ℝ) + 1) * (sigma n * u) / 2) ^ 2) := by
      rw [← Finset.sum_union]
      · congr 1; ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      · rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hsum_Ico : (K n : ℝ) / 8 ≤
        ∑ k ∈ Finset.Ico K₀ (K n), Real.sin ((2 * (k : ℝ) + 1) * (sigma n * u) / 2) ^ 2 := by
      have h8R : 8 * (K₀ : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hK8
      linarith
    have hnorm_H : ‖H n u‖ =
        ‖FExcl E (Complex.exp (-(x_pt n : ℂ) + Complex.I * ((sigma n * u : ℝ) : ℂ)))‖ *
        Real.exp ((n : ℝ) * x_pt n - Real.pi * Real.sqrt ((n : ℝ) / 6)) := by
      dsimp only [H]; rw [norm_mul, Complex.norm_exp]; congr 2; simp
    rw [hnorm_H]
    have hAx := F_at_x_bound hn
    calc
      ‖FExcl E (Complex.exp (-(x_pt n : ℂ) + Complex.I * ((sigma n * u : ℝ) : ℂ)))‖ *
          Real.exp ((n : ℝ) * x_pt n - Real.pi * Real.sqrt ((n : ℝ) / 6))
          ≤ (‖F (Complex.exp (-(x_pt n : ℂ)))‖ *
              Real.exp (-(1 / (2 * Real.exp 1)) *
                ∑ k ∈ Finset.Ico K₀ (K n), Real.sin ((2 * (k : ℝ) + 1) * (sigma n * u) / 2) ^ 2)) *
            Real.exp ((n : ℝ) * x_pt n - Real.pi * Real.sqrt ((n : ℝ) / 6)) :=
          mul_le_mul_of_nonneg_right hF_bd (le_of_lt (Real.exp_pos _))
      _ = (‖F (Complex.exp (-(x_pt n : ℂ)))‖ *
            Real.exp ((n : ℝ) * x_pt n - Real.pi * Real.sqrt ((n : ℝ) / 6))) *
          Real.exp (-(1 / (2 * Real.exp 1)) *
            ∑ k ∈ Finset.Ico K₀ (K n), Real.sin ((2 * (k : ℝ) + 1) * (sigma n * u) / 2) ^ 2) := by ring
      _ ≤ 2 * Real.exp (-(K n : ℝ) / (16 * Real.exp 1)) := by
          refine mul_le_mul hAx (Real.exp_le_exp.mpr ?_) (le_of_lt (Real.exp_pos _)) (by norm_num)
          have h1 : (K n : ℝ) / (16 * Real.exp 1) = (1 / (2 * Real.exp 1)) * ((K n : ℝ) / 8) := by ring
          have h2 : (1 / (2 * Real.exp 1)) * ((K n : ℝ) / 8) ≤
              (1 / (2 * Real.exp 1)) *
                ∑ k ∈ Finset.Ico K₀ (K n), Real.sin ((2 * (k : ℝ) + 1) * (sigma n * u) / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_Ico (by positivity)
          rw [neg_div, neg_mul]
          linarith
  have htail_zero_bound :
      Tendsto (fun n : ℕ => (2 * Real.pi / sigma n) * Real.exp (-(K n : ℝ) / (16 * Real.exp 1)))
        atTop (𝓝 0) := by
    set c₂ : ℝ := 1 / (48 * Real.exp 1)
    have hc₂ : 0 < c₂ := by dsimp only [c₂]; positivity
    have hdom : Tendsto (fun n : ℕ =>
        (2 * Real.pi ^ 2 / (Real.sqrt 12 * c₂ ^ 2)) * ((c₂ * (x_pt n)⁻¹) ^ 2 * Real.exp (-(c₂ * (x_pt n)⁻¹))))
        atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ => c₂ * (x_pt n)⁻¹) atTop atTop := hinv_x.const_mul_atTop hc₂
      have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ht
      simpa using tendsto_const_nhds.mul h0
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have := sigma_pos hn; positivity
    · filter_upwards [eventually_ge_atTop 1, hK_ge, (tendsto_atTop.mp hinv_x) 1] with n hn hKg hx1
      have hx := x_pt_pos hn
      have hs := sigma_pos hn
      have hxle1 : x_pt n ≤ 1 := by
        have : (1 : ℝ) ≤ (x_pt n)⁻¹ := hx1
        rwa [le_inv_comm₀ zero_lt_one hx, inv_one] at this
      have hsig_lb : (Real.sqrt 12 / Real.pi) * x_pt n ^ 2 ≤ sigma n := by
        unfold sigma
        have hsq : x_pt n ≤ Real.sqrt (x_pt n) := by
          have : x_pt n ^ 2 ≤ x_pt n := by nlinarith
          calc x_pt n = Real.sqrt (x_pt n ^ 2) := (Real.sqrt_sq (le_of_lt hx)).symm
            _ ≤ Real.sqrt (x_pt n) := Real.sqrt_le_sqrt this
        have hmul := mul_le_mul_of_nonneg_left hsq (le_of_lt hx)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ Real.sqrt 12 / Real.pi)
        linarith
      have hdiv : 2 * Real.pi / sigma n ≤ (2 * Real.pi ^ 2 / Real.sqrt 12) * (x_pt n)⁻¹ ^ 2 := by
        calc
          2 * Real.pi / sigma n
              ≤ 2 * Real.pi / ((Real.sqrt 12 / Real.pi) * x_pt n ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hsig_lb
          _ = (2 * Real.pi ^ 2 / Real.sqrt 12) * (x_pt n)⁻¹ ^ 2 := by
                field_simp [ne_of_gt hx, ne_of_gt Real.pi_pos, ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 12))]
      have hexp_le : Real.exp (-(K n : ℝ) / (16 * Real.exp 1)) ≤ Real.exp (-(c₂ * (x_pt n)⁻¹)) := by
        apply Real.exp_le_exp.mpr
        have h1 : c₂ * (x_pt n)⁻¹ = (1 / (3 * x_pt n)) / (16 * Real.exp 1) := by
          dsimp only [c₂]; field_simp [ne_of_gt hx, ne_of_gt (Real.exp_pos 1)]; ring
        have h2 : (1 / (3 * x_pt n)) / (16 * Real.exp 1) ≤ (K n : ℝ) / (16 * Real.exp 1) :=
          div_le_div_of_nonneg_right hKg (by positivity)
        rw [neg_div]
        linarith
      calc
        (2 * Real.pi / sigma n) * Real.exp (-(K n : ℝ) / (16 * Real.exp 1))
            ≤ ((2 * Real.pi ^ 2 / Real.sqrt 12) * (x_pt n)⁻¹ ^ 2) * Real.exp (-(c₂ * (x_pt n)⁻¹)) :=
              mul_le_mul hdiv hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
        _ = (2 * Real.pi ^ 2 / (Real.sqrt 12 * c₂ ^ 2)) *
              ((c₂ * (x_pt n)⁻¹) ^ 2 * Real.exp (-(c₂ * (x_pt n)⁻¹))) := by
              field_simp [ne_of_gt hc₂]
  have htail_pos_zero : Tendsto (fun n : ℕ => ∫ u in (u₀ n)..(Real.pi / sigma n), H n u) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ htail_zero_bound
    filter_upwards [eventually_ge_atTop 1, hu₀_le, htail_bound] with n hn ⟨hu0_pos, hu0_le⟩ htb
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := u₀ n) (b := Real.pi / sigma n)
      (C := 2 * Real.exp (-(K n : ℝ) / (16 * Real.exp 1))) (f := H n) fun u hu => by
        rw [Set.uIoc_of_le hu0_le] at hu
        have hu_abs : |u| = u := abs_of_nonneg (by linarith [hu.1])
        exact htb u (by linarith [hu.1]) (by linarith [hu.2])
    calc
      ‖∫ u in (u₀ n)..(Real.pi / sigma n), H n u‖
          ≤ 2 * Real.exp (-(K n : ℝ) / (16 * Real.exp 1)) * |Real.pi / sigma n - u₀ n| := hbd
      _ ≤ 2 * Real.exp (-(K n : ℝ) / (16 * Real.exp 1)) * (Real.pi / sigma n) := by
            rw [abs_of_nonneg (by linarith)]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 * Real.pi / sigma n) * Real.exp (-(K n : ℝ) / (16 * Real.exp 1)) := by ring
  have htail_neg_zero : Tendsto (fun n : ℕ => ∫ u in (-Real.pi / sigma n)..(-u₀ n), H n u) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ htail_zero_bound
    filter_upwards [eventually_ge_atTop 1, hu₀_le, htail_bound] with n hn ⟨hu0_pos, hu0_le⟩ htb
    have hle' : -Real.pi / sigma n ≤ -u₀ n := by rw [neg_div]; linarith
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi / sigma n) (b := -u₀ n)
      (C := 2 * Real.exp (-(K n : ℝ) / (16 * Real.exp 1))) (f := H n) fun u hu => by
        rw [Set.uIoc_of_le hle'] at hu
        have hu_abs : |u| = -u := abs_of_nonpos (by linarith [hu.2])
        rw [neg_div] at hu
        exact htb u (by linarith [hu.2]) (by linarith [hu.1])
    calc
      ‖∫ u in (-Real.pi / sigma n)..(-u₀ n), H n u‖
          ≤ 2 * Real.exp (-(K n : ℝ) / (16 * Real.exp 1)) * |-u₀ n - -Real.pi / sigma n| := hbd
      _ ≤ 2 * Real.exp (-(K n : ℝ) / (16 * Real.exp 1)) * (Real.pi / sigma n) := by
            have habs_eq : |-u₀ n - -Real.pi / sigma n| = Real.pi / sigma n - u₀ n := by
              rw [neg_div, sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
            rw [habs_eq]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 * Real.pi / sigma n) * Real.exp (-(K n : ℝ) / (16 * Real.exp 1)) := by ring
  -- Step 5: Combine and take real parts.
  have hC_lim : Tendsto (fun n : ℕ => (scExcl E n : ℂ) / (S_fn n : ℂ)) atTop
      (𝓝 ((((2 : ℝ) ^ E.card)⁻¹ : ℝ) : ℂ)) := by
    refine (Tendsto.congr' (EventuallyEq.symm hint_eq)) ?_
    have hsum := (hmain_tendsto.add htail_neg_zero).add htail_pos_zero
    have hmul := (tendsto_const_nhds (x := ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ))).mul hsum
    have hval : ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        (((((2 : ℝ) ^ E.card)⁻¹ * Real.sqrt (2 * Real.pi) : ℝ) : ℂ) + 0 + 0) =
        ((((2 : ℝ) ^ E.card)⁻¹ : ℝ) : ℂ) := by
      have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      rw [add_zero, add_zero, ← Complex.ofReal_mul]
      congr 1
      field_simp [hsq]
    rwa [hval] at hmul
  have hR_lim := (Complex.continuous_re.tendsto _).comp hC_lim
  refine hR_lim.congr fun n => ?_
  simp

/-!
## Module 4: Real-analysis convolution asymptotic and final proof of `H1`
-/

lemma tendsto_S_fn_shift (t : ℕ) :
    Tendsto (fun n : ℕ => S_fn (n - t) / S_fn n) atTop (𝓝 1) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      S_fn (n - t) / S_fn n =
        (((n : ℝ) / ((n - t : ℕ) : ℝ)) ^ ((3 : ℝ) / 4)) *
          Real.exp (Real.pi * (Real.sqrt (((n - t : ℕ) : ℝ) / 6) - Real.sqrt ((n : ℝ) / 6))) := by
    filter_upwards [eventually_ge_atTop (t + 1)] with n hn
    have hnt1 : 1 ≤ n - t := by omega
    have hn1 : 1 ≤ n := by omega
    rw [S_fn_explicit hnt1, S_fn_explicit hn1]
    have h24 : (24 : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnt0 : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast hnt1
    have hrpow : ((n : ℝ) / ((n - t : ℕ) : ℝ)) ^ ((3 : ℝ) / 4) =
        (n : ℝ) ^ ((3 : ℝ) / 4) / ((n - t : ℕ) : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.div_rpow (le_of_lt hn0) (le_of_lt hnt0) _
    rw [hrpow, mul_sub, Real.exp_sub]
    have h1 : ((n - t : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hnt0 _)
    have h2 : (n : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn0 _)
    have h3 : Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) ≠ 0 := ne_of_gt (Real.exp_pos _)
    field_simp [h24, h1, h2, h3]
  refine (Tendsto.congr' (EventuallyEq.symm heq)) ?_
  have hrat : Tendsto (fun n : ℕ => ((n - t : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 : ∀ᶠ n : ℕ in atTop, ((n - t : ℕ) : ℝ) / (n : ℝ) = 1 - (t : ℝ) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (t + 1)] with n hn
      have hsub : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := Nat.cast_sub (by omega)
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      rw [hsub, sub_div, div_self hn0]
    refine (Tendsto.congr' (EventuallyEq.symm h1)) ?_
    have ht0 : Tendsto (fun n : ℕ => (t : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht0
  have hfac1 : Tendsto (fun n : ℕ => ((n : ℝ) / ((n - t : ℕ) : ℝ)) ^ ((3 : ℝ) / 4)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => (((n - t : ℕ) : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using hrat.inv₀ one_ne_zero
    have hinv' : Tendsto (fun n : ℕ => (n : ℝ) / ((n - t : ℕ) : ℝ)) atTop (𝓝 1) :=
      hinv.congr fun n => by rw [inv_div]
    have hcont : Tendsto (fun x : ℝ => x ^ ((3 : ℝ) / 4)) (𝓝 1) (𝓝 1) := by
      simpa [Real.one_rpow] using (Real.continuousAt_rpow_const 1 ((3 : ℝ) / 4) (Or.inl one_ne_zero)).tendsto
    exact hcont.comp hinv'
  have hexp_arg : Tendsto (fun n : ℕ =>
      Real.pi * (Real.sqrt (((n - t : ℕ) : ℝ) / 6) - Real.sqrt ((n : ℝ) / 6))) atTop (𝓝 0) := by
    have hdiff_zero : Tendsto (fun n : ℕ =>
        Real.sqrt (((n - t : ℕ) : ℝ) / 6) - Real.sqrt ((n : ℝ) / 6)) atTop (𝓝 0) := by
      have hdom : Tendsto (fun n : ℕ => (t : ℝ) / (6 * Real.sqrt ((n : ℝ) / 6))) atTop (𝓝 0) := by
        have hinf : Tendsto (fun n : ℕ => 6 * Real.sqrt ((n : ℝ) / 6)) atTop atTop :=
          (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 6))).const_mul_atTop (by norm_num)
        exact tendsto_const_nhds.div_atTop hinf
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_ge_atTop (t + 1)] with n hn
      have hle : ((n - t : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n t
      have hsub : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := Nat.cast_sub (by omega)
      have hsq_le : Real.sqrt (((n - t : ℕ) : ℝ) / 6) ≤ Real.sqrt ((n : ℝ) / 6) :=
        Real.sqrt_le_sqrt (by linarith)
      have hpos : 0 < Real.sqrt ((n : ℝ) / 6) := Real.sqrt_pos.mpr (by
        have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        positivity)
      have hsum_pos : 0 < Real.sqrt ((n : ℝ) / 6) + Real.sqrt (((n - t : ℕ) : ℝ) / 6) := by positivity
      have hid : Real.sqrt ((n : ℝ) / 6) - Real.sqrt (((n - t : ℕ) : ℝ) / 6) =
          ((t : ℝ) / 6) / (Real.sqrt ((n : ℝ) / 6) + Real.sqrt (((n - t : ℕ) : ℝ) / 6)) := by
        rw [eq_div_iff (ne_of_gt hsum_pos)]
        have h1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) / 6)
        have h2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((n - t : ℕ) : ℝ) / 6)
        nlinarith [h1, h2, hsub]
      rw [Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub, hid]
      calc
        ((t : ℝ) / 6) / (Real.sqrt ((n : ℝ) / 6) + Real.sqrt (((n - t : ℕ) : ℝ) / 6))
            ≤ ((t : ℝ) / 6) / Real.sqrt ((n : ℝ) / 6) :=
              div_le_div_of_nonneg_left (by positivity) hpos (by linarith [Real.sqrt_nonneg (((n - t : ℕ) : ℝ) / 6)])
        _ = (t : ℝ) / (6 * Real.sqrt ((n : ℝ) / 6)) := by ring
    simpa using (tendsto_const_nhds (x := Real.pi)).mul hdiff_zero
  have hfac2 : Tendsto (fun n : ℕ =>
      Real.exp (Real.pi * (Real.sqrt (((n - t : ℕ) : ℝ) / 6) - Real.sqrt ((n : ℝ) / 6)))) atTop (𝓝 1) := by
    have hexp0 : Tendsto Real.exp (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by simpa [Real.exp_zero] using Real.continuous_exp.tendsto 0
    exact hexp0.comp hexp_arg
  simpa using hfac1.mul hfac2

lemma tendsto_countIn_div_S {t : ℕ} (ht : Odd t) :
    Tendsto (fun n : ℕ => (countIn n t : ℝ) / S_fn n) atTop (𝓝 (1 / 2 : ℝ)) := by
  obtain ⟨k₀, rfl⟩ := ht
  have heq : ∀ᶠ n : ℕ in atTop,
      (countIn n (2 * k₀ + 1) : ℝ) / S_fn n =
        ((scExcl {k₀} (n - (2 * k₀ + 1)) : ℝ) / S_fn (n - (2 * k₀ + 1))) *
          (S_fn (n - (2 * k₀ + 1)) / S_fn n) := by
    filter_upwards [eventually_ge_atTop (2 * k₀ + 2)] with n hn
    have hsub : n = (n - (2 * k₀ + 1)) + (2 * k₀ + 1) := by omega
    have hcnt : countIn n (2 * k₀ + 1) = scExcl {k₀} (n - (2 * k₀ + 1)) := by
      conv_lhs => rw [hsub]
      exact countIn_add_odd_eq_scExcl k₀ _
    rw [hcnt]
    have hS0 : S_fn (n - (2 * k₀ + 1)) ≠ 0 := ne_of_gt (S_fn_pos (by omega))
    field_simp [hS0]
  refine (Tendsto.congr' (EventuallyEq.symm heq)) ?_
  have hshift : Tendsto (fun n : ℕ => n - (2 * k₀ + 1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b + (2 * k₀ + 1), fun n hn => by omega⟩
  have h1 : Tendsto (fun n : ℕ => (scExcl {k₀} (n - (2 * k₀ + 1)) : ℝ) / S_fn (n - (2 * k₀ + 1)))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have hbase : Tendsto (fun n : ℕ => (scExcl {k₀} n : ℝ) / S_fn n) atTop (𝓝 (1 / 2 : ℝ)) := by
      simpa using tendsto_scExcl_div_S {k₀}
    exact hbase.comp hshift
  simpa using h1.mul (tendsto_S_fn_shift (2 * k₀ + 1))

lemma tendsto_x_div_one_sub_exp {a : ℝ} (ha : 0 < a) {u : ℕ → ℝ}
    (hu_pos : ∀ᶠ n in atTop, 0 < u n) (hu_zero : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => u n / (1 - Real.exp (-a * u n))) atTop (𝓝 (1 / a)) := by
  have hd : HasDerivAt (fun x : ℝ => Real.exp (-a * x)) (-a) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => -a * x) (-a) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-a)
    simpa using h1.exp
  have hslope : Tendsto (fun x : ℝ => (1 - Real.exp (-a * x)) / x) (𝓝[≠] 0) (𝓝 a) := by
    have h0 := hd.tendsto_slope_zero
    have hneg := h0.neg
    simp only [neg_neg] at hneg
    refine hneg.congr fun x => ?_
    simp only [smul_eq_mul, Real.exp_zero, mul_zero, zero_add]
    ring
  have hu_nhds : Tendsto u atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_zero
      (hu_pos.mono fun _ h => ne_of_gt h)
  have hcomp : Tendsto (fun n : ℕ => (1 - Real.exp (-a * u n)) / u n) atTop (𝓝 a) :=
    hslope.comp hu_nhds
  have hinv := hcomp.inv₀ (ne_of_gt ha)
  rw [← one_div] at hinv
  exact hinv.congr fun n => by rw [inv_div]

lemma geom_sum_Icc_one {r : ℝ} (hr : r ≠ 1) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, r ^ j = r * (1 - r ^ N) / (1 - r) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
    field_simp [h1r]
    ring

noncomputable def stepJ1 (n : ℕ) : ℕ :=
  Nat.floor (Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)))

lemma tendsto_stepJ1_mul_x_pt : Tendsto (fun n : ℕ => (stepJ1 n : ℝ) * x_pt n) atTop atTop := by
  have hq4_atTop : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlow : Tendsto (fun n : ℕ => (Real.pi / Real.sqrt 24) * Real.sqrt (Real.sqrt (n : ℝ)) - Real.pi)
      atTop atTop :=
    (hq4_atTop.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hx := x_pt_pos hn
  have hfl : Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) - 1 ≤ (stepJ1 n : ℝ) :=
    le_of_lt (Nat.sub_one_lt_floor _)
  have hmul := mul_le_mul_of_nonneg_right hfl (le_of_lt hx)
  have hprod : Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) * x_pt n =
      (Real.pi / Real.sqrt 24) * Real.sqrt (Real.sqrt (n : ℝ)) := by
    unfold x_pt
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24)]
    have hsqn : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hn))
    field_simp [hsqn, ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 24))]
  have hx_le : x_pt n ≤ Real.pi := by
    unfold x_pt
    have h1 : (1 : ℝ) ≤ Real.sqrt (24 * (n : ℝ)) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    exact div_le_self (le_of_lt Real.pi_pos) h1
  nlinarith

lemma tendsto_stepJ1_div_n (d : ℕ) :
    Tendsto (fun n : ℕ => (d : ℝ) * (stepJ1 n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hq4_atTop : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hdom : Tendsto (fun n : ℕ => (d : ℝ) / Real.sqrt (Real.sqrt (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hq4_atTop
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_ge_atTop 1] with n hn; positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hfl : (stepJ1 n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) :=
      Nat.floor_le (by positivity)
    have hsq4 : Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ)) = Real.sqrt (n : ℝ) :=
      Real.mul_self_sqrt (Real.sqrt_nonneg _)
    have hsq2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hn0)
    calc
      (d : ℝ) * (stepJ1 n : ℝ) / (n : ℝ)
          ≤ (d : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) / (n : ℝ) := by gcongr
      _ = (d : ℝ) / Real.sqrt (Real.sqrt (n : ℝ)) := by
            have hq0 : Real.sqrt (Real.sqrt (n : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn0))
            field_simp [ne_of_gt hn0, hq0]
            linear_combination (d : ℝ) * Real.sqrt (n : ℝ) * hsq4 + (d : ℝ) * hsq2

lemma eventually_stepJ1_bounds {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ stepJ1 n ∧ stepJ1 n ≤ n / (2 * d) ∧ n / (2 * d) ≤ n / d := by
  have h1 : ∀ᶠ n : ℕ in atTop, (d : ℝ) * (stepJ1 n : ℝ) / (n : ℝ) < 1 / 4 :=
    (tendsto_order.mp (tendsto_stepJ1_div_n d)).2 (1 / 4) (by norm_num)
  filter_upwards [eventually_ge_atTop (4 * d + 1), h1] with n hn h4
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hJ1_ge1 : 1 ≤ stepJ1 n := by
    apply Nat.le_floor
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hs1 : 1 ≤ Real.sqrt (n : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
    have hs2 : 1 ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs1
    push_cast
    nlinarith
  have hJ1_le_J : stepJ1 n ≤ n / (2 * d) := by
    have hlt : (d : ℝ) * (stepJ1 n : ℝ) < (n : ℝ) / 4 := by
      have := (div_lt_iff₀ hn0).mp h4
      linarith
    have hnat : 4 * d * stepJ1 n ≤ n := by
      have : ((4 * d * stepJ1 n : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      exact_mod_cast this
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hmul : stepJ1 n * (2 * d) ≤ 4 * d * stepJ1 n := by
      have hrew : 4 * d * stepJ1 n = 2 * (stepJ1 n * (2 * d)) := by ring
      omega
    omega
  have hJ_le : n / (2 * d) ≤ n / d := Nat.div_le_div_left (by omega) (by omega)
  exact ⟨hJ1_ge1, hJ1_le_J, hJ_le⟩

lemma step_sum_piece3 {d : ℕ} (hd : 1 ≤ d) {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    {L : ℝ} (hf : Tendsto (fun n : ℕ => f n / S_fn n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.Ioc (n / (2 * d)) (n / d), f (n - d * j)) / M_fn n)
      atTop (𝓝 0) := by
  have hf_bdd : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ k : ℕ, f k ≤ C₀ * (1 + Real.exp (Real.pi * Real.sqrt ((k : ℝ) / 6))) := by
    have hev : ∀ᶠ k : ℕ in atTop, f k / S_fn k ≤ |L| + 1 :=
      ((tendsto_order.mp hf).2 (|L| + 1) (by linarith [le_abs_self L])).mono fun _ h => le_of_lt h
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    let C₁ := max (|L| + 1) (∑ k ∈ Finset.range (N₀ + 1), f k)
    have hC1_nonneg : 0 ≤ C₁ := le_trans (by positivity) (le_max_left _ _)
    refine ⟨C₁ + 1, by linarith, fun k => ?_⟩
    by_cases hk : N₀ + 1 ≤ k
    · have hk1 : 1 ≤ k := by omega
      have hfk : f k ≤ (|L| + 1) * S_fn k := (div_le_iff₀ (S_fn_pos hk1)).mp (hN₀ k (by omega))
      have hS_le : S_fn k ≤ Real.exp (Real.pi * Real.sqrt ((k : ℝ) / 6)) := by
        rw [S_fn_explicit hk1]
        have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hpref : 1 / (2 * (24 : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ) ^ ((3 : ℝ) / 4)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have h24 : (1 : ℝ) ≤ (24 : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by norm_num) (by norm_num)
          have hkR : (1 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by exact_mod_cast hk1) (by norm_num)
          nlinarith
        calc
          1 / (2 * (24 : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ) ^ ((3 : ℝ) / 4)) *
              Real.exp (Real.pi * Real.sqrt ((k : ℝ) / 6))
              ≤ 1 * Real.exp (Real.pi * Real.sqrt ((k : ℝ) / 6)) :=
                mul_le_mul_of_nonneg_right hpref (le_of_lt (Real.exp_pos _))
          _ = Real.exp (Real.pi * Real.sqrt ((k : ℝ) / 6)) := one_mul _
      have hleC : |L| + 1 ≤ C₁ + 1 := by linarith [le_max_left (|L| + 1) (∑ k ∈ Finset.range (N₀ + 1), f k)]
      have hexp0 : 0 < Real.exp (Real.pi * Real.sqrt ((k : ℝ) / 6)) := Real.exp_pos _
      calc
        f k ≤ (|L| + 1) * S_fn k := hfk
        _ ≤ (|L| + 1) * Real.exp (Real.pi * Real.sqrt ((k : ℝ) / 6)) :=
              mul_le_mul_of_nonneg_left hS_le (by positivity)
        _ ≤ (C₁ + 1) * (1 + Real.exp (Real.pi * Real.sqrt ((k : ℝ) / 6))) := by nlinarith
    · have hk_mem : k ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
      have hfk : f k ≤ ∑ m ∈ Finset.range (N₀ + 1), f m :=
        Finset.single_le_sum (fun m _ => hf0 m) hk_mem
      have hleC : ∑ m ∈ Finset.range (N₀ + 1), f m ≤ C₁ + 1 := by
        linarith [le_max_right (|L| + 1) (∑ m ∈ Finset.range (N₀ + 1), f m)]
      have hexp0 : 0 < Real.exp (Real.pi * Real.sqrt ((k : ℝ) / 6)) := Real.exp_pos _
      nlinarith
  obtain ⟨C₀, hC₀, hfC₀⟩ := hf_bdd
  set γ : ℝ := Real.pi * (1 / Real.sqrt 6 - 1 / Real.sqrt 12)
  have hγ : 0 < γ := by
    have hlt : Real.sqrt 6 < Real.sqrt 12 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hinv : 1 / Real.sqrt 12 < 1 / Real.sqrt 6 :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by norm_num)) hlt
    exact mul_pos Real.pi_pos (sub_pos.mpr hinv)
  set C_M : ℝ := (2 * Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 4)) / (3 : ℝ) ^ ((1 : ℝ) / 4)
  have hCM : 0 < C_M := by positivity
  have hdom : Tendsto (fun n : ℕ =>
      (2 * C₀ * C_M / γ ^ 4) * ((γ * Real.sqrt (n : ℝ)) ^ 4 * Real.exp (-(γ * Real.sqrt (n : ℝ)))))
      atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => γ * Real.sqrt (n : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hγ
    simpa using tendsto_const_nhds.mul ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp ht)
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (Finset.sum_nonneg fun j _ => hf0 _) (le_of_lt (M_fn_pos hn))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hterm_le : ∀ j ∈ Finset.Ioc (n / (2 * d)) (n / d),
        f (n - d * j) ≤ 2 * C₀ * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 12)) := by
      intro j hj
      simp only [Finset.mem_Ioc] at hj
      have hgt : n / (2 * d) < j := hj.1
      have hdj : n < 2 * (d * j) := by
        have h1 : n / (2 * d) + 1 ≤ j := hgt
        have hdiv := Nat.lt_mul_div_succ n (show 0 < 2 * d by omega)
        have hrew : 2 * d * j = 2 * (d * j) := by ring
        nlinarith
      have hsub_le : ((n - d * j : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        have h2 : 2 * (n - d * j) ≤ n := by omega
        have h2R : (2 : ℝ) * ((n - d * j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
        linarith
      have hsq_le : Real.sqrt (((n - d * j : ℕ) : ℝ) / 6) ≤ Real.sqrt ((n : ℝ) / 12) :=
        Real.sqrt_le_sqrt (by linarith)
      have hexp_le : Real.exp (Real.pi * Real.sqrt (((n - d * j : ℕ) : ℝ) / 6)) ≤
          Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 12)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq_le (le_of_lt Real.pi_pos))
      have hexp1 : 1 ≤ Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 12)) := Real.one_le_exp (by positivity)
      have hfk := hfC₀ (n - d * j)
      nlinarith
    have hsum_le : ∑ j ∈ Finset.Ioc (n / (2 * d)) (n / d), f (n - d * j) ≤
        (n : ℝ) * (2 * C₀ * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 12))) := by
      calc
        ∑ j ∈ Finset.Ioc (n / (2 * d)) (n / d), f (n - d * j)
            ≤ ∑ _j ∈ Finset.Ioc (n / (2 * d)) (n / d), (2 * C₀ * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 12))) :=
              Finset.sum_le_sum hterm_le
        _ = ((Finset.Ioc (n / (2 * d)) (n / d)).card : ℝ) * (2 * C₀ * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 12))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (2 * C₀ * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 12))) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              rw [Nat.card_Ioc]
              have : n / d - n / (2 * d) ≤ n := le_trans (Nat.sub_le _ _) (Nat.div_le_self n d)
              exact_mod_cast this
    have hM_inv : (M_fn n)⁻¹ =
        C_M * (n : ℝ) ^ ((1 : ℝ) / 4) * Real.exp (-(Real.pi * Real.sqrt ((n : ℝ) / 6))) := by
      unfold M_fn; dsimp only [C_M]; rw [Real.exp_neg]
      have h3 : (3 : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
      have h2 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
      have hn4 : (n : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn0 _)
      have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hexp0 : Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) ≠ 0 := ne_of_gt (Real.exp_pos _)
      field_simp [h3, h2, hn4, hpi0, hexp0]
    have hn4_le : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    have hexp_diff : Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 12)) *
        Real.exp (-(Real.pi * Real.sqrt ((n : ℝ) / 6))) = Real.exp (-(γ * Real.sqrt (n : ℝ))) := by
      rw [← Real.exp_add]; congr 1
      rw [Real.sqrt_div (le_of_lt hn0), Real.sqrt_div (le_of_lt hn0)]
      dsimp only [γ]; ring
    have hsq4 : (Real.sqrt (n : ℝ)) ^ (4 : ℕ) = (n : ℝ) ^ (2 : ℕ) := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (le_of_lt hn0)]
    have hγ4 : (γ * Real.sqrt (n : ℝ)) ^ (4 : ℕ) = γ ^ 4 * (n : ℝ) ^ (2 : ℕ) := by
      rw [mul_pow, hsq4]
    calc
      (∑ j ∈ Finset.Ioc (n / (2 * d)) (n / d), f (n - d * j)) / M_fn n
          = (∑ j ∈ Finset.Ioc (n / (2 * d)) (n / d), f (n - d * j)) * (M_fn n)⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((n : ℝ) * (2 * C₀ * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 12)))) *
            (C_M * (n : ℝ) ^ ((1 : ℝ) / 4) * Real.exp (-(Real.pi * Real.sqrt ((n : ℝ) / 6)))) := by
            rw [hM_inv]; exact mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = 2 * C₀ * C_M * ((n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4)) * Real.exp (-(γ * Real.sqrt (n : ℝ))) := by
            rw [← hexp_diff]; ring
      _ ≤ 2 * C₀ * C_M * (n : ℝ) ^ (2 : ℕ) * Real.exp (-(γ * Real.sqrt (n : ℝ))) := by
            have hnn : (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ (2 : ℕ) := by
              rw [sq]; exact mul_le_mul_of_nonneg_left hn4_le (le_of_lt hn0)
            gcongr
      _ = (2 * C₀ * C_M / γ ^ 4) * ((γ * Real.sqrt (n : ℝ)) ^ 4 * Real.exp (-(γ * Real.sqrt (n : ℝ)))) := by
            rw [hγ4]; field_simp [ne_of_gt hγ]

lemma step_sum_piece2 {d : ℕ} (hd : 1 ≤ d) {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    {L : ℝ} (hf : Tendsto (fun n : ℕ => f n / S_fn n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.Ioc (stepJ1 n) (n / (2 * d)), f (n - d * j)) / M_fn n)
      atTop (𝓝 0) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp hf).2 (|L| + 1) (by linarith [le_abs_self L]))
  have hdom : Tendsto (fun n : ℕ =>
      (4 * (|L| + 1)) * (x_pt n / (1 - Real.exp (-(d : ℝ) * x_pt n))) *
        Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * x_pt n)))) atTop (𝓝 0) := by
    have h1 := tendsto_x_div_one_sub_exp hdR
      (eventually_ge_atTop 1 |>.mono fun n hn => x_pt_pos hn) tendsto_x_pt_zero
    have h2 : Tendsto (fun n : ℕ => Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * x_pt n)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_stepJ1_mul_x_pt.const_mul_atTop hdR))
    simpa using (tendsto_const_nhds.mul h1).mul h2
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (Finset.sum_nonneg fun j _ => hf0 _) (le_of_lt (M_fn_pos hn))
  · filter_upwards [eventually_ge_atTop (2 * N₁ + 2), eventually_stepJ1_bounds hd] with n hn ⟨_, hJ1J, _⟩
    have hn1 : 1 ≤ n := by omega
    have hx := x_pt_pos hn1
    have hMpos := M_fn_pos hn1
    have hterm_le : ∀ j ∈ Finset.Ioc (stepJ1 n) (n / (2 * d)),
        f (n - d * j) ≤ 2 * (|L| + 1) * S_fn n * Real.exp (-(d : ℝ) * (j : ℝ) * x_pt n) := by
      intro j hj
      simp only [Finset.mem_Ioc] at hj
      have h2dj : 2 * (d * j) ≤ n := by
        have h1 := (Nat.mul_le_mul_left (2 * d) hj.2).trans (Nat.mul_div_le n (2 * d))
        have hrew : 2 * (d * j) = 2 * d * j := by ring
        omega
      have hbig : N₁ ≤ n - d * j := by omega
      have hk1 : 1 ≤ n - d * j := by omega
      have hfk : f (n - d * j) ≤ (|L| + 1) * S_fn (n - d * j) :=
        (div_le_iff₀ (S_fn_pos hk1)).mp (le_of_lt (hN₁ _ hbig))
      have hS_ratio : S_fn (n - d * j) ≤ 2 * S_fn n * Real.exp (-(d : ℝ) * (j : ℝ) * x_pt n) := by
        rw [S_fn_explicit hk1, S_fn_explicit hn1]
        have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hk0 : (0 : ℝ) < ((n - d * j : ℕ) : ℝ) := by exact_mod_cast hk1
        have h2k : (n : ℝ) ≤ 2 * ((n - d * j : ℕ) : ℝ) := by
          have : n ≤ 2 * (n - d * j) := by omega
          exact_mod_cast this
        have hpow : (n : ℝ) ^ ((3 : ℝ) / 4) / ((n - d * j : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
          rw [← Real.div_rpow (le_of_lt hn0) (le_of_lt hk0)]
          calc
            ((n : ℝ) / ((n - d * j : ℕ) : ℝ)) ^ ((3 : ℝ) / 4)
                ≤ (2 : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hk0).mpr h2k) (by norm_num)
            _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        have hdiff : Real.pi * Real.sqrt (((n - d * j : ℕ) : ℝ) / 6) - Real.pi * Real.sqrt ((n : ℝ) / 6) ≤
            -(d : ℝ) * (j : ℝ) * x_pt n := by
          have hsub : ((n - d * j : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) * (j : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_mul]
          have hsum_pos : 0 < Real.sqrt (((n - d * j : ℕ) : ℝ) / 6) + Real.sqrt ((n : ℝ) / 6) := by positivity
          have hid : Real.sqrt (((n - d * j : ℕ) : ℝ) / 6) - Real.sqrt ((n : ℝ) / 6) =
              -((d : ℝ) * (j : ℝ) / 6) / (Real.sqrt (((n - d * j : ℕ) : ℝ) / 6) + Real.sqrt ((n : ℝ) / 6)) := by
            rw [eq_div_iff (ne_of_gt hsum_pos)]
            have h1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((n - d * j : ℕ) : ℝ) / 6)
            have h2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) / 6)
            nlinarith [h1, h2, hsub]
          have hsum_le : Real.sqrt (((n - d * j : ℕ) : ℝ) / 6) + Real.sqrt ((n : ℝ) / 6) ≤
              2 * Real.sqrt ((n : ℝ) / 6) := by
            have : Real.sqrt (((n - d * j : ℕ) : ℝ) / 6) ≤ Real.sqrt ((n : ℝ) / 6) :=
              Real.sqrt_le_sqrt (by linarith [hsub, show (0 : ℝ) ≤ (d : ℝ) * (j : ℝ) by positivity])
            linarith
          have hsq24 : 12 * Real.sqrt ((n : ℝ) / 6) = Real.sqrt (24 * (n : ℝ)) := by
            rw [show (24 : ℝ) * (n : ℝ) = (12 : ℝ) ^ 2 * ((n : ℝ) / 6) by ring,
              Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
          have hstep : ((d : ℝ) * (j : ℝ) / 6) / (2 * Real.sqrt ((n : ℝ) / 6)) ≤
              ((d : ℝ) * (j : ℝ) / 6) / (Real.sqrt (((n - d * j : ℕ) : ℝ) / 6) + Real.sqrt ((n : ℝ) / 6)) :=
            div_le_div_of_nonneg_left (by positivity) hsum_pos hsum_le
          have hrew : Real.pi * (((d : ℝ) * (j : ℝ) / 6) / (2 * Real.sqrt ((n : ℝ) / 6))) =
              (d : ℝ) * (j : ℝ) * x_pt n := by
            unfold x_pt; rw [← hsq24]
            field_simp [ne_of_gt (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) / 6))]; ring
          rw [← mul_sub, hid, neg_div, mul_neg]
          linarith [mul_le_mul_of_nonneg_left hstep (le_of_lt Real.pi_pos)]
        have hexp_le : Real.exp (Real.pi * Real.sqrt (((n - d * j : ℕ) : ℝ) / 6)) ≤
            Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) * Real.exp (-(d : ℝ) * (j : ℝ) * x_pt n) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have hpref : 1 / (2 * (24 : ℝ) ^ ((1 : ℝ) / 4) * ((n - d * j : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) ≤
            2 * (1 / (2 * (24 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4))) := by
          have h24 : (0 : ℝ) < (24 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
          have hk3 : (0 : ℝ) < ((n - d * j : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hk0 _
          have hn3 : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hn0 _
          have hpow' : (n : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 * ((n - d * j : ℕ) : ℝ) ^ ((3 : ℝ) / 4) :=
            (div_le_iff₀ hk3).mp hpow
          rw [div_le_iff₀ (by positivity)]
          have hmul : (1 / (2 * (24 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4))) *
              (2 * (24 : ℝ) ^ ((1 : ℝ) / 4) * ((n - d * j : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) =
              ((n - d * j : ℕ) : ℝ) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((3 : ℝ) / 4) := by
            field_simp [ne_of_gt h24, ne_of_gt hn3]
          have h1 : 1 ≤ 2 * (((n - d * j : ℕ) : ℝ) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((3 : ℝ) / 4)) := by
            rw [mul_div_assoc', one_le_div hn3]; exact hpow'
          calc
            (1 : ℝ) ≤ 2 * (((n - d * j : ℕ) : ℝ) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((3 : ℝ) / 4)) := h1
            _ = 2 * (1 / (2 * (24 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4))) *
                  (2 * (24 : ℝ) ^ ((1 : ℝ) / 4) * ((n - d * j : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) := by
                rw [← hmul]; ring
        calc
          1 / (2 * (24 : ℝ) ^ ((1 : ℝ) / 4) * ((n - d * j : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) *
              Real.exp (Real.pi * Real.sqrt (((n - d * j : ℕ) : ℝ) / 6))
              ≤ (2 * (1 / (2 * (24 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4)))) *
                  (Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) * Real.exp (-(d : ℝ) * (j : ℝ) * x_pt n)) :=
                mul_le_mul hpref hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
          _ = 2 * (1 / (2 * (24 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4)) *
                Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6))) * Real.exp (-(d : ℝ) * (j : ℝ) * x_pt n) := by ring
      calc
        f (n - d * j) ≤ (|L| + 1) * S_fn (n - d * j) := hfk
        _ ≤ (|L| + 1) * (2 * S_fn n * Real.exp (-(d : ℝ) * (j : ℝ) * x_pt n)) :=
              mul_le_mul_of_nonneg_left hS_ratio (by positivity)
        _ = 2 * (|L| + 1) * S_fn n * Real.exp (-(d : ℝ) * (j : ℝ) * x_pt n) := by ring
    have hgeom_tail : ∑ j ∈ Finset.Ioc (stepJ1 n) (n / (2 * d)), Real.exp (-(d : ℝ) * (j : ℝ) * x_pt n) ≤
        Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * x_pt n))) / (1 - Real.exp (-(d : ℝ) * x_pt n)) := by
      set r := Real.exp (-(d : ℝ) * x_pt n)
      have hr0 : 0 < r := Real.exp_pos _
      have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have hrew : ∀ j : ℕ, Real.exp (-(d : ℝ) * (j : ℝ) * x_pt n) = r ^ j := fun j => by
        dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
      simp_rw [hrew]
      have hbij : ∑ j ∈ Finset.Ioc (stepJ1 n) (n / (2 * d)), r ^ j =
          ∑ m ∈ Finset.range (n / (2 * d) - stepJ1 n), r ^ (stepJ1 n + 1 + m) := by
        refine Finset.sum_bij (fun j _ => j - (stepJ1 n + 1)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ioc, Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Ioc] at hj₁ hj₂; omega
        · intro m hm; simp only [Finset.mem_range] at hm
          exact ⟨stepJ1 n + 1 + m, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; simp only [Finset.mem_Ioc] at hj; congr 1; omega
      rw [hbij]
      have hfac : ∑ m ∈ Finset.range (n / (2 * d) - stepJ1 n), r ^ (stepJ1 n + 1 + m) =
          r ^ (stepJ1 n + 1) * ∑ m ∈ Finset.range (n / (2 * d) - stepJ1 n), r ^ m := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => pow_add r _ _
      rw [hfac]
      have hts : ∑ m ∈ Finset.range (n / (2 * d) - stepJ1 n), r ^ m ≤ (1 - r)⁻¹ := by
        rw [← tsum_geometric_of_lt_one (le_of_lt hr0) hr1]
        exact (summable_geometric_of_lt_one (le_of_lt hr0) hr1).sum_le_tsum _ (fun _ _ => pow_nonneg (le_of_lt hr0) _)
      have hrJ : r ^ (stepJ1 n + 1) ≤ r ^ (stepJ1 n) := by
        rw [pow_succ]; nlinarith [pow_nonneg (le_of_lt hr0) (stepJ1 n)]
      have hrJ_eq : r ^ (stepJ1 n) = Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * x_pt n))) := by
        dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [div_eq_mul_inv, ← hrJ_eq]
      exact mul_le_mul hrJ hts (Finset.sum_nonneg fun _ _ => pow_nonneg (le_of_lt hr0) _) (pow_nonneg (le_of_lt hr0) _)
    have hsum_bd : ∑ j ∈ Finset.Ioc (stepJ1 n) (n / (2 * d)), f (n - d * j) ≤
        2 * (|L| + 1) * S_fn n *
          (Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * x_pt n))) / (1 - Real.exp (-(d : ℝ) * x_pt n))) := by
      have hSpos := S_fn_pos hn1
      calc
        ∑ j ∈ Finset.Ioc (stepJ1 n) (n / (2 * d)), f (n - d * j)
            ≤ ∑ j ∈ Finset.Ioc (stepJ1 n) (n / (2 * d)), (2 * (|L| + 1) * S_fn n * Real.exp (-(d : ℝ) * (j : ℝ) * x_pt n)) :=
              Finset.sum_le_sum hterm_le
        _ = 2 * (|L| + 1) * S_fn n * ∑ j ∈ Finset.Ioc (stepJ1 n) (n / (2 * d)), Real.exp (-(d : ℝ) * (j : ℝ) * x_pt n) := by
              rw [Finset.mul_sum]
        _ ≤ 2 * (|L| + 1) * S_fn n *
              (Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * x_pt n))) / (1 - Real.exp (-(d : ℝ) * x_pt n))) :=
              mul_le_mul_of_nonneg_left hgeom_tail (by positivity)
    rw [div_le_iff₀ hMpos]
    have hSM : S_fn n = 2 * x_pt n * M_fn n := rfl
    rw [hSM] at hsum_bd
    calc
      ∑ j ∈ Finset.Ioc (stepJ1 n) (n / (2 * d)), f (n - d * j)
          ≤ 2 * (|L| + 1) * (2 * x_pt n * M_fn n) *
              (Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * x_pt n))) / (1 - Real.exp (-(d : ℝ) * x_pt n))) := hsum_bd
      _ = 4 * (|L| + 1) * (x_pt n / (1 - Real.exp (-(d : ℝ) * x_pt n))) *
            Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * x_pt n))) * M_fn n := by ring

lemma step_sum_piece1_term {d n j : ℕ} (hd : 1 ≤ d) (hn1 : 1 ≤ n)
    {ρ : ℝ} (hρp : 0 < ρ) (hρ1 : ρ ≤ 1)
    (h2dj : 2 * (d * j) ≤ n) (hk_ge : ρ * (n : ℝ) ≤ ((n - d * j : ℕ) : ℝ)) :
    S_fn n * Real.exp (-(d : ℝ) * (j : ℝ) * (x_pt n / Real.sqrt ρ)) ≤ S_fn (n - d * j) ∧
    S_fn (n - d * j) ≤ ρ ^ (-(3 : ℝ) / 4) * S_fn n * Real.exp (-(d : ℝ) * (j : ℝ) * x_pt n) := by
  have hk1 : 1 ≤ n - d * j := by omega
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hk0 : (0 : ℝ) < ((n - d * j : ℕ) : ℝ) := by exact_mod_cast hk1
  have hsqρ : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρp
  have hk_sub : ((n - d * j : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) * (j : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]
  have hk_le_n : ((n - d * j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n (d * j)
  have hpow_ge : 1 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) / ((n - d * j : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [one_le_div (Real.rpow_pos_of_pos hk0 _)]
    exact Real.rpow_le_rpow (le_of_lt hk0) hk_le_n (by norm_num)
  have hpow_le : (n : ℝ) ^ ((3 : ℝ) / 4) / ((n - d * j : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤ ρ ^ (-(3 : ℝ) / 4) := by
    rw [← Real.div_rpow (le_of_lt hn0) (le_of_lt hk0)]
    have hdiv : (n : ℝ) / ((n - d * j : ℕ) : ℝ) ≤ ρ⁻¹ := by
      rw [div_le_iff₀ hk0, inv_mul_eq_div, le_div_iff₀ hρp]; linarith
    calc
      ((n : ℝ) / ((n - d * j : ℕ) : ℝ)) ^ ((3 : ℝ) / 4)
          ≤ (ρ⁻¹) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
      _ = ρ ^ (-(3 : ℝ) / 4) := by
            rw [Real.inv_rpow (le_of_lt hρp), ← Real.rpow_neg (le_of_lt hρp)]; congr 1; ring
  have hsum_pos : 0 < Real.sqrt (((n - d * j : ℕ) : ℝ) / 6) + Real.sqrt ((n : ℝ) / 6) := by positivity
  have hid : Real.sqrt (((n - d * j : ℕ) : ℝ) / 6) - Real.sqrt ((n : ℝ) / 6) =
      -((d : ℝ) * (j : ℝ) / 6) / (Real.sqrt (((n - d * j : ℕ) : ℝ) / 6) + Real.sqrt ((n : ℝ) / 6)) := by
    rw [eq_div_iff (ne_of_gt hsum_pos)]
    have h1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((n - d * j : ℕ) : ℝ) / 6)
    have h2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) / 6)
    nlinarith [h1, h2, hk_sub]
  have hsq24 : 12 * Real.sqrt ((n : ℝ) / 6) = Real.sqrt (24 * (n : ℝ)) := by
    rw [show (24 : ℝ) * (n : ℝ) = (12 : ℝ) ^ 2 * ((n : ℝ) / 6) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hrew_x : Real.pi * (((d : ℝ) * (j : ℝ) / 6) / (2 * Real.sqrt ((n : ℝ) / 6))) =
      (d : ℝ) * (j : ℝ) * x_pt n := by
    unfold x_pt; rw [← hsq24]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) / 6))]; ring
  have hsum_ub : Real.sqrt (((n - d * j : ℕ) : ℝ) / 6) + Real.sqrt ((n : ℝ) / 6) ≤
      2 * Real.sqrt ((n : ℝ) / 6) := by
    have := Real.sqrt_le_sqrt (show ((n - d * j : ℕ) : ℝ) / 6 ≤ (n : ℝ) / 6 by linarith)
    linarith
  have hsum_lb : 2 * Real.sqrt ρ * Real.sqrt ((n : ℝ) / 6) ≤
      Real.sqrt (((n - d * j : ℕ) : ℝ) / 6) + Real.sqrt ((n : ℝ) / 6) := by
    have h1 : Real.sqrt ρ * Real.sqrt ((n : ℝ) / 6) ≤ Real.sqrt (((n - d * j : ℕ) : ℝ) / 6) := by
      rw [← Real.sqrt_mul (le_of_lt hρp)]; exact Real.sqrt_le_sqrt (by linarith)
    have hsq1 : Real.sqrt ρ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hρ1
    have h2 : Real.sqrt ρ * Real.sqrt ((n : ℝ) / 6) ≤ Real.sqrt ((n : ℝ) / 6) :=
      (mul_le_mul_of_nonneg_right hsq1 (Real.sqrt_nonneg _)).trans (by rw [one_mul])
    linarith
  have hexp_ub : Real.pi * Real.sqrt (((n - d * j : ℕ) : ℝ) / 6) - Real.pi * Real.sqrt ((n : ℝ) / 6) ≤
      -(d : ℝ) * (j : ℝ) * x_pt n := by
    have hstep := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (d : ℝ) * (j : ℝ) / 6) hsum_pos hsum_ub
    rw [← mul_sub, hid, neg_div, mul_neg]
    linarith [mul_le_mul_of_nonneg_left hstep (le_of_lt Real.pi_pos)]
  have hexp_lb : -(d : ℝ) * (j : ℝ) * (x_pt n / Real.sqrt ρ) ≤
      Real.pi * Real.sqrt (((n - d * j : ℕ) : ℝ) / 6) - Real.pi * Real.sqrt ((n : ℝ) / 6) := by
    have hstep := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (d : ℝ) * (j : ℝ) / 6)
      (by positivity : (0 : ℝ) < 2 * Real.sqrt ρ * Real.sqrt ((n : ℝ) / 6)) hsum_lb
    have hrew_b : Real.pi * (((d : ℝ) * (j : ℝ) / 6) / (2 * Real.sqrt ρ * Real.sqrt ((n : ℝ) / 6))) =
        (d : ℝ) * (j : ℝ) * (x_pt n / Real.sqrt ρ) := by
      unfold x_pt
      rw [← hsq24]
      have hsq6 : Real.sqrt ((n : ℝ) / 6) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      field_simp [ne_of_gt hsqρ, hsq6]
      ring
    rw [← mul_sub, hid, neg_div, mul_neg]
    linarith [mul_le_mul_of_nonneg_left hstep (le_of_lt Real.pi_pos)]
  have hS_ratio_eq : S_fn (n - d * j) =
      ((n : ℝ) ^ ((3 : ℝ) / 4) / ((n - d * j : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) * S_fn n *
        Real.exp (Real.pi * Real.sqrt (((n - d * j : ℕ) : ℝ) / 6) - Real.pi * Real.sqrt ((n : ℝ) / 6)) := by
    rw [S_fn_explicit hk1, S_fn_explicit hn1, Real.exp_sub]
    have h24 : (24 : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
    have hn3 : (n : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn0 _)
    have hk3 : ((n - d * j : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hk0 _)
    have hex0 : Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) ≠ 0 := ne_of_gt (Real.exp_pos _)
    field_simp [h24, hn3, hk3, hex0]
  have hSpos := S_fn_pos hn1
  constructor
  · rw [hS_ratio_eq]
    have h1 : S_fn n ≤ ((n : ℝ) ^ ((3 : ℝ) / 4) / ((n - d * j : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) * S_fn n := by
      have := mul_le_mul_of_nonneg_right hpow_ge (le_of_lt hSpos)
      rwa [one_mul] at this
    exact mul_le_mul h1 (Real.exp_le_exp.mpr hexp_lb) (le_of_lt (Real.exp_pos _)) (by positivity)
  · rw [hS_ratio_eq]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hpow_le (le_of_lt hSpos))
      (Real.exp_le_exp.mpr hexp_ub) (le_of_lt (Real.exp_pos _)) (by positivity)

lemma step_sum_piece1 {d : ℕ} (hd : 1 ≤ d) {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    {L : ℝ} (hf : Tendsto (fun n : ℕ => f n / S_fn n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.Icc 1 (stepJ1 n), f (n - d * j)) / M_fn n)
      atTop (𝓝 (2 * L / (d : ℝ))) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hL0 : 0 ≤ L := ge_of_tendsto hf (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (hf0 n) (le_of_lt (S_fn_pos hn)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε * (d : ℝ) / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hf) δ hδ)
  let ρ : ℕ → ℝ := fun n => 1 - (d : ℝ) * (stepJ1 n : ℝ) / (n : ℝ)
  have hρ_one : Tendsto ρ atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_stepJ1_div_n d)
  have hρ_pos : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < ρ n ∧ ρ n ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hρ_one).1 (1 / 2) (by norm_num)] with n hn hhalf
    refine ⟨hhalf, ?_⟩
    dsimp only [ρ]; linarith [show (0 : ℝ) ≤ (d : ℝ) * (stepJ1 n : ℝ) / (n : ℝ) by positivity]
  have hsqρ_one : Tendsto (fun n : ℕ => Real.sqrt (ρ n)) atTop (𝓝 1) := by
    have h0 : Tendsto Real.sqrt (𝓝 (1 : ℝ)) (𝓝 (1 : ℝ)) := by simpa [Real.sqrt_one] using Real.continuous_sqrt.tendsto 1
    exact h0.comp hρ_one
  have hU_lim : Tendsto (fun n : ℕ =>
      (L + δ) * (ρ n) ^ (-(3 : ℝ) / 4) *
        (2 * (x_pt n / (1 - Real.exp (-(d : ℝ) * x_pt n))) *
          Real.exp (-(d : ℝ) * x_pt n) * (1 - Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * x_pt n))))))
      atTop (𝓝 ((L + δ) * (2 / (d : ℝ)))) := by
    have hρp : Tendsto (fun n : ℕ => (ρ n) ^ (-(3 : ℝ) / 4)) atTop (𝓝 1) := by
      have hc : Tendsto (fun x : ℝ => x ^ (-(3 : ℝ) / 4)) (𝓝 1) (𝓝 1) := by
        simpa [Real.one_rpow] using (Real.continuousAt_rpow_const 1 (-(3 : ℝ) / 4) (Or.inl one_ne_zero)).tendsto
      exact hc.comp hρ_one
    have hx_div := tendsto_x_div_one_sub_exp hdR
      (eventually_ge_atTop 1 |>.mono fun n hn => x_pt_pos hn) tendsto_x_pt_zero
    have hexp1 : Tendsto (fun n : ℕ => Real.exp (-(d : ℝ) * x_pt n)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => -(d : ℝ) * x_pt n) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := -(d : ℝ))).mul tendsto_x_pt_zero
      have he : Tendsto Real.exp (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by simpa [Real.exp_zero] using Real.continuous_exp.tendsto 0
      exact he.comp h0
    have hexpJ : Tendsto (fun n : ℕ => 1 - Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * x_pt n)))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * x_pt n)))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_stepJ1_mul_x_pt.const_mul_atTop hdR))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have h := (((tendsto_const_nhds (x := L + δ)).mul hρp).mul
      ((((tendsto_const_nhds (x := (2 : ℝ))).mul hx_div).mul hexp1).mul hexpJ))
    have hval : (L + δ) * 1 * (2 * (1 / (d : ℝ)) * 1 * 1) = (L + δ) * (2 / (d : ℝ)) := by ring
    rwa [hval] at h
  let β : ℕ → ℝ := fun n => x_pt n / Real.sqrt (ρ n)
  have hβ_pos : ∀ᶠ n : ℕ in atTop, 0 < β n := by
    filter_upwards [eventually_ge_atTop 1, hρ_pos] with n hn ⟨hρh, _⟩
    dsimp only [β]; exact div_pos (x_pt_pos hn) (Real.sqrt_pos.mpr (by linarith))
  have hβ_zero : Tendsto β atTop (𝓝 0) := by
    have h := tendsto_x_pt_zero.div hsqρ_one one_ne_zero
    rw [zero_div] at h
    exact h
  have hL_lim : Tendsto (fun n : ℕ =>
      (L - δ) * (2 * Real.sqrt (ρ n) * (β n / (1 - Real.exp (-(d : ℝ) * β n))) *
        Real.exp (-(d : ℝ) * β n) * (1 - Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * β n))))))
      atTop (𝓝 ((L - δ) * (2 / (d : ℝ)))) := by
    have hβ_div := tendsto_x_div_one_sub_exp hdR hβ_pos hβ_zero
    have hexp1 : Tendsto (fun n : ℕ => Real.exp (-(d : ℝ) * β n)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => -(d : ℝ) * β n) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := -(d : ℝ))).mul hβ_zero
      have he : Tendsto Real.exp (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by simpa [Real.exp_zero] using Real.continuous_exp.tendsto 0
      exact he.comp h0
    have hJ1β : Tendsto (fun n : ℕ => (stepJ1 n : ℝ) * β n) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ tendsto_stepJ1_mul_x_pt
      filter_upwards [eventually_ge_atTop 1, hρ_pos] with n hn ⟨hρh, hρ1⟩
      have hsq1 : Real.sqrt (ρ n) ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hρ1
      have hsqp : 0 < Real.sqrt (ρ n) := Real.sqrt_pos.mpr (by linarith)
      have hxb : x_pt n ≤ β n := by
        dsimp only [β]; rw [le_div_iff₀ hsqp]; nlinarith [x_pt_pos hn]
      exact mul_le_mul_of_nonneg_left hxb (Nat.cast_nonneg _)
    have hexpJ : Tendsto (fun n : ℕ => 1 - Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * β n)))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * β n)))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hJ1β.const_mul_atTop hdR))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have h := (tendsto_const_nhds (x := L - δ)).mul
      (((((tendsto_const_nhds (x := (2 : ℝ))).mul hsqρ_one).mul hβ_div).mul hexp1).mul hexpJ)
    have hval : (L - δ) * (2 * 1 * (1 / (d : ℝ)) * 1 * 1) = (L - δ) * (2 / (d : ℝ)) := by ring
    rwa [hval] at h
  have hU_ev : ∀ᶠ n : ℕ in atTop,
      (L + δ) * (ρ n) ^ (-(3 : ℝ) / 4) *
        (2 * (x_pt n / (1 - Real.exp (-(d : ℝ) * x_pt n))) *
          Real.exp (-(d : ℝ) * x_pt n) * (1 - Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * x_pt n))))) <
      2 * L / (d : ℝ) + ε := by
    have hcalc : (L + δ) * (2 / (d : ℝ)) = 2 * L / (d : ℝ) + ε / 2 := by
      dsimp only [δ]; field_simp [ne_of_gt hdR]; ring
    exact (tendsto_order.mp hU_lim).2 _ (by linarith)
  have hL_ev : ∀ᶠ n : ℕ in atTop,
      2 * L / (d : ℝ) - ε <
      (L - δ) * (2 * Real.sqrt (ρ n) * (β n / (1 - Real.exp (-(d : ℝ) * β n))) *
        Real.exp (-(d : ℝ) * β n) * (1 - Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * β n))))) := by
    have hcalc : (L - δ) * (2 / (d : ℝ)) = 2 * L / (d : ℝ) - ε / 2 := by
      dsimp only [δ]; field_simp [ne_of_gt hdR]; ring
    exact (tendsto_order.mp hL_lim).1 _ (by linarith)
  filter_upwards [eventually_ge_atTop (2 * N₂ + 2), eventually_stepJ1_bounds hd, hρ_pos, hU_ev, hL_ev] with
      n hn ⟨_, hJ1J, _⟩ ⟨hρh, hρ1⟩ hU hL_bd
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hx := x_pt_pos hn1
  have hMpos := M_fn_pos hn1
  have hρp : 0 < ρ n := by linarith
  have hsqρ : 0 < Real.sqrt (ρ n) := Real.sqrt_pos.mpr hρp
  have hterm_bounds : ∀ j ∈ Finset.Icc 1 (stepJ1 n),
      (L - δ) * S_fn n * Real.exp (-(d : ℝ) * (j : ℝ) * β n) ≤ f (n - d * j) ∧
      f (n - d * j) ≤ (L + δ) * (ρ n) ^ (-(3 : ℝ) / 4) * S_fn n * Real.exp (-(d : ℝ) * (j : ℝ) * x_pt n) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have h2dj : 2 * (d * j) ≤ n := by
      have h1 := (Nat.mul_le_mul_left (2 * d) (hj.2.trans hJ1J)).trans (Nat.mul_div_le n (2 * d))
      have hrew : 2 * (d * j) = 2 * d * j := by ring
      omega
    have hk1 : 1 ≤ n - d * j := by omega
    have hbig : N₂ ≤ n - d * j := by omega
    have hdist := hN₂ (n - d * j) hbig
    rw [Real.dist_eq, abs_lt] at hdist
    have hS_k := S_fn_pos hk1
    have hfl : (L - δ) * S_fn (n - d * j) ≤ f (n - d * j) := by
      have h1 : L - δ < f (n - d * j) / S_fn (n - d * j) := by linarith [hdist.1]
      exact le_of_lt ((lt_div_iff₀ hS_k).mp h1)
    have hfu : f (n - d * j) ≤ (L + δ) * S_fn (n - d * j) := by
      have h1 : f (n - d * j) / S_fn (n - d * j) < L + δ := by linarith [hdist.2]
      exact le_of_lt ((div_lt_iff₀ hS_k).mp h1)
    have hk_ge_ρ : ρ n * (n : ℝ) ≤ ((n - d * j : ℕ) : ℝ) := by
      dsimp only [ρ]
      have hk_sub : ((n - d * j : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) * (j : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul]
      have hjR : (j : ℝ) ≤ (stepJ1 n : ℝ) := by exact_mod_cast hj.2
      have h1 : (1 - (d : ℝ) * (stepJ1 n : ℝ) / (n : ℝ)) * (n : ℝ) = (n : ℝ) - (d : ℝ) * (stepJ1 n : ℝ) := by
        field_simp [ne_of_gt hn0]
      rw [h1, hk_sub]; nlinarith
    have ⟨hS_lb, hS_ub⟩ := step_sum_piece1_term hd hn1 hρp hρ1 h2dj hk_ge_ρ
    constructor
    · by_cases hLd : 0 ≤ L - δ
      · calc
          (L - δ) * S_fn n * Real.exp (-(d : ℝ) * (j : ℝ) * β n)
              = (L - δ) * (S_fn n * Real.exp (-(d : ℝ) * (j : ℝ) * β n)) := by ring
          _ ≤ (L - δ) * S_fn (n - d * j) := mul_le_mul_of_nonneg_left hS_lb hLd
          _ ≤ f (n - d * j) := hfl
      · have hneg : L - δ < 0 := lt_of_not_ge hLd
        have h1 : (L - δ) * S_fn n * Real.exp (-(d : ℝ) * (j : ℝ) * β n) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hneg) (le_of_lt (S_fn_pos hn1)))
            (le_of_lt (Real.exp_pos _))
        exact h1.trans (hf0 _)
    · calc
        f (n - d * j) ≤ (L + δ) * S_fn (n - d * j) := hfu
        _ ≤ (L + δ) * ((ρ n) ^ (-(3 : ℝ) / 4) * S_fn n * Real.exp (-(d : ℝ) * (j : ℝ) * x_pt n)) :=
              mul_le_mul_of_nonneg_left hS_ub (by linarith)
        _ = (L + δ) * (ρ n) ^ (-(3 : ℝ) / 4) * S_fn n * Real.exp (-(d : ℝ) * (j : ℝ) * x_pt n) := by ring
  have hrx_ne : Real.exp (-(d : ℝ) * x_pt n) ≠ 1 := ne_of_lt (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hrβ_ne : Real.exp (-(d : ℝ) * β n) ≠ 1 :=
    ne_of_lt (Real.exp_lt_one_iff.mpr (by have : 0 < β n := div_pos hx hsqρ; nlinarith))
  have hsum_U : (∑ j ∈ Finset.Icc 1 (stepJ1 n), f (n - d * j)) / M_fn n ≤
      (L + δ) * (ρ n) ^ (-(3 : ℝ) / 4) *
        (2 * (x_pt n / (1 - Real.exp (-(d : ℝ) * x_pt n))) *
          Real.exp (-(d : ℝ) * x_pt n) * (1 - Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * x_pt n))))) := by
    rw [div_le_iff₀ hMpos]
    have hsum1 := Finset.sum_le_sum fun j hj => (hterm_bounds j hj).2
    rw [← Finset.mul_sum] at hsum1
    have hgeom : ∑ j ∈ Finset.Icc 1 (stepJ1 n), Real.exp (-(d : ℝ) * (j : ℝ) * x_pt n) =
        Real.exp (-(d : ℝ) * x_pt n) * (1 - Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * x_pt n)))) /
          (1 - Real.exp (-(d : ℝ) * x_pt n)) := by
      have hrew : ∀ j : ℕ, Real.exp (-(d : ℝ) * (j : ℝ) * x_pt n) = (Real.exp (-(d : ℝ) * x_pt n)) ^ j := fun j => by
        rw [← Real.exp_nat_mul]; congr 1; ring
      simp_rw [hrew, geom_sum_Icc_one hrx_ne (stepJ1 n), ← Real.exp_nat_mul]
      congr 3; ring
    rw [hgeom] at hsum1
    have hSM : S_fn n = 2 * x_pt n * M_fn n := rfl
    rw [hSM] at hsum1
    calc
      ∑ j ∈ Finset.Icc 1 (stepJ1 n), f (n - d * j)
          ≤ (L + δ) * (ρ n) ^ (-(3 : ℝ) / 4) * (2 * x_pt n * M_fn n) *
              (Real.exp (-(d : ℝ) * x_pt n) * (1 - Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * x_pt n)))) /
                (1 - Real.exp (-(d : ℝ) * x_pt n))) := hsum1
      _ = (L + δ) * (ρ n) ^ (-(3 : ℝ) / 4) *
            (2 * (x_pt n / (1 - Real.exp (-(d : ℝ) * x_pt n))) *
              Real.exp (-(d : ℝ) * x_pt n) * (1 - Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * x_pt n))))) * M_fn n := by ring
  have hsum_L :
      (L - δ) * (2 * Real.sqrt (ρ n) * (β n / (1 - Real.exp (-(d : ℝ) * β n))) *
        Real.exp (-(d : ℝ) * β n) * (1 - Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * β n))))) ≤
      (∑ j ∈ Finset.Icc 1 (stepJ1 n), f (n - d * j)) / M_fn n := by
    rw [le_div_iff₀ hMpos]
    have hsum1 := Finset.sum_le_sum fun j hj => (hterm_bounds j hj).1
    rw [← Finset.mul_sum] at hsum1
    have hgeom : ∑ j ∈ Finset.Icc 1 (stepJ1 n), Real.exp (-(d : ℝ) * (j : ℝ) * β n) =
        Real.exp (-(d : ℝ) * β n) * (1 - Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * β n)))) /
          (1 - Real.exp (-(d : ℝ) * β n)) := by
      have hrew : ∀ j : ℕ, Real.exp (-(d : ℝ) * (j : ℝ) * β n) = (Real.exp (-(d : ℝ) * β n)) ^ j := fun j => by
        rw [← Real.exp_nat_mul]; congr 1; ring
      simp_rw [hrew, geom_sum_Icc_one hrβ_ne (stepJ1 n), ← Real.exp_nat_mul]
      congr 3; ring
    rw [hgeom] at hsum1
    have hSM : S_fn n = 2 * Real.sqrt (ρ n) * β n * M_fn n := by
      change 2 * x_pt n * M_fn n = 2 * Real.sqrt (ρ n) * (x_pt n / Real.sqrt (ρ n)) * M_fn n
      field_simp [ne_of_gt hsqρ]
    rw [hSM] at hsum1
    calc
      (L - δ) * (2 * Real.sqrt (ρ n) * (β n / (1 - Real.exp (-(d : ℝ) * β n))) *
          Real.exp (-(d : ℝ) * β n) * (1 - Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * β n))))) * M_fn n
          = (L - δ) * (2 * Real.sqrt (ρ n) * β n * M_fn n) *
              (Real.exp (-(d : ℝ) * β n) * (1 - Real.exp (-((d : ℝ) * ((stepJ1 n : ℝ) * β n)))) /
                (1 - Real.exp (-(d : ℝ) * β n))) := by ring
      _ ≤ ∑ j ∈ Finset.Icc 1 (stepJ1 n), f (n - d * j) := hsum1
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma tendsto_step_sum_div_M {d : ℕ} (hd : 1 ≤ d) {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    {L : ℝ} (hf : Tendsto (fun n : ℕ => f n / S_fn n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.Icc 1 (n / d), f (n - d * j)) / M_fn n)
      atTop (𝓝 (2 * L / (d : ℝ))) := by
  have hsplit_eq : ∀ᶠ n : ℕ in atTop,
      (∑ j ∈ Finset.Icc 1 (n / d), f (n - d * j)) / M_fn n =
        (∑ j ∈ Finset.Icc 1 (stepJ1 n), f (n - d * j)) / M_fn n +
        (∑ j ∈ Finset.Ioc (stepJ1 n) (n / (2 * d)), f (n - d * j)) / M_fn n +
        (∑ j ∈ Finset.Ioc (n / (2 * d)) (n / d), f (n - d * j)) / M_fn n := by
    filter_upwards [eventually_stepJ1_bounds hd] with n ⟨h1, h2, h3⟩
    have hU : Finset.Icc 1 (n / d) =
        Finset.Icc 1 (stepJ1 n) ∪ Finset.Ioc (stepJ1 n) (n / (2 * d)) ∪ Finset.Ioc (n / (2 * d)) (n / d) := by
      ext j; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hd1 : Disjoint (Finset.Icc 1 (stepJ1 n)) (Finset.Ioc (stepJ1 n) (n / (2 * d))) := by
      rw [Finset.disjoint_left]; intro j h1' h2'; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1' h2'; omega
    have hd2 : Disjoint (Finset.Icc 1 (stepJ1 n) ∪ Finset.Ioc (stepJ1 n) (n / (2 * d)))
        (Finset.Ioc (n / (2 * d)) (n / d)) := by
      rw [Finset.disjoint_left]; intro j h1' h2'
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc] at h1' h2'; omega
    rw [hU, Finset.sum_union hd2, Finset.sum_union hd1, add_div, add_div]
  refine (Tendsto.congr' (EventuallyEq.symm hsplit_eq)) ?_
  simpa using ((step_sum_piece1 hd hf0 hf).add (step_sum_piece2 hd hf0 hf)).add (step_sum_piece3 hd hf0 hf)

/-- Part 1 of `H1` (Cossaboom 2025 Theorem 1.3(1)): `aStar t n / M_fn n → 1` for all `t ≥ 2`. -/
theorem tendsto_aStar_div_M (t : ℕ) (ht : 2 ≤ t) :
    Tendsto
      (fun n : ℕ =>
        (OMA.S_arxiv_2303_16512.aStar t n : ℝ) /
          ((3 : ℝ) ^ ((1 : ℝ) / 4) /
            (2 * Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) *
            Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6))))
      atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ => (OMA.S_arxiv_2303_16512.aStar t n : ℝ) / M_fn n) atTop (𝓝 1)
  have hsc_lim : Tendsto (fun n : ℕ => (scOdd n : ℝ) / S_fn n) atTop (𝓝 1) := by
    have h := tendsto_scExcl_div_S ∅
    simp only [scExcl_empty, Finset.card_empty, pow_zero, inv_one] at h
    exact h
  rcases Nat.even_or_odd t with ⟨m, rfl⟩ | hodd
  · -- Even case `t = m + m = 2 * m` (`m ≥ 1`).
    have hm : 1 ≤ m := by omega
    have h2m : m + m = 2 * m := by ring
    rw [h2m]
    have heq : ∀ n : ℕ, (OMA.S_arxiv_2303_16512.aStar (2 * m) n : ℝ) / M_fn n =
        (2 * (m : ℝ)) * ((∑ j ∈ Finset.Icc 1 (n / (4 * m)), (scOdd (n - 4 * m * j) : ℝ)) / M_fn n) := by
      intro n
      have hconv := aStar_even_conv n m hm
      simp_rw [card_sc_eq_scOdd] at hconv
      rw [hconv]
      push_cast
      ring
    simp_rw [heq]
    have hstep := tendsto_step_sum_div_M (d := 4 * m) (by omega) (f := fun k => (scOdd k : ℝ))
      (fun _ => Nat.cast_nonneg _) hsc_lim
    have hmul := (tendsto_const_nhds (x := 2 * (m : ℝ))).mul hstep
    have hval : 2 * (m : ℝ) * (2 * 1 / ((4 * m : ℕ) : ℝ)) = 1 := by
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      push_cast; field_simp [hm0]; ring
    rwa [hval] at hmul
  · -- Odd case (`Odd t`, `t ≥ 3`).
    have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
    have hcnt_lim := tendsto_countIn_div_S hodd
    have heq : ∀ n : ℕ, (OMA.S_arxiv_2303_16512.aStar t n : ℝ) / M_fn n =
        ((t - 1 : ℕ) : ℝ) * ((∑ j ∈ Finset.Icc 1 (n / (2 * t)), (scOdd (n - 2 * t * j) : ℝ)) / M_fn n) +
        (countIn n t : ℝ) / M_fn n +
        2 * ((∑ j ∈ Finset.Icc 1 (n / (2 * t)), (countIn (n - 2 * t * j) t : ℝ)) / M_fn n) := by
      intro n
      rw [aStar_odd_conv hodd n]
      push_cast
      ring
    simp_rw [heq]
    have hstep1 := tendsto_step_sum_div_M (d := 2 * t) (by omega) (f := fun k => (scOdd k : ℝ))
      (fun _ => Nat.cast_nonneg _) hsc_lim
    have hstep2 := tendsto_step_sum_div_M (d := 2 * t) (by omega) (f := fun k => (countIn k t : ℝ))
      (fun _ => Nat.cast_nonneg _) hcnt_lim
    have hmid : Tendsto (fun n : ℕ => (countIn n t : ℝ) / M_fn n) atTop (𝓝 0) := by
      have hrew : ∀ᶠ n : ℕ in atTop,
          (countIn n t : ℝ) / M_fn n = ((countIn n t : ℝ) / S_fn n) * (2 * x_pt n) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hS : S_fn n = 2 * x_pt n * M_fn n := rfl
        have hM0 : M_fn n ≠ 0 := ne_of_gt (M_fn_pos hn)
        have hx0 : x_pt n ≠ 0 := ne_of_gt (x_pt_pos hn)
        rw [hS]; field_simp [hM0, hx0]
      refine (Tendsto.congr' (EventuallyEq.symm hrew)) ?_
      have hx2 : Tendsto (fun n : ℕ => 2 * x_pt n) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_x_pt_zero
      simpa using hcnt_lim.mul hx2
    have h1 := (tendsto_const_nhds (x := ((t - 1 : ℕ) : ℝ))).mul hstep1
    have h3 := (tendsto_const_nhds (x := (2 : ℝ))).mul hstep2
    have htot := (h1.add hmid).add h3
    have hval : ((t - 1 : ℕ) : ℝ) * (2 * 1 / ((2 * t : ℕ) : ℝ)) + 0 +
        2 * (2 * (1 / 2 : ℝ) / ((2 * t : ℕ) : ℝ)) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [ht0]
      ring
    rwa [hval] at htot

end OMA.P_arxiv_2303_16512_R1_H1

theorem OMA.solution : OMA.R_arxiv_2303_16512_R1.H1 :=
  ⟨OMA.P_arxiv_2303_16512_R1_H1.tendsto_aStar_div_M,
   OMA.P_arxiv_2303_16512_R1_H1.aStar_even_conv⟩
