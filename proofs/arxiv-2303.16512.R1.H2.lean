import OMAReductions.R_arxiv_2303_16512_R1

/-!
# Proof of H2 for arXiv:2303.16512 (Cossaboom Theorem 1.3(2))

We prove that for all `t ≥ 2`, `bStar t n / M n → 2 * β*_t` as `n → ∞`, where
`M n = 3^(1/4) / (2 * π * 2^(1/4) * n^(1/4)) * exp (π * √(n / 6))` and
`2 * β*_t = ∑ l ∈ Finset.range t, binom((t - 1 - l) / 2, l) * ∫_0^1 u^l / (1 + u)^((t - 1 - l)/2 + 1) du`.

Architecture:
1. Exact slot bijection for `bStar t n` and generating function `B_t(q) = F(q) * S_t(q)`
   (plus pole-free product form for `‖q‖ < 1`).
2. Fourier-Cauchy coefficient extraction on `|q| = exp(-x)` with `x = π / √(24 * n)`.
3. Exact Weber-eta modular identity `F(exp(-w)) = exp(-w/24 + π^2/(24*w)) * F(exp(-π^2/w))`
   from Mathlib `ModularForm.eta_comp_eq_csqrt_I_inv`.
4. Stolz-cone bounds and Riemann-sum asymptotic for `S_t(exp(-(x - I*θ)))` on `|θ| ≤ x`.
5. Pole-free geometric-series exponential decay bound on the minor arc `x ≤ |θ| ≤ π`.
6. Saddle-point assembly on `[-π, π]`.
-/

namespace H2Proof

open OMA.S_arxiv_2303_16512
open OMA.R_arxiv_2303_16512_R1
open Complex MeasureTheory Filter Topology
open scoped Real BigOperators

/-! ### Module 1: Combinatorial bijection and generating function for `bStar t n` -/

/-- Partitions of `n` into distinct odd parts, represented as `Finset ℕ`. -/
def DO (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (n + 1)).powerset.filter (fun S => (∀ x ∈ S, Odd x) ∧ (∑ x ∈ S, x) = n)

/-- Number of partitions of `n` into distinct odd parts. -/
def qStar (n : ℕ) : ℕ := (DO n).card

/-- Distinct-odd partitions of `n` avoiding every element of `Forb`. -/
def DOExcl (Forb : Finset ℕ) (n : ℕ) : Finset (Finset ℕ) :=
  (DO n).filter (fun S => ∀ x ∈ Forb, x ∉ S)

lemma mem_DO {n : ℕ} {S : Finset ℕ} :
    S ∈ DO n ↔ (∀ x ∈ S, Odd x) ∧ (∑ x ∈ S, x) = n := by
  simp only [DO, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact fun h => h.2
  · rintro ⟨hodd, hsum⟩
    refine ⟨?_, hodd, hsum⟩
    intro x hx
    rw [Finset.mem_range]
    have hle : x ≤ ∑ y ∈ S, y :=
      Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
    omega

lemma mem_DOExcl {Forb : Finset ℕ} {n : ℕ} {S : Finset ℕ} :
    S ∈ DOExcl Forb n ↔ (∀ x ∈ S, Odd x) ∧ (∑ x ∈ S, x) = n ∧ (∀ x ∈ Forb, x ∉ S) := by
  simp only [DOExcl, Finset.mem_filter, mem_DO, and_assoc]

lemma yd_card_eq_sum_rowLen (μ : YoungDiagram) :
    μ.card = ∑ i ∈ Finset.range (μ.colLen 0), μ.rowLen i := by
  have hcells : μ.cells =
      (Finset.range (μ.colLen 0)).biUnion
        (fun i => (Finset.range (μ.rowLen i)).image (fun j => (i, j))) := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · intro hij
      have hi : i < μ.colLen 0 := by
        have h1 : i < μ.colLen j := (YoungDiagram.mem_iff_lt_colLen).mp hij
        exact lt_of_lt_of_le h1 (μ.colLen_anti 0 j (Nat.zero_le j))
      have hj : j < μ.rowLen i := (YoungDiagram.mem_iff_lt_rowLen).mp hij
      exact ⟨i, hi, j, hj, rfl, rfl⟩
    · rintro ⟨i', _, j', hj', rfl, rfl⟩
      exact (YoungDiagram.mem_iff_lt_rowLen).mpr hj'
  change μ.cells.card = _
  rw [hcells, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro a b hab
      exact (Prod.mk.inj hab).2
  · intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    rw [Finset.mem_image] at hc₁ hc₂
    rcases hc₁ with ⟨_, _, rfl⟩
    rcases hc₂ with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

lemma yd_rowLen_strictAnti_of_isDistinctOdd {μ : YoungDiagram} (hμ : IsDistinctOdd μ)
    {i j : ℕ} (hij : i < j) (hj : j < μ.colLen 0) :
    μ.rowLen j < μ.rowLen i := by
  have hi : i < μ.colLen 0 := lt_trans hij hj
  have hle : μ.rowLen j ≤ μ.rowLen i := μ.rowLen_anti i j (le_of_lt hij)
  have hne : μ.rowLen i ≠ μ.rowLen j := hμ.2 i j hi hj (ne_of_lt hij)
  omega

lemma yd_rowLen_eq_zero_of_ge_colLen (μ : YoungDiagram) {i : ℕ} (hi : μ.colLen 0 ≤ i) :
    μ.rowLen i = 0 := by
  by_contra hne
  have hpos : 0 < μ.rowLen i := Nat.pos_of_ne_zero hne
  have hmem : (i, 0) ∈ μ := (YoungDiagram.mem_iff_lt_rowLen).mpr hpos
  have hlt : i < μ.colLen 0 := (YoungDiagram.mem_iff_lt_colLen).mp hmem
  omega

lemma yd_ext_rowLen {μ₁ μ₂ : YoungDiagram} (h : ∀ i, μ₁.rowLen i = μ₂.rowLen i) : μ₁ = μ₂ := by
  apply YoungDiagram.ext
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, h]

/-- Map a distinct-odd Young diagram to its `Finset ℕ` of parts. -/
def ydToDO (μ : YoungDiagram) : Finset ℕ :=
  (Finset.range (μ.colLen 0)).image μ.rowLen

/-- Map a `Finset ℕ` of positive parts to a Young diagram. -/
def doToYD (S : Finset ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens (S.sort (· ≥ ·)) (S.pairwise_sort (· ≥ ·)).sortedGE

lemma ydToDO_card {μ : YoungDiagram} (hμ : IsDistinctOdd μ) :
    (ydToDO μ).card = μ.colLen 0 := by
  unfold ydToDO
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  by_contra hne
  exact hμ.2 i j hi hj hne hij

lemma ydToDO_mem_DO {μ : YoungDiagram} {n : ℕ} (hcard : μ.card = n) (hμ : IsDistinctOdd μ) :
    ydToDO μ ∈ DO n := by
  rw [mem_DO]
  constructor
  · intro x hx
    rw [ydToDO, Finset.mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩
    exact hμ.1 i (Finset.mem_range.mp hi)
  · rw [ydToDO, Finset.sum_image]
    · rw [← yd_card_eq_sum_rowLen, hcard]
    · intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      by_contra hne
      exact hμ.2 i j hi hj hne hij

lemma ydToDO_injOn : Set.InjOn ydToDO {μ : YoungDiagram | IsDistinctOdd μ} := by
  intro μ₁ hμ₁ μ₂ hμ₂ heq
  have hcol : μ₁.colLen 0 = μ₂.colLen 0 := by
    rw [← ydToDO_card hμ₁, ← ydToDO_card hμ₂, heq]
  have hrow : ∀ i, μ₁.rowLen i = μ₂.rowLen i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < μ₁.colLen 0
      · have hi2 : i < μ₂.colLen 0 := hcol ▸ hi
        have h1in : μ₁.rowLen i ∈ ydToDO μ₂ := by
          rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
        rcases Finset.mem_image.mp h1in with ⟨j, hj, hji⟩
        have hjlt : j < μ₂.colLen 0 := Finset.mem_range.mp hj
        have h2in : μ₂.rowLen i ∈ ydToDO μ₁ := by
          rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi2)
        rcases Finset.mem_image.mp h2in with ⟨k, hk, hki⟩
        have hklt : k < μ₁.colLen 0 := Finset.mem_range.mp hk
        have hge1 : i ≤ j := by
          by_contra hlt
          have hlt' : j < i := not_le.mp hlt
          have := ih j hlt'
          have hne := hμ₁.2 j i (by omega) hi (ne_of_lt hlt')
          omega
        have hge2 : i ≤ k := by
          by_contra hlt
          have hlt' : k < i := not_le.mp hlt
          have := ih k hlt'
          have hne := hμ₂.2 k i (by omega) hi2 (ne_of_lt hlt')
          omega
        have hle1 : μ₁.rowLen i ≤ μ₂.rowLen i := by
          rw [← hji]; exact μ₂.rowLen_anti i j hge1
        have hle2 : μ₂.rowLen i ≤ μ₁.rowLen i := by
          rw [← hki]; exact μ₁.rowLen_anti i k hge2
        omega
      · have hi2 : ¬ i < μ₂.colLen 0 := by omega
        rw [yd_rowLen_eq_zero_of_ge_colLen μ₁ (not_lt.mp hi),
            yd_rowLen_eq_zero_of_ge_colLen μ₂ (not_lt.mp hi2)]
  exact yd_ext_rowLen hrow

lemma doToYD_props {S : Finset ℕ} {n : ℕ} (hS : S ∈ DO n) :
    (doToYD S).card = n ∧ IsDistinctOdd (doToYD S) ∧ ydToDO (doToYD S) = S := by
  rw [mem_DO] at hS
  set w := S.sort (· ≥ ·) with hw_def
  have hw_pos : ∀ x ∈ w, 0 < x := by
    intro x hx
    have hxS : x ∈ S := (Finset.mem_sort (· ≥ ·)).mp hx
    rcases hS.1 x hxS with ⟨k, rfl⟩
    omega
  have hcol : (doToYD S).colLen 0 = w.length := by
    have h1 := YoungDiagram.rowLens_length_ofRowLens (hw := (S.pairwise_sort (· ≥ ·)).sortedGE) hw_pos
    rw [YoungDiagram.length_rowLens] at h1
    exact h1
  have hrow : ∀ i (hi : i < w.length), (doToYD S).rowLen i = w[i] := fun i hi =>
    YoungDiagram.rowLen_ofRowLens (hw := (S.pairwise_sort (· ≥ ·)).sortedGE) ⟨i, hi⟩
  have hnodup : w.Nodup := S.sort_nodup (· ≥ ·)
  have hdo : IsDistinctOdd (doToYD S) := by
    constructor
    · intro i hi
      rw [hcol] at hi
      rw [hrow i hi]
      exact hS.1 _ ((Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi))
    · intro i j hi hj hij
      rw [hcol] at hi hj
      rw [hrow i hi, hrow j hj]
      intro heq
      exact hij ((List.Nodup.getElem_inj_iff hnodup).mp heq)
  have hyd : ydToDO (doToYD S) = S := by
    ext x
    simp only [ydToDO, Finset.mem_image, Finset.mem_range, hcol]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hrow i hi]
      exact (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)
    · intro hx
      have hxw : x ∈ w := (Finset.mem_sort (· ≥ ·)).mpr hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxw
      exact ⟨i, hi, hrow i hi⟩
  have hcard : (doToYD S).card = n := by
    rw [yd_card_eq_sum_rowLen]
    have hsum : ∑ i ∈ Finset.range ((doToYD S).colLen 0), (doToYD S).rowLen i =
        ∑ x ∈ ydToDO (doToYD S), x := by
      rw [ydToDO, Finset.sum_image]
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      by_contra hne
      exact hdo.2 i j hi hj hne hij
    rw [hsum, hyd, hS.2]
  exact ⟨hcard, hdo, hyd⟩

/-- Exact hook length formula in terms of the set of parts `S = ydToDO μ`. -/
lemma hook_eq_of_isDistinctOdd {μ : YoungDiagram} (hμ : IsDistinctOdd μ) {i j : ℕ}
    (hij : (i, j) ∈ μ) :
    hook μ (i, j) =
      (μ.rowLen i - j) + ((ydToDO μ).filter (fun x => j < x ∧ x < μ.rowLen i)).card := by
  have hi : i < μ.colLen 0 :=
    lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_colLen).mp hij) (μ.colLen_anti 0 j (Nat.zero_le j))
  have hj : j < μ.rowLen i := (YoungDiagram.mem_iff_lt_rowLen).mp hij
  have hcolj : i < μ.colLen j := (YoungDiagram.mem_iff_lt_colLen).mp hij
  -- `μ.colLen j - i = 1 + #{x ∈ ydToDO μ : j < x < μ.rowLen i}`
  have hcard_eq :
      ((ydToDO μ).filter (fun x => j < x ∧ x < μ.rowLen i)).card = μ.colLen j - i - 1 := by
    have himg : (ydToDO μ).filter (fun x => j < x ∧ x < μ.rowLen i) =
        (Finset.Ioo i (μ.colLen j)).image μ.rowLen := by
      ext x
      simp only [ydToDO, Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_Ioo]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, hjx, hxi⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hle
          push Not at hle
          rcases eq_or_lt_of_le hle with rfl | hlt
          · omega
          · have := yd_rowLen_strictAnti_of_isDistinctOdd hμ hlt hi
            omega
        · exact (YoungDiagram.mem_iff_lt_colLen).mp ((YoungDiagram.mem_iff_lt_rowLen).mpr hjx)
      · rintro ⟨k, ⟨hik, hkcol⟩, rfl⟩
        have hk0 : k < μ.colLen 0 := lt_of_lt_of_le hkcol (μ.colLen_anti 0 j (Nat.zero_le j))
        refine ⟨⟨k, hk0, rfl⟩, (YoungDiagram.mem_iff_lt_rowLen).mp
          ((YoungDiagram.mem_iff_lt_colLen).mpr hkcol),
          yd_rowLen_strictAnti_of_isDistinctOdd hμ hik hk0⟩
    rw [himg, Finset.card_image_of_injOn]
    · simp only [Nat.card_Ioo]
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Ioo] at ha hb
      have ha0 : a < μ.colLen 0 := lt_of_lt_of_le ha.2 (μ.colLen_anti 0 j (Nat.zero_le j))
      have hb0 : b < μ.colLen 0 := lt_of_lt_of_le hb.2 (μ.colLen_anti 0 j (Nat.zero_le j))
      by_contra hne
      exact hμ.2 a b ha0 hb0 hne hab
  unfold hook
  dsimp only
  omega

/-- The forbidden window `{L - 2*r : 0 ≤ r ≤ m}` around an odd part `L`. -/
def slotForb (L m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).image (fun r => L - 2 * r)

lemma mem_slotForb {L m x : ℕ} :
    x ∈ slotForb L m ↔ ∃ r ≤ m, L - 2 * r = x := by
  simp only [slotForb, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

lemma card_slotForb_le (L m : ℕ) : (slotForb L m).card ≤ m + 1 := by
  unfold slotForb
  exact (Finset.card_image_le).trans (by simp)

/-- Finite set of triples `(S, L, j)` representing `t`-hooks in distinct-odd partitions of `n`. -/
def doHooks (t n : ℕ) : Finset (Σ _ : Finset ℕ, ℕ × ℕ) :=
  (DO n).sigma fun S =>
    S.biUnion fun L =>
      ((Finset.range L).filter fun j =>
        (L - j) + (S.filter (fun x => j < x ∧ x < L)).card = t).image (fun j => (L, j))

lemma mem_doHooks {t n : ℕ} {x : Σ _ : Finset ℕ, ℕ × ℕ} :
    x ∈ doHooks t n ↔
      x.1 ∈ DO n ∧ x.2.1 ∈ x.1 ∧ x.2.2 < x.2.1 ∧
        (x.2.1 - x.2.2) + (x.1.filter (fun y => x.2.2 < y ∧ y < x.2.1)).card = t := by
  rcases x with ⟨S, L, j⟩
  simp only [doHooks, Finset.mem_sigma, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨hS, L', hL', j', ⟨hj'L, hhook⟩, rfl, rfl⟩
    exact ⟨hS, hL', hj'L, hhook⟩
  · rintro ⟨hS, hL, hjL, hhook⟩
    exact ⟨hS, L, hL, j, ⟨hjL, hhook⟩, rfl, rfl⟩

lemma bStar_eq_doHooks_card (t n : ℕ) :
    bStar t n = (doHooks t n).card := by
  unfold bStar
  let f : {p : YoungDiagram × (ℕ × ℕ) //
      p.1.card = n ∧ IsDistinctOdd p.1 ∧ p.2 ∈ p.1 ∧ hook p.1 p.2 = t} →
      {x // x ∈ doHooks t n} := fun ⟨⟨μ, ⟨i, j⟩⟩, hcard, hdo, hmem, hhook⟩ =>
    ⟨⟨ydToDO μ, (μ.rowLen i, j)⟩, by
      have hi : i < μ.colLen 0 :=
        lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_colLen).mp hmem) (μ.colLen_anti 0 j (Nat.zero_le j))
      have hj : j < μ.rowLen i := (YoungDiagram.mem_iff_lt_rowLen).mp hmem
      have hhook' := hook_eq_of_isDistinctOdd hdo hmem
      rw [mem_doHooks]
      dsimp only
      refine ⟨ydToDO_mem_DO hcard hdo, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi), hj, ?_⟩
      change hook μ (i, j) = t at hhook
      rw [hhook'] at hhook
      exact hhook⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨μ₁, ⟨i₁, j₁⟩⟩, h1a, h1b, h1c, h1d⟩ ⟨⟨μ₂, ⟨i₂, j₂⟩⟩, h2a, h2b, h2c, h2d⟩ heq
    have hval := congrArg Subtype.val heq
    dsimp only [f] at hval
    have hS : ydToDO μ₁ = ydToDO μ₂ := by simpa using congrArg Sigma.fst hval
    have hμ : μ₁ = μ₂ := ydToDO_injOn h1b h2b hS
    subst hμ
    have hpair : (μ₁.rowLen i₁, j₁) = (μ₁.rowLen i₂, j₂) := by
      simpa using congrArg Sigma.snd hval
    have hrow : μ₁.rowLen i₁ = μ₁.rowLen i₂ := (Prod.mk.inj hpair).1
    have hj : j₁ = j₂ := (Prod.mk.inj hpair).2
    have hi₁ : i₁ < μ₁.colLen 0 :=
      lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_colLen).mp h1c)
        (μ₁.colLen_anti 0 j₁ (Nat.zero_le j₁))
    have hi₂ : i₂ < μ₁.colLen 0 :=
      lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_colLen).mp h2c)
        (μ₁.colLen_anti 0 j₂ (Nat.zero_le j₂))
    have hi : i₁ = i₂ := by
      by_contra hne
      exact h1b.2 i₁ i₂ hi₁ hi₂ hne hrow
    subst hi; subst hj; rfl
  have hf_surj : Function.Surjective f := by
    rintro ⟨⟨S, L, j⟩, hx⟩
    rw [mem_doHooks] at hx
    rcases hx with ⟨hS, hLS, hjL, hhook⟩
    have hprops := doToYD_props hS
    have hLyd : L ∈ ydToDO (doToYD S) := hprops.2.2.symm ▸ hLS
    rcases Finset.mem_image.mp hLyd with ⟨i, hi, hrowi⟩
    have hi0 : i < (doToYD S).colLen 0 := Finset.mem_range.mp hi
    have hmem : (i, j) ∈ doToYD S := (YoungDiagram.mem_iff_lt_rowLen).mpr (hrowi.symm ▸ hjL)
    have hhook_yd : hook (doToYD S) (i, j) = t := by
      rw [hook_eq_of_isDistinctOdd hprops.2.1 hmem, hrowi, hprops.2.2]
      exact hhook
    refine ⟨⟨⟨doToYD S, (i, j)⟩, hprops.1, hprops.2.1, hmem, hhook_yd⟩, ?_⟩
    apply Subtype.ext
    dsimp only [f]
    exact Sigma.ext hprops.2.2 (heq_of_eq (Prod.ext hrowi rfl))
  have hEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  rw [Nat.card_congr hEquiv]
  simp

/-- Exact finite-sum slot formula for `bStar t n`. -/
lemma bStar_eq_slot_sum (t n : ℕ) (_ht : 2 ≤ t) :
    bStar t n =
      ∑ l ∈ Finset.range t,
        ∑ L ∈ (Finset.range (n + 1)).filter (fun L => Odd L ∧ t - l ≤ L),
          ∑ A ∈ (Finset.Icc 1 ((t - 1 - l) / 2)).powersetCard l,
            if L + (∑ r ∈ A, (L - 2 * r)) ≤ n then
              (DOExcl (slotForb L ((t - 1 - l) / 2))
                (n - (L + ∑ r ∈ A, (L - 2 * r)))).card
            else 0 := by
  rw [bStar_eq_doHooks_card]
  set RHS_fin : Finset (Σ l : ℕ, Σ L : ℕ, Σ A : Finset ℕ, Finset ℕ) :=
    (Finset.range t).sigma fun l =>
      ((Finset.range (n + 1)).filter (fun L => Odd L ∧ t - l ≤ L)).sigma fun L =>
        ((Finset.Icc 1 ((t - 1 - l) / 2)).powersetCard l).sigma fun A =>
          if L + (∑ r ∈ A, (L - 2 * r)) ≤ n then
            DOExcl (slotForb L ((t - 1 - l) / 2)) (n - (L + ∑ r ∈ A, (L - 2 * r)))
          else ∅
  have hRHS_card : RHS_fin.card =
      ∑ l ∈ Finset.range t,
        ∑ L ∈ (Finset.range (n + 1)).filter (fun L => Odd L ∧ t - l ≤ L),
          ∑ A ∈ (Finset.Icc 1 ((t - 1 - l) / 2)).powersetCard l,
            if L + (∑ r ∈ A, (L - 2 * r)) ≤ n then
              (DOExcl (slotForb L ((t - 1 - l) / 2))
                (n - (L + ∑ r ∈ A, (L - 2 * r)))).card
            else 0 := by
    simp only [RHS_fin, Finset.card_sigma]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun L _ =>
      Finset.sum_congr rfl fun A _ => ?_
    split_ifs <;> simp
  rw [← hRHS_card]
  refine Finset.card_bij
    (fun x _ =>
      let S := x.1
      let L := x.2.1
      let j := x.2.2
      let l := (S.filter (fun y => j < y ∧ y < L)).card
      let m := (t - 1 - l) / 2
      ⟨l, L, (Finset.Icc 1 m).filter (fun r => L - 2 * r ∈ S), S \ slotForb L m⟩)
    ?_ ?_ ?_
  · rintro ⟨S, L, j⟩ hx
    rw [mem_doHooks] at hx
    rcases hx with ⟨hSDO, hLS, hjL, hhook⟩
    dsimp only at hSDO hLS hjL hhook ⊢
    set l := (S.filter (fun y => j < y ∧ y < L)).card
    set m := (t - 1 - l) / 2
    set A := (Finset.Icc 1 m).filter (fun r => L - 2 * r ∈ S)
    set T := S \ slotForb L m
    have hSodd : ∀ y ∈ S, Odd y := (mem_DO.mp hSDO).1
    have hSsum : ∑ y ∈ S, y = n := (mem_DO.mp hSDO).2
    have hLodd : Odd L := hSodd L hLS
    have hl_lt : l < t := by omega
    have hL_ge : t - l ≤ L := by omega
    have hL_le : L ≤ n := by
      have := Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hLS
      omega
    have h2m_lt_L : 2 * m < L := by omega
    have hAimg : A.image (fun r => L - 2 * r) = S.filter (fun y => j < y ∧ y < L) := by
      ext y
      simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨r, ⟨⟨hr1, hrm⟩, hrS⟩, rfl⟩
        exact ⟨hrS, by omega, by omega⟩
      · rintro ⟨hyS, hjy, hyL⟩
        rcases hLodd with ⟨a, ha⟩
        rcases hSodd y hyS with ⟨b, hb⟩
        refine ⟨a - b, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        have hsub : L - 2 * (a - b) = y := by omega
        rwa [hsub]
    have hAinj : Set.InjOn (fun r => L - 2 * r) (A : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      dsimp only at heq
      simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hr₁ hr₂
      omega
    have hAcard : A.card = l := by rw [← Finset.card_image_of_injOn hAinj, hAimg]
    have hLnotImg : L ∉ A.image (fun r => L - 2 * r) := by
      rw [hAimg, Finset.mem_filter]; omega
    have hSinter : S ∩ slotForb L m = insert L (A.image (fun r => L - 2 * r)) := by
      ext y
      simp only [Finset.mem_inter, mem_slotForb, Finset.mem_insert, Finset.mem_image,
        A, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hyS, r, hrm, rfl⟩
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · left; simp
        · right; exact ⟨r, ⟨⟨hrpos, hrm⟩, hyS⟩, rfl⟩
      · rintro (rfl | ⟨r, ⟨⟨_, hrm⟩, hrS⟩, rfl⟩)
        · exact ⟨hLS, 0, Nat.zero_le _, by simp⟩
        · exact ⟨hrS, r, hrm, rfl⟩
    have hsum_split : ∑ y ∈ S, y = (∑ y ∈ T, y) + (L + ∑ r ∈ A, (L - 2 * r)) := by
      have hu : T ∪ (S ∩ slotForb L m) = S := Finset.sdiff_union_inter S (slotForb L m)
      have hd : Disjoint T (S ∩ slotForb L m) := Finset.disjoint_sdiff_inter S (slotForb L m)
      have hs1 : ∑ y ∈ T, y + ∑ y ∈ S ∩ slotForb L m, y = ∑ y ∈ S, y := by
        rw [← Finset.sum_union hd, hu]
      rw [hSinter, Finset.sum_insert hLnotImg,
          Finset.sum_image (fun r₁ hr₁ r₂ hr₂ heq => hAinj hr₁ hr₂ heq)] at hs1
      omega
    have hbase_le : L + ∑ r ∈ A, (L - 2 * r) ≤ n := by omega
    have hTDO : T ∈ DOExcl (slotForb L m) (n - (L + ∑ r ∈ A, (L - 2 * r))) := by
      rw [mem_DOExcl]
      refine ⟨fun y hy => hSodd y (Finset.mem_sdiff.mp hy).1, by omega, ?_⟩
      intro y hy hyT
      exact (Finset.mem_sdiff.mp hyT).2 hy
    simp only [RHS_fin, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
      Finset.mem_powersetCard, hbase_le, ↓reduceIte]
    refine ⟨hl_lt, ⟨by omega, hLodd, hL_ge⟩, ⟨fun r hr => (Finset.mem_filter.mp hr).1, hAcard⟩, hTDO⟩
  · rintro ⟨S₁, L₁, j₁⟩ h1 ⟨S₂, L₂, j₂⟩ h2 heq
    rw [mem_doHooks] at h1 h2
    dsimp only at h1 h2 heq
    set l₁ := (S₁.filter (fun y => j₁ < y ∧ y < L₁)).card
    set l₂ := (S₂.filter (fun y => j₂ < y ∧ y < L₂)).card
    have hl : l₁ = l₂ := by simpa using congrArg Sigma.fst heq
    have hL : L₁ = L₂ := by
      have := congrArg (fun x => x.2.1) heq
      simpa using this
    subst hL
    have hj : j₁ = j₂ := by omega
    subst hj
    -- Now reconstruct `S₁ = S₂` from `A₁ = A₂` and `T₁ = T₂`
    have hA : (Finset.Icc 1 ((t - 1 - l₁) / 2)).filter (fun r => L₁ - 2 * r ∈ S₁) =
        (Finset.Icc 1 ((t - 1 - l₂) / 2)).filter (fun r => L₁ - 2 * r ∈ S₂) := by
      have := congrArg (fun x => x.2.2.1) heq
      simpa using this
    have hT : S₁ \ slotForb L₁ ((t - 1 - l₁) / 2) = S₂ \ slotForb L₁ ((t - 1 - l₂) / 2) := by
      have := congrArg (fun x => x.2.2.2) heq
      simpa using this
    rw [← hl] at hA hT
    set m := (t - 1 - l₁) / 2
    have hS : S₁ = S₂ := by
      ext y
      by_cases hy : y ∈ slotForb L₁ m
      · rw [mem_slotForb] at hy
        rcases hy with ⟨r, hrm, rfl⟩
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · simp [h1.2.1, h2.2.1]
        · have hmem : r ∈ (Finset.Icc 1 m).filter (fun r => L₁ - 2 * r ∈ S₁) ↔
              r ∈ (Finset.Icc 1 m).filter (fun r => L₁ - 2 * r ∈ S₂) := by rw [hA]
          simpa [Finset.mem_filter, Finset.mem_Icc, show 1 ≤ r by omega, hrm] using hmem
      · have hmem : y ∈ S₁ \ slotForb L₁ m ↔ y ∈ S₂ \ slotForb L₁ m := by rw [hT]
        simpa [Finset.mem_sdiff, hy] using hmem
    subst hS
    rfl
  · rintro ⟨l, L, A, T⟩ hx
    have hx' : l < t ∧ (L < n + 1 ∧ Odd L ∧ t - l ≤ L) ∧
        (A ⊆ Finset.Icc 1 ((t - 1 - l) / 2) ∧ A.card = l) ∧
        L + (∑ r ∈ A, (L - 2 * r)) ≤ n ∧
        T ∈ DOExcl (slotForb L ((t - 1 - l) / 2)) (n - (L + ∑ r ∈ A, (L - 2 * r))) := by
      simp only [RHS_fin, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Finset.mem_powersetCard] at hx
      rcases hx with ⟨h1, h2, h3, h4⟩
      split_ifs at h4 with hle
      · exact ⟨h1, h2, h3, hle, h4⟩
      · simp at h4
    set m := (t - 1 - l) / 2
    set S := T ∪ insert L (A.image (fun r => L - 2 * r))
    set j := L - (t - l)
    have h2m_lt_L : 2 * m < L := by omega
    have hAinj : Set.InjOn (fun r => L - 2 * r) (A : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      dsimp only at heq
      have h1 := Finset.mem_Icc.mp (hx'.2.2.1.1 hr₁)
      have h2 := Finset.mem_Icc.mp (hx'.2.2.1.1 hr₂)
      omega
    have hLnotImg : L ∉ A.image (fun r => L - 2 * r) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨r, hr, heq⟩
      have h1 := Finset.mem_Icc.mp (hx'.2.2.1.1 hr)
      omega
    have hdisj : Disjoint T (insert L (A.image (fun r => L - 2 * r))) := by
      rw [Finset.disjoint_right]
      intro y hyins hyT
      have hTforb := (mem_DOExcl.mp hx'.2.2.2.2).2.2
      rcases Finset.mem_insert.mp hyins with rfl | hyimg
      · exact hTforb y (mem_slotForb.mpr ⟨0, Nat.zero_le _, by simp⟩) hyT
      · rcases Finset.mem_image.mp hyimg with ⟨r, hr, rfl⟩
        have hrm := (Finset.mem_Icc.mp (hx'.2.2.1.1 hr)).2
        exact hTforb (L - 2 * r) (mem_slotForb.mpr ⟨r, hrm, rfl⟩) hyT
    have hSDO : S ∈ DO n := by
      rw [mem_DO]
      have hTprop := mem_DOExcl.mp hx'.2.2.2.2
      constructor
      · intro y hyS
        rcases Finset.mem_union.mp hyS with hyT | hyins
        · exact hTprop.1 y hyT
        · rcases Finset.mem_insert.mp hyins with rfl | hyimg
          · exact hx'.2.1.2.1
          · rcases Finset.mem_image.mp hyimg with ⟨r, hr, rfl⟩
            have hrm := (Finset.mem_Icc.mp (hx'.2.2.1.1 hr)).2
            rcases hx'.2.1.2.1 with ⟨a, ha⟩
            exact ⟨a - r, by omega⟩
      · rw [Finset.sum_union hdisj, Finset.sum_insert hLnotImg,
            Finset.sum_image (fun r₁ hr₁ r₂ hr₂ heq => hAinj hr₁ hr₂ heq), hTprop.2.1]
        omega
    have hfilt : S.filter (fun y => j < y ∧ y < L) = A.image (fun r => L - 2 * r) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_image, S]
      constructor
      · rintro ⟨hyT | rfl | ⟨r, hr, rfl⟩, hjy, hyL⟩
        · exfalso
          have hTprop := mem_DOExcl.mp hx'.2.2.2.2
          rcases hx'.2.1.2.1 with ⟨a, ha⟩
          rcases hTprop.1 y hyT with ⟨b, hb⟩
          exact hTprop.2.2 y (mem_slotForb.mpr ⟨a - b, by omega, by omega⟩) hyT
        · omega
        · exact ⟨r, hr, rfl⟩
      · rintro ⟨r, hr, rfl⟩
        have hrI := Finset.mem_Icc.mp (hx'.2.2.1.1 hr)
        exact ⟨Or.inr (Or.inr ⟨r, hr, rfl⟩), by omega, by omega⟩
    have hfilt_card : (S.filter (fun y => j < y ∧ y < L)).card = l := by
      rw [hfilt, Finset.card_image_of_injOn hAinj, hx'.2.2.1.2]
    have hA_eq : (Finset.Icc 1 m).filter (fun r => L - 2 * r ∈ S) = A := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
        Finset.mem_image, S]
      constructor
      · rintro ⟨⟨hr1, hrm⟩, hyT | heqL | ⟨r', hr', heq⟩⟩
        · exfalso
          exact (mem_DOExcl.mp hx'.2.2.2.2).2.2 (L - 2 * r) (mem_slotForb.mpr ⟨r, hrm, rfl⟩) hyT
        · omega
        · have hr'I := Finset.mem_Icc.mp (hx'.2.2.1.1 hr')
          have : r = r' := by omega
          rwa [this]
      · intro hr
        have hrI := Finset.mem_Icc.mp (hx'.2.2.1.1 hr)
        exact ⟨hrI, Or.inr (Or.inr ⟨r, hr, rfl⟩)⟩
    have hT_eq : S \ slotForb L m = T := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
        mem_slotForb, S]
      constructor
      · rintro ⟨hyT | rfl | ⟨r, hr, rfl⟩, hnot⟩
        · exact hyT
        · exfalso; exact hnot ⟨0, Nat.zero_le _, by simp⟩
        · exfalso
          have hrm := (Finset.mem_Icc.mp (hx'.2.2.1.1 hr)).2
          exact hnot ⟨r, hrm, rfl⟩
      · intro hyT
        refine ⟨Or.inl hyT, ?_⟩
        rintro ⟨r, hrm, rfl⟩
        exact (mem_DOExcl.mp hx'.2.2.2.2).2.2 (L - 2 * r) (mem_slotForb.mpr ⟨r, hrm, rfl⟩) hyT
    refine ⟨⟨S, (L, j)⟩, ?_, ?_⟩
    · rw [mem_doHooks]
      dsimp only
      refine ⟨hSDO, Finset.mem_union_right _ (Finset.mem_insert_self _ _), by omega, ?_⟩
      rw [hfilt_card]
      omega
    · dsimp only
      simp only [hfilt_card]
      change (⟨l, L, (Finset.Icc 1 m).filter (fun r => L - 2 * r ∈ S), S \ slotForb L m⟩ :
          Σ l : ℕ, Σ L : ℕ, Σ A : Finset ℕ, Finset ℕ) = ⟨l, L, A, T⟩
      rw [hA_eq, hT_eq]

/-! ### Module 1b: Infinite product generating functions `F`, `FExcl`, and `B_t` -/

/-- The distinct-odd partition generating function `F(q) = ∏_{k ≥ 0} (1 + q^(2*k+1))`. -/
noncomputable def Fprod (q : ℂ) : ℂ :=
  ∏' k : ℕ, (1 + q ^ (2 * k + 1))

/-- The pole-free excluded product `∏_{k ≥ 0, 2*k+1 ∉ Forb} (1 + q^(2*k+1))`. -/
noncomputable def FExcl (Forb : Finset ℕ) (q : ℂ) : ℂ :=
  ∏' k : ℕ, if 2 * k + 1 ∈ Forb then (1 : ℂ) else 1 + q ^ (2 * k + 1)

/-- The real distinct-odd generating function `∏_{k ≥ 0} (1 + r^(2*k+1))`. -/
noncomputable def FprodR (r : ℝ) : ℝ :=
  ∏' k : ℕ, (1 + r ^ (2 * k + 1))

lemma summable_odd_pow_norm {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ => ‖q ^ (2 * k + 1)‖) := by
  have hq2 : ‖q‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg q]
  have hgeom : Summable (fun k : ℕ => ‖q‖ * (‖q‖ ^ 2) ^ k) :=
    (summable_geometric_of_lt_one (sq_nonneg _) hq2).mul_left ‖q‖
  refine hgeom.congr fun k => ?_
  rw [norm_pow, pow_add, pow_one, pow_mul, mul_comm]

lemma multipliable_Fprod {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun k : ℕ => (1 : ℂ) + q ^ (2 * k + 1)) :=
  multipliable_one_add_of_summable (summable_odd_pow_norm hq)

lemma multipliable_FExcl (Forb : Finset ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun k : ℕ => if 2 * k + 1 ∈ Forb then (1 : ℂ) else 1 + q ^ (2 * k + 1)) := by
  have hEq : (fun k : ℕ => if 2 * k + 1 ∈ Forb then (1 : ℂ) else 1 + q ^ (2 * k + 1)) =
      (fun k : ℕ => 1 + if 2 * k + 1 ∈ Forb then (0 : ℂ) else q ^ (2 * k + 1)) := by
    ext k; split_ifs <;> simp
  rw [hEq]
  refine multipliable_one_add_of_summable ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (summable_odd_pow_norm hq)
  split_ifs
  · simp
  · exact le_rfl

/-- Finite product expansion over odd parts `< 2 * N` avoiding `Forb`. -/
lemma prod_range_excl_eq_sum_powerset (Forb : Finset ℕ) (N : ℕ) (q : ℂ) :
    (∏ k ∈ Finset.range N, if 2 * k + 1 ∈ Forb then (1 : ℂ) else 1 + q ^ (2 * k + 1)) =
      ∑ S ∈ (((Finset.range N).image (fun k => 2 * k + 1)) \ Forb).powerset,
        q ^ (∑ x ∈ S, x) := by
  set U := ((Finset.range N).image (fun k => 2 * k + 1)) \ Forb
  have h1 : (∏ k ∈ Finset.range N, if 2 * k + 1 ∈ Forb then (1 : ℂ) else 1 + q ^ (2 * k + 1)) =
      ∏ k ∈ (Finset.range N).filter (fun k => 2 * k + 1 ∉ Forb), (1 + q ^ (2 * k + 1)) := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases h : 2 * k + 1 ∈ Forb <;> simp [h]
  have hU : U = ((Finset.range N).filter (fun k => 2 * k + 1 ∉ Forb)).image (fun k => 2 * k + 1) := by
    ext x
    simp only [U, Finset.mem_sdiff, Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hnot⟩; exact ⟨k, ⟨hk, hnot⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hnot⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hnot⟩
  rw [h1, hU, ← Finset.prod_image (f := fun x => (1 : ℂ) + q ^ x) (by intro a _ b _ hab; dsimp only at hab; omega)]
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_pow_eq_pow_sum]

/-- Summability of `qStar n * r ^ n` for `0 ≤ r < 1`. -/
lemma summable_qStar_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (qStar n : ℝ) * r ^ n) := by
  refine summable_of_sum_range_le (c := Real.exp (1 / (1 - r)))
    (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _)) fun N => ?_
  set U := (Finset.range N).image (fun k => 2 * k + 1)
  have hprod : ∏ x ∈ U, (1 + r ^ x) = ∑ S ∈ U.powerset, r ^ (∑ x ∈ S, x) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_pow_eq_pow_sum]
  have hsum_le : ∑ m ∈ Finset.range N, (qStar m : ℝ) * r ^ m ≤
      ∑ S ∈ U.powerset, r ^ (∑ x ∈ S, x) := by
    have hDO_sub : (Finset.range N).biUnion DO ⊆ U.powerset := by
      intro S hS
      rw [Finset.mem_biUnion] at hS
      rcases hS with ⟨m, hm, hSm⟩
      rw [Finset.mem_range] at hm
      rw [mem_DO] at hSm
      rw [Finset.mem_powerset]
      intro x hx
      have hle : x ≤ ∑ y ∈ S, y :=
        Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
      rcases hSm.1 x hx with ⟨k, rfl⟩
      rw [Finset.mem_image]
      exact ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    have hLHS : ∑ m ∈ Finset.range N, (qStar m : ℝ) * r ^ m =
        ∑ S ∈ (Finset.range N).biUnion DO, r ^ (∑ x ∈ S, x) := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun m _ => ?_
        have hcongr : ∑ S ∈ DO m, r ^ (∑ x ∈ S, x) = ∑ _S ∈ DO m, r ^ m :=
          Finset.sum_congr rfl fun S hS => by rw [(mem_DO.mp hS).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, qStar]
      · intro m₁ _ m₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro S h1 h2
        exact hne ((mem_DO.mp h1).2.symm.trans (mem_DO.mp h2).2)
    rw [hLHS]
    exact Finset.sum_le_sum_of_subset_of_nonneg hDO_sub fun S _ _ => pow_nonneg hr0 _
  have hprod_le : ∏ x ∈ U, (1 + r ^ x) ≤ Real.exp (1 / (1 - r)) := by
    calc ∏ x ∈ U, (1 + r ^ x)
        ≤ ∏ x ∈ U, Real.exp (r ^ x) :=
          Finset.prod_le_prod (fun _ _ => by positivity) (fun x _ => by
            linarith [Real.add_one_le_exp (r ^ x)])
      _ = Real.exp (∑ x ∈ U, r ^ x) := (Real.exp_sum U _).symm
      _ ≤ Real.exp (1 / (1 - r)) := by
          apply Real.exp_le_exp.mpr
          have hsub : U ⊆ Finset.range (2 * N) := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
            rw [Finset.mem_range] at hk ⊢; omega
          calc ∑ x ∈ U, r ^ x
              ≤ ∑ x ∈ Finset.range (2 * N), r ^ x :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hr0 _
            _ ≤ ∑' x : ℕ, r ^ x :=
                (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun _ _ => pow_nonneg hr0 _)
            _ = 1 / (1 - r) := by rw [tsum_geometric_of_lt_one hr0 hr1, one_div]
  linarith

/-- Generating function identity for distinct-odd partitions avoiding a finite set `Forb`. -/
lemma tsum_DOExcl_eq_FExcl (Forb : Finset ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, ((DOExcl Forb m).card : ℂ) * q ^ m) = FExcl Forb q := by
  have hsum_qstar : Summable (fun m : ℕ => (qStar m : ℝ) * ‖q‖ ^ m) :=
    summable_qStar_mul_pow (norm_nonneg q) hq
  have hsum_excl : Summable (fun m : ℕ => ((DOExcl Forb m).card : ℂ) * q ^ m) := by
    refine Summable.of_norm_bounded hsum_qstar fun m => ?_
    rw [norm_mul, Complex.norm_natCast, norm_pow]
    have hle : (DOExcl Forb m).card ≤ qStar m := Finset.card_filter_le _ _
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (pow_nonneg (norm_nonneg q) m)
  -- Compare partial sums `∑ m ∈ range (2*N)` with finite products `∏ k ∈ range N`.
  have htend_sum : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range (2 * N),
      ((DOExcl Forb m).card : ℂ) * q ^ m) atTop
      (nhds (∑' m : ℕ, ((DOExcl Forb m).card : ℂ) * q ^ m)) :=
    (hsum_excl.hasSum.tendsto_sum_nat).comp
      (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  have htend_prod : Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N,
      if 2 * k + 1 ∈ Forb then (1 : ℂ) else 1 + q ^ (2 * k + 1)) atTop (nhds (FExcl Forb q)) :=
    (multipliable_FExcl Forb hq).hasProd.tendsto_prod_nat
  have hdiff_zero : Tendsto (fun N : ℕ =>
      (∏ k ∈ Finset.range N, if 2 * k + 1 ∈ Forb then (1 : ℂ) else 1 + q ^ (2 * k + 1)) -
      (∑ m ∈ Finset.range (2 * N), ((DOExcl Forb m).card : ℂ) * q ^ m)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have htail : Tendsto (fun N : ℕ => ∑' m : ℕ, (qStar (m + 2 * N) : ℝ) * ‖q‖ ^ (m + 2 * N))
        atTop (nhds 0) := by
      have heq : ∀ N : ℕ, (∑' m : ℕ, (qStar (m + 2 * N) : ℝ) * ‖q‖ ^ (m + 2 * N)) =
          (∑' m : ℕ, (qStar m : ℝ) * ‖q‖ ^ m) -
            ∑ m ∈ Finset.range (2 * N), (qStar m : ℝ) * ‖q‖ ^ m := fun N => by
        linarith [hsum_qstar.sum_add_tsum_nat_add (2 * N)]
      simp_rw [heq]
      have h1 : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range (2 * N), (qStar m : ℝ) * ‖q‖ ^ m)
          atTop (nhds (∑' m : ℕ, (qStar m : ℝ) * ‖q‖ ^ m)) :=
        (hsum_qstar.hasSum.tendsto_sum_nat).comp
          (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' m : ℕ, (qStar m : ℝ) * ‖q‖ ^ m)).sub h1
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htail
    rw [prod_range_excl_eq_sum_powerset]
    set U := ((Finset.range N).image (fun k => 2 * k + 1)) \ Forb
    have hpart : (Finset.range (2 * N)).biUnion (DOExcl Forb) ⊆ U.powerset := by
      intro S hS
      rcases Finset.mem_biUnion.mp hS with ⟨m, hm, hSm⟩
      rw [Finset.mem_range] at hm
      rw [mem_DOExcl] at hSm
      rw [Finset.mem_powerset]
      intro x hx
      have hle : x ≤ ∑ y ∈ S, y :=
        Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
      rcases hSm.1 x hx with ⟨k, rfl⟩
      rw [Finset.mem_sdiff, Finset.mem_image]
      refine ⟨⟨k, Finset.mem_range.mpr (by omega), rfl⟩, fun hforb => hSm.2.2 _ hforb hx⟩
    have hsum_eq : ∑ m ∈ Finset.range (2 * N), ((DOExcl Forb m).card : ℂ) * q ^ m =
        ∑ S ∈ (Finset.range (2 * N)).biUnion (DOExcl Forb), q ^ (∑ x ∈ S, x) := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun m _ => ?_
        have hcongr : ∑ S ∈ DOExcl Forb m, q ^ (∑ x ∈ S, x) = ∑ _S ∈ DOExcl Forb m, q ^ m :=
          Finset.sum_congr rfl fun S hS => by rw [(mem_DOExcl.mp hS).2.1]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      · intro m₁ _ m₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro S h1 h2
        exact hne ((mem_DOExcl.mp h1).2.1.symm.trans (mem_DOExcl.mp h2).2.1)
    rw [hsum_eq, ← Finset.sum_sdiff_eq_sub hpart]
    -- Bound norm of the remaining terms (all have sum `≥ 2 * N` and belong to `DO (∑ x ∈ S, x)`!)
    set Rem := U.powerset \ (Finset.range (2 * N)).biUnion (DOExcl Forb)
    have hRem_ge : ∀ S ∈ Rem, 2 * N ≤ ∑ x ∈ S, x := by
      intro S hS
      rw [Finset.mem_sdiff, Finset.mem_powerset] at hS
      by_contra hlt
      push Not at hlt
      apply hS.2
      rw [Finset.mem_biUnion]
      refine ⟨∑ x ∈ S, x, Finset.mem_range.mpr hlt, ?_⟩
      rw [mem_DOExcl]
      refine ⟨?_, rfl, ?_⟩
      · intro x hx
        have hxU := Finset.mem_sdiff.mp (hS.1 hx)
        rcases Finset.mem_image.mp hxU.1 with ⟨k, _, rfl⟩
        exact ⟨k, rfl⟩
      · intro x hxForb hxS
        exact (Finset.mem_sdiff.mp (hS.1 hxS)).2 hxForb
    have hRem_DO : ∀ S ∈ Rem, S ∈ DO (∑ x ∈ S, x) := by
      intro S hS
      rw [Finset.mem_sdiff, Finset.mem_powerset] at hS
      rw [mem_DO]
      refine ⟨fun x hx => ?_, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_sdiff.mp (hS.1 hx)).1 with ⟨k, _, rfl⟩
      exact ⟨k, rfl⟩
    set M := (Rem.image (fun S => ∑ x ∈ S, x)).sup id + 1
    have hRem_sub : Rem ⊆ (Finset.Ico (2 * N) (max (2 * N) M)).biUnion DO := by
      intro S hS
      rw [Finset.mem_biUnion]
      refine ⟨∑ x ∈ S, x, Finset.mem_Ico.mpr ⟨hRem_ge S hS, ?_⟩, hRem_DO S hS⟩
      have hle : ∑ x ∈ S, x ≤ (Rem.image (fun S => ∑ x ∈ S, x)).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hS)
      omega
    calc ‖∑ S ∈ Rem, q ^ (∑ x ∈ S, x)‖
        ≤ ∑ S ∈ Rem, ‖q ^ (∑ x ∈ S, x)‖ := norm_sum_le _ _
      _ = ∑ S ∈ Rem, ‖q‖ ^ (∑ x ∈ S, x) := by simp_rw [norm_pow]
      _ ≤ ∑ S ∈ (Finset.Ico (2 * N) (max (2 * N) M)).biUnion DO, ‖q‖ ^ (∑ x ∈ S, x) :=
          Finset.sum_le_sum_of_subset_of_nonneg hRem_sub fun _ _ _ => pow_nonneg (norm_nonneg q) _
      _ = ∑ m ∈ Finset.Ico (2 * N) (max (2 * N) M), (qStar m : ℝ) * ‖q‖ ^ m := by
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun m _ => ?_
            have hcongr : ∑ S ∈ DO m, ‖q‖ ^ (∑ x ∈ S, x) = ∑ _S ∈ DO m, ‖q‖ ^ m :=
              Finset.sum_congr rfl fun S hS => by rw [(mem_DO.mp hS).2]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul, qStar]
          · intro m₁ _ m₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro S h1 h2
            exact hne ((mem_DO.mp h1).2.symm.trans (mem_DO.mp h2).2)
      _ = ∑ k ∈ Finset.range (max (2 * N) M - 2 * N),
            (qStar (k + 2 * N) : ℝ) * ‖q‖ ^ (k + 2 * N) := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ => by ring_nf
      _ ≤ ∑' k : ℕ, (qStar (k + 2 * N) : ℝ) * ‖q‖ ^ (k + 2 * N) :=
          ((summable_nat_add_iff (2 * N)).mpr hsum_qstar).sum_le_tsum _
            (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg q) _))
  have hsub := htend_prod.sub htend_sum
  have hzero := tendsto_nhds_unique hdiff_zero hsub
  exact (sub_eq_zero.mp hzero.symm).symm

/-- Relation between `FExcl Forb q` and `Fprod q`: multiplying back the excluded factors! -/
lemma FExcl_mul_prod_eq_Fprod {Forb : Finset ℕ} (hodd : ∀ x ∈ Forb, Odd x) {q : ℂ} (hq : ‖q‖ < 1) :
    FExcl Forb q * (∏ x ∈ Forb, (1 + q ^ x)) = Fprod q := by
  set K := Forb.image (· / 2)
  have hK : ∀ k : ℕ, k ∈ K ↔ 2 * k + 1 ∈ Forb := by
    intro k
    simp only [K, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, hk⟩
      rcases hodd x hx with ⟨a, rfl⟩
      have : a = k := by omega
      rwa [← this]
    · intro h
      exact ⟨2 * k + 1, h, by omega⟩
  have hprod_eq : ∏ x ∈ Forb, (1 + q ^ x) = ∏ k ∈ K, (1 + q ^ (2 * k + 1)) := by
    refine Finset.prod_bij (fun x _ => x / 2) ?_ ?_ ?_ ?_
    · intro x hx; exact Finset.mem_image_of_mem _ hx
    · intro x₁ h1 x₂ h2 heq
      rcases hodd x₁ h1 with ⟨a₁, rfl⟩
      rcases hodd x₂ h2 with ⟨a₂, rfl⟩
      omega
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · intro x hx
      rcases hodd x hx with ⟨a, rfl⟩
      have : 2 * ((2 * a + 1) / 2) + 1 = 2 * a + 1 := by omega
      rw [this]
  rw [hprod_eq]
  let a : ℕ → ℂ := fun k => if 2 * k + 1 ∈ Forb then 1 + q ^ (2 * k + 1) else 1
  let b : ℕ → ℂ := fun k => if 2 * k + 1 ∈ Forb then 1 else 1 + q ^ (2 * k + 1)
  have ha_mul : Multipliable a := by
    refine multipliable_of_ne_finset_one (s := K) fun k hk => ?_
    dsimp only [a]; exact if_neg (fun h => hk ((hK k).mpr h))
  have ha_tprod : ∏' k : ℕ, a k = ∏ k ∈ K, (1 + q ^ (2 * k + 1)) := by
    rw [tprod_eq_prod (s := K)]
    · refine Finset.prod_congr rfl fun k hk => ?_
      dsimp only [a]; rw [if_pos ((hK k).mp hk)]
    · intro k hk
      dsimp only [a]; exact if_neg (fun h => hk ((hK k).mpr h))
  have hb_mul : Multipliable b := multipliable_FExcl Forb hq
  rw [← ha_tprod, mul_comm]
  change (∏' k : ℕ, a k) * (∏' k : ℕ, b k) = Fprod q
  rw [← ha_mul.tprod_mul hb_mul]
  unfold Fprod
  refine tprod_congr fun k => ?_
  dsimp only [a, b]
  split_ifs <;> ring

/-! ### Module 1c: Generating function `B_t(q)` in pole-free and factored forms -/

/-- The generating function `B_t(q) = ∑' n, (bStar t n : ℂ) * q ^ n`. -/
noncomputable def Bfun (t : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, (bStar t n : ℂ) * q ^ n

/-- The slot sum factor `S_t(q)` such that `B_t(q) = Fprod q * S_t(q)` for `‖q‖ < 1`. -/
noncomputable def Sfun (t : ℕ) (q : ℂ) : ℂ :=
  ∑ l ∈ Finset.range t,
    ∑' j : ℕ,
      let L := 2 * j + 1
      let m := (t - 1 - l) / 2
      if t - l ≤ L then
        (q ^ L / (1 + q ^ L)) *
          ∑ A ∈ (Finset.Icc 1 m).powersetCard l,
            (∏ r ∈ A, (q ^ (L - 2 * r) / (1 + q ^ (L - 2 * r)))) *
            (∏ r ∈ (Finset.Icc 1 m) \ A, ((1 : ℂ) / (1 + q ^ (L - 2 * r))))
      else 0

lemma slotForb_odd {L m : ℕ} (hL : Odd L) (h2m : 2 * m < L) :
    ∀ x ∈ slotForb L m, Odd x := by
  intro x hx
  rw [mem_slotForb] at hx
  rcases hx with ⟨r, hrm, rfl⟩
  rcases hL with ⟨a, rfl⟩
  exact ⟨a - r, by omega⟩

lemma slotForb_prod_split {L m : ℕ} (h2m : 2 * m < L) (q : ℂ)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 m) :
    (∏ x ∈ slotForb L m, (1 + q ^ x)) =
      (1 + q ^ L) * (∏ r ∈ A, (1 + q ^ (L - 2 * r))) *
        (∏ r ∈ (Finset.Icc 1 m) \ A, (1 + q ^ (L - 2 * r))) := by
  have hinj : Set.InjOn (fun r => L - 2 * r) (Finset.range (m + 1) : Set ℕ) := by
    intro r₁ h1 r₂ h2 heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_range] at h1 h2
    omega
  have h1 : ∏ x ∈ slotForb L m, (1 + q ^ x) =
      ∏ r ∈ Finset.range (m + 1), (1 + q ^ (L - 2 * r)) := by
    unfold slotForb
    rw [Finset.prod_image hinj]
  rw [h1]
  have hsplit0 : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 m := by simp
  rw [hsplit0, Finset.prod_insert h0not]
  simp only [mul_zero, Nat.sub_zero]
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA]

lemma one_add_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℂ) + q ^ k ≠ 0 := by
  intro h
  have h1 : ‖q ^ k‖ = 1 := by
    have : q ^ k = -1 := eq_neg_of_add_eq_zero_right h
    rw [this, norm_neg, norm_one]
  rw [norm_pow] at h1
  have hlt : ‖q‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  linarith

/-- `(j, n)` summand of the slot decomposition in `ℂ`. -/
def slotTermC (t : ℕ) (q : ℂ) (l j n : ℕ) : ℂ :=
  let L := 2 * j + 1
  let m := (t - 1 - l) / 2
  if t - l ≤ L then
    ∑ A ∈ (Finset.Icc 1 m).powersetCard l,
      if L + ∑ r ∈ A, (L - 2 * r) ≤ n then
        ((DOExcl (slotForb L m) (n - (L + ∑ r ∈ A, (L - 2 * r)))).card : ℂ) * q ^ n
      else 0
  else 0

/-- `(j, n)` summand of the slot decomposition in `ℝ` (absolute value bound). -/
def slotTermR (t : ℕ) (r : ℝ) (l j n : ℕ) : ℝ :=
  let L := 2 * j + 1
  let m := (t - 1 - l) / 2
  if t - l ≤ L then
    ∑ A ∈ (Finset.Icc 1 m).powersetCard l,
      if L + ∑ r' ∈ A, (L - 2 * r') ≤ n then
        ((DOExcl (slotForb L m) (n - (L + ∑ r' ∈ A, (L - 2 * r')))).card : ℝ) * r ^ n
      else 0
  else 0

lemma summable_slotTermR (t l : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (Function.uncurry (slotTermR t r l)) := by
  have hqstar : Summable (fun u : ℕ => (qStar u : ℝ) * r ^ u) :=
    summable_qStar_mul_pow hr0 hr1
  have hgeom : Summable (fun j : ℕ => r ^ (2 * j + 1)) := by
    have hEq : (fun j : ℕ => r ^ (2 * j + 1)) = fun j => r * (r ^ 2) ^ j := by
      ext j; rw [pow_add, pow_one, pow_mul, mul_comm]
    rw [hEq]
    exact (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left r
  set m := (t - 1 - l) / 2
  have hinner : ∀ j : ℕ, Summable (slotTermR t r l j) := by
    intro j
    change Summable (fun n : ℕ => slotTermR t r l j n)
    dsimp only [slotTermR]
    split_ifs with hL
    · refine summable_sum fun A _ => ?_
      set base := (2 * j + 1) + ∑ r' ∈ A, ((2 * j + 1) - 2 * r')
      have hshift : Summable (fun n : ℕ =>
          if base ≤ n then (qStar (n - base) : ℝ) * r ^ n else 0) := by
        rw [← summable_nat_add_iff base]
        have hEq : (fun u : ℕ => if base ≤ u + base then
            (qStar (u + base - base) : ℝ) * r ^ (u + base) else 0) =
            fun u : ℕ => ((qStar u : ℝ) * r ^ u) * r ^ base := by
          ext u
          simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]
          ring
        rw [hEq]
        exact hqstar.mul_right _
      refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) hshift
      split_ifs
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
          (pow_nonneg hr0 n)
      · exact le_rfl
    · exact summable_zero
  have houter : Summable (fun j : ℕ => ∑' n : ℕ, slotTermR t r l j n) := by
    set C : ℝ := ((Finset.Icc 1 m).powersetCard l).card * (∑' u : ℕ, (qStar u : ℝ) * r ^ u)
    refine Summable.of_nonneg_of_le (fun j => tsum_nonneg fun n => by
        dsimp only [slotTermR]
        split_ifs
        · exact Finset.sum_nonneg fun A _ => by
            split_ifs
            · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 n)
            · exact le_rfl
        · exact le_rfl)
      (fun j => ?_) (hgeom.mul_left C)
    dsimp only [slotTermR]
    split_ifs with hL
    · rw [Summable.tsum_finsetSum (fun A _ => by
        set base := (2 * j + 1) + ∑ r' ∈ A, ((2 * j + 1) - 2 * r')
        have hshift : Summable (fun n : ℕ =>
            if base ≤ n then (qStar (n - base) : ℝ) * r ^ n else 0) := by
          rw [← summable_nat_add_iff base]
          have hEq : (fun u : ℕ => if base ≤ u + base then
              (qStar (u + base - base) : ℝ) * r ^ (u + base) else 0) =
              fun u : ℕ => ((qStar u : ℝ) * r ^ u) * r ^ base := by
            ext u
            simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]
            ring
          rw [hEq]; exact hqstar.mul_right _
        exact Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by
          split_ifs
          · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
              (pow_nonneg hr0 n)
          · exact le_rfl) hshift)]
      calc ∑ A ∈ (Finset.Icc 1 m).powersetCard l,
            ∑' n : ℕ, (if (2 * j + 1) + ∑ r' ∈ A, ((2 * j + 1) - 2 * r') ≤ n then
              ((DOExcl (slotForb (2 * j + 1) m)
                (n - ((2 * j + 1) + ∑ r' ∈ A, ((2 * j + 1) - 2 * r')))).card : ℝ) * r ^ n else 0)
          ≤ ∑ _A ∈ (Finset.Icc 1 m).powersetCard l,
              (∑' u : ℕ, (qStar u : ℝ) * r ^ u) * r ^ (2 * j + 1) := by
            refine Finset.sum_le_sum fun A _ => ?_
            set base := (2 * j + 1) + ∑ r' ∈ A, ((2 * j + 1) - 2 * r')
            have hts : (∑' n : ℕ, if base ≤ n then
                ((DOExcl (slotForb (2 * j + 1) m) (n - base)).card : ℝ) * r ^ n else 0) =
                (∑' u : ℕ, ((DOExcl (slotForb (2 * j + 1) m) u).card : ℝ) * r ^ u) *
                  r ^ base := by
              have hsumA : Summable (fun n : ℕ => if base ≤ n then
                  ((DOExcl (slotForb (2 * j + 1) m) (n - base)).card : ℝ) * r ^ n else 0) := by
                have hshift : Summable (fun n : ℕ =>
                    if base ≤ n then (qStar (n - base) : ℝ) * r ^ n else 0) := by
                  rw [← summable_nat_add_iff base]
                  have hEq : (fun u : ℕ => if base ≤ u + base then
                      (qStar (u + base - base) : ℝ) * r ^ (u + base) else 0) =
                      fun u : ℕ => ((qStar u : ℝ) * r ^ u) * r ^ base := by
                    ext u
                    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]
                    ring
                  rw [hEq]; exact hqstar.mul_right _
                refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by
                  split_ifs
                  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
                      (pow_nonneg hr0 n)
                  · exact le_rfl) hshift
              rw [← hsumA.sum_add_tsum_nat_add base]
              have h0 : ∑ n ∈ Finset.range base, (if base ≤ n then
                  ((DOExcl (slotForb (2 * j + 1) m) (n - base)).card : ℝ) * r ^ n else 0) = 0 :=
                Finset.sum_eq_zero fun n hn => if_neg (not_le.mpr (Finset.mem_range.mp hn))
              rw [h0, zero_add]
              simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add, ← mul_assoc,
                tsum_mul_right]
            rw [hts]
            have hq1 : (∑' u : ℕ, ((DOExcl (slotForb (2 * j + 1) m) u).card : ℝ) * r ^ u) ≤
                ∑' u : ℕ, (qStar u : ℝ) * r ^ u := by
              refine Summable.tsum_le_tsum (fun u => mul_le_mul_of_nonneg_right
                  (by exact_mod_cast Finset.card_filter_le _ _) (pow_nonneg hr0 u))
                (Summable.of_nonneg_of_le (fun u => by positivity) (fun u =>
                  mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
                    (pow_nonneg hr0 u)) hqstar) hqstar
            have hpow : r ^ base ≤ r ^ (2 * j + 1) :=
              pow_le_pow_of_le_one hr0 hr1.le (Nat.le_add_right _ _)
            exact mul_le_mul hq1 hpow (pow_nonneg hr0 _)
              (tsum_nonneg fun _ => by positivity)
        _ = C * r ^ (2 * j + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            dsimp only [C]
            ring
    · simp only [tsum_zero]
      have hC0 : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ => by positivity)
      exact mul_nonneg hC0 (pow_nonneg hr0 _)
  have hnonneg : (0 : ℕ × ℕ → ℝ) ≤ Function.uncurry (slotTermR t r l) := fun ⟨j, n⟩ => by
    dsimp only [Function.uncurry, slotTermR]
    split_ifs
    · exact Finset.sum_nonneg fun A _ => by
        split_ifs
        · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 n)
        · exact le_rfl
    · exact le_rfl
  exact (summable_prod_of_nonneg hnonneg).mpr ⟨hinner, houter⟩

lemma tsum_comm_nat {f : ℕ → ℕ → ℂ} (h : Summable (Function.uncurry f)) :
    (∑' n : ℕ, ∑' j : ℕ, f j n) = ∑' j : ℕ, ∑' n : ℕ, f j n :=
  h.tsum_comm'
    (fun j => h.comp_injective (i := fun n => (j, n)) (fun _ _ e => (Prod.mk.inj e).2))
    (fun n => h.comp_injective (i := fun j => (j, n)) (fun _ _ e => (Prod.mk.inj e).1))

lemma summable_uncurry_snd_C {f : ℕ → ℕ → ℂ} (h : Summable (Function.uncurry f)) (n : ℕ) :
    Summable (fun j => f j n) :=
  h.comp_injective (i := fun j => (j, n)) (fun _ _ e => (Prod.mk.inj e).1)

lemma summable_uncurry_snd_R {f : ℕ → ℕ → ℝ} (h : Summable (Function.uncurry f)) (n : ℕ) :
    Summable (fun j => f j n) :=
  h.comp_injective (i := fun j => (j, n)) (fun _ _ e => (Prod.mk.inj e).1)

lemma summable_and_tsum_shifted_DOExcl (Forb : Finset ℕ) (base : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => if base ≤ n then ((DOExcl Forb (n - base)).card : ℂ) * q ^ n else 0) ∧
    (∑' n : ℕ, if base ≤ n then ((DOExcl Forb (n - base)).card : ℂ) * q ^ n else 0) =
      q ^ base * FExcl Forb q := by
  have hqstar : Summable (fun u : ℕ => (qStar u : ℝ) * ‖q‖ ^ u) :=
    summable_qStar_mul_pow (norm_nonneg q) hq
  have hsumA : Summable (fun n : ℕ => if base ≤ n then
      ((DOExcl Forb (n - base)).card : ℂ) * q ^ n else 0) := by
    rw [← summable_nat_add_iff base]
    have hEq : (fun u : ℕ => if base ≤ u + base then
        ((DOExcl Forb (u + base - base)).card : ℂ) * q ^ (u + base) else 0) =
        fun u : ℕ => (((DOExcl Forb u).card : ℂ) * q ^ u) * q ^ base := by
      ext u; simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]; ring
    rw [hEq]
    have hcard : ∀ u : ℕ, ((DOExcl Forb u).card : ℝ) ≤ (qStar u : ℝ) := fun u =>
      Nat.cast_le.mpr (Finset.card_filter_le (DO u) _)
    have hbase : Summable (fun u : ℕ => ((DOExcl Forb u).card : ℂ) * q ^ u) :=
      Summable.of_norm_bounded hqstar fun u => by
        rw [norm_mul, Complex.norm_natCast, norm_pow]
        exact mul_le_mul_of_nonneg_right (hcard u) (pow_nonneg (norm_nonneg q) u)
    exact hbase.mul_right (q ^ base)
  refine ⟨hsumA, ?_⟩
  rw [← hsumA.sum_add_tsum_nat_add base]
  have h0 : ∑ n ∈ Finset.range base, (if base ≤ n then
      ((DOExcl Forb (n - base)).card : ℂ) * q ^ n else 0) = 0 :=
    Finset.sum_eq_zero fun n hn => if_neg (not_le.mpr (Finset.mem_range.mp hn))
  rw [h0, zero_add]
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]
  have hfactor : (fun u : ℕ => ((DOExcl Forb u).card : ℂ) * (q ^ u * q ^ base)) =
      fun u : ℕ => q ^ base * (((DOExcl Forb u).card : ℂ) * q ^ u) := by
    ext u; ring
  rw [hfactor, tsum_mul_left, tsum_DOExcl_eq_FExcl Forb hq]

lemma slotTermC_tsum_j (t l n : ℕ) (q : ℂ) :
    (∑' j : ℕ, slotTermC t q l j n) =
      ∑ L ∈ (Finset.range (n + 1)).filter (fun L => Odd L ∧ t - l ≤ L),
        ∑ A ∈ (Finset.Icc 1 ((t - 1 - l) / 2)).powersetCard l,
          if L + ∑ r ∈ A, (L - 2 * r) ≤ n then
            ((DOExcl (slotForb L ((t - 1 - l) / 2))
              (n - (L + ∑ r ∈ A, (L - 2 * r)))).card : ℂ) * q ^ n
          else 0 := by
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · have hsub : (Finset.range (n + 1)).filter (fun j => 2 * j + 1 ≤ n ∧ t - l ≤ 2 * j + 1) ⊆
        Finset.range (n + 1) := Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_bij (fun j _ => 2 * j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        exact ⟨by omega, ⟨j, rfl⟩, hj.2.2⟩
      · intro j₁ _ j₂ _ heq; omega
      · intro L hL
        simp only [Finset.mem_filter, Finset.mem_range] at hL
        rcases hL.2.1 with ⟨j, rfl⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hL.2.2⟩, rfl⟩
      · intro j hj
        simp only [Finset.mem_filter] at hj
        dsimp only [slotTermC]
        rw [if_pos hj.2.2]
    · intro j hj hnot
      simp only [Finset.mem_filter, Finset.mem_range, not_and] at hj hnot
      dsimp only [slotTermC]
      split_ifs with htl
      · apply Finset.sum_eq_zero
        intro A _
        have hgt : n < 2 * j + 1 := by omega
        rw [if_neg (by omega)]
      · rfl
  · intro j hj
    rw [Finset.mem_range, not_lt] at hj
    dsimp only [slotTermC]
    split_ifs
    · apply Finset.sum_eq_zero
      intro A _
      rw [if_neg (by omega)]
    · rfl

lemma slotTermR_tsum_j (t l n : ℕ) (r : ℝ) :
    (∑' j : ℕ, slotTermR t r l j n) =
      ∑ L ∈ (Finset.range (n + 1)).filter (fun L => Odd L ∧ t - l ≤ L),
        ∑ A ∈ (Finset.Icc 1 ((t - 1 - l) / 2)).powersetCard l,
          if L + ∑ r' ∈ A, (L - 2 * r') ≤ n then
            ((DOExcl (slotForb L ((t - 1 - l) / 2))
              (n - (L + ∑ r' ∈ A, (L - 2 * r')))).card : ℝ) * r ^ n
          else 0 := by
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · have hsub : (Finset.range (n + 1)).filter (fun j => 2 * j + 1 ≤ n ∧ t - l ≤ 2 * j + 1) ⊆
        Finset.range (n + 1) := Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_bij (fun j _ => 2 * j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        exact ⟨by omega, ⟨j, rfl⟩, hj.2.2⟩
      · intro j₁ _ j₂ _ heq; omega
      · intro L hL
        simp only [Finset.mem_filter, Finset.mem_range] at hL
        rcases hL.2.1 with ⟨j, rfl⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hL.2.2⟩, rfl⟩
      · intro j hj
        simp only [Finset.mem_filter] at hj
        dsimp only [slotTermR]
        rw [if_pos hj.2.2]
    · intro j hj hnot
      simp only [Finset.mem_filter, Finset.mem_range, not_and] at hj hnot
      dsimp only [slotTermR]
      split_ifs with htl
      · apply Finset.sum_eq_zero
        intro A _
        have hgt : n < 2 * j + 1 := by omega
        rw [if_neg (by omega)]
      · rfl
  · intro j hj
    rw [Finset.mem_range, not_lt] at hj
    dsimp only [slotTermR]
    split_ifs
    · apply Finset.sum_eq_zero
      intro A _
      rw [if_neg (by omega)]
    · rfl

/-- For `t ≥ 2` and `‖q‖ < 1`, `(bStar t n : ℝ) * ‖q‖ ^ n` is summable, and `Bfun t q` equals
the pole-free double sum over `(l, j, A)`. -/
lemma summable_bStar_and_Bfun_poleFree (t : ℕ) (ht : 2 ≤ t) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (bStar t n : ℝ) * ‖q‖ ^ n) ∧
    Bfun t q =
      ∑ l ∈ Finset.range t,
        ∑' j : ℕ,
          let L := 2 * j + 1
          let m := (t - 1 - l) / 2
          if t - l ≤ L then
            ∑ A ∈ (Finset.Icc 1 m).powersetCard l,
              q ^ (L + ∑ r ∈ A, (L - 2 * r)) * FExcl (slotForb L m) q
          else 0 := by
  set g := slotTermC t q
  set gR := slotTermR t ‖q‖
  have hsum_gR : ∀ l ∈ Finset.range t, Summable (Function.uncurry (gR l)) := fun l _ =>
    summable_slotTermR t l (norm_nonneg q) hq
  have hbR_eq : ∀ n : ℕ, (bStar t n : ℝ) * ‖q‖ ^ n = ∑ l ∈ Finset.range t, ∑' j : ℕ, gR l j n := by
    intro n
    rw [bStar_eq_slot_sum t n ht, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [slotTermR_tsum_j t l n ‖q‖, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    split_ifs <;> simp
  have hbC_eq : ∀ n : ℕ, (bStar t n : ℂ) * q ^ n = ∑ l ∈ Finset.range t, ∑' j : ℕ, g l j n := by
    intro n
    rw [bStar_eq_slot_sum t n ht, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [slotTermC_tsum_j t l n q, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    split_ifs <;> simp
  have hsum_bR : Summable (fun n : ℕ => (bStar t n : ℝ) * ‖q‖ ^ n) := by
    simp_rw [hbR_eq]
    refine summable_sum fun l hl => ?_
    have hnn : (0 : ℕ × ℕ → ℝ) ≤ Function.uncurry (gR l) ∘ Prod.swap := fun ⟨n, j⟩ => by
      dsimp only [Function.comp_apply, Prod.swap, Function.uncurry, gR, slotTermR]
      split_ifs
      · exact Finset.sum_nonneg fun A _ => by
          split_ifs
          · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg q) n)
          · exact le_rfl
      · exact le_rfl
    exact (summable_prod_of_nonneg hnn).mp (hsum_gR l hl).prod_symm |>.2
  have hsum_gC : ∀ l ∈ Finset.range t, Summable (Function.uncurry (g l)) := by
    intro l hl
    refine Summable.of_norm_bounded (hsum_gR l hl) fun ⟨j, n⟩ => ?_
    dsimp only [Function.uncurry, g, gR, slotTermC, slotTermR]
    split_ifs
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => ?_)
      split_ifs <;> simp [norm_pow]
    · simp
  refine ⟨hsum_bR, ?_⟩
  unfold Bfun
  simp_rw [hbC_eq]
  rw [Summable.tsum_finsetSum fun l hl => ?_]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [tsum_comm_nat (hsum_gC l hl)]
    refine tsum_congr fun j => ?_
    dsimp only [g, slotTermC]
    split_ifs with htl
    · rw [Summable.tsum_finsetSum fun A _ =>
        (summable_and_tsum_shifted_DOExcl (slotForb (2 * j + 1) ((t - 1 - l) / 2))
          ((2 * j + 1) + ∑ r ∈ A, ((2 * j + 1) - 2 * r)) hq).1]
      refine Finset.sum_congr rfl fun A _ =>
        (summable_and_tsum_shifted_DOExcl (slotForb (2 * j + 1) ((t - 1 - l) / 2))
          ((2 * j + 1) + ∑ r ∈ A, ((2 * j + 1) - 2 * r)) hq).2
    · simp
  · have hnn : (0 : ℕ × ℕ → ℝ) ≤ Function.uncurry (gR l) ∘ Prod.swap := fun ⟨n, j⟩ => by
      dsimp only [Function.comp_apply, Prod.swap, Function.uncurry, gR, slotTermR]
      split_ifs
      · exact Finset.sum_nonneg fun A _ => by
          split_ifs
          · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg q) n)
          · exact le_rfl
      · exact le_rfl
    refine Summable.of_norm_bounded
      ((summable_prod_of_nonneg hnn).mp (hsum_gR l hl).prod_symm).2
      fun n => ?_
    have hsumC_n : Summable (fun j : ℕ => g l j n) := summable_uncurry_snd_C (hsum_gC l hl) n
    have hsumR_n : Summable (fun j : ℕ => gR l j n) := summable_uncurry_snd_R (hsum_gR l hl) n
    refine (norm_tsum_le_tsum_norm hsumC_n.norm).trans
      (Summable.tsum_le_tsum (fun j => ?_) hsumC_n.norm hsumR_n)
    dsimp only [Function.comp_apply, Prod.swap, Function.uncurry, g, gR, slotTermC, slotTermR]
    split_ifs
    · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => by
        split_ifs <;> simp [norm_pow])
    · simp

/-- Factored form `Bfun t q = Fprod q * Sfun t q` for all `t ≥ 2` and `‖q‖ < 1`. -/
lemma Bfun_eq_Fprod_mul_Sfun (t : ℕ) (ht : 2 ≤ t) {q : ℂ} (hq : ‖q‖ < 1) :
    Bfun t q = Fprod q * Sfun t q := by
  rw [(summable_bStar_and_Bfun_poleFree t ht hq).2]
  unfold Sfun
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl_lt : l < t := Finset.mem_range.mp hl
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  dsimp only
  split_ifs with htl
  · set L := 2 * j + 1
    set m := (t - 1 - l) / 2
    have h2m : 2 * m < L := by omega
    have hLodd : Odd L := ⟨j, rfl⟩
    have hFrel := FExcl_mul_prod_eq_Fprod (slotForb_odd hLodd h2m) hq
    have hprod_ne : (∏ x ∈ slotForb L m, (1 + q ^ x)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun x hx => ?_
      rcases slotForb_odd hLodd h2m x hx with ⟨a, rfl⟩
      exact one_add_pow_ne_zero hq (by omega)
    have hFExcl : FExcl (slotForb L m) q = Fprod q / (∏ x ∈ slotForb L m, (1 + q ^ x)) := by
      exact eq_div_of_mul_eq hprod_ne hFrel
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hAsub : A ⊆ Finset.Icc 1 m := (Finset.mem_powersetCard.mp hA).1
    rw [hFExcl, slotForb_prod_split h2m q hAsub]
    have h1ne : (1 : ℂ) + q ^ L ≠ 0 := one_add_pow_ne_zero hq (by omega)
    have hAne : (∏ r ∈ A, ((1 : ℂ) + q ^ (L - 2 * r))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun r hr => ?_
      have hrm := (Finset.mem_Icc.mp (hAsub hr)).2
      exact one_add_pow_ne_zero hq (by omega)
    have hBne : (∏ r ∈ (Finset.Icc 1 m) \ A, ((1 : ℂ) + q ^ (L - 2 * r))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun r hr => ?_
      have hrm := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hr).1).2
      exact one_add_pow_ne_zero hq (by omega)
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const_one,
        Finset.prod_pow_eq_pow_sum, pow_add]
    field_simp [h1ne, hAne, hBne]
  · simp

/-! ### Module 2: Fourier-Cauchy coefficient extraction for `bStar t n` -/

lemma integral_cexp_I_int_mul (m : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul]
    push_cast
    ring
  · have hmC : (Complex.I * (m : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) / (Complex.I * (m : ℂ)))
          (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => Complex.I * (m : ℂ) * (x : ℂ)) (Complex.I * (m : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (m : ℂ))
      have h2 := (h1.cexp).div_const (Complex.I * (m : ℂ))
      simpa [mul_div_cancel_right₀ _ hmC] using h2
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))
        volume (-Real.pi) Real.pi := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : Complex.I * (m : ℂ) * (Real.pi : ℂ) =
          Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

/-- Exact Fourier-Cauchy integral representation of `bStar t n` on the circle `|q| = exp(-x)`. -/
lemma bStar_eq_integral (t n : ℕ) (ht : 2 ≤ t) {x : ℝ} (hx : 0 < x) :
    (bStar t n : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi,
          Bfun t (Complex.exp (-((x : ℂ) - Complex.I * (θ : ℂ)))) *
            Complex.exp ((n : ℂ) * ((x : ℂ) - Complex.I * (θ : ℂ))) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hpi]
  set r : ℝ := Real.exp (-x)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_pos : 0 < r := Real.exp_pos _
  have hnorm_q : ∀ θ : ℝ, ‖Complex.exp (-((x : ℂ) - Complex.I * (θ : ℂ)))‖ = r := by
    intro θ
    rw [Complex.norm_exp]
    simp [r]
  have hsum_b : Summable (fun k : ℕ => (bStar t k : ℝ) * r ^ k) := by
    have h := (summable_bStar_and_Bfun_poleFree t ht
      (q := (r : ℂ)) (by simpa [Complex.norm_real, abs_of_pos hr_pos] using hr_lt)).1
    simpa [Complex.norm_real, abs_of_pos hr_pos] using h
  -- Define term `F k θ := (bStar t k : ℂ) * exp(-k*(x - I*θ)) * exp(n*(x - I*θ))`.
  let F : ℕ → ℝ → ℂ := fun k θ =>
    (bStar t k : ℂ) * Complex.exp (-((x : ℂ) - Complex.I * (θ : ℂ))) ^ k *
      Complex.exp ((n : ℂ) * ((x : ℂ) - Complex.I * (θ : ℂ)))
  have hpt : ∀ θ : ℝ,
      Bfun t (Complex.exp (-((x : ℂ) - Complex.I * (θ : ℂ)))) *
        Complex.exp ((n : ℂ) * ((x : ℂ) - Complex.I * (θ : ℂ))) =
      ∑' k : ℕ, F k θ := by
    intro θ
    unfold Bfun
    rw [← tsum_mul_right]
  simp_rw [hpt]
  have hF_cont : ∀ k : ℕ, Continuous (F k) := fun k => by
    dsimp only [F]; fun_prop
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Set.Ioc (-Real.pi) Real.pi) volume := fun k =>
    (hF_cont k).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
  have hF_norm : ∀ k : ℕ, ∀ θ : ℝ, ‖F k θ‖ = (bStar t k : ℝ) * r ^ k * Real.exp (n * x) := by
    intro k θ
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, hnorm_q θ, Complex.norm_exp]
    simp
  have hF_sum : Summable (fun k : ℕ => ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖F k θ‖) := by
    have hEq : (fun k : ℕ => ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖F k θ‖) =
        fun k : ℕ => (2 * Real.pi * Real.exp (n * x)) * ((bStar t k : ℝ) * r ^ k) := by
      ext k
      simp_rw [hF_norm k]
      rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioc, smul_eq_mul]
      have hpos : 0 ≤ Real.pi - -Real.pi := by linarith [Real.pi_pos]
      rw [ENNReal.toReal_ofReal hpos]
      ring
    rw [hEq]
    exact hsum_b.mul_left _
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : ∀ k : ℕ, (∫ θ in Set.Ioc (-Real.pi) Real.pi, F k θ) =
      if k = n then (bStar t n : ℂ) * (2 * Real.pi : ℂ) else 0 := by
    intro k
    rw [← intervalIntegral.integral_of_le hpi]
    have hrew : ∀ θ : ℝ, F k θ =
        ((bStar t k : ℂ) * Complex.exp (((n : ℂ) - (k : ℂ)) * (x : ℂ))) *
          Complex.exp (Complex.I * (((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      intro θ
      dsimp only [F]
      rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul, integral_cexp_I_int_mul ((k : ℤ) - (n : ℤ))]
    by_cases hkn : k = n
    · subst hkn
      simp
    · have hne : ((k : ℤ) - (n : ℤ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkn)
      simp [hkn, hne]
  simp_rw [hterm]
  rw [tsum_ite_eq n]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * Real.pi := by positivity
    exact_mod_cast ne_of_gt this
  field_simp [h2pi]

/-! ### Module 3: Exact Weber-eta modular identity for `Fprod (exp (-w))` -/

/-- Euler product `Eprod q = ∏_{n ≥ 0} (1 - q^(n+1))`. -/
noncomputable def Eprod (q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - q ^ (n + 1))

lemma Eprod_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : Eprod q ≠ 0 := by
  unfold Eprod
  have hEq : (fun n : ℕ => (1 : ℂ) - q ^ (n + 1)) = fun n => 1 + (-q ^ (n + 1)) := by
    ext n; ring
  rw [hEq]
  refine tprod_one_add_ne_zero_of_summable (fun n => ?_) ?_
  · rw [← sub_eq_add_neg, sub_ne_zero]
    intro heq
    have : ‖q ^ (n + 1)‖ = 1 := by rw [← heq, norm_one]
    rw [norm_pow] at this
    have hlt : ‖q‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
    linarith
  · simpa [norm_neg, summable_nat_add_iff 1] using
      summable_geometric_of_lt_one (norm_nonneg q) hq

lemma Fprod_eq_Eprod_ratio {q : ℂ} (hq : ‖q‖ < 1) :
    Fprod q = Eprod (q ^ 2) ^ 2 / (Eprod q * Eprod (q ^ 4)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hmul_odd_minus : Multipliable (fun k : ℕ => (1 : ℂ) - q ^ (2 * k + 1)) := by
    have hEq : (fun k : ℕ => (1 : ℂ) - q ^ (2 * k + 1)) = fun k => 1 + (-q ^ (2 * k + 1)) := by
      ext k; ring
    rw [hEq]
    exact multipliable_one_add_of_summable (by simpa [norm_neg] using summable_odd_pow_norm hq)
  have hmul_even_minus : Multipliable (fun k : ℕ => (1 : ℂ) - (q ^ 2) ^ (k + 1)) :=
    ModularForm.multipliable_one_sub_pow hq2
  -- Step 1: `Eprod q = (∏' k, (1 - q^(2k+1))) * Eprod (q^2)`.
  have hE1 : Eprod q = (∏' k : ℕ, (1 - q ^ (2 * k + 1))) * Eprod (q ^ 2) := by
    unfold Eprod
    have h1 := tprod_even_mul_odd (f := fun n : ℕ => (1 : ℂ) - q ^ (n + 1))
      (by simpa only [show ∀ k, 2 * k + 1 = 2 * k + 1 from fun _ => rfl] using hmul_odd_minus)
      (by
        convert hmul_even_minus using 1
        ext k; rw [← pow_mul]; congr 2)
    rw [← h1]
    congr 1
    refine tprod_congr fun k => ?_
    rw [← pow_mul]
    congr 2
  -- Step 2: `Eprod (q^2) = (∏' k, (1 - q^(4k+2))) * Eprod (q^4)`.
  have hE2 : Eprod (q ^ 2) = (∏' k : ℕ, (1 - (q ^ 2) ^ (2 * k + 1))) * Eprod (q ^ 4) := by
    have h := tprod_even_mul_odd (f := fun n : ℕ => (1 : ℂ) - (q ^ 2) ^ (n + 1))
      (by
        have hEq : (fun k : ℕ => (1 : ℂ) - (q ^ 2) ^ (2 * k + 1)) =
            fun k => 1 + (-(q ^ 2) ^ (2 * k + 1)) := by ext k; ring
        rw [hEq]
        exact multipliable_one_add_of_summable (by simpa [norm_neg] using summable_odd_pow_norm hq2))
      (by
        convert ModularForm.multipliable_one_sub_pow hq4 using 1
        ext k; rw [← pow_mul, ← pow_mul]; congr 2; ring)
    unfold Eprod
    rw [← h]
    congr 1
    refine tprod_congr fun k => ?_
    rw [← pow_mul, ← pow_mul]; congr 2; ring
  -- Step 3: `Fprod q * (∏' k, (1 - q^(2k+1))) = ∏' k, (1 - (q^2)^(2k+1))`.
  have hFmul : Fprod q * (∏' k : ℕ, (1 - q ^ (2 * k + 1))) =
      ∏' k : ℕ, (1 - (q ^ 2) ^ (2 * k + 1)) := by
    unfold Fprod
    rw [← (multipliable_Fprod hq).tprod_mul hmul_odd_minus]
    refine tprod_congr fun k => ?_
    have hp : (q ^ 2) ^ (2 * k + 1) = (q ^ (2 * k + 1)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hp]; ring
  have hprod_eq : Fprod q * (Eprod q * Eprod (q ^ 4)) = Eprod (q ^ 2) ^ 2 := by
    calc Fprod q * (Eprod q * Eprod (q ^ 4))
        = (Fprod q * (∏' k : ℕ, (1 - q ^ (2 * k + 1)))) * Eprod (q ^ 4) * Eprod (q ^ 2) := by
          rw [hE1]; ring
      _ = ((∏' k : ℕ, (1 - (q ^ 2) ^ (2 * k + 1))) * Eprod (q ^ 4)) * Eprod (q ^ 2) := by
          rw [hFmul]
      _ = Eprod (q ^ 2) ^ 2 := by rw [← hE2, ← sq]
  exact eq_div_of_mul_eq (mul_ne_zero (Eprod_ne_zero hq) (Eprod_ne_zero hq4)) hprod_eq

lemma csqrt_four_mul (τ : ℂ) : Complex.sqrt (4 * τ) = 2 * Complex.sqrt τ := by
  rw [Complex.sqrt_eq_real_add_ite, Complex.sqrt_eq_real_add_ite]
  have hre : (4 * τ).re = 4 * τ.re := by simp
  have him : (4 * τ).im = 4 * τ.im := by simp
  have hnorm : ‖4 * τ‖ = 4 * ‖τ‖ := by rw [norm_mul]; norm_num
  have hcond : (0 ≤ (4 * τ).im) ↔ (0 ≤ τ.im) := by rw [him]; constructor <;> intro h <;> linarith
  have hsq1 : Real.sqrt ((‖4 * τ‖ + (4 * τ).re) / 2) = 2 * Real.sqrt ((‖τ‖ + τ.re) / 2) := by
    rw [hnorm, hre, show (4 * ‖τ‖ + 4 * τ.re) / 2 = 4 * ((‖τ‖ + τ.re) / 2) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
  have hsq2 : Real.sqrt ((‖4 * τ‖ - (4 * τ).re) / 2) = 2 * Real.sqrt ((‖τ‖ - τ.re) / 2) := by
    rw [hnorm, hre, show (4 * ‖τ‖ - 4 * τ.re) / 2 = 4 * ((‖τ‖ - τ.re) / 2) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
  rw [hsq1, hsq2]
  by_cases h : 0 ≤ τ.im
  · simp [h]; ring
  · simp [h]; ring

lemma csqrt_sq (τ : ℂ) : Complex.sqrt τ ^ 2 = τ := by
  by_cases h : τ = 0
  · subst h; simp
  · rw [sqrt_eq_exp h, sq, ← Complex.exp_add, add_halves, Complex.exp_log h]

lemma Fprod_exp_neg_eq_eta_ratio {w : ℂ} (hw : 0 < w.re) :
    let z : ℂ := Complex.I * w / (2 * Real.pi)
    Fprod (Complex.exp (-w)) =
      Complex.exp (-w / 24) * (ModularForm.eta (2 * z) ^ 2 /
        (ModularForm.eta z * ModularForm.eta (4 * z))) := by
  intro z
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (by positivity : (0 : ℝ) < 2 * Real.pi)
  have hnorm : ‖Complex.exp (-w)‖ < 1 := by
    rw [Complex.norm_exp]; simp [Real.exp_lt_one_iff, hw]
  have hz_im : 0 < z.im := by
    dsimp only [z]
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im]
    have : (Complex.I * w).im = w.re := by simp
    rw [this]; positivity
  have hq1 : Function.Periodic.qParam 1 z = Complex.exp (-w) := by
    simp only [Function.Periodic.qParam, ofReal_one, div_one, z]
    congr 1
    field_simp [hpi_ne]
    ring_nf
    simp [Complex.I_sq]
  have hq2 : Function.Periodic.qParam 1 (2 * z) = Complex.exp (-w) ^ 2 := by
    rw [← hq1]; simp only [Function.Periodic.qParam, ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hq4 : Function.Periodic.qParam 1 (4 * z) = Complex.exp (-w) ^ 4 := by
    rw [← hq1]; simp only [Function.Periodic.qParam, ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have heta_eq : ∀ (c : ℕ), (c : ℂ) ≠ 0 →
      ModularForm.eta ((c : ℂ) * z) =
        Complex.exp (-((c : ℂ) * w) / 24) * Eprod (Complex.exp (-w) ^ c) := by
    intro c _
    unfold ModularForm.eta Eprod ModularForm.eta_q
    congr 1
    · simp only [Function.Periodic.qParam, z]
      congr 1
      have h24 : (24 : ℂ) ≠ 0 := by norm_num
      field_simp [hpi_ne, h24]
      ring_nf
      simp
    · refine tprod_congr fun n => ?_
      congr 1
      rw [← hq1]
      simp only [Function.Periodic.qParam, ofReal_one, div_one, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
  have heta1 : ModularForm.eta z = Complex.exp (-w / 24) * Eprod (Complex.exp (-w)) := by
    simpa using heta_eq 1 (by norm_num)
  have heta2 : ModularForm.eta (2 * z) =
      Complex.exp (-(2 * w) / 24) * Eprod (Complex.exp (-w) ^ 2) := by
    simpa using heta_eq 2 (by norm_num)
  have heta4 : ModularForm.eta (4 * z) =
      Complex.exp (-(4 * w) / 24) * Eprod (Complex.exp (-w) ^ 4) := by
    simpa using heta_eq 4 (by norm_num)
  rw [Fprod_eq_Eprod_ratio hnorm, heta1, heta2, heta4]
  have hE1 : Eprod (Complex.exp (-w)) ≠ 0 := Eprod_ne_zero hnorm
  have hE4 : Eprod (Complex.exp (-w) ^ 4) ≠ 0 :=
    Eprod_ne_zero (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hnorm (by norm_num))
  have hexp42 : Complex.exp (-(4 * w) / 24) = Complex.exp (-(2 * w) / 24) ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hne1 := Complex.exp_ne_zero (-w / 24)
  have hne4 := Complex.exp_ne_zero (-(4 * w) / 24)
  rw [hexp42] at hne4 ⊢
  field_simp [hE1, hE4, hne1, hne4]

/-- Exact Weber modular transformation:
`Fprod (exp (-w)) = exp (-w / 24 + π^2 / (24 * w)) * Fprod (exp (-π^2 / w))` for `0 < w.re`. -/
lemma Fprod_modular {w : ℂ} (hw : 0 < w.re) :
    Fprod (Complex.exp (-w)) =
      Complex.exp (-w / 24 + (Real.pi : ℂ) ^ 2 / (24 * w)) *
        Fprod (Complex.exp (-((Real.pi : ℂ) ^ 2 / w))) := by
  have hw_ne : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt Real.pi_pos
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hpi_ne
  set z : ℂ := Complex.I * w / (2 * Real.pi)
  set w' : ℂ := (Real.pi : ℂ) ^ 2 / w
  set τ : ℂ := Complex.I * w' / (2 * Real.pi)
  have hw'_re : 0 < w'.re := by
    dsimp only [w']
    rw [div_eq_mul_inv, show ((Real.pi : ℂ) ^ 2) = ((Real.pi ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul, Complex.inv_re]
    have hns : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw_ne
    have hpi2 : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    positivity
  have hτ_im : 0 < τ.im := by
    dsimp only [τ]
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im]
    have : (Complex.I * w').im = w'.re := by simp
    rw [this]; positivity
  have hτ_mem : τ ∈ UpperHalfPlane.upperHalfPlaneSet := hτ_im
  have h2τ_mem : 2 * τ ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < (2 * τ).im; simp [hτ_im]
  have h4τ_mem : 4 * τ ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < (4 * τ).im; simp [hτ_im]
  have hτ_ne : τ ≠ 0 := fun h => by rw [h] at hτ_im; simp at hτ_im
  -- Check `-1 / τ = 4 * z`, `-1 / (2 * τ) = 2 * z`, `-1 / (4 * τ) = z`!
  have hinv1 : -1 / τ = 4 * z := by
    dsimp only [τ, w', z]
    field_simp [hw_ne, hpi_ne, Complex.I_ne_zero]
    ring_nf
    simp [Complex.I_sq]
  have hinv2 : -1 / (2 * τ) = 2 * z := by
    rw [show -1 / (2 * τ) = (-1 / τ) / 2 by ring, hinv1]; ring
  have hinv4 : -1 / (4 * τ) = z := by
    rw [show -1 / (4 * τ) = (-1 / τ) / 4 by ring, hinv1]; ring
  -- Apply `ModularForm.eta_comp_eq_csqrt_I_inv` at `τ`, `2 * τ`, `4 * τ`.
  have heta_4z : ModularForm.eta (4 * z) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt τ * ModularForm.eta τ) := by
    have h := ModularForm.eta_comp_eq_csqrt_I_inv hτ_mem
    simpa [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hinv1] using h
  have heta_2z : ModularForm.eta (2 * z) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (2 * τ) * ModularForm.eta (2 * τ)) := by
    have h := ModularForm.eta_comp_eq_csqrt_I_inv h2τ_mem
    simpa [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hinv2] using h
  have heta_z : ModularForm.eta z =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (4 * τ) * ModularForm.eta (4 * τ)) := by
    have h := ModularForm.eta_comp_eq_csqrt_I_inv h4τ_mem
    simpa [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hinv4] using h
  -- Ratio of eta values is invariant under `z ↦ τ`!
  have hratio : ModularForm.eta (2 * z) ^ 2 / (ModularForm.eta z * ModularForm.eta (4 * z)) =
      ModularForm.eta (2 * τ) ^ 2 / (ModularForm.eta τ * ModularForm.eta (4 * τ)) := by
    rw [heta_2z, heta_z, heta_4z, csqrt_four_mul]
    have hsqrtI_ne : Complex.sqrt Complex.I ≠ 0 := by
      intro h; have := csqrt_sq Complex.I; rw [h, zero_pow (by norm_num)] at this
      exact Complex.I_ne_zero this.symm
    have hsqrtτ_ne : Complex.sqrt τ ≠ 0 := by
      intro h; have := csqrt_sq τ; rw [h, zero_pow (by norm_num)] at this
      exact hτ_ne this.symm
    have hsq2 : Complex.sqrt (2 * τ) ^ 2 = 2 * τ := csqrt_sq (2 * τ)
    have hsq1 : Complex.sqrt τ ^ 2 = τ := csqrt_sq τ
    have he1 := ModularForm.eta_ne_zero hτ_mem
    have he4 := ModularForm.eta_ne_zero h4τ_mem
    have hnum : ((Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (2 * τ) * ModularForm.eta (2 * τ))) ^ 2 =
        (Complex.sqrt Complex.I)⁻¹ ^ 2 * (2 * τ) * ModularForm.eta (2 * τ) ^ 2 := by
      rw [mul_pow, mul_pow, hsq2]; ring
    have hden : ((Complex.sqrt Complex.I)⁻¹ * (2 * Complex.sqrt τ * ModularForm.eta (4 * τ))) *
        ((Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt τ * ModularForm.eta τ)) =
        (Complex.sqrt Complex.I)⁻¹ ^ 2 * (2 * τ) * (ModularForm.eta τ * ModularForm.eta (4 * τ)) := by
      calc _ = (Complex.sqrt Complex.I)⁻¹ ^ 2 * (2 * Complex.sqrt τ ^ 2) *
              (ModularForm.eta τ * ModularForm.eta (4 * τ)) := by ring
        _ = _ := by rw [hsq1]
    rw [hnum, hden]
    have hc_ne : (Complex.sqrt Complex.I)⁻¹ ^ 2 * (2 * τ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hsqrtI_ne)) (mul_ne_zero (by norm_num) hτ_ne)
    exact mul_div_mul_left _ _ hc_ne
  -- Combine with `Fprod_exp_neg_eq_eta_ratio` for `w` and `w'`!
  have h1 := Fprod_exp_neg_eq_eta_ratio hw
  have h2 := Fprod_exp_neg_eq_eta_ratio hw'_re
  dsimp only at h1 h2
  rw [h1, hratio]
  have h2' : ModularForm.eta (2 * τ) ^ 2 / (ModularForm.eta τ * ModularForm.eta (4 * τ)) =
      Complex.exp (w' / 24) * Fprod (Complex.exp (-w')) := by
    rw [h2, ← mul_assoc, ← Complex.exp_add]
    have : w' / 24 + -w' / 24 = 0 := by ring
    rw [this, Complex.exp_zero, one_mul]
  rw [h2', ← mul_assoc, ← Complex.exp_add]
  congr 2
  dsimp only [w']
  ring

/-! ### Module 4: Stolz-cone bounds and Riemann-sum asymptotic for `Sfun` -/

lemma norm_cexp_I_mul_sub_one_le (b : ℝ) :
    ‖Complex.exp (Complex.I * (b : ℂ)) - 1‖ ≤ |b| := by
  have hsq : ‖Complex.exp (Complex.I * (b : ℂ)) - 1‖ ^ 2 ≤ |b| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (Complex.exp (Complex.I * (b : ℂ)) - 1).re = Real.cos b - 1 := by
      rw [Complex.sub_re, Complex.one_re, mul_comm, Complex.exp_ofReal_mul_I_re]
    have him : (Complex.exp (Complex.I * (b : ℂ)) - 1).im = Real.sin b := by
      rw [Complex.sub_im, Complex.one_im, mul_comm, Complex.exp_ofReal_mul_I_im, sub_zero]
    rw [hre, him]
    have htrig : (Real.cos b - 1) * (Real.cos b - 1) + Real.sin b * Real.sin b =
        4 * Real.sin (b / 2) ^ 2 := by
      have h1 : Real.cos b = 1 - 2 * Real.sin (b / 2) ^ 2 := by
        have := Real.cos_two_mul' (b / 2)
        have h2 : 2 * (b / 2) = b := by ring
        rw [h2] at this
        have hsc := Real.sin_sq_add_cos_sq (b / 2)
        linarith
      have hsc := Real.sin_sq_add_cos_sq b
      nlinarith
    rw [htrig, sq_abs]
    have hsin : |Real.sin (b / 2)| ≤ |b / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin (b / 2) ^ 2 ≤ (b / 2) ^ 2 := by
      have := sq_le_sq.mpr hsin
      simpa [sq_abs] using this
    nlinarith
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (b : ℂ)) - 1), abs_nonneg b]

lemma abs_exp_sub_one_le (a : ℝ) :
    |Real.exp a - 1| ≤ |a| * Real.exp (max a 0) := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha, abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ha))]
    have h1 := Real.add_one_le_exp (-a)
    have hpos : 0 < Real.exp a := Real.exp_pos a
    have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  · push Not at ha
    rw [max_eq_right ha.le, Real.exp_zero, mul_one, abs_of_neg ha,
        abs_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr ha))]
    linarith [Real.add_one_le_exp a]

lemma norm_cexp_sub_one_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) + Complex.I * (b : ℂ)) - 1‖ ≤ (|a| + |b|) * Real.exp (max a 0) := by
  have hsplit : Complex.exp ((a : ℂ) + Complex.I * (b : ℂ)) - 1 =
      Complex.exp (a : ℂ) * (Complex.exp (Complex.I * (b : ℂ)) - 1) +
        (Complex.exp (a : ℂ) - 1) := by
    rw [Complex.exp_add]; ring
  rw [hsplit]
  have h1 : ‖Complex.exp (a : ℂ) * (Complex.exp (Complex.I * (b : ℂ)) - 1)‖ ≤
      Real.exp (max a 0) * |b| := by
    rw [norm_mul, Complex.norm_exp, Complex.ofReal_re]
    exact mul_le_mul (Real.exp_le_exp.mpr (le_max_left a 0))
      (norm_cexp_I_mul_sub_one_le b) (norm_nonneg _) (Real.exp_pos _).le
  have h2 : ‖Complex.exp (a : ℂ) - 1‖ ≤ |a| * Real.exp (max a 0) := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    exact abs_exp_sub_one_le a
  calc ‖Complex.exp (a : ℂ) * (Complex.exp (Complex.I * (b : ℂ)) - 1) +
          (Complex.exp (a : ℂ) - 1)‖
      ≤ ‖Complex.exp (a : ℂ) * (Complex.exp (Complex.I * (b : ℂ)) - 1)‖ +
          ‖Complex.exp (a : ℂ) - 1‖ := norm_add_le _ _
    _ ≤ Real.exp (max a 0) * |b| + |a| * Real.exp (max a 0) := add_le_add h1 h2
    _ = (|a| + |b|) * Real.exp (max a 0) := by ring

/-- Uniform lower bound `‖1 + exp(-u * (x - I * θ))‖ ≥ 1 / 2` in the Stolz cone `|θ| ≤ x`. -/
lemma one_half_le_norm_one_add_exp_neg {x θ u : ℝ} (_hx : 0 < x) (hθ : |θ| ≤ x) (hu : 0 ≤ u) :
    (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + Complex.exp (-((u : ℂ) * ((x : ℂ) - Complex.I * (θ : ℂ))))‖ := by
  set z : ℂ := Complex.exp (-((u : ℂ) * ((x : ℂ) - Complex.I * (θ : ℂ))))
  have hz_eq : -((u : ℂ) * ((x : ℂ) - Complex.I * (θ : ℂ))) =
      ((-(u * x) : ℝ) : ℂ) + Complex.I * ((u * θ : ℝ) : ℂ) := by
    push_cast; ring
  by_cases hcase : u * |θ| ≤ Real.pi / 2
  · have habs : |u * θ| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_nonneg hu]; exact hcase
    have hcos : 0 ≤ Real.cos (u * θ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩
    have hre : (1 + z).re = 1 + Real.exp (-(u * x)) * Real.cos (u * θ) := by
      dsimp only [z]
      rw [hz_eq, Complex.add_re, Complex.one_re, Complex.exp_add, Complex.mul_re,
          ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im, mul_comm Complex.I,
          Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    have hge1 : (1 : ℝ) ≤ (1 + z).re := by
      rw [hre]
      linarith [mul_nonneg (Real.exp_pos (-(u * x))).le hcos]
    exact (by norm_num : (1 / 2 : ℝ) ≤ 1).trans (hge1.trans (Complex.re_le_norm _))
  · push Not at hcase
    have hux : 1 ≤ u * x := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h1 : u * |θ| ≤ u * x := mul_le_mul_of_nonneg_left hθ hu
      linarith
    have hznorm : ‖z‖ ≤ 1 / 2 := by
      dsimp only [z]
      rw [hz_eq, Complex.norm_exp]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h3 : Real.exp (-(u * x)) ≤ (Real.exp 1)⁻¹ := by
        rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
      have h4 : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
      linarith
    have htri : (1 : ℝ) ≤ ‖1 + z‖ + ‖z‖ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖(1 + z) - z‖ := by ring_nf
        _ ≤ ‖1 + z‖ + ‖z‖ := norm_sub_le _ _
    linarith

lemma one_sub_exp_neg_ge {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y / 2 ≤ 1 - Real.exp (-y) := by
  have h1 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hpos : (0 : ℝ) < 1 + y := by linarith
  have h2 : Real.exp (-y) ≤ 1 / (1 + y) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hpos h1
  have h3 : 1 / (1 + y) ≤ 1 - y / 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith

lemma summable_exp_neg_odd {x : ℝ} (hx : 0 < x) :
    Summable (fun j : ℕ => Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x)) := by
  have hEq : (fun j : ℕ => Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x)) =
      fun j => Real.exp (-x) * (Real.exp (-2 * x)) ^ j := by
    ext j
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hEq]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _

lemma tsum_exp_neg_odd_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1 / 2) :
    (∑' j : ℕ, Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x)) ≤ 1 / x := by
  have hEq : (fun j : ℕ => Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x)) =
      fun j => Real.exp (-x) * (Real.exp (-2 * x)) ^ j := by
    ext j
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hEq, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith))]
  have hden : x ≤ 1 - Real.exp (-2 * x) := by
    have h := one_sub_exp_neg_ge (y := 2 * x) (by linarith) (by linarith)
    rw [show -(2 * x) = -2 * x by ring] at h
    linarith
  have hnum : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [← div_eq_mul_inv]
  calc Real.exp (-x) / (1 - Real.exp (-2 * x))
      ≤ 1 / (1 - Real.exp (-2 * x)) := div_le_div_of_nonneg_right hnum (by linarith)
    _ ≤ 1 / x := div_le_div_of_nonneg_left (by norm_num) hx hden

lemma summable_odd_mul_exp_neg {x : ℝ} (hx : 0 < x) :
    Summable (fun j : ℕ => ((2 * j + 1 : ℕ) : ℝ) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x)) := by
  have hbound : ∀ j : ℕ, ((2 * j + 1 : ℕ) : ℝ) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x) ≤
      (2 / x) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * (x / 2)) := by
    intro j
    set y : ℝ := ((2 * j + 1 : ℕ) : ℝ) * x
    have hy : 0 ≤ y := by positivity
    have h1 : y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
    have h2 : y * Real.exp (-y) ≤ 2 * Real.exp (-y / 2) := by
      have hpos : 0 < Real.exp (-y) := Real.exp_pos _
      have h3 := mul_le_mul_of_nonneg_right h1 hpos.le
      rw [← Real.exp_add] at h3
      have h4 : y / 2 + -y = -y / 2 := by ring
      rw [h4] at h3
      linarith
    have hrew : ((2 * j + 1 : ℕ) : ℝ) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x) =
        (y * Real.exp (-y)) / x := by
      dsimp only [y]; field_simp [hx.ne']
    rw [hrew]
    have hrew2 : (2 / x) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * (x / 2)) =
        (2 * Real.exp (-y / 2)) / x := by
      dsimp only [y]
      have : -((2 * j + 1 : ℕ) : ℝ) * (x / 2) = -(((2 * j + 1 : ℕ) : ℝ) * x) / 2 := by ring
      rw [this]; ring
    rw [hrew2]
    exact div_le_div_of_nonneg_right h2 hx.le
  exact Summable.of_nonneg_of_le (fun _ => by positivity) hbound
    ((summable_exp_neg_odd (half_pos hx)).mul_left _)

lemma tsum_odd_mul_exp_neg_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1 / 2) :
    (∑' j : ℕ, ((2 * j + 1 : ℕ) : ℝ) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x)) ≤ 4 / x ^ 2 := by
  have hbound : ∀ j : ℕ, ((2 * j + 1 : ℕ) : ℝ) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x) ≤
      (2 / x) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * (x / 2)) := by
    intro j
    set y : ℝ := ((2 * j + 1 : ℕ) : ℝ) * x
    have h1 : y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
    have h2 : y * Real.exp (-y) ≤ 2 * Real.exp (-y / 2) := by
      have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-y)).le
      rw [← Real.exp_add, show y / 2 + -y = -y / 2 by ring] at h3
      linarith
    have hrew : ((2 * j + 1 : ℕ) : ℝ) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x) =
        (y * Real.exp (-y)) / x := by dsimp only [y]; field_simp [hx.ne']
    have hrew2 : (2 / x) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * (x / 2)) =
        (2 * Real.exp (-y / 2)) / x := by
      dsimp only [y]
      rw [show -((2 * j + 1 : ℕ) : ℝ) * (x / 2) = -(((2 * j + 1 : ℕ) : ℝ) * x) / 2 by ring]
      ring
    rw [hrew, hrew2]
    exact div_le_div_of_nonneg_right h2 hx.le
  calc (∑' j : ℕ, ((2 * j + 1 : ℕ) : ℝ) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x))
      ≤ ∑' j : ℕ, (2 / x) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * (x / 2)) :=
        Summable.tsum_le_tsum hbound (summable_odd_mul_exp_neg hx)
          ((summable_exp_neg_odd (half_pos hx)).mul_left _)
    _ = (2 / x) * ∑' j : ℕ, Real.exp (-((2 * j + 1 : ℕ) : ℝ) * (x / 2)) := tsum_mul_left
    _ ≤ (2 / x) * (1 / (x / 2)) :=
        mul_le_mul_of_nonneg_left (tsum_exp_neg_odd_le (half_pos hx) (by linarith)) (by positivity)
    _ = 4 / x ^ 2 := by field_simp [hx.ne']; ring

/-- Telescoping bound for the difference of two finite products in `ℂ`. -/
lemma norm_finset_prod_sub_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℂ) {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ M) (hb : ∀ i ∈ s, ‖b i‖ ≤ M) (hab : ∀ i ∈ s, ‖a i - b i‖ ≤ δ) :
    ‖(∏ i ∈ s, a i) - (∏ i ∈ s, b i)‖ ≤ (s.card : ℝ) * M ^ s.card * δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have ha_s : ∀ i ∈ s, ‖a i‖ ≤ M := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb_s : ∀ i ∈ s, ‖b i‖ ≤ M := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hab_s : ∀ i ∈ s, ‖a i - b i‖ ≤ δ := fun i hi => hab i (Finset.mem_insert_of_mem hi)
    have hsplit : a x * (∏ i ∈ s, a i) - b x * (∏ i ∈ s, b i) =
        (a x - b x) * (∏ i ∈ s, a i) + b x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i)) := by ring
    rw [hsplit]
    have hpa : ‖∏ i ∈ s, a i‖ ≤ M ^ s.card := by
      calc ‖∏ i ∈ s, a i‖ = ∏ i ∈ s, ‖a i‖ := norm_prod s a
        _ ≤ ∏ _i ∈ s, M := Finset.prod_le_prod (fun _ _ => norm_nonneg _) ha_s
        _ = M ^ s.card := by simp
    have hMpow : M ^ s.card ≤ M ^ (s.card + 1) := by
      rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < M) s.card]
    have h1 : ‖(a x - b x) * (∏ i ∈ s, a i)‖ ≤ M ^ (s.card + 1) * δ := by
      rw [norm_mul]
      calc ‖a x - b x‖ * ‖∏ i ∈ s, a i‖
          ≤ δ * M ^ s.card := mul_le_mul (hab x (Finset.mem_insert_self _ _)) hpa
              (norm_nonneg _) hδ
        _ ≤ δ * M ^ (s.card + 1) := mul_le_mul_of_nonneg_left hMpow hδ
        _ = M ^ (s.card + 1) * δ := mul_comm _ _
    have h2 : ‖b x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))‖ ≤
        (s.card : ℝ) * M ^ (s.card + 1) * δ := by
      rw [norm_mul]
      calc ‖b x‖ * ‖(∏ i ∈ s, a i) - (∏ i ∈ s, b i)‖
          ≤ M * ((s.card : ℝ) * M ^ s.card * δ) :=
            mul_le_mul (hb x (Finset.mem_insert_self _ _)) (ih ha_s hb_s hab_s)
              (norm_nonneg _) (by linarith)
        _ = (s.card : ℝ) * M ^ (s.card + 1) * δ := by rw [pow_succ]; ring
    calc ‖(a x - b x) * (∏ i ∈ s, a i) + b x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))‖
        ≤ ‖(a x - b x) * (∏ i ∈ s, a i)‖ + ‖b x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))‖ :=
          norm_add_le _ _
      _ ≤ M ^ (s.card + 1) * δ + (s.card : ℝ) * M ^ (s.card + 1) * δ := add_le_add h1 h2
      _ = ((s.card + 1 : ℕ) : ℝ) * M ^ (s.card + 1) * δ := by push_cast; ring

/-- Real leading integrand `φ_{l, m}(y) = exp(-(l + 1) * y) / (1 + exp(-y))^(m + 1)`. -/
noncomputable def phiTerm (l m : ℕ) (y : ℝ) : ℝ :=
  Real.exp (-((l + 1 : ℕ) : ℝ) * y) / (1 + Real.exp (-y)) ^ (m + 1)

/-- Real unshifted approximation to `Sfun t (exp(-x))`. -/
noncomputable def SfunReal (t : ℕ) (x : ℝ) : ℝ :=
  ∑ l ∈ Finset.range t,
    (((t - 1 - l) / 2).choose l : ℝ) *
      ∑' j : ℕ, if t - l ≤ 2 * j + 1 then phiTerm l ((t - 1 - l) / 2) ((2 * j + 1 : ℕ) * x) else 0

/-- Limiting constant `2 * β*_t`. -/
noncomputable def limitConst (t : ℕ) : ℝ :=
  ∑ l ∈ Finset.range t,
    (((t - 1 - l) / 2).choose l : ℝ) *
      ∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ ((t - 1 - l) / 2 + 1)

lemma phiTerm_nonneg (l m : ℕ) (y : ℝ) : 0 ≤ phiTerm l m y := by
  unfold phiTerm; positivity

lemma phiTerm_le_exp_neg (l m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    phiTerm l m y ≤ Real.exp (-y) := by
  unfold phiTerm
  have hden : (1 : ℝ) ≤ (1 + Real.exp (-y)) ^ (m + 1) :=
    one_le_pow₀ (by linarith [Real.exp_pos (-y)])
  have hnum : Real.exp (-((l + 1 : ℕ) : ℝ) * y) ≤ Real.exp (-y) := by
    apply Real.exp_le_exp.mpr
    have : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos l
    nlinarith
  exact (div_le_self (Real.exp_pos _).le hden).trans hnum

/-- Stolz-cone upper bound `‖Sfun t (exp(-(x - I*θ)))‖ ≤ C / x` on `|θ| ≤ x`, `0 < x ≤ 1/2`. -/
lemma norm_Sfun_stolz_le (t : ℕ) {x θ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1 / 2) (hθ : |θ| ≤ x) :
    ‖Sfun t (Complex.exp (-((x : ℂ) - Complex.I * (θ : ℂ))))‖ ≤
      ((t : ℝ) * (2 : ℝ) ^ (2 * t)) / x := by
  set w : ℂ := (x : ℂ) - Complex.I * (θ : ℂ)
  set q : ℂ := Complex.exp (-w)
  have hq_norm : ∀ u : ℕ, ‖q ^ u‖ = Real.exp (-(u : ℝ) * x) := by
    intro u
    rw [norm_pow, Complex.norm_exp]
    simp only [w, neg_sub, Complex.sub_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, Complex.ofReal_re, zero_sub, ← Real.exp_nat_mul]
    congr 1; ring
  have hden : ∀ u : ℕ, (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + q ^ u‖ := by
    intro u
    have hq_eq : q ^ u = Complex.exp (-((u : ℂ) * w)) := by
      dsimp only [q]
      rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [hq_eq]
    simpa [w] using one_half_le_norm_one_add_exp_neg hx hθ (Nat.cast_nonneg u)
  unfold Sfun
  calc ‖∑ l ∈ Finset.range t, _‖
      ≤ ∑ l ∈ Finset.range t, ‖∑' j : ℕ, _‖ := norm_sum_le _ _
    _ ≤ ∑ _l ∈ Finset.range t, ((2 : ℝ) ^ (2 * t) / x) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl_lt : l < t := Finset.mem_range.mp hl
        set m := (t - 1 - l) / 2
        have hterm : ∀ j : ℕ,
            ‖let L := 2 * j + 1
             if t - l ≤ L then
               (q ^ L / (1 + q ^ L)) *
                 ∑ A ∈ (Finset.Icc 1 m).powersetCard l,
                   (∏ r ∈ A, (q ^ (L - 2 * r) / (1 + q ^ (L - 2 * r)))) *
                   (∏ r ∈ (Finset.Icc 1 m) \ A, ((1 : ℂ) / (1 + q ^ (L - 2 * r))))
             else 0‖ ≤ (2 : ℝ) ^ (2 * t) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x) := by
          intro j
          dsimp only
          split_ifs with htl
          · set L := 2 * j + 1
            have h1 : ‖q ^ L / (1 + q ^ L)‖ ≤ 2 * Real.exp (-(L : ℝ) * x) := by
              rw [norm_div, hq_norm L]
              have hd := hden L
              rw [div_le_iff₀ (by linarith)]
              nlinarith [Real.exp_pos (-(L : ℝ) * x)]
            have hA_bound : ∀ A ∈ (Finset.Icc 1 m).powersetCard l,
                ‖(∏ r ∈ A, (q ^ (L - 2 * r) / (1 + q ^ (L - 2 * r)))) *
                  (∏ r ∈ (Finset.Icc 1 m) \ A, ((1 : ℂ) / (1 + q ^ (L - 2 * r))))‖ ≤
                  (2 : ℝ) ^ m := by
              intro A hA
              have hAsub : A ⊆ Finset.Icc 1 m := (Finset.mem_powersetCard.mp hA).1
              rw [norm_mul, norm_prod, norm_prod]
              have hp1 : (∏ r ∈ A, ‖q ^ (L - 2 * r) / (1 + q ^ (L - 2 * r))‖) ≤ (2 : ℝ) ^ A.card := by
                calc _ ≤ ∏ _r ∈ A, (2 : ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun r _ => by
                      rw [norm_div, hq_norm]
                      have hd := hden (L - 2 * r)
                      have hle1 : Real.exp (-((L - 2 * r : ℕ) : ℝ) * x) ≤ 1 :=
                        Real.exp_le_one_iff.mpr (by linarith [mul_nonneg (Nat.cast_nonneg (L - 2 * r)) hx.le])
                      rw [div_le_iff₀ (by linarith)]; linarith
                  _ = (2 : ℝ) ^ A.card := by simp
              have hp2 : (∏ r ∈ (Finset.Icc 1 m) \ A, ‖(1 : ℂ) / (1 + q ^ (L - 2 * r))‖) ≤
                  (2 : ℝ) ^ ((Finset.Icc 1 m) \ A).card := by
                calc _ ≤ ∏ _r ∈ (Finset.Icc 1 m) \ A, (2 : ℝ) :=
                      Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun r _ => by
                        rw [norm_div, norm_one]
                        have hd := hden (L - 2 * r)
                        rw [div_le_iff₀ (by linarith)]; linarith
                  _ = (2 : ℝ) ^ ((Finset.Icc 1 m) \ A).card := by simp
              have hcard_add : A.card + ((Finset.Icc 1 m) \ A).card = m := by
                rw [add_comm, Finset.card_sdiff_add_card_eq_card hAsub]; simp
              calc _ ≤ (2 : ℝ) ^ A.card * (2 : ℝ) ^ ((Finset.Icc 1 m) \ A).card :=
                    mul_le_mul hp1 hp2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
                _ = (2 : ℝ) ^ m := by rw [← pow_add, hcard_add]
            have hsum_le : ‖∑ A ∈ (Finset.Icc 1 m).powersetCard l,
                (∏ r ∈ A, (q ^ (L - 2 * r) / (1 + q ^ (L - 2 * r)))) *
                (∏ r ∈ (Finset.Icc 1 m) \ A, ((1 : ℂ) / (1 + q ^ (L - 2 * r))))‖ ≤
                (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
              have hcard_le : ((Finset.Icc 1 m).powersetCard l).card ≤ 2 ^ m := by
                rw [Finset.card_powersetCard, Nat.card_Icc]
                have hm1 : m + 1 - 1 = m := by omega
                rw [hm1]
                exact Nat.choose_le_two_pow m l
              calc _ ≤ ∑ A ∈ (Finset.Icc 1 m).powersetCard l, (2 : ℝ) ^ m :=
                    (norm_sum_le _ _).trans (Finset.sum_le_sum hA_bound)
                _ = (((Finset.Icc 1 m).powersetCard l).card : ℝ) * (2 : ℝ) ^ m := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ m :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
            have h2m : 2 * m + 1 ≤ 2 * t := by omega
            have hpow_le : (2 : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ m) ≤ (2 : ℝ) ^ (2 * t) := by
              have hEq : (2 : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ m) = (2 : ℝ) ^ (2 * m + 1) := by
                rw [← pow_add, ← pow_succ']; ring_nf
              rw [hEq]
              exact pow_le_pow_right₀ (by norm_num) h2m
            rw [norm_mul]
            calc ‖q ^ L / (1 + q ^ L)‖ * ‖∑ A ∈ (Finset.Icc 1 m).powersetCard l, _‖
                ≤ (2 * Real.exp (-(L : ℝ) * x)) * ((2 : ℝ) ^ m * (2 : ℝ) ^ m) :=
                  mul_le_mul h1 hsum_le (norm_nonneg _) (by positivity)
              _ = ((2 : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ m)) * Real.exp (-(L : ℝ) * x) := by ring
              _ ≤ (2 : ℝ) ^ (2 * t) * Real.exp (-(L : ℝ) * x) :=
                  mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
          · simp; positivity
        have hsum_bd := (summable_exp_neg_odd hx).mul_left ((2 : ℝ) ^ (2 * t))
        have hsum_norm : Summable (fun j : ℕ =>
            ‖let L := 2 * j + 1
             if t - l ≤ L then
               (q ^ L / (1 + q ^ L)) *
                 ∑ A ∈ (Finset.Icc 1 m).powersetCard l,
                   (∏ r ∈ A, (q ^ (L - 2 * r) / (1 + q ^ (L - 2 * r)))) *
                   (∏ r ∈ (Finset.Icc 1 m) \ A, ((1 : ℂ) / (1 + q ^ (L - 2 * r))))
             else 0‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum_bd
        calc ‖∑' j : ℕ, _‖
            ≤ ∑' j : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hsum_norm
          _ ≤ ∑' j : ℕ, (2 : ℝ) ^ (2 * t) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x) :=
              Summable.tsum_le_tsum hterm hsum_norm hsum_bd
          _ = (2 : ℝ) ^ (2 * t) * ∑' j : ℕ, Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x) :=
              tsum_mul_left
          _ ≤ (2 : ℝ) ^ (2 * t) * (1 / x) :=
              mul_le_mul_of_nonneg_left (tsum_exp_neg_odd_le hx hx1) (by positivity)
          _ = (2 : ℝ) ^ (2 * t) / x := by ring
    _ = ((t : ℝ) * (2 : ℝ) ^ (2 * t)) / x := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Comparison between complex `Sfun t (exp(-(x - I*θ)))` and real `SfunReal t x` on `|θ| ≤ x`. -/
lemma norm_Sfun_sub_SfunReal_le (t : ℕ) {x θ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1 / 2) (hθ : |θ| ≤ x) :
    ‖Sfun t (Complex.exp (-((x : ℂ) - Complex.I * (θ : ℂ)))) - (SfunReal t x : ℂ)‖ ≤
      ((t : ℝ) ^ 2 * (2 : ℝ) ^ (2 * t + 2) * Real.exp ((t : ℝ) / 2)) *
        ((t : ℝ) + 4 * |θ| / x ^ 2) := by
  set w : ℂ := (x : ℂ) - Complex.I * (θ : ℂ)
  set q : ℂ := Complex.exp (-w)
  have hden : ∀ u : ℕ, (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + q ^ u‖ := by
    intro u
    have hq_eq : q ^ u = Complex.exp (-((u : ℂ) * w)) := by
      dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [hq_eq]
    simpa [w] using one_half_le_norm_one_add_exp_neg hx hθ (Nat.cast_nonneg u)
  have hq_norm : ∀ u : ℕ, ‖q ^ u‖ = Real.exp (-(u : ℝ) * x) := by
    intro u
    rw [norm_pow, Complex.norm_exp]
    simp only [w, neg_sub, Complex.sub_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, Complex.ofReal_re, zero_sub, ← Real.exp_nat_mul]
    congr 1; ring
  unfold Sfun SfunReal
  rw [Complex.ofReal_sum, ← Finset.sum_sub_distrib]
  set C1 : ℝ := (t : ℝ) * (2 : ℝ) ^ (2 * t + 2) * Real.exp ((t : ℝ) / 2)
  calc ‖∑ l ∈ Finset.range t, _‖
      ≤ ∑ l ∈ Finset.range t, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _l ∈ Finset.range t, (C1 * ((t : ℝ) + 4 * |θ| / x ^ 2)) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl_lt : l < t := Finset.mem_range.mp hl
        set m := (t - 1 - l) / 2
        have hrew_rhs : (((m.choose l : ℝ) *
            ∑' j : ℕ, if t - l ≤ 2 * j + 1 then phiTerm l m ((2 * j + 1 : ℕ) * x) else 0 : ℝ) : ℂ) =
            ∑' j : ℕ, if t - l ≤ 2 * j + 1 then
              ((m.choose l : ℂ) * (phiTerm l m ((2 * j + 1 : ℕ) * x) : ℂ)) else 0 := by
          rw [Complex.ofReal_mul, Complex.ofReal_tsum, ← tsum_mul_left]
          refine tsum_congr fun j => ?_
          split_ifs <;> simp
        rw [hrew_rhs]
        -- Pointwise term difference bound for each `j : ℕ`.
        have hterm_diff : ∀ j : ℕ,
            ‖(let L := 2 * j + 1
              if t - l ≤ L then
                (q ^ L / (1 + q ^ L)) *
                  ∑ A ∈ (Finset.Icc 1 m).powersetCard l,
                    (∏ r ∈ A, (q ^ (L - 2 * r) / (1 + q ^ (L - 2 * r)))) *
                    (∏ r ∈ (Finset.Icc 1 m) \ A, ((1 : ℂ) / (1 + q ^ (L - 2 * r))))
              else 0) -
              (if t - l ≤ 2 * j + 1 then
                ((m.choose l : ℂ) * (phiTerm l m ((2 * j + 1 : ℕ) * x) : ℂ)) else 0)‖ ≤
              C1 * ((t : ℝ) * x * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x) +
                |θ| * (((2 * j + 1 : ℕ) : ℝ) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x))) := by
          intro j
          dsimp only
          split_ifs with htl
          · set L := 2 * j + 1
            set y : ℂ := ((Real.exp (-(L : ℝ) * x) : ℝ) : ℂ)
            have hy_pos : 0 < Real.exp (-(L : ℝ) * x) := Real.exp_pos _
            have h1y_norm : (1 : ℝ) ≤ ‖(1 : ℂ) + y‖ := by
              have hEq : (1 : ℂ) + y = ((1 + Real.exp (-(L : ℝ) * x) : ℝ) : ℂ) := by
                dsimp only [y]; rw [Complex.ofReal_add, Complex.ofReal_one]
              rw [hEq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
              linarith
            have hcard_A : ((Finset.Icc 1 m).powersetCard l).card = m.choose l := by
              rw [Finset.card_powersetCard, Nat.card_Icc]
              simp
            have hphi_eq : (m.choose l : ℂ) * (phiTerm l m ((L : ℕ) * x) : ℂ) =
                ∑ _A ∈ (Finset.Icc 1 m).powersetCard l,
                  (phiTerm l m ((L : ℕ) * x) : ℂ) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_A]
            rw [Finset.mul_sum, hphi_eq, ← Finset.sum_sub_distrib]
            have hA_diff : ∀ A ∈ (Finset.Icc 1 m).powersetCard l,
                ‖(q ^ L / (1 + q ^ L)) *
                  ((∏ r ∈ A, (q ^ (L - 2 * r) / (1 + q ^ (L - 2 * r)))) *
                   (∏ r ∈ (Finset.Icc 1 m) \ A, ((1 : ℂ) / (1 + q ^ (L - 2 * r))))) -
                  (phiTerm l m ((L : ℕ) * x) : ℂ)‖ ≤
                ((t : ℝ) * (2 : ℝ) ^ (t + 2) * Real.exp ((t : ℝ) / 2)) *
                  Real.exp (-(L : ℝ) * x) * ((t : ℝ) * x + (L : ℝ) * |θ|) := by
              intro A hA
              have hAsub : A ⊆ Finset.Icc 1 m := (Finset.mem_powersetCard.mp hA).1
              have hAcard : A.card = l := (Finset.mem_powersetCard.mp hA).2
              let a : ℕ → ℂ := fun r =>
                if r = 0 ∨ r ∈ A then q ^ (L - 2 * r) / (1 + q ^ (L - 2 * r))
                else 1 / (1 + q ^ (L - 2 * r))
              let b : ℕ → ℂ := fun r =>
                if r = 0 ∨ r ∈ A then y / (1 + y) else 1 / (1 + y)
              have hsplit0 : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
                ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
              have h0not : (0 : ℕ) ∉ Finset.Icc 1 m := by simp
              have hU : Finset.Icc 1 m = A ∪ (Finset.Icc 1 m \ A) :=
                (Finset.union_sdiff_of_subset hAsub).symm
              have hpa : (∏ r ∈ Finset.range (m + 1), a r) =
                  (q ^ L / (1 + q ^ L)) *
                    ((∏ r ∈ A, (q ^ (L - 2 * r) / (1 + q ^ (L - 2 * r)))) *
                     (∏ r ∈ (Finset.Icc 1 m) \ A, ((1 : ℂ) / (1 + q ^ (L - 2 * r))))) := by
                rw [hsplit0, Finset.prod_insert h0not]
                have ha0 : a 0 = q ^ L / (1 + q ^ L) := by simp [a]
                rw [ha0]
                congr 1
                conv_lhs => rw [hU]
                rw [Finset.prod_union Finset.disjoint_sdiff]
                congr 1
                · refine Finset.prod_congr rfl fun r hr => by simp [a, hr]
                · refine Finset.prod_congr rfl fun r hr => by
                    have hnot : r ∉ A := (Finset.mem_sdiff.mp hr).2
                    have hne0 : r ≠ 0 := by
                      have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hr).1).1; omega
                    simp [a, hnot, hne0]
              have hpb : (∏ r ∈ Finset.range (m + 1), b r) = (phiTerm l m ((L : ℕ) * x) : ℂ) := by
                rw [hsplit0, Finset.prod_insert h0not]
                have hb0 : b 0 = y / (1 + y) := by simp [b]
                rw [hb0]
                conv_lhs => rw [hU]
                rw [Finset.prod_union Finset.disjoint_sdiff]
                have hp1 : ∏ r ∈ A, b r = (y / (1 + y)) ^ l := by
                  calc ∏ r ∈ A, b r = ∏ _r ∈ A, (y / (1 + y)) :=
                        Finset.prod_congr rfl fun r hr => by simp [b, hr]
                    _ = (y / (1 + y)) ^ l := by rw [Finset.prod_const, hAcard]
                set k := ((Finset.Icc 1 m) \ A).card
                have hp2 : ∏ r ∈ (Finset.Icc 1 m) \ A, b r = (1 / (1 + y)) ^ k := by
                  calc ∏ r ∈ (Finset.Icc 1 m) \ A, b r = ∏ _r ∈ (Finset.Icc 1 m) \ A, (1 / (1 + y)) :=
                        Finset.prod_congr rfl fun r hr => by
                          have hnot : r ∉ A := (Finset.mem_sdiff.mp hr).2
                          have hne0 : r ≠ 0 := by
                            have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hr).1).1; omega
                          simp [b, hnot, hne0]
                    _ = (1 / (1 + y)) ^ k := by rw [Finset.prod_const]
                rw [hp1, hp2]
                have hcard_add : l + k = m := by
                  dsimp only [k]
                  rw [← hAcard, add_comm, Finset.card_sdiff_add_card_eq_card hAsub]; simp
                have h1y_ne : (1 : ℂ) + y ≠ 0 := fun h => by
                  have := h1y_norm; rw [h, norm_zero] at this; linarith
                rw [div_pow, div_pow, one_pow]
                have hcomb : (y / (1 + y)) * ((y ^ l / (1 + y) ^ l) * (1 / (1 + y) ^ k)) =
                    y ^ (l + 1) / (1 + y) ^ (m + 1) := by
                  rw [← hcard_add]
                  field_simp [h1y_ne]
                  ring
                rw [hcomb]
                unfold phiTerm
                rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one]
                congr 1
                · dsimp only [y]
                  rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
                  congr 2; push_cast; ring
                · dsimp only [y]
                  congr 3; ring
              rw [← hpa, ← hpb]
              have hδ_nonneg : 0 ≤ 4 * Real.exp (-(L : ℝ) * x) * Real.exp ((t : ℝ) / 2) *
                  ((t : ℝ) * x + (L : ℝ) * |θ|) := by positivity
              have hab : ∀ r ∈ Finset.range (m + 1),
                  ‖a r - b r‖ ≤ 4 * Real.exp (-(L : ℝ) * x) * Real.exp ((t : ℝ) / 2) *
                    ((t : ℝ) * x + (L : ℝ) * |θ|) := by
                intro r hr
                have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
                have h2r_lt : 2 * r < L := by omega
                have hdiff_exp : ‖q ^ (L - 2 * r) - y‖ ≤
                    Real.exp (-(L : ℝ) * x) * Real.exp ((t : ℝ) / 2) *
                      ((t : ℝ) * x + (L : ℝ) * |θ|) := by
                  have hrew : q ^ (L - 2 * r) - y =
                      y * (Complex.exp ((((2 * r : ℕ) : ℝ) * x : ℝ) +
                        Complex.I * ((((L - 2 * r : ℕ) : ℝ) * θ : ℝ) : ℂ)) - 1) := by
                    rw [mul_sub, mul_one]
                    congr 1
                    dsimp only [q, y, w]
                    rw [← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]
                    congr 1
                    have hcast : ((L - 2 * r : ℕ) : ℂ) = (L : ℂ) - (2 * r : ℂ) := by
                      have hle : 2 * r ≤ L := by omega
                      rw [Nat.cast_sub hle]; push_cast; rfl
                    have hcastR : (((L - 2 * r : ℕ) : ℝ) : ℂ) = (L : ℂ) - (2 * r : ℂ) := by
                      have hle : 2 * r ≤ L := by omega
                      rw [Nat.cast_sub hle]; push_cast; rfl
                    push_cast
                    rw [hcast]
                    ring
                  rw [hrew, norm_mul]
                  have hyn : ‖y‖ = Real.exp (-(L : ℝ) * x) := by
                    dsimp only [y]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy_pos]
                  rw [hyn]
                  have hce := norm_cexp_sub_one_le (((2 * r : ℕ) : ℝ) * x)
                    (((L - 2 * r : ℕ) : ℝ) * θ)
                  have ha_nonneg : 0 ≤ ((2 * r : ℕ) : ℝ) * x := by positivity
                  have ha_le : ((2 * r : ℕ) : ℝ) * x ≤ (t : ℝ) * x := by
                    have : (2 * r : ℕ) ≤ t := by omega
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hx.le
                  have hmax_le : max (((2 * r : ℕ) : ℝ) * x) 0 ≤ (t : ℝ) / 2 := by
                    rw [max_eq_left ha_nonneg]; nlinarith
                  have hb_le : |((L - 2 * r : ℕ) : ℝ) * θ| ≤ (L : ℝ) * |θ| := by
                    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le L (2 * r))
                      (abs_nonneg θ)
                  calc Real.exp (-(L : ℝ) * x) * ‖Complex.exp _ - 1‖
                      ≤ Real.exp (-(L : ℝ) * x) *
                          ((|((2 * r : ℕ) : ℝ) * x| + |((L - 2 * r : ℕ) : ℝ) * θ|) *
                            Real.exp (max (((2 * r : ℕ) : ℝ) * x) 0)) :=
                        mul_le_mul_of_nonneg_left hce hy_pos.le
                    _ ≤ Real.exp (-(L : ℝ) * x) *
                          (((t : ℝ) * x + (L : ℝ) * |θ|) * Real.exp ((t : ℝ) / 2)) := by
                        apply mul_le_mul_of_nonneg_left _ hy_pos.le
                        apply mul_le_mul (add_le_add (by rw [abs_of_nonneg ha_nonneg]; exact ha_le) hb_le)
                          (Real.exp_le_exp.mpr hmax_le) (Real.exp_pos _).le (by positivity)
                    _ = Real.exp (-(L : ℝ) * x) * Real.exp ((t : ℝ) / 2) *
                          ((t : ℝ) * x + (L : ℝ) * |θ|) := by ring
                have h1ne : (1 : ℂ) + q ^ (L - 2 * r) ≠ 0 := by
                  intro h; have := hden (L - 2 * r); rw [h, norm_zero] at this; linarith
                have h2ne : (1 : ℂ) + y ≠ 0 := by
                  intro h; have := h1y_norm; rw [h, norm_zero] at this; linarith
                have hfrac : ‖1 / (1 + q ^ (L - 2 * r)) - 1 / (1 + y)‖ ≤
                    2 * ‖q ^ (L - 2 * r) - y‖ := by
                  have hEq : (1 : ℂ) / (1 + q ^ (L - 2 * r)) - 1 / (1 + y) =
                      -(q ^ (L - 2 * r) - y) / ((1 + q ^ (L - 2 * r)) * (1 + y)) := by
                    field_simp [h1ne, h2ne]; ring
                  rw [hEq, norm_div, norm_neg, norm_mul]
                  have hd1 := hden (L - 2 * r)
                  have hd : (1 / 2 : ℝ) ≤ ‖1 + q ^ (L - 2 * r)‖ * ‖1 + y‖ := by
                    nlinarith [norm_nonneg (1 + q ^ (L - 2 * r))]
                  rw [div_le_iff₀ (by linarith)]
                  nlinarith [norm_nonneg (q ^ (L - 2 * r) - y)]
                have hfrac2 : ‖q ^ (L - 2 * r) / (1 + q ^ (L - 2 * r)) - y / (1 + y)‖ =
                    ‖1 / (1 + q ^ (L - 2 * r)) - 1 / (1 + y)‖ := by
                  have hEq : q ^ (L - 2 * r) / (1 + q ^ (L - 2 * r)) - y / (1 + y) =
                      -(1 / (1 + q ^ (L - 2 * r)) - 1 / (1 + y)) := by
                    field_simp [h1ne, h2ne]; ring
                  rw [hEq, norm_neg]
                dsimp only [a, b]
                split_ifs
                · rw [hfrac2]
                  linarith [hfrac, hdiff_exp]
                · linarith [hfrac, hdiff_exp]
              have ha_le : ∀ r ∈ Finset.range (m + 1), ‖a r‖ ≤ 2 := by
                intro r _
                dsimp only [a]
                have hd := hden (L - 2 * r)
                split_ifs
                · rw [norm_div, hq_norm]
                  have hle1 : Real.exp (-((L - 2 * r : ℕ) : ℝ) * x) ≤ 1 :=
                    Real.exp_le_one_iff.mpr (by linarith [mul_nonneg (Nat.cast_nonneg (L - 2 * r)) hx.le])
                  rw [div_le_iff₀ (by linarith)]; linarith
                · rw [norm_div, norm_one, div_le_iff₀ (by linarith)]; linarith
              have hb_le : ∀ r ∈ Finset.range (m + 1), ‖b r‖ ≤ 2 := by
                intro r _
                dsimp only [b]
                split_ifs
                · rw [norm_div]
                  have hyn : ‖y‖ ≤ 1 := by
                    dsimp only [y]
                    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy_pos]
                    exact Real.exp_le_one_iff.mpr (by linarith [mul_nonneg (Nat.cast_nonneg L) hx.le])
                  rw [div_le_iff₀ (by linarith)]; linarith
                · rw [norm_div, norm_one, div_le_iff₀ (by linarith)]; linarith
              have htel := norm_finset_prod_sub_le (Finset.range (m + 1)) a b
                (by norm_num : (1 : ℝ) ≤ 2) hδ_nonneg ha_le hb_le hab
              rw [Finset.card_range] at htel
              have hm1_le : m + 1 ≤ t := by omega
              have hpow : ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1) ≤ (t : ℝ) * (2 : ℝ) ^ t :=
                mul_le_mul (by exact_mod_cast hm1_le) (pow_le_pow_right₀ (by norm_num) hm1_le)
                  (by positivity) (by positivity)
              calc ‖(∏ r ∈ Finset.range (m + 1), a r) - (∏ r ∈ Finset.range (m + 1), b r)‖
                  ≤ ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1) *
                      (4 * Real.exp (-(L : ℝ) * x) * Real.exp ((t : ℝ) / 2) *
                        ((t : ℝ) * x + (L : ℝ) * |θ|)) := htel
                _ ≤ ((t : ℝ) * (2 : ℝ) ^ t) *
                      (4 * Real.exp (-(L : ℝ) * x) * Real.exp ((t : ℝ) / 2) *
                        ((t : ℝ) * x + (L : ℝ) * |θ|)) :=
                    mul_le_mul_of_nonneg_right hpow hδ_nonneg
                _ = ((t : ℝ) * (2 : ℝ) ^ (t + 2) * Real.exp ((t : ℝ) / 2)) *
                      Real.exp (-(L : ℝ) * x) * ((t : ℝ) * x + (L : ℝ) * |θ|) := by
                    rw [pow_add]; ring
            have hcard_le : ((Finset.Icc 1 m).powersetCard l).card ≤ 2 ^ t := by
              rw [Finset.card_powersetCard, Nat.card_Icc]
              have : m + 1 - 1 = m := by omega
              rw [this]
              exact (Nat.choose_le_two_pow m l).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
            calc ‖∑ A ∈ (Finset.Icc 1 m).powersetCard l, _‖
                ≤ ∑ A ∈ (Finset.Icc 1 m).powersetCard l,
                    ((t : ℝ) * (2 : ℝ) ^ (t + 2) * Real.exp ((t : ℝ) / 2)) *
                      Real.exp (-(L : ℝ) * x) * ((t : ℝ) * x + (L : ℝ) * |θ|) :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum hA_diff)
              _ = (((Finset.Icc 1 m).powersetCard l).card : ℝ) *
                    (((t : ℝ) * (2 : ℝ) ^ (t + 2) * Real.exp ((t : ℝ) / 2)) *
                      Real.exp (-(L : ℝ) * x) * ((t : ℝ) * x + (L : ℝ) * |θ|)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 : ℝ) ^ t *
                    (((t : ℝ) * (2 : ℝ) ^ (t + 2) * Real.exp ((t : ℝ) / 2)) *
                      Real.exp (-(L : ℝ) * x) * ((t : ℝ) * x + (L : ℝ) * |θ|)) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
              _ = C1 * ((t : ℝ) * x * Real.exp (-(L : ℝ) * x) +
                    |θ| * ((L : ℝ) * Real.exp (-(L : ℝ) * x))) := by
                  dsimp only [C1]
                  have : (2 : ℝ) ^ (2 * t + 2) = (2 : ℝ) ^ t * (2 : ℝ) ^ (t + 2) := by
                    rw [← pow_add]; congr 1; omega
                  rw [this]; ring
          · simp; positivity
        -- Combine the two `tsum`s and bound via `tsum_exp_neg_odd_le` and `tsum_odd_mul_exp_neg_le`.
        have hsum_bd : Summable (fun j : ℕ => C1 * ((t : ℝ) * x * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x) +
            |θ| * (((2 * j + 1 : ℕ) : ℝ) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x)))) :=
          (((summable_exp_neg_odd hx).mul_left ((t : ℝ) * x)).add
            ((summable_odd_mul_exp_neg hx).mul_left |θ|)).mul_left C1
        have hsum_R : Summable (fun j : ℕ => if t - l ≤ 2 * j + 1 then
            ((m.choose l : ℂ) * (phiTerm l m ((2 * j + 1 : ℕ) * x) : ℂ)) else 0) := by
          refine Summable.of_norm_bounded ((summable_exp_neg_odd hx).mul_left (m.choose l : ℝ)) fun j => ?_
          split_ifs
          · rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (phiTerm_nonneg _ _ _)]
            have hphi_le : phiTerm l m (((2 * j + 1 : ℕ) : ℝ) * x) ≤
                Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x) := by
              have h1 := phiTerm_le_exp_neg l m (mul_nonneg (Nat.cast_nonneg (2 * j + 1)) hx.le)
              rwa [show -(((2 * j + 1 : ℕ) : ℝ) * x) = -((2 * j + 1 : ℕ) : ℝ) * x by ring] at h1
            exact mul_le_mul_of_nonneg_left hphi_le (Nat.cast_nonneg _)
          · simp; positivity
        have hsum_L : Summable (fun j : ℕ =>
            let L := 2 * j + 1
            if t - l ≤ L then
              (q ^ L / (1 + q ^ L)) *
                ∑ A ∈ (Finset.Icc 1 m).powersetCard l,
                  (∏ r ∈ A, (q ^ (L - 2 * r) / (1 + q ^ (L - 2 * r)))) *
                  (∏ r ∈ (Finset.Icc 1 m) \ A, ((1 : ℂ) / (1 + q ^ (L - 2 * r))))
            else 0) := by
          have hsub_sum : Summable (fun j : ℕ =>
              (let L := 2 * j + 1
               if t - l ≤ L then
                 (q ^ L / (1 + q ^ L)) *
                   ∑ A ∈ (Finset.Icc 1 m).powersetCard l,
                     (∏ r ∈ A, (q ^ (L - 2 * r) / (1 + q ^ (L - 2 * r)))) *
                     (∏ r ∈ (Finset.Icc 1 m) \ A, ((1 : ℂ) / (1 + q ^ (L - 2 * r))))
               else 0) -
              (if t - l ≤ 2 * j + 1 then
                ((m.choose l : ℂ) * (phiTerm l m ((2 * j + 1 : ℕ) * x) : ℂ)) else 0)) :=
            Summable.of_norm_bounded hsum_bd hterm_diff
          simpa using hsub_sum.add hsum_R
        rw [← hsum_L.tsum_sub hsum_R]
        have hnorm_sub : Summable (fun j : ℕ => ‖_‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_diff hsum_bd
        calc ‖∑' j : ℕ, _‖
            ≤ ∑' j : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hnorm_sub
          _ ≤ ∑' j : ℕ, C1 * ((t : ℝ) * x * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x) +
                |θ| * (((2 * j + 1 : ℕ) : ℝ) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x))) :=
              Summable.tsum_le_tsum hterm_diff hnorm_sub hsum_bd
          _ = C1 * ((t : ℝ) * x * (∑' j : ℕ, Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x)) +
                |θ| * (∑' j : ℕ, ((2 * j + 1 : ℕ) : ℝ) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x))) := by
              rw [tsum_mul_left, Summable.tsum_add ((summable_exp_neg_odd hx).mul_left _)
                ((summable_odd_mul_exp_neg hx).mul_left _), tsum_mul_left, tsum_mul_left]
          _ ≤ C1 * ((t : ℝ) * x * (1 / x) + |θ| * (4 / x ^ 2)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact add_le_add
                (mul_le_mul_of_nonneg_left (tsum_exp_neg_odd_le hx hx1) (by positivity))
                (mul_le_mul_of_nonneg_left (tsum_odd_mul_exp_neg_le hx hx1) (abs_nonneg θ))
          _ = C1 * ((t : ℝ) + 4 * |θ| / x ^ 2) := by
              congr 1; field_simp [hx.ne']
    _ = ((t : ℝ) ^ 2 * (2 : ℝ) ^ (2 * t + 2) * Real.exp ((t : ℝ) / 2)) *
          ((t : ℝ) + 4 * |θ| / x ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp only [C1]; ring

/-- Improper integral of `phiTerm l m` on `(0, ∞)` equals the unit integral `∫_0^1 u^l/(1+u)^(m+1) du`. -/
lemma integral_Ioi_phiTerm (l m : ℕ) :
    (∫ y in Set.Ioi (0 : ℝ), phiTerm l m y) =
      ∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ (m + 1) := by
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi (phiTerm l m) 0 (by norm_num : (0 : ℝ) < 2)
  simp only [mul_zero, smul_eq_mul] at hscale
  have hphi2 : (fun x : ℝ => phiTerm l m (2 * x)) =
      fun x : ℝ => Real.exp (-(2 * (l + 1) : ℝ) * x) / (1 + Real.exp (-2 * x)) ^ (m + 1) := by
    ext x
    unfold phiTerm
    congr 2 <;> push_cast <;> ring
  rw [hphi2, integral_Ioi_exp_eq_unit l (m + 1)] at hscale
  linarith

/-- Mean-value Lipschitz bound for `phiTerm l m` on `[a, b]` (`0 ≤ a ≤ b`). -/
lemma abs_phiTerm_sub_le (l m : ℕ) {a y₁ y₂ : ℝ} (ha : 0 ≤ a) (h1 : a ≤ y₁) (h2 : a ≤ y₂) :
    |phiTerm l m y₁ - phiTerm l m y₂| ≤ ((l + m + 2 : ℕ) : ℝ) * Real.exp (-a) * |y₁ - y₂| := by
  have hderiv : ∀ y : ℝ, HasDerivAt (phiTerm l m)
      ((phiTerm l m y) * (-((l + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * Real.exp (-y) / (1 + Real.exp (-y)))) y := by
    intro y
    unfold phiTerm
    have hnum : HasDerivAt (fun z : ℝ => Real.exp (-((l + 1 : ℕ) : ℝ) * z))
        (-((l + 1 : ℕ) : ℝ) * Real.exp (-((l + 1 : ℕ) : ℝ) * y)) y := by
      have h1 : HasDerivAt (fun z : ℝ => -((l + 1 : ℕ) : ℝ) * z) (-((l + 1 : ℕ) : ℝ)) y := by
        simpa using (hasDerivAt_id y).const_mul (-((l + 1 : ℕ) : ℝ))
      simpa [mul_comm] using h1.exp
    have hden_base : HasDerivAt (fun z : ℝ => 1 + Real.exp (-z)) (-Real.exp (-y)) y := by
      have h1 : HasDerivAt (fun z : ℝ => -z) (-1 : ℝ) y := (hasDerivAt_id y).neg
      simpa using (h1.exp).const_add 1
    have hden : HasDerivAt (fun z : ℝ => (1 + Real.exp (-z)) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (1 + Real.exp (-y)) ^ m * (-Real.exp (-y))) y := by
      simpa using hden_base.fun_pow (m + 1)
    have hne : (1 + Real.exp (-y)) ^ (m + 1) ≠ 0 :=
      pow_ne_zero _ (by linarith [Real.exp_pos (-y)])
    have hne1 : 1 + Real.exp (-y) ≠ 0 := by linarith [Real.exp_pos (-y)]
    refine (hnum.div hden hne).congr_deriv ?_
    rw [pow_succ (1 + Real.exp (-y)) m]
    field_simp [hne1, pow_ne_zero m hne1]
    ring
  have hbound : ∀ y ∈ Set.Ici a,
      ‖(phiTerm l m y) * (-((l + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * Real.exp (-y) / (1 + Real.exp (-y)))‖ ≤
        ((l + m + 2 : ℕ) : ℝ) * Real.exp (-a) := by
    intro y hy
    have hy0 : 0 ≤ y := ha.trans hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (phiTerm_nonneg l m y)]
    have hp : phiTerm l m y ≤ Real.exp (-a) :=
      (phiTerm_le_exp_neg l m hy0).trans (Real.exp_le_exp.mpr (by linarith [Set.mem_Ici.mp hy]))
    have hfac : |-((l + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * Real.exp (-y) / (1 + Real.exp (-y))| ≤
        ((l + m + 2 : ℕ) : ℝ) := by
      have hratio : 0 ≤ Real.exp (-y) / (1 + Real.exp (-y)) ∧
          Real.exp (-y) / (1 + Real.exp (-y)) ≤ 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_one (by linarith [Real.exp_pos (-y)])]; linarith
      have hm_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hm_prod1 : 0 ≤ ((m + 1 : ℕ) : ℝ) * (Real.exp (-y) / (1 + Real.exp (-y))) :=
        mul_nonneg hm_nn hratio.1
      have hm_prod2 : ((m + 1 : ℕ) : ℝ) * (Real.exp (-y) / (1 + Real.exp (-y))) ≤ ((m + 1 : ℕ) : ℝ) := by
        nlinarith [hratio.2]
      rw [mul_div_assoc, abs_le]
      push_cast at hm_prod1 hm_prod2 ⊢
      constructor <;> linarith
    calc phiTerm l m y * |-((l + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * Real.exp (-y) / (1 + Real.exp (-y))|
        ≤ Real.exp (-a) * ((l + m + 2 : ℕ) : ℝ) :=
          mul_le_mul hp hfac (abs_nonneg _) (Real.exp_pos _).le
      _ = ((l + m + 2 : ℕ) : ℝ) * Real.exp (-a) := mul_comm _ _
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Ici a) (f := phiTerm l m)
    (f' := fun y => (phiTerm l m y) * (-((l + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * Real.exp (-y) / (1 + Real.exp (-y))))
    (C := ((l + m + 2 : ℕ) : ℝ) * Real.exp (-a))
    (fun y _ => (hderiv y).hasDerivWithinAt) hbound (convex_Ici a) h2 h1
  simpa [Real.norm_eq_abs] using hlip

/-- Riemann-sum approximation for `SfunReal t x` against `limitConst t / (2 * x)`. -/
lemma abs_SfunReal_sub_limitConst_le (t : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1 / 2) :
    |SfunReal t x - limitConst t / (2 * x)| ≤ (t : ℝ) * (2 : ℝ) ^ t * (3 * (t : ℝ) + 2) := by
  unfold SfunReal limitConst
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  calc |∑ l ∈ Finset.range t, _|
      ≤ ∑ l ∈ Finset.range t, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ Finset.range t, ((2 : ℝ) ^ t * (3 * (t : ℝ) + 2)) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl_lt : l < t := Finset.mem_range.mp hl
        set m := (t - 1 - l) / 2
        rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hch : (m.choose l : ℝ) ≤ (2 : ℝ) ^ t := by
          exact_mod_cast (Nat.choose_le_two_pow m l).trans
            (Nat.pow_le_pow_right (by norm_num) (by omega))
        suffices hsingle :
            |(∑' j : ℕ, if t - l ≤ 2 * j + 1 then phiTerm l m ((2 * j + 1 : ℕ) * x) else 0) -
              (∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ (m + 1)) / (2 * x)| ≤ 3 * (t : ℝ) + 2 by
          exact mul_le_mul hch hsingle (abs_nonneg _) (by positivity)
        -- First bound dropping the initial `< t` terms `2 * j + 1 < t - l`.
        have hsum_full : Summable (fun j : ℕ => phiTerm l m ((2 * j + 1 : ℕ) * x)) := by
          refine Summable.of_nonneg_of_le (fun _ => phiTerm_nonneg _ _ _) (fun j => ?_)
            (summable_exp_neg_odd hx)
          have h1 := phiTerm_le_exp_neg l m (mul_nonneg (Nat.cast_nonneg (2 * j + 1)) hx.le)
          rwa [show -(((2 * j + 1 : ℕ) : ℝ) * x) = -((2 * j + 1 : ℕ) : ℝ) * x by ring] at h1
        have hsum_trunc : Summable (fun j : ℕ =>
            if t - l ≤ 2 * j + 1 then phiTerm l m ((2 * j + 1 : ℕ) * x) else 0) :=
          Summable.of_nonneg_of_le (fun _ => by split_ifs <;> [exact phiTerm_nonneg _ _ _; exact le_rfl])
            (fun j => by split_ifs <;> [exact le_rfl; exact phiTerm_nonneg _ _ _]) hsum_full
        have hdrop : |(∑' j : ℕ, phiTerm l m ((2 * j + 1 : ℕ) * x)) -
            (∑' j : ℕ, if t - l ≤ 2 * j + 1 then phiTerm l m ((2 * j + 1 : ℕ) * x) else 0)| ≤ t := by
          rw [← hsum_full.tsum_sub hsum_trunc]
          have hfin : (∑' j : ℕ, (phiTerm l m ((2 * j + 1 : ℕ) * x) -
              if t - l ≤ 2 * j + 1 then phiTerm l m ((2 * j + 1 : ℕ) * x) else 0)) =
              ∑ j ∈ Finset.range t, (phiTerm l m ((2 * j + 1 : ℕ) * x) -
                if t - l ≤ 2 * j + 1 then phiTerm l m ((2 * j + 1 : ℕ) * x) else 0) := by
            rw [tsum_eq_sum (s := Finset.range t)]
            intro j hj
            rw [Finset.mem_range, not_lt] at hj
            rw [if_pos (by omega), sub_self]
          rw [hfin]
          calc |∑ j ∈ Finset.range t, _|
              ≤ ∑ j ∈ Finset.range t, |_| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.range t, (1 : ℝ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                split_ifs
                · simp
                · rw [sub_zero, abs_of_nonneg (phiTerm_nonneg _ _ _)]
                  exact (phiTerm_le_exp_neg _ _ (mul_nonneg (Nat.cast_nonneg (2 * j + 1)) hx.le)).trans
                    (Real.exp_le_one_iff.mpr (by linarith [mul_nonneg (Nat.cast_nonneg (2 * j + 1)) hx.le]))
            _ = (t : ℝ) := by simp
        -- Second, split `∫_{Ioi 0} phiTerm = ∑' j, ∫_{Ioc (2*j*x) (2*(j+1)*x)} phiTerm`.
        have hint_Ioi : IntegrableOn (phiTerm l m) (Set.Ioi (0 : ℝ)) volume := by
          have hexp_int : IntegrableOn (fun y : ℝ => Real.exp (-y)) (Set.Ioi (0 : ℝ)) volume := by
            simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
          refine hexp_int.mono' ?_ ?_
          · exact (Continuous.aestronglyMeasurable (by
              unfold phiTerm
              refine (Continuous.div (by fun_prop) (by fun_prop) ?_)
              intro y; exact pow_ne_zero _ (by linarith [Real.exp_pos (-y)])))
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
            rw [Real.norm_eq_abs, abs_of_nonneg (phiTerm_nonneg _ _ _)]
            exact phiTerm_le_exp_neg l m (le_of_lt hy)
        have hIoi_eq : Set.Ioi (0 : ℝ) = ⋃ j : ℕ, Set.Ioc ((2 * j : ℝ) * x) ((2 * (j + 1) : ℝ) * x) := by
          ext y
          simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
          constructor
          · intro hy
            set k := Nat.floor (y / (2 * x))
            by_cases heq : (k : ℝ) * (2 * x) = y
            · refine ⟨k - 1, ?_, ?_⟩
              · have hkpos : 1 ≤ k := by
                  by_contra h0; have hk0 : k = 0 := by omega
                  rw [hk0, Nat.cast_zero, zero_mul] at heq; linarith
                have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
                  rw [Nat.cast_sub hkpos, Nat.cast_one]
                have h1 : (2 * ((k - 1 : ℕ) : ℝ)) * x = (k : ℝ) * (2 * x) - 2 * x := by
                  rw [hcast]; ring
                linarith
              · have hkpos : 1 ≤ k := by
                  by_contra h0; have hk0 : k = 0 := by omega
                  rw [hk0, Nat.cast_zero, zero_mul] at heq; linarith
                have hcast : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by
                  rw [Nat.cast_sub hkpos, Nat.cast_one]; ring
                have h1 : (2 * (((k - 1 : ℕ) : ℝ) + 1)) * x = (k : ℝ) * (2 * x) := by
                  rw [hcast]; ring
                linarith
            · refine ⟨k, ?_, ?_⟩
              · have hfl : (k : ℝ) ≤ y / (2 * x) := Nat.floor_le (by positivity)
                have hle : (k : ℝ) * (2 * x) ≤ y := (le_div_iff₀ (by positivity)).mp hfl
                have hlt : (k : ℝ) * (2 * x) < y := lt_of_le_of_ne hle heq
                linarith
              · have hfl : y / (2 * x) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
                have hlt : y < ((k : ℝ) + 1) * (2 * x) := (div_lt_iff₀ (by positivity)).mp hfl
                linarith
          · rintro ⟨j, hj1, _⟩
            have : (0 : ℝ) ≤ (2 * (j : ℝ)) * x := by positivity
            linarith
        have hdisj : Pairwise (Function.onFun Disjoint fun j : ℕ =>
            Set.Ioc ((2 * j : ℝ) * x) ((2 * (j + 1) : ℝ) * x)) := by
          intro i j hij
          rw [Function.onFun, Set.disjoint_left]
          intro y hi hj
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hle : (i + 1 : ℕ) ≤ j := hlt
            have hleR : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hle
            have : (2 * ((i : ℝ) + 1)) * x ≤ (2 * (j : ℝ)) * x := by nlinarith
            linarith [hi.2, hj.1]
          · have hle : (j + 1 : ℕ) ≤ i := hgt
            have hleR : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast hle
            have : (2 * ((j : ℝ) + 1)) * x ≤ (2 * (i : ℝ)) * x := by nlinarith
            linarith [hj.2, hi.1]
        have hint_split : (∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ (m + 1)) =
            ∑' j : ℕ, ∫ y in ((2 * j : ℝ) * x)..((2 * (j + 1) : ℝ) * x), phiTerm l m y := by
          rw [← integral_Ioi_phiTerm, hIoi_eq,
              MeasureTheory.integral_iUnion (fun _ => measurableSet_Ioc) hdisj
                (hIoi_eq ▸ hint_Ioi)]
          refine tsum_congr fun j => ?_
          rw [intervalIntegral.integral_of_le (by nlinarith : (2 * (j : ℝ)) * x ≤ (2 * ((j : ℝ) + 1)) * x)]
        -- Compare each interval integral with `2 * x * phiTerm l m ((2*j+1)*x)`.
        have hcell : ∀ j : ℕ,
            |2 * x * phiTerm l m ((2 * j + 1 : ℕ) * x) -
              ∫ y in ((2 * j : ℝ) * x)..((2 * (j + 1) : ℝ) * x), phiTerm l m y| ≤
            2 * x ^ 2 * ((l + m + 2 : ℕ) : ℝ) * Real.exp (-((2 * j : ℝ) * x)) := by
          intro j
          set a := (2 * (j : ℝ)) * x
          set b := (2 * ((j : ℝ) + 1)) * x
          have hab : a ≤ b := by dsimp only [a, b]; nlinarith
          have hba : b - a = 2 * x := by dsimp only [a, b]; ring
          have hconst : 2 * x * phiTerm l m ((2 * j + 1 : ℕ) * x) =
              ∫ _y in a..b, phiTerm l m ((2 * j + 1 : ℕ) * x) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hba]
          have hint_phi : IntervalIntegrable (phiTerm l m) volume a b := by
            apply Continuous.intervalIntegrable
            unfold phiTerm
            refine Continuous.div (by fun_prop) (by fun_prop) fun y =>
              pow_ne_zero _ (by linarith [Real.exp_pos (-y)])
          rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hint_phi]
          calc |∫ y in a..b, (phiTerm l m ((2 * j + 1 : ℕ) * x) - phiTerm l m y)|
              ≤ ∫ y in a..b, |phiTerm l m ((2 * j + 1 : ℕ) * x) - phiTerm l m y| := by
                have hni := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
                  (f := fun y => phiTerm l m ((2 * j + 1 : ℕ) * x) - phiTerm l m y) hab
                simpa only [Real.norm_eq_abs] using hni
            _ ≤ ∫ _y in a..b, ((l + m + 2 : ℕ) : ℝ) * Real.exp (-a) * x := by
                refine intervalIntegral.integral_mono_on hab
                  (intervalIntegrable_const.sub hint_phi).abs intervalIntegrable_const fun y hy => ?_
                have ha0 : 0 ≤ a := by dsimp only [a]; positivity
                have hmid : a ≤ ((2 * j + 1 : ℕ) : ℝ) * x := by
                  dsimp only [a]; push_cast; nlinarith
                have hdist : |((2 * j + 1 : ℕ) : ℝ) * x - y| ≤ x := by
                  rw [abs_le]
                  dsimp only [a, b] at hy
                  push_cast
                  constructor <;> nlinarith [hy.1, hy.2]
                calc |phiTerm l m ((2 * j + 1 : ℕ) * x) - phiTerm l m y|
                    ≤ ((l + m + 2 : ℕ) : ℝ) * Real.exp (-a) *
                        |((2 * j + 1 : ℕ) : ℝ) * x - y| :=
                      abs_phiTerm_sub_le l m ha0 hmid hy.1
                  _ ≤ ((l + m + 2 : ℕ) : ℝ) * Real.exp (-a) * x :=
                      mul_le_mul_of_nonneg_left hdist (by positivity)
            _ = 2 * x ^ 2 * ((l + m + 2 : ℕ) : ℝ) * Real.exp (-a) := by
                rw [intervalIntegral.integral_const, smul_eq_mul, hba]; ring
        have hsum_even : Summable (fun j : ℕ => Real.exp (-((2 * j : ℝ) * x))) := by
          have hEq : (fun j : ℕ => Real.exp (-((2 * j : ℝ) * x))) =
              fun j => (Real.exp (-2 * x)) ^ j := by
            ext j; rw [← Real.exp_nat_mul]; congr 1; ring
          rw [hEq]
          exact summable_geometric_of_lt_one (Real.exp_pos _).le
            (Real.exp_lt_one_iff.mpr (by linarith))
        have htsum_even_le : (∑' j : ℕ, Real.exp (-((2 * j : ℝ) * x))) ≤ 1 / x := by
          have hEq : (fun j : ℕ => Real.exp (-((2 * j : ℝ) * x))) =
              fun j => (Real.exp (-2 * x)) ^ j := by
            ext j; rw [← Real.exp_nat_mul]; congr 1; ring
          rw [hEq, tsum_geometric_of_lt_one (Real.exp_pos _).le
            (Real.exp_lt_one_iff.mpr (by linarith))]
          have hden : x ≤ 1 - Real.exp (-2 * x) := by
            have h := one_sub_exp_neg_ge (y := 2 * x) (by linarith) (by linarith)
            rw [show -(2 * x) = -2 * x by ring] at h
            linarith
          rw [← one_div]
          exact one_div_le_one_div_of_le hx hden
        have hsum_int : Summable (fun j : ℕ =>
            ∫ y in ((2 * j : ℝ) * x)..((2 * (j + 1) : ℝ) * x), phiTerm l m y) := by
          have h1 := MeasureTheory.hasSum_integral_iUnion (f := phiTerm l m)
            (fun _ => measurableSet_Ioc) hdisj (hIoi_eq ▸ hint_Ioi)
          refine h1.summable.congr fun j => ?_
          rw [intervalIntegral.integral_of_le (by nlinarith)]
        have hRiemann : |2 * x * (∑' j : ℕ, phiTerm l m ((2 * j + 1 : ℕ) * x)) -
            (∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ (m + 1))| ≤
            2 * x * ((l + m + 2 : ℕ) : ℝ) := by
          rw [hint_split, ← tsum_mul_left, ← (hsum_full.mul_left (2 * x)).tsum_sub hsum_int]
          have hsum_abs : Summable (fun j : ℕ =>
              |2 * x * phiTerm l m ((2 * j + 1 : ℕ) * x) -
                ∫ y in ((2 * j : ℝ) * x)..((2 * (j + 1) : ℝ) * x), phiTerm l m y|) :=
            Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hcell
              (hsum_even.mul_left _)
          calc |∑' j : ℕ, _|
              ≤ ∑' j : ℕ, |_| := by
                have hnt := norm_tsum_le_tsum_norm
                  (f := fun j : ℕ => 2 * x * phiTerm l m ((2 * j + 1 : ℕ) * x) -
                    ∫ y in ((2 * j : ℝ) * x)..((2 * (j + 1) : ℝ) * x), phiTerm l m y)
                  (by simpa only [Real.norm_eq_abs] using hsum_abs)
                simpa only [Real.norm_eq_abs] using hnt
            _ ≤ ∑' j : ℕ, 2 * x ^ 2 * ((l + m + 2 : ℕ) : ℝ) * Real.exp (-((2 * j : ℝ) * x)) :=
                Summable.tsum_le_tsum hcell hsum_abs (hsum_even.mul_left _)
            _ = 2 * x ^ 2 * ((l + m + 2 : ℕ) : ℝ) * ∑' j : ℕ, Real.exp (-((2 * j : ℝ) * x)) :=
                tsum_mul_left
            _ ≤ 2 * x ^ 2 * ((l + m + 2 : ℕ) : ℝ) * (1 / x) :=
                mul_le_mul_of_nonneg_left htsum_even_le (by positivity)
            _ = 2 * x * ((l + m + 2 : ℕ) : ℝ) := by field_simp [hx.ne']
        have hRiemann_div : |(∑' j : ℕ, phiTerm l m ((2 * j + 1 : ℕ) * x)) -
            (∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ (m + 1)) / (2 * x)| ≤
            ((l + m + 2 : ℕ) : ℝ) := by
          have h2x : (0 : ℝ) < 2 * x := by positivity
          have heq : (∑' j : ℕ, phiTerm l m ((2 * j + 1 : ℕ) * x)) -
              (∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ (m + 1)) / (2 * x) =
              (2 * x * (∑' j : ℕ, phiTerm l m ((2 * j + 1 : ℕ) * x)) -
                (∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ (m + 1))) / (2 * x) := by
            rw [sub_div, mul_div_cancel_left₀ _ h2x.ne']
          rw [heq, abs_div, abs_of_pos h2x, div_le_iff₀ h2x]
          linarith
        have hlm : ((l + m + 2 : ℕ) : ℝ) ≤ 2 * (t : ℝ) + 2 := by
          have : l + m + 2 ≤ 2 * t + 2 := by omega
          exact_mod_cast this
        calc |(∑' j : ℕ, if t - l ≤ 2 * j + 1 then phiTerm l m ((2 * j + 1 : ℕ) * x) else 0) -
              (∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ (m + 1)) / (2 * x)|
            ≤ |(∑' j : ℕ, if t - l ≤ 2 * j + 1 then phiTerm l m ((2 * j + 1 : ℕ) * x) else 0) -
                (∑' j : ℕ, phiTerm l m ((2 * j + 1 : ℕ) * x))| +
              |(∑' j : ℕ, phiTerm l m ((2 * j + 1 : ℕ) * x)) -
                (∫ u in (0 : ℝ)..1, u ^ l / (1 + u) ^ (m + 1)) / (2 * x)| := abs_sub_le _ _ _
          _ ≤ (t : ℝ) + ((l + m + 2 : ℕ) : ℝ) := by
              rw [abs_sub_comm]; exact add_le_add hdrop hRiemann_div
          _ ≤ 3 * (t : ℝ) + 2 := by linarith
    _ = (t : ℝ) * (2 : ℝ) ^ t * (3 * (t : ℝ) + 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-! ### Module 5: Pole-free geometric-series exponential decay on the minor arc `x ≤ |θ| ≤ π` -/

/-- Pointwise factor decay: `‖1 + r * exp(I * φ)‖ ≤ (1 + r) * exp(-(1/4) * r * (1 - cos φ))`. -/
lemma norm_one_add_mul_cexp_I_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : ℝ) :
    ‖(1 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ ≤
      (1 + r) * Real.exp (-(1 / 4 : ℝ) * r * (1 - Real.cos φ)) := by
  have hsq : ‖(1 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 ≤
      ((1 + r) * Real.exp (-(1 / 4 : ℝ) * r * (1 - Real.cos φ))) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, ← Real.exp_nat_mul]
    have hre : ((1 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).re = 1 + r * Real.cos φ := by
      rw [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, mul_comm Complex.I,
          Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).im = r * Real.sin φ := by
      rw [Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, mul_comm Complex.I,
          Complex.exp_ofReal_mul_I_im, zero_add]
    rw [hre, him]
    have hlhs : (1 + r * Real.cos φ) * (1 + r * Real.cos φ) + (r * Real.sin φ) * (r * Real.sin φ) =
        (1 + r) ^ 2 - 2 * r * (1 - Real.cos φ) := by
      have hsc := Real.sin_sq_add_cos_sq φ
      nlinarith
    rw [hlhs]
    have h2 : (2 : ℕ) * (-(1 / 4 : ℝ) * r * (1 - Real.cos φ)) =
        -(1 / 2 : ℝ) * r * (1 - Real.cos φ) := by push_cast; ring
    rw [h2]
    have hexp := Real.add_one_le_exp (-(1 / 2 : ℝ) * r * (1 - Real.cos φ))
    have h1cos : 0 ≤ 1 - Real.cos φ := sub_nonneg.mpr (Real.cos_le_one φ)
    have h1r2 : (1 + r) ^ 2 ≤ 4 := by nlinarith
    have hstep1 : (1 + r) ^ 2 - 2 * r * (1 - Real.cos φ) ≤
        (1 + r) ^ 2 * (1 - (1 / 2 : ℝ) * r * (1 - Real.cos φ)) := by
      have : (1 + r) ^ 2 * (1 / 2 : ℝ) ≤ 2 := by linarith
      nlinarith [mul_nonneg hr0 h1cos]
    have hstep2 : (1 + r) ^ 2 * (1 - (1 / 2 : ℝ) * r * (1 - Real.cos φ)) ≤
        (1 + r) ^ 2 * Real.exp (-(1 / 2 : ℝ) * r * (1 - Real.cos φ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    linarith
  nlinarith [norm_nonneg ((1 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + r) (Real.exp_pos (-(1 / 4 : ℝ) * r * (1 - Real.cos φ))).le]

lemma multipliable_FprodR {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Multipliable (fun k : ℕ => 1 + r ^ (2 * k + 1)) := by
  refine multipliable_one_add_of_summable ?_
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hgeom : Summable (fun k : ℕ => r * (r ^ 2) ^ k) :=
    (summable_geometric_of_lt_one (sq_nonneg r) hr2).mul_left r
  refine hgeom.congr fun k => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _), pow_add, pow_one, pow_mul, mul_comm]

lemma FprodR_eq_Fprod_re {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (FprodR r : ℂ) = Fprod (r : ℂ) := by
  have h1 : Tendsto (fun N : ℕ => ((∏ k ∈ Finset.range N, (1 + r ^ (2 * k + 1)) : ℝ) : ℂ))
      atTop (nhds (FprodR r : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (multipliable_FprodR hr0 hr1).hasProd.tendsto_prod_nat
  have h2 : Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N, ((1 : ℂ) + (r : ℂ) ^ (2 * k + 1)))
      atTop (nhds (Fprod (r : ℂ))) :=
    (multipliable_Fprod (by simpa [Complex.norm_real, abs_of_nonneg hr0] using hr1)).hasProd.tendsto_prod_nat
  have hEq : (fun N : ℕ => ((∏ k ∈ Finset.range N, (1 + r ^ (2 * k + 1)) : ℝ) : ℂ)) =
      fun N : ℕ => ∏ k ∈ Finset.range N, ((1 : ℂ) + (r : ℂ) ^ (2 * k + 1)) := by
    ext N; push_cast; rfl
  rw [hEq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Pole-free minor-arc product bound for `FExcl Forb (r * exp(I * θ))`. -/
lemma norm_FExcl_le_minor (Forb : Finset ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    ‖FExcl Forb ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
      Real.exp ((Forb.card : ℝ) / 2) * FprodR r *
        Real.exp (-(1 / 4 : ℝ) * ∑' k : ℕ, r ^ (2 * k + 1) * (1 - Real.cos ((2 * k + 1 : ℕ) * θ))) := by
  set q : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hq_norm : ‖q‖ = r := by
    dsimp only [q]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hq_lt : ‖q‖ < 1 := hq_norm.symm ▸ hr1
  have hsum_r : Summable (fun k : ℕ => r ^ (2 * k + 1)) := by
    simpa [hq_norm, norm_pow] using summable_odd_pow_norm hq_lt
  have hsum_cos : Summable (fun k : ℕ => r ^ (2 * k + 1) * (1 - Real.cos ((2 * k + 1 : ℕ) * θ))) := by
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (pow_nonneg hr0 _) (sub_nonneg.mpr (Real.cos_le_one _)))
      (fun k => ?_) (hsum_r.mul_left 2)
    have : 1 - Real.cos ((2 * k + 1 : ℕ) * θ) ≤ 2 := by linarith [Real.neg_one_le_cos ((2 * k + 1 : ℕ) * θ)]
    nlinarith [pow_nonneg hr0 (2 * k + 1)]
  have ht1 : Tendsto (fun N : ℕ => ‖∏ k ∈ Finset.range N,
      if 2 * k + 1 ∈ Forb then (1 : ℂ) else 1 + q ^ (2 * k + 1)‖) atTop (nhds ‖FExcl Forb q‖) :=
    continuous_norm.continuousAt.tendsto.comp (multipliable_FExcl Forb hq_lt).hasProd.tendsto_prod_nat
  have ht2 : Tendsto (fun N : ℕ =>
      Real.exp ((Forb.card : ℝ) / 2) * (∏ k ∈ Finset.range N, (1 + r ^ (2 * k + 1))) *
        Real.exp (-(1 / 4 : ℝ) * ∑ k ∈ Finset.range N,
          r ^ (2 * k + 1) * (1 - Real.cos ((2 * k + 1 : ℕ) * θ)))) atTop
      (nhds (Real.exp ((Forb.card : ℝ) / 2) * FprodR r *
        Real.exp (-(1 / 4 : ℝ) * ∑' k : ℕ,
          r ^ (2 * k + 1) * (1 - Real.cos ((2 * k + 1 : ℕ) * θ))))) := by
    refine ((tendsto_const_nhds.mul (multipliable_FprodR hr0 hr1).hasProd.tendsto_prod_nat).mul ?_)
    exact Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul hsum_cos.hasSum.tendsto_sum_nat)
  refine le_of_tendsto_of_tendsto ht1 ht2 (Filter.Eventually.of_forall fun N => ?_)
  dsimp only
  rw [norm_prod]
  have hfactor : ∀ k ∈ Finset.range N,
      ‖if 2 * k + 1 ∈ Forb then (1 : ℂ) else 1 + q ^ (2 * k + 1)‖ ≤
      (if 2 * k + 1 ∈ Forb then Real.exp (1 / 2 : ℝ) else 1) *
        (1 + r ^ (2 * k + 1)) *
        Real.exp (-(1 / 4 : ℝ) * (r ^ (2 * k + 1) * (1 - Real.cos ((2 * k + 1 : ℕ) * θ)))) := by
    intro k _
    split_ifs with hk
    · rw [norm_one]
      have h1r : (1 : ℝ) ≤ 1 + r ^ (2 * k + 1) := by linarith [pow_nonneg hr0 (2 * k + 1)]
      have hexp_ge : (1 : ℝ) ≤ Real.exp (1 / 2 : ℝ) *
          Real.exp (-(1 / 4 : ℝ) * (r ^ (2 * k + 1) * (1 - Real.cos ((2 * k + 1 : ℕ) * θ)))) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        have hr_le : r ^ (2 * k + 1) ≤ 1 := pow_le_one₀ hr0 hr1.le
        have hcos : 1 - Real.cos ((2 * k + 1 : ℕ) * θ) ≤ 2 := by
          linarith [Real.neg_one_le_cos ((2 * k + 1 : ℕ) * θ)]
        have hnn : 0 ≤ 1 - Real.cos ((2 * k + 1 : ℕ) * θ) := sub_nonneg.mpr (Real.cos_le_one _)
        nlinarith [pow_nonneg hr0 (2 * k + 1)]
      nlinarith [Real.exp_pos (-(1 / 4 : ℝ) * (r ^ (2 * k + 1) * (1 - Real.cos ((2 * k + 1 : ℕ) * θ))))]
    · rw [one_mul]
      have hqp : q ^ (2 * k + 1) =
          ((r ^ (2 * k + 1) : ℝ) : ℂ) * Complex.exp (Complex.I * (((2 * k + 1 : ℕ) * θ : ℝ) : ℂ)) := by
        dsimp only [q]
        rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
        congr 2; push_cast; ring
      rw [hqp]
      have hbound := norm_one_add_mul_cexp_I_le (pow_nonneg hr0 (2 * k + 1))
        (pow_lt_one₀ hr0 hr1 (by omega)) ((2 * k + 1 : ℕ) * θ)
      simpa [mul_assoc] using hbound
  calc ∏ k ∈ Finset.range N, ‖if 2 * k + 1 ∈ Forb then (1 : ℂ) else 1 + q ^ (2 * k + 1)‖
      ≤ ∏ k ∈ Finset.range N,
          ((if 2 * k + 1 ∈ Forb then Real.exp (1 / 2 : ℝ) else 1) *
           (1 + r ^ (2 * k + 1)) *
           Real.exp (-(1 / 4 : ℝ) * (r ^ (2 * k + 1) * (1 - Real.cos ((2 * k + 1 : ℕ) * θ))))) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) hfactor
    _ = (∏ k ∈ Finset.range N, if 2 * k + 1 ∈ Forb then Real.exp (1 / 2 : ℝ) else 1) *
          (∏ k ∈ Finset.range N, (1 + r ^ (2 * k + 1))) *
          (∏ k ∈ Finset.range N, Real.exp (-(1 / 4 : ℝ) *
            (r ^ (2 * k + 1) * (1 - Real.cos ((2 * k + 1 : ℕ) * θ))))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ ≤ Real.exp ((Forb.card : ℝ) / 2) * (∏ k ∈ Finset.range N, (1 + r ^ (2 * k + 1))) *
          Real.exp (-(1 / 4 : ℝ) * ∑ k ∈ Finset.range N,
            r ^ (2 * k + 1) * (1 - Real.cos ((2 * k + 1 : ℕ) * θ))) := by
        rw [← Real.exp_sum, ← Finset.mul_sum]
        have hforb_prod : (∏ k ∈ Finset.range N, if 2 * k + 1 ∈ Forb then Real.exp (1 / 2 : ℝ) else 1) ≤
            Real.exp ((Forb.card : ℝ) / 2) := by
          rw [← Finset.prod_filter]
          rw [Finset.prod_const, ← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          have hcard : ((Finset.range N).filter (fun k => 2 * k + 1 ∈ Forb)).card ≤ Forb.card := by
            have hsub : ((Finset.range N).filter (fun k => 2 * k + 1 ∈ Forb)).image (fun k => 2 * k + 1) ⊆ Forb := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
              exact (Finset.mem_filter.mp hk).2
            calc ((Finset.range N).filter (fun k => 2 * k + 1 ∈ Forb)).card
                = (((Finset.range N).filter (fun k => 2 * k + 1 ∈ Forb)).image (fun k => 2 * k + 1)).card :=
                  (Finset.card_image_of_injective _ (fun a b hab => by omega)).symm
              _ ≤ Forb.card := Finset.card_le_card hsub
          have hcardR : (((Finset.range N).filter (fun k => 2 * k + 1 ∈ Forb)).card : ℝ) ≤ (Forb.card : ℝ) := by
            exact_mod_cast hcard
          linarith
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hforb_prod
            (Finset.prod_nonneg fun _ _ => by positivity))
          (Real.exp_pos _).le

/-- Exact closed form of the minor-arc geometric cosine sum. -/
lemma tsum_odd_one_sub_cos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (∑' k : ℕ, r ^ (2 * k + 1) * (1 - Real.cos ((2 * k + 1 : ℕ) * θ))) =
      r * ((1 - r ^ 2) ^ 2 * (1 - Real.cos θ) + 4 * r ^ 2 * Real.sin θ ^ 2) /
        ((1 - r ^ 2) * ((1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin θ ^ 2)) := by
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hz_norm : ‖z‖ = r := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz2_lt : ‖z ^ 2‖ < 1 := by rw [norm_pow, hz_norm]; nlinarith
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have hsum_z : Summable (fun k : ℕ => z ^ (2 * k + 1)) := by
    have hEq : (fun k : ℕ => z ^ (2 * k + 1)) = fun k => z * (z ^ 2) ^ k := by
      ext k; rw [pow_add, pow_one, pow_mul, mul_comm]
    rw [hEq]
    exact (summable_geometric_of_norm_lt_one hz2_lt).mul_left z
  have htsum_z : (∑' k : ℕ, z ^ (2 * k + 1)) = z / (1 - z ^ 2) := by
    have hEq : (fun k : ℕ => z ^ (2 * k + 1)) = fun k => z * (z ^ 2) ^ k := by
      ext k; rw [pow_add, pow_one, pow_mul, mul_comm]
    rw [hEq, tsum_mul_left, tsum_geometric_of_norm_lt_one hz2_lt, div_eq_mul_inv]
  have hre_z : (∑' k : ℕ, z ^ (2 * k + 1)).re =
      ∑' k : ℕ, r ^ (2 * k + 1) * Real.cos ((2 * k + 1 : ℕ) * θ) := by
    rw [Complex.re_tsum hsum_z]
    refine tsum_congr fun k => ?_
    dsimp only [z]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul,
        show ((2 * k + 1 : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) =
          (((2 * k + 1 : ℕ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hsum_r : Summable (fun k : ℕ => r ^ (2 * k + 1)) := by
    have hEq : (fun k : ℕ => r ^ (2 * k + 1)) = fun k => r * (r ^ 2) ^ k := by
      ext k; rw [pow_add, pow_one, pow_mul, mul_comm]
    rw [hEq]; exact (summable_geometric_of_lt_one (sq_nonneg r) hr2_lt).mul_left r
  have htsum_r : (∑' k : ℕ, r ^ (2 * k + 1)) = r / (1 - r ^ 2) := by
    have hEq : (fun k : ℕ => r ^ (2 * k + 1)) = fun k => r * (r ^ 2) ^ k := by
      ext k; rw [pow_add, pow_one, pow_mul, mul_comm]
    rw [hEq, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg r) hr2_lt, div_eq_mul_inv]
  have hsum_rcos : Summable (fun k : ℕ => r ^ (2 * k + 1) * Real.cos ((2 * k + 1 : ℕ) * θ)) := by
    refine Summable.of_norm_bounded hsum_r fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]
    exact mul_le_of_le_one_right (pow_nonneg hr0 _) (Real.abs_cos_le_one _)
  have hsplit : (∑' k : ℕ, r ^ (2 * k + 1) * (1 - Real.cos ((2 * k + 1 : ℕ) * θ))) =
      (∑' k : ℕ, r ^ (2 * k + 1)) - ∑' k : ℕ, r ^ (2 * k + 1) * Real.cos ((2 * k + 1 : ℕ) * θ) := by
    rw [← hsum_r.tsum_sub hsum_rcos]
    refine tsum_congr fun k => by ring
  rw [hsplit, htsum_r, ← hre_z, htsum_z]
  -- Compute `(z / (1 - z ^ 2)).re` explicitly!
  have hden_ns : Complex.normSq (1 - z ^ 2) = (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin θ ^ 2 := by
    have hz2 : z ^ 2 = ((r ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [z]
      rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hz2, Complex.normSq_apply]
    have hre1 : (1 - ((r ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)).re =
        1 - r ^ 2 * Real.cos (2 * θ) := by
      rw [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have him1 : (1 - ((r ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)).im =
        -(r ^ 2 * Real.sin (2 * θ)) := by
      rw [Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, zero_sub]
    rw [hre1, him1]
    have hsc := Real.sin_sq_add_cos_sq (2 * θ)
    have hcos2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      have := Real.cos_two_mul' θ
      have hsc1 := Real.sin_sq_add_cos_sq θ
      linarith
    nlinarith
  have hnum_re : (z * starRingEnd ℂ (1 - z ^ 2)).re = r * (1 - r ^ 2) * Real.cos θ := by
    have hconj : z * starRingEnd ℂ (1 - z ^ 2) =
        z - ((r ^ 2 : ℝ) : ℂ) * starRingEnd ℂ z := by
      have hmul : z * starRingEnd ℂ z = ((r ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]
      calc z * starRingEnd ℂ (1 - z ^ 2)
          = z * (1 - (starRingEnd ℂ z) ^ 2) := by simp
        _ = z - (z * starRingEnd ℂ z) * starRingEnd ℂ z := by ring
        _ = z - ((r ^ 2 : ℝ) : ℂ) * starRingEnd ℂ z := by rw [hmul]
    rw [hconj, Complex.sub_re]
    have hzre : z.re = r * Real.cos θ := by
      dsimp only [z]; rw [Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    have hcz : (((r ^ 2 : ℝ) : ℂ) * starRingEnd ℂ z).re = r ^ 2 * (r * Real.cos θ) := by
      rw [Complex.re_ofReal_mul, Complex.conj_re, hzre]
    rw [hzre, hcz]; ring
  have hdiv_re : (z / (1 - z ^ 2)).re =
      r * (1 - r ^ 2) * Real.cos θ / ((1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin θ ^ 2) := by
    have hdiv_gen : ∀ u v : ℂ, (u / v).re = (u * starRingEnd ℂ v).re / Complex.normSq v :=
      fun u v => by rw [Complex.div_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [hdiv_gen, hnum_re, hden_ns]
  rw [hdiv_re]
  have hne1 : 1 - r ^ 2 ≠ 0 := by linarith
  have hne2 : (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin θ ^ 2 ≠ 0 := by positivity
  field_simp [hne1, hne2]
  ring

/-- Uniform minor-arc decay lower bound: for `0 < x ≤ 1/2` and `x ≤ |θ| ≤ π`,
`∑' k, exp(-(2k+1)*x) * (1 - cos((2k+1)*θ)) ≥ 1 / (48 * x)`. -/
lemma minor_arc_sum_ge {x θ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1 / 2)
    (hθ1 : x ≤ |θ|) (hθ2 : |θ| ≤ Real.pi) :
    1 / (48 * x) ≤
      ∑' k : ℕ, Real.exp (-x) ^ (2 * k + 1) * (1 - Real.cos ((2 * k + 1 : ℕ) * θ)) := by
  set r := Real.exp (-x)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [tsum_odd_one_sub_cos hr0 hr1 θ]
  set a := 1 - r ^ 2
  set b := 4 * r ^ 2 * Real.sin θ ^ 2
  have hr_ge : (1 / 2 : ℝ) ≤ r := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h2 : (Real.exp (1 / 2 : ℝ))⁻¹ ≤ r := by
      rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := inv_anti₀ (Real.exp_pos _) h1
    linarith
  have ha_pos : 0 < a := by dsimp only [a]; nlinarith
  have ha_le : a ≤ 2 * x := by
    dsimp only [a, r]
    rw [← Real.exp_nat_mul]
    have : (2 : ℕ) * (-x) = -2 * x := by push_cast; ring
    rw [this]
    linarith [Real.add_one_le_exp (-2 * x)]
  have hra_ge : 1 / (4 * x) ≤ r / a := by
    rw [div_le_div_iff₀ (by positivity) ha_pos]
    nlinarith
  have hb_nonneg : 0 ≤ b := by positivity
  by_cases hcos : Real.cos θ ≤ 0
  · have h1cos : 1 ≤ 1 - Real.cos θ := by linarith
    have hnum : a ^ 2 + b ≤ a ^ 2 * (1 - Real.cos θ) + b := by nlinarith [sq_nonneg a]
    have hge : r / a ≤ r * (a ^ 2 * (1 - Real.cos θ) + b) / (a * (a ^ 2 + b)) := by
      rw [div_le_div_iff₀ ha_pos (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hnum (mul_nonneg hr0 ha_pos.le)
      linarith
    have h1 : 1 / (48 * x) ≤ 1 / (4 * x) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  · push Not at hcos
    have habs_le : |θ| ≤ Real.pi / 2 := by
      by_contra hgt
      push Not at hgt
      have hcos_nonpos : Real.cos |θ| ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hgt.le (by linarith [Real.pi_pos])
      rw [Real.cos_abs] at hcos_nonpos
      linarith
    have hsin : (2 / Real.pi) * |θ| ≤ Real.sin |θ| :=
      Real.mul_le_sin (abs_nonneg θ) habs_le
    have hsin_x : (2 / Real.pi) * x ≤ |Real.sin θ| := by
      have h1 : (2 / Real.pi) * x ≤ (2 / Real.pi) * |θ| :=
        mul_le_mul_of_nonneg_left hθ1 (by positivity)
      have h2 : Real.sin |θ| = |Real.sin θ| := by
        rcases le_or_gt 0 θ with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by
            rwa [abs_of_nonneg h] at hθ2))]
        · rw [abs_of_neg h]
          have hpos_neg : 0 ≤ Real.sin (-θ) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by rwa [abs_of_neg h] at hθ2)
          rw [Real.sin_neg] at hpos_neg ⊢
          rw [abs_of_nonpos (by linarith)]
      linarith
    have hb_ge : a ^ 2 / 11 ≤ b := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hsin_sq : (4 / Real.pi ^ 2) * x ^ 2 ≤ Real.sin θ ^ 2 := by
        have hsq := mul_self_le_mul_self (by positivity) hsin_x
        rw [← sq, ← sq, sq_abs] at hsq
        have heq : (2 / Real.pi * x) ^ 2 = (4 / Real.pi ^ 2) * x ^ 2 := by ring
        linarith
      have hpi2 : Real.pi ^ 2 ≤ 11 := by nlinarith [Real.pi_pos]
      have h4r2 : 1 ≤ 4 * r ^ 2 := by nlinarith
      have hstep : 4 * x ^ 2 / 11 ≤ (4 / Real.pi ^ 2) * x ^ 2 := by
        have : 4 / (11 : ℝ) ≤ 4 / Real.pi ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos Real.pi_pos) hpi2
        nlinarith [sq_nonneg x]
      have ha2 : a ^ 2 ≤ 4 * x ^ 2 := by nlinarith
      dsimp only [b]
      nlinarith
    have hfrac : (1 / 12 : ℝ) ≤ b / (a ^ 2 + b) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hnum_ge : b ≤ a ^ 2 * (1 - Real.cos θ) + b := by
      have : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
      nlinarith [sq_nonneg a]
    calc 1 / (48 * x)
        = (1 / (4 * x)) * (1 / 12) := by ring
      _ ≤ (r / a) * (b / (a ^ 2 + b)) := mul_le_mul hra_ge hfrac (by norm_num) (by positivity)
      _ = r * b / (a * (a ^ 2 + b)) := by
          field_simp [ha_pos.ne', (by positivity : a ^ 2 + b ≠ 0)]
      _ ≤ r * (a ^ 2 * (1 - Real.cos θ) + b) / (a * (a ^ 2 + b)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_ge hr0) (by positivity)

/-- Complete pole-free minor-arc bound for `Bfun t` on `x ≤ |θ| ≤ π`, `0 < x ≤ 1/2`. -/
lemma norm_Bfun_minor_le (t : ℕ) (ht : 2 ≤ t) {x θ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1 / 2)
    (hθ1 : x ≤ |θ|) (hθ2 : |θ| ≤ Real.pi) :
    ‖Bfun t (Complex.exp (-((x : ℂ) - Complex.I * (θ : ℂ))))‖ ≤
      ((t : ℝ) * (2 : ℝ) ^ t * Real.exp ((t : ℝ) / 2) / x) *
        FprodR (Real.exp (-x)) * Real.exp (-1 / (192 * x)) := by
  set r := Real.exp (-x)
  set q : ℂ := Complex.exp (-((x : ℂ) - Complex.I * (θ : ℂ)))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq_eq : q = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    dsimp only [q, r]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hq_norm : ‖q‖ = r := by
    rw [hq_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hq_lt : ‖q‖ < 1 := hq_norm.symm ▸ hr1
  rw [(summable_bStar_and_Bfun_poleFree t ht hq_lt).2]
  have hsum_minor := minor_arc_sum_ge hx hx1 hθ1 hθ2
  have hexp_decay :
      Real.exp (-(1 / 4 : ℝ) * ∑' k : ℕ, r ^ (2 * k + 1) * (1 - Real.cos ((2 * k + 1 : ℕ) * θ))) ≤
      Real.exp (-1 / (192 * x)) := by
    apply Real.exp_le_exp.mpr
    have : -(1 / 4 : ℝ) * (1 / (48 * x)) = -1 / (192 * x) := by ring
    linarith [mul_le_mul_of_nonpos_left hsum_minor (by norm_num : -(1 / 4 : ℝ) ≤ 0)]
  set M0 : ℝ := Real.exp ((t : ℝ) / 2) * FprodR r * Real.exp (-1 / (192 * x))
  have hM0_nn : 0 ≤ M0 := by
    dsimp only [M0]
    have hFnn : 0 ≤ FprodR r := by
      have ht := (multipliable_FprodR hr0 hr1).hasProd.tendsto_prod_nat
      exact ge_of_tendsto' ht fun N => Finset.prod_nonneg fun _ _ => by positivity
    positivity
  calc ‖∑ l ∈ Finset.range t, _‖
      ≤ ∑ l ∈ Finset.range t, ‖∑' j : ℕ, _‖ := norm_sum_le _ _
    _ ≤ ∑ _l ∈ Finset.range t, ((2 : ℝ) ^ t * M0 / x) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl_lt : l < t := Finset.mem_range.mp hl
        set m := (t - 1 - l) / 2
        have hforb_card : ∀ j : ℕ, (slotForb (2 * j + 1) m).card ≤ t := fun j =>
          (card_slotForb_le _ _).trans (by omega)
        have hFexcl_bd : ∀ j : ℕ, ‖FExcl (slotForb (2 * j + 1) m) q‖ ≤ M0 := by
          intro j
          rw [hq_eq]
          have h1 := norm_FExcl_le_minor (slotForb (2 * j + 1) m) hr0 hr1 θ
          have h2 : Real.exp (((slotForb (2 * j + 1) m).card : ℝ) / 2) ≤ Real.exp ((t : ℝ) / 2) := by
            apply Real.exp_le_exp.mpr
            have hc : ((slotForb (2 * j + 1) m).card : ℝ) ≤ (t : ℝ) := by exact_mod_cast hforb_card j
            linarith
          have hFnn : 0 ≤ FprodR r := ge_of_tendsto' (multipliable_FprodR hr0 hr1).hasProd.tendsto_prod_nat
            fun N => Finset.prod_nonneg fun _ _ => by positivity
          exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right h2 hFnn) hexp_decay
            (Real.exp_pos _).le (by positivity))
        have hterm_bd : ∀ j : ℕ,
            ‖let L := 2 * j + 1
             if t - l ≤ L then
               ∑ A ∈ (Finset.Icc 1 m).powersetCard l,
                 q ^ (L + ∑ r' ∈ A, (L - 2 * r')) * FExcl (slotForb L m) q
             else 0‖ ≤ ((2 : ℝ) ^ t * M0) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x) := by
          intro j
          dsimp only
          split_ifs with htl
          · have hcard_le : ((Finset.Icc 1 m).powersetCard l).card ≤ 2 ^ t := by
              rw [Finset.card_powersetCard, Nat.card_Icc]
              have : m + 1 - 1 = m := by omega
              rw [this]
              exact (Nat.choose_le_two_pow m l).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
            calc ‖∑ A ∈ (Finset.Icc 1 m).powersetCard l, _‖
                ≤ ∑ A ∈ (Finset.Icc 1 m).powersetCard l,
                    Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x) * M0 := by
                  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => ?_)
                  rw [norm_mul, norm_pow, hq_norm]
                  have hp : r ^ (2 * j + 1 + ∑ r' ∈ A, (2 * j + 1 - 2 * r')) ≤ r ^ (2 * j + 1) :=
                    pow_le_pow_of_le_one hr0 hr1.le (Nat.le_add_right _ _)
                  have hrexp : r ^ (2 * j + 1) = Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x) := by
                    dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
                  rw [← hrexp]
                  exact mul_le_mul hp (hFexcl_bd j) (norm_nonneg _) (pow_nonneg hr0 _)
              _ = (((Finset.Icc 1 m).powersetCard l).card : ℝ) *
                    (Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x) * M0) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 : ℝ) ^ t * (Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x) * M0) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
              _ = ((2 : ℝ) ^ t * M0) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x) := by ring
          · simp; positivity
        have hsum_bd := (summable_exp_neg_odd hx).mul_left ((2 : ℝ) ^ t * M0)
        have hsum_n : Summable (fun j : ℕ => ‖_‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd hsum_bd
        calc ‖∑' j : ℕ, _‖
            ≤ ∑' j : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hsum_n
          _ ≤ ∑' j : ℕ, ((2 : ℝ) ^ t * M0) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x) :=
              Summable.tsum_le_tsum hterm_bd hsum_n hsum_bd
          _ = ((2 : ℝ) ^ t * M0) * ∑' j : ℕ, Real.exp (-((2 * j + 1 : ℕ) : ℝ) * x) := tsum_mul_left
          _ ≤ ((2 : ℝ) ^ t * M0) * (1 / x) :=
              mul_le_mul_of_nonneg_left (tsum_exp_neg_odd_le hx hx1) (by positivity)
          _ = (2 : ℝ) ^ t * M0 / x := by ring
    _ = ((t : ℝ) * (2 : ℝ) ^ t * Real.exp ((t : ℝ) / 2) / x) *
          FprodR (Real.exp (-x)) * Real.exp (-1 / (192 * x)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp only [M0, r]; ring

/-! ### Module 6: Saddle-point assembly and proof of `H2` -/

/-- The Wright circle method main term `M(n)`. -/
noncomputable def Mterm (n : ℕ) : ℝ :=
  (3 : ℝ) ^ ((1 : ℝ) / 4) /
    (2 * Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) *
    Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6))

lemma Mterm_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Mterm n := by
  unfold Mterm
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

lemma qStar_zero : qStar 0 = 1 := by
  have hDO : DO 0 = {∅} := by
    ext S
    rw [mem_DO, Finset.mem_singleton]
    constructor
    · rintro ⟨hodd, hsum⟩
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hle : x ≤ ∑ y ∈ S, y :=
        Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
      have hx0 : x = 0 := by omega
      subst hx0
      exact Nat.not_odd_zero (hodd 0 hx)
    · rintro rfl; simp
  simp [qStar, hDO]

/-- `Fprod q` is close to `1` near `q = 0`: `‖Fprod q - 1‖ ≤ C_F * ‖q‖` for `‖q‖ ≤ 1 / 2`. -/
lemma Fprod_sub_one_bound :
    ∃ C_F : ℝ, 0 ≤ C_F ∧ ∀ q : ℂ, ‖q‖ ≤ 1 / 2 → ‖Fprod q - 1‖ ≤ C_F * ‖q‖ := by
  have hsum_half : Summable (fun m : ℕ => (qStar m : ℝ) * (1 / 2 : ℝ) ^ m) :=
    summable_qStar_mul_pow (by norm_num) (by norm_num)
  have hsum_shift : Summable (fun m : ℕ => (qStar (m + 1) : ℝ) * (1 / 2 : ℝ) ^ m) := by
    have h1 := (summable_nat_add_iff 1).mpr hsum_half
    have hEq : (fun m : ℕ => (qStar (m + 1) : ℝ) * (1 / 2 : ℝ) ^ m) =
        fun m => 2 * ((qStar (m + 1) : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) := by
      ext m; rw [pow_succ]; ring
    rw [hEq]; exact h1.mul_left 2
  refine ⟨∑' m : ℕ, (qStar (m + 1) : ℝ) * (1 / 2 : ℝ) ^ m,
    tsum_nonneg fun _ => by positivity, fun q hq => ?_⟩
  have hq1 : ‖q‖ < 1 := by linarith
  have hF_tsum : Fprod q = ∑' m : ℕ, (qStar m : ℂ) * q ^ m := by
    have h1 := tsum_DOExcl_eq_FExcl ∅ hq1
    have hFE : FExcl ∅ q = Fprod q := by unfold FExcl Fprod; simp
    have hDO : ∀ m : ℕ, (DOExcl ∅ m).card = qStar m := fun m => by
      unfold DOExcl qStar; simp
    simp_rw [hDO] at h1
    rw [← hFE, h1]
  have hsum_q : Summable (fun m : ℕ => (qStar m : ℂ) * q ^ m) := by
    refine Summable.of_norm_bounded (summable_qStar_mul_pow (norm_nonneg q) hq1) fun m => ?_
    rw [norm_mul, Complex.norm_natCast, norm_pow]
  rw [hF_tsum, ← hsum_q.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, qStar_zero, Nat.cast_one, pow_zero, mul_one, add_sub_cancel_left]
  have hsum_norm : Summable (fun m : ℕ => ‖(qStar (m + 1) : ℂ) * q ^ (m + 1)‖) :=
    ((summable_nat_add_iff 1).mpr hsum_q).norm
  calc ‖∑' m : ℕ, (qStar (m + 1) : ℂ) * q ^ (m + 1)‖
      ≤ ∑' m : ℕ, ‖(qStar (m + 1) : ℂ) * q ^ (m + 1)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ = ∑' m : ℕ, ((qStar (m + 1) : ℝ) * ‖q‖ ^ m) * ‖q‖ := by
        refine tsum_congr fun m => ?_
        rw [norm_mul, Complex.norm_natCast, norm_pow, pow_succ]; ring
    _ = (∑' m : ℕ, (qStar (m + 1) : ℝ) * ‖q‖ ^ m) * ‖q‖ := tsum_mul_right
    _ ≤ (∑' m : ℕ, (qStar (m + 1) : ℝ) * (1 / 2 : ℝ) ^ m) * ‖q‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg q)
        refine Summable.tsum_le_tsum (fun m => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg q) hq m) (Nat.cast_nonneg _)) ?_ hsum_shift
        exact Summable.of_nonneg_of_le (fun _ => by positivity)
          (fun m => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg q) hq m)
            (Nat.cast_nonneg _)) hsum_shift

/-- Elementary tail bound for the Gaussian integral on `[K, b]`. -/
lemma gaussian_tail_bound {c K b : ℝ} (hc : 0 < c) (hK : 0 < K) (hKb : K ≤ b) :
    (∫ u in K..b, Real.exp (-c * u ^ 2)) ≤ Real.exp (-c * K ^ 2) / (c * K) := by
  have hint1 : IntervalIntegrable (fun u : ℝ => Real.exp (-c * u ^ 2)) volume K b :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hint2 : IntervalIntegrable (fun u : ℝ => Real.exp (-(c * K) * u)) volume K b :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hmono : (∫ u in K..b, Real.exp (-c * u ^ 2)) ≤
      ∫ u in K..b, Real.exp (-(c * K) * u) := by
    refine intervalIntegral.integral_mono_on hKb hint1 hint2 fun u hu => ?_
    apply Real.exp_le_exp.mpr
    have hKu : K * u ≤ u ^ 2 := by nlinarith [hu.1]
    nlinarith
  have hderiv : ∀ u ∈ Set.uIcc K b,
      HasDerivAt (fun z : ℝ => -Real.exp (-(c * K) * z) / (c * K))
        (Real.exp (-(c * K) * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun z : ℝ => -(c * K) * z) (-(c * K)) u := by
      simpa using (hasDerivAt_id u).const_mul (-(c * K))
    have h2 := ((h1.exp).neg).div_const (c * K)
    refine h2.congr_deriv ?_
    have hcK : c * K ≠ 0 := (mul_pos hc hK).ne'
    field_simp [hcK]
  have hval : (∫ u in K..b, Real.exp (-(c * K) * u)) =
      (Real.exp (-c * K ^ 2) - Real.exp (-(c * K) * b)) / (c * K) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
    have h1 : -(c * K) * K = -c * K ^ 2 := by ring
    rw [h1]; ring
  rw [hval] at hmono
  have hsub : (Real.exp (-c * K ^ 2) - Real.exp (-(c * K) * b)) / (c * K) ≤
      Real.exp (-c * K ^ 2) / (c * K) :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(c * K) * b)]) (mul_pos hc hK).le
  linarith

/-- Exact algebraic connection between the saddle parameter `x = π / √(24 * n)` and `Mterm n`. -/
lemma saddle_identities {n : ℕ} (hn : 1 ≤ n) :
    let x := Real.pi / Real.sqrt (24 * (n : ℝ))
    0 < x ∧
    (n : ℝ) = Real.pi ^ 2 / (24 * x ^ 2) ∧
    Real.pi ^ 2 / (12 * x) = Real.pi * Real.sqrt ((n : ℝ) / 6) ∧
    (Real.sqrt x * Real.sqrt (24 / Real.pi) / (4 * Real.pi)) * Real.exp (Real.pi ^ 2 / (12 * x)) =
      Mterm n := by
  intro x
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h24n : 0 < 24 * (n : ℝ) := by positivity
  have hsq24n : 0 < Real.sqrt (24 * (n : ℝ)) := Real.sqrt_pos.mpr h24n
  have hx : 0 < x := div_pos Real.pi_pos hsq24n
  have hx2 : x ^ 2 = Real.pi ^ 2 / (24 * (n : ℝ)) := by
    dsimp only [x]
    rw [div_pow, Real.sq_sqrt h24n.le]
  have hn_eq : (n : ℝ) = Real.pi ^ 2 / (24 * x ^ 2) := by
    rw [hx2]
    field_simp [Real.pi_pos.ne', hn0.ne']
  have hexp_eq : Real.pi ^ 2 / (12 * x) = Real.pi * Real.sqrt ((n : ℝ) / 6) := by
    dsimp only [x]
    have h1 : Real.pi ^ 2 / (12 * (Real.pi / Real.sqrt (24 * (n : ℝ)))) =
        Real.pi * (Real.sqrt (24 * (n : ℝ)) / 12) := by
      field_simp [Real.pi_pos.ne', hsq24n.ne']
    rw [h1]
    congr 1
    have h12 : (12 : ℝ) = Real.sqrt 144 := by norm_num
    rw [h12, ← Real.sqrt_div h24n.le]
    congr 1; ring
  have hcoeff : Real.sqrt x * Real.sqrt (24 / Real.pi) / (4 * Real.pi) =
      (3 : ℝ) ^ ((1 : ℝ) / 4) /
        (2 * Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
    set A := Real.sqrt x * Real.sqrt (24 / Real.pi) / (4 * Real.pi)
    set B := (3 : ℝ) ^ ((1 : ℝ) / 4) /
        (2 * Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4))
    have hA : 0 < A := by dsimp only [A]; positivity
    have hB : 0 < B := by dsimp only [B]; positivity
    have hpow4 : ∀ c : ℝ, 0 ≤ c → (c ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = c := fun c hc => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc]
      norm_num
    have hA4 : A ^ (4 : ℕ) = 3 / (32 * Real.pi ^ 4 * (n : ℝ)) := by
      dsimp only [A]
      rw [div_pow, mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul,
          Real.sq_sqrt hx.le, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 24 / Real.pi), hx2]
      field_simp [Real.pi_pos.ne', hn0.ne']
      ring
    have hB4 : B ^ (4 : ℕ) = 3 / (32 * Real.pi ^ 4 * (n : ℝ)) := by
      dsimp only [B]
      rw [div_pow, mul_pow, mul_pow, mul_pow,
          hpow4 3 (by norm_num), hpow4 2 (by norm_num), hpow4 (n : ℝ) hn0.le]
      field_simp [Real.pi_pos.ne', hn0.ne']
      ring
    have heq4 : A ^ (4 : ℕ) = B ^ (4 : ℕ) := hA4.trans hB4.symm
    have hsq : A ^ (2 : ℕ) = B ^ (2 : ℕ) := by
      have h1 : (A ^ 2) ^ 2 = (B ^ 2) ^ 2 := by
        simpa only [← pow_mul] using heq4
      nlinarith [sq_nonneg A, sq_nonneg B]
    nlinarith
  refine ⟨hx, hn_eq, hexp_eq, ?_⟩
  unfold Mterm
  rw [hcoeff, hexp_eq]

/-- Continuity of the Cauchy integrand `θ ↦ Bfun t (exp(-(x - I*θ))) * exp(n*(x - I*θ))` on `ℝ`. -/
lemma continuous_cauchy_integrand (t n : ℕ) (ht : 2 ≤ t) {x : ℝ} (hx : 0 < x) :
    Continuous (fun θ : ℝ =>
      Bfun t (Complex.exp (-((x : ℂ) - Complex.I * (θ : ℂ)))) *
        Complex.exp ((n : ℂ) * ((x : ℂ) - Complex.I * (θ : ℂ)))) := by
  have hr_lt : ‖(Real.exp (-x) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-x))]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hsum_b : Summable (fun k : ℕ => (bStar t k : ℝ) * Real.exp (-x) ^ k) := by
    have h := (summable_bStar_and_Bfun_poleFree t ht hr_lt).1
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-x))] using h
  have hB_cont : Continuous (fun θ : ℝ => Bfun t (Complex.exp (-((x : ℂ) - Complex.I * (θ : ℂ))))) := by
    unfold Bfun
    refine continuous_tsum (u := fun k : ℕ => (bStar t k : ℝ) * Real.exp (-x) ^ k)
      (fun k => by fun_prop) hsum_b fun k θ => ?_
    rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_exp]
    simp
  exact hB_cont.mul (by fun_prop)

lemma outer_decay_tendsto_zero (C_out : ℝ) (hCout_nn : 0 ≤ C_out) :
    Tendsto (fun n : ℕ =>
      2 * C_out * (1 / ((Real.pi / Real.sqrt (24 * (n : ℝ))) *
        Real.sqrt (Real.pi / Real.sqrt (24 * (n : ℝ))))) *
        Real.exp (-1 / (192 * (Real.pi / Real.sqrt (24 * (n : ℝ)))))) atTop (nhds 0) := by
  have hx_tend : Tendsto (fun n : ℕ => Real.pi / Real.sqrt (24 * (n : ℝ))) atTop (nhds 0) := by
    have h24 : Tendsto (fun n : ℕ => Real.sqrt (24 * (n : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 24) tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.div_atTop h24
  have hsqx_tend : Tendsto (fun n : ℕ => Real.sqrt (Real.pi / Real.sqrt (24 * (n : ℝ))))
      atTop (nhds 0) := by
    have h1 := Real.continuous_sqrt.continuousAt.tendsto.comp hx_tend
    simpa only [Function.comp_def, Real.sqrt_zero] using h1
  have hupper : Tendsto (fun n : ℕ =>
      2 * C_out * (24 * (192 : ℝ) ^ 4) * Real.sqrt (Real.pi / Real.sqrt (24 * (n : ℝ))))
      atTop (nhds 0) := by
    simpa using hsqx_tend.const_mul (2 * C_out * (24 * (192 : ℝ) ^ 4))
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hx0 : 0 < Real.pi / Real.sqrt (24 * (n : ℝ)) := by positivity
    positivity
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    set x := Real.pi / Real.sqrt (24 * (n : ℝ))
    have hx0 : 0 < x := by positivity
    set y := 1 / (192 * x)
    have hy0 : 0 < y := by positivity
    have hexp4 : y ^ 4 / 24 ≤ Real.exp y := by
      have hsum := Real.sum_le_exp_of_nonneg hy0.le 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, div_one, pow_one, zero_add] at hsum
      have hnn1 : 0 ≤ y := hy0.le
      have hnn2 : 0 ≤ y ^ 2 / 2 := by positivity
      have hnn3 : 0 ≤ y ^ 3 / 6 := by positivity
      norm_num at hsum
      linarith
    have hinv : Real.exp (-y) ≤ 24 / y ^ 4 := by
      rw [Real.exp_neg]
      have h1 : (Real.exp y)⁻¹ ≤ (y ^ 4 / 24)⁻¹ := inv_anti₀ (by positivity) hexp4
      simpa [inv_div] using h1
    have hrew : -1 / (192 * x) = -y := by dsimp only [y]; ring
    rw [hrew]
    have hstep : (1 / (x * Real.sqrt x)) * Real.exp (-y) ≤
        (24 * (192 : ℝ) ^ 4) * Real.sqrt x := by
      have h1 := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 1 / (x * Real.sqrt x))
      refine h1.trans ?_
      have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
      have hx2 : x ^ 4 / (x * Real.sqrt x) = x ^ 2 * Real.sqrt x := by
        field_simp [hx0.ne', (Real.sqrt_pos.mpr hx0).ne']
        nlinarith [hsqx]
      have halg : (1 / (x * Real.sqrt x)) * (24 / y ^ 4) =
          (24 * (192 : ℝ) ^ 4) * (x ^ 2 * Real.sqrt x) := by
        dsimp only [y]
        rw [div_pow, one_pow, div_div_eq_mul_div, div_one, mul_pow]
        have hcalc : (1 / (x * Real.sqrt x)) * (24 * ((192 : ℝ) ^ 4 * x ^ 4)) =
            (24 * (192 : ℝ) ^ 4) * (x ^ 4 / (x * Real.sqrt x)) := by ring
        rw [hcalc, hx2]
      rw [halg]
      have hx_le1 : x ≤ 1 := by
        dsimp only [x]
        rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
        have h24ge : (24 : ℝ) ≤ 24 * (n : ℝ) := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have hsq4 : (4 : ℝ) ≤ Real.sqrt 24 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        exact (hpi.le.trans hsq4).trans (Real.sqrt_le_sqrt h24ge)
      have hx2_le : x ^ 2 ≤ 1 := by nlinarith
      have hprod_le : x ^ 2 * Real.sqrt x ≤ Real.sqrt x :=
        mul_le_of_le_one_left (Real.sqrt_nonneg x) hx2_le
      exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ 2 * C_out)
    simpa only [mul_assoc] using hmul


/-- The Cauchy integrand on the circle `|q| = exp(-x)`. -/
noncomputable def cauchyIntegrand (t n : ℕ) (x θ : ℝ) : ℂ :=
  Bfun t (Complex.exp (-((x : ℂ) - Complex.I * (θ : ℂ)))) *
    Complex.exp ((n : ℂ) * ((x : ℂ) - Complex.I * (θ : ℂ)))

lemma limitConst_nonneg (t : ℕ) : 0 ≤ limitConst t := by
  unfold limitConst
  refine Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) ?_
  refine intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1) fun u hu => ?_
  have hpos : (0 : ℝ) < 1 + u := by linarith [hu.1]
  exact div_nonneg (pow_nonneg hu.1 l) (pow_nonneg hpos.le _)

lemma Fprod_inv_bound {C_F : ℝ} (hCF_nn : 0 ≤ C_F)
    (hCF : ∀ q : ℂ, ‖q‖ ≤ 1 / 2 → ‖Fprod q - 1‖ ≤ C_F * ‖q‖)
    {x θ : ℝ} (hx0 : 0 < x) (hx_half : x ≤ 1 / 2) (hθ : |θ| ≤ x) :
    let w : ℂ := (x : ℂ) - Complex.I * (θ : ℂ)
    ‖Fprod (Complex.exp (-((Real.pi : ℂ) ^ 2 / w))) - 1‖ ≤
      C_F * Real.exp (-Real.pi ^ 2 / (2 * x)) ∧
    ‖Fprod (Complex.exp (-((Real.pi : ℂ) ^ 2 / w)))‖ ≤ 1 + C_F := by
  intro w
  have hw_ns : Complex.normSq w = x ^ 2 + θ ^ 2 := by
    dsimp only [w]; rw [Complex.normSq_apply]; simp [sq]
  have hre_inv : ((Real.pi : ℂ) ^ 2 / w).re = Real.pi ^ 2 * x / (x ^ 2 + θ ^ 2) := by
    rw [show (Real.pi : ℂ) ^ 2 = ((Real.pi ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re, hw_ns]
    dsimp only [w]; simp; ring
  have hre_ge : Real.pi ^ 2 / (2 * x) ≤ ((Real.pi : ℂ) ^ 2 / w).re := by
    rw [hre_inv]
    have hθ2 : θ ^ 2 ≤ x ^ 2 := by nlinarith [abs_le.mp hθ]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos Real.pi_pos]
  have hnorm_q' : ‖Complex.exp (-((Real.pi : ℂ) ^ 2 / w))‖ ≤ Real.exp (-Real.pi ^ 2 / (2 * x)) := by
    rw [Complex.norm_exp, Complex.neg_re, show -Real.pi ^ 2 / (2 * x) = -(Real.pi ^ 2 / (2 * x)) by ring]
    exact Real.exp_le_exp.mpr (by linarith)
  have hle_half : Real.exp (-Real.pi ^ 2 / (2 * x)) ≤ 1 / 2 := by
    have h9 : (1 : ℝ) ≤ Real.pi ^ 2 / (2 * x) := by
      have hpi : 3 < Real.pi := Real.pi_gt_three
      rw [one_le_div (by positivity)]
      nlinarith
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : Real.exp (-Real.pi ^ 2 / (2 * x)) ≤ (Real.exp 1)⁻¹ := by
      rw [show -Real.pi ^ 2 / (2 * x) = -(Real.pi ^ 2 / (2 * x)) by ring, Real.exp_neg]
      have h1e : Real.exp 1 ≤ Real.exp (Real.pi ^ 2 / (2 * x)) := Real.exp_le_exp.mpr h9
      exact inv_anti₀ (Real.exp_pos 1) h1e
    have h4 : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
    linarith
  have hsub := (hCF _ (hnorm_q'.trans hle_half)).trans (mul_le_mul_of_nonneg_left hnorm_q' hCF_nn)
  refine ⟨hsub, ?_⟩
  have hexp1 : Real.exp (-Real.pi ^ 2 / (2 * x)) ≤ 1 := by linarith
  have htri : ‖Fprod (Complex.exp (-((Real.pi : ℂ) ^ 2 / w)))‖ ≤
      ‖Fprod (Complex.exp (-((Real.pi : ℂ) ^ 2 / w))) - 1‖ + ‖(1 : ℂ)‖ := by
    calc _ = ‖(Fprod (Complex.exp (-((Real.pi : ℂ) ^ 2 / w))) - 1) + 1‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  rw [norm_one] at htri
  nlinarith [mul_le_mul_of_nonneg_left hexp1 hCF_nn]

lemma main_arc_A_bound {n : ℕ} {K x θ : ℝ}
    (hK1 : 1 ≤ K) (hx0 : 0 < x) (hx_half : x ≤ 1 / 2)
    (hK3_sqx : (1 + K ^ 3) * Real.sqrt x ≤ 1 / 2)
    (hn_eq : (n : ℝ) = Real.pi ^ 2 / (24 * x ^ 2))
    (hθ_δ : |θ| ≤ K * (x * Real.sqrt x)) :
    let w : ℂ := (x : ℂ) - Complex.I * (θ : ℂ)
    let E_exp : ℂ := -w / 24 +
      ((Real.pi : ℂ) ^ 2 / (24 * w) + (n : ℂ) * w -
        (((Real.pi ^ 2 / (12 * x) - Real.pi ^ 2 * θ ^ 2 / (24 * x ^ 3) : ℝ) : ℂ)))
    ‖Complex.exp E_exp - 1‖ ≤ 6 * (1 + K ^ 3) * Real.sqrt x := by
  intro w E_exp
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hKsqx_le : K * Real.sqrt x ≤ 1 / 2 := by
    have hK_le : K ≤ 1 + K ^ 3 := by
      have hK3 : K ≤ K ^ 3 := by nlinarith [sq_nonneg K]
      linarith
    nlinarith
  have hθ_x : |θ| ≤ x := hθ_δ.trans (by nlinarith)
  have hw_re : 0 < w.re := by dsimp only [w]; simp [hx0]
  have hw_ne : w ≠ 0 := fun h => by rw [h] at hw_re; simp at hw_re
  have hE_alg : ((Real.pi : ℂ) ^ 2 / (24 * w) + (n : ℂ) * w -
      (((Real.pi ^ 2 / (12 * x) - Real.pi ^ 2 * θ ^ 2 / (24 * x ^ 3) : ℝ) : ℂ))) =
      -Complex.I * (Real.pi : ℂ) ^ 2 * (θ : ℂ) ^ 3 / (24 * (x : ℂ) ^ 3 * w) := by
    have hnC : (n : ℂ) = (Real.pi : ℂ) ^ 2 / (24 * (x : ℂ) ^ 2) := by
      have := congrArg (fun r : ℝ => (r : ℂ)) hn_eq
      simpa using this
    rw [hnC]
    push_cast
    have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have h24 : (24 : ℂ) ≠ 0 := by norm_num
    have hw_ne' : (x : ℂ) - Complex.I * (θ : ℂ) ≠ 0 := hw_ne
    dsimp only [w]
    field_simp [hxC, hw_ne', h24]
    ring_nf
    simp [Complex.I_sq]
  have hsq1 : Real.sqrt x ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have hx_sqx : x ≤ Real.sqrt x := by nlinarith [Real.mul_self_sqrt hx0.le]
  have hE_norm : ‖E_exp‖ ≤ (1 + K ^ 3) * Real.sqrt x := by
    dsimp only [E_exp]
    rw [hE_alg]
    have h1 : ‖-w / 24‖ ≤ Real.sqrt x := by
      rw [norm_div, norm_neg, show ‖(24 : ℂ)‖ = 24 by norm_num]
      have hwn : ‖w‖ ≤ x + |θ| := by
        dsimp only [w]
        calc ‖(x : ℂ) - Complex.I * (θ : ℂ)‖
            ≤ ‖(x : ℂ)‖ + ‖Complex.I * (θ : ℂ)‖ := norm_sub_le _ _
          _ = x + |θ| := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0,
                  norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      linarith
    have h2 : ‖-Complex.I * (Real.pi : ℂ) ^ 2 * (θ : ℂ) ^ 3 / (24 * (x : ℂ) ^ 3 * w)‖ ≤
        K ^ 3 * Real.sqrt x := by
      rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow, norm_pow,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, norm_mul, norm_mul, show ‖(24 : ℂ)‖ = 24 by norm_num,
          norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
      have hw_ge : x ≤ ‖w‖ := by
        have hre := Complex.re_le_norm w
        dsimp only [w] at hre; simpa using hre
      have hθ3 : |θ| ^ 3 ≤ K ^ 3 * x ^ 3 * (x * Real.sqrt x) := by
        have h1 := pow_le_pow_left₀ (abs_nonneg θ) hθ_δ 3
        have hcube : (K * (x * Real.sqrt x)) ^ 3 = K ^ 3 * x ^ 3 * (x * Real.sqrt x) := by
          rw [mul_pow, mul_pow, show (Real.sqrt x) ^ 3 = (Real.sqrt x) ^ 2 * Real.sqrt x by ring,
              Real.sq_sqrt hx0.le]
          ring
        linarith
      have hpi2 : Real.pi ^ 2 / 24 ≤ 1 := by
        have hpi := Real.pi_lt_four; nlinarith [Real.pi_pos]
      have hden_ge : 24 * x ^ 4 ≤ 24 * x ^ 3 * ‖w‖ := by nlinarith [pow_pos hx0 3]
      calc Real.pi ^ 2 * |θ| ^ 3 / (24 * x ^ 3 * ‖w‖)
          ≤ Real.pi ^ 2 * (K ^ 3 * x ^ 3 * (x * Real.sqrt x)) / (24 * x ^ 4) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hθ3 (sq_nonneg _)) (by positivity) hden_ge
        _ = (Real.pi ^ 2 / 24) * (K ^ 3 * Real.sqrt x) := by field_simp [hx0.ne']
        _ ≤ 1 * (K ^ 3 * Real.sqrt x) := mul_le_mul_of_nonneg_right hpi2 (by positivity)
        _ = K ^ 3 * Real.sqrt x := one_mul _
    exact (norm_add_le _ _).trans (by linarith)
  have hre_im : E_exp = (E_exp.re : ℂ) + Complex.I * (E_exp.im : ℂ) := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  rw [hre_im]
  have h1 := norm_cexp_sub_one_le E_exp.re E_exp.im
  have hre_le : |E_exp.re| ≤ ‖E_exp‖ := Complex.abs_re_le_norm E_exp
  have him_le : |E_exp.im| ≤ ‖E_exp‖ := Complex.abs_im_le_norm E_exp
  have hexp_le : Real.exp (max E_exp.re 0) ≤ 3 := by
    have hmax : max E_exp.re 0 ≤ 1 := by
      refine max_le ?_ (by norm_num)
      exact (le_abs_self _).trans (hre_le.trans (hE_norm.trans (by linarith)))
    exact (Real.exp_le_exp.mpr hmax).trans (by linarith [Real.exp_one_lt_d9])
  have hsum : (|E_exp.re| + |E_exp.im|) * Real.exp (max E_exp.re 0) ≤ (2 * ‖E_exp‖) * 3 :=
    mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le (by positivity)
  linarith [h1, hsum, hE_norm]

lemma main_arc_C_bound {t : ℕ} {K x θ : ℝ}
    (hK1 : 1 ≤ K) (hx0 : 0 < x) (hx_half : x ≤ 1 / 2)
    (hK3_sqx : (1 + K ^ 3) * Real.sqrt x ≤ 1 / 2)
    (hθ_δ : |θ| ≤ K * (x * Real.sqrt x)) :
    let C_diff : ℝ := (t : ℝ) ^ 2 * (2 : ℝ) ^ (2 * t + 2) * Real.exp ((t : ℝ) / 2)
    let C_R : ℝ := (t : ℝ) * (2 : ℝ) ^ t * (3 * (t : ℝ) + 2)
    let C_Serr : ℝ := 2 * C_diff * ((t : ℝ) + 4 * K) + 2 * C_R
    ‖(2 * (x : ℂ)) * Sfun t (Complex.exp (-((x : ℂ) - Complex.I * (θ : ℂ)))) -
      (limitConst t : ℂ)‖ ≤ C_Serr * Real.sqrt x := by
  intro C_diff C_R C_Serr
  have hCdiff_nn : 0 ≤ C_diff := by dsimp only [C_diff]; positivity
  have hCR_nn : 0 ≤ C_R := by dsimp only [C_R]; positivity
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hKsqx_le : K * Real.sqrt x ≤ 1 / 2 := by
    have hK_le : K ≤ 1 + K ^ 3 := by
      have hK3 : K ≤ K ^ 3 := by nlinarith [sq_nonneg K]
      linarith
    nlinarith
  have hθ_x : |θ| ≤ x := hθ_δ.trans (by nlinarith)
  have hsq1 : Real.sqrt x ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have hx_sqx : x ≤ Real.sqrt x := by nlinarith [Real.mul_self_sqrt hx0.le]
  set w : ℂ := (x : ℂ) - Complex.I * (θ : ℂ)
  have hrew : (2 * (x : ℂ)) * Sfun t (Complex.exp (-w)) - (limitConst t : ℂ) =
      (2 * (x : ℂ)) * (Sfun t (Complex.exp (-w)) - ((limitConst t / (2 * x) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have h2x_ne : (2 * (x : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * x).ne'
    have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    field_simp [h2x_ne, hxC]
  rw [hrew, norm_mul, show ‖2 * (x : ℂ)‖ = 2 * x by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hx0]]
  have hS1 := norm_Sfun_sub_SfunReal_le t hx0 hx_half hθ_x
  have hS2 := abs_SfunReal_sub_limitConst_le t hx0 hx_half
  have hS_tot : ‖Sfun t (Complex.exp (-w)) - ((limitConst t / (2 * x) : ℝ) : ℂ)‖ ≤
      C_diff * ((t : ℝ) + 4 * |θ| / x ^ 2) + C_R := by
    calc ‖Sfun t (Complex.exp (-w)) - ((limitConst t / (2 * x) : ℝ) : ℂ)‖
        = ‖(Sfun t (Complex.exp (-w)) - (SfunReal t x : ℂ)) +
            ((SfunReal t x : ℂ) - ((limitConst t / (2 * x) : ℝ) : ℂ))‖ := by ring_nf
      _ ≤ ‖Sfun t (Complex.exp (-w)) - (SfunReal t x : ℂ)‖ +
            ‖(SfunReal t x : ℂ) - ((limitConst t / (2 * x) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ C_diff * ((t : ℝ) + 4 * |θ| / x ^ 2) + C_R := by
          refine add_le_add hS1 ?_
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact hS2
  have hθ_div : |θ| / x ^ 2 ≤ K / Real.sqrt x := by
    have h1 : |θ| / x ^ 2 ≤ K * (x * Real.sqrt x) / x ^ 2 :=
      div_le_div_of_nonneg_right hθ_δ (sq_nonneg x)
    have h2 : K * (x * Real.sqrt x) / x ^ 2 = K / Real.sqrt x := by
      calc K * (x * Real.sqrt x) / x ^ 2
          = K * Real.sqrt x / x := by field_simp [hx0.ne']
        _ = K * Real.sqrt x / (Real.sqrt x * Real.sqrt x) := by rw [Real.mul_self_sqrt hx0.le]
        _ = K / Real.sqrt x := by field_simp [hsqx_pos.ne']
    linarith
  have hx_mul_div : x * (K / Real.sqrt x) = K * Real.sqrt x := by
    field_simp [hsqx_pos.ne']
    exact (Real.sq_sqrt hx0.le).symm
  calc (2 * x) * ‖Sfun t (Complex.exp (-w)) - ((limitConst t / (2 * x) : ℝ) : ℂ)‖
      ≤ (2 * x) * (C_diff * ((t : ℝ) + 4 * (K / Real.sqrt x)) + C_R) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h4 : 4 * |θ| / x ^ 2 = 4 * (|θ| / x ^ 2) := by ring
        have hinner_le : (t : ℝ) + 4 * |θ| / x ^ 2 ≤ (t : ℝ) + 4 * (K / Real.sqrt x) := by
          linarith only [hθ_div, h4]
        have hmul_le := mul_le_mul_of_nonneg_left hinner_le hCdiff_nn
        linarith only [hS_tot, hmul_le]
    _ = 2 * C_diff * (t : ℝ) * x + 8 * C_diff * (x * (K / Real.sqrt x)) + 2 * C_R * x := by ring
    _ = 2 * C_diff * (t : ℝ) * x + 8 * C_diff * (K * Real.sqrt x) + 2 * C_R * x := by rw [hx_mul_div]
    _ ≤ 2 * C_diff * (t : ℝ) * Real.sqrt x + 8 * C_diff * K * Real.sqrt x + 2 * C_R * Real.sqrt x := by
        have ht1 : 2 * C_diff * (t : ℝ) * x ≤ 2 * C_diff * (t : ℝ) * Real.sqrt x :=
          mul_le_mul_of_nonneg_left hx_sqx (by positivity)
        have ht2 : 2 * C_R * x ≤ 2 * C_R * Real.sqrt x :=
          mul_le_mul_of_nonneg_left hx_sqx (by positivity)
        linarith only [ht1, ht2]
    _ = C_Serr * Real.sqrt x := by dsimp only [C_Serr]; ring

lemma main_arc_pointwise {t n : ℕ} (ht : 2 ≤ t) {C_F K x θ : ℝ}
    (hCF_nn : 0 ≤ C_F) (hCF : ∀ q : ℂ, ‖q‖ ≤ 1 / 2 → ‖Fprod q - 1‖ ≤ C_F * ‖q‖)
    (hK1 : 1 ≤ K) (hx0 : 0 < x) (hx_half : x ≤ 1 / 2)
    (hK3_sqx : (1 + K ^ 3) * Real.sqrt x ≤ 1 / 2)
    (hn_eq : (n : ℝ) = Real.pi ^ 2 / (24 * x ^ 2))
    (hθ_δ : |θ| ≤ K * (x * Real.sqrt x)) :
    let C_diff : ℝ := (t : ℝ) ^ 2 * (2 : ℝ) ^ (2 * t + 2) * Real.exp ((t : ℝ) / 2)
    let C_R : ℝ := (t : ℝ) * (2 : ℝ) ^ t * (3 * (t : ℝ) + 2)
    let C_Serr : ℝ := 2 * C_diff * ((t : ℝ) + 4 * K) + 2 * C_R
    let C_main : ℝ := 6 * (1 + K ^ 3) * (1 + C_F) * (limitConst t + C_Serr) +
      C_F * (limitConst t + C_Serr) + C_Serr
    ‖cauchyIntegrand t n x θ -
      (((limitConst t / (2 * x)) *
        Real.exp (Real.pi ^ 2 / (12 * x) - Real.pi ^ 2 * θ ^ 2 / (24 * x ^ 3)) : ℝ) : ℂ)‖ ≤
      (1 / (2 * x)) * Real.exp (Real.pi ^ 2 / (12 * x) - Real.pi ^ 2 * θ ^ 2 / (24 * x ^ 3)) *
        (C_main * (1 + K ^ 3) * Real.sqrt x) := by
  intro C_diff C_R C_Serr C_main
  have hL_nn : 0 ≤ limitConst t := limitConst_nonneg t
  have hCdiff_nn : 0 ≤ C_diff := by dsimp only [C_diff]; positivity
  have hCR_nn : 0 ≤ C_R := by dsimp only [C_R]; positivity
  have hCSerr_nn : 0 ≤ C_Serr := by dsimp only [C_Serr]; positivity
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hKsqx_le : K * Real.sqrt x ≤ 1 / 2 := by
    have hK_le : K ≤ 1 + K ^ 3 := by
      have hK3 : K ≤ K ^ 3 := by nlinarith [sq_nonneg K]
      linarith
    nlinarith
  have hθ_x : |θ| ≤ x := hθ_δ.trans (by nlinarith)
  have hsq1 : Real.sqrt x ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have hx_sqx : x ≤ Real.sqrt x := by nlinarith [Real.mul_self_sqrt hx0.le]
  set w : ℂ := (x : ℂ) - Complex.I * (θ : ℂ)
  have hw_re : 0 < w.re := by dsimp only [w]; simp [hx0]
  have hq_lt : ‖Complex.exp (-w)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_lt_one_iff.mpr (by linarith)
  set E_exp : ℂ := -w / 24 +
    ((Real.pi : ℂ) ^ 2 / (24 * w) + (n : ℂ) * w -
      (((Real.pi ^ 2 / (12 * x) - Real.pi ^ 2 * θ ^ 2 / (24 * x ^ 3) : ℝ) : ℂ)))
  set A : ℂ := Complex.exp E_exp
  set B : ℂ := Fprod (Complex.exp (-((Real.pi : ℂ) ^ 2 / w)))
  set C : ℂ := (2 * (x : ℂ)) * Sfun t (Complex.exp (-w))
  have hG_fact : cauchyIntegrand t n x θ =
      (((1 / (2 * x)) *
        Real.exp (Real.pi ^ 2 / (12 * x) - Real.pi ^ 2 * θ ^ 2 / (24 * x ^ 3)) : ℝ) : ℂ) *
        (A * B * C) := by
    unfold cauchyIntegrand
    rw [Bfun_eq_Fprod_mul_Sfun t ht hq_lt, Fprod_modular hw_re]
    have h2x_ne : (2 * (x : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * x).ne'
    have hexp_comb : Complex.exp (-w / 24 + (Real.pi : ℂ) ^ 2 / (24 * w)) *
        Complex.exp ((n : ℂ) * w) =
        ((Real.exp (Real.pi ^ 2 / (12 * x) - Real.pi ^ 2 * θ ^ 2 / (24 * x ^ 3)) : ℝ) : ℂ) * A := by
      dsimp only [A, E_exp]
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    calc (Complex.exp (-w / 24 + (Real.pi : ℂ) ^ 2 / (24 * w)) * B) *
          Sfun t (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w)
        = (Complex.exp (-w / 24 + (Real.pi : ℂ) ^ 2 / (24 * w)) * Complex.exp ((n : ℂ) * w)) *
            B * Sfun t (Complex.exp (-w)) := by ring
      _ = (((Real.exp (Real.pi ^ 2 / (12 * x) - Real.pi ^ 2 * θ ^ 2 / (24 * x ^ 3)) : ℝ) : ℂ) * A) *
            B * Sfun t (Complex.exp (-w)) := by rw [hexp_comb]
      _ = _ := by
          dsimp only [C]
          have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
          rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
              Complex.ofReal_ofNat]
          field_simp [h2x_ne, hxC]
  have hG0_fact : (((limitConst t / (2 * x)) *
        Real.exp (Real.pi ^ 2 / (12 * x) - Real.pi ^ 2 * θ ^ 2 / (24 * x ^ 3)) : ℝ) : ℂ) =
      (((1 / (2 * x)) *
        Real.exp (Real.pi ^ 2 / (12 * x) - Real.pi ^ 2 * θ ^ 2 / (24 * x ^ 3)) : ℝ) : ℂ) *
        (limitConst t : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; ring
  rw [hG_fact, hG0_fact, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hA_sub : ‖A - 1‖ ≤ 6 * (1 + K ^ 3) * Real.sqrt x :=
    main_arc_A_bound hK1 hx0 hx_half hK3_sqx hn_eq hθ_δ
  obtain ⟨hB_exp, hB_norm⟩ := Fprod_inv_bound hCF_nn hCF hx0 hx_half hθ_x
  have hB_sub : ‖B - 1‖ ≤ C_F * Real.sqrt x := by
    have hexp_sqx : Real.exp (-Real.pi ^ 2 / (2 * x)) ≤ Real.sqrt x := by
      have h1e : 1 + Real.pi ^ 2 / (2 * x) ≤ Real.exp (Real.pi ^ 2 / (2 * x)) := by
        linarith [Real.add_one_le_exp (Real.pi ^ 2 / (2 * x))]
      have h2 : Real.exp (-Real.pi ^ 2 / (2 * x)) ≤ 2 * x / Real.pi ^ 2 := by
        have hinv : Real.exp (-Real.pi ^ 2 / (2 * x)) ≤ (Real.pi ^ 2 / (2 * x))⁻¹ := by
          rw [show -Real.pi ^ 2 / (2 * x) = -(Real.pi ^ 2 / (2 * x)) by ring, Real.exp_neg]
          exact inv_anti₀ (by positivity) (by linarith)
        simpa [inv_div] using hinv
      have hpi2 : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have h2pi : 2 * x / Real.pi ^ 2 ≤ x := by
        rw [div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]; nlinarith
      linarith
    exact hB_exp.trans (mul_le_mul_of_nonneg_left hexp_sqx hCF_nn)
  have hC_sub : ‖C - (limitConst t : ℂ)‖ ≤ C_Serr * Real.sqrt x :=
    main_arc_C_bound hK1 hx0 hx_half hK3_sqx hθ_δ
  have hC_norm : ‖C‖ ≤ limitConst t + C_Serr := by
    have htri : ‖C‖ ≤ ‖C - (limitConst t : ℂ)‖ + ‖(limitConst t : ℂ)‖ := by
      calc ‖C‖ = ‖(C - (limitConst t : ℂ)) + (limitConst t : ℂ)‖ := by ring_nf
        _ ≤ ‖C - (limitConst t : ℂ)‖ + ‖(limitConst t : ℂ)‖ := norm_add_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL_nn] at htri
    have hCS_le : C_Serr * Real.sqrt x ≤ C_Serr := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq1 hCSerr_nn
    linarith only [htri, hC_sub, hCS_le]
  have hdecomp : A * B * C - (limitConst t : ℂ) =
      (A - 1) * B * C + (B - 1) * C + (C - (limitConst t : ℂ)) := by ring
  rw [hdecomp]
  have h1_le_K3 : (1 : ℝ) ≤ 1 + K ^ 3 := by
    have hK3_nn : (0 : ℝ) ≤ K ^ 3 := pow_nonneg (by linarith only [hK1]) 3
    linarith only [hK3_nn]
  have hB_norm' : ‖B‖ ≤ 1 + C_F := hB_norm
  have h1K3_nn : (0 : ℝ) ≤ 1 + K ^ 3 := by linarith only [h1_le_K3]
  have h1CF_nn : (0 : ℝ) ≤ 1 + C_F := by linarith only [hCF_nn]
  calc ‖(A - 1) * B * C + (B - 1) * C + (C - (limitConst t : ℂ))‖
      ≤ ‖(A - 1) * B * C‖ + ‖(B - 1) * C‖ + ‖C - (limitConst t : ℂ)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (6 * (1 + K ^ 3) * Real.sqrt x) * (1 + C_F) * (limitConst t + C_Serr) +
          (C_F * Real.sqrt x) * (limitConst t + C_Serr) + C_Serr * Real.sqrt x := by
        refine add_le_add (add_le_add ?_ ?_) hC_sub
        · rw [norm_mul, norm_mul]
          have hA_rhs_nn : 0 ≤ 6 * (1 + K ^ 3) * Real.sqrt x :=
            mul_nonneg (mul_nonneg (by norm_num) h1K3_nn) hsqx_pos.le
          have hAB_rhs_nn : 0 ≤ 6 * (1 + K ^ 3) * Real.sqrt x * (1 + C_F) :=
            mul_nonneg hA_rhs_nn h1CF_nn
          exact mul_le_mul (mul_le_mul hA_sub hB_norm' (norm_nonneg _) hA_rhs_nn)
            hC_norm (norm_nonneg _) hAB_rhs_nn
        · rw [norm_mul]
          exact mul_le_mul hB_sub hC_norm (norm_nonneg _) (mul_nonneg hCF_nn hsqx_pos.le)
    _ = C_main * Real.sqrt x := by dsimp only [C_main]; ring
    _ ≤ C_main * (1 + K ^ 3) * Real.sqrt x := by
        have hCm_nn : 0 ≤ C_main := by
          dsimp only [C_main]
          have h1 : 0 ≤ 6 * (1 + K ^ 3) * (1 + C_F) * (limitConst t + C_Serr) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1K3_nn) h1CF_nn)
              (add_nonneg hL_nn hCSerr_nn)
          have h2 : 0 ≤ C_F * (limitConst t + C_Serr) :=
            mul_nonneg hCF_nn (add_nonneg hL_nn hCSerr_nn)
          linarith only [h1, h2, hCSerr_nn]
        have h1 : C_main * 1 ≤ C_main * (1 + K ^ 3) := mul_le_mul_of_nonneg_left h1_le_K3 hCm_nn
        rw [mul_one] at h1
        exact mul_le_mul_of_nonneg_right h1 hsqx_pos.le

lemma main_arc_estimate {t n : ℕ} (ht : 2 ≤ t) {C_F K x : ℝ}
    (hCF_nn : 0 ≤ C_F) (hCF : ∀ q : ℂ, ‖q‖ ≤ 1 / 2 → ‖Fprod q - 1‖ ≤ C_F * ‖q‖)
    (hK1 : 1 ≤ K) (hx0 : 0 < x) (hx_half : x ≤ 1 / 2)
    (hK3_sqx : (1 + K ^ 3) * Real.sqrt x ≤ 1 / 2)
    (hn_eq : (n : ℝ) = Real.pi ^ 2 / (24 * x ^ 2))
    (hM_eq : (Real.sqrt x * Real.sqrt (24 / Real.pi) / (4 * Real.pi)) *
      Real.exp (Real.pi ^ 2 / (12 * x)) = Mterm n) :
    let δ : ℝ := K * (x * Real.sqrt x)
    let C_diff : ℝ := (t : ℝ) ^ 2 * (2 : ℝ) ^ (2 * t + 2) * Real.exp ((t : ℝ) / 2)
    let C_R : ℝ := (t : ℝ) * (2 : ℝ) ^ t * (3 * (t : ℝ) + 2)
    let C_Serr : ℝ := 2 * C_diff * ((t : ℝ) + 4 * K) + 2 * C_R
    let C_main : ℝ := 6 * (1 + K ^ 3) * (1 + C_F) * (limitConst t + C_Serr) +
      C_F * (limitConst t + C_Serr) + C_Serr
    let I_main : ℝ := limitConst t * Mterm n *
      (Real.sqrt (Real.pi / 24) * ∫ u in (-K)..K, Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2))
    ‖(1 / (2 * Real.pi : ℂ)) * (∫ θ in (-δ)..δ, cauchyIntegrand t n x θ) - (I_main : ℂ)‖ ≤
      C_main * (1 + K ^ 3) * Real.sqrt x * Mterm n := by
  intro δ C_diff C_R C_Serr C_main I_main
  have hL_nn : 0 ≤ limitConst t := limitConst_nonneg t
  have hCmain_nn : 0 ≤ C_main := by dsimp only [C_main, C_Serr, C_diff, C_R]; positivity
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hc_pos : 0 < x * Real.sqrt x := by positivity
  have hG_int : IntervalIntegrable (cauchyIntegrand t n x) volume (-δ) δ :=
    (continuous_cauchy_integrand t n ht hx0).intervalIntegrable _ _
  let G0 : ℝ → ℂ := fun θ =>
    (((limitConst t / (2 * x)) *
      Real.exp (Real.pi ^ 2 / (12 * x) - Real.pi ^ 2 * θ ^ 2 / (24 * x ^ 3)) : ℝ) : ℂ)
  have hG0_int : IntervalIntegrable G0 volume (-δ) δ :=
    (Continuous.intervalIntegrable (by dsimp only [G0]; fun_prop) _ _)
  have hgauss_sub : (∫ θ in (-δ)..δ, Real.exp (-(Real.pi ^ 2 / (24 * x ^ 3)) * θ ^ 2)) =
      (x * Real.sqrt x) * ∫ u in (-K)..K, Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2) := by
    have h1 := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ => Real.exp (-(Real.pi ^ 2 / (24 * x ^ 3)) * θ ^ 2))
      (a := -K) (b := K) (c := x * Real.sqrt x) hc_pos.ne'
    rw [show (x * Real.sqrt x) * (-K) = -δ by dsimp only [δ]; ring,
        show (x * Real.sqrt x) * K = δ by dsimp only [δ]; ring, smul_eq_mul] at h1
    have harg : ∀ u : ℝ, -(Real.pi ^ 2 / (24 * x ^ 3)) * ((x * Real.sqrt x) * u) ^ 2 =
        -(Real.pi ^ 2 / 24) * u ^ 2 := fun u => by
      rw [mul_pow, mul_pow, Real.sq_sqrt hx0.le]; field_simp [hx0.ne']
    simp_rw [harg] at h1
    have h2 := congrArg (fun z => (x * Real.sqrt x) * z) h1
    rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at h2
    exact h2.symm
  have hG0_val : (1 / (2 * Real.pi : ℂ)) * (∫ θ in (-δ)..δ, G0 θ) = (I_main : ℂ) := by
    have hcast_int : (∫ θ in (-δ)..δ, G0 θ) =
        (((limitConst t / (2 * x)) * Real.exp (Real.pi ^ 2 / (12 * x)) *
          ∫ θ in (-δ)..δ, Real.exp (-(Real.pi ^ 2 / (24 * x ^ 3)) * θ ^ 2) : ℝ) : ℂ) := by
      dsimp only [G0]
      rw [intervalIntegral.integral_ofReal]
      congr 1
      have hrew : ∀ θ : ℝ, (limitConst t / (2 * x)) *
          Real.exp (Real.pi ^ 2 / (12 * x) - Real.pi ^ 2 * θ ^ 2 / (24 * x ^ 3)) =
          ((limitConst t / (2 * x)) * Real.exp (Real.pi ^ 2 / (12 * x))) *
            Real.exp (-(Real.pi ^ 2 / (24 * x ^ 3)) * θ ^ 2) := fun θ => by
        rw [sub_eq_add_neg, Real.exp_add,
            show -(Real.pi ^ 2 * θ ^ 2 / (24 * x ^ 3)) = -(Real.pi ^ 2 / (24 * x ^ 3)) * θ ^ 2 by ring]
        ring
      simp_rw [hrew, intervalIntegral.integral_const_mul]
    rw [hcast_int, hgauss_sub,
        show (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul]
    congr 1
    dsimp only [I_main]
    rw [← hM_eq]
    have hsq_prod : Real.sqrt (24 / Real.pi) * Real.sqrt (Real.pi / 24) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have : 24 / Real.pi * (Real.pi / 24) = 1 := by field_simp [Real.pi_pos.ne']
      rw [this, Real.sqrt_one]
    have hkey : (1 / (2 * Real.pi)) * (limitConst t / (2 * x) * Real.exp (Real.pi ^ 2 / (12 * x)) *
        ((x * Real.sqrt x) * ∫ u in (-K)..K, Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2))) =
        limitConst t * (Real.sqrt x / (4 * Real.pi) * Real.exp (Real.pi ^ 2 / (12 * x))) *
          ∫ u in (-K)..K, Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2) := by
      field_simp [Real.pi_pos.ne', hx0.ne']
      ring
    rw [hkey]
    calc limitConst t * (Real.sqrt x / (4 * Real.pi) * Real.exp (Real.pi ^ 2 / (12 * x))) *
          ∫ u in (-K)..K, Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2)
        = limitConst t * (Real.sqrt x * (Real.sqrt (24 / Real.pi) * Real.sqrt (Real.pi / 24)) /
            (4 * Real.pi) * Real.exp (Real.pi ^ 2 / (12 * x))) *
          ∫ u in (-K)..K, Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2) := by rw [hsq_prod, mul_one]
      _ = _ := by ring
  rw [← hG0_val, ← mul_sub, ← intervalIntegral.integral_sub hG_int hG0_int, norm_mul,
      show ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) by
        rw [norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]]
  have hle_int : ‖∫ θ in (-δ)..δ, (cauchyIntegrand t n x θ - G0 θ)‖ ≤
      ∫ θ in (-δ)..δ, (1 / (2 * x)) *
        Real.exp (Real.pi ^ 2 / (12 * x) - Real.pi ^ 2 * θ ^ 2 / (24 * x ^ 3)) *
        (C_main * (1 + K ^ 3) * Real.sqrt x) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun θ => cauchyIntegrand t n x θ - G0 θ) (by linarith : -δ ≤ δ)
    refine h1.trans (intervalIntegral.integral_mono_on (by linarith : -δ ≤ δ)
      (hG_int.sub hG0_int).norm
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ hθ =>
        main_arc_pointwise ht hCF_nn hCF hK1 hx0 hx_half hK3_sqx hn_eq (abs_le.mpr hθ))
  have hgauss_int : Integrable (fun u : ℝ => Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have hgauss_val : (∫ u : ℝ, Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2)) =
      Real.sqrt (24 / Real.pi) := by
    rw [integral_gaussian (Real.pi ^ 2 / 24)]
    congr 1; field_simp [Real.pi_pos.ne']
  have hgauss_le : (∫ θ in (-δ)..δ, Real.exp (-(Real.pi ^ 2 / (24 * x ^ 3)) * θ ^ 2)) ≤
      (x * Real.sqrt x) * Real.sqrt (24 / Real.pi) := by
    rw [hgauss_sub]
    refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    rw [← hgauss_val, intervalIntegral.integral_of_le (by linarith : -K ≤ K)]
    exact MeasureTheory.setIntegral_le_integral hgauss_int
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have hrew : ∀ θ : ℝ, (1 / (2 * x)) *
      Real.exp (Real.pi ^ 2 / (12 * x) - Real.pi ^ 2 * θ ^ 2 / (24 * x ^ 3)) *
      (C_main * (1 + K ^ 3) * Real.sqrt x) =
      ((1 / (2 * x)) * Real.exp (Real.pi ^ 2 / (12 * x)) *
        (C_main * (1 + K ^ 3) * Real.sqrt x)) *
        Real.exp (-(Real.pi ^ 2 / (24 * x ^ 3)) * θ ^ 2) := fun θ => by
    rw [sub_eq_add_neg, Real.exp_add,
        show -(Real.pi ^ 2 * θ ^ 2 / (24 * x ^ 3)) = -(Real.pi ^ 2 / (24 * x ^ 3)) * θ ^ 2 by ring]
    ring
  calc (1 / (2 * Real.pi)) * ‖∫ θ in (-δ)..δ, (cauchyIntegrand t n x θ - G0 θ)‖
      ≤ (1 / (2 * Real.pi)) * (∫ θ in (-δ)..δ, (1 / (2 * x)) *
          Real.exp (Real.pi ^ 2 / (12 * x) - Real.pi ^ 2 * θ ^ 2 / (24 * x ^ 3)) *
          (C_main * (1 + K ^ 3) * Real.sqrt x)) :=
        mul_le_mul_of_nonneg_left hle_int (by positivity)
    _ = (1 / (2 * Real.pi)) * (((1 / (2 * x)) * Real.exp (Real.pi ^ 2 / (12 * x)) *
          (C_main * (1 + K ^ 3) * Real.sqrt x)) *
          ∫ θ in (-δ)..δ, Real.exp (-(Real.pi ^ 2 / (24 * x ^ 3)) * θ ^ 2)) := by
        simp_rw [hrew, intervalIntegral.integral_const_mul]
    _ ≤ (1 / (2 * Real.pi)) * (((1 / (2 * x)) * Real.exp (Real.pi ^ 2 / (12 * x)) *
          (C_main * (1 + K ^ 3) * Real.sqrt x)) *
          ((x * Real.sqrt x) * Real.sqrt (24 / Real.pi))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgauss_le (by positivity))
          (by positivity)
    _ = C_main * (1 + K ^ 3) * Real.sqrt x *
          ((Real.sqrt x * Real.sqrt (24 / Real.pi) / (4 * Real.pi)) *
            Real.exp (Real.pi ^ 2 / (12 * x))) := by
        field_simp [Real.pi_pos.ne', hx0.ne']
        ring
    _ = C_main * (1 + K ^ 3) * Real.sqrt x * Mterm n := by rw [hM_eq]

lemma mid_arc_estimates {t n : ℕ} (ht : 2 ≤ t) {C_F K x : ℝ}
    (hCF_nn : 0 ≤ C_F) (hCF : ∀ q : ℂ, ‖q‖ ≤ 1 / 2 → ‖Fprod q - 1‖ ≤ C_F * ‖q‖)
    (hK1 : 1 ≤ K) (hx0 : 0 < x) (hx_half : x ≤ 1 / 2)
    (hKsqx_le : K * Real.sqrt x ≤ 1 / 2)
    (hn_eq : (n : ℝ) = Real.pi ^ 2 / (24 * x ^ 2))
    (hM_eq : (Real.sqrt x * Real.sqrt (24 / Real.pi) / (4 * Real.pi)) *
      Real.exp (Real.pi ^ 2 / (12 * x)) = Mterm n) :
    let δ : ℝ := K * (x * Real.sqrt x)
    let C_S : ℝ := (t : ℝ) * (2 : ℝ) ^ (2 * t)
    let C_mid : ℝ := (1 + C_F) * C_S * (48 / Real.pi ^ 2) * (Real.sqrt (Real.pi / 24) * 2)
    (1 / (2 * Real.pi)) * ‖∫ θ in δ..x, cauchyIntegrand t n x θ‖ ≤
      C_mid * Real.exp (-(Real.pi ^ 2 / 48) * K ^ 2) * Mterm n ∧
    (1 / (2 * Real.pi)) * ‖∫ θ in (-x)..(-δ), cauchyIntegrand t n x θ‖ ≤
      C_mid * Real.exp (-(Real.pi ^ 2 / 48) * K ^ 2) * Mterm n := by
  intro δ C_S C_mid
  have hK_pos : 0 < K := by linarith
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hc_pos : 0 < x * Real.sqrt x := by positivity
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le_x : δ ≤ x := by dsimp only [δ]; nlinarith
  have hG_int : ∀ a b : ℝ, IntervalIntegrable (cauchyIntegrand t n x) volume a b := fun a b =>
    (continuous_cauchy_integrand t n ht hx0).intervalIntegrable a b
  have hmid_pt : ∀ θ : ℝ, |θ| ≤ x →
      ‖cauchyIntegrand t n x θ‖ ≤ (1 + C_F) * (C_S / x) * Real.exp (Real.pi ^ 2 / (12 * x)) *
        Real.exp (-(Real.pi ^ 2 / (48 * x ^ 3)) * θ ^ 2) := by
    intro θ hθ
    set w : ℂ := (x : ℂ) - Complex.I * (θ : ℂ)
    have hw_re : 0 < w.re := by dsimp only [w]; simp [hx0]
    have hq_lt : ‖Complex.exp (-w)‖ < 1 := by
      rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_lt_one_iff.mpr (by linarith)
    unfold cauchyIntegrand
    rw [Bfun_eq_Fprod_mul_Sfun t ht hq_lt, Fprod_modular hw_re]
    have hB_le : ‖Fprod (Complex.exp (-((Real.pi : ℂ) ^ 2 / w)))‖ ≤ 1 + C_F :=
      (Fprod_inv_bound hCF_nn hCF hx0 hx_half hθ).2
    have hS_le : ‖Sfun t (Complex.exp (-w))‖ ≤ C_S / x := norm_Sfun_stolz_le t hx0 hx_half hθ
    have hexp_norm : ‖Complex.exp (-w / 24 + (Real.pi : ℂ) ^ 2 / (24 * w)) * Complex.exp ((n : ℂ) * w)‖ ≤
        Real.exp (Real.pi ^ 2 / (12 * x)) * Real.exp (-(Real.pi ^ 2 / (48 * x ^ 3)) * θ ^ 2) := by
      rw [← Complex.exp_add, Complex.norm_exp, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hw_ns : Complex.normSq w = x ^ 2 + θ ^ 2 := by
        dsimp only [w]; rw [Complex.normSq_apply]; simp [sq]
      have hre : (-w / 24 + (Real.pi : ℂ) ^ 2 / (24 * w) + (n : ℂ) * w).re =
          -x / 24 + Real.pi ^ 2 * x / (24 * (x ^ 2 + θ ^ 2)) + (n : ℝ) * x := by
        have h1 : (-w / 24).re = -x / 24 := by dsimp only [w]; simp
        have h2 : ((Real.pi : ℂ) ^ 2 / (24 * w)).re = Real.pi ^ 2 * x / (24 * (x ^ 2 + θ ^ 2)) := by
          rw [show (Real.pi : ℂ) ^ 2 / (24 * w) = ((Real.pi ^ 2 / 24 : ℝ) : ℂ) * w⁻¹ by
                push_cast; field_simp,
              Complex.re_ofReal_mul, Complex.inv_re, hw_ns]
          dsimp only [w]; simp; field_simp
        have h3 : ((n : ℂ) * w).re = (n : ℝ) * x := by
          rw [show (n : ℂ) = ((n : ℝ) : ℂ) by rfl, Complex.re_ofReal_mul]
          dsimp only [w]; simp
        rw [Complex.add_re, Complex.add_re, h1, h2, h3]
      rw [hre, hn_eq]
      have hθ2 : x ^ 2 + θ ^ 2 ≤ 2 * x ^ 2 := by nlinarith [abs_le.mp hθ]
      have hdiff : Real.pi ^ 2 / (24 * x) - Real.pi ^ 2 * x / (24 * (x ^ 2 + θ ^ 2)) =
          Real.pi ^ 2 * θ ^ 2 / (24 * x * (x ^ 2 + θ ^ 2)) := by
        field_simp [hx0.ne', (by positivity : x ^ 2 + θ ^ 2 ≠ 0)]; ring
      have hlb : Real.pi ^ 2 / (48 * x ^ 3) * θ ^ 2 ≤
          Real.pi ^ 2 * θ ^ 2 / (24 * x * (x ^ 2 + θ ^ 2)) := by
        rw [show Real.pi ^ 2 / (48 * x ^ 3) * θ ^ 2 = Real.pi ^ 2 * θ ^ 2 / (48 * x ^ 3) by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      have hnx : Real.pi ^ 2 / (24 * x ^ 2) * x = Real.pi ^ 2 / (24 * x) := by
        field_simp [hx0.ne']
      have h12 : Real.pi ^ 2 / (12 * x) = Real.pi ^ 2 / (24 * x) + Real.pi ^ 2 / (24 * x) := by ring
      have hneg48 : -(Real.pi ^ 2 / (48 * x ^ 3)) * θ ^ 2 = -(Real.pi ^ 2 / (48 * x ^ 3) * θ ^ 2) := by ring
      rw [hnx, h12, hneg48]; linarith
    have hreord : Complex.exp (-w / 24 + (Real.pi : ℂ) ^ 2 / (24 * w)) *
        Fprod (Complex.exp (-((Real.pi : ℂ) ^ 2 / w))) * Sfun t (Complex.exp (-w)) *
        Complex.exp ((n : ℂ) * w) =
        (Complex.exp (-w / 24 + (Real.pi : ℂ) ^ 2 / (24 * w)) * Complex.exp ((n : ℂ) * w)) *
        Fprod (Complex.exp (-((Real.pi : ℂ) ^ 2 / w))) * Sfun t (Complex.exp (-w)) := by ring
    rw [hreord, norm_mul, norm_mul]
    calc _ ≤ (Real.exp (Real.pi ^ 2 / (12 * x)) * Real.exp (-(Real.pi ^ 2 / (48 * x ^ 3)) * θ ^ 2)) *
          (1 + C_F) * (C_S / x) :=
          mul_le_mul (mul_le_mul hexp_norm hB_le (norm_nonneg _) (by positivity))
            hS_le (norm_nonneg _) (by positivity)
      _ = (1 + C_F) * (C_S / x) * Real.exp (Real.pi ^ 2 / (12 * x)) *
            Real.exp (-(Real.pi ^ 2 / (48 * x ^ 3)) * θ ^ 2) := by ring
  have htail_pos : (∫ θ in δ..x, Real.exp (-(Real.pi ^ 2 / (48 * x ^ 3)) * θ ^ 2)) ≤
      (x * Real.sqrt x) * ((48 / Real.pi ^ 2) * Real.exp (-(Real.pi ^ 2 / 48) * K ^ 2)) := by
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ => Real.exp (-(Real.pi ^ 2 / (48 * x ^ 3)) * θ ^ 2))
      (a := K) (b := 1 / Real.sqrt x) (c := x * Real.sqrt x) hc_pos.ne'
    have ha : (x * Real.sqrt x) * K = δ := by dsimp only [δ]; ring
    have hb : (x * Real.sqrt x) * (1 / Real.sqrt x) = x := by field_simp [hsqx_pos.ne']
    rw [ha, hb, smul_eq_mul] at hsub
    have harg : ∀ u : ℝ, -(Real.pi ^ 2 / (48 * x ^ 3)) * ((x * Real.sqrt x) * u) ^ 2 =
        -(Real.pi ^ 2 / 48) * u ^ 2 := fun u => by
      rw [mul_pow, mul_pow, Real.sq_sqrt hx0.le]; field_simp [hx0.ne']
    simp_rw [harg] at hsub
    have h2 := congrArg (fun z => (x * Real.sqrt x) * z) hsub
    rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at h2
    rw [← h2]
    have hKb : K ≤ 1 / Real.sqrt x := by rw [le_div_iff₀ hsqx_pos]; linarith
    have hKdiv : Real.exp (-(Real.pi ^ 2 / 48) * K ^ 2) / ((Real.pi ^ 2 / 48) * K) ≤
        (48 / Real.pi ^ 2) * Real.exp (-(Real.pi ^ 2 / 48) * K ^ 2) := by
      rw [show (48 / Real.pi ^ 2) * Real.exp (-(Real.pi ^ 2 / 48) * K ^ 2) =
            Real.exp (-(Real.pi ^ 2 / 48) * K ^ 2) / (Real.pi ^ 2 / 48) by
            field_simp [Real.pi_pos.ne']]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by nlinarith)
    exact mul_le_mul_of_nonneg_left
      ((gaussian_tail_bound (by positivity) hK_pos hKb).trans hKdiv) hc_pos.le
  have hsq_prod : Real.sqrt (24 / Real.pi) * Real.sqrt (Real.pi / 24) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have : 24 / Real.pi * (Real.pi / 24) = 1 := by field_simp [Real.pi_pos.ne']
    rw [this, Real.sqrt_one]
  have hfinal_alg :
      (1 / (2 * Real.pi)) * ((1 + C_F) * (C_S / x) * Real.exp (Real.pi ^ 2 / (12 * x)) *
        ((x * Real.sqrt x) * ((48 / Real.pi ^ 2) * Real.exp (-(Real.pi ^ 2 / 48) * K ^ 2)))) =
      C_mid * Real.exp (-(Real.pi ^ 2 / 48) * K ^ 2) * Mterm n := by
    rw [← hM_eq]
    dsimp only [C_mid]
    calc (1 / (2 * Real.pi)) * ((1 + C_F) * (C_S / x) * Real.exp (Real.pi ^ 2 / (12 * x)) *
            ((x * Real.sqrt x) * ((48 / Real.pi ^ 2) * Real.exp (-(Real.pi ^ 2 / 48) * K ^ 2))))
        = (1 + C_F) * C_S * (48 / Real.pi ^ 2) * 2 * Real.exp (-(Real.pi ^ 2 / 48) * K ^ 2) *
            ((Real.sqrt x * 1 / (4 * Real.pi)) * Real.exp (Real.pi ^ 2 / (12 * x))) := by
          field_simp [Real.pi_pos.ne', hx0.ne']; ring
      _ = (1 + C_F) * C_S * (48 / Real.pi ^ 2) * 2 * Real.exp (-(Real.pi ^ 2 / 48) * K ^ 2) *
            ((Real.sqrt x * (Real.sqrt (24 / Real.pi) * Real.sqrt (Real.pi / 24)) /
              (4 * Real.pi)) * Real.exp (Real.pi ^ 2 / (12 * x))) := by rw [hsq_prod]
      _ = _ := by ring
  constructor
  · have h1 := (intervalIntegral.norm_integral_le_integral_norm (μ := volume) hδ_le_x).trans
      (intervalIntegral.integral_mono_on hδ_le_x (hG_int δ x).norm
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun θ hθ => hmid_pt θ (abs_le.mpr ⟨by linarith [hθ.1, hδ_pos], hθ.2⟩))
    rw [intervalIntegral.integral_const_mul] at h1
    rw [← hfinal_alg]
    exact mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left htail_pos (by positivity))) (by positivity)
  · have h1 := (intervalIntegral.norm_integral_le_integral_norm (μ := volume) (by linarith : -x ≤ -δ)).trans
      (intervalIntegral.integral_mono_on (by linarith : -x ≤ -δ) (hG_int (-x) (-δ)).norm
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun θ hθ => hmid_pt θ (abs_le.mpr ⟨hθ.1, by linarith [hθ.2, hδ_pos]⟩))
    rw [intervalIntegral.integral_const_mul] at h1
    have hsym : (∫ θ in (-x)..(-δ), Real.exp (-(Real.pi ^ 2 / (48 * x ^ 3)) * θ ^ 2)) =
        ∫ θ in δ..x, Real.exp (-(Real.pi ^ 2 / (48 * x ^ 3)) * θ ^ 2) := by
      have := intervalIntegral.integral_comp_neg
        (f := fun θ : ℝ => Real.exp (-(Real.pi ^ 2 / (48 * x ^ 3)) * θ ^ 2)) (a := δ) (b := x)
      simpa [neg_sq] using this.symm
    rw [hsym] at h1
    rw [← hfinal_alg]
    exact mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left htail_pos (by positivity))) (by positivity)

lemma outer_arc_estimates {t n : ℕ} (ht : 2 ≤ t) {C_F x : ℝ}
    (hCF_nn : 0 ≤ C_F) (hCF : ∀ q : ℂ, ‖q‖ ≤ 1 / 2 → ‖Fprod q - 1‖ ≤ C_F * ‖q‖)
    (hx0 : 0 < x) (hx_half : x ≤ 1 / 2)
    (hn_eq : (n : ℝ) = Real.pi ^ 2 / (24 * x ^ 2))
    (hM_eq : (Real.sqrt x * Real.sqrt (24 / Real.pi) / (4 * Real.pi)) *
      Real.exp (Real.pi ^ 2 / (12 * x)) = Mterm n) :
    let C_out : ℝ := (t : ℝ) * (2 : ℝ) ^ t * Real.exp ((t : ℝ) / 2) * (1 + C_F) *
      (2 * Real.pi * Real.sqrt (Real.pi / 24))
    (1 / (2 * Real.pi)) * ‖∫ θ in x..Real.pi, cauchyIntegrand t n x θ‖ ≤
      C_out * (1 / (x * Real.sqrt x)) * Real.exp (-1 / (192 * x)) * Mterm n ∧
    (1 / (2 * Real.pi)) * ‖∫ θ in (-Real.pi)..(-x), cauchyIntegrand t n x θ‖ ≤
      C_out * (1 / (x * Real.sqrt x)) * Real.exp (-1 / (192 * x)) * Mterm n := by
  intro C_out
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hx_le_pi : x ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hG_int : ∀ a b : ℝ, IntervalIntegrable (cauchyIntegrand t n x) volume a b := fun a b =>
    (continuous_cauchy_integrand t n ht hx0).intervalIntegrable a b
  have hFreal_le : FprodR (Real.exp (-x)) ≤ (1 + C_F) * Real.exp (Real.pi ^ 2 / (24 * x)) := by
    have hr0 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
    have hr1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hre : FprodR (Real.exp (-x)) = (Fprod (Complex.exp (-(x : ℂ)))).re := by
      have h1 := FprodR_eq_Fprod_re hr0 hr1
      rw [Complex.ofReal_exp, Complex.ofReal_neg] at h1
      have := congrArg Complex.re h1
      simpa using this
    rw [hre]
    refine (Complex.re_le_norm _).trans ?_
    have hw_re : 0 < (x : ℂ).re := by simp [hx0]
    rw [Fprod_modular hw_re, norm_mul, Complex.norm_exp]
    have hre_e : (-(x : ℂ) / 24 + (Real.pi : ℂ) ^ 2 / (24 * (x : ℂ))).re ≤ Real.pi ^ 2 / (24 * x) := by
      have h1 : (-(x : ℂ) / 24 + (Real.pi : ℂ) ^ 2 / (24 * (x : ℂ))) =
          ((-x / 24 + Real.pi ^ 2 / (24 * x) : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.ofReal_re]; linarith
    have hB_le : ‖Fprod (Complex.exp (-((Real.pi : ℂ) ^ 2 / (x : ℂ))))‖ ≤ 1 + C_F := by
      have h1 := (Fprod_inv_bound hCF_nn hCF hx0 hx_half (θ := 0) (by simp [hx0.le])).2
      simpa using h1
    calc Real.exp (-(x : ℂ) / 24 + (Real.pi : ℂ) ^ 2 / (24 * (x : ℂ))).re *
          ‖Fprod (Complex.exp (-((Real.pi : ℂ) ^ 2 / (x : ℂ))))‖
        ≤ Real.exp (Real.pi ^ 2 / (24 * x)) * (1 + C_F) :=
          mul_le_mul (Real.exp_le_exp.mpr hre_e) hB_le (norm_nonneg _) (Real.exp_pos _).le
      _ = (1 + C_F) * Real.exp (Real.pi ^ 2 / (24 * x)) := mul_comm _ _
  have hout_pt : ∀ θ : ℝ, x ≤ |θ| → |θ| ≤ Real.pi →
      ‖cauchyIntegrand t n x θ‖ ≤
        ((t : ℝ) * (2 : ℝ) ^ t * Real.exp ((t : ℝ) / 2) * (1 + C_F) / x) *
          Real.exp (Real.pi ^ 2 / (12 * x)) * Real.exp (-1 / (192 * x)) := by
    intro θ hθ1 hθ2
    unfold cauchyIntegrand
    rw [norm_mul, Complex.norm_exp]
    have hre_n : ((n : ℂ) * ((x : ℂ) - Complex.I * (θ : ℂ))).re = Real.pi ^ 2 / (24 * x) := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by rfl, Complex.re_ofReal_mul]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero]
      rw [hn_eq]; field_simp [hx0.ne']
    rw [hre_n]
    have hB := norm_Bfun_minor_le t ht hx0 hx_half hθ1 hθ2
    calc ‖Bfun t (Complex.exp (-((x : ℂ) - Complex.I * (θ : ℂ))))‖ * Real.exp (Real.pi ^ 2 / (24 * x))
        ≤ (((t : ℝ) * (2 : ℝ) ^ t * Real.exp ((t : ℝ) / 2) / x) *
            ((1 + C_F) * Real.exp (Real.pi ^ 2 / (24 * x))) * Real.exp (-1 / (192 * x))) *
            Real.exp (Real.pi ^ 2 / (24 * x)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact hB.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hFreal_le (by positivity)) (Real.exp_pos _).le)
      _ = ((t : ℝ) * (2 : ℝ) ^ t * Real.exp ((t : ℝ) / 2) * (1 + C_F) / x) *
            (Real.exp (Real.pi ^ 2 / (24 * x)) * Real.exp (Real.pi ^ 2 / (24 * x))) *
            Real.exp (-1 / (192 * x)) := by ring
      _ = ((t : ℝ) * (2 : ℝ) ^ t * Real.exp ((t : ℝ) / 2) * (1 + C_F) / x) *
            Real.exp (Real.pi ^ 2 / (12 * x)) * Real.exp (-1 / (192 * x)) := by
          rw [← Real.exp_add, show Real.pi ^ 2 / (24 * x) + Real.pi ^ 2 / (24 * x) =
            Real.pi ^ 2 / (12 * x) by ring]
  have hout_int_bound : ∀ a b : ℝ, a ≤ b → b - a ≤ Real.pi →
      (∀ θ ∈ Set.Icc a b, x ≤ |θ| ∧ |θ| ≤ Real.pi) →
      (1 / (2 * Real.pi)) * ‖∫ θ in a..b, cauchyIntegrand t n x θ‖ ≤
        C_out * (1 / (x * Real.sqrt x)) * Real.exp (-1 / (192 * x)) * Mterm n := by
    intro a b hab hlen hcond
    have h1 := (intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab).trans
      (intervalIntegral.integral_mono_on hab (hG_int a b).norm intervalIntegrable_const
        fun θ hθ => hout_pt θ (hcond θ hθ).1 (hcond θ hθ).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hsq_prod : Real.sqrt (24 / Real.pi) * Real.sqrt (Real.pi / 24) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have : 24 / Real.pi * (Real.pi / 24) = 1 := by field_simp [Real.pi_pos.ne']
      rw [this, Real.sqrt_one]
    calc (1 / (2 * Real.pi)) * ‖∫ θ in a..b, cauchyIntegrand t n x θ‖
        ≤ (1 / (2 * Real.pi)) * (Real.pi * (((t : ℝ) * (2 : ℝ) ^ t * Real.exp ((t : ℝ) / 2) *
            (1 + C_F) / x) * Real.exp (Real.pi ^ 2 / (12 * x)) * Real.exp (-1 / (192 * x)))) :=
          mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_right hlen (by positivity))) (by positivity)
      _ = ((t : ℝ) * (2 : ℝ) ^ t * Real.exp ((t : ℝ) / 2) * (1 + C_F) * (2 * Real.pi)) *
            (1 / (x * Real.sqrt x)) * Real.exp (-1 / (192 * x)) *
            ((Real.sqrt x * 1 / (4 * Real.pi)) * Real.exp (Real.pi ^ 2 / (12 * x))) := by
          field_simp [Real.pi_pos.ne', hx0.ne', hsqx_pos.ne']
          ring
      _ = ((t : ℝ) * (2 : ℝ) ^ t * Real.exp ((t : ℝ) / 2) * (1 + C_F) * (2 * Real.pi)) *
            (1 / (x * Real.sqrt x)) * Real.exp (-1 / (192 * x)) *
            ((Real.sqrt x * (Real.sqrt (24 / Real.pi) * Real.sqrt (Real.pi / 24)) /
              (4 * Real.pi)) * Real.exp (Real.pi ^ 2 / (12 * x))) := by rw [hsq_prod]
      _ = C_out * (1 / (x * Real.sqrt x)) * Real.exp (-1 / (192 * x)) * Mterm n := by
          rw [← hM_eq]; dsimp only [C_out]; ring
  refine ⟨hout_int_bound x Real.pi hx_le_pi (by linarith) fun θ hθ =>
      ⟨le_trans hθ.1 (le_abs_self θ), by rw [abs_of_pos (by linarith [hθ.1])]; exact hθ.2⟩,
    hout_int_bound (-Real.pi) (-x) (by linarith) (by linarith) fun θ hθ => ?_⟩
  have hθ_neg : θ < 0 := by linarith [hθ.2]
  rw [abs_of_neg hθ_neg]
  exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩

/-- Main theorem `OMA.R_arxiv_2303_16512_R1.H2`. -/
theorem main : OMA.R_arxiv_2303_16512_R1.H2 := by
  intro t ht
  change Filter.Tendsto (fun n : ℕ => (bStar t n : ℝ) / Mterm n) atTop (nhds (limitConst t))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C_F, hCF_nn, hCF⟩ := Fprod_sub_one_bound
  have hL_nn : 0 ≤ limitConst t := limitConst_nonneg t
  set C_S : ℝ := (t : ℝ) * (2 : ℝ) ^ (2 * t)
  set C_diff : ℝ := (t : ℝ) ^ 2 * (2 : ℝ) ^ (2 * t + 2) * Real.exp ((t : ℝ) / 2)
  set C_R : ℝ := (t : ℝ) * (2 : ℝ) ^ t * (3 * (t : ℝ) + 2)
  set C_mid : ℝ := (1 + C_F) * C_S * (48 / Real.pi ^ 2) * (Real.sqrt (Real.pi / 24) * 2)
  set C_out : ℝ := (t : ℝ) * (2 : ℝ) ^ t * Real.exp ((t : ℝ) / 2) * (1 + C_F) *
    (2 * Real.pi * Real.sqrt (Real.pi / 24))
  have hCout_nn : 0 ≤ C_out := by dsimp only [C_out]; positivity
  -- Step 1: Choose `K ≥ 1` so both the Gaussian tail and the intermediate-arc error are `< ε / 4`.
  have hgauss_int : Integrable (fun u : ℝ => Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have hgauss_val : (∫ u : ℝ, Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2)) =
      Real.sqrt (24 / Real.pi) := by
    rw [integral_gaussian (Real.pi ^ 2 / 24)]
    congr 1; field_simp [Real.pi_pos.ne']
  have htend_gauss : Tendsto (fun K : ℝ =>
      Real.sqrt (Real.pi / 24) * ∫ u in (-K)..K, Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2))
      atTop (nhds 1) := by
    have h1 : Tendsto (fun K : ℝ => ∫ u in (-K)..K, Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2))
        atTop (nhds (Real.sqrt (24 / Real.pi))) := by
      rw [← hgauss_val]
      exact intervalIntegral_tendsto_integral hgauss_int tendsto_neg_atTop_atBot tendsto_id
    have h2 := h1.const_mul (Real.sqrt (Real.pi / 24))
    have hprod1 : Real.sqrt (Real.pi / 24) * Real.sqrt (24 / Real.pi) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have : Real.pi / 24 * (24 / Real.pi) = 1 := by field_simp [Real.pi_pos.ne']
      rw [this, Real.sqrt_one]
    rwa [hprod1] at h2
  have htend_tail : Tendsto (fun K : ℝ =>
      limitConst t * |1 - Real.sqrt (Real.pi / 24) *
        ∫ u in (-K)..K, Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2)|) atTop (nhds 0) := by
    have h1 : Tendsto (fun K : ℝ => 1 - Real.sqrt (Real.pi / 24) *
        ∫ u in (-K)..K, Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2)) atTop (nhds 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub htend_gauss
    simpa using (continuous_abs.continuousAt.tendsto.comp h1).const_mul (limitConst t)
  have htend_mid : Tendsto (fun K : ℝ =>
      2 * C_mid * Real.exp (-(Real.pi ^ 2 / 48) * K ^ 2)) atTop (nhds 0) := by
    have hpow : Tendsto (fun K : ℝ => -(Real.pi ^ 2 / 48) * K ^ 2) atTop atBot := by
      have hsq : Tendsto (fun K : ℝ => K ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
      have hpos : (0 : ℝ) < Real.pi ^ 2 / 48 := by positivity
      have hneg := Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hpos hsq)
      simpa only [Function.comp_def, neg_mul] using hneg
    simpa using (Real.tendsto_exp_atBot.comp hpow).const_mul (2 * C_mid)
  obtain ⟨K, hK1, hK_tail, hK_mid⟩ :=
    ((Filter.eventually_ge_atTop (1 : ℝ)).and
      ((htend_tail.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))).and
       (htend_mid.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))))).exists
  -- Step 2: Choose `N` large enough for all asymptotic error bounds.
  set C_Serr : ℝ := 2 * C_diff * ((t : ℝ) + 4 * K) + 2 * C_R
  set C_main : ℝ := 6 * (1 + K ^ 3) * (1 + C_F) * (limitConst t + C_Serr) +
    C_F * (limitConst t + C_Serr) + C_Serr
  have hx_tend : Tendsto (fun n : ℕ => Real.pi / Real.sqrt (24 * (n : ℝ))) atTop (nhds 0) := by
    have h24 : Tendsto (fun n : ℕ => Real.sqrt (24 * (n : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 24) tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.div_atTop h24
  have hsqx_tend : Tendsto (fun n : ℕ => Real.sqrt (Real.pi / Real.sqrt (24 * (n : ℝ))))
      atTop (nhds 0) := by
    have h1 := Real.continuous_sqrt.continuousAt.tendsto.comp hx_tend
    simpa only [Function.comp_def, Real.sqrt_zero] using h1
  have hout_tend := outer_decay_tendsto_zero C_out hCout_nn
  have hev1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hev2 : ∀ᶠ n : ℕ in atTop, Real.pi / Real.sqrt (24 * (n : ℝ)) ≤ 1 / 2 :=
    hx_tend.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev3 : ∀ᶠ n : ℕ in atTop,
      (1 + K ^ 3) * Real.sqrt (Real.pi / Real.sqrt (24 * (n : ℝ))) ≤ 1 / 2 := by
    have h1 : Tendsto (fun n : ℕ => (1 + K ^ 3) * Real.sqrt (Real.pi / Real.sqrt (24 * (n : ℝ))))
        atTop (nhds 0) := by
      simpa only [mul_zero] using hsqx_tend.const_mul (1 + K ^ 3)
    exact h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev4 : ∀ᶠ n : ℕ in atTop,
      C_main * (1 + K ^ 3) * Real.sqrt (Real.pi / Real.sqrt (24 * (n : ℝ))) < ε / 4 := by
    have h1 : Tendsto (fun n : ℕ =>
        C_main * (1 + K ^ 3) * Real.sqrt (Real.pi / Real.sqrt (24 * (n : ℝ)))) atTop (nhds 0) := by
      simpa only [mul_zero] using hsqx_tend.const_mul (C_main * (1 + K ^ 3))
    exact h1.eventually (gt_mem_nhds (by linarith))
  have hev5 : ∀ᶠ n : ℕ in atTop,
      2 * C_out * (1 / ((Real.pi / Real.sqrt (24 * (n : ℝ))) *
        Real.sqrt (Real.pi / Real.sqrt (24 * (n : ℝ))))) *
        Real.exp (-1 / (192 * (Real.pi / Real.sqrt (24 * (n : ℝ))))) < ε / 4 :=
    hout_tend.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev1.and (hev2.and (hev3.and (hev4.and hev5))))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn1, hx_half, hK3_sqx, hmain_eps, hout_eps⟩ := hN n hn
  obtain ⟨hx0, hn_eq, _hexp_eq, hM_eq⟩ := saddle_identities hn1
  set x : ℝ := Real.pi / Real.sqrt (24 * (n : ℝ))
  have hMpos : 0 < Mterm n := Mterm_pos hn1
  have hKsqx_le : K * Real.sqrt x ≤ 1 / 2 := by
    have hK_le : K ≤ 1 + K ^ 3 := by
      have hK3 : K ≤ K ^ 3 := by nlinarith [sq_nonneg K]
      linarith
    nlinarith [Real.sqrt_nonneg x]
  set δ : ℝ := K * (x * Real.sqrt x)
  have hmain_bd := main_arc_estimate ht hCF_nn hCF hK1 hx0 hx_half hK3_sqx hn_eq hM_eq
  obtain ⟨hmid_pos, hmid_neg⟩ := mid_arc_estimates ht hCF_nn hCF hK1 hx0 hx_half hKsqx_le hn_eq hM_eq
  obtain ⟨hout_pos, hout_neg⟩ := outer_arc_estimates ht hCF_nn hCF hx0 hx_half hn_eq hM_eq
  -- Split `∫_{-π}^π` into the 5 subintervals and assemble!
  have hG_int : ∀ a b : ℝ, IntervalIntegrable (cauchyIntegrand t n x) volume a b := fun a b =>
    (continuous_cauchy_integrand t n ht hx0).intervalIntegrable a b
  have hsplit : (∫ θ in (-Real.pi)..Real.pi, cauchyIntegrand t n x θ) =
      (∫ θ in (-Real.pi)..(-x), cauchyIntegrand t n x θ) +
      (∫ θ in (-x)..(-δ), cauchyIntegrand t n x θ) +
      (∫ θ in (-δ)..δ, cauchyIntegrand t n x θ) +
      (∫ θ in δ..x, cauchyIntegrand t n x θ) +
      (∫ θ in x..Real.pi, cauchyIntegrand t n x θ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hG_int (-Real.pi) (-x)) (hG_int (-x) (-δ))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hG_int (-Real.pi) (-δ)) (hG_int (-δ) δ)
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hG_int (-Real.pi) δ) (hG_int δ x)
    have h4 := intervalIntegral.integral_add_adjacent_intervals (hG_int (-Real.pi) x) (hG_int x Real.pi)
    rw [← h4, ← h3, ← h2, ← h1]
  set I_main : ℝ := limitConst t * Mterm n *
    (Real.sqrt (Real.pi / 24) * ∫ u in (-K)..K, Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2))
  have hb_int : (bStar t n : ℂ) =
      (1 / (2 * Real.pi : ℂ)) * ∫ θ in (-Real.pi)..Real.pi, cauchyIntegrand t n x θ :=
    bStar_eq_integral t n ht hx0
  have htotalC : ‖(bStar t n : ℂ) - (I_main : ℂ)‖ ≤
      (C_main * (1 + K ^ 3) * Real.sqrt x +
        2 * C_mid * Real.exp (-(Real.pi ^ 2 / 48) * K ^ 2) +
        2 * C_out * (1 / (x * Real.sqrt x)) * Real.exp (-1 / (192 * x))) * Mterm n := by
    have hrew : (bStar t n : ℂ) - (I_main : ℂ) =
        ((1 / (2 * Real.pi : ℂ)) * (∫ θ in (-δ)..δ, cauchyIntegrand t n x θ) - (I_main : ℂ)) +
        (1 / (2 * Real.pi : ℂ)) * (∫ θ in δ..x, cauchyIntegrand t n x θ) +
        (1 / (2 * Real.pi : ℂ)) * (∫ θ in (-x)..(-δ), cauchyIntegrand t n x θ) +
        (1 / (2 * Real.pi : ℂ)) * (∫ θ in x..Real.pi, cauchyIntegrand t n x θ) +
        (1 / (2 * Real.pi : ℂ)) * (∫ θ in (-Real.pi)..(-x), cauchyIntegrand t n x θ) := by
      rw [hb_int, hsplit]; ring
    rw [hrew]
    have hnorm_c : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have htri : ‖((1 / (2 * Real.pi : ℂ)) * (∫ θ in (-δ)..δ, cauchyIntegrand t n x θ) - (I_main : ℂ)) +
          (1 / (2 * Real.pi : ℂ)) * (∫ θ in δ..x, cauchyIntegrand t n x θ) +
          (1 / (2 * Real.pi : ℂ)) * (∫ θ in (-x)..(-δ), cauchyIntegrand t n x θ) +
          (1 / (2 * Real.pi : ℂ)) * (∫ θ in x..Real.pi, cauchyIntegrand t n x θ) +
          (1 / (2 * Real.pi : ℂ)) * (∫ θ in (-Real.pi)..(-x), cauchyIntegrand t n x θ)‖ ≤
        ‖(1 / (2 * Real.pi : ℂ)) * (∫ θ in (-δ)..δ, cauchyIntegrand t n x θ) - (I_main : ℂ)‖ +
        (1 / (2 * Real.pi)) * ‖∫ θ in δ..x, cauchyIntegrand t n x θ‖ +
        (1 / (2 * Real.pi)) * ‖∫ θ in (-x)..(-δ), cauchyIntegrand t n x θ‖ +
        (1 / (2 * Real.pi)) * ‖∫ θ in x..Real.pi, cauchyIntegrand t n x θ‖ +
        (1 / (2 * Real.pi)) * ‖∫ θ in (-Real.pi)..(-x), cauchyIntegrand t n x θ‖ := by
      set z1 : ℂ := (1 / (2 * Real.pi : ℂ)) * (∫ θ in (-δ)..δ, cauchyIntegrand t n x θ) - (I_main : ℂ)
      set z2 : ℂ := (1 / (2 * Real.pi : ℂ)) * (∫ θ in δ..x, cauchyIntegrand t n x θ)
      set z3 : ℂ := (1 / (2 * Real.pi : ℂ)) * (∫ θ in (-x)..(-δ), cauchyIntegrand t n x θ)
      set z4 : ℂ := (1 / (2 * Real.pi : ℂ)) * (∫ θ in x..Real.pi, cauchyIntegrand t n x θ)
      set z5 : ℂ := (1 / (2 * Real.pi : ℂ)) * (∫ θ in (-Real.pi)..(-x), cauchyIntegrand t n x θ)
      have h1 := norm_add_le (z1 + z2 + z3 + z4) z5
      have h2 := norm_add_le (z1 + z2 + z3) z4
      have h3 := norm_add_le (z1 + z2) z3
      have h4 := norm_add_le z1 z2
      have hn2 : ‖z2‖ = (1 / (2 * Real.pi)) * ‖∫ θ in δ..x, cauchyIntegrand t n x θ‖ := by
        dsimp only [z2]; rw [norm_mul, hnorm_c]
      have hn3 : ‖z3‖ = (1 / (2 * Real.pi)) * ‖∫ θ in (-x)..(-δ), cauchyIntegrand t n x θ‖ := by
        dsimp only [z3]; rw [norm_mul, hnorm_c]
      have hn4 : ‖z4‖ = (1 / (2 * Real.pi)) * ‖∫ θ in x..Real.pi, cauchyIntegrand t n x θ‖ := by
        dsimp only [z4]; rw [norm_mul, hnorm_c]
      have hn5 : ‖z5‖ = (1 / (2 * Real.pi)) * ‖∫ θ in (-Real.pi)..(-x), cauchyIntegrand t n x θ‖ := by
        dsimp only [z5]; rw [norm_mul, hnorm_c]
      linarith
    linarith [htri, hmain_bd, hmid_pos, hmid_neg, hout_pos, hout_neg]
  have hreal_diff : |(bStar t n : ℝ) - I_main| ≤
      (C_main * (1 + K ^ 3) * Real.sqrt x +
        2 * C_mid * Real.exp (-(Real.pi ^ 2 / 48) * K ^ 2) +
        2 * C_out * (1 / (x * Real.sqrt x)) * Real.exp (-1 / (192 * x))) * Mterm n := by
    have h1 : |(bStar t n : ℝ) - I_main| = ‖(bStar t n : ℂ) - (I_main : ℂ)‖ := by
      rw [show (bStar t n : ℂ) = (((bStar t n : ℝ) : ℂ)) by push_cast; rfl,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [h1]; exact htotalC
  have hdiv_diff : |(bStar t n : ℝ) / Mterm n -
      limitConst t * (Real.sqrt (Real.pi / 24) *
        ∫ u in (-K)..K, Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2))| ≤
      C_main * (1 + K ^ 3) * Real.sqrt x +
        2 * C_mid * Real.exp (-(Real.pi ^ 2 / 48) * K ^ 2) +
        2 * C_out * (1 / (x * Real.sqrt x)) * Real.exp (-1 / (192 * x)) := by
    have heq : (bStar t n : ℝ) / Mterm n -
        limitConst t * (Real.sqrt (Real.pi / 24) *
          ∫ u in (-K)..K, Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2)) =
        ((bStar t n : ℝ) - I_main) / Mterm n := by
      dsimp only [I_main]; field_simp [hMpos.ne']
    rw [heq, abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]
    exact hreal_diff
  have htail_eq : |limitConst t * (Real.sqrt (Real.pi / 24) *
      ∫ u in (-K)..K, Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2)) - limitConst t| =
      limitConst t * |1 - Real.sqrt (Real.pi / 24) *
        ∫ u in (-K)..K, Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2)| := by
    rw [show limitConst t * (Real.sqrt (Real.pi / 24) *
          ∫ u in (-K)..K, Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2)) - limitConst t =
          -(limitConst t * (1 - Real.sqrt (Real.pi / 24) *
            ∫ u in (-K)..K, Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2))) by ring,
        abs_neg, abs_mul, abs_of_nonneg hL_nn]
  rw [Real.dist_eq]
  calc |(bStar t n : ℝ) / Mterm n - limitConst t|
      ≤ |(bStar t n : ℝ) / Mterm n -
          limitConst t * (Real.sqrt (Real.pi / 24) *
            ∫ u in (-K)..K, Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2))| +
        |limitConst t * (Real.sqrt (Real.pi / 24) *
          ∫ u in (-K)..K, Real.exp (-(Real.pi ^ 2 / 24) * u ^ 2)) - limitConst t| :=
        abs_sub_le _ _ _
    _ < (ε / 4 + ε / 4 + ε / 4) + ε / 4 := by
        rw [htail_eq]
        linarith [hdiv_diff, hmain_eps, hK_mid, hout_eps, hK_tail]
    _ = ε := by ring

end H2Proof

theorem OMA.solution : OMA.R_arxiv_2303_16512_R1.H2 := H2Proof.main
