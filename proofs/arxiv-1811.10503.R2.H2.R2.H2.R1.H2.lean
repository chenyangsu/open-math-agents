import OMAReductions.R_arxiv_1811_10503_R2_H2_R2_H2_R1

-- Step arxiv-1811.10503.R2.H2.R2.H2.R1.H2: hypothesis H2 of reduction arxiv-1811.10503.R2.H2.R2.H2.R1
-- Credit: @chenyangsu

namespace H2Proof

open Finset
open scoped Pointwise Classical

/-! ### Section 1: Kneser addition theorem (via DeVos 2014 short proof) -/

section Kneser

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The additive stabilizer of a finite subset as a subgroup of G. -/
def finStab (S : Finset G) : AddSubgroup G where
  carrier := {g : G | g +ᵥ S = S}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change (a + b) +ᵥ S = S
    rw [add_vadd, hb, ha]
  neg_mem' {a} ha := by
    change (-a) +ᵥ S = S
    calc (-a) +ᵥ S = (-a) +ᵥ (a +ᵥ S) := by rw [ha]
      _ = S := by rw [neg_vadd_vadd]

omit [Fintype G] in
lemma mem_finStab {S : Finset G} {g : G} : g ∈ finStab S ↔ g +ᵥ S = S := Iff.rfl

/-- Finset of elements of an AddSubgroup in a finite group. -/
noncomputable def sgFin (H : AddSubgroup G) : Finset G := univ.filter (· ∈ H)

omit [DecidableEq G] in
@[simp] lemma mem_sgFin {H : AddSubgroup G} {g : G} : g ∈ sgFin H ↔ g ∈ H := by
  simp [sgFin]

omit [DecidableEq G] in
lemma sgFin_card (H : AddSubgroup G) : (sgFin H).card = Fintype.card H := by
  rw [sgFin, Fintype.card_subtype]

omit [DecidableEq G] in
lemma sgFin_nonempty (H : AddSubgroup G) : (sgFin H).Nonempty := ⟨0, by simp⟩

omit [DecidableEq G] in
lemma sgFin_pos (H : AddSubgroup G) : 0 < (sgFin H).card := card_pos.mpr (sgFin_nonempty H)

lemma subset_add_sgFin (A : Finset G) (H : AddSubgroup G) : A ⊆ A + sgFin H := by
  intro a ha
  exact mem_add.mpr ⟨a, ha, 0, by simp, add_zero a⟩

lemma card_le_card_add_sgFin (A : Finset G) (H : AddSubgroup G) : A.card ≤ (A + sgFin H).card :=
  card_le_card (subset_add_sgFin A H)

lemma add_sgFin_eq_self_of_le_finStab {S : Finset G} {H : AddSubgroup G} (h : H ≤ finStab S) :
    S + sgFin H = S := by
  refine Subset.antisymm ?_ (subset_add_sgFin S H)
  intro x hx
  obtain ⟨s, hs, g, hg, rfl⟩ := mem_add.mp hx
  have hg' : g +ᵥ S = S := h (mem_sgFin.mp hg)
  rw [add_comm, ← vadd_eq_add, ← hg']
  exact vadd_mem_vadd_finset hs

lemma add_sgFin_finStab (S : Finset G) : S + sgFin (finStab S) = S :=
  add_sgFin_eq_self_of_le_finStab le_rfl

omit [Fintype G] in
lemma vadd_add_finset_left (g : G) (A B : Finset G) : g +ᵥ (A + B) = (g +ᵥ A) + B := by
  ext x
  simp only [mem_vadd_finset, mem_add, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨g + a, ⟨a, ha, rfl⟩, b, hb, by abel⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by abel⟩

omit [Fintype G] in
lemma vadd_add_finset_right (g : G) (A B : Finset G) : g +ᵥ (A + B) = A + (g +ᵥ B) := by
  rw [add_comm A B, vadd_add_finset_left, add_comm]

omit [Fintype G] in
lemma finStab_mono_add_left (A B : Finset G) : finStab A ≤ finStab (A + B) := by
  intro g hg
  change g +ᵥ (A + B) = A + B
  rw [vadd_add_finset_left, mem_finStab.mp hg]

omit [Fintype G] in
lemma finStab_mono_add_right (A B : Finset G) : finStab B ≤ finStab (A + B) := by
  rw [add_comm]
  exact finStab_mono_add_left B A

omit [Fintype G] in
lemma finStab_vadd (g : G) (S : Finset G) : finStab (g +ᵥ S) = finStab S := by
  ext x
  simp only [mem_finStab]
  constructor
  · intro h
    calc x +ᵥ S = (-g) +ᵥ (g +ᵥ (x +ᵥ S)) := by rw [neg_vadd_vadd]
      _ = (-g) +ᵥ (x +ᵥ (g +ᵥ S)) := by rw [vadd_comm g x S]
      _ = (-g) +ᵥ (g +ᵥ S) := by rw [h]
      _ = S := by rw [neg_vadd_vadd]
  · intro h
    rw [vadd_comm x g S, h]

lemma sgFin_card_dvd_card_of_le_finStab {S : Finset G} {H : AddSubgroup G} (h : H ≤ finStab S) :
    (sgFin H).card ∣ S.card := by
  let q : G → G ⧸ H := QuotientAddGroup.mk
  have hfiber : ∀ c ∈ S.image q, (S.filter (fun x => q x = c)).card = (sgFin H).card := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    have heq : S.filter (fun y => q y = q x) = x +ᵥ sgFin H := by
      ext y
      simp only [mem_filter, mem_vadd_finset, mem_sgFin, vadd_eq_add]
      constructor
      · rintro ⟨_, hy⟩
        have hsub : y - x ∈ H := by
          have := QuotientAddGroup.eq.mp hy.symm
          simpa [sub_eq_add_neg, add_comm] using this
        exact ⟨y - x, hsub, add_sub_cancel x y⟩
      · rintro ⟨g, hg, rfl⟩
        refine ⟨?_, ?_⟩
        · have hg' : g +ᵥ S = S := h hg
          rw [add_comm, ← vadd_eq_add, ← hg']
          exact vadd_mem_vadd_finset hx
        · change QuotientAddGroup.mk (x + g) = QuotientAddGroup.mk x
          rw [QuotientAddGroup.eq]
          simpa using H.neg_mem hg
    rw [heq, card_vadd_finset]
  have hsum := sum_card_fiberwise_eq_card_filter S (S.image q) q
  rw [filter_true_of_mem (fun x hx => mem_image_of_mem q hx)] at hsum
  rw [← hsum, sum_const_nat hfiber]
  exact dvd_mul_left _ _

lemma card_add_sgFin_eq_mul_image_quot (A : Finset G) (H : AddSubgroup G) :
    (A + sgFin H).card = (A.image (QuotientAddGroup.mk : G → G ⧸ H)).card * (sgFin H).card := by
  let q : G → G ⧸ H := QuotientAddGroup.mk
  have hle : H ≤ finStab (A + sgFin H) := by
    intro g hg
    change g +ᵥ (A + sgFin H) = A + sgFin H
    rw [vadd_add_finset_right]
    congr 1
    ext x
    simp only [mem_vadd_finset, mem_sgFin, vadd_eq_add]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact H.add_mem hg hy
    · intro hx; exact ⟨x - g, H.sub_mem hx hg, add_sub_cancel g x⟩
  have himg : (A + sgFin H).image q = A.image q := by
    ext c
    simp only [mem_image, mem_add, mem_sgFin]
    constructor
    · rintro ⟨_, ⟨a, ha, g, hg, rfl⟩, rfl⟩
      refine ⟨a, ha, ?_⟩
      change QuotientAddGroup.mk a = QuotientAddGroup.mk (a + g)
      rw [QuotientAddGroup.eq]
      simpa using hg
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ⟨a, ha, 0, H.zero_mem, add_zero a⟩, rfl⟩
  have hfiber : ∀ c ∈ (A + sgFin H).image q,
      ((A + sgFin H).filter (fun x => q x = c)).card = (sgFin H).card := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    have heq : (A + sgFin H).filter (fun y => q y = q x) = x +ᵥ sgFin H := by
      ext y
      simp only [mem_filter, mem_vadd_finset, mem_sgFin, vadd_eq_add]
      constructor
      · rintro ⟨_, hy⟩
        have hsub : y - x ∈ H := by
          have := QuotientAddGroup.eq.mp hy.symm
          simpa [sub_eq_add_neg, add_comm] using this
        exact ⟨y - x, hsub, add_sub_cancel x y⟩
      · rintro ⟨g, hg, rfl⟩
        refine ⟨?_, ?_⟩
        · obtain ⟨a, ha, k, hk, hax⟩ := mem_add.mp hx
          refine mem_add.mpr ⟨a, ha, k + g, mem_sgFin.mpr (H.add_mem (mem_sgFin.mp hk) hg), ?_⟩
          rw [← hax]; abel
        · change QuotientAddGroup.mk (x + g) = QuotientAddGroup.mk x
          rw [QuotientAddGroup.eq]
          simpa using H.neg_mem hg
    rw [heq, card_vadd_finset]
  have hsum := sum_card_fiberwise_eq_card_filter (A + sgFin H) ((A + sgFin H).image q) q
  rw [filter_true_of_mem (fun x hx => mem_image_of_mem q hx)] at hsum
  rw [← hsum, sum_const_nat hfiber, himg]

lemma sgFin_card_dvd_add_sgFin (A : Finset G) (H : AddSubgroup G) :
    (sgFin H).card ∣ (A + sgFin H).card := by
  rw [card_add_sgFin_eq_mul_image_quot]
  exact dvd_mul_left _ _

omit [Fintype G] in
lemma finStab_image_quot_eq_bot (S : Finset G) :
    finStab (S.image (QuotientAddGroup.mk : G → G ⧸ finStab S)) = ⊥ := by
  let H := finStab S
  let q : G → G ⧸ H := QuotientAddGroup.mk
  ext c
  simp only [mem_finStab, AddSubgroup.mem_bot]
  constructor
  · intro hc
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective c
    change QuotientAddGroup.mk g = (0 : G ⧸ H)
    rw [QuotientAddGroup.eq_zero_iff]
    change g +ᵥ S = S
    refine eq_of_subset_of_card_le ?_ (by rw [card_vadd_finset])
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_vadd_finset.mp hy
    have hq : q (g + x) ∈ S.image q := by
      have h1 : q g +ᵥ S.image q = S.image q := hc
      rw [← h1]
      exact mem_vadd_finset.mpr ⟨q x, mem_image_of_mem q hx, rfl⟩
    obtain ⟨s, hs, hqs⟩ := mem_image.mp hq
    have hdiff : (g + x) - s ∈ H := by
      have := QuotientAddGroup.eq.mp hqs
      simpa [sub_eq_add_neg, add_comm] using this
    have hst : ((g + x) - s) +ᵥ S = S := hdiff
    rw [vadd_eq_add, ← hst]
    exact mem_vadd_finset.mpr ⟨s, hs, by simp [vadd_eq_add]⟩
  · rintro rfl; simp

lemma finStab_union_coset_part {C Z : Finset G} {H : AddSubgroup G} {x : G}
    (hC : finStab C = H) (hZne : Z.Nonempty) (hZsub : Z ⊆ x +ᵥ sgFin H)
    (hZlt : Z.card < (sgFin H).card) (hdisj : Disjoint C (x +ᵥ sgFin H)) :
    finStab (C ∪ Z) = finStab Z ∧ finStab Z ≤ H ∧ (sgFin (finStab Z)).card < (sgFin H).card := by
  have hle : finStab (C ∪ Z) ≤ H := by
    intro g hg
    by_contra hgH
    have hcos_disj : Disjoint (g +ᵥ (x +ᵥ sgFin H)) (x +ᵥ sgFin H) := by
      rw [disjoint_left]
      intro y hy1 hy2
      obtain ⟨u, hu, rfl⟩ := mem_vadd_finset.mp hy1
      obtain ⟨a, ha, rfl⟩ := mem_vadd_finset.mp hu
      obtain ⟨b, hb, hab⟩ := mem_vadd_finset.mp hy2
      simp only [vadd_eq_add] at hab
      apply hgH
      have : g = b - a := by
        have h1 : g + (x + a) = x + b := hab.symm
        calc g = (g + (x + a)) - (x + a) := by abel
          _ = (x + b) - (x + a) := by rw [h1]
          _ = b - a := by abel
      rw [this]
      exact H.sub_mem (mem_sgFin.mp hb) (mem_sgFin.mp ha)
    have h1 : ((C ∪ Z) ∩ (g +ᵥ (x +ᵥ sgFin H))).card = Z.card := by
      have hgCZ : g +ᵥ (C ∪ Z) = C ∪ Z := hg
      have heq : (C ∪ Z) ∩ (g +ᵥ (x +ᵥ sgFin H)) = g +ᵥ ((C ∪ Z) ∩ (x +ᵥ sgFin H)) := by
        rw [vadd_finset_inter, hgCZ]
      rw [heq, card_vadd_finset]
      have hCZ : (C ∪ Z) ∩ (x +ᵥ sgFin H) = Z := by
        ext y
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hc | hz, hy⟩
          · exact ((disjoint_left.mp hdisj) hc hy).elim
          · exact hz
        · intro hz; exact ⟨Or.inr hz, hZsub hz⟩
      rw [hCZ]
    have h2 : (C ∪ Z) ∩ (g +ᵥ (x +ᵥ sgFin H)) = C ∩ (g +ᵥ (x +ᵥ sgFin H)) := by
      ext y
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hc | hz, hy⟩
        · exact ⟨hc, hy⟩
        · exact ((disjoint_left.mp hcos_disj) hy (hZsub hz)).elim
      · rintro ⟨hc, hy⟩; exact ⟨Or.inl hc, hy⟩
    rw [h2] at h1
    by_cases hempty : (C ∩ (g +ᵥ (x +ᵥ sgFin H))).Nonempty
    · obtain ⟨y, hy⟩ := hempty
      obtain ⟨hyC, hyQ⟩ := mem_inter.mp hy
      have hfull : g +ᵥ (x +ᵥ sgFin H) ⊆ C := by
        intro w hw
        obtain ⟨u, hu, rfl⟩ := mem_vadd_finset.mp hw
        obtain ⟨a, ha, rfl⟩ := mem_vadd_finset.mp hu
        obtain ⟨u', hu', hyu'⟩ := mem_vadd_finset.mp hyQ
        obtain ⟨b, hb, hbu'⟩ := mem_vadd_finset.mp hu'
        have hdiff : (a - b) ∈ H := H.sub_mem (mem_sgFin.mp ha) (mem_sgFin.mp hb)
        have hst : (a - b) +ᵥ C = C := mem_finStab.mp (hC.symm ▸ hdiff)
        have hwy : g + (x + a) = (a - b) + y := by
          rw [← hyu', ← hbu']; simp only [vadd_eq_add]; abel
        simp only [vadd_eq_add]
        rw [hwy, ← vadd_eq_add, ← hst]
        exact vadd_mem_vadd_finset hyC
      have hcard : (C ∩ (g +ᵥ (x +ᵥ sgFin H))).card = (sgFin H).card := by
        rw [inter_eq_right.mpr hfull, card_vadd_finset, card_vadd_finset]
      rw [hcard] at h1
      omega
    · rw [not_nonempty_iff_eq_empty.mp hempty, card_empty] at h1
      exact (card_pos.mpr hZne).ne h1
  have heq : finStab (C ∪ Z) = finStab Z := by
    ext g
    constructor
    · intro hg
      have hgH : g ∈ H := hle hg
      have hgC : g +ᵥ C = C := mem_finStab.mp (hC.symm ▸ hgH)
      have hgCZ : g +ᵥ (C ∪ Z) = C ∪ Z := hg
      change g +ᵥ Z = Z
      have hdisj_gZ : Disjoint C (g +ᵥ Z) := by
        rw [disjoint_left]
        intro y hyC hygZ
        obtain ⟨z, hz, rfl⟩ := mem_vadd_finset.mp hygZ
        have hzQ : z ∈ x +ᵥ sgFin H := hZsub hz
        obtain ⟨a, ha, rfl⟩ := mem_vadd_finset.mp hzQ
        have hga : g + (x + a) ∈ x +ᵥ sgFin H := by
          refine mem_vadd_finset.mpr ⟨g + a, mem_sgFin.mpr (H.add_mem hgH (mem_sgFin.mp ha)), ?_⟩
          simp only [vadd_eq_add]; abel
        exact disjoint_left.mp hdisj hyC hga
      have hdisj_CZ : Disjoint C Z := Disjoint.mono_right hZsub hdisj
      ext y
      constructor
      · intro hy
        have : y ∈ C ∪ Z := by
          rw [← hgCZ, vadd_finset_union]; exact mem_union_right _ hy
        exact (mem_union.mp this).resolve_left (fun hyC => disjoint_left.mp hdisj_gZ hyC hy)
      · intro hy
        have : y ∈ g +ᵥ (C ∪ Z) := by rw [hgCZ]; exact mem_union_right _ hy
        rw [vadd_finset_union, hgC] at this
        exact (mem_union.mp this).resolve_left (fun hyC => disjoint_left.mp hdisj_CZ hyC hy)
    · intro hg
      have hgZ : g +ᵥ Z = Z := hg
      have hgH : g ∈ H := by
        obtain ⟨z, hz⟩ := hZne
        have hgz : g + z ∈ Z := by rw [← hgZ]; exact mem_vadd_finset.mpr ⟨z, hz, rfl⟩
        obtain ⟨a, ha, hza⟩ := mem_vadd_finset.mp (hZsub hz)
        obtain ⟨b, hb, hgb⟩ := mem_vadd_finset.mp (hZsub hgz)
        simp only [vadd_eq_add] at hza hgb
        have : g = b - a := by
          calc g = (g + z) - z := by abel
            _ = (x + b) - (x + a) := by rw [← hgb, ← hza]
            _ = b - a := by abel
        rw [this]
        exact H.sub_mem (mem_sgFin.mp hb) (mem_sgFin.mp ha)
      have hgC : g +ᵥ C = C := mem_finStab.mp (hC.symm ▸ hgH)
      change g +ᵥ (C ∪ Z) = C ∪ Z
      rw [vadd_finset_union, hgC, hgZ]
  have hZle : finStab Z ≤ H := heq ▸ hle
  have hcard : (sgFin (finStab Z)).card < (sgFin H).card := by
    have hleZ : (sgFin (finStab Z)).card ≤ Z.card := by
      obtain ⟨z, hz⟩ := hZne
      have hsub : z +ᵥ sgFin (finStab Z) ⊆ Z := by
        intro y hy
        obtain ⟨g, hg, rfl⟩ := mem_vadd_finset.mp hy
        have hgZ : g +ᵥ Z = Z := mem_sgFin.mp hg
        rw [vadd_eq_add, add_comm, ← vadd_eq_add, ← hgZ]
        exact vadd_mem_vadd_finset hz
      simpa [card_vadd_finset] using card_le_card hsub
    omega
  exact ⟨heq, hZle, hcard⟩

set_option maxHeartbeats 1200000 in
theorem kneser_aux : ∀ n : ℕ, ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G), A.Nonempty → B.Nonempty → (A + B).card + A.card ≤ n →
    (A + sgFin (finStab (A + B))).card + (B + sgFin (finStab (A + B))).card ≤
      (A + B).card + (sgFin (finStab (A + B))).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ _ A B hA hB hle
    let K := finStab (A + B)
    by_cases hK : K ≠ ⊥
    · let q : G → G ⧸ K := QuotientAddGroup.mk
      have hKgt : 1 < (sgFin K).card := by
        have hne : ∃ g ∈ K, g ≠ 0 := by
          by_contra! hall
          apply hK
          ext g
          simp only [AddSubgroup.mem_bot]
          exact ⟨hall g, fun h => h ▸ K.zero_mem⟩
        obtain ⟨g, hg, hg0⟩ := hne
        have hsub : ({0, g} : Finset G) ⊆ sgFin K := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [hg]
        have h2 : ({0, g} : Finset G).card = 2 := by simp [hg0.symm]
        have := card_le_card hsub
        omega
      have hAB_K : A + B + sgFin K = A + B := add_sgFin_finStab (A + B)
      have hqAB : (A + B).image q = A.image q + B.image q := by
        ext c
        simp only [mem_image, mem_add]
        constructor
        · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
          exact ⟨q a, ⟨a, ha, rfl⟩, q b, ⟨b, hb, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
          exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      have hcardAB : (A + B).card = (A.image q + B.image q).card * (sgFin K).card := by
        rw [← hAB_K, card_add_sgFin_eq_mul_image_quot, hqAB]
      have hcardA : (A + sgFin K).card = (A.image q).card * (sgFin K).card :=
        card_add_sgFin_eq_mul_image_quot A K
      have hcardB : (B + sgFin K).card = (B.image q).card * (sgFin K).card :=
        card_add_sgFin_eq_mul_image_quot B K
      have hqAB_pos : 0 < (A.image q + B.image q).card :=
        card_pos.mpr ((hA.image q).add (hB.image q))
      have hlt_n : (A.image q + B.image q).card + (A.image q).card < n := by
        have h1 : (A.image q + B.image q).card < (A + B).card := by
          rw [hcardAB]
          exact lt_mul_of_one_lt_right hqAB_pos hKgt
        have h2 : (A.image q).card ≤ A.card := card_image_le
        omega
      have hih := ih _ hlt_n (A.image q) (B.image q) (hA.image q) (hB.image q) le_rfl
      have hstab_bot : finStab (A.image q + B.image q) = ⊥ := by
        rw [← hqAB]
        exact finStab_image_quot_eq_bot (A + B)
      have hbot_fin : sgFin (⊥ : AddSubgroup (G ⧸ K)) = {0} := by
        ext x; simp [sgFin]
      have hA0 : A.image q + {0} = A.image q := by ext x; simp [mem_add]
      have hB0 : B.image q + {0} = B.image q := by ext x; simp [mem_add]
      rw [hstab_bot, hbot_fin, hA0, hB0, card_singleton] at hih
      rw [hcardA, hcardB, hcardAB]
      nlinarith
    · have hKeq : K = ⊥ := not_ne_iff.mp hK
      have hbot_fin : sgFin K = {0} := by
        ext x; simp [sgFin, hKeq]
      have hA0 : A + {0} = A := by ext x; simp [mem_add]
      have hB0 : B + {0} = B := by ext x; simp [mem_add]
      rw [hbot_fin, hA0, hB0, card_singleton]
      by_cases hA1 : A.card ≤ 1
      · have hleB : B.card ≤ (A + B).card := by
          obtain ⟨a, ha⟩ := hA
          have hsub : a +ᵥ B ⊆ A + B := fun x hx => by
            obtain ⟨b, hb, rfl⟩ := mem_vadd_finset.mp hx
            exact mem_add.mpr ⟨a, ha, b, hb, rfl⟩
          simpa [card_vadd_finset] using card_le_card hsub
        omega
      have hA1' : 1 < A.card := by omega
      obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := one_lt_card.mp hA1'
      have hdiff_ne : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr hne.symm
      have hnot_stab : a₂ - a₁ ∉ finStab B := by
        intro hm
        have := finStab_mono_add_right A B hm
        rw [show finStab (A + B) = K from rfl, hKeq, AddSubgroup.mem_bot] at this
        exact hdiff_ne this
      have hex_b : ∃ b ∈ B, b + a₂ - a₁ ∉ B := by
        by_contra! hall
        apply hnot_stab
        change (a₂ - a₁) +ᵥ B = B
        refine eq_of_subset_of_card_le ?_ (by rw [card_vadd_finset])
        intro y hy
        obtain ⟨b, hb, rfl⟩ := mem_vadd_finset.mp hy
        have := hall b hb
        simpa [vadd_eq_add, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      obtain ⟨b₀, hb₀, hb₀_out⟩ := hex_b
      let s := a₁ - b₀
      let B' := s +ᵥ B
      have hB'_card : B'.card = B.card := card_vadd_finset s B
      have hAB'_eq : A + B' = s +ᵥ (A + B) := (vadd_add_finset_right s A B).symm
      have hAB'_card : (A + B').card = (A + B).card := by rw [hAB'_eq, card_vadd_finset]
      have hAB'_stab : finStab (A + B') = ⊥ := by rw [hAB'_eq, finStab_vadd]; exact hKeq
      suffices hmain : A.card + B'.card ≤ (A + B').card + 1 by omega
      have ha₁_in : a₁ ∈ A ∩ B' := by
        refine mem_inter.mpr ⟨ha₁, mem_vadd_finset.mpr ⟨b₀, hb₀, ?_⟩⟩
        simp [s, vadd_eq_add]
      have ha₂_not : a₂ ∉ B' := by
        intro hmem
        obtain ⟨b, hb, hbe⟩ := mem_vadd_finset.mp hmem
        apply hb₀_out
        have : b = b₀ + a₂ - a₁ := by
          simp only [s, vadd_eq_add] at hbe
          calc b = (a₁ - b₀ + b) - (a₁ - b₀) := by abel
            _ = a₂ - (a₁ - b₀) := by rw [hbe]
            _ = b₀ + a₂ - a₁ := by abel
        rwa [← this]
      have hAB_inter_ne : (A ∩ B').Nonempty := ⟨a₁, ha₁_in⟩
      have hAB_inter_lt : (A ∩ B').card < A.card := by
        apply card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, ?_⟩
        intro heq
        have : a₂ ∈ A ∩ B' := heq.symm ▸ ha₂
        exact ha₂_not (mem_inter.mp this).2
      by_contra! hcontra
      let isConv (C : Finset G) : Prop :=
        C ⊆ A + B' ∧ C.Nonempty ∧
          (A ∩ B').card + ((A ∪ B') + sgFin (finStab C)).card ≤
            C.card + (sgFin (finStab C)).card
      have hC0_sub : (A ∩ B') + (A ∪ B') ⊆ A + B' := by
        intro z hz
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
        obtain ⟨hxA, hxB⟩ := mem_inter.mp hx
        rcases mem_union.mp hy with hyA | hyB
        · exact mem_add.mpr ⟨y, hyA, x, hxB, add_comm y x⟩
        · exact mem_add.mpr ⟨x, hxA, y, hyB, rfl⟩
      have hC0_conv : isConv ((A ∩ B') + (A ∪ B')) := by
        refine ⟨hC0_sub, hAB_inter_ne.add (hA.mono subset_union_left), ?_⟩
        have hlt0 : ((A ∩ B') + (A ∪ B')).card + (A ∩ B').card < n := by
          have h1 : ((A ∩ B') + (A ∪ B')).card ≤ (A + B').card := card_le_card hC0_sub
          omega
        have hih0 := ih _ hlt0 (A ∩ B') (A ∪ B') hAB_inter_ne (hA.mono subset_union_left) le_rfl
        have h1 := card_le_card_add_sgFin (A ∩ B') (finStab ((A ∩ B') + (A ∪ B')))
        omega
      let Convs := (A + B').powerset.filter isConv
      have hConvs_ne : Convs.Nonempty :=
        ⟨(A ∩ B') + (A ∪ B'), mem_filter.mpr ⟨mem_powerset.mpr hC0_sub, hC0_conv⟩⟩
      obtain ⟨C, hCmem, hCmin⟩ := exists_min_image Convs (fun X => (sgFin (finStab X)).card) hConvs_ne
      have hCconv : isConv C := (mem_filter.mp hCmem).2
      obtain ⟨hCsub, hCne, hCineq⟩ := hCconv
      set H := finStab C with hH_def
      have hH_gt : 1 < (sgFin H).card := by
        by_contra! hH1
        have hHpos := sgFin_pos H
        have hHeq : (sgFin H).card = 1 := by omega
        have hHle : (A ∪ B').card ≤ ((A ∪ B') + sgFin H).card := card_le_card_add_sgFin _ _
        have hCu : C.card ≤ (A + B').card := card_le_card hCsub
        have hABu : (A ∩ B').card + (A ∪ B').card = A.card + B'.card := by
          rw [add_comm, card_union_add_card_inter]
        omega
      have hex_ab : ∃ a ∈ A, ∃ b ∈ B', ¬ ((a + b) +ᵥ sgFin H ⊆ A + B') := by
        by_contra! hall
        have hHle : H ≤ finStab (A + B') := by
          intro g hg
          change g +ᵥ (A + B') = A + B'
          refine eq_of_subset_of_card_le ?_ (by rw [card_vadd_finset])
          intro y hy
          obtain ⟨z, hz, rfl⟩ := mem_vadd_finset.mp hy
          obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
          apply hall a ha b hb
          refine mem_vadd_finset.mpr ⟨g, mem_sgFin.mpr hg, ?_⟩
          simp only [vadd_eq_add]; abel
        rw [hAB'_stab] at hHle
        have hsub : sgFin H ⊆ {0} := by
          intro g hg
          have := hHle (mem_sgFin.mp hg)
          simpa using this
        have := card_le_card hsub
        simp at this
        omega
      obtain ⟨a, ha, b, hb, hab_not⟩ := hex_ab
      have hC_disj : Disjoint C ((a + b) +ᵥ sgFin H) := by
        rw [disjoint_left]
        intro y hyC hyQ
        apply hab_not
        intro w hw
        apply hCsub
        obtain ⟨g₁, hg₁, hy1⟩ := mem_vadd_finset.mp hyQ
        obtain ⟨g₂, hg₂, hw2⟩ := mem_vadd_finset.mp hw
        have hdiff : g₂ - g₁ ∈ H := H.sub_mem (mem_sgFin.mp hg₂) (mem_sgFin.mp hg₁)
        have hst : (g₂ - g₁) +ᵥ C = C := hdiff
        have hwy : w = (g₂ - g₁) + y := by
          rw [← hw2, ← hy1]; simp only [vadd_eq_add]; abel
        rw [hwy, ← vadd_eq_add, ← hst]
        exact vadd_mem_vadd_finset hyC
      let A₁ := A ∩ (a +ᵥ sgFin H)
      let A₂ := A ∩ (b +ᵥ sgFin H)
      let B₁ := B' ∩ (b +ᵥ sgFin H)
      let B₂ := B' ∩ (a +ᵥ sgFin H)
      have hA₁_ne : A₁.Nonempty := ⟨a, mem_inter.mpr ⟨ha, mem_vadd_finset.mpr ⟨0, by simp, by simp⟩⟩⟩
      have hB₁_ne : B₁.Nonempty := ⟨b, mem_inter.mpr ⟨hb, mem_vadd_finset.mpr ⟨0, by simp, by simp⟩⟩⟩
      have step_pair : ∀ (Ai Bi : Finset G), Ai ⊆ A → Bi ⊆ B' → Ai.Nonempty → Bi.Nonempty →
          Ai + Bi ⊆ (a + b) +ᵥ sgFin H →
          let Hi := finStab (Ai + Bi)
          Hi ≤ H ∧ (sgFin Hi).card < (sgFin H).card ∧
          (Ai + sgFin Hi).card + (Bi + sgFin Hi).card ≤ (Ai + Bi).card + (sgFin Hi).card ∧
          ((A ∪ B') + sgFin H).card + (Ai + sgFin Hi).card + (Bi + sgFin Hi).card <
            ((A ∪ B') + sgFin Hi).card + (sgFin H).card ∧
          Ai.card + Bi.card + (sgFin Hi).card ≤ (sgFin H).card ∧
          (∀ (S T : Finset G), Disjoint S T → S ⊆ ((A ∪ B') + sgFin H) \ (A ∪ B') →
            T ⊆ ((A ∪ B') + sgFin H) \ (A ∪ B') →
            S.card + T.card + Ai.card + Bi.card < (sgFin H).card + (sgFin Hi).card) := by
        intro Ai Bi hAiA hBiB hAine hBine hAiBiQ
        have hAiBi_sub : Ai + Bi ⊆ A + B' := add_subset_add hAiA hBiB
        have hAiBi_lt_H : (Ai + Bi).card < (sgFin H).card := by
          have hne_Q : Ai + Bi ≠ (a + b) +ᵥ sgFin H := fun heq => hab_not (heq ▸ hAiBi_sub)
          have hss : Ai + Bi ⊂ (a + b) +ᵥ sgFin H := Finset.ssubset_iff_subset_ne.mpr ⟨hAiBiQ, hne_Q⟩
          simpa [card_vadd_finset] using card_lt_card hss
        have hstab_Ci := finStab_union_coset_part (C := C) (Z := Ai + Bi) (H := H) (x := a + b)
          hH_def.symm (hAine.add hBine) hAiBiQ hAiBi_lt_H hC_disj
        obtain ⟨hstab_eq, hHileH, hHiltH⟩ := hstab_Ci
        set Hi := finStab (Ai + Bi) with hHi_def
        have hCi_disj : Disjoint C (Ai + Bi) := Disjoint.mono_right hAiBiQ hC_disj
        have hCi_card : (C ∪ (Ai + Bi)).card = C.card + (Ai + Bi).card :=
          card_union_of_disjoint hCi_disj
        have hAiBi_lt_n : (Ai + Bi).card + Ai.card < n := by
          have hC_ge_H : (sgFin H).card ≤ C.card := by
            obtain ⟨c, hc⟩ := hCne
            have hsub : c +ᵥ sgFin H ⊆ C := by
              intro y hy
              obtain ⟨g, hg, rfl⟩ := mem_vadd_finset.mp hy
              have hst : g +ᵥ C = C := mem_finStab.mp (hH_def ▸ mem_sgFin.mp hg)
              rw [vadd_eq_add, add_comm, ← vadd_eq_add, ← hst]
              exact vadd_mem_vadd_finset hc
            simpa [card_vadd_finset] using card_le_card hsub
          have h1 : (Ai + Bi).card < (A + B').card :=
            lt_of_lt_of_le hAiBi_lt_H (hC_ge_H.trans (card_le_card hCsub))
          have h2 : Ai.card ≤ A.card := card_le_card hAiA
          omega
        have hih_i := ih _ hAiBi_lt_n Ai Bi hAine hBine le_rfl
        change (Ai + sgFin Hi).card + (Bi + sgFin Hi).card ≤ (Ai + Bi).card + (sgFin Hi).card at hih_i
        have hnot_conv : ¬ isConv (C ∪ (Ai + Bi)) := by
          intro hconv
          have hm : C ∪ (Ai + Bi) ∈ Convs :=
            mem_filter.mpr ⟨mem_powerset.mpr (union_subset hCsub hAiBi_sub), hconv⟩
          have hmin_c := hCmin _ hm
          rw [hstab_eq] at hmin_c
          change (sgFin H).card ≤ (sgFin Hi).card at hmin_c
          omega
        have hlt_conv : (C ∪ (Ai + Bi)).card + (sgFin Hi).card <
            (A ∩ B').card + ((A ∪ B') + sgFin Hi).card := by
          by_contra! hge
          apply hnot_conv
          refine ⟨union_subset hCsub hAiBi_sub, hCne.mono subset_union_left, ?_⟩
          rwa [hstab_eq]
        rw [hCi_card] at hlt_conv
        have heq1 : ((A ∪ B') + sgFin H).card + (Ai + sgFin Hi).card + (Bi + sgFin Hi).card <
            ((A ∪ B') + sgFin Hi).card + (sgFin H).card := by omega
        have hAB_Hi_le : ((A ∪ B') + sgFin Hi).card ≤ ((A ∪ B') + sgFin H).card := by
          apply card_le_card
          refine add_subset_add_left ?_
          intro g hg
          exact mem_sgFin.mpr (hHileH (mem_sgFin.mp hg))
        have hlt_mul : (Ai + sgFin Hi).card + (Bi + sgFin Hi).card < (sgFin H).card := by omega
        have hdvd_H : (sgFin Hi).card ∣ (sgFin H).card := by
          apply sgFin_card_dvd_card_of_le_finStab
          intro g hg
          change g +ᵥ sgFin H = sgFin H
          ext y
          simp only [mem_vadd_finset, mem_sgFin, vadd_eq_add]
          exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ H.add_mem (hHileH hg) hz,
            fun hy => ⟨y - g, H.sub_mem hy (hHileH hg), add_sub_cancel g y⟩⟩
        have hdvd_Ai : (sgFin Hi).card ∣ (Ai + sgFin Hi).card := sgFin_card_dvd_add_sgFin Ai Hi
        have hdvd_Bi : (sgFin Hi).card ∣ (Bi + sgFin Hi).card := sgFin_card_dvd_add_sgFin Bi Hi
        have heq2_strong : (Ai + sgFin Hi).card + (Bi + sgFin Hi).card + (sgFin Hi).card ≤
            (sgFin H).card := by
          obtain ⟨qH, hqH⟩ := hdvd_H
          obtain ⟨qA, hqA⟩ := hdvd_Ai
          obtain ⟨qB, hqB⟩ := hdvd_Bi
          rw [hqH, hqA, hqB] at hlt_mul ⊢
          have hpos := sgFin_pos Hi
          have : qA + qB < qH := by nlinarith
          nlinarith
        have heq2 : Ai.card + Bi.card + (sgFin Hi).card ≤ (sgFin H).card := by
          have := card_le_card_add_sgFin Ai Hi
          have := card_le_card_add_sgFin Bi Hi
          omega
        refine ⟨hHileH, hHiltH, hih_i, heq1, heq2, ?_⟩
        intro S T hST hS hT
        have hAB_H_ge : (A ∪ B').card + S.card + T.card ≤ ((A ∪ B') + sgFin H).card := by
          have hdisj_AB_S : Disjoint (A ∪ B') S :=
            Disjoint.mono_right hS disjoint_sdiff_self_right
          have hdisj_AB_T : Disjoint (A ∪ B') T :=
            Disjoint.mono_right hT disjoint_sdiff_self_right
          have hsub : (A ∪ B') ∪ (S ∪ T) ⊆ (A ∪ B') + sgFin H :=
            union_subset (subset_add_sgFin _ _)
              (union_subset (hS.trans sdiff_subset) (hT.trans sdiff_subset))
          have hcard := card_le_card hsub
          rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hdisj_AB_S, hdisj_AB_T⟩),
            card_union_of_disjoint hST] at hcard
          omega
        have hC_AiBi : C.card + (Ai + Bi).card ≤ (A + B').card := by
          rw [← hCi_card]
          exact card_le_card (union_subset hCsub hAiBi_sub)
        have hABu : (A ∩ B').card + (A ∪ B').card = A.card + B'.card := by
          rw [add_comm, card_union_add_card_inter]
        have := card_le_card_add_sgFin Ai Hi
        have := card_le_card_add_sgFin Bi Hi
        omega
      have hA1B1_Q : A₁ + B₁ ⊆ (a + b) +ᵥ sgFin H := by
        intro z hz
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
        obtain ⟨g₁, hg₁, rfl⟩ := mem_vadd_finset.mp (mem_inter.mp hx).2
        obtain ⟨g₂, hg₂, rfl⟩ := mem_vadd_finset.mp (mem_inter.mp hy).2
        refine mem_vadd_finset.mpr ⟨g₁ + g₂, mem_sgFin.mpr (H.add_mem (mem_sgFin.mp hg₁) (mem_sgFin.mp hg₂)), ?_⟩
        simp only [vadd_eq_add]; abel
      obtain ⟨hH1le, hH1lt, _, heq1_1, heq2_1, heq3_1⟩ :=
        step_pair A₁ B₁ inter_subset_left inter_subset_left hA₁_ne hB₁_ne hA1B1_Q
      set H₁ := finStab (A₁ + B₁) with hH1_def
      change ((A ∪ B') + sgFin H).card + (A₁ + sgFin H₁).card + (B₁ + sgFin H₁).card <
        ((A ∪ B') + sgFin H₁).card + (sgFin H).card at heq1_1
      have coset_diff_ge : ∀ (x : G) (H' : AddSubgroup G), x ∈ A ∪ B' → H' ≤ H →
          (sgFin H).card - (((A ∪ B') ∩ (x +ᵥ sgFin H)) + sgFin H').card ≤
            ((A ∪ B') + sgFin H).card - ((A ∪ B') + sgFin H').card := by
        intro x H' hx hH'le
        let Q := x +ᵥ sgFin H
        have hQ_sub : Q ⊆ (A ∪ B') + sgFin H := by
          intro y hy
          obtain ⟨g, hg, rfl⟩ := mem_vadd_finset.mp hy
          exact mem_add.mpr ⟨x, hx, g, hg, rfl⟩
        have hQ_inter : ((A ∪ B') + sgFin H') ∩ Q = ((A ∪ B') ∩ Q) + sgFin H' := by
          ext y
          simp only [mem_inter, mem_add, mem_sgFin]
          constructor
          · rintro ⟨⟨u, hu, g, hg, rfl⟩, hyQ⟩
            refine ⟨u, ⟨hu, ?_⟩, g, hg, rfl⟩
            obtain ⟨h, hh, hxy⟩ := mem_vadd_finset.mp hyQ
            refine mem_vadd_finset.mpr ⟨h - g, mem_sgFin.mpr (H.sub_mem (mem_sgFin.mp hh) (hH'le hg)), ?_⟩
            simp only [vadd_eq_add] at hxy ⊢
            calc x + (h - g) = (x + h) - g := by abel
              _ = (u + g) - g := by rw [hxy]
              _ = u := by abel
          · rintro ⟨u, ⟨hu, huQ⟩, g, hg, rfl⟩
            refine ⟨⟨u, hu, g, hg, rfl⟩, ?_⟩
            obtain ⟨h, hh, rfl⟩ := mem_vadd_finset.mp huQ
            refine mem_vadd_finset.mpr ⟨h + g, mem_sgFin.mpr (H.add_mem (mem_sgFin.mp hh) (hH'le hg)), ?_⟩
            simp only [vadd_eq_add]; abel
        have hsub_sdiff : Q \ (((A ∪ B') ∩ Q) + sgFin H') ⊆
            ((A ∪ B') + sgFin H) \ ((A ∪ B') + sgFin H') := by
          intro y hy
          obtain ⟨hyQ, hynot⟩ := mem_sdiff.mp hy
          refine mem_sdiff.mpr ⟨hQ_sub hyQ, fun hy' => hynot ?_⟩
          rw [← hQ_inter]
          exact mem_inter.mpr ⟨hy', hyQ⟩
        have hcard_sdiff := card_le_card hsub_sdiff
        have hsub1 : ((A ∪ B') ∩ Q) + sgFin H' ⊆ Q := by
          rw [← hQ_inter]; exact inter_subset_right
        have hsub2 : (A ∪ B') + sgFin H' ⊆ (A ∪ B') + sgFin H :=
          add_subset_add_left (fun g hg => mem_sgFin.mpr (hH'le (mem_sgFin.mp hg)))
        rw [card_sdiff_of_subset hsub1, card_sdiff_of_subset hsub2] at hcard_sdiff
        simpa [Q, card_vadd_finset] using hcard_sdiff
      have hB₂_ne : B₂.Nonempty := by
        by_contra hB2e
        rw [not_nonempty_iff_eq_empty] at hB2e
        have hABa : (A ∪ B') ∩ (a +ᵥ sgFin H) = A₁ := by
          ext x
          simp only [mem_inter, mem_union, A₁]
          constructor
          · rintro ⟨hxA | hxB, hxQ⟩
            · exact ⟨hxA, hxQ⟩
            · have : x ∈ B₂ := mem_inter.mpr ⟨hxB, hxQ⟩
              rw [hB2e] at this; exact (notMem_empty x this).elim
          · rintro ⟨hxA, hxQ⟩; exact ⟨Or.inl hxA, hxQ⟩
        have hdiff := coset_diff_ge a H₁ (mem_union_left _ ha) hH1le
        rw [hABa] at hdiff
        have hle1 : (A₁ + sgFin H₁).card ≤ (sgFin H).card := by
          have hsub : A₁ + sgFin H₁ ⊆ a +ᵥ sgFin H := by
            intro y hy
            obtain ⟨u, hu, g, hg, rfl⟩ := mem_add.mp hy
            obtain ⟨h, hh, rfl⟩ := mem_vadd_finset.mp (mem_inter.mp hu).2
            refine mem_vadd_finset.mpr ⟨h + g, mem_sgFin.mpr (H.add_mem (mem_sgFin.mp hh) (hH1le (mem_sgFin.mp hg))), ?_⟩
            simp only [vadd_eq_add]; abel
          simpa [card_vadd_finset] using card_le_card hsub
        have hle2 : ((A ∪ B') + sgFin H₁).card ≤ ((A ∪ B') + sgFin H).card :=
          card_le_card (add_subset_add_left (fun g hg => mem_sgFin.mpr (hH1le (mem_sgFin.mp hg))))
        omega
      have hA₂_ne : A₂.Nonempty := by
        by_contra hA2e
        rw [not_nonempty_iff_eq_empty] at hA2e
        have hABb : (A ∪ B') ∩ (b +ᵥ sgFin H) = B₁ := by
          ext x
          simp only [mem_inter, mem_union, B₁]
          constructor
          · rintro ⟨hxA | hxB, hxQ⟩
            · have : x ∈ A₂ := mem_inter.mpr ⟨hxA, hxQ⟩
              rw [hA2e] at this; exact (notMem_empty x this).elim
            · exact ⟨hxB, hxQ⟩
          · rintro ⟨hxB, hxQ⟩; exact ⟨Or.inr hxB, hxQ⟩
        have hdiff := coset_diff_ge b H₁ (mem_union_right _ hb) hH1le
        rw [hABb] at hdiff
        have hle1 : (B₁ + sgFin H₁).card ≤ (sgFin H).card := by
          have hsub : B₁ + sgFin H₁ ⊆ b +ᵥ sgFin H := by
            intro y hy
            obtain ⟨u, hu, g, hg, rfl⟩ := mem_add.mp hy
            obtain ⟨h, hh, rfl⟩ := mem_vadd_finset.mp (mem_inter.mp hu).2
            refine mem_vadd_finset.mpr ⟨h + g, mem_sgFin.mpr (H.add_mem (mem_sgFin.mp hh) (hH1le (mem_sgFin.mp hg))), ?_⟩
            simp only [vadd_eq_add]; abel
          simpa [card_vadd_finset] using card_le_card hsub
        have hle2 : ((A ∪ B') + sgFin H₁).card ≤ ((A ∪ B') + sgFin H).card :=
          card_le_card (add_subset_add_left (fun g hg => mem_sgFin.mpr (hH1le (mem_sgFin.mp hg))))
        omega
      have hcos_ne : a +ᵥ sgFin H ≠ b +ᵥ sgFin H := by
        intro heq
        have hABa : (A ∪ B') ∩ (a +ᵥ sgFin H) = A₁ ∪ B₁ := by
          ext x
          simp only [mem_inter, mem_union, A₁, B₁, heq]
          tauto
        have hdiff := coset_diff_ge a H₁ (mem_union_left _ ha) hH1le
        rw [hABa] at hdiff
        have hunion_add : ((A₁ ∪ B₁) + sgFin H₁).card ≤ (A₁ + sgFin H₁).card + (B₁ + sgFin H₁).card := by
          rw [union_add]
          exact card_union_le _ _
        have hle1 : ((A₁ ∪ B₁) + sgFin H₁).card ≤ (sgFin H).card := by
          have hsub : (A₁ ∪ B₁) + sgFin H₁ ⊆ a +ᵥ sgFin H := by
            intro y hy
            obtain ⟨u, hu, g, hg, rfl⟩ := mem_add.mp hy
            have huQ : u ∈ a +ᵥ sgFin H := by
              rcases mem_union.mp hu with h1 | h2
              · exact (mem_inter.mp h1).2
              · rw [heq]; exact (mem_inter.mp h2).2
            obtain ⟨h, hh, rfl⟩ := mem_vadd_finset.mp huQ
            refine mem_vadd_finset.mpr ⟨h + g, mem_sgFin.mpr (H.add_mem (mem_sgFin.mp hh) (hH1le (mem_sgFin.mp hg))), ?_⟩
            simp only [vadd_eq_add]; abel
          simpa [card_vadd_finset] using card_le_card hsub
        have hle2 : ((A ∪ B') + sgFin H₁).card ≤ ((A ∪ B') + sgFin H).card :=
          card_le_card (add_subset_add_left (fun g hg => mem_sgFin.mpr (hH1le (mem_sgFin.mp hg))))
        omega
      have hA2B2_Q : A₂ + B₂ ⊆ (a + b) +ᵥ sgFin H := by
        intro z hz
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
        obtain ⟨g₁, hg₁, rfl⟩ := mem_vadd_finset.mp (mem_inter.mp hx).2
        obtain ⟨g₂, hg₂, rfl⟩ := mem_vadd_finset.mp (mem_inter.mp hy).2
        refine mem_vadd_finset.mpr ⟨g₁ + g₂, mem_sgFin.mpr (H.add_mem (mem_sgFin.mp hg₁) (mem_sgFin.mp hg₂)), ?_⟩
        simp only [vadd_eq_add]; abel
      obtain ⟨_, _, _, _, heq2_2, heq3_2⟩ :=
        step_pair A₂ B₂ inter_subset_left inter_subset_left hA₂_ne hB₂_ne hA2B2_Q
      let S := (a +ᵥ sgFin H) \ (A₁ ∪ B₂)
      let T := (b +ᵥ sgFin H) \ (A₂ ∪ B₁)
      have hcos_disj : Disjoint (a +ᵥ sgFin H) (b +ᵥ sgFin H) := by
        rw [disjoint_left]
        intro y hy1 hy2
        apply hcos_ne
        obtain ⟨g₁, hg₁, rfl⟩ := mem_vadd_finset.mp hy1
        obtain ⟨g₂, hg₂, hy2⟩ := mem_vadd_finset.mp hy2
        simp only [vadd_eq_add] at hy2
        ext z
        simp only [mem_vadd_finset, mem_sgFin, vadd_eq_add]
        constructor
        · rintro ⟨h, hh, rfl⟩
          refine ⟨h + g₂ - g₁, H.sub_mem (H.add_mem hh (mem_sgFin.mp hg₂)) (mem_sgFin.mp hg₁), ?_⟩
          calc b + (h + g₂ - g₁) = (b + g₂) + h - g₁ := by abel
            _ = (a + g₁) + h - g₁ := by rw [hy2]
            _ = a + h := by abel
        · rintro ⟨h, hh, rfl⟩
          refine ⟨h + g₁ - g₂, H.sub_mem (H.add_mem hh (mem_sgFin.mp hg₁)) (mem_sgFin.mp hg₂), ?_⟩
          calc a + (h + g₁ - g₂) = (a + g₁) + h - g₂ := by abel
            _ = (b + g₂) + h - g₂ := by rw [← hy2]
            _ = b + h := by abel
      have hST_disj : Disjoint S T := Disjoint.mono sdiff_subset sdiff_subset hcos_disj
      have hS_sub : S ⊆ ((A ∪ B') + sgFin H) \ (A ∪ B') := by
        intro y hy
        obtain ⟨hyQ, hynot⟩ := mem_sdiff.mp hy
        refine mem_sdiff.mpr ⟨?_, ?_⟩
        · obtain ⟨g, hg, rfl⟩ := mem_vadd_finset.mp hyQ
          exact mem_add.mpr ⟨a, mem_union_left _ ha, g, hg, rfl⟩
        · intro hyAB
          apply hynot
          rcases mem_union.mp hyAB with hyA | hyB
          · exact mem_union_left _ (mem_inter.mpr ⟨hyA, hyQ⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨hyB, hyQ⟩)
      have hT_sub : T ⊆ ((A ∪ B') + sgFin H) \ (A ∪ B') := by
        intro y hy
        obtain ⟨hyQ, hynot⟩ := mem_sdiff.mp hy
        refine mem_sdiff.mpr ⟨?_, ?_⟩
        · obtain ⟨g, hg, rfl⟩ := mem_vadd_finset.mp hyQ
          exact mem_add.mpr ⟨b, mem_union_right _ hb, g, hg, rfl⟩
        · intro hyAB
          apply hynot
          rcases mem_union.mp hyAB with hyA | hyB
          · exact mem_union_left _ (mem_inter.mpr ⟨hyA, hyQ⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨hyB, hyQ⟩)
      have h3_1 := heq3_1 S T hST_disj hS_sub hT_sub
      have h3_2 := heq3_2 S T hST_disj hS_sub hT_sub
      have hcover1 : (sgFin H).card ≤ S.card + A₁.card + B₂.card := by
        have hsub : a +ᵥ sgFin H ⊆ S ∪ (A₁ ∪ B₂) := by
          intro y hy
          by_cases h : y ∈ A₁ ∪ B₂
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, h⟩)
        have hc := card_le_card hsub
        rw [card_vadd_finset] at hc
        have := card_union_le S (A₁ ∪ B₂)
        have := card_union_le A₁ B₂
        omega
      have hcover2 : (sgFin H).card ≤ T.card + A₂.card + B₁.card := by
        have hsub : b +ᵥ sgFin H ⊆ T ∪ (A₂ ∪ B₁) := by
          intro y hy
          by_cases h : y ∈ A₂ ∪ B₁
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, h⟩)
        have hc := card_le_card hsub
        rw [card_vadd_finset] at hc
        have := card_union_le T (A₂ ∪ B₁)
        have := card_union_le A₂ B₁
        omega
      omega

theorem kneser (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) :
    (A + sgFin (finStab (A + B))).card + (B + sgFin (finStab (A + B))).card ≤
      (A + B).card + (sgFin (finStab (A + B))).card :=
  kneser_aux ((A + B).card + A.card) A B hA hB le_rfl

lemma sgFin_card_dvd_card_group (H : AddSubgroup G) : (sgFin H).card ∣ Fintype.card G := by
  have h := sgFin_card_dvd_card_of_le_finStab (S := (univ : Finset G)) (H := H) (by
    intro g _; change g +ᵥ (univ : Finset G) = univ; ext x; simp)
  simpa using h

end Kneser

/-! ### Section 2: ZMod (2*m) arithmetic, restricted sums, pair counts, Freiman 3/2, and |E| = m+1 -/

section RestrictedSums

lemma mod_two_mul_mod_two (a m : ℕ) : (a % (2 * m)) % 2 = a % 2 :=
  Nat.mod_mod_of_dvd a (dvd_mul_right 2 m)

lemma half_ne_zero {m : ℕ} (hm : 0 < m) : (m : ZMod (2 * m)) ≠ 0 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
  omega

lemma half_add_half (m : ℕ) : (m : ZMod (2 * m)) + (m : ZMod (2 * m)) = 0 := by
  rw [← Nat.cast_add, show m + m = 2 * m by omega, ZMod.natCast_self]

lemma two_mul_eq_zero_iff {m : ℕ} (hm : 0 < m) (x : ZMod (2 * m)) :
    x + x = 0 ↔ x = 0 ∨ x = (m : ZMod (2 * m)) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_add, ZMod.val_zero] at hv
    have hlt := ZMod.val_lt x
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hv
    have hq2 : q < 2 := by nlinarith
    have hcases : x.val = 0 ∨ x.val = m := by
      interval_cases q <;> omega
    rcases hcases with h0 | hm'
    · left; exact ZMod.val_injective (2 * m) (by rw [h0, ZMod.val_zero])
    · right; exact ZMod.val_injective (2 * m) (by rw [hm', ZMod.val_natCast_of_lt (by omega)])
  · rintro (rfl | rfl)
    · simp
    · exact half_add_half m

lemma card_filter_double_eq_le {m : ℕ} [NeZero (2 * m)] (hm : 0 < m) (s : ZMod (2 * m)) :
    (univ.filter (fun x : ZMod (2 * m) => x + x = s)).card ≤ 2 := by
  let S := univ.filter (fun x : ZMod (2 * m) => x + x = s)
  change S.card ≤ 2
  rcases S.eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · rw [h, card_empty]; omega
  have hx₀' : x₀ + x₀ = s := (mem_filter.mp hx₀).2
  have hsub : S ⊆ {x₀, x₀ + (m : ZMod (2 * m))} := by
    intro x hx
    have hx' : x + x = s := (mem_filter.mp hx).2
    have hdiff : (x - x₀) + (x - x₀) = 0 := by
      calc (x - x₀) + (x - x₀) = (x + x) - (x₀ + x₀) := by abel
        _ = s - s := by rw [hx', hx₀']
        _ = 0 := sub_self s
    rcases (two_mul_eq_zero_iff hm (x - x₀)).mp hdiff with h0 | hm'
    · exact mem_insert.mpr (Or.inl (sub_eq_zero.mp h0))
    · refine mem_insert_of_mem (mem_singleton.mpr ?_)
      calc x = x₀ + (x - x₀) := by abel
        _ = x₀ + (m : ZMod (2 * m)) := by rw [hm']
  exact (card_le_card hsub).trans (card_le_two)

/-- k-fold restricted subset sumset in a finite abelian group. -/
def sig {G : Type} [AddCommGroup G] [DecidableEq G] (k : ℕ) (D : Finset G) : Finset G :=
  (D.powersetCard k).image (fun X => ∑ x ∈ X, x)

lemma mem_sig {G : Type} [AddCommGroup G] [DecidableEq G] {k : ℕ} {D : Finset G} {s : G} :
    s ∈ sig k D ↔ ∃ X ⊆ D, X.card = k ∧ ∑ x ∈ X, x = s := by
  simp [sig, mem_powersetCard, and_assoc]

lemma mem_sig_two {G : Type} [AddCommGroup G] [DecidableEq G] {D : Finset G} {s : G} :
    s ∈ sig 2 D ↔ ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ a + b = s := by
  rw [mem_sig]
  constructor
  · rintro ⟨X, hXD, hXcard, hXsum⟩
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hXcard
    refine ⟨a, hXD (by simp), b, hXD (by simp), hab, ?_⟩
    simpa [sum_pair hab] using hXsum
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    refine ⟨{a, b}, ?_, card_pair hab, sum_pair hab⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx'
    · exact ha
    · rw [mem_singleton.mp hx']; exact hb

lemma sig_mono_subset {G : Type} [AddCommGroup G] [DecidableEq G] {k : ℕ} {A B : Finset G}
    (h : A ⊆ B) : sig k A ⊆ sig k B := by
  intro s hs
  obtain ⟨X, hXA, hXc, hXs⟩ := mem_sig.mp hs
  exact mem_sig.mpr ⟨X, hXA.trans h, hXc, hXs⟩

lemma vadd_sig_erase_subset_sig_succ {G : Type} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} {D : Finset G} {w : G} (hw : w ∈ D) :
    w +ᵥ sig k (D.erase w) ⊆ sig (k + 1) D := by
  intro s hs
  obtain ⟨u, hu, rfl⟩ := mem_vadd_finset.mp hs
  obtain ⟨X, hXsub, hXc, hXs⟩ := mem_sig.mp hu
  have hwX : w ∉ X := fun hm => (mem_erase.mp (hXsub hm)).1 rfl
  refine mem_sig.mpr ⟨insert w X, insert_subset hw (hXsub.trans (erase_subset _ _)), ?_, ?_⟩
  · rw [card_insert_of_notMem hwX, hXc]
  · rw [sum_insert hwX, hXs, vadd_eq_add]

lemma sig_two_eq_univ_of_card_ge {m : ℕ} [NeZero (2 * m)] (hm : 0 < m)
    {E : Finset (ZMod (2 * m))} (hE : m + 2 ≤ E.card) : sig 2 E = univ := by
  refine eq_univ_iff_forall.mpr fun s => ?_
  let F := E.image (fun x => s - x)
  have hFcard : F.card = E.card :=
    card_image_of_injective _ (fun a b h => sub_right_inj.mp h)
  have hinter : 4 ≤ (E ∩ F).card := by
    have hu : (E ∪ F).card ≤ 2 * m := by
      simpa [ZMod.card] using card_le_univ (E ∪ F)
    have hci := card_union_add_card_inter E F
    omega
  let B := univ.filter (fun x : ZMod (2 * m) => x + x = s)
  have hB : B.card ≤ 2 := card_filter_double_eq_le hm s
  have hdiff : ((E ∩ F) \ B).Nonempty := by
    rw [← card_pos]
    have := card_sdiff_add_card_inter (E ∩ F) B
    have := card_le_card (inter_subset_right (s₁ := E ∩ F) (s₂ := B))
    omega
  obtain ⟨x, hx⟩ := hdiff
  obtain ⟨hxEF, hxB⟩ := mem_sdiff.mp hx
  obtain ⟨hxE, hxF⟩ := mem_inter.mp hxEF
  obtain ⟨y, hyE, hys⟩ := mem_image.mp hxF
  have hne : x ≠ y := by
    intro hxy
    subst hxy
    apply hxB
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    calc x + x = (s - x) + x := by rw [hys]
      _ = s := sub_add_cancel s x
  exact mem_sig_two.mpr ⟨x, hxE, y, hyE, hne, by rw [← hys]; abel⟩

/-- Elements of D that belong to a non-diagonal pair summing to s. -/
def pairFilter {G : Type} [AddCommGroup G] [DecidableEq G] (D : Finset G) (s : G) : Finset G :=
  D.filter (fun x => s - x ∈ D ∧ x ≠ s - x)

/-- Number of unordered disjoint pairs in D summing to s. -/
def pairCount {G : Type} [AddCommGroup G] [DecidableEq G] (D : Finset G) (s : G) : ℕ :=
  (pairFilter D s).card / 2

lemma extract_from_symmetric {G : Type} [AddCommGroup G] [DecidableEq G] (s : G) :
    ∀ n : ℕ, ∀ S : Finset G, S.card ≤ n → (∀ x ∈ S, s - x ∈ S ∧ x ≠ s - x) →
      2 ∣ S.card ∧ ∀ r : ℕ, 2 * r ≤ S.card →
        ∃ P ⊆ S, P.card = 2 * r ∧ ∑ x ∈ P, x = r • s := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hSn hsym
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · refine ⟨by simp, fun r hr => ?_⟩
      have hr0 : r = 0 := by simp at hr; omega
      subst hr0
      exact ⟨∅, Subset.rfl, by simp, by simp⟩
    obtain ⟨hy, hxy⟩ := hsym x hx
    let y := s - x
    let S' := (S.erase x).erase y
    have hy_er : y ∈ S.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
    have hxy' : x ≠ y := hxy
    have hS'_card : S'.card + 2 = S.card := by
      have h1 : S'.card + 1 = (S.erase x).card := card_erase_add_one hy_er
      have h2 : (S.erase x).card + 1 = S.card := card_erase_add_one hx
      omega
    have hS'_sym : ∀ z ∈ S', s - z ∈ S' ∧ z ≠ s - z := by
      intro z hz
      have hzS : z ∈ S := mem_of_mem_erase (mem_of_mem_erase hz)
      have hzy : z ≠ y := (mem_erase.mp hz).1
      have hzx : z ≠ x := (mem_erase.mp (mem_of_mem_erase hz)).1
      obtain ⟨hszS, hzne⟩ := hsym z hzS
      refine ⟨mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hszS⟩⟩, hzne⟩
      · intro heq
        apply hzx
        calc z = s - (s - z) := by abel
          _ = s - y := by rw [heq]
          _ = x := by simp [y]
      · intro heq
        apply hzy
        calc z = s - (s - z) := by abel
          _ = s - x := by rw [heq]
    obtain ⟨hdvd', hex'⟩ := ih (S'.card) (by omega) S' le_rfl hS'_sym
    refine ⟨?_, ?_⟩
    · obtain ⟨q, hq⟩ := hdvd'
      exact ⟨q + 1, by omega⟩
    · intro r hr
      cases r with
      | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
      | succ r' =>
        obtain ⟨P', hP'sub, hP'c, hP's⟩ := hex' r' (by omega)
        have hxP' : x ∉ P' := fun hm => (mem_erase.mp (mem_of_mem_erase (hP'sub hm))).1 rfl
        have hyP' : y ∉ P' := fun hm => (mem_erase.mp (hP'sub hm)).1 rfl
        refine ⟨insert x (insert y P'), ?_, ?_, ?_⟩
        · exact insert_subset hx (insert_subset hy (hP'sub.trans ((erase_subset _ _).trans (erase_subset _ _))))
        · rw [card_insert_of_notMem (by simp [hxy', hxP']), card_insert_of_notMem hyP', hP'c]
          omega
        · rw [sum_insert (by simp [hxy', hxP']), sum_insert hyP', hP's, succ_nsmul']
          simp only [y]
          abel

lemma two_mul_pairCount {G : Type} [AddCommGroup G] [DecidableEq G] (D : Finset G) (s : G) :
    2 * pairCount D s = (pairFilter D s).card := by
  have hsym : ∀ x ∈ pairFilter D s, s - x ∈ pairFilter D s ∧ x ≠ s - x := by
    intro x hx
    obtain ⟨hxD, hsxD, hne⟩ := mem_filter.mp hx
    refine ⟨mem_filter.mpr ⟨hsxD, ?_, ?_⟩, hne⟩
    · simpa using hxD
    · intro heq; apply hne; simpa using heq.symm
  have hdvd := (extract_from_symmetric s (pairFilter D s).card (pairFilter D s) le_rfl hsym).1
  exact Nat.mul_div_cancel' hdvd

lemma two_mul_pairCount_le {G : Type} [AddCommGroup G] [DecidableEq G] (D : Finset G) (s : G) :
    2 * pairCount D s ≤ D.card := by
  rw [two_mul_pairCount]
  exact card_le_card (filter_subset _ _)

lemma pairCount_le_half {G : Type} [AddCommGroup G] [DecidableEq G] (D : Finset G) (s : G) :
    pairCount D s ≤ D.card / 2 := by
  have := two_mul_pairCount_le D s
  omega

lemma mem_sig_two_iff_pairCount_pos {G : Type} [AddCommGroup G] [DecidableEq G]
    (D : Finset G) (s : G) : s ∈ sig 2 D ↔ 1 ≤ pairCount D s := by
  have h2 := two_mul_pairCount D s
  rw [mem_sig_two]
  constructor
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    have ha_in : a ∈ pairFilter D (a + b) := mem_filter.mpr ⟨ha, by simpa using hb, by simpa using hab⟩
    have hpos : 0 < (pairFilter D (a + b)).card := card_pos.mpr ⟨a, ha_in⟩
    omega
  · intro h1
    have hpos : 0 < (pairFilter D s).card := by omega
    obtain ⟨a, ha⟩ := card_pos.mp hpos
    obtain ⟨haD, hsaD, hne⟩ := mem_filter.mp ha
    exact ⟨a, haD, s - a, hsaD, hne, by abel⟩

lemma sum_two_mul_pairCount {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) : ∑ s : G, 2 * pairCount D s = D.card * (D.card - 1) := by
  have hstep : ∀ s : G, 2 * pairCount D s =
      (D.offDiag.filter (fun p => p.1 + p.2 = s)).card := by
    intro s
    rw [two_mul_pairCount]
    refine card_bij (fun x _ => (x, s - x)) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxD, hsxD, hne⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hxD, hsxD, hne⟩, by rw [add_comm]; exact sub_add_cancel s x⟩
    · intro x₁ _ x₂ _ h
      exact (Prod.mk.inj h).1
    · intro p hp
      obtain ⟨hpO, hps⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2, hne⟩ := mem_offDiag.mp hpO
      have hp2eq : p.2 = s - p.1 := eq_sub_of_add_eq' hps
      refine ⟨p.1, mem_filter.mpr ⟨hp1, hp2eq ▸ hp2, hp2eq ▸ hne⟩, ?_⟩
      exact Prod.ext rfl hp2eq.symm
  simp_rw [hstep]
  have hsum := sum_card_fiberwise_eq_card_filter D.offDiag (univ : Finset G) (fun p => p.1 + p.2)
  rw [filter_true_of_mem (fun _ _ => mem_univ _)] at hsum
  rw [hsum, offDiag_card]
  cases hc : D.card with
  | zero => simp
  | succ k => rw [Nat.mul_succ, Nat.add_sub_cancel]; simp

lemma sum_pairCount {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (D : Finset G) :
    2 * ∑ s : G, pairCount D s = D.card * (D.card - 1) := by
  rw [mul_sum]
  exact sum_two_mul_pairCount D

lemma sum_pairCount_sig_two {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) : 2 * ∑ s ∈ sig 2 D, pairCount D s = D.card * (D.card - 1) := by
  rw [← sum_pairCount]
  congr 1
  refine sum_subset (subset_univ _) ?_
  intro s _ hs
  by_contra hne
  exact hs ((mem_sig_two_iff_pairCount_pos D s).mpr (Nat.pos_of_ne_zero hne))

lemma extract_pairs {G : Type} [AddCommGroup G] [DecidableEq G]
    {D F : Finset G} {s : G} {r : ℕ} (hr : r + F.card ≤ pairCount D s) :
    ∃ P ⊆ D \ F, P.card = 2 * r ∧ ∑ x ∈ P, x = r • s := by
  let S := (pairFilter D s).filter (fun x => x ∉ F ∧ s - x ∉ F)
  have hSsub : S ⊆ D \ F := by
    intro x hx
    obtain ⟨hxP, hxF, _⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp hxP).1, hxF⟩
  have hSsym : ∀ x ∈ S, s - x ∈ S ∧ x ≠ s - x := by
    intro x hx
    obtain ⟨hxP, hxF, hsxF⟩ := mem_filter.mp hx
    obtain ⟨hxD, hsxD, hne⟩ := mem_filter.mp hxP
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hsxD, by simpa using hxD,
      fun e => hne (by simpa using e.symm)⟩, hsxF, by simpa using hxF⟩, hne⟩
  have hbad_sub : pairFilter D s \ S ⊆ F ∪ F.image (fun y => s - y) := by
    intro x hx
    obtain ⟨hxP, hxS⟩ := mem_sdiff.mp hx
    by_cases h1 : x ∈ F
    · exact mem_union_left _ h1
    · refine mem_union_right _ (mem_image.mpr ⟨s - x, ?_, by abel⟩)
      by_contra h2
      exact hxS (mem_filter.mpr ⟨hxP, h1, h2⟩)
  have hbad_card : (pairFilter D s \ S).card ≤ 2 * F.card := by
    have h1 := card_le_card hbad_sub
    have h2 := card_union_le F (F.image (fun y => s - y))
    have h3 : (F.image (fun y => s - y)).card ≤ F.card := card_image_le
    omega
  have hS_ge : 2 * r ≤ S.card := by
    have h1 : (pairFilter D s \ S).card + S.card = (pairFilter D s).card :=
      card_sdiff_add_card_eq_card (filter_subset (fun x => x ∉ F ∧ s - x ∉ F) (pairFilter D s))
    have h2 := two_mul_pairCount D s
    omega
  obtain ⟨P, hPS, hPc, hPs⟩ := (extract_from_symmetric s S.card S le_rfl hSsym).2 r hS_ge
  exact ⟨P, hPS.trans hSsub, hPc, hPs⟩

/-- Elements with at least r disjoint pairs in D summing to them. -/
noncomputable def Tset {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (r : ℕ) (D : Finset G) : Finset G :=
  univ.filter (fun s => r ≤ pairCount D s)

lemma mem_Tset {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {r : ℕ} {D : Finset G} {s : G} : s ∈ Tset r D ↔ r ≤ pairCount D s := by
  simp [Tset]

lemma add_Tset2_subset_sig_three {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) : D + Tset 2 D ⊆ sig 3 D := by
  intro z hz
  obtain ⟨a, ha, s, hs, rfl⟩ := mem_add.mp hz
  have hps : 1 + ({a} : Finset G).card ≤ pairCount D s := by
    simpa using mem_Tset.mp hs
  obtain ⟨P, hPsub, hPc, hPs⟩ := extract_pairs hps
  have haP : a ∉ P := fun hm => (mem_sdiff.mp (hPsub hm)).2 (mem_singleton_self a)
  refine mem_sig.mpr ⟨insert a P, insert_subset ha (hPsub.trans sdiff_subset), ?_, ?_⟩
  · rw [card_insert_of_notMem haP, hPc]
  · rw [sum_insert haP, hPs, one_smul]

lemma sig_two_add_Tset3_subset_sig_four {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) : sig 2 D + Tset 3 D ⊆ sig 4 D := by
  intro z hz
  obtain ⟨u, hu, s, hs, rfl⟩ := mem_add.mp hz
  obtain ⟨X, hXD, hXc, hXs⟩ := mem_sig.mp hu
  have hps : 1 + X.card ≤ pairCount D s := by
    have := mem_Tset.mp hs; omega
  obtain ⟨P, hPsub, hPc, hPs⟩ := extract_pairs hps
  have hdisj : Disjoint X P := disjoint_left.mpr fun x hxX hxP => (mem_sdiff.mp (hPsub hxP)).2 hxX
  refine mem_sig.mpr ⟨X ∪ P, union_subset hXD (hPsub.trans sdiff_subset), ?_, ?_⟩
  · rw [card_union_of_disjoint hdisj, hXc, hPc]
  · rw [sum_union hdisj, hXs, hPs, one_smul]

lemma shift_sig_two_subset_sig_even {G : Type} [AddCommGroup G] [DecidableEq G]
    {D : Finset G} {s₁ : G} {k : ℕ} (hk : 1 ≤ k) (hp : k + 1 ≤ pairCount D s₁) :
    ((k - 1) • s₁) +ᵥ sig 2 D ⊆ sig (2 * k) D := by
  intro z hz
  obtain ⟨u, hu, rfl⟩ := mem_vadd_finset.mp hz
  obtain ⟨X, hXD, hXc, hXs⟩ := mem_sig.mp hu
  have hps : (k - 1) + X.card ≤ pairCount D s₁ := by omega
  obtain ⟨P, hPsub, hPc, hPs⟩ := extract_pairs hps
  have hdisj : Disjoint X P := disjoint_left.mpr fun x hxX hxP => (mem_sdiff.mp (hPsub hxP)).2 hxX
  refine mem_sig.mpr ⟨X ∪ P, union_subset hXD (hPsub.trans sdiff_subset), ?_, ?_⟩
  · rw [card_union_of_disjoint hdisj, hXc, hPc]; omega
  · rw [sum_union hdisj, hXs, hPs, vadd_eq_add, add_comm]

lemma shift_sig_two_erase_subset_sig_odd {G : Type} [AddCommGroup G] [DecidableEq G]
    {D : Finset G} {s₁ : G} {k : ℕ} (hk : 1 ≤ k) (hp : k + 1 ≤ pairCount D s₁)
    (hcard : 2 * (k + 1) < D.card) :
    ∃ w ∈ D, (w + (k - 1) • s₁) +ᵥ sig 2 (D.erase w) ⊆ sig (2 * k + 1) D := by
  by_cases hpf : (pairFilter D s₁).card < D.card
  · obtain ⟨w, hwD, hwP⟩ := exists_mem_notMem_of_card_lt_card hpf
    refine ⟨w, hwD, ?_⟩
    have hsub_pf : pairFilter D s₁ ⊆ pairFilter (D.erase w) s₁ := by
      intro x hx
      obtain ⟨hxD, hsxD, hne⟩ := mem_filter.mp hx
      have hxw : x ≠ w := fun e => hwP (e ▸ hx)
      have hsxw : s₁ - x ≠ w := by
        intro e
        apply hwP
        rw [← e]
        exact mem_filter.mpr ⟨hsxD, by simpa using hxD, fun h => hne (by simpa using h.symm)⟩
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hxw, hxD⟩, mem_erase.mpr ⟨hsxw, hsxD⟩, hne⟩
    have hp_er : k + 1 ≤ pairCount (D.erase w) s₁ := by
      have h1 := two_mul_pairCount D s₁
      have h2 := two_mul_pairCount (D.erase w) s₁
      have h3 := card_le_card hsub_pf
      omega
    have h1 := shift_sig_two_subset_sig_even (D := D.erase w) hk hp_er
    have h2 := vadd_sig_erase_subset_sig_succ (k := 2 * k) hwD
    intro z hz
    obtain ⟨u, hu, rfl⟩ := mem_vadd_finset.mp hz
    apply h2
    refine mem_vadd_finset.mpr ⟨(k - 1) • s₁ + u, h1 (mem_vadd_finset.mpr ⟨u, hu, rfl⟩), ?_⟩
    simp only [vadd_eq_add]; abel
  · have h2 := two_mul_pairCount D s₁
    have h3 : (pairFilter D s₁).card ≤ D.card := card_le_card (filter_subset _ _)
    have hp2 : k + 2 ≤ pairCount D s₁ := by omega
    obtain ⟨w, hwD⟩ := card_pos.mp (by omega : 0 < D.card)
    refine ⟨w, hwD, ?_⟩
    intro z hz
    obtain ⟨u, hu, rfl⟩ := mem_vadd_finset.mp hz
    obtain ⟨X, hXsub, hXc, hXs⟩ := mem_sig.mp hu
    have hwX : w ∉ X := fun hm => (mem_erase.mp (hXsub hm)).1 rfl
    let F := insert w X
    have hFc : F.card = 3 := by rw [card_insert_of_notMem hwX, hXc]
    have hps : (k - 1) + F.card ≤ pairCount D s₁ := by omega
    obtain ⟨P, hPsub, hPc, hPs⟩ := extract_pairs hps
    have hdisj : Disjoint F P :=
      disjoint_left.mpr fun x hxF hxP => (mem_sdiff.mp (hPsub hxP)).2 hxF
    refine mem_sig.mpr ⟨F ∪ P, union_subset (insert_subset hwD (hXsub.trans (erase_subset _ _)))
      (hPsub.trans sdiff_subset), ?_, ?_⟩
    · rw [card_union_of_disjoint hdisj, hFc, hPc]; omega
    · rw [sum_union hdisj, sum_insert hwX, hXs, hPs, vadd_eq_add]; abel

lemma shift_D_add_Tset2_subset_sig_odd {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {D : Finset G} {s₁ : G} {k : ℕ} (hk : 1 ≤ k) (hp : k = 1 ∨ k + 2 ≤ pairCount D s₁) :
    ((k - 1) • s₁) +ᵥ (D + Tset 2 D) ⊆ sig (2 * k + 1) D := by
  intro z hz
  obtain ⟨u, hu, rfl⟩ := mem_vadd_finset.mp hz
  have hu3 : u ∈ sig 3 D := add_Tset2_subset_sig_three D hu
  rcases hp with rfl | hp'
  · simpa using hu3
  · obtain ⟨X, hXD, hXc, hXs⟩ := mem_sig.mp hu3
    have hps : (k - 1) + X.card ≤ pairCount D s₁ := by omega
    obtain ⟨P, hPsub, hPc, hPs⟩ := extract_pairs hps
    have hdisj : Disjoint X P := disjoint_left.mpr fun x hxX hxP => (mem_sdiff.mp (hPsub hxP)).2 hxX
    refine mem_sig.mpr ⟨X ∪ P, union_subset hXD (hPsub.trans sdiff_subset), ?_, ?_⟩
    · rw [card_union_of_disjoint hdisj, hXc, hPc]; omega
    · rw [sum_union hdisj, hXs, hPs, vadd_eq_add, add_comm]

lemma shift_sig_two_add_Tset3_subset_sig_even {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {D : Finset G} {s₁ : G} {k : ℕ} (hk : 2 ≤ k) (hp : k = 2 ∨ k + 2 ≤ pairCount D s₁) :
    ((k - 2) • s₁) +ᵥ (sig 2 D + Tset 3 D) ⊆ sig (2 * k) D := by
  intro z hz
  obtain ⟨u, hu, rfl⟩ := mem_vadd_finset.mp hz
  have hu4 : u ∈ sig 4 D := sig_two_add_Tset3_subset_sig_four D hu
  rcases hp with rfl | hp'
  · simpa using hu4
  · obtain ⟨X, hXD, hXc, hXs⟩ := mem_sig.mp hu4
    have hps : (k - 2) + X.card ≤ pairCount D s₁ := by omega
    obtain ⟨P, hPsub, hPc, hPs⟩ := extract_pairs hps
    have hdisj : Disjoint X P := disjoint_left.mpr fun x hxX hxP => (mem_sdiff.mp (hPsub hxP)).2 hxX
    refine mem_sig.mpr ⟨X ∪ P, union_subset hXD (hPsub.trans sdiff_subset), ?_, ?_⟩
    · rw [card_union_of_disjoint hdisj, hXc, hPc]; omega
    · rw [sum_union hdisj, hXs, hPs, vadd_eq_add, add_comm]

/-- Counting lower bound on |Tset r D| when pairCount is supported on S (with S ⊇ sig 2 D). -/
lemma card_Tset_lower {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D S : Finset G) (r M : ℕ) (hS : sig 2 D ⊆ S) (hScard : S.card ≤ M)
    (hr : 1 ≤ r) :
    D.card * (D.card - 1) ≤
      2 * (D.card / 2) * (Tset r D).card + 2 * (r - 1) * (M - (Tset r D).card) := by
  have hTsub : Tset r D ⊆ S := by
    intro s hs
    apply hS
    rw [mem_sig_two_iff_pairCount_pos]
    have := mem_Tset.mp hs
    omega
  have hsum : ∑ s ∈ S, pairCount D s = ∑ s ∈ sig 2 D, pairCount D s := by
    refine (sum_subset hS ?_).symm
    intro s _ hs
    by_contra hne
    exact hs ((mem_sig_two_iff_pairCount_pos D s).mpr (Nat.pos_of_ne_zero hne))
  have htot : 2 * ∑ s ∈ S, pairCount D s = D.card * (D.card - 1) := by
    rw [hsum, sum_pairCount_sig_two]
  have hsplit : ∑ s ∈ S, pairCount D s =
      (∑ s ∈ Tset r D, pairCount D s) + (∑ s ∈ S \ Tset r D, pairCount D s) := by
    rw [add_comm, sum_sdiff hTsub]
  have h1 : ∑ s ∈ Tset r D, pairCount D s ≤ (Tset r D).card * (D.card / 2) := by
    calc ∑ s ∈ Tset r D, pairCount D s
        ≤ ∑ _s ∈ Tset r D, (D.card / 2) := sum_le_sum (fun s _ => pairCount_le_half D s)
      _ = (Tset r D).card * (D.card / 2) := by simp
  have h2 : ∑ s ∈ S \ Tset r D, pairCount D s ≤ (S \ Tset r D).card * (r - 1) := by
    calc ∑ s ∈ S \ Tset r D, pairCount D s
        ≤ ∑ _s ∈ S \ Tset r D, (r - 1) := by
          refine sum_le_sum fun s hs => ?_
          have hnot : ¬ (r ≤ pairCount D s) := by
            intro h; exact (mem_sdiff.mp hs).2 (mem_Tset.mpr h)
          omega
      _ = (S \ Tset r D).card * (r - 1) := by simp
  have h3 : (S \ Tset r D).card ≤ M - (Tset r D).card := by
    rw [card_sdiff_of_subset hTsub]; omega
  have hTleM : (Tset r D).card ≤ M := (card_le_card hTsub).trans hScard
  nlinarith

lemma exists_pairCount_ge {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D S : Finset G) (r : ℕ) (hS : sig 2 D ⊆ S)
    (hlt : 2 * r * S.card < D.card * (D.card - 1)) :
    ∃ s : G, r + 1 ≤ pairCount D s := by
  by_contra! hall
  have hsum : ∑ s ∈ S, pairCount D s ≤ S.card * r := by
    calc ∑ s ∈ S, pairCount D s
        ≤ ∑ _s ∈ S, r := sum_le_sum (fun s _ => Nat.le_of_lt_succ (hall s))
      _ = S.card * r := by simp
  have heq : ∑ s ∈ S, pairCount D s = ∑ s ∈ sig 2 D, pairCount D s := by
    refine (sum_subset hS ?_).symm
    intro s _ hs
    by_contra hne
    exact hs ((mem_sig_two_iff_pairCount_pos D s).mpr (Nat.pos_of_ne_zero hne))
  have htot := sum_pairCount_sig_two D
  rw [← heq] at htot
  nlinarith

/-- Freiman 3/2 lemma for restricted sumset sig 2 E:
If 2 * |sig 2 E| < 3 * |E| - 4, then K = E - E is a subgroup with
(|K| - 1) * (2*|E| - 2 - |sig 2 E|) ≤ |E| * (|E| - 1). -/
lemma freiman_sig_two {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (E : Finset G) (hE : E.Nonempty) (hsmall : 2 * (sig 2 E).card + 4 < 3 * E.card) :
    ∃ K : AddSubgroup G, (∃ e₀ ∈ E, E ⊆ e₀ +ᵥ sgFin K) ∧
      ((sgFin K).card - 1) * (2 * E.card - 2 - (sig 2 E).card) ≤ E.card * (E.card - 1) := by
  have hinter : ∀ x ∈ E, ∀ y ∈ E,
      2 * E.card - 2 - (sig 2 E).card ≤ (E ∩ ((y - x) +ᵥ E)).card := by
    intro x hx y hy
    let U := x +ᵥ (E.erase x)
    let V := y +ᵥ (E.erase y)
    have hUsub : U ⊆ sig 2 E := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := mem_vadd_finset.mp hz
      obtain ⟨hne, huE⟩ := mem_erase.mp hu
      exact mem_sig_two.mpr ⟨x, hx, u, huE, hne.symm, rfl⟩
    have hVsub : V ⊆ sig 2 E := by
      intro z hz
      obtain ⟨v, hv, rfl⟩ := mem_vadd_finset.mp hz
      obtain ⟨hne, hvE⟩ := mem_erase.mp hv
      exact mem_sig_two.mpr ⟨y, hy, v, hvE, hne.symm, rfl⟩
    have hUc : U.card = E.card - 1 := by rw [card_vadd_finset, card_erase_of_mem hx]
    have hVc : V.card = E.card - 1 := by rw [card_vadd_finset, card_erase_of_mem hy]
    have hUV : 2 * E.card - 2 - (sig 2 E).card ≤ (U ∩ V).card := by
      have h1 := card_union_add_card_inter U V
      have h2 : (U ∪ V).card ≤ (sig 2 E).card := card_le_card (union_subset hUsub hVsub)
      have hEpos : 1 ≤ E.card := card_pos.mpr hE
      omega
    refine hUV.trans ?_
    have hmap : (-x) +ᵥ (U ∩ V) ⊆ E ∩ ((y - x) +ᵥ E) := by
      intro u hu
      obtain ⟨z, hz, rfl⟩ := mem_vadd_finset.mp hu
      obtain ⟨hzU, hzV⟩ := mem_inter.mp hz
      obtain ⟨u', hu', hzu⟩ := mem_vadd_finset.mp hzU
      obtain ⟨v', hv', hzv⟩ := mem_vadd_finset.mp hzV
      simp only [vadd_eq_add] at hzu hzv ⊢
      have hu_eq : -x + z = u' := by rw [← hzu]; abel
      refine mem_inter.mpr ⟨hu_eq ▸ mem_of_mem_erase hu', ?_⟩
      refine mem_vadd_finset.mpr ⟨v', mem_of_mem_erase hv', ?_⟩
      simp only [vadd_eq_add]
      calc (y - x) + v' = -x + (y + v') := by abel
        _ = -x + z := by rw [hzv]
    simpa [card_vadd_finset] using card_le_card hmap
  have hinter_diff : ∀ δ ∈ E - E,
      2 * E.card - 2 - (sig 2 E).card ≤ (E ∩ (δ +ᵥ E)).card := by
    intro δ hδ
    obtain ⟨y, hy, x, hx, rfl⟩ := mem_sub.mp hδ
    exact hinter x hx y hy
  -- Prove E - E is closed under addition
  let K : AddSubgroup G :=
    { carrier := {δ : G | δ ∈ E - E}
      zero_mem' := by
        obtain ⟨e₀, he₀⟩ := hE
        exact mem_sub.mpr ⟨e₀, he₀, e₀, he₀, sub_self e₀⟩
      neg_mem' := by
        intro δ hδ
        obtain ⟨y, hy, x, hx, rfl⟩ := mem_sub.mp hδ
        exact mem_sub.mpr ⟨x, hx, y, hy, by abel⟩
      add_mem' := by
        intro δ₁ δ₂ h₁ h₂
        have hneg2 : -δ₂ ∈ E - E := by
          obtain ⟨y, hy, x, hx, rfl⟩ := mem_sub.mp h₂
          exact mem_sub.mpr ⟨x, hx, y, hy, by abel⟩
        have hc1 := hinter_diff δ₁ h₁
        have hc2 := hinter_diff (-δ₂) hneg2
        have hne : ((E ∩ (δ₁ +ᵥ E)) ∩ (E ∩ ((-δ₂) +ᵥ E))).Nonempty := by
          rw [← card_pos]
          have h1 := card_union_add_card_inter (E ∩ (δ₁ +ᵥ E)) (E ∩ ((-δ₂) +ᵥ E))
          have h2 : ((E ∩ (δ₁ +ᵥ E)) ∪ (E ∩ ((-δ₂) +ᵥ E))).card ≤ E.card :=
            card_le_card (union_subset inter_subset_left inter_subset_left)
          omega
        obtain ⟨a, ha⟩ := hne
        obtain ⟨ha1, ha2⟩ := mem_inter.mp ha
        obtain ⟨u, huE, hua⟩ := mem_vadd_finset.mp (mem_inter.mp ha1).2
        obtain ⟨v, hvE, hva⟩ := mem_vadd_finset.mp (mem_inter.mp ha2).2
        simp only [vadd_eq_add] at hua hva
        refine mem_sub.mpr ⟨v, hvE, u, huE, ?_⟩
        calc v - u = (-δ₂ + v) - (-δ₂) - u := by abel
          _ = a + δ₂ - u := by rw [hva]; abel
          _ = (δ₁ + u) + δ₂ - u := by rw [← hua]
          _ = δ₁ + δ₂ := by abel }
  have hKeq : sgFin K = E - E := by
    ext δ; simp only [mem_sgFin]; rfl
  have ⟨e₀, he₀⟩ := hE
  refine ⟨K, ⟨e₀, he₀, ?_⟩, ?_⟩
  · intro x hx
    refine mem_vadd_finset.mpr ⟨x - e₀, mem_sgFin.mpr ?_, by simp [vadd_eq_add]⟩
    exact mem_sub.mpr ⟨x, hx, e₀, he₀, rfl⟩
  · have hsum_tot : ∑ δ ∈ sgFin K, (E ∩ (δ +ᵥ E)).card = E.card * E.card := by
      have hbij : ∀ δ ∈ sgFin K,
          (E ∩ (δ +ᵥ E)).card = ((E ×ˢ E).filter (fun p => p.1 - p.2 = δ)).card := by
        intro δ _
        refine card_bij (fun a _ => (a, a - δ)) ?_ ?_ ?_
        · intro a ha
          obtain ⟨haE, haδ⟩ := mem_inter.mp ha
          obtain ⟨b, hbE, hba⟩ := mem_vadd_finset.mp haδ
          simp only [vadd_eq_add] at hba
          have hbe : a - δ = b := by rw [← hba]; abel
          exact mem_filter.mpr ⟨mem_product.mpr ⟨haE, hbe ▸ hbE⟩, sub_sub_cancel a δ⟩
        · intro a₁ _ a₂ _ h; exact (Prod.mk.inj h).1
        · intro p hp
          obtain ⟨hpP, hpd⟩ := mem_filter.mp hp
          obtain ⟨hp1, hp2⟩ := mem_product.mp hpP
          refine ⟨p.1, mem_inter.mpr ⟨hp1, mem_vadd_finset.mpr ⟨p.2, hp2, ?_⟩⟩, ?_⟩
          · simp only [vadd_eq_add]; rw [← hpd]; abel
          · exact Prod.ext rfl (by rw [← hpd]; abel)
      rw [sum_congr rfl hbij, sum_card_fiberwise_eq_card_filter (E ×ˢ E) (sgFin K) (fun p => p.1 - p.2)]
      rw [filter_true_of_mem]
      · simp [card_product]
      · intro p hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hp
        rw [hKeq]
        exact mem_sub.mpr ⟨p.1, hp1, p.2, hp2, rfl⟩
    have h0mem : (0 : G) ∈ sgFin K := mem_sgFin.mpr K.zero_mem
    have hsplit := sum_erase_add (sgFin K) (fun δ => (E ∩ (δ +ᵥ E)).card) h0mem
    have h0val : (E ∩ ((0 : G) +ᵥ E)).card = E.card := by simp
    have hlb : ((sgFin K).card - 1) * (2 * E.card - 2 - (sig 2 E).card) ≤
        ∑ δ ∈ (sgFin K).erase 0, (E ∩ (δ +ᵥ E)).card := by
      calc ((sgFin K).card - 1) * (2 * E.card - 2 - (sig 2 E).card)
          = ((sgFin K).erase 0).card * (2 * E.card - 2 - (sig 2 E).card) := by
              rw [card_erase_of_mem h0mem]
        _ = ∑ _δ ∈ (sgFin K).erase 0, (2 * E.card - 2 - (sig 2 E).card) := by simp
        _ ≤ ∑ δ ∈ (sgFin K).erase 0, (E ∩ (δ +ᵥ E)).card := by
            refine sum_le_sum fun δ hδ => hinter_diff δ ?_
            rw [← hKeq]; exact mem_of_mem_erase hδ
    have hEpos : 1 ≤ E.card := card_pos.mpr hE
    have hprod : E.card * E.card = E.card + E.card * (E.card - 1) := by
      cases hc : E.card with
      | zero => omega
      | succ k => simp [Nat.mul_succ]; ring
    omega

/-- For |E| = m + 1 in ZMod (2*m), |sig 2 E| >= 2*m - 3 (via Kneser on U - E^c = E). -/
lemma sig_two_card_of_card_eq_m_add_one {m : ℕ} [NeZero (2 * m)] (hm : 3 ≤ m)
    {E : Finset (ZMod (2 * m))} (hE : E.card = m + 1) :
    2 * m - 3 ≤ (sig 2 E).card := by
  have hmpos : 0 < m := by omega
  let U := (sig 2 E)ᶜ
  have hUc : U.card + (sig 2 E).card = 2 * m := by
    rw [card_compl, ZMod.card]
    have := card_le_univ (sig 2 E)
    rw [ZMod.card] at this
    omega
  suffices hUle : U.card ≤ 3 by omega
  by_cases hU1 : U.card ≤ 1
  · omega
  -- So U.card ≥ 2
  have hU_sub : ∀ s ∈ U, ∀ y ∈ Eᶜ, s - y ∈ E := by
    intro s hs y hy
    by_contra hnot
    have hs_not : s ∉ sig 2 E := mem_compl.mp hs
    let F := E.image (fun x => s - x)
    have hFc : F.card = E.card := card_image_of_injective _ (fun a b h => sub_right_inj.mp h)
    have hy_not_union : y ∉ E ∪ F := by
      intro hmem
      rcases mem_union.mp hmem with h1 | h2
      · exact mem_compl.mp hy h1
      · obtain ⟨x, hxE, hxs⟩ := mem_image.mp h2
        apply hnot
        have : s - y = x := by rw [← hxs]; abel
        rwa [this]
    have hunion_le : (E ∪ F).card ≤ 2 * m - 1 := by
      have hsub : E ∪ F ⊆ univ.erase y := fun z hz => mem_erase.mpr ⟨fun e => hy_not_union (e ▸ hz), mem_univ z⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem (mem_univ y), card_univ, ZMod.card] at hc
      exact hc
    have hinter_ge : 3 ≤ (E ∩ F).card := by
      have := card_union_add_card_inter E F
      omega
    let B := univ.filter (fun x : ZMod (2 * m) => x + x = s)
    have hB : B.card ≤ 2 := card_filter_double_eq_le hmpos s
    have hdiff : ((E ∩ F) \ B).Nonempty := by
      rw [← card_pos]
      have := card_sdiff_add_card_inter (E ∩ F) B
      have := card_le_card (inter_subset_right (s₁ := E ∩ F) (s₂ := B))
      omega
    obtain ⟨x, hx⟩ := hdiff
    obtain ⟨hxEF, hxB⟩ := mem_sdiff.mp hx
    obtain ⟨hxE, hxF⟩ := mem_inter.mp hxEF
    obtain ⟨z, hzE, hzs⟩ := mem_image.mp hxF
    have hne : x ≠ z := by
      intro e; subst e; apply hxB
      exact mem_filter.mpr ⟨mem_univ _, by calc x + x = (s - x) + x := by rw [hzs]
                                                 _ = s := sub_add_cancel s x⟩
    exact hs_not (mem_sig_two.mpr ⟨x, hxE, z, hzE, hne, by rw [← hzs]; abel⟩)
  -- Every s ∈ U is even (has a solution to x + x = s)
  have hU_double : ∀ s ∈ U, ∀ x ∈ E, s - x ∈ E → x + x = s := by
    intro s hs x hx hsx
    by_contra hne
    have hxne : x ≠ s - x := fun e => hne (by calc x + x = (s - x) + x := by rw [← e]
                                                    _ = s := sub_add_cancel s x)
    exact mem_compl.mp hs (mem_sig_two.mpr ⟨x, hx, s - x, hsx, hxne, by abel⟩)
  -- Show U + (-Eᶜ) = E!
  have hEc_card : (Eᶜ : Finset (ZMod (2 * m))).card = m - 1 := by
    rw [card_compl, ZMod.card, hE]; omega
  have hEc_ne : (Eᶜ : Finset (ZMod (2 * m))).Nonempty := card_pos.mp (by omega)
  have hU_ne : U.Nonempty := card_pos.mp (by omega)
  let negEc := (Eᶜ : Finset (ZMod (2 * m))).image (fun y => -y)
  have hnegEc_card : negEc.card = m - 1 := by
    rw [card_image_of_injective _ neg_injective, hEc_card]
  have hnegEc_ne : negEc.Nonempty := hEc_ne.image _
  have hsum_sub : U + negEc ⊆ E := by
    intro z hz
    obtain ⟨s, hs, u, hu, rfl⟩ := mem_add.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    simpa [sub_eq_add_neg] using hU_sub s hs y hy
  have hsum_eq : U + negEc = E := by
    refine Subset.antisymm hsum_sub ?_
    intro x hxE
    obtain ⟨s₁, hs₁, s₂, hs₂, hsne⟩ := one_lt_card.mp (by omega : 1 < U.card)
    by_cases h1 : s₁ - x ∈ Eᶜ
    · exact mem_add.mpr ⟨s₁, hs₁, -(s₁ - x), mem_image.mpr ⟨s₁ - x, h1, rfl⟩, by abel⟩
    · have h1E : s₁ - x ∈ E := by simpa using h1
      have hx1 : x + x = s₁ := hU_double s₁ hs₁ x hxE h1E
      have h2 : s₂ - x ∈ Eᶜ := by
        by_contra h2n
        have h2E : s₂ - x ∈ E := by simpa using h2n
        exact hsne (hx1.symm.trans (hU_double s₂ hs₂ x hxE h2E))
      exact mem_add.mpr ⟨s₂, hs₂, -(s₂ - x), mem_image.mpr ⟨s₂ - x, h2, rfl⟩, by abel⟩
  -- Apply Kneser to U and negEc!
  have hkneser := kneser U negEc hU_ne hnegEc_ne
  rw [hsum_eq, hE] at hkneser
  let L := finStab E
  have hdvd_E : (sgFin L).card ∣ m + 1 := by
    have := sgFin_card_dvd_card_of_le_finStab (S := E) (H := L) le_rfl
    rwa [hE] at this
  have hdvd_G : (sgFin L).card ∣ 2 * m := by
    simpa [ZMod.card] using sgFin_card_dvd_card_group L
  have hL_le2 : (sgFin L).card ≤ 2 := by
    have h1 : (sgFin L).card ∣ 2 * (m + 1) := dvd_mul_of_dvd_right hdvd_E 2
    have h2 : (sgFin L).card ∣ 2 * (m + 1) - 2 * m := Nat.dvd_sub h1 hdvd_G
    have h3 : 2 * (m + 1) - 2 * m = 2 := by omega
    rw [h3] at h2
    exact Nat.le_of_dvd (by omega) h2
  have hLpos := sgFin_pos L
  rcases Nat.le_iff_lt_or_eq.mp hL_le2 with hL1 | hL2
  · have hLeq1 : (sgFin L).card = 1 := by omega
    have h1 := card_le_card_add_sgFin U L
    have h2 := card_le_card_add_sgFin negEc L
    change (U + sgFin L).card + (negEc + sgFin L).card ≤ m + 1 + (sgFin L).card at hkneser
    omega
  · -- |L| = 2, so 2 ∣ m + 1 (m is odd!) and m ∈ L!
    have hm_odd : m % 2 = 1 := by
      obtain ⟨q, hq⟩ := hdvd_E
      rw [hL2] at hq
      omega
    have hm_in_L : (m : ZMod (2 * m)) ∈ L := by
      have hne : ∃ g ∈ L, g ≠ 0 := by
        by_contra! hall
        have hsub : sgFin L ⊆ {0} := fun g hg => mem_singleton.mpr (hall g (mem_sgFin.mp hg))
        have := card_le_card hsub
        simp at this
        omega
      obtain ⟨g, hgL, hg0⟩ := hne
      have hg2 : g + g = 0 := by
        -- L has size 2, so L = {0, g}, hence g + g ∈ {0, g}; since g ≠ 0, g + g ≠ g, so g + g = 0!
        have hLeq : ({0, g} : Finset (ZMod (2 * m))) = sgFin L := by
          refine eq_of_subset_of_card_le ?_ (by rw [card_pair hg0.symm, hL2])
          intro x hx
          rcases mem_insert.mp hx with rfl | hx'
          · exact mem_sgFin.mpr L.zero_mem
          · rw [mem_singleton.mp hx']; exact mem_sgFin.mpr hgL
        have hgg : g + g ∈ sgFin L := mem_sgFin.mpr (L.add_mem hgL hgL)
        rw [← hLeq] at hgg
        rcases mem_insert.mp hgg with h0 | h1
        · exact h0
        · rw [mem_singleton] at h1
          exact (hg0 (add_left_cancel (h1.trans (add_zero g).symm))).elim
      rcases (two_mul_eq_zero_iff hmpos g).mp hg2 with rfl | rfl
      · exact (hg0 rfl).elim
      · exact hgL
    -- Every element of U is even (x + x = s), while m is odd, so U and m +ᵥ U are disjoint!
    have hU_even : ∀ s ∈ U, s.val % 2 = 0 := by
      intro s hs
      -- Since E.card = m + 1, E ∩ (s - E) has card >= 2 > 0, so exists x with x + x = s!
      let F := E.image (fun x => s - x)
      have hFc : F.card = E.card := card_image_of_injective _ (fun a b h => sub_right_inj.mp h)
      have hinter_ne : (E ∩ F).Nonempty := by
        rw [← card_pos]
        have hu : (E ∪ F).card ≤ 2 * m := by simpa [ZMod.card] using card_le_univ (E ∪ F)
        have := card_union_add_card_inter E F
        omega
      obtain ⟨x, hx⟩ := hinter_ne
      obtain ⟨hxE, hxF⟩ := mem_inter.mp hx
      obtain ⟨y, hyE, hys⟩ := mem_image.mp hxF
      have hsxE : s - x ∈ E := by
        have : s - x = y := by rw [← hys]; abel
        rwa [this]
      have hxx : x + x = s := hU_double s hs x hxE hsxE
      rw [← hxx, ZMod.val_add, mod_two_mul_mod_two]
      omega
    have hdisj_Um : Disjoint U ((m : ZMod (2 * m)) +ᵥ U) := by
      rw [disjoint_left]
      intro z hz1 hz2
      obtain ⟨s, hsU, rfl⟩ := mem_vadd_finset.mp hz2
      have h1 := hU_even ((m : ZMod (2 * m)) +ᵥ s) hz1
      have h2 := hU_even s hsU
      rw [vadd_eq_add, ZMod.val_add, ZMod.val_natCast_of_lt (by omega), mod_two_mul_mod_two] at h1
      omega
    have hUL_ge : 2 * U.card ≤ (U + sgFin L).card := by
      have hsub : U ∪ ((m : ZMod (2 * m)) +ᵥ U) ⊆ U + sgFin L := by
        refine union_subset (subset_add_sgFin U L) ?_
        intro z hz
        obtain ⟨s, hsU, rfl⟩ := mem_vadd_finset.mp hz
        exact mem_add.mpr ⟨s, hsU, (m : ZMod (2 * m)), mem_sgFin.mpr hm_in_L, by simp [vadd_eq_add, add_comm]⟩
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hdisj_Um, card_vadd_finset] at hc
      omega
    have h2 := card_le_card_add_sgFin negEc L
    change (U + sgFin L).card + (negEc + sgFin L).card ≤ m + 1 + (sgFin L).card at hkneser
    omega

end RestrictedSums

/-! ### Section 3: The h = 1 case (almost-sum-closed sets have size ≤ 3) -/

section CaseH1

lemma no_almost_sum_closed {m : ℕ} [NeZero (2 * m)] (hm : 0 < m) (A : Finset (ZMod (2 * m)))
    (hA4 : 4 ≤ A.card) (h0 : (0 : ZMod (2 * m)) ∉ A)
    {y₀ : ZMod (2 * m)} (hy₀0 : y₀ ≠ 0) (_hy₀A : y₀ ∉ A)
    (hclosed : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a + b ∈ insert y₀ A) : False := by
  -- Step 0: 0 is not in sig 2 A
  have hzero_not_sig2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a + b ≠ 0 := by
    intro a ha b hb hab heq
    have hmem := hclosed a ha b hb hab
    rw [heq, mem_insert] at hmem
    rcases hmem with h1 | h2
    · exact hy₀0 h1.symm
    · exact h0 h2
  -- Step 1: For every a ∈ A with a + a ≠ 0, we must have y₀ - a ∈ A.erase a
  have hpair : ∀ a ∈ A, a + a ≠ 0 → y₀ - a ∈ A.erase a := by
    intro a ha haa
    by_contra hnot
    -- Then a +ᵥ (A.erase a) ⊆ A.erase a, hence equals A.erase a
    have hsub : a +ᵥ (A.erase a) ⊆ A.erase a := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_vadd_finset.mp hz
      obtain ⟨hxa, hxA⟩ := mem_erase.mp hx
      have hmem := hclosed a ha x hxA hxa.symm
      rw [mem_insert] at hmem
      have hne_y0 : a + x ≠ y₀ := by
        intro heq
        apply hnot
        have : y₀ - a = x := by rw [← heq]; abel
        rwa [this]
      have haxA : a + x ∈ A := hmem.resolve_left hne_y0
      have hne_a : a + x ≠ a := fun heq =>
        h0 ((add_left_cancel (heq.trans (add_zero a).symm)) ▸ hxA)
      exact mem_erase.mpr ⟨hne_a, haxA⟩
    have hinv : a +ᵥ (A.erase a) = A.erase a :=
      eq_of_subset_of_card_le hsub (by rw [card_vadd_finset])
    -- Hence A.erase a is invariant under + (i • a) for all i : ℕ
    have hshift : ∀ i : ℕ, ∀ x ∈ A.erase a, x + i • a ∈ A.erase a := by
      intro i
      induction i with
      | zero => intro x hx; simpa using hx
      | succ i ih =>
        intro x hx
        have h1 : x + i • a ∈ A.erase a := ih x hx
        have h2 : a + (x + i • a) ∈ a +ᵥ (A.erase a) :=
          mem_vadd_finset.mpr ⟨x + i • a, h1, rfl⟩
        rw [hinv] at h2
        have heq : x + (i + 1) • a = a + (x + i • a) := by rw [succ_nsmul]; abel
        rwa [heq]
    -- Subgroup Ka generated by a has size >= 3 (0, a, a + a are distinct)
    let Ka := (range (2 * m)).image (fun i : ℕ => i • a)
    have h2m_a : (2 * m) • a = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have hKa_mem : ∀ i : ℕ, i • a ∈ Ka := by
      intro i
      refine mem_image.mpr ⟨i % (2 * m), mem_range.mpr (Nat.mod_lt i (by omega)), ?_⟩
      have hdiv : i = (2 * m) * (i / (2 * m)) + i % (2 * m) := (Nat.div_add_mod i (2 * m)).symm
      conv_rhs => rw [hdiv, add_nsmul, mul_nsmul, h2m_a, smul_zero, zero_add]
    have ha0 : a ≠ 0 := fun e => h0 (e ▸ ha)
    have hKa_card : 3 ≤ Ka.card := by
      have hsub3 : ({0, a, a + a} : Finset (ZMod (2 * m))) ⊆ Ka := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · simpa using hKa_mem 0
        · simpa using hKa_mem 1
        · rw [← two_nsmul]; exact hKa_mem 2
      have hne1 : (0 : ZMod (2 * m)) ≠ a := ha0.symm
      have hne2 : (0 : ZMod (2 * m)) ≠ a + a := haa.symm
      have hne3 : a ≠ a + a := fun e => ha0 (add_left_cancel (e.symm.trans (add_zero a).symm))
      have hc3 : ({0, a, a + a} : Finset (ZMod (2 * m))).card = 3 := by
        rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3]
      exact hc3 ▸ card_le_card hsub3
    have hKa_sub_mem : ∀ u ∈ Ka, ∀ v ∈ Ka, u - v ∈ Ka := by
      intro u hu v hv
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      have hjlt : j < 2 * m := mem_range.mp hj
      have hneg : -(j • a) = (2 * m - j) • a := by
        symm
        apply eq_neg_of_add_eq_zero_left
        rw [← add_nsmul, show (2 * m - j) + j = 2 * m by omega, h2m_a]
      rw [sub_eq_add_neg, hneg, ← add_nsmul]
      exact hKa_mem (i + (2 * m - j))
    have hshift_Ka : ∀ x ∈ A.erase a, ∀ g ∈ Ka, x + g ∈ A.erase a := by
      intro x hx g hg
      obtain ⟨i, _, rfl⟩ := mem_image.mp hg
      exact hshift i x hx
    -- Pick b ∈ A.erase a
    have her_ne : (A.erase a).Nonempty := by
      rw [← card_pos, card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := her_ne
    -- Prove by induction on n >= 1 that n • b ∈ A.erase a
    have hnb : ∀ n : ℕ, 1 ≤ n → n • b ∈ A.erase a := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ k ih =>
        intro _
        cases k with
        | zero => simpa using hb
        | succ k' =>
          have hk' : (k' + 1) • b ∈ A.erase a := ih (by omega)
          let c := (k' + 2) • b
          -- First show c +ᵥ Ka ⊆ insert y₀ A
          have hcos_sub : c +ᵥ Ka ⊆ insert y₀ A := by
            intro z hz
            obtain ⟨g, hgKa, rfl⟩ := mem_vadd_finset.mp hz
            let target := (k' + 1) • b - b + g
            let Bad := univ.filter (fun u : ZMod (2 * m) => u + u = target)
            have hBad : Bad.card ≤ 2 := card_filter_double_eq_le hm target
            have hgood : (Ka \ Bad).Nonempty := by
              rw [← card_pos]
              have := card_sdiff_add_card_inter Ka Bad
              have := card_le_card (inter_subset_right (s₁ := Ka) (s₂ := Bad))
              omega
            obtain ⟨u, hu⟩ := hgood
            obtain ⟨huKa, huBad⟩ := mem_sdiff.mp hu
            let v := g - u
            have hvKa : v ∈ Ka := hKa_sub_mem g hgKa u huKa
            have hbu : b + u ∈ A := mem_of_mem_erase (hshift_Ka b hb u huKa)
            have hnv : (k' + 1) • b + v ∈ A := mem_of_mem_erase (hshift_Ka ((k' + 1) • b) hk' v hvKa)
            have hne_uv : b + u ≠ (k' + 1) • b + v := by
              intro heq
              apply huBad
              refine mem_filter.mpr ⟨mem_univ _, ?_⟩
              simp only [v, target] at heq ⊢
              calc u + u = (b + u) - b + u := by abel
                _ = ((k' + 1) • b + (g - u)) - b + u := by rw [heq]
                _ = (k' + 1) • b - b + g := by abel
            have hsum_eq : (b + u) + ((k' + 1) • b + v) = c +ᵥ g := by
              simp only [c, v, vadd_eq_add, succ_nsmul]; abel
            rw [← hsum_eq]
            exact hclosed _ hbu _ hnv hne_uv
          -- Since 0 ∉ insert y₀ A, 0 ∉ c +ᵥ Ka, hence a ∉ c +ᵥ Ka
          have h0not : (0 : ZMod (2 * m)) ∉ c +ᵥ Ka := fun hm => by
            have := hcos_sub hm
            rcases mem_insert.mp this with h1 | h2
            · exact hy₀0 h1.symm
            · exact h0 h2
          have hanot : a ∉ c +ᵥ Ka := by
            intro hm
            obtain ⟨g, hgKa, hcg⟩ := mem_vadd_finset.mp hm
            apply h0not
            refine mem_vadd_finset.mpr ⟨g - a, hKa_sub_mem g hgKa a (by simpa using hKa_mem 1), ?_⟩
            simp only [vadd_eq_add] at hcg ⊢
            calc c + (g - a) = (c + g) - a := by abel
              _ = a - a := by rw [hcg]
              _ = 0 := sub_self a
          -- Since |c +ᵥ Ka| = |Ka| >= 3 > 1, exists z ∈ c +ᵥ Ka with z ≠ y₀
          have hex_z : ((c +ᵥ Ka).erase y₀).Nonempty := by
            rw [← card_pos]
            have h1 := card_erase_le (s := c +ᵥ Ka) (a := y₀)
            have h2 : (c +ᵥ Ka).card - 1 ≤ ((c +ᵥ Ka).erase y₀).card := pred_card_le_card_erase
            rw [card_vadd_finset] at h2
            omega
          obtain ⟨z, hz⟩ := hex_z
          obtain ⟨hzy₀, hzQ⟩ := mem_erase.mp hz
          have hzA : z ∈ A := (mem_insert.mp (hcos_sub hzQ)).resolve_left hzy₀
          have hzAe : z ∈ A.erase a := mem_erase.mpr ⟨fun e => hanot (e ▸ hzQ), hzA⟩
          obtain ⟨g, hgKa, hcg⟩ := mem_vadd_finset.mp hzQ
          have hneg_g : -g ∈ Ka := by
            simpa using hKa_sub_mem 0 (by simpa using hKa_mem 0) g hgKa
          have hceq : c = z + (-g) := by
            simp only [vadd_eq_add] at hcg; rw [← hcg]; abel
          change c ∈ A.erase a
          rw [hceq]
          exact hshift_Ka z hzAe (-g) hneg_g
    have h0in := hnb (2 * m) (by omega)
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul] at h0in
    exact h0 (mem_of_mem_erase h0in)
  -- Step 2: Find 4 distinct elements a, b, c, d ∈ A with a + b = y₀ and c + d = y₀
  have hfind_nonm : ∀ S : Finset (ZMod (2 * m)), 2 ≤ S.card → S ⊆ A →
      ∃ x ∈ S, x + x ≠ 0 := by
    intro S hSc hSA
    by_contra! hall
    have hsub : S ⊆ {(m : ZMod (2 * m))} := by
      intro x hx
      rcases (two_mul_eq_zero_iff hm x).mp (hall x hx) with rfl | rfl
      · exact (h0 (hSA hx)).elim
      · exact mem_singleton_self _
    have := card_le_card hsub
    simp at this
    omega
  obtain ⟨a, ha, haa⟩ := hfind_nonm A (by omega) Subset.rfl
  let b := y₀ - a
  have hb_er : b ∈ A.erase a := hpair a ha haa
  have hba : b ≠ a := (mem_erase.mp hb_er).1
  have hb : b ∈ A := mem_of_mem_erase hb_er
  have hab_sum : a + b = y₀ := by simp [b]
  let Arem := (A.erase a).erase b
  have hArem_card : 2 ≤ Arem.card := by
    rw [card_erase_of_mem hb_er, card_erase_of_mem ha]; omega
  obtain ⟨c, hc_rem, hcc⟩ := hfind_nonm Arem hArem_card
    ((erase_subset _ _).trans (erase_subset _ _))
  have hcb : c ≠ b := (mem_erase.mp hc_rem).1
  have hca : c ≠ a := (mem_erase.mp (mem_of_mem_erase hc_rem)).1
  have hc : c ∈ A := mem_of_mem_erase (mem_of_mem_erase hc_rem)
  let d := y₀ - c
  have hd_er : d ∈ A.erase c := hpair c hc hcc
  have hdc : d ≠ c := (mem_erase.mp hd_er).1
  have hd : d ∈ A := mem_of_mem_erase hd_er
  have hcd_sum : c + d = y₀ := by simp [d]
  have hda : d ≠ a := fun e => hcb (by simp [b, ← e, d])
  have hdb : d ≠ b := fun e => hca (by simp only [b, d] at e; exact sub_right_inj.mp e)
  -- Step 3: All 4 cross-sums lie in A, and checking against m yields contradiction
  have hmemA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + y ≠ y₀ → x + y ∈ A := fun x hx y hy hxy hny =>
    (mem_insert.mp (hclosed x hx y hy hxy)).resolve_left hny
  have h_ac : a + c ∈ A := hmemA a ha c hc hca.symm (fun e => hcb (add_left_cancel (e.trans hab_sum.symm)))
  have h_bd : b + d ∈ A := hmemA b hb d hd hdb.symm (fun e => hda (add_left_cancel (e.trans (add_comm a b ▸ hab_sum).symm)))
  have h_ad : a + d ∈ A := hmemA a ha d hd hda.symm (fun e => hdb (add_left_cancel (e.trans hab_sum.symm)))
  have h_bc : b + c ∈ A := hmemA b hb c hc hcb.symm (fun e => hca (add_left_cancel (e.trans (add_comm a b ▸ hab_sum).symm)))
  -- Key helper: if u, v ∈ A with u + v = y₀ and w, z ∈ A with w + z = y₀ are 4 distinct,
  -- and (u+w)+(u+w) ≠ 0 and (v+z)+(v+z) ≠ 0, then v - w = m
  have hdiff_m : ∀ u v w z : ZMod (2 * m),
      u + v = y₀ → w + z = y₀ → v ≠ w →
      u + w ∈ A → v + z ∈ A →
      (u + w) + (u + w) ≠ 0 → (v + z) + (v + z) ≠ 0 →
      v - w = (m : ZMod (2 * m)) := by
    intro u v w z huv hwz hvw huw hvz huw2 hvz2
    have h1 : y₀ - (u + w) ∈ A := mem_of_mem_erase (hpair (u + w) huw huw2)
    have h2 : y₀ - (v + z) ∈ A := mem_of_mem_erase (hpair (v + z) hvz hvz2)
    have heq1 : y₀ - (u + w) = v - w := by rw [← huv]; abel
    have heq2 : y₀ - (v + z) = -(v - w) := by rw [← hwz]; abel
    rw [heq1] at h1
    rw [heq2] at h2
    have hneg_eq : v - w = -(v - w) := by
      by_contra hne
      exact hzero_not_sig2 _ h1 _ h2 hne (add_neg_cancel _)
    have h2vw : (v - w) + (v - w) = 0 := by
      calc (v - w) + (v - w) = (v - w) + (-(v - w)) := by conv_rhs => rw [← hneg_eq]
        _ = 0 := add_neg_cancel _
    rcases (two_mul_eq_zero_iff hm (v - w)).mp h2vw with h0' | hm'
    · exact (hvw (sub_eq_zero.mp h0')).elim
    · exact hm'
  -- Also: if x ∈ A and x + x = 0, then x = m
  have h_eq_m : ∀ x ∈ A, x + x = 0 → x = (m : ZMod (2 * m)) := fun x hx hxx =>
    ((two_mul_eq_zero_iff hm x).mp hxx).resolve_left (fun e => h0 (e ▸ hx))
  -- Helper for when one of the 4 sums equals m
  have kill_m : ∀ u v w z : ZMod (2 * m),
      u ∈ A → v ∈ A → w ∈ A → z ∈ A →
      u ≠ v → w ≠ z → v ≠ z → u + v = y₀ → w + z = y₀ →
      u + z ∈ A → v + w ∈ A →
      u + w = (m : ZMod (2 * m)) → False := by
    intro u v w z hu _ hw _ huv hwz hvz hsum1 hsum2 huz hvw huwm
    have huz_ne : (u + z) + (u + z) ≠ 0 := by
      intro h0'
      have h1 := h_eq_m (u + z) huz h0'
      exact hwz (add_left_cancel (huwm.trans h1.symm))
    have hvw_ne : (v + w) + (v + w) ≠ 0 := by
      intro h0'
      have h1 := h_eq_m (v + w) hvw h0'
      exact huv (add_right_cancel (huwm.trans h1.symm))
    have hvzm : v - z = (m : ZMod (2 * m)) :=
      hdiff_m u v z w hsum1 (add_comm w z ▸ hsum2) hvz huz hvw huz_ne hvw_ne
    have h2w : w + w = 0 := by
      calc w + w = (w + z) + w - z := by abel
        _ = (u + v) + w - z := by rw [hsum2, ← hsum1]
        _ = (u + w) + (v - z) := by abel
        _ = (m : ZMod (2 * m)) + (m : ZMod (2 * m)) := by rw [huwm, hvzm]
        _ = 0 := half_add_half m
    have hwm : w = (m : ZMod (2 * m)) := h_eq_m w hw h2w
    have hu0 : u = 0 := by
      rw [hwm] at huwm
      exact add_right_cancel (huwm.trans (zero_add _).symm)
    exact h0 (hu0 ▸ hu)
  by_cases h1 : (a + c) + (a + c) = 0
  · exact kill_m a b c d ha hb hc hd hba.symm hdc.symm hdb.symm hab_sum hcd_sum h_ad h_bc
      (h_eq_m (a + c) h_ac h1)
  by_cases h2 : (b + d) + (b + d) = 0
  · exact kill_m b a d c hb ha hd hc hba hdc hca.symm (add_comm a b ▸ hab_sum) (add_comm c d ▸ hcd_sum)
      (add_comm b c ▸ h_bc) (add_comm a d ▸ h_ad) (h_eq_m (b + d) h_bd h2)
  by_cases h3 : (a + d) + (a + d) = 0
  · exact kill_m a b d c ha hb hd hc hba.symm hdc hcb.symm hab_sum (add_comm c d ▸ hcd_sum)
      h_ac h_bd (h_eq_m (a + d) h_ad h3)
  by_cases h4 : (b + c) + (b + c) = 0
  · exact kill_m b a c d hb ha hc hd hba hdc.symm hda.symm (add_comm a b ▸ hab_sum) hcd_sum
      (add_comm b d ▸ h_bd) (add_comm a c ▸ h_ac) (h_eq_m (b + c) h_bc h4)
  have hm1 := hdiff_m a b c d hab_sum hcd_sum hcb.symm h_ac h_bd h1 h2
  have hm2 := hdiff_m a b d c hab_sum (add_comm c d ▸ hcd_sum) hdb.symm h_ad h_bc h3 h4
  have hcd_eq : c = d := by
    have : b - c = b - d := hm1.trans hm2.symm
    exact sub_right_inj.mp this
  exact hdc hcd_eq.symm

end CaseH1

/-! ### Section 4: Winning wrappers, index-2 cosets, Kneser in ZMod (2*m), and small cases -/

section Helpers

lemma win_opt1 {m d : ℕ} {D H : Finset (ZMod (2 * m))}
    (hDH : Disjoint D H) (hD : D.card = d + H.card)
    (hmem : (∑ t ∈ H, t) - (m : ZMod (2 * m)) ∈ sig H.card D) :
    ∃ (R : Finset (ZMod (2 * m))) (r : ZMod (2 * m)), R.card = d ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ r → t ∈ D) ∧
      (∑ t ∈ R, t) + (∑ t ∈ H, t) = (m : ZMod (2 * m)) + ∑ t ∈ D, t := by
  obtain ⟨X, hXD, hXc, hXs⟩ := mem_sig.mp hmem
  refine ⟨D \ X, 0, ?_, Disjoint.mono_left sdiff_subset hDH, fun t ht _ => sdiff_subset ht, ?_⟩
  · rw [card_sdiff_of_subset hXD, hD, hXc]; omega
  · have hsum := sum_sdiff (f := fun t : ZMod (2 * m) => t) hXD
    rw [hXs] at hsum
    calc (∑ t ∈ D \ X, t) + ∑ t ∈ H, t
        = ((∑ t ∈ D \ X, t) + ((∑ t ∈ H, t) - (m : ZMod (2 * m)))) + (m : ZMod (2 * m)) := by abel
      _ = (∑ t ∈ D, t) + (m : ZMod (2 * m)) := by rw [hsum]
      _ = (m : ZMod (2 * m)) + ∑ t ∈ D, t := add_comm _ _

lemma win_opt2_elem {m d : ℕ} (hd : 1 ≤ d) {D H : Finset (ZMod (2 * m))}
    (hDH : Disjoint D H) (hD : D.card = d + H.card)
    {s : ZMod (2 * m)} (hs : s ∈ sig (H.card + 1) D)
    (hout : s - ((∑ t ∈ H, t) - (m : ZMod (2 * m))) ∉ D ∪ H) :
    ∃ (R : Finset (ZMod (2 * m))) (r : ZMod (2 * m)), R.card = d ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ r → t ∈ D) ∧
      (∑ t ∈ R, t) + (∑ t ∈ H, t) = (m : ZMod (2 * m)) + ∑ t ∈ D, t := by
  obtain ⟨Y, hYD, hYc, hYs⟩ := mem_sig.mp hs
  let r := s - ((∑ t ∈ H, t) - (m : ZMod (2 * m)))
  have hrD : r ∉ D := fun hm => hout (mem_union_left _ hm)
  have hrH : r ∉ H := fun hm => hout (mem_union_right _ hm)
  have hrDY : r ∉ D \ Y := fun hm => hrD (sdiff_subset hm)
  refine ⟨insert r (D \ Y), r, ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hrDY, card_sdiff_of_subset hYD, hD, hYc]; omega
  · exact disjoint_insert_left.mpr ⟨hrH, Disjoint.mono_left sdiff_subset hDH⟩
  · intro t ht hne
    exact sdiff_subset ((mem_insert.mp ht).resolve_left hne)
  · have hsum := sum_sdiff (f := fun t : ZMod (2 * m) => t) hYD
    rw [hYs] at hsum
    rw [sum_insert hrDY]
    calc r + (∑ t ∈ D \ Y, t) + ∑ t ∈ H, t
        = (s - ((∑ t ∈ H, t) - (m : ZMod (2 * m)))) + (∑ t ∈ D \ Y, t) + ∑ t ∈ H, t := rfl
      _ = (m : ZMod (2 * m)) + ((∑ t ∈ D \ Y, t) + s) := by abel
      _ = (m : ZMod (2 * m)) + ∑ t ∈ D, t := by rw [hsum]

lemma win_opt2_card {m d : ℕ} (hd : 1 ≤ d) {D H : Finset (ZMod (2 * m))}
    (hDH : Disjoint D H) (hD : D.card = d + H.card)
    (hcard : d + 2 * H.card < (sig (H.card + 1) D).card) :
    ∃ (R : Finset (ZMod (2 * m))) (r : ZMod (2 * m)), R.card = d ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ r → t ∈ D) ∧
      (∑ t ∈ R, t) + (∑ t ∈ H, t) = (m : ZMod (2 * m)) + ∑ t ∈ D, t := by
  let t := (∑ x ∈ H, x) - (m : ZMod (2 * m))
  have hlt : (t +ᵥ (D ∪ H)).card < (sig (H.card + 1) D).card := by
    rw [card_vadd_finset, card_union_of_disjoint hDH, hD]; omega
  obtain ⟨s, hs, hsnot⟩ := exists_mem_notMem_of_card_lt_card hlt
  apply win_opt2_elem hd hDH hD hs
  intro hmem
  apply hsnot
  exact mem_vadd_finset.mpr ⟨s - t, hmem, by simp [vadd_eq_add]⟩

lemma case_h1 {m d : ℕ} [NeZero (2 * m)] (hm : 0 < m) (hd : 3 ≤ d)
    {D H : Finset (ZMod (2 * m))} (hDH : Disjoint D H) (hD : D.card = d + H.card)
    (hH1 : H.card = 1) :
    ∃ (R : Finset (ZMod (2 * m))) (r : ZMod (2 * m)), R.card = d ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ r → t ∈ D) ∧
      (∑ t ∈ R, t) + (∑ t ∈ H, t) = (m : ZMod (2 * m)) + ∑ t ∈ D, t := by
  obtain ⟨x₀, rfl⟩ := card_eq_one.mp hH1
  let t := x₀ - (m : ZMod (2 * m))
  by_cases htD : t ∈ D
  · apply win_opt1 hDH hD
    rw [sum_singleton, card_singleton]
    exact mem_sig.mpr ⟨{t}, singleton_subset_iff.mpr htD, card_singleton t, sum_singleton _ _⟩
  · -- Option 2 must succeed by no_almost_sum_closed on A = (-t) +ᵥ D, y₀ = x₀ - t = m
    let A := (-t) +ᵥ D
    have hAcard : A.card = d + 1 := by rw [card_vadd_finset, hD, card_singleton]
    have h0A : (0 : ZMod (2 * m)) ∉ A := by
      intro hmem
      obtain ⟨u, huD, hu⟩ := mem_vadd_finset.mp hmem
      apply htD
      have : u = t := by simp only [vadd_eq_add] at hu; rw [← sub_eq_zero]; calc u - t = -t + u := by abel
                                                                                    _ = 0 := hu
      rwa [← this]
    have hx₀D : x₀ ∉ D := fun hm => (disjoint_left.mp hDH hm) (mem_singleton_self x₀)
    have hmA : (m : ZMod (2 * m)) ∉ A := by
      intro hmem
      obtain ⟨u, huD, hu⟩ := mem_vadd_finset.mp hmem
      apply hx₀D
      have : u = x₀ := by
        simp only [vadd_eq_add, t] at hu
        calc u = (- (x₀ - (m : ZMod (2 * m))) + u) + (x₀ - (m : ZMod (2 * m))) := by abel
          _ = (m : ZMod (2 * m)) + (x₀ - (m : ZMod (2 * m))) := by rw [hu]
          _ = x₀ := by abel
      rwa [← this]
    have hex : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b ∉ insert (m : ZMod (2 * m)) A := by
      by_contra! hall
      exact no_almost_sum_closed hm A (by omega) h0A (half_ne_zero hm) hmA hall
    obtain ⟨a, haA, b, hbA, hab, habout⟩ := hex
    obtain ⟨u, huD, rfl⟩ := mem_vadd_finset.mp haA
    obtain ⟨v, hvD, rfl⟩ := mem_vadd_finset.mp hbA
    have huv : u ≠ v := fun e => hab (by rw [e])
    apply win_opt2_elem (by omega) hDH hD (s := u + v)
    · rw [card_singleton]
      exact mem_sig_two.mpr ⟨u, huD, v, hvD, huv, rfl⟩
    · rw [sum_singleton]
      intro hmem
      apply habout
      rcases mem_union.mp hmem with h1 | h2
      · refine mem_insert_of_mem (mem_vadd_finset.mpr ⟨u + v - t, h1, ?_⟩)
        simp only [vadd_eq_add, t]; abel
      · rw [mem_singleton] at h2
        refine mem_insert.mpr (Or.inl ?_)
        simp only [vadd_eq_add, t] at h2 ⊢
        calc - (x₀ - (m : ZMod (2 * m))) + u + (- (x₀ - (m : ZMod (2 * m))) + v)
            = (u + v - (x₀ - (m : ZMod (2 * m)))) - x₀ + (m : ZMod (2 * m)) := by abel
          _ = x₀ - x₀ + (m : ZMod (2 * m)) := by rw [h2]
          _ = (m : ZMod (2 * m)) := by abel

/-- The index-2 subgroup of even residues in ZMod (2*m). -/
def evenSubgroup (m : ℕ) [NeZero (2 * m)] : AddSubgroup (ZMod (2 * m)) where
  carrier := {x : ZMod (2 * m) | x.val % 2 = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change (a + b).val % 2 = 0
    rw [ZMod.val_add, mod_two_mul_mod_two]
    change a.val % 2 = 0 at ha
    change b.val % 2 = 0 at hb
    omega
  neg_mem' {a} ha := by
    change (-a).val % 2 = 0
    change a.val % 2 = 0 at ha
    by_cases h0 : a = 0
    · subst h0; simp
    · have : NeZero a := ⟨h0⟩
      rw [ZMod.val_neg_of_ne_zero]
      omega

lemma mem_evenSubgroup {m : ℕ} [NeZero (2 * m)] {x : ZMod (2 * m)} :
    x ∈ evenSubgroup m ↔ x.val % 2 = 0 := Iff.rfl

lemma card_sgFin_evenSubgroup {m : ℕ} [NeZero (2 * m)] :
    (sgFin (evenSubgroup m)).card = m := by
  have heq : sgFin (evenSubgroup m) = (range m).image (fun i : ℕ => ((2 * i : ℕ) : ZMod (2 * m))) := by
    ext x
    simp only [mem_sgFin, mem_evenSubgroup, mem_image, mem_range]
    constructor
    · intro hx
      refine ⟨x.val / 2, ?_, ?_⟩
      · have := ZMod.val_lt x; omega
      · rw [show 2 * (x.val / 2) = x.val by omega, ZMod.natCast_zmod_val]
    · rintro ⟨i, hi, rfl⟩
      rw [ZMod.val_natCast_of_lt (by omega)]; omega
  rw [heq, card_image_of_injOn, card_range]
  intro i hi j hj hij
  have hi' : i < m := mem_range.mp hi
  have hj' : j < m := mem_range.mp hj
  have hv := congrArg ZMod.val hij
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  omega

lemma mem_vadd_evenSubgroup {m : ℕ} [NeZero (2 * m)] {a x : ZMod (2 * m)} :
    x ∈ a +ᵥ sgFin (evenSubgroup m) ↔ x.val % 2 = a.val % 2 := by
  simp only [mem_vadd_finset, mem_sgFin, mem_evenSubgroup, vadd_eq_add]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [ZMod.val_add, mod_two_mul_mod_two]; omega
  · intro hpar
    refine ⟨x - a, ?_, by abel⟩
    rw [sub_eq_add_neg, ZMod.val_add, mod_two_mul_mod_two]
    by_cases h0 : a = 0
    · subst h0; simp at hpar ⊢; exact hpar
    · have : NeZero a := ⟨h0⟩
      rw [ZMod.val_neg_of_ne_zero]
      have := ZMod.val_lt a
      omega

lemma proper_subgroup_eq_even {m : ℕ} [NeZero (2 * m)] (_hm : 1 ≤ m)
    (K : AddSubgroup (ZMod (2 * m))) (hproper : (sgFin K).card < 2 * m)
    (hbig : 2 * m < 3 * (sgFin K).card) : K = evenSubgroup m := by
  have hdvd : (sgFin K).card ∣ 2 * m := by
    simpa [ZMod.card] using sgFin_card_dvd_card_group K
  obtain ⟨q, hq⟩ := hdvd
  have hKpos := sgFin_pos K
  have hq2 : q = 2 := by nlinarith
  have hKm : (sgFin K).card = m := by nlinarith
  have hdouble : ∀ x : ZMod (2 * m), x + x ∈ K := by
    intro x
    by_cases hxK : x ∈ K
    · exact K.add_mem hxK hxK
    · have hdisj : Disjoint (sgFin K) (x +ᵥ sgFin K) := by
        rw [disjoint_left]
        intro y hy1 hy2
        obtain ⟨k, hk, rfl⟩ := mem_vadd_finset.mp hy2
        apply hxK
        have h1 : x + k ∈ K := mem_sgFin.mp hy1
        have h2 : k ∈ K := mem_sgFin.mp hk
        simpa using K.sub_mem h1 h2
      have huniv : sgFin K ∪ (x +ᵥ sgFin K) = univ := by
        refine eq_univ_of_card _ ?_
        rw [card_union_of_disjoint hdisj, card_vadd_finset, hKm, ZMod.card]; omega
      have hmem : x + x ∈ sgFin K ∪ (x +ᵥ sgFin K) := huniv ▸ mem_univ (x + x)
      rcases mem_union.mp hmem with h1 | h2
      · exact mem_sgFin.mp h1
      · obtain ⟨k, hk, heq⟩ := mem_vadd_finset.mp h2
        simp only [vadd_eq_add] at heq
        exact (hxK ((add_left_cancel heq).symm ▸ mem_sgFin.mp hk)).elim
  have hsub : sgFin (evenSubgroup m) ⊆ sgFin K := by
    intro y hy
    rw [mem_sgFin] at hy ⊢
    rw [mem_evenSubgroup] at hy
    let z : ZMod (2 * m) := ((y.val / 2 : ℕ) : ZMod (2 * m))
    have hzz : z + z = y := by
      simp only [z, ← Nat.cast_add, show y.val / 2 + y.val / 2 = y.val by omega, ZMod.natCast_zmod_val]
    exact hzz ▸ hdouble z
  have heq_fin : sgFin (evenSubgroup m) = sgFin K :=
    eq_of_subset_of_card_le hsub (by rw [card_sgFin_evenSubgroup, hKm])
  ext x
  rw [← mem_sgFin, ← heq_fin, mem_sgFin]

lemma sig_two_coset_even {m : ℕ} [NeZero (2 * m)] (hm : 0 < m)
    {a : ZMod (2 * m)} {E : Finset (ZMod (2 * m))}
    (hEsub : E ⊆ a +ᵥ sgFin (evenSubgroup m)) (hEcard : m + 2 < 2 * E.card) :
    sgFin (evenSubgroup m) ⊆ sig 2 E := by
  intro s hs
  have hspar : s.val % 2 = 0 := mem_evenSubgroup.mp (mem_sgFin.mp hs)
  let Q := a +ᵥ sgFin (evenSubgroup m)
  let F := E.image (fun x => s - x)
  have hFsub : F ⊆ Q := by
    intro y hy
    obtain ⟨x, hxE, rfl⟩ := mem_image.mp hy
    have hxpar : x.val % 2 = a.val % 2 := mem_vadd_evenSubgroup.mp (hEsub hxE)
    rw [mem_vadd_evenSubgroup, sub_eq_add_neg, ZMod.val_add, mod_two_mul_mod_two]
    by_cases h0 : x = 0
    · subst h0; simp at hxpar ⊢; omega
    · have : NeZero x := ⟨h0⟩
      rw [ZMod.val_neg_of_ne_zero]
      have := ZMod.val_lt x
      omega
  have hQcard : Q.card = m := by rw [card_vadd_finset, card_sgFin_evenSubgroup]
  have hFc : F.card = E.card := card_image_of_injective _ (fun x y h => sub_right_inj.mp h)
  have hinter : 3 ≤ (E ∩ F).card := by
    have hu : (E ∪ F).card ≤ m := (card_le_card (union_subset hEsub hFsub)).trans_eq hQcard
    have := card_union_add_card_inter E F
    omega
  let B := univ.filter (fun x : ZMod (2 * m) => x + x = s)
  have hB : B.card ≤ 2 := card_filter_double_eq_le hm s
  have hdiff : ((E ∩ F) \ B).Nonempty := by
    rw [← card_pos]
    have := card_sdiff_add_card_inter (E ∩ F) B
    have := card_le_card (inter_subset_right (s₁ := E ∩ F) (s₂ := B))
    omega
  obtain ⟨x, hx⟩ := hdiff
  obtain ⟨hxEF, hxB⟩ := mem_sdiff.mp hx
  obtain ⟨hxE, hxF⟩ := mem_inter.mp hxEF
  obtain ⟨y, hyE, hys⟩ := mem_image.mp hxF
  have hne : x ≠ y := by
    intro e; subst e; apply hxB
    exact mem_filter.mpr ⟨mem_univ _, by calc x + x = (s - x) + x := by rw [hys]
                                               _ = s := sub_add_cancel s x⟩
  exact mem_sig_two.mpr ⟨x, hxE, y, hyE, hne, by rw [← hys]; abel⟩

lemma sig_k_coset_even {m k : ℕ} [NeZero (2 * m)] (hm : 0 < m) (hk : 2 ≤ k)
    {a : ZMod (2 * m)} {E : Finset (ZMod (2 * m))}
    (hEsub : E ⊆ a +ᵥ sgFin (evenSubgroup m)) (hEcard : m + 2 < 2 * (E.card - (k - 2)))
    (hkE : k ≤ E.card) :
    ∀ s : ZMod (2 * m), s.val % 2 = (k * a.val) % 2 → s ∈ sig k E := by
  obtain ⟨W, hWE, hWc⟩ := exists_subset_card_eq (show k - 2 ≤ E.card by omega)
  let E' := E \ W
  have hE'c : E'.card = E.card - (k - 2) := by rw [card_sdiff_of_subset hWE, hWc]
  have hsig2 := sig_two_coset_even (E := E') hm (sdiff_subset.trans hEsub) (by rw [hE'c]; omega)
  -- Sum of W has parity ((k - 2) * a.val) % 2
  have hsum_par : ∀ S : Finset (ZMod (2 * m)), S ⊆ a +ᵥ sgFin (evenSubgroup m) →
      (∑ x ∈ S, x).val % 2 = (S.card * a.val) % 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert x S hxS ih =>
      intro hsub
      rw [sum_insert hxS, card_insert_of_notMem hxS, ZMod.val_add, mod_two_mul_mod_two]
      have hxpar : x.val % 2 = a.val % 2 :=
        mem_vadd_evenSubgroup.mp (hsub (mem_insert_self x S))
      have hSpar := ih (fun y hy => hsub (mem_insert_of_mem hy))
      have hmul : (S.card + 1) * a.val = a.val + S.card * a.val := by ring
      rw [hmul]
      omega
  have hWpar := hsum_par W (hWE.trans hEsub)
  rw [hWc] at hWpar
  intro s hspar
  let wsum := ∑ x ∈ W, x
  have hdiff_ev : s - wsum ∈ sgFin (evenSubgroup m) := by
    rw [mem_sgFin, mem_evenSubgroup, sub_eq_add_neg, ZMod.val_add, mod_two_mul_mod_two]
    have hmul : k * a.val = (k - 2) * a.val + 2 * a.val := by
      rw [← add_mul, show (k - 2) + 2 = k by omega]
    have hpar2 : ((k - 2) * a.val + 2 * a.val) % 2 = ((k - 2) * a.val) % 2 := by omega
    rw [hmul, hpar2] at hspar
    change wsum.val % 2 = (k - 2) * a.val % 2 at hWpar
    by_cases h0 : wsum = 0
    · simp only [h0, neg_zero, ZMod.val_zero, add_zero] at hWpar ⊢; omega
    · have : NeZero wsum := ⟨h0⟩
      rw [ZMod.val_neg_of_ne_zero]
      have := ZMod.val_lt wsum
      omega
  obtain ⟨X, hXE', hXc, hXs⟩ := mem_sig.mp (hsig2 hdiff_ev)
  have hdisj : Disjoint W X := disjoint_left.mpr fun x hxW hxX => (mem_sdiff.mp (hXE' hxX)).2 hxW
  refine mem_sig.mpr ⟨W ∪ X, union_subset hWE (hXE'.trans sdiff_subset), ?_, ?_⟩
  · rw [card_union_of_disjoint hdisj, hWc, hXc]; omega
  · rw [sum_union hdisj, hXs]; change wsum + (s - wsum) = s; abel

lemma case_even_coset {m d : ℕ} [NeZero (2 * m)] (hm : 3 ≤ m) (hd : 3 ≤ d) (h3d : 2 * m ≤ 3 * d)
    {D H : Finset (ZMod (2 * m))} (hHne : 2 ≤ H.card) (hDH : Disjoint D H)
    (hD : D.card = d + H.card) {a : ZMod (2 * m)} (hDeven : D ⊆ a +ᵥ sgFin (evenSubgroup m)) :
    ∃ (R : Finset (ZMod (2 * m))) (r : ZMod (2 * m)), R.card = d ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ r → t ∈ D) ∧
      (∑ t ∈ R, t) + (∑ t ∈ H, t) = (m : ZMod (2 * m)) + ∑ t ∈ D, t := by
  have hDle : D.card ≤ m := by
    have := card_le_card hDeven
    rwa [card_vadd_finset, card_sgFin_evenSubgroup] at this
  have hsig_h := sig_k_coset_even (k := H.card) (by omega) hHne hDeven (by omega) (by omega)
  have hsig_h1 := sig_k_coset_even (k := H.card + 1) (by omega) (by omega) hDeven (by omega) (by omega)
  let t := (∑ x ∈ H, x) - (m : ZMod (2 * m))
  by_cases hpar : t.val % 2 = (H.card * a.val) % 2
  · exact win_opt1 hDH hD (hsig_h t hpar)
  · -- Pick c in the other coset outside H
    let Q' := (a + 1) +ᵥ sgFin (evenSubgroup m)
    have hQ'c : Q'.card = m := by rw [card_vadd_finset, card_sgFin_evenSubgroup]
    have hHlt : H.card < Q'.card := by omega
    obtain ⟨c, hcQ', hcH⟩ := exists_mem_notMem_of_card_lt_card hHlt
    have hcpar : c.val % 2 ≠ a.val % 2 := by
      have : Fact (1 < 2 * m) := ⟨by omega⟩
      have h1 := mem_vadd_evenSubgroup.mp hcQ'
      rw [ZMod.val_add, ZMod.val_one, mod_two_mul_mod_two] at h1
      omega
    have hcD : c ∉ D := fun hm => hcpar (mem_vadd_evenSubgroup.mp (hDeven hm))
    have htc_par : (t + c).val % 2 = ((H.card + 1) * a.val) % 2 := by
      rw [ZMod.val_add, mod_two_mul_mod_two]
      have hmul : (H.card + 1) * a.val = H.card * a.val + a.val := by ring
      rw [hmul]
      omega
    apply win_opt2_elem (by omega) hDH hD (hsig_h1 (t + c) htc_par)
    have hsub : (t + c) - t = c := by abel
    rw [hsub]
    exact fun hm => (mem_union.mp hm).elim hcD hcH

lemma case_erase_even_coset {m d : ℕ} [NeZero (2 * m)] (hm : 7 ≤ m) (hd : 3 ≤ d)
    (h3d : 2 * m ≤ 3 * d) {D H : Finset (ZMod (2 * m))} (hH2 : 2 ≤ H.card)
    (hDH : Disjoint D H) (hD : D.card = d + H.card) (hDle : D.card ≤ m + 1)
    {w a : ZMod (2 * m)} (hwD : w ∈ D)
    (hDer : D.erase w ⊆ a +ᵥ sgFin (evenSubgroup m))
    (hwnot : w ∉ a +ᵥ sgFin (evenSubgroup m)) :
    ∃ (R : Finset (ZMod (2 * m))) (r : ZMod (2 * m)), R.card = d ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ r → t ∈ D) ∧
      (∑ t ∈ R, t) + (∑ t ∈ H, t) = (m : ZMod (2 * m)) + ∑ t ∈ D, t := by
  have hD0c : (D.erase w).card = d + H.card - 1 := by rw [card_erase_of_mem hwD, hD]
  have hsig_h1 := sig_k_coset_even (k := H.card + 1) (by omega) (by omega) hDer (by omega) (by omega)
  have hsig_h := sig_k_coset_even (k := H.card) (by omega) hH2 hDer (by omega) (by omega)
  have hwpar : w.val % 2 ≠ a.val % 2 := fun h => hwnot (mem_vadd_evenSubgroup.mpr h)
  have huniv : sig (H.card + 1) D = univ := by
    refine eq_univ_iff_forall.mpr fun s => ?_
    by_cases hpar : s.val % 2 = ((H.card + 1) * a.val) % 2
    · exact sig_mono_subset (erase_subset w D) (hsig_h1 s hpar)
    · have hsw_par : (s - w).val % 2 = (H.card * a.val) % 2 := by
        rw [sub_eq_add_neg, ZMod.val_add, mod_two_mul_mod_two]
        have hmul : (H.card + 1) * a.val = H.card * a.val + a.val := by ring
        rw [hmul] at hpar
        by_cases h0 : w = 0
        · subst h0; simp at hwpar ⊢; omega
        · have : NeZero w := ⟨h0⟩
          rw [ZMod.val_neg_of_ne_zero]
          have := ZMod.val_lt w
          omega
      have hmem := hsig_h (s - w) hsw_par
      have hvadd := vadd_sig_erase_subset_sig_succ (k := H.card) hwD
      apply hvadd
      exact mem_vadd_finset.mpr ⟨s - w, hmem, by simp [vadd_eq_add]⟩
  apply win_opt2_card (by omega) hDH hD
  rw [huniv, card_univ, ZMod.card]
  omega

/-- Kneser lower bound in ZMod (2*m) when A is not contained in an even-subgroup coset. -/
lemma kneser_zmod_not_even_coset {m : ℕ} [NeZero (2 * m)] (hm : 3 ≤ m)
    (A B : Finset (ZMod (2 * m))) (hA : A.Nonempty) (hB : B.Nonempty)
    (hnot_even : ∀ a : ZMod (2 * m), ¬ (A ⊆ a +ᵥ sgFin (evenSubgroup m))) :
    (A + B).card = 2 * m ∨
    ∃ g : ℕ, 1 ≤ g ∧ g ∣ 2 * m ∧ 2 * g < 2 * m ∧ g ∣ (A + B).card ∧
      ((A.card + g - 1) / g) * g + ((B.card + g - 1) / g) * g ≤ (A + B).card + g := by
  let K := finStab (A + B)
  let g := (sgFin K).card
  have hgpos : 1 ≤ g := sgFin_pos K
  have hgdvd : g ∣ 2 * m := by simpa [ZMod.card] using sgFin_card_dvd_card_group K
  have hgdvd_AB : g ∣ (A + B).card := sgFin_card_dvd_card_of_le_finStab le_rfl
  have hAB_le : (A + B).card ≤ 2 * m := by simpa [ZMod.card] using card_le_univ (A + B)
  have hAB_pos : 0 < (A + B).card := card_pos.mpr (hA.add hB)
  have hk := kneser A B hA hB
  change (A + sgFin K).card + (B + sgFin K).card ≤ (A + B).card + g at hk
  have hgle : g ≤ 2 * m := Nat.le_of_dvd (by omega) hgdvd
  by_cases hgfull : g = 2 * m
  · left
    have h1 := Nat.le_of_dvd hAB_pos hgdvd_AB
    omega
  by_cases hghalf : 2 * g = 2 * m
  · left
    have hKeq : K = evenSubgroup m := proper_subgroup_eq_even (by omega) K (by omega) (by omega)
    -- Since A is not contained in any coset of evenSubgroup m, A hits both parities
    have hA_full : A + sgFin K = univ := by
      rw [hKeq]
      obtain ⟨a₀, ha₀⟩ := hA
      have hex : ∃ a₁ ∈ A, a₁ ∉ a₀ +ᵥ sgFin (evenSubgroup m) := by
        by_contra! hall
        exact hnot_even a₀ hall
      obtain ⟨a₁, ha₁, ha₁_not⟩ := hex
      have hpar_ne : a₁.val % 2 ≠ a₀.val % 2 := fun h => ha₁_not (mem_vadd_evenSubgroup.mpr h)
      refine eq_univ_iff_forall.mpr fun x => ?_
      by_cases hxp : x.val % 2 = a₀.val % 2
      · have hxQ := mem_vadd_evenSubgroup.mpr hxp
        obtain ⟨k, hk, rfl⟩ := mem_vadd_finset.mp hxQ
        exact mem_add.mpr ⟨a₀, ha₀, k, hk, rfl⟩
      · have hx1 : x.val % 2 = a₁.val % 2 := by omega
        have hxQ := mem_vadd_evenSubgroup.mpr hx1
        obtain ⟨k, hk, rfl⟩ := mem_vadd_finset.mp hxQ
        exact mem_add.mpr ⟨a₁, ha₁, k, hk, rfl⟩
    have hA_card : (A + sgFin K).card = 2 * m := by rw [hA_full, card_univ, ZMod.card]
    have hB_card : g ≤ (B + sgFin K).card := by
      obtain ⟨b, hb⟩ := hB
      have hsub : b +ᵥ sgFin K ⊆ B + sgFin K := fun y hy => by
        obtain ⟨k, hk, rfl⟩ := mem_vadd_finset.mp hy
        exact mem_add.mpr ⟨b, hb, k, hk, rfl⟩
      simpa [card_vadd_finset] using card_le_card hsub
    omega
  · right
    have h2glt : 2 * g < 2 * m := by
      obtain ⟨q, hq⟩ := hgdvd
      have hq0 : 0 < q := by nlinarith
      have : q ≠ 1 := fun h => hgfull (by nlinarith)
      have : q ≠ 2 := fun h => hghalf (by nlinarith)
      have : 3 ≤ q := by omega
      nlinarith
    have hceil : ∀ X : Finset (ZMod (2 * m)), ((X.card + g - 1) / g) * g ≤ (X + sgFin K).card := by
      intro X
      obtain ⟨q, hq⟩ := sgFin_card_dvd_add_sgFin X K
      have hle : X.card ≤ g * q := hq ▸ card_le_card_add_sgFin X K
      have hqge : (X.card + g - 1) / g ≤ q := by
        rw [Nat.div_le_iff_le_mul_add_pred hgpos]
        omega
      rw [hq, mul_comm]; exact Nat.mul_le_mul_left g hqge
    exact ⟨g, hgpos, hgdvd, h2glt, hgdvd_AB, by linarith [hceil A, hceil B, hk]⟩

/-- Small case m = 4, d = 3, h = 2 (|D| = 5 in ZMod 8). -/
lemma zmod8_card5_unique_miss (D : Finset (ZMod 8)) (hD : D.card = 5)
    (u : ZMod 8) (hu : u ∉ sig 2 D) :
    (∀ v : ZMod 8, v ≠ u → v ∈ sig 2 D) ∧ (∑ x ∈ D, x) - (u + u) ∈ D := by
  -- Find x₀ with x₀ + x₀ = u and x₀ ∈ D
  let F := D.image (fun x => u - x)
  have hFc : F.card = 5 := by rw [card_image_of_injective _ (fun a b h => sub_right_inj.mp h), hD]
  have hinter : 2 ≤ (D ∩ F).card := by
    have hu8 : (D ∪ F).card ≤ 8 := by simpa [ZMod.card] using card_le_univ (D ∪ F)
    have := card_union_add_card_inter D F
    omega
  obtain ⟨x₀, hx₀⟩ := card_pos.mp (by omega : 0 < (D ∩ F).card)
  obtain ⟨hx₀D, hx₀F⟩ := mem_inter.mp hx₀
  obtain ⟨y₀, hy₀D, hy₀u⟩ := mem_image.mp hx₀F
  have hx₀2 : x₀ + x₀ = u := by
    by_contra hne
    have hxy : x₀ ≠ y₀ := fun e => hne (by subst e; calc x₀ + x₀ = (u - x₀) + x₀ := by rw [hy₀u]
                                                         _ = u := sub_add_cancel u x₀)
    exact hu (mem_sig_two.mpr ⟨x₀, hx₀D, y₀, hy₀D, hxy, by rw [← hy₀u]; abel⟩)
  -- Shift D by -x₀ to get E with 0 ∈ E and 0 ∉ sig 2 E
  let E := (-x₀) +ᵥ D
  have hEc : E.card = 5 := by rw [card_vadd_finset, hD]
  have h0E : (0 : ZMod 8) ∈ E := mem_vadd_finset.mpr ⟨x₀, hx₀D, by simp [vadd_eq_add]⟩
  have h0not : (0 : ZMod 8) ∉ sig 2 E := by
    intro hmem
    obtain ⟨a, ha, b, hb, hab, hsum⟩ := mem_sig_two.mp hmem
    obtain ⟨a', ha'D, rfl⟩ := mem_vadd_finset.mp ha
    obtain ⟨b', hb'D, rfl⟩ := mem_vadd_finset.mp hb
    apply hu
    refine mem_sig_two.mpr ⟨a', ha'D, b', hb'D, fun e => hab (by rw [e]), ?_⟩
    simp only [vadd_eq_add] at hsum
    calc a' + b' = (-x₀ + a' + (-x₀ + b')) + (x₀ + x₀) := by abel
      _ = 0 + u := by rw [hsum, hx₀2]
      _ = u := zero_add u
  have hanti : ∀ z : ZMod 8, z ∈ E → -z ∈ E → z = 0 ∨ z = 4 := by
    intro z hz hnz
    by_cases hzeq : z = -z
    · have h2z : z + z = 0 := by
        calc z + z = z + (-z) := by conv_rhs => rw [← hzeq]
          _ = 0 := add_neg_cancel z
      exact (two_mul_eq_zero_iff (m := 4) (by omega) z).mp h2z
    · exact (h0not (mem_sig_two.mpr ⟨z, hz, -z, hnz, hzeq, add_neg_cancel z⟩)).elim
  -- E contains 0, 4, and exactly one from each of {1, 7}, {2, 6}, {3, 5}
  have hpair_atmost : ∀ z : ZMod 8, z ≠ -z → (E ∩ {z, -z}).card ≤ 1 := by
    intro z hz
    by_contra! hgt
    have hle : (E ∩ {z, -z}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
    have heq : E ∩ {z, -z} = {z, -z} :=
      eq_of_subset_of_card_le inter_subset_right (by rw [card_pair hz]; omega)
    have hzE : z ∈ E := (mem_inter.mp (heq.symm ▸ mem_insert_self z {-z})).1
    have hnzE : -z ∈ E := (mem_inter.mp (heq.symm ▸ mem_insert_of_mem (mem_singleton_self (-z)))).1
    rcases hanti z hzE hnzE with rfl | rfl <;> exact hz (by decide)
  have h17 : (E ∩ {1, 7}).card ≤ 1 := hpair_atmost 1 (by decide)
  have h26 : (E ∩ {2, 6}).card ≤ 1 := hpair_atmost 2 (by decide)
  have h35 : (E ∩ {3, 5}).card ≤ 1 := hpair_atmost 3 (by decide)
  have h04 : (E ∩ {0, 4}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
  have hpart : E.card ≤ (E ∩ {0, 4}).card + (E ∩ {1, 7}).card + (E ∩ {2, 6}).card + (E ∩ {3, 5}).card := by
    have hsub : E ⊆ (E ∩ {0, 4}) ∪ (E ∩ {1, 7}) ∪ (E ∩ {2, 6}) ∪ (E ∩ {3, 5}) := by
      intro z hz
      have hz8 : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 := by
        have hlt := ZMod.val_lt z
        rw [← ZMod.natCast_zmod_val z]
        generalize z.val = n at hlt
        interval_cases n <;> simp
      rcases hz8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hz]
    have h1 := card_le_card hsub
    have h2 := card_union_le ((E ∩ {0, 4}) ∪ (E ∩ {1, 7}) ∪ (E ∩ {2, 6})) (E ∩ {3, 5})
    have h3 := card_union_le ((E ∩ {0, 4}) ∪ (E ∩ {1, 7})) (E ∩ {2, 6})
    have h4 := card_union_le (E ∩ {0, 4}) (E ∩ {1, 7})
    omega
  have h4E : (4 : ZMod 8) ∈ E := by
    have h04eq : (E ∩ {0, 4}).card = 2 := by omega
    have heq : E ∩ {0, 4} = {0, 4} :=
      eq_of_subset_of_card_le inter_subset_right (by rw [card_pair (by decide : (0 : ZMod 8) ≠ 4), h04eq])
    exact (mem_inter.mp (heq.symm ▸ mem_insert_of_mem (mem_singleton_self 4))).1
  have hpick : ∀ p q : ZMod 8, (E ∩ {p, q}).card = 1 → (p ∈ E ∨ q ∈ E) := by
    intro p q hc
    obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (E ∩ {p, q}).card)
    obtain ⟨hzE, hzpq⟩ := mem_inter.mp hz
    rcases mem_insert.mp hzpq with rfl | hq'
    · exact Or.inl hzE
    · rw [mem_singleton.mp hq'] at hzE; exact Or.inr hzE
  have h17p : (1 : ZMod 8) ∈ E ∨ (7 : ZMod 8) ∈ E := hpick 1 7 (by omega)
  have h26p : (2 : ZMod 8) ∈ E ∨ (6 : ZMod 8) ∈ E := hpick 2 6 (by omega)
  have h35p : (3 : ZMod 8) ∈ E ∨ (5 : ZMod 8) ∈ E := hpick 3 5 (by omega)
  have hE_eq : ∀ a b c : ZMod 8, a ∈ ({1, 7} : Finset (ZMod 8)) → b ∈ ({2, 6} : Finset (ZMod 8)) →
      c ∈ ({3, 5} : Finset (ZMod 8)) → a ∈ E → b ∈ E → c ∈ E → E = {0, 4, a, b, c} := by
    intro a b c ha hb hc haE hbE hcE
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [hEc]
      have h5 : ({0, 4, a, b, c} : Finset (ZMod 8)).card = 5 := by
        simp only [mem_insert, mem_singleton] at ha hb hc
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide
      omega
  have hcheck : ∀ E' : Finset (ZMod 8),
      (E' = {0, 4, 1, 2, 3} ∨ E' = {0, 4, 1, 2, 5} ∨ E' = {0, 4, 1, 6, 3} ∨ E' = {0, 4, 1, 6, 5} ∨
       E' = {0, 4, 7, 2, 3} ∨ E' = {0, 4, 7, 2, 5} ∨ E' = {0, 4, 7, 6, 3} ∨ E' = {0, 4, 7, 6, 5}) →
      (∀ v : ZMod 8, v ≠ 0 → v ∈ sig 2 E') ∧ (∑ x ∈ E', x) ∈ E' := by
    intro E' hdisj
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide⟩
  have hE_disj : E = {0, 4, 1, 2, 3} ∨ E = {0, 4, 1, 2, 5} ∨ E = {0, 4, 1, 6, 3} ∨ E = {0, 4, 1, 6, 5} ∨
       E = {0, 4, 7, 2, 3} ∨ E = {0, 4, 7, 2, 5} ∨ E = {0, 4, 7, 6, 3} ∨ E = {0, 4, 7, 6, 5} := by
    rcases h17p with h1 | h7 <;> rcases h26p with h2 | h6 <;> rcases h35p with h3 | h5
    · exact Or.inl (hE_eq 1 2 3 (by simp) (by simp) (by simp) h1 h2 h3)
    · exact Or.inr (Or.inl (hE_eq 1 2 5 (by simp) (by simp) (by simp) h1 h2 h5))
    · exact Or.inr (Or.inr (Or.inl (hE_eq 1 6 3 (by simp) (by simp) (by simp) h1 h6 h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hE_eq 1 6 5 (by simp) (by simp) (by simp) h1 h6 h5))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hE_eq 7 2 3 (by simp) (by simp) (by simp) h7 h2 h3)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hE_eq 7 2 5 (by simp) (by simp) (by simp) h7 h2 h5))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hE_eq 7 6 3 (by simp) (by simp) (by simp) h7 h6 h3)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hE_eq 7 6 5 (by simp) (by simp) (by simp) h7 h6 h5)))))))
  obtain ⟨hE_all, hE_sum⟩ := hcheck E hE_disj
  constructor
  · intro v hvu
    have hv' : v - u ≠ 0 := sub_ne_zero.mpr hvu
    obtain ⟨a, haE, b, hbE, hab, hsum⟩ := mem_sig_two.mp (hE_all (v - u) hv')
    obtain ⟨a', ha'D, rfl⟩ := mem_vadd_finset.mp haE
    obtain ⟨b', hb'D, rfl⟩ := mem_vadd_finset.mp hbE
    refine mem_sig_two.mpr ⟨a', ha'D, b', hb'D, fun e => hab (by rw [e]), ?_⟩
    simp only [vadd_eq_add] at hsum
    calc a' + b' = (-x₀ + a' + (-x₀ + b')) + (x₀ + x₀) := by abel
      _ = (v - u) + u := by rw [hsum, hx₀2]
      _ = v := sub_add_cancel v u
  · have hsumE : ∑ x ∈ E, x = (∑ x ∈ D, x) - 5 • x₀ := by
      have h1 : ∑ x ∈ E, x = ∑ x ∈ D, (-x₀ + x) := by
        rw [show E = D.image (fun x => -x₀ + x) from rfl, sum_image]
        intro a _ b _ h; exact add_left_cancel h
      rw [h1, sum_add_distrib, sum_const, hD]; simp [sub_eq_add_neg]; abel
    obtain ⟨z, hzD, hzE⟩ := mem_vadd_finset.mp hE_sum
    have hzeq : z = (∑ x ∈ D, x) - (u + u) := by
      simp only [vadd_eq_add] at hzE
      have h5 : (5 : ℕ) • x₀ = (x₀ + x₀) + (x₀ + x₀) + x₀ := by
        rw [nsmul_eq_mul]; push_cast; ring
      calc z = (-x₀ + z) + x₀ := by abel
        _ = (∑ x ∈ E, x) + x₀ := by rw [hzE]
        _ = ((∑ x ∈ D, x) - 5 • x₀) + x₀ := by rw [hsumE]
        _ = (∑ x ∈ D, x) - (u + u) := by rw [h5, hx₀2]; abel
    rwa [← hzeq]

lemma case_m4_d3_h2 {D H : Finset (ZMod 8)} (hDH : Disjoint D H)
    (hD : D.card = 3 + H.card) (hH2 : H.card = 2) :
    ∃ (R : Finset (ZMod 8)) (r : ZMod 8), R.card = 3 ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ r → t ∈ D) ∧
      (∑ t ∈ R, t) + (∑ t ∈ H, t) = (4 : ZMod 8) + ∑ t ∈ D, t := by
  have hD5 : D.card = 5 := by omega
  let t := (∑ x ∈ H, x) - (4 : ZMod 8)
  by_cases ht : t ∈ sig 2 D
  · exact win_opt1 (m := 4) hDH hD (by rwa [hH2])
  · obtain ⟨huniq, hsumD⟩ := zmod8_card5_unique_miss D hD5 t ht
    have hlt : (D ∪ H).card < (univ : Finset (ZMod 8)).card := by
      rw [card_union_of_disjoint hDH, card_univ, ZMod.card]; omega
    obtain ⟨c, _, hcnot⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hcD : c ∉ D := fun hm => hcnot (mem_union_left _ hm)
    have hne : (∑ x ∈ D, x) - (t + c) ≠ t := by
      intro heq
      apply hcD
      have : c = (∑ x ∈ D, x) - (t + t) := by
        calc c = (∑ x ∈ D, x) - ((∑ x ∈ D, x) - (t + c)) - t := by abel
          _ = (∑ x ∈ D, x) - t - t := by rw [heq]
          _ = (∑ x ∈ D, x) - (t + t) := by abel
      rwa [this]
    obtain ⟨X, hXD, hXc, hXs⟩ := mem_sig.mp (huniq _ hne)
    have htc3 : t + c ∈ sig 3 D := by
      refine mem_sig.mpr ⟨D \ X, sdiff_subset, ?_, ?_⟩
      · rw [card_sdiff_of_subset hXD, hD5, hXc]
      · have hs := sum_sdiff (f := fun x : ZMod 8 => x) hXD
        rw [hXs] at hs
        calc ∑ x ∈ D \ X, x = (∑ x ∈ D \ X, x) + ((∑ x ∈ D, x) - (t + c)) - ((∑ x ∈ D, x) - (t + c)) := by abel
          _ = (∑ x ∈ D, x) - ((∑ x ∈ D, x) - (t + c)) := by rw [hs]
          _ = t + c := by abel
    apply win_opt2_elem (m := 4) (by omega) hDH hD (s := t + c) (by rwa [hH2])
    simpa [t] using hcnot

/-- Special case (m = 9, d = 6, h = 2) when D is not in an even-subgroup coset. -/
lemma case_9_6_2 {D H : Finset (ZMod (2 * 9))} (hDH : Disjoint D H)
    (hD : D.card = 6 + H.card) (hH2 : H.card = 2)
    (hnot_even : ∀ a : ZMod (2 * 9), ¬ (D ⊆ a +ᵥ sgFin (evenSubgroup 9))) :
    ∃ (R : Finset (ZMod (2 * 9))) (r : ZMod (2 * 9)), R.card = 6 ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ r → t ∈ D) ∧
      (∑ t ∈ R, t) + (∑ t ∈ H, t) = (9 : ZMod (2 * 9)) + ∑ t ∈ D, t := by
  have hD8 : D.card = 8 := by omega
  apply win_opt2_card (by omega) hDH hD
  rw [hH2]
  have hT2_ge : 4 ≤ (Tset 2 D).card := by
    have h := card_Tset_lower D univ 2 18 (subset_univ _) (by simp [ZMod.card]) (by omega)
    rw [hD8] at h; omega
  have hsub3 : D + Tset 2 D ⊆ sig 3 D := add_Tset2_subset_sig_three D
  suffices h11 : 10 < (D + Tset 2 D).card by exact lt_of_lt_of_le h11 (card_le_card hsub3)
  by_contra! hle10
  let K := finStab (D + Tset 2 D)
  have hk := kneser D (Tset 2 D) (card_pos.mp (by omega)) (card_pos.mp (by omega))
  change (D + sgFin K).card + (Tset 2 D + sgFin K).card ≤ (D + Tset 2 D).card + (sgFin K).card at hk
  have hdvd : (sgFin K).card ∣ 18 := by simpa [ZMod.card] using sgFin_card_dvd_card_group K
  have hle18 : (sgFin K).card ≤ 18 := Nat.le_of_dvd (by omega) hdvd
  have hKcases : (sgFin K).card ∈ ({1, 2, 3, 6, 9, 18} : Finset ℕ) := by
    have hdiv : ∀ x ≤ 18, x ∣ 18 → x ∈ ({1, 2, 3, 6, 9, 18} : Finset ℕ) := by decide
    exact hdiv _ hle18 hdvd
  have hdA := sgFin_card_dvd_add_sgFin D K
  have hdB := sgFin_card_dvd_add_sgFin (Tset 2 D) K
  have hleA := card_le_card_add_sgFin D K
  have hleB := card_le_card_add_sgFin (Tset 2 D) K
  simp only [mem_insert, mem_singleton] at hKcases
  rcases hKcases with h1 | h2 | h3 | h6 | h9 | h18
  · omega
  · -- |K| = 2: K = {0, 9}; if |Tset 2 D| >= 5 then |Tset 2 D + K| >= 6 -> 8 + 6 - 2 = 12 > 10
    by_cases hT2_5 : 5 ≤ (Tset 2 D).card
    · rw [h2] at hdB; obtain ⟨q, hq⟩ := hdB; omega
    · have hT2_eq4 : (Tset 2 D).card = 4 := by omega
      have h9K : (9 : ZMod (2 * 9)) ∈ K := by
        have hne : ∃ x ∈ K, x ≠ 0 := by
          by_contra! hall
          have hsub : sgFin K ⊆ {0} := fun x hx => mem_singleton.mpr (hall x (mem_sgFin.mp hx))
          have := card_le_card hsub; simp at this; omega
        obtain ⟨x, hxK, hx0⟩ := hne
        have hKeq : ({0, x} : Finset (ZMod (2 * 9))) = sgFin K :=
          eq_of_subset_of_card_le (by
            intro y hy; rcases mem_insert.mp hy with rfl | hy'
            · exact mem_sgFin.mpr K.zero_mem
            · rw [mem_singleton.mp hy']; exact mem_sgFin.mpr hxK) (by rw [card_pair hx0.symm, h2])
        have hxx : x + x ∈ sgFin K := mem_sgFin.mpr (K.add_mem hxK hxK)
        rw [← hKeq] at hxx
        have hxx0 : x + x = 0 := by
          rcases mem_insert.mp hxx with h0 | h1
          · exact h0
          · rw [mem_singleton] at h1
            exact (hx0 (add_left_cancel (h1.trans (add_zero x).symm))).elim
        rcases (two_mul_eq_zero_iff (m := 9) (by omega) x).mp hxx0 with rfl | rfl
        · exact (hx0 rfl).elim
        · exact hxK
      have hDK8 : (D + sgFin K).card = 8 := by rw [h2] at hdA; obtain ⟨q, hq⟩ := hdA; omega
      have hDKeq : D = D + sgFin K :=
        eq_of_subset_of_card_le (subset_add_sgFin D K) (by omega)
      have hD9 : ∀ x ∈ D, x + (9 : ZMod (2 * 9)) ∈ D := by
        intro x hx
        rw [hDKeq]
        exact mem_add.mpr ⟨x, hx, 9, mem_sgFin.mpr h9K, rfl⟩
      obtain ⟨a, haD⟩ := card_pos.mp (by omega : 0 < D.card)
      let E := (D.erase a).erase (a + 9)
      have hE6 : 6 ≤ E.card := by
        have h1 := card_erase_of_mem haD
        have h2' : (D.erase a).card - 1 ≤ E.card := pred_card_le_card_erase
        omega
      have hEsub : a +ᵥ E ⊆ Tset 2 D := by
        intro z hz
        obtain ⟨b, hbE, rfl⟩ := mem_vadd_finset.mp hz
        have hba9 : b ≠ a + 9 := (mem_erase.mp hbE).1
        have hba : b ≠ a := (mem_erase.mp (mem_of_mem_erase hbE)).1
        have hbD : b ∈ D := mem_of_mem_erase (mem_of_mem_erase hbE)
        simp only [vadd_eq_add]
        rw [mem_Tset]
        have h2p := two_mul_pairCount D (a + b)
        have ha9D : a + 9 ∈ D := hD9 a haD
        have hb9D : b + 9 ∈ D := hD9 b hbD
        have h90 : (9 : ZMod (2 * 9)) ≠ 0 := half_ne_zero (m := 9) (by omega)
        have h99 : (9 : ZMod (2 * 9)) + 9 = 0 := half_add_half 9
        have hsub4 : ({a, b, a + 9, b + 9} : Finset (ZMod (2 * 9))) ⊆ pairFilter D (a + b) := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact mem_filter.mpr ⟨haD, by simpa using hbD, by simpa using hba.symm⟩
          · exact mem_filter.mpr ⟨hbD, by simpa using haD, by simpa using hba⟩
          · have heq : a + b - (a + 9) = b + 9 := by
              calc a + b - (a + 9) = b - 9 + (9 + 9) := by rw [h99]; abel
                _ = b + 9 := by abel
            refine mem_filter.mpr ⟨ha9D, heq ▸ hb9D, ?_⟩
            rw [heq]; intro e; exact hba (add_right_cancel e).symm
          · have heq : a + b - (b + 9) = a + 9 := by
              calc a + b - (b + 9) = a - 9 + (9 + 9) := by rw [h99]; abel
                _ = a + 9 := by abel
            refine mem_filter.mpr ⟨hb9D, heq ▸ ha9D, ?_⟩
            rw [heq]; intro e; exact hba (add_right_cancel e)
        have hne1 : a ≠ b := hba.symm
        have hne2 : a ≠ a + 9 := fun e => h90 (add_left_cancel (e.symm.trans (add_zero a).symm))
        have hne3 : a ≠ b + 9 := fun e => hba9 (by
          calc b = (b + 9) - 9 + (9 + 9) := by rw [h99]; abel
            _ = a + 9 := by rw [← e]; abel)
        have hne4 : b ≠ a + 9 := hba9
        have hne5 : b ≠ b + 9 := fun e => h90 (add_left_cancel (e.symm.trans (add_zero b).symm))
        have hne6 : a + 9 ≠ b + 9 := fun e => hba (add_right_cancel e).symm
        have hc4 : ({a, b, a + 9, b + 9} : Finset (ZMod (2 * 9))).card = 4 := by
          rw [card_insert_of_notMem (by simp [hne1, hne2, hne3]),
            card_insert_of_notMem (by simp [hne4, hne5]), card_pair hne6]
        have := card_le_card hsub4
        omega
      have hT2_6 : 6 ≤ (Tset 2 D).card := by
        have := card_le_card hEsub; rw [card_vadd_finset] at this; omega
      omega
  · rw [h3] at hdA hdB
    have : 9 ≤ (D + sgFin K).card := by obtain ⟨q, hq⟩ := hdA; omega
    have : 6 ≤ (Tset 2 D + sgFin K).card := by obtain ⟨q, hq⟩ := hdB; omega
    omega
  · rw [h6] at hdA hdB
    have : 12 ≤ (D + sgFin K).card := by obtain ⟨q, hq⟩ := hdA; omega
    have : 6 ≤ (Tset 2 D + sgFin K).card := by obtain ⟨q, hq⟩ := hdB; omega
    omega
  · have hKeq := proper_subgroup_eq_even (m := 9) (by omega) K (by omega) (by omega)
    obtain ⟨a₀, ha₀⟩ := card_pos.mp (by omega : 0 < D.card)
    have hex : ∃ a₁ ∈ D, a₁ ∉ a₀ +ᵥ sgFin (evenSubgroup 9) := by
      by_contra! hall; exact hnot_even a₀ hall
    obtain ⟨a₁, ha₁, ha₁_not⟩ := hex
    have hpar_ne : a₁.val % 2 ≠ a₀.val % 2 := fun h => ha₁_not (mem_vadd_evenSubgroup.mpr h)
    have hfull' : D + sgFin K = univ := by
      rw [hKeq]
      refine eq_univ_iff_forall.mpr fun x => ?_
      by_cases hxp : x.val % 2 = a₀.val % 2
      · obtain ⟨k, hk', rfl⟩ := mem_vadd_finset.mp (mem_vadd_evenSubgroup.mpr hxp)
        exact mem_add.mpr ⟨a₀, ha₀, k, hk', rfl⟩
      · obtain ⟨k, hk', rfl⟩ := mem_vadd_finset.mp (mem_vadd_evenSubgroup.mpr (by omega : x.val % 2 = a₁.val % 2))
        exact mem_add.mpr ⟨a₁, ha₁, k, hk', rfl⟩
    have h18 : (D + sgFin K).card = 18 := by rw [hfull', card_univ, ZMod.card]
    have hB9 : 9 ≤ (Tset 2 D + sgFin K).card := by
      rw [h9] at hdB; obtain ⟨q, hq⟩ := hdB; omega
    omega
  · have hd := sgFin_card_dvd_card_of_le_finStab (S := D + Tset 2 D) (H := K) le_rfl
    have hpos' : 0 < (D + Tset 2 D).card := card_pos.mpr ((card_pos.mp (by omega)).add (card_pos.mp (by omega)))
    have := Nat.le_of_dvd hpos' hd
    omega

/-- Special case (m = 9, d = 6, h = 3) when D is not in an even-subgroup coset. -/
lemma case_9_6_3 {D H : Finset (ZMod (2 * 9))} (hDH : Disjoint D H)
    (hD : D.card = 6 + H.card) (hH3 : H.card = 3)
    (hnot_even : ∀ a : ZMod (2 * 9), ¬ (D ⊆ a +ᵥ sgFin (evenSubgroup 9))) :
    ∃ (R : Finset (ZMod (2 * 9))) (r : ZMod (2 * 9)), R.card = 6 ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ r → t ∈ D) ∧
      (∑ t ∈ R, t) + (∑ t ∈ H, t) = (9 : ZMod (2 * 9)) + ∑ t ∈ D, t := by
  have hD9 : D.card = 9 := by omega
  by_cases hT3 : (Tset 3 D).Nonempty
  · by_cases hsig13 : 13 ≤ (sig 2 D).card
    · apply win_opt2_card (by omega) hDH hD
      rw [hH3]
      obtain ⟨s₀, hs₀⟩ := hT3
      have hsub : s₀ +ᵥ sig 2 D ⊆ sig 4 D := by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := mem_vadd_finset.mp hz
        exact sig_two_add_Tset3_subset_sig_four D (mem_add.mpr ⟨u, hu, s₀, hs₀, by simp [vadd_eq_add, add_comm]⟩)
      have := card_le_card hsub
      rw [card_vadd_finset] at this
      change 6 + 2 * 3 < (sig 4 D).card
      omega
    · -- (sig 2 D).card ≤ 12; show (sig 2 D).card = 12 by Freiman 3/2!
      have hsig12 : (sig 2 D).card = 12 := by
        by_contra hne
        have hle11 : (sig 2 D).card ≤ 11 := by omega
        obtain ⟨K, ⟨e₀, _, hDK⟩, hKineq⟩ := freiman_sig_two D (card_pos.mp (by omega)) (by omega)
        rw [hD9] at hKineq
        have hKge9 : 9 ≤ (sgFin K).card := by
          have := card_le_card hDK; rwa [card_vadd_finset, hD9] at this
        have hKlt18 : (sgFin K).card < 18 := by
          by_contra! h18
          have := Nat.mul_le_mul (show 17 ≤ (sgFin K).card - 1 by omega)
            (show 5 ≤ 2 * 9 - 2 - (sig 2 D).card by omega)
          omega
        have hKeq := proper_subgroup_eq_even (m := 9) (by omega) K hKlt18 (by omega)
        exact hnot_even e₀ (hKeq ▸ hDK)
      have hT3_6 : 6 ≤ (Tset 3 D).card := by
        have h := card_Tset_lower D (sig 2 D) 3 12 Subset.rfl (by omega) (by omega)
        rw [hD9] at h; omega
      apply win_opt2_card (by omega) hDH hD
      rw [hH3]
      have hsub4 : sig 2 D + Tset 3 D ⊆ sig 4 D := sig_two_add_Tset3_subset_sig_four D
      suffices h13 : 12 < (sig 2 D + Tset 3 D).card by exact lt_of_lt_of_le h13 (card_le_card hsub4)
      let K := finStab (sig 2 D + Tset 3 D)
      have hk := kneser (sig 2 D) (Tset 3 D) (card_pos.mp (by omega)) hT3
      change (sig 2 D + sgFin K).card + (Tset 3 D + sgFin K).card ≤
        (sig 2 D + Tset 3 D).card + (sgFin K).card at hk
      have hdvd : (sgFin K).card ∣ 18 := by
        simpa [ZMod.card] using sgFin_card_dvd_card_group K
      have hle18 : (sgFin K).card ≤ 18 := Nat.le_of_dvd (by omega) hdvd
      have hKcases : (sgFin K).card ∈ ({1, 2, 3, 6, 9, 18} : Finset ℕ) := by
        have hdiv : ∀ x ≤ 18, x ∣ 18 → x ∈ ({1, 2, 3, 6, 9, 18} : Finset ℕ) := by decide
        exact hdiv _ hle18 hdvd
      have hdA := sgFin_card_dvd_add_sgFin (sig 2 D) K
      have hdB := sgFin_card_dvd_add_sgFin (Tset 3 D) K
      have hleA := card_le_card_add_sgFin (sig 2 D) K
      have hleB := card_le_card_add_sgFin (Tset 3 D) K
      simp only [mem_insert, mem_singleton] at hKcases
      rcases hKcases with h1 | h2 | h3 | h6 | h9 | h18
      · omega
      · omega
      · omega
      · -- |K| = 6: show K = {x | x.val % 3 = 0}, and sig 2 D hits all 3 residues mod 3!
        have hK_mod3 : ∀ x ∈ K, x.val % 3 = 0 := by
          intro x hxK
          by_contra hne
          have hmem : ∀ n : ℕ, n • x ∈ sgFin K := fun n => mem_sgFin.mpr (K.nsmul_mem hxK n)
          have hsub : ({0, 1 • x, 2 • x, 3 • x, 4 • x, 5 • x, 6 • x} : Finset (ZMod 18)) ⊆ sgFin K := by
            intro y hy
            simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact mem_sgFin.mpr K.zero_mem
            all_goals exact hmem _
          have hc7 : ({0, 1 • x, 2 • x, 3 • x, 4 • x, 5 • x, 6 • x} : Finset (ZMod 18)).card = 7 := by
            fin_cases x <;> first | (exfalso; exact hne (by decide)) | decide
          have := card_le_card hsub
          omega
        -- Partition D by x.val % 3
        let D0 := D.filter (fun x : ZMod 18 => x.val % 3 = 0)
        let D1 := D.filter (fun x : ZMod 18 => x.val % 3 = 1)
        let D2 := D.filter (fun x : ZMod 18 => x.val % 3 = 2)
        have hle6 : ∀ r : ℕ, (D.filter (fun x : ZMod 18 => x.val % 3 = r)).card ≤ 6 := by
          intro r
          have h1 : (D.filter (fun x : ZMod 18 => x.val % 3 = r)).card ≤
              (univ.filter (fun x : ZMod 18 => x.val % 3 = r)).card :=
            card_le_card (filter_subset_filter _ (subset_univ D))
          have h2 : ∀ r' < 3, (univ.filter (fun x : ZMod 18 => x.val % 3 = r')).card = 6 := by decide
          by_cases hr : r < 3
          · linarith [h2 r hr]
          · have : D.filter (fun x : ZMod 18 => x.val % 3 = r) = ∅ := by
              rw [filter_eq_empty_iff]; intro x _; omega
            rw [this, card_empty]; omega
        have hD0le : D0.card ≤ 6 := hle6 0
        have hD1le : D1.card ≤ 6 := hle6 1
        have hD2le : D2.card ≤ 6 := hle6 2
        have hDsum : D0.card + D1.card + D2.card = 9 := by
          have hu : D0 ∪ D1 ∪ D2 = D := by
            ext x; simp only [mem_union, mem_filter, D0, D1, D2]
            constructor
            · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
            · intro hx; have : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
              rcases this with h | h | h
              · exact Or.inl (Or.inl ⟨hx, h⟩)
              · exact Or.inl (Or.inr ⟨hx, h⟩)
              · exact Or.inr ⟨hx, h⟩
          have hd01 : Disjoint D0 D1 := disjoint_left.mpr fun x h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have hd02 : Disjoint D0 D2 := disjoint_left.mpr fun x h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have hd12 : Disjoint D1 D2 := disjoint_left.mpr fun x h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          rw [← hD9, ← hu, card_union_of_disjoint (disjoint_union_left.mpr ⟨hd02, hd12⟩),
            card_union_of_disjoint hd01]
        -- Helper: mod3 of sum of two elements
        have mod3_add : ∀ a b : ZMod 18, (a + b).val % 3 = (a.val % 3 + b.val % 3) % 3 := by
          intro a b
          rw [ZMod.val_add, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 18)]
          omega
        -- Helper: two distinct elements from Di give (2*i) % 3; one from Di, one from Dj (i ≠ j) give (i+j) % 3
        have hhit_same : ∀ i : ℕ, 2 ≤ (D.filter (fun x : ZMod 18 => x.val % 3 = i)).card →
            ∃ s ∈ sig 2 D, s.val % 3 = (i + i) % 3 := by
          intro i hc
          obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < (D.filter (fun x : ZMod 18 => x.val % 3 = i)).card)
          obtain ⟨haD, hai⟩ := mem_filter.mp ha
          obtain ⟨hbD, hbi⟩ := mem_filter.mp hb
          exact ⟨a + b, mem_sig_two.mpr ⟨a, haD, b, hbD, hab, rfl⟩, by rw [mod3_add, hai, hbi]⟩
        have hhit_diff : ∀ i j : ℕ, i ≠ j →
            1 ≤ (D.filter (fun x : ZMod 18 => x.val % 3 = i)).card →
            1 ≤ (D.filter (fun x : ZMod 18 => x.val % 3 = j)).card →
            ∃ s ∈ sig 2 D, s.val % 3 = (i + j) % 3 := by
          intro i j hij hci hcj
          obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (D.filter (fun x : ZMod 18 => x.val % 3 = i)).card)
          obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (D.filter (fun x : ZMod 18 => x.val % 3 = j)).card)
          obtain ⟨haD, hai⟩ := mem_filter.mp ha
          obtain ⟨hbD, hbj⟩ := mem_filter.mp hb
          have hab : a ≠ b := fun e => hij (hai.symm.trans ((congrArg (fun z : ZMod 18 => z.val % 3) e).trans hbj))
          exact ⟨a + b, mem_sig_two.mpr ⟨a, haD, b, hbD, hab, rfl⟩, by rw [mod3_add, hai, hbj]⟩
        have hall3 : ∀ r : ℕ, r < 3 → ∃ s ∈ sig 2 D, s.val % 3 = r := by
          have h0 : ∃ s ∈ sig 2 D, s.val % 3 = 0 := by
            by_cases h1 : 1 ≤ D1.card ∧ 1 ≤ D2.card
            · simpa using hhit_diff 1 2 (by omega) h1.1 h1.2
            · exact hhit_same 0 (by change 2 ≤ D0.card; omega)
          have h1 : ∃ s ∈ sig 2 D, s.val % 3 = 1 := by
            by_cases h01 : 1 ≤ D0.card ∧ 1 ≤ D1.card
            · simpa using hhit_diff 0 1 (by omega) h01.1 h01.2
            · simpa using hhit_same 2 (by change 2 ≤ D2.card; omega)
          have h2 : ∃ s ∈ sig 2 D, s.val % 3 = 2 := by
            by_cases h02 : 1 ≤ D0.card ∧ 1 ≤ D2.card
            · simpa using hhit_diff 0 2 (by omega) h02.1 h02.2
            · simpa using hhit_same 1 (by change 2 ≤ D1.card; omega)
          intro r hr
          interval_cases r
          · exact h0
          · exact h1
          · exact h2
        -- Since sig 2 D hits all 3 residues mod 3, |sig 2 D + sgFin K| = 18!
        have hA18 : (sig 2 D + sgFin K).card = 18 := by
          obtain ⟨s0, hs0, hs0r⟩ := hall3 0 (by omega)
          obtain ⟨s1, hs1, hs1r⟩ := hall3 1 (by omega)
          obtain ⟨s2, hs2, hs2r⟩ := hall3 2 (by omega)
          have hdisj : ∀ a b : ZMod 18, a.val % 3 ≠ b.val % 3 →
              Disjoint (a +ᵥ sgFin K) (b +ᵥ sgFin K) := by
            intro a b hab
            rw [disjoint_left]
            intro y hy1 hy2
            obtain ⟨k₁, hk₁, rfl⟩ := mem_vadd_finset.mp hy1
            obtain ⟨k₂, hk₂, hy2⟩ := mem_vadd_finset.mp hy2
            simp only [vadd_eq_add] at hy2
            have h1 := mod3_add a k₁
            have h2 := mod3_add b k₂
            rw [hK_mod3 k₁ (mem_sgFin.mp hk₁)] at h1
            rw [hK_mod3 k₂ (mem_sgFin.mp hk₂)] at h2
            rw [← hy2] at h1
            omega
          have hsub : (s0 +ᵥ sgFin K) ∪ (s1 +ᵥ sgFin K) ∪ (s2 +ᵥ sgFin K) ⊆ sig 2 D + sgFin K := by
            refine union_subset (union_subset ?_ ?_) ?_
            · intro y hy; obtain ⟨k, hk', rfl⟩ := mem_vadd_finset.mp hy; exact mem_add.mpr ⟨s0, hs0, k, hk', rfl⟩
            · intro y hy; obtain ⟨k, hk', rfl⟩ := mem_vadd_finset.mp hy; exact mem_add.mpr ⟨s1, hs1, k, hk', rfl⟩
            · intro y hy; obtain ⟨k, hk', rfl⟩ := mem_vadd_finset.mp hy; exact mem_add.mpr ⟨s2, hs2, k, hk', rfl⟩
          have hc := card_le_card hsub
          rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj s0 s2 (by omega), hdisj s1 s2 (by omega)⟩),
            card_union_of_disjoint (hdisj s0 s1 (by omega)),
            card_vadd_finset, card_vadd_finset, card_vadd_finset, h6] at hc
          have hle := card_le_univ (sig 2 D + sgFin K)
          rw [ZMod.card] at hle
          omega
        omega
      · rw [h9] at hdA
        have : 18 ≤ (sig 2 D + sgFin K).card := by obtain ⟨q, hq⟩ := hdA; omega
        omega
      · have hd := sgFin_card_dvd_card_of_le_finStab (S := sig 2 D + Tset 3 D) (H := K) le_rfl
        have hpos : 0 < (sig 2 D + Tset 3 D).card := card_pos.mpr ((card_pos.mp (by omega)).add hT3)
        have := Nat.le_of_dvd hpos hd
        omega
  · -- Tset 3 D = ∅: so pairCount D s <= 2 for all s, and sum = 36 = 2 * 18, hence Tset 2 D = univ!
    rw [not_nonempty_iff_eq_empty] at hT3
    have hle2 : ∀ s : ZMod (2 * 9), pairCount D s ≤ 2 := by
      intro s
      by_contra! h3
      have : s ∈ Tset 3 D := mem_Tset.mpr h3
      rw [hT3] at this
      exact notMem_empty s this
    have hT2_univ : Tset 2 D = univ := by
      refine eq_univ_iff_forall.mpr fun s => ?_
      rw [mem_Tset]
      by_contra! hlt
      have hsum_er : ∑ x ∈ (univ : Finset (ZMod (2 * 9))).erase s, pairCount D x ≤ 17 * 2 := by
        calc ∑ x ∈ (univ : Finset (ZMod (2 * 9))).erase s, pairCount D x
            ≤ ∑ _x ∈ (univ : Finset (ZMod (2 * 9))).erase s, 2 := sum_le_sum (fun x _ => hle2 x)
          _ = ((univ : Finset (ZMod (2 * 9))).erase s).card * 2 := by simp
          _ = 17 * 2 := by rw [card_erase_of_mem (mem_univ s), card_univ, ZMod.card]
      have hsplit := sum_erase_add (univ : Finset (ZMod (2 * 9))) (fun x => pairCount D x) (mem_univ s)
      have htot := sum_pairCount D
      rw [hD9] at htot
      omega
    have hsig3_univ : sig 3 D = univ := by
      refine eq_univ_iff_forall.mpr fun s => ?_
      apply add_Tset2_subset_sig_three D
      obtain ⟨a, haD⟩ := card_pos.mp (by omega : 0 < D.card)
      exact mem_add.mpr ⟨a, haD, s - a, hT2_univ ▸ mem_univ _, by abel⟩
    exact win_opt1 hDH hD (by rw [hH3, hsig3_univ]; exact mem_univ _)

/-- Special case (m = 7, d = 5, h = 3) when D is not in an even-subgroup coset. -/
lemma case_7_5_3 {D H : Finset (ZMod (2 * 7))} (hDH : Disjoint D H)
    (hD : D.card = 5 + H.card) (hH3 : H.card = 3)
    (_hnot_even : ∀ a : ZMod (2 * 7), ¬ (D ⊆ a +ᵥ sgFin (evenSubgroup 7))) :
    ∃ (R : Finset (ZMod (2 * 7))) (r : ZMod (2 * 7)), R.card = 5 ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ r → t ∈ D) ∧
      (∑ t ∈ R, t) + (∑ t ∈ H, t) = (7 : ZMod (2 * 7)) + ∑ t ∈ D, t := by
  have hD8 : D.card = 8 := by omega
  have hsig11 : 11 ≤ (sig 2 D).card := by
    have := sig_two_card_of_card_eq_m_add_one (m := 7) (by omega) hD8
    omega
  by_cases hsig12 : 12 ≤ (sig 2 D).card
  · by_cases hT3 : (Tset 3 D).Nonempty
    · apply win_opt2_card (by omega) hDH hD
      rw [hH3]
      obtain ⟨s₀, hs₀⟩ := hT3
      have hsub : s₀ +ᵥ sig 2 D ⊆ sig 4 D := fun z hz => by
        obtain ⟨u, hu, rfl⟩ := mem_vadd_finset.mp hz
        exact sig_two_add_Tset3_subset_sig_four D (mem_add.mpr ⟨u, hu, s₀, hs₀, by simp [vadd_eq_add, add_comm]⟩)
      have := card_le_card hsub; rw [card_vadd_finset] at this
      change 5 + 2 * 3 < (sig 4 D).card; omega
    · rw [not_nonempty_iff_eq_empty] at hT3
      have hle2 : ∀ s : ZMod (2 * 7), pairCount D s ≤ 2 := by
        intro s; by_contra! h3
        have : s ∈ Tset 3 D := mem_Tset.mpr h3
        rw [hT3] at this; exact notMem_empty s this
      have hT2_univ : Tset 2 D = univ := by
        refine eq_univ_iff_forall.mpr fun s => ?_
        rw [mem_Tset]; by_contra! hlt
        have hsum_er : ∑ x ∈ (univ : Finset (ZMod (2 * 7))).erase s, pairCount D x ≤ 13 * 2 := by
          calc ∑ x ∈ (univ : Finset (ZMod (2 * 7))).erase s, pairCount D x
              ≤ ∑ _x ∈ (univ : Finset (ZMod (2 * 7))).erase s, 2 := sum_le_sum (fun x _ => hle2 x)
            _ = ((univ : Finset (ZMod (2 * 7))).erase s).card * 2 := by simp
            _ = 13 * 2 := by rw [card_erase_of_mem (mem_univ s), card_univ, ZMod.card]
        have hsplit := sum_erase_add (univ : Finset (ZMod (2 * 7))) (fun x => pairCount D x) (mem_univ s)
        have htot := sum_pairCount D; rw [hD8] at htot; omega
      have hsig3_univ : sig 3 D = univ := by
        refine eq_univ_iff_forall.mpr fun s => ?_
        apply add_Tset2_subset_sig_three D
        obtain ⟨a, haD⟩ := card_pos.mp (by omega : 0 < D.card)
        exact mem_add.mpr ⟨a, haD, s - a, hT2_univ ▸ mem_univ _, by abel⟩
      exact win_opt1 hDH hD (by rw [hH3, hsig3_univ]; exact mem_univ _)
  · -- (sig 2 D).card = 11: |Tset 3 D| >= 3, apply Kneser to sig 2 D + Tset 3 D ⊆ sig 4 D!
    have hsig_eq : (sig 2 D).card = 11 := by omega
    have hT3_ge : 3 ≤ (Tset 3 D).card := by
      have h := card_Tset_lower D (sig 2 D) 3 11 Subset.rfl (by omega) (by omega)
      rw [hD8] at h; omega
    apply win_opt2_card (by omega) hDH hD
    rw [hH3]
    have hsub4 : sig 2 D + Tset 3 D ⊆ sig 4 D := sig_two_add_Tset3_subset_sig_four D
    suffices h12 : 11 < (sig 2 D + Tset 3 D).card by exact lt_of_lt_of_le h12 (card_le_card hsub4)
    let K := finStab (sig 2 D + Tset 3 D)
    have hk := kneser (sig 2 D) (Tset 3 D) (card_pos.mp (by omega)) (card_pos.mp (by omega))
    change (sig 2 D + sgFin K).card + (Tset 3 D + sgFin K).card ≤
      (sig 2 D + Tset 3 D).card + (sgFin K).card at hk
    have hdvd : (sgFin K).card ∣ 14 := by simpa [ZMod.card] using sgFin_card_dvd_card_group K
    have hle14 : (sgFin K).card ≤ 14 := Nat.le_of_dvd (by omega) hdvd
    have hKcases : (sgFin K).card ∈ ({1, 2, 7, 14} : Finset ℕ) := by
      have hdiv : ∀ x ≤ 14, x ∣ 14 → x ∈ ({1, 2, 7, 14} : Finset ℕ) := by decide
      exact hdiv _ hle14 hdvd
    have hdA := sgFin_card_dvd_add_sgFin (sig 2 D) K
    have hdB := sgFin_card_dvd_add_sgFin (Tset 3 D) K
    have hleA := card_le_card_add_sgFin (sig 2 D) K
    have hleB := card_le_card_add_sgFin (Tset 3 D) K
    simp only [mem_insert, mem_singleton] at hKcases
    rcases hKcases with h1 | h2 | h7 | h14
    · omega
    · rw [h2] at hdA hdB
      have : 12 ≤ (sig 2 D + sgFin K).card := by obtain ⟨q, hq⟩ := hdA; omega
      have : 4 ≤ (Tset 3 D + sgFin K).card := by obtain ⟨q, hq⟩ := hdB; omega
      omega
    · rw [h7] at hdA hdB
      have : 14 ≤ (sig 2 D + sgFin K).card := by obtain ⟨q, hq⟩ := hdA; omega
      have : 7 ≤ (Tset 3 D + sgFin K).card := by obtain ⟨q, hq⟩ := hdB; omega
      omega
    · have hd := sgFin_card_dvd_card_of_le_finStab (S := sig 2 D + Tset 3 D) (H := K) le_rfl
      have hpos : 0 < (sig 2 D + Tset 3 D).card :=
        card_pos.mpr ((card_pos.mp (by omega)).add (card_pos.mp (by omega)))
      have := Nat.le_of_dvd hpos hd
      omega

end Helpers

/-! ### Section 5: Main assembly for H2 -/

section Main

/-- Pure arithmetic helpers to avoid large-context nlinarith overhead. -/
lemma arith_dh_even {d h : ℕ} (hd : 3 ≤ d) (hh : 2 ≤ h) :
    3 * d * h < (d + h) * (d + h - 1) := by
  zify [show 1 ≤ d + h by omega]
  nlinarith [sq_nonneg ((d : ℤ) - h)]

lemma arith_dh_odd {d h : ℕ} (hd : 16 ≤ d) (hh : 3 ≤ h) :
    3 * d * (h + 1) < (d + h) * (d + h - 1) := by
  zify [show 1 ≤ d + h by omega]
  nlinarith [sq_nonneg (2 * (h : ℤ) - d - 1)]

lemma arith_m23_even {m : ℕ} (hm : 23 ≤ m) :
    3 * (m * (m - 1)) < (2 * m - 1) * (2 * m - 12) := by
  zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 12 ≤ 2 * m by omega]
  nlinarith

lemma arith_m23_odd {m : ℕ} (hm : 23 ≤ m) :
    3 * ((m + 1) * m) < (2 * m - 1) * (2 * m - 6) := by
  zify [show 1 ≤ 2 * m by omega, show 6 ≤ 2 * m by omega]
  nlinarith

lemma arith_hDm2_m9 {m : ℕ} (hm : 9 ≤ m) :
    2 * m * (m + 9) < 3 * ((m + 2) * (m + 1)) := by
  nlinarith

/-- Method A (Freiman 3/2) for odd h >= 3, |D| <= m+1, D not in even coset. -/
lemma solve_freiman_odd {m d : ℕ} [NeZero (2 * m)] (hm : 7 ≤ m) (hd : 3 ≤ d) (h3d : 2 * m ≤ 3 * d)
    {D H : Finset (ZMod (2 * m))} (hDH : Disjoint D H) (hD : D.card = d + H.card)
    (hHodd : H.card % 2 = 1) (hH3 : 3 ≤ H.card)
    (hnot_even : ∀ a : ZMod (2 * m), ¬ (D ⊆ a +ᵥ sgFin (evenSubgroup m)))
    (hmaxp : 2 * ((H.card + 1) / 2) * (2 * m) < D.card * (D.card - 1))
    (hc1 : 2 * (d + 2 * H.card) + 4 < 3 * D.card)
    (hc2 : D.card * (D.card - 1) < (2 * m - 1) * (2 * D.card - 2 - (d + 2 * H.card))) :
    ∃ (R : Finset (ZMod (2 * m))) (r : ZMod (2 * m)), R.card = d ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ r → t ∈ D) ∧
      (∑ t ∈ R, t) + (∑ t ∈ H, t) = (m : ZMod (2 * m)) + ∑ t ∈ D, t := by
  let k := (H.card + 1) / 2
  have hk2 : 2 ≤ k := by omega
  have h2k : 2 * k = H.card + 1 := by omega
  obtain ⟨s₁, hs₁⟩ := exists_pairCount_ge D univ k (subset_univ _) (by simpa [ZMod.card] using hmaxp)
  have hsub := shift_sig_two_subset_sig_even (D := D) (s₁ := s₁) (k := k) (by omega) hs₁
  rw [h2k] at hsub
  have hcard_ge : (sig 2 D).card ≤ (sig (H.card + 1) D).card := by
    have := card_le_card hsub; rwa [card_vadd_finset] at this
  by_cases hwin : d + 2 * H.card < (sig 2 D).card
  · exact win_opt2_card (by omega) hDH hD (by omega)
  · exfalso
    have hle : (sig 2 D).card ≤ d + 2 * H.card := by omega
    obtain ⟨K, ⟨e₀, _, hDK⟩, hKineq⟩ := freiman_sig_two D (card_pos.mp (by omega)) (by omega)
    have hKge : D.card ≤ (sgFin K).card := by
      have := card_le_card hDK; rwa [card_vadd_finset] at this
    have hKlt : (sgFin K).card < 2 * m := by
      by_contra! hge
      have h1 : 2 * D.card - 2 - (d + 2 * H.card) ≤ 2 * D.card - 2 - (sig 2 D).card := by omega
      have h2 : (2 * m - 1) * (2 * D.card - 2 - (d + 2 * H.card)) ≤
          ((sgFin K).card - 1) * (2 * D.card - 2 - (sig 2 D).card) :=
        Nat.mul_le_mul (by omega) h1
      omega
    have hKeq := proper_subgroup_eq_even (by omega) K hKlt (by omega)
    exact hnot_even e₀ (hKeq ▸ hDK)

/-- Method A (Freiman 3/2) for even h >= 2, |D| <= m+1, D not in even coset. -/
lemma solve_freiman_even {m d : ℕ} [NeZero (2 * m)] (hm : 7 ≤ m) (hd : 3 ≤ d) (h3d : 2 * m ≤ 3 * d)
    {D H : Finset (ZMod (2 * m))} (hDH : Disjoint D H) (hD : D.card = d + H.card)
    (hDle : D.card ≤ m + 1) (hHeven : H.card % 2 = 0) (hH2 : 2 ≤ H.card)
    (hc1 : 2 * (d + 2 * H.card) + 4 < 3 * (D.card - 1))
    (hc2 : (D.card - 1) * (D.card - 2) < (2 * m - 1) * (2 * (D.card - 1) - 2 - (d + 2 * H.card))) :
    ∃ (R : Finset (ZMod (2 * m))) (r : ZMod (2 * m)), R.card = d ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ r → t ∈ D) ∧
      (∑ t ∈ R, t) + (∑ t ∈ H, t) = (m : ZMod (2 * m)) + ∑ t ∈ D, t := by
  let k := H.card / 2
  have hk1 : 1 ≤ k := by omega
  have h2k : 2 * k = H.card := by omega
  have h2k1 : 2 * k + 1 = H.card + 1 := by omega
  have hex_w : ∃ w ∈ D, (sig 2 (D.erase w)).card ≤ (sig (H.card + 1) D).card := by
    by_cases hk_eq1 : k = 1
    · obtain ⟨w, hwD⟩ := card_pos.mp (by omega : 0 < D.card)
      refine ⟨w, hwD, ?_⟩
      have hsub := vadd_sig_erase_subset_sig_succ (k := 2) hwD
      have h3 : H.card + 1 = 3 := by omega
      rw [h3]
      have := card_le_card hsub; rwa [card_vadd_finset] at this
    · have hmaxp : 2 * k * (2 * m) < D.card * (D.card - 1) := by
        have h1 := arith_dh_even hd hH2
        have h2 : 2 * k * (2 * m) ≤ 3 * d * H.card := by
          rw [h2k, mul_comm (3 * d) H.card]
          exact Nat.mul_le_mul_left H.card h3d
        rw [hD]; omega
      obtain ⟨s₁, hs₁⟩ := exists_pairCount_ge D univ k (subset_univ _) (by simpa [ZMod.card] using hmaxp)
      obtain ⟨w, hwD, hsub⟩ := shift_sig_two_erase_subset_sig_odd hk1 hs₁ (by omega)
      rw [h2k1] at hsub
      refine ⟨w, hwD, ?_⟩
      have := card_le_card hsub; rwa [card_vadd_finset] at this
  obtain ⟨w, hwD, hcard_ge⟩ := hex_w
  let E := D.erase w
  have hEc : E.card = D.card - 1 := card_erase_of_mem hwD
  change (sig 2 E).card ≤ (sig (H.card + 1) D).card at hcard_ge
  by_cases hwin : d + 2 * H.card < (sig 2 E).card
  · exact win_opt2_card (by omega) hDH hD (by omega)
  · have hle : (sig 2 E).card ≤ d + 2 * H.card := by omega
    obtain ⟨K, ⟨e₀, _, hEK⟩, hKineq⟩ := freiman_sig_two E (card_pos.mp (by omega)) (by omega)
    rw [hEc] at hKineq
    have hKge : D.card - 1 ≤ (sgFin K).card := by
      have := card_le_card hEK; rwa [card_vadd_finset, hEc] at this
    have hKlt : (sgFin K).card < 2 * m := by
      by_contra! hge
      have h1 : 2 * (D.card - 1) - 2 - (d + 2 * H.card) ≤ 2 * (D.card - 1) - 2 - (sig 2 E).card := by omega
      have h2 : (2 * m - 1) * (2 * (D.card - 1) - 2 - (d + 2 * H.card)) ≤
          ((sgFin K).card - 1) * (2 * (D.card - 1) - 2 - (sig 2 E).card) :=
        Nat.mul_le_mul (by omega) h1
      have hsub2 : D.card - 1 - 1 = D.card - 2 := by omega
      rw [hsub2] at hKineq
      omega
    have hKeq := proper_subgroup_eq_even (by omega) K hKlt (by omega)
    rw [hKeq] at hEK
    by_cases hw_in : w ∈ e₀ +ᵥ sgFin (evenSubgroup m)
    · have hDsub : D ⊆ e₀ +ᵥ sgFin (evenSubgroup m) := by
        intro x hx
        by_cases hxw : x = w
        · rwa [hxw]
        · exact hEK (mem_erase.mpr ⟨hxw, hx⟩)
      exact case_even_coset (by omega) hd h3d hH2 hDH hD hDsub
    · exact case_erase_even_coset hm hd h3d hH2 hDH hD hDle hwD hEK hw_in

/-- Method C: for even h = 2*k, either sig 2 D = univ (Option 1 wins!) or
|sig 2 D| <= 2*m - 1; if k = 1 or max_p_strict >= k + 2 and Kneser on D + Tset 2 D beats d + 2*h,
Option 2 wins! -/
lemma solve_D_add_Tset2_even {m d : ℕ} [NeZero (2 * m)] (hm : 7 ≤ m) (hd : 3 ≤ d) (h3d : 2 * m ≤ 3 * d)
    {D H : Finset (ZMod (2 * m))} (hDH : Disjoint D H) (hD : D.card = d + H.card)
    (hHeven : H.card % 2 = 0) (hH2 : 2 ≤ H.card) (hlt2m : d + 2 * H.card < 2 * m)
    (hnot_even : ∀ a : ZMod (2 * m), ¬ (D ⊆ a +ᵥ sgFin (evenSubgroup m)))
    (hs1 : H.card = 2 ∨ 2 * (H.card / 2 + 1) * (2 * m - 1) < D.card * (D.card - 1))
    (hkneser_win : ∀ t2 : ℕ,
      D.card * (D.card - 1) ≤ 2 * (D.card / 2) * t2 + 2 * (2 * m - 1 - t2) →
      1 ≤ t2 ∧ ∀ g : ℕ, 1 ≤ g → g ∣ 2 * m → 2 * g < 2 * m →
        d + 2 * H.card + g < ((D.card + g - 1) / g) * g + ((t2 + g - 1) / g) * g) :
    ∃ (R : Finset (ZMod (2 * m))) (r : ZMod (2 * m)), R.card = d ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ r → t ∈ D) ∧
      (∑ t ∈ R, t) + (∑ t ∈ H, t) = (m : ZMod (2 * m)) + ∑ t ∈ D, t := by
  let k := H.card / 2
  have hk1 : 1 ≤ k := by omega
  have h2k : 2 * k = H.card := by omega
  have h2k1 : 2 * k + 1 = H.card + 1 := by omega
  by_cases hfull2 : sig 2 D = univ
  · have hmaxp : 2 * k * (2 * m) < D.card * (D.card - 1) := by
      have h1 := arith_dh_even hd hH2
      have h2 : 2 * k * (2 * m) ≤ 3 * d * H.card := by
        rw [h2k, mul_comm (3 * d) H.card]
        exact Nat.mul_le_mul_left H.card h3d
      rw [hD]; omega
    obtain ⟨s₁, hs₁'⟩ := exists_pairCount_ge D univ k (subset_univ _) (by simpa [ZMod.card] using hmaxp)
    have hsub := shift_sig_two_subset_sig_even hk1 hs₁'
    rw [h2k, hfull2] at hsub
    have huniv : sig H.card D = univ := eq_univ_iff_forall.mpr fun x =>
      hsub (mem_vadd_finset.mpr ⟨x - (k - 1) • s₁, mem_univ _, by simp [vadd_eq_add]⟩)
    exact win_opt1 hDH hD (huniv ▸ mem_univ _)
  · have hsig_le : (sig 2 D).card ≤ 2 * m - 1 := by
      have hlt : (sig 2 D).card < (univ : Finset (ZMod (2 * m))).card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hfull2⟩)
      rw [card_univ, ZMod.card] at hlt; omega
    have hT2_ineq := card_Tset_lower D (sig 2 D) 2 (2 * m - 1) Subset.rfl hsig_le (by omega)
    have hT2_ineq' : D.card * (D.card - 1) ≤
        2 * (D.card / 2) * (Tset 2 D).card + 2 * (2 * m - 1 - (Tset 2 D).card) := by
      simpa using hT2_ineq
    obtain ⟨hT2_pos, hkn_all⟩ := hkneser_win (Tset 2 D).card hT2_ineq'
    have hex_sub : ∃ s₁ : ZMod (2 * m), ((k - 1) • s₁) +ᵥ (D + Tset 2 D) ⊆ sig (H.card + 1) D := by
      rcases hs1 with h2 | hgt
      · refine ⟨0, ?_⟩
        have hk1' : k = 1 := by omega
        rw [← h2k1]
        exact shift_D_add_Tset2_subset_sig_odd hk1 (Or.inl hk1')
      · change 2 * (k + 1) * (2 * m - 1) < D.card * (D.card - 1) at hgt
        obtain ⟨s₁, hs₁'⟩ := exists_pairCount_ge D (sig 2 D) (k + 1) Subset.rfl (by
          have : 2 * (k + 1) * (sig 2 D).card ≤ 2 * (k + 1) * (2 * m - 1) :=
            Nat.mul_le_mul_left _ hsig_le
          omega)
        refine ⟨s₁, ?_⟩
        rw [← h2k1]
        exact shift_D_add_Tset2_subset_sig_odd hk1 (Or.inr hs₁')
    obtain ⟨s₁, hsub⟩ := hex_sub
    apply win_opt2_card (by omega) hDH hD
    have hcard_ge : (D + Tset 2 D).card ≤ (sig (H.card + 1) D).card := by
      have := card_le_card hsub; rwa [card_vadd_finset] at this
    have hk_res := kneser_zmod_not_even_coset (by omega) D (Tset 2 D)
      (card_pos.mp (by omega)) (card_pos.mp hT2_pos) hnot_even
    rcases hk_res with hfull | ⟨g, hg1, hgdvd, hg2, _, hkineq⟩
    · omega
    · have := hkn_all g hg1 hgdvd hg2
      omega

/-- Method B4: for h = 4, |D| = m + 1, if Tset 4 D = ∅ then |sig 2 D| + |Tset 3 D| > 2*m
so sig 4 D = univ (Option 1 wins!); otherwise s₁ ∈ Tset 4 D gives s₁ +ᵥ (D + Tset 2 D) ⊆ sig 5 D. -/
lemma solve_h4_m_add_one {m d : ℕ} [NeZero (2 * m)] (hm : 7 ≤ m) (_hd : 3 ≤ d) (_h3d : 2 * m ≤ 3 * d)
    {D H : Finset (ZMod (2 * m))} (hDH : Disjoint D H) (hD : D.card = d + H.card)
    (hH4 : H.card = 4) (hDm1 : D.card = m + 1)
    (hnot_even : ∀ a : ZMod (2 * m), ¬ (D ⊆ a +ᵥ sgFin (evenSubgroup m)))
    (hnoT4 : 2 * m < (2 * m - 3) + (D.card * (D.card - 1) / 2 - 2 * (2 * m - 1)))
    (hkneser_win : ∀ t2 : ℕ,
      D.card * (D.card - 1) ≤ 2 * (D.card / 2) * t2 + 2 * (2 * m - 1 - t2) →
      1 ≤ t2 ∧ ∀ g : ℕ, 1 ≤ g → g ∣ 2 * m → 2 * g < 2 * m →
        d + 8 + g < ((D.card + g - 1) / g) * g + ((t2 + g - 1) / g) * g) :
    ∃ (R : Finset (ZMod (2 * m))) (r : ZMod (2 * m)), R.card = d ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ r → t ∈ D) ∧
      (∑ t ∈ R, t) + (∑ t ∈ H, t) = (m : ZMod (2 * m)) + ∑ t ∈ D, t := by
  by_cases hfull2 : sig 2 D = univ
  · have hmaxp : 2 * 2 * (2 * m) < D.card * (D.card - 1) := by
      rw [hDm1]; simp only [add_tsub_cancel_right]; nlinarith
    obtain ⟨s₁, hs₁⟩ := exists_pairCount_ge D univ 2 (subset_univ _) (by simpa [ZMod.card] using hmaxp)
    have hsub := shift_sig_two_subset_sig_even (k := 2) (by omega) hs₁
    rw [hfull2] at hsub
    have huniv : sig 4 D = univ := eq_univ_iff_forall.mpr fun x =>
      hsub (mem_vadd_finset.mpr ⟨x - (2 - 1) • s₁, mem_univ _, by simp [vadd_eq_add]⟩)
    exact win_opt1 hDH hD (by rw [hH4, huniv]; exact mem_univ _)
  · have hsig_le : (sig 2 D).card ≤ 2 * m - 1 := by
      have hlt : (sig 2 D).card < (univ : Finset (ZMod (2 * m))).card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hfull2⟩)
      rw [card_univ, ZMod.card] at hlt; omega
    have hsig_ge : 2 * m - 3 ≤ (sig 2 D).card := sig_two_card_of_card_eq_m_add_one (by omega) hDm1
    by_cases hT4 : (Tset 4 D).Nonempty
    · obtain ⟨s₁, hs₁⟩ := hT4
      have hsub := shift_D_add_Tset2_subset_sig_odd (k := 2) (s₁ := s₁) (by omega) (Or.inr (mem_Tset.mp hs₁))
      have hT2_ineq := card_Tset_lower D (sig 2 D) 2 (2 * m - 1) Subset.rfl hsig_le (by omega)
      have hT2_ineq' : D.card * (D.card - 1) ≤
          2 * (D.card / 2) * (Tset 2 D).card + 2 * (2 * m - 1 - (Tset 2 D).card) := by
        simpa using hT2_ineq
      obtain ⟨hT2_pos, hkn_all⟩ := hkneser_win (Tset 2 D).card hT2_ineq'
      apply win_opt2_card (by omega) hDH hD
      rw [hH4]
      change d + 2 * 4 < (sig 5 D).card
      have hcard_ge : (D + Tset 2 D).card ≤ (sig 5 D).card := by
        have := card_le_card hsub; rwa [card_vadd_finset] at this
      have hk_res := kneser_zmod_not_even_coset (by omega) D (Tset 2 D)
        (card_pos.mp (by omega)) (card_pos.mp hT2_pos) hnot_even
      rcases hk_res with hfull | ⟨g, hg1, hgdvd, hg2, _, hkineq⟩
      · omega
      · have := hkn_all g hg1 hgdvd hg2; omega
    · rw [not_nonempty_iff_eq_empty] at hT4
      have hle3 : ∀ s : ZMod (2 * m), pairCount D s ≤ 3 := by
        intro s; by_contra! h4
        have : s ∈ Tset 4 D := mem_Tset.mpr h4
        rw [hT4] at this; exact notMem_empty s this
      have hT3sub : Tset 3 D ⊆ sig 2 D := fun s hs =>
        (mem_sig_two_iff_pairCount_pos D s).mpr (by have := mem_Tset.mp hs; omega)
      have hsplit : ∑ s ∈ sig 2 D, pairCount D s =
          (∑ s ∈ Tset 3 D, pairCount D s) + (∑ s ∈ sig 2 D \ Tset 3 D, pairCount D s) := by
        rw [add_comm, sum_sdiff hT3sub]
      have h1 : ∑ s ∈ Tset 3 D, pairCount D s ≤ (Tset 3 D).card * 3 := by
        calc ∑ s ∈ Tset 3 D, pairCount D s ≤ ∑ _s ∈ Tset 3 D, 3 := sum_le_sum (fun s _ => hle3 s)
          _ = (Tset 3 D).card * 3 := by simp
      have h2 : ∑ s ∈ sig 2 D \ Tset 3 D, pairCount D s ≤ (sig 2 D \ Tset 3 D).card * 2 := by
        calc ∑ s ∈ sig 2 D \ Tset 3 D, pairCount D s
            ≤ ∑ _s ∈ sig 2 D \ Tset 3 D, 2 := by
              refine sum_le_sum fun s hs => ?_
              have hnot : ¬ (3 ≤ pairCount D s) := fun h => (mem_sdiff.mp hs).2 (mem_Tset.mpr h)
              omega
          _ = (sig 2 D \ Tset 3 D).card * 2 := by simp
      have htot := sum_pairCount_sig_two D
      have hsd : (sig 2 D \ Tset 3 D).card + (Tset 3 D).card = (sig 2 D).card :=
        card_sdiff_add_card_eq_card hT3sub
      have hT3_ge : D.card * (D.card - 1) / 2 - 2 * (2 * m - 1) ≤ (Tset 3 D).card := by omega
      have hsig4_univ : sig 4 D = univ := by
        refine eq_univ_iff_forall.mpr fun s => ?_
        apply sig_two_add_Tset3_subset_sig_four D
        let F := (Tset 3 D).image (fun y => s - y)
        have hFc : F.card = (Tset 3 D).card := card_image_of_injective _ (fun a b h => sub_right_inj.mp h)
        have hinter : (sig 2 D ∩ F).Nonempty := by
          rw [← card_pos]
          have hu : (sig 2 D ∪ F).card ≤ 2 * m := by simpa [ZMod.card] using card_le_univ (sig 2 D ∪ F)
          have := card_union_add_card_inter (sig 2 D) F
          omega
        obtain ⟨u, hu⟩ := hinter
        obtain ⟨hu1, hu2⟩ := mem_inter.mp hu
        obtain ⟨y, hy, hys⟩ := mem_image.mp hu2
        exact mem_add.mpr ⟨u, hu1, y, hy, by rw [← hys]; abel⟩
      exact win_opt1 hDH hD (by rw [hH4, hsig4_univ]; exact mem_univ _)

/-- Modular handlers for the 7 small prime values m ∈ {7, 9, 10, 13, 15, 18, 22}. -/
lemma case_m7 {d : ℕ} (hd : 3 ≤ d) (h3d : 2 * 7 ≤ 3 * d)
    {D H : Finset (ZMod (2 * 7))} (hDH : Disjoint D H) (hD : D.card = d + H.card)
    (hDle : D.card ≤ 7 + 1) (hH2 : 2 ≤ H.card) (hlt2m : d + 2 * H.card < 2 * 7)
    (hnot_even : ∀ a : ZMod (2 * 7), ¬ (D ⊆ a +ᵥ sgFin (evenSubgroup 7))) :
    ∃ (R : Finset (ZMod (2 * 7))) (r : ZMod (2 * 7)), R.card = d ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ r → t ∈ D) ∧
      (∑ t ∈ R, t) + (∑ t ∈ H, t) = (7 : ZMod (2 * 7)) + ∑ t ∈ D, t := by
  have hdh : (d = 5 ∧ H.card = 2) ∨ (d = 5 ∧ H.card = 3) ∨ (d = 6 ∧ H.card = 2) := by omega
  have hdiv : ∀ g < 7, 1 ≤ g → g ∣ 14 → g = 1 ∨ g = 2 := by decide
  rcases hdh with ⟨rfl, hH⟩ | ⟨rfl, hH⟩ | ⟨rfl, hH⟩
  · exact solve_D_add_Tset2_even (by omega) hd h3d hDH hD (by omega) hH2 hlt2m hnot_even (Or.inl hH)
      (fun t2 ht2 => by
        rw [hD, hH] at ht2 ⊢
        refine ⟨by omega, fun g hg1 hgdvd hg2 => ?_⟩
        rcases hdiv g (by omega) hg1 hgdvd with rfl | rfl <;> omega)
  · exact case_7_5_3 hDH hD hH hnot_even
  · exact solve_D_add_Tset2_even (by omega) hd h3d hDH hD (by omega) hH2 hlt2m hnot_even (Or.inl hH)
      (fun t2 ht2 => by
        rw [hD, hH] at ht2 ⊢
        refine ⟨by omega, fun g hg1 hgdvd hg2 => ?_⟩
        rcases hdiv g (by omega) hg1 hgdvd with rfl | rfl <;> omega)

lemma case_m9 {d : ℕ} (hd : 3 ≤ d) (h3d : 2 * 9 ≤ 3 * d)
    {D H : Finset (ZMod (2 * 9))} (hDH : Disjoint D H) (hD : D.card = d + H.card)
    (hDle : D.card ≤ 9 + 1) (hH2 : 2 ≤ H.card) (hlt2m : d + 2 * H.card < 2 * 9)
    (hnot_even : ∀ a : ZMod (2 * 9), ¬ (D ⊆ a +ᵥ sgFin (evenSubgroup 9))) :
    ∃ (R : Finset (ZMod (2 * 9))) (r : ZMod (2 * 9)), R.card = d ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ r → t ∈ D) ∧
      (∑ t ∈ R, t) + (∑ t ∈ H, t) = (9 : ZMod (2 * 9)) + ∑ t ∈ D, t := by
  have hdh : (d = 6 ∧ H.card = 2) ∨ (d = 6 ∧ H.card = 3) ∨ (d = 6 ∧ H.card = 4) ∨
             (d = 7 ∧ H.card = 2) ∨ (d = 7 ∧ H.card = 3) ∨ (d = 8 ∧ H.card = 2) := by omega
  have hdiv : ∀ g < 9, 1 ≤ g → g ∣ 18 → g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 6 := by decide
  rcases hdh with ⟨rfl, hH⟩ | ⟨rfl, hH⟩ | ⟨rfl, hH⟩ | ⟨rfl, hH⟩ | ⟨rfl, hH⟩ | ⟨rfl, hH⟩
  · exact case_9_6_2 hDH hD hH hnot_even
  · exact case_9_6_3 hDH hD hH hnot_even
  · exact solve_h4_m_add_one (by omega) hd h3d hDH hD hH (by omega) hnot_even (by rw [hD, hH]; omega)
      (fun t2 ht2 => by
        rw [hD, hH] at ht2 ⊢
        refine ⟨by omega, fun g hg1 hgdvd hg2 => ?_⟩
        rcases hdiv g (by omega) hg1 hgdvd with rfl | rfl | rfl | rfl <;> omega)
  · exact solve_D_add_Tset2_even (by omega) hd h3d hDH hD (by omega) hH2 hlt2m hnot_even (Or.inl hH)
      (fun t2 ht2 => by
        rw [hD, hH] at ht2 ⊢
        refine ⟨by omega, fun g hg1 hgdvd hg2 => ?_⟩
        rcases hdiv g (by omega) hg1 hgdvd with rfl | rfl | rfl | rfl <;> omega)
  · have hsig15 : 15 ≤ (sig 2 D).card := sig_two_card_of_card_eq_m_add_one (E := D) (by omega) (by omega)
    obtain ⟨s₁, hs₁⟩ := exists_pairCount_ge D univ 2 (subset_univ _) (by rw [hD, hH, card_univ, ZMod.card]; omega)
    have hsub := shift_sig_two_subset_sig_even (k := 2) (by omega) hs₁
    apply win_opt2_card (by omega) hDH hD
    rw [hH]; change 7 + 2 * 3 < (sig (2 * 2) D).card
    have := card_le_card hsub; rw [card_vadd_finset] at this; omega
  · exact solve_D_add_Tset2_even (by omega) hd h3d hDH hD (by omega) hH2 hlt2m hnot_even (Or.inl hH)
      (fun t2 ht2 => by
        rw [hD, hH] at ht2 ⊢
        refine ⟨by omega, fun g hg1 hgdvd hg2 => ?_⟩
        rcases hdiv g (by omega) hg1 hgdvd with rfl | rfl | rfl | rfl <;> omega)

lemma case_m10 {d : ℕ} (hd : 3 ≤ d) (h3d : 2 * 10 ≤ 3 * d)
    {D H : Finset (ZMod (2 * 10))} (hDH : Disjoint D H) (hD : D.card = d + H.card)
    (hDle : D.card ≤ 10 + 1) (hH2 : 2 ≤ H.card) (hlt2m : d + 2 * H.card < 2 * 10)
    (hnot_even : ∀ a : ZMod (2 * 10), ¬ (D ⊆ a +ᵥ sgFin (evenSubgroup 10))) :
    ∃ (R : Finset (ZMod (2 * 10))) (r : ZMod (2 * 10)), R.card = d ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ r → t ∈ D) ∧
      (∑ t ∈ R, t) + (∑ t ∈ H, t) = (10 : ZMod (2 * 10)) + ∑ t ∈ D, t := by
  have hdh : (d = 7 ∧ H.card = 2) ∨ (d = 7 ∧ H.card = 3) ∨ (d = 7 ∧ H.card = 4) ∨
             (d = 8 ∧ H.card = 2) ∨ (d = 8 ∧ H.card = 3) ∨ (d = 9 ∧ H.card = 2) := by omega
  have hdiv : ∀ g < 10, 1 ≤ g → g ∣ 20 → g = 1 ∨ g = 2 ∨ g = 4 ∨ g = 5 := by decide
  rcases hdh with ⟨rfl, hH⟩ | ⟨rfl, hH⟩ | ⟨rfl, hH⟩ | ⟨rfl, hH⟩ | ⟨rfl, hH⟩ | ⟨rfl, hH⟩
  · exact solve_D_add_Tset2_even (by omega) hd h3d hDH hD (by omega) hH2 hlt2m hnot_even (Or.inl hH)
      (fun t2 ht2 => by
        rw [hD, hH] at ht2 ⊢
        refine ⟨by omega, fun g hg1 hgdvd hg2 => ?_⟩
        rcases hdiv g (by omega) hg1 hgdvd with rfl | rfl | rfl | rfl <;> omega)
  · by_cases hsig14 : 14 ≤ (sig 2 D).card
    · obtain ⟨s₁, hs₁⟩ := exists_pairCount_ge D univ 2 (subset_univ _) (by rw [hD, hH, card_univ, ZMod.card]; omega)
      have hsub := shift_sig_two_subset_sig_even (k := 2) (by omega) hs₁
      apply win_opt2_card (by omega) hDH hD
      rw [hH]; change 7 + 2 * 3 < (sig (2 * 2) D).card
      have := card_le_card hsub; rw [card_vadd_finset] at this; omega
    · have hsig13 : (sig 2 D).card = 13 := by
        by_contra hne
        have hle12 : (sig 2 D).card ≤ 12 := by omega
        obtain ⟨K, ⟨e₀, _, hDK⟩, hKineq⟩ := freiman_sig_two D (card_pos.mp (by omega)) (by omega)
        rw [hD, hH] at hKineq
        have hKge : 10 ≤ (sgFin K).card := by have := card_le_card hDK; rwa [card_vadd_finset, hD, hH] at this
        have hKlt : (sgFin K).card < 20 := by
          by_contra! h20
          have := Nat.mul_le_mul (show 19 ≤ (sgFin K).card - 1 by omega)
            (show 6 ≤ 2 * (7 + 3) - 2 - (sig 2 D).card by omega)
          omega
        have hKeq := proper_subgroup_eq_even (by omega) K hKlt (by omega)
        exact hnot_even e₀ (hKeq ▸ hDK)
      have hT3_7 : 7 ≤ (Tset 3 D).card := by
        have h := card_Tset_lower D (sig 2 D) 3 13 Subset.rfl (by omega) (by omega)
        rw [hD, hH] at h; omega
      apply win_opt2_card (by omega) hDH hD; rw [hH]
      have hsub4 : sig 2 D + Tset 3 D ⊆ sig 4 D := sig_two_add_Tset3_subset_sig_four D
      suffices h14 : 13 < (sig 2 D + Tset 3 D).card by exact lt_of_lt_of_le h14 (card_le_card hsub4)
      let K := finStab (sig 2 D + Tset 3 D)
      have hk := kneser (sig 2 D) (Tset 3 D) (card_pos.mp (by omega)) (card_pos.mp (by omega))
      change (sig 2 D + sgFin K).card + (Tset 3 D + sgFin K).card ≤
        (sig 2 D + Tset 3 D).card + (sgFin K).card at hk
      have hdvd : (sgFin K).card ∣ 20 := by simpa [ZMod.card] using sgFin_card_dvd_card_group K
      have hle20 : (sgFin K).card ≤ 20 := Nat.le_of_dvd (by omega) hdvd
      have hKcases : (sgFin K).card ∈ ({1, 2, 4, 5, 10, 20} : Finset ℕ) := by
        have hdiv' : ∀ x ≤ 20, x ∣ 20 → x ∈ ({1, 2, 4, 5, 10, 20} : Finset ℕ) := by decide
        exact hdiv' _ hle20 hdvd
      have hdA := sgFin_card_dvd_add_sgFin (sig 2 D) K
      have hdB := sgFin_card_dvd_add_sgFin (Tset 3 D) K
      have hleA := card_le_card_add_sgFin (sig 2 D) K
      have hleB := card_le_card_add_sgFin (Tset 3 D) K
      simp only [mem_insert, mem_singleton] at hKcases
      rcases hKcases with h1 | h2 | h4 | h5 | h10 | h20
      · omega
      · rw [h2] at hdA hdB; obtain ⟨qA, hqA⟩ := hdA; obtain ⟨qB, hqB⟩ := hdB; omega
      · rw [h4] at hdA hdB; obtain ⟨qA, hqA⟩ := hdA; obtain ⟨qB, hqB⟩ := hdB; omega
      · rw [h5] at hdA hdB; obtain ⟨qA, hqA⟩ := hdA; obtain ⟨qB, hqB⟩ := hdB; omega
      · rw [h10] at hdA hdB; obtain ⟨qA, hqA⟩ := hdA; obtain ⟨qB, hqB⟩ := hdB; omega
      · have hd' := sgFin_card_dvd_card_of_le_finStab (S := sig 2 D + Tset 3 D) (H := K) le_rfl
        have hpos : 0 < (sig 2 D + Tset 3 D).card :=
          card_pos.mpr ((card_pos.mp (by omega)).add (card_pos.mp (by omega)))
        have := Nat.le_of_dvd hpos hd'; omega
  · exact solve_h4_m_add_one (by omega) hd h3d hDH hD hH (by omega) hnot_even (by rw [hD, hH]; omega)
      (fun t2 ht2 => by
        rw [hD, hH] at ht2 ⊢
        refine ⟨by omega, fun g hg1 hgdvd hg2 => ?_⟩
        rcases hdiv g (by omega) hg1 hgdvd with rfl | rfl | rfl | rfl <;> omega)
  · exact solve_D_add_Tset2_even (by omega) hd h3d hDH hD (by omega) hH2 hlt2m hnot_even (Or.inl hH)
      (fun t2 ht2 => by
        rw [hD, hH] at ht2 ⊢
        refine ⟨by omega, fun g hg1 hgdvd hg2 => ?_⟩
        rcases hdiv g (by omega) hg1 hgdvd with rfl | rfl | rfl | rfl <;> omega)
  · exact solve_freiman_odd (by omega) hd h3d hDH hD (by omega) (by omega) hnot_even
      (by rw [hD, hH]; omega) (by rw [hD, hH]; omega) (by rw [hD, hH]; omega)
  · exact solve_D_add_Tset2_even (by omega) hd h3d hDH hD (by omega) hH2 hlt2m hnot_even (Or.inl hH)
      (fun t2 ht2 => by
        rw [hD, hH] at ht2 ⊢
        refine ⟨by omega, fun g hg1 hgdvd hg2 => ?_⟩
        rcases hdiv g (by omega) hg1 hgdvd with rfl | rfl | rfl | rfl <;> omega)

lemma case_m13 {d : ℕ} (hd : 3 ≤ d) (h3d : 2 * 13 ≤ 3 * d)
    {D H : Finset (ZMod (2 * 13))} (hDH : Disjoint D H) (hD : D.card = d + H.card)
    (hDle : D.card ≤ 13 + 1) (hH2 : 2 ≤ H.card) (hlt2m : d + 2 * H.card < 2 * 13)
    (hnot_even : ∀ a : ZMod (2 * 13), ¬ (D ⊆ a +ᵥ sgFin (evenSubgroup 13))) :
    ∃ (R : Finset (ZMod (2 * 13))) (r : ZMod (2 * 13)), R.card = d ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ r → t ∈ D) ∧
      (∑ t ∈ R, t) + (∑ t ∈ H, t) = (13 : ZMod (2 * 13)) + ∑ t ∈ D, t := by
  have hdiv : ∀ g < 13, 1 ≤ g → g ∣ 26 → g = 1 ∨ g = 2 := by decide
  by_cases hHeven : H.card % 2 = 0
  · have hcheck : ∀ d' h' : ℕ, 9 ≤ d' → d' < 13 → 2 ≤ h' → d' + h' ≤ 14 → h' % 2 = 0 →
        (d' = 9 ∧ h' = 2) ∨ (d' = 9 ∧ h' = 4) ∨ (d' = 10 ∧ h' = 4) ∨
        (2 * (d' + 2 * h') + 4 < 3 * (d' + h' - 1) ∧
          (d' + h' - 1) * (d' + h' - 2) < 25 * (2 * (d' + h' - 1) - 2 - (d' + 2 * h'))) := by
      intro d' h' h1 h2 h3 h4 h5; have hh : h' ≤ 5 := by omega
      interval_cases d' <;> interval_cases h' <;> norm_num at *
    rcases hcheck d H.card (by omega) (by omega) hH2 (by omega) hHeven with
      ⟨rfl, hH⟩ | ⟨rfl, hH⟩ | ⟨rfl, hH⟩ | ⟨hc1, hc2⟩
    · exact solve_D_add_Tset2_even (by omega) hd h3d hDH hD (by omega) hH2 hlt2m hnot_even (Or.inl hH)
        (fun t2 ht2 => by
          rw [hD, hH] at ht2 ⊢
          refine ⟨by omega, fun g hg1 hgdvd hg2 => ?_⟩
          rcases hdiv g (by omega) hg1 hgdvd with rfl | rfl <;> omega)
    · exact solve_D_add_Tset2_even (by omega) hd h3d hDH hD (by omega) hH2 hlt2m hnot_even
        (Or.inr (by rw [hD, hH]; omega))
        (fun t2 ht2 => by
          rw [hD, hH] at ht2 ⊢
          refine ⟨by omega, fun g hg1 hgdvd hg2 => ?_⟩
          rcases hdiv g (by omega) hg1 hgdvd with rfl | rfl <;> omega)
    · exact solve_D_add_Tset2_even (by omega) hd h3d hDH hD (by omega) hH2 hlt2m hnot_even
        (Or.inr (by rw [hD, hH]; omega))
        (fun t2 ht2 => by
          rw [hD, hH] at ht2 ⊢
          refine ⟨by omega, fun g hg1 hgdvd hg2 => ?_⟩
          rcases hdiv g (by omega) hg1 hgdvd with rfl | rfl <;> omega)
    · exact solve_freiman_even (by omega) hd h3d hDH hD hDle hHeven hH2
        (by rw [hD]; exact hc1) (by rw [hD]; exact hc2)
  · by_cases h95 : d = 9 ∧ H.card = 5
    · obtain ⟨rfl, hH⟩ := h95
      have hsig23 : 23 ≤ (sig 2 D).card := sig_two_card_of_card_eq_m_add_one (E := D) (by omega) (by omega)
      obtain ⟨s₁, hs₁⟩ := exists_pairCount_ge D univ 3 (subset_univ _) (by rw [hD, hH, card_univ, ZMod.card]; omega)
      have hsub := shift_sig_two_subset_sig_even (k := 3) (by omega) hs₁
      apply win_opt2_card (by omega) hDH hD
      rw [hH]; change 9 + 2 * 5 < (sig (2 * 3) D).card
      have := card_le_card hsub; rw [card_vadd_finset] at this; omega
    · have hodd_ok : ∀ d' h' : ℕ, 9 ≤ d' → d' < 13 → 3 ≤ h' → d' + h' ≤ 14 → h' % 2 = 1 →
          ¬ (d' = 9 ∧ h' = 5) →
          2 * ((h' + 1) / 2) * 26 < (d' + h') * (d' + h' - 1) ∧
          2 * (d' + 2 * h') + 4 < 3 * (d' + h') ∧
          (d' + h') * (d' + h' - 1) < 25 * (2 * (d' + h') - 2 - (d' + 2 * h')) := by
        intro d' h' h1 h2 h3 h4 h5 h6; have hh : h' ≤ 5 := by omega
        interval_cases d' <;> interval_cases h' <;> norm_num at *
      obtain ⟨h1, h2, h3⟩ := hodd_ok d H.card (by omega) (by omega) (by omega) (by omega) (by omega) h95
      exact solve_freiman_odd (by omega) hd h3d hDH hD (by omega) (by omega) hnot_even
        (by rw [hD]; exact h1) (by rw [hD]; exact h2) (by rw [hD]; exact h3)

lemma case_m15 {d : ℕ} (hd : 3 ≤ d) (h3d : 2 * 15 ≤ 3 * d)
    {D H : Finset (ZMod (2 * 15))} (hDH : Disjoint D H) (hD : D.card = d + H.card)
    (hDle : D.card ≤ 15 + 1) (hH2 : 2 ≤ H.card) (hlt2m : d + 2 * H.card < 2 * 15)
    (hnot_even : ∀ a : ZMod (2 * 15), ¬ (D ⊆ a +ᵥ sgFin (evenSubgroup 15))) :
    ∃ (R : Finset (ZMod (2 * 15))) (r : ZMod (2 * 15)), R.card = d ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ r → t ∈ D) ∧
      (∑ t ∈ R, t) + (∑ t ∈ H, t) = (15 : ZMod (2 * 15)) + ∑ t ∈ D, t := by
  have hdiv : ∀ g < 15, 1 ≤ g → g ∣ 30 → g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 5 ∨ g = 6 ∨ g = 10 := by decide
  by_cases hHeven : H.card % 2 = 0
  · have hcheck : ∀ d' h' : ℕ, 10 ≤ d' → d' < 15 → 2 ≤ h' → d' + h' ≤ 16 → h' % 2 = 0 →
        (d' = 10 ∧ h' = 4) ∨ (d' = 10 ∧ h' = 6) ∨ (d' = 11 ∧ h' = 4) ∨
        (2 * (d' + 2 * h') + 4 < 3 * (d' + h' - 1) ∧
          (d' + h' - 1) * (d' + h' - 2) < 29 * (2 * (d' + h' - 1) - 2 - (d' + 2 * h'))) := by
      intro d' h' h1 h2 h3 h4 h5; have hh : h' ≤ 6 := by omega
      interval_cases d' <;> interval_cases h' <;> norm_num at *
    rcases hcheck d H.card (by omega) (by omega) hH2 (by omega) hHeven with
      ⟨rfl, hH⟩ | ⟨rfl, hH⟩ | ⟨rfl, hH⟩ | ⟨hc1, hc2⟩
    · exact solve_D_add_Tset2_even (by omega) hd h3d hDH hD (by omega) hH2 hlt2m hnot_even
        (Or.inr (by rw [hD, hH]; omega))
        (fun t2 ht2 => by
          rw [hD, hH] at ht2 ⊢
          refine ⟨by omega, fun g hg1 hgdvd hg2 => ?_⟩
          rcases hdiv g (by omega) hg1 hgdvd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    · exact solve_D_add_Tset2_even (by omega) hd h3d hDH hD (by omega) hH2 hlt2m hnot_even
        (Or.inr (by rw [hD, hH]; omega))
        (fun t2 ht2 => by
          rw [hD, hH] at ht2 ⊢
          refine ⟨by omega, fun g hg1 hgdvd hg2 => ?_⟩
          rcases hdiv g (by omega) hg1 hgdvd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    · exact solve_D_add_Tset2_even (by omega) hd h3d hDH hD (by omega) hH2 hlt2m hnot_even
        (Or.inr (by rw [hD, hH]; omega))
        (fun t2 ht2 => by
          rw [hD, hH] at ht2 ⊢
          refine ⟨by omega, fun g hg1 hgdvd hg2 => ?_⟩
          rcases hdiv g (by omega) hg1 hgdvd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    · exact solve_freiman_even (by omega) hd h3d hDH hD hDle hHeven hH2
        (by rw [hD]; exact hc1) (by rw [hD]; exact hc2)
  · have hodd_ok : ∀ d' h' : ℕ, 10 ≤ d' → d' < 15 → 3 ≤ h' → d' + h' ≤ 16 → h' % 2 = 1 →
        2 * ((h' + 1) / 2) * 30 < (d' + h') * (d' + h' - 1) ∧
        2 * (d' + 2 * h') + 4 < 3 * (d' + h') ∧
        (d' + h') * (d' + h' - 1) < 29 * (2 * (d' + h') - 2 - (d' + 2 * h')) := by
      intro d' h' h1 h2 h3 h4 h5; have hh : h' ≤ 6 := by omega
      interval_cases d' <;> interval_cases h' <;> norm_num at *
    obtain ⟨h1, h2, h3⟩ := hodd_ok d H.card (by omega) (by omega) (by omega) (by omega) (by omega)
    exact solve_freiman_odd (by omega) hd h3d hDH hD (by omega) (by omega) hnot_even
      (by rw [hD]; exact h1) (by rw [hD]; exact h2) (by rw [hD]; exact h3)

lemma case_m18 {d : ℕ} (hd : 3 ≤ d) (h3d : 2 * 18 ≤ 3 * d)
    {D H : Finset (ZMod (2 * 18))} (hDH : Disjoint D H) (hD : D.card = d + H.card)
    (hDle : D.card ≤ 18 + 1) (hH2 : 2 ≤ H.card) (hlt2m : d + 2 * H.card < 2 * 18)
    (hnot_even : ∀ a : ZMod (2 * 18), ¬ (D ⊆ a +ᵥ sgFin (evenSubgroup 18))) :
    ∃ (R : Finset (ZMod (2 * 18))) (r : ZMod (2 * 18)), R.card = d ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ r → t ∈ D) ∧
      (∑ t ∈ R, t) + (∑ t ∈ H, t) = (18 : ZMod (2 * 18)) + ∑ t ∈ D, t := by
  have hdiv : ∀ g < 18, 1 ≤ g → g ∣ 36 →
      g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 6 ∨ g = 9 ∨ g = 12 := by decide
  by_cases hHeven : H.card % 2 = 0
  · have hcheck : ∀ d' h' : ℕ, 12 ≤ d' → d' < 18 → 2 ≤ h' → d' + h' ≤ 19 → h' % 2 = 0 →
        (d' = 12 ∧ h' = 6) ∨ (d' = 13 ∧ h' = 6) ∨
        (2 * (d' + 2 * h') + 4 < 3 * (d' + h' - 1) ∧
          (d' + h' - 1) * (d' + h' - 2) < 35 * (2 * (d' + h' - 1) - 2 - (d' + 2 * h'))) := by
      intro d' h' h1 h2 h3 h4 h5; have hh : h' ≤ 7 := by omega
      interval_cases d' <;> interval_cases h' <;> norm_num at *
    rcases hcheck d H.card (by omega) (by omega) hH2 (by omega) hHeven with
      ⟨rfl, hH⟩ | ⟨rfl, hH⟩ | ⟨hc1, hc2⟩
    · exact solve_D_add_Tset2_even (by omega) hd h3d hDH hD (by omega) hH2 hlt2m hnot_even
        (Or.inr (by rw [hD, hH]; omega))
        (fun t2 ht2 => by
          rw [hD, hH] at ht2 ⊢
          refine ⟨by omega, fun g hg1 hgdvd hg2 => ?_⟩
          rcases hdiv g (by omega) hg1 hgdvd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    · exact solve_D_add_Tset2_even (by omega) hd h3d hDH hD (by omega) hH2 hlt2m hnot_even
        (Or.inr (by rw [hD, hH]; omega))
        (fun t2 ht2 => by
          rw [hD, hH] at ht2 ⊢
          refine ⟨by omega, fun g hg1 hgdvd hg2 => ?_⟩
          rcases hdiv g (by omega) hg1 hgdvd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    · exact solve_freiman_even (by omega) hd h3d hDH hD hDle hHeven hH2
        (by rw [hD]; exact hc1) (by rw [hD]; exact hc2)
  · have hodd_ok : ∀ d' h' : ℕ, 12 ≤ d' → d' < 18 → 3 ≤ h' → d' + h' ≤ 19 → h' % 2 = 1 →
        2 * ((h' + 1) / 2) * 36 < (d' + h') * (d' + h' - 1) ∧
        2 * (d' + 2 * h') + 4 < 3 * (d' + h') ∧
        (d' + h') * (d' + h' - 1) < 35 * (2 * (d' + h') - 2 - (d' + 2 * h')) := by
      intro d' h' h1 h2 h3 h4 h5; have hh : h' ≤ 7 := by omega
      interval_cases d' <;> interval_cases h' <;> norm_num at *
    obtain ⟨h1, h2, h3⟩ := hodd_ok d H.card (by omega) (by omega) (by omega) (by omega) (by omega)
    exact solve_freiman_odd (by omega) hd h3d hDH hD (by omega) (by omega) hnot_even
      (by rw [hD]; exact h1) (by rw [hD]; exact h2) (by rw [hD]; exact h3)

lemma case_m22 {d : ℕ} (hd : 3 ≤ d) (h3d : 2 * 22 ≤ 3 * d)
    {D H : Finset (ZMod (2 * 22))} (hDH : Disjoint D H) (hD : D.card = d + H.card)
    (hDle : D.card ≤ 22 + 1) (hH2 : 2 ≤ H.card) (hlt2m : d + 2 * H.card < 2 * 22)
    (hnot_even : ∀ a : ZMod (2 * 22), ¬ (D ⊆ a +ᵥ sgFin (evenSubgroup 22))) :
    ∃ (R : Finset (ZMod (2 * 22))) (r : ZMod (2 * 22)), R.card = d ∧ Disjoint R H ∧
      (∀ t ∈ R, t ≠ r → t ∈ D) ∧
      (∑ t ∈ R, t) + (∑ t ∈ H, t) = (22 : ZMod (2 * 22)) + ∑ t ∈ D, t := by
  have hdiv : ∀ g < 22, 1 ≤ g → g ∣ 44 → g = 1 ∨ g = 2 ∨ g = 4 ∨ g = 11 := by decide
  by_cases hHeven : H.card % 2 = 0
  · have hcheck : ∀ d' h' : ℕ, 15 ≤ d' → d' < 22 → 2 ≤ h' → d' + h' ≤ 23 → h' % 2 = 0 →
        (d' = 15 ∧ h' = 8) ∨
        (2 * (d' + 2 * h') + 4 < 3 * (d' + h' - 1) ∧
          (d' + h' - 1) * (d' + h' - 2) < 43 * (2 * (d' + h' - 1) - 2 - (d' + 2 * h'))) := by
      intro d' h' h1 h2 h3 h4 h5; have hh : h' ≤ 8 := by omega
      interval_cases d' <;> interval_cases h' <;> norm_num at *
    rcases hcheck d H.card (by omega) (by omega) hH2 (by omega) hHeven with
      ⟨rfl, hH⟩ | ⟨hc1, hc2⟩
    · exact solve_D_add_Tset2_even (by omega) hd h3d hDH hD (by omega) hH2 hlt2m hnot_even
        (Or.inr (by rw [hD, hH]; omega))
        (fun t2 ht2 => by
          rw [hD, hH] at ht2 ⊢
          refine ⟨by omega, fun g hg1 hgdvd hg2 => ?_⟩
          rcases hdiv g (by omega) hg1 hgdvd with rfl | rfl | rfl | rfl <;> omega)
    · exact solve_freiman_even (by omega) hd h3d hDH hD hDle hHeven hH2
        (by rw [hD]; exact hc1) (by rw [hD]; exact hc2)
  · have hodd_ok : ∀ d' h' : ℕ, 15 ≤ d' → d' < 22 → 3 ≤ h' → d' + h' ≤ 23 → h' % 2 = 1 →
        2 * ((h' + 1) / 2) * 44 < (d' + h') * (d' + h' - 1) ∧
        2 * (d' + 2 * h') + 4 < 3 * (d' + h') ∧
        (d' + h') * (d' + h' - 1) < 43 * (2 * (d' + h') - 2 - (d' + 2 * h')) := by
      intro d' h' h1 h2 h3 h4 h5; have hh : h' ≤ 8 := by omega
      interval_cases d' <;> interval_cases h' <;> norm_num at *
    obtain ⟨h1, h2, h3⟩ := hodd_ok d H.card (by omega) (by omega) (by omega) (by omega) (by omega)
    exact solve_freiman_odd (by omega) hd h3d hDH hD (by omega) (by omega) hnot_even
      (by rw [hD]; exact h1) (by rw [hD]; exact h2) (by rw [hD]; exact h3)

/-- Main theorem proving H2! -/
theorem h2_proved : OMA.R_arxiv_1811_10503_R2_H2_R2_H2_R1.H2 := by
  intro m d hm hprime hd hdl h3d D H hHne hDH hD
  have : NeZero (2 * m) := ⟨by omega⟩
  have hmpos : 0 < m := by omega
  have hHpos : 1 ≤ H.card := card_pos.mpr hHne
  have hDH_le : d + 2 * H.card ≤ 2 * m := by
    have := card_le_univ (D ∪ H)
    rw [card_union_of_disjoint hDH, hD, ZMod.card] at this
    omega
  -- Block 1: h = 1
  by_cases hH1 : H.card = 1
  · exact case_h1 hmpos hd hDH hD hH1
  have hH2 : 2 ≤ H.card := by omega
  -- Block 2a: d >= m (Option 1 wins directly via |D \ W| = d + 2 >= m + 2)
  by_cases hdm : m ≤ d
  · obtain ⟨W, hWD, hWc⟩ := exists_subset_card_eq (show H.card - 2 ≤ D.card by omega)
    have hEc : m + 2 ≤ (D \ W).card := by rw [card_sdiff_of_subset hWD, hD, hWc]; omega
    have hsig2 := sig_two_eq_univ_of_card_ge hmpos hEc
    let t := (∑ x ∈ H, x) - (m : ZMod (2 * m))
    obtain ⟨X, hXE, hXc, hXs⟩ := mem_sig.mp (hsig2 ▸ mem_univ (t - ∑ x ∈ W, x))
    have hdisj : Disjoint W X := disjoint_left.mpr fun x hxW hxX => (mem_sdiff.mp (hXE hxX)).2 hxW
    apply win_opt1 hDH hD
    refine mem_sig.mpr ⟨W ∪ X, union_subset hWD (hXE.trans sdiff_subset), ?_, ?_⟩
    · rw [card_union_of_disjoint hdisj, hWc, hXc]; omega
    · rw [sum_union hdisj, hXs]; dsimp only [t]; abel
  have hdltm : d < m := by omega
  have hm4 : 4 ≤ m := by omega
  -- Block 2b: |D| >= m + 2
  by_cases hDbig : m + 2 ≤ D.card
  · by_cases hHeven : H.card % 2 = 0
    · let k := H.card / 2
      have hk2 : 2 * k = H.card := by omega
      have hmaxp : 2 * k * (2 * m) < D.card * (D.card - 1) := by
        have h1 := arith_dh_even hd hH2
        have h2 : 2 * k * (2 * m) ≤ 3 * d * H.card := by
          rw [hk2, mul_comm (3 * d) H.card]
          exact Nat.mul_le_mul_left H.card h3d
        rw [hD]; omega
      obtain ⟨s₁, hs₁⟩ := exists_pairCount_ge D univ k (subset_univ _) (by simpa [ZMod.card] using hmaxp)
      have hsub := shift_sig_two_subset_sig_even (k := k) (by omega) hs₁
      rw [hk2, sig_two_eq_univ_of_card_ge hmpos hDbig] at hsub
      have huniv : sig H.card D = univ := eq_univ_iff_forall.mpr fun x =>
        hsub (mem_vadd_finset.mpr ⟨x - (k - 1) • s₁, mem_univ _, by simp [vadd_eq_add]⟩)
      exact win_opt1 hDH hD (huniv ▸ mem_univ _)
    · have hH3 : 3 ≤ H.card := by omega
      by_cases hDm3 : m + 3 ≤ D.card
      · let k := H.card / 2
        have hk2 : 2 * k ≤ H.card := by omega
        have hmaxp : 2 * k * (2 * m) < D.card * (D.card - 1) := by
          have h1 := arith_dh_even hd hH2
          have h2 : 2 * k * (2 * m) ≤ 3 * d * H.card := by
            calc 2 * k * (2 * m) ≤ H.card * (3 * d) := Nat.mul_le_mul hk2 h3d
              _ = 3 * d * H.card := mul_comm _ _
          rw [hD]; omega
        obtain ⟨s₁, hs₁⟩ := exists_pairCount_ge D univ k (subset_univ _) (by simpa [ZMod.card] using hmaxp)
        obtain ⟨w, hwD, hsub⟩ := shift_sig_two_erase_subset_sig_odd (k := k) (by omega) hs₁ (by omega)
        have hEc : m + 2 ≤ (D.erase w).card := by rw [card_erase_of_mem hwD]; omega
        rw [show 2 * k + 1 = H.card by omega, sig_two_eq_univ_of_card_ge hmpos hEc] at hsub
        have huniv : sig H.card D = univ := eq_univ_iff_forall.mpr fun x =>
          hsub (mem_vadd_finset.mpr ⟨x - (w + (k - 1) • s₁), mem_univ _, by simp [vadd_eq_add]⟩)
        exact win_opt1 hDH hD (huniv ▸ mem_univ _)
      · have hDm2 : D.card = m + 2 := by omega
        have hm7 : 7 ≤ m := by
          have hdec : ∀ n : ℕ, 4 ≤ n → n < 7 → Nat.Prime (4 * n + 1) → n = 4 := by
            intro n h1 h2 hp; interval_cases n <;> first | rfl | (exfalso; norm_num at hp)
          by_contra! hlt7
          have hm4' := hdec m hm4 hlt7 hprime
          omega
        have hd5 : 5 ≤ d := by omega
        let k := (H.card + 1) / 2
        have h2k : 2 * k = H.card + 1 := by omega
        have hmaxp : 2 * k * (2 * m) < D.card * (D.card - 1) := by
          rw [hDm2]
          by_cases hm9 : 9 ≤ m
          · have h3h : 3 * (H.card + 1) ≤ m + 9 := by omega
            have hstep : 3 * (2 * k * (2 * m)) = 2 * m * (3 * (H.card + 1)) := by
              rw [h2k]; ring
            have hstep2 : 2 * m * (3 * (H.card + 1)) ≤ 2 * m * (m + 9) :=
              Nat.mul_le_mul_left _ h3h
            have hstep3 := arith_hDm2_m9 hm9
            have hsub : m + 2 - 1 = m + 1 := by omega
            rw [hsub]; omega
          · have hm78 : m = 7 ∨ m = 8 := by omega
            rcases hm78 with hm7' | hm8'
            · have h3d' : 2 * 7 ≤ 3 * d := hm7' ▸ h3d
              have hdlt' : d < 7 := hm7' ▸ hdltm
              have hH3' : H.card = 3 := by omega
              have hk2' : k = 2 := by omega
              rw [hm7', hk2']; norm_num
            · exfalso; rw [hm8'] at hprime; norm_num at hprime
        obtain ⟨s₁, hs₁⟩ := exists_pairCount_ge D univ k (subset_univ _) (by simpa [ZMod.card] using hmaxp)
        have hsub := shift_sig_two_subset_sig_even (k := k) (by omega) hs₁
        rw [h2k, sig_two_eq_univ_of_card_ge hmpos hDbig] at hsub
        have huniv : sig (H.card + 1) D = univ := eq_univ_iff_forall.mpr fun x =>
          hsub (mem_vadd_finset.mpr ⟨x - (k - 1) • s₁, mem_univ _, by simp [vadd_eq_add]⟩)
        apply win_opt2_card (by omega) hDH hD
        rw [huniv, card_univ, ZMod.card]
        omega
  -- Now D.card ≤ m + 1
  have hDle : D.card ≤ m + 1 := by omega
  -- Block 3: Index-2 coset case
  by_cases heven : ∃ a : ZMod (2 * m), D ⊆ a +ᵥ sgFin (evenSubgroup m)
  · obtain ⟨a, ha⟩ := heven
    exact case_even_coset hm hd h3d hH2 hDH hD ha
  have hnot_even : ∀ a : ZMod (2 * m), ¬ (D ⊆ a +ᵥ sgFin (evenSubgroup m)) := fun a h => heven ⟨a, h⟩
  -- Block 4: m = 4 (only d = 3, h = 2)
  by_cases hm4_eq : m = 4
  · subst hm4_eq
    have hd3 : d = 3 := by omega
    have hH2_eq : H.card = 2 := by omega
    subst hd3
    exact case_m4_d3_h2 hDH hD hH2_eq
  -- Now m >= 7
  have hm7 : 7 ≤ m := by
    have hdec : ∀ n : ℕ, 4 ≤ n → n < 7 → Nat.Prime (4 * n + 1) → n = 4 := by
      intro n h1 h2 hp; interval_cases n <;> first | rfl | (exfalso; norm_num at hp)
    by_contra! hlt7
    exact hm4_eq (hdec m hm4 hlt7 hprime)
  have hlt2m : d + 2 * H.card < 2 * m := by omega
  -- Block 5: Asymptotic m >= 23 (pure Freiman 3/2!)
  by_cases hm23 : 23 ≤ m
  · by_cases hHeven : H.card % 2 = 0
    · have hd16 : 16 ≤ d := by omega
      have h2h : 2 * H.card ≤ d + 2 := by omega
      have hc1 : 2 * (d + 2 * H.card) + 4 < 3 * (D.card - 1) := by omega
      have hc2 : (D.card - 1) * (D.card - 2) < (2 * m - 1) * (2 * (D.card - 1) - 2 - (d + 2 * H.card)) := by
        have hsub : 2 * (D.card - 1) - 2 - (d + 2 * H.card) = d - 4 := by omega
        rw [hsub]
        have h1 : (D.card - 1) * (D.card - 2) ≤ m * (m - 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (2 * m - 1) * (2 * m - 12) ≤ 3 * ((2 * m - 1) * (d - 4)) := by
          rw [mul_left_comm]
          exact Nat.mul_le_mul_left _ (by omega)
        have h3 := arith_m23_even hm23
        omega
      exact solve_freiman_even hm7 hd h3d hDH hD hDle hHeven hH2 hc1 hc2
    · have hH3 : 3 ≤ H.card := by omega
      have hd16 : 16 ≤ d := by omega
      have hmaxp : 2 * ((H.card + 1) / 2) * (2 * m) < D.card * (D.card - 1) := by
        have h2k : 2 * ((H.card + 1) / 2) = H.card + 1 := by omega
        rw [h2k, hD]
        have h1 := arith_dh_odd hd16 hH3
        have h2 : (H.card + 1) * (2 * m) ≤ 3 * d * (H.card + 1) := by
          rw [mul_comm (3 * d) (H.card + 1)]
          exact Nat.mul_le_mul_left _ h3d
        omega
      have hc1 : 2 * (d + 2 * H.card) + 4 < 3 * D.card := by omega
      have hc2 : D.card * (D.card - 1) < (2 * m - 1) * (2 * D.card - 2 - (d + 2 * H.card)) := by
        have hsub : 2 * D.card - 2 - (d + 2 * H.card) = d - 2 := by omega
        rw [hsub]
        have h1 : D.card * (D.card - 1) ≤ (m + 1) * m :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (2 * m - 1) * (2 * m - 6) ≤ 3 * ((2 * m - 1) * (d - 2)) := by
          rw [mul_left_comm]
          exact Nat.mul_le_mul_left _ (by omega)
        have h3 := arith_m23_odd hm23
        omega
      exact solve_freiman_odd hm7 hd h3d hDH hD (by omega) hH3 hnot_even hmaxp hc1 hc2
  -- Block 6: 7 <= m <= 22 with Nat.Prime (4*m + 1) -> m ∈ {7, 9, 10, 13, 15, 18, 22}!
  have hm_cases : m = 7 ∨ m = 9 ∨ m = 10 ∨ m = 13 ∨ m = 15 ∨ m = 18 ∨ m = 22 := by
    have hle : m ≤ 22 := by omega
    have hdec : ∀ n : ℕ, 7 ≤ n → n ≤ 22 → Nat.Prime (4 * n + 1) →
        n = 7 ∨ n = 9 ∨ n = 10 ∨ n = 13 ∨ n = 15 ∨ n = 18 ∨ n = 22 := by
      intro n h1 h2 hp
      interval_cases n <;> first | (simp; done) | (exfalso; norm_num at hp)
    exact hdec m hm7 hle hprime
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case_m7 hd h3d hDH hD hDle hH2 hlt2m hnot_even
  · exact case_m9 hd h3d hDH hD hDle hH2 hlt2m hnot_even
  · exact case_m10 hd h3d hDH hD hDle hH2 hlt2m hnot_even
  · exact case_m13 hd h3d hDH hD hDle hH2 hlt2m hnot_even
  · exact case_m15 hd h3d hDH hD hDle hH2 hlt2m hnot_even
  · exact case_m18 hd h3d hDH hD hDle hH2 hlt2m hnot_even
  · exact case_m22 hd h3d hDH hD hDle hH2 hlt2m hnot_even

end Main

end H2Proof

theorem OMA.solution : OMA.R_arxiv_1811_10503_R2_H2_R2_H2_R1.H2 := H2Proof.h2_proved
