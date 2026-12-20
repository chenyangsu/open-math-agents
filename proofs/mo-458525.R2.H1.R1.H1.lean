import OMAReductions.R_mo_458525_R2_H1_R1

-- Step mo-458525.R2.H1.R1.H1: hypothesis H1 of reduction mo-458525.R2.H1.R1
-- Credit: @chenyangsu

open scoped BigOperators

namespace Mo458525H1

/-! ### Part 1: Weak compositions (stars and bars) -/

abbrev WeakComp (m k : ℕ) := { c : Fin m → Fin (k + 1) // ∑ i, (c i).val = k }

private lemma card_weakComp : ∀ m k : ℕ, Fintype.card (WeakComp (m + 1) k) = (k + m).choose m
  | 0, k => by
    have : Unique (WeakComp 1 k) :=
      { default := ⟨fun _ => ⟨k, by omega⟩, by simp⟩
        uniq := by
          rintro ⟨c, hc⟩
          apply Subtype.ext
          funext i
          fin_cases i
          apply Fin.ext
          simpa using hc }
    simp
  | m + 1, 0 => by
    have : Unique (WeakComp (m + 2) 0) :=
      { default := ⟨fun _ => 0, by simp⟩
        uniq := by
          rintro ⟨c, _⟩
          apply Subtype.ext
          funext i
          exact Fin.ext (by have := (c i).isLt; omega) }
    simp
  | m + 1, k + 1 => by
    let e : WeakComp (m + 2) (k + 1) ≃ WeakComp (m + 1) (k + 1) ⊕ WeakComp (m + 2) k :=
      { toFun := fun ⟨c, hc⟩ =>
          if h0 : (c 0).val = 0 then
            Sum.inl ⟨fun i => c i.succ, by
              rw [Fin.sum_univ_succ] at hc
              dsimp only
              omega⟩
          else
            Sum.inr ⟨fun i =>
              if hi : i = 0 then ⟨(c 0).val - 1, by have := (c 0).isLt; omega⟩
              else ⟨(c i).val, by
                have hle : (c 0).val + (c i).val ≤ ∑ j, (c j).val := by
                  have h1 := Finset.add_sum_erase Finset.univ (fun j => (c j).val)
                    (Finset.mem_univ (0 : Fin (m + 2)))
                  have h2 : (c i).val ≤ ∑ j ∈ Finset.univ.erase (0 : Fin (m + 2)), (c j).val :=
                    Finset.single_le_sum (f := fun j => (c j).val) (fun _ _ => Nat.zero_le _)
                      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
                  omega
                omega⟩, by
              rw [Fin.sum_univ_succ] at hc ⊢
              simp only [↓reduceDIte, Fin.succ_ne_zero]
              omega⟩
        invFun := fun s => match s with
          | Sum.inl ⟨c, hc⟩ =>
            ⟨Fin.cons 0 c, by
              rw [Fin.sum_univ_succ]
              simpa using hc⟩
          | Sum.inr ⟨c, hc⟩ =>
            ⟨fun i =>
              if i = 0 then ⟨(c 0).val + 1, by have := (c 0).isLt; omega⟩
              else ⟨(c i).val, by have := (c i).isLt; omega⟩, by
              rw [Fin.sum_univ_succ] at hc ⊢
              simp only [↓reduceIte, Fin.succ_ne_zero]
              omega⟩
        left_inv := by
          rintro ⟨c, hc⟩
          by_cases h0 : (c 0).val = 0
          · simp only [h0, ↓reduceDIte]
            apply Subtype.ext
            funext i
            refine Fin.cases ?_ (fun j => rfl) i
            exact Fin.ext h0.symm
          · simp only [h0, ↓reduceDIte]
            apply Subtype.ext
            funext i
            by_cases hi : i = 0
            · subst hi
              apply Fin.ext
              simp only [↓reduceIte]
              omega
            · apply Fin.ext
              simp [hi]
        right_inv := by
          rintro (⟨c, hc⟩ | ⟨c, hc⟩)
          · simp only [Fin.cons_zero, Fin.val_zero, ↓reduceDIte, Sum.inl.injEq]
            apply Subtype.ext
            funext i
            simp
          · have hne : (c 0).val + 1 ≠ 0 := by omega
            simp only [↓reduceIte, hne, ↓reduceDIte, Sum.inr.injEq]
            apply Subtype.ext
            funext i
            by_cases hi : i = 0
            · subst hi
              apply Fin.ext
              simp
            · apply Fin.ext
              simp [hi] }
    rw [Fintype.card_congr e, Fintype.card_sum, card_weakComp m (k + 1), card_weakComp (m + 1) k]
    have h1 : k + 1 + m = k + m + 1 := by omega
    have h2 : k + (m + 1) = k + m + 1 := by omega
    have h3 : k + 1 + (m + 1) = (k + m + 1) + 1 := by omega
    rw [h1, h2, h3]
    exact (Nat.choose_succ_succ (k + m + 1) m).symm

/-! ### Part 2: Lukasiewicz words and exact counting of AllWords -/

abbrev Word (n m : ℕ) := Fin (n + m + 1) → Fin (n + m + 1)

def IsWord (n m : ℕ) (v : Word n m) : Prop :=
  (∀ i, (v i).val = 0 ∨ 2 ≤ (v i).val) ∧
  (Finset.univ.filter (fun i => 2 ≤ (v i).val)).card = m ∧
  ∑ i, (v i).val = n + m

abbrev AllWords (n m : ℕ) := { v : Word n m // IsWord n m v }

noncomputable instance instFintypeAllWords (n m : ℕ) : Fintype (AllWords n m) :=
  Fintype.ofFinite _

private lemma card_allWords {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Fintype.card (AllWords n m) = (n + m + 1).choose m * (n - 1).choose (m - 1) := by
  let SType := { s : Finset (Fin (n + m + 1)) // s.card = m }
  have hcardS : Fintype.card SType = (n + m + 1).choose m := by
    let eS : SType ≃ (Finset.powersetCard m (Finset.univ : Finset (Fin (n + m + 1)))) :=
      { toFun := fun ⟨s, hs⟩ => ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩⟩
        invFun := fun ⟨s, hs⟩ => ⟨s, (Finset.mem_powersetCard.mp hs).2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.card_congr eS, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  have hcardW : Fintype.card (WeakComp m (n - m)) = (n - 1).choose (m - 1) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [card_weakComp m' (n - (m' + 1))]
    congr 1
    omega
  let e : AllWords n m ≃ SType × WeakComp m (n - m) :=
    { toFun := fun ⟨v, hv1, hv2, hv3⟩ =>
        let s : Finset (Fin (n + m + 1)) := Finset.univ.filter (fun i => 2 ≤ (v i).val)
        let iso : Fin m ≃o s := s.orderIsoOfFin hv2
        have hsum_s : ∑ i ∈ s, (v i).val = n + m := by
          have hsub : ∑ i ∈ s, (v i).val = ∑ i : Fin (n + m + 1), (v i).val := by
            apply Finset.sum_subset (Finset.subset_univ s)
            intro i _ hi
            simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
            rcases hv1 i with h0 | h2
            · exact h0
            · omega
          exact hsub.trans hv3
        have hsum_c : ∑ r : Fin m, ((v (iso r).1).val - 2) = n - m := by
          have h1 : ∑ r : Fin m, (v (iso r).1).val = n + m := by
            have heq : ∑ r : Fin m, (v (iso r).1).val = ∑ i ∈ s, (v i).val := by
              rw [← Finset.sum_attach s (fun i => (v i).val)]
              exact Fintype.sum_equiv iso.toEquiv (fun r => (v (iso r).1).val)
                (fun x => (v x.1).val) (fun _ => rfl)
            exact heq.trans hsum_s
          have h2 : ∑ r : Fin m, (((v (iso r).1).val - 2) + 2) = n + m := by
            have heq : ∑ r : Fin m, (((v (iso r).1).val - 2) + 2) = ∑ r : Fin m, (v (iso r).1).val := by
              apply Finset.sum_congr rfl
              intro r _
              have hr : 2 ≤ (v (iso r).1).val := (Finset.mem_filter.mp (iso r).2).2
              omega
            exact heq.trans h1
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul] at h2
          omega
        (⟨s, hv2⟩, ⟨fun r => ⟨(v (iso r).1).val - 2, by
          have hle : (v (iso r).1).val - 2 ≤ ∑ j : Fin m, ((v (iso j).1).val - 2) :=
            Finset.single_le_sum (f := fun j : Fin m => (v (iso j).1).val - 2)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
          omega⟩, hsum_c⟩)
      invFun := fun ⟨⟨s, hs⟩, ⟨c, hc⟩⟩ =>
        let iso : Fin m ≃o s := s.orderIsoOfFin hs
        let v : Word n m := fun i =>
          if hi : i ∈ s then ⟨2 + (c (iso.symm ⟨i, hi⟩)).val, by
            have := (c (iso.symm ⟨i, hi⟩)).isLt
            omega⟩
          else 0
        have hv1 : ∀ i, (v i).val = 0 ∨ 2 ≤ (v i).val := by
          intro i
          by_cases hi : i ∈ s
          · right; simp [v, hi]
          · left; simp [v, hi]
        have hfilt : Finset.univ.filter (fun i => 2 ≤ (v i).val) = s := by
          ext i
          by_cases hi : i ∈ s <;> simp [v, hi]
        have hv2 : (Finset.univ.filter (fun i => 2 ≤ (v i).val)).card = m := by
          rw [hfilt, hs]
        have hv3 : ∑ i, (v i).val = n + m := by
          have h1 : ∑ i, (v i).val = ∑ i ∈ s, (v i).val := by
            symm
            apply Finset.sum_subset (Finset.subset_univ s)
            intro i _ hi
            simp [v, hi]
          have h2 : ∑ i ∈ s, (v i).val = ∑ r : Fin m, (2 + (c r).val) := by
            rw [← Finset.sum_attach s (fun i => (v i).val)]
            change ∑ x : s, (v x.1).val = ∑ r : Fin m, (2 + (c r).val)
            exact Fintype.sum_equiv iso.symm.toEquiv (fun x : s => (v x.1).val)
              (fun r : Fin m => 2 + (c r).val) (fun x => by simp [v, x.2])
          rw [h1, h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, hc]
          omega
        ⟨v, hv1, hv2, hv3⟩
      left_inv := by
        rintro ⟨v, hv1, hv2, hv3⟩
        apply Subtype.ext
        funext i
        dsimp only
        by_cases hi : i ∈ Finset.univ.filter (fun j => 2 ≤ (v j).val)
        · simp only [hi, ↓reduceDIte]
          apply Fin.ext
          simp only [OrderIso.apply_symm_apply]
          have h2 : 2 ≤ (v i).val := (Finset.mem_filter.mp hi).2
          omega
        · simp only [hi, ↓reduceDIte]
          apply Fin.ext
          simp only [Fin.val_zero]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
          rcases hv1 i with h0 | h2
          · exact h0.symm
          · omega
      right_inv := by
        rintro ⟨⟨s, hs⟩, ⟨c, hc⟩⟩
        apply Prod.ext
        · apply Subtype.ext
          ext i
          by_cases hi : i ∈ s <;> simp [hi]
        · apply Subtype.ext
          funext r
          apply Fin.ext
          have hfilt : Finset.univ.filter (fun i =>
              2 ≤ (if hi : i ∈ s then (⟨2 + (c ((s.orderIsoOfFin hs).symm ⟨i, hi⟩)).val, by
                have := (c ((s.orderIsoOfFin hs).symm ⟨i, hi⟩)).isLt; omega⟩ : Fin (n + m + 1))
              else 0).val) = s := by
            ext i
            by_cases hi : i ∈ s <;> simp [hi]
          have hiso : ∀ (s' : Finset (Fin (n + m + 1))) (hs' : s'.card = m) (heq : s' = s),
              ((s'.orderIsoOfFin hs') r).1 = ((s.orderIsoOfFin hs) r).1 := by
            intro s' hs' heq
            subst heq
            rfl
          have hmem : ((s.orderIsoOfFin hs) r).1 ∈ s := ((s.orderIsoOfFin hs) r).2
          have heq_val := hiso _ (by rw [hfilt]; exact hs) hfilt
          dsimp only
          rw [heq_val]
          simp only [hmem, ↓reduceDIte, Subtype.eta, OrderIso.symm_apply_apply]
          omega }
  rw [Fintype.card_congr e, Fintype.card_prod, hcardS, hcardW]

/-! ### Part 3: Prefix sums, rotation, and Raney cycle lemma -/

def prefSum {L : ℕ} (v : Fin L → ℕ) (j : ℕ) : ℤ :=
  ∑ i : Fin L, if i.val < j then ((v i : ℤ) - 1) else 0

private lemma prefSum_zero {L : ℕ} (v : Fin L → ℕ) : prefSum v 0 = 0 := by
  simp [prefSum]

private lemma prefSum_succ {L : ℕ} (v : Fin L → ℕ) {j : ℕ} (hj : j < L) :
    prefSum v (j + 1) = prefSum v j + ((v ⟨j, hj⟩ : ℤ) - 1) := by
  unfold prefSum
  have h : ∀ i : Fin L, (if i.val < j + 1 then ((v i : ℤ) - 1) else 0) =
      (if i.val < j then ((v i : ℤ) - 1) else 0) +
      (if i = ⟨j, hj⟩ then ((v i : ℤ) - 1) else 0) := by
    intro i
    by_cases hlt : i.val < j
    · have hne : i ≠ ⟨j, hj⟩ := fun h => by subst h; exact lt_irrefl _ hlt
      have hlt' : i.val < j + 1 := by omega
      simp [hlt, hne, hlt']
    · by_cases heq : i = ⟨j, hj⟩
      · subst heq; simp
      · have hne : i.val ≠ j := fun h => heq (Fin.ext h)
        have hlt' : ¬ i.val < j + 1 := by omega
        simp [hlt, heq, hlt']
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp

private lemma prefSum_full {L : ℕ} (v : Fin L → ℕ) :
    prefSum v L = (∑ i : Fin L, (v i : ℤ)) - (L : ℤ) := by
  unfold prefSum
  have h : ∀ i : Fin L, (if i.val < L then ((v i : ℤ) - 1) else 0) = (v i : ℤ) - 1 := by
    intro i; simp [i.isLt]
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp

private lemma prefSum_full_of_sum {L : ℕ} (v : Fin L → ℕ) (hL : 1 ≤ L)
    (hsum : ∑ i : Fin L, v i = L - 1) : prefSum v L = -1 := by
  rw [prefSum_full]
  have hcast : (∑ i : Fin L, (v i : ℤ)) = ((L - 1 : ℕ) : ℤ) := by
    exact_mod_cast hsum
  rw [hcast]
  omega

def IsValid {L : ℕ} (v : Fin L → ℕ) : Prop :=
  ∀ j : ℕ, j < L → 0 ≤ prefSum v j

def rot {L : ℕ} [NeZero L] {α : Type*} (r : Fin L) (v : Fin L → α) : Fin L → α :=
  fun i => v (r + i)

private lemma prefSum_rot_lt {L : ℕ} [NeZero L] (v : Fin L → ℕ) (r : Fin L) {k : ℕ}
    (hk : r.val + k < L) :
    prefSum (rot r v) k = prefSum v (r.val + k) - prefSum v r.val := by
  unfold prefSum rot
  rw [Fintype.sum_equiv (Equiv.addLeft r)
    (fun i : Fin L => if i.val < k then ((v (r + i) : ℤ) - 1) else 0)
    (fun j : Fin L => if r.val ≤ j.val ∧ j.val < r.val + k then ((v j : ℤ) - 1) else 0)]
  · rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h1 : j.val < r.val
    · have h2 : j.val < r.val + k := by omega
      have h3 : ¬ (r.val ≤ j.val ∧ j.val < r.val + k) := by omega
      rw [if_neg h3, if_pos h2, if_pos h1, sub_self]
    · by_cases h2 : j.val < r.val + k
      · have h3 : r.val ≤ j.val ∧ j.val < r.val + k := by omega
        rw [if_pos h3, if_pos h2, if_neg h1, sub_zero]
      · have h3 : ¬ (r.val ≤ j.val ∧ j.val < r.val + k) := by omega
        rw [if_neg h3, if_neg h2, if_neg h1, sub_self]
  · intro i
    have hiff : i.val < k ↔ r.val ≤ (r + i).val ∧ (r + i).val < r.val + k := by
      have hval : (r + i).val = (r.val + i.val) % L := rfl
      rw [hval]
      by_cases hlt : r.val + i.val < L
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hlt2 : r.val + i.val - L < L := by omega
        have hmod : (r.val + i.val) % L = r.val + i.val - L := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
        rw [hmod]
        have := i.isLt
        omega
    simp [hiff]

private lemma prefSum_rot_ge {L : ℕ} [NeZero L] (v : Fin L → ℕ) (r : Fin L) {k : ℕ}
    (hkL : k < L) (hk : L ≤ r.val + k) :
    prefSum (rot r v) k = prefSum v (r.val + k - L) + (prefSum v L - prefSum v r.val) := by
  unfold prefSum rot
  rw [Fintype.sum_equiv (Equiv.addLeft r)
    (fun i : Fin L => if i.val < k then ((v (r + i) : ℤ) - 1) else 0)
    (fun j : Fin L => if j.val < r.val + k - L ∨ r.val ≤ j.val then ((v j : ℤ) - 1) else 0)]
  · rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hjL : j.val < L := j.isLt
    by_cases h1 : j.val < r.val + k - L
    · have h2 : ¬ r.val ≤ j.val := by omega
      have h3 : j.val < r.val := by omega
      simp [h1, h3, hjL]
    · by_cases h2 : r.val ≤ j.val
      · have h3 : ¬ j.val < r.val := by omega
        simp [h1, h2, h3, hjL]
      · have h3 : j.val < r.val := by omega
        simp [h1, h2, h3, hjL]
  · intro i
    have hiff : i.val < k ↔ (r + i).val < r.val + k - L ∨ r.val ≤ (r + i).val := by
      have hval : (r + i).val = (r.val + i.val) % L := rfl
      rw [hval]
      by_cases hlt : r.val + i.val < L
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hlt2 : r.val + i.val - L < L := by omega
        have hmod : (r.val + i.val) % L = r.val + i.val - L := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
        rw [hmod]
        have := i.isLt
        omega
    simp [hiff]

private lemma isValid_rot_iff {L : ℕ} [NeZero L] (v : Fin L → ℕ) (hfull : prefSum v L = -1)
    (r : Fin L) :
    IsValid (rot r v) ↔
      (∀ j : Fin L, r ≤ j → prefSum v r.val ≤ prefSum v j.val) ∧
      (∀ j : Fin L, j < r → prefSum v r.val < prefSum v j.val) := by
  constructor
  · intro hv
    constructor
    · intro j hj
      have hk : j.val - r.val < L := by omega
      have hsum := prefSum_rot_lt v r (k := j.val - r.val) (by omega)
      have h0 := hv (j.val - r.val) hk
      rw [hsum] at h0
      have heq : r.val + (j.val - r.val) = j.val := by omega
      rw [heq] at h0
      omega
    · intro j hj
      have hkL : L - r.val + j.val < L := by omega
      have hsum := prefSum_rot_ge v r hkL (by omega)
      have h0 := hv (L - r.val + j.val) hkL
      rw [hsum, hfull] at h0
      have heq : r.val + (L - r.val + j.val) - L = j.val := by omega
      rw [heq] at h0
      omega
  · rintro ⟨hge, hlt⟩ k hkL
    by_cases h : r.val + k < L
    · rw [prefSum_rot_lt v r h]
      have := hge ⟨r.val + k, h⟩ (show r.val ≤ r.val + k by omega)
      dsimp only at this
      omega
    · rw [prefSum_rot_ge v r hkL (by omega), hfull]
      have := hlt ⟨r.val + k - L, by omega⟩ (show r.val + k - L < r.val by omega)
      dsimp only at this
      omega

private lemma existsUnique_rot_valid {L : ℕ} [NeZero L] (v : Fin L → ℕ)
    (hfull : prefSum v L = -1) :
    ∃! r : Fin L, IsValid (rot r v) := by
  have : Nonempty (Fin L) := ⟨0⟩
  let vals : Finset ℤ := Finset.univ.image (fun j : Fin L => prefSum v j.val)
  have hvals : vals.Nonempty := Finset.univ_nonempty.image _
  let M : ℤ := vals.min' hvals
  have hM_mem : M ∈ vals := Finset.min'_mem vals hvals
  have hM_le : ∀ j : Fin L, M ≤ prefSum v j.val := fun j =>
    Finset.min'_le vals _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let mins : Finset (Fin L) := Finset.univ.filter (fun j : Fin L => prefSum v j.val = M)
  have hmins : mins.Nonempty := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hM_mem
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let r : Fin L := mins.min' hmins
  have hr_eq : prefSum v r.val = M := (Finset.mem_filter.mp (Finset.min'_mem mins hmins)).2
  have hr_valid : IsValid (rot r v) := by
    rw [isValid_rot_iff v hfull r]
    refine ⟨fun j _ => by rw [hr_eq]; exact hM_le j, fun j hj => ?_⟩
    rw [hr_eq]
    have hle := hM_le j
    have hne : prefSum v j.val ≠ M := by
      intro heq
      have hmem : j ∈ mins := Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩
      have := Finset.min'_le mins j hmem
      exact not_lt_of_ge this hj
    omega
  refine ⟨r, hr_valid, fun r' hr' => ?_⟩
  rw [isValid_rot_iff v hfull r] at hr_valid
  rw [isValid_rot_iff v hfull r'] at hr'
  rcases lt_trichotomy r' r with h1 | h2 | h3
  · have := hr_valid.2 r' h1
    have := hr'.1 r (le_of_lt h1)
    omega
  · exact h2
  · have := hr'.2 r h3
    have := hr_valid.1 r' (le_of_lt h3)
    omega

abbrev ValidWords (n m : ℕ) := { v : AllWords n m // IsValid (fun i => (v.1 i).val) }

noncomputable instance instFintypeValidWords (n m : ℕ) : Fintype (ValidWords n m) :=
  Fintype.ofFinite _

private lemma isWord_rot {n m : ℕ} (r : Fin (n + m + 1)) {v : Word n m} (hv : IsWord n m v) :
    IsWord n m (rot r v) := by
  obtain ⟨hv1, hv2, hv3⟩ := hv
  refine ⟨fun i => hv1 (r + i), ?_, ?_⟩
  · have h : (Finset.univ.filter (fun i : Fin (n + m + 1) => 2 ≤ (rot r v i).val)).card =
        (Finset.univ.filter (fun j : Fin (n + m + 1) => 2 ≤ (v j).val)).card := by
      apply Finset.card_bij (fun i _ => r + i)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ h
        exact add_left_cancel h
      · intro j hj
        refine ⟨j - r, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa [rot] using hj
    rw [h, hv2]
  · exact (Fintype.sum_equiv (Equiv.addLeft r) (fun i => (rot r v i).val)
      (fun j => (v j).val) (fun _ => rfl)).trans hv3

private lemma card_validWords {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Fintype.card (ValidWords n m) = max 1 ((n - 1).choose (m - 1) * (n + m).choose (m - 1) / m) := by
  classical
  have hfull : ∀ u : AllWords n m, prefSum (fun i => (u.1 i).val) (n + m + 1) = -1 := by
    intro u
    exact prefSum_full_of_sum (fun i => (u.1 i).val) (by omega) (by simpa using u.2.2.2)
  let getR (u : AllWords n m) : Fin (n + m + 1) :=
    Classical.choose (existsUnique_rot_valid (fun i => (u.1 i).val) (hfull u))
  have hgetR_valid (u : AllWords n m) :
      IsValid (rot (getR u) (fun i => (u.1 i).val)) :=
    (Classical.choose_spec (existsUnique_rot_valid (fun i => (u.1 i).val) (hfull u))).1
  have hgetR_uniq (u : AllWords n m) (r : Fin (n + m + 1))
      (hr : IsValid (rot r (fun i => (u.1 i).val))) : r = getR u :=
    (Classical.choose_spec (existsUnique_rot_valid (fun i => (u.1 i).val) (hfull u))).2 r hr
  let e : ValidWords n m × Fin (n + m + 1) ≃ AllWords n m :=
    { toFun := fun ⟨w, r⟩ => ⟨rot (-r) w.1.1, isWord_rot (-r) w.1.2⟩
      invFun := fun u =>
        (⟨⟨rot (getR u) u.1, isWord_rot (getR u) u.2⟩, hgetR_valid u⟩, getR u)
      left_inv := by
        rintro ⟨w, r⟩
        have hu_rot : rot r (fun i => (rot (-r) w.1.1 i).val) = fun i => (w.1.1 i).val := by
          funext i
          simp [rot]
        have hr_eq : r = getR ⟨rot (-r) w.1.1, isWord_rot (-r) w.1.2⟩ := by
          apply hgetR_uniq
          rw [hu_rot]
          exact w.2
        apply Prod.ext
        · apply Subtype.ext
          apply Subtype.ext
          dsimp only
          rw [← hr_eq]
          funext i
          simp [rot]
        · exact hr_eq.symm
      right_inv := by
        intro u
        apply Subtype.ext
        dsimp only
        funext i
        simp [rot] }
  have hcard_mul : Fintype.card (ValidWords n m) * (n + m + 1) =
      (n + m + 1).choose m * (n - 1).choose (m - 1) := by
    have h1 := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_fin, card_allWords hm hmn] at h1
    exact h1
  have hbinom : (n + m + 1) * (n + m).choose (m - 1) = (n + m + 1).choose m * m := by
    have h := Nat.add_one_mul_choose_eq (n + m) (m - 1)
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1] at h
    exact h
  have hmul : Fintype.card (ValidWords n m) * m =
      (n - 1).choose (m - 1) * (n + m).choose (m - 1) := by
    have h1 : (n + m + 1) * (Fintype.card (ValidWords n m) * m) =
        (n + m + 1) * ((n - 1).choose (m - 1) * (n + m).choose (m - 1)) := by
      calc
        (n + m + 1) * (Fintype.card (ValidWords n m) * m)
            = (Fintype.card (ValidWords n m) * (n + m + 1)) * m := by ring
        _ = ((n + m + 1).choose m * (n - 1).choose (m - 1)) * m := by rw [hcard_mul]
        _ = (n - 1).choose (m - 1) * ((n + m + 1).choose m * m) := by ring
        _ = (n - 1).choose (m - 1) * ((n + m + 1) * (n + m).choose (m - 1)) := by rw [← hbinom]
        _ = (n + m + 1) * ((n - 1).choose (m - 1) * (n + m).choose (m - 1)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1
  have hdiv : (n - 1).choose (m - 1) * (n + m).choose (m - 1) / m =
      Fintype.card (ValidWords n m) := by
    rw [← hmul, Nat.mul_div_cancel _ (by omega)]
  have hpos1 : 0 < (n - 1).choose (m - 1) := Nat.choose_pos (by omega)
  have hpos2 : 0 < (n + m).choose (m - 1) := Nat.choose_pos (by omega)
  have hpos : 0 < Fintype.card (ValidWords n m) := by
    have hprod : 0 < Fintype.card (ValidWords n m) * m := by
      rw [hmul]; exact Nat.mul_pos hpos1 hpos2
    exact Nat.pos_of_mul_pos_right hprod
  rw [hdiv]
  omega

/-! ### Part 4: Subtree end indices, leaf counts, intervals, and chords -/

private lemma exists_endIdx {L : ℕ} (v : Fin L → ℕ) (hval : IsValid v)
    (hfull : prefSum v L = -1) (i : Fin L) :
    ∃ e : ℕ, i.val < e ∧ e ≤ L ∧ prefSum v e = prefSum v i.val - 1 ∧
      ∀ t, i.val ≤ t → t < e → prefSum v i.val ≤ prefSum v t := by
  let T : Finset ℕ := (Finset.Ioc i.val L).filter (fun t => prefSum v t < prefSum v i.val)
  have hT : T.Nonempty := by
    refine ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨i.isLt, le_refl L⟩, ?_⟩⟩
    have h0 := hval i.val i.isLt
    omega
  let e : ℕ := T.min' hT
  have he_mem : e ∈ T := Finset.min'_mem T hT
  have he_ioc : i.val < e ∧ e ≤ L := Finset.mem_Ioc.mp (Finset.mem_filter.mp he_mem).1
  have he_lt : prefSum v e < prefSum v i.val := (Finset.mem_filter.mp he_mem).2
  have hmin : ∀ t, i.val ≤ t → t < e → prefSum v i.val ≤ prefSum v t := by
    intro t ht1 ht2
    by_cases heq : t = i.val
    · subst heq; exact le_refl _
    · by_contra hlt
      push Not at hlt
      have hmem : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hlt⟩
      exact not_lt_of_ge (Finset.min'_le T t hmem) ht2
  have he_eq : prefSum v e = prefSum v i.val - 1 := by
    have hprev := hmin (e - 1) (by omega) (by omega)
    have hstep := prefSum_succ v (j := e - 1) (by omega)
    have he1 : e - 1 + 1 = e := by omega
    rw [he1] at hstep
    omega
  exact ⟨e, he_ioc.1, he_ioc.2, he_eq, hmin⟩

private lemma endIdx_unique {L : ℕ} (v : Fin L → ℕ) (i : Fin L) {e₁ e₂ : ℕ}
    (h1 : i.val < e₁ ∧ prefSum v e₁ = prefSum v i.val - 1 ∧
      ∀ t, i.val ≤ t → t < e₁ → prefSum v i.val ≤ prefSum v t)
    (h2 : i.val < e₂ ∧ prefSum v e₂ = prefSum v i.val - 1 ∧
      ∀ t, i.val ≤ t → t < e₂ → prefSum v i.val ≤ prefSum v t) : e₁ = e₂ := by
  rcases lt_trichotomy e₁ e₂ with hlt | heq | hgt
  · have := h2.2.2 e₁ (le_of_lt h1.1) hlt
    omega
  · exact heq
  · have := h1.2.2 e₂ (le_of_lt h2.1) hgt
    omega

noncomputable def endIdx {n m : ℕ} (w : ValidWords n m) (i : Fin (n + m + 1)) : ℕ :=
  Classical.choose (exists_endIdx (fun j => (w.1.1 j).val) w.2
    (prefSum_full_of_sum _ (by omega) (by simpa using w.1.2.2.2)) i)

private lemma endIdx_spec {n m : ℕ} (w : ValidWords n m) (i : Fin (n + m + 1)) :
    i.val < endIdx w i ∧ endIdx w i ≤ n + m + 1 ∧
    prefSum (fun j => (w.1.1 j).val) (endIdx w i) =
      prefSum (fun j => (w.1.1 j).val) i.val - 1 ∧
    ∀ t, i.val ≤ t → t < endIdx w i →
      prefSum (fun j => (w.1.1 j).val) i.val ≤ prefSum (fun j => (w.1.1 j).val) t :=
  Classical.choose_spec (exists_endIdx (fun j => (w.1.1 j).val) w.2
    (prefSum_full_of_sum _ (by omega) (by simpa using w.1.2.2.2)) i)

private lemma endIdx_zero {n m : ℕ} (w : ValidWords n m) :
    endIdx w 0 = n + m + 1 := by
  have hs := endIdx_spec w 0
  have hfull := prefSum_full_of_sum (fun j => (w.1.1 j).val) (by omega) (by simpa using w.1.2.2.2)
  apply endIdx_unique (fun j => (w.1.1 j).val) 0 ⟨hs.1, hs.2.2.1, hs.2.2.2⟩
  refine ⟨by omega, ?_, fun t _ ht => ?_⟩
  · simp [prefSum_zero, hfull]
  · simpa [prefSum_zero] using w.2 t ht

private lemma endIdx_of_zero {n m : ℕ} (w : ValidWords n m) (i : Fin (n + m + 1))
    (h0 : (w.1.1 i).val = 0) : endIdx w i = i.val + 1 := by
  have hs := endIdx_spec w i
  apply endIdx_unique (fun j => (w.1.1 j).val) i ⟨hs.1, hs.2.2.1, hs.2.2.2⟩
  refine ⟨by omega, ?_, fun t ht1 ht2 => ?_⟩
  · rw [prefSum_succ (fun j => (w.1.1 j).val) i.isLt]
    simp only [Fin.eta, h0, Nat.cast_zero]
    ring
  · have : t = i.val := by omega
    subst this; exact le_refl _

private lemma endIdx_nested {n m : ℕ} (w : ValidWords n m) {i₁ i₂ : Fin (n + m + 1)}
    (h12 : i₁ < i₂) (hlt : i₂.val < endIdx w i₁) : endIdx w i₂ ≤ endIdx w i₁ := by
  by_contra hgt
  push Not at hgt
  have hs1 := endIdx_spec w i₁
  have hs2 := endIdx_spec w i₂
  have ha := hs1.2.2.2 i₂.val (le_of_lt h12) hlt
  have hb := hs2.2.2.2 (endIdx w i₁) (le_of_lt hlt) hgt
  omega

def leafCount {L : ℕ} (v : Fin L → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin L => i.val < j ∧ v i = 0)).card

private lemma leafCount_zero {L : ℕ} (v : Fin L → ℕ) : leafCount v 0 = 0 := by
  simp [leafCount]

private lemma leafCount_mono {L : ℕ} (v : Fin L → ℕ) {a b : ℕ} (hab : a ≤ b) :
    leafCount v a ≤ leafCount v b := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨by omega, hi.2⟩

private lemma leafCount_full {n m : ℕ} (w : ValidWords n m) :
    leafCount (fun j => (w.1.1 j).val) (n + m + 1) = n + 1 := by
  unfold leafCount
  have h1 : (Finset.univ.filter (fun i : Fin (n + m + 1) => i.val < n + m + 1 ∧ (w.1.1 i).val = 0)) =
      Finset.univ.filter (fun i : Fin (n + m + 1) => (w.1.1 i).val = 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.isLt]
  rw [h1]
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin (n + m + 1) => (w.1.1 i).val = 0))
      (Finset.univ.filter (fun i : Fin (n + m + 1) => 2 ≤ (w.1.1 i).val)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega
  have hunion : (Finset.univ.filter (fun i : Fin (n + m + 1) => (w.1.1 i).val = 0)) ∪
      (Finset.univ.filter (fun i : Fin (n + m + 1) => 2 ≤ (w.1.1 i).val)) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact w.1.2.1 i
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, w.1.2.2.1] at hcard
  omega

private lemma leafCount_endIdx_eq {n m : ℕ} (w : ValidWords n m) (i : Fin (n + m + 1)) :
    leafCount (fun j => (w.1.1 j).val) (endIdx w i) =
      leafCount (fun j => (w.1.1 j).val) i.val + 1 +
      ∑ t ∈ Finset.univ.filter (fun t : Fin (n + m + 1) =>
        i.val ≤ t.val ∧ t.val < endIdx w i ∧ 2 ≤ (w.1.1 t).val), ((w.1.1 t).val - 1) := by
  let v := fun j : Fin (n + m + 1) => (w.1.1 j).val
  have hs := endIdx_spec w i
  let A := Finset.univ.filter (fun t : Fin (n + m + 1) => i.val ≤ t.val ∧ t.val < endIdx w i ∧ 2 ≤ v t)
  let B := Finset.univ.filter (fun t : Fin (n + m + 1) => i.val ≤ t.val ∧ t.val < endIdx w i ∧ v t = 0)
  have hdiff : prefSum v (endIdx w i) - prefSum v i.val =
      (∑ t ∈ A, ((v t - 1 : ℕ) : ℤ)) - (B.card : ℤ) := by
    unfold prefSum
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∑ t : Fin (n + m + 1),
        ((if t.val < endIdx w i then ((v t : ℤ) - 1) else 0) -
         (if t.val < i.val then ((v t : ℤ) - 1) else 0)) =
        ∑ t ∈ A ∪ B, ((v t : ℤ) - 1) := by
      have hterm : ∀ t : Fin (n + m + 1),
          (if t.val < endIdx w i then ((v t : ℤ) - 1) else 0) -
          (if t.val < i.val then ((v t : ℤ) - 1) else 0) =
          if t ∈ A ∪ B then ((v t : ℤ) - 1) else 0 := by
        intro t
        have hmem : t ∈ A ∪ B ↔ i.val ≤ t.val ∧ t.val < endIdx w i := by
          simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            rcases w.1.2.1 t with h0 | h2'
            · exact Or.inr ⟨h1, h2, h0⟩
            · exact Or.inl ⟨h1, h2, h2'⟩
        by_cases h1 : t.val < i.val
        · have h2 : t.val < endIdx w i := by omega
          have h3 : t ∉ A ∪ B := by rw [hmem]; omega
          simp [h1, h2, h3]
        · by_cases h2 : t.val < endIdx w i
          · have h3 : t ∈ A ∪ B := hmem.mpr ⟨by omega, h2⟩
            simp [h1, h2, h3]
          · have h3 : t ∉ A ∪ B := by rw [hmem]; omega
            simp [h1, h2, h3]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsplit]
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro t htA htB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at htA htB
      omega
    rw [Finset.sum_union hdisj]
    have hA : ∑ t ∈ A, ((v t : ℤ) - 1) = ∑ t ∈ A, ((v t - 1 : ℕ) : ℤ) := by
      apply Finset.sum_congr rfl
      intro t ht
      have h2 : 2 ≤ v t := (Finset.mem_filter.mp ht).2.2.2
      omega
    have hB : ∑ t ∈ B, ((v t : ℤ) - 1) = -(B.card : ℤ) := by
      have : ∑ t ∈ B, ((v t : ℤ) - 1) = ∑ _t ∈ B, (-1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro t ht
        have h0 : v t = 0 := (Finset.mem_filter.mp ht).2.2.2
        simp [h0]
      rw [this, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hA, hB]
    ring
  have hBcard : leafCount v (endIdx w i) = leafCount v i.val + B.card := by
    unfold leafCount
    have hdisj : Disjoint
        (Finset.univ.filter (fun t : Fin (n + m + 1) => t.val < i.val ∧ v t = 0)) B := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
      omega
    have hunion : (Finset.univ.filter (fun t : Fin (n + m + 1) => t.val < i.val ∧ v t = 0)) ∪ B =
        Finset.univ.filter (fun t : Fin (n + m + 1) => t.val < endIdx w i ∧ v t = 0) := by
      ext t
      simp only [B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have := hs.1
      omega
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hpref : prefSum v (endIdx w i) - prefSum v i.val = -1 := by
    have h := hs.2.2.1
    change prefSum v (endIdx w i) = prefSum v i.val - 1 at h
    omega
  rw [hpref] at hdiff
  have hBval : (B.card : ℤ) = 1 + ((∑ t ∈ A, (v t - 1) : ℕ) : ℤ) := by
    push_cast at hdiff ⊢
    linarith
  have hBnat : B.card = 1 + ∑ t ∈ A, (v t - 1) := by exact_mod_cast hBval
  change leafCount v (endIdx w i) = leafCount v i.val + 1 + ∑ t ∈ A, (v t - 1)
  omega

private lemma leafCount_lt_endIdx {n m : ℕ} (w : ValidWords n m) (i : Fin (n + m + 1)) :
    leafCount (fun j => (w.1.1 j).val) i.val < leafCount (fun j => (w.1.1 j).val) (endIdx w i) := by
  rw [leafCount_endIdx_eq]
  omega

private lemma leafCount_add_two_le_endIdx {n m : ℕ} (w : ValidWords n m) (i : Fin (n + m + 1))
    (hi : 2 ≤ (w.1.1 i).val) :
    leafCount (fun j => (w.1.1 j).val) i.val + 2 ≤ leafCount (fun j => (w.1.1 j).val) (endIdx w i) := by
  rw [leafCount_endIdx_eq]
  have hs := endIdx_spec w i
  have hmem : i ∈ Finset.univ.filter (fun t : Fin (n + m + 1) =>
      i.val ≤ t.val ∧ t.val < endIdx w i ∧ 2 ≤ (w.1.1 t).val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_refl _, hs.1, hi⟩
  have hle : (w.1.1 i).val - 1 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin (n + m + 1) =>
      i.val ≤ t.val ∧ t.val < endIdx w i ∧ 2 ≤ (w.1.1 t).val), ((w.1.1 t).val - 1) :=
    Finset.single_le_sum (f := fun t : Fin (n + m + 1) => (w.1.1 t).val - 1)
      (fun _ _ => Nat.zero_le _) hmem
  omega

private lemma leafCount_span_strict_nested {n m : ℕ} (w : ValidWords n m)
    {i₁ i₂ : Fin (n + m + 1)} (h12 : i₁ < i₂) (hlt : i₂.val < endIdx w i₁) :
    leafCount (fun j => (w.1.1 j).val) (endIdx w i₂) - leafCount (fun j => (w.1.1 j).val) i₂.val <
    leafCount (fun j => (w.1.1 j).val) (endIdx w i₁) - leafCount (fun j => (w.1.1 j).val) i₁.val := by
  have hi1 : 2 ≤ (w.1.1 i₁).val := by
    rcases w.1.2.1 i₁ with h0 | h2
    · have := endIdx_of_zero w i₁ h0
      have : i₁.val < i₂.val := h12
      omega
    · exact h2
  have hnest := endIdx_nested w h12 hlt
  let A₁ := Finset.univ.filter (fun t : Fin (n + m + 1) =>
    i₁.val ≤ t.val ∧ t.val < endIdx w i₁ ∧ 2 ≤ (w.1.1 t).val)
  let A₂ := Finset.univ.filter (fun t : Fin (n + m + 1) =>
    i₂.val ≤ t.val ∧ t.val < endIdx w i₂ ∧ 2 ≤ (w.1.1 t).val)
  have hsub : A₂ ⊆ A₁.erase i₁ := by
    intro t ht
    simp only [A₁, A₂, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    have hlt12 : i₁.val < i₂.val := h12
    refine ⟨fun heq => by subst heq; omega, by omega, by omega, ht.2.2⟩
  have hmem1 : i₁ ∈ A₁ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, le_refl _, (endIdx_spec w i₁).1, hi1⟩
  have hsum_le : ∑ t ∈ A₂, ((w.1.1 t).val - 1) ≤ ∑ t ∈ A₁.erase i₁, ((w.1.1 t).val - 1) :=
    Finset.sum_le_sum_of_subset hsub
  have hadd := Finset.add_sum_erase A₁ (fun t => (w.1.1 t).val - 1) hmem1
  have heq1 : leafCount (fun j => (w.1.1 j).val) (endIdx w i₁) =
      leafCount (fun j => (w.1.1 j).val) i₁.val + 1 + ∑ t ∈ A₁, ((w.1.1 t).val - 1) :=
    leafCount_endIdx_eq w i₁
  have heq2 : leafCount (fun j => (w.1.1 j).val) (endIdx w i₂) =
      leafCount (fun j => (w.1.1 j).val) i₂.val + 1 + ∑ t ∈ A₂, ((w.1.1 t).val - 1) :=
    leafCount_endIdx_eq w i₂
  omega

private lemma val_zero_ge_two {n m : ℕ} (hm : 1 ≤ m) (w : ValidWords n m) :
    2 ≤ (w.1.1 0).val := by
  have h1 : 0 ≤ prefSum (fun j => (w.1.1 j).val) 1 := w.2 1 (by omega)
  have hstep := prefSum_succ (fun j => (w.1.1 j).val) (j := 0) (by omega)
  rw [prefSum_zero] at hstep
  have h0 : (⟨0, by omega⟩ : Fin (n + m + 1)) = 0 := rfl
  rw [h0] at hstep
  rcases w.1.2.1 0 with hz | h2
  · simp only [Nat.zero_add, hz, Nat.cast_zero] at hstep
    omega
  · exact h2

noncomputable def intervalOf {n m : ℕ} (w : ValidWords n m) (i : Fin (n + m + 1)) : ℕ × ℕ :=
  (leafCount (fun j => (w.1.1 j).val) i.val, leafCount (fun j => (w.1.1 j).val) (endIdx w i))

noncomputable def intervalLex {n m : ℕ} (w : ValidWords n m) (i : Fin (n + m + 1)) : ℕ ×ₗ ℕᵒᵈ :=
  toLex (leafCount (fun j => (w.1.1 j).val) i.val,
    OrderDual.toDual (leafCount (fun j => (w.1.1 j).val) (endIdx w i)))

private lemma intervalLex_strictMono {n m : ℕ} (w : ValidWords n m) :
    StrictMono (intervalLex w) := by
  intro i₁ i₂ h12
  unfold intervalLex
  rw [Prod.Lex.lt_iff]
  simp only [ofLex_toLex]
  by_cases hlt : i₂.val < endIdx w i₁
  · have hle : leafCount (fun j => (w.1.1 j).val) i₁.val ≤
        leafCount (fun j => (w.1.1 j).val) i₂.val :=
      leafCount_mono _ (le_of_lt h12)
    by_cases heq : leafCount (fun j => (w.1.1 j).val) i₁.val =
        leafCount (fun j => (w.1.1 j).val) i₂.val
    · right
      refine ⟨heq, ?_⟩
      change leafCount (fun j => (w.1.1 j).val) (endIdx w i₂) <
        leafCount (fun j => (w.1.1 j).val) (endIdx w i₁)
      have hspan := leafCount_span_strict_nested w h12 hlt
      omega
    · left; omega
  · left
    have h1 := leafCount_lt_endIdx w i₁
    have h2 := leafCount_mono (fun j => (w.1.1 j).val) (a := endIdx w i₁) (b := i₂.val) (by omega)
    omega

private lemma intervalOf_injective {n m : ℕ} (w : ValidWords n m) :
    Function.Injective (intervalOf w) := by
  intro i₁ i₂ h
  apply (intervalLex_strictMono w).injective
  unfold intervalLex
  have h1 : leafCount (fun j => (w.1.1 j).val) i₁.val =
      leafCount (fun j => (w.1.1 j).val) i₂.val := congrArg Prod.fst h
  have h2 : leafCount (fun j => (w.1.1 j).val) (endIdx w i₁) =
      leafCount (fun j => (w.1.1 j).val) (endIdx w i₂) := congrArg Prod.snd h
  rw [h1, h2]

noncomputable def chords {n m : ℕ} (w : ValidWords n m) : Finset (ℕ × ℕ) :=
  (Finset.univ.filter (fun i : Fin (n + m + 1) => 0 < i.val ∧ 2 ≤ (w.1.1 i).val)).image (intervalOf w)

private lemma card_chords {n m : ℕ} (hm : 1 ≤ m) (w : ValidWords n m) :
    (chords w).card = m - 1 := by
  unfold chords
  rw [Finset.card_image_of_injective _ (intervalOf_injective w)]
  have h0 : (0 : Fin (n + m + 1)) ∈ Finset.univ.filter (fun i : Fin (n + m + 1) => 2 ≤ (w.1.1 i).val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, val_zero_ge_two hm w⟩
  have heq : Finset.univ.filter (fun i : Fin (n + m + 1) => 0 < i.val ∧ 2 ≤ (w.1.1 i).val) =
      (Finset.univ.filter (fun i : Fin (n + m + 1) => 2 ≤ (w.1.1 i).val)).erase 0 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hp, h2⟩
      exact ⟨fun h => by subst h; simp only [Fin.val_zero] at hp; omega, h2⟩
    · rintro ⟨hne, h2⟩
      exact ⟨Nat.pos_of_ne_zero (fun h => hne (Fin.ext h)), h2⟩
  rw [heq, Finset.card_erase_of_mem h0, w.1.2.2.1]

private lemma mem_chords_bounds {n m : ℕ} (w : ValidWords n m) {p : ℕ × ℕ} (hp : p ∈ chords w) :
    p.1 + 2 ≤ p.2 ∧ p.2 ≤ n + 1 ∧ ¬ (p.1 = 0 ∧ p.2 = n + 1) := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold intervalOf
  have h1 := leafCount_add_two_le_endIdx w i hi.2
  have h2 : leafCount (fun j => (w.1.1 j).val) (endIdx w i) ≤ n + 1 := by
    rw [← leafCount_full w]
    exact leafCount_mono _ (endIdx_spec w i).2.1
  have h3 : ¬ (leafCount (fun j => (w.1.1 j).val) i.val = 0 ∧
      leafCount (fun j => (w.1.1 j).val) (endIdx w i) = n + 1) := by
    have hspan := leafCount_span_strict_nested w (i₁ := 0) (i₂ := i) hi.1 (by rw [endIdx_zero]; exact i.isLt)
    rw [endIdx_zero, leafCount_full, Fin.val_zero, leafCount_zero] at hspan
    omega
  exact ⟨h1, h2, h3⟩

private lemma chords_noncrossing {n m : ℕ} (w : ValidWords n m) {p q : ℕ × ℕ}
    (hp : p ∈ chords w) (hq : q ∈ chords w) :
    ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
  rintro ⟨h1, h2, h3⟩
  unfold intervalOf at h1 h2 h3
  dsimp only at h1 h2 h3
  have hij : i < j := by
    by_contra hle
    push Not at hle
    have := leafCount_mono (fun t => (w.1.1 t).val) hle
    omega
  by_cases hlt : j.val < endIdx w i
  · have hnest := endIdx_nested w hij hlt
    have := leafCount_mono (fun t => (w.1.1 t).val) hnest
    omega
  · have := leafCount_mono (fun t => (w.1.1 t).val) (a := endIdx w i) (b := j.val) (by omega)
    omega

private lemma strictMono_eq_of_image_eq {L : ℕ} {α : Type*} [LinearOrder α]
    {f g : Fin L → α} (hf : StrictMono f) (hg : StrictMono g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  funext i
  have hcard : ∀ (h : Fin L → α), StrictMono h →
      ((Finset.univ.image h).filter (· < h i)).card = i.val := by
    intro h hh
    have heq : (Finset.univ.image h).filter (· < h i) =
        (Finset.univ.filter (· < i)).image h := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, hlt⟩
        exact ⟨j, hh.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨j, hlt, rfl⟩
        exact ⟨⟨j, rfl⟩, hh hlt⟩
    rw [heq, Finset.card_image_of_injective _ hh.injective]
    have hfin : (Finset.univ.filter (fun j : Fin L => j < i)).card = i.val := by
      have : Finset.univ.filter (fun j : Fin L => j < i) =
          (Finset.range i.val).attach.image (fun k => ⟨k.1, lt_trans (Finset.mem_range.mp k.2) i.isLt⟩) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists]
        constructor
        · intro hj
          exact ⟨j.val, Finset.mem_range.mpr hj, Fin.ext rfl⟩
        · rintro ⟨k, hk, rfl⟩
          exact Finset.mem_range.mp hk
      rw [this, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Subtype.ext (congrArg Fin.val hab)
    exact hfin
  have hcf := hcard f hf
  have hcg := hcard g hg
  rw [himg] at hcf
  rcases lt_trichotomy (f i) (g i) with hlt | heq | hgt
  · have hsub : (Finset.univ.image g).filter (· < f i) ⊂ (Finset.univ.image g).filter (· < g i) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨f i, Finset.mem_filter.mpr ⟨by rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i), hlt⟩,
          fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
      · intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans hx.2 hlt⟩
    have := Finset.card_lt_card hsub
    omega
  · exact heq
  · have hsub : (Finset.univ.image g).filter (· < g i) ⊂ (Finset.univ.image g).filter (· < f i) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨g i, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hgt⟩,
          fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
      · intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans hx.2 hgt⟩
    have := Finset.card_lt_card hsub
    omega

private lemma leafIntervals_eq {n m : ℕ} (w : ValidWords n m) :
    (Finset.univ.filter (fun i : Fin (n + m + 1) => (w.1.1 i).val = 0)).image (intervalOf w) =
      (Finset.range (n + 1)).image (fun l => (l, l + 1)) := by
  let Z := Finset.univ.filter (fun i : Fin (n + m + 1) => (w.1.1 i).val = 0)
  have hcardZ : Z.card = n + 1 := by
    have hf := leafCount_full w
    unfold leafCount at hf
    have heq : (Finset.univ.filter (fun i : Fin (n + m + 1) => i.val < n + m + 1 ∧ (w.1.1 i).val = 0)) = Z := by
      ext i
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, i.isLt]
    rw [heq] at hf
    exact hf
  have hsub : Z.image (intervalOf w) ⊆ (Finset.range (n + 1)).image (fun l => (l, l + 1)) := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have h0 : (w.1.1 i).val = 0 := (Finset.mem_filter.mp hi).2
    have hend : endIdx w i = i.val + 1 := endIdx_of_zero w i h0
    have hl : leafCount (fun j => (w.1.1 j).val) (i.val + 1) =
        leafCount (fun j => (w.1.1 j).val) i.val + 1 := by
      have heq := leafCount_endIdx_eq w i
      rw [hend] at heq
      have hempty : Finset.univ.filter (fun t : Fin (n + m + 1) =>
          i.val ≤ t.val ∧ t.val < i.val + 1 ∧ 2 ≤ (w.1.1 t).val) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2, h3⟩
        have ht : t = i := Fin.ext (by omega)
        subst ht; omega
      rw [hempty] at heq
      simpa using heq
    have hlt : leafCount (fun j => (w.1.1 j).val) i.val < n + 1 := by
      have hle : leafCount (fun j => (w.1.1 j).val) (i.val + 1) ≤ n + 1 := by
        rw [← leafCount_full w]
        exact leafCount_mono _ (by omega)
      omega
    refine Finset.mem_image.mpr ⟨leafCount (fun j => (w.1.1 j).val) i.val,
      Finset.mem_range.mpr hlt, ?_⟩
    simp [intervalOf, hend, hl]
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_image_of_injective _ (intervalOf_injective w), hcardZ]
  rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), Finset.card_range]

private lemma image_intervalOf_eq {n m : ℕ} (w : ValidWords n m) :
    Finset.univ.image (intervalOf w) =
      (Finset.range (n + 1)).image (fun l => (l, l + 1)) ∪ {(0, n + 1)} ∪ chords w := by
  rw [← leafIntervals_eq w]
  ext p
  simp only [chords, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    rcases w.1.2.1 i with h0 | h2
    · exact Or.inl (Or.inl ⟨i, h0, rfl⟩)
    · by_cases hi : i.val = 0
      · have hi0 : i = 0 := Fin.ext hi
        subst hi0
        left; right
        simp [intervalOf, leafCount_zero, endIdx_zero, leafCount_full]
      · right
        exact ⟨i, ⟨by omega, h2⟩, rfl⟩
  · rintro ((⟨i, _, rfl⟩ | rfl) | ⟨i, _, rfl⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨0, by simp [intervalOf, leafCount_zero, endIdx_zero, leafCount_full]⟩
    · exact ⟨i, rfl⟩

private lemma intervalOf_eq_of_chords_eq {n m : ℕ} {w₁ w₂ : ValidWords n m}
    (h : chords w₁ = chords w₂) : intervalOf w₁ = intervalOf w₂ := by
  have himg : Finset.univ.image (intervalOf w₁) = Finset.univ.image (intervalOf w₂) := by
    rw [image_intervalOf_eq w₁, image_intervalOf_eq w₂, h]
  have himgLex : Finset.univ.image (intervalLex w₁) = Finset.univ.image (intervalLex w₂) := by
    let φ : ℕ × ℕ → ℕ ×ₗ ℕᵒᵈ := fun p => toLex (p.1, OrderDual.toDual p.2)
    have h1 : Finset.univ.image (intervalLex w₁) = (Finset.univ.image (intervalOf w₁)).image φ := by
      rw [Finset.image_image]; rfl
    have h2 : Finset.univ.image (intervalLex w₂) = (Finset.univ.image (intervalOf w₂)).image φ := by
      rw [Finset.image_image]; rfl
    rw [h1, h2, himg]
  have hlex := strictMono_eq_of_image_eq (intervalLex_strictMono w₁) (intervalLex_strictMono w₂) himgLex
  funext i
  have hi := congrFun hlex i
  unfold intervalLex at hi
  unfold intervalOf
  have h1 : (ofLex (toLex (leafCount (fun j => (w₁.1.1 j).val) i.val,
      OrderDual.toDual (leafCount (fun j => (w₁.1.1 j).val) (endIdx w₁ i))))).1 =
      (ofLex (toLex (leafCount (fun j => (w₂.1.1 j).val) i.val,
      OrderDual.toDual (leafCount (fun j => (w₂.1.1 j).val) (endIdx w₂ i))))).1 :=
    congrArg (fun x => (ofLex x).1) hi
  have h2 : OrderDual.ofDual (ofLex (toLex (leafCount (fun j => (w₁.1.1 j).val) i.val,
      OrderDual.toDual (leafCount (fun j => (w₁.1.1 j).val) (endIdx w₁ i))))).2 =
      OrderDual.ofDual (ofLex (toLex (leafCount (fun j => (w₂.1.1 j).val) i.val,
      OrderDual.toDual (leafCount (fun j => (w₂.1.1 j).val) (endIdx w₂ i))))).2 :=
    congrArg (fun x => OrderDual.ofDual (ofLex x).2) hi
  exact Prod.ext h1 h2

private lemma subtree_mem_iff {n m : ℕ} (w : ValidWords n m) (i j : Fin (n + m + 1)) :
    (i.val ≤ j.val ∧ j.val < endIdx w i) ↔
      ((intervalOf w i).1 ≤ (intervalOf w j).1 ∧ (intervalOf w j).2 ≤ (intervalOf w i).2) := by
  unfold intervalOf
  dsimp only
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨leafCount_mono _ h1, ?_⟩
    by_cases heq : i = j
    · subst heq; exact le_refl _
    · have hij : i < j := lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr h1) heq
      exact leafCount_mono _ (endIdx_nested w hij h2)
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra hlt
      push Not at hlt
      have hlex := intervalLex_strictMono w hlt
      unfold intervalLex at hlex
      rw [Prod.Lex.lt_iff] at hlex
      simp only [ofLex_toLex] at hlex
      rcases hlex with hlt1 | ⟨_, hlt2⟩
      · omega
      · change leafCount (fun t => (w.1.1 t).val) (endIdx w i) <
          leafCount (fun t => (w.1.1 t).val) (endIdx w j) at hlt2
        omega
    · by_contra hge
      push Not at hge
      have hlt1 := leafCount_lt_endIdx w j
      have hle2 := leafCount_mono (fun t => (w.1.1 t).val) hge
      omega

private lemma endIdx_eq_of_intervalOf_eq {n m : ℕ} {w₁ w₂ : ValidWords n m}
    (h : intervalOf w₁ = intervalOf w₂) : ∀ i, endIdx w₁ i = endIdx w₂ i := by
  intro i
  have hiff : ∀ j : Fin (n + m + 1),
      (i.val ≤ j.val ∧ j.val < endIdx w₁ i) ↔ (i.val ≤ j.val ∧ j.val < endIdx w₂ i) := by
    intro j
    rw [subtree_mem_iff w₁ i j, subtree_mem_iff w₂ i j, h]
  rcases lt_trichotomy (endIdx w₁ i) (endIdx w₂ i) with hlt | heq | hgt
  · have hs1 := endIdx_spec w₁ i
    have hs2 := endIdx_spec w₂ i
    let j : Fin (n + m + 1) := ⟨endIdx w₁ i, by omega⟩
    have hj := (hiff j).mpr ⟨le_of_lt hs1.1, hlt⟩
    exact absurd hj.2 (lt_irrefl _)
  · exact heq
  · have hs1 := endIdx_spec w₁ i
    have hs2 := endIdx_spec w₂ i
    let j : Fin (n + m + 1) := ⟨endIdx w₂ i, by omega⟩
    have hj := (hiff j).mp ⟨le_of_lt hs2.1, hgt⟩
    exact absurd hj.2 (lt_irrefl _)

noncomputable def stepEnd {n m : ℕ} (w : ValidWords n m) (u : ℕ) : ℕ :=
  if h : u < n + m + 1 then endIdx w ⟨u, h⟩ else u

private lemma le_stepEnd {n m : ℕ} (w : ValidWords n m) (u : ℕ) : u ≤ stepEnd w u := by
  unfold stepEnd
  split_ifs with h
  · exact le_of_lt (endIdx_spec w ⟨u, h⟩).1
  · exact le_refl _

private lemma le_stepEnd_iterate {n m : ℕ} (w : ValidWords n m) (k u : ℕ) :
    u ≤ (stepEnd w)^[k] u := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ih (le_stepEnd w _)

private lemma stepEnd_iterate_spec {n m : ℕ} (w : ValidWords n m) (i : Fin (n + m + 1)) :
    ∀ k ≤ (w.1.1 i).val,
      (stepEnd w)^[k] (i.val + 1) ≤ n + m + 1 ∧
      prefSum (fun j => (w.1.1 j).val) ((stepEnd w)^[k] (i.val + 1)) =
        prefSum (fun j => (w.1.1 j).val) i.val + ((w.1.1 i).val : ℤ) - 1 - (k : ℤ) ∧
      ∀ t, i.val < t → t < (stepEnd w)^[k] (i.val + 1) →
        prefSum (fun j => (w.1.1 j).val) i.val ≤ prefSum (fun j => (w.1.1 j).val) t := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp only [Function.iterate_zero, id_eq]; have := i.isLt; omega, ?_,
      fun t ht1 ht2 => by simp at ht2; omega⟩
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, sub_zero]
    have hs := prefSum_succ (fun j => (w.1.1 j).val) i.isLt
    simp only [Fin.eta] at hs
    omega
  | succ k ih =>
    intro hk
    obtain ⟨hle, hpref, hmin⟩ := ih (by omega)
    let u := (stepEnd w)^[k] (i.val + 1)
    have hu_lt : u < n + m + 1 := by
      by_contra hge
      have hu_eq : u = n + m + 1 := by omega
      have hfull := prefSum_full_of_sum (fun j => (w.1.1 j).val) (by omega) (by simpa using w.1.2.2.2)
      have h0 : 0 ≤ prefSum (fun j => (w.1.1 j).val) i.val := w.2 i.val i.isLt
      change prefSum (fun j => (w.1.1 j).val) u = _ at hpref
      rw [hu_eq, hfull] at hpref
      omega
    have hstep : (stepEnd w)^[k + 1] (i.val + 1) = endIdx w ⟨u, hu_lt⟩ := by
      rw [Function.iterate_succ_apply']
      simp [stepEnd, u, hu_lt]
    rw [hstep]
    have hs := endIdx_spec w ⟨u, hu_lt⟩
    refine ⟨hs.2.1, ?_, fun t ht1 ht2 => ?_⟩
    · rw [hs.2.2.1]
      dsimp only
      change prefSum (fun j => (w.1.1 j).val) u = _ at hpref
      rw [hpref]
      push_cast
      ring
    · by_cases htu : t < u
      · exact hmin t ht1 htu
      · have h1 := hs.2.2.2 t (show (⟨u, hu_lt⟩ : Fin (n + m + 1)).val ≤ t by dsimp only; omega) ht2
        dsimp only at h1
        change prefSum (fun j => (w.1.1 j).val) u = _ at hpref
        rw [hpref] at h1
        omega

private lemma stepEnd_iterate_val_eq_endIdx {n m : ℕ} (w : ValidWords n m) (i : Fin (n + m + 1)) :
    (stepEnd w)^[(w.1.1 i).val] (i.val + 1) = endIdx w i := by
  obtain ⟨hle, hpref, hmin⟩ := stepEnd_iterate_spec w i (w.1.1 i).val (le_refl _)
  have hs := endIdx_spec w i
  have hlt : i.val < (stepEnd w)^[(w.1.1 i).val] (i.val + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_stepEnd_iterate w _ _)
  apply endIdx_unique (fun j => (w.1.1 j).val) i
  · refine ⟨hlt, by omega, fun t ht1 ht2 => ?_⟩
    by_cases heq : t = i.val
    · subst heq; exact le_refl _
    · exact hmin t (by omega) ht2
  · exact ⟨hs.1, hs.2.2.1, hs.2.2.2⟩

private lemma stepEnd_iterate_lt_of_lt {n m : ℕ} (w : ValidWords n m) (i : Fin (n + m + 1))
    {k₁ k₂ : ℕ} (h12 : k₁ < k₂) (hk2 : k₂ ≤ (w.1.1 i).val) :
    (stepEnd w)^[k₁] (i.val + 1) < (stepEnd w)^[k₂] (i.val + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, k₂ = k₁ + 1 + d := ⟨k₂ - k₁ - 1, by omega⟩
  have hstep1 : (stepEnd w)^[k₁] (i.val + 1) < (stepEnd w)^[k₁ + 1] (i.val + 1) := by
    obtain ⟨hle, hpref, _⟩ := stepEnd_iterate_spec w i k₁ (by omega)
    let u := (stepEnd w)^[k₁] (i.val + 1)
    have hu_lt : u < n + m + 1 := by
      by_contra hge
      have hu_eq : u = n + m + 1 := by omega
      have hfull := prefSum_full_of_sum (fun j => (w.1.1 j).val) (by omega) (by simpa using w.1.2.2.2)
      have h0 : 0 ≤ prefSum (fun j => (w.1.1 j).val) i.val := w.2 i.val i.isLt
      change prefSum (fun j => (w.1.1 j).val) u = _ at hpref
      rw [hu_eq, hfull] at hpref
      omega
    rw [Function.iterate_succ_apply']
    change u < stepEnd w u
    simp only [stepEnd, hu_lt, ↓reduceDIte]
    exact (endIdx_spec w ⟨u, hu_lt⟩).1
  have hle2 : (stepEnd w)^[k₁ + 1] (i.val + 1) ≤ (stepEnd w)^[k₁ + 1 + d] (i.val + 1) := by
    calc
      (stepEnd w)^[k₁ + 1] (i.val + 1)
          ≤ (stepEnd w)^[d] ((stepEnd w)^[k₁ + 1] (i.val + 1)) := le_stepEnd_iterate w d _
      _ = (stepEnd w)^[d + (k₁ + 1)] (i.val + 1) := (Function.iterate_add_apply _ _ _ _).symm
      _ = (stepEnd w)^[k₁ + 1 + d] (i.val + 1) := by rw [Nat.add_comm]
  exact lt_of_lt_of_le hstep1 hle2

private lemma chords_injective {n m : ℕ} : Function.Injective (@chords n m) := by
  intro w₁ w₂ h
  have hint := intervalOf_eq_of_chords_eq h
  have hend := endIdx_eq_of_intervalOf_eq hint
  have hstep : stepEnd w₁ = stepEnd w₂ := by
    funext u
    unfold stepEnd
    split_ifs with hu
    · exact hend ⟨u, hu⟩
    · rfl
  apply Subtype.ext
  apply Subtype.ext
  funext i
  apply Fin.ext
  rcases lt_trichotomy (w₁.1.1 i).val (w₂.1.1 i).val with hlt | heq | hgt
  · have h1 := stepEnd_iterate_lt_of_lt w₂ i hlt (le_refl _)
    rw [stepEnd_iterate_val_eq_endIdx w₂ i, ← hend i, ← stepEnd_iterate_val_eq_endIdx w₁ i, hstep] at h1
    exact absurd h1 (lt_irrefl _)
  · exact heq
  · have h1 := stepEnd_iterate_lt_of_lt w₁ i hgt (le_refl _)
    rw [stepEnd_iterate_val_eq_endIdx w₁ i, hend i, ← stepEnd_iterate_val_eq_endIdx w₂ i, ← hstep] at h1
    exact absurd h1 (lt_irrefl _)

/-! ### Part 5: Graph construction and verification of H1 -/

def isSpoke {n : ℕ} (x y : Fin (n + 3)) : Prop :=
  (x = 0 ∧ y ≠ 0) ∨ (y = 0 ∧ x ≠ 0)

def isRim {n : ℕ} (x y : Fin (n + 3)) : Prop :=
  (0 < x.val ∧ y.val = x.val + 1) ∨
  (0 < y.val ∧ x.val = y.val + 1) ∨
  (x.val = 1 ∧ y.val = n + 2) ∨
  (y.val = 1 ∧ x.val = n + 2)

def isChord {n m : ℕ} (w : ValidWords n m) (x y : Fin (n + 3)) : Prop :=
  0 < x.val ∧ 0 < y.val ∧ ((x.val - 1, y.val - 1) ∈ chords w ∨ (y.val - 1, x.val - 1) ∈ chords w)

noncomputable def graphOf {n m : ℕ} (hn : 1 ≤ n) (w : ValidWords n m) : SimpleGraph (Fin (n + 3)) where
  Adj x y := isSpoke x y ∨ isRim x y ∨ isChord w x y
  symm := ⟨fun x y h => by
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (h1 | h2 | h3 | h4) | ⟨h1, h2, h3 | h3⟩
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inl (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inl (Or.inl h2))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr h3))))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h4))))
    · exact Or.inr (Or.inr ⟨h2, h1, Or.inr h3⟩)
    · exact Or.inr (Or.inr ⟨h2, h1, Or.inl h3⟩)⟩
  loopless := ⟨fun x h => by
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨_, _, h3 | h3⟩
    · exact h2 h1
    · exact h2 h1
    · omega
    · omega
    · omega
    · omega
    · have := (mem_chords_bounds w h3).1; omega
    · have := (mem_chords_bounds w h3).1; omega⟩

private lemma graphOf_injective {n m : ℕ} (hn : 1 ≤ n) :
    Function.Injective (@graphOf n m hn) := by
  intro w₁ w₂ h
  apply chords_injective
  ext ⟨l, r⟩
  have hiff : ∀ w : ValidWords n m, (l, r) ∈ chords w ↔
      l + 2 ≤ r ∧ r ≤ n + 1 ∧ ¬ (l = 0 ∧ r = n + 1) ∧
      (graphOf hn w).Adj ⟨(l + 1) % (n + 3), Nat.mod_lt _ (by omega)⟩
        ⟨(r + 1) % (n + 3), Nat.mod_lt _ (by omega)⟩ := by
    intro w
    constructor
    · intro hm
      obtain ⟨h1, h2, h3⟩ := mem_chords_bounds w hm
      refine ⟨h1, h2, h3, Or.inr (Or.inr ?_)⟩
      have hl : (l + 1) % (n + 3) = l + 1 := Nat.mod_eq_of_lt (by omega)
      have hr : (r + 1) % (n + 3) = r + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨by dsimp only; omega, by dsimp only; omega, Or.inl ?_⟩
      simpa [hl, hr] using hm
    · rintro ⟨h1, h2, h3, hadj⟩
      have hl : (l + 1) % (n + 3) = l + 1 := Nat.mod_eq_of_lt (by omega)
      have hr : (r + 1) % (n + 3) = r + 1 := Nat.mod_eq_of_lt (by omega)
      rcases hadj with (⟨hx, _⟩ | ⟨hy, _⟩) | (⟨_, h4⟩ | ⟨_, h4⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩) | ⟨_, _, hc | hc⟩
      · have := congrArg Fin.val hx
        simp only [Fin.val_zero] at this; omega
      · have := congrArg Fin.val hy
        simp only [Fin.val_zero] at this; omega
      · dsimp only at h4; omega
      · dsimp only at h4; omega
      · dsimp only at h4 h5; omega
      · dsimp only at h4 h5; omega
      · dsimp only at hc; rw [hl, hr] at hc; simpa using hc
      · dsimp only at hc; rw [hl, hr] at hc
        have := (mem_chords_bounds w hc).1
        dsimp only at this
        omega
  rw [hiff w₁, hiff w₂, h]

private lemma graphOf_edge_ncard {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (w : ValidWords n m) :
    (graphOf (hm.trans hmn) w).edgeSet.ncard = 2 * n + 3 + m := by
  classical
  have hn : 1 ≤ n := hm.trans hmn
  let G := graphOf hn w
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  let spokeEdges : Finset (Sym2 (Fin (n + 3))) :=
    (Finset.univ.filter (fun a : Fin (n + 3) => a ≠ 0)).image (fun a => s(0, a))
  let rimEdges : Finset (Sym2 (Fin (n + 3))) :=
    (Finset.univ.filter (fun a : Fin (n + 3) => 0 < a.val ∧ a.val < n + 2)).image
      (fun a => s(a, ⟨(a.val + 1) % (n + 3), Nat.mod_lt _ (by omega)⟩)) ∪
    {s((1 : Fin (n + 3)), Fin.last (n + 2))}
  let chordEdges : Finset (Sym2 (Fin (n + 3))) :=
    (chords w).image (fun p =>
      s(⟨(p.1 + 1) % (n + 3), Nat.mod_lt _ (by omega)⟩,
        ⟨(p.2 + 1) % (n + 3), Nat.mod_lt _ (by omega)⟩))
  have h1val : (1 : Fin (n + 3)).val = 1 := by
    change 1 % (n + 3) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hlastval : (Fin.last (n + 2) : Fin (n + 3)).val = n + 2 := Fin.val_last _
  have hG_eq : G.edgeFinset = spokeEdges ∪ rimEdges ∪ chordEdges := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset]
      change (isSpoke x y ∨ isRim x y ∨ isChord w x y) ↔
        s(x, y) ∈ spokeEdges ∪ rimEdges ∪ chordEdges
      simp only [Finset.mem_union]
      have hsp : isSpoke x y ↔ s(x, y) ∈ spokeEdges := by
        simp only [spokeEdges, isSpoke, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Sym2.eq_iff]
        constructor
        · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩)
          · exact ⟨y, hy, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨x, hx, Or.inr ⟨rfl, rfl⟩⟩
        · rintro ⟨a, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, ha⟩
          · exact Or.inr ⟨rfl, ha⟩
      have hrm : isRim x y ↔ s(x, y) ∈ rimEdges := by
        simp only [rimEdges, isRim, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff]
        constructor
        · rintro (⟨hx, hxy⟩ | ⟨hy, hyx⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩)
          · left
            refine ⟨x, ⟨hx, by omega⟩, Or.inl ⟨rfl, Fin.ext ?_⟩⟩
            dsimp only
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · left
            refine ⟨y, ⟨hy, by omega⟩, Or.inr ⟨rfl, Fin.ext ?_⟩⟩
            dsimp only
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · right
            exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
          · right
            exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · rintro (⟨a, ⟨ha1, ha2⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | (⟨h1, h2⟩ | ⟨h1, h2⟩))
          · left
            have hx := congrArg Fin.val h1
            have hy := congrArg Fin.val h2
            dsimp only at hy
            rw [Nat.mod_eq_of_lt (by omega)] at hy
            exact ⟨by omega, by omega⟩
          · right; left
            have hx := congrArg Fin.val h1
            have hy := congrArg Fin.val h2
            dsimp only at hy
            rw [Nat.mod_eq_of_lt (by omega)] at hy
            exact ⟨by omega, by omega⟩
          · right; right; left
            have hx := congrArg Fin.val h1
            have hy := congrArg Fin.val h2
            exact ⟨by omega, by omega⟩
          · right; right; right
            have hx := congrArg Fin.val h1
            have hy := congrArg Fin.val h2
            exact ⟨by omega, by omega⟩
      have hch : isChord w x y ↔ s(x, y) ∈ chordEdges := by
        simp only [chordEdges, isChord, Finset.mem_image, Sym2.eq_iff]
        constructor
        · rintro ⟨hx, hy, hc | hc⟩
          · obtain ⟨_, h2, _⟩ := mem_chords_bounds w hc
            refine ⟨(x.val - 1, y.val - 1), hc, Or.inl ⟨Fin.ext ?_, Fin.ext ?_⟩⟩
            · dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
            · dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
          · obtain ⟨_, h2, _⟩ := mem_chords_bounds w hc
            refine ⟨(y.val - 1, x.val - 1), hc, Or.inr ⟨Fin.ext ?_, Fin.ext ?_⟩⟩
            · dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
            · dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rintro ⟨⟨l, r⟩, hm, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · obtain ⟨hb1, hb2, _⟩ := mem_chords_bounds w hm
            have hx := congrArg Fin.val h1
            have hy := congrArg Fin.val h2
            dsimp only at hx hy
            rw [Nat.mod_eq_of_lt (by omega)] at hx
            rw [Nat.mod_eq_of_lt (by omega)] at hy
            refine ⟨by omega, by omega, Or.inl ?_⟩
            have : (x.val - 1, y.val - 1) = (l, r) := Prod.ext (by omega) (by omega)
            rw [this]; exact hm
          · obtain ⟨hb1, hb2, _⟩ := mem_chords_bounds w hm
            have hx := congrArg Fin.val h1
            have hy := congrArg Fin.val h2
            dsimp only at hx hy
            rw [Nat.mod_eq_of_lt (by omega)] at hx
            rw [Nat.mod_eq_of_lt (by omega)] at hy
            refine ⟨by omega, by omega, Or.inr ?_⟩
            have : (y.val - 1, x.val - 1) = (l, r) := Prod.ext (by omega) (by omega)
            rw [this]; exact hm
      tauto
  have hdisj_sr : Disjoint spokeEdges rimEdges := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he1
    simp only [rimEdges, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff] at he2
    rcases he2 with ⟨b, ⟨hb1, hb2⟩, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | (⟨h1, _⟩ | ⟨h1, _⟩)
    · have := congrArg Fin.val h1; simp only [Fin.val_zero] at this; omega
    · have := congrArg Fin.val h2; simp only [Fin.val_zero] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    · have := congrArg Fin.val h1; simp only [Fin.val_zero, h1val] at this; omega
    · have := congrArg Fin.val h1; simp only [Fin.val_zero, hlastval] at this; omega
  have hdisj_sc : Disjoint spokeEdges chordEdges := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨⟨l, r⟩, hm, heq⟩ := Finset.mem_image.mp he2
    obtain ⟨hb1, hb2, _⟩ := mem_chords_bounds w hm
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · have := congrArg Fin.val h1; simp only [Fin.val_zero] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    · have := congrArg Fin.val h2; simp only [Fin.val_zero] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  have hdisj_rc : Disjoint rimEdges chordEdges := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨⟨l, r⟩, hm, rfl⟩ := Finset.mem_image.mp he2
    obtain ⟨hb1, hb2, hb3⟩ := mem_chords_bounds w hm
    simp only [rimEdges, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff] at he1
    rcases he1 with ⟨b, ⟨hb1', hb2'⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hx := congrArg Fin.val h1
      have hy := congrArg Fin.val h2
      dsimp only at hx hy
      rw [Nat.mod_eq_of_lt (by omega)] at hx hy
      rw [Nat.mod_eq_of_lt (by omega)] at hy
      omega
    · have hx := congrArg Fin.val h1
      have hy := congrArg Fin.val h2
      dsimp only at hx hy
      rw [Nat.mod_eq_of_lt (by omega)] at hx hy
      rw [Nat.mod_eq_of_lt (by omega)] at hy
      omega
    · have hx := congrArg Fin.val h1
      have hy := congrArg Fin.val h2
      dsimp only at hx hy
      rw [Nat.mod_eq_of_lt (by omega)] at hx hy
      exact hb3 ⟨by omega, by omega⟩
    · have hx := congrArg Fin.val h1
      have hy := congrArg Fin.val h2
      dsimp only at hx hy
      rw [Nat.mod_eq_of_lt (by omega)] at hx hy
      omega
  have hcard_s : spokeEdges.card = n + 2 := by
    unfold spokeEdges
    rw [Finset.card_image_of_injOn]
    · have : Finset.univ.filter (fun a : Fin (n + 3) => a ≠ 0) = Finset.univ.erase 0 := by
        ext a; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rw [Sym2.eq_iff] at hab
      rcases hab with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h.symm hb
  have hcard_r : rimEdges.card = n + 2 := by
    unfold rimEdges
    have hnotmem : s((1 : Fin (n + 3)), Fin.last (n + 2)) ∉
        (Finset.univ.filter (fun a : Fin (n + 3) => 0 < a.val ∧ a.val < n + 2)).image
          (fun a => s(a, ⟨(a.val + 1) % (n + 3), Nat.mod_lt _ (by omega)⟩)) := by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff]
      rintro ⟨a, ⟨ha1, ha2⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hx := congrArg Fin.val h1
        have hy := congrArg Fin.val h2
        dsimp only at hx hy
        rw [Nat.mod_eq_of_lt (by omega)] at hy
        omega
      · have hx := congrArg Fin.val h1
        have hy := congrArg Fin.val h2
        dsimp only at hx hy
        rw [Nat.mod_eq_of_lt (by omega)] at hy
        omega
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnotmem),
      Finset.card_singleton]
    rw [Finset.card_image_of_injOn]
    · have hfilt : (Finset.univ.filter (fun a : Fin (n + 3) => 0 < a.val ∧ a.val < n + 2)).card = n + 1 := by
        have heq : Finset.univ.filter (fun a : Fin (n + 3) => 0 < a.val ∧ a.val < n + 2) =
            (Finset.univ.erase (0 : Fin (n + 3))).erase (Fin.last (n + 2)) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨fun h => by subst h; rw [hlastval] at h2; omega,
                   fun h => by subst h; simp only [Fin.val_zero] at h1; omega⟩
          · rintro ⟨h1, h2⟩
            have h1' : a.val ≠ n + 2 := fun hv => h1 (Fin.ext (by omega))
            have h2' : a.val ≠ 0 := fun hv => h2 (Fin.ext hv)
            have := a.isLt
            omega
        rw [heq, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        · omega
        · exact Finset.mem_erase.mpr ⟨fun h => by
            have := congrArg Fin.val h
            simp only [Fin.val_zero, hlastval] at this; omega, Finset.mem_univ _⟩
      rw [hfilt]
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rw [Sym2.eq_iff] at hab
      rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · have hx := congrArg Fin.val h1
        have hy := congrArg Fin.val h2
        dsimp only at hx hy
        rw [Nat.mod_eq_of_lt (by omega)] at hx hy
        omega
  have hcard_c : chordEdges.card = m - 1 := by
    unfold chordEdges
    rw [Finset.card_image_of_injOn, card_chords hm w]
    rintro ⟨l₁, r₁⟩ hp ⟨l₂, r₂⟩ hq hab
    obtain ⟨hb1, hb2, _⟩ := mem_chords_bounds w hp
    obtain ⟨hc1, hc2, _⟩ := mem_chords_bounds w hq
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hx := congrArg Fin.val h1
      have hy := congrArg Fin.val h2
      dsimp only at hx hy
      rw [Nat.mod_eq_of_lt (by omega)] at hx hy
      rw [Nat.mod_eq_of_lt (by omega)] at hx hy
      exact Prod.ext (by omega) (by omega)
    · have hx := congrArg Fin.val h1
      have hy := congrArg Fin.val h2
      dsimp only at hx hy
      rw [Nat.mod_eq_of_lt (by omega)] at hx hy
      rw [Nat.mod_eq_of_lt (by omega)] at hx hy
      omega
  rw [hG_eq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_sc, hdisj_rc⟩),
    Finset.card_union_of_disjoint hdisj_sr, hcard_s, hcard_r, hcard_c]
  omega

private lemma graphOf_noncrossing {n m : ℕ} (hn : 1 ≤ n) (w : ValidWords n m)
    (a b c d : Fin (n + 3)) (ha : 0 < a.val) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hac : (graphOf hn w).Adj a c) : ¬ (graphOf hn w).Adj b d := by
  intro hbd
  have hval : a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧ d.val ≤ n + 2 :=
    ⟨hab, hbc, hcd, by omega⟩
  have hc1 : (a.val - 1, c.val - 1) ∈ chords w := by
    rcases hac with (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨h1, _⟩) | ⟨_, _, h1 | h1⟩
    · have := congrArg Fin.val h1; simp only [Fin.val_zero] at this; omega
    · have := congrArg Fin.val h1; simp only [Fin.val_zero] at this; omega
    · omega
    · omega
    · omega
    · omega
    · exact h1
    · have := (mem_chords_bounds w h1).1; dsimp only at this; omega
  have hc2 : (b.val - 1, d.val - 1) ∈ chords w := by
    rcases hbd with (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨_, h1⟩ | ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨_, h1⟩) | ⟨_, _, h1 | h1⟩
    · have := congrArg Fin.val h1; simp only [Fin.val_zero] at this; omega
    · have := congrArg Fin.val h1; simp only [Fin.val_zero] at this; omega
    · omega
    · omega
    · omega
    · omega
    · exact h1
    · have := (mem_chords_bounds w h1).1; dsimp only at this; omega
  exact chords_noncrossing w hc1 hc2 ⟨by omega, by omega, by omega⟩

end Mo458525H1

theorem OMA.solution : OMA.R_mo_458525_R2_H1_R1.H1 := by
  intro n m hm hmn
  have hn : 1 ≤ n := hm.trans hmn
  have hcard := Mo458525H1.card_validWords hm hmn
  let e : Fin (max 1 ((n - 1).choose (m - 1) * (n + m).choose (m - 1) / m)) ≃
      Mo458525H1.ValidWords n m :=
    (Fin.castOrderIso hcard.symm).toEquiv.trans (Fintype.equivFin (Mo458525H1.ValidWords n m)).symm
  refine ⟨⟨fun i => Mo458525H1.graphOf hn (e i),
    (Mo458525H1.graphOf_injective hn).comp e.injective⟩, fun i => ?_⟩
  refine ⟨Mo458525H1.graphOf_edge_ncard hm hmn (e i),
    fun a b ha hb => Or.inr (Or.inl (Or.inl ⟨ha, hb⟩)),
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨by change 1 % (n + 3) = 1; exact Nat.mod_eq_of_lt (by omega), Fin.val_last _⟩)))),
    fun a b c d ha hab hbc hcd hac =>
      Mo458525H1.graphOf_noncrossing hn (e i) a b c d ha hab hbc hcd hac,
    fun a ha => Or.inl (Or.inl ⟨rfl, ha⟩)⟩
