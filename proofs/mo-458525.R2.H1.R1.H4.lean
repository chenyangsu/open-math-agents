import OMAReductions.R_mo_458525_R2_H1_R1

-- Step mo-458525.R2.H1.R1.H4: hypothesis H4 of reduction mo-458525.R2.H1.R1
-- Credit: @chenyangsu

namespace OMA_mo_458525_R2_H1_R1_H4

private def cnext {m : ℕ} (hm : 0 < m) (x : Fin m) : Fin m :=
  if h : x.val + 1 < m then ⟨x.val + 1, h⟩ else ⟨0, hm⟩

private def cprev {m : ℕ} (hm : 0 < m) (x : Fin m) : Fin m :=
  if h : 0 < x.val then ⟨x.val - 1, by omega⟩ else ⟨m - 1, by omega⟩

private def isRim {m : ℕ} (hm : 0 < m) (u v : Fin m) : Prop :=
  v = cnext hm u ∨ u = cnext hm v

private lemma cprev_cnext {m : ℕ} (hm : 0 < m) (x : Fin m) :
    cprev hm (cnext hm x) = x := by
  unfold cprev cnext
  by_cases h : x.val + 1 < m
  · simp only [dif_pos h]
    rw [dif_pos (by omega)]
    apply Fin.ext; dsimp
  · simp only [dif_neg h]
    rw [dif_neg (by omega)]
    apply Fin.ext; dsimp; omega

private lemma cnext_cprev {m : ℕ} (hm : 0 < m) (x : Fin m) :
    cnext hm (cprev hm x) = x := by
  unfold cnext cprev
  by_cases h : 0 < x.val
  · simp only [dif_pos h]
    rw [dif_pos (by omega)]
    apply Fin.ext; dsimp; omega
  · simp only [dif_neg h]
    rw [dif_neg (by omega)]
    apply Fin.ext; dsimp; omega

private lemma isRim_symm {m : ℕ} (hm : 0 < m) {u v : Fin m} :
    isRim hm u v → isRim hm v u :=
  Or.symm

private lemma isRim_iff_cnext_or_cprev {m : ℕ} (hm : 0 < m) (u v : Fin m) :
    isRim hm u v ↔ v = cnext hm u ∨ v = cprev hm u := by
  unfold isRim
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      rw [h, cprev_cnext]
  · rintro (h | h)
    · exact Or.inl h
    · right
      rw [h, cnext_cprev]

private lemma cnext_iterate_val {m : ℕ} (hm : 0 < m) (u : Fin m) (k : ℕ) :
    ((cnext hm)^[k] u).val = (u.val + k) % m := by
  induction k with
  | zero =>
    simp [Nat.mod_eq_of_lt u.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set y := (cnext hm)^[k] u
    unfold cnext
    split_ifs with h
    · dsimp
      rw [ih] at h ⊢
      have h1 : (u.val + k) % m + 1 < m := h
      calc
        (u.val + k) % m + 1 = ((u.val + k) % m + 1) % m := (Nat.mod_eq_of_lt h1).symm
        _ = (u.val + k + 1) % m := Nat.mod_add_mod _ _ _
        _ = (u.val + (k + 1)) % m := by rw [Nat.add_assoc]
    · dsimp
      have hlt : (u.val + k) % m < m := Nat.mod_lt _ hm
      rw [ih] at h
      have heq : (u.val + k) % m + 1 = m := by omega
      symm
      calc
        (u.val + (k + 1)) % m = (u.val + k + 1) % m := by rw [Nat.add_assoc]
        _ = ((u.val + k) % m + 1) % m := (Nat.mod_add_mod _ _ _).symm
        _ = m % m := by rw [heq]
        _ = 0 := Nat.mod_self m

private lemma iterate_mem_compl_pair {m : ℕ} (hm : 3 ≤ m) (u : Fin m) (j : ℕ)
    (hj1 : 2 ≤ j) (hj2 : j < m) :
    (cnext (by omega) )^[j] u ∈ ({u, cnext (by omega) u} : Set (Fin m))ᶜ := by
  have hm0 : 0 < m := by omega
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor
  · intro h
    have hv := congrArg Fin.val h
    rw [cnext_iterate_val hm0 u j] at hv
    by_cases hlt : u.val + j < m
    · rw [Nat.mod_eq_of_lt hlt] at hv
      omega
    · have hlt2 : u.val + j - m < m := by omega
      have hmod : (u.val + j) % m = u.val + j - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
      rw [hmod] at hv
      omega
  · intro h
    have hv := congrArg Fin.val h
    rw [cnext_iterate_val hm0 u j] at hv
    have h1 : (cnext hm0 u).val = (u.val + 1) % m := by
      have := cnext_iterate_val hm0 u 1
      simpa using this
    rw [h1] at hv
    by_cases hlt1 : u.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt1] at hv
      by_cases hltj : u.val + j < m
      · rw [Nat.mod_eq_of_lt hltj] at hv
        omega
      · have hmod : (u.val + j) % m = u.val + j - m := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hv
        omega
    · have hu : u.val = m - 1 := by omega
      have hmod1 : (u.val + 1) % m = 0 := by
        rw [show u.val + 1 = m by omega, Nat.mod_self]
      have hmodj : (u.val + j) % m = j - 1 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hmod1, hmodj] at hv
      omega

private lemma exists_iterate_of_mem_compl_pair {m : ℕ} (hm : 3 ≤ m) (u w : Fin m)
    (hw : w ∈ ({u, cnext (by omega) u} : Set (Fin m))ᶜ) :
    ∃ j : ℕ, 2 ≤ j ∧ j < m ∧ (cnext (by omega))^[j] u = w := by
  have hm0 : 0 < m := by omega
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
  rcases hw with ⟨hwu, hwn⟩
  have h1 : (cnext hm0 u).val = (u.val + 1) % m := by
    have := cnext_iterate_val hm0 u 1
    simpa using this
  by_cases hle : u.val < w.val
  · refine ⟨w.val - u.val, ?_, by omega, ?_⟩
    · by_contra hlt
      have heq : w.val = u.val + 1 := by omega
      apply hwn
      ext
      rw [h1, ← heq, Nat.mod_eq_of_lt w.isLt]
    · ext
      rw [cnext_iterate_val hm0 u (w.val - u.val)]
      have : u.val + (w.val - u.val) = w.val := by omega
      rw [this, Nat.mod_eq_of_lt w.isLt]
  · have hlt : w.val < u.val := by
      have : w.val ≠ u.val := fun h => hwu (Fin.ext h)
      omega
    refine ⟨w.val + m - u.val, ?_, by omega, ?_⟩
    · by_contra hge
      have hu : u.val = m - 1 := by omega
      have hw0 : w.val = 0 := by omega
      apply hwn
      ext
      rw [h1, hw0, show u.val + 1 = m by omega, Nat.mod_self]
    · ext
      rw [cnext_iterate_val hm0 u (w.val + m - u.val)]
      have : u.val + (w.val + m - u.val) = w.val + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt w.isLt]

private lemma connected_of_isRim {m : ℕ} (hm : 3 ≤ m) (H : SimpleGraph (Fin m))
    (h_rim : ∀ x : Fin m, H.Adj x (cnext (by omega) x))
    {u v : Fin m} (hr : isRim (by omega) u v) :
    (H.induce ({u, v} : Set (Fin m))ᶜ).Connected := by
  have hm0 : 0 < m := by omega
  suffices hstep : ∀ a : Fin m,
      (H.induce ({a, cnext hm0 a} : Set (Fin m))ᶜ).Connected by
    rcases hr with rfl | rfl
    · exact hstep u
    · have hpair : ({cnext hm0 v, v} : Set (Fin m)) = {v, cnext hm0 v} := Set.pair_comm _ _
      rw [hpair]
      exact hstep v
  intro a
  let S : Set (Fin m) := ({a, cnext hm0 a} : Set (Fin m))ᶜ
  let w0 : S := ⟨(cnext hm0)^[2] a, iterate_mem_compl_pair hm a 2 (by omega) (by omega)⟩
  have hreach : ∀ d : ℕ, (hd : 2 + d < m) →
      (H.induce S).Reachable w0
        ⟨(cnext hm0)^[2 + d] a, iterate_mem_compl_pair hm a (2 + d) (by omega) hd⟩ := by
    intro d
    induction d with
    | zero =>
      intro _
      exact SimpleGraph.Reachable.refl w0
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have hadj : (H.induce S).Adj
          ⟨(cnext hm0)^[2 + d] a, iterate_mem_compl_pair hm a (2 + d) (by omega) (by omega)⟩
          ⟨(cnext hm0)^[2 + (d + 1)] a, iterate_mem_compl_pair hm a (2 + (d + 1)) (by omega) hd⟩ := by
        show H.Adj ((cnext hm0)^[2 + d] a) ((cnext hm0)^[2 + (d + 1)] a)
        rw [show 2 + (d + 1) = (2 + d) + 1 by omega, Function.iterate_succ_apply']
        exact h_rim _
      exact h1.trans hadj.reachable
  have hreach_all : ∀ w : S, (H.induce S).Reachable w0 w := by
    intro w
    obtain ⟨j, hj1, hj2, hjw⟩ := exists_iterate_of_mem_compl_pair hm a w.val w.property
    have h1 := hreach (j - 2) (by omega)
    have heq : (⟨(cnext hm0)^[2 + (j - 2)] a,
        iterate_mem_compl_pair hm a (2 + (j - 2)) (by omega) (by omega)⟩ : S) = w := by
      apply Subtype.ext
      dsimp only
      rw [show 2 + (j - 2) = j by omega]
      exact hjw
    rw [heq] at h1
    exact h1
  have : Nonempty S := ⟨w0⟩
  exact ⟨fun x y => (hreach_all x).symm.trans (hreach_all y)⟩

private lemma not_connected_of_chord_lt {m : ℕ} (hm : 3 ≤ m) (H : SimpleGraph (Fin m))
    (h_nc : ∀ a b c d : Fin m, a < b → b < c → c < d → H.Adj a c → ¬ H.Adj b d)
    {u v : Fin m} (huv : H.Adj u v) (hlt : u < v) (hnr : ¬ isRim (by omega) u v) :
    ¬ (H.induce ({u, v} : Set (Fin m))ᶜ).Connected := by
  have hm0 : 0 < m := by omega
  have hgap : u.val + 1 < v.val := by
    by_contra hge
    have heq : v.val = u.val + 1 := by
      have : u.val < v.val := hlt
      omega
    apply hnr
    left
    unfold cnext
    rw [dif_pos (by omega)]
    ext
    exact heq
  have hout : 0 < u.val ∨ v.val + 1 < m := by
    by_cases hu0 : 0 < u.val
    · exact Or.inl hu0
    · by_cases hvm : v.val + 1 < m
      · exact Or.inr hvm
      · exfalso
        have hu0' : u.val = 0 := by omega
        have hvm' : v.val + 1 = m := by omega
        apply hnr
        right
        unfold cnext
        rw [dif_neg (by omega)]
        ext
        exact hu0'
  let S : Set (Fin m) := ({u, v} : Set (Fin m))ᶜ
  let x : Fin m := ⟨u.val + 1, by omega⟩
  have hxS : x ∈ S := by
    simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor <;> intro h <;> have := congrArg Fin.val h <;> dsimp [x] at this <;> omega
  let y : Fin m := if h : 0 < u.val then ⟨0, hm0⟩ else ⟨v.val + 1, by omega⟩
  have hyOut : y < u ∨ v < y := by
    dsimp [y]
    split_ifs with h
    · left
      show (0 : ℕ) < u.val
      exact h
    · right
      show v.val < v.val + 1
      omega
  have hyS : y ∈ S := by
    simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    rcases hyOut with h | h
    · exact ⟨ne_of_lt h, ne_of_lt (lt_trans h hlt)⟩
    · exact ⟨ne_of_gt (lt_trans hlt h), ne_of_gt h⟩
  let inArc : S → Prop := fun w => u < w.val ∧ w.val < v
  have hedge : ∀ a b : S, (H.induce S).Adj a b → inArc a → inArc b := by
    intro a b hab ha
    by_contra hb
    have hb_ne : b.val ≠ u ∧ b.val ≠ v := by
      have hbm := b.property
      simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hbm
      exact hbm
    have hb_out : b.val < u ∨ v < b.val := by
      have h1 : b.val.val ≠ u.val := fun h => hb_ne.1 (Fin.ext h)
      have h2 : b.val.val ≠ v.val := fun h => hb_ne.2 (Fin.ext h)
      by_cases hbu : b.val.val < u.val
      · exact Or.inl hbu
      · right
        show v.val < b.val.val
        by_contra hle
        apply hb
        exact ⟨show u.val < b.val.val by omega, show b.val.val < v.val by omega⟩
    rcases hb_out with hbu | hvb
    · exact h_nc b.val u a.val v hbu ha.1 ha.2 hab.symm huv
    · exact h_nc u a.val v b.val ha.1 ha.2 hvb huv hab
  have hwalk : ∀ {a b : S}, (H.induce S).Walk a b → inArc a → inArc b := by
    intro a b p
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun ha => ih (hedge _ _ h ha)
  intro hconn
  obtain ⟨p⟩ := hconn.preconnected ⟨x, hxS⟩ ⟨y, hyS⟩
  have hxin : inArc ⟨x, hxS⟩ := ⟨show u.val < u.val + 1 by omega, show u.val + 1 < v.val by omega⟩
  have hyin : inArc ⟨y, hyS⟩ := hwalk p hxin
  rcases hyOut with h | h
  · exact lt_asymm h hyin.1
  · exact lt_asymm h hyin.2

private lemma not_connected_of_chord {m : ℕ} (hm : 3 ≤ m) (H : SimpleGraph (Fin m))
    (h_nc : ∀ a b c d : Fin m, a < b → b < c → c < d → H.Adj a c → ¬ H.Adj b d)
    {u v : Fin m} (huv : H.Adj u v) (hnr : ¬ isRim (by omega) u v) :
    ¬ (H.induce ({u, v} : Set (Fin m))ᶜ).Connected := by
  rcases lt_or_gt_of_ne huv.ne with hlt | hgt
  · exact not_connected_of_chord_lt hm H h_nc huv hlt hnr
  · have hpair : ({u, v} : Set (Fin m)) = {v, u} := Set.pair_comm u v
    rw [hpair]
    exact not_connected_of_chord_lt hm H h_nc huv.symm hgt (fun h => hnr (isRim_symm _ h))

private lemma connected_of_iso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (h : G₁.Connected) : G₂.Connected := by
  have hwalk : ∀ {a b : V}, G₁.Walk a b → G₂.Walk (e a) (e b) := by
    intro a b p
    induction p with
    | nil => exact SimpleGraph.Walk.nil
    | cons hadj _ ih => exact SimpleGraph.Walk.cons (e.map_rel_iff.mpr hadj) ih
  have : Nonempty W := ⟨e h.nonempty.some⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨p⟩ := h.preconnected (e.symm x) (e.symm y)
  have q := hwalk p
  rw [e.apply_symm_apply, e.apply_symm_apply] at q
  exact ⟨q⟩

private lemma iso_preserves_isRim {m : ℕ} (hm : 3 ≤ m) {H₁ H₂ : SimpleGraph (Fin m)}
    (h_rim₁ : ∀ x : Fin m, H₁.Adj x (cnext (by omega) x))
    (h_nc₂ : ∀ a b c d : Fin m, a < b → b < c → c < d → H₂.Adj a c → ¬ H₂.Adj b d)
    (ψ : H₁ ≃g H₂) :
    ∀ u v : Fin m, isRim (by omega) u v → isRim (by omega) (ψ u) (ψ v) := by
  have hm0 : 0 < m := by omega
  intro u v hr
  have h1adj : H₁.Adj u v := by
    rcases hr with rfl | rfl
    · exact h_rim₁ u
    · exact (h_rim₁ v).symm
  have h2adj : H₂.Adj (ψ u) (ψ v) := ψ.map_rel_iff.mpr h1adj
  have hconn₁ : (H₁.induce ({u, v} : Set (Fin m))ᶜ).Connected :=
    connected_of_isRim hm H₁ h_rim₁ hr
  let e : H₁.induce ({u, v} : Set (Fin m))ᶜ ≃g H₂.induce ({ψ u, ψ v} : Set (Fin m))ᶜ :=
    { toFun := fun w => ⟨ψ w.val, by
        have hw := w.property
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw ⊢
        exact ⟨fun h => hw.1 (ψ.injective h), fun h => hw.2 (ψ.injective h)⟩⟩
      invFun := fun w => ⟨ψ.symm w.val, by
        have hw := w.property
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw ⊢
        exact ⟨fun h => hw.1 ((ψ.apply_symm_apply w.val).symm.trans (congrArg ψ h)),
               fun h => hw.2 ((ψ.apply_symm_apply w.val).symm.trans (congrArg ψ h))⟩⟩
      left_inv := fun w => Subtype.ext (ψ.symm_apply_apply w.val)
      right_inv := fun w => Subtype.ext (ψ.apply_symm_apply w.val)
      map_rel_iff' := by
        intro a b
        exact ψ.map_rel_iff }
  have hconn₂ : (H₂.induce ({ψ u, ψ v} : Set (Fin m))ᶜ).Connected := connected_of_iso e hconn₁
  by_contra hnr
  exact not_connected_of_chord hm H₂ h_nc₂ h2adj hnr hconn₂

private def dihedralCode {m : ℕ} (hm : 3 ≤ m) (ψ : Fin m ≃ Fin m) : Fin m × Bool :=
  (ψ ⟨0, by omega⟩, decide (ψ ⟨1, by omega⟩ = cnext (by omega) (ψ ⟨0, by omega⟩)))

private lemma eq_of_isRim_preserving {m : ℕ} (hm : 3 ≤ m) (ψ : Fin m ≃ Fin m)
    (hψ : ∀ u v : Fin m, isRim (by omega) u v → isRim (by omega) (ψ u) (ψ v)) :
    ∀ k : Fin m,
      ψ k = if decide (ψ ⟨1, by omega⟩ = cnext (by omega) (ψ ⟨0, by omega⟩))
            then (cnext (by omega))^[k.val] (ψ ⟨0, by omega⟩)
            else (cprev (by omega))^[k.val] (ψ ⟨0, by omega⟩) := by
  have hm0 : 0 < m := by omega
  have hr01 : isRim hm0 ⟨0, hm0⟩ ⟨1, by omega⟩ := by
    left
    unfold cnext
    rw [dif_pos (by dsimp; omega)]
  have hψ01 := (isRim_iff_cnext_or_cprev hm0 _ _).mp (hψ _ _ hr01)
  have hstep : ∀ (k : ℕ) (hk : k < m),
      ψ ⟨k, hk⟩ = if decide (ψ ⟨1, by omega⟩ = cnext hm0 (ψ ⟨0, hm0⟩))
                  then (cnext hm0)^[k] (ψ ⟨0, hm0⟩)
                  else (cprev hm0)^[k] (ψ ⟨0, hm0⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      match k with
      | 0 =>
        split_ifs <;> rfl
      | 1 =>
        by_cases hdir : ψ ⟨1, by omega⟩ = cnext hm0 (ψ ⟨0, hm0⟩)
        · simp [hdir]
        · simp only [decide_eq_false hdir, Bool.false_eq_true, ↓reduceIte, Function.iterate_one]
          exact hψ01.resolve_left hdir
      | k' + 2 =>
        have ih0 := ih k' (by omega) (by omega)
        have ih1 := ih (k' + 1) (by omega) (by omega)
        have hr : isRim hm0 ⟨k' + 1, by omega⟩ ⟨k' + 2, hk⟩ := by
          left
          unfold cnext
          rw [dif_pos hk]
        have hnbr := (isRim_iff_cnext_or_cprev hm0 _ _).mp (hψ _ _ hr)
        by_cases hdir : ψ ⟨1, by omega⟩ = cnext hm0 (ψ ⟨0, hm0⟩)
        · simp only [decide_eq_true hdir, ↓reduceIte] at ih0 ih1 ⊢
          rcases hnbr with h1 | h2
          · rw [h1, ih1]
            exact (Function.iterate_succ_apply' (cnext hm0) (k' + 1) (ψ ⟨0, hm0⟩)).symm
          · exfalso
            rw [ih1, Function.iterate_succ_apply', cprev_cnext, ← ih0] at h2
            have hinj := ψ.injective h2
            have hval := congrArg Fin.val hinj
            dsimp at hval
            omega
        · simp only [decide_eq_false hdir, Bool.false_eq_true, ↓reduceIte] at ih0 ih1 ⊢
          rcases hnbr with h1 | h2
          · exfalso
            rw [ih1, Function.iterate_succ_apply', cnext_cprev, ← ih0] at h1
            have hinj := ψ.injective h1
            have hval := congrArg Fin.val hinj
            dsimp at hval
            omega
          · rw [h2, ih1]
            exact (Function.iterate_succ_apply' (cprev hm0) (k' + 1) (ψ ⟨0, hm0⟩)).symm
  intro k
  exact hstep k.val k.isLt

private def rimGraph {n : ℕ} (G : SimpleGraph (Fin (n + 3))) : SimpleGraph (Fin (n + 2)) :=
  G.comap Fin.succ

private lemma rimGraph_has_rim {n : ℕ} (G : SimpleGraph (Fin (n + 3)))
    (h_adj : ∀ a b : Fin (n + 3), 0 < a.val → b.val = a.val + 1 → G.Adj a b)
    (h_close : G.Adj 1 (Fin.last (n + 2))) :
    ∀ x : Fin (n + 2), (rimGraph G).Adj x (cnext (by omega) x) := by
  intro x
  show G.Adj x.succ (cnext (by omega) x).succ
  unfold cnext
  split_ifs with h
  · apply h_adj
    · simp
    · simp
  · have hx : x.succ = Fin.last (n + 2) := by
      ext
      simp only [Fin.val_succ, Fin.val_last]
      omega
    have h0 : (⟨0, by omega⟩ : Fin (n + 2)).succ = (1 : Fin (n + 3)) := by
      ext
      simp only [Fin.val_succ]
      change 1 = 1 % (n + 3)
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [hx, h0]
    exact h_close.symm

private lemma rimGraph_noncrossing {n : ℕ} (G : SimpleGraph (Fin (n + 3)))
    (h_nc : ∀ a b c d : Fin (n + 3), 0 < a.val → a < b → b < c → c < d →
      G.Adj a c → ¬ G.Adj b d) :
    ∀ a b c d : Fin (n + 2), a < b → b < c → c < d →
      (rimGraph G).Adj a c → ¬ (rimGraph G).Adj b d := by
  intro a b c d hab hbc hcd hac
  exact h_nc a.succ b.succ c.succ d.succ (by simp)
    (Fin.succ_lt_succ_iff.mpr hab)
    (Fin.succ_lt_succ_iff.mpr hbc)
    (Fin.succ_lt_succ_iff.mpr hcd) hac

private lemma iso_succ_ne_zero {n : ℕ} {G₁ G₂ : SimpleGraph (Fin (n + 3))}
    (σ : G₁ ≃g G₂) (h0 : σ 0 = 0) (k : Fin (n + 2)) : σ k.succ ≠ 0 := by
  intro h
  exact Fin.succ_ne_zero k (σ.injective (h.trans h0.symm))

private def restrictIso {n : ℕ} {G₁ G₂ : SimpleGraph (Fin (n + 3))}
    (σ : G₁ ≃g G₂) (h0 : σ 0 = 0) : rimGraph G₁ ≃g rimGraph G₂ where
  toFun k := (σ k.succ).pred (iso_succ_ne_zero σ h0 k)
  invFun k := (σ.symm k.succ).pred (by
    intro h
    have h1 : k.succ = 0 := by
      calc
        k.succ = σ (σ.symm k.succ) := (σ.apply_symm_apply _).symm
        _ = σ 0 := by rw [h]
        _ = 0 := h0
    exact Fin.succ_ne_zero k h1)
  left_inv k := by
    apply Fin.succ_injective
    rw [Fin.succ_pred, Fin.succ_pred, σ.symm_apply_apply]
  right_inv k := by
    apply Fin.succ_injective
    rw [Fin.succ_pred, Fin.succ_pred, σ.apply_symm_apply]
  map_rel_iff' := by
    intro a b
    change G₂.Adj ((σ a.succ).pred (iso_succ_ne_zero σ h0 a)).succ
      ((σ b.succ).pred (iso_succ_ne_zero σ h0 b)).succ ↔ G₁.Adj a.succ b.succ
    rw [Fin.succ_pred, Fin.succ_pred]
    exact σ.map_rel_iff

private lemma restrictIso_succ {n : ℕ} {G₁ G₂ : SimpleGraph (Fin (n + 3))}
    (σ : G₁ ≃g G₂) (h0 : σ 0 = 0) (k : Fin (n + 2)) :
    (restrictIso σ h0 k).succ = σ k.succ :=
  Fin.succ_pred (σ k.succ) (iso_succ_ne_zero σ h0 k)

private lemma neighborSet_ncard_le {n : ℕ} (G : SimpleGraph (Fin (n + 3))) (v : Fin (n + 3)) :
    (G.neighborSet v).ncard ≤ n + 2 := by
  have hsub : G.neighborSet v ⊆ ({v} : Set (Fin (n + 3)))ᶜ := by
    intro w hw
    exact hw.ne.symm
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  omega

private lemma universal_iff_ncard_eq {n : ℕ} (G : SimpleGraph (Fin (n + 3))) (v : Fin (n + 3)) :
    (∀ a : Fin (n + 3), a ≠ v → G.Adj v a) ↔ (G.neighborSet v).ncard = n + 2 := by
  have hcompl : (({v} : Set (Fin (n + 3)))ᶜ).ncard = n + 2 := by
    rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  constructor
  · intro huniv
    have heq : G.neighborSet v = ({v} : Set (Fin (n + 3)))ᶜ := by
      ext a
      exact ⟨fun h => h.ne.symm, fun h => huniv a h⟩
    rw [heq, hcompl]
  · intro hcard
    have hsub : G.neighborSet v ⊆ ({v} : Set (Fin (n + 3)))ᶜ := by
      intro w hw
      exact hw.ne.symm
    have heq : G.neighborSet v = ({v} : Set (Fin (n + 3)))ᶜ :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    intro a ha
    have : a ∈ G.neighborSet v := by
      rw [heq]
      exact ha
    exact this

private lemma iso_neighborSet_ncard {n : ℕ} {G₁ G₂ : SimpleGraph (Fin (n + 3))}
    (φ : G₁ ≃g G₂) (v : Fin (n + 3)) :
    (G₁.neighborSet v).ncard = (G₂.neighborSet (φ v)).ncard := by
  have himg : φ '' G₁.neighborSet v = G₂.neighborSet (φ v) := by
    ext w
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact φ.map_rel_iff.mpr hx
    · intro hw
      refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
      exact φ.map_rel_iff.mp (by simpa using hw)
  rw [← Set.ncard_image_of_injective _ φ.injective, himg]

private def swapIsoOfUniversal {n : ℕ} (G : SimpleGraph (Fin (n + 3))) (u : Fin (n + 3))
    (h0 : ∀ a, a ≠ 0 → G.Adj 0 a) (hu : ∀ a, a ≠ u → G.Adj u a) : G ≃g G where
  toEquiv := Equiv.swap 0 u
  map_rel_iff' := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp
    · by_cases hx0 : x = 0
      · subst hx0
        by_cases hyu : y = u
        · subst hyu
          simp [Equiv.swap_apply_left, Equiv.swap_apply_right, SimpleGraph.adj_comm]
        · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hxy) hyu]
          exact ⟨fun _ => h0 y (Ne.symm hxy), fun _ => hu y hyu⟩
      · by_cases hxu : x = u
        · subst hxu
          by_cases hy0 : y = 0
          · subst hy0
            simp [Equiv.swap_apply_left, Equiv.swap_apply_right, SimpleGraph.adj_comm]
          · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy0 (Ne.symm hxy)]
            exact ⟨fun _ => hu y (Ne.symm hxy), fun _ => h0 y hy0⟩
        · by_cases hy0 : y = 0
          · subst hy0
            rw [Equiv.swap_apply_of_ne_of_ne hx0 hxu, Equiv.swap_apply_left]
            exact ⟨fun _ => (h0 x hx0).symm, fun _ => (hu x hxu).symm⟩
          · by_cases hyu : y = u
            · subst hyu
              rw [Equiv.swap_apply_of_ne_of_ne hx0 hxu, Equiv.swap_apply_right]
              exact ⟨fun _ => (hu x hxu).symm, fun _ => (h0 x hx0).symm⟩
            · rw [Equiv.swap_apply_of_ne_of_ne hx0 hxu, Equiv.swap_apply_of_ne_of_ne hy0 hyu]

private lemma exists_iso_fix_zero {n : ℕ} {G₁ G₂ : SimpleGraph (Fin (n + 3))}
    (φ : G₁ ≃g G₂)
    (h1 : (∀ a, a ≠ 0 → G₁.Adj 0 a) ∨
      (∀ a, a ≠ 0 → (G₁.neighborSet a).ncard < (G₁.neighborSet 0).ncard))
    (h2 : (∀ a, a ≠ 0 → G₂.Adj 0 a) ∨
      (∀ a, a ≠ 0 → (G₂.neighborSet a).ncard < (G₂.neighborSet 0).ncard)) :
    ∃ σ : G₁ ≃g G₂, σ 0 = 0 := by
  by_cases h2u : ∀ a, a ≠ 0 → G₂.Adj 0 a
  · have h2card : (G₂.neighborSet 0).ncard = n + 2 := (universal_iff_ncard_eq G₂ 0).mp h2u
    have h1card : (G₁.neighborSet 0).ncard = n + 2 := by
      rcases h1 with h1u | h1m
      · exact (universal_iff_ncard_eq G₁ 0).mp h1u
      · have hsym : (G₁.neighborSet (φ.symm 0)).ncard = n + 2 := by
          rw [iso_neighborSet_ncard φ, φ.apply_symm_apply, h2card]
        by_cases hne : φ.symm 0 = 0
        · rw [hne] at hsym
          exact hsym
        · have hlt := h1m (φ.symm 0) hne
          have hle := neighborSet_ncard_le G₁ 0
          omega
    have hphi0_card : (G₂.neighborSet (φ 0)).ncard = n + 2 := by
      rw [← iso_neighborSet_ncard φ 0, h1card]
    have hphi0_u : ∀ a, a ≠ φ 0 → G₂.Adj (φ 0) a :=
      (universal_iff_ncard_eq G₂ (φ 0)).mpr hphi0_card
    refine ⟨φ.trans (swapIsoOfUniversal G₂ (φ 0) h2u hphi0_u), ?_⟩
    change Equiv.swap 0 (φ 0) (φ 0) = 0
    exact Equiv.swap_apply_right 0 (φ 0)
  · have h2m : ∀ a, a ≠ 0 → (G₂.neighborSet a).ncard < (G₂.neighborSet 0).ncard :=
      h2.resolve_left h2u
    have h2lt : (G₂.neighborSet 0).ncard < n + 2 := by
      have hle := neighborSet_ncard_le G₂ 0
      have hne : (G₂.neighborSet 0).ncard ≠ n + 2 := fun h =>
        h2u ((universal_iff_ncard_eq G₂ 0).mpr h)
      omega
    have h1m : ∀ a, a ≠ 0 → (G₁.neighborSet a).ncard < (G₁.neighborSet 0).ncard := by
      rcases h1 with h1u | h1m
      · exfalso
        have hcard : (G₂.neighborSet (φ 0)).ncard = n + 2 := by
          rw [← iso_neighborSet_ncard φ 0]
          exact (universal_iff_ncard_eq G₁ 0).mp h1u
        by_cases h0 : φ 0 = 0
        · rw [h0] at hcard
          omega
        · have := h2m (φ 0) h0
          omega
      · exact h1m
    refine ⟨φ, ?_⟩
    by_contra hne
    have hsym_ne : φ.symm 0 ≠ 0 := by
      intro h
      apply hne
      calc
        φ 0 = φ (φ.symm 0) := by rw [h]
        _ = 0 := φ.apply_symm_apply 0
    have hlt1 := h2m (φ 0) hne
    have hlt2 := h1m (φ.symm 0) hsym_ne
    have heq1 := iso_neighborSet_ncard φ (φ.symm 0)
    rw [φ.apply_symm_apply] at heq1
    have heq2 := iso_neighborSet_ncard φ 0
    omega

end OMA_mo_458525_R2_H1_R1_H4

open OMA_mo_458525_R2_H1_R1_H4

theorem OMA.solution : OMA.R_mo_458525_R2_H1_R1.H4 := by
  classical
  intro n hn t A f hf i
  have hm : 3 ≤ n + 2 := by omega
  cases t with
  | true =>
    let hasFix (x : {j : A // Nonempty (f j ≃g f i)}) : ∃ σ : f x.1 ≃g f i, σ 0 = 0 :=
      exists_iso_fix_zero (Classical.choice x.2) ((hf x.1).2.2.2 rfl) ((hf i).2.2.2 rfl)
    let σ (x : {j : A // Nonempty (f j ≃g f i)}) : f x.1 ≃g f i := Classical.choose (hasFix x)
    have hσ0 (x : {j : A // Nonempty (f j ≃g f i)}) : σ x 0 = 0 := Classical.choose_spec (hasFix x)
    let τ (x : {j : A // Nonempty (f j ≃g f i)}) : rimGraph (f x.1) ≃g rimGraph (f i) :=
      restrictIso (σ x) (hσ0 x)
    let code (x : {j : A // Nonempty (f j ≃g f i)}) : Fin (n + 2) × Bool :=
      dihedralCode hm (τ x).toEquiv
    have hinj : Function.Injective code := by
      intro x y hxy
      have hrim_x : ∀ u v : Fin (n + 2), isRim (by omega) u v → isRim (by omega) (τ x u) (τ x v) :=
        iso_preserves_isRim hm
          (rimGraph_has_rim (f x.1) (hf x.1).1 (hf x.1).2.1)
          (rimGraph_noncrossing (f i) (hf i).2.2.1) (τ x)
      have hrim_y : ∀ u v : Fin (n + 2), isRim (by omega) u v → isRim (by omega) (τ y u) (τ y v) :=
        iso_preserves_isRim hm
          (rimGraph_has_rim (f y.1) (hf y.1).1 (hf y.1).2.1)
          (rimGraph_noncrossing (f i) (hf i).2.2.1) (τ y)
      have h0eq : (τ x) ⟨0, by omega⟩ = (τ y) ⟨0, by omega⟩ := congrArg Prod.fst hxy
      have hdeq : decide ((τ x) ⟨1, by omega⟩ = cnext (by omega) ((τ x) ⟨0, by omega⟩)) =
                  decide ((τ y) ⟨1, by omega⟩ = cnext (by omega) ((τ y) ⟨0, by omega⟩)) :=
        congrArg Prod.snd hxy
      have hτeq : ∀ k : Fin (n + 2), τ x k = τ y k := by
        intro k
        change (τ x).toEquiv k = (τ y).toEquiv k
        rw [eq_of_isRim_preserving hm (τ x).toEquiv hrim_x k,
            eq_of_isRim_preserving hm (τ y).toEquiv hrim_y k]
        exact congrArg₂ (fun b a => if b then (cnext (by omega))^[k.val] a else (cprev (by omega))^[k.val] a)
          hdeq h0eq
      have hσeq : ∀ v : Fin (n + 3), σ x v = σ y v := by
        intro v
        refine Fin.cases ?_ ?_ v
        · rw [hσ0 x, hσ0 y]
        · intro k
          rw [← restrictIso_succ (σ x) (hσ0 x) k, ← restrictIso_succ (σ y) (hσ0 y) k]
          exact congrArg Fin.succ (hτeq k)
      have hGeq : f x.1 = f y.1 := by
        ext a b
        rw [← (σ x).map_rel_iff, hσeq a, hσeq b, (σ y).map_rel_iff]
      exact Subtype.ext (f.injective hGeq)
    have hcard : Fintype.card (Fin (n + 2) × Bool) = 2 * (n + 2) * (if true then 1 else n + 3) := by
      simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      omega
    exact ⟨Function.Embedding.trans ⟨code, hinj⟩ (Fintype.equivFinOfCardEq hcard).toEmbedding⟩
  | false =>
    let φ (x : {j : A // Nonempty (f j ≃g f i)}) : f x.1 ≃g f i := Classical.choice x.2
    let hasRoot (v : Fin (n + 3)) : Prop := ∃ r : {j : A // Nonempty (f j ≃g f i)}, φ r 0 = v
    let ref (v : Fin (n + 3)) : {j : A // Nonempty (f j ≃g f i)} :=
      if h : hasRoot v then Classical.choose h else ⟨i, ⟨SimpleGraph.Iso.refl⟩⟩
    have href (x : {j : A // Nonempty (f j ≃g f i)}) : φ (ref (φ x 0)) 0 = φ x 0 := by
      have h : hasRoot (φ x 0) := ⟨x, rfl⟩
      have heq : ref (φ x 0) = Classical.choose h := dif_pos h
      exact (congrArg (fun r => (φ r) 0) heq).trans (Classical.choose_spec h)
    let σ (x : {j : A // Nonempty (f j ≃g f i)}) : f x.1 ≃g f (ref (φ x 0)).1 :=
      (φ x).trans (φ (ref (φ x 0))).symm
    have hσ0 (x : {j : A // Nonempty (f j ≃g f i)}) : σ x 0 = 0 := by
      change (φ (ref (φ x 0))).symm (φ x 0) = 0
      exact (congrArg (φ (ref (φ x 0))).symm (href x).symm).trans
        ((φ (ref (φ x 0))).symm_apply_apply 0)
    let τ (x : {j : A // Nonempty (f j ≃g f i)}) :
        rimGraph (f x.1) ≃g rimGraph (f (ref (φ x 0)).1) :=
      restrictIso (σ x) (hσ0 x)
    let code (x : {j : A // Nonempty (f j ≃g f i)}) : Fin (n + 3) × (Fin (n + 2) × Bool) :=
      (φ x 0, dihedralCode hm (τ x).toEquiv)
    have hinj : Function.Injective code := by
      intro x y hxy
      have hu : φ x 0 = φ y 0 := congrArg Prod.fst hxy
      have hc : dihedralCode hm (τ x).toEquiv = dihedralCode hm (τ y).toEquiv :=
        congrArg Prod.snd hxy
      have hrim_x : ∀ u v : Fin (n + 2), isRim (by omega) u v → isRim (by omega) (τ x u) (τ x v) :=
        iso_preserves_isRim hm
          (rimGraph_has_rim (f x.1) (hf x.1).1 (hf x.1).2.1)
          (rimGraph_noncrossing (f (ref (φ x 0)).1) (hf (ref (φ x 0)).1).2.2.1) (τ x)
      have hrim_y : ∀ u v : Fin (n + 2), isRim (by omega) u v → isRim (by omega) (τ y u) (τ y v) :=
        iso_preserves_isRim hm
          (rimGraph_has_rim (f y.1) (hf y.1).1 (hf y.1).2.1)
          (rimGraph_noncrossing (f (ref (φ y 0)).1) (hf (ref (φ y 0)).1).2.2.1) (τ y)
      have h0eq : (τ x) ⟨0, by omega⟩ = (τ y) ⟨0, by omega⟩ := congrArg Prod.fst hc
      have hdeq : decide ((τ x) ⟨1, by omega⟩ = cnext (by omega) ((τ x) ⟨0, by omega⟩)) =
                  decide ((τ y) ⟨1, by omega⟩ = cnext (by omega) ((τ y) ⟨0, by omega⟩)) :=
        congrArg Prod.snd hc
      have hτeq : ∀ k : Fin (n + 2), τ x k = τ y k := by
        intro k
        change (τ x).toEquiv k = (τ y).toEquiv k
        rw [eq_of_isRim_preserving hm (τ x).toEquiv hrim_x k,
            eq_of_isRim_preserving hm (τ y).toEquiv hrim_y k]
        exact congrArg₂ (fun b a => if b then (cnext (by omega))^[k.val] a else (cprev (by omega))^[k.val] a)
          hdeq h0eq
      have hσeq : ∀ v : Fin (n + 3), σ x v = σ y v := by
        intro v
        refine Fin.cases ?_ ?_ v
        · rw [hσ0 x, hσ0 y]
        · intro k
          rw [← restrictIso_succ (σ x) (hσ0 x) k, ← restrictIso_succ (σ y) (hσ0 y) k]
          exact congrArg Fin.succ (hτeq k)
      have hGeq : f x.1 = f y.1 := by
        ext a b
        have h1 : (f x.1).Adj a b ↔ (f (ref (φ x 0)).1).Adj (σ x a) (σ x b) :=
          (σ x).map_rel_iff.symm
        have h2 : (f y.1).Adj a b ↔ (f (ref (φ y 0)).1).Adj (σ y a) (σ y b) :=
          (σ y).map_rel_iff.symm
        rw [h1, h2, hσeq a, hσeq b, hu]
      exact Subtype.ext (f.injective hGeq)
    have hcard : Fintype.card (Fin (n + 3) × (Fin (n + 2) × Bool)) =
        2 * (n + 2) * (if false then 1 else n + 3) := by
      simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      ring
    exact ⟨Function.Embedding.trans ⟨code, hinj⟩ (Fintype.equivFinOfCardEq hcard).toEmbedding⟩
