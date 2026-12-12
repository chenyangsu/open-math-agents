import OMAReductions.R_oeis_a034918_R1_H3_R1
import Mathlib

namespace OMA_a034918_R1_H3_R1_H1_Aux

open Matrix
open scoped BigOperators

/-! ### Part 1: Binary completion and divisibility by 64 at order 7 -/

private theorem binary_completion {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (ent : ∀ i j, M i j ∈ ({-1, 0, 1} : Set ℤ)) :
    ∃ N : Matrix (Fin n) (Fin n) ℤ, (∀ i j, N i j = 1 ∨ N i j = -1) ∧ M.det ≤ N.det := by
  classical
  let Z (A : Matrix (Fin n) (Fin n) ℤ) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => A p.1 p.2 = 0)
  generalize count : (Z M).card = k
  induction k using Nat.strong_induction_on generalizing M with
  | h k ih =>
    by_cases hz : ∃ i j, M i j = 0
    · obtain ⟨i, j, hij⟩ := hz
      let T (a : ℤ) := M.updateRow i (Function.update (M i) j a)
      have rows : Function.update (M i) j (1 : ℤ) + Function.update (M i) j (-1 : ℤ) =
          (2 : ℤ) • M i := by
        funext x
        by_cases h : x = j <;> simp [h, hij, Pi.add_apply, Function.update_of_ne, two_mul]
      have midpoint : (T 1).det + (T (-1)).det = 2 * M.det := by
        simp only [T, ← det_updateRow_add, rows, det_updateRow_smul, updateRow_eq_self]
      obtain ⟨a, ha, good⟩ : ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ M.det ≤ (T a).det := by
        by_cases h : M.det ≤ (T 1).det
        · exact ⟨1, Or.inl rfl, h⟩
        · exact ⟨-1, Or.inr rfl, by omega⟩
      have applyT (x y : Fin n) : T a x y = if x = i ∧ y = j then a else M x y := by
        by_cases hx : x = i <;> by_cases hy : y = j <;> simp [T, updateRow_apply, hx, hy]
      have he : ∀ x y, T a x y ∈ ({-1, 0, 1} : Set ℤ) := by
        intro x y
        rw [applyT]
        split
        · rcases ha with rfl | rfl <;> simp
        · exact ent _ _
      have fewer : (Z (T a)).card < k := by
        rw [← count]
        apply Finset.card_lt_card
        refine (Finset.ssubset_iff_of_subset ?_).2 ?_
        · intro p hp
          simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, applyT] at hp ⊢
          split at hp
          · omega
          · exact hp
        · exact ⟨(i, j), by simp [Z, hij], by simp [Z, applyT]; omega⟩
      obtain ⟨N, hn, hd⟩ := ih _ fewer (T a) he rfl
      exact ⟨N, hn, good.trans hd⟩
    · refine ⟨M, ?_, le_rfl⟩
      intro i j
      have he := ent i j
      rcases he with h | h | h
      · exact Or.inr h
      · exact False.elim (hz ⟨i, j, h⟩)
      · exact Or.inl h

private theorem binary_dvd_seven (M : Matrix (Fin 7) (Fin 7) ℤ)
    (binary : ∀ i j, M i j = 1 ∨ M i j = -1) : 64 ∣ M.det := by
  let c (i : Fin 7) : ℤ := if i = 0 then 0 else -1
  let r (i : Fin 7) : ℤ := if i = 0 then 1 else 2
  let B : Matrix (Fin 7) (Fin 7) ℤ := fun i j => if i = 0 then M i j else (M i j - M 0 j) / 2
  have eqn : (diagonal r * B).det = M.det := by
    apply det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c])
    intro i j
    rw [diagonal_mul]
    by_cases hi : i = 0
    · simp [hi, r, B, c]
    · rcases binary i j with a | a <;> rcases binary 0 j with b | b <;>
        norm_num [r, B, c, hi, a, b]
  have hr : (diagonal r).det = 64 := by rw [det_diagonal]; decide
  rw [det_mul, hr] at eqn
  exact ⟨_, eqn.symm⟩

private lemma signs_prod_and_mod4 {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℤ) (hf : ∀ i ∈ s, f i = 1 ∨ f i = -1) :
    ((∏ i ∈ s, f i) = 1 ∨ (∏ i ∈ s, f i) = -1) ∧
    ((∏ i ∈ s, f i) = 1 → 4 ∣ (∑ i ∈ s, f i) - (s.card : ℤ)) ∧
    ((∏ i ∈ s, f i) = -1 → 4 ∣ (∑ i ∈ s, f i) - (s.card : ℤ) + 2) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Or.inl rfl, fun _ => by simp, fun h => by norm_num at h⟩
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i = 1 ∨ f i = -1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hp, h1, h2⟩ := ih hfs
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    rcases hfa with hfa1 | hfa2
    · rw [hfa1, one_mul]
      refine ⟨hp, fun h => ?_, fun h => ?_⟩
      · have hd := h1 h
        convert hd using 1
        ring
      · have hd := h2 h
        convert hd using 1
        ring
    · rw [hfa2]
      refine ⟨?_, fun h => ?_, fun h => ?_⟩
      · rcases hp with hp1 | hp2
        · exact Or.inr (by rw [hp1]; ring)
        · exact Or.inl (by rw [hp2]; ring)
      · have hp2 : (∏ i ∈ s, f i) = -1 := by linarith
        obtain ⟨k, hk⟩ := h2 hp2
        refine ⟨k - 1, ?_⟩
        linarith
      · have hp1 : (∏ i ∈ s, f i) = 1 := by linarith
        obtain ⟨k, hk⟩ := h1 hp1
        refine ⟨k, ?_⟩
        linarith

/-! ### Part 2: Elementary bilinear forms, positive definiteness, and Schur helpers -/

private def toR {α β : Type*} (M : Matrix α β ℤ) : Matrix α β ℝ :=
  M.map (Int.cast : ℤ → ℝ)

private def bform {α : Type*} [Fintype α] (M : Matrix α α ℝ) (u v : α → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * M i j * v j

private def bformInt {α : Type*} [Fintype α] (M : Matrix α α ℤ) (u v : α → ℤ) : ℤ :=
  ∑ i, ∑ j, u i * M i j * v j

private def IsPD {α : Type*} [Fintype α] (M : Matrix α α ℝ) : Prop :=
  (∀ i j, M i j = M j i) ∧ (∀ x : α → ℝ, x ≠ 0 → 0 < bform M x x)

private lemma det_toR {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℤ) :
    (toR M).det = (M.det : ℝ) := by
  rw [show toR M = (Int.castRingHom ℝ).mapMatrix M from rfl, ← RingHom.map_det]
  rfl

private lemma bform_comm {α : Type*} [Fintype α] {M : Matrix α α ℝ}
    (hsym : ∀ i j, M i j = M j i) (u v : α → ℝ) : bform M u v = bform M v u := by
  unfold bform
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hsym i j]
  ring

private lemma bform_eq_dot_mulVec {α : Type*} [Fintype α] (M : Matrix α α ℝ) (u v : α → ℝ) :
    bform M u v = ∑ i, u i * (M.mulVec v) i := by
  unfold bform
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma bform_nonneg {α : Type*} [Fintype α] {M : Matrix α α ℝ} (hM : IsPD M)
    (x : α → ℝ) : 0 ≤ bform M x x := by
  by_cases hx : x = 0
  · subst hx; simp [bform]
  · exact le_of_lt (hM.2 x hx)

private lemma bform_sub {α : Type*} [Fintype α] (M : Matrix α α ℝ) (hsym : ∀ i j, M i j = M j i)
    (u v : α → ℝ) (a b : ℝ) :
    bform M (fun i => a * u i - b * v i) (fun i => a * u i - b * v i) =
      a ^ 2 * bform M u u - 2 * a * b * bform M u v + b ^ 2 * bform M v v := by
  have h1 : bform M (fun i => a * u i - b * v i) (fun i => a * u i - b * v i) =
      a ^ 2 * bform M u u - a * b * bform M u v - a * b * bform M v u + b ^ 2 * bform M v v := by
    unfold bform
    simp only [Finset.mul_sum]
    have hsplit : ∀ i : α,
        (∑ j : α, (a * u i - b * v i) * M i j * (a * u j - b * v j)) =
          (∑ j : α, a ^ 2 * (u i * M i j * u j)) -
          (∑ j : α, a * b * (u i * M i j * v j)) -
          (∑ j : α, a * b * (v i * M i j * u j)) +
          (∑ j : α, b ^ 2 * (v i * M i j * v j)) := by
      intro i
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, bform_comm hsym v u]
  ring

private lemma bform_cauchy_schwarz {α : Type*} [Fintype α] {M : Matrix α α ℝ} (hM : IsPD M)
    (u v : α → ℝ) : bform M u v ^ 2 ≤ bform M u u * bform M v v := by
  by_cases hv : v = 0
  · subst hv; simp [bform]
  · set a := bform M v v
    set b := bform M u v
    have ha : 0 < a := hM.2 v hv
    have hnn := bform_nonneg hM (fun i => a * u i - b * v i)
    rw [bform_sub M hM.1 u v a b] at hnn
    have hfac : a * (a * bform M u u - b ^ 2) =
        a ^ 2 * bform M u u - 2 * a * b * b + b ^ 2 * a := by ring
    have hpos : 0 ≤ a * (a * bform M u u - b ^ 2) := by linarith
    have h2 : 0 ≤ a * bform M u u - b ^ 2 := nonneg_of_mul_nonneg_right hpos ha
    nlinarith

private lemma isPD_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    {M : Matrix β β ℝ} (hM : IsPD M) (e : α ≃ β) : IsPD (M.submatrix e e) := by
  refine ⟨fun i j => hM.1 (e i) (e j), fun x hx => ?_⟩
  have hxe : (fun b => x (e.symm b)) ≠ 0 := by
    intro h0
    apply hx
    funext i
    have := congrFun h0 (e i)
    simpa using this
  have hpos := hM.2 (fun b => x (e.symm b)) hxe
  have heq : bform (M.submatrix e e) x x = bform M (fun b => x (e.symm b)) (fun b => x (e.symm b)) := by
    unfold bform
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro j _
    simp
  rw [heq]
  exact hpos

private lemma bform_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix β β ℝ) (e : α ≃ β) (u v : β → ℝ) :
    bform (M.submatrix e e) (u ∘ e) (v ∘ e) = bform M u v := by
  unfold bform
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro j _
  rfl

private lemma isPD_submatrix_inl {α β : Type*} [Fintype α] [Fintype β]
    {M : Matrix (α ⊕ β) (α ⊕ β) ℝ} (hM : IsPD M) : IsPD (M.submatrix Sum.inl Sum.inl) := by
  refine ⟨fun i j => hM.1 (.inl i) (.inl j), fun x hx => ?_⟩
  let z : α ⊕ β → ℝ := Sum.elim x (fun _ => 0)
  have hz : z ≠ 0 := by
    intro h0
    apply hx
    funext i
    exact congrFun h0 (.inl i)
  have hpos := hM.2 z hz
  have heq : bform (M.submatrix Sum.inl Sum.inl) x x = bform M z z := by
    unfold bform
    simp [z, Fintype.sum_sum_type]
  rw [heq]
  exact hpos

private lemma isPD_submatrix_inr {α β : Type*} [Fintype α] [Fintype β]
    {M : Matrix (α ⊕ β) (α ⊕ β) ℝ} (hM : IsPD M) : IsPD (M.submatrix Sum.inr Sum.inr) := by
  refine ⟨fun i j => hM.1 (.inr i) (.inr j), fun x hx => ?_⟩
  let z : α ⊕ β → ℝ := Sum.elim (fun _ => 0) x
  have hz : z ≠ 0 := by
    intro h0
    apply hx
    funext i
    exact congrFun h0 (.inr i)
  have hpos := hM.2 z hz
  have heq : bform (M.submatrix Sum.inr Sum.inr) x x = bform M z z := by
    unfold bform
    simp [z, Fintype.sum_sum_type]
  rw [heq]
  exact hpos

private lemma inv_symm {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α ℝ}
    (hsym : ∀ i j, M i j = M j i) (hdet : M.det ≠ 0) :
    ∀ i j, M⁻¹ i j = M⁻¹ j i := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hL : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hu
  have hR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hu
  have hMt : Mᵀ = M := by ext i j; exact hsym j i
  have hinvT : (M⁻¹)ᵀ = M⁻¹ := by
    calc (M⁻¹)ᵀ = (M⁻¹)ᵀ * 1 := (Matrix.mul_one _).symm
      _ = (M⁻¹)ᵀ * (M * M⁻¹) := by rw [hR]
      _ = ((M⁻¹)ᵀ * Mᵀ) * M⁻¹ := by rw [hMt, Matrix.mul_assoc]
      _ = (M * M⁻¹)ᵀ * M⁻¹ := by rw [← Matrix.transpose_mul]
      _ = 1ᵀ * M⁻¹ := by rw [hR]
      _ = M⁻¹ := by rw [Matrix.transpose_one, Matrix.one_mul]
  intro i j
  have h := congrFun (congrFun hinvT j) i
  simpa [Matrix.transpose_apply] using h

private lemma isPD_inv {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α ℝ}
    (hM : IsPD M) (hdet : M.det ≠ 0) : IsPD M⁻¹ := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hL : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hu
  have hR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hu
  have hisym := inv_symm hM.1 hdet
  refine ⟨hisym, fun x hx => ?_⟩
  let w : α → ℝ := M⁻¹.mulVec x
  have hMw : M.mulVec w = x := by
    simp only [w, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  have hw : w ≠ 0 := by
    intro h0
    apply hx
    rw [← hMw, h0, Matrix.mulVec_zero]
  have hpos := hM.2 w hw
  have heq : bform M⁻¹ x x = bform M w w := by
    rw [bform_eq_dot_mulVec, bform_eq_dot_mulVec, hMw]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq]
  exact hpos

private lemma inv_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix β β ℝ) (e : α ≃ β) (hdet : M.det ≠ 0) :
    (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hdet' : (M.submatrix e e).det ≠ 0 := by
    rwa [Matrix.det_submatrix_equiv_self]
  have hu' : IsUnit (M.submatrix e e).det := isUnit_iff_ne_zero.mpr hdet'
  have hmul : M.submatrix e e * M⁻¹.submatrix e e = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [Equiv.sum_comp e (fun k => M (e i) k * M⁻¹ k (e j))]
    have hR := congrFun (congrFun (Matrix.mul_nonsing_inv M hu) (e i)) (e j)
    simpa [Matrix.mul_apply, Matrix.one_apply, e.apply_eq_iff_eq] using hR
  calc (M.submatrix e e)⁻¹ = (M.submatrix e e)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (M.submatrix e e)⁻¹ * (M.submatrix e e * M⁻¹.submatrix e e) := by rw [hmul]
    _ = ((M.submatrix e e)⁻¹ * M.submatrix e e) * M⁻¹.submatrix e e := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * M⁻¹.submatrix e e := by rw [Matrix.nonsing_inv_mul _ hu']
    _ = M⁻¹.submatrix e e := Matrix.one_mul _

private lemma toR_adjugate_eq_det_smul_inv {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℤ) (hdet : (toR A).det ≠ 0) :
    toR A.adjugate = (A.det : ℝ) • (toR A)⁻¹ := by
  have hu : IsUnit (toR A).det := isUnit_iff_ne_zero.mpr hdet
  have hL : (toR A)⁻¹ * toR A = 1 := Matrix.nonsing_inv_mul (toR A) hu
  have hmul : toR A * toR A.adjugate = (A.det : ℝ) • (1 : Matrix α α ℝ) := by
    ext i j
    have h1 := congrFun (congrFun (Matrix.mul_adjugate A) i) j
    simp only [toR, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at h1 ⊢
    have hcast : (∑ k : α, (A i k : ℝ) * (A.adjugate k j : ℝ)) =
        ((∑ k : α, A i k * A.adjugate k j : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast, h1]
    split_ifs <;> simp
  calc toR A.adjugate = 1 * toR A.adjugate := (Matrix.one_mul _).symm
    _ = ((toR A)⁻¹ * toR A) * toR A.adjugate := by rw [hL]
    _ = (toR A)⁻¹ * (toR A * toR A.adjugate) := Matrix.mul_assoc _ _ _
    _ = (toR A)⁻¹ * ((A.det : ℝ) • (1 : Matrix α α ℝ)) := by rw [hmul]
    _ = (A.det : ℝ) • ((toR A)⁻¹ * 1) := Matrix.mul_smul _ _ _
    _ = (A.det : ℝ) • (toR A)⁻¹ := by rw [Matrix.mul_one]

private lemma bformInt_adjugate_eq {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℤ) (hdet : (toR A).det ≠ 0) (u v : α → ℤ) :
    (bformInt A.adjugate u v : ℝ) =
      (A.det : ℝ) * bform (toR A)⁻¹ (fun i => (u i : ℝ)) (fun i => (v i : ℝ)) := by
  have hadj := toR_adjugate_eq_det_smul_inv A hdet
  unfold bformInt bform
  simp only [Int.cast_sum, Int.cast_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hij := congrFun (congrFun hadj i) j
  simp only [toR, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hij
  rw [hij]
  dsimp only [toR]
  ring

private lemma block_schur_det_and_quad {n : ℕ}
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (a : ℝ)
    (hA₀ : IsPD A₀) (hdet₀ : A₀.det ≠ 0) :
    let B : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ => c i
    let C : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j => c j
    let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => a
    let A : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := Matrix.fromBlocks A₀ B C D
    let s : ℝ := a - bform A₀⁻¹ c c
    A.det = A₀.det * s ∧
      bform A (Sum.elim (-(A₀⁻¹.mulVec c)) (fun _ => 1))
        (Sum.elim (-(A₀⁻¹.mulVec c)) (fun _ => 1)) = s ∧
      (s ≠ 0 → ∀ (x : Fin n → ℝ) (y : ℝ),
        bform A⁻¹ (Sum.elim x (fun _ => y)) (Sum.elim x (fun _ => y)) =
          bform A₀⁻¹ x x + (y - bform A₀⁻¹ c x) ^ 2 / s) := by
  intro B C D A s
  have hu₀ : IsUnit A₀.det := isUnit_iff_ne_zero.mpr hdet₀
  have hL₀ : A₀⁻¹ * A₀ = 1 := Matrix.nonsing_inv_mul A₀ hu₀
  have hR₀ : A₀ * A₀⁻¹ = 1 := Matrix.mul_nonsing_inv A₀ hu₀
  have hi₀_sym := inv_symm hA₀.1 hdet₀
  letI : Invertible A₀ := ⟨A₀⁻¹, hL₀, hR₀⟩
  have hinv_eq : ⅟A₀ = A₀⁻¹ := rfl
  have hS_entry : (D - C * ⅟A₀ * B) 0 0 = s := by
    rw [hinv_eq]
    simp only [D, C, B, s, bform, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
    simp only [Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
  have hdetA : A.det = A₀.det * s := by
    change (Matrix.fromBlocks A₀ B C D).det = A₀.det * s
    rw [Matrix.det_fromBlocks₁₁, Matrix.det_fin_one, hS_entry]
  have hquad_z : bform A (Sum.elim (-(A₀⁻¹.mulVec c)) (fun _ => 1))
      (Sum.elim (-(A₀⁻¹.mulVec c)) (fun _ => 1)) = s := by
    let w := A₀⁻¹.mulVec c
    have hAw : A₀.mulVec w = c := by
      simp only [w, Matrix.mulVec_mulVec, hR₀, Matrix.one_mulVec]
    have h1 : bform A₀ w w = bform A₀⁻¹ c c := by
      rw [bform_eq_dot_mulVec, hAw, bform_eq_dot_mulVec]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have h2 : ∑ i : Fin n, w i * c i = bform A₀⁻¹ c c := by
      rw [bform_eq_dot_mulVec]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have h3 : bform A (Sum.elim (-w) (fun _ => 1)) (Sum.elim (-w) (fun _ => 1)) =
        bform A₀ (-w) (-w) + (∑ i : Fin n, (-w i) * c i) + (∑ j : Fin n, c j * (-w j)) + a := by
      unfold bform
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one]
      simp only [A, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, B, C, D, Matrix.of_apply,
        Pi.neg_apply, one_mul, mul_one]
      have hl : (∑ x : Fin n, ∑ x_1 : Fin n, -w x * A₀ x x_1 * -w x_1) = bform A₀ (-w) (-w) := rfl
      rw [Finset.sum_add_distrib, hl]
      ring
    have hneg : bform A₀ (-w) (-w) = bform A₀ w w := by
      unfold bform
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.neg_apply]
      ring
    have hsum1 : ∑ i : Fin n, (-w i) * c i = -(∑ i : Fin n, w i * c i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hsum2 : ∑ j : Fin n, c j * (-w j) = -(∑ i : Fin n, w i * c i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h3, hneg, h1, hsum1, hsum2, h2]
    dsimp only [s]
    ring
  refine ⟨hdetA, hquad_z, fun hs x y => ?_⟩
  have hdetA_ne : A.det ≠ 0 := by rw [hdetA]; exact mul_ne_zero hdet₀ hs
  have huA : IsUnit A.det := isUnit_iff_ne_zero.mpr hdetA_ne
  have hLA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A huA
  let w₁ : Fin n → ℝ := A₀⁻¹.mulVec x
  let w_c : Fin n → ℝ := A₀⁻¹.mulVec c
  let t : ℝ := (y - bform A₀⁻¹ c x) / s
  let v : Fin n ⊕ Fin 1 → ℝ := Sum.elim (fun i => w₁ i - t * w_c i) (fun _ => t)
  have hAv : A.mulVec v = Sum.elim x (fun _ => y) := by
    funext idx
    cases idx with
    | inl i =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
        A, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, B, Matrix.of_apply,
        v, Sum.elim_inl, Sum.elim_inr]
      have hsplit : (∑ j : Fin n, A₀ i j * (w₁ j - t * w_c j)) =
          (A₀.mulVec w₁) i - t * (A₀.mulVec w_c) i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hAw1 : (A₀.mulVec w₁) i = x i := by
        simp only [w₁, Matrix.mulVec_mulVec, hR₀, Matrix.one_mulVec]
      have hAwc : (A₀.mulVec w_c) i = c i := by
        simp only [w_c, Matrix.mulVec_mulVec, hR₀, Matrix.one_mulVec]
      rw [hsplit, hAw1, hAwc]
      ring
    | inr i =>
      fin_cases i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
        A, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, C, D, Matrix.of_apply,
        v, Sum.elim_inl, Sum.elim_inr]
      have hsplit : (∑ j : Fin n, c j * (w₁ j - t * w_c j)) =
          bform A₀⁻¹ c x - t * bform A₀⁻¹ c c := by
        rw [bform_eq_dot_mulVec, bform_eq_dot_mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [w₁, w_c]
        ring
      rw [hsplit]
      have hts : t * s = y - bform A₀⁻¹ c x := div_mul_cancel₀ _ hs
      dsimp only [s] at hts
      linarith
  have hv_eq : A⁻¹.mulVec (Sum.elim x (fun _ => y)) = v := by
    rw [← hAv, Matrix.mulVec_mulVec, hLA, Matrix.one_mulVec]
  rw [bform_eq_dot_mulVec, hv_eq]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, v, Sum.elim_inl, Sum.elim_inr]
  have h1 : (∑ i : Fin n, x i * (w₁ i - t * w_c i)) =
      bform A₀⁻¹ x x - t * bform A₀⁻¹ x c := by
    rw [bform_eq_dot_mulVec, bform_eq_dot_mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [w₁, w_c]
    ring
  rw [h1, bform_comm hi₀_sym x c]
  dsimp only [t]
  ring

private lemma isPD_det_pos : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ), IsPD A → 0 < A.det := by
  intro n
  induction n with
  | zero =>
    intro A _
    simp
  | succ m ih =>
    intro A hA
    let e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) :=
      (Equiv.sumCongr (Equiv.refl (Fin m)) (Equiv.refl (Fin 1))).trans
        (finSumFinEquiv (m := m) (n := 1))
    let A' : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℝ := A.submatrix e e
    have hA' : IsPD A' := isPD_submatrix_equiv hA e
    let A₀ : Matrix (Fin m) (Fin m) ℝ := A'.submatrix Sum.inl Sum.inl
    let c : Fin m → ℝ := fun i => A' (.inl i) (.inr 0)
    let a : ℝ := A' (.inr 0) (.inr 0)
    have hA₀ : IsPD A₀ := isPD_submatrix_inl hA'
    have hdet₀ : 0 < A₀.det := ih A₀ hA₀
    have hA'_eq : A' = Matrix.fromBlocks A₀ (Matrix.of fun i _ => c i)
        (Matrix.of fun _ j => c j) (Matrix.of fun _ _ => a) := by
      ext (i | i) (j | j)
      · rfl
      · fin_cases j; rfl
      · fin_cases i; exact hA'.1 (.inr 0) (.inl j)
      · fin_cases i; fin_cases j; rfl
    have hschur := block_schur_det_and_quad A₀ c a hA₀ hdet₀.ne'
    have hdet_eq : A'.det = A₀.det * (a - bform A₀⁻¹ c c) := by
      rw [hA'_eq]; exact hschur.1
    have hquad_pos : 0 < a - bform A₀⁻¹ c c := by
      have hz : Sum.elim (-(A₀⁻¹.mulVec c)) (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := by
        intro h0
        have := congrFun h0 (.inr 0)
        norm_num at this
      have hpos := hA'.2 _ hz
      rw [hA'_eq] at hpos
      rw [hschur.2.1] at hpos
      exact hpos
    rw [← Matrix.det_submatrix_equiv_self e A]
    change 0 < A'.det
    rw [hdet_eq]
    exact mul_pos hdet₀ hquad_pos

/-! ### Part 3: Graph connectivity and non-cut-vertex extraction -/

private def matAdj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : Prop :=
  i ≠ j ∧ A i j ≠ 0

private def IsMatConnected {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j : Fin n, Relation.ReflTransGen (matAdj A) i j

private lemma reflTransGen_symm {α : Type*} {r : α → α → Prop}
    (hsym : ∀ a b, r a b → r b a) {x y : α} (h : Relation.ReflTransGen r x y) :
    Relation.ReflTransGen r y x := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head (hsym _ _ hbc) ih

private lemma reflTransGen_mono {α : Type*} {r s : α → α → Prop}
    (hmono : ∀ a b, r a b → s a b) {x y : α} (h : Relation.ReflTransGen r x y) :
    Relation.ReflTransGen s x y := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .tail ih (hmono _ _ hbc)

private lemma exists_edge_crossing {α : Type*} {r : α → α → Prop} {T : Finset α}
    {x y : α} (hx : x ∈ T) (hy : y ∉ T) (h : Relation.ReflTransGen r x y) :
    ∃ a ∈ T, ∃ b ∉ T, r a b := by
  induction h with
  | refl => exact (hy hx).elim
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ T
    · exact ⟨b, hb, c, hy, hbc⟩
    · exact ih hb

private lemma exists_non_cut_subset {m : ℕ} (hm : 1 ≤ m) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hsym : ∀ i j, A i j = A j i) (hconn : IsMatConnected A) :
    ∃ T : Finset (Fin (m + 1)), T.card = m ∧
      (∀ x ∈ T, ∀ y ∈ T, Relation.ReflTransGen (fun a b => a ∈ T ∧ b ∈ T ∧ matAdj A a b) x y) ∧
      (∀ v, v ∉ T → ∃ a ∈ T, A a v ≠ 0) := by
  classical
  let v₀ : Fin (m + 1) := ⟨0, by omega⟩
  let Good (T : Finset (Fin (m + 1))) : Prop :=
    v₀ ∈ T ∧ T.card ≤ m ∧
      ∀ x ∈ T, Relation.ReflTransGen (fun a b => a ∈ T ∧ b ∈ T ∧ matAdj A a b) v₀ x
  let C : Finset (Finset (Fin (m + 1))) := Finset.univ.filter Good
  have hCne : C.Nonempty := by
    refine ⟨{v₀}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
    · exact Finset.mem_singleton_self v₀
    · simpa using hm
    · intro x hx
      have hxv : x = v₀ := Finset.mem_singleton.mp hx
      subst hxv
      exact .refl
  obtain ⟨T, hTC, hTmax⟩ := Finset.exists_max_image C Finset.card hCne
  obtain ⟨hv₀T, hTle, hTreach⟩ := (Finset.mem_filter.mp hTC).2
  have hTcard : T.card = m := by
    by_contra hne
    have hTlt : T.card < m := lt_of_le_of_ne hTle hne
    have hTne : T ≠ Finset.univ := by
      intro hu
      have := congrArg Finset.card hu
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨w, hw⟩ : ∃ w : Fin (m + 1), w ∉ T := by
      by_contra hall
      push_neg at hall
      apply hTne
      ext x
      simp [hall x]
    obtain ⟨a, haT, b, hbT, hab⟩ := exists_edge_crossing hv₀T hw (hconn v₀ w)
    let T' := insert b T
    have hT'good : Good T' := by
      refine ⟨Finset.mem_insert_of_mem hv₀T, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hbT]
        omega
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · have hra : Relation.ReflTransGen (fun a b => a ∈ T' ∧ b ∈ T' ∧ matAdj A a b) v₀ a :=
            reflTransGen_mono
              (fun u v ⟨hu, hv, huv⟩ => ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_of_mem hv, huv⟩)
              (hTreach a haT)
          exact .tail hra ⟨Finset.mem_insert_of_mem haT, Finset.mem_insert_self x T, hab⟩
        · exact reflTransGen_mono
            (fun u v ⟨hu, hv, huv⟩ => ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_of_mem hv, huv⟩)
            (hTreach x hxT)
    have hT'C : T' ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'good⟩
    have hle := hTmax T' hT'C
    rw [Finset.card_insert_of_notMem hbT] at hle
    omega
  refine ⟨T, hTcard, fun x hx y hy => ?_, fun v hv => ?_⟩
  · have hsymT : ∀ a b, (a ∈ T ∧ b ∈ T ∧ matAdj A a b) → (b ∈ T ∧ a ∈ T ∧ matAdj A b a) := by
      rintro a b ⟨ha, hb, hne, hnz⟩
      exact ⟨hb, ha, hne.symm, by rw [hsym b a]; exact hnz⟩
    exact (reflTransGen_symm hsymT (hTreach x hx)).trans (hTreach y hy)
  · obtain ⟨a, haT, b, hbT, hab⟩ := exists_edge_crossing hv₀T hv (hconn v₀ v)
    have hbv : b = v := by
      by_contra hne
      have hsub : insert b (insert v T) ⊆ Finset.univ := Finset.subset_univ _
      have hcard := Finset.card_le_card hsub
      have hbv_not : b ∉ insert v T := by
        simp [hne, hbT]
      rw [Finset.card_insert_of_notMem hbv_not, Finset.card_insert_of_notMem hv,
        Finset.card_univ, Fintype.card_fin] at hcard
      omega
    subst hbv
    exact ⟨a, haT, hab.2⟩

/-! ### Part 4: Universal bound for connected integer PD matrices with diagonal 2 -/

private lemma connected_det_and_dual_bound : ∀ (n : ℕ), 1 ≤ n →
    ∀ (A : Matrix (Fin n) (Fin n) ℤ),
      IsPD (toR A) → (∀ i, A i i = 2) → IsMatConnected A →
      A.det ≤ (n : ℤ) + 1 ∧
        ∀ u : Fin n → ℤ, u ≠ 0 →
          ((A.det - 1 : ℤ) : ℝ) ≤ (A.det : ℝ) * bform (toR A)⁻¹ (fun i => (u i : ℝ)) (fun i => (u i : ℝ)) := by
  intro n
  induction n with
  | zero => intro h0; omega
  | succ m ih =>
    intro _ A hAPD hdiag hconn
    by_cases hm0 : m = 0
    · subst hm0
      have hA00 : A 0 0 = 2 := hdiag 0
      have hdet : A.det = 2 := by rw [Matrix.det_fin_one, hA00]
      have hdetR : (toR A).det = 2 := by rw [det_toR, hdet]; norm_num
      have hinv00 : (toR A)⁻¹ 0 0 = 1 / 2 := by
        have hR := congrFun (congrFun (Matrix.mul_nonsing_inv (toR A)
          (isUnit_iff_ne_zero.mpr (by linarith))) 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
          add_zero, Matrix.one_apply_eq, toR, Matrix.map_apply, hA00] at hR
        norm_num at hR
        dsimp only [toR]
        linarith
      refine ⟨by omega, fun u hu => ?_⟩
      have hu0 : u 0 ≠ 0 := by
        intro h0
        apply hu
        funext i
        fin_cases i
        exact h0
      have hu2 : (1 : ℤ) ≤ u 0 * u 0 := by
        rcases (by omega : u 0 ≤ -1 ∨ 1 ≤ u 0) with h | h <;> nlinarith
      have hu2R : (1 : ℝ) ≤ (u 0 : ℝ) * (u 0 : ℝ) := by exact_mod_cast hu2
      rw [hdet]
      simp only [bform, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, hinv00]
      push_cast
      linarith
    · have hm1 : 1 ≤ m := by omega
      have hsymInt : ∀ i j, A i j = A j i := fun i j => by
        have h := hAPD.1 i j
        simp only [toR, Matrix.map_apply] at h
        exact_mod_cast h
      obtain ⟨T, hTcard, hTconn, hTedge⟩ := exists_non_cut_subset hm1 A hsymInt hconn
      let e₁ : Fin m ≃ {x : Fin (m + 1) // x ∈ T} := (T.equivFinOfCardEq hTcard).symm
      have hcompl : Fintype.card {x : Fin (m + 1) // x ∉ T} = 1 := by
        simp [Fintype.card_subtype_compl, hTcard]
      let e₂ : Fin 1 ≃ {x : Fin (m + 1) // x ∉ T} := (Fintype.equivFinOfCardEq hcompl).symm
      let e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ T))
      let A' : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℤ := A.submatrix e e
      let A₀ : Matrix (Fin m) (Fin m) ℤ := A'.submatrix Sum.inl Sum.inl
      let c : Fin m → ℤ := fun i => A' (.inl i) (.inr 0)
      have hA'R : toR A' = (toR A).submatrix e e := rfl
      have hA'PD : IsPD (toR A') := by rw [hA'R]; exact isPD_submatrix_equiv hAPD e
      have hA₀R : toR A₀ = (toR A').submatrix Sum.inl Sum.inl := rfl
      have hA₀PD : IsPD (toR A₀) := by rw [hA₀R]; exact isPD_submatrix_inl hA'PD
      have hA₀diag : ∀ i : Fin m, A₀ i i = 2 := fun i => hdiag (e (.inl i))
      have hA₀conn : IsMatConnected A₀ := by
        intro i j
        have hiT : e (.inl i) ∈ T := (e₁ i).property
        have hjT : e (.inl j) ∈ T := (e₁ j).property
        have hpath := hTconn (e (.inl i)) hiT (e (.inl j)) hjT
        have hlift : ∀ x y : Fin (m + 1),
            Relation.ReflTransGen (fun a b => a ∈ T ∧ b ∈ T ∧ matAdj A a b) x y →
            ∀ (hx : x ∈ T) (hy : y ∈ T),
              Relation.ReflTransGen (matAdj A₀) (e₁.symm ⟨x, hx⟩) (e₁.symm ⟨y, hy⟩) := by
          intro x y hp
          induction hp with
          | refl => intro hx hy; exact .refl
          | @tail b c _ hbc ihp =>
            intro hx hc
            rcases hbc with ⟨hb, _, hne, hnz⟩
            refine .tail (ihp hx hb) ⟨?_, ?_⟩
            · intro heq
              have := congrArg (fun k => (e₁ k).val) heq
              simp at this
              exact hne this
            · change A (e (.inl (e₁.symm ⟨b, hb⟩))) (e (.inl (e₁.symm ⟨c, hc⟩))) ≠ 0
              have hb' : e (.inl (e₁.symm ⟨b, hb⟩)) = b := by simp [e]
              have hc' : e (.inl (e₁.symm ⟨c, hc⟩)) = c := by simp [e]
              rw [hb', hc']
              exact hnz
        have hres := hlift (e (.inl i)) (e (.inl j)) hpath hiT hjT
        have hi' : e₁.symm ⟨e (.inl i), hiT⟩ = i := by
          apply e₁.injective
          apply Subtype.ext
          simp [e]
        have hj' : e₁.symm ⟨e (.inl j), hjT⟩ = j := by
          apply e₁.injective
          apply Subtype.ext
          simp [e]
        rwa [hi', hj'] at hres
      obtain ⟨hd_le, hdual₀⟩ := ih hm1 A₀ hA₀PD hA₀diag hA₀conn
      have hc_ne : c ≠ 0 := by
        have hv_not : e (.inr 0) ∉ T := (e₂ 0).property
        obtain ⟨a, haT, hav⟩ := hTedge (e (.inr 0)) hv_not
        intro hc0
        let i₀ : Fin m := e₁.symm ⟨a, haT⟩
        have hi₀ : e (.inl i₀) = a := by simp [e, i₀]
        have h0 := congrFun hc0 i₀
        change A (e (.inl i₀)) (e (.inr 0)) = 0 at h0
        rw [hi₀] at h0
        exact hav h0
      have hd_posR : 0 < (toR A₀).det := isPD_det_pos (toR A₀) hA₀PD
      have hd_pos : 0 < A₀.det := by
        rw [det_toR] at hd_posR
        exact_mod_cast hd_posR
      have hD_posR : 0 < (toR A).det := isPD_det_pos (toR A) hAPD
      have hD_pos : 0 < A.det := by
        rw [det_toR] at hD_posR
        exact_mod_cast hD_posR
      have hdet_eq : A'.det = A.det := Matrix.det_submatrix_equiv_self e A
      have hA'block : toR A' = Matrix.fromBlocks (toR A₀)
          (Matrix.of fun i _ => (c i : ℝ))
          (Matrix.of fun _ j => (c j : ℝ))
          (Matrix.of fun _ _ => (2 : ℝ)) := by
        ext (i | i) (j | j)
        · rfl
        · fin_cases j; rfl
        · fin_cases i
          simp only [toR, Matrix.map_apply, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, c, A',
            Matrix.submatrix_apply]
          exact_mod_cast hsymInt (e (.inr 0)) (e (.inl j))
        · fin_cases i; fin_cases j
          simp only [toR, Matrix.map_apply, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, A',
            Matrix.submatrix_apply, hdiag]
          norm_num
      have hschur := block_schur_det_and_quad (toR A₀) (fun i => (c i : ℝ)) 2 hA₀PD hd_posR.ne'
      set d : ℤ := A₀.det
      set D : ℤ := A.det
      set s : ℝ := 2 - bform (toR A₀)⁻¹ (fun i => (c i : ℝ)) (fun i => (c i : ℝ))
      have hDR_eq : (D : ℝ) = (d : ℝ) * s := by
        have h1 : (toR A').det = (toR A₀).det * s := by rw [hA'block]; exact hschur.1
        rw [det_toR, hdet_eq, det_toR] at h1
        exact h1
      have hs_pos : 0 < s := by
        have : (0 : ℝ) < (d : ℝ) * s := by rw [← hDR_eq]; exact_mod_cast hD_pos
        have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        exact pos_of_mul_pos_right this hdR.le
      have hD_int_eq : D = 2 * d - bformInt A₀.adjugate c c := by
        have h1 : (D : ℝ) = 2 * (d : ℝ) - (bformInt A₀.adjugate c c : ℝ) := by
          rw [bformInt_adjugate_eq A₀ hd_posR.ne' c c, hDR_eq]
          dsimp only [s]
          ring
        exact_mod_cast h1
      have hcc_ge : d - 1 ≤ bformInt A₀.adjugate c c := by
        have h1 := hdual₀ c hc_ne
        rw [← bformInt_adjugate_eq A₀ hd_posR.ne' c c] at h1
        exact_mod_cast h1
      have hD_le_d1 : D ≤ d + 1 := by omega
      have hD_le : D ≤ (m + 1 : ℕ) + 1 := by omega
      refine ⟨hD_le, fun u hu => ?_⟩
      -- Transfer quadratic form along e : Fin m ⊕ Fin 1 ≃ Fin (m + 1)
      let x : Fin m → ℤ := fun i => u (e (.inl i))
      let y : ℤ := u (e (.inr 0))
      have hu_elim : (fun k => (u (e k) : ℝ)) = Sum.elim (fun i => (x i : ℝ)) (fun _ => (y : ℝ)) := by
        funext k
        cases k with
        | inl i => rfl
        | inr j => fin_cases j; rfl
      have hq_transfer : bform (toR A)⁻¹ (fun i => (u i : ℝ)) (fun i => (u i : ℝ)) =
          bform (toR A')⁻¹ (Sum.elim (fun i => (x i : ℝ)) (fun _ => (y : ℝ)))
            (Sum.elim (fun i => (x i : ℝ)) (fun _ => (y : ℝ))) := by
        rw [← bform_submatrix_equiv (toR A)⁻¹ e (fun i => (u i : ℝ)) (fun i => (u i : ℝ)),
          ← inv_submatrix_equiv (toR A) e hD_posR.ne']
        change bform (toR A')⁻¹ (fun k => (u (e k) : ℝ)) (fun k => (u (e k) : ℝ)) = _
        rw [hu_elim]
      rw [hq_transfer]
      have hschur_u : bform (toR A')⁻¹ (Sum.elim (fun i => (x i : ℝ)) (fun _ => (y : ℝ)))
          (Sum.elim (fun i => (x i : ℝ)) (fun _ => (y : ℝ))) =
          bform (toR A₀)⁻¹ (fun i => (x i : ℝ)) (fun i => (x i : ℝ)) +
            ((y : ℝ) - bform (toR A₀)⁻¹ (fun i => (c i : ℝ)) (fun i => (x i : ℝ))) ^ 2 / s := by
        rw [hA'block]
        exact hschur.2.2 hs_pos.ne' (fun i => (x i : ℝ)) (y : ℝ)
      rw [hschur_u]
      -- Multiply target inequality by d > 0 to obtain a pure integer inequality
      suffices hint : d * (D - 1) ≤ D * bformInt A₀.adjugate x x +
          (d * y - bformInt A₀.adjugate c x) ^ 2 by
        have hR : ((d * (D - 1) : ℤ) : ℝ) ≤ ((D * bformInt A₀.adjugate x x +
            (d * y - bformInt A₀.adjugate c x) ^ 2 : ℤ) : ℝ) := by exact_mod_cast hint
        have hident : (d : ℝ) * ((D : ℝ) *
            (bform (toR A₀)⁻¹ (fun i => (x i : ℝ)) (fun i => (x i : ℝ)) +
              ((y : ℝ) - bform (toR A₀)⁻¹ (fun i => (c i : ℝ)) (fun i => (x i : ℝ))) ^ 2 / s)) =
            (D : ℝ) * (bformInt A₀.adjugate x x : ℝ) +
              ((d : ℝ) * (y : ℝ) - (bformInt A₀.adjugate c x : ℝ)) ^ 2 := by
          rw [bformInt_adjugate_eq A₀ hd_posR.ne' x x, bformInt_adjugate_eq A₀ hd_posR.ne' c x]
          have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
          have hDR : (D : ℝ) / s = (d : ℝ) := by
            rw [div_eq_iff hs_pos.ne', hDR_eq, mul_comm]
          calc (d : ℝ) * ((D : ℝ) *
                (bform (toR A₀)⁻¹ (fun i => (x i : ℝ)) (fun i => (x i : ℝ)) +
                  ((y : ℝ) - bform (toR A₀)⁻¹ (fun i => (c i : ℝ)) (fun i => (x i : ℝ))) ^ 2 / s))
              = (D : ℝ) * ((d : ℝ) * bform (toR A₀)⁻¹ (fun i => (x i : ℝ)) (fun i => (x i : ℝ))) +
                  (d : ℝ) * ((D : ℝ) / s) *
                    ((y : ℝ) - bform (toR A₀)⁻¹ (fun i => (c i : ℝ)) (fun i => (x i : ℝ))) ^ 2 := by ring
            _ = (D : ℝ) * ((d : ℝ) * bform (toR A₀)⁻¹ (fun i => (x i : ℝ)) (fun i => (x i : ℝ))) +
                  (d : ℝ) * (d : ℝ) *
                    ((y : ℝ) - bform (toR A₀)⁻¹ (fun i => (c i : ℝ)) (fun i => (x i : ℝ))) ^ 2 := by rw [hDR]
            _ = (D : ℝ) * ((d : ℝ) * bform (toR A₀)⁻¹ (fun i => (x i : ℝ)) (fun i => (x i : ℝ))) +
                  ((d : ℝ) * (y : ℝ) - (d : ℝ) * bform (toR A₀)⁻¹ (fun i => (c i : ℝ)) (fun i => (x i : ℝ))) ^ 2 := by ring
        have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        have hmul : (d : ℝ) * ((D - 1 : ℤ) : ℝ) ≤ (d : ℝ) * ((D : ℝ) *
            (bform (toR A₀)⁻¹ (fun i => (x i : ℝ)) (fun i => (x i : ℝ)) +
              ((y : ℝ) - bform (toR A₀)⁻¹ (fun i => (c i : ℝ)) (fun i => (x i : ℝ))) ^ 2 / s)) := by
          rw [hident]
          push_cast at hR ⊢
          exact hR
        exact le_of_mul_le_mul_left hmul hdR
      -- Prove the pure integer inequality by cases
      by_cases hx0 : x = 0
      · have hy0 : y ≠ 0 := by
          intro hy
          apply hu
          funext idx
          have hidx := e.apply_symm_apply idx
          rw [← hidx]
          cases hk : e.symm idx with
          | inl i => exact congrFun hx0 i
          | inr j => fin_cases j; exact hy
        have hy2 : 1 ≤ y ^ 2 := by
          rcases (by omega : y ≤ -1 ∨ 1 ≤ y) with h | h <;> nlinarith
        have hxx0 : bformInt A₀.adjugate x x = 0 := by simp [hx0, bformInt]
        have hcx0 : bformInt A₀.adjugate c x = 0 := by simp [hx0, bformInt]
        rw [hxx0, hcx0]
        nlinarith [mul_le_mul_of_nonneg_left hy2 (sq_nonneg d)]
      · have hxx_ge : d - 1 ≤ bformInt A₀.adjugate x x := by
          have h1 := hdual₀ x hx0
          rw [← bformInt_adjugate_eq A₀ hd_posR.ne' x x] at h1
          exact_mod_cast h1
        by_cases hDle : D ≤ d
        · have hsq : 0 ≤ (d * y - bformInt A₀.adjugate c x) ^ 2 := sq_nonneg _
          nlinarith
        · have hDeq : D = d + 1 := by omega
          by_cases hxx_big : d ≤ bformInt A₀.adjugate x x
          · have hsq : 0 ≤ (d * y - bformInt A₀.adjugate c x) ^ 2 := sq_nonneg _
            nlinarith
          · have hxx_eq : bformInt A₀.adjugate x x = d - 1 := by omega
            have hcc_eq : bformInt A₀.adjugate c c = d - 1 := by omega
            by_cases hdiff : d * y - bformInt A₀.adjugate c x ≠ 0
            · have hsq : 1 ≤ (d * y - bformInt A₀.adjugate c x) ^ 2 := by
                rcases (by omega : d * y - bformInt A₀.adjugate c x ≤ -1 ∨
                  1 ≤ d * y - bformInt A₀.adjugate c x) with h | h <;> nlinarith
              nlinarith
            · -- Impossible case: d * y = c^T adj(A₀) x with both norms equal to d - 1
              exfalso
              have hdiv_cx : bformInt A₀.adjugate c x = d * y := by omega
              have hinvPD : IsPD (toR A₀)⁻¹ := isPD_inv hA₀PD hd_posR.ne'
              have hd_ge2 : 2 ≤ d := by
                by_contra hlt2
                have hd1 : d = 1 := by omega
                have hxR_ne : (fun i => (x i : ℝ)) ≠ 0 := by
                  intro h0
                  apply hx0
                  funext i
                  have h0i : (x i : ℝ) = 0 := by simpa using congrFun h0 i
                  exact Int.cast_eq_zero.mp h0i
                have hpos := hinvPD.2 (fun i => (x i : ℝ)) hxR_ne
                have hzero : (d : ℝ) * bform (toR A₀)⁻¹ (fun i => (x i : ℝ)) (fun i => (x i : ℝ)) = 0 := by
                  rw [← bformInt_adjugate_eq A₀ hd_posR.ne' x x, hxx_eq, hd1]
                  norm_num
                rw [hd1] at hzero
                norm_num at hzero
                linarith
              have hcs := bform_cauchy_schwarz hinvPD (fun i => (c i : ℝ)) (fun i => (x i : ℝ))
              have hcs_int : (bformInt A₀.adjugate c x) ^ 2 ≤
                  bformInt A₀.adjugate c c * bformInt A₀.adjugate x x := by
                have hmul : ((bformInt A₀.adjugate c x : ℝ)) ^ 2 ≤
                    (bformInt A₀.adjugate c c : ℝ) * (bformInt A₀.adjugate x x : ℝ) := by
                  rw [bformInt_adjugate_eq A₀ hd_posR.ne' c x,
                    bformInt_adjugate_eq A₀ hd_posR.ne' c c,
                    bformInt_adjugate_eq A₀ hd_posR.ne' x x]
                  have h1 := mul_le_mul_of_nonneg_left hcs (sq_nonneg (d : ℝ))
                  linarith
                exact_mod_cast hmul
              rw [hcc_eq, hxx_eq, hdiv_cx] at hcs_int
              have hy_zero : y = 0 := by
                by_contra hy_ne
                have hy2 : 1 ≤ y ^ 2 := by
                  rcases (by omega : y ≤ -1 ∨ 1 ≤ y) with h | h <;> nlinarith
                have hdiff_nn : 0 ≤ d ^ 2 * (y ^ 2 - 1) := mul_nonneg (sq_nonneg d) (by omega)
                have hdiff_eq : (d * y) ^ 2 - d ^ 2 = d ^ 2 * (y ^ 2 - 1) := by ring
                nlinarith
              have hcx_zero : bformInt A₀.adjugate c x = 0 := by rw [hdiv_cx, hy_zero, mul_zero]
              have hcxR_zero : bform (toR A₀)⁻¹ (fun i => (c i : ℝ)) (fun i => (x i : ℝ)) = 0 := by
                have h := bformInt_adjugate_eq A₀ hd_posR.ne' c x
                rw [hcx_zero, Int.cast_zero] at h
                have hdR_ne : (A₀.det : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
                exact (mul_eq_zero.mp h.symm).resolve_left hdR_ne
              have hccR : bform (toR A₀)⁻¹ (fun i => (c i : ℝ)) (fun i => (c i : ℝ)) =
                  ((d - 1 : ℤ) : ℝ) / (d : ℝ) := by
                have h := bformInt_adjugate_eq A₀ hd_posR.ne' c c
                rw [hcc_eq] at h
                have hdR_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
                rw [eq_div_iff hdR_ne, mul_comm]
                exact h.symm
              have hxxR : bform (toR A₀)⁻¹ (fun i => (x i : ℝ)) (fun i => (x i : ℝ)) =
                  ((d - 1 : ℤ) : ℝ) / (d : ℝ) := by
                have h := bformInt_adjugate_eq A₀ hd_posR.ne' x x
                rw [hxx_eq] at h
                have hdR_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
                rw [eq_div_iff hdR_ne, mul_comm]
                exact h.symm
              -- Border A₀ with columns c and x to get an integer matrix with det = (d - 1)^2 / d
              let B_int : Matrix (Fin m) (Fin 2) ℤ := Matrix.of fun i j => if j = 0 then c i else x i
              let K_int : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) ℤ :=
                Matrix.fromBlocks A₀ B_int B_intᵀ 0
              let B_R : Matrix (Fin m) (Fin 2) ℝ := toR B_int
              have hK_eq : toR K_int = Matrix.fromBlocks (toR A₀) B_R B_Rᵀ 0 := by
                ext (i | i) (j | j) <;> simp [K_int, B_R, toR]
              have hu₀ : IsUnit (toR A₀).det := isUnit_iff_ne_zero.mpr hd_posR.ne'
              letI : Invertible (toR A₀) :=
                ⟨(toR A₀)⁻¹, Matrix.nonsing_inv_mul _ hu₀, Matrix.mul_nonsing_inv _ hu₀⟩
              let S : Matrix (Fin 2) (Fin 2) ℝ := 0 - B_Rᵀ * (toR A₀)⁻¹ * B_R
              have hKdet : (toR K_int).det = (toR A₀).det * S.det := by
                rw [hK_eq, Matrix.det_fromBlocks₁₁]
                rfl
              have hS_calc : ∀ p q : Fin 2, S p q =
                  - bform (toR A₀)⁻¹ (fun i => B_R i p) (fun i => B_R i q) := by
                intro p q
                change (0 : ℝ) - (B_Rᵀ * (toR A₀)⁻¹ * B_R) p q =
                  - bform (toR A₀)⁻¹ (fun i => B_R i p) (fun i => B_R i q)
                rw [zero_sub]
                congr 1
                simp only [Matrix.mul_apply, Matrix.transpose_apply, bform, Finset.sum_mul]
                rw [Finset.sum_comm]
              have hB0 : (fun i => B_R i 0) = (fun i => (c i : ℝ)) := by
                funext i; simp [B_R, B_int, toR]
              have hB1 : (fun i => B_R i 1) = (fun i => (x i : ℝ)) := by
                funext i; simp [B_R, B_int, toR]
              have hS00 : S 0 0 = -(((d - 1 : ℤ) : ℝ) / (d : ℝ)) := by
                rw [hS_calc, hB0, hccR]
              have hS11 : S 1 1 = -(((d - 1 : ℤ) : ℝ) / (d : ℝ)) := by
                rw [hS_calc, hB1, hxxR]
              have hS01 : S 0 1 = 0 := by
                rw [hS_calc, hB0, hB1, hcxR_zero, neg_zero]
              have hS10 : S 1 0 = 0 := by
                rw [hS_calc, hB0, hB1, bform_comm hinvPD.1, hcxR_zero, neg_zero]
              rw [det_toR, det_toR, Matrix.det_fin_two, hS00, hS11, hS01, hS10] at hKdet
              have hdR_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
              have hmulK : (d : ℝ) * (K_int.det : ℝ) = ((d - 1 : ℤ) : ℝ) ^ 2 := by
                rw [hKdet]
                field_simp [hdR_ne]
                ring
              have hmulK_int : d * K_int.det = (d - 1) ^ 2 := by exact_mod_cast hmulK
              have hdvd1 : d ∣ 1 := ⟨K_int.det - d + 2, by linear_combination -hmulK_int⟩
              have hd_le1 : d ≤ 1 := Int.le_of_dvd (by norm_num) hdvd1
              omega

/-! ### Part 5: Cauchy-Schwarz lower bound on 1^T A^{-1} 1 and component decomposition -/

private lemma offdiag_le_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hPD : IsPD (toR A)) (hdiag : ∀ i, A i i = 2) {i j : Fin n} (hij : i ≠ j) : A i j ≤ 1 := by
  let x : Fin n → ℝ := fun k => if k = i then 1 else if k = j then -1 else 0
  have hx : x ≠ 0 := by
    intro h0
    have := congrFun h0 i
    simp [x] at this
  have hpos := hPD.2 x hx
  have hval : bform (toR A) x x = 4 - 2 * (A i j : ℝ) := by
    unfold bform
    have hinner : ∀ a : Fin n,
        (∑ b : Fin n, x a * (toR A) a b * x b) =
          x a * (toR A) a i - x a * (toR A) a j := by
      intro a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hj_mem]
      have hrest : ∑ b ∈ (Finset.univ.erase i).erase j, x a * (toR A) a b * x b = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        have hbi : b ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        have hbj : b ≠ j := (Finset.mem_erase.mp hb).1
        simp [x, hbi, hbj]
      rw [hrest, add_zero]
      simp [x, hij.symm]
      ring
    simp_rw [hinner]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have hrest : ∑ a ∈ (Finset.univ.erase i).erase j, (x a * (toR A) a i - x a * (toR A) a j) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      have haj : a ≠ j := (Finset.mem_erase.mp ha).1
      simp [x, hai, haj]
    rw [hrest, add_zero]
    have hji : (toR A) j i = (toR A) i j := hPD.1 j i
    simp only [toR, Matrix.map_apply] at hji
    simp only [x, if_pos rfl, if_neg hij.symm, toR, Matrix.map_apply, hdiag, hji]
    push_cast
    ring
  rw [hval] at hpos
  have hlt : (A i j : ℝ) < 2 := by linarith
  have hlt_int : A i j < 2 := by exact_mod_cast hlt
  omega

private lemma ones_inv_lower_bound {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    (hPD : IsPD (toR A)) (hdiag : ∀ i, A i i = 2) :
    (n : ℝ) / ((n : ℝ) + 1) ≤ bform (toR A)⁻¹ (fun _ => 1) (fun _ => 1) := by
  have hdet_pos : 0 < (toR A).det := isPD_det_pos (toR A) hPD
  have hu : IsUnit (toR A).det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  have hR : toR A * (toR A)⁻¹ = 1 := Matrix.mul_nonsing_inv (toR A) hu
  let ones : Fin n → ℝ := fun _ => 1
  have hones_ne : ones ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, by omega⟩
    norm_num [ones] at this
  let v : Fin n → ℝ := (toR A)⁻¹.mulVec ones
  have hAv : (toR A).mulVec v = ones := by
    simp only [v, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  have hcs := bform_cauchy_schwarz hPD ones v
  have h1v : bform (toR A) ones v = (n : ℝ) := by
    rw [bform_eq_dot_mulVec, hAv]
    simp [ones]
  have hvv : bform (toR A) v v = bform (toR A)⁻¹ ones ones := by
    rw [bform_eq_dot_mulVec, hAv, bform_eq_dot_mulVec]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h11_pos : 0 < bform (toR A) ones ones := hPD.2 ones hones_ne
  have h11_le : bform (toR A) ones ones ≤ (n : ℝ) * ((n : ℝ) + 1) := by
    unfold bform
    have hrow : ∀ i : Fin n,
        (∑ j : Fin n, ones i * (toR A) i j * ones j) ≤ (n : ℝ) + 1 := by
      intro i
      have hle : (∑ j : Fin n, ones i * (toR A) i j * ones j) ≤
          ∑ j : Fin n, (if j = i then (2 : ℝ) else 1) := by
        apply Finset.sum_le_sum
        intro j _
        simp only [ones, one_mul, mul_one, toR, Matrix.map_apply]
        by_cases hji : j = i
        · subst hji; simp [hdiag]
        · rw [if_neg hji]
          exact_mod_cast offdiag_le_one A hPD hdiag (Ne.symm hji)
      have hsum : (∑ j : Fin n, (if j = i then (2 : ℝ) else 1)) = (n : ℝ) + 1 := by
        have hsplit : ∀ j : Fin n, (if j = i then (2 : ℝ) else 1) =
            1 + (if j = i then (1 : ℝ) else 0) := by
          intro j; split_ifs <;> norm_num
        simp_rw [hsplit, Finset.sum_add_distrib]
        simp
      exact hle.trans_eq hsum
    calc ∑ i : Fin n, ∑ j : Fin n, ones i * (toR A) i j * ones j
        ≤ ∑ _i : Fin n, ((n : ℝ) + 1) := Finset.sum_le_sum fun i _ => hrow i
      _ = (n : ℝ) * ((n : ℝ) + 1) := by simp; ring
  rw [h1v, hvv] at hcs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinv_nn : 0 ≤ bform (toR A)⁻¹ ones ones :=
    bform_nonneg (isPD_inv hPD hdet_pos.ne') ones
  rw [div_le_iff₀ hnp1_pos]
  have hmul : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) + 1) * bform (toR A)⁻¹ ones ones :=
    hcs.trans (mul_le_mul_of_nonneg_right h11_le hinv_nn)
  have hmul' : (n : ℝ) * (n : ℝ) ≤ (n : ℝ) * (bform (toR A)⁻¹ ones ones * ((n : ℝ) + 1)) := by
    linarith [sq (n : ℝ)]
  exact le_of_mul_le_mul_left hmul' hn_pos

private def prodPlusOne (L : List ℕ) : ℕ := (L.map (· + 1)).prod

private def numSum : List ℕ → ℕ
  | [] => 0
  | s :: rest => s * prodPlusOne rest + (s + 1) * numSum rest

private lemma prodPlusOne_append (L₁ L₂ : List ℕ) :
    prodPlusOne (L₁ ++ L₂) = prodPlusOne L₁ * prodPlusOne L₂ := by
  simp [prodPlusOne]

private lemma prodPlusOne_mul_sum (L : List ℕ) :
    (prodPlusOne L : ℝ) * (L.map (fun (s : ℕ) => (s : ℝ) / ((s : ℝ) + 1))).sum =
      (numSum L : ℝ) := by
  induction L with
  | nil => simp [prodPlusOne, numSum]
  | cons s rest ih =>
    have hsp : (s : ℝ) + 1 ≠ 0 := by positivity
    simp only [prodPlusOne, numSum, List.map_cons, List.prod_cons, List.sum_cons]
    have hprod_eq : (List.map (· + 1) rest).prod = prodPlusOne rest := rfl
    rw [hprod_eq]
    push_cast
    rw [mul_add]
    have h1 : ((s : ℝ) + 1) * (prodPlusOne rest : ℝ) * ((s : ℝ) / ((s : ℝ) + 1)) =
        (s : ℝ) * (prodPlusOne rest : ℝ) := by
      field_simp [hsp]
    have h2 : ((s : ℝ) + 1) * (prodPlusOne rest : ℝ) *
        (rest.map (fun (t : ℕ) => (t : ℝ) / ((t : ℝ) + 1))).sum =
        ((s : ℝ) + 1) * (numSum rest : ℝ) := by
      rw [mul_assoc, ih]
    rw [h1, h2]

private lemma component_decomposition : ∀ (n : ℕ), 1 ≤ n →
    ∀ (A : Matrix (Fin n) (Fin n) ℤ),
      IsPD (toR A) → (∀ i, A i i = 2) →
      ∃ L : List ℕ, (∀ s ∈ L, 1 ≤ s) ∧ L.sum = n ∧
        (A.det : ℝ) ≤ (prodPlusOne L : ℝ) ∧
        (L.map (fun (s : ℕ) => (s : ℝ) / ((s : ℝ) + 1))).sum ≤
          bform (toR A)⁻¹ (fun _ => 1) (fun _ => 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn A hPD hdiag
    by_cases hconn : IsMatConnected A
    · obtain ⟨hdet_le, _⟩ := connected_det_and_dual_bound n hn A hPD hdiag hconn
      refine ⟨[n], by simp [hn], by simp, ?_, ?_⟩
      · simp only [prodPlusOne, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        exact_mod_cast hdet_le
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact ones_inv_lower_bound hn A hPD hdiag
    · -- Split into two disjoint nonempty blocks
      classical
      unfold IsMatConnected at hconn
      push_neg at hconn
      obtain ⟨i₀, j₀, hnot⟩ := hconn
      let S : Finset (Fin n) :=
        Finset.univ.filter (fun k : Fin n => Relation.ReflTransGen (matAdj A) i₀ k)
      have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
      have hj₀S : j₀ ∉ S := fun h => hnot (Finset.mem_filter.mp h).2
      have hS_pos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨i₀, hi₀S⟩
      have hS_lt : S.card < n := by
        have hss : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, fun h => hj₀S (h ▸ Finset.mem_univ j₀)⟩
        simpa using Finset.card_lt_card hss
      have hzero_cross : ∀ i ∈ S, ∀ j ∉ S, A i j = 0 := by
        intro i hi j hj
        by_contra hnz
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        have hreach : Relation.ReflTransGen (matAdj A) i₀ j :=
          .tail (Finset.mem_filter.mp hi).2 ⟨hij, hnz⟩
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩)
      have hsymInt : ∀ i j, A i j = A j i := fun i j => by
        have h := hPD.1 i j
        simp only [toR, Matrix.map_apply] at h
        exact_mod_cast h
      set n₁ := S.card
      set n₂ := n - S.card
      have hn₁ : 1 ≤ n₁ := hS_pos
      have hn₂ : 1 ≤ n₂ := by omega
      have hn₁_lt : n₁ < n := hS_lt
      have hn₂_lt : n₂ < n := by omega
      let e₁ : Fin n₁ ≃ {x : Fin n // x ∈ S} := (S.equivFinOfCardEq rfl).symm
      have hcompl : Fintype.card {x : Fin n // x ∉ S} = n₂ := by
        simp [Fintype.card_subtype_compl, n₂]
      let e₂ : Fin n₂ ≃ {x : Fin n // x ∉ S} := (Fintype.equivFinOfCardEq hcompl).symm
      let e : Fin n₁ ⊕ Fin n₂ ≃ Fin n := (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S))
      let A' : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℤ := A.submatrix e e
      let A₁ : Matrix (Fin n₁) (Fin n₁) ℤ := A'.submatrix Sum.inl Sum.inl
      let A₂ : Matrix (Fin n₂) (Fin n₂) ℤ := A'.submatrix Sum.inr Sum.inr
      have hA'R : toR A' = (toR A).submatrix e e := rfl
      have hA'PD : IsPD (toR A') := by rw [hA'R]; exact isPD_submatrix_equiv hPD e
      have hA₁PD : IsPD (toR A₁) := isPD_submatrix_inl hA'PD
      have hA₂PD : IsPD (toR A₂) := isPD_submatrix_inr hA'PD
      have hA'block : toR A' = Matrix.fromBlocks (toR A₁) 0 0 (toR A₂) := by
        ext (i | i) (j | j)
        · rfl
        · simp only [toR, Matrix.map_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, A',
            Matrix.submatrix_apply]
          have h0 := hzero_cross (e (.inl i)) (e₁ i).property (e (.inr j)) (e₂ j).property
          simp [h0]
        · simp only [toR, Matrix.map_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, A',
            Matrix.submatrix_apply]
          have h0 := hzero_cross (e (.inl j)) (e₁ j).property (e (.inr i)) (e₂ i).property
          rw [hsymInt (e (.inr i)) (e (.inl j))]
          simp [h0]
        · rfl
      have hd₁_pos : 0 < (toR A₁).det := isPD_det_pos (toR A₁) hA₁PD
      have hd₂_pos : 0 < (toR A₂).det := isPD_det_pos (toR A₂) hA₂PD
      have hd_pos : 0 < (toR A).det := isPD_det_pos (toR A) hPD
      have hu₁ : IsUnit (toR A₁).det := isUnit_iff_ne_zero.mpr hd₁_pos.ne'
      have hu₂ : IsUnit (toR A₂).det := isUnit_iff_ne_zero.mpr hd₂_pos.ne'
      letI : Invertible (toR A₁) :=
        ⟨(toR A₁)⁻¹, Matrix.nonsing_inv_mul _ hu₁, Matrix.mul_nonsing_inv _ hu₁⟩
      have hdet_split : (A.det : ℝ) = (A₁.det : ℝ) * (A₂.det : ℝ) := by
        have h1 : (toR A').det = (toR A₁).det * (toR A₂).det := by
          rw [hA'block, Matrix.det_fromBlocks₁₁]
          simp
        rw [det_toR, Matrix.det_submatrix_equiv_self, det_toR, det_toR] at h1
        exact h1
      have hinv_split : (toR A')⁻¹ = Matrix.fromBlocks (toR A₁)⁻¹ 0 0 (toR A₂)⁻¹ := by
        have hdet' : (toR A').det ≠ 0 := by rw [hA'R, Matrix.det_submatrix_equiv_self]; exact hd_pos.ne'
        have hu' : IsUnit (toR A').det := isUnit_iff_ne_zero.mpr hdet'
        have hmul : toR A' * Matrix.fromBlocks (toR A₁)⁻¹ 0 0 (toR A₂)⁻¹ = 1 := by
          rw [hA'block, Matrix.fromBlocks_multiply]
          simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
            Matrix.mul_nonsing_inv _ hu₁, Matrix.mul_nonsing_inv _ hu₂, Matrix.fromBlocks_one]
        calc (toR A')⁻¹ = (toR A')⁻¹ * 1 := (Matrix.mul_one _).symm
          _ = (toR A')⁻¹ * (toR A' * Matrix.fromBlocks (toR A₁)⁻¹ 0 0 (toR A₂)⁻¹) := by rw [hmul]
          _ = ((toR A')⁻¹ * toR A') * Matrix.fromBlocks (toR A₁)⁻¹ 0 0 (toR A₂)⁻¹ := (Matrix.mul_assoc _ _ _).symm
          _ = 1 * Matrix.fromBlocks (toR A₁)⁻¹ 0 0 (toR A₂)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hu']
          _ = Matrix.fromBlocks (toR A₁)⁻¹ 0 0 (toR A₂)⁻¹ := Matrix.one_mul _
      have hquad_split : bform (toR A)⁻¹ (fun _ => 1) (fun _ => 1) =
          bform (toR A₁)⁻¹ (fun _ => 1) (fun _ => 1) +
          bform (toR A₂)⁻¹ (fun _ => 1) (fun _ => 1) := by
        rw [← bform_submatrix_equiv (toR A)⁻¹ e (fun _ => 1) (fun _ => 1),
          ← inv_submatrix_equiv (toR A) e hd_pos.ne']
        change bform (toR A')⁻¹ (fun _ => 1) (fun _ => 1) = _
        rw [hinv_split]
        unfold bform
        simp [Fintype.sum_sum_type]
      obtain ⟨L₁, hL₁pos, hL₁sum, hL₁det, hL₁inv⟩ := ih n₁ hn₁_lt hn₁ A₁ hA₁PD (fun i => hdiag (e (.inl i)))
      obtain ⟨L₂, hL₂pos, hL₂sum, hL₂det, hL₂inv⟩ := ih n₂ hn₂_lt hn₂ A₂ hA₂PD (fun i => hdiag (e (.inr i)))
      refine ⟨L₁ ++ L₂, ?_, ?_, ?_, ?_⟩
      · intro s hs
        rcases List.mem_append.mp hs with h | h
        · exact hL₁pos s h
        · exact hL₂pos s h
      · rw [List.sum_append, hL₁sum, hL₂sum]
        omega
      · rw [hdet_split, prodPlusOne_append, Nat.cast_mul]
        have h1pos : (0 : ℝ) < (A₁.det : ℝ) := by rw [← det_toR]; exact hd₁_pos
        have h2pos : (0 : ℝ) < (A₂.det : ℝ) := by rw [← det_toR]; exact hd₂_pos
        exact mul_le_mul hL₁det hL₂det h2pos.le (le_trans h1pos.le hL₁det)
      · rw [List.map_append, List.sum_append, hquad_split]
        linarith

/-! ### Part 6: Exact composition check for n = 7 -/

private def compsFuel : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | fuel + 1, n + 1 => (List.range (n + 1)).flatMap fun i =>
      (compsFuel fuel (n - i)).map fun L => (i + 1) :: L

private lemma mem_compsFuel : ∀ fuel n L, n ≤ fuel → (∀ s ∈ L, 1 ≤ s) → L.sum = n →
    L ∈ compsFuel fuel n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n L hle hpos hsum
    have hn0 : n = 0 := by omega
    subst hn0
    cases L with
    | nil => simp [compsFuel]
    | cons s rest =>
      have hs1 : 1 ≤ s := hpos s (List.mem_cons_self ..)
      simp only [List.sum_cons] at hsum
      omega
  | succ fuel ih =>
    intro n L hle hpos hsum
    cases L with
    | nil =>
      simp at hsum
      subst hsum
      simp [compsFuel]
    | cons s rest =>
      have hs1 : 1 ≤ s := hpos s (List.mem_cons_self ..)
      simp only [List.sum_cons] at hsum
      cases n with
      | zero => omega
      | succ m =>
        simp only [compsFuel, List.mem_flatMap, List.mem_range, List.mem_map]
        refine ⟨s - 1, by omega, rest, ?_, ?_⟩
        · apply ih (m - (s - 1)) rest (by omega)
          · intro t ht; exact hpos t (List.mem_cons_of_mem _ ht)
          · omega
        · congr 1
          omega

private lemma comps_seven_bound : ∀ L ∈ compsFuel 7 7, 4 * prodPlusOne L ≤ 84 + numSum L := by
  have h : (compsFuel 7 7).all (fun L => decide (4 * prodPlusOne L ≤ 84 + numSum L)) = true := rfl
  intro L hL
  exact of_decide_eq_true (List.all_eq_true.mp h L hL)

/-! ### Part 7: Order-7 maximum determinant theorem -/

private theorem order_seven (M : Matrix (Fin 7) (Fin 7) ℤ)
    (entry : ∀ i j, M i j ∈ ({-1, 0, 1} : Set ℤ)) : M.det ≤ 576 := by
  obtain ⟨N, binary, hMN⟩ := binary_completion M entry
  apply hMN.trans
  by_contra! hbig
  obtain ⟨k, hk⟩ := binary_dvd_seven N binary
  have hNge : 640 ≤ N.det := by omega
  -- Normalize row products to +1 using oddness of 7
  let q : Fin 7 → ℤ := fun i => ∏ j : Fin 7, N i j
  have hq : ∀ i : Fin 7, q i = 1 ∨ q i = -1 := fun i =>
    (signs_prod_and_mod4 Finset.univ (fun j => N i j) (fun j _ => binary i j)).1
  let N' : Matrix (Fin 7) (Fin 7) ℤ := diagonal q * N
  have hN'_entry : ∀ i j : Fin 7, N' i j = q i * N i j := fun i j => by
    simp [N', diagonal_mul]
  have hN'_bin : ∀ i j : Fin 7, N' i j = 1 ∨ N' i j = -1 := fun i j => by
    rw [hN'_entry]
    rcases hq i with h1 | h1 <;> rcases binary i j with h2 | h2 <;> simp [h1, h2]
  have hN'_row_prod : ∀ i : Fin 7, (∏ j : Fin 7, N' i j) = 1 := fun i => by
    simp_rw [hN'_entry, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change q i ^ 7 * q i = 1
    rcases hq i with h1 | h1 <;> rw [h1] <;> norm_num
  have hq_prod : (∏ i : Fin 7, q i) = 1 ∨ (∏ i : Fin 7, q i) = -1 :=
    (signs_prod_and_mod4 Finset.univ q (fun i _ => hq i)).1
  have hN'_det_sq : N'.det ^ 2 = N.det ^ 2 := by
    rw [show N'.det = (diagonal q).det * N.det from det_mul _ _, det_diagonal]
    rcases hq_prod with h1 | h1 <;> rw [h1] <;> ring
  have hN'_det_ne : (N'.det : ℝ) ≠ 0 := by
    have hsq : (409600 : ℤ) ≤ N'.det ^ 2 := by rw [hN'_det_sq]; nlinarith
    intro h0
    have h0' : N'.det = 0 := by exact_mod_cast h0
    rw [h0'] at hsq
    omega
  -- Construct Gram matrix G = N' * N'^T and reduced matrix H = (G + J) / 4
  let G : Matrix (Fin 7) (Fin 7) ℤ := N' * N'ᵀ
  have hG_entry : ∀ i j : Fin 7, G i j = ∑ k : Fin 7, N' i k * N' j k := fun i j => by
    simp [G, Matrix.mul_apply, Matrix.transpose_apply]
  have hG_sym : ∀ i j : Fin 7, G i j = G j i := fun i j => by
    rw [hG_entry, hG_entry]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hG_diag : ∀ i : Fin 7, G i i = 7 := fun i => by
    rw [hG_entry]
    have hsq : ∀ k : Fin 7, N' i k * N' i k = 1 := fun k => by
      rcases hN'_bin i k with h | h <;> simp [h]
    simp [hsq]
  have hG_dvd4 : ∀ i j : Fin 7, 4 ∣ G i j + 1 := fun i j => by
    rw [hG_entry]
    let f : Fin 7 → ℤ := fun k => N' i k * N' j k
    have hf : ∀ k ∈ (Finset.univ : Finset (Fin 7)), f k = 1 ∨ f k = -1 := fun k _ => by
      rcases hN'_bin i k with h1 | h1 <;> rcases hN'_bin j k with h2 | h2 <;> simp [f, h1, h2]
    have hfp : (∏ k : Fin 7, f k) = 1 := by
      simp only [f, Finset.prod_mul_distrib, hN'_row_prod, one_mul]
    obtain ⟨t, ht⟩ := (signs_prod_and_mod4 Finset.univ f hf).2.1 hfp
    simp only [Finset.card_univ, Fintype.card_fin] at ht
    dsimp only [f] at ht
    norm_num at ht
    exact ⟨t + 2, by linarith⟩
  let H : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of fun i j => (G i j + 1) / 4
  have h4H : ∀ i j : Fin 7, 4 * H i j = G i j + 1 := fun i j => by
    simp only [H, Matrix.of_apply]
    exact Int.mul_ediv_cancel' (hG_dvd4 i j)
  have hH_diag : ∀ i : Fin 7, H i i = 2 := fun i => by
    have h := h4H i i
    rw [hG_diag i] at h
    omega
  have hG_toR : toR G = toR N' * (toR N')ᵀ := by
    ext i j
    simp only [toR, G, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply]
    push_cast
    rfl
  have hG_detR : (toR G).det = (N.det : ℝ) ^ 2 := by
    rw [hG_toR, Matrix.det_mul, Matrix.det_transpose, det_toR]
    have hsq : ((N'.det : ℝ)) ^ 2 = (N.det : ℝ) ^ 2 := by exact_mod_cast hN'_det_sq
    linarith [sq (N'.det : ℝ)]
  have hG_PD : IsPD (toR G) := by
    refine ⟨fun i j => by simp only [toR, Matrix.map_apply, hG_sym i j], fun x hx => ?_⟩
    have hsum_sq : bform (toR G) x x = ∑ k : Fin 7, (∑ i : Fin 7, x i * (toR N') i k) ^ 2 := by
      unfold bform
      rw [hG_toR]
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have h1 : ∀ i : Fin 7, (∑ j : Fin 7, x i * (∑ k : Fin 7, (toR N') i k * (toR N') j k) * x j) =
          ∑ k : Fin 7, ∑ j : Fin 7, (x i * (toR N') i k) * (x j * (toR N') j k) := by
        intro i
        have hswap : ∀ j : Fin 7,
            x i * (∑ k : Fin 7, (toR N') i k * (toR N') j k) * x j =
              ∑ k : Fin 7, (x i * (toR N') i k) * (x j * (toR N') j k) := by
          intro j
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _
          ring
        simp_rw [hswap]
        exact Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    rw [hsum_sq]
    have hnn : ∀ k ∈ (Finset.univ : Finset (Fin 7)), 0 ≤ (∑ i : Fin 7, x i * (toR N') i k) ^ 2 :=
      fun k _ => sq_nonneg _
    by_contra hnotpos
    push_neg at hnotpos
    have hzero : ∑ k : Fin 7, (∑ i : Fin 7, x i * (toR N') i k) ^ 2 = 0 :=
      le_antisymm hnotpos (Finset.sum_nonneg hnn)
    have hall : ∀ k : Fin 7, ∑ i : Fin 7, x i * (toR N') i k = 0 := fun k => by
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero k (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp hk0
    have hmul0 : (toR N')ᵀ.mulVec x = 0 := by
      funext k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      rw [← hall k]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hdetT : (toR N')ᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose, det_toR]
      exact hN'_det_ne
    have hinvL : (toR N')ᵀ⁻¹ * (toR N')ᵀ = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetT)
    have hx0 : x = 0 := by
      calc x = (1 : Matrix (Fin 7) (Fin 7) ℝ).mulVec x := (Matrix.one_mulVec x).symm
        _ = ((toR N')ᵀ⁻¹ * (toR N')ᵀ).mulVec x := by rw [hinvL]
        _ = (toR N')ᵀ⁻¹.mulVec ((toR N')ᵀ.mulVec x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (toR N')ᵀ⁻¹.mulVec 0 := by rw [hmul0]
        _ = 0 := Matrix.mulVec_zero _
    exact hx hx0
  have hH_PD : IsPD (toR H) := by
    refine ⟨fun i j => ?_, fun x hx => ?_⟩
    · have hi := h4H i j
      have hj := h4H j i
      rw [hG_sym i j] at hi
      have heq : H i j = H j i := by omega
      simp [toR, heq]
    · have h4q : 4 * bform (toR H) x x = bform (toR G) x x + (∑ i : Fin 7, x i) ^ 2 := by
        unfold bform
        have hsq : (∑ i : Fin 7, x i) ^ 2 = ∑ i : Fin 7, ∑ j : Fin 7, x i * 1 * x j := by
          rw [sq, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        rw [hsq, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have h4R : 4 * (H i j : ℝ) = (G i j : ℝ) + 1 := by exact_mod_cast h4H i j
        simp only [toR, Matrix.map_apply]
        linear_combination x i * x j * h4R
      have hGpos := hG_PD.2 x hx
      have hsq_nn : 0 ≤ (∑ i : Fin 7, x i) ^ 2 := sq_nonneg _
      linarith
  -- Compute det(M_8) two ways via block Schur complements
  let c₁ : Matrix (Fin 7) (Fin 1) ℝ := Matrix.of fun _ _ => 1
  let r₁ : Matrix (Fin 1) (Fin 7) ℝ := Matrix.of fun _ _ => 1
  let f4 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 4
  let f4_inv : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => (1 / 4 : ℝ)
  have hf4L : f4_inv * f4 = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [f4_inv, f4, Matrix.mul_apply]
  have hf4R : f4 * f4_inv = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [f4_inv, f4, Matrix.mul_apply]
  letI : Invertible f4 := ⟨f4_inv, hf4L, hf4R⟩
  let M1 : Matrix (Fin 1 ⊕ Fin 7) (Fin 1 ⊕ Fin 7) ℝ := Matrix.fromBlocks f4 r₁ c₁ (toR H)
  let M2 : Matrix (Fin 7 ⊕ Fin 1) (Fin 7 ⊕ Fin 1) ℝ := Matrix.fromBlocks (toR H) c₁ r₁ f4
  have hM2_eq : M2 = M1.submatrix (Equiv.sumComm (Fin 7) (Fin 1)) (Equiv.sumComm (Fin 7) (Fin 1)) := by
    ext (i | i) (j | j) <;> rfl
  have hM1_det : M1.det = (N.det : ℝ) ^ 2 / 4096 := by
    change (Matrix.fromBlocks f4 r₁ c₁ (toR H)).det = _
    rw [Matrix.det_fromBlocks₁₁]
    have hf4det : f4.det = 4 := by rw [Matrix.det_fin_one]; rfl
    have hschur_eq : toR H - c₁ * ⅟f4 * r₁ = (1 / 4 : ℝ) • toR G := by
      ext i j
      change (toR H) i j - (c₁ * f4_inv * r₁) i j = (1 / 4 : ℝ) * (toR G) i j
      simp only [c₁, f4_inv, r₁, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
        toR, Matrix.map_apply]
      have h4R : 4 * (H i j : ℝ) = (G i j : ℝ) + 1 := by exact_mod_cast h4H i j
      linarith
    rw [hf4det, hschur_eq, Matrix.det_smul, Fintype.card_fin, hG_detR]
    ring
  have hH_det_pos : 0 < (toR H).det := isPD_det_pos (toR H) hH_PD
  have hM2_det : M2.det = (H.det : ℝ) * (4 - bform (toR H)⁻¹ (fun _ => 1) (fun _ => 1)) := by
    have hsc := block_schur_det_and_quad (toR H) (fun _ => 1) 4 hH_PD hH_det_pos.ne'
    have h1 : M2.det = (toR H).det * (4 - bform (toR H)⁻¹ (fun _ => 1) (fun _ => 1)) := hsc.1
    rw [det_toR] at h1
    exact h1
  have hM_eq : M2.det = M1.det := by rw [hM2_eq, Matrix.det_submatrix_equiv_self]
  have hM_ge100 : (100 : ℝ) ≤ (H.det : ℝ) * (4 - bform (toR H)⁻¹ (fun _ => 1) (fun _ => 1)) := by
    rw [← hM2_det, hM_eq, hM1_det]
    have hNgeR : (640 : ℝ) ≤ (N.det : ℝ) := by exact_mod_cast hNge
    nlinarith
  -- Apply component decomposition and the exact composition bound for n = 7
  obtain ⟨L, hLpos, hLsum, hLdet, hLinv⟩ := component_decomposition 7 (by decide) H hH_PD hH_diag
  have hH_det_pos' : (0 : ℝ) < (H.det : ℝ) := by rw [← det_toR]; exact hH_det_pos
  have hfac_pos : 0 < 4 - bform (toR H)⁻¹ (fun _ => 1) (fun _ => 1) := by
    by_contra hle
    push_neg at hle
    have hprod_le : (H.det : ℝ) * (4 - bform (toR H)⁻¹ (fun _ => 1) (fun _ => 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hH_det_pos'.le hle
    linarith
  have hupper1 : (H.det : ℝ) * (4 - bform (toR H)⁻¹ (fun _ => 1) (fun _ => 1)) ≤
      (prodPlusOne L : ℝ) * (4 - (L.map (fun (s : ℕ) => (s : ℝ) / ((s : ℝ) + 1))).sum) := by
    apply mul_le_mul hLdet (by linarith) hfac_pos.le (le_trans hH_det_pos'.le hLdet)
  have hupper2 : (prodPlusOne L : ℝ) * (4 - (L.map (fun (s : ℕ) => (s : ℝ) / ((s : ℝ) + 1))).sum) ≤ 84 := by
    have hmem : L ∈ compsFuel 7 7 := mem_compsFuel 7 7 L le_rfl hLpos hLsum
    have hnat : 4 * prodPlusOne L ≤ 84 + numSum L := comps_seven_bound L hmem
    have hR : 4 * (prodPlusOne L : ℝ) ≤ 84 + (numSum L : ℝ) := by exact_mod_cast hnat
    rw [mul_sub, prodPlusOne_mul_sum L]
    linarith
  linarith

end OMA_a034918_R1_H3_R1_H1_Aux

theorem OMA.solution : OMA.R_oeis_a034918_R1_H3_R1.H1 := by
  intro A _ hA _ _ _
  exact OMA_a034918_R1_H3_R1_H1_Aux.order_seven (A.submatrix Fin.rev id) (fun i j => hA i.rev j)
