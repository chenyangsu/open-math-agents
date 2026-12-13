import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H1_R1
import Mathlib

open scoped BigOperators
open Matrix Hadamard

namespace OMA.Proof_Hadamard_PaleyI

private lemma quad_correlation {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (x y : F) :
    (∑ t : F, quadraticChar F (t - x) * quadraticChar F (t - y)) =
      if x = y then (Fintype.card F : ℤ) - 1 else -1 := by
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    have hterm : ∀ t : F,
        quadraticChar F (t - x) * quadraticChar F (t - x) =
          1 - (if t = x then (1 : ℤ) else 0) := by
      intro t
      by_cases ht : t = x
      · subst ht; simp
      · have hne : t - x ≠ 0 := sub_ne_zero.mpr ht
        have hsq := quadraticChar_sq_one hne
        rw [if_neg ht, sub_zero, ← sq, hsq]
    simp_rw [hterm, Finset.sum_sub_distrib]
    simp
  · rw [if_neg hxy]
    have hd : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    let e : F ≃ F := ((Equiv.subRight y).trans (Equiv.divLeft₀ (y - x) hd)).trans (Equiv.addLeft 1)
    have he : ∀ t : F, e t = 1 + (y - x) / (t - y) := fun _ => rfl
    have hterm : ∀ t : F,
        quadraticChar F (t - x) * quadraticChar F (t - y) =
          quadraticChar F (e t) - (if t = y then (1 : ℤ) else 0) := by
      intro t
      by_cases ht : t = y
      · subst ht
        simp [he]
      · have hty : t - y ≠ 0 := sub_ne_zero.mpr ht
        have hsplit : (t - x) * (t - y) = e t * (t - y) ^ 2 := by
          rw [he]
          field_simp [hty]
          ring
        rw [← map_mul, hsplit, map_mul, quadraticChar_sq_one' hty, mul_one, if_neg ht, sub_zero]
    simp_rw [hterm, Finset.sum_sub_distrib]
    rw [e.sum_comp (quadraticChar F), quadraticChar_sum_zero hF]
    simp

private lemma quad_neg_one_of_mod_four {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hcard : Fintype.card F % 4 = 3) : quadraticChar F (-1) = -1 :=
  quadraticChar_neg_one_iff_not_isSquare.mpr
    (fun h => FiniteField.isSquare_neg_one_iff.mp h hcard)

private lemma paleyI_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hcard : Fintype.card F % 4 = 3) :
    ∃ A, IsHadamard' (n := Fintype.card F + 1) A := by
  have hF2 : ringChar F ≠ 2 := by
    intro h2
    haveI : CharP F (ringChar F) := ringChar.charP F
    obtain ⟨k, hpk⟩ := FiniteField.card F (ringChar F)
    rw [h2] at hpk
    have h2div : 2 ∣ 2 ^ (k : ℕ) := dvd_pow_self 2 (Nat.pos_iff_ne_zero.mp k.pos)
    have hcard_eq : Fintype.card F = 2 ^ (k : ℕ) := hpk.2
    omega
  have hneg : quadraticChar F (-1) = -1 := quad_neg_one_of_mod_four hcard
  let chi (x : F) : ℝ := ((quadraticChar F x : ℤ) : ℝ)
  have hchi_neg : ∀ x : F, chi (-x) = -chi x := by
    intro x
    dsimp only [chi]
    rw [show -x = (-1 : F) * x by ring, map_mul, hneg]
    push_cast
    ring
  have hchi_sum : (∑ t : F, chi t) = 0 := by
    dsimp only [chi]
    rw [← Int.cast_sum, quadraticChar_sum_zero hF2, Int.cast_zero]
  have hchi_shift_sum : ∀ x : F, (∑ t : F, chi (t - x)) = 0 := fun x =>
    ((Equiv.subRight x).sum_comp chi).trans hchi_sum
  have hchi_corr : ∀ x y : F,
      (∑ t : F, chi (t - x) * chi (t - y)) =
        if x = y then (Fintype.card F : ℝ) - 1 else -1 := by
    intro x y
    dsimp only [chi]
    have hc := congrArg (fun z : ℤ => (z : ℝ)) (quad_correlation hF2 x y)
    by_cases hxy : x = y <;> simpa only [hxy, ↓reduceIte, Int.cast_sum, Int.cast_mul,
      Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_neg] using hc
  let H : Matrix (Option F) (Option F) ℝ
    | none, none => 1
    | none, some _ => 1
    | some _, none => -1
    | some i, some j => if i = j then 1 else chi (i - j)
  have hpm : ∀ a b : Option F, H a b ∈ ({1, -1} : Finset ℝ) := by
    intro a b
    rcases a with _ | i <;> rcases b with _ | j
    · simp [H]
    · simp [H]
    · simp [H]
    · by_cases hij : i = j
      · simp [H, hij]
      · simp only [H, hij, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
        rcases quadraticChar_dichotomy (sub_ne_zero.mpr hij) with h1 | h1
        · left; dsimp only [chi]; rw [h1]; norm_num
        · right; dsimp only [chi]; rw [h1]; norm_num
  have hgram : ∀ a b : Option F,
      (∑ t : Option F, H t a * H t b) = if a = b then ((Fintype.card F + 1 : ℕ) : ℝ) else 0 := by
    intro a b
    rcases a with _ | x <;> rcases b with _ | y
    · simp only [↓reduceIte, Fintype.sum_option, H, mul_one, neg_mul, mul_neg, neg_neg,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    · simp only [reduceCtorEq, ↓reduceIte, Fintype.sum_option, H, one_mul, neg_mul]
      have hsplit : (∑ t : F, -(if t = y then (1 : ℝ) else chi (t - y))) =
          -(1 + ∑ t : F, chi (t - y)) := by
        rw [Finset.sum_neg_distrib]
        congr 1
        have hpt : ∀ t : F, (if t = y then (1 : ℝ) else chi (t - y)) =
            chi (t - y) + if t = y then 1 else 0 := by
          intro t
          by_cases hty : t = y
          · subst hty; simp [chi]
          · simp [hty]
        simp_rw [hpt, Finset.sum_add_distrib]
        simp [add_comm]
      rw [hsplit, hchi_shift_sum y]
      ring
    · simp only [reduceCtorEq, ↓reduceIte, Fintype.sum_option, H, mul_one, mul_neg]
      have hsplit : (∑ t : F, -(if t = x then (1 : ℝ) else chi (t - x))) =
          -(1 + ∑ t : F, chi (t - x)) := by
        rw [Finset.sum_neg_distrib]
        congr 1
        have hpt : ∀ t : F, (if t = x then (1 : ℝ) else chi (t - x)) =
            chi (t - x) + if t = x then 1 else 0 := by
          intro t
          by_cases htx : t = x
          · subst htx; simp [chi]
          · simp [htx]
        simp_rw [hpt, Finset.sum_add_distrib]
        simp [add_comm]
      rw [hsplit, hchi_shift_sum x]
      ring
    · simp only [Fintype.sum_option, H, mul_one, Option.some.injEq]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
        have hpt : ∀ t : F, (if t = x then (1 : ℝ) else chi (t - x)) *
            (if t = x then (1 : ℝ) else chi (t - x)) = 1 := by
          intro t
          by_cases htx : t = x
          · simp [htx]
          · simp only [htx, ↓reduceIte]
            rcases quadraticChar_dichotomy (sub_ne_zero.mpr htx) with h1 | h1 <;>
              (dsimp only [chi]; rw [h1]; norm_num)
        simp_rw [hpt]
        simp [add_comm]
      · simp only [hxy, ↓reduceIte]
        have hpt : ∀ t : F, (if t = x then (1 : ℝ) else chi (t - x)) *
            (if t = y then (1 : ℝ) else chi (t - y)) =
            chi (t - x) * chi (t - y) +
            (if t = x then chi (x - y) else 0) +
            (if t = y then chi (y - x) else 0) := by
          intro t
          by_cases htx : t = x
          · subst htx
            simp [hxy, chi]
          · by_cases hty : t = y
            · subst hty
              simp [Ne.symm hxy, chi]
            · simp [htx, hty]
        simp_rw [hpt, Finset.sum_add_distrib]
        rw [hchi_corr x y, if_neg hxy]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hskew : chi (y - x) = -chi (x - y) := by
          rw [← neg_sub x y, hchi_neg]
        rw [hskew]
        ring
  let e : Fin (Fintype.card F + 1) ≃ Option F := Fintype.equivOfCardEq (by simp)
  refine ⟨H.submatrix e e, fun i j => hpm (e i) (e j), ?_⟩
  ext i j
  change (∑ t : Fin (Fintype.card F + 1), H (e t) (e i) * H (e t) (e j)) = _
  rw [e.sum_comp (fun t => H t (e i) * H t (e j)), hgram]
  rw [← Matrix.diagonal_natCast, Matrix.diagonal_apply]
  simp only [e.injective.eq_iff]

end OMA.Proof_Hadamard_PaleyI

theorem OMA.solution :
    OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro q hq hq3
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  haveI : Fact p.Prime := ⟨hp⟩
  letI : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p k) = p ^ k :=
    Fintype.card_eq_nat_card.trans (GaloisField.card p k hk.ne')
  rw [← hcard]
  exact OMA.Proof_Hadamard_PaleyI.paleyI_field (by rw [hcard]; exact hq3)
