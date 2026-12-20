import OMAReductions.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1
import Mathlib

-- Proof of OpenQuantumProblem35.ame_8_4_open.R1.H1.R1.H1
-- Credit: @chenyangsu

open scoped BigOperators

namespace OMA_AME84_H1

private def bitXor4 (x u : Fin 4) : Fin 4 :=
  ⟨((x.1 / 2 + u.1 / 2) % 2) * 2 + (x.1 % 2 + u.1 % 2) % 2, by omega⟩

private def bitDot4 (v x : Fin 4) : ℕ :=
  (v.1 / 2) * (x.1 / 2) + (v.1 % 2) * (x.1 % 2)

private def addMod4 (x a : Fin 4) : Fin 4 :=
  ⟨(x.1 + a.1) % 4, Nat.mod_lt _ (by decide)⟩

private lemma exp_phase_eq_I_pow (k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (4 : ℂ)) = Complex.I ^ k := by
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (4 : ℂ) =
      (k : ℂ) * ((Real.pi / 2 : ℝ) * Complex.I) := by
    push_cast
    ring
  rw [h1, Complex.exp_nat_mul, Complex.exp_mul_I]
  simp

private lemma bitXor4_eq_iff (x u y : Fin 4) :
    y = bitXor4 x u ↔ u = bitXor4 x y := by
  fin_cases x <;> fin_cases u <;> fin_cases y <;> decide

private lemma walsh_orth (x x' : Fin 4) :
    (∑ v : Fin 4, (-1 : ℂ) ^ bitDot4 v x' * (-1 : ℂ) ^ bitDot4 v x) =
      if x' = x then (4 : ℂ) else 0 := by
  fin_cases x <;> fin_cases x' <;> simp [Fin.sum_univ_four, bitDot4] <;> norm_num

private lemma sum_I_pow_zero {b : Fin 4} (hb : b.1 ≠ 0) :
    (∑ x : Fin 4, Complex.I ^ (b.1 * x.1)) = 0 := by
  fin_cases b
  · exact absurd rfl hb
  · simp [Fin.sum_univ_four, pow_succ]
  · simp [Fin.sum_univ_four, pow_succ]
  · simp [Fin.sum_univ_four, pow_succ]

private lemma sum_sign_zero {v : Fin 4} (hv : v.1 ≠ 0) :
    (∑ x : Fin 4, (-1 : ℂ) ^ bitDot4 v x) = 0 := by
  fin_cases v
  · exact absurd rfl hv
  · simp [Fin.sum_univ_four, bitDot4]
  · simp [Fin.sum_univ_four, bitDot4]
  · simp [Fin.sum_univ_four, bitDot4]

private noncomputable def coeff (a b u v : Fin 4) : ℂ :=
  (4 : ℂ)⁻¹ *
    ∑ x : Fin 4,
      if bitXor4 x u = addMod4 x a then
        Complex.I ^ (b.1 * x.1) * (-1 : ℂ) ^ bitDot4 v x
      else 0

end OMA_AME84_H1

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1.H1 := by
  intro a b
  refine ⟨OMA_AME84_H1.coeff a b, ?_, ?_, ?_⟩
  · intro hab
    unfold OMA_AME84_H1.coeff
    by_cases ha : a.1 = 0
    · have hb : b.1 ≠ 0 := by rcases hab with h | h; exact (h ha).elim; exact h
      have hcond : ∀ x : Fin 4, OMA_AME84_H1.bitXor4 x 0 = OMA_AME84_H1.addMod4 x a := by
        intro x
        have ha0 : a = 0 := Fin.ext ha
        subst ha0
        fin_cases x <;> decide
      have hdot : ∀ x : Fin 4, OMA_AME84_H1.bitDot4 0 x = 0 := fun x => by
        simp [OMA_AME84_H1.bitDot4]
      simp [hcond, hdot, OMA_AME84_H1.sum_I_pow_zero hb]
    · have hcond : ∀ x : Fin 4, OMA_AME84_H1.bitXor4 x 0 ≠ OMA_AME84_H1.addMod4 x a := by
        intro x
        fin_cases a
        · exact absurd rfl ha
        all_goals (fin_cases x <;> decide)
      simp [hcond]
  · intro ha hb u v huv
    unfold OMA_AME84_H1.coeff
    have ha0 : a = 0 := Fin.ext ha
    have hb0 : b = 0 := Fin.ext hb
    subst ha0 hb0
    by_cases hu : u.1 = 0
    · have hv : v.1 ≠ 0 := by rcases huv with h | h; exact (h hu).elim; exact h
      have hu0 : u = 0 := Fin.ext hu
      subst hu0
      have hcond : ∀ x : Fin 4, OMA_AME84_H1.bitXor4 x 0 = OMA_AME84_H1.addMod4 x 0 := by
        intro x; fin_cases x <;> decide
      simp [hcond, OMA_AME84_H1.sum_sign_zero hv]
    · have hcond : ∀ x : Fin 4, OMA_AME84_H1.bitXor4 x u ≠ OMA_AME84_H1.addMod4 x 0 := by
        intro x
        fin_cases u
        · exact absurd rfl hu
        all_goals (fin_cases x <;> decide)
      simp [hcond]
  · intro x y
    rw [OMA_AME84_H1.exp_phase_eq_I_pow]
    set u₀ : Fin 4 := OMA_AME84_H1.bitXor4 x y
    have hsum_u :
        (∑ u : Fin 4, ∑ v : Fin 4,
          OMA_AME84_H1.coeff a b u v *
            if y = OMA_AME84_H1.bitXor4 x u then (-1 : ℂ) ^ OMA_AME84_H1.bitDot4 v x else 0) =
        ∑ v : Fin 4, OMA_AME84_H1.coeff a b u₀ v * (-1 : ℂ) ^ OMA_AME84_H1.bitDot4 v x := by
      rw [Finset.sum_eq_single u₀]
      · have hyu : y = OMA_AME84_H1.bitXor4 x u₀ := (OMA_AME84_H1.bitXor4_eq_iff x u₀ y).mpr rfl
        simp [hyu]
      · intro u _ hne
        have hne' : y ≠ OMA_AME84_H1.bitXor4 x u := by
          intro heq
          exact hne ((OMA_AME84_H1.bitXor4_eq_iff x u y).mp heq)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ u₀) h
    change (if y = OMA_AME84_H1.addMod4 x a then Complex.I ^ (b.1 * x.1) else 0) =
      ∑ u : Fin 4, ∑ v : Fin 4,
        OMA_AME84_H1.coeff a b u v *
          if y = OMA_AME84_H1.bitXor4 x u then (-1 : ℂ) ^ OMA_AME84_H1.bitDot4 v x else 0
    rw [hsum_u]
    unfold OMA_AME84_H1.coeff
    have hswap :
        (∑ v : Fin 4,
          ((4 : ℂ)⁻¹ *
            ∑ x' : Fin 4,
              if OMA_AME84_H1.bitXor4 x' u₀ = OMA_AME84_H1.addMod4 x' a then
                Complex.I ^ (b.1 * x'.1) * (-1 : ℂ) ^ OMA_AME84_H1.bitDot4 v x'
              else 0) * (-1 : ℂ) ^ OMA_AME84_H1.bitDot4 v x) =
        (4 : ℂ)⁻¹ *
          ∑ x' : Fin 4,
            (if OMA_AME84_H1.bitXor4 x' u₀ = OMA_AME84_H1.addMod4 x' a then
              Complex.I ^ (b.1 * x'.1)
            else 0) *
            ∑ v : Fin 4,
              (-1 : ℂ) ^ OMA_AME84_H1.bitDot4 v x' * (-1 : ℂ) ^ OMA_AME84_H1.bitDot4 v x := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      trans (∑ v : Fin 4, ∑ x' : Fin 4,
        (if OMA_AME84_H1.bitXor4 x' u₀ = OMA_AME84_H1.addMod4 x' a then
          Complex.I ^ (b.1 * x'.1)
        else 0) *
        ((-1 : ℂ) ^ OMA_AME84_H1.bitDot4 v x' * (-1 : ℂ) ^ OMA_AME84_H1.bitDot4 v x))
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x' _ => ?_
        split_ifs <;> ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.mul_sum]
    rw [hswap]
    simp_rw [OMA_AME84_H1.walsh_orth]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      have hyu : OMA_AME84_H1.bitXor4 x u₀ = y := ((OMA_AME84_H1.bitXor4_eq_iff x u₀ y).mpr rfl).symm
      rw [hyu]
      split_ifs <;> ring
    · intro x' _ hne
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ x) h
