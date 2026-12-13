import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3
import Mathlib

open scoped BigOperators
open ButsonHadamardMatrix

namespace OMA.Proof_ButsonHadamardMatrix_R3_H2

private lemma fourth_root_cases {z : ℂ} (hz : z ^ 4 = 1) :
    z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
  have hfac : (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I) = 0 := by
    have h1 : (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I) =
        (z ^ 2 - 1) * (z ^ 2 - Complex.I ^ 2) := by ring
    rw [h1, Complex.I_sq]
    linear_combination hz
  rcases mul_eq_zero.mp hfac with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h2))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3)))
  · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h4)))

private lemma fourth_root_mul_star {z : ℂ} (hz : z ^ 4 = 1) : z * star z = 1 := by
  rcases fourth_root_cases hz with rfl | rfl | rfl | rfl <;> simp

private lemma fourth_root_star {z : ℂ} (hz : z ^ 4 = 1) : star z ^ 4 = 1 := by
  rcases fourth_root_cases hz with rfl | rfl | rfl | rfl <;> simp [Complex.I_pow_four]

private lemma fourth_root_neg {z : ℂ} (hz : z ^ 4 = 1) : (-z) ^ 4 = 1 := by
  rw [neg_pow]; simp [hz]

private lemma gram_symm_zero {α : Type*} [Fintype α] (H : α → α → ℂ) {p q : α}
    (h : (∑ t : α, H q t * star (H p t)) = 0) :
    (∑ t : α, H p t * star (H q t)) = 0 := by
  have hst := congrArg star h
  rw [star_zero, star_sum] at hst
  refine Eq.trans ?_ hst
  apply Finset.sum_congr rfl
  intro t _
  rw [star_mul', star_star, mul_comm]

private lemma reindex_butson {α : Type*} [Fintype α] {n : ℕ}
    (hcard : Fintype.card α = n) (H : Matrix α α ℂ)
    (h4 : ∀ i j, H i j ^ 4 = 1)
    (hgram : ∀ i j, (∑ t : α, H i t * star (H j t)) = if i = j then (n : ℂ) else 0) :
    ∃ M, IsButsonHadamard (n := n) 4 M := by
  classical
  let e : Fin n ≃ α := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  refine ⟨H.submatrix e e, by decide, fun i j => h4 (e i) (e j), ?_⟩
  ext i j
  change (∑ t : Fin n, H (e i) (e t) * star (H (e j) (e t))) = _
  rw [e.sum_comp (fun t => H (e i) t * star (H (e j) t)), hgram]
  simp [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, e.injective.eq_iff]

private lemma from_amicable {m : ℕ}
    (W : Fin 4 → Matrix (Fin m) (Fin m) ℤ)
    (hpm : ∀ a i j, W a i j = 1 ∨ W a i j = -1)
    (hcomm : ∀ a b i k, (∑ j, W a i j * W b k j) = ∑ j, W b i j * W a k j)
    (hsum : ∀ i k, (∑ j : Fin m, ((W 0 i j * W 0 k j + W 1 i j * W 1 k j) +
      (W 2 i j * W 2 k j + W 3 i j * W 3 k j))) =
        if i = k then 4 * (m : ℤ) else 0) :
    ∃ M, IsButsonHadamard (n := 2 * m) 4 M := by
  let c : ℂ := (1 + Complex.I) / 2
  let cb : ℂ := (1 - Complex.I) / 2
  have hstar_c : star c = cb := by simp [c, cb]
  have hstar_cb : star cb = c := by simp [c, cb]
  have hccb : c * cb = 1 / 2 := by
    dsimp only [c, cb]
    have h1 : ((1 + Complex.I) / 2) * ((1 - Complex.I) / 2) = (1 - Complex.I ^ 2) / 4 := by ring
    rw [h1, Complex.I_sq]; ring
  have hcc : c * c = Complex.I / 2 := by
    dsimp only [c]
    have h1 : ((1 + Complex.I) / 2) * ((1 + Complex.I) / 2) =
        (1 + 2 * Complex.I + Complex.I ^ 2) / 4 := by ring
    rw [h1, Complex.I_sq]; ring
  have hcbcb : cb * cb = -Complex.I / 2 := by
    dsimp only [cb]
    have h1 : ((1 - Complex.I) / 2) * ((1 - Complex.I) / 2) =
        (1 - 2 * Complex.I + Complex.I ^ 2) / 4 := by ring
    rw [h1, Complex.I_sq]; ring
  have hpm_four : ∀ u v : ℤ, (u = 1 ∨ u = -1) → (v = 1 ∨ v = -1) →
      (c * (u : ℂ) + cb * (v : ℂ)) ^ 4 = 1 := by
    intro u v hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · have : c * (1 : ℂ) + cb * (1 : ℂ) = 1 := by dsimp only [c, cb]; ring
      simp [this]
    · have : c * (1 : ℂ) + cb * (-1 : ℂ) = Complex.I := by dsimp only [c, cb]; ring
      simp [this, Complex.I_pow_four]
    · have : c * (-1 : ℂ) + cb * (1 : ℂ) = -Complex.I := by dsimp only [c, cb]; ring
      simp [this, neg_pow, Complex.I_pow_four]
    · have : c * (-1 : ℂ) + cb * (-1 : ℂ) = -1 := by dsimp only [c, cb]; ring
      simp [this]
  let A : Matrix (Fin m) (Fin m) ℂ := fun i j => c * (W 0 i j : ℂ) + cb * (W 1 i j : ℂ)
  let B : Matrix (Fin m) (Fin m) ℂ := fun i j => c * (W 2 i j : ℂ) + cb * (W 3 i j : ℂ)
  let H : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ
    | Sum.inl i, Sum.inl j => A i j
    | Sum.inl i, Sum.inr j => B i j
    | Sum.inr i, Sum.inl j => -star (B i j)
    | Sum.inr i, Sum.inr j => star (A i j)
  have hS_comm : ∀ a b i k,
      (∑ j : Fin m, (W a i j : ℂ) * (W b k j : ℂ)) =
        ∑ j : Fin m, (W b i j : ℂ) * (W a k j : ℂ) := by
    intro a b i k
    exact_mod_cast hcomm a b i k
  have hS_sum : ∀ i k,
      (∑ j : Fin m, (W 0 i j : ℂ) * (W 0 k j : ℂ)) +
      (∑ j : Fin m, (W 1 i j : ℂ) * (W 1 k j : ℂ)) +
      (∑ j : Fin m, (W 2 i j : ℂ) * (W 2 k j : ℂ)) +
      (∑ j : Fin m, (W 3 i j : ℂ) * (W 3 k j : ℂ)) =
        if i = k then 4 * (m : ℂ) else 0 := by
    intro i k
    have hc : ((∑ j : Fin m, ((W 0 i j * W 0 k j + W 1 i j * W 1 k j) +
        (W 2 i j * W 2 k j + W 3 i j * W 3 k j)) : ℤ) : ℂ) =
        if i = k then 4 * (m : ℂ) else 0 := by
      have h := congrArg (fun z : ℤ => (z : ℂ)) (hsum i k)
      by_cases hik : i = k <;> simpa [hik] using h
    rw [← hc]
    simp only [Int.cast_sum, Int.cast_add, Int.cast_mul, Finset.sum_add_distrib]
    ring
  have hpair_star : ∀ (a b : Fin 4) (i k : Fin m),
      (∑ j : Fin m, (c * (W a i j : ℂ) + cb * (W b i j : ℂ)) *
        star (c * (W a k j : ℂ) + cb * (W b k j : ℂ))) =
        (1 / 2 : ℂ) * ((∑ j : Fin m, (W a i j : ℂ) * (W a k j : ℂ)) +
          (∑ j : Fin m, (W b i j : ℂ) * (W b k j : ℂ))) := by
    intro a b i k
    have hterm : ∀ j : Fin m,
        (c * (W a i j : ℂ) + cb * (W b i j : ℂ)) *
          star (c * (W a k j : ℂ) + cb * (W b k j : ℂ)) =
          (c * cb) * ((W a i j : ℂ) * (W a k j : ℂ) + (W b i j : ℂ) * (W b k j : ℂ)) +
          (c * c) * ((W a i j : ℂ) * (W b k j : ℂ)) +
          (cb * cb) * ((W b i j : ℂ) * (W a k j : ℂ)) := by
      intro j
      rw [star_add, star_mul', star_mul', hstar_c, hstar_cb, star_intCast, star_intCast]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hS_comm a b i k, hccb, hcc, hcbcb]
    ring
  have hAB_comm : ∀ i k : Fin m,
      (∑ j : Fin m, A i j * B k j) = ∑ j : Fin m, B i j * A k j := by
    intro i k
    have hL : ∀ j : Fin m, A i j * B k j =
        (c * c) * ((W 0 i j : ℂ) * (W 2 k j : ℂ)) +
        (cb * cb) * ((W 1 i j : ℂ) * (W 3 k j : ℂ)) +
        (c * cb) * ((W 0 i j : ℂ) * (W 3 k j : ℂ)) +
        (c * cb) * ((W 1 i j : ℂ) * (W 2 k j : ℂ)) := by
      intro j; dsimp only [A, B]; ring
    have hR : ∀ j : Fin m, B i j * A k j =
        (c * c) * ((W 2 i j : ℂ) * (W 0 k j : ℂ)) +
        (cb * cb) * ((W 3 i j : ℂ) * (W 1 k j : ℂ)) +
        (c * cb) * ((W 3 i j : ℂ) * (W 0 k j : ℂ)) +
        (c * cb) * ((W 2 i j : ℂ) * (W 1 k j : ℂ)) := by
      intro j; dsimp only [A, B]; ring
    simp_rw [hL, hR, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hS_comm 0 2 i k, hS_comm 1 3 i k, hS_comm 0 3 i k, hS_comm 1 2 i k]
  have htop : ∀ i k : Fin m,
      (∑ j : Fin m, A i j * star (A k j)) + (∑ j : Fin m, B i j * star (B k j)) =
        if i = k then ((2 * m : ℕ) : ℂ) else 0 := by
    intro i k
    dsimp only [A, B]
    rw [hpair_star 0 1 i k, hpair_star 2 3 i k]
    have hs := hS_sum i k
    by_cases hik : i = k <;> simp only [hik, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat] at hs ⊢ <;>
      linear_combination (1 / 2 : ℂ) * hs
  have hcross : ∀ i k : Fin m,
      (∑ t : Fin m ⊕ Fin m, H (Sum.inl i) t * star (H (Sum.inr k) t)) = 0 := by
    intro i k
    rw [Fintype.sum_sum_type]
    simp only [H, star_neg, star_star, mul_neg, Finset.sum_neg_distrib]
    rw [hAB_comm i k, neg_add_cancel]
  refine reindex_butson (by simp [two_mul]) H ?_ ?_
  · intro p q
    rcases p with i | i <;> rcases q with j | j
    · exact hpm_four _ _ (hpm 0 i j) (hpm 1 i j)
    · exact hpm_four _ _ (hpm 2 i j) (hpm 3 i j)
    · exact fourth_root_neg (fourth_root_star (hpm_four _ _ (hpm 2 i j) (hpm 3 i j)))
    · exact fourth_root_star (hpm_four _ _ (hpm 0 i j) (hpm 1 i j))
  · intro p q
    rcases p with i | i <;> rcases q with k | k
    · rw [Fintype.sum_sum_type]
      simp only [H, Sum.inl.injEq]
      exact htop i k
    · simp only [reduceCtorEq, ↓reduceIte]
      exact hcross i k
    · simp only [reduceCtorEq, ↓reduceIte]
      exact gram_symm_zero H (hcross k i)
    · rw [Fintype.sum_sum_type]
      simp only [H, Sum.inr.injEq, neg_mul, star_neg, mul_neg, neg_neg]
      have hst : (∑ j : Fin m, star (B i j) * star (star (B k j))) +
          (∑ j : Fin m, star (A i j) * star (star (A k j))) =
          star ((∑ j : Fin m, A i j * star (A k j)) + (∑ j : Fin m, B i j * star (B k j))) := by
        rw [star_add, star_sum, star_sum, add_comm]
        congr 1 <;> (apply Finset.sum_congr rfl; intro j _; rw [star_mul'])
      rw [hst, htop i k]
      by_cases hik : i = k <;> simp [hik]

private lemma from_legendre {m : ℕ} (hm : 1 < m)
    (a b : Fin (m - 1) → ℂ)
    (h4 : ∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1)
    (hsa : (∑ j, a j) = 0)
    (hsb : (∑ j, b j) = 1 + Complex.I)
    (hcorr : ∀ i k : Fin (m - 1), i ≠ k →
      (∑ j : Fin (m - 1), (a (j + i) * star (a (j + k)) +
        b (j + i) * star (b (j + k)))) = -2) :
    ∃ M, IsButsonHadamard (n := 2 * m) 4 M := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  let eZ : ZMod (r + 1) ≃ Fin (r + 1) :=
    { toFun := fun z => ⟨z.val, z.val_lt⟩
      invFun := fun x => (x.val : ZMod (r + 1))
      left_inv := fun z => ZMod.natCast_zmod_val z
      right_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt) }
  have heZ_add : ∀ x y : ZMod (r + 1), eZ (x + y) = eZ x + eZ y := fun x y =>
    Fin.ext (by simp only [eZ, Equiv.coe_fn_mk, Fin.val_add, ZMod.val_add])
  let a' : ZMod (r + 1) → ℂ := fun z => a (eZ z)
  let b' : ZMod (r + 1) → ℂ := fun z => b (eZ z)
  have h4' : ∀ j : ZMod (r + 1), a' j ^ 4 = 1 ∧ b' j ^ 4 = 1 := fun j => h4 (eZ j)
  have hsa' : (∑ j : ZMod (r + 1), a' j) = 0 := (eZ.sum_comp a).trans hsa
  have hsb' : (∑ j : ZMod (r + 1), b' j) = 1 + Complex.I := (eZ.sum_comp b).trans hsb
  have hcorr' : ∀ i k : ZMod (r + 1), i ≠ k →
      (∑ j : ZMod (r + 1), (a' (j + i) * star (a' (j + k)) +
        b' (j + i) * star (b' (j + k)))) = -2 := by
    intro i k hik
    have hsum_eq : (∑ j : ZMod (r + 1), (a' (j + i) * star (a' (j + k)) +
        b' (j + i) * star (b' (j + k)))) =
        ∑ j : Fin (r + 1), (a (j + eZ i) * star (a (j + eZ k)) +
          b (j + eZ i) * star (b (j + eZ k))) := by
      rw [← eZ.sum_comp (fun j => a (j + eZ i) * star (a (j + eZ k)) +
        b (j + eZ i) * star (b (j + eZ k)))]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [a', b']
      rw [heZ_add, heZ_add]
    rw [hsum_eq]
    exact hcorr (eZ i) (eZ k) (fun h => hik (eZ.injective h))
  have ha_subR : ∀ i : ZMod (r + 1), (∑ j : ZMod (r + 1), a' (j - i)) = 0 := fun i =>
    ((Equiv.subRight i).sum_comp a').trans hsa'
  have hb_subR : ∀ i : ZMod (r + 1), (∑ j : ZMod (r + 1), b' (j - i)) = 1 + Complex.I := fun i =>
    ((Equiv.subRight i).sum_comp b').trans hsb'
  have ha_subL : ∀ i : ZMod (r + 1), (∑ j : ZMod (r + 1), a' (i - j)) = 0 := fun i =>
    ((Equiv.subLeft i).sum_comp a').trans hsa'
  have hb_subL : ∀ i : ZMod (r + 1), (∑ j : ZMod (r + 1), b' (i - j)) = 1 + Complex.I := fun i =>
    ((Equiv.subLeft i).sum_comp b').trans hsb'
  have hblock1 : ∀ i k : ZMod (r + 1),
      (∑ j : ZMod (r + 1), (a' (j - i) * star (a' (j - k)) + b' (j - i) * star (b' (j - k)))) =
        if i = k then 2 * ((r + 1 : ℕ) : ℂ) else -2 := by
    intro i k
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte]
      have hterm : ∀ j : ZMod (r + 1),
          a' (j - i) * star (a' (j - i)) + b' (j - i) * star (b' (j - i)) = 2 := by
        intro j
        rw [fourth_root_mul_star (h4' (j - i)).1, fourth_root_mul_star (h4' (j - i)).2]
        norm_num
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      ring
    · simp only [hik, ↓reduceIte]
      have hne : -i ≠ -k := fun h => hik (neg_injective h)
      have hc := hcorr' (-i) (-k) hne
      simpa only [sub_eq_add_neg] using hc
  have hblock2 : ∀ i k : ZMod (r + 1),
      (∑ j : ZMod (r + 1), (star (b' (i - j)) * b' (k - j) + star (a' (i - j)) * a' (k - j))) =
        if i = k then 2 * ((r + 1 : ℕ) : ℂ) else -2 := by
    intro i k
    have hre : (∑ j : ZMod (r + 1), (star (b' (i - j)) * b' (k - j) + star (a' (i - j)) * a' (k - j))) =
        ∑ j : ZMod (r + 1), (a' (j + k) * star (a' (j + i)) + b' (j + k) * star (b' (j + i))) := by
      rw [← (Equiv.subLeft (0 : ZMod (r + 1))).sum_comp
        (fun j => star (b' (i - j)) * b' (k - j) + star (a' (i - j)) * a' (k - j))]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Equiv.subLeft_apply, zero_sub, sub_neg_eq_add]
      rw [add_comm i j, add_comm k j]
      ring
    rw [hre]
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte]
      have hterm : ∀ j : ZMod (r + 1),
          a' (j + i) * star (a' (j + i)) + b' (j + i) * star (b' (j + i)) = 2 := by
        intro j
        rw [fourth_root_mul_star (h4' (j + i)).1, fourth_root_mul_star (h4' (j + i)).2]
        norm_num
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      ring
    · simp only [hik, ↓reduceIte]
      exact hcorr' k i (Ne.symm hik)
  have hcomm_ab : ∀ i k : ZMod (r + 1),
      (∑ j : ZMod (r + 1), a' (j - i) * b' (k - j)) =
        ∑ j : ZMod (r + 1), b' (j - i) * a' (k - j) := by
    intro i k
    rw [← (Equiv.subLeft (i + k)).sum_comp (fun j => b' (j - i) * a' (k - j))]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Equiv.subLeft_apply]
    have h1 : i + k - j - i = k - j := by abel
    have h2 : k - (i + k - j) = j - i := by abel
    rw [h1, h2, mul_comm]
  let H : Matrix (Bool ⊕ (ZMod (r + 1) ⊕ ZMod (r + 1))) (Bool ⊕ (ZMod (r + 1) ⊕ ZMod (r + 1))) ℂ :=
    fun p q => match p, q with
    | Sum.inl false, Sum.inl false => -1
    | Sum.inl false, Sum.inl true => Complex.I
    | Sum.inl false, Sum.inr (Sum.inl _) => -1
    | Sum.inl false, Sum.inr (Sum.inr _) => 1
    | Sum.inl true, Sum.inl false => Complex.I
    | Sum.inl true, Sum.inl true => -1
    | Sum.inl true, Sum.inr (Sum.inl _) => 1
    | Sum.inl true, Sum.inr (Sum.inr _) => 1
    | Sum.inr (Sum.inl _), Sum.inl false => 1
    | Sum.inr (Sum.inl _), Sum.inl true => 1
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => a' (j - i)
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr j) => b' (j - i)
    | Sum.inr (Sum.inr _), Sum.inl false => 1
    | Sum.inr (Sum.inr _), Sum.inl true => -1
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inl j) => -star (b' (i - j))
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => star (a' (i - j))
  have h2r : (2 : ℂ) + 2 * ((r + 1 : ℕ) : ℂ) = ((2 * (r + 2) : ℕ) : ℂ) := by
    push_cast; ring
  have hstar_I : star Complex.I = -Complex.I := by simp
  have h01 : (∑ t : Bool ⊕ (ZMod (r + 1) ⊕ ZMod (r + 1)),
      H (Sum.inl false) t * star (H (Sum.inl true) t)) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
    simp only [H, star_one, star_neg, hstar_I, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    ring
  have h0_b1 : ∀ k : ZMod (r + 1),
      (∑ t : Bool ⊕ (ZMod (r + 1) ⊕ ZMod (r + 1)),
        H (Sum.inl false) t * star (H (Sum.inr (Sum.inl k)) t)) = 0 := by
    intro k
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
    simp only [H, star_one, neg_mul, one_mul, Finset.sum_neg_distrib, ← star_sum, ha_subR, hb_subR,
      star_zero, star_add, hstar_I]
    ring
  have h1_b1 : ∀ k : ZMod (r + 1),
      (∑ t : Bool ⊕ (ZMod (r + 1) ⊕ ZMod (r + 1)),
        H (Sum.inl true) t * star (H (Sum.inr (Sum.inl k)) t)) = 0 := by
    intro k
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
    simp only [H, star_one, one_mul, ← star_sum, ha_subR, hb_subR, star_zero, star_add, hstar_I]
    ring
  have h0_b2 : ∀ k : ZMod (r + 1),
      (∑ t : Bool ⊕ (ZMod (r + 1) ⊕ ZMod (r + 1)),
        H (Sum.inl false) t * star (H (Sum.inr (Sum.inr k)) t)) = 0 := by
    intro k
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
    simp only [H, star_one, star_neg, star_star, neg_mul, mul_neg, neg_neg, one_mul, ha_subL,
      hb_subL]
    ring
  have h1_b2 : ∀ k : ZMod (r + 1),
      (∑ t : Bool ⊕ (ZMod (r + 1) ⊕ ZMod (r + 1)),
        H (Sum.inl true) t * star (H (Sum.inr (Sum.inr k)) t)) = 0 := by
    intro k
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
    simp only [H, star_one, star_neg, star_star, one_mul, Finset.sum_neg_distrib, ha_subL, hb_subL]
    ring
  have hb1_b2 : ∀ i k : ZMod (r + 1),
      (∑ t : Bool ⊕ (ZMod (r + 1) ⊕ ZMod (r + 1)),
        H (Sum.inr (Sum.inl i)) t * star (H (Sum.inr (Sum.inr k)) t)) = 0 := by
    intro i k
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
    simp only [H, star_one, star_neg, star_star, mul_neg, Finset.sum_neg_distrib]
    rw [hcomm_ab i k]
    ring
  refine reindex_butson (by simp [ZMod.card]; omega) H ?_ ?_
  · intro p q
    rcases p with p2 | (i | i) <;> rcases q with q2 | (j | j)
    · cases p2 <;> cases q2 <;> simp only [H] <;> (first | exact Complex.I_pow_four | norm_num)
    · cases p2 <;> simp only [H] <;> norm_num
    · cases p2 <;> simp only [H] <;> norm_num
    · cases q2 <;> simp only [H] <;> norm_num
    · exact (h4' (j - i)).1
    · exact (h4' (j - i)).2
    · cases q2 <;> simp only [H] <;> norm_num
    · exact fourth_root_neg (fourth_root_star (h4' (i - j)).2)
    · exact fourth_root_star (h4' (i - j)).1
  · intro p q
    rcases p with p2 | (i | i) <;> rcases q with q2 | (k | k)
    · cases p2 <;> cases q2
      · simp only [↓reduceIte]
        rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
        simp only [H, star_one, star_neg, hstar_I, neg_mul, mul_neg, neg_neg, one_mul,
          Complex.I_mul_I, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        linear_combination h2r
      · simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
        exact h01
      · simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
        exact gram_symm_zero H h01
      · simp only [↓reduceIte]
        rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
        simp only [H, star_one, star_neg, hstar_I, neg_mul, mul_neg, neg_neg, one_mul,
          Complex.I_mul_I, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        linear_combination h2r
    · simp only [reduceCtorEq, ↓reduceIte]
      cases p2
      · exact h0_b1 k
      · exact h1_b1 k
    · simp only [reduceCtorEq, ↓reduceIte]
      cases p2
      · exact h0_b2 k
      · exact h1_b2 k
    · simp only [reduceCtorEq, ↓reduceIte]
      cases q2
      · exact gram_symm_zero H (h0_b1 i)
      · exact gram_symm_zero H (h1_b1 i)
    · rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
      simp only [H, Sum.inr.injEq, Sum.inl.injEq, star_one, mul_one]
      rw [← Finset.sum_add_distrib, hblock1 i k]
      by_cases hik : i = k
      · rw [if_pos hik, if_pos hik]
        linear_combination h2r
      · rw [if_neg hik, if_neg hik]
        ring
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact hb1_b2 i k
    · simp only [reduceCtorEq, ↓reduceIte]
      cases q2
      · exact gram_symm_zero H (h0_b2 i)
      · exact gram_symm_zero H (h1_b2 i)
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact gram_symm_zero H (hb1_b2 k i)
    · rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
      simp only [H, Sum.inr.injEq, star_one, star_neg, star_star, mul_one, neg_mul, mul_neg,
        neg_neg]
      rw [← Finset.sum_add_distrib, hblock2 i k]
      by_cases hik : i = k
      · rw [if_pos hik, if_pos hik]
        linear_combination h2r
      · rw [if_neg hik, if_neg hik]
        ring

end OMA.Proof_ButsonHadamardMatrix_R3_H2

theorem OMA.solution :
    OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3.H2 := by
  intro m hm h
  rcases h with ⟨W, hpm, hcomm, hsum⟩ | ⟨a, b, h4, hsa, hsb, hcorr⟩
  · exact OMA.Proof_ButsonHadamardMatrix_R3_H2.from_amicable W hpm hcomm hsum
  · exact OMA.Proof_ButsonHadamardMatrix_R3_H2.from_legendre hm a b h4 hsa hsb hcorr
