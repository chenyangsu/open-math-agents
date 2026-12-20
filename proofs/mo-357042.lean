import OMAStatements.S_mo_357042

/-!
# Proof of OMA.S_mo_357042.main (Reduction type of elliptic curves over p-adic fields and local Langlands correspondence for GL_2(F))

Credit: @chenyangsu (following @ihor-sokoliuk note #687339, Buzzard section 11, and Serre-Tate 1968)
-/

namespace Mo357042Proof

open OMA.S_mo_357042 WeierstrassCurve
open scoped WithZero Classical

noncomputable section

/-! ## Section 1: Weil-Deligne Algebra, Complete Reducibility, Steinberg Normal Form, and Part 1 -/

private lemma weil_rem_mem_ker {W : Type*} [Group W] (deg : W →* Multiplicative ℤ) (frob : W)
    (hfrob : deg frob = Multiplicative.ofAdd 1) (w : W) :
    frob ^ (-Multiplicative.toAdd (deg w)) * w ∈ deg.ker := by
  set k : ℤ := Multiplicative.toAdd (deg w)
  rw [MonoidHom.mem_ker, map_mul, map_zpow, hfrob]
  have h1 : (Multiplicative.ofAdd (1 : ℤ)) ^ (-k) = Multiplicative.ofAdd (-k) := by
    rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id]
  have h2 : deg w = Multiplicative.ofAdd k := (ofAdd_toAdd (deg w)).symm
  rw [h1, h2, ← ofAdd_add, neg_add_cancel]
  rfl

private lemma weil_decomp {W : Type*} [Group W] (deg : W →* Multiplicative ℤ) (frob : W)
    (hfrob : deg frob = Multiplicative.ofAdd 1) (w : W) :
    ∃ k : ℤ, ∃ i ∈ deg.ker, w = frob ^ k * i :=
  ⟨Multiplicative.toAdd (deg w), frob ^ (-Multiplicative.toAdd (deg w)) * w,
    weil_rem_mem_ker deg frob hfrob w, by group⟩

private lemma normChar_apply_val (q : ℕ) (hq : 2 ≤ q) {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) (w : W) :
    (normChar q hq deg w : ℂ) = ((q : ℂ)⁻¹) ^ (Multiplicative.toAdd (deg w)) := rfl

private lemma normChar_mem_ker (q : ℕ) (hq : 2 ≤ q) {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) {i : W} (hi : i ∈ deg.ker) :
    normChar q hq deg i = 1 := by
  apply Units.ext
  rw [normChar_apply_val, MonoidHom.mem_ker.mp hi]
  simp

private lemma normChar_frob (q : ℕ) (hq : 2 ≤ q) {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) {frob : W} (hfrob : deg frob = Multiplicative.ofAdd 1) :
    (normChar q hq deg frob : ℂ) = (q : ℂ)⁻¹ := by
  rw [normChar_apply_val, hfrob]
  simp

private lemma normChar_frob_ne_one (q : ℕ) (hq : 2 ≤ q) {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) {frob : W} (hfrob : deg frob = Multiplicative.ofAdd 1) :
    (normChar q hq deg frob : ℂ) ≠ 1 := by
  rw [normChar_frob q hq deg hfrob]
  intro h
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1 : (q : ℂ) = 1 := by
    have := congrArg (fun z : ℂ => (q : ℂ) * z) h
    simp [hq0] at this
    exact this.symm
  have : q = 1 := @Nat.cast_injective ℂ _ _ q 1 (by simpa using hq1)
  omega

private lemma normChar_frob_sq_ne_one (q : ℕ) (hq : 2 ≤ q) {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) {frob : W} (hfrob : deg frob = Multiplicative.ofAdd 1) :
    ((normChar q hq deg frob : ℂ) ^ 2) ≠ 1 := by
  rw [normChar_frob q hq deg hfrob]
  intro h
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq2 : (q : ℂ) ^ 2 = 1 := by
    have := congrArg (fun z : ℂ => (q : ℂ) ^ 2 * z) h
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hq0), mul_one] at this
    exact this.symm
  have hqn : q ^ 2 = 1 := by
    have : ((q ^ 2 : ℕ) : ℂ) = (1 : ℕ) := by simpa using hq2
    exact Nat.cast_injective this
  nlinarith

private lemma gl2_coe_mul (A B : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    ((A * B : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (A : Matrix (Fin 2) (Fin 2) ℂ) * (B : Matrix (Fin 2) (Fin 2) ℂ) := rfl

private lemma gl2_coe_inv (A : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ :=
  (Matrix.inv_eq_left_inv A.inv_val).symm

private lemma gl2_coe_mul_inv (A : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    (A : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 := by
  rw [← gl2_coe_inv]; exact A.val_inv

private lemma gl2_coe_inv_mul (A : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    (A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (A : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [← gl2_coe_inv]; exact A.inv_val

private lemma gl2_conj_val (P A : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    ((P * A * P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (P : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ) *
        (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := by
  simp only [gl2_coe_mul, gl2_coe_inv]

private lemma diagRep_val {W : Type*} [Group W] (χ₁ χ₂ : W →* ℂˣ) (w : W) :
    (diagRep χ₁ χ₂ w : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![(χ₁ w : ℂ), (χ₂ w : ℂ)] := rfl

private lemma e0_ne_zero : (![1, 0] : Fin 2 → ℂ) ≠ 0 :=
  fun h => one_ne_zero (congrFun h 0)

private lemma gl2_det_ne_zero (A : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    Matrix.det (A : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det (gl2_coe_mul_inv A)
  rw [Matrix.det_mul, Matrix.det_one, h, zero_mul] at h1
  exact zero_ne_one h1

private def gl2OfCols (v₁ v₂ : Fin 2 → ℂ) (hdet : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) :
    Matrix.GeneralLinearGroup (Fin 2) ℂ where
  val := !![v₁ 0, v₂ 0; v₁ 1, v₂ 1]
  inv := !![v₂ 1 / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0), -v₂ 0 / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0);
            -v₁ 1 / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0), v₁ 0 / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)]
  val_inv := by
    have hdet' : v₂ 1 * v₁ 0 - v₁ 1 * v₂ 0 ≠ 0 := by rwa [mul_comm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hdet, hdet'] <;> ring
  inv_val := by
    have hdet' : v₂ 1 * v₁ 0 - v₁ 1 * v₂ 0 ≠ 0 := by rwa [mul_comm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hdet, hdet'] <;> ring

private def unipGL2 (c : ℂ) : Matrix.GeneralLinearGroup (Fin 2) ℂ where
  val := !![1, c; 0, 1]
  inv := !![1, -c; 0, 1]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private def conjRep {W : Type*} [Group W]
    (P : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    W →* Matrix.GeneralLinearGroup (Fin 2) ℂ where
  toFun w := P * ρ w * P⁻¹
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]

private lemma wd_nilpotent (q : ℕ) (hq : 2 ≤ q) {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) (frob : W) (hfrob : deg frob = Multiplicative.ofAdd 1)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ)
    (hWD : IsWeilDeligneRep q hq deg frob ρ N) :
    N * N = 0 := by
  have hconj := hWD.1 frob
  set c : ℂ := (normChar q hq deg frob : ℂ)
  have htr : Matrix.trace N = 0 := by
    have h1 := congrArg Matrix.trace hconj
    rw [Matrix.trace_mul_cycle, gl2_coe_inv_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul] at h1
    have hne : c - 1 ≠ 0 := sub_ne_zero.mpr (normChar_frob_ne_one q hq deg hfrob)
    have h0 : (c - 1) * Matrix.trace N = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h0).resolve_left hne
  have hdet : Matrix.det N = 0 := by
    have h1 := congrArg Matrix.det hconj
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, gl2_coe_mul_inv,
      Matrix.det_one, one_mul, Matrix.det_smul, Fintype.card_fin] at h1
    have hne : c ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (normChar_frob_sq_ne_one q hq deg hfrob)
    have h0 : (c ^ 2 - 1) * Matrix.det N = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h0).resolve_left hne
  have htr' : N 0 0 + N 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
  have hdet' : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 0 := by simpa [Matrix.det_fin_two] using hdet
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination N 0 0 * htr' - hdet'
  · linear_combination N 0 1 * htr'
  · linear_combination N 1 0 * htr'
  · linear_combination N 1 1 * htr' - hdet'

private lemma finite_order_of_mem_ker {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hfin : Set.Finite (Set.range (fun i : deg.ker => ρ i.1)))
    {i : W} (hi : i ∈ deg.ker) :
    ∃ m : ℕ, 1 ≤ m ∧ (ρ i) ^ m = 1 := by
  have hmem : ∀ n : ℕ, (ρ i) ^ n ∈ Set.range (fun j : deg.ker => ρ j.1) := fun n =>
    ⟨⟨i ^ n, deg.ker.pow_mem hi n⟩, map_pow ρ i n⟩
  obtain ⟨a, -, b, -, hab, heq⟩ :=
    Set.Infinite.exists_ne_map_eq_of_mapsTo Set.infinite_univ (fun n _ => hmem n) hfin
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨b - a, by omega, ?_⟩
    have hba : a + (b - a) = b := Nat.add_sub_cancel' hlt.le
    rw [← hba, pow_add] at heq
    exact mul_left_cancel (by simpa using heq.symm : (ρ i) ^ a * (ρ i) ^ (b - a) = (ρ i) ^ a * 1)
  · refine ⟨a - b, by omega, ?_⟩
    have hab' : b + (a - b) = a := Nat.add_sub_cancel' hgt.le
    rw [← hab', pow_add] at heq
    exact mul_left_cancel (by simpa using heq : (ρ i) ^ b * (ρ i) ^ (a - b) = (ρ i) ^ b * 1)

private lemma upper_tri_pow_entry (a b : ℂ) :
    ∀ k : ℕ, (!![a, b; 0, a] ^ k) 0 0 = a ^ k ∧
      (!![a, b; 0, a] ^ k) 1 0 = 0 ∧
      (!![a, b; 0, a] ^ k) 1 1 = a ^ k ∧
      (∀ m : ℕ, k = m + 1 → (!![a, b; 0, a] ^ k) 0 1 = ((m + 1 : ℕ) : ℂ) * a ^ m * b)
  | 0 => ⟨by simp, by simp, by simp, fun m hm => by omega⟩
  | k + 1 => by
    obtain ⟨h00, h10, h11, h01⟩ := upper_tri_pow_entry a b k
    rw [pow_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h10, pow_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h11, pow_succ]
    · intro m hm
      have hkm : k = m := by omega
      subst hkm
      cases k with
      | zero => simp [Matrix.mul_apply, Fin.sum_univ_two]
      | succ n =>
        have hprev := h01 n rfl
        simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, h10, h11, hprev, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        push_cast
        ring

private lemma upper_tri_eq_scalar_of_finite_order {M : Matrix (Fin 2) (Fin 2) ℂ}
    {a : ℂ} (ha : a ≠ 0) (h00 : M 0 0 = a) (h10 : M 1 0 = 0) (h11 : M 1 1 = a)
    {m : ℕ} (hm : 1 ≤ m) (hpow : M ^ m = 1) :
    M 0 1 = 0 := by
  have hM : M = !![a, M 0 1; 0, a] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h10, h11]
  rw [hM] at hpow
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h01 := (upper_tri_pow_entry a (M 0 1) (k + 1)).2.2.2 k rfl
  have he : (!![a, M 0 1; 0, a] ^ (k + 1)) 0 1 = 0 := by rw [hpow]; simp
  rw [he] at h01
  have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have ha0 : a ^ k ≠ 0 := pow_ne_zero k ha
  exact (mul_eq_zero.mp h01.symm).resolve_left (mul_ne_zero hk0 ha0)

private lemma exists_upper_triangular_of_reducible {W : Type*} [Group W]
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (hred : IsReducibleRep ρ) :
    ∃ P : Matrix.GeneralLinearGroup (Fin 2) ℂ,
      ∀ w : W, ((P * ρ w * P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
  obtain ⟨L, hdim, hinv⟩ := hred
  have hne : L ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hLspan : L = Submodule.span ℂ {v} := by
    have hle : Submodule.span ℂ {v} ≤ L := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL)
    have hfd : Module.finrank ℂ (Submodule.span ℂ {v}) = 1 := finrank_span_singleton hv0
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hfd, hdim])).symm
  have hex_w : ∃ v₂ : Fin 2 → ℂ, v 0 * v₂ 1 - v 1 * v₂ 0 ≠ 0 := by
    by_cases h0 : v 0 ≠ 0
    · exact ⟨![0, 1], by simp [h0]⟩
    · push Not at h0
      have h1 : v 1 ≠ 0 := by
        intro h1; apply hv0; ext i; fin_cases i <;> assumption
      exact ⟨![1, 0], by simp [h0, h1]⟩
  obtain ⟨v₂, hdet⟩ := hex_w
  let Q := gl2OfCols v v₂ hdet
  refine ⟨Q⁻¹, fun w => ?_⟩
  have hmul : (ρ w : Matrix (Fin 2) (Fin 2) ℂ).mulVec v ∈ L := hinv w v hvL
  rw [hLspan, Submodule.mem_span_singleton] at hmul
  obtain ⟨c, hc⟩ := hmul
  have hQ0 : (Q : Matrix (Fin 2) (Fin 2) ℂ).mulVec ![1, 0] = v := by
    ext i; fin_cases i <;> simp [Q, gl2OfCols, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hQe : ((Q⁻¹ * ρ w * Q : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).mulVec
      ![1, 0] = c • ![1, 0] := by
    have hcoe : ((Q⁻¹ * ρ w * Q : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        (Q : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (ρ w : Matrix (Fin 2) (Fin 2) ℂ) *
          (Q : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp only [gl2_coe_mul, gl2_coe_inv]
    rw [hcoe, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ0, ← hc, Matrix.mulVec_smul,
      ← hQ0, Matrix.mulVec_mulVec, gl2_coe_inv_mul, Matrix.one_mulVec]
  have h1 := congrFun hQe 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero] at h1
  simpa [inv_inv] using h1

private lemma upper_tri_diag_hom {W : Type*} [Group W]
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hUT : ∀ w : W, (ρ w : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) :
    ∃ χ₁ χ₂ : W →* ℂˣ,
      (∀ w : W, (ρ w : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (χ₁ w : ℂ)) ∧
      (∀ w : W, (ρ w : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (χ₂ w : ℂ)) := by
  have hnz : ∀ w : W, (ρ w : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0 ∧
      (ρ w : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := by
    intro w
    have hd := gl2_det_ne_zero (ρ w)
    rw [Matrix.det_fin_two, hUT w, mul_zero, sub_zero] at hd
    exact mul_ne_zero_iff.mp hd
  let χ₁ : W →* ℂˣ :=
    { toFun := fun w => Units.mk0 ((ρ w : Matrix (Fin 2) (Fin 2) ℂ) 0 0) (hnz w).1
      map_one' := by apply Units.ext; simp
      map_mul' := fun x y => by
        apply Units.ext
        simp only [Units.val_mul, Units.val_mk0, map_mul, gl2_coe_mul, Matrix.mul_apply,
          Fin.sum_univ_two, hUT y, mul_zero, add_zero] }
  let χ₂ : W →* ℂˣ :=
    { toFun := fun w => Units.mk0 ((ρ w : Matrix (Fin 2) (Fin 2) ℂ) 1 1) (hnz w).2
      map_one' := by apply Units.ext; simp
      map_mul' := fun x y => by
        apply Units.ext
        simp only [Units.val_mul, Units.val_mk0, map_mul, gl2_coe_mul, Matrix.mul_apply,
          Fin.sum_univ_two, hUT x, zero_mul, zero_add] }
  exact ⟨χ₁, χ₂, fun _ => rfl, fun _ => rfl⟩

private lemma diagRep_of_all_diag {W : Type*} [Group W]
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (h10 : ∀ w : W, (ρ w : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0)
    (h01 : ∀ w : W, (ρ w : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0) :
    ∃ χ₁ χ₂ : W →* ℂˣ, ∀ w : W,
      (ρ w : Matrix (Fin 2) (Fin 2) ℂ) = (diagRep χ₁ χ₂ w : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨χ₁, χ₂, h00, h11⟩ := upper_tri_diag_hom ρ h10
  refine ⟨χ₁, χ₂, fun w => ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagRep, diagGL2, h00 w, h11 w, h01 w, h10 w]

private lemma complete_reducibility (q : ℕ) (hq : 2 ≤ q) {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) (frob : W) (hfrob : deg frob = Multiplicative.ofAdd 1)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ)
    (hWD : IsWeilDeligneRep q hq deg frob ρ N) (hred : IsReducibleRep ρ) :
    ∃ (P : Matrix.GeneralLinearGroup (Fin 2) ℂ) (χ₁ χ₂ : W →* ℂˣ),
      ∀ w : W,
        (P : Matrix (Fin 2) (Fin 2) ℂ) * (ρ w : Matrix (Fin 2) (Fin 2) ℂ) *
          (P⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = (diagRep χ₁ χ₂ w : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨P₀, hUT⟩ := exists_upper_triangular_of_reducible ρ hred
  let ρ' := conjRep P₀ ρ
  have hUT' : ∀ w : W, (ρ' w : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := hUT
  obtain ⟨χ₁, χ₂, h00, h11⟩ := upper_tri_diag_hom ρ' hUT'
  have hfin' : Set.Finite (Set.range (fun i : deg.ker => ρ' i.1)) := by
    have hsub : Set.range (fun i : deg.ker => ρ' i.1) =
        (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ => P₀ * g * P₀⁻¹) ''
          Set.range (fun i : deg.ker => ρ i.1) := by
      ext x; simp [ρ', conjRep]
    rw [hsub]
    exact hWD.2.1.image _
  by_cases hcase : ∀ i ∈ deg.ker, χ₁ i = χ₂ i
  · have hscalar : ∀ i ∈ deg.ker, (ρ' i : Matrix (Fin 2) (Fin 2) ℂ) = (χ₁ i : ℂ) • 1 := by
      intro i hi
      obtain ⟨m, hm, hpow⟩ := finite_order_of_mem_ker deg ρ' hfin' hi
      have hpowM : (ρ' i : Matrix (Fin 2) (Fin 2) ℂ) ^ m = 1 := by
        have := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ =>
          (g : Matrix (Fin 2) (Fin 2) ℂ)) hpow
        simpa using this
      have h01 : (ρ' i : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 :=
        upper_tri_eq_scalar_of_finite_order (χ₁ i).ne_zero (h00 i) (hUT' i)
          ((h11 i).trans (congrArg Units.val (hcase i hi).symm)) hm hpowM
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [h00 i, hUT' i, h01, h11 i, hcase i hi]
    obtain ⟨P₁, d₁, d₂, hdiagF⟩ := hWD.2.2
    let ρ'' := conjRep P₁ ρ
    have hdiag_frob : (ρ'' frob : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![d₁, d₂] := by
      simpa [ρ'', conjRep, gl2_conj_val] using hdiagF
    have hdiag_ker : ∀ i ∈ deg.ker, (ρ'' i : Matrix (Fin 2) (Fin 2) ℂ) = (χ₁ i : ℂ) • 1 := by
      intro i hi
      have hρi : (ρ i : Matrix (Fin 2) (Fin 2) ℂ) = (χ₁ i : ℂ) • 1 := by
        have h1 : (P₀ : Matrix (Fin 2) (Fin 2) ℂ) * (ρ i : Matrix (Fin 2) (Fin 2) ℂ) *
            (P₀ : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = (χ₁ i : ℂ) • 1 := by
          simpa [ρ', conjRep, gl2_conj_val] using hscalar i hi
        calc (ρ i : Matrix (Fin 2) (Fin 2) ℂ)
            = (P₀ : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * ((P₀ : Matrix (Fin 2) (Fin 2) ℂ) *
                (ρ i : Matrix (Fin 2) (Fin 2) ℂ) * (P₀ : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *
                (P₀ : Matrix (Fin 2) (Fin 2) ℂ) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (P₀ : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ (P₀ : Matrix (Fin 2) (Fin 2) ℂ),
                gl2_coe_inv_mul, Matrix.one_mul, Matrix.mul_one]
          _ = (P₀ : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * ((χ₁ i : ℂ) • 1) *
                (P₀ : Matrix (Fin 2) (Fin 2) ℂ) := by rw [h1]
          _ = (χ₁ i : ℂ) • 1 := by
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, gl2_coe_inv_mul]
      rw [show (ρ'' i : Matrix (Fin 2) (Fin 2) ℂ) = (P₁ : Matrix (Fin 2) (Fin 2) ℂ) *
        (ρ i : Matrix (Fin 2) (Fin 2) ℂ) * (P₁ : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ from gl2_conj_val P₁ (ρ i),
        hρi, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, gl2_coe_mul_inv]
    have hnzF : d₁ ≠ 0 ∧ d₂ ≠ 0 := by
      have hd := gl2_det_ne_zero (ρ'' frob)
      rw [hdiag_frob, Matrix.det_diagonal, Fin.prod_univ_two] at hd
      exact mul_ne_zero_iff.mp hd
    have hpow_diag : ∀ k : ℤ, ((ρ'' frob ^ k : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![d₁ ^ k, d₂ ^ k] := by
      intro k
      have hfd : ρ'' frob = diagGL2 (Units.mk0 d₁ hnzF.1) (Units.mk0 d₂ hnzF.2) := by
        apply Units.ext; exact hdiag_frob
      rw [hfd]
      let φ : ℂˣ × ℂˣ →* Matrix.GeneralLinearGroup (Fin 2) ℂ :=
        { toFun := fun p => diagGL2 p.1 p.2
          map_one' := by
            apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL2]
          map_mul' := fun p₁ p₂ => by
            apply Units.ext; ext i j
            fin_cases i <;> fin_cases j <;> simp [diagGL2, Matrix.mul_apply, Fin.sum_univ_two] }
      have hpow_g : diagGL2 (Units.mk0 d₁ hnzF.1) (Units.mk0 d₂ hnzF.2) ^ k =
          diagGL2 (Units.mk0 d₁ hnzF.1 ^ k) (Units.mk0 d₂ hnzF.2 ^ k) := by
        simpa [φ] using (map_zpow φ (Units.mk0 d₁ hnzF.1, Units.mk0 d₂ hnzF.2) k).symm
      rw [hpow_g]
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL2]
    have hall : ∀ w : W, (ρ'' w : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ∧
        (ρ'' w : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
      intro w
      obtain ⟨k, i, hi, rfl⟩ := weil_decomp deg frob hfrob w
      rw [map_mul, map_zpow, gl2_coe_mul, hpow_diag k, hdiag_ker i hi]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    obtain ⟨ψ₁, ψ₂, hψ⟩ := diagRep_of_all_diag ρ'' (fun w => (hall w).1) (fun w => (hall w).2)
    exact ⟨P₁, ψ₁, ψ₂, fun w => by simpa [ρ'', conjRep, gl2_conj_val] using hψ w⟩
  · push Not at hcase
    obtain ⟨i₀, hi₀, hne⟩ := hcase
    set a : ℂ := (χ₁ i₀ : ℂ)
    set d : ℂ := (χ₂ i₀ : ℂ)
    have hda : d - a ≠ 0 := sub_ne_zero.mpr (fun h => hne (Units.ext h.symm))
    let c : ℂ := (ρ' i₀ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 / (d - a)
    let U := unipGL2 (-c)
    let ρ'' := conjRep U ρ'
    have hρ''_val : ∀ w : W, (ρ'' w : Matrix (Fin 2) (Fin 2) ℂ) =
        !![1, -c; 0, 1] * (ρ' w : Matrix (Fin 2) (Fin 2) ℂ) * !![1, c; 0, 1] := fun w => by
      change (U : Matrix (Fin 2) (Fin 2) ℂ) * (ρ' w : Matrix (Fin 2) (Fin 2) ℂ) * U.inv = _
      simp [U, unipGL2]
    have hUT'' : ∀ w : W, (ρ'' w : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ∧
        (ρ'' w : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (χ₁ w : ℂ) ∧
        (ρ'' w : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (χ₂ w : ℂ) := by
      intro w
      rw [hρ''_val w]
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hUT' w, h00 w, h11 w]
    have hi0_diag : (ρ'' i₀ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
      rw [hρ''_val i₀]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hUT' i₀, h00 i₀, h11 i₀]
      change (1 * a + -c * 0) * c + (1 * (ρ' i₀ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 + -c * d) * 1 = 0
      simp only [c]; field_simp [hda]; ring
    have hfin'' : Set.Finite (Set.range (fun i : deg.ker => ρ'' i.1)) := by
      have hsub : Set.range (fun i : deg.ker => ρ'' i.1) =
          (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ => U * g * U⁻¹) ''
            Set.range (fun i : deg.ker => ρ' i.1) := by
        ext x; simp [ρ'', conjRep]
      rw [hsub]
      exact hfin'.image _
    have hker_01 : ∀ i ∈ deg.ker, (ρ'' i : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
      intro i hi
      let comm := i * i₀ * i⁻¹ * i₀⁻¹
      have hcomm_mem : comm ∈ deg.ker := by
        rw [MonoidHom.mem_ker]
        simp [comm, MonoidHom.mem_ker.mp hi, MonoidHom.mem_ker.mp hi₀]
      obtain ⟨m, hm, hpow⟩ := finite_order_of_mem_ker deg ρ'' hfin'' hcomm_mem
      have hpowM : (ρ'' comm : Matrix (Fin 2) (Fin 2) ℂ) ^ m = 1 := by
        have := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ =>
          (g : Matrix (Fin 2) (Fin 2) ℂ)) hpow
        simpa using this
      have hc00 : (ρ'' comm : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := by
        rw [(hUT'' comm).2.1]
        have : χ₁ comm = 1 := by simp [comm, mul_comm, mul_left_comm]
        rw [this]; rfl
      have hc11 : (ρ'' comm : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
        rw [(hUT'' comm).2.2]
        have : χ₂ comm = 1 := by simp [comm, mul_comm, mul_left_comm]
        rw [this]; rfl
      have hc01 : (ρ'' comm : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 :=
        upper_tri_eq_scalar_of_finite_order one_ne_zero hc00 (hUT'' comm).1 hc11 hm hpowM
      have hcomm1 : ρ'' comm = 1 := by
        apply Units.ext; ext r c
        fin_cases r <;> fin_cases c <;> simp [hc00, (hUT'' comm).1, hc01, hc11]
      have hcomm_eq : ρ'' i * ρ'' i₀ = ρ'' i₀ * ρ'' i := by
        have h1 : ρ'' i * ρ'' i₀ * (ρ'' i)⁻¹ * (ρ'' i₀)⁻¹ = 1 := by
          simpa [comm, map_mul, map_inv] using hcomm1
        calc ρ'' i * ρ'' i₀
            = (ρ'' i * ρ'' i₀ * (ρ'' i)⁻¹ * (ρ'' i₀)⁻¹) * (ρ'' i₀ * ρ'' i) := by group
          _ = ρ'' i₀ * ρ'' i := by rw [h1, one_mul]
      have h01_eq := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ =>
        (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hcomm_eq
      simp only [gl2_coe_mul, Matrix.mul_apply, Fin.sum_univ_two, (hUT'' i).1, (hUT'' i).2.1,
        (hUT'' i).2.2, (hUT'' i₀).1, (hUT'' i₀).2.1, (hUT'' i₀).2.2, hi0_diag] at h01_eq
      have h0 : (d - a) * (ρ'' i : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
        linear_combination h01_eq
      exact (mul_eq_zero.mp h0).resolve_left hda
    have hall_01 : ∀ w : W, (ρ'' w : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
      intro w
      let j := w⁻¹ * i₀ * w
      have hj : j ∈ deg.ker := by
        rw [MonoidHom.mem_ker]; simp [j, MonoidHom.mem_ker.mp hi₀]
      have hj_eq : ρ'' j = ρ'' i₀ := by
        apply Units.ext; ext r c
        have hχ₁j : χ₁ j = χ₁ i₀ := by simp [j, mul_comm, mul_left_comm]
        have hχ₂j : χ₂ j = χ₂ i₀ := by simp [j, mul_comm, mul_left_comm]
        fin_cases r <;> fin_cases c <;>
          simp [(hUT'' j).1, (hUT'' j).2.1, (hUT'' j).2.2, hker_01 j hj,
            (hUT'' i₀).1, (hUT'' i₀).2.1, (hUT'' i₀).2.2, hi0_diag, hχ₁j, hχ₂j]
      have hcomm_eq : ρ'' i₀ * ρ'' w = ρ'' w * ρ'' i₀ := by
        conv_rhs => rw [← hj_eq]
        rw [← map_mul, ← map_mul]
        congr 1; simp only [j]; group
      have h01_eq := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ =>
        (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hcomm_eq
      simp only [gl2_coe_mul, Matrix.mul_apply, Fin.sum_univ_two, (hUT'' w).2.1,
        (hUT'' w).2.2, (hUT'' i₀).2.1, (hUT'' i₀).2.2, hi0_diag] at h01_eq
      have h0 : (d - a) * (ρ'' w : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
        linear_combination -h01_eq
      exact (mul_eq_zero.mp h0).resolve_left hda
    refine ⟨U * P₀, χ₁, χ₂, fun w => ?_⟩
    have hconj : (U * P₀ : Matrix.GeneralLinearGroup (Fin 2) ℂ) * ρ w * (U * P₀)⁻¹ = ρ'' w := by
      simp [ρ'', ρ', conjRep, mul_assoc]
    have hM : ((U * P₀ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        (ρ w : Matrix (Fin 2) (Fin 2) ℂ) *
        ((U * P₀ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
        (ρ'' w : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← gl2_conj_val, hconj]
    rw [hM]
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [diagRep_val, (hUT'' w).1, (hUT'' w).2.1, (hUT'' w).2.2, hall_01 w]

private lemma reducible_of_comm {W : Type*} [Group W]
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hcomm : ∀ w₁ w₂ : W, ρ w₁ * ρ w₂ = ρ w₂ * ρ w₁) :
    IsReducibleRep ρ := by
  by_cases hsc : ∀ w : W, ∃ c : ℂ, (ρ w : Matrix (Fin 2) (Fin 2) ℂ) = c • 1
  · refine ⟨Submodule.span ℂ {![1, 0]}, finrank_span_singleton e0_ne_zero, ?_⟩
    intro w v hv
    rw [Submodule.mem_span_singleton] at hv ⊢
    obtain ⟨t, rfl⟩ := hv
    obtain ⟨c, hc⟩ := hsc w
    refine ⟨c * t, ?_⟩
    rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
  · push Not at hsc
    obtain ⟨w₀, hw₀⟩ := hsc
    set A : Matrix (Fin 2) (Fin 2) ℂ := (ρ w₀ : Matrix (Fin 2) (Fin 2) ℂ)
    have hnotsc : A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 0 0 ≠ A 1 1 := by
      by_contra h; push Not at h
      apply hw₀ (A 0 0)
      ext i j; fin_cases i <;> fin_cases j <;> simp [h]
    obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq ((A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0) two_pos
    let μ : ℂ := (A 0 0 + A 1 1 + δ) / 2
    have hdetμ : (A 0 0 - μ) * (A 1 1 - μ) - A 0 1 * A 1 0 = 0 := by
      simp only [μ]; linear_combination hδ / 4
    have heig : ∃ (μ₀ : ℂ) (v₀ : Fin 2 → ℂ), v₀ ≠ 0 ∧ A.mulVec v₀ = μ₀ • v₀ ∧
        ∀ v : Fin 2 → ℂ, A.mulVec v = μ₀ • v → v ∈ Submodule.span ℂ {v₀} := by
      by_cases h01 : A 0 1 ≠ 0
      · refine ⟨μ, ![A 0 1, μ - A 0 0], fun h => h01 (congrFun h 0), ?_, ?_⟩
        · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          · ring
          · linear_combination -hdetμ
        · intro v hv
          rw [Submodule.mem_span_singleton]
          refine ⟨v 0 / A 0 1, ?_⟩
          have hrow0 := congrFun hv 0
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hrow0
          have hv1 : A 0 1 * v 1 = (μ - A 0 0) * v 0 := by linear_combination hrow0
          ext i; fin_cases i <;> simp
          · field_simp [h01]
          · field_simp [h01]; linear_combination -hv1
      · by_cases h10 : A 1 0 ≠ 0
        · refine ⟨μ, ![μ - A 1 1, A 1 0], fun h => h10 (congrFun h 1), ?_, ?_⟩
          · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            · linear_combination -hdetμ
            · ring
          · intro v hv
            rw [Submodule.mem_span_singleton]
            refine ⟨v 1 / A 1 0, ?_⟩
            have hrow1 := congrFun hv 1
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hrow1
            have hv0 : A 1 0 * v 0 = (μ - A 1 1) * v 1 := by linear_combination hrow1
            ext i; fin_cases i <;> simp
            · field_simp [h10]; linear_combination -hv0
            · field_simp [h10]
        · have hne : A 0 0 ≠ A 1 1 := by tauto
          push Not at h01 h10
          refine ⟨A 0 0, ![1, 0], e0_ne_zero, ?_, ?_⟩
          · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h10]
          · intro v hv
            rw [Submodule.mem_span_singleton]
            refine ⟨v 0, ?_⟩
            have hrow1 := congrFun hv 1
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, zero_mul, zero_add,
              Pi.smul_apply, smul_eq_mul] at hrow1
            have hv1 : v 1 = 0 := by
              have : (A 0 0 - A 1 1) * v 1 = 0 := by linear_combination -hrow1
              exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
            ext i; fin_cases i <;> simp [hv1]
    obtain ⟨μ₀, v₀, hv0, hAv0, huniq⟩ := heig
    refine ⟨Submodule.span ℂ {v₀}, finrank_span_singleton hv0, ?_⟩
    intro w v hv
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨t, rfl⟩ := hv
    rw [Matrix.mulVec_smul]
    refine Submodule.smul_mem _ t (huniq _ ?_)
    have hcM : A * (ρ w : Matrix (Fin 2) (Fin 2) ℂ) = (ρ w : Matrix (Fin 2) (Fin 2) ℂ) * A := by
      exact congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ =>
        (g : Matrix (Fin 2) (Fin 2) ℂ)) (hcomm w₀ w)
    rw [Matrix.mulVec_mulVec, hcM, ← Matrix.mulVec_mulVec, hAv0, Matrix.mulVec_smul]

private lemma reducible_of_unramified {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) (frob : W) (hfrob : deg frob = Multiplicative.ofAdd 1)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hunram : ∀ i ∈ deg.ker, ρ i = 1) :
    IsReducibleRep ρ := by
  apply reducible_of_comm
  intro w₁ w₂
  obtain ⟨k₁, i₁, hi₁, rfl⟩ := weil_decomp deg frob hfrob w₁
  obtain ⟨k₂, i₂, hi₂, rfl⟩ := weil_decomp deg frob hfrob w₂
  simp only [map_mul, map_zpow, hunram i₁ hi₁, hunram i₂ hi₂, mul_one, ← zpow_add, add_comm]

private lemma steinberg_normal_form (q : ℕ) (hq : 2 ≤ q) {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) (frob : W) (hfrob : deg frob = Multiplicative.ofAdd 1)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ)
    (hWD : IsWeilDeligneRep q hq deg frob ρ N) (hN : N ≠ 0) :
    (∃! χ : W →* ℂˣ, WDEquiv ρ N (steinbergRep q hq deg χ) stdNilpotent) ∧
    (∀ c : ℂ, c ≠ 0 → WDEquiv ρ (c • N) ρ N) := by
  have hN2 : N * N = 0 := wd_nilpotent q hq deg frob hfrob ρ N hWD
  have hex_v : ∃ v₂ : Fin 2 → ℂ, N.mulVec v₂ ≠ 0 := by
    by_contra h; push_neg at h
    apply hN; ext i j
    fin_cases j
    · have := congrFun (h ![1, 0]) i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    · have := congrFun (h ![0, 1]) i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  obtain ⟨v₂, hv1_ne⟩ := hex_v
  let v₁ : Fin 2 → ℂ := N.mulVec v₂
  have hNv1 : N.mulVec v₁ = 0 := by
    change N.mulVec (N.mulVec v₂) = 0
    rw [Matrix.mulVec_mulVec, hN2, Matrix.zero_mulVec]
  have hdet_v : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := by
    intro hdet0
    have hdep : ∃ c : ℂ, v₂ = c • v₁ := by
      by_cases h0 : v₁ 0 ≠ 0
      · refine ⟨v₂ 0 / v₁ 0, ?_⟩
        ext i; fin_cases i <;> simp
        · field_simp [h0]
        · field_simp [h0]; linear_combination hdet0
      · push_neg at h0
        have h1 : v₁ 1 ≠ 0 := by
          intro h1; apply hv1_ne; ext i; fin_cases i <;> assumption
        refine ⟨v₂ 1 / v₁ 1, ?_⟩
        ext i; fin_cases i <;> simp
        · rw [h0, mul_zero]
          have : v₁ 1 * v₂ 0 = 0 := by linear_combination -hdet0 + v₂ 1 * h0
          exact (mul_eq_zero.mp this).resolve_left h1
        · field_simp [h1]
    obtain ⟨c, hc⟩ := hdep
    apply hv1_ne
    change N.mulVec v₂ = 0
    rw [hc, Matrix.mulVec_smul, hNv1, smul_zero]
  let Q := gl2OfCols v₁ v₂ hdet_v
  have hQ_N : (Q : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * N * (Q : Matrix (Fin 2) (Fin 2) ℂ) =
      stdNilpotent := by
    have hNQ : N * (Q : Matrix (Fin 2) (Fin 2) ℂ) =
        (Q : Matrix (Fin 2) (Fin 2) ℂ) * stdNilpotent := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Q, gl2OfCols, stdNilpotent, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hNv1 0
      · simp [v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hNv1 1
      · simp [v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [Matrix.mul_assoc, hNQ, ← Matrix.mul_assoc, gl2_coe_inv_mul, Matrix.one_mul]
  let ρ' := conjRep Q⁻¹ ρ
  have hρ'_val : ∀ w : W, (ρ' w : Matrix (Fin 2) (Fin 2) ℂ) =
      (Q : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (ρ w : Matrix (Fin 2) (Fin 2) ℂ) *
        (Q : Matrix (Fin 2) (Fin 2) ℂ) := fun w => by
    change ((Q⁻¹ * ρ w * Q : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = _
    simp only [gl2_coe_mul, gl2_coe_inv]
  have hWD'_eq : ∀ w : W,
      (ρ' w : Matrix (Fin 2) (Fin 2) ℂ) * stdNilpotent =
        (normChar q hq deg w : ℂ) • (stdNilpotent * (ρ' w : Matrix (Fin 2) (Fin 2) ℂ)) := by
    intro w
    have h1 := hWD.1 w
    have h2 : (ρ w : Matrix (Fin 2) (Fin 2) ℂ) * N =
        (normChar q hq deg w : ℂ) • (N * (ρ w : Matrix (Fin 2) (Fin 2) ℂ)) := by
      calc (ρ w : Matrix (Fin 2) (Fin 2) ℂ) * N
          = (ρ w : Matrix (Fin 2) (Fin 2) ℂ) * N * ((ρ w : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *
              (ρ w : Matrix (Fin 2) (Fin 2) ℂ)) := by
            rw [gl2_coe_inv_mul, Matrix.mul_one]
        _ = (ρ w : Matrix (Fin 2) (Fin 2) ℂ) * N * (ρ w : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *
              (ρ w : Matrix (Fin 2) (Fin 2) ℂ) := by simp only [Matrix.mul_assoc]
        _ = (normChar q hq deg w : ℂ) • (N * (ρ w : Matrix (Fin 2) (Fin 2) ℂ)) := by
            rw [h1, Matrix.smul_mul]
    rw [hρ'_val w, ← hQ_N]
    have hL : (Q : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (ρ w : Matrix (Fin 2) (Fin 2) ℂ) *
        (Q : Matrix (Fin 2) (Fin 2) ℂ) *
        ((Q : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * N * (Q : Matrix (Fin 2) (Fin 2) ℂ)) =
        (Q : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * ((ρ w : Matrix (Fin 2) (Fin 2) ℂ) * N) *
          (Q : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Q : Matrix (Fin 2) (Fin 2) ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)⁻¹,
        gl2_coe_mul_inv, Matrix.one_mul]
    have hR : (Q : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * N * (Q : Matrix (Fin 2) (Fin 2) ℂ) *
        ((Q : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (ρ w : Matrix (Fin 2) (Fin 2) ℂ) *
          (Q : Matrix (Fin 2) (Fin 2) ℂ)) =
        (Q : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (N * (ρ w : Matrix (Fin 2) (Fin 2) ℂ)) *
          (Q : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Q : Matrix (Fin 2) (Fin 2) ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)⁻¹,
        gl2_coe_mul_inv, Matrix.one_mul]
    rw [hL, hR, h2, Matrix.mul_smul, Matrix.smul_mul]
  have hUT' : ∀ w : W, (ρ' w : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    intro w
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) (hWD'_eq w)
    simpa [stdNilpotent, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h11
  have h00_eq : ∀ w : W, (ρ' w : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      (normChar q hq deg w : ℂ) * (ρ' w : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
    intro w
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) (hWD'_eq w)
    simpa [stdNilpotent, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h01
  obtain ⟨χ₁, χ, h00, h11⟩ := upper_tri_diag_hom ρ' hUT'
  have hχ₁_eq : ∀ w : W, (χ₁ w : ℂ) = (normChar q hq deg w : ℂ) * (χ w : ℂ) := fun w => by
    rw [← h00 w, ← h11 w, h00_eq w]
  have hfin' : Set.Finite (Set.range (fun i : deg.ker => ρ' i.1)) := by
    have hsub : Set.range (fun i : deg.ker => ρ' i.1) =
        (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ => Q⁻¹ * g * Q) ''
          Set.range (fun i : deg.ker => ρ i.1) := by
      ext x; simp [ρ', conjRep]
    rw [hsub]
    exact hWD.2.1.image _
  have hker_01 : ∀ i ∈ deg.ker, (ρ' i : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    intro i hi
    obtain ⟨m, hm, hpow⟩ := finite_order_of_mem_ker deg ρ' hfin' hi
    have hpowM : (ρ' i : Matrix (Fin 2) (Fin 2) ℂ) ^ m = 1 := by
      have := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ =>
        (g : Matrix (Fin 2) (Fin 2) ℂ)) hpow
      simpa using this
    have hi00 : (ρ' i : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (χ i : ℂ) := by
      rw [h00 i, hχ₁_eq i, normChar_mem_ker q hq deg hi]; simp
    exact upper_tri_eq_scalar_of_finite_order (χ i).ne_zero hi00 (hUT' i) (h11 i) hm hpowM
  set a : ℂ := (normChar q hq deg frob : ℂ) * (χ frob : ℂ)
  set d : ℂ := (χ frob : ℂ)
  have hda : d - a ≠ 0 := by
    intro h
    have h1 : (1 - (normChar q hq deg frob : ℂ)) * d = 0 := by linear_combination h
    have h2 : 1 - (normChar q hq deg frob : ℂ) = 0 :=
      (mul_eq_zero.mp h1).resolve_right (χ frob).ne_zero
    exact normChar_frob_ne_one q hq deg hfrob (sub_eq_zero.mp h2).symm
  let c : ℂ := (ρ' frob : Matrix (Fin 2) (Fin 2) ℂ) 0 1 / (d - a)
  let U := unipGL2 (-c)
  let P := U * Q⁻¹
  have hU_inv : (U : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = !![1, c; 0, 1] := by
    rw [← gl2_coe_inv]; simp [U, unipGL2]
  have hP_val : (P : Matrix (Fin 2) (Fin 2) ℂ) =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * (Q : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := by
    simp only [P, gl2_coe_mul, gl2_coe_inv]
  have hP_inv_val : (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      (Q : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := by
    rw [← gl2_coe_inv]; simp only [P, mul_inv_rev, inv_inv, gl2_coe_mul, gl2_coe_inv]
  have hP_N : (P : Matrix (Fin 2) (Fin 2) ℂ) * N * (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      stdNilpotent := by
    have h1 : (P : Matrix (Fin 2) (Fin 2) ℂ) * N * (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
        (U : Matrix (Fin 2) (Fin 2) ℂ) *
          ((Q : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * N * (Q : Matrix (Fin 2) (Fin 2) ℂ)) *
          (U : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := by
      rw [hP_inv_val, hP_val]; simp only [Matrix.mul_assoc]
    rw [h1, hQ_N, hU_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, unipGL2, stdNilpotent, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hP_conj_eq : ∀ w : W,
      (P : Matrix (Fin 2) (Fin 2) ℂ) * (ρ w : Matrix (Fin 2) (Fin 2) ℂ) *
        (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * (ρ' w : Matrix (Fin 2) (Fin 2) ℂ) *
        (U : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := fun w => by
    rw [hP_inv_val, hP_val, hρ'_val w]; simp only [Matrix.mul_assoc]
  have hP_frob : (P : Matrix (Fin 2) (Fin 2) ℂ) * (ρ frob : Matrix (Fin 2) (Fin 2) ℂ) *
      (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = (steinbergRep q hq deg χ frob : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hP_conj_eq frob, hU_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [U, unipGL2, steinbergRep, diagRep_val, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.diagonal_apply, MonoidHom.mul_apply, Units.val_mul, hUT' frob, h00 frob, h11 frob,
        hχ₁_eq frob]
    · simp
    · change (1 * a + -c * 0) * c + (1 * (ρ' frob : Matrix (Fin 2) (Fin 2) ℂ) 0 1 + -c * d) * 1 = 0
      simp only [c]; field_simp [hda]; ring
    · simp
    · simp
  have hP_ker : ∀ i ∈ deg.ker,
      (P : Matrix (Fin 2) (Fin 2) ℂ) * (ρ i : Matrix (Fin 2) (Fin 2) ℂ) *
        (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = (steinbergRep q hq deg χ i : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro i hi
    rw [hP_conj_eq i, hU_inv]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [U, unipGL2, steinbergRep, diagRep_val, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, hUT' i, h00 i, h11 i, hχ₁_eq i, hker_01 i hi, normChar_mem_ker q hq deg hi] <;> ring
  have hP_all : ∀ w : W,
      (P : Matrix (Fin 2) (Fin 2) ℂ) * (ρ w : Matrix (Fin 2) (Fin 2) ℂ) *
        (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = (steinbergRep q hq deg χ w : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro w
    obtain ⟨k, i, hi, rfl⟩ := weil_decomp deg frob hfrob w
    have hconj_eq : conjRep P ρ (frob ^ k * i) = steinbergRep q hq deg χ (frob ^ k * i) := by
      rw [map_mul, map_zpow, map_mul, map_zpow]
      have hf : conjRep P ρ frob = steinbergRep q hq deg χ frob :=
        Units.ext (by rw [conjRep]; simpa [gl2_conj_val] using hP_frob)
      have hi' : conjRep P ρ i = steinbergRep q hq deg χ i :=
        Units.ext (by rw [conjRep]; simpa [gl2_conj_val] using hP_ker i hi)
      rw [hf, hi']
    simpa [conjRep, gl2_conj_val] using congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ =>
      (g : Matrix (Fin 2) (Fin 2) ℂ)) hconj_eq
  have hEx : WDEquiv ρ N (steinbergRep q hq deg χ) stdNilpotent := ⟨P, hP_all, hP_N⟩
  refine ⟨⟨χ, hEx, ?_⟩, ?_⟩
  · intro χ' ⟨P', hP'ρ, hP'N⟩
    let R := P' * P⁻¹
    have hR_val : (R : Matrix (Fin 2) (Fin 2) ℂ) =
        (P' : Matrix (Fin 2) (Fin 2) ℂ) * (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := by
      simp only [R, gl2_coe_mul, gl2_coe_inv]
    have hR_inv_val : (R : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
        (P : Matrix (Fin 2) (Fin 2) ℂ) * (P' : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := by
      rw [← gl2_coe_inv]; simp only [R, mul_inv_rev, inv_inv, gl2_coe_mul, gl2_coe_inv]
    have hRN : (R : Matrix (Fin 2) (Fin 2) ℂ) * stdNilpotent =
        stdNilpotent * (R : Matrix (Fin 2) (Fin 2) ℂ) := by
      have h1 : (R : Matrix (Fin 2) (Fin 2) ℂ) * stdNilpotent * (R : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
          stdNilpotent := by
        rw [← hP_N, hR_inv_val, hR_val]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ (P : Matrix (Fin 2) (Fin 2) ℂ),
          gl2_coe_inv_mul, Matrix.one_mul,
          ← Matrix.mul_assoc (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ (P : Matrix (Fin 2) (Fin 2) ℂ),
          gl2_coe_inv_mul, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        exact hP'N.trans hP_N.symm
      calc (R : Matrix (Fin 2) (Fin 2) ℂ) * stdNilpotent
          = (R : Matrix (Fin 2) (Fin 2) ℂ) * stdNilpotent *
              ((R : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (R : Matrix (Fin 2) (Fin 2) ℂ)) := by
            rw [gl2_coe_inv_mul, Matrix.mul_one]
        _ = (R : Matrix (Fin 2) (Fin 2) ℂ) * stdNilpotent * (R : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *
              (R : Matrix (Fin 2) (Fin 2) ℂ) := by simp only [Matrix.mul_assoc]
        _ = stdNilpotent * (R : Matrix (Fin 2) (Fin 2) ℂ) := by rw [h1]
    have hR10 : (R : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hRN
      simpa [stdNilpotent, Matrix.mul_apply, Fin.sum_univ_two] using this
    have hR11_ne : (R : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := by
      have hd := gl2_det_ne_zero R
      rw [Matrix.det_fin_two, hR10, mul_zero, sub_zero] at hd
      exact (mul_ne_zero_iff.mp hd).2
    ext w
    have hRw : (R : Matrix (Fin 2) (Fin 2) ℂ) * (steinbergRep q hq deg χ w : Matrix (Fin 2) (Fin 2) ℂ) =
        (steinbergRep q hq deg χ' w : Matrix (Fin 2) (Fin 2) ℂ) * (R : Matrix (Fin 2) (Fin 2) ℂ) := by
      have h1 : (R : Matrix (Fin 2) (Fin 2) ℂ) * (steinbergRep q hq deg χ w : Matrix (Fin 2) (Fin 2) ℂ) *
          (R : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = (steinbergRep q hq deg χ' w : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [← hP_all w, hR_inv_val, hR_val]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ (P : Matrix (Fin 2) (Fin 2) ℂ),
          gl2_coe_inv_mul, Matrix.one_mul,
          ← Matrix.mul_assoc (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ (P : Matrix (Fin 2) (Fin 2) ℂ),
          gl2_coe_inv_mul, Matrix.one_mul, ← Matrix.mul_assoc]
        exact hP'ρ w
      calc (R : Matrix (Fin 2) (Fin 2) ℂ) * (steinbergRep q hq deg χ w : Matrix (Fin 2) (Fin 2) ℂ)
          = (R : Matrix (Fin 2) (Fin 2) ℂ) * (steinbergRep q hq deg χ w : Matrix (Fin 2) (Fin 2) ℂ) *
              ((R : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (R : Matrix (Fin 2) (Fin 2) ℂ)) := by
            rw [gl2_coe_inv_mul, Matrix.mul_one]
        _ = (R : Matrix (Fin 2) (Fin 2) ℂ) * (steinbergRep q hq deg χ w : Matrix (Fin 2) (Fin 2) ℂ) *
              (R : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (R : Matrix (Fin 2) (Fin 2) ℂ) := by
            simp only [Matrix.mul_assoc]
        _ = (steinbergRep q hq deg χ' w : Matrix (Fin 2) (Fin 2) ℂ) * (R : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [h1]
    have h11_eq := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hRw
    simp only [steinbergRep, diagRep_val, Matrix.mul_apply, Fin.sum_univ_two, hR10,
      Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
      mul_zero, zero_mul, zero_add, add_zero] at h11_eq
    exact mul_left_cancel₀ hR11_ne (by simpa [mul_comm] using h11_eq.symm)
  · intro c hc
    let D := diagGL2 (Units.mk0 c⁻¹ (inv_ne_zero hc)) 1
    let S := P⁻¹ * D * P
    have hD_inv : (D : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = Matrix.diagonal ![c, 1] := by
      rw [← gl2_coe_inv]; ext i j; fin_cases i <;> fin_cases j <;> simp [D, diagGL2]
    have hS_val : (S : Matrix (Fin 2) (Fin 2) ℂ) =
        (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (D : Matrix (Fin 2) (Fin 2) ℂ) *
          (P : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp only [S, gl2_coe_mul, gl2_coe_inv]
    have hS_inv_val : (S : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
        (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (D : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *
          (P : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← gl2_coe_inv]
      have : S⁻¹ = P⁻¹ * D⁻¹ * P := by simp [S, mul_assoc]
      rw [this]; simp only [gl2_coe_mul, gl2_coe_inv]
    refine ⟨S, fun w => ?_, ?_⟩
    · have hDcomm : (D : Matrix (Fin 2) (Fin 2) ℂ) *
          (steinbergRep q hq deg χ w : Matrix (Fin 2) (Fin 2) ℂ) *
          (D : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
          (steinbergRep q hq deg χ w : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [hD_inv]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [D, steinbergRep, diagRep_val, diagGL2, Matrix.mul_apply, Fin.sum_univ_two]
        rw [mul_right_comm, inv_mul_cancel₀ hc, one_mul]
      have hρw : (ρ w : Matrix (Fin 2) (Fin 2) ℂ) =
          (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (steinbergRep q hq deg χ w : Matrix (Fin 2) (Fin 2) ℂ) *
            (P : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [← hP_all w]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ (P : Matrix (Fin 2) (Fin 2) ℂ),
          gl2_coe_inv_mul, Matrix.one_mul, Matrix.mul_one]
      rw [hρw, hS_inv_val, hS_val]
      calc (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (D : Matrix (Fin 2) (Fin 2) ℂ) *
            (P : Matrix (Fin 2) (Fin 2) ℂ) *
            ((P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (steinbergRep q hq deg χ w : Matrix (Fin 2) (Fin 2) ℂ) *
              (P : Matrix (Fin 2) (Fin 2) ℂ)) *
            ((P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (D : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *
              (P : Matrix (Fin 2) (Fin 2) ℂ))
          = (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *
              ((D : Matrix (Fin 2) (Fin 2) ℂ) * (steinbergRep q hq deg χ w : Matrix (Fin 2) (Fin 2) ℂ) *
                (D : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *
              (P : Matrix (Fin 2) (Fin 2) ℂ) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (P : Matrix (Fin 2) (Fin 2) ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹,
              gl2_coe_mul_inv, Matrix.one_mul,
              ← Matrix.mul_assoc (P : Matrix (Fin 2) (Fin 2) ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹,
              gl2_coe_mul_inv, Matrix.one_mul]
        _ = (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (steinbergRep q hq deg χ w : Matrix (Fin 2) (Fin 2) ℂ) *
              (P : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hDcomm]
    · have hDN : (D : Matrix (Fin 2) (Fin 2) ℂ) * (c • stdNilpotent) *
          (D : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = stdNilpotent := by
        rw [hD_inv]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [D, diagGL2, stdNilpotent, Matrix.mul_apply, Fin.sum_univ_two, hc]
      have hN_eq : N = (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * stdNilpotent *
          (P : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [← hP_N]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ (P : Matrix (Fin 2) (Fin 2) ℂ),
          gl2_coe_inv_mul, Matrix.one_mul, Matrix.mul_one]
      rw [hN_eq, hS_inv_val, hS_val]
      calc (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (D : Matrix (Fin 2) (Fin 2) ℂ) *
            (P : Matrix (Fin 2) (Fin 2) ℂ) *
            (c • ((P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * stdNilpotent * (P : Matrix (Fin 2) (Fin 2) ℂ))) *
            ((P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (D : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *
              (P : Matrix (Fin 2) (Fin 2) ℂ))
          = (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *
              ((D : Matrix (Fin 2) (Fin 2) ℂ) * (c • stdNilpotent) *
                (D : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *
              (P : Matrix (Fin 2) (Fin 2) ℂ) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (P : Matrix (Fin 2) (Fin 2) ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹,
              gl2_coe_mul_inv, Matrix.one_mul,
              ← Matrix.mul_assoc (P : Matrix (Fin 2) (Fin 2) ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹,
              gl2_coe_mul_inv, Matrix.one_mul]
        _ = (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * stdNilpotent *
              (P : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hDN]

private lemma good_reduction_subgroup_of_comm {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) (frob : W) (hfrob : deg frob = Multiplicative.ofAdd 1)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hfin : Set.Finite (Set.range (fun i : deg.ker => ρ i.1)))
    (m : ℕ) (hm1 : 1 ≤ m)
    (hcomm_fm : ∀ i ∈ deg.ker, ρ (frob ^ m) * ρ i = ρ i * ρ (frob ^ m)) :
    ∃ H : Subgroup W,
      H.Normal ∧ H.FiniteIndex ∧
      (∀ i ∈ deg.ker, i ∈ H → ρ i = 1) ∧
      (∀ w : W, w ∈ H ↔ ∃ k : ℤ, ∃ i ∈ deg.ker, ρ i = 1 ∧ w = frob ^ ((m : ℤ) * k) * i) := by
  have hcomm_zpow : ∀ (k : ℤ) (i : W), i ∈ deg.ker →
      ρ (frob ^ ((m : ℤ) * k) * i * frob ^ (-((m : ℤ) * k))) = ρ i := by
    intro k i hi
    have hcomm_k : (ρ (frob ^ m)) ^ k * ρ i = ρ i * (ρ (frob ^ m)) ^ k :=
      Commute.zpow_left (hcomm_fm i hi) k
    rw [map_mul, map_mul, map_zpow, map_zpow, zpow_mul, zpow_neg, zpow_mul, ← map_zpow, zpow_natCast]
    calc (ρ (frob ^ m)) ^ k * ρ i * ((ρ (frob ^ m)) ^ k)⁻¹
        = ρ i * (ρ (frob ^ m)) ^ k * ((ρ (frob ^ m)) ^ k)⁻¹ := by rw [hcomm_k]
      _ = ρ i := by group
  let H : Subgroup W :=
    { carrier := {w : W | ∃ k : ℤ, ∃ i ∈ deg.ker, ρ i = 1 ∧ w = frob ^ ((m : ℤ) * k) * i}
      one_mem' := ⟨0, 1, deg.ker.one_mem, map_one ρ, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨k₁, i₁, hi₁, hρ₁, rfl⟩ ⟨k₂, i₂, hi₂, hρ₂, rfl⟩
        refine ⟨k₁ + k₂, frob ^ (-((m : ℤ) * k₂)) * i₁ * frob ^ ((m : ℤ) * k₂) * i₂, ?_, ?_, ?_⟩
        · refine deg.ker.mul_mem ?_ hi₂
          rw [MonoidHom.mem_ker, map_mul, map_mul, MonoidHom.mem_ker.mp hi₁, mul_one,
            ← map_mul, ← zpow_add, neg_add_cancel, zpow_zero, map_one]
        · simp [map_mul, hρ₁, hρ₂]
        · rw [mul_add, zpow_add]; group
      inv_mem' := by
        rintro _ ⟨k, i, hi, hρi, rfl⟩
        refine ⟨-k, frob ^ ((m : ℤ) * k) * i⁻¹ * frob ^ (-((m : ℤ) * k)), ?_, ?_, ?_⟩
        · rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hi,
            inv_one, mul_one, ← map_mul, ← zpow_add, add_neg_cancel, zpow_zero, map_one]
        · simp [map_mul, map_inv, hρi]
        · rw [mul_neg, zpow_neg]; group }
  have hconj_ker : ∀ (j : W), j ∈ deg.ker → ∀ n ∈ H, j * n * j⁻¹ ∈ H := by
    rintro j hj _ ⟨k, i, hi, hρi, rfl⟩
    refine ⟨k, (frob ^ (-((m : ℤ) * k)) * j * frob ^ ((m : ℤ) * k) * j⁻¹) * (j * i * j⁻¹), ?_, ?_, ?_⟩
    · refine deg.ker.mul_mem ?_ ?_
      · rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hj]
        simp [← map_mul, ← zpow_add]
      · rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hi,
          MonoidHom.mem_ker.mp hj]
        simp
    · have h1 : ρ (frob ^ (-((m : ℤ) * k)) * j * frob ^ ((m : ℤ) * k) * j⁻¹) = 1 := by
        have hfix := hcomm_zpow (-k) j hj
        rw [mul_neg, neg_neg] at hfix
        rw [map_mul, hfix, map_inv, mul_inv_cancel]
      rw [map_mul, h1, one_mul, map_mul, map_mul, hρi, mul_one, map_inv, mul_inv_cancel]
    · group
  have hconj_frob : ∀ (r : ℤ), ∀ n ∈ H, frob ^ r * n * (frob ^ r)⁻¹ ∈ H := by
    rintro r _ ⟨k, i, hi, hρi, rfl⟩
    refine ⟨k, frob ^ r * i * frob ^ (-r), ?_, ?_, ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, map_mul, MonoidHom.mem_ker.mp hi, mul_one,
        ← map_mul, ← zpow_add, add_neg_cancel, zpow_zero, map_one]
    · simp [map_mul, hρi]
    · rw [zpow_neg]
      have hcomm : frob ^ r * frob ^ ((m : ℤ) * k) = frob ^ ((m : ℤ) * k) * frob ^ r := by
        rw [← zpow_add, ← zpow_add, add_comm]
      calc frob ^ r * (frob ^ ((m : ℤ) * k) * i) * (frob ^ r)⁻¹
          = (frob ^ r * frob ^ ((m : ℤ) * k)) * i * (frob ^ r)⁻¹ := by group
        _ = (frob ^ ((m : ℤ) * k) * frob ^ r) * i * (frob ^ r)⁻¹ := by rw [hcomm]
        _ = frob ^ ((m : ℤ) * k) * (frob ^ r * i * (frob ^ r)⁻¹) := by group
  have hHnorm : H.Normal := by
    constructor
    intro n hn g
    obtain ⟨r, j, hj, rfl⟩ := weil_decomp deg frob hfrob g
    have h1 : j * n * j⁻¹ ∈ H := hconj_ker j hj n hn
    have h2 : frob ^ r * (j * n * j⁻¹) * (frob ^ r)⁻¹ ∈ H := hconj_frob r _ h1
    simpa [mul_assoc, mul_inv_rev] using h2
  have hHfin : H.FiniteIndex := by
    let S : Set (Matrix.GeneralLinearGroup (Fin 2) ℂ) := Set.range (fun i : deg.ker => ρ i.1)
    have : Finite S := hfin.to_subtype
    have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
    let f : W ⧸ H → Fin m × S := fun q =>
      let w := Quotient.out q
      let r : ℤ := Multiplicative.toAdd (deg w)
      let i : W := frob ^ (-r) * w
      have hi : i ∈ deg.ker := weil_rem_mem_ker deg frob hfrob w
      (⟨(r % (m : ℤ)).toNat, by
        have hlt := Int.emod_lt_of_pos r hm_pos
        have hnn := Int.emod_nonneg r (ne_of_gt hm_pos)
        omega⟩, ⟨ρ i, ⟨⟨i, hi⟩, rfl⟩⟩)
    have hfinj : Function.Injective f := by
      intro q₁ q₂ hfq
      set w₁ := Quotient.out q₁
      set w₂ := Quotient.out q₂
      set r₁ : ℤ := Multiplicative.toAdd (deg w₁)
      set r₂ : ℤ := Multiplicative.toAdd (deg w₂)
      set i₁ : W := frob ^ (-r₁) * w₁
      set i₂ : W := frob ^ (-r₂) * w₂
      have hi₁ : i₁ ∈ deg.ker := weil_rem_mem_ker deg frob hfrob w₁
      have hi₂ : i₂ ∈ deg.ker := weil_rem_mem_ker deg frob hfrob w₂
      have hmod : r₁ % (m : ℤ) = r₂ % (m : ℤ) := by
        have h1 : ((r₁ % (m : ℤ)).toNat : ℤ) = ((r₂ % (m : ℤ)).toNat : ℤ) :=
          congrArg (fun p : Fin m × S => (p.1.1 : ℤ)) hfq
        have hnn₁ := Int.emod_nonneg r₁ (ne_of_gt hm_pos)
        have hnn₂ := Int.emod_nonneg r₂ (ne_of_gt hm_pos)
        omega
      have hρeq : ρ i₁ = ρ i₂ := congrArg (fun p : Fin m × S => p.2.1) hfq
      have hdiv : (m : ℤ) ∣ (r₂ - r₁) := by
        rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
      obtain ⟨k, hk⟩ := hdiv
      have hw₁ : w₁ = frob ^ r₁ * i₁ := by simp [i₁]
      have hw₂ : w₂ = frob ^ r₂ * i₂ := by simp [i₂]
      have hmem : w₁⁻¹ * w₂ ∈ H := by
        refine ⟨k, (frob ^ (-((m : ℤ) * k)) * i₁⁻¹ * frob ^ ((m : ℤ) * k)) * i₂, ?_, ?_, ?_⟩
        · refine deg.ker.mul_mem ?_ hi₂
          rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hi₁,
            inv_one, mul_one, ← map_mul, ← zpow_add, neg_add_cancel, zpow_zero, map_one]
        · have hfix := hcomm_zpow (-k) i₁⁻¹ (deg.ker.inv_mem hi₁)
          rw [mul_neg, neg_neg] at hfix
          rw [map_mul, hfix, map_inv, hρeq, inv_mul_cancel]
        · rw [hw₁, hw₂, mul_inv_rev, ← hk]
          have hr : -r₁ + r₂ = r₂ - r₁ := by ring
          calc i₁⁻¹ * (frob ^ r₁)⁻¹ * (frob ^ r₂ * i₂)
              = i₁⁻¹ * (frob ^ (-r₁) * frob ^ r₂) * i₂ := by rw [zpow_neg]; group
            _ = i₁⁻¹ * frob ^ (r₂ - r₁) * i₂ := by rw [← zpow_add, hr]
            _ = frob ^ (r₂ - r₁) * (frob ^ (-(r₂ - r₁)) * i₁⁻¹ * frob ^ (r₂ - r₁) * i₂) := by
                rw [zpow_neg]; group
            _ = frob ^ (r₂ - r₁) * (frob ^ (-(r₂ - r₁)) * i₁⁻¹ * frob ^ (r₂ - r₁) * i₂) := rfl
      have hqeq : (QuotientGroup.mk w₁ : W ⧸ H) = QuotientGroup.mk w₂ :=
        QuotientGroup.eq.mpr hmem
      have hq1 : (QuotientGroup.mk w₁ : W ⧸ H) = q₁ := Quotient.out_eq q₁
      have hq2 : (QuotientGroup.mk w₂ : W ⧸ H) = q₂ := Quotient.out_eq q₂
      rw [hq1, hq2] at hqeq
      exact hqeq
    have : Finite (W ⧸ H) := Finite.of_injective f hfinj
    exact Subgroup.finiteIndex_of_finite_quotient
  have htriv : ∀ i ∈ deg.ker, i ∈ H → ρ i = 1 := by
    rintro i hi ⟨k, i', hi', hρi', heq⟩
    have hdeg := congrArg deg heq
    rw [MonoidHom.mem_ker.mp hi, map_mul, map_zpow, hfrob, MonoidHom.mem_ker.mp hi', mul_one] at hdeg
    have hmk : (m : ℤ) * k = 0 := by
      have h1 := congrArg Multiplicative.toAdd hdeg
      simpa using h1.symm
    have hk0 : k = 0 := (mul_eq_zero.mp hmk).resolve_left (by omega)
    rw [heq, hk0, mul_zero, zpow_zero, one_mul, hρi']
  exact ⟨H, hHnorm, hHfin, htriv, fun _ => Iff.rfl⟩

private lemma exists_good_reduction_subgroup {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) (frob : W) (hfrob : deg frob = Multiplicative.ofAdd 1)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hfin : Set.Finite (Set.range (fun i : deg.ker => ρ i.1))) :
    ∃ H : Subgroup W, H.Normal ∧ H.FiniteIndex ∧ ∀ i ∈ deg.ker, i ∈ H → ρ i = 1 := by
  let S : Set (Matrix.GeneralLinearGroup (Fin 2) ℂ) := Set.range (fun i : deg.ker => ρ i.1)
  have : Finite S := hfin.to_subtype
  have hconj_mem : ∀ (n : ℕ) (x : S),
      ρ (frob ^ n) * x.1 * (ρ (frob ^ n))⁻¹ ∈ S := by
    rintro n ⟨_, ⟨i, hi⟩, rfl⟩
    refine ⟨⟨frob ^ n * i * (frob ^ n)⁻¹, ?_⟩, by simp⟩
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hi, mul_one, mul_inv_cancel]
  let φ : ℕ → (S → S) := fun n x => ⟨ρ (frob ^ n) * x.1 * (ρ (frob ^ n))⁻¹, hconj_mem n x⟩
  have hfin_fun : Set.Finite (Set.univ : Set (S → S)) := Set.finite_univ
  obtain ⟨a, -, b, -, hab, heq⟩ :=
    Set.Infinite.exists_ne_map_eq_of_mapsTo (f := φ) (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)
      (fun _ _ => Set.mem_univ _) hfin_fun
  have hm_exists : ∃ m : ℕ, 1 ≤ m ∧ ∀ x : S, ρ (frob ^ m) * x.1 * (ρ (frob ^ m))⁻¹ = x.1 := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨b - a, by omega, fun x => ?_⟩
      have hba : a + (b - a) = b := Nat.add_sub_cancel' hlt.le
      have hx := congrArg Subtype.val (congrFun heq x)
      dsimp only [φ] at hx
      rw [← hba, pow_add, map_mul, mul_inv_rev] at hx
      have h2 : ρ (frob ^ (b - a)) * x.1 * (ρ (frob ^ (b - a)))⁻¹ =
          (ρ (frob ^ a))⁻¹ * (ρ (frob ^ a) * (ρ (frob ^ (b - a)) * x.1 * (ρ (frob ^ (b - a)))⁻¹) *
            (ρ (frob ^ a))⁻¹) * ρ (frob ^ a) := by group
      rw [h2]
      have hx' : ρ (frob ^ a) * (ρ (frob ^ (b - a)) * x.1 * (ρ (frob ^ (b - a)))⁻¹) *
          (ρ (frob ^ a))⁻¹ = ρ (frob ^ a) * x.1 * (ρ (frob ^ a))⁻¹ := by
        simpa [mul_assoc] using hx.symm
      rw [hx']; group
    · refine ⟨a - b, by omega, fun x => ?_⟩
      have hab' : b + (a - b) = a := Nat.add_sub_cancel' hgt.le
      have hx := congrArg Subtype.val (congrFun heq x)
      dsimp only [φ] at hx
      rw [← hab', pow_add, map_mul, mul_inv_rev] at hx
      have h2 : ρ (frob ^ (a - b)) * x.1 * (ρ (frob ^ (a - b)))⁻¹ =
          (ρ (frob ^ b))⁻¹ * (ρ (frob ^ b) * (ρ (frob ^ (a - b)) * x.1 * (ρ (frob ^ (a - b)))⁻¹) *
            (ρ (frob ^ b))⁻¹) * ρ (frob ^ b) := by group
      rw [h2]
      have hx' : ρ (frob ^ b) * (ρ (frob ^ (a - b)) * x.1 * (ρ (frob ^ (a - b)))⁻¹) *
          (ρ (frob ^ b))⁻¹ = ρ (frob ^ b) * x.1 * (ρ (frob ^ b))⁻¹ := by
        simpa [mul_assoc] using hx
      rw [hx']; group
  obtain ⟨m, hm1, hm_fix⟩ := hm_exists
  have hcomm_fm : ∀ i ∈ deg.ker, ρ (frob ^ m) * ρ i = ρ i * ρ (frob ^ m) := by
    intro i hi
    have h1 := hm_fix ⟨ρ i, ⟨⟨i, hi⟩, rfl⟩⟩
    calc ρ (frob ^ m) * ρ i = (ρ (frob ^ m) * ρ i * (ρ (frob ^ m))⁻¹) * ρ (frob ^ m) := by group
      _ = ρ i * ρ (frob ^ m) := by rw [h1]
  obtain ⟨H, hHnorm, hHfin, htriv, -⟩ :=
    good_reduction_subgroup_of_comm deg frob hfrob ρ hfin m hm1 hcomm_fm
  exact ⟨H, hHnorm, hHfin, htriv⟩

private lemma abelian_good_reduction_iff (q : ℕ) (hq : 2 ≤ q) {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) (frob : W) (hfrob : deg frob = Multiplicative.ofAdd 1)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ)
    (hWD : IsWeilDeligneRep q hq deg frob ρ N) :
    AcquiresAbelianGoodReduction deg ρ N ↔ N = 0 ∧ IsReducibleRep ρ := by
  constructor
  · rintro ⟨H, ⟨_, _, hN0, htriv⟩, hab⟩
    refine ⟨hN0, reducible_of_comm ρ fun w₁ w₂ => ?_⟩
    have hcomm_ker : ∀ (w : W) (i : W), i ∈ deg.ker → ρ w * ρ i = ρ i * ρ w := by
      intro w i hi
      have hcm_ker : w * i * w⁻¹ * i⁻¹ ∈ deg.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, MonoidHom.mem_ker.mp hi]
        simp
      have hcm_H : w * i * w⁻¹ * i⁻¹ ∈ H := hab w i
      have h1 : ρ (w * i * w⁻¹ * i⁻¹) = 1 := htriv _ hcm_ker hcm_H
      rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
      calc ρ w * ρ i = (ρ w * ρ i * (ρ w)⁻¹ * (ρ i)⁻¹) * (ρ i * ρ w) := by group
        _ = ρ i * ρ w := by rw [h1, one_mul]
    obtain ⟨k₁, i₁, hi₁, rfl⟩ := weil_decomp deg frob hfrob w₁
    obtain ⟨k₂, i₂, hi₂, rfl⟩ := weil_decomp deg frob hfrob w₂
    simp only [map_mul, map_zpow]
    have h1 : ρ frob ^ k₂ * ρ i₁ = ρ i₁ * ρ frob ^ k₂ := by
      have := hcomm_ker (frob ^ k₂) i₁ hi₁; simpa [map_zpow] using this
    have h2 : ρ i₁ * ρ i₂ = ρ i₂ * ρ i₁ := hcomm_ker i₁ i₂ hi₂
    have h3 : ρ frob ^ k₁ * ρ i₂ = ρ i₂ * ρ frob ^ k₁ := by
      have := hcomm_ker (frob ^ k₁) i₂ hi₂; simpa [map_zpow] using this
    have h4 : ρ frob ^ k₁ * ρ frob ^ k₂ = ρ frob ^ k₂ * ρ frob ^ k₁ := by
      rw [← zpow_add, ← zpow_add, add_comm]
    calc ρ frob ^ k₁ * ρ i₁ * (ρ frob ^ k₂ * ρ i₂)
        = ρ frob ^ k₁ * (ρ i₁ * ρ frob ^ k₂) * ρ i₂ := by group
      _ = ρ frob ^ k₁ * (ρ frob ^ k₂ * ρ i₁) * ρ i₂ := by rw [h1]
      _ = (ρ frob ^ k₁ * ρ frob ^ k₂) * (ρ i₁ * ρ i₂) := by group
      _ = (ρ frob ^ k₂ * ρ frob ^ k₁) * (ρ i₂ * ρ i₁) := by rw [h4, h2]
      _ = ρ frob ^ k₂ * (ρ frob ^ k₁ * ρ i₂) * ρ i₁ := by group
      _ = ρ frob ^ k₂ * (ρ i₂ * ρ frob ^ k₁) * ρ i₁ := by rw [h3]
      _ = ρ frob ^ k₂ * ρ i₂ * (ρ frob ^ k₁ * ρ i₁) := by group
  · rintro ⟨hN0, hred⟩
    obtain ⟨P, χ₁, χ₂, hdiag⟩ := complete_reducibility q hq deg frob hfrob ρ N hWD hred
    have hcomm_all : ∀ w₁ w₂ : W, ρ w₁ * ρ w₂ = ρ w₂ * ρ w₁ := by
      intro w₁ w₂
      have hconj : ∀ w : W, conjRep P ρ w = diagRep χ₁ χ₂ w := fun w =>
        Units.ext (by simpa [conjRep, gl2_conj_val] using hdiag w)
      have hcomm_diag : diagRep χ₁ χ₂ w₁ * diagRep χ₁ χ₂ w₂ = diagRep χ₁ χ₂ w₂ * diagRep χ₁ χ₂ w₁ := by
        apply Units.ext; ext i j
        fin_cases i <;> fin_cases j <;>
          simp [diagRep, diagGL2, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      have h1 : conjRep P ρ (w₁ * w₂) = conjRep P ρ (w₂ * w₁) := by
        rw [map_mul, map_mul, hconj, hconj, hcomm_diag]
      have h2 : P * (ρ w₁ * ρ w₂) * P⁻¹ = P * (ρ w₂ * ρ w₁) * P⁻¹ := by
        simpa [conjRep, map_mul] using h1
      exact mul_left_cancel (mul_right_cancel h2)
    have hcomm_f : ∀ i ∈ deg.ker, ρ (frob ^ 1) * ρ i = ρ i * ρ (frob ^ 1) := fun i _ =>
      hcomm_all (frob ^ 1) i
    obtain ⟨H, hHnorm, hHfin, htriv, hHmem⟩ :=
      good_reduction_subgroup_of_comm deg frob hfrob ρ hWD.2.1 1 le_rfl hcomm_f
    refine ⟨H, ⟨hHnorm, hHfin, hN0, htriv⟩, fun a b => ?_⟩
    rw [hHmem]
    refine ⟨0, a * b * a⁻¹ * b⁻¹, ?_, ?_, by simp⟩
    · rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
      simp [mul_comm, mul_left_comm]
    · rw [map_mul, map_mul, map_mul, map_inv, map_inv, hcomm_all a b]
      group

private lemma part1 :
    ∀ (q : ℕ) (hq : 2 ≤ q) (W : Type) [Group W]
      (deg : W →* Multiplicative ℤ) (frob : W) (_ : deg frob = Multiplicative.ofAdd 1)
      (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ),
      IsWeilDeligneRep q hq deg frob ρ N →
        N * N = 0 ∧
        (IsReducibleRep ρ →
          ∃ (P : Matrix.GeneralLinearGroup (Fin 2) ℂ) (χ₁ χ₂ : W →* ℂˣ),
            ∀ w : W,
              (P : Matrix (Fin 2) (Fin 2) ℂ) * (ρ w : Matrix (Fin 2) (Fin 2) ℂ) *
                (P⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = (diagRep χ₁ χ₂ w : Matrix (Fin 2) (Fin 2) ℂ)) ∧
        (IsUnramifiedPrincipalSeries deg ρ N ∨
          IsSpecialWD N ∨
          IsRamifiedPrincipalSeries deg ρ N ∨
          IsSupercuspidalWD ρ N) ∧
        (IsUnramifiedPrincipalSeries deg ρ N →
          ¬ IsSpecialWD N ∧ ¬ IsRamifiedPrincipalSeries deg ρ N ∧ ¬ IsSupercuspidalWD ρ N) ∧
        (IsSpecialWD N →
          ¬ IsRamifiedPrincipalSeries deg ρ N ∧ ¬ IsSupercuspidalWD ρ N) ∧
        (IsRamifiedPrincipalSeries deg ρ N → ¬ IsSupercuspidalWD ρ N) ∧
        (IsSupercuspidalWD ρ N → ∃ i ∈ deg.ker, ρ i ≠ 1) ∧
        (IsSpecialWD N →
          (∃! χ : W →* ℂˣ, WDEquiv ρ N (steinbergRep q hq deg χ) stdNilpotent) ∧
          (∀ c : ℂ, c ≠ 0 → WDEquiv ρ (c • N) ρ N)) ∧
        (N = 0 ↔ ∃ H : Subgroup W, AcquiresGoodReductionOn deg ρ N H) ∧
        (IsRamifiedPrincipalSeries deg ρ N ↔
          (∃ i ∈ deg.ker, ρ i ≠ 1) ∧ AcquiresAbelianGoodReduction deg ρ N) ∧
        (IsSupercuspidalWD ρ N ↔ N = 0 ∧ ¬ AcquiresAbelianGoodReduction deg ρ N) ∧
        (IsSupercuspidalWD ρ N →
          AcquiresNonabelianGoodReduction deg ρ N ∧
          ∀ H : Subgroup W, AcquiresGoodReductionOn deg ρ N H → ¬ HasAbelianQuotient H) ∧
        ((∃ K : Subgroup W, K.Normal ∧ K.FiniteIndex ∧ ¬ HasAbelianQuotient K) →
          IsRamifiedPrincipalSeries deg ρ N →
          AcquiresNonabelianGoodReduction deg ρ N) := by
  intro q hq W _ deg frob hfrob ρ N hWD
  have hab_iff := abelian_good_reduction_iff q hq deg frob hfrob ρ N hWD
  refine ⟨wd_nilpotent q hq deg frob hfrob ρ N hWD,
    complete_reducibility q hq deg frob hfrob ρ N hWD,
    ?_, ?_, ?_, ?_, ?_,
    steinberg_normal_form q hq deg frob hfrob ρ N hWD,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- Exhaustive 4-way partition
    by_cases hN : N = 0
    · by_cases hunram : ∀ i ∈ deg.ker, ρ i = 1
      · exact Or.inl ⟨hN, hunram⟩
      · push_neg at hunram
        by_cases hred : IsReducibleRep ρ
        · exact Or.inr (Or.inr (Or.inl ⟨hN, hunram, hred⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hN, hred⟩))
    · exact Or.inr (Or.inl hN)
  · -- Unramified PS excludes the other three
    rintro ⟨hN, hunram⟩
    refine ⟨fun h => h hN, fun ⟨_, ⟨i, hi, hne⟩, _⟩ => hne (hunram i hi),
      fun ⟨_, hirr⟩ => hirr (reducible_of_unramified deg frob hfrob ρ hunram)⟩
  · -- Special excludes ramified PS and supercuspidal
    intro hN
    exact ⟨fun ⟨h0, _⟩ => hN h0, fun ⟨h0, _⟩ => hN h0⟩
  · -- Ramified PS excludes supercuspidal
    rintro ⟨_, _, hred⟩ ⟨_, hirr⟩
    exact hirr hred
  · -- Supercuspidal has nontrivial inertia
    rintro ⟨_, hirr⟩
    by_contra h; push_neg at h
    exact hirr (reducible_of_unramified deg frob hfrob ρ h)
  · -- Potential good reduction iff N = 0
    constructor
    · intro hN0
      obtain ⟨H, hHn, hHf, htriv⟩ := exists_good_reduction_subgroup deg frob hfrob ρ hWD.2.1
      exact ⟨H, hHn, hHf, hN0, htriv⟩
    · rintro ⟨_, _, _, hN0, _⟩; exact hN0
  · -- Ramified PS iff ramified + abelian good reduction
    rw [IsRamifiedPrincipalSeries, hab_iff]; tauto
  · -- Supercuspidal iff N = 0 and no abelian good reduction
    rw [IsSupercuspidalWD, IsIrreducibleRep, hab_iff]; tauto
  · -- Supercuspidal implies nonabelian good reduction + every good reduction is nonabelian
    intro hsc
    have hN0 : N = 0 := hsc.1
    have hnoab : ¬ AcquiresAbelianGoodReduction deg ρ N := by
      rw [hab_iff]; intro ⟨_, hred⟩; exact hsc.2 hred
    obtain ⟨H, hHn, hHf, htriv⟩ := exists_good_reduction_subgroup deg frob hfrob ρ hWD.2.1
    have hHgood : AcquiresGoodReductionOn deg ρ N H := ⟨hHn, hHf, hN0, htriv⟩
    refine ⟨⟨H, hHgood, fun hab => hnoab ⟨H, hHgood, hab⟩⟩,
      fun H' hH' hab => hnoab ⟨H', hH', hab⟩⟩
  · -- Any finite nonabelian quotient forces ramified PS to also acquire nonabelian good reduction
    rintro ⟨K, hKn, hKf, hKna⟩ hrps
    have hab : AcquiresAbelianGoodReduction deg ρ N := hab_iff.mpr ⟨hrps.1, hrps.2.2⟩
    obtain ⟨H, ⟨hHn, hHf, hN0, htriv⟩, _⟩ := hab
    haveI : H.Normal := hHn
    haveI : K.Normal := hKn
    haveI : H.FiniteIndex := hHf
    haveI : K.FiniteIndex := hKf
    refine ⟨H ⊓ K, ⟨inferInstance, inferInstance, hN0, fun i hi hmem => htriv i hi hmem.1⟩, ?_⟩
    intro hab'
    apply hKna
    intro a b
    exact (hab' a b).2

/-! ## Section 2: Elliptic-Determinant Conductor, Local Euler Polynomial, and Part 2 -/

private lemma wdFixed_frob_invariant (q : ℕ) (hq : 2 ≤ q) {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) (frob : W)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ)
    (hWD : IsWeilDeligneRep q hq deg frob ρ N) :
    ∀ v ∈ wdFixedSubspace deg ρ N,
      Matrix.toLin' (ρ frob : Matrix (Fin 2) (Fin 2) ℂ) v ∈ wdFixedSubspace deg ρ N := by
  intro v ⟨hI, hN⟩
  refine ⟨fun i hi => ?_, ?_⟩
  · let j : W := frob⁻¹ * i * frob
    have hj : j ∈ deg.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hi]
      simp
    have hcomm : (ρ i : Matrix (Fin 2) (Fin 2) ℂ) * (ρ frob : Matrix (Fin 2) (Fin 2) ℂ) =
        (ρ frob : Matrix (Fin 2) (Fin 2) ℂ) * (ρ j : Matrix (Fin 2) (Fin 2) ℂ) := by
      have : ρ i * ρ frob = ρ frob * ρ j := by rw [← map_mul, ← map_mul]; congr 1; dsimp [j]; group
      exact congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ =>
        (g : Matrix (Fin 2) (Fin 2) ℂ)) this
    change (ρ i : Matrix (Fin 2) (Fin 2) ℂ).mulVec
      ((ρ frob : Matrix (Fin 2) (Fin 2) ℂ).mulVec v) =
      (ρ frob : Matrix (Fin 2) (Fin 2) ℂ).mulVec v
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hI j hj]
  · change N.mulVec ((ρ frob : Matrix (Fin 2) (Fin 2) ℂ).mulVec v) = 0
    have h1 := hWD.1 frob
    have h2 : (ρ frob : Matrix (Fin 2) (Fin 2) ℂ) * N =
        (normChar q hq deg frob : ℂ) • (N * (ρ frob : Matrix (Fin 2) (Fin 2) ℂ)) := by
      calc (ρ frob : Matrix (Fin 2) (Fin 2) ℂ) * N
          = (ρ frob : Matrix (Fin 2) (Fin 2) ℂ) * N *
              ((ρ frob : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (ρ frob : Matrix (Fin 2) (Fin 2) ℂ)) := by
            rw [gl2_coe_inv_mul, Matrix.mul_one]
        _ = ((ρ frob : Matrix (Fin 2) (Fin 2) ℂ) * N * (ρ frob : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *
              (ρ frob : Matrix (Fin 2) (Fin 2) ℂ) := by
            simp only [Matrix.mul_assoc]
        _ = (normChar q hq deg frob : ℂ) • (N * (ρ frob : Matrix (Fin 2) (Fin 2) ℂ)) := by
            rw [h1, Matrix.smul_mul]
    have h3 : (normChar q hq deg frob : ℂ) •
        (N * (ρ frob : Matrix (Fin 2) (Fin 2) ℂ)).mulVec v = 0 := by
      rw [← Matrix.smul_mulVec, ← h2, ← Matrix.mulVec_mulVec, hN, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec]
    exact (smul_eq_zero.mp h3).resolve_left (normChar q hq deg frob).ne_zero

private lemma wdEquiv_invariants {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) (frob : W)
    {ρ₁ ρ₂ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ}
    {N₁ N₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (heq : WDEquiv ρ₁ N₁ ρ₂ N₂)
    (hinv₁ : ∀ v ∈ wdFixedSubspace deg ρ₁ N₁,
      Matrix.toLin' (ρ₁ frob : Matrix (Fin 2) (Fin 2) ℂ) v ∈ wdFixedSubspace deg ρ₁ N₁)
    (hinv₂ : ∀ v ∈ wdFixedSubspace deg ρ₂ N₂,
      Matrix.toLin' (ρ₂ frob : Matrix (Fin 2) (Fin 2) ℂ) v ∈ wdFixedSubspace deg ρ₂ N₂) :
    tameConductor deg ρ₁ N₁ = tameConductor deg ρ₂ N₂ ∧
    wdEulerPoly deg frob ρ₁ N₁ = wdEulerPoly deg frob ρ₂ N₂ := by
  obtain ⟨P, hPρ, hPN⟩ := heq
  have hPinv_mul : (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (P : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    gl2_coe_inv_mul P
  have hPmul_inv : (P : Matrix (Fin 2) (Fin 2) ℂ) * (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 :=
    gl2_coe_mul_inv P
  have hPρ_mul : ∀ w : W, (ρ₂ w : Matrix (Fin 2) (Fin 2) ℂ) * (P : Matrix (Fin 2) (Fin 2) ℂ) =
      (P : Matrix (Fin 2) (Fin 2) ℂ) * (ρ₁ w : Matrix (Fin 2) (Fin 2) ℂ) := fun w => by
    rw [← hPρ w, Matrix.mul_assoc, hPinv_mul, Matrix.mul_one]
  have hPN_mul : N₂ * (P : Matrix (Fin 2) (Fin 2) ℂ) = (P : Matrix (Fin 2) (Fin 2) ℂ) * N₁ := by
    rw [← hPN, Matrix.mul_assoc, hPinv_mul, Matrix.mul_one]
  have hPinv_ρ : ∀ w : W, (ρ₁ w : Matrix (Fin 2) (Fin 2) ℂ) * (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (ρ₂ w : Matrix (Fin 2) (Fin 2) ℂ) := fun w => by
    rw [← hPρ w, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPinv_mul, Matrix.one_mul]
  have hPinv_N : N₁ * (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * N₂ := by
    rw [← hPN, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPinv_mul, Matrix.one_mul]
  let e : wdFixedSubspace deg ρ₁ N₁ ≃ₗ[ℂ] wdFixedSubspace deg ρ₂ N₂ :=
    { toFun := fun v => ⟨(P : Matrix (Fin 2) (Fin 2) ℂ).mulVec v.1, by
        refine ⟨fun i hi => ?_, ?_⟩
        · rw [Matrix.mulVec_mulVec, hPρ_mul i, ← Matrix.mulVec_mulVec, v.2.1 i hi]
        · rw [Matrix.mulVec_mulVec, hPN_mul, ← Matrix.mulVec_mulVec, v.2.2, Matrix.mulVec_zero]⟩
      invFun := fun v => ⟨(P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹.mulVec v.1, by
        refine ⟨fun i hi => ?_, ?_⟩
        · rw [Matrix.mulVec_mulVec, hPinv_ρ i, ← Matrix.mulVec_mulVec, v.2.1 i hi]
        · rw [Matrix.mulVec_mulVec, hPinv_N, ← Matrix.mulVec_mulVec, v.2.2, Matrix.mulVec_zero]⟩
      map_add' := fun u v => Subtype.ext (Matrix.mulVec_add _ u.1 v.1)
      map_smul' := fun c v => Subtype.ext (Matrix.mulVec_smul _ c v.1)
      left_inv := fun v => Subtype.ext (by
        change (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹.mulVec ((P : Matrix (Fin 2) (Fin 2) ℂ).mulVec v.1) = v.1
        rw [Matrix.mulVec_mulVec, hPinv_mul, Matrix.one_mulVec])
      right_inv := fun v => Subtype.ext (by
        change (P : Matrix (Fin 2) (Fin 2) ℂ).mulVec ((P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹.mulVec v.1) = v.1
        rw [Matrix.mulVec_mulVec, hPmul_inv, Matrix.one_mulVec]) }
  refine ⟨by simp [tameConductor, e.finrank_eq], ?_⟩
  simp only [wdEulerPoly, dif_pos hinv₁, dif_pos hinv₂]
  congr 1
  have hconj : e.conj ((Matrix.toLin' (ρ₁ frob : Matrix (Fin 2) (Fin 2) ℂ)).restrict hinv₁) =
      (Matrix.toLin' (ρ₂ frob : Matrix (Fin 2) (Fin 2) ℂ)).restrict hinv₂ := by
    ext v i
    change ((P : Matrix (Fin 2) (Fin 2) ℂ).mulVec
      ((ρ₁ frob : Matrix (Fin 2) (Fin 2) ℂ).mulVec
        ((P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹.mulVec v.1))) i =
      ((ρ₂ frob : Matrix (Fin 2) (Fin 2) ℂ).mulVec v.1) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPρ frob]
  rw [← hconj, LinearEquiv.charpoly_conj]

private lemma wdEquiv_isWeilDeligneRep (q : ℕ) (hq : 2 ≤ q) {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) (frob : W)
    {ρ₁ ρ₂ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ}
    {N₁ N₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hWD₁ : IsWeilDeligneRep q hq deg frob ρ₁ N₁)
    (heq : WDEquiv ρ₁ N₁ ρ₂ N₂) :
    IsWeilDeligneRep q hq deg frob ρ₂ N₂ := by
  obtain ⟨P, hPρ, hPN⟩ := heq
  have hPinv_mul : (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (P : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    gl2_coe_inv_mul P
  have hPρ' : ∀ w : W, ρ₂ w = P * ρ₁ w * P⁻¹ := fun w =>
    Units.ext (by rw [gl2_conj_val]; exact (hPρ w).symm)
  refine ⟨fun w => ?_, ?_, ?_⟩
  · have hinv : (ρ₂ w : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
        (P : Matrix (Fin 2) (Fin 2) ℂ) * (ρ₁ w : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *
          (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := by
      have : (ρ₂ w)⁻¹ = P * (ρ₁ w)⁻¹ * P⁻¹ := by rw [hPρ' w]; group
      have hval := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ =>
        (g : Matrix (Fin 2) (Fin 2) ℂ)) this
      simpa only [gl2_coe_inv, gl2_conj_val] using hval
    rw [hinv, ← hPρ w, ← hPN]
    calc (P : Matrix (Fin 2) (Fin 2) ℂ) * (ρ₁ w : Matrix (Fin 2) (Fin 2) ℂ) *
          (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *
          ((P : Matrix (Fin 2) (Fin 2) ℂ) * N₁ * (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *
          ((P : Matrix (Fin 2) (Fin 2) ℂ) * (ρ₁ w : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *
            (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹)
        = (P : Matrix (Fin 2) (Fin 2) ℂ) *
            ((ρ₁ w : Matrix (Fin 2) (Fin 2) ℂ) * N₁ * (ρ₁ w : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *
            (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ (P : Matrix (Fin 2) (Fin 2) ℂ),
            hPinv_mul, Matrix.one_mul,
            ← Matrix.mul_assoc (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ (P : Matrix (Fin 2) (Fin 2) ℂ),
            hPinv_mul, Matrix.one_mul]
      _ = (normChar q hq deg w : ℂ) •
            ((P : Matrix (Fin 2) (Fin 2) ℂ) * N₁ * (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) := by
          rw [hWD₁.1 w, Matrix.mul_smul, Matrix.smul_mul]
  · have hsub : Set.range (fun i : deg.ker => ρ₂ i.1) =
        (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ => P * g * P⁻¹) ''
          Set.range (fun i : deg.ker => ρ₁ i.1) := by
      ext x; simp [hPρ']
    rw [hsub]; exact hWD₁.2.1.image _
  · obtain ⟨Q, d₁, d₂, hQ⟩ := hWD₁.2.2
    refine ⟨Q * P⁻¹, d₁, d₂, ?_⟩
    have hQP_eq : (Q * P⁻¹) * ρ₂ frob * (Q * P⁻¹)⁻¹ = Q * ρ₁ frob * Q⁻¹ := by
      rw [hPρ' frob]; group
    rw [← gl2_conj_val, hQP_eq, gl2_conj_val]
    exact hQ

private lemma reverse_X_sub_C (α : ℂ) :
    (Polynomial.X - Polynomial.C α).reverse = 1 - Polynomial.C α * Polynomial.X := by
  have hdeg : (Polynomial.X - Polynomial.C α).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C α
  ext n
  rw [Polynomial.coeff_reverse, hdeg]
  rcases n with _ | _ | k
  · rw [Polynomial.revAt_le (by omega)]; simp
  · rw [Polynomial.revAt_le (by omega)]; simp [Polynomial.coeff_one]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_C]

private lemma reverse_quad (a b : ℂ) :
    (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b).reverse =
      1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 2 := by
    have hlt : (-Polynomial.C a * Polynomial.X + Polynomial.C b).degree < (Polynomial.X ^ 2 : Polynomial ℂ).degree := by
      calc (-Polynomial.C a * Polynomial.X + Polynomial.C b).degree
          ≤ max ((-Polynomial.C a * Polynomial.X).degree) ((Polynomial.C b).degree) :=
            Polynomial.degree_add_le _ _
        _ ≤ 1 := by
            refine max_le ?_ (Polynomial.degree_C_le.trans (by norm_num))
            calc (-Polynomial.C a * Polynomial.X).degree
                ≤ (-Polynomial.C a).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
              _ ≤ 0 + 1 := add_le_add (by simpa [Polynomial.C_neg] using Polynomial.degree_C_le)
                  (by rw [Polynomial.degree_X])
              _ = 1 := by norm_num
        _ < 2 := by norm_num
        _ = (Polynomial.X ^ 2 : Polynomial ℂ).degree := by rw [Polynomial.degree_X_pow]; norm_num
    have h2 : (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b).degree = 2 := by
      have heq : Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b =
          Polynomial.X ^ 2 + (-Polynomial.C a * Polynomial.X + Polynomial.C b) := by ring
      rw [heq, Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
      norm_num
    exact Polynomial.natDegree_eq_of_degree_eq_some h2
  ext n
  rw [Polynomial.coeff_reverse, hdeg]
  rcases n with _ | _ | _ | k
  · rw [Polynomial.revAt_le (by omega)]; simp [Polynomial.coeff_X_pow]
  · rw [Polynomial.revAt_le (by omega)]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · rw [Polynomial.revAt_le (by omega)]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_C]

private lemma wdEulerPoly_of_bot {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) (frob : W)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ)
    (hbot : wdFixedSubspace deg ρ N = ⊥) :
    tameConductor deg ρ N = 2 ∧ wdEulerPoly deg frob ρ N = 1 := by
  have hinv : ∀ v ∈ wdFixedSubspace deg ρ N,
      Matrix.toLin' (ρ frob : Matrix (Fin 2) (Fin 2) ℂ) v ∈ wdFixedSubspace deg ρ N := by
    intro v hv; rw [hbot] at hv ⊢
    rw [(Submodule.mem_bot ℂ).mp hv, map_zero]; exact Submodule.zero_mem _
  refine ⟨by unfold tameConductor; rw [hbot, finrank_bot], ?_⟩
  simp only [wdEulerPoly, dif_pos hinv]
  have hfd : Module.finrank ℂ (wdFixedSubspace deg ρ N) = 0 := by rw [hbot]; exact finrank_bot _ _
  have hdeg : (LinearMap.charpoly ((Matrix.toLin' (ρ frob : Matrix (Fin 2) (Fin 2) ℂ)).restrict hinv)).natDegree = 0 := by
    rw [LinearMap.charpoly_natDegree, hfd]
  have hmon := LinearMap.charpoly_monic ((Matrix.toLin' (ρ frob : Matrix (Fin 2) (Fin 2) ℂ)).restrict hinv)
  have hcp1 : LinearMap.charpoly ((Matrix.toLin' (ρ frob : Matrix (Fin 2) (Fin 2) ℂ)).restrict hinv) = 1 :=
    Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg
  rw [hcp1]
  ext n
  rw [Polynomial.coeff_reverse, Polynomial.natDegree_one]
  rcases n with _ | k <;> simp [Polynomial.revAt, Equiv.coe_fn_mk, Polynomial.coeff_one]

private lemma wdEulerPoly_of_unramified (q : ℕ) (hq : 2 ≤ q) {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) (frob : W) (hfrob : deg frob = Multiplicative.ofAdd 1)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hDet : HasEllipticDet q hq deg ρ)
    (hunram : ∀ i ∈ deg.ker, ρ i = 1) :
    tameConductor deg ρ 0 = 0 ∧
    wdEulerPoly deg frob ρ 0 =
      1 - Polynomial.C (Matrix.trace (ρ frob : Matrix (Fin 2) (Fin 2) ℂ)) * Polynomial.X +
        Polynomial.C (q : ℂ) * Polynomial.X ^ 2 := by
  have htop : wdFixedSubspace deg ρ 0 = ⊤ := by
    ext v
    simp only [wdFixedSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, Submodule.mem_top, iff_true]
    refine ⟨fun i hi => ?_, Matrix.zero_mulVec v⟩
    rw [hunram i hi]
    exact Matrix.one_mulVec v
  have hinv : ∀ v ∈ wdFixedSubspace deg ρ 0,
      Matrix.toLin' (ρ frob : Matrix (Fin 2) (Fin 2) ℂ) v ∈ wdFixedSubspace deg ρ 0 := by
    intro v _; rw [htop]; trivial
  have hfin2 : Module.finrank ℂ (wdFixedSubspace deg ρ 0) = 2 := by
    rw [htop, finrank_top, Module.finrank_fin_fun]
  refine ⟨by unfold tameConductor; rw [hfin2], ?_⟩
  simp only [wdEulerPoly, dif_pos hinv]
  let e : wdFixedSubspace deg ρ 0 ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    (LinearEquiv.ofEq _ ⊤ htop).trans Submodule.topEquiv
  have hconj : e.conj ((Matrix.toLin' (ρ frob : Matrix (Fin 2) (Fin 2) ℂ)).restrict hinv) =
      Matrix.toLin' (ρ frob : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext v i; rfl
  rw [← LinearEquiv.charpoly_conj e, hconj, Matrix.charpoly_toLin', Matrix.charpoly_fin_two]
  have hdetF : Matrix.det (ρ frob : Matrix (Fin 2) (Fin 2) ℂ) = (q : ℂ) := by
    rw [hDet frob, Units.val_inv_eq_inv_val, normChar_frob q hq deg hfrob, inv_inv]
  rw [hdetF]
  exact reverse_quad (Matrix.trace (ρ frob : Matrix (Fin 2) (Fin 2) ℂ)) (q : ℂ)

private lemma wdEulerPoly_of_steinberg_unram (q : ℕ) (hq : 2 ≤ q) {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) (frob : W) (η : W →* ℂˣ)
    (hunram : ∀ i ∈ deg.ker, η i = 1) :
    tameConductor deg (diagRep η ((normChar q hq deg)⁻¹ * η)) stdNilpotent = 1 ∧
    wdEulerPoly deg frob (diagRep η ((normChar q hq deg)⁻¹ * η)) stdNilpotent =
      1 - Polynomial.C (η frob : ℂ) * Polynomial.X := by
  set ρs := diagRep η ((normChar q hq deg)⁻¹ * η)
  have hV : wdFixedSubspace deg ρs stdNilpotent = Submodule.span ℂ {![1, 0]} := by
    ext v
    simp only [wdFixedSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨_, hN⟩
      have h0 : v 1 = 0 := by
        have := congrFun hN 0
        simpa [stdNilpotent, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
      refine ⟨v 0, ?_⟩
      ext i; fin_cases i <;> simp [h0]
    · rintro ⟨c, rfl⟩
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [diagRep_val]
        ext r; fin_cases r <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hunram i hi]
      · ext r; fin_cases r <;>
          simp [stdNilpotent, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfin1 : Module.finrank ℂ (wdFixedSubspace deg ρs stdNilpotent) = 1 := by
    rw [hV]; exact finrank_span_singleton e0_ne_zero
  have hinv : ∀ v ∈ wdFixedSubspace deg ρs stdNilpotent,
      Matrix.toLin' (ρs frob : Matrix (Fin 2) (Fin 2) ℂ) v ∈ wdFixedSubspace deg ρs stdNilpotent := by
    intro v hv
    rw [hV, Submodule.mem_span_singleton] at hv ⊢
    obtain ⟨c, rfl⟩ := hv
    refine ⟨(η frob : ℂ) * c, ?_⟩
    change ((η frob : ℂ) * c) • ![1, 0] = (ρs frob : Matrix (Fin 2) (Fin 2) ℂ).mulVec (c • ![1, 0])
    rw [diagRep_val]
    ext r; fin_cases r <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  refine ⟨by unfold tameConductor; rw [hfin1], ?_⟩
  simp only [wdEulerPoly, dif_pos hinv]
  let e : wdFixedSubspace deg ρs stdNilpotent ≃ₗ[ℂ] ℂ :=
    { toFun := fun v => v.1 0
      invFun := fun c => ⟨c • ![1, 0], by rw [hV]; exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩
      map_add' := fun u v => rfl
      map_smul' := fun c v => rfl
      left_inv := fun v => by
        ext r
        have hv : v.1 ∈ Submodule.span ℂ {![1, 0]} := hV ▸ v.2
        rw [Submodule.mem_span_singleton] at hv
        obtain ⟨c, hc⟩ := hv
        have hc0 : v.1 0 = c := by rw [← hc]; simp
        dsimp only
        rw [← hc]
        simp
      right_inv := fun c => by simp }
  have hconj : e.conj ((Matrix.toLin' (ρs frob : Matrix (Fin 2) (Fin 2) ℂ)).restrict hinv) =
      (η frob : ℂ) • LinearMap.id := by
    apply LinearMap.ext; intro c
    change ((ρs frob : Matrix (Fin 2) (Fin 2) ℂ).mulVec (c • ![1, 0])) 0 = (η frob : ℂ) * c
    rw [diagRep_val]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [← LinearEquiv.charpoly_conj e, hconj]
  have hcp : ((η frob : ℂ) • (LinearMap.id : Module.End ℂ ℂ)).charpoly =
      Polynomial.X - Polynomial.C (η frob : ℂ) := by
    have h1 := LinearMap.charpoly_sub_smul (0 : Module.End ℂ ℂ) (-(η frob : ℂ))
    simp only [zero_sub, neg_smul, neg_neg, LinearMap.charpoly_zero, Module.finrank_self, pow_one,
      map_neg, Polynomial.X_comp] at h1
    rw [show (η frob : ℂ) • (LinearMap.id : Module.End ℂ ℂ) = (η frob : ℂ) • (1 : Module.End ℂ ℂ) from rfl, h1]
    ring
  rw [hcp]
  exact reverse_X_sub_C (η frob : ℂ)

private lemma wdFixed_eq_bot_of_elliptic_ramified (q : ℕ) (hq : 2 ≤ q) {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hfin : Set.Finite (Set.range (fun i : deg.ker => ρ i.1)))
    (hDet : HasEllipticDet q hq deg ρ)
    (hram : ∃ i ∈ deg.ker, ρ i ≠ 1) :
    wdFixedSubspace deg ρ 0 = ⊥ := by
  by_contra hne
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hex_w : ∃ v₂ : Fin 2 → ℂ, v 0 * v₂ 1 - v 1 * v₂ 0 ≠ 0 := by
    by_cases h0 : v 0 ≠ 0
    · exact ⟨![0, 1], by simp [h0]⟩
    · push Not at h0
      have h1 : v 1 ≠ 0 := by
        intro h1; apply hv0; ext i; fin_cases i <;> assumption
      exact ⟨![1, 0], by simp [h0, h1]⟩
  obtain ⟨v₂, hdet⟩ := hex_w
  let Q := gl2OfCols v v₂ hdet
  let ρ' := conjRep Q⁻¹ ρ
  have hQinv_mul : (Q : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (Q : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    gl2_coe_inv_mul Q
  have hρ'_val : ∀ w : W, (ρ' w : Matrix (Fin 2) (Fin 2) ℂ) =
      (Q : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (ρ w : Matrix (Fin 2) (Fin 2) ℂ) *
        (Q : Matrix (Fin 2) (Fin 2) ℂ) := fun w => by
    change ((Q⁻¹ * ρ w * Q : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [Units.val_mul, Units.val_mul, gl2_coe_inv]
  have hQ0 : (Q : Matrix (Fin 2) (Fin 2) ℂ).mulVec ![1, 0] = v := by
    ext i; fin_cases i <;> simp [Q, gl2OfCols, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfin' : Set.Finite (Set.range (fun i : deg.ker => ρ' i.1)) := by
    have hsub : Set.range (fun i : deg.ker => ρ' i.1) =
        (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ => Q⁻¹ * g * Q) ''
          Set.range (fun i : deg.ker => ρ i.1) := by
      ext x; simp [ρ', conjRep]
    rw [hsub]; exact hfin.image _
  obtain ⟨i₀, hi₀, hne₀⟩ := hram
  apply hne₀
  have hfix' : (ρ' i₀ : Matrix (Fin 2) (Fin 2) ℂ).mulVec ![1, 0] = ![1, 0] := by
    rw [hρ'_val i₀, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ0, hv.1 i₀ hi₀, ← hQ0,
      Matrix.mulVec_mulVec, hQinv_mul, Matrix.one_mulVec]
  have h00 : (ρ' i₀ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hfix' 0
  have h10 : (ρ' i₀ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hfix' 1
  have hdet1 : Matrix.det (ρ' i₀ : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [hρ'_val i₀, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      hQinv_mul, Matrix.det_one, one_mul, hDet i₀, normChar_mem_ker q hq deg hi₀]
    simp
  have h11 : (ρ' i₀ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
    rw [Matrix.det_fin_two, h00, h10, one_mul, mul_zero, sub_zero] at hdet1
    exact hdet1
  obtain ⟨m, hm, hpow⟩ := finite_order_of_mem_ker deg ρ' hfin' hi₀
  have hpowM : (ρ' i₀ : Matrix (Fin 2) (Fin 2) ℂ) ^ m = 1 := by
    have := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ =>
      (g : Matrix (Fin 2) (Fin 2) ℂ)) hpow
    simpa using this
  have h01 : (ρ' i₀ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 :=
    upper_tri_eq_scalar_of_finite_order one_ne_zero h00 h10 h11 hm hpowM
  have hρ'1 : ρ' i₀ = 1 := by
    apply Units.ext; ext r c
    fin_cases r <;> fin_cases c <;> simp [h00, h10, h01, h11]
  have : Q⁻¹ * ρ i₀ * Q = Q⁻¹ * 1 * Q := by simpa [ρ', conjRep] using hρ'1
  exact mul_left_cancel (mul_right_cancel this)

private lemma part2 :
    ∀ (q : ℕ) (hq : 2 ≤ q) (W : Type) [Group W]
      (deg : W →* Multiplicative ℤ) (frob : W) (_ : deg frob = Multiplicative.ofAdd 1)
      (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ),
      IsWeilDeligneRep q hq deg frob ρ N →
      HasEllipticDet q hq deg ρ →
        (tameConductor deg ρ N = 0 ↔ IsUnramifiedPrincipalSeries deg ρ N) ∧
        (IsUnramifiedPrincipalSeries deg ρ N →
          wdEulerPoly deg frob ρ N =
            1 - Polynomial.C (Matrix.trace (ρ frob : Matrix (Fin 2) (Fin 2) ℂ)) * Polynomial.X +
              Polynomial.C (q : ℂ) * Polynomial.X ^ 2) ∧
        (tameConductor deg ρ N = 1 ↔ IsUnramifiedSpecial q hq deg ρ N) ∧
        (IsSpecialWD N →
          ∃! η : W →* ℂˣ,
            (∀ w : W, η w = 1 ∨ η w = -1) ∧
            WDEquiv ρ N (diagRep η ((normChar q hq deg)⁻¹ * η)) stdNilpotent ∧
            ((∀ w : W, η w = 1) →
              tameConductor deg ρ N = 1 ∧ wdEulerPoly deg frob ρ N = 1 - Polynomial.X) ∧
            (((∀ i ∈ deg.ker, η i = 1) ∧ η frob = -1) →
              tameConductor deg ρ N = 1 ∧ wdEulerPoly deg frob ρ N = 1 + Polynomial.X) ∧
            ((∃ i ∈ deg.ker, η i ≠ 1) →
              tameConductor deg ρ N = 2 ∧
              wdEulerPoly deg frob ρ N = 1 ∧
              η.ker.Normal ∧
              Nat.card (W ⧸ η.ker) = 2 ∧
              ∀ w ∈ η.ker, η w = 1)) ∧
        ((IsRamifiedPrincipalSeries deg ρ N ∨ IsSupercuspidalWD ρ N) →
          tameConductor deg ρ N = 2 ∧ wdEulerPoly deg frob ρ N = 1) := by
  intro q hq W _ deg frob hfrob ρ N hWD hDet
  have hpart1 := part1 q hq W deg frob hfrob ρ N hWD
  -- Helper for the special (N != 0) quadratic character classification
  have hspec : IsSpecialWD N →
      ∃! η : W →* ℂˣ,
        (∀ w : W, η w = 1 ∨ η w = -1) ∧
        WDEquiv ρ N (diagRep η ((normChar q hq deg)⁻¹ * η)) stdNilpotent ∧
        ((∀ w : W, η w = 1) →
          tameConductor deg ρ N = 1 ∧ wdEulerPoly deg frob ρ N = 1 - Polynomial.X) ∧
        (((∀ i ∈ deg.ker, η i = 1) ∧ η frob = -1) →
          tameConductor deg ρ N = 1 ∧ wdEulerPoly deg frob ρ N = 1 + Polynomial.X) ∧
        ((∃ i ∈ deg.ker, η i ≠ 1) →
          tameConductor deg ρ N = 2 ∧
          wdEulerPoly deg frob ρ N = 1 ∧
          η.ker.Normal ∧
          Nat.card (W ⧸ η.ker) = 2 ∧
          ∀ w ∈ η.ker, η w = 1) := by
    intro hN
    obtain ⟨⟨χ, hχeq, hχuniq⟩, _⟩ := hpart1.2.2.2.2.2.2.2.1 hN
    let η : W →* ℂˣ := normChar q hq deg * χ
    have hsteq : steinbergRep q hq deg χ = diagRep η ((normChar q hq deg)⁻¹ * η) := by
      ext w : 1
      apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [steinbergRep, diagRep, diagGL2, η]
    have hηeq : WDEquiv ρ N (diagRep η ((normChar q hq deg)⁻¹ * η)) stdNilpotent := by
      rwa [← hsteq]
    have hη_sq : ∀ w : W, η w = 1 ∨ η w = -1 := by
      intro w
      obtain ⟨P, hPρ, _⟩ := hηeq
      have hdet1 : Matrix.det (diagRep η ((normChar q hq deg)⁻¹ * η) w : Matrix (Fin 2) (Fin 2) ℂ) =
          (((normChar q hq deg w)⁻¹ : ℂˣ) : ℂ) := by
        rw [← hPρ w, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
          gl2_coe_mul_inv, Matrix.det_one, one_mul, hDet w]
      rw [diagRep_val] at hdet1
      simp only [Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, MonoidHom.mul_apply, MonoidHom.inv_apply,
        Units.val_mul] at hdet1
      have hsq : ((η w : ℂ)) ^ 2 = 1 := by
        have hnz : (((normChar q hq deg w)⁻¹ : ℂˣ) : ℂ) ≠ 0 := (normChar q hq deg w)⁻¹.ne_zero
        have h1 : (((normChar q hq deg w)⁻¹ : ℂˣ) : ℂ) * ((η w : ℂ)) ^ 2 =
            (((normChar q hq deg w)⁻¹ : ℂˣ) : ℂ) * 1 := by linear_combination hdet1
        exact mul_left_cancel₀ hnz h1
      have hfac : ((η w : ℂ) - 1) * ((η w : ℂ) + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; exact Units.ext (sub_eq_zero.mp h1)
      · right; exact Units.ext (eq_neg_of_add_eq_zero_left h2)
    have hWD_s : IsWeilDeligneRep q hq deg frob (diagRep η ((normChar q hq deg)⁻¹ * η)) stdNilpotent :=
      wdEquiv_isWeilDeligneRep q hq deg frob hWD hηeq
    have hinv_eq := wdEquiv_invariants deg frob hηeq
      (wdFixed_frob_invariant q hq deg frob ρ N hWD)
      (wdFixed_frob_invariant q hq deg frob _ _ hWD_s)
    refine ⟨η, ⟨hη_sq, hηeq, ?_, ?_, ?_⟩, ?_⟩
    · intro hall
      have hu := wdEulerPoly_of_steinberg_unram q hq deg frob η (fun i _ => hall i)
      rw [hinv_eq.1, hinv_eq.2, hu.1, hu.2, hall frob]
      simp
    · rintro ⟨hunram, hfneg⟩
      have hu := wdEulerPoly_of_steinberg_unram q hq deg frob η hunram
      rw [hinv_eq.1, hinv_eq.2, hu.1, hu.2, hfneg]
      simp [sub_neg_eq_add]
    · rintro ⟨i₀, hi₀, hne⟩
      have hi₀_neg : η i₀ = -1 := (hη_sq i₀).resolve_left hne
      have hbot : wdFixedSubspace deg (diagRep η ((normChar q hq deg)⁻¹ * η)) stdNilpotent = ⊥ := by
        ext v
        simp only [wdFixedSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_setOf_eq, Submodule.mem_bot]
        constructor
        · rintro ⟨hI, hNv⟩
          have hv1 : v 1 = 0 := by
            have := congrFun hNv 0
            simpa [stdNilpotent, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
          have hv0 : v 0 = 0 := by
            have h0 := congrFun (hI i₀ hi₀) 0
            rw [diagRep_val] at h0
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply,
              Matrix.cons_val_zero, Fin.isValue, ↓reduceIte, zero_ne_one, mul_zero, zero_mul,
              add_zero, hi₀_neg, Units.val_neg, Units.val_one, neg_mul, one_mul] at h0
            linear_combination -h0 / 2
          ext r; fin_cases r <;> assumption
        · rintro rfl
          exact ⟨fun i _ => Matrix.mulVec_zero _, Matrix.mulVec_zero _⟩
      have hb := wdEulerPoly_of_bot deg frob (diagRep η ((normChar q hq deg)⁻¹ * η)) stdNilpotent hbot
      refine ⟨hinv_eq.1.trans hb.1, hinv_eq.2.trans hb.2, inferInstance, ?_, fun w hw => MonoidHom.mem_ker.mp hw⟩
      have hrange : (η.range : Set ℂˣ) = {1, -1} := by
        ext u
        simp only [MonoidHom.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨w, rfl⟩; exact hη_sq w
        · rintro (rfl | rfl)
          · exact ⟨1, map_one η⟩
          · exact ⟨i₀, hi₀_neg⟩
      have hcard_range : Nat.card η.range = 2 := by
        change Nat.card (η.range : Set ℂˣ) = 2
        rw [hrange, Nat.card_coe_set_eq, Set.ncard_pair (by intro h; have := congrArg Units.val h; norm_num at this)]
      rw [← hcard_range]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange η).toEquiv
    · intro η' ⟨_, hη'eq, _⟩
      let χ' : W →* ℂˣ := (normChar q hq deg)⁻¹ * η'
      have hst' : steinbergRep q hq deg χ' = diagRep η' ((normChar q hq deg)⁻¹ * η') := by
        ext w : 1; apply Units.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [steinbergRep, diagRep, diagGL2, χ']
      have hχ' : χ' = χ := hχuniq χ' (by
        change WDEquiv ρ N (steinbergRep q hq deg χ') stdNilpotent
        rwa [hst'])
      ext w
      have hw := congrArg (fun f : W →* ℂˣ => (f w : ℂ)) hχ'
      simp only [χ', η, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul] at hw ⊢
      have hnz : (normChar q hq deg w : ℂ) ≠ 0 := (normChar q hq deg w).ne_zero
      calc (η' w : ℂ) = (normChar q hq deg w : ℂ) * ((((normChar q hq deg w)⁻¹ : ℂˣ) : ℂ) * (η' w : ℂ)) := by
            rw [Units.val_inv_eq_inv_val]; field_simp [hnz]
        _ = (normChar q hq deg w : ℂ) * (χ w : ℂ) := by
            rw [hw]
  -- Helper for additive potentially good cases
  have hadd_pg : (IsRamifiedPrincipalSeries deg ρ N ∨ IsSupercuspidalWD ρ N) →
      tameConductor deg ρ N = 2 ∧ wdEulerPoly deg frob ρ N = 1 := by
    intro h
    have hN0 : N = 0 := by rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact h0
    have hram : ∃ i ∈ deg.ker, ρ i ≠ 1 := by
      rcases h with ⟨_, hr, _⟩ | hsc
      · exact hr
      · exact hpart1.2.2.2.2.2.2.1 hsc
    subst hN0
    exact wdEulerPoly_of_bot deg frob ρ 0
      (wdFixed_eq_bot_of_elliptic_ramified q hq deg ρ hWD.2.1 hDet hram)
  -- Helper for conductor values in special case
  have hspec_cond : IsSpecialWD N →
      (IsUnramifiedSpecial q hq deg ρ N → tameConductor deg ρ N = 1) ∧
      (¬ IsUnramifiedSpecial q hq deg ρ N → tameConductor deg ρ N = 2) := by
    intro hN
    obtain ⟨η, ⟨hη_sq, hηeq, hsplit, hns, hram⟩, hηuniq⟩ := hspec hN
    have hunram_iff : IsUnramifiedSpecial q hq deg ρ N ↔ ∀ i ∈ deg.ker, η i = 1 := by
      constructor
      · rintro ⟨_, χ, hχu, hχeq⟩
        have hsteq : steinbergRep q hq deg χ =
            diagRep (normChar q hq deg * χ) ((normChar q hq deg)⁻¹ * (normChar q hq deg * χ)) := by
          ext w : 1; apply Units.ext; ext i j
          fin_cases i <;> fin_cases j <;> simp [steinbergRep, diagRep, diagGL2]
        have hη_is : normChar q hq deg * χ = η := by
          apply hηuniq
          refine ⟨fun w => ?_, by rwa [← hsteq], ?_, ?_, ?_⟩
          · -- Wait: use uniqueness of χ from part1 instead!
            obtain ⟨⟨χ₀, hχ₀eq, hχ₀uniq⟩, _⟩ := hpart1.2.2.2.2.2.2.2.1 hN
            have h1 : χ = χ₀ := hχ₀uniq χ hχeq
            have h2 : (normChar q hq deg)⁻¹ * η = χ₀ := hχ₀uniq _ (by
              convert hηeq using 2
              ext w : 1; apply Units.ext; ext i j
              fin_cases i <;> fin_cases j <;> simp [steinbergRep, diagRep, diagGL2])
            have h3 : normChar q hq deg * χ = η := by
              rw [h1, ← h2]; ext w; simp
            rw [h3]; exact hη_sq w
          all_goals
            obtain ⟨⟨χ₀, hχ₀eq, hχ₀uniq⟩, _⟩ := hpart1.2.2.2.2.2.2.2.1 hN
            have h1 : χ = χ₀ := hχ₀uniq χ hχeq
            have h2 : (normChar q hq deg)⁻¹ * η = χ₀ := hχ₀uniq _ (by
              convert hηeq using 2
              ext w : 1; apply Units.ext; ext i j
              fin_cases i <;> fin_cases j <;> simp [steinbergRep, diagRep, diagGL2])
            have h3 : normChar q hq deg * χ = η := by
              rw [h1, ← h2]; ext w; simp
            rw [h3]
            first | exact hsplit | exact hns | exact hram
        intro i hi
        rw [← hη_is, MonoidHom.mul_apply, normChar_mem_ker q hq deg hi, hχu i hi, mul_one]
      · intro hηu
        refine ⟨hN, (normChar q hq deg)⁻¹ * η, fun i hi => ?_, ?_⟩
        · rw [MonoidHom.mul_apply, MonoidHom.inv_apply, normChar_mem_ker q hq deg hi, hηu i hi]
          simp
        · convert hηeq using 2
          ext w : 1; apply Units.ext; ext i j
          fin_cases i <;> fin_cases j <;> simp [steinbergRep, diagRep, diagGL2]
    constructor
    · intro hus
      have hηu := hunram_iff.mp hus
      rcases hη_sq frob with hf1 | hfneg
      · have hall : ∀ w : W, η w = 1 := fun w => by
          obtain ⟨k, i, hi, rfl⟩ := weil_decomp deg frob hfrob w
          rw [map_mul, map_zpow, hf1, one_zpow, hηu i hi, one_mul]
        exact (hsplit hall).1
      · exact (hns ⟨hηu, hfneg⟩).1
    · intro hnus
      have hηr : ∃ i ∈ deg.ker, η i ≠ 1 := by
        by_contra h; push Not at h; exact hnus (hunram_iff.mpr h)
      exact (hram hηr).1
  refine ⟨?_, ?_, ?_, hspec, hadd_pg⟩
  · -- tameConductor = 0 ↔ IsUnramifiedPrincipalSeries
    constructor
    · intro hc0
      rcases hpart1.2.2.1 with hups | hsp | hrps | hsc
      · exact hups
      · exfalso
        by_cases hus : IsUnramifiedSpecial q hq deg ρ N
        · have := (hspec_cond hsp).1 hus; omega
        · have := (hspec_cond hsp).2 hus; omega
      · exfalso; have := (hadd_pg (Or.inl hrps)).1; omega
      · exfalso; have := (hadd_pg (Or.inr hsc)).1; omega
    · rintro ⟨rfl, hunram⟩
      exact (wdEulerPoly_of_unramified q hq deg frob hfrob ρ hDet hunram).1
  · -- Unramified PS Euler poly
    rintro ⟨rfl, hunram⟩
    exact (wdEulerPoly_of_unramified q hq deg frob hfrob ρ hDet hunram).2
  · -- tameConductor = 1 ↔ IsUnramifiedSpecial
    constructor
    · intro hc1
      rcases hpart1.2.2.1 with hups | hsp | hrps | hsc
      · exfalso
        have := (wdEulerPoly_of_unramified q hq deg frob hfrob ρ hDet hups.2).1
        rw [hups.1] at hc1; omega
      · by_cases hus : IsUnramifiedSpecial q hq deg ρ N
        · exact hus
        · exfalso; have := (hspec_cond hsp).2 hus; omega
      · exfalso; have := (hadd_pg (Or.inl hrps)).1; omega
      · exfalso; have := (hadd_pg (Or.inr hsc)).1; omega
    · intro hus
      exact (hspec_cond hus.1).1 hus

/-! ## Section 3: Concrete Q_8 x Z Witness (Part 3) -/

private lemma det_q8Irrep (g : QuaternionGroup 2) :
    Matrix.det (q8Irrep g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  have hdetA : ∀ k : ZMod 4, Matrix.det (q8PowA k) = 1 := fun k => by
    simp only [q8PowA, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ← mul_pow]
    simp
  have hdetX : Matrix.det q8MatX = 1 := by
    simp [q8MatX, Matrix.det_fin_two]
  cases g with
  | a k => exact hdetA k
  | xa k =>
    change Matrix.det (q8MatX * q8PowA k) = 1
    rw [Matrix.det_mul, hdetX, hdetA k, one_mul]

private lemma sqrtQChar_sq (q : ℕ) (hq : 2 ≤ q) (k : Multiplicative ℤ) :
    ((sqrtQChar q hq k : ℂ)) ^ 2 = (q : ℂ) ^ (Multiplicative.toAdd k) := by
  change ((Real.sqrt (q : ℝ) : ℂ) ^ (Multiplicative.toAdd k)) ^ 2 = _
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have hsq : ((Real.sqrt (q : ℝ) : ℂ)) ^ 2 = (q : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]
  rw [hsq]

private lemma part3 :
    ∀ (q : ℕ) (hq : 2 ≤ q),
      q8Deg q8Frob = Multiplicative.ofAdd 1 ∧
      IsWeilDeligneRep q hq q8Deg q8Frob (q8RamPSRep q hq) 0 ∧
      HasEllipticDet q hq q8Deg (q8RamPSRep q hq) ∧
      IsRamifiedPrincipalSeries q8Deg (q8RamPSRep q hq) 0 ∧
      AcquiresAbelianGoodReduction q8Deg (q8RamPSRep q hq) 0 ∧
      AcquiresNonabelianGoodReduction q8Deg (q8RamPSRep q hq) 0 ∧
      IsWeilDeligneRep q hq q8Deg q8Frob (q8SupercuspRep q hq) 0 ∧
      HasEllipticDet q hq q8Deg (q8SupercuspRep q hq) ∧
      IsSupercuspidalWD (q8SupercuspRep q hq) 0 ∧
      ¬ AcquiresAbelianGoodReduction q8Deg (q8SupercuspRep q hq) 0 ∧
      AcquiresNonabelianGoodReduction q8Deg (q8SupercuspRep q hq) 0 := by
  intro q hq
  have hfrob : q8Deg q8Frob = Multiplicative.ofAdd 1 := rfl
  -- Finite nonabelian quotient of Q8WeilGroup via H0 = {1} x Z
  let H0 : Subgroup Q8WeilGroup := (⊥ : Subgroup (QuaternionGroup 2)).prod ⊤
  have hH0_norm : H0.Normal := by
    constructor
    rintro ⟨g, k⟩ ⟨hg, _⟩ ⟨a, b⟩
    refine ⟨?_, trivial⟩
    change ((a, b) * (g, k) * (a, b)⁻¹).1 = 1
    have hg1 : g = 1 := hg
    simp [hg1]
  have hH0_fin : H0.FiniteIndex := by
    let f : Q8WeilGroup ⧸ H0 → QuaternionGroup 2 := fun x => (Quotient.out x).1
    have hfinj : Function.Injective f := by
      intro x y hxy
      have hmem : (Quotient.out x)⁻¹ * Quotient.out y ∈ H0 := by
        refine ⟨?_, trivial⟩
        change ((Quotient.out x)⁻¹ * Quotient.out y).1 = 1
        change (Quotient.out x).1⁻¹ * (Quotient.out y).1 = 1
        rw [show (Quotient.out x).1 = (Quotient.out y).1 from hxy, inv_mul_cancel]
      have hqeq : (QuotientGroup.mk (Quotient.out x) : Q8WeilGroup ⧸ H0) =
          QuotientGroup.mk (Quotient.out y) := QuotientGroup.eq.mpr hmem
      simpa [Quotient.out_eq] using hqeq
    have : Finite (Q8WeilGroup ⧸ H0) := Finite.of_injective f hfinj
    exact Subgroup.finiteIndex_of_finite_quotient
  have hH0_nonab : ¬ HasAbelianQuotient H0 := by
    intro hab
    have hcomm := (hab (.a 1, 1) (.xa 0, 1)).1
    change (QuaternionGroup.a (1 : ZMod (2 * 2)) * QuaternionGroup.xa (0 : ZMod (2 * 2)) *
        (QuaternionGroup.a (1 : ZMod (2 * 2)))⁻¹ *
        (QuaternionGroup.xa (0 : ZMod (2 * 2)))⁻¹ : QuaternionGroup 2) = 1 at hcomm
    have hneq : QuaternionGroup.a (1 : ZMod (2 * 2)) * QuaternionGroup.xa (0 : ZMod (2 * 2)) *
        (QuaternionGroup.a (1 : ZMod (2 * 2)))⁻¹ *
        (QuaternionGroup.xa (0 : ZMod (2 * 2)))⁻¹ ≠ (1 : QuaternionGroup 2) := by decide
    exact hneq hcomm
  -- Ramified PS on Q8 x Z
  have hWD_ps : IsWeilDeligneRep q hq q8Deg q8Frob (q8RamPSRep q hq) 0 := by
    refine ⟨fun _ => by simp, ?_, ⟨1, (sqrtQChar q hq (Multiplicative.ofAdd 1) : ℂ),
        (sqrtQChar q hq (Multiplicative.ofAdd 1) : ℂ), ?_⟩⟩
    · have hsub : Set.range (fun i : q8Deg.ker => q8RamPSRep q hq i.1) ⊆
          Set.range (fun g : QuaternionGroup 2 => q8RamPSRep q hq (g, 1)) := by
        rintro _ ⟨⟨⟨g, k⟩, hk⟩, rfl⟩
        have hk1 : k = 1 := MonoidHom.mem_ker.mp hk
        subst hk1
        exact ⟨g, rfl⟩
      exact (Set.finite_range _).subset hsub
    · have hq1 : q8QuadChar 1 = 1 := map_one q8QuadChar
      have hval : (q8RamPSRep q hq q8Frob : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![(sqrtQChar q hq (Multiplicative.ofAdd 1) : ℂ),
            (sqrtQChar q hq (Multiplicative.ofAdd 1) : ℂ)] := by
        rw [q8RamPSRep, diagRep_val]
        simp [q8Frob, hq1]
      rw [hval]
      simp
  have hDet_ps : HasEllipticDet q hq q8Deg (q8RamPSRep q hq) := by
    intro ⟨g, k⟩
    rw [q8RamPSRep, diagRep_val]
    simp only [Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, MonoidHom.mul_apply,
      MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd, Units.val_mul,
      Units.val_inv_eq_inv_val, normChar_apply_val, q8Deg, inv_zpow, inv_inv]
    have hq2 : (q8QuadChar g : ℂ) ^ 2 = 1 := by
      cases g with
      | a _ => change (1 : ℂ) ^ 2 = 1; norm_num
      | xa _ => change (-1 : ℂ) ^ 2 = 1; norm_num
    calc ((q8QuadChar g : ℂ) * (sqrtQChar q hq k : ℂ)) *
          ((q8QuadChar g : ℂ) * (sqrtQChar q hq k : ℂ))
        = (q8QuadChar g : ℂ) ^ 2 * (sqrtQChar q hq k : ℂ) ^ 2 := by ring
      _ = (q : ℂ) ^ (Multiplicative.toAdd k) := by rw [hq2, one_mul, sqrtQChar_sq]
  have hrps : IsRamifiedPrincipalSeries q8Deg (q8RamPSRep q hq) 0 := by
    refine ⟨rfl, ⟨(.xa 0, 1), rfl, ?_⟩, ?_⟩
    · intro h
      have h00 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ =>
        (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
      rw [q8RamPSRep, diagRep_val] at h00
      have hxa : q8QuadChar (.xa 0) = -1 := rfl
      simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, MonoidHom.mul_apply,
        MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd, hxa, map_one, mul_one,
        Units.val_neg, Units.val_one, Units.val_one, Matrix.one_apply_eq] at h00
      norm_num at h00
    · refine ⟨Submodule.span ℂ {![1, 0]}, finrank_span_singleton e0_ne_zero, ?_⟩
      intro w v hv
      rw [Submodule.mem_span_singleton] at hv ⊢
      obtain ⟨c, rfl⟩ := hv
      refine ⟨((q8QuadChar w.1 * sqrtQChar q hq w.2 : ℂˣ) : ℂ) * c, ?_⟩
      rw [q8RamPSRep, diagRep_val]
      ext r; fin_cases r <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have hpart1_ps := part1 q hq Q8WeilGroup q8Deg q8Frob hfrob (q8RamPSRep q hq) 0 hWD_ps
  have hps_ab : AcquiresAbelianGoodReduction q8Deg (q8RamPSRep q hq) 0 :=
    (hpart1_ps.2.2.2.2.2.2.2.2.2.1.mp hrps).2
  have hps_nonab : AcquiresNonabelianGoodReduction q8Deg (q8RamPSRep q hq) 0 :=
    hpart1_ps.2.2.2.2.2.2.2.2.2.2.2.2 ⟨H0, hH0_norm, hH0_fin, hH0_nonab⟩ hrps
  -- Supercuspidal on Q8 x Z
  have hWD_sc : IsWeilDeligneRep q hq q8Deg q8Frob (q8SupercuspRep q hq) 0 := by
    refine ⟨fun _ => by simp, ?_, ⟨1, (sqrtQChar q hq (Multiplicative.ofAdd 1) : ℂ),
        (sqrtQChar q hq (Multiplicative.ofAdd 1) : ℂ), ?_⟩⟩
    · have hsub : Set.range (fun i : q8Deg.ker => q8SupercuspRep q hq i.1) ⊆
          Set.range (fun g : QuaternionGroup 2 => q8SupercuspRep q hq (g, 1)) := by
        rintro _ ⟨⟨⟨g, k⟩, hk⟩, rfl⟩
        have hk1 : k = 1 := MonoidHom.mem_ker.mp hk
        subst hk1
        exact ⟨g, rfl⟩
      exact (Set.finite_range _).subset hsub
    · have hval : (q8SupercuspRep q hq q8Frob : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![(sqrtQChar q hq (Multiplicative.ofAdd 1) : ℂ),
            (sqrtQChar q hq (Multiplicative.ofAdd 1) : ℂ)] := by
        change ((diagGL2 (sqrtQChar q hq (Multiplicative.ofAdd 1))
            (sqrtQChar q hq (Multiplicative.ofAdd 1)) * q8Irrep 1 :
            Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = _
        rw [map_one q8Irrep, mul_one]; rfl
      rw [hval]
      simp
  have hDet_sc : HasEllipticDet q hq q8Deg (q8SupercuspRep q hq) := by
    intro ⟨g, k⟩
    change Matrix.det ((diagGL2 (sqrtQChar q hq k) (sqrtQChar q hq k) : Matrix (Fin 2) (Fin 2) ℂ) *
      (q8Irrep g : Matrix (Fin 2) (Fin 2) ℂ)) = _
    rw [Matrix.det_mul, det_q8Irrep g, mul_one, diagGL2]
    simp only [Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Units.val_inv_eq_inv_val, normChar_apply_val, q8Deg,
      MonoidHom.coe_snd, inv_zpow, inv_inv]
    rw [← sq, sqrtQChar_sq]
  have hsc : IsSupercuspidalWD (q8SupercuspRep q hq) 0 := by
    refine ⟨rfl, ?_⟩
    rintro ⟨L, hdim, hinv⟩
    have hne : L ≠ ⊥ := by intro h; rw [h, finrank_bot] at hdim; omega
    obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hLspan : L = Submodule.span ℂ {v} := by
      have hle : Submodule.span ℂ {v} ≤ L := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL)
      have hfd : Module.finrank ℂ (Submodule.span ℂ {v}) = 1 := finrank_span_singleton hv0
      exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hfd, hdim])).symm
    have hA_mat : (q8SupercuspRep q hq (.a 1, 1) : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![Complex.I, -Complex.I] := by
      change ((diagGL2 (sqrtQChar q hq 1) (sqrtQChar q hq 1) * q8Irrep (.a 1) :
        Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = _
      have hd1 : diagGL2 (sqrtQChar q hq 1) (sqrtQChar q hq 1) = 1 := by
        apply Units.ext; ext r c
        fin_cases r <;> fin_cases c <;> simp [diagGL2, map_one]
      rw [hd1, one_mul]
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [q8Irrep, q8Mat, q8PowA, show (1 : ZMod 4).val = 1 by rfl]
    have hX_mat : (q8SupercuspRep q hq (.xa 0, 1) : Matrix (Fin 2) (Fin 2) ℂ) = q8MatX := by
      change ((diagGL2 (sqrtQChar q hq 1) (sqrtQChar q hq 1) * q8Irrep (.xa 0) :
        Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = _
      have hd1 : diagGL2 (sqrtQChar q hq 1) (sqrtQChar q hq 1) = 1 := by
        apply Units.ext; ext r c
        fin_cases r <;> fin_cases c <;> simp [diagGL2, map_one]
      rw [hd1, one_mul]
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [q8Irrep, q8Mat, q8PowA, q8MatX, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two]
    have hA_act : (q8SupercuspRep q hq (.a 1, 1) : Matrix (Fin 2) (Fin 2) ℂ).mulVec v ∈ L :=
      hinv (.a 1, 1) v hvL
    have hX_act : (q8SupercuspRep q hq (.xa 0, 1) : Matrix (Fin 2) (Fin 2) ℂ).mulVec v ∈ L :=
      hinv (.xa 0, 1) v hvL
    rw [hA_mat, hLspan, Submodule.mem_span_singleton] at hA_act
    rw [hX_mat, hLspan, Submodule.mem_span_singleton] at hX_act
    obtain ⟨cA, hcA⟩ := hA_act
    obtain ⟨cX, hcX⟩ := hX_act
    have hA0 : Complex.I * v 0 = cA * v 0 := by
      have h0 := congrFun hcA 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0.symm
    have hA1 : -Complex.I * v 1 = cA * v 1 := by
      have h1 := congrFun hcA 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1.symm
    have hX0 : v 1 = cX * v 0 := by
      have h0 := congrFun hcX 0
      simpa [q8MatX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0.symm
    have hX1 : -v 0 = cX * v 1 := by
      have h1 := congrFun hcX 1
      simpa [q8MatX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1.symm
    by_cases hv0_ne : v 0 ≠ 0
    · have hcA_eq : cA = Complex.I := mul_right_cancel₀ hv0_ne hA0.symm
      rw [hcA_eq] at hA1
      have hv1_eq : v 1 = 0 := by
        have : (2 * Complex.I) * v 1 = 0 := by linear_combination -hA1
        exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      rw [hv1_eq, mul_zero] at hX1
      exact hv0_ne (neg_eq_zero.mp hX1)
    · push Not at hv0_ne
      have hv1_ne : v 1 ≠ 0 := by
        intro h1; apply hv0; ext i; fin_cases i <;> assumption
      rw [hv0_ne, mul_zero] at hX0
      exact hv1_ne hX0
  have hpart1_sc := part1 q hq Q8WeilGroup q8Deg q8Frob hfrob (q8SupercuspRep q hq) 0 hWD_sc
  have hsc_noab : ¬ AcquiresAbelianGoodReduction q8Deg (q8SupercuspRep q hq) 0 :=
    (hpart1_sc.2.2.2.2.2.2.2.2.2.2.1.mp hsc).2
  have hsc_nonab : AcquiresNonabelianGoodReduction q8Deg (q8SupercuspRep q hq) 0 :=
    (hpart1_sc.2.2.2.2.2.2.2.2.2.2.2.1 hsc).1
  exact ⟨hfrob, hWD_ps, hDet_ps, hrps, hps_ab, hps_nonab, hWD_sc, hDet_sc, hsc, hsc_noab, hsc_nonab⟩

/-! ## Section 4: p-Adic Elliptic Curves over Q_[p], Silverman Prop. VII.1.3(b), and Tate I_1 / I_2 Isogeny -/

private lemma padic_val_p (p : ℕ) [hp : Fact p.Prime] :
    IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (p : ℚ_[p]) = WithZero.exp (-1 : ℤ) := by
  have hp_alg : (p : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p]) := by simp
  rw [hp_alg, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  exact IsDedekindDomain.HeightOneSpectrum.intValuation_singleton
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) hp0 PadicInt.maximalIdeal_eq_span_p

private lemma padic_val_int_eq_one_of_not_dvd (p : ℕ) [hp : Fact p.Prime] {n : ℤ}
    (hnd : ¬ (p : ℤ) ∣ n) :
    IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (n : ℚ_[p]) = 1 := by
  have hn_alg : (n : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] (n : ℤ_[p]) := by simp
  rw [hn_alg, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  apply hnd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hker : (n : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [PadicInt.ker_toZMod]; exact hmem
  rw [RingHom.mem_ker, map_intCast] at hker
  exact hker

private lemma padic_val_one_add_mul_p (p : ℕ) [hp : Fact p.Prime] (k : ℤ) :
    IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (1 + (k : ℚ_[p]) * (p : ℚ_[p])) = 1 := by
  have heq : (1 : ℚ_[p]) + (k : ℚ_[p]) * (p : ℚ_[p]) = ((1 + k * (p : ℤ) : ℤ) : ℚ_[p]) := by
    push_cast; ring
  rw [heq]
  apply padic_val_int_eq_one_of_not_dvd p
  intro hdvd
  have h1 : (p : ℤ) ∣ 1 := by
    have hkp : (p : ℤ) ∣ k * (p : ℤ) := dvd_mul_left _ _
    have := dvd_sub hdvd hkp
    simpa using this
  have hle : p ≤ 1 := Int.ofNat_le.mp (Int.le_of_dvd one_pos h1)
  have hge := hp.out.two_le
  omega

private lemma padic_val_le_exp_neg_one_of_lt_one (p : ℕ) [Fact p.Prime] {x : ℚ_[p]}
    (hlt : IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) x < 1) :
    IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) x ≤ WithZero.exp (-1 : ℤ) := by
  set v := IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) x
  rcases eq_or_ne v 0 with hv0 | hv0
  · rw [hv0]; exact zero_le
  · obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp hv0
    have ha' : v = WithZero.exp (Multiplicative.toAdd a) := by
      rw [← ha, WithZero.exp, ofAdd_toAdd]
    rw [ha'] at hlt ⊢
    have hlt' : Multiplicative.toAdd a < 0 := by
      rwa [← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
    exact WithZero.exp_le_exp.mpr (by omega)

private lemma isMinimal_of_val_Δ_gt_exp_neg_twelve (p : ℕ) [Fact p.Prime]
    (W : WeierstrassCurve ℚ_[p]) [hI : W.IsIntegral ℤ_[p]]
    (hgt : WithZero.exp (-12 : ℤ) <
      IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) W.Δ) :
    W.IsMinimal ℤ_[p] := by
  let v := IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
  refine ⟨⟨by simpa only [one_smul] using hI, fun C hC _ => ?_⟩⟩
  have : (C • W).IsIntegral ℤ_[p] := hC
  have : ((1 : WeierstrassCurve.VariableChange ℚ_[p]) • W).IsIntegral ℤ_[p] := by
    simpa only [one_smul] using hI
  change (WeierstrassCurve.valuation_Δ_aux ℤ_[p] (C • W) : ℤᵐ⁰) ≤
    (WeierstrassCurve.valuation_Δ_aux ℤ_[p] ((1 : WeierstrassCurve.VariableChange ℚ_[p]) • W) : ℤᵐ⁰)
  rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral, one_smul]
  change v (C • W).Δ ≤ v W.Δ
  by_contra hlt
  push Not at hlt
  rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀] at hlt
  have hΔ0 : v W.Δ ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hgt)
  have hu_lt : v (C.u : ℚ_[p]) < 1 := by
    by_contra hge
    push Not at hge
    have hinv_le : (v (C.u : ℚ_[p]))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
    have hpow_le : (v (C.u : ℚ_[p]))⁻¹ ^ 12 ≤ 1 := pow_le_one₀ zero_le hinv_le
    have hle : (v (C.u : ℚ_[p]))⁻¹ ^ 12 * v W.Δ ≤ 1 * v W.Δ :=
      mul_le_mul_of_nonneg_right hpow_le zero_le
    rw [one_mul] at hle
    exact not_lt_of_ge hle hlt
  have hu_le : v (C.u : ℚ_[p]) ≤ WithZero.exp (-1 : ℤ) :=
    padic_val_le_exp_neg_one_of_lt_one p hu_lt
  have hu0 : v (C.u : ℚ_[p]) ≠ 0 := by simp [v]
  have hinv_ge : WithZero.exp (1 : ℤ) ≤ (v (C.u : ℚ_[p]))⁻¹ := by
    rw [show WithZero.exp (1 : ℤ) = (WithZero.exp (-1 : ℤ))⁻¹ by
      rw [← WithZero.exp_neg]; norm_num]
    exact inv_anti₀ (zero_lt_iff.mpr hu0) hu_le
  have hpow_ge : WithZero.exp (12 : ℤ) ≤ (v (C.u : ℚ_[p]))⁻¹ ^ 12 := by
    have h12 : WithZero.exp (1 : ℤ) ^ 12 = WithZero.exp (12 : ℤ) := by
      rw [← WithZero.exp_nsmul]; norm_num
    rw [← h12]
    exact pow_le_pow_left₀ zero_le hinv_ge 12
  have hmul_gt : (1 : ℤᵐ⁰) < (v (C.u : ℚ_[p]))⁻¹ ^ 12 * v W.Δ := by
    calc (1 : ℤᵐ⁰) = WithZero.exp (12 : ℤ) * WithZero.exp (-12 : ℤ) := by
          rw [← WithZero.exp_add]; simp
      _ < WithZero.exp (12 : ℤ) * v W.Δ :=
          mul_lt_mul_of_pos_left hgt (by simp)
      _ ≤ (v (C.u : ℚ_[p]))⁻¹ ^ 12 * v W.Δ :=
          mul_le_mul_of_nonneg_right hpow_ge zero_le
  obtain ⟨r, hr⟩ := WeierstrassCurve.Δ_integral_of_isIntegral ℤ_[p] (C • W)
  have hle1 : v (C • W).Δ ≤ 1 := by
    rw [← hr]; exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ r
  rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀] at hle1
  exact not_lt_of_ge hle1 hmul_gt

private lemma splits_comp_linear {k : Type*} [Field k] {f : Polynomial k}
    {u s : k} (hu : u ≠ 0) (hf : f.Splits) :
    (f.comp (Polynomial.C u * Polynomial.X + Polynomial.C s)).Splits := by
  induction hf using Submonoid.closure_induction with
  | mem p hp =>
    rcases hp with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [Polynomial.C_comp]; exact Polynomial.Splits.C a
    · rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      have hlin : Polynomial.C u * Polynomial.X + Polynomial.C s + Polynomial.C a =
          Polynomial.C u * (Polynomial.X + Polynomial.C (u⁻¹ * (s + a))) := by
        rw [mul_add, ← Polynomial.C_mul, mul_inv_cancel_left₀ hu, Polynomial.C_add, add_assoc]
      rw [hlin]
      exact (Polynomial.Splits.C u).mul (Polynomial.Splits.X_add_C _)
  | one => rw [Polynomial.one_comp]; exact Polynomial.Splits.one
  | mul p q _ _ hp hq => rw [Polynomial.mul_comp]; exact hp.mul hq

private lemma splits_of_comp_linear {k : Type*} [Field k] {f : Polynomial k}
    {u s : k} (hu : u ≠ 0)
    (hf : (f.comp (Polynomial.C u * Polynomial.X + Polynomial.C s)).Splits) :
    f.Splits := by
  have h := splits_comp_linear (inv_ne_zero hu) (s := -(u⁻¹ * s)) hf
  rw [Polynomial.comp_assoc] at h
  have hcomp : (Polynomial.C u * Polynomial.X + Polynomial.C s).comp
      (Polynomial.C u⁻¹ * Polynomial.X + Polynomial.C (-(u⁻¹ * s))) = Polynomial.X := by
    rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.C_comp, mul_add, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hu,
      Polynomial.C_1, one_mul, ← Polynomial.C_mul, mul_neg, mul_inv_cancel_left₀ hu,
      Polynomial.C_neg, add_assoc, neg_add_cancel, add_zero]
  rwa [hcomp, Polynomial.comp_X] at h

private lemma not_splits_of_natDegree_two_no_root {k : Type*} [Field k] {f : Polynomial k}
    (hdeg : f.natDegree = 2) (hno : ∀ x : k, f.eval x ≠ 0) :
    ¬ f.Splits := by
  intro hsp
  have hroot : ∀ p : Polynomial k, p.Splits → 0 < p.natDegree → ∃ x : k, p.eval x = 0 := by
    intro p hp
    induction hp using Submonoid.closure_induction with
    | mem q hq =>
      intro hpos
      rcases hq with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · simp at hpos
      · exact ⟨-a, by simp⟩
    | one => intro hpos; simp at hpos
    | mul q₁ q₂ _ _ ih₁ ih₂ =>
      intro hpos
      have hnz₁ : q₁ ≠ 0 := by intro h0; rw [h0, zero_mul] at hpos; simp at hpos
      have hnz₂ : q₂ ≠ 0 := by intro h0; rw [h0, mul_zero] at hpos; simp at hpos
      rw [Polynomial.natDegree_mul hnz₁ hnz₂] at hpos
      rcases lt_or_ge 0 q₁.natDegree with h1 | h1
      · obtain ⟨x, hx⟩ := ih₁ h1
        exact ⟨x, by simp [hx]⟩
      · obtain ⟨x, hx⟩ := ih₂ (by omega)
        exact ⟨x, by simp [hx]⟩
  obtain ⟨x, hx⟩ := hroot f hsp (by omega)
  exact hno x hx

private lemma val_Δ_le_of_isMinimal (p : ℕ) [Fact p.Prime]
    (W : WeierstrassCurve ℚ_[p]) [hW : W.IsMinimal ℤ_[p]]
    (C : WeierstrassCurve.VariableChange ℚ_[p]) [hCW : (C • W).IsIntegral ℤ_[p]] :
    IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (C • W).Δ ≤
    IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) W.Δ := by
  have : ((1 : WeierstrassCurve.VariableChange ℚ_[p]) • W).IsIntegral ℤ_[p] := by
    simpa only [one_smul] using (inferInstance : W.IsIntegral ℤ_[p])
  have hle : WeierstrassCurve.valuation_Δ_aux ℤ_[p] (C • W) ≤
      WeierstrassCurve.valuation_Δ_aux ℤ_[p] ((1 : WeierstrassCurve.VariableChange ℚ_[p]) • W) := by
    rcases le_total (WeierstrassCurve.valuation_Δ_aux ℤ_[p] (C • W))
        (WeierstrassCurve.valuation_Δ_aux ℤ_[p] ((1 : WeierstrassCurve.VariableChange ℚ_[p]) • W))
        with h | h
    · exact h
    · exact hW.val_Δ_maximal.2 hCW h
  have hle' : (WeierstrassCurve.valuation_Δ_aux ℤ_[p] (C • W) : ℤᵐ⁰) ≤
      (WeierstrassCurve.valuation_Δ_aux ℤ_[p] ((1 : WeierstrassCurve.VariableChange ℚ_[p]) • W) : ℤᵐ⁰) :=
    hle
  rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral, one_smul] at hle'
  exact hle'

private lemma silverman_minimal_change (p : ℕ) [Fact p.Prime]
    (W : WeierstrassCurve ℚ_[p]) [hEll : W.IsElliptic] [hW : W.IsMinimal ℤ_[p]]
    (C : WeierstrassCurve.VariableChange ℚ_[p]) [hCW : (C • W).IsMinimal ℤ_[p]] :
    IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (C.u : ℚ_[p]) = 1 ∧
    IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) C.r ≤ 1 ∧
    IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) C.s ≤ 1 ∧
    IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) C.t ≤ 1 ∧
    (W.HasGoodReduction ℤ_[p] ↔ (C • W).HasGoodReduction ℤ_[p]) ∧
    (W.HasMultiplicativeReduction ℤ_[p] ↔ (C • W).HasMultiplicativeReduction ℤ_[p]) ∧
    (W.HasSplitMultiplicativeReduction ℤ_[p] ↔ (C • W).HasSplitMultiplicativeReduction ℤ_[p]) ∧
    (W.HasAdditiveReduction ℤ_[p] ↔ (C • W).HasAdditiveReduction ℤ_[p]) := by
  let v := IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
  have hle1 : v (C • W).Δ ≤ v W.Δ := val_Δ_le_of_isMinimal p W C
  have hle2 : v W.Δ ≤ v (C • W).Δ := by
    have : (C⁻¹ • (C • W)).IsIntegral ℤ_[p] := by
      rw [inv_smul_smul]; exact inferInstance
    simpa only [inv_smul_smul] using val_Δ_le_of_isMinimal p (C • W) C⁻¹
  have hΔ_eq : v (C • W).Δ = v W.Δ := le_antisymm hle1 hle2
  have hΔ_ne : v W.Δ ≠ 0 := by
    have h0 : W.Δ ≠ 0 := isUnit_iff_ne_zero.mp W.isUnit_Δ
    exact (Valuation.ne_zero_iff v).mpr h0
  have hu1 : v (C.u : ℚ_[p]) = 1 := by
    have h1 : (v (C.u : ℚ_[p]))⁻¹ ^ 12 * v W.Δ = 1 * v W.Δ := by
      calc (v (C.u : ℚ_[p]))⁻¹ ^ 12 * v W.Δ = v (C • W).Δ := by
            rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val,
              map_inv₀]
        _ = 1 * v W.Δ := by rw [hΔ_eq, one_mul]
    have hpow : (v (C.u : ℚ_[p]))⁻¹ ^ 12 = 1 := mul_right_cancel₀ hΔ_ne h1
    have hpow' : v (C.u : ℚ_[p]) ^ 12 = 1 := by
      rw [inv_pow, inv_eq_one] at hpow; exact hpow
    rcases lt_trichotomy (v (C.u : ℚ_[p])) 1 with hlt | heq | hgt
    · exfalso; exact ne_of_lt (pow_lt_one₀ zero_le hlt (by norm_num)) hpow'
    · exact heq
    · exfalso; exact ne_of_gt (one_lt_pow₀ hgt (by norm_num)) hpow'
  -- All coefficients and invariants of W and C • W have valuation <= 1
  have hval_le : ∀ {K_val : ℚ_[p]}, (∃ r : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] r = K_val) →
      v K_val ≤ 1 := by
    rintro _ ⟨r, rfl⟩; exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ r
  have ha₁ : v W.a₁ ≤ 1 := hval_le ⟨_, WeierstrassCurve.integralModel_a₁_eq ℤ_[p] W⟩
  have ha₂ : v W.a₂ ≤ 1 := hval_le ⟨_, WeierstrassCurve.integralModel_a₂_eq ℤ_[p] W⟩
  have ha₃ : v W.a₃ ≤ 1 := hval_le ⟨_, WeierstrassCurve.integralModel_a₃_eq ℤ_[p] W⟩
  have ha₄ : v W.a₄ ≤ 1 := hval_le ⟨_, WeierstrassCurve.integralModel_a₄_eq ℤ_[p] W⟩
  have ha₆ : v W.a₆ ≤ 1 := hval_le ⟨_, WeierstrassCurve.integralModel_a₆_eq ℤ_[p] W⟩
  have hb₄ : v W.b₄ ≤ 1 := hval_le ⟨_, WeierstrassCurve.integralModel_b₄_eq ℤ_[p] W⟩
  have hb₆ : v W.b₆ ≤ 1 := hval_le ⟨_, WeierstrassCurve.integralModel_b₆_eq ℤ_[p] W⟩
  have hb₈ : v W.b₈ ≤ 1 := hval_le ⟨_, WeierstrassCurve.integralModel_b₈_eq ℤ_[p] W⟩
  have ha₂' : v (C • W).a₂ ≤ 1 := hval_le ⟨_, WeierstrassCurve.integralModel_a₂_eq ℤ_[p] (C • W)⟩
  have ha₆' : v (C • W).a₆ ≤ 1 := hval_le ⟨_, WeierstrassCurve.integralModel_a₆_eq ℤ_[p] (C • W)⟩
  have hb₆' : v (C • W).b₆ ≤ 1 := hval_le ⟨_, WeierstrassCurve.integralModel_b₆_eq ℤ_[p] (C • W)⟩
  have hb₈' : v (C • W).b₈ ≤ 1 := hval_le ⟨_, WeierstrassCurve.integralModel_b₈_eq ℤ_[p] (C • W)⟩
  have h2le : v (2 : ℚ_[p]) ≤ 1 := hval_le ⟨2, map_ofNat _ 2⟩
  have h3le : v (3 : ℚ_[p]) ≤ 1 := hval_le ⟨3, map_ofNat _ 3⟩
  -- Monic quartic identity for r: r^4 = b4 * r^2 + (2 * b6 + u^6 * b6') * r + (b8 - u^8 * b8')
  have hr_eq : C.r ^ 4 = W.b₄ * C.r ^ 2 + (2 * W.b₆ + (C.u : ℚ_[p]) ^ 6 * (C • W).b₆) * C.r +
      (W.b₈ - (C.u : ℚ_[p]) ^ 8 * (C • W).b₈) := by
    have hb6eq : (C.u : ℚ_[p]) ^ 6 * (C • W).b₆ = W.b₆ + 2 * C.r * W.b₄ + C.r ^ 2 * W.b₂ + 4 * C.r ^ 3 := by
      rw [WeierstrassCurve.variableChange_b₆, Units.val_inv_eq_inv_val]
      have hu0 : (C.u : ℚ_[p]) ≠ 0 := C.u.ne_zero
      field_simp [hu0]
    have hb8eq : (C.u : ℚ_[p]) ^ 8 * (C • W).b₈ =
        W.b₈ + 3 * C.r * W.b₆ + 3 * C.r ^ 2 * W.b₄ + C.r ^ 3 * W.b₂ + 3 * C.r ^ 4 := by
      rw [WeierstrassCurve.variableChange_b₈, Units.val_inv_eq_inv_val]
      have hu0 : (C.u : ℚ_[p]) ≠ 0 := C.u.ne_zero
      field_simp [hu0]
    rw [hb6eq, hb8eq]; ring
  have hr1 : v C.r ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hlt2 : v (W.b₄ * C.r ^ 2) < v C.r ^ 4 := by
      rw [map_mul, map_pow]
      calc v W.b₄ * v C.r ^ 2 ≤ 1 * v C.r ^ 2 := mul_le_mul_of_nonneg_right hb₄ zero_le
        _ = v C.r ^ 2 := one_mul _
        _ < v C.r ^ 4 := pow_lt_pow_right₀ hgt (by omega)
    have hlt1 : v ((2 * W.b₆ + (C.u : ℚ_[p]) ^ 6 * (C • W).b₆) * C.r) < v C.r ^ 4 := by
      rw [map_mul]
      have hc : v (2 * W.b₆ + (C.u : ℚ_[p]) ^ 6 * (C • W).b₆) ≤ 1 := by
        refine (v.map_add _ _).trans (max_le ?_ ?_)
        · rw [map_mul]; exact mul_le_one₀ h2le zero_le hb₆
        · rw [map_mul, map_pow, hu1, one_pow, one_mul]; exact hb₆'
      calc v (2 * W.b₆ + (C.u : ℚ_[p]) ^ 6 * (C • W).b₆) * v C.r
          ≤ 1 * v C.r := mul_le_mul_of_nonneg_right hc zero_le
        _ = v C.r ^ 1 := by simp
        _ < v C.r ^ 4 := pow_lt_pow_right₀ hgt (by omega)
    have hlt0 : v (W.b₈ - (C.u : ℚ_[p]) ^ 8 * (C • W).b₈) < v C.r ^ 4 := by
      have hc : v (W.b₈ - (C.u : ℚ_[p]) ^ 8 * (C • W).b₈) ≤ 1 := by
        refine (v.map_sub _ _).trans (max_le hb₈ ?_)
        rw [map_mul, map_pow, hu1, one_pow, one_mul]; exact hb₈'
      exact lt_of_le_of_lt hc (one_lt_pow₀ hgt (by norm_num))
    have hrhs : v (C.r ^ 4) < v C.r ^ 4 := by
      rw [hr_eq]
      exact lt_of_le_of_lt (v.map_add _ _)
        (max_lt (lt_of_le_of_lt (v.map_add _ _) (max_lt hlt2 hlt1)) hlt0)
    rw [map_pow] at hrhs
    exact lt_irrefl _ hrhs
  -- Monic quadratic identity for s: s^2 = -a1 * s + (a2 + 3 * r - u^2 * a2')
  have hs_eq : C.s ^ 2 = -W.a₁ * C.s + (W.a₂ + 3 * C.r - (C.u : ℚ_[p]) ^ 2 * (C • W).a₂) := by
    have ha2eq : (C.u : ℚ_[p]) ^ 2 * (C • W).a₂ = W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2 := by
      rw [WeierstrassCurve.variableChange_a₂, Units.val_inv_eq_inv_val]
      have hu0 : (C.u : ℚ_[p]) ≠ 0 := C.u.ne_zero
      field_simp [hu0]
    linear_combination ha2eq
  have hs1 : v C.s ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hlt1 : v (-W.a₁ * C.s) < v C.s ^ 2 := by
      rw [map_mul, Valuation.map_neg]
      calc v W.a₁ * v C.s ≤ 1 * v C.s := mul_le_mul_of_nonneg_right ha₁ zero_le
        _ = v C.s ^ 1 := by simp
        _ < v C.s ^ 2 := pow_lt_pow_right₀ hgt (by omega)
    have hlt0 : v (W.a₂ + 3 * C.r - (C.u : ℚ_[p]) ^ 2 * (C • W).a₂) < v C.s ^ 2 := by
      have hc : v (W.a₂ + 3 * C.r - (C.u : ℚ_[p]) ^ 2 * (C • W).a₂) ≤ 1 := by
        refine (v.map_sub _ _).trans (max_le ?_ ?_)
        · refine (v.map_add _ _).trans (max_le ha₂ ?_)
          rw [map_mul]; exact mul_le_one₀ h3le zero_le hr1
        · rw [map_mul, map_pow, hu1, one_pow, one_mul]; exact ha₂'
      exact lt_of_le_of_lt hc (one_lt_pow₀ hgt (by norm_num))
    have hrhs : v (C.s ^ 2) < v C.s ^ 2 := by
      rw [hs_eq]
      exact lt_of_le_of_lt (v.map_add _ _) (max_lt hlt1 hlt0)
    rw [map_pow] at hrhs
    exact lt_irrefl _ hrhs
  -- Monic quadratic identity for t: t^2 = -(a3 + r * a1) * t + (a6 + r * a4 + r^2 * a2 + r^3 - u^6 * a6')
  have ht_eq : C.t ^ 2 = -(W.a₃ + C.r * W.a₁) * C.t +
      (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - (C.u : ℚ_[p]) ^ 6 * (C • W).a₆) := by
    have ha6eq : (C.u : ℚ_[p]) ^ 6 * (C • W).a₆ =
        W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁ := by
      rw [WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val]
      have hu0 : (C.u : ℚ_[p]) ≠ 0 := C.u.ne_zero
      field_simp [hu0]
    linear_combination ha6eq
  have ht1 : v C.t ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hlt1 : v (-(W.a₃ + C.r * W.a₁) * C.t) < v C.t ^ 2 := by
      rw [map_mul, Valuation.map_neg]
      have hc : v (W.a₃ + C.r * W.a₁) ≤ 1 := by
        refine (v.map_add _ _).trans (max_le ha₃ ?_)
        rw [map_mul]; exact mul_le_one₀ hr1 zero_le ha₁
      calc v (W.a₃ + C.r * W.a₁) * v C.t ≤ 1 * v C.t := mul_le_mul_of_nonneg_right hc zero_le
        _ = v C.t ^ 1 := by simp
        _ < v C.t ^ 2 := pow_lt_pow_right₀ hgt (by omega)
    have hlt0 : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - (C.u : ℚ_[p]) ^ 6 * (C • W).a₆) <
        v C.t ^ 2 := by
      have hc : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - (C.u : ℚ_[p]) ^ 6 * (C • W).a₆) ≤ 1 := by
        refine (v.map_sub _ _).trans (max_le ?_ ?_)
        · refine (v.map_add _ _).trans (max_le ?_ ?_)
          · refine (v.map_add _ _).trans (max_le ?_ ?_)
            · refine (v.map_add _ _).trans (max_le ha₆ ?_)
              rw [map_mul]; exact mul_le_one₀ hr1 zero_le ha₄
            · rw [map_mul, map_pow]; exact mul_le_one₀ (pow_le_one₀ zero_le hr1) zero_le ha₂
          · rw [map_pow]; exact pow_le_one₀ zero_le hr1
        · rw [map_mul, map_pow, hu1, one_pow, one_mul]; exact ha₆'
      exact lt_of_le_of_lt hc (one_lt_pow₀ hgt (by norm_num))
    have hrhs : v (C.t ^ 2) < v C.t ^ 2 := by
      rw [ht_eq]
      exact lt_of_le_of_lt (v.map_add _ _) (max_lt hlt1 hlt0)
    rw [map_pow] at hrhs
    exact lt_irrefl _ hrhs
  have hc4_eq : v (C • W).c₄ = v W.c₄ := by
    rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, Units.val_inv_eq_inv_val,
      map_inv₀, hu1, inv_one, one_pow, one_mul]
  have hgood_iff : W.HasGoodReduction ℤ_[p] ↔ (C • W).HasGoodReduction ℤ_[p] := by
    dsimp only [v] at hΔ_eq
    simp only [WeierstrassCurve.hasGoodReduction_iff, hW, hCW, true_and, hΔ_eq]
  have hmult_iff : W.HasMultiplicativeReduction ℤ_[p] ↔ (C • W).HasMultiplicativeReduction ℤ_[p] := by
    dsimp only [v] at hΔ_eq hc4_eq
    simp only [WeierstrassCurve.hasMultiplicativeReduction_iff, hW, hCW, true_and, hΔ_eq, hc4_eq]
  have hadd_iff : W.HasAdditiveReduction ℤ_[p] ↔ (C • W).HasAdditiveReduction ℤ_[p] := by
    dsimp only [v] at hΔ_eq hc4_eq
    simp only [WeierstrassCurve.hasAdditiveReduction_iff, hW, hCW, true_and, hΔ_eq, hc4_eq]
  have hsplit_poly_iff :
      (Polynomial.map (algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p]))
        (Polynomial.C (W.integralModel ℤ_[p]).c₄ * Polynomial.X ^ 2 +
          Polynomial.C ((W.integralModel ℤ_[p]).a₁ * (W.integralModel ℤ_[p]).c₄) * Polynomial.X -
          Polynomial.C (54 * (W.integralModel ℤ_[p]).b₆ -
            3 * (W.integralModel ℤ_[p]).b₂ * (W.integralModel ℤ_[p]).b₄ +
            (W.integralModel ℤ_[p]).a₂ * (W.integralModel ℤ_[p]).c₄))).Splits ↔
      (Polynomial.map (algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p]))
        (Polynomial.C ((C • W).integralModel ℤ_[p]).c₄ * Polynomial.X ^ 2 +
          Polynomial.C (((C • W).integralModel ℤ_[p]).a₁ * ((C • W).integralModel ℤ_[p]).c₄) * Polynomial.X -
          Polynomial.C (54 * ((C • W).integralModel ℤ_[p]).b₆ -
            3 * ((C • W).integralModel ℤ_[p]).b₂ * ((C • W).integralModel ℤ_[p]).b₄ +
            ((C • W).integralModel ℤ_[p]).a₂ * ((C • W).integralModel ℤ_[p]).c₄))).Splits := by
    obtain ⟨uR, huR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := ℤ_[p]) (le_of_eq hu1)
    obtain ⟨sR, hsR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := ℤ_[p]) hs1
    let I := W.integralModel ℤ_[p]
    let I' := (C • W).integralModel ℤ_[p]
    let fI : Polynomial ℤ_[p] :=
      Polynomial.C I.c₄ * Polynomial.X ^ 2 + Polynomial.C (I.a₁ * I.c₄) * Polynomial.X -
        Polynomial.C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)
    let fI' : Polynomial ℤ_[p] :=
      Polynomial.C I'.c₄ * Polynomial.X ^ 2 + Polynomial.C (I'.a₁ * I'.c₄) * Polynomial.X -
        Polynomial.C (54 * I'.b₆ - 3 * I'.b₂ * I'.b₄ + I'.a₂ * I'.c₄)
    have hcomp_R : fI.comp (Polynomial.C uR * Polynomial.X + Polynomial.C sR) =
        Polynomial.C (uR ^ 6) * fI' := by
      have hinj : Function.Injective (Polynomial.mapRingHom (algebraMap ℤ_[p] ℚ_[p])) :=
        Polynomial.map_injective (algebraMap ℤ_[p] ℚ_[p]) (IsFractionRing.injective ℤ_[p] ℚ_[p])
      apply hinj
      have hfI_map : Polynomial.map (algebraMap ℤ_[p] ℚ_[p]) fI =
          Polynomial.C W.c₄ * Polynomial.X ^ 2 + Polynomial.C (W.a₁ * W.c₄) * Polynomial.X -
            Polynomial.C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄) := by
        dsimp only [fI, I]
        rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
          Polynomial.map_pow, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
          Polynomial.map_X]
        simp only [map_sub, map_add, map_mul, map_ofNat,
          WeierstrassCurve.integralModel_a₁_eq, WeierstrassCurve.integralModel_a₂_eq,
          WeierstrassCurve.integralModel_b₂_eq, WeierstrassCurve.integralModel_b₄_eq,
          WeierstrassCurve.integralModel_b₆_eq, WeierstrassCurve.integralModel_c₄_eq]
      have hfI'_map : Polynomial.map (algebraMap ℤ_[p] ℚ_[p]) fI' =
          Polynomial.C (C • W).c₄ * Polynomial.X ^ 2 +
            Polynomial.C ((C • W).a₁ * (C • W).c₄) * Polynomial.X -
            Polynomial.C (54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ +
              (C • W).a₂ * (C • W).c₄) := by
        dsimp only [fI', I']
        rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
          Polynomial.map_pow, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
          Polynomial.map_X]
        simp only [map_sub, map_add, map_mul, map_ofNat,
          WeierstrassCurve.integralModel_a₁_eq, WeierstrassCurve.integralModel_a₂_eq,
          WeierstrassCurve.integralModel_b₂_eq, WeierstrassCurve.integralModel_b₄_eq,
          WeierstrassCurve.integralModel_b₆_eq, WeierstrassCurve.integralModel_c₄_eq]
      simp only [Polynomial.coe_mapRingHom]
      rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X, map_pow,
        huR, hsR, hfI_map, hfI'_map]
      -- Compare coefficients 0, 1, 2, >=3 directly in ℚ_[p]
      have hLHS : (Polynomial.C W.c₄ * Polynomial.X ^ 2 + Polynomial.C (W.a₁ * W.c₄) * Polynomial.X -
            Polynomial.C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).comp
            (Polynomial.C (C.u : ℚ_[p]) * Polynomial.X + Polynomial.C C.s) =
          Polynomial.C (W.c₄ * (C.u : ℚ_[p]) ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C ((2 * C.s + W.a₁) * W.c₄ * (C.u : ℚ_[p])) * Polynomial.X +
          Polynomial.C (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
            (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
        rw [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp,
          Polynomial.pow_comp, Polynomial.C_comp, Polynomial.C_comp, Polynomial.C_comp,
          Polynomial.X_comp]
        simp only [Polynomial.C_mul, Polynomial.C_add, Polynomial.C_sub, Polynomial.C_pow,
          Polynomial.C_ofNat]
        ring
      have hRHS : Polynomial.C ((C.u : ℚ_[p]) ^ 6) *
            (Polynomial.C (C • W).c₄ * Polynomial.X ^ 2 +
              Polynomial.C ((C • W).a₁ * (C • W).c₄) * Polynomial.X -
              Polynomial.C (54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ +
                (C • W).a₂ * (C • W).c₄)) =
          Polynomial.C ((C.u : ℚ_[p]) ^ 6 * (C • W).c₄) * Polynomial.X ^ 2 +
          Polynomial.C ((C.u : ℚ_[p]) ^ 6 * ((C • W).a₁ * (C • W).c₄)) * Polynomial.X +
          Polynomial.C (-(C.u : ℚ_[p]) ^ 6 *
            (54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄)) := by
        simp only [Polynomial.C_mul, Polynomial.C_neg]
        ring
      rw [hLHS, hRHS]
      have hu0 : (C.u : ℚ_[p]) ≠ 0 := C.u.ne_zero
      have h2eq : W.c₄ * (C.u : ℚ_[p]) ^ 2 = (C.u : ℚ_[p]) ^ 6 * (C • W).c₄ := by
        rw [WeierstrassCurve.variableChange_c₄, Units.val_inv_eq_inv_val]; field_simp [hu0]
      have h1eq : (2 * C.s + W.a₁) * W.c₄ * (C.u : ℚ_[p]) =
          (C.u : ℚ_[p]) ^ 6 * ((C • W).a₁ * (C • W).c₄) := by
        rw [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_c₄,
          Units.val_inv_eq_inv_val]
        field_simp [hu0]; ring
      have h0eq : W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
            (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄) =
          -(C.u : ℚ_[p]) ^ 6 *
            (54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄) := by
        rw [WeierstrassCurve.variableChange_b₆, WeierstrassCurve.variableChange_b₂,
          WeierstrassCurve.variableChange_b₄, WeierstrassCurve.variableChange_a₂,
          WeierstrassCurve.variableChange_c₄, Units.val_inv_eq_inv_val]
        simp only [WeierstrassCurve.c₄]
        field_simp [hu0]; ring
      rw [h2eq, h1eq, h0eq]
    have hmap := congrArg (Polynomial.map (algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p]))) hcomp_R
    rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X, map_pow] at hmap
    have hu_bar : algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p]) uR ≠ 0 := by
      change IsLocalRing.residue ℤ_[p] uR ≠ 0
      rw [ne_eq, IsLocalRing.residue_eq_zero_iff]
      intro hmem
      have hlt : v (algebraMap ℤ_[p] ℚ_[p] uR) < 1 :=
        (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem _ _).mpr hmem
      rw [huR] at hlt
      exact (ne_of_lt hlt) hu1
    have hu6_bar : (algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p]) uR) ^ 6 ≠ 0 :=
      pow_ne_zero 6 hu_bar
    change (Polynomial.map (algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p])) fI).Splits ↔
      (Polynomial.map (algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p])) fI').Splits
    constructor
    · intro hsp
      have hsp' := splits_comp_linear (s := algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p]) sR)
        hu_bar hsp
      rw [hmap] at hsp'
      have hinv := hsp'.C_mul ((algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p]) uR) ^ 6)⁻¹
      rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hu6_bar, Polynomial.C_1, one_mul] at hinv
      exact hinv
    · intro hsp'
      apply splits_of_comp_linear (u := algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p]) uR)
        (s := algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p]) sR) hu_bar
      rw [hmap]
      exact hsp'.C_mul _
  have hsplit_iff : W.HasSplitMultiplicativeReduction ℤ_[p] ↔
      (C • W).HasSplitMultiplicativeReduction ℤ_[p] := by
    rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff,
      WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
    constructor
    · rintro ⟨hm, hsp⟩
      exact ⟨hmult_iff.mp hm, hsplit_poly_iff.mp hsp⟩
    · rintro ⟨hm, hsp⟩
      exact ⟨hmult_iff.mpr hm, hsplit_poly_iff.mpr hsp⟩
  exact ⟨hu1, hr1, hs1, ht1, hgood_iff, hmult_iff, hsplit_iff, hadd_iff⟩

private lemma localPolynomial_of_good (p : ℕ) [hp : Fact p.Prime]
    (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic] (hgood : W.HasGoodReduction ℤ_[p]) :
    W.localPolynomial ℤ_[p] =
      1 - Polynomial.C ((p : ℤ) + 1 -
            (Nat.card ((W.minimal ℤ_[p]).reduction ℤ_[p]).toAffine.Point : ℤ)) * Polynomial.X +
        Polynomial.C (p : ℤ) * Polynomial.X ^ 2 := by
  have : W.IsMinimal ℤ_[p] := hgood.toIsMinimal
  have : ((W.exists_isMinimal ℤ_[p]).choose • W).IsMinimal ℤ_[p] :=
    (W.exists_isMinimal ℤ_[p]).choose_spec
  have hmin_good : (W.minimal ℤ_[p]).HasGoodReduction ℤ_[p] :=
    (silverman_minimal_change p W (W.exists_isMinimal ℤ_[p]).choose).2.2.2.2.1.mp hgood
  have hcard : Nat.card (IsLocalRing.ResidueField ℤ_[p]) = p := by
    rw [Nat.card_congr (PadicInt.residueField (p := p)).toEquiv, Nat.card_zmod]
  simp only [WeierstrassCurve.localPolynomial, if_pos hmin_good, hcard]

private lemma localPolynomial_of_split_mult (p : ℕ) [Fact p.Prime]
    (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic] (hsplit : W.HasSplitMultiplicativeReduction ℤ_[p]) :
    W.localPolynomial ℤ_[p] = 1 - Polynomial.X := by
  have : W.IsMinimal ℤ_[p] := hsplit.toIsMinimal
  have : ((W.exists_isMinimal ℤ_[p]).choose • W).IsMinimal ℤ_[p] :=
    (W.exists_isMinimal ℤ_[p]).choose_spec
  have hmin_split : (W.minimal ℤ_[p]).HasSplitMultiplicativeReduction ℤ_[p] :=
    (silverman_minimal_change p W (W.exists_isMinimal ℤ_[p]).choose).2.2.2.2.2.2.1.mp hsplit
  have hmin_not_good : ¬ (W.minimal ℤ_[p]).HasGoodReduction ℤ_[p] :=
    hmin_split.toHasMultiplicativeReduction.not_hasGoodReduction
  simp only [WeierstrassCurve.localPolynomial, if_neg hmin_not_good, if_pos hmin_split]

private lemma localPolynomial_of_nonsplit_mult (p : ℕ) [Fact p.Prime]
    (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic]
    (hmult : W.HasMultiplicativeReduction ℤ_[p])
    (hnsplit : ¬ W.HasSplitMultiplicativeReduction ℤ_[p]) :
    W.localPolynomial ℤ_[p] = 1 + Polynomial.X := by
  have : W.IsMinimal ℤ_[p] := hmult.toIsMinimal
  have : ((W.exists_isMinimal ℤ_[p]).choose • W).IsMinimal ℤ_[p] :=
    (W.exists_isMinimal ℤ_[p]).choose_spec
  have hinv := silverman_minimal_change p W (W.exists_isMinimal ℤ_[p]).choose
  have hmin_mult : (W.minimal ℤ_[p]).HasMultiplicativeReduction ℤ_[p] := hinv.2.2.2.2.2.1.mp hmult
  have hmin_not_good : ¬ (W.minimal ℤ_[p]).HasGoodReduction ℤ_[p] := hmin_mult.not_hasGoodReduction
  have hmin_nsplit : ¬ (W.minimal ℤ_[p]).HasSplitMultiplicativeReduction ℤ_[p] :=
    fun h => hnsplit (hinv.2.2.2.2.2.2.1.mpr h)
  simp only [WeierstrassCurve.localPolynomial, if_neg hmin_not_good, if_neg hmin_nsplit,
    if_pos hmin_mult]

private lemma localPolynomial_of_additive (p : ℕ) [Fact p.Prime]
    (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic] (hadd : W.HasAdditiveReduction ℤ_[p]) :
    W.localPolynomial ℤ_[p] = 1 := by
  have : W.IsMinimal ℤ_[p] := hadd.toIsMinimal
  have : ((W.exists_isMinimal ℤ_[p]).choose • W).IsMinimal ℤ_[p] :=
    (W.exists_isMinimal ℤ_[p]).choose_spec
  have hmin_add : (W.minimal ℤ_[p]).HasAdditiveReduction ℤ_[p] :=
    (silverman_minimal_change p W (W.exists_isMinimal ℤ_[p]).choose).2.2.2.2.2.2.2.mp hadd
  have hmin_not_good : ¬ (W.minimal ℤ_[p]).HasGoodReduction ℤ_[p] := hmin_add.not_hasGoodReduction
  have hmin_not_mult : ¬ (W.minimal ℤ_[p]).HasMultiplicativeReduction ℤ_[p] :=
    hmin_add.not_hasMultiplicativeReduction
  have hmin_not_split : ¬ (W.minimal ℤ_[p]).HasSplitMultiplicativeReduction ℤ_[p] :=
    fun h => hmin_not_mult h.toHasMultiplicativeReduction
  simp only [WeierstrassCurve.localPolynomial, if_neg hmin_not_good, if_neg hmin_not_split,
    if_neg hmin_not_mult]

private lemma splits_over_residue_iff_zmod (p : ℕ) [Fact p.Prime] (f : Polynomial ℤ_[p]) :
    (Polynomial.map (algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p])) f).Splits ↔
      (Polynomial.map (PadicInt.toZMod (p := p)) f).Splits := by
  let e := PadicInt.residueField (p := p)
  have hcomp : (e : IsLocalRing.ResidueField ℤ_[p] →+* ZMod p).comp
      (algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p])) = PadicInt.toZMod := by
    ext x
    change e (IsLocalRing.residue ℤ_[p] x) = PadicInt.toZMod x
    rfl
  constructor
  · intro h
    have h1 := h.map (e : IsLocalRing.ResidueField ℤ_[p] →+* ZMod p)
    rw [Polynomial.map_map, hcomp] at h1
    exact h1
  · intro h
    have h1 := h.map (e.symm : ZMod p →+* IsLocalRing.ResidueField ℤ_[p])
    rw [Polynomial.map_map] at h1
    have hcomp2 : (e.symm : ZMod p →+* IsLocalRing.ResidueField ℤ_[p]).comp PadicInt.toZMod =
        algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p]) := by
      ext x
      rw [RingHom.comp_apply, ← hcomp, RingHom.comp_apply]
      change e.symm (e _) = _
      exact e.symm_apply_apply _
    rwa [hcomp2] at h1

private lemma int_curve_isIntegral (p : ℕ) [Fact p.Prime] (a₁ a₂ a₃ a₄ a₆ : ℤ) :
    (⟨(a₁ : ℚ_[p]), (a₂ : ℚ_[p]), (a₃ : ℚ_[p]), (a₄ : ℚ_[p]), (a₆ : ℚ_[p])⟩ :
      WeierstrassCurve ℚ_[p]).IsIntegral ℤ_[p] :=
  WeierstrassCurve.isIntegral_of_exists_lift ℤ_[p]
    ⟨a₁, by simp⟩ ⟨a₂, by simp⟩ ⟨a₃, by simp⟩ ⟨a₄, by simp⟩ ⟨a₆, by simp⟩

private lemma integralModel_eq_of_isIntegral (p : ℕ) [Fact p.Prime]
    (W_int : WeierstrassCurve ℤ_[p]) (W : WeierstrassCurve ℚ_[p]) [W.IsIntegral ℤ_[p]]
    (h : W = W_int⁄ℚ_[p]) :
    W.integralModel ℤ_[p] = W_int := by
  have hinj := IsFractionRing.injective ℤ_[p] ℚ_[p]
  ext
  · exact hinj (by rw [WeierstrassCurve.integralModel_a₁_eq, h]; simp [WeierstrassCurve.baseChange])
  · exact hinj (by rw [WeierstrassCurve.integralModel_a₂_eq, h]; simp [WeierstrassCurve.baseChange])
  · exact hinj (by rw [WeierstrassCurve.integralModel_a₃_eq, h]; simp [WeierstrassCurve.baseChange])
  · exact hinj (by rw [WeierstrassCurve.integralModel_a₄_eq, h]; simp [WeierstrassCurve.baseChange])
  · exact hinj (by rw [WeierstrassCurve.integralModel_a₆_eq, h]; simp [WeierstrassCurve.baseChange])

private lemma goodCurve_props (p : ℕ) [hp : Fact p.Prime] :
    (goodCurve p).HasGoodReduction ℤ_[p] ∧
    (goodCurve p).localPolynomial ℤ_[p] =
      1 - Polynomial.C ((p : ℤ) + 1 -
            (Nat.card (((goodCurve p).minimal ℤ_[p]).reduction ℤ_[p]).toAffine.Point : ℤ)) *
          Polynomial.X +
        Polynomial.C (p : ℤ) * Polynomial.X ^ 2 := by
  have hvalΔ : IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (goodCurve p).Δ = 1 := by
    by_cases hp3 : p = 3
    · subst hp3
      have hΔ : (goodCurve 3).Δ = ((64 : ℤ) : ℚ_[3]) := by
        simp [goodCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
      rw [hΔ]; apply padic_val_int_eq_one_of_not_dvd 3; omega
    · have hΔ : (goodCurve p).Δ = ((-27 : ℤ) : ℚ_[p]) := by
        simp [goodCurve, hp3, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      rw [hΔ]; apply padic_val_int_eq_one_of_not_dvd p
      intro hdvd
      have hdvd' : p ∣ 27 := by
        have := Int.natCast_dvd.mp (dvd_neg.mp hdvd)
        simpa using this
      have hp_dvd_3 : p ∣ 3 := hp.out.dvd_of_dvd_pow (show p ∣ 3 ^ 3 by simpa using hdvd')
      have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hp_dvd_3
      have hge := hp.out.two_le
      interval_cases p <;> omega
  haveI hInt : (goodCurve p).IsIntegral ℤ_[p] := by
    by_cases hp3 : p = 3
    · simpa [goodCurve, hp3] using int_curve_isIntegral p 0 0 0 (-1) 0
    · simpa [goodCurve, hp3] using int_curve_isIntegral p 0 0 1 0 0
  haveI hMin : (goodCurve p).IsMinimal ℤ_[p] :=
    isMinimal_of_val_Δ_gt_exp_neg_twelve p (goodCurve p) (by rw [hvalΔ]; exact WithZero.exp_lt_exp.mpr (by omega))
  have hgood : (goodCurve p).HasGoodReduction ℤ_[p] := ⟨hvalΔ⟩
  haveI hEll : (goodCurve p).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    intro h0; rw [h0, map_zero] at hvalΔ; exact zero_ne_one hvalΔ
  exact ⟨hgood, localPolynomial_of_good p (goodCurve p) hgood⟩

private lemma nonsplitCurve_props (p : ℕ) [hp : Fact p.Prime] :
    ∃ a₂ : ℤ,
      (nonsplitCurve p a₂).HasMultiplicativeReduction ℤ_[p] ∧
      ¬ (nonsplitCurve p a₂).HasSplitMultiplicativeReduction ℤ_[p] ∧
      (nonsplitCurve p a₂).localPolynomial ℤ_[p] = 1 + Polynomial.X := by
  -- Find a2 : Z such that (1 + 4*a2 : ZMod p) != 0 and X^2 + X - a2 has no root in ZMod p
  have hex : ∃ a₂ : ℤ, ¬ (p : ℤ) ∣ (1 + 4 * a₂) ∧
      ∀ x : ZMod p, x ^ 2 + x - (a₂ : ZMod p) ≠ 0 := by
    by_cases hp2 : p = 2
    · subst hp2
      refine ⟨1, by omega, fun x => ?_⟩
      fin_cases x <;> decide +revert
    · have hne2 : (2 : ZMod p) ≠ 0 := by
        intro h
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
        have hle := Nat.le_of_dvd two_pos hdvd
        have hge := hp.out.two_le
        omega
      have hnsurj : ¬ Function.Surjective (fun x : ZMod p => x ^ 2) := by
        intro hsurj
        have hinj : Function.Injective (fun x : ZMod p => x ^ 2) :=
          Finite.injective_iff_surjective.mpr hsurj
        have h1eq : (1 : ZMod p) = -1 := hinj (by ring)
        have h20 : (2 : ZMod p) = 0 := by linear_combination h1eq
        exact hne2 h20
      rw [Function.Surjective] at hnsurj
      push_neg at hnsurj
      obtain ⟨u, hu⟩ := hnsurj
      have hu0 : u ≠ 0 := by intro h0; exact hu 0 (by simp [h0])
      have h4ne : (4 : ZMod p) ≠ 0 := by
        rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero hne2 hne2
      let a₂m : ZMod p := (u - 1) * (4 : ZMod p)⁻¹
      refine ⟨(a₂m.val : ℤ), ?_, ?_⟩
      · intro hdvd
        have h0 : ((1 + 4 * (a₂m.val : ℤ) : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
        push_cast at h0
        rw [ZMod.natCast_zmod_val] at h0
        have h1 : (1 : ZMod p) + 4 * a₂m = u := by
          simp only [a₂m]; rw [mul_comm (u - 1), ← mul_assoc, mul_inv_cancel₀ h4ne, one_mul]; ring
        rw [h1] at h0
        exact hu0 h0
      · intro x hx
        have h1 : (1 : ZMod p) + 4 * ((a₂m.val : ℤ) : ZMod p) = u := by
          push_cast; rw [ZMod.natCast_zmod_val]
          simp only [a₂m]; rw [mul_comm (u - 1), ← mul_assoc, mul_inv_cancel₀ h4ne, one_mul]; ring
        have hsq : (2 * x + 1) ^ 2 = u := by linear_combination 4 * hx + h1
        exact hu (2 * x + 1) hsq
  obtain ⟨a₂, hnd, hnoroot⟩ := hex
  refine ⟨a₂, ?_⟩
  let W := nonsplitCurve p a₂
  let W_int : WeierstrassCurve ℤ_[p] := ⟨1, (a₂ : ℤ_[p]), 0, (p : ℤ_[p]), 0⟩
  have hW_eq : W = W_int⁄ℚ_[p] := by
    ext <;> simp [W, W_int, nonsplitCurve, WeierstrassCurve.baseChange]
  haveI hInt : W.IsIntegral ℤ_[p] := ⟨⟨W_int, hW_eq⟩⟩
  let v := IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
  have hc4_formula : W.c₄ = (((1 + 4 * a₂) ^ 2 - 48 * (p : ℤ) : ℤ) : ℚ_[p]) := by
    simp [W, nonsplitCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    push_cast; ring
  have hΔ_formula : W.Δ = (p : ℚ_[p]) ^ 2 * (((1 + 4 * a₂) ^ 2 - 64 * (p : ℤ) : ℤ) : ℚ_[p]) := by
    simp [W, nonsplitCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    push_cast; ring
  have hnd_sq : ¬ (p : ℤ) ∣ (1 + 4 * a₂) ^ 2 := by
    intro h
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    exact hnd (hpz.dvd_of_dvd_pow h)
  have hc4_val : v W.c₄ = 1 := by
    rw [hc4_formula]
    apply padic_val_int_eq_one_of_not_dvd p
    intro h
    have h48 : (p : ℤ) ∣ 48 * (p : ℤ) := dvd_mul_left _ _
    have := dvd_add h h48
    simp only [sub_add_cancel] at this
    exact hnd_sq this
  have hΔ_unit_val : v (((1 + 4 * a₂) ^ 2 - 64 * (p : ℤ) : ℤ) : ℚ_[p]) = 1 := by
    apply padic_val_int_eq_one_of_not_dvd p
    intro h
    have h64 : (p : ℤ) ∣ 64 * (p : ℤ) := dvd_mul_left _ _
    have := dvd_add h h64
    simp only [sub_add_cancel] at this
    exact hnd_sq this
  have hΔ_val : v W.Δ = WithZero.exp (-2 : ℤ) := by
    rw [hΔ_formula, map_mul, map_pow, padic_val_p p, hΔ_unit_val, mul_one,
      ← WithZero.exp_nsmul]
    norm_num
  haveI hMin : W.IsMinimal ℤ_[p] :=
    isMinimal_of_val_Δ_gt_exp_neg_twelve p W (by rw [hΔ_val]; exact WithZero.exp_lt_exp.mpr (by omega))
  haveI hEll : W.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    intro h0; rw [h0, map_zero] at hΔ_val; exact WithZero.exp_ne_zero hΔ_val.symm
  have hmult : W.HasMultiplicativeReduction ℤ_[p] :=
    ⟨by rw [hΔ_val]; exact WithZero.exp_lt_exp.mpr (by omega), hc4_val⟩
  have hnsplit : ¬ W.HasSplitMultiplicativeReduction ℤ_[p] := by
    rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
    rintro ⟨_, hsp⟩
    rw [integralModel_eq_of_isIntegral p W_int W hW_eq, splits_over_residue_iff_zmod] at hsp
    have hpoly : Polynomial.map (PadicInt.toZMod (p := p))
        (Polynomial.C W_int.c₄ * Polynomial.X ^ 2 +
          Polynomial.C (W_int.a₁ * W_int.c₄) * Polynomial.X -
          Polynomial.C (54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄)) =
        Polynomial.C ((1 + 4 * (a₂ : ZMod p)) ^ 2) *
          (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C (a₂ : ZMod p)) := by
      have hpz : PadicInt.toZMod (p := p) (p : ℤ_[p]) = 0 := by simp
      have hc4_z : PadicInt.toZMod (p := p) W_int.c₄ = (1 + 4 * (a₂ : ZMod p)) ^ 2 := by
        simp [W_int, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, hpz, map_ofNat]
      have hb6_z : PadicInt.toZMod (p := p) W_int.b₆ = 0 := by
        simp [W_int, WeierstrassCurve.b₆]
      have hb4_z : PadicInt.toZMod (p := p) W_int.b₄ = 0 := by
        simp [W_int, WeierstrassCurve.b₄, hpz]
      rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X]
      simp only [map_sub, map_add, map_mul, map_ofNat, hc4_z, hb6_z, hb4_z,
        show W_int.a₁ = 1 from rfl, show W_int.a₂ = (a₂ : ℤ_[p]) from rfl, map_one,
        map_intCast, mul_zero, zero_sub, zero_add, one_mul, sub_zero, Polynomial.C_mul]
      ring
    rw [hpoly] at hsp
    have hu0 : (1 + 4 * (a₂ : ZMod p)) ^ 2 ≠ 0 := by
      apply pow_ne_zero 2
      intro h0
      apply hnd
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using h0
    have hsp' : (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C (a₂ : ZMod p)).Splits := by
      have h1 := hsp.C_mul ((1 + 4 * (a₂ : ZMod p)) ^ 2)⁻¹
      rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hu0, Polynomial.C_1, one_mul] at h1
      exact h1
    have hdeg2 : (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C (a₂ : ZMod p)).natDegree = 2 := by
      have heq : Polynomial.X ^ 2 + Polynomial.X - Polynomial.C (a₂ : ZMod p) =
          Polynomial.X ^ 2 + (Polynomial.X - Polynomial.C (a₂ : ZMod p)) := by ring
      rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · rw [Polynomial.natDegree_X_pow]
        calc (Polynomial.X - Polynomial.C (a₂ : ZMod p)).natDegree
            ≤ max Polynomial.X.natDegree (Polynomial.C (a₂ : ZMod p)).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ ≤ max 1 0 := max_le (by simp) (by simp)
          _ < 2 := by norm_num
    exact not_splits_of_natDegree_two_no_root hdeg2 (fun x => by simpa using hnoroot x) hsp'
  exact ⟨hmult, hnsplit, localPolynomial_of_nonsplit_mult p W hmult hnsplit⟩

private lemma zmod2_4 : (4 : ZMod (2 ^ 1)) = 0 := by decide
private lemma zmod2_24 : (24 : ZMod (2 ^ 1)) = 0 := by decide
private lemma zmod2_ne_zero : ∀ z : ZMod (2 ^ 1), z ≠ 0 → z = 1 := by decide
private lemma zmod4_sq_one : ∀ z : ZMod (2 ^ 2),
    ZMod.castHom (pow_dvd_pow 2 (by omega : 1 ≤ 2)) (ZMod (2 ^ 1)) z = 1 → z ^ 2 = 1 := by decide
private lemma zmod4_pow6_one : ∀ z : ZMod (2 ^ 2),
    ZMod.castHom (pow_dvd_pow 2 (by omega : 1 ≤ 2)) (ZMod (2 ^ 1)) z ≠ 0 → z ^ 6 = 1 := by decide

private lemma addPotMultCurve_props (p : ℕ) [hp : Fact p.Prime] :
    (addPotMultCurve p).HasAdditiveReduction ℤ_[p] ∧
    (addPotMultCurve p).localPolynomial ℤ_[p] = 1 ∧
    1 < IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (addPotMultCurve p).j := by
  let v := IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
  by_cases hp2 : p = 2
  · subst hp2
    let W := addPotMultCurve 2
    let W_int : WeierstrassCurve ℤ_[2] := ⟨0, -1, 0, -128, 128⟩
    have hW_eq : W = W_int⁄ℚ_[2] := by
      ext <;> simp only [W, W_int, addPotMultCurve, ↓reduceIte, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, map_zero, map_neg, map_one, map_ofNat]
    have hInt : W.IsIntegral ℤ_[2] := ⟨⟨W_int, hW_eq⟩⟩
    have hv2 : v (2 : ℚ_[2]) = WithZero.exp (-1 : ℤ) := by
      simpa using padic_val_p 2
    have hc4 : W.c₄ = (2 : ℚ_[2]) ^ 4 * ((385 : ℤ) : ℚ_[2]) := by
      simp [W, addPotMultCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      norm_num
    have hc6 : W.c₆ = (2 : ℚ_[2]) ^ 6 * ((-1151 : ℤ) : ℚ_[2]) := by
      simp [W, addPotMultCurve, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆]
      norm_num
    have hΔ : W.Δ = (2 : ℚ_[2]) ^ 13 * ((16129 : ℤ) : ℚ_[2]) := by
      simp [W, addPotMultCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      norm_num
    have hvc4 : v W.c₄ = WithZero.exp (-4 : ℤ) := by
      rw [hc4, map_mul, map_pow, hv2,
        padic_val_int_eq_one_of_not_dvd 2 (by omega : ¬ (2 : ℤ) ∣ 385), mul_one,
        ← WithZero.exp_nsmul]
      norm_num
    have hvΔ : v W.Δ = WithZero.exp (-13 : ℤ) := by
      rw [hΔ, map_mul, map_pow, hv2,
        padic_val_int_eq_one_of_not_dvd 2 (by omega : ¬ (2 : ℤ) ∣ 16129), mul_one,
        ← WithZero.exp_nsmul]
      norm_num
    -- Prove IsMinimal ℤ_[2] W via the 2-adic mod-4 obstruction on c6' = u^(-6) c6
    have hMin : W.IsMinimal ℤ_[2] := by
      refine ⟨⟨by simpa only [one_smul] using hInt, fun C hC _ => ?_⟩⟩
      have : (C • W).IsIntegral ℤ_[2] := hC
      have : ((1 : WeierstrassCurve.VariableChange ℚ_[2]) • W).IsIntegral ℤ_[2] := by
        simpa only [one_smul] using hInt
      change (WeierstrassCurve.valuation_Δ_aux ℤ_[2] (C • W) : ℤᵐ⁰) ≤
        (WeierstrassCurve.valuation_Δ_aux ℤ_[2] ((1 : WeierstrassCurve.VariableChange ℚ_[2]) • W) : ℤᵐ⁰)
      rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral, one_smul]
      change v (C • W).Δ ≤ v W.Δ
      by_contra hlt; push Not at hlt
      rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val,
        map_inv₀] at hlt
      have hu_lt : v (C.u : ℚ_[2]) < 1 := by
        by_contra hge; push Not at hge
        have hle : (v (C.u : ℚ_[2]))⁻¹ ^ 12 * v W.Δ ≤ 1 * v W.Δ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hge)) zero_le
        rw [one_mul] at hle; exact not_lt_of_ge hle hlt
      have hu_le : v (C.u : ℚ_[2]) ≤ WithZero.exp (-1 : ℤ) :=
        padic_val_le_exp_neg_one_of_lt_one 2 hu_lt
      have hu_eq : v (C.u : ℚ_[2]) = WithZero.exp (-1 : ℤ) := by
        by_contra hne
        have hu_lt1 : v (C.u : ℚ_[2]) < WithZero.exp (-1 : ℤ) := lt_of_le_of_ne hu_le hne
        have hu_le2 : v (C.u : ℚ_[2]) ≤ WithZero.exp (-2 : ℤ) := by
          have hu0 : v (C.u : ℚ_[2]) ≠ 0 := by simp [v]
          obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp hu0
          have ha' : v (C.u : ℚ_[2]) = WithZero.exp (Multiplicative.toAdd a) := by
            rw [← ha, WithZero.exp, ofAdd_toAdd]
          rw [ha'] at hu_lt1 ⊢
          have : Multiplicative.toAdd a < -1 := WithZero.exp_lt_exp.mp hu_lt1
          exact WithZero.exp_le_exp.mpr (by omega)
        have hinv_ge : WithZero.exp (2 : ℤ) ≤ (v (C.u : ℚ_[2]))⁻¹ := by
          rw [show WithZero.exp (2 : ℤ) = (WithZero.exp (-2 : ℤ))⁻¹ by
            rw [← WithZero.exp_neg]; norm_num]
          exact inv_anti₀ (zero_lt_iff.mpr (by simp [v])) hu_le2
        have hpow_ge : WithZero.exp (24 : ℤ) ≤ (v (C.u : ℚ_[2]))⁻¹ ^ 12 := by
          rw [show WithZero.exp (24 : ℤ) = WithZero.exp (2 : ℤ) ^ 12 by
            rw [← WithZero.exp_nsmul]; norm_num]
          exact pow_le_pow_left₀ zero_le hinv_ge 12
        obtain ⟨r, hr⟩ := WeierstrassCurve.Δ_integral_of_isIntegral ℤ_[2] (C • W)
        have hle1 : v (C • W).Δ ≤ 1 := by
          rw [← hr]; exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ r
        rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val,
          map_inv₀, hvΔ] at hle1
        have hgt1 : (1 : ℤᵐ⁰) < (v (C.u : ℚ_[2]))⁻¹ ^ 12 * WithZero.exp (-13 : ℤ) := by
          calc (1 : ℤᵐ⁰) < WithZero.exp (11 : ℤ) := WithZero.exp_lt_exp.mpr (by omega)
            _ = WithZero.exp (24 : ℤ) * WithZero.exp (-13 : ℤ) := by
                rw [← WithZero.exp_add]; norm_num
            _ ≤ (v (C.u : ℚ_[2]))⁻¹ ^ 12 * WithZero.exp (-13 : ℤ) :=
                mul_le_mul_of_nonneg_right hpow_ge zero_le
        exact not_lt_of_ge hle1 hgt1
      -- So C.u = 2 * w with w a unit in Z_[2]
      have hw_val : v ((C.u : ℚ_[2]) / 2) = 1 := by
        rw [map_div₀, hu_eq, hv2, div_self (WithZero.exp_ne_zero)]
      obtain ⟨wR, hwR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := ℤ_[2]) (le_of_eq hw_val)
      have hw_eq : (C.u : ℚ_[2]) = algebraMap ℤ_[2] ℚ_[2] (2 * wR) := by
        rw [map_mul, map_ofNat, hwR]; ring
      -- For the integral model I' = (C • W).integralModel Z_[2], c4' is a unit, so a1' is odd, so c6' = 3 mod 4
      let I' := (C • W).integralModel ℤ_[2]
      have hc4'_val : v (C • W).c₄ = 1 := by
        rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, Units.val_inv_eq_inv_val,
          map_inv₀, hu_eq, hvc4, ← WithZero.exp_neg, ← WithZero.exp_nsmul, ← WithZero.exp_add]
        norm_num
      have hI'c4_not_mem : I'.c₄ ∉ IsLocalRing.maximalIdeal ℤ_[2] := by
        change I'.c₄ ∉ (IsDiscreteValuationRing.maximalIdeal ℤ_[2]).asIdeal
        rw [← IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := ℚ_[2])
          (v := IsDiscreteValuationRing.maximalIdeal ℤ_[2]),
          WeierstrassCurve.integralModel_c₄_eq]
        exact hc4'_val
      have hker1 : ∀ x : ℤ_[2], PadicInt.toZModPow (p := 2) 1 x = 0 ↔ x ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
        intro x
        rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p]
      have ha1'_mod1 : PadicInt.toZModPow (p := 2) 1 I'.a₁ = 1 := by
        have h1 : PadicInt.toZModPow (p := 2) 1 I'.c₄ ≠ 0 := by
          intro h0; exact hI'c4_not_mem ((hker1 _).mp h0)
        have h2 : PadicInt.toZModPow (p := 2) 1 I'.c₄ = (PadicInt.toZModPow (p := 2) 1 I'.a₁) ^ 4 := by
          simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, map_sub,
            map_add, map_mul, map_pow, map_ofNat]
          rw [zmod2_4, zmod2_24]; ring
        rw [h2] at h1
        have ha1ne : PadicInt.toZModPow (p := 2) 1 I'.a₁ ≠ 0 := fun h0 => h1 (by simp [h0])
        exact zmod2_ne_zero _ ha1ne
      -- Compute c6' mod 4 via PadicInt.toZModPow 2 : Z_[2] ->+* ZMod (2^2)
      have hmod4 : PadicInt.toZModPow (p := 2) 2 I'.c₆ = 3 := by
        have ha1_odd : (PadicInt.toZModPow (p := 2) 2 I'.a₁) ^ 2 = 1 := by
          have hcast : ZMod.castHom (pow_dvd_pow 2 (by omega : 1 ≤ 2)) (ZMod (2 ^ 1))
              (PadicInt.toZModPow (p := 2) 2 I'.a₁) = 1 := by
            have hc := congrArg (fun f : ℤ_[2] →+* ZMod (2 ^ 1) => f I'.a₁)
              (PadicInt.zmod_cast_comp_toZModPow (p := 2) 1 2 (by omega))
            simpa [RingHom.comp_apply, ha1'_mod1] using hc
          exact zmod4_sq_one _ hcast
        simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat]
        have h40 : (4 : ZMod (2 ^ 2)) = 0 := by decide
        have h360 : (36 : ZMod (2 ^ 2)) = 0 := by decide
        have h2160 : (216 : ZMod (2 ^ 2)) = 0 := by decide
        rw [ha1_odd, h40, h360, h2160]
        simp only [zero_mul, add_zero, sub_zero]
        decide
      -- On the other hand, wR^6 * I'.c6 = -1151 in Z_[2], and wR is odd so wR^6 = 1 mod 4!
      have hc6_rel : wR ^ 6 * I'.c₆ = (-1151 : ℤ_[2]) := by
        apply IsFractionRing.injective ℤ_[2] ℚ_[2]
        rw [map_mul, map_pow, WeierstrassCurve.integralModel_c₆_eq,
          WeierstrassCurve.variableChange_c₆, Units.val_inv_eq_inv_val, hc6, hw_eq]
        simp only [map_mul, map_neg, map_ofNat]
        have hu0 : (C.u : ℚ_[2]) ≠ 0 := C.u.ne_zero
        have h2w : (2 : ℚ_[2]) * algebraMap ℤ_[2] ℚ_[2] wR ≠ 0 := by
          rw [← map_ofNat (algebraMap ℤ_[2] ℚ_[2]) 2, ← map_mul, ← hw_eq]; exact hu0
        have hw0 : algebraMap ℤ_[2] ℚ_[2] wR ≠ 0 :=
          (mul_ne_zero_iff.mp h2w).2
        push_cast
        field_simp [hw0]
      have hw_odd : (PadicInt.toZModPow (p := 2) 2 wR) ^ 6 = 1 := by
        have hw_not_mem : wR ∉ IsLocalRing.maximalIdeal ℤ_[2] := by
          change wR ∉ (IsDiscreteValuationRing.maximalIdeal ℤ_[2]).asIdeal
          rw [← IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := ℚ_[2])
            (v := IsDiscreteValuationRing.maximalIdeal ℤ_[2]), hwR]
          exact hw_val
        have hw_mod1 : PadicInt.toZModPow (p := 2) 1 wR ≠ 0 := fun h0 =>
          hw_not_mem ((hker1 _).mp h0)
        have hcast : ZMod.castHom (pow_dvd_pow 2 (by omega : 1 ≤ 2)) (ZMod (2 ^ 1))
            (PadicInt.toZModPow (p := 2) 2 wR) ≠ 0 := by
          have hc := congrArg (fun f : ℤ_[2] →+* ZMod (2 ^ 1) => f wR)
            (PadicInt.zmod_cast_comp_toZModPow (p := 2) 1 2 (by omega))
          rw [RingHom.comp_apply] at hc
          rw [hc]
          exact hw_mod1
        exact zmod4_pow6_one _ hcast
      have hcontra := congrArg (PadicInt.toZModPow (p := 2) 2) hc6_rel
      rw [map_mul, map_pow, hw_odd, one_mul, hmod4, map_neg, map_ofNat] at hcontra
      exact absurd hcontra (by decide)
    have hadd : W.HasAdditiveReduction ℤ_[2] :=
      ⟨by rw [hvΔ]; exact WithZero.exp_lt_exp.mpr (by omega),
       by rw [hvc4]; exact WithZero.exp_lt_exp.mpr (by omega)⟩
    have hvj : 1 < v W.j := by
      rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', map_mul,
        map_pow, map_inv₀, hvc4, hvΔ, ← WithZero.exp_nsmul, ← WithZero.exp_neg, ← WithZero.exp_add]
      exact WithZero.exp_lt_exp.mpr (by norm_num)
    exact ⟨hadd, localPolynomial_of_additive 2 W hadd, hvj⟩
  · -- Odd prime p >= 3
    let W := addPotMultCurve p
    let W_int : WeierstrassCurve ℤ_[p] := ⟨0, (p : ℤ_[p]), 0, (p : ℤ_[p]) ^ 3, 0⟩
    have hW_eq : W = W_int⁄ℚ_[p] := by
      ext <;> simp [W, W_int, addPotMultCurve, hp2, WeierstrassCurve.baseChange]
    haveI hInt : W.IsIntegral ℤ_[p] := ⟨⟨W_int, hW_eq⟩⟩
    have hnd16 : ¬ (p : ℤ) ∣ 16 := by
      intro h
      have h2 : p ∣ 2 := hp.out.dvd_of_dvd_pow (show p ∣ 2 ^ 4 by simpa using Int.natCast_dvd.mp h)
      have hle := Nat.le_of_dvd two_pos h2
      have hge := hp.out.two_le
      omega
    have hc4 : W.c₄ = ((16 : ℤ) : ℚ_[p]) * (p : ℚ_[p]) ^ 2 * (1 + (-3 : ℤ) * (p : ℚ_[p])) := by
      simp [W, addPotMultCurve, hp2, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      ring
    have hΔ : W.Δ = ((16 : ℤ) : ℚ_[p]) * (p : ℚ_[p]) ^ 8 * (1 + (-4 : ℤ) * (p : ℚ_[p])) := by
      simp [W, addPotMultCurve, hp2, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have hvc4 : v W.c₄ = WithZero.exp (-2 : ℤ) := by
      rw [hc4, map_mul, map_mul, map_pow, padic_val_int_eq_one_of_not_dvd p hnd16, padic_val_p p,
        padic_val_one_add_mul_p p (-3), one_mul, mul_one, ← WithZero.exp_nsmul]
      norm_num
    have hvΔ : v W.Δ = WithZero.exp (-8 : ℤ) := by
      rw [hΔ, map_mul, map_mul, map_pow, padic_val_int_eq_one_of_not_dvd p hnd16, padic_val_p p,
        padic_val_one_add_mul_p p (-4), one_mul, mul_one, ← WithZero.exp_nsmul]
      norm_num
    haveI hMin : W.IsMinimal ℤ_[p] :=
      isMinimal_of_val_Δ_gt_exp_neg_twelve p W (by rw [hvΔ]; exact WithZero.exp_lt_exp.mpr (by omega))
    have hadd : W.HasAdditiveReduction ℤ_[p] :=
      ⟨by rw [hvΔ]; exact WithZero.exp_lt_exp.mpr (by omega),
       by rw [hvc4]; exact WithZero.exp_lt_exp.mpr (by omega)⟩
    have hvj : 1 < v W.j := by
      rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', map_mul,
        map_pow, map_inv₀, hvc4, hvΔ, ← WithZero.exp_nsmul, ← WithZero.exp_neg, ← WithZero.exp_add]
      exact WithZero.exp_lt_exp.mpr (by norm_num)
    exact ⟨hadd, localPolynomial_of_additive p W hadd, hvj⟩

private lemma addPotGoodCurve_props (p : ℕ) [hp : Fact p.Prime] :
    (addPotGoodCurve p).HasAdditiveReduction ℤ_[p] ∧
    (addPotGoodCurve p).localPolynomial ℤ_[p] = 1 ∧
    IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (addPotGoodCurve p).j ≤ 1 := by
  let W := addPotGoodCurve p
  let v := IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
  haveI hInt : W.IsIntegral ℤ_[p] :=
    WeierstrassCurve.isIntegral_of_exists_lift ℤ_[p]
      ⟨0, by simp [W, addPotGoodCurve]⟩ ⟨0, by simp [W, addPotGoodCurve]⟩
      ⟨0, by simp [W, addPotGoodCurve]⟩ ⟨0, by simp [W, addPotGoodCurve]⟩
      ⟨(p : ℤ_[p]), by simp [W, addPotGoodCurve]⟩
  have hc4 : W.c₄ = 0 := by
    simp [W, addPotGoodCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  have hΔ : W.Δ = ((-432 : ℤ) : ℚ_[p]) * (p : ℚ_[p]) ^ 2 := by
    simp [W, addPotGoodCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hv432 : WithZero.exp (-4 : ℤ) ≤ v ((-432 : ℤ) : ℚ_[p]) := by
    by_cases hp2 : p = 2
    · subst hp2
      have hv2 : v (2 : ℚ_[2]) = WithZero.exp (-1 : ℤ) := by simpa using padic_val_p 2
      have h1 : ((-432 : ℤ) : ℚ_[2]) = (2 : ℚ_[2]) ^ 4 * ((-27 : ℤ) : ℚ_[2]) := by norm_num
      rw [h1, map_mul, map_pow, hv2,
        padic_val_int_eq_one_of_not_dvd 2 (by omega : ¬ (2 : ℤ) ∣ -27), mul_one,
        ← WithZero.exp_nsmul]
      norm_num
    · by_cases hp3 : p = 3
      · subst hp3
        have hv3 : v (3 : ℚ_[3]) = WithZero.exp (-1 : ℤ) := by simpa using padic_val_p 3
        have h1 : ((-432 : ℤ) : ℚ_[3]) = (3 : ℚ_[3]) ^ 3 * ((-16 : ℤ) : ℚ_[3]) := by norm_num
        rw [h1, map_mul, map_pow, hv3,
          padic_val_int_eq_one_of_not_dvd 3 (by omega : ¬ (3 : ℤ) ∣ -16), mul_one,
          ← WithZero.exp_nsmul]
        exact WithZero.exp_le_exp.mpr (by norm_num)
      · have hnd : ¬ (p : ℤ) ∣ -432 := by
          intro h
          have hdvd : p ∣ 2 ^ 4 * 3 ^ 3 := by
            have := Int.natCast_dvd.mp (dvd_neg.mp h); simpa using this
          rcases hp.out.dvd_mul.mp hdvd with h2 | h3
          · have := Nat.le_of_dvd two_pos (hp.out.dvd_of_dvd_pow h2)
            have := hp.out.two_le; omega
          · have := Nat.le_of_dvd (by norm_num) (hp.out.dvd_of_dvd_pow h3)
            have := hp.out.two_le; interval_cases p <;> omega
        rw [padic_val_int_eq_one_of_not_dvd p hnd]
        exact WithZero.exp_le_exp.mpr (by norm_num)
  have hvΔ_gt : WithZero.exp (-12 : ℤ) < v W.Δ := by
    rw [hΔ, map_mul, map_pow, padic_val_p p, ← WithZero.exp_nsmul]
    calc WithZero.exp (-12 : ℤ) < WithZero.exp (-6 : ℤ) := WithZero.exp_lt_exp.mpr (by omega)
      _ = WithZero.exp (-4 : ℤ) * WithZero.exp ((2 : ℕ) • (-1 : ℤ)) := by
          rw [← WithZero.exp_add]; norm_num
      _ ≤ v ((-432 : ℤ) : ℚ_[p]) * WithZero.exp ((2 : ℕ) • (-1 : ℤ)) :=
          mul_le_mul_of_nonneg_right hv432 zero_le
  have hvΔ_lt : v W.Δ < 1 := by
    rw [hΔ, map_mul, map_pow, padic_val_p p, ← WithZero.exp_nsmul]
    have h432_le : v ((-432 : ℤ) : ℚ_[p]) ≤ 1 := by
      have : ((-432 : ℤ) : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] ((-432 : ℤ) : ℤ_[p]) := by
        rw [map_intCast]
      rw [this]; exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
    calc v ((-432 : ℤ) : ℚ_[p]) * WithZero.exp ((2 : ℕ) • (-1 : ℤ))
        ≤ 1 * WithZero.exp ((2 : ℕ) • (-1 : ℤ)) := mul_le_mul_of_nonneg_right h432_le zero_le
      _ = WithZero.exp (-2 : ℤ) := by rw [one_mul]; norm_num
      _ < 1 := WithZero.exp_lt_exp.mpr (by omega)
  have hMin : W.IsMinimal ℤ_[p] := isMinimal_of_val_Δ_gt_exp_neg_twelve p W hvΔ_gt
  have hadd : W.HasAdditiveReduction ℤ_[p] := ⟨hvΔ_lt, by rw [hc4, map_zero]; exact zero_lt_one⟩
  have hvj : v W.j ≤ 1 := by
    rw [WeierstrassCurve.j, hc4, zero_pow (by norm_num), mul_zero, map_zero]
    exact zero_le_one
  exact ⟨hadd, localPolynomial_of_additive p W hadd, hvj⟩

/-! ### General VariableChange Point Isomorphism and Unified Velu 2-Isogeny on Short Curves -/

private lemma elim_y_pows {F : Type*} [CommRing F] {y r : F} (h : y ^ 2 = r) :
    y ^ 2 = r ∧ y ^ 3 = y * r ∧ y ^ 4 = r ^ 2 ∧ y ^ 5 = y * r ^ 2 ∧
    y ^ 6 = r ^ 3 ∧ y ^ 7 = y * r ^ 3 ∧ y ^ 8 = r ^ 4 :=
  ⟨h, by rw [show y ^ 3 = y * y ^ 2 by ring, h],
   by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, h],
   by rw [show y ^ 5 = y * (y ^ 2) ^ 2 by ring, h],
   by rw [show y ^ 6 = (y ^ 2) ^ 3 by ring, h],
   by rw [show y ^ 7 = y * (y ^ 2) ^ 3 by ring, h],
   by rw [show y ^ 8 = (y ^ 2) ^ 4 by ring, h]⟩

private lemma cast_point_zero {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) :
    Equiv.cast (congrArg (fun W : WeierstrassCurve F => W.toAffine.Point) h) 0 = 0 := by
  subst h; rfl

private lemma cast_point_some {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂)
    (x y : F) (hn : W₁.toAffine.Nonsingular x y) :
    Equiv.cast (congrArg (fun W : WeierstrassCurve F => W.toAffine.Point) h)
      (WeierstrassCurve.Affine.Point.some x y hn) =
      WeierstrassCurve.Affine.Point.some x y (h ▸ hn) := by
  subst h; rfl

private lemma cast_addEquiv_zero {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) :
    AddEquiv.cast (by rw [h]) (0 : W₁.toAffine.Point) = 0 := by
  subst h; rfl

private lemma addEquiv_cast_eq_equiv_cast {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) (P : W₁.toAffine.Point) :
    AddEquiv.cast (by rw [h]) P =
      Equiv.cast (congrArg (fun W : WeierstrassCurve F => W.toAffine.Point) h) P := by
  subst h; rfl

private lemma cast_addEquiv_some {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂)
    (x y : F) (hn : W₁.toAffine.Nonsingular x y) :
    AddEquiv.cast (by rw [h]) (WeierstrassCurve.Affine.Point.some x y hn) =
      WeierstrassCurve.Affine.Point.some x y (h ▸ hn) := by
  subst h; rfl

private def pointVarChange {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F) :
    W.toAffine.Point ≃+ (C • W).toAffine.Point := by
  have heq_map : ∀ {x y : F}, W.toAffine.Equation x y ↔
      (C • W).toAffine.Equation ((C.u : F)⁻¹ ^ 2 * (x - C.r))
        ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) := by
    intro x y
    rw [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.equation_iff]
    simp only [WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val]
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    constructor <;> intro h
    · field_simp [hu]; linear_combination h
    · field_simp [hu] at h; linear_combination h
  have hns_map : ∀ {x y : F}, W.toAffine.Nonsingular x y ↔
      (C • W).toAffine.Nonsingular ((C.u : F)⁻¹ ^ 2 * (x - C.r))
        ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) := by
    intro x y
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.nonsingular_iff, heq_map]
    refine and_congr_right fun _ => ?_
    simp only [WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val]
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    have hYeq : ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) -
          (-((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) -
            (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) -
            (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t)) =
        (C.u : F)⁻¹ ^ 3 * (2 * y + W.a₁ * x + W.a₃) := by field_simp [hu]; ring
    have hXeq : (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) -
          (3 * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) ^ 2 +
            2 * ((C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2)) *
              ((C.u : F)⁻¹ ^ 2 * (x - C.r)) +
            (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
              3 * C.r ^ 2 - 2 * C.s * C.t)) =
        (C.u : F)⁻¹ ^ 4 * (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) +
          C.s * (2 * y + W.a₁ * x + W.a₃)) := by field_simp [hu]; ring
    have hYl : y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ := by ring
    change (W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ∨ y ≠ -y - W.a₁ * x - W.a₃) ↔ _
    rw [← sub_ne_zero (a := W.a₁ * y), ← sub_ne_zero (a := y), hYl,
      ← sub_ne_zero (a := (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * _),
      ← sub_ne_zero (a := (C.u : F)⁻¹ ^ 3 * _), hYeq, hXeq]
    have hu3 : (C.u : F)⁻¹ ^ 3 ≠ 0 := pow_ne_zero 3 (inv_ne_zero hu)
    have hu4 : (C.u : F)⁻¹ ^ 4 ≠ 0 := pow_ne_zero 4 (inv_ne_zero hu)
    constructor
    · rintro (hx | hy)
      · by_cases hy0 : 2 * y + W.a₁ * x + W.a₃ = 0
        · left; rw [hy0, mul_zero, add_zero]; exact mul_ne_zero hu4 hx
        · right; exact mul_ne_zero hu3 hy0
      · right; exact mul_ne_zero hu3 hy
    · rintro (hx | hy)
      · by_cases hy0 : 2 * y + W.a₁ * x + W.a₃ = 0
        · left; rw [hy0, mul_zero, add_zero] at hx; exact (mul_ne_zero_iff.mp hx).2
        · right; exact hy0
      · right; exact (mul_ne_zero_iff.mp hy).2
  let toF : W.toAffine.Point → (C • W).toAffine.Point
    | 0 => 0
    | .some x y h => .some ((C.u : F)⁻¹ ^ 2 * (x - C.r))
        ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) (hns_map.mp h)
  let invF : (C • W).toAffine.Point → W.toAffine.Point
    | 0 => 0
    | .some x' y' h' => .some ((C.u : F) ^ 2 * x' + C.r)
        ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) (by
          rw [hns_map]
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          have hx : (C.u : F)⁻¹ ^ 2 * ((C.u : F) ^ 2 * x' + C.r - C.r) = x' := by
            field_simp [hu]; ring
          have hy : (C.u : F)⁻¹ ^ 3 * ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t -
              C.s * ((C.u : F) ^ 2 * x' + C.r - C.r) - C.t) = y' := by field_simp [hu]; ring
          rwa [hx, hy])
  have hnegY : ∀ x y : F, (C • W).toAffine.negY ((C.u : F)⁻¹ ^ 2 * (x - C.r))
      ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) =
      (C.u : F)⁻¹ ^ 3 * (W.toAffine.negY x y - C.s * (x - C.r) - C.t) := by
    intro x y
    simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.variableChange_def,
      Units.val_inv_eq_inv_val]
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    field_simp [hu]; ring
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun P => by
        rcases P with _ | ⟨x, y, h⟩
        · rfl
        · simp only [toF, invF, WeierstrassCurve.Affine.Point.some.injEq]
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          constructor <;> field_simp [hu] <;> ring
      right_inv := fun Q => by
        rcases Q with _ | ⟨x', y', h'⟩
        · rfl
        · simp only [toF, invF, WeierstrassCurve.Affine.Point.some.injEq]
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          constructor <;> field_simp [hu] <;> ring
      map_add' := fun P Q => by
        rcases P with _ | ⟨x₁, y₁, h₁⟩
        · change toF (0 + Q) = 0 + toF Q; rw [zero_add, zero_add]
        rcases Q with _ | ⟨x₂, y₂, h₂⟩
        · change toF (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + 0) =
            toF (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) + 0
          rw [add_zero, add_zero]
        have hu : (C.u : F) ≠ 0 := C.u.ne_zero
        have hu2 : (C.u : F)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hu)
        have hu3 : (C.u : F)⁻¹ ^ 3 ≠ 0 := pow_ne_zero 3 (inv_ne_zero hu)
        by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
        · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
          simp only [toF]
          rw [WeierstrassCurve.Affine.Point.add_of_Y_eq (by rw [hxy.1])
            (by rw [hnegY, hxy.1, hxy.2])]
        · rw [WeierstrassCurve.Affine.Point.add_some hxy]
          have hxy' : ¬((C.u : F)⁻¹ ^ 2 * (x₁ - C.r) = (C.u : F)⁻¹ ^ 2 * (x₂ - C.r) ∧
              (C.u : F)⁻¹ ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t) =
                (C • W).toAffine.negY ((C.u : F)⁻¹ ^ 2 * (x₂ - C.r))
                  ((C.u : F)⁻¹ ^ 3 * (y₂ - C.s * (x₂ - C.r) - C.t))) := by
            rintro ⟨hx, hy⟩
            have hx' : x₁ = x₂ := sub_left_inj.mp (mul_left_cancel₀ hu2 hx)
            rw [hnegY, hx'] at hy
            have hy' : y₁ = W.toAffine.negY x₂ y₂ := by
              have := mul_left_cancel₀ hu3 hy
              linear_combination this
            exact hxy ⟨hx', hy'⟩
          simp only [toF, WeierstrassCurve.Affine.Point.add_some hxy',
            WeierstrassCurve.Affine.Point.some.injEq]
          have hsl : (C • W).toAffine.slope ((C.u : F)⁻¹ ^ 2 * (x₁ - C.r))
              ((C.u : F)⁻¹ ^ 2 * (x₂ - C.r))
              ((C.u : F)⁻¹ ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t))
              ((C.u : F)⁻¹ ^ 3 * (y₂ - C.s * (x₂ - C.r) - C.t)) =
              (C.u : F)⁻¹ * (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) := by
            by_cases hx : x₁ = x₂
            · subst hx
              have hy : y₁ ≠ W.toAffine.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
              have hy12 : y₁ = y₂ := by
                have heq₁ := (WeierstrassCurve.Affine.equation_iff x₁ y₁).mp h₁.1
                have heq₂ := (WeierstrassCurve.Affine.equation_iff x₁ y₂).mp h₂.1
                have hfac : (y₁ - y₂) * (y₁ - W.toAffine.negY x₁ y₂) = 0 := by
                  simp only [WeierstrassCurve.Affine.negY]
                  linear_combination heq₁ - heq₂
                exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hy))
              subst hy12
              have hy' : (C.u : F)⁻¹ ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t) ≠
                  (C • W).toAffine.negY ((C.u : F)⁻¹ ^ 2 * (x₁ - C.r))
                    ((C.u : F)⁻¹ ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t)) :=
                fun h => hxy' ⟨rfl, h⟩
              rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy,
                WeierstrassCurve.Affine.slope_of_Y_ne rfl hy']
              simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.variableChange_def,
                Units.val_inv_eq_inv_val] at hy ⊢
              have hden : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := by
                intro h0; apply hy; linear_combination h0
              have hden' : (C.u : F)⁻¹ ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t) -
                  (-((C.u : F)⁻¹ ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t)) -
                    (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * ((C.u : F)⁻¹ ^ 2 * (x₁ - C.r)) -
                    (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t)) ≠ 0 := by
                have heq : (C.u : F)⁻¹ ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t) -
                    (-((C.u : F)⁻¹ ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t)) -
                      (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * ((C.u : F)⁻¹ ^ 2 * (x₁ - C.r)) -
                      (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t)) =
                    (C.u : F)⁻¹ ^ 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) := by field_simp [hu]; ring
                rw [heq]; exact mul_ne_zero hu3 hden
              have hden_eq : y₁ - (-y₁ - W.toAffine.a₁ * x₁ - W.toAffine.a₃) =
                  2 * y₁ + W.a₁ * x₁ + W.a₃ := by change y₁ - (-y₁ - W.a₁ * x₁ - W.a₃) = _; ring
              have hden'_eq : (C.u : F)⁻¹ ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t) -
                  (-((C.u : F)⁻¹ ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t)) -
                    (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * ((C.u : F)⁻¹ ^ 2 * (x₁ - C.r)) -
                    (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t)) =
                  (C.u : F)⁻¹ ^ 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) := by field_simp [hu]; ring
              rw [hden_eq, hden'_eq, div_eq_iff (mul_ne_zero hu3 hden)]
              have hsub : ∀ a : F, (C.u : F)⁻¹ * (a / (2 * y₁ + W.a₁ * x₁ + W.a₃) - C.s) *
                  ((C.u : F)⁻¹ ^ 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃)) =
                  (C.u : F)⁻¹ ^ 4 * (a - C.s * (2 * y₁ + W.a₁ * x₁ + W.a₃)) := by
                intro a
                calc (C.u : F)⁻¹ * (a / (2 * y₁ + W.a₁ * x₁ + W.a₃) - C.s) *
                      ((C.u : F)⁻¹ ^ 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃))
                    = (C.u : F)⁻¹ ^ 4 * (a / (2 * y₁ + W.a₁ * x₁ + W.a₃) *
                        (2 * y₁ + W.a₁ * x₁ + W.a₃) - C.s * (2 * y₁ + W.a₁ * x₁ + W.a₃)) := by ring
                  _ = (C.u : F)⁻¹ ^ 4 * (a - C.s * (2 * y₁ + W.a₁ * x₁ + W.a₃)) := by
                      rw [div_mul_cancel₀ _ hden]
              rw [hsub]
              field_simp [hu]; ring
            · have hx' : (C.u : F)⁻¹ ^ 2 * (x₁ - C.r) ≠ (C.u : F)⁻¹ ^ 2 * (x₂ - C.r) := fun h =>
                hx (sub_left_inj.mp (mul_left_cancel₀ hu2 h))
              rw [WeierstrassCurve.Affine.slope_of_X_ne hx,
                WeierstrassCurve.Affine.slope_of_X_ne hx']
              have hx12 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
              have hx12' : (C.u : F)⁻¹ ^ 2 * (x₁ - C.r) - (C.u : F)⁻¹ ^ 2 * (x₂ - C.r) ≠ 0 :=
                sub_ne_zero.mpr hx'
              field_simp [hu, hx12, hx12']; ring
          set l := W.toAffine.slope x₁ x₂ y₁ y₂
          rw [hsl]
          constructor
          · simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.variableChange_def,
              Units.val_inv_eq_inv_val]
            field_simp [hu]; ring
          · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
              WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX,
              WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val]
            field_simp [hu]; ring }

private lemma pointVarChange_some_ns {F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve F} {C : WeierstrassCurve.VariableChange F}
    {x y : F} (h : W.toAffine.Nonsingular x y) :
    (C • W).toAffine.Nonsingular ((C.u : F)⁻¹ ^ 2 * (x - C.r))
      ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) := by
  have hp : ∃ h', pointVarChange W C (WeierstrassCurve.Affine.Point.some x y h) =
      WeierstrassCurve.Affine.Point.some ((C.u : F)⁻¹ ^ 2 * (x - C.r))
        ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) h' := ⟨_, rfl⟩
  exact hp.choose

private lemma pointVarChange_some_rw {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F)
    (x y : F) (h : W.toAffine.Nonsingular x y) :
    pointVarChange W C (WeierstrassCurve.Affine.Point.some x y h) =
      WeierstrassCurve.Affine.Point.some ((C.u : F)⁻¹ ^ 2 * (x - C.r))
        ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) (pointVarChange_some_ns h) := rfl

private lemma cast_pointVarChange_some_eq {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} {C : WeierstrassCurve.VariableChange F}
    (hW : C • W₁ = W₂)
    {x y x' y' : F} {h : W₁.toAffine.Nonsingular x y} {h' : W₂.toAffine.Nonsingular x' y'}
    (hx : (C.u : F)⁻¹ ^ 2 * (x - C.r) = x')
    (hy : (C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t) = y') :
    Equiv.cast (congrArg (fun W : WeierstrassCurve F => W.toAffine.Point) hW)
      (pointVarChange W₁ C (WeierstrassCurve.Affine.Point.some x y h)) =
      WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hW; subst hx; subst hy; rfl

private lemma velu2_vieta_X3 {F : Type*} [Field F] {a b l m x₁ x₂ x₃ : F}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0) (hm : m ≠ 0)
    (hv1 : x₁ + x₂ + x₃ = l ^ 2 - a)
    (hv2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = b - 2 * l * m)
    (hv3 : x₁ * x₂ * x₃ = m ^ 2) :
    x₃ + a + b / x₃ = (l - b / m) ^ 2 - -2 * a - (x₁ + a + b / x₁) - (x₂ + a + b / x₂) := by
  field_simp [hx₁, hx₂, hx₃, hm]
  linear_combination m ^ 2 * x₁ * x₂ * x₃ * hv1 + b * m ^ 2 * hv2 - b * (b - 2 * l * m) * hv3

private lemma velu2_vieta_eq3 {F : Type*} [Field F] {a b l m x₁ x₂ x₃ : F}
    (hv1 : x₁ + x₂ + x₃ = l ^ 2 - a)
    (hv2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = b - 2 * l * m)
    (hv3 : x₁ * x₂ * x₃ = m ^ 2) :
    (l * x₃ + m) ^ 2 = x₃ ^ 3 + a * x₃ ^ 2 + b * x₃ := by
  linear_combination -(x₃ ^ 2 * hv1) + x₃ * hv2 - hv3

/-- General short Weierstrass curve `y^2 = x^3 + a x^2 + b x` over a field `F`. -/
private def sCurve {F : Type*} [Field F] (a b : F) : WeierstrassCurve F :=
  ⟨0, a, 0, b, 0⟩

private lemma sCurve_isElliptic {F : Type*} [Field F] [CharZero F] {a b : F}
    (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) : (sCurve a b).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  have hΔ : (sCurve a b).Δ = 16 * b ^ 2 * (a ^ 2 - 4 * b) := by
    simp [sCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  rw [hΔ]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)) hd)

private def velu2 {F : Type*} [Field F] [CharZero F] [DecidableEq F] (a b : F)
    (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (sCurve a b).toAffine.Point → (sCurve (-2 * a) (a ^ 2 - 4 * b)).toAffine.Point
  | 0 => 0
  | .some x y h =>
    haveI : (sCurve (-2 * a) (a ^ 2 - 4 * b)).IsElliptic :=
      sCurve_isElliptic hd (by rw [show (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b by ring]; exact mul_ne_zero (by norm_num) hb)
    if hx : x = 0 then 0
    else .some (x + a + b / x) (y * (1 - b / x ^ 2)) (by
      rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
      have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
      simp only [sCurve, zero_mul, add_zero] at heq ⊢
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
      field_simp [hx, hx2]
      linear_combination (x ^ 2 - b) ^ 2 * heq)

private def sCurveKer {F : Type*} [Field F] [CharZero F] (a b : F)
    (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) : (sCurve a b).toAffine.Point :=
  haveI : (sCurve a b).IsElliptic := sCurve_isElliptic hb hd
  .some 0 0 (by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    simp [sCurve])

private lemma velu2_ker {F : Type*} [Field F] [CharZero F] [DecidableEq F] (a b : F)
    (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) (P : (sCurve a b).toAffine.Point) :
    velu2 a b hb hd P = 0 ↔ P = 0 ∨ P = sCurveKer a b hb hd := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  · constructor
    · intro hP
      by_cases hx : x = 0
      · right
        have hy : y = 0 := by
          have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
          simp only [sCurve, hx, zero_mul, add_zero, zero_pow (by norm_num : 3 ≠ 0),
            zero_pow (by norm_num : 2 ≠ 0), mul_zero] at heq
          exact eq_zero_of_pow_eq_zero heq
        simp only [sCurveKer, WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hx, hy⟩
      · simp [velu2, hx] at hP
    · rintro (h0 | hk)
      · exact absurd h0 (WeierstrassCurve.Affine.Point.some_ne_zero _)
      · simp only [sCurveKer, WeierstrassCurve.Affine.Point.some.injEq] at hk
        simp [velu2, hk.1]

private lemma velu2_neg {F : Type*} [Field F] [CharZero F] [DecidableEq F] (a b : F)
    (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) (P : (sCurve a b).toAffine.Point) :
    velu2 a b hb hd (-P) = -velu2 a b hb hd P := by
  rcases P with _ | ⟨x, y, h⟩
  · change velu2 a b hb hd (-0) = -velu2 a b hb hd 0
    rw [neg_zero]; exact neg_zero.symm
  · rw [WeierstrassCurve.Affine.Point.neg_some]
    have hny : (sCurve a b).toAffine.negY x y = -y := by simp [WeierstrassCurve.Affine.negY, sCurve]
    by_cases hx : x = 0
    · simp [velu2, hx]
    · simp only [velu2, dif_neg hx, WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.some.injEq]
      refine ⟨trivial, ?_⟩
      simp [WeierstrassCurve.Affine.negY, sCurve]

private lemma sCurveKer_add_some {F : Type*} [Field F] [CharZero F] [DecidableEq F] (a b : F)
    (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    {x y : F} {h : (sCurve a b).toAffine.Nonsingular x y} (hx : x ≠ 0) :
    ∃ h', sCurveKer a b hb hd + WeierstrassCurve.Affine.Point.some x y h =
      WeierstrassCurve.Affine.Point.some (b / x) (-b * y / x ^ 2) h' := by
  have : (sCurve a b).IsElliptic := sCurve_isElliptic hb hd
  have hne : (0 : F) ≠ x := hx.symm
  rw [sCurveKer, WeierstrassCurve.Affine.Point.add_of_X_ne hne]
  have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
  simp only [sCurve, zero_mul, add_zero] at heq
  have hx_eq : (sCurve a b).toAffine.addX 0 x ((sCurve a b).toAffine.slope 0 x 0 y) = b / x := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hne]
    simp only [WeierstrassCurve.Affine.addX, sCurve, zero_mul, sub_zero, zero_sub,
      neg_div, div_neg, neg_neg]
    field_simp [hx]; linear_combination heq
  have hy_eq : (sCurve a b).toAffine.addY 0 x 0 ((sCurve a b).toAffine.slope 0 x 0 y) =
      -b * y / x ^ 2 := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hne]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, sCurve, zero_mul,
      add_zero, sub_zero, zero_sub, neg_div, div_neg, neg_neg]
    have hx' : (y / x) ^ 2 - a - x = b / x := by field_simp [hx]; linear_combination heq
    rw [hx']; field_simp [hx]
  have hns' : (sCurve a b).toAffine.Nonsingular (b / x) (-b * y / x ^ 2) := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    simp only [sCurve, zero_mul, add_zero]
    field_simp [hx]; linear_combination heq
  refine ⟨hns', ?_⟩
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx_eq, hy_eq⟩

private lemma velu2_add_ker {F : Type*} [Field F] [CharZero F] [DecidableEq F] (a b : F)
    (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) (P : (sCurve a b).toAffine.Point) :
    velu2 a b hb hd (P + sCurveKer a b hb hd) = velu2 a b hb hd P := by
  rw [add_comm]
  rcases P with _ | ⟨x, y, h⟩
  · change velu2 a b hb hd (sCurveKer a b hb hd + 0) = velu2 a b hb hd 0
    rw [add_zero]; exact (velu2_ker a b hb hd _).mpr (Or.inr rfl)
  · by_cases hx : x = 0
    · have hP : WeierstrassCurve.Affine.Point.some x y h = sCurveKer a b hb hd := by
        have hy : y = 0 := by
          have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
          simp only [sCurve, hx, zero_mul, add_zero, zero_pow (by norm_num : 3 ≠ 0),
            zero_pow (by norm_num : 2 ≠ 0), mul_zero] at heq
          exact eq_zero_of_pow_eq_zero heq
        simp only [sCurveKer, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx, hy⟩
      rw [hP]
      have h2 : sCurveKer a b hb hd + sCurveKer a b hb hd = 0 :=
        WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by simp [WeierstrassCurve.Affine.negY, sCurve])
      rw [h2]; exact ((velu2_ker a b hb hd _).mpr (Or.inr rfl)).symm
    · obtain ⟨h', hadd⟩ := sCurveKer_add_some a b hb hd (h := h) hx
      rw [hadd]
      have hbx : b / x ≠ 0 := div_ne_zero hb hx
      simp only [velu2, dif_neg hx, dif_neg hbx, WeierstrassCurve.Affine.Point.some.injEq]
      constructor <;> field_simp [hx, hb] <;> ring

private lemma velu2_double {F : Type*} [Field F] [CharZero F] [DecidableEq F] (a b : F)
    (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) (P : (sCurve a b).toAffine.Point) :
    velu2 a b hb hd (P + P) = velu2 a b hb hd P + velu2 a b hb hd P := by
  rcases P with _ | ⟨x, y, h⟩
  · change velu2 a b hb hd (0 + 0) = velu2 a b hb hd 0 + velu2 a b hb hd 0
    rw [add_zero]; exact (add_zero _).symm
  by_cases hx : x = 0
  · have hP : WeierstrassCurve.Affine.Point.some x y h = sCurveKer a b hb hd := by
      have hy : y = 0 := by
        have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
        simp only [sCurve, hx, zero_mul, add_zero, zero_pow (by norm_num : 3 ≠ 0),
          zero_pow (by norm_num : 2 ≠ 0), mul_zero] at heq
        exact eq_zero_of_pow_eq_zero heq
      simp only [sCurveKer, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx, hy⟩
    rw [hP]
    have h2 : sCurveKer a b hb hd + sCurveKer a b hb hd = 0 :=
      WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by simp [WeierstrassCurve.Affine.negY, sCurve])
    rw [h2, (velu2_ker a b hb hd _).mpr (Or.inr rfl), add_zero]; rfl
  have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
  simp only [sCurve, zero_mul, add_zero] at heq
  rcases elim_y_pows heq with ⟨hy2, hy3, hy4, hy5, hy6, hy7, hy8⟩
  by_cases hy : y = 0
  · have hPP : WeierstrassCurve.Affine.Point.some x y h + WeierstrassCurve.Affine.Point.some x y h = 0 :=
      WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by simp [WeierstrassCurve.Affine.negY, sCurve, hy])
    rw [hPP]
    simp only [velu2, dif_neg hx]
    rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by simp [WeierstrassCurve.Affine.negY, sCurve, hy])]
  have hy_ne : y ≠ -y := fun hneg => hy (by linear_combination hneg / 2)
  have hxy_ne : ¬(x = x ∧ y = (sCurve a b).toAffine.negY x y) := by
    simp [WeierstrassCurve.Affine.negY, sCurve, hy_ne]
  set l := (3 * x ^ 2 + 2 * a * x + b) / (2 * y)
  have hsl : (sCurve a b).toAffine.slope x x y y = l := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by simp [WeierstrassCurve.Affine.negY, sCurve, hy_ne])]
    simp only [WeierstrassCurve.Affine.negY, sCurve, zero_mul, sub_zero, l]
    ring
  set x₃ := l ^ 2 - a - x - x
  have hx3_f : x₃ = (x ^ 2 - b) ^ 2 / (4 * y ^ 2) := by
    simp only [x₃, l]; field_simp [hy]; ring_nf; simp only [hy2]; ring
  by_cases hxb : x ^ 2 = b
  · have hx30 : x₃ = 0 := by rw [hx3_f, hxb]; simp
    rw [WeierstrassCurve.Affine.Point.add_some hxy_ne]
    have haddx : (sCurve a b).toAffine.addX x x ((sCurve a b).toAffine.slope x x y y) = 0 := by
      rw [hsl]; simpa [WeierstrassCurve.Affine.addX, sCurve] using hx30
    simp only [velu2, dif_neg hx, dif_pos haddx]
    rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl]
    simp only [WeierstrassCurve.Affine.negY, sCurve, zero_mul, sub_zero]
    rw [hxb]; field_simp; ring
  · have hxb' : x ^ 2 - b ≠ 0 := sub_ne_zero.mpr hxb
    have hx3_ne : x₃ ≠ 0 := by
      rw [hx3_f]; exact div_ne_zero (pow_ne_zero 2 hxb') (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy))
    set X₁ := x + a + b / x
    set Y₁ := y * (1 - b / x ^ 2)
    have hY₁ : Y₁ ≠ 0 := by
      have : 1 - b / x ^ 2 = (x ^ 2 - b) / x ^ 2 := by field_simp [hx]
      simp only [Y₁, this]; exact mul_ne_zero hy (div_ne_zero hxb' (pow_ne_zero 2 hx))
    have hY₁_ne : Y₁ ≠ -Y₁ := fun hneg => hY₁ (by linear_combination hneg / 2)
    have hXY_ne : ¬(X₁ = X₁ ∧ Y₁ = (sCurve (-2 * a) (a ^ 2 - 4 * b)).toAffine.negY X₁ Y₁) := by
      simp [WeierstrassCurve.Affine.negY, sCurve, hY₁_ne]
    rw [WeierstrassCurve.Affine.Point.add_some hxy_ne]
    have haddx_eq : (sCurve a b).toAffine.addX x x ((sCurve a b).toAffine.slope x x y y) = x₃ := by
      rw [hsl]; simp [WeierstrassCurve.Affine.addX, sCurve, x₃]
    have haddy_eq : (sCurve a b).toAffine.addY x x y ((sCurve a b).toAffine.slope x x y y) =
        -(l * (x₃ - x) + y) := by
      rw [hsl]; simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, sCurve, x₃]
    simp only [velu2, dif_neg hx, haddx_eq, dif_neg hx3_ne, haddy_eq]
    have hXY_ne' : ¬(x + a + b / x = x + a + b / x ∧
        y * (1 - b / x ^ 2) =
          (sCurve (-2 * a) (a ^ 2 - 4 * b)).toAffine.negY (x + a + b / x) (y * (1 - b / x ^ 2))) :=
      hXY_ne
    rw [WeierstrassCurve.Affine.Point.add_some hXY_ne', WeierstrassCurve.Affine.Point.some.injEq]
    have hL : (sCurve (-2 * a) (a ^ 2 - 4 * b)).toAffine.slope X₁ X₁ Y₁ Y₁ =
        (3 * X₁ ^ 2 + 2 * (-2 * a) * X₁ + (a ^ 2 - 4 * b)) / (2 * Y₁) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by simp [WeierstrassCurve.Affine.negY, sCurve, hY₁_ne])]
      simp only [WeierstrassCurve.Affine.negY, sCurve, zero_mul, sub_zero]; ring
    have hL_simp : (3 * X₁ ^ 2 + 2 * (-2 * a) * X₁ + (a ^ 2 - 4 * b)) / (2 * Y₁) =
        (3 * x ^ 4 + 2 * a * x ^ 3 + 2 * b * x ^ 2 + 2 * a * b * x + 3 * b ^ 2) /
          (2 * y * (x ^ 2 - b)) := by
      simp only [X₁, Y₁]; field_simp [hx, hy, hxb']; ring
    change _ = (sCurve (-2 * a) (a ^ 2 - 4 * b)).toAffine.addX X₁ X₁
        ((sCurve (-2 * a) (a ^ 2 - 4 * b)).toAffine.slope X₁ X₁ Y₁ Y₁) ∧
      _ = (sCurve (-2 * a) (a ^ 2 - 4 * b)).toAffine.addY X₁ X₁ Y₁
        ((sCurve (-2 * a) (a ^ 2 - 4 * b)).toAffine.slope X₁ X₁ Y₁ Y₁)
    rw [hL, hL_simp]
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, sCurve, zero_mul, add_zero,
      sub_zero]
    have hX3 : x₃ + a + b / x₃ =
        ((3 * x ^ 4 + 2 * a * x ^ 3 + 2 * b * x ^ 2 + 2 * a * b * x + 3 * b ^ 2) /
          (2 * y * (x ^ 2 - b))) ^ 2 - -2 * a - X₁ - X₁ := by
      rw [hx3_f]; simp only [X₁]
      field_simp [hx, hy, hxb']
      ring_nf; simp only [hy2, hy3, hy4, hy5, hy6, hy7, hy8]; ring
    refine ⟨hX3, ?_⟩
    rw [← hX3, hx3_f]
    simp only [X₁, Y₁, l]
    field_simp [hx, hy, hxb']
    ring_nf; simp only [hy2, hy3, hy4, hy5, hy6, hy7, hy8]; ring

private lemma velu2_add {F : Type*} [Field F] [CharZero F] [DecidableEq F] (a b : F)
    (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) (P Q : (sCurve a b).toAffine.Point) :
    velu2 a b hb hd (P + Q) = velu2 a b hb hd P + velu2 a b hb hd Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change velu2 a b hb hd (0 + Q) = 0 + velu2 a b hb hd Q; rw [zero_add, zero_add]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · change velu2 a b hb hd (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + 0) =
      velu2 a b hb hd (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) + 0
    rw [add_zero, add_zero]
  by_cases hx₁ : x₁ = 0
  · have hP : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ = sCurveKer a b hb hd := by
      have hy₁ : y₁ = 0 := by
        have heq := (WeierstrassCurve.Affine.equation_iff x₁ y₁).mp h₁.1
        simp only [sCurve, hx₁, zero_mul, add_zero, zero_pow (by norm_num : 3 ≠ 0),
          zero_pow (by norm_num : 2 ≠ 0), mul_zero] at heq
        exact eq_zero_of_pow_eq_zero heq
      simp only [sCurveKer, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx₁, hy₁⟩
    rw [hP, add_comm, velu2_add_ker, (velu2_ker a b hb hd _).mpr (Or.inr rfl), zero_add]
  by_cases hx₂ : x₂ = 0
  · have hQ : WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ = sCurveKer a b hb hd := by
      have hy₂ : y₂ = 0 := by
        have heq := (WeierstrassCurve.Affine.equation_iff x₂ y₂).mp h₂.1
        simp only [sCurve, hx₂, zero_mul, add_zero, zero_pow (by norm_num : 3 ≠ 0),
          zero_pow (by norm_num : 2 ≠ 0), mul_zero] at heq
        exact eq_zero_of_pow_eq_zero heq
      simp only [sCurveKer, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx₂, hy₂⟩
    rw [hQ, velu2_add_ker, (velu2_ker a b hb hd _).mpr (Or.inr rfl), add_zero]
  by_cases hxeq : x₁ = x₂
  · subst hxeq
    have heq₁ := (WeierstrassCurve.Affine.equation_iff x₁ y₁).mp h₁.1
    have heq₂ := (WeierstrassCurve.Affine.equation_iff x₁ y₂).mp h₂.1
    simp only [sCurve, zero_mul, add_zero] at heq₁ heq₂
    have hsq : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination heq₁ - heq₂
    rcases mul_eq_zero.mp hsq with h | h
    · have hy : y₁ = y₂ := sub_eq_zero.mp h
      subst hy; exact velu2_double a b hb hd _
    · have hy : y₁ = -y₂ := eq_neg_of_add_eq_zero_left h
      have hQeq : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
          -WeierstrassCurve.Affine.Point.some x₁ y₂ h₂ := by
        rw [WeierstrassCurve.Affine.Point.neg_some]
        simp [WeierstrassCurve.Affine.negY, sCurve, hy]
      rw [hQeq, neg_add_cancel, velu2_neg, neg_add_cancel]; rfl
  -- Now x1 != x2, x1 != 0, x2 != 0
  have heq₁ := (WeierstrassCurve.Affine.equation_iff x₁ y₁).mp h₁.1
  have heq₂ := (WeierstrassCurve.Affine.equation_iff x₂ y₂).mp h₂.1
  simp only [sCurve, zero_mul, add_zero] at heq₁ heq₂
  by_cases hprod : x₁ * x₂ = b
  · -- x2 = b / x1, so Q = ±(P + ker)
    have hx₂eq : x₂ = b / x₁ := by rw [← hprod]; field_simp [hx₁]
    obtain ⟨h', hadd⟩ := sCurveKer_add_some a b hb hd (h := h₁) hx₁
    have hsq : (y₂ - (-b * y₁ / x₁ ^ 2)) * (y₂ + (-b * y₁ / x₁ ^ 2)) = 0 := by
      have h1 : y₂ ^ 2 = (b / x₁) ^ 3 + a * (b / x₁) ^ 2 + b * (b / x₁) := by rw [← hx₂eq]; exact heq₂
      field_simp [hx₁] at h1 ⊢
      linear_combination x₁ * h1 - b ^ 2 * heq₁
    rcases mul_eq_zero.mp hsq with hy | hy
    · have hy₂eq : y₂ = -b * y₁ / x₁ ^ 2 := sub_eq_zero.mp hy
      have hQ : WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
          sCurveKer a b hb hd + WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ := by
        rw [hadd]; simp only [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx₂eq, hy₂eq⟩
      rw [hQ, add_comm (sCurveKer a b hb hd), ← add_assoc, velu2_add_ker,
        velu2_add_ker, velu2_double]
    · have hy₂eq : y₂ = b * y₁ / x₁ ^ 2 := by linear_combination hy
      have hQ : WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
          -(sCurveKer a b hb hd + WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) := by
        rw [hadd, WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
        refine ⟨hx₂eq, ?_⟩
        simp only [WeierstrassCurve.Affine.negY, sCurve, zero_mul, sub_zero]
        rw [hy₂eq]; ring
      rw [hQ, show WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
            -(sCurveKer a b hb hd + WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) =
            -sCurveKer a b hb hd by abel,
        velu2_neg, velu2_neg, add_comm (sCurveKer a b hb hd), velu2_add_ker,
        (velu2_ker a b hb hd _).mpr (Or.inr rfl), neg_zero, add_neg_cancel]
  -- Generic case: x1 != 0, x2 != 0, x1 != x2, x1 * x2 != b
  set X₁ := x₁ + a + b / x₁
  set Y₁ := y₁ * (1 - b / x₁ ^ 2)
  set X₂ := x₂ + a + b / x₂
  set Y₂ := y₂ * (1 - b / x₂ ^ 2)
  have hXne : X₁ ≠ X₂ := by
    intro hX
    have h1 : (x₁ - x₂) * (x₁ * x₂ - b) = 0 := by
      have : x₁ + a + b / x₁ - (x₂ + a + b / x₂) = 0 := sub_eq_zero.mpr hX
      field_simp [hx₁, hx₂] at this; linear_combination this
    rcases mul_eq_zero.mp h1 with h | h
    · exact hxeq (sub_eq_zero.mp h)
    · exact hprod (sub_eq_zero.mp h)
  set l := (y₁ - y₂) / (x₁ - x₂)
  set m := y₁ - l * x₁
  have hm_eq₂ : y₂ = l * x₂ + m := by
    simp only [m, l]; field_simp [sub_ne_zero.mpr hxeq]; ring
  have hm_eq₁ : y₁ = l * x₁ + m := by simp [m]
  set x₃ := l ^ 2 - a - x₁ - x₂
  have hprod_x : x₁ * x₂ * x₃ = m ^ 2 := by
    have h1 : x₁ ^ 3 + a * x₁ ^ 2 + b * x₁ - (l * x₁ + m) ^ 2 = 0 := by rw [← hm_eq₁, heq₁, sub_self]
    have h2 : x₂ ^ 3 + a * x₂ ^ 2 + b * x₂ - (l * x₂ + m) ^ 2 = 0 := by rw [← hm_eq₂, heq₂, sub_self]
    have hdiff : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a * (x₁ + x₂) + b - l ^ 2 * (x₁ + x₂) - 2 * l * m) = 0 := by
      linear_combination h1 - h2
    have hfac : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a * (x₁ + x₂) + b - l ^ 2 * (x₁ + x₂) - 2 * l * m = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hxeq)
    have hx₃_def : x₃ = l ^ 2 - a - x₁ - x₂ := rfl
    rw [hx₃_def]
    linear_combination h1 - x₁ * hfac
  by_cases hm : m = 0
  · have h1 : y₁ ^ 2 = l ^ 2 * x₁ ^ 2 := by rw [hm_eq₁, hm, add_zero, mul_pow]
    have h2 : y₂ ^ 2 = l ^ 2 * x₂ ^ 2 := by rw [hm_eq₂, hm, add_zero, mul_pow]
    have hq1 : x₁ ^ 2 + (a - l ^ 2) * x₁ + b = 0 := by
      have : x₁ * (x₁ ^ 2 + (a - l ^ 2) * x₁ + b) = 0 := by linear_combination -heq₁ + h1
      exact (mul_eq_zero.mp this).resolve_left hx₁
    have hq2 : x₂ ^ 2 + (a - l ^ 2) * x₂ + b = 0 := by
      have : x₂ * (x₂ ^ 2 + (a - l ^ 2) * x₂ + b) = 0 := by linear_combination -heq₂ + h2
      exact (mul_eq_zero.mp this).resolve_left hx₂
    have hdiff : (x₁ - x₂) * (x₁ + x₂ + (a - l ^ 2)) = 0 := by linear_combination hq1 - hq2
    have hsum : x₁ + x₂ + (a - l ^ 2) = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hxeq)
    have hpr : x₁ * x₂ = b := by linear_combination -hq1 + x₁ * hsum
    exact absurd hpr hprod
  · have hx₃_ne : x₃ ≠ 0 := by
      intro hx₃0; rw [hx₃0, mul_zero] at hprod_x; exact hm (eq_zero_of_pow_eq_zero hprod_x.symm)
    -- Line identity: Y_i = (l - b / m) * X_i + (m - a * l + b * l^2 / m)
    have hline : ∀ {x y : F}, y ^ 2 = x ^ 3 + a * x ^ 2 + b * x → y = l * x + m → x ≠ 0 →
        y * (1 - b / x ^ 2) = (l - b / m) * (x + a + b / x) + (m - a * l + b * l ^ 2 / m) := by
      intro x y heq hyl hx
      subst hyl; field_simp [hx, hm]; linear_combination -b * heq
    have hL1 := hline heq₁ hm_eq₁ hx₁
    have hL2 := hline heq₂ hm_eq₂ hx₂
    have hL_slope : (Y₁ - Y₂) / (X₁ - X₂) = l - b / m := by
      have h1 : Y₁ = (l - b / m) * X₁ + (m - a * l + b * l ^ 2 / m) := hL1
      have h2 : Y₂ = (l - b / m) * X₂ + (m - a * l + b * l ^ 2 / m) := hL2
      rw [h1, h2, div_eq_iff (sub_ne_zero.mpr hXne)]
      ring
    have hxy_ne : ¬(x₁ = x₂ ∧ y₁ = (sCurve a b).toAffine.negY x₂ y₂) := fun h => hxeq h.1
    have hXY_ne : ¬(X₁ = X₂ ∧ Y₁ = (sCurve (-2 * a) (a ^ 2 - 4 * b)).toAffine.negY X₂ Y₂) :=
      fun h => hXne h.1
    rw [WeierstrassCurve.Affine.Point.add_some hxy_ne]
    have haddx : (sCurve a b).toAffine.addX x₁ x₂ ((sCurve a b).toAffine.slope x₁ x₂ y₁ y₂) = x₃ := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne hxeq]
      simp [WeierstrassCurve.Affine.addX, sCurve, x₃, l]
    have haddy : (sCurve a b).toAffine.addY x₁ x₂ y₁ ((sCurve a b).toAffine.slope x₁ x₂ y₁ y₂) =
        -(l * x₃ + m) := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne hxeq]
      simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, sCurve, zero_mul, add_zero,
        sub_zero]
      rw [show (y₁ - y₂) / (x₁ - x₂) = l from rfl, show l ^ 2 - a - x₁ - x₂ = x₃ from rfl]
      simp only [m]; ring
    simp only [velu2, dif_neg hx₁, dif_neg hx₂, haddx, dif_neg hx₃_ne, haddy]
    have hXY_ne' : ¬(x₁ + a + b / x₁ = x₂ + a + b / x₂ ∧
        y₁ * (1 - b / x₁ ^ 2) =
          (sCurve (-2 * a) (a ^ 2 - 4 * b)).toAffine.negY (x₂ + a + b / x₂)
            (y₂ * (1 - b / x₂ ^ 2))) := hXY_ne
    rw [WeierstrassCurve.Affine.Point.add_some hXY_ne', WeierstrassCurve.Affine.Point.some.injEq]
    change _ = (sCurve (-2 * a) (a ^ 2 - 4 * b)).toAffine.addX X₁ X₂
        ((sCurve (-2 * a) (a ^ 2 - 4 * b)).toAffine.slope X₁ X₂ Y₁ Y₂) ∧
      _ = (sCurve (-2 * a) (a ^ 2 - 4 * b)).toAffine.addY X₁ X₂ Y₁
        ((sCurve (-2 * a) (a ^ 2 - 4 * b)).toAffine.slope X₁ X₂ Y₁ Y₂)
    rw [WeierstrassCurve.Affine.slope_of_X_ne hXne, hL_slope]
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, sCurve, zero_mul, add_zero,
      sub_zero]
    -- Vieta sum of x1, x2, x3: x1 + x2 + x3 = l^2 - a, x1*x2 + x1*x3 + x2*x3 = b - 2*l*m, x1*x2*x3 = m^2
    have hv1 : x₁ + x₂ + x₃ = l ^ 2 - a := by simp only [x₃]; ring
    have hv2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = b - 2 * l * m := by
      have h1 : x₁ ^ 3 + a * x₁ ^ 2 + b * x₁ - (l * x₁ + m) ^ 2 = 0 := by rw [← hm_eq₁, heq₁, sub_self]
      have h2 : x₂ ^ 3 + a * x₂ ^ 2 + b * x₂ - (l * x₂ + m) ^ 2 = 0 := by rw [← hm_eq₂, heq₂, sub_self]
      have hdiff : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a * (x₁ + x₂) + b - l ^ 2 * (x₁ + x₂) - 2 * l * m) = 0 := by
        linear_combination h1 - h2
      have hfac := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hxeq)
      linear_combination -hfac + (x₁ + x₂) * hv1
    have hX3 : x₃ + a + b / x₃ = (l - b / m) ^ 2 - -2 * a - X₁ - X₂ :=
      velu2_vieta_X3 hx₁ hx₂ hx₃_ne hm hv1 hv2 hprod_x
    refine ⟨hX3, ?_⟩
    have heq₃ : (l * x₃ + m) ^ 2 = x₃ ^ 3 + a * x₃ ^ 2 + b * x₃ :=
      velu2_vieta_eq3 hv1 hv2 hprod_x
    have hL3 := hline heq₃ rfl hx₃_ne
    rw [← hX3]
    linear_combination -hL3 + hL1

private lemma velu2_dual_comp {F : Type*} [Field F] [CharZero F] [DecidableEq F] (a b : F)
    (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    let hb' : a ^ 2 - 4 * b ≠ 0 := hd
    let hd' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
      rw [show (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b by ring]
      exact mul_ne_zero (by norm_num) hb
    let Cscale : WeierstrassCurve.VariableChange F := ⟨Units.mk0 2 two_ne_zero, 0, 0, 0⟩
    ∀ P : (sCurve a b).toAffine.Point,
      (pointVarChange (sCurve (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b))) Cscale
          (velu2 (-2 * a) (a ^ 2 - 4 * b) hb' hd' (velu2 a b hb hd P))) =
        (Equiv.cast (congrArg (fun W : WeierstrassCurve F => W.toAffine.Point) (by
          ext <;> simp [Cscale, sCurve, WeierstrassCurve.variableChange_def] <;> ring))).symm (2 • P) := by
  intro hb' hd' Cscale P
  have hcurve : Cscale • sCurve (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) = sCurve a b := by
    ext <;> simp [Cscale, sCurve, WeierstrassCurve.variableChange_def] <;> ring
  rw [two_nsmul]
  apply (Equiv.cast (congrArg (fun W : WeierstrassCurve F => W.toAffine.Point) hcurve)).injective
  rw [Equiv.apply_symm_apply]
  rcases P with _ | ⟨x, y, h⟩
  · change Equiv.cast (congrArg (fun W : WeierstrassCurve F => W.toAffine.Point) hcurve)
        (pointVarChange _ Cscale (velu2 (-2 * a) (a ^ 2 - 4 * b) hb' hd' (velu2 a b hb hd 0))) =
      0 + 0
    simp only [velu2, map_zero, add_zero]
    exact cast_point_zero hcurve
  by_cases hx : x = 0
  · have hP : WeierstrassCurve.Affine.Point.some x y h = sCurveKer a b hb hd := by
      have hy : y = 0 := by
        have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
        simp only [sCurve, hx, zero_mul, add_zero, zero_pow (by norm_num : 3 ≠ 0),
          zero_pow (by norm_num : 2 ≠ 0), mul_zero] at heq
        exact eq_zero_of_pow_eq_zero heq
      simp only [sCurveKer, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx, hy⟩
    have h2 : sCurveKer a b hb hd + sCurveKer a b hb hd = 0 :=
      WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by simp [WeierstrassCurve.Affine.negY, sCurve])
    rw [hP, h2, (velu2_ker a b hb hd _).mpr (Or.inr rfl)]
    simp only [velu2, map_zero]
    exact cast_point_zero hcurve
  have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
  simp only [sCurve, zero_mul, add_zero] at heq
  rcases elim_y_pows heq with ⟨hy2, hy3, hy4, hy5, hy6, hy7, hy8⟩
  by_cases hy : y = 0
  · have hX0 : x + a + b / x = 0 := by
      have h1 : x * (x ^ 2 + a * x + b) = 0 := by rw [hy, zero_pow two_ne_zero] at heq; linear_combination -heq
      have h2 := (mul_eq_zero.mp h1).resolve_left hx
      field_simp [hx]; linear_combination h2
    have hPP : WeierstrassCurve.Affine.Point.some x y h + WeierstrassCurve.Affine.Point.some x y h = 0 :=
      WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by simp [WeierstrassCurve.Affine.negY, sCurve, hy])
    rw [hPP]
    simp only [velu2, dif_neg hx, dif_pos hX0, map_zero]
    exact cast_point_zero hcurve
  have hXne : x + a + b / x ≠ 0 := by
    intro h0
    have h1 : x ^ 2 + a * x + b = 0 := by field_simp [hx] at h0; linear_combination h0
    have hy2' : y ^ 2 = 0 := by linear_combination heq + x * h1
    exact hy (eq_zero_of_pow_eq_zero hy2')
  have hy_ne : y ≠ -y := fun hneg => hy (by linear_combination hneg / 2)
  have hxy_ne : ¬(x = x ∧ y = (sCurve a b).toAffine.negY x y) := by
    simp [WeierstrassCurve.Affine.negY, sCurve, hy_ne]
  rw [WeierstrassCurve.Affine.Point.add_some hxy_ne]
  simp only [velu2, dif_neg hx, dif_neg hXne]
  have hsl : (sCurve a b).toAffine.slope x x y y = (3 * x ^ 2 + 2 * a * x + b) / (2 * y) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by simp [WeierstrassCurve.Affine.negY, sCurve, hy_ne])]
    simp only [WeierstrassCurve.Affine.negY, sCurve, zero_mul, sub_zero]; ring
  have hXeq : x + a + b / x = y ^ 2 / x ^ 2 := by field_simp [hx]; linear_combination -heq
  refine cast_pointVarChange_some_eq hcurve ?_ ?_ <;>
    (rw [hsl]; simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, sCurve, Cscale, Units.val_mk0,
      zero_mul, add_zero, sub_zero])
  · rw [hXeq]; field_simp [hx, hy]; ring_nf; simp only [hy2, hy4]; ring
  · rw [hXeq]; field_simp [hx, hy]; ring_nf; simp only [hy2, hy3, hy4, hy5, hy6, hy7, hy8]; ring

private lemma tate_pair_props (p : ℕ) [hp : Fact p.Prime] :
    (tateI1Curve p).HasSplitMultiplicativeReduction ℤ_[p] ∧
    (tateI2Curve p).HasSplitMultiplicativeReduction ℤ_[p] ∧
    (tateI1Curve p).localPolynomial ℤ_[p] = 1 - Polynomial.X ∧
    (tateI2Curve p).localPolynomial ℤ_[p] = 1 - Polynomial.X ∧
    IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (tateI1Curve p).Δ = WithZero.exp (-1 : ℤ) ∧
    IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (tateI2Curve p).Δ = WithZero.exp (-2 : ℤ) ∧
    IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (tateI1Curve p).j = WithZero.exp (1 : ℤ) ∧
    IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (tateI2Curve p).j = WithZero.exp (2 : ℤ) ∧
    (tateI1Curve p).j ≠ (tateI2Curve p).j ∧
    (¬ ∃ C : WeierstrassCurve.VariableChange ℚ_[p], C • tateI1Curve p = tateI2Curve p) ∧
    tateIsoPhi p 0 = 0 ∧
    (∀ P Q : (tateI2Curve p).toAffine.Point,
      tateIsoPhi p (P + Q) = tateIsoPhi p P + tateIsoPhi p Q) ∧
    tateIsoPsi p 0 = 0 ∧
    (∀ P Q : (tateI1Curve p).toAffine.Point,
      tateIsoPsi p (P + Q) = tateIsoPsi p P + tateIsoPsi p Q) ∧
    (∀ P : (tateI2Curve p).toAffine.Point, tateIsoPsi p (tateIsoPhi p P) = 2 • P) ∧
    (∀ Q : (tateI1Curve p).toAffine.Point, tateIsoPhi p (tateIsoPsi p Q) = 2 • Q) ∧
    tateKerI2 p ≠ 0 ∧
    (∀ P : (tateI2Curve p).toAffine.Point, tateIsoPhi p P = 0 ↔ P = 0 ∨ P = tateKerI2 p) ∧
    tateKerI1 p ≠ 0 ∧
    (∀ Q : (tateI1Curve p).toAffine.Point, tateIsoPsi p Q = 0 ↔ Q = 0 ∨ Q = tateKerI1 p) := by
  let v := IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
  -- Reduction types and valuations for tateI1Curve p and tateI2Curve p
  let I1_int : WeierstrassCurve ℤ_[p] := ⟨1, 0, 0, -4 * (p : ℤ_[p]), -(p : ℤ_[p])⟩
  let I2_int : WeierstrassCurve ℤ_[p] := ⟨1, 0, 0, (p : ℤ_[p]), 0⟩
  have hI1_eq : tateI1Curve p = I1_int⁄ℚ_[p] := by
    ext <;> simp only [tateI1Curve, I1_int, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      map_zero, map_one, map_neg, map_mul, map_ofNat, map_natCast]
  have hI2_eq : tateI2Curve p = I2_int⁄ℚ_[p] := by
    ext <;> simp [tateI2Curve, I2_int, WeierstrassCurve.baseChange]
  have hInt1 : (tateI1Curve p).IsIntegral ℤ_[p] := ⟨⟨I1_int, hI1_eq⟩⟩
  have hInt2 : (tateI2Curve p).IsIntegral ℤ_[p] := ⟨⟨I2_int, hI2_eq⟩⟩
  have hc4_1 : (tateI1Curve p).c₄ = 1 + (192 : ℤ) * (p : ℚ_[p]) := by
    simp [tateI1Curve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
  have hc4_2 : (tateI2Curve p).c₄ = 1 + (-48 : ℤ) * (p : ℚ_[p]) := by
    simp [tateI2Curve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
  have hΔ_1 : (tateI1Curve p).Δ = (p : ℚ_[p]) * (1 + (-64 : ℤ) * (p : ℚ_[p])) ^ 2 := by
    simp [tateI1Curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  have hΔ_2 : (tateI2Curve p).Δ = (p : ℚ_[p]) ^ 2 * (1 + (-64 : ℤ) * (p : ℚ_[p])) := by
    simp [tateI2Curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  have hvc4_1 : v (tateI1Curve p).c₄ = 1 := by rw [hc4_1]; exact padic_val_one_add_mul_p p 192
  have hvc4_2 : v (tateI2Curve p).c₄ = 1 := by rw [hc4_2]; exact padic_val_one_add_mul_p p (-48)
  have hvΔ_1 : v (tateI1Curve p).Δ = WithZero.exp (-1 : ℤ) := by
    rw [hΔ_1, map_mul, map_pow, padic_val_p p, padic_val_one_add_mul_p p (-64), one_pow, mul_one]
  have hvΔ_2 : v (tateI2Curve p).Δ = WithZero.exp (-2 : ℤ) := by
    rw [hΔ_2, map_mul, map_pow, padic_val_p p, padic_val_one_add_mul_p p (-64), mul_one,
      ← WithZero.exp_nsmul]
    norm_num
  have hvj_1 : v (tateI1Curve p).j = WithZero.exp (1 : ℤ) := by
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', map_mul, map_pow,
      map_inv₀, hvc4_1, hvΔ_1, one_pow, mul_one, ← WithZero.exp_neg]; norm_num
  have hvj_2 : v (tateI2Curve p).j = WithZero.exp (2 : ℤ) := by
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', map_mul, map_pow,
      map_inv₀, hvc4_2, hvΔ_2, one_pow, mul_one, ← WithZero.exp_neg]; norm_num
  have hMin1 : (tateI1Curve p).IsMinimal ℤ_[p] :=
    isMinimal_of_val_Δ_gt_exp_neg_twelve p (tateI1Curve p)
      (by rw [hvΔ_1]; exact WithZero.exp_lt_exp.mpr (by omega))
  have hMin2 : (tateI2Curve p).IsMinimal ℤ_[p] :=
    isMinimal_of_val_Δ_gt_exp_neg_twelve p (tateI2Curve p)
      (by rw [hvΔ_2]; exact WithZero.exp_lt_exp.mpr (by omega))
  have hsplit_X2X : (Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod p)).Splits := by
    rw [show (Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod p)) =
      Polynomial.X * (Polynomial.X + Polynomial.C 1) by simp [sq]; ring]
    exact Polynomial.Splits.X.mul (Polynomial.Splits.X_add_C 1)
  have hsplit1 : (tateI1Curve p).HasSplitMultiplicativeReduction ℤ_[p] := by
    rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
    refine ⟨⟨by rw [hvΔ_1]; exact WithZero.exp_lt_exp.mpr (by omega), hvc4_1⟩, ?_⟩
    rw [integralModel_eq_of_isIntegral p I1_int (tateI1Curve p) hI1_eq, splits_over_residue_iff_zmod]
    have hpoly : Polynomial.map (PadicInt.toZMod (p := p))
        (Polynomial.C I1_int.c₄ * Polynomial.X ^ 2 +
          Polynomial.C (I1_int.a₁ * I1_int.c₄) * Polynomial.X -
          Polynomial.C (54 * I1_int.b₆ - 3 * I1_int.b₂ * I1_int.b₄ + I1_int.a₂ * I1_int.c₄)) =
        Polynomial.X ^ 2 + Polynomial.X := by
      have hpz : PadicInt.toZMod (p := p) (p : ℤ_[p]) = 0 := by simp
      simp [I1_int, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, hpz]
    rw [hpoly]; exact hsplit_X2X
  have hsplit2 : (tateI2Curve p).HasSplitMultiplicativeReduction ℤ_[p] := by
    rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
    refine ⟨⟨by rw [hvΔ_2]; exact WithZero.exp_lt_exp.mpr (by omega), hvc4_2⟩, ?_⟩
    rw [integralModel_eq_of_isIntegral p I2_int (tateI2Curve p) hI2_eq, splits_over_residue_iff_zmod]
    have hpoly : Polynomial.map (PadicInt.toZMod (p := p))
        (Polynomial.C I2_int.c₄ * Polynomial.X ^ 2 +
          Polynomial.C (I2_int.a₁ * I2_int.c₄) * Polynomial.X -
          Polynomial.C (54 * I2_int.b₆ - 3 * I2_int.b₂ * I2_int.b₄ + I2_int.a₂ * I2_int.c₄)) =
        Polynomial.X ^ 2 + Polynomial.X := by
      have hpz : PadicInt.toZMod (p := p) (p : ℤ_[p]) = 0 := by simp
      simp [I2_int, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, hpz]
    rw [hpoly]; exact hsplit_X2X
  have hjne : (tateI1Curve p).j ≠ (tateI2Curve p).j := by
    intro h
    have hv := congrArg v h
    rw [hvj_1, hvj_2] at hv
    have := WithZero.exp_injective hv
    omega
  have hnoiso : ¬ ∃ C : WeierstrassCurve.VariableChange ℚ_[p], C • tateI1Curve p = tateI2Curve p := by
    rintro ⟨C, hC⟩
    have : (C • tateI1Curve p).j = (tateI2Curve p).j := by simp_rw [hC]
    rw [WeierstrassCurve.variableChange_j] at this
    exact hjne this
  -- Connect tateIsoPhi and tateIsoPsi to velu2 via pointVarChange C2 and C1!
  let C₂ : WeierstrassCurve.VariableChange ℚ_[p] :=
    ⟨Units.mk0 ((1 : ℚ_[p]) / 2) (by norm_num), 0, -(1 : ℚ_[p]) / 2, 0⟩
  let C₁ : WeierstrassCurve.VariableChange ℚ_[p] :=
    ⟨Units.mk0 ((1 : ℚ_[p]) / 2) (by norm_num), -(1 : ℚ_[p]) / 4, -(1 : ℚ_[p]) / 2, (1 : ℚ_[p]) / 8⟩
  have hC2_eq : C₂ • tateI2Curve p = sCurve (1 : ℚ_[p]) (16 * (p : ℚ_[p])) := by
    ext <;> simp only [C₂, tateI2Curve, sCurve, WeierstrassCurve.variableChange_def,
      Units.val_inv_eq_inv_val, Units.val_mk0] <;> ring
  have hC1_eq : C₁ • tateI1Curve p = sCurve (-2 * (1 : ℚ_[p])) ((1 : ℚ_[p]) ^ 2 - 4 * (16 * (p : ℚ_[p]))) := by
    ext <;> simp only [C₁, tateI1Curve, sCurve, WeierstrassCurve.variableChange_def,
      Units.val_inv_eq_inv_val, Units.val_mk0] <;> ring
  have hb : (16 : ℚ_[p]) * (p : ℚ_[p]) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hd : (1 : ℚ_[p]) ^ 2 - 4 * (16 * (p : ℚ_[p])) ≠ 0 := by
    intro h
    have h1 : (((1 : ℤ) - 64 * (p : ℤ) : ℤ) : ℚ_[p]) = 0 := by push_cast; linear_combination h
    have h2 := Int.cast_eq_zero.mp h1
    have hge := hp.out.two_le
    omega
  have hd' : (-2 * (1 : ℚ_[p])) ^ 2 - 4 * ((1 : ℚ_[p]) ^ 2 - 4 * (16 * (p : ℚ_[p]))) ≠ 0 := by
    rw [show (-2 * (1 : ℚ_[p])) ^ 2 - 4 * ((1 : ℚ_[p]) ^ 2 - 4 * (16 * (p : ℚ_[p]))) =
      16 * (16 * (p : ℚ_[p])) by ring]
    exact mul_ne_zero (by norm_num) hb
  let e₂ : (tateI2Curve p).toAffine.Point ≃+ (sCurve (1 : ℚ_[p]) (16 * (p : ℚ_[p]))).toAffine.Point :=
    (pointVarChange (tateI2Curve p) C₂).trans (AddEquiv.cast (by rw [hC2_eq]))
  let e₁ : (tateI1Curve p).toAffine.Point ≃+
      (sCurve (-2 * (1 : ℚ_[p])) ((1 : ℚ_[p]) ^ 2 - 4 * (16 * (p : ℚ_[p])))).toAffine.Point :=
    (pointVarChange (tateI1Curve p) C₁).trans (AddEquiv.cast (by rw [hC1_eq]))
  let Cscale : WeierstrassCurve.VariableChange ℚ_[p] := ⟨Units.mk0 2 two_ne_zero, 0, 0, 0⟩
  have hCscale_eq : Cscale • sCurve (-2 * (-2 * (1 : ℚ_[p])))
      ((-2 * (1 : ℚ_[p])) ^ 2 - 4 * ((1 : ℚ_[p]) ^ 2 - 4 * (16 * (p : ℚ_[p])))) =
      sCurve (1 : ℚ_[p]) (16 * (p : ℚ_[p])) := by
    ext <;> simp only [Cscale, sCurve, WeierstrassCurve.variableChange_def,
      Units.val_inv_eq_inv_val, Units.val_mk0] <;> ring
  let eScale : (sCurve (-2 * (-2 * (1 : ℚ_[p])))
        ((-2 * (1 : ℚ_[p])) ^ 2 - 4 * ((1 : ℚ_[p]) ^ 2 - 4 * (16 * (p : ℚ_[p]))))).toAffine.Point ≃+
      (sCurve (1 : ℚ_[p]) (16 * (p : ℚ_[p]))).toAffine.Point :=
    (pointVarChange _ Cscale).trans (AddEquiv.cast (by rw [hCscale_eq]))
  -- Check e1 (tateIsoPhi p P) = velu2 1 (16*p) (e2 P)
  have hphi_comm : ∀ P : (tateI2Curve p).toAffine.Point,
      e₁ (tateIsoPhi p P) = velu2 (1 : ℚ_[p]) (16 * (p : ℚ_[p])) hb hd (e₂ P) := by
    intro P
    rcases P with _ | ⟨x, y, h⟩
    · change e₁ (tateIsoPhi p 0) = velu2 (1 : ℚ_[p]) (16 * (p : ℚ_[p])) hb hd (e₂ 0)
      simp [tateIsoPhi, velu2]
    by_cases hx : x = 0
    · have h4x : ((C₂.u : ℚ_[p])⁻¹ ^ 2 * (x - C₂.r)) = 0 := by simp [C₂, hx]
      simp only [e₁, e₂, AddEquiv.trans_apply, tateIsoPhi, dif_pos hx, map_zero]
      rw [pointVarChange_some_rw, cast_addEquiv_some hC2_eq]
      simp only [velu2, dif_pos h4x]
    · have h4x : ((C₂.u : ℚ_[p])⁻¹ ^ 2 * (x - C₂.r)) ≠ 0 := by
        simp only [C₂, Units.val_mk0, sub_zero, one_div, inv_inv]
        exact mul_ne_zero (by norm_num) hx
      simp only [e₁, e₂, AddEquiv.trans_apply, tateIsoPhi, dif_neg hx]
      rw [pointVarChange_some_rw, pointVarChange_some_rw,
        cast_addEquiv_some hC1_eq, cast_addEquiv_some hC2_eq]
      simp only [velu2, dif_neg h4x, WeierstrassCurve.Affine.Point.some.injEq]
      simp only [C₁, C₂, Units.val_mk0]
      constructor <;> field_simp [hx] <;> ring
  -- Check e2 (tateIsoPsi p Q) = eScale (velu2 (-2) (1 - 64*p) (e1 Q))
  have hpsi_comm : ∀ Q : (tateI1Curve p).toAffine.Point,
      e₂ (tateIsoPsi p Q) =
        eScale (velu2 (-2 * (1 : ℚ_[p])) ((1 : ℚ_[p]) ^ 2 - 4 * (16 * (p : ℚ_[p]))) hd hd' (e₁ Q)) := by
    intro Q
    rcases Q with _ | ⟨X, Y, h⟩
    · change e₂ (tateIsoPsi p 0) =
        eScale (velu2 (-2 * (1 : ℚ_[p])) ((1 : ℚ_[p]) ^ 2 - 4 * (16 * (p : ℚ_[p]))) hd hd' (e₁ 0))
      simp [tateIsoPsi, velu2]
    by_cases hX : X + (1 : ℚ_[p]) / 4 = 0
    · have h4X : ((C₁.u : ℚ_[p])⁻¹ ^ 2 * (X - C₁.r)) = 0 := by
        simp only [C₁, Units.val_mk0]; linear_combination 4 * hX
      simp only [e₁, e₂, eScale, AddEquiv.trans_apply, tateIsoPsi, dif_pos hX, map_zero]
      rw [pointVarChange_some_rw, cast_addEquiv_some hC1_eq]
      simp only [velu2, dif_pos h4X, map_zero]
    · have h4X : ((C₁.u : ℚ_[p])⁻¹ ^ 2 * (X - C₁.r)) ≠ 0 := by
        have : (C₁.u : ℚ_[p])⁻¹ ^ 2 * (X - C₁.r) = 4 * (X + (1 : ℚ_[p]) / 4) := by
          simp only [C₁, Units.val_mk0]; ring
        rw [this]; exact mul_ne_zero (by norm_num) hX
      simp only [e₁, e₂, eScale, AddEquiv.trans_apply, tateIsoPsi, dif_neg hX]
      rw [pointVarChange_some_rw, pointVarChange_some_rw,
        cast_addEquiv_some hC2_eq, cast_addEquiv_some hC1_eq]
      simp only [velu2, dif_neg h4X]
      rw [pointVarChange_some_rw, cast_addEquiv_some hCscale_eq,
        WeierstrassCurve.Affine.Point.some.injEq]
      simp only [C₁, C₂, Cscale, Units.val_mk0]
      set t := X + (1 : ℚ_[p]) / 4
      have ht : t ≠ 0 := hX
      have hXeq : X = t - (1 : ℚ_[p]) / 4 := by simp [t]
      rw [hXeq]
      constructor <;> field_simp [ht] <;> ring
  have hphi_add : ∀ P Q : (tateI2Curve p).toAffine.Point,
      tateIsoPhi p (P + Q) = tateIsoPhi p P + tateIsoPhi p Q := by
    intro P Q
    apply e₁.injective
    rw [map_add, hphi_comm, hphi_comm, hphi_comm, map_add, velu2_add]
  have hpsi_add : ∀ P Q : (tateI1Curve p).toAffine.Point,
      tateIsoPsi p (P + Q) = tateIsoPsi p P + tateIsoPsi p Q := by
    intro P Q
    apply e₂.injective
    rw [map_add, hpsi_comm, hpsi_comm, hpsi_comm, map_add, velu2_add, map_add]
  have hpsi_phi : ∀ P : (tateI2Curve p).toAffine.Point,
      tateIsoPsi p (tateIsoPhi p P) = 2 • P := by
    intro P
    apply e₂.injective
    rw [hpsi_comm, hphi_comm, map_nsmul]
    have hcomp := velu2_dual_comp (1 : ℚ_[p]) (16 * (p : ℚ_[p])) hb hd (e₂ P)
    simp only [eScale, AddEquiv.trans_apply]
    rw [addEquiv_cast_eq_equiv_cast hCscale_eq, hcomp, Equiv.apply_symm_apply]
  have hphi_psi : ∀ Q : (tateI1Curve p).toAffine.Point,
      tateIsoPhi p (tateIsoPsi p Q) = 2 • Q := by
    intro Q
    apply e₁.injective
    rw [hphi_comm, hpsi_comm, map_nsmul]
    -- Use velu2_dual_comp for (-2, 1 - 64*p) composed with Cscale!
    let a' : ℚ_[p] := -2 * (1 : ℚ_[p])
    let b' : ℚ_[p] := (1 : ℚ_[p]) ^ 2 - 4 * (16 * (p : ℚ_[p]))
    have hcomp := velu2_dual_comp a' b' hd hd' (e₁ Q)
    have hCscale1_eq : Cscale • sCurve (-2 * (-2 * a')) ((-2 * a') ^ 2 - 4 * (a' ^ 2 - 4 * b')) =
        sCurve a' b' := by
      ext <;> simp only [Cscale, sCurve, WeierstrassCurve.variableChange_def,
        Units.val_inv_eq_inv_val, Units.val_mk0, a', b'] <;> ring
    -- Note velu2 1 (16p) (eScale R) = (pointVarChange Cscale) (velu2 4 (256p) R)!
    have hcomm_scale : ∀ R : (sCurve (-2 * a') (a' ^ 2 - 4 * b')).toAffine.Point,
        velu2 (1 : ℚ_[p]) (16 * (p : ℚ_[p])) hb hd (eScale R) =
          AddEquiv.cast (by rw [hCscale1_eq])
            (pointVarChange _ Cscale (velu2 (-2 * a') (a' ^ 2 - 4 * b') hd'
              (by rw [show (-2 * a') ^ 2 - 4 * (a' ^ 2 - 4 * b') = 16 * b' by ring]
                  exact mul_ne_zero (by norm_num) hd) R)) := by
      intro R
      rcases R with _ | ⟨x, y, h⟩
      · change velu2 (1 : ℚ_[p]) (16 * (p : ℚ_[p])) hb hd (eScale 0) =
          AddEquiv.cast (by rw [hCscale1_eq]) (pointVarChange _ Cscale (velu2 _ _ _ _ 0))
        simp only [map_zero, velu2]
      by_cases hx : x = 0
      · have hx' : ((Cscale.u : ℚ_[p])⁻¹ ^ 2 * (x - Cscale.r)) = 0 := by simp [Cscale, hx]
        simp only [eScale, AddEquiv.trans_apply]
        rw [pointVarChange_some_rw, cast_addEquiv_some hCscale_eq]
        simp only [velu2, dif_pos hx, dif_pos hx', map_zero]
      · have hx' : ((Cscale.u : ℚ_[p])⁻¹ ^ 2 * (x - Cscale.r)) ≠ 0 := by
          simp only [Cscale, Units.val_mk0, sub_zero]
          exact mul_ne_zero (by norm_num) hx
        simp only [eScale, AddEquiv.trans_apply]
        rw [pointVarChange_some_rw, cast_addEquiv_some hCscale_eq]
        simp only [velu2, dif_neg hx, dif_neg hx']
        rw [pointVarChange_some_rw, cast_addEquiv_some hCscale1_eq,
          WeierstrassCurve.Affine.Point.some.injEq]
        simp only [Cscale, Units.val_mk0, a', b']
        constructor <;> field_simp [hx] <;> ring
    rw [hcomm_scale, addEquiv_cast_eq_equiv_cast hCscale1_eq, hcomp, Equiv.apply_symm_apply]
  have hker2_iff : ∀ P : (tateI2Curve p).toAffine.Point,
      tateIsoPhi p P = 0 ↔ P = 0 ∨ P = tateKerI2 p := by
    intro P
    rcases P with _ | ⟨x, y, h⟩
    · exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
    · constructor
      · intro hP
        by_cases hx : x = 0
        · right
          have hy : y = 0 := by
            have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
            simp [tateI2Curve, hx] at heq
            exact heq
          simp only [tateKerI2, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx, hy⟩
        · simp [tateIsoPhi, hx] at hP
      · rintro (h0 | hk)
        · exact absurd h0 (WeierstrassCurve.Affine.Point.some_ne_zero _)
        · simp only [tateKerI2, WeierstrassCurve.Affine.Point.some.injEq] at hk
          simp [tateIsoPhi, hk.1]
  have hker1_iff : ∀ Q : (tateI1Curve p).toAffine.Point,
      tateIsoPsi p Q = 0 ↔ Q = 0 ∨ Q = tateKerI1 p := by
    intro Q
    rcases Q with _ | ⟨X, Y, h⟩
    · exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
    · constructor
      · intro hQ
        by_cases hX : X + (1 : ℚ_[p]) / 4 = 0
        · right
          have hXeq : X = -(1 : ℚ_[p]) / 4 := by linear_combination hX
          have hYeq : Y = (1 : ℚ_[p]) / 8 := by
            have heq := (WeierstrassCurve.Affine.equation_iff X Y).mp h.1
            simp only [tateI1Curve, one_mul, zero_mul, add_zero, hXeq] at heq
            have hsq : (Y - (1 : ℚ_[p]) / 8) ^ 2 = 0 := by linear_combination heq
            exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
          simp only [tateKerI1, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hXeq, hYeq⟩
        · simp only [tateIsoPsi, dif_neg hX] at hQ
          exact absurd hQ (WeierstrassCurve.Affine.Point.some_ne_zero _)
      · rintro (h0 | hk)
        · exact absurd h0 (WeierstrassCurve.Affine.Point.some_ne_zero _)
        · simp only [tateKerI1, WeierstrassCurve.Affine.Point.some.injEq] at hk
          have hX0 : X + (1 : ℚ_[p]) / 4 = 0 := by rw [hk.1]; ring
          simp only [tateIsoPsi, dif_pos hX0]
  exact ⟨hsplit1, hsplit2,
    localPolynomial_of_split_mult p (tateI1Curve p) hsplit1,
    localPolynomial_of_split_mult p (tateI2Curve p) hsplit2,
    hvΔ_1, hvΔ_2, hvj_1, hvj_2, hjne, hnoiso,
    rfl, hphi_add, rfl, hpsi_add, hpsi_phi, hphi_psi,
    WeierstrassCurve.Affine.Point.some_ne_zero _, hker2_iff,
    WeierstrassCurve.Affine.Point.some_ne_zero _, hker1_iff⟩

private lemma part4 :
    ∀ (p : ℕ) [Fact p.Prime],
      (∀ (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic] [W.IsMinimal ℤ_[p]]
        (C : WeierstrassCurve.VariableChange ℚ_[p]) [(C • W).IsMinimal ℤ_[p]],
        IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
          (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (C.u : ℚ_[p]) = 1 ∧
        IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
          (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) C.r ≤ 1 ∧
        IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
          (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) C.s ≤ 1 ∧
        IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
          (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) C.t ≤ 1 ∧
        (W.HasGoodReduction ℤ_[p] ↔ (C • W).HasGoodReduction ℤ_[p]) ∧
        (W.HasMultiplicativeReduction ℤ_[p] ↔ (C • W).HasMultiplicativeReduction ℤ_[p]) ∧
        (W.HasSplitMultiplicativeReduction ℤ_[p] ↔ (C • W).HasSplitMultiplicativeReduction ℤ_[p]) ∧
        (W.HasAdditiveReduction ℤ_[p] ↔ (C • W).HasAdditiveReduction ℤ_[p])) ∧
      ((goodCurve p).HasGoodReduction ℤ_[p] ∧
        (goodCurve p).localPolynomial ℤ_[p] =
          1 - Polynomial.C ((p : ℤ) + 1 -
                (Nat.card (((goodCurve p).minimal ℤ_[p]).reduction ℤ_[p]).toAffine.Point : ℤ)) *
              Polynomial.X +
            Polynomial.C (p : ℤ) * Polynomial.X ^ 2) ∧
      (∃ a₂ : ℤ,
        (nonsplitCurve p a₂).HasMultiplicativeReduction ℤ_[p] ∧
        ¬ (nonsplitCurve p a₂).HasSplitMultiplicativeReduction ℤ_[p] ∧
        (nonsplitCurve p a₂).localPolynomial ℤ_[p] = 1 + Polynomial.X) ∧
      ((addPotMultCurve p).HasAdditiveReduction ℤ_[p] ∧
        (addPotMultCurve p).localPolynomial ℤ_[p] = 1 ∧
        1 < IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
          (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (addPotMultCurve p).j) ∧
      ((addPotGoodCurve p).HasAdditiveReduction ℤ_[p] ∧
        (addPotGoodCurve p).localPolynomial ℤ_[p] = 1 ∧
        IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
          (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (addPotGoodCurve p).j ≤ 1) ∧
      ((tateI1Curve p).HasSplitMultiplicativeReduction ℤ_[p] ∧
        (tateI2Curve p).HasSplitMultiplicativeReduction ℤ_[p] ∧
        (tateI1Curve p).localPolynomial ℤ_[p] = 1 - Polynomial.X ∧
        (tateI2Curve p).localPolynomial ℤ_[p] = 1 - Polynomial.X ∧
        IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
          (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (tateI1Curve p).Δ = WithZero.exp (-1 : ℤ) ∧
        IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
          (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (tateI2Curve p).Δ = WithZero.exp (-2 : ℤ) ∧
        IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
          (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (tateI1Curve p).j = WithZero.exp (1 : ℤ) ∧
        IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
          (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (tateI2Curve p).j = WithZero.exp (2 : ℤ) ∧
        (tateI1Curve p).j ≠ (tateI2Curve p).j ∧
        (¬ ∃ C : WeierstrassCurve.VariableChange ℚ_[p], C • tateI1Curve p = tateI2Curve p) ∧
        tateIsoPhi p 0 = 0 ∧
        (∀ P Q : (tateI2Curve p).toAffine.Point,
          tateIsoPhi p (P + Q) = tateIsoPhi p P + tateIsoPhi p Q) ∧
        tateIsoPsi p 0 = 0 ∧
        (∀ P Q : (tateI1Curve p).toAffine.Point,
          tateIsoPsi p (P + Q) = tateIsoPsi p P + tateIsoPsi p Q) ∧
        (∀ P : (tateI2Curve p).toAffine.Point, tateIsoPsi p (tateIsoPhi p P) = 2 • P) ∧
        (∀ Q : (tateI1Curve p).toAffine.Point, tateIsoPhi p (tateIsoPsi p Q) = 2 • Q) ∧
        tateKerI2 p ≠ 0 ∧
        (∀ P : (tateI2Curve p).toAffine.Point, tateIsoPhi p P = 0 ↔ P = 0 ∨ P = tateKerI2 p) ∧
        tateKerI1 p ≠ 0 ∧
        (∀ Q : (tateI1Curve p).toAffine.Point, tateIsoPsi p Q = 0 ↔ Q = 0 ∨ Q = tateKerI1 p)) := by
  intro p _
  exact ⟨fun W _ _ C _ => silverman_minimal_change p W C,
    goodCurve_props p, nonsplitCurve_props p, addPotMultCurve_props p, addPotGoodCurve_props p,
    tate_pair_props p⟩

end

end Mo357042Proof

open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_357042.main :=
  ⟨Mo357042Proof.part1, Mo357042Proof.part2, Mo357042Proof.part3, Mo357042Proof.part4⟩

