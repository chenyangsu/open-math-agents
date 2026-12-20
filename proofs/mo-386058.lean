import OMAStatements.S_mo_386058

namespace MO386058Disproof

open OMA.S_mo_386058 MeasureTheory TensorProduct

section PadicHelpers

variable (p : ℕ) [hp : Fact p.Prime]

lemma padic_p_pos : (0 : ℝ) < (p : ℝ) := by
  exact_mod_cast hp.out.pos

lemma padic_p_gt_one : (1 : ℝ) < (p : ℝ) := by
  exact_mod_cast hp.out.one_lt

lemma padic_p_ne_zero : (p : ℚ_[p]) ≠ 0 := by
  exact_mod_cast hp.out.ne_zero

lemma padic_norm_add_le_max (x y : ℚ_[p]) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  have h := IsUltrametricDist.dist_triangle_max x 0 (-y)
  simpa [dist_eq_norm, sub_zero, zero_sub, sub_neg_eq_add, norm_neg] using h

lemma padic_norm_sub_le_max (x y : ℚ_[p]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using padic_norm_add_le_max p x (-y)

lemma padic_norm_nat_le_one (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (padic_norm_add_le_max p (k : ℚ_[p]) 1).trans (max_le ih (by simp))

lemma padic_norm_int_le_one (n : ℤ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  cases n with
  | ofNat k => exact padic_norm_nat_le_one p k
  | negSucc k =>
    rw [Int.cast_negSucc, norm_neg]
    exact padic_norm_nat_le_one p (k + 1)

lemma padic_norm_zpow_p (k : ℤ) : ‖(p : ℚ_[p]) ^ k‖ = (p : ℝ) ^ (-k) := by
  rw [norm_zpow, Padic.norm_p, inv_zpow', zpow_neg]

lemma padic_norm_pow_p (n : ℕ) : ‖(p : ℚ_[p]) ^ n‖ = (p : ℝ) ^ (-(n : ℤ)) := by
  have := padic_norm_zpow_p p (n : ℤ)
  simp only [zpow_natCast] at this
  exact this

lemma padic_norm_le_one_iff_lt_p (x : ℚ_[p]) : ‖x‖ ≤ 1 ↔ ‖x‖ < (p : ℝ) := by
  constructor
  · intro hx
    exact lt_of_le_of_lt hx (padic_p_gt_one p)
  · intro hx
    by_cases h0 : x = 0
    · simp [h0]
    · rw [Padic.norm_eq_zpow_neg_valuation h0] at hx ⊢
      have hp1 : (1 : ℝ) < (p : ℝ) := padic_p_gt_one p
      have hlt : -x.valuation < 1 := by
        by_contra h
        push Not at h
        have hle : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ (-x.valuation) :=
          zpow_le_zpow_right₀ hp1.le h
        rw [zpow_one] at hle
        linarith
      have hle0 : -x.valuation ≤ 0 := by omega
      calc (p : ℝ) ^ (-x.valuation) ≤ (p : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ hp1.le hle0
        _ = 1 := zpow_zero _

lemma padic_exists_fin_approx (k : ℕ) (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) :
    ∃ j : Fin (p ^ k), ‖x - (j : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
  let z : ℤ_[p] := ⟨x, hx⟩
  let r : ZMod (p ^ k) := PadicInt.toZModPow k z
  refine ⟨⟨r.val, ZMod.val_lt r⟩, ?_⟩
  have hmem : z - (r.val : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow k) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at hmem
  change ‖((z - (r.val : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ ≤ _ at hmem
  rw [PadicInt.coe_sub, PadicInt.coe_natCast] at hmem
  simpa [z] using hmem

lemma padic_norm_nat_eq_one_of_not_dvd (n : ℕ) (hnd : ¬ p ∣ n) : ‖(n : ℚ_[p])‖ = 1 := by
  have hn0 : (n : ℚ_[p]) ≠ 0 := by
    have : n ≠ 0 := fun h => hnd (h ▸ dvd_zero p)
    exact_mod_cast this
  rw [Padic.norm_eq_zpow_neg_valuation hn0]
  have hv : Padic.valuation (n : ℚ_[p]) = 0 := by
    rw [Padic.valuation_natCast]
    exact_mod_cast padicValNat.eq_zero_of_not_dvd hnd
  simp [hv]

lemma padic_norm_sub_nat_le_pow_iff (k : ℕ) (a b : ℕ) (ha : a < p ^ k) (hb : b < p ^ k) :
    ‖((b : ℚ_[p]) - (a : ℚ_[p]))‖ ≤ (p : ℝ) ^ (-(k : ℤ)) ↔ a = b := by
  constructor
  · intro h
    let za : ℤ_[p] := (a : ℤ_[p])
    let zb : ℤ_[p] := (b : ℤ_[p])
    have hmem : zb - za ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
      rw [← PadicInt.norm_le_pow_iff_mem_span_pow]
      change ‖((zb - za : ℤ_[p]) : ℚ_[p])‖ ≤ _
      simpa [za, zb] using h
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub] at hmem
    have heq : (b : ZMod (p ^ k)) = (a : ZMod (p ^ k)) := by
      simpa [za, zb, sub_eq_zero] using hmem
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hb, ZMod.val_natCast_of_lt ha] at hval
    exact hval.symm
  · rintro rfl
    simp

lemma padic_norm_eq_zpow_of_ne_zero (x : ℚ_[p]) (hx : x ≠ 0) :
    ∃ k : ℤ, ‖x‖ = (p : ℝ) ^ k :=
  ⟨-x.valuation, Padic.norm_eq_zpow_neg_valuation hx⟩

lemma padic_exists_unit_of_norm_eq_zpow (x : ℚ_[p]) (k : ℤ) (hx : ‖x‖ = (p : ℝ) ^ k) :
    ‖x * (p : ℚ_[p]) ^ k‖ = 1 ∧ ‖(x * (p : ℚ_[p]) ^ k)⁻¹‖ = 1 := by
  have h1 : ‖x * (p : ℚ_[p]) ^ k‖ = 1 := by
    rw [norm_mul, hx, padic_norm_zpow_p, ← zpow_add₀ (padic_p_pos p).ne', add_neg_cancel, zpow_zero]
  exact ⟨h1, by rw [norm_inv, h1, inv_one]⟩

end PadicHelpers

section Subgroups

variable (p : ℕ) [hp : Fact p.Prime]

/-- `K₀ = SL₂(ℤ_p)`. -/
def K₀ : Subgroup (G p) where
  carrier := {g | ∀ i j : Fin 2, ‖g.1 i j‖ ≤ 1}
  mul_mem' := by
    intro a b ha hb i j
    change ‖(a.1 * b.1) i j‖ ≤ 1
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    refine (padic_norm_add_le_max p _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact mul_le_one₀ (ha i 0) (norm_nonneg _) (hb 0 j)
    · rw [norm_mul]
      exact mul_le_one₀ (ha i 1) (norm_nonneg _) (hb 1 j)
  one_mem' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  inv_mem' := by
    intro a ha i j
    change ‖(a⁻¹).1 i j‖ ≤ 1
    have hinv : (a⁻¹).1 = a.1.adjugate := Matrix.SpecialLinearGroup.coe_inv a
    rw [hinv]
    fin_cases i <;> fin_cases j
    · simpa [Matrix.adjugate_fin_two] using ha 1 1
    · simpa [Matrix.adjugate_fin_two] using ha 0 1
    · simpa [Matrix.adjugate_fin_two] using ha 1 0
    · simpa [Matrix.adjugate_fin_two] using ha 0 0

lemma isOpen_K₀ : IsOpen (K₀ p : Set (G p)) := by
  have hsub : (K₀ p : Set (G p)) =
      Subtype.val ⁻¹' {M : Matrix (Fin 2) (Fin 2) ℚ_[p] | ∀ i j, ‖M i j‖ < (p : ℝ)} := by
    ext g
    change (∀ i j : Fin 2, ‖g.1 i j‖ ≤ 1) ↔ (∀ i j : Fin 2, ‖g.1 i j‖ < (p : ℝ))
    constructor <;> intro h i j
    · exact (padic_norm_le_one_iff_lt_p p _).mp (h i j)
    · exact (padic_norm_le_one_iff_lt_p p _).mpr (h i j)
  rw [hsub]
  refine IsOpen.preimage continuous_subtype_val ?_
  have heq : {M : Matrix (Fin 2) (Fin 2) ℚ_[p] | ∀ i j, ‖M i j‖ < (p : ℝ)} =
      ⋂ i : Fin 2, ⋂ j : Fin 2, (fun M : Matrix (Fin 2) (Fin 2) ℚ_[p] => M i j) ⁻¹'
        Metric.ball (0 : ℚ_[p]) (p : ℝ) := by
    ext M
    simp [Metric.mem_ball, dist_zero_right]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    Metric.isOpen_ball.preimage ((continuous_apply j).comp (continuous_apply i))

lemma isCompact_K₀ : IsCompact (K₀ p : Set (G p)) := by
  have hind : Topology.IsInducing (Subtype.val : G p → Matrix (Fin 2) (Fin 2) ℚ_[p]) := ⟨rfl⟩
  refine hind.isCompact_iff.mpr ?_
  have himg : Subtype.val '' (K₀ p : Set (G p)) =
      (Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 => Metric.closedBall (0 : ℚ_[p]) 1) ∩
      {M : Matrix (Fin 2) (Fin 2) ℚ_[p] | M.det = 1} := by
    ext M
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨?_, g.2⟩
      intro i _ j _
      simpa [Metric.mem_closedBall, dist_zero_right] using hg i j
    · rintro ⟨hM, hdet⟩
      refine ⟨⟨M, hdet⟩, ?_, rfl⟩
      intro i j
      simpa [Metric.mem_closedBall, dist_zero_right] using hM i (Set.mem_univ _) j (Set.mem_univ _)
  rw [himg]
  have hbox : IsCompact
      (Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 => Metric.closedBall (0 : ℚ_[p]) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℚ_[p]) 1
  have hclosed : IsClosed {M : Matrix (Fin 2) (Fin 2) ℚ_[p] | M.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  exact hbox.inter_right hclosed

/-- Outer automorphism `α(g) = diag(p, 1) * g * diag(p⁻¹, 1)` of `SL₂(ℚ_p)`. -/
noncomputable def alphaFun (g : G p) : G p :=
  ⟨!![g.1 0 0, (p : ℚ_[p]) * g.1 0 1; (p : ℚ_[p])⁻¹ * g.1 1 0, g.1 1 1], by
    have hp0 : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero p
    have hdet : g.1.det = 1 := g.2
    rw [Matrix.det_fin_two] at hdet
    rw [Matrix.det_fin_two_of]
    calc g.1 0 0 * g.1 1 1 - (p : ℚ_[p]) * g.1 0 1 * ((p : ℚ_[p])⁻¹ * g.1 1 0)
        = g.1 0 0 * g.1 1 1 - ((p : ℚ_[p]) * (p : ℚ_[p])⁻¹) * (g.1 0 1 * g.1 1 0) := by ring
      _ = g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 := by rw [mul_inv_cancel₀ hp0, one_mul]
      _ = 1 := hdet⟩

noncomputable def alphaInvFun (g : G p) : G p :=
  ⟨!![g.1 0 0, (p : ℚ_[p])⁻¹ * g.1 0 1; (p : ℚ_[p]) * g.1 1 0, g.1 1 1], by
    have hp0 : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero p
    have hdet : g.1.det = 1 := g.2
    rw [Matrix.det_fin_two] at hdet
    rw [Matrix.det_fin_two_of]
    calc g.1 0 0 * g.1 1 1 - (p : ℚ_[p])⁻¹ * g.1 0 1 * ((p : ℚ_[p]) * g.1 1 0)
        = g.1 0 0 * g.1 1 1 - ((p : ℚ_[p])⁻¹ * (p : ℚ_[p])) * (g.1 0 1 * g.1 1 0) := by ring
      _ = g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 := by rw [inv_mul_cancel₀ hp0, one_mul]
      _ = 1 := hdet⟩

noncomputable def α : G p ≃* G p where
  toFun := alphaFun p
  invFun := alphaInvFun p
  left_inv g := by
    have hp0 : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero p
    ext i j
    fin_cases i <;> fin_cases j <;> simp [alphaFun, alphaInvFun, hp0]
  right_inv g := by
    have hp0 : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero p
    ext i j
    fin_cases i <;> fin_cases j <;> simp [alphaFun, alphaInvFun, hp0]
  map_mul' a b := by
    have hp0 : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero p
    ext i j
    change (alphaFun p (a * b)).1 i j = ((alphaFun p a).1 * (alphaFun p b).1) i j
    fin_cases i <;> fin_cases j <;>
      simp [alphaFun, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hp0]

noncomputable def αHomeo : G p ≃ₜ G p where
  toEquiv := (α p).toEquiv
  continuous_toFun := by
    have hcont : ∀ i j : Fin 2, Continuous (fun g : G p => (alphaFun p g).1 i j) := by
      intro i j
      have hentry : ∀ r c : Fin 2, Continuous (fun g : G p => g.1 r c) := fun r c =>
        (continuous_apply c).comp ((continuous_apply r).comp continuous_subtype_val)
      fin_cases i <;> fin_cases j
      · exact hentry 0 0
      · exact continuous_const.mul (hentry 0 1)
      · exact continuous_const.mul (hentry 1 0)
      · exact hentry 1 1
    exact Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => hcont i j) _
  continuous_invFun := by
    have hcont : ∀ i j : Fin 2, Continuous (fun g : G p => (alphaInvFun p g).1 i j) := by
      intro i j
      have hentry : ∀ r c : Fin 2, Continuous (fun g : G p => g.1 r c) := fun r c =>
        (continuous_apply c).comp ((continuous_apply r).comp continuous_subtype_val)
      fin_cases i <;> fin_cases j
      · exact hentry 0 0
      · exact continuous_const.mul (hentry 0 1)
      · exact continuous_const.mul (hentry 1 0)
      · exact hentry 1 1
    exact Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => hcont i j) _

lemma α_upper (a : ℚ_[p]ˣ) (y : ℚ_[p]) :
    α p (upper p a y) = upper p a ((p : ℚ_[p]) * y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [α, alphaFun, upper]

lemma α_symm_upper (a : ℚ_[p]ˣ) (y : ℚ_[p]) :
    (α p).symm (upper p a y) = upper p a ((p : ℚ_[p])⁻¹ * y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [α, alphaInvFun, upper]

/-- `K₁ = α(K₀)`. -/
noncomputable def K₁ : Subgroup (G p) := (K₀ p).map (α p).toMonoidHom

lemma mem_K₁_iff (g : G p) :
    g ∈ K₁ p ↔ ‖g.1 0 0‖ ≤ 1 ∧ ‖g.1 0 1‖ ≤ (p : ℝ)⁻¹ ∧ ‖g.1 1 0‖ ≤ (p : ℝ) ∧ ‖g.1 1 1‖ ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := padic_p_pos p
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [α, alphaFun] using hh 0 0
    · simpa [α, alphaFun, norm_mul, Padic.norm_p] using
        mul_le_of_le_one_right (inv_nonneg.mpr hp_pos.le) (hh 0 1)
    · simpa [α, alphaFun, norm_mul, norm_inv, Padic.norm_p] using
        mul_le_of_le_one_right hp_pos.le (hh 1 0)
    · simpa [α, alphaFun] using hh 1 1
  · rintro ⟨h00, h01, h10, h11⟩
    refine ⟨(α p).symm g, ?_, (α p).apply_symm_apply g⟩
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [α, alphaInvFun] using h00
    · change ‖(p : ℚ_[p])⁻¹ * g.1 0 1‖ ≤ 1
      rw [norm_mul, norm_inv, Padic.norm_p, inv_inv]
      exact (mul_le_mul_of_nonneg_left h01 hp_pos.le).trans_eq (mul_inv_cancel₀ hp_pos.ne')
    · change ‖(p : ℚ_[p]) * g.1 1 0‖ ≤ 1
      rw [norm_mul, Padic.norm_p]
      exact (mul_le_mul_of_nonneg_left h10 (inv_nonneg.mpr hp_pos.le)).trans_eq
        (inv_mul_cancel₀ hp_pos.ne')
    · simpa [α, alphaInvFun] using h11

lemma isOpen_K₁ : IsOpen (K₁ p : Set (G p)) := by
  change IsOpen ((αHomeo p) '' (K₀ p : Set (G p)))
  exact (αHomeo p).isOpenMap _ (isOpen_K₀ p)

lemma isCompact_K₁ : IsCompact (K₁ p : Set (G p)) := by
  change IsCompact ((αHomeo p) '' (K₀ p : Set (G p)))
  exact (isCompact_K₀ p).image (αHomeo p).continuous

/-- Iwahori subgroup `I = K₀ ∩ K₁`. -/
noncomputable def I : Subgroup (G p) := K₀ p ⊓ K₁ p

lemma mem_I_iff (g : G p) : g ∈ I p ↔ g ∈ K₀ p ∧ ‖g.1 0 1‖ ≤ (p : ℝ)⁻¹ := by
  rw [I, Subgroup.mem_inf, mem_K₁_iff]
  constructor
  · rintro ⟨h0, _, h01, _, _⟩
    exact ⟨h0, h01⟩
  · rintro ⟨h0, h01⟩
    exact ⟨h0, h0 0 0, h01, (h0 1 0).trans (padic_p_gt_one p).le, h0 1 1⟩

lemma isOpen_I : IsOpen (I p : Set (G p)) :=
  (isOpen_K₀ p).inter (isOpen_K₁ p)

lemma isCompact_I : IsCompact (I p : Set (G p)) :=
  (isCompact_K₀ p).inter_right (isCompact_K₁ p).isClosed

/-- Weyl element `w₀ = [[0, -1], [1, 0]] ∈ K₀`. -/
noncomputable def w₀ : G p := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩

lemma w₀_mem_K₀ : w₀ p ∈ K₀ p := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [w₀]

/-- Diagonal torus element `aMat p k = diag(p^k, p^{-k})`. -/
noncomputable def aMat (k : ℤ) : G p :=
  ⟨!![(p : ℚ_[p]) ^ k, 0; 0, (p : ℚ_[p]) ^ (-k)], by
    have hp0 : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero p
    simp [Matrix.det_fin_two_of, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero k hp0)]⟩

lemma aMat_zero : aMat p 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aMat]

lemma aMat_add (k₁ k₂ : ℤ) : aMat p (k₁ + k₂) = aMat p k₁ * aMat p k₂ := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero p
  ext i j
  change (aMat p (k₁ + k₂)).1 i j = ((aMat p k₁).1 * (aMat p k₂).1) i j
  fin_cases i <;> fin_cases j
  · simp [aMat, Matrix.mul_apply, Fin.sum_univ_two, zpow_add₀ hp0]
  · simp [aMat, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [aMat, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [aMat, Matrix.mul_apply, Fin.sum_univ_two, zpow_add₀ hp0, mul_comm]

lemma aMat_neg (k : ℤ) : aMat p (-k) = (aMat p k)⁻¹ := by
  symm
  rw [inv_eq_iff_mul_eq_one, ← aMat_add, add_neg_cancel, aMat_zero]

end Subgroups

section Averaging

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

lemma finite_quotient_of_isOpen {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] (U : Subgroup K) (hU : IsOpen (U : Set K)) :
    Finite (K ⧸ U) := by
  have hcov : Set.univ ⊆ ⋃ k : K, (fun x : K => k⁻¹ * x) ⁻¹' (U : Set K) := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    simp [U.one_mem]
  have hopen : ∀ k : K, IsOpen ((fun x : K => k⁻¹ * x) ⁻¹' (U : Set K)) := fun k =>
    hU.preimage (continuous_const.mul continuous_id)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
  refine Finite.of_surjective (f := fun k : s => (k.1 : K ⧸ U)) ?_
  intro q
  induction q using QuotientGroup.induction_on with
  | H x =>
    have hx := hs (Set.mem_univ x)
    simp only [Set.mem_iUnion, Set.mem_preimage] at hx
    obtain ⟨k, hks, hkx⟩ := hx
    refine ⟨⟨k, hks⟩, ?_⟩
    exact QuotientGroup.eq.mpr hkx

lemma exists_open_normal_le {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] (U : Subgroup K) (hU : IsOpen (U : Set K)) :
    ∃ N : Subgroup K, N.Normal ∧ IsOpen (N : Set K) ∧ N ≤ U := by
  have : Finite (K ⧸ U) := finite_quotient_of_isOpen U hU
  let : Fintype (K ⧸ U) := Fintype.ofFinite (K ⧸ U)
  let N : Subgroup K :=
    { carrier := {x | ∀ g : K, g⁻¹ * x * g ∈ U}
      mul_mem' := fun {a b} ha hb g => by
        have h : g⁻¹ * (a * b) * g = (g⁻¹ * a * g) * (g⁻¹ * b * g) := by group
        rw [h]
        exact U.mul_mem (ha g) (hb g)
      one_mem' := fun g => by simp [U.one_mem]
      inv_mem' := fun {a} ha g => by
        have h : g⁻¹ * a⁻¹ * g = (g⁻¹ * a * g)⁻¹ := by group
        rw [h]
        exact U.inv_mem (ha g) }
  refine ⟨N, ⟨fun n hn g => ?_⟩, ?_, fun x hx => by simpa using hx 1⟩
  · intro h
    have h1 : h⁻¹ * (g * n * g⁻¹) * h = (g⁻¹ * h)⁻¹ * n * (g⁻¹ * h) := by group
    rw [h1]
    exact hn (g⁻¹ * h)
  · have heq : (N : Set K) =
        ⋂ q : K ⧸ U, (fun x : K => (Quotient.out q)⁻¹ * x * Quotient.out q) ⁻¹' (U : Set K) := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro hx q
        exact hx (Quotient.out q)
      · intro hx g
        have hrel : (Quotient.out (g : K ⧸ U))⁻¹ * g ∈ U :=
          QuotientGroup.eq.mp (Quotient.out_eq (g : K ⧸ U))
        set u := (Quotient.out (g : K ⧸ U))⁻¹ * g
        have hg : g = Quotient.out (g : K ⧸ U) * u := by simp [u]
        have hconj : g⁻¹ * x * g =
            u⁻¹ * ((Quotient.out (g : K ⧸ U))⁻¹ * x * Quotient.out (g : K ⧸ U)) * u := by
          conv_lhs => rw [hg]
          group
        rw [hconj]
        exact U.mul_mem (U.mul_mem (U.inv_mem hrel) (hx (g : K ⧸ U))) hrel
    rw [heq]
    exact isOpen_iInter_of_finite fun q =>
      hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)

/-- Stabilizer subgroup of a vector under a representation. -/
def stab {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V) (v : V) : Subgroup H where
  carrier := {g | ρ g v = v}
  mul_mem' := by
    intro a b ha hb
    change ρ (a * b) v = v
    rw [map_mul, Module.End.mul_apply, hb, ha]
  one_mem' := by
    change ρ 1 v = v
    simp
  inv_mem' := by
    intro a ha
    change ρ a⁻¹ v = v
    have := congrArg (ρ a⁻¹) ha
    simpa [← Module.End.mul_apply, ← map_mul] using this.symm

omit [IsTopologicalGroup H] in
lemma isOpen_stab {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ H V}
    (hρ : IsSmooth ρ) (v : V) : IsOpen (stab ρ v : Set H) :=
  hρ v

/-- Finite-index average of `v` over `K ⧸ N` when `N ≤ (stab ρ v).subgroupOf K`. -/
noncomputable def avgAux {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (K : Subgroup H) (N : Subgroup K) (v : V)
    [Finite (K ⧸ N)] (hN : N ≤ (stab ρ v).subgroupOf K) : V :=
  letI : Fintype (K ⧸ N) := Fintype.ofFinite (K ⧸ N)
  ((Nat.card (K ⧸ N) : ℂ)⁻¹) •
    ∑ q : K ⧸ N, Quotient.liftOn' q (fun k : K => ρ k.1 v) (by
      intro k₁ k₂ hrel
      have hmem : k₁⁻¹ * k₂ ∈ N := QuotientGroup.leftRel_apply.mp hrel
      have hst : ρ (k₁⁻¹ * k₂).1 v = v := hN hmem
      calc ρ k₁.1 v = ρ k₁.1 (ρ (k₁⁻¹ * k₂).1 v) := by rw [hst]
        _ = ρ (k₁.1 * (k₁.1⁻¹ * k₂.1)) v := by
            rw [← Module.End.mul_apply, ← map_mul]; rfl
        _ = ρ k₂.1 v := by rw [mul_inv_cancel_left])

omit [TopologicalSpace H] [IsTopologicalGroup H] in
lemma avgAux_eq_of_le {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (K : Subgroup H) {N₁ N₂ : Subgroup K} (v : V)
    [Finite (K ⧸ N₁)] [Finite (K ⧸ N₂)]
    (hle : N₁ ≤ N₂) (hN₂ : N₂ ≤ (stab ρ v).subgroupOf K) :
    avgAux ρ K N₁ v (hle.trans hN₂) = avgAux ρ K N₂ v hN₂ := by
  classical
  let : Fintype (K ⧸ N₁) := Fintype.ofFinite (K ⧸ N₁)
  let : Fintype (K ⧸ N₂) := Fintype.ofFinite (K ⧸ N₂)
  let π : K ⧸ N₁ → K ⧸ N₂ := Quotient.map' id fun k₁ k₂ h =>
    QuotientGroup.leftRel_apply.mpr (hle (QuotientGroup.leftRel_apply.mp h))
  let F : K ⧸ N₂ → V := fun q => Quotient.liftOn' q (fun k : K => ρ k.1 v) (by
    intro k₁ k₂ hrel
    have hst : ρ (k₁⁻¹ * k₂).1 v = v := hN₂ (QuotientGroup.leftRel_apply.mp hrel)
    calc ρ k₁.1 v = ρ k₁.1 (ρ (k₁⁻¹ * k₂).1 v) := by rw [hst]
      _ = ρ (k₁.1 * (k₁.1⁻¹ * k₂.1)) v := by rw [← Module.End.mul_apply, ← map_mul]; rfl
      _ = ρ k₂.1 v := by rw [mul_inv_cancel_left])
  let q1 : K ⧸ N₂ := ((1 : K) : K ⧸ N₂)
  let fib (q : K ⧸ N₂) : Finset (K ⧸ N₁) := Finset.univ.filter (fun x => π x = q)
  have hfib_card : ∀ q : K ⧸ N₂, (fib q).card = (fib q1).card := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H k =>
      refine Finset.card_bij (fun x _ => k⁻¹ • x) ?_ ?_ ?_
      · intro x hx
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        induction x using QuotientGroup.induction_on with
        | H y =>
          have hmem : k⁻¹ * y ∈ N₂ := QuotientGroup.eq.mp hx.symm
          exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using N₂.inv_mem hmem)
      · intro x₁ _ x₂ _ h
        exact smul_left_cancel k⁻¹ h
      · intro y hy
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨k • y, ?_, inv_smul_smul k y⟩
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
        induction y using QuotientGroup.induction_on with
        | H z =>
          have hz : z⁻¹ * 1 ∈ N₂ := QuotientGroup.eq.mp hy
          have hz' : z ∈ N₂ := by simpa using N₂.inv_mem hz
          exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using N₂.inv_mem hz')
  set m : ℕ := (fib q1).card
  have hm_pos : 0 < m := by
    refine Finset.card_pos.mpr ⟨((1 : K) : K ⧸ N₁), ?_⟩
    simp [fib, π, q1]
  have hcard : Fintype.card (K ⧸ N₁) = Fintype.card (K ⧸ N₂) * m := by
    have h1 : Fintype.card (K ⧸ N₁) = ∑ q : K ⧸ N₂, (fib q).card := by
      simpa [fib] using (Finset.card_eq_sum_card_fiberwise
        (f := π) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
    rw [h1]
    simp [hfib_card, m]
  have hsum : (∑ x : K ⧸ N₁, F (π x)) = (m : ℂ) • ∑ q : K ⧸ N₂, F q := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := π) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    have hinner : ∀ q : K ⧸ N₂, (∑ x ∈ fib q, F (π x)) = (m : ℂ) • F q := by
      intro q
      calc ∑ x ∈ fib q, F (π x) = ∑ _x ∈ fib q, F q :=
            Finset.sum_congr rfl fun x hx => by
              rw [(Finset.mem_filter.mp hx).2]
        _ = (fib q).card • F q := Finset.sum_const _
        _ = (m : ℂ) • F q := by rw [hfib_card q, Nat.cast_smul_eq_nsmul]
    simpa [fib, Finset.smul_sum] using Finset.sum_congr rfl fun q _ => hinner q
  have hsum_eq : (∑ x : K ⧸ N₁, Quotient.liftOn' x (fun k : K => ρ k.1 v) (by
      intro k₁ k₂ hrel
      have hst : ρ (k₁⁻¹ * k₂).1 v = v := (hle.trans hN₂) (QuotientGroup.leftRel_apply.mp hrel)
      calc ρ k₁.1 v = ρ k₁.1 (ρ (k₁⁻¹ * k₂).1 v) := by rw [hst]
        _ = ρ (k₁.1 * (k₁.1⁻¹ * k₂.1)) v := by rw [← Module.End.mul_apply, ← map_mul]; rfl
        _ = ρ k₂.1 v := by rw [mul_inv_cancel_left])) = ∑ x : K ⧸ N₁, F (π x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    induction x using QuotientGroup.induction_on with
    | H k => rfl
  unfold avgAux
  simp only [Nat.card_eq_fintype_card]
  rw [hcard, hsum_eq, hsum, Nat.cast_mul, mul_inv_rev, smul_smul]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hscal : (m : ℂ)⁻¹ * (Fintype.card (K ⧸ N₂) : ℂ)⁻¹ * (m : ℂ) =
      (Fintype.card (K ⧸ N₂) : ℂ)⁻¹ := by
    rw [mul_comm ((m : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ hm0, mul_one]
  rw [hscal]

/-- Averaging projection `avg ρ hρ K hK : V →ₗ[ℂ] V` onto `fixedBy ρ K`. -/
noncomputable def avgFun {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (hρ : IsSmooth ρ) (K : Subgroup H) (hK : IsCompact (K : Set H))
    (v : V) : V :=
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : Finite (K ⧸ (stab ρ v).subgroupOf K) :=
    finite_quotient_of_isOpen _ ((isOpen_stab hρ v).preimage continuous_subtype_val)
  avgAux ρ K ((stab ρ v).subgroupOf K) v le_rfl

lemma avgFun_eq_avgAux {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (hρ : IsSmooth ρ) (K : Subgroup H) (hK : IsCompact (K : Set H))
    (v : V) (N : Subgroup K) (hN_open : IsOpen (N : Set K)) (hN : N ≤ (stab ρ v).subgroupOf K) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let : Finite (K ⧸ N) := finite_quotient_of_isOpen N hN_open
    avgFun ρ hρ K hK v = avgAux ρ K N v hN := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : Finite (K ⧸ (stab ρ v).subgroupOf K) :=
    finite_quotient_of_isOpen _ ((isOpen_stab hρ v).preimage continuous_subtype_val)
  let : Finite (K ⧸ N) := finite_quotient_of_isOpen N hN_open
  exact (avgAux_eq_of_le ρ K v hN le_rfl).symm

noncomputable def avg {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (hρ : IsSmooth ρ) (K : Subgroup H) (hK : IsCompact (K : Set H)) :
    V →ₗ[ℂ] V where
  toFun := avgFun ρ hρ K hK
  map_add' v₁ v₂ := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let N : Subgroup K := (stab ρ v₁).subgroupOf K ⊓ (stab ρ v₂).subgroupOf K
    have hN_open : IsOpen (N : Set K) :=
      ((isOpen_stab hρ v₁).preimage continuous_subtype_val).inter
        ((isOpen_stab hρ v₂).preimage continuous_subtype_val)
    have hN1 : N ≤ (stab ρ v₁).subgroupOf K := inf_le_left
    have hN2 : N ≤ (stab ρ v₂).subgroupOf K := inf_le_right
    have hN12 : N ≤ (stab ρ (v₁ + v₂)).subgroupOf K := by
      intro k hk
      show ρ k.1 (v₁ + v₂) = v₁ + v₂
      have h1 : ρ k.1 v₁ = v₁ := hN1 hk
      have h2 : ρ k.1 v₂ = v₂ := hN2 hk
      rw [map_add, h1, h2]
    let : Finite (K ⧸ N) := finite_quotient_of_isOpen N hN_open
    rw [avgFun_eq_avgAux ρ hρ K hK (v₁ + v₂) N hN_open hN12,
      avgFun_eq_avgAux ρ hρ K hK v₁ N hN_open hN1,
      avgFun_eq_avgAux ρ hρ K hK v₂ N hN_open hN2]
    unfold avgAux
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    induction q using QuotientGroup.induction_on with
    | H k => exact map_add (ρ k.1) v₁ v₂
  map_smul' c v := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let N : Subgroup K := (stab ρ v).subgroupOf K
    have hN_open : IsOpen (N : Set K) := (isOpen_stab hρ v).preimage continuous_subtype_val
    have hNc : N ≤ (stab ρ (c • v)).subgroupOf K := by
      intro k hk
      show ρ k.1 (c • v) = c • v
      have h1 : ρ k.1 v = v := hk
      rw [map_smul, h1]
    let : Finite (K ⧸ N) := finite_quotient_of_isOpen N hN_open
    rw [avgFun_eq_avgAux ρ hρ K hK (c • v) N hN_open hNc,
      avgFun_eq_avgAux ρ hρ K hK v N hN_open le_rfl]
    unfold avgAux
    simp only [RingHom.id_apply]
    rw [smul_comm c ((Nat.card (K ⧸ N) : ℂ)⁻¹)]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    induction q using QuotientGroup.induction_on with
    | H k => exact map_smul (ρ k.1) c v

lemma avg_mem_fixedBy {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (hρ : IsSmooth ρ) (K : Subgroup H) (hK : IsCompact (K : Set H))
    (v : V) : avg ρ hρ K hK v ∈ fixedBy ρ K := by
  intro k hk
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let N : Subgroup K := (stab ρ v).subgroupOf K
  let : Finite (K ⧸ N) :=
    finite_quotient_of_isOpen N ((isOpen_stab hρ v).preimage continuous_subtype_val)
  let : Fintype (K ⧸ N) := Fintype.ofFinite (K ⧸ N)
  change ρ k (avgAux ρ K N v le_rfl) = avgAux ρ K N v le_rfl
  unfold avgAux
  rw [map_smul, map_sum (ρ k)]
  congr 1
  let k' : K := ⟨k, hk⟩
  let e : (K ⧸ N) ≃ (K ⧸ N) :=
    { toFun := fun q => k' • q
      invFun := fun q => k'⁻¹ • q
      left_inv := fun q => inv_smul_smul k' q
      right_inv := fun q => smul_inv_smul k' q }
  have hsum_eq :
      (∑ q : K ⧸ N, ρ k (Quotient.liftOn' q (fun x : K => ρ x.1 v) (by
        intro k₁ k₂ hrel
        have hst : ρ (k₁⁻¹ * k₂).1 v = v := QuotientGroup.leftRel_apply.mp hrel
        calc ρ k₁.1 v = ρ k₁.1 (ρ (k₁⁻¹ * k₂).1 v) := by rw [hst]
          _ = ρ (k₁.1 * (k₁.1⁻¹ * k₂.1)) v := by rw [← Module.End.mul_apply, ← map_mul]; rfl
          _ = ρ k₂.1 v := by rw [mul_inv_cancel_left]))) =
      ∑ q : K ⧸ N, Quotient.liftOn' q (fun x : K => ρ x.1 v) (by
        intro k₁ k₂ hrel
        have hst : ρ (k₁⁻¹ * k₂).1 v = v := QuotientGroup.leftRel_apply.mp hrel
        calc ρ k₁.1 v = ρ k₁.1 (ρ (k₁⁻¹ * k₂).1 v) := by rw [hst]
          _ = ρ (k₁.1 * (k₁.1⁻¹ * k₂.1)) v := by rw [← Module.End.mul_apply, ← map_mul]; rfl
          _ = ρ k₂.1 v := by rw [mul_inv_cancel_left]) := by
    refine Fintype.sum_equiv e _ _ ?_
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      change ρ k (ρ x.1 v) = ρ (k * x.1) v
      rw [map_mul, Module.End.mul_apply]
  exact hsum_eq

lemma avg_eq_self_of_mem_fixedBy {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (hρ : IsSmooth ρ) (K : Subgroup H) (hK : IsCompact (K : Set H))
    {v : V} (hv : v ∈ fixedBy ρ K) : avg ρ hρ K hK v = v := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have htop : (⊤ : Subgroup K) ≤ (stab ρ v).subgroupOf K := fun k _ => hv k.1 k.2
  rw [show avg ρ hρ K hK v = avgFun ρ hρ K hK v from rfl,
    avgFun_eq_avgAux ρ hρ K hK v ⊤ isOpen_univ htop]
  let : Finite (K ⧸ (⊤ : Subgroup K)) := finite_quotient_of_isOpen ⊤ isOpen_univ
  let : Fintype (K ⧸ (⊤ : Subgroup K)) := Fintype.ofFinite _
  have hsub : Subsingleton (K ⧸ (⊤ : Subgroup K)) := by
    refine ⟨fun a b => ?_⟩
    induction a using QuotientGroup.induction_on with
    | H x =>
      induction b using QuotientGroup.induction_on with
      | H y => exact QuotientGroup.eq.mpr trivial
  let huniq : Unique (K ⧸ (⊤ : Subgroup K)) :=
    { default := ((1 : K) : K ⧸ (⊤ : Subgroup K))
      uniq := fun a => Subsingleton.elim a _ }
  unfold avgAux
  rw [Nat.card_unique, Fintype.sum_unique]
  change ((1 : ℕ) : ℂ)⁻¹ • ρ (1 : K).1 v = v
  simp

lemma avg_apply_rho_of_mem {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (hρ : IsSmooth ρ) (K : Subgroup H) (hK : IsCompact (K : Set H))
    {k : H} (hk : k ∈ K) (v : V) :
    avg ρ hρ K hK (ρ k v) = avg ρ hρ K hK v := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let U : Subgroup K := (stab ρ v).subgroupOf K
  have hU_open : IsOpen (U : Set K) := (isOpen_stab hρ v).preimage continuous_subtype_val
  obtain ⟨N, hN_norm, hN_open, hN_le⟩ := exists_open_normal_le U hU_open
  let k' : K := ⟨k, hk⟩
  have hN_k : N ≤ (stab ρ (ρ k v)).subgroupOf K := by
    intro n hn
    show ρ n.1 (ρ k v) = ρ k v
    have hconj : k'⁻¹ * n * k' ∈ N := hN_norm.conj_mem' n hn k'
    have hst : ρ (k'⁻¹ * n * k').1 v = v := hN_le hconj
    calc ρ n.1 (ρ k v) = ρ (n.1 * k) v := by rw [map_mul, Module.End.mul_apply]
      _ = ρ (k * (k⁻¹ * n.1 * k)) v := by group
      _ = ρ k (ρ (k'⁻¹ * n * k').1 v) := by rw [map_mul, Module.End.mul_apply]; rfl
      _ = ρ k v := by rw [hst]
  let : Finite (K ⧸ N) := finite_quotient_of_isOpen N hN_open
  let : Fintype (K ⧸ N) := Fintype.ofFinite (K ⧸ N)
  change avgFun ρ hρ K hK (ρ k v) = avgFun ρ hρ K hK v
  rw [avgFun_eq_avgAux ρ hρ K hK (ρ k v) N hN_open hN_k,
    avgFun_eq_avgAux ρ hρ K hK v N hN_open hN_le]
  unfold avgAux
  congr 1
  let e : (K ⧸ N) ≃ (K ⧸ N) := Equiv.mulRight (QuotientGroup.mk k')
  refine Fintype.sum_equiv e _ _ ?_
  intro q
  induction q using QuotientGroup.induction_on with
  | H x =>
    change ρ x.1 (ρ k v) = ρ (x.1 * k) v
    rw [map_mul, Module.End.mul_apply]

lemma map_avg_of_equivariant {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (ρV : Representation ℂ H V) (hρV : IsSmooth ρV)
    (ρW : Representation ℂ H W) (hρW : IsSmooth ρW)
    (K : Subgroup H) (hK : IsCompact (K : Set H))
    (φ : V →ₗ[ℂ] W) (hφ : ∀ g v, φ (ρV g v) = ρW g (φ v)) (v : V) :
    φ (avg ρV hρV K hK v) = avg ρW hρW K hK (φ v) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let N : Subgroup K := (stab ρV v).subgroupOf K
  have hN_open : IsOpen (N : Set K) := (isOpen_stab hρV v).preimage continuous_subtype_val
  have hNW : N ≤ (stab ρW (φ v)).subgroupOf K := by
    intro k hk
    show ρW k.1 (φ v) = φ v
    have h1 : ρV k.1 v = v := hk
    rw [← hφ, h1]
  let : Finite (K ⧸ N) := finite_quotient_of_isOpen N hN_open
  change φ (avgFun ρV hρV K hK v) = avgFun ρW hρW K hK (φ v)
  rw [avgFun_eq_avgAux ρV hρV K hK v N hN_open le_rfl,
    avgFun_eq_avgAux ρW hρW K hK (φ v) N hN_open hNW]
  unfold avgAux
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using QuotientGroup.induction_on with
  | H k => exact hφ k.1 v

lemma avg_mem_of_isStable {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (hρ : IsSmooth ρ) (K : Subgroup H) (hK : IsCompact (K : Set H))
    (W : Submodule ℂ V) (hW : IsStable ρ W) {v : V} (hv : v ∈ W) :
    avg ρ hρ K hK v ∈ W := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let N : Subgroup K := (stab ρ v).subgroupOf K
  let : Finite (K ⧸ N) :=
    finite_quotient_of_isOpen N ((isOpen_stab hρ v).preimage continuous_subtype_val)
  change avgAux ρ K N v le_rfl ∈ W
  unfold avgAux
  refine W.smul_mem _ (W.sum_mem fun q _ => ?_)
  induction q using QuotientGroup.induction_on with
  | H k => exact hW k.1 v hv

/-- Coset decomposition of `avg`: if `S : Finset K` is a complete set of left coset representatives
of an open subgroup `J ≤ K`, then `avg_K v = (S.card)⁻¹ • ∑ s ∈ S, ρ s (avg_J v)`. -/
lemma avg_coset_decomp {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (hρ : IsSmooth ρ)
    (K J : Subgroup H) (hK : IsCompact (K : Set H)) (hJ_open : IsOpen (J : Set H))
    (hJ_comp : IsCompact (J : Set H)) (hJK : J ≤ K)
    (S : Finset K) (hS : ∀ k : K, ∃! s ∈ S, (s⁻¹ * k).1 ∈ J) (v : V) :
    avg ρ hρ K hK v = ((S.card : ℂ)⁻¹) • ∑ s ∈ S, ρ s.1 (avg ρ hρ J hJ_comp v) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ_comp
  let N : Subgroup K := J.subgroupOf K ⊓ (stab ρ v).subgroupOf K
  have hN_open : IsOpen (N : Set K) :=
    (hJ_open.preimage continuous_subtype_val).inter
      ((isOpen_stab hρ v).preimage continuous_subtype_val)
  let incl : J →* K := Subgroup.inclusion hJK
  have hincl_cont : Continuous incl := continuous_subtype_val.subtype_mk _
  let NJ : Subgroup J := N.comap incl
  have hNJ_open : IsOpen (NJ : Set J) := hN_open.preimage hincl_cont
  have hNJ_le : NJ ≤ (stab ρ v).subgroupOf J := fun j hj => hj.2
  let : Finite (K ⧸ N) := finite_quotient_of_isOpen N hN_open
  let : Finite (J ⧸ NJ) := finite_quotient_of_isOpen NJ hNJ_open
  let : Fintype (K ⧸ N) := Fintype.ofFinite (K ⧸ N)
  let : Fintype (J ⧸ NJ) := Fintype.ofFinite (J ⧸ NJ)
  change avgFun ρ hρ K hK v = ((S.card : ℂ)⁻¹) • ∑ s ∈ S, ρ s.1 (avgFun ρ hρ J hJ_comp v)
  rw [avgFun_eq_avgAux ρ hρ K hK v N hN_open inf_le_right,
    avgFun_eq_avgAux ρ hρ J hJ_comp v NJ hNJ_open hNJ_le]
  let eFun : S × (J ⧸ NJ) → K ⧸ N := fun p =>
    Quotient.liftOn' p.2 (fun j : J => (p.1.1 * incl j : K ⧸ N)) (by
      intro j₁ j₂ hrel
      have hmem : j₁⁻¹ * j₂ ∈ NJ := QuotientGroup.leftRel_apply.mp hrel
      apply QuotientGroup.eq.mpr
      have : (p.1.1 * incl j₁)⁻¹ * (p.1.1 * incl j₂) = incl (j₁⁻¹ * j₂) := by
        simp [map_mul, map_inv, mul_assoc]
      rw [this]
      exact hmem)
  have he_bij : Function.Bijective eFun := by
    constructor
    · rintro ⟨s₁, q₁⟩ ⟨s₂, q₂⟩ heq
      induction q₁ using QuotientGroup.induction_on with
      | H j₁ =>
        induction q₂ using QuotientGroup.induction_on with
        | H j₂ =>
          have hmem : (s₁.1 * incl j₁)⁻¹ * (s₂.1 * incl j₂) ∈ N := QuotientGroup.eq.mp heq
          have hs : s₁ = s₂ := by
            have hJmem : (s₁.1⁻¹ * s₂.1).1 ∈ J := by
              have h1 : ((s₁.1 * incl j₁)⁻¹ * (s₂.1 * incl j₂)).1 ∈ J := hmem.1
              have h2 : j₁.1 * ((s₁.1 * incl j₁)⁻¹ * (s₂.1 * incl j₂)).1 * j₂.1⁻¹ ∈ J :=
                J.mul_mem (J.mul_mem j₁.2 h1) (J.inv_mem j₂.2)
              have heq_val : (s₁.1⁻¹ * s₂.1).1 =
                  j₁.1 * ((s₁.1 * incl j₁)⁻¹ * (s₂.1 * incl j₂)).1 * j₂.1⁻¹ := by
                simp only [Subgroup.coe_mul, InvMemClass.coe_inv, incl, Subgroup.coe_inclusion]
                group
              rwa [heq_val]
            obtain ⟨s', hs', huniq⟩ := hS s₂.1
            have h1 : s₁.1 = s' := huniq s₁.1 ⟨s₁.2, hJmem⟩
            have h2 : s₂.1 = s' := huniq s₂.1 ⟨s₂.2, by simp [J.one_mem]⟩
            exact Subtype.ext (h1.trans h2.symm)
          subst hs
          congr 1
          apply QuotientGroup.eq.mpr
          have h2 : incl (j₁⁻¹ * j₂) ∈ N := by
            simpa [map_mul, map_inv, mul_assoc] using hmem
          exact h2
    · intro q
      induction q using QuotientGroup.induction_on with
      | H k =>
        obtain ⟨s, ⟨hsS, hsk⟩, _⟩ := hS k
        refine ⟨(⟨s, hsS⟩, (⟨(s⁻¹ * k).1, hsk⟩ : J)), ?_⟩
        change ((s * incl ⟨(s⁻¹ * k).1, hsk⟩ : K) : K ⧸ N) = (k : K ⧸ N)
        have hmul : s * incl ⟨(s⁻¹ * k).1, hsk⟩ = k := by
          ext; simp [incl]
        rw [hmul]
  let e : S × (J ⧸ NJ) ≃ K ⧸ N := Equiv.ofBijective eFun he_bij
  have hcard : Fintype.card (K ⧸ N) = S.card * Fintype.card (J ⧸ NJ) := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe]
  unfold avgAux
  simp only [Nat.card_eq_fintype_card, hcard, Nat.cast_mul, mul_inv_rev]
  have hsum_e :
      (∑ q : K ⧸ N, Quotient.liftOn' q (fun k : K => ρ k.1 v) (by
        intro k₁ k₂ hrel
        have hmem : k₁⁻¹ * k₂ ∈ (stab ρ v).subgroupOf K :=
          (inf_le_right : N ≤ (stab ρ v).subgroupOf K) (QuotientGroup.leftRel_apply.mp hrel)
        have hst : ρ (k₁⁻¹ * k₂).1 v = v := hmem
        calc ρ k₁.1 v = ρ k₁.1 (ρ (k₁⁻¹ * k₂).1 v) := by rw [hst]
          _ = ρ (k₁.1 * (k₁.1⁻¹ * k₂.1)) v := by rw [← Module.End.mul_apply, ← map_mul]; rfl
          _ = ρ k₂.1 v := by rw [mul_inv_cancel_left])) =
      ∑ p : S × (J ⧸ NJ), Quotient.liftOn' (e p) (fun k : K => ρ k.1 v) (by
        intro k₁ k₂ hrel
        have hmem : k₁⁻¹ * k₂ ∈ (stab ρ v).subgroupOf K :=
          (inf_le_right : N ≤ (stab ρ v).subgroupOf K) (QuotientGroup.leftRel_apply.mp hrel)
        have hst : ρ (k₁⁻¹ * k₂).1 v = v := hmem
        calc ρ k₁.1 v = ρ k₁.1 (ρ (k₁⁻¹ * k₂).1 v) := by rw [hst]
          _ = ρ (k₁.1 * (k₁.1⁻¹ * k₂.1)) v := by rw [← Module.End.mul_apply, ← map_mul]; rfl
          _ = ρ k₂.1 v := by rw [mul_inv_cancel_left]) := by
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  rw [hsum_e, Fintype.sum_prod_type]
  simp only [Finset.smul_sum, map_smul, map_sum, smul_smul]
  rw [mul_comm ((S.card : ℂ)⁻¹), ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using QuotientGroup.induction_on with
  | H j =>
    change ((Fintype.card (J ⧸ NJ) : ℂ)⁻¹ * (S.card : ℂ)⁻¹) • ρ (s.1.1 * j.1) v =
      ((Fintype.card (J ⧸ NJ) : ℂ)⁻¹ * (S.card : ℂ)⁻¹) • ρ s.1.1 (ρ j.1 v)
    rw [map_mul, Module.End.mul_apply]

/-- Exactness of taking `K`-fixed vectors on smooth admissible representations. -/
lemma finrank_fixedBy_of_isShortExact (A B C : CRep H)
    (hB : IsSmooth B.ρ) (hC : IsSmooth C.ρ)
    (K : Subgroup H) (hK_comp : IsCompact (K : Set H))
    (hBf : FiniteDimensional ℂ (fixedBy B.ρ K))
    (hses : IsShortExact A B C) :
    Module.finrank ℂ (fixedBy B.ρ K) =
      Module.finrank ℂ (fixedBy A.ρ K) + Module.finrank ℂ (fixedBy C.ρ K) := by
  obtain ⟨i, q, hi_eq, hq_eq, hi_inj, hq_surj, hrange⟩ := hses
  let iK : fixedBy A.ρ K →ₗ[ℂ] fixedBy B.ρ K :=
    { toFun := fun a => ⟨i a.1, fun k hk => by rw [← hi_eq, a.2 k hk]⟩
      map_add' := fun a₁ a₂ => by ext; exact map_add i a₁.1 a₂.1
      map_smul' := fun c a => by ext; exact map_smul i c a.1 }
  let qK : fixedBy B.ρ K →ₗ[ℂ] fixedBy C.ρ K :=
    { toFun := fun b => ⟨q b.1, fun k hk => by rw [← hq_eq, b.2 k hk]⟩
      map_add' := fun b₁ b₂ => by ext; exact map_add q b₁.1 b₂.1
      map_smul' := fun c b => by ext; exact map_smul q c b.1 }
  have hiK_inj : Function.Injective iK := by
    intro a₁ a₂ h
    ext
    exact hi_inj (congrArg Subtype.val h)
  have hqK_surj : Function.Surjective qK := by
    intro c
    obtain ⟨b, hb⟩ := hq_surj c.1
    refine ⟨⟨avg B.ρ hB K hK_comp b, avg_mem_fixedBy B.ρ hB K hK_comp b⟩, ?_⟩
    ext
    change q (avg B.ρ hB K hK_comp b) = c.1
    rw [map_avg_of_equivariant B.ρ hB C.ρ hC K hK_comp q hq_eq b, hb,
      avg_eq_self_of_mem_fixedBy C.ρ hC K hK_comp c.2]
  have hker : LinearMap.ker qK = LinearMap.range iK := by
    ext ⟨b, hb⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff]
    constructor
    · intro hqb
      have hb_ker : b ∈ LinearMap.ker q := hqb
      rw [← hrange] at hb_ker
      obtain ⟨a, ha⟩ := hb_ker
      have haK : a ∈ fixedBy A.ρ K := by
        intro k hk
        apply hi_inj
        rw [hi_eq, ha, hb k hk]
      exact ⟨⟨a, haK⟩, ha⟩
    · rintro ⟨a, ha⟩
      have hb_rng : b ∈ LinearMap.range i := ⟨a.1, ha⟩
      rw [hrange] at hb_rng
      exact hb_rng
  have hrn := LinearMap.finrank_range_add_finrank_ker qK
  have hr : LinearMap.range qK = ⊤ := LinearMap.range_eq_top.mpr hqK_surj
  rw [hr, finrank_top, hker] at hrn
  have hri : Module.finrank ℂ (LinearMap.range iK) = Module.finrank ℂ (fixedBy A.ρ K) :=
    LinearMap.finrank_range_of_inj hiK_inj
  rw [hri] at hrn
  omega

end Averaging

section Functional

variable (p : ℕ) [hp : Fact p.Prime]

noncomputable def psiObj (X : RepG p) : ℤ :=
  (Module.finrank ℂ (fixedBy X.1.ρ (K₀ p)) : ℤ) -
    (Module.finrank ℂ (fixedBy X.1.ρ (K₁ p)) : ℤ)

noncomputable def psiFree : FreeAbelianGroup (RepG p) →+ ℤ :=
  FreeAbelianGroup.lift (psiObj p)

lemma psiFree_eq_zero_of_mem_sesRelations {x : FreeAbelianGroup (RepG p)}
    (hx : x ∈ sesRelations p) : psiFree p x = 0 := by
  refine AddSubgroup.closure_induction (p := fun y _ => psiFree p y = 0) ?_ ?_ ?_ ?_ hx
  · rintro y ⟨A, B, C, hses, rfl⟩
    have h0 := finrank_fixedBy_of_isShortExact A.1 B.1 C.1 B.2.1 C.2.1 (K₀ p)
      (isCompact_K₀ p)
      (B.2.2.1 (K₀ p) (isOpen_K₀ p) (isCompact_K₀ p)) hses
    have h1 := finrank_fixedBy_of_isShortExact A.1 B.1 C.1 B.2.1 C.2.1 (K₁ p)
      (isCompact_K₁ p)
      (B.2.2.1 (K₁ p) (isOpen_K₁ p) (isCompact_K₁ p)) hses
    simp [psiFree, psiObj]
    omega
  · simp
  · intro a b _ _ ha hb
    simp [map_add, ha, hb]
  · intro a _ ha
    simp [map_neg, ha]

noncomputable def psi : Groth p →+ ℤ :=
  QuotientAddGroup.lift (sesRelations p) (psiFree p)
    (fun _ hx => psiFree_eq_zero_of_mem_sesRelations p hx)

lemma psi_cls (X : RepG p) :
    psi p (cls p X) = (Module.finrank ℂ (fixedBy X.1.ρ (K₀ p)) : ℤ) -
      (Module.finrank ℂ (fixedBy X.1.ρ (K₁ p)) : ℤ) := by
  simp [psi, cls, psiFree, psiObj]

noncomputable def psiQ : (ℚ ⊗[ℤ] Groth p) →ₗ[ℚ] ℚ :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun q =>
        { toFun := fun x => q * (psi p x : ℚ)
          map_add' := fun x y => by simp [map_add, mul_add]
          map_smul' := fun n x => by simp [zsmul_eq_mul]; ring }
      map_add' := fun q₁ q₂ => by ext x; simp [add_mul]
      map_smul' := fun r q => by ext x; simp [smul_eq_mul, mul_assoc] }

lemma psiQ_tmul (q : ℚ) (x : Groth p) :
    psiQ p (q ⊗ₜ[ℤ] x) = q * (psi p x : ℚ) := rfl

end Functional

section ClaimA

variable (p : ℕ) [hp : Fact p.Prime]

lemma isInInd_comp_alpha_symm (σ : CRep ℚ_[p]ˣ) {f : G p → σ.V} (hf : IsInInd p σ f) :
    IsInInd p σ (fun x => f ((α p).symm x)) := by
  refine ⟨?_, ?_⟩
  · intro a y x
    dsimp only
    rw [map_mul, α_symm_upper, hf.1]
  · obtain ⟨K, hK_open, hK⟩ := hf.2
    refine ⟨K.map (α p).toMonoidHom, ?_, ?_⟩
    · change IsOpen ((αHomeo p) '' (K : Set (G p)))
      exact (αHomeo p).isOpenMap _ hK_open
    · rintro x _ ⟨k, hk, rfl⟩
      dsimp only
      rw [map_mul]
      change f ((α p).symm x * (α p).symm (α p k)) = f ((α p).symm x)
      rw [MulEquiv.symm_apply_apply]
      exact hK ((α p).symm x) k hk

lemma isInInd_comp_alpha (σ : CRep ℚ_[p]ˣ) {f : G p → σ.V} (hf : IsInInd p σ f) :
    IsInInd p σ (fun x => f (α p x)) := by
  refine ⟨?_, ?_⟩
  · intro a y x
    dsimp only
    rw [map_mul, α_upper, hf.1]
  · obtain ⟨K, hK_open, hK⟩ := hf.2
    refine ⟨K.map (α p).symm.toMonoidHom, ?_, ?_⟩
    · change IsOpen ((αHomeo p).symm '' (K : Set (G p)))
      exact (αHomeo p).symm.isOpenMap _ hK_open
    · rintro x _ ⟨k, hk, rfl⟩
      dsimp only
      rw [map_mul]
      change f (α p x * α p ((α p).symm k)) = f (α p x)
      rw [MulEquiv.apply_symm_apply]
      exact hK (α p x) k hk

lemma psi_eq_zero_of_isIsoToInd (X : RepG p) (σ : CRep ℚ_[p]ˣ) (hiso : IsIsoToInd p X.1 σ) :
    psi p (cls p X) = 0 := by
  obtain ⟨e, he_inj, he_rng, he_eq⟩ := hiso
  have hex_to : ∀ v : fixedBy X.1.ρ (K₀ p),
      ∃ w : fixedBy X.1.ρ (K₁ p), e w.1 = fun x => e v.1 ((α p).symm x) := by
    intro v
    have hfv : IsInInd p σ (e v.1) := by
      have hm : e v.1 ∈ Set.range e := ⟨v.1, rfl⟩
      rwa [he_rng] at hm
    have hmem : (fun x => e v.1 ((α p).symm x)) ∈ Set.range e := by
      rw [he_rng]; exact isInInd_comp_alpha_symm p σ hfv
    obtain ⟨w, hw⟩ := hmem
    refine ⟨⟨w, ?_⟩, hw⟩
    rintro _ ⟨k, hk, rfl⟩
    apply he_inj
    ext x
    rw [he_eq]
    have hwx1 := congrFun hw (x * (α p).toMonoidHom k)
    have hwx2 := congrFun hw x
    rw [hwx1, hwx2]
    rw [map_mul]
    change e v.1 ((α p).symm x * (α p).symm (α p k)) = e v.1 ((α p).symm x)
    rw [MulEquiv.symm_apply_apply, ← he_eq, v.2 k hk]
  have hex_inv : ∀ w : fixedBy X.1.ρ (K₁ p),
      ∃ v : fixedBy X.1.ρ (K₀ p), e v.1 = fun x => e w.1 (α p x) := by
    intro w
    have hfw : IsInInd p σ (e w.1) := by
      have hm : e w.1 ∈ Set.range e := ⟨w.1, rfl⟩
      rwa [he_rng] at hm
    have hmem : (fun x => e w.1 (α p x)) ∈ Set.range e := by
      rw [he_rng]; exact isInInd_comp_alpha p σ hfw
    obtain ⟨v, hv⟩ := hmem
    refine ⟨⟨v, ?_⟩, hv⟩
    intro k hk
    apply he_inj
    ext x
    rw [he_eq]
    have hvx1 := congrFun hv (x * k)
    have hvx2 := congrFun hv x
    rw [hvx1, hvx2]
    rw [map_mul, ← he_eq, w.2 (α p k) ⟨k, hk, rfl⟩]
  let φ : fixedBy X.1.ρ (K₀ p) ≃ₗ[ℂ] fixedBy X.1.ρ (K₁ p) :=
    { toFun := fun v => Classical.choose (hex_to v)
      invFun := fun w => Classical.choose (hex_inv w)
      map_add' := fun v₁ v₂ => by
        ext1
        apply he_inj
        ext x
        have h12 := congrFun (Classical.choose_spec (hex_to (v₁ + v₂))) x
        have h1 := congrFun (Classical.choose_spec (hex_to v₁)) x
        have h2 := congrFun (Classical.choose_spec (hex_to v₂)) x
        change e (Classical.choose (hex_to (v₁ + v₂))).1 x =
          e ((Classical.choose (hex_to v₁)).1 + (Classical.choose (hex_to v₂)).1) x
        rw [h12, map_add, Pi.add_apply, h1, h2]
        exact congrFun (map_add e v₁.1 v₂.1) ((α p).symm x)
      map_smul' := fun c v => by
        ext1
        apply he_inj
        ext x
        have hcv := congrFun (Classical.choose_spec (hex_to (c • v))) x
        have hv := congrFun (Classical.choose_spec (hex_to v)) x
        change e (Classical.choose (hex_to (c • v))).1 x =
          e (c • (Classical.choose (hex_to v)).1) x
        rw [hcv, map_smul, Pi.smul_apply, hv]
        exact congrFun (map_smul e c v.1) ((α p).symm x)
      left_inv := fun v => by
        ext1
        apply he_inj
        ext x
        have h1 := congrFun (Classical.choose_spec (hex_to v)) ((α p) x)
        have h2 := congrFun (Classical.choose_spec (hex_inv (Classical.choose (hex_to v)))) x
        change e (Classical.choose (hex_inv (Classical.choose (hex_to v)))).1 x = e v.1 x
        rw [h2, h1, MulEquiv.symm_apply_apply]
      right_inv := fun w => by
        ext1
        apply he_inj
        ext x
        have h1 := congrFun (Classical.choose_spec (hex_inv w)) ((α p).symm x)
        have h2 := congrFun (Classical.choose_spec (hex_to (Classical.choose (hex_inv w)))) x
        change e (Classical.choose (hex_to (Classical.choose (hex_inv w)))).1 x = e w.1 x
        rw [h2, h1, MulEquiv.apply_symm_apply] }
  rw [psi_cls, φ.finrank_eq, sub_self]

end ClaimA

section ClaimB

variable (p : ℕ) [hp : Fact p.Prime]

/-- Maximum `p`-adic norm of the entries of a matrix in `SL₂(ℚ_p)`. -/
noncomputable def maxNorm (g : G p) : ℝ :=
  max (max ‖g.1 0 0‖ ‖g.1 0 1‖) (max ‖g.1 1 0‖ ‖g.1 1 1‖)

lemma maxNorm_le_iff (g : G p) (r : ℝ) :
    maxNorm p g ≤ r ↔ ∀ i j : Fin 2, ‖g.1 i j‖ ≤ r := by
  simp only [maxNorm, max_le_iff]
  constructor
  · rintro ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩ i j
    fin_cases i <;> fin_cases j <;> assumption
  · intro h
    exact ⟨⟨h 0 0, h 0 1⟩, ⟨h 1 0, h 1 1⟩⟩

lemma entry_le_maxNorm (g : G p) (i j : Fin 2) : ‖g.1 i j‖ ≤ maxNorm p g :=
  (maxNorm_le_iff p g (maxNorm p g)).mp le_rfl i j

lemma maxNorm_nonneg (g : G p) : 0 ≤ maxNorm p g :=
  (norm_nonneg _).trans (entry_le_maxNorm p g 0 0)

lemma mem_K₀_iff_maxNorm_le_one (g : G p) : g ∈ K₀ p ↔ maxNorm p g ≤ 1 := by
  rw [maxNorm_le_iff]
  rfl

lemma maxNorm_mul_le_of_mem_K₀_left {k : G p} (hk : k ∈ K₀ p) (g : G p) :
    maxNorm p (k * g) ≤ maxNorm p g := by
  rw [maxNorm_le_iff]
  intro i j
  change ‖(k.1 * g.1) i j‖ ≤ maxNorm p g
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  refine (padic_norm_add_le_max p _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hk i 0) (norm_nonneg _)).trans
      (by simpa using entry_le_maxNorm p g 0 j)
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hk i 1) (norm_nonneg _)).trans
      (by simpa using entry_le_maxNorm p g 1 j)

lemma maxNorm_mul_le_of_mem_K₀_right (g : G p) {k : G p} (hk : k ∈ K₀ p) :
    maxNorm p (g * k) ≤ maxNorm p g := by
  rw [maxNorm_le_iff]
  intro i j
  change ‖(g.1 * k.1) i j‖ ≤ maxNorm p g
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  refine (padic_norm_add_le_max p _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hk 0 j) (norm_nonneg _)).trans
      (by simpa using entry_le_maxNorm p g i 0)
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hk 1 j) (norm_nonneg _)).trans
      (by simpa using entry_le_maxNorm p g i 1)

lemma maxNorm_mul_K₀_left {k : G p} (hk : k ∈ K₀ p) (g : G p) :
    maxNorm p (k * g) = maxNorm p g := by
  refine le_antisymm (maxNorm_mul_le_of_mem_K₀_left p hk g) ?_
  have h := maxNorm_mul_le_of_mem_K₀_left p ((K₀ p).inv_mem hk) (k * g)
  simpa [inv_mul_cancel_left] using h

lemma maxNorm_mul_K₀_right (g : G p) {k : G p} (hk : k ∈ K₀ p) :
    maxNorm p (g * k) = maxNorm p g := by
  refine le_antisymm (maxNorm_mul_le_of_mem_K₀_right p g hk) ?_
  have h := maxNorm_mul_le_of_mem_K₀_right p (g * k) ((K₀ p).inv_mem hk)
  simpa [mul_inv_cancel_right] using h

lemma maxNorm_aMat (n : ℕ) : maxNorm p (aMat p n) = (p : ℝ) ^ n := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := (padic_p_gt_one p).le
  have hpow_ge : (1 : ℝ) ≤ (p : ℝ) ^ n := one_le_pow₀ hp1
  have hpow_le : (p : ℝ) ^ (-(n : ℤ)) ≤ (p : ℝ) ^ n := by
    rw [zpow_neg, zpow_natCast]
    exact (inv_le_one_of_one_le₀ hpow_ge).trans hpow_ge
  have h00 : ‖(aMat p n).1 0 0‖ = (p : ℝ) ^ (-(n : ℤ)) := by
    change ‖(p : ℚ_[p]) ^ (n : ℤ)‖ = _
    exact padic_norm_zpow_p p n
  have h11 : ‖(aMat p n).1 1 1‖ = (p : ℝ) ^ n := by
    change ‖(p : ℚ_[p]) ^ (-(n : ℤ))‖ = _
    rw [padic_norm_zpow_p, neg_neg, zpow_natCast]
  have h01 : ‖(aMat p n).1 0 1‖ = 0 := by simp [aMat]
  have h10 : ‖(aMat p n).1 1 0‖ = 0 := by simp [aMat]
  rw [maxNorm, h00, h01, h10, h11]
  rw [max_eq_left (zpow_nonneg (padic_p_pos p).le _)]
  rw [max_eq_right (pow_nonneg (padic_p_pos p).le _)]
  exact max_eq_right hpow_le

lemma mat2_mul (A B : Matrix (Fin 2) (Fin 2) ℚ_[p]) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

lemma one_le_maxNorm (g : G p) : 1 ≤ maxNorm p g := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have h := g.2
    rwa [Matrix.det_fin_two] at h
  have h0011 : ‖g.1 0 0 * g.1 1 1‖ ≤ maxNorm p g * maxNorm p g := by
    rw [norm_mul]
    exact mul_le_mul (entry_le_maxNorm p g 0 0) (entry_le_maxNorm p g 1 1)
      (norm_nonneg _) (maxNorm_nonneg p g)
  have h0110 : ‖g.1 0 1 * g.1 1 0‖ ≤ maxNorm p g * maxNorm p g := by
    rw [norm_mul]
    exact mul_le_mul (entry_le_maxNorm p g 0 1) (entry_le_maxNorm p g 1 0)
      (norm_nonneg _) (maxNorm_nonneg p g)
  have h1 : (1 : ℝ) ≤ maxNorm p g * maxNorm p g := by
    calc (1 : ℝ) = ‖(1 : ℚ_[p])‖ := by simp
      _ = ‖g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0‖ := by rw [hdet]
      _ ≤ max ‖g.1 0 0 * g.1 1 1‖ ‖g.1 0 1 * g.1 1 0‖ := padic_norm_sub_le_max p _ _
      _ ≤ maxNorm p g * maxNorm p g := max_le h0011 h0110
  nlinarith [maxNorm_nonneg p g]

lemma exists_entry_eq_maxNorm (g : G p) : ∃ i j : Fin 2, ‖g.1 i j‖ = maxNorm p g := by
  unfold maxNorm
  rcases max_choice (max ‖g.1 0 0‖ ‖g.1 0 1‖) (max ‖g.1 1 0‖ ‖g.1 1 1‖) with h | h <;> rw [h]
  · rcases max_choice ‖g.1 0 0‖ ‖g.1 0 1‖ with h' | h'
    · exact ⟨0, 0, h'.symm⟩
    · exact ⟨0, 1, h'.symm⟩
  · rcases max_choice ‖g.1 1 0‖ ‖g.1 1 1‖ with h' | h'
    · exact ⟨1, 0, h'.symm⟩
    · exact ⟨1, 1, h'.symm⟩

lemma exists_nat_maxNorm_eq (g : G p) : ∃ n : ℕ, maxNorm p g = (p : ℝ) ^ n := by
  obtain ⟨i, j, hij⟩ := exists_entry_eq_maxNorm p g
  have hpos : (0 : ℝ) < ‖g.1 i j‖ := by linarith [one_le_maxNorm p g]
  have hne : g.1 i j ≠ 0 := norm_pos_iff.mp hpos
  obtain ⟨k, hk⟩ := padic_norm_eq_zpow_of_ne_zero p _ hne
  have hk_ge : (1 : ℝ) ≤ (p : ℝ) ^ k := by linarith [one_le_maxNorm p g]
  have hk0 : 0 ≤ k := by
    by_contra hlt
    push Not at hlt
    have : (p : ℝ) ^ k < (p : ℝ) ^ (0 : ℤ) := zpow_lt_zpow_right₀ (padic_p_gt_one p) hlt
    rw [zpow_zero] at this
    linarith
  refine ⟨k.toNat, ?_⟩
  rw [← hij, hk, ← zpow_natCast, Int.toNat_of_nonneg hk0]

/-- Iwasawa decomposition `G = B * K₀` with diagonal entry a power of `p`. -/
lemma iwasawa_K₀ (g : G p) :
    ∃ (r : ℤ) (b : ℚ_[p]) (k : G p), k ∈ K₀ p ∧
      g = upper p (Units.mk0 ((p : ℚ_[p]) ^ r) (zpow_ne_zero r (padic_p_ne_zero p))) b * k := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero p
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have h := g.2; rwa [Matrix.det_fin_two] at h
  by_cases hle : ‖g.1 1 0‖ ≤ ‖g.1 1 1‖
  · have hw0 : g.1 1 1 ≠ 0 := by
      intro h0
      have hz0 : g.1 1 0 = 0 := by
        rw [h0, norm_zero] at hle
        exact norm_le_zero_iff.mp hle
      rw [h0, hz0] at hdet
      norm_num at hdet
    let r : ℤ := -(g.1 1 1).valuation
    have hwn : ‖g.1 1 1‖ = (p : ℝ) ^ r := Padic.norm_eq_zpow_neg_valuation hw0
    have hu := padic_exists_unit_of_norm_eq_zpow p (g.1 1 1) r hwn
    let u : ℚ_[p] := g.1 1 1 * (p : ℚ_[p]) ^ r
    have hu1 : ‖u‖ = 1 := hu.1
    have hu0 : u ≠ 0 := mul_ne_zero hw0 (zpow_ne_zero r hp0)
    let c : ℚ_[p] := g.1 1 0 * (p : ℚ_[p]) ^ r
    have hc : ‖c‖ ≤ 1 := by
      rw [norm_mul, padic_norm_zpow_p]
      calc ‖g.1 1 0‖ * (p : ℝ) ^ (-r) ≤ (p : ℝ) ^ r * (p : ℝ) ^ (-r) :=
            mul_le_mul_of_nonneg_right (hle.trans_eq hwn) (zpow_nonneg (padic_p_pos p).le _)
        _ = 1 := by rw [← zpow_add₀ (padic_p_pos p).ne', add_neg_cancel, zpow_zero]
    let k : G p := ⟨!![u⁻¹, 0; c, u], by
      rw [Matrix.det_fin_two_of]; simp [inv_mul_cancel₀ hu0]⟩
    have hk : k ∈ K₀ p := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [k, hu1, hc]
    let h := g * k⁻¹
    have hk_inv : k⁻¹.1 = !![u, 0; -c, u⁻¹] := by
      rw [Matrix.SpecialLinearGroup.coe_inv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [k, Matrix.adjugate_fin_two]
    have hh10 : h.1 1 0 = 0 := by
      change (g.1 * k⁻¹.1) 1 0 = 0
      rw [hk_inv, Matrix.mul_apply, Fin.sum_univ_two]
      simp [u, c]; ring
    have hh11 : h.1 1 1 = (p : ℚ_[p]) ^ (-r) := by
      change (g.1 * k⁻¹.1) 1 1 = (p : ℚ_[p]) ^ (-r)
      rw [hk_inv, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, zero_add, u, zpow_neg]
      field_simp [hw0, zpow_ne_zero r hp0]
    have hh00 : h.1 0 0 = (p : ℚ_[p]) ^ r := by
      have hd : h.1.det = 1 := h.2
      rw [Matrix.det_fin_two, hh10, hh11] at hd
      simp only [mul_zero, sub_zero, zpow_neg] at hd
      have hr0 : (p : ℚ_[p]) ^ r ≠ 0 := zpow_ne_zero r hp0
      calc h.1 0 0 = h.1 0 0 * ((p : ℚ_[p]) ^ r)⁻¹ * (p : ℚ_[p]) ^ r := by
            rw [mul_assoc, inv_mul_cancel₀ hr0, mul_one]
        _ = (p : ℚ_[p]) ^ r := by rw [hd, one_mul]
    refine ⟨r, h.1 0 1, k, hk, ?_⟩
    have hupper : h = upper p (Units.mk0 ((p : ℚ_[p]) ^ r) (zpow_ne_zero r hp0)) (h.1 0 1) := by
      ext i j
      fin_cases i <;> fin_cases j
      · simpa [upper] using hh00
      · simp [upper]
      · simpa [upper] using hh10
      · simpa [upper, zpow_neg] using hh11
    rw [← hupper]
    simp [h]
  · push Not at hle
    have hz0 : g.1 1 0 ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hle)
    let r : ℤ := -(g.1 1 0).valuation
    have hzn : ‖g.1 1 0‖ = (p : ℝ) ^ r := Padic.norm_eq_zpow_neg_valuation hz0
    have hu := padic_exists_unit_of_norm_eq_zpow p (g.1 1 0) r hzn
    let u : ℚ_[p] := g.1 1 0 * (p : ℚ_[p]) ^ r
    have hu1 : ‖u‖ = 1 := hu.1
    have hu0 : u ≠ 0 := mul_ne_zero hz0 (zpow_ne_zero r hp0)
    let d : ℚ_[p] := g.1 1 1 * (p : ℚ_[p]) ^ r
    have hd_norm : ‖d‖ ≤ 1 := by
      rw [norm_mul, padic_norm_zpow_p]
      calc ‖g.1 1 1‖ * (p : ℝ) ^ (-r) ≤ (p : ℝ) ^ r * (p : ℝ) ^ (-r) :=
            mul_le_mul_of_nonneg_right (hle.le.trans_eq hzn) (zpow_nonneg (padic_p_pos p).le _)
        _ = 1 := by rw [← zpow_add₀ (padic_p_pos p).ne', add_neg_cancel, zpow_zero]
    let k : G p := ⟨!![0, -u⁻¹; u, d], by
      rw [Matrix.det_fin_two_of]; simp [inv_mul_cancel₀ hu0]⟩
    have hk : k ∈ K₀ p := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [k, hu1, hd_norm]
    let h := g * k⁻¹
    have hk_inv : k⁻¹.1 = !![d, u⁻¹; -u, 0] := by
      rw [Matrix.SpecialLinearGroup.coe_inv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [k, Matrix.adjugate_fin_two]
    have hh10 : h.1 1 0 = 0 := by
      change (g.1 * k⁻¹.1) 1 0 = 0
      rw [hk_inv, Matrix.mul_apply, Fin.sum_univ_two]
      simp [u, d]; ring
    have hh11 : h.1 1 1 = (p : ℚ_[p]) ^ (-r) := by
      change (g.1 * k⁻¹.1) 1 1 = (p : ℚ_[p]) ^ (-r)
      rw [hk_inv, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, add_zero, u, zpow_neg]
      field_simp [hz0, zpow_ne_zero r hp0]
    have hh00 : h.1 0 0 = (p : ℚ_[p]) ^ r := by
      have hd : h.1.det = 1 := h.2
      rw [Matrix.det_fin_two, hh10, hh11] at hd
      simp only [mul_zero, sub_zero, zpow_neg] at hd
      have hr0 : (p : ℚ_[p]) ^ r ≠ 0 := zpow_ne_zero r hp0
      calc h.1 0 0 = h.1 0 0 * ((p : ℚ_[p]) ^ r)⁻¹ * (p : ℚ_[p]) ^ r := by
            rw [mul_assoc, inv_mul_cancel₀ hr0, mul_one]
        _ = (p : ℚ_[p]) ^ r := by rw [hd, one_mul]
    refine ⟨r, h.1 0 1, k, hk, ?_⟩
    have hupper : h = upper p (Units.mk0 ((p : ℚ_[p]) ^ r) (zpow_ne_zero r hp0)) (h.1 0 1) := by
      ext i j
      fin_cases i <;> fin_cases j
      · simpa [upper] using hh00
      · simp [upper]
      · simpa [upper] using hh10
      · simpa [upper, zpow_neg] using hh11
    rw [← hupper]
    simp [h]

/-- Cartan decomposition `SL₂(ℚ_p) = ⨆ K₀ a_n K₀`. -/
lemma cartan_K₀ (g : G p) (n : ℕ) :
    maxNorm p g = (p : ℝ) ^ n ↔ ∃ k₁ ∈ K₀ p, ∃ k₂ ∈ K₀ p, g = k₁ * aMat p n * k₂ := by
  constructor
  · intro hgn
    have hp0 : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero p
    have hmove : ∃ l ∈ K₀ p, ∃ r ∈ K₀ p, ‖(l * g * r).1 1 1‖ = (p : ℝ) ^ n := by
      obtain ⟨i, j, hij⟩ := exists_entry_eq_maxNorm p g
      rw [hgn] at hij
      fin_cases i <;> fin_cases j
      · refine ⟨w₀ p, w₀_mem_K₀ p, w₀ p, w₀_mem_K₀ p, ?_⟩
        have he : (w₀ p * g * w₀ p).1 1 1 = -g.1 0 0 := by
          change (((w₀ p).1 * g.1) * (w₀ p).1) 1 1 = -g.1 0 0
          simp only [mat2_mul, w₀, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
        rw [he, norm_neg]; exact hij
      · refine ⟨w₀ p, w₀_mem_K₀ p, 1, (K₀ p).one_mem, ?_⟩
        have he : (w₀ p * g * 1).1 1 1 = g.1 0 1 := by
          rw [mul_one]
          change ((w₀ p).1 * g.1) 1 1 = g.1 0 1
          simp only [mat2_mul, w₀, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
        rw [he]; exact hij
      · refine ⟨1, (K₀ p).one_mem, w₀ p, w₀_mem_K₀ p, ?_⟩
        have he : (1 * g * w₀ p).1 1 1 = -g.1 1 0 := by
          rw [one_mul]
          change (g.1 * (w₀ p).1) 1 1 = -g.1 1 0
          simp only [mat2_mul, w₀, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
        rw [he, norm_neg]; exact hij
      · exact ⟨1, (K₀ p).one_mem, 1, (K₀ p).one_mem, by simpa using hij⟩
    obtain ⟨l, hl, r, hr, h11⟩ := hmove
    let h := l * g * r
    have hh_max : maxNorm p h = (p : ℝ) ^ n := by
      rw [maxNorm_mul_K₀_right p _ hr, maxNorm_mul_K₀_left p hl, hgn]
    have h11_pos : (0 : ℝ) < ‖h.1 1 1‖ := by rw [h11]; exact pow_pos (padic_p_pos p) n
    have h11_ne : h.1 1 1 ≠ 0 := norm_pos_iff.mp h11_pos
    let L : G p := ⟨!![1, -(h.1 0 1 / h.1 1 1); 0, 1], by simp [Matrix.det_fin_two_of]⟩
    have hL : L ∈ K₀ p := by
      intro i j
      fin_cases i <;> fin_cases j <;> try simp [L]
      rw [h11]
      exact (div_le_one (pow_pos (padic_p_pos p) n)).mpr ((entry_le_maxNorm p h 0 1).trans_eq hh_max)
    let R : G p := ⟨!![1, 0; -(h.1 1 0 / h.1 1 1), 1], by simp [Matrix.det_fin_two_of]⟩
    have hR : R ∈ K₀ p := by
      intro i j
      fin_cases i <;> fin_cases j <;> try simp [R]
      rw [h11]
      exact (div_le_one (pow_pos (padic_p_pos p) n)).mpr ((entry_le_maxNorm p h 1 0).trans_eq hh_max)
    have h11_zpow : ‖h.1 1 1‖ = (p : ℝ) ^ (n : ℤ) := by rw [h11, zpow_natCast]
    have hu := padic_exists_unit_of_norm_eq_zpow p (h.1 1 1) n h11_zpow
    let u : ℚ_[p] := h.1 1 1 * (p : ℚ_[p]) ^ (n : ℤ)
    have hu1 : ‖u‖ = 1 := hu.1
    have hu0 : u ≠ 0 := mul_ne_zero h11_ne (zpow_ne_zero n hp0)
    let D : G p := ⟨!![u, 0; 0, u⁻¹], by rw [Matrix.det_fin_two_of]; simp [mul_inv_cancel₀ hu0]⟩
    have hD : D ∈ K₀ p := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [D, hu1]
    have hdiag : D * L * h * R = aMat p n := by
      have hdet : h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0 = 1 := by
        have hd := h.2; rwa [Matrix.det_fin_two] at hd
      ext i j
      change (((D.1 * L.1) * h.1) * R.1) i j = (aMat p n).1 i j
      fin_cases i <;> fin_cases j
      · change (((D.1 * L.1) * h.1) * R.1) 0 0 = (aMat p n).1 0 0
        simp only [mat2_mul, D, L, R, aMat, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        dsimp only [u]
        field_simp [h11_ne]
        linear_combination ((p : ℚ_[p]) ^ (n : ℤ) * h.1 1 1) * hdet
      · change (((D.1 * L.1) * h.1) * R.1) 0 1 = (aMat p n).1 0 1
        simp only [mat2_mul, D, L, R, aMat, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [h11_ne]
        ring
      · change (((D.1 * L.1) * h.1) * R.1) 1 0 = (aMat p n).1 1 0
        simp only [mat2_mul, D, L, R, aMat, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [h11_ne]
        ring
      · change (((D.1 * L.1) * h.1) * R.1) 1 1 = (aMat p n).1 1 1
        simp only [mat2_mul, D, L, R, aMat, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        dsimp only [u]
        rw [zpow_neg]
        field_simp [h11_ne, zpow_ne_zero n hp0]
        ring
    refine ⟨(D * L * l)⁻¹, (K₀ p).inv_mem ((K₀ p).mul_mem ((K₀ p).mul_mem hD hL) hl),
      (r * R)⁻¹, (K₀ p).inv_mem ((K₀ p).mul_mem hr hR), ?_⟩
    have hmul : (D * L * l) * g * (r * R) = aMat p n := by
      simpa [h, mul_assoc] using hdiag
    calc g = (D * L * l)⁻¹ * ((D * L * l) * g * (r * R)) * (r * R)⁻¹ := by group
      _ = (D * L * l)⁻¹ * aMat p n * (r * R)⁻¹ := by rw [hmul]
  · rintro ⟨k₁, hk₁, k₂, hk₂, rfl⟩
    rw [maxNorm_mul_K₀_right p _ hk₂, maxNorm_mul_K₀_left p hk₁, maxNorm_aMat]

/-- Index type for the `p(p + 1)` left cosets of `K₀` inside `D₁ = K₀ a₁ K₀`. -/
abbrev Idx1 (p : ℕ) : Type := Fin (p ^ 2) ⊕ Fin (p - 1) ⊕ Unit

/-- Explicit coset representatives of `D₁ / K₀`. -/
noncomputable def rep1 : Idx1 p → G p
  | Sum.inl j => ⟨!![(p : ℚ_[p]), (j.1 : ℚ_[p]) / (p : ℚ_[p]); 0, (p : ℚ_[p])⁻¹], by
      rw [Matrix.det_fin_two_of]; simp [mul_inv_cancel₀ (padic_p_ne_zero p)]⟩
  | Sum.inr (Sum.inl j) => ⟨!![1, ((j.1 + 1 : ℕ) : ℚ_[p]) / (p : ℚ_[p]); 0, 1], by
      simp [Matrix.det_fin_two_of]⟩
  | Sum.inr (Sum.inr ()) => aMat p (-1)

lemma rep1_maxNorm (i : Idx1 p) : maxNorm p (rep1 p i) = (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := padic_p_pos p
  have hp1 : (1 : ℝ) < (p : ℝ) := padic_p_gt_one p
  rcases i with j | j | ⟨⟩
  · have h00 : ‖(rep1 p (Sum.inl j)).1 0 0‖ = (p : ℝ)⁻¹ := by
      change ‖(p : ℚ_[p])‖ = _; exact Padic.norm_p
    have h01 : ‖(rep1 p (Sum.inl j)).1 0 1‖ ≤ (p : ℝ) := by
      change ‖(j.1 : ℚ_[p]) / (p : ℚ_[p])‖ ≤ (p : ℝ)
      rw [norm_div, Padic.norm_p, div_inv_eq_mul]
      exact (mul_le_mul_of_nonneg_right (padic_norm_nat_le_one p j.1) hp_pos.le).trans_eq (one_mul _)
    have h10 : ‖(rep1 p (Sum.inl j)).1 1 0‖ = 0 := by simp [rep1]
    have h11 : ‖(rep1 p (Sum.inl j)).1 1 1‖ = (p : ℝ) := by
      change ‖(p : ℚ_[p])⁻¹‖ = _; rw [norm_inv, Padic.norm_p, inv_inv]
    rw [maxNorm, h00, h10, h11]
    have hinv_le : (p : ℝ)⁻¹ ≤ (p : ℝ) := (inv_le_one_of_one_le₀ hp1.le).trans hp1.le
    rw [max_eq_right hp_pos.le]
    exact max_eq_right (max_le hinv_le h01)
  · have hnd : ¬ p ∣ (j.1 + 1) := by
      intro hdvd
      have hle : p ≤ j.1 + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
      have hlt : j.1 < p - 1 := j.2
      have hp2 : 1 ≤ p := hp.out.pos
      omega
    have h01 : ‖(rep1 p (Sum.inr (Sum.inl j))).1 0 1‖ = (p : ℝ) := by
      change ‖((j.1 + 1 : ℕ) : ℚ_[p]) / (p : ℚ_[p])‖ = (p : ℝ)
      rw [norm_div, padic_norm_nat_eq_one_of_not_dvd p _ hnd, Padic.norm_p, div_inv_eq_mul, one_mul]
    have h00 : ‖(rep1 p (Sum.inr (Sum.inl j))).1 0 0‖ = 1 := by simp [rep1]
    have h10 : ‖(rep1 p (Sum.inr (Sum.inl j))).1 1 0‖ = 0 := by simp [rep1]
    have h11 : ‖(rep1 p (Sum.inr (Sum.inl j))).1 1 1‖ = 1 := by simp [rep1]
    rw [maxNorm, h00, h01, h10, h11]
    rw [max_eq_right hp1.le, max_eq_right (zero_le_one : (0 : ℝ) ≤ 1), max_eq_left hp1.le]
  · have h00 : ‖(aMat p (-1)).1 0 0‖ = (p : ℝ) := by
      change ‖(p : ℚ_[p]) ^ (-1 : ℤ)‖ = _; rw [padic_norm_zpow_p]; simp
    have h11 : ‖(aMat p (-1)).1 1 1‖ = (p : ℝ)⁻¹ := by
      change ‖(p : ℚ_[p]) ^ (-(-1 : ℤ))‖ = _; rw [padic_norm_zpow_p]; simp
    have h01 : ‖(aMat p (-1)).1 0 1‖ = 0 := by simp [aMat]
    have h10 : ‖(aMat p (-1)).1 1 0‖ = 0 := by simp [aMat]
    rw [rep1, maxNorm, h00, h01, h10, h11]
    have hinv_le : (p : ℝ)⁻¹ ≤ (p : ℝ) := (inv_le_one_of_one_le₀ hp1.le).trans hp1.le
    rw [max_eq_left hp_pos.le, max_eq_right (inv_nonneg.mpr hp_pos.le), max_eq_left hinv_le]

lemma rep1_coset_inj {i₁ i₂ : Idx1 p} (h : (rep1 p i₁)⁻¹ * rep1 p i₂ ∈ K₀ p) : i₁ = i₂ := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero p
  have hp1 : (1 : ℝ) < (p : ℝ) := padic_p_gt_one p
  have h00_le : ‖((rep1 p i₁)⁻¹ * rep1 p i₂).1 0 0‖ ≤ 1 := h 0 0
  have h01_le : ‖((rep1 p i₁)⁻¹ * rep1 p i₂).1 0 1‖ ≤ 1 := h 0 1
  have h11_le : ‖((rep1 p i₁)⁻¹ * rep1 p i₂).1 1 1‖ ≤ 1 := h 1 1
  have hinv_val : ∀ g : G p, g⁻¹.1 = g.1.adjugate := Matrix.SpecialLinearGroup.coe_inv
  rcases i₁ with j₁ | j₁ | ⟨⟩ <;> rcases i₂ with j₂ | j₂ | ⟨⟩
  · congr 1
    have h01 : ((rep1 p (Sum.inl j₁))⁻¹ * rep1 p (Sum.inl j₂)).1 0 1 =
        ((j₂.1 : ℚ_[p]) - (j₁.1 : ℚ_[p])) / (p : ℚ_[p]) ^ 2 := by
      change ((rep1 p (Sum.inl j₁))⁻¹.1 * (rep1 p (Sum.inl j₂)).1) 0 1 = _
      rw [hinv_val, Matrix.mul_apply, Fin.sum_univ_two]
      simp [rep1, Matrix.adjugate_fin_two]
      field_simp [hp0]
      ring
    rw [h01, norm_div, padic_norm_pow_p] at h01_le
    have hle : ‖(j₂.1 : ℚ_[p]) - (j₁.1 : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(2 : ℕ) : ℤ) := by
      rwa [div_le_one (zpow_pos (padic_p_pos p) _)] at h01_le
    exact Fin.ext ((padic_norm_sub_nat_le_pow_iff p 2 j₁.1 j₂.1 j₁.2 j₂.2).mp hle)
  · exfalso
    have h00 : ((rep1 p (Sum.inl j₁))⁻¹ * rep1 p (Sum.inr (Sum.inl j₂))).1 0 0 = (p : ℚ_[p])⁻¹ := by
      change ((rep1 p (Sum.inl j₁))⁻¹.1 * (rep1 p (Sum.inr (Sum.inl j₂))).1) 0 0 = _
      rw [hinv_val, Matrix.mul_apply, Fin.sum_univ_two]
      simp [rep1, Matrix.adjugate_fin_two]
    rw [h00, norm_inv, Padic.norm_p, inv_inv] at h00_le
    linarith
  · exfalso
    have h00 : ((rep1 p (Sum.inl j₁))⁻¹ * rep1 p (Sum.inr (Sum.inr ()))).1 0 0 =
        ((p : ℚ_[p]) ^ 2)⁻¹ := by
      change ((rep1 p (Sum.inl j₁))⁻¹.1 * (rep1 p (Sum.inr (Sum.inr ()))).1) 0 0 = _
      rw [hinv_val, Matrix.mul_apply, Fin.sum_univ_two]
      simp [rep1, aMat, Matrix.adjugate_fin_two]
      field_simp [hp0]
    rw [h00, norm_inv, padic_norm_pow_p, zpow_neg, zpow_natCast, inv_inv] at h00_le
    nlinarith
  · exfalso
    have h11 : ((rep1 p (Sum.inr (Sum.inl j₁)))⁻¹ * rep1 p (Sum.inl j₂)).1 1 1 = (p : ℚ_[p])⁻¹ := by
      change ((rep1 p (Sum.inr (Sum.inl j₁)))⁻¹.1 * (rep1 p (Sum.inl j₂)).1) 1 1 = _
      rw [hinv_val, Matrix.mul_apply, Fin.sum_univ_two]
      simp [rep1, Matrix.adjugate_fin_two]
    rw [h11, norm_inv, Padic.norm_p, inv_inv] at h11_le
    linarith
  · congr 2
    have h01 : ((rep1 p (Sum.inr (Sum.inl j₁)))⁻¹ * rep1 p (Sum.inr (Sum.inl j₂))).1 0 1 =
        (((j₂.1 + 1 : ℕ) : ℚ_[p]) - ((j₁.1 + 1 : ℕ) : ℚ_[p])) / (p : ℚ_[p]) := by
      change ((rep1 p (Sum.inr (Sum.inl j₁)))⁻¹.1 * (rep1 p (Sum.inr (Sum.inl j₂))).1) 0 1 = _
      rw [hinv_val, Matrix.mul_apply, Fin.sum_univ_two]
      simp [rep1, Matrix.adjugate_fin_two]
      ring
    rw [h01, norm_div, Padic.norm_p] at h01_le
    have hle : ‖((j₂.1 + 1 : ℕ) : ℚ_[p]) - ((j₁.1 + 1 : ℕ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℕ) : ℤ) := by
      have := (div_le_one (inv_pos.mpr (padic_p_pos p))).mp h01_le
      simpa using this
    have hp1_lt : j₁.1 + 1 < p ^ 1 := by have := j₁.2; have := hp.out.pos; simp; omega
    have hp2_lt : j₂.1 + 1 < p ^ 1 := by have := j₂.2; have := hp.out.pos; simp; omega
    have heq := (padic_norm_sub_nat_le_pow_iff p 1 (j₁.1 + 1) (j₂.1 + 1) hp1_lt hp2_lt).mp hle
    exact Fin.ext (by omega)
  · exfalso
    have h00 : ((rep1 p (Sum.inr (Sum.inl j₁)))⁻¹ * rep1 p (Sum.inr (Sum.inr ()))).1 0 0 =
        (p : ℚ_[p])⁻¹ := by
      change ((rep1 p (Sum.inr (Sum.inl j₁)))⁻¹.1 * (rep1 p (Sum.inr (Sum.inr ()))).1) 0 0 = _
      rw [hinv_val, Matrix.mul_apply, Fin.sum_univ_two]
      simp [rep1, aMat, Matrix.adjugate_fin_two]
    rw [h00, norm_inv, Padic.norm_p, inv_inv] at h00_le
    linarith
  · exfalso
    have h11 : ((rep1 p (Sum.inr (Sum.inr ())))⁻¹ * rep1 p (Sum.inl j₂)).1 1 1 =
        ((p : ℚ_[p]) ^ 2)⁻¹ := by
      change ((rep1 p (Sum.inr (Sum.inr ())))⁻¹.1 * (rep1 p (Sum.inl j₂)).1) 1 1 = _
      rw [hinv_val, Matrix.mul_apply, Fin.sum_univ_two]
      simp [rep1, aMat, Matrix.adjugate_fin_two]
      field_simp [hp0]
    rw [h11, norm_inv, padic_norm_pow_p, zpow_neg, zpow_natCast, inv_inv] at h11_le
    nlinarith
  · exfalso
    have h11 : ((rep1 p (Sum.inr (Sum.inr ())))⁻¹ * rep1 p (Sum.inr (Sum.inl j₂))).1 1 1 =
        (p : ℚ_[p])⁻¹ := by
      change ((rep1 p (Sum.inr (Sum.inr ())))⁻¹.1 * (rep1 p (Sum.inr (Sum.inl j₂))).1) 1 1 = _
      rw [hinv_val, Matrix.mul_apply, Fin.sum_univ_two]
      simp [rep1, aMat, Matrix.adjugate_fin_two]
    rw [h11, norm_inv, Padic.norm_p, inv_inv] at h11_le
    linarith
  · rfl

lemma rep1_coset_exists (g : G p) (hg : maxNorm p g = (p : ℝ)) :
    ∃ i : Idx1 p, (rep1 p i)⁻¹ * g ∈ K₀ p := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero p
  have hp_pos : (0 : ℝ) < (p : ℝ) := padic_p_pos p
  have hp1 : (1 : ℝ) < (p : ℝ) := padic_p_gt_one p
  obtain ⟨r, b, k, hk, hgk⟩ := iwasawa_K₀ p g
  let u := upper p (Units.mk0 ((p : ℚ_[p]) ^ r) (zpow_ne_zero r hp0)) b
  have hu_max : maxNorm p u = (p : ℝ) := by
    have := maxNorm_mul_K₀_right p u hk
    rw [← hgk, hg] at this
    exact this.symm
  have hpr_le : (p : ℝ) ^ (-r) ≤ (p : ℝ) := by
    have := entry_le_maxNorm p u 0 0
    rw [hu_max] at this
    simpa [u, upper, padic_norm_zpow_p] using this
  have hpmr_le : (p : ℝ) ^ r ≤ (p : ℝ) := by
    have := entry_le_maxNorm p u 1 1
    rw [hu_max] at this
    simpa [u, upper, zpow_neg, norm_inv, padic_norm_zpow_p] using this
  have hb_le : ‖b‖ ≤ (p : ℝ) := by
    have := entry_le_maxNorm p u 0 1
    rw [hu_max] at this
    simpa [u, upper] using this
  have hr_le : r ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have : (p : ℝ) ^ (1 : ℤ) < (p : ℝ) ^ r := zpow_lt_zpow_right₀ hp1 hlt
    rw [zpow_one] at this; linarith
  have hr_ge : -1 ≤ r := by
    by_contra hlt
    push Not at hlt
    have : (p : ℝ) ^ (1 : ℤ) < (p : ℝ) ^ (-r) := zpow_lt_zpow_right₀ hp1 (by omega)
    rw [zpow_one] at this; linarith
  have hpb_le : ‖(p : ℚ_[p]) * b‖ ≤ 1 := by
    rw [norm_mul, Padic.norm_p]
    exact (mul_le_mul_of_nonneg_left hb_le (inv_nonneg.mpr hp_pos.le)).trans_eq
      (inv_mul_cancel₀ hp_pos.ne')
  have hr_cases : r = 1 ∨ r = 0 ∨ r = -1 := by omega
  rcases hr_cases with rfl | rfl | rfl
  · obtain ⟨j, hj⟩ := padic_exists_fin_approx p 2 ((p : ℚ_[p]) * b) hpb_le
    refine ⟨Sum.inl j, ?_⟩
    rw [hgk, ← mul_assoc]
    refine (K₀ p).mul_mem ?_ hk
    intro r' c'
    change ‖((rep1 p (Sum.inl j))⁻¹.1 * u.1) r' c'‖ ≤ 1
    fin_cases r' <;> fin_cases c'
    · change ‖((rep1 p (Sum.inl j))⁻¹.1 * u.1) 0 0‖ ≤ 1
      rw [Matrix.SpecialLinearGroup.coe_inv]
      simp [rep1, u, upper, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hp0]
    · change ‖((rep1 p (Sum.inl j))⁻¹.1 * u.1) 0 1‖ ≤ 1
      have h01 : ((rep1 p (Sum.inl j))⁻¹.1 * u.1) 0 1 =
          ((p : ℚ_[p]) * b - (j.1 : ℚ_[p])) / (p : ℚ_[p]) ^ 2 := by
        rw [Matrix.SpecialLinearGroup.coe_inv]
        simp [rep1, u, upper, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hp0]
        ring
      rw [h01, norm_div, padic_norm_pow_p]
      exact (div_le_one (zpow_pos hp_pos _)).mpr hj
    · change ‖((rep1 p (Sum.inl j))⁻¹.1 * u.1) 1 0‖ ≤ 1
      rw [Matrix.SpecialLinearGroup.coe_inv]
      simp [rep1, u, upper, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    · change ‖((rep1 p (Sum.inl j))⁻¹.1 * u.1) 1 1‖ ≤ 1
      rw [Matrix.SpecialLinearGroup.coe_inv]
      simp [rep1, u, upper, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hp0]
  · obtain ⟨j, hj⟩ := padic_exists_fin_approx p 1 ((p : ℚ_[p]) * b) hpb_le
    have hj_ne0 : j.1 ≠ 0 := by
      intro h0
      rw [h0] at hj
      simp only [Nat.cast_zero, sub_zero, norm_mul, Padic.norm_p, zpow_neg] at hj
      have hb1 : ‖b‖ ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hj hp_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul] at this
        simpa [mul_inv_cancel₀ hp_pos.ne'] using this
      have hmax1 : maxNorm p u ≤ 1 := by
        rw [maxNorm_le_iff]
        intro r' c'
        fin_cases r' <;> fin_cases c' <;> simp [u, upper, hb1]
      linarith
    have hj_lt : j.1 - 1 < p - 1 := by have := j.2; simp at this; omega
    let j' : Fin (p - 1) := ⟨j.1 - 1, hj_lt⟩
    have hj'_eq : j'.1 + 1 = j.1 := by dsimp [j']; omega
    refine ⟨Sum.inr (Sum.inl j'), ?_⟩
    rw [hgk, ← mul_assoc]
    refine (K₀ p).mul_mem ?_ hk
    intro r' c'
    change ‖((rep1 p (Sum.inr (Sum.inl j')))⁻¹.1 * u.1) r' c'‖ ≤ 1
    fin_cases r' <;> fin_cases c'
    · change ‖((rep1 p (Sum.inr (Sum.inl j')))⁻¹.1 * u.1) 0 0‖ ≤ 1
      rw [Matrix.SpecialLinearGroup.coe_inv]
      simp [rep1, u, upper, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    · change ‖((rep1 p (Sum.inr (Sum.inl j')))⁻¹.1 * u.1) 0 1‖ ≤ 1
      have h01 : ((rep1 p (Sum.inr (Sum.inl j')))⁻¹.1 * u.1) 0 1 =
          ((p : ℚ_[p]) * b - (j.1 : ℚ_[p])) / (p : ℚ_[p]) := by
        rw [Matrix.SpecialLinearGroup.coe_inv]
        simp [rep1, u, upper, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hj'_eq]
        field_simp [hp0]
        ring
      rw [h01, norm_div, Padic.norm_p]
      exact (div_le_one (inv_pos.mpr hp_pos)).mpr (by simpa using hj)
    · change ‖((rep1 p (Sum.inr (Sum.inl j')))⁻¹.1 * u.1) 1 0‖ ≤ 1
      rw [Matrix.SpecialLinearGroup.coe_inv]
      simp [rep1, u, upper, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    · change ‖((rep1 p (Sum.inr (Sum.inl j')))⁻¹.1 * u.1) 1 1‖ ≤ 1
      rw [Matrix.SpecialLinearGroup.coe_inv]
      simp [rep1, u, upper, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨Sum.inr (Sum.inr ()), ?_⟩
    rw [hgk, ← mul_assoc]
    refine (K₀ p).mul_mem ?_ hk
    intro r' c'
    change ‖((rep1 p (Sum.inr (Sum.inr ())))⁻¹.1 * u.1) r' c'‖ ≤ 1
    fin_cases r' <;> fin_cases c'
    · change ‖((rep1 p (Sum.inr (Sum.inr ())))⁻¹.1 * u.1) 0 0‖ ≤ 1
      rw [Matrix.SpecialLinearGroup.coe_inv]
      simp [rep1, aMat, u, upper, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hp0]
    · change ‖((rep1 p (Sum.inr (Sum.inr ())))⁻¹.1 * u.1) 0 1‖ ≤ 1
      have h01 : ((rep1 p (Sum.inr (Sum.inr ())))⁻¹.1 * u.1) 0 1 = (p : ℚ_[p]) * b := by
        rw [Matrix.SpecialLinearGroup.coe_inv]
        simp [rep1, aMat, u, upper, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h01]
      exact hpb_le
    · change ‖((rep1 p (Sum.inr (Sum.inr ())))⁻¹.1 * u.1) 1 0‖ ≤ 1
      rw [Matrix.SpecialLinearGroup.coe_inv]
      simp [rep1, aMat, u, upper, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    · change ‖((rep1 p (Sum.inr (Sum.inr ())))⁻¹.1 * u.1) 1 1‖ ≤ 1
      rw [Matrix.SpecialLinearGroup.coe_inv]
      simp [rep1, aMat, u, upper, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hp0]

lemma rep1_coset_unique (g : G p) (hg : maxNorm p g = (p : ℝ)) :
    ∃! i : Idx1 p, (rep1 p i)⁻¹ * g ∈ K₀ p := by
  obtain ⟨i, hi⟩ := rep1_coset_exists p g hg
  refine ⟨i, hi, fun i' hi' => ?_⟩
  apply rep1_coset_inj p
  have hmem := (K₀ p).mul_mem hi' ((K₀ p).inv_mem hi)
  convert hmem using 1
  group

lemma aMat_mul_rep1_maxNorm (n : ℕ) (hn : 1 ≤ n) :
    (∀ j : Fin (p ^ 2), maxNorm p (aMat p n * rep1 p (Sum.inl j)) = (p : ℝ) ^ (n + 1)) ∧
    (∀ j : Fin (p - 1), maxNorm p (aMat p n * rep1 p (Sum.inr (Sum.inl j))) = (p : ℝ) ^ n) ∧
    maxNorm p (aMat p n * rep1 p (Sum.inr (Sum.inr ()))) = (p : ℝ) ^ (n - 1) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero p
  have hp_pos : (0 : ℝ) < (p : ℝ) := padic_p_pos p
  have hp1 : (1 : ℝ) < (p : ℝ) := padic_p_gt_one p
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have h00 : ‖(aMat p n * rep1 p (Sum.inl j)).1 0 0‖ = (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
      change ‖((aMat p n).1 * (rep1 p (Sum.inl j)).1) 0 0‖ = _
      have he : ((aMat p n).1 * (rep1 p (Sum.inl j)).1) 0 0 = (p : ℚ_[p]) ^ (n + 1) := by
        simp [aMat, rep1, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
      rw [he, padic_norm_pow_p]
    have h01 : ‖(aMat p n * rep1 p (Sum.inl j)).1 0 1‖ ≤ 1 := by
      change ‖((aMat p n).1 * (rep1 p (Sum.inl j)).1) 0 1‖ ≤ 1
      have he : ((aMat p n).1 * (rep1 p (Sum.inl j)).1) 0 1 =
          (p : ℚ_[p]) ^ (n - 1) * (j.1 : ℚ_[p]) := by
        simp only [aMat, rep1, mat2_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, zpow_natCast]
        have hn1 : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hn1, pow_succ]
        field_simp [hp0]
        ring
      rw [he, norm_mul, padic_norm_pow_p]
      have h1 : (p : ℝ) ^ (-((n - 1 : ℕ) : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le)
      exact mul_le_one₀ h1 (norm_nonneg _) (padic_norm_nat_le_one p j.1)
    have h10 : ‖(aMat p n * rep1 p (Sum.inl j)).1 1 0‖ = 0 := by
      change ‖((aMat p n).1 * (rep1 p (Sum.inl j)).1) 1 0‖ = 0
      simp [aMat, rep1, Matrix.mul_apply, Fin.sum_univ_two]
    have h11 : ‖(aMat p n * rep1 p (Sum.inl j)).1 1 1‖ = (p : ℝ) ^ (n + 1) := by
      change ‖((aMat p n).1 * (rep1 p (Sum.inl j)).1) 1 1‖ = _
      simp [aMat, rep1, Matrix.mul_apply, Fin.sum_univ_two, norm_mul, norm_inv, Padic.norm_p,
        pow_succ]
    rw [maxNorm, h00, h10, h11]
    have hge1 : (1 : ℝ) ≤ (p : ℝ) ^ (n + 1) := one_le_pow₀ hp1.le
    have h00_le : (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) ≤ (p : ℝ) ^ (n + 1) := by
      rw [zpow_neg, zpow_natCast]; exact (inv_le_one_of_one_le₀ hge1).trans hge1
    rw [max_eq_right (pow_nonneg hp_pos.le _)]
    exact max_eq_right (max_le h00_le (h01.trans hge1))
  · intro j
    have h00 : ‖(aMat p n * rep1 p (Sum.inr (Sum.inl j))).1 0 0‖ = (p : ℝ) ^ (-(n : ℤ)) := by
      change ‖((aMat p n).1 * (rep1 p (Sum.inr (Sum.inl j))).1) 0 0‖ = _
      simp [aMat, rep1, Matrix.mul_apply, Fin.sum_univ_two]
    have h01 : ‖(aMat p n * rep1 p (Sum.inr (Sum.inl j))).1 0 1‖ ≤ 1 := by
      change ‖((aMat p n).1 * (rep1 p (Sum.inr (Sum.inl j))).1) 0 1‖ ≤ 1
      have he : ((aMat p n).1 * (rep1 p (Sum.inr (Sum.inl j))).1) 0 1 =
          (p : ℚ_[p]) ^ (n - 1) * ((j.1 + 1 : ℕ) : ℚ_[p]) := by
        simp only [aMat, rep1, mat2_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, zpow_natCast]
        have hn1 : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hn1, pow_succ]
        field_simp [hp0]
        ring
      rw [he, norm_mul, padic_norm_pow_p]
      have h1 : (p : ℝ) ^ (-((n - 1 : ℕ) : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le)
      exact mul_le_one₀ h1 (norm_nonneg _) (padic_norm_nat_le_one p (j.1 + 1))
    have h10 : ‖(aMat p n * rep1 p (Sum.inr (Sum.inl j))).1 1 0‖ = 0 := by
      change ‖((aMat p n).1 * (rep1 p (Sum.inr (Sum.inl j))).1) 1 0‖ = 0
      simp [aMat, rep1, Matrix.mul_apply, Fin.sum_univ_two]
    have h11 : ‖(aMat p n * rep1 p (Sum.inr (Sum.inl j))).1 1 1‖ = (p : ℝ) ^ n := by
      change ‖((aMat p n).1 * (rep1 p (Sum.inr (Sum.inl j))).1) 1 1‖ = _
      simp [aMat, rep1, Matrix.mul_apply, Fin.sum_univ_two]
    rw [maxNorm, h00, h10, h11]
    have hge1 : (1 : ℝ) ≤ (p : ℝ) ^ n := one_le_pow₀ hp1.le
    have h00_le : (p : ℝ) ^ (-(n : ℤ)) ≤ (p : ℝ) ^ n := by
      rw [zpow_neg, zpow_natCast]; exact (inv_le_one_of_one_le₀ hge1).trans hge1
    rw [max_eq_right (pow_nonneg hp_pos.le _)]
    exact max_eq_right (max_le h00_le (h01.trans hge1))
  · have he : aMat p n * rep1 p (Sum.inr (Sum.inr ())) = aMat p ((n - 1 : ℕ) : ℤ) := by
      rw [rep1, ← aMat_add]
      congr 1
      omega
    rw [he, maxNorm_aMat]

/-- Spherical Hecke operator on `fixedBy X.ρ (K₀ p)`. -/
noncomputable def heckeOp (X : CRep (G p)) :
    fixedBy X.ρ (K₀ p) →ₗ[ℂ] fixedBy X.ρ (K₀ p) where
  toFun v := ⟨∑ i : Idx1 p, X.ρ (rep1 p i) v.1, by
    intro k hk
    rw [map_sum]
    have hperm : ∀ i : Idx1 p, ∃! j : Idx1 p, (rep1 p j)⁻¹ * (k * rep1 p i) ∈ K₀ p := by
      intro i
      refine rep1_coset_unique p (k * rep1 p i) ?_
      rw [maxNorm_mul_K₀_left p hk, rep1_maxNorm]
    let f : Idx1 p → Idx1 p := fun i => Classical.choose (hperm i)
    have hf_spec : ∀ i, (rep1 p (f i))⁻¹ * (k * rep1 p i) ∈ K₀ p := fun i =>
      (Classical.choose_spec (hperm i)).1
    have hf_bij : Function.Bijective f := by
      refine (Finite.injective_iff_bijective).mp ?_
      intro i₁ i₂ heq
      have h1 := hf_spec i₁
      have h2 := hf_spec i₂
      rw [heq] at h1
      have hmem : (rep1 p i₁)⁻¹ * rep1 p i₂ ∈ K₀ p := by
        have hm := (K₀ p).mul_mem ((K₀ p).inv_mem h1) h2
        convert hm using 1
        group
      exact rep1_coset_inj p hmem
    let e : Idx1 p ≃ Idx1 p := Equiv.ofBijective f hf_bij
    refine Fintype.sum_equiv e _ _ ?_
    intro i
    have hk' := hf_spec i
    have hmul : k * rep1 p i = rep1 p (f i) * ((rep1 p (f i))⁻¹ * (k * rep1 p i)) := by group
    change X.ρ k (X.ρ (rep1 p i) v.1) = X.ρ (rep1 p (f i)) v.1
    rw [← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply, v.2 _ hk']⟩
  map_add' v₁ v₂ := by
    ext1
    simp [map_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext1
    simp [map_smul, Finset.smul_sum]

/-- Double coset `D n = {g | maxNorm g = p^n}`. -/
def Dset (n : ℕ) : Set (G p) := {g : G p | maxNorm p g = (p : ℝ) ^ n}

lemma isOpen_Dset (n : ℕ) : IsOpen (Dset p n) := by
  rw [isOpen_iff_mem_nhds]
  intro g hg
  have hopen : IsOpen ((fun x => g * x) '' (K₀ p : Set (G p))) :=
    (Homeomorph.mulLeft g).isOpenMap _ (isOpen_K₀ p)
  have hmem : g ∈ (fun x => g * x) '' (K₀ p : Set (G p)) := ⟨1, (K₀ p).one_mem, mul_one g⟩
  refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
  rintro _ ⟨k, hk, rfl⟩
  change maxNorm p (g * k) = (p : ℝ) ^ n
  rw [maxNorm_mul_K₀_right p g hk]
  exact hg

lemma measurableSet_Dset (n : ℕ) : MeasurableSet (Dset p n) :=
  (isOpen_Dset p n).measurableSet

lemma pairwiseDisjoint_Dset : Pairwise (fun n₁ n₂ => Disjoint (Dset p n₁) (Dset p n₂)) := by
  intro n₁ n₂ hne
  rw [Set.disjoint_left]
  intro g hg₁ hg₂
  have heq : (p : ℝ) ^ n₁ = (p : ℝ) ^ n₂ := hg₁.symm.trans hg₂
  exact hne (StrictMono.injective (pow_right_strictMono₀ (padic_p_gt_one p)) heq)

/-- Lower bound `p^(2n) * μ(K₀) ≤ μ(D n)` for any Haar measure `μ` on `SL₂(ℚ_p)`. -/
lemma haar_Dset_ge (μ : Measure (G p)) [μ.IsHaarMeasure] (n : ℕ) :
    ((p : ENNReal) ^ (2 * n)) * μ (K₀ p : Set (G p)) ≤ μ (Dset p n) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero p
  have hp_pos : (0 : ℝ) < (p : ℝ) := padic_p_pos p
  have hp1 : (1 : ℝ) < (p : ℝ) := padic_p_gt_one p
  let g_n : Fin (p ^ (2 * n)) → G p := fun j =>
    ⟨!![(p : ℚ_[p]) ^ n, (j.1 : ℚ_[p]) / (p : ℚ_[p]) ^ n; 0, ((p : ℚ_[p]) ^ n)⁻¹], by
      rw [Matrix.det_fin_two_of]; simp [mul_inv_cancel₀ (pow_ne_zero n hp0)]⟩
  let C : Fin (p ^ (2 * n)) → Set (G p) := fun j => (fun x => g_n j * x) '' (K₀ p : Set (G p))
  have hC_meas : ∀ j, MeasurableSet (C j) := fun j =>
    ((Homeomorph.mulLeft (g_n j)).isOpenMap _ (isOpen_K₀ p)).measurableSet
  have hC_sub : ∀ j, C j ⊆ Dset p n := by
    rintro j _ ⟨k, hk, rfl⟩
    change maxNorm p (g_n j * k) = (p : ℝ) ^ n
    rw [maxNorm_mul_K₀_right p _ hk]
    have h00 : ‖(g_n j).1 0 0‖ = (p : ℝ) ^ (-(n : ℤ)) := by
      change ‖(p : ℚ_[p]) ^ n‖ = _; exact padic_norm_pow_p p n
    have h01 : ‖(g_n j).1 0 1‖ ≤ (p : ℝ) ^ n := by
      change ‖(j.1 : ℚ_[p]) / (p : ℚ_[p]) ^ n‖ ≤ (p : ℝ) ^ n
      rw [norm_div, padic_norm_pow_p, zpow_neg, zpow_natCast, div_inv_eq_mul]
      exact (mul_le_mul_of_nonneg_right (padic_norm_nat_le_one p j.1)
        (pow_nonneg hp_pos.le n)).trans_eq (one_mul _)
    have h10 : ‖(g_n j).1 1 0‖ = 0 := by simp [g_n]
    have h11 : ‖(g_n j).1 1 1‖ = (p : ℝ) ^ n := by
      change ‖((p : ℚ_[p]) ^ n)⁻¹‖ = _
      rw [norm_inv, padic_norm_pow_p, zpow_neg, zpow_natCast, inv_inv]
    rw [maxNorm, h00, h10, h11]
    have hge1 : (1 : ℝ) ≤ (p : ℝ) ^ n := one_le_pow₀ hp1.le
    have h00_le : (p : ℝ) ^ (-(n : ℤ)) ≤ (p : ℝ) ^ n := by
      rw [zpow_neg, zpow_natCast]; exact (inv_le_one_of_one_le₀ hge1).trans hge1
    rw [max_eq_right (pow_nonneg hp_pos.le _)]
    exact max_eq_right (max_le h00_le h01)
  have hC_disj : Pairwise (fun j₁ j₂ => Disjoint (C j₁) (C j₂)) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    rintro x ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, heq⟩
    have hmem : (g_n j₁)⁻¹ * g_n j₂ ∈ K₀ p := by
      dsimp only at heq
      have hm := (K₀ p).mul_mem hk₁ ((K₀ p).inv_mem hk₂)
      have h1 : (g_n j₁)⁻¹ * g_n j₂ = k₁ * k₂⁻¹ := by
        calc (g_n j₁)⁻¹ * g_n j₂ = (g_n j₁)⁻¹ * (g_n j₂ * k₂) * k₂⁻¹ := by group
          _ = (g_n j₁)⁻¹ * (g_n j₁ * k₁) * k₂⁻¹ := by rw [heq]
          _ = k₁ * k₂⁻¹ := by group
      rwa [h1]
    have h01_le : ‖((g_n j₁)⁻¹ * g_n j₂).1 0 1‖ ≤ 1 := hmem 0 1
    have h01 : ((g_n j₁)⁻¹ * g_n j₂).1 0 1 =
        ((j₂.1 : ℚ_[p]) - (j₁.1 : ℚ_[p])) / (p : ℚ_[p]) ^ (2 * n) := by
      change ((g_n j₁)⁻¹.1 * (g_n j₂).1) 0 1 = _
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [g_n, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h2n : (p : ℚ_[p]) ^ (2 * n) = (p : ℚ_[p]) ^ n * (p : ℚ_[p]) ^ n := by
        rw [two_mul, pow_add]
      rw [h2n]
      field_simp [pow_ne_zero n hp0]
      ring
    rw [h01, norm_div, padic_norm_pow_p] at h01_le
    have hle : ‖(j₂.1 : ℚ_[p]) - (j₁.1 : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((2 * n : ℕ) : ℤ)) :=
      (div_le_one (zpow_pos hp_pos _)).mp h01_le
    exact hne (Fin.ext ((padic_norm_sub_nat_le_pow_iff p (2 * n) j₁.1 j₂.1 j₁.2 j₂.2).mp hle))
  have hC_meas_eq : ∀ j, μ (C j) = μ (K₀ p : Set (G p)) := by
    intro j
    have himg : C j = (fun x => (g_n j)⁻¹ * x) ⁻¹' (K₀ p : Set (G p)) := by
      ext x
      simp only [C, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨k, hk, rfl⟩; simpa using hk
      · intro hx; exact ⟨(g_n j)⁻¹ * x, hx, mul_inv_cancel_left _ _⟩
    rw [himg]
    exact MeasureTheory.measure_preimage_mul μ (g_n j)⁻¹ (K₀ p : Set (G p))
  calc ((p : ENNReal) ^ (2 * n)) * μ (K₀ p : Set (G p))
      = ∑ _j : Fin (p ^ (2 * n)), μ (K₀ p : Set (G p)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    _ = ∑ j : Fin (p ^ (2 * n)), μ (C j) := Finset.sum_congr rfl fun j _ => (hC_meas_eq j).symm
    _ = μ (⋃ j ∈ (Finset.univ : Finset (Fin (p ^ (2 * n)))), C j) := by
        rw [measure_biUnion_finset (fun i _ j _ hij => hC_disj hij) (fun j _ => hC_meas j)]
    _ ≤ μ (Dset p n) := measure_mono (Set.iUnion₂_subset fun j _ => hC_sub j)

/-- Elementary 3-term recurrence obstruction: no solution of the `SL₂(ℚ_p)` spherical
recurrence with `d 0 = 1` tends to `0`. -/
lemma spherical_recurrence_not_tendsto_zero (d : ℕ → ℂ) (μ₀ : ℂ)
    (hd0 : d 0 = 1)
    (hμ : (p : ℂ) * μ₀ = ((p : ℂ) + 1) * d 1 - ((p : ℂ) - 1))
    (hrec : ∀ n : ℕ, d (n + 2) + d n = μ₀ * d (n + 1))
    (htend : Filter.Tendsto d Filter.atTop (nhds 0)) : False := by
  let W : ℕ → ℂ := fun n => d (n + 1) ^ 2 - μ₀ * d n * d (n + 1) + d n ^ 2
  have hW_const : ∀ n : ℕ, W n = W 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      have h := hrec k
      dsimp only [W]
      linear_combination (d (k + 2) - d k) * h
  have hW_tend : Filter.Tendsto W Filter.atTop (nhds 0) := by
    have ht1 : Filter.Tendsto (fun n => d (n + 1)) Filter.atTop (nhds 0) :=
      htend.comp (Filter.tendsto_add_atTop_nat 1)
    have h0 : ((0 : ℂ) ^ 2 - μ₀ * 0 * 0 + (0 : ℂ) ^ 2) = 0 := by ring
    rw [← h0]
    exact (((ht1.pow 2).sub ((tendsto_const_nhds.mul htend).mul ht1)).add (htend.pow 2))
  have hW0 : W 0 = 0 := by
    have hconst : Filter.Tendsto (fun _ : ℕ => W 0) Filter.atTop (nhds 0) :=
      hW_tend.congr hW_const
    exact tendsto_nhds_unique tendsto_const_nhds hconst
  have hfac : -((d 1 - (p : ℂ)) * (d 1 + 1)) = 0 := by
    have hW0' : d 1 ^ 2 - μ₀ * d 1 + 1 = 0 := by simpa [W, hd0] using hW0
    linear_combination (p : ℂ) * hW0' + d 1 * hμ
  have hcases : d 1 = (p : ℂ) ∨ d 1 = -1 := by
    have hmul : (d 1 - (p : ℂ)) * (d 1 + 1) = 0 := neg_eq_zero.mp hfac
    rcases mul_eq_zero.mp hmul with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; linear_combination h2
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hnorm_tend : Filter.Tendsto (fun n => ‖d n‖) Filter.atTop (nhds 0) := by
    simpa using htend.norm
  rcases hcases with hd1 | hd1
  · have hμ_val : (p : ℂ) * μ₀ = (p : ℂ) ^ 2 + 1 := by
      rw [hμ, hd1]; ring
    have hd_eq : ∀ n : ℕ, d n = (p : ℂ) ^ n := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ k ih =>
        match k with
        | 0 => simpa using hd0
        | 1 => simpa using hd1
        | m + 2 =>
          have hm0 := ih m (by omega)
          have hm1 := ih (m + 1) (by omega)
          have hstep := hrec m
          rw [hm0, hm1] at hstep
          have hmul : (p : ℂ) * d (m + 2) = (p : ℂ) * (p : ℂ) ^ (m + 2) := by
            calc (p : ℂ) * d (m + 2)
                = ((p : ℂ) * μ₀) * (p : ℂ) ^ (m + 1) - (p : ℂ) * (p : ℂ) ^ m := by
                  linear_combination (p : ℂ) * hstep
              _ = ((p : ℂ) ^ 2 + 1) * (p : ℂ) ^ (m + 1) - (p : ℂ) * (p : ℂ) ^ m := by
                  rw [hμ_val]
              _ = (p : ℂ) * (p : ℂ) ^ (m + 2) := by ring
          exact mul_left_cancel₀ hp_ne hmul
    have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ ‖d n‖ := by
      intro n
      rw [hd_eq n, norm_pow, Complex.norm_natCast]
      exact one_le_pow₀ (padic_p_gt_one p).le
    have hlim : (1 : ℝ) ≤ 0 := ge_of_tendsto hnorm_tend (Filter.Eventually.of_forall hge1)
    linarith
  · have hμ_val : μ₀ = -2 := by
      have h1 : (p : ℂ) * μ₀ = (p : ℂ) * (-2) := by rw [hμ, hd1]; ring
      exact mul_left_cancel₀ hp_ne h1
    have hd_eq : ∀ n : ℕ, d n = (-1 : ℂ) ^ n := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ k ih =>
        match k with
        | 0 => simpa using hd0
        | 1 => simpa using hd1
        | m + 2 =>
          have hm0 := ih m (by omega)
          have hm1 := ih (m + 1) (by omega)
          have hstep := hrec m
          rw [hm0, hm1, hμ_val] at hstep
          linear_combination hstep
    have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ ‖d n‖ := by
      intro n
      rw [hd_eq n, norm_pow, norm_neg, norm_one, one_pow]
    have hlim : (1 : ℝ) ≤ 0 := ge_of_tendsto hnorm_tend (Filter.Eventually.of_forall hge1)
    linarith

/-- Every smooth admissible discrete series representation of `SL₂(ℚ_p)` has no nonzero
`K₀`-fixed vectors. -/
lemma fixedBy_K₀_eq_bot_of_isDiscreteSeries (X : CRep (G p))
    (hsm : IsSmooth X.ρ) (hadm : IsAdmissible X.ρ) (hds : IsDiscreteSeries p X) :
    fixedBy X.ρ (K₀ p) = ⊥ := by
  by_contra hne
  have : FiniteDimensional ℂ (fixedBy X.ρ (K₀ p)) :=
    hadm (K₀ p) (isOpen_K₀ p) (isCompact_K₀ p)
  have : Nontrivial (fixedBy X.ρ (K₀ p)) := by
    rw [Submodule.nontrivial_iff_ne_bot]
    exact hne
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (heckeOp p X)
  obtain ⟨v, hv_eig⟩ := hlam.exists_hasEigenvector
  have hv_ne : v ≠ 0 := hv_eig.2
  have hv_apply : heckeOp p X v = lam • v := hv_eig.apply_eq_smul
  -- Build a linear functional `ℓ₀` on `fixedBy X.ρ (K₀ p)` with `ℓ₀ v = 1`.
  let b := Module.Basis.ofVectorSpace ℂ (fixedBy X.ρ (K₀ p))
  have hrepr_ne : b.repr v ≠ 0 := by
    intro h0
    exact hv_ne (b.repr.injective (by simpa using h0))
  obtain ⟨idx, hidx⟩ : ∃ idx, b.repr v idx ≠ 0 := by
    by_contra h
    push Not at h
    exact hrepr_ne (Finsupp.ext h)
  let ℓ₀ : Module.Dual ℂ (fixedBy X.ρ (K₀ p)) := (b.repr v idx)⁻¹ • b.coord idx
  have hℓ₀_v : ℓ₀ v = 1 := by
    change (b.repr v idx)⁻¹ * (b.repr v idx) = 1
    exact inv_mul_cancel₀ hidx
  let avgToFixed : X.V →ₗ[ℂ] fixedBy X.ρ (K₀ p) :=
    { toFun := fun w => ⟨avg X.ρ hsm (K₀ p) (isCompact_K₀ p) w,
        avg_mem_fixedBy X.ρ hsm (K₀ p) (isCompact_K₀ p) w⟩
      map_add' := fun w₁ w₂ => by ext; exact map_add _ w₁ w₂
      map_smul' := fun c w => by ext; exact map_smul _ c w }
  let ℓ : Module.Dual ℂ X.V := ℓ₀.comp avgToFixed
  have hℓ_v : ℓ v.1 = 1 := by
    have hfix : avgToFixed v.1 = v := by
      ext; exact avg_eq_self_of_mem_fixedBy X.ρ hsm (K₀ p) (isCompact_K₀ p) v.2
    change ℓ₀ (avgToFixed v.1) = 1
    rw [hfix, hℓ₀_v]
  have hℓ_K₀ : ∀ k ∈ K₀ p, ∀ w : X.V, ℓ (X.ρ k w) = ℓ w := by
    intro k hk w
    change ℓ₀ (avgToFixed (X.ρ k w)) = ℓ₀ (avgToFixed w)
    congr 1
    ext
    exact avg_apply_rho_of_mem X.ρ hsm (K₀ p) (isCompact_K₀ p) hk w
  have hℓ_open : IsOpen {g : G p | ℓ ∘ₗ X.ρ g = ℓ} := by
    rw [isOpen_iff_mem_nhds]
    intro g hg
    have hopen : IsOpen ((fun x => x * g) '' (K₀ p : Set (G p))) :=
      (Homeomorph.mulRight g).isOpenMap _ (isOpen_K₀ p)
    have hmem : g ∈ (fun x => x * g) '' (K₀ p : Set (G p)) := ⟨1, (K₀ p).one_mem, one_mul g⟩
    refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
    rintro _ ⟨k, hk, rfl⟩
    ext w
    change ℓ (X.ρ (k * g) w) = ℓ w
    rw [map_mul, Module.End.mul_apply, hℓ_K₀ k hk]
    exact LinearMap.congr_fun hg w
  obtain ⟨_, μ, hμ_haar, hL2⟩ := hds
  have : μ.IsHaarMeasure := hμ_haar
  let φ : G p → ℂ := fun g => ℓ (X.ρ g v.1)
  have hφ_memLp : MemLp φ 2 μ := hL2 v.1 ℓ hℓ_open
  have hφ_bi : ∀ k₁ ∈ K₀ p, ∀ k₂ ∈ K₀ p, ∀ g : G p, φ (k₁ * g * k₂) = φ g := by
    intro k₁ hk₁ k₂ hk₂ g
    change ℓ (X.ρ (k₁ * g * k₂) v.1) = ℓ (X.ρ g v.1)
    rw [map_mul, Module.End.mul_apply, v.2 k₂ hk₂, map_mul, Module.End.mul_apply, hℓ_K₀ k₁ hk₁]
  let c : ℕ → ℂ := fun n => φ (aMat p n)
  have hc0 : c 0 = 1 := by
    change ℓ (X.ρ (aMat p 0) v.1) = 1
    rw [aMat_zero, map_one, Module.End.one_apply, hℓ_v]
  have hφ_on_Dset : ∀ n : ℕ, ∀ g ∈ Dset p n, φ g = c n := by
    intro n g hg
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := (cartan_K₀ p g n).mp hg
    exact hφ_bi k₁ hk₁ k₂ hk₂ (aMat p n)
  -- Hecke eigenvalue equation: `lam * c n = ∑ i, φ (aMat p n * rep1 p i)`.
  have hhecke_eval : ∀ n : ℕ, lam * c n = ∑ i : Idx1 p, φ (aMat p n * rep1 p i) := by
    intro n
    have heig : (heckeOp p X v).1 = lam • v.1 := congrArg Subtype.val hv_apply
    calc lam * c n = ℓ (X.ρ (aMat p n) (lam • v.1)) := by
          rw [map_smul, map_smul, smul_eq_mul]
      _ = ℓ (X.ρ (aMat p n) (∑ i : Idx1 p, X.ρ (rep1 p i) v.1)) := by rw [← heig]; rfl
      _ = ∑ i : Idx1 p, ℓ (X.ρ (aMat p n) (X.ρ (rep1 p i) v.1)) := by rw [map_sum, map_sum]
      _ = ∑ i : Idx1 p, φ (aMat p n * rep1 p i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          change ℓ (X.ρ (aMat p n) (X.ρ (rep1 p i) v.1)) = ℓ (X.ρ (aMat p n * rep1 p i) v.1)
          rw [map_mul, Module.End.mul_apply]
  have hlam_c1 : lam = (p : ℂ) * ((p : ℂ) + 1) * c 1 := by
    have h0 := hhecke_eval 0
    rw [hc0, mul_one] at h0
    simp only [Nat.cast_zero, aMat_zero, one_mul] at h0
    have hterm : ∀ i : Idx1 p, φ (rep1 p i) = c 1 := fun i =>
      hφ_on_Dset 1 (rep1 p i) (by simpa [Dset] using rep1_maxNorm p i)
    rw [h0]
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Idx1 p) : ℂ) = (p : ℂ) * ((p : ℂ) + 1) := by
      have hp1 : 1 ≤ p := hp.out.pos
      have hnat : Fintype.card (Idx1 p) = p * (p + 1) := by
        simp only [Idx1, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
        have : p ^ 2 + (p - 1 + 1) = p * (p + 1) := by
          rw [Nat.sub_add_cancel hp1]; ring
        omega
      exact_mod_cast hnat
    rw [hcard]
  have hc_rec : ∀ n : ℕ, 1 ≤ n →
      lam * c n = (p : ℂ) ^ 2 * c (n + 1) + ((p : ℂ) - 1) * c n + c (n - 1) := by
    intro n hn
    rw [hhecke_eval n]
    obtain ⟨hA, hB, hC⟩ := aMat_mul_rep1_maxNorm p n hn
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have sA : ∑ j : Fin (p ^ 2), φ (aMat p n * rep1 p (Sum.inl j)) =
        (p : ℂ) ^ 2 * c (n + 1) := by
      have h1 : ∀ j : Fin (p ^ 2), φ (aMat p n * rep1 p (Sum.inl j)) = c (n + 1) := fun j =>
        hφ_on_Dset (n + 1) _ (hA j)
      simp [h1]
    have sB : ∑ j : Fin (p - 1), φ (aMat p n * rep1 p (Sum.inr (Sum.inl j))) =
        ((p : ℂ) - 1) * c n := by
      have h1 : ∀ j : Fin (p - 1), φ (aMat p n * rep1 p (Sum.inr (Sum.inl j))) = c n := fun j =>
        hφ_on_Dset n _ (hB j)
      have hp1 : 1 ≤ p := hp.out.pos
      simp [h1, Nat.cast_sub hp1]
    have sC : ∑ u : Unit, φ (aMat p n * rep1 p (Sum.inr (Sum.inr u))) = c (n - 1) := by
      simp [hφ_on_Dset (n - 1) _ hC]
    rw [sA, sB, sC]
    ring
  -- Deduce `d n = p^n * c n → 0` from `MemLp φ 2 μ`.
  let d : ℕ → ℂ := fun n => (p : ℂ) ^ n * c n
  have hd_tend : Filter.Tendsto d Filter.atTop (nhds 0) := by
    have hlt : eLpNorm φ 2 μ < ⊤ := hφ_memLp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hlt
    simp only [ENNReal.toReal_ofNat] at hlt
    have hint_lt : (∫⁻ g, ‖φ g‖ₑ ^ (2 : ℝ) ∂μ) < ⊤ := by
      by_contra htop
      push Not at htop
      have htop_eq : (∫⁻ g, ‖φ g‖ₑ ^ (2 : ℝ) ∂μ) = ⊤ := top_le_iff.mp htop
      rw [htop_eq] at hlt
      simp [ENNReal.top_rpow_of_pos] at hlt
    have hK₀_pos : 0 < μ (K₀ p : Set (G p)) :=
      (isOpen_K₀ p).measure_pos μ ⟨1, (K₀ p).one_mem⟩
    have hK₀_lt : μ (K₀ p : Set (G p)) < ⊤ := (isCompact_K₀ p).measure_lt_top
    have hK₀_toReal_pos : 0 < (μ (K₀ p : Set (G p))).toReal :=
      ENNReal.toReal_pos hK₀_pos.ne' hK₀_lt.ne
    have hsum_bound : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, ‖d n‖ ^ 2 ≤
          (∫⁻ g, ‖φ g‖ₑ ^ (2 : ℝ) ∂μ).toReal / (μ (K₀ p : Set (G p))).toReal := by
      intro N
      have hle_enn :
          (∑ n ∈ Finset.range N, ‖d n‖ₑ ^ (2 : ℝ)) * μ (K₀ p : Set (G p)) ≤
            ∫⁻ g, ‖φ g‖ₑ ^ (2 : ℝ) ∂μ := by
        rw [Finset.sum_mul]
        calc ∑ n ∈ Finset.range N, ‖d n‖ₑ ^ (2 : ℝ) * μ (K₀ p : Set (G p))
            ≤ ∑ n ∈ Finset.range N, ‖c n‖ₑ ^ (2 : ℝ) * μ (Dset p n) := by
              refine Finset.sum_le_sum fun n _ => ?_
              have hd_en : ‖d n‖ₑ ^ (2 : ℝ) = ‖c n‖ₑ ^ (2 : ℝ) * ((p : ENNReal) ^ (2 * n)) := by
                have h2 : ‖d n‖ₑ = ((p : ENNReal) ^ n) * ‖c n‖ₑ := by
                  rw [enorm_eq_nnnorm, enorm_eq_nnnorm]
                  simp [d, nnnorm_mul, nnnorm_pow]
                rw [h2, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
                congr 1
                rw [ENNReal.rpow_two, ← pow_mul, mul_comm n 2]
              rw [hd_en, mul_assoc]
              gcongr
              exact haar_Dset_ge p μ n
          _ = ∑ n ∈ Finset.range N, ∫⁻ g in Dset p n, ‖φ g‖ₑ ^ (2 : ℝ) ∂μ := by
              refine Finset.sum_congr rfl fun n _ => ?_
              have hcongr : Set.EqOn (fun g => ‖φ g‖ₑ ^ (2 : ℝ)) (fun _ => ‖c n‖ₑ ^ (2 : ℝ))
                  (Dset p n) := fun g hg => by dsimp only; rw [hφ_on_Dset n g hg]
              rw [setLIntegral_congr_fun (measurableSet_Dset p n) hcongr, setLIntegral_const]
          _ = ∫⁻ g in ⋃ n ∈ Finset.range N, Dset p n, ‖φ g‖ₑ ^ (2 : ℝ) ∂μ := by
              rw [lintegral_biUnion_finset (fun i _ j _ hij => pairwiseDisjoint_Dset p hij)
                (fun n _ => measurableSet_Dset p n)]
          _ ≤ ∫⁻ g, ‖φ g‖ₑ ^ (2 : ℝ) ∂μ := setLIntegral_le_lintegral _ _
      have htoReal : (∑ n ∈ Finset.range N, ‖d n‖ ^ 2) * (μ (K₀ p : Set (G p))).toReal ≤
          (∫⁻ g, ‖φ g‖ₑ ^ (2 : ℝ) ∂μ).toReal := by
        have h1 := ENNReal.toReal_mono hint_lt.ne hle_enn
        rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun n _ =>
          ENNReal.rpow_ne_top_of_nonneg (by norm_num) enorm_ne_top)] at h1
        refine le_trans ?_ h1
        apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
        apply le_of_eq
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← ENNReal.toReal_rpow, enorm_eq_nnnorm, ENNReal.coe_toReal, coe_nnnorm, Real.rpow_two]
      exact (le_div_iff₀ hK₀_toReal_pos).mpr htoReal
    have hsumm : Summable (fun n => ‖d n‖ ^ 2) :=
      summable_of_sum_range_le (fun n => sq_nonneg _) hsum_bound
    have ht_sq : Filter.Tendsto (fun n => ‖d n‖ ^ 2) Filter.atTop (nhds 0) :=
      hsumm.tendsto_atTop_zero
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht_sqrt : Filter.Tendsto (fun n => Real.sqrt (‖d n‖ ^ 2)) Filter.atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp ht_sq
    simpa [Real.sqrt_sq (norm_nonneg _)] using ht_sqrt
  -- Apply the algebraic obstruction.
  have hd0 : d 0 = 1 := by simpa [d] using hc0
  have hd1_lam : lam = ((p : ℂ) + 1) * d 1 := by
    rw [hlam_c1]; dsimp [d]; ring
  let μ₀ : ℂ := (((p : ℂ) + 1) * d 1 - ((p : ℂ) - 1)) / (p : ℂ)
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hμ₀ : (p : ℂ) * μ₀ = ((p : ℂ) + 1) * d 1 - ((p : ℂ) - 1) :=
    mul_div_cancel₀ _ hp_ne
  have hd_rec : ∀ n : ℕ, d (n + 2) + d n = μ₀ * d (n + 1) := by
    intro n
    have hrec1 := hc_rec (n + 1) (Nat.succ_pos n)
    simp only [Nat.add_sub_cancel] at hrec1
    have hmul : (p : ℂ) * (d (n + 2) + d n) = (p : ℂ) * (μ₀ * d (n + 1)) := by
      calc (p : ℂ) * (d (n + 2) + d n)
          = (p : ℂ) ^ (n + 1) * ((p : ℂ) ^ 2 * c (n + 2) + c n) := by
            dsimp [d]; ring
        _ = (p : ℂ) ^ (n + 1) * (lam * c (n + 1) - ((p : ℂ) - 1) * c (n + 1)) := by
            linear_combination (p : ℂ) ^ (n + 1) * (-hrec1)
        _ = (lam - ((p : ℂ) - 1)) * d (n + 1) := by dsimp [d]; ring
        _ = ((p : ℂ) * μ₀) * d (n + 1) := by rw [hμ₀, ← hd1_lam]
        _ = (p : ℂ) * (μ₀ * d (n + 1)) := by ring
    exact mul_left_cancel₀ hp_ne hmul
  exact spherical_recurrence_not_tendsto_zero p d μ₀ hd0 hμ₀ hd_rec hd_tend

/-- Every smooth admissible discrete series representation also has no nonzero `K₁`-fixed vectors
(obtained by twisting by the outer automorphism `α`). -/
lemma fixedBy_K₁_eq_bot_of_isDiscreteSeries (X : CRep (G p))
    (hsm : IsSmooth X.ρ) (hadm : IsAdmissible X.ρ) (hds : IsDiscreteSeries p X) :
    fixedBy X.ρ (K₁ p) = ⊥ := by
  let X' : CRep (G p) :=
    { V := X.V
      instACG := X.instACG
      instMod := X.instMod
      ρ := X.ρ.comp (α p).toMonoidHom }
  have hsm' : IsSmooth X'.ρ := fun v => (hsm v).preimage (αHomeo p).continuous
  have hadm' : IsAdmissible X'.ρ := by
    intro K hKo hKc
    have hK_img_o : IsOpen ((K.map (α p).toMonoidHom : Subgroup (G p)) : Set (G p)) := by
      change IsOpen ((αHomeo p) '' (K : Set (G p)))
      exact (αHomeo p).isOpenMap _ hKo
    have hK_img_c : IsCompact ((K.map (α p).toMonoidHom : Subgroup (G p)) : Set (G p)) := by
      change IsCompact ((αHomeo p) '' (K : Set (G p)))
      exact hKc.image (αHomeo p).continuous
    have heq : fixedBy X'.ρ K = fixedBy X.ρ (K.map (α p).toMonoidHom) := by
      ext v
      simp only [fixedBy, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_ofPred_eq, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
      constructor
      · rintro hv _ ⟨k, hk, rfl⟩; exact hv k hk
      · intro hv k hk; exact hv (α p k) ⟨k, hk, rfl⟩
    rw [heq]
    exact hadm _ hK_img_o hK_img_c
  have hds' : IsDiscreteSeries p X' := by
    obtain ⟨⟨hnt, hirr⟩, μ, hμ_haar, hL2⟩ := hds
    have : μ.IsHaarMeasure := hμ_haar
    have htend_coc : Filter.Tendsto (αHomeo p).symm (Filter.cocompact (G p))
        (Filter.cocompact (G p)) := by
      rw [(Filter.hasBasis_cocompact (X := G p)).tendsto_iff (Filter.hasBasis_cocompact (X := G p))]
      intro s hs
      refine ⟨(αHomeo p) '' s, hs.image (αHomeo p).continuous, ?_⟩
      intro x hx hmem
      exact hx ⟨(αHomeo p).symm x, hmem, (αHomeo p).apply_symm_apply x⟩
    refine ⟨⟨hnt, fun W hW => hirr W fun g w hw => ?_⟩,
      Measure.map (αHomeo p).symm μ, ?_, ?_⟩
    · have := hW ((α p).symm g) w hw
      simpa [X'] using this
    · exact Measure.isHaarMeasure_map μ (α p).symm.toMonoidHom
        (αHomeo p).symm.continuous (αHomeo p).symm.surjective htend_coc
    · intro v ℓ hopen
      have hopen' : IsOpen {g : G p | ℓ ∘ₗ X.ρ g = ℓ} := by
        have heq : {g : G p | ℓ ∘ₗ X.ρ g = ℓ} =
            (αHomeo p).symm ⁻¹' {g : G p | ℓ ∘ₗ X'.ρ g = ℓ} := by
          ext g; simp [X', αHomeo]
        rw [heq]
        exact hopen.preimage (αHomeo p).symm.continuous
      have hmem := hL2 v ℓ hopen'
      have hmeas : AEMeasurable (αHomeo p).symm μ :=
        (αHomeo p).symm.continuous.measurable.aemeasurable
      have hcomp : ((fun g : G p => ℓ (X'.ρ g v)) ∘ (αHomeo p).symm) =
          (fun g : G p => ℓ (X.ρ g v)) := by
        ext g; simp [X', αHomeo]
      have hstr : AEStronglyMeasurable (fun g : G p => ℓ (X'.ρ g v))
          (Measure.map (αHomeo p).symm μ) := by
        have hcont : Continuous (fun g : G p => ℓ (X'.ρ g v)) := by
          refine continuous_iff_continuousAt.mpr fun g => ?_
          have hst : IsOpen ((fun x => g * x) '' (stab X'.ρ v : Set (G p))) :=
            (Homeomorph.mulLeft g).isOpenMap _ (isOpen_stab hsm' v)
          have hmem_g : g ∈ (fun x => g * x) '' (stab X'.ρ v : Set (G p)) :=
            ⟨1, (stab X'.ρ v).one_mem, mul_one g⟩
          refine ContinuousAt.congr (f := fun _ => ℓ (X'.ρ g v)) continuousAt_const ?_
          refine Filter.mem_of_superset (hst.mem_nhds hmem_g) ?_
          rintro _ ⟨k, hk, rfl⟩
          change ℓ (X'.ρ g v) = ℓ (X'.ρ (g * k) v)
          rw [map_mul, Module.End.mul_apply, hk]
        exact hcont.aestronglyMeasurable
      rw [memLp_map_measure_iff hstr hmeas, hcomp]
      exact hmem
  have hbot := fixedBy_K₀_eq_bot_of_isDiscreteSeries p X' hsm' hadm' hds'
  have heq : fixedBy X'.ρ (K₀ p) = fixedBy X.ρ (K₁ p) := by
    ext v
    simp only [fixedBy, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, K₁, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro hv _ ⟨k, hk, rfl⟩; exact hv k hk
    · intro hv k hk; exact hv (α p k) ⟨k, hk, rfl⟩
  rwa [heq] at hbot

lemma psi_eq_zero_of_isDiscreteSeries (X : RepG p) (hds : IsDiscreteSeries p X.1) :
    psi p (cls p X) = 0 := by
  have h0 := fixedBy_K₀_eq_bot_of_isDiscreteSeries p X.1 X.2.1 X.2.2.1 hds
  have h1 := fixedBy_K₁_eq_bot_of_isDiscreteSeries p X.1 X.2.1 X.2.2.1 hds
  rw [psi_cls, h0, h1]
  simp

end ClaimB

section ClaimC

variable (p : ℕ) [hp : Fact p.Prime]

/-- Unramified quadratic character twisted by `δ_B^(1/2)`:
`δχ p a = ‖a‖_p * (-1)^{v_p(a)} = (-p⁻¹)^{v_p(a)}`. -/
noncomputable def δχ (a : ℚ_[p]ˣ) : ℂ :=
  (-(p : ℂ)⁻¹) ^ (Padic.valuation (a : ℚ_[p]))

lemma neg_inv_p_ne_zero : (-(p : ℂ)⁻¹) ≠ 0 := by
  exact neg_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero))

lemma δχ_one : δχ p 1 = 1 := by
  simp [δχ, Padic.valuation_one]

lemma δχ_mul (a b : ℚ_[p]ˣ) : δχ p (a * b) = δχ p a * δχ p b := by
  simp only [δχ, Units.val_mul]
  rw [Padic.valuation_mul a.ne_zero b.ne_zero, zpow_add₀ (neg_inv_p_ne_zero p)]

lemma δχ_eq_one_of_norm_eq_one (a : ℚ_[p]ˣ) (h : ‖(a : ℚ_[p])‖ = 1) : δχ p a = 1 := by
  have hv : Padic.valuation (a : ℚ_[p]) = 0 := by
    have h1 := Padic.norm_eq_zpow_neg_valuation a.ne_zero
    rw [h] at h1
    have h2 : (p : ℝ) ^ (0 : ℤ) = (p : ℝ) ^ (-(a : ℚ_[p]).valuation) := by
      rw [zpow_zero]; exact h1
    have h3 : (0 : ℤ) = -(a : ℚ_[p]).valuation :=
      StrictMono.injective (zpow_right_strictMono₀ (padic_p_gt_one p)) h2
    omega
  simp [δχ, hv]

lemma δχ_p : δχ p (Units.mk0 (p : ℚ_[p]) (padic_p_ne_zero p)) = -(p : ℂ)⁻¹ := by
  simp [δχ]

lemma δχ_zpow_p (k : ℤ) :
    δχ p (Units.mk0 ((p : ℚ_[p]) ^ k) (zpow_ne_zero k (padic_p_ne_zero p))) =
      (-(p : ℂ)⁻¹) ^ k := by
  have hv : Padic.valuation ((p : ℚ_[p]) ^ k) = k := by
    have h1 := Padic.norm_eq_zpow_neg_valuation (zpow_ne_zero k (padic_p_ne_zero p))
    rw [padic_norm_zpow_p] at h1
    have h2 : -k = -((p : ℚ_[p]) ^ k).valuation :=
      StrictMono.injective (zpow_right_strictMono₀ (padic_p_gt_one p)) h1
    omega
  simp [δχ, hv]

/-- Ambient normalized principal series `Vind p = ind_B^G χ`. -/
def IsInVind (f : G p → ℂ) : Prop :=
  (∀ (a : ℚ_[p]ˣ) (y : ℚ_[p]) (x : G p), f (upper p a y * x) = δχ p a * f x) ∧
    ∃ K : Subgroup (G p), IsOpen (K : Set (G p)) ∧ ∀ x : G p, ∀ k ∈ K, f (x * k) = f x

def Vind : Submodule ℂ (G p → ℂ) where
  carrier := {f | IsInVind p f}
  zero_mem' := by
    refine ⟨fun a y x => by simp, ⊤, isOpen_univ, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f₁ f₂ ⟨hb₁, K₁, hK₁o, hK₁⟩ ⟨hb₂, K₂, hK₂o, hK₂⟩
    refine ⟨fun a y x => ?_, K₁ ⊓ K₂, hK₁o.inter hK₂o, fun x k hk => ?_⟩
    · simp [hb₁, hb₂, mul_add]
    · simp [hK₁ x k hk.1, hK₂ x k hk.2]
  smul_mem' := by
    rintro c f ⟨hb, K, hKo, hK⟩
    refine ⟨fun a y x => ?_, K, hKo, fun x k hk => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hb]; ring
    · simp [hK x k hk]

/-- Right-translation action of `SL₂(ℚ_p)` on `Vind p`. -/
noncomputable def ρInd : Representation ℂ (G p) (Vind p) where
  toFun g :=
    { toFun := fun f => ⟨fun x => f.1 (x * g), by
        obtain ⟨hb, K, hKo, hK⟩ := f.2
        refine ⟨fun a y x => by dsimp only; rw [mul_assoc, hb],
          K.map (MulAut.conj g).toMonoidHom, ?_, ?_⟩
        · have heq : (K.map (MulAut.conj g).toMonoidHom : Set (G p)) =
              (fun x => g⁻¹ * x * g) ⁻¹' (K : Set (G p)) := by
            ext x
            simp only [SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
              MulAut.conj_apply, Set.mem_preimage]
            constructor
            · rintro ⟨k, hk, rfl⟩; simpa [mul_assoc] using hk
            · intro hx; exact ⟨g⁻¹ * x * g, hx, by group⟩
          rw [heq]
          exact hKo.preimage ((continuous_const.mul continuous_id).mul continuous_const)
        · rintro x _ ⟨k, hk, rfl⟩
          change f.1 (x * (g * k * g⁻¹) * g) = f.1 (x * g)
          have hmul : x * (g * k * g⁻¹) * g = (x * g) * k := by group
          rw [hmul, hK (x * g) k hk]⟩
      map_add' := fun f₁ f₂ => by ext x; rfl
      map_smul' := fun c f => by ext x; rfl }
  map_one' := by
    ext f x
    change f.1 (x * 1) = f.1 x
    rw [mul_one]
  map_mul' g₁ g₂ := by
    ext f x
    change f.1 (x * (g₁ * g₂)) = f.1 ((x * g₁) * g₂)
    rw [mul_assoc]

lemma isSmooth_ρInd : IsSmooth (ρInd p) := by
  intro f
  obtain ⟨_, K, hKo, hK⟩ := f.2
  rw [isOpen_iff_mem_nhds]
  intro g hg
  have hopen : IsOpen ((fun x => g * x) '' (K : Set (G p))) :=
    (Homeomorph.mulLeft g).isOpenMap _ hKo
  have hmem : g ∈ (fun x => g * x) '' (K : Set (G p)) := ⟨1, K.one_mem, mul_one g⟩
  refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
  rintro _ ⟨k, hk, rfl⟩
  change ρInd p (g * k) f = f
  ext x
  change f.1 (x * (g * k)) = f.1 x
  rw [← mul_assoc, hK (x * g) k hk]
  exact congrFun (congrArg Subtype.val hg) x

lemma isAdmissible_ρInd : IsAdmissible (ρInd p) := by
  intro K hKo _hKc
  let : CompactSpace (K₀ p) := isCompact_iff_compactSpace.mp (isCompact_K₀ p)
  let U : Subgroup (K₀ p) := K.subgroupOf (K₀ p)
  have hUo : IsOpen (U : Set (K₀ p)) := hKo.preimage continuous_subtype_val
  have : Finite (K₀ p ⧸ U) := finite_quotient_of_isOpen U hUo
  let res : fixedBy (ρInd p) K →ₗ[ℂ] ((K₀ p ⧸ U) → ℂ) :=
    { toFun := fun f q => Quotient.liftOn' q (fun k : K₀ p => f.1.1 k.1) (by
        intro k₁ k₂ hrel
        have hmemU : k₁⁻¹ * k₂ ∈ U := QuotientGroup.leftRel_apply.mp hrel
        have hmem : (k₁⁻¹ * k₂).1 ∈ K := hmemU
        have hfix := congrFun (congrArg Subtype.val (f.2 (k₁⁻¹ * k₂).1 hmem)) k₁.1
        change f.1.1 (k₁.1 * (k₁⁻¹ * k₂).1) = f.1.1 k₁.1 at hfix
        have hmul : k₁.1 * (k₁⁻¹ * k₂).1 = k₂.1 := by simp
        rw [hmul] at hfix
        exact hfix.symm)
      map_add' := fun f₁ f₂ => by
        ext q
        induction q using QuotientGroup.induction_on with
        | H k => rfl
      map_smul' := fun c f => by
        ext q
        induction q using QuotientGroup.induction_on with
        | H k => rfl }
  have hres_inj : Function.Injective res := by
    intro f₁ f₂ heq
    ext g
    obtain ⟨r, b, k, hk, rfl⟩ := iwasawa_K₀ p g
    have hk_eq : f₁.1.1 k = f₂.1.1 k := by
      have hq := congrFun heq ((⟨k, hk⟩ : K₀ p) : K₀ p ⧸ U)
      exact hq
    change f₁.1.1 (upper p _ b * k) = f₂.1.1 (upper p _ b * k)
    rw [f₁.1.2.1, f₂.1.2.1, hk_eq]
  exact FiniteDimensional.of_injective res hres_inj

/-- Explicit `K₀`-spherical vector `f₀ ∈ Vind p`. -/
noncomputable def m₀ (x : G p) : ℤ :=
  -(if ‖x.1 1 1‖ ≤ ‖x.1 1 0‖ then (x.1 1 0).valuation else (x.1 1 1).valuation)

noncomputable def f₀Fun (x : G p) : ℂ :=
  (-(p : ℂ)⁻¹) ^ (m₀ p x)

lemma f₀Fun_upper_mul (a : ℚ_[p]ˣ) (y : ℚ_[p]) (x : G p) :
    f₀Fun p (upper p a y * x) = δχ p a * f₀Fun p x := by
  have ha_ne : ((a⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ≠ 0 := a⁻¹.ne_zero
  have ha_pos : (0 : ℝ) < ‖((a⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ := norm_pos_iff.mpr ha_ne
  have hrow0 : (upper p a y * x).1 1 0 = ((a⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * x.1 1 0 := by
    change ((upper p a y).1 * x.1) 1 0 = _
    simp [mat2_mul, upper]
  have hrow1 : (upper p a y * x).1 1 1 = ((a⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * x.1 1 1 := by
    change ((upper p a y).1 * x.1) 1 1 = _
    simp [mat2_mul, upper]
  have hval_inv : (((a⁻¹ : ℚ_[p]ˣ) : ℚ_[p])).valuation = -(a : ℚ_[p]).valuation := by
    have hmul : (((a⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * (a : ℚ_[p])).valuation = 0 := by
      have : ((a⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * (a : ℚ_[p]) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [this, Padic.valuation_one]
    rw [Padic.valuation_mul ha_ne a.ne_zero] at hmul
    omega
  have hdet : x.1 0 0 * x.1 1 1 - x.1 0 1 * x.1 1 0 = 1 := by
    have h := x.2; rwa [Matrix.det_fin_two] at h
  have hcond : (‖(upper p a y * x).1 1 1‖ ≤ ‖(upper p a y * x).1 1 0‖) ↔
      (‖x.1 1 1‖ ≤ ‖x.1 1 0‖) := by
    rw [hrow0, hrow1, norm_mul, norm_mul, mul_le_mul_iff_right₀ ha_pos]
  have hm : m₀ p (upper p a y * x) = (a : ℚ_[p]).valuation + m₀ p x := by
    unfold m₀
    by_cases hle : ‖x.1 1 1‖ ≤ ‖x.1 1 0‖
    · have hx10 : x.1 1 0 ≠ 0 := by
        intro h0
        have hx11 : x.1 1 1 = 0 := by
          rw [h0, norm_zero] at hle; exact norm_le_zero_iff.mp hle
        rw [h0, hx11] at hdet; norm_num at hdet
      rw [if_pos (hcond.mpr hle), if_pos hle, hrow0,
        Padic.valuation_mul ha_ne hx10, hval_inv]
      ring
    · have hx11 : x.1 1 1 ≠ 0 := by
        push Not at hle
        exact norm_pos_iff.mp ((norm_nonneg _).trans_lt hle)
      rw [if_neg (mt hcond.mp hle), if_neg hle, hrow1,
        Padic.valuation_mul ha_ne hx11, hval_inv]
      ring
  simp only [f₀Fun, δχ, hm, zpow_add₀ (neg_inv_p_ne_zero p)]

lemma f₀Fun_eq_one_of_mem_K₀ {k : G p} (hk : k ∈ K₀ p) : f₀Fun p k = 1 := by
  have hdet : k.1 0 0 * k.1 1 1 - k.1 0 1 * k.1 1 0 = 1 := by
    have h := k.2; rwa [Matrix.det_fin_two] at h
  have hmax : max ‖k.1 1 1‖ ‖k.1 1 0‖ = 1 := by
    refine le_antisymm (max_le (hk 1 1) (hk 1 0)) ?_
    calc (1 : ℝ) = ‖(1 : ℚ_[p])‖ := by simp
      _ = ‖k.1 0 0 * k.1 1 1 - k.1 0 1 * k.1 1 0‖ := by rw [hdet]
      _ ≤ max ‖k.1 0 0 * k.1 1 1‖ ‖k.1 0 1 * k.1 1 0‖ := padic_norm_sub_le_max p _ _
      _ ≤ max ‖k.1 1 1‖ ‖k.1 1 0‖ := max_le
          (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hk 0 0)).trans (le_max_left _ _))
          (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hk 0 1)).trans (le_max_right _ _))
  have hm0 : m₀ p k = 0 := by
    unfold m₀
    by_cases hle : ‖k.1 1 1‖ ≤ ‖k.1 1 0‖
    · rw [if_pos hle]
      have h1 : ‖k.1 1 0‖ = 1 := by rw [max_eq_right hle] at hmax; exact hmax
      have hne : k.1 1 0 ≠ 0 := norm_pos_iff.mp (by linarith)
      have hv := Padic.norm_eq_zpow_neg_valuation hne
      rw [h1] at hv
      have h0 : (0 : ℤ) = -(k.1 1 0).valuation :=
        StrictMono.injective (zpow_right_strictMono₀ (padic_p_gt_one p)) (by rw [zpow_zero]; exact hv)
      omega
    · rw [if_neg hle]
      push Not at hle
      have h1 : ‖k.1 1 1‖ = 1 := by rw [max_eq_left hle.le] at hmax; exact hmax
      have hne : k.1 1 1 ≠ 0 := norm_pos_iff.mp (by linarith)
      have hv := Padic.norm_eq_zpow_neg_valuation hne
      rw [h1] at hv
      have h0 : (0 : ℤ) = -(k.1 1 1).valuation :=
        StrictMono.injective (zpow_right_strictMono₀ (padic_p_gt_one p)) (by rw [zpow_zero]; exact hv)
      omega
  simp [f₀Fun, hm0]

lemma f₀Fun_mul_K₀ (x : G p) {k : G p} (hk : k ∈ K₀ p) : f₀Fun p (x * k) = f₀Fun p x := by
  obtain ⟨r, b, k₀, hk₀, rfl⟩ := iwasawa_K₀ p x
  rw [mul_assoc, f₀Fun_upper_mul, f₀Fun_upper_mul,
    f₀Fun_eq_one_of_mem_K₀ p ((K₀ p).mul_mem hk₀ hk), f₀Fun_eq_one_of_mem_K₀ p hk₀]

noncomputable def f₀ : Vind p :=
  ⟨f₀Fun p, f₀Fun_upper_mul p, K₀ p, isOpen_K₀ p, fun x _ hk => f₀Fun_mul_K₀ p x hk⟩

lemma f₀_mem_fixedBy_K₀ : f₀ p ∈ fixedBy (ρInd p) (K₀ p) := by
  intro k hk
  ext x
  exact f₀Fun_mul_K₀ p x hk

lemma f₀_eval_one : (f₀ p).1 1 = 1 :=
  f₀Fun_eq_one_of_mem_K₀ p (K₀ p).one_mem

lemma fixedBy_K₀_eq_smul_f₀ {f : Vind p} (hf : f ∈ fixedBy (ρInd p) (K₀ p)) :
    f = f.1 1 • f₀ p := by
  ext x
  obtain ⟨r, b, k, hk, rfl⟩ := iwasawa_K₀ p x
  have hfk : f.1 k = f.1 1 := by
    have h := congrFun (congrArg Subtype.val (hf k hk)) 1
    simpa [ρInd] using h
  change f.1 (upper p _ b * k) = f.1 1 * f₀Fun p (upper p _ b * k)
  rw [f.2.1, hfk, f₀Fun_upper_mul, f₀Fun_eq_one_of_mem_K₀ p hk, mul_one, mul_comm]

lemma fixedBy_K₁_eq_zero_of_eval_one {f : Vind p} (hf : f ∈ fixedBy (ρInd p) (K₁ p))
    (h1 : f.1 1 = 0) : f = 0 := by
  ext x
  obtain ⟨r, b, k₀, hk₀, hax⟩ := iwasawa_K₀ p ((α p).symm x)
  have hx : x = upper p (Units.mk0 ((p : ℚ_[p]) ^ r) (zpow_ne_zero r (padic_p_ne_zero p)))
      ((p : ℚ_[p]) * b) * (α p k₀) := by
    have := congrArg (α p) hax
    rw [MulEquiv.apply_symm_apply, map_mul, α_upper] at this
    exact this
  rw [hx, f.2.1]
  have hfk : f.1 (α p k₀) = f.1 1 := by
    have h := congrFun (congrArg Subtype.val (hf (α p k₀) ⟨k₀, hk₀, rfl⟩)) 1
    simpa [ρInd] using h
  rw [hfk, h1, mul_zero]
  rfl

/-- Left coset representatives of `K₀ / I` (`p + 1` elements). -/
noncomputable def tRep (j : Fin p) : K₀ p :=
  ⟨⟨!![1, (j.1 : ℚ_[p]); 0, 1], by simp [Matrix.det_fin_two_of]⟩, by
    intro r c; fin_cases r <;> fin_cases c <;> simp [padic_norm_nat_le_one]⟩

noncomputable def w₀K₀ : K₀ p := ⟨w₀ p, w₀_mem_K₀ p⟩

noncomputable def cosetsK₀IFun : Option (Fin p) → K₀ p
  | none => w₀K₀ p
  | some j => tRep p j

lemma tRep_eq_upper (j : Fin p) : (tRep p j).1 = upper p 1 (j.1 : ℚ_[p]) := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [tRep, upper]

lemma tRep_inj : Function.Injective (tRep p) := by
  intro j₁ j₂ h
  have h01 : ((j₁.1 : ℚ_[p]) : ℚ_[p]) = (j₂.1 : ℚ_[p]) := by
    have := congrArg (fun k : K₀ p => k.1.1 0 1) h
    simpa [tRep] using this
  have hnat : j₁.1 = j₂.1 := Nat.cast_injective h01
  exact Fin.ext hnat

lemma w₀K₀_ne_tRep (j : Fin p) : w₀K₀ p ≠ tRep p j := by
  intro h
  have h00 := congrArg (fun k : K₀ p => k.1.1 0 0) h
  simp [tRep, w₀K₀, w₀] at h00

lemma cosetsK₀IFun_inj : Function.Injective (cosetsK₀IFun p) := by
  rintro (_ | j₁) (_ | j₂) h
  · rfl
  · exact absurd h (w₀K₀_ne_tRep p j₂)
  · exact absurd h.symm (w₀K₀_ne_tRep p j₁)
  · exact congrArg some (tRep_inj p h)

noncomputable def cosetsK₀I : Finset (K₀ p) :=
  Finset.univ.map ⟨cosetsK₀IFun p, cosetsK₀IFun_inj p⟩

lemma card_cosetsK₀I : (cosetsK₀I p).card = p + 1 := by
  rw [cosetsK₀I, Finset.card_map, Finset.card_univ, Fintype.card_option, Fintype.card_fin]

lemma cosetsK₀I_complete (k : K₀ p) : ∃! s ∈ cosetsK₀I p, (s⁻¹ * k).1 ∈ I p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := padic_p_pos p
  have hp1 : (1 : ℝ) < (p : ℝ) := padic_p_gt_one p
  have hmem_iff : ∀ s : K₀ p, s ∈ cosetsK₀I p ↔ s = w₀K₀ p ∨ ∃ j : Fin p, s = tRep p j := by
    intro s
    simp only [cosetsK₀I, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_ | j, rfl⟩
      · left; rfl
      · right; exact ⟨j, rfl⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some j, rfl⟩
  have huniq : ∀ s₁ ∈ cosetsK₀I p, ∀ s₂ ∈ cosetsK₀I p, (s₁⁻¹ * s₂).1 ∈ I p → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ hmem
    have h01_le : ‖(s₁⁻¹ * s₂).1.1 0 1‖ ≤ (p : ℝ)⁻¹ := ((mem_I_iff p _).mp hmem).2
    rw [hmem_iff] at hs₁ hs₂
    rcases hs₁ with rfl | ⟨j₁, rfl⟩ <;> rcases hs₂ with rfl | ⟨j₂, rfl⟩
    · rfl
    · exfalso
      have h01 : ((w₀K₀ p)⁻¹ * tRep p j₂).1.1 0 1 = 1 := by
        change ((w₀ p)⁻¹.1 * (tRep p j₂).1.1) 0 1 = 1
        rw [Matrix.SpecialLinearGroup.coe_inv]
        simp [w₀, tRep, Matrix.adjugate_fin_two, mat2_mul]
      rw [h01, norm_one] at h01_le
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      linarith
    · exfalso
      have h01 : ((tRep p j₁)⁻¹ * w₀K₀ p).1.1 0 1 = -1 := by
        change ((tRep p j₁).1⁻¹.1 * (w₀ p).1) 0 1 = -1
        rw [Matrix.SpecialLinearGroup.coe_inv]
        simp [w₀, tRep, Matrix.adjugate_fin_two, mat2_mul]
      rw [h01, norm_neg, norm_one] at h01_le
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      linarith
    · congr 1
      have h01 : ((tRep p j₁)⁻¹ * tRep p j₂).1.1 0 1 = (j₂.1 : ℚ_[p]) - (j₁.1 : ℚ_[p]) := by
        change ((tRep p j₁).1⁻¹.1 * (tRep p j₂).1.1) 0 1 = _
        rw [Matrix.SpecialLinearGroup.coe_inv]
        simp [tRep, Matrix.adjugate_fin_two, mat2_mul]; ring
      rw [h01] at h01_le
      have hle : ‖(j₂.1 : ℚ_[p]) - (j₁.1 : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℕ) : ℤ) := by
        simpa using h01_le
      exact Fin.ext ((padic_norm_sub_nat_le_pow_iff p 1 j₁.1 j₂.1
        (by simp [j₁.2]) (by simp [j₂.2])).mp hle)
  have hex : ∃ s ∈ cosetsK₀I p, (s⁻¹ * k).1 ∈ I p := by
    by_cases hd : ‖k.1.1 1 1‖ ≤ (p : ℝ)⁻¹
    · refine ⟨w₀K₀ p, (hmem_iff _).mpr (Or.inl rfl),
        (mem_I_iff p _).mpr ⟨((w₀K₀ p)⁻¹ * k).2, ?_⟩⟩
      have h01 : ((w₀K₀ p)⁻¹ * k).1.1 0 1 = k.1.1 1 1 := by
        change ((w₀ p)⁻¹.1 * k.1.1) 0 1 = k.1.1 1 1
        rw [Matrix.SpecialLinearGroup.coe_inv]
        simp [w₀, Matrix.adjugate_fin_two, mat2_mul]
      rwa [h01]
    · push Not at hd
      have hd1 : ‖k.1.1 1 1‖ = 1 := by
        have hle1 : ‖k.1.1 1 1‖ ≤ 1 := k.2 1 1
        have hne : k.1.1 1 1 ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hp_pos).trans hd)
        have hv := Padic.norm_eq_zpow_neg_valuation hne
        rw [hv] at hle1 hd ⊢
        have hle0 : -(k.1.1 1 1).valuation ≤ 0 := by
          by_contra hgt; push Not at hgt
          have : (p : ℝ) ^ (0 : ℤ) < (p : ℝ) ^ (-(k.1.1 1 1).valuation) :=
            zpow_lt_zpow_right₀ hp1 hgt
          rw [zpow_zero] at this; linarith
        have hge0 : 0 ≤ -(k.1.1 1 1).valuation := by
          by_contra hlt; push Not at hlt
          have : (p : ℝ) ^ (-(k.1.1 1 1).valuation) ≤ (p : ℝ) ^ (-1 : ℤ) :=
            zpow_le_zpow_right₀ hp1.le (by omega)
          rw [zpow_neg_one] at this; linarith
        have h0 : -(k.1.1 1 1).valuation = 0 := by omega
        rw [h0, zpow_zero]
      have hdiv_le : ‖k.1.1 0 1 / k.1.1 1 1‖ ≤ 1 := by
        rw [norm_div, hd1, div_one]; exact k.2 0 1
      obtain ⟨j, hj⟩ := padic_exists_fin_approx p 1 (k.1.1 0 1 / k.1.1 1 1) hdiv_le
      let j' : Fin p := ⟨j.1, by simpa using j.2⟩
      refine ⟨tRep p j', (hmem_iff _).mpr (Or.inr ⟨j', rfl⟩),
        (mem_I_iff p _).mpr ⟨((tRep p j')⁻¹ * k).2, ?_⟩⟩
      have h01 : ((tRep p j')⁻¹ * k).1.1 0 1 = (k.1.1 0 1 / k.1.1 1 1 - (j.1 : ℚ_[p])) * k.1.1 1 1 := by
        change ((tRep p j').1⁻¹.1 * k.1.1) 0 1 = _
        rw [Matrix.SpecialLinearGroup.coe_inv]
        simp only [tRep, j', Matrix.adjugate_fin_two, mat2_mul, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hd_ne : k.1.1 1 1 ≠ 0 := norm_pos_iff.mp (by linarith)
        field_simp [hd_ne]
        ring
      rw [h01, norm_mul, hd1, mul_one]
      simpa using hj
  obtain ⟨s, hsS, hsI⟩ := hex
  refine ⟨s, ⟨hsS, hsI⟩, fun s' ⟨hs'S, hs'I⟩ => huniq s' hs'S s hsS ?_⟩
  have hmem := (I p).mul_mem hs'I ((I p).inv_mem hsI)
  have heq : (s'⁻¹ * s).1 = (s'⁻¹ * k).1 * ((s⁻¹ * k).1)⁻¹ := by
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
    group
  rwa [heq]

/-- Left coset representatives of `K₁ / I` (`p + 1` elements): `1` and `uRep j = upper p p j * w₀`. -/
noncomputable def uRepMat (j : Fin p) : G p :=
  ⟨!![(j.1 : ℚ_[p]), -(p : ℚ_[p]); (p : ℚ_[p])⁻¹, 0], by
    rw [Matrix.det_fin_two_of]; simp [mul_inv_cancel₀ (padic_p_ne_zero p)]⟩

noncomputable def uRep (j : Fin p) : K₁ p :=
  ⟨uRepMat p j, (mem_K₁_iff p (uRepMat p j)).mpr ⟨by simpa [uRepMat] using padic_norm_nat_le_one p j.1,
    by simp [uRepMat, Padic.norm_p], by simp [uRepMat, Padic.norm_p], by simp [uRepMat]⟩⟩

noncomputable def cosetsK₁IFun : Option (Fin p) → K₁ p
  | none => 1
  | some j => uRep p j

lemma uRep_eq_upper_mul_w₀ (j : Fin p) :
    (uRep p j).1 = upper p (Units.mk0 (p : ℚ_[p]) (padic_p_ne_zero p)) (j.1 : ℚ_[p]) * w₀ p := by
  ext r c
  change (uRepMat p j).1 r c = ((upper p _ (j.1 : ℚ_[p])).1 * (w₀ p).1) r c
  fin_cases r <;> fin_cases c <;> simp [uRepMat, upper, w₀, mat2_mul]

lemma uRep_inj : Function.Injective (uRep p) := by
  intro j₁ j₂ h
  have h00 : (j₁.1 : ℚ_[p]) = (j₂.1 : ℚ_[p]) := by
    have := congrArg (fun k : K₁ p => k.1.1 0 0) h
    simpa [uRep, uRepMat] using this
  exact Fin.ext (Nat.cast_injective h00)

lemma one_ne_uRep (j : Fin p) : (1 : K₁ p) ≠ uRep p j := by
  intro h
  have h11 := congrArg (fun k : K₁ p => k.1.1 1 1) h
  simp [uRep, uRepMat] at h11

lemma cosetsK₁IFun_inj : Function.Injective (cosetsK₁IFun p) := by
  rintro (_ | j₁) (_ | j₂) h
  · rfl
  · exact absurd h (one_ne_uRep p j₂)
  · exact absurd h.symm (one_ne_uRep p j₁)
  · exact congrArg some (uRep_inj p h)

noncomputable def cosetsK₁I : Finset (K₁ p) :=
  Finset.univ.map ⟨cosetsK₁IFun p, cosetsK₁IFun_inj p⟩

lemma card_cosetsK₁I : (cosetsK₁I p).card = p + 1 := by
  rw [cosetsK₁I, Finset.card_map, Finset.card_univ, Fintype.card_option, Fintype.card_fin]

lemma cosetsK₁I_complete (k : K₁ p) : ∃! s ∈ cosetsK₁I p, (s⁻¹ * k).1 ∈ I p := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero p
  have hp_pos : (0 : ℝ) < (p : ℝ) := padic_p_pos p
  have hp1 : (1 : ℝ) < (p : ℝ) := padic_p_gt_one p
  have hmem_iff : ∀ s : K₁ p, s ∈ cosetsK₁I p ↔ s = 1 ∨ ∃ j : Fin p, s = uRep p j := by
    intro s
    simp only [cosetsK₁I, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_ | j, rfl⟩
      · left; rfl
      · right; exact ⟨j, rfl⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some j, rfl⟩
  have hmem_I_of_K₁ : ∀ g : K₁ p, g.1 ∈ I p ↔ ‖g.1.1 1 0‖ ≤ 1 := by
    intro g
    rw [mem_I_iff]
    obtain ⟨h00, h01, _, h11⟩ := (mem_K₁_iff p g.1).mp g.2
    constructor
    · rintro ⟨hg0, _⟩; exact hg0 1 0
    · intro h10
      refine ⟨fun r c => ?_, h01⟩
      fin_cases r <;> fin_cases c
      · exact h00
      · exact h01.trans (inv_le_one_of_one_le₀ hp1.le)
      · exact h10
      · exact h11
  have huniq : ∀ s₁ ∈ cosetsK₁I p, ∀ s₂ ∈ cosetsK₁I p, (s₁⁻¹ * s₂).1 ∈ I p → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ hmem
    have h10_le : ‖(s₁⁻¹ * s₂).1.1 1 0‖ ≤ 1 := (hmem_I_of_K₁ (s₁⁻¹ * s₂)).mp hmem
    rw [hmem_iff] at hs₁ hs₂
    rcases hs₁ with rfl | ⟨j₁, rfl⟩ <;> rcases hs₂ with rfl | ⟨j₂, rfl⟩
    · rfl
    · exfalso
      have h10 : ((1 : K₁ p)⁻¹ * uRep p j₂).1.1 1 0 = (p : ℚ_[p])⁻¹ := by
        simp [uRep, uRepMat]
      rw [h10, norm_inv, Padic.norm_p, inv_inv] at h10_le
      linarith
    · exfalso
      have h10 : ((uRep p j₁)⁻¹ * (1 : K₁ p)).1.1 1 0 = -(p : ℚ_[p])⁻¹ := by
        rw [mul_one]
        change (uRepMat p j₁)⁻¹.1 1 0 = _
        rw [Matrix.SpecialLinearGroup.coe_inv]
        simp [uRepMat, Matrix.adjugate_fin_two]
      rw [h10, norm_neg, norm_inv, Padic.norm_p, inv_inv] at h10_le
      linarith
    · congr 1
      have h10 : ((uRep p j₁)⁻¹ * uRep p j₂).1.1 1 0 =
          ((j₁.1 : ℚ_[p]) - (j₂.1 : ℚ_[p])) / (p : ℚ_[p]) := by
        change ((uRepMat p j₁)⁻¹.1 * (uRepMat p j₂).1) 1 0 = _
        rw [Matrix.SpecialLinearGroup.coe_inv]
        simp only [uRepMat, Matrix.adjugate_fin_two, mat2_mul, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [hp0]
        ring
      rw [h10, norm_div, Padic.norm_p] at h10_le
      have hle : ‖(j₁.1 : ℚ_[p]) - (j₂.1 : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℕ) : ℤ) := by
        have := (div_le_one (inv_pos.mpr hp_pos)).mp h10_le
        simpa using this
      exact Fin.ext ((padic_norm_sub_nat_le_pow_iff p 1 j₂.1 j₁.1
        (by simp [j₂.2]) (by simp [j₁.2])).mp hle).symm
  have hex : ∃ s ∈ cosetsK₁I p, (s⁻¹ * k).1 ∈ I p := by
    by_cases hc : ‖k.1.1 1 0‖ ≤ 1
    · exact ⟨1, (hmem_iff _).mpr (Or.inl rfl), by simpa [hmem_I_of_K₁] using hc⟩
    · push Not at hc
      obtain ⟨h00, _, h10_le, _⟩ := (mem_K₁_iff p k.1).mp k.2
      have h10_eq : ‖k.1.1 1 0‖ = (p : ℝ) := by
        have hne : k.1.1 1 0 ≠ 0 := norm_pos_iff.mp ((zero_le_one : (0 : ℝ) ≤ 1).trans_lt hc)
        have hv := Padic.norm_eq_zpow_neg_valuation hne
        rw [hv] at hc h10_le ⊢
        have hle1 : -(k.1.1 1 0).valuation ≤ 1 := by
          by_contra hgt; push Not at hgt
          have : (p : ℝ) ^ (1 : ℤ) < (p : ℝ) ^ (-(k.1.1 1 0).valuation) :=
            zpow_lt_zpow_right₀ hp1 hgt
          rw [zpow_one] at this; linarith
        have hge1 : 1 ≤ -(k.1.1 1 0).valuation := by
          by_contra hlt; push Not at hlt
          have : (p : ℝ) ^ (-(k.1.1 1 0).valuation) ≤ (p : ℝ) ^ (0 : ℤ) :=
            zpow_le_zpow_right₀ hp1.le (by omega)
          rw [zpow_zero] at this; linarith
        have h1 : -(k.1.1 1 0).valuation = 1 := by omega
        rw [h1, zpow_one]
      have hpc1 : ‖(p : ℚ_[p]) * k.1.1 1 0‖ = 1 := by
        rw [norm_mul, Padic.norm_p, h10_eq, inv_mul_cancel₀ hp_pos.ne']
      have hratio_le : ‖k.1.1 0 0 / ((p : ℚ_[p]) * k.1.1 1 0)‖ ≤ 1 := by
        rw [norm_div, hpc1, div_one]; exact h00
      obtain ⟨j, hj⟩ := padic_exists_fin_approx p 1 (k.1.1 0 0 / ((p : ℚ_[p]) * k.1.1 1 0)) hratio_le
      let j' : Fin p := ⟨j.1, by simpa using j.2⟩
      refine ⟨uRep p j', (hmem_iff _).mpr (Or.inr ⟨j', rfl⟩),
        (hmem_I_of_K₁ ((uRep p j')⁻¹ * k)).mpr ?_⟩
      have h10 : ((uRep p j')⁻¹ * k).1.1 1 0 =
          ((j.1 : ℚ_[p]) - k.1.1 0 0 / ((p : ℚ_[p]) * k.1.1 1 0)) * k.1.1 1 0 := by
        change ((uRepMat p j')⁻¹.1 * k.1.1) 1 0 = _
        rw [Matrix.SpecialLinearGroup.coe_inv]
        simp only [uRepMat, j', Matrix.adjugate_fin_two, mat2_mul, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hc_ne : k.1.1 1 0 ≠ 0 := norm_pos_iff.mp (by linarith)
        field_simp [hp0, hc_ne]
        ring
      rw [h10, norm_mul, norm_sub_rev, h10_eq]
      have hj' : ‖k.1.1 0 0 / ((p : ℚ_[p]) * k.1.1 1 0) - (j.1 : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
        simpa using hj
      exact (mul_le_mul_of_nonneg_right hj' hp_pos.le).trans_eq (inv_mul_cancel₀ hp_pos.ne')
  obtain ⟨s, hsS, hsI⟩ := hex
  refine ⟨s, ⟨hsS, hsI⟩, fun s' ⟨hs'S, hs'I⟩ => huniq s' hs'S s hsS ?_⟩
  have hmem := (I p).mul_mem hs'I ((I p).inv_mem hsI)
  have heq : (s'⁻¹ * s).1 = (s'⁻¹ * k).1 * ((s⁻¹ * k).1)⁻¹ := by
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
    group
  rwa [heq]

/-- Magic identity: for EVERY `f ∈ Vind p`, `(avg_{K₀} f)(1) + (avg_{K₁} f)(1) = (avg_I f)(1)`. -/
lemma avg_K₀_add_avg_K₁_eval_one (f : Vind p) :
    (avg (ρInd p) (isSmooth_ρInd p) (K₀ p) (isCompact_K₀ p) f).1 1 +
      (avg (ρInd p) (isSmooth_ρInd p) (K₁ p) (isCompact_K₁ p) f).1 1 =
    (avg (ρInd p) (isSmooth_ρInd p) (I p) (isCompact_I p) f).1 1 := by
  let g : Vind p := avg (ρInd p) (isSmooth_ρInd p) (I p) (isCompact_I p) f
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp1_ne : (p : ℂ) + 1 ≠ 0 := by
    have : (0 : ℕ) < p + 1 := Nat.succ_pos p
    exact_mod_cast this.ne'
  have hK₀_eq : (avg (ρInd p) (isSmooth_ρInd p) (K₀ p) (isCompact_K₀ p) f).1 1 =
      ((p : ℂ) + 1)⁻¹ * ((p : ℂ) * g.1 1 + g.1 (w₀ p)) := by
    have hd := avg_coset_decomp (ρInd p) (isSmooth_ρInd p) (K₀ p) (I p)
      (isCompact_K₀ p) (isOpen_I p) (isCompact_I p) inf_le_left
      (cosetsK₀I p) (cosetsK₀I_complete p) f
    have h1 := congrFun (congrArg Subtype.val hd) 1
    rw [h1]
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Submodule.coe_sum, Finset.sum_apply,
      card_cosetsK₀I p, Nat.cast_add, Nat.cast_one]
    congr 1
    rw [cosetsK₀I, Finset.sum_map, Fintype.sum_option]
    have hterm : ∀ j : Fin p, (ρInd p (cosetsK₀IFun p (some j)).1 g).1 1 = g.1 1 := fun j => by
      change g.1 (1 * (tRep p j).1) = g.1 1
      rw [one_mul, tRep_eq_upper p j]
      have := g.2.1 1 (j.1 : ℚ_[p]) 1
      simpa [δχ_one] using this
    have hnone : (ρInd p (cosetsK₀IFun p none).1 g).1 1 = g.1 (w₀ p) := by
      change g.1 (1 * w₀ p) = g.1 (w₀ p); rw [one_mul]
    change (ρInd p (cosetsK₀IFun p none).1 g).1 1 +
      ∑ j : Fin p, (ρInd p (cosetsK₀IFun p (some j)).1 g).1 1 = _
    simp only [hterm, hnone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hK₁_eq : (avg (ρInd p) (isSmooth_ρInd p) (K₁ p) (isCompact_K₁ p) f).1 1 =
      ((p : ℂ) + 1)⁻¹ * (g.1 1 - g.1 (w₀ p)) := by
    have hd := avg_coset_decomp (ρInd p) (isSmooth_ρInd p) (K₁ p) (I p)
      (isCompact_K₁ p) (isOpen_I p) (isCompact_I p) inf_le_right
      (cosetsK₁I p) (cosetsK₁I_complete p) f
    have h1 := congrFun (congrArg Subtype.val hd) 1
    rw [h1]
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Submodule.coe_sum, Finset.sum_apply,
      card_cosetsK₁I p, Nat.cast_add, Nat.cast_one]
    congr 1
    rw [cosetsK₁I, Finset.sum_map, Fintype.sum_option]
    have hterm : ∀ j : Fin p, (ρInd p (cosetsK₁IFun p (some j)).1 g).1 1 =
        -(p : ℂ)⁻¹ * g.1 (w₀ p) := fun j => by
      change g.1 (1 * (uRep p j).1) = _
      rw [one_mul, uRep_eq_upper_mul_w₀ p j, g.2.1, δχ_p]
    have hnone : (ρInd p (cosetsK₁IFun p none).1 g).1 1 = g.1 1 := by
      change g.1 (1 * 1) = g.1 1; rw [mul_one]
    change (ρInd p (cosetsK₁IFun p none).1 g).1 1 +
      ∑ j : Fin p, (ρInd p (cosetsK₁IFun p (some j)).1 g).1 1 = _
    simp only [hterm, hnone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hp_ne]
    ring
  rw [hK₀_eq, hK₁_eq]
  field_simp [hp1_ne]
  ring

lemma avg_K₁_f₀_eq_zero :
    avg (ρInd p) (isSmooth_ρInd p) (K₁ p) (isCompact_K₁ p) (f₀ p) = 0 := by
  have hf₀I : f₀ p ∈ fixedBy (ρInd p) (I p) := fun k hk => f₀_mem_fixedBy_K₀ p k hk.1
  have havg0 : avg (ρInd p) (isSmooth_ρInd p) (K₀ p) (isCompact_K₀ p) (f₀ p) = f₀ p :=
    avg_eq_self_of_mem_fixedBy (ρInd p) (isSmooth_ρInd p) (K₀ p) (isCompact_K₀ p) (f₀_mem_fixedBy_K₀ p)
  have havgI : avg (ρInd p) (isSmooth_ρInd p) (I p) (isCompact_I p) (f₀ p) = f₀ p :=
    avg_eq_self_of_mem_fixedBy (ρInd p) (isSmooth_ρInd p) (I p) (isCompact_I p) hf₀I
  have hmagic := avg_K₀_add_avg_K₁_eval_one p (f₀ p)
  rw [havg0, havgI] at hmagic
  have h1 : (avg (ρInd p) (isSmooth_ρInd p) (K₁ p) (isCompact_K₁ p) (f₀ p)).1 1 = 0 := by
    linear_combination hmagic
  exact fixedBy_K₁_eq_zero_of_eval_one p
    (avg_mem_fixedBy (ρInd p) (isSmooth_ρInd p) (K₁ p) (isCompact_K₁ p) (f₀ p)) h1

lemma f₀_add_sum_uRep_eq_zero :
    f₀ p + ∑ j : Fin p, ρInd p (uRep p j).1 (f₀ p) = 0 := by
  have hd := avg_coset_decomp (ρInd p) (isSmooth_ρInd p) (K₁ p) (I p)
    (isCompact_K₁ p) (isOpen_I p) (isCompact_I p) inf_le_right
    (cosetsK₁I p) (cosetsK₁I_complete p) (f₀ p)
  have hf₀I : f₀ p ∈ fixedBy (ρInd p) (I p) := fun k hk => f₀_mem_fixedBy_K₀ p k hk.1
  rw [avg_K₁_f₀_eq_zero p,
    avg_eq_self_of_mem_fixedBy (ρInd p) (isSmooth_ρInd p) (I p) (isCompact_I p) hf₀I,
    card_cosetsK₁I p] at hd
  have hcard_ne : (((p + 1 : ℕ) : ℂ)⁻¹) ≠ 0 := by
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p))
  have hsum0 : ∑ s ∈ cosetsK₁I p, ρInd p s.1 (f₀ p) = 0 :=
    (smul_eq_zero.mp hd.symm).resolve_left hcard_ne
  rw [cosetsK₁I, Finset.sum_map, Fintype.sum_option] at hsum0
  simpa [cosetsK₁IFun] using hsum0

/-- Weighted norm for the `(K₁, K₀)` Cartan decomposition:
`wNorm g = max(‖g 0 0‖, ‖g 0 1‖, ‖p * g 1 0‖, ‖p * g 1 1‖)`. -/
noncomputable def wNorm (g : G p) : ℝ :=
  max (max ‖g.1 0 0‖ ‖g.1 0 1‖) (max ‖(p : ℚ_[p]) * g.1 1 0‖ ‖(p : ℚ_[p]) * g.1 1 1‖)

lemma exists_nat_wNorm_eq (g : G p) : ∃ m : ℕ, wNorm p g = (p : ℝ) ^ m := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := padic_p_pos p
  have hp1 : (1 : ℝ) < (p : ℝ) := padic_p_gt_one p
  have hdet : g.1 0 0 * ((p : ℚ_[p]) * g.1 1 1) - g.1 0 1 * ((p : ℚ_[p]) * g.1 1 0) = (p : ℚ_[p]) := by
    have h := g.2; rw [Matrix.det_fin_two] at h
    linear_combination (p : ℚ_[p]) * h
  have hwn_nonneg : 0 ≤ wNorm p g :=
    (norm_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hsq : (p : ℝ)⁻¹ ≤ wNorm p g * wNorm p g := by
    have h00 : ‖g.1 0 0‖ ≤ wNorm p g := (le_max_left _ _).trans (le_max_left _ _)
    have h01 : ‖g.1 0 1‖ ≤ wNorm p g := (le_max_right _ _).trans (le_max_left _ _)
    have h10 : ‖(p : ℚ_[p]) * g.1 1 0‖ ≤ wNorm p g := (le_max_left _ _).trans (le_max_right _ _)
    have h11 : ‖(p : ℚ_[p]) * g.1 1 1‖ ≤ wNorm p g := (le_max_right _ _).trans (le_max_right _ _)
    calc (p : ℝ)⁻¹ = ‖(p : ℚ_[p])‖ := Padic.norm_p.symm
      _ = ‖g.1 0 0 * ((p : ℚ_[p]) * g.1 1 1) - g.1 0 1 * ((p : ℚ_[p]) * g.1 1 0)‖ := by rw [hdet]
      _ ≤ max ‖g.1 0 0 * ((p : ℚ_[p]) * g.1 1 1)‖ ‖g.1 0 1 * ((p : ℚ_[p]) * g.1 1 0)‖ :=
          padic_norm_sub_le_max p _ _
      _ ≤ wNorm p g * wNorm p g := max_le
          (by rw [norm_mul]; exact mul_le_mul h00 h11 (norm_nonneg _) hwn_nonneg)
          (by rw [norm_mul]; exact mul_le_mul h01 h10 (norm_nonneg _) hwn_nonneg)
  have hwn_pos : 0 < wNorm p g := by
    by_contra hle; push Not at hle
    have h0 : wNorm p g = 0 := le_antisymm hle hwn_nonneg
    rw [h0, mul_zero] at hsq
    linarith [inv_pos.mpr hp_pos]
  have hex_x : ∃ x : ℚ_[p], ‖x‖ = wNorm p g := by
    unfold wNorm
    rcases max_choice (max ‖g.1 0 0‖ ‖g.1 0 1‖)
        (max ‖(p : ℚ_[p]) * g.1 1 0‖ ‖(p : ℚ_[p]) * g.1 1 1‖) with h | h <;> rw [h]
    · rcases max_choice ‖g.1 0 0‖ ‖g.1 0 1‖ with h' | h'
      · exact ⟨g.1 0 0, h'.symm⟩
      · exact ⟨g.1 0 1, h'.symm⟩
    · rcases max_choice ‖(p : ℚ_[p]) * g.1 1 0‖ ‖(p : ℚ_[p]) * g.1 1 1‖ with h' | h'
      · exact ⟨(p : ℚ_[p]) * g.1 1 0, h'.symm⟩
      · exact ⟨(p : ℚ_[p]) * g.1 1 1, h'.symm⟩
  obtain ⟨x, hx⟩ := hex_x
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ hwn_pos)
  obtain ⟨k, hk⟩ := padic_norm_eq_zpow_of_ne_zero p x hx_ne
  have hwn_k : wNorm p g = (p : ℝ) ^ k := hx.symm.trans hk
  rw [hwn_k, ← zpow_add₀ hp_pos.ne'] at hsq
  have hk0 : 0 ≤ k := by
    by_contra hlt; push Not at hlt
    have hle : k + k ≤ -2 := by omega
    have h1 : (p : ℝ) ^ (k + k) < (p : ℝ) ^ (-1 : ℤ) :=
      zpow_lt_zpow_right₀ hp1 (by omega)
    rw [zpow_neg_one] at h1
    linarith
  refine ⟨k.toNat, ?_⟩
  rw [hwn_k, ← zpow_natCast, Int.toNat_of_nonneg hk0]

/-- `(K₁, K₀)` Cartan decomposition: if `wNorm p g = p^m` then `g ∈ K₁ * aMat (-m) * K₀`. -/
lemma cartan_K₁_K₀ (g : G p) (m : ℕ) (hg : wNorm p g = (p : ℝ) ^ m) :
    ∃ k₁ ∈ K₁ p, ∃ k₀ ∈ K₀ p, g = k₁ * aMat p (-(m : ℤ)) * k₀ := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero p
  have hp_pos : (0 : ℝ) < (p : ℝ) := padic_p_pos p
  -- Work on `M = diag(1, p) * g`, which has `det M = p` and `max_{i,j} ‖M i j‖ = p^m`.
  let M : Matrix (Fin 2) (Fin 2) ℚ_[p] := !![g.1 0 0, g.1 0 1; (p : ℚ_[p]) * g.1 1 0, (p : ℚ_[p]) * g.1 1 1]
  have hM_det : M.det = (p : ℚ_[p]) := by
    have hd := g.2; rw [Matrix.det_fin_two] at hd
    rw [Matrix.det_fin_two]
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination (p : ℚ_[p]) * hd
  have hM_le : ∀ i j : Fin 2, ‖M i j‖ ≤ (p : ℝ) ^ m := by
    intro i j
    rw [← hg]
    fin_cases i <;> fin_cases j
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hM_exists : ∃ i j : Fin 2, ‖M i j‖ = (p : ℝ) ^ m := by
    rw [← hg]
    unfold wNorm
    rcases max_choice (max ‖g.1 0 0‖ ‖g.1 0 1‖)
        (max ‖(p : ℚ_[p]) * g.1 1 0‖ ‖(p : ℚ_[p]) * g.1 1 1‖) with h | h <;> rw [h]
    · rcases max_choice ‖g.1 0 0‖ ‖g.1 0 1‖ with h' | h'
      · exact ⟨0, 0, by simpa [M] using h'.symm⟩
      · exact ⟨0, 1, by simpa [M] using h'.symm⟩
    · rcases max_choice ‖(p : ℚ_[p]) * g.1 1 0‖ ‖(p : ℚ_[p]) * g.1 1 1‖ with h' | h'
      · exact ⟨1, 0, by simpa [M] using h'.symm⟩
      · exact ⟨1, 1, by simpa [M] using h'.symm⟩
  have hmove : ∃ l ∈ K₀ p, ∃ r ∈ K₀ p, ‖(l.1 * M * r.1) 0 0‖ = (p : ℝ) ^ m := by
    obtain ⟨i, j, hij⟩ := hM_exists
    fin_cases i <;> fin_cases j
    · exact ⟨1, (K₀ p).one_mem, 1, (K₀ p).one_mem, by simpa using hij⟩
    · refine ⟨1, (K₀ p).one_mem, w₀ p, w₀_mem_K₀ p, ?_⟩
      have he : ((1 : G p).1 * M * (w₀ p).1) 0 0 = M 0 1 := by
        simp only [Matrix.SpecialLinearGroup.coe_one, one_mul, mat2_mul, w₀, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      rw [he]; exact hij
    · refine ⟨w₀ p, w₀_mem_K₀ p, 1, (K₀ p).one_mem, ?_⟩
      have he : ((w₀ p).1 * M * (1 : G p).1) 0 0 = -M 1 0 := by
        rw [Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
        simp only [mat2_mul, w₀, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      rw [he, norm_neg]; exact hij
    · refine ⟨w₀ p, w₀_mem_K₀ p, w₀ p, w₀_mem_K₀ p, ?_⟩
      have he : ((w₀ p).1 * M * (w₀ p).1) 0 0 = -M 1 1 := by
        simp only [mat2_mul, w₀, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      rw [he, norm_neg]; exact hij
  obtain ⟨l, hl, r, hr, h00⟩ := hmove
  let N : Matrix (Fin 2) (Fin 2) ℚ_[p] := l.1 * M * r.1
  have hN_le : ∀ i j : Fin 2, ‖N i j‖ ≤ (p : ℝ) ^ m := by
    have h1 : ∀ i j : Fin 2, ‖(l.1 * M) i j‖ ≤ (p : ℝ) ^ m := fun i j => by
      rw [mat2_mul]
      refine (padic_norm_add_le_max p _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (hl i 0) (norm_nonneg _)).trans
          (by simpa using hM_le 0 j)
      · rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (hl i 1) (norm_nonneg _)).trans
          (by simpa using hM_le 1 j)
    intro i j
    dsimp only [N]
    rw [mat2_mul]
    refine (padic_norm_add_le_max p _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hr 0 j) (norm_nonneg _)).trans
        (by simpa using h1 i 0)
    · rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hr 1 j) (norm_nonneg _)).trans
        (by simpa using h1 i 1)
  have hN_det : N 0 0 * N 1 1 - N 0 1 * N 1 0 = (p : ℚ_[p]) := by
    have hd : N.det = (p : ℚ_[p]) := by
      simp [N, Matrix.det_mul, l.2, r.2, hM_det]
    rwa [Matrix.det_fin_two] at hd
  have h00_ne : N 0 0 ≠ 0 := norm_pos_iff.mp (h00.symm ▸ pow_pos hp_pos m)
  let L : G p := ⟨!![1, 0; -(N 1 0 / N 0 0), 1], by simp [Matrix.det_fin_two_of]⟩
  have hL : L ∈ K₀ p := by
    intro i j; fin_cases i <;> fin_cases j <;> try simp [L]
    rw [h00]; exact (div_le_one (pow_pos hp_pos m)).mpr (hN_le 1 0)
  let R : G p := ⟨!![1, -(N 0 1 / N 0 0); 0, 1], by simp [Matrix.det_fin_two_of]⟩
  have hR : R ∈ K₀ p := by
    intro i j; fin_cases i <;> fin_cases j <;> try simp [R]
    rw [h00]; exact (div_le_one (pow_pos hp_pos m)).mpr (hN_le 0 1)
  have h00_zpow : ‖N 0 0‖ = (p : ℝ) ^ (m : ℤ) := by rw [h00, zpow_natCast]
  have hu := padic_exists_unit_of_norm_eq_zpow p (N 0 0) m h00_zpow
  let u : ℚ_[p] := N 0 0 * (p : ℚ_[p]) ^ (m : ℤ)
  have hu1 : ‖u‖ = 1 := hu.1
  have hu0 : u ≠ 0 := mul_ne_zero h00_ne (zpow_ne_zero m hp0)
  let D : G p := ⟨!![u⁻¹, 0; 0, u], by rw [Matrix.det_fin_two_of]; simp [inv_mul_cancel₀ hu0]⟩
  have hD : D ∈ K₀ p := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [D, hu1]
  have hdiag : D.1 * L.1 * N * R.1 =
      !![(p : ℚ_[p]) ^ (-(m : ℤ)), 0; 0, (p : ℚ_[p]) * (p : ℚ_[p]) ^ (m : ℤ)] := by
    ext i j
    fin_cases i <;> fin_cases j
    · change (((D.1 * L.1) * N) * R.1) 0 0 = (p : ℚ_[p]) ^ (-(m : ℤ))
      simp only [mat2_mul, D, L, R, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      dsimp only [u]
      rw [zpow_neg]
      field_simp [h00_ne, zpow_ne_zero m hp0]
      ring
    · change (((D.1 * L.1) * N) * R.1) 0 1 = 0
      simp only [mat2_mul, D, L, R, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [h00_ne]
      ring
    · change (((D.1 * L.1) * N) * R.1) 1 0 = 0
      simp only [mat2_mul, D, L, R, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [h00_ne]
      ring
    · change (((D.1 * L.1) * N) * R.1) 1 1 = (p : ℚ_[p]) * (p : ℚ_[p]) ^ (m : ℤ)
      simp only [mat2_mul, D, L, R, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      dsimp only [u]
      field_simp [h00_ne]
      linear_combination ((p : ℚ_[p]) ^ (m : ℤ) * N 0 0) * hN_det
  let h₁ : G p := (D * L * l)⁻¹
  have hh₁ : h₁ ∈ K₀ p := (K₀ p).inv_mem ((K₀ p).mul_mem ((K₀ p).mul_mem hD hL) hl)
  let k₀ : G p := (r * R)⁻¹
  have hk₀ : k₀ ∈ K₀ p := (K₀ p).inv_mem ((K₀ p).mul_mem hr hR)
  refine ⟨α p h₁, ⟨h₁, hh₁, rfl⟩, k₀, hk₀, ?_⟩
  let Pmat : Matrix (Fin 2) (Fin 2) ℚ_[p] := !![1, 0; 0, (p : ℚ_[p])]
  have hPg : Pmat * g.1 = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Pmat, M, mat2_mul]
  have hPα : Pmat * (α p h₁).1 = h₁.1 * Pmat := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pmat, α, alphaFun, mat2_mul, hp0] <;> ring
  have hPa : Pmat * (aMat p (-(m : ℤ))).1 =
      !![(p : ℚ_[p]) ^ (-(m : ℤ)), 0; 0, (p : ℚ_[p]) * (p : ℚ_[p]) ^ (m : ℤ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Pmat, aMat, mat2_mul]
  have hM_eq : M = h₁.1 * !![(p : ℚ_[p]) ^ (-(m : ℤ)), 0; 0, (p : ℚ_[p]) * (p : ℚ_[p]) ^ (m : ℤ)] * k₀.1 := by
    have hmul : (D * L * l).1 * M * (r * R).1 =
        !![(p : ℚ_[p]) ^ (-(m : ℤ)), 0; 0, (p : ℚ_[p]) * (p : ℚ_[p]) ^ (m : ℤ)] := by
      simpa [N, Matrix.mul_assoc] using hdiag
    have hinv_l : h₁.1 * (D * L * l).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hinv_r : (r * R).1 * k₀.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc M = 1 * M * 1 := by simp
      _ = (h₁.1 * (D * L * l).1) * M * ((r * R).1 * k₀.1) := by rw [hinv_l, hinv_r]
      _ = h₁.1 * ((D * L * l).1 * M * (r * R).1) * k₀.1 := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hmul]
  have hPeq : Pmat * g.1 = Pmat * (α p h₁ * aMat p (-(m : ℤ)) * k₀).1 := by
    calc Pmat * g.1 = M := hPg
      _ = h₁.1 * (Pmat * (aMat p (-(m : ℤ))).1) * k₀.1 := by rw [hM_eq, ← hPa]
      _ = (h₁.1 * Pmat) * (aMat p (-(m : ℤ))).1 * k₀.1 := by simp [Matrix.mul_assoc]
      _ = (Pmat * (α p h₁).1) * (aMat p (-(m : ℤ))).1 * k₀.1 := by rw [← hPα]
      _ = Pmat * (α p h₁ * aMat p (-(m : ℤ)) * k₀).1 := by
          simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
  ext i j
  have hij := congrFun (congrFun hPeq i) j
  fin_cases i <;> fin_cases j
  · simpa [Pmat, mat2_mul] using hij
  · simpa [Pmat, mat2_mul] using hij
  · have : (p : ℚ_[p]) * g.1 1 0 = (p : ℚ_[p]) * (α p h₁ * aMat p (-(m : ℤ)) * k₀).1 1 0 := by
      simpa [Pmat, mat2_mul] using hij
    exact mul_left_cancel₀ hp0 this
  · have : (p : ℚ_[p]) * g.1 1 1 = (p : ℚ_[p]) * (α p h₁ * aMat p (-(m : ℤ)) * k₀).1 1 1 := by
      simpa [Pmat, mat2_mul] using hij
    exact mul_left_cancel₀ hp0 this

/-- `avg_{K₁} (ρ g f₀) = 0` for EVERY `g ∈ SL₂(ℚ_p)`. -/
lemma avg_K₁_translate_f₀_eq_zero (g : G p) :
    avg (ρInd p) (isSmooth_ρInd p) (K₁ p) (isCompact_K₁ p) (ρInd p g (f₀ p)) = 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := padic_p_pos p
  have hp1 : (1 : ℝ) < (p : ℝ) := padic_p_gt_one p
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let Φ : G p → ℂ := fun x =>
    (avg (ρInd p) (isSmooth_ρInd p) (K₁ p) (isCompact_K₁ p) (ρInd p x (f₀ p))).1 1
  have hΦ_bi : ∀ k₁ ∈ K₁ p, ∀ k₀ ∈ K₀ p, ∀ x : G p, Φ (k₁ * x * k₀) = Φ x := by
    intro k₁ hk₁ k₀ hk₀ x
    dsimp only [Φ]
    rw [map_mul, Module.End.mul_apply, f₀_mem_fixedBy_K₀ p k₀ hk₀,
      map_mul, Module.End.mul_apply,
      avg_apply_rho_of_mem (ρInd p) (isSmooth_ρInd p) (K₁ p) (isCompact_K₁ p) hk₁]
  have hΦ_eq_of_wNorm : ∀ x : G p, ∀ m : ℕ, wNorm p x = (p : ℝ) ^ m →
      Φ x = Φ (aMat p (-(m : ℤ))) := by
    intro x m hx
    obtain ⟨k₁, hk₁, k₀, hk₀, rfl⟩ := cartan_K₁_K₀ p x m hx
    exact hΦ_bi k₁ hk₁ k₀ hk₀ (aMat p (-(m : ℤ)))
  have hΦ_rec : ∀ x : G p, Φ x + ∑ j : Fin p, Φ (x * (uRep p j).1) = 0 := by
    intro x
    have h0 := congrArg (fun v => (avg (ρInd p) (isSmooth_ρInd p) (K₁ p) (isCompact_K₁ p)
      (ρInd p x v)).1 1) (f₀_add_sum_uRep_eq_zero p)
    simp only [map_add, map_sum, map_zero, Submodule.coe_add, Pi.add_apply, Submodule.coe_sum,
      Finset.sum_apply, Submodule.coe_zero, Pi.zero_apply] at h0
    have hterm : ∀ j : Fin p,
        (avg (ρInd p) (isSmooth_ρInd p) (K₁ p) (isCompact_K₁ p)
          (ρInd p x (ρInd p (uRep p j).1 (f₀ p)))).1 1 = Φ (x * (uRep p j).1) := fun j => by
      dsimp only [Φ]; rw [map_mul, Module.End.mul_apply]
    simpa only [Φ, hterm] using h0
  have hΦ_zero : ∀ m : ℕ, Φ (aMat p (-(m : ℤ))) = 0 := by
    intro m
    induction m with
    | zero =>
      dsimp only [Φ]
      rw [Nat.cast_zero, neg_zero, aMat_zero, map_one, Module.End.one_apply, avg_K₁_f₀_eq_zero]
      rfl
    | succ k ih =>
      let m := k + 1
      have hrec := hΦ_rec (aMat p (-(m : ℤ)))
      have hj0 : wNorm p (aMat p (-(m : ℤ)) * (uRep p ⟨0, hp.out.pos⟩).1) = (p : ℝ) ^ k := by
        have h00 : ‖(aMat p (-(m : ℤ)) * (uRep p ⟨0, hp.out.pos⟩).1).1 0 0‖ = 0 := by
          change ‖((aMat p (-(m : ℤ))).1 * (uRepMat p ⟨0, hp.out.pos⟩).1) 0 0‖ = 0
          simp [aMat, uRepMat, mat2_mul]
        have h01 : ‖(aMat p (-(m : ℤ)) * (uRep p ⟨0, hp.out.pos⟩).1).1 0 1‖ = (p : ℝ) ^ k := by
          change ‖((aMat p (-(m : ℤ))).1 * (uRepMat p ⟨0, hp.out.pos⟩).1) 0 1‖ = (p : ℝ) ^ k
          have he : ((aMat p (-(m : ℤ))).1 * (uRepMat p ⟨0, hp.out.pos⟩).1) 0 1 =
              -((p : ℚ_[p]) ^ (-(m : ℤ)) * (p : ℚ_[p])) := by
            simp [aMat, uRepMat, mat2_mul]
          rw [he, norm_neg, norm_mul, padic_norm_zpow_p, Padic.norm_p, neg_neg, zpow_natCast]
          dsimp only [m]
          rw [pow_succ, mul_inv_cancel_right₀ hp_pos.ne']
        have h10 : ‖(p : ℚ_[p]) * (aMat p (-(m : ℤ)) * (uRep p ⟨0, hp.out.pos⟩).1).1 1 0‖ =
            (p : ℝ) ^ (-(m : ℤ)) := by
          change ‖(p : ℚ_[p]) * ((aMat p (-(m : ℤ))).1 * (uRepMat p ⟨0, hp.out.pos⟩).1) 1 0‖ = _
          have he : (p : ℚ_[p]) * ((aMat p (-(m : ℤ))).1 * (uRepMat p ⟨0, hp.out.pos⟩).1) 1 0 =
              (p : ℚ_[p]) ^ (m : ℤ) := by
            simp only [aMat, uRepMat, mat2_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_neg]
            field_simp [padic_p_ne_zero p]
            ring
          rw [he, padic_norm_zpow_p]
        have h11 : ‖(p : ℚ_[p]) * (aMat p (-(m : ℤ)) * (uRep p ⟨0, hp.out.pos⟩).1).1 1 1‖ = 0 := by
          change ‖(p : ℚ_[p]) * ((aMat p (-(m : ℤ))).1 * (uRepMat p ⟨0, hp.out.pos⟩).1) 1 1‖ = 0
          simp [aMat, uRepMat, mat2_mul]
        rw [wNorm, h00, h01, h10, h11]
        have hge1 : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ hp1.le
        have h10_le : (p : ℝ) ^ (-(m : ℤ)) ≤ (p : ℝ) ^ k := by
          rw [zpow_neg, zpow_natCast]
          exact (inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le)).trans hge1
        rw [max_eq_right (pow_nonneg hp_pos.le k),
          max_eq_left (zpow_nonneg hp_pos.le _), max_eq_left h10_le]
      have hj_pos : ∀ j : Fin p, j.1 ≠ 0 →
          wNorm p (aMat p (-(m : ℤ)) * (uRep p j).1) = (p : ℝ) ^ m := by
        intro j hjne
        have hnd : ¬ p ∣ j.1 := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hjne) j.2
        have h00 : ‖(aMat p (-(m : ℤ)) * (uRep p j).1).1 0 0‖ = (p : ℝ) ^ m := by
          change ‖((aMat p (-(m : ℤ))).1 * (uRepMat p j).1) 0 0‖ = (p : ℝ) ^ m
          have he : ((aMat p (-(m : ℤ))).1 * (uRepMat p j).1) 0 0 =
              (p : ℚ_[p]) ^ (-(m : ℤ)) * (j.1 : ℚ_[p]) := by
            simp [aMat, uRepMat, mat2_mul]
          rw [he, norm_mul, padic_norm_zpow_p, padic_norm_nat_eq_one_of_not_dvd p j.1 hnd,
            neg_neg, zpow_natCast, mul_one]
        have h01 : ‖(aMat p (-(m : ℤ)) * (uRep p j).1).1 0 1‖ = (p : ℝ) ^ k := by
          change ‖((aMat p (-(m : ℤ))).1 * (uRepMat p j).1) 0 1‖ = (p : ℝ) ^ k
          have he : ((aMat p (-(m : ℤ))).1 * (uRepMat p j).1) 0 1 =
              -((p : ℚ_[p]) ^ (-(m : ℤ)) * (p : ℚ_[p])) := by
            simp [aMat, uRepMat, mat2_mul]
          rw [he, norm_neg, norm_mul, padic_norm_zpow_p, Padic.norm_p, neg_neg, zpow_natCast]
          dsimp only [m]
          rw [pow_succ, mul_inv_cancel_right₀ hp_pos.ne']
        have h10 : ‖(p : ℚ_[p]) * (aMat p (-(m : ℤ)) * (uRep p j).1).1 1 0‖ =
            (p : ℝ) ^ (-(m : ℤ)) := by
          change ‖(p : ℚ_[p]) * ((aMat p (-(m : ℤ))).1 * (uRepMat p j).1) 1 0‖ = _
          have he : (p : ℚ_[p]) * ((aMat p (-(m : ℤ))).1 * (uRepMat p j).1) 1 0 =
              (p : ℚ_[p]) ^ (m : ℤ) := by
            simp only [aMat, uRepMat, mat2_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_neg]
            field_simp [padic_p_ne_zero p]
            ring
          rw [he, padic_norm_zpow_p]
        have h11 : ‖(p : ℚ_[p]) * (aMat p (-(m : ℤ)) * (uRep p j).1).1 1 1‖ = 0 := by
          change ‖(p : ℚ_[p]) * ((aMat p (-(m : ℤ))).1 * (uRepMat p j).1) 1 1‖ = 0
          simp [aMat, uRepMat, mat2_mul]
        rw [wNorm, h00, h01, h10, h11]
        have hkm : (p : ℝ) ^ k ≤ (p : ℝ) ^ m := pow_le_pow_right₀ hp1.le (Nat.le_succ k)
        have h10_le : (p : ℝ) ^ (-(m : ℤ)) ≤ (p : ℝ) ^ m := by
          rw [zpow_neg, zpow_natCast]
          exact (inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le)).trans (one_le_pow₀ hp1.le)
        rw [max_eq_left hkm, max_eq_left (zpow_nonneg hp_pos.le _), max_eq_left h10_le]
      let j0 : Fin p := ⟨0, hp.out.pos⟩
      have hsplit : ∑ j : Fin p, Φ (aMat p (-(m : ℤ)) * (uRep p j).1) =
          Φ (aMat p (-(k : ℤ))) + ((p : ℂ) - 1) * Φ (aMat p (-(m : ℤ))) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        rw [hΦ_eq_of_wNorm _ k hj0]
        congr 1
        have hrest : ∀ j ∈ Finset.univ.erase j0,
            Φ (aMat p (-(m : ℤ)) * (uRep p j).1) = Φ (aMat p (-(m : ℤ))) := by
          intro j hj
          have hjne : j.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hj).1 (Fin.ext h0)
          exact hΦ_eq_of_wNorm _ m (hj_pos j hjne)
        rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hp.out.pos, Nat.cast_one]
      rw [hsplit, ih, zero_add] at hrec
      have hmul : (p : ℂ) * Φ (aMat p (-(m : ℤ))) = 0 := by linear_combination hrec
      exact (mul_eq_zero.mp hmul).resolve_left hp_ne
  obtain ⟨m, hm⟩ := exists_nat_wNorm_eq p g
  have hΦg : Φ g = 0 := (hΦ_eq_of_wNorm g m hm).trans (hΦ_zero m)
  exact fixedBy_K₁_eq_zero_of_eval_one p
    (avg_mem_fixedBy (ρInd p) (isSmooth_ρInd p) (K₁ p) (isCompact_K₁ p) (ρInd p g (f₀ p))) hΦg

/-- The `K₀`-spherical irreducible summand `Vplus p = span_ℂ {g · f₀}` of `ind_B^G χ`. -/
noncomputable def Vplus : Submodule ℂ (Vind p) :=
  Submodule.span ℂ (Set.range fun g : G p => ρInd p g (f₀ p))

lemma f₀_mem_Vplus : f₀ p ∈ Vplus p :=
  Submodule.subset_span ⟨1, by simp⟩

lemma isStable_Vplus : IsStable (ρInd p) (Vplus p) := by
  intro g w hw
  refine Submodule.span_induction (p := fun v _ => ρInd p g v ∈ Vplus p) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨h, rfl⟩
    have : ρInd p g (ρInd p h (f₀ p)) = ρInd p (g * h) (f₀ p) := by
      rw [map_mul, Module.End.mul_apply]
    rw [this]
    exact Submodule.subset_span ⟨g * h, rfl⟩
  · simp
  · intro a b _ _ ha hb; rw [map_add]; exact (Vplus p).add_mem ha hb
  · intro c a _ ha; rw [map_smul]; exact (Vplus p).smul_mem c ha

noncomputable def XplusCRep : CRep (G p) where
  V := Vplus p
  instACG := inferInstance
  instMod := inferInstance
  ρ :=
    { toFun := fun g =>
        { toFun := fun v => ⟨ρInd p g v.1, isStable_Vplus p g v.1 v.2⟩
          map_add' := fun a b => by ext1; exact map_add (ρInd p g) a.1 b.1
          map_smul' := fun c a => by ext1; exact map_smul (ρInd p g) c a.1 }
      map_one' := by ext v x; simp
      map_mul' := fun g₁ g₂ => by
        ext v x
        change ((ρInd p (g₁ * g₂)) v.1).1 x = ((ρInd p g₁) ((ρInd p g₂) v.1)).1 x
        rw [map_mul, Module.End.mul_apply] }

lemma isSmooth_Xplus : IsSmooth (XplusCRep p).ρ := by
  intro v
  have heq : {g : G p | (XplusCRep p).ρ g v = v} = {g : G p | ρInd p g v.1 = v.1} := by
    ext g
    exact Subtype.ext_iff
  rw [heq]
  exact isSmooth_ρInd p v.1

lemma isAdmissible_Xplus : IsAdmissible (XplusCRep p).ρ := by
  intro K hKo _hKc
  let : CompactSpace (K₀ p) := isCompact_iff_compactSpace.mp (isCompact_K₀ p)
  let U : Subgroup (K₀ p) := K.subgroupOf (K₀ p)
  have hUo : IsOpen (U : Set (K₀ p)) := hKo.preimage continuous_subtype_val
  have : Finite (K₀ p ⧸ U) := finite_quotient_of_isOpen U hUo
  let res : fixedBy (XplusCRep p).ρ K →ₗ[ℂ] ((K₀ p ⧸ U) → ℂ) :=
    { toFun := fun f q => Quotient.liftOn' q (fun k : K₀ p => f.1.1.1 k.1) (by
        intro k₁ k₂ hrel
        have hmemU : k₁⁻¹ * k₂ ∈ U := QuotientGroup.leftRel_apply.mp hrel
        have hmem : (k₁⁻¹ * k₂).1 ∈ K := hmemU
        have hfix := congrFun (congrArg (fun v : (XplusCRep p).V => v.1.1)
          (f.2 (k₁⁻¹ * k₂).1 hmem)) k₁.1
        change f.1.1.1 (k₁.1 * (k₁⁻¹ * k₂).1) = f.1.1.1 k₁.1 at hfix
        have hmul : k₁.1 * (k₁⁻¹ * k₂).1 = k₂.1 := by simp
        rw [hmul] at hfix
        exact hfix.symm)
      map_add' := fun _ _ => by
        ext q; induction q using QuotientGroup.induction_on with | H _ => rfl
      map_smul' := fun _ _ => by
        ext q; induction q using QuotientGroup.induction_on with | H _ => rfl }
  have hres_inj : Function.Injective res := by
    intro f₁ f₂ heq
    apply Subtype.ext; apply Subtype.ext; ext g
    obtain ⟨r, b, k, hk, rfl⟩ := iwasawa_K₀ p g
    have hk_eq : f₁.1.1.1 k = f₂.1.1.1 k := congrFun heq ((⟨k, hk⟩ : K₀ p) : K₀ p ⧸ U)
    change f₁.1.1.1 (upper p _ b * k) = f₂.1.1.1 (upper p _ b * k)
    rw [f₁.1.1.2.1, f₂.1.1.2.1, hk_eq]
  exact FiniteDimensional.of_injective res hres_inj

lemma avg_K₁_eq_zero_on_Vplus {v : Vind p} (hv : v ∈ Vplus p) :
    avg (ρInd p) (isSmooth_ρInd p) (K₁ p) (isCompact_K₁ p) v = 0 := by
  refine Submodule.span_induction (p := fun w _ =>
      avg (ρInd p) (isSmooth_ρInd p) (K₁ p) (isCompact_K₁ p) w = 0) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨g, rfl⟩; exact avg_K₁_translate_f₀_eq_zero p g
  · exact map_zero _
  · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
  · intro c a _ ha; rw [map_smul, ha, smul_zero]

lemma finrank_Xplus_K₁ : Module.finrank ℂ (fixedBy (XplusCRep p).ρ (K₁ p)) = 0 := by
  have hbot : fixedBy (XplusCRep p).ρ (K₁ p) = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    have hv1 : v.1 ∈ fixedBy (ρInd p) (K₁ p) := fun k hk => congrArg Subtype.val (hv k hk)
    have h0 : v.1 = 0 := by
      rw [← avg_eq_self_of_mem_fixedBy (ρInd p) (isSmooth_ρInd p) (K₁ p) (isCompact_K₁ p) hv1]
      exact avg_K₁_eq_zero_on_Vplus p v.2
    exact Subtype.ext h0
  rw [hbot, finrank_bot]

lemma finrank_Xplus_K₀ : Module.finrank ℂ (fixedBy (XplusCRep p).ρ (K₀ p)) = 1 := by
  let v₀ : fixedBy (XplusCRep p).ρ (K₀ p) :=
    ⟨⟨f₀ p, f₀_mem_Vplus p⟩, fun k hk => Subtype.ext (f₀_mem_fixedBy_K₀ p k hk)⟩
  let e : ℂ ≃ₗ[ℂ] fixedBy (XplusCRep p).ρ (K₀ p) :=
    { toFun := fun c => c • v₀
      invFun := fun v => v.1.1.1 1
      map_add' := fun a b => add_smul a b v₀
      map_smul' := fun c a => by simp [smul_smul]
      left_inv := fun c => by
        change c * (f₀ p).1 1 = c
        rw [f₀_eval_one, mul_one]
      right_inv := fun v => by
        apply Subtype.ext
        apply Subtype.ext
        have hv1 : v.1.1 ∈ fixedBy (ρInd p) (K₀ p) := fun k hk => congrArg Subtype.val (v.2 k hk)
        exact (fixedBy_K₀_eq_smul_f₀ p hv1).symm }
  rw [← e.finrank_eq, Module.finrank_self]

/-- Key local constancy calculation on `I`: for large `n`, `(avg_I (aMat n · w)) 1 = (-p⁻¹)^n w(1)`. -/
lemma avg_I_aMat_eval_one (w : Vind p) :
    ∃ n : ℕ, (avg (ρInd p) (isSmooth_ρInd p) (I p) (isCompact_I p) (ρInd p (aMat p n) w)).1 1 =
      (-(p : ℂ)⁻¹) ^ n * w.1 1 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero p
  have hp_pos : (0 : ℝ) < (p : ℝ) := padic_p_pos p
  have hp1 : (1 : ℝ) < (p : ℝ) := padic_p_gt_one p
  -- Continuous map `γ(t) = [[1, 0], [t, 1]]` sends `0 ↦ 1`.
  let γ : ℚ_[p] → G p := fun t => ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two_of]⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
    fin_cases i <;> fin_cases j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const
  have hopen : IsOpen (γ ⁻¹' (stab (ρInd p) w : Set (G p))) :=
    (isOpen_stab (isSmooth_ρInd p) w).preimage hγ_cont
  have h0_mem : (0 : ℚ_[p]) ∈ γ ⁻¹' (stab (ρInd p) w : Set (G p)) := by
    have hγ0 : γ 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [γ]
    change γ 0 ∈ stab (ρInd p) w
    rw [hγ0]
    exact (stab (ρInd p) w).one_mem
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε_pos (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨n, ?_⟩
  have hconst : ∀ h : I p, (ρInd p (aMat p n) w).1 h.1 = (-(p : ℂ)⁻¹) ^ n * w.1 1 := by
    intro h
    obtain ⟨hh0, hh01⟩ := (mem_I_iff p h.1).mp h.2
    have hdet : h.1.1 0 0 * h.1.1 1 1 - h.1.1 0 1 * h.1.1 1 0 = 1 := by
      have hd := h.1.2; rwa [Matrix.det_fin_two] at hd
    have hd1 : ‖h.1.1 1 1‖ = 1 := by
      have h0110 : ‖h.1.1 0 1 * h.1.1 1 0‖ ≤ (p : ℝ)⁻¹ := by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hh0 1 0) |>.trans hh01
      have h0011_ge : 1 ≤ ‖h.1.1 0 0 * h.1.1 1 1‖ := by
        have h1 : (1 : ℝ) ≤ max ‖h.1.1 0 0 * h.1.1 1 1‖ ‖h.1.1 0 1 * h.1.1 1 0‖ := by
          calc (1 : ℝ) = ‖(1 : ℚ_[p])‖ := by simp
            _ = ‖h.1.1 0 0 * h.1.1 1 1 - h.1.1 0 1 * h.1.1 1 0‖ := by rw [hdet]
            _ ≤ max _ _ := padic_norm_sub_le_max p _ _
        have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
        rcases max_choice ‖h.1.1 0 0 * h.1.1 1 1‖ ‖h.1.1 0 1 * h.1.1 1 0‖ with hm | hm
        · linarith
        · linarith
      rw [norm_mul] at h0011_ge
      have h11_ge : 1 ≤ ‖h.1.1 1 1‖ := by
        have := mul_le_of_le_one_left (norm_nonneg (h.1.1 1 1)) (hh0 0 0)
        linarith
      exact le_antisymm (hh0 1 1) h11_ge
    have hd_ne : h.1.1 1 1 ≠ 0 := norm_pos_iff.mp (by linarith)
    let u_val : ℚ_[p] := (h.1.1 1 1)⁻¹ * (p : ℚ_[p]) ^ (n : ℤ)
    have hu_ne : u_val ≠ 0 := mul_ne_zero (inv_ne_zero hd_ne) (zpow_ne_zero n hp0)
    let u : ℚ_[p]ˣ := Units.mk0 u_val hu_ne
    let y : ℚ_[p] := h.1.1 0 1 * (p : ℚ_[p]) ^ (-(n : ℤ))
    let t : ℚ_[p] := (p : ℚ_[p]) ^ (2 * n) * (h.1.1 1 0 / h.1.1 1 1)
    have hfac : h.1 * aMat p n = upper p u y * γ t := by
      ext i j
      fin_cases i <;> fin_cases j
      · change (h.1.1 * (aMat p n).1) 0 0 = ((upper p u y).1 * (γ t).1) 0 0
        simp only [mat2_mul, aMat, upper, γ, u, u_val, y, t, Units.val_mk0, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          zpow_neg, zpow_natCast]
        have h2n : (p : ℚ_[p]) ^ (2 * n) = (p : ℚ_[p]) ^ n * (p : ℚ_[p]) ^ n := by
          rw [two_mul, pow_add]
        rw [h2n]
        field_simp [hd_ne, pow_ne_zero n hp0]
        linear_combination (p : ℚ_[p]) ^ n * hdet
      · change (h.1.1 * (aMat p n).1) 0 1 = ((upper p u y).1 * (γ t).1) 0 1
        simp only [mat2_mul, aMat, upper, γ, u, u_val, y, t, Units.val_mk0, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      · change (h.1.1 * (aMat p n).1) 1 0 = ((upper p u y).1 * (γ t).1) 1 0
        simp only [mat2_mul, aMat, upper, γ, u, u_val, y, t, Units.val_mk0, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Units.val_inv_eq_inv_val, zpow_neg, zpow_natCast]
        have h2n : (p : ℚ_[p]) ^ (2 * n) = (p : ℚ_[p]) ^ n * (p : ℚ_[p]) ^ n := by
          rw [two_mul, pow_add]
        rw [h2n]
        field_simp [hd_ne, pow_ne_zero n hp0]
        ring
      · change (h.1.1 * (aMat p n).1) 1 1 = ((upper p u y).1 * (γ t).1) 1 1
        simp only [mat2_mul, aMat, upper, γ, u, u_val, y, t, Units.val_mk0, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Units.val_inv_eq_inv_val, zpow_neg, zpow_natCast]
        field_simp [hd_ne, pow_ne_zero n hp0]
        ring
    have ht_lt : ‖t‖ < ε := by
      rw [show ‖t‖ = (p : ℝ)⁻¹ ^ (2 * n) * ‖h.1.1 1 0‖ by
        simp only [t, norm_mul, norm_div, hd1, div_one, padic_norm_pow_p, zpow_neg, zpow_natCast,
          inv_pow]]
      have h1 : (p : ℝ)⁻¹ ^ (2 * n) * ‖h.1.1 1 0‖ ≤ (p : ℝ)⁻¹ ^ (2 * n) :=
        mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr hp_pos.le) _) (hh0 1 0)
      have h2 : (p : ℝ)⁻¹ ^ (2 * n) ≤ (p : ℝ)⁻¹ ^ n :=
        pow_le_pow_of_le_one (inv_nonneg.mpr hp_pos.le) (inv_le_one_of_one_le₀ hp1.le) (by omega)
      linarith
    have hγt_stab : γ t ∈ stab (ρInd p) w :=
      hball (by simpa [Metric.mem_ball, dist_zero_right] using ht_lt)
    have hw_γt : w.1 (γ t) = w.1 1 := by
      have := congrFun (congrArg Subtype.val hγt_stab) 1
      simpa [ρInd] using this
    have hδu : δχ p u = (-(p : ℂ)⁻¹) ^ n := by
      let u₁ : ℚ_[p]ˣ := Units.mk0 (h.1.1 1 1)⁻¹ (inv_ne_zero hd_ne)
      let u₂ : ℚ_[p]ˣ := Units.mk0 ((p : ℚ_[p]) ^ (n : ℤ)) (zpow_ne_zero n hp0)
      have hu_eq : u = u₁ * u₂ := by ext; rfl
      rw [hu_eq, δχ_mul, δχ_eq_one_of_norm_eq_one p u₁ (by simp [u₁, hd1]), one_mul,
        δχ_zpow_p, zpow_natCast]
    change w.1 (h.1 * aMat p n) = _
    rw [hfac, w.2.1, hw_γt, hδu]
  -- Evaluate `avg_I (ρInd (aMat p n) w)` at `1` via `avgAux`.
  let : CompactSpace (I p) := isCompact_iff_compactSpace.mp (isCompact_I p)
  let f := ρInd p (aMat p n) w
  let N : Subgroup (I p) := (stab (ρInd p) f).subgroupOf (I p)
  let : Finite (I p ⧸ N) :=
    finite_quotient_of_isOpen N ((isOpen_stab (isSmooth_ρInd p) f).preimage continuous_subtype_val)
  let : Fintype (I p ⧸ N) := Fintype.ofFinite (I p ⧸ N)
  change (avgAux (ρInd p) (I p) N f le_rfl).1 1 = (-(p : ℂ)⁻¹) ^ n * w.1 1
  unfold avgAux
  have hval : ∀ q : I p ⧸ N,
      (Quotient.liftOn' q (fun k : I p => ρInd p k.1 f) (by
        intro k₁ k₂ hrel
        have hst : ρInd p (k₁⁻¹ * k₂).1 f = f := QuotientGroup.leftRel_apply.mp hrel
        calc ρInd p k₁.1 f = ρInd p k₁.1 (ρInd p (k₁⁻¹ * k₂).1 f) := by rw [hst]
          _ = ρInd p (k₁.1 * (k₁.1⁻¹ * k₂.1)) f := by rw [← Module.End.mul_apply, ← map_mul]; rfl
          _ = ρInd p k₂.1 f := by rw [mul_inv_cancel_left])).1 1 =
      (-(p : ℂ)⁻¹) ^ n * w.1 1 := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H h =>
      change f.1 (1 * h.1) = _
      rw [one_mul]
      exact hconst h
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Submodule.coe_sum, Finset.sum_apply,
    hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  have hcard_pos : 0 < Fintype.card (I p ⧸ N) := Fintype.card_pos_iff.mpr ⟨((1 : I p) : I p ⧸ N)⟩
  have hcard_ne : (Fintype.card (I p ⧸ N) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]

lemma isIrreducible_Xplus : OMA.S_mo_386058.IsIrreducible (XplusCRep p).ρ := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨⟨f₀ p, f₀_mem_Vplus p⟩, 0, ?_⟩⟩
    intro h0
    have h1 := congrFun (congrArg (fun v : (XplusCRep p).V => v.1.1) h0) 1
    change (f₀ p).1 1 = 0 at h1
    rw [f₀_eval_one] at h1
    exact one_ne_zero h1
  · intro W hW
    by_cases hbot : W = ⊥
    · left; exact hbot
    · right
      rw [eq_top_iff]
      obtain ⟨w, hwW, hw_ne⟩ : ∃ w ∈ W, w ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hw_fun_ne : w.1.1 ≠ 0 := fun h0 => hw_ne (Subtype.ext (Subtype.ext h0))
      obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G p, w.1.1 g₀ ≠ 0 := by
        by_contra h; push Not at h; exact hw_fun_ne (funext h)
      let w' : (XplusCRep p).V := (XplusCRep p).ρ g₀ w
      have hw'W : w' ∈ W := hW g₀ w hwW
      have hw'1 : w'.1.1 1 ≠ 0 := by
        change w.1.1 (1 * g₀) ≠ 0
        rwa [one_mul]
      obtain ⟨n, hn⟩ := avg_I_aMat_eval_one p w'.1
      let u : (XplusCRep p).V := (XplusCRep p).ρ (aMat p n) w'
      have huW : u ∈ W := hW (aMat p n) w' hw'W
      let v : (XplusCRep p).V := avg (XplusCRep p).ρ (isSmooth_Xplus p) (K₀ p) (isCompact_K₀ p) u
      have hvW : v ∈ W := avg_mem_of_isStable (XplusCRep p).ρ (isSmooth_Xplus p) (K₀ p)
        (isCompact_K₀ p) W hW huW
      have hv_coe : v.1 = avg (ρInd p) (isSmooth_ρInd p) (K₀ p) (isCompact_K₀ p) u.1 :=
        map_avg_of_equivariant (XplusCRep p).ρ (isSmooth_Xplus p) (ρInd p) (isSmooth_ρInd p)
          (K₀ p) (isCompact_K₀ p) (Vplus p).subtype (fun _ _ => rfl) u
      have hu1_eq : u.1 = ρInd p (aMat p n) w'.1 := rfl
      have hK₁0 : (avg (ρInd p) (isSmooth_ρInd p) (K₁ p) (isCompact_K₁ p) u.1).1 1 = 0 := by
        rw [avg_K₁_eq_zero_on_Vplus p u.2]; rfl
      have hmagic := avg_K₀_add_avg_K₁_eval_one p u.1
      rw [hK₁0, add_zero, hu1_eq, hn] at hmagic
      set c : ℂ := v.1.1 1
      have hc_ne : c ≠ 0 := by
        dsimp only [c]
        rw [hv_coe, hu1_eq, hmagic]
        exact mul_ne_zero (pow_ne_zero n (neg_inv_p_ne_zero p)) hw'1
      let f₀V : (XplusCRep p).V := ⟨f₀ p, f₀_mem_Vplus p⟩
      have hv_eq_smul : v = c • f₀V := by
        apply Subtype.ext
        have hv_fix : v.1 ∈ fixedBy (ρInd p) (K₀ p) := by
          rw [hv_coe]
          exact avg_mem_fixedBy (ρInd p) (isSmooth_ρInd p) (K₀ p) (isCompact_K₀ p) u.1
        exact fixedBy_K₀_eq_smul_f₀ p hv_fix
      have hf₀W : f₀V ∈ W := by
        have hsm : c⁻¹ • v ∈ W := W.smul_mem c⁻¹ hvW
        rw [hv_eq_smul, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hsm
        exact hsm
      intro x _
      have hx_mem : x.1 ∈ Vplus p := x.2
      refine Submodule.span_induction (p := fun y hy => (⟨y, hy⟩ : (XplusCRep p).V) ∈ W) ?_ ?_ ?_ ?_ hx_mem
      · rintro _ ⟨g, rfl⟩
        exact hW g f₀V hf₀W
      · exact W.zero_mem
      · intro a b ha hb hWa hWb
        exact W.add_mem hWa hWb
      · intro c a ha hWa
        exact W.smul_mem c hWa

lemma hasFiniteLength_of_isIrreducible {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (G p) V} (hirr : OMA.S_mo_386058.IsIrreducible ρ) :
    HasFiniteLength ρ := by
  refine ⟨1, fun i => if i = 0 then ⊥ else ⊤, ?_, rfl, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs
    · intro g w hw
      rw [Submodule.mem_bot] at hw ⊢
      rw [hw, map_zero]
    · intro g w _; trivial
  · simp
  · intro i
    fin_cases i
    refine ⟨?_, ?_⟩
    · show (⊥ : Submodule ℂ V) < ⊤
      have : Nontrivial V := hirr.1
      exact bot_lt_top
    · intro W hW _ _
      exact hirr.2 W hW

noncomputable def Xplus : RepG p :=
  ⟨XplusCRep p,
    isSmooth_Xplus p,
    isAdmissible_Xplus p,
    hasFiniteLength_of_isIrreducible p (isIrreducible_Xplus p)⟩

lemma psi_Xplus : psi p (cls p (Xplus p)) = 1 := by
  rw [psi_cls]
  have h0 : Module.finrank ℂ (fixedBy (Xplus p).1.ρ (K₀ p)) = 1 := finrank_Xplus_K₀ p
  have h1 : Module.finrank ℂ (fixedBy (Xplus p).1.ρ (K₁ p)) = 0 := finrank_Xplus_K₁ p
  rw [h0, h1]
  norm_num

end ClaimC

section MainDisproof

lemma disproof_for_prime (p : ℕ) [Fact p.Prime] :
    Submodule.span ℚ ((fun x : Groth p => (1 : ℚ) ⊗ₜ[ℤ] x) '' S p) ≠ ⊤ := by
  intro htop
  have hle : Submodule.span ℚ ((fun x : Groth p => (1 : ℚ) ⊗ₜ[ℤ] x) '' S p) ≤
      LinearMap.ker (psiQ p) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, psiQ_tmul, one_mul]
    obtain ⟨X, rfl, ⟨σ, _, _, hiso⟩ | hds⟩ := hx
    · rw [psi_eq_zero_of_isIsoToInd p X σ hiso]; simp
    · rw [psi_eq_zero_of_isDiscreteSeries p X hds]; simp
  rw [htop] at hle
  have hmem : ((1 : ℚ) ⊗ₜ[ℤ] cls p (Xplus p)) ∈ LinearMap.ker (psiQ p) := hle trivial
  rw [LinearMap.mem_ker, psiQ_tmul, psi_Xplus p] at hmem
  norm_num at hmem

end MainDisproof

end MO386058Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386058.main) := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact MO386058Disproof.disproof_for_prime 2 (h 2)

