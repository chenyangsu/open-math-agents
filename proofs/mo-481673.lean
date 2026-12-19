import OMAStatements.S_mo_481673

/-!
Proof of MathOverflow 481673: Two Bring quintic formulas using Jacobi theta_3 and theta_4,
and their exact structural connection under tau |-> tau + 1.
-/

open Complex UpperHalfPlane ModularForm Filter Topology
open scoped Real MatrixGroups ModularGroup Manifold

namespace OMA.P_mo_481673

open OMA.S_mo_481673

/-! ### Section 1: Basic theta-function identities, functional equations, and lattice bijections -/

lemma natAbs_sq_cast_complex (m : ℤ) : ((m.natAbs ^ 2 : ℕ) : ℂ) = (m : ℂ) ^ 2 := by
  have h1 : (m.natAbs : ℤ) ^ 2 = m ^ 2 := Int.natAbs_sq m
  have h2 : (((m.natAbs : ℤ) ^ 2 : ℤ) : ℂ) = ((m ^ 2 : ℤ) : ℂ) := congrArg Int.cast h1
  rw [Int.cast_pow, Int.cast_natCast, Int.cast_pow] at h2
  rw [Nat.cast_pow]
  exact h2

lemma norm_nome (τ : ℍ) : ‖nome τ‖ = Real.exp (-Real.pi * τ.im) := by
  rw [nome, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]

lemma norm_nome_lt_one (τ : ℍ) : ‖nome τ‖ < 1 := by
  rw [norm_nome, Real.exp_lt_one_iff]
  have hτ : 0 < τ.im := τ.2
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

lemma neg_one_pow_natAbs_sq (m : ℤ) : (-1 : ℂ) ^ (m.natAbs ^ 2) = (-1 : ℂ) ^ m := by
  have hpar : Even (m.natAbs ^ 2) ↔ Even m.natAbs := by
    simp [Nat.even_pow]
  have h1 : (-1 : ℂ) ^ (m.natAbs ^ 2) = (-1 : ℂ) ^ m.natAbs := by
    by_cases h : Even m.natAbs
    · rw [(hpar.mpr h).neg_one_pow, h.neg_one_pow]
    · rw [Nat.not_even_iff_odd] at h
      have h' : Odd (m.natAbs ^ 2) := by
        rw [← Nat.not_even_iff_odd]
        exact fun he => (Nat.not_even_iff_odd.mpr h) (hpar.mp he)
      rw [h'.neg_one_pow, h.neg_one_pow]
  rw [h1]
  cases Int.natAbs_eq m with
  | inl hm =>
    conv_rhs => rw [hm]
    rw [zpow_natCast]
  | inr hm =>
    conv_rhs => rw [hm]
    rw [zpow_neg, zpow_natCast]
    by_cases h : Even m.natAbs
    · simp [h.neg_one_pow]
    · rw [Nat.not_even_iff_odd] at h
      simp [h.neg_one_pow]

lemma theta4_eq_theta3_neg (z : ℂ) : theta4 z = theta3 (-z) := by
  unfold theta4 theta3
  refine tsum_congr fun m => ?_
  rw [show (-z) = (-1 : ℂ) * z by ring, mul_pow, neg_one_pow_natAbs_sq]

lemma nome_pow_natAbs_sq (τ : ℍ) (m : ℤ) :
    nome τ ^ (m.natAbs ^ 2) = Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ)) := by
  rw [nome, ← Complex.exp_nat_mul]
  congr 1
  rw [natAbs_sq_cast_complex]
  ring

lemma theta3_nome (τ : ℍ) : theta3 (nome τ) = jacobiTheta (τ : ℂ) := by
  unfold theta3 jacobiTheta
  exact tsum_congr (nome_pow_natAbs_sq τ)

lemma nome_one_vadd (τ : ℍ) : nome ((1 : ℝ) +ᵥ τ) = -nome τ := by
  rw [nome, nome, UpperHalfPlane.coe_vadd]
  have h : Real.pi * Complex.I * ((1 : ℝ) + (τ : ℂ)) =
      Real.pi * Complex.I + Real.pi * Complex.I * (τ : ℂ) := by push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

lemma nome_two_vadd (τ : ℍ) : nome ((2 : ℝ) +ᵥ τ) = nome τ := by
  have h2 : ((2 : ℝ) +ᵥ τ) = (1 : ℝ) +ᵥ ((1 : ℝ) +ᵥ τ) := by
    ext; simp [UpperHalfPlane.coe_vadd]; ring
  rw [h2, nome_one_vadd, nome_one_vadd, neg_neg]

lemma theta4_nome (τ : ℍ) : theta4 (nome τ) = jacobiTheta (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) := by
  rw [theta4_eq_theta3_neg, ← nome_one_vadd, theta3_nome]

lemma theta3_nome_two_vadd (τ : ℍ) : theta3 (nome ((2 : ℝ) +ᵥ τ)) = theta3 (nome τ) := by
  rw [nome_two_vadd]

lemma theta4_nome_two_vadd (τ : ℍ) : theta4 (nome ((2 : ℝ) +ᵥ τ)) = theta4 (nome τ) := by
  rw [nome_two_vadd]

lemma theta4_nome_one_vadd (τ : ℍ) : theta4 (nome ((1 : ℝ) +ᵥ τ)) = theta3 (nome τ) := by
  rw [nome_one_vadd, theta4_eq_theta3_neg, neg_neg]

lemma theta3_nome_one_vadd (τ : ℍ) : theta3 (nome ((1 : ℝ) +ᵥ τ)) = theta4 (nome τ) := by
  rw [nome_one_vadd, ← theta4_eq_theta3_neg]

lemma theta2_eq_jacobiTheta₂ (τ : ℍ) :
    theta2 τ = Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) * jacobiTheta₂ ((τ : ℂ) / 2) τ := by
  unfold theta2 jacobiTheta₂
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

lemma jacobiTheta₂_neg_left (z τ : ℂ) : jacobiTheta₂ (-z) τ = jacobiTheta₂ z τ := by
  unfold jacobiTheta₂
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m => ?_
  simp only [Equiv.neg_apply, jacobiTheta₂_term, Int.cast_neg]
  congr 1
  ring

lemma jacobiTheta₂_half (τ : ℍ) : jacobiTheta₂ (1 / 2 : ℂ) τ = theta4 (nome τ) := by
  unfold jacobiTheta₂ theta4
  refine tsum_congr fun m => ?_
  rw [jacobiTheta₂_term, nome_pow_natAbs_sq]
  have h1 : 2 * Real.pi * Complex.I * (m : ℂ) * (1 / 2 : ℂ) +
      Real.pi * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ) =
      (m : ℂ) * (Real.pi * Complex.I) + Real.pi * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ) := by ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]

lemma neg_I_mul_coe_ne_zero (τ : ℍ) : (-Complex.I * (τ : ℂ)) ≠ 0 := by
  apply mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
  exact UpperHalfPlane.ne_zero τ

lemma neg_I_mul_coe_re_pos (τ : ℍ) : 0 < (-Complex.I * (τ : ℂ)).re := by
  simpa [Complex.mul_re] using τ.2

lemma coe_S_smul (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by
  rw [UpperHalfPlane.modular_S_smul]
  simp

lemma theta2_S_smul (τ : ℍ) :
    theta2 (ModularGroup.S • τ) = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * theta4 (nome τ) := by
  have hfe := jacobiTheta₂_functional_equation (1 / 2 : ℂ) (τ : ℂ)
  rw [jacobiTheta₂_half] at hfe
  have hS : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := coe_S_smul τ
  have hS2 : (-1 : ℂ) / (τ : ℂ) = ((ModularGroup.S • τ : ℍ) : ℂ) := by
    rw [hS, neg_div, one_div]
  have hz : (1 / 2 : ℂ) / (τ : ℂ) = -(((ModularGroup.S • τ : ℍ) : ℂ) / 2) := by
    rw [hS]; ring
  have hexp : -(Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) ^ 2 / (τ : ℂ) =
      Real.pi * Complex.I * ((ModularGroup.S • τ : ℍ) : ℂ) / 4 := by
    rw [hS]; ring
  rw [hS2, hz, jacobiTheta₂_neg_left, hexp, mul_assoc, ← theta2_eq_jacobiTheta₂] at hfe
  have hpow : (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl (neg_I_mul_coe_ne_zero τ)
  rw [one_div] at hfe
  calc
    theta2 (ModularGroup.S • τ)
        = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
            (((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ))⁻¹ * theta2 (ModularGroup.S • τ)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpow, one_mul]
    _ = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * theta4 (nome τ) := by rw [← hfe]

lemma neg_I_mul_S_cpow_mul (τ : ℍ) :
    (-Complex.I * ((ModularGroup.S • τ : ℍ) : ℂ)) ^ (1 / 2 : ℂ) *
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) = 1 := by
  have hS : (-Complex.I * ((ModularGroup.S • τ : ℍ) : ℂ)) = (-Complex.I * (τ : ℂ))⁻¹ := by
    rw [coe_S_smul]
    have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
    field_simp [hτ, Complex.I_ne_zero]
    simp
  rw [hS]
  have hre : 0 < (-Complex.I * (τ : ℂ)).re := neg_I_mul_coe_re_pos τ
  have harg : (-Complex.I * (τ : ℂ)).arg ≠ Real.pi := by
    intro h
    have hle := Complex.arg_eq_pi_iff.mp h
    linarith
  rw [Complex.inv_cpow_eq_ite, if_neg harg]
  have hpow : (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl (neg_I_mul_coe_ne_zero τ)
  exact inv_mul_cancel₀ hpow

lemma S_smul_S_smul (τ : ℍ) : ModularGroup.S • (ModularGroup.S • τ) = τ := by
  ext
  rw [coe_S_smul, coe_S_smul]
  simp

lemma theta4_S_smul (τ : ℍ) :
    theta4 (nome (ModularGroup.S • τ)) = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * theta2 τ := by
  have h := theta2_S_smul (ModularGroup.S • τ)
  rw [S_smul_S_smul] at h
  calc
    theta4 (nome (ModularGroup.S • τ))
        = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
            ((-Complex.I * ((ModularGroup.S • τ : ℍ) : ℂ)) ^ (1 / 2 : ℂ) *
              theta4 (nome (ModularGroup.S • τ))) := by
          rw [← mul_assoc, mul_comm ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)),
            neg_I_mul_S_cpow_mul, one_mul]
    _ = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * theta2 τ := by rw [← h]

lemma theta2_one_vadd (τ : ℍ) :
    theta2 ((1 : ℝ) +ᵥ τ) = Complex.exp (Real.pi * Complex.I / 4) * theta2 τ := by
  unfold theta2
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [UpperHalfPlane.coe_vadd, ← Complex.exp_add]
  have h1 : Real.pi * Complex.I * ((m : ℂ) + 1 / 2) ^ 2 * ((1 : ℝ) + (τ : ℂ)) =
      (m * (m + 1) : ℤ) * (Real.pi * Complex.I) +
        (Real.pi * Complex.I / 4 + Real.pi * Complex.I * ((m : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hev : Even (m * (m + 1)) := Int.even_mul_succ_self m
  obtain ⟨k, hk⟩ := hev
  have hk' : m * (m + 1) = 2 * k := by omega
  rw [hk', zpow_mul]
  norm_num

lemma theta2_one_vadd_pow_four (τ : ℍ) : theta2 ((1 : ℝ) +ᵥ τ) ^ 4 = -theta2 τ ^ 4 := by
  rw [theta2_one_vadd, mul_pow, ← Complex.exp_nat_mul]
  have h : (4 : ℕ) * (Real.pi * Complex.I / 4) = Real.pi * Complex.I := by push_cast; ring
  rw [h, Complex.exp_pi_mul_I]
  ring

lemma theta2_two_vadd_pow_four (τ : ℍ) : theta2 ((2 : ℝ) +ᵥ τ) ^ 4 = theta2 τ ^ 4 := by
  have h2 : ((2 : ℝ) +ᵥ τ) = (1 : ℝ) +ᵥ ((1 : ℝ) +ᵥ τ) := by
    ext; simp [UpperHalfPlane.coe_vadd]; ring
  rw [h2, theta2_one_vadd_pow_four, theta2_one_vadd_pow_four, neg_neg]

/-! #### Summability helpers and Jacobi identity theta_2^4 + theta_4^4 = theta_3^4 -/

lemma summable_norm_theta3_term (τ : ℍ) :
    Summable fun m : ℤ => ‖Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ))‖ := by
  have h := (summable_jacobiTheta₂_term_iff 0 (τ : ℂ)).mpr τ.2
  refine h.norm.congr fun m => ?_
  simp [jacobiTheta₂_term]

lemma summable_norm_theta4_term (τ : ℍ) :
    Summable fun m : ℤ =>
      ‖(-1 : ℂ) ^ m * Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ))‖ := by
  refine (summable_norm_theta3_term τ).congr fun m => ?_
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]

lemma summable_norm_theta2_term (τ : ℍ) :
    Summable fun m : ℤ =>
      ‖Complex.exp (Real.pi * Complex.I * ((m : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))‖ := by
  have h := ((summable_jacobiTheta₂_term_iff ((τ : ℂ) / 2) (τ : ℂ)).mpr τ.2).norm.mul_left
    ‖Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4)‖
  refine h.congr fun m => ?_
  rw [← norm_mul, jacobiTheta₂_term, ← Complex.exp_add]
  congr 2
  ring

lemma tsum_pow_four {f : ℤ → ℂ} (hf : Summable fun m : ℤ => ‖f m‖) :
    (∑' m : ℤ, f m) ^ 4 =
      ∑' p : (ℤ × ℤ) × (ℤ × ℤ), f p.1.1 * f p.1.2 * f p.2.1 * f p.2.2 := by
  have h2n : Summable fun p : ℤ × ℤ => ‖f p.1 * f p.2‖ := by
    simpa [norm_mul] using hf.mul_of_nonneg hf (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have h2 : (∑' m : ℤ, f m) ^ 2 = ∑' p : ℤ × ℤ, f p.1 * f p.2 := by
    rw [sq, tsum_mul_tsum_of_summable_norm hf hf]
  calc
    (∑' m : ℤ, f m) ^ 4 = ((∑' m : ℤ, f m) ^ 2) ^ 2 := by ring
    _ = (∑' p : ℤ × ℤ, f p.1 * f p.2) * (∑' q : ℤ × ℤ, f q.1 * f q.2) := by rw [h2, sq]
    _ = ∑' p : (ℤ × ℤ) × (ℤ × ℤ), (f p.1.1 * f p.1.2) * (f p.2.1 * f p.2.2) :=
        tsum_mul_tsum_of_summable_norm h2n h2n
    _ = ∑' p : (ℤ × ℤ) × (ℤ × ℤ), f p.1.1 * f p.1.2 * f p.2.1 * f p.2.2 := by
        refine tsum_congr fun p => by ring

/-- Parity bijection between odd-sum and even-sum quadruples in Z^4 (for Jacobi's identity). -/
def oddToEvenQuad :
    {p : (ℤ × ℤ) × (ℤ × ℤ) // Odd (p.1.1 + p.1.2 + p.2.1 + p.2.2)} ≃
    {q : (ℤ × ℤ) × (ℤ × ℤ) // Even (q.1.1 + q.1.2 + q.2.1 + q.2.2)} where
  toFun p :=
    ⟨(((p.1.1.1 + p.1.1.2 + p.1.2.1 + p.1.2.2 - 1) / 2,
       (p.1.1.1 + p.1.1.2 - p.1.2.1 - p.1.2.2 - 1) / 2),
      ((p.1.1.1 - p.1.1.2 + p.1.2.1 - p.1.2.2 - 1) / 2,
       (p.1.1.1 - p.1.1.2 - p.1.2.1 + p.1.2.2 - 1) / 2)), by
      rcases p with ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨k, hk⟩⟩
      simp only at hk
      refine ⟨a - 1, ?_⟩
      simp only
      omega⟩
  invFun q :=
    ⟨(((q.1.1.1 + q.1.1.2 + q.1.2.1 + q.1.2.2) / 2 + 1,
       (q.1.1.1 + q.1.1.2 - q.1.2.1 - q.1.2.2) / 2),
      ((q.1.1.1 - q.1.1.2 + q.1.2.1 - q.1.2.2) / 2,
       (q.1.1.1 - q.1.1.2 - q.1.2.1 + q.1.2.2) / 2)), by
      rcases q with ⟨⟨⟨w, x⟩, ⟨y, z⟩⟩, ⟨k, hk⟩⟩
      simp only at hk
      refine ⟨w, ?_⟩
      simp only
      omega⟩
  left_inv p := by
    rcases p with ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨k, hk⟩⟩
    simp only at hk
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    omega
  right_inv q := by
    rcases q with ⟨⟨⟨w, x⟩, ⟨y, z⟩⟩, ⟨k, hk⟩⟩
    simp only at hk
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    omega

lemma oddToEvenQuad_sq_sum (p : {p : (ℤ × ℤ) × (ℤ × ℤ) // Odd (p.1.1 + p.1.2 + p.2.1 + p.2.2)}) :
    (((oddToEvenQuad p).1.1.1 : ℂ) + 1 / 2) ^ 2 + (((oddToEvenQuad p).1.1.2 : ℂ) + 1 / 2) ^ 2 +
      (((oddToEvenQuad p).1.2.1 : ℂ) + 1 / 2) ^ 2 + (((oddToEvenQuad p).1.2.2 : ℂ) + 1 / 2) ^ 2 =
      (p.1.1.1 : ℂ) ^ 2 + (p.1.1.2 : ℂ) ^ 2 + (p.1.2.1 : ℂ) ^ 2 + (p.1.2.2 : ℂ) ^ 2 := by
  rcases p with ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨k, hk⟩⟩
  simp only at hk
  have h1 : (2 * ((a + b + c + d - 1) / 2) : ℤ) = a + b + c + d - 1 := by omega
  have h2 : (2 * ((a + b - c - d - 1) / 2) : ℤ) = a + b - c - d - 1 := by omega
  have h3 : (2 * ((a - b + c - d - 1) / 2) : ℤ) = a - b + c - d - 1 := by omega
  have h4 : (2 * ((a - b - c + d - 1) / 2) : ℤ) = a - b - c + d - 1 := by omega
  have hc1 : (2 : ℂ) * (((a + b + c + d - 1) / 2 : ℤ) : ℂ) = a + b + c + d - 1 := by
    exact_mod_cast h1
  have hc2 : (2 : ℂ) * (((a + b - c - d - 1) / 2 : ℤ) : ℂ) = a + b - c - d - 1 := by
    exact_mod_cast h2
  have hc3 : (2 : ℂ) * (((a - b + c - d - 1) / 2 : ℤ) : ℂ) = a - b + c - d - 1 := by
    exact_mod_cast h3
  have hc4 : (2 : ℂ) * (((a - b - c + d - 1) / 2 : ℤ) : ℂ) = a - b - c + d - 1 := by
    exact_mod_cast h4
  dsimp [oddToEvenQuad]
  have g1 : (((a + b + c + d - 1) / 2 : ℤ) : ℂ) + 1 / 2 = ((a : ℂ) + b + c + d) / 2 := by
    linear_combination hc1 / 2
  have g2 : (((a + b - c - d - 1) / 2 : ℤ) : ℂ) + 1 / 2 = ((a : ℂ) + b - c - d) / 2 := by
    linear_combination hc2 / 2
  have g3 : (((a - b + c - d - 1) / 2 : ℤ) : ℂ) + 1 / 2 = ((a : ℂ) - b + c - d) / 2 := by
    linear_combination hc3 / 2
  have g4 : (((a - b - c + d - 1) / 2 : ℤ) : ℂ) + 1 / 2 = ((a : ℂ) - b - c + d) / 2 := by
    linear_combination hc4 / 2
  rw [g1, g2, g3, g4]
  ring

/-- Involution flipping the parity of the coordinate sum while preserving half-integer squares. -/
def flipFirstQuad :
    {q : (ℤ × ℤ) × (ℤ × ℤ) // Even (q.1.1 + q.1.2 + q.2.1 + q.2.2)} ≃
    {q : (ℤ × ℤ) × (ℤ × ℤ) // Odd (q.1.1 + q.1.2 + q.2.1 + q.2.2)} where
  toFun q := ⟨((-1 - q.1.1.1, q.1.1.2), q.1.2), by
    rcases q with ⟨⟨⟨w, x⟩, ⟨y, z⟩⟩, ⟨k, hk⟩⟩
    simp only at hk
    refine ⟨k - w - 1, ?_⟩; simp only; omega⟩
  invFun q := ⟨((-1 - q.1.1.1, q.1.1.2), q.1.2), by
    rcases q with ⟨⟨⟨w, x⟩, ⟨y, z⟩⟩, ⟨k, hk⟩⟩
    simp only at hk
    refine ⟨k - w, ?_⟩; simp only; omega⟩
  left_inv q := by
    rcases q with ⟨⟨⟨w, x⟩, ⟨y, z⟩⟩, h⟩
    apply Subtype.ext
    exact Prod.ext (Prod.ext (by dsimp; omega) rfl) rfl
  right_inv q := by
    rcases q with ⟨⟨⟨w, x⟩, ⟨y, z⟩⟩, h⟩
    apply Subtype.ext
    exact Prod.ext (Prod.ext (by dsimp; omega) rfl) rfl

theorem jacobi_identity (τ : ℍ) :
    theta2 τ ^ 4 + theta4 (nome τ) ^ 4 = theta3 (nome τ) ^ 4 := by
  have h3s := summable_norm_theta3_term τ
  have h4s := summable_norm_theta4_term τ
  have h2s := summable_norm_theta2_term τ
  have h3pow : theta3 (nome τ) ^ 4 =
      ∑' p : (ℤ × ℤ) × (ℤ × ℤ),
        Complex.exp (Real.pi * Complex.I *
          ((p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2 + (p.2.1 : ℂ) ^ 2 + (p.2.2 : ℂ) ^ 2) * (τ : ℂ)) := by
    rw [theta3_nome, jacobiTheta, tsum_pow_four h3s]
    refine tsum_congr fun p => ?_
    simp only [← Complex.exp_add]
    congr 1; ring
  have h4pow : theta4 (nome τ) ^ 4 =
      ∑' p : (ℤ × ℤ) × (ℤ × ℤ),
        (-1 : ℂ) ^ (p.1.1 + p.1.2 + p.2.1 + p.2.2) *
          Complex.exp (Real.pi * Complex.I *
            ((p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2 + (p.2.1 : ℂ) ^ 2 + (p.2.2 : ℂ) ^ 2) * (τ : ℂ)) := by
    have ht4 : theta4 (nome τ) =
        ∑' m : ℤ, (-1 : ℂ) ^ m * Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ)) := by
      unfold theta4
      exact tsum_congr fun m => by rw [nome_pow_natAbs_sq]
    rw [ht4, tsum_pow_four h4s]
    refine tsum_congr fun p => ?_
    have hz : (-1 : ℂ) ^ p.1.1 * (-1 : ℂ) ^ p.1.2 * (-1 : ℂ) ^ p.2.1 * (-1 : ℂ) ^ p.2.2 =
        (-1 : ℂ) ^ (p.1.1 + p.1.2 + p.2.1 + p.2.2) := by
      simp only [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have hexp :
        Complex.exp (Real.pi * Complex.I * (p.1.1 : ℂ) ^ 2 * (τ : ℂ)) *
        Complex.exp (Real.pi * Complex.I * (p.1.2 : ℂ) ^ 2 * (τ : ℂ)) *
        Complex.exp (Real.pi * Complex.I * (p.2.1 : ℂ) ^ 2 * (τ : ℂ)) *
        Complex.exp (Real.pi * Complex.I * (p.2.2 : ℂ) ^ 2 * (τ : ℂ)) =
        Complex.exp (Real.pi * Complex.I *
          ((p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2 + (p.2.1 : ℂ) ^ 2 + (p.2.2 : ℂ) ^ 2) * (τ : ℂ)) := by
      simp only [← Complex.exp_add]; congr 1; ring
    linear_combination
      (Complex.exp (Real.pi * Complex.I * (p.1.1 : ℂ) ^ 2 * (τ : ℂ)) *
       Complex.exp (Real.pi * Complex.I * (p.1.2 : ℂ) ^ 2 * (τ : ℂ)) *
       Complex.exp (Real.pi * Complex.I * (p.2.1 : ℂ) ^ 2 * (τ : ℂ)) *
       Complex.exp (Real.pi * Complex.I * (p.2.2 : ℂ) ^ 2 * (τ : ℂ))) * hz +
      (-1 : ℂ) ^ (p.1.1 + p.1.2 + p.2.1 + p.2.2) * hexp
  have h2pow : theta2 τ ^ 4 =
      ∑' q : (ℤ × ℤ) × (ℤ × ℤ),
        Complex.exp (Real.pi * Complex.I *
          (((q.1.1 : ℂ) + 1 / 2) ^ 2 + ((q.1.2 : ℂ) + 1 / 2) ^ 2 +
            ((q.2.1 : ℂ) + 1 / 2) ^ 2 + ((q.2.2 : ℂ) + 1 / 2) ^ 2) * (τ : ℂ)) := by
    unfold theta2
    rw [tsum_pow_four h2s]
    refine tsum_congr fun q => ?_
    simp only [← Complex.exp_add]; congr 1; ring
  let g3 : (ℤ × ℤ) × (ℤ × ℤ) → ℂ := fun p =>
    Complex.exp (Real.pi * Complex.I *
      ((p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2 + (p.2.1 : ℂ) ^ 2 + (p.2.2 : ℂ) ^ 2) * (τ : ℂ))
  let g2 : (ℤ × ℤ) × (ℤ × ℤ) → ℂ := fun q =>
    Complex.exp (Real.pi * Complex.I *
      (((q.1.1 : ℂ) + 1 / 2) ^ 2 + ((q.1.2 : ℂ) + 1 / 2) ^ 2 +
        ((q.2.1 : ℂ) + 1 / 2) ^ 2 + ((q.2.2 : ℂ) + 1 / 2) ^ 2) * (τ : ℂ))
  have hg3_sum : Summable g3 := by
    have h2n := h3s.mul_of_nonneg h3s (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have h4n := h2n.mul_of_nonneg h2n
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    refine (h4n.congr fun p => ?_).of_norm
    simp only [g3, ← norm_mul, ← Complex.exp_add]
    congr 2; ring
  have hg4_sum : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
      (-1 : ℂ) ^ (p.1.1 + p.1.2 + p.2.1 + p.2.2) * g3 p := by
    refine (hg3_sum.norm.congr fun p => ?_).of_norm
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  have hg2_sum : Summable g2 := by
    have h2n := h2s.mul_of_nonneg h2s (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have h4n := h2n.mul_of_nonneg h2n
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    refine (h4n.congr fun q => ?_).of_norm
    simp only [g2, ← norm_mul, ← Complex.exp_add]
    congr 2; ring
  have hdiff : theta3 (nome τ) ^ 4 - theta4 (nome τ) ^ 4 =
      2 * ∑' p : {p : (ℤ × ℤ) × (ℤ × ℤ) // Odd (p.1.1 + p.1.2 + p.2.1 + p.2.2)}, g3 p.1 := by
    rw [h3pow, h4pow, ← hg3_sum.tsum_sub hg4_sum]
    have hsplit := (hg3_sum.sub hg4_sum).tsum_subtype_add_tsum_subtype_compl
      (s := {p : (ℤ × ℤ) × (ℤ × ℤ) | Odd (p.1.1 + p.1.2 + p.2.1 + p.2.2)})
    have hcompl :
        (∑' p : ↑({p : (ℤ × ℤ) × (ℤ × ℤ) | Odd (p.1.1 + p.1.2 + p.2.1 + p.2.2)}ᶜ),
          (g3 p.1 - (-1 : ℂ) ^ (p.1.1.1 + p.1.1.2 + p.1.2.1 + p.1.2.2) * g3 p.1)) = 0 := by
      have hzero : ∀ p : ↑({p : (ℤ × ℤ) × (ℤ × ℤ) | Odd (p.1.1 + p.1.2 + p.2.1 + p.2.2)}ᶜ),
          g3 p.1 - (-1 : ℂ) ^ (p.1.1.1 + p.1.1.2 + p.1.2.1 + p.1.2.2) * g3 p.1 = 0 := by
        intro p
        have hev : Even (p.1.1.1 + p.1.1.2 + p.1.2.1 + p.1.2.2) := by
          have hnot : ¬ Odd (p.1.1.1 + p.1.1.2 + p.1.2.1 + p.1.2.2) := p.2
          rwa [Int.not_odd_iff_even] at hnot
        rw [hev.neg_one_zpow, one_mul, sub_self]
      simp only [hzero, tsum_zero]
    rw [← hsplit, hcompl, add_zero, ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    have hodd : Odd (p.1.1.1 + p.1.1.2 + p.1.2.1 + p.1.2.2) := p.2
    rw [hodd.neg_one_zpow]
    ring
  have h2split : theta2 τ ^ 4 =
      2 * ∑' q : {q : (ℤ × ℤ) × (ℤ × ℤ) // Even (q.1.1 + q.1.2 + q.2.1 + q.2.2)}, g2 q.1 := by
    rw [h2pow]
    have hs := hg2_sum.tsum_subtype_add_tsum_subtype_compl
      (s := {q : (ℤ × ℤ) × (ℤ × ℤ) | Even (q.1.1 + q.1.2 + q.2.1 + q.2.2)})
    have hodd_eq :
        (∑' q : ↑({q : (ℤ × ℤ) × (ℤ × ℤ) | Even (q.1.1 + q.1.2 + q.2.1 + q.2.2)}ᶜ), g2 q.1) =
        ∑' q : {q : (ℤ × ℤ) × (ℤ × ℤ) // Even (q.1.1 + q.1.2 + q.2.1 + q.2.2)}, g2 q.1 := by
      let eflip : {q : (ℤ × ℤ) × (ℤ × ℤ) // Even (q.1.1 + q.1.2 + q.2.1 + q.2.2)} ≃
          ↑({q : (ℤ × ℤ) × (ℤ × ℤ) | Even (q.1.1 + q.1.2 + q.2.1 + q.2.2)}ᶜ) :=
        flipFirstQuad.trans (Equiv.subtypeEquivRight fun q => Int.not_even_iff_odd).symm
      rw [← eflip.tsum_eq]
      refine tsum_congr fun q => ?_
      have hval : (eflip q).1 = ((-1 - q.1.1.1, q.1.1.2), q.1.2) := rfl
      rw [hval]
      simp only [g2]
      congr 2
      push_cast; ring
    have hs' :
        (∑' x : {q : (ℤ × ℤ) × (ℤ × ℤ) // Even (q.1.1 + q.1.2 + q.2.1 + q.2.2)}, g2 x.1) +
        (∑' x : ↑({q : (ℤ × ℤ) × (ℤ × ℤ) | Even (q.1.1 + q.1.2 + q.2.1 + q.2.2)}ᶜ), g2 x.1) =
        ∑' x : (ℤ × ℤ) × (ℤ × ℤ), g2 x := hs
    rw [← hs', hodd_eq]
    ring
  have hbij :
      (∑' p : {p : (ℤ × ℤ) × (ℤ × ℤ) // Odd (p.1.1 + p.1.2 + p.2.1 + p.2.2)}, g3 p.1) =
      ∑' q : {q : (ℤ × ℤ) × (ℤ × ℤ) // Even (q.1.1 + q.1.2 + q.2.1 + q.2.2)}, g2 q.1 := by
    rw [← oddToEvenQuad.tsum_eq]
    refine tsum_congr fun p => ?_
    simp only [g3, g2, oddToEvenQuad_sq_sum]
  linear_combination h2split - hdiff - 2 * hbij

/-! #### 5-dissection (Identity A) and Gaussian norm-5 bijection (Identity B) -/

noncomputable def C_th (τ : ℍ) : ℂ := theta3 (nome τ ^ 5)

noncomputable def X_th (τ : ℍ) : ℂ :=
  ∑' m : ℤ, Complex.exp (Real.pi * Complex.I * ((5 * m + 1 : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5))

noncomputable def Y_th (τ : ℍ) : ℂ :=
  ∑' m : ℤ, Complex.exp (Real.pi * Complex.I * ((5 * m + 2 : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5))

lemma C_th_eq_tsum (τ : ℍ) :
    C_th τ = ∑' m : ℤ, Complex.exp (Real.pi * Complex.I * ((5 * m : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5)) := by
  unfold C_th theta3
  refine tsum_congr fun m => ?_
  rw [← pow_mul, nome, ← Complex.exp_nat_mul]
  congr 1
  rw [Nat.cast_mul, natAbs_sq_cast_complex]
  push_cast
  ring

lemma zeta5_pow_five : zeta5 ^ 5 = 1 := by
  rw [zeta5, ← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (2 * Real.pi * Complex.I / 5) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma zeta5_ne_one : zeta5 ≠ 1 := by
  rw [zeta5, Ne, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have h1 : (1 : ℂ) / 5 = (n : ℂ) := by
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    apply mul_right_cancel₀ hpi
    linear_combination hn
  have h2 : (1 : ℂ) = (5 * n : ℤ) := by push_cast; linear_combination 5 * h1
  have h3 : (1 : ℤ) = 5 * n := by exact_mod_cast h2
  omega

lemma zeta5_sum_zero : 1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4 = 0 := by
  have h : (zeta5 - 1) * (1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4) = 0 := by
    linear_combination zeta5_pow_five
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr zeta5_ne_one)

lemma theta3_fifth_eq_jacobiTheta (τ : ℍ) (n : Fin 5) :
    theta3 (zeta5 ^ (n : ℕ) * nomeFifth τ) = jacobiTheta (((τ : ℂ) + 2 * (n : ℕ)) / 5) := by
  unfold theta3 jacobiTheta
  refine tsum_congr fun m => ?_
  rw [zeta5, nomeFifth, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_nat_mul]
  congr 1
  rw [natAbs_sq_cast_complex]
  ring

lemma summable_fifth_res (τ : ℍ) (r : ℤ) :
    Summable fun m : ℤ =>
      ‖Complex.exp (Real.pi * Complex.I * ((5 * m + r : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5))‖ := by
  have hτ5 : 0 < ((τ : ℂ) / 5).im := by
    have h1 : ((τ : ℂ) / 5).im = (τ : ℂ).im / 5 := by simp
    have h2 : 0 < (τ : ℂ).im := τ.2
    linarith
  have hsum := ((summable_jacobiTheta₂_term_iff 0 ((τ : ℂ) / 5)).mpr hτ5).norm
  have hcomp : Function.Injective (fun m : ℤ => 5 * m + r) := fun a b hab => by dsimp at hab; omega
  refine (hsum.comp_injective hcomp).congr fun m => ?_
  simp [jacobiTheta₂_term]

lemma res_neg_eq (τ : ℍ) (r : ℤ) :
    (∑' m : ℤ, Complex.exp (Real.pi * Complex.I * ((5 * m + (5 - r) : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5))) =
      ∑' m : ℤ, Complex.exp (Real.pi * Complex.I * ((5 * m + r : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5)) := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun m => -m - 1
      invFun := fun m => -m - 1
      left_inv := fun m => by dsimp; omega
      right_inv := fun m => by dsimp; omega }
  rw [← e.tsum_eq]
  refine tsum_congr fun m => ?_
  dsimp [e]
  congr 2
  push_cast
  ring

theorem theta3_five_dissection (τ : ℍ) (n : Fin 5) :
    theta3 (zeta5 ^ (n : ℕ) * nomeFifth τ) =
      C_th τ + 2 * zeta5 ^ (n : ℕ) * X_th τ + 2 * zeta5 ^ (4 * (n : ℕ)) * Y_th τ := by
  rw [theta3_fifth_eq_jacobiTheta, jacobiTheta]
  let f : ℤ → ℂ := fun m =>
    Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 * (((τ : ℂ) + 2 * (n : ℕ)) / 5))
  have hτim : 0 < (((τ : ℂ) + 2 * (n : ℕ)) / 5).im := by
    have h1 : (((τ : ℂ) + 2 * (n : ℕ)) / 5).im = (τ : ℂ).im / 5 := by simp [Complex.add_im]
    have h2 : 0 < (τ : ℂ).im := τ.2
    linarith
  have hf_sum : Summable f := by
    have h := (summable_jacobiTheta₂_term_iff 0 (((τ : ℂ) + 2 * (n : ℕ)) / 5)).mpr hτim
    exact h.congr fun m => by simp [f, jacobiTheta₂_term]
  let e : Fin 5 × ℤ ≃ ℤ :=
    { toFun := fun p => 5 * p.2 + (p.1 : ℕ)
      invFun := fun m => (⟨(m % 5).toNat, by omega⟩, m / 5)
      left_inv := fun ⟨r, q⟩ => by
        apply Prod.ext
        · apply Fin.ext; dsimp; omega
        · dsimp; omega
      right_inv := fun m => by dsimp; omega }
  rw [← e.tsum_eq]
  change ∑' c : Fin 5 × ℤ, (f ∘ e) c = _
  have hsum_e : Summable (f ∘ e) := hf_sum.comp_injective e.injective
  rw [Summable.tsum_prod' hsum_e (fun r => hsum_e.comp_injective (Prod.mk_right_injective r))]
  rw [tsum_fintype, Fin.sum_univ_five]
  have hterm : ∀ (r : ℕ) (m : ℤ),
      f (5 * m + r) = zeta5 ^ (r ^ 2 * (n : ℕ)) *
        Complex.exp (Real.pi * Complex.I * ((5 * m + r : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5)) := by
    intro r m
    simp only [f, zeta5, ← Complex.exp_nat_mul]
    have hsplit : Real.pi * Complex.I * ((5 * m + r : ℤ) : ℂ) ^ 2 * (((τ : ℂ) + 2 * (n : ℕ)) / 5) =
        ((5 * m ^ 2 + 2 * m * r) * (n : ℕ) : ℤ) * (2 * Real.pi * Complex.I) +
        (((r ^ 2 * (n : ℕ) : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 5) +
          Real.pi * Complex.I * ((5 * m + r : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5)) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I,
      one_zpow, one_mul]
  have hpow_mod : ∀ (k : ℕ), zeta5 ^ k = zeta5 ^ (k % 5) := by
    intro k
    have hk : k = 5 * (k / 5) + k % 5 := (Nat.div_add_mod k 5).symm
    conv_lhs => rw [hk]
    rw [pow_add, pow_mul, zeta5_pow_five, one_pow, one_mul]
  have h0 : (∑' m : ℤ, f (e (0, m))) = C_th τ := by
    rw [C_th_eq_tsum]
    refine tsum_congr fun m => ?_
    simpa [e] using hterm 0 m
  have h1 : (∑' m : ℤ, f (e (1, m))) = zeta5 ^ (n : ℕ) * X_th τ := by
    unfold X_th
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    simpa [e] using hterm 1 m
  have h2 : (∑' m : ℤ, f (e (2, m))) = zeta5 ^ (4 * (n : ℕ)) * Y_th τ := by
    unfold Y_th
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    simpa [e] using hterm 2 m
  have h3 : (∑' m : ℤ, f (e (3, m))) = zeta5 ^ (4 * (n : ℕ)) * Y_th τ := by
    unfold Y_th
    rw [← res_neg_eq τ 2, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have hz : zeta5 ^ (3 ^ 2 * (n : ℕ)) = zeta5 ^ (4 * (n : ℕ)) := by
      rw [hpow_mod (3 ^ 2 * (n : ℕ)), hpow_mod (4 * (n : ℕ))]
      congr 1; omega
    have hm := hterm 3 m
    rw [hz] at hm
    simpa [e] using hm
  have h4 : (∑' m : ℤ, f (e (4, m))) = zeta5 ^ (n : ℕ) * X_th τ := by
    unfold X_th
    rw [← res_neg_eq τ 1, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have hz : zeta5 ^ (4 ^ 2 * (n : ℕ)) = zeta5 ^ (n : ℕ) := by
      rw [hpow_mod (4 ^ 2 * (n : ℕ)), hpow_mod (n : ℕ)]
      congr 1; omega
    have hm := hterm 4 m
    rw [hz] at hm
    simpa [e] using hm
  dsimp only [Function.comp_apply]
  rw [h0, h1, h2, h3, h4]
  ring

/-- Gaussian norm-5 bijection Z^2 -> Fin 5 x Z^2 for theta_3(q)^2 = theta_3(q^5)^2 + 4 X Y. -/
def normFiveEquiv : ℤ × ℤ ≃ Fin 5 × (ℤ × ℤ) where
  toFun p :=
    let u := 2 * p.1 - p.2
    let v := p.1 + 2 * p.2
    (⟨(v % 5).toNat, by omega⟩, (u / 5, v / 5))
  invFun q :=
    let r : ℤ := (q.1 : ℕ)
    let u := 5 * q.2.1 + ((2 * r) % 5)
    let v := 5 * q.2.2 + r
    ((2 * u + v) / 5, (2 * v - u) / 5)
  left_inv p := by
    rcases p with ⟨a, b⟩
    simp only [Prod.mk.injEq]
    omega
  right_inv q := by
    rcases q with ⟨r, ⟨a, b⟩⟩
    fin_cases r <;>
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (by dsimp; omega) (by dsimp; omega))

theorem identity_B (τ : ℍ) :
    theta3 (nome τ) ^ 2 = C_th τ ^ 2 + 4 * X_th τ * Y_th τ := by
  have h3s := summable_norm_theta3_term τ
  rw [theta3_nome, jacobiTheta, sq, tsum_mul_tsum_of_summable_norm h3s h3s]
  let g : ℤ × ℤ → ℂ := fun p =>
    Complex.exp (Real.pi * Complex.I * (p.1 : ℂ) ^ 2 * (τ : ℂ)) *
    Complex.exp (Real.pi * Complex.I * (p.2 : ℂ) ^ 2 * (τ : ℂ))
  have hg_sum : Summable g := by
    exact (h3s.mul_of_nonneg h3s (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
      (fun p => (norm_mul _ _).symm) |>.of_norm
  rw [← normFiveEquiv.symm.tsum_eq]
  change ∑' c : Fin 5 × (ℤ × ℤ), (g ∘ normFiveEquiv.symm) c = _
  have hsum_e : Summable (g ∘ normFiveEquiv.symm) := hg_sum.comp_injective normFiveEquiv.symm.injective
  rw [Summable.tsum_prod' hsum_e (fun r => hsum_e.comp_injective (Prod.mk_right_injective r))]
  rw [tsum_fintype, Fin.sum_univ_five]
  have hprod : ∀ (r1 r2 : ℤ),
      (∑' p : ℤ × ℤ,
        Complex.exp (Real.pi * Complex.I * ((5 * p.1 + r1 : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5)) *
        Complex.exp (Real.pi * Complex.I * ((5 * p.2 + r2 : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5))) =
      (∑' m : ℤ, Complex.exp (Real.pi * Complex.I * ((5 * m + r1 : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5))) *
      (∑' m : ℤ, Complex.exp (Real.pi * Complex.I * ((5 * m + r2 : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5))) := by
    intro r1 r2
    exact (tsum_mul_tsum_of_summable_norm (summable_fifth_res τ r1) (summable_fifth_res τ r2)).symm
  have hsq_id : ∀ (r : Fin 5) (p : ℤ × ℤ),
      g (normFiveEquiv.symm (r, p)) =
        Complex.exp (Real.pi * Complex.I *
          ((5 * p.1 + (2 * ((r : ℕ) : ℤ)) % 5 : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5)) *
        Complex.exp (Real.pi * Complex.I *
          ((5 * p.2 + ((r : ℕ) : ℤ) : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5)) := by
    intro r ⟨a, b⟩
    dsimp [g, normFiveEquiv]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    set rr : ℤ := ((r : ℕ) : ℤ)
    set u : ℤ := 5 * a + 2 * rr % 5
    set v : ℤ := 5 * b + rr
    have hdiv1 : (5 * ((2 * u + v) / 5) : ℤ) = 2 * u + v := by
      have : (2 * u + v) % 5 = 0 := by omega
      omega
    have hdiv2 : (5 * ((2 * v - u) / 5) : ℤ) = 2 * v - u := by
      have : (2 * v - u) % 5 = 0 := by omega
      omega
    have hc1 : (5 : ℂ) * (((2 * u + v) / 5 : ℤ) : ℂ) = (2 * u + v : ℤ) := by exact_mod_cast hdiv1
    have hc2 : (5 : ℂ) * (((2 * v - u) / 5 : ℤ) : ℂ) = (2 * v - u : ℤ) := by exact_mod_cast hdiv2
    have ha' : (((2 * u + v) / 5 : ℤ) : ℂ) = (2 * (u : ℂ) + (v : ℂ)) / 5 := by
      push_cast at hc1; linear_combination hc1 / 5
    have hb' : (((2 * v - u) / 5 : ℤ) : ℂ) = (2 * (v : ℂ) - (u : ℂ)) / 5 := by
      push_cast at hc2; linear_combination hc2 / 5
    rw [ha', hb']
    push_cast [u, v, rr]
    ring
  have hres0 : (∑' m : ℤ, Complex.exp (Real.pi * Complex.I * ((5 * m + (0 : ℤ) : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5))) = C_th τ := by
    rw [C_th_eq_tsum]; refine tsum_congr fun m => by simp
  have hres1 : (∑' m : ℤ, Complex.exp (Real.pi * Complex.I * ((5 * m + (1 : ℤ) : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5))) = X_th τ := rfl
  have hres2 : (∑' m : ℤ, Complex.exp (Real.pi * Complex.I * ((5 * m + (2 : ℤ) : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5))) = Y_th τ := rfl
  have hres3 : (∑' m : ℤ, Complex.exp (Real.pi * Complex.I * ((5 * m + (3 : ℤ) : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5))) = Y_th τ := by
    simpa [Y_th] using res_neg_eq τ 2
  have hres4 : (∑' m : ℤ, Complex.exp (Real.pi * Complex.I * ((5 * m + (4 : ℤ) : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5))) = X_th τ := by
    simpa [X_th] using res_neg_eq τ 1
  have hf0 : (∑' p : ℤ × ℤ, g (normFiveEquiv.symm (0, p))) = C_th τ * C_th τ := by
    rw [← hres0, ← hprod 0 0]; refine tsum_congr fun p => by simpa using hsq_id 0 p
  have hf1 : (∑' p : ℤ × ℤ, g (normFiveEquiv.symm (1, p))) = Y_th τ * X_th τ := by
    rw [← hres2, ← hres1, ← hprod 2 1]; refine tsum_congr fun p => by simpa using hsq_id 1 p
  have hf2 : (∑' p : ℤ × ℤ, g (normFiveEquiv.symm (2, p))) = X_th τ * Y_th τ := by
    rw [← hres4, ← hres2, ← hprod 4 2]; refine tsum_congr fun p => by simpa using hsq_id 2 p
  have hf3 : (∑' p : ℤ × ℤ, g (normFiveEquiv.symm (3, p))) = X_th τ * Y_th τ := by
    rw [← hres1, ← hres3, ← hprod 1 3]; refine tsum_congr fun p => by simpa using hsq_id 3 p
  have hf4 : (∑' p : ℤ × ℤ, g (normFiveEquiv.symm (4, p))) = Y_th τ * X_th τ := by
    rw [← hres3, ← hres4, ← hprod 3 4]; refine tsum_congr fun p => by simpa using hsq_id 4 p
  dsimp only [Function.comp_apply]
  rw [hf0, hf1, hf2, hf3, hf4]
  ring

/-! #### Differentiability, asymptotics at infinity, and non-vanishing on the upper half-plane -/

lemma mdiff_theta3_nome : MDiff (fun τ : ℍ => theta3 (nome τ)) := by
  intro τ
  have h : (fun w : ℍ => theta3 (nome w)) = (jacobiTheta ∘ UpperHalfPlane.coe) := by
    ext w; exact theta3_nome w
  rw [h]
  exact mdifferentiable_jacobiTheta τ

lemma mdiff_theta4_nome : MDiff (fun τ : ℍ => theta4 (nome τ)) := by
  intro τ
  have h1 : (fun w : ℍ => theta4 (nome w)) = fun w : ℍ => jacobiTheta ((1 : ℂ) + (w : ℂ)) := by
    ext w; rw [theta4_nome]; simp [UpperHalfPlane.coe_vadd]
  rw [h1]
  have him : 0 < ((1 : ℂ) + (τ : ℂ)).im := by simpa [Complex.add_im] using τ.2
  exact (differentiableAt_jacobiTheta him).mdifferentiableAt.comp τ
    (mdifferentiableAt_const.add τ.mdifferentiable_coe)

lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
    have h : (2 : ℕ) * (Complex.log z * (1 / 2 : ℂ)) = Complex.log z := by push_cast; ring
    rw [h, Complex.exp_log hz]

lemma mdiff_theta2 : MDiff theta2 := by
  intro τ
  have h1 : theta2 = fun w : ℍ =>
      Complex.exp (Real.pi * Complex.I * (w : ℂ) / 4) * jacobiTheta₂ ((w : ℂ) / 2) (w : ℂ) := by
    ext w; exact theta2_eq_jacobiTheta₂ w
  rw [h1]
  have hexp : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (Real.pi * Complex.I * z / 4)) (τ : ℂ) := by
    fun_prop
  let g : ℂ × ℂ → ℂ := fun p => jacobiTheta₂ p.1 p.2
  let u : ℂ → ℂ × ℂ := fun z => (z / 2, z)
  have hg : DifferentiableAt ℂ g (u (τ : ℂ)) :=
    (hasFDerivAt_jacobiTheta₂ ((τ : ℂ) / 2) τ.2).differentiableAt
  have hu : DifferentiableAt ℂ u (τ : ℂ) :=
    ((differentiableAt_id : DifferentiableAt ℂ (fun z : ℂ => z) (τ : ℂ)).div_const (2 : ℂ)).prodMk
      differentiableAt_id
  have hjt : DifferentiableAt ℂ (fun z : ℂ => jacobiTheta₂ (z / 2) z) (τ : ℂ) :=
    hg.comp (τ : ℂ) hu
  exact (hexp.mul hjt).mdifferentiableAt.comp τ τ.mdifferentiable_coe

lemma eventually_atImInfty_of_forall {P : ℍ → Prop} (A : ℝ) (hA : ∀ τ : ℍ, A ≤ τ.im → P τ) :
    ∀ᶠ τ : ℍ in atImInfty, P τ :=
  Filter.eventually_comap.mpr (Filter.eventually_atTop.mpr ⟨A, fun _ hy τ hτ => hA τ (hτ ▸ hy)⟩)

lemma isBoundedAtImInfty_theta3 : IsBoundedAtImInfty (fun τ : ℍ => theta3 (nome τ)) := by
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter]
  refine Asymptotics.IsBigO.of_bound (1 + 2 / (1 - Real.exp (-Real.pi)) * Real.exp (-Real.pi)) ?_
  refine eventually_atImInfty_of_forall 1 fun τ hτ => ?_
  simp only [theta3_nome, Pi.one_apply, norm_one, mul_one]
  have hle : ‖jacobiTheta (τ : ℂ) - 1‖ ≤
      2 / (1 - Real.exp (-Real.pi * τ.im)) * Real.exp (-Real.pi * τ.im) :=
    norm_jacobiTheta_sub_one_le τ.2
  have hexp_le : Real.exp (-Real.pi * τ.im) ≤ Real.exp (-Real.pi) := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos]
  have hexp_lt : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hden_pos : 0 < 1 - Real.exp (-Real.pi) := by linarith
  have hden_le : 1 - Real.exp (-Real.pi) ≤ 1 - Real.exp (-Real.pi * τ.im) := by linarith
  have hdiv : 2 / (1 - Real.exp (-Real.pi * τ.im)) * Real.exp (-Real.pi * τ.im) ≤
      2 / (1 - Real.exp (-Real.pi)) * Real.exp (-Real.pi) := by
    gcongr
  have htri : ‖jacobiTheta (τ : ℂ)‖ ≤ 1 + ‖jacobiTheta (τ : ℂ) - 1‖ := by
    have := norm_add_le (1 : ℂ) (jacobiTheta (τ : ℂ) - 1)
    simpa [add_sub_cancel] using this
  linarith

lemma isBoundedAtImInfty_theta4 : IsBoundedAtImInfty (fun τ : ℍ => theta4 (nome τ)) := by
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter]
  have h := isBoundedAtImInfty_theta3
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter] at h
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp hC)
  refine Asymptotics.IsBigO.of_bound C (eventually_atImInfty_of_forall A fun τ hτ => ?_)
  have h1 : theta4 (nome τ) = theta3 (nome ((1 : ℝ) +ᵥ τ)) := (theta3_nome_one_vadd τ).symm
  rw [h1]
  exact hA ((1 : ℝ) +ᵥ τ).im (by simpa [UpperHalfPlane.vadd_im] using hτ) ((1 : ℝ) +ᵥ τ) rfl

lemma norm_theta2_le (τ : ℍ) :
    ‖theta2 τ‖ ≤ 2 * Real.exp (-Real.pi * τ.im / 4) / (1 - Real.exp (-Real.pi * τ.im)) := by
  have hsplit : theta2 τ = 2 * ∑' n : ℕ,
      Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) := by
    unfold theta2
    let e : Bool × ℕ ≃ ℤ :=
      { toFun := fun p => if p.1 then -((p.2 : ℤ) + 1) else (p.2 : ℤ)
        invFun := fun m => if 0 ≤ m then (false, m.toNat) else (true, (-m - 1).toNat)
        left_inv := fun ⟨b, n⟩ => by
          cases b
          · simp
          · dsimp
            have hneg : ¬ (0 : ℤ) ≤ -((n : ℤ) + 1) := by omega
            rw [if_neg hneg]; congr 1; omega
        right_inv := fun m => by
          dsimp
          by_cases hm : 0 ≤ m
          · rw [if_pos hm]; dsimp; omega
          · rw [if_neg hm]; dsimp; omega }
    have hs := (summable_norm_theta2_term τ).of_norm
    rw [← e.tsum_eq]
    have hse : Summable (fun p : Bool × ℕ =>
        Complex.exp (Real.pi * Complex.I * ((e p : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))) :=
      hs.comp_injective e.injective
    rw [Summable.tsum_prod' hse (fun b => hse.comp_injective (Prod.mk_right_injective b))]
    rw [tsum_bool]
    have htrue : (∑' n : ℕ, Complex.exp (Real.pi * Complex.I * ((e (true, n) : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))) =
        ∑' n : ℕ, Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) := by
      refine tsum_congr fun n => ?_
      dsimp [e]; congr 2; push_cast; ring
    have hfalse : (∑' n : ℕ, Complex.exp (Real.pi * Complex.I * ((e (false, n) : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))) =
        ∑' n : ℕ, Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) := by
      refine tsum_congr fun n => ?_
      simp [e]
    rw [htrue, hfalse]; ring
  rw [hsplit, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hτpos : 0 < τ.im := τ.2
  have hlt : Real.exp (-Real.pi * τ.im) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hgeom : Summable fun n : ℕ => Real.exp (-Real.pi * τ.im / 4) * Real.exp (-Real.pi * τ.im) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left _
  have hbound : ∀ n : ℕ,
      ‖Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))‖ ≤
        Real.exp (-Real.pi * τ.im / 4) * Real.exp (-Real.pi * τ.im) ^ n := by
    intro n
    rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hre : (Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)).re =
        -Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * τ.im := by
      have : Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) =
          (((Real.pi * ((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) * ((τ : ℂ) * Complex.I)) := by
        push_cast; ring
      rw [this, Complex.re_ofReal_mul, Complex.mul_I_re]
      change Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * -τ.im = -Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * τ.im
      ring
    rw [hre]
    have hsq : ((n : ℝ) + 1 / 2) ^ 2 ≥ (n : ℝ) + 1 / 4 := by
      have hn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    have hlin : -Real.pi * τ.im / 4 + (n : ℝ) * (-Real.pi * τ.im) =
        -Real.pi * ((n : ℝ) + 1 / 4) * τ.im := by ring
    rw [hlin]
    have hmul : Real.pi * ((n : ℝ) + 1 / 4) * τ.im ≤ Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * τ.im :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le) hτpos.le
    linarith
  calc
    ‖∑' n : ℕ, Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))‖
        ≤ ∑' n : ℕ, ‖Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))‖ :=
          norm_tsum_le_tsum_norm (hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hbound)
    _ ≤ ∑' n : ℕ, Real.exp (-Real.pi * τ.im / 4) * Real.exp (-Real.pi * τ.im) ^ n :=
          Summable.tsum_le_tsum hbound (hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hbound) hgeom
    _ = Real.exp (-Real.pi * τ.im / 4) * (1 - Real.exp (-Real.pi * τ.im))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt]
    _ = Real.exp (-Real.pi * τ.im / 4) / (1 - Real.exp (-Real.pi * τ.im)) := by
          simp only [div_eq_mul_inv]

lemma isZeroAtImInfty_theta2 : IsZeroAtImInfty theta2 := by
  rw [IsZeroAtImInfty, Filter.ZeroAtFilter, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) norm_theta2_le ?_
  have him : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  have h1 : Tendsto (fun τ : ℍ => Real.exp (-Real.pi * τ.im / 4)) atImInfty (𝓝 0) := by
    have harg : Tendsto (fun τ : ℍ => -Real.pi * τ.im / 4) atImInfty atBot := by
      have hpos : (0 : ℝ) < Real.pi / 4 := by positivity
      have h := tendsto_neg_atTop_atBot.comp (him.const_mul_atTop hpos)
      exact h.congr fun τ => by dsimp; ring
    exact Real.tendsto_exp_atBot.comp harg
  have h2 : Tendsto (fun τ : ℍ => Real.exp (-Real.pi * τ.im)) atImInfty (𝓝 0) := by
    have harg : Tendsto (fun τ : ℍ => -Real.pi * τ.im) atImInfty atBot := by
      have h := tendsto_neg_atTop_atBot.comp (him.const_mul_atTop Real.pi_pos)
      exact h.congr fun τ => by dsimp; ring
    exact Real.tendsto_exp_atBot.comp harg
  have hdiv := (h1.const_mul 2).div (tendsto_const_nhds.sub h2) (by norm_num : (1 : ℝ) - 0 ≠ 0)
  simpa [Pi.div_def] using hdiv

lemma denom_T_eq (τ : ℍ) : denom (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) τ = 1 := by
  rw [denom]
  have h10 : ((Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) 1 0 : ℝ) = 0 := by
    change (((ModularGroup.T 1 0 : ℤ) : ℝ)) = 0
    simp [ModularGroup.T]
  have h11 : ((Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) 1 1 : ℝ) = 1 := by
    change (((ModularGroup.T 1 1 : ℤ) : ℝ)) = 1
    simp [ModularGroup.T]
  rw [h10, h11]; simp

lemma denom_S_eq (τ : ℍ) : denom (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) τ = (τ : ℂ) := by
  rw [denom]
  have h10 : ((Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) 1 0 : ℝ) = 1 := by
    change (((ModularGroup.S 1 0 : ℤ) : ℝ)) = 1
    simp [ModularGroup.S]
  have h11 : ((Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) 1 1 : ℝ) = 0 := by
    change (((ModularGroup.S 1 1 : ℤ) : ℝ)) = 0
    simp [ModularGroup.S]
  rw [h10, h11]; simp

lemma SL2_T_sq_coe : ((ModularGroup.T ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 2; 0, 1] := by
  rw [sq, Matrix.SpecialLinearGroup.coe_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]

lemma denom_T_sq_eq (τ : ℍ) :
    denom (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ 2)) τ = 1 := by
  rw [denom]
  have h10 : ((Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ 2)) 1 0 : ℝ) = 0 := by
    change (((ModularGroup.T ^ 2 : SL(2, ℤ)) 1 0 : ℤ) : ℝ) = 0
    rw [SL2_T_sq_coe]; simp
  have h11 : ((Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ 2)) 1 1 : ℝ) = 1 := by
    change (((ModularGroup.T ^ 2 : SL(2, ℤ)) 1 1 : ℤ) : ℝ) = 1
    rw [SL2_T_sq_coe]; simp
  rw [h10, h11]; simp

lemma SL2_denom_cocycle (a b : SL(2, ℤ)) (τ : ℍ) :
    denom (Matrix.SpecialLinearGroup.mapGL ℝ (a * b)) τ =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ a) ((b • τ : ℍ) : ℂ) *
        denom (Matrix.SpecialLinearGroup.mapGL ℝ b) τ := by
  have h := UpperHalfPlane.denom_cocycle_σ (Matrix.SpecialLinearGroup.mapGL ℝ a)
    (Matrix.SpecialLinearGroup.mapGL ℝ b) τ
  have hσ : ∀ z : ℂ, UpperHalfPlane.σ (Matrix.SpecialLinearGroup.mapGL ℝ b) z = z := fun z => by
    simp [UpperHalfPlane.σ]
  rw [map_mul, h, hσ]
  rfl

lemma prodTheta8_slash_inv (γ : SL(2, ℤ)) :
    (fun τ : ℍ => (theta2 τ * theta3 (nome τ) * theta4 (nome τ)) ^ 8) ∣[(12 : ℤ)] γ =
      fun τ : ℍ => (theta2 τ * theta3 (nome τ) * theta4 (nome τ)) ^ 8 := by
  have hS : (fun τ : ℍ => (theta2 τ * theta3 (nome τ) * theta4 (nome τ)) ^ 8) ∣[(12 : ℤ)]
      ModularGroup.S = fun τ : ℍ => (theta2 τ * theta3 (nome τ) * theta4 (nome τ)) ^ 8 := by
    ext τ
    rw [SlashInvariantForm.slash_S_apply]
    have h3 : theta3 (nome (ModularGroup.S • τ)) =
        (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * theta3 (nome τ) := by
      rw [theta3_nome, theta3_nome]; exact jacobiTheta_S_smul τ
    have hmk : (⟨(-(τ : ℂ))⁻¹, τ.im_inv_neg_coe_pos⟩ : ℍ) = ModularGroup.S • τ :=
      (UpperHalfPlane.modular_S_smul τ).symm
    rw [hmk, theta2_S_smul, h3, theta4_S_smul]
    have h24 : ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 24 = (τ : ℂ) ^ 12 := by
      rw [show (24 : ℕ) = 2 * 12 by rfl, pow_mul, cpow_half_sq, mul_pow]
      have hI12 : (-Complex.I) ^ 12 = (1 : ℂ) := by
        rw [show (12 : ℕ) = 2 * 6 by rfl, pow_mul]; norm_num
      rw [hI12, one_mul]
    have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
    calc
      ((-Complex.I * ↑τ) ^ (1 / 2 : ℂ) * theta4 (nome τ) *
          ((-Complex.I * ↑τ) ^ (1 / 2 : ℂ) * theta3 (nome τ)) *
          ((-Complex.I * ↑τ) ^ (1 / 2 : ℂ) * theta2 τ)) ^ 8 * (↑τ) ^ (-12 : ℤ)
          = (((-Complex.I * ↑τ) ^ (1 / 2 : ℂ)) ^ 24 * (↑τ) ^ (-12 : ℤ)) *
              (theta2 τ * theta3 (nome τ) * theta4 (nome τ)) ^ 8 := by ring
      _ = ((↑τ : ℂ) ^ 12 * (↑τ) ^ (-12 : ℤ)) *
              (theta2 τ * theta3 (nome τ) * theta4 (nome τ)) ^ 8 := by rw [h24]
      _ = (theta2 τ * theta3 (nome τ) * theta4 (nome τ)) ^ 8 := by
          rw [← zpow_natCast, ← zpow_add₀ hτ]; norm_num
  have hT : (fun τ : ℍ => (theta2 τ * theta3 (nome τ) * theta4 (nome τ)) ^ 8) ∣[(12 : ℤ)]
      ModularGroup.T = fun τ : ℍ => (theta2 τ * theta3 (nome τ) * theta4 (nome τ)) ^ 8 := by
    ext τ
    rw [SL_slash_apply, UpperHalfPlane.modular_T_smul]
    have hd : denom ModularGroup.T τ = 1 := denom_T_eq τ
    rw [hd, one_zpow, mul_one, theta3_nome_one_vadd, theta4_nome_one_vadd]
    calc
      (theta2 ((1 : ℝ) +ᵥ τ) * theta4 (nome τ) * theta3 (nome τ)) ^ 8
          = (theta2 ((1 : ℝ) +ᵥ τ) ^ 4) ^ 2 * (theta3 (nome τ) * theta4 (nome τ)) ^ 8 := by ring
      _ = (-theta2 τ ^ 4) ^ 2 * (theta3 (nome τ) * theta4 (nome τ)) ^ 8 := by
          rw [theta2_one_vadd_pow_four]
      _ = (theta2 τ * theta3 (nome τ) * theta4 (nome τ)) ^ 8 := by ring
  exact SlashInvariantForm.slash_action_generators_SL2Z hS hT γ

/-- The level-1 weight-12 cusp form (theta_2 * theta_3 * theta_4)^8. -/
noncomputable def prodTheta8 : CuspForm 𝒮ℒ 12 where
  toFun τ := (theta2 τ * theta3 (nome τ) * theta4 (nome τ)) ^ 8
  slash_action_eq' := by
    rintro _ ⟨γ, rfl⟩
    exact prodTheta8_slash_inv γ
  holo' := ((mdiff_theta2.mul mdiff_theta3_nome).mul mdiff_theta4_nome).pow 8
  zero_at_cusps' := by
    intro c hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [prodTheta8_slash_inv γ, IsZeroAtImInfty, Filter.ZeroAtFilter]
    have hprod_zero : Tendsto (fun τ : ℍ => theta2 τ * theta3 (nome τ) * theta4 (nome τ))
        atImInfty (𝓝 0) := by
      have h34 : IsBoundedAtImInfty (fun τ : ℍ => theta3 (nome τ) * theta4 (nome τ)) :=
        isBoundedAtImInfty_theta3.mul isBoundedAtImInfty_theta4
      have h1 : Tendsto (fun τ : ℍ => theta2 τ * (theta3 (nome τ) * theta4 (nome τ)))
          atImInfty (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        obtain ⟨C, hC⟩ := h34.bound
        have htend : Tendsto (fun τ : ℍ => ‖theta2 τ‖ * C) atImInfty (𝓝 0) := by
          simpa using (tendsto_zero_iff_norm_tendsto_zero.mp isZeroAtImInfty_theta2).mul_const C
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ htend
        filter_upwards [hC] with τ hτ
        rw [norm_mul]
        simpa using mul_le_mul_of_nonneg_left hτ (norm_nonneg (theta2 τ))
      simpa [mul_assoc] using h1
    simpa using hprod_zero.pow 8

lemma theta_prod_ne_zero (τ : ℍ) :
    theta2 τ * theta3 (nome τ) * theta4 (nome τ) ≠ 0 := by
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve prodTheta8
  have hval : ∀ z : ℍ, (theta2 z * theta3 (nome z) * theta4 (nome z)) ^ 8 =
      c * ModularForm.discriminant z := fun z => by
    have := congr_arg (fun f : CuspForm 𝒮ℒ 12 => f z) hc.symm
    exact this
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hI := hval UpperHalfPlane.I
    rw [hc0, zero_mul, pow_eq_zero_iff (by norm_num : 8 ≠ 0)] at hI
    have h3_pos : 0 < (theta3 (nome UpperHalfPlane.I)).re := by
      rw [theta3_nome, jacobiTheta]
      have hs := (summable_norm_theta3_term UpperHalfPlane.I).of_norm
      rw [Complex.re_tsum hs]
      have hterm_re : ∀ m : ℤ,
          (Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 * (UpperHalfPlane.I : ℂ))).re =
            Real.exp (-Real.pi * (m : ℝ) ^ 2) := by
        intro m
        have : Real.pi * Complex.I * (m : ℂ) ^ 2 * (UpperHalfPlane.I : ℂ) =
            ((-Real.pi * (m : ℝ) ^ 2 : ℝ) : ℂ) := by
          simp only [UpperHalfPlane.coe_I]; push_cast; ring_nf; simp [Complex.I_sq]
        rw [this, ← Complex.ofReal_exp, Complex.ofReal_re]
      simp_rw [hterm_re]
      have hsum_re : Summable (fun m : ℤ => Real.exp (-Real.pi * (m : ℝ) ^ 2)) :=
        (Complex.reCLM.summable hs).congr hterm_re
      have hle := Summable.le_tsum hsum_re 0 (fun m _ => (Real.exp_pos _).le)
      have h0 : Real.exp (-Real.pi * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
      linarith
    have h2_pos : 0 < (theta2 UpperHalfPlane.I).re := by
      unfold theta2
      have hs := (summable_norm_theta2_term UpperHalfPlane.I).of_norm
      rw [Complex.re_tsum hs]
      have hterm_re : ∀ m : ℤ,
          (Complex.exp (Real.pi * Complex.I * ((m : ℂ) + 1 / 2) ^ 2 * (UpperHalfPlane.I : ℂ))).re =
            Real.exp (-Real.pi * ((m : ℝ) + 1 / 2) ^ 2) := by
        intro m
        have : Real.pi * Complex.I * ((m : ℂ) + 1 / 2) ^ 2 * (UpperHalfPlane.I : ℂ) =
            ((-Real.pi * ((m : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) := by
          simp only [UpperHalfPlane.coe_I]; push_cast; ring_nf; simp [Complex.I_sq]; ring
        rw [this, ← Complex.ofReal_exp, Complex.ofReal_re]
      simp_rw [hterm_re]
      have hsum_re : Summable (fun m : ℤ => Real.exp (-Real.pi * ((m : ℝ) + 1 / 2) ^ 2)) :=
        (Complex.reCLM.summable hs).congr hterm_re
      have hle := Summable.le_tsum hsum_re 0 (fun m _ => (Real.exp_pos _).le)
      exact lt_of_lt_of_le (Real.exp_pos _) hle
    have h4_eq : theta4 (nome UpperHalfPlane.I) = theta2 UpperHalfPlane.I := by
      have hSI : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
        ext; rw [coe_S_smul]; simp [UpperHalfPlane.coe_I]
      have h := theta2_S_smul UpperHalfPlane.I
      rw [hSI] at h
      have h1 : (-Complex.I * (UpperHalfPlane.I : ℂ)) = 1 := by
        simp [UpperHalfPlane.coe_I]
      rw [h1, Complex.one_cpow, one_mul] at h
      exact h.symm
    have h3_ne : theta3 (nome UpperHalfPlane.I) ≠ 0 := fun h0 => by
      rw [h0, Complex.zero_re] at h3_pos; exact lt_irrefl 0 h3_pos
    have h2_ne : theta2 UpperHalfPlane.I ≠ 0 := fun h0 => by
      rw [h0, Complex.zero_re] at h2_pos; exact lt_irrefl 0 h2_pos
    have h4_ne : theta4 (nome UpperHalfPlane.I) ≠ 0 := h4_eq ▸ h2_ne
    exact mul_ne_zero (mul_ne_zero h2_ne h3_ne) h4_ne hI
  intro h0
  have hτ := hval τ
  rw [h0, zero_pow (by norm_num : 8 ≠ 0)] at hτ
  exact mul_ne_zero hc_ne (ModularForm.discriminant_ne_zero τ) hτ.symm

lemma theta2_ne_zero (τ : ℍ) : theta2 τ ≠ 0 := fun h =>
  theta_prod_ne_zero τ (by simp [h])

lemma theta3_nome_ne_zero (τ : ℍ) : theta3 (nome τ) ≠ 0 := fun h =>
  theta_prod_ne_zero τ (by simp [h])

lemma theta4_nome_ne_zero (τ : ℍ) : theta4 (nome τ) ≠ 0 := fun h =>
  theta_prod_ne_zero τ (by simp [h])

lemma C_th_ne_zero (τ : ℍ) : C_th τ ≠ 0 := by
  have h5τ : 0 < (5 * (τ : ℂ)).im := by
    have : (5 * (τ : ℂ)).im = 5 * (τ : ℂ).im := by simp
    linarith [τ.2]
  let τ5 : ℍ := ⟨5 * (τ : ℂ), h5τ⟩
  have h : C_th τ = theta3 (nome τ5) := by
    unfold C_th
    congr 1
    rw [nome, nome, ← Complex.exp_nat_mul]
    congr 1; simp [τ5]; ring
  rw [h]
  exact theta3_nome_ne_zero τ5

/-! ### Section 2: The theta subgroup Gamma_theta, its character eps, and modularity of theta_3^2 -/

lemma gammaTheta_mul_zmod2 :
    ∀ a b c d e f g h : ZMod 2,
      a * d - b * c = 1 → e * h - f * g = 1 →
      a = d → b = c → e = h → f = g →
      a * e + b * g = c * f + d * h ∧ a * f + b * h = c * e + d * g := by
  decide

/-- The theta subgroup Gamma_theta = <S, T^2> of SL(2, Z), index 3 in SL(2, Z). -/
def GammaTheta : Subgroup SL(2, ℤ) where
  carrier := {g | (g 0 0 : ZMod 2) = (g 1 1 : ZMod 2) ∧ (g 0 1 : ZMod 2) = (g 1 0 : ZMod 2)}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    have hdetx : (x 0 0 : ZMod 2) * x 1 1 - x 0 1 * x 1 0 = 1 := by
      have h := congrArg (Int.cast : ℤ → ZMod 2) x.prop
      rw [Matrix.det_fin_two] at h; simpa using h
    have hdety : (y 0 0 : ZMod 2) * y 1 1 - y 0 1 * y 1 0 = 1 := by
      have h := congrArg (Int.cast : ℤ → ZMod 2) y.prop
      rw [Matrix.det_fin_two] at h; simpa using h
    have hmul := gammaTheta_mul_zmod2 (x 0 0) (x 0 1) (x 1 0) (x 1 1)
      (y 0 0) (y 0 1) (y 1 0) (y 1 1) hdetx hdety hx.1 hx.2 hy.1 hy.2
    refine ⟨?_, ?_⟩
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hmul.1
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hmul.2
  inv_mem' {x} hx := by
    change ((x⁻¹ 0 0 : ℤ) : ZMod 2) = (x⁻¹ 1 1 : ℤ) ∧ ((x⁻¹ 0 1 : ℤ) : ZMod 2) = (x⁻¹ 1 0 : ℤ)
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    have hneg : ∀ u : ZMod 2, -u = u := by decide
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, hneg]
    exact ⟨hx.1.symm, hx.2⟩

lemma S_mem_GammaTheta : ModularGroup.S ∈ GammaTheta := by
  show ((ModularGroup.S 0 0 : ℤ) : ZMod 2) = ModularGroup.S 1 1 ∧
    ((ModularGroup.S 0 1 : ℤ) : ZMod 2) = ModularGroup.S 1 0
  simp [ModularGroup.S]

lemma T_sq_mem_GammaTheta : ModularGroup.T ^ 2 ∈ GammaTheta := by
  show ((ModularGroup.T ^ 2 : SL(2, ℤ)) 0 0 : ZMod 2) = (ModularGroup.T ^ 2 : SL(2, ℤ)) 1 1 ∧
    ((ModularGroup.T ^ 2 : SL(2, ℤ)) 0 1 : ZMod 2) = (ModularGroup.T ^ 2 : SL(2, ℤ)) 1 0
  rw [SL2_T_sq_coe]
  decide

lemma T_not_mem_GammaTheta : ModularGroup.T ∉ GammaTheta := by
  intro h
  have h2 := h.2
  simp [ModularGroup.T] at h2

lemma SL2_S_inv_coe : ((ModularGroup.S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, 0] := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]

lemma SL2_T_inv_coe : ((ModularGroup.T⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 0, 1] := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.T]

lemma SL2_T_sq_inv_coe : (((ModularGroup.T ^ 2)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -2; 0, 1] := by
  let M : SL(2, ℤ) := ⟨!![1, -2; 0, 1], by simp [Matrix.det_fin_two]⟩
  have h : (ModularGroup.T ^ 2 : SL(2, ℤ)) * M = 1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, SL2_T_sq_coe]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv : (ModularGroup.T ^ 2 : SL(2, ℤ))⁻¹ = M := inv_eq_of_mul_eq_one_right h
  rw [hinv]

lemma SL2_S_mul_ST :
    ModularGroup.S * (ModularGroup.S * ModularGroup.T) =
      ModularGroup.T * (ModularGroup.S * ModularGroup.S) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ModularGroup.S, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]

lemma SL2_S_inv_mul_T :
    ModularGroup.S⁻¹ * ModularGroup.T =
      (ModularGroup.S * ModularGroup.T) * (ModularGroup.S * ModularGroup.S) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, SL2_S_inv_coe]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ModularGroup.S, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]

lemma SL2_T_mul_ST :
    ModularGroup.T * (ModularGroup.S * ModularGroup.T) =
      (ModularGroup.S * ModularGroup.T) *
        (ModularGroup.S * ModularGroup.S * (ModularGroup.T ^ 2)⁻¹ * ModularGroup.S) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, SL2_T_sq_inv_coe]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ModularGroup.S, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]

lemma SL2_T_inv_mul_ST :
    ModularGroup.T⁻¹ * (ModularGroup.S * ModularGroup.T) =
      (ModularGroup.S * ModularGroup.T) *
        (ModularGroup.S⁻¹ * (ModularGroup.T ^ 2) * (ModularGroup.S * ModularGroup.S)) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, SL2_T_inv_coe, SL2_S_inv_coe, SL2_T_sq_coe]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ModularGroup.S, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]

lemma SL2_T_inv_eq_T_mul_T_sq_inv :
    ModularGroup.T⁻¹ = ModularGroup.T * (ModularGroup.T ^ 2)⁻¹ := by
  rw [sq, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Every element of SL(2, Z) lies in one of the 3 left cosets {1, T, S*T} * <S, T^2>. -/
lemma SL2Z_mem_three_cosets_closure (g : SL(2, ℤ)) :
    let H := Subgroup.closure ({ModularGroup.S, ModularGroup.T ^ 2} : Set SL(2, ℤ))
    g ∈ H ∨ ModularGroup.T⁻¹ * g ∈ H ∨ (ModularGroup.S * ModularGroup.T)⁻¹ * g ∈ H := by
  intro H
  let K : Set SL(2, ℤ) :=
    {x | x ∈ H ∨ ModularGroup.T⁻¹ * x ∈ H ∨ (ModularGroup.S * ModularGroup.T)⁻¹ * x ∈ H}
  have hS : ModularGroup.S ∈ H := Subgroup.subset_closure (by simp)
  have hT2 : ModularGroup.T ^ 2 ∈ H := Subgroup.subset_closure (by simp)
  have hS_left : ∀ x ∈ K, ModularGroup.S * x ∈ K := by
    rintro x (hx | hx | hx)
    · exact Or.inl (H.mul_mem hS hx)
    · right; right
      have : (ModularGroup.S * ModularGroup.T)⁻¹ * (ModularGroup.S * x) = ModularGroup.T⁻¹ * x := by
        group
      rw [this]; exact hx
    · right; left
      have h1 : ModularGroup.S * x = ModularGroup.T * (ModularGroup.S * ModularGroup.S) *
          ((ModularGroup.S * ModularGroup.T)⁻¹ * x) := by
        rw [← SL2_S_mul_ST]; group
      have h2 : ModularGroup.T⁻¹ * (ModularGroup.S * x) =
          (ModularGroup.S * ModularGroup.S) * ((ModularGroup.S * ModularGroup.T)⁻¹ * x) := by
        rw [h1]; group
      rw [h2]; exact H.mul_mem (H.mul_mem hS hS) hx
  have hSinv_left : ∀ x ∈ K, ModularGroup.S⁻¹ * x ∈ K := by
    rintro x (hx | hx | hx)
    · exact Or.inl (H.mul_mem (H.inv_mem hS) hx)
    · right; right
      have h1 : ModularGroup.S⁻¹ * x =
          (ModularGroup.S * ModularGroup.T) * (ModularGroup.S * ModularGroup.S) *
            (ModularGroup.T⁻¹ * x) := by
        rw [← SL2_S_inv_mul_T]; group
      have h2 : (ModularGroup.S * ModularGroup.T)⁻¹ * (ModularGroup.S⁻¹ * x) =
          (ModularGroup.S * ModularGroup.S) * (ModularGroup.T⁻¹ * x) := by
        rw [h1]; group
      rw [h2]; exact H.mul_mem (H.mul_mem hS hS) hx
    · right; left
      have : ModularGroup.T⁻¹ * (ModularGroup.S⁻¹ * x) =
          (ModularGroup.S * ModularGroup.T)⁻¹ * x := by group
      rw [this]; exact hx
  have hT_left : ∀ x ∈ K, ModularGroup.T * x ∈ K := by
    rintro x (hx | hx | hx)
    · right; left
      simpa [← mul_assoc] using hx
    · left
      have : ModularGroup.T * x = (ModularGroup.T ^ 2) * (ModularGroup.T⁻¹ * x) := by
        rw [sq]; group
      rw [this]; exact H.mul_mem hT2 hx
    · right; right
      have h1 : ModularGroup.T * x =
          (ModularGroup.S * ModularGroup.T) *
            (ModularGroup.S * ModularGroup.S * (ModularGroup.T ^ 2)⁻¹ * ModularGroup.S) *
            ((ModularGroup.S * ModularGroup.T)⁻¹ * x) := by
        rw [← SL2_T_mul_ST]; group
      have h2 : (ModularGroup.S * ModularGroup.T)⁻¹ * (ModularGroup.T * x) =
          (ModularGroup.S * ModularGroup.S * (ModularGroup.T ^ 2)⁻¹ * ModularGroup.S) *
            ((ModularGroup.S * ModularGroup.T)⁻¹ * x) := by
        rw [h1]; group
      rw [h2]
      exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hS hS) (H.inv_mem hT2)) hS) hx
  have hTinv_left : ∀ x ∈ K, ModularGroup.T⁻¹ * x ∈ K := by
    rintro x (hx | hx | hx)
    · right; left
      have h1 : ModularGroup.T⁻¹ * x = ModularGroup.T * ((ModularGroup.T ^ 2)⁻¹ * x) := by
        rw [SL2_T_inv_eq_T_mul_T_sq_inv]; group
      have h2 : ModularGroup.T⁻¹ * (ModularGroup.T⁻¹ * x) = (ModularGroup.T ^ 2)⁻¹ * x := by
        rw [h1]; group
      rw [h2]; exact H.mul_mem (H.inv_mem hT2) hx
    · left
      exact hx
    · right; right
      have h1 : ModularGroup.T⁻¹ * x =
          (ModularGroup.S * ModularGroup.T) *
            (ModularGroup.S⁻¹ * (ModularGroup.T ^ 2) * (ModularGroup.S * ModularGroup.S)) *
            ((ModularGroup.S * ModularGroup.T)⁻¹ * x) := by
        rw [← SL2_T_inv_mul_ST]; group
      have h2 : (ModularGroup.S * ModularGroup.T)⁻¹ * (ModularGroup.T⁻¹ * x) =
          (ModularGroup.S⁻¹ * (ModularGroup.T ^ 2) * (ModularGroup.S * ModularGroup.S)) *
            ((ModularGroup.S * ModularGroup.T)⁻¹ * x) := by
        rw [h1]; group
      rw [h2]
      exact H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem hS) hT2) (H.mul_mem hS hS)) hx
  let Stab : Subgroup SL(2, ℤ) :=
    { carrier := {a | ∀ x, x ∈ K ↔ a * x ∈ K}
      one_mem' := fun x => by simp
      mul_mem' := fun {a b} ha hb x => by rw [mul_assoc, ← ha, ← hb]
      inv_mem' := fun {a} ha x => by
        have h := ha (a⁻¹ * x)
        simpa [mul_inv_cancel_left] using h.symm }
  have hS_stab : ModularGroup.S ∈ Stab := fun x =>
    ⟨hS_left x, fun h => by simpa [inv_mul_cancel_left] using hSinv_left (ModularGroup.S * x) h⟩
  have hT_stab : ModularGroup.T ∈ Stab := fun x =>
    ⟨hT_left x, fun h => by simpa [inv_mul_cancel_left] using hTinv_left (ModularGroup.T * x) h⟩
  have htop : Stab = ⊤ := by
    rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    intro a ha
    rcases ha with rfl | rfl
    · exact hS_stab
    · exact hT_stab
  have hg : g ∈ Stab := htop.symm ▸ Subgroup.mem_top g
  have h1K : (1 : SL(2, ℤ)) ∈ K := Or.inl H.one_mem
  have hgK : g ∈ K := by simpa using (hg 1).mp h1K
  exact hgK

lemma GammaTheta_eq_closure :
    GammaTheta = Subgroup.closure ({ModularGroup.S, ModularGroup.T ^ 2} : Set SL(2, ℤ)) := by
  apply le_antisymm
  · intro g hg
    have hHle : Subgroup.closure ({ModularGroup.S, ModularGroup.T ^ 2} : Set SL(2, ℤ)) ≤ GammaTheta := by
      rw [Subgroup.closure_le]
      intro a ha
      rcases ha with rfl | rfl
      · exact S_mem_GammaTheta
      · exact T_sq_mem_GammaTheta
    rcases SL2Z_mem_three_cosets_closure g with h1 | h2 | h3
    · exact h1
    · exfalso
      have hTg : ModularGroup.T⁻¹ * g ∈ GammaTheta := hHle h2
      have hTinv : ModularGroup.T⁻¹ ∈ GammaTheta := by
        have := GammaTheta.mul_mem hTg (GammaTheta.inv_mem hg)
        simpa [mul_assoc] using this
      exact T_not_mem_GammaTheta (by simpa using GammaTheta.inv_mem hTinv)
    · exfalso
      have hSTg : (ModularGroup.S * ModularGroup.T)⁻¹ * g ∈ GammaTheta := hHle h3
      have hSTinv : (ModularGroup.S * ModularGroup.T)⁻¹ ∈ GammaTheta := by
        have := GammaTheta.mul_mem hSTg (GammaTheta.inv_mem hg)
        simpa [mul_assoc] using this
      have hST : ModularGroup.S * ModularGroup.T ∈ GammaTheta := by
        simpa using GammaTheta.inv_mem hSTinv
      have hT : ModularGroup.T ∈ GammaTheta := by
        have := GammaTheta.mul_mem (GammaTheta.inv_mem S_mem_GammaTheta) hST
        simpa [← mul_assoc] using this
      exact T_not_mem_GammaTheta hT
  · rw [Subgroup.closure_le]
    intro a ha
    rcases ha with rfl | rfl
    · exact S_mem_GammaTheta
    · exact T_sq_mem_GammaTheta

/-- Discrete logarithm (in ZMod 4, base -I) of the theta_3^2 multiplier on Gamma_theta. -/
def epsLog (c d : ZMod 4) : ZMod 4 :=
  if d = 1 then 0
  else if d = 3 then 2
  else if c = 1 then 1
  else 3

lemma epsLog_mul_zmod4_aux :
    ∀ c d g h : ZMod 4, ∀ k1 k2 : Bool,
      let e : ZMod 4 := h + if k1 then 2 else 0
      let f : ZMod 4 := g + if k2 then 2 else 0
      (c + d).val % 2 = 1 → e * h - f * g = 1 →
      epsLog (c * e + d * g) (c * f + d * h) = epsLog c d + epsLog g h := by
  decide

lemma zmod4_eq_add_two_of_zmod2_eq {x y : ℤ} (h : (x : ZMod 2) = (y : ZMod 2)) :
    ∃ k : Bool, (x : ZMod 4) = (y : ZMod 4) + if k then 2 else 0 := by
  have hdvd : ((2 : ℕ) : ℤ) ∣ x - y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr h
  rcases hdvd with ⟨q, hq⟩
  have hmod : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hmod with hm | hm
  · refine ⟨false, ?_⟩
    have h4 : ((4 : ℕ) : ℤ) ∣ x - y := ⟨q / 2, by omega⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h4
    push_cast at h4
    simpa using sub_eq_zero.mp h4
  · refine ⟨true, ?_⟩
    have h4 : ((4 : ℕ) : ℤ) ∣ x - (y + 2) := ⟨q / 2, by omega⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h4
    push_cast at h4
    simpa using sub_eq_zero.mp h4

lemma zmod4_sum_odd_of_gammaTheta (x : GammaTheta) :
    (((x.1 1 0 : ZMod 4) + (x.1 1 1 : ZMod 4)).val) % 2 = 1 := by
  have hdet : (x.1 0 0 : ZMod 2) * x.1 1 1 - x.1 0 1 * x.1 1 0 = 1 := by
    have h := congrArg (Int.cast : ℤ → ZMod 2) x.1.prop
    rw [Matrix.det_fin_two] at h; simpa using h
  rw [x.2.1, x.2.2] at hdet
  have hsum2 : ((x.1 1 0 + x.1 1 1 : ℤ) : ZMod 2) = 1 := by
    have hfin : ∀ u v : ZMod 2, v * v - u * u = 1 → u + v = 1 := by decide
    push_cast
    exact hfin _ _ hdet
  have hodd : (x.1 1 0 + x.1 1 1) % 2 = 1 := by
    have hnot : ¬ ((2 : ℕ) : ℤ) ∣ (x.1 1 0 + x.1 1 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hsum2]; decide
    omega
  have hmod4 : (x.1 1 0 + x.1 1 1) % 4 = 1 ∨ (x.1 1 0 + x.1 1 1) % 4 = 3 := by omega
  rcases hmod4 with hm | hm
  · have hz : ((x.1 1 0 : ZMod 4) + (x.1 1 1 : ZMod 4)) = 1 := by
      have h4 : ((4 : ℕ) : ℤ) ∣ (x.1 1 0 + x.1 1 1) - 1 := by omega
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h4
      push_cast at h4; exact sub_eq_zero.mp h4
    rw [hz]; decide
  · have hz : ((x.1 1 0 : ZMod 4) + (x.1 1 1 : ZMod 4)) = 3 := by
      have h4 : ((4 : ℕ) : ℤ) ∣ (x.1 1 0 + x.1 1 1) - 3 := by omega
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h4
      push_cast at h4; exact sub_eq_zero.mp h4
    rw [hz]; decide

/-- The character eps : GammaTheta ->* C^x for theta_3^2. -/
noncomputable def eps : GammaTheta →* ℂˣ where
  toFun g := (Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)) ^
    (epsLog (g.1 1 0 : ZMod 4) (g.1 1 1 : ZMod 4)).val
  map_one' := by
    have : epsLog (0 : ZMod 4) (1 : ZMod 4) = 0 := by decide
    simp [this]
  map_mul' x y := by
    have hdety : (y.1 0 0 : ZMod 4) * y.1 1 1 - y.1 0 1 * y.1 1 0 = 1 := by
      have h := congrArg (Int.cast : ℤ → ZMod 4) y.1.prop
      rw [Matrix.det_fin_two] at h; simpa using h
    obtain ⟨k1, hk1⟩ := zmod4_eq_add_two_of_zmod2_eq y.2.1
    obtain ⟨k2, hk2⟩ := zmod4_eq_add_two_of_zmod2_eq y.2.2
    have hdety' : ((y.1 1 1 : ZMod 4) + if k1 then 2 else 0) * (y.1 1 1 : ZMod 4) -
        ((y.1 1 0 : ZMod 4) + if k2 then 2 else 0) * (y.1 1 0 : ZMod 4) = 1 := by
      rw [← hk1, ← hk2]; exact hdety
    have heq := epsLog_mul_zmod4_aux (x.1 1 0) (x.1 1 1) (y.1 1 0) (y.1 1 1) k1 k2
      (zmod4_sum_odd_of_gammaTheta x) hdety'
    rw [← hk1, ← hk2] at heq
    have hmat10 : (((x * y).1 1 0 : ℤ) : ZMod 4) =
        (x.1 1 0 : ZMod 4) * y.1 0 0 + (x.1 1 1 : ZMod 4) * y.1 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hmat11 : (((x * y).1 1 1 : ℤ) : ZMod 4) =
        (x.1 1 0 : ZMod 4) * y.1 0 1 + (x.1 1 1 : ZMod 4) * y.1 1 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmat10, hmat11, heq, ← pow_add]
    set u : ℂˣ := Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
    have hu4 : u ^ 4 = 1 := by
      ext; simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; norm_num
    set a := epsLog (x.1 1 0 : ZMod 4) (x.1 1 1 : ZMod 4)
    set b := epsLog (y.1 1 0 : ZMod 4) (y.1 1 1 : ZMod 4)
    have hmod : (a + b).val = (a.val + b.val) % 4 := ZMod.val_add a b
    rw [hmod]
    have hdiv : a.val + b.val = 4 * ((a.val + b.val) / 4) + (a.val + b.val) % 4 :=
      (Nat.div_add_mod _ 4).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, hu4, one_pow, one_mul]

lemma eps_S : (eps ⟨ModularGroup.S, S_mem_GammaTheta⟩ : ℂ) = -Complex.I := by
  have h1 : ((ModularGroup.S 1 0 : ℤ) : ZMod 4) = 1 := by simp [ModularGroup.S]
  have h2 : ((ModularGroup.S 1 1 : ℤ) : ZMod 4) = 0 := by simp [ModularGroup.S]
  have h3 : (epsLog (1 : ZMod 4) (0 : ZMod 4)).val = 1 := by decide
  change ((-Complex.I) : ℂ) ^ (epsLog ((ModularGroup.S 1 0 : ℤ) : ZMod 4)
    ((ModularGroup.S 1 1 : ℤ) : ZMod 4)).val = -Complex.I
  rw [h1, h2, h3, pow_one]

lemma eps_T_sq : (eps ⟨ModularGroup.T ^ 2, T_sq_mem_GammaTheta⟩ : ℂ) = 1 := by
  have h1 : (((ModularGroup.T ^ 2 : SL(2, ℤ)) 1 0 : ℤ) : ZMod 4) = 0 := by
    rw [SL2_T_sq_coe]; decide
  have h2 : (((ModularGroup.T ^ 2 : SL(2, ℤ)) 1 1 : ℤ) : ZMod 4) = 1 := by
    rw [SL2_T_sq_coe]; decide
  have h3 : (epsLog (0 : ZMod 4) (1 : ZMod 4)).val = 0 := by decide
  change ((-Complex.I) : ℂ) ^ (epsLog (((ModularGroup.T ^ 2 : SL(2, ℤ)) 1 0 : ℤ) : ZMod 4)
    (((ModularGroup.T ^ 2 : SL(2, ℤ)) 1 1 : ℤ) : ZMod 4)).val = 1
  rw [h1, h2, h3, pow_zero]

/-- Modular transformation of jacobiTheta^2 on all of Gamma_theta. -/
theorem jacobiTheta_sq_smul_GammaTheta (g : GammaTheta) (τ : ℍ) :
    jacobiTheta ((g.1 • τ : ℍ) : ℂ) ^ 2 =
      (eps g : ℂ) * denom (Matrix.SpecialLinearGroup.mapGL ℝ g.1) τ * jacobiTheta (τ : ℂ) ^ 2 := by
  have hmain : ∀ (γ : SL(2, ℤ)) (hcl : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T ^ 2} : Set SL(2, ℤ)))
      (τ : ℍ),
      jacobiTheta ((γ • τ : ℍ) : ℂ) ^ 2 =
        (eps ⟨γ, GammaTheta_eq_closure ▸ hcl⟩ : ℂ) *
          denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ * jacobiTheta (τ : ℂ) ^ 2 := by
    intro γ hcl
    induction hcl using Subgroup.closure_induction with
    | mem a ha =>
      intro τ
      rcases ha with rfl | rfl
      · have hS := jacobiTheta_S_smul τ
        rw [hS, mul_pow, cpow_half_sq, eps_S, denom_S_eq]
      · have hT2 := jacobiTheta_T_sq_smul τ
        rw [hT2, eps_T_sq, denom_T_sq_eq, one_mul, one_mul]
    | one =>
      intro τ
      have hone : (eps ⟨1, GammaTheta.one_mem⟩ : ℂ) = 1 := congrArg Units.val eps.map_one
      simp [hone]
    | mul a b ha hb iha ihb =>
      intro τ
      have haG : a ∈ GammaTheta := GammaTheta_eq_closure ▸ ha
      have hbG : b ∈ GammaTheta := GammaTheta_eq_closure ▸ hb
      rw [mul_smul, iha (b • τ), ihb τ]
      have heps : (eps ⟨a * b, GammaTheta.mul_mem haG hbG⟩ : ℂ) =
          (eps ⟨a, haG⟩ : ℂ) * (eps ⟨b, hbG⟩ : ℂ) := by
        simpa using congrArg Units.val (eps.map_mul ⟨a, haG⟩ ⟨b, hbG⟩)
      have hcoc := SL2_denom_cocycle a b τ
      rw [heps, hcoc]
      ring
    | inv a ha iha =>
      intro τ
      have haG : a ∈ GammaTheta := GammaTheta_eq_closure ▸ ha
      have hinv := iha (a⁻¹ • τ)
      rw [smul_inv_smul] at hinv
      have heps_inv : (eps ⟨a⁻¹, GammaTheta.inv_mem haG⟩ : ℂ) * (eps ⟨a, haG⟩ : ℂ) = 1 := by
        have hmul := congrArg Units.val (eps.map_mul ⟨a⁻¹, GammaTheta.inv_mem haG⟩ ⟨a, haG⟩)
        have hprod : (⟨a⁻¹, GammaTheta.inv_mem haG⟩ : GammaTheta) * ⟨a, haG⟩ = 1 :=
          Subtype.ext (inv_mul_cancel a)
        rw [hprod, eps.map_one, Units.val_one, Units.val_mul] at hmul
        exact hmul.symm
      have hcoc : denom (Matrix.SpecialLinearGroup.mapGL ℝ a) ((a⁻¹ • τ : ℍ) : ℂ) *
          denom (Matrix.SpecialLinearGroup.mapGL ℝ a⁻¹) τ = 1 := by
        have := SL2_denom_cocycle a a⁻¹ τ
        rw [mul_inv_cancel] at this
        have hd1 : denom (Matrix.SpecialLinearGroup.mapGL ℝ (1 : SL(2, ℤ))) τ = 1 := by
          simp [denom, Matrix.SpecialLinearGroup.mapGL]
        rw [hd1] at this
        exact this.symm
      calc
        jacobiTheta ((a⁻¹ • τ : ℍ) : ℂ) ^ 2
            = ((eps ⟨a⁻¹, GammaTheta.inv_mem haG⟩ : ℂ) *
                denom (Matrix.SpecialLinearGroup.mapGL ℝ a⁻¹) τ) *
                ((eps ⟨a, haG⟩ : ℂ) * denom (Matrix.SpecialLinearGroup.mapGL ℝ a) ((a⁻¹ • τ : ℍ) : ℂ) *
                  jacobiTheta ((a⁻¹ • τ : ℍ) : ℂ) ^ 2) := by
              linear_combination
                (denom (Matrix.SpecialLinearGroup.mapGL ℝ a⁻¹) τ *
                  denom (Matrix.SpecialLinearGroup.mapGL ℝ a) ((a⁻¹ • τ : ℍ) : ℂ) *
                  jacobiTheta ((a⁻¹ • τ : ℍ) : ℂ) ^ 2) * heps_inv.symm +
                (jacobiTheta ((a⁻¹ • τ : ℍ) : ℂ) ^ 2) * hcoc.symm
        _ = (eps ⟨a⁻¹, GammaTheta.inv_mem haG⟩ : ℂ) *
              denom (Matrix.SpecialLinearGroup.mapGL ℝ a⁻¹) τ * jacobiTheta (τ : ℂ) ^ 2 := by
              rw [← hinv]
  exact hmain g.1 (GammaTheta_eq_closure ▸ g.2) τ

/-- Modular transformation of theta_2^4 * theta_4^4 (weight 4, trivial character) on Gamma_theta. -/
theorem theta2_pow4_mul_theta4_pow4_smul_GammaTheta (g : GammaTheta) (τ : ℍ) :
    theta2 (g.1 • τ) ^ 4 * theta4 (nome (g.1 • τ)) ^ 4 =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ g.1) τ ^ 4 *
        (theta2 τ ^ 4 * theta4 (nome τ) ^ 4) := by
  have hslash : ∀ γ ∈ (GammaTheta.map (Matrix.SpecialLinearGroup.mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)),
      ((fun z : ℍ => theta2 z ^ 4 * theta4 (nome z) ^ 4) ∣[(4 : ℤ)] γ) =
        fun z : ℍ => theta2 z ^ 4 * theta4 (nome z) ^ 4 := by
    have hcl : (GammaTheta.map (Matrix.SpecialLinearGroup.mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) =
        Subgroup.closure ({(Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S),
          (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ 2))} : Set (GL (Fin 2) ℝ)) := by
      rw [GammaTheta_eq_closure, MonoidHom.map_closure, Set.image_pair]
    rw [SlashInvariantForm.slash_action_generators hcl]
    intro γ hγ
    rcases hγ with rfl | rfl
    · ext z
      change ((fun z : ℍ => theta2 z ^ 4 * theta4 (nome z) ^ 4) ∣[(4 : ℤ)] ModularGroup.S) z = _
      rw [SL_slash_apply, theta2_S_smul, theta4_S_smul]
      have h8 : ((-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ 8 = (z : ℂ) ^ 4 := by
        rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, cpow_half_sq, mul_pow]
        have hI4 : (-Complex.I) ^ 4 = (1 : ℂ) := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; norm_num
        rw [hI4, one_mul]
      have hz : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
      have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) z = (z : ℂ) := denom_S_eq z
      change ((-Complex.I * ↑z) ^ (1 / 2 : ℂ) * theta4 (nome z)) ^ 4 *
        ((-Complex.I * ↑z) ^ (1 / 2 : ℂ) * theta2 z) ^ 4 *
          denom (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) z ^ (-4 : ℤ) = _
      rw [hd]
      calc
        ((-Complex.I * ↑z) ^ (1 / 2 : ℂ) * theta4 (nome z)) ^ 4 *
            ((-Complex.I * ↑z) ^ (1 / 2 : ℂ) * theta2 z) ^ 4 * (↑z) ^ (-4 : ℤ)
            = (((-Complex.I * ↑z) ^ (1 / 2 : ℂ)) ^ 8 * (↑z) ^ (-4 : ℤ)) *
                (theta2 z ^ 4 * theta4 (nome z) ^ 4) := by ring
        _ = ((↑z : ℂ) ^ 4 * (↑z) ^ (-4 : ℤ)) * (theta2 z ^ 4 * theta4 (nome z) ^ 4) := by rw [h8]
        _ = theta2 z ^ 4 * theta4 (nome z) ^ 4 := by
            rw [← zpow_natCast, ← zpow_add₀ hz]; norm_num
    · ext z
      change ((fun z : ℍ => theta2 z ^ 4 * theta4 (nome z) ^ 4) ∣[(4 : ℤ)] (ModularGroup.T ^ 2)) z = _
      rw [SL_slash_apply]
      have hT2z : (ModularGroup.T ^ 2 : SL(2, ℤ)) • z = (2 : ℝ) +ᵥ z := by
        have h := UpperHalfPlane.modular_T_zpow_smul z 2
        simpa using h
      change theta2 ((ModularGroup.T ^ 2 : SL(2, ℤ)) • z) ^ 4 *
        theta4 (nome ((ModularGroup.T ^ 2 : SL(2, ℤ)) • z)) ^ 4 *
          denom (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ 2)) z ^ (-4 : ℤ) = _
      rw [hT2z, denom_T_sq_eq z, theta2_two_vadd_pow_four, theta4_nome_two_vadd]
      simp
  have h := congr_fun (hslash _ (Subgroup.mem_map_of_mem _ g.2)) τ
  change ((fun z : ℍ => theta2 z ^ 4 * theta4 (nome z) ^ 4) ∣[(4 : ℤ)] g.1) τ = _ at h
  rw [SL_slash_apply] at h
  change theta2 (g.1 • τ) ^ 4 * theta4 (nome (g.1 • τ)) ^ 4 *
    denom (Matrix.SpecialLinearGroup.mapGL ℝ g.1) τ ^ (-4 : ℤ) =
    theta2 τ ^ 4 * theta4 (nome τ) ^ 4 at h
  have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ g.1) τ ≠ 0 :=
    UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g.1) τ
  have hmul : denom (Matrix.SpecialLinearGroup.mapGL ℝ g.1) τ ^ 4 *
      denom (Matrix.SpecialLinearGroup.mapGL ℝ g.1) τ ^ (-4 : ℤ) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hd]; norm_num
  calc
    theta2 (g.1 • τ) ^ 4 * theta4 (nome (g.1 • τ)) ^ 4
        = denom (Matrix.SpecialLinearGroup.mapGL ℝ g.1) τ ^ 4 *
            (theta2 (g.1 • τ) ^ 4 * theta4 (nome (g.1 • τ)) ^ 4 *
              denom (Matrix.SpecialLinearGroup.mapGL ℝ g.1) τ ^ (-4 : ℤ)) := by
          linear_combination -(theta2 (g.1 • τ) ^ 4 * theta4 (nome (g.1 • τ)) ^ 4) * hmul
    _ = denom (Matrix.SpecialLinearGroup.mapGL ℝ g.1) τ ^ 4 *
          (theta2 τ ^ 4 * theta4 (nome τ) ^ 4) := by rw [h]

/-! ### Section 3: Cusp boundedness, index bounds, and Sturm-via-Norm vanishing -/

lemma GammaTheta_quotient_surj :
    Function.Surjective (fun i : Fin 3 =>
      match i with
      | ⟨0, _⟩ => (QuotientGroup.mk (1 : SL(2, ℤ)) : SL(2, ℤ) ⧸ GammaTheta)
      | ⟨1, _⟩ => QuotientGroup.mk ModularGroup.T
      | ⟨2, _⟩ => QuotientGroup.mk (ModularGroup.S * ModularGroup.T)) := by
  intro q
  induction q using Quotient.inductionOn with
  | h g =>
    rcases SL2Z_mem_three_cosets_closure g with h1 | h2 | h3
    · refine ⟨0, ?_⟩
      change (⟦(1 : SL(2, ℤ))⟧ : SL(2, ℤ) ⧸ GammaTheta) = ⟦g⟧
      rw [QuotientGroup.eq, inv_one, one_mul, GammaTheta_eq_closure]
      exact h1
    · refine ⟨1, ?_⟩
      change (⟦ModularGroup.T⟧ : SL(2, ℤ) ⧸ GammaTheta) = ⟦g⟧
      rw [QuotientGroup.eq, GammaTheta_eq_closure]
      exact h2
    · refine ⟨2, ?_⟩
      change (⟦ModularGroup.S * ModularGroup.T⟧ : SL(2, ℤ) ⧸ GammaTheta) = ⟦g⟧
      rw [QuotientGroup.eq, GammaTheta_eq_closure]
      exact h3

instance instFiniteQuotientGammaTheta : Finite (SL(2, ℤ) ⧸ GammaTheta) :=
  Finite.of_surjective _ GammaTheta_quotient_surj

instance instFiniteIndexGammaTheta : GammaTheta.FiniteIndex :=
  Subgroup.finiteIndex_of_finite_quotient

lemma GammaTheta_card_quotient_le : Nat.card (SL(2, ℤ) ⧸ GammaTheta) ≤ 3 := by
  have h := Nat.card_le_card_of_surjective _ GammaTheta_quotient_surj
  simpa using h

lemma card_quotient_mapGL_eq (Γ : Subgroup SL(2, ℤ)) :
    Nat.card (𝒮ℒ ⧸ (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)).subgroupOf 𝒮ℒ) =
      Nat.card (SL(2, ℤ) ⧸ Γ) := by
  let e : SL(2, ℤ) ⧸ Γ ≃ 𝒮ℒ ⧸ (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)).subgroupOf 𝒮ℒ :=
    { toFun := Quotient.lift
        (fun g : SL(2, ℤ) =>
          (QuotientGroup.mk ⟨Matrix.SpecialLinearGroup.mapGL ℝ g, ⟨g, rfl⟩⟩ :
            𝒮ℒ ⧸ (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)).subgroupOf 𝒮ℒ))
        (fun a b hab => by
          have hab' : a⁻¹ * b ∈ Γ := QuotientGroup.leftRel_apply.mp hab
          apply QuotientGroup.eq.mpr
          change (Matrix.SpecialLinearGroup.mapGL ℝ a)⁻¹ *
              Matrix.SpecialLinearGroup.mapGL ℝ b ∈ Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)
          rw [← map_inv, ← map_mul]
          exact Subgroup.mem_map_of_mem _ hab')
      invFun := Quotient.lift
        (fun x : 𝒮ℒ => (QuotientGroup.mk (Classical.choose x.2) : SL(2, ℤ) ⧸ Γ))
        (fun x y hxy => by
          have hxy' : (x.1)⁻¹ * y.1 ∈ Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ) := by
            simpa [Subgroup.mem_subgroupOf] using QuotientGroup.leftRel_apply.mp hxy
          rcases hxy' with ⟨γ, hγ, hγeq⟩
          apply QuotientGroup.eq.mpr
          have hx := Classical.choose_spec x.2
          have hy := Classical.choose_spec y.2
          have heq : Matrix.SpecialLinearGroup.mapGL ℝ ((Classical.choose x.2)⁻¹ * Classical.choose y.2) =
              Matrix.SpecialLinearGroup.mapGL ℝ γ := by
            rw [map_mul, map_inv, hx, hy, hγeq]
          have h := Matrix.SpecialLinearGroup.mapGL_injective (R := ℤ) (S := ℝ) heq
          rwa [h])
      left_inv := fun q => by
        induction q using Quotient.inductionOn with
        | h g =>
          change (QuotientGroup.mk (Classical.choose (⟨g, rfl⟩ : Matrix.SpecialLinearGroup.mapGL ℝ g ∈ 𝒮ℒ)) :
            SL(2, ℤ) ⧸ Γ) = QuotientGroup.mk g
          have hc := Classical.choose_spec (⟨g, rfl⟩ : Matrix.SpecialLinearGroup.mapGL ℝ g ∈ 𝒮ℒ)
          have h := Matrix.SpecialLinearGroup.mapGL_injective (R := ℤ) (S := ℝ) hc
          rw [h]
      right_inv := fun q => by
        induction q using Quotient.inductionOn with
        | h x =>
          change (QuotientGroup.mk ⟨Matrix.SpecialLinearGroup.mapGL ℝ (Classical.choose x.2), _⟩ :
            𝒮ℒ ⧸ (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)).subgroupOf 𝒮ℒ) = QuotientGroup.mk x
          have hc := Classical.choose_spec x.2
          congr 1
          exact Subtype.ext hc }
  exact (Nat.card_congr e).symm

/-! #### Cusp boundedness algebra and explicit cusp boundedness of theta building blocks -/

lemma SL_slash_apply' (f : ℍ → ℂ) (k : ℤ) (γ : SL(2, ℤ)) (τ : ℍ) :
    (f ∣[k] γ) τ = f (γ • τ) * denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (-k) := by
  rw [SL_slash_apply]; rfl

lemma isBoundedAtImInfty_pow {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) (n : ℕ) :
    IsBoundedAtImInfty (fun τ => f τ ^ n) :=
  (hf.pow n).trans_eventuallyEq (Eventually.of_forall fun _ => by simp)

lemma isBoundedAt_mul_of_isCusp_SL2Z {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ)
    {f g : ℍ → ℂ} {k₁ k₂ : ℤ}
    (hf : OnePoint.IsBoundedAt c f k₁) (hg : OnePoint.IsBoundedAt c g k₂) :
    OnePoint.IsBoundedAt c (fun τ => f τ * g τ) (k₁ + k₂) := by
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc] at hf hg ⊢
  intro γ hγ
  have hmul : ((fun τ => f τ * g τ) ∣[k₁ + k₂] γ) = (f ∣[k₁] γ) * (g ∣[k₂] γ) := by
    ext τ
    simp only [SL_slash_apply', Pi.mul_apply]
    have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ≠ 0 :=
      UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
    rw [neg_add, zpow_add₀ hd]
    ring
  rw [hmul]
  exact (hf γ hγ).mul (hg γ hγ)

lemma isBoundedAt_pow_of_isCusp_SL2Z {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ)
    {f : ℍ → ℂ} {k : ℤ} (hf : OnePoint.IsBoundedAt c f k) (n : ℕ) :
    OnePoint.IsBoundedAt c (fun τ => f τ ^ n) ((n : ℤ) * k) := by
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc] at hf ⊢
  intro γ hγ
  have hpow : ((fun τ => f τ ^ n) ∣[(n : ℤ) * k] γ) = fun τ => (f ∣[k] γ) τ ^ n := by
    ext τ
    simp only [SL_slash_apply']
    rw [mul_pow, ← zpow_natCast (_ ^ (-k)), ← zpow_mul]
    congr 2
    ring
  rw [hpow]
  exact isBoundedAtImInfty_pow (hf γ hγ) n

lemma isBoundedAt_const_mul_of_isCusp_SL2Z {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ)
    {f : ℍ → ℂ} {k : ℤ} (a : ℂ) (hf : OnePoint.IsBoundedAt c f k) :
    OnePoint.IsBoundedAt c (fun τ => a * f τ) k := by
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc] at hf ⊢
  intro γ hγ
  have hsmul : ((fun τ => a * f τ) ∣[k] γ) = fun τ => a * (f ∣[k] γ) τ := by
    ext τ; simp only [SL_slash_apply]; ring
  rw [hsmul]
  exact (hf γ hγ).const_mul_left a

lemma isBoundedAt_sub_of_isCusp_SL2Z {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ)
    {f g : ℍ → ℂ} {k : ℤ}
    (hf : OnePoint.IsBoundedAt c f k) (hg : OnePoint.IsBoundedAt c g k) :
    OnePoint.IsBoundedAt c (fun τ => f τ - g τ) k := by
  have hsub : (fun τ => f τ - g τ) = (fun τ => f τ + (-1 : ℂ) * g τ) := by ext τ; ring
  rw [hsub]
  exact hf.add (isBoundedAt_const_mul_of_isCusp_SL2Z hc (-1) hg)

lemma isBoundedAt_sum_of_isCusp_SL2Z {ι : Type*} {s : Finset ι} {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ)
    {f : ι → ℍ → ℂ} {k : ℤ} (hf : ∀ i ∈ s, OnePoint.IsBoundedAt c (f i) k) :
    OnePoint.IsBoundedAt c (fun τ => ∑ i ∈ s, f i τ) k := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    have h0 : ((fun _ : ℍ => (0 : ℂ)) ∣[k] γ) = 0 := by ext τ; simp [SL_slash_apply]
    simp only [Finset.sum_empty, h0]
    exact Asymptotics.isBigO_zero _ _
  | insert a s ha ih =>
    have hsum : (fun τ => ∑ i ∈ insert a s, f i τ) = (fun τ => f a τ + ∑ i ∈ s, f i τ) := by
      ext τ; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isCusp_rat_smul {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) (α : GL (Fin 2) ℚ) :
    IsCusp ((α.map (Rat.castHom ℝ)) • c) 𝒮ℒ := by
  rw [isCusp_SL2Z_iff] at hc ⊢
  rcases hc with ⟨q, rfl⟩
  refine ⟨α • q, ?_⟩
  have h : OnePoint.map (Rat.cast : ℚ → ℝ) (α • q) =
      (α.map (Rat.castHom ℝ)) • OnePoint.map (Rat.cast : ℚ → ℝ) q := by
    rw [← Rat.coe_castHom, ← (Rat.castHom ℝ).algebraMap_toAlgebra]
    exact OnePoint.map_smul (Rat.castHom ℝ) α q
  exact h

lemma denom_T_inv_eq (τ : ℍ) :
    denom (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T⁻¹) τ = 1 := by
  rw [denom]
  have h10 : ((Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T⁻¹) 1 0 : ℝ) = 0 := by
    change (((ModularGroup.T⁻¹ : SL(2, ℤ)) 1 0 : ℤ) : ℝ) = 0
    rw [SL2_T_inv_coe]; simp
  have h11 : ((Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T⁻¹) 1 1 : ℝ) = 1 := by
    change (((ModularGroup.T⁻¹ : SL(2, ℤ)) 1 1 : ℤ) : ℝ) = 1
    rw [SL2_T_inv_coe]; simp
  rw [h10, h11]; simp

lemma denom_S_inv_eq (τ : ℍ) :
    denom (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S⁻¹) τ = -(τ : ℂ) := by
  rw [denom]
  have h10 : ((Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S⁻¹) 1 0 : ℝ) = -1 := by
    change (((ModularGroup.S⁻¹ : SL(2, ℤ)) 1 0 : ℤ) : ℝ) = -1
    rw [SL2_S_inv_coe]; simp
  have h11 : ((Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S⁻¹) 1 1 : ℝ) = 0 := by
    change (((ModularGroup.S⁻¹ : SL(2, ℤ)) 1 1 : ℤ) : ℝ) = 0
    rw [SL2_S_inv_coe]; simp
  rw [h10, h11]; simp

lemma T_inv_smul_eq (τ : ℍ) : ModularGroup.T⁻¹ • τ = (-1 : ℝ) +ᵥ τ := by
  have h := UpperHalfPlane.modular_T_zpow_smul τ (-1)
  simpa using h

lemma S_inv_smul_eq (τ : ℍ) : ModularGroup.S⁻¹ • τ = ModularGroup.S • τ := by
  have hneg : ModularGroup.S⁻¹ = -ModularGroup.S := by
    apply Subtype.ext
    rw [SL2_S_inv_coe, Matrix.SpecialLinearGroup.coe_neg]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]
  rw [hneg]
  ext
  simp [UpperHalfPlane.specialLinearGroup_apply]

lemma jacobiTheta_neg_one_vadd (τ : ℍ) :
    jacobiTheta (((-1 : ℝ) +ᵥ τ : ℍ) : ℂ) = theta4 (nome τ) := by
  have h2 : ((-1 : ℝ) +ᵥ τ : ℍ) = (ModularGroup.T ^ 2 : SL(2, ℤ))⁻¹ • ((1 : ℝ) +ᵥ τ) := by
    have h := UpperHalfPlane.modular_T_zpow_smul ((1 : ℝ) +ᵥ τ) (-2)
    have hzpow : (ModularGroup.T : SL(2, ℤ)) ^ (-2 : ℤ) = (ModularGroup.T ^ 2)⁻¹ := by
      rw [zpow_neg]; norm_cast
    rw [hzpow] at h
    rw [h]
    ext
    simp only [UpperHalfPlane.coe_vadd]
    push_cast
    ring
  have hinv := jacobiTheta_T_sq_smul ((-1 : ℝ) +ᵥ τ)
  have hshift : (ModularGroup.T ^ 2 : SL(2, ℤ)) • ((-1 : ℝ) +ᵥ τ) = (1 : ℝ) +ᵥ τ := by
    have h := UpperHalfPlane.modular_T_zpow_smul ((-1 : ℝ) +ᵥ τ) 2
    have h2' : (ModularGroup.T ^ 2 : SL(2, ℤ)) • ((-1 : ℝ) +ᵥ τ) = (2 : ℝ) +ᵥ ((-1 : ℝ) +ᵥ τ) := by
      simpa using h
    rw [h2']
    ext; simp only [UpperHalfPlane.coe_vadd]; push_cast; ring
  rw [hshift] at hinv
  rw [← hinv, theta4_nome]

lemma theta2_neg_one_vadd_pow_four (τ : ℍ) :
    theta2 ((-1 : ℝ) +ᵥ τ) ^ 4 = -theta2 τ ^ 4 := by
  have h := theta2_one_vadd_pow_four ((-1 : ℝ) +ᵥ τ)
  have hshift : (1 : ℝ) +ᵥ ((-1 : ℝ) +ᵥ τ) = τ := by
    ext; simp
  rw [hshift] at h
  linear_combination h

lemma theta4_neg_one_vadd (τ : ℍ) :
    theta4 (nome ((-1 : ℝ) +ᵥ τ)) = theta3 (nome τ) := by
  have h := theta4_nome_one_vadd ((-1 : ℝ) +ᵥ τ)
  have hshift : (1 : ℝ) +ᵥ ((-1 : ℝ) +ᵥ τ) = τ := by
    ext; simp
  rw [hshift] at h
  have h3 := theta3_nome_one_vadd ((-1 : ℝ) +ᵥ τ)
  rw [hshift] at h3
  exact h3.symm

lemma isBoundedAt_jacobiTheta_sq {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    OnePoint.IsBoundedAt c (fun τ : ℍ => jacobiTheta (τ : ℂ) ^ 2) 1 := by
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
  intro γ _
  have h3_bdd : IsBoundedAtImInfty (fun τ : ℍ => jacobiTheta (τ : ℂ)) := by
    simpa [theta3_nome] using isBoundedAtImInfty_theta3
  have h4_bdd : IsBoundedAtImInfty (fun τ : ℍ => theta4 (nome τ)) := isBoundedAtImInfty_theta4
  have h2_bdd : IsBoundedAtImInfty theta2 := isZeroAtImInfty_theta2.isBoundedAtImInfty
  rcases SL2Z_mem_three_cosets_closure γ⁻¹ with h1 | h2 | h3
  · have hγ : γ ∈ GammaTheta := by
      have : γ⁻¹ ∈ GammaTheta := GammaTheta_eq_closure ▸ h1
      simpa using GammaTheta.inv_mem this
    have heq : ((fun τ : ℍ => jacobiTheta (τ : ℂ) ^ 2) ∣[(1 : ℤ)] γ) =
        fun τ : ℍ => (eps ⟨γ, hγ⟩ : ℂ) * jacobiTheta (τ : ℂ) ^ 2 := by
      ext τ
      rw [SL_slash_apply', jacobiTheta_sq_smul_GammaTheta ⟨γ, hγ⟩ τ]
      have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ≠ 0 :=
        UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
      rw [zpow_neg_one]
      field_simp [hd]
    rw [heq]
    exact (isBoundedAtImInfty_pow h3_bdd 2).const_mul_left _
  · set k : SL(2, ℤ) := (ModularGroup.T⁻¹ * γ⁻¹)⁻¹
    have hk : k ∈ GammaTheta := GammaTheta.inv_mem (GammaTheta_eq_closure ▸ h2)
    have hγeq : γ = k * ModularGroup.T⁻¹ := by simp [k, mul_inv_rev]
    have heq : ((fun τ : ℍ => jacobiTheta (τ : ℂ) ^ 2) ∣[(1 : ℤ)] γ) =
        fun τ : ℍ => (eps ⟨k, hk⟩ : ℂ) * theta4 (nome τ) ^ 2 := by
      ext τ
      rw [SL_slash_apply', hγeq, mul_smul, jacobiTheta_sq_smul_GammaTheta ⟨k, hk⟩ (ModularGroup.T⁻¹ • τ),
        SL2_denom_cocycle, denom_T_inv_eq, mul_one, T_inv_smul_eq, jacobiTheta_neg_one_vadd]
      have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ k) (((-1 : ℝ) +ᵥ τ : ℍ) : ℂ) ≠ 0 :=
        UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ k) ((-1 : ℝ) +ᵥ τ)
      rw [zpow_neg_one]
      field_simp [hd]
    rw [heq]
    exact (isBoundedAtImInfty_pow h4_bdd 2).const_mul_left _
  · set k : SL(2, ℤ) := ((ModularGroup.S * ModularGroup.T)⁻¹ * γ⁻¹)⁻¹
    have hk : k ∈ GammaTheta := GammaTheta.inv_mem (GammaTheta_eq_closure ▸ h3)
    have hγeq : γ = k * (ModularGroup.T⁻¹ * ModularGroup.S⁻¹) := by simp [k, mul_inv_rev, mul_assoc]
    have heq : ((fun τ : ℍ => jacobiTheta (τ : ℂ) ^ 2) ∣[(1 : ℤ)] γ) =
        fun τ : ℍ => (eps ⟨k, hk⟩ : ℂ) * Complex.I * theta2 τ ^ 2 := by
      ext τ
      rw [SL_slash_apply', hγeq, mul_smul,
        jacobiTheta_sq_smul_GammaTheta ⟨k, hk⟩ ((ModularGroup.T⁻¹ * ModularGroup.S⁻¹) • τ),
        SL2_denom_cocycle k (ModularGroup.T⁻¹ * ModularGroup.S⁻¹) τ,
        SL2_denom_cocycle ModularGroup.T⁻¹ ModularGroup.S⁻¹ τ,
        denom_T_inv_eq, one_mul, denom_S_inv_eq,
        mul_smul, S_inv_smul_eq, T_inv_smul_eq, jacobiTheta_neg_one_vadd, theta4_S_smul,
        mul_pow, cpow_half_sq]
      have hd1 : denom (Matrix.SpecialLinearGroup.mapGL ℝ k)
          (((-1 : ℝ) +ᵥ (ModularGroup.S • τ) : ℍ) : ℂ) ≠ 0 :=
        UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ k) _
      have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
      rw [zpow_neg_one]
      field_simp [hd1, hτ]
    rw [heq]
    exact (isBoundedAtImInfty_pow h2_bdd 2).const_mul_left _

lemma isBoundedAt_theta3_sq {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    OnePoint.IsBoundedAt c (fun τ : ℍ => theta3 (nome τ) ^ 2) 1 := by
  have h : (fun τ : ℍ => theta3 (nome τ) ^ 2) = (fun τ : ℍ => jacobiTheta (τ : ℂ) ^ 2) := by
    ext τ; rw [theta3_nome]
  rw [h]
  exact isBoundedAt_jacobiTheta_sq hc

lemma isBoundedAt_C_th_sq {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    OnePoint.IsBoundedAt c (fun τ : ℍ => C_th τ ^ 2) 1 := by
  let αQ : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![5, 0; 0, 1] (by norm_num)
  let α : GL (Fin 2) ℝ := αQ.map (Rat.castHom ℝ)
  have hdet_mat : 0 < (α : Matrix (Fin 2) (Fin 2) ℝ).det := by
    change 0 < (!![5, 0; 0, 1].map (Rat.cast : ℚ → ℝ)).det
    rw [Matrix.det_fin_two]; norm_num
  have hdet : 0 < α.det.val := by
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using hdet_mat
  have hα_smul : ∀ τ : ℍ, (α • τ : ℍ).1 = 5 * (τ : ℂ) := by
    intro τ
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, α, αQ]
  have hslash : ((fun τ : ℍ => jacobiTheta (τ : ℂ) ^ 2) ∣[(1 : ℤ)] α) =
      fun τ : ℍ => C_th τ ^ 2 := by
    ext τ
    change UpperHalfPlane.σ α (jacobiTheta ((α • τ : ℍ) : ℂ) ^ 2) *
      ((|α.det.val| : ℝ) : ℂ) ^ ((1 : ℤ) - 1) * denom α (τ : ℂ) ^ (-1 : ℤ) = C_th τ ^ 2
    have hσ : ∀ z : ℂ, UpperHalfPlane.σ α z = z := fun z => by
      simp [UpperHalfPlane.σ, hdet_mat]
    have hdenom : denom α (τ : ℂ) = 1 := by simp [denom, α, αQ]
    rw [hσ, hdenom, hα_smul]
    simp only [sub_self, zpow_zero, one_zpow, mul_one]
    congr 1
    rw [C_th, theta3, jacobiTheta]
    refine tsum_congr fun m => ?_
    rw [← pow_mul, nome, ← Complex.exp_nat_mul]
    congr 1
    rw [Nat.cast_mul, natAbs_sq_cast_complex]
    push_cast; ring
  rw [← hslash, ← OnePoint.IsBoundedAt.smul_iff]
  exact isBoundedAt_jacobiTheta_sq (isCusp_rat_smul hc αQ)

lemma isBoundedAt_theta3_fifth_sq (n : Fin 5) {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    OnePoint.IsBoundedAt c (fun τ : ℍ => theta3 (zeta5 ^ (n : ℕ) * nomeFifth τ) ^ 2) 1 := by
  let βQ : GL (Fin 2) ℚ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, (2 * (n : ℕ) : ℚ); 0, 5] (by norm_num)
  let β : GL (Fin 2) ℝ := βQ.map (Rat.castHom ℝ)
  have hdet_mat : 0 < (β : Matrix (Fin 2) (Fin 2) ℝ).det := by
    change 0 < (!![1, (2 * (n : ℕ) : ℚ); 0, 5].map (Rat.cast : ℚ → ℝ)).det
    rw [Matrix.det_fin_two]; norm_num
  have hdet : 0 < β.det.val := by
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using hdet_mat
  have hβ_smul : ∀ τ : ℍ, (β • τ : ℍ).1 = ((τ : ℂ) + 2 * (n : ℕ)) / 5 := by
    intro τ
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, β, βQ]
  have hslash : ((fun τ : ℍ => jacobiTheta (τ : ℂ) ^ 2) ∣[(1 : ℤ)] β) =
      fun τ : ℍ => (5 : ℂ)⁻¹ * theta3 (zeta5 ^ (n : ℕ) * nomeFifth τ) ^ 2 := by
    ext τ
    change UpperHalfPlane.σ β (jacobiTheta ((β • τ : ℍ) : ℂ) ^ 2) *
      ((|β.det.val| : ℝ) : ℂ) ^ ((1 : ℤ) - 1) * denom β (τ : ℂ) ^ (-1 : ℤ) =
        (5 : ℂ)⁻¹ * theta3 (zeta5 ^ (n : ℕ) * nomeFifth τ) ^ 2
    have hσ : ∀ z : ℂ, UpperHalfPlane.σ β z = z := fun z => by
      simp [UpperHalfPlane.σ, hdet_mat]
    have hdenom : denom β (τ : ℂ) = 5 := by simp [denom, β, βQ]
    rw [hσ, hdenom, hβ_smul, theta3_fifth_eq_jacobiTheta]
    simp only [sub_self, zpow_zero, zpow_neg_one]
    ring
  have hbdd : OnePoint.IsBoundedAt c
      (fun τ : ℍ => (5 : ℂ)⁻¹ * theta3 (zeta5 ^ (n : ℕ) * nomeFifth τ) ^ 2) 1 := by
    rw [← hslash, ← OnePoint.IsBoundedAt.smul_iff]
    exact isBoundedAt_jacobiTheta_sq (isCusp_rat_smul hc βQ)
  have hmul : (fun τ : ℍ => theta3 (zeta5 ^ (n : ℕ) * nomeFifth τ) ^ 2) =
      fun τ => (5 : ℂ) * ((5 : ℂ)⁻¹ * theta3 (zeta5 ^ (n : ℕ) * nomeFifth τ) ^ 2) := by
    ext τ; field_simp
  rw [hmul]
  exact isBoundedAt_const_mul_of_isCusp_SL2Z hc 5 hbdd

lemma isBoundedAt_theta2_pow4_mul_theta4_pow4 {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    OnePoint.IsBoundedAt c (fun τ : ℍ => theta2 τ ^ 4 * theta4 (nome τ) ^ 4) 4 := by
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
  intro γ _
  have h3_bdd : IsBoundedAtImInfty (fun τ : ℍ => theta3 (nome τ)) := isBoundedAtImInfty_theta3
  have h4_bdd : IsBoundedAtImInfty (fun τ : ℍ => theta4 (nome τ)) := isBoundedAtImInfty_theta4
  have h2_bdd : IsBoundedAtImInfty theta2 := isZeroAtImInfty_theta2.isBoundedAtImInfty
  rcases SL2Z_mem_three_cosets_closure γ⁻¹ with h1 | h2 | h3
  · have hγ : γ ∈ GammaTheta := by
      have : γ⁻¹ ∈ GammaTheta := GammaTheta_eq_closure ▸ h1
      simpa using GammaTheta.inv_mem this
    have heq : ((fun τ : ℍ => theta2 τ ^ 4 * theta4 (nome τ) ^ 4) ∣[(4 : ℤ)] γ) =
        fun τ => theta2 τ ^ 4 * theta4 (nome τ) ^ 4 := by
      ext τ
      rw [SL_slash_apply', theta2_pow4_mul_theta4_pow4_smul_GammaTheta ⟨γ, hγ⟩ τ]
      have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ≠ 0 :=
        UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
      have hcancel : denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ 4 *
          denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (-4 : ℤ) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ hd]; norm_num
      linear_combination (theta2 τ ^ 4 * theta4 (nome τ) ^ 4) * hcancel
    rw [heq]
    exact (isBoundedAtImInfty_pow h2_bdd 4).mul (isBoundedAtImInfty_pow h4_bdd 4)
  · set k : SL(2, ℤ) := (ModularGroup.T⁻¹ * γ⁻¹)⁻¹
    have hk : k ∈ GammaTheta := GammaTheta.inv_mem (GammaTheta_eq_closure ▸ h2)
    have hγeq : γ = k * ModularGroup.T⁻¹ := by simp [k, mul_inv_rev]
    have heq : ((fun τ : ℍ => theta2 τ ^ 4 * theta4 (nome τ) ^ 4) ∣[(4 : ℤ)] γ) =
        fun τ => (-1 : ℂ) * (theta2 τ ^ 4 * theta3 (nome τ) ^ 4) := by
      ext τ
      rw [SL_slash_apply', hγeq, mul_smul,
        theta2_pow4_mul_theta4_pow4_smul_GammaTheta ⟨k, hk⟩ (ModularGroup.T⁻¹ • τ),
        SL2_denom_cocycle, denom_T_inv_eq, mul_one, T_inv_smul_eq,
        theta2_neg_one_vadd_pow_four, theta4_neg_one_vadd]
      have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ k) (((-1 : ℝ) +ᵥ τ : ℍ) : ℂ) ≠ 0 :=
        UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ k) ((-1 : ℝ) +ᵥ τ)
      have hcancel : denom (Matrix.SpecialLinearGroup.mapGL ℝ k) (((-1 : ℝ) +ᵥ τ : ℍ) : ℂ) ^ 4 *
          denom (Matrix.SpecialLinearGroup.mapGL ℝ k) (((-1 : ℝ) +ᵥ τ : ℍ) : ℂ) ^ (-4 : ℤ) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ hd]; norm_num
      linear_combination -(theta2 τ ^ 4 * theta3 (nome τ) ^ 4) * hcancel
    rw [heq]
    exact ((isBoundedAtImInfty_pow h2_bdd 4).mul (isBoundedAtImInfty_pow h3_bdd 4)).const_mul_left _
  · set k : SL(2, ℤ) := ((ModularGroup.S * ModularGroup.T)⁻¹ * γ⁻¹)⁻¹
    have hk : k ∈ GammaTheta := GammaTheta.inv_mem (GammaTheta_eq_closure ▸ h3)
    have hγeq : γ = k * (ModularGroup.T⁻¹ * ModularGroup.S⁻¹) := by simp [k, mul_inv_rev, mul_assoc]
    have heq : ((fun τ : ℍ => theta2 τ ^ 4 * theta4 (nome τ) ^ 4) ∣[(4 : ℤ)] γ) =
        fun τ => (-1 : ℂ) * (theta4 (nome τ) ^ 4 * theta3 (nome τ) ^ 4) := by
      ext τ
      rw [SL_slash_apply', hγeq, mul_smul,
        theta2_pow4_mul_theta4_pow4_smul_GammaTheta ⟨k, hk⟩ ((ModularGroup.T⁻¹ * ModularGroup.S⁻¹) • τ),
        SL2_denom_cocycle k (ModularGroup.T⁻¹ * ModularGroup.S⁻¹) τ,
        SL2_denom_cocycle ModularGroup.T⁻¹ ModularGroup.S⁻¹ τ,
        denom_T_inv_eq, one_mul, denom_S_inv_eq,
        mul_smul, S_inv_smul_eq, T_inv_smul_eq,
        theta2_neg_one_vadd_pow_four, theta4_neg_one_vadd,
        theta2_S_smul, theta3_nome, jacobiTheta_S_smul, ← theta3_nome]
      have hd1 : denom (Matrix.SpecialLinearGroup.mapGL ℝ k)
          (((-1 : ℝ) +ᵥ (ModularGroup.S • τ) : ℍ) : ℂ) ≠ 0 :=
        UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ k) _
      have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
      have h8 : ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 8 = (τ : ℂ) ^ 4 := by
        rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, cpow_half_sq, mul_pow]
        have hI4 : (-Complex.I) ^ 4 = (1 : ℂ) := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; norm_num
        rw [hI4, one_mul]
      have hprod_ne : denom (Matrix.SpecialLinearGroup.mapGL ℝ k)
          (((-1 : ℝ) +ᵥ (ModularGroup.S • τ) : ℍ) : ℂ) * -(τ : ℂ) ≠ 0 :=
        mul_ne_zero hd1 (neg_ne_zero.mpr hτ)
      have hcancel : (denom (Matrix.SpecialLinearGroup.mapGL ℝ k)
            (((-1 : ℝ) +ᵥ (ModularGroup.S • τ) : ℍ) : ℂ) * -(τ : ℂ)) ^ 4 *
          (denom (Matrix.SpecialLinearGroup.mapGL ℝ k)
            (((-1 : ℝ) +ᵥ (ModularGroup.S • τ) : ℍ) : ℂ) * -(τ : ℂ)) ^ (-4 : ℤ) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ hprod_ne]; norm_num
      have hpow4 : (denom (Matrix.SpecialLinearGroup.mapGL ℝ k)
            (((-1 : ℝ) +ᵥ (ModularGroup.S • τ) : ℍ) : ℂ) * -(τ : ℂ)) ^ 4 =
          denom (Matrix.SpecialLinearGroup.mapGL ℝ k)
            (((-1 : ℝ) +ᵥ (ModularGroup.S • τ) : ℍ) : ℂ) ^ 4 * (τ : ℂ) ^ 4 := by
        ring
      have hpow_neg :
          denom (Matrix.SpecialLinearGroup.mapGL ℝ k)
            (((-1 : ℝ) +ᵥ (ModularGroup.S • τ) : ℍ) : ℂ) ^ 4 *
          ((-((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * theta4 (nome τ)) ^ 4) *
            ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * theta3 (nome τ)) ^ 4) =
          -(denom (Matrix.SpecialLinearGroup.mapGL ℝ k)
            (((-1 : ℝ) +ᵥ (ModularGroup.S • τ) : ℍ) : ℂ) ^ 4 * (τ : ℂ) ^ 4) *
            (theta4 (nome τ) ^ 4 * theta3 (nome τ) ^ 4) := by
        linear_combination -(denom (Matrix.SpecialLinearGroup.mapGL ℝ k)
            (((-1 : ℝ) +ᵥ (ModularGroup.S • τ) : ℍ) : ℂ) ^ 4 *
            theta4 (nome τ) ^ 4 * theta3 (nome τ) ^ 4) * h8
      rw [hpow_neg, ← hpow4]
      linear_combination -(theta4 (nome τ) ^ 4 * theta3 (nome τ) ^ 4) * hcancel
    rw [heq]
    exact ((isBoundedAtImInfty_pow h4_bdd 4).mul (isBoundedAtImInfty_pow h3_bdd 4)).const_mul_left _

/-! #### General Sturm-via-Norm vanishing theorem for finite-index subgroups not containing T -/

lemma qExpansion_coeff_eq_zero_of_isBigO_exp {k : ℤ} (G : ModularForm 𝒮ℒ k) {M : ℕ}
    (hG : (fun τ : ℍ => G τ) =O[atImInfty] (fun τ : ℍ => Real.exp (-2 * Real.pi * (M : ℝ) * τ.im)))
    {n : ℕ} (hn : n < M) :
    (qExpansion 1 G).coeff n = 0 := by
  obtain ⟨C, hC⟩ := hG.bound
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp hC)
  have hle_t : ∀ t : ℝ, max A 1 ≤ t →
      ‖(qExpansion 1 G).coeff n‖ ≤
        max C 0 * Real.exp (-2 * Real.pi * ((M : ℝ) - (n : ℝ)) * t) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right A 1) ht)
    have htA : A ≤ t := le_trans (le_max_left A 1) ht
    have hcoeff := ModularFormClass.qExpansion_coeff_eq_intervalIntegral G
      one_pos one_mem_strictPeriods_SL n htpos
    rw [hcoeff]
    simp only [one_div]
    have hbound_u : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
        ‖(Function.Periodic.qParam 1 ((u : ℂ) + (t : ℂ) * Complex.I) ^ n)⁻¹ *
          G ⟨(u : ℂ) + (t : ℂ) * Complex.I, by simpa using htpos⟩‖ ≤
          max C 0 * Real.exp (-2 * Real.pi * ((M : ℝ) - (n : ℝ)) * t) := by
      intro u _
      set τ : ℍ := ⟨(u : ℂ) + (t : ℂ) * Complex.I, by simpa using htpos⟩
      have hτim : τ.im = t := by simp [τ]
      have hq : ‖Function.Periodic.qParam 1 ((u : ℂ) + (t : ℂ) * Complex.I)‖ =
          Real.exp (-2 * Real.pi * t) := by
        rw [Function.Periodic.norm_qParam]
        have him : ((u : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
        rw [him, div_one]
      have hG_bound : ‖G τ‖ ≤ max C 0 * Real.exp (-2 * Real.pi * (M : ℝ) * t) := by
        have h := hA τ.im (by rw [hτim]; exact htA) τ rfl
        rw [hτim, Real.norm_of_nonneg (Real.exp_pos _).le] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)
      rw [norm_mul, norm_inv, norm_pow, hq, ← Real.exp_nat_mul, ← Real.exp_neg]
      calc
        Real.exp (-((n : ℝ) * (-2 * Real.pi * t))) * ‖G τ‖
            ≤ Real.exp (-((n : ℝ) * (-2 * Real.pi * t))) *
                (max C 0 * Real.exp (-2 * Real.pi * (M : ℝ) * t)) :=
              mul_le_mul_of_nonneg_left hG_bound (Real.exp_pos _).le
        _ = max C 0 * Real.exp (-2 * Real.pi * ((M : ℝ) - (n : ℝ)) * t) := by
              rw [← mul_assoc, mul_comm (Real.exp _) (max C 0), mul_assoc, ← Real.exp_add]
              congr 2; ring
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound_u
    simpa [abs_of_pos zero_lt_one] using hint
  have htend : Tendsto (fun t : ℝ => max C 0 * Real.exp (-2 * Real.pi * ((M : ℝ) - (n : ℝ)) * t))
      atTop (𝓝 0) := by
    have hpos : 0 < 2 * Real.pi * ((M : ℝ) - (n : ℝ)) := by
      have hmn : (0 : ℝ) < (M : ℝ) - (n : ℝ) := by
        have : (n : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hn
        linarith
      positivity
    have harg : Tendsto (fun t : ℝ => -2 * Real.pi * ((M : ℝ) - (n : ℝ)) * t) atTop atBot := by
      have h := tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hpos)
      exact h.congr fun t => by dsimp; ring
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (max C 0)
  have hnorm_le : ‖(qExpansion 1 G).coeff n‖ ≤ 0 := by
    refine ge_of_tendsto htend ?_
    exact Filter.eventually_atTop.mpr ⟨max A 1, hle_t⟩
  exact norm_le_zero_iff.mp hnorm_le

theorem modularForm_eq_zero_of_isBigO_exp
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hT : ModularGroup.T ∉ Γ)
    {D k M : ℕ}
    (hD : Nat.card (SL(2, ℤ) ⧸ Γ) ≤ D)
    (hM : (k * D) / 12 < M)
    (f : ModularForm (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)) (k : ℤ))
    (hdecay : (fun τ : ℍ => f τ) =O[atImInfty] (fun τ : ℍ => Real.exp (-Real.pi * (M : ℝ) * τ.im))) :
    ∀ τ : ℍ, f τ = 0 := by
  classical
  let 𝒢 : Subgroup (GL (Fin 2) ℝ) := Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)
  have : 𝒢.IsArithmetic := Subgroup.isArithmetic_iff_finiteIndex.mpr inferInstance
  let G : ModularForm 𝒮ℒ ((k : ℤ) * Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)) := ModularForm.norm 𝒮ℒ f
  have hG_decay : (fun τ : ℍ => G τ) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-2 * Real.pi * (M : ℝ) * τ.im)) := by
    let : Fintype (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) := Fintype.ofFinite _
    let q₁ : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ := ⟦1⟧
    let q₂ : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ :=
      ⟦⟨Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T⁻¹, ⟨ModularGroup.T⁻¹, rfl⟩⟩⟧
    have hq_ne : q₁ ≠ q₂ := by
      intro heq
      have hmem : (1 : 𝒮ℒ)⁻¹ *
          ⟨Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T⁻¹, ⟨ModularGroup.T⁻¹, rfl⟩⟩ ∈
            𝒢.subgroupOf 𝒮ℒ := QuotientGroup.eq.mp heq
      have hTinv : Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T⁻¹ ∈ 𝒢 := by
        simpa [Subgroup.mem_subgroupOf] using hmem
      rcases hTinv with ⟨γ, hγ, hγeq⟩
      have hγT : γ = ModularGroup.T⁻¹ :=
        Matrix.SpecialLinearGroup.mapGL_injective (R := ℤ) (S := ℝ) hγeq
      have hTinvΓ : ModularGroup.T⁻¹ ∈ Γ := hγT ▸ hγ
      exact hT (by simpa using Γ.inv_mem hTinvΓ)
    have hq1_O : SlashInvariantForm.quotientFunc f q₁ =O[atImInfty]
        (fun τ : ℍ => Real.exp (-Real.pi * (M : ℝ) * τ.im)) := by
      have heq : SlashInvariantForm.quotientFunc f q₁ = fun τ : ℍ => f τ := by
        ext τ
        change ((f : ℍ → ℂ) ∣[(k : ℤ)] (1 : GL (Fin 2) ℝ)⁻¹) τ = f τ
        simp
      rw [heq]; exact hdecay
    have hq2_O : SlashInvariantForm.quotientFunc f q₂ =O[atImInfty]
        (fun τ : ℍ => Real.exp (-Real.pi * (M : ℝ) * τ.im)) := by
      have heq : SlashInvariantForm.quotientFunc f q₂ = fun τ : ℍ => f ((1 : ℝ) +ᵥ τ) := by
        ext τ
        change ((f : ℍ → ℂ) ∣[(k : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T⁻¹)⁻¹) τ = _
        rw [← map_inv, inv_inv]
        change ((f : ℍ → ℂ) ∣[(k : ℤ)] ModularGroup.T) τ = _
        rw [SL_slash_apply', UpperHalfPlane.modular_T_smul, denom_T_eq, one_zpow, mul_one]
      rw [heq]
      have htend : Tendsto (fun τ : ℍ => (1 : ℝ) +ᵥ τ) atImInfty atImInfty := by
        rw [atImInfty, Filter.tendsto_comap_iff]
        have : UpperHalfPlane.im ∘ (fun τ : ℍ => (1 : ℝ) +ᵥ τ) = UpperHalfPlane.im := by
          ext τ; simp [UpperHalfPlane.vadd_im]
        rw [this]
        exact tendsto_comap
      have hcomp := hdecay.comp_tendsto htend
      simpa [Function.comp_def, UpperHalfPlane.vadd_im] using hcomp
    have hrest_O : (fun τ : ℍ => ∏ q ∈ (Finset.univ \ {q₁, q₂}),
        SlashInvariantForm.quotientFunc f q τ) =O[atImInfty] (1 : ℍ → ℝ) := by
      have h1 : (1 : ℍ → ℝ) = fun τ => ∏ _q ∈ (Finset.univ \ {q₁, q₂}), (1 : ℝ) := by
        ext τ; simp
      rw [h1]
      refine Asymptotics.IsBigO.finsetProd fun q _ => ?_
      induction q using Quotient.inductionOn with
      | h x =>
        rcases x with ⟨g, ⟨γ, rfl⟩⟩
        have hcusp : IsCusp ((Matrix.SpecialLinearGroup.mapGL ℝ γ)⁻¹ • OnePoint.infty) 𝒢 := by
          rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff']
          exact ⟨γ⁻¹, by rw [map_inv]⟩
        have hbdd := f.bdd_at_cusps' hcusp
        rw [OnePoint.isBoundedAt_iff rfl] at hbdd
        exact hbdd
    have hsplit : (fun τ : ℍ => G τ) = fun τ =>
        SlashInvariantForm.quotientFunc f q₁ τ *
        SlashInvariantForm.quotientFunc f q₂ τ *
        ∏ q ∈ (Finset.univ \ {q₁, q₂}), SlashInvariantForm.quotientFunc f q τ := by
      ext τ
      have hGτ : G τ = ∏ q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ, SlashInvariantForm.quotientFunc f q τ := by
        simp only [G, ModularForm.coe_norm, Finset.prod_apply]
        congr 1
      rw [hGτ]
      have hsub : ({q₁, q₂} : Finset (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_sdiff hsub, Finset.prod_pair hq_ne]
      ring
    rw [hsplit]
    have hprod := (hq1_O.mul hq2_O).mul hrest_O
    refine hprod.trans_eventuallyEq (Eventually.of_forall fun τ => ?_)
    simp only [Pi.one_apply, mul_one, ← Real.exp_add]
    congr 1; ring
  have hord : (M : ℕ∞) ≤ (qExpansion 1 G).order := by
    apply PowerSeries.nat_le_order
    intro n hn
    exact qExpansion_coeff_eq_zero_of_isBigO_exp G hG_decay hn
  have hsturm : (↑(((k : ℤ) * Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)).toNat / 12) : ℕ∞) <
      (qExpansion 1 G).order := by
    refine lt_of_lt_of_le ?_ hord
    rw [Nat.cast_lt]
    have hcard : Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) ≤ D := by
      rw [card_quotient_mapGL_eq Γ]; exact hD
    have htoNat : ((k : ℤ) * Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)).toNat =
        k * Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) := by
      exact_mod_cast Int.toNat_natCast (k * Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ))
    rw [htoNat]
    exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.mul_le_mul_left k hcard)) hM
  have hG0 : G = 0 := ModularForm.sturm_bound_levelOne hsturm
  have hf0 : (f : ℍ → ℂ) = 0 := (ModularForm.norm_eq_zero_iff 𝒮ℒ f).mp hG0
  intro τ
  exact congr_fun hf0 τ

/-! ### Section 4: Proof of Identity D via weight-12 modular form on Gamma_theta -/

/-- The weight-3 Gamma_theta form F_D = sum_{n=0}^4 A_n^6 + 125 C^6 - 130 B^6. -/
noncomputable def F_D (τ : ℍ) : ℂ :=
  (∑ n : Fin 5, theta3 (zeta5 ^ (n : ℕ) * nomeFifth τ) ^ 6) +
    125 * C_th τ ^ 6 - 130 * theta3 (nome τ) ^ 6

lemma sixth_pow_mod_five (C X Y w : ℂ) (hw5 : w ^ 5 = 1) :
    (C + 2 * w * X + 2 * w ^ 4 * Y) ^ 6 =
      (1280 * X ^ 3 * Y ^ 3 + 192 * C * Y ^ 5 + 192 * C * X ^ 5 +
        1440 * C ^ 2 * X ^ 2 * Y ^ 2 + 120 * C ^ 4 * X * Y + C ^ 6) +
      (384 * X * Y ^ 5 + 64 * X ^ 6 + 1920 * C * X ^ 3 * Y ^ 2 + 240 * C ^ 2 * Y ^ 4 +
        480 * C ^ 3 * X ^ 2 * Y + 12 * C ^ 5 * X) * w +
      (960 * X ^ 4 * Y ^ 2 + 960 * C * X * Y ^ 4 + 960 * C ^ 2 * X ^ 3 * Y +
        160 * C ^ 3 * Y ^ 3 + 60 * C ^ 4 * X ^ 2) * w ^ 2 +
      (960 * X ^ 2 * Y ^ 4 + 960 * C * X ^ 4 * Y + 960 * C ^ 2 * X * Y ^ 3 +
        160 * C ^ 3 * X ^ 3 + 60 * C ^ 4 * Y ^ 2) * w ^ 3 +
      (64 * Y ^ 6 + 384 * X ^ 5 * Y + 1920 * C * X ^ 2 * Y ^ 3 + 240 * C ^ 2 * X ^ 4 +
        480 * C ^ 3 * X * Y ^ 2 + 12 * C ^ 5 * Y) * w ^ 4 := by
  have hw6 : w ^ 6 = w := by linear_combination w * hw5
  have hw8 : w ^ 8 = w ^ 3 := by linear_combination w ^ 3 * hw5
  have hw9 : w ^ 9 = w ^ 4 := by linear_combination w ^ 4 * hw5
  have hw10 : w ^ 10 = 1 := by linear_combination (w ^ 5 + 1) * hw5
  have hw11 : w ^ 11 = w := by linear_combination w * hw10
  have hw12 : w ^ 12 = w ^ 2 := by linear_combination w ^ 2 * hw10
  have hw13 : w ^ 13 = w ^ 3 := by linear_combination w ^ 3 * hw10
  have hw14 : w ^ 14 = w ^ 4 := by linear_combination w ^ 4 * hw10
  have hw15 : w ^ 15 = 1 := by linear_combination (w ^ 10 + w ^ 5 + 1) * hw5
  have hw16 : w ^ 16 = w := by linear_combination w * hw15
  have hw17 : w ^ 17 = w ^ 2 := by linear_combination w ^ 2 * hw15
  have hw18 : w ^ 18 = w ^ 3 := by linear_combination w ^ 3 * hw15
  have hw20 : w ^ 20 = 1 := by linear_combination (w ^ 15 + w ^ 10 + w ^ 5 + 1) * hw5
  have hw21 : w ^ 21 = w := by linear_combination w * hw20
  have hw24 : w ^ 24 = w ^ 4 := by linear_combination w ^ 4 * hw20
  have hexp : (C + 2 * w * X + 2 * w ^ 4 * Y) ^ 6 =
      C ^ 6 + 12 * C ^ 5 * X * w + 12 * C ^ 5 * Y * w ^ 4 +
      60 * C ^ 4 * X ^ 2 * w ^ 2 + 120 * C ^ 4 * X * Y * w ^ 5 + 60 * C ^ 4 * Y ^ 2 * w ^ 8 +
      160 * C ^ 3 * X ^ 3 * w ^ 3 + 480 * C ^ 3 * X ^ 2 * Y * w ^ 6 +
        480 * C ^ 3 * X * Y ^ 2 * w ^ 9 + 160 * C ^ 3 * Y ^ 3 * w ^ 12 +
      240 * C ^ 2 * X ^ 4 * w ^ 4 + 960 * C ^ 2 * X ^ 3 * Y * w ^ 7 +
        1440 * C ^ 2 * X ^ 2 * Y ^ 2 * w ^ 10 + 960 * C ^ 2 * X * Y ^ 3 * w ^ 13 +
        240 * C ^ 2 * Y ^ 4 * w ^ 16 +
      192 * C * X ^ 5 * w ^ 5 + 960 * C * X ^ 4 * Y * w ^ 8 + 1920 * C * X ^ 3 * Y ^ 2 * w ^ 11 +
        1920 * C * X ^ 2 * Y ^ 3 * w ^ 14 + 960 * C * X * Y ^ 4 * w ^ 17 + 192 * C * Y ^ 5 * w ^ 20 +
      64 * X ^ 6 * w ^ 6 + 384 * X ^ 5 * Y * w ^ 9 + 960 * X ^ 4 * Y ^ 2 * w ^ 12 +
        1280 * X ^ 3 * Y ^ 3 * w ^ 15 + 960 * X ^ 2 * Y ^ 4 * w ^ 18 + 384 * X * Y ^ 5 * w ^ 21 +
        64 * Y ^ 6 * w ^ 24 := by
    ring
  have hw7 : w ^ 7 = w ^ 2 := by linear_combination w ^ 2 * hw5
  rw [hexp, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw20, hw21, hw24]
  ring

lemma zeta5_pow_sum_eq_zero (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    ∑ n : Fin 5, (zeta5 ^ (n : ℕ)) ^ k = 0 := by
  rw [Fin.sum_univ_five]
  have h5 := zeta5_pow_five
  have hsum := zeta5_sum_zero
  interval_cases k
  · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_one, pow_zero]
    exact hsum
  · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_pow]
    have h6 : zeta5 ^ 6 = zeta5 := by linear_combination zeta5 * h5
    have h8 : zeta5 ^ 8 = zeta5 ^ 3 := by linear_combination zeta5 ^ 3 * h5
    calc
      1 + (zeta5 ^ 1) ^ 2 + (zeta5 ^ 2) ^ 2 + (zeta5 ^ 3) ^ 2 + (zeta5 ^ 4) ^ 2
          = 1 + zeta5 ^ 2 + zeta5 ^ 4 + zeta5 ^ 6 + zeta5 ^ 8 := by ring
      _ = 1 + zeta5 ^ 2 + zeta5 ^ 4 + zeta5 + zeta5 ^ 3 := by rw [h6, h8]
      _ = 0 := by linear_combination hsum
  · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_pow]
    have h6 : zeta5 ^ 6 = zeta5 := by linear_combination zeta5 * h5
    have h9 : zeta5 ^ 9 = zeta5 ^ 4 := by linear_combination zeta5 ^ 4 * h5
    have h12 : zeta5 ^ 12 = zeta5 ^ 2 := by linear_combination (zeta5 ^ 7 + zeta5 ^ 2) * h5
    calc
      1 + (zeta5 ^ 1) ^ 3 + (zeta5 ^ 2) ^ 3 + (zeta5 ^ 3) ^ 3 + (zeta5 ^ 4) ^ 3
          = 1 + zeta5 ^ 3 + zeta5 ^ 6 + zeta5 ^ 9 + zeta5 ^ 12 := by ring
      _ = 1 + zeta5 ^ 3 + zeta5 + zeta5 ^ 4 + zeta5 ^ 2 := by rw [h6, h9, h12]
      _ = 0 := by linear_combination hsum
  · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_pow]
    have h8 : zeta5 ^ 8 = zeta5 ^ 3 := by linear_combination zeta5 ^ 3 * h5
    have h12 : zeta5 ^ 12 = zeta5 ^ 2 := by linear_combination (zeta5 ^ 7 + zeta5 ^ 2) * h5
    have h16 : zeta5 ^ 16 = zeta5 := by
      linear_combination (zeta5 ^ 11 + zeta5 ^ 6 + zeta5) * h5
    calc
      1 + (zeta5 ^ 1) ^ 4 + (zeta5 ^ 2) ^ 4 + (zeta5 ^ 3) ^ 4 + (zeta5 ^ 4) ^ 4
          = 1 + zeta5 ^ 4 + zeta5 ^ 8 + zeta5 ^ 12 + zeta5 ^ 16 := by ring
      _ = 1 + zeta5 ^ 4 + zeta5 ^ 3 + zeta5 ^ 2 + zeta5 := by rw [h8, h12, h16]
      _ = 0 := by linear_combination hsum

lemma F_D_eq_960_mul (τ : ℍ) :
    F_D τ = 960 * ((X_th τ ^ 5 + Y_th τ ^ 5) * C_th τ -
      (X_th τ * Y_th τ * C_th τ ^ 4 - (X_th τ * Y_th τ) ^ 2 * C_th τ ^ 2 +
        2 * (X_th τ * Y_th τ) ^ 3)) := by
  unfold F_D
  set C := C_th τ
  set X := X_th τ
  set Y := Y_th τ
  have hB6 : theta3 (nome τ) ^ 6 = (C ^ 2 + 4 * X * Y) ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, identity_B]
  rw [hB6]
  have hterm : ∀ n : Fin 5,
      theta3 (zeta5 ^ (n : ℕ) * nomeFifth τ) ^ 6 =
        (1280 * X ^ 3 * Y ^ 3 + 192 * C * Y ^ 5 + 192 * C * X ^ 5 +
          1440 * C ^ 2 * X ^ 2 * Y ^ 2 + 120 * C ^ 4 * X * Y + C ^ 6) +
        (384 * X * Y ^ 5 + 64 * X ^ 6 + 1920 * C * X ^ 3 * Y ^ 2 + 240 * C ^ 2 * Y ^ 4 +
          480 * C ^ 3 * X ^ 2 * Y + 12 * C ^ 5 * X) * (zeta5 ^ (n : ℕ)) ^ 1 +
        (960 * X ^ 4 * Y ^ 2 + 960 * C * X * Y ^ 4 + 960 * C ^ 2 * X ^ 3 * Y +
          160 * C ^ 3 * Y ^ 3 + 60 * C ^ 4 * X ^ 2) * (zeta5 ^ (n : ℕ)) ^ 2 +
        (960 * X ^ 2 * Y ^ 4 + 960 * C * X ^ 4 * Y + 960 * C ^ 2 * X * Y ^ 3 +
          160 * C ^ 3 * X ^ 3 + 60 * C ^ 4 * Y ^ 2) * (zeta5 ^ (n : ℕ)) ^ 3 +
        (64 * Y ^ 6 + 384 * X ^ 5 * Y + 1920 * C * X ^ 2 * Y ^ 3 + 240 * C ^ 2 * X ^ 4 +
          480 * C ^ 3 * X * Y ^ 2 + 12 * C ^ 5 * Y) * (zeta5 ^ (n : ℕ)) ^ 4 := by
    intro n
    rw [theta3_five_dissection]
    have h4n : zeta5 ^ (4 * (n : ℕ)) = (zeta5 ^ (n : ℕ)) ^ 4 := by rw [← pow_mul, mul_comm]
    have hw5 : (zeta5 ^ (n : ℕ)) ^ 5 = 1 := by rw [← pow_mul, mul_comm, pow_mul, zeta5_pow_five, one_pow]
    rw [h4n]
    simpa [pow_one] using sixth_pow_mod_five C X Y (zeta5 ^ (n : ℕ)) hw5
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [zeta5_pow_sum_eq_zero 1 (by omega) (by omega),
    zeta5_pow_sum_eq_zero 2 (by omega) (by omega),
    zeta5_pow_sum_eq_zero 3 (by omega) (by omega),
    zeta5_pow_sum_eq_zero 4 (by omega) (by omega)]
  ring

lemma mdiff_C_th : MDiff C_th := by
  intro τ
  have h : C_th = fun w : ℍ => jacobiTheta (5 * (w : ℂ)) := by
    ext w
    rw [C_th, theta3, jacobiTheta]
    refine tsum_congr fun m => ?_
    rw [← pow_mul, nome, ← Complex.exp_nat_mul]
    congr 1; rw [Nat.cast_mul, natAbs_sq_cast_complex]; push_cast; ring
  rw [h]
  have him : 0 < (5 * (τ : ℂ)).im := by
    have : (5 * (τ : ℂ)).im = 5 * (τ : ℂ).im := by simp
    linarith [τ.2]
  exact (differentiableAt_jacobiTheta him).mdifferentiableAt.comp τ
    (mdifferentiableAt_const.mul τ.mdifferentiable_coe)

lemma mdiff_theta3_fifth (n : Fin 5) :
    MDiff (fun τ : ℍ => theta3 (zeta5 ^ (n : ℕ) * nomeFifth τ)) := by
  intro τ
  have h : (fun w : ℍ => theta3 (zeta5 ^ (n : ℕ) * nomeFifth w)) =
      fun w : ℍ => jacobiTheta (((w : ℂ) + 2 * (n : ℕ)) / 5) := by
    ext w; exact theta3_fifth_eq_jacobiTheta w n
  rw [h]
  have him : 0 < (((τ : ℂ) + 2 * (n : ℕ)) / 5).im := by
    have : (((τ : ℂ) + 2 * (n : ℕ)) / 5).im = (τ : ℂ).im / 5 := by simp [Complex.add_im]
    linarith [τ.2]
  have hlin : DifferentiableAt ℂ (fun z : ℂ => (z + 2 * (n : ℕ)) / 5) (τ : ℂ) := by fun_prop
  exact ((differentiableAt_jacobiTheta him).comp (τ : ℂ) hlin).mdifferentiableAt.comp τ
    τ.mdifferentiable_coe

lemma jacobiTheta_add_two_complex {z : ℂ} (hz : 0 < z.im) :
    jacobiTheta (z + 2) = jacobiTheta z := by
  let w : ℍ := ⟨z, hz⟩
  have h := jacobiTheta_T_sq_smul w
  have hT2 : ((ModularGroup.T ^ 2 : SL(2, ℤ)) • w : ℍ).1 = z + 2 := by
    have h1 := UpperHalfPlane.modular_T_zpow_smul w 2
    have h2 : (ModularGroup.T ^ 2 : SL(2, ℤ)) • w = (2 : ℝ) +ᵥ w := by simpa using h1
    rw [h2]; simp [w, UpperHalfPlane.coe_vadd, add_comm]
  rw [hT2] at h
  exact h

lemma C_th_eq_jacobiTheta (τ : ℍ) : C_th τ = jacobiTheta (5 * (τ : ℂ)) := by
  rw [C_th, theta3, jacobiTheta]
  refine tsum_congr fun m => ?_
  rw [← pow_mul, nome, ← Complex.exp_nat_mul]
  congr 1; rw [Nat.cast_mul, natAbs_sq_cast_complex]; push_cast; ring

lemma F_D_T_sq_smul (τ : ℍ) : F_D ((ModularGroup.T ^ 2 : SL(2, ℤ)) • τ) = F_D τ := by
  have hT2 : ((ModularGroup.T ^ 2 : SL(2, ℤ)) • τ : ℍ).1 = (τ : ℂ) + 2 := by
    have h1 := UpperHalfPlane.modular_T_zpow_smul τ 2
    have h2 : (ModularGroup.T ^ 2 : SL(2, ℤ)) • τ = (2 : ℝ) +ᵥ τ := by simpa using h1
    rw [h2]; simp [UpperHalfPlane.coe_vadd, add_comm]
  have hB : theta3 (nome ((ModularGroup.T ^ 2 : SL(2, ℤ)) • τ)) = theta3 (nome τ) := by
    rw [theta3_nome, theta3_nome]; exact jacobiTheta_T_sq_smul τ
  have hC : C_th ((ModularGroup.T ^ 2 : SL(2, ℤ)) • τ) = C_th τ := by
    rw [C_th_eq_jacobiTheta, C_th_eq_jacobiTheta, hT2]
    have him : ∀ k : ℕ, 0 < (5 * (τ : ℂ) + 2 * k).im := fun k => by
      have : (5 * (τ : ℂ) + 2 * k).im = 5 * (τ : ℂ).im := by simp [Complex.add_im]
      linarith [τ.2]
    have hstep : ∀ k : ℕ, jacobiTheta (5 * (τ : ℂ) + 2 * (k + 1 : ℕ)) =
        jacobiTheta (5 * (τ : ℂ) + 2 * k) := fun k => by
      have : 5 * (τ : ℂ) + 2 * ((k + 1 : ℕ) : ℂ) = (5 * (τ : ℂ) + 2 * k) + 2 := by push_cast; ring
      rw [this]; exact jacobiTheta_add_two_complex (him k)
    have h10 : 5 * ((τ : ℂ) + 2) = 5 * (τ : ℂ) + 2 * (5 : ℕ) := by push_cast; ring
    rw [h10, hstep 4, hstep 3, hstep 2, hstep 1, hstep 0]
    simp
  have hA : ∀ n : Fin 5,
      theta3 (zeta5 ^ (n : ℕ) * nomeFifth ((ModularGroup.T ^ 2 : SL(2, ℤ)) • τ)) =
        theta3 (zeta5 ^ ((n + 1 : Fin 5) : ℕ) * nomeFifth τ) := by
    intro n
    rw [theta3_fifth_eq_jacobiTheta, theta3_fifth_eq_jacobiTheta, hT2]
    fin_cases n
    · congr 1; simp
    · congr 1; simp; ring
    · congr 1; simp; ring
    · congr 1; simp; ring
    · have heq : ((τ : ℂ) + 2 + 2 * (4 : ℕ)) / 5 = ((τ : ℂ) + 2 * (0 : ℕ)) / 5 + 2 := by
        push_cast; ring
      rw [heq]
      have him : 0 < (((τ : ℂ) + 2 * (0 : ℕ)) / 5).im := by
        have : (((τ : ℂ) + 2 * (0 : ℕ)) / 5).im = (τ : ℂ).im / 5 := by simp
        linarith [τ.2]
      exact jacobiTheta_add_two_complex him
  unfold F_D
  rw [hB, hC]
  have hsum : (∑ n : Fin 5, theta3 (zeta5 ^ (n : ℕ) * nomeFifth ((ModularGroup.T ^ 2 : SL(2, ℤ)) • τ)) ^ 6) =
      ∑ n : Fin 5, theta3 (zeta5 ^ (n : ℕ) * nomeFifth τ) ^ 6 := by
    simp_rw [hA]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin 5))
      (fun m : Fin 5 => theta3 (zeta5 ^ (m : ℕ) * nomeFifth τ) ^ 6)
  rw [hsum]

lemma jacobiTheta_fifth_S_pair (τ : ℍ) (n m : Fin 5) (a b d : ℤ)
    (hdet : a * d - b * 5 = 1)
    (hGT1 : (a : ZMod 2) = (d : ZMod 2))
    (hGT2 : (b : ZMod 2) = (5 : ZMod 2))
    (h_d4 : (d : ZMod 4) = 0 ∨ (d : ZMod 4) = 2)
    (ha_eq : a = 2 * (n : ℕ))
    (hd_eq : d = -2 * (m : ℕ))
    (hb_eq : 4 * (n : ℕ) * (m : ℕ) + 5 * b = -1) :
    theta3 (zeta5 ^ (n : ℕ) * nomeFifth (ModularGroup.S • τ)) ^ 6 =
      Complex.I * (τ : ℂ) ^ 3 * theta3 (zeta5 ^ (m : ℕ) * nomeFifth τ) ^ 6 := by
  let M : SL(2, ℤ) := ⟨!![a, b; 5, d], by rw [Matrix.det_fin_two]; simpa using hdet⟩
  have hM_GT : M ∈ GammaTheta := by
    refine ⟨?_, ?_⟩
    · exact hGT1
    · exact hGT2
  have hwm_pos : 0 < (((τ : ℂ) + 2 * (m : ℕ)) / 5).im := by
    have : (((τ : ℂ) + 2 * (m : ℕ)) / 5).im = (τ : ℂ).im / 5 := by simp [Complex.add_im]
    linarith [τ.2]
  let wm : ℍ := ⟨((τ : ℂ) + 2 * (m : ℕ)) / 5, hwm_pos⟩
  have hden : denom (Matrix.SpecialLinearGroup.mapGL ℝ M) wm = (τ : ℂ) := by
    rw [denom]
    have h10 : ((Matrix.SpecialLinearGroup.mapGL ℝ M) 1 0 : ℝ) = (5 : ℤ) := by
      change ((M 1 0 : ℤ) : ℝ) = (5 : ℤ); simp [M]
    have h11 : ((Matrix.SpecialLinearGroup.mapGL ℝ M) 1 1 : ℝ) = d := by
      change ((M 1 1 : ℤ) : ℝ) = d; simp [M]
    rw [h10, h11]
    simp only [wm, hd_eq]
    push_cast
    ring
  have hsmul : ((M • wm : ℍ) : ℂ) = (((ModularGroup.S • τ : ℍ) : ℂ) + 2 * (n : ℕ)) / 5 := by
    have hdet_pos : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ M).det.val := by
      simp [Matrix.SpecialLinearGroup.mapGL]
    change (((Matrix.SpecialLinearGroup.mapGL ℝ M) • wm : ℍ) : ℂ) = _
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet_pos, hden, coe_S_smul]
    have hnum : UpperHalfPlane.num (Matrix.SpecialLinearGroup.mapGL ℝ M) (wm : ℂ) =
        (2 * (n : ℕ) * (τ : ℂ) - 1) / 5 := by
      rw [UpperHalfPlane.num]
      have h00 : ((Matrix.SpecialLinearGroup.mapGL ℝ M) 0 0 : ℝ) = a := by
        change ((M 0 0 : ℤ) : ℝ) = a; simp [M]
      have h01 : ((Matrix.SpecialLinearGroup.mapGL ℝ M) 0 1 : ℝ) = b := by
        change ((M 0 1 : ℤ) : ℝ) = b; simp [M]
      rw [h00, h01]
      have hbc : (4 * ((n : ℕ) : ℂ) * ((m : ℕ) : ℂ) + 5 * (b : ℂ)) = -1 := by
        exact_mod_cast hb_eq
      have hac : (a : ℂ) = 2 * ((n : ℕ) : ℂ) := by exact_mod_cast ha_eq
      simp only [wm]
      push_cast
      rw [hac]
      linear_combination hbc / 5
    rw [hnum]
    have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
    field_simp [hτ]
    ring
  have hepsM : (eps ⟨M, hM_GT⟩ : ℂ) = -Complex.I := by
    have hc4 : ((M 1 0 : ℤ) : ZMod 4) = 1 := by
      change ((5 : ℤ) : ZMod 4) = 1; decide
    have hd4 : ((M 1 1 : ℤ) : ZMod 4) = (d : ZMod 4) := rfl
    have hlog : (epsLog ((M 1 0 : ℤ) : ZMod 4) ((M 1 1 : ℤ) : ZMod 4)).val = 1 := by
      rw [hc4, hd4]
      rcases h_d4 with h | h <;> rw [h] <;> decide
    change ((-Complex.I) : ℂ) ^ (epsLog ((M 1 0 : ℤ) : ZMod 4) ((M 1 1 : ℤ) : ZMod 4)).val =
      -Complex.I
    rw [hlog, pow_one]
  have hsq := jacobiTheta_sq_smul_GammaTheta ⟨M, hM_GT⟩ wm
  rw [hsmul, hden, hepsM] at hsq
  rw [theta3_fifth_eq_jacobiTheta, theta3_fifth_eq_jacobiTheta,
    show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, hsq]
  change ((-Complex.I * (τ : ℂ) * jacobiTheta (wm : ℂ) ^ 2) ^ 3) =
    Complex.I * (τ : ℂ) ^ 3 * (jacobiTheta (wm : ℂ) ^ 2) ^ 3
  have hI3 : (-Complex.I) ^ 3 = Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]; norm_num
  calc
    (-Complex.I * (τ : ℂ) * jacobiTheta (wm : ℂ) ^ 2) ^ 3
        = (-Complex.I) ^ 3 * (τ : ℂ) ^ 3 * (jacobiTheta (wm : ℂ) ^ 2) ^ 3 := by ring
    _ = Complex.I * (τ : ℂ) ^ 3 * (jacobiTheta (wm : ℂ) ^ 2) ^ 3 := by rw [hI3]

lemma F_D_S_smul (τ : ℍ) : F_D (ModularGroup.S • τ) = Complex.I * (τ : ℂ) ^ 3 * F_D τ := by
  have hI3 : (-Complex.I) ^ 3 = Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]; norm_num
  have hA1 : theta3 (zeta5 ^ (1 : Fin 5).val * nomeFifth (ModularGroup.S • τ)) ^ 6 =
      Complex.I * (τ : ℂ) ^ 3 * theta3 (zeta5 ^ (1 : Fin 5).val * nomeFifth τ) ^ 6 :=
    jacobiTheta_fifth_S_pair τ 1 1 2 (-1) (-2) (by norm_num) (by decide) (by decide)
      (Or.inr (by decide)) (by norm_num) (by norm_num) (by norm_num)
  have hA2 : theta3 (zeta5 ^ (2 : Fin 5).val * nomeFifth (ModularGroup.S • τ)) ^ 6 =
      Complex.I * (τ : ℂ) ^ 3 * theta3 (zeta5 ^ (3 : Fin 5).val * nomeFifth τ) ^ 6 :=
    jacobiTheta_fifth_S_pair τ 2 3 4 (-5) (-6) (by norm_num) (by decide) (by decide)
      (Or.inr (by decide)) (by norm_num) (by norm_num) (by norm_num)
  have hA3 : theta3 (zeta5 ^ (3 : Fin 5).val * nomeFifth (ModularGroup.S • τ)) ^ 6 =
      Complex.I * (τ : ℂ) ^ 3 * theta3 (zeta5 ^ (2 : Fin 5).val * nomeFifth τ) ^ 6 :=
    jacobiTheta_fifth_S_pair τ 3 2 6 (-5) (-4) (by norm_num) (by decide) (by decide)
      (Or.inl (by decide)) (by norm_num) (by norm_num) (by norm_num)
  have hA4 : theta3 (zeta5 ^ (4 : Fin 5).val * nomeFifth (ModularGroup.S • τ)) ^ 6 =
      Complex.I * (τ : ℂ) ^ 3 * theta3 (zeta5 ^ (4 : Fin 5).val * nomeFifth τ) ^ 6 :=
    jacobiTheta_fifth_S_pair τ 4 4 8 (-13) (-8) (by norm_num) (by decide) (by decide)
      (Or.inl (by decide)) (by norm_num) (by norm_num) (by norm_num)
  have h5τ_pos : 0 < (5 * (τ : ℂ)).im := by
    have : (5 * (τ : ℂ)).im = 5 * (τ : ℂ).im := by simp
    linarith [τ.2]
  have hτ5_pos : 0 < ((τ : ℂ) / 5).im := by
    have : ((τ : ℂ) / 5).im = (τ : ℂ).im / 5 := by simp
    linarith [τ.2]
  have hA0 : theta3 (zeta5 ^ (0 : Fin 5).val * nomeFifth (ModularGroup.S • τ)) ^ 6 =
      Complex.I * (τ : ℂ) ^ 3 * (125 * C_th τ ^ 6) := by
    rw [theta3_fifth_eq_jacobiTheta, C_th_eq_jacobiTheta]
    simp only [Fin.val_zero]
    let w : ℍ := ⟨5 * (τ : ℂ), h5τ_pos⟩
    have hSw : ((ModularGroup.S • w : ℍ) : ℂ) = (((ModularGroup.S • τ : ℍ) : ℂ) + 2 * (0 : ℕ)) / 5 := by
      rw [coe_S_smul, coe_S_smul]; simp [w]; ring
    have hsq := jacobiTheta_sq_smul_GammaTheta ⟨ModularGroup.S, S_mem_GammaTheta⟩ w
    rw [hSw, eps_S, denom_S_eq] at hsq
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, hsq]
    change (-Complex.I * (5 * (τ : ℂ)) * jacobiTheta (5 * (τ : ℂ)) ^ 2) ^ 3 =
      Complex.I * (τ : ℂ) ^ 3 * (125 * (jacobiTheta (5 * (τ : ℂ)) ^ 2) ^ 3)
    calc
      (-Complex.I * (5 * (τ : ℂ)) * jacobiTheta (5 * (τ : ℂ)) ^ 2) ^ 3
          = (-Complex.I) ^ 3 * (τ : ℂ) ^ 3 * (125 * (jacobiTheta (5 * (τ : ℂ)) ^ 2) ^ 3) := by ring
      _ = Complex.I * (τ : ℂ) ^ 3 * (125 * (jacobiTheta (5 * (τ : ℂ)) ^ 2) ^ 3) := by rw [hI3]
  have hC : 125 * C_th (ModularGroup.S • τ) ^ 6 =
      Complex.I * (τ : ℂ) ^ 3 * theta3 (zeta5 ^ (0 : Fin 5).val * nomeFifth τ) ^ 6 := by
    rw [C_th_eq_jacobiTheta, theta3_fifth_eq_jacobiTheta]
    simp only [Fin.val_zero]
    let w : ℍ := ⟨(τ : ℂ) / 5, hτ5_pos⟩
    have hSw : ((ModularGroup.S • w : ℍ) : ℂ) = 5 * ((ModularGroup.S • τ : ℍ) : ℂ) := by
      rw [coe_S_smul, coe_S_smul]; simp [w]; ring
    have hsq := jacobiTheta_sq_smul_GammaTheta ⟨ModularGroup.S, S_mem_GammaTheta⟩ w
    rw [hSw, eps_S, denom_S_eq] at hsq
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, hsq]
    have hw0 : ((τ : ℂ) + 2 * (0 : ℕ)) / 5 = (τ : ℂ) / 5 := by simp
    rw [hw0]
    change 125 * (-Complex.I * ((τ : ℂ) / 5) * jacobiTheta ((τ : ℂ) / 5) ^ 2) ^ 3 =
      Complex.I * (τ : ℂ) ^ 3 * (jacobiTheta ((τ : ℂ) / 5) ^ 2) ^ 3
    calc
      125 * (-Complex.I * ((τ : ℂ) / 5) * jacobiTheta ((τ : ℂ) / 5) ^ 2) ^ 3
          = (-Complex.I) ^ 3 * (τ : ℂ) ^ 3 * (jacobiTheta ((τ : ℂ) / 5) ^ 2) ^ 3 := by ring
      _ = Complex.I * (τ : ℂ) ^ 3 * (jacobiTheta ((τ : ℂ) / 5) ^ 2) ^ 3 := by rw [hI3]
  have hB : theta3 (nome (ModularGroup.S • τ)) ^ 6 =
      Complex.I * (τ : ℂ) ^ 3 * theta3 (nome τ) ^ 6 := by
    rw [theta3_nome, theta3_nome, show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul]
    have hsq := jacobiTheta_sq_smul_GammaTheta ⟨ModularGroup.S, S_mem_GammaTheta⟩ τ
    rw [eps_S, denom_S_eq] at hsq
    rw [hsq]
    calc
      (-Complex.I * (τ : ℂ) * jacobiTheta (τ : ℂ) ^ 2) ^ 3
          = (-Complex.I) ^ 3 * (τ : ℂ) ^ 3 * (jacobiTheta (τ : ℂ) ^ 2) ^ 3 := by ring
      _ = Complex.I * (τ : ℂ) ^ 3 * (jacobiTheta (τ : ℂ) ^ 2) ^ 3 := by rw [hI3]
  unfold F_D
  rw [Fin.sum_univ_five, Fin.sum_univ_five, hA0, hA1, hA2, hA3, hA4, hC, hB]
  ring

/-- The weight-12 modular form F_D^4 on Gamma_theta. -/
noncomputable def F_D_pow4 :
    ModularForm (GammaTheta.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 12 where
  toFun τ := F_D τ ^ 4
  slash_action_eq' := by
    have hcl : (GammaTheta.map (Matrix.SpecialLinearGroup.mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) =
        Subgroup.closure ({Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S,
          Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ 2)} : Set (GL (Fin 2) ℝ)) := by
      rw [GammaTheta_eq_closure, MonoidHom.map_closure, Set.image_pair]
    rw [SlashInvariantForm.slash_action_generators hcl]
    intro γ hγ
    rcases hγ with rfl | rfl
    · ext τ
      change ((fun z : ℍ => F_D z ^ 4) ∣[(12 : ℤ)] ModularGroup.S) τ = F_D τ ^ 4
      rw [SL_slash_apply', F_D_S_smul, denom_S_eq]
      have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
      have hI4 : Complex.I ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; norm_num
      have hcancel : (τ : ℂ) ^ 12 * (τ : ℂ) ^ (-12 : ℤ) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ hτ]; norm_num
      calc
        (Complex.I * (τ : ℂ) ^ 3 * F_D τ) ^ 4 * (τ : ℂ) ^ (-12 : ℤ)
            = Complex.I ^ 4 * ((τ : ℂ) ^ 12 * (τ : ℂ) ^ (-12 : ℤ)) * F_D τ ^ 4 := by ring
        _ = F_D τ ^ 4 := by rw [hI4, hcancel]; ring
    · ext τ
      change ((fun z : ℍ => F_D z ^ 4) ∣[(12 : ℤ)] (ModularGroup.T ^ 2)) τ = F_D τ ^ 4
      rw [SL_slash_apply', F_D_T_sq_smul, denom_T_sq_eq, one_zpow, mul_one]
  holo' := by
    have hFD : MDiff F_D := by
      have hsum : MDiff (fun τ : ℍ => ∑ n : Fin 5, theta3 (zeta5 ^ (n : ℕ) * nomeFifth τ) ^ 6) := by
        have h : (fun τ : ℍ => ∑ n : Fin 5, theta3 (zeta5 ^ (n : ℕ) * nomeFifth τ) ^ 6) =
            fun τ : ℍ =>
              theta3 (zeta5 ^ (0 : Fin 5).val * nomeFifth τ) ^ 6 +
              theta3 (zeta5 ^ (1 : Fin 5).val * nomeFifth τ) ^ 6 +
              theta3 (zeta5 ^ (2 : Fin 5).val * nomeFifth τ) ^ 6 +
              theta3 (zeta5 ^ (3 : Fin 5).val * nomeFifth τ) ^ 6 +
              theta3 (zeta5 ^ (4 : Fin 5).val * nomeFifth τ) ^ 6 := by
          ext τ; rw [Fin.sum_univ_five]
        rw [h]
        exact (((((mdiff_theta3_fifth 0).pow 6).add ((mdiff_theta3_fifth 1).pow 6)).add
          ((mdiff_theta3_fifth 2).pow 6)).add ((mdiff_theta3_fifth 3).pow 6)).add
          ((mdiff_theta3_fifth 4).pow 6)
      unfold F_D
      exact (hsum.add (mdifferentiable_const.mul (mdiff_C_th.pow 6))).sub
        (mdifferentiable_const.mul (mdiff_theta3_nome.pow 6))
    exact hFD.pow 4
  bdd_at_cusps' := by
    intro c hc
    have hArith : (GammaTheta.map (Matrix.SpecialLinearGroup.mapGL ℝ)).IsArithmetic :=
      Subgroup.isArithmetic_iff_finiteIndex.mpr inferInstance
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    have hA6 : ∀ n : Fin 5,
        OnePoint.IsBoundedAt c (fun τ : ℍ => theta3 (zeta5 ^ (n : ℕ) * nomeFifth τ) ^ 6) 3 := fun n => by
      have h := isBoundedAt_pow_of_isCusp_SL2Z hc (isBoundedAt_theta3_fifth_sq n hc) 3
      simpa only [← pow_mul, show 2 * 3 = 6 by rfl, show ((3 : ℕ) : ℤ) * 1 = 3 by norm_num] using h
    have hC6 : OnePoint.IsBoundedAt c (fun τ : ℍ => 125 * C_th τ ^ 6) 3 := by
      have h := isBoundedAt_pow_of_isCusp_SL2Z hc (isBoundedAt_C_th_sq hc) 3
      exact isBoundedAt_const_mul_of_isCusp_SL2Z hc 125
        (by simpa only [← pow_mul, show 2 * 3 = 6 by rfl, show ((3 : ℕ) : ℤ) * 1 = 3 by norm_num] using h)
    have hB6 : OnePoint.IsBoundedAt c (fun τ : ℍ => 130 * theta3 (nome τ) ^ 6) 3 := by
      have h := isBoundedAt_pow_of_isCusp_SL2Z hc (isBoundedAt_theta3_sq hc) 3
      exact isBoundedAt_const_mul_of_isCusp_SL2Z hc 130
        (by simpa only [← pow_mul, show 2 * 3 = 6 by rfl, show ((3 : ℕ) : ℤ) * 1 = 3 by norm_num] using h)
    have hFD : OnePoint.IsBoundedAt c F_D 3 :=
      isBoundedAt_sub_of_isCusp_SL2Z hc
        ((isBoundedAt_sum_of_isCusp_SL2Z hc fun n _ => hA6 n).add hC6) hB6
    simpa [show ((4 : ℕ) : ℤ) * 3 = 12 by norm_num] using isBoundedAt_pow_of_isCusp_SL2Z hc hFD 4

lemma norm_nome_eq (τ : ℍ) : ‖nome τ‖ = Real.exp (-Real.pi * τ.im) := by
  rw [nome, Complex.norm_exp]
  congr 1
  have h : Real.pi * Complex.I * (τ : ℂ) = ((Real.pi : ℝ) : ℂ) * ((τ : ℂ) * Complex.I) := by ring
  rw [h, Complex.re_ofReal_mul, Complex.mul_I_re]
  change Real.pi * -τ.im = -Real.pi * τ.im
  ring

lemma norm_nomeFifth_eq (τ : ℍ) : ‖nomeFifth τ‖ = Real.exp (-Real.pi * τ.im / 5) := by
  rw [nomeFifth, Complex.norm_exp]
  congr 1
  have h : Real.pi * Complex.I * (τ : ℂ) / 5 =
      ((Real.pi / 5 : ℝ) : ℂ) * ((τ : ℂ) * Complex.I) := by push_cast; ring
  rw [h, Complex.re_ofReal_mul, Complex.mul_I_re]
  change Real.pi / 5 * -τ.im = -Real.pi * τ.im / 5
  ring

lemma norm_fifth_res_sub_zero_le (τ : ℍ) (r : ℤ) (N : ℕ)
    (hN : ∀ m : ℤ, m ≠ 0 → (N : ℝ) + ((m.natAbs - 1 : ℕ) : ℝ) ≤ ((5 * m + r : ℤ) : ℝ) ^ 2) :
    ‖(∑' m : ℤ, Complex.exp (Real.pi * Complex.I * ((5 * m + r : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5))) -
        Complex.exp (Real.pi * Complex.I * (r : ℂ) ^ 2 * ((τ : ℂ) / 5))‖ ≤
      2 * Real.exp (-Real.pi * (N : ℝ) * τ.im / 5) / (1 - Real.exp (-Real.pi * τ.im / 5)) := by
  let f : ℤ → ℂ := fun m =>
    Complex.exp (Real.pi * Complex.I * ((5 * m + r : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5))
  have hsum : Summable f := (summable_fifth_res τ r).of_norm
  have hsplit : (∑' m : ℤ, f m) - f 0 = ∑' m : ℕ, (f (m + 1 : ℕ) + f (-((m + 1 : ℕ) : ℤ))) := by
    let e : Option (Bool × ℕ) ≃ ℤ :=
      { toFun := fun o =>
          match o with
          | none => 0
          | some (false, m) => (m + 1 : ℕ)
          | some (true, m) => -((m + 1 : ℕ) : ℤ)
        invFun := fun z =>
          if z = 0 then none
          else if 0 < z then some (false, (z - 1).toNat)
          else some (true, (-z - 1).toNat)
        left_inv := fun o => by
          rcases o with _ | ⟨b, m⟩
          · rfl
          · cases b
            · dsimp; split_ifs <;> first | omega | (congr 2; omega)
            · dsimp; split_ifs <;> first | omega | (congr 2; omega)
        right_inv := fun z => by
          dsimp
          by_cases h0 : z = 0
          · rw [if_pos h0]; exact h0.symm
          · rw [if_neg h0]
            by_cases hp : 0 < z
            · rw [if_pos hp]; dsimp; omega
            · rw [if_neg hp]; dsimp; omega }
    rw [← e.tsum_eq]
    have hse : Summable (f ∘ e) := hsum.comp_injective e.injective
    change (∑' c : Option (Bool × ℕ), (f ∘ e) c) - f 0 = _
    rw [hse.tsum_eq_add_tsum_ite none]
    have hnone : (f ∘ e) none = f 0 := rfl
    rw [hnone, add_sub_cancel_left]
    have hpos_sum : Summable (fun m : ℕ => f (m + 1 : ℕ)) :=
      hsum.comp_injective (fun a b h => by dsimp at h; omega)
    have hneg_sum : Summable (fun m : ℕ => f (-((m + 1 : ℕ) : ℤ))) :=
      hsum.comp_injective (fun a b h => by dsimp at h; omega)
    rw [hpos_sum.tsum_add hneg_sum]
    let e2 : Bool × ℕ ≃ {x : Option (Bool × ℕ) // x ≠ none} :=
      { toFun := fun p => ⟨some p, Option.some_ne_none p⟩
        invFun := fun x => Option.get x.1 (Option.isSome_iff_ne_none.mpr x.2)
        left_inv := fun _ => rfl
        right_inv := fun ⟨x, hx⟩ => by cases x with | none => exact absurd rfl hx | some p => rfl }
    have hsub_eq : (∑' x : Option (Bool × ℕ), if x = none then 0 else (f ∘ e) x) =
        ∑' x : {x : Option (Bool × ℕ) // x ≠ none}, (f ∘ e) x.1 := by
      have := tsum_subtype_eq_of_support_subset (f := fun x : Option (Bool × ℕ) => if x = none then 0 else (f ∘ e) x)
        (s := {x : Option (Bool × ℕ) | x ≠ none}) (fun x hx => by
          simp only [Function.mem_support, ne_eq] at hx
          intro h; rw [h, if_pos rfl] at hx; exact hx rfl)
      rw [← this]
      refine tsum_congr fun x => by rw [if_neg x.2]
    rw [hsub_eq, ← e2.tsum_eq]
    have hse2 : Summable (fun p : Bool × ℕ => (f ∘ e) (some p)) :=
      hse.comp_injective (fun a b h => Option.some.inj h)
    change ∑' p : Bool × ℕ, (f ∘ e) (some p) = _
    rw [Summable.tsum_prod' hse2 (fun b => hse2.comp_injective (Prod.mk_right_injective b)),
      tsum_bool]
    dsimp [e]
  have hf0 : f 0 = Complex.exp (Real.pi * Complex.I * (r : ℂ) ^ 2 * ((τ : ℂ) / 5)) := by
    simp [f]
  rw [← hf0]
  change ‖(∑' m : ℤ, f m) - f 0‖ ≤ _
  rw [hsplit]
  have hτpos : 0 < τ.im := τ.2
  have hlt : Real.exp (-Real.pi * τ.im / 5) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hgeom : Summable fun m : ℕ =>
      2 * Real.exp (-Real.pi * (N : ℝ) * τ.im / 5) * Real.exp (-Real.pi * τ.im / 5) ^ m :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left _
  have hnorm_f : ∀ z : ℤ, z ≠ 0 →
      ‖f z‖ ≤ Real.exp (-Real.pi * (N : ℝ) * τ.im / 5) *
        Real.exp (-Real.pi * τ.im / 5) ^ (z.natAbs - 1) := by
    intro z hz
    simp only [f, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hre : (Real.pi * Complex.I * ((5 * z + r : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5)).re =
        -Real.pi * ((5 * z + r : ℤ) : ℝ) ^ 2 * τ.im / 5 := by
      have : Real.pi * Complex.I * ((5 * z + r : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5) =
          (((Real.pi * ((5 * z + r : ℤ) : ℝ) ^ 2 / 5 : ℝ) : ℂ) * ((τ : ℂ) * Complex.I)) := by
        push_cast; ring
      rw [this, Complex.re_ofReal_mul, Complex.mul_I_re]
      change Real.pi * ((5 * z + r : ℤ) : ℝ) ^ 2 / 5 * -τ.im =
        -Real.pi * ((5 * z + r : ℤ) : ℝ) ^ 2 * τ.im / 5
      ring
    rw [hre]
    have hNz := hN z hz
    have hlin : -Real.pi * (N : ℝ) * τ.im / 5 + ((z.natAbs - 1 : ℕ) : ℝ) * (-Real.pi * τ.im / 5) =
        -Real.pi * ((N : ℝ) + ((z.natAbs - 1 : ℕ) : ℝ)) * τ.im / 5 := by ring
    rw [hlin]
    have hmul : Real.pi * ((N : ℝ) + ((z.natAbs - 1 : ℕ) : ℝ)) * τ.im / 5 ≤
        Real.pi * ((5 * z + r : ℤ) : ℝ) ^ 2 * τ.im / 5 := by
      have h1 : Real.pi * ((N : ℝ) + ((z.natAbs - 1 : ℕ) : ℝ)) ≤
          Real.pi * ((5 * z + r : ℤ) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hNz Real.pi_pos.le
      have h2 := mul_le_mul_of_nonneg_right h1 hτpos.le
      linarith
    linarith
  have hbound : ∀ m : ℕ, ‖f (m + 1 : ℕ) + f (-((m + 1 : ℕ) : ℤ))‖ ≤
      2 * Real.exp (-Real.pi * (N : ℝ) * τ.im / 5) * Real.exp (-Real.pi * τ.im / 5) ^ m := by
    intro m
    have h1 := hnorm_f ((m + 1 : ℕ) : ℤ) (by omega)
    have h2 := hnorm_f (-((m + 1 : ℕ) : ℤ)) (by omega)
    have ha1 : (((m + 1 : ℕ) : ℤ).natAbs - 1) = m := by omega
    have ha2 : ((-((m + 1 : ℕ) : ℤ)).natAbs - 1) = m := by omega
    rw [ha1] at h1; rw [ha2] at h2
    calc
      ‖f (m + 1 : ℕ) + f (-((m + 1 : ℕ) : ℤ))‖
          ≤ ‖f (m + 1 : ℕ)‖ + ‖f (-((m + 1 : ℕ) : ℤ))‖ := norm_add_le _ _
      _ ≤ 2 * Real.exp (-Real.pi * (N : ℝ) * τ.im / 5) * Real.exp (-Real.pi * τ.im / 5) ^ m := by
          linarith
  calc
    ‖∑' m : ℕ, (f (m + 1 : ℕ) + f (-((m + 1 : ℕ) : ℤ)))‖
        ≤ ∑' m : ℕ, ‖f (m + 1 : ℕ) + f (-((m + 1 : ℕ) : ℤ))‖ :=
          norm_tsum_le_tsum_norm (hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hbound)
    _ ≤ ∑' m : ℕ, 2 * Real.exp (-Real.pi * (N : ℝ) * τ.im / 5) * Real.exp (-Real.pi * τ.im / 5) ^ m :=
          Summable.tsum_le_tsum hbound (hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hbound) hgeom
    _ = 2 * Real.exp (-Real.pi * (N : ℝ) * τ.im / 5) / (1 - Real.exp (-Real.pi * τ.im / 5)) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt]; ring

lemma isBigO_exp_of_le {a b : ℝ} (hab : b ≤ a) :
    (fun τ : ℍ => Real.exp (-a * τ.im)) =O[atImInfty] (fun τ : ℍ => Real.exp (-b * τ.im)) := by
  refine Asymptotics.IsBigO.of_bound 1 (eventually_atImInfty_of_forall 0 fun τ hτ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
  exact Real.exp_le_exp.mpr (by nlinarith)

lemma isBigO_exp_weaken {f : ℍ → ℂ} {a b : ℝ}
    (hf : f =O[atImInfty] (fun τ : ℍ => Real.exp (-a * τ.im))) (hab : b ≤ a) :
    f =O[atImInfty] (fun τ : ℍ => Real.exp (-b * τ.im)) :=
  hf.trans (isBigO_exp_of_le hab)

lemma isBigO_exp_to_bounded {f : ℍ → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hf : f =O[atImInfty] (fun τ : ℍ => Real.exp (-a * τ.im))) :
    IsBoundedAtImInfty f :=
  (isBigO_exp_weaken hf ha).trans_eventuallyEq (Eventually.of_forall fun τ => by simp)

lemma isBigO_exp_mul {f g : ℍ → ℂ} {a b : ℝ}
    (hf : f =O[atImInfty] (fun τ : ℍ => Real.exp (-a * τ.im)))
    (hg : g =O[atImInfty] (fun τ : ℍ => Real.exp (-b * τ.im))) :
    (fun τ : ℍ => f τ * g τ) =O[atImInfty] (fun τ : ℍ => Real.exp (-(a + b) * τ.im)) := by
  refine (hf.mul hg).trans_eventuallyEq (Eventually.of_forall fun τ => ?_)
  dsimp only
  rw [← Real.exp_add]
  congr 1; ring

lemma isBigO_exp_pow {f : ℍ → ℂ} {a : ℝ} (n : ℕ)
    (hf : f =O[atImInfty] (fun τ : ℍ => Real.exp (-a * τ.im))) :
    (fun τ : ℍ => f τ ^ n) =O[atImInfty] (fun τ : ℍ => Real.exp (-(n * a) * τ.im)) := by
  refine (hf.pow n).trans_eventuallyEq (Eventually.of_forall fun τ => ?_)
  dsimp only
  rw [← Real.exp_nat_mul]
  congr 1; ring

lemma isBigO_mul_bounded {f g : ℍ → ℂ} {a : ℝ}
    (hf : f =O[atImInfty] (fun τ : ℍ => Real.exp (-a * τ.im)))
    (hg : IsBoundedAtImInfty g) :
    (fun τ : ℍ => f τ * g τ) =O[atImInfty] (fun τ : ℍ => Real.exp (-a * τ.im)) :=
  (hf.mul hg).trans_eventuallyEq (Eventually.of_forall fun τ => by simp)

lemma isBigO_bounded_mul {f g : ℍ → ℂ} {a : ℝ}
    (hf : IsBoundedAtImInfty f)
    (hg : g =O[atImInfty] (fun τ : ℍ => Real.exp (-a * τ.im))) :
    (fun τ : ℍ => f τ * g τ) =O[atImInfty] (fun τ : ℍ => Real.exp (-a * τ.im)) :=
  (Asymptotics.IsBigO.mul hf hg).trans_eventuallyEq (Eventually.of_forall fun τ => by simp)

lemma isBoundedAtImInfty_const (c : ℂ) : IsBoundedAtImInfty (fun _ : ℍ => c) :=
  Asymptotics.IsBigO.of_bound ‖c‖ (Eventually.of_forall fun _ => by simp)

lemma F_D_isBigO_exp :
    F_D =O[atImInfty] (fun τ : ℍ => Real.exp (-(2 * Real.pi) * τ.im)) := by
  have hC_sub : (fun τ : ℍ => C_th τ - 1) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(5 * Real.pi) * τ.im)) := by
    refine Asymptotics.IsBigO.of_bound (2 / (1 - Real.exp (-5 * Real.pi)))
      (eventually_atImInfty_of_forall 1 fun τ hτ => ?_)
    rw [C_th_eq_jacobiTheta, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h5im : (5 * (τ : ℂ)).im = 5 * τ.im := by simp
    have h5pos : 0 < (5 * (τ : ℂ)).im := by rw [h5im]; linarith [τ.2]
    have hle := norm_jacobiTheta_sub_one_le h5pos
    rw [h5im] at hle
    have hexp_le : Real.exp (-Real.pi * (5 * τ.im)) ≤ Real.exp (-5 * Real.pi) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hexp_lt : Real.exp (-5 * Real.pi) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hden_pos : 0 < 1 - Real.exp (-5 * Real.pi) := by linarith
    have hden_le : 1 - Real.exp (-5 * Real.pi) ≤ 1 - Real.exp (-Real.pi * (5 * τ.im)) := by linarith
    calc
      ‖jacobiTheta (5 * (τ : ℂ)) - 1‖
          ≤ 2 / (1 - Real.exp (-Real.pi * (5 * τ.im))) * Real.exp (-Real.pi * (5 * τ.im)) := hle
      _ ≤ 2 / (1 - Real.exp (-5 * Real.pi)) * Real.exp (-Real.pi * (5 * τ.im)) := by gcongr
      _ = 2 / (1 - Real.exp (-5 * Real.pi)) * Real.exp (-(5 * Real.pi) * τ.im) := by
          congr 2; ring
  have hX_sub : (fun τ : ℍ => X_th τ - nomeFifth τ) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(16 * Real.pi / 5) * τ.im)) := by
    refine Asymptotics.IsBigO.of_bound (2 / (1 - Real.exp (-Real.pi / 5)))
      (eventually_atImInfty_of_forall 1 fun τ hτ => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : Complex.exp (Real.pi * Complex.I * ((1 : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5)) = nomeFifth τ := by
      rw [nomeFifth]; congr 1; push_cast; ring
    have hle := norm_fifth_res_sub_zero_le τ 1 16 (fun m hm => by
      have hi : (16 : ℤ) + ((m.natAbs - 1 : ℕ) : ℤ) ≤ (5 * m + 1) ^ 2 := by
        have hcases : m ≤ -1 ∨ 1 ≤ m := by omega
        rcases hcases with h | h
        · have habs : ((m.natAbs - 1 : ℕ) : ℤ) = -m - 1 := by omega
          nlinarith
        · have habs : ((m.natAbs - 1 : ℕ) : ℤ) = m - 1 := by omega
          nlinarith
      exact_mod_cast hi)
    rw [h1] at hle
    have hexp_le : Real.exp (-Real.pi * τ.im / 5) ≤ Real.exp (-Real.pi / 5) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hexp_lt : Real.exp (-Real.pi / 5) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hden_pos : 0 < 1 - Real.exp (-Real.pi / 5) := by linarith
    have hden_le : 1 - Real.exp (-Real.pi / 5) ≤ 1 - Real.exp (-Real.pi * τ.im / 5) := by linarith
    calc
      ‖X_th τ - nomeFifth τ‖
          ≤ 2 * Real.exp (-Real.pi * (16 : ℕ) * τ.im / 5) / (1 - Real.exp (-Real.pi * τ.im / 5)) := hle
      _ ≤ 2 * Real.exp (-Real.pi * (16 : ℕ) * τ.im / 5) / (1 - Real.exp (-Real.pi / 5)) := by gcongr
      _ = 2 / (1 - Real.exp (-Real.pi / 5)) * Real.exp (-(16 * Real.pi / 5) * τ.im) := by
          have harg : -Real.pi * ((16 : ℕ) : ℝ) * τ.im / 5 = -(16 * Real.pi / 5) * τ.im := by
            push_cast; ring
          rw [harg]; ring
  have hY_sub : (fun τ : ℍ => Y_th τ - nomeFifth τ ^ 4) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(9 * Real.pi / 5) * τ.im)) := by
    refine Asymptotics.IsBigO.of_bound (2 / (1 - Real.exp (-Real.pi / 5)))
      (eventually_atImInfty_of_forall 1 fun τ hτ => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : Complex.exp (Real.pi * Complex.I * ((2 : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 5)) = nomeFifth τ ^ 4 := by
      rw [nomeFifth, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hle := norm_fifth_res_sub_zero_le τ 2 9 (fun m hm => by
      have hi : (9 : ℤ) + ((m.natAbs - 1 : ℕ) : ℤ) ≤ (5 * m + 2) ^ 2 := by
        have hcases : m ≤ -1 ∨ 1 ≤ m := by omega
        rcases hcases with h | h
        · have habs : ((m.natAbs - 1 : ℕ) : ℤ) = -m - 1 := by omega
          nlinarith
        · have habs : ((m.natAbs - 1 : ℕ) : ℤ) = m - 1 := by omega
          nlinarith
      exact_mod_cast hi)
    rw [h1] at hle
    have hexp_le : Real.exp (-Real.pi * τ.im / 5) ≤ Real.exp (-Real.pi / 5) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hexp_lt : Real.exp (-Real.pi / 5) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hden_pos : 0 < 1 - Real.exp (-Real.pi / 5) := by linarith
    have hden_le : 1 - Real.exp (-Real.pi / 5) ≤ 1 - Real.exp (-Real.pi * τ.im / 5) := by linarith
    calc
      ‖Y_th τ - nomeFifth τ ^ 4‖
          ≤ 2 * Real.exp (-Real.pi * (9 : ℕ) * τ.im / 5) / (1 - Real.exp (-Real.pi * τ.im / 5)) := hle
      _ ≤ 2 * Real.exp (-Real.pi * (9 : ℕ) * τ.im / 5) / (1 - Real.exp (-Real.pi / 5)) := by gcongr
      _ = 2 / (1 - Real.exp (-Real.pi / 5)) * Real.exp (-(9 * Real.pi / 5) * τ.im) := by
          have harg : -Real.pi * ((9 : ℕ) : ℝ) * τ.im / 5 = -(9 * Real.pi / 5) * τ.im := by
            push_cast; ring
          rw [harg]; ring
  have hq5 : nomeFifth =O[atImInfty] (fun τ : ℍ => Real.exp (-(Real.pi / 5) * τ.im)) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun τ => ?_)
    rw [norm_nomeFifth_eq, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    exact le_of_eq (by congr 1; ring)
  have hq5_4 : (fun τ : ℍ => nomeFifth τ ^ 4) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(4 * Real.pi / 5) * τ.im)) :=
    isBigO_exp_weaken (isBigO_exp_pow 4 hq5) (by linarith [Real.pi_pos])
  have hX_O : X_th =O[atImInfty] (fun τ : ℍ => Real.exp (-(Real.pi / 5) * τ.im)) := by
    have hsum : X_th = fun τ => (X_th τ - nomeFifth τ) + nomeFifth τ := by ext τ; ring
    rw [hsum]
    exact (isBigO_exp_weaken hX_sub (by linarith [Real.pi_pos])).add hq5
  have hY_O : Y_th =O[atImInfty] (fun τ : ℍ => Real.exp (-(4 * Real.pi / 5) * τ.im)) := by
    have hsum : Y_th = fun τ => (Y_th τ - nomeFifth τ ^ 4) + nomeFifth τ ^ 4 := by ext τ; ring
    rw [hsum]
    exact (isBigO_exp_weaken hY_sub (by linarith [Real.pi_pos])).add hq5_4
  have hC_O : IsBoundedAtImInfty C_th := by
    have hsum : C_th = fun τ => (C_th τ - 1) + (1 : ℂ) := by ext τ; ring
    rw [hsum]
    exact (isBigO_exp_to_bounded (by linarith [Real.pi_pos]) hC_sub).add (isBoundedAtImInfty_const 1)
  have hXY_O : (fun τ : ℍ => X_th τ * Y_th τ) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-Real.pi * τ.im)) :=
    isBigO_exp_weaken (isBigO_exp_mul hX_O hY_O) (by linarith [Real.pi_pos])
  have hX5_sub : (fun τ : ℍ => X_th τ ^ 5 - nomeFifth τ ^ 5) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(2 * Real.pi) * τ.im)) := by
    have hfac : (fun τ : ℍ => X_th τ ^ 5 - nomeFifth τ ^ 5) =
        fun τ => (X_th τ - nomeFifth τ) *
          (X_th τ ^ 4 + X_th τ ^ 3 * nomeFifth τ + X_th τ ^ 2 * nomeFifth τ ^ 2 +
            X_th τ * nomeFifth τ ^ 3 + nomeFifth τ ^ 4) := by ext τ; ring
    rw [hfac]
    have hX1 : IsBoundedAtImInfty X_th := isBigO_exp_to_bounded (by linarith [Real.pi_pos]) hX_O
    have hq1 : IsBoundedAtImInfty nomeFifth := isBigO_exp_to_bounded (by linarith [Real.pi_pos]) hq5
    have hpoly : IsBoundedAtImInfty (fun τ : ℍ =>
        X_th τ ^ 4 + X_th τ ^ 3 * nomeFifth τ + X_th τ ^ 2 * nomeFifth τ ^ 2 +
          X_th τ * nomeFifth τ ^ 3 + nomeFifth τ ^ 4) :=
      ((((isBoundedAtImInfty_pow hX1 4).add ((isBoundedAtImInfty_pow hX1 3).mul hq1)).add
        ((isBoundedAtImInfty_pow hX1 2).mul (isBoundedAtImInfty_pow hq1 2))).add
        (hX1.mul (isBoundedAtImInfty_pow hq1 3))).add (isBoundedAtImInfty_pow hq1 4)
    exact isBigO_exp_weaken (isBigO_mul_bounded hX_sub hpoly) (by linarith [Real.pi_pos])
  have hY5_O : (fun τ : ℍ => Y_th τ ^ 5) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(2 * Real.pi) * τ.im)) :=
    isBigO_exp_weaken (isBigO_exp_pow 5 hY_O) (by linarith [Real.pi_pos])
  have hXY_sub : (fun τ : ℍ => X_th τ * Y_th τ - nomeFifth τ ^ 5) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(2 * Real.pi) * τ.im)) := by
    have hsplit : (fun τ : ℍ => X_th τ * Y_th τ - nomeFifth τ ^ 5) =
        fun τ => (X_th τ - nomeFifth τ) * Y_th τ + nomeFifth τ * (Y_th τ - nomeFifth τ ^ 4) := by
      ext τ; ring
    rw [hsplit]
    exact (isBigO_exp_weaken (isBigO_exp_mul hX_sub hY_O) (by linarith [Real.pi_pos])).add
      (isBigO_exp_weaken (isBigO_exp_mul hq5 hY_sub) (by linarith [Real.pi_pos]))
  have hC_sub2 : (fun τ : ℍ => C_th τ - 1) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(2 * Real.pi) * τ.im)) :=
    isBigO_exp_weaken hC_sub (by linarith [Real.pi_pos])
  have hC4_sub : (fun τ : ℍ => C_th τ ^ 4 - 1) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(2 * Real.pi) * τ.im)) := by
    have hfac : (fun τ : ℍ => C_th τ ^ 4 - 1) =
        fun τ => (C_th τ - 1) * (C_th τ ^ 3 + C_th τ ^ 2 + C_th τ + 1) := by ext τ; ring
    rw [hfac]
    have hpoly : IsBoundedAtImInfty (fun τ : ℍ => C_th τ ^ 3 + C_th τ ^ 2 + C_th τ + 1) :=
      (((isBoundedAtImInfty_pow hC_O 3).add (isBoundedAtImInfty_pow hC_O 2)).add hC_O).add
        (isBoundedAtImInfty_const 1)
    exact isBigO_mul_bounded hC_sub2 hpoly
  have hXY2 : (fun τ : ℍ => (X_th τ * Y_th τ) ^ 2) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(2 * Real.pi) * τ.im)) :=
    isBigO_exp_weaken (isBigO_exp_pow 2 hXY_O) (by push_cast; linarith [Real.pi_pos])
  have hXY3 : (fun τ : ℍ => (X_th τ * Y_th τ) ^ 3) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(2 * Real.pi) * τ.im)) :=
    isBigO_exp_weaken (isBigO_exp_pow 3 hXY_O) (by push_cast; linarith [Real.pi_pos])
  have hq5_5 : IsBoundedAtImInfty (fun τ : ℍ => nomeFifth τ ^ 5) :=
    isBigO_exp_to_bounded (by linarith [Real.pi_pos]) (isBigO_exp_pow 5 hq5)
  have hcore : (fun τ : ℍ => (X_th τ ^ 5 + Y_th τ ^ 5) * C_th τ -
      (X_th τ * Y_th τ * C_th τ ^ 4 - (X_th τ * Y_th τ) ^ 2 * C_th τ ^ 2 +
        2 * (X_th τ * Y_th τ) ^ 3)) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(2 * Real.pi) * τ.im)) := by
    have hdecomp : (fun τ : ℍ => (X_th τ ^ 5 + Y_th τ ^ 5) * C_th τ -
        (X_th τ * Y_th τ * C_th τ ^ 4 - (X_th τ * Y_th τ) ^ 2 * C_th τ ^ 2 +
          2 * (X_th τ * Y_th τ) ^ 3)) =
        fun τ =>
          (X_th τ ^ 5 - nomeFifth τ ^ 5) * C_th τ +
          Y_th τ ^ 5 * C_th τ +
          nomeFifth τ ^ 5 * (C_th τ - 1) -
          (X_th τ * Y_th τ - nomeFifth τ ^ 5) * C_th τ ^ 4 -
          nomeFifth τ ^ 5 * (C_th τ ^ 4 - 1) +
          (X_th τ * Y_th τ) ^ 2 * C_th τ ^ 2 -
          2 * (X_th τ * Y_th τ) ^ 3 := by
      ext τ; ring
    rw [hdecomp]
    have t1 := isBigO_mul_bounded hX5_sub hC_O
    have t2 := isBigO_mul_bounded hY5_O hC_O
    have t3 := isBigO_bounded_mul hq5_5 hC_sub2
    have t4 := isBigO_mul_bounded hXY_sub (isBoundedAtImInfty_pow hC_O 4)
    have t5 := isBigO_bounded_mul hq5_5 hC4_sub
    have t6 := isBigO_mul_bounded hXY2 (isBoundedAtImInfty_pow hC_O 2)
    have t7 := hXY3.const_mul_left (2 : ℂ)
    exact (((((t1.add t2).add t3).sub t4).sub t5).add t6).sub t7
  have hFD_eq : F_D = fun τ => (960 : ℂ) * ((X_th τ ^ 5 + Y_th τ ^ 5) * C_th τ -
      (X_th τ * Y_th τ * C_th τ ^ 4 - (X_th τ * Y_th τ) ^ 2 * C_th τ ^ 2 +
        2 * (X_th τ * Y_th τ) ^ 3)) := by
    ext τ; exact F_D_eq_960_mul τ
  rw [hFD_eq]
  exact hcore.const_mul_left 960

/-- Identity D: (X^5 + Y^5) * C = X*Y*C^4 - X^2*Y^2*C^2 + 2*X^3*Y^3 for all tau in H. -/
theorem identity_D (τ : ℍ) :
    (X_th τ ^ 5 + Y_th τ ^ 5) * C_th τ =
      X_th τ * Y_th τ * C_th τ ^ 4 - (X_th τ * Y_th τ) ^ 2 * C_th τ ^ 2 +
        2 * (X_th τ * Y_th τ) ^ 3 := by
  have hdecay : (fun w : ℍ => F_D_pow4 w) =O[atImInfty]
      (fun w : ℍ => Real.exp (-Real.pi * (8 : ℕ) * w.im)) := by
    have h4 := isBigO_exp_pow 4 F_D_isBigO_exp
    refine h4.trans_eventuallyEq (Eventually.of_forall fun w => ?_)
    dsimp only; congr 1; push_cast; ring
  have hzero : F_D_pow4 τ = 0 :=
    modularForm_eq_zero_of_isBigO_exp T_not_mem_GammaTheta GammaTheta_card_quotient_le
      (by norm_num : (12 * 3) / 12 < 8) F_D_pow4 hdecay τ
  have hFD0 : F_D τ = 0 := pow_eq_zero_iff (by norm_num : 4 ≠ 0) |>.mp hzero
  rw [F_D_eq_960_mul] at hFD0
  have hsub0 : (X_th τ ^ 5 + Y_th τ ^ 5) * C_th τ -
      (X_th τ * Y_th τ * C_th τ ^ 4 - (X_th τ * Y_th τ) ^ 2 * C_th τ ^ 2 +
        2 * (X_th τ * Y_th τ) ^ 3) = 0 :=
    (mul_eq_zero.mp hFD0).resolve_left (by norm_num)
  exact sub_eq_zero.mp hsub0

/-! ### Section 5: Proof of Identity E via weight-12 modular form on Gamma_theta cap Gamma_0(5) -/

/-- The subgroup Gamma_theta cap Gamma_0(5) of SL(2, Z), index <= 18. -/
def G5 : Subgroup SL(2, ℤ) := GammaTheta ⊓ CongruenceSubgroup.Gamma0 5

lemma T_not_mem_G5 : ModularGroup.T ∉ G5 := fun h => T_not_mem_GammaTheta h.1

/-- Projective line map SL(2, Z) -> P^1(ZMod 5) classifying left cosets of Gamma_0(5). -/
def p5Map (g : SL(2, ℤ)) : Option (ZMod 5) :=
  if (g 0 0 : ZMod 5) = 0 then none else some ((g 1 0 : ZMod 5) * (g 0 0 : ZMod 5)⁻¹)

lemma p5Map_eq_iff (g₁ g₂ : SL(2, ℤ)) :
    p5Map g₁ = p5Map g₂ ↔ g₁⁻¹ * g₂ ∈ CongruenceSubgroup.Gamma0 5 := by
  have hmem : g₁⁻¹ * g₂ ∈ CongruenceSubgroup.Gamma0 5 ↔
      (g₁ 0 0 : ZMod 5) * (g₂ 1 0 : ZMod 5) = (g₁ 1 0 : ZMod 5) * (g₂ 0 0 : ZMod 5) := by
    rw [CongruenceSubgroup.Gamma0_mem]
    have h10 : ((g₁⁻¹ * g₂) 1 0 : ℤ) = -(g₁ 1 0) * g₂ 0 0 + g₁ 0 0 * g₂ 1 0 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.SL2_inv_expl,
        Matrix.mul_apply, Fin.sum_univ_two]
      simp
    rw [h10]
    push_cast
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  have hne1 : (g₁ 0 0 : ZMod 5) = 0 → (g₁ 1 0 : ZMod 5) ≠ 0 := by
    intro h0 h1
    have hdet := congrArg (Int.cast : ℤ → ZMod 5) g₁.prop
    rw [Matrix.det_fin_two] at hdet
    push_cast at hdet
    rw [h0, h1] at hdet
    simp only [zero_mul, mul_zero, sub_self] at hdet
    exact absurd hdet (by decide)
  have hne2 : (g₂ 0 0 : ZMod 5) = 0 → (g₂ 1 0 : ZMod 5) ≠ 0 := by
    intro h0 h1
    have hdet := congrArg (Int.cast : ℤ → ZMod 5) g₂.prop
    rw [Matrix.det_fin_two] at hdet
    push_cast at hdet
    rw [h0, h1] at hdet
    simp only [zero_mul, mul_zero, sub_self] at hdet
    exact absurd hdet (by decide)
  rw [hmem]
  unfold p5Map
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  set a₁ : ZMod 5 := (g₁ 0 0 : ZMod 5)
  set c₁ : ZMod 5 := (g₁ 1 0 : ZMod 5)
  set a₂ : ZMod 5 := (g₂ 0 0 : ZMod 5)
  set c₂ : ZMod 5 := (g₂ 1 0 : ZMod 5)
  by_cases h1 : a₁ = 0 <;> by_cases h2 : a₂ = 0
  · simp [h1, h2]
  · simp only [if_pos h1, if_neg h2, reduceCtorEq, false_iff]
    rw [h1, zero_mul]
    exact Ne.symm (mul_ne_zero (hne1 h1) h2)
  · simp only [if_neg h1, if_pos h2, reduceCtorEq, false_iff]
    rw [h2, mul_zero]
    exact mul_ne_zero h1 (hne2 h2)
  · simp only [if_neg h1, if_neg h2, Option.some.injEq]
    constructor
    · intro heq
      calc
        a₁ * c₂ = a₁ * (c₂ * a₂⁻¹) * a₂ := by
          rw [mul_assoc a₁, mul_assoc c₂, inv_mul_cancel₀ h2, mul_one]
        _ = a₁ * (c₁ * a₁⁻¹) * a₂ := by rw [heq]
        _ = c₁ * a₂ := by rw [mul_comm c₁ a₁⁻¹, ← mul_assoc, mul_inv_cancel₀ h1, one_mul]
    · intro heq
      calc
        c₁ * a₁⁻¹ = (c₁ * a₂) * (a₁⁻¹ * a₂⁻¹) := by
          rw [mul_comm a₁⁻¹ a₂⁻¹, ← mul_assoc, mul_assoc c₁ a₂ a₂⁻¹, mul_inv_cancel₀ h2, mul_one]
        _ = (a₁ * c₂) * (a₁⁻¹ * a₂⁻¹) := by rw [heq]
        _ = c₂ * a₂⁻¹ := by
          rw [mul_comm a₁ c₂, mul_assoc c₂ a₁, ← mul_assoc a₁ a₁⁻¹, mul_inv_cancel₀ h1, one_mul]

lemma G5_quotient_inj :
    Function.Injective
      (Quotient.lift (s := QuotientGroup.leftRel G5)
        (fun g : SL(2, ℤ) => ((QuotientGroup.mk g : SL(2, ℤ) ⧸ GammaTheta), p5Map g))
        (fun a b hab => by
          have hab' : a⁻¹ * b ∈ G5 := QuotientGroup.leftRel_apply.mp hab
          apply Prod.ext
          · exact QuotientGroup.eq.mpr hab'.1
          · exact (p5Map_eq_iff a b).mpr hab'.2)) := by
  intro q₁ q₂ hq
  induction q₁ using Quotient.inductionOn with
  | h a =>
    induction q₂ using Quotient.inductionOn with
    | h b =>
      have h1 : (QuotientGroup.mk a : SL(2, ℤ) ⧸ GammaTheta) = QuotientGroup.mk b :=
        congrArg Prod.fst hq
      have h2 : p5Map a = p5Map b := congrArg Prod.snd hq
      exact QuotientGroup.eq.mpr ⟨QuotientGroup.eq.mp h1, (p5Map_eq_iff a b).mp h2⟩

instance instFiniteQuotientG5 : Finite (SL(2, ℤ) ⧸ G5) :=
  Finite.of_injective _ G5_quotient_inj

instance instFiniteIndexG5 : G5.FiniteIndex :=
  Subgroup.finiteIndex_of_finite_quotient

lemma G5_card_quotient_le : Nat.card (SL(2, ℤ) ⧸ G5) ≤ 18 := by
  have hle : Nat.card (SL(2, ℤ) ⧸ G5) ≤
      Nat.card ((SL(2, ℤ) ⧸ GammaTheta) × Option (ZMod 5)) :=
    Nat.card_le_card_of_injective _ G5_quotient_inj
  rw [Nat.card_prod] at hle
  have hopt : Nat.card (Option (ZMod 5)) = 6 := by simp [Nat.card_eq_fintype_card]
  rw [hopt] at hle
  have hgt := GammaTheta_card_quotient_le
  omega

lemma eps_pow_four (g : GammaTheta) : (eps g : ℂ) ^ 4 = 1 := by
  have h : (eps g : ℂ) = (-Complex.I) ^ (epsLog (g.1 1 0 : ZMod 4) (g.1 1 1 : ZMod 4)).val := rfl
  rw [h, ← pow_mul, mul_comm, pow_mul]
  have hI4 : (-Complex.I) ^ 4 = (1 : ℂ) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; norm_num
  rw [hI4, one_pow]

/-- On G5 = Gamma_theta cap Gamma_0(5), C_th^2 transforms with the EXACT same character eps as theta_3^2. -/
lemma C_th_sq_smul_G5 (g : G5) (τ : ℍ) :
    C_th (g.1 • τ) ^ 2 =
      (eps ⟨g.1, g.2.1⟩ : ℂ) * denom (Matrix.SpecialLinearGroup.mapGL ℝ g.1) τ * C_th τ ^ 2 := by
  have hdvd : ((5 : ℕ) : ℤ) ∣ g.1 1 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact g.2.2
  rcases hdvd with ⟨c', hc'⟩
  have hc'eq : g.1 1 0 = 5 * c' := by simpa using hc'
  have hdet' : g.1 0 0 * g.1 1 1 - (5 * g.1 0 1) * c' = 1 := by
    have hdet := g.1.prop
    rw [Matrix.det_fin_two] at hdet
    linear_combination hdet + g.1 0 1 * hc'eq
  let g' : SL(2, ℤ) := ⟨!![g.1 0 0, 5 * g.1 0 1; c', g.1 1 1], by
    rw [Matrix.det_fin_two]; simpa using hdet'⟩
  have hg'_GT : g' ∈ GammaTheta := by
    refine ⟨g.2.1.1, ?_⟩
    have h2 : (g.1 0 1 : ZMod 2) = (g.1 1 0 : ZMod 2) := g.2.1.2
    have h52 : (5 : ZMod 2) = 1 := by decide
    change ((5 * g.1 0 1 : ℤ) : ZMod 2) = (c' : ZMod 2)
    push_cast
    rw [h52, one_mul, h2, hc'eq]
    push_cast; rw [h52, one_mul]
  have heps_eq : (eps ⟨g', hg'_GT⟩ : ℂ) = (eps ⟨g.1, g.2.1⟩ : ℂ) := by
    have hc4 : (g' 1 0 : ZMod 4) = (g.1 1 0 : ZMod 4) := by
      have h54 : (5 : ZMod 4) = 1 := by decide
      change (c' : ZMod 4) = (g.1 1 0 : ZMod 4)
      rw [hc'eq]; push_cast; rw [h54, one_mul]
    have hd4 : (g' 1 1 : ZMod 4) = (g.1 1 1 : ZMod 4) := rfl
    change ((-Complex.I) : ℂ) ^ (epsLog (g' 1 0 : ZMod 4) (g' 1 1 : ZMod 4)).val =
      ((-Complex.I) : ℂ) ^ (epsLog (g.1 1 0 : ZMod 4) (g.1 1 1 : ZMod 4)).val
    rw [hc4, hd4]
  have h5τ_pos : 0 < (5 * (τ : ℂ)).im := by
    have : (5 * (τ : ℂ)).im = 5 * (τ : ℂ).im := by simp
    linarith [τ.2]
  let w : ℍ := ⟨5 * (τ : ℂ), h5τ_pos⟩
  have hden : denom (Matrix.SpecialLinearGroup.mapGL ℝ g') w =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ g.1) τ := by
    rw [denom, denom]
    have h10' : ((Matrix.SpecialLinearGroup.mapGL ℝ g') 1 0 : ℝ) = (c' : ℝ) := by
      change ((g' 1 0 : ℤ) : ℝ) = c'; simp [g']
    have h11' : ((Matrix.SpecialLinearGroup.mapGL ℝ g') 1 1 : ℝ) = (g.1 1 1 : ℝ) := by
      change ((g' 1 1 : ℤ) : ℝ) = g.1 1 1; simp [g']
    have h10 : ((Matrix.SpecialLinearGroup.mapGL ℝ g.1) 1 0 : ℝ) = (5 * c' : ℤ) := by
      change ((g.1 1 0 : ℤ) : ℝ) = (5 * c' : ℤ); rw [hc'eq]
    have h11 : ((Matrix.SpecialLinearGroup.mapGL ℝ g.1) 1 1 : ℝ) = (g.1 1 1 : ℝ) := rfl
    rw [h10', h11', h10, h11]
    simp only [w]
    push_cast; ring
  have hsmul : ((g' • w : ℍ) : ℂ) = 5 * ((g.1 • τ : ℍ) : ℂ) := by
    have hdet1 : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ g').det.val := by
      simp [Matrix.SpecialLinearGroup.mapGL]
    have hdet2 : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ g.1).det.val := by
      simp [Matrix.SpecialLinearGroup.mapGL]
    change (((Matrix.SpecialLinearGroup.mapGL ℝ g') • w : ℍ) : ℂ) =
      5 * (((Matrix.SpecialLinearGroup.mapGL ℝ g.1) • τ : ℍ) : ℂ)
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet1, UpperHalfPlane.coe_smul_of_det_pos hdet2, hden]
    have hnum : UpperHalfPlane.num (Matrix.SpecialLinearGroup.mapGL ℝ g') (w : ℂ) =
        5 * UpperHalfPlane.num (Matrix.SpecialLinearGroup.mapGL ℝ g.1) (τ : ℂ) := by
      rw [UpperHalfPlane.num, UpperHalfPlane.num]
      have h00' : ((Matrix.SpecialLinearGroup.mapGL ℝ g') 0 0 : ℝ) = (g.1 0 0 : ℝ) := by
        change ((g' 0 0 : ℤ) : ℝ) = g.1 0 0; simp [g']
      have h01' : ((Matrix.SpecialLinearGroup.mapGL ℝ g') 0 1 : ℝ) = (5 * g.1 0 1 : ℤ) := by
        change ((g' 0 1 : ℤ) : ℝ) = (5 * g.1 0 1 : ℤ); simp [g']
      have h00 : ((Matrix.SpecialLinearGroup.mapGL ℝ g.1) 0 0 : ℝ) = (g.1 0 0 : ℝ) := rfl
      have h01 : ((Matrix.SpecialLinearGroup.mapGL ℝ g.1) 0 1 : ℝ) = (g.1 0 1 : ℝ) := rfl
      rw [h00', h01', h00, h01]
      simp only [w]
      push_cast; ring
    rw [hnum, mul_div_assoc]
  rw [C_th_eq_jacobiTheta, C_th_eq_jacobiTheta, ← hsmul]
  have hsq := jacobiTheta_sq_smul_GammaTheta ⟨g', hg'_GT⟩ w
  rw [heps_eq, hden] at hsq
  exact hsq

/-- The weight-6 form F_E = 256 B^2 C^2 B_2^4 B_4^4 - (B^2 - C^2) (5 C^2 - B^2)^5 on G5. -/
noncomputable def F_E (τ : ℍ) : ℂ :=
  256 * theta3 (nome τ) ^ 2 * C_th τ ^ 2 * theta2 τ ^ 4 * theta4 (nome τ) ^ 4 -
    (theta3 (nome τ) ^ 2 - C_th τ ^ 2) * (5 * C_th τ ^ 2 - theta3 (nome τ) ^ 2) ^ 5

lemma F_E_smul_G5 (g : G5) (τ : ℍ) :
    F_E (g.1 • τ) =
      (eps ⟨g.1, g.2.1⟩ : ℂ) ^ 2 * denom (Matrix.SpecialLinearGroup.mapGL ℝ g.1) τ ^ 6 * F_E τ := by
  unfold F_E
  have hB : theta3 (nome (g.1 • τ)) ^ 2 =
      (eps ⟨g.1, g.2.1⟩ : ℂ) * denom (Matrix.SpecialLinearGroup.mapGL ℝ g.1) τ *
        theta3 (nome τ) ^ 2 := by
    rw [theta3_nome, theta3_nome]; exact jacobiTheta_sq_smul_GammaTheta ⟨g.1, g.2.1⟩ τ
  have hC := C_th_sq_smul_G5 g τ
  have h24 := theta2_pow4_mul_theta4_pow4_smul_GammaTheta ⟨g.1, g.2.1⟩ τ
  have he4 := eps_pow_four ⟨g.1, g.2.1⟩
  set e : ℂ := (eps ⟨g.1, g.2.1⟩ : ℂ)
  set d : ℂ := denom (Matrix.SpecialLinearGroup.mapGL ℝ g.1) τ
  set B2 : ℂ := theta3 (nome τ) ^ 2
  set C2 : ℂ := C_th τ ^ 2
  have hterm1 : 256 * theta3 (nome (g.1 • τ)) ^ 2 * C_th (g.1 • τ) ^ 2 *
      theta2 (g.1 • τ) ^ 4 * theta4 (nome (g.1 • τ)) ^ 4 =
      e ^ 2 * d ^ 6 * (256 * B2 * C2 * theta2 τ ^ 4 * theta4 (nome τ) ^ 4) := by
    calc
      256 * theta3 (nome (g.1 • τ)) ^ 2 * C_th (g.1 • τ) ^ 2 *
          theta2 (g.1 • τ) ^ 4 * theta4 (nome (g.1 • τ)) ^ 4
          = 256 * theta3 (nome (g.1 • τ)) ^ 2 * C_th (g.1 • τ) ^ 2 *
              (theta2 (g.1 • τ) ^ 4 * theta4 (nome (g.1 • τ)) ^ 4) := by ring
      _ = 256 * (e * d * B2) * (e * d * C2) * (d ^ 4 * (theta2 τ ^ 4 * theta4 (nome τ) ^ 4)) := by
            rw [hB, hC, h24]
      _ = e ^ 2 * d ^ 6 * (256 * B2 * C2 * theta2 τ ^ 4 * theta4 (nome τ) ^ 4) := by ring
  have hterm2 : (theta3 (nome (g.1 • τ)) ^ 2 - C_th (g.1 • τ) ^ 2) *
      (5 * C_th (g.1 • τ) ^ 2 - theta3 (nome (g.1 • τ)) ^ 2) ^ 5 =
      e ^ 2 * d ^ 6 * ((B2 - C2) * (5 * C2 - B2) ^ 5) := by
    rw [hB, hC]
    linear_combination e ^ 2 * d ^ 6 * (B2 - C2) * (5 * C2 - B2) ^ 5 * he4
  rw [hterm1, hterm2]
  ring

/-- The weight-12 modular form F_E^2 on G5 = Gamma_theta cap Gamma_0(5). -/
noncomputable def F_E_pow2 :
    ModularForm (G5.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 12 where
  toFun τ := F_E τ ^ 2
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    ext τ
    change ((fun z : ℍ => F_E z ^ 2) ∣[(12 : ℤ)] γ) τ = F_E τ ^ 2
    rw [SL_slash_apply', F_E_smul_G5 ⟨γ, hγ⟩ τ]
    have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ≠ 0 :=
      UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
    have he4 := eps_pow_four ⟨γ, hγ.1⟩
    have hcancel : denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ 12 *
        denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (-12 : ℤ) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hd]; norm_num
    calc
      ((eps ⟨γ, hγ.1⟩ : ℂ) ^ 2 * denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ 6 * F_E τ) ^ 2 *
          denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (-12 : ℤ)
          = (eps ⟨γ, hγ.1⟩ : ℂ) ^ 4 *
              (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ 12 *
                denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (-12 : ℤ)) * F_E τ ^ 2 := by ring
      _ = F_E τ ^ 2 := by rw [he4, hcancel]; ring
  holo' := by
    have hFE : MDiff F_E := by
      unfold F_E
      exact (((((mdifferentiable_const.mul (mdiff_theta3_nome.pow 2)).mul (mdiff_C_th.pow 2)).mul
        (mdiff_theta2.pow 4)).mul (mdiff_theta4_nome.pow 4))).sub
        (((mdiff_theta3_nome.pow 2).sub (mdiff_C_th.pow 2)).mul
          (((mdifferentiable_const.mul (mdiff_C_th.pow 2)).sub (mdiff_theta3_nome.pow 2)).pow 5))
    exact hFE.pow 2
  bdd_at_cusps' := by
    intro c hc
    have hArith : (G5.map (Matrix.SpecialLinearGroup.mapGL ℝ)).IsArithmetic :=
      Subgroup.isArithmetic_iff_finiteIndex.mpr inferInstance
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    have hB2 := isBoundedAt_theta3_sq hc
    have hC2 := isBoundedAt_C_th_sq hc
    have h24 := isBoundedAt_theta2_pow4_mul_theta4_pow4 hc
    have hBC : OnePoint.IsBoundedAt c (fun τ : ℍ => theta3 (nome τ) ^ 2 * C_th τ ^ 2) 2 := by
      have h := isBoundedAt_mul_of_isCusp_SL2Z hc hB2 hC2
      rw [show (1 : ℤ) + 1 = 2 by norm_num] at h; exact h
    have hBC24 : OnePoint.IsBoundedAt c
        (fun τ : ℍ => (theta3 (nome τ) ^ 2 * C_th τ ^ 2) *
          (theta2 τ ^ 4 * theta4 (nome τ) ^ 4)) 6 := by
      have h := isBoundedAt_mul_of_isCusp_SL2Z hc hBC h24
      rw [show (2 : ℤ) + 4 = 6 by norm_num] at h; exact h
    have ht1 : OnePoint.IsBoundedAt c
        (fun τ : ℍ => 256 * theta3 (nome τ) ^ 2 * C_th τ ^ 2 * theta2 τ ^ 4 * theta4 (nome τ) ^ 4) 6 := by
      have h : (fun τ : ℍ => 256 * theta3 (nome τ) ^ 2 * C_th τ ^ 2 * theta2 τ ^ 4 * theta4 (nome τ) ^ 4) =
          fun τ : ℍ => (256 : ℂ) * ((theta3 (nome τ) ^ 2 * C_th τ ^ 2) *
            (theta2 τ ^ 4 * theta4 (nome τ) ^ 4)) := by ext τ; ring
      rw [h]
      exact isBoundedAt_const_mul_of_isCusp_SL2Z hc 256 hBC24
    have ht2 : OnePoint.IsBoundedAt c
        (fun τ : ℍ => (theta3 (nome τ) ^ 2 - C_th τ ^ 2) *
          (5 * C_th τ ^ 2 - theta3 (nome τ) ^ 2) ^ 5) 6 := by
      have h1 : OnePoint.IsBoundedAt c (fun τ : ℍ => theta3 (nome τ) ^ 2 - C_th τ ^ 2) 1 :=
        isBoundedAt_sub_of_isCusp_SL2Z hc hB2 hC2
      have h2 : OnePoint.IsBoundedAt c (fun τ : ℍ => 5 * C_th τ ^ 2 - theta3 (nome τ) ^ 2) 1 :=
        isBoundedAt_sub_of_isCusp_SL2Z hc (isBoundedAt_const_mul_of_isCusp_SL2Z hc 5 hC2) hB2
      have h2_5 : OnePoint.IsBoundedAt c (fun τ : ℍ => (5 * C_th τ ^ 2 - theta3 (nome τ) ^ 2) ^ 5) 5 := by
        have h := isBoundedAt_pow_of_isCusp_SL2Z hc h2 5
        rw [show ((5 : ℕ) : ℤ) * 1 = 5 by norm_num] at h; exact h
      have h := isBoundedAt_mul_of_isCusp_SL2Z hc h1 h2_5
      rw [show (1 : ℤ) + 5 = 6 by norm_num] at h; exact h
    have hFE : OnePoint.IsBoundedAt c F_E 6 := isBoundedAt_sub_of_isCusp_SL2Z hc ht1 ht2
    have hFE2 := isBoundedAt_pow_of_isCusp_SL2Z hc hFE 2
    rw [show ((2 : ℕ) : ℤ) * 6 = 12 by norm_num] at hFE2
    exact hFE2

/-! #### Truncated q-series arithmetic mod O(q^10) for F_E = O(exp(-10 pi im(tau))) -/

def eval10 (a : Fin 10 → ℤ) (q : ℂ) : ℂ :=
  ∑ i : Fin 10, (a i : ℂ) * q ^ (i : ℕ)

def tsub10 (a b : Fin 10 → ℤ) : Fin 10 → ℤ := fun k => a k - b k
def tscale10 (c : ℤ) (a : Fin 10 → ℤ) : Fin 10 → ℤ := fun k => c * a k
def tmul10 (a b : Fin 10 → ℤ) : Fin 10 → ℤ := fun k =>
  ∑ i : Fin 10, if h : (i : ℕ) ≤ (k : ℕ) then a i * b ⟨(k : ℕ) - (i : ℕ), by omega⟩ else 0

def tB10 : Fin 10 → ℤ := ![1, 2, 0, 0, 2, 0, 0, 0, 0, 2]
def tB410 : Fin 10 → ℤ := ![1, -2, 0, 0, 2, 0, 0, 0, 0, -2]
def tC10 : Fin 10 → ℤ := ![1, 0, 0, 0, 0, 2, 0, 0, 0, 0]

def tB2_10 : Fin 10 → ℤ := tmul10 tB10 tB10
def tB4_2_10 : Fin 10 → ℤ := tmul10 tB410 tB410
def tC2_10 : Fin 10 → ℤ := tmul10 tC10 tC10
def tB_4_10 : Fin 10 → ℤ := tmul10 tB2_10 tB2_10
def tB4_4_10 : Fin 10 → ℤ := tmul10 tB4_2_10 tB4_2_10
def tB2_4_10 : Fin 10 → ℤ := tsub10 tB_4_10 tB4_4_10
def tD10 : Fin 10 → ℤ := tsub10 (tscale10 5 tC2_10) tB2_10
def tD2_10 : Fin 10 → ℤ := tmul10 tD10 tD10
def tD4_10 : Fin 10 → ℤ := tmul10 tD2_10 tD2_10
def tD5_10 : Fin 10 → ℤ := tmul10 tD4_10 tD10
def tLHS10 : Fin 10 → ℤ :=
  tscale10 256 (tmul10 (tmul10 tB2_10 tC2_10) (tmul10 tB2_4_10 tB4_4_10))
def tRHS10 : Fin 10 → ℤ := tmul10 (tsub10 tB2_10 tC2_10) tD5_10
def tFE10 : Fin 10 → ℤ := tsub10 tLHS10 tRHS10

lemma tFE10_eq_zero : ∀ k : Fin 10, tFE10 k = 0 := by decide

lemma eval10_tsub (a b : Fin 10 → ℤ) (q : ℂ) :
    eval10 (tsub10 a b) q = eval10 a q - eval10 b q := by
  simp only [eval10, tsub10, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

lemma eval10_tscale (c : ℤ) (a : Fin 10 → ℤ) (q : ℂ) :
    eval10 (tscale10 c a) q = (c : ℂ) * eval10 a q := by
  simp only [eval10, tscale10, Int.cast_mul, mul_assoc, Finset.mul_sum]

lemma eval10_isBounded (a : Fin 10 → ℤ) :
    IsBoundedAtImInfty (fun τ : ℍ => eval10 a (nome τ)) := by
  refine Asymptotics.IsBigO.of_bound (∑ i : Fin 10, |(a i : ℝ)|) (Eventually.of_forall fun τ => ?_)
  simp only [Pi.one_apply, norm_one, mul_one, eval10]
  calc
    ‖∑ i : Fin 10, (a i : ℂ) * nome τ ^ (i : ℕ)‖
        ≤ ∑ i : Fin 10, ‖(a i : ℂ) * nome τ ^ (i : ℕ)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 10, |(a i : ℝ)| := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, norm_pow, norm_nome_eq, Complex.norm_intCast]
          have hτim : 0 < τ.im := τ.2
          have hle1 : Real.exp (-Real.pi * τ.im) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
          have hpow : Real.exp (-Real.pi * τ.im) ^ (i : ℕ) ≤ 1 :=
            pow_le_one₀ (Real.exp_pos _).le hle1
          calc
            |(a i : ℝ)| * Real.exp (-Real.pi * τ.im) ^ (i : ℕ)
                ≤ |(a i : ℝ)| * 1 := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
            _ = |(a i : ℝ)| := mul_one _

lemma eval10_tmul_isBigO (a b : Fin 10 → ℤ) :
    (fun τ : ℍ => eval10 a (nome τ) * eval10 b (nome τ) - eval10 (tmul10 a b) (nome τ)) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(10 * Real.pi) * τ.im)) := by
  have hdiff : ∀ q : ℂ, eval10 a q * eval10 b q - eval10 (tmul10 a b) q =
      ∑ p ∈ Finset.univ.filter (fun p : Fin 10 × Fin 10 => 10 ≤ (p.1 : ℕ) + (p.2 : ℕ)),
        (a p.1 : ℂ) * (b p.2 : ℂ) * q ^ ((p.1 : ℕ) + (p.2 : ℕ)) := by
    intro q
    have hprod : eval10 a q * eval10 b q =
        ∑ p : Fin 10 × Fin 10, (a p.1 : ℂ) * (b p.2 : ℂ) * q ^ ((p.1 : ℕ) + (p.2 : ℕ)) := by
      unfold eval10
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [pow_add]; ring
    have hlt : eval10 (tmul10 a b) q =
        ∑ p ∈ Finset.univ.filter (fun p : Fin 10 × Fin 10 => (p.1 : ℕ) + (p.2 : ℕ) < 10),
          (a p.1 : ℂ) * (b p.2 : ℂ) * q ^ ((p.1 : ℕ) + (p.2 : ℕ)) := by
      unfold eval10 tmul10
      simp only [Int.cast_sum, Finset.sum_mul]
      rw [← Finset.sum_product', Finset.univ_product_univ]
      let s1 := Finset.univ.filter (fun p : Fin 10 × Fin 10 => (p.2 : ℕ) ≤ (p.1 : ℕ))
      have h1 : (∑ p : Fin 10 × Fin 10,
          ((if h : (p.2 : ℕ) ≤ (p.1 : ℕ) then a p.2 * b ⟨(p.1 : ℕ) - (p.2 : ℕ), by omega⟩ else 0 : ℤ) : ℂ) *
            q ^ (p.1 : ℕ)) =
          ∑ p ∈ s1, (a p.2 : ℂ) * (b ⟨(p.1 : ℕ) - (p.2 : ℕ), by omega⟩ : ℂ) * q ^ (p.1 : ℕ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> simp
      rw [h1]
      refine Finset.sum_nbij (fun p => (p.2, ⟨(p.1 : ℕ) - (p.2 : ℕ), by omega⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        omega
      · intro p1 hp1 p2 hp2 heq
        simp only [s1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have hfst : p1.2 = p2.2 := congrArg Prod.fst heq
        have hsnd : (p1.1 : ℕ) - (p1.2 : ℕ) = (p2.1 : ℕ) - (p2.2 : ℕ) :=
          congrArg (fun x : Fin 10 × Fin 10 => (x.2 : ℕ)) heq
        apply Prod.ext
        · apply Fin.ext; rw [hfst] at hsnd; omega
        · exact hfst
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        refine ⟨(⟨(r.1 : ℕ) + (r.2 : ℕ), hr⟩, r.1), ?_, ?_⟩
        · simp only [s1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · apply Prod.ext
          · rfl
          · apply Fin.ext; dsimp; omega
      · intro p hp
        simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        congr 2; dsimp; omega
    have hpart : (∑ p : Fin 10 × Fin 10, (a p.1 : ℂ) * (b p.2 : ℂ) * q ^ ((p.1 : ℕ) + (p.2 : ℕ))) =
        (∑ p ∈ Finset.univ.filter (fun p : Fin 10 × Fin 10 => (p.1 : ℕ) + (p.2 : ℕ) < 10),
          (a p.1 : ℂ) * (b p.2 : ℂ) * q ^ ((p.1 : ℕ) + (p.2 : ℕ))) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin 10 × Fin 10 => 10 ≤ (p.1 : ℕ) + (p.2 : ℕ)),
          (a p.1 : ℂ) * (b p.2 : ℂ) * q ^ ((p.1 : ℕ) + (p.2 : ℕ))) := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 10 × Fin 10))
        (fun p : Fin 10 × Fin 10 => (p.1 : ℕ) + (p.2 : ℕ) < 10)
        (fun p => (a p.1 : ℂ) * (b p.2 : ℂ) * q ^ ((p.1 : ℕ) + (p.2 : ℕ)))
      rw [← h]
      congr 2
    rw [hprod, hlt, hpart, add_sub_cancel_left]
  refine Asymptotics.IsBigO.of_bound
    (∑ p ∈ Finset.univ.filter (fun p : Fin 10 × Fin 10 => 10 ≤ (p.1 : ℕ) + (p.2 : ℕ)),
      |(a p.1 : ℝ)| * |(b p.2 : ℝ)|)
    (Eventually.of_forall fun τ => ?_)
  rw [hdiff (nome τ), Real.norm_of_nonneg (Real.exp_pos _).le, Finset.sum_mul]
  calc
    ‖∑ p ∈ Finset.univ.filter (fun p : Fin 10 × Fin 10 => 10 ≤ (p.1 : ℕ) + (p.2 : ℕ)),
        (a p.1 : ℂ) * (b p.2 : ℂ) * nome τ ^ ((p.1 : ℕ) + (p.2 : ℕ))‖
        ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin 10 × Fin 10 => 10 ≤ (p.1 : ℕ) + (p.2 : ℕ)),
            ‖(a p.1 : ℂ) * (b p.2 : ℂ) * nome τ ^ ((p.1 : ℕ) + (p.2 : ℕ))‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin 10 × Fin 10 => 10 ≤ (p.1 : ℕ) + (p.2 : ℕ)),
            |(a p.1 : ℝ)| * |(b p.2 : ℝ)| * Real.exp (-(10 * Real.pi) * τ.im) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [norm_mul, norm_mul, norm_pow, norm_nome_eq, Complex.norm_intCast, Complex.norm_intCast,
            ← Real.exp_nat_mul]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hτim : 0 < τ.im := τ.2
          have hge : (10 : ℝ) ≤ ((p.1 : ℕ) + (p.2 : ℕ) : ℕ) := by exact_mod_cast hp
          nlinarith [mul_pos Real.pi_pos hτim]

lemma isBigO_sub_mul_of_eval10 {f g : ℍ → ℂ} {a b : Fin 10 → ℤ}
    (hf : (fun τ : ℍ => f τ - eval10 a (nome τ)) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(10 * Real.pi) * τ.im)))
    (hg : (fun τ : ℍ => g τ - eval10 b (nome τ)) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(10 * Real.pi) * τ.im)))
    (hfb : IsBoundedAtImInfty f) :
    (fun τ : ℍ => f τ * g τ - eval10 (tmul10 a b) (nome τ)) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(10 * Real.pi) * τ.im)) := by
  have hdecomp : (fun τ : ℍ => f τ * g τ - eval10 (tmul10 a b) (nome τ)) =
      fun τ => f τ * (g τ - eval10 b (nome τ)) +
        (f τ - eval10 a (nome τ)) * eval10 b (nome τ) +
        (eval10 a (nome τ) * eval10 b (nome τ) - eval10 (tmul10 a b) (nome τ)) := by
    ext τ; ring
  rw [hdecomp]
  exact ((isBigO_bounded_mul hfb hg).add (isBigO_mul_bounded hf (eval10_isBounded b))).add
    (eval10_tmul_isBigO a b)

lemma theta_even_tail_isBigO (s : ℂ) (hs : ‖s‖ = 1) (N : ℕ) (hN : 1 ≤ N) (k : ℕ) (hk : 1 ≤ k) :
    (fun τ : ℍ =>
      (∑' m : ℤ, s ^ m.natAbs * nome τ ^ (k * m.natAbs ^ 2)) -
        (1 + 2 * ∑ m ∈ Finset.range (N - 1), s ^ (m + 1) * nome τ ^ (k * (m + 1) ^ 2))) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(k * (N ^ 2 : ℕ) * Real.pi) * τ.im)) := by
  refine Asymptotics.IsBigO.of_bound (2 / (1 - Real.exp (-Real.pi)))
    (eventually_atImInfty_of_forall 1 fun τ hτ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  let f : ℕ → ℂ := fun m => s ^ m * nome τ ^ (k * m ^ 2)
  let fZ : ℤ → ℂ := fun m => s ^ m.natAbs * nome τ ^ (k * m.natAbs ^ 2)
  have hτim : 0 < τ.im := τ.2
  have hnorm_f : ∀ m : ℕ, ‖f m‖ = Real.exp (-(k * (m ^ 2 : ℕ) : ℝ) * Real.pi * τ.im) := fun m => by
    dsimp only [f]
    rw [norm_mul, norm_pow, norm_pow, hs, one_pow, one_mul, norm_nome_eq, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hsum_Z_norm : Summable fun m : ℤ => ‖fZ m‖ := by
    refine (summable_norm_theta3_term τ).of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    have h1 : ‖fZ m‖ = Real.exp (-(k * (m.natAbs ^ 2 : ℕ) : ℝ) * Real.pi * τ.im) := by
      simpa [fZ, f] using hnorm_f m.natAbs
    have h2 : ‖Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ))‖ =
        Real.exp (-((m.natAbs ^ 2 : ℕ) : ℝ) * Real.pi * τ.im) := by
      rw [Complex.norm_exp]
      congr 1
      have hre : (Real.pi * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ)).re =
          -Real.pi * (m : ℝ) ^ 2 * τ.im := by
        have : Real.pi * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ) =
            (((Real.pi * (m : ℝ) ^ 2 : ℝ) : ℂ) * ((τ : ℂ) * Complex.I)) := by push_cast; ring
        rw [this, Complex.re_ofReal_mul, Complex.mul_I_re]
        change Real.pi * (m : ℝ) ^ 2 * -τ.im = -Real.pi * (m : ℝ) ^ 2 * τ.im; ring
      rw [hre]
      have habs : ((m.natAbs ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by simp
      rw [habs]; ring
    rw [h1, h2]
    apply Real.exp_le_exp.mpr
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hmsq : (0 : ℝ) ≤ ((m.natAbs ^ 2 : ℕ) : ℝ) := by positivity
    have h1le : ((m.natAbs ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) * ((m.natAbs ^ 2 : ℕ) : ℝ) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right h1le (mul_pos Real.pi_pos hτim).le
    linarith
  have hsum_Z : Summable fZ := hsum_Z_norm.of_norm
  have hsplit_int : (∑' m : ℤ, fZ m) = 1 + 2 * ∑' m : ℕ, f (m + 1) := by
    let e : Option (Bool × ℕ) ≃ ℤ :=
      { toFun := fun o =>
          match o with
          | none => 0
          | some (false, m) => (m + 1 : ℕ)
          | some (true, m) => -((m + 1 : ℕ) : ℤ)
        invFun := fun z =>
          if z = 0 then none
          else if 0 < z then some (false, (z - 1).toNat)
          else some (true, (-z - 1).toNat)
        left_inv := fun o => by
          rcases o with _ | ⟨b, m⟩
          · rfl
          · cases b
            · dsimp; split_ifs <;> first | omega | (congr 2; omega)
            · dsimp; split_ifs <;> first | omega | (congr 2; omega)
        right_inv := fun z => by
          dsimp
          by_cases h0 : z = 0
          · rw [if_pos h0]; exact h0.symm
          · rw [if_neg h0]
            by_cases hp : 0 < z
            · rw [if_pos hp]; dsimp; omega
            · rw [if_neg hp]; dsimp; omega }
    rw [← e.tsum_eq]
    have hse : Summable (fZ ∘ e) := hsum_Z.comp_injective e.injective
    change ∑' c : Option (Bool × ℕ), (fZ ∘ e) c = _
    rw [hse.tsum_eq_add_tsum_ite none]
    have hnone : (fZ ∘ e) none = 1 := by simp [fZ, e]
    rw [hnone]
    let e2 : Bool × ℕ ≃ {x : Option (Bool × ℕ) // x ≠ none} :=
      { toFun := fun p => ⟨some p, Option.some_ne_none p⟩
        invFun := fun x => Option.get x.1 (Option.isSome_iff_ne_none.mpr x.2)
        left_inv := fun _ => rfl
        right_inv := fun ⟨x, hx⟩ => by cases x with | none => exact absurd rfl hx | some p => rfl }
    have hsub_eq : (∑' x : Option (Bool × ℕ), if x = none then 0 else (fZ ∘ e) x) =
        ∑' x : {x : Option (Bool × ℕ) // x ≠ none}, (fZ ∘ e) x.1 := by
      have := tsum_subtype_eq_of_support_subset
        (f := fun x : Option (Bool × ℕ) => if x = none then 0 else (fZ ∘ e) x)
        (s := {x : Option (Bool × ℕ) | x ≠ none}) (fun x hx => by
          simp only [Function.mem_support, ne_eq] at hx
          intro h; rw [h, if_pos rfl] at hx; exact hx rfl)
      rw [← this]
      refine tsum_congr fun x => by rw [if_neg x.2]
    rw [hsub_eq, ← e2.tsum_eq]
    have hse2 : Summable (fun p : Bool × ℕ => (fZ ∘ e) (some p)) :=
      hse.comp_injective (fun a b h => Option.some.inj h)
    change 1 + ∑' p : Bool × ℕ, (fZ ∘ e) (some p) = _
    rw [Summable.tsum_prod' hse2 (fun b => hse2.comp_injective (Prod.mk_right_injective b)),
      tsum_bool]
    have hfalse : (∑' m : ℕ, (fZ ∘ e) (some (false, m))) = ∑' m : ℕ, f (m + 1) := by
      refine tsum_congr fun m => by
        have he1 : e (some (false, m)) = ((m + 1 : ℕ) : ℤ) := rfl
        dsimp only [Function.comp_apply, fZ, f]
        rw [he1, Int.natAbs_natCast]
    have htrue : (∑' m : ℕ, (fZ ∘ e) (some (true, m))) = ∑' m : ℕ, f (m + 1) := by
      refine tsum_congr fun m => by
        have he2 : e (some (true, m)) = -((m + 1 : ℕ) : ℤ) := rfl
        dsimp only [Function.comp_apply, fZ, f]
        rw [he2, Int.natAbs_neg, Int.natAbs_natCast]
    rw [hfalse, htrue]; ring
  have hsum_pos : Summable (fun m : ℕ => f (m + 1)) :=
    (hsum_Z.comp_injective (fun a b (h : ((a + 1 : ℕ) : ℤ) = (b + 1 : ℕ)) => by omega)).congr
      (fun m => by
        have hm1 : ((m : ℤ) + 1).natAbs = m + 1 := by omega
        simp [fZ, f, hm1])
  have htail := hsum_pos.sum_add_tsum_nat_add (N - 1)
  have hsub : (∑' m : ℤ, fZ m) - (1 + 2 * ∑ m ∈ Finset.range (N - 1), f (m + 1)) =
      2 * ∑' m : ℕ, f (m + N) := by
    rw [hsplit_int, ← htail]
    have heq : (∑' m : ℕ, f (m + (N - 1) + 1)) = ∑' m : ℕ, f (m + N) := by
      refine tsum_congr fun m => by congr 1; omega
    rw [heq]; ring
  change ‖(∑' m : ℤ, fZ m) - (1 + 2 * ∑ m ∈ Finset.range (N - 1), f (m + 1))‖ ≤ _
  rw [hsub, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hlt : Real.exp (-Real.pi * τ.im) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hgeom : Summable fun m : ℕ =>
      Real.exp (-(k * (N ^ 2 : ℕ) * Real.pi) * τ.im) * Real.exp (-Real.pi * τ.im) ^ m :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left _
  have hbound : ∀ m : ℕ, ‖f (m + N)‖ ≤
      Real.exp (-(k * (N ^ 2 : ℕ) * Real.pi) * τ.im) * Real.exp (-Real.pi * τ.im) ^ m := by
    intro m
    rw [hnorm_f, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hineqN : k * N ^ 2 + m ≤ k * (m + N) ^ 2 := by
      have hm_le : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
      have hkm : m ≤ k * m ^ 2 := le_trans hm_le (Nat.le_mul_of_pos_left _ (by omega))
      have hexp : k * (m + N) ^ 2 = k * N ^ 2 + 2 * k * m * N + k * m ^ 2 := by ring
      omega
    have hineq : (k : ℝ) * ((N : ℝ) ^ 2) + (m : ℝ) ≤ (k : ℝ) * (((m + N : ℕ) : ℝ) ^ 2) := by
      exact_mod_cast hineqN
    have hmul : ((k : ℝ) * (N : ℝ) ^ 2 + (m : ℝ)) * Real.pi * τ.im ≤
        (k : ℝ) * (((m + N : ℕ) : ℝ) ^ 2) * Real.pi * τ.im := by
      have h1 := mul_le_mul_of_nonneg_right hineq Real.pi_pos.le
      exact mul_le_mul_of_nonneg_right h1 τ.2.le
    push_cast at hmul ⊢
    linarith
  have htsum_le : ‖∑' m : ℕ, f (m + N)‖ ≤
      Real.exp (-(k * (N ^ 2 : ℕ) * Real.pi) * τ.im) / (1 - Real.exp (-Real.pi * τ.im)) := by
    calc
      ‖∑' m : ℕ, f (m + N)‖
          ≤ ∑' m : ℕ, ‖f (m + N)‖ :=
            norm_tsum_le_tsum_norm (hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hbound)
      _ ≤ ∑' m : ℕ, Real.exp (-(k * (N ^ 2 : ℕ) * Real.pi) * τ.im) *
              Real.exp (-Real.pi * τ.im) ^ m :=
            Summable.tsum_le_tsum hbound (hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hbound) hgeom
      _ = Real.exp (-(k * (N ^ 2 : ℕ) * Real.pi) * τ.im) / (1 - Real.exp (-Real.pi * τ.im)) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt, div_eq_mul_inv]
  have hexp_le : Real.exp (-Real.pi * τ.im) ≤ Real.exp (-Real.pi) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hexp_lt : Real.exp (-Real.pi) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hden_pos : 0 < 1 - Real.exp (-Real.pi) := by linarith
  have hden_le : 1 - Real.exp (-Real.pi) ≤ 1 - Real.exp (-Real.pi * τ.im) := by linarith
  calc
    2 * ‖∑' m : ℕ, f (m + N)‖
        ≤ 2 * (Real.exp (-(k * (N ^ 2 : ℕ) * Real.pi) * τ.im) / (1 - Real.exp (-Real.pi * τ.im))) :=
          mul_le_mul_of_nonneg_left htsum_le (by norm_num)
    _ ≤ 2 * (Real.exp (-(k * (N ^ 2 : ℕ) * Real.pi) * τ.im) / (1 - Real.exp (-Real.pi))) := by
          gcongr
    _ = 2 / (1 - Real.exp (-Real.pi)) * Real.exp (-(k * (N ^ 2 : ℕ) * Real.pi) * τ.im) := by ring

lemma F_E_isBigO_exp :
    F_E =O[atImInfty] (fun τ : ℍ => Real.exp (-(10 * Real.pi) * τ.im)) := by
  have hB_tr : (fun τ : ℍ => theta3 (nome τ) - eval10 tB10 (nome τ)) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(10 * Real.pi) * τ.im)) := by
    have h := theta_even_tail_isBigO 1 (by simp) 4 (by omega) 1 (by omega)
    have heq : (fun τ : ℍ => theta3 (nome τ) - eval10 tB10 (nome τ)) =
        fun τ : ℍ => (∑' m : ℤ, (1 : ℂ) ^ m.natAbs * nome τ ^ (1 * m.natAbs ^ 2)) -
          (1 + 2 * ∑ m ∈ Finset.range (4 - 1), (1 : ℂ) ^ (m + 1) * nome τ ^ (1 * (m + 1) ^ 2)) := by
      ext τ
      have h1 : theta3 (nome τ) = ∑' m : ℤ, (1 : ℂ) ^ m.natAbs * nome τ ^ (1 * m.natAbs ^ 2) := by
        unfold theta3; refine tsum_congr fun m => by simp
      have h2 : eval10 tB10 (nome τ) =
          1 + 2 * ∑ m ∈ Finset.range (4 - 1), (1 : ℂ) ^ (m + 1) * nome τ ^ (1 * (m + 1) ^ 2) := by
        simp [eval10, tB10, Fin.sum_univ_succ, Finset.sum_range_succ]; ring
      rw [h1, h2]
    rw [heq]
    exact isBigO_exp_weaken h (by push_cast; linarith [Real.pi_pos])
  have hB4_tr : (fun τ : ℍ => theta4 (nome τ) - eval10 tB410 (nome τ)) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(10 * Real.pi) * τ.im)) := by
    have h := theta_even_tail_isBigO (-1) (by simp) 4 (by omega) 1 (by omega)
    have heq : (fun τ : ℍ => theta4 (nome τ) - eval10 tB410 (nome τ)) =
        fun τ : ℍ => (∑' m : ℤ, (-1 : ℂ) ^ m.natAbs * nome τ ^ (1 * m.natAbs ^ 2)) -
          (1 + 2 * ∑ m ∈ Finset.range (4 - 1), (-1 : ℂ) ^ (m + 1) * nome τ ^ (1 * (m + 1) ^ 2)) := by
      ext τ
      have h1 : theta4 (nome τ) = ∑' m : ℤ, (-1 : ℂ) ^ m.natAbs * nome τ ^ (1 * m.natAbs ^ 2) := by
        unfold theta4
        refine tsum_congr fun m => ?_
        have hsign : (-1 : ℂ) ^ m = (-1 : ℂ) ^ m.natAbs := by
          rcases Int.natAbs_eq m with hm | hm
          · conv_lhs => rw [hm]
            rw [zpow_natCast]
          · conv_lhs => rw [hm]
            rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
        rw [hsign, one_mul]
      have h2 : eval10 tB410 (nome τ) =
          1 + 2 * ∑ m ∈ Finset.range (4 - 1), (-1 : ℂ) ^ (m + 1) * nome τ ^ (1 * (m + 1) ^ 2) := by
        simp [eval10, tB410, Fin.sum_univ_succ, Finset.sum_range_succ]; ring
      rw [h1, h2]
    rw [heq]
    exact isBigO_exp_weaken h (by push_cast; linarith [Real.pi_pos])
  have hC_tr : (fun τ : ℍ => C_th τ - eval10 tC10 (nome τ)) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(10 * Real.pi) * τ.im)) := by
    have h := theta_even_tail_isBigO 1 (by simp) 2 (by omega) 5 (by omega)
    have heq : (fun τ : ℍ => C_th τ - eval10 tC10 (nome τ)) =
        fun τ : ℍ => (∑' m : ℤ, (1 : ℂ) ^ m.natAbs * nome τ ^ (5 * m.natAbs ^ 2)) -
          (1 + 2 * ∑ m ∈ Finset.range (2 - 1), (1 : ℂ) ^ (m + 1) * nome τ ^ (5 * (m + 1) ^ 2)) := by
      ext τ
      have h1 : C_th τ = ∑' m : ℤ, (1 : ℂ) ^ m.natAbs * nome τ ^ (5 * m.natAbs ^ 2) := by
        unfold C_th theta3; refine tsum_congr fun m => by rw [one_pow, one_mul, pow_mul]
      have h2 : eval10 tC10 (nome τ) =
          1 + 2 * ∑ m ∈ Finset.range (2 - 1), (1 : ℂ) ^ (m + 1) * nome τ ^ (5 * (m + 1) ^ 2) := by
        simp [eval10, tC10, Fin.sum_univ_succ]
      rw [h1, h2]
    rw [heq]
    exact isBigO_exp_weaken h (by push_cast; linarith [Real.pi_pos])
  have hB_b : IsBoundedAtImInfty (fun τ : ℍ => theta3 (nome τ)) := isBoundedAtImInfty_theta3
  have hB4_b : IsBoundedAtImInfty (fun τ : ℍ => theta4 (nome τ)) := isBoundedAtImInfty_theta4
  have hC_b : IsBoundedAtImInfty C_th := by
    have hsum : C_th = fun τ => (C_th τ - eval10 tC10 (nome τ)) + eval10 tC10 (nome τ) := by ext τ; ring
    rw [hsum]
    exact (isBigO_exp_to_bounded (by linarith [Real.pi_pos]) hC_tr).add (eval10_isBounded tC10)
  have hB2_tr : (fun τ : ℍ => theta3 (nome τ) ^ 2 - eval10 tB2_10 (nome τ)) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(10 * Real.pi) * τ.im)) := by
    rw [tB2_10]; simpa only [sq] using isBigO_sub_mul_of_eval10 hB_tr hB_tr hB_b
  have hB4_2_tr : (fun τ : ℍ => theta4 (nome τ) ^ 2 - eval10 tB4_2_10 (nome τ)) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(10 * Real.pi) * τ.im)) := by
    rw [tB4_2_10]; simpa only [sq] using isBigO_sub_mul_of_eval10 hB4_tr hB4_tr hB4_b
  have hC2_tr : (fun τ : ℍ => C_th τ ^ 2 - eval10 tC2_10 (nome τ)) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(10 * Real.pi) * τ.im)) := by
    rw [tC2_10]; simpa only [sq] using isBigO_sub_mul_of_eval10 hC_tr hC_tr hC_b
  have hB_4_tr : (fun τ : ℍ => theta3 (nome τ) ^ 4 - eval10 tB_4_10 (nome τ)) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(10 * Real.pi) * τ.im)) := by
    rw [tB_4_10]
    simpa only [show ∀ z : ℂ, z ^ 4 = z ^ 2 * z ^ 2 from fun z => by ring] using
      isBigO_sub_mul_of_eval10 hB2_tr hB2_tr (isBoundedAtImInfty_pow hB_b 2)
  have hB4_4_tr : (fun τ : ℍ => theta4 (nome τ) ^ 4 - eval10 tB4_4_10 (nome τ)) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(10 * Real.pi) * τ.im)) := by
    rw [tB4_4_10]
    simpa only [show ∀ z : ℂ, z ^ 4 = z ^ 2 * z ^ 2 from fun z => by ring] using
      isBigO_sub_mul_of_eval10 hB4_2_tr hB4_2_tr (isBoundedAtImInfty_pow hB4_b 2)
  have hB2_4_tr : (fun τ : ℍ => theta2 τ ^ 4 - eval10 tB2_4_10 (nome τ)) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(10 * Real.pi) * τ.im)) := by
    have h : (fun τ : ℍ => theta2 τ ^ 4 - eval10 tB2_4_10 (nome τ)) =
        fun τ => (theta3 (nome τ) ^ 4 - eval10 tB_4_10 (nome τ)) -
          (theta4 (nome τ) ^ 4 - eval10 tB4_4_10 (nome τ)) := by
      ext τ; rw [tB2_4_10, eval10_tsub]
      have hjac := jacobi_identity τ
      linear_combination hjac
    rw [h]; exact hB_4_tr.sub hB4_4_tr
  have hD_tr : (fun τ : ℍ => (5 * C_th τ ^ 2 - theta3 (nome τ) ^ 2) - eval10 tD10 (nome τ)) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(10 * Real.pi) * τ.im)) := by
    have h : (fun τ : ℍ => (5 * C_th τ ^ 2 - theta3 (nome τ) ^ 2) - eval10 tD10 (nome τ)) =
        fun τ => (5 : ℂ) * (C_th τ ^ 2 - eval10 tC2_10 (nome τ)) -
          (theta3 (nome τ) ^ 2 - eval10 tB2_10 (nome τ)) := by
      ext τ; rw [tD10, eval10_tsub, eval10_tscale]; push_cast; ring
    rw [h]; exact (hC2_tr.const_mul_left 5).sub hB2_tr
  have hD_b : IsBoundedAtImInfty (fun τ : ℍ => 5 * C_th τ ^ 2 - theta3 (nome τ) ^ 2) :=
    ((isBoundedAtImInfty_pow hC_b 2).const_mul_left 5).sub (isBoundedAtImInfty_pow hB_b 2)
  have hD2_tr : (fun τ : ℍ => (5 * C_th τ ^ 2 - theta3 (nome τ) ^ 2) ^ 2 - eval10 tD2_10 (nome τ)) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(10 * Real.pi) * τ.im)) := by
    rw [tD2_10]; simpa only [sq] using isBigO_sub_mul_of_eval10 hD_tr hD_tr hD_b
  have hD4_tr : (fun τ : ℍ => (5 * C_th τ ^ 2 - theta3 (nome τ) ^ 2) ^ 4 - eval10 tD4_10 (nome τ)) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(10 * Real.pi) * τ.im)) := by
    rw [tD4_10]
    simpa only [show ∀ z : ℂ, z ^ 4 = z ^ 2 * z ^ 2 from fun z => by ring] using
      isBigO_sub_mul_of_eval10 hD2_tr hD2_tr (isBoundedAtImInfty_pow hD_b 2)
  have hD5_tr : (fun τ : ℍ => (5 * C_th τ ^ 2 - theta3 (nome τ) ^ 2) ^ 5 - eval10 tD5_10 (nome τ)) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(10 * Real.pi) * τ.im)) := by
    rw [tD5_10]
    simpa only [show ∀ z : ℂ, z ^ 5 = z ^ 4 * z from fun z => by ring] using
      isBigO_sub_mul_of_eval10 hD4_tr hD_tr (isBoundedAtImInfty_pow hD_b 4)
  have hBC_tr := isBigO_sub_mul_of_eval10 hB2_tr hC2_tr (isBoundedAtImInfty_pow hB_b 2)
  have h24_tr := isBigO_sub_mul_of_eval10 hB2_4_tr hB4_4_tr
    (isBoundedAtImInfty_pow isZeroAtImInfty_theta2.isBoundedAtImInfty 4)
  have hprod_tr := isBigO_sub_mul_of_eval10 hBC_tr h24_tr
    ((isBoundedAtImInfty_pow hB_b 2).mul (isBoundedAtImInfty_pow hC_b 2))
  have hLHS_tr : (fun τ : ℍ =>
      256 * theta3 (nome τ) ^ 2 * C_th τ ^ 2 * theta2 τ ^ 4 * theta4 (nome τ) ^ 4 -
        eval10 tLHS10 (nome τ)) =O[atImInfty] (fun τ : ℍ => Real.exp (-(10 * Real.pi) * τ.im)) := by
    have h : (fun τ : ℍ =>
        256 * theta3 (nome τ) ^ 2 * C_th τ ^ 2 * theta2 τ ^ 4 * theta4 (nome τ) ^ 4 -
          eval10 tLHS10 (nome τ)) =
        fun τ => (256 : ℂ) * ((theta3 (nome τ) ^ 2 * C_th τ ^ 2) * (theta2 τ ^ 4 * theta4 (nome τ) ^ 4) -
          eval10 (tmul10 (tmul10 tB2_10 tC2_10) (tmul10 tB2_4_10 tB4_4_10)) (nome τ)) := by
      ext τ; rw [tLHS10, eval10_tscale]; push_cast; ring
    rw [h]; exact hprod_tr.const_mul_left 256
  have hBmC_tr : (fun τ : ℍ => (theta3 (nome τ) ^ 2 - C_th τ ^ 2) - eval10 (tsub10 tB2_10 tC2_10) (nome τ)) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-(10 * Real.pi) * τ.im)) := by
    have h : (fun τ : ℍ => (theta3 (nome τ) ^ 2 - C_th τ ^ 2) - eval10 (tsub10 tB2_10 tC2_10) (nome τ)) =
        fun τ => (theta3 (nome τ) ^ 2 - eval10 tB2_10 (nome τ)) - (C_th τ ^ 2 - eval10 tC2_10 (nome τ)) := by
      ext τ; rw [eval10_tsub]; ring
    rw [h]; exact hB2_tr.sub hC2_tr
  have hRHS_tr := isBigO_sub_mul_of_eval10 hBmC_tr hD5_tr
    ((isBoundedAtImInfty_pow hB_b 2).sub (isBoundedAtImInfty_pow hC_b 2))
  have hFE_eq : F_E = fun τ =>
      (256 * theta3 (nome τ) ^ 2 * C_th τ ^ 2 * theta2 τ ^ 4 * theta4 (nome τ) ^ 4 -
        eval10 tLHS10 (nome τ)) -
      ((theta3 (nome τ) ^ 2 - C_th τ ^ 2) * (5 * C_th τ ^ 2 - theta3 (nome τ) ^ 2) ^ 5 -
        eval10 tRHS10 (nome τ)) := by
    ext τ
    have h0 : eval10 tFE10 (nome τ) = 0 := by
      unfold eval10
      exact Finset.sum_eq_zero fun i _ => by rw [tFE10_eq_zero i]; simp
    rw [tFE10, eval10_tsub] at h0
    unfold F_E
    linear_combination h0
  rw [hFE_eq]
  exact hLHS_tr.sub hRHS_tr

/-- Identity E (degree-5 modular equation): 256 B^2 C^2 B_2^4 B_4^4 = (B^2 - C^2) (5 C^2 - B^2)^5. -/
theorem identity_E (τ : ℍ) :
    256 * theta3 (nome τ) ^ 2 * C_th τ ^ 2 * theta2 τ ^ 4 * theta4 (nome τ) ^ 4 =
      (theta3 (nome τ) ^ 2 - C_th τ ^ 2) * (5 * C_th τ ^ 2 - theta3 (nome τ) ^ 2) ^ 5 := by
  have hdecay : (fun w : ℍ => F_E_pow2 w) =O[atImInfty]
      (fun w : ℍ => Real.exp (-Real.pi * (20 : ℕ) * w.im)) := by
    have h2 := isBigO_exp_pow 2 F_E_isBigO_exp
    refine h2.trans_eventuallyEq (Eventually.of_forall fun w => ?_)
    dsimp only; congr 1; push_cast; ring
  have hzero : F_E_pow2 τ = 0 :=
    modularForm_eq_zero_of_isBigO_exp T_not_mem_G5 G5_card_quotient_le
      (by norm_num : (12 * 18) / 12 < 20) F_E_pow2 hdecay τ
  have hFE0 : F_E τ = 0 := pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp hzero
  exact sub_eq_zero.mp hFE0

/-! ### Section 6: Polynomial reduction, Parts 1-4, and final assembly -/

/-- Five-variable Newton identity expressing 120 * prod (T - r_i) in terms of power sums p_1..p_5. -/
lemma newton_five (T r0 r1 r2 r3 r4 : ℂ) :
    let p1 := r0 + r1 + r2 + r3 + r4
    let p2 := r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2
    let p3 := r0 ^ 3 + r1 ^ 3 + r2 ^ 3 + r3 ^ 3 + r4 ^ 3
    let p4 := r0 ^ 4 + r1 ^ 4 + r2 ^ 4 + r3 ^ 4 + r4 ^ 4
    let p5 := r0 ^ 5 + r1 ^ 5 + r2 ^ 5 + r3 ^ 5 + r4 ^ 5
    120 * ((T - r0) * (T - r1) * (T - r2) * (T - r3) * (T - r4)) =
      120 * T ^ 5 -
      120 * p1 * T ^ 4 +
      60 * (p1 ^ 2 - p2) * T ^ 3 -
      20 * (p1 ^ 3 - 3 * p1 * p2 + 2 * p3) * T ^ 2 +
      5 * (p1 ^ 4 - 6 * p1 ^ 2 * p2 + 3 * p2 ^ 2 + 8 * p1 * p3 - 6 * p4) * T -
      (p1 ^ 5 - 10 * p1 ^ 3 * p2 + 15 * p1 * p2 ^ 2 + 20 * p1 ^ 2 * p3 - 20 * p2 * p3 -
        30 * p1 * p4 + 24 * p5) := by
  ring

lemma pow_mod_five_two (c1 c2 c3 c4 w : ℂ) (hw5 : w ^ 5 = 1) :
    (c1 * w + c2 * w ^ 2 + c3 * w ^ 3 + c4 * w ^ 4) ^ 2 =
      (2 * c2 * c3 + 2 * c1 * c4) +
      (c3 ^ 2 + 2 * c2 * c4) * w +
      (2 * c3 * c4 + c1 ^ 2) * w ^ 2 +
      (c4 ^ 2 + 2 * c1 * c2) * w ^ 3 +
      (c2 ^ 2 + 2 * c1 * c3) * w ^ 4 := by
  have hw6 : w ^ 6 = w := by linear_combination w * hw5
  have hw7 : w ^ 7 = w ^ 2 := by linear_combination w ^ 2 * hw5
  have hw8 : w ^ 8 = w ^ 3 := by linear_combination w ^ 3 * hw5
  have hexp : (c1 * w + c2 * w ^ 2 + c3 * w ^ 3 + c4 * w ^ 4) ^ 2 =
      c1 ^ 2 * w ^ 2 + 2 * c1 * c2 * w ^ 3 + (c2 ^ 2 + 2 * c1 * c3) * w ^ 4 +
      (2 * c1 * c4 + 2 * c2 * c3) * w ^ 5 + (c3 ^ 2 + 2 * c2 * c4) * w ^ 6 +
      2 * c3 * c4 * w ^ 7 + c4 ^ 2 * w ^ 8 := by ring
  rw [hexp, hw5, hw6, hw7, hw8]; ring

lemma pow_mod_five_three (c1 c2 c3 c4 w : ℂ) (hw5 : w ^ 5 = 1) :
    (c1 * w + c2 * w ^ 2 + c3 * w ^ 3 + c4 * w ^ 4) ^ 3 =
      (3 * c3 ^ 2 * c4 + 3 * c2 * c4 ^ 2 + 3 * c1 * c2 ^ 2 + 3 * c1 ^ 2 * c3) +
      (3 * c3 * c4 ^ 2 + c2 ^ 3 + 6 * c1 * c2 * c3 + 3 * c1 ^ 2 * c4) * w +
      (c4 ^ 3 + 3 * c2 ^ 2 * c3 + 3 * c1 * c3 ^ 2 + 6 * c1 * c2 * c4) * w ^ 2 +
      (3 * c2 * c3 ^ 2 + 3 * c2 ^ 2 * c4 + 6 * c1 * c3 * c4 + c1 ^ 3) * w ^ 3 +
      (c3 ^ 3 + 6 * c2 * c3 * c4 + 3 * c1 * c4 ^ 2 + 3 * c1 ^ 2 * c2) * w ^ 4 := by
  have h2 := pow_mod_five_two c1 c2 c3 c4 w hw5
  conv_lhs => rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, h2]
  have hw6 : w ^ 6 = w := by linear_combination w * hw5
  have hw7 : w ^ 7 = w ^ 2 := by linear_combination w ^ 2 * hw5
  have hw8 : w ^ 8 = w ^ 3 := by linear_combination w ^ 3 * hw5
  set a0 := 2 * c2 * c3 + 2 * c1 * c4
  set a1 := c3 ^ 2 + 2 * c2 * c4
  set a2 := 2 * c3 * c4 + c1 ^ 2
  set a3 := c4 ^ 2 + 2 * c1 * c2
  set a4 := c2 ^ 2 + 2 * c1 * c3
  have hexp : (a0 + a1 * w + a2 * w ^ 2 + a3 * w ^ 3 + a4 * w ^ 4) *
      (c1 * w + c2 * w ^ 2 + c3 * w ^ 3 + c4 * w ^ 4) =
      (a0 * c1) * w + (a0 * c2 + a1 * c1) * w ^ 2 + (a0 * c3 + a1 * c2 + a2 * c1) * w ^ 3 +
      (a0 * c4 + a1 * c3 + a2 * c2 + a3 * c1) * w ^ 4 +
      (a1 * c4 + a2 * c3 + a3 * c2 + a4 * c1) * w ^ 5 +
      (a2 * c4 + a3 * c3 + a4 * c2) * w ^ 6 +
      (a3 * c4 + a4 * c3) * w ^ 7 + (a4 * c4) * w ^ 8 := by ring
  rw [hexp, hw5, hw6, hw7, hw8]
  dsimp only [a0, a1, a2, a3, a4]
  ring

lemma pow_mod_five_four (c1 c2 c3 c4 w : ℂ) (hw5 : w ^ 5 = 1) :
    (c1 * w + c2 * w ^ 2 + c3 * w ^ 3 + c4 * w ^ 4) ^ 4 =
      (4 * c3 * c4 ^ 3 + 6 * c2 ^ 2 * c3 ^ 2 + 4 * c2 ^ 3 * c4 + 4 * c1 * c3 ^ 3 +
        24 * c1 * c2 * c3 * c4 + 6 * c1 ^ 2 * c4 ^ 2 + 4 * c1 ^ 3 * c2) +
      (c4 ^ 4 + 4 * c2 * c3 ^ 3 + 12 * c2 ^ 2 * c3 * c4 + 12 * c1 * c3 ^ 2 * c4 +
        12 * c1 * c2 * c4 ^ 2 + 6 * c1 ^ 2 * c2 ^ 2 + 4 * c1 ^ 3 * c3) * w +
      (c3 ^ 4 + 12 * c2 * c3 ^ 2 * c4 + 6 * c2 ^ 2 * c4 ^ 2 + 12 * c1 * c3 * c4 ^ 2 +
        4 * c1 * c2 ^ 3 + 12 * c1 ^ 2 * c2 * c3 + 4 * c1 ^ 3 * c4) * w ^ 2 +
      (4 * c3 ^ 3 * c4 + 12 * c2 * c3 * c4 ^ 2 + c2 ^ 4 + 4 * c1 * c4 ^ 3 +
        12 * c1 * c2 ^ 2 * c3 + 6 * c1 ^ 2 * c3 ^ 2 + 12 * c1 ^ 2 * c2 * c4) * w ^ 3 +
      (6 * c3 ^ 2 * c4 ^ 2 + 4 * c2 * c4 ^ 3 + 4 * c2 ^ 3 * c3 + 12 * c1 * c2 * c3 ^ 2 +
        12 * c1 * c2 ^ 2 * c4 + 12 * c1 ^ 2 * c3 * c4 + c1 ^ 4) * w ^ 4 := by
  have h2 := pow_mod_five_two c1 c2 c3 c4 w hw5
  conv_lhs => rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]
  have hw6 : w ^ 6 = w := by linear_combination w * hw5
  have hw7 : w ^ 7 = w ^ 2 := by linear_combination w ^ 2 * hw5
  have hw8 : w ^ 8 = w ^ 3 := by linear_combination w ^ 3 * hw5
  set a0 := 2 * c2 * c3 + 2 * c1 * c4
  set a1 := c3 ^ 2 + 2 * c2 * c4
  set a2 := 2 * c3 * c4 + c1 ^ 2
  set a3 := c4 ^ 2 + 2 * c1 * c2
  set a4 := c2 ^ 2 + 2 * c1 * c3
  have hexp : (a0 + a1 * w + a2 * w ^ 2 + a3 * w ^ 3 + a4 * w ^ 4) ^ 2 =
      a0 ^ 2 + 2 * a0 * a1 * w + (2 * a0 * a2 + a1 ^ 2) * w ^ 2 +
      (2 * a0 * a3 + 2 * a1 * a2) * w ^ 3 + (2 * a0 * a4 + 2 * a1 * a3 + a2 ^ 2) * w ^ 4 +
      (2 * a1 * a4 + 2 * a2 * a3) * w ^ 5 + (2 * a2 * a4 + a3 ^ 2) * w ^ 6 +
      2 * a3 * a4 * w ^ 7 + a4 ^ 2 * w ^ 8 := by ring
  rw [hexp, hw5, hw6, hw7, hw8]
  dsimp only [a0, a1, a2, a3, a4]
  ring

lemma pow_mod_five_five (c1 c2 c3 c4 w : ℂ) (hw5 : w ^ 5 = 1) :
    (c1 * w + c2 * w ^ 2 + c3 * w ^ 3 + c4 * w ^ 4) ^ 5 =
      (c4 ^ 5 + c3 ^ 5 + 20 * c2 * c3 ^ 3 * c4 + 30 * c2 ^ 2 * c3 * c4 ^ 2 + c2 ^ 5 +
        30 * c1 * c3 ^ 2 * c4 ^ 2 + 20 * c1 * c2 * c4 ^ 3 + 20 * c1 * c2 ^ 3 * c3 +
        30 * c1 ^ 2 * c2 * c3 ^ 2 + 30 * c1 ^ 2 * c2 ^ 2 * c4 + 20 * c1 ^ 3 * c3 * c4 + c1 ^ 5) +
      (5 * c3 ^ 4 * c4 + 30 * c2 * c3 ^ 2 * c4 ^ 2 + 10 * c2 ^ 2 * c4 ^ 3 + 5 * c2 ^ 4 * c3 +
        20 * c1 * c3 * c4 ^ 3 + 30 * c1 * c2 ^ 2 * c3 ^ 2 + 20 * c1 * c2 ^ 3 * c4 +
        10 * c1 ^ 2 * c3 ^ 3 + 60 * c1 ^ 2 * c2 * c3 * c4 + 10 * c1 ^ 3 * c4 ^ 2 + 5 * c1 ^ 4 * c2) * w +
      (10 * c3 ^ 3 * c4 ^ 2 + 20 * c2 * c3 * c4 ^ 3 + 10 * c2 ^ 3 * c3 ^ 2 + 5 * c2 ^ 4 * c4 +
        5 * c1 * c4 ^ 4 + 20 * c1 * c2 * c3 ^ 3 + 60 * c1 * c2 ^ 2 * c3 * c4 +
        30 * c1 ^ 2 * c3 ^ 2 * c4 + 30 * c1 ^ 2 * c2 * c4 ^ 2 + 10 * c1 ^ 3 * c2 ^ 2 + 5 * c1 ^ 4 * c3) * w ^ 2 +
      (10 * c3 ^ 2 * c4 ^ 3 + 5 * c2 * c4 ^ 4 + 10 * c2 ^ 2 * c3 ^ 3 + 20 * c2 ^ 3 * c3 * c4 +
        5 * c1 * c3 ^ 4 + 60 * c1 * c2 * c3 ^ 2 * c4 + 30 * c1 * c2 ^ 2 * c4 ^ 2 +
        30 * c1 ^ 2 * c3 * c4 ^ 2 + 10 * c1 ^ 2 * c2 ^ 3 + 20 * c1 ^ 3 * c2 * c3 + 5 * c1 ^ 4 * c4) * w ^ 3 +
      (5 * c3 * c4 ^ 4 + 5 * c2 * c3 ^ 4 + 30 * c2 ^ 2 * c3 ^ 2 * c4 + 10 * c2 ^ 3 * c4 ^ 2 +
        20 * c1 * c3 ^ 3 * c4 + 60 * c1 * c2 * c3 * c4 ^ 2 + 5 * c1 * c2 ^ 4 +
        10 * c1 ^ 2 * c4 ^ 3 + 30 * c1 ^ 2 * c2 ^ 2 * c3 + 10 * c1 ^ 3 * c3 ^ 2 + 20 * c1 ^ 3 * c2 * c4) * w ^ 4 := by
  have h4 := pow_mod_five_four c1 c2 c3 c4 w hw5
  rw [show (5 : ℕ) = 4 + 1 by rfl, pow_succ, h4]
  have hw6 : w ^ 6 = w := by linear_combination w * hw5
  have hw7 : w ^ 7 = w ^ 2 := by linear_combination w ^ 2 * hw5
  have hw8 : w ^ 8 = w ^ 3 := by linear_combination w ^ 3 * hw5
  set a0 := 4 * c3 * c4 ^ 3 + 6 * c2 ^ 2 * c3 ^ 2 + 4 * c2 ^ 3 * c4 + 4 * c1 * c3 ^ 3 +
    24 * c1 * c2 * c3 * c4 + 6 * c1 ^ 2 * c4 ^ 2 + 4 * c1 ^ 3 * c2
  set a1 := c4 ^ 4 + 4 * c2 * c3 ^ 3 + 12 * c2 ^ 2 * c3 * c4 + 12 * c1 * c3 ^ 2 * c4 +
    12 * c1 * c2 * c4 ^ 2 + 6 * c1 ^ 2 * c2 ^ 2 + 4 * c1 ^ 3 * c3
  set a2 := c3 ^ 4 + 12 * c2 * c3 ^ 2 * c4 + 6 * c2 ^ 2 * c4 ^ 2 + 12 * c1 * c3 * c4 ^ 2 +
    4 * c1 * c2 ^ 3 + 12 * c1 ^ 2 * c2 * c3 + 4 * c1 ^ 3 * c4
  set a3 := 4 * c3 ^ 3 * c4 + 12 * c2 * c3 * c4 ^ 2 + c2 ^ 4 + 4 * c1 * c4 ^ 3 +
    12 * c1 * c2 ^ 2 * c3 + 6 * c1 ^ 2 * c3 ^ 2 + 12 * c1 ^ 2 * c2 * c4
  set a4 := 6 * c3 ^ 2 * c4 ^ 2 + 4 * c2 * c4 ^ 3 + 4 * c2 ^ 3 * c3 + 12 * c1 * c2 * c3 ^ 2 +
    12 * c1 * c2 ^ 2 * c4 + 12 * c1 ^ 2 * c3 * c4 + c1 ^ 4
  have hexp : (a0 + a1 * w + a2 * w ^ 2 + a3 * w ^ 3 + a4 * w ^ 4) *
      (c1 * w + c2 * w ^ 2 + c3 * w ^ 3 + c4 * w ^ 4) =
      (a0 * c1) * w + (a0 * c2 + a1 * c1) * w ^ 2 + (a0 * c3 + a1 * c2 + a2 * c1) * w ^ 3 +
      (a0 * c4 + a1 * c3 + a2 * c2 + a3 * c1) * w ^ 4 +
      (a1 * c4 + a2 * c3 + a3 * c2 + a4 * c1) * w ^ 5 +
      (a2 * c4 + a3 * c3 + a4 * c2) * w ^ 6 +
      (a3 * c4 + a4 * c3) * w ^ 7 + (a4 * c4) * w ^ 8 := by ring
  rw [hexp, hw5, hw6, hw7, hw8]
  dsimp only [a0, a1, a2, a3, a4]
  ring

/-- Universal 26-term Vieta expansion for 5 roots c1*z^n + c2*z^(2n) + c3*z^(3n) + c4*z^(4n). -/
lemma vieta_five (T c1 c2 c3 c4 : ℂ) :
    ∏ n : Fin 5, (T - (c1 * zeta5 ^ (n : ℕ) + c2 * zeta5 ^ (2 * (n : ℕ)) +
        c3 * zeta5 ^ (3 * (n : ℕ)) + c4 * zeta5 ^ (4 * (n : ℕ)))) =
      T ^ 5 +
      (-5 * c2 * c3 - 5 * c1 * c4) * T ^ 3 +
      (-5 * c3 ^ 2 * c4 - 5 * c2 * c4 ^ 2 - 5 * c1 * c2 ^ 2 - 5 * c1 ^ 2 * c3) * T ^ 2 +
      (-5 * c3 * c4 ^ 3 + 5 * c2 ^ 2 * c3 ^ 2 - 5 * c2 ^ 3 * c4 - 5 * c1 * c3 ^ 3 -
        5 * c1 * c2 * c3 * c4 + 5 * c1 ^ 2 * c4 ^ 2 - 5 * c1 ^ 3 * c2) * T +
      (-c4 ^ 5 - c3 ^ 5 + 5 * c2 * c3 ^ 3 * c4 - 5 * c2 ^ 2 * c3 * c4 ^ 2 - c2 ^ 5 -
        5 * c1 * c3 ^ 2 * c4 ^ 2 + 5 * c1 * c2 * c4 ^ 3 + 5 * c1 * c2 ^ 3 * c3 -
        5 * c1 ^ 2 * c2 * c3 ^ 2 - 5 * c1 ^ 2 * c2 ^ 2 * c4 + 5 * c1 ^ 3 * c3 * c4 - c1 ^ 5) := by
  let r : Fin 5 → ℂ := fun n =>
    c1 * (zeta5 ^ (n : ℕ)) + c2 * (zeta5 ^ (n : ℕ)) ^ 2 +
      c3 * (zeta5 ^ (n : ℕ)) ^ 3 + c4 * (zeta5 ^ (n : ℕ)) ^ 4
  have hr_eq : ∀ n : Fin 5,
      c1 * zeta5 ^ (n : ℕ) + c2 * zeta5 ^ (2 * (n : ℕ)) +
        c3 * zeta5 ^ (3 * (n : ℕ)) + c4 * zeta5 ^ (4 * (n : ℕ)) = r n := fun n => by
    simp only [r, ← pow_mul, mul_comm]
  simp_rw [hr_eq]
  have hsum_zero : ∀ (a0 a1 a2 a3 a4 : ℂ),
      (∑ n : Fin 5, (a0 + a1 * (zeta5 ^ (n : ℕ)) + a2 * (zeta5 ^ (n : ℕ)) ^ 2 +
        a3 * (zeta5 ^ (n : ℕ)) ^ 3 + a4 * (zeta5 ^ (n : ℕ)) ^ 4)) = 5 * a0 := by
    intro a0 a1 a2 a3 a4
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hs1 : ∑ n : Fin 5, zeta5 ^ (n : ℕ) = 0 := by
      simpa [pow_one] using zeta5_pow_sum_eq_zero 1 (by omega) (by omega)
    rw [hs1, zeta5_pow_sum_eq_zero 2 (by omega) (by omega),
      zeta5_pow_sum_eq_zero 3 (by omega) (by omega),
      zeta5_pow_sum_eq_zero 4 (by omega) (by omega)]
    ring
  have hw5 : ∀ n : Fin 5, (zeta5 ^ (n : ℕ)) ^ 5 = 1 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul, zeta5_pow_five, one_pow]
  have hp1 : ∑ n : Fin 5, r n = 0 := by
    simpa [r] using hsum_zero 0 c1 c2 c3 c4
  have hp2 : ∑ n : Fin 5, r n ^ 2 = 5 * (2 * c2 * c3 + 2 * c1 * c4) := by
    simp_rw [r, fun n : Fin 5 => pow_mod_five_two c1 c2 c3 c4 (zeta5 ^ (n : ℕ)) (hw5 n)]
    exact hsum_zero _ _ _ _ _
  have hp3 : ∑ n : Fin 5, r n ^ 3 =
      5 * (3 * c3 ^ 2 * c4 + 3 * c2 * c4 ^ 2 + 3 * c1 * c2 ^ 2 + 3 * c1 ^ 2 * c3) := by
    simp_rw [r, fun n : Fin 5 => pow_mod_five_three c1 c2 c3 c4 (zeta5 ^ (n : ℕ)) (hw5 n)]
    exact hsum_zero _ _ _ _ _
  have hp4 : ∑ n : Fin 5, r n ^ 4 =
      5 * (4 * c3 * c4 ^ 3 + 6 * c2 ^ 2 * c3 ^ 2 + 4 * c2 ^ 3 * c4 + 4 * c1 * c3 ^ 3 +
        24 * c1 * c2 * c3 * c4 + 6 * c1 ^ 2 * c4 ^ 2 + 4 * c1 ^ 3 * c2) := by
    simp_rw [r, fun n : Fin 5 => pow_mod_five_four c1 c2 c3 c4 (zeta5 ^ (n : ℕ)) (hw5 n)]
    exact hsum_zero _ _ _ _ _
  have hp5 : ∑ n : Fin 5, r n ^ 5 =
      5 * (c4 ^ 5 + c3 ^ 5 + 20 * c2 * c3 ^ 3 * c4 + 30 * c2 ^ 2 * c3 * c4 ^ 2 + c2 ^ 5 +
        30 * c1 * c3 ^ 2 * c4 ^ 2 + 20 * c1 * c2 * c4 ^ 3 + 20 * c1 * c2 ^ 3 * c3 +
        30 * c1 ^ 2 * c2 * c3 ^ 2 + 30 * c1 ^ 2 * c2 ^ 2 * c4 + 20 * c1 ^ 3 * c3 * c4 + c1 ^ 5) := by
    simp_rw [r, fun n : Fin 5 => pow_mod_five_five c1 c2 c3 c4 (zeta5 ^ (n : ℕ)) (hw5 n)]
    exact hsum_zero _ _ _ _ _
  rw [Fin.sum_univ_five] at hp1 hp2 hp3 hp4 hp5
  have hnewt := newton_five T (r 0) (r 1) (r 2) (r 3) (r 4)
  dsimp only at hnewt
  rw [hp1, hp2, hp3, hp4, hp5] at hnewt
  rw [Fin.prod_univ_five]
  linear_combination hnewt / 120

/-- Universal product formula for prod_{n=0}^4 (a0 + a1*z_n + a2*z_n^2) with z_n = zeta^n*x + zeta^(4n)*y. -/
lemma quad_prod_five (a0 a1 a2 x y : ℂ) :
    let s := x * y
    let t := x ^ 5 + y ^ 5
    ∏ n : Fin 5, (a0 + a1 * (zeta5 ^ (n : ℕ) * x + zeta5 ^ (4 * (n : ℕ)) * y) +
        a2 * (zeta5 ^ (n : ℕ) * x + zeta5 ^ (4 * (n : ℕ)) * y) ^ 2) =
      a2 ^ 5 * t ^ 2 + 5 * a1 * a2 ^ 4 * s ^ 2 * t - 5 * a1 ^ 3 * a2 ^ 2 * s * t + a1 ^ 5 * t +
      25 * a0 * a2 ^ 4 * s ^ 4 + 15 * a0 * a1 * a2 ^ 3 * s * t - 25 * a0 * a1 ^ 2 * a2 ^ 2 * s ^ 3 -
      5 * a0 * a1 ^ 3 * a2 * t + 5 * a0 * a1 ^ 4 * s ^ 2 + 50 * a0 ^ 2 * a2 ^ 3 * s ^ 3 +
      5 * a0 ^ 2 * a1 * a2 ^ 2 * t - 20 * a0 ^ 2 * a1 ^ 2 * a2 * s ^ 2 +
      35 * a0 ^ 3 * a2 ^ 2 * s ^ 2 - 5 * a0 ^ 3 * a1 ^ 2 * s + 10 * a0 ^ 4 * a2 * s + a0 ^ 5 := by
  have hfac : ∀ n : Fin 5,
      a0 + a1 * (zeta5 ^ (n : ℕ) * x + zeta5 ^ (4 * (n : ℕ)) * y) +
        a2 * (zeta5 ^ (n : ℕ) * x + zeta5 ^ (4 * (n : ℕ)) * y) ^ 2 =
      -(-(a0 + 2 * a2 * (x * y)) -
        ((a1 * x) * zeta5 ^ (n : ℕ) + (a2 * x ^ 2) * zeta5 ^ (2 * (n : ℕ)) +
          (a2 * y ^ 2) * zeta5 ^ (3 * (n : ℕ)) + (a1 * y) * zeta5 ^ (4 * (n : ℕ)))) := by
    intro n
    have hw5 : (zeta5 ^ (n : ℕ)) ^ 5 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, zeta5_pow_five, one_pow]
    have h2n : zeta5 ^ (2 * (n : ℕ)) = (zeta5 ^ (n : ℕ)) ^ 2 := by rw [← pow_mul, mul_comm]
    have h3n : zeta5 ^ (3 * (n : ℕ)) = (zeta5 ^ (n : ℕ)) ^ 3 := by rw [← pow_mul, mul_comm]
    have h4n : zeta5 ^ (4 * (n : ℕ)) = (zeta5 ^ (n : ℕ)) ^ 4 := by rw [← pow_mul, mul_comm]
    have hw8 : (zeta5 ^ (n : ℕ)) ^ 8 = (zeta5 ^ (n : ℕ)) ^ 3 := by
      linear_combination (zeta5 ^ (n : ℕ)) ^ 3 * hw5
    rw [h2n, h3n, h4n]
    linear_combination 2 * a2 * x * y * hw5 + a2 * y ^ 2 * hw8
  simp_rw [hfac]
  rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin,
    vieta_five (-(a0 + 2 * a2 * (x * y))) (a1 * x) (a2 * x ^ 2) (a2 * y ^ 2) (a1 * y)]
  ring

lemma prod_D1_eq (x y s : ℂ) (hs : x * y = s) (ht : x ^ 5 + y ^ 5 = s - s ^ 2 + 2 * s ^ 3) :
    ∏ n : Fin 5, (1 + 2 * (zeta5 ^ (n : ℕ) * x + zeta5 ^ (4 * (n : ℕ)) * y) +
        2 * (zeta5 ^ (n : ℕ) * x + zeta5 ^ (4 * (n : ℕ)) * y) ^ 2 - 8 * s) =
      (1 - 22 * s - 4 * s ^ 2) ^ 2 * (1 - 4 * s + 8 * s ^ 2) := by
  have h := quad_prod_five (1 - 8 * s) 2 2 x y
  dsimp only at h
  rw [hs, ht] at h
  have hcongr : ∀ n : Fin 5,
      1 + 2 * (zeta5 ^ (n : ℕ) * x + zeta5 ^ (4 * (n : ℕ)) * y) +
        2 * (zeta5 ^ (n : ℕ) * x + zeta5 ^ (4 * (n : ℕ)) * y) ^ 2 - 8 * s =
      (1 - 8 * s) + 2 * (zeta5 ^ (n : ℕ) * x + zeta5 ^ (4 * (n : ℕ)) * y) +
        2 * (zeta5 ^ (n : ℕ) * x + zeta5 ^ (4 * (n : ℕ)) * y) ^ 2 := fun _ => by ring
  simp_rw [hcongr]
  rw [h]; ring

lemma prod_D2_eq (x y s : ℂ) (hs : x * y = s) (ht : x ^ 5 + y ^ 5 = s - s ^ 2 + 2 * s ^ 3) :
    ∏ n : Fin 5,
      (let z := zeta5 ^ (n : ℕ) * x + zeta5 ^ (4 * (n : ℕ)) * y
       let d1 := 1 + 2 * z + 2 * z ^ 2 - 8 * s
       10 * (z - 2 * s) ^ 2 - 6 * (z - 2 * s) * d1 + d1 ^ 2) =
      (1 + 4 * s ^ 2) ^ 2 * (1 - 22 * s - 4 * s ^ 2) ^ 2 * (1 - 4 * s + 8 * s ^ 2) ^ 2 := by
  have hfac : ∀ n : Fin 5,
      (let z := zeta5 ^ (n : ℕ) * x + zeta5 ^ (4 * (n : ℕ)) * y
       let d1 := 1 + 2 * z + 2 * z ^ 2 - 8 * s
       10 * (z - 2 * s) ^ 2 - 6 * (z - 2 * s) * d1 + d1 ^ 2) =
      ((1 - 2 * s + 2 * Complex.I * s) + (-1 - Complex.I) * (zeta5 ^ (n : ℕ) * x + zeta5 ^ (4 * (n : ℕ)) * y) +
        2 * (zeta5 ^ (n : ℕ) * x + zeta5 ^ (4 * (n : ℕ)) * y) ^ 2) *
      ((1 - 2 * s - 2 * Complex.I * s) + (-1 + Complex.I) * (zeta5 ^ (n : ℕ) * x + zeta5 ^ (4 * (n : ℕ)) * y) +
        2 * (zeta5 ^ (n : ℕ) * x + zeta5 ^ (4 * (n : ℕ)) * y) ^ 2) := fun n => by
    dsimp only
    linear_combination
      ((zeta5 ^ (n : ℕ) * x + zeta5 ^ (4 * (n : ℕ)) * y - 2 * s) ^ 2) * Complex.I_sq
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib]
  have hp := quad_prod_five (1 - 2 * s + 2 * Complex.I * s) (-1 - Complex.I) 2 x y
  have hm := quad_prod_five (1 - 2 * s - 2 * Complex.I * s) (-1 + Complex.I) 2 x y
  dsimp only at hp hm
  rw [hs, ht] at hp hm
  rw [hp, hm]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * hI2
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * hI2
  have hI5 : Complex.I ^ 5 = Complex.I := by linear_combination Complex.I * hI4
  have hp_simp :
      2 ^ 5 * (s - s ^ 2 + 2 * s ^ 3) ^ 2 + 5 * (-1 - Complex.I) * 2 ^ 4 * s ^ 2 * (s - s ^ 2 + 2 * s ^ 3) -
      5 * (-1 - Complex.I) ^ 3 * 2 ^ 2 * s * (s - s ^ 2 + 2 * s ^ 3) + (-1 - Complex.I) ^ 5 * (s - s ^ 2 + 2 * s ^ 3) +
      25 * (1 - 2 * s + 2 * Complex.I * s) * 2 ^ 4 * s ^ 4 +
      15 * (1 - 2 * s + 2 * Complex.I * s) * (-1 - Complex.I) * 2 ^ 3 * s * (s - s ^ 2 + 2 * s ^ 3) -
      25 * (1 - 2 * s + 2 * Complex.I * s) * (-1 - Complex.I) ^ 2 * 2 ^ 2 * s ^ 3 -
      5 * (1 - 2 * s + 2 * Complex.I * s) * (-1 - Complex.I) ^ 3 * 2 * (s - s ^ 2 + 2 * s ^ 3) +
      5 * (1 - 2 * s + 2 * Complex.I * s) * (-1 - Complex.I) ^ 4 * s ^ 2 +
      50 * (1 - 2 * s + 2 * Complex.I * s) ^ 2 * 2 ^ 3 * s ^ 3 +
      5 * (1 - 2 * s + 2 * Complex.I * s) ^ 2 * (-1 - Complex.I) * 2 ^ 2 * (s - s ^ 2 + 2 * s ^ 3) -
      20 * (1 - 2 * s + 2 * Complex.I * s) ^ 2 * (-1 - Complex.I) ^ 2 * 2 * s ^ 2 +
      35 * (1 - 2 * s + 2 * Complex.I * s) ^ 3 * 2 ^ 2 * s ^ 2 -
      5 * (1 - 2 * s + 2 * Complex.I * s) ^ 3 * (-1 - Complex.I) ^ 2 * s +
      10 * (1 - 2 * s + 2 * Complex.I * s) ^ 4 * 2 * s + (1 - 2 * s + 2 * Complex.I * s) ^ 5 =
      (1 + 2 * Complex.I * s) ^ 2 * (1 - 22 * s - 4 * s ^ 2) * (1 - 4 * s + 8 * s ^ 2) := by
    ring_nf
    rw [hI5, hI4, hI3, hI2]
    ring
  have hm_simp :
      2 ^ 5 * (s - s ^ 2 + 2 * s ^ 3) ^ 2 + 5 * (-1 + Complex.I) * 2 ^ 4 * s ^ 2 * (s - s ^ 2 + 2 * s ^ 3) -
      5 * (-1 + Complex.I) ^ 3 * 2 ^ 2 * s * (s - s ^ 2 + 2 * s ^ 3) + (-1 + Complex.I) ^ 5 * (s - s ^ 2 + 2 * s ^ 3) +
      25 * (1 - 2 * s - 2 * Complex.I * s) * 2 ^ 4 * s ^ 4 +
      15 * (1 - 2 * s - 2 * Complex.I * s) * (-1 + Complex.I) * 2 ^ 3 * s * (s - s ^ 2 + 2 * s ^ 3) -
      25 * (1 - 2 * s - 2 * Complex.I * s) * (-1 + Complex.I) ^ 2 * 2 ^ 2 * s ^ 3 -
      5 * (1 - 2 * s - 2 * Complex.I * s) * (-1 + Complex.I) ^ 3 * 2 * (s - s ^ 2 + 2 * s ^ 3) +
      5 * (1 - 2 * s - 2 * Complex.I * s) * (-1 + Complex.I) ^ 4 * s ^ 2 +
      50 * (1 - 2 * s - 2 * Complex.I * s) ^ 2 * 2 ^ 3 * s ^ 3 +
      5 * (1 - 2 * s - 2 * Complex.I * s) ^ 2 * (-1 + Complex.I) * 2 ^ 2 * (s - s ^ 2 + 2 * s ^ 3) -
      20 * (1 - 2 * s - 2 * Complex.I * s) ^ 2 * (-1 + Complex.I) ^ 2 * 2 * s ^ 2 +
      35 * (1 - 2 * s - 2 * Complex.I * s) ^ 3 * 2 ^ 2 * s ^ 2 -
      5 * (1 - 2 * s - 2 * Complex.I * s) ^ 3 * (-1 + Complex.I) ^ 2 * s +
      10 * (1 - 2 * s - 2 * Complex.I * s) ^ 4 * 2 * s + (1 - 2 * s - 2 * Complex.I * s) ^ 5 =
      (1 - 2 * Complex.I * s) ^ 2 * (1 - 22 * s - 4 * s ^ 2) * (1 - 4 * s + 8 * s ^ 2) := by
    ring_nf
    rw [hI5, hI4, hI3, hI2]
    ring
  rw [hp_simp, hm_simp]
  have hprodI : (1 + 2 * Complex.I * s) * (1 - 2 * Complex.I * s) = 1 + 4 * s ^ 2 := by
    linear_combination -4 * s ^ 2 * hI2
  calc
    (1 + 2 * Complex.I * s) ^ 2 * (1 - 22 * s - 4 * s ^ 2) * (1 - 4 * s + 8 * s ^ 2) *
        ((1 - 2 * Complex.I * s) ^ 2 * (1 - 22 * s - 4 * s ^ 2) * (1 - 4 * s + 8 * s ^ 2))
        = ((1 + 2 * Complex.I * s) * (1 - 2 * Complex.I * s)) ^ 2 *
            (1 - 22 * s - 4 * s ^ 2) ^ 2 * (1 - 4 * s + 8 * s ^ 2) ^ 2 := by ring
    _ = (1 + 4 * s ^ 2) ^ 2 * (1 - 22 * s - 4 * s ^ 2) ^ 2 * (1 - 4 * s + 8 * s ^ 2) ^ 2 := by
          rw [hprodI]

/-- Key algebraic reduction: D * bringRat(u) = Q(z, s) modulo P(z) = 0. -/
lemma bringRat_poly_reduction (z s : ℂ) (hP : z ^ 5 - 5 * s * z ^ 3 + 5 * s ^ 2 * z - (s - s ^ 2 + 2 * s ^ 3) = 0) :
    let D1 := 1 + 2 * z + 2 * z ^ 2 - 8 * s
    let nu := z - 2 * s
    let num_r := 5 * nu ^ 3 - 5 * nu ^ 2 * D1 + nu * D1 ^ 2
    let D2 := 10 * nu ^ 2 - 6 * nu * D1 + D1 ^ 2
    let D := (1 + 4 * s ^ 2) * (1 - 22 * s - 4 * s ^ 2)
    let Q := (2 * s + 4 * s ^ 2 - 16 * s ^ 3) + (1 + 6 * s + 4 * s ^ 2 - 16 * s ^ 3) * z +
      (-1 + 4 * s + 32 * s ^ 2) * z ^ 2 + (-1 - 2 * s + 8 * s ^ 2) * z ^ 3 + (-2 - 8 * s) * z ^ 4
    D * num_r = Q * D1 * D2 := by
  dsimp only
  linear_combination
    ((4 - 72 * s + 208 * s ^ 2 + 224 * s ^ 3 - 64 * s ^ 4) +
     (20 - 48 * s - 448 * s ^ 2 + 256 * s ^ 3) * z +
     (8 + 24 * s + 16 * s ^ 2 + 192 * s ^ 3) * z ^ 2 +
     (24 + 16 * s - 320 * s ^ 2) * z ^ 3 +
     (8 + 16 * s - 64 * s ^ 2) * z ^ 4 +
     (16 + 64 * s) * z ^ 5) * hP

lemma Q_fourier_eq (x y s w : ℂ) (hs : x * y = s) (hw5 : w ^ 5 = 1) :
    let z := w * x + w ^ 4 * y
    (2 * s + 4 * s ^ 2 - 16 * s ^ 3) + (1 + 6 * s + 4 * s ^ 2 - 16 * s ^ 3) * z +
      (-1 + 4 * s + 32 * s ^ 2) * z ^ 2 + (-1 - 2 * s + 8 * s ^ 2) * z ^ 3 + (-2 - 8 * s) * z ^ 4 =
    (1 + 4 * s) * (x * (1 - s + 2 * s ^ 2) - 2 * y ^ 4) * w +
    (-(1 + 4 * s) * (x ^ 2 + (1 - 2 * s) * y ^ 3)) * w ^ 2 +
    (-(1 + 4 * s) * (y ^ 2 + (1 - 2 * s) * x ^ 3)) * w ^ 3 +
    (1 + 4 * s) * (y * (1 - s + 2 * s ^ 2) - 2 * x ^ 4) * w ^ 4 := by
  subst hs
  have hw6 : w ^ 6 = w := by linear_combination w * hw5
  have hw7 : w ^ 7 = w ^ 2 := by linear_combination w ^ 2 * hw5
  have hw8 : w ^ 8 = w ^ 3 := by linear_combination w ^ 3 * hw5
  have hw9 : w ^ 9 = w ^ 4 := by linear_combination w ^ 4 * hw5
  have hw10 : w ^ 10 = 1 := by linear_combination (w ^ 5 + 1) * hw5
  have hw12 : w ^ 12 = w ^ 2 := by linear_combination w ^ 2 * hw10
  have hw13 : w ^ 13 = w ^ 3 := by linear_combination w ^ 3 * hw10
  have hw16 : w ^ 16 = w := by linear_combination (w ^ 11 + w ^ 6 + w) * hw5
  dsimp only
  ring_nf
  rw [hw16, hw13, hw12, hw10, hw9, hw8, hw7, hw6, hw5]
  ring

/-- Product over n in Fin 5 of (T - Q(z_n, s)). -/
lemma prod_Q_eq (T x y s : ℂ) (hs : x * y = s) (ht : x ^ 5 + y ^ 5 = s - s ^ 2 + 2 * s ^ 3) :
    ∏ n : Fin 5,
      (let z := zeta5 ^ (n : ℕ) * x + zeta5 ^ (4 * (n : ℕ)) * y
       T - ((2 * s + 4 * s ^ 2 - 16 * s ^ 3) + (1 + 6 * s + 4 * s ^ 2 - 16 * s ^ 3) * z +
         (-1 + 4 * s + 32 * s ^ 2) * z ^ 2 + (-1 - 2 * s + 8 * s ^ 2) * z ^ 3 + (-2 - 8 * s) * z ^ 4)) =
      T ^ 5 +
      5 * (1 + 4 * s ^ 2) ^ 2 * s * (1 + 4 * s) ^ 5 * (1 - s) ^ 5 * T -
      (1 + 4 * s ^ 2) ^ 3 * (1 - 22 * s - 4 * s ^ 2) * s * (1 + 4 * s) ^ 5 * (1 - s) ^ 5 := by
  let u1 := x * (1 - s + 2 * s ^ 2) - 2 * y ^ 4
  let u2 := -(x ^ 2 + (1 - 2 * s) * y ^ 3)
  let u3 := -(y ^ 2 + (1 - 2 * s) * x ^ 3)
  let u4 := y * (1 - s + 2 * s ^ 2) - 2 * x ^ 4
  have hterm : ∀ n : Fin 5,
      (let z := zeta5 ^ (n : ℕ) * x + zeta5 ^ (4 * (n : ℕ)) * y
       T - ((2 * s + 4 * s ^ 2 - 16 * s ^ 3) + (1 + 6 * s + 4 * s ^ 2 - 16 * s ^ 3) * z +
         (-1 + 4 * s + 32 * s ^ 2) * z ^ 2 + (-1 - 2 * s + 8 * s ^ 2) * z ^ 3 + (-2 - 8 * s) * z ^ 4)) =
      T - (((1 + 4 * s) * u1) * zeta5 ^ (n : ℕ) + ((1 + 4 * s) * u2) * zeta5 ^ (2 * (n : ℕ)) +
        ((1 + 4 * s) * u3) * zeta5 ^ (3 * (n : ℕ)) + ((1 + 4 * s) * u4) * zeta5 ^ (4 * (n : ℕ))) := by
    intro n
    have hw5 : (zeta5 ^ (n : ℕ)) ^ 5 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, zeta5_pow_five, one_pow]
    have h2n : zeta5 ^ (2 * (n : ℕ)) = (zeta5 ^ (n : ℕ)) ^ 2 := by rw [← pow_mul, mul_comm]
    have h3n : zeta5 ^ (3 * (n : ℕ)) = (zeta5 ^ (n : ℕ)) ^ 3 := by rw [← pow_mul, mul_comm]
    have h4n : zeta5 ^ (4 * (n : ℕ)) = (zeta5 ^ (n : ℕ)) ^ 4 := by rw [← pow_mul, mul_comm]
    have hQ := Q_fourier_eq x y s (zeta5 ^ (n : ℕ)) hs hw5
    dsimp only at hQ ⊢
    rw [h4n, hQ, h2n, h3n]
    dsimp only [u1, u2, u3, u4]; ring
  simp_rw [hterm]
  rw [vieta_five T ((1 + 4 * s) * u1) ((1 + 4 * s) * u2) ((1 + 4 * s) * u3) ((1 + 4 * s) * u4)]
  have hv2 : u1 * u4 + u2 * u3 = 0 := by
    have h1 : (x * (1 - x * y + 2 * (x * y) ^ 2) - 2 * y ^ 4) *
        (y * (1 - x * y + 2 * (x * y) ^ 2) - 2 * x ^ 4) +
        (-(x ^ 2 + (1 - 2 * (x * y)) * y ^ 3)) * (-(y ^ 2 + (1 - 2 * (x * y)) * x ^ 3)) =
        -(x ^ 5 + y ^ 5) + x * y - (x * y) ^ 2 - 4 * (x * y) ^ 2 * (x ^ 5 + y ^ 5) +
        6 * (x * y) ^ 3 - 4 * (x * y) ^ 4 + 8 * (x * y) ^ 5 := by ring
    dsimp only [u1, u2, u3, u4]
    rw [← hs, h1, hs, ht]; ring
  have hv3 : u3 ^ 2 * u4 + u2 * u4 ^ 2 + u1 * u2 ^ 2 + u1 ^ 2 * u3 = 0 := by
    have h1 : (-(y ^ 2 + (1 - 2 * (x * y)) * x ^ 3)) ^ 2 *
          (y * (1 - x * y + 2 * (x * y) ^ 2) - 2 * x ^ 4) +
        (-(x ^ 2 + (1 - 2 * (x * y)) * y ^ 3)) *
          (y * (1 - x * y + 2 * (x * y) ^ 2) - 2 * x ^ 4) ^ 2 +
        (x * (1 - x * y + 2 * (x * y) ^ 2) - 2 * y ^ 4) *
          (-(x ^ 2 + (1 - 2 * (x * y)) * y ^ 3)) ^ 2 +
        (x * (1 - x * y + 2 * (x * y) ^ 2) - 2 * y ^ 4) ^ 2 *
          (-(y ^ 2 + (1 - 2 * (x * y)) * x ^ 3)) =
        -6 * (x ^ 5 + y ^ 5) ^ 2 + 8 * (x * y) * (x ^ 5 + y ^ 5) +
        8 * (x * y) * (x ^ 5 + y ^ 5) ^ 2 - 2 * (x * y) ^ 2 -
        20 * (x * y) ^ 2 * (x ^ 5 + y ^ 5) - 8 * (x * y) ^ 2 * (x ^ 5 + y ^ 5) ^ 2 +
        8 * (x * y) ^ 3 + 36 * (x * y) ^ 3 * (x ^ 5 + y ^ 5) - 18 * (x * y) ^ 4 -
        16 * (x * y) ^ 4 * (x ^ 5 + y ^ 5) + 12 * (x * y) ^ 5 +
        16 * (x * y) ^ 5 * (x ^ 5 + y ^ 5) - 8 * (x * y) ^ 6 - 16 * (x * y) ^ 7 := by ring
    dsimp only [u1, u2, u3, u4]
    rw [← hs, h1, hs, ht]; ring
  have hv4 : -5 * u3 * u4 ^ 3 + 5 * u2 ^ 2 * u3 ^ 2 - 5 * u2 ^ 3 * u4 - 5 * u1 * u3 ^ 3 -
      5 * u1 * u2 * u3 * u4 + 5 * u1 ^ 2 * u4 ^ 2 - 5 * u1 ^ 3 * u2 =
      5 * (1 + 4 * s ^ 2) ^ 2 * s * (1 + 4 * s) * (1 - s) ^ 5 := by
    set S := x * y
    set TT := x ^ 5 + y ^ 5
    have h1 :
        (let v1 := x * (1 - S + 2 * S ^ 2) - 2 * y ^ 4;
         let v2 := -(x ^ 2 + (1 - 2 * S) * y ^ 3);
         let v3 := -(y ^ 2 + (1 - 2 * S) * x ^ 3);
         let v4 := y * (1 - S + 2 * S ^ 2) - 2 * x ^ 4;
         -5 * v3 * v4 ^ 3 + 5 * v2 ^ 2 * v3 ^ 2 - 5 * v2 ^ 3 * v4 - 5 * v1 * v3 ^ 3 -
           5 * v1 * v2 * v3 * v4 + 5 * v1 ^ 2 * v4 ^ 2 - 5 * v1 ^ 3 * v2) =
        5 * TT + 30 * TT ^ 2 - 40 * TT ^ 3 - 35 * S * TT - 65 * S * TT ^ 2 + 80 * S * TT ^ 3 +
        5 * S ^ 2 + 125 * S ^ 2 * TT + 40 * S ^ 2 * TT ^ 2 - 15 * S ^ 3 - 215 * S ^ 3 * TT -
        40 * S ^ 3 * TT ^ 2 + 100 * S ^ 4 * TT + 105 * S ^ 5 + 400 * S ^ 5 * TT -
        80 * S ^ 5 * TT ^ 2 - 555 * S ^ 6 - 640 * S ^ 6 * TT + 1080 * S ^ 7 + 240 * S ^ 7 * TT -
        920 * S ^ 8 + 400 * S ^ 9 + 80 * S ^ 10 := by
      dsimp only [S, TT]; ring
    dsimp only [u1, u2, u3, u4]
    rw [← hs]
    change (let v1 := x * (1 - S + 2 * S ^ 2) - 2 * y ^ 4;
            let v2 := -(x ^ 2 + (1 - 2 * S) * y ^ 3);
            let v3 := -(y ^ 2 + (1 - 2 * S) * x ^ 3);
            let v4 := y * (1 - S + 2 * S ^ 2) - 2 * x ^ 4;
            -5 * v3 * v4 ^ 3 + 5 * v2 ^ 2 * v3 ^ 2 - 5 * v2 ^ 3 * v4 - 5 * v1 * v3 ^ 3 -
              5 * v1 * v2 * v3 * v4 + 5 * v1 ^ 2 * v4 ^ 2 - 5 * v1 ^ 3 * v2) = _
    rw [h1]
    have hS : S = s := hs
    have hTT : TT = s - s ^ 2 + 2 * s ^ 3 := ht
    rw [hS, hTT]; ring
  have hv5 : -u4 ^ 5 - u3 ^ 5 + 5 * u2 * u3 ^ 3 * u4 - 5 * u2 ^ 2 * u3 * u4 ^ 2 - u2 ^ 5 -
      5 * u1 * u3 ^ 2 * u4 ^ 2 + 5 * u1 * u2 * u4 ^ 3 + 5 * u1 * u2 ^ 3 * u3 -
      5 * u1 ^ 2 * u2 * u3 ^ 2 - 5 * u1 ^ 2 * u2 ^ 2 * u4 + 5 * u1 ^ 3 * u3 * u4 - u1 ^ 5 =
      -(1 + 4 * s ^ 2) ^ 3 * (1 - 22 * s - 4 * s ^ 2) * s * (1 - s) ^ 5 := by
    set S := x * y
    set TT := x ^ 5 + y ^ 5
    have h1 :
        (let v1 := x * (1 - S + 2 * S ^ 2) - 2 * y ^ 4;
         let v2 := -(x ^ 2 + (1 - 2 * S) * y ^ 3);
         let v3 := -(y ^ 2 + (1 - 2 * S) * x ^ 3);
         let v4 := y * (1 - S + 2 * S ^ 2) - 2 * x ^ 4;
         -v4 ^ 5 - v3 ^ 5 + 5 * v2 * v3 ^ 3 * v4 - 5 * v2 ^ 2 * v3 * v4 ^ 2 - v2 ^ 5 -
           5 * v1 * v3 ^ 2 * v4 ^ 2 + 5 * v1 * v2 * v4 ^ 3 + 5 * v1 * v2 ^ 3 * v3 -
           5 * v1 ^ 2 * v2 * v3 ^ 2 - 5 * v1 ^ 2 * v2 ^ 2 * v4 + 5 * v1 ^ 3 * v3 * v4 - v1 ^ 5) =
        -TT + 31 * TT ^ 2 + 31 * TT ^ 3 + 32 * TT ^ 4 - 5 * S * TT - 170 * S * TT ^ 2 -
        10 * S * TT ^ 3 + 80 * S ^ 2 * TT + 365 * S ^ 2 * TT ^ 2 - 120 * S ^ 2 * TT ^ 3 -
        10 * S ^ 3 - 215 * S ^ 3 * TT - 360 * S ^ 3 * TT ^ 2 + 80 * S ^ 3 * TT ^ 3 + 50 * S ^ 4 +
        55 * S ^ 4 * TT + 200 * S ^ 4 * TT ^ 2 - 80 * S ^ 4 * TT ^ 3 - 52 * S ^ 5 +
        518 * S ^ 5 * TT - 448 * S ^ 5 * TT ^ 2 - 32 * S ^ 5 * TT ^ 3 - 90 * S ^ 6 -
        1220 * S ^ 6 * TT + 400 * S ^ 6 * TT ^ 2 + 170 * S ^ 7 + 1600 * S ^ 7 * TT + 100 * S ^ 8 -
        880 * S ^ 8 * TT - 880 * S ^ 9 + 480 * S ^ 9 * TT + 2304 * S ^ 10 + 64 * S ^ 10 * TT -
        2400 * S ^ 11 + 320 * S ^ 12 := by
      dsimp only [S, TT]; ring
    dsimp only [u1, u2, u3, u4]
    rw [← hs]
    change (let v1 := x * (1 - S + 2 * S ^ 2) - 2 * y ^ 4;
            let v2 := -(x ^ 2 + (1 - 2 * S) * y ^ 3);
            let v3 := -(y ^ 2 + (1 - 2 * S) * x ^ 3);
            let v4 := y * (1 - S + 2 * S ^ 2) - 2 * x ^ 4;
            -v4 ^ 5 - v3 ^ 5 + 5 * v2 * v3 ^ 3 * v4 - 5 * v2 ^ 2 * v3 * v4 ^ 2 - v2 ^ 5 -
              5 * v1 * v3 ^ 2 * v4 ^ 2 + 5 * v1 * v2 * v4 ^ 3 + 5 * v1 * v2 ^ 3 * v3 -
              5 * v1 ^ 2 * v2 * v3 ^ 2 - 5 * v1 ^ 2 * v2 ^ 2 * v4 + 5 * v1 ^ 3 * v3 * v4 - v1 ^ 5) = _
    rw [h1]
    have hS : S = s := hs
    have hTT : TT = s - s ^ 2 + 2 * s ^ 3 := ht
    rw [hS, hTT]; ring
  linear_combination
    (-5 * (1 + 4 * s) ^ 2 * T ^ 3) * hv2 +
    (-5 * (1 + 4 * s) ^ 3 * T ^ 2) * hv3 +
    ((1 + 4 * s) ^ 4 * T) * hv4 +
    ((1 + 4 * s) ^ 5) * hv5

/-! #### Modular-equation bridge and Part 1 (Formula I on general upper half-plane) -/

lemma c4_s_identity (τ : ℍ) (c : ℂ) (hoctic : octic c (ellipticModulus τ) = 0) :
    let s := (theta3 (nome τ) ^ 2 - C_th τ ^ 2) / (4 * C_th τ ^ 2)
    c ^ 4 * s * (1 + 4 * s) ^ 5 * (1 - s) ^ 5 =
      (1 + 4 * s ^ 2) ^ 2 * (1 - 22 * s - 4 * s ^ 2) ^ 4 ∧
    s ≠ 0 ∧ 1 + 4 * s ≠ 0 ∧ 1 - s ≠ 0 := by
  set B := theta3 (nome τ)
  set C := C_th τ
  set B2 := theta2 τ
  set B4 := theta4 (nome τ)
  set s := (B ^ 2 - C ^ 2) / (4 * C ^ 2)
  have hB_ne : B ≠ 0 := theta3_nome_ne_zero τ
  have hC_ne : C ≠ 0 := C_th_ne_zero τ
  have hB2_ne : B2 ≠ 0 := theta2_ne_zero τ
  have hB4_ne : B4 ≠ 0 := theta4_nome_ne_zero τ
  have hB2_eq : B ^ 2 = C ^ 2 * (1 + 4 * s) := by
    dsimp only [s]; field_simp [hC_ne]; ring
  have h14s_ne : 1 + 4 * s ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hB2_eq
    exact pow_ne_zero 2 hB_ne hB2_eq
  have hBmC : B ^ 2 - C ^ 2 = 4 * s * C ^ 2 := by
    dsimp only [s]; field_simp [hC_ne]
  have h5CmB : 5 * C ^ 2 - B ^ 2 = 4 * (1 - s) * C ^ 2 := by
    dsimp only [s]; field_simp [hC_ne]; ring
  have hE := identity_E τ
  change 256 * B ^ 2 * C ^ 2 * B2 ^ 4 * B4 ^ 4 = (B ^ 2 - C ^ 2) * (5 * C ^ 2 - B ^ 2) ^ 5 at hE
  rw [hBmC, h5CmB] at hE
  have hE_ne : (4 * s * C ^ 2) * (4 * (1 - s) * C ^ 2) ^ 5 ≠ 0 := by
    rw [← hE]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hB_ne))
      (pow_ne_zero 2 hC_ne)) (pow_ne_zero 4 hB2_ne)) (pow_ne_zero 4 hB4_ne)
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0] at hE_ne; simp at hE_ne
  have h1ms_ne : 1 - s ≠ 0 := by
    intro h0; rw [h0] at hE_ne; simp at hE_ne
  set lam : ℂ := ellipticModulus τ ^ 2
  have hlam : lam = B2 ^ 4 / B ^ 4 := by
    dsimp only [lam, ellipticModulus, B2, B]; rw [div_pow, ← pow_mul, ← pow_mul]
  have h1mlam : 1 - lam = B4 ^ 4 / B ^ 4 := by
    rw [hlam]
    have hjac := jacobi_identity τ
    change B2 ^ 4 + B4 ^ 4 = B ^ 4 at hjac
    field_simp [hB_ne]
    linear_combination -hjac
  have hlam_eq : (1 + 4 * s) ^ 5 * (lam * (1 - lam)) = 16 * s * (1 - s) ^ 5 := by
    have hC12 : C ^ 12 ≠ 0 := pow_ne_zero 12 hC_ne
    have hB10 : B ^ 10 = C ^ 10 * (1 + 4 * s) ^ 5 := by
      rw [show (10 : ℕ) = 2 * 5 by rfl, pow_mul, hB2_eq, mul_pow, ← pow_mul]
    have hmul : 256 * C ^ 12 * ((1 + 4 * s) ^ 5 * (lam * (1 - lam))) =
        256 * C ^ 12 * (16 * s * (1 - s) ^ 5) := by
      have h1 : 256 * C ^ 12 * ((1 + 4 * s) ^ 5 * (lam * (1 - lam))) =
          256 * B ^ 2 * C ^ 2 * B2 ^ 4 * B4 ^ 4 := by
        rw [h1mlam, hlam]
        have hB4ne : B ^ 4 ≠ 0 := pow_ne_zero 4 hB_ne
        field_simp [hB4ne]
        exact hB10.symm
      rw [h1, hE]; ring
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hC12) hmul
  have h2lam_sq : (2 * lam - 1) ^ 2 * (1 + 4 * s) ^ 5 =
      (1 + 4 * s ^ 2) * (1 - 22 * s - 4 * s ^ 2) ^ 2 := by
    calc
      (2 * lam - 1) ^ 2 * (1 + 4 * s) ^ 5
          = (1 + 4 * s) ^ 5 - 4 * ((1 + 4 * s) ^ 5 * (lam * (1 - lam))) := by ring
      _ = (1 + 4 * s) ^ 5 - 4 * (16 * s * (1 - s) ^ 5) := by rw [hlam_eq]
      _ = (1 + 4 * s ^ 2) * (1 - 22 * s - 4 * s ^ 2) ^ 2 := by ring
  have hoctic' : 16 * (2 * lam - 1) ^ 4 = c ^ 4 * (lam * (1 - lam)) := by
    unfold octic at hoctic
    have hkl : ellipticModulus τ ^ 2 = lam := rfl
    have h4 : ellipticModulus τ ^ 4 = lam ^ 2 := by rw [← hkl]; ring
    have h6 : ellipticModulus τ ^ 6 = lam ^ 3 := by rw [← hkl]; ring
    have h8 : ellipticModulus τ ^ 8 = lam ^ 4 := by rw [← hkl]; ring
    rw [h8, h6, h4, hkl] at hoctic
    linear_combination hoctic
  have hmain : 16 * (c ^ 4 * s * (1 + 4 * s) ^ 5 * (1 - s) ^ 5) =
      16 * ((1 + 4 * s ^ 2) ^ 2 * (1 - 22 * s - 4 * s ^ 2) ^ 4) := by
    calc
      16 * (c ^ 4 * s * (1 + 4 * s) ^ 5 * (1 - s) ^ 5)
          = c ^ 4 * (16 * s * (1 - s) ^ 5) * (1 + 4 * s) ^ 5 := by ring
      _ = c ^ 4 * ((1 + 4 * s) ^ 5 * (lam * (1 - lam))) * (1 + 4 * s) ^ 5 := by rw [← hlam_eq]
      _ = (c ^ 4 * (lam * (1 - lam))) * (1 + 4 * s) ^ 10 := by ring
      _ = (16 * (2 * lam - 1) ^ 4) * (1 + 4 * s) ^ 10 := by rw [← hoctic']
      _ = 16 * ((2 * lam - 1) ^ 2 * (1 + 4 * s) ^ 5) ^ 2 := by ring
      _ = 16 * ((1 + 4 * s ^ 2) * (1 - 22 * s - 4 * s ^ 2) ^ 2) ^ 2 := by rw [h2lam_sq]
      _ = 16 * ((1 + 4 * s ^ 2) ^ 2 * (1 - 22 * s - 4 * s ^ 2) ^ 4) := by ring
  exact ⟨mul_left_cancel₀ (by norm_num) hmain, hs_ne, h14s_ne, h1ms_ne⟩

theorem formula_I_general (τ : ℍ) (c : ℂ)
    (hoctic : octic c (ellipticModulus τ) = 0)
    (hden : ∀ n : Fin 5, uDen τ n ≠ 0 ∧ 10 * uParam τ n ^ 2 - 6 * uParam τ n + 1 ≠ 0)
    (X : ℂ) :
    ∏ n : Fin 5, (X - rootTheta3 τ c n) = X ^ 5 + 5 * X + c := by
  set C := C_th τ
  have hC_ne : C ≠ 0 := C_th_ne_zero τ
  set x := X_th τ / C
  set y := Y_th τ / C
  set s := x * y
  have hs_eq : s = (theta3 (nome τ) ^ 2 - C ^ 2) / (4 * C ^ 2) := by
    have hB := identity_B τ
    have hC' : C_th τ ≠ 0 := hC_ne
    dsimp only [s, x, y, C]
    field_simp [hC']
    linear_combination -hB
  have ht : x ^ 5 + y ^ 5 = s - s ^ 2 + 2 * s ^ 3 := by
    have hD := identity_D τ
    have hC' : C_th τ ≠ 0 := hC_ne
    dsimp only [s, x, y, C]
    field_simp [hC']
    linear_combination hD
  obtain ⟨hc4, hs_ne, h14s_ne, h1ms_ne⟩ := c4_s_identity τ c hoctic
  rw [← hs_eq] at hc4 hs_ne h14s_ne h1ms_ne
  let z : Fin 5 → ℂ := fun n => zeta5 ^ (n : ℕ) * x + zeta5 ^ (4 * (n : ℕ)) * y
  let D1 : Fin 5 → ℂ := fun n => 1 + 2 * z n + 2 * z n ^ 2 - 8 * s
  let D2 : Fin 5 → ℂ := fun n => 10 * (z n - 2 * s) ^ 2 - 6 * (z n - 2 * s) * D1 n + D1 n ^ 2
  have huDen_eq : ∀ n : Fin 5, uDen τ n = 2 * C ^ 2 * D1 n := fun n => by
    unfold uDen
    rw [theta3_five_dissection, identity_B]
    change (C + 2 * zeta5 ^ (n : ℕ) * X_th τ + 2 * zeta5 ^ (4 * (n : ℕ)) * Y_th τ) ^ 2 -
      4 * (C ^ 2 + 4 * X_th τ * Y_th τ) + 5 * C ^ 2 = 2 * C ^ 2 * D1 n
    have hX : X_th τ = C * x := by dsimp only [x]; field_simp [hC_ne]
    have hY : Y_th τ = C * y := by dsimp only [y]; field_simp [hC_ne]
    rw [hX, hY]
    dsimp only [D1, z, s]
    ring
  have huParam_eq : ∀ n : Fin 5, uParam τ n = (z n - 2 * s) / D1 n := fun n => by
    unfold uParam
    rw [huDen_eq n, theta3_five_dissection, identity_B]
    have hX : X_th τ = C * x := by dsimp only [x]; field_simp [hC_ne]
    have hY : Y_th τ = C * y := by dsimp only [y]; field_simp [hC_ne]
    have hD1_ne : D1 n ≠ 0 := by
      intro h0
      have := (hden n).1
      rw [huDen_eq n, h0, mul_zero] at this
      exact this rfl
    change ((C + 2 * zeta5 ^ (n : ℕ) * X_th τ + 2 * zeta5 ^ (4 * (n : ℕ)) * Y_th τ) * C -
      (C ^ 2 + 4 * X_th τ * Y_th τ)) / (2 * C ^ 2 * D1 n) = (z n - 2 * s) / D1 n
    rw [hX, hY]
    dsimp only [z, s]
    field_simp [hC_ne, hD1_ne]
    ring
  have hD1_ne : ∀ n : Fin 5, D1 n ≠ 0 := fun n h0 => by
    have := (hden n).1; rw [huDen_eq n, h0, mul_zero] at this; exact this rfl
  have hD2_ne : ∀ n : Fin 5, D2 n ≠ 0 := fun n h0 => by
    have h1 := (hden n).2
    rw [huParam_eq n] at h1
    have h2 : 10 * ((z n - 2 * s) / D1 n) ^ 2 - 6 * ((z n - 2 * s) / D1 n) + 1 =
        D2 n / D1 n ^ 2 := by
      dsimp only [D2]; field_simp [hD1_ne n]
    rw [h2, h0, zero_div] at h1
    exact h1 rfl
  set D : ℂ := (1 + 4 * s ^ 2) * (1 - 22 * s - 4 * s ^ 2)
  have hD_ne : D ≠ 0 := by
    have hprod_ne : ∏ n : Fin 5, D2 n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ => hD2_ne n
    have hprod := prod_D2_eq x y s rfl ht
    change ∏ n : Fin 5, D2 n = _ at hprod
    rw [hprod] at hprod_ne
    intro h0
    apply hprod_ne
    calc
      (1 + 4 * s ^ 2) ^ 2 * (1 - 22 * s - 4 * s ^ 2) ^ 2 * (1 - 4 * s + 8 * s ^ 2) ^ 2
          = D ^ 2 * (1 - 4 * s + 8 * s ^ 2) ^ 2 := by dsimp only [D]; ring
      _ = 0 := by rw [h0]; ring
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_pow (by norm_num : 4 ≠ 0)] at hc4
    simp only [zero_mul] at hc4
    have hD4 : D ^ 4 = (1 + 4 * s ^ 2) ^ 2 * ((1 + 4 * s ^ 2) ^ 2 * (1 - 22 * s - 4 * s ^ 2) ^ 4) := by
      dsimp only [D]; ring
    rw [← hc4, mul_zero] at hD4
    exact pow_ne_zero 4 hD_ne hD4
  let Q : Fin 5 → ℂ := fun n =>
    (2 * s + 4 * s ^ 2 - 16 * s ^ 3) + (1 + 6 * s + 4 * s ^ 2 - 16 * s ^ 3) * z n +
      (-1 + 4 * s + 32 * s ^ 2) * z n ^ 2 + (-1 - 2 * s + 8 * s ^ 2) * z n ^ 3 +
      (-2 - 8 * s) * z n ^ 4
  have hbring : ∀ n : Fin 5, bringRat (uParam τ n) = Q n / D := by
    intro n
    have hP : z n ^ 5 - 5 * s * z n ^ 3 + 5 * s ^ 2 * z n - (s - s ^ 2 + 2 * s ^ 3) = 0 := by
      have hw5 : (zeta5 ^ (n : ℕ)) ^ 5 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, zeta5_pow_five, one_pow]
      have h4n : zeta5 ^ (4 * (n : ℕ)) = (zeta5 ^ (n : ℕ)) ^ 4 := by rw [← pow_mul, mul_comm]
      have hw20 : (zeta5 ^ (n : ℕ)) ^ 20 = 1 := by
        linear_combination ((zeta5 ^ (n : ℕ)) ^ 15 + (zeta5 ^ (n : ℕ)) ^ 10 + (zeta5 ^ (n : ℕ)) ^ 5 + 1) * hw5
      have hz5 : z n ^ 5 - 5 * s * z n ^ 3 + 5 * s ^ 2 * z n = x ^ 5 + y ^ 5 := by
        dsimp only [z, s]
        rw [h4n]
        set w := zeta5 ^ (n : ℕ)
        have hw6 : w ^ 6 = w := by linear_combination w * hw5
        have hw8 : w ^ 8 = w ^ 3 := by linear_combination w ^ 3 * hw5
        have hw9 : w ^ 9 = w ^ 4 := by linear_combination w ^ 4 * hw5
        have hw10 : w ^ 10 = 1 := by linear_combination (w ^ 5 + 1) * hw5
        have hw11 : w ^ 11 = w := by linear_combination w * hw10
        have hw12 : w ^ 12 = w ^ 2 := by linear_combination w ^ 2 * hw10
        have hw14 : w ^ 14 = w ^ 4 := by linear_combination w ^ 4 * hw10
        have hw17 : w ^ 17 = w ^ 2 := by linear_combination (w ^ 12 + w ^ 7 + w ^ 2) * hw5
        ring_nf
        rw [hw20, hw17, hw14, hw12, hw11, hw9, hw8, hw6, hw5]
        ring
      rw [hz5, ht, sub_self]
    have hred := bringRat_poly_reduction (z n) s hP
    dsimp only at hred
    unfold bringRat
    rw [huParam_eq n]
    have hnum_den : (5 * ((z n - 2 * s) / D1 n) ^ 3 - 5 * ((z n - 2 * s) / D1 n) ^ 2 + (z n - 2 * s) / D1 n) /
        (10 * ((z n - 2 * s) / D1 n) ^ 2 - 6 * ((z n - 2 * s) / D1 n) + 1) =
        (5 * (z n - 2 * s) ^ 3 - 5 * (z n - 2 * s) ^ 2 * D1 n + (z n - 2 * s) * D1 n ^ 2) /
          (D1 n * D2 n) := by
      dsimp only [D2]
      have h1 := hD1_ne n
      have h2 := hD2_ne n
      dsimp only [D2] at h2
      field_simp [h1, h2]
    rw [hnum_den]
    have h1 := hD1_ne n
    have h2 := hD2_ne n
    rw [div_eq_div_iff (mul_ne_zero h1 h2) hD_ne]
    calc
      (5 * (z n - 2 * s) ^ 3 - 5 * (z n - 2 * s) ^ 2 * D1 n + (z n - 2 * s) * D1 n ^ 2) * D
          = D * (5 * (z n - 2 * s) ^ 3 - 5 * (z n - 2 * s) ^ 2 * D1 n + (z n - 2 * s) * D1 n ^ 2) := by ring
      _ = Q n * D1 n * D2 n := hred
      _ = Q n * (D1 n * D2 n) := by ring
  have hroot : ∀ n : Fin 5, X - rootTheta3 τ c n = (-c / D) * ((-D * X / c) - Q n) := fun n => by
    unfold rootTheta3
    rw [hbring n]
    field_simp [hD_ne, hc_ne]
    ring
  simp_rw [hroot]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprodQ := prod_Q_eq (-D * X / c) x y s rfl ht
  change ∏ n : Fin 5, (-D * X / c - Q n) = _ at hprodQ
  rw [hprodQ]
  field_simp [hD_ne, hc_ne]
  have hD_def : D = (1 + 4 * s ^ 2) * (1 - 22 * s - 4 * s ^ 2) := rfl
  have hc4' : 5 * D * X * (1 + 4 * s ^ 2) ^ 2 * (c ^ 4 * s * (1 + 4 * s) ^ 5 * (1 - s) ^ 5) +
      c * (1 + 4 * s ^ 2) ^ 3 * (1 - 22 * s - 4 * s ^ 2) *
        (c ^ 4 * s * (1 + 4 * s) ^ 5 * (1 - s) ^ 5) =
      5 * D ^ 5 * X + D ^ 5 * c := by
    rw [hc4, hD_def]; ring
  linear_combination hc4'

/-! #### Part 4 (Structural connection under tau |-> tau + 1) and Part 2 (Formula II) -/

lemma zeta5_sq_mul_nomeFifth_one_vadd (τ : ℍ) (n : Fin 5) :
    zeta5 ^ ((n + 2 : Fin 5) : ℕ) * nomeFifth ((1 : ℝ) +ᵥ τ) =
      -(zeta5 ^ (n : ℕ) * nomeFifth τ) := by
  have hmod : ((n + 2 : Fin 5) : ℕ) = ((n : ℕ) + 2) % 5 := rfl
  have hpow : zeta5 ^ ((n + 2 : Fin 5) : ℕ) = zeta5 ^ ((n : ℕ) + 2) := by
    rw [hmod]
    have hdiv : (n : ℕ) + 2 = 5 * (((n : ℕ) + 2) / 5) + ((n : ℕ) + 2) % 5 :=
      (Nat.div_add_mod _ 5).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, zeta5_pow_five, one_pow, one_mul]
  rw [hpow, pow_add]
  have hnf : nomeFifth ((1 : ℝ) +ᵥ τ) = Complex.exp (Real.pi * Complex.I / 5) * nomeFifth τ := by
    unfold nomeFifth
    rw [UpperHalfPlane.coe_vadd, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hnf]
  have hneg : zeta5 ^ 2 * Complex.exp (Real.pi * Complex.I / 5) = -1 := by
    rw [zeta5, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have h : (2 : ℕ) * (2 * Real.pi * Complex.I / 5) + Real.pi * Complex.I / 5 =
        Real.pi * Complex.I := by push_cast; ring
    rw [h, Complex.exp_pi_mul_I]
  calc
    zeta5 ^ (n : ℕ) * zeta5 ^ 2 * (Complex.exp (Real.pi * Complex.I / 5) * nomeFifth τ)
        = (zeta5 ^ 2 * Complex.exp (Real.pi * Complex.I / 5)) * (zeta5 ^ (n : ℕ) * nomeFifth τ) := by ring
    _ = -(zeta5 ^ (n : ℕ) * nomeFifth τ) := by rw [hneg]; ring

lemma vDen_eq_uDen_one_vadd (τ : ℍ) (n : Fin 5) :
    vDen τ n = uDen ((1 : ℝ) +ᵥ τ) (n + 2) := by
  unfold vDen uDen
  rw [theta4_eq_theta3_neg, theta4_eq_theta3_neg, theta4_eq_theta3_neg,
    ← zeta5_sq_mul_nomeFifth_one_vadd, ← nome_one_vadd]
  have h5 : -(nome τ ^ 5) = nome ((1 : ℝ) +ᵥ τ) ^ 5 := by
    rw [nome_one_vadd]; ring
  rw [h5]

lemma vParam_eq_uParam_one_vadd (τ : ℍ) (n : Fin 5) :
    vParam τ n = uParam ((1 : ℝ) +ᵥ τ) (n + 2) := by
  unfold vParam uParam
  rw [vDen_eq_uDen_one_vadd, theta4_eq_theta3_neg, theta4_eq_theta3_neg, theta4_eq_theta3_neg,
    ← zeta5_sq_mul_nomeFifth_one_vadd, ← nome_one_vadd]
  have h5 : -(nome τ ^ 5) = nome ((1 : ℝ) +ᵥ τ) ^ 5 := by
    rw [nome_one_vadd]; ring
  rw [h5]

lemma ellipticModulus_one_vadd_rel (τ : ℍ) :
    ellipticModulus ((1 : ℝ) +ᵥ τ) ^ 2 * (ellipticModulus τ ^ 2 - 1) = ellipticModulus τ ^ 2 := by
  unfold ellipticModulus
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    theta2_one_vadd_pow_four, theta3_nome_one_vadd]
  have h3 := theta3_nome_ne_zero τ
  have h4 := theta4_nome_ne_zero τ
  have hjac := jacobi_identity τ
  field_simp [h3, h4]
  linear_combination -theta2 τ ^ 4 * hjac

lemma octic_quartic_one_vadd_rel (τ : ℍ) (c α : ℂ) (hα : α ^ 4 = -1) :
    (ellipticModulus τ ^ 2 - 1) ^ 4 * octic (α * c) (ellipticModulus ((1 : ℝ) +ᵥ τ)) =
      16 * quartic c (ellipticModulus τ) * quartic (Complex.I * c) (ellipticModulus τ) := by
  set k := ellipticModulus τ
  set k' := ellipticModulus ((1 : ℝ) +ᵥ τ)
  have hrel : k' ^ 2 * (k ^ 2 - 1) = k ^ 2 := ellipticModulus_one_vadd_rel τ
  unfold octic quartic
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h4 : (α * c) ^ 4 = -c ^ 4 := by rw [mul_pow, hα]; ring
  rw [h4]
  have h1 : (k ^ 2 - 1) ^ 4 * (256 * k' ^ 8 - 512 * k' ^ 6 + (384 + -c ^ 4) * k' ^ 4 -
        (128 + -c ^ 4) * k' ^ 2 + 16) =
      256 * (k' ^ 2 * (k ^ 2 - 1)) ^ 4 - 512 * (k' ^ 2 * (k ^ 2 - 1)) ^ 3 * (k ^ 2 - 1) +
      (384 - c ^ 4) * (k' ^ 2 * (k ^ 2 - 1)) ^ 2 * (k ^ 2 - 1) ^ 2 -
      (128 - c ^ 4) * (k' ^ 2 * (k ^ 2 - 1)) * (k ^ 2 - 1) ^ 3 + 16 * (k ^ 2 - 1) ^ 4 := by
    ring
  rw [h1, hrel]
  ring_nf
  rw [hI2]
  ring

theorem formula_II_general (τ : ℍ) (c : ℂ)
    (hquartic : quartic c (ellipticModulus τ) = 0)
    (hden : ∀ n : Fin 5, vDen τ n ≠ 0 ∧ 10 * vParam τ n ^ 2 - 6 * vParam τ n + 1 ≠ 0)
    (X : ℂ) :
    ∏ n : Fin 5, (X - rootTheta4 τ c n) = X ^ 5 - 5 * X + c := by
  let τ' : ℍ := (1 : ℝ) +ᵥ τ
  let α : ℂ := Complex.exp (Real.pi * Complex.I / 4)
  have hα_ne : α ≠ 0 := Complex.exp_ne_zero _
  have hα4 : α ^ 4 = -1 := by
    dsimp only [α]
    rw [← Complex.exp_nat_mul]
    have h : (4 : ℕ) * (Real.pi * Complex.I / 4) = Real.pi * Complex.I := by push_cast; ring
    rw [h, Complex.exp_pi_mul_I]
  have hkm1_ne : ellipticModulus τ ^ 2 - 1 ≠ 0 := by
    unfold ellipticModulus
    rw [div_pow, ← pow_mul, ← pow_mul]
    have h3 := theta3_nome_ne_zero τ
    have h4 := theta4_nome_ne_zero τ
    have hjac := jacobi_identity τ
    intro h0
    have h1 : theta2 τ ^ 4 - theta3 (nome τ) ^ 4 = 0 := by
      have := congrArg (· * theta3 (nome τ) ^ 4) h0
      rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero 4 h3), one_mul, zero_mul] at this
      exact this
    have h40 : theta4 (nome τ) ^ 4 = 0 := by linear_combination hjac - h1
    exact pow_ne_zero 4 h4 h40
  have hoctic : octic (α * c) (ellipticModulus τ') = 0 := by
    have hrel := octic_quartic_one_vadd_rel τ c α hα4
    rw [hquartic, mul_zero, zero_mul] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 4 hkm1_ne)
  have hden' : ∀ m : Fin 5, uDen τ' m ≠ 0 ∧ 10 * uParam τ' m ^ 2 - 6 * uParam τ' m + 1 ≠ 0 := by
    intro m
    have hm : (m - 2) + 2 = m := sub_add_cancel m 2
    rw [← hm, ← vDen_eq_uDen_one_vadd, ← vParam_eq_uParam_one_vadd]
    exact hden (m - 2)
  have hI := formula_I_general τ' (α * c) hoctic hden' (-α * X)
  have hreidx : (∏ m : Fin 5, (-α * X - rootTheta3 τ' (α * c) m)) =
      ∏ n : Fin 5, (-α * X - rootTheta3 τ' (α * c) (n + 2)) :=
    (Equiv.prod_comp (Equiv.addRight (2 : Fin 5)) fun m => -α * X - rootTheta3 τ' (α * c) m).symm
  rw [hreidx] at hI
  have hroot : ∀ n : Fin 5, -α * X - rootTheta3 τ' (α * c) (n + 2) =
      (-α) * (X - rootTheta4 τ c n) := fun n => by
    unfold rootTheta3 rootTheta4
    rw [← vParam_eq_uParam_one_vadd]
    ring
  simp_rw [hroot] at hI
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hI
  have hα5 : (-α) ^ 5 = α := by linear_combination -α * hα4
  rw [hα5] at hI
  have hrhs : (-α * X) ^ 5 + 5 * (-α * X) + α * c = α * (X ^ 5 - 5 * X + c) := by
    linear_combination -(α * X ^ 5) * hα4
  rw [hrhs] at hI
  exact mul_left_cancel₀ hα_ne hI

/-! #### Part 3 (Unconditional non-degeneracy on the positive imaginary axis) -/

lemma uDen_and_bringDen_ne_zero_of_s_real (τ : ℍ) (c : ℂ)
    (hoctic : octic c (ellipticModulus τ) = 0) (hc : c ≠ 0)
    (hs_real : ∃ sr : ℝ, (theta3 (nome τ) ^ 2 - C_th τ ^ 2) / (4 * C_th τ ^ 2) = (sr : ℂ)) :
    ∀ n : Fin 5, uDen τ n ≠ 0 ∧ 10 * uParam τ n ^ 2 - 6 * uParam τ n + 1 ≠ 0 := by
  set C := C_th τ
  have hC_ne : C ≠ 0 := C_th_ne_zero τ
  set x := X_th τ / C
  set y := Y_th τ / C
  set s := x * y
  have hs_eq : s = (theta3 (nome τ) ^ 2 - C ^ 2) / (4 * C ^ 2) := by
    have hB := identity_B τ
    have hC' : C_th τ ≠ 0 := hC_ne
    dsimp only [s, x, y, C]
    field_simp [hC']
    linear_combination -hB
  have ht : x ^ 5 + y ^ 5 = s - s ^ 2 + 2 * s ^ 3 := by
    have hD := identity_D τ
    have hC' : C_th τ ≠ 0 := hC_ne
    dsimp only [s, x, y, C]
    field_simp [hC']
    linear_combination hD
  obtain ⟨hc4, hs_ne, h14s_ne, h1ms_ne⟩ := c4_s_identity τ c hoctic
  rw [← hs_eq] at hc4 hs_ne h14s_ne h1ms_ne
  obtain ⟨sr, hsr⟩ := hs_real
  rw [← hs_eq] at hsr
  have h1_4s2_ne : 1 + 4 * s ^ 2 ≠ 0 := by
    rw [hsr]
    have hpos : (0 : ℝ) < 1 + 4 * sr ^ 2 := by nlinarith
    exact_mod_cast hpos.ne'
  have hquad_ne : 1 - 4 * s + 8 * s ^ 2 ≠ 0 := by
    rw [hsr]
    have hpos : (0 : ℝ) < 1 - 4 * sr + 8 * sr ^ 2 := by
      have : 1 - 4 * sr + 8 * sr ^ 2 = 8 * (sr - 1 / 4) ^ 2 + 1 / 2 := by ring
      nlinarith [sq_nonneg (sr - 1 / 4)]
    exact_mod_cast hpos.ne'
  have h22_ne : 1 - 22 * s - 4 * s ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num : 4 ≠ 0), mul_zero] at hc4
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hc) hs_ne)
      (pow_ne_zero 5 h14s_ne)) (pow_ne_zero 5 h1ms_ne) hc4
  let z : Fin 5 → ℂ := fun n => zeta5 ^ (n : ℕ) * x + zeta5 ^ (4 * (n : ℕ)) * y
  let D1 : Fin 5 → ℂ := fun n => 1 + 2 * z n + 2 * z n ^ 2 - 8 * s
  let D2 : Fin 5 → ℂ := fun n => 10 * (z n - 2 * s) ^ 2 - 6 * (z n - 2 * s) * D1 n + D1 n ^ 2
  have hD1_prod_ne : ∏ n : Fin 5, D1 n ≠ 0 := by
    have h := prod_D1_eq x y s rfl ht
    change ∏ n : Fin 5, D1 n = _ at h
    rw [h]
    exact mul_ne_zero (pow_ne_zero 2 h22_ne) hquad_ne
  have hD2_prod_ne : ∏ n : Fin 5, D2 n ≠ 0 := by
    have h := prod_D2_eq x y s rfl ht
    change ∏ n : Fin 5, D2 n = _ at h
    rw [h]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h1_4s2_ne) (pow_ne_zero 2 h22_ne))
      (pow_ne_zero 2 hquad_ne)
  have hD1_ne : ∀ n : Fin 5, D1 n ≠ 0 := fun n =>
    Finset.prod_ne_zero_iff.mp hD1_prod_ne n (Finset.mem_univ n)
  have hD2_ne : ∀ n : Fin 5, D2 n ≠ 0 := fun n =>
    Finset.prod_ne_zero_iff.mp hD2_prod_ne n (Finset.mem_univ n)
  intro n
  have huDen_eq : uDen τ n = 2 * C ^ 2 * D1 n := by
    unfold uDen
    rw [theta3_five_dissection, identity_B]
    change (C + 2 * zeta5 ^ (n : ℕ) * X_th τ + 2 * zeta5 ^ (4 * (n : ℕ)) * Y_th τ) ^ 2 -
      4 * (C ^ 2 + 4 * X_th τ * Y_th τ) + 5 * C ^ 2 = 2 * C ^ 2 * D1 n
    have hX : X_th τ = C * x := by dsimp only [x]; field_simp [hC_ne]
    have hY : Y_th τ = C * y := by dsimp only [y]; field_simp [hC_ne]
    rw [hX, hY]; dsimp only [D1, z, s]; ring
  have huParam_eq : uParam τ n = (z n - 2 * s) / D1 n := by
    unfold uParam
    rw [huDen_eq, theta3_five_dissection, identity_B]
    have hX : X_th τ = C * x := by dsimp only [x]; field_simp [hC_ne]
    have hY : Y_th τ = C * y := by dsimp only [y]; field_simp [hC_ne]
    change ((C + 2 * zeta5 ^ (n : ℕ) * X_th τ + 2 * zeta5 ^ (4 * (n : ℕ)) * Y_th τ) * C -
      (C ^ 2 + 4 * X_th τ * Y_th τ)) / (2 * C ^ 2 * D1 n) = (z n - 2 * s) / D1 n
    rw [hX, hY]; dsimp only [z, s]
    field_simp [hC_ne, hD1_ne n]; ring
  refine ⟨?_, ?_⟩
  · rw [huDen_eq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hC_ne)) (hD1_ne n)
  · rw [huParam_eq]
    have h2 : 10 * ((z n - 2 * s) / D1 n) ^ 2 - 6 * ((z n - 2 * s) / D1 n) + 1 =
        D2 n / D1 n ^ 2 := by
      dsimp only [D2]; field_simp [hD1_ne n]
    rw [h2]
    exact div_ne_zero (hD2_ne n) (pow_ne_zero 2 (hD1_ne n))

lemma theta3_im_eq_zero_of_real {r : ℝ} (hr : |r| < 1) :
    (theta3 (r : ℂ)).im = 0 := by
  unfold theta3
  have hgeom : Summable fun m : ℤ => |r| ^ m.natAbs := by
    let e : Bool × ℕ ≃ ℤ :=
      { toFun := fun p => if p.1 then -((p.2 : ℤ) + 1) else (p.2 : ℤ)
        invFun := fun m => if 0 ≤ m then (false, m.toNat) else (true, (-m - 1).toNat)
        left_inv := fun ⟨b, n⟩ => by
          cases b
          · simp
          · dsimp
            have hneg : ¬ (0 : ℤ) ≤ -((n : ℤ) + 1) := by omega
            rw [if_neg hneg]; congr 1; omega
        right_inv := fun m => by
          dsimp
          by_cases hm : 0 ≤ m
          · rw [if_pos hm]; dsimp; omega
          · rw [if_neg hm]; dsimp; omega }
    rw [← e.summable_iff]
    have hnat : Summable fun n : ℕ => |r| ^ n :=
      summable_geometric_of_lt_one (abs_nonneg r) hr
    have h1 : Summable fun n : ℕ => |r| ^ (e (false, n)).natAbs := by
      simpa [e] using hnat
    have h2 : Summable fun n : ℕ => |r| ^ (e (true, n)).natAbs := by
      have hsucc : Summable fun n : ℕ => |r| ^ (n + 1) :=
        hnat.comp_injective (fun a b h => by omega)
      refine hsucc.congr fun n => ?_
      have he2 : (e (true, n)).natAbs = n + 1 := by
        change (-((n : ℤ) + 1)).natAbs = n + 1
        omega
      rw [he2]
    have hpair : Summable fun p : Bool × ℕ => |r| ^ (e p).natAbs := by
      rw [summable_prod_of_nonneg (fun _ => pow_nonneg (abs_nonneg r) _)]
      refine ⟨fun b => by cases b <;> assumption, ?_⟩
      exact summable_of_hasFiniteSupport (Set.toFinite _)
    exact hpair
  have hsum_norm : Summable fun m : ℤ => ‖(r : ℂ) ^ (m.natAbs ^ 2)‖ := by
    refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_of_le_one (abs_nonneg r) hr.le (Nat.le_self_pow (by norm_num) m.natAbs)
  have hsum : Summable fun m : ℤ => ((r : ℂ) ^ (m.natAbs ^ 2)) := hsum_norm.of_norm
  rw [Complex.im_tsum hsum]
  have hzero : (fun m : ℤ => ((r : ℂ) ^ (m.natAbs ^ 2)).im) = fun _ => 0 := by
    ext m; rw [← Complex.ofReal_pow, Complex.ofReal_im]
  rw [hzero, tsum_zero]

lemma theta2_im_eq_zero_on_imag (y : ℝ) (hy : 0 < y) :
    (theta2 ⟨Complex.I * y, by simpa using hy⟩).im = 0 := by
  unfold theta2
  let τ : ℍ := ⟨Complex.I * y, by simpa using hy⟩
  have hsum := (summable_norm_theta2_term τ).of_norm
  rw [Complex.im_tsum hsum]
  have hzero : (fun m : ℤ => (Complex.exp (Real.pi * Complex.I * ((m : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))).im) =
      fun _ => 0 := by
    ext m
    have harg : Real.pi * Complex.I * ((m : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) =
        ((-Real.pi * ((m : ℝ) + 1 / 2) ^ 2 * y : ℝ) : ℂ) := by
      simp only [τ]; push_cast
      linear_combination (Real.pi * ((m : ℂ) + 1 / 2) ^ 2 * (y : ℂ)) * Complex.I_sq
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_im]
  rw [hzero, tsum_zero]

lemma imag_axis_real_values (y : ℝ) (hy : 0 < y) :
    let τ : ℍ := ⟨Complex.I * y, by simpa using hy⟩
    (∃ kr : ℝ, ellipticModulus τ = (kr : ℂ)) ∧
    (∃ sr : ℝ, (theta3 (nome τ) ^ 2 - C_th τ ^ 2) / (4 * C_th τ ^ 2) = (sr : ℂ)) ∧
    (∃ sr' : ℝ, (theta3 (nome ((1 : ℝ) +ᵥ τ)) ^ 2 - C_th ((1 : ℝ) +ᵥ τ) ^ 2) /
      (4 * C_th ((1 : ℝ) +ᵥ τ) ^ 2) = (sr' : ℂ)) := by
  let τ : ℍ := ⟨Complex.I * y, by simpa using hy⟩
  have hq : nome τ = (Real.exp (-Real.pi * y) : ℂ) := by
    unfold nome
    rw [Complex.ofReal_exp]
    congr 1; simp only [τ]; push_cast
    linear_combination (Real.pi * (y : ℂ)) * Complex.I_sq
  have hq_lt : |Real.exp (-Real.pi * y)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hq5_lt : |Real.exp (-Real.pi * y) ^ 5| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hq_lt (by norm_num)
  have hB_im : (theta3 (nome τ)).im = 0 := by rw [hq]; exact theta3_im_eq_zero_of_real hq_lt
  have hC_im : (C_th τ).im = 0 := by
    unfold C_th; rw [hq, ← Complex.ofReal_pow]; exact theta3_im_eq_zero_of_real hq5_lt
  have hB'_im : (theta3 (nome ((1 : ℝ) +ᵥ τ))).im = 0 := by
    rw [nome_one_vadd, hq, ← Complex.ofReal_neg]
    exact theta3_im_eq_zero_of_real (by rwa [abs_neg])
  have hC'_im : (C_th ((1 : ℝ) +ᵥ τ)).im = 0 := by
    unfold C_th
    rw [nome_one_vadd, hq, ← Complex.ofReal_neg, ← Complex.ofReal_pow]
    exact theta3_im_eq_zero_of_real (by rw [abs_pow, abs_neg]; exact pow_lt_one₀ (abs_nonneg _) hq_lt (by norm_num))
  have h2_im : (theta2 τ).im = 0 := theta2_im_eq_zero_on_imag y hy
  have hofReal : ∀ z : ℂ, z.im = 0 → ∃ r : ℝ, z = (r : ℂ) := fun z hz =>
    ⟨z.re, by apply Complex.ext <;> simp [hz]⟩
  obtain ⟨rB, hrB⟩ := hofReal _ hB_im
  obtain ⟨rC, hrC⟩ := hofReal _ hC_im
  obtain ⟨rB', hrB'⟩ := hofReal _ hB'_im
  obtain ⟨rC', hrC'⟩ := hofReal _ hC'_im
  obtain ⟨r2, hr2⟩ := hofReal _ h2_im
  refine ⟨⟨r2 ^ 2 / rB ^ 2, ?_⟩, ⟨(rB ^ 2 - rC ^ 2) / (4 * rC ^ 2), ?_⟩,
    ⟨(rB' ^ 2 - rC' ^ 2) / (4 * rC' ^ 2), ?_⟩⟩
  · unfold ellipticModulus; rw [hr2, hrB]; push_cast; rfl
  · rw [hrB, hrC]; push_cast; rfl
  · rw [hrB', hrC']; push_cast; rfl

theorem formula_imag_axis (y : ℝ) (hy : 0 < y) (c : ℂ) :
    let τ : ℍ := ⟨Complex.I * y, by simpa using hy⟩
    (octic c (ellipticModulus τ) = 0 → c ≠ 0 →
      ∀ X : ℂ, ∏ n : Fin 5, (X - rootTheta3 τ c n) = X ^ 5 + 5 * X + c) ∧
    (quartic c (ellipticModulus τ) = 0 →
      ∀ X : ℂ, ∏ n : Fin 5, (X - rootTheta4 τ c n) = X ^ 5 - 5 * X + c) := by
  let τ : ℍ := ⟨Complex.I * y, by simpa using hy⟩
  obtain ⟨⟨kr, hkr⟩, hsr, hsr'⟩ := imag_axis_real_values y hy
  refine ⟨fun hoctic hc X => ?_, fun hquartic X => ?_⟩
  · exact formula_I_general τ c hoctic
      (uDen_and_bringDen_ne_zero_of_s_real τ c hoctic hc hsr) X
  · have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, hkr] at hquartic
      unfold quartic at hquartic
      have hpos : (0 : ℝ) < kr ^ 4 + 2 * kr ^ 2 + 1 := by
        have : kr ^ 4 + 2 * kr ^ 2 + 1 = (kr ^ 2 + 1) ^ 2 := by ring
        nlinarith [sq_nonneg kr]
      have h0 : ((kr ^ 4 + 2 * kr ^ 2 + 1 : ℝ) : ℂ) = 0 := by
        push_cast; linear_combination hquartic
      exact hpos.ne' (Complex.ofReal_eq_zero.mp h0)
    let τ' : ℍ := (1 : ℝ) +ᵥ τ
    let α : ℂ := Complex.exp (Real.pi * Complex.I / 4)
    have hα_ne : α ≠ 0 := Complex.exp_ne_zero _
    have hα4 : α ^ 4 = -1 := by
      dsimp only [α]
      rw [← Complex.exp_nat_mul]
      have h : (4 : ℕ) * (Real.pi * Complex.I / 4) = Real.pi * Complex.I := by push_cast; ring
      rw [h, Complex.exp_pi_mul_I]
    have hkm1_ne : ellipticModulus τ ^ 2 - 1 ≠ 0 := by
      unfold ellipticModulus
      rw [div_pow, ← pow_mul, ← pow_mul]
      have h3 := theta3_nome_ne_zero τ
      have h4 := theta4_nome_ne_zero τ
      have hjac := jacobi_identity τ
      intro h0
      have h1 : theta2 τ ^ 4 - theta3 (nome τ) ^ 4 = 0 := by
        have := congrArg (· * theta3 (nome τ) ^ 4) h0
        rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero 4 h3), one_mul, zero_mul] at this
        exact this
      have h40 : theta4 (nome τ) ^ 4 = 0 := by linear_combination hjac - h1
      exact pow_ne_zero 4 h4 h40
    have hoctic' : octic (α * c) (ellipticModulus τ') = 0 := by
      have hrel := octic_quartic_one_vadd_rel τ c α hα4
      rw [hquartic, mul_zero, zero_mul] at hrel
      exact (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 4 hkm1_ne)
    have hden' := uDen_and_bringDen_ne_zero_of_s_real τ' (α * c) hoctic'
      (mul_ne_zero hα_ne hc_ne) hsr'
    have hden : ∀ n : Fin 5, vDen τ n ≠ 0 ∧ 10 * vParam τ n ^ 2 - 6 * vParam τ n + 1 ≠ 0 := fun n => by
      rw [vDen_eq_uDen_one_vadd, vParam_eq_uParam_one_vadd]
      exact hden' (n + 2)
    exact formula_II_general τ c hquartic hden X

end OMA.P_mo_481673

theorem OMA.solution : type_of% @OMA.S_mo_481673.main := by
  refine ⟨OMA.P_mo_481673.formula_I_general, OMA.P_mo_481673.formula_II_general,
    OMA.P_mo_481673.formula_imag_axis, fun τ => ?_⟩
  exact ⟨OMA.P_mo_481673.vParam_eq_uParam_one_vadd τ,
    OMA.P_mo_481673.ellipticModulus_one_vadd_rel τ,
    OMA.P_mo_481673.octic_quartic_one_vadd_rel τ⟩
