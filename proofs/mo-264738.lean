import OMAStatements.S_mo_264738

/-!
Proof of MathOverflow 264738 (Can this nonlinear vector equation be solved analytically?).

We establish the complete sharp dichotomy for `A x + b + diag(c) x^{\circ -1} = 0`:
1. `n = 1`: exact equivalence with the quadratic formula and `solvableByRad ℚ ℝ` over `ℚ`.
2. `n = 2`: every finite-solution rational system with invertible `A` and nonzero diagonal `c`
   eliminates to a nonzero polynomial of degree at most 4; using explicit quadratic, Cardano
   cubic, and Ferrari quartic reductions in `solvableByRad ℚ ℂ`, every coordinate lies in
   `solvableByRad ℚ ℂ`.
3. `n ≥ 3`: an explicit non-negative invertible `n × n` rational matrix `A` (block-diagonal
   with a `3 × 3` core and `I_{n-3}`), `c = 1`, and rational `b` admits a real solution, yet
   every real solution's first coordinate satisfies the irreducible quintic
   `X^5 - 4 X^4 + 3 X^3 + X^2 - 3 X + 1 = 0`, which has exactly 3 real roots and hence full
   Galois group `S₅` (not solvable), so by Abel-Ruffini it lies in neither `solvableByRad ℚ ℝ`
   nor `solvableByRad ℚ ℂ`.
-/

open Polynomial

namespace Mo264738Proof

/-! ### Section 1: Unpacking `IsNonlinearVecSol` and the `n = 1` case -/

lemma isNonlinearVecSol_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b c x : Fin n → ℝ) :
    OMA.S_mo_264738.IsNonlinearVecSol A b c x ↔
      (∀ i, x i ≠ 0) ∧ ∀ i, (A.mulVec x) i + b i + c i * (x i)⁻¹ = 0 := by
  unfold OMA.S_mo_264738.IsNonlinearVecSol
  constructor
  · rintro ⟨hx, heq⟩
    refine ⟨hx, fun i => ?_⟩
    have hi := congr_fun heq i
    simpa [Pi.add_apply, Pi.zero_apply, Matrix.mulVec_diagonal] using hi
  · rintro ⟨hx, heq⟩
    refine ⟨hx, funext fun i => ?_⟩
    simpa [Pi.add_apply, Pi.zero_apply, Matrix.mulVec_diagonal] using heq i

lemma part1_equiv (A : Matrix (Fin 1) (Fin 1) ℝ) (b c x : Fin 1 → ℝ)
    (ha : A 0 0 ≠ 0) (hc : c 0 ≠ 0) :
    OMA.S_mo_264738.IsNonlinearVecSol A b c x ↔
      0 ≤ (b 0) ^ 2 - 4 * A 0 0 * c 0 ∧
        (x 0 = (-b 0 + Real.sqrt ((b 0) ^ 2 - 4 * A 0 0 * c 0)) / (2 * A 0 0) ∨
         x 0 = (-b 0 - Real.sqrt ((b 0) ^ 2 - 4 * A 0 0 * c 0)) / (2 * A 0 0)) := by
  rw [isNonlinearVecSol_iff]
  set a : ℝ := A 0 0
  set b0 : ℝ := b 0
  set c0 : ℝ := c 0
  set x0 : ℝ := x 0
  set Δ : ℝ := b0 ^ 2 - 4 * a * c0
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  constructor
  · rintro ⟨hx, heq⟩
    have hx0 : x0 ≠ 0 := hx 0
    have h0 : a * x0 + b0 + c0 * x0⁻¹ = 0 := by
      have := heq 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_one, a, b0, c0, x0] using this
    have hq : a * x0 ^ 2 + b0 * x0 + c0 = 0 := by
      have hm := congr_arg (· * x0) h0
      simp only [zero_mul] at hm
      have hinv : c0 * x0⁻¹ * x0 = c0 := by field_simp [hx0]
      linear_combination hm - hinv
    have hsq : (2 * a * x0 + b0) ^ 2 = Δ := by
      dsimp only [Δ]
      linear_combination 4 * a * hq
    have hΔ : 0 ≤ Δ := hsq ▸ sq_nonneg (2 * a * x0 + b0)
    refine ⟨hΔ, ?_⟩
    have hsq' : (2 * a * x0 + b0) ^ 2 = (Real.sqrt Δ) ^ 2 := by
      rw [hsq, Real.sq_sqrt hΔ]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hpos | hneg
    · left
      apply eq_div_of_mul_eq h2a
      linear_combination hpos
    · right
      apply eq_div_of_mul_eq h2a
      linear_combination hneg
  · rintro ⟨hΔ, hcases⟩
    have hsq : (2 * a * x0 + b0) ^ 2 = Δ := by
      rcases hcases with hpos | hneg
      · have h1 : 2 * a * x0 + b0 = Real.sqrt Δ := by
          have := (eq_div_iff h2a).mp hpos
          linear_combination this
        rw [h1, Real.sq_sqrt hΔ]
      · have h1 : 2 * a * x0 + b0 = -Real.sqrt Δ := by
          have := (eq_div_iff h2a).mp hneg
          linear_combination this
        rw [h1, neg_sq, Real.sq_sqrt hΔ]
    have h4q : 4 * a * (a * x0 ^ 2 + b0 * x0 + c0) = 0 := by
      dsimp only [Δ] at hsq
      linear_combination hsq
    have hq : a * x0 ^ 2 + b0 * x0 + c0 = 0 := by
      rcases mul_eq_zero.mp h4q with h4a | hq
      · exfalso; exact mul_ne_zero (by norm_num) ha h4a
      · exact hq
    have hx0 : x0 ≠ 0 := by
      intro hz
      rw [hz] at hq
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at hq
      exact hc hq
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      exact hx0
    · intro i
      fin_cases i
      change (A.mulVec x) 0 + b 0 + c 0 * (x 0)⁻¹ = 0
      have hmul : (A.mulVec x) 0 = a * x0 := by
        simp [Matrix.mulVec, dotProduct, a, x0]
      rw [hmul]
      change a * x0 + b0 + c0 * x0⁻¹ = 0
      apply mul_right_cancel₀ hx0
      have hinv : c0 * x0⁻¹ * x0 = c0 := by field_simp [hx0]
      linear_combination hq + hinv

lemma part1_rad (A : Matrix (Fin 1) (Fin 1) ℚ) (b c : Fin 1 → ℚ) (x : Fin 1 → ℝ)
    (hdet : A.det ≠ 0)
    (hsol : OMA.S_mo_264738.IsNonlinearVecSol
      (A.map (Rat.cast : ℚ → ℝ)) (fun i => (b i : ℝ)) (fun i => (c i : ℝ)) x) :
    x 0 ∈ solvableByRad ℚ ℝ := by
  rw [isNonlinearVecSol_iff] at hsol
  rcases hsol with ⟨hx, heq⟩
  have haQ : A 0 0 ≠ 0 := by
    simpa [Matrix.det_fin_one] using hdet
  have ha : (A 0 0 : ℝ) ≠ 0 := by exact_mod_cast haQ
  have hx0 : x 0 ≠ 0 := hx 0
  have h0 : (A 0 0 : ℝ) * x 0 + (b 0 : ℝ) + (c 0 : ℝ) * (x 0)⁻¹ = 0 := by
    have := heq 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_one] using this
  have hq : (A 0 0 : ℝ) * (x 0) ^ 2 + (b 0 : ℝ) * x 0 + (c 0 : ℝ) = 0 := by
    have hm := congr_arg (· * x 0) h0
    simp only [zero_mul] at hm
    have hinv : (c 0 : ℝ) * (x 0)⁻¹ * x 0 = (c 0 : ℝ) := by field_simp [hx0]
    linear_combination hm - hinv
  have hsq : (2 * (A 0 0 : ℝ) * x 0 + (b 0 : ℝ)) ^ 2 =
      (((b 0) ^ 2 - 4 * A 0 0 * c 0 : ℚ) : ℝ) := by
    push_cast
    linear_combination 4 * (A 0 0 : ℝ) * hq
  have hrad : 2 * (A 0 0 : ℝ) * x 0 + (b 0 : ℝ) ∈ solvableByRad ℚ ℝ := by
    apply solvableByRad.rad_mem (n := 2) (by decide)
    rw [hsq]
    exact show algebraMap ℚ ℝ ((b 0) ^ 2 - 4 * A 0 0 * c 0) ∈ solvableByRad ℚ ℝ from
      algebraMap_mem _ _
  have hb_mem : (b 0 : ℝ) ∈ solvableByRad ℚ ℝ := by simp
  have h2a_mem : (2 * (A 0 0 : ℝ)) ∈ solvableByRad ℚ ℝ :=
    mul_mem (ofNat_mem _ 2) (by simp)
  have hx_eq : x 0 = ((2 * (A 0 0 : ℝ) * x 0 + (b 0 : ℝ)) - (b 0 : ℝ)) / (2 * (A 0 0 : ℝ)) := by
    have h2a : 2 * (A 0 0 : ℝ) ≠ 0 := mul_ne_zero two_ne_zero ha
    field_simp [h2a]
    ring
  rw [hx_eq]
  exact div_mem (sub_mem hrad hb_mem) h2a_mem

/-! ### Section 2: Radical solvability of degree `≤ 4` equations in `ℂ` (Cardano and Ferrari) -/

noncomputable abbrev RadC : IntermediateField ℚ ℂ := solvableByRad ℚ ℂ

lemma rat_mem_radC (q : ℚ) : (q : ℂ) ∈ RadC := by simp

lemma exists_sq_eq_complex (w : ℂ) : ∃ s : ℂ, s ^ 2 = w := by
  have hdeg : (X ^ 2 - C w : ℂ[X]).degree ≠ 0 := by
    rw [degree_X_pow_sub_C (by decide : 0 < 2)]
    decide
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (X ^ 2 - C w) hdeg
  exact ⟨s, by simpa [IsRoot, sub_eq_zero] using hs⟩

lemma exists_monic_cubic_root_complex (a b c : ℂ) :
    ∃ m : ℂ, m ^ 3 + a * m ^ 2 + b * m + c = 0 := by
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c : ℂ[X]).natDegree = 3 := by
    compute_degree!
  have hne : (X ^ 3 + C a * X ^ 2 + C b * X + C c : ℂ[X]) ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  have hpos : 0 < (X ^ 3 + C a * X ^ 2 + C b * X + C c : ℂ[X]).degree := by
    rw [degree_eq_natDegree hne, hdeg]
    decide
  obtain ⟨m, hm⟩ := Complex.exists_root hpos
  exact ⟨m, by simpa [IsRoot] using hm⟩

lemma mem_radC_of_linear {a b z : ℂ} (ha : a ∈ RadC) (hb : b ∈ RadC) (ha0 : a ≠ 0)
    (heq : a * z + b = 0) : z ∈ RadC := by
  have hz : z = -b / a := by
    apply eq_div_of_mul_eq ha0
    linear_combination heq
  rw [hz]
  exact div_mem (neg_mem hb) ha

lemma mem_radC_of_quadratic {a b c z : ℂ} (ha : a ∈ RadC) (hb : b ∈ RadC) (hc : c ∈ RadC)
    (ha0 : a ≠ 0) (heq : a * z ^ 2 + b * z + c = 0) : z ∈ RadC := by
  have hsq : (2 * a * z + b) ^ 2 = b ^ 2 - 4 * a * c := by
    linear_combination 4 * a * heq
  have hrad : 2 * a * z + b ∈ RadC := by
    apply solvableByRad.rad_mem (n := 2) (by decide)
    rw [hsq]
    exact sub_mem (pow_mem hb 2) (mul_mem (mul_mem (ofNat_mem RadC 4) ha) hc)
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha0
  have hz : z = ((2 * a * z + b) - b) / (2 * a) := by
    field_simp [h2a]
    ring
  rw [hz]
  exact div_mem (sub_mem hrad hb) (mul_mem (ofNat_mem RadC 2) ha)

lemma mem_radC_of_depressed_cubic {p q y : ℂ} (hp : p ∈ RadC) (hq : q ∈ RadC)
    (heq : y ^ 3 + p * y + q = 0) : y ∈ RadC := by
  by_cases hp0 : p = 0
  · apply solvableByRad.rad_mem (n := 3) (by decide)
    have hy3 : y ^ 3 = -q := by
      rw [hp0, zero_mul, add_zero] at heq
      linear_combination heq
    rw [hy3]
    exact neg_mem hq
  · obtain ⟨w, hw⟩ := exists_sq_eq_complex (y ^ 2 + 4 * p / 3)
    set u : ℂ := (y + w) / 2
    have hu_eq : u ^ 2 - y * u - p / 3 = 0 := by
      dsimp only [u]
      linear_combination hw / 4
    have hu0 : u ≠ 0 := by
      intro h
      rw [h] at hu_eq
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
        zero_sub, neg_eq_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] at hu_eq
      exact hp0 hu_eq
    have hyu : y * u = u ^ 2 - p / 3 := by linear_combination -hu_eq
    have hu3_eq : (1 : ℂ) * (u ^ 3) ^ 2 + q * (u ^ 3) + (-p ^ 3 / 27) = 0 := by
      have hmul : (y * u) ^ 3 + p * u ^ 2 * (y * u) + q * u ^ 3 = 0 := by
        linear_combination u ^ 3 * heq
      rw [hyu] at hmul
      linear_combination hmul
    have hu3_mem : u ^ 3 ∈ RadC :=
      mem_radC_of_quadratic (one_mem RadC) hq
        (div_mem (neg_mem (pow_mem hp 3)) (ofNat_mem RadC 27))
        one_ne_zero hu3_eq
    have hu_mem : u ∈ RadC := solvableByRad.rad_mem (n := 3) (by decide) hu3_mem
    have hy_eq : y = (u ^ 2 - p / 3) / u := (eq_div_iff hu0).mpr hyu
    rw [hy_eq]
    exact div_mem (sub_mem (pow_mem hu_mem 2) (div_mem hp (ofNat_mem RadC 3))) hu_mem

lemma mem_radC_of_cubic {a b c d z : ℂ}
    (ha : a ∈ RadC) (hb : b ∈ RadC) (hc : c ∈ RadC) (hd : d ∈ RadC)
    (ha0 : a ≠ 0) (heq : a * z ^ 3 + b * z ^ 2 + c * z + d = 0) : z ∈ RadC := by
  set b' : ℂ := b / a
  set c' : ℂ := c / a
  set d' : ℂ := d / a
  have hb' : b' ∈ RadC := div_mem hb ha
  have hc' : c' ∈ RadC := div_mem hc ha
  have hd' : d' ∈ RadC := div_mem hd ha
  have hmon : z ^ 3 + b' * z ^ 2 + c' * z + d' = 0 := by
    apply mul_left_cancel₀ ha0
    have h1 : a * b' = b := mul_div_cancel₀ b ha0
    have h2 : a * c' = c := mul_div_cancel₀ c ha0
    have h3 : a * d' = d := mul_div_cancel₀ d ha0
    calc
      a * (z ^ 3 + b' * z ^ 2 + c' * z + d')
          = a * z ^ 3 + (a * b') * z ^ 2 + (a * c') * z + (a * d') := by ring
      _ = a * z ^ 3 + b * z ^ 2 + c * z + d := by rw [h1, h2, h3]
      _ = 0 := heq
      _ = a * 0 := (mul_zero a).symm
  set s : ℂ := b' / 3
  set y : ℂ := z + s
  set p : ℂ := c' - b' ^ 2 / 3
  set q : ℂ := 2 * b' ^ 3 / 27 - b' * c' / 3 + d'
  have hy_eq : y ^ 3 + p * y + q = 0 := by
    dsimp only [y, s, p, q]
    linear_combination hmon
  have hp_mem : p ∈ RadC :=
    sub_mem hc' (div_mem (pow_mem hb' 2) (ofNat_mem RadC 3))
  have hq_mem : q ∈ RadC :=
    add_mem
      (sub_mem
        (div_mem (mul_mem (ofNat_mem RadC 2) (pow_mem hb' 3)) (ofNat_mem RadC 27))
        (div_mem (mul_mem hb' hc') (ofNat_mem RadC 3)))
      hd'
  have hy_mem : y ∈ RadC := mem_radC_of_depressed_cubic hp_mem hq_mem hy_eq
  have hz_eq : z = y - s := by dsimp only [y]; ring
  rw [hz_eq]
  exact sub_mem hy_mem (div_mem hb' (ofNat_mem RadC 3))

lemma mem_radC_of_depressed_quartic {p q r y : ℂ}
    (hp : p ∈ RadC) (hq : q ∈ RadC) (hr : r ∈ RadC)
    (heq : y ^ 4 + p * y ^ 2 + q * y + r = 0) : y ∈ RadC := by
  by_cases hq0 : q = 0
  · have hy2_eq : (1 : ℂ) * (y ^ 2) ^ 2 + p * (y ^ 2) + r = 0 := by
      rw [hq0, zero_mul, add_zero] at heq
      linear_combination heq
    have hy2_mem : y ^ 2 ∈ RadC :=
      mem_radC_of_quadratic (one_mem RadC) hp hr one_ne_zero hy2_eq
    exact solvableByRad.rad_mem (n := 2) (by decide) hy2_mem
  · obtain ⟨m, hm⟩ := exists_monic_cubic_root_complex p ((2 * p ^ 2 - 8 * r) / 8) (-q ^ 2 / 8)
    have hm8 : 8 * m ^ 3 + 8 * p * m ^ 2 + (2 * p ^ 2 - 8 * r) * m + (-q ^ 2) = 0 := by
      linear_combination 8 * hm
    have hm_mem : m ∈ RadC :=
      mem_radC_of_cubic (ofNat_mem RadC 8)
        (mul_mem (ofNat_mem RadC 8) hp)
        (sub_mem (mul_mem (ofNat_mem RadC 2) (pow_mem hp 2)) (mul_mem (ofNat_mem RadC 8) hr))
        (neg_mem (pow_mem hq 2))
        (by norm_num) hm8
    have hm0 : m ≠ 0 := by
      intro h
      rw [h] at hm8
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
        zero_add, neg_eq_zero, sq_eq_zero_iff] at hm8
      exact hq0 hm8
    obtain ⟨s, hs⟩ := exists_sq_eq_complex (2 * m)
    have hs_mem : s ∈ RadC := by
      apply solvableByRad.rad_mem (n := 2) (by decide)
      rw [hs]
      exact mul_mem (ofNat_mem RadC 2) hm_mem
    have hs0 : s ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide)] at hs
      exact mul_ne_zero two_ne_zero hm0 hs.symm
    have hprod :
        (2 * s * (y ^ 2 + p / 2 + m) - (2 * s ^ 2 * y - q)) *
        (2 * s * (y ^ 2 + p / 2 + m) + (2 * s ^ 2 * y - q)) = 0 := by
      calc
        (2 * s * (y ^ 2 + p / 2 + m) - (2 * s ^ 2 * y - q)) *
            (2 * s * (y ^ 2 + p / 2 + m) + (2 * s ^ 2 * y - q))
            = 4 * s ^ 2 * (y ^ 2 + p / 2 + m) ^ 2 - (2 * s ^ 2 * y - q) ^ 2 := by ring
        _ = 4 * (2 * m) * (y ^ 2 + p / 2 + m) ^ 2 - (2 * (2 * m) * y - q) ^ 2 := by rw [hs]
        _ = 8 * m * (y ^ 4 + p * y ^ 2 + q * y + r) +
              (8 * m ^ 3 + 8 * p * m ^ 2 + (2 * p ^ 2 - 8 * r) * m + (-q ^ 2)) := by ring
        _ = 0 := by rw [heq, hm8]; ring
    have h2s_mem : 2 * s ∈ RadC := mul_mem (ofNat_mem RadC 2) hs_mem
    have h2s0 : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hs0
    have h2s2_mem : 2 * s ^ 2 ∈ RadC := mul_mem (ofNat_mem RadC 2) (pow_mem hs_mem 2)
    have hc_base : 2 * s * (p / 2 + m) ∈ RadC :=
      mul_mem h2s_mem (add_mem (div_mem hp (ofNat_mem RadC 2)) hm_mem)
    rcases mul_eq_zero.mp hprod with h1 | h2
    · apply mem_radC_of_quadratic h2s_mem (neg_mem h2s2_mem) (add_mem hc_base hq) h2s0
      linear_combination h1
    · apply mem_radC_of_quadratic h2s_mem h2s2_mem (sub_mem hc_base hq) h2s0
      linear_combination h2

lemma mem_radC_of_quartic {a b c d e z : ℂ}
    (ha : a ∈ RadC) (hb : b ∈ RadC) (hc : c ∈ RadC) (hd : d ∈ RadC) (he : e ∈ RadC)
    (ha0 : a ≠ 0) (heq : a * z ^ 4 + b * z ^ 3 + c * z ^ 2 + d * z + e = 0) : z ∈ RadC := by
  set b' : ℂ := b / a
  set c' : ℂ := c / a
  set d' : ℂ := d / a
  set e' : ℂ := e / a
  have hb' : b' ∈ RadC := div_mem hb ha
  have hc' : c' ∈ RadC := div_mem hc ha
  have hd' : d' ∈ RadC := div_mem hd ha
  have he' : e' ∈ RadC := div_mem he ha
  have hmon : z ^ 4 + b' * z ^ 3 + c' * z ^ 2 + d' * z + e' = 0 := by
    apply mul_left_cancel₀ ha0
    have h1 : a * b' = b := mul_div_cancel₀ b ha0
    have h2 : a * c' = c := mul_div_cancel₀ c ha0
    have h3 : a * d' = d := mul_div_cancel₀ d ha0
    have h4 : a * e' = e := mul_div_cancel₀ e ha0
    calc
      a * (z ^ 4 + b' * z ^ 3 + c' * z ^ 2 + d' * z + e')
          = a * z ^ 4 + (a * b') * z ^ 3 + (a * c') * z ^ 2 + (a * d') * z + (a * e') := by ring
      _ = a * z ^ 4 + b * z ^ 3 + c * z ^ 2 + d * z + e := by rw [h1, h2, h3, h4]
      _ = 0 := heq
      _ = a * 0 := (mul_zero a).symm
  set t : ℂ := b' / 4
  set y : ℂ := z + t
  set p : ℂ := c' - 3 * b' ^ 2 / 8
  set q : ℂ := b' ^ 3 / 8 - b' * c' / 2 + d'
  set r : ℂ := -3 * b' ^ 4 / 256 + c' * b' ^ 2 / 16 - b' * d' / 4 + e'
  have hy_eq : y ^ 4 + p * y ^ 2 + q * y + r = 0 := by
    dsimp only [y, t, p, q, r]
    linear_combination hmon
  have hp_mem : p ∈ RadC :=
    sub_mem hc' (div_mem (mul_mem (ofNat_mem RadC 3) (pow_mem hb' 2)) (ofNat_mem RadC 8))
  have hq_mem : q ∈ RadC :=
    add_mem
      (sub_mem
        (div_mem (pow_mem hb' 3) (ofNat_mem RadC 8))
        (div_mem (mul_mem hb' hc') (ofNat_mem RadC 2)))
      hd'
  have hr_mem : r ∈ RadC :=
    add_mem
      (sub_mem
        (add_mem
          (div_mem (mul_mem (neg_mem (ofNat_mem RadC 3)) (pow_mem hb' 4)) (ofNat_mem RadC 256))
          (div_mem (mul_mem hc' (pow_mem hb' 2)) (ofNat_mem RadC 16)))
        (div_mem (mul_mem hb' hd') (ofNat_mem RadC 4)))
      he'
  have hy_mem : y ∈ RadC := mem_radC_of_depressed_quartic hp_mem hq_mem hr_mem hy_eq
  have hz_eq : z = y - t := by dsimp only [y]; ring
  rw [hz_eq]
  exact sub_mem hy_mem (div_mem hb' (ofNat_mem RadC 4))

/-! ### Section 3: The `n = 2` radical solvability theorem -/

lemma part2_rad (A : Matrix (Fin 2) (Fin 2) ℚ) (b c : Fin 2 → ℚ)
    (hdet : A.det ≠ 0) (hc : ∀ i, c i ≠ 0)
    (hfin : {x : Fin 2 → ℝ |
      OMA.S_mo_264738.IsNonlinearVecSol (A.map (Rat.cast : ℚ → ℝ))
        (fun i => (b i : ℝ)) (fun i => (c i : ℝ)) x}.Finite)
    (x : Fin 2 → ℝ)
    (hsol : OMA.S_mo_264738.IsNonlinearVecSol (A.map (Rat.cast : ℚ → ℝ))
      (fun i => (b i : ℝ)) (fun i => (c i : ℝ)) x) :
    ∀ i, (x i : ℂ) ∈ RadC := by
  rw [isNonlinearVecSol_iff] at hsol
  rcases hsol with ⟨hx, heq⟩
  set a00 : ℚ := A 0 0
  set a01 : ℚ := A 0 1
  set a10 : ℚ := A 1 0
  set a11 : ℚ := A 1 1
  set b0 : ℚ := b 0
  set b1 : ℚ := b 1
  set c0 : ℚ := c 0
  set c1 : ℚ := c 1
  have hdet' : a00 * a11 - a01 * a10 ≠ 0 := by
    simpa [Matrix.det_fin_two, a00, a01, a10, a11] using hdet
  have hc0 : c0 ≠ 0 := hc 0
  have hc1 : c1 ≠ 0 := hc 1
  have hx0R : x 0 ≠ 0 := hx 0
  have hx1R : x 1 ≠ 0 := hx 1
  have hx0C : (x 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0R
  have hx1C : (x 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx1R
  have h0R : (a00 : ℝ) * x 0 + (a01 : ℝ) * x 1 + (b0 : ℝ) + (c0 : ℝ) * (x 0)⁻¹ = 0 := by
    have := heq 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a00, a01, b0, c0] using this
  have h1R : (a10 : ℝ) * x 0 + (a11 : ℝ) * x 1 + (b1 : ℝ) + (c1 : ℝ) * (x 1)⁻¹ = 0 := by
    have := heq 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a10, a11, b1, c1] using this
  have h0qR : (a00 : ℝ) * (x 0) ^ 2 + (a01 : ℝ) * x 0 * x 1 + (b0 : ℝ) * x 0 + (c0 : ℝ) = 0 := by
    have hm := congr_arg (· * x 0) h0R
    simp only [zero_mul] at hm
    have hinv : (c0 : ℝ) * (x 0)⁻¹ * x 0 = (c0 : ℝ) := by field_simp [hx0R]
    linear_combination hm - hinv
  have h1qR : (a10 : ℝ) * x 0 * x 1 + (a11 : ℝ) * (x 1) ^ 2 + (b1 : ℝ) * x 1 + (c1 : ℝ) = 0 := by
    have hm := congr_arg (· * x 1) h1R
    simp only [zero_mul] at hm
    have hinv : (c1 : ℝ) * (x 1)⁻¹ * x 1 = (c1 : ℝ) := by field_simp [hx1R]
    linear_combination hm - hinv
  have h0qC : (a00 : ℂ) * (x 0 : ℂ) ^ 2 + (a01 : ℂ) * (x 0 : ℂ) * (x 1 : ℂ) +
      (b0 : ℂ) * (x 0 : ℂ) + (c0 : ℂ) = 0 := by
    have := congr_arg (Complex.ofReal : ℝ → ℂ) h0qR
    simpa using this
  have h1qC : (a10 : ℂ) * (x 0 : ℂ) * (x 1 : ℂ) + (a11 : ℂ) * (x 1 : ℂ) ^ 2 +
      (b1 : ℂ) * (x 1 : ℂ) + (c1 : ℂ) = 0 := by
    have := congr_arg (Complex.ofReal : ℝ → ℂ) h1qR
    simpa using this
  suffices hboth : (x 0 : ℂ) ∈ RadC ∧ (x 1 : ℂ) ∈ RadC by
    intro i
    fin_cases i
    · exact hboth.1
    · exact hboth.2
  by_cases ha01 : a01 = 0
  · have ha00 : a00 ≠ 0 := by
      intro h; rw [h, ha01] at hdet'; simp at hdet'
    have ha11 : a11 ≠ 0 := by
      intro h; rw [h, ha01] at hdet'; simp at hdet'
    have hx0_mem : (x 0 : ℂ) ∈ RadC := by
      apply mem_radC_of_quadratic (rat_mem_radC a00) (rat_mem_radC b0) (rat_mem_radC c0)
        (by exact_mod_cast ha00)
      rw [ha01] at h0qC
      simpa using h0qC
    have hx1_mem : (x 1 : ℂ) ∈ RadC := by
      apply mem_radC_of_quadratic (rat_mem_radC a11)
        (add_mem (mul_mem (rat_mem_radC a10) hx0_mem) (rat_mem_radC b1))
        (rat_mem_radC c1) (by exact_mod_cast ha11)
      linear_combination h1qC
    exact ⟨hx0_mem, hx1_mem⟩
  · by_cases ha10 : a10 = 0
    · have ha00 : a00 ≠ 0 := by
        intro h; rw [h, ha10] at hdet'; simp at hdet'
      have ha11 : a11 ≠ 0 := by
        intro h; rw [h, ha10] at hdet'; simp at hdet'
      have hx1_mem : (x 1 : ℂ) ∈ RadC := by
        apply mem_radC_of_quadratic (rat_mem_radC a11) (rat_mem_radC b1) (rat_mem_radC c1)
          (by exact_mod_cast ha11)
        rw [ha10] at h1qC
        simpa using h1qC
      have hx0_mem : (x 0 : ℂ) ∈ RadC := by
        apply mem_radC_of_quadratic (rat_mem_radC a00)
          (add_mem (mul_mem (rat_mem_radC a01) hx1_mem) (rat_mem_radC b0))
          (rat_mem_radC c0) (by exact_mod_cast ha00)
        linear_combination h0qC
      exact ⟨hx0_mem, hx1_mem⟩
    · have ha01C : (a01 : ℂ) ≠ 0 := by exact_mod_cast ha01
      have hdenom : (a01 : ℂ) * (x 0 : ℂ) ≠ 0 := mul_ne_zero ha01C hx0C
      have hx1_from_x0 : (x 0 : ℂ) ∈ RadC → (x 1 : ℂ) ∈ RadC := by
        intro hx0m
        have hx1eq : (x 1 : ℂ) =
            -((a00 : ℂ) * (x 0 : ℂ) ^ 2 + (b0 : ℂ) * (x 0 : ℂ) + (c0 : ℂ)) /
              ((a01 : ℂ) * (x 0 : ℂ)) := by
          apply eq_div_of_mul_eq hdenom
          linear_combination h0qC
        rw [hx1eq]
        exact div_mem
          (neg_mem (add_mem (add_mem (mul_mem (rat_mem_radC a00) (pow_mem hx0m 2))
            (mul_mem (rat_mem_radC b0) hx0m)) (rat_mem_radC c0)))
          (mul_mem (rat_mem_radC a01) hx0m)
      set p4 : ℚ := a00 * (a00 * a11 - a01 * a10)
      set p3 : ℚ := 2 * a11 * a00 * b0 - a01 * (a10 * b0 + b1 * a00)
      set p2 : ℚ := a11 * (b0 ^ 2 + 2 * a00 * c0) - a01 * (a10 * c0 + b1 * b0) + c1 * a01 ^ 2
      set p1 : ℚ := 2 * a11 * b0 * c0 - a01 * b1 * c0
      set p0 : ℚ := a11 * c0 ^ 2
      have hpoly : (p4 : ℂ) * (x 0 : ℂ) ^ 4 + (p3 : ℂ) * (x 0 : ℂ) ^ 3 +
          (p2 : ℂ) * (x 0 : ℂ) ^ 2 + (p1 : ℂ) * (x 0 : ℂ) + (p0 : ℂ) = 0 := by
        have hsub : (a01 : ℂ) * (x 0 : ℂ) * (x 1 : ℂ) =
            -((a00 : ℂ) * (x 0 : ℂ) ^ 2 + (b0 : ℂ) * (x 0 : ℂ) + (c0 : ℂ)) := by
          linear_combination h0qC
        have hmul : (a10 : ℂ) * (a01 : ℂ) * (x 0 : ℂ) ^ 2 * ((a01 : ℂ) * (x 0 : ℂ) * (x 1 : ℂ)) +
            (a11 : ℂ) * ((a01 : ℂ) * (x 0 : ℂ) * (x 1 : ℂ)) ^ 2 +
            (b1 : ℂ) * (a01 : ℂ) * (x 0 : ℂ) * ((a01 : ℂ) * (x 0 : ℂ) * (x 1 : ℂ)) +
            (c1 : ℂ) * (a01 : ℂ) ^ 2 * (x 0 : ℂ) ^ 2 = 0 := by
          linear_combination ((a01 : ℂ) * (x 0 : ℂ)) ^ 2 * h1qC
        rw [hsub] at hmul
        dsimp only [p4, p3, p2, p1, p0]
        push_cast
        linear_combination hmul
      suffices hx0m : (x 0 : ℂ) ∈ RadC from ⟨hx0m, hx1_from_x0 hx0m⟩
      by_cases hp4 : p4 ≠ 0
      · exact mem_radC_of_quartic (rat_mem_radC p4) (rat_mem_radC p3) (rat_mem_radC p2)
          (rat_mem_radC p1) (rat_mem_radC p0) (by exact_mod_cast hp4) hpoly
      · push Not at hp4
        by_cases hp3 : p3 ≠ 0
        · rw [hp4] at hpoly
          apply mem_radC_of_cubic (rat_mem_radC p3) (rat_mem_radC p2) (rat_mem_radC p1)
            (rat_mem_radC p0) (by exact_mod_cast hp3)
          simpa using hpoly
        · push Not at hp3
          by_cases hp2 : p2 ≠ 0
          · rw [hp4, hp3] at hpoly
            apply mem_radC_of_quadratic (rat_mem_radC p2) (rat_mem_radC p1) (rat_mem_radC p0)
              (by exact_mod_cast hp2)
            simpa using hpoly
          · push Not at hp2
            by_cases hp1 : p1 ≠ 0
            · rw [hp4, hp3, hp2] at hpoly
              apply mem_radC_of_linear (rat_mem_radC p1) (rat_mem_radC p0)
                (by exact_mod_cast hp1)
              simpa using hpoly
            · push Not at hp1
              exfalso
              have hp0 : p0 = 0 := by
                rw [hp4, hp3, hp2, hp1] at hpoly
                simp only [Rat.cast_zero, zero_mul, add_zero, zero_add] at hpoly
                exact_mod_cast hpoly
              have ha11 : a11 = 0 := by
                have h : a11 * c0 ^ 2 = 0 := hp0
                rcases mul_eq_zero.mp h with h1 | h2
                · exact h1
                · exact absurd (sq_eq_zero_iff.mp h2) hc0
              have ha00 : a00 = 0 := by
                have h : a00 * (a00 * a11 - a01 * a10) = 0 := hp4
                rcases mul_eq_zero.mp h with h1 | h2
                · exact h1
                · exact absurd h2 hdet'
              have hb0 : b0 = 0 := by
                have h : 2 * a11 * a00 * b0 - a01 * (a10 * b0 + b1 * a00) = 0 := hp3
                rw [ha11, ha00] at h
                simp only [mul_zero, zero_mul, zero_sub, add_zero, neg_eq_zero] at h
                rcases mul_eq_zero.mp h with h1 | h2
                · exact absurd h1 ha01
                · rcases mul_eq_zero.mp h2 with h3 | h4
                  · exact absurd h3 ha10
                  · exact h4
              have hb1 : b1 = 0 := by
                have h : 2 * a11 * b0 * c0 - a01 * b1 * c0 = 0 := hp1
                rw [ha11, hb0] at h
                simp only [mul_zero, zero_mul, zero_sub, neg_eq_zero] at h
                rcases mul_eq_zero.mp h with h1 | h2
                · rcases mul_eq_zero.mp h1 with h3 | h4
                  · exact absurd h3 ha01
                  · exact h4
                · exact absurd h2 hc0
              have hrel : c1 * a01 = a10 * c0 := by
                have h : a11 * (b0 ^ 2 + 2 * a00 * c0) - a01 * (a10 * c0 + b1 * b0) +
                    c1 * a01 ^ 2 = 0 := hp2
                rw [ha11, ha00, hb0, hb1] at h
                have hfac : a01 * (c1 * a01 - a10 * c0) = 0 := by linear_combination h
                rcases mul_eq_zero.mp hfac with h1 | h2
                · exact absurd h1 ha01
                · linear_combination h2
              let fam : ℕ → Fin 2 → ℝ := fun k =>
                ![(k : ℝ) + 1, -(c0 : ℝ) / ((a01 : ℝ) * ((k : ℝ) + 1))]
              have hinf : Set.Infinite {y : Fin 2 → ℝ |
                  OMA.S_mo_264738.IsNonlinearVecSol (A.map (Rat.cast : ℚ → ℝ))
                    (fun i => (b i : ℝ)) (fun i => (c i : ℝ)) y} := by
                apply Set.infinite_of_injective_forall_mem (f := fam)
                · intro k₁ k₂ hkk
                  have h0 := congr_fun hkk 0
                  simp only [fam, Matrix.cons_val_zero] at h0
                  have : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
                  exact_mod_cast this
                · intro k
                  rw [Set.mem_ofPred_eq, isNonlinearVecSol_iff]
                  have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
                  have ha01R : (a01 : ℝ) ≠ 0 := by exact_mod_cast ha01
                  have hc0R : (c0 : ℝ) ≠ 0 := by exact_mod_cast hc0
                  have hrelR : (c1 : ℝ) * (a01 : ℝ) = (a10 : ℝ) * (c0 : ℝ) := by
                    exact_mod_cast hrel
                  refine ⟨?_, ?_⟩
                  · intro i
                    fin_cases i
                    · simpa [fam] using hkpos
                    · simp only [fam, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
                      exact div_ne_zero (neg_ne_zero.mpr hc0R) (mul_ne_zero ha01R hkpos)
                  · intro i
                    fin_cases i
                    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
                        fam, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
                      change (a00 : ℝ) * ((k : ℝ) + 1) +
                          (a01 : ℝ) * (-(c0 : ℝ) / ((a01 : ℝ) * ((k : ℝ) + 1))) + (b0 : ℝ) +
                          (c0 : ℝ) * ((k : ℝ) + 1)⁻¹ = 0
                      rw [ha00, hb0]
                      simp only [Rat.cast_zero, zero_mul, zero_add, add_zero]
                      field_simp [ha01R, hkpos]
                      ring
                    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
                        fam, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
                      change (a10 : ℝ) * ((k : ℝ) + 1) +
                          (a11 : ℝ) * (-(c0 : ℝ) / ((a01 : ℝ) * ((k : ℝ) + 1))) + (b1 : ℝ) +
                          (c1 : ℝ) * (-(c0 : ℝ) / ((a01 : ℝ) * ((k : ℝ) + 1)))⁻¹ = 0
                      rw [ha11, hb1]
                      simp only [Rat.cast_zero, zero_mul, add_zero]
                      field_simp [hc0R, ha01R, hkpos]
                      linear_combination -((k : ℝ) + 1) * hrelR
              exact hinf hfin

/-! ### Section 4: The quintic `X^5 - 4 X^4 + 3 X^3 + X^2 - 3 X + 1` and its Galois group `S₅` -/

noncomputable def qPolyZ : ℤ[X] :=
  X ^ 5 - 4 * X ^ 4 + 3 * X ^ 3 + X ^ 2 - 3 * X + 1

noncomputable def qPolyQ : ℚ[X] :=
  qPolyZ.map (Int.castRingHom ℚ)

noncomputable def qPoly2 : (ZMod 2)[X] :=
  qPolyZ.map (Int.castRingHom (ZMod 2))

lemma qPolyQ_eq :
    qPolyQ = X ^ 5 - 4 * X ^ 4 + 3 * X ^ 3 + X ^ 2 - 3 * X + 1 := by
  simp [qPolyQ, qPolyZ]

lemma zmod2_two_poly : (2 : (ZMod 2)[X]) = 0 := by
  rw [← C_ofNat]
  have : (2 : ZMod 2) = 0 := by decide
  rw [this, C_0]

lemma qPoly2_eq :
    qPoly2 = X ^ 5 + X ^ 3 + X ^ 2 + X + 1 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := zmod2_two_poly
  have hmap : qPoly2 = X ^ 5 - 4 * X ^ 4 + 3 * X ^ 3 + X ^ 2 - 3 * X + 1 := by
    simp [qPoly2, qPolyZ]
  rw [hmap]
  have hdiff : (X ^ 5 - 4 * X ^ 4 + 3 * X ^ 3 + X ^ 2 - 3 * X + 1 : (ZMod 2)[X]) -
      (X ^ 5 + X ^ 3 + X ^ 2 + X + 1) =
      2 * (-2 * X ^ 4 + X ^ 3 - 2 * X) := by ring
  rw [h2, zero_mul, sub_eq_zero] at hdiff
  exact hdiff

lemma qPolyZ_natDegree : qPolyZ.natDegree = 5 := by
  unfold qPolyZ
  compute_degree!

lemma qPolyZ_monic : qPolyZ.Monic := by
  rw [Monic, leadingCoeff, qPolyZ_natDegree]
  unfold qPolyZ
  compute_degree!

lemma qPolyQ_natDegree : qPolyQ.natDegree = 5 := by
  rw [qPolyQ_eq]
  compute_degree!

lemma qPoly2_natDegree : qPoly2.natDegree = 5 := by
  rw [qPoly2_eq]
  have h4 : (X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree < (X ^ 5 : (ZMod 2)[X]).natDegree := by
    rw [natDegree_X_pow]
    have hle1 : (X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree ≤
        max (X ^ 3 + X ^ 2 + X : (ZMod 2)[X]).natDegree (1 : (ZMod 2)[X]).natDegree :=
      natDegree_add_le _ _
    have hle2 : (X ^ 3 + X ^ 2 + X : (ZMod 2)[X]).natDegree ≤
        max (X ^ 3 + X ^ 2 : (ZMod 2)[X]).natDegree (X : (ZMod 2)[X]).natDegree :=
      natDegree_add_le _ _
    have hle3 : (X ^ 3 + X ^ 2 : (ZMod 2)[X]).natDegree ≤
        max (X ^ 3 : (ZMod 2)[X]).natDegree (X ^ 2 : (ZMod 2)[X]).natDegree :=
      natDegree_add_le _ _
    simp only [natDegree_X_pow, natDegree_X, natDegree_one] at hle1 hle2 hle3
    omega
  have hassoc : (X ^ 5 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) =
      X ^ 5 + (X ^ 3 + X ^ 2 + X + 1) := by ring
  rw [hassoc, natDegree_add_eq_left_of_natDegree_lt h4, natDegree_X_pow]

lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

lemma qPoly2_eval_ne_zero (a : ZMod 2) : qPoly2.eval a ≠ 0 := by
  rw [qPoly2_eq]
  simp only [eval_add, eval_pow, eval_X, eval_one]
  fin_cases a <;> decide

lemma irreducible_qPoly2 : Irreducible qPoly2 := by
  have hdeg5 : qPoly2.natDegree = 5 := qPoly2_natDegree
  have hne0 : qPoly2 ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdeg5; omega
  have hnotunit : ¬ IsUnit qPoly2 := by
    intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnotunit, fun p q hpq => ?_⟩
  by_contra h
  push Not at h
  rcases h with ⟨hp_nu, hq_nu⟩
  have hp0 : p ≠ 0 := fun h0 => by rw [h0, zero_mul] at hpq; exact hne0 hpq
  have hq0 : q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hpq; exact hne0 hpq
  have hp_pos : 1 ≤ p.natDegree := by
    by_contra h0
    have hdeg0 : p.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hdeg0] at hp_nu hp0
    have hc0 : p.coeff 0 ≠ 0 := by
      intro hc; rw [hc, C_0] at hp0; exact hp0 rfl
    exact hp_nu (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  have hq_pos : 1 ≤ q.natDegree := by
    by_contra h0
    have hdeg0 : q.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hdeg0] at hq_nu hq0
    have hc0 : q.coeff 0 ≠ 0 := by
      intro hc; rw [hc, C_0] at hq0; exact hq0 rfl
    exact hq_nu (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  have hsum : p.natDegree + q.natDegree = 5 := by
    rw [← natDegree_mul hp0 hq0, ← hpq, hdeg5]
  have hsmall : ∃ r : (ZMod 2)[X], r ∣ qPoly2 ∧ (r.natDegree = 1 ∨ r.natDegree = 2) := by
    by_cases hp2 : p.natDegree ≤ 2
    · exact ⟨p, ⟨q, hpq⟩, by omega⟩
    · exact ⟨q, ⟨p, by rw [hpq, mul_comm]⟩, by omega⟩
  rcases hsmall with ⟨r, ⟨s, hrs⟩, hr1 | hr2⟩
  · have hr_ne0 : r ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hr1; omega
    have hrc1 : r.coeff 1 = 1 := by
      have hne : r.coeff 1 ≠ 0 := by
        simpa [leadingCoeff, hr1] using leadingCoeff_ne_zero.mpr hr_ne0
      exact (zmod2_eq_zero_or_one (r.coeff 1)).resolve_left hne
    have hreq : r = X + C (r.coeff 0) := by
      ext n
      match n with
      | 0 => simp
      | 1 => simp [hrc1]
      | n + 2 =>
        have hgt : r.natDegree < n + 2 := by omega
        simp [coeff_eq_zero_of_natDegree_lt hgt, coeff_X]
    have hroot : qPoly2.eval (r.coeff 0) = 0 := by
      set c0 : ZMod 2 := r.coeff 0
      have hev : r.eval c0 = 0 := by
        rw [hreq]
        simp only [eval_add, eval_X, eval_C]
        rcases zmod2_eq_zero_or_one c0 with h0 | h1
        · rw [h0]; decide
        · rw [h1]; decide
      rw [hrs, eval_mul, hev, zero_mul]
    exact qPoly2_eval_ne_zero (r.coeff 0) hroot
  · have hr_ne0 : r ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hr2; omega
    have hrc2 : r.coeff 2 = 1 := by
      have hne : r.coeff 2 ≠ 0 := by
        simpa [leadingCoeff, hr2] using leadingCoeff_ne_zero.mpr hr_ne0
      exact (zmod2_eq_zero_or_one (r.coeff 2)).resolve_left hne
    have hreq : r = X ^ 2 + C (r.coeff 1) * X + C (r.coeff 0) := by
      ext n
      match n with
      | 0 => simp
      | 1 => simp
      | 2 => simp [hrc2]
      | n + 3 =>
        have hgt : r.natDegree < n + 3 := by omega
        simp [coeff_eq_zero_of_natDegree_lt hgt]
    rcases zmod2_eq_zero_or_one (r.coeff 0) with h0 | h0
    · have hev : r.eval 0 = 0 := by rw [hreq, h0]; simp
      have hroot : qPoly2.eval 0 = 0 := by rw [hrs, eval_mul, hev, zero_mul]
      exact qPoly2_eval_ne_zero 0 hroot
    · rcases zmod2_eq_zero_or_one (r.coeff 1) with h1 | h1
      · have hev : r.eval 1 = 0 := by
          rw [hreq, h0, h1]
          simp only [C_0, zero_mul, add_zero, C_1, eval_add, eval_pow, eval_X, eval_one, one_pow]
          decide
        have hroot : qPoly2.eval 1 = 0 := by rw [hrs, eval_mul, hev, zero_mul]
        exact qPoly2_eval_ne_zero 1 hroot
      · have hr_quad : r = X ^ 2 + X + 1 := by
          rw [hreq, h0, h1]; simp
        have hdiv_id : qPoly2 = (X ^ 2 + X + 1) * (X ^ 3 + X ^ 2 + X + 1) + X := by
          rw [qPoly2_eq]
          have h2 : (2 : (ZMod 2)[X]) = 0 := zmod2_two_poly
          have hdiff : (X ^ 5 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) -
              ((X ^ 2 + X + 1) * (X ^ 3 + X ^ 2 + X + 1) + X) =
              2 * (-X ^ 4 - X ^ 3 - X ^ 2 - X) := by ring
          rw [h2, zero_mul, sub_eq_zero] at hdiff
          exact hdiff
        have hdvdX : r ∣ X := by
          refine ⟨s - (X ^ 3 + X ^ 2 + X + 1), ?_⟩
          have heq' : r * s = r * (X ^ 3 + X ^ 2 + X + 1) + X := by
            rw [← hrs, hdiv_id, ← hr_quad]
          linear_combination -heq'
        have hle := Polynomial.natDegree_le_of_dvd hdvdX (X_ne_zero (R := ZMod 2))
        rw [hr2, natDegree_X] at hle
        omega

lemma irreducible_qPolyZ : Irreducible qPolyZ := by
  have hm := qPolyZ_monic
  have h2 := irreducible_qPoly2
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    rw [qPolyZ_natDegree] at this
    omega
  · have hmap : qPoly2 = a.map (Int.castRingHom (ZMod 2)) * b.map (Int.castRingHom (ZMod 2)) := by
      simp only [qPoly2, hab, Polynomial.map_mul]
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      have := congr_arg leadingCoeff hab
      rw [hm.leadingCoeff, leadingCoeff_mul] at this
      exact this.symm
    have ha_lc_unit : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlc⟩
    have hb_lc_unit : IsUnit b.leadingCoeff :=
      isUnit_iff_exists_inv.mpr ⟨a.leadingCoeff, by rw [mul_comm, hlc]⟩
    rcases h2.isUnit_or_isUnit hmap with hua | hub
    · left
      have hdeg0 : (a.map (Int.castRingHom (ZMod 2))).natDegree = 0 :=
        natDegree_eq_zero_of_isUnit hua
      have hne0 : (Int.castRingHom (ZMod 2)) a.leadingCoeff ≠ 0 := by
        intro hz
        have := ha_lc_unit.map (Int.castRingHom (ZMod 2))
        rw [hz] at this
        exact not_isUnit_zero this
      have ha_le : a.natDegree ≤ (a.map (Int.castRingHom (ZMod 2))).natDegree := by
        apply le_natDegree_of_ne_zero
        rw [coeff_map]
        exact hne0
      have ha_deg0 : a.natDegree = 0 := by omega
      have ha_eq : a = C a.leadingCoeff := by
        rw [leadingCoeff, ha_deg0]
        exact eq_C_of_natDegree_eq_zero ha_deg0
      rw [ha_eq]
      exact isUnit_C.mpr ha_lc_unit
    · right
      have hdeg0 : (b.map (Int.castRingHom (ZMod 2))).natDegree = 0 :=
        natDegree_eq_zero_of_isUnit hub
      have hne0 : (Int.castRingHom (ZMod 2)) b.leadingCoeff ≠ 0 := by
        intro hz
        have := hb_lc_unit.map (Int.castRingHom (ZMod 2))
        rw [hz] at this
        exact not_isUnit_zero this
      have hb_le : b.natDegree ≤ (b.map (Int.castRingHom (ZMod 2))).natDegree := by
        apply le_natDegree_of_ne_zero
        rw [coeff_map]
        exact hne0
      have hb_deg0 : b.natDegree = 0 := by omega
      have hb_eq : b = C b.leadingCoeff := by
        rw [leadingCoeff, hb_deg0]
        exact eq_C_of_natDegree_eq_zero hb_deg0
      rw [hb_eq]
      exact isUnit_C.mpr hb_lc_unit

lemma irreducible_qPolyQ : Irreducible qPolyQ := by
  have h : qPolyQ = qPolyZ.map (algebraMap ℤ ℚ) := rfl
  rw [h]
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ) qPolyZ_monic).mp
    irreducible_qPolyZ

def gReal (t : ℝ) : ℝ :=
  t ^ 5 - 4 * t ^ 4 + 3 * t ^ 3 + t ^ 2 - 3 * t + 1

def gpReal (t : ℝ) : ℝ :=
  5 * t ^ 4 - 16 * t ^ 3 + 9 * t ^ 2 + 2 * t - 3

lemma aeval_qPolyQ_real (t : ℝ) : aeval t qPolyQ = gReal t := by
  rw [qPolyQ_eq]
  simp [gReal, map_ofNat]

lemma hasDerivAt_gReal (t : ℝ) : HasDerivAt gReal (gpReal t) t := by
  have h5 : HasDerivAt (fun x : ℝ => x ^ 5) (5 * t ^ 4) t := by
    simpa using hasDerivAt_pow 5 t
  have h4 : HasDerivAt (fun x : ℝ => 4 * x ^ 4) (4 * (4 * t ^ 3)) t :=
    (hasDerivAt_pow 4 t).const_mul 4
  have h3 : HasDerivAt (fun x : ℝ => 3 * x ^ 3) (3 * (3 * t ^ 2)) t :=
    (hasDerivAt_pow 3 t).const_mul 3
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t ^ 1) t := hasDerivAt_pow 2 t
  have h1 : HasDerivAt (fun x : ℝ => 3 * x) (3 * 1) t := (hasDerivAt_id t).const_mul 3
  have h0 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
  have hall := ((((h5.sub h4).add h3).add h2).sub h1).add h0
  have heq : 5 * t ^ 4 - 4 * (4 * t ^ 3) + 3 * (3 * t ^ 2) + 2 * t ^ 1 - 3 * 1 + 0 = gpReal t := by
    dsimp only [gpReal]
    ring
  rw [← heq]
  exact hall

lemma continuous_gReal : Continuous gReal :=
  Differentiable.continuous fun t => (hasDerivAt_gReal t).differentiableAt

lemma gpReal_pos_of_le_neg_half {t : ℝ} (ht : t ≤ -1 / 2) : 0 < gpReal t := by
  set u : ℝ := -t - 1 / 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hid : gpReal t = 5 * u ^ 4 + 26 * u ^ 3 + (81 / 2) * u ^ 2 + (43 / 2) * u + 9 / 16 := by
    dsimp only [gpReal, u]; ring
  rw [hid]
  positivity

lemma gpReal_pos_of_ge_five_halves {t : ℝ} (ht : 5 / 2 ≤ t) : 0 < gpReal t := by
  set u : ℝ := t - 5 / 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hid : gpReal t = 5 * u ^ 4 + 34 * u ^ 3 + (153 / 2) * u ^ 2 + (119 / 2) * u + 57 / 16 := by
    dsimp only [gpReal, u]; ring
  rw [hid]
  positivity

lemma gpReal_neg_on_Icc {t : ℝ} (ht1 : -1 / 4 ≤ t) (ht2 : t ≤ 2) : gpReal t < 0 := by
  by_cases h0 : t ≤ 0
  · set u : ℝ := -t
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : u ≤ 1 / 4 := by dsimp only [u]; linarith
    have hu2 : u ^ 2 ≤ 1 / 16 := by nlinarith
    have hu3 : u ^ 3 ≤ 1 / 64 := by nlinarith
    have hu4 : u ^ 4 ≤ 1 / 256 := by nlinarith
    have hid : -gpReal t = 3 + 2 * u - 9 * u ^ 2 - 16 * u ^ 3 - 5 * u ^ 4 := by
      dsimp only [gpReal, u]; ring
    linarith
  · push Not at h0
    by_cases h1 : t ≤ 1
    · have h1t : 0 ≤ 1 - t := by linarith
      have hid : -gpReal t =
          1 / 2 + (5 / 2) * (1 - t) ^ 4 + 8 * t * (1 - t) ^ 3 +
            2 * t ^ 3 * (1 - t) + (5 / 2) * t ^ 4 := by
        dsimp only [gpReal]; ring
      have hpos : 0 < -gpReal t := by rw [hid]; positivity
      linarith
    · push Not at h1
      set u : ℝ := t - 1
      have hu0 : 0 ≤ u := by dsimp only [u]; linarith
      have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
      have hid : -gpReal t = 3 + 8 * u + u ^ 2 * (1 - u) * (9 + 5 * u) := by
        dsimp only [gpReal, u]; ring
      have hpos : 0 < -gpReal t := by rw [hid]; positivity
      linarith

lemma gReal_pos_on_Icc_neg {t : ℝ} (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ -1 / 4) : 0 < gReal t := by
  set u : ℝ := -t
  have hu1 : 1 / 4 ≤ u := by dsimp only [u]; linarith
  have hu2 : u ≤ 1 / 2 := by dsimp only [u]; linarith
  have hsq : u ^ 2 ≤ 1 / 4 := by nlinarith
  have hcu : u ^ 3 ≤ 1 / 8 := by nlinarith
  have hqu : u ^ 4 ≤ 1 / 16 := by nlinarith
  have hfi : u ^ 5 ≤ 1 / 32 := by nlinarith
  have hid : gReal t = 1 + 3 * u + u ^ 2 - 3 * u ^ 3 - 4 * u ^ 4 - u ^ 5 := by
    dsimp only [gReal, u]; ring
  nlinarith

lemma gReal_neg_on_Icc_pos {t : ℝ} (ht1 : 2 ≤ t) (ht2 : t ≤ 5 / 2) : gReal t < 0 := by
  set u : ℝ := t - 2
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu1 : u ≤ 1 / 2 := by dsimp only [u]; linarith
  have h2 : u ^ 2 ≤ 1 / 4 := by nlinarith
  have h3 : u ^ 3 ≤ 1 / 8 := by nlinarith
  have h4 : u ^ 4 ≤ 1 / 16 := by nlinarith
  have h5 : u ^ 5 ≤ 1 / 32 := by nlinarith
  have hid : gReal t = -9 - 11 * u + 3 * u ^ 2 + 11 * u ^ 3 + 6 * u ^ 4 + u ^ 5 := by
    dsimp only [gReal, u]; ring
  linarith

lemma strictMonoOn_gReal_left : StrictMonoOn gReal (Set.Iic (-1 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _) continuous_gReal.continuousOn
  intro t ht
  rw [(hasDerivAt_gReal t).deriv]
  have hmem : t ∈ Set.Iic (-1 / 2 : ℝ) := interior_subset ht
  exact gpReal_pos_of_le_neg_half hmem

lemma strictAntiOn_gReal_mid : StrictAntiOn gReal (Set.Icc (-1 / 4) 2) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_gReal.continuousOn
  intro t ht
  rw [(hasDerivAt_gReal t).deriv]
  have hmem : t ∈ Set.Icc (-1 / 4 : ℝ) 2 := interior_subset ht
  exact gpReal_neg_on_Icc hmem.1 hmem.2

lemma strictMonoOn_gReal_right : StrictMonoOn gReal (Set.Ici (5 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) continuous_gReal.continuousOn
  intro t ht
  rw [(hasDerivAt_gReal t).deriv]
  have hmem : t ∈ Set.Ici (5 / 2 : ℝ) := interior_subset ht
  exact gpReal_pos_of_ge_five_halves hmem

lemma exists_three_real_roots :
    ∃ r₁ r₂ r₃ : ℝ,
      r₁ ∈ Set.Icc (-1 : ℝ) 0 ∧ gReal r₁ = 0 ∧
      r₂ ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ gReal r₂ = 0 ∧
      r₃ ∈ Set.Icc (2 : ℝ) 3 ∧ gReal r₃ = 0 ∧
      r₁ < r₂ ∧ r₂ < r₃ := by
  have hfm1 : gReal (-1) = -3 := by norm_num [gReal]
  have hf0 : gReal 0 = 1 := by norm_num [gReal]
  have hfhalf : gReal (1 / 2) = -3 / 32 := by norm_num [gReal]
  have hf2 : gReal 2 = -9 := by norm_num [gReal]
  have hf3 : gReal 3 = 1 := by norm_num [gReal]
  have h0_mem1 : (0 : ℝ) ∈ Set.Icc (gReal (-1)) (gReal 0) := by rw [hfm1, hf0]; norm_num
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ :=
    intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) continuous_gReal.continuousOn h0_mem1
  have h0_mem2 : (0 : ℝ) ∈ Set.Icc (gReal (1 / 2)) (gReal 0) := by rw [hfhalf, hf0]; norm_num
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2) continuous_gReal.continuousOn h0_mem2
  have h0_mem3 : (0 : ℝ) ∈ Set.Icc (gReal 2) (gReal 3) := by rw [hf2, hf3]; norm_num
  obtain ⟨r₃, hr₃_mem, hr₃_eq⟩ :=
    intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3) continuous_gReal.continuousOn h0_mem3
  have hr₁_ne0 : r₁ ≠ 0 := by intro h; rw [h, hf0] at hr₁_eq; norm_num at hr₁_eq
  have hr₂_ne0 : r₂ ≠ 0 := by intro h; rw [h, hf0] at hr₂_eq; norm_num at hr₂_eq
  have hr₁_lt : r₁ < 0 := lt_of_le_of_ne hr₁_mem.2 hr₁_ne0
  have hr₂_gt : 0 < r₂ := lt_of_le_of_ne hr₂_mem.1 (Ne.symm hr₂_ne0)
  exact ⟨r₁, r₂, r₃, hr₁_mem, hr₁_eq, hr₂_mem, hr₂_eq, hr₃_mem, hr₃_eq,
    lt_trans hr₁_lt hr₂_gt, by linarith [hr₂_mem.2, hr₃_mem.1]⟩

lemma card_real_roots_le_three : Fintype.card (qPolyQ.rootSet ℝ) ≤ 3 := by
  let classify : qPolyQ.rootSet ℝ → Fin 3 := fun r =>
    if r.1 ≤ -1 / 2 then 0 else if r.1 ≤ 2 then 1 else 2
  have hinj : Function.Injective classify := by
    intro a b hab
    have ha0 : gReal a.1 = 0 := by
      rw [← aeval_qPolyQ_real]
      exact (mem_rootSet.mp a.2).2
    have hb0 : gReal b.1 = 0 := by
      rw [← aeval_qPolyQ_real]
      exact (mem_rootSet.mp b.2).2
    apply Subtype.ext
    dsimp only [classify] at hab
    by_cases ha1 : a.1 ≤ -1 / 2
    · by_cases hb1 : b.1 ≤ -1 / 2
      · exact strictMonoOn_gReal_left.injOn ha1 hb1 (ha0.trans hb0.symm)
      · rw [if_pos ha1, if_neg hb1] at hab
        split_ifs at hab <;> exact absurd hab (by decide)
    · by_cases hb1 : b.1 ≤ -1 / 2
      · rw [if_neg ha1, if_pos hb1] at hab
        split_ifs at hab <;> exact absurd hab (by decide)
      · rw [if_neg ha1, if_neg hb1] at hab
        by_cases ha2 : a.1 ≤ 2
        · by_cases hb2 : b.1 ≤ 2
          · have ha_ge : -1 / 4 ≤ a.1 := by
              by_contra hlt
              push Not at hlt
              have := gReal_pos_on_Icc_neg (le_of_not_ge ha1) hlt.le
              linarith
            have hb_ge : -1 / 4 ≤ b.1 := by
              by_contra hlt
              push Not at hlt
              have := gReal_pos_on_Icc_neg (le_of_not_ge hb1) hlt.le
              linarith
            exact strictAntiOn_gReal_mid.injOn ⟨ha_ge, ha2⟩ ⟨hb_ge, hb2⟩ (ha0.trans hb0.symm)
          · rw [if_pos ha2, if_neg hb2] at hab
            exact absurd hab (by decide)
        · by_cases hb2 : b.1 ≤ 2
          · rw [if_neg ha2, if_pos hb2] at hab
            exact absurd hab (by decide)
          · have ha_ge : 5 / 2 ≤ a.1 := by
              by_contra hlt
              push Not at hlt
              have := gReal_neg_on_Icc_pos (le_of_not_ge ha2) hlt.le
              linarith
            have hb_ge : 5 / 2 ≤ b.1 := by
              by_contra hlt
              push Not at hlt
              have := gReal_neg_on_Icc_pos (le_of_not_ge hb2) hlt.le
              linarith
            exact strictMonoOn_gReal_right.injOn ha_ge hb_ge (ha0.trans hb0.symm)
  calc
    Fintype.card (qPolyQ.rootSet ℝ) ≤ Fintype.card (Fin 3) :=
      Fintype.card_le_of_injective classify hinj
    _ = 3 := Fintype.card_fin 3

lemma three_le_card_real_roots : 3 ≤ Fintype.card (qPolyQ.rootSet ℝ) := by
  obtain ⟨r₁, r₂, r₃, _, hr₁, _, hr₂, _, hr₃, h12, h23⟩ := exists_three_real_roots
  have hne0 : qPolyQ ≠ 0 := irreducible_qPolyQ.ne_zero
  have hm1 : r₁ ∈ qPolyQ.rootSet ℝ := mem_rootSet.mpr ⟨hne0, by rw [aeval_qPolyQ_real]; exact hr₁⟩
  have hm2 : r₂ ∈ qPolyQ.rootSet ℝ := mem_rootSet.mpr ⟨hne0, by rw [aeval_qPolyQ_real]; exact hr₂⟩
  have hm3 : r₃ ∈ qPolyQ.rootSet ℝ := mem_rootSet.mpr ⟨hne0, by rw [aeval_qPolyQ_real]; exact hr₃⟩
  let f : Fin 3 → qPolyQ.rootSet ℝ := ![⟨r₁, hm1⟩, ⟨r₂, hm2⟩, ⟨r₃, hm3⟩]
  have hinj : Function.Injective f := by
    intro i j hij
    have hij' : (f i).1 = (f j).1 := congr_arg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij' ⊢ <;> linarith
  calc
    3 = Fintype.card (Fin 3) := (Fintype.card_fin 3).symm
    _ ≤ Fintype.card (qPolyQ.rootSet ℝ) := Fintype.card_le_of_injective f hinj

lemma card_complex_roots_eq_five : Fintype.card (qPolyQ.rootSet ℂ) = 5 := by
  simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
  rw [Multiset.toFinset_card_of_nodup, ← Splits.natDegree_eq_card_roots, natDegree_map,
    qPolyQ_natDegree]
  · exact IsAlgClosed.splits _
  · exact nodup_roots ((separable_map (algebraMap ℚ ℂ)).mpr irreducible_qPolyQ.separable)

lemma not_isSolvable_qPolyQ_gal : ¬ Group.IsSolvable qPolyQ.Gal := by
  have : Fact ((qPolyQ.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hdeg_prime : qPolyQ.natDegree.Prime := by
    rw [qPolyQ_natDegree]
    exact Nat.prime_five
  have hcardC : Fintype.card (qPolyQ.rootSet ℂ) = 5 := card_complex_roots_eq_five
  have hcardR_le : Fintype.card (qPolyQ.rootSet ℝ) ≤ 3 := card_real_roots_le_three
  have hcardR_ge : 3 ≤ Fintype.card (qPolyQ.rootSet ℝ) := three_le_card_real_roots
  have hbij : Function.Bijective (Polynomial.Gal.galActionHom qPolyQ ℂ) :=
    Polynomial.Gal.galActionHom_bijective_of_prime_degree' irreducible_qPolyQ hdeg_prime
      (by omega) (by omega)
  have h5 : (5 : Cardinal) ≤ Cardinal.mk (qPolyQ.rootSet ℂ) := by
    rw [Cardinal.mk_fintype, hcardC]
    norm_num
  have hns : ¬ Group.IsSolvable (Equiv.Perm (qPolyQ.rootSet ℂ)) :=
    Equiv.Perm.not_isSolvable (qPolyQ.rootSet ℂ) h5
  intro hsol
  exact hns (Group.isSolvable_of_surjective hbij.2)

/-! ### Section 5: Explicit non-negative invertible `n × n` counterexample for all `n ≥ 3` -/

def matA (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j =>
    if i.1 = 0 ∧ j.1 = 0 then 1
    else if i.1 = 0 ∧ j.1 = 1 then 1
    else if i.1 = 1 ∧ j.1 = 1 then 1
    else if i.1 = 1 ∧ j.1 = 2 then 1
    else if i.1 = 2 ∧ j.1 = 0 then 1
    else if 3 ≤ i.1 ∧ i = j then 1
    else 0

def matB (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j =>
    if i.1 = 0 ∧ j.1 = 2 then 1
    else if i.1 = 1 ∧ j.1 = 0 then 1
    else if i.1 = 1 ∧ j.1 = 2 then -1
    else if i.1 = 2 ∧ j.1 = 0 then -1
    else if i.1 = 2 ∧ j.1 = 1 then 1
    else if i.1 = 2 ∧ j.1 = 2 then 1
    else if 3 ≤ i.1 ∧ i = j then 1
    else 0

def vecB (n : ℕ) : Fin n → ℚ := fun i =>
  if i.1 = 0 then -1
  else if i.1 = 1 then 3
  else if i.1 = 2 then 1
  else -2

def vecC (n : ℕ) : Fin n → ℚ := fun _ => 1

lemma matA_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ matA n i j := by
  unfold matA
  simp only [Matrix.of_apply]
  split_ifs <;> norm_num

lemma vecC_pos (n : ℕ) (i : Fin n) : 0 < vecC n i := by
  unfold vecC
  norm_num

lemma matA_mul_matB {n : ℕ} (hn : 3 ≤ n) : matA n * matB n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have hsum_split : ∀ (f : Fin n → ℚ),
      (∀ k : Fin n, 3 ≤ k.1 → f k = 0) →
      ∑ k : Fin n, f k = f i0 + f i1 + f i2 := by
    intro f hf
    have hsub : ({i0, i1, i2} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · have h01 : i0 ≠ i1 := by
        intro h; have := congr_arg Fin.val h; dsimp [i0, i1] at this; omega
      have h02 : i0 ≠ i2 := by
        intro h; have := congr_arg Fin.val h; dsimp [i0, i2] at this; omega
      have h12 : i1 ≠ i2 := by
        intro h; have := congr_arg Fin.val h; dsimp [i1, i2] at this; omega
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      ring
    · intro k _ hk
      apply hf k
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hk0 : k.1 ≠ 0 := fun h => hk.1 (Fin.ext h)
      have hk1 : k.1 ≠ 1 := fun h => hk.2.1 (Fin.ext h)
      have hk2 : k.1 ≠ 2 := fun h => hk.2.2 (Fin.ext h)
      omega
  by_cases hi0 : i.1 = 0
  · rw [hsum_split]
    · simp only [matA, matB, Matrix.of_apply, hi0, i0, i1, i2]
      by_cases hj0 : j.1 = 0
      · have hij : i = j := Fin.ext (by omega)
        simp [hj0, hij]
      · by_cases hj1 : j.1 = 1
        · have hij : i ≠ j := fun h => hj0 (by rw [← h, hi0])
          simp [hj1, hij]
        · by_cases hj2 : j.1 = 2
          · have hij : i ≠ j := fun h => hj0 (by rw [← h, hi0])
            simp [hj2, hij]
          · have hij : i ≠ j := fun h => hj0 (by rw [← h, hi0])
            simp [hj0, hj1, hj2, hij]
    · intro k hk
      simp only [matA, Matrix.of_apply, hi0]
      have hk0 : k.1 ≠ 0 := by omega
      have hk1 : k.1 ≠ 1 := by omega
      simp [hk0, hk1]
  · by_cases hi1 : i.1 = 1
    · rw [hsum_split]
      · simp only [matA, matB, Matrix.of_apply, hi1, i0, i1, i2]
        by_cases hj0 : j.1 = 0
        · have hij : i ≠ j := fun h => by have := congr_arg Fin.val h; omega
          simp [hj0, hij]
        · by_cases hj1 : j.1 = 1
          · have hij : i = j := Fin.ext (by omega)
            simp [hj1, hij]
          · by_cases hj2 : j.1 = 2
            · have hij : i ≠ j := fun h => by have := congr_arg Fin.val h; omega
              simp [hj2, hij]
            · have hij : i ≠ j := fun h => by have := congr_arg Fin.val h; omega
              simp [hj0, hj1, hj2, hij]
      · intro k hk
        simp only [matA, Matrix.of_apply, hi1]
        have hk1 : k.1 ≠ 1 := by omega
        have hk2 : k.1 ≠ 2 := by omega
        simp [hk1, hk2]
    · by_cases hi2 : i.1 = 2
      · rw [hsum_split]
        · simp only [matA, matB, Matrix.of_apply, hi2, i0, i1, i2]
          by_cases hj0 : j.1 = 0
          · have hij : i ≠ j := fun h => by have := congr_arg Fin.val h; omega
            simp [hj0, hij]
          · by_cases hj1 : j.1 = 1
            · have hij : i ≠ j := fun h => by have := congr_arg Fin.val h; omega
              simp [hj1, hij]
            · by_cases hj2 : j.1 = 2
              · have hij : i = j := Fin.ext (by omega)
                simp [hj2, hij]
              · have hij : i ≠ j := fun h => by have := congr_arg Fin.val h; omega
                simp [hj0, hj1, hj2, hij]
        · intro k hk
          simp only [matA, Matrix.of_apply, hi2]
          have hk0 : k.1 ≠ 0 := by omega
          simp [hk0]
      · have hi3 : 3 ≤ i.1 := by omega
        have hterm : ∀ k : Fin n, matA n i k * matB n k j =
            if k = i then (if i = j then 1 else 0) else 0 := by
          intro k
          by_cases hki : k = i
          · subst hki
            simp only [matA, matB, Matrix.of_apply, hi0, hi1, hi2, hi3,
              false_and, true_and, ↓reduceIte, one_mul]
          · have hik : i ≠ k := fun h => hki h.symm
            simp only [hki, ↓reduceIte, matA, Matrix.of_apply, hi0, hi1, hi2, hi3, hik,
              false_and, and_false, zero_mul]
        simp_rw [hterm]
        simp

lemma matA_det_ne_zero {n : ℕ} (hn : 3 ≤ n) : (matA n).det ≠ 0 := by
  intro h0
  have h1 := congr_arg Matrix.det (matA_mul_matB hn)
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
  norm_num at h1

lemma matA_mulVec_eval {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ) :
    ((matA n).map (Rat.cast : ℚ → ℝ)).mulVec x ⟨0, by omega⟩ =
      x ⟨0, by omega⟩ + x ⟨1, by omega⟩ ∧
    ((matA n).map (Rat.cast : ℚ → ℝ)).mulVec x ⟨1, by omega⟩ =
      x ⟨1, by omega⟩ + x ⟨2, by omega⟩ ∧
    ((matA n).map (Rat.cast : ℚ → ℝ)).mulVec x ⟨2, by omega⟩ =
      x ⟨0, by omega⟩ ∧
    ∀ i : Fin n, 3 ≤ i.1 →
      ((matA n).map (Rat.cast : ℚ → ℝ)).mulVec x i = x i := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have := congr_arg Fin.val h; dsimp [i0, i1] at this; omega
  have h02 : i0 ≠ i2 := by
    intro h; have := congr_arg Fin.val h; dsimp [i0, i2] at this; omega
  have h12 : i1 ≠ i2 := by
    intro h; have := congr_arg Fin.val h; dsimp [i1, i2] at this; omega
  have hsum3 : ∀ (f : Fin n → ℝ), (∀ k : Fin n, 3 ≤ k.1 → f k = 0) →
      ∑ k : Fin n, f k = f i0 + f i1 + f i2 := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1, i2} : Finset (Fin n)))]
    · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      ring
    · intro k _ hk
      apply hf k
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hk0 : k.1 ≠ 0 := fun h => hk.1 (Fin.ext h)
      have hk1 : k.1 ≠ 1 := fun h => hk.2.1 (Fin.ext h)
      have hk2 : k.1 ≠ 2 := fun h => hk.2.2 (Fin.ext h)
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [hsum3]
    · simp [matA, i0, i1, i2]
    · intro k hk
      have hk0 : k.1 ≠ 0 := by omega
      have hk1 : k.1 ≠ 1 := by omega
      simp [matA, hk0, hk1]
  · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [hsum3]
    · simp [matA, i0, i1, i2]
    · intro k hk
      have hk1 : k.1 ≠ 1 := by omega
      have hk2 : k.1 ≠ 2 := by omega
      simp [matA, hk1, hk2]
  · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [hsum3]
    · simp [matA, i0, i1, i2]
    · intro k hk
      have hk0 : k.1 ≠ 0 := by omega
      simp [matA, hk0]
  · intro i hi3
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    have hi0 : i.1 ≠ 0 := by omega
    have hi1 : i.1 ≠ 1 := by omega
    have hi2 : i.1 ≠ 2 := by omega
    have hterm : ∀ k : Fin n, (((matA n i k : ℚ) : ℝ) * x k) = if k = i then x i else 0 := by
      intro k
      by_cases hki : k = i
      · subst hki
        simp [matA, hi0, hi1, hi2, hi3]
      · have hik : i ≠ k := fun h => hki h.symm
        simp [matA, hi0, hi1, hi2, hi3, hik, hki]
    simp_rw [hterm]
    simp

lemma quintic_elim_identity {r : ℝ} (hr0 : r ≠ 0) (hr1 : r + 1 ≠ 0) (hrq : r ^ 2 - r + 1 ≠ 0) :
    -(r ^ 2 - r + 1) / r + -(r + 1)⁻¹ + 3 + (-(r ^ 2 - r + 1) / r)⁻¹ =
      -gReal r / (r * (r + 1) * (r ^ 2 - r + 1)) := by
  have hden : r * (r + 1) * (r ^ 2 - r + 1) ≠ 0 := mul_ne_zero (mul_ne_zero hr0 hr1) hrq
  apply (eq_div_iff hden).mpr
  have h1 : (-(r ^ 2 - r + 1) / r) * (r * (r + 1) * (r ^ 2 - r + 1)) =
      -(r ^ 2 - r + 1) ^ 2 * (r + 1) := by
    field_simp [hr0]
  have h2 : (-(r + 1)⁻¹) * (r * (r + 1) * (r ^ 2 - r + 1)) =
      -(r * (r ^ 2 - r + 1)) := by
    field_simp [hr1]
  have h3 : (-(r ^ 2 - r + 1) / r)⁻¹ * (r * (r + 1) * (r ^ 2 - r + 1)) =
      -(r ^ 2 * (r + 1)) := by
    rw [inv_div, div_neg]
    calc
      -(r / (r ^ 2 - r + 1)) * (r * (r + 1) * (r ^ 2 - r + 1))
          = -(r * (r + 1) * (r / (r ^ 2 - r + 1) * (r ^ 2 - r + 1))) := by ring
      _ = -(r ^ 2 * (r + 1)) := by rw [div_mul_cancel₀ _ hrq]; ring
  dsimp only [gReal]
  linear_combination h1 + h2 + h3

lemma exists_real_sol_matA {n : ℕ} (hn : 3 ≤ n) :
    ∃ x : Fin n → ℝ,
      OMA.S_mo_264738.IsNonlinearVecSol ((matA n).map (Rat.cast : ℚ → ℝ))
        (fun i => (vecB n i : ℝ)) (fun i => (vecC n i : ℝ)) x := by
  obtain ⟨_, _, r, _, _, _, _, hr_mem, hr_eq, _, _⟩ := exists_three_real_roots
  have hr0 : r ≠ 0 := by linarith [hr_mem.1]
  have hr1 : r + 1 ≠ 0 := by linarith [hr_mem.1]
  have hrq : r ^ 2 - r + 1 ≠ 0 := by nlinarith [hr_mem.1]
  let y : ℝ := -(r ^ 2 - r + 1) / r
  let z : ℝ := -(r + 1)⁻¹
  have hy0 : y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hrq) hr0
  have hz0 : z ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hr1)
  let x : Fin n → ℝ := fun i =>
    if i.1 = 0 then r
    else if i.1 = 1 then y
    else if i.1 = 2 then z
    else 1
  refine ⟨x, ?_⟩
  rw [isNonlinearVecSol_iff]
  have hx0 : x ⟨0, by omega⟩ = r := by simp [x]
  have hx1 : x ⟨1, by omega⟩ = y := by simp [x]
  have hx2 : x ⟨2, by omega⟩ = z := by simp [x]
  have hb0 : (vecB n ⟨0, by omega⟩ : ℝ) = -1 := by simp [vecB]
  have hb1 : (vecB n ⟨1, by omega⟩ : ℝ) = 3 := by simp [vecB]
  have hb2 : (vecB n ⟨2, by omega⟩ : ℝ) = 1 := by simp [vecB]
  have hmv := matA_mulVec_eval hn x
  refine ⟨?_, ?_⟩
  · intro i
    dsimp only [x]
    split_ifs
    · exact hr0
    · exact hy0
    · exact hz0
    · exact one_ne_zero
  · intro i
    by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi, hmv.1, hx0, hx1, hb0]
      simp only [vecC, Rat.cast_one, one_mul]
      dsimp only [y]
      field_simp [hr0]
      ring
    · by_cases hi1 : i.1 = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hi, hmv.2.1, hx1, hx2, hb1]
        simp only [vecC, Rat.cast_one, one_mul]
        dsimp only [y, z]
        rw [quintic_elim_identity hr0 hr1 hrq, hr_eq, neg_zero, zero_div]
      · by_cases hi2 : i.1 = 2
        · have hi : i = ⟨2, by omega⟩ := Fin.ext hi2
          rw [hi, hmv.2.2.1, hx0, hx2, hb2]
          simp only [vecC, Rat.cast_one, one_mul]
          dsimp only [z]
          rw [inv_neg, inv_inv]
          ring
        · have hi3 : 3 ≤ i.1 := by omega
          rw [hmv.2.2.2 i hi3]
          have hxi : x i = 1 := by simp [x, hi0, hi1, hi2]
          have hbi : vecB n i = -2 := by simp [vecB, hi0, hi1, hi2]
          rw [hxi, hbi]
          simp [vecC]
          norm_num

lemma sol_first_coord_root {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ)
    (hsol : OMA.S_mo_264738.IsNonlinearVecSol ((matA n).map (Rat.cast : ℚ → ℝ))
      (fun i => (vecB n i : ℝ)) (fun i => (vecC n i : ℝ)) x) :
    aeval (x ⟨0, by omega⟩) qPolyQ = 0 := by
  rw [isNonlinearVecSol_iff] at hsol
  rcases hsol with ⟨hx, heq⟩
  have hmv := matA_mulVec_eval hn x
  set r : ℝ := x ⟨0, by omega⟩
  set y : ℝ := x ⟨1, by omega⟩
  set z : ℝ := x ⟨2, by omega⟩
  have hr0 : r ≠ 0 := hx ⟨0, by omega⟩
  have hy0 : y ≠ 0 := hx ⟨1, by omega⟩
  have hz0 : z ≠ 0 := hx ⟨2, by omega⟩
  have hb0 : (vecB n ⟨0, by omega⟩ : ℝ) = -1 := by simp [vecB]
  have hb1 : (vecB n ⟨1, by omega⟩ : ℝ) = 3 := by simp [vecB]
  have hb2 : (vecB n ⟨2, by omega⟩ : ℝ) = 1 := by simp [vecB]
  have heq0 : r + y - 1 + r⁻¹ = 0 := by
    have := heq ⟨0, by omega⟩
    rw [hmv.1, hb0] at this
    simp only [vecC, Rat.cast_one, one_mul] at this
    change r + y + -1 + r⁻¹ = 0 at this
    linarith
  have heq1 : y + z + 3 + y⁻¹ = 0 := by
    have := heq ⟨1, by omega⟩
    rw [hmv.2.1, hb1] at this
    simp only [vecC, Rat.cast_one, one_mul] at this
    exact this
  have heq2 : r + 1 + z⁻¹ = 0 := by
    have := heq ⟨2, by omega⟩
    rw [hmv.2.2.1, hb2] at this
    simp only [vecC, Rat.cast_one, one_mul] at this
    exact this
  have hy_eq : y = -(r ^ 2 - r + 1) / r := by
    apply eq_div_of_mul_eq hr0
    have hm := congr_arg (· * r) heq0
    simp only [zero_mul] at hm
    have hinv : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0
    linear_combination hm - hinv
  have hr1 : r + 1 ≠ 0 := by
    intro h
    rw [h, zero_add] at heq2
    exact inv_ne_zero hz0 heq2
  have hz_eq : z = -(r + 1)⁻¹ := by
    have hzi : z⁻¹ = -(r + 1) := by linarith
    rw [← inv_inv z, hzi, inv_neg]
  have hrq : r ^ 2 - r + 1 ≠ 0 := by
    nlinarith [sq_nonneg (r - 1 / 2)]
  rw [hy_eq, hz_eq, quintic_elim_identity hr0 hr1 hrq] at heq1
  have hden : r * (r + 1) * (r ^ 2 - r + 1) ≠ 0 := mul_ne_zero (mul_ne_zero hr0 hr1) hrq
  have hg0 : gReal r = 0 := by
    have := (div_eq_zero_iff.mp heq1).resolve_right hden
    linarith
  rw [aeval_qPolyQ_real]
  exact hg0

lemma part3_not_rad (n : ℕ) (hn : 3 ≤ n) :
    ∃ (A : Matrix (Fin n) (Fin n) ℚ) (b c : Fin n → ℚ),
      (∀ i j, 0 ≤ A i j) ∧
      A.det ≠ 0 ∧
      (∀ i, 0 < c i) ∧
      (∃ x : Fin n → ℝ,
        OMA.S_mo_264738.IsNonlinearVecSol (A.map (Rat.cast : ℚ → ℝ))
          (fun i => (b i : ℝ)) (fun i => (c i : ℝ)) x) ∧
      (∀ x : Fin n → ℝ,
        OMA.S_mo_264738.IsNonlinearVecSol (A.map (Rat.cast : ℚ → ℝ))
          (fun i => (b i : ℝ)) (fun i => (c i : ℝ)) x →
        x ⟨0, by omega⟩ ∉ solvableByRad ℚ ℝ ∧
          (x ⟨0, by omega⟩ : ℂ) ∉ solvableByRad ℚ ℂ) := by
  refine ⟨matA n, vecB n, vecC n, matA_nonneg n, matA_det_ne_zero hn, vecC_pos n,
    exists_real_sol_matA hn, ?_⟩
  intro x hsol
  have hrootR : aeval (x ⟨0, by omega⟩) qPolyQ = 0 := sol_first_coord_root hn x hsol
  have hrootC : aeval (x ⟨0, by omega⟩ : ℂ) qPolyQ = 0 := by
    rw [show (x ⟨0, by omega⟩ : ℂ) = algebraMap ℝ ℂ (x ⟨0, by omega⟩) from rfl,
      aeval_algebraMap_apply, hrootR, map_zero]
  constructor
  · intro hmem
    exact not_isSolvable_qPolyQ_gal (isSolvable_gal_of_irreducible hmem irreducible_qPolyQ hrootR)
  · intro hmem
    exact not_isSolvable_qPolyQ_gal (isSolvable_gal_of_irreducible hmem irreducible_qPolyQ hrootC)

end Mo264738Proof

theorem OMA.solution : type_of% @OMA.S_mo_264738.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Mo264738Proof.part1_equiv
  · exact Mo264738Proof.part1_rad
  · exact Mo264738Proof.part2_rad
  · exact Mo264738Proof.part3_not_rad
