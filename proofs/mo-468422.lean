import OMAStatements.S_mo_468422
import Mathlib

/-!
# Proof of mo-468422: Bounding h_3(D) by integral points on Mordell elliptic curves

Following Section 4 and Theorem 4.2 of Helfgott and Venkatesh (J. Amer. Math. Soc. 19 (2006),
527-550), we prove the explicit bound with constant C = 5 for every imaginary quadratic field K
(degree 2 over Q and negative discriminant D = NumberField.discr K < 0).

Key steps:
1. Since finrank Q K = 2 and discr K < 0, K has exactly 1 complex place and Minkowski bound
   (2 / pi) * sqrt |D|.
2. Fix a Z-basis b : Basis (Fin 2) Z (O_K). For every alpha in O_K, let T(alpha) be its trace,
   N(alpha) its norm, and v(alpha) = det [b.repr 1; b.repr alpha]. By Algebra.discr_of_matrix_mulVec
   and 2x2 matrix algebra, T(alpha)^2 - 4 * N(alpha) = D * v(alpha)^2.
3. Because D < 0, this implies N(alpha) >= 0, (T, v) is injective on O_K, and v(alpha) = 0 forces
   alpha to be a rational integer.
4. For each nontrivial 3-torsion class c in Cl(O_K)[3], Minkowski gives an integral ideal I in c
   with absNorm I <= (2 / pi) * sqrt |D| and I^3 = (alpha). Unique factorization of ideals in the
   Dedekind domain O_K forces v(alpha) != 0; choosing the sign of alpha makes v(alpha) > 0.
5. Setting delta = 4 * v(alpha), x = 4 * absNorm I, y = 4 * T(alpha) yields an integral point
   (x, y) on y^2 = x^3 + D * delta^2 with 1 <= delta <= 5 * |D|^(1/4), and the map
   c |-> (delta, (x, y)) is injective on Cl(O_K)[3] \ {1}.
-/

open scoped NumberField nonZeroDivisors

namespace OMA.S_mo_468422.Proof

private lemma nrComplexPlaces_eq_one {K : Type} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (hdiscr : NumberField.discr K < 0) :
    NumberField.InfinitePlace.nrComplexPlaces K = 1 := by
  have hrank := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hle : NumberField.InfinitePlace.nrComplexPlaces K ≤ 1 := by omega
  have hsign : (NumberField.discr K).sign = (-1) ^ NumberField.InfinitePlace.nrComplexPlaces K :=
    NumberField.sign_discr K
  have hneg : (NumberField.discr K).sign = -1 := Int.sign_eq_neg_one_of_neg hdiscr
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [h0, pow_zero] at hsign
    omega
  · exact h1

private lemma exists_cube_of_cube_eq_sq {n a : ℕ} (h : n ^ 3 = a ^ 2) :
    ∃ k : ℕ, a = k ^ 3 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨0, by simpa using h.symm⟩
  have hdvd : n ∣ a := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨n, by linarith⟩
  rcases hdvd with ⟨k, rfl⟩
  have hnk : n = k ^ 2 := by
    have hmul : n ^ 2 * n = n ^ 2 * k ^ 2 := by linear_combination h
    exact mul_left_cancel₀ (pow_ne_zero 2 hn) hmul
  exact ⟨k, by rw [hnk]; ring⟩

private lemma ideal_pow_three_inj {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J : Ideal R} (hI : I ≠ 0) (h : I ^ 3 = J ^ 3) : I = J := by
  have hJ : J ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num : 3 ≠ 0)] at h
    exact pow_ne_zero 3 hI h
  have hnf : UniqueFactorizationMonoid.normalizedFactors I =
      UniqueFactorizationMonoid.normalizedFactors J := by
    have h3 : 3 • UniqueFactorizationMonoid.normalizedFactors I =
        3 • UniqueFactorizationMonoid.normalizedFactors J := by
      rw [← UniqueFactorizationMonoid.normalizedFactors_pow,
        ← UniqueFactorizationMonoid.normalizedFactors_pow, h]
    exact (nsmul_right_inj (by norm_num : 3 ≠ 0)).mp h3
  rw [← Ideal.prod_normalizedFactors_eq_self hI, ← Ideal.prod_normalizedFactors_eq_self hJ, hnf]

private lemma trace_sq_sub_four_norm_eq_discr {K : Type} [Field K] [NumberField K]
    (b : Module.Basis (Fin 2) ℤ (𝓞 K)) (α : 𝓞 K) :
    (Algebra.trace ℤ (𝓞 K) α) ^ 2 - 4 * Algebra.norm ℤ α =
      NumberField.discr K * (b.repr 1 0 * b.repr α 1 - b.repr 1 1 * b.repr α 0) ^ 2 := by
  let P : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of ![![b.repr 1 0, b.repr 1 1], ![b.repr α 0, b.repr α 1]]
  have hvec : Matrix.mulVec (P.map (algebraMap ℤ (𝓞 K))) (b : Fin 2 → 𝓞 K) = ![1, α] := by
    funext i
    fin_cases i
    · have h1 := b.sum_repr 1
      rw [Fin.sum_univ_two] at h1
      simpa [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Algebra.smul_def] using h1
    · have hα := b.sum_repr α
      rw [Fin.sum_univ_two] at hα
      simpa [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Algebra.smul_def] using hα
  have hdiscr_mul := Algebra.discr_of_matrix_mulVec (b : Fin 2 → 𝓞 K) P
  rw [hvec, NumberField.discr_eq_discr K b] at hdiscr_mul
  have hPdet : P.det = b.repr 1 0 * b.repr α 1 - b.repr 1 1 * b.repr α 0 := by
    simp [P, Matrix.det_fin_two]
  have hLHS : Algebra.discr ℤ (![1, α] : Fin 2 → 𝓞 K) =
      (Algebra.trace ℤ (𝓞 K) α) ^ 2 - 4 * Algebra.norm ℤ α := by
    rw [Algebra.discr_def, Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one]
    let M : Matrix (Fin 2) (Fin 2) ℤ := Algebra.leftMulMatrix b α
    have htr1 : Algebra.trace ℤ (𝓞 K) (1 : 𝓞 K) = 2 := by
      rw [Algebra.trace_eq_matrix_trace b (1 : 𝓞 K), map_one, Matrix.trace_one, Fintype.card_fin]
      norm_num
    have htrα : Algebra.trace ℤ (𝓞 K) α = M.trace :=
      Algebra.trace_eq_matrix_trace b α
    have hnormα : Algebra.norm ℤ α = M.det :=
      Algebra.norm_eq_matrix_det b α
    have htrα2 : Algebra.trace ℤ (𝓞 K) (α * α) = (M * M).trace := by
      rw [Algebra.trace_eq_matrix_trace b (α * α), map_mul]
    rw [htr1, htrα, hnormα, htrα2]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two]
    ring
  rw [hLHS, hPdet] at hdiscr_mul
  linarith

private lemma encard_biUnion_image_le {α β : Type*} (s : Finset α) (f : α → β → α × β)
    (hf : ∀ a, Function.Injective (f a)) (P : α → Set β) :
    (⋃ a ∈ s, f a '' P a).encard ≤ ∑ a ∈ s, (P a).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hunion : (⋃ x ∈ insert a s, f x '' P x) = (f a '' P a) ∪ (⋃ x ∈ s, f x '' P x) := by
      ext y
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union, exists_prop]
      constructor
      · rintro ⟨x, rfl | hx, hy⟩
        · exact Or.inl hy
        · exact Or.inr ⟨x, hx, hy⟩
      · rintro (hy | ⟨x, hx, hy⟩)
        · exact ⟨a, Or.inl rfl, hy⟩
        · exact ⟨x, Or.inr hx, hy⟩
    rw [hunion]
    calc
      ((f a '' P a) ∪ (⋃ x ∈ s, f x '' P x)).encard
          ≤ (f a '' P a).encard + (⋃ x ∈ s, f x '' P x).encard := Set.encard_union_le _ _
      _ = (P a).encard + (⋃ x ∈ s, f x '' P x).encard := by
          rw [(hf a).encard_image (P a)]
      _ ≤ (P a).encard + ∑ x ∈ s, (P x).encard := by gcongr

end OMA.S_mo_468422.Proof

open OMA.S_mo_468422.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_468422.main := by
  refine ⟨5, by norm_num, fun K _ _ hdeg hdiscr => ?_⟩
  classical
  set D : ℤ := NumberField.discr K with hD_def
  have hD_neg : D < 0 := hdiscr
  have hD_abs_pos : (0 : ℝ) < |(D : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (ne_of_lt hD_neg))
  have hD_abs_eq : |(D : ℝ)| = -(D : ℝ) := abs_of_neg (Int.cast_lt_zero.mpr hD_neg)
  have hrc : NumberField.InfinitePlace.nrComplexPlaces K = 1 :=
    nrComplexPlaces_eq_one hdeg hdiscr
  have hrank_int : Module.finrank ℤ (𝓞 K) = 2 := by
    rw [NumberField.RingOfIntegers.rank, hdeg]
  let b₀ := NumberField.RingOfIntegers.basis K
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = 2 := by
    rw [← Module.finrank_eq_card_basis b₀, hrank_int]
  let b : Module.Basis (Fin 2) ℤ (𝓞 K) := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  let T : 𝓞 K → ℤ := fun α => Algebra.trace ℤ (𝓞 K) α
  let v : 𝓞 K → ℤ := fun α => b.repr 1 0 * b.repr α 1 - b.repr 1 1 * b.repr α 0
  have hid : ∀ α : 𝓞 K, (T α) ^ 2 - 4 * Algebra.norm ℤ α = D * (v α) ^ 2 :=
    fun α => trace_sq_sub_four_norm_eq_discr b α
  have hnorm_nonneg : ∀ α : 𝓞 K, 0 ≤ Algebra.norm ℤ α := by
    intro α
    have h := hid α
    have h1 : D * (v α) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hD_neg) (sq_nonneg _)
    nlinarith [sq_nonneg (T α)]
  have hv_neg : ∀ α : 𝓞 K, v (-α) = -v α := by
    intro α
    simp only [v, map_neg, Finsupp.coe_neg, Pi.neg_apply]
    ring
  have hv_sub : ∀ α β : 𝓞 K, v (α - β) = v α - v β := by
    intro α β
    simp only [v, map_sub, Finsupp.coe_sub, Pi.sub_apply]
    ring
  have hv_int : ∀ m : ℤ, v (m : 𝓞 K) = 0 := by
    intro m
    have hm : (m : 𝓞 K) = m • (1 : 𝓞 K) := by simp
    rw [hm]
    simp only [v, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hT_int : ∀ m : ℤ, T (m : 𝓞 K) = 2 * m := by
    intro m
    have hm : (m : 𝓞 K) = m • (1 : 𝓞 K) := by simp
    have htr1 : Algebra.trace ℤ (𝓞 K) (1 : 𝓞 K) = 2 := by
      rw [Algebra.trace_eq_matrix_trace b (1 : 𝓞 K), map_one, Matrix.trace_one, Fintype.card_fin]
      norm_num
    rw [hm]
    simp only [T, map_zsmul, smul_eq_mul, htr1]
    ring
  have hTv_inj : ∀ α β : 𝓞 K, T α = T β → v α = v β → α = β := by
    intro α β hT hv
    have hT0 : T (α - β) = 0 := by
      simp only [T, map_sub, hT, sub_self]
    have hv0 : v (α - β) = 0 := by
      rw [hv_sub, hv, sub_self]
    have h0 := hid (α - β)
    rw [hT0, hv0] at h0
    have hn0 : Algebra.norm ℤ (α - β) = 0 := by linarith
    have hsub0 : α - β = 0 := (Algebra.norm_eq_zero_iff).mp hn0
    exact sub_eq_zero.mp hsub0
  have hv_zero_imp : ∀ α : 𝓞 K, v α = 0 → ∃ m : ℤ, α = (m : 𝓞 K) := by
    intro α hv0
    have h := hid α
    rw [hv0] at h
    have hsq : (T α) ^ 2 = 4 * Algebra.norm ℤ α := by linarith
    have heven : 2 ∣ T α := by
      have h2sq : (2 : ℤ) ∣ (T α) ^ 2 := ⟨2 * Algebra.norm ℤ α, by linarith⟩
      exact Int.prime_two.dvd_of_dvd_pow h2sq
    rcases heven with ⟨m, hm⟩
    refine ⟨m, hTv_inj α (m : 𝓞 K) ?_ ?_⟩
    · rw [hT_int, hm]
    · rw [hv0, hv_int]
  set B : ℕ := ⌊5 * |(D : ℝ)| ^ (1 / 4 : ℝ)⌋₊ with hB_def
  let S := {c : ClassGroup (𝓞 K) // c ^ 3 = 1}
  let S' := {c : ClassGroup (𝓞 K) // c ^ 3 = 1 ∧ c ≠ 1}
  have hex : ∀ c : S', ∃ (I : (Ideal (𝓞 K))⁰) (α : 𝓞 K),
      ClassGroup.mk0 I = c.1 ∧
      (I : Ideal (𝓞 K)) ^ 3 = Ideal.span {α} ∧
      0 < v α ∧
      4 * (v α).natAbs ∈ Finset.Icc 1 B ∧
      (4 * (Ideal.absNorm (I : Ideal (𝓞 K)) : ℤ), 4 * T α) ∈
        OMA.S_mo_468422.integralPoints (D * (4 * (v α).natAbs : ℤ) ^ 2) := by
    intro c
    obtain ⟨I, hIc, hInorm⟩ := NumberField.exists_ideal_in_class_of_norm_le c.1
    have hM : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (2 / Real.pi) * Real.sqrt |(D : ℝ)| := by
      rw [hrc, hdeg] at hInorm
      have hcalc : (4 / Real.pi) ^ 1 * (((Nat.factorial 2 : ℕ) : ℝ) / (2 : ℝ) ^ 2 *
          Real.sqrt |(D : ℝ)|) = (2 / Real.pi) * Real.sqrt |(D : ℝ)| := by
        norm_num [Nat.factorial]
        ring
      linarith
    have hI3_one : ClassGroup.mk0 (I ^ 3) = 1 := by
      rw [map_pow, hIc, c.2.1]
    have hI3_prin : Submodule.IsPrincipal ((I ^ 3 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) :=
      (ClassGroup.mk0_eq_one_iff (I ^ 3).2).mp hI3_one
    obtain ⟨α₀, hα₀⟩ := hI3_prin
    have hI3_eq : (I : Ideal (𝓞 K)) ^ 3 = Ideal.span {α₀} := by
      simpa only [SubmonoidClass.coe_pow, Submodule.span_singleton_eq_span_singleton] using hα₀
    have hv_ne : v α₀ ≠ 0 := by
      intro hv0
      obtain ⟨m, rfl⟩ := hv_zero_imp α₀ hv0
      have hspan_abs : Ideal.span {(m : 𝓞 K)} = Ideal.span {((m.natAbs : ℕ) : 𝓞 K)} := by
        rcases Int.natAbs_eq m with hm | hm
        · conv_lhs => rw [hm]
          simp
        · conv_lhs => rw [hm]
          simp [Ideal.span_singleton_neg]
      rw [hspan_abs] at hI3_eq
      have hnorm3 : (Ideal.absNorm (I : Ideal (𝓞 K))) ^ 3 = m.natAbs ^ 2 := by
        have h1 : Ideal.absNorm ((I : Ideal (𝓞 K)) ^ 3) =
            Ideal.absNorm (Ideal.span {((m.natAbs : ℕ) : 𝓞 K)}) := congrArg Ideal.absNorm hI3_eq
        rw [map_pow, Ideal.absNorm_span_natCast, hrank_int] at h1
        exact h1
      obtain ⟨k, hk⟩ := exists_cube_of_cube_eq_sq hnorm3
      have hI3_k : (I : Ideal (𝓞 K)) ^ 3 = (Ideal.span {((k : ℕ) : 𝓞 K)}) ^ 3 := by
        rw [hI3_eq, hk, Ideal.span_singleton_pow]
        push_cast
        rfl
      have hI_eq_k : (I : Ideal (𝓞 K)) = Ideal.span {((k : ℕ) : 𝓞 K)} :=
        ideal_pow_three_inj (nonZeroDivisors.coe_ne_zero I) hI3_k
      have hI_prin : Submodule.IsPrincipal (I : Ideal (𝓞 K)) := ⟨⟨((k : ℕ) : 𝓞 K), hI_eq_k⟩⟩
      have hc_one : c.1 = 1 := by
        rw [← hIc]
        exact (ClassGroup.mk0_eq_one_iff I.2).mpr hI_prin
      exact c.2.2 hc_one
    obtain ⟨α, hα_span, hv_pos⟩ : ∃ α : 𝓞 K, (I : Ideal (𝓞 K)) ^ 3 = Ideal.span {α} ∧ 0 < v α := by
      rcases lt_or_gt_of_ne hv_ne with hlt | hgt
      · refine ⟨-α₀, ?_, ?_⟩
        · rw [hI3_eq, Ideal.span_singleton_neg]
        · rw [hv_neg]; linarith
      · exact ⟨α₀, hI3_eq, hgt⟩
    have hnorm_eq : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℤ) ^ 3 = Algebra.norm ℤ α := by
      have h1 : Ideal.absNorm ((I : Ideal (𝓞 K)) ^ 3) = Ideal.absNorm (Ideal.span {α}) :=
        congrArg Ideal.absNorm hα_span
      rw [map_pow, Ideal.absNorm_span_singleton] at h1
      have h2 : ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℤ) ^ 3) = ((Algebra.norm ℤ α).natAbs : ℤ) := by
        exact_mod_cast h1
      rw [h2, Int.natAbs_of_nonneg (hnorm_nonneg α)]
    have hv_nat_coe : ((v α).natAbs : ℤ) = v α := Int.natAbs_of_nonneg (le_of_lt hv_pos)
    have hδ_pos : 1 ≤ 4 * (v α).natAbs := by omega
    have hδ_le : 4 * (v α).natAbs ≤ B := by
      apply Nat.le_floor
      have hidR : ((T α : ℝ)) ^ 2 + |(D : ℝ)| * (v α : ℝ) ^ 2 =
          4 * ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)) ^ 3 := by
        have h := hid α
        rw [← hnorm_eq] at h
        have hR : ((T α : ℝ)) ^ 2 - 4 * ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)) ^ 3 =
            (D : ℝ) * (v α : ℝ) ^ 2 := by exact_mod_cast h
        rw [hD_abs_eq]
        linarith
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hpi_pos : (0 : ℝ) < Real.pi := by linarith
      have hn_nonneg : (0 : ℝ) ≤ Ideal.absNorm (I : Ideal (𝓞 K)) := Nat.cast_nonneg _
      have hstep1 : |(D : ℝ)| * (v α : ℝ) ^ 2 ≤
          4 * ((2 / Real.pi) * Real.sqrt |(D : ℝ)|) ^ 3 := by
        have hcube : ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)) ^ 3 ≤
            ((2 / Real.pi) * Real.sqrt |(D : ℝ)|) ^ 3 :=
          pow_le_pow_left₀ hn_nonneg hM 3
        nlinarith [sq_nonneg (T α : ℝ)]
      have hsqrt3 : (Real.sqrt |(D : ℝ)|) ^ 3 = |(D : ℝ)| * Real.sqrt |(D : ℝ)| := by
        rw [pow_succ, Real.sq_sqrt (le_of_lt hD_abs_pos)]
      have hstep2 : (v α : ℝ) ^ 2 ≤ (32 / Real.pi ^ 3) * Real.sqrt |(D : ℝ)| := by
        have hrewrite : 4 * ((2 / Real.pi) * Real.sqrt |(D : ℝ)|) ^ 3 =
            |(D : ℝ)| * ((32 / Real.pi ^ 3) * Real.sqrt |(D : ℝ)|) := by
          rw [mul_pow, hsqrt3]
          ring
        rw [hrewrite] at hstep1
        exact le_of_mul_le_mul_left hstep1 hD_abs_pos
      have h512 : (512 : ℝ) / Real.pi ^ 3 ≤ 25 := by
        rw [div_le_iff₀ (pow_pos hpi_pos 3)]
        have hpi_cube : (27 : ℝ) < Real.pi ^ 3 := by
          calc
            (27 : ℝ) = (3 : ℝ) ^ 3 := by norm_num
            _ < Real.pi ^ 3 := pow_lt_pow_left₀ hpi3 (by norm_num) (by norm_num)
        nlinarith
      have hδ_real : ((4 * (v α).natAbs : ℕ) : ℝ) = 4 * (v α : ℝ) := by
        push_cast
        have hcast : ((v α).natAbs : ℝ) = (v α : ℝ) := by
          rw [← Int.cast_natCast, hv_nat_coe]
        rw [hcast]
      have hsq_le : ((4 * (v α).natAbs : ℕ) : ℝ) ^ 2 ≤
          (5 * |(D : ℝ)| ^ (1 / 4 : ℝ)) ^ 2 := by
        have hrpow_sq : (|(D : ℝ)| ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt |(D : ℝ)| := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hD_abs_pos)]
          norm_num
        rw [hδ_real, mul_pow (5 : ℝ), hrpow_sq]
        have hsqrt_nonneg : 0 ≤ Real.sqrt |(D : ℝ)| := Real.sqrt_nonneg _
        have h16 : (4 * (v α : ℝ)) ^ 2 ≤ (512 / Real.pi ^ 3) * Real.sqrt |(D : ℝ)| := by
          calc
            (4 * (v α : ℝ)) ^ 2 = 16 * (v α : ℝ) ^ 2 := by ring
            _ ≤ 16 * ((32 / Real.pi ^ 3) * Real.sqrt |(D : ℝ)|) := by linarith
            _ = (512 / Real.pi ^ 3) * Real.sqrt |(D : ℝ)| := by ring
        nlinarith
      have h_rhs_nonneg : 0 ≤ 5 * |(D : ℝ)| ^ (1 / 4 : ℝ) := by positivity
      exact le_of_sq_le_sq hsq_le h_rhs_nonneg
    have hpt : (4 * (Ideal.absNorm (I : Ideal (𝓞 K)) : ℤ), 4 * T α) ∈
        OMA.S_mo_468422.integralPoints (D * (4 * (v α).natAbs : ℤ) ^ 2) := by
      simp only [OMA.S_mo_468422.integralPoints, OMA.S_mo_468422.mordellCurve, Set.mem_ofPred_eq,
        WeierstrassCurve.Affine.equation_iff]
      simp only [zero_mul, add_zero]
      have h := hid α
      rw [← hnorm_eq] at h
      rw [hv_nat_coe]
      linarith
    exact ⟨I, α, hIc, hα_span, hv_pos, Finset.mem_Icc.mpr ⟨hδ_pos, hδ_le⟩, hpt⟩
  choose I_of α_of hIc hI3 hv_pos hδ_mem hpt using hex
  let f : S' → ℕ × (ℤ × ℤ) :=
    fun c => (4 * (v (α_of c)).natAbs, (4 * (Ideal.absNorm (I_of c : Ideal (𝓞 K)) : ℤ), 4 * T (α_of c)))
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ hfeq
    have hδeq : 4 * (v (α_of c₁)).natAbs = 4 * (v (α_of c₂)).natAbs := congrArg Prod.fst hfeq
    have hyeq : 4 * T (α_of c₁) = 4 * T (α_of c₂) := congrArg (fun p => p.2.2) hfeq
    have hv_eq : v (α_of c₁) = v (α_of c₂) := by
      have h1 : (v (α_of c₁)).natAbs = (v (α_of c₂)).natAbs := by omega
      have h2 : ((v (α_of c₁)).natAbs : ℤ) = ((v (α_of c₂)).natAbs : ℤ) := by exact_mod_cast h1
      rwa [Int.natAbs_of_nonneg (le_of_lt (hv_pos c₁)),
        Int.natAbs_of_nonneg (le_of_lt (hv_pos c₂))] at h2
    have hT_eq : T (α_of c₁) = T (α_of c₂) := by omega
    have hα_eq : α_of c₁ = α_of c₂ := hTv_inj (α_of c₁) (α_of c₂) hT_eq hv_eq
    have hI3_eq : (I_of c₁ : Ideal (𝓞 K)) ^ 3 = (I_of c₂ : Ideal (𝓞 K)) ^ 3 := by
      rw [hI3 c₁, hI3 c₂, hα_eq]
    have hI_eq : (I_of c₁ : Ideal (𝓞 K)) = (I_of c₂ : Ideal (𝓞 K)) :=
      ideal_pow_three_inj (nonZeroDivisors.coe_ne_zero (I_of c₁)) hI3_eq
    have hI_sub : I_of c₁ = I_of c₂ := Subtype.ext hI_eq
    exact Subtype.ext (by rw [← hIc c₁, ← hIc c₂, hI_sub])
  let U : Set (ℕ × (ℤ × ℤ)) :=
    ⋃ δ ∈ Finset.Icc 1 B,
      (fun p : ℤ × ℤ => (δ, p)) '' OMA.S_mo_468422.integralPoints (D * (δ : ℤ) ^ 2)
  have hf_mem : ∀ c : S', f c ∈ U := by
    intro c
    simp only [U, Set.mem_iUnion, Set.mem_image, exists_prop]
    refine ⟨4 * (v (α_of c)).natAbs, hδ_mem c,
      (4 * (Ideal.absNorm (I_of c : Ideal (𝓞 K)) : ℤ), 4 * T (α_of c)), ?_, rfl⟩
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hpt c
  have hS'_le : ENat.card S' ≤ ∑ δ ∈ Finset.Icc 1 B,
      (OMA.S_mo_468422.integralPoints (D * (δ : ℤ) ^ 2)).encard := by
    let f' : S' → U := fun c => ⟨f c, hf_mem c⟩
    have hf'_inj : Function.Injective f' := fun c₁ c₂ h =>
      hf_inj (congrArg Subtype.val h)
    calc
      ENat.card S' ≤ ENat.card U := ENat.card_le_card_of_injective hf'_inj
      _ = U.encard := ENat.card_coe_set_eq U
      _ ≤ ∑ δ ∈ Finset.Icc 1 B, (OMA.S_mo_468422.integralPoints (D * (δ : ℤ) ^ 2)).encard :=
        encard_biUnion_image_le (Finset.Icc 1 B)
          (fun δ p => (δ, p))
          (fun δ p₁ p₂ h => congrArg Prod.snd h)
          (fun δ => OMA.S_mo_468422.integralPoints (D * (δ : ℤ) ^ 2))
  let g : S → Option S' := fun c =>
    if h : c.1 = 1 then none else some ⟨c.1, c.2, h⟩
  have hg_inj : Function.Injective g := by
    intro c₁ c₂ h
    by_cases h1 : c₁.1 = 1 <;> by_cases h2 : c₂.1 = 1
    · exact Subtype.ext (by rw [h1, h2])
    · simp [g, h1, h2] at h
    · simp [g, h1, h2] at h
    · simp only [g, h1, h2, ↓reduceDIte, Option.some.injEq] at h
      exact Subtype.ext (congrArg (fun x : S' => x.1) h)
  have hfinS : Finite S := inferInstance
  have hfinS' : Finite S' := inferInstance
  have hS_le_nat : Nat.card S ≤ 1 + Nat.card S' := by
    let _ : Fintype S' := Fintype.ofFinite S'
    have h1 : Nat.card S ≤ Nat.card (Option S') := Nat.card_le_card_of_injective g hg_inj
    have hopt : Nat.card (Option S') = Nat.card S' + 1 := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]
    omega
  have hh3_le : (OMA.S_mo_468422.h3 K : ℕ∞) ≤ 1 + ENat.card S' := by
    rw [OMA.S_mo_468422.h3, ENat.card_eq_coe_natCard S']
    exact_mod_cast hS_le_nat
  exact hh3_le.trans (by gcongr)
