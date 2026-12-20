import OMAStatements.S_mo_239171

namespace OMA.Proof_mo_239171

noncomputable section

open OMA.S_mo_239171 MvPolynomial
open scoped Classical

/-! ## Section 1: Ideal Characterizations, Comaximality, Domain, and Finite Type -/

private lemma inV_span_iff {F : Type} [Field F] (s : Set P6) (x : Fin 6 → F) :
    InV (Ideal.span s) x ↔ ∀ f ∈ s, MvPolynomial.eval₂ (Int.castRingHom F) x f = 0 := by
  let φ : P6 →+* F := MvPolynomial.eval₂Hom (Int.castRingHom F) x
  have h1 : InV (Ideal.span s) x ↔ Ideal.span s ≤ RingHom.ker φ := Iff.rfl
  rw [h1, Ideal.span_le]
  rfl

private lemma inW_span_iff {F : Type} [Field F] (s : Set P4) (w : Fin 4 → F) :
    InW (Ideal.span s) w ↔ ∀ g ∈ s, MvPolynomial.eval₂ (Int.castRingHom F) w g = 0 := by
  let φ : P4 →+* F := MvPolynomial.eval₂Hom (Int.castRingHom F) w
  have h1 : InW (Ideal.span s) w ↔ Ideal.span s ≤ RingHom.ker φ := Iff.rfl
  rw [h1, Ideal.span_le]
  rfl

private lemma eval_vT {F : Type} [Field F] (x : Fin 6 → F) :
    MvPolynomial.eval₂ (Int.castRingHom F) x vT = x 0 := by simp [vT]
private lemma eval_vA {F : Type} [Field F] (x : Fin 6 → F) :
    MvPolynomial.eval₂ (Int.castRingHom F) x vA = x 1 := by simp [vA]
private lemma eval_vB {F : Type} [Field F] (x : Fin 6 → F) :
    MvPolynomial.eval₂ (Int.castRingHom F) x vB = x 2 := by simp [vB]
private lemma eval_vU {F : Type} [Field F] (x : Fin 6 → F) :
    MvPolynomial.eval₂ (Int.castRingHom F) x vU = x 3 := by simp [vU]
private lemma eval_vZ1 {F : Type} [Field F] (x : Fin 6 → F) :
    MvPolynomial.eval₂ (Int.castRingHom F) x vZ1 = x 4 := by simp [vZ1]
private lemma eval_vZ2 {F : Type} [Field F] (x : Fin 6 → F) :
    MvPolynomial.eval₂ (Int.castRingHom F) x vZ2 = x 5 := by simp [vZ2]

private lemma eval_wT {F : Type} [Field F] (w : Fin 4 → F) :
    MvPolynomial.eval₂ (Int.castRingHom F) w wT = w 0 := by simp [wT]
private lemma eval_wA {F : Type} [Field F] (w : Fin 4 → F) :
    MvPolynomial.eval₂ (Int.castRingHom F) w wA = w 1 := by simp [wA]
private lemma eval_wB {F : Type} [Field F] (w : Fin 4 → F) :
    MvPolynomial.eval₂ (Int.castRingHom F) w wB = w 2 := by simp [wB]
private lemma eval_wU {F : Type} [Field F] (w : Fin 4 → F) :
    MvPolynomial.eval₂ (Int.castRingHom F) w wU = w 3 := by simp [wU]

private lemma inV_S2_iff {F : Type} [Field F] (x : Fin 6 → F) :
    InV I_S2 x ↔
      2 * x 0 - 1 = 0 ∧
      x 2 ^ 2 - x 1 ^ 3 - 4 * x 1 = 0 ∧
      x 4 ^ 2 - x 1 * (x 3 ^ 3 - x 3) = 0 ∧
      x 5 ^ 2 - (x 1 ^ 2 + 4) * (x 3 ^ 3 - x 3) = 0 ∧
      x 2 * x 4 - x 1 * x 5 = 0 ∧
      (x 1 ^ 2 + 4) * x 4 - x 2 * x 5 = 0 := by
  rw [I_S2, inV_span_iff]
  simp [eval_vT, eval_vA, eval_vB, eval_vU, eval_vZ1, eval_vZ2]

private lemma inV_E2_iff {F : Type} [Field F] (x : Fin 6 → F) :
    InV I_E2 x ↔
      2 * x 0 - 1 = 0 ∧
      x 1 = 0 ∧
      x 2 - 1 = 0 ∧
      x 5 = 0 ∧
      x 4 ^ 2 - (x 3 ^ 3 - x 3) = 0 := by
  rw [I_E2, inV_span_iff]
  simp [eval_vT, eval_vA, eval_vB, eval_vU, eval_vZ1, eval_vZ2]

private lemma inV_S3_iff {F : Type} [Field F] (x : Fin 6 → F) :
    InV I_S3 x ↔
      (2 : F) = 0 ∧
      x 0 ^ 2 + x 0 + 1 = 0 ∧
      x 2 ^ 2 + x 2 - x 1 ^ 3 - 1 = 0 ∧
      x 4 ^ 3 - (x 2 ^ 2 + x 0 ^ 2) * (x 3 ^ 2 + x 3) = 0 ∧
      x 5 ^ 3 - (x 2 ^ 2 + x 0) ^ 2 * (x 3 ^ 2 + x 3) = 0 ∧
      (x 2 ^ 2 + x 0) * x 4 - x 1 ^ 2 * x 5 = 0 ∧
      (x 2 ^ 2 + x 0 ^ 2) * x 5 - x 1 ^ 4 * x 4 = 0 := by
  rw [I_S3, inV_span_iff]
  simp [eval_vT, eval_vA, eval_vB, eval_vU, eval_vZ1, eval_vZ2]

private lemma inV_E3_iff {F : Type} [Field F] (x : Fin 6 → F) :
    InV I_E3 x ↔
      (2 : F) = 0 ∧
      x 0 ^ 2 + x 0 + 1 = 0 ∧
      x 1 = 0 ∧
      x 2 = 0 ∧
      x 5 = 0 ∧
      x 4 ^ 3 - (x 3 ^ 2 + x 3) = 0 := by
  rw [I_E3, inV_span_iff]
  simp [eval_vT, eval_vA, eval_vB, eval_vU, eval_vZ1, eval_vZ2]

private lemma inW_W1_iff {F : Type} [Field F] (w : Fin 4 → F) :
    InW I_W1 w ↔ 2 * w 0 - 1 = 0 ∧ w 2 ^ 2 - w 1 ^ 3 - 4 * w 1 = 0 := by
  rw [I_W1, inW_span_iff]
  simp [eval_wT, eval_wA, eval_wB]

private lemma inW_W2_iff {F : Type} [Field F] (w : Fin 4 → F) :
    InW I_W2 w ↔ 2 * w 0 - 1 = 0 ∧ w 1 = 0 ∧ w 2 - 1 = 0 := by
  rw [I_W2, inW_span_iff]
  simp [eval_wT, eval_wA, eval_wB]

private lemma inW_W3_iff {F : Type} [Field F] (w : Fin 4 → F) :
    InW I_W3 w ↔ (2 : F) = 0 ∧ w 0 ^ 2 + w 0 + 1 = 0 ∧ w 2 ^ 2 + w 2 - w 1 ^ 3 - 1 = 0 := by
  rw [I_W3, inW_span_iff]
  simp [eval_wT, eval_wA, eval_wB]

private lemma inW_W4_iff {F : Type} [Field F] (w : Fin 4 → F) :
    InW I_W4 w ↔ (2 : F) = 0 ∧ w 0 ^ 2 + w 0 + 1 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := by
  rw [I_W4, inW_span_iff]
  simp [eval_wT, eval_wA, eval_wB]

private lemma disjoint_V {F : Type} [Field F] (x : Fin 6 → F) :
    ¬ (InV I_S2 x ∧ InV I_E2 x) ∧ ¬ (InV I_S2 x ∧ InV I_S3 x) ∧
    ¬ (InV I_S2 x ∧ InV I_E3 x) ∧ ¬ (InV I_E2 x ∧ InV I_S3 x) ∧
    ¬ (InV I_E2 x ∧ InV I_E3 x) ∧ ¬ (InV I_S3 x ∧ InV I_E3 x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    rw [inV_S2_iff] at h1; rw [inV_E2_iff] at h2
    have hb : x 2 = 1 := sub_eq_zero.mp h2.2.2.1
    have h0 := h1.2.1
    rw [h2.2.1, hb] at h0
    norm_num at h0
  · rintro ⟨h1, h2⟩
    rw [inV_S2_iff] at h1; rw [inV_S3_iff] at h2
    have h0 := h1.1
    rw [h2.1] at h0
    norm_num at h0
  · rintro ⟨h1, h2⟩
    rw [inV_S2_iff] at h1; rw [inV_E3_iff] at h2
    have h0 := h1.1
    rw [h2.1] at h0
    norm_num at h0
  · rintro ⟨h1, h2⟩
    rw [inV_E2_iff] at h1; rw [inV_S3_iff] at h2
    have h0 := h1.1
    rw [h2.1] at h0
    norm_num at h0
  · rintro ⟨h1, h2⟩
    rw [inV_E2_iff] at h1; rw [inV_E3_iff] at h2
    have h0 := h1.1
    rw [h2.1] at h0
    norm_num at h0
  · rintro ⟨h1, h2⟩
    rw [inV_S3_iff] at h1; rw [inV_E3_iff] at h2
    have h0 := h1.2.2.1
    rw [h2.2.2.1, h2.2.2.2.1] at h0
    norm_num at h0

private lemma disjoint_W {F : Type} [Field F] (w : Fin 4 → F) :
    ¬ (InW I_W1 w ∧ InW I_W2 w) ∧ ¬ (InW I_W1 w ∧ InW I_W3 w) ∧
    ¬ (InW I_W1 w ∧ InW I_W4 w) ∧ ¬ (InW I_W2 w ∧ InW I_W3 w) ∧
    ¬ (InW I_W2 w ∧ InW I_W4 w) ∧ ¬ (InW I_W3 w ∧ InW I_W4 w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    rw [inW_W1_iff] at h1; rw [inW_W2_iff] at h2
    have hb : w 2 = 1 := sub_eq_zero.mp h2.2.2
    have h0 := h1.2
    rw [h2.2.1, hb] at h0
    norm_num at h0
  · rintro ⟨h1, h2⟩
    rw [inW_W1_iff] at h1; rw [inW_W3_iff] at h2
    have h0 := h1.1; rw [h2.1] at h0; norm_num at h0
  · rintro ⟨h1, h2⟩
    rw [inW_W1_iff] at h1; rw [inW_W4_iff] at h2
    have h0 := h1.1; rw [h2.1] at h0; norm_num at h0
  · rintro ⟨h1, h2⟩
    rw [inW_W2_iff] at h1; rw [inW_W3_iff] at h2
    have h0 := h1.1; rw [h2.1] at h0; norm_num at h0
  · rintro ⟨h1, h2⟩
    rw [inW_W2_iff] at h1; rw [inW_W4_iff] at h2
    have h0 := h1.1; rw [h2.1] at h0; norm_num at h0
  · rintro ⟨h1, h2⟩
    rw [inW_W3_iff] at h1; rw [inW_W4_iff] at h2
    have h0 := h1.2.2; rw [h2.2.2.1, h2.2.2.2] at h0; norm_num at h0

private lemma isCoprime_of_one_mem_sup {I J : Ideal P6} (h : (1 : P6) ∈ I ⊔ J) :
    IsCoprime I J := by
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
  exact h

private lemma isCoprime_S2_E2 : IsCoprime I_S2 I_E2 := by
  apply isCoprime_of_one_mem_sup
  have h1 : vB ^ 2 - vA ^ 3 - 4 * vA ∈ I_S2 := Ideal.subset_span (by simp)
  have h2 : vA ∈ I_E2 := Ideal.subset_span (by simp)
  have h3 : vB - 1 ∈ I_E2 := Ideal.subset_span (by simp)
  have hmem : (vB ^ 2 - vA ^ 3 - 4 * vA) + ((vA ^ 2 + 4) * vA - (vB + 1) * (vB - 1)) ∈ I_S2 ⊔ I_E2 := by
    refine Ideal.add_mem _ (Ideal.mem_sup_left h1) (Ideal.mem_sup_right ?_)
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h2) (Ideal.mul_mem_left _ _ h3)
  have heq : (vB ^ 2 - vA ^ 3 - 4 * vA) + ((vA ^ 2 + 4) * vA - (vB + 1) * (vB - 1)) = (1 : P6) := by ring
  rwa [heq] at hmem

private lemma isCoprime_S3_E3 : IsCoprime I_S3 I_E3 := by
  apply isCoprime_of_one_mem_sup
  have h1 : vB ^ 2 + vB - vA ^ 3 - 1 ∈ I_S3 := Ideal.subset_span (by simp)
  have h2 : vA ∈ I_E3 := Ideal.subset_span (by simp)
  have h3 : vB ∈ I_E3 := Ideal.subset_span (by simp)
  have hmem : -(vB ^ 2 + vB - vA ^ 3 - 1) + (-vA ^ 2 * vA + (vB + 1) * vB) ∈ I_S3 ⊔ I_E3 := by
    refine Ideal.add_mem _ (Ideal.mem_sup_left (I_S3.neg_mem h1)) (Ideal.mem_sup_right ?_)
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h2) (Ideal.mul_mem_left _ _ h3)
  have heq : -(vB ^ 2 + vB - vA ^ 3 - 1) + (-vA ^ 2 * vA + (vB + 1) * vB) = (1 : P6) := by ring
  rwa [heq] at hmem

private lemma isCoprime_odd_even {I J : Ideal P6}
    (h1 : 2 * vT - 1 ∈ I) (h2 : (2 : P6) ∈ J) : IsCoprime I J := by
  apply isCoprime_of_one_mem_sup
  have hmem : -(2 * vT - 1) + vT * 2 ∈ I ⊔ J :=
    Ideal.add_mem _ (Ideal.mem_sup_left (I.neg_mem h1))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ h2))
  have heq : -(2 * vT - 1) + vT * 2 = (1 : P6) := by ring
  rwa [heq] at hmem

private lemma I_pinch_eq_mul : I_pinch = I_S2 * I_E2 * I_S3 * I_E3 := by
  have hS2_2t : 2 * vT - 1 ∈ I_S2 := Ideal.subset_span (by simp)
  have hE2_2t : 2 * vT - 1 ∈ I_E2 := Ideal.subset_span (by simp)
  have hS3_2 : (2 : P6) ∈ I_S3 := Ideal.subset_span (by simp)
  have hE3_2 : (2 : P6) ∈ I_E3 := Ideal.subset_span (by simp)
  have c12 : IsCoprime I_S2 I_E2 := isCoprime_S2_E2
  have c34 : IsCoprime I_S3 I_E3 := isCoprime_S3_E3
  have c13 : IsCoprime I_S2 I_S3 := isCoprime_odd_even hS2_2t hS3_2
  have c14 : IsCoprime I_S2 I_E3 := isCoprime_odd_even hS2_2t hE3_2
  have c23 : IsCoprime I_E2 I_S3 := isCoprime_odd_even hE2_2t hS3_2
  have c24 : IsCoprime I_E2 I_E3 := isCoprime_odd_even hE2_2t hE3_2
  have h12 : I_S2 ⊓ I_E2 = I_S2 * I_E2 := (Ideal.mul_eq_inf_of_isCoprime c12).symm
  have c12_3 : IsCoprime (I_S2 * I_E2) I_S3 := c13.mul_left c23
  have h123 : (I_S2 * I_E2) ⊓ I_S3 = I_S2 * I_E2 * I_S3 := (Ideal.mul_eq_inf_of_isCoprime c12_3).symm
  have c123_4 : IsCoprime (I_S2 * I_E2 * I_S3) I_E3 := (c14.mul_left c24).mul_left c34
  have h1234 : (I_S2 * I_E2 * I_S3) ⊓ I_E3 = I_S2 * I_E2 * I_S3 * I_E3 :=
    (Ideal.mul_eq_inf_of_isCoprime c123_4).symm
  unfold I_pinch
  rw [h12, h123, h1234]

private lemma mem_R_Delta_iff (f : P6) :
    f ∈ R_Delta ↔ ∃ g : P4, f - liftP4 g ∈ I_pinch := by
  constructor
  · intro hf
    rcases hf with ⟨p, ⟨g, rfl⟩, hp⟩
    refine ⟨g, ?_⟩
    have hq : Ideal.Quotient.mk I_pinch (f - liftP4 g) = 0 := by
      rw [map_sub]
      have hp' : Ideal.Quotient.mkₐ ℤ I_pinch (liftP4 g) = Ideal.Quotient.mkₐ ℤ I_pinch f := hp
      change Ideal.Quotient.mkₐ ℤ I_pinch f - Ideal.Quotient.mkₐ ℤ I_pinch (liftP4 g) = 0
      rw [hp', sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq
  · rintro ⟨g, hg⟩
    refine ⟨liftP4 g, ⟨g, rfl⟩, ?_⟩
    change Ideal.Quotient.mk I_pinch (liftP4 g) = Ideal.Quotient.mk I_pinch f
    rw [Ideal.Quotient.eq]
    have : liftP4 g - f = -(f - liftP4 g) := by ring
    rw [this]
    exact I_pinch.neg_mem hg

private lemma liftP4_mem_R_Delta (g : P4) : liftP4 g ∈ R_Delta :=
  (mem_R_Delta_iff _).mpr ⟨g, by rw [sub_self]; exact I_pinch.zero_mem⟩

private lemma mem_R_Delta_of_mem_I_pinch {h : P6} (hh : h ∈ I_pinch) : h ∈ R_Delta :=
  (mem_R_Delta_iff h).mpr ⟨0, by simpa using hh⟩

private lemma liftP4_wT : liftP4 wT = vT := by simp [liftP4, wT, vT]
private lemma liftP4_wA : liftP4 wA = vA := by simp [liftP4, wA, vA]
private lemma liftP4_wB : liftP4 wB = vB := by simp [liftP4, wB, vB]
private lemma liftP4_wU : liftP4 wU = vU := by simp [liftP4, wU, vU]

private lemma liftP4_mem_R_Delta_vars :
    vT ∈ R_Delta ∧ vA ∈ R_Delta ∧ vB ∈ R_Delta ∧ vU ∈ R_Delta :=
  ⟨liftP4_wT ▸ liftP4_mem_R_Delta wT,
   liftP4_wA ▸ liftP4_mem_R_Delta wA,
   liftP4_wB ▸ liftP4_mem_R_Delta wB,
   liftP4_wU ▸ liftP4_mem_R_Delta wU⟩

private lemma isIntegral_vZ1 : IsIntegral R_Delta vZ1 := by
  have ⟨hT, hA, hB, hU⟩ := liftP4_mem_R_Delta_vars
  let c1 : R_Delta := ⟨vA * (vU ^ 3 - vU), R_Delta.mul_mem hA (R_Delta.sub_mem (R_Delta.pow_mem hU 3) hU)⟩
  let c2 : R_Delta := ⟨vU ^ 3 - vU, R_Delta.sub_mem (R_Delta.pow_mem hU 3) hU⟩
  let c3 : R_Delta := ⟨(vB ^ 2 + vT ^ 2) * (vU ^ 2 + vU),
    R_Delta.mul_mem (R_Delta.add_mem (R_Delta.pow_mem hB 2) (R_Delta.pow_mem hT 2))
      (R_Delta.add_mem (R_Delta.pow_mem hU 2) hU)⟩
  let c4 : R_Delta := ⟨vU ^ 2 + vU, R_Delta.add_mem (R_Delta.pow_mem hU 2) hU⟩
  let q : Polynomial R_Delta :=
    (Polynomial.X ^ 2 - Polynomial.C c1) * (Polynomial.X ^ 2 - Polynomial.C c2) *
    (Polynomial.X ^ 3 - Polynomial.C c3) * (Polynomial.X ^ 3 - Polynomial.C c4)
  have hval_mem : Polynomial.aeval vZ1 q ∈ I_pinch := by
    rw [I_pinch_eq_mul]
    simp only [q, Polynomial.aeval_def, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    have m1 : vZ1 ^ 2 - vA * (vU ^ 3 - vU) ∈ I_S2 := Ideal.subset_span (by simp)
    have m2 : vZ1 ^ 2 - (vU ^ 3 - vU) ∈ I_E2 := Ideal.subset_span (by simp)
    have m3 : vZ1 ^ 3 - (vB ^ 2 + vT ^ 2) * (vU ^ 2 + vU) ∈ I_S3 := Ideal.subset_span (by simp)
    have m4 : vZ1 ^ 3 - (vU ^ 2 + vU) ∈ I_E3 := Ideal.subset_span (by simp)
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.mul_mem_mul m1 m2) m3) m4
  let r0 : R_Delta := ⟨Polynomial.aeval vZ1 q, mem_R_Delta_of_mem_I_pinch hval_mem⟩
  refine ⟨q - Polynomial.C r0, ?_, ?_⟩
  · have d1 : (Polynomial.X ^ 2 - Polynomial.C c1).Monic :=
      Polynomial.monic_X_pow_sub_C c1 (by decide)
    have d2 : (Polynomial.X ^ 2 - Polynomial.C c2).Monic :=
      Polynomial.monic_X_pow_sub_C c2 (by decide)
    have d3 : (Polynomial.X ^ 3 - Polynomial.C c3).Monic :=
      Polynomial.monic_X_pow_sub_C c3 (by decide)
    have d4 : (Polynomial.X ^ 3 - Polynomial.C c4).Monic :=
      Polynomial.monic_X_pow_sub_C c4 (by decide)
    have hq_monic : q.Monic := ((d1.mul d2).mul d3).mul d4
    have hdeg : (Polynomial.C r0).degree < q.degree := by
      have hq_nat : q.natDegree = 10 := by
        simp only [q, ((d1.mul d2).mul d3).natDegree_mul d4, (d1.mul d2).natDegree_mul d3,
          d1.natDegree_mul d2, Polynomial.natDegree_X_pow_sub_C]
      calc (Polynomial.C r0).degree ≤ 0 := Polynomial.degree_C_le
        _ < (10 : WithBot ℕ) := by decide
        _ = q.degree := by rw [Polynomial.degree_eq_natDegree hq_monic.ne_zero, hq_nat]; rfl
    exact hq_monic.sub_of_left hdeg
  · simp [Polynomial.eval₂_sub, Polynomial.aeval_def, r0]

private lemma isIntegral_vZ2 : IsIntegral R_Delta vZ2 := by
  have ⟨hT, hA, hB, hU⟩ := liftP4_mem_R_Delta_vars
  have h4_mem : (4 : P6) ∈ R_Delta := by simpa using R_Delta.algebraMap_mem (4 : ℤ)
  let c1 : R_Delta := ⟨(vA ^ 2 + 4) * (vU ^ 3 - vU),
    R_Delta.mul_mem (R_Delta.add_mem (R_Delta.pow_mem hA 2) h4_mem)
      (R_Delta.sub_mem (R_Delta.pow_mem hU 3) hU)⟩
  let c3 : R_Delta := ⟨(vB ^ 2 + vT) ^ 2 * (vU ^ 2 + vU),
    R_Delta.mul_mem (R_Delta.pow_mem (R_Delta.add_mem (R_Delta.pow_mem hB 2) hT) 2)
      (R_Delta.add_mem (R_Delta.pow_mem hU 2) hU)⟩
  let q : Polynomial R_Delta :=
    (Polynomial.X ^ 2 - Polynomial.C c1) * Polynomial.X *
    (Polynomial.X ^ 3 - Polynomial.C c3) * Polynomial.X
  have hval_mem : Polynomial.aeval vZ2 q ∈ I_pinch := by
    rw [I_pinch_eq_mul]
    simp only [q, Polynomial.aeval_def, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    have m1 : vZ2 ^ 2 - (vA ^ 2 + 4) * (vU ^ 3 - vU) ∈ I_S2 := Ideal.subset_span (by simp)
    have m2 : vZ2 ∈ I_E2 := Ideal.subset_span (by simp)
    have m3 : vZ2 ^ 3 - (vB ^ 2 + vT) ^ 2 * (vU ^ 2 + vU) ∈ I_S3 := Ideal.subset_span (by simp)
    have m4 : vZ2 ∈ I_E3 := Ideal.subset_span (by simp)
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.mul_mem_mul m1 m2) m3) m4
  let r0 : R_Delta := ⟨Polynomial.aeval vZ2 q, mem_R_Delta_of_mem_I_pinch hval_mem⟩
  refine ⟨q - Polynomial.C r0, ?_, ?_⟩
  · have d1 : (Polynomial.X ^ 2 - Polynomial.C c1).Monic :=
      Polynomial.monic_X_pow_sub_C c1 (by decide)
    have d2 : (Polynomial.X : Polynomial R_Delta).Monic := Polynomial.monic_X
    have d3 : (Polynomial.X ^ 3 - Polynomial.C c3).Monic :=
      Polynomial.monic_X_pow_sub_C c3 (by decide)
    have hq_monic : q.Monic := ((d1.mul d2).mul d3).mul d2
    have hdeg : (Polynomial.C r0).degree < q.degree := by
      have hq_nat : q.natDegree = 7 := by
        simp only [q, ((d1.mul d2).mul d3).natDegree_mul d2, (d1.mul d2).natDegree_mul d3,
          d1.natDegree_mul d2, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_X]
      calc (Polynomial.C r0).degree ≤ 0 := Polynomial.degree_C_le
        _ < (7 : WithBot ℕ) := by decide
        _ = q.degree := by rw [Polynomial.degree_eq_natDegree hq_monic.ne_zero, hq_nat]; rfl
    exact hq_monic.sub_of_left hdeg
  · simp [Polynomial.eval₂_sub, Polynomial.aeval_def, r0]

private lemma finiteType_R_Delta : Algebra.FiniteType ℤ R_Delta := by
  have hP6_top : (⊤ : Subalgebra ℤ P6).FG :=
    (inferInstance : Algebra.FiniteType ℤ P6).out
  have hmem : ∀ f : P6, f ∈ Algebra.adjoin R_Delta ({vZ1, vZ2} : Set P6) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have : MvPolynomial.C a = algebraMap R_Delta P6 (algebraMap ℤ R_Delta a) := rfl
      rw [this]
      exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      apply Subalgebra.mul_mem _ hp
      fin_cases i
      · exact Subalgebra.algebraMap_mem (Algebra.adjoin R_Delta ({vZ1, vZ2} : Set P6))
          (⟨vT, liftP4_mem_R_Delta_vars.1⟩ : R_Delta)
      · exact Subalgebra.algebraMap_mem (Algebra.adjoin R_Delta ({vZ1, vZ2} : Set P6))
          (⟨vA, liftP4_mem_R_Delta_vars.2.1⟩ : R_Delta)
      · exact Subalgebra.algebraMap_mem (Algebra.adjoin R_Delta ({vZ1, vZ2} : Set P6))
          (⟨vB, liftP4_mem_R_Delta_vars.2.2.1⟩ : R_Delta)
      · exact Subalgebra.algebraMap_mem (Algebra.adjoin R_Delta ({vZ1, vZ2} : Set P6))
          (⟨vU, liftP4_mem_R_Delta_vars.2.2.2⟩ : R_Delta)
      · exact Algebra.subset_adjoin (by simp [vZ1])
      · exact Algebra.subset_adjoin (by simp [vZ2])
  have hgen : Algebra.adjoin R_Delta ({vZ1, vZ2} : Set P6) = ⊤ :=
    eq_top_iff.mpr fun f _ => hmem f
  have hmod_fg : (⊤ : Submodule R_Delta P6).FG := by
    have hfg_sub : (Algebra.adjoin R_Delta ({vZ1, vZ2} : Set P6)).toSubmodule.FG := by
      refine fg_adjoin_of_finite (Set.toFinite ({vZ1, vZ2} : Set P6)) ?_
      intro x hx
      rcases hx with rfl | rfl
      · exact isIntegral_vZ1
      · exact isIntegral_vZ2
    rwa [hgen, Algebra.top_toSubmodule] at hfg_sub
  exact ⟨fg_of_fg_of_fg ℤ R_Delta P6 hP6_top hmod_fg Subtype.val_injective⟩

/-! ## Section 2: Ferrand Pinching Bijection on F-Valued Points for Every Field F -/

private lemma exists_sqrt_algClosed {K : Type} [Field K] [IsAlgClosed K] (c : K) :
    ∃ r : K, r ^ 2 = c := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C c : Polynomial K).degree ≠ 0 := by
    have hnd : (Polynomial.X ^ 2 - Polynomial.C c : Polynomial K).natDegree = 2 :=
      Polynomial.natDegree_X_pow_sub_C
    rw [Polynomial.degree_eq_natDegree (by intro h0; simp [h0] at hnd), hnd]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C c) hdeg
  exact ⟨r, sub_eq_zero.mp (by simpa using hr)⟩

private lemma exists_cbrt_algClosed {K : Type} [Field K] [IsAlgClosed K] (c : K) :
    ∃ r : K, r ^ 3 = c := by
  have hdeg : (Polynomial.X ^ 3 - Polynomial.C c : Polynomial K).degree ≠ 0 := by
    have hnd : (Polynomial.X ^ 3 - Polynomial.C c : Polynomial K).natDegree = 3 :=
      Polynomial.natDegree_X_pow_sub_C
    rw [Polynomial.degree_eq_natDegree (by intro h0; simp [h0] at hnd), hnd]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 3 - Polynomial.C c) hdeg
  exact ⟨r, sub_eq_zero.mp (by simpa using hr)⟩

private lemma eval_liftP4 {F : Type} [Field F] (x : Fin 6 → F) (g : P4) :
    MvPolynomial.eval₂ (Int.castRingHom F) x (liftP4 g) =
      MvPolynomial.eval₂ (Int.castRingHom F) (fun i => x (Fin.castLE (by decide) i)) g := by
  simp [liftP4, MvPolynomial.eval₂_rename]
  rfl

private lemma lift_W_to_V_algClosed {F : Type} [Field F] (w : Fin 4 → F)
    (hw : InW I_W1 w ∨ InW I_W2 w ∨ InW I_W3 w ∨ InW I_W4 w) :
    ∃ x : Fin 6 → AlgebraicClosure F,
      (∀ i : Fin 4, x (Fin.castLE (by decide) i) = algebraMap F (AlgebraicClosure F) (w i)) ∧
      InV I_pinch x := by
  let ι := algebraMap F (AlgebraicClosure F)
  let t0 : AlgebraicClosure F := ι (w 0)
  let a0 : AlgebraicClosure F := ι (w 1)
  let b0 : AlgebraicClosure F := ι (w 2)
  let u0 : AlgebraicClosure F := ι (w 3)
  rcases hw with h1 | h2 | h3 | h4
  · rw [inW_W1_iff] at h1
    have ht : 2 * t0 - 1 = 0 := by simpa [t0, ι, map_ofNat] using congrArg ι h1.1
    have hab : b0 ^ 2 - a0 ^ 3 - 4 * a0 = 0 := by simpa [a0, b0, ι, map_ofNat] using congrArg ι h1.2
    have hb2 : b0 ^ 2 = a0 ^ 3 + 4 * a0 := by linear_combination hab
    by_cases ha : a0 = 0
    · have hb0 : b0 = 0 := by
        have : b0 ^ 2 = 0 := by rw [hb2, ha]; ring
        exact sq_eq_zero_iff.mp this
      obtain ⟨z2, hz2⟩ := exists_sqrt_algClosed (4 * (u0 ^ 3 - u0))
      let x : Fin 6 → AlgebraicClosure F := ![t0, a0, b0, u0, 0, z2]
      refine ⟨x, fun i => by fin_cases i <;> rfl, ?_⟩
      intro f hf
      have hf1 : f ∈ I_S2 := hf.1.1.1
      have hx : InV I_S2 x := by
        rw [inV_S2_iff]
        refine ⟨ht, hab, ?_, ?_, ?_, ?_⟩ <;> simp [x, ha, hb0, hz2]
      exact hx f hf1
    · obtain ⟨z1, hz1⟩ := exists_sqrt_algClosed (a0 * (u0 ^ 3 - u0))
      let z2 : AlgebraicClosure F := b0 / a0 * z1
      let x : Fin 6 → AlgebraicClosure F := ![t0, a0, b0, u0, z1, z2]
      refine ⟨x, fun i => by fin_cases i <;> rfl, ?_⟩
      intro f hf
      have hx : InV I_S2 x := by
        rw [inV_S2_iff]
        refine ⟨ht, hab, ?_, ?_, ?_, ?_⟩
        · dsimp [x]; linear_combination hz1
        · dsimp [x, z2]
          field_simp [ha]
          linear_combination b0 ^ 2 * hz1 + (u0 ^ 3 - u0) * a0 * hab
        · dsimp [x, z2]; field_simp [ha]; ring
        · dsimp [x, z2]; field_simp [ha]; linear_combination -z1 * hab
      exact hx f hf.1.1.1
  · rw [inW_W2_iff] at h2
    have ht : 2 * t0 - 1 = 0 := by simpa [t0, ι, map_ofNat] using congrArg ι h2.1
    have ha : a0 = 0 := by simpa [a0, ι] using congrArg ι h2.2.1
    have hb : b0 - 1 = 0 := by simpa [b0, ι] using congrArg ι h2.2.2
    obtain ⟨z1, hz1⟩ := exists_sqrt_algClosed (u0 ^ 3 - u0)
    let x : Fin 6 → AlgebraicClosure F := ![t0, a0, b0, u0, z1, 0]
    refine ⟨x, fun i => by fin_cases i <;> rfl, ?_⟩
    intro f hf
    have hx : InV I_E2 x := by
      rw [inV_E2_iff]
      refine ⟨ht, ha, hb, rfl, ?_⟩
      dsimp [x]; linear_combination hz1
    exact hx f hf.1.1.2
  · rw [inW_W3_iff] at h3
    have h2K : (2 : AlgebraicClosure F) = 0 := by rw [← map_ofNat ι 2, h3.1, map_zero]
    have ht : t0 ^ 2 + t0 + 1 = 0 := by simpa [t0, ι] using congrArg ι h3.2.1
    have hab : b0 ^ 2 + b0 - a0 ^ 3 - 1 = 0 := by simpa [a0, b0, ι] using congrArg ι h3.2.2
    let c1 : AlgebraicClosure F := b0 ^ 2 + t0 ^ 2
    let c2 : AlgebraicClosure F := b0 ^ 2 + t0
    have hc_sum : c1 + c2 = 1 := by
      dsimp [c1, c2]
      linear_combination b0 ^ 2 * h2K + ht - h2K
    have hc_prod : c1 * c2 = a0 ^ 6 := by
      dsimp [c1, c2]
      linear_combination (b0 ^ 2 + b0 + a0 ^ 3 - 1) * hab + b0 ^ 2 * ht + (t0 - 1) * ht +
        (b0 - b0 ^ 3) * h2K
    by_cases hc1 : c1 = 0
    · have hc2 : c2 = 1 := by linear_combination hc_sum - hc1
      have ha6 : a0 ^ 6 = 0 := by rw [← hc_prod, hc1, zero_mul]
      have ha0 : a0 = 0 := eq_zero_of_pow_eq_zero ha6
      obtain ⟨z2, hz2⟩ := exists_cbrt_algClosed (u0 ^ 2 + u0)
      let x : Fin 6 → AlgebraicClosure F := ![t0, a0, b0, u0, 0, z2]
      refine ⟨x, fun i => by fin_cases i <;> rfl, ?_⟩
      intro f hf
      have hx : InV I_S3 x := by
        rw [inV_S3_iff]
        refine ⟨h2K, ht, hab, ?_, ?_, ?_, ?_⟩
        · dsimp [x]; change 0 ^ 3 - c1 * (u0 ^ 2 + u0) = 0; rw [hc1]; ring
        · dsimp [x]; change z2 ^ 3 - c2 ^ 2 * (u0 ^ 2 + u0) = 0; rw [hc2, hz2]; ring
        · dsimp [x]; change c2 * 0 - a0 ^ 2 * z2 = 0; rw [ha0]; ring
        · dsimp [x]; change c1 * z2 - a0 ^ 4 * 0 = 0; rw [hc1]; ring
      exact hx f hf.1.2
    · obtain ⟨z1, hz1⟩ := exists_cbrt_algClosed (c1 * (u0 ^ 2 + u0))
      let z2 : AlgebraicClosure F := a0 ^ 4 / c1 * z1
      let x : Fin 6 → AlgebraicClosure F := ![t0, a0, b0, u0, z1, z2]
      refine ⟨x, fun i => by fin_cases i <;> rfl, ?_⟩
      intro f hf
      have hx : InV I_S3 x := by
        rw [inV_S3_iff]
        refine ⟨h2K, ht, hab, ?_, ?_, ?_, ?_⟩
        · dsimp [x]; change z1 ^ 3 - c1 * (u0 ^ 2 + u0) = 0; linear_combination hz1
        · dsimp [x, z2]
          change (a0 ^ 4 / c1 * z1) ^ 3 - c2 ^ 2 * (u0 ^ 2 + u0) = 0
          field_simp [hc1]
          have h12 : a0 ^ 12 = c1 ^ 2 * c2 ^ 2 := by
            calc a0 ^ 12 = (a0 ^ 6) ^ 2 := by ring
              _ = (c1 * c2) ^ 2 := by rw [hc_prod]
              _ = c1 ^ 2 * c2 ^ 2 := by ring
          linear_combination a0 ^ 12 * hz1 + c1 * (u0 ^ 2 + u0) * h12
        · dsimp [x, z2]
          change c2 * z1 - a0 ^ 2 * (a0 ^ 4 / c1 * z1) = 0
          field_simp [hc1]
          linear_combination z1 * hc_prod
        · dsimp [x, z2]
          change c1 * (a0 ^ 4 / c1 * z1) - a0 ^ 4 * z1 = 0
          field_simp [hc1]; ring
      exact hx f hf.1.2
  · rw [inW_W4_iff] at h4
    have h2K : (2 : AlgebraicClosure F) = 0 := by rw [← map_ofNat ι 2, h4.1, map_zero]
    have ht : t0 ^ 2 + t0 + 1 = 0 := by simpa [t0, ι] using congrArg ι h4.2.1
    have ha : a0 = 0 := by simpa [a0, ι] using congrArg ι h4.2.2.1
    have hb : b0 = 0 := by simpa [b0, ι] using congrArg ι h4.2.2.2
    obtain ⟨z1, hz1⟩ := exists_cbrt_algClosed (u0 ^ 2 + u0)
    let x : Fin 6 → AlgebraicClosure F := ![t0, a0, b0, u0, z1, 0]
    refine ⟨x, fun i => by fin_cases i <;> rfl, ?_⟩
    intro f hf
    have hx : InV I_E3 x := by
      rw [inV_E3_iff]
      refine ⟨h2K, ht, ha, hb, rfl, ?_⟩
      dsimp [x]; linear_combination hz1
    exact hx f hf.2

private lemma eval_eq_zero_of_liftP4_mem_I_pinch {F : Type} [Field F] (w : Fin 4 → F)
    (hw : InW I_W1 w ∨ InW I_W2 w ∨ InW I_W3 w ∨ InW I_W4 w)
    (g : P4) (hg : liftP4 g ∈ I_pinch) :
    MvPolynomial.eval₂ (Int.castRingHom F) w g = 0 := by
  obtain ⟨x, hx_eq, hx_in⟩ := lift_W_to_V_algClosed w hw
  have h0 : MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure F)) x (liftP4 g) = 0 :=
    hx_in (liftP4 g) hg
  rw [eval_liftP4] at h0
  have hcomp :
      MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure F))
        (fun i => x (Fin.castLE (by decide) i)) g =
      algebraMap F (AlgebraicClosure F) (MvPolynomial.eval₂ (Int.castRingHom F) w g) := by
    have hfun : (fun i => x (Fin.castLE (by decide) i)) = fun i => algebraMap F (AlgebraicClosure F) (w i) :=
      funext hx_eq
    rw [hfun, MvPolynomial.hom_eval₂]
    congr 1
  rw [hcomp] at h0
  exact (algebraMap F (AlgebraicClosure F)).injective (by simpa using h0)

private lemma inV_pinch_iff {F : Type} [Field F] (x : Fin 6 → F) :
    InV I_pinch x ↔ InV I_S2 x ∨ InV I_E2 x ∨ InV I_S3 x ∨ InV I_E3 x := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3, h4⟩
    have hn1 : ∃ f ∈ I_S2, MvPolynomial.eval₂ (Int.castRingHom F) x f ≠ 0 := by
      by_contra hall; push Not at hall; exact h1 hall
    have hn2 : ∃ f ∈ I_E2, MvPolynomial.eval₂ (Int.castRingHom F) x f ≠ 0 := by
      by_contra hall; push Not at hall; exact h2 hall
    have hn3 : ∃ f ∈ I_S3, MvPolynomial.eval₂ (Int.castRingHom F) x f ≠ 0 := by
      by_contra hall; push Not at hall; exact h3 hall
    have hn4 : ∃ f ∈ I_E3, MvPolynomial.eval₂ (Int.castRingHom F) x f ≠ 0 := by
      by_contra hall; push Not at hall; exact h4 hall
    obtain ⟨f1, hf1, ne1⟩ := hn1
    obtain ⟨f2, hf2, ne2⟩ := hn2
    obtain ⟨f3, hf3, ne3⟩ := hn3
    obtain ⟨f4, hf4, ne4⟩ := hn4
    have hprod : f1 * f2 * f3 * f4 ∈ I_pinch := by
      rw [I_pinch_eq_mul]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.mul_mem_mul hf1 hf2) hf3) hf4
    have hzero := h _ hprod
    simp only [MvPolynomial.eval₂_mul] at hzero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ne1 ne2) ne3) ne4 hzero
  · rintro (h1 | h2 | h3 | h4) f hf
    · exact h1 f hf.1.1.1
    · exact h2 f hf.1.1.2
    · exact h3 f hf.1.2
    · exact h4 f hf.2

private lemma liftP4_I_W_subset :
    (∀ g ∈ I_W1, liftP4 g ∈ I_S2) ∧
    (∀ g ∈ I_W2, liftP4 g ∈ I_E2) ∧
    (∀ g ∈ I_W3, liftP4 g ∈ I_S3) ∧
    (∀ g ∈ I_W4, liftP4 g ∈ I_E3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg
    change g ∈ I_W1 at hg
    have hle : I_W1 ≤ I_S2.comap liftP4.toRingHom := by
      rw [I_W1, Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · change liftP4 (2 * wT - 1) ∈ I_S2
        simp only [map_sub, map_mul, map_ofNat, map_one, liftP4_wT]
        exact Ideal.subset_span (by simp)
      · change liftP4 (wB ^ 2 - wA ^ 3 - 4 * wA) ∈ I_S2
        simp only [map_sub, map_pow, map_mul, map_ofNat, liftP4_wA, liftP4_wB]
        exact Ideal.subset_span (by simp)
    exact hle hg
  · intro g hg
    have hle : I_W2 ≤ I_E2.comap liftP4.toRingHom := by
      rw [I_W2, Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · change liftP4 (2 * wT - 1) ∈ I_E2
        simp only [map_sub, map_mul, map_ofNat, map_one, liftP4_wT]
        exact Ideal.subset_span (by simp)
      · change liftP4 wA ∈ I_E2
        rw [liftP4_wA]
        exact Ideal.subset_span (by simp)
      · change liftP4 (wB - 1) ∈ I_E2
        simp only [map_sub, map_one, liftP4_wB]
        exact Ideal.subset_span (by simp)
    exact hle hg
  · intro g hg
    have hle : I_W3 ≤ I_S3.comap liftP4.toRingHom := by
      rw [I_W3, Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · change liftP4 2 ∈ I_S3
        simp only [map_ofNat]
        exact Ideal.subset_span (by simp)
      · change liftP4 (wT ^ 2 + wT + 1) ∈ I_S3
        simp only [map_add, map_pow, map_one, liftP4_wT]
        exact Ideal.subset_span (by simp)
      · change liftP4 (wB ^ 2 + wB - wA ^ 3 - 1) ∈ I_S3
        simp only [map_sub, map_add, map_pow, map_one, liftP4_wA, liftP4_wB]
        exact Ideal.subset_span (by simp)
    exact hle hg
  · intro g hg
    have hle : I_W4 ≤ I_E3.comap liftP4.toRingHom := by
      rw [I_W4, Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · change liftP4 2 ∈ I_E3
        simp only [map_ofNat]
        exact Ideal.subset_span (by simp)
      · change liftP4 (wT ^ 2 + wT + 1) ∈ I_E3
        simp only [map_add, map_pow, map_one, liftP4_wT]
        exact Ideal.subset_span (by simp)
      · change liftP4 wA ∈ I_E3
        rw [liftP4_wA]
        exact Ideal.subset_span (by simp)
      · change liftP4 wB ∈ I_E3
        rw [liftP4_wB]
        exact Ideal.subset_span (by simp)
    exact hle hg

/-- Extension of a ring homomorphism R_Delta -> F that is nonzero on I_pinch to all of P6. -/
private def extendPinch {F : Type} [Field F] (φ : R_Delta →+* F)
    (f0 : P6) (hf0 : f0 ∈ I_pinch) (hne : φ ⟨f0, mem_R_Delta_of_mem_I_pinch hf0⟩ ≠ 0) :
    P6 →+* F where
  toFun h := φ ⟨h * f0, mem_R_Delta_of_mem_I_pinch (I_pinch.mul_mem_left h hf0)⟩ /
    φ ⟨f0, mem_R_Delta_of_mem_I_pinch hf0⟩
  map_one' := by
    have : (⟨1 * f0, mem_R_Delta_of_mem_I_pinch (I_pinch.mul_mem_left 1 hf0)⟩ : R_Delta) =
        ⟨f0, mem_R_Delta_of_mem_I_pinch hf0⟩ := Subtype.ext (one_mul f0)
    rw [this, div_self hne]
  map_mul' a b := by
    have h1 : (⟨a * b * f0, mem_R_Delta_of_mem_I_pinch (I_pinch.mul_mem_left (a * b) hf0)⟩ : R_Delta) *
        ⟨f0, mem_R_Delta_of_mem_I_pinch hf0⟩ =
        ⟨a * f0, mem_R_Delta_of_mem_I_pinch (I_pinch.mul_mem_left a hf0)⟩ *
        ⟨b * f0, mem_R_Delta_of_mem_I_pinch (I_pinch.mul_mem_left b hf0)⟩ := by
      apply Subtype.ext; change a * b * f0 * f0 = a * f0 * (b * f0); ring
    have hφ := congrArg φ h1
    simp only [map_mul] at hφ
    field_simp [hne]
    exact hφ
  map_zero' := by
    have : (⟨0 * f0, mem_R_Delta_of_mem_I_pinch (I_pinch.mul_mem_left 0 hf0)⟩ : R_Delta) = 0 :=
      Subtype.ext (zero_mul f0)
    rw [this, map_zero, zero_div]
  map_add' a b := by
    have : (⟨(a + b) * f0, mem_R_Delta_of_mem_I_pinch (I_pinch.mul_mem_left (a + b) hf0)⟩ : R_Delta) =
        ⟨a * f0, mem_R_Delta_of_mem_I_pinch (I_pinch.mul_mem_left a hf0)⟩ +
        ⟨b * f0, mem_R_Delta_of_mem_I_pinch (I_pinch.mul_mem_left b hf0)⟩ := by
      apply Subtype.ext; change (a + b) * f0 = a * f0 + b * f0; ring
    rw [this, map_add, add_div]

private lemma extendPinch_restrict {F : Type} [Field F] (φ : R_Delta →+* F)
    (f0 : P6) (hf0 : f0 ∈ I_pinch) (hne : φ ⟨f0, mem_R_Delta_of_mem_I_pinch hf0⟩ ≠ 0)
    (r : R_Delta) :
    extendPinch φ f0 hf0 hne r.1 = φ r := by
  dsimp [extendPinch]
  have : (⟨r.1 * f0, mem_R_Delta_of_mem_I_pinch (I_pinch.mul_mem_left r.1 hf0)⟩ : R_Delta) =
      r * ⟨f0, mem_R_Delta_of_mem_I_pinch hf0⟩ := rfl
  rw [this, map_mul, mul_div_cancel_right₀ _ hne]

private def pinchWMap {F : Type} [Field F] (w : Fin 4 → F)
    (hw : InW I_W1 w ∨ InW I_W2 w ∨ InW I_W3 w ∨ InW I_W4 w) : R_Delta →+* F where
  toFun r := MvPolynomial.eval₂ (Int.castRingHom F) w (Classical.choose ((mem_R_Delta_iff r.1).mp r.2))
  map_one' := by
    have hspec := Classical.choose_spec ((mem_R_Delta_iff (1 : P6)).mp (1 : R_Delta).2)
    have hsub : liftP4 (Classical.choose ((mem_R_Delta_iff (1 : P6)).mp (1 : R_Delta).2) - 1) ∈ I_pinch := by
      have : liftP4 (Classical.choose ((mem_R_Delta_iff (1 : P6)).mp (1 : R_Delta).2) - 1) =
          -(1 - liftP4 (Classical.choose ((mem_R_Delta_iff (1 : P6)).mp (1 : R_Delta).2))) := by
        simp [map_sub, map_one]
      rw [this]
      exact I_pinch.neg_mem hspec
    have h0 := eval_eq_zero_of_liftP4_mem_I_pinch w hw _ hsub
    simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_one] at h0
    exact sub_eq_zero.mp h0
  map_mul' r1 r2 := by
    let g1 := Classical.choose ((mem_R_Delta_iff r1.1).mp r1.2)
    let g2 := Classical.choose ((mem_R_Delta_iff r2.1).mp r2.2)
    let g12 := Classical.choose ((mem_R_Delta_iff (r1 * r2).1).mp (r1 * r2).2)
    have h1 : r1.1 - liftP4 g1 ∈ I_pinch := Classical.choose_spec ((mem_R_Delta_iff r1.1).mp r1.2)
    have h2 : r2.1 - liftP4 g2 ∈ I_pinch := Classical.choose_spec ((mem_R_Delta_iff r2.1).mp r2.2)
    have h12 : r1.1 * r2.1 - liftP4 g12 ∈ I_pinch :=
      Classical.choose_spec ((mem_R_Delta_iff (r1 * r2).1).mp (r1 * r2).2)
    have hdiff : liftP4 (g12 - g1 * g2) ∈ I_pinch := by
      have heq : liftP4 (g12 - g1 * g2) =
          -(r1.1 * r2.1 - liftP4 g12) + r1.1 * (r2.1 - liftP4 g2) +
          (r1.1 - liftP4 g1) * liftP4 g2 := by
        simp only [map_sub, map_mul]; ring
      rw [heq]
      exact I_pinch.add_mem (I_pinch.add_mem (I_pinch.neg_mem h12)
        (I_pinch.mul_mem_left _ h2)) (I_pinch.mul_mem_right _ h1)
    have h0 := eval_eq_zero_of_liftP4_mem_I_pinch w hw _ hdiff
    simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul] at h0
    exact sub_eq_zero.mp h0
  map_zero' := by
    have hspec := Classical.choose_spec ((mem_R_Delta_iff (0 : P6)).mp (0 : R_Delta).2)
    have hsub : liftP4 (Classical.choose ((mem_R_Delta_iff (0 : P6)).mp (0 : R_Delta).2)) ∈ I_pinch := by
      have : liftP4 (Classical.choose ((mem_R_Delta_iff (0 : P6)).mp (0 : R_Delta).2)) =
          -(0 - liftP4 (Classical.choose ((mem_R_Delta_iff (0 : P6)).mp (0 : R_Delta).2))) := by ring
      rw [this]
      exact I_pinch.neg_mem hspec
    exact eval_eq_zero_of_liftP4_mem_I_pinch w hw _ hsub
  map_add' r1 r2 := by
    let g1 := Classical.choose ((mem_R_Delta_iff r1.1).mp r1.2)
    let g2 := Classical.choose ((mem_R_Delta_iff r2.1).mp r2.2)
    let g12 := Classical.choose ((mem_R_Delta_iff (r1 + r2).1).mp (r1 + r2).2)
    have h1 : r1.1 - liftP4 g1 ∈ I_pinch := Classical.choose_spec ((mem_R_Delta_iff r1.1).mp r1.2)
    have h2 : r2.1 - liftP4 g2 ∈ I_pinch := Classical.choose_spec ((mem_R_Delta_iff r2.1).mp r2.2)
    have h12 : r1.1 + r2.1 - liftP4 g12 ∈ I_pinch :=
      Classical.choose_spec ((mem_R_Delta_iff (r1 + r2).1).mp (r1 + r2).2)
    have hdiff : liftP4 (g12 - (g1 + g2)) ∈ I_pinch := by
      have heq : liftP4 (g12 - (g1 + g2)) =
          -(r1.1 + r2.1 - liftP4 g12) + (r1.1 - liftP4 g1) + (r2.1 - liftP4 g2) := by
        simp only [map_sub, map_add]; ring
      rw [heq]
      exact I_pinch.add_mem (I_pinch.add_mem (I_pinch.neg_mem h12) h1) h2
    have h0 := eval_eq_zero_of_liftP4_mem_I_pinch w hw _ hdiff
    simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add] at h0
    exact sub_eq_zero.mp h0

private lemma pinch_inl_mem {F : Type} [Field F] (φ : R_Delta →+* F)
    (h : ∃ f0 : P6, ∃ hf0 : f0 ∈ I_pinch, φ ⟨f0, mem_R_Delta_of_mem_I_pinch hf0⟩ ≠ 0) :
    ¬ (InV I_S2 (fun i => extendPinch φ (Classical.choose h) (Classical.choose (Classical.choose_spec h))
        (Classical.choose_spec (Classical.choose_spec h)) (X i)) ∨
      InV I_E2 (fun i => extendPinch φ (Classical.choose h) (Classical.choose (Classical.choose_spec h))
        (Classical.choose_spec (Classical.choose_spec h)) (X i)) ∨
      InV I_S3 (fun i => extendPinch φ (Classical.choose h) (Classical.choose (Classical.choose_spec h))
        (Classical.choose_spec (Classical.choose_spec h)) (X i)) ∨
      InV I_E3 (fun i => extendPinch φ (Classical.choose h) (Classical.choose (Classical.choose_spec h))
        (Classical.choose_spec (Classical.choose_spec h)) (X i))) := by
  let f0 := Classical.choose h
  let hf0 := Classical.choose (Classical.choose_spec h)
  let hne := Classical.choose_spec (Classical.choose_spec h)
  let ψ := extendPinch φ f0 hf0 hne
  rw [← inV_pinch_iff]
  intro hvin
  have hψeq : ψ = MvPolynomial.eval₂Hom (Int.castRingHom F) (fun i => ψ (X i)) := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · intro i; simp
  have hzero : ψ f0 = 0 := by rw [hψeq]; exact hvin f0 hf0
  have hval : ψ f0 = φ ⟨f0, mem_R_Delta_of_mem_I_pinch hf0⟩ :=
    extendPinch_restrict φ f0 hf0 hne ⟨f0, mem_R_Delta_of_mem_I_pinch hf0⟩
  exact hne (hval.symm.trans hzero)

private lemma pinch_inr_mem {F : Type} [Field F] (φ : R_Delta →+* F)
    (h : ¬ ∃ f0 : P6, ∃ hf0 : f0 ∈ I_pinch, φ ⟨f0, mem_R_Delta_of_mem_I_pinch hf0⟩ ≠ 0) :
    let w : Fin 4 → F := fun i => φ ⟨liftP4 (X i), liftP4_mem_R_Delta (X i)⟩
    InW I_W1 w ∨ InW I_W2 w ∨ InW I_W3 w ∨ InW I_W4 w := by
  intro w
  have hvan : ∀ f (hf : f ∈ I_pinch), φ ⟨f, mem_R_Delta_of_mem_I_pinch hf⟩ = 0 := by
    intro f hf
    by_contra hne
    exact h ⟨f, hf, hne⟩
  have hw_eval : ∀ g : P4,
      MvPolynomial.eval₂ (Int.castRingHom F) w g = φ ⟨liftP4 g, liftP4_mem_R_Delta g⟩ := by
    intro g
    let ψ1 : P4 →+* F := MvPolynomial.eval₂Hom (Int.castRingHom F) w
    let ψ2 : P4 →+* F := φ.comp
      { toFun := fun g => ⟨liftP4 g, liftP4_mem_R_Delta g⟩
        map_one' := Subtype.ext (map_one liftP4)
        map_mul' := fun a b => Subtype.ext (map_mul liftP4 a b)
        map_zero' := Subtype.ext (map_zero liftP4)
        map_add' := fun a b => Subtype.ext (map_add liftP4 a b) }
    have heq : ψ1 = ψ2 := by
      apply MvPolynomial.ringHom_ext
      · intro n; simp [ψ1, ψ2]
      · intro i; simp [ψ1, ψ2, w]
    exact RingHom.congr_fun heq g
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2, h3, h4⟩
  have hn1 : ∃ g ∈ I_W1, MvPolynomial.eval₂ (Int.castRingHom F) w g ≠ 0 := by
    by_contra hall; push Not at hall; exact h1 hall
  have hn2 : ∃ g ∈ I_W2, MvPolynomial.eval₂ (Int.castRingHom F) w g ≠ 0 := by
    by_contra hall; push Not at hall; exact h2 hall
  have hn3 : ∃ g ∈ I_W3, MvPolynomial.eval₂ (Int.castRingHom F) w g ≠ 0 := by
    by_contra hall; push Not at hall; exact h3 hall
  have hn4 : ∃ g ∈ I_W4, MvPolynomial.eval₂ (Int.castRingHom F) w g ≠ 0 := by
    by_contra hall; push Not at hall; exact h4 hall
  obtain ⟨g1, hg1, ne1⟩ := hn1
  obtain ⟨g2, hg2, ne2⟩ := hn2
  obtain ⟨g3, hg3, ne3⟩ := hn3
  obtain ⟨g4, hg4, ne4⟩ := hn4
  have hmem : liftP4 (g1 * g2 * g3 * g4) ∈ I_pinch := by
    rw [I_pinch_eq_mul, map_mul, map_mul, map_mul]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul
      (Ideal.mul_mem_mul (liftP4_I_W_subset.1 g1 hg1) (liftP4_I_W_subset.2.1 g2 hg2))
      (liftP4_I_W_subset.2.2.1 g3 hg3)) (liftP4_I_W_subset.2.2.2 g4 hg4)
  have h0 : MvPolynomial.eval₂ (Int.castRingHom F) w (g1 * g2 * g3 * g4) = 0 := by
    rw [hw_eval]
    exact hvan _ hmem
  simp only [MvPolynomial.eval₂_mul] at h0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ne1 ne2) ne3) ne4 h0

private def pinchEquiv (F : Type) [Field F] :
    (R_Delta →+* F) ≃
      ({ x : Fin 6 → F // ¬ (InV I_S2 x ∨ InV I_E2 x ∨ InV I_S3 x ∨ InV I_E3 x) } ⊕
       { w : Fin 4 → F // InW I_W1 w ∨ InW I_W2 w ∨ InW I_W3 w ∨ InW I_W4 w }) where
  toFun φ :=
    if h : ∃ f0 : P6, ∃ hf0 : f0 ∈ I_pinch, φ ⟨f0, mem_R_Delta_of_mem_I_pinch hf0⟩ ≠ 0 then
      Sum.inl ⟨fun i => extendPinch φ (Classical.choose h) (Classical.choose (Classical.choose_spec h))
        (Classical.choose_spec (Classical.choose_spec h)) (X i), pinch_inl_mem φ h⟩
    else
      Sum.inr ⟨fun i => φ ⟨liftP4 (X i), liftP4_mem_R_Delta (X i)⟩, pinch_inr_mem φ h⟩
  invFun s :=
    match s with
    | Sum.inl ⟨x, _⟩ => (MvPolynomial.eval₂Hom (Int.castRingHom F) x).comp R_Delta.subtype
    | Sum.inr ⟨w, hw⟩ => pinchWMap w hw
  left_inv φ := by
    by_cases h : ∃ f0 : P6, ∃ hf0 : f0 ∈ I_pinch, φ ⟨f0, mem_R_Delta_of_mem_I_pinch hf0⟩ ≠ 0
    · simp only [dif_pos h]
      ext r
      let f0 := Classical.choose h
      let hf0 := Classical.choose (Classical.choose_spec h)
      let hne := Classical.choose_spec (Classical.choose_spec h)
      let ψ := extendPinch φ f0 hf0 hne
      have hψeq : MvPolynomial.eval₂Hom (Int.castRingHom F) (fun i => ψ (X i)) = ψ := by
        apply MvPolynomial.ringHom_ext
        · intro n; simp
        · intro i; simp
      change MvPolynomial.eval₂Hom (Int.castRingHom F) (fun i => ψ (X i)) r.1 = φ r
      rw [hψeq]
      exact extendPinch_restrict φ f0 hf0 hne r
    · simp only [dif_neg h]
      ext r
      let w : Fin 4 → F := fun i => φ ⟨liftP4 (X i), liftP4_mem_R_Delta (X i)⟩
      let g := Classical.choose ((mem_R_Delta_iff r.1).mp r.2)
      have hg : r.1 - liftP4 g ∈ I_pinch := Classical.choose_spec ((mem_R_Delta_iff r.1).mp r.2)
      have hvan : φ ⟨r.1 - liftP4 g, mem_R_Delta_of_mem_I_pinch hg⟩ = 0 := by
        by_contra hne
        exact h ⟨r.1 - liftP4 g, hg, hne⟩
      have hrg : φ r = φ ⟨liftP4 g, liftP4_mem_R_Delta g⟩ := by
        have : r - ⟨liftP4 g, liftP4_mem_R_Delta g⟩ =
            ⟨r.1 - liftP4 g, mem_R_Delta_of_mem_I_pinch hg⟩ := rfl
        have hsub : φ r - φ ⟨liftP4 g, liftP4_mem_R_Delta g⟩ = 0 := by
          rw [← map_sub, this, hvan]
        exact sub_eq_zero.mp hsub
      have hw_eval : MvPolynomial.eval₂ (Int.castRingHom F) w g = φ ⟨liftP4 g, liftP4_mem_R_Delta g⟩ := by
        let ψ1 : P4 →+* F := MvPolynomial.eval₂Hom (Int.castRingHom F) w
        let ψ2 : P4 →+* F := φ.comp
          { toFun := fun g => ⟨liftP4 g, liftP4_mem_R_Delta g⟩
            map_one' := Subtype.ext (map_one liftP4)
            map_mul' := fun a b => Subtype.ext (map_mul liftP4 a b)
            map_zero' := Subtype.ext (map_zero liftP4)
            map_add' := fun a b => Subtype.ext (map_add liftP4 a b) }
        have heq : ψ1 = ψ2 := by
          apply MvPolynomial.ringHom_ext
          · intro n; simp [ψ1, ψ2]
          · intro i; simp [ψ1, ψ2, w]
        exact RingHom.congr_fun heq g
      change MvPolynomial.eval₂ (Int.castRingHom F) w g = φ r
      rw [hw_eval, hrg]
  right_inv s := by
    rcases s with ⟨x, hx⟩ | ⟨w, hw⟩
    · have hex : ∃ f0 : P6, ∃ hf0 : f0 ∈ I_pinch,
          ((MvPolynomial.eval₂Hom (Int.castRingHom F) x).comp R_Delta.subtype)
            ⟨f0, mem_R_Delta_of_mem_I_pinch hf0⟩ ≠ 0 := by
        rw [← inV_pinch_iff] at hx
        by_contra hall
        push Not at hall
        exact hx hall
      simp only [dif_pos hex]
      congr 1
      apply Subtype.ext
      funext i
      let f0 := Classical.choose hex
      let hf0 := Classical.choose (Classical.choose_spec hex)
      let hne := Classical.choose_spec (Classical.choose_spec hex)
      change MvPolynomial.eval₂ (Int.castRingHom F) x (X i * f0) /
          MvPolynomial.eval₂ (Int.castRingHom F) x f0 = x i
      rw [MvPolynomial.eval₂_mul, eval₂_X]
      exact mul_div_cancel_right₀ _ hne
    · have hnot : ¬ ∃ f0 : P6, ∃ hf0 : f0 ∈ I_pinch,
          pinchWMap w hw ⟨f0, mem_R_Delta_of_mem_I_pinch hf0⟩ ≠ 0 := by
        rintro ⟨f0, hf0, hne⟩
        apply hne
        let g0 := Classical.choose ((mem_R_Delta_iff f0).mp (mem_R_Delta_of_mem_I_pinch hf0))
        have hg0 : f0 - liftP4 g0 ∈ I_pinch :=
          Classical.choose_spec ((mem_R_Delta_iff f0).mp (mem_R_Delta_of_mem_I_pinch hf0))
        have hlg : liftP4 g0 ∈ I_pinch := by
          have : liftP4 g0 = f0 - (f0 - liftP4 g0) := by ring
          rw [this]
          exact I_pinch.sub_mem hf0 hg0
        exact eval_eq_zero_of_liftP4_mem_I_pinch w hw g0 hlg
      simp only [dif_neg hnot]
      congr 1
      apply Subtype.ext
      funext i
      let gi := Classical.choose ((mem_R_Delta_iff (liftP4 (X i))).mp (liftP4_mem_R_Delta (X i)))
      have hgi : liftP4 (X i) - liftP4 gi ∈ I_pinch :=
        Classical.choose_spec ((mem_R_Delta_iff (liftP4 (X i))).mp (liftP4_mem_R_Delta (X i)))
      have hdiff : liftP4 (gi - X i) ∈ I_pinch := by
        have : liftP4 (gi - X i) = -(liftP4 (X i) - liftP4 gi) := by simp [map_sub]
        rw [this]
        exact I_pinch.neg_mem hgi
      have h0 := eval_eq_zero_of_liftP4_mem_I_pinch w hw _ hdiff
      simp only [MvPolynomial.eval₂_sub, eval₂_X] at h0
      exact sub_eq_zero.mp h0

/-! ## Section 3: Universal Polynomial Point Count |Delta(F_q)| = q^6 Over Every Finite Field -/

/-- Quadratic character on a finite field of odd characteristic. -/
private def qchar {F : Type} [Field F] (x : F) : ℤ :=
  if x = 0 then 0 else if IsSquare x then 1 else -1

private lemma card_sq_eq {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) (x : F) :
    (Fintype.card { z : F // z ^ 2 = x } : ℤ) = 1 + qchar x := by
  by_cases hx : x = 0
  · subst hx
    simp [qchar]
  · by_cases hsq : IsSquare x
    · rcases hsq with ⟨r, hr⟩
      have hr0 : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; exact hx hr
      have hrne : r ≠ -r := by
        intro heq
        have : (2 : F) * r = 0 := by linear_combination heq
        exact (mul_eq_zero.mp this).elim h2 hr0
      have hset : { z : F // z ^ 2 = x } ≃ Bool :=
        { toFun := fun ⟨z, _⟩ => decide (z = r)
          invFun := fun b => if b then ⟨r, by rw [sq, ← hr]⟩ else ⟨-r, by rw [neg_sq, sq, ← hr]⟩
          left_inv := fun ⟨z, hz⟩ => by
            have hfac : (z - r) * (z + r) = 0 := by linear_combination hz - hr.symm
            rcases mul_eq_zero.mp hfac with hzr | hznr
            · have hzr' : z = r := sub_eq_zero.mp hzr
              subst hzr'; simp
            · have hznr' : z = -r := eq_neg_of_add_eq_zero_left hznr
              subst hznr'; simp [hrne.symm]
          right_inv := fun b => by cases b <;> simp [hrne.symm] }
      have hc : Fintype.card { z : F // z ^ 2 = x } = 2 := by
        rw [Fintype.card_congr hset, Fintype.card_bool]
      simp [qchar, hx, show IsSquare x from ⟨r, hr⟩, hc]
    · have hemp : IsEmpty { z : F // z ^ 2 = x } :=
        ⟨fun ⟨z, hz⟩ => hsq ⟨z, by rw [← sq, hz]⟩⟩
      simp [qchar, hx, hsq, Fintype.card_eq_zero]

private lemma isSquare_mul_iff_odd {F : Type} [Field F] [Fintype F]
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    IsSquare (x * y) ↔ (IsSquare x ↔ IsSquare y) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hu : ∀ u : Fˣ, IsSquare (u : F) ↔ ∃ k : ℕ, u = g ^ (2 * k) := by
    intro u
    constructor
    · rintro ⟨r, hr⟩
      have hr0 : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; exact u.ne_zero hr
      let ru : Fˣ := Units.mk0 r hr0
      have hru : u = ru ^ 2 := Units.ext (by simpa [ru, sq] using hr)
      obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hg ru)
      dsimp only at hk
      refine ⟨k, ?_⟩
      rw [hru, ← hk, ← pow_mul, mul_comm]
    · rintro ⟨k, hk⟩
      refine ⟨(g ^ k : Fˣ), ?_⟩
      rw [hk, pow_mul', sq]
      simp
  let ux := Units.mk0 x hx
  let uy := Units.mk0 y hy
  by_cases hev : Even (Fintype.card Fˣ)
  · have hodd_g : ¬ IsSquare (g : F) := by
      rintro ⟨r, hr⟩
      have hr0 : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; exact g.ne_zero hr
      obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 r hr0))
      dsimp only at hk
      have hord : orderOf g = Fintype.card Fˣ := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
      have hpow : g ^ (2 * k) = g ^ 1 := by
        rw [pow_one, pow_mul', hk]
        exact Units.ext (by simpa [sq] using hr.symm)
      have h1 : 1 ≤ 2 * k := by
        by_contra hlt
        have hk0 : k = 0 := by omega
        rw [hk0] at hpow
        simp at hpow
        have hcard1 : Fintype.card Fˣ = 1 := by rw [← hord, ← hpow, orderOf_one]
        rcases hev with ⟨m, hm⟩
        omega
      have hdiv : orderOf g ∣ (2 * k - 1) := by
        have hpow' : g ^ (2 * k - 1) = 1 := by
          have := congrArg (· * g⁻¹) hpow
          simpa [← pow_sub_one_mul (show 2 * k ≠ 0 by omega)] using this
        exact orderOf_dvd_of_pow_eq_one hpow'
      rw [hord] at hdiv
      rcases hev with ⟨m, hm⟩
      have h2div : 2 ∣ (2 * k - 1) := dvd_trans ⟨m, by omega⟩ hdiv
      omega
    obtain ⟨kx, hkx⟩ := mem_powers_iff_mem_zpowers.mpr (hg ux)
    obtain ⟨ky, hky⟩ := mem_powers_iff_mem_zpowers.mpr (hg uy)
    dsimp only at hkx hky
    have hsq_pow : ∀ k : ℕ, IsSquare ((g ^ k : Fˣ) : F) ↔ Even k := by
      intro k
      constructor
      · intro hsq
        rw [hu] at hsq
        rcases hsq with ⟨m, hm⟩
        have hord : orderOf g = Fintype.card Fˣ := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
        have hmod : k ≡ 2 * m [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hm
        rw [hord] at hmod
        rcases hev with ⟨c, hc⟩
        have hmod2 : k ≡ 2 * m [MOD 2] := hmod.of_dvd (by rw [hc]; exact ⟨c, by ring⟩)
        rw [Nat.even_iff]
        have h0 : (2 * m) % 2 = 0 := by omega
        exact Eq.trans hmod2 h0
      · rintro ⟨m, hm⟩
        rw [hu]; exact ⟨m, by rw [hm, two_mul]⟩
    have hx_eq : (ux : F) = x := rfl
    have hy_eq : (uy : F) = y := rfl
    have hxy_eq : ((ux * uy : Fˣ) : F) = x * y := rfl
    rw [← hxy_eq, ← hx_eq, ← hy_eq, ← hkx, ← hky, ← pow_add, hsq_pow, hsq_pow, hsq_pow]
    exact Nat.even_add
  · -- In odd Fˣ (i.e. char 2), every element is a square anyway
    have hodd : Odd (Fintype.card Fˣ) := Nat.not_even_iff_odd.mp hev
    have hall : ∀ u : Fˣ, IsSquare (u : F) := by
      intro u
      rcases hodd with ⟨m, hm⟩
      refine ⟨(u ^ (m + 1) : Fˣ), ?_⟩
      have hpow : u ^ (2 * m + 1) = 1 := by rw [← hm]; exact pow_card_eq_one
      have : (u ^ (m + 1)) * (u ^ (m + 1)) = u := by
        rw [← pow_add]
        have : m + 1 + (m + 1) = (2 * m + 1) + 1 := by omega
        rw [this, pow_add, hpow, one_mul, pow_one]
      exact congrArg Units.val this.symm
    have h1 : IsSquare (x * y) := hall (Units.mk0 (x * y) (mul_ne_zero hx hy))
    have h2 : IsSquare x := hall ux
    have h3 : IsSquare y := hall uy
    simp [h1, h2, h3]

private lemma qchar_mul {F : Type} [Field F] [Fintype F] (x y : F) :
    qchar (x * y) = qchar x * qchar y := by
  by_cases hx : x = 0
  · simp [qchar, hx]
  · by_cases hy : y = 0
    · simp [qchar, hy]
    · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      simp only [qchar, hx, hy, hxy, ↓reduceIte, isSquare_mul_iff_odd hx hy]
      by_cases sx : IsSquare x <;> by_cases sy : IsSquare y <;> simp [sx, sy]

private lemma exists_nonsquare_odd {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) :
    ∃ g : F, g ≠ 0 ∧ ¬ IsSquare g := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hcard_even : Even (Fintype.card Fˣ) := by
    have hneg1 : (-1 : Fˣ) ≠ 1 := by
      intro h
      have h' : (-1 : F) = 1 := congrArg Units.val h
      apply h2
      linear_combination -h'
    have hord2 : orderOf (-1 : Fˣ) = 2 := by
      rw [orderOf_eq_prime_iff]
      exact ⟨by simp, hneg1⟩
    have hdvd : 2 ∣ Fintype.card Fˣ := hord2 ▸ orderOf_dvd_card
    exact even_iff_two_dvd.mpr hdvd
  refine ⟨(g : F), g.ne_zero, ?_⟩
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; exact g.ne_zero hr
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 r hr0))
  dsimp only at hk
  have hord : orderOf g = Fintype.card Fˣ := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  have hpow : g ^ (2 * k) = g ^ 1 := by
    rw [pow_one, pow_mul', hk]
    exact Units.ext (by simpa [sq] using hr.symm)
  have h1 : 1 ≤ 2 * k := by
    by_contra hlt
    have hk0 : k = 0 := by omega
    rw [hk0] at hpow
    simp at hpow
    have hcard1 : Fintype.card Fˣ = 1 := by rw [← hord, ← hpow, orderOf_one]
    rcases hcard_even with ⟨m, hm⟩
    omega
  have hdiv : orderOf g ∣ (2 * k - 1) := by
    have hpow' : g ^ (2 * k - 1) = 1 := by
      have := congrArg (· * g⁻¹) hpow
      simpa [← pow_sub_one_mul (show 2 * k ≠ 0 by omega)] using this
    exact orderOf_dvd_of_pow_eq_one hpow'
  rw [hord] at hdiv
  rcases hcard_even with ⟨m, hm⟩
  have h2div : 2 ∣ (2 * k - 1) := dvd_trans ⟨m, by omega⟩ hdiv
  omega

private lemma sum_qchar {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) :
    ∑ a : F, qchar a = 0 := by
  obtain ⟨g, hg0, hgns⟩ := exists_nonsquare_odd h2
  have hqg : qchar g = -1 := by simp [qchar, hg0, hgns]
  have hmul : ∑ a : F, qchar (g * a) = ∑ a : F, qchar a := by
    refine Fintype.sum_equiv (Equiv.mulLeft₀ g hg0) _ _ (fun _ => rfl)
  have hfact : ∑ a : F, qchar (g * a) = -(∑ a : F, qchar a) := by
    simp_rw [qchar_mul, hqg, neg_one_mul, Finset.sum_neg_distrib]
  linarith

private lemma sum_qchar_sq_add_four {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) :
    ∑ a : F, qchar (a ^ 2 + 4) = -1 := by
  have hconic : Fintype.card { p : F × F // p.2 ^ 2 = p.1 ^ 2 + 4 } = Fintype.card F - 1 := by
    have h4 : (4 : F) ≠ 0 := by
      intro h0
      have : (2 : F) * 2 = 0 := by linear_combination h0
      exact (mul_eq_zero.mp this).elim h2 h2
    let e : { p : F × F // p.2 ^ 2 = p.1 ^ 2 + 4 } ≃ Fˣ :=
      { toFun := fun ⟨⟨a, s⟩, hs⟩ =>
          Units.mk0 (s + a) (by
            intro h0
            have : (s - a) * (s + a) = 4 := by linear_combination hs
            rw [h0, mul_zero] at this
            exact h4 this.symm)
        invFun := fun r =>
          ⟨((r.1 - 4 * r.1⁻¹) / 2, (r.1 + 4 * r.1⁻¹) / 2), by
            have hr : r.1 ≠ 0 := r.ne_zero
            field_simp [h2, hr]
            ring⟩
        left_inv := fun ⟨⟨a, s⟩, hs⟩ => by
          apply Subtype.ext
          have hr : s + a ≠ 0 := by
            intro h0
            have : (s - a) * (s + a) = 4 := by linear_combination hs
            rw [h0, mul_zero] at this
            exact h4 this.symm
          have hsub : s - a = 4 * (s + a)⁻¹ := by
            field_simp [hr]
            linear_combination hs
          ext <;> dsimp <;> field_simp [h2, hr]
          · linear_combination hs
          · linear_combination -hs
        right_inv := fun r => by
          apply Units.ext
          dsimp
          field_simp [h2]
          ring }
    rw [Fintype.card_congr e, Fintype.card_units]
  have hsum_card :
      (Fintype.card { p : F × F // p.2 ^ 2 = p.1 ^ 2 + 4 } : ℤ) =
        ∑ a : F, (1 + qchar (a ^ 2 + 4)) := by
    have heq : { p : F × F // p.2 ^ 2 = p.1 ^ 2 + 4 } ≃ Σ a : F, { s : F // s ^ 2 = a ^ 2 + 4 } :=
      { toFun := fun ⟨⟨a, s⟩, hs⟩ => ⟨a, ⟨s, hs⟩⟩
        invFun := fun ⟨a, ⟨s, hs⟩⟩ => ⟨⟨a, s⟩, hs⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_sigma]
    push_cast
    refine Finset.sum_congr rfl fun a _ => card_sq_eq h2 (a ^ 2 + 4)
  rw [hconic] at hsum_card
  have hqpos : 1 ≤ Fintype.card F := Fintype.card_pos
  have hcast : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := Int.ofNat_sub hqpos
  rw [hcast, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum_card
  linarith

private lemma odd_count_balance {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) :
    Fintype.card { x : Fin 6 → F // InV I_S2 x } + Fintype.card { x : Fin 6 → F // InV I_E2 x } =
    Fintype.card { w : Fin 4 → F // InW I_W1 w } + Fintype.card { w : Fin 4 → F // InW I_W2 w } := by
  let E2p := { ab : F × F // ab.2 ^ 2 = ab.1 ^ 3 + 4 * ab.1 }
  let E2b := { uz : F × F // uz.2 ^ 2 = uz.1 ^ 3 - uz.1 }
  let qchar0 : F → ℤ := fun a => if a = 0 then 1 else qchar a
  -- Step 1: |V1| = sum over (a,b) in E2p, sum over u in F, (1 + qchar0 a * qchar (u^3 - u))
  have hV1 :
      (Fintype.card { x : Fin 6 → F // InV I_S2 x } : ℤ) =
        ∑ ab : E2p, ∑ u : F, (1 + qchar0 ab.1.1 * qchar (u ^ 3 - u)) := by
    let fiber (ab : E2p) (u : F) :=
      { zz : F × F //
          zz.1 ^ 2 = ab.1.1 * (u ^ 3 - u) ∧
          zz.2 ^ 2 = (ab.1.1 ^ 2 + 4) * (u ^ 3 - u) ∧
          ab.1.2 * zz.1 = ab.1.1 * zz.2 ∧
          (ab.1.1 ^ 2 + 4) * zz.1 = ab.1.2 * zz.2 }
    have he1 : { x : Fin 6 → F // InV I_S2 x } ≃ Σ ab : E2p, Σ u : F, fiber ab u :=
      { toFun := fun ⟨x, hx⟩ => by
          rw [inV_S2_iff] at hx
          exact ⟨⟨(x 1, x 2), sub_eq_zero.mp (by linear_combination hx.2.1)⟩, x 3,
            ⟨(x 4, x 5),
              sub_eq_zero.mp hx.2.2.1, sub_eq_zero.mp hx.2.2.2.1,
              sub_eq_zero.mp hx.2.2.2.2.1, sub_eq_zero.mp hx.2.2.2.2.2⟩⟩
        invFun := fun ⟨⟨⟨a, b⟩, hab⟩, u, ⟨⟨z1, z2⟩, hz1, hz2, hz3, hz4⟩⟩ =>
          ⟨![2⁻¹, a, b, u, z1, z2], by
            rw [inV_S2_iff]
            refine ⟨by simp [mul_inv_cancel₀ h2], by dsimp; linear_combination hab,
              sub_eq_zero.mpr hz1, sub_eq_zero.mpr hz2,
              sub_eq_zero.mpr hz3, sub_eq_zero.mpr hz4⟩⟩
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          rw [inV_S2_iff] at hx
          have ht : x 0 = 2⁻¹ := by
            have : 2 * x 0 = 1 := sub_eq_zero.mp hx.1
            field_simp [h2]; linear_combination this
          funext i; fin_cases i <;> simp [ht]
        right_inv := fun ⟨⟨⟨a, b⟩, hab⟩, u, ⟨⟨z1, z2⟩, hz1, hz2, hz3, hz4⟩⟩ => rfl }
    rw [Fintype.card_congr he1, Fintype.card_sigma]
    push_cast
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [Fintype.card_sigma]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rcases ab with ⟨⟨a, b⟩, hab⟩
    by_cases ha : a = 0
    · have hb : b = 0 := by
        have : b ^ 2 = 0 := by rw [hab, ha]; ring
        exact sq_eq_zero_iff.mp this
      have hfib : fiber ⟨(a, b), hab⟩ u ≃ { z2 : F // z2 ^ 2 = 4 * (u ^ 3 - u) } :=
        { toFun := fun ⟨⟨z1, z2⟩, _, hz2, _, _⟩ => ⟨z2, by simpa [ha] using hz2⟩
          invFun := fun ⟨z2, hz2⟩ => ⟨(0, z2), by simp [ha], by simpa [ha] using hz2,
            by simp [ha, hb], by simp [ha, hb]⟩
          left_inv := fun ⟨⟨z1, z2⟩, hz1, _, _, _⟩ => by
            apply Subtype.ext; ext
            · have : z1 ^ 2 = 0 := by simpa [ha] using hz1
              exact (sq_eq_zero_iff.mp this).symm
            · rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr hfib, card_sq_eq h2 (4 * (u ^ 3 - u))]
      have hq4 : qchar (4 : F) = 1 := by
        have h4ne : (4 : F) ≠ 0 := by
          intro h0; exact (mul_eq_zero.mp (show (2 : F) * 2 = 0 by linear_combination h0)).elim h2 h2
        have h4sq : IsSquare (4 : F) := ⟨2, by ring⟩
        simp [qchar, h4ne, h4sq]
      rw [qchar_mul, hq4]
      simp [qchar0, ha]
    · have hfib : fiber ⟨(a, b), hab⟩ u ≃ { z1 : F // z1 ^ 2 = a * (u ^ 3 - u) } :=
        { toFun := fun ⟨⟨z1, _⟩, hz1, _, _, _⟩ => ⟨z1, hz1⟩
          invFun := fun ⟨z1, hz1⟩ =>
            ⟨(z1, b / a * z1), hz1,
              by
                field_simp [ha]
                linear_combination b ^ 2 * hz1 + a * (u ^ 3 - u) * hab,
              by field_simp [ha],
              by field_simp [ha]; linear_combination -z1 * hab⟩
          left_inv := fun ⟨⟨z1, z2⟩, _, _, hz3, _⟩ => by
            apply Subtype.ext; ext
            · rfl
            · field_simp [ha]; exact hz3
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr hfib, card_sq_eq h2 (a * (u ^ 3 - u)), qchar_mul]
      simp [qchar0, ha]
  -- Step 2: sum over E2p of qchar0 a = -1
  have hsum_E2p : ∑ ab : E2p, qchar0 ab.1.1 = -1 := by
    let he2 : E2p ≃ Σ a : F, { b : F // b ^ 2 = a ^ 3 + 4 * a } :=
      { toFun := fun ⟨⟨a, b⟩, hab⟩ => ⟨a, ⟨b, hab⟩⟩
        invFun := fun ⟨a, ⟨b, hab⟩⟩ => ⟨⟨a, b⟩, hab⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv he2 (fun ab : E2p => qchar0 ab.1.1) (fun p => qchar0 p.1) (fun _ => rfl),
      Fintype.sum_sigma]
    have hinner : ∀ a : F, ∑ _b : { b : F // b ^ 2 = a ^ 3 + 4 * a }, qchar0 a =
        (1 + qchar (a ^ 3 + 4 * a)) * qchar0 a := by
      intro a
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_sq_eq h2]
    simp_rw [hinner]
    have hsplit : ∑ a : F, (1 + qchar (a ^ 3 + 4 * a)) * qchar0 a =
        (1 + qchar ((0 : F) ^ 3 + 4 * 0)) * qchar0 0 +
          ∑ a ∈ Finset.univ.erase (0 : F), (1 + qchar (a ^ 3 + 4 * a)) * qchar0 a := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
    rw [hsplit]
    have h0term : (1 + qchar ((0 : F) ^ 3 + 4 * 0)) * qchar0 0 = 1 := by
      simp [qchar, qchar0]
    have hnz : ∀ a ∈ Finset.univ.erase (0 : F),
        (1 + qchar (a ^ 3 + 4 * a)) * qchar0 a = qchar a + qchar (a ^ 2 + 4) := by
      intro a ha
      have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
      have hfac : a ^ 3 + 4 * a = a * (a ^ 2 + 4) := by ring
      have hqsq : qchar a * qchar a = 1 := by
        simp only [qchar, ha0, ↓reduceIte]
        by_cases hs : IsSquare a <;> simp [hs]
      rw [hfac, qchar_mul]
      simp only [qchar0, ha0, ↓reduceIte]
      linear_combination qchar (a ^ 2 + 4) * hqsq
    rw [h0term, Finset.sum_congr rfl hnz, Finset.sum_add_distrib]
    have hs1 : ∑ a ∈ Finset.univ.erase (0 : F), qchar a = 0 := by
      have := sum_qchar h2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))] at this
      have hq0 : qchar (0 : F) = 0 := by simp [qchar]
      linarith
    have hs2 : ∑ a ∈ Finset.univ.erase (0 : F), qchar (a ^ 2 + 4) = -2 := by
      have := sum_qchar_sq_add_four h2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))] at this
      have hq4 : qchar ((0 : F) ^ 2 + 4) = 1 := by
        have h4ne : (4 : F) ≠ 0 := by
          intro h0; exact (mul_eq_zero.mp (show (2 : F) * 2 = 0 by linear_combination h0)).elim h2 h2
        have h4sq : IsSquare (4 : F) := ⟨2, by ring⟩
        simp [qchar, h4ne, h4sq]
      linarith
    linarith
  -- Step 3: |V2| = |E2b| = sum u, (1 + qchar (u^3 - u))
  have hV2 : (Fintype.card { x : Fin 6 → F // InV I_E2 x } : ℤ) =
      (Fintype.card F : ℤ) + ∑ u : F, qchar (u ^ 3 - u) := by
    have he : { x : Fin 6 → F // InV I_E2 x } ≃ Σ u : F, { z1 : F // z1 ^ 2 = u ^ 3 - u } :=
      { toFun := fun ⟨x, hx⟩ => by
          rw [inV_E2_iff] at hx
          exact ⟨x 3, ⟨x 4, sub_eq_zero.mp hx.2.2.2.2⟩⟩
        invFun := fun ⟨u, ⟨z1, hz1⟩⟩ =>
          ⟨![2⁻¹, 0, 1, u, z1, 0], by
            rw [inV_E2_iff]
            exact ⟨by simp [mul_inv_cancel₀ h2], rfl, sub_self 1, rfl, sub_eq_zero.mpr hz1⟩⟩
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          rw [inV_E2_iff] at hx
          have ht : x 0 = 2⁻¹ := by
            have : 2 * x 0 = 1 := sub_eq_zero.mp hx.1
            field_simp [h2]; linear_combination this
          have hb : x 2 = 1 := sub_eq_zero.mp hx.2.2.1
          funext i; fin_cases i <;> simp [ht, hx.2.1, hb, hx.2.2.2.1]
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr he, Fintype.card_sigma]
    push_cast
    simp_rw [card_sq_eq h2]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  -- Step 4: |W1| = |E2p| * q and |W2| = q
  have hW1 : Fintype.card { w : Fin 4 → F // InW I_W1 w } = Fintype.card E2p * Fintype.card F := by
    have he : { w : Fin 4 → F // InW I_W1 w } ≃ E2p × F :=
      { toFun := fun ⟨w, hw⟩ => by
          rw [inW_W1_iff] at hw
          exact ⟨⟨(w 1, w 2), sub_eq_zero.mp (by linear_combination hw.2)⟩, w 3⟩
        invFun := fun ⟨⟨⟨a, b⟩, hab⟩, u⟩ =>
          ⟨![2⁻¹, a, b, u], by
            rw [inW_W1_iff]
            exact ⟨by simp [mul_inv_cancel₀ h2], by dsimp; linear_combination hab⟩⟩
        left_inv := fun ⟨w, hw⟩ => by
          apply Subtype.ext
          rw [inW_W1_iff] at hw
          have ht : w 0 = 2⁻¹ := by
            have : 2 * w 0 = 1 := sub_eq_zero.mp hw.1
            field_simp [h2]; linear_combination this
          funext i; fin_cases i <;> simp [ht]
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr he, Fintype.card_prod]
  have hW2 : Fintype.card { w : Fin 4 → F // InW I_W2 w } = Fintype.card F := by
    have he : { w : Fin 4 → F // InW I_W2 w } ≃ F :=
      { toFun := fun ⟨w, _⟩ => w 3
        invFun := fun u => ⟨![2⁻¹, 0, 1, u], by
          rw [inW_W2_iff]; exact ⟨by simp [mul_inv_cancel₀ h2], rfl, sub_self 1⟩⟩
        left_inv := fun ⟨w, hw⟩ => by
          apply Subtype.ext
          rw [inW_W2_iff] at hw
          have ht : w 0 = 2⁻¹ := by
            have : 2 * w 0 = 1 := sub_eq_zero.mp hw.1
            field_simp [h2]; linear_combination this
          have hb : w 2 = 1 := sub_eq_zero.mp hw.2.2
          funext i; fin_cases i <;> simp [ht, hw.2.1, hb]
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr he]
  -- Combine Steps 1-4 in Z
  have hZ :
      (Fintype.card { x : Fin 6 → F // InV I_S2 x } : ℤ) +
        (Fintype.card { x : Fin 6 → F // InV I_E2 x } : ℤ) =
      (Fintype.card { w : Fin 4 → F // InW I_W1 w } : ℤ) +
        (Fintype.card { w : Fin 4 → F // InW I_W2 w } : ℤ) := by
    rw [hV1, hV2, hW1, hW2]
    have hexp :
        (∑ ab : E2p, ∑ u : F, (1 + qchar0 ab.1.1 * qchar (u ^ 3 - u))) =
        (Fintype.card E2p : ℤ) * (Fintype.card F : ℤ) +
          (∑ ab : E2p, qchar0 ab.1.1) * (∑ u : F, qchar (u ^ 3 - u)) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hexp, hsum_E2p]
    push_cast
    ring
  exact_mod_cast hZ

/-- Eisenstein integers Z[zeta_3] represented as pairs (a, b) = a + b * zeta_3 with zeta_3^2 + zeta_3 + 1 = 0. -/
private structure Eisenstein where
  a : ℤ
  b : ℤ
  deriving DecidableEq

private abbrev eZero : Eisenstein := ⟨0, 0⟩
private abbrev eOne : Eisenstein := ⟨1, 0⟩
private abbrev eAdd (x y : Eisenstein) : Eisenstein := ⟨x.a + y.a, x.b + y.b⟩
private abbrev eNeg (x : Eisenstein) : Eisenstein := ⟨-x.a, -x.b⟩
private abbrev eMul (x y : Eisenstein) : Eisenstein :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

private instance : CommRing Eisenstein where
  add := eAdd
  add_assoc x y z := by
    cases x; cases y; cases z
    show eAdd (eAdd _ _) _ = eAdd _ (eAdd _ _)
    exact congrArg₂ Eisenstein.mk (by dsimp [eAdd]; ring) (by dsimp [eAdd]; ring)
  zero := eZero
  zero_add x := by
    cases x; show eAdd eZero _ = _
    exact congrArg₂ Eisenstein.mk (by dsimp [eAdd, eZero]; ring) (by dsimp [eAdd, eZero]; ring)
  add_zero x := by
    cases x; show eAdd _ eZero = _
    exact congrArg₂ Eisenstein.mk (by dsimp [eAdd, eZero]; ring) (by dsimp [eAdd, eZero]; ring)
  nsmul n x := ⟨(n : ℤ) * x.a, (n : ℤ) * x.b⟩
  nsmul_zero x := by
    cases x; show Eisenstein.mk _ _ = eZero
    exact congrArg₂ Eisenstein.mk (by dsimp [eZero]; ring) (by dsimp [eZero]; ring)
  nsmul_succ n x := by
    cases x; show Eisenstein.mk _ _ = eAdd (Eisenstein.mk _ _) _
    exact congrArg₂ Eisenstein.mk (by dsimp [eAdd]; push_cast; ring) (by dsimp [eAdd]; push_cast; ring)
  neg := eNeg
  zsmul n x := ⟨n * x.a, n * x.b⟩
  zsmul_zero' x := by
    cases x; show Eisenstein.mk _ _ = eZero
    exact congrArg₂ Eisenstein.mk (by dsimp [eZero]; ring) (by dsimp [eZero]; ring)
  zsmul_succ' n x := by
    cases x; show Eisenstein.mk _ _ = eAdd (Eisenstein.mk _ _) _
    exact congrArg₂ Eisenstein.mk (by dsimp [eAdd]; push_cast; ring) (by dsimp [eAdd]; push_cast; ring)
  zsmul_neg' n x := by
    cases x; show Eisenstein.mk _ _ = eNeg (Eisenstein.mk _ _)
    exact congrArg₂ Eisenstein.mk (by dsimp [eNeg]; simp [Int.negSucc_eq]; ring)
      (by dsimp [eNeg]; simp [Int.negSucc_eq]; ring)
  neg_add_cancel x := by
    cases x; show eAdd (eNeg _) _ = eZero
    exact congrArg₂ Eisenstein.mk (by dsimp [eAdd, eNeg, eZero]; ring) (by dsimp [eAdd, eNeg, eZero]; ring)
  add_comm x y := by
    cases x; cases y; show eAdd _ _ = eAdd _ _
    exact congrArg₂ Eisenstein.mk (by dsimp [eAdd]; ring) (by dsimp [eAdd]; ring)
  mul := eMul
  left_distrib x y z := by
    cases x; cases y; cases z; show eMul _ (eAdd _ _) = eAdd (eMul _ _) (eMul _ _)
    exact congrArg₂ Eisenstein.mk (by dsimp [eAdd, eMul]; ring) (by dsimp [eAdd, eMul]; ring)
  right_distrib x y z := by
    cases x; cases y; cases z; show eMul (eAdd _ _) _ = eAdd (eMul _ _) (eMul _ _)
    exact congrArg₂ Eisenstein.mk (by dsimp [eAdd, eMul]; ring) (by dsimp [eAdd, eMul]; ring)
  zero_mul x := by
    cases x; show eMul eZero _ = eZero
    exact congrArg₂ Eisenstein.mk (by dsimp [eMul, eZero]; ring) (by dsimp [eMul, eZero]; ring)
  mul_zero x := by
    cases x; show eMul _ eZero = eZero
    exact congrArg₂ Eisenstein.mk (by dsimp [eMul, eZero]; ring) (by dsimp [eMul, eZero]; ring)
  mul_assoc x y z := by
    cases x; cases y; cases z; show eMul (eMul _ _) _ = eMul _ (eMul _ _)
    exact congrArg₂ Eisenstein.mk (by dsimp [eMul]; ring) (by dsimp [eMul]; ring)
  one := eOne
  one_mul x := by
    cases x; show eMul eOne _ = _
    exact congrArg₂ Eisenstein.mk (by dsimp [eMul, eOne]; ring) (by dsimp [eMul, eOne]; ring)
  mul_one x := by
    cases x; show eMul _ eOne = _
    exact congrArg₂ Eisenstein.mk (by dsimp [eMul, eOne]; ring) (by dsimp [eMul, eOne]; ring)
  mul_comm x y := by
    cases x; cases y; show eMul _ _ = eMul _ _
    exact congrArg₂ Eisenstein.mk (by dsimp [eMul]; ring) (by dsimp [eMul]; ring)
  natCast n := ⟨n, 0⟩
  natCast_zero := rfl
  natCast_succ n := by
    show Eisenstein.mk _ _ = eAdd (Eisenstein.mk _ _) eOne
    exact congrArg₂ Eisenstein.mk (by simp [eAdd, eOne]) rfl
  intCast n := ⟨n, 0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    show Eisenstein.mk _ _ = eNeg (Eisenstein.mk _ _)
    exact congrArg₂ Eisenstein.mk (by dsimp [eNeg]; simp [Int.negSucc_eq]) rfl

private lemma eZero_def : (0 : Eisenstein) = ⟨0, 0⟩ := rfl
private lemma eOne_def : (1 : Eisenstein) = ⟨1, 0⟩ := rfl
private lemma eAdd_def (a1 b1 a2 b2 : ℤ) :
    (⟨a1, b1⟩ : Eisenstein) + ⟨a2, b2⟩ = ⟨a1 + a2, b1 + b2⟩ := rfl
private lemma eMul_def (a1 b1 a2 b2 : ℤ) :
    (⟨a1, b1⟩ : Eisenstein) * ⟨a2, b2⟩ = ⟨a1 * a2 - b1 * b2, a1 * b2 + b1 * a2 - b1 * b2⟩ := rfl
private lemma eNeg_def (a1 b1 : ℤ) : -(⟨a1, b1⟩ : Eisenstein) = ⟨-a1, -b1⟩ := rfl

private def eOmega : Eisenstein := ⟨0, 1⟩

private lemma eOmega_sq_add : eOmega ^ 2 + eOmega + 1 = 0 := by decide
private lemma eOmega_cube : eOmega ^ 3 = 1 := by decide
private lemma eOmega_ne_one : eOmega ≠ 1 := by decide

/-- Cubic character on a finite field F of char 2 with a chosen root omega of omega^2 + omega + 1 = 0. -/
private def cchar {F : Type} [Field F] [Fintype F] (ω : F) (x : F) : Eisenstein :=
  let m := (Fintype.card F - 1) / 3
  if x = 0 then 0
  else if x ^ m = 1 then 1
  else if x ^ m = ω then eOmega
  else eOmega ^ 2

private lemma char2_omega_props {F : Type} [Field F] [Fintype F]
    (h2 : (2 : F) = 0) (ω : F) (hω : ω ^ 2 + ω + 1 = 0) :
    ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 3 = 1 ∧ 3 ∣ (Fintype.card F - 1) := by
  have hω0 : ω ≠ 0 := by intro h0; rw [h0] at hω; simp at hω
  have hω1 : ω ≠ 1 := by
    intro h1
    rw [h1] at hω
    have : (1 : F) = 0 := by linear_combination hω - h2
    exact one_ne_zero this
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hord : orderOf (Units.mk0 ω hω0) = 3 := by
    rw [orderOf_eq_prime_iff]
    exact ⟨Units.ext (by simpa using hω3), fun h => hω1 (congrArg Units.val h)⟩
  have hdvd : 3 ∣ (Fintype.card F - 1) := by
    have := orderOf_dvd_card (x := Units.mk0 ω hω0)
    rw [hord, Fintype.card_units] at this
    exact this
  exact ⟨hω0, hω1, hω3, hdvd⟩

private lemma char2_omega_sq_ne {F : Type} [Field F] [Fintype F]
    (h2 : (2 : F) = 0) (ω : F) (hω : ω ^ 2 + ω + 1 = 0) :
    ω ^ 2 ≠ 1 ∧ ω ^ 2 ≠ ω := by
  have ⟨hω0, hω1, _, _⟩ := char2_omega_props h2 ω hω
  refine ⟨?_, ?_⟩
  · intro h
    exact hω0 (by linear_combination hω - h - h2)
  · intro h
    exact (mul_eq_zero.mp (show ω * (ω - 1) = 0 by linear_combination h)).elim hω0
      (fun h' => hω1 (sub_eq_zero.mp h'))

private lemma cchar_pow_cases {F : Type} [Field F] [Fintype F]
    (h2 : (2 : F) = 0) (ω : F) (hω : ω ^ 2 + ω + 1 = 0) {x : F} (hx : x ≠ 0) :
    x ^ ((Fintype.card F - 1) / 3) = 1 ∨
    x ^ ((Fintype.card F - 1) / 3) = ω ∨
    x ^ ((Fintype.card F - 1) / 3) = ω ^ 2 := by
  have ⟨_, _, _, hdvd⟩ := char2_omega_props h2 ω hω
  let m := (Fintype.card F - 1) / 3
  have hm : 3 * m = Fintype.card F - 1 := Nat.mul_div_cancel' hdvd
  have hcube : (x ^ m) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, hm]
    exact FiniteField.pow_card_sub_one_eq_one x hx
  have hfac : (x ^ m - 1) * (x ^ m - ω) * (x ^ m - ω ^ 2) = 0 := by
    linear_combination hcube - (x ^ m) ^ 2 * hω + x ^ m * ω * hω - (ω - 1) * hω
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2'
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2'))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

private lemma cchar_eq_one_of_pow {F : Type} [Field F] [Fintype F]
    (ω : F) {x : F} (hx : x ≠ 0) (h1 : x ^ ((Fintype.card F - 1) / 3) = 1) :
    cchar ω x = 1 := by
  simp only [cchar, hx, h1, ↓reduceIte]

private lemma cchar_eq_eOmega_of_pow {F : Type} [Field F] [Fintype F]
    (h2 : (2 : F) = 0) (ω : F) (hω : ω ^ 2 + ω + 1 = 0)
    {x : F} (hx : x ≠ 0) (h1 : x ^ ((Fintype.card F - 1) / 3) = ω) :
    cchar ω x = eOmega := by
  have ⟨_, hω1, _, _⟩ := char2_omega_props h2 ω hω
  simp only [cchar, hx, h1, hω1, ↓reduceIte]

private lemma cchar_eq_eOmega_sq_of_pow {F : Type} [Field F] [Fintype F]
    (h2 : (2 : F) = 0) (ω : F) (hω : ω ^ 2 + ω + 1 = 0)
    {x : F} (hx : x ≠ 0) (h1 : x ^ ((Fintype.card F - 1) / 3) = ω ^ 2) :
    cchar ω x = eOmega ^ 2 := by
  have ⟨hω2_ne_1, hω2_ne_ω⟩ := char2_omega_sq_ne h2 ω hω
  simp only [cchar, hx, h1, hω2_ne_1, hω2_ne_ω, ↓reduceIte]

private lemma cchar_mul {F : Type} [Field F] [Fintype F]
    (h2 : (2 : F) = 0) (ω : F) (hω : ω ^ 2 + ω + 1 = 0) (x y : F) :
    cchar ω (x * y) = cchar ω x * cchar ω y := by
  have ⟨_, _, hω3, _⟩ := char2_omega_props h2 ω hω
  by_cases hx : x = 0
  · simp [cchar, hx]
  · by_cases hy : y = 0
    · simp [cchar, hy]
    · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      have h11 : (1 : F) * 1 = 1 := one_mul 1
      have h1w : (1 : F) * ω = ω := one_mul ω
      have h1w2 : (1 : F) * ω ^ 2 = ω ^ 2 := one_mul (ω ^ 2)
      have hw1 : ω * 1 = ω := mul_one ω
      have hww : ω * ω = ω ^ 2 := (sq ω).symm
      have hww2 : ω * ω ^ 2 = 1 := by linear_combination hω3
      have hw21 : ω ^ 2 * 1 = ω ^ 2 := mul_one (ω ^ 2)
      have hw2w : ω ^ 2 * ω = 1 := by linear_combination hω3
      have hw2w2 : ω ^ 2 * ω ^ 2 = ω := by linear_combination ω * hω3
      rcases cchar_pow_cases h2 ω hω hx with hx1 | hx2 | hx3 <;>
      rcases cchar_pow_cases h2 ω hω hy with hy1 | hy2 | hy3
      · rw [cchar_eq_one_of_pow ω hx hx1, cchar_eq_one_of_pow ω hy hy1,
          cchar_eq_one_of_pow ω hxy (by rw [mul_pow, hx1, hy1, h11])]; decide
      · rw [cchar_eq_one_of_pow ω hx hx1, cchar_eq_eOmega_of_pow h2 ω hω hy hy2,
          cchar_eq_eOmega_of_pow h2 ω hω hxy (by rw [mul_pow, hx1, hy2, h1w])]; decide
      · rw [cchar_eq_one_of_pow ω hx hx1, cchar_eq_eOmega_sq_of_pow h2 ω hω hy hy3,
          cchar_eq_eOmega_sq_of_pow h2 ω hω hxy (by rw [mul_pow, hx1, hy3, h1w2])]; decide
      · rw [cchar_eq_eOmega_of_pow h2 ω hω hx hx2, cchar_eq_one_of_pow ω hy hy1,
          cchar_eq_eOmega_of_pow h2 ω hω hxy (by rw [mul_pow, hx2, hy1, hw1])]; decide
      · rw [cchar_eq_eOmega_of_pow h2 ω hω hx hx2, cchar_eq_eOmega_of_pow h2 ω hω hy hy2,
          cchar_eq_eOmega_sq_of_pow h2 ω hω hxy (by rw [mul_pow, hx2, hy2, hww])]; decide
      · rw [cchar_eq_eOmega_of_pow h2 ω hω hx hx2, cchar_eq_eOmega_sq_of_pow h2 ω hω hy hy3,
          cchar_eq_one_of_pow ω hxy (by rw [mul_pow, hx2, hy3, hww2])]; decide
      · rw [cchar_eq_eOmega_sq_of_pow h2 ω hω hx hx3, cchar_eq_one_of_pow ω hy hy1,
          cchar_eq_eOmega_sq_of_pow h2 ω hω hxy (by rw [mul_pow, hx3, hy1, hw21])]; decide
      · rw [cchar_eq_eOmega_sq_of_pow h2 ω hω hx hx3, cchar_eq_eOmega_of_pow h2 ω hω hy hy2,
          cchar_eq_one_of_pow ω hxy (by rw [mul_pow, hx3, hy2, hw2w])]; decide
      · rw [cchar_eq_eOmega_sq_of_pow h2 ω hω hx hx3, cchar_eq_eOmega_sq_of_pow h2 ω hω hy hy3,
          cchar_eq_eOmega_of_pow h2 ω hω hxy (by rw [mul_pow, hx3, hy3, hw2w2])]; decide

private lemma cchar_cube_eq_one {F : Type} [Field F] [Fintype F]
    (h2 : (2 : F) = 0) (ω : F) (hω : ω ^ 2 + ω + 1 = 0) {x : F} (hx : x ≠ 0) :
    cchar ω x ^ 3 = 1 := by
  rcases cchar_pow_cases h2 ω hω hx with h1 | h2' | h3
  · rw [cchar_eq_one_of_pow ω hx h1]; decide
  · rw [cchar_eq_eOmega_of_pow h2 ω hω hx h2']; decide
  · rw [cchar_eq_eOmega_sq_of_pow h2 ω hω hx h3]; decide

private lemma card_cube_eq {F : Type} [Field F] [Fintype F]
    (h2 : (2 : F) = 0) (ω : F) (hω : ω ^ 2 + ω + 1 = 0) (x : F) :
    ((Fintype.card { z : F // z ^ 3 = x } : ℕ) : Eisenstein) =
      1 + cchar ω x + cchar ω x ^ 2 := by
  have ⟨hω0, hω1, hω3, hdvd⟩ := char2_omega_props h2 ω hω
  let m := (Fintype.card F - 1) / 3
  have hm : 3 * m = Fintype.card F - 1 := Nat.mul_div_cancel' hdvd
  have ⟨hω2_ne_1, hω2_ne_ω⟩ := char2_omega_sq_ne h2 ω hω
  by_cases hx : x = 0
  · subst hx
    have huniq : Fintype.card { z : F // z ^ 3 = (0 : F) } = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨0, by simp⟩, fun ⟨z, hz⟩ => Subtype.ext (eq_zero_of_pow_eq_zero hz)⟩
    rw [huniq]
    simp [cchar]
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    let ux := Units.mk0 x hx
    obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hg ux)
    dsimp only at hk
    have hord : orderOf g = Fintype.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    have hcube_iff : (∃ r : F, r ^ 3 = x) ↔ x ^ m = 1 := by
      constructor
      · rintro ⟨r, hr⟩
        have hr0 : r ≠ 0 := by intro h0; rw [h0, zero_pow (by decide)] at hr; exact hx hr.symm
        rw [← hr, ← pow_mul, hm]
        exact FiniteField.pow_card_sub_one_eq_one r hr0
      · intro hxm
        have hpow : g ^ (k * m) = 1 := by
          rw [pow_mul, hk]
          exact Units.ext (by simpa [ux] using hxm)
        have hdiv_km : (3 * m) ∣ (k * m) := by
          rw [hm, ← hord]
          exact orderOf_dvd_of_pow_eq_one hpow
        have hmpos : 0 < m := by
          have : 3 ≤ Fintype.card F - 1 := Nat.le_of_dvd (by
            have : 2 ≤ Fintype.card F := Fintype.one_lt_card
            have : Fintype.card F ≠ 2 := by
              intro hc
              have hcard_u : Fintype.card Fˣ = 1 := by rw [Fintype.card_units, hc]
              have := orderOf_dvd_card (x := Units.mk0 ω hω0)
              have hord3 : orderOf (Units.mk0 ω hω0) = 3 := by
                rw [orderOf_eq_prime_iff]
                exact ⟨Units.ext (by simpa using hω3), fun h => hω1 (congrArg Units.val h)⟩
              rw [hord3, hcard_u] at this; omega
            omega) hdvd
          omega
        have h3k : 3 ∣ k := (Nat.mul_dvd_mul_iff_right hmpos).mp hdiv_km
        rcases h3k with ⟨t, ht⟩
        refine ⟨(g ^ t : Fˣ), ?_⟩
        have : (g ^ t) ^ 3 = ux := by rw [← pow_mul, mul_comm, ← ht, hk]
        exact congrArg Units.val this
    by_cases hxm : x ^ m = 1
    · obtain ⟨r, hr⟩ := hcube_iff.mpr hxm
      have hr0 : r ≠ 0 := by intro h0; rw [h0, zero_pow (by decide)] at hr; exact hx hr.symm
      have he : { z : F // z ^ 3 = x } ≃ Fin 3 :=
        { toFun := fun ⟨z, _⟩ => if z = r then 0 else if z = ω * r then 1 else 2
          invFun := fun i =>
            match i with
            | ⟨0, _⟩ => ⟨r, hr⟩
            | ⟨1, _⟩ => ⟨ω * r, by rw [mul_pow, hω3, one_mul, hr]⟩
            | ⟨2, _⟩ => ⟨ω ^ 2 * r, by rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, hω3, one_pow, one_mul, hr]⟩
          left_inv := fun ⟨z, hz⟩ => by
            have hfac : (z - r) * (z - ω * r) * (z - ω ^ 2 * r) = 0 := by
              linear_combination hz - hr - z ^ 2 * r * hω + z * ω * r ^ 2 * hω - (ω - 1) * r ^ 3 * hω
            rcases mul_eq_zero.mp hfac with h12 | h3
            · rcases mul_eq_zero.mp h12 with h1 | h2'
              · have hzr : z = r := sub_eq_zero.mp h1
                subst hzr; simp
              · have hzr : z = ω * r := sub_eq_zero.mp h2'
                subst hzr
                have hne : ω * r ≠ r := fun h => hω1 (mul_right_cancel₀ hr0 (by simpa using h))
                simp [hne]
            · have hzr : z = ω ^ 2 * r := sub_eq_zero.mp h3
              subst hzr
              have hne1 : ω ^ 2 * r ≠ r := fun h => hω2_ne_1 (mul_right_cancel₀ hr0 (by simpa using h))
              have hne2 : ω ^ 2 * r ≠ ω * r := fun h => hω2_ne_ω (mul_right_cancel₀ hr0 h)
              simp [hne1, hne2]
          right_inv := fun i => by
            fin_cases i
            · simp
            · have hne : ω * r ≠ r := fun h => hω1 (mul_right_cancel₀ hr0 (by simpa using h))
              simp [hne]
            · have hne1 : ω ^ 2 * r ≠ r := fun h => hω2_ne_1 (mul_right_cancel₀ hr0 (by simpa using h))
              have hne2 : ω ^ 2 * r ≠ ω * r := fun h => hω2_ne_ω (mul_right_cancel₀ hr0 h)
              simp [hne1, hne2] }
      rw [Fintype.card_congr he, Fintype.card_fin, cchar_eq_one_of_pow ω hx hxm]
      decide
    · have hemp : IsEmpty { z : F // z ^ 3 = x } := ⟨fun ⟨r, hr⟩ => hxm (hcube_iff.mp ⟨r, hr⟩)⟩
      rw [Fintype.card_eq_zero]
      rcases cchar_pow_cases h2 ω hω hx with h1 | h2' | h3
      · exact (hxm h1).elim
      · rw [cchar_eq_eOmega_of_pow h2 ω hω hx h2']; decide
      · rw [cchar_eq_eOmega_sq_of_pow h2 ω hω hx h3]; decide

private lemma exists_noncube {F : Type} [Field F] [Fintype F]
    (h2 : (2 : F) = 0) (ω : F) (hω : ω ^ 2 + ω + 1 = 0) :
    ∃ g : F, g ≠ 0 ∧ cchar ω g ≠ 1 := by
  have ⟨hω0, hω1, hω3, hdvd⟩ := char2_omega_props h2 ω hω
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  let m := (Fintype.card F - 1) / 3
  have hm : 3 * m = Fintype.card F - 1 := Nat.mul_div_cancel' hdvd
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hne : (g : F) ^ m ≠ 1 := by
    intro h1
    have hpow : g ^ m = 1 := Units.ext (by simpa using h1)
    have hdiv : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hpow
    rw [hord, ← hm] at hdiv
    have hmpos : 0 < m := by
      have hcard_u : 3 ≤ Fintype.card F - 1 := by
        have := Nat.le_of_dvd (by
          have : 0 < Fintype.card Fˣ := Fintype.card_pos
          rw [Fintype.card_units] at this
          have hne1 : Fintype.card F - 1 ≠ 0 := by
            intro h0
            have hcard_u1 : Fintype.card Fˣ = 1 := by rw [Fintype.card_units]; omega
            have hord3 : orderOf (Units.mk0 ω hω0) = 3 := by
              rw [orderOf_eq_prime_iff]
              exact ⟨Units.ext (by simpa using hω3), fun h => hω1 (congrArg Units.val h)⟩
            have := orderOf_dvd_card (x := Units.mk0 ω hω0)
            rw [hord3, hcard_u1] at this; omega
          omega) hdvd
        exact this
      omega
    have hle := Nat.le_of_dvd hmpos hdiv
    omega
  refine ⟨(g : F), g.ne_zero, ?_⟩
  rcases cchar_pow_cases h2 ω hω g.ne_zero with h1 | h2' | h3
  · exact (hne h1).elim
  · rw [cchar_eq_eOmega_of_pow h2 ω hω g.ne_zero h2']; decide
  · rw [cchar_eq_eOmega_sq_of_pow h2 ω hω g.ne_zero h3]; decide

private lemma sum_cchar_zero {F : Type} [Field F] [Fintype F]
    (h2 : (2 : F) = 0) (ω : F) (hω : ω ^ 2 + ω + 1 = 0) :
    ∑ y : F, cchar ω y = 0 ∧ ∑ y : F, cchar ω y ^ 2 = 0 := by
  obtain ⟨g, hg0, hcg⟩ := exists_noncube h2 ω hω
  have hmul1 : ∑ y : F, cchar ω (g * y) = ∑ y : F, cchar ω y :=
    Fintype.sum_equiv (Equiv.mulLeft₀ g hg0) _ _ (fun _ => rfl)
  have hmul2 : ∑ y : F, cchar ω (g * y) ^ 2 = ∑ y : F, cchar ω y ^ 2 :=
    Fintype.sum_equiv (Equiv.mulLeft₀ g hg0) _ _ (fun _ => rfl)
  have h1 : (cchar ω g - 1) * (∑ y : F, cchar ω y) = 0 := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    simp_rw [← cchar_mul h2 ω hω]
    rw [hmul1, sub_self]
  have h2' : (cchar ω g ^ 2 - 1) * (∑ y : F, cchar ω y ^ 2) = 0 := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    have hstep : ∀ y : F, cchar ω g ^ 2 * cchar ω y ^ 2 = cchar ω (g * y) ^ 2 := fun y => by
      rw [cchar_mul h2 ω hω, mul_pow]
    simp_rw [hstep, hmul2, sub_self]
  have hkill : ∀ c s : Eisenstein, (c = eOmega ∨ c = eOmega ^ 2) → (c - 1) * s = 0 → s = 0 := by
    rintro c ⟨sa, sb⟩ (rfl | rfl) h
    · have hsub : eOmega - 1 = ⟨-1, 1⟩ := by decide
      rw [hsub, eMul_def, eZero_def] at h
      have h1' := congrArg Eisenstein.a h
      have h2'' := congrArg Eisenstein.b h
      dsimp only at h1' h2''
      have : sa = 0 ∧ sb = 0 := by omega
      rcases this with ⟨rfl, rfl⟩; rfl
    · have hsub : eOmega ^ 2 - 1 = ⟨-2, -1⟩ := by decide
      rw [hsub, eMul_def, eZero_def] at h
      have h1' := congrArg Eisenstein.a h
      have h2'' := congrArg Eisenstein.b h
      dsimp only at h1' h2''
      have : sa = 0 ∧ sb = 0 := by omega
      rcases this with ⟨rfl, rfl⟩; rfl
  have hcg_cases : cchar ω g = eOmega ∨ cchar ω g = eOmega ^ 2 := by
    rcases cchar_pow_cases h2 ω hω hg0 with h1' | h2'' | h3
    · exfalso; exact hcg (cchar_eq_one_of_pow ω hg0 h1')
    · exact Or.inl (cchar_eq_eOmega_of_pow h2 ω hω hg0 h2'')
    · exact Or.inr (cchar_eq_eOmega_sq_of_pow h2 ω hω hg0 h3)
  have hcg2_cases : cchar ω g ^ 2 = eOmega ∨ cchar ω g ^ 2 = eOmega ^ 2 := by
    rcases hcg_cases with hc | hc
    · right; rw [hc]
    · left; rw [hc]; decide
  exact ⟨hkill _ _ hcg_cases h1, hkill _ _ hcg2_cases h2'⟩

private lemma char2_slice_balance {F : Type} [Field F] [Fintype F]
    (h2 : (2 : F) = 0) (ω : F) (hω : ω ^ 2 + ω + 1 = 0) :
    Fintype.card { x : Fin 6 → F // InV I_S3 x ∧ x 0 = ω } +
      Fintype.card { x : Fin 6 → F // InV I_E3 x ∧ x 0 = ω } =
    Fintype.card { w : Fin 4 → F // InW I_W3 w ∧ w 0 = ω } +
      Fintype.card { w : Fin 4 → F // InW I_W4 w ∧ w 0 = ω } := by
  let E3b := { ay : F × F // ay.2 ^ 2 + ay.2 = ay.1 ^ 3 }
  let cchar0 : F → Eisenstein := fun y => if y = 0 then 1 else cchar ω y ^ 2
  -- Step 1: |V3(ω)| = sum over (a, y) in E3b, sum over u in F, (1 + cchar0 y * cchar(u^2+u) + (cchar0 y)^2 * cchar(u^2+u)^2)
  have hV3 :
      ((Fintype.card { x : Fin 6 → F // InV I_S3 x ∧ x 0 = ω } : ℕ) : Eisenstein) =
        ∑ ay : E3b, ∑ u : F,
          (1 + cchar0 ay.1.2 * cchar ω (u ^ 2 + u) +
            cchar0 ay.1.2 ^ 2 * cchar ω (u ^ 2 + u) ^ 2) := by
    let fiber (ay : E3b) (u : F) :=
      { zz : F × F //
          let b := ay.1.2 + ω
          let c1 := b ^ 2 + ω ^ 2
          let c2 := b ^ 2 + ω
          zz.1 ^ 3 = c1 * (u ^ 2 + u) ∧
          zz.2 ^ 3 = c2 ^ 2 * (u ^ 2 + u) ∧
          c2 * zz.1 = ay.1.1 ^ 2 * zz.2 ∧
          c1 * zz.2 = ay.1.1 ^ 4 * zz.1 }
    have hadd_self : ∀ z : F, z + z = 0 := fun z => by
      have : z + z = 2 * z := by ring
      rw [this, h2, zero_mul]
    have hsub_eq_add : ∀ x y : F, x - y = x + y := fun x y => by
      linear_combination -y * h2
    have he1 : { x : Fin 6 → F // InV I_S3 x ∧ x 0 = ω } ≃ Σ ay : E3b, Σ u : F, fiber ay u :=
      { toFun := fun p =>
          ⟨⟨(p.1 1, p.1 2 + ω), by
              have hx' := (inV_S3_iff p.1).mp p.2.1
              linear_combination hx'.2.2.1 + hω + p.1 2 * ω * h2⟩,
           p.1 3,
           ⟨(p.1 4, p.1 5), by
              have hx' := (inV_S3_iff p.1).mp p.2.1
              dsimp only
              have hbx : (p.1 2 + ω) + ω = p.1 2 := by linear_combination ω * h2
              rw [hbx]
              have h0 : p.1 0 = ω := p.2.2
              refine ⟨?_, ?_, ?_, ?_⟩
              · have h := sub_eq_zero.mp hx'.2.2.2.1; rw [h0] at h; exact h
              · have h := sub_eq_zero.mp hx'.2.2.2.2.1; rw [h0] at h; exact h
              · have h := sub_eq_zero.mp hx'.2.2.2.2.2.1; rw [h0] at h; exact h
              · have h := sub_eq_zero.mp hx'.2.2.2.2.2.2; rw [h0] at h; exact h⟩⟩
        invFun := fun q =>
          ⟨![ω, q.1.1.1, q.1.1.2 + ω, q.2.1, q.2.2.1.1, q.2.2.1.2], by
            refine ⟨?_, rfl⟩
            rw [inV_S3_iff]
            refine ⟨h2, hω, ?_, sub_eq_zero.mpr q.2.2.2.1, sub_eq_zero.mpr q.2.2.2.2.1,
              sub_eq_zero.mpr q.2.2.2.2.2.1, sub_eq_zero.mpr q.2.2.2.2.2.2⟩
            dsimp
            linear_combination q.1.2 + hω + (q.1.1.2 * ω - 1) * h2⟩
        left_inv := fun ⟨x, hx, hxt⟩ => by
          apply Subtype.ext
          dsimp only
          funext i
          match i with
          | 0 => exact hxt.symm
          | 1 => rfl
          | 2 => change (x 2 + ω) + ω = x 2; linear_combination ω * h2
          | 3 => rfl
          | 4 => rfl
          | 5 => rfl
        right_inv := fun ⟨⟨⟨a, y⟩, hay⟩, u, ⟨⟨z1, z2⟩, hz1, hz2, hz3, hz4⟩⟩ => by
          dsimp
          have hyy : y + ω + ω = y := by linear_combination ω * h2
          have h_eq : ∀ {ay1 ay2 : E3b} (p1 : Σ u : F, fiber ay1 u)
              (p2 : Σ u : F, fiber ay2 u), ay1.1 = ay2.1 → p1.1 = p2.1 → p1.2.1 = p2.2.1 →
              (⟨ay1, p1⟩ : Σ ay : E3b, Σ u : F, fiber ay u) = ⟨ay2, p2⟩ := by
            rintro ⟨⟨a1, y1⟩, h1⟩ ⟨⟨a2, y2⟩, h2⟩ ⟨u1, ⟨z1, _⟩⟩ ⟨u2, ⟨z2, _⟩⟩ hxy hu hz
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
            cases hu; cases hz; rfl
          exact h_eq _ _ (Prod.ext rfl hyy) rfl rfl }
    rw [Fintype.card_congr he1, Fintype.card_sigma]
    push_cast
    refine Finset.sum_congr rfl fun ay _ => ?_
    rw [Fintype.card_sigma]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rcases ay with ⟨⟨a, y⟩, hay⟩
    let b := y + ω
    let c1 := b ^ 2 + ω ^ 2
    let c2 := b ^ 2 + ω
    have hc1_eq : c1 = y ^ 2 := by
      dsimp [c1, b]; linear_combination (y * ω + ω ^ 2) * h2
    have hc2_eq : c2 = y ^ 2 + 1 := by
      dsimp [c2, b]; linear_combination hω + (y * ω - 1) * h2
    have hc_prod : c1 * c2 = a ^ 6 := by
      rw [hc1_eq, hc2_eq]
      linear_combination (y ^ 2 + y + a ^ 3) * hay - y ^ 3 * h2
    by_cases hy0 : y = 0
    · have hc1z : c1 = 0 := by rw [hc1_eq, hy0]; ring
      have hc2o : c2 = 1 := by rw [hc2_eq, hy0]; ring
      have ha0 : a = 0 := by
        have : a ^ 3 = 0 := by rw [← hay, hy0]; ring
        exact eq_zero_of_pow_eq_zero this
      have hfib : fiber ⟨(a, y), hay⟩ u ≃ { z2 : F // z2 ^ 3 = u ^ 2 + u } :=
        { toFun := fun ⟨⟨_, z2⟩, _, hz2, _, _⟩ => ⟨z2, by simpa [c2, b, hc2o] using hz2⟩
          invFun := fun ⟨z2, hz2⟩ => ⟨(0, z2), by simp [c1, b, hc1z],
            by simpa [c2, b, hc2o] using hz2, by simp [c2, b, hc2o, ha0], by simp [c1, b, hc1z, ha0]⟩
          left_inv := fun ⟨⟨z1, z2⟩, _, _, hz3, _⟩ => by
            apply Subtype.ext; ext
            · have hz1 : z1 = 0 := by simpa [c2, b, hc2o, ha0] using hz3
              exact hz1.symm
            · rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr hfib, card_cube_eq h2 ω hω (u ^ 2 + u)]
      simp [cchar0, hy0]
    · have hc1ne : c1 ≠ 0 := by rw [hc1_eq]; exact pow_ne_zero 2 hy0
      have hfib : fiber ⟨(a, y), hay⟩ u ≃ { z1 : F // z1 ^ 3 = y ^ 2 * (u ^ 2 + u) } :=
        { toFun := fun ⟨⟨z1, _⟩, hz1, _, _, _⟩ => ⟨z1, by simpa [c1, b, hc1_eq] using hz1⟩
          invFun := fun ⟨z1, hz1⟩ =>
            ⟨(z1, a ^ 4 / c1 * z1),
              by simpa [c1, b, hc1_eq] using hz1,
              by
                change (a ^ 4 / c1 * z1) ^ 3 = c2 ^ 2 * (u ^ 2 + u)
                field_simp [hc1ne]
                have h12 : a ^ 12 = c1 ^ 2 * c2 ^ 2 := by
                  calc a ^ 12 = (a ^ 6) ^ 2 := by ring
                    _ = (c1 * c2) ^ 2 := by rw [hc_prod]
                    _ = c1 ^ 2 * c2 ^ 2 := by ring
                rw [h12, hz1, hc1_eq]; ring,
              by
                change c2 * z1 = a ^ 2 * (a ^ 4 / c1 * z1)
                field_simp [hc1ne]
                linear_combination z1 * hc_prod,
              by
                change c1 * (a ^ 4 / c1 * z1) = a ^ 4 * z1
                field_simp [hc1ne]⟩
          left_inv := fun ⟨⟨z1, z2⟩, _, _, _, hz4⟩ => by
            apply Subtype.ext; ext
            · rfl
            · change a ^ 4 / c1 * z1 = z2
              field_simp [hc1ne]
              exact hz4.symm
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr hfib, card_cube_eq h2 ω hω (y ^ 2 * (u ^ 2 + u)),
        cchar_mul h2 ω hω, sq, cchar_mul h2 ω hω]
      simp only [cchar0, hy0, ↓reduceIte, mul_pow]
      ring
  -- Step 2: sum over E3b of cchar0 y = -1 and sum over E3b of (cchar0 y)^2 = -1
  have hsum_E3b : ∑ ay : E3b, cchar0 ay.1.2 = -1 ∧ ∑ ay : E3b, cchar0 ay.1.2 ^ 2 = -1 := by
    let he2 : E3b ≃ Σ y : F, { a : F // a ^ 3 = y ^ 2 + y } :=
      { toFun := fun ⟨⟨a, y⟩, hay⟩ => ⟨y, ⟨a, hay.symm⟩⟩
        invFun := fun ⟨y, ⟨a, ha⟩⟩ => ⟨⟨a, y⟩, ha.symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsum1 : ∑ ay : E3b, cchar0 ay.1.2 = -1 := by
      rw [Fintype.sum_equiv he2 (fun ay : E3b => cchar0 ay.1.2) (fun p => cchar0 p.1) (fun _ => rfl),
        Fintype.sum_sigma]
      have hinner : ∀ y : F, ∑ _a : { a : F // a ^ 3 = y ^ 2 + y }, cchar0 y =
          (1 + cchar ω (y ^ 2 + y) + cchar ω (y ^ 2 + y) ^ 2) * cchar0 y := by
        intro y
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube_eq h2 ω hω]
      simp_rw [hinner]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
      have h0term : (1 + cchar ω ((0 : F) ^ 2 + 0) + cchar ω ((0 : F) ^ 2 + 0) ^ 2) * cchar0 0 = 1 := by
        simp [cchar, cchar0]
      rw [h0term]
      have hexp : ∀ y ∈ Finset.univ.erase (0 : F),
          (1 + cchar ω (y ^ 2 + y) + cchar ω (y ^ 2 + y) ^ 2) * cchar0 y =
            cchar ω y ^ 2 + cchar ω (y + 1) +
              (if y = 1 then 0 else cchar ω (y / (y + 1))) := by
        intro y hy
        have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
        have hfac : y ^ 2 + y = y * (y + 1) := by ring
        have hcb : cchar ω y ^ 3 = 1 := cchar_cube_eq_one h2 ω hω hy0
        simp only [cchar0, hy0, ↓reduceIte, hfac, cchar_mul h2 ω hω, mul_pow]
        by_cases hy1 : y = 1
        · subst hy1
          have h11 : (1 : F) + 1 = 0 := by linear_combination h2
          simp [h11, cchar]
        · have hy1ne : y + 1 ≠ 0 := by
            intro h0; exact hy1 (by linear_combination h0 - h2)
          have hcb1 : cchar ω (y + 1) ^ 3 = 1 := cchar_cube_eq_one h2 ω hω hy1ne
          have hdiv_eq : cchar ω y = cchar ω (y / (y + 1)) * cchar ω (y + 1) := by
            rw [← cchar_mul h2 ω hω, div_mul_cancel₀ _ hy1ne]
          simp only [hy1, ↓reduceIte]
          have hterm2 : cchar ω y * cchar ω (y + 1) * cchar ω y ^ 2 = cchar ω (y + 1) := by
            calc cchar ω y * cchar ω (y + 1) * cchar ω y ^ 2
                = cchar ω y ^ 3 * cchar ω (y + 1) := by ring
              _ = cchar ω (y + 1) := by rw [hcb, one_mul]
          have hterm3 : cchar ω y ^ 2 * cchar ω (y + 1) ^ 2 * cchar ω y ^ 2 = cchar ω (y / (y + 1)) := by
            calc cchar ω y ^ 2 * cchar ω (y + 1) ^ 2 * cchar ω y ^ 2
                = cchar ω y ^ 3 * (cchar ω y * cchar ω (y + 1) ^ 2) := by ring
              _ = cchar ω y * cchar ω (y + 1) ^ 2 := by rw [hcb, one_mul]
              _ = cchar ω (y / (y + 1)) * cchar ω (y + 1) ^ 3 := by rw [hdiv_eq]; ring
              _ = cchar ω (y / (y + 1)) := by rw [hcb1, mul_one]
          linear_combination hterm2 + hterm3
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ y ∈ Finset.univ.erase (0 : F), cchar ω y ^ 2 = 0 := by
        have h := (sum_cchar_zero h2 ω hω).2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))] at h
        have hc0 : cchar ω (0 : F) = 0 := by simp [cchar]
        simpa [hc0] using h
      have hs2 : ∑ y ∈ Finset.univ.erase (0 : F), cchar ω (y + 1) = -1 := by
        have hall : ∑ y : F, cchar ω (y + 1) = 0 :=
          (Fintype.sum_equiv (Equiv.addRight (1 : F)) (fun y => cchar ω (y + 1)) (fun z => cchar ω z)
            (fun _ => rfl)).trans (sum_cchar_zero h2 ω hω).1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))] at hall
        have hc1 : cchar ω ((0 : F) + 1) = 1 := by simp [cchar]
        rw [hc1] at hall
        exact eq_neg_of_add_eq_zero_right hall
      have hs3 : ∑ y ∈ Finset.univ.erase (0 : F), (if y = 1 then 0 else cchar ω (y / (y + 1))) = -1 := by
        let S := (Finset.univ.erase (0 : F)).erase (1 : F)
        have h1mem : (1 : F) ∈ Finset.univ.erase (0 : F) :=
          Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩
        rw [← Finset.add_sum_erase _ _ h1mem, if_pos rfl, zero_add]
        have hS_eq : ∑ y ∈ S, (if y = 1 then 0 else cchar ω (y / (y + 1))) =
            ∑ y ∈ S, cchar ω (y / (y + 1)) := by
          refine Finset.sum_congr rfl fun y hy => if_neg (Finset.ne_of_mem_erase hy)
        rw [hS_eq]
        have hbij : ∑ y ∈ S, cchar ω (y / (y + 1)) = ∑ t ∈ S, cchar ω t := by
          refine Finset.sum_bij (fun y _ => y / (y + 1)) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro y hy
            have hy1 : y ≠ 1 := Finset.ne_of_mem_erase hy
            have hy0 : y ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
            have hy1ne : y + 1 ≠ 0 := fun h0 => hy1 (by linear_combination h0 - h2)
            rw [Finset.mem_erase, Finset.mem_erase]
            refine ⟨?_, div_ne_zero hy0 hy1ne, Finset.mem_univ _⟩
            intro heq
            have h1 := (div_eq_one_iff_eq hy1ne).mp heq
            have : (1 : F) = 0 := by linear_combination -h1
            exact one_ne_zero this
          · intro y1 hy1 y2 hy2 heq
            have h1ne : y1 + 1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hy1 (by linear_combination h0 - h2)
            have h2ne : y2 + 1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hy2 (by linear_combination h0 - h2)
            have hmul : y1 * (y2 + 1) = y2 * (y1 + 1) := by
              rwa [div_eq_div_iff h1ne h2ne] at heq
            linear_combination hmul
          · intro t ht
            have ht1 : t ≠ 1 := Finset.ne_of_mem_erase ht
            have ht0 : t ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
            have ht1ne : t + 1 ≠ 0 := fun h0 => ht1 (by linear_combination h0 - h2)
            refine ⟨t / (t + 1), ?_, ?_⟩
            · rw [Finset.mem_erase, Finset.mem_erase]
              refine ⟨?_, div_ne_zero ht0 ht1ne, Finset.mem_univ _⟩
              intro heq
              have h1 := (div_eq_one_iff_eq ht1ne).mp heq
              exact one_ne_zero (by linear_combination -h1)
            · have hden : t / (t + 1) + 1 = (t + 1)⁻¹ := by
                field_simp [ht1ne]; linear_combination t * h2
              rw [hden, div_inv_eq_mul, div_mul_cancel₀ t ht1ne]
        rw [hbij]
        have hall := (sum_cchar_zero h2 ω hω).1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)),
          ← Finset.add_sum_erase _ _ h1mem] at hall
        have hc0 : cchar ω (0 : F) = 0 := by simp [cchar]
        have hc1 : cchar ω (1 : F) = 1 := by simp [cchar]
        rw [hc0, hc1, zero_add] at hall
        exact eq_neg_of_add_eq_zero_right hall
      rw [hs1, hs2, hs3]
      ring
    -- By conjugation (Eisenstein automorphism sending eOmega |-> eOmega^2), the second sum is also -1!
    let conjE : Eisenstein →+* Eisenstein :=
      { toFun := fun x => ⟨x.a - x.b, -x.b⟩
        map_one' := rfl
        map_mul' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
          rw [eMul_def]
          show Eisenstein.mk _ _ = eMul (Eisenstein.mk _ _) (Eisenstein.mk _ _)
          exact congrArg₂ Eisenstein.mk (by ring) (by ring)
        map_zero' := rfl
        map_add' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
          rw [eAdd_def]
          show Eisenstein.mk _ _ = eAdd (Eisenstein.mk _ _) (Eisenstein.mk _ _)
          exact congrArg₂ Eisenstein.mk (by ring) (by ring) }
    have hconj_cchar0 : ∀ y : F, conjE (cchar0 y) = cchar0 y ^ 2 := by
      intro y
      by_cases hy : y = 0
      · simp only [cchar0, hy, ↓reduceIte, map_one, one_pow]
      · simp only [cchar0, hy, ↓reduceIte]
        rcases cchar_pow_cases h2 ω hω hy with h1 | h2' | h3
        · rw [cchar_eq_one_of_pow ω hy h1]; decide
        · rw [cchar_eq_eOmega_of_pow h2 ω hω hy h2']; decide
        · rw [cchar_eq_eOmega_sq_of_pow h2 ω hω hy h3]; decide
    have hsum2 : ∑ ay : E3b, cchar0 ay.1.2 ^ 2 = -1 := by
      have := congrArg conjE hsum1
      rw [map_sum, map_neg, map_one] at this
      simp_rw [hconj_cchar0] at this
      exact this
    exact ⟨hsum1, hsum2⟩
  -- Step 3: |V4(ω)| = sum over u in F, (1 + cchar(u^2+u) + cchar(u^2+u)^2)
  have hV4 :
      ((Fintype.card { x : Fin 6 → F // InV I_E3 x ∧ x 0 = ω } : ℕ) : Eisenstein) =
        ∑ u : F, (1 + cchar ω (u ^ 2 + u) + cchar ω (u ^ 2 + u) ^ 2) := by
    have he : { x : Fin 6 → F // InV I_E3 x ∧ x 0 = ω } ≃ Σ u : F, { z1 : F // z1 ^ 3 = u ^ 2 + u } :=
      { toFun := fun ⟨x, hx, _⟩ => by
          rw [inV_E3_iff] at hx
          exact ⟨x 3, ⟨x 4, sub_eq_zero.mp hx.2.2.2.2.2⟩⟩
        invFun := fun ⟨u, ⟨z1, hz1⟩⟩ =>
          ⟨![ω, 0, 0, u, z1, 0], by
            refine ⟨?_, rfl⟩
            rw [inV_E3_iff]
            exact ⟨h2, hω, rfl, rfl, rfl, sub_eq_zero.mpr hz1⟩⟩
        left_inv := fun ⟨x, hx, hxt⟩ => by
          apply Subtype.ext
          rw [inV_E3_iff] at hx
          funext i; fin_cases i <;> simp [hxt, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1]
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr he, Fintype.card_sigma]
    push_cast
    refine Finset.sum_congr rfl fun u _ => card_cube_eq h2 ω hω (u ^ 2 + u)
  -- Step 4: |W3(ω)| = |E3b| * q and |W4(ω)| = q
  have hW3 : Fintype.card { w : Fin 4 → F // InW I_W3 w ∧ w 0 = ω } = Fintype.card E3b * Fintype.card F := by
    have he : { w : Fin 4 → F // InW I_W3 w ∧ w 0 = ω } ≃ E3b × F :=
      { toFun := fun ⟨w, hw, _⟩ => by
          rw [inW_W3_iff] at hw
          exact ⟨⟨(w 1, w 2 + ω), by linear_combination hw.2.2 + hω + w 2 * ω * h2⟩, w 3⟩
        invFun := fun ⟨⟨⟨a, y⟩, hay⟩, u⟩ =>
          ⟨![ω, a, y + ω, u], by
            refine ⟨?_, rfl⟩
            rw [inW_W3_iff]
            exact ⟨h2, hω, by dsimp; linear_combination hay + hω + (y * ω - 1) * h2⟩⟩
        left_inv := fun ⟨w, _, hwt⟩ => by
          apply Subtype.ext
          funext i; fin_cases i
          · exact hwt.symm
          · rfl
          · dsimp; linear_combination ω * h2
          · rfl
        right_inv := fun ⟨⟨⟨a, y⟩, hay⟩, u⟩ =>
          Prod.ext (Subtype.ext (Prod.ext rfl (by dsimp; linear_combination ω * h2))) rfl }
    rw [Fintype.card_congr he, Fintype.card_prod]
  have hW4 : Fintype.card { w : Fin 4 → F // InW I_W4 w ∧ w 0 = ω } = Fintype.card F := by
    have he : { w : Fin 4 → F // InW I_W4 w ∧ w 0 = ω } ≃ F :=
      { toFun := fun ⟨w, _, _⟩ => w 3
        invFun := fun u => ⟨![ω, 0, 0, u], by
          refine ⟨?_, rfl⟩
          rw [inW_W4_iff]; exact ⟨h2, hω, rfl, rfl⟩⟩
        left_inv := fun ⟨w, hw, hwt⟩ => by
          apply Subtype.ext
          rw [inW_W4_iff] at hw
          funext i; fin_cases i <;> simp [hwt, hw.2.2.1, hw.2.2.2]
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr he]
  -- Combine Steps 1-4 in Eisenstein and extract .a
  have hE :
      ((Fintype.card { x : Fin 6 → F // InV I_S3 x ∧ x 0 = ω } +
        Fintype.card { x : Fin 6 → F // InV I_E3 x ∧ x 0 = ω } : ℕ) : Eisenstein) =
      ((Fintype.card { w : Fin 4 → F // InW I_W3 w ∧ w 0 = ω } +
        Fintype.card { w : Fin 4 → F // InW I_W4 w ∧ w 0 = ω } : ℕ) : Eisenstein) := by
    push_cast
    rw [hV3, hV4, hW3, hW4]
    have hexp :
        (∑ ay : E3b, ∑ u : F,
          (1 + cchar0 ay.1.2 * cchar ω (u ^ 2 + u) +
            cchar0 ay.1.2 ^ 2 * cchar ω (u ^ 2 + u) ^ 2)) =
        (Fintype.card E3b : Eisenstein) * (Fintype.card F : Eisenstein) +
          (∑ ay : E3b, cchar0 ay.1.2) * (∑ u : F, cchar ω (u ^ 2 + u)) +
          (∑ ay : E3b, cchar0 ay.1.2 ^ 2) * (∑ u : F, cchar ω (u ^ 2 + u) ^ 2) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum, ← Finset.sum_mul]
    have hexp4 :
        (∑ u : F, (1 + cchar ω (u ^ 2 + u) + cchar ω (u ^ 2 + u) ^ 2)) =
        (Fintype.card F : Eisenstein) + (∑ u : F, cchar ω (u ^ 2 + u)) +
          (∑ u : F, cchar ω (u ^ 2 + u) ^ 2) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hexp, hexp4, hsum_E3b.1, hsum_E3b.2]
    push_cast
    ring
  have ha := congrArg Eisenstein.a hE
  change ((Fintype.card { x : Fin 6 → F // InV I_S3 x ∧ x 0 = ω } +
      Fintype.card { x : Fin 6 → F // InV I_E3 x ∧ x 0 = ω } : ℕ) : ℤ) =
    ((Fintype.card { w : Fin 4 → F // InW I_W3 w ∧ w 0 = ω } +
      Fintype.card { w : Fin 4 → F // InW I_W4 w ∧ w 0 = ω } : ℕ) : ℤ) at ha
  exact_mod_cast ha

private lemma universal_point_count (F : Type) [Field F] [Fintype F] :
    (Nat.card (R_Delta →+* F) : ℤ) = countPoly.eval (Fintype.card F : ℤ) := by
  have hcard_eq :
      Nat.card (R_Delta →+* F) =
        Fintype.card { x : Fin 6 → F // ¬ (InV I_S2 x ∨ InV I_E2 x ∨ InV I_S3 x ∨ InV I_E3 x) } +
        Fintype.card { w : Fin 4 → F // InW I_W1 w ∨ InW I_W2 w ∨ InW I_W3 w ∨ InW I_W4 w } := by
    rw [Nat.card_congr (pinchEquiv F), Nat.card_eq_fintype_card, Fintype.card_sum]
  have hcomp :
      Fintype.card { x : Fin 6 → F // ¬ (InV I_S2 x ∨ InV I_E2 x ∨ InV I_S3 x ∨ InV I_E3 x) } +
      Fintype.card { x : Fin 6 → F // InV I_S2 x ∨ InV I_E2 x ∨ InV I_S3 x ∨ InV I_E3 x } =
      Fintype.card F ^ 6 := by
    have h1 := Fintype.card_subtype_compl (fun x : Fin 6 → F => InV I_S2 x ∨ InV I_E2 x ∨ InV I_S3 x ∨ InV I_E3 x)
    have hle := Fintype.card_subtype_le (fun x : Fin 6 → F => InV I_S2 x ∨ InV I_E2 x ∨ InV I_S3 x ∨ InV I_E3 x)
    have h6 : Fintype.card (Fin 6 → F) = Fintype.card F ^ 6 := by simp
    omega
  have hsplit : ∀ {α : Type} (P Q : α → Prop)
      [Fintype { a : α // P a ∨ Q a }] [Fintype { a : α // P a }] [Fintype { a : α // Q a }],
      (∀ a, ¬ (P a ∧ Q a)) →
      Fintype.card { a : α // P a ∨ Q a } = Fintype.card { a : α // P a } + Fintype.card { a : α // Q a } := by
    intro α P Q _ _ _ hPQ
    rw [← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := fun ⟨a, ha⟩ => if hP : P a then Sum.inl ⟨a, hP⟩ else Sum.inr ⟨a, ha.resolve_left hP⟩
        invFun := fun s => match s with | Sum.inl ⟨a, hP⟩ => ⟨a, Or.inl hP⟩ | Sum.inr ⟨a, hQ⟩ => ⟨a, Or.inr hQ⟩
        left_inv := fun ⟨a, ha⟩ => by by_cases hP : P a <;> simp [hP]
        right_inv := fun s => by
          rcases s with ⟨a, hP⟩ | ⟨a, hQ⟩
          · simp [hP]
          · have hP : ¬ P a := fun h => hPQ a ⟨h, hQ⟩
            simp [hP] }
  have hV_sum :
      Fintype.card { x : Fin 6 → F // InV I_S2 x ∨ InV I_E2 x ∨ InV I_S3 x ∨ InV I_E3 x } =
      Fintype.card { x : Fin 6 → F // InV I_S2 x } + Fintype.card { x : Fin 6 → F // InV I_E2 x } +
      Fintype.card { x : Fin 6 → F // InV I_S3 x } + Fintype.card { x : Fin 6 → F // InV I_E3 x } := by
    have hdisj := disjoint_V (F := F)
    rw [hsplit (InV I_S2) (fun x => InV I_E2 x ∨ InV I_S3 x ∨ InV I_E3 x) (fun x ⟨h1, h234⟩ => by
      rcases h234 with h2 | h3 | h4
      · exact (hdisj x).1 ⟨h1, h2⟩
      · exact (hdisj x).2.1 ⟨h1, h3⟩
      · exact (hdisj x).2.2.1 ⟨h1, h4⟩)]
    rw [hsplit (InV I_E2) (fun x => InV I_S3 x ∨ InV I_E3 x) (fun x ⟨h2, h34⟩ => by
      rcases h34 with h3 | h4
      · exact (hdisj x).2.2.2.1 ⟨h2, h3⟩
      · exact (hdisj x).2.2.2.2.1 ⟨h2, h4⟩)]
    rw [hsplit (InV I_S3) (InV I_E3) (fun x => (hdisj x).2.2.2.2.2)]
    omega
  have hW_sum :
      Fintype.card { w : Fin 4 → F // InW I_W1 w ∨ InW I_W2 w ∨ InW I_W3 w ∨ InW I_W4 w } =
      Fintype.card { w : Fin 4 → F // InW I_W1 w } + Fintype.card { w : Fin 4 → F // InW I_W2 w } +
      Fintype.card { w : Fin 4 → F // InW I_W3 w } + Fintype.card { w : Fin 4 → F // InW I_W4 w } := by
    have hdisj := disjoint_W (F := F)
    rw [hsplit (InW I_W1) (fun w => InW I_W2 w ∨ InW I_W3 w ∨ InW I_W4 w) (fun w ⟨h1, h234⟩ => by
      rcases h234 with h2 | h3 | h4
      · exact (hdisj w).1 ⟨h1, h2⟩
      · exact (hdisj w).2.1 ⟨h1, h3⟩
      · exact (hdisj w).2.2.1 ⟨h1, h4⟩)]
    rw [hsplit (InW I_W2) (fun w => InW I_W3 w ∨ InW I_W4 w) (fun w ⟨h2, h34⟩ => by
      rcases h34 with h3 | h4
      · exact (hdisj w).2.2.2.1 ⟨h2, h3⟩
      · exact (hdisj w).2.2.2.2.1 ⟨h2, h4⟩)]
    rw [hsplit (InW I_W3) (InW I_W4) (fun w => (hdisj w).2.2.2.2.2)]
    omega
  have hbal :
      Fintype.card { x : Fin 6 → F // InV I_S2 x } + Fintype.card { x : Fin 6 → F // InV I_E2 x } +
      Fintype.card { x : Fin 6 → F // InV I_S3 x } + Fintype.card { x : Fin 6 → F // InV I_E3 x } =
      Fintype.card { w : Fin 4 → F // InW I_W1 w } + Fintype.card { w : Fin 4 → F // InW I_W2 w } +
      Fintype.card { w : Fin 4 → F // InW I_W3 w } + Fintype.card { w : Fin 4 → F // InW I_W4 w } := by
    by_cases h2 : (2 : F) = 0
    · have hV1_0 : Fintype.card { x : Fin 6 → F // InV I_S2 x } = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun ⟨x, hx⟩ => by
          rw [inV_S2_iff] at hx; have := hx.1; rw [h2] at this; norm_num at this⟩
      have hV2_0 : Fintype.card { x : Fin 6 → F // InV I_E2 x } = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun ⟨x, hx⟩ => by
          rw [inV_E2_iff] at hx; have := hx.1; rw [h2] at this; norm_num at this⟩
      have hW1_0 : Fintype.card { w : Fin 4 → F // InW I_W1 w } = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun ⟨w, hw⟩ => by
          rw [inW_W1_iff] at hw; have := hw.1; rw [h2] at this; norm_num at this⟩
      have hW2_0 : Fintype.card { w : Fin 4 → F // InW I_W2 w } = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun ⟨w, hw⟩ => by
          rw [inW_W2_iff] at hw; have := hw.1; rw [h2] at this; norm_num at this⟩
      rw [hV1_0, hV2_0, hW1_0, hW2_0]
      simp only [zero_add]
      let Roots := { t : F // t ^ 2 + t + 1 = 0 }
      have hS3 : Fintype.card { x : Fin 6 → F // InV I_S3 x } =
          ∑ t : Roots, Fintype.card { x : Fin 6 → F // InV I_S3 x ∧ x 0 = t.1 } := by
        rw [← Fintype.card_sigma]
        refine Fintype.card_congr
          { toFun := fun ⟨x, hx⟩ => ⟨⟨x 0, (inV_S3_iff x).mp hx |>.2.1⟩, ⟨x, hx, rfl⟩⟩
            invFun := fun ⟨_, ⟨x, hx, _⟩⟩ => ⟨x, hx⟩
            left_inv := fun _ => rfl
            right_inv := fun ⟨⟨t, ht⟩, ⟨x, hx, hxt⟩⟩ => by
              dsimp only at hxt; subst t; rfl }
      have hE3 : Fintype.card { x : Fin 6 → F // InV I_E3 x } =
          ∑ t : Roots, Fintype.card { x : Fin 6 → F // InV I_E3 x ∧ x 0 = t.1 } := by
        rw [← Fintype.card_sigma]
        refine Fintype.card_congr
          { toFun := fun ⟨x, hx⟩ => ⟨⟨x 0, (inV_E3_iff x).mp hx |>.2.1⟩, ⟨x, hx, rfl⟩⟩
            invFun := fun ⟨_, ⟨x, hx, _⟩⟩ => ⟨x, hx⟩
            left_inv := fun _ => rfl
            right_inv := fun ⟨⟨t, ht⟩, ⟨x, hx, hxt⟩⟩ => by
              dsimp only at hxt; subst t; rfl }
      have hW3 : Fintype.card { w : Fin 4 → F // InW I_W3 w } =
          ∑ t : Roots, Fintype.card { w : Fin 4 → F // InW I_W3 w ∧ w 0 = t.1 } := by
        rw [← Fintype.card_sigma]
        refine Fintype.card_congr
          { toFun := fun ⟨w, hw⟩ => ⟨⟨w 0, (inW_W3_iff w).mp hw |>.2.1⟩, ⟨w, hw, rfl⟩⟩
            invFun := fun ⟨_, ⟨w, hw, _⟩⟩ => ⟨w, hw⟩
            left_inv := fun _ => rfl
            right_inv := fun ⟨⟨t, ht⟩, ⟨w, hw, hwt⟩⟩ => by
              dsimp only at hwt; subst t; rfl }
      have hW4 : Fintype.card { w : Fin 4 → F // InW I_W4 w } =
          ∑ t : Roots, Fintype.card { w : Fin 4 → F // InW I_W4 w ∧ w 0 = t.1 } := by
        rw [← Fintype.card_sigma]
        refine Fintype.card_congr
          { toFun := fun ⟨w, hw⟩ => ⟨⟨w 0, (inW_W4_iff w).mp hw |>.2.1⟩, ⟨w, hw, rfl⟩⟩
            invFun := fun ⟨_, ⟨w, hw, _⟩⟩ => ⟨w, hw⟩
            left_inv := fun _ => rfl
            right_inv := fun ⟨⟨t, ht⟩, ⟨w, hw, hwt⟩⟩ => by
              dsimp only at hwt; subst t; rfl }
      rw [hS3, hE3, hW3, hW4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => char2_slice_balance h2 t.1 t.2
    · have hV3_0 : Fintype.card { x : Fin 6 → F // InV I_S3 x } = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun ⟨x, hx⟩ => h2 ((inV_S3_iff x).mp hx).1⟩
      have hV4_0 : Fintype.card { x : Fin 6 → F // InV I_E3 x } = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun ⟨x, hx⟩ => h2 ((inV_E3_iff x).mp hx).1⟩
      have hW3_0 : Fintype.card { w : Fin 4 → F // InW I_W3 w } = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun ⟨w, hw⟩ => h2 ((inW_W3_iff w).mp hw).1⟩
      have hW4_0 : Fintype.card { w : Fin 4 → F // InW I_W4 w } = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun ⟨w, hw⟩ => h2 ((inW_W4_iff w).mp hw).1⟩
      rw [hV3_0, hV4_0, hW3_0, hW4_0]
      simp only [add_zero]
      exact odd_count_balance h2
  have hnat : Nat.card (R_Delta →+* F) = Fintype.card F ^ 6 := by omega
  rw [hnat]
  simp [countPoly]

/-! ## Section 4: Bielliptic Geometry Away from Char 2 (Smoothness, Quotient, Twisted Orbits) -/

private lemma E2K_isElliptic {K : Type} [Field K] (h2 : (2 : K) ≠ 0) : (E2K K).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  have hΔ : (E2K K).Δ = 64 := by
    simp [E2K, E2, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.Affine.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine]
    norm_num
  rw [hΔ]
  have h64 : (64 : K) = (2 : K) ^ 6 := by norm_num
  rw [h64]
  exact pow_ne_zero 6 h2

private lemma E2'K_isElliptic {K : Type} [Field K] (h2 : (2 : K) ≠ 0) : (E2'K K).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  have hΔ : (E2'K K).Δ = -4096 := by
    simp [E2'K, E2', WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.Affine.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine]
    norm_num
  rw [hΔ]
  have h4096 : (-4096 : K) = -((2 : K) ^ 12) := by norm_num
  rw [h4096]
  exact neg_ne_zero.mpr (pow_ne_zero 12 h2)

private lemma T2_ne_zero (K : Type) [Field K] : T2 K ≠ 0 := by
  intro h
  exact WeierstrassCurve.Affine.Point.some_ne_zero _ h

private lemma T2_add_self (K : Type) [Field K] : T2 K + T2 K = 0 := by
  have h : 2 • T2 K = 0 := (T2Tors K).2
  simpa [two_nsmul] using h

private lemma sigma2_free_involution {K : Type} [Field K]
    (PQ : (E2K K).Point × (E2K K).Point) :
    sigma2 K PQ ≠ PQ ∧ sigma2 K (sigma2 K PQ) = PQ := by
  refine ⟨?_, ?_⟩
  · intro heq
    have h1 : PQ.1 + T2 K = PQ.1 := congrArg Prod.fst heq
    have h0 : T2 K = 0 := by
      have := congrArg (· - PQ.1) h1
      simpa [add_sub_cancel_left] using this
    exact T2_ne_zero K h0
  · ext
    · dsimp [sigma2]
      rw [add_assoc, T2_add_self, add_zero]
    · dsimp [sigma2]
      exact neg_neg PQ.2

private lemma eqvGen_sigma2_iff {K : Type} [Field K]
    (p q : (E2K K).Point × (E2K K).Point) :
    (S2OrbitSetoid K).r p q ↔ p = q ∨ q = sigma2 K p := by
  constructor
  · intro h
    induction h with
    | rel a b hab => exact Or.inr hab
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (sigma2_free_involution a).2.symm
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | rfl
      · exact ih2
      · rcases ih2 with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (sigma2_free_involution a).2.symm
  · rintro (rfl | rfl)
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ rfl

private lemma E2K_eq_iff {K : Type} [Field K] (x y : K) :
    (E2K K).Equation x y ↔ y ^ 2 = x ^ 3 - x := by
  simp [E2K, E2, WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.baseChange,
    WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine]
  constructor <;> intro h <;> linear_combination h

private lemma E2'K_eq_iff {K : Type} [Field K] (a b : K) :
    (E2'K K).Equation a b ↔ b ^ 2 = a ^ 3 + 4 * a := by
  simp [E2'K, E2', WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.baseChange,
    WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine]

private lemma E2K_neg_some {K : Type} [Field K] {x y : K} (h : (E2K K).Nonsingular x y) :
    -(WeierstrassCurve.Affine.Point.some x y h) =
      WeierstrassCurve.Affine.Point.some x (-y) (by
        have h' := (WeierstrassCurve.Affine.nonsingular_neg (W' := E2K K) x y).mpr h
        simpa [E2K, E2, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.baseChange,
          WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine] using h') := by
  rw [WeierstrassCurve.Affine.Point.neg_some]
  congr 1
  simp [E2K, E2, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.baseChange,
    WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine]

private lemma E2K_add_T2 {K : Type} [Field K] {x y : K} (h : (E2K K).Nonsingular x y) (hx : x ≠ 0) :
    ∃ h' : (E2K K).Nonsingular (-x⁻¹) (y / x ^ 2),
      WeierstrassCurve.Affine.Point.some x y h + T2 K =
        WeierstrassCurve.Affine.Point.some (-x⁻¹) (y / x ^ 2) h' := by
  have heq : y ^ 2 = x ^ 3 - x := (E2K_eq_iff x y).mp h.1
  have hns0 : (E2K K).Nonsingular 0 0 := by
    refine ⟨?_, Or.inl ?_⟩
    · simp [E2K, E2, WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.baseChange,
        WeierstrassCurve.baseChange, WeierstrassCurve.map]
    · simp [E2K, E2, WeierstrassCurve.Affine.polynomialX, WeierstrassCurve.Affine.baseChange,
        WeierstrassCurve.baseChange, WeierstrassCurve.map, Polynomial.evalEval_C]
  have hT2 : T2 K = WeierstrassCurve.Affine.Point.some 0 0 hns0 := rfl
  have hne : ¬ (x = 0 ∧ y = (E2K K).negY 0 0) := fun hc => hx hc.1
  have hadd := WeierstrassCurve.Affine.Point.add_some (W := E2K K) hne (h₁ := h) (h₂ := hns0)
  have hslope : (E2K K).slope x 0 y 0 = y / x := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]; simp
  have haddX : (E2K K).addX x 0 ((E2K K).slope x 0 y 0) = -x⁻¹ := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addX, E2K, E2, WeierstrassCurve.Affine.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine,
      map_zero, zero_mul, sub_zero, add_zero]
    field_simp [hx]
    linear_combination heq
  have haddY : (E2K K).addY x 0 y ((E2K K).slope x 0 y 0) = y / x ^ 2 := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, haddX, hslope]
    simp only [E2K, E2, WeierstrassCurve.Affine.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine,
      map_zero, zero_mul, sub_zero]
    field_simp [hx]
    ring
  have hns' : (E2K K).Nonsingular (-x⁻¹) (y / x ^ 2) := by
    rw [← haddX, ← haddY]
    exact WeierstrassCurve.Affine.nonsingular_add h hns0 hne
  refine ⟨hns', ?_⟩
  rw [hT2, hadd]
  congr 1

private lemma E2K_x_ne_zero_of_ne_T2 {K : Type} [Field K] {x y : K}
    (h : (E2K K).Nonsingular x y) (hne : WeierstrassCurve.Affine.Point.some x y h ≠ T2 K) :
    x ≠ 0 := by
  intro hx0
  have heq : y ^ 2 = x ^ 3 - x := (E2K_eq_iff x y).mp h.1
  rw [hx0] at heq
  have hy0 : y = 0 := sq_eq_zero_iff.mp (by simpa using heq)
  apply hne
  subst hx0 hy0
  rfl

private lemma V1_exists_rs {K : Type} [Field K] [IsAlgClosed K]
    {a b u z1 z2 v : K}
    (hab : b ^ 2 = a ^ 3 + 4 * a)
    (hz1 : z1 ^ 2 = a * (u ^ 3 - u))
    (hz2 : z2 ^ 2 = (a ^ 2 + 4) * (u ^ 3 - u))
    (hz3 : b * z1 = a * z2)
    (hv : v ^ 2 = u ^ 3 - u) :
    ∃ rs : K × K, rs.1 ^ 2 = a ∧ rs.2 ^ 2 = a ^ 2 + 4 ∧ rs.1 * rs.2 = b ∧
      rs.1 * v = z1 ∧ rs.2 * v = z2 := by
  by_cases hv0 : v = 0
  · have hu0 : u ^ 3 - u = 0 := by rw [← hv, hv0]; ring
    have hz10 : z1 = 0 := sq_eq_zero_iff.mp (by rw [hz1, hu0, mul_zero])
    have hz20 : z2 = 0 := sq_eq_zero_iff.mp (by rw [hz2, hu0, mul_zero])
    by_cases ha0 : a = 0
    · have hb0 : b = 0 := sq_eq_zero_iff.mp (by rw [hab, ha0]; ring)
      exact ⟨(0, 2), by simp [ha0], by simp [ha0]; ring, by simp [hb0],
        by simp [hv0, hz10], by simp [hv0, hz20]⟩
    · obtain ⟨r, hr⟩ := exists_sqrt_algClosed a
      have hr0 : r ≠ 0 := fun h0 => ha0 (by rw [← hr, h0]; ring)
      refine ⟨(r, b / r), hr, ?_, by field_simp [hr0], by simp [hv0, hz10], by simp [hv0, hz20]⟩
      field_simp [hr0]
      rw [hr, hab]; ring
  · refine ⟨(z1 / v, z2 / v), ?_, ?_, ?_, div_mul_cancel₀ z1 hv0, div_mul_cancel₀ z2 hv0⟩
    · field_simp [hv0]; rw [hz1, hv]; ring
    · field_simp [hv0]; rw [hz2, hv]; ring
    · by_cases ha0 : a = 0
      · have hb0 : b = 0 := sq_eq_zero_iff.mp (by rw [hab, ha0]; ring)
        have hz10 : z1 = 0 := sq_eq_zero_iff.mp (by rw [hz1, ha0, zero_mul])
        simp [hz10, hb0]
      · field_simp [hv0]
        have hmul : z1 * z2 * a = v ^ 2 * b * a := by
          calc z1 * z2 * a = z1 * (a * z2) := by ring
            _ = z1 * (b * z1) := by rw [← hz3]
            _ = b * z1 ^ 2 := by ring
            _ = b * (a * (u ^ 3 - u)) := by rw [hz1]
            _ = v ^ 2 * b * a := by rw [hv]; ring
        exact mul_right_cancel₀ ha0 hmul

private lemma V1_bwd_Peq {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {a b r s : K}
    (hab : b ^ 2 = a ^ 3 + 4 * a)
    (hr2 : r ^ 2 = a) (hs2 : s ^ 2 = a ^ 2 + 4) (hrs' : r * s = b) :
    (s + a) / 2 ≠ 0 ∧ (E2K K).Equation ((s + a) / 2) ((b + a * r) / 2) := by
  refine ⟨?_, ?_⟩
  · intro h0
    have hs_eq : s = -a := by
      have : s + a = 0 := by
        have := congrArg (· * 2) h0
        simpa [div_mul_cancel₀ _ h2] using this
      linear_combination this
    have h4 : (4 : K) = 0 := by
      rw [hs_eq] at hs2
      linear_combination -hs2
    exact (mul_eq_zero.mp (show (2 : K) * 2 = 0 by linear_combination h4)).elim h2 h2
  · rw [E2K_eq_iff]
    field_simp [h2]
    linear_combination 2 * hab + 2 * a ^ 2 * hr2 - 4 * a * r * hrs' + 4 * a * s * hr2 -
      (s + 3 * a) * hs2

private lemma V1_bwd_orbit_ok {K : Type} [Field K] [(E2K K).IsElliptic]
    {px py u v : K} (hpx0 : px ≠ 0)
    (hPeq : (E2K K).Equation px py) (hQeq : (E2K K).Equation u v) :
    ∀ PQ' : (E2K K).Point × (E2K K).Point,
      Quotient.mk (S2OrbitSetoid K) PQ' =
        Quotient.mk (S2OrbitSetoid K)
          (WeierstrassCurve.Affine.Point.mk hPeq, WeierstrassCurve.Affine.Point.mk hQeq) →
      PQ'.1 ≠ 0 ∧ PQ'.1 ≠ T2 K ∧ PQ'.2 ≠ 0 := by
  let P : (E2K K).Point := WeierstrassCurve.Affine.Point.mk hPeq
  let Q : (E2K K).Point := WeierstrassCurve.Affine.Point.mk hQeq
  intro PQ' hmk
  have hrel := Quotient.exact hmk
  have hP0 : P ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  have hPT : P ≠ T2 K := fun h => hpx0 (by injection h)
  have hQ0 : Q ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  rcases (eqvGen_sigma2_iff PQ' (P, Q)).mp hrel with rfl | hsig
  · exact ⟨hP0, hPT, hQ0⟩
  · have hPQ' : PQ' = sigma2 K (P, Q) := by
      rw [← (sigma2_free_involution PQ').2, ← hsig]
    rw [hPQ']
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have : P = T2 K := by
        have := congrArg (· + T2 K) h0
        simpa [sigma2, add_assoc, T2_add_self] using this
      exact hPT this
    · intro h0
      have : P = 0 := by
        have := congrArg (· + T2 K) h0
        simpa [sigma2, add_assoc, T2_add_self] using this
      exact hP0 this
    · intro h0
      exact hQ0 (neg_eq_zero.mp h0)

private lemma V1_equiv_S2AffPts {K : Type} [Field K] [IsAlgClosed K] (h2 : (2 : K) ≠ 0) :
    Nonempty ({ x : Fin 6 → K // InV I_S2 x } ≃ S2AffPts K) := by
  have : (E2K K).IsElliptic := E2K_isElliptic h2
  -- Define forward map from S2AffPts K to {x : Fin 6 -> K // InV I_S2 x}
  let toV1Raw : (E2K K).Point × (E2K K).Point → Fin 6 → K := fun PQ =>
    match PQ.1, PQ.2 with
    | .some x y _, .some u v _ =>
      ![2⁻¹, x - x⁻¹, y * (1 + x⁻¹ ^ 2), u, y * x⁻¹ * v, (x + x⁻¹) * v]
    | _, _ => 0
  have htoV1_inv : ∀ PQ : (E2K K).Point × (E2K K).Point,
      PQ.1 ≠ 0 → PQ.1 ≠ T2 K → PQ.2 ≠ 0 →
      toV1Raw (sigma2 K PQ) = toV1Raw PQ ∧ InV I_S2 (toV1Raw PQ) := by
    rintro ⟨P, Q⟩ hP0 hPT hQ0
    rcases P with _ | ⟨x, y, hP⟩
    · exact (hP0 rfl).elim
    rcases Q with _ | ⟨u, v, hQ⟩
    · exact (hQ0 rfl).elim
    have hx0 : x ≠ 0 := E2K_x_ne_zero_of_ne_T2 hP hPT
    have hPeq : y ^ 2 = x ^ 3 - x := (E2K_eq_iff x y).mp hP.1
    have hQeq : v ^ 2 = u ^ 3 - u := (E2K_eq_iff u v).mp hQ.1
    obtain ⟨hP', hadd⟩ := E2K_add_T2 hP hx0
    have hneg := E2K_neg_some hQ
    constructor
    · change toV1Raw (WeierstrassCurve.Affine.Point.some x y hP + T2 K,
        -(WeierstrassCurve.Affine.Point.some u v hQ)) = _
      rw [hadd, hneg]
      dsimp [toV1Raw]
      funext i; fin_cases i <;> dsimp <;> field_simp [hx0] <;> ring
    · rw [inV_S2_iff]
      dsimp [toV1Raw]
      refine ⟨by simp [mul_inv_cancel₀ h2], ?_, ?_, ?_, ?_, ?_⟩
      · field_simp [hx0]; linear_combination (x ^ 2 + 1) ^ 2 * hPeq
      · field_simp [hx0]; linear_combination v ^ 2 * hPeq + (x ^ 3 - x) * hQeq
      · field_simp [hx0]; linear_combination (x ^ 2 + 1) ^ 2 * hQeq
      · field_simp [hx0]; linear_combination v * (x ^ 2 + 1) * hPeq
      · field_simp [hx0]; ring
  -- Build equivalence using S2AffPts K -> {x // InV I_S2 x} and its inverse
  let fwd : S2AffPts K → { x : Fin 6 → K // InV I_S2 x } := fun ⟨o, ho⟩ =>
    ⟨toV1Raw (Quotient.out o),
      let h := ho (Quotient.out o) (Quotient.out_eq o)
      (htoV1_inv (Quotient.out o) h.1 h.2.1 h.2.2).2⟩
  have hfwd_mk : ∀ (PQ : (E2K K).Point × (E2K K).Point) (h : _),
      (fwd ⟨Quotient.mk (S2OrbitSetoid K) PQ, h⟩).1 = toV1Raw PQ := by
    intro PQ h
    change toV1Raw (Quotient.out (Quotient.mk (S2OrbitSetoid K) PQ)) = toV1Raw PQ
    set PQ' := Quotient.out (Quotient.mk (S2OrbitSetoid K) PQ)
    have hrel : (S2OrbitSetoid K).r PQ' PQ := Quotient.exact (Quotient.out_eq _)
    rcases (eqvGen_sigma2_iff PQ' PQ).mp hrel with heq | heq
    · rw [heq]
    · rw [heq]
      have hmk' : Quotient.mk (S2OrbitSetoid K) PQ' = Quotient.mk (S2OrbitSetoid K) PQ :=
        Quotient.out_eq _
      have ⟨hP0', hPT', hQ0'⟩ := h PQ' hmk'
      exact (htoV1_inv PQ' hP0' hPT' hQ0').1.symm
  -- Inverse map: given x in V_1(K), reconstruct an orbit in S2AffPts K (pure term mode!)
  let bwd_hrs (X : Fin 6 → K) (hX : InV I_S2 X) :=
    V1_exists_rs
      (hab := by linear_combination ((inV_S2_iff X).mp hX).2.1)
      (hz1 := sub_eq_zero.mp ((inV_S2_iff X).mp hX).2.2.1)
      (hz2 := sub_eq_zero.mp ((inV_S2_iff X).mp hX).2.2.2.1)
      (hz3 := sub_eq_zero.mp ((inV_S2_iff X).mp hX).2.2.2.2.1)
      (hv := Classical.choose_spec (exists_sqrt_algClosed (X 3 ^ 3 - X 3)))
  let bwd_P (X : Fin 6 → K) (hX : InV I_S2 X) :=
    V1_bwd_Peq h2
      (hab := by linear_combination ((inV_S2_iff X).mp hX).2.1)
      (hr2 := (Classical.choose_spec (bwd_hrs X hX)).1)
      (hs2 := (Classical.choose_spec (bwd_hrs X hX)).2.1)
      (hrs' := (Classical.choose_spec (bwd_hrs X hX)).2.2.1)
  let bwd : { x : Fin 6 → K // InV I_S2 x } → S2AffPts K := fun p =>
    ⟨Quotient.mk (S2OrbitSetoid K)
      (WeierstrassCurve.Affine.Point.mk (bwd_P p.1 p.2).2,
       WeierstrassCurve.Affine.Point.mk
         ((E2K_eq_iff (p.1 3) (Classical.choose (exists_sqrt_algClosed (p.1 3 ^ 3 - p.1 3)))).mpr
           (Classical.choose_spec (exists_sqrt_algClosed (p.1 3 ^ 3 - p.1 3))))),
      V1_bwd_orbit_ok (bwd_P p.1 p.2).1 (bwd_P p.1 p.2).2
        ((E2K_eq_iff (p.1 3) (Classical.choose (exists_sqrt_algClosed (p.1 3 ^ 3 - p.1 3)))).mpr
          (Classical.choose_spec (exists_sqrt_algClosed (p.1 3 ^ 3 - p.1 3))))⟩
  refine ⟨{
    toFun := bwd
    invFun := fwd
    left_inv := fun ⟨X, hX⟩ => by
      apply Subtype.ext
      dsimp only [bwd]
      rw [hfwd_mk _ (V1_bwd_orbit_ok (bwd_P X hX).1 (bwd_P X hX).2 _)]
      dsimp only [toV1Raw, WeierstrassCurve.Affine.Point.mk]
      have hX' := (inV_S2_iff X).mp hX
      set a := X 1; set b := X 2; set u := X 3; set z1 := X 4; set z2 := X 5
      set v := Classical.choose (exists_sqrt_algClosed (u ^ 3 - u))
      set rs := Classical.choose (bwd_hrs X hX)
      have hspec := Classical.choose_spec (bwd_hrs X hX)
      set r := rs.1; set s := rs.2
      have hr2 : r ^ 2 = a := hspec.1
      have hs2 : s ^ 2 = a ^ 2 + 4 := hspec.2.1
      have hrs' : r * s = b := hspec.2.2.1
      set px := (s + a) / 2; set py := (b + a * r) / 2
      have hpx_inv : px⁻¹ = (s - a) / 2 := by
        have hmul : px * ((s - a) / 2) = 1 := by
          dsimp [px]; field_simp [h2]; linear_combination hs2
        exact inv_eq_of_mul_eq_one_right hmul
      have ht : X 0 = 2⁻¹ := by
        have : 2 * X 0 = 1 := sub_eq_zero.mp hX'.1
        field_simp [h2]; linear_combination this
      funext i; fin_cases i
      · exact ht.symm
      · change px - px⁻¹ = a
        rw [hpx_inv]; dsimp [px]; field_simp [h2]; ring
      · change py * (1 + px⁻¹ ^ 2) = b
        rw [hpx_inv]; dsimp [py]; field_simp [h2]
        linear_combination (b - a * r) * hs2 + 2 * a * (s - a) * hrs'
      · rfl
      · change py * px⁻¹ * v = z1
        rw [hpx_inv]; dsimp [py]
        have hpy_inv : (b + a * r) / 2 * ((s - a) / 2) = r := by
          field_simp [h2]
          linear_combination r * hs2 - (s - a) * hrs'
        rw [hpy_inv]
        exact hspec.2.2.2.1
      · change (px + px⁻¹) * v = z2
        rw [hpx_inv]; dsimp [px]
        have hsum : (s + a) / 2 + (s - a) / 2 = s := by field_simp [h2]; ring
        rw [hsum]
        exact hspec.2.2.2.2
    right_inv := fun ⟨o, ho⟩ => by
      apply Subtype.ext
      obtain ⟨⟨P, Q⟩, rfl⟩ := Quotient.exists_rep o
      have ⟨hP0, hPT, hQ0⟩ := ho (P, Q) rfl
      rcases P with _ | ⟨x, y, hP⟩
      · exact (hP0 rfl).elim
      rcases Q with _ | ⟨u, v, hQ⟩
      · exact (hQ0 rfl).elim
      have hx0 : x ≠ 0 := E2K_x_ne_zero_of_ne_T2 hP hPT
      have hPeq : y ^ 2 = x ^ 3 - x := (E2K_eq_iff x y).mp hP.1
      have hQeq : v ^ 2 = u ^ 3 - u := (E2K_eq_iff u v).mp hQ.1
      -- Show the reconstructed orbit equals [(P, Q)]
      dsimp only [bwd]
      set X := (fwd ⟨Quotient.mk (S2OrbitSetoid K) (_, _), ho⟩).1
      have hXeq : X = ![2⁻¹, x - x⁻¹, y * (1 + x⁻¹ ^ 2), u, y * x⁻¹ * v, (x + x⁻¹) * v] :=
        hfwd_mk _ ho
      set v' := Classical.choose (exists_sqrt_algClosed (X 3 ^ 3 - X 3))
      have hv' : v' ^ 2 = X 3 ^ 3 - X 3 := Classical.choose_spec (exists_sqrt_algClosed (X 3 ^ 3 - X 3))
      set rs := Classical.choose (bwd_hrs X (fwd ⟨_, ho⟩).2)
      have hspec := Classical.choose_spec (bwd_hrs X (fwd ⟨_, ho⟩).2)
      set r := rs.1; set s := rs.2
      have hX1 : X 1 = x - x⁻¹ := by rw [hXeq]; rfl
      have hX2 : X 2 = y * (1 + x⁻¹ ^ 2) := by rw [hXeq]; rfl
      have hX3 : X 3 = u := by rw [hXeq]; rfl
      have hX4 : X 4 = y * x⁻¹ * v := by rw [hXeq]; rfl
      have hX5 : X 5 = (x + x⁻¹) * v := by rw [hXeq]; rfl
      rw [hX3] at hv'
      have hv_cases : v' = v ∨ v' = -v := by
        have hfac : (v' - v) * (v' + v) = 0 := by linear_combination hv' - hQeq
        rcases mul_eq_zero.mp hfac with h1 | h2'
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2')
      have hs_cases : s = x + x⁻¹ ∨ s = -(x + x⁻¹) := by
        have hs2 : s ^ 2 = (x + x⁻¹) ^ 2 := by
          have hs2' : s ^ 2 = X 1 ^ 2 + 4 := hspec.2.1
          rw [hs2', hX1]; field_simp [hx0]; ring
        have hfac : (s - (x + x⁻¹)) * (s + (x + x⁻¹)) = 0 := by linear_combination hs2
        rcases mul_eq_zero.mp hfac with h1 | h2'
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2')
      -- Clean direct case split on v = 0 vs v ≠ 0, handling both s = 0 and s ≠ 0 cleanly!
      have hpair : (s = x + x⁻¹ ∧ r = y * x⁻¹ ∧ v' = v) ∨
          (s = -(x + x⁻¹) ∧ r = -(y * x⁻¹) ∧ v' = -v) := by
        have hr2 : r ^ 2 = (y * x⁻¹) ^ 2 := by
          rw [hspec.1, hX1]; field_simp [hx0]; linear_combination -hPeq
        have hr_cases : r = y * x⁻¹ ∨ r = -(y * x⁻¹) := by
          have hfac : (r - y * x⁻¹) * (r + y * x⁻¹) = 0 := by linear_combination hr2
          rcases mul_eq_zero.mp hfac with h1 | h2'
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (eq_neg_of_add_eq_zero_left h2')
        by_cases hv0 : v = 0
        · have hv'0 : v' = 0 := by rcases hv_cases with h | h <;> simp [hv0, h]
          by_cases hs0 : s = 0
          · have hxsum0 : x + x⁻¹ = 0 := by
              rcases hs_cases with h | h
              · exact h.symm.trans hs0
              · exact neg_eq_zero.mp (h.symm.trans hs0)
            rcases hr_cases with hr1 | hr2'
            · exact Or.inl ⟨by rw [hs0, hxsum0], hr1, by rw [hv'0, hv0]⟩
            · exact Or.inr ⟨by rw [hs0, hxsum0, neg_zero], hr2', by rw [hv'0, hv0, neg_zero]⟩
          · rcases hs_cases with hs1 | hs2
            · refine Or.inl ⟨hs1, ?_, by rw [hv'0, hv0]⟩
              have : s * r = s * (y * x⁻¹) := by
                rw [mul_comm, hspec.2.2.1, hX2, hs1]; field_simp [hx0]
              exact mul_left_cancel₀ hs0 this
            · refine Or.inr ⟨hs2, ?_, by rw [hv'0, hv0, neg_zero]⟩
              have : s * r = s * (-(y * x⁻¹)) := by
                rw [mul_comm, hspec.2.2.1, hX2, hs2]; field_simp [hx0]
              exact mul_left_cancel₀ hs0 this
        · rcases hv_cases with hv1 | hv2
          · refine Or.inl ⟨?_, ?_, hv1⟩
            · have h5 : s * v' = X 5 := hspec.2.2.2.2
              rw [hv1, hX5] at h5
              exact mul_right_cancel₀ hv0 h5
            · have h4 : r * v' = X 4 := hspec.2.2.2.1
              rw [hv1, hX4] at h4
              exact mul_right_cancel₀ hv0 h4
          · refine Or.inr ⟨?_, ?_, hv2⟩
            · have h5 : s * v' = X 5 := hspec.2.2.2.2
              rw [hv2, hX5] at h5
              have : (-s) * v = (x + x⁻¹) * v := by linear_combination h5
              have hs' := mul_right_cancel₀ hv0 this
              linear_combination -hs'
            · have h4 : r * v' = X 4 := hspec.2.2.2.1
              rw [hv2, hX4] at h4
              have : (-r) * v = (y * x⁻¹) * v := by linear_combination h4
              have hr' := mul_right_cancel₀ hv0 this
              linear_combination -hr'
      apply Quotient.sound
      change (S2OrbitSetoid K).r _ _
      rw [eqvGen_sigma2_iff]
      rcases hpair with ⟨hs1, hr1, hv1⟩ | ⟨hs2, hr2, hv2⟩
      · left
        ext1
        · dsimp only [WeierstrassCurve.Affine.Point.mk]
          congr 1
          · change (s + X 1) / 2 = x; rw [hs1, hX1]; field_simp [h2, hx0]; ring
          · change (X 2 + X 1 * r) / 2 = y; rw [hX2, hX1, hr1]; field_simp [h2, hx0]; ring
        · dsimp only [WeierstrassCurve.Affine.Point.mk]
          congr 1
      · right
        obtain ⟨hP', hadd⟩ := E2K_add_T2 hP hx0
        have hneg := E2K_neg_some hQ
        suffices h : (WeierstrassCurve.Affine.Point.mk (bwd_P X (fwd ⟨_, ho⟩).2).2,
            WeierstrassCurve.Affine.Point.mk
              ((E2K_eq_iff (X 3) v').mpr (Classical.choose_spec (exists_sqrt_algClosed (X 3 ^ 3 - X 3))))) =
            sigma2 K (WeierstrassCurve.Affine.Point.some x y hP,
              WeierstrassCurve.Affine.Point.some u v hQ) by
          rw [h, (sigma2_free_involution _).2]
        ext1
        · dsimp only [sigma2]
          rw [hadd]
          dsimp only [WeierstrassCurve.Affine.Point.mk]
          congr 1
          · change (s + X 1) / 2 = -x⁻¹; rw [hs2, hX1]; field_simp [h2, hx0]; ring
          · change (X 2 + X 1 * r) / 2 = y / x ^ 2; rw [hX2, hX1, hr2]; field_simp [h2, hx0]; ring
        · dsimp only [sigma2]
          rw [hneg]
          dsimp only [WeierstrassCurve.Affine.Point.mk]
          congr 1 }⟩

private lemma frob_fix_iff_mem_range {F : Type} [Field F] [Fintype F] (x : AlgebraicClosure F) :
    frobAlgHom F x = x ↔ x ∈ Set.range (algebraMap F (AlgebraicClosure F)) := by
  let q := Fintype.card F
  let ι := algebraMap F (AlgebraicClosure F)
  constructor
  · intro hx
    -- x is a root of X^q - X, which has at most q roots in AlgebraicClosure F,
    -- while all q elements of range ι are distinct roots!
    let p : Polynomial (AlgebraicClosure F) := Polynomial.X ^ q - Polynomial.X
    have hp0 : p ≠ 0 := by
      intro h0
      have hq : 1 < q := Fintype.one_lt_card
      have hnd : p.natDegree = q := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow q
        · simp [hq]
      rw [h0] at hnd
      simp at hnd
      omega
    let S : Finset (AlgebraicClosure F) := Finset.univ.image ι
    have hS_card : S.card = q := by
      rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ]
    have hS_sub : S ⊆ p.roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot]
      rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
      simp [p, ← map_pow, q, FiniteField.pow_card]
    have hroots_le : p.roots.toFinset.card ≤ q := by
      calc p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
        _ ≤ p.natDegree := Polynomial.card_roots' p
        _ = q := by
            have hq : 1 < q := Fintype.one_lt_card
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
            · exact Polynomial.natDegree_X_pow q
            · simp [hq]
    have hEq : S = p.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub (by omega)
    have hx_mem : x ∈ p.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot]
      simp [p, sub_eq_zero]
      exact hx
    rw [← hEq] at hx_mem
    rcases Finset.mem_image.mp hx_mem with ⟨a, _, ha⟩
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    exact (frobAlgHom F).commutes a

private lemma exists_P0_E2 {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) :
    ∃ P0 : (E2K (AlgebraicClosure F)).Point,
      WeierstrassCurve.Affine.Point.map ((frobAlgHom F).restrictScalars ℤ) P0 =
        P0 + T2 (AlgebraicClosure F) := by
  let q := Fintype.card F
  let Fbar := AlgebraicClosure F
  let ι := algebraMap F Fbar
  have h2bar : (2 : Fbar) ≠ 0 := by
    intro h0; exact h2 (ι.injective (by rw [map_ofNat, map_zero]; exact h0))
  have : (E2K Fbar).IsElliptic := E2K_isElliptic h2bar
  -- Step 1: p(X) = X^(q+1) + 1 is separable over Fbar (derivative (q+1)X^q = X^q since q = 0 in Fbar!)
  let p : Polynomial Fbar := Polynomial.X ^ (q + 1) + 1
  have hp_deg : p.natDegree = q + 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow (q + 1)
    · simp
  have hq_zero : (q : Fbar) = 0 := by
    have : CharP F (ringChar F) := ringChar.charP F
    obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
    have : CharP Fbar (ringChar F) := charP_of_injective_algebraMap ι.injective (ringChar F)
    have hdiv : ringChar F ∣ q := by
      change ringChar F ∣ Fintype.card F
      rw [hcard]; exact dvd_pow_self _ n.ne_zero
    exact (CharP.cast_eq_zero_iff Fbar (ringChar F) q).mpr hdiv
  have hp_sep : p.Separable := by
    show IsCoprime p (Polynomial.derivative p)
    have hder : Polynomial.derivative p = Polynomial.X ^ q := by
      simp [p, Polynomial.derivative_X_pow, hq_zero]
    rw [hder]
    refine ⟨1, -Polynomial.X, ?_⟩
    simp [p]; ring
  have hA_card : p.roots.toFinset.card = q + 1 := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hp_sep),
      IsAlgClosed.card_roots_eq_natDegree (p := p), hp_deg]
  -- Step 2: Map A -> F via x |-> x + x^q; show every image is nonzero and fibers have size ≤ 2
  have hA_prop : ∀ x ∈ p.roots.toFinset, x ^ (q + 1) = -1 ∧ x ≠ 0 := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (by intro h0; rw [h0] at hp_deg; simp at hp_deg)] at hx
    have h1 : x ^ (q + 1) + 1 = 0 := by simpa [p] using hx
    have h2' : x ^ (q + 1) = -1 := eq_neg_of_add_eq_zero_left h1
    refine ⟨h2', fun h0 => ?_⟩
    rw [h0, zero_pow (Nat.succ_ne_zero q)] at h2'
    exact one_ne_zero (neg_eq_zero.mp h2'.symm)
  have htr_mem : ∀ x ∈ p.roots.toFinset, x + x ^ q ∈ Set.range ι := by
    intro x hx
    rw [← frob_fix_iff_mem_range]
    have ⟨hpow, hx0⟩ := hA_prop x hx
    have hxq : x ^ q = -x⁻¹ := by
      have : x ^ q * x = -1 := by rw [← pow_succ, hpow]
      apply mul_right_cancel₀ hx0
      rw [this, neg_mul, inv_mul_cancel₀ hx0]
    have hxq2 : (x ^ q) ^ q = x := by
      rw [hxq]
      have hq_odd : Odd q := by
        have hch : CharP F (ringChar F) := ringChar.charP F
        obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
        have hp2 : ringChar F ≠ 2 := by
          intro h2c
          have h0 : ((ringChar F : ℕ) : F) = 0 := CharP.cast_eq_zero F (ringChar F)
          rw [h2c] at h0
          exact h2 (by exact_mod_cast h0)
        have hp_odd : Odd (ringChar F) := hp.odd_of_ne_two hp2
        change Odd (Fintype.card F); rw [hcard]; exact hp_odd.pow
      have hneg_pow : (-x⁻¹) ^ q = -(x⁻¹) ^ q := Odd.neg_pow hq_odd _
      rw [hneg_pow, inv_pow, hxq, neg_inv, neg_neg, inv_inv]
    change (x + x ^ q) ^ q = x + x ^ q
    rw [show (x + x ^ q) ^ q = frobAlgHom F (x + x ^ q) from rfl, map_add]
    change x ^ q + (x ^ q) ^ q = x + x ^ q
    rw [hxq2, add_comm]
  have htr_ne0 : ∀ x ∈ p.roots.toFinset, x + x ^ q ≠ 0 := by
    intro x hx hsum0
    have ⟨hpow, hx0⟩ := hA_prop x hx
    have hxq : x ^ q = -x := eq_neg_of_add_eq_zero_right hsum0
    have hx2 : x ^ 2 = 1 := by
      have : (-x) * x = -1 := by rw [← hxq, ← pow_succ, hpow]
      linear_combination -this
    have hx1 : x = 1 ∨ x = -1 := by
      have hfac : (x - 1) * (x + 1) = 0 := by linear_combination hx2
      rcases mul_eq_zero.mp hfac with h1 | h2'
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2')
    have hfix : x ^ q = x := by
      rcases hx1 with rfl | rfl
      · exact one_pow q
      · have hq_odd : Odd q := by
          have hch : CharP F (ringChar F) := ringChar.charP F
          obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
          have hp2 : ringChar F ≠ 2 := by
            intro h2c
            have h0 : ((ringChar F : ℕ) : F) = 0 := CharP.cast_eq_zero F (ringChar F)
            rw [h2c] at h0
            exact h2 (by exact_mod_cast h0)
          change Odd (Fintype.card F); rw [hcard]; exact (hp.odd_of_ne_two hp2).pow
        exact Odd.neg_one_pow hq_odd
    rw [hfix] at hsum0
    have : (2 : Fbar) * x = 0 := by linear_combination hsum0
    exact (mul_eq_zero.mp this).elim h2bar hx0
  -- Step 3: Pigeonhole against nonzero squares in F (size (q-1)/2, each fiber ≤ 2, so 2*(q-1)/2 = q-1 < q+1)
  have hex_x : ∃ x ∈ p.roots.toFinset, ∃ u : F, ι u = x + x ^ q ∧ u ≠ 0 ∧ ¬ IsSquare u := by
    by_contra hall
    push Not at hall
    let Sq : Finset F := Finset.univ.filter (fun u : F => u ≠ 0 ∧ IsSquare u)
    have hSq_card : 2 * Sq.card ≤ q - 1 := by
      -- Map Fˣ -> Sq via r |-> r^2 is 2-to-1
      have hmap : ∀ r : Fˣ, (r : F) ^ 2 ∈ Sq := fun r => by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, pow_ne_zero 2 r.ne_zero, ⟨r, sq _⟩⟩
      have hfib : ∀ u ∈ Sq, (Finset.univ.filter (fun r : Fˣ => (r : F) ^ 2 = u)).card = 2 := by
        intro u hu
        rw [Finset.mem_filter] at hu
        rcases hu.2.2 with ⟨r, hr⟩
        have hr0 : r ≠ 0 := fun h0 => hu.2.1 (by rw [hr, h0, mul_zero])
        let ru := Units.mk0 r hr0
        have hne : ru ≠ -ru := fun h => by
          have h' : r = -r := congrArg Units.val h
          exact (mul_eq_zero.mp (show (2 : F) * r = 0 by linear_combination h')).elim h2 hr0
        have hset : Finset.univ.filter (fun s : Fˣ => (s : F) ^ 2 = u) = {ru, -ru} := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hs
            have hfac : (s.1 - r) * (s.1 + r) = 0 := by linear_combination hs - hr.symm
            rcases mul_eq_zero.mp hfac with h1 | h2'
            · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
            · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left h2'))
          · rintro (rfl | rfl) <;> simp [ru, sq, ← hr]
        rw [hset, Finset.card_pair hne]
      have htot := Finset.card_eq_sum_card_fiberwise (f := fun r : Fˣ => (r : F) ^ 2)
        (s := Finset.univ) (t := Sq) (fun r _ => hmap r)
      have hsum : ∑ u ∈ Sq, (Finset.univ.filter (fun r : Fˣ => (r : F) ^ 2 = u)).card = 2 * Sq.card := by
        rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hsum, Finset.card_univ, Fintype.card_units] at htot
      omega
    -- Every x in A maps to some u in Sq, and each u in Sq has at most 2 preimages (roots of X^2 - ι(u)X - 1)
    let fA : Fbar → F := fun x =>
      if h : x + x ^ q ∈ Set.range ι then Classical.choose h else 0
    have hfA_mem : ∀ x ∈ p.roots.toFinset, fA x ∈ Sq := by
      intro x hx
      have hmem := htr_mem x hx
      have hspec : ι (fA x) = x + x ^ q := by
        simp only [fA, dif_pos hmem]
        exact Classical.choose_spec hmem
      have hu0 : fA x ≠ 0 := fun h0 => htr_ne0 x hx (by rw [← hspec, h0, map_zero])
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hu0, hall x hx (fA x) hspec hu0⟩
    have hfA_fib : ∀ u ∈ Sq, (p.roots.toFinset.filter (fun x => fA x = u)).card ≤ 2 := by
      intro u _
      let qpoly : Polynomial Fbar := Polynomial.X ^ 2 - Polynomial.C (ι u) * Polynomial.X - 1
      have hq_nd : qpoly.natDegree = 2 := by
        have h1 : (Polynomial.X ^ 2 - Polynomial.C (ι u) * Polynomial.X : Polynomial Fbar).natDegree = 2 := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
          · exact Polynomial.natDegree_X_pow 2
          · rw [Polynomial.natDegree_X_pow 2]
            calc (Polynomial.C (ι u) * Polynomial.X).natDegree ≤ (Polynomial.C (ι u)).natDegree + Polynomial.X.natDegree :=
                  Polynomial.natDegree_mul_le
              _ = 1 := by simp
              _ < 2 := by decide
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact h1
        · simp [h1]
      have hq0 : qpoly ≠ 0 := by intro h0; rw [h0] at hq_nd; simp at hq_nd
      have hsub : p.roots.toFinset.filter (fun x => fA x = u) ⊆ qpoly.roots.toFinset := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0, Polynomial.IsRoot]
        have ⟨hpow, hx0⟩ := hA_prop x hx.1
        have hmem := htr_mem x hx.1
        have hspec : ι u = x + x ^ q := by
          rw [← hx.2]; simp only [fA, dif_pos hmem]; exact Classical.choose_spec hmem
        have hxq : x ^ q = -x⁻¹ := by
          have : x ^ q * x = -1 := by rw [← pow_succ, hpow]
          apply mul_right_cancel₀ hx0
          rw [this, neg_mul, inv_mul_cancel₀ hx0]
        simp only [qpoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
        rw [hspec, hxq, add_mul, neg_mul, inv_mul_cancel₀ hx0]
        ring
      calc (p.roots.toFinset.filter (fun x => fA x = u)).card
          ≤ qpoly.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ qpoly.roots.card := Multiset.toFinset_card_le _
        _ ≤ qpoly.natDegree := Polynomial.card_roots' qpoly
        _ = 2 := hq_nd
    have hcard_le : p.roots.toFinset.card ≤ 2 * Sq.card := by
      rw [Finset.card_eq_sum_card_fiberwise hfA_mem]
      calc ∑ u ∈ Sq, (p.roots.toFinset.filter (fun x => fA x = u)).card
          ≤ ∑ _u ∈ Sq, 2 := Finset.sum_le_sum hfA_fib
        _ = 2 * Sq.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  -- Step 4: Build P0 = (x, x*z) where z^2 = ι u (so z^q = -z)
  obtain ⟨x, hxA, u, hu_eq, hu0, huns⟩ := hex_x
  have ⟨hpow, hx0⟩ := hA_prop x hxA
  have hxq : x ^ q = -x⁻¹ := by
    have : x ^ q * x = -1 := by rw [← pow_succ, hpow]
    apply mul_right_cancel₀ hx0
    rw [this, neg_mul, inv_mul_cancel₀ hx0]
  obtain ⟨z, hz⟩ := exists_sqrt_algClosed (ι u)
  have hz_ne0 : z ≠ 0 := fun h0 => hu0 (ι.injective (by rw [← hz, h0, zero_pow (by decide), map_zero]))
  have hzq : z ^ q = -z := by
    have hsq : (z ^ q) ^ 2 = z ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, hz, ← map_pow]
      change ι (u ^ Fintype.card F) = ι u
      rw [FiniteField.pow_card]
    have hfac : (z ^ q - z) * (z ^ q + z) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2'
    · exfalso
      have hfix : frobAlgHom F z = z := sub_eq_zero.mp h1
      obtain ⟨r, hr⟩ := (frob_fix_iff_mem_range z).mp hfix
      apply huns
      refine ⟨r, ι.injective ?_⟩
      rw [map_mul, hr, ← sq, hz]
    · exact eq_neg_of_add_eq_zero_left h2'
  let y := x * z
  have hP0_eq : (E2K (AlgebraicClosure F)).Equation x y := by
    rw [E2K_eq_iff]
    dsimp [y]
    rw [mul_pow, hz, hu_eq, hxq]
    field_simp [hx0]
    ring
  let P0 : (E2K (AlgebraicClosure F)).Point := WeierstrassCurve.Affine.Point.mk hP0_eq
  refine ⟨P0, ?_⟩
  obtain ⟨hP', hadd⟩ := E2K_add_T2 (WeierstrassCurve.Affine.equation_iff_nonsingular.mp hP0_eq) hx0
  dsimp only [P0, WeierstrassCurve.Affine.Point.mk]
  rw [WeierstrassCurve.Affine.Point.map_some, hadd]
  congr 1
  change (x * z) ^ q = x * z / x ^ 2
  rw [mul_pow, hxq, hzq, neg_mul_neg, div_eq_mul_inv, pow_two, mul_inv]
  calc x⁻¹ * z = (x * x⁻¹) * (x⁻¹ * z) := by rw [mul_inv_cancel₀ hx0, one_mul]
    _ = x * z * (x⁻¹ * x⁻¹) := by ring

private lemma frob_E2_fix_coords {F : Type} [Field F] [Fintype F]
    {x y : AlgebraicClosure F} {hxy : (E2K (AlgebraicClosure F)).Nonsingular x y}
    (hP : WeierstrassCurve.Affine.Point.map ((frobAlgHom F).restrictScalars ℤ)
        (WeierstrassCurve.Affine.Point.some x y hxy) =
      WeierstrassCurve.Affine.Point.some x y hxy) :
    frobAlgHom F x = x ∧ frobAlgHom F y = y := by
  rw [WeierstrassCurve.Affine.Point.map_some] at hP
  exact ⟨by injection hP, by injection hP⟩

private lemma frob_E2_neg_coords {F : Type} [Field F] [Fintype F]
    {x y : AlgebraicClosure F} {hxy : (E2K (AlgebraicClosure F)).Nonsingular x y}
    (hQ : WeierstrassCurve.Affine.Point.map ((frobAlgHom F).restrictScalars ℤ)
        (WeierstrassCurve.Affine.Point.some x y hxy) =
      -(WeierstrassCurve.Affine.Point.some x y hxy)) :
    frobAlgHom F x = x ∧ frobAlgHom F y = -y := by
  rw [WeierstrassCurve.Affine.Point.map_some, E2K_neg_some hxy] at hQ
  exact ⟨by injection hQ, by injection hQ⟩

private lemma card_S2FrobPts {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) :
    Nat.card (S2FrobPts F) = (Fintype.card F + 1) * Nat.card (E2K F).Point := by
  let q := Fintype.card F
  let Fbar := AlgebraicClosure F
  let ι := algebraMap F Fbar
  have h2bar : (2 : Fbar) ≠ 0 := fun h0 => h2 (ι.injective (by rw [map_ofNat, map_zero]; exact h0))
  have : (E2K F).IsElliptic := E2K_isElliptic h2
  have : (E2K Fbar).IsElliptic := E2K_isElliptic h2bar
  let fE : (E2K Fbar).Point →+ (E2K Fbar).Point :=
    WeierstrassCurve.Affine.Point.map ((frobAlgHom F).restrictScalars ℤ)
  -- Subtypes of untwisted & twisted points
  let FixP := { P : (E2K Fbar).Point // fE P = P }
  let TwP := { P : (E2K Fbar).Point // fE P = P + T2 Fbar }
  let TwQ := { Q : (E2K Fbar).Point // fE Q = -Q }
  -- Bijection FixP ≃ (E2K F).Point
  have hFix_equiv : FixP ≃ (E2K F).Point :=
    { toFun := fun ⟨P, hP⟩ =>
        match P, hP with
        | .zero, _ => .zero
        | .some x y hxy, hP =>
          let xF := Classical.choose ((frob_fix_iff_mem_range x).mp (frob_E2_fix_coords hP).1)
          let yF := Classical.choose ((frob_fix_iff_mem_range y).mp (frob_E2_fix_coords hP).2)
          WeierstrassCurve.Affine.Point.mk (show (E2K F).Equation xF yF by
            rw [E2K_eq_iff]
            apply ι.injective
            have hxF : ι xF = x := Classical.choose_spec ((frob_fix_iff_mem_range x).mp (frob_E2_fix_coords hP).1)
            have hyF : ι yF = y := Classical.choose_spec ((frob_fix_iff_mem_range y).mp (frob_E2_fix_coords hP).2)
            simpa [map_pow, map_sub, hxF, hyF] using (E2K_eq_iff x y).mp hxy.1)
      invFun := fun P =>
        ⟨WeierstrassCurve.Affine.Point.map (Algebra.ofId F Fbar |>.restrictScalars ℤ) P, by
          rcases P with _ | ⟨x, y, hxy⟩
          · rfl
          · dsimp only [fE]
            rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]
            congr 1 <;> exact (frobAlgHom F).commutes _⟩
      left_inv := fun ⟨P, hP⟩ => by
        apply Subtype.ext
        rcases P with _ | ⟨x, y, hxy⟩
        · rfl
        · dsimp only [WeierstrassCurve.Affine.Point.mk]
          rw [WeierstrassCurve.Affine.Point.map_some]
          congr 1
          · exact Classical.choose_spec ((frob_fix_iff_mem_range x).mp (frob_E2_fix_coords hP).1)
          · exact Classical.choose_spec ((frob_fix_iff_mem_range y).mp (frob_E2_fix_coords hP).2)
      right_inv := fun P => by
        rcases P with _ | ⟨x, y, hxy⟩
        · rfl
        · dsimp only
          simp only [WeierstrassCurve.Affine.Point.map_some]
          dsimp only [WeierstrassCurve.Affine.Point.mk]
          congr 1
          · exact ι.injective (Classical.choose_spec ((frob_fix_iff_mem_range (ι x)).mp ((frobAlgHom F).commutes x)))
          · exact ι.injective (Classical.choose_spec ((frob_fix_iff_mem_range (ι y)).mp ((frobAlgHom F).commutes y))) }
  have : Finite (E2K F).Point := by
    have he := (E2K F).pointEquiv
    have : Finite (WithZero { xy : F × F // (E2K F).Equation xy.1 xy.2 }) :=
      inferInstanceAs (Finite (Option { xy : F × F // (E2K F).Equation xy.1 xy.2 }))
    exact Finite.of_equiv _ he.symm
  have : Finite FixP := Finite.of_equiv _ hFix_equiv.symm
  -- Bijection TwP ≃ FixP via translation by P0
  obtain ⟨P0, hP0⟩ := exists_P0_E2 h2
  change fE P0 = P0 + T2 Fbar at hP0
  have hTwP_equiv : TwP ≃ FixP :=
    { toFun := fun ⟨P, hP⟩ => ⟨P - P0, by
        rw [map_sub, hP, hP0]
        abel⟩
      invFun := fun ⟨P, hP⟩ => ⟨P + P0, by
        rw [map_add, hP, hP0]
        abel⟩
      left_inv := fun ⟨P, _⟩ => Subtype.ext (sub_add_cancel P P0)
      right_inv := fun ⟨P, _⟩ => Subtype.ext (add_sub_cancel_right P P0) }
  have : Finite TwP := Finite.of_equiv _ hTwP_equiv.symm
  -- Finite & cardinality of FixP ⊕ TwQ: equals 2 * (q + 1)
  have hTwQ_equiv :
      TwQ ≃ Option { xy : F × Fbar // xy.2 ^ 2 = ι (xy.1 ^ 3 - xy.1) ∧ frobAlgHom F xy.2 = -xy.2 } :=
    { toFun := fun ⟨Q, hQ⟩ =>
        match Q, hQ with
        | .zero, _ => none
        | .some x y hxy, hQ =>
          let xF := Classical.choose ((frob_fix_iff_mem_range x).mp (frob_E2_neg_coords hQ).1)
          some ⟨(xF, y),
            by
              have hxF : ι xF = x := Classical.choose_spec ((frob_fix_iff_mem_range x).mp (frob_E2_neg_coords hQ).1)
              have heq := (E2K_eq_iff x y).mp hxy.1
              simpa [map_sub, map_pow, hxF] using heq,
            (frob_E2_neg_coords hQ).2⟩
      invFun := fun o =>
        match o with
        | none => ⟨0, by simp⟩
        | some ⟨⟨xF, y⟩, heq, hy⟩ =>
          have hEq : (E2K Fbar).Equation (ι xF) y := by
            rw [E2K_eq_iff]; simpa [map_sub, map_pow] using heq
          ⟨WeierstrassCurve.Affine.Point.mk hEq, by
            have hneg := E2K_neg_some (WeierstrassCurve.Affine.equation_iff_nonsingular.mp hEq)
            dsimp only [fE, WeierstrassCurve.Affine.Point.mk]
            rw [WeierstrassCurve.Affine.Point.map_some, hneg]
            congr 1
            exact (frobAlgHom F).commutes xF⟩
      left_inv := fun ⟨Q, hQ⟩ => by
        apply Subtype.ext
        rcases Q with _ | ⟨x, y, hxy⟩
        · rfl
        · dsimp only [WeierstrassCurve.Affine.Point.mk]
          congr 1
          exact Classical.choose_spec ((frob_fix_iff_mem_range x).mp (frob_E2_neg_coords hQ).1)
      right_inv := fun o => by
        rcases o with _ | ⟨⟨xF, y⟩, heq, hy⟩
        · rfl
        · dsimp only [WeierstrassCurve.Affine.Point.mk]
          congr 1
          exact Subtype.ext (Prod.ext
            (ι.injective (Classical.choose_spec ((frob_fix_iff_mem_range (ι xF)).mp ((frobAlgHom F).commutes xF))))
            rfl) }
  -- Prove Finset/Fintype count: for each x : F, (# y with y^2 = f(x), frob y = y) + (# y with y^2 = f(x), frob y = -y) = 2
  have hfiber_sum : ∀ xF : F,
      Finite { y : Fbar // y ^ 2 = ι (xF ^ 3 - xF) ∧ frobAlgHom F y = -y } ∧
      Nat.card { y : F // y ^ 2 = xF ^ 3 - xF } +
        Nat.card { y : Fbar // y ^ 2 = ι (xF ^ 3 - xF) ∧ frobAlgHom F y = -y } = 2 := by
    intro xF
    let c := xF ^ 3 - xF
    by_cases hc : c = 0
    · have h1 : Nat.card { y : F // y ^ 2 = c } = 1 := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_eq_one_iff.mpr ⟨⟨0, by simp [hc]⟩, fun ⟨y, hy⟩ => by
          rw [hc] at hy; exact Subtype.ext (sq_eq_zero_iff.mp hy)⟩
      have huniq : { y : Fbar // y ^ 2 = ι c ∧ frobAlgHom F y = -y } ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨0, by simp [hc], by simp⟩
          left_inv := fun ⟨y, hy, _⟩ => by
            change y ^ 2 = ι c at hy
            rw [hc, map_zero] at hy
            exact Subtype.ext (sq_eq_zero_iff.mp hy).symm
          right_inv := fun _ => rfl }
      have : Finite { y : Fbar // y ^ 2 = ι c ∧ frobAlgHom F y = -y } := Finite.of_equiv _ huniq.symm
      exact ⟨this, by rw [h1, Nat.card_congr huniq, Nat.card_unique]⟩
    · by_cases hsq : IsSquare c
      · rcases hsq with ⟨r, hr⟩
        have hr0 : r ≠ 0 := fun h0 => hc (by rw [hr, h0, mul_zero])
        have h1 : Nat.card { y : F // y ^ 2 = c } = 2 := by
          rw [Nat.card_eq_fintype_card]
          have h := card_sq_eq h2 c
          have hq : qchar c = 1 := by simp [qchar, hc, show IsSquare c from ⟨r, hr⟩]
          rw [hq] at h; omega
        have hemp : IsEmpty { y : Fbar // y ^ 2 = ι c ∧ frobAlgHom F y = -y } :=
          ⟨fun ⟨y, hy, hfy⟩ => by
            have hyr : y = ι r ∨ y = -(ι r) := by
              have hfac : (y - ι r) * (y + ι r) = 0 := by
                have hcr : ι c = ι r ^ 2 := by rw [hr, map_mul, sq]
                linear_combination hy + hcr
              rcases mul_eq_zero.mp hfac with h1 | h2'
              · exact Or.inl (sub_eq_zero.mp h1)
              · exact Or.inr (eq_neg_of_add_eq_zero_left h2')
            have hfix : frobAlgHom F y = y := by
              rcases hyr with rfl | rfl
              · exact (frobAlgHom F).commutes r
              · rw [map_neg, (frobAlgHom F).commutes r]
            have h2y : (2 : Fbar) * y = 0 := by linear_combination hfy - hfix
            have hy0 : y = 0 := (mul_eq_zero.mp h2y).resolve_left h2bar
            exact hc (ι.injective (by rw [← hy, hy0, zero_pow (by decide), map_zero]))⟩
        letI : Fintype { y : Fbar // y ^ 2 = ι c ∧ frobAlgHom F y = -y } := Fintype.ofIsEmpty
        exact ⟨inferInstance, by rw [h1, Nat.card_eq_fintype_card, Fintype.card_eq_zero]⟩
      · have h1 : Nat.card { y : F // y ^ 2 = c } = 0 := by
          rw [Nat.card_eq_fintype_card]
          exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨y, hy⟩ => hsq ⟨y, by rw [← sq, hy]⟩⟩
        obtain ⟨r, hr⟩ := exists_sqrt_algClosed (ι c)
        have hr0 : r ≠ 0 := fun h0 => hc (ι.injective (by rw [← hr, h0, zero_pow (by decide), map_zero]))
        have hr_neg : frobAlgHom F r = -r := by
          have hsq' : (frobAlgHom F r) ^ 2 = r ^ 2 := by
            rw [← map_pow, hr, (frobAlgHom F).commutes c]
          have hfac : (frobAlgHom F r - r) * (frobAlgHom F r + r) = 0 := by linear_combination hsq'
          rcases mul_eq_zero.mp hfac with h1' | h2'
          · exfalso
            obtain ⟨a, ha⟩ := (frob_fix_iff_mem_range r).mp (sub_eq_zero.mp h1')
            exact hsq ⟨a, ι.injective (by rw [map_mul, ha, ← sq, hr])⟩
          · exact eq_neg_of_add_eq_zero_left h2'
        have hrne : r ≠ -r := fun h =>
          (mul_eq_zero.mp (show (2 : Fbar) * r = 0 by linear_combination h)).elim h2bar hr0
        have hbool : { y : Fbar // y ^ 2 = ι c ∧ frobAlgHom F y = -y } ≃ Bool :=
          { toFun := fun ⟨y, _⟩ => decide (y = r)
            invFun := fun b => if b then ⟨r, hr, hr_neg⟩
              else ⟨-r, by rw [neg_sq, hr], by rw [map_neg, hr_neg]⟩
            left_inv := fun ⟨y, hy, _⟩ => by
              have hfac : (y - r) * (y + r) = 0 := by linear_combination hy - hr
              rcases mul_eq_zero.mp hfac with h1' | h2'
              · have h' := sub_eq_zero.mp h1'; subst h'; simp
              · have h' := eq_neg_of_add_eq_zero_left h2'; subst h'; simp [hrne.symm]
            right_inv := fun b => by cases b <;> simp [hrne.symm] }
        have : Finite { y : Fbar // y ^ 2 = ι c ∧ frobAlgHom F y = -y } := Finite.of_equiv _ hbool.symm
        exact ⟨this, by rw [h1, Nat.card_congr hbool, Nat.card_eq_fintype_card, Fintype.card_bool]⟩
  have : ∀ xF : F, Finite { y : Fbar // y ^ 2 = ι (xF ^ 3 - xF) ∧ frobAlgHom F y = -y } :=
    fun xF => (hfiber_sum xF).1
  have hTwQ_sigma :
      { xy : F × Fbar // xy.2 ^ 2 = ι (xy.1 ^ 3 - xy.1) ∧ frobAlgHom F xy.2 = -xy.2 } ≃
        Σ xF : F, { y : Fbar // y ^ 2 = ι (xF ^ 3 - xF) ∧ frobAlgHom F y = -y } :=
    { toFun := fun ⟨⟨xF, y⟩, h1, h2'⟩ => ⟨xF, ⟨y, h1, h2'⟩⟩
      invFun := fun ⟨xF, ⟨y, h1, h2'⟩⟩ => ⟨⟨xF, y⟩, h1, h2'⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl }
  have : Finite TwQ :=
    Finite.of_equiv _ ((Equiv.optionCongr hTwQ_sigma.symm).trans hTwQ_equiv.symm)
  have hQ_sum : Nat.card (E2K F).Point + Nat.card TwQ = 2 * (q + 1) := by
    have hE2_sigma : (E2K F).Point ≃ Option (Σ xF : F, { y : F // y ^ 2 = xF ^ 3 - xF }) :=
      ((E2K F).pointEquiv).trans <| Equiv.optionCongr
        { toFun := fun ⟨⟨xF, y⟩, h⟩ => ⟨xF, ⟨y, (E2K_eq_iff xF y).mp h⟩⟩
          invFun := fun ⟨xF, ⟨y, h⟩⟩ => ⟨⟨xF, y⟩, (E2K_eq_iff xF y).mpr h⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have h1 : Nat.card (E2K F).Point = 1 + ∑ xF : F, Nat.card { y : F // y ^ 2 = xF ^ 3 - xF } := by
      rw [Nat.card_congr hE2_sigma, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
      simp_rw [Nat.card_eq_fintype_card]
      omega
    letI : ∀ xF : F, Fintype { y : Fbar // y ^ 2 = ι (xF ^ 3 - xF) ∧ frobAlgHom F y = -y } :=
      fun xF => Fintype.ofFinite _
    have h2' : Nat.card TwQ =
        1 + ∑ xF : F, Nat.card { y : Fbar // y ^ 2 = ι (xF ^ 3 - xF) ∧ frobAlgHom F y = -y } := by
      rw [Nat.card_congr (hTwQ_equiv.trans (Equiv.optionCongr hTwQ_sigma)),
        Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
      have hcard_eq : ∀ xF : F,
          Fintype.card { y : Fbar // y ^ 2 = ι (xF ^ 3 - xF) ∧ frobAlgHom F y = -y } =
          Nat.card { y : Fbar // y ^ 2 = ι (xF ^ 3 - xF) ∧ frobAlgHom F y = -y } :=
        fun _ => (Nat.card_eq_fintype_card).symm
      simp_rw [hcard_eq]
      omega
    rw [h1, h2']
    have hsum2 :
        (∑ xF : F, Nat.card { y : F // y ^ 2 = xF ^ 3 - xF }) +
          (∑ xF : F, Nat.card { y : Fbar // y ^ 2 = ι (xF ^ 3 - xF) ∧ frobAlgHom F y = -y }) = 2 * q := by
      rw [← Finset.sum_add_distrib]
      have hstep : ∀ xF ∈ (Finset.univ : Finset F),
          Nat.card { y : F // y ^ 2 = xF ^ 3 - xF } +
            Nat.card { y : Fbar // y ^ 2 = ι (xF ^ 3 - xF) ∧ frobAlgHom F y = -y } = 2 :=
        fun xF _ => (hfiber_sum xF).2
      rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    omega
  -- Orbit counting bijection: S2FrobPts F × Bool ≃ (FixP × FixP) ⊕ (TwP × TwQ)
  have horbit_equiv : S2FrobPts F × Bool ≃ (FixP × FixP) ⊕ (TwP × TwQ) :=
    { toFun := fun ⟨⟨o, ho⟩, b⟩ =>
        let PQ := if b then sigma2 Fbar (Quotient.out o) else Quotient.out o
        have hmk : Quotient.mk (S2OrbitSetoid Fbar) PQ = o := by
          dsimp only [PQ]
          cases b
          · exact Quotient.out_eq o
          · exact (Quotient.sound ((eqvGen_sigma2_iff _ _).mpr (Or.inr rfl))).symm.trans (Quotient.out_eq o)
        have hfrob_rel : (S2OrbitSetoid Fbar).r (frobE2Prod F PQ) PQ := by
          apply Quotient.exact
          have := ho
          rw [← hmk] at this
          exact this
        if hfix : frobE2Prod F PQ = PQ then
          Sum.inl (⟨PQ.1, congrArg Prod.fst hfix⟩, ⟨PQ.2, congrArg Prod.snd hfix⟩)
        else
          have htw : frobE2Prod F PQ = sigma2 Fbar PQ := by
            rcases (eqvGen_sigma2_iff _ _).mp hfrob_rel with h1 | h2'
            · exact (hfix h1).elim
            · rw [← (sigma2_free_involution (frobE2Prod F PQ)).2, ← h2']
          Sum.inr (⟨PQ.1, congrArg Prod.fst htw⟩, ⟨PQ.2, congrArg Prod.snd htw⟩)
      invFun := fun s =>
        match s with
        | Sum.inl (⟨P, hP⟩, ⟨Q, hQ⟩) =>
          let o := Quotient.mk (S2OrbitSetoid Fbar) (P, Q)
          have ho : S2FrobAct F o = o := by
            apply Quotient.sound
            change (S2OrbitSetoid Fbar).r _ _
            rw [eqvGen_sigma2_iff]
            exact Or.inl (Prod.ext hP hQ)
          (⟨o, ho⟩, decide ((P, Q) = sigma2 Fbar (Quotient.out o)))
        | Sum.inr (⟨P, hP⟩, ⟨Q, hQ⟩) =>
          let o := Quotient.mk (S2OrbitSetoid Fbar) (P, Q)
          have ho : S2FrobAct F o = o := by
            apply Quotient.sound
            change (S2OrbitSetoid Fbar).r _ _
            rw [eqvGen_sigma2_iff]
            exact Or.inr (by
              have h : frobE2Prod F (P, Q) = sigma2 Fbar (P, Q) := Prod.ext hP hQ
              rw [h, (sigma2_free_involution (P, Q)).2])
          (⟨o, ho⟩, decide ((P, Q) = sigma2 Fbar (Quotient.out o)))
      left_inv := fun ⟨⟨o, ho⟩, b⟩ => by
        dsimp only
        set PQ := if b then sigma2 Fbar (Quotient.out o) else Quotient.out o
        have hmk : Quotient.mk (S2OrbitSetoid Fbar) PQ = o := by
          dsimp only [PQ]; cases b
          · exact Quotient.out_eq o
          · exact (Quotient.sound ((eqvGen_sigma2_iff _ _).mpr (Or.inr rfl))).symm.trans (Quotient.out_eq o)
        have hb : decide (PQ = sigma2 Fbar (Quotient.out o)) = b := by
          cases b
          · simp [PQ]; exact (sigma2_free_involution (Quotient.out o)).1.symm
          · simp [PQ]
        have hdec : decide (PQ = sigma2 Fbar (Quotient.out (Quotient.mk (S2OrbitSetoid Fbar) PQ))) = b := by
          rw [← hb, decide_eq_decide, hmk]
        by_cases hfix : frobE2Prod F PQ = PQ
        · rw [dif_pos hfix]
          dsimp only
          exact Prod.ext (Subtype.ext hmk) hdec
        · rw [dif_neg hfix]
          dsimp only
          exact Prod.ext (Subtype.ext hmk) hdec
      right_inv := fun s => by
        rcases s with ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩ | ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩
        · dsimp only
          set o := Quotient.mk (S2OrbitSetoid Fbar) (P, Q)
          have hrel := Quotient.exact (Quotient.out_eq o)
          have hPQ : (if decide ((P, Q) = sigma2 Fbar (Quotient.out o))
              then sigma2 Fbar (Quotient.out o) else Quotient.out o) = (P, Q) := by
            rcases (eqvGen_sigma2_iff (Quotient.out o) (P, Q)).mp hrel with h1 | h2'
            · have hne : (P, Q) ≠ sigma2 Fbar (Quotient.out o) := by
                rw [← h1]; exact (sigma2_free_involution _).1.symm
              rw [decide_eq_false hne, if_neg (by decide), h1]
            · rw [decide_eq_true h2', if_pos rfl, ← h2']
          have hfix : frobE2Prod F (if decide ((P, Q) = sigma2 Fbar (Quotient.out o))
              then sigma2 Fbar (Quotient.out o) else Quotient.out o) =
              (if decide ((P, Q) = sigma2 Fbar (Quotient.out o))
              then sigma2 Fbar (Quotient.out o) else Quotient.out o) := by
            rw [hPQ]; exact Prod.ext hP hQ
          rw [dif_pos hfix]
          exact congrArg Sum.inl (Prod.ext (Subtype.ext (congrArg Prod.fst hPQ))
            (Subtype.ext (congrArg Prod.snd hPQ)))
        · dsimp only
          set o := Quotient.mk (S2OrbitSetoid Fbar) (P, Q)
          have hrel := Quotient.exact (Quotient.out_eq o)
          have hPQ : (if decide ((P, Q) = sigma2 Fbar (Quotient.out o))
              then sigma2 Fbar (Quotient.out o) else Quotient.out o) = (P, Q) := by
            rcases (eqvGen_sigma2_iff (Quotient.out o) (P, Q)).mp hrel with h1 | h2'
            · have hne : (P, Q) ≠ sigma2 Fbar (Quotient.out o) := by
                rw [← h1]; exact (sigma2_free_involution _).1.symm
              rw [decide_eq_false hne, if_neg (by decide), h1]
            · rw [decide_eq_true h2', if_pos rfl, ← h2']
          have hnofix : frobE2Prod F (if decide ((P, Q) = sigma2 Fbar (Quotient.out o))
              then sigma2 Fbar (Quotient.out o) else Quotient.out o) ≠
              (if decide ((P, Q) = sigma2 Fbar (Quotient.out o))
              then sigma2 Fbar (Quotient.out o) else Quotient.out o) := by
            rw [hPQ]
            have htw : frobE2Prod F (P, Q) = sigma2 Fbar (P, Q) := Prod.ext hP hQ
            rw [htw]; exact (sigma2_free_involution (P, Q)).1
          rw [dif_neg hnofix]
          exact congrArg Sum.inr (Prod.ext (Subtype.ext (congrArg Prod.fst hPQ))
            (Subtype.ext (congrArg Prod.snd hPQ))) }
  have h2card : Nat.card (S2FrobPts F) * 2 =
      Nat.card (E2K F).Point * Nat.card (E2K F).Point + Nat.card (E2K F).Point * Nat.card TwQ := by
    have h := Nat.card_congr horbit_equiv
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      Nat.card_sum, Nat.card_prod, Nat.card_prod,
      Nat.card_congr hTwP_equiv, Nat.card_congr hFix_equiv] at h
    exact h
  have hmul2 : Nat.card (S2FrobPts F) * 2 = ((q + 1) * Nat.card (E2K F).Point) * 2 := by
    calc Nat.card (S2FrobPts F) * 2
        = Nat.card (E2K F).Point * (Nat.card (E2K F).Point + Nat.card TwQ) := by
            rw [h2card, ← mul_add]
      _ = Nat.card (E2K F).Point * (2 * (q + 1)) := by rw [hQ_sum]
      _ = ((q + 1) * Nat.card (E2K F).Point) * 2 := by ring
  exact Nat.eq_of_mul_eq_mul_right (by decide) hmul2

/-! ## Section 5: Bielliptic Geometry in Char 2 (Smoothness, Quotient, Twisted Orbits) -/

private lemma E3K_isElliptic {K : Type} [Field K] (h2 : (2 : K) = 0) : (E3K K).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  have hΔ : (E3K K).Δ = -27 := by
    simp [E3K, E3, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.Affine.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine]
  rw [hΔ]
  have h1 : (-27 : K) = 1 := by linear_combination -14 * h2
  rw [h1]
  exact one_ne_zero

private lemma E3'K_isElliptic {K : Type} [Field K] (h2 : (2 : K) = 0) : (E3'K K).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  have hΔ : (E3'K K).Δ = -675 := by
    simp [E3'K, E3', WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.Affine.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine]
    norm_num
  rw [hΔ]
  have h1 : (-675 : K) = 1 := by linear_combination -338 * h2
  rw [h1]
  exact one_ne_zero

private lemma T3_ne_zero (K : Type) [Field K] : T3 K ≠ 0 :=
  fun h => WeierstrassCurve.Affine.Point.some_ne_zero _ h

private lemma T3_order3 (K : Type) [Field K] : T3 K + T3 K + T3 K = 0 := by
  have h : 3 • T3 K = 0 := (T3Tors K).2
  rwa [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul] at h

private lemma alpha3_cube {K : Type} [Field K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0)
    (Q : (E3K K).Point) :
    alpha3 K ω hω (alpha3 K ω hω (alpha3 K ω hω Q)) = Q := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  rcases Q with _ | ⟨x, y, hQ⟩
  · rfl
  · dsimp [alpha3]
    congr 1
    calc ω * (ω * (ω * x)) = ω ^ 3 * x := by ring
      _ = x := by rw [hω3, one_mul]

private lemma sigma3_free_order3 {K : Type} [Field K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0)
    (PQ : (E3K K).Point × (E3K K).Point) :
    sigma3 K ω hω PQ ≠ PQ ∧
      sigma3 K ω hω (sigma3 K ω hω (sigma3 K ω hω PQ)) = PQ := by
  refine ⟨?_, ?_⟩
  · intro heq
    have h1 : PQ.1 + T3 K = PQ.1 := congrArg Prod.fst heq
    have h0 : T3 K = 0 := by
      have := congrArg (· - PQ.1) h1
      simpa [add_sub_cancel_left] using this
    exact T3_ne_zero K h0
  · ext
    · dsimp [sigma3]
      calc PQ.1 + T3 K + T3 K + T3 K = PQ.1 + (T3 K + T3 K + T3 K) := by abel
        _ = PQ.1 := by rw [T3_order3, add_zero]
    · dsimp [sigma3]
      exact alpha3_cube ω hω PQ.2

private lemma eqvGen_sigma3_iff {K : Type} [Field K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0)
    (p q : (E3K K).Point × (E3K K).Point) :
    (S3OrbitSetoid K ω hω).r p q ↔
      p = q ∨ q = sigma3 K ω hω p ∨ q = sigma3 K ω hω (sigma3 K ω hω p) := by
  let σ := sigma3 K ω hω
  have hσ3 : ∀ a, σ (σ (σ a)) = a := fun a => (sigma3_free_order3 ω hω a).2
  constructor
  · intro h
    induction h with
    | rel a b hab => exact Or.inr (Or.inl hab)
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (hσ3 a).symm)
      · exact Or.inr (Or.inl (hσ3 a).symm)
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | rfl | rfl
      · exact ih2
      · rcases ih2 with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (hσ3 a).symm
      · rcases ih2 with rfl | rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (hσ3 a).symm
        · exact Or.inr (Or.inl (hσ3 (sigma3 K ω hω a)))
  · rintro (rfl | rfl | rfl)
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ rfl
    · exact Relation.EqvGen.trans _ (σ p) _ (Relation.EqvGen.rel _ _ rfl) (Relation.EqvGen.rel _ _ rfl)

private lemma E3K_eq_iff {K : Type} [Field K] (x y : K) :
    (E3K K).Equation x y ↔ y ^ 2 + y = x ^ 3 := by
  simp [E3K, E3, WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.baseChange,
    WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine]

private lemma E3'K_eq_iff {K : Type} [Field K] (a b : K) :
    (E3'K K).Equation a b ↔ b ^ 2 + b = a ^ 3 + 1 := by
  simp [E3'K, E3', WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.baseChange,
    WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine]

private lemma E3K_add_T3 {K : Type} [Field K] (h2 : (2 : K) = 0) {x y : K}
    (h : (E3K K).Nonsingular x y) (hx : x ≠ 0) :
    ∃ h' : (E3K K).Nonsingular (y / x ^ 2) (y / x ^ 3),
      WeierstrassCurve.Affine.Point.some x y h + T3 K =
        WeierstrassCurve.Affine.Point.some (y / x ^ 2) (y / x ^ 3) h' := by
  have heq : y ^ 2 + y = x ^ 3 := (E3K_eq_iff x y).mp h.1
  have hns0 : (E3K K).Nonsingular 0 0 := by
    refine ⟨?_, Or.inr ?_⟩
    · simp [E3K, E3, WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.baseChange,
        WeierstrassCurve.baseChange, WeierstrassCurve.map]
    · simp [E3K, E3, WeierstrassCurve.Affine.polynomialY, WeierstrassCurve.Affine.baseChange,
        WeierstrassCurve.baseChange, WeierstrassCurve.map, Polynomial.evalEval_C]
  have hT3 : T3 K = WeierstrassCurve.Affine.Point.some 0 0 hns0 := rfl
  have hne : ¬ (x = 0 ∧ y = (E3K K).negY 0 0) := fun hc => hx hc.1
  have hadd := WeierstrassCurve.Affine.Point.add_some (W := E3K K) hne (h₁ := h) (h₂ := hns0)
  have hslope : (E3K K).slope x 0 y 0 = y / x := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]; simp
  have haddX : (E3K K).addX x 0 ((E3K K).slope x 0 y 0) = y / x ^ 2 := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addX, E3K, E3, WeierstrassCurve.Affine.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine,
      map_zero, zero_mul, sub_zero, add_zero]
    field_simp [hx]
    linear_combination heq - y * h2
  have haddY : (E3K K).addY x 0 y ((E3K K).slope x 0 y 0) = y / x ^ 3 := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, haddX, hslope]
    simp only [E3K, E3, WeierstrassCurve.Affine.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine,
      map_zero, map_one, zero_mul, sub_zero]
    field_simp [hx]
    linear_combination -heq - x ^ 3 * h2
  have hns' : (E3K K).Nonsingular (y / x ^ 2) (y / x ^ 3) := by
    rw [← haddX, ← haddY]
    exact WeierstrassCurve.Affine.nonsingular_add h hns0 hne
  refine ⟨hns', ?_⟩
  rw [hT3, hadd]
  congr 1

private lemma T3_neg_eq {K : Type} [Field K] (h2 : (2 : K) = 0) :
    ∃ h01 : (E3K K).Nonsingular 0 1, -T3 K = WeierstrassCurve.Affine.Point.some 0 1 h01 := by
  have hns0 : (E3K K).Nonsingular 0 0 := by
    refine ⟨?_, Or.inr ?_⟩
    · simp [E3K, E3, WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.baseChange,
        WeierstrassCurve.baseChange, WeierstrassCurve.map]
    · simp [E3K, E3, WeierstrassCurve.Affine.polynomialY, WeierstrassCurve.Affine.baseChange,
        WeierstrassCurve.baseChange, WeierstrassCurve.map, Polynomial.evalEval_C]
  have hT3 : T3 K = WeierstrassCurve.Affine.Point.some 0 0 hns0 := rfl
  have hnegY : (E3K K).negY 0 0 = 1 := by
    simp only [WeierstrassCurve.Affine.negY, E3K, E3, WeierstrassCurve.Affine.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine,
      map_zero, map_one, zero_mul, sub_zero, neg_zero]
    linear_combination -h2
  have hns1 : (E3K K).Nonsingular 0 1 := by
    rw [← hnegY]; exact (WeierstrassCurve.Affine.nonsingular_neg (W' := E3K K) 0 0).mpr hns0
  refine ⟨hns1, ?_⟩
  rw [hT3, WeierstrassCurve.Affine.Point.neg_some]
  congr 1

private lemma E3K_x_ne_zero_of_ne_T3 {K : Type} [Field K] (h2 : (2 : K) = 0) {x y : K}
    (h : (E3K K).Nonsingular x y)
    (hne1 : WeierstrassCurve.Affine.Point.some x y h ≠ T3 K)
    (hne2 : WeierstrassCurve.Affine.Point.some x y h ≠ 2 • T3 K) :
    x ≠ 0 ∧ y ≠ 0 := by
  have heq : y ^ 2 + y = x ^ 3 := (E3K_eq_iff x y).mp h.1
  have h2T : 2 • T3 K = -T3 K := by
    have h0 := T3_order3 K
    rw [two_nsmul]
    exact eq_neg_of_add_eq_zero_left h0
  obtain ⟨_, hnegT⟩ := T3_neg_eq h2
  have hx0 : x ≠ 0 := by
    intro hx
    rw [hx] at heq
    have hfac : y * (y + 1) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hfac with hy0 | hy1
    · apply hne1; subst hx hy0; rfl
    · have hy1' : y = 1 := by linear_combination hy1 - h2
      apply hne2; rw [h2T, hnegT]; subst hx hy1'; rfl
  have hy0 : y ≠ 0 := fun hy => hx0 (eq_zero_of_pow_eq_zero (by rw [← heq, hy]; ring))
  exact ⟨hx0, hy0⟩

private lemma V3_r1_mul_r2 {K : Type} [Field K] {ω x x1 x2 : K}
    (hω : ω ^ 2 + ω + 1 = 0) (hpair : x * x1 + x1 * x2 + x2 * x = 0) :
    (x + ω * x1 + ω ^ 2 * x2) * (x + ω ^ 2 * x1 + ω * x2) = (x + x1 + x2) ^ 2 := by
  linear_combination
    (-x2 ^ 2 + x1 * x2 - x1 ^ 2 + ω * x2 ^ 2 - ω * x1 * x2 + ω * x1 ^ 2 +
     ω ^ 2 * x1 * x2 + x * x2 + x * x1) * hω - 3 * hpair

private lemma V3_exists_rr {K : Type} [Field K] [IsAlgClosed K]
    (h2 : (2 : K) = 0) (ω a b v z1 z2 u : K)
    (hω : ω ^ 2 + ω + 1 = 0)
    (hab : b ^ 2 + b = a ^ 3 + 1)
    (hz1 : z1 ^ 3 = (b ^ 2 + ω ^ 2) * (v ^ 2 + v))
    (hz2 : z2 ^ 3 = (b ^ 2 + ω) ^ 2 * (v ^ 2 + v))
    (hz3 : (b ^ 2 + ω) * z1 = a ^ 2 * z2)
    (hz4 : (b ^ 2 + ω ^ 2) * z2 = a ^ 4 * z1)
    (hu : u ^ 3 = v ^ 2 + v) :
    ∃ rr : K × K, rr.1 ^ 3 = b ^ 2 + ω ^ 2 ∧ rr.2 ^ 3 = b ^ 2 + ω ∧ rr.1 * rr.2 = a ^ 2 ∧
      rr.1 * u = z1 ∧ rr.2 ^ 2 * u = z2 := by
  let c1 := b ^ 2 + ω ^ 2
  let c2 := b ^ 2 + ω
  have hc_sum : c1 + c2 = 1 := by dsimp [c1, c2]; linear_combination hω + (b ^ 2 - 1) * h2
  have hc_prod : c1 * c2 = a ^ 6 := by
    dsimp [c1, c2]
    linear_combination (b ^ 2 + b + a ^ 3 - 1) * hab + b ^ 2 * hω + (ω - 1) * hω + (b - b ^ 3) * h2
  by_cases hu0 : u = 0
  · have hv0 : v ^ 2 + v = 0 := by rw [← hu, hu0]; ring
    have hz10 : z1 = 0 := eq_zero_of_pow_eq_zero (by rw [hz1, hv0, mul_zero])
    have hz20 : z2 = 0 := eq_zero_of_pow_eq_zero (by rw [hz2, hv0, mul_zero])
    by_cases hc1z : c1 = 0
    · have hc2o : c2 = 1 := by linear_combination hc_sum - hc1z
      have ha0 : a = 0 := eq_zero_of_pow_eq_zero (by rw [← hc_prod, hc1z, zero_mul])
      exact ⟨(0, 1), by simp [c1, hc1z], by simp [c2, hc2o], by simp [ha0],
        by simp [hu0, hz10], by simp [hu0, hz20]⟩
    · obtain ⟨r1, hr1⟩ := exists_cbrt_algClosed c1
      have hr1ne : r1 ≠ 0 := fun h0 => hc1z (by rw [← hr1, h0]; ring)
      refine ⟨(r1, a ^ 2 / r1), hr1, ?_, by field_simp [hr1ne], by simp [hu0, hz10], by simp [hu0, hz20]⟩
      have hnum : (a ^ 2) ^ 3 = c2 * r1 ^ 3 := by
        rw [hr1]; linear_combination -hc_prod
      change (a ^ 2 / r1) ^ 3 = c2
      field_simp [hr1ne]
      linear_combination hnum
  · let r1 := z1 / u
    let r2 := (a ^ 2 * z1 ^ 2 + z2 ^ 2) / u ^ 2
    have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu0
    have hr1_3 : r1 ^ 3 = c1 := by dsimp [r1, c1]; field_simp [hu0]; rw [hz1, hu]; ring
    have hr2_sq : r2 ^ 2 = z2 / u := by
      dsimp [r2]
      have hnum : (a ^ 2 * z1 ^ 2 + z2 ^ 2) ^ 2 = z2 * u ^ 3 := by
        have hexp : (a ^ 2 * z1 ^ 2 + z2 ^ 2) ^ 2 = a ^ 4 * z1 ^ 4 + z2 ^ 4 := by
          linear_combination (a ^ 2 * z1 ^ 2 * z2 ^ 2) * h2
        rw [hexp]
        calc a ^ 4 * z1 ^ 4 + z2 ^ 4
            = (a ^ 4 * z1) * z1 ^ 3 + z2 * z2 ^ 3 := by ring
          _ = (c1 * z2) * (c1 * (v ^ 2 + v)) + z2 * (c2 ^ 2 * (v ^ 2 + v)) := by rw [← hz4, hz1, hz2]
          _ = (c1 ^ 2 + c2 ^ 2) * (v ^ 2 + v) * z2 := by ring
          _ = (c1 + c2) ^ 2 * (v ^ 2 + v) * z2 := by linear_combination -c1 * c2 * (v ^ 2 + v) * z2 * h2
          _ = z2 * u ^ 3 := by rw [hc_sum, hu]; ring
      calc ((a ^ 2 * z1 ^ 2 + z2 ^ 2) / u ^ 2) ^ 2 = (a ^ 2 * z1 ^ 2 + z2 ^ 2) ^ 2 / u ^ 4 := by ring
        _ = (z2 * u ^ 3) / u ^ 4 := by rw [hnum]
        _ = z2 / u := by field_simp [hu0]
    have hr12 : r1 * r2 = a ^ 2 := by
      dsimp [r1, r2]
      have hnum : z1 * (a ^ 2 * z1 ^ 2 + z2 ^ 2) = a ^ 2 * u ^ 3 := by
        calc z1 * (a ^ 2 * z1 ^ 2 + z2 ^ 2)
            = a ^ 2 * z1 ^ 3 + z1 * z2 ^ 2 := by ring
          _ = a ^ 2 * (c1 * (v ^ 2 + v)) + z1 * z2 ^ 2 := by rw [hz1]
          _ = a ^ 2 * c1 * u ^ 3 + z1 * z2 ^ 2 := by rw [hu]; ring
          _ = a ^ 2 * (c1 + c2) * u ^ 3 := by
              have hz1z2_2 : z1 * z2 ^ 2 = a ^ 2 * c2 * u ^ 3 := by
                by_cases hc2z : c2 = 0
                · have ha0 : a = 0 := eq_zero_of_pow_eq_zero (by rw [← hc_prod, hc2z, mul_zero])
                  have hz20 : z2 = 0 := eq_zero_of_pow_eq_zero (by rw [hz2]; change c2 ^ 2 * _ = 0; rw [hc2z]; ring)
                  simp [ha0, hz20]
                · have hmul : c2 * (z1 * z2 ^ 2) = c2 * (a ^ 2 * c2 * u ^ 3) := by
                    calc c2 * (z1 * z2 ^ 2) = (c2 * z1) * z2 ^ 2 := by ring
                      _ = (a ^ 2 * z2) * z2 ^ 2 := by rw [hz3]
                      _ = a ^ 2 * z2 ^ 3 := by ring
                      _ = a ^ 2 * (c2 ^ 2 * (v ^ 2 + v)) := by rw [hz2]
                      _ = c2 * (a ^ 2 * c2 * u ^ 3) := by rw [hu]; ring
                  exact mul_left_cancel₀ hc2z hmul
              rw [hz1z2_2]; ring
          _ = a ^ 2 * u ^ 3 := by rw [hc_sum, mul_one]
      calc (z1 / u) * ((a ^ 2 * z1 ^ 2 + z2 ^ 2) / u ^ 2) =
            (z1 * (a ^ 2 * z1 ^ 2 + z2 ^ 2)) / u ^ 3 := by ring
        _ = (a ^ 2 * u ^ 3) / u ^ 3 := by rw [hnum]
        _ = a ^ 2 := mul_div_cancel_right₀ (a ^ 2) hu3
    have hr2_3 : r2 ^ 3 = c2 := by
      calc r2 ^ 3 = r2 ^ 2 * r2 := by ring
        _ = (z2 / u) * ((a ^ 2 * z1 ^ 2 + z2 ^ 2) / u ^ 2) := by rw [hr2_sq]
        _ = (a ^ 2 * z1 ^ 2 * z2 + z2 ^ 3) / u ^ 3 := by field_simp [hu0]
        _ = (a ^ 2 * z1 ^ 2 * z2 + c2 ^ 2 * u ^ 3) / u ^ 3 := by rw [hz2, hu]
        _ = (c1 * c2 * u ^ 3 + c2 ^ 2 * u ^ 3) / u ^ 3 := by
            have hterm : a ^ 2 * z1 ^ 2 * z2 = c1 * c2 * u ^ 3 := by
              by_cases hc1z : c1 = 0
              · have ha0 : a = 0 := eq_zero_of_pow_eq_zero (by rw [← hc_prod, hc1z, zero_mul])
                simp [ha0, hc1z]
              · have hmul : c1 * (a ^ 2 * z1 ^ 2 * z2) = c1 * (c1 * c2 * u ^ 3) := by
                  calc c1 * (a ^ 2 * z1 ^ 2 * z2) = a ^ 2 * z1 ^ 2 * (c1 * z2) := by ring
                    _ = a ^ 2 * z1 ^ 2 * (a ^ 4 * z1) := by rw [hz4]
                    _ = a ^ 6 * z1 ^ 3 := by ring
                    _ = (c1 * c2) * (c1 * u ^ 3) := by rw [hc_prod, hz1, hu]
                    _ = c1 * (c1 * c2 * u ^ 3) := by ring
                exact mul_left_cancel₀ hc1z hmul
            rw [hterm]
        _ = (c2 * u ^ 3) / u ^ 3 := by
            congr 1; linear_combination c2 * u ^ 3 * hc_sum
        _ = c2 := mul_div_cancel_right₀ c2 hu3
    exact ⟨(r1, r2), hr1_3, hr2_3, hr12, div_mul_cancel₀ z1 hu0,
      by rw [hr2_sq, div_mul_cancel₀ z2 hu0]⟩

private lemma V3_bwd_Peq {K : Type} [Field K] (h2 : (2 : K) = 0) (ω a b r1 r2 : K)
    (hω : ω ^ 2 + ω + 1 = 0)
    (hab : b ^ 2 + b = a ^ 3 + 1)
    (hr1 : r1 ^ 3 = b ^ 2 + ω ^ 2)
    (hr2 : r2 ^ 3 = b ^ 2 + ω)
    (hr12 : r1 * r2 = a ^ 2) :
    let px := a + r1 + r2
    let py := b + 1 + px⁻¹ ^ 3
    (px ^ 3 + a * px ^ 2 + 1 = 0) ∧ px ≠ 0 ∧ (E3K K).Equation px py := by
  intro px py
  have hc_sum : (b ^ 2 + ω ^ 2) + (b ^ 2 + ω) = 1 := by linear_combination hω + (b ^ 2 - 1) * h2
  have hpx_cub : px ^ 3 + a * px ^ 2 + 1 = 0 := by
    dsimp [px]
    have hexp : (a + r1 + r2) ^ 3 + a * (a + r1 + r2) ^ 2 + 1 =
        r1 ^ 3 + r2 ^ 3 + 1 + (r1 + r2) * (r1 * r2 + a ^ 2) := by
      linear_combination
        (r1 * r2 ^ 2 + r1 ^ 2 * r2 + 2 * a * r2 ^ 2 + 4 * a * r1 * r2 + 2 * a * r1 ^ 2 +
         2 * a ^ 2 * r2 + 2 * a ^ 2 * r1 + a ^ 3) * h2
    rw [hexp, hr1, hr2, hr12]
    linear_combination hc_sum + (1 + (r1 + r2) * a ^ 2) * h2
  have hpx0 : px ≠ 0 := fun h0 => by rw [h0] at hpx_cub; simp at hpx_cub
  have ha_eq_px : a = px + px⁻¹ ^ 2 := by
    have hmul : a * px ^ 2 = px ^ 3 + 1 := by linear_combination hpx_cub - (px ^ 3 + 1) * h2
    calc a = (a * px ^ 2) / px ^ 2 := by field_simp [hpx0]
      _ = (px ^ 3 + 1) / px ^ 2 := by rw [hmul]
      _ = px + px⁻¹ ^ 2 := by field_simp [hpx0]
  have hPeq : (E3K K).Equation px py := by
    rw [E3K_eq_iff]
    dsimp [py]
    have hpy2 : (b + 1 + px⁻¹ ^ 3) ^ 2 + (b + 1 + px⁻¹ ^ 3) =
        (b ^ 2 + b) + px⁻¹ ^ 6 + px⁻¹ ^ 3 := by
      linear_combination (b + b * px⁻¹ ^ 3 + px⁻¹ ^ 3 + 1) * h2
    have ha3 : ∀ t : K, t ≠ 0 → (t + t⁻¹ ^ 2) ^ 3 + 1 = t ^ 3 + t⁻¹ ^ 6 + t⁻¹ ^ 3 := by
      intro t ht
      have hnum : (t ^ 3 + 1) ^ 3 + t ^ 6 = t ^ 9 + 1 + t ^ 3 := by
        linear_combination (2 * t ^ 6 + t ^ 3) * h2
      calc (t + t⁻¹ ^ 2) ^ 3 + 1 = ((t ^ 3 + 1) ^ 3 + t ^ 6) / t ^ 6 := by field_simp [ht]
        _ = (t ^ 9 + 1 + t ^ 3) / t ^ 6 := by rw [hnum]
        _ = t ^ 3 + t⁻¹ ^ 6 + t⁻¹ ^ 3 := by field_simp [ht]
    rw [hpy2, hab, ha_eq_px, ha3 px hpx0]
    linear_combination (px⁻¹ ^ 6 + px⁻¹ ^ 3) * h2
  exact ⟨hpx_cub, hpx0, hPeq⟩

private lemma V3_bwd_orbit_ok {K : Type} [Field K] [(E3K K).IsElliptic] (h2 : (2 : K) = 0) (ω : K)
    (hω : ω ^ 2 + ω + 1 = 0) {px py u v : K}
    (hpx0 : px ≠ 0) (hPeq : (E3K K).Equation px py) (hQeq : (E3K K).Equation u v) :
    ∀ PQ', Quotient.mk (S3OrbitSetoid K ω hω) PQ' =
        Quotient.mk (S3OrbitSetoid K ω hω)
          (WeierstrassCurve.Affine.Point.mk hPeq, WeierstrassCurve.Affine.Point.mk hQeq) →
      PQ'.1 ≠ 0 ∧ PQ'.1 ≠ T3 K ∧ PQ'.1 ≠ 2 • T3 K ∧ PQ'.2 ≠ 0 := by
  let P : (E3K K).Point := WeierstrassCurve.Affine.Point.mk hPeq
  let Q : (E3K K).Point := WeierstrassCurve.Affine.Point.mk hQeq
  intro PQ' hmk
  have hrel := Quotient.exact hmk
  have hP0 : P ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  have hPT : P ≠ T3 K := fun h => hpx0 (by injection h)
  have hP2T : P ≠ 2 • T3 K := by
    intro h
    have h2T : 2 • T3 K = -T3 K := by
      rw [two_nsmul]; exact eq_neg_of_add_eq_zero_left (T3_order3 K)
    obtain ⟨_, hnegT⟩ := T3_neg_eq h2
    rw [h2T, hnegT] at h
    exact hpx0 (by injection h)
  have hQ0 : Q ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  have haff_step : ∀ R : (E3K K).Point × (E3K K).Point,
      (R.1 ≠ 0 ∧ R.1 ≠ T3 K ∧ R.1 ≠ 2 • T3 K ∧ R.2 ≠ 0) →
      (sigma3 K ω hω R).1 ≠ 0 ∧ (sigma3 K ω hω R).1 ≠ T3 K ∧
        (sigma3 K ω hω R).1 ≠ 2 • T3 K ∧ (sigma3 K ω hω R).2 ≠ 0 := by
    rintro ⟨R1, R2⟩ ⟨h0, h1, h2', hq⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq; dsimp [sigma3] at heq; apply h2'
      rw [two_nsmul]
      calc R1 = R1 + (T3 K + T3 K + T3 K) := by rw [T3_order3, add_zero]
        _ = (R1 + T3 K) + T3 K + T3 K := by abel
        _ = 0 + T3 K + T3 K := by rw [heq]
        _ = T3 K + T3 K := by abel
    · intro heq; apply h0
      have := congrArg (· - T3 K) heq
      simpa [sigma3] using this
    · intro heq; apply h1
      have := congrArg (· - T3 K) heq
      simpa [sigma3, two_nsmul] using this
    · rcases R2 with _ | ⟨ux, vy, hR2⟩
      · exact (hq rfl).elim
      · exact WeierstrassCurve.Affine.Point.some_ne_zero _
  have hPQ_all : P ≠ 0 ∧ P ≠ T3 K ∧ P ≠ 2 • T3 K ∧ Q ≠ 0 := ⟨hP0, hPT, hP2T, hQ0⟩
  rcases (eqvGen_sigma3_iff ω hω PQ' (P, Q)).mp hrel with rfl | h1 | h2'
  · exact hPQ_all
  · have hPQ' : PQ' = sigma3 K ω hω (sigma3 K ω hω (P, Q)) := by
      rw [← (sigma3_free_order3 ω hω PQ').2, ← h1]
    rw [hPQ']
    exact haff_step _ (haff_step _ hPQ_all)
  · have hPQ' : PQ' = sigma3 K ω hω (P, Q) := by
      rw [← (sigma3_free_order3 ω hω PQ').2, ← h2']
    rw [hPQ']
    exact haff_step _ hPQ_all

private def toV3Raw_fn {K : Type} [Field K] (ω : K) (PQ : (E3K K).Point × (E3K K).Point) :
    Fin 6 → K :=
  match PQ.1, PQ.2 with
  | .some x y _, .some u v _ =>
    let x1 := y / x ^ 2
    let x2 := x / y
    let a := x + x⁻¹ ^ 2
    let b := y + 1 + x⁻¹ ^ 3
    let r1 := x + ω * x1 + ω ^ 2 * x2
    let r2 := x + ω ^ 2 * x1 + ω * x2
    ![ω, a, b, v, r1 * u, r2 ^ 2 * u]
  | _, _ => 0

private lemma V3_toV3Raw_inv {K : Type} [Field K]
    (h2 : (2 : K) = 0) (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    ∀ PQ : (E3K K).Point × (E3K K).Point,
      PQ.1 ≠ 0 → PQ.1 ≠ T3 K → PQ.1 ≠ 2 • T3 K → PQ.2 ≠ 0 →
      toV3Raw_fn ω (sigma3 K ω hω PQ) = toV3Raw_fn ω PQ ∧
        (InV I_S3 (toV3Raw_fn ω PQ) ∧ toV3Raw_fn ω PQ 0 = ω) := by
  have : (E3K K).IsElliptic := E3K_isElliptic h2
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  let toV3Raw := toV3Raw_fn ω
  show ∀ PQ : (E3K K).Point × (E3K K).Point,
    PQ.1 ≠ 0 → PQ.1 ≠ T3 K → PQ.1 ≠ 2 • T3 K → PQ.2 ≠ 0 →
    toV3Raw (sigma3 K ω hω PQ) = toV3Raw PQ ∧ (InV I_S3 (toV3Raw PQ) ∧ toV3Raw PQ 0 = ω)
  exact by
    rintro ⟨P, Q⟩ hP0 hPT hP2T hQ0
    rcases P with _ | ⟨x, y, hP⟩
    · exact (hP0 rfl).elim
    rcases Q with _ | ⟨u, v, hQ⟩
    · exact (hQ0 rfl).elim
    have ⟨hx0, hy0⟩ := E3K_x_ne_zero_of_ne_T3 h2 hP hPT hP2T
    have hPeq : y ^ 2 + y = x ^ 3 := (E3K_eq_iff x y).mp hP.1
    have hQeq : v ^ 2 + v = u ^ 3 := (E3K_eq_iff u v).mp hQ.1
    have hy1ne : y + 1 ≠ 0 := fun h0 =>
      hx0 (eq_zero_of_pow_eq_zero (n := 3) (by linear_combination -hPeq + y * h0))
    obtain ⟨hP', hadd⟩ := E3K_add_T3 h2 hP hx0
    -- Fundamental identities for r1, r2, a, b on E_3^o
    let x1 := y / x ^ 2
    let x2 := x / y
    let a := x + x⁻¹ ^ 2
    let b := y + 1 + x⁻¹ ^ 3
    let r1 := x + ω * x1 + ω ^ 2 * x2
    let r2 := x + ω ^ 2 * x1 + ω * x2
    have ha_sum : a = x + x1 + x2 := by
      have hnum : (x ^ 3 + 1) * y = x ^ 3 * y + y ^ 2 + x ^ 3 := by
        linear_combination -hPeq + (y - x ^ 3) * h2
      calc a = ((x ^ 3 + 1) * y) / (x ^ 2 * y) := by dsimp [a]; field_simp [hx0, hy0]
        _ = (x ^ 3 * y + y ^ 2 + x ^ 3) / (x ^ 2 * y) := by rw [hnum]
        _ = x + x1 + x2 := by dsimp [x1, x2]; field_simp [hx0, hy0]
    have hpair_x : x * x1 + x1 * x2 + x2 * x = 0 := by
      have hnum : y ^ 2 + y + x ^ 3 = 0 := by linear_combination hPeq + x ^ 3 * h2
      calc x * x1 + x1 * x2 + x2 * x = (y ^ 2 + y + x ^ 3) / (x * y) := by
            dsimp [x1, x2]; field_simp [hx0, hy0]
        _ = 0 := by rw [hnum, zero_div]
    have hr12 : r1 * r2 = a ^ 2 := by
      rw [ha_sum]; exact V3_r1_mul_r2 hω hpair_x
    have hr1_cube : r1 ^ 3 = b ^ 2 + ω ^ 2 := by
      have hx3 : x ^ 3 = y ^ 2 + y := hPeq.symm
      have hsimp : (x ^ 3 * y + ω * y ^ 2 + ω ^ 2 * x ^ 3) ^ 3 =
          (((y + 1) * x ^ 3 + 1) ^ 2 + ω ^ 2 * x ^ 6) * y ^ 3 := by
        calc (x ^ 3 * y + ω * y ^ 2 + ω ^ 2 * x ^ 3) ^ 3
            = ((y ^ 2 + y) * y + ω * y ^ 2 + ω ^ 2 * (y ^ 2 + y)) ^ 3 := by rw [hx3]
          _ = (((y + 1) * (y ^ 2 + y) + 1) ^ 2 + ω ^ 2 * (y ^ 2 + y) ^ 2) * y ^ 3 := by
              linear_combination
                (-y ^ 3 + y ^ 3 * ω - y ^ 3 * ω ^ 3 + y ^ 3 * ω ^ 4 + 3 * y ^ 4 * ω ^ 4 - y ^ 5 -
                 3 * y ^ 5 * ω + 6 * y ^ 5 * ω ^ 2 + 3 * y ^ 5 * ω ^ 3 + 3 * y ^ 5 * ω ^ 4 - y ^ 6 +
                 2 * y ^ 6 * ω + 9 * y ^ 6 * ω ^ 2 + 2 * y ^ 6 * ω ^ 3 + y ^ 6 * ω ^ 4 + 5 * y ^ 7 +
                 3 * y ^ 7 * ω + 3 * y ^ 7 * ω ^ 2 + 3 * y ^ 8) * hω +
                (-y ^ 4 - 2 * y ^ 5 + 2 * y ^ 5 * ω - 2 * y ^ 6 + y ^ 6 * ω - 4 * y ^ 7 -
                 y ^ 7 * ω - 2 * y ^ 8) * h2
          _ = (((y + 1) * x ^ 3 + 1) ^ 2 + ω ^ 2 * x ^ 6) * y ^ 3 := by
              rw [← hx3]; ring
      calc r1 ^ 3 = (x ^ 3 * y + ω * y ^ 2 + ω ^ 2 * x ^ 3) ^ 3 / (x ^ 6 * y ^ 3) := by
            dsimp [r1, x1, x2]; field_simp [hx0, hy0]
        _ = ((((y + 1) * x ^ 3 + 1) ^ 2 + ω ^ 2 * x ^ 6) * y ^ 3) / (x ^ 6 * y ^ 3) := by rw [hsimp]
        _ = b ^ 2 + ω ^ 2 := by dsimp [b]; field_simp [hx0, hy0]
    have hr2_cube : r2 ^ 3 = b ^ 2 + ω := by
      have hx3 : x ^ 3 = y ^ 2 + y := hPeq.symm
      have hsum_num : (x ^ 3 * y + ω * y ^ 2 + ω ^ 2 * x ^ 3) ^ 3 +
          (x ^ 3 * y + ω ^ 2 * y ^ 2 + ω * x ^ 3) ^ 3 = x ^ 6 * y ^ 3 := by
        calc (x ^ 3 * y + ω * y ^ 2 + ω ^ 2 * x ^ 3) ^ 3 +
              (x ^ 3 * y + ω ^ 2 * y ^ 2 + ω * x ^ 3) ^ 3
            = ((y ^ 2 + y) * y + ω * y ^ 2 + ω ^ 2 * (y ^ 2 + y)) ^ 3 +
              ((y ^ 2 + y) * y + ω ^ 2 * y ^ 2 + ω * (y ^ 2 + y)) ^ 3 := by rw [hx3]
          _ = (y ^ 2 + y) ^ 2 * y ^ 3 := by
              linear_combination
                (-2 * y ^ 3 + 2 * y ^ 3 * ω - y ^ 3 * ω ^ 3 + y ^ 3 * ω ^ 4 + 3 * y ^ 4 * ω ^ 2 +
                 3 * y ^ 4 * ω ^ 4 + 3 * y ^ 5 + 9 * y ^ 5 * ω ^ 2 + 6 * y ^ 5 * ω ^ 3 +
                 3 * y ^ 5 * ω ^ 4 + 2 * y ^ 6 + 10 * y ^ 6 * ω + 12 * y ^ 6 * ω ^ 2 +
                 4 * y ^ 6 * ω ^ 3 + 2 * y ^ 6 * ω ^ 4 + 9 * y ^ 7 + 6 * y ^ 7 * ω +
                 6 * y ^ 7 * ω ^ 2 + 6 * y ^ 8) * hω +
                (y ^ 3 - 2 * y ^ 5 - y ^ 6 - 2 * y ^ 7 + y ^ 9) * h2
          _ = x ^ 6 * y ^ 3 := by rw [← hx3]; ring
      have hsum_cubes : r1 ^ 3 + r2 ^ 3 = 1 := by
        calc r1 ^ 3 + r2 ^ 3 =
              ((x ^ 3 * y + ω * y ^ 2 + ω ^ 2 * x ^ 3) ^ 3 +
               (x ^ 3 * y + ω ^ 2 * y ^ 2 + ω * x ^ 3) ^ 3) / (x ^ 6 * y ^ 3) := by
              dsimp [r1, r2, x1, x2]; field_simp [hx0, hy0]
          _ = (x ^ 6 * y ^ 3) / (x ^ 6 * y ^ 3) := by rw [hsum_num]
          _ = 1 := div_self (mul_ne_zero (pow_ne_zero 6 hx0) (pow_ne_zero 3 hy0))
      linear_combination hsum_cubes - hr1_cube - hω + (1 - b ^ 2) * h2
    have hab : b ^ 2 + b = a ^ 3 + 1 := by
      have hnum : ((y + 1) * x ^ 3 + 1) ^ 2 + ((y + 1) * x ^ 3 + 1) * x ^ 3 = (x ^ 3 + 1) ^ 3 + x ^ 6 := by
        linear_combination x ^ 6 * hPeq + (x ^ 3 * y - x ^ 6 + x ^ 6 * y) * h2
      calc b ^ 2 + b = (((y + 1) * x ^ 3 + 1) ^ 2 + ((y + 1) * x ^ 3 + 1) * x ^ 3) / x ^ 6 := by
            dsimp [b]; field_simp [hx0]
        _ = ((x ^ 3 + 1) ^ 3 + x ^ 6) / x ^ 6 := by rw [hnum]
        _ = a ^ 3 + 1 := by dsimp [a]; field_simp [hx0]
    constructor
    · change toV3Raw (WeierstrassCurve.Affine.Point.some x y hP + T3 K,
        alpha3 K ω hω (WeierstrassCurve.Affine.Point.some u v hQ)) = _
      rw [hadd]
      dsimp [alpha3, toV3Raw, toV3Raw_fn]
      have hstep_x1 : (y / x ^ 3) / (y / x ^ 2) ^ 2 = x / y := by field_simp [hx0, hy0]
      have hstep_x2 : (y / x ^ 2) / (y / x ^ 3) = x := by field_simp [hx0, hy0]
      funext i
      match i with
      | 0 => rfl
      | 1 =>
        dsimp
        have hnum : y ^ 3 + x ^ 6 = x ^ 3 * y ^ 2 + y ^ 2 := by
          linear_combination (-2 + y - x ^ 3) * hPeq + (y - x ^ 3 + x ^ 3 * y) * h2
        calc y / x ^ 2 + (y / x ^ 2)⁻¹ ^ 2 = (y ^ 3 + x ^ 6) / (x ^ 2 * y ^ 2) := by
              field_simp [hx0, hy0]
          _ = (x ^ 3 * y ^ 2 + y ^ 2) / (x ^ 2 * y ^ 2) := by rw [hnum]
          _ = x + x⁻¹ ^ 2 := by field_simp [hx0, hy0]
      | 2 =>
        dsimp
        have hnum : y ^ 4 + x ^ 3 * y ^ 3 + x ^ 9 = x ^ 3 * y ^ 4 + x ^ 3 * y ^ 3 + y ^ 3 := by
          linear_combination (2 - 2 * y + y ^ 2 + x ^ 3 * y - x ^ 3 * y ^ 2 - x ^ 6) * hPeq +
            (-y + x ^ 3 - x ^ 3 * y + x ^ 6 * y) * h2
        calc y / x ^ 3 + 1 + (y / x ^ 2)⁻¹ ^ 3 = (y ^ 4 + x ^ 3 * y ^ 3 + x ^ 9) / (x ^ 3 * y ^ 3) := by
              field_simp [hx0, hy0]
          _ = (x ^ 3 * y ^ 4 + x ^ 3 * y ^ 3 + y ^ 3) / (x ^ 3 * y ^ 3) := by rw [hnum]
          _ = y + 1 + x⁻¹ ^ 3 := by field_simp [hx0, hy0]
      | 3 => rfl
      | 4 =>
        dsimp
        rw [hstep_x1, hstep_x2]
        have : (y / x ^ 2 + ω * (x / y) + ω ^ 2 * x) * (ω * u) =
            (ω ^ 3 * x + ω * (y / x ^ 2) + ω ^ 2 * (x / y)) * u := by ring
        rw [this, hω3, one_mul]
      | 5 =>
        dsimp
        rw [hstep_x1, hstep_x2]
        have hlin : y / x ^ 2 + ω ^ 2 * (x / y) + ω * x =
            ω * (x + ω ^ 2 * (y / x ^ 2) + ω * (x / y)) := by
          linear_combination -(y / x ^ 2) * hω3
        rw [hlin]
        calc (ω * (x + ω ^ 2 * (y / x ^ 2) + ω * (x / y))) ^ 2 * (ω * u)
            = ω ^ 3 * (x + ω ^ 2 * (y / x ^ 2) + ω * (x / y)) ^ 2 * u := by ring
          _ = (x + ω ^ 2 * (y / x ^ 2) + ω * (x / y)) ^ 2 * u := by rw [hω3, one_mul]
    · refine ⟨?_, rfl⟩
      rw [inV_S3_iff]
      dsimp [toV3Raw, toV3Raw_fn]
      refine ⟨h2, hω, by linear_combination hab, ?_, ?_, ?_, ?_⟩
      · change (r1 * u) ^ 3 - (b ^ 2 + ω ^ 2) * (v ^ 2 + v) = 0
        rw [mul_pow, hr1_cube, hQeq]; ring
      · change (r2 ^ 2 * u) ^ 3 - (b ^ 2 + ω) ^ 2 * (v ^ 2 + v) = 0
        rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, hr2_cube, hQeq]; ring
      · change (b ^ 2 + ω) * (r1 * u) - a ^ 2 * (r2 ^ 2 * u) = 0
        rw [← hr2_cube, ← hr12]; ring
      · change (b ^ 2 + ω ^ 2) * (r2 ^ 2 * u) - a ^ 4 * (r1 * u) = 0
        rw [← hr1_cube, show a ^ 4 = (a ^ 2) ^ 2 by ring, ← hr12]; ring

private lemma V3_equiv_S3AffPts {K : Type} [Field K] [IsAlgClosed K]
    (h2 : (2 : K) = 0) (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    Nonempty ({ x : Fin 6 → K // InV I_S3 x ∧ x 0 = ω } ≃ S3AffPts K ω hω) := by
  have : (E3K K).IsElliptic := E3K_isElliptic h2
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  let toV3Raw := toV3Raw_fn ω
  have htoV3_inv : ∀ PQ : (E3K K).Point × (E3K K).Point,
      PQ.1 ≠ 0 → PQ.1 ≠ T3 K → PQ.1 ≠ 2 • T3 K → PQ.2 ≠ 0 →
      toV3Raw (sigma3 K ω hω PQ) = toV3Raw PQ ∧ (InV I_S3 (toV3Raw PQ) ∧ toV3Raw PQ 0 = ω) :=
    V3_toV3Raw_inv h2 ω hω
  -- Forward map on S3AffPts
  let fwd : S3AffPts K ω hω → { x : Fin 6 → K // InV I_S3 x ∧ x 0 = ω } := fun ⟨o, ho⟩ =>
    ⟨toV3Raw (Quotient.out o),
      let h := ho (Quotient.out o) (Quotient.out_eq o)
      (htoV3_inv (Quotient.out o) h.1 h.2.1 h.2.2.1 h.2.2.2).2⟩
  have hfwd_mk : ∀ (PQ : (E3K K).Point × (E3K K).Point) (h : _),
      (fwd ⟨Quotient.mk (S3OrbitSetoid K ω hω) PQ, h⟩).1 = toV3Raw PQ := by
    intro PQ h
    change toV3Raw (Quotient.out (Quotient.mk (S3OrbitSetoid K ω hω) PQ)) = toV3Raw PQ
    set PQ' := Quotient.out (Quotient.mk (S3OrbitSetoid K ω hω) PQ)
    have hmk' : Quotient.mk (S3OrbitSetoid K ω hω) PQ' = Quotient.mk (S3OrbitSetoid K ω hω) PQ :=
      Quotient.out_eq _
    have hrel : (S3OrbitSetoid K ω hω).r PQ' PQ := Quotient.exact hmk'
    have ⟨hP0', hPT', hP2T', hQ0'⟩ := h PQ' hmk'
    rcases (eqvGen_sigma3_iff ω hω PQ' PQ).mp hrel with heq | heq | heq
    · rw [heq]
    · rw [heq]; exact (htoV3_inv PQ' hP0' hPT' hP2T' hQ0').1.symm
    · have hmk'' : Quotient.mk (S3OrbitSetoid K ω hω) (sigma3 K ω hω PQ') =
          Quotient.mk (S3OrbitSetoid K ω hω) PQ :=
        (Quotient.sound ((eqvGen_sigma3_iff ω hω _ _).mpr (Or.inr (Or.inl rfl)))).symm.trans hmk'
      have ⟨hP0'', hPT'', hP2T'', hQ0''⟩ := h (sigma3 K ω hω PQ') hmk''
      rw [heq, (htoV3_inv (sigma3 K ω hω PQ') hP0'' hPT'' hP2T'' hQ0'').1,
        (htoV3_inv PQ' hP0' hPT' hP2T' hQ0').1]
  -- Inverse map: given (ω, a, b, v, z1, z2) in V_3(K), reconstruct (P, Q) in S3AffPts
  let bwd_hrs (X : Fin 6 → K) (hX : InV I_S3 X) (hX0 : X 0 = ω) :=
    V3_exists_rr h2 ω (X 1) (X 2) (X 3) (X 4) (X 5)
      (Classical.choose (exists_cbrt_algClosed (X 3 ^ 2 + X 3))) hω
      (by linear_combination ((inV_S3_iff X).mp hX).2.2.1)
      (by have := ((inV_S3_iff X).mp hX).2.2.2.1; rw [hX0] at this; exact sub_eq_zero.mp this)
      (by have := ((inV_S3_iff X).mp hX).2.2.2.2.1; rw [hX0] at this; exact sub_eq_zero.mp this)
      (by have := ((inV_S3_iff X).mp hX).2.2.2.2.2.1; rw [hX0] at this; exact sub_eq_zero.mp this)
      (by have := ((inV_S3_iff X).mp hX).2.2.2.2.2.2; rw [hX0] at this; exact sub_eq_zero.mp this)
      (Classical.choose_spec (exists_cbrt_algClosed (X 3 ^ 2 + X 3)))
  let bwd_Pdata (X : Fin 6 → K) (hX : InV I_S3 X) (hX0 : X 0 = ω) :=
    V3_bwd_Peq h2 ω (X 1) (X 2)
      (Classical.choose (bwd_hrs X hX hX0)).1 (Classical.choose (bwd_hrs X hX hX0)).2 hω
      (by linear_combination ((inV_S3_iff X).mp hX).2.2.1)
      (Classical.choose_spec (bwd_hrs X hX hX0)).1
      (Classical.choose_spec (bwd_hrs X hX hX0)).2.1
      (Classical.choose_spec (bwd_hrs X hX hX0)).2.2.1
  let bwd : { x : Fin 6 → K // InV I_S3 x ∧ x 0 = ω } → S3AffPts K ω hω := fun p =>
    ⟨Quotient.mk (S3OrbitSetoid K ω hω)
      (WeierstrassCurve.Affine.Point.mk (bwd_Pdata p.1 p.2.1 p.2.2).2.2,
       WeierstrassCurve.Affine.Point.mk
         ((E3K_eq_iff _ (p.1 3)).mpr
           (Classical.choose_spec (exists_cbrt_algClosed (p.1 3 ^ 2 + p.1 3))).symm)),
     V3_bwd_orbit_ok h2 ω hω (bwd_Pdata p.1 p.2.1 p.2.2).2.1 (bwd_Pdata p.1 p.2.1 p.2.2).2.2
       ((E3K_eq_iff _ (p.1 3)).mpr
         (Classical.choose_spec (exists_cbrt_algClosed (p.1 3 ^ 2 + p.1 3))).symm)⟩
  refine ⟨{
    toFun := bwd
    invFun := fwd
    left_inv := fun ⟨X, hX, hX0⟩ => by
      apply Subtype.ext
      dsimp only [bwd]
      rw [hfwd_mk _ (V3_bwd_orbit_ok h2 ω hω (bwd_Pdata X hX hX0).2.1 (bwd_Pdata X hX hX0).2.2 _)]
      dsimp only [toV3Raw, toV3Raw_fn, WeierstrassCurve.Affine.Point.mk]
      set a := X 1; set b := X 2; set v := X 3; set z1 := X 4; set z2 := X 5
      set u := Classical.choose (exists_cbrt_algClosed (v ^ 2 + v))
      set rr := Classical.choose (bwd_hrs X hX hX0)
      have hspec := Classical.choose_spec (bwd_hrs X hX hX0)
      set r1 := rr.1; set r2 := rr.2
      set px := a + r1 + r2
      set py := b + 1 + px⁻¹ ^ 3
      have hpx_cub : px ^ 3 + a * px ^ 2 + 1 = 0 := (bwd_Pdata X hX hX0).1
      have hpx0 : px ≠ 0 := (bwd_Pdata X hX hX0).2.1
      have hPeq : (E3K K).Equation px py := (bwd_Pdata X hX hX0).2.2
      have ha_eq : px + px⁻¹ ^ 2 = a := by
        have hmul : a * px ^ 2 = px ^ 3 + 1 := by linear_combination hpx_cub - (px ^ 3 + 1) * h2
        calc px + px⁻¹ ^ 2 = (px ^ 3 + 1) / px ^ 2 := by field_simp [hpx0]
          _ = (a * px ^ 2) / px ^ 2 := by rw [hmul]
          _ = a := by field_simp [hpx0]
      have hb_eq : py + 1 + px⁻¹ ^ 3 = b := by
        dsimp [py]; linear_combination (1 + px⁻¹ ^ 3) * h2
      set x1 := py / px ^ 2
      set x2 := px / py
      have hpy_eq : py ^ 2 + py = px ^ 3 := (E3K_eq_iff px py).mp hPeq
      have hpy0 : py ≠ 0 := fun h0 => hpx0 (eq_zero_of_pow_eq_zero (by rw [← hpy_eq, h0]; ring))
      have hsum_x : px + x1 + x2 = a := by
        have hnum : px ^ 3 * py + py ^ 2 + px ^ 3 = (px ^ 3 + 1) * py := by
          linear_combination hpy_eq + (px ^ 3 - py) * h2
        calc px + x1 + x2 = (px ^ 3 * py + py ^ 2 + px ^ 3) / (px ^ 2 * py) := by
              dsimp [x1, x2]; field_simp [hpx0, hpy0]
          _ = ((px ^ 3 + 1) * py) / (px ^ 2 * py) := by rw [hnum]
          _ = px + px⁻¹ ^ 2 := by field_simp [hpx0, hpy0]
          _ = a := ha_eq
      have hpair_x : px * x1 + x1 * x2 + x2 * px = 0 := by
        have hnum : py ^ 2 + py + px ^ 3 = 0 := by linear_combination hpy_eq + px ^ 3 * h2
        calc px * x1 + x1 * x2 + x2 * px = (py ^ 2 + py + px ^ 3) / (px * py) := by
              dsimp [x1, x2]; field_simp [hpx0, hpy0]
          _ = 0 := by rw [hnum, zero_div]
      set r1' := px + ω * x1 + ω ^ 2 * x2
      set r2' := px + ω ^ 2 * x1 + ω * x2
      have hpx_from_r' : a + r1' + r2' = px := by
        rw [← hsum_x]; dsimp [r1', r2']
        linear_combination (x1 + x2) * hω + px * h2
      have hr12' : r1' * r2' = a ^ 2 := by
        rw [← hsum_x]; exact V3_r1_mul_r2 hω hpair_x
      have hsum_rr : r1' + r2' = r1 + r2 := by
        linear_combination hpx_from_r'
      have hprod_rr : r1' * r2' = r1 * r2 := hr12'.trans hspec.2.2.1.symm
      have hr1_eq : r1' = r1 ∧ r2' = r2 := by
        have hfac : (r1' - r1) * (r1' - r2) = 0 := by
          linear_combination r1' * hsum_rr - hprod_rr
        rcases mul_eq_zero.mp hfac with h1 | h2'
        · have he1 : r1' = r1 := sub_eq_zero.mp h1
          exact ⟨he1, by linear_combination hsum_rr - he1⟩
        · exfalso
          have he2 : r1' = r2 := sub_eq_zero.mp h2'
          have hr1'_3 : r1' ^ 3 = b ^ 2 + ω ^ 2 := by
            have h3 := (htoV3_inv (WeierstrassCurve.Affine.Point.mk hPeq,
              WeierstrassCurve.Affine.Point.mk (show (E3K K).Equation 1 ω by
                rw [E3K_eq_iff]; linear_combination hω - h2))
              (WeierstrassCurve.Affine.Point.some_ne_zero _)
              (fun h => hpx0 (by injection h))
              (fun h => by
                have h2T : 2 • T3 K = -T3 K := by
                  rw [two_nsmul]; exact eq_neg_of_add_eq_zero_left (T3_order3 K)
                obtain ⟨_, hnegT⟩ := T3_neg_eq h2
                rw [h2T, hnegT] at h; exact hpx0 (by injection h))
              (WeierstrassCurve.Affine.Point.some_ne_zero _)).2.1
            have h3' := (inV_S3_iff _).mp h3
            have hval := h3'.2.2.2.1
            dsimp only [toV3Raw, toV3Raw_fn, WeierstrassCurve.Affine.Point.mk] at hval
            change (r1' * 1) ^ 3 - ((py + 1 + px⁻¹ ^ 3) ^ 2 + ω ^ 2) * (ω ^ 2 + ω) = 0 at hval
            rw [hb_eq] at hval
            have hω1 : ω ^ 2 + ω = 1 := by linear_combination hω - h2
            rw [hω1] at hval
            simpa using sub_eq_zero.mp hval
          have hc12 : b ^ 2 + ω ^ 2 = b ^ 2 + ω := by
            calc b ^ 2 + ω ^ 2 = r1' ^ 3 := hr1'_3.symm
              _ = r2 ^ 3 := by rw [he2]
              _ = b ^ 2 + ω := hspec.2.1
          have h10 : (1 : K) = 0 := by linear_combination hω - hc12 - ω * h2
          exact one_ne_zero h10
      funext i
      match i with
      | 0 => exact hX0.symm
      | 1 => exact ha_eq
      | 2 => exact hb_eq
      | 3 => rfl
      | 4 => change r1' * u = z1; rw [hr1_eq.1]; exact hspec.2.2.2.1
      | 5 => change r2' ^ 2 * u = z2; rw [hr1_eq.2]; exact hspec.2.2.2.2
    right_inv := fun ⟨o, ho⟩ => by
      apply Subtype.ext
      obtain ⟨⟨P, Q⟩, rfl⟩ := Quotient.exists_rep o
      have ⟨hP0, hPT, hP2T, hQ0⟩ := ho (P, Q) rfl
      rcases P with _ | ⟨x, y, hP⟩
      · exact (hP0 rfl).elim
      rcases Q with _ | ⟨u, v, hQ⟩
      · exact (hQ0 rfl).elim
      have ⟨hx0, hy0⟩ := E3K_x_ne_zero_of_ne_T3 h2 hP hPT hP2T
      have hPeq : y ^ 2 + y = x ^ 3 := (E3K_eq_iff x y).mp hP.1
      have hQeq : v ^ 2 + v = u ^ 3 := (E3K_eq_iff u v).mp hQ.1
      dsimp only [bwd]
      set X := (fwd ⟨Quotient.mk (S3OrbitSetoid K ω hω) (_, _), ho⟩).1
      set x1 := y / x ^ 2; set x2 := x / y
      set a := x + x⁻¹ ^ 2; set b := y + 1 + x⁻¹ ^ 3
      set r1 := x + ω * x1 + ω ^ 2 * x2
      set r2 := x + ω ^ 2 * x1 + ω * x2
      have hXeq : X = ![ω, a, b, v, r1 * u, r2 ^ 2 * u] := hfwd_mk _ ho
      have hX1 : X 1 = a := by rw [hXeq]; rfl
      have hX2 : X 2 = b := by rw [hXeq]; rfl
      have hX3 : X 3 = v := by rw [hXeq]; rfl
      have hX4 : X 4 = r1 * u := by rw [hXeq]; rfl
      have hX5 : X 5 = r2 ^ 2 * u := by rw [hXeq]; rfl
      set u' := Classical.choose (exists_cbrt_algClosed (X 3 ^ 2 + X 3))
      have hu' : u' ^ 3 = X 3 ^ 2 + X 3 := Classical.choose_spec (exists_cbrt_algClosed (X 3 ^ 2 + X 3))
      set rr := Classical.choose (bwd_hrs X (fwd ⟨_, ho⟩).2.1 (fwd ⟨_, ho⟩).2.2)
      have hspec := Classical.choose_spec (bwd_hrs X (fwd ⟨_, ho⟩).2.1 (fwd ⟨_, ho⟩).2.2)
      set r1' := rr.1; set r2' := rr.2
      rw [hX3, hQeq] at hu'
      have hu_cases : u' = u ∨ u' = ω * u ∨ u' = ω ^ 2 * u := by
        have hfac : (u' - u) * (u' - ω * u) * (u' - ω ^ 2 * u) = 0 := by
          linear_combination hu' - u' ^ 2 * u * hω + u' * ω * u ^ 2 * hω - (ω - 1) * u ^ 3 * hω
        rcases mul_eq_zero.mp hfac with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2'
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (Or.inl (sub_eq_zero.mp h2'))
        · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
      have hc1_eq : r1 ^ 3 = b ^ 2 + ω ^ 2 := by
        have h3 := (htoV3_inv (WeierstrassCurve.Affine.Point.some x y hP,
          WeierstrassCurve.Affine.Point.mk (show (E3K K).Equation 1 ω by
            rw [E3K_eq_iff]; linear_combination hω - h2))
          (WeierstrassCurve.Affine.Point.some_ne_zero _) hPT hP2T
          (WeierstrassCurve.Affine.Point.some_ne_zero _)).2.1
        have hval := ((inV_S3_iff _).mp h3).2.2.2.1
        dsimp only [toV3Raw, toV3Raw_fn, WeierstrassCurve.Affine.Point.mk] at hval
        change (r1 * 1) ^ 3 - (b ^ 2 + ω ^ 2) * (ω ^ 2 + ω) = 0 at hval
        have hω1 : ω ^ 2 + ω = 1 := by linear_combination hω - h2
        rw [hω1] at hval
        simpa using sub_eq_zero.mp hval
      have hc2_eq : r2 ^ 3 = b ^ 2 + ω := by
        have h3 := (htoV3_inv (WeierstrassCurve.Affine.Point.some x y hP,
          WeierstrassCurve.Affine.Point.mk (show (E3K K).Equation 1 ω by
            rw [E3K_eq_iff]; linear_combination hω - h2))
          (WeierstrassCurve.Affine.Point.some_ne_zero _) hPT hP2T
          (WeierstrassCurve.Affine.Point.some_ne_zero _)).2.1
        have hval := ((inV_S3_iff _).mp h3).2.2.2.2.1
        dsimp only [toV3Raw, toV3Raw_fn, WeierstrassCurve.Affine.Point.mk] at hval
        change (r2 ^ 2 * 1) ^ 3 - (b ^ 2 + ω) ^ 2 * (ω ^ 2 + ω) = 0 at hval
        have hω1 : ω ^ 2 + ω = 1 := by linear_combination hω - h2
        rw [hω1] at hval
        have hsq : (r2 ^ 3) ^ 2 = (b ^ 2 + ω) ^ 2 := by
          calc (r2 ^ 3) ^ 2 = (r2 ^ 2 * 1) ^ 3 := by ring
            _ = (b ^ 2 + ω) ^ 2 * 1 := sub_eq_zero.mp hval
            _ = (b ^ 2 + ω) ^ 2 := mul_one _
        have : (r2 ^ 3 + (b ^ 2 + ω)) ^ 2 = 0 := by
          linear_combination hsq + (r2 ^ 3 * (b ^ 2 + ω) + (b ^ 2 + ω) ^ 2) * h2
        have h0 := sq_eq_zero_iff.mp this
        linear_combination h0 - (b ^ 2 + ω) * h2
      have hsum_x : x + x1 + x2 = a := by
        have hnum : x ^ 3 * y + y ^ 2 + x ^ 3 = (x ^ 3 + 1) * y := by
          linear_combination hPeq + (x ^ 3 - y) * h2
        calc x + x1 + x2 = (x ^ 3 * y + y ^ 2 + x ^ 3) / (x ^ 2 * y) := by
              dsimp [x1, x2]; field_simp [hx0, hy0]
          _ = ((x ^ 3 + 1) * y) / (x ^ 2 * y) := by rw [hnum]
          _ = a := by dsimp [a]; field_simp [hx0, hy0]
      have hr12 : r1 * r2 = a ^ 2 := by
        have hpair_x : x * x1 + x1 * x2 + x2 * x = 0 := by
          have hnum : y ^ 2 + y + x ^ 3 = 0 := by linear_combination hPeq + x ^ 3 * h2
          calc x * x1 + x1 * x2 + x2 * x = (y ^ 2 + y + x ^ 3) / (x * y) := by
                dsimp [x1, x2]; field_simp [hx0, hy0]
            _ = 0 := by rw [hnum, zero_div]
        rw [← hsum_x]; exact V3_r1_mul_r2 hω hpair_x
      have htriple : ∃ k : Fin 3,
          u' = ω ^ (k : ℕ) * u ∧ r1' = ω ^ (2 * (k : ℕ)) * r1 ∧ r2' = ω ^ (k : ℕ) * r2 := by
        have hr1_cases : r1' = r1 ∨ r1' = ω * r1 ∨ r1' = ω ^ 2 * r1 := by
          have hc : r1' ^ 3 = r1 ^ 3 := by rw [hspec.1, hX2, hc1_eq]
          have hfac : (r1' - r1) * (r1' - ω * r1) * (r1' - ω ^ 2 * r1) = 0 := by
            linear_combination hc - r1' ^ 2 * r1 * hω + r1' * ω * r1 ^ 2 * hω - (ω - 1) * r1 ^ 3 * hω
          rcases mul_eq_zero.mp hfac with h12 | h3
          · rcases mul_eq_zero.mp h12 with h1 | h2'
            · exact Or.inl (sub_eq_zero.mp h1)
            · exact Or.inr (Or.inl (sub_eq_zero.mp h2'))
          · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
        have hr2_cases : r2' = r2 ∨ r2' = ω * r2 ∨ r2' = ω ^ 2 * r2 := by
          have hc : r2' ^ 3 = r2 ^ 3 := by rw [hspec.2.1, hX2, hc2_eq]
          have hfac : (r2' - r2) * (r2' - ω * r2) * (r2' - ω ^ 2 * r2) = 0 := by
            linear_combination hc - r2' ^ 2 * r2 * hω + r2' * ω * r2 ^ 2 * hω - (ω - 1) * r2 ^ 3 * hω
          rcases mul_eq_zero.mp hfac with h12 | h3
          · rcases mul_eq_zero.mp h12 with h1 | h2'
            · exact Or.inl (sub_eq_zero.mp h1)
            · exact Or.inr (Or.inl (sub_eq_zero.mp h2'))
          · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
        by_cases hu0 : u = 0
        · have hu'0 : u' = 0 := by rcases hu_cases with h | h | h <;> simp [hu0, h]
          by_cases hr10 : r1 = 0
          · have hr1'0 : r1' = 0 := by rcases hr1_cases with h | h | h <;> simp [hr10, h]
            rcases hr2_cases with h0 | h1 | h2'
            · exact ⟨0, by simp [hu0, hu'0], by simp [hr10, hr1'0], by simpa using h0⟩
            · exact ⟨1, by simp [hu0, hu'0], by simp [hr10, hr1'0], by simpa using h1⟩
            · exact ⟨2, by simp [hu0, hu'0], by simp [hr10, hr1'0], by simpa using h2'⟩
          · rcases hr1_cases with h0 | h1 | h2'
            · refine ⟨0, by simp [hu0, hu'0], by simpa using h0, ?_⟩
              have : r1 * r2' = r1 * r2 := by
                calc r1 * r2' = r1' * r2' := by rw [h0]
                  _ = a ^ 2 := by rw [hspec.2.2.1, hX1]
                  _ = r1 * r2 := hr12.symm
              simpa using mul_left_cancel₀ hr10 this
            · refine ⟨2, by simp [hu0, hu'0], ?_, ?_⟩
              · change r1' = ω ^ 4 * r1
                rw [h1]; linear_combination -ω * r1 * hω3
              · have : r1 * r2' = r1 * (ω ^ 2 * r2) := by
                  have hm : r1' * r2' = r1 * r2 := by rw [hspec.2.2.1, hX1, hr12]
                  rw [h1] at hm
                  linear_combination ω ^ 2 * hm - r1 * r2' * hω3
                simpa using mul_left_cancel₀ hr10 this
            · refine ⟨1, by simp [hu0, hu'0], by simpa using h2', ?_⟩
              have : r1 * r2' = r1 * (ω * r2) := by
                have hm : r1' * r2' = r1 * r2 := by rw [hspec.2.2.1, hX1, hr12]
                rw [h2'] at hm
                linear_combination ω * hm - r1 * r2' * hω3
              simpa using mul_left_cancel₀ hr10 this
        · have hstep : ∀ k : Fin 3, u' = ω ^ (k : ℕ) * u →
              r1' = ω ^ (2 * (k : ℕ)) * r1 ∧ r2' = ω ^ (k : ℕ) * r2 := by
            intro k huk
            have h1eq : r1' = ω ^ (2 * (k : ℕ)) * r1 := by
              have h : r1' * u' = X 4 := hspec.2.2.2.1
              rw [huk, hX4] at h
              have hmul : r1' * ω ^ (k : ℕ) = r1 := mul_right_cancel₀ hu0 (by linear_combination h)
              have hpow3 : ω ^ (3 * (k : ℕ)) = 1 := by rw [pow_mul, hω3, one_pow]
              calc r1' = r1' * ω ^ (3 * (k : ℕ)) := by rw [hpow3, mul_one]
                _ = (r1' * ω ^ (k : ℕ)) * ω ^ (2 * (k : ℕ)) := by
                    rw [mul_assoc, ← pow_add]; congr 2; omega
                _ = ω ^ (2 * (k : ℕ)) * r1 := by rw [hmul, mul_comm]
            have h2sq : r2' ^ 2 = (ω ^ (k : ℕ) * r2) ^ 2 := by
              have h : r2' ^ 2 * u' = X 5 := hspec.2.2.2.2
              rw [huk, hX5] at h
              have hmul : r2' ^ 2 * ω ^ (k : ℕ) = r2 ^ 2 := mul_right_cancel₀ hu0 (by linear_combination h)
              have hpow3 : ω ^ (3 * (k : ℕ)) = 1 := by rw [pow_mul, hω3, one_pow]
              calc r2' ^ 2 = r2' ^ 2 * ω ^ (3 * (k : ℕ)) := by rw [hpow3, mul_one]
                _ = (r2' ^ 2 * ω ^ (k : ℕ)) * ω ^ (2 * (k : ℕ)) := by
                    rw [mul_assoc, ← pow_add]; congr 2; omega
                _ = r2 ^ 2 * (ω ^ (k : ℕ)) ^ 2 := by rw [hmul, mul_comm 2, pow_mul]
                _ = (ω ^ (k : ℕ) * r2) ^ 2 := by ring
            have h2eq : r2' = ω ^ (k : ℕ) * r2 := by
              have : (r2' + ω ^ (k : ℕ) * r2) ^ 2 = 0 := by
                linear_combination h2sq + (r2' * (ω ^ (k : ℕ) * r2) + (ω ^ (k : ℕ) * r2) ^ 2) * h2
              have h0 := sq_eq_zero_iff.mp this
              linear_combination h0 - ω ^ (k : ℕ) * r2 * h2
            exact ⟨h1eq, h2eq⟩
          rcases hu_cases with h0 | h1 | h2'
          · have h0' : u' = ω ^ ((0 : Fin 3) : ℕ) * u := by rw [Fin.val_zero, pow_zero, one_mul]; exact h0
            exact ⟨0, h0', hstep 0 h0'⟩
          · have h1' : u' = ω ^ ((1 : Fin 3) : ℕ) * u := by rw [Fin.val_one, pow_one]; exact h1
            exact ⟨1, h1', hstep 1 h1'⟩
          · have h2'' : u' = ω ^ ((2 : Fin 3) : ℕ) * u := by rw [Fin.val_two]; exact h2'
            exact ⟨2, h2'', hstep 2 h2''⟩
      obtain ⟨k, huk, hr1k, hr2k⟩ := htriple
      apply Quotient.sound
      change (S3OrbitSetoid K ω hω).r _ _
      rw [eqvGen_sigma3_iff]
      fin_cases k
      · left
        have hu_eq : u' = u := by simpa using huk
        have hr1_eq : r1' = r1 := by simpa using hr1k
        have hr2_eq : r2' = r2 := by simpa using hr2k
        have hpx_eq : X 1 + r1' + r2' = x := by
          rw [hX1, hr1_eq, hr2_eq, ← hsum_x]; dsimp [r1, r2]
          linear_combination (x1 + x2) * hω + x * h2
        have hpy_eq : X 2 + 1 + (X 1 + r1' + r2')⁻¹ ^ 3 = y := by
          rw [hpx_eq, hX2]; dsimp [b]; linear_combination (1 + x⁻¹ ^ 3) * h2
        ext1
        · dsimp [WeierstrassCurve.Affine.Point.mk]; congr 1
        · dsimp [WeierstrassCurve.Affine.Point.mk]; congr 1
      · right; right
        obtain ⟨hP', hadd⟩ := E3K_add_T3 h2 hP hx0
        have hu_eq : u' = ω * u := by simpa using huk
        have hr1_eq : r1' = ω ^ 2 * r1 := by simpa using hr1k
        have hr2_eq : r2' = ω * r2 := by simpa using hr2k
        have hpx_eq : X 1 + r1' + r2' = x1 := by
          rw [hX1, hr1_eq, hr2_eq, ← hsum_x]; dsimp [r1, r2]
          calc x + x1 + x2 + ω ^ 2 * (x + ω * x1 + ω ^ 2 * x2) + ω * (x + ω ^ 2 * x1 + ω * x2)
              = x * (1 + ω ^ 2 + ω) + x1 * (1 + 2 * ω ^ 3) + x2 * (1 + ω ^ 4 + ω ^ 2) := by ring
            _ = x1 := by
                linear_combination x * hω + x1 * ω ^ 3 * h2 + x2 * (ω ^ 2 - ω + 1) * hω
        have hpy_eq : X 2 + 1 + (X 1 + r1' + r2')⁻¹ ^ 3 = y / x ^ 3 := by
          rw [hpx_eq, hX2]; dsimp [b, x1]
          have hnum : ((y + 1) * x ^ 3 + 1) * y ^ 3 + x ^ 3 * y ^ 3 + x ^ 9 = y ^ 4 := by
            linear_combination
              (-2 + 2 * y - y ^ 2 - 2 * x ^ 3 + x ^ 3 * y + x ^ 3 * y ^ 2 + x ^ 6) * hPeq +
              (y - x ^ 3 + 2 * x ^ 3 * y - x ^ 6 + x ^ 9) * h2
          calc y + 1 + x⁻¹ ^ 3 + 1 + (y / x ^ 2)⁻¹ ^ 3
              = (((y + 1) * x ^ 3 + 1) * y ^ 3 + x ^ 3 * y ^ 3 + x ^ 9) / (x ^ 3 * y ^ 3) := by
                field_simp [hx0, hy0]
            _ = y ^ 4 / (x ^ 3 * y ^ 3) := by rw [hnum]
            _ = y / x ^ 3 := by field_simp [hx0, hy0]
        suffices h : (WeierstrassCurve.Affine.Point.mk (bwd_Pdata X (fwd ⟨_, ho⟩).2.1 (fwd ⟨_, ho⟩).2.2).2.2,
            WeierstrassCurve.Affine.Point.mk ((E3K_eq_iff u' (X 3)).mpr
              (Classical.choose_spec (exists_cbrt_algClosed (X 3 ^ 2 + X 3))).symm)) =
            sigma3 K ω hω (WeierstrassCurve.Affine.Point.some x y hP,
              WeierstrassCurve.Affine.Point.some u v hQ) by
          rw [h, (sigma3_free_order3 ω hω _).2]
        ext1
        · dsimp only [sigma3]; rw [hadd]; dsimp only [WeierstrassCurve.Affine.Point.mk]; congr 1
        · dsimp only [sigma3, alpha3, WeierstrassCurve.Affine.Point.mk]; congr 1
      · right; left
        obtain ⟨hP1, hadd1⟩ := E3K_add_T3 h2 hP hx0
        have hx1ne : y / x ^ 2 ≠ 0 := div_ne_zero hy0 (pow_ne_zero 2 hx0)
        obtain ⟨hP2, hadd2⟩ := E3K_add_T3 h2 hP1 hx1ne
        have hstep_x : (y / x ^ 3) / (y / x ^ 2) ^ 2 = x2 := by dsimp [x2]; field_simp [hx0, hy0]
        have hstep_y : (y / x ^ 3) / (y / x ^ 2) ^ 3 = x ^ 3 / y ^ 2 := by field_simp [hx0, hy0]
        have hu_eq : u' = ω ^ 2 * u := by simpa using huk
        have hr1_eq : r1' = ω * r1 := by
          have : ω ^ (2 * 2) = ω := by calc ω ^ 4 = ω ^ 3 * ω := by ring
            _ = ω := by rw [hω3, one_mul]
          simpa [this] using hr1k
        have hr2_eq : r2' = ω ^ 2 * r2 := by simpa using hr2k
        have hpx_eq : X 1 + r1' + r2' = x2 := by
          rw [hX1, hr1_eq, hr2_eq, ← hsum_x]; dsimp [r1, r2]
          calc x + x1 + x2 + ω * (x + ω * x1 + ω ^ 2 * x2) + ω ^ 2 * (x + ω ^ 2 * x1 + ω * x2)
              = x * (1 + ω + ω ^ 2) + x1 * (1 + ω ^ 2 + ω ^ 4) + x2 * (1 + 2 * ω ^ 3) := by ring
            _ = x2 := by
                linear_combination x * hω + x2 * ω ^ 3 * h2 + x1 * (ω ^ 2 - ω + 1) * hω
        have hpy_eq : X 2 + 1 + (X 1 + r1' + r2')⁻¹ ^ 3 = x ^ 3 / y ^ 2 := by
          rw [hpx_eq, hX2]; dsimp [b, x2]
          have hnum : ((y + 1) * x ^ 3 + 1) * y ^ 2 + x ^ 3 * y ^ 2 + y ^ 5 = x ^ 6 := by
            linear_combination
              (y - y ^ 2 + y ^ 3 - x ^ 3 + 2 * x ^ 3 * y) * hPeq +
              (x ^ 3 * y - x ^ 6 + x ^ 6 * y) * h2
          calc y + 1 + x⁻¹ ^ 3 + 1 + (x / y)⁻¹ ^ 3
              = (((y + 1) * x ^ 3 + 1) * y ^ 2 + x ^ 3 * y ^ 2 + y ^ 5) / (x ^ 3 * y ^ 2) := by
                field_simp [hx0, hy0]
            _ = x ^ 6 / (x ^ 3 * y ^ 2) := by rw [hnum]
            _ = x ^ 3 / y ^ 2 := by field_simp [hx0, hy0]
        suffices h : (WeierstrassCurve.Affine.Point.mk (bwd_Pdata X (fwd ⟨_, ho⟩).2.1 (fwd ⟨_, ho⟩).2.2).2.2,
            WeierstrassCurve.Affine.Point.mk ((E3K_eq_iff u' (X 3)).mpr
              (Classical.choose_spec (exists_cbrt_algClosed (X 3 ^ 2 + X 3))).symm)) =
            sigma3 K ω hω (sigma3 K ω hω (WeierstrassCurve.Affine.Point.some x y hP,
              WeierstrassCurve.Affine.Point.some u v hQ)) by
          rw [h, (sigma3_free_order3 ω hω _).2]
        ext1
        · dsimp only [sigma3]; rw [hadd1, hadd2]
          dsimp only [WeierstrassCurve.Affine.Point.mk]
          congr 1
          · exact hpx_eq.trans hstep_x.symm
          · exact hpy_eq.trans hstep_y.symm
        · dsimp only [sigma3, alpha3, WeierstrassCurve.Affine.Point.mk]
          congr 1
          change u' = ω * (ω * u)
          rw [hu_eq]; ring }⟩

private lemma exists_P0_E3 {F : Type} [Field F] [Fintype F]
    (h2 : (2 : F) = 0) (ω : F) (hω : ω ^ 2 + ω + 1 = 0) :
    ∃ P0 : (E3K (AlgebraicClosure F)).Point,
      WeierstrassCurve.Affine.Point.map ((frobAlgHom F).restrictScalars ℤ) P0 =
        P0 + T3 (AlgebraicClosure F) := by
  let q := Fintype.card F
  let Fbar := AlgebraicClosure F
  let ι := algebraMap F Fbar
  have h2bar : (2 : Fbar) = 0 := by rw [← map_ofNat ι 2, h2, map_zero]
  have : (E3K Fbar).IsElliptic := E3K_isElliptic h2bar
  have ⟨hω0, hω1, hω3, _⟩ := char2_omega_props h2 ω hω
  have hω2_ne_1 : ω ^ 2 ≠ 1 := fun h => hω0 (by linear_combination hω - h - h2)
  have hω2_ne_ω : ω ^ 2 ≠ ω := fun h =>
    (mul_eq_zero.mp (show ω * (ω - 1) = 0 by linear_combination h)).elim hω0
      (fun h' => hω1 (sub_eq_zero.mp h'))
  -- Step 1: Pigeonhole to find a in F such that X^3 + a X + 1 has NO root in F
  have hex_a : ∃ a : F, ∀ t : F, t ^ 3 + a * t + 1 ≠ 0 := by
    let g : F → F := fun t => t ^ 2 + t⁻¹
    let S : Finset F := Finset.univ.erase 0
    have h1mem : (1 : F) ∈ S := Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩
    have hωmem : ω ∈ S := Finset.mem_erase.mpr ⟨hω0, Finset.mem_univ ω⟩
    have h10 : g 1 = 0 := by dsimp [g]; linear_combination h2
    have hω_val : g ω = 0 := by
      dsimp [g]
      have hinv : ω⁻¹ = ω ^ 2 := inv_eq_of_mul_eq_one_right (by linear_combination hω3)
      rw [hinv]; linear_combination ω ^ 2 * h2
    have himg_lt : (S.image g).card < Fintype.card F := by
      have hsub : S.image g = (S.erase ω).image g := by
        ext y
        simp only [Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨t, ht, rfl⟩
          by_cases htw : t = ω
          · subst htw
            exact ⟨1, ⟨hω1.symm, h1mem⟩, by rw [h10, hω_val]⟩
          · exact ⟨t, ⟨htw, ht⟩, rfl⟩
        · rintro ⟨t, ⟨_, ht⟩, rfl⟩
          exact ⟨t, ht, rfl⟩
      rw [hsub]
      calc ((S.erase ω).image g).card ≤ (S.erase ω).card := Finset.card_image_le
        _ < S.card := Finset.card_lt_card (Finset.erase_ssubset hωmem)
        _ < Fintype.card F := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
            exact Nat.sub_lt Fintype.card_pos Nat.one_pos
    have hex : ∃ a : F, a ∉ S.image g := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ ⊆ S.image g := fun a _ => hall a
      have := Finset.card_le_card hsub
      rw [Finset.card_univ] at this
      omega
    obtain ⟨a, ha⟩ := hex
    refine ⟨a, fun t ht => ?_⟩
    by_cases ht0 : t = 0
    · rw [ht0] at ht; simp at ht
    · apply ha
      rw [Finset.mem_image]
      refine ⟨t, Finset.mem_erase.mpr ⟨ht0, Finset.mem_univ t⟩, ?_⟩
      dsimp [g]
      field_simp [ht0]
      linear_combination ht - a * t * h2
  obtain ⟨a, ha_noroot⟩ := hex_a
  -- Step 2: Take a root u in Fbar of X^3 + ι(a) X + 1 = 0
  let p : Polynomial Fbar := Polynomial.X ^ 3 + Polynomial.C (ι a) * Polynomial.X + 1
  have hp_nd : p.natDegree = 3 := by
    have h1 : (Polynomial.X ^ 3 + Polynomial.C (ι a) * Polynomial.X : Polynomial Fbar).natDegree = 3 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow 3
      · calc (Polynomial.C (ι a) * Polynomial.X).natDegree ≤
              (Polynomial.C (ι a)).natDegree + Polynomial.X.natDegree :=
            Polynomial.natDegree_mul_le
          _ = 1 := by simp
          _ < (Polynomial.X ^ 3 : Polynomial Fbar).natDegree := by
            rw [Polynomial.natDegree_X_pow]; decide
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact h1
    · simp [h1]
  have hp_deg : p.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hp_nd; simp at hp_nd), hp_nd]; decide
  obtain ⟨u, hu_root⟩ := IsAlgClosed.exists_root p hp_deg
  have hu_eq : u ^ 3 + ι a * u + 1 = 0 := by
    simpa [p, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one] using hu_root
  have hu0 : u ≠ 0 := fun h0 => by rw [h0] at hu_eq; simp at hu_eq
  -- Step 3: u, u^q, u^(q^2) are 3 distinct roots of p!
  have hu_not_F : u ∉ Set.range ι := by
    rintro ⟨t, rfl⟩
    exact ha_noroot t (ι.injective (by simpa [map_add, map_pow, map_mul, map_one] using hu_eq))
  have huf_ne : u ^ q ≠ u := fun h => hu_not_F ((frob_fix_iff_mem_range u).mp h)
  have hcomm_a : frobAlgHom F (ι a) = ι a := (frobAlgHom F).commutes a
  have huq_root : (u ^ q) ^ 3 + ι a * (u ^ q) + 1 = 0 := by
    have h := congrArg (frobAlgHom F) hu_eq
    simp only [map_add, map_pow, map_mul, map_one, map_zero, hcomm_a] at h
    exact h
  have huq2_root : ((u ^ q) ^ q) ^ 3 + ι a * ((u ^ q) ^ q) + 1 = 0 := by
    have h := congrArg (frobAlgHom F) huq_root
    simp only [map_add, map_pow, map_mul, map_one, map_zero, hcomm_a] at h
    exact h
  have huq2_ne_u : (u ^ q) ^ q ≠ u := by
    intro h
    have hsum_fix : frobAlgHom F (u + u ^ q) = u + u ^ q := by
      rw [map_add]
      change u ^ q + (u ^ q) ^ q = u + u ^ q
      rw [h, add_comm]
    obtain ⟨c, hc⟩ := (frob_fix_iff_mem_range _).mp hsum_fix
    have hc_root : (u + u ^ q) ^ 3 + ι a * (u + u ^ q) + 1 = 0 := by
      have hdiv : u ^ 2 + u * u ^ q + (u ^ q) ^ 2 + ι a = 0 := by
        have hdiff : (u ^ q - u) * ((u ^ q) ^ 2 + u ^ q * u + u ^ 2 + ι a) = 0 := by
          linear_combination huq_root - hu_eq
        exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr huf_ne) |> fun h' => by linear_combination h'
      linear_combination hu_eq + u ^ q * hdiv + (u ^ 2 * u ^ q + u * (u ^ q) ^ 2) * h2bar
    rw [← hc] at hc_root
    exact ha_noroot c (ι.injective (by simpa [map_add, map_pow, map_mul, map_one] using hc_root))
  have huq2_ne_uq : (u ^ q) ^ q ≠ u ^ q := by
    intro h
    have hf : frobAlgHom F (u ^ q) = u ^ q := h
    obtain ⟨c, hc⟩ := (frob_fix_iff_mem_range _).mp hf
    have hcr := huq_root
    rw [← hc] at hcr
    exact ha_noroot c (ι.injective (by simpa [map_add, map_pow, map_mul, map_one] using hcr))
  have htr0 : u + u ^ q + (u ^ q) ^ q = 0 := by
    have h1 : (u ^ q) ^ 2 + u ^ q * u + u ^ 2 + ι a = 0 := by
      have hdiff : (u ^ q - u) * ((u ^ q) ^ 2 + u ^ q * u + u ^ 2 + ι a) = 0 := by
        linear_combination huq_root - hu_eq
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr huf_ne)
    have h2' : ((u ^ q) ^ q) ^ 2 + (u ^ q) ^ q * u + u ^ 2 + ι a = 0 := by
      have hdiff : ((u ^ q) ^ q - u) * (((u ^ q) ^ q) ^ 2 + (u ^ q) ^ q * u + u ^ 2 + ι a) = 0 := by
        linear_combination huq2_root - hu_eq
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr huq2_ne_u)
    have hdiff2 : ((u ^ q) ^ q - u ^ q) * ((u ^ q) ^ q + u ^ q + u) = 0 := by
      linear_combination h2' - h1
    have h0 := (mul_eq_zero.mp hdiff2).resolve_left (sub_ne_zero.mpr huq2_ne_uq)
    linear_combination h0
  have hnorm1 : u * u ^ q * (u ^ q) ^ q = 1 := by
    have h1 : (u ^ q) ^ 2 + u ^ q * u + u ^ 2 + ι a = 0 := by
      have hdiff : (u ^ q - u) * ((u ^ q) ^ 2 + u ^ q * u + u ^ 2 + ι a) = 0 := by
        linear_combination huq_root - hu_eq
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr huf_ne)
    have huq2_eq : (u ^ q) ^ q = u + u ^ q := by linear_combination htr0 - (u + u ^ q) * h2bar
    rw [huq2_eq]
    linear_combination -hu_eq + u * h1
  -- Step 4: Set x = u⁻¹, y = x^2 * x^q; check P0 = (x, y) in E_3(Fbar) and frob(P0) = P0 + T3!
  let x := u⁻¹
  have hx0 : x ≠ 0 := inv_ne_zero hu0
  have hxq_ne : x ^ q ≠ 0 := pow_ne_zero q hx0
  have hxq2_eq : (x ^ q) ^ q = (x * x ^ q)⁻¹ := by
    have hmul : x * x ^ q * (x ^ q) ^ q = 1 := by
      have h1 : x ^ q = (u ^ q)⁻¹ := inv_pow u q
      have h2' : (x ^ q) ^ q = ((u ^ q) ^ q)⁻¹ := by rw [h1, inv_pow]
      rw [h2', h1]
      have : (u * u ^ q * (u ^ q) ^ q)⁻¹ = 1 := by rw [hnorm1, inv_one]
      simpa [x, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using this
    exact (inv_eq_of_mul_eq_one_right hmul).symm
  let y := x ^ 2 * x ^ q
  have hP0_eq : (E3K Fbar).Equation x y := by
    rw [E3K_eq_iff]
    dsimp [y]
    have htr_inv : x⁻¹ + (x ^ q)⁻¹ + ((x ^ q) ^ q)⁻¹ = 0 := by
      have h1 : x⁻¹ = u := inv_inv u
      have h2' : (x ^ q)⁻¹ = u ^ q := by dsimp [x]; rw [inv_pow, inv_inv]
      have h3' : ((x ^ q) ^ q)⁻¹ = (u ^ q) ^ q := by dsimp [x]; rw [inv_pow, inv_pow, inv_inv]
      rw [h1, h2', h3']; exact htr0
    rw [hxq2_eq] at htr_inv
    rw [inv_inv (x * x ^ q)] at htr_inv
    have halg : ∀ t s : Fbar, t ≠ 0 → s ≠ 0 →
        (t ^ 2 * s) ^ 2 + t ^ 2 * s + t ^ 3 = t ^ 3 * s * (t⁻¹ + s⁻¹ + t * s) := by
      intro t s ht hs
      rw [mul_add, mul_add]
      have h1 : t ^ 3 * s * t⁻¹ = t ^ 2 * s := by
        calc t ^ 3 * s * t⁻¹ = t ^ 2 * s * (t * t⁻¹) := by ring
          _ = t ^ 2 * s := by rw [mul_inv_cancel₀ ht, mul_one]
      have h2' : t ^ 3 * s * s⁻¹ = t ^ 3 := by rw [mul_assoc, mul_inv_cancel₀ hs, mul_one]
      rw [h1, h2']; ring
    have hmul : (x ^ 2 * x ^ q) ^ 2 + x ^ 2 * x ^ q + x ^ 3 = 0 := by
      rw [halg x (x ^ q) hx0 hxq_ne, htr_inv, mul_zero]
    linear_combination hmul - x ^ 3 * h2bar
  let P0 : (E3K Fbar).Point := WeierstrassCurve.Affine.Point.mk hP0_eq
  refine ⟨P0, ?_⟩
  obtain ⟨hP', hadd⟩ := E3K_add_T3 h2bar (WeierstrassCurve.Affine.equation_iff_nonsingular.mp hP0_eq) hx0
  dsimp only [P0, WeierstrassCurve.Affine.Point.mk]
  rw [WeierstrassCurve.Affine.Point.map_some, hadd]
  congr 1
  · change x ^ q = (x ^ 2 * x ^ q) / x ^ 2
    exact (mul_div_cancel_left₀ (x ^ q) (pow_ne_zero 2 hx0)).symm
  · change (x ^ 2 * x ^ q) ^ q = x ^ 2 * x ^ q / x ^ 3
    rw [mul_pow, ← pow_mul, mul_comm 2 q, pow_mul, hxq2_eq]
    have halg2 : ∀ t s : Fbar, t ≠ 0 → s ≠ 0 → s ^ 2 * (t * s)⁻¹ = t ^ 2 * s / t ^ 3 := by
      intro t s ht hs
      rw [mul_inv_rev, div_eq_mul_inv]
      have h1 : s ^ 2 * (s⁻¹ * t⁻¹) = s * t⁻¹ := by
        calc s ^ 2 * (s⁻¹ * t⁻¹) = s * (s * s⁻¹) * t⁻¹ := by ring
          _ = s * t⁻¹ := by rw [mul_inv_cancel₀ hs, mul_one]
      have h2' : t ^ 2 * s * (t ^ 3)⁻¹ = s * t⁻¹ := by
        calc t ^ 2 * s * (t ^ 3)⁻¹ = s * (t ^ 2 * (t ^ 2 * t)⁻¹) := by ring
          _ = s * (t ^ 2 * ((t ^ 2)⁻¹ * t⁻¹)) := by rw [mul_inv_rev, mul_comm t⁻¹]
          _ = s * ((t ^ 2 * (t ^ 2)⁻¹) * t⁻¹) := by ring
          _ = s * t⁻¹ := by rw [mul_inv_cancel₀ (pow_ne_zero 2 ht), one_mul]
      rw [h1, h2']
    exact halg2 x (x ^ q) hx0 hxq_ne

private lemma frob_E3_fix_coords {F : Type} [Field F] [Fintype F]
    {x y : AlgebraicClosure F} {hxy : (E3K (AlgebraicClosure F)).Nonsingular x y}
    (hP : WeierstrassCurve.Affine.Point.map ((frobAlgHom F).restrictScalars ℤ)
        (WeierstrassCurve.Affine.Point.some x y hxy) =
      WeierstrassCurve.Affine.Point.some x y hxy) :
    frobAlgHom F x = x ∧ frobAlgHom F y = y := by
  rw [WeierstrassCurve.Affine.Point.map_some] at hP
  exact ⟨by injection hP, by injection hP⟩

private lemma frob_E3_tw_coords {F : Type} [Field F] [Fintype F]
    {ω : AlgebraicClosure F} (hω : ω ^ 2 + ω + 1 = 0)
    (j : Fin 3) {x y : AlgebraicClosure F} {hxy : (E3K (AlgebraicClosure F)).Nonsingular x y}
    (hQ : WeierstrassCurve.Affine.Point.map ((frobAlgHom F).restrictScalars ℤ)
        (WeierstrassCurve.Affine.Point.some x y hxy) =
      (alpha3 (AlgebraicClosure F) ω hω)^[j] (WeierstrassCurve.Affine.Point.some x y hxy)) :
    frobAlgHom F x = ω ^ (j : ℕ) * x ∧ frobAlgHom F y = y := by
  rw [WeierstrassCurve.Affine.Point.map_some] at hQ
  fin_cases j
  · dsimp only [Function.iterate_zero, id_eq] at hQ
    exact ⟨by simp; injection hQ, by injection hQ⟩
  · dsimp only [Function.iterate_one, alpha3] at hQ
    exact ⟨by simp; injection hQ, by injection hQ⟩
  · dsimp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, alpha3] at hQ
    have hx : frobAlgHom F x = ω * (ω * x) := by injection hQ
    have hy : frobAlgHom F y = y := by injection hQ
    exact ⟨by rw [hx]; ring, hy⟩

private lemma card_S3FrobPts {F : Type} [Field F] [Fintype F]
    (h2 : (2 : F) = 0) (ω : F) (hω : ω ^ 2 + ω + 1 = 0) :
    Nat.card (S3FrobPts F ω hω) = (Fintype.card F + 1) * Nat.card (E3K F).Point := by
  let q := Fintype.card F
  let Fbar := AlgebraicClosure F
  let ι := algebraMap F Fbar
  have h2bar : (2 : Fbar) = 0 := by rw [← map_ofNat ι 2, h2, map_zero]
  have hωbar : ι ω ^ 2 + ι ω + 1 = 0 := by
    simpa [map_add, map_pow, map_one] using congrArg ι hω
  have : (E3K F).IsElliptic := E3K_isElliptic h2
  have : (E3K Fbar).IsElliptic := E3K_isElliptic h2bar
  let fE : (E3K Fbar).Point →+ (E3K Fbar).Point :=
    WeierstrassCurve.Affine.Point.map ((frobAlgHom F).restrictScalars ℤ)
  let α : (E3K Fbar).Point → (E3K Fbar).Point := alpha3 Fbar (ι ω) hωbar
  let FixP := { P : (E3K Fbar).Point // fE P = P }
  let Tw1P := { P : (E3K Fbar).Point // fE P = P + T3 Fbar }
  let Tw2P := { P : (E3K Fbar).Point // fE P = P + T3 Fbar + T3 Fbar }
  let Tw1Q := { Q : (E3K Fbar).Point // fE Q = α Q }
  let Tw2Q := { Q : (E3K Fbar).Point // fE Q = α (α Q) }
  -- FixP ≃ (E3K F).Point
  have hFix_equiv : FixP ≃ (E3K F).Point :=
    { toFun := fun ⟨P, hP⟩ =>
        match P, hP with
        | .zero, _ => .zero
        | .some x y hxy, hP =>
          let xF := Classical.choose ((frob_fix_iff_mem_range x).mp (frob_E3_fix_coords hP).1)
          let yF := Classical.choose ((frob_fix_iff_mem_range y).mp (frob_E3_fix_coords hP).2)
          WeierstrassCurve.Affine.Point.mk (show (E3K F).Equation xF yF by
            rw [E3K_eq_iff]; apply ι.injective
            have hxF : ι xF = x := Classical.choose_spec ((frob_fix_iff_mem_range x).mp (frob_E3_fix_coords hP).1)
            have hyF : ι yF = y := Classical.choose_spec ((frob_fix_iff_mem_range y).mp (frob_E3_fix_coords hP).2)
            simpa [map_pow, map_add, hxF, hyF] using (E3K_eq_iff x y).mp hxy.1)
      invFun := fun P =>
        ⟨WeierstrassCurve.Affine.Point.map (Algebra.ofId F Fbar |>.restrictScalars ℤ) P, by
          rcases P with _ | ⟨x, y, hxy⟩
          · rfl
          · dsimp only [fE]
            rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]
            congr 1 <;> exact (frobAlgHom F).commutes _⟩
      left_inv := fun ⟨P, hP⟩ => by
        apply Subtype.ext
        rcases P with _ | ⟨x, y, hxy⟩
        · rfl
        · dsimp only [WeierstrassCurve.Affine.Point.mk]
          rw [WeierstrassCurve.Affine.Point.map_some]
          congr 1
          · exact Classical.choose_spec ((frob_fix_iff_mem_range x).mp (frob_E3_fix_coords hP).1)
          · exact Classical.choose_spec ((frob_fix_iff_mem_range y).mp (frob_E3_fix_coords hP).2)
      right_inv := fun P => by
        rcases P with _ | ⟨x, y, hxy⟩
        · rfl
        · dsimp only
          simp only [WeierstrassCurve.Affine.Point.map_some]
          dsimp only [WeierstrassCurve.Affine.Point.mk]
          congr 1
          · exact ι.injective (Classical.choose_spec ((frob_fix_iff_mem_range (ι x)).mp ((frobAlgHom F).commutes x)))
          · exact ι.injective (Classical.choose_spec ((frob_fix_iff_mem_range (ι y)).mp ((frobAlgHom F).commutes y))) }
  have : Finite (E3K F).Point := by
    have he := (E3K F).pointEquiv
    have : Finite (WithZero { xy : F × F // (E3K F).Equation xy.1 xy.2 }) :=
      inferInstanceAs (Finite (Option { xy : F × F // (E3K F).Equation xy.1 xy.2 }))
    exact Finite.of_equiv _ he.symm
  have : Finite FixP := Finite.of_equiv _ hFix_equiv.symm
  obtain ⟨P0, hP0⟩ := exists_P0_E3 h2 ω hω
  change fE P0 = P0 + T3 Fbar at hP0
  have hTw1P_equiv : Tw1P ≃ FixP :=
    { toFun := fun ⟨P, hP⟩ => ⟨P - P0, by rw [map_sub, hP, hP0]; abel⟩
      invFun := fun ⟨P, hP⟩ => ⟨P + P0, by rw [map_add, hP, hP0]; abel⟩
      left_inv := fun ⟨P, _⟩ => Subtype.ext (sub_add_cancel P P0)
      right_inv := fun ⟨P, _⟩ => Subtype.ext (add_sub_cancel_right P P0) }
  have hTw2P_equiv : Tw2P ≃ FixP :=
    { toFun := fun ⟨P, hP⟩ => ⟨P + P0, by
        rw [map_add, hP, hP0]
        calc P + T3 Fbar + T3 Fbar + (P0 + T3 Fbar) = P + P0 + (T3 Fbar + T3 Fbar + T3 Fbar) := by abel
          _ = P + P0 := by rw [T3_order3, add_zero]⟩
      invFun := fun ⟨P, hP⟩ => ⟨P - P0, by
        rw [map_sub, hP, hP0]
        have hneg : -T3 Fbar = T3 Fbar + T3 Fbar := (eq_neg_of_add_eq_zero_left (T3_order3 Fbar)).symm
        calc P - (P0 + T3 Fbar) = P - P0 + (-T3 Fbar) := by abel
          _ = P - P0 + T3 Fbar + T3 Fbar := by rw [hneg]; abel⟩
      left_inv := fun ⟨P, _⟩ => Subtype.ext (add_sub_cancel_right P P0)
      right_inv := fun ⟨P, _⟩ => Subtype.ext (sub_add_cancel P P0) }
  have : Finite Tw1P := Finite.of_equiv _ hTw1P_equiv.symm
  have : Finite Tw2P := Finite.of_equiv _ hTw2P_equiv.symm
  -- Fiber decomposition for Tw1Q and Tw2Q: for each y in F, sum of counts of x^3 = y^2 + y with x^q = ω^j x is 3!
  have ⟨hω0, hω1, hω3, _⟩ := char2_omega_props h2 ω hω
  have hωbar0 : ι ω ≠ 0 := fun h0 => hω0 (ι.injective (by simpa using h0))
  have hωbar1 : ι ω ≠ 1 := fun h1 => hω1 (ι.injective (by simpa using h1))
  have hωbar3 : ι ω ^ 3 = 1 := by linear_combination (ι ω - 1) * hωbar
  have hωbar2_ne_1 : ι ω ^ 2 ≠ 1 := fun h => hωbar0 (by linear_combination hωbar - h - h2bar)
  have hωbar2_ne_ω : ι ω ^ 2 ≠ ι ω := fun h =>
    (mul_eq_zero.mp (show ι ω * (ι ω - 1) = 0 by linear_combination h)).elim hωbar0
      (fun h' => hωbar1 (sub_eq_zero.mp h'))
  let FibQ (j : Fin 3) (yF : F) :=
    { x : Fbar // x ^ 3 = ι (yF ^ 2 + yF) ∧ frobAlgHom F x = (ι ω) ^ (j : ℕ) * x }
  have hFibQ_sum : ∀ yF : F,
      (∀ j : Fin 3, Finite (FibQ j yF)) ∧
      Nat.card (FibQ 0 yF) + Nat.card (FibQ 1 yF) + Nat.card (FibQ 2 yF) = 3 := by
    intro yF
    let c := yF ^ 2 + yF
    by_cases hc : c = 0
    · have huniq : ∀ j : Fin 3, FibQ j yF ≃ Unit := fun j =>
        { toFun := fun _ => ()
          invFun := fun _ => ⟨0, by simp [c, hc], by simp⟩
          left_inv := fun ⟨x, hx, _⟩ => Subtype.ext (Eq.symm (by simpa [c, hc] using hx))
          right_inv := fun _ => rfl }
      have hfin : ∀ j : Fin 3, Finite (FibQ j yF) := fun j => Finite.of_equiv _ (huniq j).symm
      refine ⟨hfin, ?_⟩
      simp only [Nat.card_congr (huniq 0), Nat.card_congr (huniq 1), Nat.card_congr (huniq 2),
        Nat.card_unique]
    · obtain ⟨r, hr⟩ := exists_cbrt_algClosed (ι c)
      have hr0 : r ≠ 0 := fun h0 => hc (ι.injective (by rw [← hr, h0, zero_pow (by decide), map_zero]))
      have hratio : frobAlgHom F r = r ∨ frobAlgHom F r = ι ω * r ∨ frobAlgHom F r = ι ω ^ 2 * r := by
        have hfac : (frobAlgHom F r - r) * (frobAlgHom F r - ι ω * r) * (frobAlgHom F r - ι ω ^ 2 * r) = 0 := by
          have hcub : (frobAlgHom F r) ^ 3 = r ^ 3 := by rw [← map_pow, hr, (frobAlgHom F).commutes c]
          linear_combination hcub - (frobAlgHom F r) ^ 2 * r * hωbar +
            frobAlgHom F r * ι ω * r ^ 2 * hωbar - (ι ω - 1) * r ^ 3 * hωbar
        rcases mul_eq_zero.mp hfac with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2'
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (Or.inl (sub_eq_zero.mp h2'))
        · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
      -- Helper: if frob r = (ι ω)^k * r, then FibQ k has size 3 and FibQ j (j ≠ k) is empty!
      have hcase : ∀ k : Fin 3, frobAlgHom F r = (ι ω) ^ (k : ℕ) * r →
          (∀ j : Fin 3, Finite (FibQ j yF)) ∧
          Nat.card (FibQ 0 yF) + Nat.card (FibQ 1 yF) + Nat.card (FibQ 2 yF) = 3 := by
        intro k hfk
        have hall_eq : ∀ x : Fbar, x ^ 3 = ι c → frobAlgHom F x = (ι ω) ^ (k : ℕ) * x := by
          intro x hx
          have hfac : (x - r) * (x - ι ω * r) * (x - ι ω ^ 2 * r) = 0 := by
            linear_combination hx - hr - x ^ 2 * r * hωbar + x * ι ω * r ^ 2 * hωbar - (ι ω - 1) * r ^ 3 * hωbar
          rcases mul_eq_zero.mp hfac with h12 | h3
          · rcases mul_eq_zero.mp h12 with h1 | h2'
            · rw [sub_eq_zero.mp h1]; exact hfk
            · rw [sub_eq_zero.mp h2', map_mul, (frobAlgHom F).commutes ω, hfk]; ring
          · rw [sub_eq_zero.mp h3, map_mul, map_pow, (frobAlgHom F).commutes ω, hfk]; ring
        have hcard_k : FibQ k yF ≃ Fin 3 :=
          { toFun := fun ⟨x, _⟩ => if x = r then 0 else if x = ι ω * r then 1 else 2
            invFun := fun i =>
              match i with
              | ⟨0, _⟩ => ⟨r, hr, hfk⟩
              | ⟨1, _⟩ => ⟨ι ω * r, by rw [mul_pow, hωbar3, one_mul, hr],
                  hall_eq _ (by rw [mul_pow, hωbar3, one_mul, hr])⟩
              | ⟨2, _⟩ => ⟨ι ω ^ 2 * r,
                  by rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, hωbar3, one_pow, one_mul, hr],
                  hall_eq _ (by rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, hωbar3, one_pow, one_mul, hr])⟩
            left_inv := fun ⟨x, hx, _⟩ => by
              have hfac : (x - r) * (x - ι ω * r) * (x - ι ω ^ 2 * r) = 0 := by
                linear_combination hx - hr - x ^ 2 * r * hωbar + x * ι ω * r ^ 2 * hωbar - (ι ω - 1) * r ^ 3 * hωbar
              rcases mul_eq_zero.mp hfac with h12 | h3
              · rcases mul_eq_zero.mp h12 with h1 | h2'
                · have h' := sub_eq_zero.mp h1; subst h'; simp
                · have h' := sub_eq_zero.mp h2'; subst h'
                  have hne : ι ω * r ≠ r := fun h => hωbar1 (mul_right_cancel₀ hr0 (by simpa using h))
                  simp [hne]
              · have h' := sub_eq_zero.mp h3; subst h'
                have hne1 : ι ω ^ 2 * r ≠ r := fun h => hωbar2_ne_1 (mul_right_cancel₀ hr0 (by simpa using h))
                have hne2 : ι ω ^ 2 * r ≠ ι ω * r := fun h => hωbar2_ne_ω (mul_right_cancel₀ hr0 h)
                simp [hne1, hne2]
            right_inv := fun i => by
              fin_cases i
              · simp
              · have hne : ι ω * r ≠ r := fun h => hωbar1 (mul_right_cancel₀ hr0 (by simpa using h))
                simp [hne]
              · have hne1 : ι ω ^ 2 * r ≠ r := fun h => hωbar2_ne_1 (mul_right_cancel₀ hr0 (by simpa using h))
                have hne2 : ι ω ^ 2 * r ≠ ι ω * r := fun h => hωbar2_ne_ω (mul_right_cancel₀ hr0 h)
                simp [hne1, hne2] }
        have hemp_ne : ∀ j : Fin 3, j ≠ k → IsEmpty (FibQ j yF) := fun j hjk =>
          ⟨fun ⟨x, hx, hfx⟩ => by
            have hx0 : x ≠ 0 := fun h0 => hc (ι.injective (by rw [← hx, h0, zero_pow (by decide), map_zero]))
            have heq := (hall_eq x hx).symm.trans hfx
            have hpow : (ι ω) ^ (k : ℕ) = (ι ω) ^ (j : ℕ) := mul_right_cancel₀ hx0 heq
            fin_cases j <;> fin_cases k <;> simp_all [hωbar1, hωbar1.symm, hωbar2_ne_1, hωbar2_ne_1.symm,
              hωbar2_ne_ω, hωbar2_ne_ω.symm]⟩
        have hfin : ∀ j : Fin 3, Finite (FibQ j yF) := fun j =>
          if h : j = k then h ▸ Finite.of_equiv _ hcard_k.symm
          else letI : IsEmpty (FibQ j yF) := hemp_ne j h; inferInstance
        have hcard_zero : ∀ j : Fin 3, j ≠ k → Nat.card (FibQ j yF) = 0 := fun j hj => by
          letI : IsEmpty (FibQ j yF) := hemp_ne j hj
          letI : Fintype (FibQ j yF) := Fintype.ofIsEmpty
          rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
        have hcard3 : Nat.card (FibQ k yF) = 3 := by
          rw [Nat.card_congr hcard_k, Nat.card_eq_fintype_card, Fintype.card_fin]
        refine ⟨hfin, ?_⟩
        fin_cases k
        · change Nat.card (FibQ 0 yF) = 3 at hcard3
          rw [hcard3, hcard_zero 1 (by decide), hcard_zero 2 (by decide)]
        · change Nat.card (FibQ 1 yF) = 3 at hcard3
          rw [hcard_zero 0 (by decide), hcard3, hcard_zero 2 (by decide)]
        · change Nat.card (FibQ 2 yF) = 3 at hcard3
          rw [hcard_zero 0 (by decide), hcard_zero 1 (by decide), hcard3]
      rcases hratio with h0 | h1 | h2'
      · exact hcase 0 (by simpa using h0)
      · exact hcase 1 (by simpa using h1)
      · exact hcase 2 (by simpa using h2')
  have : ∀ j : Fin 3, ∀ yF : F, Finite (FibQ j yF) := fun j yF => (hFibQ_sum yF).1 j
  -- Equivs for FixP, Tw1Q, Tw2Q with Option (Σ yF : F, FibQ j yF)
  have hQ_equiv : ∀ j : Fin 3,
      { Q : (E3K Fbar).Point // fE Q = α^[j] Q } ≃ Option (Σ yF : F, FibQ j yF) := fun j =>
    { toFun := fun ⟨Q, hQ⟩ =>
        match Q, hQ with
        | .zero, _ => none
        | .some x y hxy, hQ =>
          let yF := Classical.choose ((frob_fix_iff_mem_range y).mp (frob_E3_tw_coords hωbar j hQ).2)
          some ⟨yF, ⟨x, by
            have hyF : ι yF = y := Classical.choose_spec ((frob_fix_iff_mem_range y).mp (frob_E3_tw_coords hωbar j hQ).2)
            have heq := (E3K_eq_iff x y).mp hxy.1
            simpa [map_add, map_pow, hyF] using heq.symm, (frob_E3_tw_coords hωbar j hQ).1⟩⟩
      invFun := fun o =>
        match o with
        | none => ⟨0, by fin_cases j <;> rfl⟩
        | some ⟨yF, ⟨x, hx3, hfx⟩⟩ =>
          have hEq : (E3K Fbar).Equation x (ι yF) := by
            rw [E3K_eq_iff]; simpa [map_add, map_pow] using hx3.symm
          ⟨WeierstrassCurve.Affine.Point.mk hEq, by
            dsimp only [fE, α, WeierstrassCurve.Affine.Point.mk]
            rw [WeierstrassCurve.Affine.Point.map_some]
            fin_cases j
            · dsimp only [Function.iterate_zero, id_eq]
              congr 1
              · simpa using hfx
              · exact (frobAlgHom F).commutes yF
            · dsimp only [Function.iterate_one, alpha3]
              congr 1
              · simpa using hfx
              · exact (frobAlgHom F).commutes yF
            · dsimp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, alpha3]
              congr 1
              · change frobAlgHom F x = ι ω * (ι ω * x)
                have hfx' : frobAlgHom F x = ι ω ^ 2 * x := by simpa using hfx
                rw [hfx']; ring
              · exact (frobAlgHom F).commutes yF⟩
      left_inv := fun ⟨Q, hQ⟩ => by
        apply Subtype.ext
        rcases Q with _ | ⟨x, y, hxy⟩
        · rfl
        · dsimp only [WeierstrassCurve.Affine.Point.mk]
          congr 1
          exact Classical.choose_spec ((frob_fix_iff_mem_range y).mp (frob_E3_tw_coords hωbar j hQ).2)
      right_inv := fun o => by
        rcases o with _ | ⟨yF, ⟨x, hx3, hfx⟩⟩
        · rfl
        · dsimp only [WeierstrassCurve.Affine.Point.mk]
          congr 1
          have hy : Classical.choose ((frob_fix_iff_mem_range (ι yF)).mp ((frobAlgHom F).commutes yF)) = yF :=
            ι.injective (Classical.choose_spec ((frob_fix_iff_mem_range (ι yF)).mp ((frobAlgHom F).commutes yF)))
          refine Sigma.ext hy ?_
          have h_eq : ∀ {y1 y2 : F} (h : y1 = y2) (p1 : FibQ j y1) (p2 : FibQ j y2),
              p1.1 = p2.1 → HEq p1 p2 := by
            rintro y1 _ rfl ⟨a, _⟩ ⟨b, _⟩ rfl; rfl
          exact h_eq hy _ _ rfl }
  have : Finite Tw1Q := Finite.of_equiv _ (hQ_equiv 1).symm
  have : Finite Tw2Q := Finite.of_equiv _ (hQ_equiv 2).symm
  have hQ_sum : Nat.card (E3K F).Point + Nat.card Tw1Q + Nat.card Tw2Q = 3 * (q + 1) := by
    have hcard_j : ∀ j : Fin 3,
        Nat.card { Q : (E3K Fbar).Point // fE Q = α^[j] Q } =
          1 + ∑ yF : F, Nat.card (FibQ j yF) := by
      intro j
      letI : ∀ yF : F, Fintype (FibQ j yF) := fun yF => Fintype.ofFinite _
      rw [Nat.card_congr (hQ_equiv j), Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
      have hce : ∀ yF : F, Fintype.card (FibQ j yF) = Nat.card (FibQ j yF) :=
        fun _ => (Nat.card_eq_fintype_card).symm
      simp_rw [hce]; omega
    have h0 : Nat.card (E3K F).Point = Nat.card { Q : (E3K Fbar).Point // fE Q = α^[(0 : Fin 3)] Q } :=
      (Nat.card_congr hFix_equiv).symm
    have h1 : Nat.card Tw1Q = Nat.card { Q : (E3K Fbar).Point // fE Q = α^[(1 : Fin 3)] Q } := rfl
    have h2' : Nat.card Tw2Q = Nat.card { Q : (E3K Fbar).Point // fE Q = α^[(2 : Fin 3)] Q } := rfl
    rw [h0, h1, h2', hcard_j 0, hcard_j 1, hcard_j 2]
    have hsum3 :
        (∑ yF : F, Nat.card (FibQ 0 yF)) + (∑ yF : F, Nat.card (FibQ 1 yF)) +
          (∑ yF : F, Nat.card (FibQ 2 yF)) = 3 * q := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hstep : ∀ yF ∈ (Finset.univ : Finset F),
          Nat.card (FibQ 0 yF) + Nat.card (FibQ 1 yF) + Nat.card (FibQ 2 yF) = 3 :=
        fun yF _ => (hFibQ_sum yF).2
      rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    omega
  -- Orbit counting bijection: S3FrobPts F ω hω × Fin 3 ≃ (FixP × FixP) ⊕ (Tw1P × Tw1Q) ⊕ (Tw2P × Tw2Q)
  let σ := sigma3 Fbar (ι ω) hωbar
  have hσ3 : ∀ PQ, σ (σ (σ PQ)) = PQ := fun PQ => (sigma3_free_order3 (ι ω) hωbar PQ).2
  have hσ_ne1 : ∀ PQ, σ PQ ≠ PQ := fun PQ => (sigma3_free_order3 (ι ω) hωbar PQ).1
  have hσ_ne2 : ∀ PQ, σ (σ PQ) ≠ PQ := fun PQ h =>
    hσ_ne1 (σ (σ PQ)) ((hσ3 PQ).trans h.symm)
  have hσ_ne12 : ∀ PQ, σ (σ PQ) ≠ σ PQ := fun PQ h => hσ_ne1 (σ PQ) h
  have hσ_iter : ∀ (k : Fin 3) (PQ : _), (S3OrbitSetoid Fbar (ι ω) hωbar).r (σ^[k] PQ) PQ := by
    intro k PQ
    rw [eqvGen_sigma3_iff]
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hσ3 PQ).symm)
    · exact Or.inr (Or.inl (hσ3 PQ).symm)
  have horbit_equiv :
      S3FrobPts F ω hω × Fin 3 ≃ (FixP × FixP) ⊕ ((Tw1P × Tw1Q) ⊕ (Tw2P × Tw2Q)) :=
    { toFun := fun ⟨⟨o, ho⟩, k⟩ =>
        let PQ := σ^[k] (Quotient.out o)
        have hmk : Quotient.mk (S3OrbitSetoid Fbar (ι ω) hωbar) PQ = o :=
          (Quotient.sound (hσ_iter k (Quotient.out o))).trans (Quotient.out_eq o)
        have hfrob_rel : (S3OrbitSetoid Fbar (ι ω) hωbar).r (frobE3Prod F PQ) PQ := by
          apply Quotient.exact
          have := ho; rw [← hmk] at this; exact this
        if h0 : frobE3Prod F PQ = PQ then
          Sum.inl (⟨PQ.1, congrArg Prod.fst h0⟩, ⟨PQ.2, congrArg Prod.snd h0⟩)
        else if h1 : frobE3Prod F PQ = σ PQ then
          Sum.inr (Sum.inl (⟨PQ.1, congrArg Prod.fst h1⟩, ⟨PQ.2, congrArg Prod.snd h1⟩))
        else
          have h2' : frobE3Prod F PQ = σ (σ PQ) := by
            rcases (eqvGen_sigma3_iff (ι ω) hωbar _ _).mp hfrob_rel with ha | hb | hc
            · exact (h0 ha).elim
            · change PQ = σ (frobE3Prod F PQ) at hb
              rw [← hσ3 (frobE3Prod F PQ), ← hb]
            · exfalso; apply h1
              change PQ = σ (σ (frobE3Prod F PQ)) at hc
              rw [← hσ3 (frobE3Prod F PQ), ← hc]
          Sum.inr (Sum.inr (⟨PQ.1, congrArg Prod.fst h2'⟩, ⟨PQ.2, congrArg Prod.snd h2'⟩))
      invFun := fun s =>
        let mkPair (PQ : (E3K Fbar).Point × (E3K Fbar).Point)
            (ho : S3FrobAct F ω hω (Quotient.mk _ PQ) = Quotient.mk _ PQ) :
            S3FrobPts F ω hω × Fin 3 :=
          let o := Quotient.mk (S3OrbitSetoid Fbar (ι ω) hωbar) PQ
          (⟨o, ho⟩,
            if PQ = Quotient.out o then 0
            else if PQ = σ (Quotient.out o) then 1
            else 2)
        match s with
        | Sum.inl (⟨P, hP⟩, ⟨Q, hQ⟩) =>
          mkPair (P, Q) (Quotient.sound ((eqvGen_sigma3_iff _ _ _ _).mpr (Or.inl (Prod.ext hP hQ))))
        | Sum.inr (Sum.inl (⟨P, hP⟩, ⟨Q, hQ⟩)) =>
          mkPair (P, Q) (Quotient.sound ((eqvGen_sigma3_iff _ _ _ _).mpr
            (Or.inr (Or.inr (by
              change (P, Q) = σ (σ (frobE3Prod F (P, Q)))
              have h : frobE3Prod F (P, Q) = σ (P, Q) := Prod.ext hP hQ
              rw [h, hσ3 (P, Q)])))))
        | Sum.inr (Sum.inr (⟨P, hP⟩, ⟨Q, hQ⟩)) =>
          mkPair (P, Q) (Quotient.sound ((eqvGen_sigma3_iff _ _ _ _).mpr
            (Or.inr (Or.inl (by
              change (P, Q) = σ (frobE3Prod F (P, Q))
              have h : frobE3Prod F (P, Q) = σ (σ (P, Q)) := Prod.ext hP hQ
              rw [h, hσ3 (P, Q)])))))
      left_inv := fun ⟨⟨o, ho⟩, k⟩ => by
        dsimp only
        set PQ := σ^[k] (Quotient.out o)
        have hmk : Quotient.mk (S3OrbitSetoid Fbar (ι ω) hωbar) PQ = o :=
          (Quotient.sound (hσ_iter k (Quotient.out o))).trans (Quotient.out_eq o)
        have hk_rec : (if PQ = Quotient.out o then (0 : Fin 3)
            else if PQ = σ (Quotient.out o) then 1 else 2) = k := by
          fin_cases k
          · simp [PQ]
          · simp [PQ, hσ_ne1]
          · simp [PQ, hσ_ne2, hσ_ne12]
        have hif : (if PQ = Quotient.out (Quotient.mk (S3OrbitSetoid Fbar (ι ω) hωbar) PQ) then (0 : Fin 3)
            else if PQ = σ (Quotient.out (Quotient.mk (S3OrbitSetoid Fbar (ι ω) hωbar) PQ)) then 1
            else 2) = k := by
          simp only [hmk]; exact hk_rec
        by_cases h0 : frobE3Prod F PQ = PQ
        · rw [dif_pos h0]; dsimp only
          exact Prod.ext (Subtype.ext hmk) hif
        · rw [dif_neg h0]
          by_cases h1 : frobE3Prod F PQ = σ PQ
          · rw [dif_pos h1]; dsimp only
            exact Prod.ext (Subtype.ext hmk) hif
          · rw [dif_neg h1]; dsimp only
            exact Prod.ext (Subtype.ext hmk) hif
      right_inv := fun s => by
        have hrec : ∀ PQ : (E3K Fbar).Point × (E3K Fbar).Point,
            let o := Quotient.mk (S3OrbitSetoid Fbar (ι ω) hωbar) PQ
            σ^[(if PQ = Quotient.out o then (0 : Fin 3)
              else if PQ = σ (Quotient.out o) then 1 else 2 : Fin 3)] (Quotient.out o) = PQ := by
          intro PQ
          dsimp
          set o := Quotient.mk (S3OrbitSetoid Fbar (ι ω) hωbar) PQ
          have hrel := Quotient.exact (Quotient.out_eq o)
          rcases (eqvGen_sigma3_iff (ι ω) hωbar (Quotient.out o) PQ).mp hrel with h0 | h1 | h2'
          · have hidx : (if PQ = Quotient.out o then (0 : Fin 3)
                else if PQ = σ (Quotient.out o) then 1 else 2) = 0 := if_pos h0.symm
            rw [hidx]; exact h0
          · have hidx : (if PQ = Quotient.out o then (0 : Fin 3)
                else if PQ = σ (Quotient.out o) then 1 else 2) = 1 := by
              rw [h1, if_neg (hσ_ne1 _), if_pos rfl]
            rw [hidx]; exact h1.symm
          · have hidx : (if PQ = Quotient.out o then (0 : Fin 3)
                else if PQ = σ (Quotient.out o) then 1 else 2) = 2 := by
              rw [h2', if_neg (hσ_ne2 _), if_neg (hσ_ne12 _)]
            rw [hidx]; exact h2'.symm
        rcases s with ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩ | ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩ | ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩
        · dsimp only
          set PQ' := σ^[(if (P, Q) = Quotient.out (Quotient.mk (S3OrbitSetoid Fbar (ι ω) hωbar) (P, Q))
            then (0 : Fin 3)
            else if (P, Q) = σ (Quotient.out (Quotient.mk (S3OrbitSetoid Fbar (ι ω) hωbar) (P, Q)))
            then 1 else 2 : Fin 3)] (Quotient.out (Quotient.mk (S3OrbitSetoid Fbar (ι ω) hωbar) (P, Q)))
          have hr : PQ' = (P, Q) := hrec (P, Q)
          have h0 : frobE3Prod F PQ' = PQ' := by rw [hr]; exact Prod.ext hP hQ
          rw [dif_pos h0]
          exact congrArg Sum.inl (Prod.ext (Subtype.ext (congrArg Prod.fst hr))
            (Subtype.ext (congrArg Prod.snd hr)))
        · dsimp only
          set PQ' := σ^[(if (P, Q) = Quotient.out (Quotient.mk (S3OrbitSetoid Fbar (ι ω) hωbar) (P, Q))
            then (0 : Fin 3)
            else if (P, Q) = σ (Quotient.out (Quotient.mk (S3OrbitSetoid Fbar (ι ω) hωbar) (P, Q)))
            then 1 else 2 : Fin 3)] (Quotient.out (Quotient.mk (S3OrbitSetoid Fbar (ι ω) hωbar) (P, Q)))
          have hr : PQ' = (P, Q) := hrec (P, Q)
          have h1 : frobE3Prod F PQ' = σ PQ' := by rw [hr]; exact Prod.ext hP hQ
          have hn0 : frobE3Prod F PQ' ≠ PQ' := by rw [h1]; exact hσ_ne1 PQ'
          rw [dif_neg hn0, dif_pos h1]
          exact congrArg (fun x => Sum.inr (Sum.inl x))
            (Prod.ext (Subtype.ext (congrArg Prod.fst hr)) (Subtype.ext (congrArg Prod.snd hr)))
        · dsimp only
          set PQ' := σ^[(if (P, Q) = Quotient.out (Quotient.mk (S3OrbitSetoid Fbar (ι ω) hωbar) (P, Q))
            then (0 : Fin 3)
            else if (P, Q) = σ (Quotient.out (Quotient.mk (S3OrbitSetoid Fbar (ι ω) hωbar) (P, Q)))
            then 1 else 2 : Fin 3)] (Quotient.out (Quotient.mk (S3OrbitSetoid Fbar (ι ω) hωbar) (P, Q)))
          have hr : PQ' = (P, Q) := hrec (P, Q)
          have h2' : frobE3Prod F PQ' = σ (σ PQ') := by rw [hr]; exact Prod.ext hP hQ
          have hn0 : frobE3Prod F PQ' ≠ PQ' := by rw [h2']; exact hσ_ne2 PQ'
          have hn1 : frobE3Prod F PQ' ≠ σ PQ' := by rw [h2']; exact hσ_ne12 PQ'
          rw [dif_neg hn0, dif_neg hn1]
          exact congrArg (fun x => Sum.inr (Sum.inr x))
            (Prod.ext (Subtype.ext (congrArg Prod.fst hr)) (Subtype.ext (congrArg Prod.snd hr))) }
  have h3card : Nat.card (S3FrobPts F ω hω) * 3 =
      Nat.card (E3K F).Point * (Nat.card (E3K F).Point + Nat.card Tw1Q + Nat.card Tw2Q) := by
    have h := Nat.card_congr horbit_equiv
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin,
      Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_prod,
      Nat.card_congr hTw1P_equiv, Nat.card_congr hTw2P_equiv, Nat.card_congr hFix_equiv] at h
    rw [h]; ring
  have hmul3 : Nat.card (S3FrobPts F ω hω) * 3 = ((q + 1) * Nat.card (E3K F).Point) * 3 := by
    rw [h3card, hQ_sum]; ring
  exact Nat.eq_of_mul_eq_mul_right (by decide) hmul3

/-! ## Section 6: Literal l-Torsion, Hochschild-Serre Mod-l Cohomology, and Pi1H1 Isomorphisms -/

private lemma E2Tors_linearEquiv {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    Nonempty (E2Tors K ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2)) := by
  haveI : (E2K K).IsElliptic := E2K_isElliptic h2
  have h10 : (E2K K).Equation 1 0 := by rw [E2K_eq_iff]; ring
  have hm10 : (E2K K).Equation (-1) 0 := by rw [E2K_eq_iff]; ring
  let P1 : (E2K K).Point := WeierstrassCurve.Affine.Point.mk h10
  let Pm1 : (E2K K).Point := WeierstrassCurve.Affine.Point.mk hm10
  have hT2_2 : 2 • T2 K = 0 := (T2Tors K).2
  have hP1_2 : 2 • P1 = 0 := by
    rw [two_nsmul]
    exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by
      simp [E2K, E2, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.baseChange,
        WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine])
  have hPm1_2 : 2 • Pm1 = 0 := by
    rw [two_nsmul]
    exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by
      simp [E2K, E2, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.baseChange,
        WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine])
  have hP1_add_T2 : P1 + T2 K = Pm1 := by
    obtain ⟨h', hadd⟩ := E2K_add_T2 (WeierstrassCurve.Affine.equation_iff_nonsingular.mp h10) one_ne_zero
    change WeierstrassCurve.Affine.Point.some 1 0 _ + T2 K = WeierstrassCurve.Affine.Point.some (-1) 0 _
    rw [hadd]
    congr 1 <;> simp
  have h2tors_class : ∀ P : (E2K K).Point, 2 • P = 0 →
      P = 0 ∨ P = T2 K ∨ P = P1 ∨ P = Pm1 := by
    intro P hP
    rcases P with _ | ⟨x, y, hxy⟩
    · exact Or.inl rfl
    · have hsum : WeierstrassCurve.Affine.Point.some x y hxy +
          WeierstrassCurve.Affine.Point.some x y hxy = 0 := by
        simpa [two_nsmul] using hP
      have hy0 : y = 0 := by
        by_contra hyn
        have hne : ¬ (x = x ∧ y = (E2K K).negY x y) := by
          intro hc
          have hyneg : y = -y := by
            simpa [E2K, E2, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.baseChange,
              WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine] using hc.2
          have : (2 : K) * y = 0 := by linear_combination hyneg
          exact (mul_eq_zero.mp this).elim h2 hyn
        rw [WeierstrassCurve.Affine.Point.add_some hne] at hsum
        exact WeierstrassCurve.Affine.Point.some_ne_zero _ hsum
      have heq : y ^ 2 = x ^ 3 - x := (E2K_eq_iff x y).mp hxy.1
      rw [hy0] at heq
      have hfac : x * (x - 1) * (x + 1) = 0 := by linear_combination -heq
      rcases mul_eq_zero.mp hfac with h12 | h3
      · rcases mul_eq_zero.mp h12 with hx0 | hx1
        · right; left; subst hx0 hy0; rfl
        · right; right; left
          have hx1' := sub_eq_zero.mp hx1
          subst hx1' hy0; rfl
      · right; right; right
        have hxm1 := eq_neg_of_add_eq_zero_left h3
        subst hxm1 hy0; rfl
  let e1 : E2Tors K := T2Tors K
  let e2 : E2Tors K := ⟨P1, hP1_2⟩
  let toFun : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] E2Tors K :=
    LinearMap.coprod (LinearMap.toSpanSingleton (ZMod 2) (E2Tors K) e1)
      (LinearMap.toSpanSingleton (ZMod 2) (E2Tors K) e2)
  have hbij : Function.Bijective toFun := by
    have hinj : Function.Injective toFun := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨a, b⟩ hab
      have hval : (a • e1 + b • e2).1 = 0 := congrArg Subtype.val hab
      fin_cases a <;> fin_cases b
      · rfl
      · exfalso
        simp only [zero_smul, one_smul, zero_add, add_zero] at hval
        exact WeierstrassCurve.Affine.Point.some_ne_zero _ hval
      · exfalso
        simp only [zero_smul, one_smul, zero_add, add_zero] at hval
        exact T2_ne_zero K hval
      · exfalso
        simp only [one_smul] at hval
        change T2 K + P1 = 0 at hval
        rw [add_comm, hP1_add_T2] at hval
        exact WeierstrassCurve.Affine.Point.some_ne_zero _ hval
    have hsurj : Function.Surjective toFun := by
      rintro ⟨P, hP⟩
      rcases h2tors_class P hP with rfl | rfl | rfl | rfl
      · exact ⟨(0, 0), Subtype.ext (by simp [toFun]; rfl)⟩
      · exact ⟨(1, 0), Subtype.ext (by simp [toFun, e1, T2Tors])⟩
      · exact ⟨(0, 1), Subtype.ext (by simp [toFun, e2])⟩
      · exact ⟨(1, 1), Subtype.ext (by
          change (T2 K + P1) = Pm1
          rw [add_comm, hP1_add_T2])⟩
    exact ⟨hinj, hsurj⟩
  exact ⟨(LinearEquiv.ofBijective toFun hbij).symm⟩

private lemma E2pTors_linearEquiv {K : Type} [Field K] [IsAlgClosed K] (h2 : (2 : K) ≠ 0) :
    Nonempty (E2pTors K ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2)) := by
  have : (E2'K K).IsElliptic := E2'K_isElliptic h2
  obtain ⟨I, hI⟩ := exists_sqrt_algClosed (-1 : K)
  have hI0 : I ≠ 0 := fun h0 => by rw [h0] at hI; simp at hI
  have h2I0 : (2 : K) * I ≠ 0 := mul_ne_zero h2 hI0
  have h00 : (E2'K K).Equation 0 0 := by rw [E2'K_eq_iff]; ring
  have hp0 : (E2'K K).Equation (2 * I) 0 := by
    rw [E2'K_eq_iff]; linear_combination -8 * I * hI
  have hm0 : (E2'K K).Equation (-2 * I) 0 := by
    rw [E2'K_eq_iff]; linear_combination 8 * I * hI
  let Q0 : (E2'K K).Point := WeierstrassCurve.Affine.Point.mk h00
  let Q1 : (E2'K K).Point := WeierstrassCurve.Affine.Point.mk hp0
  let Q2 : (E2'K K).Point := WeierstrassCurve.Affine.Point.mk hm0
  have h2_zero : ∀ (x : K) (hx : (E2'K K).Equation x 0),
      2 • (WeierstrassCurve.Affine.Point.mk hx) = 0 := fun x hx => by
    rw [two_nsmul]
    exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by
      simp [E2'K, E2', WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.baseChange,
        WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine])
  have hQ0_add_Q1 : Q0 + Q1 = Q2 := by
    have hne : ¬ ((0 : K) = 2 * I ∧ (0 : K) = (E2'K K).negY (2 * I) 0) :=
      fun hc => h2I0 hc.1.symm
    change WeierstrassCurve.Affine.Point.some 0 0 _ + WeierstrassCurve.Affine.Point.some (2 * I) 0 _ =
      WeierstrassCurve.Affine.Point.some (-2 * I) 0 _
    rw [WeierstrassCurve.Affine.Point.add_some hne]
    have hsl : (E2'K K).slope 0 (2 * I) 0 0 = 0 := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne (Ne.symm h2I0)]; simp
    congr 1
    · rw [hsl]
      simp only [WeierstrassCurve.Affine.addX, E2'K, E2', WeierstrassCurve.Affine.baseChange,
        WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine, map_zero]
      ring
    · rw [hsl]
      simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.negAddY, E2'K, E2',
        WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map,
        WeierstrassCurve.toAffine, map_zero]
      ring
  have h2tors_class : ∀ Q : (E2'K K).Point, 2 • Q = 0 →
      Q = 0 ∨ Q = Q0 ∨ Q = Q1 ∨ Q = Q2 := by
    intro Q hQ
    rcases Q with _ | ⟨a, b, hab⟩
    · exact Or.inl rfl
    · have hsum : WeierstrassCurve.Affine.Point.some a b hab +
          WeierstrassCurve.Affine.Point.some a b hab = 0 := by simpa [two_nsmul] using hQ
      have hb0 : b = 0 := by
        by_contra hbn
        have hne : ¬ (a = a ∧ b = (E2'K K).negY a b) := by
          intro hc
          have hbneg : b = -b := by
            simpa [E2'K, E2', WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.baseChange,
              WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine] using hc.2
          exact (mul_eq_zero.mp (show (2 : K) * b = 0 by linear_combination hbneg)).elim h2 hbn
        rw [WeierstrassCurve.Affine.Point.add_some hne] at hsum
        exact WeierstrassCurve.Affine.Point.some_ne_zero _ hsum
      have heq : b ^ 2 = a ^ 3 + 4 * a := (E2'K_eq_iff a b).mp hab.1
      rw [hb0] at heq
      have hfac : a * (a - 2 * I) * (a + 2 * I) = 0 := by
        linear_combination -heq - 4 * a * hI
      rcases mul_eq_zero.mp hfac with h12 | h3
      · rcases mul_eq_zero.mp h12 with ha0 | ha1
        · right; left; subst ha0 hb0; rfl
        · right; right; left; have := sub_eq_zero.mp ha1; subst this hb0; rfl
      · right; right; right
        have ha2 : a = -2 * I := by linear_combination h3
        subst ha2 hb0; rfl
  let e1 : E2pTors K := ⟨Q0, h2_zero 0 h00⟩
  let e2 : E2pTors K := ⟨Q1, h2_zero (2 * I) hp0⟩
  let toFun : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] E2pTors K :=
    LinearMap.coprod (LinearMap.toSpanSingleton (ZMod 2) (E2pTors K) e1)
      (LinearMap.toSpanSingleton (ZMod 2) (E2pTors K) e2)
  have hbij : Function.Bijective toFun := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      rintro ⟨c1, c2⟩ hc
      have hval : (c1 • e1 + c2 • e2).1 = 0 := congrArg Subtype.val hc
      fin_cases c1 <;> fin_cases c2
      · rfl
      · exfalso
        simp only [zero_smul, one_smul, zero_add, add_zero] at hval
        exact WeierstrassCurve.Affine.Point.some_ne_zero _ hval
      · exfalso
        simp only [zero_smul, one_smul, zero_add, add_zero] at hval
        exact WeierstrassCurve.Affine.Point.some_ne_zero _ hval
      · exfalso
        simp only [one_smul] at hval
        change Q0 + Q1 = 0 at hval
        rw [hQ0_add_Q1] at hval
        exact WeierstrassCurve.Affine.Point.some_ne_zero _ hval
    · rintro ⟨Q, hQ⟩
      rcases h2tors_class Q hQ with rfl | rfl | rfl | rfl
      · exact ⟨(0, 0), Subtype.ext (by simp [toFun]; rfl)⟩
      · exact ⟨(1, 0), Subtype.ext (by simp [toFun, e1])⟩
      · exact ⟨(0, 1), Subtype.ext (by simp [toFun, e2])⟩
      · exact ⟨(1, 1), Subtype.ext (by change Q0 + Q1 = Q2; exact hQ0_add_Q1)⟩
  exact ⟨(LinearEquiv.ofBijective toFun hbij).symm⟩

private lemma S2H1_and_Pi1H1_2_equiv {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    Module.finrank (ZMod 2) (Dual2 (E2Tors K)) = 2 ∧
    Module.finrank (ZMod 2) (S2H1 K) = 4 ∧
    Nonempty (S2H1 K ≃ₗ[ZMod 2] Pi1H1_2) := by
  obtain ⟨eT⟩ := E2Tors_linearEquiv (K := K) h2
  letI : Fintype (E2Tors K) := Fintype.ofEquiv _ eT.toEquiv.symm
  have : (E2K K).IsElliptic := E2K_isElliptic h2
  have h10 : (E2K K).Equation 1 0 := by rw [E2K_eq_iff]; ring
  let P1 : (E2K K).Point := WeierstrassCurve.Affine.Point.mk h10
  have hP1_2 : 2 • P1 = 0 := by
    rw [two_nsmul]
    exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by
      simp [E2K, E2, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.baseChange,
        WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine])
  let e1 : E2Tors K := T2Tors K
  let e2 : E2Tors K := ⟨P1, hP1_2⟩
  -- Use explicit basis e1, e2 of E2Tors K
  let basisMap : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] E2Tors K :=
    LinearMap.coprod (LinearMap.toSpanSingleton (ZMod 2) (E2Tors K) e1)
      (LinearMap.toSpanSingleton (ZMod 2) (E2Tors K) e2)
  have hcard_T : Fintype.card (E2Tors K) = 4 := by
    rw [Fintype.card_congr eT.toEquiv, Fintype.card_prod, ZMod.card]
  have hbasis_inj : Function.Injective basisMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have hval : (a • e1 + b • e2).1 = 0 := congrArg Subtype.val hab
    have hm10 : (E2K K).Equation (-1) 0 := by rw [E2K_eq_iff]; ring
    have hP1_add_T2 : P1 + T2 K = WeierstrassCurve.Affine.Point.mk hm10 := by
      obtain ⟨h', hadd⟩ := E2K_add_T2 (WeierstrassCurve.Affine.equation_iff_nonsingular.mp h10) one_ne_zero
      change WeierstrassCurve.Affine.Point.some 1 0 _ + T2 K = WeierstrassCurve.Affine.Point.some (-1) 0 _
      rw [hadd]; congr 1 <;> simp
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      simp only [zero_smul, one_smul, zero_add, add_zero] at hval
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ hval
    · exfalso
      simp only [zero_smul, one_smul, zero_add, add_zero] at hval
      exact T2_ne_zero K hval
    · exfalso
      simp only [one_smul] at hval
      change T2 K + P1 = 0 at hval
      rw [add_comm, hP1_add_T2] at hval
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ hval
  have hbasis_bij : Function.Bijective basisMap :=
    (Fintype.bijective_iff_injective_and_card basisMap).mpr
      ⟨hbasis_inj, by rw [hcard_T, Fintype.card_prod, ZMod.card]⟩
  let eB : (ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] E2Tors K := LinearEquiv.ofBijective basisMap hbasis_bij
  have heB_10 : eB (1, 0) = T2Tors K := by simp [eB, basisMap, e1]
  have heB_01 : eB (0, 1) = e2 := by simp [eB, basisMap, e2]
  -- Dual2 (E2Tors K) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2)
  let eDual : Dual2 (E2Tors K) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    { toFun := fun φ => (φ (T2Tors K), φ e2)
      map_add' := fun φ ψ => rfl
      map_smul' := fun r φ => rfl
      invFun := fun ab =>
        (((LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)).smulRight ab.1) +
         ((LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)).smulRight ab.2)).comp eB.symm.toLinearMap
      left_inv := fun φ => by
        ext v
        obtain ⟨⟨a, b⟩, rfl⟩ := eB.surjective v
        have hv : eB (a, b) = a • T2Tors K + b • e2 := by
          have : (a, b) = a • (1, 0) + b • (0, 1) := by ext <;> simp
          rw [this, map_add, map_smul, map_smul, heB_10, heB_01]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
          LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          smul_eq_mul]
        rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      right_inv := fun ⟨a, b⟩ => by
        ext
        · change (eB.symm (T2Tors K)).1 * a + (eB.symm (T2Tors K)).2 * b = a
          rw [← heB_10, LinearEquiv.symm_apply_apply]; simp
        · change (eB.symm e2).1 * a + (eB.symm e2).2 * b = b
          rw [← heB_01, LinearEquiv.symm_apply_apply]; simp }
  have hfinDual : Module.finrank (ZMod 2) (Dual2 (E2Tors K)) = 2 := by
    rw [eDual.finrank_eq, Module.finrank_prod, Module.finrank_self]
  -- S2H1 K ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
  have hneg_eq : ∀ v : E2Tors K, -v = v := fun v => by
    have h2v : v + v = 0 := Subtype.ext (by change v.1 + v.1 = 0; simpa [two_nsmul] using v.2)
    exact (eq_neg_of_add_eq_zero_left h2v).symm
  let eS2 : S2H1 K ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) :=
    { toFun := fun ⟨c, ⟨⟨φ1, φ2⟩, _⟩⟩ => (c, φ1 e2, φ2 (T2Tors K), φ2 e2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun ⟨c, a, d1, d2⟩ =>
        (c, ⟨(eDual.symm (0, a), eDual.symm (d1, d2)),
          ⟨fun v => by rw [hneg_eq v], by
            have := eDual.apply_symm_apply (0, a)
            exact congrArg Prod.fst this⟩⟩)
      left_inv := fun ⟨c, ⟨⟨φ1, φ2⟩, hinv, hT0⟩⟩ => by
        dsimp only
        refine Prod.ext rfl ?_
        apply Subtype.ext
        apply Prod.ext
        · apply eDual.injective
          rw [eDual.apply_symm_apply]
          exact Prod.ext hT0.symm rfl
        · apply eDual.injective
          rw [eDual.apply_symm_apply]
          rfl
      right_inv := fun ⟨c, a, d1, d2⟩ => by
        have h1 := eDual.apply_symm_apply (0, a)
        have h2' := eDual.apply_symm_apply (d1, d2)
        refine Prod.ext rfl (Prod.ext (congrArg Prod.snd h1)
          (Prod.ext (congrArg Prod.fst h2') (congrArg Prod.snd h2'))) }
  have hfinS2 : Module.finrank (ZMod 2) (S2H1 K) = 4 := by
    rw [eS2.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_self]
  -- Pi1H1_2 ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
  let mkHom2 : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) → Pi1H1_2 := fun ⟨c1, c2, d1, d2⟩ =>
    Additive.ofMul <|
      SemidirectProduct.lift
        { toFun := fun v =>
            let p := Multiplicative.toAdd v
            Multiplicative.ofAdd ((p.1 : ZMod 2) * d1 + (p.2 : ZMod 2) * d2)
          map_one' := by simp
          map_mul' := fun x y => by
            apply Multiplicative.toAdd.injective
            simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_add, Prod.snd_add, Int.cast_add]
            ring }
        { toFun := fun g =>
            let q := Multiplicative.toAdd g
            Multiplicative.ofAdd ((q.1 : ZMod 2) * c1 + (q.2 : ZMod 2) * c2)
          map_one' := by simp
          map_mul' := fun x y => by
            apply Multiplicative.toAdd.injective
            simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_add, Prod.snd_add, Int.cast_add]
            ring }
        (by
          intro g
          apply MonoidHom.ext
          intro v
          apply Multiplicative.toAdd.injective
          have hneg1 : ∀ u : Multiplicative (ℤ × ℤ),
              Multiplicative.toAdd (mulAutNeg u) = -Multiplicative.toAdd u := fun _ => rfl
          have hneg1_inv : ∀ u : Multiplicative (ℤ × ℤ),
              Multiplicative.toAdd (mulAutNeg⁻¹ u) = -Multiplicative.toAdd u := fun _ => rfl
          have hpow : ∀ (k : ℤ) (v : Multiplicative (ℤ × ℤ)),
              Multiplicative.toAdd ((mulAutNeg ^ k) v) =
                if Even k then Multiplicative.toAdd v else -Multiplicative.toAdd v := by
            intro k
            induction k using Int.induction_on with
            | zero => intro v; simp
            | succ n ih =>
              intro v
              rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, MulAut.mul_apply, hneg1, ih]
              by_cases hn : Even (n : ℤ)
              · have hn1 : ¬ Even (1 + (n : ℤ)) := by
                  rcases hn with ⟨m, hm⟩; rintro ⟨k, hk⟩; omega
                simp [hn, hn1]
              · have hn1 : Even (1 + (n : ℤ)) := by
                  rcases Int.not_even_iff_odd.mp hn with ⟨m, hm⟩
                  exact ⟨m + 1, by omega⟩
                simp [hn, hn1]
            | pred n ih =>
              intro v
              rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, MulAut.mul_apply,
                hneg1_inv, ih]
              by_cases hn : Even (-(n : ℤ))
              · have hn1 : ¬ Even (-1 + -(n : ℤ)) := by
                  rcases hn with ⟨m, hm⟩; rintro ⟨k, hk⟩; omega
                simp [hn, hn1]
              · have hn1 : Even (-1 + -(n : ℤ)) := by
                  rcases Int.not_even_iff_odd.mp hn with ⟨m, hm⟩
                  exact ⟨m, by omega⟩
                simp [hn, hn1]
          have hact : (actPi1_2 g) v = (mulAutNeg ^ (Multiplicative.toAdd g).1) v := rfl
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
            MonoidHom.coe_mk, OneHom.coe_mk, hact, toAdd_mul, toAdd_inv, toAdd_ofAdd, hpow]
          split_ifs
          · ring
          · simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
            have h2z : (2 : ZMod 2) = 0 := by decide
            linear_combination -((Multiplicative.toAdd v).1 * d1 + (Multiplicative.toAdd v).2 * d2) * h2z)
  let g1 : Pi1_2 := SemidirectProduct.inr (Multiplicative.ofAdd (1, 0))
  let g2 : Pi1_2 := SemidirectProduct.inr (Multiplicative.ofAdd (0, 1))
  let f1 : Pi1_2 := SemidirectProduct.inl (Multiplicative.ofAdd (1, 0))
  let f2 : Pi1_2 := SemidirectProduct.inl (Multiplicative.ofAdd (0, 1))
  let ePi2 : Pi1H1_2 ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) :=
    { toFun := fun φ =>
        (Multiplicative.toAdd (Additive.toMul φ g1),
         Multiplicative.toAdd (Additive.toMul φ g2),
         Multiplicative.toAdd (Additive.toMul φ f1),
         Multiplicative.toAdd (Additive.toMul φ f2))
      map_add' := fun φ ψ => by
        ext <;> (dsimp only; rw [toMul_add, MonoidHom.mul_apply, toAdd_mul]; rfl)
      map_smul' := fun r φ => by
        ext <;> rfl
      invFun := mkHom2
      left_inv := fun φ => by
        apply Additive.toMul.injective
        ext ⟨v, g⟩
        rcases hv : Multiplicative.toAdd v with ⟨a, b⟩
        rcases hg : Multiplicative.toAdd g with ⟨m, n⟩
        have hv_eq : v = Multiplicative.ofAdd (1, 0) ^ a * Multiplicative.ofAdd (0, 1) ^ b := by
          apply Multiplicative.toAdd.injective
          simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
          rw [hv]; ext <;> simp
        have hg_eq : g = Multiplicative.ofAdd (1, 0) ^ m * Multiplicative.ofAdd (0, 1) ^ n := by
          apply Multiplicative.toAdd.injective
          simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
          rw [hg]; ext <;> simp
        have hsplit : (⟨v, g⟩ : Pi1_2) = (f1 ^ a * f2 ^ b) * (g1 ^ m * g2 ^ n) := by
          have h1 : (⟨v, g⟩ : Pi1_2) = SemidirectProduct.inl v * SemidirectProduct.inr g := by
            ext <;> simp
          rw [h1, hv_eq, hg_eq, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow]
        have hval : ∀ ψ : Pi1_2 →* Multiplicative (ZMod 2),
            Multiplicative.toAdd (ψ ⟨v, g⟩) =
              (a : ZMod 2) * Multiplicative.toAdd (ψ f1) + (b : ZMod 2) * Multiplicative.toAdd (ψ f2) +
              (m : ZMod 2) * Multiplicative.toAdd (ψ g1) + (n : ZMod 2) * Multiplicative.toAdd (ψ g2) := by
          intro ψ
          rw [hsplit, ψ.map_mul, ψ.map_mul, ψ.map_mul,
            ψ.map_zpow, ψ.map_zpow, ψ.map_zpow, ψ.map_zpow,
            toAdd_mul, toAdd_mul, toAdd_mul, toAdd_zpow, toAdd_zpow, toAdd_zpow, toAdd_zpow,
            zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
          ring
        apply Multiplicative.toAdd.injective
        rw [hval, hval]
        simp only [mkHom2, toMul_ofMul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr,
          MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, f1, f2, g1, g2]
        ring
      right_inv := fun ⟨c1, c2, d1, d2⟩ => by
        simp [mkHom2, g1, g2, f1, f2] }
  exact ⟨hfinDual, hfinS2, ⟨eS2.trans ePi2.symm⟩⟩

private lemma E3K_3tors_iff {K : Type} [Field K]
    (h2 : (2 : K) = 0) (x y : K) (h : (E3K K).Nonsingular x y) :
    3 • WeierstrassCurve.Affine.Point.some x y h = 0 ↔ x ^ 4 = x := by
  have : (E3K K).IsElliptic := E3K_isElliptic h2
  have hnegY : (E3K K).negY x y = y + 1 := by
    simp only [WeierstrassCurve.Affine.negY, E3K, E3, WeierstrassCurve.Affine.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine,
      map_zero, map_one, zero_mul, sub_zero]
    linear_combination -(y + 1) * h2
  have hne : ¬ (x = x ∧ y = (E3K K).negY x y) := by
    rw [hnegY]; intro hc; exact one_ne_zero (by linear_combination -hc.2)
  have hsl : (E3K K).slope x x y y = x ^ 2 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (fun hy => hne ⟨rfl, hy⟩), hnegY]
    simp only [E3K, E3, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.map, WeierstrassCurve.toAffine, map_zero, zero_mul, add_zero, sub_zero]
    have hden : y - (y + 1) = 1 := by linear_combination -h2
    rw [hden, div_one]
    linear_combination x ^ 2 * h2
  have haddX : (E3K K).addX x x ((E3K K).slope x x y y) = x ^ 4 := by
    rw [hsl]
    simp only [WeierstrassCurve.Affine.addX, E3K, E3, WeierstrassCurve.Affine.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine,
      map_zero, zero_mul, add_zero, sub_zero]
    linear_combination -x * h2
  have haddY : (E3K K).addY x x y ((E3K K).slope x x y y) = x ^ 2 * (x ^ 4 - x) + y + 1 := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, haddX, hsl]
    simp only [WeierstrassCurve.Affine.negY, E3K, E3, WeierstrassCurve.Affine.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine,
      map_zero, map_one, zero_mul, sub_zero]
    linear_combination -(x ^ 2 * (x ^ 4 - x) + y + 1) * h2
  have hns' : (E3K K).Nonsingular (x ^ 4) (x ^ 2 * (x ^ 4 - x) + y + 1) := by
    rw [← haddY, ← haddX]
    exact WeierstrassCurve.Affine.nonsingular_add h h hne
  have h2eq : WeierstrassCurve.Affine.Point.some x y h + WeierstrassCurve.Affine.Point.some x y h =
      WeierstrassCurve.Affine.Point.some (x ^ 4) (x ^ 2 * (x ^ 4 - x) + y + 1) hns' := by
    rw [WeierstrassCurve.Affine.Point.add_some hne]
    congr 1
  have h3_eq : 3 • WeierstrassCurve.Affine.Point.some x y h = 0 ↔
      WeierstrassCurve.Affine.Point.some x y h + WeierstrassCurve.Affine.Point.some x y h =
        -(WeierstrassCurve.Affine.Point.some x y h) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul, add_eq_zero_iff_eq_neg]
  rw [h3_eq, h2eq, WeierstrassCurve.Affine.Point.neg_some]
  constructor
  · intro heq; injection heq
  · intro hx4
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx4, by rw [hnegY, hx4, sub_self, mul_zero, zero_add]⟩

private lemma E3Tors_equiv_opt {K : Type} [Field K]
    (h2 : (2 : K) = 0) (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    Nonempty (E3Tors K ≃ Option (Fin 4 × Bool)) := by
  have : (E3K K).IsElliptic := E3K_isElliptic h2
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hωne0 : ω ≠ 0 := fun h0 => by rw [h0] at hω; simp at hω
  have hωne1 : ω ≠ 1 := fun h1 => one_ne_zero (by rw [h1] at hω; linear_combination hω - h2)
  have hroots_x4 : ∀ x : K, x ^ 4 = x ↔ x = 0 ∨ x = 1 ∨ x = ω ∨ x = ω + 1 := by
    intro x
    constructor
    · intro hx
      have hfac : x * (x - 1) * (x - ω) * (x - (ω + 1)) = 0 := by
        linear_combination hx + x * (x - 1) * hω - x * (x - 1) * (ω * x + x + 1) * h2
      rcases mul_eq_zero.mp hfac with h123 | h4
      · rcases mul_eq_zero.mp h123 with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2'
          · exact Or.inl h1
          · exact Or.inr (Or.inl (sub_eq_zero.mp h2'))
        · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3)))
      · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.mp h4)))
    · rintro (rfl | rfl | hx | hx)
      · ring
      · ring
      · rw [hx]; linear_combination ω * (ω - 1) * hω
      · rw [hx]; linear_combination ω * (ω - 1) * hω + (2 * ω ^ 3 + 3 * ω ^ 2 + 2 * ω) * h2
  have hneq4 : (0 : K) ≠ 1 ∧ (0 : K) ≠ ω ∧ (0 : K) ≠ ω + 1 ∧
      (1 : K) ≠ ω ∧ (1 : K) ≠ ω + 1 ∧ ω ≠ ω + 1 := by
    refine ⟨zero_ne_one, hωne0.symm, ?_, hωne1.symm, ?_, ?_⟩
    · intro h; exact hωne1 (by linear_combination -h - h2)
    · intro h; exact hωne0 (by linear_combination -h)
    · intro h; exact one_ne_zero (by linear_combination -h)
  let e4 : { x : K // x ^ 4 = x } ≃ Fin 4 :=
    { toFun := fun ⟨x, _⟩ => if x = 0 then 0 else if x = 1 then 1 else if x = ω then 2 else 3
      invFun := fun i =>
        match i with
        | ⟨0, _⟩ => ⟨0, by ring⟩
        | ⟨1, _⟩ => ⟨1, by ring⟩
        | ⟨2, _⟩ => ⟨ω, (hroots_x4 ω).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
        | ⟨3, _⟩ => ⟨ω + 1, (hroots_x4 (ω + 1)).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases (hroots_x4 x).mp hx with rfl | rfl | rfl | rfl
        · simp
        · simp [hneq4.1.symm]
        · simp [hneq4.2.1.symm, hneq4.2.2.2.1.symm]
        · simp [hneq4.2.2.1.symm, hneq4.2.2.2.2.1.symm, hneq4.2.2.2.2.2.symm]
      right_inv := fun i => by
        fin_cases i
        · simp
        · simp [hneq4.1.symm]
        · simp [hneq4.2.1.symm, hneq4.2.2.2.1.symm]
        · simp [hneq4.2.2.1.symm, hneq4.2.2.2.2.1.symm, hneq4.2.2.2.2.2.symm] }
  let hE3_opt : E3Tors K ≃ Option ({ x : K // x ^ 4 = x } × Bool) :=
    { toFun := fun ⟨P, hP⟩ =>
        match P, hP with
        | .zero, _ => none
        | .some x y hxy, hP =>
          let hx4 : x ^ 4 = x := (E3K_3tors_iff h2 x y hxy).mp hP
          some (⟨x, hx4⟩, if x = 0 then decide (y = 0) else decide (y = ω))
      invFun := fun o =>
        match o with
        | none => ⟨0, smul_zero 3⟩
        | some (⟨x, hx4⟩, b) =>
          let y : K := if x = 0 then (if b then 0 else 1) else (if b then ω else ω + 1)
          have heq : (E3K K).Equation x y := by
            rw [E3K_eq_iff]
            rcases (hroots_x4 x).mp hx4 with rfl | rfl | rfl | rfl
            · cases b <;> dsimp [y]
              · simp; linear_combination h2
              · simp
            · have h10 : (1 : K) ≠ 0 := one_ne_zero
              cases b <;> dsimp [y] <;> simp only [h10, ↓reduceIte]
              · linear_combination hω + ω * h2
              · linear_combination hω - h2
            · cases b <;> dsimp [y] <;> simp only [hωne0, ↓reduceIte]
              · linear_combination hω - hω3 + x * h2
              · linear_combination hω - hω3 - h2
            · have hω1ne : ω + 1 ≠ 0 := fun h => hωne1 (by linear_combination h - h2)
              have hω1_3 : (ω + 1) ^ 3 = 1 := by
                linear_combination (ω + 2) * hω - h2
              cases b <;> dsimp [y] <;> simp only [hω1ne, ↓reduceIte]
              · linear_combination hω - hω1_3 + ω * h2
              · linear_combination hω - hω1_3 - h2
          ⟨WeierstrassCurve.Affine.Point.mk heq, (E3K_3tors_iff h2 x y _).mpr hx4⟩
      left_inv := fun ⟨P, hP⟩ => by
        apply Subtype.ext
        rcases P with _ | ⟨x, y, hxy⟩
        · rfl
        · have hx4 : x ^ 4 = x := (E3K_3tors_iff h2 x y hxy).mp hP
          have heq : y ^ 2 + y = x ^ 3 := (E3K_eq_iff x y).mp hxy.1
          dsimp [WeierstrassCurve.Affine.Point.mk]
          congr 1
          by_cases hx0 : x = 0
          · rw [hx0] at heq
            have hy_cases : y = 0 ∨ y = 1 := by
              have hfac : y * (y + 1) = 0 := by linear_combination heq
              rcases mul_eq_zero.mp hfac with h0 | h1
              · exact Or.inl h0
              · exact Or.inr (by linear_combination h1 - h2)
            rcases hy_cases with rfl | rfl <;> simp [hx0]
          · have hx3 : x ^ 3 = 1 := by
              have hfac : x * (x ^ 3 - 1) = 0 := by linear_combination hx4
              exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hx0)
            rw [hx3] at heq
            have hy_cases : y = ω ∨ y = ω + 1 := by
              have hfac : (y - ω) * (y - (ω + 1)) = 0 := by
                linear_combination heq + hω - (y * ω + y) * h2
              rcases mul_eq_zero.mp hfac with h1 | h2'
              · exact Or.inl (sub_eq_zero.mp h1)
              · exact Or.inr (sub_eq_zero.mp h2')
            have hne : ω + 1 ≠ ω := fun h => one_ne_zero (by linear_combination h)
            rcases hy_cases with rfl | rfl <;> simp [hx0, hne]
      right_inv := fun o => by
        rcases o with _ | ⟨⟨x, hx4⟩, b⟩
        · rfl
        · dsimp [WeierstrassCurve.Affine.Point.mk]
          congr 1; refine Prod.ext rfl ?_
          by_cases hx0 : x = 0
          · cases b <;> simp [hx0]
          · have hne : ω + 1 ≠ ω := fun h => one_ne_zero (by linear_combination h)
            cases b <;> simp [hx0, hne] }
  exact ⟨hE3_opt.trans (Equiv.optionCongr (Equiv.prodCongr e4 (Equiv.refl Bool)))⟩

private lemma E3Tors_basis {K : Type} [Field K] [IsAlgClosed K]
    (h2 : (2 : K) = 0) (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    ∃ (eB : (ZMod 3 × ZMod 3) ≃ₗ[ZMod 3] E3Tors K),
      eB (1, 0) = T3Tors K ∧
      (eB (0, 1)).1 + T3 K = alpha3 K ω hω (eB (0, 1)).1 := by
  have : (E3K K).IsElliptic := E3K_isElliptic h2
  obtain ⟨eOpt⟩ := E3Tors_equiv_opt h2 ω hω
  let _ : Fintype (E3Tors K) := Fintype.ofEquiv _ eOpt.symm
  have hE3_card9 : Fintype.card (E3Tors K) = 9 := by
    rw [Fintype.card_congr eOpt, Fintype.card_option, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
  -- Basis of E3Tors K: e1 = T3 = (0, 0) and e2 = (1, ω)
  have h1ω_eq : (E3K K).Equation 1 ω := by rw [E3K_eq_iff]; linear_combination hω - h2
  let Q1ω : (E3K K).Point := WeierstrassCurve.Affine.Point.mk h1ω_eq
  have hQ1ω_3 : 3 • Q1ω = 0 := (E3K_3tors_iff h2 1 ω _).mpr (by ring)
  let e1 : E3Tors K := T3Tors K
  let e2 : E3Tors K := ⟨Q1ω, hQ1ω_3⟩
  -- Compute e2 + e1 = (ω, ω) = alpha3(e2)!
  have he2_add_e1 : Q1ω + T3 K = alpha3 K ω hω Q1ω := by
    obtain ⟨h', hadd⟩ := E3K_add_T3 h2 (WeierstrassCurve.Affine.equation_iff_nonsingular.mp h1ω_eq) one_ne_zero
    change WeierstrassCurve.Affine.Point.some 1 ω _ + T3 K =
      alpha3 K ω hω (WeierstrassCurve.Affine.Point.some 1 ω _)
    rw [hadd]
    dsimp [alpha3]
    congr 1 <;> simp
  -- Explicit linear isomorphism (ZMod 3 × ZMod 3) ≃ₗ[ZMod 3] E3Tors K with basis e1 = T3, e2 = Q1ω!
  let basisMap : (ZMod 3 × ZMod 3) →ₗ[ZMod 3] E3Tors K :=
    LinearMap.coprod (LinearMap.toSpanSingleton (ZMod 3) (E3Tors K) e1)
      (LinearMap.toSpanSingleton (ZMod 3) (E3Tors K) e2)
  have hbasis_inj : Function.Injective basisMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have hval : a • e1 + b • e2 = 0 := hab
    -- Show b = 0: if b ≠ 0, then b • e2 ∈ {e2, -e2} has x = 1, while a • e1 ∈ {0, (0,0), (0,1)} has x = 0 or is 0,
    -- so a • e1 + b • e2 ≠ 0!
    have hb0 : b = 0 := by
      by_contra hbn
      have heq_neg : b • e2 = -(a • e1) := eq_neg_of_add_eq_zero_right hval
      have hpt : (b • e2).1 = (-(a • e1)).1 := congrArg Subtype.val heq_neg
      have hright_x0 : (-(a • e1)).1 = 0 ∨ (-(a • e1)).1 = T3 K ∨ (-(a • e1)).1 = -T3 K := by
        fin_cases a
        · left; change (-(0 • e1)).1 = 0; rw [zero_smul, neg_zero]; rfl
        · right; right; change (-(1 • e1)).1 = -T3 K; rw [one_smul]; rfl
        · right; left
          have h2T : (2 : ZMod 3) • e1 = -e1 := by
            have : (2 : ZMod 3) • e1 + e1 = 0 := by
              rw [show (2 : ZMod 3) • e1 + e1 = (2 + 1 : ZMod 3) • e1 by rw [add_smul, one_smul],
                show (2 + 1 : ZMod 3) = 0 by decide, zero_smul]
            exact eq_neg_of_add_eq_zero_left this
          change (-((2 : ZMod 3) • e1)).1 = T3 K
          rw [h2T, neg_neg]; rfl
      have hleft_ne : (b • e2).1 ≠ 0 ∧ (b • e2).1 ≠ T3 K ∧ (b • e2).1 ≠ -T3 K := by
        have hnegQ : -Q1ω = WeierstrassCurve.Affine.Point.some 1 (ω + 1) (by
            have h' := (WeierstrassCurve.Affine.nonsingular_neg (W' := E3K K) 1 ω).mpr
              (WeierstrassCurve.Affine.equation_iff_nonsingular.mp h1ω_eq)
            have hny : (E3K K).negY 1 ω = ω + 1 := by
              simp only [WeierstrassCurve.Affine.negY, E3K, E3, WeierstrassCurve.Affine.baseChange,
                WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine,
                map_zero, map_one, zero_mul, sub_zero]
              linear_combination -(ω + 1) * h2
            rwa [hny] at h') := by
          dsimp [Q1ω, WeierstrassCurve.Affine.Point.mk]
          congr 1
          simp only [E3K, E3, WeierstrassCurve.Affine.baseChange,
            WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine,
            map_zero, map_one, zero_mul, sub_zero]
          linear_combination -(ω + 1) * h2
        have hnegT_x : ∀ y' h', WeierstrassCurve.Affine.Point.some 1 y' h' ≠ -T3 K := by
          intro y' h' h
          obtain ⟨_, hnegT⟩ := T3_neg_eq h2
          rw [hnegT] at h
          exact one_ne_zero (by injection h)
        fin_cases b
        · exact (hbn rfl).elim
        · change Q1ω ≠ 0 ∧ Q1ω ≠ T3 K ∧ Q1ω ≠ -T3 K
          exact ⟨WeierstrassCurve.Affine.Point.some_ne_zero _,
            fun h => one_ne_zero (by injection h), hnegT_x _ _⟩
        · have h2Q : ((2 : ZMod 3) • e2).1 = -Q1ω := by
            have : (2 : ZMod 3) • e2 + e2 = 0 := by
              rw [show (2 : ZMod 3) • e2 + e2 = (2 + 1 : ZMod 3) • e2 by rw [add_smul, one_smul],
                show (2 + 1 : ZMod 3) = 0 by decide, zero_smul]
            exact congrArg Subtype.val (eq_neg_of_add_eq_zero_left this)
          change ((2 : ZMod 3) • e2).1 ≠ 0 ∧ ((2 : ZMod 3) • e2).1 ≠ T3 K ∧
            ((2 : ZMod 3) • e2).1 ≠ -T3 K
          rw [h2Q, hnegQ]
          exact ⟨WeierstrassCurve.Affine.Point.some_ne_zero _,
            fun h => one_ne_zero (by injection h), hnegT_x _ _⟩
      rcases hright_x0 with h0 | h1 | h2'
      · exact hleft_ne.1 (hpt.trans h0)
      · exact hleft_ne.2.1 (hpt.trans h1)
      · exact hleft_ne.2.2 (hpt.trans h2')
    subst hb0
    have ha0 : a = 0 := by
      rw [zero_smul, add_zero] at hval
      have ha_eq : (a • e1).1 = 0 := congrArg Subtype.val hval
      fin_cases a
      · rfl
      · exfalso
        change ((1 : ZMod 3) • e1).1 = 0 at ha_eq
        rw [one_smul] at ha_eq
        exact T3_ne_zero K ha_eq
      · exfalso
        have h2T : ((2 : ZMod 3) • e1).1 = -T3 K := by
          have : (2 : ZMod 3) • e1 + e1 = 0 := by
            rw [show (2 : ZMod 3) • e1 + e1 = (2 + 1 : ZMod 3) • e1 by rw [add_smul, one_smul],
              show (2 + 1 : ZMod 3) = 0 by decide, zero_smul]
          exact congrArg Subtype.val (eq_neg_of_add_eq_zero_left this)
        change ((2 : ZMod 3) • e1).1 = 0 at ha_eq
        rw [h2T] at ha_eq
        exact T3_ne_zero K (neg_eq_zero.mp ha_eq)
    subst ha0; rfl
  have hbasis_bij : Function.Bijective basisMap :=
    (Fintype.bijective_iff_injective_and_card basisMap).mpr
      ⟨hbasis_inj, by rw [hE3_card9, Fintype.card_prod, ZMod.card]⟩
  let eB : (ZMod 3 × ZMod 3) ≃ₗ[ZMod 3] E3Tors K := LinearEquiv.ofBijective basisMap hbasis_bij
  have heB_10 : eB (1, 0) = T3Tors K := by
    change basisMap (1, 0) = e1
    simp [basisMap]
  have heB_01 : eB (0, 1) = e2 := by
    change basisMap (0, 1) = e2
    simp [basisMap]
  exact ⟨eB, heB_10, by rw [heB_01]; exact he2_add_e1⟩

private lemma E3pTors_equiv_E3Tors {K : Type} [Field K]
    (h2 : (2 : K) = 0) (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    Nonempty (E3Tors K ≃ₗ[ZMod 3] E3pTors K) := by
  have : (E3K K).IsElliptic := E3K_isElliptic h2
  have : (E3'K K).IsElliptic := E3'K_isElliptic h2
  let shiftPt : (E3K K).Point → (E3'K K).Point
    | .zero => .zero
    | .some x y hxy =>
      WeierstrassCurve.Affine.Point.mk (show (E3'K K).Equation x (y + ω) by
        rw [E3'K_eq_iff]
        have heq := (E3K_eq_iff x y).mp hxy.1
        linear_combination heq + hω + y * ω * h2 - h2)
  have hshift_add : ∀ P Q : (E3K K).Point, shiftPt (P + Q) = shiftPt P + shiftPt Q := by
    intro P Q
    rcases P with _ | ⟨x1, y1, h1⟩
    · change shiftPt (0 + Q) = 0 + shiftPt Q; rw [zero_add, zero_add]
    rcases Q with _ | ⟨x2, y2, h2'⟩
    · change shiftPt (WeierstrassCurve.Affine.Point.some x1 y1 h1 + 0) =
        shiftPt (WeierstrassCurve.Affine.Point.some x1 y1 h1) + 0
      rw [add_zero, add_zero]
    have hnegY1 : ∀ x y : K, (E3K K).negY x y = y + 1 := fun x y => by
      simp only [WeierstrassCurve.Affine.negY, E3K, E3, WeierstrassCurve.Affine.baseChange,
        WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine,
        map_zero, map_one, zero_mul, sub_zero]
      linear_combination -(y + 1) * h2
    have hnegY2 : ∀ x y : K, (E3'K K).negY x y = y + 1 := fun x y => by
      simp only [WeierstrassCurve.Affine.negY, E3'K, E3', WeierstrassCurve.Affine.baseChange,
        WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine,
        map_zero, map_one, zero_mul, sub_zero]
      linear_combination -(y + 1) * h2
    by_cases hxy : x1 = x2 ∧ y1 = (E3K K).negY x2 y2
    · have hxy' : x1 = x2 ∧ y1 + ω = (E3'K K).negY x2 (y2 + ω) := by
        refine ⟨hxy.1, ?_⟩
        rw [hnegY1] at hxy; rw [hnegY2, hxy.2]; ring
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      dsimp [shiftPt, WeierstrassCurve.Affine.Point.mk]
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]; rfl
    · have hxy' : ¬ (x1 = x2 ∧ y1 + ω = (E3'K K).negY x2 (y2 + ω)) := by
        rintro ⟨hx, hy⟩; apply hxy; refine ⟨hx, ?_⟩
        rw [hnegY1]; rw [hnegY2] at hy; linear_combination hy
      rw [WeierstrassCurve.Affine.Point.add_some hxy]
      dsimp [shiftPt, WeierstrassCurve.Affine.Point.mk]
      rw [WeierstrassCurve.Affine.Point.add_some hxy']
      have hsl : (E3K K).slope x1 x2 y1 y2 = (E3'K K).slope x1 x2 (y1 + ω) (y2 + ω) := by
        by_cases hx : x1 = x2
        · subst hx
          have heq1 : y1 ^ 2 + y1 = x1 ^ 3 := (E3K_eq_iff x1 y1).mp h1.1
          have heq2 : y2 ^ 2 + y2 = x1 ^ 3 := (E3K_eq_iff x1 y2).mp h2'.1
          have hy_eq : y1 = y2 := by
            have hfac : (y1 - y2) * (y1 + y2 + 1) = 0 := by linear_combination heq1 - heq2
            rcases mul_eq_zero.mp hfac with ha | hb
            · exact sub_eq_zero.mp ha
            · exfalso; apply hxy; refine ⟨rfl, ?_⟩
              rw [hnegY1]; linear_combination hb - (y2 + 1) * h2
          subst hy_eq
          have hy1 : y1 ≠ (E3K K).negY x1 y1 := fun h => hxy ⟨rfl, h⟩
          have hy2 : y1 + ω ≠ (E3'K K).negY x1 (y1 + ω) := fun h => hxy' ⟨rfl, h⟩
          rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy1,
            WeierstrassCurve.Affine.slope_of_Y_ne rfl hy2, hnegY1, hnegY2]
          simp only [E3K, E3, E3'K, E3', WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
            WeierstrassCurve.map, WeierstrassCurve.toAffine, map_zero, map_one, zero_mul, add_zero, sub_zero]
          congr 1; ring
        · rw [WeierstrassCurve.Affine.slope_of_X_ne hx, WeierstrassCurve.Affine.slope_of_X_ne hx]
          congr 1; ring
      have hx_eq : (E3K K).addX x1 x2 ((E3K K).slope x1 x2 y1 y2) =
          (E3'K K).addX x1 x2 ((E3'K K).slope x1 x2 (y1 + ω) (y2 + ω)) := by
        rw [hsl]
        simp [WeierstrassCurve.Affine.addX, E3K, E3, E3'K, E3', WeierstrassCurve.Affine.baseChange,
          WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine]
      congr 1
      rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negAddY,
        hnegY1, hnegY2, hx_eq, hsl]
      ring
  have hshift_3 : ∀ P : (E3K K).Point, 3 • P = 0 → 3 • shiftPt P = 0 := fun P hP => by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul] at hP ⊢
    rw [← hshift_add, ← hshift_add, hP]; rfl
  let unshiftPt : (E3'K K).Point → (E3K K).Point
    | .zero => .zero
    | .some x y hxy =>
      WeierstrassCurve.Affine.Point.mk (show (E3K K).Equation x (y + ω) by
        rw [E3K_eq_iff]
        have heq := (E3'K_eq_iff x y).mp hxy.1
        linear_combination heq + hω + y * ω * h2)
  have hunshift_left : ∀ P : (E3K K).Point, unshiftPt (shiftPt P) = P := fun P => by
    rcases P with _ | ⟨x, y, hxy⟩
    · rfl
    · dsimp [shiftPt, unshiftPt, WeierstrassCurve.Affine.Point.mk]
      congr 1; linear_combination ω * h2
  have hshift_right : ∀ Q : (E3'K K).Point, shiftPt (unshiftPt Q) = Q := fun Q => by
    rcases Q with _ | ⟨x, y, hxy⟩
    · rfl
    · dsimp [shiftPt, unshiftPt, WeierstrassCurve.Affine.Point.mk]
      congr 1; linear_combination ω * h2
  have hunshift_add : ∀ P Q : (E3'K K).Point, unshiftPt (P + Q) = unshiftPt P + unshiftPt Q := fun P Q => by
    have hinj : Function.Injective shiftPt := Function.LeftInverse.injective hunshift_left
    apply hinj
    rw [hshift_add, hshift_right, hshift_right, hshift_right]
  have hunshift_3 : ∀ Q : (E3'K K).Point, 3 • Q = 0 → 3 • unshiftPt Q = 0 := fun Q hQ => by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul] at hQ ⊢
    rw [← hunshift_add, ← hunshift_add, hQ]; rfl
  exact ⟨{
    toFun := fun ⟨P, hP⟩ => ⟨shiftPt P, hshift_3 P hP⟩
    map_add' := fun ⟨P, _⟩ ⟨Q, _⟩ => Subtype.ext (hshift_add P Q)
    map_smul' := fun r ⟨P, _⟩ => Subtype.ext (by
      change shiftPt (r.val • P) = r.val • shiftPt P
      induction r.val with
      | zero => rfl
      | succ n ih => rw [succ_nsmul, succ_nsmul, hshift_add, ih])
    invFun := fun ⟨Q, hQ⟩ => ⟨unshiftPt Q, hunshift_3 Q hQ⟩
    left_inv := fun ⟨P, _⟩ => Subtype.ext (hunshift_left P)
    right_inv := fun ⟨Q, _⟩ => Subtype.ext (hshift_right Q) }⟩

private lemma alpha3_some {K : Type} [Field K]
    (h2 : (2 : K) = 0) (ω : K) (hω : ω ^ 2 + ω + 1 = 0)
    {x y : K} (h : (E3K K).Nonsingular x y) :
    ∃ h' : (E3K K).Nonsingular (ω * x) y,
      alpha3 K ω hω (WeierstrassCurve.Affine.Point.some x y h) =
        WeierstrassCurve.Affine.Point.some (ω * x) y h' := by
  have : (E3K K).IsElliptic := E3K_isElliptic h2
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have h' : (E3K K).Nonsingular (ω * x) y :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (by
      rw [E3K_eq_iff, mul_pow, hω3, one_mul]; exact (E3K_eq_iff x y).mp h.1)
  exact ⟨h', rfl⟩

private lemma alpha3_add_hom {K : Type} [Field K]
    (h2 : (2 : K) = 0) (ω : K) (hω : ω ^ 2 + ω + 1 = 0)
    (P Q : (E3K K).Point) :
    alpha3 K ω hω (P + Q) = alpha3 K ω hω P + alpha3 K ω hω Q := by
  have : (E3K K).IsElliptic := E3K_isElliptic h2
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hωne0 : ω ≠ 0 := fun h0 => by rw [h0] at hω; simp at hω
  rcases P with _ | ⟨x1, y1, h1⟩
  · change alpha3 K ω hω (0 + Q) = 0 + alpha3 K ω hω Q; rw [zero_add, zero_add]
  rcases Q with _ | ⟨x2, y2, h2'⟩
  · change alpha3 K ω hω (WeierstrassCurve.Affine.Point.some x1 y1 h1 + 0) =
      alpha3 K ω hω (WeierstrassCurve.Affine.Point.some x1 y1 h1) + 0
    rw [add_zero, add_zero]
  have hnegY : ∀ x y : K, (E3K K).negY x y = y + 1 := fun x y => by
    simp only [WeierstrassCurve.Affine.negY, E3K, E3, WeierstrassCurve.Affine.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine,
      map_zero, map_one, zero_mul, sub_zero]
    linear_combination -(y + 1) * h2
  obtain ⟨h1', ha1⟩ := alpha3_some h2 ω hω h1
  obtain ⟨h2'', ha2⟩ := alpha3_some h2 ω hω h2'
  by_cases hxy : x1 = x2 ∧ y1 = (E3K K).negY x2 y2
  · have hxy' : ω * x1 = ω * x2 ∧ y1 = (E3K K).negY (ω * x2) y2 := by
      rw [hnegY] at hxy ⊢; exact ⟨congrArg (ω * ·) hxy.1, hxy.2⟩
    rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2, ha1, ha2,
      WeierstrassCurve.Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]; rfl
  · have hxy' : ¬ (ω * x1 = ω * x2 ∧ y1 = (E3K K).negY (ω * x2) y2) := by
      rintro ⟨hx, hy⟩; apply hxy
      rw [hnegY] at hy ⊢
      exact ⟨mul_left_cancel₀ hωne0 hx, hy⟩
    rw [WeierstrassCurve.Affine.Point.add_some hxy, ha1, ha2,
      WeierstrassCurve.Affine.Point.add_some hxy']
    obtain ⟨hadd', ha_add⟩ := alpha3_some h2 ω hω (WeierstrassCurve.Affine.nonsingular_add h1 h2' hxy)
    rw [ha_add]
    have hsl : (E3K K).slope (ω * x1) (ω * x2) y1 y2 = ω ^ 2 * (E3K K).slope x1 x2 y1 y2 := by
      by_cases hx : x1 = x2
      · subst hx
        have heq1 : y1 ^ 2 + y1 = x1 ^ 3 := (E3K_eq_iff x1 y1).mp h1.1
        have heq2 : y2 ^ 2 + y2 = x1 ^ 3 := (E3K_eq_iff x1 y2).mp h2'.1
        have hy_eq : y1 = y2 := by
          have hfac : (y1 - y2) * (y1 + y2 + 1) = 0 := by linear_combination heq1 - heq2
          rcases mul_eq_zero.mp hfac with ha | hb
          · exact sub_eq_zero.mp ha
          · exfalso; apply hxy; refine ⟨rfl, ?_⟩
            rw [hnegY]; linear_combination hb - (y2 + 1) * h2
        subst hy_eq
        have hy1 : y1 ≠ (E3K K).negY x1 y1 := fun h => hxy ⟨rfl, h⟩
        have hy2 : y1 ≠ (E3K K).negY (ω * x1) y1 := fun h => hxy' ⟨rfl, h⟩
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy1,
          WeierstrassCurve.Affine.slope_of_Y_ne rfl hy2, hnegY, hnegY]
        simp only [E3K, E3, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
          WeierstrassCurve.map, WeierstrassCurve.toAffine, map_zero, zero_mul, add_zero, sub_zero]
        ring
      · have hωx : ω * x1 ≠ ω * x2 := fun h => hx (mul_left_cancel₀ hωne0 h)
        rw [WeierstrassCurve.Affine.slope_of_X_ne hx, WeierstrassCurve.Affine.slope_of_X_ne hωx]
        have hsub : ω * x1 - ω * x2 = ω * (x1 - x2) := by ring
        rw [hsub]
        have hxsub : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
        field_simp [hωne0, hxsub]
        linear_combination -(y1 - y2) * hω3
    have haddX_eq : (E3K K).addX (ω * x1) (ω * x2) ((E3K K).slope (ω * x1) (ω * x2) y1 y2) =
        ω * (E3K K).addX x1 x2 ((E3K K).slope x1 x2 y1 y2) := by
      rw [hsl]
      set L := (E3K K).slope x1 x2 y1 y2
      simp only [WeierstrassCurve.Affine.addX, E3K, E3, WeierstrassCurve.Affine.baseChange,
        WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine,
        map_zero, zero_mul, add_zero, sub_zero]
      linear_combination L ^ 2 * ω * hω3
    congr 1
    · exact haddX_eq.symm
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negAddY, hnegY, hnegY, haddX_eq, hsl]
      have hmul_sub : ω ^ 2 * (E3K K).slope x1 x2 y1 y2 *
          (ω * (E3K K).addX x1 x2 ((E3K K).slope x1 x2 y1 y2) - ω * x1) =
          (E3K K).slope x1 x2 y1 y2 * ((E3K K).addX x1 x2 ((E3K K).slope x1 x2 y1 y2) - x1) := by
        linear_combination ((E3K K).slope x1 x2 y1 y2 *
          ((E3K K).addX x1 x2 ((E3K K).slope x1 x2 y1 y2) - x1)) * hω3
      rw [hmul_sub]

private lemma E3Tors_and_S3H1_and_Pi1H1_3 {K : Type} [Field K] [IsAlgClosed K]
    (h2 : (2 : K) = 0) (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    Module.finrank (ZMod 3) (Dual3 (E3Tors K)) = 2 ∧
    Module.finrank (ZMod 3) (Dual3 (E3pTors K)) = 2 ∧
    Module.finrank (ZMod 3) (S3H1 K ω hω) = 3 ∧
    Nonempty (S3H1 K ω hω ≃ₗ[ZMod 3] Pi1H1_3) := by
  have : (E3K K).IsElliptic := E3K_isElliptic h2
  have : (E3'K K).IsElliptic := E3'K_isElliptic h2
  obtain ⟨eB, heB_10, he2_add_e1⟩ := E3Tors_basis h2 ω hω
  let e2 : E3Tors K := eB (0, 1)
  have heB_01 : eB (0, 1) = e2 := rfl
  let eDual : Dual3 (E3Tors K) ≃ₗ[ZMod 3] (ZMod 3 × ZMod 3) :=
    { toFun := fun φ => (φ (T3Tors K), φ e2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun ab =>
        (((LinearMap.fst (ZMod 3) (ZMod 3) (ZMod 3)).smulRight ab.1) +
         ((LinearMap.snd (ZMod 3) (ZMod 3) (ZMod 3)).smulRight ab.2)).comp eB.symm.toLinearMap
      left_inv := fun φ => by
        ext v
        obtain ⟨⟨a, b⟩, rfl⟩ := eB.surjective v
        have hv : eB (a, b) = a • T3Tors K + b • e2 := by
          have : (a, b) = a • (1, 0) + b • (0, 1) := by ext <;> simp
          rw [this, map_add, map_smul, map_smul, heB_10, heB_01]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
          LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          smul_eq_mul]
        rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      right_inv := fun ⟨a, b⟩ => by
        ext
        · change (eB.symm (T3Tors K)).1 * a + (eB.symm (T3Tors K)).2 * b = a
          rw [← heB_10, LinearEquiv.symm_apply_apply]; simp
        · change (eB.symm e2).1 * a + (eB.symm e2).2 * b = b
          rw [← heB_01, LinearEquiv.symm_apply_apply]; simp }
  have hfinDual : Module.finrank (ZMod 3) (Dual3 (E3Tors K)) = 2 := by
    rw [eDual.finrank_eq, Module.finrank_prod, Module.finrank_self]
  obtain ⟨hE3p_equiv⟩ := E3pTors_equiv_E3Tors h2 ω hω
  have hfinDualp : Module.finrank (ZMod 3) (Dual3 (E3pTors K)) = 2 := by
    let eDualp : Dual3 (E3pTors K) ≃ₗ[ZMod 3] Dual3 (E3Tors K) :=
      { toFun := fun φ => φ.comp hE3p_equiv.toLinearMap
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun ψ => ψ.comp hE3p_equiv.symm.toLinearMap
        left_inv := fun φ => by ext x; simp
        right_inv := fun ψ => by ext x; simp }
    rw [eDualp.finrank_eq, hfinDual]
  have halpha3_add : ∀ P Q : (E3K K).Point,
      alpha3 K ω hω (P + Q) = alpha3 K ω hω P + alpha3 K ω hω Q := alpha3_add_hom h2 ω hω
  have halpha3_3 : ∀ P : (E3K K).Point, 3 • P = 0 → 3 • alpha3 K ω hω P = 0 := fun P hP => by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul] at hP ⊢
    rw [← halpha3_add, ← halpha3_add, hP]; rfl
  have halpha3_e1 : alpha3 K ω hω (T3 K) = T3 K := by
    dsimp [T3, alpha3]; congr 1; simp
  have halpha3_e2 : alpha3 K ω hω e2.1 = e2.1 + T3 K := he2_add_e1.symm
  have hinv_iff : ∀ φ2 : Dual3 (E3Tors K),
      (∀ v : E3Tors K, ∀ hv : 3 • alpha3 K ω hω v.1 = 0, φ2 ⟨alpha3 K ω hω v.1, hv⟩ = φ2 v) ↔
      φ2 (T3Tors K) = 0 := by
    intro φ2
    constructor
    · intro hinv
      have h := hinv e2 (halpha3_3 e2.1 e2.2)
      have heq : (⟨alpha3 K ω hω e2.1, halpha3_3 e2.1 e2.2⟩ : E3Tors K) = e2 + T3Tors K :=
        Subtype.ext halpha3_e2
      rw [heq, map_add] at h
      have h0 : φ2 e2 + φ2 (T3Tors K) = φ2 e2 + 0 := by simpa using h
      exact add_left_cancel h0
    · intro hT0 v hv
      obtain ⟨⟨a, b⟩, rfl⟩ := eB.surjective v
      have hveq : eB (a, b) = a • T3Tors K + b • e2 := by
        have : (a, b) = a • (1, 0) + b • (0, 1) := by ext <;> simp
        rw [this, map_add, map_smul, map_smul, heB_10, heB_01]
      have hsmul : ∀ (n : ℕ) (P : (E3K K).Point), alpha3 K ω hω (n • P) = n • alpha3 K ω hω P := by
        intro n P; induction n with
        | zero => rfl
        | succ k ih => rw [succ_nsmul, succ_nsmul, halpha3_add, ih]
      have hval : (⟨alpha3 K ω hω (eB (a, b)).1, hv⟩ : E3Tors K) =
          eB (a, b) + b • T3Tors K := by
        apply Subtype.ext
        dsimp only
        rw [hveq]
        change alpha3 K ω hω (a.val • T3 K + b.val • e2.1) =
          (a.val • T3 K + b.val • e2.1) + b.val • T3 K
        rw [halpha3_add, hsmul, hsmul, halpha3_e1, halpha3_e2, smul_add]
        abel
      rw [hval, map_add, map_smul, hT0, smul_zero, add_zero]
  -- S3H1 K ω hω ≃ₗ[ZMod 3] (ZMod 3 × ZMod 3 × ZMod 3)
  let eS3 : S3H1 K ω hω ≃ₗ[ZMod 3] (ZMod 3 × ZMod 3 × ZMod 3) :=
    { toFun := fun ⟨c, ⟨⟨φ1, φ2⟩, _⟩⟩ => (c, φ1 e2, φ2 e2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun ⟨c, a, d⟩ =>
        (c, ⟨(eDual.symm (0, a), eDual.symm (0, d)),
          ⟨(hinv_iff _).mpr (congrArg Prod.fst (eDual.apply_symm_apply (0, d))),
           congrArg Prod.fst (eDual.apply_symm_apply (0, a))⟩⟩)
      left_inv := fun ⟨c, ⟨⟨φ1, φ2⟩, hinv, hT0⟩⟩ => by
        dsimp only
        refine Prod.ext rfl ?_
        apply Subtype.ext
        apply Prod.ext
        · apply eDual.injective
          rw [eDual.apply_symm_apply]
          exact Prod.ext hT0.symm rfl
        · apply eDual.injective
          rw [eDual.apply_symm_apply]
          exact Prod.ext ((hinv_iff φ2).mp hinv).symm rfl
      right_inv := fun ⟨c, a, d⟩ => by
        dsimp only
        have h1 : (eDual.symm (0, a)) e2 = a := congrArg Prod.snd (eDual.apply_symm_apply (0, a))
        have h2' : (eDual.symm (0, d)) e2 = d := congrArg Prod.snd (eDual.apply_symm_apply (0, d))
        exact Prod.ext rfl (Prod.ext h1 h2') }
  have hfinS3 : Module.finrank (ZMod 3) (S3H1 K ω hω) = 3 := by
    rw [eS3.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  -- Pi1H1_3 ≃ₗ[ZMod 3] (ZMod 3 × ZMod 3 × ZMod 3)
  let mkHom3 : (ZMod 3 × ZMod 3 × ZMod 3) → Pi1H1_3 := fun ⟨c1, c2, d⟩ =>
    Additive.ofMul <|
      SemidirectProduct.lift
        { toFun := fun v =>
            let p := Multiplicative.toAdd v
            Multiplicative.ofAdd (((p.1 + p.2 : ℤ) : ZMod 3) * d)
          map_one' := by simp
          map_mul' := fun x y => by
            apply Multiplicative.toAdd.injective
            simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_add, Prod.snd_add, Int.cast_add]
            ring }
        { toFun := fun g =>
            let q := Multiplicative.toAdd g
            Multiplicative.ofAdd ((q.1 : ZMod 3) * c1 + (q.2 : ZMod 3) * c2)
          map_one' := by simp
          map_mul' := fun x y => by
            apply Multiplicative.toAdd.injective
            simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_add, Prod.snd_add, Int.cast_add]
            ring }
        (by
          intro g
          apply MonoidHom.ext
          intro v
          apply Multiplicative.toAdd.injective
          have hstep : ∀ u : Multiplicative (ℤ × ℤ),
              (((Multiplicative.toAdd (mulAutOrder3 u)).1 +
                (Multiplicative.toAdd (mulAutOrder3 u)).2 : ℤ) : ZMod 3) =
              (((Multiplicative.toAdd u).1 + (Multiplicative.toAdd u).2 : ℤ) : ZMod 3) := by
            intro u
            rcases hu : Multiplicative.toAdd u with ⟨x, y⟩
            dsimp [mulAutOrder3]
            rw [hu]
            push_cast
            have h3 : (3 : ZMod 3) = 0 := by decide
            linear_combination -(y : ZMod 3) * h3
          have hstep_inv : ∀ u : Multiplicative (ℤ × ℤ),
              (((Multiplicative.toAdd (mulAutOrder3⁻¹ u)).1 +
                (Multiplicative.toAdd (mulAutOrder3⁻¹ u)).2 : ℤ) : ZMod 3) =
              (((Multiplicative.toAdd u).1 + (Multiplicative.toAdd u).2 : ℤ) : ZMod 3) := by
            intro u
            have := hstep (mulAutOrder3⁻¹ u)
            simpa using this.symm
          have hpow : ∀ (k : ℤ) (u : Multiplicative (ℤ × ℤ)),
              (((Multiplicative.toAdd ((mulAutOrder3 ^ k) u)).1 +
                (Multiplicative.toAdd ((mulAutOrder3 ^ k) u)).2 : ℤ) : ZMod 3) =
              (((Multiplicative.toAdd u).1 + (Multiplicative.toAdd u).2 : ℤ) : ZMod 3) := by
            intro k
            induction k using Int.induction_on with
            | zero => intro u; simp
            | succ n ih =>
              intro u
              rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, MulAut.mul_apply, hstep, ih]
            | pred n ih =>
              intro u
              rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, MulAut.mul_apply, hstep_inv, ih]
          have hact : (actPi1_3 g) v = (mulAutOrder3 ^ (Multiplicative.toAdd g).1) v := rfl
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
            MonoidHom.coe_mk, OneHom.coe_mk, hact, toAdd_mul, toAdd_inv, toAdd_ofAdd, hpow]
          ring)
  let g1 : Pi1_3 := SemidirectProduct.inr (Multiplicative.ofAdd (1, 0))
  let g2 : Pi1_3 := SemidirectProduct.inr (Multiplicative.ofAdd (0, 1))
  let f1 : Pi1_3 := SemidirectProduct.inl (Multiplicative.ofAdd (1, 0))
  let f2 : Pi1_3 := SemidirectProduct.inl (Multiplicative.ofAdd (0, 1))
  let ePi3 : Pi1H1_3 ≃ₗ[ZMod 3] (ZMod 3 × ZMod 3 × ZMod 3) :=
    { toFun := fun φ =>
        (Multiplicative.toAdd (Additive.toMul φ g1),
         Multiplicative.toAdd (Additive.toMul φ g2),
         Multiplicative.toAdd (Additive.toMul φ f1))
      map_add' := fun φ ψ => by
        ext <;> (dsimp only; rw [toMul_add, MonoidHom.mul_apply, toAdd_mul]; rfl)
      map_smul' := fun _ _ => by ext <;> rfl
      invFun := mkHom3
      left_inv := fun φ => by
        apply Additive.toMul.injective
        have hf2_eq : Additive.toMul φ f2 = Additive.toMul φ f1 := by
          have hconj : g1 * f1 = f2 * g1 := by
            apply SemidirectProduct.ext
            · change (1 : Multiplicative (ℤ × ℤ)) *
                  actPi1_3 (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (1, 0)) =
                Multiplicative.ofAdd (0, 1) * actPi1_3 1 1
              rw [one_mul, map_one, mul_one]
              change (mulAutOrder3 ^ (1 : ℤ)) (Multiplicative.ofAdd (1, 0)) = Multiplicative.ofAdd (0, 1)
              rw [zpow_one]; rfl
            · change Multiplicative.ofAdd (1, 0) * 1 = 1 * Multiplicative.ofAdd (1, 0)
              rw [mul_one, one_mul]
          have h := congrArg (fun x => Additive.toMul φ x) hconj
          simp only [map_mul] at h
          rw [mul_comm (Additive.toMul φ f2)] at h
          exact (mul_left_cancel h).symm
        ext ⟨v, g⟩
        rcases hv : Multiplicative.toAdd v with ⟨a, b⟩
        rcases hg : Multiplicative.toAdd g with ⟨m, n⟩
        have hv_eq : v = Multiplicative.ofAdd (1, 0) ^ a * Multiplicative.ofAdd (0, 1) ^ b := by
          apply Multiplicative.toAdd.injective
          simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
          rw [hv]; ext <;> simp
        have hg_eq : g = Multiplicative.ofAdd (1, 0) ^ m * Multiplicative.ofAdd (0, 1) ^ n := by
          apply Multiplicative.toAdd.injective
          simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
          rw [hg]; ext <;> simp
        have hsplit : (⟨v, g⟩ : Pi1_3) = (f1 ^ a * f2 ^ b) * (g1 ^ m * g2 ^ n) := by
          have h1 : (⟨v, g⟩ : Pi1_3) = SemidirectProduct.inl v * SemidirectProduct.inr g := by
            ext <;> simp
          rw [h1, hv_eq, hg_eq, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow]
        have hval : ∀ ψ : Pi1_3 →* Multiplicative (ZMod 3),
            Multiplicative.toAdd (ψ ⟨v, g⟩) =
              (a : ZMod 3) * Multiplicative.toAdd (ψ f1) + (b : ZMod 3) * Multiplicative.toAdd (ψ f2) +
              (m : ZMod 3) * Multiplicative.toAdd (ψ g1) + (n : ZMod 3) * Multiplicative.toAdd (ψ g2) := by
          intro ψ
          rw [hsplit, ψ.map_mul, ψ.map_mul, ψ.map_mul,
            ψ.map_zpow, ψ.map_zpow, ψ.map_zpow, ψ.map_zpow,
            toAdd_mul, toAdd_mul, toAdd_mul, toAdd_zpow, toAdd_zpow, toAdd_zpow, toAdd_zpow,
            zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
          ring
        apply Multiplicative.toAdd.injective
        rw [hval, hval, hf2_eq]
        simp only [mkHom3, toMul_ofMul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr,
          MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, f1, f2, g1, g2, Int.cast_add]
        ring
      right_inv := fun ⟨c1, c2, d⟩ => by
        simp [mkHom3, g1, g2, f1] }
  exact ⟨hfinDual, hfinDualp, hfinS3, ⟨eS3.trans ePi3.symm⟩⟩

/-! ## Section 7: Scissors Identity, Bondarko Low-Degree Poincare Realization, Non-Membership -/

private lemma card_geomBasePts (k : Type) [Field k] :
    Nat.card (geomBasePts k) = geomCopies k := by
  let K := AlgebraicClosure k
  let ι := algebraMap k K
  by_cases h2 : (2 : k) = 0
  · have h2K : (2 : K) = 0 := by rw [← map_ofNat ι 2, h2, map_zero]
    let ω := (chosenOmega k).1
    have hω : ω ^ 2 + ω + 1 = 0 := (chosenOmega k).2
    have hne : ω ≠ ω + 1 := fun h => one_ne_zero (by linear_combination -h)
    have hω1 : (ω + 1) ^ 2 + (ω + 1) + 1 = 0 := by
      linear_combination hω + (ω + 1) * h2K
    have he : geomBasePts k ≃ Bool :=
      { toFun := fun ⟨t, _⟩ => decide (t = ω)
        invFun := fun b => if b then ⟨ω, Or.inr ⟨h2K, hω⟩⟩ else ⟨ω + 1, Or.inr ⟨h2K, hω1⟩⟩
        left_inv := fun ⟨t, ht⟩ => by
          rcases ht with hodd | ⟨_, hquad⟩
          · exfalso; rw [h2K] at hodd; norm_num at hodd
          · have hfac : (t - ω) * (t - (ω + 1)) = 0 := by
              linear_combination hquad + hω - (t * ω + t + 1) * h2K
            rcases mul_eq_zero.mp hfac with h1 | h2'
            · have ht1 := sub_eq_zero.mp h1; subst ht1; simp
              rfl
            · have ht2 := sub_eq_zero.mp h2'; subst ht2; simp [hne.symm]
              rfl
        right_inv := fun b => by cases b <;> simp [hne.symm] }
    rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_bool]
    simp [geomCopies, h2]
  · have h2K : (2 : K) ≠ 0 := fun h0 => h2 (ι.injective (by rw [map_ofNat, map_zero]; exact h0))
    have he : geomBasePts k ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨(2 : K)⁻¹, Or.inl (by simp [mul_inv_cancel₀ h2K])⟩
        left_inv := fun ⟨t, ht⟩ => by
          rcases ht with hodd | ⟨h20, _⟩
          · apply Subtype.ext
            have : (2 : K) * t = 1 := sub_eq_zero.mp hodd
            field_simp [h2K]; linear_combination this.symm
          · exact (h2K h20).elim
        right_inv := fun _ => rfl }
    rw [Nat.card_congr he, Nat.card_unique]
    simp [geomCopies, h2]

private lemma delta_scissors_eq (c : ℕ) :
    classOf c VarGen.Delta =
      lefschetz c ^ 6 +
        (c : ℤ) * (classOf c VarGen.Ep * classOf c VarGen.P1 - classOf c VarGen.S) := by
  have hrel : ∀ p ∈ scissorsIdeal c, Ideal.Quotient.mk (scissorsIdeal c) p = 0 :=
    fun p hp => Ideal.Quotient.eq_zero_iff_mem.mpr hp
  have hP1 : classOf c VarGen.P1 = 1 + lefschetz c := by
    have h0 := hrel (X VarGen.P1 - (1 + X VarGen.A1)) (Ideal.subset_span (by simp))
    simp only [map_sub, map_add, map_one] at h0
    exact sub_eq_zero.mp h0
  have hEp : classOf c VarGen.Ep = 1 + classOf c VarGen.Ep_aff := by
    have h0 := hrel (X VarGen.Ep - (1 + X VarGen.Ep_aff)) (Ideal.subset_span (by simp))
    simp only [map_sub, map_add, map_one] at h0
    exact sub_eq_zero.mp h0
  have hS : classOf c VarGen.S = classOf c VarGen.S_aff + classOf c VarGen.Ep + classOf c VarGen.E_aff := by
    have h0 := hrel (X VarGen.S - (X VarGen.S_aff + X VarGen.Ep + X VarGen.E_aff))
      (Ideal.subset_span (by simp))
    simp only [map_sub, map_add] at h0
    exact sub_eq_zero.mp h0
  have hD : classOf c VarGen.Delta =
      lefschetz c ^ 6 - (c : ℤ) * (classOf c VarGen.S_aff + classOf c VarGen.E_aff) +
        (c : ℤ) * (classOf c VarGen.Ep_aff * lefschetz c + lefschetz c) := by
    have h0 := hrel
      (X VarGen.Delta -
        (X VarGen.A1 ^ 6
          - (c : MvPolynomial VarGen ℤ) * (X VarGen.S_aff + X VarGen.E_aff)
          + (c : MvPolynomial VarGen ℤ) * (X VarGen.Ep_aff * X VarGen.A1 + X VarGen.A1)))
      (Ideal.subset_span (by simp))
    simp only [map_sub, map_add, map_mul, map_pow, map_natCast] at h0
    have h1 := sub_eq_zero.mp h0
    simpa [classOf, lefschetz] using h1
  rw [hD, hP1, hS, hEp]
  ring

private lemma betti_values (k : Type) [Field k] :
    b1E k = 2 ∧ b1Ep k = 2 ∧ b1S k = (if (2 : k) = 0 then 3 else 4) := by
  let K := AlgebraicClosure k
  let ι := algebraMap k K
  by_cases h2 : (2 : k) = 0
  · have h2K : (2 : K) = 0 := by rw [← map_ofNat ι 2, h2, map_zero]
    have h3 := E3Tors_and_S3H1_and_Pi1H1_3 h2K (chosenOmega k).1 (chosenOmega k).2
    simp only [b1E, b1Ep, b1S, h2, ↓reduceIte]
    exact ⟨h3.1, h3.2.1, h3.2.2.1⟩
  · have h2K : (2 : K) ≠ 0 := fun h0 => h2 (ι.injective (by rw [map_ofNat, map_zero]; exact h0))
    have h2res := S2H1_and_Pi1H1_2_equiv (K := K) h2K
    obtain ⟨eEp⟩ := E2pTors_linearEquiv (K := K) h2K
    have hfinEp : Module.finrank (ZMod 2) (Dual2 (E2pTors K)) = 2 := by
      let eD : Dual2 (E2pTors K) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
        { toFun := fun φ => (φ (eEp.symm (1, 0)), φ (eEp.symm (0, 1)))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun ab =>
            (((LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)).smulRight ab.1) +
             ((LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)).smulRight ab.2)).comp eEp.toLinearMap
          left_inv := fun φ => by
            ext v
            obtain ⟨⟨a, b⟩, rfl⟩ := eEp.symm.surjective v
            have hv : eEp.symm (a, b) = a • eEp.symm (1, 0) + b • eEp.symm (0, 1) := by
              have : (a, b) = a • (1, 0) + b • (0, 1) := by ext <;> simp
              rw [this, map_add, map_smul, map_smul]
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
              LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.fst_apply, LinearMap.snd_apply,
              smul_eq_mul]
            rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          right_inv := fun ⟨a, b⟩ => by
            ext <;> simp }
      rw [eD.finrank_eq, Module.finrank_prod, Module.finrank_self]
    simp only [b1E, b1Ep, b1S, h2, ↓reduceIte]
    exact ⟨h2res.1, hfinEp, h2res.2.1⟩

private lemma poincare_and_non_tate (k : Type) [Field k] :
    (∃ μ : K0Scissors (geomCopies k) →+* TrivSqZeroExt ℤ ℤ,
      μ (lefschetz (geomCopies k)) = 0 ∧
      μ (classOf (geomCopies k) VarGen.P1) = TrivSqZeroExt.inl 1 ∧
      μ (classOf (geomCopies k) VarGen.E) = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (b1E k : ℤ) ∧
      μ (classOf (geomCopies k) VarGen.Ep) = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (b1Ep k : ℤ) ∧
      μ (classOf (geomCopies k) VarGen.S) = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (b1S k : ℤ) ∧
      (μ (classOf (geomCopies k) VarGen.Delta)).snd = -2 ∧
      ∀ Q : Polynomial ℤ, (μ (Polynomial.aeval (lefschetz (geomCopies k)) Q)).snd = 0) ∧
    ∀ Q : Polynomial ℤ,
      classOf (geomCopies k) VarGen.Delta ≠ Polynomial.aeval (lefschetz (geomCopies k)) Q := by
  let c := geomCopies k
  let val : VarGen → TrivSqZeroExt ℤ ℤ
    | .A1 => 0
    | .P1 => TrivSqZeroExt.inl 1
    | .E => TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (b1E k : ℤ)
    | .E_aff => TrivSqZeroExt.inr (b1E k : ℤ)
    | .Ep => TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (b1Ep k : ℤ)
    | .Ep_aff => TrivSqZeroExt.inr (b1Ep k : ℤ)
    | .S => TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (b1S k : ℤ)
    | .S_aff => TrivSqZeroExt.inr ((b1S k : ℤ) - (b1Ep k : ℤ) - (b1E k : ℤ))
    | .Delta => TrivSqZeroExt.inr ((c : ℤ) * ((b1Ep k : ℤ) - (b1S k : ℤ)))
  let μRaw : MvPolynomial VarGen ℤ →+* TrivSqZeroExt ℤ ℤ :=
    MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom ℤ ℤ) val
  have hkill : ∀ p ∈ scissorsIdeal c, μRaw p = 0 := by
    have hle : scissorsIdeal c ≤ RingHom.ker μRaw := by
      rw [scissorsIdeal, Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · change μRaw (X VarGen.P1 - (1 + X VarGen.A1)) = 0
        apply TrivSqZeroExt.ext <;> simp [μRaw, val]
      · change μRaw (X VarGen.E - (1 + X VarGen.E_aff)) = 0
        apply TrivSqZeroExt.ext <;> simp [μRaw, val]
      · change μRaw (X VarGen.Ep - (1 + X VarGen.Ep_aff)) = 0
        apply TrivSqZeroExt.ext <;> simp [μRaw, val]
      · change μRaw (X VarGen.S - (X VarGen.S_aff + X VarGen.Ep + X VarGen.E_aff)) = 0
        apply TrivSqZeroExt.ext <;> (simp [μRaw, val]; try ring)
      · change μRaw (X VarGen.Delta -
            (X VarGen.A1 ^ 6
              - (c : MvPolynomial VarGen ℤ) * (X VarGen.S_aff + X VarGen.E_aff)
              + (c : MvPolynomial VarGen ℤ) * (X VarGen.Ep_aff * X VarGen.A1 + X VarGen.A1))) = 0
        apply TrivSqZeroExt.ext <;> (simp [μRaw, val]; try ring)
    exact fun p hp => hle hp
  let μ : K0Scissors c →+* TrivSqZeroExt ℤ ℤ := Ideal.Quotient.lift (scissorsIdeal c) μRaw hkill
  have hμ_gen : ∀ g : VarGen, μ (classOf c g) = val g := fun g => by
    simp [μ, classOf, μRaw]
  have ⟨hE, hEp, hS⟩ := betti_values k
  have hΔ_snd : (μ (classOf c VarGen.Delta)).snd = -2 := by
    rw [hμ_gen]
    dsimp [val, c, geomCopies]
    rw [hEp, hS]
    by_cases h2 : (2 : k) = 0 <;> simp [h2]
  have hTate_snd : ∀ Q : Polynomial ℤ, (μ (Polynomial.aeval (lefschetz c) Q)).snd = 0 := by
    intro Q
    have hcomp : μ (Polynomial.aeval (lefschetz c) Q) =
        Polynomial.eval₂ (TrivSqZeroExt.inlHom ℤ ℤ) (μ (lefschetz c)) Q := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      apply RingHom.ext_int
    rw [hcomp, hμ_gen]
    change (Polynomial.eval₂ (TrivSqZeroExt.inlHom ℤ ℤ) 0 Q).snd = 0
    rw [Polynomial.eval₂_at_zero]
    simp
  refine ⟨⟨μ, hμ_gen VarGen.A1, hμ_gen VarGen.P1, hμ_gen VarGen.E, hμ_gen VarGen.Ep,
    hμ_gen VarGen.S, hΔ_snd, hTate_snd⟩, ?_⟩
  intro Q heq
  have h1 := congrArg (fun z => (μ z).snd) heq
  rw [hΔ_snd, hTate_snd Q] at h1
  omega

private lemma f2_no_omega : IsEmpty { t : ZMod 2 // t ^ 2 + t + 1 = 0 } :=
  ⟨fun ⟨t, ht⟩ => by fin_cases t <;> revert ht <;> decide⟩

end

end OMA.Proof_mo_239171

/-! ## Section 8: Top-Level Solution Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_239171.main := by
  refine ⟨⟨inferInstance, OMA.Proof_mo_239171.finiteType_R_Delta⟩,
    fun F _ => ⟨OMA.Proof_mo_239171.disjoint_V, OMA.Proof_mo_239171.disjoint_W,
      ⟨OMA.Proof_mo_239171.pinchEquiv F⟩⟩,
    fun F _ _ => OMA.Proof_mo_239171.universal_point_count F,
    fun K _ h2 => ⟨OMA.Proof_mo_239171.E2K_isElliptic h2, OMA.Proof_mo_239171.E2'K_isElliptic h2,
      fun PQ => OMA.Proof_mo_239171.sigma2_free_involution PQ⟩,
    fun K _ _ h2 => ?_,
    fun F _ _ h2 => OMA.Proof_mo_239171.card_S2FrobPts h2,
    fun K _ h2 => ⟨OMA.Proof_mo_239171.E3K_isElliptic h2, OMA.Proof_mo_239171.E3'K_isElliptic h2,
      fun ω hω PQ => OMA.Proof_mo_239171.sigma3_free_order3 ω hω PQ⟩,
    fun K _ _ h2 ω hω => ?_,
    fun F _ _ h2 ω hω => OMA.Proof_mo_239171.card_S3FrobPts h2 ω hω,
    OMA.Proof_mo_239171.f2_no_omega,
    fun k _ => ?_⟩
  · have hS2 := OMA.Proof_mo_239171.S2H1_and_Pi1H1_2_equiv (K := K) h2
    obtain ⟨eEp⟩ := OMA.Proof_mo_239171.E2pTors_linearEquiv (K := K) h2
    have hfinEp : Module.finrank (ZMod 2) (OMA.S_mo_239171.Dual2 (OMA.S_mo_239171.E2pTors K)) = 2 := by
      let eD : OMA.S_mo_239171.Dual2 (OMA.S_mo_239171.E2pTors K) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
        { toFun := fun φ => (φ (eEp.symm (1, 0)), φ (eEp.symm (0, 1)))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun ab =>
            (((LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)).smulRight ab.1) +
             ((LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)).smulRight ab.2)).comp eEp.toLinearMap
          left_inv := fun φ => by
            ext v
            obtain ⟨⟨a, b⟩, rfl⟩ := eEp.symm.surjective v
            have hv : eEp.symm (a, b) = a • eEp.symm (1, 0) + b • eEp.symm (0, 1) := by
              have : (a, b) = a • (1, 0) + b • (0, 1) := by ext <;> simp
              rw [this, map_add, map_smul, map_smul]
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
              LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.fst_apply, LinearMap.snd_apply,
              smul_eq_mul]
            rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          right_inv := fun ⟨a, b⟩ => by
            ext <;> simp }
      rw [eD.finrank_eq, Module.finrank_prod, Module.finrank_self]
    exact ⟨OMA.Proof_mo_239171.V1_equiv_S2AffPts h2, hS2.1, hfinEp, hS2.2.1, hS2.2.2⟩
  · have h3 := OMA.Proof_mo_239171.E3Tors_and_S3H1_and_Pi1H1_3 h2 ω hω
    exact ⟨OMA.Proof_mo_239171.V3_equiv_S3AffPts h2 ω hω, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩
  · have hnt := OMA.Proof_mo_239171.poincare_and_non_tate k
    exact ⟨OMA.Proof_mo_239171.card_geomBasePts k,
      OMA.Proof_mo_239171.delta_scissors_eq (OMA.S_mo_239171.geomCopies k),
      hnt.1, hnt.2⟩

