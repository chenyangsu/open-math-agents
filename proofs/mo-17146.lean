import OMAStatements.S_mo_17146

/-!
# Proof of MathOverflow 17146: Positivity properties of virtual Hodge numbers of Calabi-Yaus

Source: https://mathoverflow.net/questions/17146
Credit: @chenyangsu (proof following @Cameron-Lyons, note #2673764)
-/

namespace Mo17146Proof

open OMA.S_mo_17146

/-! ## Section 1: E-Polynomial Coefficient Calculus and Outer-Edge Positivity -/

private lemma finsupp_pair_inj {p₁ q₁ p₂ q₂ : ℕ}
    (h : Finsupp.single (0 : Fin 2) p₁ + Finsupp.single 1 q₁ =
      Finsupp.single 0 p₂ + Finsupp.single 1 q₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  have h0 := Finsupp.ext_iff.mp h 0
  have h1 := Finsupp.ext_iff.mp h 1
  simp at h0 h1
  exact ⟨h0, h1⟩

private lemma uVar_pow_mul_vVar_pow (a b : ℕ) :
    uVar ^ a * vVar ^ b =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) (1 : ℤ) := by
  simp only [uVar, vVar, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]

private lemma qVar_pow_eq (k : ℕ) :
    qVar ^ k =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 k) (1 : ℤ) := by
  rw [qVar, mul_pow, uVar_pow_mul_vVar_pow]

private lemma ePQ_zero (p q : ℕ) : ePQ 0 p q = 0 := by
  simp [ePQ]

private lemma ePQ_add (E₁ E₂ : EPoly) (p q : ℕ) :
    ePQ (E₁ + E₂) p q = ePQ E₁ p q + ePQ E₂ p q := by
  simp [ePQ, MvPolynomial.coeff_add]

private lemma ePQ_sub (E₁ E₂ : EPoly) (p q : ℕ) :
    ePQ (E₁ - E₂) p q = ePQ E₁ p q - ePQ E₂ p q := by
  simp [ePQ, MvPolynomial.coeff_sub]

private lemma ePQ_neg (E : EPoly) (p q : ℕ) :
    ePQ (-E) p q = -ePQ E p q := by
  simp [ePQ, MvPolynomial.coeff_neg]

private lemma ePQ_smul (a : ℤ) (E : EPoly) (p q : ℕ) :
    ePQ (a • E) p q = a * ePQ E p q := by
  unfold ePQ
  exact MvPolynomial.coeff_smul _ _ _

private lemma ePQ_sum {ι : Type*} (s : Finset ι) (f : ι → EPoly) (p q : ℕ) :
    ePQ (∑ i ∈ s, f i) p q = ∑ i ∈ s, ePQ (f i) p q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ePQ_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, ePQ_add, ih]

private lemma ePQ_monom (a b p q : ℕ) :
    ePQ (uVar ^ a * vVar ^ b) p q = if p = a ∧ q = b then 1 else 0 := by
  rw [uVar_pow_mul_vVar_pow, ePQ, MvPolynomial.coeff_monomial]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 (finsupp_pair_inj h1.symm)
  · exfalso; exact h1 (by rw [h2.1, h2.2])
  · rfl

private lemma ePQ_qVar_pow (k p q : ℕ) :
    ePQ (qVar ^ k) p q = if p = k ∧ q = k then 1 else 0 := by
  rw [qVar, mul_pow, ePQ_monom]

private lemma ePQ_one (p q : ℕ) :
    ePQ 1 p q = if p = 0 ∧ q = 0 then 1 else 0 := by
  simpa using ePQ_monom 0 0 p q

private lemma ePQ_natCast (n p q : ℕ) :
    ePQ (n : EPoly) p q = if p = 0 ∧ q = 0 then (n : ℤ) else 0 := by
  have h : (n : EPoly) = (n : ℤ) • (1 : EPoly) := by simp
  rw [h, ePQ_smul, ePQ_one]
  split_ifs <;> simp

private lemma ePQ_uVar (p q : ℕ) :
    ePQ uVar p q = if p = 1 ∧ q = 0 then 1 else 0 := by
  simpa using ePQ_monom 1 0 p q

private lemma ePQ_vVar (p q : ℕ) :
    ePQ vVar p q = if p = 0 ∧ q = 1 then 1 else 0 := by
  simpa using ePQ_monom 0 1 p q

private lemma ePQ_qVar (p q : ℕ) :
    ePQ qVar p q = if p = 1 ∧ q = 1 then 1 else 0 := by
  simpa using ePQ_qVar_pow 1 p q

private lemma ePQ_smoothProjHodge {d : ℕ} (H : SmoothProjHodge d) (p q : ℕ) :
    ePQ H.ePoly p q = (-1 : ℤ) ^ (p + q) * (H.h p q : ℤ) := by
  unfold SmoothProjHodge.ePoly
  rw [ePQ_sum]
  simp_rw [ePQ_sum, ePQ_smul, ePQ_monom]
  by_cases hp : p ≤ d
  · by_cases hq : q ≤ d
    · rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · simp
        · intro b _ hbq
          simp [hbq.symm]
        · intro hq'; exact (hq' (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))).elim
      · intro a _ hap
        apply Finset.sum_eq_zero
        intro b _
        simp [hap.symm]
      · intro hp'; exact (hp' (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))).elim
    · have hq' : d < q := Nat.lt_of_not_ge hq
      have hv : H.h p q = 0 := H.vanish p q (Or.inr hq')
      rw [hv]
      simp only [Nat.cast_zero, mul_zero]
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro b hb
      have hb' : b ≠ q := by
        have := Finset.mem_range.mp hb
        omega
      simp [hb'.symm]
  · have hp' : d < p := Nat.lt_of_not_ge hp
    have hv : H.h p q = 0 := H.vanish p q (Or.inl hp')
    rw [hv]
    simp only [Nat.cast_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b _
    have ha' : a ≠ p := by
      have := Finset.mem_range.mp ha
      omega
    simp [ha'.symm]

private lemma ePQ_resolutionData {d : ℕ} (R : ResolutionData d) (p q : ℕ) :
    ePQ R.ePoly p q =
      (-1 : ℤ) ^ (p + q) * (R.hodge.h p q : ℤ) -
        ePQ R.eExc p q + ePQ R.eSing p q - ePQ R.eDiv p q := by
  unfold ResolutionData.ePoly
  rw [ePQ_sub, ePQ_add, ePQ_sub, ePQ_smoothProjHodge]

private lemma part1 :
    ∀ (d : ℕ), 1 ≤ d → ∀ (R : ResolutionData d),
      ePQ R.ePoly d d = 1 ∧
      (∀ p q, d < p ∨ d < q → ePQ R.ePoly p q = 0) ∧
      (∀ p q, ePQ R.ePoly p q = ePQ R.ePoly q p) ∧
      (∀ q, q ≤ d → 0 ≤ (-1 : ℤ) ^ (d + q) * ePQ R.ePoly d q) ∧
      (∀ p, p ≤ d → 0 ≤ (-1 : ℤ) ^ (p + d) * ePQ R.ePoly p d) := by
  intro d hd R
  have hdm : d - 1 < d := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ePQ_resolutionData,
      R.exc_dim.1 d d (Or.inl hdm), R.sing_dim.1 d d (Or.inl hdm), R.div_dim.1 d d (Or.inl hdm)]
    have hdd : R.hodge.h d d = 1 := by
      have := R.hodge.duality d d le_rfl le_rfl
      simpa [Nat.sub_self, R.hodge.connected] using this
    have heven : (-1 : ℤ) ^ (d + d) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    simp [hdd, heven]
  · intro p q hpq
    have hpq' : d - 1 < p ∨ d - 1 < q := by omega
    rw [ePQ_resolutionData, R.hodge.vanish p q hpq,
      R.exc_dim.1 p q hpq', R.sing_dim.1 p q hpq', R.div_dim.1 p q hpq']
    simp
  · intro p q
    rw [ePQ_resolutionData, ePQ_resolutionData, R.hodge.symm p q, Nat.add_comm p q,
      R.exc_dim.2 p q, R.sing_dim.2 p q, R.div_dim.2 p q]
  · intro q _
    rw [ePQ_resolutionData,
      R.exc_dim.1 d q (Or.inl hdm), R.sing_dim.1 d q (Or.inl hdm), R.div_dim.1 d q (Or.inl hdm)]
    simp only [sub_zero, add_zero]
    have hsq : ((-1 : ℤ) ^ (d + q)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [← mul_assoc, ← sq, hsq, one_mul]
    exact Nat.cast_nonneg _
  · intro p _
    rw [ePQ_resolutionData,
      R.exc_dim.1 p d (Or.inr hdm), R.sing_dim.1 p d (Or.inr hdm), R.div_dim.1 p d (Or.inr hdm)]
    simp only [sub_zero, add_zero]
    have hsq : ((-1 : ℤ) ^ (p + d)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [← mul_assoc, ← sq, hsq, one_mul]
    exact Nat.cast_nonneg _

/-! ## Section 2: Concrete Geometric Constructions and Exact Stratifications -/

private lemma gmComplement_equiv : Nonempty (gmComplement ≃ ℂˣ) := by
  let ratio : ProjSpace 1 → ℂ :=
    Projectivization.lift (fun v => v.1 0 / v.1 1) (by
      intro a b c hbc
      have hc : c ≠ 0 := by
        intro h
        exact a.2 (by simpa [h] using hbc)
      change a.1 0 / a.1 1 = b.1 0 / b.1 1
      rw [hbc]
      simp [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc])
  have hratio_ne : ∀ x : gmComplement, ratio x.1 ≠ 0 := by
    rintro ⟨x, v, hv, rfl, hne⟩
    have hv0 : v 0 ≠ 0 := left_ne_zero_of_mul hne
    have hv1 : v 1 ≠ 0 := right_ne_zero_of_mul hne
    change v 0 / v 1 ≠ 0
    exact div_ne_zero hv0 hv1
  let toFun : gmComplement → ℂˣ := fun x => Units.mk0 (ratio x.1) (hratio_ne x)
  let invFun : ℂˣ → gmComplement := fun t =>
    let v : Fin 2 → ℂ := ![(t : ℂ), 1]
    have hv : v ≠ 0 := by
      intro h
      have := congrFun h 1
      simp [v] at this
    ⟨Projectivization.mk ℂ v hv, ⟨v, hv, rfl, by simp [v, t.ne_zero]⟩⟩
  refine ⟨⟨toFun, invFun, ?_, ?_⟩⟩
  · rintro ⟨x, v, hv, rfl, hne⟩
    apply Subtype.ext
    have hv1 : v 1 ≠ 0 := right_ne_zero_of_mul hne
    dsimp only [toFun, invFun]
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (v 1)⁻¹ (inv_ne_zero hv1), ?_⟩
    ext i
    fin_cases i
    · change (v 1)⁻¹ * v 0 = v 0 / v 1
      rw [div_eq_inv_mul]
    · change (v 1)⁻¹ * v 1 = 1
      exact inv_mul_cancel₀ hv1
  · intro t
    apply Units.ext
    change (t : ℂ) / 1 = (t : ℂ)
    exact div_one _

private lemma hirz_homog (r : ℕ) (p q : SplitBundlePre 1 1) (lam mu : ℂˣ)
    (h1 : ∀ i, q.1.1 i = (lam : ℂ) * p.1.1 i)
    (h2 : ∀ j, q.1.2 j = (mu : ℂ) * (lam : ℂ) ^ hirzWeights r j * p.1.2 j) :
    hirzAnticanonicalPoly r q =
      (lam : ℂ) ^ (anticanonicalBideg 1 1 (hirzWeights r)).1 *
      (mu : ℂ) ^ (anticanonicalBideg 1 1 (hirzWeights r)).2 *
      hirzAnticanonicalPoly r p := by
  have hb1 : (anticanonicalBideg 1 1 (hirzWeights r)).1 = r + 2 := by
    simp [anticanonicalBideg, hirzWeights, Fin.sum_univ_two]
    omega
  have hb2 : (anticanonicalBideg 1 1 (hirzWeights r)).2 = 2 := rfl
  rw [hb1, hb2]
  unfold hirzAnticanonicalPoly
  have hprod :
      ∏ j ∈ Finset.range (r + 1), (q.1.1 0 - ((j + 1 : ℕ) : ℂ) * q.1.1 1) =
        (lam : ℂ) ^ (r + 1) *
          ∏ j ∈ Finset.range (r + 1), (p.1.1 0 - ((j + 1 : ℕ) : ℂ) * p.1.1 1) := by
    have hterm : ∀ j ∈ Finset.range (r + 1),
        q.1.1 0 - ((j + 1 : ℕ) : ℂ) * q.1.1 1 =
          (lam : ℂ) * (p.1.1 0 - ((j + 1 : ℕ) : ℂ) * p.1.1 1) := by
      intro j _
      rw [h1 0, h1 1]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hprod, h2 0, h1 1]
  simp only [hirzWeights, Matrix.cons_val_zero, pow_zero, mul_one]
  ring

private lemma hirz_complement_equiv (r : ℕ) :
    Nonempty (hirzComplement r ≃
      ({ z : ℂ // ∀ j ∈ Finset.range (r + 1), z ≠ ((j + 1 : ℕ) : ℂ) } × ℂ)) := by
  let coords : SplitProjBundle 1 1 (hirzWeights r) → ℂ × ℂ :=
    Quotient.lift (fun p => (p.1.1 0 / p.1.1 1, p.1.2 1 / (p.1.2 0 * p.1.1 1 ^ r))) (by
      intro p q ⟨lam, mu, h1, h2⟩
      apply Prod.ext
      · rw [h1 0, h1 1, mul_div_mul_left _ _ lam.ne_zero]
      · rw [h2 1, h2 0, h1 1]
        simp only [hirzWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
          pow_zero, mul_one]
        have hmul : (mu : ℂ) * (lam : ℂ) ^ r ≠ 0 :=
          mul_ne_zero mu.ne_zero (pow_ne_zero r lam.ne_zero)
        have hrew : (mu : ℂ) * p.1.2 0 * ((lam : ℂ) * p.1.1 1) ^ r =
            ((mu : ℂ) * (lam : ℂ) ^ r) * (p.1.2 0 * p.1.1 1 ^ r) := by
          rw [mul_pow]; ring
        rw [hrew, mul_div_mul_left _ _ hmul])
  have hmem_ne : ∀ x : hirzComplement r, ∀ j ∈ Finset.range (r + 1),
      (coords x.1).1 ≠ ((j + 1 : ℕ) : ℂ) := by
    rintro ⟨x, p, rfl, hne⟩ j hj
    have hprod_ne : p.1.1 1 *
        ∏ i ∈ Finset.range (r + 1), (p.1.1 0 - ((i + 1 : ℕ) : ℂ) * p.1.1 1) ≠ 0 :=
      right_ne_zero_of_mul hne
    have hu1 : p.1.1 1 ≠ 0 := left_ne_zero_of_mul hprod_ne
    have hfac : p.1.1 0 - ((j + 1 : ℕ) : ℂ) * p.1.1 1 ≠ 0 := by
      have hpne := right_ne_zero_of_mul hprod_ne
      rw [Finset.prod_ne_zero_iff] at hpne
      exact hpne j hj
    change p.1.1 0 / p.1.1 1 ≠ ((j + 1 : ℕ) : ℂ)
    intro heq
    apply hfac
    have h0 := (div_eq_iff hu1).mp heq
    rw [h0, sub_self]
  let toFun : hirzComplement r →
      ({ z : ℂ // ∀ j ∈ Finset.range (r + 1), z ≠ ((j + 1 : ℕ) : ℂ) } × ℂ) :=
    fun x => (⟨(coords x.1).1, hmem_ne x⟩, (coords x.1).2)
  let invFun : ({ z : ℂ // ∀ j ∈ Finset.range (r + 1), z ≠ ((j + 1 : ℕ) : ℂ) } × ℂ) →
      hirzComplement r := fun ⟨⟨z, hz⟩, y⟩ =>
    let p : SplitBundlePre 1 1 :=
      ⟨(![z, 1], ![1, y]),
        ⟨fun h => by have := congrFun h 1; simp at this,
         fun h => by have := congrFun h 0; simp at this⟩⟩
    have hne : hirzAnticanonicalPoly r p ≠ 0 := by
      unfold hirzAnticanonicalPoly
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_pow, one_mul, mul_one]
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      exact sub_ne_zero.mpr (hz j hj)
    ⟨Quotient.mk (SplitBundleSetoid 1 1 (hirzWeights r)) p, ⟨p, rfl, hne⟩⟩
  refine ⟨⟨toFun, invFun, ?_, ?_⟩⟩
  · rintro ⟨x, p, rfl, hne⟩
    apply Subtype.ext
    apply Quotient.sound
    have hv0_sq : p.1.2 0 ^ 2 ≠ 0 := left_ne_zero_of_mul hne
    have hv0 : p.1.2 0 ≠ 0 := by
      intro h; exact hv0_sq (by simp [h])
    have hu1 : p.1.1 1 ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hne)
    refine ⟨Units.mk0 (p.1.1 1) hu1, Units.mk0 (p.1.2 0) hv0, ?_, ?_⟩
    · intro i
      fin_cases i
      · change p.1.1 0 = p.1.1 1 * (p.1.1 0 / p.1.1 1)
        exact (mul_div_cancel₀ _ hu1).symm
      · change p.1.1 1 = p.1.1 1 * 1
        exact (mul_one _).symm
    · intro j
      fin_cases j
      · change p.1.2 0 = p.1.2 0 * p.1.1 1 ^ 0 * 1
        simp
      · change p.1.2 1 = p.1.2 0 * p.1.1 1 ^ r * (p.1.2 1 / (p.1.2 0 * p.1.1 1 ^ r))
        have hd : p.1.2 0 * p.1.1 1 ^ r ≠ 0 := mul_ne_zero hv0 (pow_ne_zero r hu1)
        exact (mul_div_cancel₀ _ hd).symm
  · rintro ⟨⟨z, hz⟩, y⟩
    apply Prod.ext
    · apply Subtype.ext
      change z / 1 = z
      exact div_one z
    · change y / (1 * 1 ^ r) = y
      simp

private lemma cusp_homog (n r : ℕ) (p q : SplitBundlePre (n + 1) 2) (lam mu : ℂˣ)
    (h1 : ∀ i, q.1.1 i = (lam : ℂ) * p.1.1 i)
    (h2 : ∀ j, q.1.2 j = (mu : ℂ) * (lam : ℂ) ^ cuspWeights r j * p.1.2 j) :
    cuspAnticanonicalPoly n r q =
      (lam : ℂ) ^ (anticanonicalBideg (n + 1) 2 (cuspWeights r)).1 *
      (mu : ℂ) ^ (anticanonicalBideg (n + 1) 2 (cuspWeights r)).2 *
      cuspAnticanonicalPoly n r p := by
  have hb1 : (anticanonicalBideg (n + 1) 2 (cuspWeights r)).1 = (n + 2) + 4 * r := by
    simp [anticanonicalBideg, cuspWeights, Fin.sum_univ_three]
    omega
  have hb2 : (anticanonicalBideg (n + 1) 2 (cuspWeights r)).2 = 3 := rfl
  rw [hb1, hb2]
  unfold cuspAnticanonicalPoly cuspRelPoly vertPencilPoly
  have hrel : q.1.2 1 ^ 2 * q.1.2 2 - q.1.2 0 ^ 3 =
      (lam : ℂ) ^ (3 * r) * (mu : ℂ) ^ 3 * (p.1.2 1 ^ 2 * p.1.2 2 - p.1.2 0 ^ 3) := by
    rw [h2 0, h2 1, h2 2]
    simp only [cuspWeights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, pow_zero, mul_one]
    have hpow : ((lam : ℂ) ^ r) ^ 3 = (lam : ℂ) ^ (3 * r) := by
      rw [← pow_mul, mul_comm]
    calc
      ((mu : ℂ) * p.1.2 1) ^ 2 * ((mu : ℂ) * (lam : ℂ) ^ (3 * r) * p.1.2 2) -
          ((mu : ℂ) * (lam : ℂ) ^ r * p.1.2 0) ^ 3
        = (lam : ℂ) ^ (3 * r) * (mu : ℂ) ^ 3 * (p.1.2 1 ^ 2 * p.1.2 2) -
          ((lam : ℂ) ^ r) ^ 3 * (mu : ℂ) ^ 3 * p.1.2 0 ^ 3 := by ring
      _ = (lam : ℂ) ^ (3 * r) * (mu : ℂ) ^ 3 * (p.1.2 1 ^ 2 * p.1.2 2 - p.1.2 0 ^ 3) := by
        rw [hpow]; ring
  have hprod :
      ∏ j ∈ Finset.range (n + 1 + r), (q.1.1 0 - ((j + 1 : ℕ) : ℂ) * q.1.1 1) =
        (lam : ℂ) ^ (n + 1 + r) *
          ∏ j ∈ Finset.range (n + 1 + r), (p.1.1 0 - ((j + 1 : ℕ) : ℂ) * p.1.1 1) := by
    have hterm : ∀ j ∈ Finset.range (n + 1 + r),
        q.1.1 0 - ((j + 1 : ℕ) : ℂ) * q.1.1 1 =
          (lam : ℂ) * (p.1.1 0 - ((j + 1 : ℕ) : ℂ) * p.1.1 1) := by
      intro j _
      rw [h1 0, h1 1]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hrel, hprod, h1 1]
  have hexp : (lam : ℂ) ^ (n + 2 + 4 * r) =
      (lam : ℂ) ^ (3 * r) * (lam : ℂ) * (lam : ℂ) ^ (n + 1 + r) := by
    calc
      (lam : ℂ) ^ (n + 2 + 4 * r) = (lam : ℂ) ^ ((3 * r + 1) + (n + 1 + r)) := by
        congr 1; omega
      _ = (lam : ℂ) ^ (3 * r) * (lam : ℂ) * (lam : ℂ) ^ (n + 1 + r) := by
        rw [pow_add, pow_succ]
  rw [hexp]
  ring

private noncomputable def cuspCellRaw (x' y' z' : ℂ) : ℂ ⊕ (ℂ × ℂ) :=
  if y' = 0 then Sum.inl (z' / x')
  else Sum.inr (x' / y', z' / y' - (x' / y') ^ 3)

private lemma cuspCellRaw_smul (mu : ℂˣ) (x' y' z' : ℂ) :
    cuspCellRaw ((mu : ℂ) * x') ((mu : ℂ) * y') ((mu : ℂ) * z') = cuspCellRaw x' y' z' := by
  unfold cuspCellRaw
  have hy : (mu : ℂ) * y' = 0 ↔ y' = 0 := mul_eq_zero.trans (or_iff_right mu.ne_zero)
  simp only [hy]
  split_ifs
  · rw [mul_div_mul_left _ _ mu.ne_zero]
  · rw [mul_div_mul_left _ _ mu.ne_zero, mul_div_mul_left _ _ mu.ne_zero]

private lemma cuspCellRaw_snd_ne {x' y' z' : ℂ} (hne : y' ^ 2 * z' - x' ^ 3 ≠ 0)
    (hy : y' ≠ 0) : z' / y' - (x' / y') ^ 3 ≠ 0 := by
  intro heq
  apply hne
  have h1 : z' / y' = (x' / y') ^ 3 := sub_eq_zero.mp heq
  have hy3 : y' ^ 3 ≠ 0 := pow_ne_zero 3 hy
  have h2 : y' ^ 2 * z' = x' ^ 3 := by
    have hmul := congrArg (fun t => y' ^ 3 * t) h1
    rw [div_pow] at hmul
    have hl : y' ^ 3 * (z' / y') = y' ^ 2 * z' := by field_simp
    have hr : y' ^ 3 * (x' ^ 3 / y' ^ 3) = x' ^ 3 := mul_div_cancel₀ _ hy3
    rw [hl, hr] at hmul
    exact hmul
  rw [h2, sub_self]

private lemma fin1_eq_succ0 {k : ℕ} : (1 : Fin (k + 2)) = Fin.succ 0 := rfl
private lemma fin2_eq_succ1 {k : ℕ} : (2 : Fin (k + 3)) = Fin.succ (Fin.succ 0) := rfl

private lemma cuspBundle_complement_equiv (n r : ℕ) :
    Nonempty (cuspBundleComplement n r ≃
      ({ z : ℂ // ∀ j ∈ Finset.range (n + 1 + r), z ≠ ((j + 1 : ℕ) : ℂ) } ×
        (Fin n → ℂ) × (ℂ ⊕ (ℂ × ℂˣ)))) := by
  let coords : SplitProjBundle (n + 1) 2 (cuspWeights r) →
      ℂ × (Fin n → ℂ) × (ℂ ⊕ (ℂ × ℂ)) :=
    Quotient.lift
      (fun p =>
        (p.1.1 0 / p.1.1 1,
         fun i : Fin n => p.1.1 i.succ.succ / p.1.1 1,
         cuspCellRaw (p.1.2 0 / p.1.1 1 ^ r) (p.1.2 1) (p.1.2 2 / p.1.1 1 ^ (3 * r))))
      (by
        intro p q ⟨lam, mu, h1, h2⟩
        apply Prod.ext
        · rw [h1 0, h1 1, mul_div_mul_left _ _ lam.ne_zero]
        · apply Prod.ext
          · ext i
            dsimp only
            rw [h1 i.succ.succ, h1 1, mul_div_mul_left _ _ lam.ne_zero]
          · dsimp only
            rw [h2 0, h2 1, h2 2, h1 1]
            simp only [cuspWeights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, pow_zero, mul_one]
            have hr : (lam : ℂ) ^ r ≠ 0 := pow_ne_zero r lam.ne_zero
            have h3r : (lam : ℂ) ^ (3 * r) ≠ 0 := pow_ne_zero (3 * r) lam.ne_zero
            have hx : (mu : ℂ) * (lam : ℂ) ^ r * p.1.2 0 / ((lam : ℂ) * p.1.1 1) ^ r =
                (mu : ℂ) * (p.1.2 0 / p.1.1 1 ^ r) := by
              rw [mul_pow, show (mu : ℂ) * (lam : ℂ) ^ r * p.1.2 0 =
                  (lam : ℂ) ^ r * ((mu : ℂ) * p.1.2 0) by ring,
                mul_div_mul_left _ _ hr, mul_div_assoc]
            have hz : (mu : ℂ) * (lam : ℂ) ^ (3 * r) * p.1.2 2 / ((lam : ℂ) * p.1.1 1) ^ (3 * r) =
                (mu : ℂ) * (p.1.2 2 / p.1.1 1 ^ (3 * r)) := by
              rw [mul_pow, show (mu : ℂ) * (lam : ℂ) ^ (3 * r) * p.1.2 2 =
                  (lam : ℂ) ^ (3 * r) * ((mu : ℂ) * p.1.2 2) by ring,
                mul_div_mul_left _ _ h3r, mul_div_assoc]
            rw [hx, hz, cuspCellRaw_smul])
  have hmem_z : ∀ x : cuspBundleComplement n r, ∀ j ∈ Finset.range (n + 1 + r),
      (coords x.1).1 ≠ ((j + 1 : ℕ) : ℂ) := by
    rintro ⟨x, p, rfl, hne⟩ j hj
    have hvert : vertPencilPoly n r p ≠ 0 := right_ne_zero_of_mul hne
    have hu1 : p.1.1 1 ≠ 0 := left_ne_zero_of_mul hvert
    have hpne := right_ne_zero_of_mul hvert
    rw [Finset.prod_ne_zero_iff] at hpne
    have hfac := hpne j hj
    change p.1.1 0 / p.1.1 1 ≠ ((j + 1 : ℕ) : ℂ)
    intro heq
    apply hfac
    rw [(div_eq_iff hu1).mp heq, sub_self]
  have hmem_b : ∀ x : cuspBundleComplement n r, ∀ a b : ℂ,
      (coords x.1).2.2 = Sum.inr (a, b) → b ≠ 0 := by
    rintro ⟨x, p, rfl, hne⟩ a b heq
    have hrel : p.1.2 1 ^ 2 * p.1.2 2 - p.1.2 0 ^ 3 ≠ 0 := left_ne_zero_of_mul hne
    have hu1 : p.1.1 1 ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hne)
    change cuspCellRaw (p.1.2 0 / p.1.1 1 ^ r) (p.1.2 1) (p.1.2 2 / p.1.1 1 ^ (3 * r)) =
        Sum.inr (a, b) at heq
    unfold cuspCellRaw at heq
    by_cases hy : p.1.2 1 = 0
    · simp [hy] at heq
    · simp only [if_neg hy, Sum.inr.injEq, Prod.mk.injEq] at heq
      rw [← heq.2]
      apply cuspCellRaw_snd_ne _ hy
      have hu3r : p.1.1 1 ^ (3 * r) ≠ 0 := pow_ne_zero (3 * r) hu1
      have hpow : (p.1.1 1 ^ r) ^ 3 = p.1.1 1 ^ (3 * r) := by rw [← pow_mul, mul_comm]
      have hrewrite : p.1.2 1 ^ 2 * (p.1.2 2 / p.1.1 1 ^ (3 * r)) -
          (p.1.2 0 / p.1.1 1 ^ r) ^ 3 =
          (p.1.2 1 ^ 2 * p.1.2 2 - p.1.2 0 ^ 3) / p.1.1 1 ^ (3 * r) := by
        rw [div_pow, hpow]; ring
      rw [hrewrite]
      exact div_ne_zero hrel hu3r
  let toFun : cuspBundleComplement n r →
      ({ z : ℂ // ∀ j ∈ Finset.range (n + 1 + r), z ≠ ((j + 1 : ℕ) : ℂ) } ×
        (Fin n → ℂ) × (ℂ ⊕ (ℂ × ℂˣ))) :=
    fun x =>
      (⟨(coords x.1).1, hmem_z x⟩,
       (coords x.1).2.1,
       match h : (coords x.1).2.2 with
       | Sum.inl a => Sum.inl a
       | Sum.inr (a, b) => Sum.inr (a, Units.mk0 b (hmem_b x a b h)))
  let invFun : ({ z : ℂ // ∀ j ∈ Finset.range (n + 1 + r), z ≠ ((j + 1 : ℕ) : ℂ) } ×
        (Fin n → ℂ) × (ℂ ⊕ (ℂ × ℂˣ))) → cuspBundleComplement n r :=
    fun ⟨⟨z, hz⟩, w, s⟩ =>
      let u : Fin (n + 2) → ℂ := Fin.cases z (Fin.cases 1 w)
      let v : Fin 3 → ℂ :=
        match s with
        | Sum.inl a => ![1, 0, a]
        | Sum.inr (a, b) => ![a, 1, a ^ 3 + (b : ℂ)]
      have hu : u ≠ 0 := by
        intro h
        have h1 := congrFun h 1
        simp only [u, fin1_eq_succ0, Fin.cases_succ, Fin.cases_zero, Pi.zero_apply] at h1
        exact one_ne_zero h1
      have hv : v ≠ 0 := by
        cases s with
        | inl a =>
          intro h; have := congrFun h 0; simp [v] at this
        | inr ab =>
          intro h; have := congrFun h 1; simp [v] at this
      let p : SplitBundlePre (n + 1) 2 := ⟨(u, v), hu, hv⟩
      have hne : cuspAnticanonicalPoly n r p ≠ 0 := by
        unfold cuspAnticanonicalPoly cuspRelPoly vertPencilPoly
        apply mul_ne_zero
        · cases s with
          | inl a => simp [p, v]
          | inr ab =>
            simp only [p, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, one_pow, one_mul, add_sub_cancel_left]
            exact ab.2.ne_zero
        · have hu0 : u 0 = z := rfl
          have hu1 : u 1 = 1 := rfl
          change u 1 * ∏ j ∈ Finset.range (n + 1 + r), (u 0 - ((j + 1 : ℕ) : ℂ) * u 1) ≠ 0
          rw [hu0, hu1, one_mul]
          rw [Finset.prod_ne_zero_iff]
          intro j hj
          simpa using sub_ne_zero.mpr (hz j hj)
      ⟨Quotient.mk (SplitBundleSetoid (n + 1) 2 (cuspWeights r)) p, ⟨p, rfl, hne⟩⟩
  refine ⟨⟨toFun, invFun, ?_, ?_⟩⟩
  · rintro ⟨x, p, rfl, hne⟩
    apply Subtype.ext
    apply Quotient.sound
    have hrel : p.1.2 1 ^ 2 * p.1.2 2 - p.1.2 0 ^ 3 ≠ 0 := left_ne_zero_of_mul hne
    have hu1 : p.1.1 1 ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hne)
    set lam := Units.mk0 (p.1.1 1) hu1
    have hu_eq : ∀ (z : ℂ) (w : Fin n → ℂ),
        z = p.1.1 0 / p.1.1 1 → (∀ i, w i = p.1.1 i.succ.succ / p.1.1 1) →
        ∀ i : Fin (n + 2), p.1.1 i = (lam : ℂ) * (Fin.cases z (Fin.cases 1 w) i) := by
      intro z w hz hw i
      refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun i'' => ?_) i') i
      · simp only [Fin.cases_zero, hz, lam, Units.val_mk0]
        exact (mul_div_cancel₀ _ hu1).symm
      · simp only [Fin.cases_succ, Fin.cases_zero, mul_one, lam, Units.val_mk0]
        rfl
      · simp only [Fin.cases_succ, hw, lam, Units.val_mk0]
        exact (mul_div_cancel₀ _ hu1).symm
    dsimp only [toFun, invFun]
    have hcell_eq : (coords (Quotient.mk (SplitBundleSetoid (n + 1) 2 (cuspWeights r)) p)).2.2 =
        cuspCellRaw (p.1.2 0 / p.1.1 1 ^ r) (p.1.2 1) (p.1.2 2 / p.1.1 1 ^ (3 * r)) := rfl
    by_cases hy : p.1.2 1 = 0
    · have hcr : (coords (Quotient.mk (SplitBundleSetoid (n + 1) 2 (cuspWeights r)) p)).2.2 =
          Sum.inl ((p.1.2 2 / p.1.1 1 ^ (3 * r)) / (p.1.2 0 / p.1.1 1 ^ r)) := by
        rw [hcell_eq, cuspCellRaw, if_pos hy]
      have hmatch :
          (match h : (coords (Quotient.mk (SplitBundleSetoid (n + 1) 2 (cuspWeights r)) p)).2.2 with
            | Sum.inl a => Sum.inl a
            | Sum.inr (a, b) => Sum.inr (a, Units.mk0 b (hmem_b ⟨_, ⟨p, rfl, hne⟩⟩ a b h))) =
          Sum.inl ((p.1.2 2 / p.1.1 1 ^ (3 * r)) / (p.1.2 0 / p.1.1 1 ^ r)) := by
        generalize_proofs hp; split <;> rename_i h' <;> rw [hcr] at h'
        · injection h' with ha; exact congrArg Sum.inl ha.symm
        · cases h'
      rw [hmatch]
      have hx0 : p.1.2 0 ≠ 0 := by
        intro h0; apply hrel; simp [hy, h0]
      have hx' : p.1.2 0 / p.1.1 1 ^ r ≠ 0 := div_ne_zero hx0 (pow_ne_zero r hu1)
      refine ⟨lam, Units.mk0 (p.1.2 0 / p.1.1 1 ^ r) hx', hu_eq _ _ rfl (fun _ => rfl), ?_⟩
      intro j
      fin_cases j
      · change p.1.2 0 = (p.1.2 0 / p.1.1 1 ^ r) * p.1.1 1 ^ r * 1
        rw [mul_one, div_mul_cancel₀ _ (pow_ne_zero r hu1)]
      · change p.1.2 1 = (p.1.2 0 / p.1.1 1 ^ r) * p.1.1 1 ^ 0 * 0
        simp [hy]
      · change p.1.2 2 = (p.1.2 0 / p.1.1 1 ^ r) * p.1.1 1 ^ (3 * r) *
          ((p.1.2 2 / p.1.1 1 ^ (3 * r)) / (p.1.2 0 / p.1.1 1 ^ r))
        have h3r : p.1.1 1 ^ (3 * r) ≠ 0 := pow_ne_zero (3 * r) hu1
        field_simp
    · set a := (p.1.2 0 / p.1.1 1 ^ r) / p.1.2 1
      set b := (p.1.2 2 / p.1.1 1 ^ (3 * r)) / p.1.2 1 - a ^ 3
      have hcr : (coords (Quotient.mk (SplitBundleSetoid (n + 1) 2 (cuspWeights r)) p)).2.2 =
          Sum.inr (a, b) := by
        rw [hcell_eq, cuspCellRaw, if_neg hy]
      have hb_ne : b ≠ 0 := hmem_b ⟨_, ⟨p, rfl, hne⟩⟩ a b hcr
      have hmatch :
          (match h : (coords (Quotient.mk (SplitBundleSetoid (n + 1) 2 (cuspWeights r)) p)).2.2 with
            | Sum.inl a => Sum.inl a
            | Sum.inr (a, b) => Sum.inr (a, Units.mk0 b (hmem_b ⟨_, ⟨p, rfl, hne⟩⟩ a b h))) =
          Sum.inr (a, Units.mk0 b hb_ne) := by
        generalize_proofs hp; split <;> rename_i h' <;> rw [hcr] at h'
        · cases h'
        · injection h' with hab; rcases Prod.mk.inj hab with ⟨rfl, rfl⟩; rfl
      rw [hmatch]
      refine ⟨lam, Units.mk0 (p.1.2 1) hy, hu_eq _ _ rfl (fun _ => rfl), ?_⟩
      intro j
      fin_cases j
      · change p.1.2 0 = p.1.2 1 * p.1.1 1 ^ r * a
        have hr : p.1.1 1 ^ r ≠ 0 := pow_ne_zero r hu1
        simp only [a]; field_simp
      · change p.1.2 1 = p.1.2 1 * p.1.1 1 ^ 0 * 1
        simp
      · change p.1.2 2 = p.1.2 1 * p.1.1 1 ^ (3 * r) * (a ^ 3 + b)
        have h3r : p.1.1 1 ^ (3 * r) ≠ 0 := pow_ne_zero (3 * r) hu1
        simp only [b, add_sub_cancel]
        field_simp
  · rintro ⟨⟨z, hz⟩, w, s⟩
    apply Prod.ext
    · apply Subtype.ext
      change z / 1 = z
      exact div_one z
    · apply Prod.ext
      · ext i
        change w i / 1 = w i
        exact div_one _
      · dsimp only [toFun, invFun]
        cases s with
        | inl a =>
          have hcell : cuspCellRaw ((1 : ℂ) / 1 ^ r) 0 (a / 1 ^ (3 * r)) = Sum.inl a := by
            simp [cuspCellRaw]
          generalize_proofs h1 h2 h3
          split
          · rename_i a' ha'
            change cuspCellRaw ((1 : ℂ) / 1 ^ r) 0 (a / 1 ^ (3 * r)) = Sum.inl a' at ha'
            rw [hcell] at ha'
            injection ha' with h'
            exact congrArg Sum.inl h'.symm
          · rename_i a' b' hb'
            change cuspCellRaw ((1 : ℂ) / 1 ^ r) 0 (a / 1 ^ (3 * r)) = Sum.inr (a', b') at hb'
            rw [hcell] at hb'
            cases hb'
        | inr ab =>
          rcases ab with ⟨a, b⟩
          have hcell : cuspCellRaw (a / 1 ^ r) 1 ((a ^ 3 + (b : ℂ)) / 1 ^ (3 * r)) =
              Sum.inr (a, (b : ℂ)) := by
            simp [cuspCellRaw]
          generalize_proofs h1 h2 h3
          split
          · rename_i a' ha'
            change cuspCellRaw (a / 1 ^ r) 1 ((a ^ 3 + (b : ℂ)) / 1 ^ (3 * r)) = Sum.inl a' at ha'
            rw [hcell] at ha'
            cases ha'
          · rename_i a' b' hb'
            change cuspCellRaw (a / 1 ^ r) 1 ((a ^ 3 + (b : ℂ)) / 1 ^ (3 * r)) =
                Sum.inr (a', b') at hb'
            rw [hcell] at hb'
            cases hb'
            congr 1
            apply Prod.ext
            · rfl
            · apply Units.ext
              rfl

private lemma cuspidalCubic_equiv : Nonempty (cuspidalCubic ≃ ProjSpace 1) := by
  let toFunBase : ProjSpace 2 → ProjSpace 1 :=
    Projectivization.lift
      (fun v =>
        if hv1 : v.1 1 = 0 then
          Projectivization.mk ℂ ![0, 1] (by intro h; have := congrFun h 1; simp at this)
        else
          Projectivization.mk ℂ ![v.1 1, v.1 0] (by intro h; have := congrFun h 0; simp [hv1] at this))
      (by
        intro a b c hbc
        have hc : c ≠ 0 := by intro h; exact a.2 (by simpa [h] using hbc)
        have ha1 : a.1 1 = c * b.1 1 := by
          have := congrFun hbc 1
          simpa [Pi.smul_apply, smul_eq_mul] using this
        have ha0 : a.1 0 = c * b.1 0 := by
          have := congrFun hbc 0
          simpa [Pi.smul_apply, smul_eq_mul] using this
        have hzero : a.1 1 = 0 ↔ b.1 1 = 0 := by
          rw [ha1]; exact mul_eq_zero.trans (or_iff_right hc)
        by_cases hb1 : b.1 1 = 0
        · have ha1' : a.1 1 = 0 := hzero.mpr hb1
          simp [ha1', hb1]
        · have ha1' : a.1 1 ≠ 0 := fun h => hb1 (hzero.mp h)
          simp only [dif_neg ha1', dif_neg hb1]
          rw [Projectivization.mk_eq_mk_iff]
          refine ⟨Units.mk0 c hc, ?_⟩
          ext i; fin_cases i
          · exact ha1.symm
          · exact ha0.symm)
  let invFunBase : ProjSpace 1 → ProjSpace 2 :=
    Projectivization.lift
      (fun s =>
        Projectivization.mk ℂ ![s.1 0 ^ 2 * s.1 1, s.1 0 ^ 3, s.1 1 ^ 3] (by
          intro h
          have h1 : s.1 0 ^ 3 = 0 := by simpa using congrFun h 1
          have h2 : s.1 1 ^ 3 = 0 := by simpa using congrFun h 2
          have hs0 : s.1 0 = 0 := eq_zero_of_pow_eq_zero h1
          have hs1 : s.1 1 = 0 := eq_zero_of_pow_eq_zero h2
          apply s.2
          ext i; fin_cases i <;> assumption))
      (by
        intro a b c hbc
        have hc : c ≠ 0 := by intro h; exact a.2 (by simpa [h] using hbc)
        have ha0 : a.1 0 = c * b.1 0 := by
          have := congrFun hbc 0; simpa [Pi.smul_apply, smul_eq_mul] using this
        have ha1 : a.1 1 = c * b.1 1 := by
          have := congrFun hbc 1; simpa [Pi.smul_apply, smul_eq_mul] using this
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (c ^ 3) (pow_ne_zero 3 hc), ?_⟩
        ext i; fin_cases i
        · change c ^ 3 * (b.1 0 ^ 2 * b.1 1) = a.1 0 ^ 2 * a.1 1
          rw [ha0, ha1]; ring
        · change c ^ 3 * b.1 0 ^ 3 = a.1 0 ^ 3
          rw [ha0]; ring
        · change c ^ 3 * b.1 1 ^ 3 = a.1 1 ^ 3
          rw [ha1]; ring)
  have hinv_mem : ∀ y : ProjSpace 1, invFunBase y ∈ cuspidalCubic := by
    intro y
    induction y using Projectivization.ind with
    | h s hs =>
      refine ⟨![s 0 ^ 2 * s 1, s 0 ^ 3, s 1 ^ 3], ?_, rfl, ?_⟩
      · intro h
        have h1 : s 0 ^ 3 = 0 := by simpa using congrFun h 1
        have h2 : s 1 ^ 3 = 0 := by simpa using congrFun h 2
        have hs0 : s 0 = 0 := eq_zero_of_pow_eq_zero h1
        have hs1 : s 1 = 0 := eq_zero_of_pow_eq_zero h2
        apply hs
        ext i; fin_cases i <;> assumption
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        ring
  refine ⟨⟨fun x => toFunBase x.1, fun y => ⟨invFunBase y, hinv_mem y⟩, ?_, ?_⟩⟩
  · rintro ⟨x, v, hv, rfl, heq⟩
    apply Subtype.ext
    dsimp only [toFunBase, invFunBase, Projectivization.lift_mk]
    by_cases hv1 : v 1 = 0
    · simp only [dif_pos hv1, Projectivization.lift_mk]
      have hv0 : v 0 = 0 := by
        have : v 0 ^ 3 = 0 := by rw [← heq, hv1]; ring
        exact eq_zero_of_pow_eq_zero this
      have hv2 : v 2 ≠ 0 := by
        intro h2
        apply hv
        ext i; fin_cases i <;> assumption
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (v 2)⁻¹ (inv_ne_zero hv2), ?_⟩
      ext i; fin_cases i
      · simp [hv0]
      · simp [hv1]
      · simp [Units.smul_def, smul_eq_mul, inv_mul_cancel₀ hv2]
    · simp only [dif_neg hv1, Projectivization.lift_mk]
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (v 1 ^ 2) (pow_ne_zero 2 hv1), ?_⟩
      ext i; fin_cases i
      · change v 1 ^ 2 * v 0 = v 1 ^ 2 * v 0; rfl
      · change v 1 ^ 2 * v 1 = v 1 ^ 3; ring
      · change v 1 ^ 2 * v 2 = v 0 ^ 3; exact heq
  · intro y
    induction y using Projectivization.ind with
    | h s hs =>
      dsimp only [toFunBase, invFunBase, Projectivization.lift_mk]
      by_cases hs0 : s 0 = 0
      · have hs1 : s 1 ≠ 0 := by
          intro h1; apply hs; ext i; fin_cases i <;> assumption
        have hcube : ![s 0 ^ 2 * s 1, s 0 ^ 3, s 1 ^ 3] 1 = 0 := by simp [hs0]
        rw [dif_pos hcube, Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (s 1)⁻¹ (inv_ne_zero hs1), ?_⟩
        ext i; fin_cases i
        · simp [hs0]
        · change (s 1)⁻¹ * s 1 = 1
          exact inv_mul_cancel₀ hs1
      · have hcube : ![s 0 ^ 2 * s 1, s 0 ^ 3, s 1 ^ 3] 1 ≠ 0 := by
          simpa using pow_ne_zero 3 hs0
        rw [dif_neg hcube, Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (s 0 ^ 2) (pow_ne_zero 2 hs0), ?_⟩
        ext i; fin_cases i
        · simp [Units.smul_def, smul_eq_mul]; ring
        · simp [Units.smul_def, smul_eq_mul]

private lemma cuspidalCubic_compl_equiv :
    Nonempty ((cuspidalCubicᶜ : Set (ProjSpace 2)) ≃ (ℂ ⊕ (ℂ × ℂˣ))) := by
  let cellProj : ProjSpace 2 → ℂ ⊕ (ℂ × ℂ) :=
    Projectivization.lift (fun v => cuspCellRaw (v.1 0) (v.1 1) (v.1 2)) (by
      intro a b c hbc
      have hc : c ≠ 0 := by intro h; exact a.2 (by simpa [h] using hbc)
      have ha0 : a.1 0 = c * b.1 0 := by
        have := congrFun hbc 0; simpa [Pi.smul_apply, smul_eq_mul] using this
      have ha1 : a.1 1 = c * b.1 1 := by
        have := congrFun hbc 1; simpa [Pi.smul_apply, smul_eq_mul] using this
      have ha2 : a.1 2 = c * b.1 2 := by
        have := congrFun hbc 2; simpa [Pi.smul_apply, smul_eq_mul] using this
      change cuspCellRaw (a.1 0) (a.1 1) (a.1 2) = cuspCellRaw (b.1 0) (b.1 1) (b.1 2)
      rw [ha0, ha1, ha2]
      exact cuspCellRaw_smul (Units.mk0 c hc) (b.1 0) (b.1 1) (b.1 2))
  have hmem_ne : ∀ (x : (cuspidalCubicᶜ : Set (ProjSpace 2))) (a b : ℂ),
      cellProj x.1 = Sum.inr (a, b) → b ≠ 0 := by
    rintro ⟨x, hx⟩ a b heq
    induction x using Projectivization.ind with
    | h v hv =>
      have hne : v 1 ^ 2 * v 2 - v 0 ^ 3 ≠ 0 := by
        intro h0
        exact hx ⟨v, hv, rfl, sub_eq_zero.mp h0⟩
      change cuspCellRaw (v 0) (v 1) (v 2) = Sum.inr (a, b) at heq
      unfold cuspCellRaw at heq
      by_cases hy : v 1 = 0
      · simp [hy] at heq
      · simp only [if_neg hy, Sum.inr.injEq, Prod.mk.injEq] at heq
        rw [← heq.2]
        exact cuspCellRaw_snd_ne hne hy
  let toFun : (cuspidalCubicᶜ : Set (ProjSpace 2)) → (ℂ ⊕ (ℂ × ℂˣ)) := fun x =>
    match h : cellProj x.1 with
    | Sum.inl a => Sum.inl a
    | Sum.inr (a, b) => Sum.inr (a, Units.mk0 b (hmem_ne x a b h))
  let invFun : (ℂ ⊕ (ℂ × ℂˣ)) → (cuspidalCubicᶜ : Set (ProjSpace 2)) := fun s =>
    match s with
    | Sum.inl a =>
      let v : Fin 3 → ℂ := ![1, 0, a]
      have hv : v ≠ 0 := by intro h; have := congrFun h 0; simp [v] at this
      ⟨Projectivization.mk ℂ v hv, by
        rintro ⟨w, hw, hmk, heq⟩
        rw [Projectivization.mk_eq_mk_iff] at hmk
        rcases hmk with ⟨c, hcw⟩
        have h0 : w 0 = (c : ℂ) := by
          have := congrFun hcw 0
          simpa [v, Pi.smul_apply, Units.smul_def, smul_eq_mul] using this.symm
        have h1 : w 1 = 0 := by
          have := congrFun hcw 1
          simpa [v, Pi.smul_apply, Units.smul_def, smul_eq_mul] using this.symm
        rw [h0, h1] at heq
        simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul] at heq
        exact c.ne_zero (eq_zero_of_pow_eq_zero heq.symm)⟩
    | Sum.inr (a, b) =>
      let v : Fin 3 → ℂ := ![a, 1, a ^ 3 + (b : ℂ)]
      have hv : v ≠ 0 := by intro h; have := congrFun h 1; simp [v] at this
      ⟨Projectivization.mk ℂ v hv, by
        rintro ⟨w, hw, hmk, heq⟩
        rw [Projectivization.mk_eq_mk_iff] at hmk
        rcases hmk with ⟨c, hcw⟩
        have h0 : w 0 = (c : ℂ) * a := by
          have := congrFun hcw 0
          simpa [v, Pi.smul_apply, Units.smul_def, smul_eq_mul] using this.symm
        have h1 : w 1 = (c : ℂ) := by
          have := congrFun hcw 1
          simpa [v, Pi.smul_apply, Units.smul_def, smul_eq_mul] using this.symm
        have h2 : w 2 = (c : ℂ) * (a ^ 3 + (b : ℂ)) := by
          have h2' := congrFun hcw 2
          simp only [v, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Pi.smul_apply, Units.smul_def, smul_eq_mul] at h2'
          exact h2'.symm
        rw [h0, h1, h2] at heq
        have hzero : (c : ℂ) ^ 3 * (b : ℂ) = 0 := by linear_combination heq
        rcases mul_eq_zero.mp hzero with hc3 | hb0
        · exact c.ne_zero (eq_zero_of_pow_eq_zero hc3)
        · exact b.ne_zero hb0⟩
  refine ⟨⟨toFun, invFun, ?_, ?_⟩⟩
  · rintro ⟨x, hx⟩
    apply Subtype.ext
    induction x using Projectivization.ind with
    | h v hv =>
      have hne : v 1 ^ 2 * v 2 - v 0 ^ 3 ≠ 0 := by
        intro h0; exact hx ⟨v, hv, rfl, sub_eq_zero.mp h0⟩
      dsimp only [toFun, invFun]
      have hcell_eq : cellProj (Projectivization.mk ℂ v hv) = cuspCellRaw (v 0) (v 1) (v 2) := rfl
      by_cases hy : v 1 = 0
      · have hcr : cellProj (Projectivization.mk ℂ v hv) = Sum.inl (v 2 / v 0) := by
          rw [hcell_eq, cuspCellRaw, if_pos hy]
        have hmatch :
            (match h : cellProj (Projectivization.mk ℂ v hv) with
              | Sum.inl a => Sum.inl a
              | Sum.inr (a, b) => Sum.inr (a, Units.mk0 b (hmem_ne ⟨_, hx⟩ a b h))) =
            Sum.inl (v 2 / v 0) := by
          generalize_proofs hp; split <;> rename_i h' <;> rw [hcr] at h'
          · injection h' with ha; exact congrArg Sum.inl ha.symm
          · cases h'
        rw [hmatch]
        have hv0 : v 0 ≠ 0 := by intro h0; apply hne; simp [hy, h0]
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (v 0)⁻¹ (inv_ne_zero hv0), ?_⟩
        ext i; fin_cases i
        · change (v 0)⁻¹ * v 0 = 1; exact inv_mul_cancel₀ hv0
        · change (v 0)⁻¹ * v 1 = 0; simp [hy]
        · change (v 0)⁻¹ * v 2 = v 2 / v 0; rw [div_eq_inv_mul]
      · set a := v 0 / v 1
        set b := v 2 / v 1 - a ^ 3
        have hcr : cellProj (Projectivization.mk ℂ v hv) = Sum.inr (a, b) := by
          rw [hcell_eq, cuspCellRaw, if_neg hy]
        have hb_ne : b ≠ 0 := hmem_ne ⟨_, hx⟩ a b hcr
        have hmatch :
            (match h : cellProj (Projectivization.mk ℂ v hv) with
              | Sum.inl a => Sum.inl a
              | Sum.inr (a, b) => Sum.inr (a, Units.mk0 b (hmem_ne ⟨_, hx⟩ a b h))) =
            Sum.inr (a, Units.mk0 b hb_ne) := by
          generalize_proofs hp; split <;> rename_i h' <;> rw [hcr] at h'
          · cases h'
          · injection h' with hab; rcases Prod.mk.inj hab with ⟨rfl, rfl⟩; rfl
        rw [hmatch]
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (v 1)⁻¹ (inv_ne_zero hy), ?_⟩
        ext i; fin_cases i
        · change (v 1)⁻¹ * v 0 = v 0 / v 1; rw [div_eq_inv_mul]
        · change (v 1)⁻¹ * v 1 = 1; exact inv_mul_cancel₀ hy
        · change (v 1)⁻¹ * v 2 = a ^ 3 + (v 2 / v 1 - a ^ 3)
          rw [add_sub_cancel, div_eq_inv_mul]
  · intro s
    cases s with
    | inl a =>
      have hcell : cuspCellRaw 1 0 a = Sum.inl a := by simp [cuspCellRaw]
      dsimp only [toFun, invFun]
      generalize_proofs h1 h2
      split
      · rename_i a' ha'
        change cuspCellRaw 1 0 a = Sum.inl a' at ha'
        rw [hcell] at ha'
        injection ha' with h'
        exact congrArg Sum.inl h'.symm
      · rename_i a' b' hb'
        change cuspCellRaw 1 0 a = Sum.inr (a', b') at hb'
        rw [hcell] at hb'; cases hb'
    | inr ab =>
      rcases ab with ⟨a, b⟩
      have hcell : cuspCellRaw a 1 (a ^ 3 + (b : ℂ)) = Sum.inr (a, (b : ℂ)) := by
        simp [cuspCellRaw]
      dsimp only [toFun, invFun]
      generalize_proofs h1 h2
      split
      · rename_i a' ha'
        change cuspCellRaw a 1 (a ^ 3 + (b : ℂ)) = Sum.inl a' at ha'
        rw [hcell] at ha'; cases ha'
      · rename_i a' b' hb'
        change cuspCellRaw a 1 (a ^ 3 + (b : ℂ)) = Sum.inr (a', b') at hb'
        rw [hcell] at hb'; cases hb'
        congr 1; apply Prod.ext <;> [rfl; exact Units.ext rfl]

private lemma cuspLocalEq2_expand (j : ℕ) :
    cuspLocalEq2 j =
      MvPolynomial.X 1 - MvPolynomial.C (3 * (j : ℂ) ^ 2) * MvPolynomial.X 0 -
        MvPolynomial.C (3 * (j : ℂ)) * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 ^ 3 := by
  unfold cuspLocalEq2
  simp only [map_mul, map_pow, map_ofNat]
  ring

private lemma cuspLocalEq2_props (j : ℕ) :
    polyMult (cuspLocalEq2 j) = 1 ∧
      Nonempty (tangentConeComplement (cuspLocalEq2 j) ≃ (Fin 1 → ℂ)) := by
  have hexp := cuspLocalEq2_expand j
  have hcoeff1 : MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 1) (cuspLocalEq2 j) = 1 := by
    rw [hexp]
    simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    have h01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
      intro h; have := Finsupp.ext_iff.mp h 1; simp at this
    have h02 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 1 := by
      intro h; have := Finsupp.ext_iff.mp h 1; simp at this
    have h03 : Finsupp.single (0 : Fin 2) 3 ≠ Finsupp.single 1 1 := by
      intro h; have := Finsupp.ext_iff.mp h 1; simp at this
    simp [h01, h02, h03]
  have hmem1 : Finsupp.single (1 : Fin 2) 1 ∈ (cuspLocalEq2 j).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff1]
    exact one_ne_zero
  have hne_supp : (cuspLocalEq2 j).support.Nonempty := ⟨_, hmem1⟩
  have hcoeff0 : MvPolynomial.coeff 0 (cuspLocalEq2 j) = 0 := by
    rw [hexp]
    simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    have h1 : Finsupp.single (1 : Fin 2) 1 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    have h2 : Finsupp.single (0 : Fin 2) 1 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    have h3 : Finsupp.single (0 : Fin 2) 2 ≠ 0 := Finsupp.single_ne_zero.mpr (by norm_num)
    have h4 : Finsupp.single (0 : Fin 2) 3 ≠ 0 := Finsupp.single_ne_zero.mpr (by norm_num)
    simp [h1, h2, h3, h4]
  have hmult : polyMult (cuspLocalEq2 j) = 1 := by
    unfold polyMult
    rw [dif_pos hne_supp]
    apply le_antisymm
    · calc
        (cuspLocalEq2 j).support.inf' hne_supp Finsupp.degree
          ≤ Finsupp.degree (Finsupp.single (1 : Fin 2) 1) := Finset.inf'_le _ hmem1
        _ = 1 := by simp [Finsupp.degree_single]
    · rw [Finset.le_inf'_iff]
      intro s hs
      have hs0 : s ≠ 0 := by
        intro h
        rw [h, MvPolynomial.mem_support_iff, hcoeff0] at hs
        exact hs rfl
      have hpos : 0 < Finsupp.degree s := by
        by_contra hle
        have hd0 : Finsupp.degree s = 0 := by omega
        apply hs0
        ext i
        have := Finsupp.le_degree i s
        simp only [Finsupp.zero_apply]
        omega
      omega
  have hcone : tangentConeForm (cuspLocalEq2 j) =
      MvPolynomial.X 1 - MvPolynomial.C (3 * (j : ℂ) ^ 2) * MvPolynomial.X 0 := by
    unfold tangentConeForm
    rw [hmult]
    ext s
    rw [MvPolynomial.coeff_homogeneousComponent, hexp]
    simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    by_cases hs : Finsupp.degree s = 1
    · rw [if_pos hs]
      have hs02 : Finsupp.single (0 : Fin 2) 2 ≠ s := by
        intro h; rw [← h, Finsupp.degree_single] at hs; omega
      have hs03 : Finsupp.single (0 : Fin 2) 3 ≠ s := by
        intro h; rw [← h, Finsupp.degree_single] at hs; omega
      simp [hs02, hs03]
    · rw [if_neg hs]
      have hs11 : Finsupp.single (1 : Fin 2) 1 ≠ s := by
        intro h; rw [← h, Finsupp.degree_single] at hs; exact hs rfl
      have hs01 : Finsupp.single (0 : Fin 2) 1 ≠ s := by
        intro h; rw [← h, Finsupp.degree_single] at hs; exact hs rfl
      simp [hs11, hs01]
  refine ⟨hmult, ?_⟩
  let a : ℂ := 3 * (j : ℂ) ^ 2
  let coord : ProjSpace 1 → (Fin 1 → ℂ) :=
    Projectivization.lift (fun v => fun _ => v.1 0 / (v.1 1 - a * v.1 0)) (by
      intro u w c hcw
      have hc : c ≠ 0 := by intro h; exact u.2 (by simpa [h] using hcw)
      have hu0 : u.1 0 = c * w.1 0 := by
        have := congrFun hcw 0; simpa [Pi.smul_apply, smul_eq_mul] using this
      have hu1 : u.1 1 = c * w.1 1 := by
        have := congrFun hcw 1; simpa [Pi.smul_apply, smul_eq_mul] using this
      ext _
      rw [hu0, hu1, show c * w.1 1 - a * (c * w.1 0) = c * (w.1 1 - a * w.1 0) by ring,
        mul_div_mul_left _ _ hc])
  let invFun : (Fin 1 → ℂ) → tangentConeComplement (cuspLocalEq2 j) := fun w =>
    let v : Fin 2 → ℂ := ![w 0, 1 + a * w 0]
    have hval : v 1 - a * v 0 = 1 := by simp [v]
    have hv : v ≠ 0 := by
      intro h
      have h0 : v 0 = 0 := congrFun h 0
      have h1 : v 1 = 0 := congrFun h 1
      rw [h0, h1] at hval
      norm_num at hval
    ⟨Projectivization.mk ℂ v hv, ⟨v, hv, rfl, by
      rw [hcone]
      simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
      change v 1 - a * v 0 ≠ 0
      rw [hval]
      exact one_ne_zero⟩⟩
  refine ⟨⟨fun x => coord x.1, invFun, ?_, ?_⟩⟩
  · rintro ⟨x, v, hv, rfl, hne⟩
    apply Subtype.ext
    rw [hcone] at hne
    simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C] at hne
    have hden : v 1 - a * v 0 ≠ 0 := hne
    dsimp only [coord, invFun, Projectivization.lift_mk]
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (v 1 - a * v 0)⁻¹ (inv_ne_zero hden), ?_⟩
    ext i; fin_cases i
    · change (v 1 - a * v 0)⁻¹ * v 0 = v 0 / (v 1 - a * v 0)
      rw [div_eq_inv_mul]
    · change (v 1 - a * v 0)⁻¹ * v 1 = 1 + a * (v 0 / (v 1 - a * v 0))
      field_simp
      ring
  · intro w
    ext i
    fin_cases i
    change w 0 / ((1 + a * w 0) - a * w 0) = w 0
    simp

private lemma higherCusp_compl_equiv (n : ℕ) :
    Nonempty (((higherCuspHypersurface n)ᶜ : Set (ProjSpace (n + 2))) ≃
      ((Fin (n + 1) → ℂ) ⊕ ((Fin (n + 1) → ℂ) × ℂˣ))) := by
  let raw : (Fin (n + 3) → ℂ) → (Fin (n + 1) → ℂ) ⊕ ((Fin (n + 1) → ℂ) × ℂ) := fun v =>
    if v 1 = 0 then
      Sum.inl (Fin.cases (v 2 / v 0) (fun i : Fin n => v i.succ.succ.succ / v 0))
    else
      Sum.inr
        (Fin.cases (v 0 / v 1) (fun i : Fin n => v i.succ.succ.succ / v 1),
         v 2 / v 1 - (v 0 / v 1) ^ (n + 3))
  have hraw_smul : ∀ (c : ℂˣ) (v : Fin (n + 3) → ℂ), raw ((c : ℂ) • v) = raw v := by
    intro c v
    unfold raw
    have h1 : ((c : ℂ) • v) 1 = 0 ↔ v 1 = 0 := by
      simp [Pi.smul_apply, smul_eq_mul, c.ne_zero]
    simp only [h1]
    split_ifs
    · congr 1
      ext i
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ c.ne_zero]
      · simp [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ c.ne_zero]
    · congr 1
      apply Prod.ext
      · ext i
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ c.ne_zero]
        · simp [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ c.ne_zero]
      · simp [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ c.ne_zero]
  let rawProj : ProjSpace (n + 2) → (Fin (n + 1) → ℂ) ⊕ ((Fin (n + 1) → ℂ) × ℂ) :=
    Projectivization.lift (fun v => raw v.1) (by
      intro a b c hbc
      have hc : c ≠ 0 := by intro h; exact a.2 (by simpa [h] using hbc)
      change raw a.1 = raw b.1
      rw [hbc]
      exact hraw_smul (Units.mk0 c hc) b.1)
  have hmem_ne : ∀ (x : ((higherCuspHypersurface n)ᶜ : Set (ProjSpace (n + 2))))
      (f : Fin (n + 1) → ℂ) (b : ℂ), rawProj x.1 = Sum.inr (f, b) → b ≠ 0 := by
    rintro ⟨x, hx⟩ f b heq
    induction x using Projectivization.ind with
    | h v hv =>
      have hne : v 1 ^ (n + 2) * v 2 - v 0 ^ (n + 3) ≠ 0 := by
        intro h0; exact hx ⟨v, hv, rfl, sub_eq_zero.mp h0⟩
      change raw v = Sum.inr (f, b) at heq
      unfold raw at heq
      by_cases hy : v 1 = 0
      · simp [hy] at heq
      · simp only [if_neg hy, Sum.inr.injEq, Prod.mk.injEq] at heq
        rw [← heq.2]
        intro h0
        apply hne
        have h1 : v 2 / v 1 = (v 0 / v 1) ^ (n + 3) := sub_eq_zero.mp h0
        have hy3 : v 1 ^ (n + 3) ≠ 0 := pow_ne_zero (n + 3) hy
        have hmul := congrArg (fun t => v 1 ^ (n + 3) * t) h1
        rw [div_pow, mul_div_cancel₀ _ hy3] at hmul
        have hl : v 1 ^ (n + 3) * (v 2 / v 1) = v 1 ^ (n + 2) * v 2 := by
          rw [pow_succ]; field_simp
        rw [hl] at hmul
        rw [hmul, sub_self]
  let toFun : ((higherCuspHypersurface n)ᶜ : Set (ProjSpace (n + 2))) →
      ((Fin (n + 1) → ℂ) ⊕ ((Fin (n + 1) → ℂ) × ℂˣ)) := fun x =>
    match h : rawProj x.1 with
    | Sum.inl f => Sum.inl f
    | Sum.inr (f, b) => Sum.inr (f, Units.mk0 b (hmem_ne x f b h))
  let invFun : ((Fin (n + 1) → ℂ) ⊕ ((Fin (n + 1) → ℂ) × ℂˣ)) →
      ((higherCuspHypersurface n)ᶜ : Set (ProjSpace (n + 2))) := fun s =>
    match s with
    | Sum.inl f =>
      let v : Fin (n + 3) → ℂ :=
        Fin.cases 1 (Fin.cases 0 (Fin.cases (f 0) (fun i : Fin n => f i.succ)))
      have hv : v ≠ 0 := by intro h; have := congrFun h 0; simp [v] at this
      ⟨Projectivization.mk ℂ v hv, by
        rintro ⟨w, hw, hmk, heq⟩
        rw [Projectivization.mk_eq_mk_iff] at hmk
        rcases hmk with ⟨c, hcw⟩
        have h0 : w 0 = (c : ℂ) := by
          have := congrFun hcw 0
          simpa [v, Pi.smul_apply, Units.smul_def, smul_eq_mul] using this.symm
        have h1 : w 1 = 0 := by
          have h1' := congrFun hcw 1
          simp only [v, fin1_eq_succ0, Fin.cases_succ, Fin.cases_zero,
            Pi.smul_apply, Units.smul_def, smul_eq_mul, mul_zero] at h1'
          exact h1'.symm
        rw [h0, h1, zero_pow (by omega : n + 2 ≠ 0), zero_mul] at heq
        exact c.ne_zero (eq_zero_of_pow_eq_zero heq.symm)⟩
    | Sum.inr (f, b) =>
      let v : Fin (n + 3) → ℂ :=
        Fin.cases (f 0) (Fin.cases 1 (Fin.cases (f 0 ^ (n + 3) + (b : ℂ)) (fun i : Fin n => f i.succ)))
      have hv : v ≠ 0 := by
        intro h
        have h1 := congrFun h 1
        simp only [v, fin1_eq_succ0, Fin.cases_succ, Fin.cases_zero, Pi.zero_apply] at h1
        exact one_ne_zero h1
      ⟨Projectivization.mk ℂ v hv, by
        rintro ⟨w, hw, hmk, heq⟩
        rw [Projectivization.mk_eq_mk_iff] at hmk
        rcases hmk with ⟨c, hcw⟩
        have h0 : w 0 = (c : ℂ) * f 0 := by
          have := congrFun hcw 0
          simpa [v, Pi.smul_apply, Units.smul_def, smul_eq_mul] using this.symm
        have h1 : w 1 = (c : ℂ) := by
          have h1' := congrFun hcw 1
          simp only [v, fin1_eq_succ0, Fin.cases_succ, Fin.cases_zero,
            Pi.smul_apply, Units.smul_def, smul_eq_mul, mul_one] at h1'
          exact h1'.symm
        have h2 : w 2 = (c : ℂ) * (f 0 ^ (n + 3) + (b : ℂ)) := by
          have h2' := congrFun hcw 2
          simp only [v, fin2_eq_succ1, Fin.cases_succ, Fin.cases_zero,
            Pi.smul_apply, Units.smul_def, smul_eq_mul] at h2'
          exact h2'.symm
        rw [h0, h1, h2] at heq
        have hc_pow : (c : ℂ) ^ (n + 2) * ((c : ℂ) * (f 0 ^ (n + 3) + (b : ℂ))) =
            (c : ℂ) ^ (n + 3) * (f 0 ^ (n + 3) + (b : ℂ)) := by
          rw [pow_succ]; ring
        rw [hc_pow, mul_pow] at heq
        have hzero : (c : ℂ) ^ (n + 3) * (b : ℂ) = 0 := by linear_combination heq
        rcases mul_eq_zero.mp hzero with hc3 | hb0
        · exact c.ne_zero (eq_zero_of_pow_eq_zero hc3)
        · exact b.ne_zero hb0⟩
  refine ⟨⟨toFun, invFun, ?_, ?_⟩⟩
  · rintro ⟨x, hx⟩
    apply Subtype.ext
    induction x using Projectivization.ind with
    | h v hv =>
      have hne : v 1 ^ (n + 2) * v 2 - v 0 ^ (n + 3) ≠ 0 := by
        intro h0; exact hx ⟨v, hv, rfl, sub_eq_zero.mp h0⟩
      dsimp only [toFun, invFun]
      have hraw_eq : rawProj (Projectivization.mk ℂ v hv) = raw v := rfl
      by_cases hy : v 1 = 0
      · set f : Fin (n + 1) → ℂ := Fin.cases (v 2 / v 0) (fun i : Fin n => v i.succ.succ.succ / v 0)
        have hcr : rawProj (Projectivization.mk ℂ v hv) = Sum.inl f := by
          rw [hraw_eq]; dsimp only [raw]; rw [if_pos hy]
        have hmatch :
            (match h : rawProj (Projectivization.mk ℂ v hv) with
              | Sum.inl f => Sum.inl f
              | Sum.inr (f, b) => Sum.inr (f, Units.mk0 b (hmem_ne ⟨_, hx⟩ f b h))) =
            Sum.inl f := by
          generalize_proofs hp; split <;> rename_i h' <;> rw [hcr] at h'
          · injection h' with hf; exact congrArg Sum.inl hf.symm
          · cases h'
        rw [hmatch]
        have hv0 : v 0 ≠ 0 := by
          intro h0; apply hne; rw [hy, h0]; simp
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (v 0)⁻¹ (inv_ne_zero hv0), ?_⟩
        ext i
        refine Fin.cases ?_ (fun i₁ => Fin.cases ?_ (fun i₂ => Fin.cases ?_ (fun i₃ => ?_) i₂) i₁) i
        · change (v 0)⁻¹ * v 0 = 1; exact inv_mul_cancel₀ hv0
        · change (v 0)⁻¹ * v (Fin.succ 0) = 0
          rw [← fin1_eq_succ0, hy, mul_zero]
        · change (v 0)⁻¹ * v (Fin.succ (Fin.succ 0)) = v 2 / v 0
          rw [← fin2_eq_succ1, div_eq_inv_mul]
        · change (v 0)⁻¹ * v i₃.succ.succ.succ = v i₃.succ.succ.succ / v 0
          rw [div_eq_inv_mul]
      · set f : Fin (n + 1) → ℂ := Fin.cases (v 0 / v 1) (fun i : Fin n => v i.succ.succ.succ / v 1)
        set b : ℂ := v 2 / v 1 - (v 0 / v 1) ^ (n + 3)
        have hcr : rawProj (Projectivization.mk ℂ v hv) = Sum.inr (f, b) := by
          rw [hraw_eq]; dsimp only [raw]; rw [if_neg hy]
        have hb_ne : b ≠ 0 := hmem_ne ⟨_, hx⟩ f b hcr
        have hmatch :
            (match h : rawProj (Projectivization.mk ℂ v hv) with
              | Sum.inl f => Sum.inl f
              | Sum.inr (f, b) => Sum.inr (f, Units.mk0 b (hmem_ne ⟨_, hx⟩ f b h))) =
            Sum.inr (f, Units.mk0 b hb_ne) := by
          generalize_proofs hp; split <;> rename_i h' <;> rw [hcr] at h'
          · cases h'
          · injection h' with hfb; rcases Prod.mk.inj hfb with ⟨rfl, rfl⟩; rfl
        rw [hmatch]
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (v 1)⁻¹ (inv_ne_zero hy), ?_⟩
        ext i
        refine Fin.cases ?_ (fun i₁ => Fin.cases ?_ (fun i₂ => Fin.cases ?_ (fun i₃ => ?_) i₂) i₁) i
        · change (v 1)⁻¹ * v 0 = v 0 / v 1; rw [div_eq_inv_mul]
        · change (v 1)⁻¹ * v (Fin.succ 0) = 1
          rw [← fin1_eq_succ0]; exact inv_mul_cancel₀ hy
        · change (v 1)⁻¹ * v (Fin.succ (Fin.succ 0)) =
            (v 0 / v 1) ^ (n + 3) + (v 2 / v 1 - (v 0 / v 1) ^ (n + 3))
          rw [← fin2_eq_succ1, add_sub_cancel, div_eq_inv_mul]
        · change (v 1)⁻¹ * v i₃.succ.succ.succ = v i₃.succ.succ.succ / v 1
          rw [div_eq_inv_mul]
  · intro s
    cases s with
    | inl f =>
      have hraw : raw (Fin.cases 1 (Fin.cases 0 (Fin.cases (f 0) (fun i : Fin n => f i.succ)))) =
          Sum.inl f := by
        dsimp only [raw]
        have hv1 : Fin.cases (1 : ℂ) (fun i => Fin.cases 0 (fun i => Fin.cases (f 0) (fun i => f i.succ) i) i) (1 : Fin (n + 3)) = (0 : ℂ) := by
          rw [fin1_eq_succ0]; rfl
        rw [if_pos hv1]
        congr 1
        ext i
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp only [fin2_eq_succ1, Fin.cases_succ, Fin.cases_zero, div_one]
        · simp only [Fin.cases_succ, Fin.cases_zero, div_one]
      dsimp only [toFun, invFun]
      generalize_proofs h1 h2
      split
      · rename_i f' hf'
        change raw _ = Sum.inl f' at hf'
        rw [hraw] at hf'
        injection hf' with h'
        exact congrArg Sum.inl h'.symm
      · rename_i f' b' hb'
        change raw _ = Sum.inr (f', b') at hb'
        rw [hraw] at hb'; cases hb'
    | inr fb =>
      rcases fb with ⟨f, b⟩
      have hraw : raw (Fin.cases (f 0)
          (Fin.cases 1 (Fin.cases (f 0 ^ (n + 3) + (b : ℂ)) (fun i : Fin n => f i.succ)))) =
          Sum.inr (f, (b : ℂ)) := by
        dsimp only [raw]
        have hv1 : Fin.cases (f 0) (fun i => Fin.cases (1 : ℂ) (fun i => Fin.cases (f 0 ^ (n + 3) + (b : ℂ)) (fun i => f i.succ) i) i) (1 : Fin (n + 3)) = (1 : ℂ) := by
          rw [fin1_eq_succ0]; rfl
        have hv2 : Fin.cases (f 0) (fun i => Fin.cases (1 : ℂ) (fun i => Fin.cases (f 0 ^ (n + 3) + (b : ℂ)) (fun i => f i.succ) i) i) (2 : Fin (n + 3)) = f 0 ^ (n + 3) + (b : ℂ) := by
          rw [fin2_eq_succ1]; rfl
        rw [if_neg (by rw [hv1]; exact one_ne_zero)]
        congr 1
        apply Prod.ext
        · ext i
          refine Fin.cases ?_ (fun i' => ?_) i
          · simp only [Fin.cases_zero, hv1, div_one]
          · simp only [Fin.cases_succ, hv1, div_one]
        · simp only [Fin.cases_zero, hv1, hv2, div_one, add_sub_cancel_left]
      dsimp only [toFun, invFun]
      generalize_proofs h1 h2
      split
      · rename_i f' hf'
        change raw _ = Sum.inl f' at hf'
        rw [hraw] at hf'; cases hf'
      · rename_i f' b' hb'
        change raw _ = Sum.inr (f', b') at hb'
        rw [hraw] at hb'; cases hb'
        congr 1; apply Prod.ext <;> [rfl; exact Units.ext rfl]

private lemma higherCuspLocalEq_props (n : ℕ) :
    polyMult (higherCuspLocalEq n) = n + 2 ∧
      Nonempty (tangentConeComplement (higherCuspLocalEq n) ≃ (Fin (n + 2) → ℂ)) := by
  have hs_ne : Finsupp.single (0 : Fin (n + 3)) (n + 3) ≠ Finsupp.single 1 (n + 2) := by
    intro h
    have h1 := Finsupp.ext_iff.mp h 1
    simp at h1
  have hX1 : (MvPolynomial.X (1 : Fin (n + 3)) : MvPolynomial (Fin (n + 3)) ℂ) ^ (n + 2) =
      MvPolynomial.monomial (Finsupp.single 1 (n + 2)) 1 := MvPolynomial.X_pow_eq_monomial
  have hX0 : (MvPolynomial.X (0 : Fin (n + 3)) : MvPolynomial (Fin (n + 3)) ℂ) ^ (n + 3) =
      MvPolynomial.monomial (Finsupp.single 0 (n + 3)) 1 := MvPolynomial.X_pow_eq_monomial
  have hcoeff : ∀ s, MvPolynomial.coeff s (higherCuspLocalEq n) =
      (if Finsupp.single (1 : Fin (n + 3)) (n + 2) = s then (1 : ℂ) else 0) -
      (if Finsupp.single (0 : Fin (n + 3)) (n + 3) = s then (1 : ℂ) else 0) := by
    intro s
    unfold higherCuspLocalEq
    rw [MvPolynomial.coeff_sub, hX1, hX0, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  have hcoeff1 : MvPolynomial.coeff (Finsupp.single (1 : Fin (n + 3)) (n + 2))
      (higherCuspLocalEq n) = 1 := by
    rw [hcoeff, if_pos rfl, if_neg hs_ne, sub_zero]
  have hmem1 : Finsupp.single (1 : Fin (n + 3)) (n + 2) ∈ (higherCuspLocalEq n).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff1]; exact one_ne_zero
  have hne_supp : (higherCuspLocalEq n).support.Nonempty := ⟨_, hmem1⟩
  have hmult : polyMult (higherCuspLocalEq n) = n + 2 := by
    unfold polyMult
    rw [dif_pos hne_supp]
    apply le_antisymm
    · calc
        (higherCuspLocalEq n).support.inf' hne_supp Finsupp.degree
          ≤ Finsupp.degree (Finsupp.single (1 : Fin (n + 3)) (n + 2)) := Finset.inf'_le _ hmem1
        _ = n + 2 := by simp [Finsupp.degree_single]
    · rw [Finset.le_inf'_iff]
      intro s hs
      rw [MvPolynomial.mem_support_iff, hcoeff] at hs
      by_cases h1 : Finsupp.single (1 : Fin (n + 3)) (n + 2) = s
      · rw [← h1, Finsupp.degree_single]
      · by_cases h0 : Finsupp.single (0 : Fin (n + 3)) (n + 3) = s
        · rw [← h0, Finsupp.degree_single]; omega
        · rw [if_neg h1, if_neg h0, sub_zero] at hs
          exact (hs rfl).elim
  have hcone : tangentConeForm (higherCuspLocalEq n) = MvPolynomial.X 1 ^ (n + 2) := by
    unfold tangentConeForm
    rw [hmult]
    ext s
    rw [MvPolynomial.coeff_homogeneousComponent, hcoeff, hX1, MvPolynomial.coeff_monomial]
    by_cases h1 : Finsupp.single (1 : Fin (n + 3)) (n + 2) = s
    · subst h1
      rw [if_pos (by simp [Finsupp.degree_single]), if_pos rfl, if_neg hs_ne, sub_zero]
    · by_cases h0 : Finsupp.single (0 : Fin (n + 3)) (n + 3) = s
      · subst h0
        have hdeg : Finsupp.degree (Finsupp.single (0 : Fin (n + 3)) (n + 3)) ≠ n + 2 := by
          simp [Finsupp.degree_single]
        rw [if_neg hdeg, if_neg h1]
      · rw [if_neg h1, if_neg h0, sub_zero, ite_self]
  refine ⟨hmult, ?_⟩
  let coord : ProjSpace (n + 2) → (Fin (n + 2) → ℂ) :=
    Projectivization.lift
      (fun v => Fin.cases (v.1 0 / v.1 1) (fun i : Fin (n + 1) => v.1 i.succ.succ / v.1 1))
      (by
        intro a b c hbc
        have hc : c ≠ 0 := by intro h; exact a.2 (by simpa [h] using hbc)
        ext i
        refine Fin.cases ?_ (fun i' => ?_) i
        · have ha0 := congrFun hbc 0
          have ha1 := congrFun hbc 1
          simp only [Pi.smul_apply, smul_eq_mul] at ha0 ha1
          change a.1 0 / a.1 1 = b.1 0 / b.1 1
          rw [ha0, ha1, mul_div_mul_left _ _ hc]
        · have hai := congrFun hbc i'.succ.succ
          have ha1 := congrFun hbc 1
          simp only [Pi.smul_apply, smul_eq_mul] at hai ha1
          change a.1 i'.succ.succ / a.1 1 = b.1 i'.succ.succ / b.1 1
          rw [hai, ha1, mul_div_mul_left _ _ hc])
  let invFun : (Fin (n + 2) → ℂ) → tangentConeComplement (higherCuspLocalEq n) := fun w =>
    let v : Fin (n + 3) → ℂ := Fin.cases (w 0) (Fin.cases 1 (fun i : Fin (n + 1) => w i.succ))
    have hv1_eq : v 1 = 1 := by
      simp only [v, fin1_eq_succ0, Fin.cases_succ, Fin.cases_zero]
    have hv : v ≠ 0 := by
      intro h; have := congrFun h 1; rw [hv1_eq] at this; exact one_ne_zero this
    ⟨Projectivization.mk ℂ v hv, ⟨v, hv, rfl, by
      rw [hcone]
      simp only [map_pow, MvPolynomial.eval_X, hv1_eq, one_pow]
      exact one_ne_zero⟩⟩
  refine ⟨⟨fun x => coord x.1, invFun, ?_, ?_⟩⟩
  · rintro ⟨x, v, hv, rfl, hne⟩
    apply Subtype.ext
    rw [hcone] at hne
    simp only [map_pow, MvPolynomial.eval_X] at hne
    have hv1 : v 1 ≠ 0 := fun h => hne (by rw [h, zero_pow (by omega : n + 2 ≠ 0)])
    dsimp only [coord, invFun, Projectivization.lift_mk]
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (v 1)⁻¹ (inv_ne_zero hv1), ?_⟩
    ext i
    refine Fin.cases ?_ (fun i₁ => Fin.cases ?_ (fun i₂ => ?_) i₁) i
    · change (v 1)⁻¹ * v 0 = v 0 / v 1; rw [div_eq_inv_mul]
    · change (v 1)⁻¹ * v (Fin.succ 0) = 1
      rw [← fin1_eq_succ0]; exact inv_mul_cancel₀ hv1
    · change (v 1)⁻¹ * v i₂.succ.succ = v i₂.succ.succ / v 1; rw [div_eq_inv_mul]
  · intro w
    ext i
    refine Fin.cases ?_ (fun i' => ?_) i
    · change w 0 / Fin.cases (w 0) (fun i => Fin.cases 1 (fun i => w i.succ) i) 1 = w 0
      rw [fin1_eq_succ0, Fin.cases_succ, Fin.cases_zero, div_one]
    · change w i'.succ / Fin.cases (w 0) (fun i => Fin.cases 1 (fun i => w i.succ) i) 1 = w i'.succ
      rw [fin1_eq_succ0, Fin.cases_succ, Fin.cases_zero, div_one]

private lemma part2 :
    Nonempty (gmComplement ≃ ℂˣ) ∧
    (∀ r : ℕ,
      (∀ p q : SplitBundlePre 1 1, ∀ (lam mu : ℂˣ),
        (∀ i, q.1.1 i = (lam : ℂ) * p.1.1 i) →
        (∀ j, q.1.2 j = (mu : ℂ) * (lam : ℂ) ^ hirzWeights r j * p.1.2 j) →
        hirzAnticanonicalPoly r q =
          (lam : ℂ) ^ (anticanonicalBideg 1 1 (hirzWeights r)).1 *
          (mu : ℂ) ^ (anticanonicalBideg 1 1 (hirzWeights r)).2 *
          hirzAnticanonicalPoly r p) ∧
      Nonempty (hirzComplement r ≃
        ({ z : ℂ // ∀ j ∈ Finset.range (r + 1), z ≠ ((j + 1 : ℕ) : ℂ) } × ℂ))) ∧
    (∀ n r : ℕ,
      (∀ p q : SplitBundlePre (n + 1) 2, ∀ (lam mu : ℂˣ),
        (∀ i, q.1.1 i = (lam : ℂ) * p.1.1 i) →
        (∀ j, q.1.2 j = (mu : ℂ) * (lam : ℂ) ^ cuspWeights r j * p.1.2 j) →
        cuspAnticanonicalPoly n r q =
          (lam : ℂ) ^ (anticanonicalBideg (n + 1) 2 (cuspWeights r)).1 *
          (mu : ℂ) ^ (anticanonicalBideg (n + 1) 2 (cuspWeights r)).2 *
          cuspAnticanonicalPoly n r p) ∧
      Nonempty (cuspBundleComplement n r ≃
        ({ z : ℂ // ∀ j ∈ Finset.range (n + 1 + r), z ≠ ((j + 1 : ℕ) : ℂ) } ×
          (Fin n → ℂ) × (ℂ ⊕ (ℂ × ℂˣ))))) ∧
    (Nonempty (cuspidalCubic ≃ ProjSpace 1) ∧
      Nonempty ((cuspidalCubicᶜ : Set (ProjSpace 2)) ≃ (ℂ ⊕ (ℂ × ℂˣ))) ∧
      ∀ j : ℕ, polyMult (cuspLocalEq2 j) = 1 ∧
        Nonempty (tangentConeComplement (cuspLocalEq2 j) ≃ (Fin 1 → ℂ))) ∧
    (∀ n : ℕ,
      Nonempty (((higherCuspHypersurface n)ᶜ : Set (ProjSpace (n + 2))) ≃
        ((Fin (n + 1) → ℂ) ⊕ ((Fin (n + 1) → ℂ) × ℂˣ))) ∧
      polyMult (higherCuspLocalEq n) = n + 2 ∧
      Nonempty (tangentConeComplement (higherCuspLocalEq n) ≃ (Fin (n + 2) → ℂ))) :=
  ⟨gmComplement_equiv,
   fun r => ⟨hirz_homog r, hirz_complement_equiv r⟩,
   fun n r => ⟨cusp_homog n r, cuspBundle_complement_equiv n r⟩,
   ⟨cuspidalCubic_equiv, cuspidalCubic_compl_equiv, cuspLocalEq2_props⟩,
   fun n => ⟨higherCusp_compl_equiv n, (higherCuspLocalEq_props n).1, (higherCuspLocalEq_props n).2⟩⟩

/-! ## Section 3: Tate E-Polynomials, Resolution Compatibility, and `p(1 + t)` Unboundedness -/

private lemma ePQ_tatePoly (P : Polynomial ℤ) (p q : ℕ) :
    ePQ (tatePoly P) p q = if p = q then P.coeff p else 0 := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    have hadd : tatePoly (f + g) = tatePoly f + tatePoly g := map_add _ f g
    rw [hadd, ePQ_add, hf, hg, Polynomial.coeff_add]
    split_ifs <;> ring
  | monomial n a =>
    have h : tatePoly (Polynomial.monomial n a) = a • qVar ^ n := by
      simp [tatePoly, Polynomial.aeval_monomial]
    rw [h, ePQ_smul, ePQ_qVar_pow, Polynomial.coeff_monomial]
    split_ifs <;> first | rfl | omega

private lemma eulerChar_tatePoly (P : Polynomial ℤ) :
    eulerChar (tatePoly P) = (shiftOne P).coeff 0 := by
  have heval : eulerChar (tatePoly P) = P.eval 1 := by
    induction P using Polynomial.induction_on' with
    | add f g hf hg =>
      simp only [tatePoly, eulerChar, map_add, Polynomial.eval_add] at hf hg ⊢
      rw [hf, hg]
    | monomial n a =>
      simp [tatePoly, eulerChar, qVar, uVar, vVar, Polynomial.aeval_monomial,
        Polynomial.eval_monomial]
  rw [heval, shiftOne, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
  simp

private lemma realized_monic_deg {d : ℕ} {P : Polynomial ℤ} (h : IsRealizedTateLogCY d P) :
    1 ≤ d ∧ P.natDegree = d ∧ P.Monic := by
  induction h with
  | torus1 =>
    refine ⟨le_rfl, ?_, Polynomial.monic_X_sub_C 1⟩
    exact Polynomial.natDegree_X_sub_C 1
  | hirzMinus r =>
    have hdeg : (Polynomial.X ^ 2 - ((r + 1 : ℕ) : ℤ) • Polynomial.X : Polynomial ℤ).natDegree = 2 := by
      have h1 : (((r + 1 : ℕ) : ℤ) • Polynomial.X : Polynomial ℤ).natDegree <
          (Polynomial.X ^ 2 : Polynomial ℤ).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        calc
          (((r + 1 : ℕ) : ℤ) • Polynomial.X : Polynomial ℤ).natDegree
            ≤ (Polynomial.X : Polynomial ℤ).natDegree := Polynomial.natDegree_smul_le _ _
          _ = 1 := Polynomial.natDegree_X
          _ < 2 := by norm_num
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
    have hmon : (Polynomial.X ^ 2 - ((r + 1 : ℕ) : ℤ) • Polynomial.X : Polynomial ℤ).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X]
      norm_num
    exact ⟨by omega, hdeg, hmon⟩
  | cuspBundleMinus n r =>
    have hlt : (((n + 1 + r : ℕ) : ℤ) • Polynomial.X ^ (n + 2) : Polynomial ℤ).natDegree <
        (Polynomial.X ^ (n + 3) : Polynomial ℤ).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      calc
        (((n + 1 + r : ℕ) : ℤ) • Polynomial.X ^ (n + 2) : Polynomial ℤ).natDegree
          ≤ (Polynomial.X ^ (n + 2) : Polynomial ℤ).natDegree := Polynomial.natDegree_smul_le _ _
        _ = n + 2 := Polynomial.natDegree_X_pow (n + 2)
        _ < n + 3 := by omega
    have hdeg :
        (Polynomial.X ^ (n + 3) -
          ((n + 1 + r : ℕ) : ℤ) • Polynomial.X ^ (n + 2) : Polynomial ℤ).natDegree = n + 3 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hmon :
        (Polynomial.X ^ (n + 3) -
          ((n + 1 + r : ℕ) : ℤ) • Polynomial.X ^ (n + 2) : Polynomial ℤ).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_X_pow,
        ite_true, if_neg (by omega : n + 3 ≠ n + 2), mul_zero, sub_zero]
    exact ⟨by omega, hdeg, hmon⟩
  | blowupPlus2 k =>
    have hlt : ((k : ℤ) • Polynomial.X : Polynomial ℤ).natDegree <
        (Polynomial.X ^ 2 : Polynomial ℤ).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      calc
        ((k : ℤ) • Polynomial.X : Polynomial ℤ).natDegree
          ≤ (Polynomial.X : Polynomial ℤ).natDegree := Polynomial.natDegree_smul_le _ _
        _ = 1 := Polynomial.natDegree_X
        _ < 2 := by norm_num
    have hdeg : (Polynomial.X ^ 2 + (k : ℤ) • Polynomial.X : Polynomial ℤ).natDegree = 2 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hmon : (Polynomial.X ^ 2 + (k : ℤ) • Polynomial.X : Polynomial ℤ).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
      simp only [Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X]
      norm_num
    exact ⟨by omega, hdeg, hmon⟩
  | blowupPlusHigher n k =>
    have hlt : (((k : ℤ) - 1) • Polynomial.X ^ (n + 2) : Polynomial ℤ).natDegree <
        (Polynomial.X ^ (n + 3) : Polynomial ℤ).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      calc
        (((k : ℤ) - 1) • Polynomial.X ^ (n + 2) : Polynomial ℤ).natDegree
          ≤ (Polynomial.X ^ (n + 2) : Polynomial ℤ).natDegree := Polynomial.natDegree_smul_le _ _
        _ = n + 2 := Polynomial.natDegree_X_pow (n + 2)
        _ < n + 3 := by omega
    have hdeg :
        (Polynomial.X ^ (n + 3) +
          ((k : ℤ) - 1) • Polynomial.X ^ (n + 2) : Polynomial ℤ).natDegree = n + 3 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hmon :
        (Polynomial.X ^ (n + 3) +
          ((k : ℤ) - 1) • Polynomial.X ^ (n + 2) : Polynomial ℤ).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
      simp only [Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_X_pow,
        ite_true, if_neg (by omega : n + 3 ≠ n + 2), mul_zero, add_zero]
    exact ⟨by omega, hdeg, hmon⟩
  | @prod d₁ d₂ P₁ P₂ _ _ ih₁ ih₂ =>
    refine ⟨by omega, ?_, ih₁.2.2.mul ih₂.2.2⟩
    rw [ih₁.2.2.natDegree_mul ih₂.2.2, ih₁.2.1, ih₂.2.1]

private def projSpaceHodge (d : ℕ) : SmoothProjHodge d where
  h p q := if p = q ∧ p ≤ d then 1 else 0
  vanish p q h := by
    split_ifs with h1
    · omega
    · rfl
  symm p q := by
    split_ifs with h1 h2 <;> omega
  duality p q hp hq := by
    split_ifs with h1 h2 <;> omega
  connected := by simp

private lemma realized_has_resolution {d : ℕ} {P : Polynomial ℤ} (h : IsRealizedTateLogCY d P) :
    1 ≤ d ∧ ∃ R : ResolutionData d, R.ePoly = tatePoly P := by
  obtain ⟨hd, hdeg, hmon⟩ := realized_monic_deg h
  refine ⟨hd, ⟨projSpaceHodge d, 0, 0, (projSpaceHodge d).ePoly - tatePoly P, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨fun _ _ _ => ePQ_zero _ _, fun _ _ => by simp [ePQ_zero]⟩
  · exact ⟨fun _ _ _ => ePQ_zero _ _, fun _ _ => by simp [ePQ_zero]⟩
  · refine ⟨?_, ?_⟩
    · intro p q hpq
      rw [ePQ_sub, ePQ_smoothProjHodge, ePQ_tatePoly]
      by_cases heq : p = q
      · subst heq
        have hpd : d ≤ p := by omega
        by_cases hpe : p = d
        · subst hpe
          have heven : (-1 : ℤ) ^ (p + p) = 1 := by rw [← two_mul, pow_mul]; norm_num
          have hcoeff : P.coeff p = 1 := by
            rw [← hdeg]; exact hmon.leadingCoeff
          simp [projSpaceHodge, heven, hcoeff]
        · have hgt : d < p := by omega
          have hcoeff : P.coeff p = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [projSpaceHodge, show ¬ p ≤ d by omega, hcoeff]
      · simp [projSpaceHodge, heq]
    · intro p q
      rw [ePQ_sub, ePQ_sub, ePQ_smoothProjHodge, ePQ_smoothProjHodge, ePQ_tatePoly, ePQ_tatePoly,
        (projSpaceHodge d).symm p q, Nat.add_comm p q]
      by_cases heq : p = q
      · subst heq; rfl
      · simp [heq, Ne.symm heq]
  · unfold ResolutionData.ePoly
    ring

private lemma coeff_shiftOne_X_pow (n j : ℕ) :
    (shiftOne (Polynomial.X ^ n)).coeff j = (n.choose j : ℤ) := by
  unfold shiftOne
  rw [Polynomial.pow_comp, Polynomial.X_comp, add_pow]
  simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_natCast,
    Polynomial.coeff_X_pow]
  by_cases hj : j ≤ n
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj.symm]
    · intro hj'; exact (hj' (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj), Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro b hb
    have hb' : b ≠ j := by
      have := Finset.mem_range.mp hb
      omega
    simp [hb'.symm]

private lemma choose_le_two_pow (n j : ℕ) : n.choose j ≤ 2 ^ n := by
  by_cases hj : j ≤ n
  · calc
      n.choose j ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)]
    exact Nat.zero_le _

private lemma realized_minus_family {d : ℕ} (hd : 2 ≤ d) (r : ℕ) :
    IsRealizedTateLogCY d
      (Polynomial.X ^ d - ((d - 1 + r : ℕ) : ℤ) • Polynomial.X ^ (d - 1)) := by
  rcases Nat.eq_or_lt_of_le hd with rfl | hlt
  · simpa [Nat.add_comm] using IsRealizedTateLogCY.hirzMinus r
  · obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
    have h := IsRealizedTateLogCY.cuspBundleMinus n (r + 1)
    convert h using 2
    congr 1
    omega

private lemma realized_plus_family {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    IsRealizedTateLogCY d
      (Polynomial.X ^ d + (k : ℤ) • Polynomial.X ^ (d - 1)) := by
  rcases Nat.eq_or_lt_of_le hd with rfl | hlt
  · simpa using IsRealizedTateLogCY.blowupPlus2 k
  · obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
    have h := IsRealizedTateLogCY.blowupPlusHigher n (k + 1)
    convert h using 2
    push_cast
    ring

private lemma part3 :
    (∀ d P, IsRealizedTateLogCY d P → 1 ≤ d ∧ ∃ R : ResolutionData d, R.ePoly = tatePoly P) ∧
    (∀ P : Polynomial ℤ, eulerChar (tatePoly P) = (shiftOne P).coeff 0) ∧
    (∀ d : ℕ, 2 ≤ d → ∀ M : ℤ,
      (∃ P, IsRealizedTateLogCY d P ∧ ∀ j < d, (shiftOne P).coeff j < -M) ∧
      (∃ P, IsRealizedTateLogCY d P ∧ ∀ j < d, M < (shiftOne P).coeff j)) := by
  refine ⟨fun _ _ h => realized_has_resolution h, eulerChar_tatePoly, ?_⟩
  intro d hd M
  refine ⟨?_, ?_⟩
  · let r : ℕ := Int.toNat (|M| + (2 ^ d : ℤ) + 1)
    refine ⟨Polynomial.X ^ d - ((d - 1 + r : ℕ) : ℤ) • Polynomial.X ^ (d - 1),
      realized_minus_family hd r, ?_⟩
    intro j hj
    have hcomp : shiftOne (Polynomial.X ^ d - ((d - 1 + r : ℕ) : ℤ) • Polynomial.X ^ (d - 1)) =
        shiftOne (Polynomial.X ^ d) -
          ((d - 1 + r : ℕ) : ℤ) • shiftOne (Polynomial.X ^ (d - 1)) := by
      simp [shiftOne, Polynomial.sub_comp]
    rw [hcomp, Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul,
      coeff_shiftOne_X_pow, coeff_shiftOne_X_pow]
    have hpos : (1 : ℤ) ≤ ((d - 1).choose j : ℤ) := by
      exact_mod_cast Nat.choose_pos (by omega : j ≤ d - 1)
    have hle : (d.choose j : ℤ) ≤ (2 ^ d : ℤ) := by
      exact_mod_cast choose_le_two_pow d j
    have hr : |M| + (2 ^ d : ℤ) + 1 ≤ (r : ℤ) := by
      have hnn : 0 ≤ |M| + (2 ^ d : ℤ) + 1 := by positivity
      exact le_of_eq (Int.toNat_of_nonneg hnn).symm
    have hcoeff_ge : ((d - 1 + r : ℕ) : ℤ) ≥ |M| + (2 ^ d : ℤ) + 1 := by
      push_cast; omega
    have hmul : ((d - 1 + r : ℕ) : ℤ) * ((d - 1).choose j : ℤ) ≥ ((d - 1 + r : ℕ) : ℤ) := by
      nlinarith
    have habs : -M ≤ |M| := neg_le_abs M
    have habs2 : M ≤ |M| := le_abs_self M
    linarith
  · let k : ℕ := Int.toNat (|M| + 1)
    refine ⟨Polynomial.X ^ d + (k : ℤ) • Polynomial.X ^ (d - 1),
      realized_plus_family hd k, ?_⟩
    intro j hj
    have hcomp : shiftOne (Polynomial.X ^ d + (k : ℤ) • Polynomial.X ^ (d - 1)) =
        shiftOne (Polynomial.X ^ d) + (k : ℤ) • shiftOne (Polynomial.X ^ (d - 1)) := by
      simp [shiftOne, Polynomial.add_comp]
    rw [hcomp, Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul,
      coeff_shiftOne_X_pow, coeff_shiftOne_X_pow]
    have hpos : (1 : ℤ) ≤ ((d - 1).choose j : ℤ) := by
      exact_mod_cast Nat.choose_pos (by omega : j ≤ d - 1)
    have hk : |M| + 1 ≤ (k : ℤ) := by
      have hnn : 0 ≤ |M| + 1 := by positivity
      exact le_of_eq (Int.toNat_of_nonneg hnn).symm
    have hmul : (k : ℤ) * ((d - 1).choose j : ℤ) ≥ (k : ℤ) := by nlinarith
    have hnn : (0 : ℤ) ≤ (d.choose j : ℤ) := Nat.cast_nonneg _
    have habs : M ≤ |M| := le_abs_self M
    linarith

/-! ## Section 4: Products with Tori and Triangular Test Polynomials -/

private lemma realized_torus_pow (s : ℕ) (hs : 1 ≤ s) :
    IsRealizedTateLogCY s ((Polynomial.X - 1) ^ s) := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · simpa using IsRealizedTateLogCY.torus1
    · rw [pow_succ]
      exact IsRealizedTateLogCY.prod (ih hpos) IsRealizedTateLogCY.torus1

private noncomputable def triBase (d m : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ m * (Polynomial.X - 1) ^ (d - m)

private noncomputable def triSlope (d m : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ (m - 1) * (Polynomial.X - 1) ^ (d - m)

private lemma realized_tri_plus {d m : ℕ} (hm2 : 2 ≤ m) (hmd : m ≤ d) (k : ℕ) :
    IsRealizedTateLogCY d (triBase d m + (k : ℤ) • triSlope d m) := by
  have hbase := realized_plus_family hm2 k
  rcases Nat.eq_or_lt_of_le hmd with rfl | hlt
  · simp only [triBase, triSlope, Nat.sub_self, pow_zero, mul_one]
    exact hbase
  · have htor := realized_torus_pow (d - m) (by omega)
    have hprod := IsRealizedTateLogCY.prod hbase htor
    rw [show m + (d - m) = d by omega] at hprod
    convert hprod using 1
    unfold triBase triSlope
    rw [add_mul, smul_mul_assoc]

private lemma realized_tri_minus {d m : ℕ} (hm2 : 2 ≤ m) (hmd : m ≤ d) (r : ℕ) :
    IsRealizedTateLogCY d (triBase d m - ((m - 1 + r : ℕ) : ℤ) • triSlope d m) := by
  have hbase := realized_minus_family hm2 r
  rcases Nat.eq_or_lt_of_le hmd with rfl | hlt
  · simp only [triBase, triSlope, Nat.sub_self, pow_zero, mul_one]
    exact hbase
  · have htor := realized_torus_pow (d - m) (by omega)
    have hprod := IsRealizedTateLogCY.prod hbase htor
    rw [show m + (d - m) = d by omega] at hprod
    convert hprod using 1
    unfold triBase triSlope
    rw [sub_mul, smul_mul_assoc]

private lemma triSlope_coeff_lt {d m j : ℕ} (hj : j < m - 1) :
    (triSlope d m).coeff j = 0 := by
  unfold triSlope
  rw [Polynomial.coeff_X_pow_mul']
  exact if_neg (by omega)

private lemma triSlope_coeff_diag {d m : ℕ} :
    (triSlope d m).coeff (m - 1) = (-1 : ℤ) ^ (d - m) := by
  unfold triSlope
  rw [Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, zero_sub]

private lemma triSlope_coeff_top {d m : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) :
    (triSlope d m).coeff d = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  unfold triSlope
  have h1 : (Polynomial.X ^ (m - 1) : Polynomial ℤ).Monic := Polynomial.monic_X_pow (m - 1)
  have h2 : ((Polynomial.X - 1) ^ (d - m) : Polynomial ℤ).Monic :=
    (Polynomial.monic_X_sub_C 1).pow (d - m)
  rw [h1.natDegree_mul h2, Polynomial.natDegree_X_pow, ← Polynomial.C_1,
    (Polynomial.monic_X_sub_C (1 : ℤ)).natDegree_pow (d - m),
    Polynomial.natDegree_X_sub_C]
  omega

private lemma doubleSum_tatePoly (d : ℕ) (c : ℕ → ℕ → ℝ) (P : Polynomial ℤ) :
    (∑ p ∈ Finset.range (d + 1), ∑ q ∈ Finset.range (d + 1),
      c p q * (ePQ (tatePoly P) p q : ℝ)) =
    ∑ k ∈ Finset.range (d + 1), c k k * (P.coeff k : ℝ) := by
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_eq_single p]
  · rw [ePQ_tatePoly, if_pos rfl]
  · intro q _ hqp
    rw [ePQ_tatePoly, if_neg hqp.symm, Int.cast_zero, mul_zero]
  · intro hp'; exact (hp' hp).elim

private lemma real_lin_nonneg_of_lower_bound {a b B : ℝ}
    (h : ∀ k : ℕ, B ≤ a + (k : ℝ) * b) : 0 ≤ b := by
  by_contra hb
  push Not at hb
  have hneg : 0 < -b := neg_pos.mpr hb
  obtain ⟨k, hk⟩ := exists_nat_gt ((a - B) / (-b))
  have hmul : a - B < (k : ℝ) * (-b) := (div_lt_iff₀ hneg).mp hk
  have hbk := h k
  linarith

private lemma real_lin_nonpos_of_lower_bound {a b B : ℝ} {s : ℕ}
    (h : ∀ r : ℕ, B ≤ a - ((s + r : ℕ) : ℝ) * b) : b ≤ 0 := by
  have h' : ∀ r : ℕ, B ≤ (a - (s : ℝ) * b) + (r : ℝ) * (-b) := by
    intro r
    have hr := h r
    push_cast at hr
    linarith
  have hnn := real_lin_nonneg_of_lower_bound h'
  linarith

private lemma part4 :
    (∀ d : ℕ, 2 ≤ d → ∀ (c : ℕ → ℕ → ℝ),
      (∃ B : ℝ, ∀ P, IsRealizedTateLogCY d P →
        B ≤ ∑ p ∈ Finset.range (d + 1), ∑ q ∈ Finset.range (d + 1),
          c p q * (ePQ (tatePoly P) p q : ℝ)) →
      ∀ k, 1 ≤ k → k < d → c k k = 0) ∧
    (∀ d : ℕ, 2 ≤ d → ∀ k, 1 ≤ k → k < d → ∀ M : ℤ,
      (∃ P, IsRealizedTateLogCY d P ∧ M < ePQ (tatePoly P) k k) ∧
      (∃ P, IsRealizedTateLogCY d P ∧ ePQ (tatePoly P) k k < -M)) := by
  refine ⟨?_, ?_⟩
  · intro d hd c ⟨B, hB⟩
    let L : Polynomial ℤ → ℝ := fun P => ∑ j ∈ Finset.range (d + 1), c j j * (P.coeff j : ℝ)
    have hBL : ∀ P, IsRealizedTateLogCY d P → B ≤ L P := by
      intro P hP
      dsimp only [L]
      rw [← doubleSum_tatePoly]
      exact hB P hP
    have hL_add : ∀ P Q, L (P + Q) = L P + L Q := by
      intro P Q
      simp only [L, Polynomial.coeff_add, Int.cast_add, mul_add, Finset.sum_add_distrib]
    have hL_sub : ∀ P Q, L (P - Q) = L P - L Q := by
      intro P Q
      simp only [L, Polynomial.coeff_sub, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
    have hL_smul : ∀ (a : ℤ) (P : Polynomial ℤ), L (a • P) = (a : ℝ) * L P := by
      intro a P
      simp only [L, Polynomial.coeff_smul, smul_eq_mul, Int.cast_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    have hL_zero : ∀ m, 2 ≤ m → m ≤ d → L (triSlope d m) = 0 := by
      intro m hm2 hmd
      have hge : 0 ≤ L (triSlope d m) := by
        apply real_lin_nonneg_of_lower_bound (a := L (triBase d m)) (B := B)
        intro k
        have hk := hBL _ (realized_tri_plus hm2 hmd k)
        rw [hL_add, hL_smul] at hk
        simpa using hk
      have hle : L (triSlope d m) ≤ 0 := by
        apply real_lin_nonpos_of_lower_bound (a := L (triBase d m)) (B := B) (s := m - 1)
        intro r
        have hr := hBL _ (realized_tri_minus hm2 hmd r)
        rw [hL_sub, hL_smul] at hr
        simpa using hr
      linarith
    have hdesc : ∀ t : ℕ, t < d - 1 → c (d - 1 - t) (d - 1 - t) = 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        let k := d - 1 - t
        let m := k + 1
        have hm2 : 2 ≤ m := by omega
        have hmd : m ≤ d := by omega
        have h0 := hL_zero m hm2 hmd
        have hcollapse : L (triSlope d m) = c k k * (((-1 : ℤ) ^ (d - m)) : ℝ) := by
          unfold L
          rw [Finset.sum_eq_single k]
          · have hmk : m - 1 = k := by omega
            rw [← hmk, triSlope_coeff_diag]
            push_cast
            rfl
          · intro j hj hjk
            have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            by_cases hjlt : j < k
            · rw [triSlope_coeff_lt (by omega : j < m - 1), Int.cast_zero, mul_zero]
            · by_cases hjeq : j = d
              · rw [hjeq, triSlope_coeff_top (by omega) hmd, Int.cast_zero, mul_zero]
              · have hjgt : k < j := by omega
                have hjlt' : j < d := by omega
                let t' := d - 1 - j
                have ht' : t' < t := by omega
                have hjd' : d - 1 - t' = j := by omega
                have hc0 : c j j = 0 := by
                  rw [← hjd']
                  exact ih t' ht' (by omega)
                rw [hc0, zero_mul]
          · intro hk'
            exact (hk' (Finset.mem_range.mpr (by omega))).elim
        rw [hcollapse] at h0
        have hpow_ne : (((-1 : ℤ) ^ (d - m)) : ℝ) ≠ 0 := by
          norm_cast
          exact pow_ne_zero _ (by norm_num)
        exact (mul_eq_zero.mp h0).resolve_right hpow_ne
    intro k hk1 hkd
    have hspec := hdesc (d - 1 - k) (by omega)
    have heq : d - 1 - (d - 1 - k) = k := by omega
    rw [heq] at hspec
    exact hspec
  · intro d hd k hk1 hkd M
    let m := k + 1
    have hm2 : 2 ≤ m := by omega
    have hmd : m ≤ d := by omega
    have hdiag : (triSlope d m).coeff k = (-1 : ℤ) ^ (d - m) := by
      have : k = m - 1 := by omega
      rw [this]
      exact triSlope_coeff_diag
    set a₀ : ℤ := (triBase d m).coeff k with ha₀_def
    have hm1_nn : (0 : ℤ) ≤ ((m - 1 : ℕ) : ℤ) := Nat.cast_nonneg _
    have hpow_or : (-1 : ℤ) ^ (d - m) = 1 ∨ (-1 : ℤ) ^ (d - m) = -1 := by
      rcases Nat.even_or_odd (d - m) with ⟨t, ht⟩ | ⟨t, ht⟩
      · left; rw [ht, ← two_mul, pow_mul]; norm_num
      · right; rw [ht, pow_succ, pow_mul]; norm_num
    rcases hpow_or with hpos | hneg
    · refine ⟨?_, ?_⟩
      · let r : ℕ := Int.toNat (|M| + |a₀| + 1)
        refine ⟨triBase d m + (r : ℤ) • triSlope d m, realized_tri_plus hm2 hmd r, ?_⟩
        rw [ePQ_tatePoly, if_pos rfl, Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul,
          ← ha₀_def, hdiag, hpos, mul_one]
        have hr : |M| + |a₀| + 1 ≤ (r : ℤ) := by
          have hnn : 0 ≤ |M| + |a₀| + 1 := by positivity
          exact le_of_eq (Int.toNat_of_nonneg hnn).symm
        have h1 : M ≤ |M| := le_abs_self M
        have h2 : -a₀ ≤ |a₀| := neg_le_abs a₀
        linarith
      · let r : ℕ := Int.toNat (|M| + |a₀| + 1)
        refine ⟨triBase d m - ((m - 1 + r : ℕ) : ℤ) • triSlope d m,
          realized_tri_minus hm2 hmd r, ?_⟩
        rw [ePQ_tatePoly, if_pos rfl, Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul,
          ← ha₀_def, hdiag, hpos, mul_one]
        have hr : |M| + |a₀| + 1 ≤ (r : ℤ) := by
          have hnn : 0 ≤ |M| + |a₀| + 1 := by positivity
          exact le_of_eq (Int.toNat_of_nonneg hnn).symm
        have h1 : M ≤ |M| := le_abs_self M
        have h2 : a₀ ≤ |a₀| := le_abs_self a₀
        push_cast
        linarith
    · refine ⟨?_, ?_⟩
      · let r : ℕ := Int.toNat (|M| + |a₀| + 1)
        refine ⟨triBase d m - ((m - 1 + r : ℕ) : ℤ) • triSlope d m,
          realized_tri_minus hm2 hmd r, ?_⟩
        rw [ePQ_tatePoly, if_pos rfl, Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul,
          ← ha₀_def, hdiag, hneg]
        have hr : |M| + |a₀| + 1 ≤ (r : ℤ) := by
          have hnn : 0 ≤ |M| + |a₀| + 1 := by positivity
          exact le_of_eq (Int.toNat_of_nonneg hnn).symm
        have h1 : M ≤ |M| := le_abs_self M
        have h2 : -a₀ ≤ |a₀| := neg_le_abs a₀
        push_cast
        linarith
      · let r : ℕ := Int.toNat (|M| + |a₀| + 1)
        refine ⟨triBase d m + (r : ℤ) • triSlope d m, realized_tri_plus hm2 hmd r, ?_⟩
        rw [ePQ_tatePoly, if_pos rfl, Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul,
          ← ha₀_def, hdiag, hneg]
        have hr : |M| + |a₀| + 1 ≤ (r : ℤ) := by
          have hnn : 0 ≤ |M| + |a₀| + 1 := by positivity
          exact le_of_eq (Int.toNat_of_nonneg hnn).symm
        have h1 : M ≤ |M| := le_abs_self M
        have h2 : a₀ ≤ |a₀| := le_abs_self a₀
        linarith

/-! ## Section 5: Multigraph Euler Inequality and Surface Weight-Zero Constant Bounds -/

private def edgeGraph {V : Type} (m : ℕ) (f g : Fin m → V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ b : Fin m, (x = f b ∧ y = g b) ∨ (x = g b ∧ y = f b)
  symm := ⟨fun _ _ ⟨hne, b, h⟩ =>
    ⟨hne.symm, b, h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private lemma add_edge_reachable {V : Type} {G₁ G₂ : SimpleGraph V} {u v : V}
    (_hle : G₁ ≤ G₂)
    (hstep : ∀ x y, G₂.Adj x y → G₁.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u))
    {x y : V} (hr : G₂.Reachable x y) :
    G₁.Reachable x y ∨
      (G₁.Reachable x u ∧ G₁.Reachable v y) ∨
      (G₁.Reachable x v ∧ G₁.Reachable u y) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons a b c hab _ ih =>
    rcases hstep a b hab with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ih with hbc | ⟨hbu, hvc⟩ | ⟨hbv, huc⟩
      · exact Or.inl (h1.reachable.trans hbc)
      · exact Or.inr (Or.inl ⟨h1.reachable.trans hbu, hvc⟩)
      · exact Or.inr (Or.inr ⟨h1.reachable.trans hbv, huc⟩)
    · rcases ih with hvc | ⟨hvu, hvc⟩ | ⟨hvv, huc⟩
      · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, hvc⟩)
      · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, hvc⟩)
      · exact Or.inl huc
    · rcases ih with huc | ⟨huu, hvc⟩ | ⟨huv, huc⟩
      · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, huc⟩)
      · exact Or.inl hvc
      · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, huc⟩)

private lemma add_edge_components_le {V : Type} [Finite V] {G₁ G₂ : SimpleGraph V} {u v : V}
    (hle : G₁ ≤ G₂)
    (hstep : ∀ x y, G₂.Adj x y → G₁.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) :
    Nat.card G₁.ConnectedComponent ≤ Nat.card G₂.ConnectedComponent + 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let φ : G₁.ConnectedComponent → G₂.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  let cu : G₁.ConnectedComponent := G₁.connectedComponentMk u
  have hinj : Function.Injective (fun c : { c : G₁.ConnectedComponent // c ≠ cu } => φ c.1) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
    apply Subtype.ext
    induction a using SimpleGraph.ConnectedComponent.ind with
    | h x =>
      induction b using SimpleGraph.ConnectedComponent.ind with
      | h y =>
        have hxy : G₂.Reachable x y := SimpleGraph.ConnectedComponent.exact heq
        rcases add_edge_reachable hle hstep hxy with h1 | ⟨hxu, _⟩ | ⟨_, huy⟩
        · exact SimpleGraph.ConnectedComponent.sound h1
        · exact (ha (SimpleGraph.ConnectedComponent.sound hxu)).elim
        · exact (hb (SimpleGraph.ConnectedComponent.sound huy.symm)).elim
  have hle_card :
      Fintype.card { c : G₁.ConnectedComponent // c ≠ cu } ≤ Fintype.card G₂.ConnectedComponent :=
    Fintype.card_le_of_injective _ hinj
  have hsub : Fintype.card { c : G₁.ConnectedComponent // c ≠ cu } =
      Fintype.card G₁.ConnectedComponent - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

private def botConnectedComponentEquiv (V : Type) :
    V ≃ (⊥ : SimpleGraph V).ConnectedComponent where
  toFun := (⊥ : SimpleGraph V).connectedComponentMk
  invFun := SimpleGraph.ConnectedComponent.lift id (by
    intro a b p _
    cases p with
    | nil => rfl
    | cons hab _ => exact False.elim hab)
  left_inv := fun _ => rfl
  right_inv := fun c => by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v => rfl

private lemma euler_multigraph_bound {V : Type} [Fintype V] (m : ℕ) (f g : Fin m → V) :
    Fintype.card V ≤ m + Nat.card (edgeGraph m f g).ConnectedComponent := by
  induction m with
  | zero =>
    have hbot : edgeGraph 0 f g = ⊥ := by
      ext x y
      simp only [edgeGraph, SimpleGraph.bot_adj, iff_false, not_and, not_exists]
      intro _ b
      exact Fin.elim0 b
    rw [hbot, zero_add]
    classical
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (botConnectedComponentEquiv V)]
  | succ m ih =>
    let f' : Fin m → V := fun b => f b.castSucc
    let g' : Fin m → V := fun b => g b.castSucc
    have hle : edgeGraph m f' g' ≤ edgeGraph (m + 1) f g := by
      intro x y ⟨hne, b, hb⟩
      exact ⟨hne, b.castSucc, hb⟩
    have hstep : ∀ x y, (edgeGraph (m + 1) f g).Adj x y →
        (edgeGraph m f' g').Adj x y ∨
          (x = f (Fin.last m) ∧ y = g (Fin.last m)) ∨
          (x = g (Fin.last m) ∧ y = f (Fin.last m)) := by
      intro x y ⟨hne, b, hb⟩
      refine Fin.lastCases ?_ (fun b' => ?_) b hb
      · intro hb'
        exact Or.inr hb'
      · intro hb'
        exact Or.inl ⟨hne, b', hb'⟩
    have hstep_card := add_edge_components_le hle hstep
    have hih := ih f' g'
    omega

private lemma curve_underlying_eq_edgeGraph (C : CompactCurveData) :
    C.underlyingGraph =
      edgeGraph C.numBranch (fun b => Sum.inl (C.branchComp b))
        (fun b => Sum.inr (C.branchSing b)) := by
  ext x y
  constructor
  · intro ⟨b, hb⟩
    have hne : x ≠ y := by
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    exact ⟨hne, b, hb⟩
  · intro ⟨_, b, hb⟩
    exact ⟨b, hb⟩

private lemma curve_euler_ineq (C : CompactCurveData) :
    C.numComp + C.numSing ≤ C.numBranch + C.numConnectedComponents := by
  have h := euler_multigraph_bound C.numBranch
    (fun b => (Sum.inl (C.branchComp b) : Fin C.numComp ⊕ Fin C.numSing))
    (fun b => Sum.inr (C.branchSing b))
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← curve_underlying_eq_edgeGraph] at h
  exact h

private lemma curve_ePQ_zero (C : CompactCurveData) :
    ePQ C.ePoly 0 0 = (C.numComp : ℤ) - (C.numBranch : ℤ) + (C.numSing : ℤ) := by
  unfold CompactCurveData.ePoly
  rw [ePQ_add, ePQ_sub, ePQ_sum, ePQ_natCast, ePQ_natCast]
  simp only [and_self, ite_true]
  have hterm : ∀ i : Fin C.numComp,
      ePQ (1 - (C.genus i : ℤ) • uVar - (C.genus i : ℤ) • vVar + qVar) 0 0 = 1 := by
    intro i
    rw [ePQ_add, ePQ_sub, ePQ_sub, ePQ_one, ePQ_smul, ePQ_uVar, ePQ_smul, ePQ_vVar, ePQ_qVar]
    simp
  simp_rw [hterm]
  simp

private lemma curve_ePQ_high (C : CompactCurveData) {p q : ℕ} (hpq : 1 < p ∨ 1 < q) :
    ePQ C.ePoly p q = 0 := by
  unfold CompactCurveData.ePoly
  rw [ePQ_add, ePQ_sub, ePQ_sum, ePQ_natCast, ePQ_natCast]
  have h00 : ¬ (p = 0 ∧ q = 0) := by omega
  have h10 : ¬ (p = 1 ∧ q = 0) := by omega
  have h01 : ¬ (p = 0 ∧ q = 1) := by omega
  have h11 : ¬ (p = 1 ∧ q = 1) := by omega
  have hterm : ∀ i : Fin C.numComp,
      ePQ (1 - (C.genus i : ℤ) • uVar - (C.genus i : ℤ) • vVar + qVar) p q = 0 := by
    intro i
    rw [ePQ_add, ePQ_sub, ePQ_sub, ePQ_one, ePQ_smul, ePQ_uVar, ePQ_smul, ePQ_vVar, ePQ_qVar]
    simp [h00, h10, h01, h11]
  simp_rw [hterm]
  simp [h00]

private lemma curve_weight_zero (C : CompactCurveData) :
    ePQ C.ePoly 0 0 = (C.numConnectedComponents : ℤ) - (C.cycleRank : ℤ) ∧
    ePQ C.ePoly 0 0 ≤ (C.numConnectedComponents : ℤ) := by
  have heuler := curve_euler_ineq C
  have hcr : (C.cycleRank : ℤ) =
      (C.numBranch : ℤ) + (C.numConnectedComponents : ℤ) -
        ((C.numComp : ℤ) + (C.numSing : ℤ)) := by
    unfold CompactCurveData.cycleRank
    omega
  have hz := curve_ePQ_zero C
  constructor
  · omega
  · omega

private lemma surface_ePQ_zero (S : NormalSurfaceResolution) :
    ePQ S.ePoly 0 0 =
      1 - (S.divPreimage.numConnectedComponents : ℤ) + (S.divPreimage.cycleRank : ℤ) +
        ∑ j : Fin S.numOutSing, ((S.excFiber j).cycleRank : ℤ) := by
  unfold NormalSurfaceResolution.ePoly
  rw [ePQ_add, ePQ_sub, ePQ_sub, ePQ_smoothProjHodge, ePQ_sum, ePQ_natCast]
  simp only [and_self, ite_true, add_zero, pow_zero, one_mul, S.hodge.connected, Nat.cast_one]
  rw [(curve_weight_zero S.divPreimage).1]
  have hexc : ∑ j : Fin S.numOutSing, ePQ (S.excFiber j).ePoly 0 0 =
      (S.numOutSing : ℤ) - ∑ j : Fin S.numOutSing, ((S.excFiber j).cycleRank : ℤ) := by
    have hterm : ∀ j : Fin S.numOutSing,
        ePQ (S.excFiber j).ePoly 0 0 = 1 - ((S.excFiber j).cycleRank : ℤ) := by
      intro j
      rw [(curve_weight_zero (S.excFiber j)).1, S.excFiber_connected j, Nat.cast_one]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hexc]
  ring

private lemma surface_ePQ_21 (S : NormalSurfaceResolution) :
    ePQ S.ePoly 2 1 = -(S.hodge.h 2 1 : ℤ) := by
  unfold NormalSurfaceResolution.ePoly
  rw [ePQ_add, ePQ_sub, ePQ_sub, ePQ_smoothProjHodge, ePQ_sum, ePQ_natCast]
  have hd : ePQ S.divPreimage.ePoly 2 1 = 0 := curve_ePQ_high S.divPreimage (Or.inl (by omega))
  have he : ∑ j : Fin S.numOutSing, ePQ (S.excFiber j).ePoly 2 1 = 0 :=
    Finset.sum_eq_zero (fun j _ => curve_ePQ_high (S.excFiber j) (Or.inl (by omega)))
  rw [hd, he]
  simp

private lemma surface_ePQ_22 (S : NormalSurfaceResolution) :
    ePQ S.ePoly 2 2 = 1 := by
  unfold NormalSurfaceResolution.ePoly
  rw [ePQ_add, ePQ_sub, ePQ_sub, ePQ_smoothProjHodge, ePQ_sum, ePQ_natCast]
  have hd : ePQ S.divPreimage.ePoly 2 2 = 0 := curve_ePQ_high S.divPreimage (Or.inl (by omega))
  have he : ∑ j : Fin S.numOutSing, ePQ (S.excFiber j).ePoly 2 2 = 0 :=
    Finset.sum_eq_zero (fun j _ => curve_ePQ_high (S.excFiber j) (Or.inl (by omega)))
  have h22 : S.hodge.h 2 2 = 1 := by
    have := S.hodge.duality 2 2 le_rfl le_rfl
    simpa [S.hodge.connected] using this
  rw [hd, he, h22]
  norm_num

private lemma surface_bounds (S : NormalSurfaceResolution) :
    -1 ≤ ePQ S.ePoly 0 0 ∧
    0 ≤ ePQ S.ePoly 0 0 - ePQ S.ePoly 2 1 ∧
    (S.divPreimage.cycleRank + ∑ j : Fin S.numOutSing, (S.excFiber j).cycleRank ≤ 1 →
      ePQ S.ePoly 0 0 ≤ 2 ∧
      (1 ≤ S.divPreimage.numConnectedComponents → ePQ S.ePoly 0 0 ≤ 1)) := by
  have h00 := surface_ePQ_zero S
  have h21 := surface_ePQ_21 S
  have hsum_nn : (0 : ℤ) ≤ ∑ j : Fin S.numOutSing, ((S.excFiber j).cycleRank : ℤ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hc2 : (S.divPreimage.numConnectedComponents : ℤ) ≤ 2 := by
    exact_mod_cast S.div_connected_le_two
  have hcq : (S.divPreimage.numConnectedComponents : ℤ) ≤ 1 + (S.hodge.h 2 1 : ℤ) := by
    exact_mod_cast S.div_connected_le_one_add_q
  have hcr_nn : (0 : ℤ) ≤ (S.divPreimage.cycleRank : ℤ) := Nat.cast_nonneg _
  refine ⟨by linarith, by linarith, ?_⟩
  intro hcr1
  have hcr1z :
      (S.divPreimage.cycleRank : ℤ) + ∑ j : Fin S.numOutSing, ((S.excFiber j).cycleRank : ℤ) ≤ 1 := by
    exact_mod_cast hcr1
  have hc_nn : (0 : ℤ) ≤ (S.divPreimage.numConnectedComponents : ℤ) := Nat.cast_nonneg _
  refine ⟨by linarith, ?_⟩
  intro hc1
  have hc1z : (1 : ℤ) ≤ (S.divPreimage.numConnectedComponents : ℤ) := by exact_mod_cast hc1
  linarith

private def p1TimesEllipticHodge : SmoothProjHodge 2 where
  h p q :=
    if (p = 0 ∧ q = 0) ∨ (p = 2 ∧ q = 2) ∨
       (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨
       (p = 2 ∧ q = 1) ∨ (p = 1 ∧ q = 2) then 1
    else if p = 1 ∧ q = 1 then 2
    else 0
  vanish p q h := by
    split_ifs <;> omega
  symm p q := by
    split_ifs <;> omega
  duality p q hp hq := by
    split_ifs <;> omega
  connected := by simp

private def twoEllipticCurves : CompactCurveData where
  numComp := 2
  numSing := 0
  numBranch := 0
  genus := fun _ => 1
  branchComp := Fin.elim0
  branchSing := Fin.elim0

private lemma twoEllipticCurves_conn : twoEllipticCurves.numConnectedComponents = 2 := by
  unfold CompactCurveData.numConnectedComponents
  have hbot : twoEllipticCurves.underlyingGraph = ⊥ := by
    ext x y
    constructor
    · rintro ⟨b, _⟩
      exact Fin.elim0 b
    · intro h
      exact False.elim h
  rw [hbot]
  classical
  change Nat.card (⊥ : SimpleGraph (Fin 2 ⊕ Fin 0)).ConnectedComponent = 2
  rw [Nat.card_eq_fintype_card,
    ← Fintype.card_congr (botConnectedComponentEquiv (Fin 2 ⊕ Fin 0)),
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

private def gmTimesEllipticSurf : NormalSurfaceResolution where
  hodge := p1TimesEllipticHodge
  divPreimage := twoEllipticCurves
  numOutSing := 0
  excFiber := Fin.elim0
  excFiber_connected := fun j => Fin.elim0 j
  div_connected_le_two := by rw [twoEllipticCurves_conn]
  div_connected_le_one_add_q := by
    rw [twoEllipticCurves_conn]
    simp [p1TimesEllipticHodge]

private lemma gmTimesElliptic_witness :
    ∃ S : NormalSurfaceResolution,
      S.ePoly = (qVar - 1) * (1 - uVar - vVar + qVar) ∧
      ePQ S.ePoly 0 0 = -1 ∧
      ePQ S.ePoly 0 0 - ePQ S.ePoly 2 1 = 0 := by
  refine ⟨gmTimesEllipticSurf, ?_, ?_, ?_⟩
  · have hH : p1TimesEllipticHodge.ePoly =
        1 - uVar - vVar + (2 : ℤ) • qVar - uVar ^ 2 * vVar - uVar * vVar ^ 2 +
          uVar ^ 2 * vVar ^ 2 := by
      unfold SmoothProjHodge.ePoly p1TimesEllipticHodge
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num [qVar, zsmul_eq_mul]
      ring
    have hD : twoEllipticCurves.ePoly =
        (2 : ℤ) • (1 - uVar - vVar + qVar) := by
      unfold CompactCurveData.ePoly twoEllipticCurves
      simp only [Fin.sum_univ_two, Nat.cast_zero, sub_zero, add_zero, Nat.cast_one, one_smul]
      rw [two_zsmul]
    unfold NormalSurfaceResolution.ePoly gmTimesEllipticSurf
    dsimp only
    rw [hH, hD]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, sub_zero, add_zero,
      zsmul_eq_mul, Int.cast_ofNat]
    unfold qVar
    ring
  · rw [surface_ePQ_zero]
    have hcr : twoEllipticCurves.cycleRank = 0 := by
      unfold CompactCurveData.cycleRank
      rw [twoEllipticCurves_conn]
      rfl
    have hsum0 : ∑ j : Fin gmTimesEllipticSurf.numOutSing,
        ((gmTimesEllipticSurf.excFiber j).cycleRank : ℤ) = 0 :=
      Finset.sum_eq_zero (fun j _ => Fin.elim0 j)
    rw [hsum0]
    simp [gmTimesEllipticSurf, twoEllipticCurves_conn, hcr]
  · rw [surface_ePQ_zero, surface_ePQ_21]
    have hcr : twoEllipticCurves.cycleRank = 0 := by
      unfold CompactCurveData.cycleRank
      rw [twoEllipticCurves_conn]
      rfl
    have hsum0 : ∑ j : Fin gmTimesEllipticSurf.numOutSing,
        ((gmTimesEllipticSurf.excFiber j).cycleRank : ℤ) = 0 :=
      Finset.sum_eq_zero (fun j _ => Fin.elim0 j)
    rw [hsum0]
    simp [gmTimesEllipticSurf, twoEllipticCurves_conn, hcr, p1TimesEllipticHodge]

private lemma realized_dim1_eq {P : Polynomial ℤ} (h : IsRealizedTateLogCY 1 P) :
    P = Polynomial.X - 1 := by
  generalize hd : (1 : ℕ) = d at h
  cases h with
  | torus1 => rfl
  | hirzMinus _ => omega
  | cuspBundleMinus _ _ => omega
  | blowupPlus2 _ => omega
  | blowupPlusHigher _ _ => omega
  | @prod d₁ d₂ P₁ P₂ h₁ h₂ =>
    have hd1 := (realized_monic_deg h₁).1
    have hd2 := (realized_monic_deg h₂).1
    omega

private lemma realized_dim2_bounds {P : Polynomial ℤ} (h : IsRealizedTateLogCY 2 P) :
    ePQ (tatePoly P) 2 2 = 1 ∧ 0 ≤ ePQ (tatePoly P) 0 0 ∧ ePQ (tatePoly P) 0 0 ≤ 1 := by
  generalize hd : (2 : ℕ) = d at h
  cases h with
  | torus1 => omega
  | hirzMinus r =>
    simp only [ePQ_tatePoly, ite_true, Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X]
    norm_num
  | cuspBundleMinus _ _ => omega
  | blowupPlus2 k =>
    simp only [ePQ_tatePoly, ite_true, Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X]
    norm_num
  | blowupPlusHigher _ _ => omega
  | @prod d₁ d₂ P₁ P₂ h₁ h₂ =>
    have hd1 := (realized_monic_deg h₁).1
    have hd2 := (realized_monic_deg h₂).1
    have h1 : d₁ = 1 := by omega
    have h2 : d₂ = 1 := by omega
    subst h1; subst h2
    have hP1 := realized_dim1_eq h₁
    have hP2 := realized_dim1_eq h₂
    subst hP1; subst hP2
    have hsq : (Polynomial.X - 1) * (Polynomial.X - 1 : Polynomial ℤ) =
        Polynomial.X ^ 2 - (2 : ℤ) • Polynomial.X + 1 := by
      simp [zsmul_eq_mul]; ring
    rw [hsq]
    simp only [ePQ_tatePoly, ite_true, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one]
    norm_num

private lemma surface_dichotomy (c₀ c₁ c₂ : ℝ) :
    (∃ B : ℝ,
      (∀ P, IsRealizedTateLogCY 2 P →
        B ≤ c₀ * (ePQ (tatePoly P) 0 0 : ℝ) + c₁ * (ePQ (tatePoly P) 1 1 : ℝ) +
            c₂ * (ePQ (tatePoly P) 2 2 : ℝ)) ∧
      (∀ S : NormalSurfaceResolution,
        S.divPreimage.cycleRank + ∑ j : Fin S.numOutSing, (S.excFiber j).cycleRank ≤ 1 →
        B ≤ c₀ * (ePQ S.ePoly 0 0 : ℝ) + c₁ * (ePQ S.ePoly 1 1 : ℝ) +
            c₂ * (ePQ S.ePoly 2 2 : ℝ))) ↔ c₁ = 0 := by
  constructor
  · rintro ⟨B, hP, _⟩
    let c : ℕ → ℕ → ℝ := fun p q =>
      if p = 0 ∧ q = 0 then c₀
      else if p = 1 ∧ q = 1 then c₁
      else if p = 2 ∧ q = 2 then c₂
      else 0
    have hB' : ∀ P, IsRealizedTateLogCY 2 P →
        B ≤ ∑ p ∈ Finset.range 3, ∑ q ∈ Finset.range 3,
          c p q * (ePQ (tatePoly P) p q : ℝ) := by
      intro P hPP
      rw [doubleSum_tatePoly]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, c, and_self, ite_true]
      norm_num
      have hspec := hP P hPP
      simpa only [ePQ_tatePoly, ite_true] using hspec
    have hc1 := part4.1 2 le_rfl c ⟨B, hB'⟩ 1 le_rfl (by omega)
    simpa [c] using hc1
  · intro hc1
    subst hc1
    refine ⟨c₂ - 2 * |c₀|, ?_, ?_⟩
    · intro P hP
      obtain ⟨h22, h00l, h00u⟩ := realized_dim2_bounds hP
      rw [h22, Int.cast_one, mul_one, zero_mul, add_zero]
      have h00l' : (0 : ℝ) ≤ (ePQ (tatePoly P) 0 0 : ℝ) := by exact_mod_cast h00l
      have h00u' : (ePQ (tatePoly P) 0 0 : ℝ) ≤ 1 := by exact_mod_cast h00u
      have habs : -2 * |c₀| ≤ c₀ * (ePQ (tatePoly P) 0 0 : ℝ) := by
        have h1 : |c₀ * (ePQ (tatePoly P) 0 0 : ℝ)| ≤ 2 * |c₀| := by
          rw [abs_mul]
          have h2 : |(ePQ (tatePoly P) 0 0 : ℝ)| ≤ 2 := by
            rw [abs_le]; constructor <;> linarith
          nlinarith [abs_nonneg c₀]
        linarith [(abs_le.mp h1).1]
      linarith
    · intro S hcr
      have h22 := surface_ePQ_22 S
      have hbd := surface_bounds S
      have h00l : (-1 : ℝ) ≤ (ePQ S.ePoly 0 0 : ℝ) := by exact_mod_cast hbd.1
      have h00u : (ePQ S.ePoly 0 0 : ℝ) ≤ 2 := by exact_mod_cast (hbd.2.2 hcr).1
      rw [h22, Int.cast_one, mul_one, zero_mul, add_zero]
      have habs : -2 * |c₀| ≤ c₀ * (ePQ S.ePoly 0 0 : ℝ) := by
        have h1 : |c₀ * (ePQ S.ePoly 0 0 : ℝ)| ≤ 2 * |c₀| := by
          rw [abs_mul]
          have h2 : |(ePQ S.ePoly 0 0 : ℝ)| ≤ 2 := by
            rw [abs_le]; constructor <;> linarith
          nlinarith [abs_nonneg c₀]
        linarith [(abs_le.mp h1).1]
      linarith

private lemma part5 :
    (∀ C : CompactCurveData,
      ePQ C.ePoly 0 0 = (C.numConnectedComponents : ℤ) - (C.cycleRank : ℤ) ∧
      ePQ C.ePoly 0 0 ≤ (C.numConnectedComponents : ℤ)) ∧
    (∀ S : NormalSurfaceResolution,
      -1 ≤ ePQ S.ePoly 0 0 ∧
      0 ≤ ePQ S.ePoly 0 0 - ePQ S.ePoly 2 1 ∧
      (S.divPreimage.cycleRank + ∑ j : Fin S.numOutSing, (S.excFiber j).cycleRank ≤ 1 →
        ePQ S.ePoly 0 0 ≤ 2 ∧
        (1 ≤ S.divPreimage.numConnectedComponents → ePQ S.ePoly 0 0 ≤ 1))) ∧
    (∃ S : NormalSurfaceResolution,
      S.ePoly = (qVar - 1) * (1 - uVar - vVar + qVar) ∧
      ePQ S.ePoly 0 0 = -1 ∧
      ePQ S.ePoly 0 0 - ePQ S.ePoly 2 1 = 0) ∧
    (∀ (c₀ c₁ c₂ : ℝ),
      (∃ B : ℝ,
        (∀ P, IsRealizedTateLogCY 2 P →
          B ≤ c₀ * (ePQ (tatePoly P) 0 0 : ℝ) + c₁ * (ePQ (tatePoly P) 1 1 : ℝ) +
              c₂ * (ePQ (tatePoly P) 2 2 : ℝ)) ∧
        (∀ S : NormalSurfaceResolution,
          S.divPreimage.cycleRank + ∑ j : Fin S.numOutSing, (S.excFiber j).cycleRank ≤ 1 →
          B ≤ c₀ * (ePQ S.ePoly 0 0 : ℝ) + c₁ * (ePQ S.ePoly 1 1 : ℝ) +
              c₂ * (ePQ S.ePoly 2 2 : ℝ))) ↔ c₁ = 0) :=
  ⟨curve_weight_zero, surface_bounds, gmTimesElliptic_witness, surface_dichotomy⟩

end Mo17146Proof

theorem OMA.solution : type_of% @OMA.S_mo_17146.main :=
  ⟨Mo17146Proof.part1, Mo17146Proof.part2, Mo17146Proof.part3,
   Mo17146Proof.part4, Mo17146Proof.part5⟩
