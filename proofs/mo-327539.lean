import OMAStatements.S_mo_327539

namespace MO327539Proof

open OMA.S_mo_327539

/-! ### Section 1: Combinatorics, Monomial Count, and Arithmetic Genus Inequality -/

private lemma choose_add_two_mul_two (n : ℕ) :
    Nat.choose (n + 2) 2 * 2 = (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h : Nat.choose (k + 3) 2 = Nat.choose (k + 2) 1 + Nat.choose (k + 2) 2 := by
      rw [Nat.choose_succ_succ, add_comm]
    rw [h, Nat.choose_one_right, add_mul, ih]
    ring

private lemma choose_add_three_mul_six (m : ℕ) :
    Nat.choose (m + 3) 3 * 6 = (m + 3) * (m + 2) * (m + 1) := by
  induction m with
  | zero => decide
  | succ k ih =>
    have h : Nat.choose (k + 4) 3 = Nat.choose (k + 3) 2 + Nat.choose (k + 3) 3 := by
      rw [Nat.choose_succ_succ, add_comm]
    have h2 := choose_add_two_mul_two (k + 1)
    rw [h, add_mul, ih]
    linarith

private lemma two_dvd_genus_num (d m : ℕ) (hdm : 4 ≤ d + m) :
    2 ∣ d * m * (d + m - 4) := by
  rcases Nat.even_or_odd d with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨a * m * (a + a + m - 4), by ring⟩
  · rcases Nat.even_or_odd m with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨(2 * a + 1) * b * (2 * a + 1 + (b + b) - 4), by ring⟩
    · have hsub : 2 * a + 1 + (2 * b + 1) - 4 = 2 * (a + b - 1) := by omega
      rw [hsub]
      exact ⟨(2 * a + 1) * (2 * b + 1) * (a + b - 1), by ring⟩

private lemma choose_sub_one_lt_genus (d m : ℕ) (hd : 5 ≤ d) (hm1 : 3 ≤ m) (hm2 : m ≤ d - 1) :
    Nat.choose (m + 3) 3 - 1 < completeIntersectionGenus d m := by
  unfold completeIntersectionGenus
  have hdm : 4 ≤ d + m := by omega
  have h2 : 2 ∣ d * m * (d + m - 4) := two_dvd_genus_num d m hdm
  have hdiv : d * m * (d + m - 4) / 2 * 2 = d * m * (d + m - 4) := Nat.div_mul_cancel h2
  have h6 : Nat.choose (m + 3) 3 * 6 = (m + 3) * (m + 2) * (m + 1) :=
    choose_add_three_mul_six m
  have hpos : 1 ≤ Nat.choose (m + 3) 3 := by
    have hge6 : 6 ≤ Nat.choose (m + 3) 3 * 6 := by
      rw [h6]
      calc
        6 = 3 * 2 * 1 := by norm_num
        _ ≤ (m + 3) * (m + 2) * (m + 1) := by gcongr <;> omega
    omega
  have hmul : (Nat.choose (m + 3) 3 - 1) * 6 < (1 + d * m * (d + m - 4) / 2) * 6 := by
    have hleft : (Nat.choose (m + 3) 3 - 1) * 6 + 6 = (m + 3) * (m + 2) * (m + 1) := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by omega), h6]
    have hright : (1 + d * m * (d + m - 4) / 2) * 6 = 6 + 3 * (d * m * (d + m - 4)) := by
      omega
    rw [hright]
    by_cases hm3 : m = 3
    · subst hm3
      have hsub : d + 3 - 4 = d - 1 := by omega
      rw [hsub]
      have hd1 : 4 ≤ d - 1 := by omega
      nlinarith
    · have hm4 : 4 ≤ m := by omega
      have hdm1 : m + 1 ≤ d := by omega
      have hsub : 2 * m - 3 ≤ d + m - 4 := by omega
      have hge1 : (m + 1) * m * (2 * m - 3) ≤ d * m * (d + m - 4) := by
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_right m hdm1
        · exact hsub
      have hge2 : (m + 3) * (m + 2) * (m + 1) < 12 + 3 * ((m + 1) * m * (2 * m - 3)) := by
        zify [show 3 ≤ 2 * m by omega]
        nlinarith
      omega
  omega

private lemma sum_range_sub (n : ℕ) :
    ∑ b ∈ Finset.range (n + 1), (n + 1 - b) = Nat.choose (n + 2) 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [ih]
    symm
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.choose_succ_succ,
        Nat.choose_one_right, add_comm]

private lemma sum_sum_range_sub (m : ℕ) :
    ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1 - a), (m + 1 - a - b) =
      Nat.choose (m + 3) 3 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [ih, sum_range_sub (k + 1)]
    symm
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.choose_succ_succ, add_comm]

private lemma finsupp_fin4_degree (α : Fin 4 →₀ ℕ) :
    α.degree = α 0 + α 1 + α 2 + α 3 := by
  rw [Finsupp.degree_apply]
  have h : ∑ i ∈ α.support, α i = ∑ i : Fin 4, α i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
  rw [h, Fin.sum_univ_four]

private noncomputable def degreeMonomialsEquiv (m : ℕ) :
    degreeMonomials m ≃
      Σ a : Finset.range (m + 1),
        Σ b : Finset.range (m + 1 - a.1),
          Finset.range (m + 1 - a.1 - b.1) where
  toFun α :=
    have hdeg : α.1 0 + α.1 1 + α.1 2 + α.1 3 = m := by
      rw [← finsupp_fin4_degree α.1, α.2]
    ⟨⟨α.1 0, Finset.mem_range.mpr (by omega)⟩,
     ⟨α.1 1, Finset.mem_range.mpr (by dsimp; omega)⟩,
     ⟨α.1 2, Finset.mem_range.mpr (by dsimp; omega)⟩⟩
  invFun t :=
    let a := t.1.1
    let b := t.2.1.1
    let c := t.2.2.1
    have ha : a < m + 1 := Finset.mem_range.mp t.1.2
    have hb : b < m + 1 - a := Finset.mem_range.mp t.2.1.2
    have hc : c < m + 1 - a - b := Finset.mem_range.mp t.2.2.2
    ⟨Finsupp.equivFunOnFinite.symm ![a, b, c, m - a - b - c], by
      rw [finsupp_fin4_degree]
      change a + b + c + (m - a - b - c) = m
      omega⟩
  left_inv α := by
    have hdeg : α.1 0 + α.1 1 + α.1 2 + α.1 3 = m := by
      rw [← finsupp_fin4_degree α.1, α.2]
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change m - α.1 0 - α.1 1 - α.1 2 = α.1 3
      omega
  right_inv t := by
    rcases t with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    rfl

private lemma exists_fintype_degreeMonomials (m : ℕ) :
    ∃ _ : Fintype (degreeMonomials m), Fintype.card (degreeMonomials m) = Nat.choose (m + 3) 3 := by
  let _ : Fintype (degreeMonomials m) := Fintype.ofEquiv _ (degreeMonomialsEquiv m).symm
  refine ⟨inferInstance, ?_⟩
  rw [Fintype.card_congr (degreeMonomialsEquiv m)]
  simp only [Fintype.card_sigma, Fintype.card_coe, Finset.card_range, Finset.sum_coe_sort]
  rw [Finset.sum_coe_sort (Finset.range (m + 1))
    (fun a => ∑ b ∈ Finset.range (m + 1 - a), (m + 1 - a - b))]
  exact sum_sum_range_sub m

private lemma finite_degreeMonomials (m : ℕ) : Finite (degreeMonomials m) := by
  obtain ⟨_, _⟩ := exists_fintype_degreeMonomials m
  infer_instance

/-! ### Section 2: Uncountable Transcendence Basis of C / Q -/

private lemma infinite_transcendenceBasis_complex {t : Set ℂ}
    (ht : IsTranscendenceBasis ℚ ((↑) : t → ℂ)) : Infinite t := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  by_cases hne : Nonempty t
  · have hcard := ht.lift_cardinalMk_eq_max_lift
    simp only [Cardinal.lift_id, Cardinal.mk_complex] at hcard
    have hq : Cardinal.mk ℚ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    have ht_le : Cardinal.mk t ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    have hle : Cardinal.continuum ≤ Cardinal.aleph0 := by
      rw [hcard]
      exact sup_le (sup_le hq ht_le) le_rfl
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  · rw [not_nonempty_iff] at hne
    have : IsEmpty t := hne
    have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range ((↑) : t → ℂ))) ℂ :=
      ht.isAlgebraic
    have hrange : Set.range ((↑) : t → ℂ) = ∅ := Set.range_eq_empty _
    rw [hrange, Algebra.adjoin_empty] at halg
    have hbot : Cardinal.mk (⊥ : Subalgebra ℚ ℂ) ≤ Cardinal.aleph0 := by
      have hsurj : Function.Surjective (algebraMap ℚ (⊥ : Subalgebra ℚ ℂ)) := by
        intro ⟨x, hx⟩
        rw [Algebra.mem_bot] at hx
        rcases hx with ⟨r, rfl⟩
        exact ⟨r, rfl⟩
      exact (Cardinal.mk_le_of_surjective hsurj).trans Cardinal.mk_le_aleph0
    have hle : Cardinal.mk ℂ ≤ Cardinal.aleph0 := by
      have h1 := Algebra.IsAlgebraic.cardinalMk_le_max (⊥ : Subalgebra ℚ ℂ) ℂ
      exact h1.trans (sup_le hbot le_rfl)
    rw [Cardinal.mk_complex] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

private lemma exists_algebraicIndependent_complex (ι : Type*) [Finite ι] :
    ∃ c : ι → ℂ, AlgebraicIndependent ℚ c := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have : Infinite t := infinite_transcendenceBasis_complex ht
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let emb : ℕ ↪ t := Infinite.natEmbedding t
  let f : ι → t := fun i => emb (e i).1
  have hf : Function.Injective f := by
    intro i j hij
    exact e.injective (Fin.ext (emb.injective hij))
  exact ⟨fun i => (f i).1, ht.1.comp f hf⟩

/-! ### Section 3: Extension of Q-Derivations on C from Algebraically Independent Families -/

private noncomputable def polyDer {t : Set ℂ} (w : t → ℂ) (p : MvPolynomial t ℚ) : ℂ :=
  ∑ x ∈ p.vars, MvPolynomial.aeval ((↑) : t → ℂ) (MvPolynomial.pderiv x p) * w x

private lemma polyDer_eq_sum_of_subset {t : Set ℂ} (w : t → ℂ) (p : MvPolynomial t ℚ)
    (s : Finset t) (hs : p.vars ⊆ s) :
    polyDer w p = ∑ x ∈ s, MvPolynomial.aeval ((↑) : t → ℂ) (MvPolynomial.pderiv x p) * w x := by
  unfold polyDer
  refine Finset.sum_subset hs ?_
  intro x _ hx
  rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hx, map_zero, zero_mul]

private lemma polyDer_add {t : Set ℂ} (w : t → ℂ) (p q : MvPolynomial t ℚ) :
    polyDer w (p + q) = polyDer w p + polyDer w q := by
  classical
  let s := p.vars ∪ q.vars
  have hpq : (p + q).vars ⊆ s := MvPolynomial.vars_add_subset p q
  rw [polyDer_eq_sum_of_subset w (p + q) s hpq,
      polyDer_eq_sum_of_subset w p s Finset.subset_union_left,
      polyDer_eq_sum_of_subset w q s Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [map_add, add_mul]

private lemma polyDer_C {t : Set ℂ} (w : t → ℂ) (r : ℚ) :
    polyDer w (MvPolynomial.C r) = 0 := by
  simp [polyDer]

private lemma polyDer_mul {t : Set ℂ} (w : t → ℂ) (p q : MvPolynomial t ℚ) :
    polyDer w (p * q) =
      MvPolynomial.aeval ((↑) : t → ℂ) p * polyDer w q +
        MvPolynomial.aeval ((↑) : t → ℂ) q * polyDer w p := by
  classical
  let s := p.vars ∪ q.vars
  have hpq : (p * q).vars ⊆ s := MvPolynomial.vars_mul p q
  rw [polyDer_eq_sum_of_subset w (p * q) s hpq,
      polyDer_eq_sum_of_subset w p s Finset.subset_union_left,
      polyDer_eq_sum_of_subset w q s Finset.subset_union_right,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [MvPolynomial.pderiv_mul, map_add, map_mul]
  ring

private lemma polyDer_one {t : Set ℂ} (w : t → ℂ) : polyDer w 1 = 0 := by
  simp [polyDer]

private lemma polyDer_X {t : Set ℂ} (w : t → ℂ) (x : t) :
    polyDer w (MvPolynomial.X x) = w x := by
  simp [polyDer, MvPolynomial.vars_X]

private lemma aeval_ne_zero_of_mem_nzd {t : Set ℂ}
    (ht : AlgebraicIndependent ℚ ((↑) : t → ℂ))
    (b : nonZeroDivisors (MvPolynomial t ℚ)) :
    MvPolynomial.aeval ((↑) : t → ℂ) b.1 ≠ 0 := by
  have hinj : Function.Injective (MvPolynomial.aeval ((↑) : t → ℂ) : MvPolynomial t ℚ →ₐ[ℚ] ℂ) :=
    algebraicIndependent_iff_injective_aeval.mp ht
  intro hb
  exact nonZeroDivisors.ne_zero b.2 (hinj (hb.trans (map_zero _).symm))

private noncomputable def fracDerAux {t : Set ℂ}
    (ht : AlgebraicIndependent ℚ ((↑) : t → ℂ)) (w : t → ℂ)
    (q : FractionRing (MvPolynomial t ℚ)) : ℂ :=
  let φ : MvPolynomial t ℚ →ₐ[ℚ] ℂ := MvPolynomial.aeval ((↑) : t → ℂ)
  Localization.liftOn q
    (fun a b => (polyDer w a * φ b.1 - φ a * polyDer w b.1) / (φ b.1) ^ 2)
    (by
      intro a₁ a₂ b₁ b₂ h
      rw [Localization.r_iff_exists] at h
      rcases h with ⟨c, hc⟩
      have hc0 : c.1 ≠ 0 := nonZeroDivisors.ne_zero c.2
      have heq : a₁ * b₂.1 = a₂ * b₁.1 := mul_left_cancel₀ hc0 (by
        linear_combination hc)
      have hφ_eq : φ a₁ * φ b₂.1 = φ a₂ * φ b₁.1 := by
        simpa only [map_mul] using congrArg φ heq
      have hd_eq : φ a₁ * polyDer w b₂.1 + φ b₂.1 * polyDer w a₁ =
          φ a₂ * polyDer w b₁.1 + φ b₁.1 * polyDer w a₂ := by
        simpa only [polyDer_mul] using congrArg (polyDer w) heq
      have hb₁ : φ b₁.1 ≠ 0 := aeval_ne_zero_of_mem_nzd ht b₁
      have hb₂ : φ b₂.1 ≠ 0 := aeval_ne_zero_of_mem_nzd ht b₂
      field_simp [hb₁, hb₂]
      linear_combination
        φ b₁.1 * φ b₂.1 * hd_eq + (-φ b₁.1 * polyDer w b₂.1 - φ b₂.1 * polyDer w b₁.1) * hφ_eq)

private lemma fracDerAux_mk {t : Set ℂ}
    (ht : AlgebraicIndependent ℚ ((↑) : t → ℂ)) (w : t → ℂ)
    (a : MvPolynomial t ℚ) (b : nonZeroDivisors (MvPolynomial t ℚ)) :
    fracDerAux ht w (Localization.mk a b) =
      (polyDer w a * MvPolynomial.aeval ((↑) : t → ℂ) b.1 -
        MvPolynomial.aeval ((↑) : t → ℂ) a * polyDer w b.1) /
        (MvPolynomial.aeval ((↑) : t → ℂ) b.1) ^ 2 := by
  unfold fracDerAux
  rw [Localization.liftOn_mk]

private lemma lift_mk_eq {t : Set ℂ}
    (ht : AlgebraicIndependent ℚ ((↑) : t → ℂ))
    (a : MvPolynomial t ℚ) (b : nonZeroDivisors (MvPolynomial t ℚ)) :
    (ht.aevalEquivField (Localization.mk a b) : ℂ) =
      MvPolynomial.aeval ((↑) : t → ℂ) a / MvPolynomial.aeval ((↑) : t → ℂ) b.1 := by
  have hb : MvPolynomial.aeval ((↑) : t → ℂ) b.1 ≠ 0 := aeval_ne_zero_of_mem_nzd ht b
  rw [eq_div_iff hb]
  have h1 : Localization.mk a b * algebraMap (MvPolynomial t ℚ) _ b.1 =
      algebraMap (MvPolynomial t ℚ) _ a := by
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, mul_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [mul_comm]⟩
  have h2 := congrArg (fun z => (ht.aevalEquivField z : ℂ)) h1
  simp only [map_mul, IntermediateField.coe_mul,
    AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe] at h2
  exact h2

private lemma fracDerAux_mul {t : Set ℂ}
    (ht : AlgebraicIndependent ℚ ((↑) : t → ℂ)) (w : t → ℂ)
    (q₁ q₂ : FractionRing (MvPolynomial t ℚ)) :
    fracDerAux ht w (q₁ * q₂) =
      (ht.aevalEquivField q₁ : ℂ) * fracDerAux ht w q₂ +
        (ht.aevalEquivField q₂ : ℂ) * fracDerAux ht w q₁ := by
  induction q₁ using Localization.induction_on with
  | H p₁ =>
    induction q₂ using Localization.induction_on with
    | H p₂ =>
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      rw [Localization.mk_mul, fracDerAux_mk, fracDerAux_mk, fracDerAux_mk,
          lift_mk_eq, lift_mk_eq]
      have hb₁ := aeval_ne_zero_of_mem_nzd ht b₁
      have hb₂ := aeval_ne_zero_of_mem_nzd ht b₂
      simp only [Submonoid.coe_mul, map_mul, polyDer_mul]
      field_simp [hb₁, hb₂]
      ring

private lemma fracDerAux_add {t : Set ℂ}
    (ht : AlgebraicIndependent ℚ ((↑) : t → ℂ)) (w : t → ℂ)
    (q₁ q₂ : FractionRing (MvPolynomial t ℚ)) :
    fracDerAux ht w (q₁ + q₂) = fracDerAux ht w q₁ + fracDerAux ht w q₂ := by
  induction q₁ using Localization.induction_on with
  | H p₁ =>
    induction q₂ using Localization.induction_on with
    | H p₂ =>
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      rw [Localization.add_mk, fracDerAux_mk, fracDerAux_mk, fracDerAux_mk]
      have hb₁ := aeval_ne_zero_of_mem_nzd ht b₁
      have hb₂ := aeval_ne_zero_of_mem_nzd ht b₂
      simp only [Submonoid.coe_mul, map_mul, map_add, polyDer_add, polyDer_mul]
      field_simp [hb₁, hb₂]
      ring

private def algEquivToRingEquiv {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    {instA : Algebra R A} {instB : Algebra R B}
    (e : @AlgEquiv R A B _ _ _ instA instB) : A ≃+* B :=
  let _ := instA
  let _ := instB
  e.toRingEquiv

private noncomputable def aevalRingEquiv {t : Set ℂ}
    (ht : AlgebraicIndependent ℚ ((↑) : t → ℂ)) :
    FractionRing (MvPolynomial t ℚ) ≃+*
      IntermediateField.adjoin ℚ (Set.range ((↑) : t → ℂ)) :=
  algEquivToRingEquiv ht.aevalEquivField

private noncomputable def fracDerivation {t : Set ℂ}
    (ht : AlgebraicIndependent ℚ ((↑) : t → ℂ)) (w : t → ℂ) :
    Derivation ℚ (IntermediateField.adjoin ℚ (Set.range ((↑) : t → ℂ))) ℂ :=
  let e := aevalRingEquiv ht
  { toFun := fun z => fracDerAux ht w (e.symm z)
    map_add' := fun z₁ z₂ => by
      rw [e.symm.map_add, fracDerAux_add]
    map_smul' := fun r z => by
      have hrat : e.symm (algebraMap ℚ _ r) = Localization.mk (MvPolynomial.C r) 1 := by
        apply e.injective
        rw [e.apply_symm_apply]
        apply Subtype.ext
        change (algebraMap ℚ ℂ r : ℂ) = (ht.aevalEquivField (Localization.mk (MvPolynomial.C r) 1) : ℂ)
        rw [Localization.mk_one_eq_algebraMap,
            AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe]
        simp
      rw [Algebra.smul_def, e.symm.map_mul, fracDerAux_mul]
      have he1 : (ht.aevalEquivField (e.symm (algebraMap ℚ _ r)) : ℂ) = algebraMap ℚ ℂ r := by
        have h := e.apply_symm_apply (algebraMap ℚ _ r)
        exact congrArg Subtype.val h
      rw [he1, hrat, fracDerAux_mk]
      simp [polyDer_C, polyDer_one, Algebra.smul_def]
    map_one_eq_zero' := by
      change fracDerAux ht w (e.symm 1) = 0
      rw [e.symm.map_one]
      have h1 : (1 : FractionRing (MvPolynomial t ℚ)) = Localization.mk 1 1 :=
        ((Localization.mk_one_eq_algebraMap (1 : MvPolynomial t ℚ)).trans (map_one _)).symm
      rw [h1, fracDerAux_mk]
      simp [polyDer_one]
    leibniz' := fun z₁ z₂ => by
      change fracDerAux ht w (e.symm (z₁ * z₂)) =
        (z₁ : ℂ) * fracDerAux ht w (e.symm z₂) + (z₂ : ℂ) * fracDerAux ht w (e.symm z₁)
      rw [e.symm.map_mul, fracDerAux_mul]
      have hz₁ : (ht.aevalEquivField (e.symm z₁) : ℂ) = (z₁ : ℂ) :=
        congrArg Subtype.val (e.apply_symm_apply z₁)
      have hz₂ : (ht.aevalEquivField (e.symm z₂) : ℂ) = (z₂ : ℂ) :=
        congrArg Subtype.val (e.apply_symm_apply z₂)
      rw [hz₁, hz₂] }

private lemma fracDerivation_apply_gen {t : Set ℂ}
    (ht : AlgebraicIndependent ℚ ((↑) : t → ℂ)) (w : t → ℂ) (x : t) :
    fracDerivation ht w
      ⟨x.1, IntermediateField.subset_adjoin ℚ (Set.range ((↑) : t → ℂ)) ⟨x, rfl⟩⟩ = w x := by
  let e := aevalRingEquiv ht
  have heq : e (Localization.mk (MvPolynomial.X x) 1) =
      ⟨x.1, IntermediateField.subset_adjoin ℚ (Set.range ((↑) : t → ℂ)) ⟨x, rfl⟩⟩ := by
    apply Subtype.ext
    change (ht.aevalEquivField (Localization.mk (MvPolynomial.X x) 1) : ℂ) = x.1
    rw [Localization.mk_one_eq_algebraMap,
        AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe]
    simp
  change fracDerAux ht w (e.symm _) = w x
  rw [← heq, e.symm_apply_apply, fracDerAux_mk]
  simp [polyDer_X, polyDer_one]

private structure ExtDer where
  L : IntermediateField ℚ ℂ
  D : Derivation ℚ L ℂ

private instance : Preorder ExtDer where
  le p q := ∃ h : p.L ≤ q.L, ∀ x : p.L, q.D ⟨x.1, h x.2⟩ = p.D x
  le_refl p := ⟨le_rfl, fun _ => rfl⟩
  le_trans p q r := fun ⟨h1, hd1⟩ ⟨h2, hd2⟩ =>
    ⟨h1.trans h2, fun x => (hd2 ⟨x.1, h1 x.2⟩).trans (hd1 x)⟩

private lemma chain_upper_bound {c : Set ExtDer} (hc : IsChain (· ≤ ·) c)
    {y : ExtDer} (hy : y ∈ c) : ∃ ub : ExtDer, ∀ z ∈ c, z ≤ ub := by
  let Lsup : IntermediateField ℚ ℂ :=
    { carrier := ⋃ p ∈ c, (p.L : Set ℂ)
      zero_mem' := Set.mem_biUnion hy y.L.zero_mem
      one_mem' := Set.mem_biUnion hy y.L.one_mem
      algebraMap_mem' := fun r => Set.mem_biUnion hy (y.L.algebraMap_mem r)
      add_mem' := by
        rintro a b ⟨_, ⟨p, rfl⟩, ⟨_, ⟨hp, rfl⟩, ha⟩⟩ ⟨_, ⟨q, rfl⟩, ⟨_, ⟨hq, rfl⟩, hb⟩⟩
        rcases hc.total hp hq with ⟨hle, _⟩ | ⟨hle, _⟩
        · exact Set.mem_biUnion hq (q.L.add_mem (hle ha) hb)
        · exact Set.mem_biUnion hp (p.L.add_mem ha (hle hb))
      mul_mem' := by
        rintro a b ⟨_, ⟨p, rfl⟩, ⟨_, ⟨hp, rfl⟩, ha⟩⟩ ⟨_, ⟨q, rfl⟩, ⟨_, ⟨hq, rfl⟩, hb⟩⟩
        rcases hc.total hp hq with ⟨hle, _⟩ | ⟨hle, _⟩
        · exact Set.mem_biUnion hq (q.L.mul_mem (hle ha) hb)
        · exact Set.mem_biUnion hp (p.L.mul_mem ha (hle hb))
      inv_mem' := by
        rintro a ⟨_, ⟨p, rfl⟩, ⟨_, ⟨hp, rfl⟩, ha⟩⟩
        exact Set.mem_biUnion hp (p.L.inv_mem ha) }
  have hmem : ∀ x : Lsup, ∃ p ∈ c, x.1 ∈ p.L := by
    intro x
    have hx : x.1 ∈ ⋃ p ∈ c, (p.L : Set ℂ) := x.2
    rcases Set.mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩
    exact ⟨p, hp, hxp⟩
  let Dfun : Lsup → ℂ := fun x =>
    let p := (hmem x).choose
    p.D ⟨x.1, (hmem x).choose_spec.2⟩
  have hDfun_eq : ∀ (p : ExtDer) (hp : p ∈ c) (x : ℂ) (hx : x ∈ p.L),
      Dfun ⟨x, Set.mem_biUnion hp hx⟩ = p.D ⟨x, hx⟩ := by
    intro p hp x hx
    dsimp only [Dfun]
    set p' := (hmem ⟨x, Set.mem_biUnion hp hx⟩).choose
    have hp' : p' ∈ c := (hmem ⟨x, Set.mem_biUnion hp hx⟩).choose_spec.1
    have hx' : x ∈ p'.L := (hmem ⟨x, Set.mem_biUnion hp hx⟩).choose_spec.2
    rcases hc.total hp hp' with ⟨hle, hd⟩ | ⟨hle, hd⟩
    · exact hd ⟨x, hx⟩
    · exact (hd ⟨x, hx'⟩).symm
  let Dsup : Derivation ℚ Lsup ℂ :=
    { toFun := Dfun
      map_add' := fun a b => by
        obtain ⟨p, hp, ha⟩ := hmem a
        obtain ⟨q, hq, hb⟩ := hmem b
        rcases hc.total hp hq with ⟨hle, _⟩ | ⟨hle, _⟩
        · have hab : a.1 + b.1 ∈ q.L := q.L.add_mem (hle ha) hb
          have h1 : Dfun (a + b) = q.D ⟨a.1 + b.1, hab⟩ := hDfun_eq q hq (a.1 + b.1) hab
          have h2 : Dfun a = q.D ⟨a.1, hle ha⟩ := hDfun_eq q hq a.1 (hle ha)
          have h3 : Dfun b = q.D ⟨b.1, hb⟩ := hDfun_eq q hq b.1 hb
          rw [h1, h2, h3]
          exact q.D.map_add ⟨a.1, hle ha⟩ ⟨b.1, hb⟩
        · have hab : a.1 + b.1 ∈ p.L := p.L.add_mem ha (hle hb)
          have h1 : Dfun (a + b) = p.D ⟨a.1 + b.1, hab⟩ := hDfun_eq p hp (a.1 + b.1) hab
          have h2 : Dfun a = p.D ⟨a.1, ha⟩ := hDfun_eq p hp a.1 ha
          have h3 : Dfun b = p.D ⟨b.1, hle hb⟩ := hDfun_eq p hp b.1 (hle hb)
          rw [h1, h2, h3]
          exact p.D.map_add ⟨a.1, ha⟩ ⟨b.1, hle hb⟩
      map_smul' := fun r a => by
        obtain ⟨p, hp, ha⟩ := hmem a
        have hra : (r • a).1 ∈ p.L := by
          change r • a.1 ∈ p.L
          rw [Algebra.smul_def]
          exact p.L.mul_mem (p.L.algebraMap_mem r) ha
        have h1 : Dfun (r • a) = p.D ⟨(r • a).1, hra⟩ := hDfun_eq p hp (r • a).1 hra
        have h2 : Dfun a = p.D ⟨a.1, ha⟩ := hDfun_eq p hp a.1 ha
        rw [h1, h2]
        exact p.D.map_smul r ⟨a.1, ha⟩
      map_one_eq_zero' := by
        change Dfun 1 = 0
        have h1 : Dfun 1 = y.D 1 := hDfun_eq y hy 1 y.L.one_mem
        rw [h1]
        exact y.D.map_one_eq_zero
      leibniz' := fun a b => by
        obtain ⟨p, hp, ha⟩ := hmem a
        obtain ⟨q, hq, hb⟩ := hmem b
        rcases hc.total hp hq with ⟨hle, _⟩ | ⟨hle, _⟩
        · have hab : a.1 * b.1 ∈ q.L := q.L.mul_mem (hle ha) hb
          have h1 : Dfun (a * b) = q.D ⟨a.1 * b.1, hab⟩ := hDfun_eq q hq (a.1 * b.1) hab
          have h2 : Dfun a = q.D ⟨a.1, hle ha⟩ := hDfun_eq q hq a.1 (hle ha)
          have h3 : Dfun b = q.D ⟨b.1, hb⟩ := hDfun_eq q hq b.1 hb
          change Dfun (a * b) = a.1 * Dfun b + b.1 * Dfun a
          rw [h1, h2, h3]
          exact q.D.leibniz ⟨a.1, hle ha⟩ ⟨b.1, hb⟩
        · have hab : a.1 * b.1 ∈ p.L := p.L.mul_mem ha (hle hb)
          have h1 : Dfun (a * b) = p.D ⟨a.1 * b.1, hab⟩ := hDfun_eq p hp (a.1 * b.1) hab
          have h2 : Dfun a = p.D ⟨a.1, ha⟩ := hDfun_eq p hp a.1 ha
          have h3 : Dfun b = p.D ⟨b.1, hle hb⟩ := hDfun_eq p hp b.1 (hle hb)
          change Dfun (a * b) = a.1 * Dfun b + b.1 * Dfun a
          rw [h1, h2, h3]
          exact p.D.leibniz ⟨a.1, ha⟩ ⟨b.1, hle hb⟩ }
  refine ⟨⟨Lsup, Dsup⟩, fun p hp => ?_⟩
  refine ⟨fun x hx => Set.mem_biUnion hp hx, fun x => ?_⟩
  exact hDfun_eq p hp x.1 x.2

private noncomputable def coeffDerUni (p : ExtDer) (α : ℂ) (q : Polynomial p.L) : ℂ :=
  q.sum fun n a => p.D a * α ^ n

private lemma coeffDerUni_monomial (p : ExtDer) (α : ℂ) (n : ℕ) (a : p.L) :
    coeffDerUni p α (Polynomial.monomial n a) = p.D a * α ^ n := by
  unfold coeffDerUni
  rw [Polynomial.sum_monomial_index]
  simp

private lemma coeffDerUni_add (p : ExtDer) (α : ℂ) (q₁ q₂ : Polynomial p.L) :
    coeffDerUni p α (q₁ + q₂) = coeffDerUni p α q₁ + coeffDerUni p α q₂ := by
  unfold coeffDerUni
  rw [Polynomial.sum_add_index]
  · intro _; simp
  · intro _ _ _; simp [add_mul]

private lemma coeffDerUni_smul (p : ExtDer) (α : ℂ) (r : ℚ) (q : Polynomial p.L) :
    coeffDerUni p α (r • q) = r • coeffDerUni p α q := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    rw [smul_add, coeffDerUni_add, coeffDerUni_add, h₁, h₂, smul_add]
  | monomial n a =>
    rw [Polynomial.smul_monomial, coeffDerUni_monomial, coeffDerUni_monomial,
        Derivation.map_smul, smul_mul_assoc]

private lemma coeffDerUni_C (p : ExtDer) (α : ℂ) (a : p.L) :
    coeffDerUni p α (Polynomial.C a) = p.D a := by
  rw [← Polynomial.monomial_zero_left, coeffDerUni_monomial, pow_zero, mul_one]

private lemma coeffDerUni_mul (p : ExtDer) (α : ℂ) (q₁ q₂ : Polynomial p.L) :
    coeffDerUni p α (q₁ * q₂) =
      Polynomial.aeval α q₁ * coeffDerUni p α q₂ +
        Polynomial.aeval α q₂ * coeffDerUni p α q₁ := by
  induction q₁ using Polynomial.induction_on' with
  | add f₁ f₂ hf₁ hf₂ =>
    rw [add_mul, coeffDerUni_add, coeffDerUni_add, map_add, hf₁, hf₂]
    ring
  | monomial n a =>
    induction q₂ using Polynomial.induction_on' with
    | add g₁ g₂ hg₁ hg₂ =>
      rw [mul_add, coeffDerUni_add, coeffDerUni_add, map_add, hg₁, hg₂]
      ring
    | monomial m b =>
      rw [Polynomial.monomial_mul_monomial, coeffDerUni_monomial, coeffDerUni_monomial,
          coeffDerUni_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
      have hleib : p.D (a * b) = (a : ℂ) * p.D b + (b : ℂ) * p.D a := p.D.leibniz a b
      rw [hleib, pow_add]
      change ((a : ℂ) * p.D b + (b : ℂ) * p.D a) * (α ^ n * α ^ m) =
        (a : ℂ) * α ^ n * (p.D b * α ^ m) + (b : ℂ) * α ^ m * (p.D a * α ^ n)
      ring

private lemma extend_simple (p : ExtDer) (α : ℂ) (hα : IsAlgebraic p.L α) :
    ∃ q : ExtDer, p ≤ q ∧ α ∈ q.L := by
  let Lα : IntermediateField p.L ℂ := IntermediateField.adjoin p.L {α}
  let L' : IntermediateField ℚ ℂ := Lα.restrictScalars ℚ
  let f : Polynomial p.L := minpoly p.L α
  have hf_irr : Irreducible f := minpoly.irreducible hα.isIntegral
  have hf_pos : 0 < f.natDegree := hf_irr.natDegree_pos
  have hf_deriv_ne : f.derivative ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun g : Polynomial p.L => g.coeff (f.natDegree - 1)) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative] at hcoeff
    simp only [Nat.sub_add_cancel hf_pos] at hcoeff
    have hcast : ((f.natDegree - 1 : ℕ) : p.L) + 1 = ((f.natDegree : ℕ) : p.L) := by
      exact_mod_cast Nat.sub_add_cancel hf_pos
    rw [hcast] at hcoeff
    have hlc : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_irr.ne_zero
    have hnat : ((f.natDegree : ℕ) : p.L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hf_pos)
    exact mul_ne_zero hlc hnat hcoeff
  have hf_deriv_eval : Polynomial.aeval α f.derivative ≠ 0 := by
    intro h0
    have hdvd : f ∣ f.derivative := minpoly.dvd p.L α h0
    exact Polynomial.not_dvd_of_natDegree_lt hf_deriv_ne
      (Polynomial.natDegree_derivative_lt (Nat.ne_zero_of_lt hf_pos)) hdvd
  let u : ℂ := -coeffDerUni p α f / Polynomial.aeval α f.derivative
  let Dpoly : Polynomial p.L → ℂ := fun q =>
    coeffDerUni p α q + Polynomial.aeval α q.derivative * u
  have haeval_rat_smul : ∀ (r : ℚ) (g : Polynomial p.L),
      Polynomial.aeval α (r • g) = r • Polynomial.aeval α g := by
    intro r g
    have hrg : r • g = Polynomial.C (algebraMap ℚ p.L r) * g := by
      ext n
      simp [Algebra.smul_def]
    rw [hrg, map_mul, Polynomial.aeval_C]
    change (algebraMap ℚ ℂ r) * Polynomial.aeval α g = r • Polynomial.aeval α g
    rw [Algebra.smul_def]
  have hDpoly_add : ∀ q₁ q₂, Dpoly (q₁ + q₂) = Dpoly q₁ + Dpoly q₂ := by
    intro q₁ q₂
    simp only [Dpoly, coeffDerUni_add, map_add]
    ring
  have hDpoly_smul : ∀ (r : ℚ) (q : Polynomial p.L), Dpoly (r • q) = r • Dpoly q := by
    intro r q
    have hd : (r • q).derivative = r • q.derivative := by
      have : r • q = Polynomial.C (algebraMap ℚ p.L r) * q := by
        ext n
        simp [Algebra.smul_def]
      rw [this, Polynomial.derivative_C_mul]
      ext n
      simp [Algebra.smul_def]
    simp only [Dpoly, coeffDerUni_smul, hd, haeval_rat_smul, smul_add, smul_mul_assoc]
  have hDpoly_mul : ∀ q₁ q₂,
      Dpoly (q₁ * q₂) = Polynomial.aeval α q₁ * Dpoly q₂ + Polynomial.aeval α q₂ * Dpoly q₁ := by
    intro q₁ q₂
    simp only [Dpoly, coeffDerUni_mul, Polynomial.derivative_mul, map_add, map_mul]
    ring
  have hDpoly_C : ∀ a : p.L, Dpoly (Polynomial.C a) = p.D a := by
    intro a
    simp [Dpoly, coeffDerUni_C]
  have hDpoly_f : Dpoly f = 0 := by
    simp only [Dpoly, u]
    rw [mul_div_cancel₀ _ hf_deriv_eval]
    ring
  have hDpoly_zero_of_aeval : ∀ q : Polynomial p.L, Polynomial.aeval α q = 0 → Dpoly q = 0 := by
    intro q hq
    obtain ⟨r, rfl⟩ := minpoly.dvd p.L α hq
    rw [hDpoly_mul, minpoly.aeval, hDpoly_f]
    ring
  have hsurj : ∀ z : L', ∃ q : Polynomial p.L, Polynomial.aeval α q = z.1 := by
    intro z
    let e := IntermediateField.adjoinRootEquivAdjoin p.L hα.isIntegral
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (g := f) (e.symm ⟨z.1, z.2⟩)
    refine ⟨q, ?_⟩
    have hhom : (Lα.val.toRingHom.comp e.toRingEquiv.toRingHom).comp (AdjoinRoot.mk f) =
        (Polynomial.aeval α).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe, Polynomial.aeval_C]
        have hmk : AdjoinRoot.mk f (Polynomial.C a) = algebraMap p.L (AdjoinRoot f) a := rfl
        rw [hmk]
        exact congrArg Subtype.val (e.commutes a)
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe, Polynomial.aeval_X]
        change ((e (AdjoinRoot.root f) : Lα) : ℂ) = α
        rw [IntermediateField.adjoinRootEquivAdjoin_apply_root]
        rfl
    have h1 := RingHom.congr_fun hhom q
    change ((e (AdjoinRoot.mk f q) : Lα) : ℂ) = Polynomial.aeval α q at h1
    rw [hq, e.apply_symm_apply] at h1
    exact h1.symm
  let Dfun : L' → ℂ := fun z => Dpoly (hsurj z).choose
  have hDfun_eq : ∀ (z : L') (q : Polynomial p.L), Polynomial.aeval α q = z.1 → Dfun z = Dpoly q := by
    intro z q hq
    dsimp only [Dfun]
    set q' := (hsurj z).choose
    have hq' : Polynomial.aeval α q' = z.1 := (hsurj z).choose_spec
    have hdiff : Polynomial.aeval α (q' - q) = 0 := by
      rw [map_sub, hq', hq, sub_self]
    have h0 := hDpoly_zero_of_aeval (q' - q) hdiff
    have hsub : Dpoly (q' - q) = Dpoly q' - Dpoly q := by
      have := hDpoly_add (q' - q) q
      rw [sub_add_cancel] at this
      linear_combination -this
    rw [hsub] at h0
    exact sub_eq_zero.mp h0
  let D' : Derivation ℚ L' ℂ :=
    { toFun := Dfun
      map_add' := fun z₁ z₂ => by
        obtain ⟨q₁, hq₁⟩ := hsurj z₁
        obtain ⟨q₂, hq₂⟩ := hsurj z₂
        rw [hDfun_eq (z₁ + z₂) (q₁ + q₂) (by rw [map_add, hq₁, hq₂]; rfl),
            hDfun_eq z₁ q₁ hq₁, hDfun_eq z₂ q₂ hq₂, hDpoly_add]
      map_smul' := fun r z => by
        obtain ⟨q, hq⟩ := hsurj z
        rw [hDfun_eq (r • z) (r • q) (by rw [haeval_rat_smul, hq]; rfl),
            hDfun_eq z q hq, hDpoly_smul]
        rfl
      map_one_eq_zero' := by
        change Dfun 1 = 0
        rw [hDfun_eq 1 (Polynomial.C 1) (by simp), hDpoly_C]
        exact p.D.map_one_eq_zero
      leibniz' := fun z₁ z₂ => by
        obtain ⟨q₁, hq₁⟩ := hsurj z₁
        obtain ⟨q₂, hq₂⟩ := hsurj z₂
        change Dfun (z₁ * z₂) = (z₁ : ℂ) * Dfun z₂ + (z₂ : ℂ) * Dfun z₁
        rw [hDfun_eq (z₁ * z₂) (q₁ * q₂) (by rw [map_mul, hq₁, hq₂]; rfl),
            hDfun_eq z₁ q₁ hq₁, hDfun_eq z₂ q₂ hq₂, hDpoly_mul, hq₁, hq₂] }
  have hle : p.L ≤ L' := by
    intro x hx
    exact Lα.algebraMap_mem ⟨x, hx⟩
  refine ⟨⟨L', D'⟩, ⟨hle, fun x => ?_⟩, ?_⟩
  · change Dfun ⟨x.1, hle x.2⟩ = p.D x
    rw [hDfun_eq ⟨x.1, hle x.2⟩ (Polynomial.C x) (by simp), hDpoly_C]
  · exact IntermediateField.mem_adjoin_simple_self p.L α

private lemma exists_derivation_of_algebraicIndependent {ι : Type*} {c : ι → ℂ}
    (hc : AlgebraicIndependent ℚ c) (v : ι → ℂ) :
    ∃ D : Derivation ℚ ℂ ℂ, ∀ i : ι, D (c i) = v i := by
  classical
  have hrange : AlgebraicIndepOn ℚ id (Set.range c) := hc.coe_range
  obtain ⟨t, hsub, ht⟩ := exists_isTranscendenceBasis_superset hrange
  let w : t → ℂ := fun x =>
    if h : ∃ i : ι, c i = x.1 then v h.choose else 0
  have hw : ∀ i : ι, w ⟨c i, hsub ⟨i, rfl⟩⟩ = v i := by
    intro i
    have hex : ∃ j : ι, c j = c i := ⟨i, rfl⟩
    simp only [w, dif_pos hex]
    exact congrArg v (hc.injective hex.choose_spec)
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range ((↑) : t → ℂ))
  let DK : Derivation ℚ K ℂ := fracDerivation ht.1 w
  let p0 : ExtDer := ⟨K, DK⟩
  obtain ⟨m, hpm, hmax⟩ :=
    zorn_le_nonempty_Ici₀ p0 (fun s _ hs _ hy => chain_upper_bound hs hy) p0 le_rfl
  have hm_top : ∀ α : ℂ, α ∈ m.L := by
    intro α
    have halgK : IsAlgebraic K α := ht.isAlgebraic_field.isAlgebraic α
    have hKm : K ≤ m.L := hpm.1
    have halgm : IsAlgebraic m.L α := by
      let f := minpoly K α
      have hf_ne : f ≠ 0 := minpoly.ne_zero halgK.isIntegral
      let ιK : K →+* m.L := (IntermediateField.inclusion hKm).toRingHom
      have hι_inj : Function.Injective ιK := IntermediateField.inclusion_injective hKm
      refine ⟨f.map ιK, (Polynomial.map_ne_zero_iff hι_inj).mpr hf_ne, ?_⟩
      have hcomp : Polynomial.aeval α (f.map ιK) = Polynomial.aeval α f := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
        rfl
      rw [hcomp]
      exact minpoly.aeval K α
    obtain ⟨q, hmq, hαq⟩ := extend_simple m α halgm
    have hqm : q ≤ m := hmax hmq
    exact hqm.1 hαq
  let D : Derivation ℚ ℂ ℂ :=
    { toFun := fun z => m.D ⟨z, hm_top z⟩
      map_add' := fun a b => m.D.map_add ⟨a, hm_top a⟩ ⟨b, hm_top b⟩
      map_smul' := fun r a => m.D.map_smul r ⟨a, hm_top a⟩
      map_one_eq_zero' := m.D.map_one_eq_zero
      leibniz' := fun a b => m.D.leibniz ⟨a, hm_top a⟩ ⟨b, hm_top b⟩ }
  refine ⟨D, fun i => ?_⟩
  have hciK : c i ∈ K :=
    IntermediateField.subset_adjoin ℚ (Set.range ((↑) : t → ℂ)) ⟨⟨c i, hsub ⟨i, rfl⟩⟩, rfl⟩
  change m.D ⟨c i, hm_top (c i)⟩ = v i
  rw [hpm.2 ⟨c i, hciK⟩]
  exact (fracDerivation_apply_gen ht.1 w ⟨c i, hsub ⟨i, rfl⟩⟩).trans (hw i)

/-! ### Section 4: Multivariate Chain Rule and Homogeneous Scaling -/

private noncomputable def mapCoeffDer (D : Derivation ℚ ℂ ℂ) (F : MvPolynomial (Fin 4) ℂ) :
    MvPolynomial (Fin 4) ℂ :=
  ∑ α ∈ F.support, MvPolynomial.monomial α (D (MvPolynomial.coeff α F))

private lemma coeff_mapCoeffDer (D : Derivation ℚ ℂ ℂ) (F : MvPolynomial (Fin 4) ℂ)
    (α : Fin 4 →₀ ℕ) :
    MvPolynomial.coeff α (mapCoeffDer D F) = D (MvPolynomial.coeff α F) := by
  classical
  unfold mapCoeffDer
  rw [MvPolynomial.coeff_sum]
  by_cases hα : α ∈ F.support
  · rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα
      simp [MvPolynomial.coeff_monomial, hβα]
    · intro h; exact absurd hα h
  · rw [Finset.sum_eq_zero]
    · have h0 : MvPolynomial.coeff α F = 0 := MvPolynomial.notMem_support_iff.mp hα
      rw [h0, map_zero]
    · intro β hβ
      have hβα : β ≠ α := fun h => hα (h ▸ hβ)
      simp [MvPolynomial.coeff_monomial, hβα]

private lemma mapCoeffDer_isHomogeneous (D : Derivation ℚ ℂ ℂ) {F : MvPolynomial (Fin 4) ℂ}
    {k : ℕ} (hF : F.IsHomogeneous k) : (mapCoeffDer D F).IsHomogeneous k := by
  intro α hα
  rw [coeff_mapCoeffDer] at hα
  have hFα : MvPolynomial.coeff α F ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hα
    exact hα rfl
  exact hF hFα

private lemma mapCoeffDer_add (D : Derivation ℚ ℂ ℂ) (P Q : MvPolynomial (Fin 4) ℂ) :
    mapCoeffDer D (P + Q) = mapCoeffDer D P + mapCoeffDer D Q := by
  ext α
  simp [coeff_mapCoeffDer, map_add]

private lemma mapCoeffDer_C (D : Derivation ℚ ℂ ℂ) (c : ℂ) :
    mapCoeffDer D (MvPolynomial.C c) = MvPolynomial.C (D c) := by
  ext α
  by_cases hα : α = 0
  · subst hα; simp [coeff_mapCoeffDer]
  · simp [coeff_mapCoeffDer, MvPolynomial.coeff_C, Ne.symm hα]

private lemma mapCoeffDer_mul_X (D : Derivation ℚ ℂ ℂ) (P : MvPolynomial (Fin 4) ℂ) (j : Fin 4) :
    mapCoeffDer D (P * MvPolynomial.X j) = mapCoeffDer D P * MvPolynomial.X j := by
  classical
  ext α
  rw [coeff_mapCoeffDer, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
  split_ifs <;> simp [coeff_mapCoeffDer]

private lemma derivation_eval_eq (D : Derivation ℚ ℂ ℂ) (v : Fin 4 → ℂ)
    (F : MvPolynomial (Fin 4) ℂ) :
    D (MvPolynomial.eval v F) =
      MvPolynomial.eval v (mapCoeffDer D F) +
        ∑ i : Fin 4, MvPolynomial.eval v (MvPolynomial.pderiv i F) * D (v i) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp [mapCoeffDer_C]
  | add P Q hP hQ =>
    simp only [map_add, mapCoeffDer_add, hP, hQ, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X P j hP =>
    rw [map_mul, MvPolynomial.eval_X, D.leibniz, hP, mapCoeffDer_mul_X, map_mul,
        MvPolynomial.eval_X]
    have hsum :
        ∑ i : Fin 4, MvPolynomial.eval v (MvPolynomial.pderiv i (P * MvPolynomial.X j)) * D (v i) =
          (∑ i : Fin 4, MvPolynomial.eval v (MvPolynomial.pderiv i P) * D (v i)) * v j +
            MvPolynomial.eval v P * D (v j) := by
      have hterm : ∀ i : Fin 4,
          MvPolynomial.eval v (MvPolynomial.pderiv i (P * MvPolynomial.X j)) * D (v i) =
            MvPolynomial.eval v (MvPolynomial.pderiv i P) * D (v i) * v j +
              (if j = i then MvPolynomial.eval v P * D (v i) else 0) := by
        intro i
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.eval_X]
        by_cases hij : j = i
        · subst hij; simp; ring
        · simp [MvPolynomial.pderiv_X_of_ne hij, hij]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      simp
    rw [hsum]
    change MvPolynomial.eval v P * D (v j) +
        v j * (MvPolynomial.eval v (mapCoeffDer D P) +
          ∑ i : Fin 4, MvPolynomial.eval v (MvPolynomial.pderiv i P) * D (v i)) = _
    ring

private lemma eval_smul_of_isHomogeneous {F : MvPolynomial (Fin 4) ℂ} {k : ℕ}
    (hF : F.IsHomogeneous k) (t : ℂ) (v : Fin 4 → ℂ) :
    MvPolynomial.eval (t • v) F = t ^ k * MvPolynomial.eval v F := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg : ∑ i ∈ α.support, α i = k := (hF.degree_eq_sum_deg_support hα).symm
  have hprod : ∏ i ∈ α.support, (t * v i) ^ α i = t ^ k * ∏ i ∈ α.support, v i ^ α i := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  simpa only [Pi.smul_apply, smul_eq_mul, hprod] using by ring

private lemma pderiv_isHomogeneous {F : MvPolynomial (Fin 4) ℂ} {k : ℕ}
    (hF : F.IsHomogeneous k) (i : Fin 4) :
    (MvPolynomial.pderiv i F).IsHomogeneous (k - 1) := by
  intro α hα
  rw [MvPolynomial.coeff_pderiv] at hα
  have hFα : MvPolynomial.coeff (α + Finsupp.single i 1) F ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hα
    exact hα rfl
  have hsum : (α + Finsupp.single i 1).degree = α.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  have hdeg' : (α + Finsupp.single i 1).degree = k := by
    rw [Finsupp.degree_eq_weight_one]
    exact hF hFα
  have hαdeg : α.degree = k - 1 := by omega
  simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hαdeg

/-! ### Section 5: Very General Family Q_n and Homogenization -/

private noncomputable def baseMonomial (d : ℕ) : degreeMonomials d :=
  ⟨Finsupp.single 0 d, by simp⟩

private noncomputable def homogExp {d : ℕ} (N : ℕ)
    (β : { α : degreeMonomials d // α ≠ baseMonomial d } →₀ ℕ) :
    degreeMonomials d →₀ ℕ :=
  Finsupp.mapDomain Subtype.val β + Finsupp.single (baseMonomial d) (N - β.degree)

private lemma homogExp_degree {d : ℕ} {N : ℕ}
    {β : { α : degreeMonomials d // α ≠ baseMonomial d } →₀ ℕ} (hβ : β.degree ≤ N) :
    (homogExp N β).degree = N := by
  unfold homogExp
  rw [map_add, Finsupp.degree_single]
  have hmap : (Finsupp.mapDomain Subtype.val β).degree = β.degree := by
    rw [Finsupp.degree_apply, Finsupp.degree_apply]
    exact Finsupp.sum_mapDomain_index_addMonoidHom (fun _ => AddMonoidHom.id ℕ)
  rw [hmap]
  omega

private lemma homogExp_injective {d : ℕ} (N : ℕ) :
    Function.Injective (fun β : { α : degreeMonomials d // α ≠ baseMonomial d } →₀ ℕ =>
      homogExp N β) := by
  intro β₁ β₂ h
  ext ⟨α, hα⟩
  have hval := congrArg (fun f => f α) h
  simp only [homogExp, Finsupp.add_apply, Finsupp.single_eq_of_ne hα, add_zero] at hval
  change (Finsupp.mapDomain Subtype.val β₁)
      (Subtype.val (⟨α, hα⟩ : { x : degreeMonomials d // x ≠ baseMonomial d })) =
      (Finsupp.mapDomain Subtype.val β₂)
      (Subtype.val (⟨α, hα⟩ : { x : degreeMonomials d // x ≠ baseMonomial d })) at hval
  rw [Finsupp.mapDomain_apply Subtype.val_injective,
      Finsupp.mapDomain_apply Subtype.val_injective] at hval
  exact hval

private lemma eval_homogExp {d : ℕ} (c : degreeMonomials d → ℂ)
    (hc0 : c (baseMonomial d) ≠ 0) (N : ℕ)
    (β : { α : degreeMonomials d // α ≠ baseMonomial d } →₀ ℕ) (hβ : β.degree ≤ N) :
    (homogExp N β).prod (fun α k => c α ^ k) =
      c (baseMonomial d) ^ N *
        β.prod (fun α k => (c α.1 / c (baseMonomial d)) ^ k) := by
  have hprod1 :
      (homogExp N β).prod (fun α k => c α ^ k) =
        (Finsupp.mapDomain Subtype.val β).prod (fun α k => c α ^ k) *
          (Finsupp.single (baseMonomial d) (N - β.degree)).prod (fun α k => c α ^ k) := by
    unfold homogExp
    exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
  have hsingle :
      (Finsupp.single (baseMonomial d) (N - β.degree)).prod (fun α k => c α ^ k) =
        c (baseMonomial d) ^ (N - β.degree) := by
    exact Finsupp.prod_single_index (pow_zero _)
  have hmap :
      (Finsupp.mapDomain Subtype.val β).prod (fun α k => c α ^ k) =
        β.prod (fun α k => c α.1 ^ k) := by
    exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
  rw [hprod1, hsingle, hmap]
  have hdiv :
      β.prod (fun α k => (c α.1 / c (baseMonomial d)) ^ k) =
        β.prod (fun α k => c α.1 ^ k) / c (baseMonomial d) ^ β.degree := by
    unfold Finsupp.prod
    simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hdiv]
  have hpow :
      c (baseMonomial d) ^ N =
        c (baseMonomial d) ^ (N - β.degree) * c (baseMonomial d) ^ β.degree := by
    rw [← pow_add, Nat.sub_add_cancel hβ]
  rw [hpow]
  have hne : c (baseMonomial d) ^ β.degree ≠ 0 := pow_ne_zero _ hc0
  field_simp [hne]

private lemma exists_very_general_family (d : ℕ) :
    ∃ Q : ℕ → MvPolynomial (degreeMonomials d) ℂ,
      (∀ n : ℕ, Q n ≠ 0 ∧ ∃ k : ℕ, (Q n).IsHomogeneous k) ∧
      (∃ F : MvPolynomial (Fin 4) ℂ,
        F.IsHomogeneous d ∧ ∀ n : ℕ, MvPolynomial.eval (coeffVec d F) (Q n) ≠ 0) ∧
      ∀ F : MvPolynomial (Fin 4) ℂ,
        F.IsHomogeneous d →
        (∀ n : ℕ, MvPolynomial.eval (coeffVec d F) (Q n) ≠ 0) →
        coeffVec d F (baseMonomial d) ≠ 0 ∧
        AlgebraicIndependent ℚ (fun α : { α : degreeMonomials d // α ≠ baseMonomial d } =>
          coeffVec d F α.1 / coeffVec d F (baseMonomial d)) := by
  classical
  have : Finite (degreeMonomials d) := finite_degreeMonomials d
  have : Countable (degreeMonomials d) := Finite.to_countable
  have : Countable (degreeMonomials d →₀ ℕ) := inferInstance
  have : Countable (MvPolynomial (degreeMonomials d) ℚ) := by
    have hinj : Function.Injective
        (fun p : MvPolynomial (degreeMonomials d) ℚ =>
          Finsupp.onFinset p.support (fun s => MvPolynomial.coeff s p)
            (fun _ h => MvPolynomial.mem_support_iff.mpr h)) := by
      intro p q h
      ext s
      have hs := congrArg (fun f : (degreeMonomials d →₀ ℕ) →₀ ℚ => f s) h
      simpa using hs
    exact Function.Injective.countable hinj
  let HQ := { P : MvPolynomial (degreeMonomials d) ℚ // P ≠ 0 ∧ ∃ k : ℕ, P.IsHomogeneous k }
  have : Nonempty HQ :=
    ⟨⟨MvPolynomial.X (baseMonomial d), MvPolynomial.X_ne_zero _, 1, MvPolynomial.isHomogeneous_X _ _⟩⟩
  have : Countable HQ := Subtype.countable
  obtain ⟨enum, henum⟩ := exists_surjective_nat HQ
  let Q : ℕ → MvPolynomial (degreeMonomials d) ℂ :=
    fun n => MvPolynomial.map (algebraMap ℚ ℂ) (enum n).1
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_⟩
    · intro h0
      have hinj : Function.Injective (MvPolynomial.map (algebraMap ℚ ℂ) :
          MvPolynomial (degreeMonomials d) ℚ →+* MvPolynomial (degreeMonomials d) ℂ) :=
        MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
      exact (enum n).2.1 (hinj (h0.trans (map_zero _).symm))
    · obtain ⟨k, hk⟩ := (enum n).2.2
      exact ⟨k, hk.map (algebraMap ℚ ℂ)⟩
  · obtain ⟨c, hc⟩ := exists_algebraicIndependent_complex (degreeMonomials d)
    obtain ⟨_, _⟩ := exists_fintype_degreeMonomials d
    let F : MvPolynomial (Fin 4) ℂ := ∑ α : degreeMonomials d, MvPolynomial.monomial α.1 (c α)
    have hF_hom : F.IsHomogeneous d :=
      MvPolynomial.IsHomogeneous.sum _ _ _ fun α _ =>
        MvPolynomial.isHomogeneous_monomial (c α) α.2
    have hF_coeff : coeffVec d F = c := by
      ext α
      simp only [coeffVec, F, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβα
        simp [MvPolynomial.coeff_monomial, Subtype.coe_injective.ne hβα]
      · intro h; exact absurd (Finset.mem_univ α) h
    refine ⟨F, hF_hom, fun n => ?_⟩
    rw [hF_coeff]
    have hev : MvPolynomial.eval c (Q n) = MvPolynomial.aeval c (enum n).1 := by
      simp [Q, MvPolynomial.aeval_def, MvPolynomial.eval_map]
    rw [hev]
    intro h0
    have hinj := algebraicIndependent_iff_injective_aeval.mp hc
    exact (enum n).2.1 (hinj (h0.trans (map_zero _).symm))
  · intro F _ hF_avoid
    have hall : ∀ P : MvPolynomial (degreeMonomials d) ℚ,
        P ≠ 0 → (∃ k : ℕ, P.IsHomogeneous k) →
        MvPolynomial.aeval (coeffVec d F) P ≠ 0 := by
      intro P hP hPhom
      obtain ⟨n, hn⟩ := henum ⟨P, hP, hPhom⟩
      have hne := hF_avoid n
      have hPn : (enum n).1 = P := congrArg Subtype.val hn
      rw [show Q n = MvPolynomial.map (algebraMap ℚ ℂ) P from by simp [Q, hPn]] at hne
      simpa [MvPolynomial.aeval_def, MvPolynomial.eval_map] using hne
    have hc0 : coeffVec d F (baseMonomial d) ≠ 0 := by
      have h := hall (MvPolynomial.X (baseMonomial d)) (MvPolynomial.X_ne_zero _)
        ⟨1, MvPolynomial.isHomogeneous_X _ _⟩
      simpa using h
    refine ⟨hc0, ?_⟩
    rw [algebraicIndependent_iff_injective_aeval]
    rw [injective_iff_map_eq_zero]
    intro R hR
    by_contra hR_ne
    let N := R.totalDegree
    let P : MvPolynomial (degreeMonomials d) ℚ :=
      ∑ β ∈ R.support, MvPolynomial.monomial (homogExp N β) (MvPolynomial.coeff β R)
    have hP_hom : P.IsHomogeneous N := by
      apply MvPolynomial.IsHomogeneous.sum
      intro β hβ
      have hβle : β.degree ≤ N := Finset.le_sup (f := fun s => s.degree) hβ
      exact MvPolynomial.isHomogeneous_monomial _ (homogExp_degree hβle)
    have hP_ne : P ≠ 0 := by
      obtain ⟨β₀, hβ₀⟩ := MvPolynomial.support_nonempty.mpr hR_ne
      intro hP0
      have hcoeff := congrArg (MvPolynomial.coeff (homogExp N β₀)) hP0
      rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
      rw [Finset.sum_eq_single β₀] at hcoeff
      · simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hcoeff
        exact (MvPolynomial.mem_support_iff.mp hβ₀) hcoeff
      · intro β _ hβne
        simp [MvPolynomial.coeff_monomial, (homogExp_injective N).ne hβne]
      · intro h; exact absurd hβ₀ h
    have hP_eval : MvPolynomial.aeval (coeffVec d F) P = 0 := by
      simp only [P, map_sum, MvPolynomial.aeval_monomial]
      have hterm : ∀ β ∈ R.support,
          algebraMap ℚ ℂ (MvPolynomial.coeff β R) *
            (homogExp N β).prod (fun α k => coeffVec d F α ^ k) =
          coeffVec d F (baseMonomial d) ^ N *
            (algebraMap ℚ ℂ (MvPolynomial.coeff β R) *
              β.prod (fun α k => (coeffVec d F α.1 / coeffVec d F (baseMonomial d)) ^ k)) := by
        intro β hβ
        have hβle : β.degree ≤ N := Finset.le_sup (f := fun s => s.degree) hβ
        rw [eval_homogExp (coeffVec d F) hc0 N β hβle]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsumR :
          ∑ β ∈ R.support,
            algebraMap ℚ ℂ (MvPolynomial.coeff β R) *
              β.prod (fun α k => (coeffVec d F α.1 / coeffVec d F (baseMonomial d)) ^ k) =
            MvPolynomial.aeval
              (fun α : { α : degreeMonomials d // α ≠ baseMonomial d } =>
                coeffVec d F α.1 / coeffVec d F (baseMonomial d)) R := by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
        rfl
      rw [hsumR, hR, mul_zero]
    exact hall P hP_ne ⟨N, hP_hom⟩ hP_eval

private lemma realize_homogeneous_via_derivation {d : ℕ} {Ftilde : MvPolynomial (Fin 4) ℂ}
    (hF_hom : Ftilde.IsHomogeneous d)
    (hF_base : MvPolynomial.coeff (baseMonomial d).1 Ftilde = 1)
    (hF_ind : AlgebraicIndependent ℚ
      (fun α : { α : degreeMonomials d // α ≠ baseMonomial d } =>
        MvPolynomial.coeff α.1.1 Ftilde))
    {H : MvPolynomial (Fin 4) ℂ} (hH_hom : H.IsHomogeneous d) :
    ∃ (μ : ℂ) (D : Derivation ℚ ℂ ℂ),
      H = mapCoeffDer D Ftilde + MvPolynomial.C μ * Ftilde := by
  let μ : ℂ := MvPolynomial.coeff (baseMonomial d).1 H
  let H' : MvPolynomial (Fin 4) ℂ := H - MvPolynomial.C μ * Ftilde
  have hH'_hom : H'.IsHomogeneous d := hH_hom.sub (hF_hom.C_mul μ)
  have hH'_base : MvPolynomial.coeff (baseMonomial d).1 H' = 0 := by
    simp [H', μ, hF_base]
  obtain ⟨D, hD⟩ := exists_derivation_of_algebraicIndependent hF_ind
    (fun α : { α : degreeMonomials d // α ≠ baseMonomial d } => MvPolynomial.coeff α.1.1 H')
  refine ⟨μ, D, ?_⟩
  have hD_eq : mapCoeffDer D Ftilde = H' := by
    ext α
    rw [coeff_mapCoeffDer]
    by_cases hdeg : α.degree = d
    · by_cases hbase : (⟨α, hdeg⟩ : degreeMonomials d) = baseMonomial d
      · have hα : α = (baseMonomial d).1 := congrArg Subtype.val hbase
        rw [hα, hF_base, D.map_one_eq_zero, hH'_base]
      · exact hD ⟨⟨α, hdeg⟩, hbase⟩
    · rw [hF_hom.coeff_eq_zero hdeg, map_zero, hH'_hom.coeff_eq_zero hdeg]
  rw [hD_eq]
  simp [H']

/-! ### Section 6: Smoothness of Very General X and Sharp Bound on Singular Points -/

private lemma very_general_isSmooth {d : ℕ} (hd : 1 ≤ d) {F : MvPolynomial (Fin 4) ℂ}
    (hF_hom : F.IsHomogeneous d)
    (hc0 : coeffVec d F (baseMonomial d) ≠ 0)
    (hF_ind : AlgebraicIndependent ℚ
      (fun α : { α : degreeMonomials d // α ≠ baseMonomial d } =>
        coeffVec d F α.1 / coeffVec d F (baseMonomial d))) :
    IsSmoothHypersurface d F := by
  let c0 := coeffVec d F (baseMonomial d)
  let Ftilde : MvPolynomial (Fin 4) ℂ := MvPolynomial.C c0⁻¹ * F
  have hFt_hom : Ftilde.IsHomogeneous d := hF_hom.C_mul c0⁻¹
  have hFt_base : MvPolynomial.coeff (baseMonomial d).1 Ftilde = 1 := by
    simp only [Ftilde, MvPolynomial.coeff_C_mul]
    exact inv_mul_cancel₀ hc0
  have hFt_ind : AlgebraicIndependent ℚ
      (fun α : { α : degreeMonomials d // α ≠ baseMonomial d } =>
        MvPolynomial.coeff α.1.1 Ftilde) := by
    convert hF_ind using 1
    ext α
    simp [Ftilde, c0, coeffVec, div_eq_inv_mul]
  refine ⟨?_, hF_hom, ?_⟩
  · intro h0
    apply hc0
    simp [coeffVec, h0]
  · intro v hv hvF
    by_contra hgrad
    push Not at hgrad
    have hvFt : MvPolynomial.eval v Ftilde = 0 := by
      simp [Ftilde, hvF]
    have hgradFt : ∀ i : Fin 4, MvPolynomial.eval v (MvPolynomial.pderiv i Ftilde) = 0 := by
      intro i
      simp [Ftilde, hgrad i]
    have hv0 : ∀ j : Fin 4, v j = 0 := by
      intro j
      obtain ⟨μ, D, hreal⟩ := realize_homogeneous_via_derivation hFt_hom hFt_base hFt_ind
        (MvPolynomial.isHomogeneous_X_pow (R := ℂ) j d)
      have hchain := derivation_eval_eq D v Ftilde
      rw [hvFt, map_zero] at hchain
      have hsum0 : ∑ i : Fin 4, MvPolynomial.eval v (MvPolynomial.pderiv i Ftilde) * D (v i) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hgradFt i, zero_mul]
      rw [hsum0, add_zero] at hchain
      have hpow0 : v j ^ d = 0 := by
        have h1 := congrArg (MvPolynomial.eval v) hreal
        simp only [map_pow, MvPolynomial.eval_X, map_add, map_mul, MvPolynomial.eval_C,
          hvFt, mul_zero, add_zero, ← hchain] at h1
        exact h1
      exact (pow_eq_zero_iff (by omega : d ≠ 0)).mp hpow0
    exact hv (funext hv0)

private lemma exists_linear_form_nonvanishing
    (S : Finset (Projectivization ℂ (Fin 4 → ℂ))) :
    ∃ L : MvPolynomial (Fin 4) ℂ,
      L.IsHomogeneous 1 ∧ ∀ p ∈ S, MvPolynomial.eval p.rep L ≠ 0 := by
  let q : Projectivization ℂ (Fin 4 → ℂ) → Polynomial ℂ := fun p =>
    ∑ i : Fin 4, Polynomial.C (p.rep i) * Polynomial.X ^ (i : ℕ)
  have hq_ne : ∀ p : Projectivization ℂ (Fin 4 → ℂ), q p ≠ 0 := by
    intro p h0
    apply p.rep_nonzero
    ext i
    have hcoeff := congrArg (fun g : Polynomial ℂ => g.coeff (i : ℕ)) h0
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff
    rw [Finset.sum_eq_single i] at hcoeff
    · simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hcoeff
    · intro j _ hji
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  let P : Polynomial ℂ := ∏ p ∈ S, q p
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => hq_ne p
  have hfin : (P.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  have hPt : P.eval t ≠ 0 := by
    intro h0
    apply ht.2
    simp [Polynomial.mem_roots hP_ne, h0]
  let L : MvPolynomial (Fin 4) ℂ := ∑ i : Fin 4, MvPolynomial.C (t ^ (i : ℕ)) * MvPolynomial.X i
  refine ⟨L, ?_, ?_⟩
  · apply MvPolynomial.IsHomogeneous.sum
    intro i _
    exact MvPolynomial.isHomogeneous_C_mul_X (t ^ (i : ℕ)) i
  · intro p hp
    have hqt : (q p).eval t ≠ 0 := by
      intro h0
      apply hPt
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hp h0
    have hev : MvPolynomial.eval p.rep L = (q p).eval t := by
      simp only [L, q, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hev]
    exact hqt

private lemma finrank_homogeneousSubmodule (m : ℕ) :
    Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin 4) ℂ m) = Nat.choose (m + 3) 3 := by
  obtain ⟨_, hcard⟩ := exists_fintype_degreeMonomials m
  let e : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ m ≃ₗ[ℂ] (degreeMonomials m → ℂ) :=
    { toFun := fun P α => MvPolynomial.coeff α.1 P.1
      invFun := fun c =>
        ⟨∑ α : degreeMonomials m, MvPolynomial.monomial α.1 (c α),
         MvPolynomial.IsHomogeneous.sum _ _ _ fun α _ =>
           MvPolynomial.isHomogeneous_monomial (c α) α.2⟩
      map_add' := fun P Q => by ext α; simp
      map_smul' := fun r P => by ext α; simp
      left_inv := fun P => by
        apply Subtype.ext
        ext β
        simp only [MvPolynomial.coeff_sum]
        by_cases hdeg : β.degree = m
        · rw [Finset.sum_eq_single ⟨β, hdeg⟩]
          · simp
          · intro α _ hα
            simp [MvPolynomial.coeff_monomial, Subtype.coe_injective.ne hα]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero, P.2.coeff_eq_zero hdeg]
          intro α _
          have hne : α.1 ≠ β := fun h => hdeg (h ▸ α.2)
          simp [MvPolynomial.coeff_monomial, hne]
      right_inv := fun c => by
        ext α
        simp only [MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single α]
        · simp
        · intro β _ hβα
          simp [MvPolynomial.coeff_monomial, Subtype.coe_injective.ne hβα]
        · intro h; exact absurd (Finset.mem_univ α) h }
  rw [e.finrank_eq, Module.finrank_pi, hcard]

private lemma singular_points_bound {d m : ℕ} (hm_lt : m + 1 ≤ d)
    {F G : MvPolynomial (Fin 4) ℂ}
    (hF_hom : F.IsHomogeneous d)
    (hc0 : coeffVec d F (baseMonomial d) ≠ 0)
    (hF_ind : AlgebraicIndependent ℚ
      (fun α : { α : degreeMonomials d // α ≠ baseMonomial d } =>
        coeffVec d F α.1 / coeffVec d F (baseMonomial d)))
    (hG : IsSmoothHypersurface m G)
    (S : Finset (Projectivization ℂ (Fin 4 → ℂ)))
    (hS : ∀ p ∈ S, IsSingularPoint F G p) :
    S.card ≤ Nat.choose (m + 3) 3 - 1 := by
  classical
  let c0 := coeffVec d F (baseMonomial d)
  let Ftilde : MvPolynomial (Fin 4) ℂ := MvPolynomial.C c0⁻¹ * F
  have hFt_hom : Ftilde.IsHomogeneous d := hF_hom.C_mul c0⁻¹
  have hFt_base : MvPolynomial.coeff (baseMonomial d).1 Ftilde = 1 := by
    simp only [Ftilde, MvPolynomial.coeff_C_mul]
    exact inv_mul_cancel₀ hc0
  have hFt_ind : AlgebraicIndependent ℚ
      (fun α : { α : degreeMonomials d // α ≠ baseMonomial d } =>
        MvPolynomial.coeff α.1.1 Ftilde) := by
    convert hF_ind using 1
    ext α
    simp [Ftilde, c0, coeffVec, div_eq_inv_mul]
  obtain ⟨L, hL_hom, hL_ne⟩ := exists_linear_form_nonvanishing S
  let v : { p // p ∈ S } → (Fin 4 → ℂ) := fun p =>
    (MvPolynomial.eval p.1.rep L)⁻¹ • p.1.rep
  have hv_L : ∀ p : { p // p ∈ S }, MvPolynomial.eval (v p) L = 1 := by
    intro p
    dsimp only [v]
    rw [eval_smul_of_isHomogeneous hL_hom, pow_one, inv_mul_cancel₀ (hL_ne p.1 p.2)]
  have hv_inj : Function.Injective v := by
    intro p q hpq
    apply Subtype.ext
    have h1 : Projectivization.mk ℂ (v p) (smul_ne_zero (inv_ne_zero (hL_ne p.1 p.2)) p.1.rep_nonzero) =
        p.1 := by
      have hmk : Projectivization.mk ℂ (v p) (smul_ne_zero (inv_ne_zero (hL_ne p.1 p.2)) p.1.rep_nonzero) =
          Projectivization.mk ℂ p.1.rep p.1.rep_nonzero :=
        (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨(MvPolynomial.eval p.1.rep L)⁻¹, rfl⟩
      rw [hmk, Projectivization.mk_rep]
    have h2 : Projectivization.mk ℂ (v q) (smul_ne_zero (inv_ne_zero (hL_ne q.1 q.2)) q.1.rep_nonzero) =
        q.1 := by
      have hmk : Projectivization.mk ℂ (v q) (smul_ne_zero (inv_ne_zero (hL_ne q.1 q.2)) q.1.rep_nonzero) =
          Projectivization.mk ℂ q.1.rep q.1.rep_nonzero :=
        (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨(MvPolynomial.eval q.1.rep L)⁻¹, rfl⟩
      rw [hmk, Projectivization.mk_rep]
    rw [← h1, ← h2]
    congr 1
  have hv_Ft : ∀ p : { p // p ∈ S }, MvPolynomial.eval (v p) Ftilde = 0 := by
    intro p
    dsimp only [v]
    rw [eval_smul_of_isHomogeneous hFt_hom]
    simp [Ftilde, (hS p.1 p.2).1]
  have hv_G : ∀ p : { p // p ∈ S }, MvPolynomial.eval (v p) G = 0 := by
    intro p
    dsimp only [v]
    rw [eval_smul_of_isHomogeneous hG.2.1, (hS p.1 p.2).2.1, mul_zero]
  have hgrad_prop : ∀ p : { p // p ∈ S }, ∃ lam : ℂ,
      ∀ i : Fin 4,
        MvPolynomial.eval (v p) (MvPolynomial.pderiv i Ftilde) =
          lam * MvPolynomial.eval (v p) (MvPolynomial.pderiv i G) := by
    intro p
    have hv_ne : v p ≠ 0 := smul_ne_zero (inv_ne_zero (hL_ne p.1 p.2)) p.1.rep_nonzero
    obtain ⟨j, hj⟩ := hG.2.2 (v p) hv_ne (hv_G p)
    refine ⟨MvPolynomial.eval (v p) (MvPolynomial.pderiv j Ftilde) /
      MvPolynomial.eval (v p) (MvPolynomial.pderiv j G), fun i => ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff hj]
    have hminor := (hS p.1 p.2).2.2 i j
    dsimp only [v]
    rw [eval_smul_of_isHomogeneous (pderiv_isHomogeneous hFt_hom i),
        eval_smul_of_isHomogeneous (pderiv_isHomogeneous hG.2.1 j),
        eval_smul_of_isHomogeneous (pderiv_isHomogeneous hFt_hom j),
        eval_smul_of_isHomogeneous (pderiv_isHomogeneous hG.2.1 i)]
    simp only [Ftilde, MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C]
    linear_combination
      c0⁻¹ * (MvPolynomial.eval p.1.rep L)⁻¹ ^ (d - 1) *
        (MvPolynomial.eval p.1.rep L)⁻¹ ^ (m - 1) * hminor
  choose lam hlam using hgrad_prop
  let ev : (k : ℕ) → MvPolynomial.homogeneousSubmodule (Fin 4) ℂ k →ₗ[ℂ] ({ p // p ∈ S } → ℂ) :=
    fun k =>
      { toFun := fun P p => MvPolynomial.eval (v p) P.1
        map_add' := fun P Q => by ext p; simp
        map_smul' := fun r P => by ext p; simp }
  let V : ℕ → Submodule ℂ ({ p // p ∈ S } → ℂ) := fun k => LinearMap.range (ev k)
  let Λ : ({ p // p ∈ S } → ℂ) →ₗ[ℂ] ({ p // p ∈ S } → ℂ) :=
    { toFun := fun f p => lam p * f p
      map_add' := fun f g => by ext p; simp [mul_add]
      map_smul' := fun r f => by ext p; simp; ring }
  have hVd_le : V d ≤ (V m).map Λ := by
    rintro f ⟨⟨H, hH_hom⟩, rfl⟩
    obtain ⟨μ, D, hreal⟩ := realize_homogeneous_via_derivation hFt_hom hFt_base hFt_ind hH_hom
    let R : MvPolynomial (Fin 4) ℂ := mapCoeffDer D G
    have hR_hom : R.IsHomogeneous m := mapCoeffDer_isHomogeneous D hG.2.1
    refine ⟨ev m ⟨R, hR_hom⟩, ⟨⟨R, hR_hom⟩, rfl⟩, ?_⟩
    ext p
    have hDF := derivation_eval_eq D (v p) Ftilde
    rw [hv_Ft p, map_zero] at hDF
    have hDG := derivation_eval_eq D (v p) G
    rw [hv_G p, map_zero] at hDG
    have hsum :
        ∑ i : Fin 4, MvPolynomial.eval (v p) (MvPolynomial.pderiv i Ftilde) * D (v p i) =
          lam p * ∑ i : Fin 4, MvPolynomial.eval (v p) (MvPolynomial.pderiv i G) * D (v p i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hlam p i, mul_assoc]
    have hcancel : MvPolynomial.eval (v p) (mapCoeffDer D Ftilde) =
        lam p * MvPolynomial.eval (v p) R := by
      linear_combination -hDF - hsum + lam p * hDG
    have hHev : MvPolynomial.eval (v p) H = MvPolynomial.eval (v p) (mapCoeffDer D Ftilde) := by
      rw [hreal, map_add, map_mul, MvPolynomial.eval_C, hv_Ft p, mul_zero, add_zero]
    change lam p * MvPolynomial.eval (v p) R = MvPolynomial.eval (v p) H
    rw [hHev, hcancel]
  have hV_step : ∀ k : ℕ, V k ≤ V (k + 1) := by
    rintro k f ⟨⟨P, hP_hom⟩, rfl⟩
    have hLP : (L * P).IsHomogeneous (k + 1) := by
      simpa [add_comm] using hL_hom.mul hP_hom
    refine ⟨⟨L * P, hLP⟩, ?_⟩
    ext p
    change MvPolynomial.eval (v p) (L * P) = MvPolynomial.eval (v p) P
    rw [map_mul, hv_L p, one_mul]
  have hV_mono : ∀ {a b : ℕ}, a ≤ b → V a ≤ V b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact ih.trans (hV_step k)
  have hVm_eq : V m = V (m + 1) := by
    have h1 : Module.finrank ℂ (V m) ≤ Module.finrank ℂ (V (m + 1)) :=
      Submodule.finrank_mono (hV_step m)
    have h2 : Module.finrank ℂ (V (m + 1)) ≤ Module.finrank ℂ (V d) :=
      Submodule.finrank_mono (hV_mono hm_lt)
    have h3 : Module.finrank ℂ (V d) ≤ Module.finrank ℂ (V m) :=
      (Submodule.finrank_mono hVd_le).trans (Submodule.finrank_map_le Λ (V m))
    exact Submodule.eq_of_le_of_finrank_eq (hV_step m) (by omega)
  have hVm_mul_coord : ∀ f ∈ V m, ∀ i : Fin 4, (fun p => v p i * f p) ∈ V m := by
    rintro f ⟨⟨P, hP_hom⟩, rfl⟩ i
    rw [hVm_eq]
    have hXP : (MvPolynomial.X i * P).IsHomogeneous (m + 1) := by
      simpa [add_comm] using (MvPolynomial.isHomogeneous_X ℂ i).mul hP_hom
    refine ⟨⟨MvPolynomial.X i * P, hXP⟩, ?_⟩
    ext p
    change MvPolynomial.eval (v p) (MvPolynomial.X i * P) = v p i * MvPolynomial.eval (v p) P
    rw [map_mul, MvPolynomial.eval_X]
  have hVm_one : (fun _ : { p // p ∈ S } => (1 : ℂ)) ∈ V m := by
    have hLm : (L ^ m).IsHomogeneous m := by
      simpa using hL_hom.pow m
    refine ⟨⟨L ^ m, hLm⟩, ?_⟩
    ext p
    change MvPolynomial.eval (v p) (L ^ m) = 1
    rw [map_pow, hv_L p, one_pow]
  have hVm_single : ∀ q : { p // p ∈ S }, Pi.single q (1 : ℂ) ∈ V m := by
    intro q
    suffices h : ∀ T : Finset { p // p ∈ S }, q ∉ T →
        ∃ f ∈ V m, f q = 1 ∧ ∀ r ∈ T, f r = 0 by
      obtain ⟨f, hfV, hfq, hfr⟩ := h (Finset.univ.erase q) (Finset.notMem_erase q _)
      have heq : f = Pi.single q (1 : ℂ) := by
        ext r
        by_cases hrq : r = q
        · subst hrq; simp [hfq]
        · simp [Pi.single_eq_of_ne hrq, hfr r (Finset.mem_erase.mpr ⟨hrq, Finset.mem_univ r⟩)]
      exact heq ▸ hfV
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ => 1, hVm_one, rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | insert r T hrT ih =>
      intro hq_not
      have hqr : q ≠ r := fun h => hq_not (h ▸ Finset.mem_insert_self r T)
      have hqT : q ∉ T := fun h => hq_not (Finset.mem_insert_of_mem h)
      obtain ⟨f, hfV, hfq, hfrT⟩ := ih hqT
      have hv_ne : v q ≠ v r := fun h => hqr (hv_inj h)
      have hex_coord : ∃ i : Fin 4, v q i ≠ v r i := by
        by_contra hall
        push Not at hall
        exact hv_ne (funext hall)
      obtain ⟨i, hi⟩ := hex_coord
      have hdiff_ne : v q i - v r i ≠ 0 := sub_ne_zero.mpr hi
      let g : { p // p ∈ S } → ℂ := fun p => (v q i - v r i)⁻¹ * (v p i - v r i) * f p
      have hgV : g ∈ V m := by
        have h1 : (fun p => v p i * f p) ∈ V m := hVm_mul_coord f hfV i
        have h2 : (fun p => v r i * f p) ∈ V m := by
          simpa [Pi.smul_def, smul_eq_mul] using (V m).smul_mem (v r i) hfV
        have h3 : (fun p => v p i * f p - v r i * f p) ∈ V m := (V m).sub_mem h1 h2
        have h4 : (fun p => (v q i - v r i)⁻¹ * (v p i * f p - v r i * f p)) ∈ V m := by
          simpa [Pi.smul_def, smul_eq_mul] using (V m).smul_mem (v q i - v r i)⁻¹ h3
        convert h4 using 1
        ext p
        dsimp only [g]
        ring
      refine ⟨g, hgV, ?_, ?_⟩
      · simp [g, inv_mul_cancel₀ hdiff_ne, hfq]
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hsT
        · simp [g]
        · simp [g, hfrT s hsT]
  have hVm_top : V m = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf_eq : f = ∑ q : { p // p ∈ S }, f q • Pi.single q (1 : ℂ) := by
      ext r
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hf_eq]
    exact (V m).sum_mem fun q _ => (V m).smul_mem (f q) (hVm_single q)
  have hG_ker : (⟨G, hG.2.1⟩ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ m) ∈
      LinearMap.ker (ev m) := by
    rw [LinearMap.mem_ker]
    ext p
    exact hv_G p
  have hG_ne : (⟨G, hG.2.1⟩ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ m) ≠ 0 := by
    intro h0
    exact hG.1 (congrArg Subtype.val h0)
  have : FiniteDimensional ℂ (MvPolynomial.homogeneousSubmodule (Fin 4) ℂ m) := by
    exact Module.finite_of_finrank_pos (by
      rw [finrank_homogeneousSubmodule m]
      have h6 := choose_add_three_mul_six m
      have hge6 : 6 ≤ (m + 3) * (m + 2) * (m + 1) := by
        calc
          6 = 3 * 2 * 1 := by norm_num
          _ ≤ (m + 3) * (m + 2) * (m + 1) := by gcongr <;> omega
      omega)
  have hker_pos : 1 ≤ Module.finrank ℂ (LinearMap.ker (ev m)) := by
    by_contra h0
    have hzero : Module.finrank ℂ (LinearMap.ker (ev m)) = 0 := by omega
    have hbot : LinearMap.ker (ev m) = ⊥ := Submodule.finrank_eq_zero.mp hzero
    rw [hbot, Submodule.mem_bot] at hG_ker
    exact hG_ne hG_ker
  have hrn := LinearMap.finrank_range_add_finrank_ker (ev m)
  rw [finrank_homogeneousSubmodule m] at hrn
  have hrange_eq : Module.finrank ℂ (LinearMap.range (ev m)) = S.card := by
    change Module.finrank ℂ (V m) = S.card
    rw [hVm_top, finrank_top, Module.finrank_pi, Fintype.card_coe]
  rw [hrange_eq] at hrn
  omega

/-! ### Main Proof Assembly -/

private theorem main_proof :
    ∀ d : ℕ, 5 ≤ d →
      ∃ Q : ℕ → MvPolynomial (degreeMonomials d) ℂ,
        (∀ n : ℕ, Q n ≠ 0 ∧ ∃ k : ℕ, (Q n).IsHomogeneous k) ∧
        (∃ F : MvPolynomial (Fin 4) ℂ,
          F.IsHomogeneous d ∧ ∀ n : ℕ, MvPolynomial.eval (coeffVec d F) (Q n) ≠ 0) ∧
        ∀ F : MvPolynomial (Fin 4) ℂ,
          F.IsHomogeneous d →
          (∀ n : ℕ, MvPolynomial.eval (coeffVec d F) (Q n) ≠ 0) →
          IsSmoothHypersurface d F ∧
          ∀ m : ℕ, 3 ≤ m → m ≤ d - 1 →
            Nat.choose (m + 3) 3 - 1 < completeIntersectionGenus d m ∧
            ∀ G : MvPolynomial (Fin 4) ℂ,
              IsSmoothHypersurface m G →
              (∀ S : Finset (Projectivization ℂ (Fin 4 → ℂ)),
                (∀ p ∈ S, IsNode F G p) → S.card ≤ Nat.choose (m + 3) 3 - 1) ∧
              (∀ S : Finset (Projectivization ℂ (Fin 4 → ℂ)),
                (∀ p ∈ S, IsSingularPoint F G p) → S.card ≤ Nat.choose (m + 3) 3 - 1) := by
  intro d hd
  obtain ⟨Q, hQ_prop, hQ_nonempty, hQ_ind⟩ := exists_very_general_family d
  refine ⟨Q, hQ_prop, hQ_nonempty, fun F hF_hom hF_avoid => ?_⟩
  obtain ⟨hc0, hF_ind⟩ := hQ_ind F hF_hom hF_avoid
  refine ⟨very_general_isSmooth (by omega) hF_hom hc0 hF_ind, fun m hm1 hm2 => ?_⟩
  refine ⟨choose_sub_one_lt_genus d m hd hm1 hm2, fun G hG => ?_⟩
  have hsing : ∀ S : Finset (Projectivization ℂ (Fin 4 → ℂ)),
      (∀ p ∈ S, IsSingularPoint F G p) → S.card ≤ Nat.choose (m + 3) 3 - 1 :=
    fun S hS => singular_points_bound (by omega) hF_hom hc0 hF_ind hG S hS
  exact ⟨fun S hS => hsing S (fun p hp => (hS p hp).1), hsing⟩

end MO327539Proof

theorem OMA.solution : type_of% @OMA.S_mo_327539.main := by
  exact MO327539Proof.main_proof
