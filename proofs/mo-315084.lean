import OMAStatements.S_mo_315084

/-!
Complete proof of `OMA.S_mo_315084.main` (MathOverflow 315084: quadratic base change of
Ohtani-Blondeau `SL_2(ℤ_p)` Galois realizations over `ℚ(μ_{p^∞})`).

Credit: @chenyangsu (incorporating the community blueprint from @ihor-sokoliuk, desk note #748082)
-/

namespace OMA.P_mo_315084

open OMA.S_mo_315084

noncomputable section

/-! ## Section 1: Elementary transvections and absence of index-2 quotients in `SL_2` -/

private lemma upperTransvection_mul {R : Type} [CommRing R] (s t : R) :
    upperTransvection s * upperTransvection t = upperTransvection (s + t) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [upperTransvection, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma lowerTransvection_mul {R : Type} [CommRing R] (s t : R) :
    lowerTransvection s * lowerTransvection t = lowerTransvection (s + t) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [lowerTransvection, Matrix.mul_apply, Fin.sum_univ_two]

private lemma upperTransvection_zero {R : Type} [CommRing R] :
    upperTransvection (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperTransvection]

private lemma lowerTransvection_zero {R : Type} [CommRing R] :
    lowerTransvection (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerTransvection]

private lemma upperTransvection_inv {R : Type} [CommRing R] (t : R) :
    (upperTransvection t)⁻¹ = upperTransvection (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [upperTransvection_mul, add_neg_cancel, upperTransvection_zero]

private lemma lowerTransvection_inv {R : Type} [CommRing R] (t : R) :
    (lowerTransvection t)⁻¹ = lowerTransvection (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [lowerTransvection_mul, add_neg_cancel, lowerTransvection_zero]

private lemma upperTransvection_mem_closure {R : Type} [CommRing R] (t : R) :
    upperTransvection t ∈ Subgroup.closure (transvectionSet R) :=
  Subgroup.subset_closure (Or.inl ⟨t, rfl⟩)

private lemma lowerTransvection_mem_closure {R : Type} [CommRing R] (t : R) :
    lowerTransvection t ∈ Subgroup.closure (transvectionSet R) :=
  Subgroup.subset_closure (Or.inr ⟨t, rfl⟩)

private def weylSL {R : Type} [CommRing R] (u : Rˣ) : Matrix.SpecialLinearGroup (Fin 2) R :=
  upperTransvection (u : R) * lowerTransvection (-((u⁻¹ : Rˣ) : R)) * upperTransvection (u : R)

private lemma weylSL_mem_closure {R : Type} [CommRing R] (u : Rˣ) :
    weylSL u ∈ Subgroup.closure (transvectionSet R) :=
  Subgroup.mul_mem _
    (Subgroup.mul_mem _ (upperTransvection_mem_closure _) (lowerTransvection_mem_closure _))
    (upperTransvection_mem_closure _)

private lemma weylSL_coe {R : Type} [CommRing R] (u : Rˣ) :
    (weylSL u : Matrix (Fin 2) (Fin 2) R) = !![0, (u : R); -((u⁻¹ : Rˣ) : R), 0] := by
  ext i j
  simp only [weylSL, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [upperTransvection, lowerTransvection, Matrix.mul_apply, Fin.sum_univ_two]

private def diagSL {R : Type} [CommRing R] (u : Rˣ) : Matrix.SpecialLinearGroup (Fin 2) R :=
  weylSL u * weylSL (-1 : Rˣ)

private lemma diagSL_mem_closure {R : Type} [CommRing R] (u : Rˣ) :
    diagSL u ∈ Subgroup.closure (transvectionSet R) :=
  Subgroup.mul_mem _ (weylSL_mem_closure u) (weylSL_mem_closure (-1 : Rˣ))

private lemma diagSL_coe {R : Type} [CommRing R] (u : Rˣ) :
    (diagSL u : Matrix (Fin 2) (Fin 2) R) = !![(u : R), 0; 0, ((u⁻¹ : Rˣ) : R)] := by
  ext i j
  simp only [diagSL, Matrix.SpecialLinearGroup.coe_mul, weylSL_coe]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl2_mem_closure_of_isUnit_00 {R : Type} [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) (ha : IsUnit (A 0 0)) :
    A ∈ Subgroup.closure (transvectionSet R) := by
  let u : Rˣ := ha.unit
  have hu_eq : (u : R) = A 0 0 := ha.unit_spec
  have hmul : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have h := A.prop
    rw [Matrix.det_fin_two] at h
    exact h
  have hA_eq : A = lowerTransvection (A 1 0 * ((u⁻¹ : Rˣ) : R)) * diagSL u *
      upperTransvection (((u⁻¹ : Rˣ) : R) * A 0 1) := by
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_mul, diagSL_coe]
    fin_cases i <;> fin_cases j
    · simp [lowerTransvection, upperTransvection, Matrix.mul_apply, Fin.sum_univ_two]
      exact hu_eq.symm
    · simp [lowerTransvection, upperTransvection, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [lowerTransvection, upperTransvection, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [lowerTransvection, upperTransvection, Matrix.mul_apply, Fin.sum_univ_two]
      rw [← hu_eq] at hdet
      linear_combination ((u⁻¹ : Rˣ) : R) * hdet - A 1 1 * hmul
  rw [hA_eq]
  exact Subgroup.mul_mem _
    (Subgroup.mul_mem _ (lowerTransvection_mem_closure _) (diagSL_mem_closure u))
    (upperTransvection_mem_closure _)

private lemma sl2_closure_transvections (R : Type) [CommRing R] [IsLocalRing R] :
    Subgroup.closure (transvectionSet R) = ⊤ := by
  rw [eq_top_iff]
  intro A _
  have hdet : A 0 0 * A 1 1 + (-(A 0 1 * A 1 0)) = 1 := by
    have h := A.prop
    rw [Matrix.det_fin_two] at h
    linear_combination h
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hdet with h1 | h2
  · exact sl2_mem_closure_of_isUnit_00 A (isUnit_of_mul_isUnit_left h1)
  · have hbc : IsUnit (A 0 1 * A 1 0) := by
      rcases h2 with ⟨w, hw⟩
      exact ⟨-w, by simpa using congr_arg Neg.neg hw⟩
    have hc : IsUnit (A 1 0) :=
      isUnit_of_mul_isUnit_right hbc
    let B : Matrix.SpecialLinearGroup (Fin 2) R := weylSL 1 * A
    have hB00 : B 0 0 = A 1 0 := by
      change ((weylSL (1 : Rˣ) * A : Matrix.SpecialLinearGroup (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R) 0 0 = A 1 0
      rw [Matrix.SpecialLinearGroup.coe_mul, weylSL_coe]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hB : B ∈ Subgroup.closure (transvectionSet R) :=
      sl2_mem_closure_of_isUnit_00 B (hB00.symm ▸ hc)
    have hA : A = (weylSL 1)⁻¹ * B := by simp [B]
    rw [hA]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (weylSL_mem_closure 1)) hB

private lemma sl2_transvection_is_square {R : Type} [CommRing R] (h2 : IsUnit (2 : R))
    (g : Matrix.SpecialLinearGroup (Fin 2) R) (hg : g ∈ transvectionSet R) :
    ∃ h : Matrix.SpecialLinearGroup (Fin 2) R, h * h = g := by
  let i2 : R := ((h2.unit⁻¹ : Rˣ) : R)
  have h2i2 : i2 + i2 = 1 := by
    have hmul : (2 : R) * i2 = 1 := by
      change (h2.unit : R) * ((h2.unit⁻¹ : Rˣ) : R) = 1
      exact Units.mul_inv h2.unit
    linear_combination hmul
  rcases hg with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · refine ⟨upperTransvection (i2 * t), ?_⟩
    rw [upperTransvection_mul]
    congr 1
    linear_combination t * h2i2
  · refine ⟨lowerTransvection (i2 * t), ?_⟩
    rw [lowerTransvection_mul]
    congr 1
    linear_combination t * h2i2

private lemma sl2_hom_eq_one_of_sq_eq_one {R : Type} [CommRing R] [IsLocalRing R]
    (h2 : IsUnit (2 : R)) {G : Type} [Group G] (hG : ∀ x : G, x * x = 1)
    (φ : Matrix.SpecialLinearGroup (Fin 2) R →* G) : φ = 1 := by
  have hker : Subgroup.closure (transvectionSet R) ≤ φ.ker := by
    rw [Subgroup.closure_le]
    intro g hg
    obtain ⟨h, rfl⟩ := sl2_transvection_is_square h2 g hg
    change φ (h * h) = 1
    rw [map_mul]
    exact hG (φ h)
  rw [sl2_closure_transvections R, top_le_iff] at hker
  ext g
  have : g ∈ φ.ker := hker.symm ▸ Subgroup.mem_top g
  exact this

private lemma sl2_hom_eq_one_of_card_two {R : Type} [CommRing R] [IsLocalRing R]
    (h2 : IsUnit (2 : R)) {G : Type} [Group G] (hcard : Nat.card G = 2)
    (φ : Matrix.SpecialLinearGroup (Fin 2) R →* G) : φ = 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype G := Fintype.ofFinite G
  have hfcard : Fintype.card G = 2 := by rwa [← Nat.card_eq_fintype_card]
  refine sl2_hom_eq_one_of_sq_eq_one h2 (fun x => ?_) φ
  have hpow : x ^ Fintype.card G = 1 := pow_card_eq_one
  rw [hfcard, sq] at hpow
  exact hpow

private lemma sl2_no_index_two {R : Type} [CommRing R] [IsLocalRing R]
    (h2 : IsUnit (2 : R)) (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) R)) :
    H.index ≠ 2 := by
  intro hidx
  obtain ⟨a, ha⟩ := Subgroup.index_eq_two_iff.mp hidx
  have hsq : ∀ x : Matrix.SpecialLinearGroup (Fin 2) R, x * x ∈ H := by
    intro x
    by_cases hx : x ∈ H
    · exact H.mul_mem hx hx
    · have hxa : x * a ∈ H := by
        rcases ha x with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1
        · exact absurd h1 hx
      have hxinv : x⁻¹ ∉ H := fun h => hx (by simpa using H.inv_mem h)
      have hxia : x⁻¹ * a ∈ H := by
        rcases ha x⁻¹ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1
        · exact absurd h1 hxinv
      have hprod : (x * a) * (x⁻¹ * a)⁻¹ ∈ H := H.mul_mem hxa (H.inv_mem hxia)
      simpa [mul_assoc] using hprod
  have hle : Subgroup.closure (transvectionSet R) ≤ H := by
    rw [Subgroup.closure_le]
    intro g hg
    obtain ⟨h, rfl⟩ := sl2_transvection_is_square h2 g hg
    exact hsq h
  rw [sl2_closure_transvections R, top_le_iff] at hle
  rw [hle, Subgroup.index_top] at hidx
  omega

private lemma sl2_commutator_eq_top {R : Type} [CommRing R] [IsLocalRing R]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) :
    commutator (Matrix.SpecialLinearGroup (Fin 2) R) = ⊤ := by
  let u2 : Rˣ := h2.unit
  let i3 : R := ((h3.unit⁻¹ : Rˣ) : R)
  have hu2_eq : (u2 : R) = 2 := h2.unit_spec
  have hu2_inv : (u2 : R) * ((u2⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u2
  have h3i3 : (3 : R) * i3 = 1 := by
    change (h3.unit : R) * ((h3.unit⁻¹ : Rˣ) : R) = 1
    exact Units.mul_inv h3.unit
  have hdiag_inv : (diagSL u2)⁻¹ = diagSL u2⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_mul, diagSL_coe]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hconj_upper : ∀ s : R,
      diagSL u2 * upperTransvection s * (diagSL u2)⁻¹ * (upperTransvection s)⁻¹ =
      upperTransvection (3 * s) := by
    intro s
    rw [hdiag_inv, upperTransvection_inv]
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_mul, diagSL_coe]
    fin_cases i <;> fin_cases j <;>
      simp [upperTransvection, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hu2_eq]
    ring
  have hconj_lower : ∀ s : R,
      (diagSL u2)⁻¹ * lowerTransvection s * diagSL u2 * (lowerTransvection s)⁻¹ =
      lowerTransvection (3 * s) := by
    intro s
    rw [hdiag_inv, lowerTransvection_inv]
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_mul, diagSL_coe]
    fin_cases i <;> fin_cases j <;>
      simp [lowerTransvection, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hu2_eq]
    ring
  have hle : Subgroup.closure (transvectionSet R) ≤
      commutator (Matrix.SpecialLinearGroup (Fin 2) R) := by
    rw [Subgroup.closure_le]
    intro g hg
    rw [commutator, Subgroup.commutator_def]
    rcases hg with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · refine Subgroup.subset_closure ⟨diagSL u2, Subgroup.mem_top _,
        upperTransvection (i3 * t), Subgroup.mem_top _, ?_⟩
      change diagSL u2 * upperTransvection (i3 * t) * (diagSL u2)⁻¹ *
        (upperTransvection (i3 * t))⁻¹ = upperTransvection t
      rw [hconj_upper (i3 * t)]
      congr 1
      linear_combination t * h3i3
    · refine Subgroup.subset_closure ⟨(diagSL u2)⁻¹, Subgroup.mem_top _,
        lowerTransvection (i3 * t), Subgroup.mem_top _, ?_⟩
      change (diagSL u2)⁻¹ * lowerTransvection (i3 * t) * ((diagSL u2)⁻¹)⁻¹ *
        (lowerTransvection (i3 * t))⁻¹ = lowerTransvection t
      rw [inv_inv, hconj_lower (i3 * t)]
      congr 1
      linear_combination t * h3i3
  rw [sl2_closure_transvections R] at hle
  exact top_le_iff.mp hle

private lemma padicInt_isUnit_of_not_dvd {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
    (hndvd : ¬ p ∣ n) : IsUnit (n : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact (hp.out.coprime_iff_not_dvd).mpr hndvd

private lemma padicInt_isUnit_two {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    IsUnit (2 : ℤ_[p]) := by
  have hndvd : ¬ p ∣ 2 := by
    intro h
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h
    have h2le : 2 ≤ p := hp.out.two_le
    omega
  simpa using padicInt_isUnit_of_not_dvd (p := p) (n := 2) hndvd

private lemma padicInt_isUnit_three {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    IsUnit (3 : ℤ_[p]) := by
  have hndvd : ¬ p ∣ 3 := by
    intro h
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) h
    omega
  simpa using padicInt_isUnit_of_not_dvd (p := p) (n := 3) hndvd

private lemma part1_main :
    (∀ (R : Type) [CommRing R] [IsLocalRing R],
      Subgroup.closure (transvectionSet R) = ⊤ ∧
      (IsUnit (2 : R) →
        (∀ g ∈ transvectionSet R, ∃ h : Matrix.SpecialLinearGroup (Fin 2) R, h * h = g) ∧
        (∀ (G : Type) [Group G], (∀ x : G, x * x = 1) →
          ∀ φ : Matrix.SpecialLinearGroup (Fin 2) R →* G, φ = 1) ∧
        (∀ (G : Type) [Group G], Nat.card G = 2 →
          ∀ φ : Matrix.SpecialLinearGroup (Fin 2) R →* G, φ = 1) ∧
        (∀ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) R), H.index ≠ 2)) ∧
      (IsUnit (2 : R) → IsUnit (3 : R) →
        commutator (Matrix.SpecialLinearGroup (Fin 2) R) = ⊤)) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      IsUnit (2 : ℤ_[p]) ∧
      Subgroup.closure (transvectionSet ℤ_[p]) = ⊤ ∧
      (∀ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ_[p]), H.index ≠ 2) ∧
      (∀ (G : Type) [Group G], Nat.card G = 2 →
        ∀ φ : Matrix.SpecialLinearGroup (Fin 2) ℤ_[p] →* G, φ = 1) ∧
      (5 ≤ p → commutator (Matrix.SpecialLinearGroup (Fin 2) ℤ_[p]) = ⊤)) ∧
    (∀ p ∈ ohtaniBlondeauPrimes, p.Prime ∧ p ≠ 2 ∧ 5 ≤ p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _
    refine ⟨sl2_closure_transvections R, fun h2 => ⟨?_, ?_, ?_, ?_⟩, fun h2 h3 => ?_⟩
    · exact fun g hg => sl2_transvection_is_square h2 g hg
    · intro G _ hG φ
      exact sl2_hom_eq_one_of_sq_eq_one h2 hG φ
    · intro G _ hcard φ
      exact sl2_hom_eq_one_of_card_two h2 hcard φ
    · exact sl2_no_index_two h2
    · exact sl2_commutator_eq_top h2 h3
  · intro p _ hp2
    have h2 : IsUnit (2 : ℤ_[p]) := padicInt_isUnit_two hp2
    refine ⟨h2, sl2_closure_transvections ℤ_[p], sl2_no_index_two h2, ?_, fun hp5 => ?_⟩
    · intro G _ hcard φ
      exact sl2_hom_eq_one_of_card_two h2 hcard φ
    · exact sl2_commutator_eq_top h2 (padicInt_isUnit_three hp5)
  · intro p hp
    simp only [ohtaniBlondeauPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num

/-! ## Section 2: General infinite Galois base change and ramification survival -/

private lemma compositumRestrictHom_apply_val {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (E K : IntermediateField F Ω) [Normal F E]
    (σ : compositumOverRight E K ≃ₐ[K] compositumOverRight E K) (x : E) :
    ((compositumRestrictHom E K σ x : E) : Ω) = (σ (embLeftToCompositum E K x) : Ω) :=
  AlgHom.restrictNormal_commutes
    ((((compositumOverRight E K).val.restrictScalars F).comp
      (σ.toAlgHom.restrictScalars F)).comp (embLeftToCompositum E K)) E x

private lemma embLeftToCompositum_compositumRestrictHom {F Ω : Type} [Field F] [Field Ω]
    [Algebra F Ω] (E K : IntermediateField F Ω) [Normal F E]
    (σ : compositumOverRight E K ≃ₐ[K] compositumOverRight E K) (x : E) :
    embLeftToCompositum E K (compositumRestrictHom E K σ x) = σ (embLeftToCompositum E K x) :=
  Subtype.ext (compositumRestrictHom_apply_val E K σ x)

private lemma compositumOverRight_eq_adjoin {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (E K : IntermediateField F Ω) :
    compositumOverRight E K = IntermediateField.adjoin K (E : Set Ω) := by
  apply le_antisymm
  · rw [compositumOverRight, IntermediateField.extendScalars_le_iff]
    refine sup_le ?_ ?_
    · intro x hx
      exact IntermediateField.subset_adjoin K (E : Set Ω) hx
    · intro x hx
      exact (IntermediateField.adjoin K (E : Set Ω)).algebraMap_mem ⟨x, hx⟩
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact (le_sup_left : E ≤ E ⊔ K) hx

private lemma compositum_isGalois {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (E K : IntermediateField F Ω) [IsGalois F E] :
    IsGalois K (compositumOverRight E K) := by
  have hM : compositumOverRight E K = IntermediateField.adjoin K (E : Set Ω) :=
    compositumOverRight_eq_adjoin E K
  let eM : compositumOverRight E K ≃ₐ[K] IntermediateField.adjoin K (E : Set Ω) :=
    IntermediateField.equivOfEq hM
  have : Algebra.IsSeparable K (IntermediateField.adjoin K (E : Set Ω)) := by
    rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
    intro x hx
    have hsepE : (minpoly F (⟨x, hx⟩ : E)).Separable := IsGalois.separable (E := E) F ⟨x, hx⟩
    have hsepF : (minpoly F x).Separable := by
      have hmeq : minpoly F x = minpoly F (⟨x, hx⟩ : E) :=
        minpoly.algHom_eq E.val E.val.injective ⟨x, hx⟩
      rw [hmeq]
      exact hsepE
    have hsepMap : ((minpoly F x).map (algebraMap F K)).Separable := hsepF.map
    have hdvd : minpoly K x ∣ (minpoly F x).map (algebraMap F K) := by
      refine minpoly.dvd K x ?_
      rw [Polynomial.aeval_map_algebraMap]
      exact minpoly.aeval F x
    exact hsepMap.of_dvd hdvd
  have : Algebra.IsSeparable K (compositumOverRight E K) := by
    refine ⟨fun x => ?_⟩
    change (minpoly K x).Separable
    have hmeq : minpoly K (eM x) = minpoly K x :=
      minpoly.algHom_eq eM.toAlgHom eM.injective x
    rw [← hmeq]
    exact Algebra.IsSeparable.isSeparable K (eM x)
  have hnorm : Normal K (compositumOverRight E K) := by
    refine { toIsAlgebraic := inferInstance, splits' := fun z => ?_ }
    have hz_mem : (z : Ω) ∈ IntermediateField.adjoin K (E : Set Ω) := by
      rw [← hM]; exact z.2
    have hsplits := IntermediateField.splits_of_mem_adjoin (F := K) (K := Ω)
      (L := compositumOverRight E K) (S := (E : Set Ω)) ?_ hz_mem
    · have hmeq : minpoly K (z : Ω) = minpoly K z :=
        minpoly.algHom_eq (compositumOverRight E K).val
          (compositumOverRight E K).val.injective z
      rwa [hmeq] at hsplits
    · intro x hx
      have hintE : IsIntegral F (⟨x, hx⟩ : E) := IsGalois.integral (E := E) F ⟨x, hx⟩
      have hintF : IsIntegral F x := by
        simpa using hintE.map E.val
      have hintK : IsIntegral K x := hintF.tower_top
      have hsplitE : ((minpoly F (⟨x, hx⟩ : E)).map (algebraMap F E)).Splits :=
        IsGalois.splits (E := E) F ⟨x, hx⟩
      have hminEq : minpoly F (⟨x, hx⟩ : E) = minpoly F x :=
        (minpoly.algHom_eq E.val E.val.injective ⟨x, hx⟩).symm
      rw [hminEq] at hsplitE
      have hsplitM : ((minpoly F x).map (algebraMap F (compositumOverRight E K))).Splits := by
        have hcomp : algebraMap F (compositumOverRight E K) =
            (embLeftToCompositum E K).toRingHom.comp (algebraMap F E) := by
          ext a; rfl
        rw [hcomp, ← Polynomial.map_map]
        exact hsplitE.map (embLeftToCompositum E K).toRingHom
      have hdvd : minpoly K x ∣ (minpoly F x).map (algebraMap F K) := by
        refine minpoly.dvd K x ?_
        rw [Polynomial.aeval_map_algebraMap]
        exact minpoly.aeval F x
      have hdvdM : (minpoly K x).map (algebraMap K (compositumOverRight E K)) ∣
          (minpoly F x).map (algebraMap F (compositumOverRight E K)) := by
        have hcomp : algebraMap F (compositumOverRight E K) =
            (algebraMap K (compositumOverRight E K)).comp (algebraMap F K) := by
          ext a; rfl
        rw [hcomp, ← Polynomial.map_map]
        exact Polynomial.map_dvd (algebraMap K (compositumOverRight E K)) hdvd
      have hne : (minpoly F x).map (algebraMap F (compositumOverRight E K)) ≠ 0 :=
        Polynomial.map_ne_zero (minpoly.ne_zero hintF)
      exact ⟨hintK, hsplitM.of_dvd hne hdvdM⟩
  exact ⟨⟩

private lemma compositumRestrictHom_injective {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (E K : IntermediateField F Ω) [Normal F E] :
    Function.Injective (compositumRestrictHom E K) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have hfixE : ∀ x : E, (σ (embLeftToCompositum E K x) : Ω) = x.1 := by
    intro x
    rw [← compositumRestrictHom_apply_val E K σ x, hσ]
    rfl
  let Fix : IntermediateField K (compositumOverRight E K) :=
    IntermediateField.fixedField (Subgroup.closure ({σ} : Set _))
  let FixΩ : IntermediateField F Ω :=
    (Fix.map (compositumOverRight E K).val).restrictScalars F
  have hE_le : E ≤ FixΩ := by
    intro x hx
    refine ⟨embLeftToCompositum E K ⟨x, hx⟩, ?_, rfl⟩
    change embLeftToCompositum E K ⟨x, hx⟩ ∈
      IntermediateField.fixedField (Subgroup.closure ({σ} : Set _))
    rw [IntermediateField.mem_fixedField_iff]
    intro τ hτ
    induction hτ using Subgroup.closure_induction with
    | mem g hg =>
      simp only [Set.mem_singleton_iff] at hg
      subst hg
      exact Subtype.ext (hfixE ⟨x, hx⟩)
    | one => rfl
    | mul a b _ _ ha hb =>
      change a (b _) = _
      rw [hb, ha]
    | inv a _ ha =>
      have h1 := congr_arg a.symm ha
      simpa using h1.symm
  have hK_le : K ≤ FixΩ := by
    intro y hy
    refine ⟨algebraMap K (compositumOverRight E K) ⟨y, hy⟩, Fix.algebraMap_mem ⟨y, hy⟩, rfl⟩
  have hsup : E ⊔ K ≤ FixΩ := sup_le hE_le hK_le
  ext z
  have hz : (z : Ω) ∈ FixΩ := hsup z.2
  rcases hz with ⟨w, hw, hwz⟩
  have hweq : w = z := Subtype.ext hwz
  subst hweq
  have hσ_mem : σ ∈ Subgroup.closure ({σ} : Set _) := Subgroup.subset_closure rfl
  have hfixz : σ w = w := (IntermediateField.mem_fixedField_iff _ _).mp hw σ hσ_mem
  exact congr_arg Subtype.val hfixz

open scoped Topology in
private lemma compositumRestrictHom_continuous {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (E K : IntermediateField F Ω) [IsGalois F E] :
    Continuous (compositumRestrictHom E K) := by
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro U hU
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  rcases hU with ⟨L, hLfin, hLU⟩
  have : FiniteDimensional F L := hLfin
  let b := Module.finBasis F L
  let S : Set (compositumOverRight E K) :=
    Set.range (fun i => embLeftToCompositum E K (b i : E))
  let L' : IntermediateField K (compositumOverRight E K) := IntermediateField.adjoin K S
  have hSfin : S.Finite := Set.finite_range _
  have : Finite S := hSfin.to_subtype
  have hSint : ∀ y ∈ S, IsIntegral K y := by
    rintro _ ⟨i, rfl⟩
    have hintF : IsIntegral F (b i : E) := IsGalois.integral F (b i : E)
    have hintM : IsIntegral F (embLeftToCompositum E K (b i : E)) :=
      hintF.map (embLeftToCompositum E K)
    exact hintM.tower_top
  have : FiniteDimensional K L' :=
    IntermediateField.finiteDimensional_adjoin hSint
  apply mem_nhds_iff.mpr
  refine ⟨(L'.fixingSubgroup : Set _), ?_, L'.fixingSubgroup_isOpen, L'.fixingSubgroup.one_mem⟩
  intro σ hσ
  apply hLU
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hfix_basis : ∀ i, compositumRestrictHom E K σ (b i : E) = (b i : E) := by
    intro i
    have hbi : embLeftToCompositum E K (b i : E) ∈ L' :=
      IntermediateField.subset_adjoin K S ⟨i, rfl⟩
    have hfix : σ (embLeftToCompositum E K (b i : E)) = embLeftToCompositum E K (b i : E) :=
      (IntermediateField.mem_fixingSubgroup_iff L' σ).mp hσ _ hbi
    apply Subtype.ext
    rw [compositumRestrictHom_apply_val, hfix]
    rfl
  have hrepr := b.sum_repr ⟨x, hx⟩
  have hx_eq : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : E) := by
    have := congr_arg Subtype.val hrepr
    simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this.symm
  rw [hx_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hfix_basis i]

private lemma compositumRestrictHom_surjective_of_inf_eq_bot {F Ω : Type} [Field F] [Field Ω]
    [Algebra F Ω] (E K : IntermediateField F Ω) [IsGalois F E] (hinf : E ⊓ K = ⊥) :
    Function.Surjective (compositumRestrictHom E K) := by
  have : IsGalois K (compositumOverRight E K) := compositum_isGalois E K
  have : CompactSpace (compositumOverRight E K ≃ₐ[K] compositumOverRight E K) := inferInstance
  have : Algebra.IsIntegral F E := inferInstance
  have : T2Space (E ≃ₐ[F] E) := krullTopology_t2
  let H : Subgroup (E ≃ₐ[F] E) := (compositumRestrictHom E K).range
  have hH_closed : IsClosed (H : Set (E ≃ₐ[F] E)) := by
    have hEq : (H : Set (E ≃ₐ[F] E)) = compositumRestrictHom E K '' Set.univ := by
      ext τ; simp [H]
    rw [hEq]
    exact (isCompact_univ.image (compositumRestrictHom_continuous E K)).isClosed
  let Hcl : ClosedSubgroup (E ≃ₐ[F] E) := ⟨H, hH_closed⟩
  have hfix : IntermediateField.fixedField Hcl.1 = (⊥ : IntermediateField F E) := by
    apply le_antisymm
    · intro x hx
      rw [IntermediateField.mem_fixedField_iff] at hx
      have hfixM : ∀ σ : compositumOverRight E K ≃ₐ[K] compositumOverRight E K,
          σ (embLeftToCompositum E K x) = embLeftToCompositum E K x := by
        intro σ
        rw [← embLeftToCompositum_compositumRestrictHom]
        have hτ : compositumRestrictHom E K σ x = x :=
          hx (compositumRestrictHom E K σ) ⟨σ, rfl⟩
        rw [hτ]
      have hmemBotM : embLeftToCompositum E K x ∈ (⊥ : IntermediateField K (compositumOverRight E K)) :=
        (InfiniteGalois.mem_bot_iff_fixed (embLeftToCompositum E K x)).mpr hfixM
      rcases IntermediateField.mem_bot.mp hmemBotM with ⟨y, hy⟩
      have hxK : (x : Ω) ∈ K := by
        have : (y : Ω) = (x : Ω) := congr_arg Subtype.val hy
        rw [← this]
        exact y.2
      have hxInf : (x : Ω) ∈ E ⊓ K := ⟨x.2, hxK⟩
      rw [hinf] at hxInf
      rcases IntermediateField.mem_bot.mp hxInf with ⟨a, ha⟩
      exact IntermediateField.mem_bot.mpr ⟨a, Subtype.ext ha⟩
    · exact bot_le
  have hHtop : H = ⊤ := by
    have h1 := InfiniteGalois.fixingSubgroup_fixedField Hcl
    rw [hfix, IntermediateField.fixingSubgroup_bot] at h1
    exact h1.symm
  intro τ
  have hmem : τ ∈ H := hHtop.symm ▸ Subgroup.mem_top τ
  exact hmem

private lemma compositumRestrictHom_continuousMulEquiv_of_inf_eq_bot {F Ω : Type} [Field F]
    [Field Ω] [Algebra F Ω] (E K : IntermediateField F Ω) [IsGalois F E] (hinf : E ⊓ K = ⊥) :
    ∃ e : (compositumOverRight E K ≃ₐ[K] compositumOverRight E K) ≃ₜ* (E ≃ₐ[F] E),
      ∀ σ, e σ = compositumRestrictHom E K σ := by
  have : IsGalois K (compositumOverRight E K) := compositum_isGalois E K
  have : CompactSpace (compositumOverRight E K ≃ₐ[K] compositumOverRight E K) := inferInstance
  have : Algebra.IsIntegral F E := inferInstance
  have : T2Space (E ≃ₐ[F] E) := krullTopology_t2
  let eMul : (compositumOverRight E K ≃ₐ[K] compositumOverRight E K) ≃* (E ≃ₐ[F] E) :=
    MulEquiv.ofBijective (compositumRestrictHom E K)
      ⟨compositumRestrictHom_injective E K, compositumRestrictHom_surjective_of_inf_eq_bot E K hinf⟩
  have hcont : Continuous eMul := compositumRestrictHom_continuous E K
  let hHomeo := hcont.homeoOfEquivCompactToT2 (f := eMul.toEquiv)
  refine ⟨{ toMulEquiv := eMul
            continuous_toFun := hcont
            continuous_invFun := hHomeo.continuous_invFun }, fun _ => rfl⟩

private lemma linearDisjoint_of_isGalois_of_inf_eq_bot {F Ω : Type} [Field F] [Field Ω]
    [Algebra F Ω] (E K : IntermediateField F Ω) [IsGalois F E] (hinf : E ⊓ K = ⊥) :
    E.LinearDisjoint K := by
  apply IntermediateField.LinearDisjoint.symm
  let b := Module.Basis.ofVectorSpace F K
  apply IntermediateField.LinearDisjoint.of_basis_left b
  rw [linearIndependent_iff]
  by_contra hnot
  push Not at hnot
  have hex : ∃ n : ℕ, ∃ f : Module.Basis.ofVectorSpaceIndex F K →₀ E,
      f ≠ 0 ∧ f.support.card = n ∧
      Finsupp.linearCombination E (K.val ∘ b) f = 0 := by
    rcases hnot with ⟨f, hsum, hne⟩
    exact ⟨f.support.card, f, hne, rfl, hsum⟩
  classical
  let n₀ := Nat.find hex
  obtain ⟨f, hf_ne, hf_card, hf_sum⟩ := Nat.find_spec hex
  have hsupp_ne : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf_ne
  obtain ⟨i₀, hi₀⟩ := hsupp_ne
  have hfi₀ : f i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
  let g : Module.Basis.ofVectorSpaceIndex F K →₀ E := (f i₀)⁻¹ • f
  have hg_i0 : g i₀ = 1 := by
    simp [g, inv_mul_cancel₀ hfi₀]
  have hg_supp : g.support = f.support := by
    ext i
    simp [g, Finsupp.mem_support_iff, hfi₀]
  have hg_sum : Finsupp.linearCombination E (K.val ∘ b) g = 0 := by
    rw [map_smul, hf_sum, smul_zero]
  have hnot_all_F : ∃ i₁ ∈ g.support, g i₁ ∉ (⊥ : IntermediateField F E) := by
    by_contra hall
    push Not at hall
    have hcoeff : ∀ i, ∃ c : F, algebraMap F E c = g i := by
      intro i
      by_cases hi : i ∈ g.support
      · exact IntermediateField.mem_bot.mp (hall i hi)
      · refine ⟨0, ?_⟩
        rw [map_zero]
        exact (Finsupp.notMem_support_iff.mp hi).symm
    choose c hc using hcoeff
    let cF : Module.Basis.ofVectorSpaceIndex F K →₀ F :=
      Finsupp.onFinset g.support c fun i hci => by
        by_contra hni
        have h0 : g i = 0 := Finsupp.notMem_support_iff.mp hni
        rw [← hc i] at h0
        exact hci ((algebraMap F E).injective (h0.trans (map_zero _).symm))
    have hcF_sum : Finsupp.linearCombination F b cF = 0 := by
      apply Subtype.ext
      have h1 : (Finsupp.linearCombination F b cF : Ω) =
          Finsupp.linearCombination E (K.val ∘ b) g := by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
        have hsub : cF.support ⊆ g.support := Finsupp.support_onFinset_subset
        rw [Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun i _ => ?_
          change ((cF i • b i : K) : Ω) = (g i : Ω) * (b i : Ω)
          rw [SetLike.val_smul, Algebra.smul_def]
          have hci : cF i = c i := rfl
          rw [hci]
          have hgi : (g i : Ω) = algebraMap F Ω (c i) := by
            have := congr_arg Subtype.val (hc i)
            simpa using this.symm
          rw [hgi]
        · intro i _ hni
          have : cF i = 0 := Finsupp.notMem_support_iff.mp hni
          simp [this]
      rw [h1, hg_sum]
      rfl
    have hcF_zero : cF = 0 := (linearIndependent_iff.mp b.linearIndependent) cF hcF_sum
    have hc_i0 : c i₀ = 0 := by
      have := congr_fun (congr_arg DFunLike.coe hcF_zero) i₀
      simpa [cF] using this
    have hg_i0_zero : g i₀ = 0 := by
      rw [← hc i₀, hc_i0, map_zero]
    rw [hg_i0] at hg_i0_zero
    exact one_ne_zero hg_i0_zero
  obtain ⟨i₁, hi₁_supp, hi₁_notF⟩ := hnot_all_F
  have hnot_fixed : ¬ ∀ τ : E ≃ₐ[F] E, τ (g i₁) = g i₁ := by
    rwa [← InfiniteGalois.mem_bot_iff_fixed]
  push Not at hnot_fixed
  obtain ⟨τ, hτ⟩ := hnot_fixed
  obtain ⟨σ, hστ⟩ := compositumRestrictHom_surjective_of_inf_eq_bot E K hinf τ
  let gτ : Module.Basis.ofVectorSpaceIndex F K →₀ E := g.mapRange τ (map_zero τ)
  let h : Module.Basis.ofVectorSpaceIndex F K →₀ E := g - gτ
  have hgτ_sum : Finsupp.linearCombination E (K.val ∘ b) gτ = 0 := by
    have hM_sum : (∑ i ∈ g.support,
        embLeftToCompositum E K (g i) * algebraMap K (compositumOverRight E K) (b i)) = 0 := by
      apply Subtype.ext
      simpa [Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def,
        embLeftToCompositum] using hg_sum
    have hσ_sum := congr_arg σ hM_sum
    rw [map_zero, map_sum] at hσ_sum
    have hσ_val := congr_arg Subtype.val hσ_sum
    simp only [AddSubmonoidClass.coe_finsetSum, map_mul, AlgEquiv.commutes,
      ZeroMemClass.coe_zero] at hσ_val
    have hsupp_sub : gτ.support ⊆ g.support := Finsupp.support_mapRange
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_subset hsupp_sub]
    · rw [← hσ_val]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ((gτ i : E) : Ω) * (b i : Ω) =
        (σ (embLeftToCompositum E K (g i)) : Ω) * (b i : Ω)
      rw [← compositumRestrictHom_apply_val E K σ (g i), hστ]
      rfl
    · intro i _ hni
      have : gτ i = 0 := Finsupp.notMem_support_iff.mp hni
      simp [this]
  have hh_sum : Finsupp.linearCombination E (K.val ∘ b) h = 0 := by
    rw [map_sub, hg_sum, hgτ_sum, sub_zero]
  have hh_ne : h ≠ 0 := by
    intro h0
    have := congr_fun (congr_arg DFunLike.coe h0) i₁
    simp only [h, gτ, Finsupp.coe_sub, Pi.sub_apply, Finsupp.mapRange_apply, Finsupp.coe_zero,
      Pi.zero_apply, sub_eq_zero] at this
    exact hτ this.symm
  have hh_supp : h.support ⊆ g.support.erase i₀ := by
    intro i hi
    rw [Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · intro hieq
      rw [hieq] at hi
      have hhi0 : h i₀ = 0 := by
        simp [h, gτ, hg_i0]
      exact (Finsupp.mem_support_iff.mp hi) hhi0
    · by_contra hni
      have hgi : g i = 0 := Finsupp.notMem_support_iff.mp hni
      have hhi : h i = 0 := by
        simp [h, gτ, hgi]
      exact (Finsupp.mem_support_iff.mp hi) hhi
  have hh_lt : h.support.card < n₀ := by
    have hlt : (g.support.erase i₀).card < g.support.card :=
      Finset.card_erase_lt_of_mem (hg_supp.symm ▸ hi₀)
    have hle : h.support.card ≤ (g.support.erase i₀).card := Finset.card_le_card hh_supp
    have hge : g.support.card = n₀ := (congr_arg Finset.card hg_supp).trans hf_card
    omega
  exact Nat.find_min hex hh_lt ⟨h, hh_ne, rfl, hh_sum⟩

private lemma normal_of_finrank_eq_two {F L : Type} [Field F] [Field L] [Algebra F L]
    (hdim : Module.finrank F L = 2) : Normal F L := by
  have : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
  refine { toIsAlgebraic := Algebra.IsAlgebraic.of_finite F L, splits' := fun x => ?_ }
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hdeg_le : (minpoly F x).natDegree ≤ 2 := by
    have hd := IntermediateField.adjoin.finrank hint
    have hle : Module.finrank F (IntermediateField.adjoin F ({x} : Set L)) ≤ Module.finrank F L :=
      Submodule.finrank_le (IntermediateField.adjoin F ({x} : Set L)).toSubmodule
    omega
  set p : Polynomial L := (minpoly F x).map (algebraMap F L)
  have hp_deg : p.natDegree ≤ 2 := by
    simpa [p, Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective] using hdeg_le
  by_cases hp1 : p.natDegree ≤ 1
  · exact Polynomial.Splits.of_natDegree_le_one hp1
  · have hp2 : p.natDegree = 2 := by omega
    have hroot : p.IsRoot x := by
      simp only [p, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
      exact minpoly.aeval F x
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hq
      have : p.natDegree = 0 := by rw [hq]; simp
      omega
    have hx_ne : (Polynomial.X - Polynomial.C x : Polynomial L) ≠ 0 := Polynomial.X_sub_C_ne_zero x
    have hq_deg : q.natDegree = 1 := by
      have hdeg := congr_arg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul hx_ne hq_ne, Polynomial.natDegree_X_sub_C] at hdeg
      omega
    rw [hq]
    exact (Polynomial.Splits.X_sub_C x).mul
      (Polynomial.Splits.of_natDegree_le_one (by omega))

private lemma inf_eq_bot_of_finrank_le_two_of_no_card_two_quotient {F Ω : Type} [Field F]
    [Field Ω] [Algebra F Ω] (E K : IntermediateField F Ω) [IsGalois F E]
    (hKfin : FiniteDimensional F K) (hKdim : Module.finrank F K ≤ 2)
    (hno2 : ∀ (G : Type) [Group G], Nat.card G = 2 → ∀ φ : (E ≃ₐ[F] E) →* G, φ = 1) :
    E ⊓ K = ⊥ := by
  have : FiniteDimensional F K := hKfin
  let L_K : IntermediateField F K :=
    IntermediateField.comap K.val (E ⊓ K)
  let eLK : ↥(E ⊓ K) ≃ₐ[F] L_K :=
    { toFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have : FiniteDimensional F ↥(E ⊓ K) :=
    Module.Finite.equiv eLK.symm.toLinearEquiv
  have hdim_le : Module.finrank F ↥(E ⊓ K) ≤ 2 := by
    have hle : Module.finrank F L_K ≤ Module.finrank F K :=
      Submodule.finrank_le L_K.toSubmodule
    rw [eLK.toLinearEquiv.finrank_eq]
    omega
  have hdim_pos : 0 < Module.finrank F ↥(E ⊓ K) := Module.finrank_pos
  have hdim_ne_two : Module.finrank F ↥(E ⊓ K) ≠ 2 := by
    intro hdim2
    let L_E : IntermediateField F E := IntermediateField.comap E.val (E ⊓ K)
    let eLE : ↥(E ⊓ K) ≃ₐ[F] L_E :=
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
        invFun := fun x => ⟨x.1.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    have hdimLE : Module.finrank F L_E = 2 := by
      rw [← eLE.toLinearEquiv.finrank_eq, hdim2]
    have : FiniteDimensional F L_E := Module.finite_of_finrank_pos (by omega)
    have : Normal F L_E := normal_of_finrank_eq_two hdimLE
    have : Algebra.IsSeparable F L_E := Algebra.isSeparable_tower_bot_of_isSeparable F L_E E
    have : IsGalois F L_E := ⟨⟩
    have hcard : Nat.card (L_E ≃ₐ[F] L_E) = 2 := by
      rw [IsGalois.card_aut_eq_finrank F L_E, hdimLE]
    have hsurj : Function.Surjective (AlgEquiv.restrictNormalHom (F := F) (K₁ := E) L_E) :=
      AlgEquiv.restrictNormalHom_surjective E
    have htriv : AlgEquiv.restrictNormalHom (F := F) (K₁ := E) L_E = 1 :=
      hno2 (L_E ≃ₐ[F] L_E) hcard (AlgEquiv.restrictNormalHom L_E)
    have : Subsingleton (L_E ≃ₐ[F] L_E) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨σ, rfl⟩ := hsurj a
      obtain ⟨τ, rfl⟩ := hsurj b
      simp [htriv]
    have hcard1 : Nat.card (L_E ≃ₐ[F] L_E) = 1 := Nat.card_unique
    omega
  have hdim1 : Module.finrank F ↥(E ⊓ K) = 1 := by omega
  apply le_antisymm _ bot_le
  intro x hx
  have hsub : (⊥ : IntermediateField F ↥(E ⊓ K)).toSubmodule = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change Module.finrank F (⊥ : IntermediateField F ↥(E ⊓ K)) = Module.finrank F ↥(E ⊓ K)
    rw [IntermediateField.finrank_bot, hdim1]
  have hmem : (⟨x, hx⟩ : ↥(E ⊓ K)) ∈ (⊥ : IntermediateField F ↥(E ⊓ K)) := by
    change (⟨x, hx⟩ : ↥(E ⊓ K)) ∈ (⊥ : IntermediateField F ↥(E ⊓ K)).toSubmodule
    rw [hsub]
    trivial
  rcases IntermediateField.mem_bot.mp hmem with ⟨a, ha⟩
  exact IntermediateField.mem_bot.mpr ⟨a, congr_arg Subtype.val ha⟩

private lemma mem_comap_nonunits_iff {K L : Type} [Field K] [Field L]
    (V : ValuationSubring L) (f : K →+* L) (x : K) :
    x ∈ (V.comap f).nonunits ↔ f x ∈ V.nonunits := by
  have hchar : ∀ {M : Type} [Field M] (A : ValuationSubring M) (y : M),
      y ∈ A.nonunits ↔ y ∈ A ∧ (y = 0 ∨ y⁻¹ ∉ A) := by
    intro M _ A y
    constructor
    · intro hy
      refine ⟨A.nonunits_subset hy, ?_⟩
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      · right
        intro hyinv
        have hu : IsUnit (⟨y, A.nonunits_subset hy⟩ : A) :=
          isUnit_iff_exists_inv.mpr ⟨⟨y⁻¹, hyinv⟩, Subtype.ext (mul_inv_cancel₀ hy0)⟩
        have h1 : A.valuation y = 1 := (A.valuation_eq_one_iff ⟨y, A.nonunits_subset hy⟩).mp hu
        have hlt : A.valuation y < 1 := A.mem_nonunits_iff.mp hy
        exact (ne_of_lt hlt) h1
    · rintro ⟨hyA, hy0 | hyinv⟩
      · subst hy0
        exact A.nonunits.zero_mem
      · rw [A.mem_nonunits_iff]
        have hle : A.valuation y ≤ 1 := (A.valuation_le_one_iff y).mpr hyA
        refine lt_of_le_of_ne hle ?_
        intro heq
        have hu : IsUnit (⟨y, hyA⟩ : A) := (A.valuation_eq_one_iff ⟨y, hyA⟩).mpr heq
        obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
        have hy0 : y ≠ 0 := by
          intro h0
          rw [h0, A.valuation.map_zero] at heq
          exact zero_ne_one heq
        have hw_eq : (w : M) = y⁻¹ := by
          have hm : y * (w : M) = 1 := congr_arg Subtype.val hw
          calc (w : M) = y⁻¹ * (y * (w : M)) := by field_simp [hy0]
            _ = y⁻¹ * 1 := by rw [hm]
            _ = y⁻¹ := mul_one _
        exact hyinv (hw_eq ▸ w.2)
  rw [hchar (V.comap f) x, hchar V (f x)]
  simp only [ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

private lemma compositumRestrictHom_maps_inertia {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (E K : IntermediateField F Ω) [Normal F E]
    (V : ValuationSubring (compositumOverRight E K)) :
    Subgroup.map (compositumRestrictHom E K) (inertiaSubgroup K V) ≤
      inertiaSubgroup F (V.comap (embLeftToCompositum E K).toRingHom) := by
  rintro _ ⟨σ, hσ, rfl⟩
  let f := (embLeftToCompositum E K).toRingHom
  refine ⟨?_, ?_⟩
  · ext x
    change embLeftToCompositum E K (compositumRestrictHom E K σ x) ∈ V ↔
      embLeftToCompositum E K x ∈ V
    rw [embLeftToCompositum_compositumRestrictHom]
    exact SetLike.ext_iff.mp hσ.1 (embLeftToCompositum E K x)
  · intro x hx
    change x ∈ V.comap f at hx
    rw [mem_comap_nonunits_iff V f]
    have heq : f (compositumRestrictHom E K σ x - x) =
        σ (embLeftToCompositum E K x) - embLeftToCompositum E K x := by
      change embLeftToCompositum E K (compositumRestrictHom E K σ x - x) = _
      rw [map_sub, embLeftToCompositum_compositumRestrictHom]
    rw [heq]
    exact hσ.2 (embLeftToCompositum E K x) hx

private lemma compositumRestrictHom_maps_ramification {F Ω : Type} [Field F] [Field Ω]
    [Algebra F Ω] (E K : IntermediateField F Ω) [Normal F E]
    (V : ValuationSubring (compositumOverRight E K)) :
    Subgroup.map (compositumRestrictHom E K) (ramificationSubgroup K V) ≤
      ramificationSubgroup F (V.comap (embLeftToCompositum E K).toRingHom) := by
  rintro _ ⟨σ, hσ, rfl⟩
  let f := (embLeftToCompositum E K).toRingHom
  refine ⟨?_, ?_⟩
  · ext x
    change embLeftToCompositum E K (compositumRestrictHom E K σ x) ∈ V ↔
      embLeftToCompositum E K x ∈ V
    rw [embLeftToCompositum_compositumRestrictHom]
    exact SetLike.ext_iff.mp hσ.1 (embLeftToCompositum E K x)
  · intro x hx
    rw [mem_comap_nonunits_iff V f]
    have hfx : embLeftToCompositum E K x ≠ 0 := by
      intro h0
      exact hx ((embLeftToCompositum E K).injective (h0.trans (map_zero _).symm))
    have heq : f (compositumRestrictHom E K σ x * x⁻¹ - 1) =
        σ (embLeftToCompositum E K x) * (embLeftToCompositum E K x)⁻¹ - 1 := by
      change embLeftToCompositum E K (compositumRestrictHom E K σ x * x⁻¹ - 1) = _
      rw [map_sub, map_mul, map_inv₀, map_one, embLeftToCompositum_compositumRestrictHom]
    rw [heq]
    exact hσ.2 (embLeftToCompositum E K x) hfx

private lemma part2_main :
    ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω]
      (E K : IntermediateField F Ω) [IsGalois F E],
    IsGalois K (compositumOverRight E K) ∧
    (E ⊓ K = ⊥ →
      E.LinearDisjoint K ∧
      ∃ e : (compositumOverRight E K ≃ₐ[K] compositumOverRight E K) ≃ₜ* (E ≃ₐ[F] E),
        ∀ σ, e σ = compositumRestrictHom E K σ) ∧
    (FiniteDimensional F K → Module.finrank F K ≤ 2 →
      (∀ (G : Type) [Group G], Nat.card G = 2 → ∀ φ : (E ≃ₐ[F] E) →* G, φ = 1) →
      E ⊓ K = ⊥ ∧
      E.LinearDisjoint K ∧
      ∃ e : (compositumOverRight E K ≃ₐ[K] compositumOverRight E K) ≃ₜ* (E ≃ₐ[F] E),
        ∀ σ, e σ = compositumRestrictHom E K σ) ∧
    (∀ V : ValuationSubring (compositumOverRight E K),
      let V_E : ValuationSubring E := V.comap (embLeftToCompositum E K).toRingHom
      Subgroup.map (compositumRestrictHom E K) (inertiaSubgroup K V) ≤ inertiaSubgroup F V_E ∧
      Subgroup.map (compositumRestrictHom E K) (ramificationSubgroup K V) ≤
        ramificationSubgroup F V_E ∧
      (inertiaSubgroup F V_E = ⊥ → inertiaSubgroup K V = ⊥) ∧
      (ramificationSubgroup F V_E = ⊥ → ramificationSubgroup K V = ⊥)) := by
  intro F Ω _ _ _ E K _
  refine ⟨compositum_isGalois E K, ?_, ?_, ?_⟩
  · intro hinf
    exact ⟨linearDisjoint_of_isGalois_of_inf_eq_bot E K hinf,
      compositumRestrictHom_continuousMulEquiv_of_inf_eq_bot E K hinf⟩
  · intro hKfin hKdim hno2
    have hinf : E ⊓ K = ⊥ :=
      inf_eq_bot_of_finrank_le_two_of_no_card_two_quotient E K hKfin hKdim hno2
    exact ⟨hinf, linearDisjoint_of_isGalois_of_inf_eq_bot E K hinf,
      compositumRestrictHom_continuousMulEquiv_of_inf_eq_bot E K hinf⟩
  · intro V
    dsimp only
    have hinj := compositumRestrictHom_injective E K
    have hI := compositumRestrictHom_maps_inertia E K V
    have hR := compositumRestrictHom_maps_ramification E K V
    refine ⟨hI, hR, fun hIbot => ?_, fun hRbot => ?_⟩
    · rw [eq_bot_iff]
      intro σ hσ
      have hmem : compositumRestrictHom E K σ ∈ inertiaSubgroup F
          (V.comap (embLeftToCompositum E K).toRingHom) := hI ⟨σ, hσ, rfl⟩
      rw [hIbot, Subgroup.mem_bot] at hmem
      exact Subgroup.mem_bot.mpr (hinj (hmem.trans (map_one _).symm))
    · rw [eq_bot_iff]
      intro σ hσ
      have hmem : compositumRestrictHom E K σ ∈ ramificationSubgroup F
          (V.comap (embLeftToCompositum E K).toRingHom) := hR ⟨σ, hσ, rfl⟩
      rw [hRbot, Subgroup.mem_bot] at hmem
      exact Subgroup.mem_bot.mpr (hinj (hmem.trans (map_one _).symm))

/-! ## Section 3: Quadratic base change of Ohtani-Blondeau `SL_2(ℤ_p)` realizations -/

private lemma finrank_extendScalars_sup_le_two {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (F K₀ : IntermediateField k Ω) (hK₀ : Module.finrank k K₀ = 2) :
    let KF_F : IntermediateField F Ω := IntermediateField.extendScalars (le_sup_left : F ≤ F ⊔ K₀)
    FiniteDimensional F KF_F ∧ Module.finrank F KF_F ≤ 2 := by
  dsimp only
  have : FiniteDimensional k K₀ := Module.finite_of_finrank_pos (by omega)
  have hne : K₀ ≠ ⊥ := by
    intro hbot
    have h1 : Module.finrank k K₀ = 1 := by
      rw [hbot]; exact IntermediateField.finrank_bot
    omega
  have hex : ∃ α : K₀, (α : Ω) ∉ (⊥ : IntermediateField k Ω) := by
    by_contra hall
    push Not at hall
    apply hne
    exact le_antisymm (fun x hx => hall ⟨x, hx⟩) bot_le
  obtain ⟨α, hα_not_bot⟩ := hex
  have hα_intk : IsIntegral k (α : Ω) := by
    have h1 : IsIntegral k α := Algebra.IsIntegral.isIntegral α
    simpa using h1.map K₀.val
  have : FiniteDimensional k (IntermediateField.adjoin k ({(α : Ω)} : Set Ω)) :=
    IntermediateField.adjoin.finiteDimensional hα_intk
  have hdeg_pos : 1 < (minpoly k (α : Ω)).natDegree := by
    have hle1 : ¬ (minpoly k (α : Ω)).natDegree ≤ 1 := by
      intro h1
      have hdeg := IntermediateField.adjoin.finrank hα_intk
      have hdim1 : Module.finrank k (IntermediateField.adjoin k ({(α : Ω)} : Set Ω)) = 1 := by
        have hpos : 0 < Module.finrank k (IntermediateField.adjoin k ({(α : Ω)} : Set Ω)) :=
          Module.finrank_pos
        omega
      have hsub : (⊥ : IntermediateField k Ω).toSubmodule =
          (IntermediateField.adjoin k ({(α : Ω)} : Set Ω)).toSubmodule := by
        apply Submodule.eq_of_le_of_finrank_eq
        · intro x hx
          exact (bot_le : (⊥ : IntermediateField k Ω) ≤
            IntermediateField.adjoin k ({(α : Ω)} : Set Ω)) hx
        · change Module.finrank k (⊥ : IntermediateField k Ω) =
            Module.finrank k (IntermediateField.adjoin k ({(α : Ω)} : Set Ω))
          rw [IntermediateField.finrank_bot, hdim1]
      have hbot : (α : Ω) ∈ (⊥ : IntermediateField k Ω) := by
        change (α : Ω) ∈ (⊥ : IntermediateField k Ω).toSubmodule
        rw [hsub]
        exact IntermediateField.mem_adjoin_simple_self k (α : Ω)
      exact hα_not_bot hbot
    omega
  have hadj_le : IntermediateField.adjoin k ({(α : Ω)} : Set Ω) ≤ K₀ :=
    IntermediateField.adjoin_simple_le_iff.mpr α.2
  have hdim_adj_le : Module.finrank k (IntermediateField.adjoin k ({(α : Ω)} : Set Ω)) ≤ 2 := by
    have hle : Module.finrank k (IntermediateField.adjoin k ({(α : Ω)} : Set Ω)).toSubmodule ≤
        Module.finrank k K₀.toSubmodule :=
      Submodule.finrank_mono (fun x hx => hadj_le hx)
    change Module.finrank k (IntermediateField.adjoin k ({(α : Ω)} : Set Ω)).toSubmodule ≤ 2
    change Module.finrank k K₀.toSubmodule = 2 at hK₀
    omega
  have hdeg_eq : (minpoly k (α : Ω)).natDegree = 2 := by
    have hdeg := IntermediateField.adjoin.finrank hα_intk
    omega
  have hadj_eq_K₀ : IntermediateField.adjoin k ({(α : Ω)} : Set Ω) = K₀ := by
    have hsub : (IntermediateField.adjoin k ({(α : Ω)} : Set Ω)).toSubmodule = K₀.toSubmodule := by
      apply Submodule.eq_of_le_of_finrank_eq (fun x hx => hadj_le hx)
      change Module.finrank k (IntermediateField.adjoin k ({(α : Ω)} : Set Ω)) = Module.finrank k K₀
      rw [IntermediateField.adjoin.finrank hα_intk, hdeg_eq, hK₀]
    apply SetLike.ext
    intro x
    exact SetLike.ext_iff.mp hsub x
  have hKF_eq : IntermediateField.extendScalars (le_sup_left : F ≤ F ⊔ K₀) =
      IntermediateField.adjoin F ({(α : Ω)} : Set Ω) := by
    apply le_antisymm
    · rw [IntermediateField.extendScalars_le_iff]
      refine sup_le ?_ ?_
      · intro x hx
        exact (IntermediateField.adjoin F ({(α : Ω)} : Set Ω)).algebraMap_mem ⟨x, hx⟩
      · intro x hx
        rw [← hadj_eq_K₀] at hx
        have hle' : IntermediateField.adjoin k ({(α : Ω)} : Set Ω) ≤
            (IntermediateField.adjoin F ({(α : Ω)} : Set Ω)).restrictScalars k :=
          IntermediateField.adjoin_simple_le_iff.mpr
            (IntermediateField.mem_adjoin_simple_self F (α : Ω))
        exact hle' hx
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact (le_sup_right : K₀ ≤ F ⊔ K₀) α.2
  have hα_intF : IsIntegral F (α : Ω) := hα_intk.tower_top
  have : FiniteDimensional F (IntermediateField.adjoin F ({(α : Ω)} : Set Ω)) :=
    IntermediateField.adjoin.finiteDimensional hα_intF
  have hdvd : minpoly F (α : Ω) ∣ (minpoly k (α : Ω)).map (algebraMap k F) := by
    refine minpoly.dvd F (α : Ω) ?_
    rw [Polynomial.aeval_map_algebraMap]
    exact minpoly.aeval k (α : Ω)
  have hdegF_le : (minpoly F (α : Ω)).natDegree ≤ 2 := by
    have hne : (minpoly k (α : Ω)).map (algebraMap k F) ≠ 0 :=
      Polynomial.map_ne_zero (minpoly.ne_zero hα_intk)
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap k F).injective, hdeg_eq] at hle
    exact hle
  let eKF : IntermediateField.extendScalars (le_sup_left : F ≤ F ⊔ K₀) ≃ₐ[F]
      IntermediateField.adjoin F ({(α : Ω)} : Set Ω) :=
    IntermediateField.equivOfEq hKF_eq
  refine ⟨Module.Finite.equiv eKF.symm.toLinearEquiv, ?_⟩
  rw [eKF.toLinearEquiv.finrank_eq, IntermediateField.adjoin.finrank hα_intF]
  exact hdegF_le

private lemma valLiesOverNatPrime_comap_iff {L₁ L₂ : Type} [Field L₁] [Field L₂]
    [Algebra ℚ L₁] [Algebra ℚ L₂] (f : L₁ →ₐ[ℚ] L₂) (V : ValuationSubring L₂) (q : ℕ) :
    ValLiesOverNatPrime (V.comap f.toRingHom) q ↔ ValLiesOverNatPrime V q := by
  rw [ValLiesOverNatPrime, ValLiesOverNatPrime, ← ValuationSubring.mem_nonunits_iff,
    ← ValuationSubring.mem_nonunits_iff, mem_comap_nonunits_iff]
  simp

private lemma continuousMulEquiv_and_ramification_of_ringEquiv {K₁ K₂ L₁ L₂ : Type}
    [Field K₁] [Field K₂] [Field L₁] [Field L₂]
    [Algebra K₁ L₁] [Algebra K₂ L₂] [IsGalois K₁ L₁] [IsGalois K₂ L₂]
    (eK : K₁ ≃+* K₂) (eL : L₁ ≃+* L₂)
    (hcomm : ∀ x : K₁, eL (algebraMap K₁ L₁ x) = algebraMap K₂ L₂ (eK x)) :
    ∃ e : (L₁ ≃ₐ[K₁] L₁) ≃ₜ* (L₂ ≃ₐ[K₂] L₂),
      (∀ σ x, e σ (eL x) = eL (σ x)) ∧
      (∀ V : ValuationSubring L₁,
        inertiaSubgroup K₂ (V.comap eL.symm.toRingHom) = ⊥ → inertiaSubgroup K₁ V = ⊥) ∧
      (∀ V : ValuationSubring L₁,
        ramificationSubgroup K₂ (V.comap eL.symm.toRingHom) = ⊥ →
          ramificationSubgroup K₁ V = ⊥) := by
  have hcomm_symm : ∀ y : K₂, eL.symm (algebraMap K₂ L₂ y) = algebraMap K₁ L₁ (eK.symm y) := by
    intro y
    apply eL.injective
    rw [RingEquiv.apply_symm_apply, hcomm, RingEquiv.apply_symm_apply]
  let eMul : (L₁ ≃ₐ[K₁] L₁) ≃* (L₂ ≃ₐ[K₂] L₂) :=
    { toFun := fun σ =>
        { toRingEquiv := (eL.symm.trans σ.toRingEquiv).trans eL
          commutes' := fun y => by
            change eL (σ (eL.symm (algebraMap K₂ L₂ y))) = algebraMap K₂ L₂ y
            rw [hcomm_symm, σ.commutes, hcomm, RingEquiv.apply_symm_apply] }
      invFun := fun τ =>
        { toRingEquiv := (eL.trans τ.toRingEquiv).trans eL.symm
          commutes' := fun x => by
            change eL.symm (τ (eL (algebraMap K₁ L₁ x))) = algebraMap K₁ L₁ x
            rw [hcomm, τ.commutes, hcomm_symm, RingEquiv.symm_apply_apply] }
      left_inv := fun σ => by ext x; simp
      right_inv := fun τ => by ext y; simp
      map_mul' := fun σ₁ σ₂ => by ext y; simp }
  have hCont : Continuous eMul := by
    apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
    intro U hU
    rw [map_one, krullTopology_mem_nhds_one_iff] at hU
    rcases hU with ⟨L, hLfin, hLU⟩
    have : FiniteDimensional K₂ L := hLfin
    let b := Module.finBasis K₂ L
    let S : Set L₁ := Set.range (fun i => eL.symm (b i : L₂))
    let L' : IntermediateField K₁ L₁ := IntermediateField.adjoin K₁ S
    have hSfin : S.Finite := Set.finite_range _
    have : Finite S := hSfin.to_subtype
    have hSint : ∀ x ∈ S, IsIntegral K₁ x := fun x _ => IsGalois.integral K₁ x
    have : FiniteDimensional K₁ L' := IntermediateField.finiteDimensional_adjoin hSint
    apply mem_nhds_iff.mpr
    refine ⟨(L'.fixingSubgroup : Set _), ?_, L'.fixingSubgroup_isOpen, L'.fixingSubgroup.one_mem⟩
    intro σ hσ
    apply hLU
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have hfix_b : ∀ i, eMul σ (b i : L₂) = (b i : L₂) := by
      intro i
      have hbi : eL.symm (b i : L₂) ∈ L' := IntermediateField.subset_adjoin K₁ S ⟨i, rfl⟩
      have hfix : σ (eL.symm (b i : L₂)) = eL.symm (b i : L₂) :=
        (IntermediateField.mem_fixingSubgroup_iff L' σ).mp hσ _ hbi
      change eL (σ (eL.symm (b i : L₂))) = (b i : L₂)
      rw [hfix, RingEquiv.apply_symm_apply]
    have hrepr := b.sum_repr ⟨y, hy⟩
    have hy_eq : y = ∑ i, b.repr ⟨y, hy⟩ i • (b i : L₂) := by
      have := congr_arg Subtype.val hrepr
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this.symm
    rw [hy_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hfix_b i]
  have : CompactSpace (L₁ ≃ₐ[K₁] L₁) := inferInstance
  have : Algebra.IsIntegral K₂ L₂ := inferInstance
  have : T2Space (L₂ ≃ₐ[K₂] L₂) := krullTopology_t2
  let hHomeo := hCont.homeoOfEquivCompactToT2 (f := eMul.toEquiv)
  let eTop : (L₁ ≃ₐ[K₁] L₁) ≃ₜ* (L₂ ≃ₐ[K₂] L₂) :=
    { toMulEquiv := eMul
      continuous_toFun := hCont
      continuous_invFun := hHomeo.continuous_invFun }
  refine ⟨eTop, fun σ x => by change eL (σ (eL.symm (eL x))) = eL (σ x); simp, ?_, ?_⟩
  · intro V hV'
    rw [eq_bot_iff]
    intro σ hσ
    have hmem : eMul σ ∈ inertiaSubgroup K₂ (V.comap eL.symm.toRingHom) := by
      refine ⟨?_, ?_⟩
      · ext y
        change eL.symm (eL (σ (eL.symm y))) ∈ V ↔ eL.symm y ∈ V
        rw [RingEquiv.symm_apply_apply]
        exact SetLike.ext_iff.mp hσ.1 (eL.symm y)
      · intro y hy
        change eL.symm y ∈ V at hy
        rw [mem_comap_nonunits_iff V eL.symm.toRingHom]
        have heq : eL.symm.toRingHom (eMul σ y - y) = σ (eL.symm y) - eL.symm y := by
          change eL.symm (eL (σ (eL.symm y)) - y) = _
          rw [map_sub, RingEquiv.symm_apply_apply]
        rw [heq]
        exact hσ.2 (eL.symm y) hy
    rw [hV', Subgroup.mem_bot] at hmem
    exact Subgroup.mem_bot.mpr (eMul.injective (hmem.trans (map_one eMul).symm))
  · intro V hV'
    rw [eq_bot_iff]
    intro σ hσ
    have hmem : eMul σ ∈ ramificationSubgroup K₂ (V.comap eL.symm.toRingHom) := by
      refine ⟨?_, ?_⟩
      · ext y
        change eL.symm (eL (σ (eL.symm y))) ∈ V ↔ eL.symm y ∈ V
        rw [RingEquiv.symm_apply_apply]
        exact SetLike.ext_iff.mp hσ.1 (eL.symm y)
      · intro y hy
        have hy' : eL.symm y ≠ 0 := by
          intro h0; exact hy (eL.symm.injective (h0.trans (map_zero _).symm))
        rw [mem_comap_nonunits_iff V eL.symm.toRingHom]
        have heq : eL.symm.toRingHom (eMul σ y * y⁻¹ - 1) =
            σ (eL.symm y) * (eL.symm y)⁻¹ - 1 := by
          change eL.symm (eL (σ (eL.symm y)) * y⁻¹ - 1) = _
          rw [map_sub, map_mul, map_inv₀, map_one, RingEquiv.symm_apply_apply]
        rw [heq]
        exact hσ.2 (eL.symm y) hy'
    rw [hV', Subgroup.mem_bot] at hmem
    exact Subgroup.mem_bot.mpr (eMul.injective (hmem.trans (map_one eMul).symm))

private lemma isGalois_change_algebra {k L : Type} [Field k] [Field L]
    (a1 a2 : Algebra k L) (heq : ∀ x : k, @algebraMap k L _ _ a1 x = @algebraMap k L _ _ a2 x)
    (h : @IsGalois k _ L _ a1) : @IsGalois k _ L _ a2 := by
  have ha : a1 = a2 := Algebra.algebra_ext a1 a2 heq
  cases ha
  exact h

private lemma isGalois_sup_of_perfect {k Ω : Type} [Field k] [PerfectField k] [Field Ω]
    [Algebra k Ω] (E K₀ : IntermediateField k Ω) [IsGalois k E] [IsGalois k K₀] :
    IsGalois k ↥(E ⊔ K₀) := by
  have : Normal k ↥(E ⊔ K₀) := IntermediateField.normal_sup k Ω E K₀
  exact ⟨⟩

private lemma part3_main :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω]
        (E K₀ : IntermediateField ℚ Ω) (hFE : cyclotomicPInf p Ω ≤ E) [IsGalois ℚ E],
      let F := cyclotomicPInf p Ω
      let KF := F ⊔ K₀
      let EK := E ⊔ K₀
      let E_F : IntermediateField F Ω := IntermediateField.extendScalars hFE
      let KF_F : IntermediateField F Ω := IntermediateField.extendScalars (le_sup_left : F ≤ KF)
      let EK_over_K₀ : IntermediateField K₀ Ω :=
        IntermediateField.extendScalars (le_sup_right : K₀ ≤ EK)
      let EK_over_KF : IntermediateField KF Ω :=
        IntermediateField.extendScalars (sup_le_sup_right hFE K₀ : KF ≤ EK)
      Nonempty ((E_F ≃ₐ[F] E_F) ≃* Matrix.SpecialLinearGroup (Fin 2) ℤ_[p]) →
      Module.finrank ℚ K₀ = 2 →
      IsGalois ℚ EK ∧
      IsGalois K₀ EK_over_K₀ ∧
      IsGalois KF EK_over_KF ∧
      E_F ⊓ KF_F = ⊥ ∧
      E_F.LinearDisjoint KF_F ∧
      Nonempty ((EK_over_KF ≃ₐ[KF] EK_over_KF) ≃ₜ* (E_F ≃ₐ[F] E_F)) ∧
      Nonempty ((EK_over_KF ≃ₐ[KF] EK_over_KF) ≃* Matrix.SpecialLinearGroup (Fin 2) ℤ_[p]) ∧
      (∀ S : Finset ℕ,
        (∀ W : ValuationSubring E_F,
          (∀ l ∈ S, ¬ ValLiesOverNatPrime W l) → inertiaSubgroup F W = ⊥) →
        ∀ V : ValuationSubring EK_over_KF,
          (∀ l ∈ S, ¬ ValLiesOverNatPrime V l) → inertiaSubgroup KF V = ⊥) ∧
      ((∀ W : ValuationSubring E_F, ValLiesOverNatPrime W p → inertiaSubgroup F W = ⊥) →
        ∀ V : ValuationSubring EK_over_KF, ValLiesOverNatPrime V p → inertiaSubgroup KF V = ⊥) ∧
      ((∀ W : ValuationSubring E_F, ramificationSubgroup F W = ⊥) →
        ∀ V : ValuationSubring EK_over_KF, ramificationSubgroup KF V = ⊥) := by
  intro p _ hp2 Ω _ _ E K₀ hFE hGalE F KF EK E_F KF_F EK_over_K₀ EK_over_KF hGal hK₀
  have hK₀' : @Module.finrank ℚ ↥K₀ (@Field.toSemifield ℚ _).toDivisionSemiring.toSemiring
      Field.toSemifield.toDivisionSemiring.toAddCommMonoid
      (@Algebra.toModule ℚ ↥K₀ _ _ (inferInstance : Algebra ℚ ↥K₀)) = 2 := by
    have hm : (@Algebra.toModule ℚ ↥K₀ _ _ (inferInstance : Algebra ℚ ↥K₀)) = K₀.module' :=
      Subsingleton.elim _ _
    rw [hm]
    exact hK₀
  have : Normal ℚ K₀ := normal_of_finrank_eq_two hK₀'
  have hGalK₀ : IsGalois ℚ K₀ := ⟨⟩
  have hGalE' : @IsGalois ℚ _ ↥E _ E.algebra' :=
    isGalois_change_algebra _ E.algebra' (fun x => by simp) hGalE
  have hGalK₀' : @IsGalois ℚ _ ↥K₀ _ K₀.algebra' :=
    isGalois_change_algebra _ K₀.algebra' (fun x => by simp) hGalK₀
  have hGalEK' : @IsGalois ℚ _ ↥EK _ EK.algebra' :=
    @isGalois_sup_of_perfect ℚ Ω _ _ _ _ E K₀ hGalE' hGalK₀'
  have hGalEK : IsGalois ℚ EK :=
    isGalois_change_algebra EK.algebra' _ (fun x => by simp) hGalEK'
  let eEK_K₀ : EK ≃ₐ[ℚ] EK_over_K₀ :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let eEK_KF : EK ≃ₐ[ℚ] EK_over_KF :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let eE_F : E ≃ₐ[ℚ] E_F :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have : IsGalois ℚ EK_over_K₀ := IsGalois.of_algEquiv eEK_K₀
  have : IsGalois ℚ EK_over_KF := IsGalois.of_algEquiv eEK_KF
  have : IsGalois ℚ E_F := IsGalois.of_algEquiv eE_F
  have hGalEK_K₀ : IsGalois K₀ EK_over_K₀ :=
    IsGalois.tower_top_of_isGalois ℚ K₀ EK_over_K₀
  have hGalEK_KF : IsGalois KF EK_over_KF :=
    IsGalois.tower_top_of_isGalois ℚ KF EK_over_KF
  have : IsGalois F E_F :=
    IsGalois.tower_top_of_isGalois ℚ F E_F
  obtain ⟨hKF_fin, hKF_dim⟩ := finrank_extendScalars_sup_le_two F K₀ hK₀
  obtain ⟨eSL⟩ := hGal
  have h2p : IsUnit (2 : ℤ_[p]) := padicInt_isUnit_two hp2
  have hno2 : ∀ (G : Type) [Group G], Nat.card G = 2 → ∀ φ : (E_F ≃ₐ[F] E_F) →* G, φ = 1 := by
    intro G _ hcard φ
    have hcomp : φ.comp eSL.symm.toMonoidHom = 1 :=
      sl2_hom_eq_one_of_card_two h2p hcard (φ.comp eSL.symm.toMonoidHom)
    ext σ
    have h1 := DFunLike.congr_fun hcomp (eSL σ)
    simpa using h1
  obtain ⟨hGalComp, _, hPart2Quad, hPart2Ram⟩ := part2_main F Ω E_F KF_F
  obtain ⟨hinf, hLD, ⟨eComp, _⟩⟩ := hPart2Quad hKF_fin hKF_dim hno2
  have hEqMem : ∀ x : Ω, x ∈ (E_F ⊔ KF_F : IntermediateField F Ω) ↔ x ∈ EK := by
    let EK_F : IntermediateField F Ω :=
      IntermediateField.extendScalars (hFE.trans (le_sup_left : E ≤ EK))
    have hEqF : E_F ⊔ KF_F = EK_F := by
      apply le_antisymm
      · refine sup_le ?_ ?_
        · intro x hx
          exact (le_sup_left : E ≤ E ⊔ K₀) hx
        · intro x hx
          exact (sup_le_sup_right hFE K₀ : F ⊔ K₀ ≤ E ⊔ K₀) hx
      · rw [IntermediateField.extendScalars_le_iff]
        refine sup_le ?_ ?_
        · intro x hx
          exact (le_sup_left : E_F ≤ E_F ⊔ KF_F) hx
        · intro x hx
          exact (le_sup_right : KF_F ≤ E_F ⊔ KF_F) ((le_sup_right : K₀ ≤ F ⊔ K₀) hx)
    intro x
    exact SetLike.ext_iff.mp hEqF x
  let eKFRing : KF ≃+* KF_F :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let eTopRing : EK_over_KF ≃+* compositumOverRight E_F KF_F :=
    { toFun := fun x => ⟨x.1, (hEqMem x.1).mpr x.2⟩
      invFun := fun x => ⟨x.1, (hEqMem x.1).mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨eConj, _, hTransI, hTransR⟩ :=
    continuousMulEquiv_and_ramification_of_ringEquiv eKFRing eTopRing (fun _ => rfl)
  let eGalTop : (EK_over_KF ≃ₐ[KF] EK_over_KF) ≃ₜ* (E_F ≃ₐ[F] E_F) :=
    eConj.trans eComp
  let fQ : E_F →ₐ[ℚ] EK_over_KF :=
    { toFun := fun x => eTopRing.symm (embLeftToCompositum E_F KF_F x)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hComapEq : ∀ (V : ValuationSubring EK_over_KF),
      (V.comap eTopRing.symm.toRingHom).comap (embLeftToCompositum E_F KF_F).toRingHom =
      V.comap fQ.toRingHom := fun _ => rfl
  refine ⟨hGalEK, hGalEK_K₀, hGalEK_KF, hinf, hLD, ⟨eGalTop⟩,
    ⟨eGalTop.toMulEquiv.trans eSL⟩, ?_, ?_, ?_⟩
  · intro S hS V hV
    let V' : ValuationSubring (compositumOverRight E_F KF_F) := V.comap eTopRing.symm.toRingHom
    let W : ValuationSubring E_F := V'.comap (embLeftToCompositum E_F KF_F).toRingHom
    have hW : inertiaSubgroup F W = ⊥ := by
      refine hS W fun l hl hWl => hV l hl ?_
      dsimp only [W, V'] at hWl
      rw [hComapEq V, valLiesOverNatPrime_comap_iff fQ V l] at hWl
      exact hWl
    exact hTransI V ((hPart2Ram V').2.2.1 hW)
  · intro hpUnr V hVp
    let V' : ValuationSubring (compositumOverRight E_F KF_F) := V.comap eTopRing.symm.toRingHom
    let W : ValuationSubring E_F := V'.comap (embLeftToCompositum E_F KF_F).toRingHom
    have hWp : ValLiesOverNatPrime W p := by
      dsimp only [W, V']
      rw [hComapEq V, valLiesOverNatPrime_comap_iff fQ V p]
      exact hVp
    exact hTransI V ((hPart2Ram V').2.2.1 (hpUnr W hWp))
  · intro hTame V
    let V' : ValuationSubring (compositumOverRight E_F KF_F) := V.comap eTopRing.symm.toRingHom
    let W : ValuationSubring E_F := V'.comap (embLeftToCompositum E_F KF_F).toRingHom
    exact hTransR V ((hPart2Ram V').2.2.2 (hTame W))

end

end OMA.P_mo_315084

theorem OMA.solution : type_of% @OMA.S_mo_315084.main :=
  ⟨OMA.P_mo_315084.part1_main, OMA.P_mo_315084.part2_main, OMA.P_mo_315084.part3_main⟩
