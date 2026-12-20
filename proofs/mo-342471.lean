import OMAStatements.S_mo_342471



namespace OMA.P342471
open OMA.S_mo_342471 MvPolynomial

/-! Reduction of monotonicity of κ̄ to termwise monotonicity of the plurigenera -/

theorem kodaira_mono {n : ℕ} {a b : Fin (n + 1) → ℕ}
    (h : ∀ m, 1 ≤ m → logPlurigenus n a m ≤ logPlurigenus n b m) :
    logKodairaDim n a ≤ logKodairaDim n b := by
  unfold logKodairaDim
  by_cases ha : ∀ m : ℕ, 1 ≤ m → logPlurigenus n a m = 0
  · rw [if_pos ha]; exact bot_le
  · have hb : ¬ ∀ m : ℕ, 1 ≤ m → logPlurigenus n b m = 0 := by
      intro hb; apply ha; intro m hm
      have := h m hm; rw [hb m hm] at this; exact le_antisymm this bot_le
    rw [if_neg ha, if_neg hb]
    apply WithBot.coe_le_coe.mpr
    apply sInf_le_sInf
    rintro _ ⟨k, ⟨C, hC⟩, rfl⟩
    exact ⟨k, ⟨C, fun m hm => (h m hm).trans (hC m hm)⟩, rfl⟩

/-! Evaluation of `ι ∘ mk` -/

theorem iota_mk {n : ℕ} {a : Fin (n + 1) → ℕ} {L : Type} [Field L] [Algebra ℂ L]
    (ι : CoordRing n a →ₐ[ℂ] L) (p : MvPolynomial (Fin (n + 1)) ℂ) :
    ι (Ideal.Quotient.mk _ p) = aeval (fun k => ι (coord n a k)) p := by
  have : ι.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {brieskornPoly n a})) =
      aeval (fun k => ι (coord n a k)) := by
    apply MvPolynomial.algHom_ext; intro i; simp [coord]
  exact congrArg (fun φ : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] L => φ p) this

theorem iota_rel {n : ℕ} {a : Fin (n + 1) → ℕ} {L : Type} [Field L] [Algebra ℂ L]
    (ι : CoordRing n a →ₐ[ℂ] L) : ∑ k, ι (coord n a k) ^ a k = 1 := by
  have h0 : ι (Ideal.Quotient.mk _ (brieskornPoly n a)) = 0 := by
    have : (Ideal.Quotient.mk (Ideal.span {brieskornPoly n a}) (brieskornPoly n a)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [this, map_zero]
  rw [iota_mk] at h0
  simp only [brieskornPoly, map_sub, map_sum, map_pow, aeval_X, map_one] at h0
  exact sub_eq_zero.mp h0

/-! Orders in a discrete valuation ring -/

section DVR

variable {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
  [Algebra R L] [IsFractionRing R L]

/-- `y ∈ π^k R`. -/
def Ord (π : R) (y : L) (k : ℤ) : Prop := ∃ r : R, y = algebraMap R L r * (algebraMap R L π) ^ k

variable {π : R} (hπ : Irreducible π)
include hπ

theorem pi_ne : algebraMap R L π ≠ 0 := by
  intro h
  exact hπ.ne_zero ((IsFractionRing.injective R L) (by rw [h, map_zero]))

theorem Ord.mul {y z : L} {k l : ℤ} (h1 : Ord π y k) (h2 : Ord π z l) : Ord π (y * z) (k + l) := by
  obtain ⟨r, rfl⟩ := h1; obtain ⟨r', rfl⟩ := h2
  refine ⟨r * r', ?_⟩; rw [zpow_add₀ (pi_ne hπ), map_mul]; ring

theorem Ord.mono {y : L} {k l : ℤ} (h : Ord π y k) (hl : l ≤ k) : Ord π y l := by
  obtain ⟨r, rfl⟩ := h
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hl)
  refine ⟨r * π ^ d, ?_⟩
  rw [show k = (d : ℤ) + l by omega, zpow_add₀ (pi_ne hπ), zpow_natCast, map_mul, map_pow]; ring

omit hπ in
theorem Ord.add {y z : L} {k : ℤ} (h1 : Ord π y k) (h2 : Ord π z k) : Ord π (y + z) k := by
  obtain ⟨r, rfl⟩ := h1; obtain ⟨r', rfl⟩ := h2; exact ⟨r + r', by rw [map_add]; ring⟩

omit hπ in
theorem Ord.neg {y : L} {k : ℤ} (h : Ord π y k) : Ord π (-y) k := by
  obtain ⟨r, rfl⟩ := h; exact ⟨-r, by rw [map_neg]; ring⟩

theorem Ord.pow {y : L} {k : ℤ} (h : Ord π y k) (m : ℕ) : Ord π (y ^ m) (m * k) := by
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    have := ih.mul hπ h; rw [pow_succ]; convert this using 2; push_cast; ring

theorem Ord.prod {ι : Type} (s : Finset ι) (f : ι → L) (e : ι → ℤ) (h : ∀ i ∈ s, Ord π (f i) (e i)) :
    Ord π (∏ i ∈ s, f i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self _ _)).mul hπ (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit hπ in
theorem ord_alg (r : R) : Ord π (algebraMap R L r) 0 := ⟨r, by simp⟩

omit hπ in
theorem Ord.mem {y : L} (h : Ord π y 0) : y ∈ (algebraMap R L).range := by
  obtain ⟨r, rfl⟩ := h; exact ⟨r, by simp⟩

theorem ord_of_mem_max {t : R} (ht : t ∈ IsLocalRing.maximalIdeal R) :
    Ord π (algebraMap R L t) 1 := by
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ, Ideal.mem_span_singleton'] at ht
  obtain ⟨c, rfl⟩ := ht; exact ⟨c, by simp⟩

theorem exists_unit_ord {y : L} (hy : y ≠ 0) :
    ∃ (k : ℤ) (U : Rˣ), y = algebraMap R L (U : R) * (algebraMap R L π) ^ k := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := R) y
  have hp : p ≠ 0 := by rintro rfl; simp at hy
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  obtain ⟨k1, U1, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp hπ
  obtain ⟨k2, U2, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hq0 hπ
  refine ⟨k1 - k2, U1 * U2⁻¹, ?_⟩
  have hU2 : algebraMap R L (U2 : R) ≠ 0 := by
    intro h; exact U2.ne_zero ((IsFractionRing.injective R L) (by rw [h, map_zero]))
  have hpi := pi_ne (L := L) hπ
  have hinv : algebraMap R L ((U2⁻¹ : Rˣ) : R) = (algebraMap R L (U2 : R))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  rw [zpow_sub₀ hpi, zpow_natCast, zpow_natCast]
  simp only [Units.val_mul, map_mul, map_pow, hinv]
  field_simp

theorem Ord.inv_of_eq {y : L} {k : ℤ} {U : Rˣ} (h : y = algebraMap R L (U : R) * (algebraMap R L π) ^ k) :
    Ord π y⁻¹ (-k) := by
  have hU : algebraMap R L (U : R) ≠ 0 := by
    intro h'; exact U.ne_zero ((IsFractionRing.injective R L) (by rw [h', map_zero]))
  refine ⟨((U⁻¹ : Rˣ) : R), ?_⟩
  have hinv : algebraMap R L ((U⁻¹ : Rˣ) : R) = (algebraMap R L (U : R))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  rw [h, hinv, mul_inv, zpow_neg]

/-! Logarithmic derivatives have a pole of order at most one -/

variable [Algebra ℂ R] [Algebra ℂ L] [IsScalarTower ℂ R L]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R L] [Algebra ℂ R] [IsScalarTower ℂ R L] hπ in
theorem logDeriv_zpow (D : Derivation ℂ L L) {x : L} (hx : x ≠ 0) (k : ℤ) :
    D (x ^ k) / x ^ k = k * (D x / x) := by
  rcases k with k | k
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    rw [Derivation.leibniz_pow]
    rcases k with _ | k
    · simp
    · simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp; ring
  · rw [zpow_negSucc, Derivation.leibniz_inv, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel, Int.cast_negSucc]
    push_cast
    field_simp; ring

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R L] [Algebra ℂ R] [IsScalarTower ℂ R L] hπ in
theorem logDeriv_mul (D : Derivation ℂ L L) {x z : L} (hx : x ≠ 0) (hz : z ≠ 0) :
    D (x * z) / (x * z) = D x / x + D z / z := by
  rw [Derivation.leibniz]; simp only [smul_eq_mul]; field_simp; ring

omit hπ in
theorem logDeriv_unit (D : Derivation ℂ L L)
    (hD : ∀ r : R, D (algebraMap R L r) ∈ (algebraMap R L).range) (U : Rˣ) :
    D (algebraMap R L (U : R)) / algebraMap R L (U : R) ∈ (algebraMap R L).range := by
  obtain ⟨r, hr⟩ := hD U
  refine ⟨r * ((U⁻¹ : Rˣ) : R), ?_⟩
  have hU : algebraMap R L (U : R) ≠ 0 := by
    intro h'; exact U.ne_zero ((IsFractionRing.injective R L) (by rw [h', map_zero]))
  rw [map_mul, hr, div_eq_mul_inv]; congr 1
  exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R L] [Algebra ℂ R] [IsScalarTower ℂ R L] hπ in
theorem det_mem_range {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι L)
    (h : ∀ i j, M i j ∈ (algebraMap R L).range) : M.det ∈ (algebraMap R L).range := by
  choose M0 hM0 using h
  refine ⟨(Matrix.of M0).det, ?_⟩
  rw [RingHom.map_det]; congr 1; ext i j; simp [hM0]

/-- The determinant of a matrix of logarithmic derivatives has a pole of order at most one. -/
theorem ord_det_logDeriv {n : ℕ} (D : Fin n → Derivation ℂ L L)
    (hD : ∀ i (r : R), D i (algebraMap R L r) ∈ (algebraMap R L).range)
    (y : Fin n → L) (hy : ∀ j, y j ≠ 0) :
    Ord π (Matrix.of fun i j => D i (y j) / y j).det (-1) := by
  classical
  have hpi := pi_ne (L := L) hπ
  choose k U hU using fun j => exists_unit_ord (L := L) hπ (hy j)
  have hUne : ∀ j, algebraMap R L (U j : R) ≠ 0 := fun j h' =>
    (U j).ne_zero ((IsFractionRing.injective R L) (by rw [h', map_zero]))
  set A : Matrix (Fin n) (Fin n) L := Matrix.of fun i j =>
    D i (algebraMap R L (U j : R)) / algebraMap R L (U j : R)
  set c : Fin n → L := fun i => D i (algebraMap R L π) / algebraMap R L π
  have hN : (Matrix.of fun i j => D i (y j) / y j) =
      A - (Matrix.of fun i (_ : Unit) => c i) * (Matrix.of fun (_ : Unit) j => -(k j : L)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply, Fintype.univ_unit,
      Finset.sum_singleton, A, c]
    rw [hU j, logDeriv_mul (D i) (hUne j) (zpow_ne_zero _ hpi), logDeriv_zpow (D i) hpi]
    ring
  rw [hN, ← Matrix.det_fromBlocks_one₁₁]
  set Mb := Matrix.fromBlocks (1 : Matrix Unit Unit L) (Matrix.of fun (_ : Unit) j => -(k j : L))
    (Matrix.of fun i (_ : Unit) => c i) A
  let v : Unit ⊕ Fin n → L := fun q => if q = Sum.inl () then algebraMap R L π else 1
  have hprod : ∏ q, v q = algebraMap R L π := by
    rw [Fintype.prod_sum_type]; simp [v]
  have hmem : (Matrix.of fun p q => v q * Mb p q).det ∈ (algebraMap R L).range := by
    apply det_mem_range
    rintro (p | i) (q | j)
    · simp [v, Mb]
    · simp only [Matrix.of_apply, v, Mb, Matrix.fromBlocks_apply₁₂, reduceCtorEq, if_false, one_mul]
      exact ⟨-(k j : R), by simp⟩
    · simp only [Matrix.of_apply, v, Mb, Matrix.fromBlocks_apply₂₁, if_true, c]
      obtain ⟨r, hr⟩ := hD i π
      exact ⟨r, by rw [hr]; field_simp⟩
    · simp only [Matrix.of_apply, v, Mb, Matrix.fromBlocks_apply₂₂, reduceCtorEq, if_false, one_mul, A]
      exact logDeriv_unit (D i) (hD i) (U j)
  rw [Matrix.det_mul_row, hprod] at hmem
  obtain ⟨r, hr⟩ := hmem
  refine ⟨r, ?_⟩
  rw [hr, zpow_neg, zpow_one]; field_simp

end DVR

/-! The lower bound: monomials in the lattice region are log pluricanonical -/

theorem residue_zero_of {n : ℕ} {b : Fin (n + 1) → ℕ} (hb0 : 2 ≤ b 0) {L : Type} [Field L]
    [Algebra ℂ L] (ι : CoordRing n b →ₐ[ℂ] L) (D : Fin n → Derivation ℂ L L) (k : Fin (n + 1))
    (hk : ι (coord n b k) = 0) : residueEval n b ι D = 0 := by
  unfold residueEval
  by_cases h0 : k = 0
  · subst h0; rw [hk, zero_pow (by omega), mul_zero, div_zero]
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr h0
    rw [Matrix.det_eq_zero_of_column_eq_zero j (fun i => by simp [hk]), zero_div]

theorem lower_bound {n : ℕ} {b : Fin (n + 1) → ℕ} (hb : ∀ i, 1 ≤ b i) (hb0 : 2 ≤ b 0) {m : ℕ}
    (hm : 1 ≤ m) (u : Fin (n + 1) →₀ ℕ) (hu : ∑ i, ((m : ℚ) + u i) / b i ≤ m) :
    IsLogPluricanonical n b m (Ideal.Quotient.mk _ (monomial u 1)) := by
  classical
  intro R L _ _ _ _ _ _ _ _ _ ι _ D hD t ht
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  set y : Fin (n + 1) → L := fun k => ι (coord n b k) with hy_def
  have hmono : ι (Ideal.Quotient.mk _ (monomial u 1)) = ∏ k, y k ^ u k := by
    rw [iota_mk, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have hrel : ∑ k, y k ^ b k = 1 := iota_rel ι
  by_cases hz : ∃ k, y k = 0
  · obtain ⟨k, hk⟩ := hz
    rw [residue_zero_of hb0 ι D k hk, mul_zero, zero_pow (by omega), mul_zero]; exact zero_mem _
  push_neg at hz
  have hpi := pi_ne (L := L) hπ
  choose e U hU using fun k => exists_unit_ord (L := L) hπ (hz k)
  have hord : ∀ k, Ord π (y k) (e k) := fun k => ⟨U k, hU k⟩
  obtain ⟨ks, -, hks⟩ := Finset.exists_min_image Finset.univ (fun k => (b k : ℤ) * e k)
    Finset.univ_nonempty
  have hks' : ∀ k, (b ks : ℤ) * e ks ≤ (b k : ℤ) * e k := fun k => hks k (Finset.mem_univ _)
  -- the minimum `μ` is `≤ 0`
  have hμ : (b ks : ℤ) * e ks ≤ 0 := by
    by_contra hpos; push_neg at hpos
    have h1 : Ord π (∑ k, y k ^ b k) 1 := by
      have : ∀ k ∈ Finset.univ, Ord π (y k ^ b k) 1 := fun k _ =>
        ((hord k).pow hπ (b k)).mono hπ (by have := hks' k; omega)
      exact Finset.sum_induction _ (fun z => Ord π z 1) (fun _ _ h1 h2 => h1.add h2)
        ⟨0, by simp⟩ this
    rw [hrel] at h1
    obtain ⟨r, hr⟩ := h1
    rw [zpow_one, ← map_mul] at hr
    have : r * π = 1 := (IsFractionRing.injective R L) (by rw [← hr, map_one])
    exact hπ.not_isUnit (isUnit_iff_exists_inv'.mpr ⟨r, this⟩)
  -- orders of `b_k y_k^{b_k - 1}`
  have hgk : ∀ k, Ord π ((b k : L) * y k ^ (b k - 1))⁻¹ (-((b k - 1 : ℕ) * e k)) := by
    intro k
    have hbne : (b k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hb k; omega)
    have hbu : IsUnit (algebraMap ℂ R (b k)) := (isUnit_iff_ne_zero.mpr hbne).map _
    apply Ord.inv_of_eq hπ (U := hbu.unit * (U k) ^ (b k - 1))
    rw [hU k, mul_pow, show (((b k - 1 : ℕ) : ℤ) * e k) = e k * ((b k - 1 : ℕ) : ℤ) from
      mul_comm _ _, zpow_mul, zpow_natCast]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_mul, map_pow]
    rw [← IsScalarTower.algebraMap_apply, map_natCast]
    ring
  -- determinants of `n` columns of the Jacobian matrix
  have hdetσ : ∀ σ : Fin n → Fin (n + 1),
      Ord π (Matrix.of fun i j => D i (y (σ j))).det (∑ j, e (σ j) - 1) := by
    intro σ
    have hM : (Matrix.of fun i j => D i (y (σ j))) =
        Matrix.of fun i j => y (σ j) * (D i (y (σ j)) / y (σ j)) := by
      ext i j; simp only [Matrix.of_apply]; field_simp [hz (σ j)]
    have hdm := Matrix.det_mul_row (fun j => y (σ j)) (Matrix.of fun i j => D i (y (σ j)) / y (σ j))
    simp only [Matrix.of_apply] at hdm
    rw [hM, hdm]
    have := (Ord.prod hπ Finset.univ _ _ (fun j _ => hord (σ j))).mul hπ
      (ord_det_logDeriv hπ D hD (fun j => y (σ j)) (fun j => hz _))
    convert this using 2
    ring
  -- the gradient relation
  set gv : Fin (n + 1) → L := fun k => (b k : L) * y k ^ (b k - 1) with hgv
  have hgrad : ∀ i, ∑ k, gv k * D i (y k) = 0 := by
    intro i
    have := congrArg (D i) hrel
    rw [map_sum, Derivation.map_one_eq_zero] at this
    rw [← this]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz_pow]; simp only [gv, nsmul_eq_mul, smul_eq_mul]; ring
  have hgne : ∀ k, gv k ≠ 0 := by
    intro k; simp only [gv]
    have := hb k
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ (hz k))
  set M : Matrix (Fin n) (Fin n) L := Matrix.of fun i j => D i (y j.succ) with hM
  have hres : residueEval n b ι D = M.det / gv 0 := rfl
  -- the order of `η`
  have hη : Ord π (residueEval n b ι D) (∑ k, e k - (b ks : ℤ) * e ks - 1) := by
    by_cases hks0 : ks = 0
    · subst hks0
      rw [hres, div_eq_mul_inv]
      have := (hdetσ Fin.succ).mul hπ (hgk 0)
      apply this.mono hπ
      rw [Fin.sum_univ_succ]; push_cast [Nat.cast_sub (hb 0)]; ring_nf; rfl
    · set c := ks.pred hks0 with hc
      have hcs : c.succ = ks := Fin.succ_pred ks hks0
      set σ : Fin n → Fin (n + 1) := Function.update Fin.succ c 0 with hσ
      have hMσ : (Matrix.of fun i j => D i (y (σ j))) = M.updateCol c (fun i => D i (y 0)) := by
        ext i j
        by_cases hj : j = c
        · subst hj; simp [σ, M]
        · simp [σ, M, hj, Function.update_apply]
      set w : Fin n → L := fun j => if j = c then 0 else -gv j.succ with hw
      have hMw : Matrix.mulVec M w = gv ks • (fun i => D i (y ks)) + gv 0 • (fun i => D i (y 0)) := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply]
        have hg := hgrad i
        rw [Fin.sum_univ_succ] at hg
        simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, w, smul_eq_mul]
        have : ∀ j, D i (y j.succ) * (if j = c then 0 else -gv j.succ) =
            -(gv j.succ * D i (y j.succ)) + if j = c then gv j.succ * D i (y j.succ) else 0 := by
          intro j; split_ifs <;> ring
        rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          Finset.sum_ite_eq' Finset.univ c, if_pos (Finset.mem_univ _), hcs]
        linear_combination -hg
      have hzero : (M.updateCol c (Matrix.mulVec M w)).det = 0 := by
        rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
          Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        simp [w]
      rw [hMw, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.det_updateCol_smul,
        ← hcs] at hzero
      have hself : M.updateCol c (fun i => D i (y c.succ)) = M := by
        rw [show (fun i => D i (y c.succ)) = fun i => M i c from rfl, Matrix.updateCol_eq_self]
      rw [hself, ← hMσ] at hzero
      have hηe : residueEval n b ι D =
          -(Matrix.of fun i j => D i (y (σ j))).det * (gv c.succ)⁻¹ := by
        rw [hres]; field_simp [hgne 0, hgne c.succ]
        linear_combination hzero
      rw [hηe, hcs]
      have := ((hdetσ σ).neg).mul hπ (hgk ks)
      apply this.mono hπ
      have hsum : ∑ j, e (σ j) = ∑ k, e k - e ks := by
        rw [show (fun j => e (σ j)) = Function.update (fun j => e j.succ) c (e 0) from by
          funext j; by_cases hj : j = c
          · subst hj; simp [σ]
          · simp [σ, Function.update_apply, hj]]
        rw [Finset.sum_update_of_mem (Finset.mem_univ c), Finset.sdiff_singleton_eq_erase,
          Fin.sum_univ_succ, ← Finset.add_sum_erase Finset.univ (fun j => e j.succ)
          (Finset.mem_univ c), hcs]
        ring
      rw [hsum]; push_cast [Nat.cast_sub (hb ks)]; ring_nf; rfl
  -- conclusion
  rw [hmono]
  have hfin := (Ord.prod hπ Finset.univ (fun k => y k ^ u k) (fun k => (u k : ℤ) * e k)
    (fun k _ => (hord k).pow hπ (u k))).mul hπ (((ord_of_mem_max hπ ht).mul hπ hη).pow hπ m)
  apply Ord.mem
  apply hfin.mono hπ
  -- numerics
  have key : ∀ k, ((u k : ℚ) + m) * ((b ks : ℚ) * e ks / b k) ≤ ((u k : ℚ) + m) * e k := by
    intro k
    have hbk : (0 : ℚ) < b k := by have := hb k; exact_mod_cast (show 0 < b k by omega)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ hbk]; have := hks' k; rw [mul_comm (e k : ℚ)]; exact_mod_cast this
  have hsumq : ((b ks : ℚ) * e ks) * m ≤ ∑ k, ((u k : ℚ) + m) * e k := by
    calc ((b ks : ℚ) * e ks) * m ≤ ((b ks : ℚ) * e ks) * ∑ i, ((m : ℚ) + u i) / b i :=
          mul_le_mul_of_nonpos_left hu (by exact_mod_cast hμ)
      _ = ∑ k, ((u k : ℚ) + m) * ((b ks : ℚ) * e ks / b k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
      _ ≤ _ := Finset.sum_le_sum fun k _ => key k
  have hsumz : ((b ks : ℤ) * e ks) * m ≤ ∑ k, ((u k : ℤ) + m) * e k := by exact_mod_cast hsumq
  have : ∑ k, ((u k : ℤ) + m) * e k = ∑ k, (u k : ℤ) * e k + m * ∑ k, e k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_; ring
  nlinarith [this, hsumz]

end OMA.P342471

namespace OMA.P342471
open OMA.S_mo_342471 MvPolynomial

/-! Normal forms in `ℂ[V_a]` -/

section Normal

variable {n : ℕ} {a : Fin (n + 1) → ℕ}

theorem fse_brieskorn : finSuccEquiv ℂ n (brieskornPoly n a) =
    Polynomial.X ^ a 0 + Polynomial.C (∑ j : Fin n, X j ^ a j.succ - 1) := by
  simp only [brieskornPoly, Fin.sum_univ_succ, map_sub, map_add, map_sum, map_pow,
    finSuccEquiv_X_zero, finSuccEquiv_X_succ, map_one]
  ring

theorem monic_fse (ha : 1 ≤ a 0) : (finSuccEquiv ℂ n (brieskornPoly n a)).Monic := by
  rw [fse_brieskorn]; exact Polynomial.monic_X_pow_add_C _ (by omega)

theorem degree_fse : (finSuccEquiv ℂ n (brieskornPoly n a)).natDegree = a 0 := by
  rw [fse_brieskorn]; exact Polynomial.natDegree_X_pow_add_C

theorem coeff_eq_of_fse (p : MvPolynomial (Fin (n + 1)) ℂ) (u : Fin (n + 1) →₀ ℕ) :
    p.coeff u = ((finSuccEquiv ℂ n p).coeff (u 0)).coeff (Finsupp.tail u) := by
  rw [finSuccEquiv_coeff_coeff, Finsupp.cons_tail]

theorem fse_coeff_zero_of_normal {p : MvPolynomial (Fin (n + 1)) ℂ} {d : ℕ}
    (hp : ∀ u ∈ p.support, u 0 < d) {i : ℕ} (hi : d ≤ i) : (finSuccEquiv ℂ n p).coeff i = 0 := by
  ext v
  rw [finSuccEquiv_coeff_coeff, MvPolynomial.coeff_zero]
  by_contra h
  have := hp _ (MvPolynomial.mem_support_iff.mpr h)
  rw [Finsupp.cons_zero] at this; omega

theorem exists_normal (ha : 1 ≤ a 0) (g : CoordRing n a) :
    ∃ h : MvPolynomial (Fin (n + 1)) ℂ, (∀ u ∈ h.support, u 0 < a 0) ∧
      Ideal.Quotient.mk _ h = g := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective g
  set Q := finSuccEquiv ℂ n (brieskornPoly n a) with hQdef
  have hQ : Q.Monic := monic_fse ha
  refine ⟨(finSuccEquiv ℂ n).symm (finSuccEquiv ℂ n p %ₘ Q), ?_, ?_⟩
  · intro u hu
    by_contra hlt; push_neg at hlt
    rw [MvPolynomial.mem_support_iff, coeff_eq_of_fse, AlgEquiv.apply_symm_apply] at hu
    apply hu
    rw [Polynomial.coeff_eq_zero_of_degree_lt, MvPolynomial.coeff_zero]
    calc (finSuccEquiv ℂ n p %ₘ Q).degree < Q.degree := Polynomial.degree_modByMonic_lt _ hQ
      _ = (a 0 : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree hQ.ne_zero, degree_fse]
      _ ≤ _ := by exact_mod_cast hlt
  · rw [Ideal.Quotient.eq]
    refine Ideal.mem_span_singleton'.mpr ⟨-(finSuccEquiv ℂ n).symm (finSuccEquiv ℂ n p /ₘ Q), ?_⟩
    apply (finSuccEquiv ℂ n).injective
    have := Polynomial.modByMonic_add_div (finSuccEquiv ℂ n p) Q
    rw [map_mul, map_neg, map_sub, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, ← hQdef]
    linear_combination (-1 : Polynomial (MvPolynomial (Fin n) ℂ)) * this

theorem mk_monomial (c : ℂ) (u : Fin (n + 1) →₀ ℕ) :
    (Ideal.Quotient.mk (Ideal.span {brieskornPoly n a}) (monomial u c) : CoordRing n a) =
      c • Ideal.Quotient.mk (Ideal.span {brieskornPoly n a}) (monomial u 1) := by
  rw [show monomial u c = c • monomial u (1 : ℂ) by rw [MvPolynomial.smul_monomial, smul_eq_mul,
    mul_one]]
  exact map_smul (Ideal.Quotient.mkₐ ℂ (Ideal.span {brieskornPoly n a})) c _

theorem linIndep_normal (ha : 1 ≤ a 0) :
    LinearIndependent ℂ (fun u : {u : Fin (n + 1) →₀ ℕ // u 0 < a 0} =>
      (Ideal.Quotient.mk (Ideal.span {brieskornPoly n a}) (monomial (u : Fin (n + 1) →₀ ℕ) (1 : ℂ)) :
        CoordRing n a)) := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  set p : MvPolynomial (Fin (n + 1)) ℂ :=
    ∑ u ∈ l.support, monomial (u : Fin (n + 1) →₀ ℕ) (l u) with hpdef
  have hp : Ideal.Quotient.mk (Ideal.span {brieskornPoly n a}) p = 0 := by
    rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum, hpdef, map_sum]
    exact Finset.sum_congr rfl fun u _ => mk_monomial _ _
  have hcoef : ∀ u : {u : Fin (n + 1) →₀ ℕ // u 0 < a 0}, p.coeff u = l u := by
    intro u
    rw [hpdef, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hv; rw [if_neg]; intro h; exact hv (Subtype.ext h)
    · intro hu; rw [if_pos rfl]; exact Finsupp.notMem_support_iff.mp hu
  have hnorm : ∀ v ∈ p.support, v 0 < a 0 := by
    intro v hv
    rw [MvPolynomial.mem_support_iff, hpdef, MvPolynomial.coeff_sum] at hv
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    rw [MvPolynomial.coeff_monomial] at hu
    split_ifs at hu with h
    · rw [← h]; exact u.2
    · exact absurd rfl hu
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hp)
  have hp0 : p = 0 := by
    by_contra hp0
    have hq0 : finSuccEquiv ℂ n q ≠ 0 := by
      intro h; apply hp0; rw [← hq, (finSuccEquiv ℂ n).map_eq_zero_iff.mp h, zero_mul]
    have hfse : finSuccEquiv ℂ n p = finSuccEquiv ℂ n q * finSuccEquiv ℂ n (brieskornPoly n a) := by
      rw [← hq, map_mul]
    have hdeg : (finSuccEquiv ℂ n p).natDegree = (finSuccEquiv ℂ n q).natDegree + a 0 := by
      rw [hfse, mul_comm, (monic_fse ha).natDegree_mul' hq0, degree_fse, add_comm]
    have hne : (finSuccEquiv ℂ n p).coeff (finSuccEquiv ℂ n p).natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree, Ne, Polynomial.leadingCoeff_eq_zero]
      exact fun h => hp0 ((finSuccEquiv ℂ n).map_eq_zero_iff.mp h)
    exact hne (fse_coeff_zero_of_normal hnorm (by omega))
  ext u
  rw [← hcoef u, hp0, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]

end Normal

/-! Lattice points and the comparison of plurigenera -/

/-- The lattice region `u_0 < a_0`, `Σ (m + u_i)/a_i ≤ m`. -/
def Lam (n : ℕ) (a : Fin (n + 1) → ℕ) (m : ℕ) : Set (Fin (n + 1) →₀ ℕ) :=
  {u | u 0 < a 0 ∧ ∑ i, ((m : ℚ) + u i) / a i ≤ m}

/-- The class of the monomial `x^u`. -/
noncomputable def nmon (n : ℕ) (a : Fin (n + 1) → ℕ) (u : Fin (n + 1) →₀ ℕ) : CoordRing n a :=
  Ideal.Quotient.mk _ (monomial u 1)

theorem lam_mono {n m : ℕ} {a b : Fin (n + 1) → ℕ} (ha : ∀ i, 1 ≤ a i) (hab : ∀ i, a i ≤ b i) :
    Lam n a m ⊆ Lam n b m := by
  rintro u ⟨h0, hs⟩
  refine ⟨lt_of_lt_of_le h0 (hab 0), le_trans (Finset.sum_le_sum fun i _ => ?_) hs⟩
  have hai : (0 : ℚ) < a i := by have := ha i; exact_mod_cast (show 0 < a i by omega)
  apply div_le_div_of_nonneg_left (by positivity) hai (by exact_mod_cast hab i)

theorem rank_lower {n m : ℕ} {b : Fin (n + 1) → ℕ} (hb : ∀ i, 1 ≤ b i) (hb0 : 2 ≤ b 0)
    (hm : 1 ≤ m) : Cardinal.mk (Lam n b m) ≤ Module.rank ℂ (logForms n b m) := by
  let v : Lam n b m → logForms n b m := fun u => ⟨nmon n b u, lower_bound hb hb0 hm u u.2.2⟩
  have hli : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp (logForms n b m).subtype
    exact (linIndep_normal (by omega : 1 ≤ b 0)).comp
      (fun u : Lam n b m => (⟨u.1, u.2.1⟩ : {u : Fin (n + 1) →₀ ℕ // u 0 < b 0}))
      (by intro x y h; simp only [Subtype.mk.injEq] at h; exact Subtype.ext h)
  exact hli.cardinal_le_rank

end OMA.P342471

namespace OMA.P342471
open OMA.S_mo_342471 MvPolynomial

/-! Tools for the explicit arc at infinity -/

/-- A derivation of a domain extends to its fraction field (localization is étale). -/
noncomputable def extDer {A K : Type} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra ℂ A] [Algebra ℂ K] [IsScalarTower ℂ A K] (d : Derivation ℂ A A) :
    Derivation ℂ K K :=
  haveI : Algebra.FormallyEtale A K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  ((KaehlerDifferential.isBaseChange_of_formallyEtale ℂ A K).lift
    (((Algebra.linearMap A K).compDer d).liftKaehlerDifferential)).compDer
      (KaehlerDifferential.D ℂ K)

theorem extDer_apply {A K : Type} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra ℂ A] [Algebra ℂ K] [IsScalarTower ℂ A K] (d : Derivation ℂ A A) (x : A) :
    extDer d (algebraMap A K x) = algebraMap A K (d x) := by
  haveI : Algebra.FormallyEtale A K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  have key : ∀ (f : Ω[K⁄ℂ] →ₗ[K] K) (y : K),
      (f.compDer (KaehlerDifferential.D ℂ K)) y = f (KaehlerDifferential.D ℂ K y) := fun f y => rfl
  simp only [extDer]
  rw [key, ← KaehlerDifferential.map_D ℂ ℂ A K x, IsBaseChange.lift_eq,
    Derivation.liftKaehlerDifferential_comp_D]
  rfl

/-- Apply a derivation of the coefficients to a power series coefficientwise. -/
noncomputable def coeffDer {K : Type} [CommRing K] [Algebra ℂ K] (δ : Derivation ℂ K K) :
    Derivation ℂ (PowerSeries K) (PowerSeries K) :=
  Derivation.mk'
    { toFun := fun f => PowerSeries.mk fun i => δ (PowerSeries.coeff i f)
      map_add' := fun f g => by ext i; simp
      map_smul' := fun c f => by ext i; simp }
    (fun f g => by
      ext i
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, map_add, PowerSeries.coeff_mk]
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
      simp only [PowerSeries.coeff_mk, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.Nat.sum_antidiagonal_swap]
      simp only [Prod.fst_swap, Prod.snd_swap])

theorem coeffDer_apply {K : Type} [CommRing K] [Algebra ℂ K] (δ : Derivation ℂ K K)
    (f : PowerSeries K) : coeffDer δ f = PowerSeries.mk fun i => δ (PowerSeries.coeff i f) := rfl

theorem coeffDer_C {K : Type} [CommRing K] [Algebra ℂ K] (δ : Derivation ℂ K K) (x : K) :
    coeffDer δ (PowerSeries.C x) = PowerSeries.C (δ x) := by
  ext i
  rw [coeffDer_apply, PowerSeries.coeff_mk, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem coeffDer_X {K : Type} [CommRing K] [Algebra ℂ K] (δ : Derivation ℂ K K) :
    coeffDer δ (PowerSeries.X : PowerSeries K) = 0 := by
  ext i
  rw [coeffDer_apply, PowerSeries.coeff_mk, PowerSeries.coeff_X, map_zero]
  split_ifs <;> simp

theorem binom_pow {S : Type} [CommRing S] [Algebra ℚ S] (r : ℚ) (d : ℕ) :
    (PowerSeries.binomialSeries S r) ^ d = PowerSeries.binomialSeries S ((d : ℚ) * r) := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, ih, ← PowerSeries.binomialSeries_add]; push_cast; ring_nf

/-- `d`-th roots of `1 + H` for `H` with zero constant coefficient. -/
theorem root_series {τ S : Type} [CommRing S] [Algebra ℚ S] (H : MvPowerSeries τ S)
    (hH : MvPowerSeries.constantCoeff H = 0) (d : ℕ) (hd : d ≠ 0) :
    ∃ ρ : MvPowerSeries τ S, ρ ^ d = 1 + H ∧ MvPowerSeries.constantCoeff ρ = 1 := by
  have hs : PowerSeries.HasSubst H := PowerSeries.HasSubst.of_constantCoeff_zero hH
  refine ⟨PowerSeries.subst H (PowerSeries.binomialSeries S ((d : ℚ)⁻¹)), ?_, ?_⟩
  · rw [← PowerSeries.coe_substAlgHom hs, ← map_pow, binom_pow,
      show (d : ℚ) * (d : ℚ)⁻¹ = ((1 : ℕ) : ℚ) by rw [Nat.cast_one]; field_simp,
      PowerSeries.binomialSeries_nat, pow_one, map_add, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hs]
  · have h1 : PowerSeries.binomialSeries S ((d : ℚ)⁻¹) =
        1 + (PowerSeries.binomialSeries S ((d : ℚ)⁻¹) - 1) := by ring
    rw [h1, ← PowerSeries.coe_substAlgHom hs, map_add, map_one, PowerSeries.coe_substAlgHom,
      map_add, map_one, PowerSeries.constantCoeff_subst_eq_zero hH, add_zero]
    simp

end OMA.P342471

namespace OMA.P342471
open OMA.S_mo_342471 MvPolynomial

/-! Weights and a base point -/

/-- The weight `W_i = ∏_{j ≠ i} a_j`. -/
def Wt {n : ℕ} (a : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : ℕ := ∏ j ∈ Finset.univ.erase i, a j

/-- The weighted degree `Σ W_i u_i` of a monomial. -/
def wt {n : ℕ} (a : Fin (n + 1) → ℕ) (u : Fin (n + 1) →₀ ℕ) : ℕ := ∑ i, Wt a i * u i

theorem Wt_mul {n : ℕ} (a : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : Wt a i * a i = ∏ j, a j :=
  Finset.prod_erase_mul _ _ (Finset.mem_univ i)

theorem Wt_pos {n : ℕ} {a : Fin (n + 1) → ℕ} (ha : ∀ i, 1 ≤ a i) (i : Fin (n + 1)) :
    1 ≤ Wt a i :=
  Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => by have := ha j; omega)

theorem base_point {k : ℕ} {a : Fin (k + 2) → ℕ} (ha : ∀ i, 1 ≤ a i)
    (p : MvPolynomial (Fin (k + 2)) ℂ) (hp0 : p ≠ 0) (hnorm : ∀ u ∈ p.support, u 0 < a 0) :
    ∃ (ξ0 : ℂ) (c : Fin (k + 1) → ℂ), ξ0 ^ a 0 + ∑ j, c j ^ a j.succ = 0 ∧ c 0 ≠ 0 ∧
      ξ0 ≠ 0 ∧ eval (Fin.cons ξ0 c) p ≠ 0 := by
  set q := finSuccEquiv ℂ (k + 1) p with hq
  have hq0 : q ≠ 0 := by
    intro h0; apply hp0
    exact (finSuccEquiv ℂ (k + 1)).injective (by rw [← hq, h0, map_zero])
  have hdeg : q.natDegree < a 0 := by
    by_contra hcon
    exact (Polynomial.leadingCoeff_ne_zero.mpr hq0) (fse_coeff_zero_of_normal hnorm (by omega))
  obtain ⟨P, hPdef⟩ : ∃ P : MvPolynomial (Fin (k + 1)) ℂ, P = ∑ j, X j ^ a j.succ := ⟨_, rfl⟩
  have hPev : ∀ x : Fin (k + 1) → ℂ, eval x P = ∑ j, x j ^ a j.succ := by
    intro x; simp [hPdef, map_sum]
  have hP : P ≠ 0 := by
    intro h0
    have h1 := hPev (Pi.single 0 1)
    rw [h0, map_zero, Fin.sum_univ_succ, Finset.sum_eq_zero (fun j _ => by
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j),
        zero_pow (by have := ha j.succ.succ; omega)])] at h1
    simp at h1
  have hF : q.leadingCoeff * P * X 0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq0) hP) (X_ne_zero _)
  obtain ⟨c, hc⟩ : ∃ c : Fin (k + 1) → ℂ, eval c (q.leadingCoeff * P * X 0) ≠ 0 := by
    by_contra hcon; push_neg at hcon
    exact hF (MvPolynomial.funext fun x => by rw [hcon, map_zero])
  simp only [map_mul, eval_X, mul_ne_zero_iff] at hc
  obtain ⟨⟨hlc, hPc⟩, hc0⟩ := hc
  have ha0 : a 0 ≠ 0 := by have := ha 0; omega
  obtain ⟨T, hT⟩ : ∃ T : Polynomial ℂ, T = Polynomial.X ^ a 0 - Polynomial.C (-(eval c P)) :=
    ⟨_, rfl⟩
  have hsep : T.Separable := by
    rw [hT]; exact Polynomial.separable_X_pow_sub_C _ (by exact_mod_cast ha0) (neg_ne_zero.mpr hPc)
  have hnd : T.roots.Nodup := Polynomial.nodup_roots hsep
  have hcard : T.roots.card = a 0 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hT, Polynomial.natDegree_X_pow_sub_C]
  obtain ⟨qc, hqc⟩ : ∃ qc : Polynomial ℂ, qc = q.map (eval c) := ⟨_, rfl⟩
  have hlcm : qc.leadingCoeff = eval c q.leadingCoeff := by
    rw [hqc]; exact Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc
  have hqc0 : qc ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlcm; exact hlc hlcm.symm
  have hqcdeg : qc.natDegree = q.natDegree := by
    rw [hqc]; exact Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc
  obtain ⟨ξ0, hξT, hξq⟩ : ∃ ξ0 ∈ T.roots, qc.eval ξ0 ≠ 0 := by
    by_contra hcon; push_neg at hcon
    have hle : T.roots ≤ qc.roots := (Multiset.le_iff_subset hnd).mpr
      fun x hx => (Polynomial.mem_roots hqc0).mpr (hcon x hx)
    have h1 := Multiset.card_le_card hle
    have h2 := Polynomial.card_roots' qc
    omega
  have hroot := (Polynomial.mem_roots'.mp hξT).2
  rw [hT] at hroot
  simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_neg_eq_add] at hroot
  rw [hPev] at hroot hPc
  refine ⟨ξ0, c, hroot, hc0, ?_, ?_⟩
  · rintro rfl
    rw [zero_pow ha0, zero_add] at hroot
    exact hPc hroot
  · rw [MvPolynomial.eval_eq_eval_mv_eval', ← hqc]; exact hξq

/-! The arc at infinity -/

abbrev PB (k : ℕ) : Type := MvPowerSeries (Fin (k + 1)) ℂ
abbrev PF (k : ℕ) : Type := FractionRing (PB k)
abbrev PR (k : ℕ) : Type := PowerSeries (PF k)
abbrev PL (k : ℕ) : Type := FractionRing (PR k)

theorem cc_eq_zero_of {k : ℕ} (r q : PR k) (e : ℕ) (he : 1 ≤ e)
    (h : algebraMap (PR k) (PL k) r * algebraMap (PR k) (PL k) PowerSeries.X ^ e =
      algebraMap (PR k) (PL k) q) :
    PowerSeries.constantCoeff q = 0 := by
  rw [← map_pow, ← map_mul] at h
  rw [← IsFractionRing.injective (PR k) (PL k) h, map_mul, map_pow, PowerSeries.constantCoeff_X,
    zero_pow (by omega), mul_zero]

theorem ks_alg {K : Type} [Field K] (s A Y c : K) (hs : s ≠ 0) (hA : A ≠ 0) (hY : Y ≠ 0)
    (W T p : ℕ) :
    s * (s⁻¹ ^ T * (c * s⁻¹) / (A * (Y * s⁻¹ ^ W) ^ p)) * (A * Y ^ p) * s ^ (W + T) =
      c * s ^ (W * (p + 1)) := by
  simp only [inv_pow, mul_pow, ← pow_mul, pow_add, pow_succ, mul_add, mul_one]
  field_simp

end OMA.P342471

namespace OMA.P342471
open OMA.S_mo_342471 MvPolynomial

set_option maxHeartbeats 1000000 in
theorem arc_bound {k m : ℕ} {a : Fin (k + 2) → ℕ} (ha : ∀ i, 1 ≤ a i)
    (h : MvPolynomial (Fin (k + 2)) ℂ)
    (hlog : IsLogPluricanonical (k + 1) a m (Ideal.Quotient.mk _ h))
    (Δ : ℕ) (hΔ : ∀ u ∈ h.support, wt a u ≤ Δ)
    (ξ0 : ℂ) (c : Fin (k + 1) → ℂ) (hsum : ξ0 ^ a 0 + ∑ j, c j ^ a j.succ = 0) (hc0 : c 0 ≠ 0)
    (hξ0 : ξ0 ≠ 0)
    (htop : eval (Fin.cons ξ0 c) (∑ u ∈ h.support, monomial u (coeff u h * 0 ^ (Δ - wt a u))) ≠ 0) :
    Δ + m * ∑ i, Wt a i ≤ m * ∏ i, a i := by
  classical
  have ha0 : a 0 ≠ 0 := by have := ha 0; omega
  obtain ⟨N, hN⟩ : ∃ N, N = ∏ i, a i := ⟨_, rfl⟩
  rw [← hN]
  have hN1 : 1 ≤ N := by
    rw [hN]; exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => by
      have := ha j; omega)
  /- the base ring -/
  obtain ⟨zB, hzB⟩ : ∃ zB : Fin (k + 1) → PB k, ∀ j,
      zB j = MvPowerSeries.C (c j) + if j = 0 then 0 else MvPowerSeries.X j := ⟨_, fun j => rfl⟩
  have hzBc : ∀ j, MvPowerSeries.constantCoeff (zB j) = c j := by
    intro j; rw [hzB, map_add, MvPowerSeries.constantCoeff_C]; split_ifs <;> simp
  obtain ⟨HB, hHB⟩ : ∃ HB : PB k, HB = MvPowerSeries.C ((ξ0 ^ a 0)⁻¹) *
      (MvPowerSeries.C (∑ j, c j ^ a j.succ) - ∑ j, zB j ^ a j.succ) := ⟨_, rfl⟩
  have hHBc : MvPowerSeries.constantCoeff HB = 0 := by
    rw [hHB]; simp only [map_mul, map_sub, map_sum, map_pow, MvPowerSeries.constantCoeff_C, hzBc,
      sub_self, mul_zero]
  obtain ⟨ρB, hρ, hρc⟩ := root_series HB hHBc (a 0) ha0
  obtain ⟨ξB, hξBdef⟩ : ∃ ξB : PB k, ξB = MvPowerSeries.C ξ0 * ρB := ⟨_, rfl⟩
  have hξBc : MvPowerSeries.constantCoeff ξB = ξ0 := by
    rw [hξBdef, map_mul, MvPowerSeries.constantCoeff_C, hρc, mul_one]
  have hξB : ξB ^ a 0 + ∑ j, zB j ^ a j.succ = 0 := by
    have hx : ξ0 ^ a 0 ≠ 0 := pow_ne_zero _ hξ0
    rw [hξBdef, mul_pow, hρ, hHB, ← map_pow]
    have h1 : (MvPowerSeries.C (ξ0 ^ a 0) : PB k) * MvPowerSeries.C ((ξ0 ^ a 0)⁻¹) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx, map_one]
    have h2 : (MvPowerSeries.C (ξ0 ^ a 0) : PB k) + MvPowerSeries.C (∑ j, c j ^ a j.succ) = 0 := by
      rw [← map_add, hsum, map_zero]
    linear_combination (MvPowerSeries.C (∑ j, c j ^ a j.succ) - ∑ j, zB j ^ a j.succ) * h1 + h2
  /- the coefficient field -/
  haveI : CharZero (PF k) := charZero_of_injective_algebraMap (algebraMap ℂ (PF k)).injective
  haveI : CharZero (PL k) := charZero_of_injective_algebraMap (algebraMap ℂ (PL k)).injective
  have hinjB : Function.Injective (algebraMap (PB k) (PF k)) := IsFractionRing.injective _ _
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : PF k, ξ = algebraMap (PB k) (PF k) ξB := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Fin (k + 1) → PF k, ∀ j, z j = algebraMap (PB k) (PF k) (zB j) :=
    ⟨_, fun j => rfl⟩
  have hξ : ξ ≠ 0 := by
    intro h0; apply hξ0
    rw [hξdef] at h0
    rw [← hξBc, (map_eq_zero_iff _ hinjB).mp h0, map_zero]
  have hz0 : z 0 ≠ 0 := by
    intro h0; apply hc0
    rw [hz 0] at h0
    rw [← hzBc 0, (map_eq_zero_iff _ hinjB).mp h0, map_zero]
  have hξz : ξ ^ a 0 + ∑ j, z j ^ a j.succ = 0 := by
    have := congrArg (algebraMap (PB k) (PF k)) hξB
    simpa [hξdef, hz, map_add, map_sum, map_pow] using this
  /- the power series ring and the arc -/
  obtain ⟨rr, hrr, hrrc⟩ := root_series
    (PowerSeries.C (ξ ^ a 0)⁻¹ * PowerSeries.X ^ N : PR k) (by
      show PowerSeries.constantCoeff _ = 0
      rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero]) (a 0) ha0
  have hrrc' : PowerSeries.constantCoeff rr = 1 := hrrc
  have hrr' : rr ^ a 0 = 1 + PowerSeries.C (ξ ^ a 0)⁻¹ * PowerSeries.X ^ N := hrr
  obtain ⟨Yv, hY0, hYs⟩ : ∃ Yv : Fin (k + 2) → PR k,
      Yv 0 = PowerSeries.C ξ * rr ∧ ∀ j, Yv j.succ = PowerSeries.C (z j) :=
    ⟨Fin.cons (PowerSeries.C ξ * rr) (fun j => PowerSeries.C (z j)), rfl, fun j => rfl⟩
  have hYsum : ∑ i, Yv i ^ a i = PowerSeries.X ^ N := by
    rw [Fin.sum_univ_succ, hY0]
    simp only [hYs, mul_pow]
    rw [hrr']
    have h1 : (PowerSeries.C ξ : PR k) ^ a 0 * PowerSeries.C (ξ ^ a 0)⁻¹ = 1 := by
      rw [← map_pow, ← map_mul, mul_inv_cancel₀ (pow_ne_zero _ hξ), map_one]
    have h2 : (PowerSeries.C ξ : PR k) ^ a 0 + ∑ j, PowerSeries.C (z j) ^ a j.succ = 0 := by
      have := congrArg (PowerSeries.C (R := PF k)) hξz
      simpa [map_add, map_sum, map_pow] using this
    linear_combination PowerSeries.X ^ N * h1 + h2
  have hinj : Function.Injective (algebraMap (PR k) (PL k)) := IsFractionRing.injective _ _
  obtain ⟨s, hsdef⟩ : ∃ s : PL k, s = algebraMap (PR k) (PL k) PowerSeries.X := ⟨_, rfl⟩
  have hs0 : s ≠ 0 := by
    rw [hsdef]; exact (map_ne_zero_iff _ hinj).mpr PowerSeries.X_ne_zero
  obtain ⟨yv, hyv⟩ : ∃ yv : Fin (k + 2) → PL k,
      ∀ i, yv i = algebraMap (PR k) (PL k) (Yv i) * s⁻¹ ^ Wt a i := ⟨_, fun i => rfl⟩
  have hrel : ∑ i, yv i ^ a i = 1 := by
    have : ∀ i, yv i ^ a i = algebraMap (PR k) (PL k) (Yv i ^ a i) * s⁻¹ ^ N := by
      intro i; rw [hyv, mul_pow, ← pow_mul, Wt_mul, ← hN, map_pow]
    rw [Finset.sum_congr rfl (fun i _ => this i), ← Finset.sum_mul, ← map_sum, hYsum, map_pow,
      ← hsdef, ← mul_pow s s⁻¹ N, mul_inv_cancel₀ hs0, one_pow]
  have hf : ∀ x ∈ Ideal.span {brieskornPoly (k + 1) a}, aeval yv x = 0 := by
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul, brieskornPoly, map_sub, map_sum, map_one]
    simp only [map_pow, aeval_X, hrel, sub_self, mul_zero]
  obtain ⟨ι, hιmk⟩ : ∃ ι : CoordRing (k + 1) a →ₐ[ℂ] PL k,
      ∀ p, ι (Ideal.Quotient.mk _ p) = aeval yv p :=
    ⟨Ideal.Quotient.liftₐ _ (aeval yv) hf, fun p => by
      first | rfl | simp [Ideal.Quotient.liftₐ_apply]⟩
  have hιc : ∀ i, ι (coord (k + 1) a i) = yv i := fun i => by rw [coord, hιmk, aeval_X]
  /- derivations -/
  obtain ⟨D0, hD0X, hD0C⟩ : ∃ D0 : Derivation ℂ (PR k) (PR k),
      D0 PowerSeries.X = 1 ∧ ∀ x, D0 (PowerSeries.C x) = 0 :=
    ⟨(PowerSeries.derivative (PF k)).restrictScalars ℂ, by simp, fun x => by simp⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin (k + 1) → Derivation ℂ (PF k) (PF k), ∀ i x,
      δ i (algebraMap (PB k) (PF k) x) = algebraMap (PB k) (PF k) (MvPowerSeries.pderiv ℂ i x) :=
    ⟨fun i => extDer (MvPowerSeries.pderiv ℂ i), fun i x => extDer_apply _ x⟩
  obtain ⟨D, hD0, hDi⟩ : ∃ D : Fin (k + 1) → Derivation ℂ (PL k) (PL k),
      (∀ r, D 0 (algebraMap (PR k) (PL k) r) = algebraMap (PR k) (PL k) (D0 r)) ∧
      ∀ i, i ≠ 0 → ∀ r, D i (algebraMap (PR k) (PL k) r) =
        algebraMap (PR k) (PL k) (coeffDer (δ i) r) :=
    ⟨fun i => if i = 0 then extDer D0 else extDer (coeffDer (δ i)),
      fun r => by beta_reduce; rw [if_pos rfl]; exact extDer_apply _ r,
      fun i hi r => by beta_reduce; rw [if_neg hi]; exact extDer_apply _ r⟩
  have hD : ∀ i (r : PR k), D i (algebraMap (PR k) (PL k) r) ∈ (algebraMap (PR k) (PL k)).range := by
    intro i r
    by_cases hi : i = 0
    · subst hi; rw [hD0]; exact ⟨_, rfl⟩
    · rw [hDi i hi]; exact ⟨_, rfl⟩
  /- the matrix of derivatives -/
  obtain ⟨E, hE⟩ : ∃ E : Fin (k + 1) → Fin (k + 1) → PL k, ∀ i j, E i j =
      if i = 0 then -(Wt a j.succ : PL k) * algebraMap (PR k) (PL k) (PowerSeries.C (z j)) * s⁻¹
      else if i = j then 1 else 0 := ⟨fun i j => _, fun i j => rfl⟩
  have hentry : ∀ i j : Fin (k + 1),
      D i (ι (coord (k + 1) a j.succ)) = s⁻¹ ^ Wt a j.succ * E i j := by
    intro i j
    rw [hιc, hyv, hYs]
    obtain ⟨w, hw⟩ : ∃ w, Wt a j.succ = w + 1 := ⟨Wt a j.succ - 1, by
      have := Wt_pos ha j.succ; omega⟩
    rw [hE, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_inv, hw,
      Nat.add_sub_cancel]
    by_cases hi : i = 0
    · subst hi
      rw [hsdef, hD0, hD0, hD0X, hD0C, if_pos rfl, map_one, map_zero]
      simp only [smul_eq_mul, nsmul_eq_mul, smul_zero, add_zero, mul_one]
      push_cast
      ring
    · have hzd : δ i (z j) = if i = j then 1 else 0 := by
        rw [hz, hδ, hzB, map_add, MvPowerSeries.pderiv_C, zero_add]
        by_cases hij : i = j
        · subst hij; rw [if_neg hi, MvPowerSeries.pderiv_X_self, map_one, if_pos rfl]
        · rw [if_neg hij]
          split_ifs with hj
          · simp
          · rw [MvPowerSeries.pderiv_X_of_ne (Ne.symm hij), map_zero]
      rw [hsdef, hDi i hi, hDi i hi, coeffDer_X, coeffDer_C, hzd, if_neg hi, map_zero]
      simp only [smul_zero, neg_zero, smul_eq_mul, mul_zero, zero_add]
      split_ifs <;> simp
  have hdet : (Matrix.of fun i j : Fin (k + 1) => D i (ι (coord (k + 1) a j.succ))).det =
      (∏ j : Fin (k + 1), s⁻¹ ^ Wt a j.succ) *
        (-(Wt a (Fin.succ 0) : PL k) * algebraMap (PR k) (PL k) (PowerSeries.C (z 0)) * s⁻¹) := by
    have hM : (Matrix.of fun i j : Fin (k + 1) => D i (ι (coord (k + 1) a j.succ))) =
        Matrix.of fun i j => s⁻¹ ^ Wt a j.succ * E i j := by
      ext i j; simp only [Matrix.of_apply]; exact hentry i j
    rw [hM]
    have hdm := Matrix.det_mul_row (fun j => s⁻¹ ^ Wt a j.succ) (Matrix.of E)
    simp only [Matrix.of_apply] at hdm
    have hprodE : ∏ i, Matrix.of E i i =
        -(Wt a (Fin.succ 0) : PL k) * algebraMap (PR k) (PL k) (PowerSeries.C (z 0)) * s⁻¹ := by
      rw [Fin.prod_univ_succ, Finset.prod_eq_one (fun j _ => by
        rw [Matrix.of_apply, hE, if_neg (Fin.succ_ne_zero j), if_pos rfl]), mul_one,
        Matrix.of_apply, hE, if_pos rfl]
    rw [hdm, Matrix.det_of_isUpperTriangular, hprodE]
    · intro i j hij
      rw [Matrix.of_apply, hE, if_neg (by rintro rfl; exact Fin.not_lt_zero j hij),
        if_neg (fun h' => (ne_of_lt hij) h'.symm)]
  /- the key identities -/
  obtain ⟨V, hV⟩ : ∃ V : PR k, V = PowerSeries.C (a 0 : PF k) * Yv 0 ^ (a 0 - 1) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : PR k, Z = PowerSeries.C (-(Wt a (Fin.succ 0) : PF k) * z 0) := ⟨_, rfl⟩
  have hY0ne : algebraMap (PR k) (PL k) (Yv 0) ≠ 0 := by
    rw [map_ne_zero_iff _ hinj, hY0]
    intro h0
    have := congrArg PowerSeries.constantCoeff h0
    rw [map_mul, PowerSeries.constantCoeff_C, hrrc', mul_one, map_zero] at this
    exact hξ this
  have hKS : s * residueEval (k + 1) a ι D * algebraMap (PR k) (PL k) V * s ^ (∑ i, Wt a i) =
      algebraMap (PR k) (PL k) Z * s ^ N := by
    rw [residueEval, hdet, hιc, hyv, hV, hZ]
    simp only [map_mul, map_pow, map_neg, map_natCast]
    rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_succ (f := fun i => Wt a i), hN, ← Wt_mul a 0]
    obtain ⟨p, hp⟩ : ∃ p, a 0 = p + 1 := ⟨a 0 - 1, by omega⟩
    rw [hp, Nat.add_sub_cancel]
    rw [show (-(Wt a (Fin.succ 0) : PL k) * algebraMap (PR k) (PL k) (PowerSeries.C (z 0)) * s⁻¹) =
      (-(Wt a (Fin.succ 0) : PL k) * algebraMap (PR k) (PL k) (PowerSeries.C (z 0))) * s⁻¹ from rfl]
    exact ks_alg s _ _ _ hs0 (by exact_mod_cast (show p + 1 ≠ 0 by omega)) hY0ne _ _ _
  obtain ⟨G, hG⟩ : ∃ G : PR k, G = ∑ u ∈ h.support,
      PowerSeries.C (algebraMap ℂ (PF k) (coeff u h)) * (∏ i, Yv i ^ u i) *
        PowerSeries.X ^ (Δ - wt a u) := ⟨_, rfl⟩
  have hKG : ι (Ideal.Quotient.mk _ h) * s ^ Δ = algebraMap (PR k) (PL k) G := by
    rw [hιmk, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul, hG, map_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨e, he⟩ : ∃ e, Δ = wt a u + e := ⟨Δ - wt a u, by have := hΔ u hu; omega⟩
    rw [he, Nat.add_sub_cancel_left, pow_add]
    simp only [hyv, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
      map_mul, map_prod, map_pow]
    rw [IsScalarTower.algebraMap_apply ℂ (PR k) (PL k), PowerSeries.algebraMap_apply, ← hsdef]
    have hσ : s⁻¹ ^ wt a u * s ^ wt a u = 1 := by
      rw [← mul_pow s⁻¹ s, inv_mul_cancel₀ hs0, one_pow]
    rw [show (∑ i, Wt a i * u i) = wt a u from rfl]
    linear_combination (algebraMap (PR k) (PL k) (PowerSeries.C (algebraMap ℂ (PF k) (coeff u h))) *
      (∏ i, algebraMap (PR k) (PL k) (Yv i) ^ u i) * s ^ e) * hσ
  /- the contradiction -/
  by_contra hcon
  push_neg at hcon
  have hX : (PowerSeries.X : PR k) ∈ IsLocalRing.maximalIdeal (PR k) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have := PowerSeries.X_dvd_iff.mp (isUnit_iff_dvd_one.mp hu)
    simp at this
  have hnd : ι (coord (k + 1) a (Fin.succ 0)) ∉ (algebraMap (PR k) (PL k)).range := by
    rintro ⟨r, hr⟩
    rw [hιc, hyv, hYs] at hr
    have h1 : algebraMap (PR k) (PL k) r * algebraMap (PR k) (PL k) PowerSeries.X ^
        Wt a (Fin.succ 0) = algebraMap (PR k) (PL k) (PowerSeries.C (z 0)) := by
      rw [hr, ← hsdef, mul_assoc, ← mul_pow s⁻¹ s, inv_mul_cancel₀ hs0, one_pow, mul_one]
    have := cc_eq_zero_of r _ _ (Wt_pos ha _) h1
    rw [PowerSeries.constantCoeff_C] at this
    exact hz0 this
  obtain ⟨r, hr⟩ := hlog (PR k) (PL k) ι ⟨_, hnd⟩ D hD PowerSeries.X hX
  rw [← hsdef] at hr
  have hmain : algebraMap (PR k) (PL k) (r * V ^ m * PowerSeries.X ^ (Δ + m * ∑ i, Wt a i)) =
      algebraMap (PR k) (PL k) (G * Z ^ m * PowerSeries.X ^ (m * N)) := by
    simp only [map_mul, map_pow, ← hsdef]
    rw [hr, ← hKG]
    have key : (s * residueEval (k + 1) a ι D * algebraMap (PR k) (PL k) V * s ^ (∑ i, Wt a i)) ^ m =
        (algebraMap (PR k) (PL k) Z * s ^ N) ^ m := by rw [hKS]
    linear_combination (ι (Ideal.Quotient.mk _ h) * s ^ Δ) * key
  have hmain' := hinj hmain
  obtain ⟨e, he⟩ : ∃ e, Δ + m * ∑ i, Wt a i = m * N + (e + 1) := ⟨Δ + m * ∑ i, Wt a i - m * N - 1,
    by omega⟩
  rw [he, pow_add] at hmain'
  have hcancel : r * V ^ m * PowerSeries.X ^ (e + 1) = G * Z ^ m := by
    apply mul_left_cancel₀ (pow_ne_zero (m * N) (PowerSeries.X_ne_zero (R := PF k)))
    linear_combination hmain'
  have hcc := congrArg PowerSeries.constantCoeff hcancel
  rw [map_mul, map_pow PowerSeries.constantCoeff PowerSeries.X, PowerSeries.constantCoeff_X,
    zero_pow (by omega), mul_zero, map_mul, map_pow] at hcc
  /- nonvanishing of the constant coefficients -/
  have hccZ : PowerSeries.constantCoeff Z ≠ 0 := by
    rw [hZ, PowerSeries.constantCoeff_C]
    exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast (show Wt a (Fin.succ 0) ≠ 0 by
      have := Wt_pos ha (Fin.succ 0); omega))) hz0
  have hccY : ∀ i, PowerSeries.constantCoeff (Yv i) =
      algebraMap (PB k) (PF k) ((Fin.cons ξB zB : Fin (k + 2) → PB k) i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hY0, map_mul, PowerSeries.constantCoeff_C, hrrc', mul_one, Fin.cons_zero, hξdef]
    · rw [hYs, PowerSeries.constantCoeff_C, Fin.cons_succ, hz]
  have hccB : ∀ i, MvPowerSeries.constantCoeff ((Fin.cons ξB zB : Fin (k + 2) → PB k) i) =
      (Fin.cons ξ0 c : Fin (k + 2) → ℂ) i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero, Fin.cons_zero, hξBc]
    · rw [Fin.cons_succ, Fin.cons_succ, hzBc]
  obtain ⟨Gb, hGb⟩ : ∃ Gb : PB k, Gb = ∑ u ∈ h.support, algebraMap ℂ (PB k) (coeff u h) *
      (∏ i, (Fin.cons ξB zB : Fin (k + 2) → PB k) i ^ u i) * 0 ^ (Δ - wt a u) := ⟨_, rfl⟩
  have hccG : PowerSeries.constantCoeff G = algebraMap (PB k) (PF k) Gb := by
    rw [hG, hGb, map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [map_mul, map_prod, map_pow, map_zero, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, hccY, IsScalarTower.algebraMap_apply ℂ (PB k) (PF k)]
  have hccGb : MvPowerSeries.constantCoeff Gb = eval (Fin.cons ξ0 c)
      (∑ u ∈ h.support, monomial u (coeff u h * 0 ^ (Δ - wt a u))) := by
    rw [hGb, map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [map_mul, map_prod, map_pow, map_zero, hccB, eval_monomial, Finsupp.prod_pow,
      MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  have hGne : PowerSeries.constantCoeff G ≠ 0 := by
    rw [hccG, map_ne_zero_iff _ hinjB]
    intro h0
    rw [h0, map_zero] at hccGb
    exact htop hccGb.symm
  exact mul_ne_zero hGne (pow_ne_zero _ hccZ) hcc.symm

end OMA.P342471
namespace OMA.P342471
open OMA.S_mo_342471 MvPolynomial

/-- Upper bound: every monomial of a log pluricanonical normal form lies in the region. -/
theorem violation {n m : ℕ} {a : Fin (n + 1) → ℕ} (ha : ∀ i, 1 ≤ a i) (hm : 1 ≤ m)
    (h : MvPolynomial (Fin (n + 1)) ℂ) (hnorm : ∀ u ∈ h.support, u 0 < a 0)
    (hlog : IsLogPluricanonical n a m (Ideal.Quotient.mk _ h)) :
    ∀ u ∈ h.support, ∑ i, ((m : ℚ) + u i) / a i ≤ m := by
  classical
  intro u hu
  by_contra hcon
  push_neg at hcon
  cases n with
  | zero =>
    have h0 := hnorm u hu
    have ha0 := ha 0
    rw [Fin.sum_univ_one, lt_div_iff₀ (by exact_mod_cast (show 0 < a 0 by omega))] at hcon
    have : m + u 0 ≤ m * a 0 := by nlinarith
    have : ((m + u 0 : ℕ) : ℚ) ≤ ((m * a 0 : ℕ) : ℚ) := by exact_mod_cast this
    push_cast at this
    linarith
  | succ k =>
    obtain ⟨Δ, hΔdef⟩ : ∃ Δ, Δ = h.support.sup (wt a) := ⟨_, rfl⟩
    have hle : ∀ v ∈ h.support, wt a v ≤ Δ := fun v hv => hΔdef ▸ Finset.le_sup hv
    obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image h.support (wt a) ⟨u, hu⟩
    have hΔv : Δ = wt a v := le_antisymm (hΔdef ▸ Finset.sup_le hvmax) (hle v hv)
    obtain ⟨htop, hht⟩ : ∃ htop : MvPolynomial (Fin (k + 2)) ℂ,
        htop = ∑ w ∈ h.support, monomial w (coeff w h * 0 ^ (Δ - wt a w)) := ⟨_, rfl⟩
    have hcoef : ∀ w, coeff w htop = if w ∈ h.support then coeff w h * 0 ^ (Δ - wt a w) else 0 := by
      intro w
      rw [hht, coeff_sum]
      simp only [coeff_monomial]
      rw [Finset.sum_ite_eq']
    have htop0 : htop ≠ 0 := by
      intro h0
      have := hcoef v
      rw [h0, coeff_zero, if_pos hv, ← hΔv, Nat.sub_self, pow_zero, mul_one] at this
      exact (mem_support_iff.mp hv) this.symm
    have htopnorm : ∀ w ∈ htop.support, w 0 < a 0 := by
      intro w hw
      rw [mem_support_iff, hcoef] at hw
      split_ifs at hw with hw'
      · exact hnorm w hw'
      · exact absurd rfl hw
    obtain ⟨ξ0, c, hsum, hc0, hξ0, hev⟩ := base_point ha htop htop0 htopnorm
    rw [hht] at hev
    have hb : Δ + m * ∑ i, Wt a i ≤ m * ∏ i, a i := arc_bound ha h hlog Δ hle ξ0 c hsum hc0 hξ0 hev
    have key : (∑ i, ((m : ℚ) + u i) / a i) * ((∏ i, a i : ℕ) : ℚ) =
        ((m * ∑ i, Wt a i + wt a u : ℕ) : ℚ) := by
      rw [Finset.sum_mul, wt, Finset.mul_sum, ← Finset.sum_add_distrib]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      have hai : (a i : ℚ) ≠ 0 := by exact_mod_cast (show a i ≠ 0 by have := ha i; omega)
      rw [← Nat.cast_prod, ← Wt_mul a i, Nat.cast_mul]
      field_simp
    have hNpos : (0 : ℚ) < ((∏ i, a i : ℕ) : ℚ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => by
        have := ha j; omega)
    have h1 := mul_lt_mul_of_pos_right hcon hNpos
    rw [key] at h1
    have h2 : m * ∏ i, a i < m * ∑ i, Wt a i + wt a u := by exact_mod_cast h1
    have h3 := hle u hu
    omega

theorem rank_upper {n m : ℕ} {a : Fin (n + 1) → ℕ} (ha : ∀ i, 1 ≤ a i) (hm : 1 ≤ m) :
    Module.rank ℂ (logForms n a m) ≤ Cardinal.mk (Lam n a m) := by
  have hle : logForms n a m ≤ Submodule.span ℂ (nmon n a '' Lam n a m) := by
    intro g hg
    obtain ⟨h, hnorm, rfl⟩ := exists_normal (ha 0) g
    have hv := violation ha hm h hnorm hg
    rw [h.as_sum, map_sum]
    refine Submodule.sum_mem _ fun u hu => ?_
    rw [mk_monomial]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, ⟨hnorm u hu, hv u hu⟩, rfl⟩)
  calc Module.rank ℂ (logForms n a m)
      ≤ Module.rank ℂ (Submodule.span ℂ (nmon n a '' Lam n a m)) := Submodule.rank_mono hle
    _ ≤ Cardinal.mk (nmon n a '' Lam n a m) := rank_span_le _
    _ ≤ Cardinal.mk (Lam n a m) := Cardinal.mk_image_le

theorem plurigenus_le {n m : ℕ} {a b : Fin (n + 1) → ℕ} (ha0 : 2 ≤ a 0) (hma : Monotone a)
    (hab : ∀ i, a i ≤ b i) (hm : 1 ≤ m) : logPlurigenus n a m ≤ logPlurigenus n b m := by
  have ha : ∀ i, 1 ≤ a i := fun i => le_trans (by omega) (hma (Fin.zero_le i))
  have hb : ∀ i, 1 ≤ b i := fun i => le_trans (ha i) (hab i)
  have hb0 : 2 ≤ b 0 := le_trans ha0 (hab 0)
  unfold logPlurigenus
  have h := (rank_upper ha hm).trans ((Cardinal.mk_le_mk_of_subset (lam_mono ha hab)).trans
    (rank_lower hb hb0 hm))
  exact Cardinal.toENat.monotone' h

end OMA.P342471

theorem OMA.solution : type_of% @OMA.S_mo_342471.main := by
  intro n a b ha0 hma _ hab
  exact OMA.P342471.kodaira_mono fun m hm => OMA.P342471.plurigenus_le ha0 hma hab hm
